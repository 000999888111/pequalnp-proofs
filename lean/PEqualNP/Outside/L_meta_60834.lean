import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.Checker
import PEqualNP.Library.LRAT.Promise
import PEqualNP.Library.LRAT.PromiseN

namespace PEqualNP.Outside.L_meta_60834.Aux.Bound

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

abbrev W := BitVec 126

def ops (x y : W) : List W := [x &&& y, x ||| y]

def sep (x : W) : BitVec 63 := ((x >>> 63) &&& ~~~x).setWidth 63

def cuts (ws : List W) : BitVec 63 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 63) ++ (0 : BitVec 63)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def rawInputs : List W :=
  [(0x1ffff * 2^64 + 0x80c06030180c0603), (0xffffffe0000 * 2^64 + 0x100804020100804), (0x1ff00000000000 * 2^64 + 0xe070381c0e07038), (0x3fe0000000000000 * 2^64 + 0x70381c0e070381c0), (0x3fe0000003fe0000 * 2^64 + 0x241209048241209), (0x1ff007fc000000 * 2^64 + 0x1088442211088442), (0xff8000000ff * 2^64 + 0xa412090482412090), (0x1ff00 * 2^64 + 0x4924924924924924)]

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

def differs (i : Fin 63) (w : W) : Prop :=
  w.getLsbD (63 + i.val) = true ∧ w.getLsbD i.val = false

theorem ops_differs (i : Fin 63) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (63 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (63 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 63, differs i goal := by
  unfold differs
  decide

theorem cuts_spec (ws : List W) (i : Fin 63) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 126 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 63)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm]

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

def possible (w : List W) (z : W) : Bool :=
  z == 0 || z == BitVec.allOnes 126 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

def bit (k : Fin 126) (z : W) : Bool := z[k.val]

theorem read_bit (w : List W) (i : ℕ) (k : Fin 126) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

theorem read_wire (w : List W) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

theorem atom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : possible ws x := by
  rcases hx with rfl | hx
  · simp [possible]
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x, hx, .inl rfl⟩

theorem pair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    possible ws (x &&& y) ∧ possible ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [possible] using atom hy
  rcases hy with rfl | hy
  · simpa [possible] using atom (.inr hx)
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inl rfl⟩⟩
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inr rfl⟩⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 2000 in
theorem gate_table (w ws : List W) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
    ∃ z, possible ws z ∧ ∀ k, step (w.map (bit k)) g = (w ++ [z]).map (bit k) := by
  have mem (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ ws :=
    (read_wire w i).imp_right (fun h => hw h)
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl
    · exact ⟨BitVec.allOnes 126, by simp [possible], by simp [step, GateOp.eval, bit]; decide⟩
    · exact ⟨0, by simp [possible], by simp [step, GateOp.eval, bit]⟩
  | cons i tail =>
    cases tail with
    | nil =>
      rcases hop with rfl | rfl
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
    | cons j tail =>
      cases tail with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl
        · exact ⟨_, (pair (mem i) (mem j)).1,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, (pair (mem i) (mem j)).2,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩

def represents (available : Finset W) (w : List W) : Prop :=
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 126 ∨ u ∈ available

theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 126 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 126 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 126 ∨ t ∈ available ∨
        ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ t ∈ basicOps a b :=
    h.imp_right (Or.imp_right Or.inl)
  simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hz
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

theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : represents av w)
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
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 126) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 126 ∨ z ∈ av) : represents av (w ++ [z]) := by
      intro u hu
      rcases List.mem_append.mp hu with old | fresh
      · exact hw _ old
      · have eq : u = z := List.mem_singleton.mp fresh
        exact eq ▸ h
    rcases classify hw hz with h | h | h | ⟨a, ha, b, hb, hab, hop⟩
    · exact Or.inl (fn av (appendOK (.inl h)) he')
    · exact Or.inl (fn av (appendOK (.inr (.inl h))) he')
    · exact Or.inl (fn av (appendOK (.inr (.inr h))) he')
    · refine Or.inr ⟨a, ha, b, hb, hab, z, hop, fn (insert z av) ?_ he'⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact (hw _ hu).imp_right (Or.imp_right (Finset.mem_insert_of_mem ·))
      · simp_all

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => ws == [goal]
  | k + 1, extra, ws => ws == [goal] ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

def tryStep (next : ℕ → List W → Bool) (extra : ℕ) (ws : List W) : Bool :=
  ws == [goal] || (pairs ws).any (fun (a,b,r) => dispatch extra next a b r)

theorem step_complete {k extra : ℕ} {ws : List W} (hn : ws.Nodup)
    (room : extra + ws.length = k + 2) (h : live basicOps goal (k+1) ws.toFinset)
    (next : ℕ → List W → Bool)
    (child : ∀ l e, l.Nodup → e + l.length = k + 1 → live basicOps goal k l.toFinset → next e l = true) :
    tryStep next extra ws = true := by
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · simp [tryStep, singleton_list hn done]
  · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have go {a b : W} (perm : ws.Perm (a :: b :: r))
        (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
        dispatch extra next a b r = true := by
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
      apply dispatch_complete (k := k) (extra := extra) next hop hk (by omega) (by omega) (cuts_full hl)
      exact child _ _ hnd (by simp; omega) hl
    simp only [tryStep, Bool.or_eq_true, List.any_eq_true]
    right
    rcases hm with direct | swap
    · exact ⟨(a, b, r), direct, go hp hs hz⟩
    · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

inductive ReplayTree where
  | nil
  | node (left : ReplayTree) (key : List W) (right : ReplayTree)
open ReplayTree

def ReplayTree.all (f : List W → Bool) : ReplayTree → Bool
  | nil => true
  | node l w r => l.all f && f w && r.all f

def ReplayTree.find (key : List W) : ReplayTree → Bool
  | nil => false
  | node l w r => if key == w then true else if key < w then l.find key else r.find key

theorem find_valid {f : List W → Bool} {key : List W} (t : ReplayTree) (h : t.all f = true)
    (hm : t.find key = true) : f key = true := by
  induction t with
  | nil => simp [ReplayTree.find] at hm
  | node l w r il ir =>
    simp only [ReplayTree.all, Bool.and_eq_true] at h
    simp only [ReplayTree.find] at hm
    split at hm
    · rename_i heq
      exact (eq_of_beq heq) ▸ h.1.2
    · split at hm
      · exact il h.1.1 hm
      · exact ir h.2 hm

def ins (x : W) : List W → List W
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: ins x ys

def sortedW : List W → List W
  | [] => []
  | x :: xs => ins x (sortedW xs)

theorem ins_perm (x : W) (l : List W) : (ins x l).Perm (x :: l) := by
  induction l with
  | nil => exact .refl _
  | cons y ys ih =>
    simp only [ins]
    split
    · exact .refl _
    · exact (ih.cons y).trans (.swap _ _ _)

theorem sorted_perm (l : List W) : (sortedW l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (ins_perm x _).trans (ih.cons x)


def missed (t : ReplayTree) (_ : ℕ) (l : List W) : Bool := !(t.find (sortedW l))

def blocked (k : ℕ) (t : ReplayTree) (l : List W) : Bool :=
  !(tryStep (missed t) (k+2-l.length) l)

def sound (k : ℕ) (t : ReplayTree) : Prop :=
  ∀ l : List W, t.find l = true → l.Nodup → ¬live basicOps goal k l.toFinset

theorem empty_sound (k : ℕ) : sound k nil := by
  intro l h
  cases h

theorem layer_sound {k : ℕ} {prev curr : ReplayTree} (hp : sound k prev)
    (hc : curr.all (blocked k prev) = true) : sound (k+1) curr := by
  intro l hm hn hl
  have len := live_card hl
  rw [List.toFinset_card_of_nodup hn] at len
  have h := step_complete hn (by omega : k+2-l.length+l.length = k+2) hl (missed prev) (by
    intro xs e nd room liveX
    unfold missed
    cases hh : prev.find (sortedW xs) with
    | false => rfl
    | true =>
      have perm := sorted_perm xs
      exact False.elim (hp _ hh (perm.nodup_iff.mpr nd) (by simpa only [List.toFinset_eq_of_perm _ _ perm] using liveX)))
  have hb := find_valid curr hc hm
  simp [blocked,h] at hb
def A : Fin 4 → Fin 4 → Bool := fun u v : Fin 4 => (4732 : ℕ).testBit (4 * u.val + v.val)

def posL : List (Fin 4 × Fin 4) :=
  [(0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 1), (3, 0)]

def negL : List (Fin 4 × Fin 4) :=
  [(0, 0), (0, 1), (1, 3), (2, 0), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3)]

def samp (k : Fin 126) : Fin 4 × Fin 4 :=
  if k.val < 63 then negL.getD (k.val % 9) (0, 0) else posL.getD ((k.val - 63) / 9) (0, 0)

theorem input_rows : ∀ k : Fin 126,
    rawInputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by
  decide +kernel

theorem goal_rows : ∀ k : Fin 126, bit k goal = A (samp k).1 (samp k).2 := by
  decide +kernel

theorem rows_eval (C : Circuit) (hr : PEqualNP.Represents.Represents A C) (k : Fin 126) :
    (C.gates.foldl step (rawInputs.map (bit k))).getD C.output false = bit k goal := by
  rw [input_rows k, goal_rows k]
  exact hr (samp k).1 (samp k).2

theorem initial_rep : represents inputs.toFinset rawInputs := by
  intro u hu
  exact .inr (.inr (List.mem_toFinset.mpr hu))

theorem get_build (C : Circuit) (hg : Monotone2 C) (hr : PEqualNP.Represents.Represents A C) :
    build basicOps goal C.gates.length inputs.toFinset :=
  compile C.gates C.output hg rawInputs inputs.toFinset initial_rep (rows_eval C hr)

theorem extend_live {m n : ℕ} {s : Finset W} (le : m ≤ n) (h : live basicOps goal m s) :
    live basicOps goal n s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem inputs_nodup : inputs.Nodup := by decide +kernel

abbrev n := ReplayTree.node
abbrev z := ReplayTree.nil
def w0 : W := 0x0
def w1 : W := 0x40201008040201
def w2 : W := 0x80402010080402
def w3 : W := 0x100804020100804
def w4 : W := 0x201008040201008
def w5 : W := 0x402010080402010
def w6 : W := 0x804020100804020
def w7 : W := 0x1008040201008040
def w8 : W := 0x2010080402010080
def w9 : W := 0x28140a05028140a0
def w10 : W := 0x4020100804020100
def w11 : W := 0x4422110884422110
def w12 : W := 0xff8000000000000000
def w13 : W := (0x1ff00 * 2^64 + 0x0)
def w14 : W := (0x1ff00 * 2^64 + 0x100804020100804)
def w15 : W := (0x1ff00 * 2^64 + 0x804020100804020)
def w16 : W := (0x1ff00 * 2^64 + 0x4020100804020100)
def w17 : W := (0x1ff00 * 2^64 + 0x4924924924924924)
def w18 : W := (0x1ff00 * 2^64 + 0x4b2592c964b2592c)
def w19 : W := (0x1ff00 * 2^64 + 0x4d269349a4d26934)
def w20 : W := (0x1ff00 * 2^64 + 0x592c964b2592c964)
def w21 : W := (0x1ff00 * 2^64 + 0x69349a4d269349a4)
def w22 : W := (0x1ffff * 2^64 + 0x8000000000000000)
def w23 : W := (0x1ffff * 2^64 + 0x80c06030180c0603)
def w24 : W := (0x1ffff * 2^64 + 0x82c160b0582c160b)
def w25 : W := (0x1ffff * 2^64 + 0x90c86432190c8643)
def w26 : W := (0x1ffff * 2^64 + 0xc924924924924924)
def w27 : W := (0x1ffff * 2^64 + 0xc9e4f2793c9e4f27)
def w28 : W := (0x3fe0000 * 2^64 + 0x0)
def w29 : W := (0x3ffff00 * 2^64 + 0x0)
def w30 : W := (0x3ffff00 * 2^64 + 0x4924924924924924)
def w31 : W := (0x3ffffff * 2^64 + 0x80c06030180c0603)
def w32 : W := (0x7fc000000 * 2^64 + 0x0)
def w33 : W := (0x7fc01ff00 * 2^64 + 0x0)
def w34 : W := (0x7fc01ff00 * 2^64 + 0x4924924924924924)
def w35 : W := (0x7fc01ffff * 2^64 + 0x80c06030180c0603)
def w36 : W := (0xff800000000 * 2^64 + 0x0)
def w37 : W := (0xff8000000ff * 2^64 + 0x8000000000000000)
def w38 : W := (0xff8000000ff * 2^64 + 0xa412090482412090)
def w39 : W := (0xff8000000ff * 2^64 + 0xa6130984c2613098)
def w40 : W := (0xff8000000ff * 2^64 + 0xac160b0582c160b0)
def w41 : W := (0xff8000000ff * 2^64 + 0xb41a0d068341a0d0)
def w42 : W := (0xff8000000ff * 2^64 + 0xe432190c86432190)
def w43 : W := (0xff80001ff00 * 2^64 + 0x4924924924924924)
def w44 : W := (0xff80001ffff * 2^64 + 0x8000000000000000)
def w45 : W := (0xff80001ffff * 2^64 + 0x80c06030180c0603)
def w46 : W := (0xff80001ffff * 2^64 + 0xa412090482412090)
def w47 : W := (0xff80001ffff * 2^64 + 0xa4d269349a4d2693)
def w48 : W := (0xff80001ffff * 2^64 + 0xac160b0582c160b0)
def w49 : W := (0xff80001ffff * 2^64 + 0xe432190c86432190)
def w50 : W := (0xff80001ffff * 2^64 + 0xed369b4da6d369b4)
def w51 : W := (0xff803fe00ff * 2^64 + 0xa412090482412090)
def w52 : W := (0xff803ffffff * 2^64 + 0xa412090482412090)
def w53 : W := (0xffffc0000ff * 2^64 + 0xa412090482412090)
def w54 : W := (0xffffc01ffff * 2^64 + 0xa412090482412090)
def w55 : W := (0xffffffe0000 * 2^64 + 0x100804020100804)
def w56 : W := (0xffffffe0000 * 2^64 + 0x904824120904824)
def w57 : W := (0xffffffe0000 * 2^64 + 0x4120904824120904)
def w58 : W := (0xffffffe00ff * 2^64 + 0x8100804020100804)
def w59 : W := (0xffffffe00ff * 2^64 + 0xa5128944a2512894)
def w60 : W := (0xfffffffff00 * 2^64 + 0x100804020100804)
def w61 : W := (0xfffffffff00 * 2^64 + 0x904824120904824)
def w62 : W := (0xfffffffff00 * 2^64 + 0x4120904824120904)
def w63 : W := (0xfffffffff00 * 2^64 + 0x4924924924924924)
def w64 : W := (0xfffffffffff * 2^64 + 0x8100804020100804)
def w65 : W := (0xfffffffffff * 2^64 + 0x81c0e070381c0e07)
def w66 : W := (0xfffffffffff * 2^64 + 0xc924924924924924)
def w67 : W := (0xfffffffffff * 2^64 + 0xc9e4f2793c9e4f27)
def w68 : W := (0xfffffffffff * 2^64 + 0xed369b4da6d369b4)
def w69 : W := (0x1ff00000000000 * 2^64 + 0x0)
def w70 : W := (0x1ff00000000000 * 2^64 + 0x201008040201008)
def w71 : W := (0x1ff00000000000 * 2^64 + 0x402010080402010)
def w72 : W := (0x1ff00000000000 * 2^64 + 0x804020100804020)
def w73 : W := (0x1ff00000000000 * 2^64 + 0xe070381c0e07038)
def w74 : W := (0x1ff00000000000 * 2^64 + 0xe472391c8e47239)
def w75 : W := (0x1ff00000000000 * 2^64 + 0xf0783c1e0f0783c)
def w76 : W := (0x1ff00000000000 * 2^64 + 0x2e170b85c2e170b8)
def w77 : W := (0x1ff00000000000 * 2^64 + 0x4e271389c4e27138)
def w78 : W := (0x1ff000000000ff * 2^64 + 0x8000000000000000)
def w79 : W := (0x1ff000000000ff * 2^64 + 0x8e070381c0e07038)
def w80 : W := (0x1ff0000001ff00 * 2^64 + 0x0)
def w81 : W := (0x1ff0000001ff00 * 2^64 + 0x100804020100804)
def w82 : W := (0x1ff0000001ff00 * 2^64 + 0x201008040201008)
def w83 : W := (0x1ff0000001ff00 * 2^64 + 0x402010080402010)
def w84 : W := (0x1ff0000001ff00 * 2^64 + 0xe070381c0e07038)
def w85 : W := (0x1ff0000001ff00 * 2^64 + 0xf0783c1e0f0783c)
def w86 : W := (0x1ff0000001ff00 * 2^64 + 0x4020100804020100)
def w87 : W := (0x1ff0000001ff00 * 2^64 + 0x4924924924924924)
def w88 : W := (0x1ff0000001ff00 * 2^64 + 0x4b2592c964b2592c)
def w89 : W := (0x1ff0000001ff00 * 2^64 + 0x4d269349a4d26934)
def w90 : W := (0x1ff0000001ff00 * 2^64 + 0x4e271389c4e27138)
def w91 : W := (0x1ff0000001ff00 * 2^64 + 0x4f2793c9e4f2793c)
def w92 : W := (0x1ff0000001ff00 * 2^64 + 0x6f379bcde6f379bc)
def w93 : W := (0x1ff0000001ffff * 2^64 + 0x8000000000000000)
def w94 : W := (0x1ff0000001ffff * 2^64 + 0x80c06030180c0603)
def w95 : W := (0x1ff0000001ffff * 2^64 + 0x8e070381c0e07038)
def w96 : W := (0x1ff0000001ffff * 2^64 + 0x8ec763b1d8ec763b)
def w97 : W := (0x1ff0000001ffff * 2^64 + 0xc924924924924924)
def w98 : W := (0x1ff0000001ffff * 2^64 + 0xcf2793c9e4f2793c)
def w99 : W := (0x1ff0000001ffff * 2^64 + 0xcfe7f3f9fcfe7f3f)
def w100 : W := (0x1ff00003fe0000 * 2^64 + 0xe070381c0e07038)
def w101 : W := (0x1ff00003ffff00 * 2^64 + 0xe070381c0e07038)
def w102 : W := (0x1ff00003ffff00 * 2^64 + 0x4f2793c9e4f2793c)
def w103 : W := (0x1ff007fc000000 * 2^64 + 0x0)
def w104 : W := (0x1ff007fc000000 * 2^64 + 0xe070381c0e07038)
def w105 : W := (0x1ff007fc000000 * 2^64 + 0x1088442211088442)
def w106 : W := (0x1ff007fc000000 * 2^64 + 0x10c86432190c8643)
def w107 : W := (0x1ff007fc000000 * 2^64 + 0x1e8f47a3d1e8f47a)
def w108 : W := (0x1ff007fc000000 * 2^64 + 0x30984c26130984c2)
def w109 : W := (0x1ff007fc000000 * 2^64 + 0x50a8542a150a8542)
def w110 : W := (0x1ff007fc0000ff * 2^64 + 0x9088442211088442)
def w111 : W := (0x1ff007fc01ff00 * 2^64 + 0x0)
def w112 : W := (0x1ff007fc01ff00 * 2^64 + 0xe070381c0e07038)
def w113 : W := (0x1ff007fc01ff00 * 2^64 + 0x1088442211088442)
def w114 : W := (0x1ff007fc01ff00 * 2^64 + 0x4924924924924924)
def w115 : W := (0x1ff007fc01ff00 * 2^64 + 0x4f2793c9e4f2793c)
def w116 : W := (0x1ff007fc01ff00 * 2^64 + 0x59acd66b359acd66)
def w117 : W := (0x1ff007fc01ff00 * 2^64 + 0x5fafd7ebf5fafd7e)
def w118 : W := (0x1ff007fc01ffff * 2^64 + 0x8000000000000000)
def w119 : W := (0x1ff007fc01ffff * 2^64 + 0x80c06030180c0603)
def w120 : W := (0x1ff007fc01ffff * 2^64 + 0x9088442211088442)
def w121 : W := (0x1ff007fc01ffff * 2^64 + 0x90c86432190c8643)
def w122 : W := (0x1ff007fc01ffff * 2^64 + 0x9ecf67b3d9ecf67b)
def w123 : W := (0x1ff007fc01ffff * 2^64 + 0xd9ecf67b3d9ecf67)
def w124 : W := (0x1ff007fc01ffff * 2^64 + 0xdfeff7fbfdfeff7f)
def w125 : W := (0x1ff007fffe0000 * 2^64 + 0x1088442211088442)
def w126 : W := (0x1ff007ffffff00 * 2^64 + 0x1088442211088442)
def w127 : W := (0x1ff007ffffffff * 2^64 + 0x90c86432190c8643)
def w128 : W := (0x1ffff800000000 * 2^64 + 0xe070381c0e07038)
def w129 : W := (0x1ffff8000000ff * 2^64 + 0x8000000000000000)
def w130 : W := (0x1ffff8000000ff * 2^64 + 0x8e070381c0e07038)
def w131 : W := (0x1ffff8000000ff * 2^64 + 0xa412090482412090)
def w132 : W := (0x1ffff8000000ff * 2^64 + 0xa6130984c2613098)
def w133 : W := (0x1ffff8000000ff * 2^64 + 0xac160b0582c160b0)
def w134 : W := (0x1ffff8000000ff * 2^64 + 0xae170b85c2e170b8)
def w135 : W := (0x1ffff8000000ff * 2^64 + 0xee371b8dc6e371b8)
def w136 : W := (0x1ffff80001ff00 * 2^64 + 0x4f2793c9e4f2793c)
def w137 : W := (0x1ffff80001ffff * 2^64 + 0xa412090482412090)
def w138 : W := (0x1ffff80001ffff * 2^64 + 0xa6130984c2613098)
def w139 : W := (0x1ffff80001ffff * 2^64 + 0xae170b85c2e170b8)
def w140 : W := (0x1ffff80001ffff * 2^64 + 0xaed76bb5daed76bb)
def w141 : W := (0x1ffff80001ffff * 2^64 + 0xe432190c86432190)
def w142 : W := (0x1ffff80001ffff * 2^64 + 0xed369b4da6d369b4)
def w143 : W := (0x1ffff80001ffff * 2^64 + 0xee371b8dc6e371b8)
def w144 : W := (0x1ffff80001ffff * 2^64 + 0xef379bcde6f379bc)
def w145 : W := (0x1ffff803fe00ff * 2^64 + 0xae170b85c2e170b8)
def w146 : W := (0x1ffffffc000000 * 2^64 + 0x1088442211088442)
def w147 : W := (0x1ffffffc0000ff * 2^64 + 0xa412090482412090)
def w148 : W := (0x1ffffffc0000ff * 2^64 + 0xae170b85c2e170b8)
def w149 : W := (0x1ffffffc0000ff * 2^64 + 0xb49a4d269349a4d2)
def w150 : W := (0x1ffffffc0000ff * 2^64 + 0xbe9f4fa7d3e9f4fa)
def w151 : W := (0x1ffffffc01ffff * 2^64 + 0x90c86432190c8643)
def w152 : W := (0x1ffffffc01ffff * 2^64 + 0xa412090482412090)
def w153 : W := (0x1ffffffc01ffff * 2^64 + 0xae170b85c2e170b8)
def w154 : W := (0x1ffffffc01ffff * 2^64 + 0xb4da6d369b4da6d3)
def w155 : W := (0x1ffffffc01ffff * 2^64 + 0xbedf6fb7dbedf6fb)
def w156 : W := (0x1ffffffffe0000 * 2^64 + 0x100804020100804)
def w157 : W := (0x1ffffffffe0000 * 2^64 + 0x904824120904824)
def w158 : W := (0x1ffffffffe0000 * 2^64 + 0xf0783c1e0f0783c)
def w159 : W := (0x1ffffffffe0000 * 2^64 + 0x1188c46231188c46)
def w160 : W := (0x1ffffffffe00ff * 2^64 + 0x8100804020100804)
def w161 : W := (0x1ffffffffe00ff * 2^64 + 0xaf178bc5e2f178bc)
def w162 : W := (0x1fffffffffff00 * 2^64 + 0x100804020100804)
def w163 : W := (0x1fffffffffff00 * 2^64 + 0xf0783c1e0f0783c)
def w164 : W := (0x1fffffffffff00 * 2^64 + 0x4120904824120904)
def w165 : W := (0x1fffffffffff00 * 2^64 + 0x4924924924924924)
def w166 : W := (0x1fffffffffff00 * 2^64 + 0x4f2793c9e4f2793c)
def w167 : W := (0x1fffffffffff00 * 2^64 + 0x59acd66b359acd66)
def w168 : W := (0x1fffffffffffff * 2^64 + 0x8100804020100804)
def w169 : W := (0x1fffffffffffff * 2^64 + 0x91c8e472391c8e47)
def w170 : W := (0x1fffffffffffff * 2^64 + 0xc924924924924924)
def w171 : W := (0x1fffffffffffff * 2^64 + 0xd9ecf67b3d9ecf67)
def w172 : W := (0x1fffffffffffff * 2^64 + 0xef379bcde6f379bc)
def w173 : W := (0x3fe0000000000000 * 2^64 + 0x0)
def w174 : W := (0x3fe0000000000000 * 2^64 + 0x1008040201008040)
def w175 : W := (0x3fe0000000000000 * 2^64 + 0x2010080402010080)
def w176 : W := (0x3fe0000000000000 * 2^64 + 0x4020100804020100)
def w177 : W := (0x3fe0000000000000 * 2^64 + 0x70381c0e070381c0)
def w178 : W := (0x3fe0000000000000 * 2^64 + 0x70b85c2e170b85c2)
def w179 : W := (0x3fe0000000000000 * 2^64 + 0x71389c4e271389c4)
def w180 : W := (0x3fe0000000000000 * 2^64 + 0x743a1d0e8743a1d0)
def w181 : W := (0x3fe0000000000000 * 2^64 + 0x783c1e0f0783c1e0)
def w182 : W := (0x3fe00000000000ff * 2^64 + 0x8000000000000000)
def w183 : W := (0x3fe00000000000ff * 2^64 + 0xf0381c0e070381c0)
def w184 : W := (0x3fe000000001ff00 * 2^64 + 0x0)
def w185 : W := (0x3fe000000001ff00 * 2^64 + 0x100804020100804)
def w186 : W := (0x3fe000000001ff00 * 2^64 + 0x804020100804020)
def w187 : W := (0x3fe000000001ff00 * 2^64 + 0x1008040201008040)
def w188 : W := (0x3fe000000001ff00 * 2^64 + 0x2010080402010080)
def w189 : W := (0x3fe000000001ff00 * 2^64 + 0x4924924924924924)
def w190 : W := (0x3fe000000001ff00 * 2^64 + 0x592c964b2592c964)
def w191 : W := (0x3fe000000001ff00 * 2^64 + 0x69349a4d269349a4)
def w192 : W := (0x3fe000000001ff00 * 2^64 + 0x70381c0e070381c0)
def w193 : W := (0x3fe000000001ff00 * 2^64 + 0x71389c4e271389c4)
def w194 : W := (0x3fe000000001ff00 * 2^64 + 0x783c1e0f0783c1e0)
def w195 : W := (0x3fe000000001ff00 * 2^64 + 0x793c9e4f2793c9e4)
def w196 : W := (0x3fe000000001ff00 * 2^64 + 0x7d3e9f4fa7d3e9f4)
def w197 : W := (0x3fe000000001ffff * 2^64 + 0x8000000000000000)
def w198 : W := (0x3fe000000001ffff * 2^64 + 0x80c06030180c0603)
def w199 : W := (0x3fe000000001ffff * 2^64 + 0xc924924924924924)
def w200 : W := (0x3fe000000001ffff * 2^64 + 0xf0381c0e070381c0)
def w201 : W := (0x3fe000000001ffff * 2^64 + 0xf0f87c3e1f0f87c3)
def w202 : W := (0x3fe000000001ffff * 2^64 + 0xf93c9e4f2793c9e4)
def w203 : W := (0x3fe000000001ffff * 2^64 + 0xf9fcfe7f3f9fcfe7)
def w204 : W := (0x3fe0000003fe0000 * 2^64 + 0x0)
def w205 : W := (0x3fe0000003fe0000 * 2^64 + 0x241209048241209)
def w206 : W := (0x3fe0000003fe0000 * 2^64 + 0x2c160b0582c160b)
def w207 : W := (0x3fe0000003fe0000 * 2^64 + 0x6432190c8643219)
def w208 : W := (0x3fe0000003fe0000 * 2^64 + 0xa45229148a45229)
def w209 : W := (0x3fe0000003fe0000 * 2^64 + 0x70381c0e070381c0)
def w210 : W := (0x3fe0000003fe0000 * 2^64 + 0x72793c9e4f2793c9)
def w211 : W := (0x3fe0000003fe00ff * 2^64 + 0x8241209048241209)
def w212 : W := (0x3fe0000003ffff00 * 2^64 + 0x0)
def w213 : W := (0x3fe0000003ffff00 * 2^64 + 0x241209048241209)
def w214 : W := (0x3fe0000003ffff00 * 2^64 + 0x4924924924924924)
def w215 : W := (0x3fe0000003ffff00 * 2^64 + 0x4b65b2d96cb65b2d)
def w216 : W := (0x3fe0000003ffff00 * 2^64 + 0x70381c0e070381c0)
def w217 : W := (0x3fe0000003ffff00 * 2^64 + 0x793c9e4f2793c9e4)
def w218 : W := (0x3fe0000003ffff00 * 2^64 + 0x7b7dbedf6fb7dbed)
def w219 : W := (0x3fe0000003ffffff * 2^64 + 0x8000000000000000)
def w220 : W := (0x3fe0000003ffffff * 2^64 + 0x80c06030180c0603)
def w221 : W := (0x3fe0000003ffffff * 2^64 + 0x8241209048241209)
def w222 : W := (0x3fe0000003ffffff * 2^64 + 0x82c160b0582c160b)
def w223 : W := (0x3fe0000003ffffff * 2^64 + 0xcbe5f2f97cbe5f2f)
def w224 : W := (0x3fe0000003ffffff * 2^64 + 0xf2f97cbe5f2f97cb)
def w225 : W := (0x3fe0000003ffffff * 2^64 + 0xfbfdfeff7fbfdfef)
def w226 : W := (0x3fe00007fc000000 * 2^64 + 0x70381c0e070381c0)
def w227 : W := (0x3fe00007fc01ff00 * 2^64 + 0x70381c0e070381c0)
def w228 : W := (0x3fe00007fc01ff00 * 2^64 + 0x793c9e4f2793c9e4)
def w229 : W := (0x3fe00007fffe0000 * 2^64 + 0x241209048241209)
def w230 : W := (0x3fe00007ffffff00 * 2^64 + 0x241209048241209)
def w231 : W := (0x3fe00007ffffffff * 2^64 + 0x82c160b0582c160b)
def w232 : W := (0x3fe00ff800000000 * 2^64 + 0x70381c0e070381c0)
def w233 : W := (0x3fe00ff8000000ff * 2^64 + 0x8000000000000000)
def w234 : W := (0x3fe00ff8000000ff * 2^64 + 0xa412090482412090)
def w235 : W := (0x3fe00ff8000000ff * 2^64 + 0xb41a0d068341a0d0)
def w236 : W := (0x3fe00ff8000000ff * 2^64 + 0xe432190c86432190)
def w237 : W := (0x3fe00ff8000000ff * 2^64 + 0xf0381c0e070381c0)
def w238 : W := (0x3fe00ff8000000ff * 2^64 + 0xf43a1d0e8743a1d0)
def w239 : W := (0x3fe00ff8000000ff * 2^64 + 0xfc3e1f0f87c3e1f0)
def w240 : W := (0x3fe00ff80001ff00 * 2^64 + 0x793c9e4f2793c9e4)
def w241 : W := (0x3fe00ff80001ffff * 2^64 + 0xa412090482412090)
def w242 : W := (0x3fe00ff80001ffff * 2^64 + 0xac160b0582c160b0)
def w243 : W := (0x3fe00ff80001ffff * 2^64 + 0xb41a0d068341a0d0)
def w244 : W := (0x3fe00ff80001ffff * 2^64 + 0xed369b4da6d369b4)
def w245 : W := (0x3fe00ff80001ffff * 2^64 + 0xf43a1d0e8743a1d0)
def w246 : W := (0x3fe00ff80001ffff * 2^64 + 0xf4fa7d3e9f4fa7d3)
def w247 : W := (0x3fe00ff80001ffff * 2^64 + 0xfc3e1f0f87c3e1f0)
def w248 : W := (0x3fe00ff80001ffff * 2^64 + 0xfd3e9f4fa7d3e9f4)
def w249 : W := (0x3fe00ff803fe0000 * 2^64 + 0x241209048241209)
def w250 : W := (0x3fe00ff803fe00ff * 2^64 + 0xa412090482412090)
def w251 : W := (0x3fe00ff803fe00ff * 2^64 + 0xa6532994ca653299)
def w252 : W := (0x3fe00ff803fe00ff * 2^64 + 0xf43a1d0e8743a1d0)
def w253 : W := (0x3fe00ff803fe00ff * 2^64 + 0xf67b3d9ecf67b3d9)
def w254 : W := (0x3fe00ff803ffffff * 2^64 + 0x82c160b0582c160b)
def w255 : W := (0x3fe00ff803ffffff * 2^64 + 0xa412090482412090)
def w256 : W := (0x3fe00ff803ffffff * 2^64 + 0xa6d369b4da6d369b)
def w257 : W := (0x3fe00ff803ffffff * 2^64 + 0xf43a1d0e8743a1d0)
def w258 : W := (0x3fe00ff803ffffff * 2^64 + 0xf6fb7dbedf6fb7db)
def w259 : W := (0x3fe00ffffc0000ff * 2^64 + 0xf43a1d0e8743a1d0)
def w260 : W := (0x3fe00ffffffe0000 * 2^64 + 0x100804020100804)
def w261 : W := (0x3fe00ffffffe0000 * 2^64 + 0x341a0d068341a0d)
def w262 : W := (0x3fe00ffffffe0000 * 2^64 + 0x4120904824120904)
def w263 : W := (0x3fe00ffffffe0000 * 2^64 + 0x71389c4e271389c4)
def w264 : W := (0x3fe00ffffffe00ff * 2^64 + 0x8100804020100804)
def w265 : W := (0x3fe00ffffffe00ff * 2^64 + 0xf53a9d4ea753a9d4)
def w266 : W := (0x3fe00fffffffff00 * 2^64 + 0x100804020100804)
def w267 : W := (0x3fe00fffffffff00 * 2^64 + 0x904824120904824)
def w268 : W := (0x3fe00fffffffff00 * 2^64 + 0x4924924924924924)
def w269 : W := (0x3fe00fffffffff00 * 2^64 + 0x4b65b2d96cb65b2d)
def w270 : W := (0x3fe00fffffffff00 * 2^64 + 0x71389c4e271389c4)
def w271 : W := (0x3fe00fffffffff00 * 2^64 + 0x793c9e4f2793c9e4)
def w272 : W := (0x3fe00fffffffffff * 2^64 + 0x8100804020100804)
def w273 : W := (0x3fe00fffffffffff * 2^64 + 0x83c1e0f0783c1e0f)
def w274 : W := (0x3fe00fffffffffff * 2^64 + 0xc924924924924924)
def w275 : W := (0x3fe00fffffffffff * 2^64 + 0xcbe5f2f97cbe5f2f)
def w276 : W := (0x3fe00fffffffffff * 2^64 + 0xfd3e9f4fa7d3e9f4)
def w277 : W := (0x3ffff00000000000 * 2^64 + 0x0)
def w278 : W := (0x3ffff00000000000 * 2^64 + 0xe070381c0e07038)
def w279 : W := (0x3ffff00000000000 * 2^64 + 0x70381c0e070381c0)
def w280 : W := (0x3ffff00000000000 * 2^64 + 0x7e3f1f8fc7e3f1f8)
def w281 : W := (0x3ffff000000000ff * 2^64 + 0x8e070381c0e07038)
def w282 : W := (0x3ffff000000000ff * 2^64 + 0xf0381c0e070381c0)
def w283 : W := (0x3ffff0000001ff00 * 2^64 + 0x0)
def w284 : W := (0x3ffff0000001ff00 * 2^64 + 0xe070381c0e07038)
def w285 : W := (0x3ffff0000001ff00 * 2^64 + 0x4924924924924924)
def w286 : W := (0x3ffff0000001ff00 * 2^64 + 0x4f2793c9e4f2793c)
def w287 : W := (0x3ffff0000001ff00 * 2^64 + 0x70381c0e070381c0)
def w288 : W := (0x3ffff0000001ff00 * 2^64 + 0x793c9e4f2793c9e4)
def w289 : W := (0x3ffff0000001ff00 * 2^64 + 0x7f3f9fcfe7f3f9fc)
def w290 : W := (0x3ffff0000001ffff * 2^64 + 0x80c06030180c0603)
def w291 : W := (0x3ffff00003fe0000 * 2^64 + 0x0)
def w292 : W := (0x3ffff00003fe0000 * 2^64 + 0x241209048241209)
def w293 : W := (0x3ffff00003fe0000 * 2^64 + 0x6432190c8643219)
def w294 : W := (0x3ffff00003fe0000 * 2^64 + 0xa45229148a45229)
def w295 : W := (0x3ffff00003fe0000 * 2^64 + 0xe070381c0e07038)
def w296 : W := (0x3ffff00003fe0000 * 2^64 + 0xe472391c8e47239)
def w297 : W := (0x3ffff00003fe0000 * 2^64 + 0x7e7f3f9fcfe7f3f9)
def w298 : W := (0x3ffff00003fe00ff * 2^64 + 0x8241209048241209)
def w299 : W := (0x3ffff00003fe00ff * 2^64 + 0x8e472391c8e47239)
def w300 : W := (0x3ffff00003ffff00 * 2^64 + 0x0)
def w301 : W := (0x3ffff00003ffff00 * 2^64 + 0x241209048241209)
def w302 : W := (0x3ffff00003ffff00 * 2^64 + 0xe472391c8e47239)
def w303 : W := (0x3ffff00003ffff00 * 2^64 + 0x4f2793c9e4f2793c)
def w304 : W := (0x3ffff00003ffff00 * 2^64 + 0x4f67b3d9ecf67b3d)
def w305 : W := (0x3ffff00003ffffff * 2^64 + 0x82c160b0582c160b)
def w306 : W := (0x3ffff00003ffffff * 2^64 + 0x8e472391c8e47239)
def w307 : W := (0x3ffff00003ffffff * 2^64 + 0x8ec763b1d8ec763b)
def w308 : W := (0x3ffff007fc000000 * 2^64 + 0x0)
def w309 : W := (0x3ffff007fc000000 * 2^64 + 0x1088442211088442)
def w310 : W := (0x3ffff007fc000000 * 2^64 + 0x30984c26130984c2)
def w311 : W := (0x3ffff007fc000000 * 2^64 + 0x50a8542a150a8542)
def w312 : W := (0x3ffff007fc000000 * 2^64 + 0x70381c0e070381c0)
def w313 : W := (0x3ffff007fc000000 * 2^64 + 0x70b85c2e170b85c2)
def w314 : W := (0x3ffff007fc000000 * 2^64 + 0x7ebf5fafd7ebf5fa)
def w315 : W := (0x3ffff007fc0000ff * 2^64 + 0x9088442211088442)
def w316 : W := (0x3ffff007fc0000ff * 2^64 + 0xf0b85c2e170b85c2)
def w317 : W := (0x3ffff007fc01ff00 * 2^64 + 0x0)
def w318 : W := (0x3ffff007fc01ff00 * 2^64 + 0x1088442211088442)
def w319 : W := (0x3ffff007fc01ff00 * 2^64 + 0x70b85c2e170b85c2)
def w320 : W := (0x3ffff007fc01ff00 * 2^64 + 0x793c9e4f2793c9e4)
def w321 : W := (0x3ffff007fc01ff00 * 2^64 + 0x79bcde6f379bcde6)
def w322 : W := (0x3ffff007fc01ffff * 2^64 + 0x90c86432190c8643)
def w323 : W := (0x3ffff007fc01ffff * 2^64 + 0xf0b85c2e170b85c2)
def w324 : W := (0x3ffff007fc01ffff * 2^64 + 0xf0f87c3e1f0f87c3)
def w325 : W := (0x3ffff007fffe0000 * 2^64 + 0x0)
def w326 : W := (0x3ffff007fffe0000 * 2^64 + 0x241209048241209)
def w327 : W := (0x3ffff007fffe0000 * 2^64 + 0xe472391c8e47239)
def w328 : W := (0x3ffff007fffe0000 * 2^64 + 0x1088442211088442)
def w329 : W := (0x3ffff007fffe0000 * 2^64 + 0x12c964b2592c964b)
def w330 : W := (0x3ffff007fffe0000 * 2^64 + 0x1ecf67b3d9ecf67b)
def w331 : W := (0x3ffff007fffe0000 * 2^64 + 0x70b85c2e170b85c2)
def w332 : W := (0x3ffff007fffe0000 * 2^64 + 0x72f97cbe5f2f97cb)
def w333 : W := (0x3ffff007fffe0000 * 2^64 + 0x7eff7fbfdfeff7fb)
def w334 : W := (0x3ffff007ffffffff * 2^64 + 0x82c160b0582c160b)
def w335 : W := (0x3ffff007ffffffff * 2^64 + 0x90c86432190c8643)
def w336 : W := (0x3ffff007ffffffff * 2^64 + 0x92c964b2592c964b)
def w337 : W := (0x3ffffff8000000ff * 2^64 + 0xa412090482412090)
def w338 : W := (0x3ffffff8000000ff * 2^64 + 0xae170b85c2e170b8)
def w339 : W := (0x3ffffff8000000ff * 2^64 + 0xf43a1d0e8743a1d0)
def w340 : W := (0x3ffffff8000000ff * 2^64 + 0xfe3f1f8fc7e3f1f8)
def w341 : W := (0x3ffffff80001ffff * 2^64 + 0xa412090482412090)
def w342 : W := (0x3ffffff80001ffff * 2^64 + 0xae170b85c2e170b8)
def w343 : W := (0x3ffffff80001ffff * 2^64 + 0xef379bcde6f379bc)
def w344 : W := (0x3ffffff80001ffff * 2^64 + 0xf43a1d0e8743a1d0)
def w345 : W := (0x3ffffff80001ffff * 2^64 + 0xfd3e9f4fa7d3e9f4)
def w346 : W := (0x3ffffff80001ffff * 2^64 + 0xff3f9fcfe7f3f9fc)
def w347 : W := (0x3ffffff803fe0000 * 2^64 + 0xe472391c8e47239)
def w348 : W := (0x3ffffff803fe00ff * 2^64 + 0xae170b85c2e170b8)
def w349 : W := (0x3ffffff803fe00ff * 2^64 + 0xae572b95cae572b9)
def w350 : W := (0x3ffffffffc000000 * 2^64 + 0x70b85c2e170b85c2)
def w351 : W := (0x3ffffffffc0000ff * 2^64 + 0xf43a1d0e8743a1d0)
def w352 : W := (0x3ffffffffc0000ff * 2^64 + 0xf4ba5d2e974ba5d2)
def w353 : W := (0x3ffffffffffe0000 * 2^64 + 0x100804020100804)
def w354 : W := (0x3ffffffffffe0000 * 2^64 + 0xf0783c1e0f0783c)
def w355 : W := (0x3ffffffffffe0000 * 2^64 + 0xf47a3d1e8f47a3d)
def w356 : W := (0x3ffffffffffe0000 * 2^64 + 0x71389c4e271389c4)
def w357 : W := (0x3ffffffffffe0000 * 2^64 + 0x71b8dc6e371b8dc6)
def w358 : W := (0x3fffffffffffff00 * 2^64 + 0x100804020100804)
def w359 : W := (0x3fffffffffffff00 * 2^64 + 0xf0783c1e0f0783c)
def w360 : W := (0x3fffffffffffff00 * 2^64 + 0x4924924924924924)
def w361 : W := (0x3fffffffffffff00 * 2^64 + 0x4f2793c9e4f2793c)
def w362 : W := (0x3fffffffffffff00 * 2^64 + 0x4f67b3d9ecf67b3d)
def w363 : W := (0x3fffffffffffff00 * 2^64 + 0x71389c4e271389c4)
def w364 : W := (0x3fffffffffffff00 * 2^64 + 0x793c9e4f2793c9e4)
def w365 : W := (0x3fffffffffffff00 * 2^64 + 0x79bcde6f379bcde6)
def t2 := (n (n (n (n z [w38,w336,w358] z) [w38,w336,w360] z) [w55,w336,w341] (n (n z [w63,w336,w337] z) [w131,w266,w336] z)) [w131,w268,w336] (n (n (n z [w137,w260,w336] z) [w156,w241,w336] z) [w162,w234,w336] (n z [w165,w234,w336] z)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht2 : t2.all (blocked 1 z) = true := by
  decide +kernel
theorem s2 : sound 2 t2 := layer_sound (empty_sound 1) ht2
def t3aa := (n (n (n (n (n z [w17,w38,w336,w353] z) [w17,w55,w334,w351] (n z [w17,w55,w335,w348] z)) [w17,w55,w336,w337] (n (n z [w17,w121,w260,w348] z) [w17,w131,w260,w336] (n z [w17,w134,w260,w335] z))) [w17,w156,w222,w351] (n (n (n z [w17,w156,w234,w336] z) [w17,w156,w238,w334] (n z [w22,w55,w292,w352] z)) [w22,w55,w296,w350] (n (n z [w22,w55,w309,w349] z) [w22,w55,w313,w347] (n z [w22,w105,w260,w349] z)))) [w22,w156,w205,w352] (n (n (n (n z [w23,w38,w63,w325] z) [w23,w38,w329,w360] (n z [w23,w63,w329,w337] z)) [w23,w131,w268,w329] (n (n z [w23,w165,w234,w329] z) [w38,w55,w121,w300] (n z [w38,w55,w222,w317] z))) [w38,w55,w283,w336] (n (n (n z [w38,w55,w285,w336] z) [w38,w55,w303,w335] (n z [w38,w55,w306,w323] z)) [w38,w55,w320,w334] (n (n z [w38,w63,w121,w291] z) [w38,w63,w222,w308] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht3aa : t3aa.all (blocked 2 t2) = true := by
  decide +kernel
def t3ab := (n (n (n (n (n z [w38,w63,w295,w335] z) [w38,w63,w312,w334] (n z [w38,w64,w296,w323] z)) [w38,w64,w306,w313] (n (n z [w38,w69,w266,w336] z) [w38,w69,w268,w336] (n z [w38,w73,w268,w335] z))) [w38,w80,w260,w336] (n (n (n z [w38,w87,w260,w336] z) [w38,w91,w260,w335] (n z [w38,w103,w222,w266] z)) [w38,w103,w222,w268] (n (n z [w38,w105,w222,w358] z) [w38,w105,w222,w360] (n z [w38,w121,w162,w204] z)))) [w38,w121,w165,w204] (n (n (n (n z [w38,w121,w205,w358] z) [w38,w121,w205,w360] (n z [w38,w156,w184,w336] z)) [w38,w156,w189,w336] (n (n z [w38,w156,w195,w334] z) [w38,w162,w173,w336] (n z [w38,w165,w173,w336] z))) [w38,w165,w177,w334] (n (n (n z [w44,w55,w296,w313] z) [w46,w64,w296,w313] (n z [w47,w64,w296,w313] z)) [w55,w69,w241,w336] (n (n z [w55,w80,w234,w336] z) [w55,w87,w234,w336] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht3ab : t3ab.all (blocked 2 t2) = true := by
  decide +kernel
def t3a := (n t3aa [w38,w63,w277,w336] t3ab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht3a : t3a.all (blocked 2 t2) = true := by
  simp only [t3a, ReplayTree.all, n, ht3aa, ht3ab, Bool.true_and, Bool.and_true]
  decide +kernel
def t3ba := (n (n (n (n (n z [w55,w93,w205,w352] z) [w55,w103,w222,w241] (n z [w55,w103,w222,w245] z)) [w55,w105,w134,w219] (n (n z [w55,w105,w197,w349] z) [w55,w105,w222,w341] (n z [w55,w111,w222,w238] z))) [w55,w114,w238,w334] (n (n (n z [w55,w118,w205,w238] z) [w55,w121,w134,w212] (n z [w55,w121,w137,w204] z)) [w55,w121,w139,w204] (n (n z [w55,w121,w205,w341] z) [w55,w131,w184,w336] (n z [w55,w131,w189,w336] z)))) [w55,w134,w214,w335] (n (n (n (n z [w55,w137,w173,w336] z) [w55,w147,w195,w334] (n z [w60,w103,w222,w238] z)) [w60,w121,w134,w204] (n (n z [w63,w69,w234,w336] z) [w63,w73,w250,w335] (n z [w63,w103,w222,w234] z))) [w63,w105,w222,w337] (n (n (n z [w63,w121,w131,w204] z) [w63,w121,w205,w337] (n z [w63,w131,w173,w336] z)) [w63,w147,w177,w334] (n (n z [w73,w105,w256,w272] z) [w73,w105,w256,w274] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht3ba : t3ba.all (blocked 2 t2) = true := by
  decide +kernel
def t3bb := (n (n (n (n (n z [w73,w121,w250,w268] z) [w91,w121,w250,w260] (n z [w105,w131,w222,w266] z)) [w105,w131,w222,w268] (n (n z [w105,w134,w222,w272] z) [w105,w156,w222,w241] (n z [w105,w156,w222,w245] z))) [w105,w162,w222,w238] (n (n (n z [w105,w165,w222,w234] z) [w121,w131,w205,w268] (n z [w121,w134,w205,w266] z)) [w121,w134,w222,w266] (n (n z [w121,w134,w251,w268] z) [w121,w137,w205,w260] z))) [w121,w139,w205,w260] (n (n (n (n z [w121,w144,w251,w260] z) [w121,w144,w260,w349] (n z [w121,w162,w205,w234] z)) [w121,w162,w222,w238] (n (n z [w121,w165,w205,w234] z) [w121,w168,w205,w238] (n z [w147,w156,w195,w222] z))) [w147,w165,w177,w222] (n (n (n z [w149,w156,w222,w248] z) [w149,w165,w222,w238] (n z [w154,w168,w177,w205] z)) [w154,w170,w177,w205] (n (n z [w155,w168,w177,w205] z) [w156,w222,w248,w352] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht3bb : t3bb.all (blocked 2 t2) = true := by
  decide +kernel
def t3b := (n t3ba [w73,w105,w258,w272] t3bb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht3b : t3b.all (blocked 2 t2) = true := by
  simp only [t3b, ReplayTree.all, n, ht3ba, ht3bb, Bool.true_and, Bool.and_true]
  decide +kernel
def t3 := (n t3a [w55,w91,w250,w335] t3b)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht3 : t3.all (blocked 2 t2) = true := by
  simp only [t3, ReplayTree.all, n, ht3a, ht3b, Bool.true_and, Bool.and_true]
  decide +kernel
theorem s3 : sound 3 t3 := layer_sound s2 ht3
def t4aaaaa := (n (n (n (n (n z [w13,w37,w55,w296,w313] z) [w13,w38,w58,w296,w313] (n z [w13,w55,w103,w222,w238] z)) [w13,w55,w121,w134,w204] (n (n z [w13,w105,w156,w222,w238] z) [w13,w121,w134,w205,w260] (n z [w17,w23,w38,w55,w325] z))) [w17,w23,w38,w329,w353] (n (n (n z [w17,w23,w38,w330,w353] z) [w17,w23,w38,w332,w353] (n z [w17,w23,w38,w333,w353] z)) [w17,w23,w55,w326,w351] (n (n z [w17,w23,w55,w328,w348] z) [w17,w23,w55,w329,w337] z))) [w17,w23,w105,w260,w348] (n (n (n (n z [w17,w23,w131,w260,w329] z) [w17,w23,w134,w260,w328] (n z [w17,w23,w156,w205,w351] z)) [w17,w23,w156,w234,w329] (n (n z [w17,w23,w156,w238,w326] z) [w17,w38,w55,w121,w291] z)) [w17,w38,w55,w222,w308] (n (n (n z [w17,w38,w55,w277,w336] z) [w17,w38,w55,w295,w335] (n z [w17,w38,w55,w312,w334] z)) [w17,w38,w69,w260,w336] (n (n z [w17,w38,w73,w260,w335] z) [w17,w38,w103,w222,w260] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aaaaa : t4aaaaa.all (blocked 3 t3) = true := by
  decide +kernel
def t4aaaab := (n (n (n (n (n z [w17,w38,w121,w156,w204] z) [w17,w38,w121,w205,w353] (n z [w17,w38,w121,w260,w295] z)) [w17,w38,w121,w296,w353] (n (n z [w17,w38,w156,w173,w336] z) [w17,w38,w156,w177,w334] z)) [w17,w38,w156,w222,w312] (n (n (n z [w17,w38,w222,w313,w353] z) [w17,w47,w58,w296,w313] (n z [w17,w55,w69,w222,w259] z)) [w17,w55,w69,w231,w238] (n (n z [w17,w55,w69,w234,w336] z) [w17,w55,w73,w250,w335] z))) [w17,w55,w103,w222,w234] (n (n (n (n z [w17,w55,w103,w222,w238] z) [w17,w55,w103,w222,w351] (n z [w17,w55,w103,w238,w334] z)) [w17,w55,w105,w220,w348] (n (n z [w17,w55,w105,w222,w337] z) [w17,w55,w105,w305,w339] z)) [w17,w55,w119,w205,w351] (n (n (n z [w17,w55,w121,w131,w204] z) [w17,w55,w121,w134,w204] (n z [w17,w55,w121,w145,w173] z)) [w17,w55,w121,w204,w348] (n (n z [w17,w55,w121,w205,w337] z) [w17,w55,w127,w134,w173] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aaaab : t4aaaab.all (blocked 3 t3) = true := by
  decide +kernel
def t4aaaa := (n t4aaaaa [w17,w38,w105,w222,w353] t4aaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aaaa : t4aaaa.all (blocked 3 t3) = true := by
  simp only [t4aaaa, ReplayTree.all, n, ht4aaaaa, ht4aaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4aaaba := (n (n (n (n (n z [w17,w55,w134,w204,w335] z) [w17,w55,w147,w177,w334] (n z [w17,w55,w205,w322,w338] z)) [w17,w73,w105,w256,w264] (n (n z [w17,w73,w121,w250,w260] z) [w17,w103,w156,w222,w238] (n z [w17,w105,w131,w222,w260] z))) [w17,w105,w134,w220,w260] (n (n (n z [w17,w105,w134,w222,w264] z) [w17,w105,w156,w222,w234] (n z [w17,w105,w156,w222,w238] z)) [w17,w105,w156,w222,w339] (n (n z [w17,w105,w156,w238,w305] z) [w17,w105,w157,w222,w238] z))) [w17,w107,w156,w222,w238] (n (n (n (n z [w17,w119,w156,w205,w238] z) [w17,w121,w131,w205,w260] (n z [w17,w121,w134,w204,w260] z)) [w17,w121,w134,w205,w260] (n (n z [w17,w121,w134,w205,w262] z) [w17,w121,w134,w210,w260] z)) [w17,w121,w134,w222,w260] (n (n (n z [w17,w121,w134,w251,w260] z) [w17,w121,w134,w260,w296] (n z [w17,w121,w134,w260,w329] z)) [w17,w121,w134,w260,w336] (n (n z [w17,w121,w134,w260,w349] z) [w17,w121,w156,w205,w234] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aaaba : t4aaaba.all (blocked 3 t3) = true := by
  decide +kernel
def t4aaabb := (n (n (n (n (n z [w17,w121,w160,w205,w238] z) [w17,w121,w205,w260,w338] (n z [w17,w134,w205,w260,w322] z)) [w17,w147,w156,w177,w222] (n (n z [w17,w149,w156,w222,w238] z) [w17,w154,w160,w177,w205] z)) [w17,w156,w222,w238,w313] (n (n (n z [w17,w156,w222,w238,w329] z) [w17,w156,w222,w238,w336] (n z [w17,w156,w222,w238,w352] z)) [w22,w36,w55,w296,w313] (n (n z [w22,w38,w55,w292,w313] z) [w22,w38,w55,w296,w309] z))) [w22,w38,w55,w296,w313] (n (n (n (n z [w22,w38,w55,w296,w323] z) [w22,w38,w55,w306,w313] (n z [w22,w38,w64,w296,w313] z)) [w22,w38,w105,w260,w296] (n (n z [w22,w38,w156,w205,w313] z) [w22,w46,w55,w296,w313] z)) [w22,w47,w55,w296,w313] (n (n (n z [w22,w55,w69,w205,w352] z) [w22,w55,w73,w205,w350] (n z [w22,w55,w73,w249,w313] z)) [w22,w55,w73,w251,w309] (n (n z [w22,w55,w103,w205,w238] z) [w22,w55,w105,w134,w204] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aaabb : t4aaabb.all (blocked 3 t3) = true := by
  decide +kernel
def t4aaab := (n t4aaaba [w17,w121,w156,w222,w238] t4aaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aaab : t4aaab.all (blocked 3 t3) = true := by
  simp only [t4aaab, ReplayTree.all, n, ht4aaaba, ht4aaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4aaa := (n t4aaaa [w17,w55,w131,w173,w336] t4aaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aaa : t4aaa.all (blocked 3 t3) = true := by
  simp only [t4aaa, ReplayTree.all, n, ht4aaaa, ht4aaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4aabaa := (n (n (n (n (n z [w22,w55,w105,w177,w347] z) [w22,w55,w105,w232,w296] (n z [w22,w55,w105,w238,w292] z)) [w22,w55,w128,w205,w313] (n (n z [w22,w55,w134,w205,w309] z) [w22,w55,w134,w296,w313] (n z [w22,w55,w146,w177,w296] z))) [w22,w55,w149,w177,w292] (n (n (n z [w22,w55,w149,w296,w313] z) [w22,w55,w238,w296,w313] (n z [w22,w55,w251,w296,w313] z)) [w22,w55,w296,w313,w349] (n (n z [w22,w55,w296,w313,w352] z) [w22,w73,w105,w251,w260] z))) [w22,w105,w134,w205,w260] (n (n (n (n z [w22,w105,w156,w205,w238] z) [w22,w149,w156,w177,w205] (n z [w23,w38,w55,w285,w329] z)) [w23,w38,w55,w302,w319] (n (n z [w23,w38,w55,w303,w328] z) [w23,w38,w55,w320,w326] z)) [w23,w38,w60,w292,w313] (n (n (n z [w23,w38,w60,w296,w309] z) [w23,w38,w60,w296,w313] (n z [w23,w38,w60,w296,w319] z)) [w23,w38,w60,w302,w313] (n (n z [w23,w38,w63,w103,w204] z) [w23,w38,w63,w105,w291] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aabaa : t4aabaa.all (blocked 3 t3) = true := by
  decide +kernel
def t4aabab := (n (n (n (n (n z [w23,w38,w63,w277,w329] z) [w23,w38,w63,w292,w309] (n z [w23,w38,w63,w295,w328] z)) [w23,w38,w63,w296,w328] (n (n z [w23,w38,w63,w312,w326] z) [w23,w38,w63,w313,w326] z)) [w23,w38,w64,w296,w313] (n (n (n z [w23,w38,w69,w268,w329] z) [w23,w38,w73,w268,w328] (n z [w23,w38,w87,w260,w329] z)) [w23,w38,w91,w260,w328] (n (n z [w23,w38,w91,w261,w328] z) [w23,w38,w103,w205,w268] z))) [w23,w38,w105,w165,w204] (n (n (n (n z [w23,w38,w105,w205,w360] z) [w23,w38,w105,w266,w296] (n z [w23,w38,w105,w268,w292] z)) [w23,w38,w156,w189,w329] (n (n z [w23,w38,w156,w195,w326] z) [w23,w38,w159,w195,w326] z)) [w23,w38,w162,w205,w313] (n (n (n z [w23,w38,w165,w173,w329] z) [w23,w38,w165,w177,w326] (n z [w23,w38,w165,w205,w309] z)) [w23,w46,w55,w292,w313] (n (n z [w23,w46,w55,w296,w309] z) [w23,w46,w55,w296,w313] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aabab : t4aabab.all (blocked 3 t3) = true := by
  decide +kernel
def t4aaba := (n t4aabaa [w23,w38,w63,w205,w308] t4aabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aaba : t4aaba.all (blocked 3 t3) = true := by
  simp only [t4aaba, ReplayTree.all, n, ht4aabaa, ht4aabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4aabba := (n (n (n (n (n z [w23,w46,w55,w302,w313] z) [w23,w46,w60,w296,w313] (n z [w23,w46,w105,w260,w296] z)) [w23,w46,w156,w205,w313] (n (n z [w23,w48,w55,w296,w313] z) [w23,w49,w55,w296,w313] (n z [w23,w50,w55,w292,w352] z))) [w23,w50,w55,w296,w350] (n (n (n z [w23,w50,w55,w309,w349] z) [w23,w50,w55,w313,w347] (n z [w23,w50,w105,w260,w349] z)) [w23,w50,w156,w205,w352] (n (n z [w23,w55,w87,w234,w329] z) [w23,w55,w91,w250,w328] z))) [w23,w55,w103,w205,w245] (n (n (n (n z [w23,w55,w105,w134,w212] z) [w23,w55,w105,w139,w204] (n z [w23,w55,w105,w245,w292] z)) [w23,w55,w111,w205,w238] (n (n z [w23,w55,w114,w238,w326] z) [w23,w55,w131,w189,w329] z)) [w23,w55,w134,w214,w328] (n (n (n z [w23,w55,w139,w205,w309] z) [w23,w55,w139,w296,w313] (n z [w23,w55,w139,w302,w313] z)) [w23,w55,w144,w251,w309] (n (n z [w23,w55,w144,w309,w349] z) [w23,w55,w147,w195,w326] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aabba : t4aabba.all (blocked 3 t3) = true := by
  decide +kernel
def t4aabbb := (n (n (n (n (n z [w23,w55,w245,w296,w313] z) [w23,w55,w245,w296,w319] (n z [w23,w55,w248,w292,w352] z)) [w23,w60,w103,w205,w238] (n (n z [w23,w60,w105,w134,w204] z) [w23,w60,w105,w238,w292] z)) [w23,w60,w134,w205,w309] (n (n (n z [w23,w60,w134,w296,w313] z) [w23,w60,w238,w296,w313] (n z [w23,w63,w69,w234,w329] z)) [w23,w63,w73,w250,w328] (n (n z [w23,w63,w103,w205,w234] z) [w23,w63,w105,w131,w204] z))) [w23,w63,w105,w205,w337] (n (n (n (n z [w23,w63,w105,w234,w292] z) [w23,w63,w131,w173,w329] (n z [w23,w63,w131,w205,w309] z)) [w23,w63,w134,w251,w309] (n (n z [w23,w63,w147,w177,w326] z) [w23,w63,w149,w238,w292] z)) [w23,w73,w105,w250,w268] (n (n (n z [w23,w91,w105,w250,w260] z) [w23,w91,w105,w250,w261] (n z [w23,w91,w105,w252,w261] z)) [w23,w91,w125,w238,w261] (n (n z [w23,w105,w131,w205,w268] z) [w23,w105,w134,w205,w266] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aabbb : t4aabbb.all (blocked 3 t3) = true := by
  decide +kernel
def t4aabb := (n t4aabba [w23,w55,w149,w248,w292] t4aabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aabb : t4aabb.all (blocked 3 t3) = true := by
  simp only [t4aabb, ReplayTree.all, n, ht4aabba, ht4aabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4aab := (n t4aaba [w23,w46,w55,w296,w319] t4aabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aab : t4aab.all (blocked 3 t3) = true := by
  simp only [t4aab, ReplayTree.all, n, ht4aaba, ht4aabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4aa := (n t4aaa [w22,w55,w105,w173,w349] t4aab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aa : t4aa.all (blocked 3 t3) = true := by
  simp only [t4aa, ReplayTree.all, n, ht4aaa, ht4aab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4abaaa := (n (n (n (n (n z [w23,w105,w134,w251,w268] z) [w23,w105,w139,w205,w260] (n z [w23,w105,w144,w251,w260] z)) [w23,w105,w144,w260,w349] (n (n z [w23,w105,w156,w205,w245] z) [w23,w105,w162,w205,w238] (n z [w23,w105,w165,w205,w234] z))) [w23,w121,w162,w205,w238] (n (n (n z [w23,w134,w159,w195,w229] z) [w23,w147,w156,w195,w205] (n z [w23,w147,w159,w195,w205] z)) [w23,w147,w165,w177,w205] (n (n z [w23,w148,w159,w195,w205] z) [w23,w149,w156,w205,w248] z))) [w23,w149,w165,w205,w238] (n (n (n (n z [w23,w156,w205,w248,w352] z) [w26,w47,w55,w296,w313] (n z [w27,w46,w55,w296,w313] z)) [w38,w55,w69,w184,w336] (n (n z [w38,w55,w69,w189,w336] z) [w38,w55,w69,w195,w231] z)) [w38,w55,w73,w105,w219] (n (n (n z [w38,w55,w73,w121,w212] z) [w38,w55,w73,w214,w335] (n z [w38,w55,w73,w221,w323] z)) [w38,w55,w80,w121,w204] (n (n z [w38,w55,w80,w173,w336] z) [w38,w55,w84,w121,w204] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4abaaa : t4abaaa.all (blocked 3 t3) = true := by
  decide +kernel
def t4abaab := (n (n (n (n (n z [w38,w55,w87,w173,w336] z) [w38,w55,w91,w121,w204] (n z [w38,w55,w91,w127,w173] z)) [w38,w55,w91,w204,w335] (n (n z [w38,w55,w93,w205,w313] z) [w38,w55,w95,w205,w323] z)) [w38,w55,w103,w184,w222] (n (n (n z [w38,w55,w103,w189,w222] z) [w38,w55,w103,w192,w222] (n z [w38,w55,w103,w195,w222] z)) [w38,w55,w103,w195,w334] (n (n z [w38,w55,w103,w222,w248] z) [w38,w55,w103,w222,w271] z))) [w38,w55,w103,w222,w320] (n (n (n (n z [w38,w55,w105,w197,w296] z) [w38,w55,w105,w200,w306] (n z [w38,w55,w105,w220,w303] z)) [w38,w55,w105,w222,w283] (n (n z [w38,w55,w105,w222,w285] z) [w38,w55,w105,w288,w305] z)) [w38,w55,w111,w177,w222] (n (n (n z [w38,w55,w114,w177,w334] z) [w38,w55,w118,w177,w205] (n z [w38,w55,w119,w205,w320] z)) [w38,w55,w120,w177,w306] (n (n z [w38,w55,w121,w144,w204] z) [w38,w55,w121,w166,w204] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4abaab : t4abaab.all (blocked 3 t3) = true := by
  decide +kernel
def t4abaa := (n t4abaaa [w38,w55,w87,w121,w204] t4abaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4abaa : t4abaa.all (blocked 3 t3) = true := by
  simp only [t4abaa, ReplayTree.all, n, ht4abaaa, ht4abaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4ababa := (n (n (n (n (n z [w38,w55,w121,w205,w283] z) [w38,w55,w121,w205,w285] (n z [w38,w55,w121,w287,w301] z)) [w38,w55,w205,w286,w322] (n (n z [w38,w55,w222,w284,w318] z) [w38,w60,w73,w121,w204] (n z [w38,w60,w103,w177,w222] z))) [w38,w60,w121,w296,w313] (n (n (n z [w38,w60,w222,w296,w313] z) [w38,w63,w69,w121,w204] (n z [w38,w63,w69,w173,w336] z)) [w38,w63,w69,w177,w231] (n (n z [w38,w63,w73,w105,w219] z) [w38,w63,w73,w121,w204] z))) [w38,w63,w73,w121,w212] (n (n (n (n z [w38,w63,w73,w127,w173] z) [w38,w63,w73,w204,w335] (n z [w38,w63,w91,w121,w204] z)) [w38,w63,w103,w173,w222] (n (n z [w38,w63,w103,w177,w222] z) [w38,w63,w103,w177,w334] z)) [w38,w63,w103,w195,w222] (n (n (n z [w38,w63,w103,w222,w238] z) [w38,w63,w103,w222,w263] (n z [w38,w63,w103,w222,w271] z)) [w38,w63,w103,w222,w312] (n (n z [w38,w63,w105,w220,w295] z) [w38,w63,w105,w222,w277] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4ababa : t4ababa.all (blocked 3 t3) = true := by
  decide +kernel
def t4ababb := (n (n (n (n (n z [w38,w63,w111,w177,w222] z) [w38,w63,w118,w177,w205] (n z [w38,w63,w119,w205,w312] z)) [w38,w63,w121,w134,w204] (n (n z [w38,w63,w121,w158,w204] z) [w38,w63,w121,w166,w204] z)) [w38,w63,w121,w204,w295] (n (n (n z [w38,w63,w121,w205,w277] z) [w38,w63,w121,w263,w295] (n z [w38,w63,w121,w279,w292] z)) [w38,w63,w121,w292,w313] (n (n z [w38,w63,w121,w296,w357] z) [w38,w63,w158,w222,w312] z))) [w38,w63,w205,w278,w322] (n (n (n (n z [w38,w63,w222,w278,w309] z) [w38,w63,w222,w296,w309] (n z [w38,w63,w222,w313,w355] z)) [w38,w63,w296,w313,w336] (n (n z [w38,w64,w73,w205,w323] z) [w38,w64,w73,w221,w313] z)) [w38,w64,w95,w205,w313] (n (n (n z [w38,w64,w105,w177,w306] z) [w38,w64,w105,w200,w296] (n z [w38,w64,w120,w177,w296] z)) [w38,w69,w105,w222,w266] (n (n z [w38,w69,w105,w222,w268] z) [w38,w69,w121,w205,w268] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4ababb : t4ababb.all (blocked 3 t3) = true := by
  decide +kernel
def t4abab := (n t4ababa [w38,w63,w105,w279,w305] t4ababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4abab : t4abab.all (blocked 3 t3) = true := by
  simp only [t4abab, ReplayTree.all, n, ht4ababa, ht4ababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4aba := (n t4abaa [w38,w55,w121,w204,w303] t4abab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aba : t4aba.all (blocked 3 t3) = true := by
  simp only [t4aba, ReplayTree.all, n, ht4abaa, ht4abab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4abbaa := (n (n (n (n (n z [w38,w73,w105,w222,w266] z) [w38,w73,w105,w222,w267] (n z [w38,w73,w105,w222,w268] z)) [w38,w73,w105,w222,w272] (n (n z [w38,w73,w105,w222,w274] z) [w38,w73,w105,w266,w336] (n z [w38,w73,w105,w268,w336] z))) [w38,w73,w121,w204,w268] (n (n (n z [w38,w73,w121,w205,w266] z) [w38,w73,w121,w205,w268] (n z [w38,w73,w121,w222,w266] z)) [w38,w73,w121,w222,w268] (n (n z [w38,w73,w121,w251,w268] z) [w38,w73,w121,w268,w329] z))) [w38,w73,w121,w268,w336] (n (n (n (n z [w38,w73,w205,w268,w322] z) [w38,w73,w222,w266,w313] (n z [w38,w73,w222,w266,w318] z)) [w38,w73,w222,w268,w309] (n (n z [w38,w80,w121,w205,w260] z) [w38,w84,w121,w205,w260] z)) [w38,w87,w105,w222,w260] (n (n (n z [w38,w87,w121,w205,w260] z) [w38,w91,w105,w220,w260] (n z [w38,w91,w105,w222,w266] z)) [w38,w91,w105,w222,w268] (n (n z [w38,w91,w121,w204,w260] z) [w38,w91,w121,w205,w260] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4abbaa : t4abbaa.all (blocked 3 t3) = true := by
  decide +kernel
def t4abbab := (n (n (n (n (n z [w38,w91,w121,w205,w268] z) [w38,w91,w121,w210,w260] (n z [w38,w91,w121,w222,w260] z)) [w38,w91,w121,w251,w260] (n (n z [w38,w91,w121,w260,w296] z) [w38,w91,w121,w260,w329] z)) [w38,w91,w121,w260,w336] (n (n (n z [w38,w91,w205,w260,w322] z) [w38,w103,w156,w195,w222] (n z [w38,w103,w158,w222,w271] z)) [w38,w103,w165,w177,w222] (n (n z [w38,w103,w166,w222,w271] z) [w38,w105,w134,w222,w266] z))) [w38,w105,w134,w222,w268] (n (n (n (n z [w38,w105,w156,w184,w222] z) [w38,w105,w156,w189,w222] (n z [w38,w105,w156,w192,w222] z)) [w38,w105,w156,w195,w222] (n (n z [w38,w105,w156,w195,w305] z) [w38,w105,w156,w222,w248] z)) [w38,w105,w156,w222,w271] (n (n (n z [w38,w105,w156,w222,w288] z) [w38,w105,w156,w222,w364] (n z [w38,w105,w157,w195,w222] z)) [w38,w105,w158,w220,w271] (n (n z [w38,w105,w158,w222,w266] z) [w38,w105,w158,w222,w268] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4abbab : t4abbab.all (blocked 3 t3) = true := by
  decide +kernel
def t4abba := (n t4abbaa [w38,w91,w121,w205,w262] t4abbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4abba : t4abba.all (blocked 3 t3) = true := by
  simp only [t4abba, ReplayTree.all, n, ht4abbaa, ht4abbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4abbba := (n (n (n (n (n z [w38,w105,w158,w222,w271] z) [w38,w105,w162,w177,w222] (n z [w38,w105,w163,w222,w270] z)) [w38,w105,w165,w173,w222] (n (n z [w38,w105,w165,w177,w222] z) [w38,w105,w165,w177,w305] (n z [w38,w105,w165,w195,w222] z))) [w38,w105,w165,w222,w238] (n (n (n z [w38,w105,w165,w222,w263] z) [w38,w105,w165,w222,w271] (n z [w38,w105,w165,w222,w279] z)) [w38,w105,w165,w222,w288] (n (n z [w38,w105,w165,w222,w356] z) [w38,w105,w165,w222,w364] z))) [w38,w105,w166,w220,w263] (n (n (n (n z [w38,w105,w166,w220,w271] z) [w38,w105,w166,w222,w268] (n z [w38,w105,w166,w222,w271] z)) [w38,w105,w222,w266,w284] (n (n z [w38,w105,w222,w266,w296] z) [w38,w105,w222,w266,w359] z)) [w38,w105,w222,w268,w278] (n (n (n z [w38,w105,w222,w268,w286] z) [w38,w105,w222,w268,w296] (n z [w38,w105,w222,w268,w354] z)) [w38,w105,w222,w268,w361] (n (n z [w38,w105,w222,w271,w355] z) [w38,w105,w222,w271,w362] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4abbba : t4abbba.all (blocked 3 t3) = true := by
  decide +kernel
def t4abbbb := (n (n (n (n (n z [w38,w119,w156,w195,w205] z) [w38,w119,w158,w205,w271] (n z [w38,w119,w165,w177,w205] z)) [w38,w119,w166,w205,w263] (n (n z [w38,w119,w166,w205,w271] z) [w38,w121,w134,w205,w268] z)) [w38,w121,w144,w205,w260] (n (n (n z [w38,w121,w156,w189,w205] z) [w38,w121,w156,w195,w222] (n z [w38,w121,w158,w205,w268] z)) [w38,w121,w158,w222,w271] (n (n z [w38,w121,w162,w173,w205] z) [w38,w121,w162,w177,w205] z))) [w38,w121,w162,w177,w222] (n (n (n (n z [w38,w121,w162,w177,w296] z) [w38,w121,w162,w177,w301] (n z [w38,w121,w162,w195,w205] z)) [w38,w121,w162,w205,w238] (n (n z [w38,w121,w162,w205,w263] z) [w38,w121,w162,w205,w287] z)) [w38,w121,w162,w205,w313] (n (n (n z [w38,w121,w162,w205,w363] z) [w38,w121,w163,w205,w263] (n z [w38,w121,w163,w205,w270] z)) [w38,w121,w164,w177,w205] (n (n z [w38,w121,w165,w173,w205] z) [w38,w121,w165,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4abbbb : t4abbbb.all (blocked 3 t3) = true := by
  decide +kernel
def t4abbb := (n t4abbba [w38,w107,w156,w195,w222] t4abbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4abbb : t4abbb.all (blocked 3 t3) = true := by
  simp only [t4abbb, ReplayTree.all, n, ht4abbba, ht4abbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4abb := (n t4abba [w38,w105,w158,w222,w270] t4abbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4abb : t4abb.all (blocked 3 t3) = true := by
  simp only [t4abb, ReplayTree.all, n, ht4abba, ht4abbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4ab := (n t4aba [w38,w73,w105,w220,w268] t4abb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4ab : t4ab.all (blocked 3 t3) = true := by
  simp only [t4ab, ReplayTree.all, n, ht4aba, ht4abb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4a := (n t4aa [w23,w105,w134,w222,w266] t4ab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4a : t4a.all (blocked 3 t3) = true := by
  simp only [t4a, ReplayTree.all, n, ht4aa, ht4ab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4baaaa := (n (n (n (n (n z [w38,w121,w165,w177,w292] z) [w38,w121,w165,w195,w205] (n z [w38,w121,w165,w205,w238] z)) [w38,w121,w165,w205,w263] (n (n z [w38,w121,w165,w205,w271] z) [w38,w121,w165,w205,w279] (n z [w38,w121,w165,w205,w288] z))) [w38,w121,w165,w205,w313] (n (n (n z [w38,w121,w165,w205,w356] z) [w38,w121,w165,w205,w364] (n z [w38,w121,w166,w204,w263] z)) [w38,w121,w166,w204,w271] (n (n z [w38,w121,w166,w205,w260] z) [w38,w121,w166,w205,w263] z))) [w38,w121,w166,w205,w268] (n (n (n (n z [w38,w121,w166,w205,w271] z) [w38,w121,w166,w205,w357] (n z [w38,w121,w166,w205,w365] z)) [w38,w121,w166,w222,w263] (n (n z [w38,w121,w166,w222,w271] z) [w38,w121,w166,w263,w296] z)) [w38,w121,w168,w177,w205] (n (n (n z [w38,w121,w170,w177,w205] z) [w38,w121,w205,w260,w286] (n z [w38,w121,w205,w260,w361] z)) [w38,w121,w205,w268,w278] (n (n z [w38,w121,w205,w268,w286] z) [w38,w121,w205,w268,w354] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4baaaa : t4baaaa.all (blocked 3 t3) = true := by
  decide +kernel
def t4baaab := (n (n (n (n (n z [w38,w149,w156,w195,w222] z) [w38,w149,w165,w177,w222] (n z [w38,w156,w195,w222,w313] z)) [w38,w156,w195,w222,w329] (n (n z [w38,w156,w195,w222,w336] z) [w38,w158,w222,w271,w313] z)) [w38,w162,w177,w205,w336] (n (n (n z [w38,w165,w177,w205,w336] z) [w38,w165,w177,w222,w329] (n z [w38,w165,w177,w222,w336] z)) [w44,w55,w73,w205,w313] (n (n z [w44,w55,w105,w177,w296] z) [w45,w50,w55,w296,w313] z))) [w46,w55,w65,w296,w313] (n (n (n (n z [w46,w55,w73,w121,w204] z) [w46,w55,w73,w221,w313] (n z [w46,w55,w103,w177,w222] z)) [w46,w55,w120,w177,w296] (n (n z [w46,w55,w121,w296,w313] z) [w46,w55,w222,w296,w313] z)) [w46,w64,w73,w205,w313] (n (n (n z [w46,w64,w105,w177,w296] z) [w46,w65,w105,w263,w296] (n z [w46,w65,w158,w205,w313] z)) [w46,w73,w105,w222,w260] (n (n z [w46,w73,w121,w205,w260] z) [w46,w105,w156,w177,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4baaab : t4baaab.all (blocked 3 t3) = true := by
  decide +kernel
def t4baaa := (n t4baaaa [w38,w121,w205,w268,w361] t4baaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4baaa : t4baaa.all (blocked 3 t3) = true := by
  simp only [t4baaa, ReplayTree.all, n, ht4baaaa, ht4baaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4baaba := (n (n (n (n (n z [w46,w121,w156,w177,w205] z) [w46,w121,w158,w205,w263] (n z [w47,w64,w73,w205,w313] z)) [w47,w64,w105,w177,w296] (n (n z [w50,w55,w103,w222,w238] z) [w50,w55,w121,w134,w204] (n z [w50,w73,w121,w251,w260] z))) [w50,w105,w134,w222,w260] (n (n (n z [w50,w105,w156,w222,w238] z) [w50,w121,w134,w205,w260] (n z [w50,w121,w156,w205,w238] z)) [w50,w149,w156,w177,w222] (n (n z [w51,w55,w91,w121,w173] z) [w51,w63,w73,w121,w173] z))) [w53,w55,w69,w195,w222] (n (n (n (n z [w53,w63,w69,w177,w222] z) [w55,w63,w103,w222,w238] (n z [w55,w63,w121,w134,w204] z)) [w55,w69,w105,w222,w241] (n (n z [w55,w69,w105,w222,w245] z) [w55,w69,w149,w222,w248] z)) [w55,w69,w222,w248,w352] (n (n (n z [w55,w73,w105,w197,w251] z) [w55,w73,w105,w197,w253] (n z [w55,w73,w105,w197,w256] z)) [w55,w73,w105,w197,w258] (n (n z [w55,w73,w105,w199,w256] z) [w55,w73,w105,w219,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4baaba : t4baaba.all (blocked 3 t3) = true := by
  decide +kernel
def t4baabb := (n (n (n (n (n z [w55,w73,w105,w222,w241] z) [w55,w73,w105,w222,w242] (n z [w55,w73,w105,w222,w243] z)) [w55,w73,w105,w222,w245] (n (n z [w55,w73,w105,w222,w247] z) [w55,w73,w105,w222,w255] z)) [w55,w73,w105,w222,w257] (n (n (n z [w55,w73,w105,w241,w336] z) [w55,w73,w105,w248,w254] (n z [w55,w73,w113,w222,w245] z)) [w55,w73,w120,w221,w238] (n (n z [w55,w73,w121,w205,w241] z) [w55,w73,w121,w214,w250] z))) [w55,w73,w121,w222,w241] (n (n (n (n z [w55,w73,w121,w222,w245] z) [w55,w73,w146,w222,w248] (n z [w55,w73,w222,w241,w313] z)) [w55,w73,w222,w241,w318] (n (n z [w55,w73,w222,w245,w313] z) [w55,w73,w222,w245,w319] z)) [w55,w80,w105,w222,w238] (n (n (n z [w55,w80,w121,w205,w234] z) [w55,w80,w121,w222,w238] (n z [w55,w84,w105,w222,w245] z)) [w55,w84,w113,w222,w238] (n (n z [w55,w84,w121,w205,w234] z) [w55,w84,w121,w222,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4baabb : t4baabb.all (blocked 3 t3) = true := by
  decide +kernel
def t4baab := (n t4baaba [w55,w73,w105,w221,w245] t4baabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4baab : t4baab.all (blocked 3 t3) = true := by
  simp only [t4baab, ReplayTree.all, n, ht4baaba, ht4baabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4baa := (n t4baaa [w46,w105,w158,w222,w263] t4baab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4baa : t4baa.all (blocked 3 t3) = true := by
  simp only [t4baa, ReplayTree.all, n, ht4baaa, ht4baab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4babaa := (n (n (n (n (n z [w55,w87,w105,w222,w238] z) [w55,w87,w105,w222,w339] (n z [w55,w87,w105,w238,w305] z)) [w55,w87,w121,w205,w234] (n (n z [w55,w87,w121,w222,w238] z) [w55,w87,w149,w222,w238] (n z [w55,w87,w222,w238,w329] z))) [w55,w87,w222,w238,w336] (n (n (n z [w55,w89,w105,w222,w238] z) [w55,w91,w105,w220,w238] (n z [w55,w91,w105,w220,w250] z)) [w55,w91,w105,w222,w241] (n (n z [w55,w91,w105,w222,w245] z) [w55,w91,w113,w222,w238] z))) [w55,w91,w119,w205,w238] (n (n (n (n z [w55,w91,w121,w134,w204] z) [w55,w91,w121,w204,w250] (n z [w55,w91,w121,w205,w234] z)) [w55,w91,w121,w205,w236] (n (n z [w55,w91,w121,w205,w250] z) [w55,w91,w121,w211,w238] z)) [w55,w91,w121,w222,w234] (n (n (n z [w55,w91,w121,w222,w238] z) [w55,w91,w121,w234,w329] (n z [w55,w91,w121,w234,w336] z)) [w55,w91,w205,w234,w322] (n (n z [w55,w93,w105,w205,w238] z) [w55,w93,w121,w205,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4babaa : t4babaa.all (blocked 3 t3) = true := by
  decide +kernel
def t4babab := (n (n (n (n (n z [w55,w93,w149,w177,w205] z) [w55,w93,w150,w177,w205] (n z [w55,w93,w154,w177,w205] z)) [w55,w93,w155,w177,w205] (n (n z [w55,w95,w120,w205,w238] z) [w55,w95,w121,w205,w238] z)) [w55,w97,w121,w205,w238] (n (n (n z [w55,w97,w154,w177,w205] z) [w55,w98,w121,w205,w238] (n z [w55,w103,w114,w222,w238] z)) [w55,w103,w147,w195,w222] (n (n z [w55,w103,w195,w222,w238] z) [w55,w103,w222,w238,w248] z))) [w55,w105,w114,w222,w238] (n (n (n (n z [w55,w105,w128,w222,w248] z) [w55,w105,w131,w184,w222] (n z [w55,w105,w131,w189,w222] z)) [w55,w105,w131,w192,w222] (n (n z [w55,w105,w131,w195,w222] z) [w55,w105,w131,w195,w305] z)) [w55,w105,w131,w222,w248] (n (n (n z [w55,w105,w131,w222,w271] z) [w55,w105,w131,w222,w288] (n z [w55,w105,w131,w222,w345] z)) [w55,w105,w133,w195,w222] (n (n z [w55,w105,w134,w195,w220] z) [w55,w105,w134,w197,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4babab : t4babab.all (blocked 3 t3) = true := by
  decide +kernel
def t4baba := (n t4babaa [w55,w93,w134,w205,w313] t4babab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4baba : t4baba.all (blocked 3 t3) = true := by
  simp only [t4baba, ReplayTree.all, n, ht4babaa, ht4babab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4babba := (n (n (n (n (n z [w55,w105,w134,w199,w222] z) [w55,w105,w134,w200,w221] (n z [w55,w105,w134,w200,w222] z)) [w55,w105,w134,w202,w222] (n (n z [w55,w105,w134,w214,w220] z) [w55,w105,w134,w220,w271] (n z [w55,w105,w134,w221,w248] z))) [w55,w105,w134,w222,w241] (n (n (n z [w55,w105,w134,w222,w244] z) [w55,w105,w134,w222,w245] (n z [w55,w105,w134,w222,w248] z)) [w55,w105,w134,w222,w276] (n (n z [w55,w105,w137,w177,w222] z) [w55,w105,w139,w222,w245] z))) [w55,w105,w142,w222,w238] (n (n (n (n z [w55,w105,w142,w222,w339] z) [w55,w105,w147,w195,w222] (n z [w55,w105,w158,w222,w241] z)) [w55,w105,w158,w222,w245] (n (n z [w55,w105,w165,w222,w238] z) [w55,w105,w197,w238,w296] z)) [w55,w105,w222,w241,w284] (n (n (n z [w55,w105,w222,w241,w296] z) [w55,w105,w222,w241,w342] (n z [w55,w105,w222,w244,w338] z)) [w55,w105,w222,w245,w296] (n (n z [w55,w105,w222,w248,w349] z) [w55,w110,w134,w195,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4babba : t4babba.all (blocked 3 t3) = true := by
  decide +kernel
def t4babbb := (n (n (n (n (n z [w55,w114,w147,w177,w222] z) [w55,w118,w134,w177,w205] (n z [w55,w119,w134,w195,w205] z)) [w55,w119,w147,w195,w205] (n (n z [w55,w119,w166,w205,w238] z) [w55,w120,w134,w177,w221] z)) [w55,w120,w139,w177,w205] (n (n (n z [w55,w120,w144,w205,w238] z) [w55,w121,w131,w189,w205] (n z [w55,w121,w131,w195,w222] z)) [w55,w121,w134,w144,w204] (n (n z [w55,w121,w134,w184,w205] z) [w55,w121,w134,w184,w222] z))) [w55,w121,w134,w189,w205] (n (n (n (n z [w55,w121,w134,w189,w222] z) [w55,w121,w134,w189,w251] (n z [w55,w121,w134,w189,w329] z)) [w55,w121,w134,w189,w336] (n (n z [w55,w121,w134,w191,w205] z) [w55,w121,w134,w192,w213] z)) [w55,w121,w134,w192,w222] (n (n (n z [w55,w121,w134,w195,w213] z) [w55,w121,w134,w195,w222] (n z [w55,w121,w134,w204,w214] z)) [w55,w121,w134,w205,w214] (n (n z [w55,w121,w134,w205,w244] z) [w55,w121,w134,w205,w268] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4babbb : t4babbb.all (blocked 3 t3) = true := by
  decide +kernel
def t4babb := (n t4babba [w55,w114,w119,w205,w238] t4babbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4babb : t4babb.all (blocked 3 t3) = true := by
  simp only [t4babb, ReplayTree.all, n, ht4babba, ht4babbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4bab := (n t4baba [w55,w105,w134,w197,w222] t4babb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bab : t4bab.all (blocked 3 t3) = true := by
  simp only [t4bab, ReplayTree.all, n, ht4baba, ht4babb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4ba := (n t4baa [w55,w87,w105,w222,w234] t4bab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4ba : t4ba.all (blocked 3 t3) = true := by
  simp only [t4ba, ReplayTree.all, n, ht4baa, ht4bab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4bbaaa := (n (n (n (n (n z [w55,w121,w134,w222,w271] z) [w55,w121,w137,w173,w205] (n z [w55,w121,w137,w177,w205] z)) [w55,w121,w137,w177,w222] (n (n z [w55,w121,w137,w177,w296] z) [w55,w121,w137,w177,w301] (n z [w55,w121,w137,w195,w205] z))) [w55,w121,w137,w205,w238] (n (n (n z [w55,w121,w137,w205,w263] z) [w55,w121,w137,w205,w287] (n z [w55,w121,w137,w205,w313] z)) [w55,w121,w137,w205,w344] (n (n z [w55,w121,w138,w177,w205] z) [w55,w121,w139,w173,w205] z))) [w55,w121,w139,w177,w205] (n (n (n (n z [w55,w121,w139,w177,w213] z) [w55,w121,w139,w177,w222] (n z [w55,w121,w139,w177,w296] z)) [w55,w121,w139,w177,w302] (n (n z [w55,w121,w139,w192,w205] z) [w55,w121,w139,w195,w205] z)) [w55,w121,w139,w205,w238] (n (n (n z [w55,w121,w139,w205,w245] z) [w55,w121,w139,w205,w263] (n z [w55,w121,w139,w205,w313] z)) [w55,w121,w141,w177,w205] (n (n z [w55,w121,w142,w205,w238] z) [w55,w121,w142,w205,w339] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bbaaa : t4bbaaa.all (blocked 3 t3) = true := by
  decide +kernel
def t4bbaab := (n (n (n (n (n z [w55,w121,w144,w173,w251] z) [w55,w121,w144,w173,w349] (n z [w55,w121,w144,w177,w249] z)) [w55,w121,w144,w205,w232] (n (n z [w55,w121,w144,w205,w234] z) [w55,w121,w144,w205,w238] z)) [w55,w121,w144,w205,w352] (n (n (n z [w55,w121,w144,w222,w238] z) [w55,w121,w152,w177,w205] (n z [w55,w121,w153,w177,w205] z)) [w55,w121,w166,w205,w234] (n (n z [w55,w121,w166,w222,w238] z) [w55,w121,w172,w205,w238] z))) [w55,w121,w189,w205,w338] (n (n (n (n z [w55,w121,w205,w234,w286] z) [w55,w121,w205,w234,w343] (n z [w55,w121,w205,w244,w338] z)) [w55,w131,w195,w222,w329] (n (n z [w55,w131,w195,w222,w336] z) [w55,w134,w189,w205,w322] z)) [w55,w137,w177,w205,w336] (n (n (n z [w55,w144,w151,w177,w205] z) [w58,w91,w121,w205,w238] (n z [w58,w105,w134,w195,w222] z)) [w59,w73,w105,w195,w254] (n (n z [w59,w73,w146,w195,w222] z) [w59,w91,w121,w177,w249] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bbaab : t4bbaab.all (blocked 3 t3) = true := by
  decide +kernel
def t4bbaa := (n t4bbaaa [w55,w121,w143,w177,w205] t4bbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bbaa : t4bbaa.all (blocked 3 t3) = true := by
  simp only [t4bbaa, ReplayTree.all, n, ht4bbaaa, ht4bbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4bbaba := (n (n (n (n (n z [w60,w69,w105,w222,w238] z) [w60,w73,w105,w222,w234] (n z [w60,w73,w105,w222,w238] z)) [w60,w73,w105,w222,w245] (n (n z [w60,w73,w113,w222,w238] z) [w60,w73,w121,w205,w234] (n z [w60,w73,w121,w222,w238] z))) [w60,w73,w222,w238,w313] (n (n (n z [w60,w84,w105,w222,w238] z) [w60,w91,w105,w222,w238] (n z [w60,w105,w131,w177,w222] z)) [w60,w105,w134,w222,w238] (n (n z [w60,w105,w158,w222,w238] z) [w60,w105,w163,w222,w238] z))) [w60,w105,w222,w238,w296] (n (n (n (n z [w60,w121,w131,w177,w205] z) [w60,w121,w134,w173,w205] (n z [w60,w121,w134,w177,w205] z)) [w60,w121,w134,w177,w213] (n (n z [w60,w121,w134,w177,w222] z) [w60,w121,w134,w177,w296] z)) [w60,w121,w134,w192,w205] (n (n (n z [w60,w121,w134,w195,w205] z) [w60,w121,w134,w205,w238] (n z [w60,w121,w134,w205,w263] z)) [w60,w121,w134,w205,w270] (n (n z [w60,w121,w134,w205,w313] z) [w60,w121,w139,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bbaba : t4bbaba.all (blocked 3 t3) = true := by
  decide +kernel
def t4bbabb := (n (n (n (n (n z [w62,w121,w134,w177,w205] z) [w63,w69,w105,w222,w234] (n z [w63,w69,w121,w205,w234] z)) [w63,w69,w149,w222,w238] (n (n z [w63,w73,w105,w182,w256] z) [w63,w73,w105,w220,w250] z)) [w63,w73,w105,w222,w233] (n (n (n z [w63,w73,w105,w222,w234] z) [w63,w73,w105,w222,w235] (n z [w63,w73,w105,w222,w241] z)) [w63,w73,w105,w222,w250] (n (n z [w63,w73,w105,w222,w255] z) [w63,w73,w105,w234,w336] z))) [w63,w73,w105,w238,w254] (n (n (n (n z [w63,w73,w121,w204,w250] z) [w63,w73,w121,w205,w234] (n z [w63,w73,w121,w205,w250] z)) [w63,w73,w121,w222,w234] (n (n z [w63,w73,w121,w234,w329] z) [w63,w73,w121,w234,w336] z)) [w63,w73,w146,w222,w238] (n (n (n z [w63,w73,w205,w234,w322] z) [w63,w73,w222,w234,w309] (n z [w63,w78,w154,w177,w205] z)) [w63,w91,w105,w222,w234] (n (n z [w63,w91,w121,w205,w234] z) [w63,w103,w147,w177,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bbabb : t4bbabb.all (blocked 3 t3) = true := by
  decide +kernel
def t4bbab := (n t4bbaba [w61,w73,w105,w222,w238] t4bbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bbab : t4bbab.all (blocked 3 t3) = true := by
  simp only [t4bbab, ReplayTree.all, n, ht4bbaba, ht4bbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4bba := (n t4bbaa [w59,w91,w151,w177,w205] t4bbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bba : t4bba.all (blocked 3 t3) = true := by
  simp only [t4bba, ReplayTree.all, n, ht4bbaa, ht4bbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4bbbaa := (n (n (n (n (n z [w63,w105,w128,w222,w238] z) [w63,w105,w131,w173,w222] (n z [w63,w105,w131,w177,w222] z)) [w63,w105,w131,w177,w305] (n (n z [w63,w105,w131,w195,w222] z) [w63,w105,w131,w222,w238] (n z [w63,w105,w131,w222,w263] z))) [w63,w105,w131,w222,w271] (n (n (n z [w63,w105,w131,w222,w279] z) [w63,w105,w131,w222,w339] (n z [w63,w105,w134,w220,w263] z)) [w63,w105,w134,w222,w234] (n (n z [w63,w105,w134,w222,w238] z) [w63,w105,w134,w222,w265] z))) [w63,w105,w147,w177,w222] (n (n (n (n z [w63,w105,w156,w222,w238] z) [w63,w105,w158,w222,w234] (n z [w63,w105,w158,w222,w238] z)) [w63,w105,w161,w222,w238] (n (n z [w63,w105,w166,w222,w234] z) [w63,w105,w222,w234,w278] z)) [w63,w105,w222,w234,w296] (n (n (n z [w63,w105,w222,w234,w338] z) [w63,w105,w222,w238,w349] (n z [w63,w105,w222,w238,w355] z)) [w63,w119,w147,w177,w205] (n (n z [w63,w119,w158,w205,w238] z) [w63,w121,w129,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bbbaa : t4bbbaa.all (blocked 3 t3) = true := by
  decide +kernel
def t4bbbab := (n (n (n (n (n z [w63,w121,w131,w177,w205] z) [w63,w121,w131,w177,w222] (n z [w63,w121,w131,w177,w292] z)) [w63,w121,w131,w195,w205] (n (n z [w63,w121,w131,w205,w238] z) [w63,w121,w131,w205,w263] z)) [w63,w121,w131,w205,w271] (n (n (n z [w63,w121,w131,w205,w279] z) [w63,w121,w131,w205,w313] (n z [w63,w121,w131,w205,w339] z)) [w63,w121,w132,w177,w205] (n (n z [w63,w121,w134,w173,w251] z) [w63,w121,w134,w177,w249] z))) [w63,w121,w134,w204,w263] (n (n (n (n z [w63,w121,w134,w205,w232] z) [w63,w121,w134,w205,w234] (n z [w63,w121,w134,w205,w238] z)) [w63,w121,w134,w205,w260] (n (n z [w63,w121,w134,w205,w263] z) [w63,w121,w134,w205,w265] z)) [w63,w121,w134,w205,w352] (n (n (n z [w63,w121,w134,w205,w357] z) [w63,w121,w134,w222,w238] (n z [w63,w121,w134,w222,w263] z)) [w63,w121,w134,w263,w296] (n (n z [w63,w121,w137,w177,w205] z) [w63,w121,w147,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bbbab : t4bbbab.all (blocked 3 t3) = true := by
  decide +kernel
def t4bbba := (n t4bbbaa [w63,w121,w131,w173,w205] t4bbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bbba : t4bbba.all (blocked 3 t3) = true := by
  simp only [t4bbba, ReplayTree.all, n, ht4bbbaa, ht4bbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4bbbba := (n (n (n (n (n z [w63,w121,w158,w205,w234] z) [w63,w121,w158,w222,w238] (n z [w63,w121,w161,w205,w238] z)) [w63,w121,w166,w205,w234] (n (n z [w63,w121,w205,w234,w278] z) [w63,w121,w205,w234,w338] z)) [w63,w131,w177,w205,w336] (n (n (n z [w63,w131,w177,w222,w329] z) [w63,w131,w177,w222,w336] (n z [w63,w134,w151,w177,w205] z)) [w63,w158,w222,w238,w313] (n (n z [w64,w73,w105,w205,w245] z) [w64,w73,w105,w221,w238] z))) [w64,w73,w105,w222,w238] (n (n (n (n z [w64,w73,w120,w205,w238] z) [w64,w73,w121,w205,w238] (n z [w64,w95,w105,w205,w238] z)) [w64,w105,w134,w177,w221] (n (n z [w64,w105,w134,w177,w222] z) [w64,w105,w134,w200,w205] z)) [w64,w105,w139,w177,w205] (n (n (n z [w64,w120,w134,w177,w205] z) [w64,w121,w134,w177,w205] (n z [w65,w105,w134,w222,w271] z)) [w65,w105,w139,w205,w263] (n (n z [w65,w105,w158,w205,w245] z) [w65,w105,w166,w222,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bbbba : t4bbbba.all (blocked 3 t3) = true := by
  decide +kernel
def t4bbbbb := (n (n (n (n (n z [w65,w121,w166,w205,w238] z) [w68,w73,w105,w177,w254] (n z [w68,w73,w121,w177,w249] z)) [w68,w73,w146,w177,w222] (n (n z [w68,w73,w151,w177,w205] z) [w73,w105,w222,w234,w268] z)) [w73,w105,w222,w238,w266] (n (n (n z [w73,w105,w222,w238,w272] z) [w73,w105,w222,w241,w266] (n z [w73,w121,w205,w234,w268] z)) [w87,w105,w156,w222,w238] (n (n z [w91,w121,w134,w205,w260] z) [w91,w121,w205,w234,w260] z))) [w105,w131,w156,w195,w222] (n (n (n (n z [w105,w131,w165,w177,w222] z) [w105,w156,w165,w222,w238] (n z [w105,w156,w195,w222,w238] z)) [w105,w156,w222,w238,w248] (n (n z [w105,w158,w222,w238,w271] z) [w121,w131,w165,w177,w205] z)) [w121,w134,w144,w205,w260] (n (n (n z [w121,w134,w162,w177,w205] z) [w121,w134,w166,w205,w263] (n z [w121,w134,w168,w177,w205] z)) [w121,w134,w189,w205,w260] (n (n z [w121,w134,w205,w260,w268] z) [w121,w137,w162,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bbbbb : t4bbbbb.all (blocked 3 t3) = true := by
  decide +kernel
def t4bbbb := (n t4bbbba [w65,w121,w134,w205,w271] t4bbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bbbb : t4bbbb.all (blocked 3 t3) = true := by
  simp only [t4bbbb, ReplayTree.all, n, ht4bbbba, ht4bbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4bbb := (n t4bbba [w63,w121,w152,w177,w205] t4bbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bbb : t4bbb.all (blocked 3 t3) = true := by
  simp only [t4bbb, ReplayTree.all, n, ht4bbba, ht4bbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4bb := (n t4bba [w63,w103,w158,w222,w238] t4bbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bb : t4bb.all (blocked 3 t3) = true := by
  simp only [t4bb, ReplayTree.all, n, ht4bba, ht4bbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4b := (n t4ba [w55,w121,w134,w222,w248] t4bb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4b : t4b.all (blocked 3 t3) = true := by
  simp only [t4b, ReplayTree.all, n, ht4ba, ht4bb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4 := (n t4a [w38,w121,w165,w177,w222] t4b)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4 : t4.all (blocked 3 t3) = true := by
  simp only [t4, ReplayTree.all, n, ht4a, ht4b, Bool.true_and, Bool.and_true]
  decide +kernel
theorem s4 : sound 4 t4 := layer_sound s3 ht4
def t5aaaaaaa := (n (n (n (n (n z [w12,w13,w38,w55,w296,w313] z) [w12,w17,w47,w55,w296,w313] z) [w12,w55,w91,w121,w205,w238] (n (n z [w12,w55,w105,w134,w195,w222] z) [w13,w23,w38,w55,w292,w313] z)) [w13,w23,w38,w55,w296,w309] (n (n (n z [w13,w23,w38,w55,w296,w313] z) [w13,w23,w38,w55,w296,w319] z) [w13,w23,w38,w55,w302,w313] (n z [w13,w23,w38,w60,w296,w313] z))) [w13,w23,w38,w105,w260,w296] (n (n (n (n z [w13,w23,w38,w156,w205,w313] z) [w13,w23,w46,w55,w296,w313] z) [w13,w23,w55,w103,w205,w238] (n (n z [w13,w23,w55,w105,w134,w204] z) [w13,w23,w55,w105,w238,w292] z)) [w13,w23,w55,w134,w205,w309] (n (n (n z [w13,w23,w55,w134,w296,w313] z) [w13,w23,w55,w238,w296,w313] z) [w13,w23,w105,w134,w205,w260] (n z [w13,w23,w105,w156,w205,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaaaaa : t5aaaaaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaaaaab := (n (n (n (n (n z [w13,w37,w55,w73,w205,w313] z) [w13,w37,w55,w105,w177,w296] z) [w13,w38,w55,w65,w296,w313] (n (n z [w13,w38,w55,w73,w121,w204] z) [w13,w38,w55,w73,w211,w313] z)) [w13,w38,w55,w103,w177,w222] (n (n (n z [w13,w38,w55,w110,w177,w296] z) [w13,w38,w55,w121,w296,w313] z) [w13,w38,w55,w222,w296,w313] (n z [w13,w38,w58,w73,w205,w313] z))) [w13,w38,w58,w105,w177,w296] (n (n (n (n z [w13,w38,w65,w105,w263,w296] z) [w13,w38,w65,w158,w205,w313] z) [w13,w38,w73,w105,w222,w260] (n (n z [w13,w38,w73,w121,w205,w260] z) [w13,w38,w105,w156,w177,w222] z)) [w13,w38,w105,w158,w222,w263] (n (n (n z [w13,w38,w121,w156,w177,w205] z) [w13,w38,w121,w158,w205,w263] z) [w13,w55,w69,w105,w222,w238] (n z [w13,w55,w73,w105,w211,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaaaab : t5aaaaaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaaaaa := (n t5aaaaaaa [w13,w27,w38,w55,w296,w313] t5aaaaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaaaa : t5aaaaaa.all (blocked 4 t4) = true := by
  simp only [t5aaaaaa, ReplayTree.all, n, ht5aaaaaaa, ht5aaaaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaaaaba := (n (n (n (n (n z [w13,w55,w73,w105,w222,w238] z) [w13,w55,w73,w105,w222,w245] z) [w13,w55,w73,w113,w222,w238] (n (n z [w13,w55,w73,w121,w205,w234] z) [w13,w55,w73,w121,w222,w238] z)) [w13,w55,w73,w222,w238,w313] (n (n (n z [w13,w55,w84,w105,w222,w238] z) [w13,w55,w91,w105,w222,w238] z) [w13,w55,w105,w131,w177,w222] (n z [w13,w55,w105,w134,w222,w238] z))) [w13,w55,w105,w158,w222,w238] (n (n (n (n z [w13,w55,w105,w222,w238,w296] z) [w13,w55,w110,w134,w177,w205] z) [w13,w55,w121,w131,w177,w205] (n (n z [w13,w55,w121,w134,w173,w205] z) [w13,w55,w121,w134,w177,w205] z)) [w13,w55,w121,w134,w177,w213] (n (n (n z [w13,w55,w121,w134,w177,w222] z) [w13,w55,w121,w134,w177,w296] z) [w13,w55,w121,w134,w192,w205] (n z [w13,w55,w121,w134,w195,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaaaba : t5aaaaaba.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaaaabb := (n (n (n (n (n z [w13,w55,w121,w134,w205,w263] z) [w13,w55,w121,w134,w205,w313] z) [w13,w55,w121,w139,w177,w205] (n (n z [w13,w58,w73,w105,w205,w238] z) [w13,w58,w105,w134,w177,w205] z)) [w13,w60,w73,w105,w222,w238] (n (n (n z [w13,w60,w121,w134,w177,w205] z) [w13,w65,w105,w134,w205,w263] z) [w13,w65,w105,w158,w205,w238] (n z [w14,w23,w38,w55,w296,w313] z))) [w14,w55,w73,w105,w222,w238] (n (n (n (n z [w14,w55,w121,w134,w177,w205] z) [w15,w23,w38,w55,w296,w313] z) [w15,w55,w73,w105,w222,w238] (n z [w15,w55,w121,w134,w177,w205] z)) [w16,w23,w38,w55,w296,w313] (n (n (n z [w16,w55,w73,w105,w222,w238] z) [w16,w55,w121,w134,w177,w205] z) [w17,w22,w38,w55,w296,w313] (n z [w17,w23,w37,w55,w296,w313] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaaabb : t5aaaaabb.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaaaab := (n t5aaaaaba [w13,w55,w121,w134,w205,w238] t5aaaaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaaab : t5aaaaab.all (blocked 4 t4) = true := by
  simp only [t5aaaaab, ReplayTree.all, n, ht5aaaaaba, ht5aaaaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaaaa := (n t5aaaaaa [w13,w55,w73,w105,w222,w234] t5aaaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaaa : t5aaaaa.all (blocked 4 t4) = true := by
  simp only [t5aaaaa, ReplayTree.all, n, ht5aaaaaa, ht5aaaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaaabaa := (n (n (n (n (n z [w17,w23,w38,w55,w105,w291] z) [w17,w23,w38,w55,w205,w308] z) [w17,w23,w38,w55,w277,w329] (n (n z [w17,w23,w38,w55,w277,w330] z) [w17,w23,w38,w55,w277,w332] z)) [w17,w23,w38,w55,w277,w333] (n (n (n z [w17,w23,w38,w55,w291,w313] z) [w17,w23,w38,w55,w292,w309] z) [w17,w23,w38,w55,w292,w313] (n z [w17,w23,w38,w55,w292,w352] z))) [w17,w23,w38,w55,w293,w313] (n (n (n (n z [w17,w23,w38,w55,w294,w313] z) [w17,w23,w38,w55,w295,w313] z) [w17,w23,w38,w55,w295,w328] (n (n z [w17,w23,w38,w55,w296,w308] z) [w17,w23,w38,w55,w296,w309] z)) [w17,w23,w38,w55,w296,w310] (n (n (n z [w17,w23,w38,w55,w296,w311] z) [w17,w23,w38,w55,w296,w312] z) [w17,w23,w38,w55,w296,w313] (n z [w17,w23,w38,w55,w296,w316] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaabaa : t5aaaabaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaaabab := (n (n (n (n (n z [w17,w23,w38,w55,w296,w328] z) [w17,w23,w38,w55,w296,w331] z) [w17,w23,w38,w55,w296,w350] (n (n z [w17,w23,w38,w55,w299,w313] z) [w17,w23,w38,w55,w302,w313] z)) [w17,w23,w38,w55,w309,w349] (n (n (n z [w17,w23,w38,w55,w312,w326] z) [w17,w23,w38,w55,w313,w326] z) [w17,w23,w38,w55,w313,w327] (n z [w17,w23,w38,w55,w313,w347] z))) [w17,w23,w38,w58,w296,w313] (n (n (n (n z [w17,w23,w38,w60,w296,w313] z) [w17,w23,w38,w69,w260,w329] z) [w17,w23,w38,w73,w260,w328] (n z [w17,w23,w38,w73,w261,w328] z)) [w17,w23,w38,w73,w261,w331] (n (n (n z [w17,w23,w38,w103,w205,w260] z) [w17,w23,w38,w105,w156,w204] z) [w17,w23,w38,w105,w205,w353] (n z [w17,w23,w38,w105,w260,w292] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaabab : t5aaaabab.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaaaba := (n t5aaaabaa [w17,w23,w38,w55,w296,w319] t5aaaabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaaba : t5aaaaba.all (blocked 4 t4) = true := by
  simp only [t5aaaaba, ReplayTree.all, n, ht5aaaabaa, ht5aaaabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaaabba := (n (n (n (n (n z [w17,w23,w38,w105,w260,w296] z) [w17,w23,w38,w105,w260,w349] z) [w17,w23,w38,w105,w262,w296] (n (n z [w17,w23,w38,w105,w296,w353] z) [w17,w23,w38,w156,w173,w329] z)) [w17,w23,w38,w156,w177,w326] (n (n (n z [w17,w23,w38,w156,w205,w309] z) [w17,w23,w38,w156,w205,w312] z) [w17,w23,w38,w156,w205,w313] (n z [w17,w23,w38,w156,w205,w352] z))) [w17,w23,w38,w156,w292,w313] (n (n (n (n z [w17,w23,w38,w156,w296,w313] z) [w17,w23,w38,w157,w205,w313] z) [w17,w23,w38,w159,w177,w326] (n (n z [w17,w23,w38,w159,w177,w327] z) [w17,w23,w38,w205,w313,w353] z)) [w17,w23,w38,w260,w296,w309] (n (n (n z [w17,w23,w38,w260,w296,w313] z) [w17,w23,w38,w296,w313,w353] z) [w17,w23,w39,w55,w296,w313] (n z [w17,w23,w40,w55,w296,w313] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaabba : t5aaaabba.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaaabbb := (n (n (n (n (n z [w17,w23,w42,w55,w296,w313] z) [w17,w23,w46,w55,w296,w313] z) [w17,w23,w51,w55,w296,w313] (n (n z [w17,w23,w51,w73,w261,w313] z) [w17,w23,w53,w55,w296,w313] z)) [w17,w23,w53,w159,w177,w296] (n (n (n z [w17,w23,w55,w69,w205,w259] z) [w17,w23,w55,w69,w229,w238] z) [w17,w23,w55,w69,w234,w329] (n z [w17,w23,w55,w73,w250,w328] z))) [w17,w23,w55,w103,w205,w234] (n (n (n (n z [w17,w23,w55,w103,w205,w238] z) [w17,w23,w55,w103,w205,w351] z) [w17,w23,w55,w103,w222,w238] (n z [w17,w23,w55,w103,w238,w326] z)) [w17,w23,w55,w105,w131,w204] (n (n (n z [w17,w23,w55,w105,w134,w204] z) [w17,w23,w55,w105,w145,w173] z) [w17,w23,w55,w105,w204,w348] (n z [w17,w23,w55,w105,w205,w337] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaabbb : t5aaaabbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaaabb := (n t5aaaabba [w17,w23,w41,w55,w296,w313] t5aaaabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaabb : t5aaaabb.all (blocked 4 t4) = true := by
  simp only [t5aaaabb, ReplayTree.all, n, ht5aaaabba, ht5aaaabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaaab := (n t5aaaaba [w17,w23,w38,w105,w260,w295] t5aaaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaab : t5aaaab.all (blocked 4 t4) = true := by
  simp only [t5aaaab, ReplayTree.all, n, ht5aaaaba, ht5aaaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaaa := (n t5aaaaa [w17,w23,w38,w55,w103,w204] t5aaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaa : t5aaaa.all (blocked 4 t4) = true := by
  simp only [t5aaaa, ReplayTree.all, n, ht5aaaaa, ht5aaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaabaaa := (n (n (n (n (n z [w17,w23,w55,w105,w237,w296] z) [w17,w23,w55,w105,w238,w292] z) [w17,w23,w55,w105,w238,w294] (n (n z [w17,w23,w55,w105,w238,w326] z) [w17,w23,w55,w105,w292,w339] z)) [w17,w23,w55,w121,w134,w204] (n (n (n z [w17,w23,w55,w125,w134,w173] z) [w17,w23,w55,w130,w205,w313] z) [w17,w23,w55,w131,w173,w329] (n z [w17,w23,w55,w131,w205,w309] z))) [w17,w23,w55,w131,w292,w313] (n (n (n (n z [w17,w23,w55,w131,w296,w313] z) [w17,w23,w55,w134,w204,w328] z) [w17,w23,w55,w134,w205,w309] (n (n z [w17,w23,w55,w134,w205,w311] z) [w17,w23,w55,w134,w205,w328] z)) [w17,w23,w55,w134,w251,w309] (n (n (n z [w17,w23,w55,w134,w292,w313] z) [w17,w23,w55,w134,w296,w309] z) [w17,w23,w55,w134,w296,w313] (n z [w17,w23,w55,w134,w309,w349] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaabaaa : t5aaabaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaabaab := (n (n (n (n (n z [w17,w23,w55,w149,w238,w292] z) [w17,w23,w55,w205,w309,w338] z) [w17,w23,w55,w234,w296,w309] (n (n z [w17,w23,w55,w234,w296,w313] z) [w17,w23,w55,w238,w292,w313] z)) [w17,w23,w55,w238,w292,w352] (n (n (n z [w17,w23,w55,w238,w296,w309] z) [w17,w23,w55,w238,w296,w313] z) [w17,w23,w55,w296,w313,w337] (n z [w17,w23,w55,w296,w313,w340] z))) [w17,w23,w73,w105,w250,w260] (n (n (n (n z [w17,w23,w73,w105,w250,w261] z) [w17,w23,w73,w105,w252,w261] z) [w17,w23,w73,w125,w238,w261] (n z [w17,w23,w103,w156,w205,w238] z)) [w17,w23,w105,w131,w205,w260] (n (n (n z [w17,w23,w105,w134,w204,w260] z) [w17,w23,w105,w134,w205,w260] z) [w17,w23,w105,w134,w205,w262] (n z [w17,w23,w105,w134,w210,w260] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaabaab : t5aaabaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaabaa := (n t5aaabaaa [w17,w23,w55,w147,w177,w326] t5aaabaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaabaa : t5aaabaa.all (blocked 4 t4) = true := by
  simp only [t5aaabaa, ReplayTree.all, n, ht5aaabaaa, ht5aaabaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaababa := (n (n (n (n (n z [w17,w23,w105,w134,w251,w260] z) [w17,w23,w105,w134,w260,w296] z) [w17,w23,w105,w134,w260,w329] (n (n z [w17,w23,w105,w134,w260,w349] z) [w17,w23,w105,w156,w205,w234] z)) [w17,w23,w105,w156,w205,w238] (n (n (n z [w17,w23,w105,w156,w205,w339] z) [w17,w23,w105,w156,w222,w238] z) [w17,w23,w105,w156,w238,w292] (n z [w17,w23,w105,w157,w205,w238] z))) [w17,w23,w105,w205,w260,w338] (n (n (n (n z [w17,w23,w105,w234,w260,w296] z) [w17,w23,w105,w238,w260,w296] z) [w17,w23,w107,w156,w205,w238] (n (n z [w17,w23,w121,w134,w205,w260] z) [w17,w23,w121,w156,w205,w238] z)) [w17,w23,w131,w156,w205,w313] (n (n (n z [w17,w23,w134,w156,w205,w313] z) [w17,w23,w134,w159,w177,w229] z) [w17,w23,w134,w205,w260,w309] (n z [w17,w23,w147,w156,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaababa : t5aaababa.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaababb := (n (n (n (n (n z [w17,w23,w148,w159,w177,w205] z) [w17,w23,w149,w156,w205,w238] z) [w17,w23,w156,w205,w238,w313] (n (n z [w17,w23,w156,w205,w238,w329] z) [w17,w23,w156,w205,w238,w352] z)) [w17,w24,w38,w55,w296,w313] (n (n (n z [w17,w25,w38,w55,w296,w313] z) [w17,w28,w55,w121,w134,w173] z) [w17,w31,w38,w55,w296,w313] (n z [w17,w31,w55,w105,w134,w173] z))) [w17,w32,w55,w69,w222,w238] (n (n (n (n z [w17,w35,w38,w55,w296,w313] z) [w17,w35,w55,w69,w205,w238] z) [w17,w38,w45,w55,w296,w313] (n z [w17,w38,w55,w69,w121,w204] z)) [w17,w38,w55,w69,w173,w336] (n (n (n z [w17,w38,w55,w69,w177,w231] z) [w17,w38,w55,w69,w222,w226] z) [w17,w38,w55,w73,w121,w204] (n z [w17,w38,w55,w73,w127,w173] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaababb : t5aaababb.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaabab := (n t5aaababa [w17,w23,w147,w159,w177,w205] t5aaababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaabab : t5aaabab.all (blocked 4 t4) = true := by
  simp only [t5aaabab, ReplayTree.all, n, ht5aaababa, ht5aaababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaaba := (n t5aaabaa [w17,w23,w105,w134,w222,w260] t5aaabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaba : t5aaaba.all (blocked 4 t4) = true := by
  simp only [t5aaaba, ReplayTree.all, n, ht5aaabaa, ht5aaabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaabbaa := (n (n (n (n (n z [w17,w38,w55,w73,w221,w313] z) [w17,w38,w55,w73,w222,w312] z) [w17,w38,w55,w91,w121,w204] (n (n z [w17,w38,w55,w94,w292,w313] z) [w17,w38,w55,w94,w296,w313] z)) [w17,w38,w55,w100,w121,w173] (n (n (n z [w17,w38,w55,w103,w173,w222] z) [w17,w38,w55,w103,w177,w222] z) [w17,w38,w55,w103,w177,w334] (n z [w17,w38,w55,w103,w195,w222] z))) [w17,w38,w55,w103,w222,w238] (n (n (n (n z [w17,w38,w55,w103,w222,w263] z) [w17,w38,w55,w103,w222,w312] z) [w17,w38,w55,w105,w220,w295] (n (n z [w17,w38,w55,w105,w222,w277] z) [w17,w38,w55,w105,w279,w305] z)) [w17,w38,w55,w119,w205,w312] (n (n (n z [w17,w38,w55,w120,w177,w296] z) [w17,w38,w55,w121,w134,w204] z) [w17,w38,w55,w121,w158,w204] (n z [w17,w38,w55,w121,w177,w295] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaabbaa : t5aaabbaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaabbab := (n (n (n (n (n z [w17,w38,w55,w121,w205,w277] z) [w17,w38,w55,w121,w263,w295] z) [w17,w38,w55,w121,w277,w296] (n (n z [w17,w38,w55,w121,w279,w292] z) [w17,w38,w55,w121,w279,w296] z)) [w17,w38,w55,w121,w292,w313] (n (n (n z [w17,w38,w55,w121,w296,w309] z) [w17,w38,w55,w121,w296,w313] z) [w17,w38,w55,w121,w296,w357] (n z [w17,w38,w55,w158,w222,w312] z))) [w17,w38,w55,w198,w296,w309] (n (n (n (n z [w17,w38,w55,w198,w296,w313] z) [w17,w38,w55,w205,w278,w322] z) [w17,w38,w55,w222,w277,w313] (n z [w17,w38,w55,w222,w278,w309] z)) [w17,w38,w55,w222,w278,w313] (n (n (n z [w17,w38,w55,w222,w292,w313] z) [w17,w38,w55,w222,w296,w309] z) [w17,w38,w55,w222,w296,w313] (n z [w17,w38,w55,w222,w313,w355] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaabbab : t5aaabbab.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaabba := (n t5aaabbaa [w17,w38,w55,w121,w204,w295] t5aaabbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaabba : t5aaabba.all (blocked 4 t4) = true := by
  simp only [t5aaabba, ReplayTree.all, n, ht5aaabbaa, ht5aaabbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaabbba := (n (n (n (n (n z [w17,w38,w55,w292,w305,w313] z) [w17,w38,w55,w296,w309,w322] z) [w17,w38,w55,w296,w313,w336] (n (n z [w17,w38,w63,w73,w121,w204] z) [w17,w38,w63,w103,w177,w222] z)) [w17,w38,w69,w105,w222,w260] (n (n (n z [w17,w38,w69,w121,w205,w260] z) [w17,w38,w73,w105,w220,w260] z) [w17,w38,w73,w105,w222,w260] (n z [w17,w38,w73,w105,w222,w262] z))) [w17,w38,w73,w105,w222,w264] (n (n (n (n z [w17,w38,w73,w105,w222,w266] z) [w17,w38,w73,w105,w222,w268] z) [w17,w38,w73,w105,w260,w336] (n (n z [w17,w38,w73,w121,w204,w260] z) [w17,w38,w73,w121,w205,w260] z)) [w17,w38,w73,w121,w205,w262] (n (n (n z [w17,w38,w73,w121,w205,w268] z) [w17,w38,w73,w121,w210,w260] z) [w17,w38,w73,w121,w222,w260] (n z [w17,w38,w73,w121,w251,w260] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaabbba : t5aaabbba.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaabbbb := (n (n (n (n (n z [w17,w38,w73,w121,w260,w329] z) [w17,w38,w73,w121,w260,w336] z) [w17,w38,w73,w205,w260,w322] (n (n z [w17,w38,w73,w222,w260,w309] z) [w17,w38,w73,w222,w260,w313] z)) [w17,w38,w91,w105,w222,w260] (n (n (n z [w17,w38,w91,w121,w205,w260] z) [w17,w38,w94,w156,w205,w313] z) [w17,w38,w103,w156,w177,w222] (n z [w17,w38,w103,w158,w222,w263] z))) [w17,w38,w105,w121,w260,w296] (n (n (n (n z [w17,w38,w105,w134,w222,w260] z) [w17,w38,w105,w156,w173,w222] z) [w17,w38,w105,w156,w177,w222] (n z [w17,w38,w105,w156,w177,w305] z)) [w17,w38,w105,w156,w195,w222] (n (n (n z [w17,w38,w105,w156,w222,w238] z) [w17,w38,w105,w156,w222,w263] z) [w17,w38,w105,w156,w222,w279] (n z [w17,w38,w105,w156,w222,w356] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaabbbb : t5aaabbbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaabbb := (n t5aaabbba [w17,w38,w73,w121,w260,w296] t5aaabbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaabbb : t5aaabbb.all (blocked 4 t4) = true := by
  simp only [t5aaabbb, ReplayTree.all, n, ht5aaabbba, ht5aaabbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaabb := (n t5aaabba [w17,w38,w55,w290,w296,w313] t5aaabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaabb : t5aaabb.all (blocked 4 t4) = true := by
  simp only [t5aaabb, ReplayTree.all, n, ht5aaabba, ht5aaabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaab := (n t5aaaba [w17,w38,w55,w73,w204,w335] t5aaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaab : t5aaab.all (blocked 4 t4) = true := by
  simp only [t5aaab, ReplayTree.all, n, ht5aaaba, ht5aaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaa := (n t5aaaa [w17,w23,w55,w105,w234,w292] t5aaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaa : t5aaa.all (blocked 4 t4) = true := by
  simp only [t5aaa, ReplayTree.all, n, ht5aaaa, ht5aaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aabaaaa := (n (n (n (n (n z [w17,w38,w105,w158,w220,w263] z) [w17,w38,w105,w158,w222,w260] z) [w17,w38,w105,w158,w222,w263] (n (n z [w17,w38,w105,w158,w222,w271] z) [w17,w38,w105,w165,w177,w222] z)) [w17,w38,w105,w166,w222,w263] (n (n (n z [w17,w38,w105,w166,w222,w271] z) [w17,w38,w105,w198,w260,w296] z) [w17,w38,w105,w222,w260,w278] (n z [w17,w38,w105,w222,w260,w296] z))) [w17,w38,w105,w222,w260,w354] (n (n (n (n z [w17,w38,w105,w222,w263,w355] z) [w17,w38,w107,w156,w177,w222] z) [w17,w38,w119,w156,w177,w205] (n (n z [w17,w38,w119,w158,w205,w263] z) [w17,w38,w121,w134,w205,w260] z)) [w17,w38,w121,w156,w173,w205] (n (n (n z [w17,w38,w121,w156,w177,w205] z) [w17,w38,w121,w156,w177,w222] z) [w17,w38,w121,w156,w177,w292] (n z [w17,w38,w121,w156,w177,w296] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabaaaa : t5aabaaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5aabaaab := (n (n (n (n (n z [w17,w38,w121,w156,w205,w238] z) [w17,w38,w121,w156,w205,w263] z) [w17,w38,w121,w156,w205,w279] (n (n z [w17,w38,w121,w156,w205,w313] z) [w17,w38,w121,w156,w205,w356] z)) [w17,w38,w121,w157,w177,w205] (n (n (n z [w17,w38,w121,w158,w204,w263] z) [w17,w38,w121,w158,w205,w260] z) [w17,w38,w121,w158,w205,w263] (n z [w17,w38,w121,w158,w205,w271] z))) [w17,w38,w121,w158,w205,w357] (n (n (n (n z [w17,w38,w121,w158,w222,w263] z) [w17,w38,w121,w158,w263,w296] z) [w17,w38,w121,w160,w177,w205] (n z [w17,w38,w121,w162,w177,w205] z)) [w17,w38,w121,w165,w177,w205] (n (n (n z [w17,w38,w121,w166,w205,w263] z) [w17,w38,w121,w166,w205,w271] z) [w17,w38,w121,w205,w260,w278] (n z [w17,w38,w121,w205,w260,w354] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabaaab : t5aabaaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5aabaaa := (n t5aabaaaa [w17,w38,w121,w156,w195,w205] t5aabaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabaaa : t5aabaaa.all (blocked 4 t4) = true := by
  simp only [t5aabaaa, ReplayTree.all, n, ht5aabaaaa, ht5aabaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aabaaba := (n (n (n (n (n z [w17,w38,w156,w177,w205,w336] z) [w17,w38,w156,w177,w222,w313] z) [w17,w38,w156,w177,w222,w329] (n (n z [w17,w38,w156,w177,w222,w336] z) [w17,w38,w156,w205,w222,w313] z)) [w17,w38,w158,w222,w263,w313] (n (n (n z [w17,w47,w58,w73,w205,w313] z) [w17,w47,w58,w105,w177,w296] z) [w17,w51,w55,w73,w121,w173] (n z [w17,w53,w55,w69,w177,w222] z))) [w17,w55,w69,w105,w222,w234] (n (n (n (n z [w17,w55,w69,w105,w222,w238] z) [w17,w55,w69,w105,w222,w339] z) [w17,w55,w69,w105,w238,w305] (n (n z [w17,w55,w69,w107,w222,w238] z) [w17,w55,w69,w121,w205,w234] z)) [w17,w55,w69,w121,w222,w238] (n (n (n z [w17,w55,w69,w149,w222,w238] z) [w17,w55,w69,w222,w238,w313] z) [w17,w55,w69,w222,w238,w329] (n z [w17,w55,w69,w222,w238,w336] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabaaba : t5aabaaba.all (blocked 4 t4) = true := by
  decide +kernel
def t5aabaabb := (n (n (n (n (n z [w17,w55,w70,w105,w222,w238] z) [w17,w55,w71,w105,w222,w238] z) [w17,w55,w72,w105,w222,w238] (n (n z [w17,w55,w73,w103,w222,w238] z) [w17,w55,w73,w105,w182,w256] z)) [w17,w55,w73,w105,w220,w238] (n (n (n z [w17,w55,w73,w105,w220,w250] z) [w17,w55,w73,w105,w221,w238] z) [w17,w55,w73,w105,w222,w233] (n z [w17,w55,w73,w105,w222,w234] z))) [w17,w55,w73,w105,w222,w235] (n (n (n (n z [w17,w55,w73,w105,w222,w236] z) [w17,w55,w73,w105,w222,w237] z) [w17,w55,w73,w105,w222,w238] (n z [w17,w55,w73,w105,w222,w239] z)) [w17,w55,w73,w105,w222,w241] (n (n (n z [w17,w55,w73,w105,w222,w245] z) [w17,w55,w73,w105,w222,w250] z) [w17,w55,w73,w105,w222,w252] (n z [w17,w55,w73,w105,w222,w259] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabaabb : t5aabaabb.all (blocked 4 t4) = true := by
  decide +kernel
def t5aabaab := (n t5aabaaba [w17,w55,w69,w222,w238,w352] t5aabaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabaab : t5aabaab.all (blocked 4 t4) = true := by
  simp only [t5aabaab, ReplayTree.all, n, ht5aabaaba, ht5aabaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aabaa := (n t5aabaaa [w17,w38,w149,w156,w177,w222] t5aabaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabaa : t5aabaa.all (blocked 4 t4) = true := by
  simp only [t5aabaa, ReplayTree.all, n, ht5aabaaa, ht5aabaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aababaa := (n (n (n (n (n z [w17,w55,w73,w105,w231,w238] z) [w17,w55,w73,w105,w234,w336] z) [w17,w55,w73,w105,w238,w254] (n (n z [w17,w55,w73,w105,w238,w305] z) [w17,w55,w73,w106,w222,w238] z)) [w17,w55,w73,w108,w222,w238] (n (n (n z [w17,w55,w73,w109,w222,w238] z) [w17,w55,w73,w110,w222,w238] z) [w17,w55,w73,w113,w222,w238] (n z [w17,w55,w73,w119,w205,w238] z))) [w17,w55,w73,w121,w134,w204] (n (n (n (n z [w17,w55,w73,w121,w204,w250] z) [w17,w55,w73,w121,w205,w234] z) [w17,w55,w73,w121,w205,w236] (n (n z [w17,w55,w73,w121,w205,w250] z) [w17,w55,w73,w121,w211,w238] z)) [w17,w55,w73,w121,w222,w234] (n (n (n z [w17,w55,w73,w121,w222,w238] z) [w17,w55,w73,w121,w234,w329] z) [w17,w55,w73,w121,w234,w336] (n z [w17,w55,w73,w125,w222,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aababaa : t5aababaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5aababab := (n (n (n (n (n z [w17,w55,w73,w205,w234,w322] z) [w17,w55,w73,w222,w234,w309] z) [w17,w55,w73,w222,w234,w313] (n (n z [w17,w55,w73,w222,w238,w309] z) [w17,w55,w73,w222,w238,w313] z)) [w17,w55,w73,w222,w238,w315] (n (n (n z [w17,w55,w73,w222,w238,w324] z) [w17,w55,w74,w105,w222,w238] z) [w17,w55,w75,w105,w222,w238] (n z [w17,w55,w76,w105,w222,w238] z))) [w17,w55,w77,w105,w222,w238] (n (n (n (n z [w17,w55,w78,w121,w205,w238] z) [w17,w55,w78,w154,w177,w205] z) [w17,w55,w79,w105,w222,w238] (n z [w17,w55,w79,w121,w205,w238] z)) [w17,w55,w84,w105,w222,w238] (n (n (n z [w17,w55,w87,w105,w222,w238] z) [w17,w55,w91,w105,w222,w234] z) [w17,w55,w91,w105,w222,w238] (n z [w17,w55,w91,w121,w205,w234] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aababab : t5aababab.all (blocked 4 t4) = true := by
  decide +kernel
def t5aababa := (n t5aababaa [w17,w55,w73,w146,w222,w238] t5aababab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aababa : t5aababa.all (blocked 4 t4) = true := by
  simp only [t5aababa, ReplayTree.all, n, ht5aababaa, ht5aababab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aababba := (n (n (n (n (n z [w17,w55,w94,w105,w205,w339] z) [w17,w55,w94,w105,w238,w292] z) [w17,w55,w94,w131,w205,w313] (n (n z [w17,w55,w94,w134,w205,w313] z) [w17,w55,w100,w105,w222,w238] z)) [w17,w55,w103,w105,w222,w238] (n (n (n z [w17,w55,w103,w119,w205,w238] z) [w17,w55,w103,w147,w177,w222] z) [w17,w55,w103,w158,w222,w238] (n z [w17,w55,w103,w177,w222,w238] z))) [w17,w55,w103,w205,w222,w238] (n (n (n (n z [w17,w55,w103,w222,w238] z) [w17,w55,w104,w105,w222,w238] z) [w17,w55,w105,w121,w134,w204] (n (n z [w17,w55,w105,w128,w222,w238] z) [w17,w55,w105,w131,w173,w222] z)) [w17,w55,w105,w131,w177,w222] (n (n (n z [w17,w55,w105,w131,w177,w305] z) [w17,w55,w105,w131,w195,w222] z) [w17,w55,w105,w131,w222,w238] (n z [w17,w55,w105,w131,w222,w263] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aababba : t5aababba.all (blocked 4 t4) = true := by
  decide +kernel
def t5aababbb := (n (n (n (n (n z [w17,w55,w105,w131,w222,w339] z) [w17,w55,w105,w133,w177,w222] z) [w17,w55,w105,w134,w177,w220] (n (n z [w17,w55,w105,w134,w182,w222] z) [w17,w55,w105,w134,w183,w222] z)) [w17,w55,w105,w134,w204,w220] (n (n (n z [w17,w55,w105,w134,w220,w263] z) [w17,w55,w105,w134,w222,w234] z) [w17,w55,w105,w134,w222,w238] (n z [w17,w55,w105,w134,w222,w248] z))) [w17,w55,w105,w134,w222,w265] (n (n (n (n z [w17,w55,w105,w144,w222,w238] z) [w17,w55,w105,w147,w177,w222] z) [w17,w55,w105,w156,w222,w238] (n z [w17,w55,w105,w158,w222,w234] z)) [w17,w55,w105,w158,w222,w238] (n (n (n z [w17,w55,w105,w161,w222,w238] z) [w17,w55,w105,w166,w222,w238] z) [w17,w55,w105,w198,w205,w338] (n z [w17,w55,w105,w198,w234,w296] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aababbb : t5aababbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5aababb := (n t5aababba [w17,w55,w105,w131,w222,w279] t5aababbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aababb : t5aababb.all (blocked 4 t4) = true := by
  simp only [t5aababb, ReplayTree.all, n, ht5aababba, ht5aababbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aabab := (n t5aababa [w17,w55,w91,w121,w222,w238] t5aababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabab : t5aabab.all (blocked 4 t4) = true := by
  simp only [t5aabab, ReplayTree.all, n, ht5aababa, ht5aababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaba := (n t5aabaa [w17,w55,w73,w105,w222,w339] t5aabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaba : t5aaba.all (blocked 4 t4) = true := by
  simp only [t5aaba, ReplayTree.all, n, ht5aabaa, ht5aabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aabbaaa := (n (n (n (n (n z [w17,w55,w105,w222,w234,w278] z) [w17,w55,w105,w222,w234,w296] z) [w17,w55,w105,w222,w234,w338] (n (n z [w17,w55,w105,w222,w238,w278] z) [w17,w55,w105,w222,w238,w281] z)) [w17,w55,w105,w222,w238,w292] (n (n (n z [w17,w55,w105,w222,w238,w296] z) [w17,w55,w105,w222,w238,w304] z) [w17,w55,w105,w222,w238,w349] (n z [w17,w55,w105,w222,w238,w355] z))) [w17,w55,w105,w238,w292,w305] (n (n (n (n z [w17,w55,w110,w134,w177,w222] z) [w17,w55,w119,w134,w177,w205] z) [w17,w55,w119,w147,w177,w205] (n (n z [w17,w55,w119,w158,w205,w238] z) [w17,w55,w120,w134,w177,w205] z)) [w17,w55,w121,w129,w177,w205] (n (n (n z [w17,w55,w121,w130,w177,w205] z) [w17,w55,w121,w131,w173,w205] z) [w17,w55,w121,w131,w177,w205] (n z [w17,w55,w121,w131,w177,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabbaaa : t5aabbaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5aabbaab := (n (n (n (n (n z [w17,w55,w121,w131,w177,w296] z) [w17,w55,w121,w131,w195,w205] z) [w17,w55,w121,w131,w205,w238] (n (n z [w17,w55,w121,w131,w205,w263] z) [w17,w55,w121,w131,w205,w279] z)) [w17,w55,w121,w131,w205,w313] (n (n (n z [w17,w55,w121,w131,w205,w339] z) [w17,w55,w121,w132,w177,w205] z) [w17,w55,w121,w133,w177,w205] (n z [w17,w55,w121,w134,w173,w205] z))) [w17,w55,w121,w134,w173,w210] (n (n (n (n z [w17,w55,w121,w134,w173,w222] z) [w17,w55,w121,w134,w173,w251] z) [w17,w55,w121,w134,w173,w296] (n z [w17,w55,w121,w134,w173,w329] z)) [w17,w55,w121,w134,w173,w336] (n (n (n z [w17,w55,w121,w134,w173,w349] z) [w17,w55,w121,w134,w174,w205] z) [w17,w55,w121,w134,w175,w205] (n z [w17,w55,w121,w134,w176,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabbaab : t5aabbaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5aabbaa := (n t5aabbaaa [w17,w55,w121,w131,w177,w292] t5aabbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabbaa : t5aabbaa.all (blocked 4 t4) = true := by
  simp only [t5aabbaa, ReplayTree.all, n, ht5aabbaaa, ht5aabbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aabbaba := (n (n (n (n (n z [w17,w55,w121,w134,w177,w205] z) [w17,w55,w121,w134,w177,w206] z) [w17,w55,w121,w134,w177,w207] (n (n z [w17,w55,w121,w134,w177,w208] z) [w17,w55,w121,w134,w177,w211] z)) [w17,w55,w121,w134,w177,w213] (n (n (n z [w17,w55,w121,w134,w177,w222] z) [w17,w55,w121,w134,w177,w229] z) [w17,w55,w121,w134,w177,w249] (n z [w17,w55,w121,w134,w177,w292] z))) [w17,w55,w121,w134,w177,w296] (n (n (n (n z [w17,w55,w121,w134,w177,w298] z) [w17,w55,w121,w134,w177,w307] z) [w17,w55,w121,w134,w178,w205] (n (n z [w17,w55,w121,w134,w179,w205] z) [w17,w55,w121,w134,w180,w205] z)) [w17,w55,w121,w134,w181,w205] (n (n (n z [w17,w55,w121,w134,w183,w205] z) [w17,w55,w121,w134,w189,w205] z) [w17,w55,w121,w134,w192,w205] (n z [w17,w55,w121,w134,w195,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabbaba : t5aabbaba.all (blocked 4 t4) = true := by
  decide +kernel
def t5aabbabb := (n (n (n (n (n z [w17,w55,w121,w134,w204] z) [w17,w55,w121,w134,w204,w205] z) [w17,w55,w121,w134,w204,w263] (n (n z [w17,w55,w121,w134,w205,w209] z) [w17,w55,w121,w134,w205,w226] z)) [w17,w55,w121,w134,w205,w232] (n (n (n z [w17,w55,w121,w134,w205,w234] z) [w17,w55,w121,w134,w205,w238] z) [w17,w55,w121,w134,w205,w248] (n z [w17,w55,w121,w134,w205,w260] z))) [w17,w55,w121,w134,w205,w263] (n (n (n (n z [w17,w55,w121,w134,w205,w265] z) [w17,w55,w121,w134,w205,w271] z) [w17,w55,w121,w134,w205,w279] (n z [w17,w55,w121,w134,w205,w282] z)) [w17,w55,w121,w134,w205,w309] (n (n (n z [w17,w55,w121,w134,w205,w313] z) [w17,w55,w121,w134,w205,w321] z) [w17,w55,w121,w134,w205,w352] (n z [w17,w55,w121,w134,w205,w357] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabbabb : t5aabbabb.all (blocked 4 t4) = true := by
  decide +kernel
def t5aabbab := (n t5aabbaba [w17,w55,w121,w134,w195,w222] t5aabbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabbab : t5aabbab.all (blocked 4 t4) = true := by
  simp only [t5aabbab, ReplayTree.all, n, ht5aabbaba, ht5aabbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aabba := (n t5aabbaa [w17,w55,w121,w134,w177,w204] t5aabbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabba : t5aabba.all (blocked 4 t4) = true := by
  simp only [t5aabba, ReplayTree.all, n, ht5aabbaa, ht5aabbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aabbbaa := (n (n (n (n (n z [w17,w55,w121,w134,w222,w263] z) [w17,w55,w121,w134,w263,w296] z) [w17,w55,w121,w134,w296,w313] (n (n z [w17,w55,w121,w135,w177,w205] z) [w17,w55,w121,w137,w177,w205] z)) [w17,w55,w121,w139,w177,w205] (n (n (n z [w17,w55,w121,w144,w205,w238] z) [w17,w55,w121,w145,w177,w205] z) [w17,w55,w121,w147,w177,w205] (n z [w17,w55,w121,w148,w177,w205] z))) [w17,w55,w121,w158,w205,w234] (n (n (n (n z [w17,w55,w121,w158,w222,w238] z) [w17,w55,w121,w161,w205,w238] z) [w17,w55,w121,w173,w205,w338] (n (n z [w17,w55,w121,w177,w205,w338] z) [w17,w55,w121,w205,w234,w278] z)) [w17,w55,w121,w205,w234,w338] (n (n (n z [w17,w55,w127,w134,w177,w205] z) [w17,w55,w131,w177,w205,w336] z) [w17,w55,w131,w177,w222,w329] (n z [w17,w55,w131,w177,w222,w336] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabbbaa : t5aabbbaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5aabbbab := (n (n (n (n (n z [w17,w55,w134,w173,w205,w322] z) [w17,w55,w134,w177,w205,w322] z) [w17,w55,w134,w198,w205,w309] (n (n z [w17,w55,w134,w205,w309,w322] z) [w17,w55,w158,w222,w238,w313] z)) [w17,w55,w222,w238,w296,w313] (n (n (n z [w17,w56,w73,w105,w222,w238] z) [w17,w57,w121,w134,w177,w205] z) [w17,w58,w73,w105,w222,w238] (n z [w17,w58,w73,w121,w205,w238] z))) [w17,w58,w105,w134,w177,w222] (n (n (n (n z [w17,w58,w121,w134,w177,w205] z) [w17,w59,w73,w105,w177,w254] z) [w17,w59,w73,w121,w177,w249] (n z [w17,w59,w73,w146,w177,w222] z)) [w17,w59,w73,w151,w177,w205] (n (n (n z [w17,w60,w73,w105,w222,w238] z) [w17,w60,w121,w134,w177,w205] z) [w17,w63,w73,w105,w222,w234] (n z [w17,w63,w73,w121,w205,w234] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabbbab : t5aabbbab.all (blocked 4 t4) = true := by
  decide +kernel
def t5aabbba := (n t5aabbbaa [w17,w55,w134,w151,w177,w205] t5aabbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabbba : t5aabbba.all (blocked 4 t4) = true := by
  simp only [t5aabbba, ReplayTree.all, n, ht5aabbbaa, ht5aabbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aabbbba := (n (n (n (n (n z [w17,w63,w105,w134,w222,w238] z) [w17,w63,w105,w158,w222,w238] z) [w17,w63,w121,w131,w177,w205] (n (n z [w17,w63,w121,w134,w205,w238] z) [w17,w63,w121,w134,w205,w263] z)) [w17,w65,w105,w134,w222,w263] (n (n (n z [w17,w65,w105,w158,w222,w238] z) [w17,w65,w121,w134,w205,w263] z) [w17,w65,w121,w158,w205,w238] (n z [w17,w69,w105,w156,w222,w238] z))) [w17,w73,w105,w156,w222,w238] (n (n (n (n z [w17,w73,w105,w222,w234,w260] z) [w17,w73,w105,w222,w238,w260] z) [w17,w73,w105,w222,w238,w264] (n (n z [w17,w73,w121,w134,w205,w260] z) [w17,w73,w121,w205,w234,w260] z)) [w17,w94,w105,w156,w205,w238] (n (n (n z [w17,w105,w121,w134,w205,w260] z) [w17,w105,w131,w156,w177,w222] z) [w17,w105,w134,w198,w205,w260] (n z [w17,w105,w156,w177,w222,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabbbba : t5aabbbba.all (blocked 4 t4) = true := by
  decide +kernel
def t5aabbbbb := (n (n (n (n (n z [w17,w105,w156,w222,w238] z) [w17,w105,w158,w159,w222,w238] z) [w17,w105,w158,w222,w238,w263] (n (n z [w17,w121,w131,w156,w177,w205] z) [w17,w121,w134,w156,w177,w205] z)) [w17,w121,w134,w158,w205,w263] (n (n (n z [w17,w121,w134,w160,w177,w205] z) [w17,w121,w134,w173,w205,w260] z) [w17,w121,w134,w177,w205,w260] (n z [w17,w121,w134,w205,w260] z))) [w17,w121,w134,w205,w261,w263] (n (n (n (n z [w18,w23,w38,w55,w296,w313] z) [w18,w55,w121,w134,w177,w205] z) [w19,w23,w38,w55,w296,w313] (n z [w19,w55,w73,w105,w222,w238] z)) [w19,w55,w121,w134,w177,w205] (n (n (n z [w20,w23,w38,w55,w296,w313] z) [w20,w55,w73,w105,w222,w238] z) [w21,w23,w38,w55,w296,w313] (n z [w21,w55,w73,w105,w222,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabbbbb : t5aabbbbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5aabbbb := (n t5aabbbba [w17,w105,w156,w205,w222,w238] t5aabbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabbbb : t5aabbbb.all (blocked 4 t4) = true := by
  simp only [t5aabbbb, ReplayTree.all, n, ht5aabbbba, ht5aabbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aabbb := (n t5aabbba [w17,w63,w105,w131,w177,w222] t5aabbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabbb : t5aabbb.all (blocked 4 t4) = true := by
  simp only [t5aabbb, ReplayTree.all, n, ht5aabbba, ht5aabbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aabb := (n t5aabba [w17,w55,w121,w134,w222,w238] t5aabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabb : t5aabb.all (blocked 4 t4) = true := by
  simp only [t5aabb, ReplayTree.all, n, ht5aabba, ht5aabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aab := (n t5aaba [w17,w55,w105,w198,w238,w296] t5aabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aab : t5aab.all (blocked 4 t4) = true := by
  simp only [t5aab, ReplayTree.all, n, ht5aaba, ht5aabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aa := (n t5aaa [w17,w38,w105,w157,w177,w222] t5aab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aa : t5aa.all (blocked 4 t4) = true := by
  simp only [t5aa, ReplayTree.all, n, ht5aaa, ht5aab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abaaaaa := (n (n (n (n (n z [w22,w23,w38,w55,w296,w313] z) [w22,w36,w55,w73,w205,w313] z) [w22,w36,w55,w105,w177,w296] (n (n z [w22,w38,w50,w55,w296,w313] z) [w22,w38,w55,w69,w205,w313] z)) [w22,w38,w55,w73,w105,w204] (n (n (n z [w22,w38,w55,w73,w205,w309] z) [w22,w38,w55,w73,w205,w313] z) [w22,w38,w55,w73,w205,w323] (n z [w22,w38,w55,w73,w221,w313] z))) [w22,w38,w55,w73,w296,w313] (n (n (n (n z [w22,w38,w55,w95,w205,w313] z) [w22,w38,w55,w103,w177,w205] z) [w22,w38,w55,w105,w173,w296] (n (n z [w22,w38,w55,w105,w177,w292] z) [w22,w38,w55,w105,w177,w296] z)) [w22,w38,w55,w105,w177,w306] (n (n (n z [w22,w38,w55,w105,w200,w296] z) [w22,w38,w55,w105,w263,w296] z) [w22,w38,w55,w105,w296,w313] (n z [w22,w38,w55,w120,w177,w296] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaaaaa : t5abaaaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5abaaaab := (n (n (n (n (n z [w22,w38,w55,w177,w296,w313] z) [w22,w38,w55,w205,w296,w313] z) [w22,w38,w55,w296,w313] (n (n z [w22,w38,w64,w73,w205,w313] z) [w22,w38,w64,w105,w177,w296] z)) [w22,w38,w73,w105,w205,w260] (n (n (n z [w22,w38,w105,w156,w177,w205] z) [w22,w38,w105,w158,w205,w263] z) [w22,w46,w55,w73,w205,w313] (n z [w22,w46,w55,w105,w177,w296] z))) [w22,w47,w55,w73,w205,w313] (n (n (n (n z [w22,w47,w55,w105,w177,w296] z) [w22,w55,w69,w105,w205,w238] z) [w22,w55,w69,w149,w177,w205] (n z [w22,w55,w73,w105,w173,w251] z)) [w22,w55,w73,w105,w177,w249] (n (n (n z [w22,w55,w73,w105,w205,w232] z) [w22,w55,w73,w105,w205,w234] z) [w22,w55,w73,w105,w205,w238] (n z [w22,w55,w73,w105,w205,w245] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaaaab : t5abaaaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5abaaaa := (n t5abaaaaa [w22,w38,w55,w158,w205,w313] t5abaaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaaaa : t5abaaaa.all (blocked 4 t4) = true := by
  simp only [t5abaaaa, ReplayTree.all, n, ht5abaaaaa, ht5abaaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abaaaba := (n (n (n (n (n z [w22,w55,w73,w105,w221,w238] z) [w22,w55,w73,w105,w222,w238] z) [w22,w55,w73,w120,w205,w238] (n (n z [w22,w55,w73,w121,w205,w238] z) [w22,w55,w73,w134,w205,w313] z)) [w22,w55,w73,w146,w177,w205] (n (n (n z [w22,w55,w73,w149,w205,w313] z) [w22,w55,w73,w205,w238,w313] z) [w22,w55,w73,w205,w251,w313] (n z [w22,w55,w73,w205,w313,w352] z))) [w22,w55,w91,w105,w205,w238] (n (n (n (n z [w22,w55,w95,w105,w205,w238] z) [w22,w55,w105,w128,w177,w205] z) [w22,w55,w105,w131,w177,w205] (n (n z [w22,w55,w105,w134,w173,w205] z) [w22,w55,w105,w134,w177,w205] z)) [w22,w55,w105,w134,w177,w221] (n (n (n z [w22,w55,w105,w134,w177,w222] z) [w22,w55,w105,w134,w177,w296] z) [w22,w55,w105,w134,w195,w205] (n z [w22,w55,w105,w134,w200,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaaaba : t5abaaaba.all (blocked 4 t4) = true := by
  decide +kernel
def t5abaaabb := (n (n (n (n (n z [w22,w55,w105,w134,w205,w248] z) [w22,w55,w105,w134,w205,w263] z) [w22,w55,w105,w134,w205,w313] (n (n z [w22,w55,w105,w139,w177,w205] z) [w22,w55,w105,w144,w205,w238] z)) [w22,w55,w105,w149,w177,w296] (n (n (n z [w22,w55,w105,w158,w205,w238] z) [w22,w55,w105,w177,w205,w349] z) [w22,w55,w105,w177,w238,w296] (n z [w22,w55,w105,w177,w251,w296] z))) [w22,w55,w105,w177,w296,w349] (n (n (n (n z [w22,w55,w105,w205,w238,w296] z) [w22,w55,w120,w134,w177,w205] z) [w22,w55,w121,w134,w177,w205] (n z [w22,w64,w73,w105,w205,w238] z)) [w22,w64,w105,w134,w177,w205] (n (n (n z [w23,w26,w38,w55,w296,w313] z) [w23,w28,w91,w105,w238,w261] z) [w23,w30,w38,w55,w296,w313] (n z [w23,w32,w134,w159,w195,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaaabb : t5abaaabb.all (blocked 4 t4) = true := by
  decide +kernel
def t5abaaab := (n t5abaaaba [w22,w55,w105,w134,w205,w238] t5abaaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaaab : t5abaaab.all (blocked 4 t4) = true := by
  simp only [t5abaaab, ReplayTree.all, n, ht5abaaaba, ht5abaaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abaaa := (n t5abaaaa [w22,w55,w73,w105,w205,w352] t5abaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaaa : t5abaaa.all (blocked 4 t4) = true := by
  simp only [t5abaaa, ReplayTree.all, n, ht5abaaaa, ht5abaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abaabaa := (n (n (n (n (n z [w23,w36,w50,w55,w296,w313] z) [w23,w38,w43,w55,w296,w313] z) [w23,w38,w46,w55,w296,w313] (n (n z [w23,w38,w50,w55,w292,w313] z) [w23,w38,w50,w55,w296,w309] z)) [w23,w38,w50,w55,w296,w313] (n (n (n z [w23,w38,w50,w105,w260,w296] z) [w23,w38,w50,w156,w205,w313] z) [w23,w38,w55,w60,w296,w313] (n z [w23,w38,w55,w63,w292,w313] z))) [w23,w38,w55,w63,w296,w309] (n (n (n (n z [w23,w38,w55,w63,w296,w313] z) [w23,w38,w55,w68,w296,w313] z) [w23,w38,w55,w69,w189,w329] (n (n z [w23,w38,w55,w69,w195,w229] z) [w23,w38,w55,w73,w105,w212] z)) [w23,w38,w55,w73,w213,w319] (n (n (n z [w23,w38,w55,w73,w214,w328] z) [w23,w38,w55,w80,w205,w313] z) [w23,w38,w55,w84,w105,w204] (n z [w23,w38,w55,w84,w205,w309] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaabaa : t5abaabaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5abaabab := (n (n (n (n (n z [w23,w38,w55,w84,w205,w319] z) [w23,w38,w55,w84,w213,w313] z) [w23,w38,w55,w84,w296,w313] (n (n z [w23,w38,w55,w84,w302,w313] z) [w23,w38,w55,w85,w205,w313] z)) [w23,w38,w55,w87,w105,w204] (n (n (n z [w23,w38,w55,w87,w173,w329] z) [w23,w38,w55,w87,w205,w309] z) [w23,w38,w55,w87,w292,w313] (n z [w23,w38,w55,w87,w296,w313] z))) [w23,w38,w55,w91,w105,w204] (n (n (n (n z [w23,w38,w55,w91,w121,w204] z) [w23,w38,w55,w91,w125,w173] z) [w23,w38,w55,w91,w204,w328] (n z [w23,w38,w55,w91,w205,w309] z)) [w23,w38,w55,w91,w205,w310] (n (n (n z [w23,w38,w55,w91,w205,w328] z) [w23,w38,w55,w91,w251,w309] z) [w23,w38,w55,w91,w292,w313] (n z [w23,w38,w55,w91,w296,w309] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaabab : t5abaabab.all (blocked 4 t4) = true := by
  decide +kernel
def t5abaaba := (n t5abaabaa [w23,w38,w55,w84,w205,w313] t5abaabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaaba : t5abaaba.all (blocked 4 t4) = true := by
  simp only [t5abaaba, ReplayTree.all, n, ht5abaabaa, ht5abaabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abaabba := (n (n (n (n (n z [w23,w38,w55,w95,w205,w313] z) [w23,w38,w55,w103,w189,w205] z) [w23,w38,w55,w103,w192,w205] (n (n z [w23,w38,w55,w103,w195,w205] z) [w23,w38,w55,w103,w195,w222] z)) [w23,w38,w55,w103,w195,w326] (n (n (n z [w23,w38,w55,w103,w205,w248] z) [w23,w38,w55,w103,w205,w271] z) [w23,w38,w55,w103,w205,w320] (n z [w23,w38,w55,w105,w144,w204] z))) [w23,w38,w55,w105,w166,w204] (n (n (n (n z [w23,w38,w55,w105,w184,w296] z) [w23,w38,w55,w105,w189,w292] z) [w23,w38,w55,w105,w192,w292] (n (n z [w23,w38,w55,w105,w192,w296] z) [w23,w38,w55,w105,w192,w302] z)) [w23,w38,w55,w105,w193,w296] (n (n (n z [w23,w38,w55,w105,w195,w292] z) [w23,w38,w55,w105,w195,w293] z) [w23,w38,w55,w105,w195,w326] (n z [w23,w38,w55,w105,w200,w296] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaabba : t5abaabba.all (blocked 4 t4) = true := by
  decide +kernel
def t5abaabbb := (n (n (n (n (n z [w23,w38,w55,w105,w205,w285] z) [w23,w38,w55,w105,w248,w292] z) [w23,w38,w55,w105,w270,w296] (n (n z [w23,w38,w55,w105,w271,w292] z) [w23,w38,w55,w105,w288,w292] z)) [w23,w38,w55,w111,w177,w205] (n (n (n z [w23,w38,w55,w113,w177,w302] z) [w23,w38,w55,w113,w192,w296] z) [w23,w38,w55,w114,w177,w326] (n z [w23,w38,w55,w144,w205,w309] z))) [w23,w38,w55,w144,w296,w313] (n (n (n (n z [w23,w38,w55,w149,w195,w292] z) [w23,w38,w55,w163,w205,w313] z) [w23,w38,w55,w166,w205,w309] (n z [w23,w38,w55,w166,w296,w313] z)) [w23,w38,w55,w189,w296,w309] (n (n (n z [w23,w38,w55,w189,w296,w313] z) [w23,w38,w55,w192,w296,w313] z) [w23,w38,w55,w192,w296,w319] (n z [w23,w38,w55,w195,w292,w313] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaabbb : t5abaabbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5abaabb := (n t5abaabba [w23,w38,w55,w105,w204,w303] t5abaabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaabb : t5abaabb.all (blocked 4 t4) = true := by
  simp only [t5abaabb, ReplayTree.all, n, ht5abaabba, ht5abaabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abaab := (n t5abaaba [w23,w38,w55,w91,w296,w313] t5abaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaab : t5abaab.all (blocked 4 t4) = true := by
  simp only [t5abaab, ReplayTree.all, n, ht5abaaba, ht5abaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abaa := (n t5abaaa [w23,w34,w38,w55,w296,w313] t5abaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaa : t5abaa.all (blocked 4 t4) = true := by
  simp only [t5abaa, ReplayTree.all, n, ht5abaaa, ht5abaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5ababaaa := (n (n (n (n (n z [w23,w38,w55,w195,w296,w313] z) [w23,w38,w55,w205,w286,w309] z) [w23,w38,w55,w248,w296,w313] (n (n z [w23,w38,w55,w271,w296,w313] z) [w23,w38,w55,w285,w296,w313] z)) [w23,w38,w55,w289,w296,w313] (n (n (n z [w23,w38,w59,w63,w296,w313] z) [w23,w38,w60,w69,w205,w313] z) [w23,w38,w60,w73,w105,w204] (n z [w23,w38,w60,w73,w205,w309] z))) [w23,w38,w60,w73,w205,w313] (n (n (n (n z [w23,w38,w60,w73,w205,w319] z) [w23,w38,w60,w73,w213,w313] z) [w23,w38,w60,w73,w296,w313] (n (n z [w23,w38,w60,w84,w205,w313] z) [w23,w38,w60,w103,w177,w205] z)) [w23,w38,w60,w105,w173,w296] (n (n (n z [w23,w38,w60,w105,w177,w292] z) [w23,w38,w60,w105,w177,w296] z) [w23,w38,w60,w105,w177,w302] (n z [w23,w38,w60,w105,w192,w296] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5ababaaa : t5ababaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5ababaab := (n (n (n (n (n z [w23,w38,w60,w105,w270,w296] z) [w23,w38,w60,w105,w296,w313] z) [w23,w38,w60,w113,w177,w296] (n (n z [w23,w38,w60,w158,w205,w313] z) [w23,w38,w60,w163,w205,w313] z)) [w23,w38,w60,w177,w296,w313] (n (n (n z [w23,w38,w60,w205,w296,w313] z) [w23,w38,w60,w296,w313] z) [w23,w38,w61,w73,w205,w313] (n z [w23,w38,w62,w105,w177,w296] z))) [w23,w38,w63,w65,w296,w313] (n (n (n (n z [w23,w38,w63,w69,w105,w204] z) [w23,w38,w63,w69,w173,w329] z) [w23,w38,w63,w69,w177,w229] (n z [w23,w38,w63,w69,w205,w309] z)) [w23,w38,w63,w73,w105,w204] (n (n (n z [w23,w38,w63,w73,w105,w212] z) [w23,w38,w63,w73,w121,w204] z) [w23,w38,w63,w73,w125,w173] (n z [w23,w38,w63,w73,w204,w328] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5ababaab : t5ababaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5ababaa := (n t5ababaaa [w23,w38,w60,w105,w263,w296] t5ababaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5ababaa : t5ababaa.all (blocked 4 t4) = true := by
  simp only [t5ababaa, ReplayTree.all, n, ht5ababaaa, ht5ababaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abababa := (n (n (n (n (n z [w23,w38,w63,w73,w205,w310] z) [w23,w38,w63,w73,w205,w328] z) [w23,w38,w63,w73,w229,w313] (n (n z [w23,w38,w63,w73,w251,w309] z) [w23,w38,w63,w91,w105,w204] z)) [w23,w38,w63,w91,w205,w309] (n (n (n z [w23,w38,w63,w103,w173,w205] z) [w23,w38,w63,w103,w177,w205] z) [w23,w38,w63,w103,w177,w222] (n z [w23,w38,w63,w103,w177,w326] z))) [w23,w38,w63,w103,w195,w205] (n (n (n (n z [w23,w38,w63,w103,w205,w238] z) [w23,w38,w63,w103,w205,w263] z) [w23,w38,w63,w103,w205,w271] (n (n z [w23,w38,w63,w103,w205,w312] z) [w23,w38,w63,w103,w205,w313] z)) [w23,w38,w63,w104,w205,w313] (n (n (n z [w23,w38,w63,w105,w134,w204] z) [w23,w38,w63,w105,w158,w204] z) [w23,w38,w63,w105,w166,w204] (n z [w23,w38,w63,w105,w173,w292] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abababa : t5abababa.all (blocked 4 t4) = true := by
  decide +kernel
def t5abababb := (n (n (n (n (n z [w23,w38,w63,w105,w177,w293] z) [w23,w38,w63,w105,w177,w326] z) [w23,w38,w63,w105,w195,w292] (n (n z [w23,w38,w63,w105,w204,w295] z) [w23,w38,w63,w105,w204,w296] z)) [w23,w38,w63,w105,w205,w277] (n (n (n z [w23,w38,w63,w105,w209,w296] z) [w23,w38,w63,w105,w238,w292] z) [w23,w38,w63,w105,w260,w296] (n z [w23,w38,w63,w105,w263,w292] z))) [w23,w38,w63,w105,w263,w295] (n (n (n (n z [w23,w38,w63,w105,w263,w296] z) [w23,w38,w63,w105,w271,w292] z) [w23,w38,w63,w105,w279,w292] (n z [w23,w38,w63,w105,w292,w313] z)) [w23,w38,w63,w105,w296,w357] (n (n (n z [w23,w38,w63,w111,w177,w205] z) [w23,w38,w63,w125,w177,w296] z) [w23,w38,w63,w134,w205,w309] (n z [w23,w38,w63,w149,w177,w292] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abababb : t5abababb.all (blocked 4 t4) = true := by
  decide +kernel
def t5ababab := (n t5abababa [w23,w38,w63,w105,w177,w292] t5abababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5ababab : t5ababab.all (blocked 4 t4) = true := by
  simp only [t5ababab, ReplayTree.all, n, ht5abababa, ht5abababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5ababa := (n t5ababaa [w23,w38,w63,w73,w205,w309] t5ababab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5ababa : t5ababa.all (blocked 4 t4) = true := by
  simp only [t5ababa, ReplayTree.all, n, ht5ababaa, ht5ababab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5ababbaa := (n (n (n (n (n z [w23,w38,w63,w158,w205,w309] z) [w23,w38,w63,w158,w205,w312] z) [w23,w38,w63,w158,w205,w313] (n (n z [w23,w38,w63,w159,w296,w313] z) [w23,w38,w63,w166,w205,w309] z)) [w23,w38,w63,w205,w278,w309] (n (n (n z [w23,w38,w63,w205,w296,w309] z) [w23,w38,w63,w205,w313,w355] z) [w23,w38,w63,w261,w296,w313] (n z [w23,w38,w63,w296,w313,w329] z))) [w23,w38,w64,w73,w205,w313] (n (n (n (n z [w23,w38,w64,w105,w177,w296] z) [w23,w38,w69,w105,w205,w268] z) [w23,w38,w73,w105,w204,w268] (n (n z [w23,w38,w73,w105,w205,w266] z) [w23,w38,w73,w105,w205,w268] z)) [w23,w38,w73,w105,w222,w266] (n (n (n z [w23,w38,w73,w105,w222,w268] z) [w23,w38,w73,w105,w251,w268] z) [w23,w38,w73,w105,w268,w329] (n z [w23,w38,w73,w121,w205,w268] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5ababbaa : t5ababbaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5ababbab := (n (n (n (n (n z [w23,w38,w73,w205,w268,w309] z) [w23,w38,w84,w105,w205,w260] z) [w23,w38,w87,w105,w205,w260] (n (n z [w23,w38,w87,w156,w205,w313] z) [w23,w38,w91,w105,w204,w260] z)) [w23,w38,w91,w105,w204,w261] (n (n (n z [w23,w38,w91,w105,w205,w260] z) [w23,w38,w91,w105,w205,w262] z) [w23,w38,w91,w105,w205,w268] (n z [w23,w38,w91,w105,w209,w261] z))) [w23,w38,w91,w105,w210,w260] (n (n (n (n z [w23,w38,w91,w105,w222,w260] z) [w23,w38,w91,w105,w251,w260] z) [w23,w38,w91,w105,w260,w296] (n z [w23,w38,w91,w105,w260,w329] z)) [w23,w38,w91,w121,w205,w260] (n (n (n z [w23,w38,w91,w125,w177,w261] z) [w23,w38,w91,w156,w205,w313] z) [w23,w38,w91,w205,w260,w309] (n z [w23,w38,w103,w156,w195,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5ababbab : t5ababbab.all (blocked 4 t4) = true := by
  decide +kernel
def t5ababba := (n t5ababbaa [w23,w38,w73,w159,w195,w229] t5ababbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5ababba : t5ababba.all (blocked 4 t4) = true := by
  simp only [t5ababba, ReplayTree.all, n, ht5ababbaa, ht5ababbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5ababbba := (n (n (n (n (n z [w23,w38,w103,w159,w195,w205] z) [w23,w38,w103,w165,w177,w205] z) [w23,w38,w103,w166,w205,w263] (n (n z [w23,w38,w103,w166,w205,w271] z) [w23,w38,w104,w159,w195,w205] z)) [w23,w38,w105,w134,w205,w268] (n (n (n z [w23,w38,w105,w144,w205,w260] z) [w23,w38,w105,w156,w189,w205] z) [w23,w38,w105,w156,w192,w205] (n z [w23,w38,w105,w156,w195,w205] z))) [w23,w38,w105,w156,w195,w222] (n (n (n (n z [w23,w38,w105,w156,w195,w292] z) [w23,w38,w105,w156,w205,w248] z) [w23,w38,w105,w156,w205,w271] (n (n z [w23,w38,w105,w156,w205,w288] z) [w23,w38,w105,w156,w205,w364] z)) [w23,w38,w105,w157,w195,w205] (n (n (n z [w23,w38,w105,w158,w204,w271] z) [w23,w38,w105,w158,w205,w268] z) [w23,w38,w105,w158,w205,w270] (n z [w23,w38,w105,w158,w205,w271] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5ababbba : t5ababbba.all (blocked 4 t4) = true := by
  decide +kernel
def t5ababbbb := (n (n (n (n (n z [w23,w38,w105,w162,w177,w205] z) [w23,w38,w105,w163,w205,w263] z) [w23,w38,w105,w163,w205,w270] (n (n z [w23,w38,w105,w165,w173,w205] z) [w23,w38,w105,w165,w177,w205] z)) [w23,w38,w105,w165,w177,w222] (n (n (n z [w23,w38,w105,w165,w177,w292] z) [w23,w38,w105,w165,w195,w205] z) [w23,w38,w105,w165,w205,w238] (n z [w23,w38,w105,w165,w205,w263] z))) [w23,w38,w105,w165,w205,w271] (n (n (n (n z [w23,w38,w105,w165,w205,w279] z) [w23,w38,w105,w165,w205,w288] z) [w23,w38,w105,w165,w205,w313] (n z [w23,w38,w105,w165,w205,w356] z)) [w23,w38,w105,w165,w205,w364] (n (n (n z [w23,w38,w105,w166,w204,w263] z) [w23,w38,w105,w166,w204,w271] z) [w23,w38,w105,w166,w205,w260] (n z [w23,w38,w105,w166,w205,w263] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5ababbbb : t5ababbbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5ababbb := (n t5ababbba [w23,w38,w105,w158,w222,w271] t5ababbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5ababbb : t5ababbb.all (blocked 4 t4) = true := by
  simp only [t5ababbb, ReplayTree.all, n, ht5ababbba, ht5ababbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5ababb := (n t5ababba [w23,w38,w103,w158,w205,w271] t5ababbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5ababb : t5ababb.all (blocked 4 t4) = true := by
  simp only [t5ababb, ReplayTree.all, n, ht5ababba, ht5ababbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abab := (n t5ababa [w23,w38,w63,w156,w205,w313] t5ababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abab : t5abab.all (blocked 4 t4) = true := by
  simp only [t5abab, ReplayTree.all, n, ht5ababa, ht5ababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aba := (n t5abaa [w23,w38,w55,w195,w296,w309] t5abab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aba : t5aba.all (blocked 4 t4) = true := by
  simp only [t5aba, ReplayTree.all, n, ht5abaa, ht5abab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abbaaaa := (n (n (n (n (n z [w23,w38,w105,w166,w205,w271] z) [w23,w38,w105,w166,w205,w357] z) [w23,w38,w105,w166,w205,w365] (n (n z [w23,w38,w105,w166,w222,w263] z) [w23,w38,w105,w166,w222,w271] z)) [w23,w38,w105,w166,w263,w296] (n (n (n z [w23,w38,w105,w189,w260,w296] z) [w23,w38,w105,w195,w260,w296] z) [w23,w38,w105,w205,w260,w286] (n z [w23,w38,w105,w205,w260,w361] z))) [w23,w38,w105,w205,w268,w278] (n (n (n (n z [w23,w38,w105,w205,w268,w286] z) [w23,w38,w105,w205,w268,w296] z) [w23,w38,w105,w205,w268,w354] (n (n z [w23,w38,w105,w205,w268,w361] z) [w23,w38,w105,w205,w271,w355] z)) [w23,w38,w105,w205,w271,w362] (n (n (n z [w23,w38,w105,w260,w268,w296] z) [w23,w38,w105,w261,w271,w296] z) [w23,w38,w107,w156,w195,w205] (n z [w23,w38,w121,w156,w195,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbaaaa : t5abbaaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbaaab := (n (n (n (n (n z [w23,w38,w121,w162,w177,w205] z) [w23,w38,w121,w165,w177,w205] z) [w23,w38,w121,w166,w205,w263] (n (n z [w23,w38,w121,w166,w205,w271] z) [w23,w38,w149,w156,w195,w205] z)) [w23,w38,w149,w165,w177,w205] (n (n (n z [w23,w38,w156,w165,w205,w313] z) [w23,w38,w156,w195,w205,w313] z) [w23,w38,w156,w195,w205,w329] (n z [w23,w38,w158,w205,w271,w313] z))) [w23,w38,w159,w166,w205,w313] (n (n (n (n z [w23,w38,w165,w177,w205,w329] z) [w23,w46,w55,w69,w205,w313] z) [w23,w46,w55,w73,w105,w204] (n z [w23,w46,w55,w73,w205,w309] z)) [w23,w46,w55,w73,w205,w313] (n (n (n z [w23,w46,w55,w73,w205,w319] z) [w23,w46,w55,w73,w213,w313] z) [w23,w46,w55,w73,w296,w313] (n z [w23,w46,w55,w84,w205,w313] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbaaab : t5abbaaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbaaa := (n t5abbaaaa [w23,w38,w121,w158,w205,w271] t5abbaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbaaa : t5abbaaa.all (blocked 4 t4) = true := by
  simp only [t5abbaaa, ReplayTree.all, n, ht5abbaaaa, ht5abbaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abbaaba := (n (n (n (n (n z [w23,w46,w55,w105,w173,w296] z) [w23,w46,w55,w105,w177,w292] z) [w23,w46,w55,w105,w177,w296] (n (n z [w23,w46,w55,w105,w177,w302] z) [w23,w46,w55,w105,w192,w296] z)) [w23,w46,w55,w105,w263,w296] (n (n (n z [w23,w46,w55,w105,w296,w313] z) [w23,w46,w55,w113,w177,w296] z) [w23,w46,w55,w158,w205,w313] (n z [w23,w46,w55,w177,w296,w313] z))) [w23,w46,w55,w205,w296,w313] (n (n (n (n z [w23,w46,w55,w296,w313] z) [w23,w46,w60,w73,w205,w313] z) [w23,w46,w60,w105,w177,w296] (n (n z [w23,w46,w73,w105,w205,w260] z) [w23,w46,w105,w156,w177,w205] z)) [w23,w46,w105,w158,w205,w263] (n (n (n z [w23,w47,w50,w55,w296,w313] z) [w23,w48,w55,w73,w205,w313] z) [w23,w48,w55,w105,w177,w296] (n z [w23,w49,w55,w73,w205,w313] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbaaba : t5abbaaba.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbaabb := (n (n (n (n (n z [w23,w50,w55,w69,w205,w352] z) [w23,w50,w55,w73,w205,w350] z) [w23,w50,w55,w73,w249,w313] (n (n z [w23,w50,w55,w73,w251,w309] z) [w23,w50,w55,w103,w205,w238] z)) [w23,w50,w55,w105,w134,w204] (n (n (n z [w23,w50,w55,w105,w173,w349] z) [w23,w50,w55,w105,w177,w347] z) [w23,w50,w55,w105,w232,w296] (n z [w23,w50,w55,w105,w238,w292] z))) [w23,w50,w55,w128,w205,w313] (n (n (n (n z [w23,w50,w55,w134,w205,w309] z) [w23,w50,w55,w134,w296,w313] z) [w23,w50,w55,w146,w177,w296] (n z [w23,w50,w55,w149,w177,w292] z)) [w23,w50,w55,w149,w296,w313] (n (n (n z [w23,w50,w55,w238,w296,w313] z) [w23,w50,w55,w251,w296,w313] z) [w23,w50,w55,w296,w313,w349] (n z [w23,w50,w55,w296,w313,w352] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbaabb : t5abbaabb.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbaab := (n t5abbaaba [w23,w49,w55,w105,w177,w296] t5abbaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbaab : t5abbaab.all (blocked 4 t4) = true := by
  simp only [t5abbaab, ReplayTree.all, n, ht5abbaaba, ht5abbaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abbaa := (n t5abbaaa [w23,w46,w55,w103,w177,w205] t5abbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbaa : t5abbaa.all (blocked 4 t4) = true := by
  simp only [t5abbaa, ReplayTree.all, n, ht5abbaaa, ht5abbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abbabaa := (n (n (n (n (n z [w23,w50,w105,w134,w205,w260] z) [w23,w50,w105,w156,w205,w238] z) [w23,w50,w149,w156,w177,w205] (n (n z [w23,w51,w55,w91,w105,w173] z) [w23,w51,w63,w73,w105,w173] z)) [w23,w51,w63,w105,w177,w296] (n (n (n z [w23,w51,w91,w105,w177,w261] z) [w23,w53,w55,w69,w195,w205] z) [w23,w53,w63,w69,w177,w205] (n z [w23,w53,w63,w73,w205,w313] z))) [w23,w53,w73,w159,w195,w205] (n (n (n (n z [w23,w55,w63,w103,w205,w238] z) [w23,w55,w63,w105,w134,w204] z) [w23,w55,w63,w105,w238,w292] (n (n z [w23,w55,w63,w134,w205,w309] z) [w23,w55,w63,w134,w296,w313] z)) [w23,w55,w63,w238,w296,w313] (n (n (n z [w23,w55,w69,w105,w205,w245] z) [w23,w55,w69,w149,w205,w248] z) [w23,w55,w69,w205,w248,w352] (n z [w23,w55,w73,w105,w205,w241] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbabaa : t5abbabaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbabab := (n (n (n (n (n z [w23,w55,w73,w105,w205,w247] z) [w23,w55,w73,w105,w213,w245] z) [w23,w55,w73,w105,w214,w250] (n (n z [w23,w55,w73,w105,w222,w241] z) [w23,w55,w73,w105,w222,w245] z)) [w23,w55,w73,w105,w248,w249] (n (n (n z [w23,w55,w73,w113,w205,w245] z) [w23,w55,w73,w113,w213,w238] z) [w23,w55,w73,w121,w205,w245] (n z [w23,w55,w73,w139,w205,w313] z))) [w23,w55,w73,w146,w205,w248] (n (n (n (n z [w23,w55,w73,w205,w245,w313] z) [w23,w55,w73,w205,w245,w319] z) [w23,w55,w80,w105,w205,w238] (n z [w23,w55,w80,w121,w205,w238] z)) [w23,w55,w84,w105,w205,w234] (n (n (n z [w23,w55,w84,w105,w205,w238] z) [w23,w55,w84,w105,w205,w245] z) [w23,w55,w84,w105,w213,w238] (n z [w23,w55,w84,w105,w222,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbabab : t5abbabab.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbaba := (n t5abbabaa [w23,w55,w73,w105,w205,w245] t5abbabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbaba : t5abbaba.all (blocked 4 t4) = true := by
  simp only [t5abbaba, ReplayTree.all, n, ht5abbabaa, ht5abbabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abbabba := (n (n (n (n (n z [w23,w55,w84,w121,w205,w238] z) [w23,w55,w84,w134,w205,w313] z) [w23,w55,w84,w139,w205,w313] (n (n z [w23,w55,w84,w205,w238,w313] z) [w23,w55,w85,w105,w205,w238] z)) [w23,w55,w87,w105,w205,w234] (n (n (n z [w23,w55,w87,w105,w205,w238] z) [w23,w55,w87,w105,w205,w339] z) [w23,w55,w87,w105,w222,w238] (n z [w23,w55,w87,w105,w238,w292] z))) [w23,w55,w87,w121,w205,w238] (n (n (n (n z [w23,w55,w87,w131,w205,w313] z) [w23,w55,w87,w134,w205,w313] z) [w23,w55,w87,w149,w205,w238] (n (n z [w23,w55,w87,w205,w238,w329] z) [w23,w55,w88,w105,w205,w238] z)) [w23,w55,w89,w105,w205,w238] (n (n (n z [w23,w55,w90,w105,w205,w238] z) [w23,w55,w91,w103,w205,w238] z) [w23,w55,w91,w105,w134,w204] (n z [w23,w55,w91,w105,w204,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbabba : t5abbabba.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbabbb := (n (n (n (n (n z [w23,w55,w91,w105,w205,w234] z) [w23,w55,w91,w105,w205,w235] z) [w23,w55,w91,w105,w205,w236] (n (n z [w23,w55,w91,w105,w205,w237] z) [w23,w55,w91,w105,w205,w238] z)) [w23,w55,w91,w105,w205,w239] (n (n (n z [w23,w55,w91,w105,w205,w245] z) [w23,w55,w91,w105,w205,w250] z) [w23,w55,w91,w105,w205,w252] (n z [w23,w55,w91,w105,w205,w259] z))) [w23,w55,w91,w105,w205,w339] (n (n (n (n z [w23,w55,w91,w105,w206,w238] z) [w23,w55,w91,w105,w208,w238] z) [w23,w55,w91,w105,w211,w238] (n z [w23,w55,w91,w105,w213,w238] z)) [w23,w55,w91,w105,w222,w234] (n (n (n z [w23,w55,w91,w105,w222,w238] z) [w23,w55,w91,w105,w229,w238] z) [w23,w55,w91,w105,w234,w329] (n z [w23,w55,w91,w105,w238,w249] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbabbb : t5abbabbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbabb := (n t5abbabba [w23,w55,w91,w105,w204,w250] t5abbabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbabb : t5abbabb.all (blocked 4 t4) = true := by
  simp only [t5abbabb, ReplayTree.all, n, ht5abbabba, ht5abbabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abbab := (n t5abbaba [w23,w55,w84,w113,w205,w238] t5abbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbab : t5abbab.all (blocked 4 t4) = true := by
  simp only [t5abbab, ReplayTree.all, n, ht5abbaba, ht5abbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abba := (n t5abbaa [w23,w50,w73,w105,w251,w260] t5abbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abba : t5abba.all (blocked 4 t4) = true := by
  simp only [t5abba, ReplayTree.all, n, ht5abbaa, ht5abbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abbbaaa := (n (n (n (n (n z [w23,w55,w91,w106,w205,w238] z) [w23,w55,w91,w108,w205,w238] z) [w23,w55,w91,w110,w205,w238] (n (n z [w23,w55,w91,w113,w205,w238] z) [w23,w55,w91,w121,w205,w234] z)) [w23,w55,w91,w121,w205,w238] (n (n (n z [w23,w55,w91,w121,w222,w238] z) [w23,w55,w91,w125,w205,w238] z) [w23,w55,w91,w131,w205,w313] (n z [w23,w55,w91,w134,w205,w309] z))) [w23,w55,w91,w134,w205,w313] (n (n (n (n z [w23,w55,w91,w134,w296,w313] z) [w23,w55,w91,w146,w205,w238] z) [w23,w55,w91,w205,w234,w309] (n (n z [w23,w55,w91,w205,w238,w309] z) [w23,w55,w91,w238,w296,w313] z)) [w23,w55,w92,w105,w205,w238] (n (n (n z [w23,w55,w95,w105,w205,w238] z) [w23,w55,w98,w105,w205,w238] z) [w23,w55,w102,w105,w205,w238] (n z [w23,w55,w103,w114,w205,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbbaaa : t5abbbaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbbaab := (n (n (n (n (n z [w23,w55,w103,w147,w195,w205] z) [w23,w55,w103,w166,w205,w238] z) [w23,w55,w103,w195,w205,w238] (n (n z [w23,w55,w103,w205,w238,w248] z) [w23,w55,w105,w114,w205,w238] z)) [w23,w55,w105,w115,w205,w238] (n (n (n z [w23,w55,w105,w128,w205,w248] z) [w23,w55,w105,w130,w195,w205] z) [w23,w55,w105,w131,w189,w205] (n z [w23,w55,w105,w131,w192,w205] z))) [w23,w55,w105,w131,w195,w205] (n (n (n (n z [w23,w55,w105,w131,w195,w222] z) [w23,w55,w105,w131,w195,w292] z) [w23,w55,w105,w131,w205,w248] (n z [w23,w55,w105,w131,w205,w271] z)) [w23,w55,w105,w131,w205,w288] (n (n (n z [w23,w55,w105,w131,w205,w345] z) [w23,w55,w105,w132,w195,w205] z) [w23,w55,w105,w133,w195,w205] (n z [w23,w55,w105,w134,w144,w204] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbbaab : t5abbbaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbbaa := (n t5abbbaaa [w23,w55,w103,w134,w195,w205] t5abbbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbbaa : t5abbbaa.all (blocked 4 t4) = true := by
  simp only [t5abbbaa, ReplayTree.all, n, ht5abbbaaa, ht5abbbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abbbaba := (n (n (n (n (n z [w23,w55,w105,w134,w184,w222] z) [w23,w55,w105,w134,w189,w205] z) [w23,w55,w105,w134,w189,w222] (n (n z [w23,w55,w105,w134,w189,w251] z) [w23,w55,w105,w134,w189,w329] z)) [w23,w55,w105,w134,w190,w205] (n (n (n z [w23,w55,w105,w134,w191,w205] z) [w23,w55,w105,w134,w192,w205] z) [w23,w55,w105,w134,w192,w213] (n z [w23,w55,w105,w134,w192,w222] z))) [w23,w55,w105,w134,w192,w296] (n (n (n (n z [w23,w55,w105,w134,w193,w205] z) [w23,w55,w105,w134,w194,w205] z) [w23,w55,w105,w134,w195,w204] (n (n z [w23,w55,w105,w134,w195,w205] z) [w23,w55,w105,w134,w195,w206] z)) [w23,w55,w105,w134,w195,w207] (n (n (n z [w23,w55,w105,w134,w195,w211] z) [w23,w55,w105,w134,w195,w213] z) [w23,w55,w105,w134,w195,w222] (n z [w23,w55,w105,w134,w195,w229] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbbaba : t5abbbaba.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbbabb := (n (n (n (n (n z [w23,w55,w105,w134,w195,w292] z) [w23,w55,w105,w134,w196,w205] z) [w23,w55,w105,w134,w200,w205] (n (n z [w23,w55,w105,w134,w202,w205] z) [w23,w55,w105,w134,w204,w214] z)) [w23,w55,w105,w134,w204,w271] (n (n (n z [w23,w55,w105,w134,w205,w214] z) [w23,w55,w105,w134,w205,w217] z) [w23,w55,w105,w134,w205,w228] (n z [w23,w55,w105,w134,w205,w240] z))) [w23,w55,w105,w134,w205,w244] (n (n (n (n z [w23,w55,w105,w134,w205,w245] z) [w23,w55,w105,w134,w205,w248] z) [w23,w55,w105,w134,w205,w268] (n z [w23,w55,w105,w134,w205,w270] z)) [w23,w55,w105,w134,w205,w271] (n (n (n z [w23,w55,w105,w134,w205,w276] z) [w23,w55,w105,w134,w205,w288] z) [w23,w55,w105,w134,w222,w248] (n z [w23,w55,w105,w134,w222,w271] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbbabb : t5abbbabb.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbbab := (n t5abbbaba [w23,w55,w105,w134,w195,w249] t5abbbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbbab : t5abbbab.all (blocked 4 t4) = true := by
  simp only [t5abbbab, ReplayTree.all, n, ht5abbbaba, ht5abbbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abbba := (n t5abbbaa [w23,w55,w105,w134,w184,w205] t5abbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbba : t5abbba.all (blocked 4 t4) = true := by
  simp only [t5abbba, ReplayTree.all, n, ht5abbbaa, ht5abbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abbbbaa := (n (n (n (n (n z [w23,w55,w105,w136,w205,w238] z) [w23,w55,w105,w137,w177,w205] z) [w23,w55,w105,w139,w173,w205] (n (n z [w23,w55,w105,w139,w177,w205] z) [w23,w55,w105,w139,w177,w213] z)) [w23,w55,w105,w139,w177,w222] (n (n (n z [w23,w55,w105,w139,w177,w296] z) [w23,w55,w105,w139,w177,w302] z) [w23,w55,w105,w139,w192,w205] (n z [w23,w55,w105,w139,w195,w205] z))) [w23,w55,w105,w139,w205,w238] (n (n (n (n z [w23,w55,w105,w139,w205,w245] z) [w23,w55,w105,w139,w205,w263] z) [w23,w55,w105,w139,w205,w313] (n (n z [w23,w55,w105,w142,w205,w238] z) [w23,w55,w105,w142,w205,w339] z)) [w23,w55,w105,w143,w177,w205] (n (n (n z [w23,w55,w105,w144,w173,w251] z) [w23,w55,w105,w144,w173,w349] z) [w23,w55,w105,w144,w177,w249] (n z [w23,w55,w105,w144,w205,w232] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbbbaa : t5abbbbaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbbbab := (n (n (n (n (n z [w23,w55,w105,w144,w205,w238] z) [w23,w55,w105,w144,w205,w352] z) [w23,w55,w105,w144,w222,w238] (n (n z [w23,w55,w105,w145,w195,w205] z) [w23,w55,w105,w147,w195,w205] z)) [w23,w55,w105,w148,w195,w205] (n (n (n z [w23,w55,w105,w158,w205,w245] z) [w23,w55,w105,w163,w205,w238] z) [w23,w55,w105,w165,w205,w238] (n z [w23,w55,w105,w166,w205,w234] z))) [w23,w55,w105,w166,w205,w238] (n (n (n (n z [w23,w55,w105,w166,w222,w238] z) [w23,w55,w105,w172,w205,w238] z) [w23,w55,w105,w177,w245,w296] (n z [w23,w55,w105,w189,w205,w338] z)) [w23,w55,w105,w189,w234,w296] (n (n (n z [w23,w55,w105,w189,w238,w296] z) [w23,w55,w105,w192,w238,w296] z) [w23,w55,w105,w192,w245,w296] (n z [w23,w55,w105,w195,w205,w338] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbbbab : t5abbbbab.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbbba := (n t5abbbbaa [w23,w55,w105,w144,w205,w234] t5abbbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbbba : t5abbbba.all (blocked 4 t4) = true := by
  simp only [t5abbbba, ReplayTree.all, n, ht5abbbbaa, ht5abbbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abbbbba := (n (n (n (n (n z [w23,w55,w105,w195,w238,w292] z) [w23,w55,w105,w195,w238,w296] z) [w23,w55,w105,w205,w234,w286] (n (n z [w23,w55,w105,w205,w234,w343] z) [w23,w55,w105,w205,w238,w286] z)) [w23,w55,w105,w205,w244,w338] (n (n (n z [w23,w55,w105,w205,w245,w296] z) [w23,w55,w105,w205,w248,w349] z) [w23,w55,w105,w238,w248,w292] (n z [w23,w55,w105,w238,w271,w296] z))) [w23,w55,w106,w134,w195,w205] (n (n (n (n z [w23,w55,w109,w134,w195,w205] z) [w23,w55,w110,w134,w195,w205] z) [w23,w55,w113,w134,w177,w213] (n (n z [w23,w55,w113,w134,w192,w205] z) [w23,w55,w113,w134,w195,w205] z)) [w23,w55,w113,w139,w177,w205] (n (n (n z [w23,w55,w114,w147,w177,w205] z) [w23,w55,w121,w131,w195,w205] z) [w23,w55,w121,w134,w189,w205] (n z [w23,w55,w121,w134,w192,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbbbba : t5abbbbba.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbbbbb := (n (n (n (n (n z [w23,w55,w121,w134,w195,w222] z) [w23,w55,w121,w134,w205,w248] z) [w23,w55,w121,w134,w205,w271] (n (n z [w23,w55,w121,w137,w177,w205] z) [w23,w55,w121,w139,w177,w205] z)) [w23,w55,w121,w144,w205,w238] (n (n (n z [w23,w55,w121,w166,w205,w238] z) [w23,w55,w125,w134,w195,w205] z) [w23,w55,w131,w195,w205,w329] (n z [w23,w55,w134,w144,w205,w309] z))) [w23,w55,w134,w144,w296,w313] (n (n (n (n z [w23,w55,w134,w146,w195,w205] z) [w23,w55,w134,w166,w205,w313] z) [w23,w55,w134,w189,w205,w309] (n z [w23,w55,w134,w195,w205,w309] z)) [w23,w55,w134,w195,w296,w313] (n (n (n z [w23,w55,w144,w146,w177,w205] z) [w23,w55,w195,w238,w296,w313] z) [w23,w55,w238,w248,w296,w313] (n z [w23,w56,w91,w105,w205,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbbbbb : t5abbbbbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbbbb := (n t5abbbbba [w23,w55,w121,w134,w195,w205] t5abbbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbbbb : t5abbbbb.all (blocked 4 t4) = true := by
  simp only [t5abbbbb, ReplayTree.all, n, ht5abbbbba, ht5abbbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abbbb := (n t5abbbba [w23,w55,w105,w195,w234,w296] t5abbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbbb : t5abbbb.all (blocked 4 t4) = true := by
  simp only [t5abbbb, ReplayTree.all, n, ht5abbbba, ht5abbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abbb := (n t5abbba [w23,w55,w105,w135,w195,w205] t5abbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbb : t5abbb.all (blocked 4 t4) = true := by
  simp only [t5abbb, ReplayTree.all, n, ht5abbba, ht5abbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abb := (n t5abba [w23,w55,w91,w105,w238,w292] t5abbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abb : t5abb.all (blocked 4 t4) = true := by
  simp only [t5abb, ReplayTree.all, n, ht5abba, ht5abbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5ab := (n t5aba [w23,w38,w105,w166,w205,w268] t5abb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5ab : t5ab.all (blocked 4 t4) = true := by
  simp only [t5ab, ReplayTree.all, n, ht5aba, ht5abb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5a := (n t5aa [w21,w55,w121,w134,w177,w205] t5ab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5a : t5a.all (blocked 4 t4) = true := by
  simp only [t5a, ReplayTree.all, n, ht5aa, ht5ab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baaaaaa := (n (n (n (n (n z [w23,w58,w91,w105,w205,w238] z) [w23,w58,w105,w134,w195,w205] z) [w23,w59,w73,w105,w195,w249] (n (n z [w23,w59,w73,w146,w195,w205] z) [w23,w59,w91,w105,w177,w249] z)) [w23,w59,w91,w146,w177,w205] (n (n (n z [w23,w60,w69,w105,w205,w238] z) [w23,w60,w73,w105,w205,w234] z) [w23,w60,w73,w105,w205,w238] (n z [w23,w60,w73,w105,w205,w245] z))) [w23,w60,w73,w105,w213,w238] (n (n (n (n z [w23,w60,w73,w105,w222,w238] z) [w23,w60,w73,w113,w205,w238] z) [w23,w60,w73,w121,w205,w238] (n (n z [w23,w60,w73,w134,w205,w313] z) [w23,w60,w73,w205,w238,w313] z)) [w23,w60,w84,w105,w205,w238] (n (n (n z [w23,w60,w91,w105,w205,w238] z) [w23,w60,w105,w131,w177,w205] z) [w23,w60,w105,w134,w173,w205] (n z [w23,w60,w105,w134,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaaaaa : t5baaaaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5baaaaab := (n (n (n (n (n z [w23,w60,w105,w134,w177,w222] z) [w23,w60,w105,w134,w177,w296] z) [w23,w60,w105,w134,w192,w205] (n (n z [w23,w60,w105,w134,w195,w205] z) [w23,w60,w105,w134,w205,w238] z)) [w23,w60,w105,w134,w205,w263] (n (n (n z [w23,w60,w105,w134,w205,w270] z) [w23,w60,w105,w134,w205,w313] z) [w23,w60,w105,w139,w177,w205] (n z [w23,w60,w105,w158,w205,w238] z))) [w23,w60,w105,w163,w205,w238] (n (n (n (n z [w23,w60,w105,w177,w238,w296] z) [w23,w60,w105,w205,w238,w296] z) [w23,w60,w113,w134,w177,w205] (n z [w23,w60,w121,w134,w177,w205] z)) [w23,w61,w73,w105,w205,w238] (n (n (n z [w23,w62,w105,w134,w177,w205] z) [w23,w63,w69,w105,w205,w234] z) [w23,w63,w69,w149,w205,w238] (n z [w23,w63,w73,w105,w204,w250] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaaaab : t5baaaaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5baaaaa := (n t5baaaaaa [w23,w60,w105,w134,w177,w213] t5baaaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaaaa : t5baaaaa.all (blocked 4 t4) = true := by
  simp only [t5baaaaa, ReplayTree.all, n, ht5baaaaaa, ht5baaaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baaaaba := (n (n (n (n (n z [w23,w63,w73,w105,w205,w235] z) [w23,w63,w73,w105,w205,w250] z) [w23,w63,w73,w105,w222,w234] (n (n z [w23,w63,w73,w105,w234,w329] z) [w23,w63,w73,w105,w238,w249] z)) [w23,w63,w73,w121,w205,w234] (n (n (n z [w23,w63,w73,w146,w205,w238] z) [w23,w63,w73,w205,w234,w309] z) [w23,w63,w91,w105,w205,w234] (n z [w23,w63,w103,w147,w177,w205] z))) [w23,w63,w103,w158,w205,w238] (n (n (n (n z [w23,w63,w105,w128,w205,w238] z) [w23,w63,w105,w131,w173,w205] z) [w23,w63,w105,w131,w177,w205] (n (n z [w23,w63,w105,w131,w177,w222] z) [w23,w63,w105,w131,w177,w292] z)) [w23,w63,w105,w131,w195,w205] (n (n (n z [w23,w63,w105,w131,w205,w238] z) [w23,w63,w105,w131,w205,w263] z) [w23,w63,w105,w131,w205,w271] (n z [w23,w63,w105,w131,w205,w279] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaaaba : t5baaaaba.all (blocked 4 t4) = true := by
  decide +kernel
def t5baaaabb := (n (n (n (n (n z [w23,w63,w105,w131,w205,w339] z) [w23,w63,w105,w132,w177,w205] z) [w23,w63,w105,w134,w173,w251] (n (n z [w23,w63,w105,w134,w177,w249] z) [w23,w63,w105,w134,w204,w263] z)) [w23,w63,w105,w134,w205,w232] (n (n (n z [w23,w63,w105,w134,w205,w234] z) [w23,w63,w105,w134,w205,w238] z) [w23,w63,w105,w134,w205,w260] (n z [w23,w63,w105,w134,w205,w263] z))) [w23,w63,w105,w134,w205,w265] (n (n (n (n z [w23,w63,w105,w134,w205,w352] z) [w23,w63,w105,w134,w205,w357] z) [w23,w63,w105,w134,w222,w238] (n z [w23,w63,w105,w134,w222,w263] z)) [w23,w63,w105,w134,w263,w296] (n (n (n z [w23,w63,w105,w147,w177,w205] z) [w23,w63,w105,w156,w205,w238] z) [w23,w63,w105,w158,w205,w234] (n z [w23,w63,w105,w158,w205,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaaabb : t5baaaabb.all (blocked 4 t4) = true := by
  decide +kernel
def t5baaaab := (n t5baaaaba [w23,w63,w105,w131,w205,w313] t5baaaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaaab : t5baaaab.all (blocked 4 t4) = true := by
  simp only [t5baaaab, ReplayTree.all, n, ht5baaaaba, ht5baaaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baaaa := (n t5baaaaa [w23,w63,w73,w105,w205,w234] t5baaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaaa : t5baaaa.all (blocked 4 t4) = true := by
  simp only [t5baaaa, ReplayTree.all, n, ht5baaaaa, ht5baaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baaabaa := (n (n (n (n (n z [w23,w63,w105,w161,w205,w238] z) [w23,w63,w105,w166,w205,w234] z) [w23,w63,w105,w205,w234,w278] (n (n z [w23,w63,w105,w205,w234,w296] z) [w23,w63,w105,w205,w234,w338] z)) [w23,w63,w105,w205,w238,w349] (n (n (n z [w23,w63,w105,w205,w238,w355] z) [w23,w63,w105,w238,w261,w296] z) [w23,w63,w121,w131,w177,w205] (n z [w23,w63,w121,w134,w205,w238] z))) [w23,w63,w121,w134,w205,w263] (n (n (n (n z [w23,w63,w121,w158,w205,w238] z) [w23,w63,w131,w177,w205,w329] z) [w23,w63,w134,w146,w177,w205] (n (n z [w23,w63,w134,w159,w205,w313] z) [w23,w63,w158,w205,w238,w313] z)) [w23,w64,w73,w105,w205,w238] (n (n (n z [w23,w64,w105,w134,w177,w205] z) [w23,w65,w105,w134,w205,w271] z) [w23,w65,w105,w166,w205,w238] (n z [w23,w68,w73,w105,w177,w249] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaabaa : t5baaabaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5baaabab := (n (n (n (n (n z [w23,w73,w105,w205,w234,w268] z) [w23,w87,w105,w156,w205,w238] z) [w23,w91,w105,w134,w205,w260] (n (n z [w23,w91,w105,w156,w205,w238] z) [w23,w91,w105,w205,w234,w260] z)) [w23,w91,w105,w205,w238,w260] (n (n (n z [w23,w105,w131,w156,w195,w205] z) [w23,w105,w131,w165,w177,w205] z) [w23,w105,w134,w144,w205,w260] (n z [w23,w105,w134,w156,w195,w205] z))) [w23,w105,w134,w166,w205,w263] (n (n (n (n z [w23,w105,w134,w189,w205,w260] z) [w23,w105,w134,w195,w205,w260] z) [w23,w105,w134,w205,w260,w268] (n z [w23,w105,w134,w205,w261,w271] z)) [w23,w105,w156,w165,w205,w238] (n (n (n z [w23,w105,w156,w195,w205,w238] z) [w23,w105,w156,w205,w238,w248] z) [w23,w105,w158,w205,w238,w271] (n z [w23,w105,w159,w166,w205,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaabab : t5baaabab.all (blocked 4 t4) = true := by
  decide +kernel
def t5baaaba := (n t5baaabaa [w23,w68,w73,w146,w177,w205] t5baaabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaaba : t5baaaba.all (blocked 4 t4) = true := by
  simp only [t5baaaba, ReplayTree.all, n, ht5baaabaa, ht5baaabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baaabba := (n (n (n (n (n z [w26,w47,w55,w105,w177,w296] z) [w26,w55,w73,w105,w222,w238] z) [w26,w55,w73,w121,w205,w238] (n (n z [w26,w55,w105,w134,w177,w222] z) [w26,w55,w121,w134,w177,w205] z)) [w27,w46,w55,w73,w205,w313] (n (n (n z [w27,w46,w55,w105,w177,w296] z) [w27,w55,w91,w105,w222,w238] z) [w27,w55,w91,w121,w205,w238] (n z [w27,w55,w105,w134,w195,w222] z))) [w27,w55,w121,w134,w195,w205] (n (n (n (n z [w28,w38,w55,w91,w121,w173] z) [w28,w38,w63,w73,w121,w173] z) [w29,w55,w73,w105,w222,w238] (n (n z [w30,w55,w73,w105,w222,w238] z) [w30,w55,w121,w134,w177,w205] z)) [w31,w38,w55,w91,w105,w173] (n (n (n z [w31,w38,w63,w73,w105,w173] z) [w31,w38,w63,w105,w177,w296] z) [w31,w55,w91,w105,w205,w238] (n z [w31,w55,w105,w134,w195,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaabba : t5baaabba.all (blocked 4 t4) = true := by
  decide +kernel
def t5baaabbb := (n (n (n (n (n z [w32,w38,w63,w69,w177,w222] z) [w33,w55,w121,w134,w177,w205] z) [w34,w55,w73,w105,w222,w238] (n (n z [w34,w55,w121,w134,w177,w205] z) [w35,w38,w55,w69,w195,w205] z)) [w35,w38,w63,w69,w177,w205] (n (n (n z [w35,w38,w63,w73,w205,w313] z) [w35,w55,w91,w105,w205,w238] z) [w35,w55,w105,w134,w195,w205] (n z [w36,w55,w73,w105,w222,w248] z))) [w36,w55,w121,w144,w177,w205] (n (n (n (n z [w36,w59,w73,w105,w195,w222] z) [w36,w59,w91,w121,w177,w205] z) [w36,w63,w73,w105,w222,w238] (n z [w36,w63,w121,w134,w177,w205] z)) [w36,w68,w73,w105,w177,w222] (n (n (n z [w36,w68,w73,w121,w177,w205] z) [w37,w55,w73,w105,w195,w222] z) [w37,w55,w91,w121,w177,w205] (n z [w37,w63,w73,w105,w177,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaabbb : t5baaabbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5baaabb := (n t5baaabba [w32,w38,w55,w69,w195,w222] t5baaabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaabb : t5baaabb.all (blocked 4 t4) = true := by
  simp only [t5baaabb, ReplayTree.all, n, ht5baaabba, ht5baaabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baaab := (n t5baaaba [w26,w47,w55,w73,w205,w313] t5baaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaab : t5baaab.all (blocked 4 t4) = true := by
  simp only [t5baaab, ReplayTree.all, n, ht5baaaba, ht5baaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baaa := (n t5baaaa [w23,w63,w105,w158,w222,w238] t5baaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaa : t5baaa.all (blocked 4 t4) = true := by
  simp only [t5baaa, ReplayTree.all, n, ht5baaaa, ht5baaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baabaaa := (n (n (n (n (n z [w38,w50,w55,w73,w121,w204] z) [w38,w50,w55,w73,w221,w313] z) [w38,w50,w55,w103,w177,w222] (n (n z [w38,w50,w55,w120,w177,w296] z) [w38,w50,w55,w121,w296,w313] z)) [w38,w50,w55,w222,w296,w313] (n (n (n z [w38,w50,w73,w105,w222,w260] z) [w38,w50,w73,w121,w205,w260] z) [w38,w50,w105,w156,w177,w222] (n z [w38,w50,w105,w158,w222,w263] z))) [w38,w50,w121,w156,w177,w205] (n (n (n (n z [w38,w50,w121,w158,w205,w263] z) [w38,w55,w63,w73,w121,w204] z) [w38,w55,w63,w103,w177,w222] (n (n z [w38,w55,w63,w121,w296,w313] z) [w38,w55,w63,w222,w296,w313] z)) [w38,w55,w65,w84,w205,w313] (n (n (n z [w38,w55,w65,w105,w192,w296] z) [w38,w55,w69,w105,w184,w222] z) [w38,w55,w69,w105,w189,w222] (n z [w38,w55,w69,w105,w192,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baabaaa : t5baabaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5baabaab := (n (n (n (n (n z [w38,w55,w69,w105,w195,w305] z) [w38,w55,w69,w105,w222,w248] z) [w38,w55,w69,w105,w222,w271] (n (n z [w38,w55,w69,w105,w222,w288] z) [w38,w55,w69,w107,w195,w222] z)) [w38,w55,w69,w121,w189,w205] (n (n (n z [w38,w55,w69,w121,w195,w222] z) [w38,w55,w69,w149,w195,w222] z) [w38,w55,w69,w195,w222,w313] (n z [w38,w55,w69,w195,w222,w329] z))) [w38,w55,w69,w195,w222,w336] (n (n (n (n z [w38,w55,w70,w105,w195,w222] z) [w38,w55,w71,w105,w195,w222] z) [w38,w55,w72,w105,w195,w222] (n z [w38,w55,w73,w91,w121,w204] z)) [w38,w55,w73,w103,w195,w222] (n (n (n z [w38,w55,w73,w105,w184,w222] z) [w38,w55,w73,w105,w184,w336] z) [w38,w55,w73,w105,w185,w222] (n z [w38,w55,w73,w105,w186,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baabaab : t5baabaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5baabaa := (n t5baabaaa [w38,w55,w69,w105,w195,w222] t5baabaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baabaa : t5baabaa.all (blocked 4 t4) = true := by
  simp only [t5baabaa, ReplayTree.all, n, ht5baabaaa, ht5baabaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baababa := (n (n (n (n (n z [w38,w55,w73,w105,w188,w222] z) [w38,w55,w73,w105,w189,w222] z) [w38,w55,w73,w105,w189,w336] (n (n z [w38,w55,w73,w105,w190,w222] z) [w38,w55,w73,w105,w191,w222] z)) [w38,w55,w73,w105,w192,w222] (n (n (n z [w38,w55,w73,w105,w193,w222] z) [w38,w55,w73,w105,w194,w222] z) [w38,w55,w73,w105,w195,w220] (n z [w38,w55,w73,w105,w195,w221] z))) [w38,w55,w73,w105,w195,w222] (n (n (n (n z [w38,w55,w73,w105,w195,w231] z) [w38,w55,w73,w105,w195,w254] z) [w38,w55,w73,w105,w195,w305] (n (n z [w38,w55,w73,w105,w196,w222] z) [w38,w55,w73,w105,w197,w205] z)) [w38,w55,w73,w105,w197,w222] (n (n (n z [w38,w55,w73,w105,w199,w222] z) [w38,w55,w73,w105,w200,w221] z) [w38,w55,w73,w105,w200,w222] (n z [w38,w55,w73,w105,w202,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baababa : t5baababa.all (blocked 4 t4) = true := by
  decide +kernel
def t5baababb := (n (n (n (n (n z [w38,w55,w73,w105,w214,w220] z) [w38,w55,w73,w105,w214,w222] z) [w38,w55,w73,w105,w216,w222] (n (n z [w38,w55,w73,w105,w217,w222] z) [w38,w55,w73,w105,w220,w271] z)) [w38,w55,w73,w105,w221,w248] (n (n (n z [w38,w55,w73,w105,w222,w228] z) [w38,w55,w73,w105,w222,w240] z) [w38,w55,w73,w105,w222,w241] (n z [w38,w55,w73,w105,w222,w244] z))) [w38,w55,w73,w105,w222,w245] (n (n (n (n z [w38,w55,w73,w105,w222,w248] z) [w38,w55,w73,w105,w222,w266] z) [w38,w55,w73,w105,w222,w268] (n z [w38,w55,w73,w105,w222,w270] z)) [w38,w55,w73,w105,w222,w271] (n (n (n z [w38,w55,w73,w105,w222,w276] z) [w38,w55,w73,w105,w222,w288] z) [w38,w55,w73,w106,w195,w222] (n z [w38,w55,w73,w108,w195,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baababb : t5baababb.all (blocked 4 t4) = true := by
  decide +kernel
def t5baabab := (n t5baababa [w38,w55,w73,w105,w212,w222] t5baababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baabab : t5baabab.all (blocked 4 t4) = true := by
  simp only [t5baabab, ReplayTree.all, n, ht5baababa, ht5baababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baaba := (n t5baabaa [w38,w55,w73,w105,w187,w222] t5baabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaba : t5baaba.all (blocked 4 t4) = true := by
  simp only [t5baaba, ReplayTree.all, n, ht5baabaa, ht5baabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baabbaa := (n (n (n (n (n z [w38,w55,w73,w110,w195,w222] z) [w38,w55,w73,w113,w192,w222] z) [w38,w55,w73,w113,w195,w222] (n (n z [w38,w55,w73,w119,w195,w205] z) [w38,w55,w73,w120,w177,w221] z)) [w38,w55,w73,w121,w184,w205] (n (n (n z [w38,w55,w73,w121,w184,w222] z) [w38,w55,w73,w121,w189,w205] z) [w38,w55,w73,w121,w189,w222] (n z [w38,w55,w73,w121,w189,w251] z))) [w38,w55,w73,w121,w189,w329] (n (n (n (n z [w38,w55,w73,w121,w189,w336] z) [w38,w55,w73,w121,w191,w205] z) [w38,w55,w73,w121,w192,w213] (n (n z [w38,w55,w73,w121,w192,w222] z) [w38,w55,w73,w121,w195,w213] z)) [w38,w55,w73,w121,w195,w222] (n (n (n z [w38,w55,w73,w121,w204,w214] z) [w38,w55,w73,w121,w205,w214] z) [w38,w55,w73,w121,w205,w244] (n z [w38,w55,w73,w121,w205,w268] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baabbaa : t5baabbaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5baabbab := (n (n (n (n (n z [w38,w55,w73,w121,w222,w271] z) [w38,w55,w73,w125,w195,w222] z) [w38,w55,w73,w146,w195,w222] (n (n z [w38,w55,w73,w184,w222,w313] z) [w38,w55,w73,w184,w222,w318] z)) [w38,w55,w73,w189,w205,w322] (n (n (n z [w38,w55,w73,w189,w222,w309] z) [w38,w55,w73,w189,w222,w313] z) [w38,w55,w73,w192,w222,w313] (n z [w38,w55,w73,w192,w222,w319] z))) [w38,w55,w73,w195,w222,w309] (n (n (n (n z [w38,w55,w73,w195,w222,w313] z) [w38,w55,w73,w195,w222,w318] z) [w38,w55,w73,w195,w222,w324] (n z [w38,w55,w73,w222,w248,w313] z)) [w38,w55,w73,w222,w271,w313] (n (n (n z [w38,w55,w74,w105,w195,w222] z) [w38,w55,w75,w105,w195,w222] z) [w38,w55,w76,w105,w195,w222] (n z [w38,w55,w77,w105,w195,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baabbab : t5baabbab.all (blocked 4 t4) = true := by
  decide +kernel
def t5baabba := (n t5baabbaa [w38,w55,w73,w121,w222,w248] t5baabbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baabba : t5baabba.all (blocked 4 t4) = true := by
  simp only [t5baabba, ReplayTree.all, n, ht5baabbaa, ht5baabbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baabbba := (n (n (n (n (n z [w38,w55,w80,w105,w177,w222] z) [w38,w55,w80,w121,w173,w205] z) [w38,w55,w80,w121,w177,w205] (n (n z [w38,w55,w80,w121,w177,w222] z) [w38,w55,w80,w121,w177,w296] z)) [w38,w55,w80,w121,w177,w301] (n (n (n z [w38,w55,w80,w121,w195,w205] z) [w38,w55,w80,w121,w205,w238] z) [w38,w55,w80,w121,w205,w263] (n z [w38,w55,w80,w121,w205,w287] z))) [w38,w55,w80,w121,w205,w313] (n (n (n (n z [w38,w55,w80,w177,w205,w336] z) [w38,w55,w81,w121,w177,w205] z) [w38,w55,w82,w121,w177,w205] (n (n z [w38,w55,w83,w121,w177,w205] z) [w38,w55,w84,w105,w192,w222] z)) [w38,w55,w84,w105,w195,w222] (n (n (n z [w38,w55,w84,w113,w177,w222] z) [w38,w55,w84,w121,w173,w205] z) [w38,w55,w84,w121,w177,w205] (n z [w38,w55,w84,w121,w177,w213] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baabbba : t5baabbba.all (blocked 4 t4) = true := by
  decide +kernel
def t5baabbbb := (n (n (n (n (n z [w38,w55,w84,w121,w177,w296] z) [w38,w55,w84,w121,w177,w302] z) [w38,w55,w84,w121,w192,w205] (n (n z [w38,w55,w84,w121,w195,w205] z) [w38,w55,w84,w121,w205,w238] z)) [w38,w55,w84,w121,w205,w263] (n (n (n z [w38,w55,w84,w121,w205,w313] z) [w38,w55,w85,w121,w177,w205] z) [w38,w55,w86,w121,w177,w205] (n z [w38,w55,w87,w94,w205,w313] z))) [w38,w55,w87,w105,w173,w222] (n (n (n (n z [w38,w55,w87,w105,w177,w222] z) [w38,w55,w87,w105,w177,w305] z) [w38,w55,w87,w105,w195,w222] (n z [w38,w55,w87,w105,w222,w238] z)) [w38,w55,w87,w105,w222,w263] (n (n (n z [w38,w55,w87,w105,w222,w279] z) [w38,w55,w87,w105,w222,w288] z) [w38,w55,w87,w121,w173,w205] (n z [w38,w55,w87,w121,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baabbbb : t5baabbbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5baabbb := (n t5baabbba [w38,w55,w84,w121,w177,w222] t5baabbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baabbb : t5baabbb.all (blocked 4 t4) = true := by
  simp only [t5baabbb, ReplayTree.all, n, ht5baabbba, ht5baabbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baabb := (n t5baabba [w38,w55,w79,w105,w195,w222] t5baabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baabb : t5baabb.all (blocked 4 t4) = true := by
  simp only [t5baabb, ReplayTree.all, n, ht5baabba, ht5baabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baab := (n t5baaba [w38,w55,w73,w109,w195,w222] t5baabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baab : t5baab.all (blocked 4 t4) = true := by
  simp only [t5baab, ReplayTree.all, n, ht5baaba, ht5baabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baa := (n t5baaa [w37,w63,w73,w121,w177,w205] t5baab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baa : t5baa.all (blocked 4 t4) = true := by
  simp only [t5baa, ReplayTree.all, n, ht5baaa, ht5baab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5babaaaa := (n (n (n (n (n z [w38,w55,w87,w121,w177,w292] z) [w38,w55,w87,w121,w177,w296] z) [w38,w55,w87,w121,w195,w205] (n (n z [w38,w55,w87,w121,w205,w238] z) [w38,w55,w87,w121,w205,w263] z)) [w38,w55,w87,w121,w205,w279] (n (n (n z [w38,w55,w87,w121,w205,w288] z) [w38,w55,w87,w121,w205,w313] z) [w38,w55,w87,w149,w177,w222] (n z [w38,w55,w87,w177,w205,w336] z))) [w38,w55,w87,w177,w222,w329] (n (n (n (n z [w38,w55,w87,w177,w222,w336] z) [w38,w55,w88,w121,w177,w205] z) [w38,w55,w89,w105,w177,w222] (n (n z [w38,w55,w89,w121,w177,w205] z) [w38,w55,w90,w121,w177,w205] z)) [w38,w55,w91,w94,w205,w313] (n (n (n z [w38,w55,w91,w105,w121,w204] z) [w38,w55,w91,w105,w177,w220] z) [w38,w55,w91,w105,w184,w222] (n z [w38,w55,w91,w105,w189,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babaaaa : t5babaaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5babaaab := (n (n (n (n (n z [w38,w55,w91,w105,w195,w222] z) [w38,w55,w91,w105,w204,w220] z) [w38,w55,w91,w105,w220,w263] (n (n z [w38,w55,w91,w105,w222,w248] z) [w38,w55,w91,w105,w222,w271] z)) [w38,w55,w91,w113,w177,w222] (n (n (n z [w38,w55,w91,w119,w177,w205] z) [w38,w55,w91,w120,w177,w205] z) [w38,w55,w91,w121,w173,w205] (n z [w38,w55,w91,w121,w173,w210] z))) [w38,w55,w91,w121,w173,w222] (n (n (n (n z [w38,w55,w91,w121,w173,w251] z) [w38,w55,w91,w121,w173,w296] z) [w38,w55,w91,w121,w173,w329] (n z [w38,w55,w91,w121,w173,w336] z)) [w38,w55,w91,w121,w174,w205] (n (n (n z [w38,w55,w91,w121,w175,w205] z) [w38,w55,w91,w121,w176,w205] z) [w38,w55,w91,w121,w177,w204] (n z [w38,w55,w91,w121,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babaaab : t5babaaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5babaaa := (n t5babaaaa [w38,w55,w91,w105,w192,w222] t5babaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babaaa : t5babaaa.all (blocked 4 t4) = true := by
  simp only [t5babaaa, ReplayTree.all, n, ht5babaaaa, ht5babaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5babaaba := (n (n (n (n (n z [w38,w55,w91,w121,w177,w207] z) [w38,w55,w91,w121,w177,w208] z) [w38,w55,w91,w121,w177,w211] (n (n z [w38,w55,w91,w121,w177,w213] z) [w38,w55,w91,w121,w177,w222] z)) [w38,w55,w91,w121,w177,w229] (n (n (n z [w38,w55,w91,w121,w177,w249] z) [w38,w55,w91,w121,w177,w292] z) [w38,w55,w91,w121,w177,w296] (n z [w38,w55,w91,w121,w177,w301] z))) [w38,w55,w91,w121,w177,w307] (n (n (n (n z [w38,w55,w91,w121,w178,w205] z) [w38,w55,w91,w121,w179,w205] z) [w38,w55,w91,w121,w180,w205] (n (n z [w38,w55,w91,w121,w181,w205] z) [w38,w55,w91,w121,w183,w205] z)) [w38,w55,w91,w121,w189,w205] (n (n (n z [w38,w55,w91,w121,w192,w205] z) [w38,w55,w91,w121,w195,w205] z) [w38,w55,w91,w121,w195,w222] (n z [w38,w55,w91,w121,w204] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babaaba : t5babaaba.all (blocked 4 t4) = true := by
  decide +kernel
def t5babaabb := (n (n (n (n (n z [w38,w55,w91,w121,w204,w263] z) [w38,w55,w91,w121,w205,w209] z) [w38,w55,w91,w121,w205,w226] (n (n z [w38,w55,w91,w121,w205,w232] z) [w38,w55,w91,w121,w205,w234] z)) [w38,w55,w91,w121,w205,w238] (n (n (n z [w38,w55,w91,w121,w205,w248] z) [w38,w55,w91,w121,w205,w260] z) [w38,w55,w91,w121,w205,w263] (n z [w38,w55,w91,w121,w205,w265] z))) [w38,w55,w91,w121,w205,w271] (n (n (n (n z [w38,w55,w91,w121,w205,w279] z) [w38,w55,w91,w121,w205,w287] z) [w38,w55,w91,w121,w205,w309] (n z [w38,w55,w91,w121,w205,w313] z)) [w38,w55,w91,w121,w205,w321] (n (n (n z [w38,w55,w91,w121,w205,w352] z) [w38,w55,w91,w121,w205,w357] z) [w38,w55,w91,w121,w222,w238] (n z [w38,w55,w91,w121,w222,w263] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babaabb : t5babaabb.all (blocked 4 t4) = true := by
  decide +kernel
def t5babaab := (n t5babaaba [w38,w55,w91,w121,w204,w205] t5babaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babaab : t5babaab.all (blocked 4 t4) = true := by
  simp only [t5babaab, ReplayTree.all, n, ht5babaaba, ht5babaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5babaa := (n t5babaaa [w38,w55,w91,w121,w177,w206] t5babaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babaa : t5babaa.all (blocked 4 t4) = true := by
  simp only [t5babaa, ReplayTree.all, n, ht5babaaa, ht5babaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bababaa := (n (n (n (n (n z [w38,w55,w91,w121,w296,w313] z) [w38,w55,w91,w127,w177,w205] z) [w38,w55,w91,w151,w177,w205] (n (n z [w38,w55,w91,w173,w205,w322] z) [w38,w55,w91,w177,w205,w322] z)) [w38,w55,w91,w198,w205,w309] (n (n (n z [w38,w55,w91,w205,w309,w322] z) [w38,w55,w92,w121,w177,w205] z) [w38,w55,w93,w105,w177,w205] (n z [w38,w55,w93,w121,w177,w205] z))) [w38,w55,w94,w105,w195,w292] (n (n (n (n z [w38,w55,w94,w105,w205,w288] z) [w38,w55,w95,w105,w200,w205] z) [w38,w55,w95,w120,w177,w205] (n (n z [w38,w55,w95,w121,w177,w205] z) [w38,w55,w97,w121,w177,w205] z)) [w38,w55,w98,w121,w177,w205] (n (n (n z [w38,w55,w100,w105,w195,w222] z) [w38,w55,w102,w121,w177,w205] z) [w38,w55,w103,w105,w195,w222] (n z [w38,w55,w103,w114,w177,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bababaa : t5bababaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5bababab := (n (n (n (n (n z [w38,w55,w103,w158,w195,w222] z) [w38,w55,w103,w177,w195,w222] z) [w38,w55,w103,w195,w205,w222] (n (n z [w38,w55,w103,w195,w222] z) [w38,w55,w104,w105,w195,w222] z)) [w38,w55,w105,w114,w177,w222] (n (n (n z [w38,w55,w105,w128,w195,w222] z) [w38,w55,w105,w131,w195,w222] z) [w38,w55,w105,w134,w184,w222] (n z [w38,w55,w105,w134,w189,w222] z))) [w38,w55,w105,w134,w192,w222] (n (n (n (n z [w38,w55,w105,w134,w195,w222] z) [w38,w55,w105,w134,w222,w248] z) [w38,w55,w105,w134,w222,w271] (n z [w38,w55,w105,w142,w177,w222] z)) [w38,w55,w105,w144,w195,w222] (n (n (n z [w38,w55,w105,w144,w222,w248] z) [w38,w55,w105,w156,w195,w222] z) [w38,w55,w105,w158,w184,w222] (n z [w38,w55,w105,w158,w189,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bababab : t5bababab.all (blocked 4 t4) = true := by
  decide +kernel
def t5bababa := (n t5bababaa [w38,w55,w103,w119,w195,w205] t5bababab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bababa : t5bababa.all (blocked 4 t4) = true := by
  simp only [t5bababa, ReplayTree.all, n, ht5bababaa, ht5bababab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bababba := (n (n (n (n (n z [w38,w55,w105,w158,w195,w222] z) [w38,w55,w105,w158,w222,w248] z) [w38,w55,w105,w158,w222,w271] (n (n z [w38,w55,w105,w161,w195,w222] z) [w38,w55,w105,w165,w177,w222] z)) [w38,w55,w105,w166,w195,w222] (n (n (n z [w38,w55,w105,w166,w222,w271] z) [w38,w55,w105,w184,w222,w284] z) [w38,w55,w105,w184,w222,w296] (n z [w38,w55,w105,w189,w198,w296] z))) [w38,w55,w105,w189,w222,w278] (n (n (n (n z [w38,w55,w105,w189,w222,w286] z) [w38,w55,w105,w189,w222,w296] z) [w38,w55,w105,w192,w222,w296] (n (n z [w38,w55,w105,w195,w198,w296] z) [w38,w55,w105,w195,w222,w278] z)) [w38,w55,w105,w195,w222,w284] (n (n (n z [w38,w55,w105,w195,w222,w292] z) [w38,w55,w105,w195,w222,w296] z) [w38,w55,w105,w195,w222,w304] (n z [w38,w55,w105,w195,w222,w349] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bababba : t5bababba.all (blocked 4 t4) = true := by
  decide +kernel
def t5bababbb := (n (n (n (n (n z [w38,w55,w105,w195,w292,w305] z) [w38,w55,w105,w198,w205,w286] z) [w38,w55,w105,w222,w248,w296] (n (n z [w38,w55,w105,w222,w271,w296] z) [w38,w55,w111,w121,w177,w205] z)) [w38,w55,w112,w121,w177,w205] (n (n (n z [w38,w55,w114,w119,w177,w205] z) [w38,w55,w114,w121,w177,w205] z) [w38,w55,w115,w121,w177,w205] (n z [w38,w55,w119,w158,w195,w205] z))) [w38,w55,w119,w166,w177,w205] (n (n (n (n z [w38,w55,w120,w144,w177,w205] z) [w38,w55,w121,w134,w189,w205] z) [w38,w55,w121,w134,w195,w222] (n z [w38,w55,w121,w136,w177,w205] z)) [w38,w55,w121,w137,w177,w205] (n (n (n z [w38,w55,w121,w139,w177,w205] z) [w38,w55,w121,w142,w177,w205] z) [w38,w55,w121,w144,w173,w205] (n z [w38,w55,w121,w144,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bababbb : t5bababbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5bababb := (n t5bababba [w38,w55,w105,w195,w222,w355] t5bababbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bababb : t5bababb.all (blocked 4 t4) = true := by
  simp only [t5bababb, ReplayTree.all, n, ht5bababba, ht5bababbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5babab := (n t5bababa [w38,w55,w105,w158,w192,w222] t5bababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babab : t5babab.all (blocked 4 t4) = true := by
  simp only [t5babab, ReplayTree.all, n, ht5bababa, ht5bababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baba := (n t5babaa [w38,w55,w91,w121,w263,w296] t5babab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baba : t5baba.all (blocked 4 t4) = true := by
  simp only [t5baba, ReplayTree.all, n, ht5babaa, ht5babab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5babbaaa := (n (n (n (n (n z [w38,w55,w121,w144,w177,w296] z) [w38,w55,w121,w144,w195,w205] z) [w38,w55,w121,w144,w205,w238] (n (n z [w38,w55,w121,w144,w205,w248] z) [w38,w55,w121,w144,w205,w263] z)) [w38,w55,w121,w144,w205,w313] (n (n (n z [w38,w55,w121,w158,w189,w205] z) [w38,w55,w121,w158,w195,w222] z) [w38,w55,w121,w162,w177,w205] (n z [w38,w55,w121,w163,w177,w205] z))) [w38,w55,w121,w165,w177,w205] (n (n (n (n z [w38,w55,w121,w166,w173,w205] z) [w38,w55,w121,w166,w177,w205] z) [w38,w55,w121,w166,w177,w222] (n (n z [w38,w55,w121,w166,w177,w296] z) [w38,w55,w121,w166,w195,w205] z)) [w38,w55,w121,w166,w205,w238] (n (n (n z [w38,w55,w121,w166,w205,w263] z) [w38,w55,w121,w166,w205,w271] z) [w38,w55,w121,w166,w205,w313] (n z [w38,w55,w121,w172,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babbaaa : t5babbaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5babbaab := (n (n (n (n (n z [w38,w55,w121,w177,w205,w286] z) [w38,w55,w121,w189,w205,w278] z) [w38,w55,w121,w189,w205,w286] (n (n z [w38,w55,w158,w195,w222,w313] z) [w38,w55,w195,w222,w296,w313] z)) [w38,w56,w73,w105,w195,w222] (n (n (n z [w38,w56,w91,w121,w177,w205] z) [w38,w57,w73,w105,w195,w222] z) [w38,w57,w91,w121,w177,w205] (n z [w38,w58,w73,w105,w195,w222] z))) [w38,w58,w91,w121,w177,w205] (n (n (n (n z [w38,w60,w69,w105,w177,w222] z) [w38,w60,w69,w121,w177,w205] z) [w38,w60,w73,w105,w173,w222] (n z [w38,w60,w73,w105,w177,w222] z)) [w38,w60,w73,w105,w192,w222] (n (n (n z [w38,w60,w73,w105,w195,w222] z) [w38,w60,w73,w105,w222,w238] z) [w38,w60,w73,w105,w222,w263] (n z [w38,w60,w73,w105,w222,w270] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babbaab : t5babbaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5babbaa := (n t5babbaaa [w38,w55,w121,w173,w205,w286] t5babbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babbaa : t5babbaa.all (blocked 4 t4) = true := by
  simp only [t5babbaa, ReplayTree.all, n, ht5babbaaa, ht5babbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5babbaba := (n (n (n (n (n z [w38,w60,w73,w121,w173,w205] z) [w38,w60,w73,w121,w177,w205] z) [w38,w60,w73,w121,w177,w213] (n (n z [w38,w60,w73,w121,w177,w222] z) [w38,w60,w73,w121,w177,w296] z)) [w38,w60,w73,w121,w192,w205] (n (n (n z [w38,w60,w73,w121,w195,w205] z) [w38,w60,w73,w121,w205,w238] z) [w38,w60,w73,w121,w205,w263] (n z [w38,w60,w73,w121,w205,w270] z))) [w38,w60,w73,w121,w205,w313] (n (n (n (n z [w38,w60,w73,w177,w222,w313] z) [w38,w60,w73,w205,w222,w313] z) [w38,w60,w84,w105,w177,w222] (n (n z [w38,w60,w84,w121,w177,w205] z) [w38,w60,w91,w105,w177,w222] z)) [w38,w60,w91,w121,w177,w205] (n (n (n z [w38,w60,w105,w121,w177,w296] z) [w38,w60,w105,w134,w177,w222] z) [w38,w60,w105,w158,w177,w222] (n z [w38,w60,w105,w163,w177,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babbaba : t5babbaba.all (blocked 4 t4) = true := by
  decide +kernel
def t5babbabb := (n (n (n (n (n z [w38,w60,w121,w134,w177,w205] z) [w38,w60,w121,w158,w177,w205] z) [w38,w60,w121,w163,w177,w205] (n (n z [w38,w61,w73,w105,w177,w222] z) [w38,w61,w73,w121,w177,w205] z)) [w38,w62,w73,w105,w177,w222] (n (n (n z [w38,w62,w73,w121,w177,w205] z) [w38,w63,w69,w105,w173,w222] z) [w38,w63,w69,w105,w177,w222] (n z [w38,w63,w69,w105,w177,w305] z))) [w38,w63,w69,w105,w195,w222] (n (n (n (n z [w38,w63,w69,w105,w222,w238] z) [w38,w63,w69,w105,w222,w263] z) [w38,w63,w69,w105,w222,w271] (n z [w38,w63,w69,w105,w222,w279] z)) [w38,w63,w69,w121,w173,w205] (n (n (n z [w38,w63,w69,w121,w177,w205] z) [w38,w63,w69,w121,w177,w222] z) [w38,w63,w69,w121,w177,w292] (n z [w38,w63,w69,w121,w195,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babbabb : t5babbabb.all (blocked 4 t4) = true := by
  decide +kernel
def t5babbab := (n t5babbaba [w38,w60,w105,w177,w222,w296] t5babbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babbab : t5babbab.all (blocked 4 t4) = true := by
  simp only [t5babbab, ReplayTree.all, n, ht5babbaba, ht5babbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5babba := (n t5babbaa [w38,w60,w73,w113,w177,w222] t5babbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babba : t5babba.all (blocked 4 t4) = true := by
  simp only [t5babba, ReplayTree.all, n, ht5babbaa, ht5babbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5babbbaa := (n (n (n (n (n z [w38,w63,w69,w121,w205,w263] z) [w38,w63,w69,w121,w205,w271] z) [w38,w63,w69,w121,w205,w279] (n (n z [w38,w63,w69,w121,w205,w313] z) [w38,w63,w69,w149,w177,w222] z)) [w38,w63,w69,w177,w205,w336] (n (n (n z [w38,w63,w69,w177,w222,w329] z) [w38,w63,w69,w177,w222,w336] z) [w38,w63,w70,w105,w177,w222] (n z [w38,w63,w70,w121,w177,w205] z))) [w38,w63,w71,w105,w177,w222] (n (n (n (n z [w38,w63,w71,w121,w177,w205] z) [w38,w63,w72,w105,w177,w222] z) [w38,w63,w72,w121,w177,w205] (n (n z [w38,w63,w73,w103,w177,w222] z) [w38,w63,w73,w105,w121,w204] z)) [w38,w63,w73,w105,w173,w222] (n (n (n z [w38,w63,w73,w105,w173,w336] z) [w38,w63,w73,w105,w174,w222] z) [w38,w63,w73,w105,w175,w222] (n z [w38,w63,w73,w105,w176,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babbbaa : t5babbbaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5babbbab := (n (n (n (n (n z [w38,w63,w73,w105,w177,w221] z) [w38,w63,w73,w105,w177,w222] z) [w38,w63,w73,w105,w177,w231] (n (n z [w38,w63,w73,w105,w177,w254] z) [w38,w63,w73,w105,w177,w305] z)) [w38,w63,w73,w105,w179,w222] (n (n (n z [w38,w63,w73,w105,w180,w222] z) [w38,w63,w73,w105,w181,w222] z) [w38,w63,w73,w105,w182,w222] (n z [w38,w63,w73,w105,w183,w222] z))) [w38,w63,w73,w105,w184,w222] (n (n (n (n z [w38,w63,w73,w105,w189,w222] z) [w38,w63,w73,w105,w192,w222] z) [w38,w63,w73,w105,w195,w222] (n z [w38,w63,w73,w105,w204,w220] z)) [w38,w63,w73,w105,w204,w222] (n (n (n z [w38,w63,w73,w105,w209,w222] z) [w38,w63,w73,w105,w212,w222] z) [w38,w63,w73,w105,w216,w222] (n z [w38,w63,w73,w105,w220,w263] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babbbab : t5babbbab.all (blocked 4 t4) = true := by
  decide +kernel
def t5babbba := (n t5babbbaa [w38,w63,w73,w105,w177,w220] t5babbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babbba : t5babbba.all (blocked 4 t4) = true := by
  simp only [t5babbba, ReplayTree.all, n, ht5babbbaa, ht5babbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5babbbba := (n (n (n (n (n z [w38,w63,w73,w105,w222,w226] z) [w38,w63,w73,w105,w222,w232] z) [w38,w63,w73,w105,w222,w234] (n (n z [w38,w63,w73,w105,w222,w238] z) [w38,w63,w73,w105,w222,w248] z)) [w38,w63,w73,w105,w222,w260] (n (n (n z [w38,w63,w73,w105,w222,w263] z) [w38,w63,w73,w105,w222,w265] z) [w38,w63,w73,w105,w222,w268] (n z [w38,w63,w73,w105,w222,w271] z))) [w38,w63,w73,w105,w222,w276] (n (n (n (n z [w38,w63,w73,w105,w222,w279] z) [w38,w63,w73,w106,w177,w222] z) [w38,w63,w73,w108,w177,w222] (n (n z [w38,w63,w73,w110,w177,w222] z) [w38,w63,w73,w113,w177,w222] z)) [w38,w63,w73,w119,w177,w205] (n (n (n z [w38,w63,w73,w120,w177,w205] z) [w38,w63,w73,w121,w173,w205] z) [w38,w63,w73,w121,w173,w222] (n z [w38,w63,w73,w121,w173,w251] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babbbba : t5babbbba.all (blocked 4 t4) = true := by
  decide +kernel
def t5babbbbb := (n (n (n (n (n z [w38,w63,w73,w121,w173,w336] z) [w38,w63,w73,w121,w174,w205] z) [w38,w63,w73,w121,w175,w205] (n (n z [w38,w63,w73,w121,w176,w205] z) [w38,w63,w73,w121,w177,w204] z)) [w38,w63,w73,w121,w177,w205] (n (n (n z [w38,w63,w73,w121,w177,w206] z) [w38,w63,w73,w121,w177,w207] z) [w38,w63,w73,w121,w177,w211] (n z [w38,w63,w73,w121,w177,w213] z))) [w38,w63,w73,w121,w177,w222] (n (n (n (n z [w38,w63,w73,w121,w177,w229] z) [w38,w63,w73,w121,w177,w230] z) [w38,w63,w73,w121,w177,w249] (n z [w38,w63,w73,w121,w177,w292] z)) [w38,w63,w73,w121,w178,w205] (n (n (n z [w38,w63,w73,w121,w179,w205] z) [w38,w63,w73,w121,w180,w205] z) [w38,w63,w73,w121,w181,w205] (n z [w38,w63,w73,w121,w183,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babbbbb : t5babbbbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5babbbb := (n t5babbbba [w38,w63,w73,w121,w173,w329] t5babbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babbbb : t5babbbb.all (blocked 4 t4) = true := by
  simp only [t5babbbb, ReplayTree.all, n, ht5babbbba, ht5babbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5babbb := (n t5babbba [w38,w63,w73,w105,w220,w271] t5babbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babbb : t5babbb.all (blocked 4 t4) = true := by
  simp only [t5babbb, ReplayTree.all, n, ht5babbba, ht5babbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5babb := (n t5babba [w38,w63,w69,w121,w205,w238] t5babbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babb : t5babb.all (blocked 4 t4) = true := by
  simp only [t5babb, ReplayTree.all, n, ht5babba, ht5babbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bab := (n t5baba [w38,w55,w121,w144,w177,w222] t5babb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bab : t5bab.all (blocked 4 t4) = true := by
  simp only [t5bab, ReplayTree.all, n, ht5baba, ht5babb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5ba := (n t5baa [w38,w55,w87,w121,w177,w222] t5bab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5ba : t5ba.all (blocked 4 t4) = true := by
  simp only [t5ba, ReplayTree.all, n, ht5baa, ht5bab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbaaaaa := (n (n (n (n (n z [w38,w63,w73,w121,w192,w205] z) [w38,w63,w73,w121,w195,w205] z) [w38,w63,w73,w121,w195,w222] (n (n z [w38,w63,w73,w121,w204] z) [w38,w63,w73,w121,w204,w205] z)) [w38,w63,w73,w121,w204,w263] (n (n (n z [w38,w63,w73,w121,w204,w271] z) [w38,w63,w73,w121,w205,w209] z) [w38,w63,w73,w121,w205,w226] (n z [w38,w63,w73,w121,w205,w227] z))) [w38,w63,w73,w121,w205,w232] (n (n (n (n z [w38,w63,w73,w121,w205,w234] z) [w38,w63,w73,w121,w205,w238] z) [w38,w63,w73,w121,w205,w248] (n (n z [w38,w63,w73,w121,w205,w260] z) [w38,w63,w73,w121,w205,w263] z)) [w38,w63,w73,w121,w205,w265] (n (n (n z [w38,w63,w73,w121,w205,w268] z) [w38,w63,w73,w121,w205,w271] z) [w38,w63,w73,w121,w205,w276] (n z [w38,w63,w73,w121,w205,w279] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaaaaa : t5bbaaaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbaaaab := (n (n (n (n (n z [w38,w63,w73,w121,w205,w313] z) [w38,w63,w73,w121,w205,w321] z) [w38,w63,w73,w121,w205,w352] (n (n z [w38,w63,w73,w121,w205,w357] z) [w38,w63,w73,w121,w205,w365] z)) [w38,w63,w73,w121,w222,w238] (n (n (n z [w38,w63,w73,w121,w222,w263] z) [w38,w63,w73,w121,w222,w271] z) [w38,w63,w73,w121,w263,w296] (n z [w38,w63,w73,w125,w177,w222] z))) [w38,w63,w73,w126,w177,w222] (n (n (n (n z [w38,w63,w73,w127,w177,w205] z) [w38,w63,w73,w146,w177,w222] z) [w38,w63,w73,w151,w177,w205] (n z [w38,w63,w73,w173,w205,w322] z)) [w38,w63,w73,w173,w222,w309] (n (n (n z [w38,w63,w73,w177,w205,w322] z) [w38,w63,w73,w177,w222,w309] z) [w38,w63,w73,w198,w205,w309] (n z [w38,w63,w73,w205,w222,w309] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaaaab : t5bbaaaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbaaaa := (n t5bbaaaaa [w38,w63,w73,w121,w205,w309] t5bbaaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaaaa : t5bbaaaa.all (blocked 4 t4) = true := by
  simp only [t5bbaaaa, ReplayTree.all, n, ht5bbaaaaa, ht5bbaaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbaaaba := (n (n (n (n (n z [w38,w63,w73,w205,w313,w336] z) [w38,w63,w73,w222,w261,w313] z) [w38,w63,w74,w105,w177,w222] (n (n z [w38,w63,w75,w105,w177,w222] z) [w38,w63,w75,w121,w177,w205] z)) [w38,w63,w76,w105,w177,w222] (n (n (n z [w38,w63,w76,w121,w177,w205] z) [w38,w63,w77,w105,w177,w222] z) [w38,w63,w77,w121,w177,w205] (n z [w38,w63,w78,w121,w177,w205] z))) [w38,w63,w79,w105,w177,w222] (n (n (n (n z [w38,w63,w79,w121,w177,w205] z) [w38,w63,w80,w121,w177,w205] z) [w38,w63,w84,w105,w177,w222] (n (n z [w38,w63,w84,w121,w177,w205] z) [w38,w63,w87,w105,w177,w222] z)) [w38,w63,w87,w121,w177,w205] (n (n (n z [w38,w63,w91,w105,w173,w222] z) [w38,w63,w91,w105,w177,w222] z) [w38,w63,w91,w105,w195,w222] (n z [w38,w63,w91,w105,w222,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaaaba : t5bbaaaba.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbaaabb := (n (n (n (n (n z [w38,w63,w91,w105,w222,w271] z) [w38,w63,w91,w121,w173,w205] z) [w38,w63,w91,w121,w177,w205] (n (n z [w38,w63,w91,w121,w177,w222] z) [w38,w63,w91,w121,w195,w205] z)) [w38,w63,w91,w121,w205,w238] (n (n (n z [w38,w63,w91,w121,w205,w263] z) [w38,w63,w91,w121,w205,w271] z) [w38,w63,w91,w121,w205,w313] (n z [w38,w63,w94,w105,w177,w292] z))) [w38,w63,w94,w105,w205,w279] (n (n (n (n z [w38,w63,w100,w105,w177,w222] z) [w38,w63,w100,w121,w177,w205] z) [w38,w63,w101,w105,w177,w222] (n z [w38,w63,w103,w105,w177,w222] z)) [w38,w63,w103,w119,w177,w205] (n (n (n z [w38,w63,w103,w121,w177,w205] z) [w38,w63,w103,w158,w177,w222] z) [w38,w63,w103,w166,w177,w222] (n z [w38,w63,w103,w177,w205,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaaabb : t5bbaaabb.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbaaab := (n t5bbaaaba [w38,w63,w91,w105,w222,w263] t5bbaaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaaab : t5bbaaab.all (blocked 4 t4) = true := by
  simp only [t5bbaaab, ReplayTree.all, n, ht5bbaaaba, ht5bbaaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbaaa := (n t5bbaaaa [w38,w63,w73,w205,w309,w322] t5bbaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaaa : t5bbaaa.all (blocked 4 t4) = true := by
  simp only [t5bbaaa, ReplayTree.all, n, ht5bbaaaa, ht5bbaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbaabaa := (n (n (n (n (n z [w38,w63,w104,w105,w177,w222] z) [w38,w63,w104,w121,w177,w205] z) [w38,w63,w105,w121,w177,w292] (n (n z [w38,w63,w105,w121,w263,w296] z) [w38,w63,w105,w128,w177,w222] z)) [w38,w63,w105,w131,w177,w222] (n (n (n z [w38,w63,w105,w134,w173,w222] z) [w38,w63,w105,w134,w177,w222] z) [w38,w63,w105,w134,w195,w222] (n z [w38,w63,w105,w134,w222,w238] z))) [w38,w63,w105,w134,w222,w263] (n (n (n (n z [w38,w63,w105,w134,w222,w271] z) [w38,w63,w105,w144,w177,w222] z) [w38,w63,w105,w156,w177,w222] (n (n z [w38,w63,w105,w158,w173,w222] z) [w38,w63,w105,w158,w177,w222] z)) [w38,w63,w105,w158,w195,w222] (n (n (n z [w38,w63,w105,w158,w222,w238] z) [w38,w63,w105,w158,w222,w263] z) [w38,w63,w105,w158,w222,w271] (n z [w38,w63,w105,w161,w177,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaabaa : t5bbaabaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbaabab := (n (n (n (n (n z [w38,w63,w105,w166,w173,w222] z) [w38,w63,w105,w166,w177,w222] z) [w38,w63,w105,w166,w195,w222] (n (n z [w38,w63,w105,w166,w222,w238] z) [w38,w63,w105,w166,w222,w263] z)) [w38,w63,w105,w166,w222,w271] (n (n (n z [w38,w63,w105,w172,w177,w222] z) [w38,w63,w105,w173,w222,w278] z) [w38,w63,w105,w173,w222,w296] (n z [w38,w63,w105,w177,w222,w278] z))) [w38,w63,w105,w177,w222,w292] (n (n (n (n z [w38,w63,w105,w177,w222,w296] z) [w38,w63,w105,w177,w222,w304] z) [w38,w63,w105,w177,w222,w349] (n z [w38,w63,w105,w177,w222,w355] z)) [w38,w63,w105,w177,w222,w362] (n (n (n z [w38,w63,w105,w177,w292,w305] z) [w38,w63,w105,w177,w296,w336] z) [w38,w63,w105,w195,w222,w296] (n z [w38,w63,w105,w198,w205,w278] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaabab : t5bbaabab.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbaaba := (n t5bbaabaa [w38,w63,w105,w165,w177,w222] t5bbaabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaaba : t5bbaaba.all (blocked 4 t4) = true := by
  simp only [t5bbaaba, ReplayTree.all, n, ht5bbaabaa, ht5bbaabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbaabba := (n (n (n (n (n z [w38,w63,w105,w222,w263,w296] z) [w38,w63,w105,w222,w271,w296] z) [w38,w63,w105,w222,w296,w313] (n (n z [w38,w63,w111,w121,w177,w205] z) [w38,w63,w112,w121,w177,w205] z)) [w38,w63,w119,w158,w177,w205] (n (n (n z [w38,w63,w119,w166,w177,w205] z) [w38,w63,w121,w128,w177,w205] z) [w38,w63,w121,w131,w177,w205] (n z [w38,w63,w121,w134,w173,w205] z))) [w38,w63,w121,w134,w177,w205] (n (n (n (n z [w38,w63,w121,w134,w177,w222] z) [w38,w63,w121,w134,w195,w205] z) [w38,w63,w121,w134,w205,w238] (n (n z [w38,w63,w121,w134,w205,w263] z) [w38,w63,w121,w134,w205,w271] z)) [w38,w63,w121,w134,w205,w313] (n (n (n z [w38,w63,w121,w144,w177,w205] z) [w38,w63,w121,w156,w177,w205] z) [w38,w63,w121,w158,w173,w205] (n z [w38,w63,w121,w158,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaabba : t5bbaabba.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbaabbb := (n (n (n (n (n z [w38,w63,w121,w158,w195,w205] z) [w38,w63,w121,w158,w205,w238] z) [w38,w63,w121,w158,w205,w263] (n (n z [w38,w63,w121,w158,w205,w271] z) [w38,w63,w121,w158,w205,w313] z)) [w38,w63,w121,w159,w177,w296] (n (n (n z [w38,w63,w121,w161,w177,w205] z) [w38,w63,w121,w165,w177,w205] z) [w38,w63,w121,w166,w173,w205] (n z [w38,w63,w121,w166,w177,w205] z))) [w38,w63,w121,w166,w177,w222] (n (n (n (n z [w38,w63,w121,w166,w195,w205] z) [w38,w63,w121,w166,w205,w238] z) [w38,w63,w121,w166,w205,w263] (n z [w38,w63,w121,w166,w205,w271] z)) [w38,w63,w121,w166,w205,w313] (n (n (n z [w38,w63,w121,w172,w177,w205] z) [w38,w63,w121,w173,w205,w278] z) [w38,w63,w121,w177,w205,w278] (n z [w38,w63,w121,w205,w296,w313] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaabbb : t5bbaabbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbaabb := (n t5bbaabba [w38,w63,w121,w158,w177,w222] t5bbaabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaabb : t5bbaabb.all (blocked 4 t4) = true := by
  simp only [t5bbaabb, ReplayTree.all, n, ht5bbaabba, ht5bbaabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbaab := (n t5bbaaba [w38,w63,w105,w222,w238,w296] t5bbaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaab : t5bbaab.all (blocked 4 t4) = true := by
  simp only [t5bbaab, ReplayTree.all, n, ht5bbaaba, ht5bbaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbaa := (n t5bbaaa [w38,w63,w103,w177,w222] t5bbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaa : t5bbaa.all (blocked 4 t4) = true := by
  simp only [t5bbaa, ReplayTree.all, n, ht5bbaaa, ht5bbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbabaaa := (n (n (n (n (n z [w38,w63,w158,w205,w222,w313] z) [w38,w64,w73,w105,w177,w221] z) [w38,w64,w73,w105,w177,w222] (n (n z [w38,w64,w73,w105,w200,w205] z) [w38,w64,w73,w120,w177,w205] z)) [w38,w64,w73,w121,w177,w205] (n (n (n z [w38,w64,w95,w105,w177,w205] z) [w38,w65,w73,w105,w222,w271] z) [w38,w65,w73,w121,w205,w271] (n z [w38,w65,w84,w105,w205,w263] z))) [w38,w65,w91,w105,w222,w263] (n (n (n (n z [w38,w65,w91,w121,w205,w263] z) [w38,w65,w105,w158,w192,w205] z) [w38,w65,w105,w158,w195,w222] (n (n z [w38,w65,w105,w166,w177,w222] z) [w38,w65,w121,w158,w195,w205] z)) [w38,w65,w121,w166,w177,w205] (n (n (n z [w38,w66,w73,w105,w177,w222] z) [w38,w66,w73,w121,w177,w205] z) [w38,w67,w73,w105,w222,w271] (n z [w38,w67,w73,w121,w205,w271] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbabaaa : t5bbabaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbabaab := (n (n (n (n (n z [w38,w67,w121,w166,w177,w205] z) [w38,w69,w105,w156,w195,w222] z) [w38,w69,w105,w165,w177,w222] (n (n z [w38,w69,w121,w165,w177,w205] z) [w38,w73,w91,w121,w205,w260] z)) [w38,w73,w105,w121,w205,w268] (n (n (n z [w38,w73,w105,w156,w195,w222] z) [w38,w73,w105,w158,w222,w271] z) [w38,w73,w105,w165,w177,w222] (n z [w38,w73,w105,w166,w222,w271] z))) [w38,w73,w105,w173,w222,w268] (n (n (n (n z [w38,w73,w105,w177,w222,w266] z) [w38,w73,w105,w177,w222,w268] z) [w38,w73,w105,w184,w222,w266] (n z [w38,w73,w105,w189,w222,w260] z)) [w38,w73,w105,w189,w222,w268] (n (n (n z [w38,w73,w105,w195,w222,w260] z) [w38,w73,w105,w195,w222,w266] z) [w38,w73,w105,w198,w205,w268] (n z [w38,w73,w105,w205,w222,w266] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbabaab : t5bbabaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbabaa := (n t5bbabaaa [w38,w67,w105,w166,w177,w222] t5bbabaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbabaa : t5bbabaa.all (blocked 4 t4) = true := by
  simp only [t5bbabaa, ReplayTree.all, n, ht5bbabaaa, ht5bbabaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbababa := (n (n (n (n (n z [w38,w73,w105,w222,w260,w268] z) [w38,w73,w105,w222,w261,w271] z) [w38,w73,w105,w222,w266] (n (n z [w38,w73,w105,w222,w268] z) [w38,w73,w105,w222,w269,w271] z)) [w38,w73,w105,w222,w271,w273] (n (n (n z [w38,w73,w105,w222,w271,w275] z) [w38,w73,w121,w162,w177,w205] z) [w38,w73,w121,w165,w177,w205] (n z [w38,w73,w121,w166,w205,w263] z))) [w38,w73,w121,w166,w205,w271] (n (n (n (n z [w38,w73,w121,w173,w205,w268] z) [w38,w73,w121,w177,w205,w268] z) [w38,w73,w121,w189,w205,w260] (n (n z [w38,w73,w121,w189,w205,w268] z) [w38,w73,w121,w205,w260,w268] z)) [w38,w73,w121,w205,w268] (n (n (n z [w38,w73,w121,w205,w269,w271] z) [w38,w80,w121,w162,w177,w205] z) [w38,w87,w105,w156,w177,w222] (n z [w38,w87,w105,w165,w177,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbababa : t5bbababa.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbababb := (n (n (n (n (n z [w38,w87,w121,w165,w177,w205] z) [w38,w91,w105,w121,w205,w260] z) [w38,w91,w105,w198,w205,w260] (n (n z [w38,w91,w121,w156,w177,w205] z) [w38,w91,w121,w158,w205,w263] z)) [w38,w91,w121,w162,w177,w205] (n (n (n z [w38,w91,w121,w166,w205,w263] z) [w38,w91,w121,w173,w205,w260] z) [w38,w91,w121,w177,w205,w260] (n z [w38,w91,w121,w205,w260] z))) [w38,w91,w121,w205,w261,w263] (n (n (n (n z [w38,w94,w105,w156,w195,w205] z) [w38,w94,w105,w165,w177,w205] z) [w38,w105,w121,w162,w177,w205] (n z [w38,w105,w121,w165,w177,w205] z)) [w38,w105,w121,w166,w205,w263] (n (n (n z [w38,w105,w121,w166,w205,w271] z) [w38,w105,w156,w165,w177,w222] z) [w38,w105,w156,w177,w195,w222] (n z [w38,w105,w156,w195,w205,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbababb : t5bbababb.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbabab := (n t5bbababa [w38,w87,w121,w156,w177,w205] t5bbababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbabab : t5bbabab.all (blocked 4 t4) = true := by
  simp only [t5bbabab, ReplayTree.all, n, ht5bbababa, ht5bbababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbaba := (n t5bbabaa [w38,w73,w105,w205,w222,w268] t5bbabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaba : t5bbaba.all (blocked 4 t4) = true := by
  simp only [t5bbaba, ReplayTree.all, n, ht5bbabaa, ht5bbabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbabbaa := (n (n (n (n (n z [w38,w105,w158,w159,w195,w222] z) [w38,w105,w158,w177,w222,w271] z) [w38,w105,w158,w195,w222,w263] (n (n z [w38,w105,w158,w195,w222,w271] z) [w38,w105,w158,w205,w222,w271] z)) [w38,w105,w158,w222,w263,w271] (n (n (n z [w38,w105,w158,w222,w271] z) [w38,w105,w165,w177,w205,w222] z) [w38,w105,w165,w177,w222] (n z [w38,w105,w166,w167,w177,w222] z))) [w38,w105,w166,w177,w222,w271] (n (n (n (n z [w38,w105,w166,w205,w222,w271] z) [w38,w105,w166,w222,w271] z) [w38,w121,w156,w165,w177,w205] (n (n z [w38,w121,w158,w166,w205,w263] z) [w38,w121,w159,w166,w177,w205] z)) [w38,w121,w162,w177,w205] (n (n (n z [w38,w121,w165,w177,w205] z) [w38,w121,w166,w167,w177,w205] z) [w38,w121,w166,w169,w177,w205] (n z [w38,w121,w166,w171,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbabbaa : t5bbabbaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbabbab := (n (n (n (n (n z [w38,w121,w166,w177,w205,w271] z) [w38,w121,w166,w205,w263] z) [w38,w121,w166,w205,w271] (n (n z [w39,w55,w91,w121,w177,w205] z) [w39,w63,w73,w121,w177,w205] z)) [w40,w55,w73,w105,w195,w222] (n (n (n z [w40,w55,w91,w121,w177,w205] z) [w41,w55,w73,w105,w195,w222] z) [w41,w63,w73,w105,w177,w222] (n z [w42,w55,w73,w105,w195,w222] z))) [w42,w55,w91,w121,w177,w205] (n (n (n (n z [w43,w55,w73,w105,w222,w238] z) [w43,w55,w121,w134,w177,w205] z) [w44,w55,w73,w105,w177,w205] (n z [w45,w50,w55,w73,w205,w313] z)) [w45,w50,w55,w105,w177,w296] (n (n (n z [w45,w55,w73,w105,w205,w248] z) [w45,w55,w91,w105,w205,w238] z) [w45,w55,w105,w134,w195,w205] (n z [w45,w55,w105,w144,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbabbab : t5bbabbab.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbabba := (n t5bbabbaa [w38,w121,w166,w177,w205,w263] t5bbabbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbabba : t5bbabba.all (blocked 4 t4) = true := by
  simp only [t5bbabba, ReplayTree.all, n, ht5bbabbaa, ht5bbabbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbabbba := (n (n (n (n (n z [w45,w59,w91,w105,w177,w205] z) [w45,w63,w73,w105,w205,w238] z) [w45,w63,w105,w134,w177,w205] (n (n z [w45,w68,w73,w105,w177,w205] z) [w46,w55,w65,w73,w205,w313] z)) [w46,w55,w65,w105,w177,w296] (n (n (n z [w46,w55,w69,w105,w177,w222] z) [w46,w55,w69,w121,w177,w205] z) [w46,w55,w73,w105,w173,w222] (n z [w46,w55,w73,w105,w177,w221] z))) [w46,w55,w73,w105,w177,w222] (n (n (n (n z [w46,w55,w73,w105,w192,w222] z) [w46,w55,w73,w105,w195,w222] z) [w46,w55,w73,w105,w222,w238] (n (n z [w46,w55,w73,w105,w222,w245] z) [w46,w55,w73,w105,w222,w263] z)) [w46,w55,w73,w113,w177,w222] (n (n (n z [w46,w55,w73,w120,w177,w205] z) [w46,w55,w73,w121,w173,w205] z) [w46,w55,w73,w121,w177,w205] (n z [w46,w55,w73,w121,w177,w213] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbabbba : t5bbabbba.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbabbbb := (n (n (n (n (n z [w46,w55,w73,w121,w177,w296] z) [w46,w55,w73,w121,w192,w205] z) [w46,w55,w73,w121,w195,w205] (n (n z [w46,w55,w73,w121,w205,w238] z) [w46,w55,w73,w121,w205,w245] z)) [w46,w55,w73,w121,w205,w263] (n (n (n z [w46,w55,w73,w121,w205,w313] z) [w46,w55,w73,w177,w222,w313] z) [w46,w55,w73,w205,w222,w313] (n z [w46,w55,w84,w105,w177,w222] z))) [w46,w55,w84,w121,w177,w205] (n (n (n (n z [w46,w55,w91,w105,w177,w222] z) [w46,w55,w91,w121,w177,w205] z) [w46,w55,w105,w121,w177,w296] (n z [w46,w55,w105,w134,w177,w222] z)) [w46,w55,w105,w139,w177,w222] (n (n (n z [w46,w55,w105,w158,w177,w222] z) [w46,w55,w105,w177,w222,w296] z) [w46,w55,w121,w134,w177,w205] (n z [w46,w55,w121,w139,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbabbbb : t5bbabbbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbabbb := (n t5bbabbba [w46,w55,w73,w121,w177,w222] t5bbabbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbabbb : t5bbabbb.all (blocked 4 t4) = true := by
  simp only [t5bbabbb, ReplayTree.all, n, ht5bbabbba, ht5bbabbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbabb := (n t5bbabba [w45,w59,w73,w105,w195,w205] t5bbabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbabb : t5bbabb.all (blocked 4 t4) = true := by
  simp only [t5bbabb, ReplayTree.all, n, ht5bbabba, ht5bbabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbab := (n t5bbaba [w38,w105,w156,w195,w222] t5bbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbab : t5bbab.all (blocked 4 t4) = true := by
  simp only [t5bbab, ReplayTree.all, n, ht5bbaba, ht5bbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bba := (n t5bbaa [w38,w63,w158,w177,w222,w313] t5bbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bba : t5bba.all (blocked 4 t4) = true := by
  simp only [t5bba, ReplayTree.all, n, ht5bbaa, ht5bbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbbaaaa := (n (n (n (n (n z [w46,w60,w73,w105,w177,w222] z) [w46,w60,w73,w121,w177,w205] z) [w46,w63,w73,w105,w177,w222] (n (n z [w46,w63,w73,w121,w177,w205] z) [w46,w64,w73,w105,w177,w205] z)) [w46,w65,w73,w105,w205,w263] (n (n (n z [w46,w65,w105,w158,w177,w205] z) [w47,w55,w73,w105,w222,w248] z) [w47,w55,w73,w121,w205,w248] (n z [w47,w55,w91,w105,w222,w238] z))) [w47,w55,w91,w121,w205,w238] (n (n (n (n z [w47,w55,w105,w134,w195,w222] z) [w47,w55,w105,w144,w177,w222] z) [w47,w55,w121,w134,w195,w205] (n (n z [w47,w55,w121,w144,w177,w205] z) [w47,w63,w73,w105,w222,w238] z)) [w47,w63,w73,w121,w205,w238] (n (n (n z [w47,w63,w105,w134,w177,w222] z) [w47,w63,w121,w134,w177,w205] z) [w47,w64,w73,w105,w177,w205] (n z [w47,w66,w73,w105,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbaaaa : t5bbbaaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbaaab := (n (n (n (n (n z [w48,w55,w73,w121,w177,w205] z) [w49,w55,w73,w105,w177,w222] z) [w49,w55,w73,w121,w177,w205] (n (n z [w50,w55,w69,w105,w222,w238] z) [w50,w55,w69,w121,w205,w238] z)) [w50,w55,w69,w149,w177,w222] (n (n (n z [w50,w55,w73,w105,w177,w254] z) [w50,w55,w73,w105,w221,w238] z) [w50,w55,w73,w105,w222,w232] (n z [w50,w55,w73,w105,w222,w234] z))) [w50,w55,w73,w105,w222,w238] (n (n (n (n z [w50,w55,w73,w120,w205,w238] z) [w50,w55,w73,w121,w173,w251] z) [w50,w55,w73,w121,w177,w249] (n z [w50,w55,w73,w121,w205,w232] z)) [w50,w55,w73,w121,w205,w234] (n (n (n z [w50,w55,w73,w121,w205,w238] z) [w50,w55,w73,w121,w205,w352] z) [w50,w55,w73,w121,w222,w238] (n z [w50,w55,w73,w146,w177,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbaaab : t5bbbaaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbaaa := (n t5bbbaaaa [w48,w55,w73,w105,w177,w222] t5bbbaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbaaa : t5bbbaaa.all (blocked 4 t4) = true := by
  simp only [t5bbbaaa, ReplayTree.all, n, ht5bbbaaaa, ht5bbbaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbbaaba := (n (n (n (n (n z [w50,w55,w73,w222,w238,w313] z) [w50,w55,w73,w222,w251,w313] z) [w50,w55,w91,w105,w222,w238] (n (n z [w50,w55,w91,w121,w205,w238] z) [w50,w55,w105,w128,w177,w222] z)) [w50,w55,w105,w131,w177,w222] (n (n (n z [w50,w55,w105,w134,w173,w222] z) [w50,w55,w105,w134,w177,w221] z) [w50,w55,w105,w134,w177,w222] (n z [w50,w55,w105,w134,w195,w222] z))) [w50,w55,w105,w134,w222,w238] (n (n (n (n z [w50,w55,w105,w134,w222,w248] z) [w50,w55,w105,w134,w222,w263] z) [w50,w55,w105,w144,w222,w238] (n (n z [w50,w55,w105,w158,w222,w238] z) [w50,w55,w105,w177,w222,w349] z)) [w50,w55,w105,w222,w238,w296] (n (n (n z [w50,w55,w120,w134,w177,w205] z) [w50,w55,w121,w128,w177,w205] z) [w50,w55,w121,w131,w177,w205] (n z [w50,w55,w121,w134,w173,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbaaba : t5bbbaaba.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbaabb := (n (n (n (n (n z [w50,w55,w121,w134,w177,w222] z) [w50,w55,w121,w134,w177,w296] z) [w50,w55,w121,w134,w195,w205] (n (n z [w50,w55,w121,w134,w205,w238] z) [w50,w55,w121,w134,w205,w248] z)) [w50,w55,w121,w134,w205,w263] (n (n (n z [w50,w55,w121,w134,w205,w313] z) [w50,w55,w121,w144,w205,w238] z) [w50,w55,w121,w149,w177,w296] (n z [w50,w55,w121,w158,w205,w238] z))) [w51,w55,w73,w105,w195,w222] (n (n (n (n z [w51,w55,w91,w121,w177,w205] z) [w51,w63,w73,w105,w177,w222] z) [w51,w63,w73,w121,w177,w205] (n z [w52,w55,w73,w105,w177,w222] z)) [w52,w63,w73,w105,w177,w222] (n (n (n z [w53,w55,w73,w105,w195,w222] z) [w53,w55,w91,w121,w177,w205] z) [w53,w63,w73,w105,w177,w222] (n z [w53,w63,w73,w121,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbaabb : t5bbbaabb.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbaab := (n t5bbbaaba [w50,w55,w121,w134,w177,w205] t5bbbaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbaab : t5bbbaab.all (blocked 4 t4) = true := by
  simp only [t5bbbaab, ReplayTree.all, n, ht5bbbaaba, ht5bbbaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbbaa := (n t5bbbaaa [w50,w55,w73,w151,w177,w205] t5bbbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbaa : t5bbbaa.all (blocked 4 t4) = true := by
  simp only [t5bbbaa, ReplayTree.all, n, ht5bbbaaa, ht5bbbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbbabaa := (n (n (n (n (n z [w54,w63,w73,w121,w177,w205] z) [w55,w59,w91,w121,w205,w238] z) [w55,w59,w105,w134,w195,w222] (n (n z [w55,w60,w73,w105,w222,w238] z) [w55,w60,w121,w134,w177,w205] z)) [w55,w63,w69,w105,w222,w238] (n (n (n z [w55,w63,w73,w105,w222,w234] z) [w55,w63,w73,w105,w222,w238] z) [w55,w63,w73,w121,w205,w234] (n z [w55,w63,w73,w121,w222,w238] z))) [w55,w63,w73,w222,w238,w313] (n (n (n (n z [w55,w63,w91,w105,w222,w238] z) [w55,w63,w105,w131,w177,w222] z) [w55,w63,w105,w134,w222,w238] (n (n z [w55,w63,w105,w158,w222,w238] z) [w55,w63,w105,w166,w222,w238] z)) [w55,w63,w105,w222,w238,w296] (n (n (n z [w55,w63,w121,w131,w177,w205] z) [w55,w63,w121,w134,w173,w205] z) [w55,w63,w121,w134,w177,w205] (n z [w55,w63,w121,w134,w177,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbabaa : t5bbbabaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbabab := (n (n (n (n (n z [w55,w63,w121,w134,w195,w205] z) [w55,w63,w121,w134,w205,w238] z) [w55,w63,w121,w134,w205,w263] (n (n z [w55,w63,w121,w134,w205,w271] z) [w55,w63,w121,w134,w205,w313] z)) [w55,w65,w73,w105,w205,w245] (n (n (n z [w55,w65,w84,w105,w205,w238] z) [w55,w65,w91,w105,w222,w238] z) [w55,w65,w91,w121,w205,w238] (n z [w55,w65,w105,w134,w192,w205] z))) [w55,w65,w105,w134,w195,w222] (n (n (n (n z [w55,w65,w105,w139,w177,w205] z) [w55,w65,w121,w134,w195,w205] z) [w55,w68,w73,w105,w222,w238] (n z [w55,w68,w73,w121,w205,w238] z)) [w55,w68,w105,w134,w177,w222] (n (n (n z [w55,w68,w121,w134,w177,w205] z) [w55,w69,w87,w105,w222,w238] z) [w55,w69,w105,w131,w195,w222] (n z [w55,w69,w105,w195,w222,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbabab : t5bbbabab.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbaba := (n t5bbbabaa [w55,w63,w121,w134,w177,w296] t5bbbabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbaba : t5bbbaba.all (blocked 4 t4) = true := by
  simp only [t5bbbaba, ReplayTree.all, n, ht5bbbabaa, ht5bbbabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbbabba := (n (n (n (n (n z [w55,w73,w87,w105,w222,w238] z) [w55,w73,w91,w121,w205,w234] z) [w55,w73,w91,w121,w222,w238] (n (n z [w55,w73,w105,w131,w195,w222] z) [w55,w73,w105,w134,w222,w248] z)) [w55,w73,w105,w149,w222,w248] (n (n (n z [w55,w73,w105,w177,w222,w241] z) [w55,w73,w105,w177,w222,w245] z) [w55,w73,w105,w184,w222,w238] (n z [w55,w73,w105,w184,w222,w241] z))) [w55,w73,w105,w189,w222,w234] (n (n (n (n z [w55,w73,w105,w189,w222,w238] z) [w55,w73,w105,w192,w222,w238] z) [w55,w73,w105,w192,w222,w245] (n (n z [w55,w73,w105,w195,w222,w234] z) [w55,w73,w105,w195,w222,w238] z)) [w55,w73,w105,w195,w222,w241] (n (n (n z [w55,w73,w105,w197,w205,w238] z) [w55,w73,w105,w197,w222,w238] z) [w55,w73,w105,w199,w222,w238] (n z [w55,w73,w105,w205,w222,w241] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbabba : t5bbbabba.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbabbb := (n (n (n (n (n z [w55,w73,w105,w221,w238,w248] z) [w55,w73,w105,w222,w234,w244] z) [w55,w73,w105,w222,w238,w245] (n (n z [w55,w73,w105,w222,w238,w248] z) [w55,w73,w105,w222,w238,w271] z)) [w55,w73,w105,w222,w238,w276] (n (n (n z [w55,w73,w105,w222,w241] z) [w55,w73,w105,w222,w245] z) [w55,w73,w105,w222,w246,w248] (n z [w55,w73,w105,w222,w248,w251] z))) [w55,w73,w105,w222,w248,w253] (n (n (n (n z [w55,w73,w105,w222,w248,w256] z) [w55,w73,w105,w222,w248,w258] z) [w55,w73,w105,w222,w248,w340] (n z [w55,w73,w105,w222,w248,w352] z)) [w55,w73,w121,w134,w189,w205] (n (n (n z [w55,w73,w121,w134,w195,w222] z) [w55,w73,w121,w137,w177,w205] z) [w55,w73,w121,w139,w177,w205] (n z [w55,w73,w121,w144,w205,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbabbb : t5bbbabbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbabb := (n t5bbbabba [w55,w73,w105,w205,w222,w245] t5bbbabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbabb : t5bbbabb.all (blocked 4 t4) = true := by
  simp only [t5bbbabb, ReplayTree.all, n, ht5bbbabba, ht5bbbabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbbab := (n t5bbbaba [w55,w69,w105,w222,w238,w248] t5bbbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbab : t5bbbab.all (blocked 4 t4) = true := by
  simp only [t5bbbab, ReplayTree.all, n, ht5bbbaba, ht5bbbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbba := (n t5bbbaa [w54,w55,w73,w121,w177,w205] t5bbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbba : t5bbba.all (blocked 4 t4) = true := by
  simp only [t5bbba, ReplayTree.all, n, ht5bbbaa, ht5bbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbbbaaa := (n (n (n (n (n z [w55,w73,w121,w195,w222,w238] z) [w55,w73,w121,w205,w234,w244] z) [w55,w73,w121,w222,w238,w248] (n (n z [w55,w73,w195,w222,w238,w313] z) [w55,w73,w222,w238,w248,w313] z)) [w55,w80,w121,w134,w177,w205] (n (n (n z [w55,w80,w121,w137,w177,w205] z) [w55,w84,w121,w134,w177,w205] z) [w55,w84,w121,w139,w177,w205] (n z [w55,w87,w94,w105,w205,w238] z))) [w55,w87,w105,w131,w177,w222] (n (n (n (n z [w55,w87,w105,w177,w222,w238] z) [w55,w87,w105,w205,w222,w238] z) [w55,w87,w105,w222,w238] (n (n z [w55,w87,w121,w131,w177,w205] z) [w55,w87,w121,w134,w177,w205] z)) [w55,w91,w94,w105,w205,w238] (n (n (n z [w55,w91,w96,w121,w205,w238] z) [w55,w91,w99,w121,w205,w238] z) [w55,w91,w105,w116,w222,w238] (n z [w55,w91,w105,w121,w205,w234] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbbaaa : t5bbbbaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbbaab := (n (n (n (n (n z [w55,w91,w105,w195,w222,w238] z) [w55,w91,w105,w198,w205,w234] z) [w55,w91,w105,w198,w205,w238] (n (n z [w55,w91,w105,w201,w222,w238] z) [w55,w91,w105,w222,w238,w246] z)) [w55,w91,w105,w222,w238,w248] (n (n (n z [w55,w91,w121,w131,w177,w205] z) [w55,w91,w121,w134,w173,w205] z) [w55,w91,w121,w134,w177,w205] (n z [w55,w91,w121,w134,w177,w222] z))) [w55,w91,w121,w134,w177,w296] (n (n (n (n z [w55,w91,w121,w134,w195,w205] z) [w55,w91,w121,w134,w205,w238] z) [w55,w91,w121,w134,w205,w263] (n z [w55,w91,w121,w134,w205,w313] z)) [w55,w91,w121,w137,w177,w205] (n (n (n z [w55,w91,w121,w144,w205,w238] z) [w55,w91,w121,w173,w205,w234] z) [w55,w91,w121,w177,w205,w234] (n z [w55,w91,w121,w177,w222,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbbaab : t5bbbbaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbbaa := (n t5bbbbaaa [w55,w91,w105,w121,w222,w238] t5bbbbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbbaa : t5bbbbaa.all (blocked 4 t4) = true := by
  simp only [t5bbbbaa, ReplayTree.all, n, ht5bbbbaaa, ht5bbbbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbbbaba := (n (n (n (n (n z [w55,w91,w121,w205,w234] z) [w55,w91,w121,w205,w238,w251] z) [w55,w91,w121,w222,w238] (n (n z [w55,w93,w105,w134,w177,w205] z) [w55,w93,w121,w134,w177,w205] z)) [w55,w94,w105,w131,w195,w205] (n (n (n z [w55,w94,w105,w134,w195,w205] z) [w55,w96,w121,w134,w195,w205] z) [w55,w97,w121,w134,w177,w205] (n z [w55,w105,w121,w134,w189,w205] z))) [w55,w105,w121,w134,w195,w222] (n (n (n (n z [w55,w105,w121,w137,w177,w205] z) [w55,w105,w121,w139,w177,w205] z) [w55,w105,w121,w144,w205,w238] (n (n z [w55,w105,w131,w142,w177,w222] z) [w55,w105,w131,w177,w195,w222] z)) [w55,w105,w131,w195,w205,w222] (n (n (n z [w55,w105,w131,w195,w222] z) [w55,w105,w134,w149,w195,w222] z) [w55,w105,w134,w177,w222,w248] (n z [w55,w105,w134,w189,w198,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbbaba : t5bbbbaba.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbbabb := (n (n (n (n (n z [w55,w105,w134,w195,w201,w222] z) [w55,w105,w134,w195,w203,w222] z) [w55,w105,w134,w195,w222,w238] (n (n z [w55,w105,w134,w195,w222,w248] z) [w55,w105,w134,w205,w222,w248] z)) [w55,w105,w134,w222,w238,w248] (n (n (n z [w55,w105,w134,w222,w248] z) [w55,w105,w158,w195,w222,w238] z) [w55,w105,w158,w222,w238,w248] (n z [w55,w105,w195,w222,w238,w296] z))) [w55,w105,w222,w238,w248,w296] (n (n (n (n z [w55,w120,w134,w144,w177,w205] z) [w55,w121,w131,w142,w177,w205] z) [w55,w121,w134,w139,w177,w205] (n z [w55,w121,w134,w140,w195,w205] z)) [w55,w121,w134,w144,w173,w205] (n (n (n z [w55,w121,w134,w144,w177,w205] z) [w55,w121,w134,w144,w177,w222] z) [w55,w121,w134,w144,w177,w296] (n z [w55,w121,w134,w144,w195,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbbabb : t5bbbbabb.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbbab := (n t5bbbbaba [w55,w105,w134,w195,w198,w205] t5bbbbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbbab : t5bbbbab.all (blocked 4 t4) = true := by
  simp only [t5bbbbab, ReplayTree.all, n, ht5bbbbaba, ht5bbbbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbbba := (n t5bbbbaa [w55,w91,w121,w205,w222,w238] t5bbbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbba : t5bbbba.all (blocked 4 t4) = true := by
  simp only [t5bbbba, ReplayTree.all, n, ht5bbbbaa, ht5bbbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbbbbaa := (n (n (n (n (n z [w55,w121,w134,w144,w205,w263] z) [w55,w121,w134,w144,w205,w313] z) [w55,w121,w134,w166,w177,w205] (n (n z [w55,w121,w134,w172,w177,w205] z) [w55,w121,w134,w173,w189,w205] z)) [w55,w121,w134,w177,w189,w205] (n (n (n z [w55,w121,w134,w177,w195,w222] z) [w55,w121,w134,w189,w205] z) [w55,w121,w134,w195,w205,w215] (n z [w55,w121,w134,w195,w205,w222] z))) [w55,w121,w134,w195,w222] (n (n (n (n z [w55,w121,w137,w177,w205] z) [w55,w121,w139,w177,w205] z) [w55,w121,w140,w144,w177,w205] (n (n z [w55,w121,w144,w149,w177,w205] z) [w55,w121,w144,w150,w177,w205] z)) [w55,w121,w144,w154,w177,w205] (n (n (n z [w55,w121,w144,w155,w177,w205] z) [w55,w121,w144,w177,w205,w238] z) [w55,w121,w144,w177,w205,w251] (n z [w55,w121,w144,w177,w205,w340] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbbbaa : t5bbbbbaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbbbab := (n (n (n (n (n z [w55,w121,w144,w205,w238] z) [w59,w63,w73,w105,w222,w238] z) [w59,w63,w73,w121,w205,w238] (n (n z [w59,w63,w105,w134,w177,w222] z) [w59,w63,w121,w134,w177,w205] z)) [w60,w73,w105,w177,w222,w238] (n (n (n z [w60,w73,w105,w205,w222,w238] z) [w60,w73,w105,w222,w238] z) [w60,w73,w121,w134,w177,w205] (n z [w60,w105,w121,w134,w177,w205] z))) [w60,w121,w134,w177,w205] (n (n (n (n z [w63,w65,w73,w105,w222,w238] z) [w63,w65,w73,w121,w205,w238] z) [w63,w65,w105,w134,w177,w222] (n z [w63,w65,w121,w134,w177,w205] z)) [w63,w69,w105,w131,w177,w222] (n (n (n z [w63,w69,w121,w131,w177,w205] z) [w63,w73,w105,w121,w205,w234] z) [w63,w73,w105,w131,w177,w222] (n z [w63,w73,w105,w134,w222,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbbbab : t5bbbbbab.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbbba := (n t5bbbbbaa [w55,w121,w144,w177,w205,w349] t5bbbbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbbba : t5bbbbba.all (blocked 4 t4) = true := by
  simp only [t5bbbbba, ReplayTree.all, n, ht5bbbbbaa, ht5bbbbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbbbbba := (n (n (n (n (n z [w63,w73,w105,w158,w222,w238] z) [w63,w73,w105,w159,w222,w238] z) [w63,w73,w105,w173,w222,w234] (n (n z [w63,w73,w105,w177,w222,w234] z) [w63,w73,w105,w198,w205,w234] z)) [w63,w73,w105,w205,w222,w234] (n (n (n z [w63,w73,w105,w222,w234] z) [w63,w73,w105,w222,w238,w251] z) [w63,w73,w105,w222,w238,w256] (n z [w63,w73,w105,w222,w238,w261] z))) [w63,w73,w105,w222,w238,w273] (n (n (n (n z [w63,w73,w121,w131,w177,w205] z) [w63,w73,w121,w134,w205,w238] z) [w63,w73,w121,w134,w205,w263] (n (n z [w63,w73,w121,w173,w205,w234] z) [w63,w73,w121,w177,w205,w234] z)) [w63,w73,w121,w205,w234] (n (n (n z [w63,w73,w121,w205,w238,w251] z) [w63,w94,w105,w131,w177,w205] z) [w63,w105,w121,w131,w177,w205] (n z [w63,w105,w121,w134,w205,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbbbba : t5bbbbbba.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbbbbb := (n (n (n (n (n z [w63,w105,w131,w177,w205,w222] z) [w63,w105,w131,w177,w222] z) [w63,w105,w134,w149,w177,w222] (n (n z [w63,w105,w134,w177,w222,w238] z) [w63,w105,w134,w205,w222,w238] z)) [w63,w105,w134,w222,w238] (n (n (n z [w63,w105,w158,w177,w222,w238] z) [w63,w105,w158,w205,w222,w238] z) [w63,w105,w158,w222,w238] (n z [w63,w121,w131,w177,w205] z))) [w63,w121,w134,w149,w177,w205] (n (n (n (n z [w63,w121,w134,w154,w177,w205] z) [w63,w121,w134,w159,w177,w205] z) [w63,w121,w134,w169,w177,w205] (n z [w63,w121,w134,w177,w205,w238] z)) [w63,w121,w134,w177,w205,w251] (n (n (n z [w63,w121,w134,w177,w205,w261] z) [w63,w121,w134,w177,w205,w263] z) [w63,w121,w134,w205,w238] (n z [w63,w121,w134,w205,w263] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbbbbb : t5bbbbbbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbbbb := (n t5bbbbbba [w63,w105,w121,w134,w205,w263] t5bbbbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbbbb : t5bbbbbb.all (blocked 4 t4) = true := by
  simp only [t5bbbbbb, ReplayTree.all, n, ht5bbbbbba, ht5bbbbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbbbb := (n t5bbbbba [w63,w73,w105,w149,w222,w238] t5bbbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbbb : t5bbbbb.all (blocked 4 t4) = true := by
  simp only [t5bbbbb, ReplayTree.all, n, ht5bbbbba, ht5bbbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbbb := (n t5bbbba [w55,w121,w134,w144,w205,w238] t5bbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbb : t5bbbb.all (blocked 4 t4) = true := by
  simp only [t5bbbb, ReplayTree.all, n, ht5bbbba, ht5bbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbb := (n t5bbba [w55,w73,w121,w189,w205,w234] t5bbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbb : t5bbb.all (blocked 4 t4) = true := by
  simp only [t5bbb, ReplayTree.all, n, ht5bbba, ht5bbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bb := (n t5bba [w46,w55,w121,w158,w177,w205] t5bbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bb : t5bb.all (blocked 4 t4) = true := by
  simp only [t5bb, ReplayTree.all, n, ht5bba, ht5bbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5b := (n t5ba [w38,w63,w73,w121,w189,w205] t5bb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5b : t5b.all (blocked 4 t4) = true := by
  simp only [t5b, ReplayTree.all, n, ht5ba, ht5bb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5 := (n t5a [w23,w57,w105,w134,w195,w205] t5b)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5 : t5.all (blocked 4 t4) = true := by
  simp only [t5, ReplayTree.all, n, ht5a, ht5b, Bool.true_and, Bool.and_true]
  decide +kernel
theorem s5 : sound 5 t5 := layer_sound s4 ht5
def t6aaaaaaa := (n (n (n (n (n z [w0,w17,w23,w38,w55,w296,w313] z) [w0,w17,w55,w73,w105,w222,w238] z) [w0,w17,w55,w121,w134,w177,w205] (n (n z [w0,w23,w55,w91,w105,w205,w238] z) [w0,w23,w55,w105,w134,w195,w205] z)) [w0,w38,w55,w73,w105,w195,w222] (n (n (n z [w0,w38,w55,w91,w121,w177,w205] z) [w0,w38,w63,w73,w105,w177,w222] z) [w0,w38,w63,w73,w121,w177,w205] (n (n z [w1,w17,w23,w38,w55,w296,w313] z) [w1,w17,w55,w73,w105,w222,w238] z))) [w1,w17,w55,w121,w134,w177,w205] (n (n (n (n z [w1,w23,w55,w91,w105,w205,w238] z) [w1,w23,w55,w105,w134,w195,w205] z) [w1,w38,w55,w73,w105,w195,w222] (n (n z [w1,w38,w55,w91,w121,w177,w205] z) [w1,w38,w63,w73,w105,w177,w222] z)) [w1,w38,w63,w73,w121,w177,w205] (n (n (n z [w2,w17,w23,w38,w55,w296,w313] z) [w2,w17,w55,w73,w105,w222,w238] z) [w2,w17,w55,w121,w134,w177,w205] (n z [w2,w23,w55,w91,w105,w205,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaaaaa : t6aaaaaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaaaaab := (n (n (n (n (n z [w2,w38,w55,w73,w105,w195,w222] z) [w2,w38,w55,w91,w121,w177,w205] z) [w2,w38,w63,w73,w105,w177,w222] (n (n z [w2,w38,w63,w73,w121,w177,w205] z) [w3,w17,w23,w38,w55,w296,w313] z)) [w3,w17,w55,w73,w105,w222,w238] (n (n (n z [w3,w17,w55,w121,w134,w177,w205] z) [w3,w23,w55,w91,w105,w205,w238] z) [w3,w23,w55,w105,w134,w195,w205] (n (n z [w3,w38,w55,w73,w105,w195,w222] z) [w3,w38,w55,w91,w121,w177,w205] z))) [w3,w38,w63,w73,w105,w177,w222] (n (n (n (n z [w3,w38,w63,w73,w121,w177,w205] z) [w4,w17,w23,w38,w55,w296,w313] z) [w4,w17,w55,w73,w105,w222,w238] (n (n z [w4,w17,w55,w121,w134,w177,w205] z) [w4,w23,w55,w91,w105,w205,w238] z)) [w4,w23,w55,w105,w134,w195,w205] (n (n (n z [w4,w38,w55,w73,w105,w195,w222] z) [w4,w38,w55,w91,w121,w177,w205] z) [w4,w38,w63,w73,w105,w177,w222] (n z [w4,w38,w63,w73,w121,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaaaab : t6aaaaaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaaaaa := (n t6aaaaaaa [w2,w23,w55,w105,w134,w195,w205] t6aaaaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaaaa : t6aaaaaa.all (blocked 5 t5) = true := by
  simp only [t6aaaaaa, ReplayTree.all, n, ht6aaaaaaa, ht6aaaaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaaaaba := (n (n (n (n (n z [w5,w17,w55,w73,w105,w222,w238] z) [w5,w17,w55,w121,w134,w177,w205] z) [w5,w23,w55,w91,w105,w205,w238] (n (n z [w5,w23,w55,w105,w134,w195,w205] z) [w5,w38,w55,w73,w105,w195,w222] z)) [w5,w38,w55,w91,w121,w177,w205] (n (n (n z [w5,w38,w63,w73,w105,w177,w222] z) [w5,w38,w63,w73,w121,w177,w205] z) [w6,w17,w23,w38,w55,w296,w313] (n (n z [w6,w17,w55,w73,w105,w222,w238] z) [w6,w17,w55,w121,w134,w177,w205] z))) [w6,w23,w55,w91,w105,w205,w238] (n (n (n (n z [w6,w23,w55,w105,w134,w195,w205] z) [w6,w38,w55,w73,w105,w195,w222] z) [w6,w38,w55,w91,w121,w177,w205] (n (n z [w6,w38,w63,w73,w105,w177,w222] z) [w6,w38,w63,w73,w121,w177,w205] z)) [w7,w17,w23,w38,w55,w296,w313] (n (n (n z [w7,w17,w55,w73,w105,w222,w238] z) [w7,w17,w55,w121,w134,w177,w205] z) [w7,w23,w55,w91,w105,w205,w238] (n z [w7,w23,w55,w105,w134,w195,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaaaba : t6aaaaaba.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaaaabb := (n (n (n (n (n z [w7,w38,w55,w91,w121,w177,w205] z) [w7,w38,w63,w73,w105,w177,w222] z) [w7,w38,w63,w73,w121,w177,w205] (n (n z [w8,w17,w23,w38,w55,w296,w313] z) [w8,w17,w55,w73,w105,w222,w238] z)) [w8,w17,w55,w121,w134,w177,w205] (n (n (n z [w8,w23,w55,w91,w105,w205,w238] z) [w8,w23,w55,w105,w134,w195,w205] z) [w8,w38,w55,w73,w105,w195,w222] (n (n z [w8,w38,w55,w91,w121,w177,w205] z) [w8,w38,w63,w73,w105,w177,w222] z))) [w8,w38,w63,w73,w121,w177,w205] (n (n (n (n z [w9,w23,w55,w105,w134,w195,w205] z) [w10,w17,w23,w38,w55,w296,w313] z) [w10,w17,w55,w73,w105,w222,w238] (n (n z [w10,w17,w55,w121,w134,w177,w205] z) [w10,w23,w55,w91,w105,w205,w238] z)) [w10,w23,w55,w105,w134,w195,w205] (n (n (n z [w10,w38,w55,w73,w105,w195,w222] z) [w10,w38,w55,w91,w121,w177,w205] z) [w10,w38,w63,w73,w105,w177,w222] (n z [w10,w38,w63,w73,w121,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaaabb : t6aaaaabb.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaaaab := (n t6aaaaaba [w7,w38,w55,w73,w105,w195,w222] t6aaaaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaaab : t6aaaaab.all (blocked 5 t5) = true := by
  simp only [t6aaaaab, ReplayTree.all, n, ht6aaaaaba, ht6aaaaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaaaa := (n t6aaaaaa [w5,w17,w23,w38,w55,w296,w313] t6aaaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaaa : t6aaaaa.all (blocked 5 t5) = true := by
  simp only [t6aaaaa, ReplayTree.all, n, ht6aaaaaa, ht6aaaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaaabaa := (n (n (n (n (n z [w12,w13,w38,w55,w73,w205,w313] z) [w12,w13,w38,w55,w105,w177,w296] z) [w12,w13,w55,w73,w105,w205,w238] (n (n z [w12,w13,w55,w105,w134,w177,w205] z) [w12,w17,w23,w38,w55,w296,w313] z)) [w12,w17,w47,w55,w73,w205,w313] (n (n (n z [w12,w17,w47,w55,w105,w177,w296] z) [w12,w17,w55,w73,w105,w222,w238] z) [w12,w17,w55,w73,w121,w205,w238] (n (n z [w12,w17,w55,w105,w134,w177,w222] z) [w12,w17,w55,w121,w134,w177,w205] z))) [w12,w23,w55,w91,w105,w205,w238] (n (n (n (n z [w12,w23,w55,w105,w134,w195,w205] z) [w12,w38,w55,w73,w105,w195,w222] z) [w12,w38,w55,w91,w121,w177,w205] (n (n z [w12,w38,w63,w73,w105,w177,w222] z) [w12,w38,w63,w73,w121,w177,w205] z)) [w12,w47,w63,w73,w105,w177,w205] (n (n (n z [w13,w17,w23,w38,w55,w296,w313] z) [w13,w17,w55,w73,w105,w222,w238] z) [w13,w17,w55,w121,w134,w177,w205] (n z [w13,w23,w38,w55,w69,w205,w313] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaabaa : t6aaaabaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaaabab := (n (n (n (n (n z [w13,w23,w38,w55,w73,w205,w309] z) [w13,w23,w38,w55,w73,w205,w313] z) [w13,w23,w38,w55,w73,w205,w319] (n (n z [w13,w23,w38,w55,w73,w213,w313] z) [w13,w23,w38,w55,w73,w296,w313] z)) [w13,w23,w38,w55,w84,w205,w313] (n (n (n z [w13,w23,w38,w55,w103,w177,w205] z) [w13,w23,w38,w55,w105,w173,w296] z) [w13,w23,w38,w55,w105,w177,w292] (n (n z [w13,w23,w38,w55,w105,w177,w296] z) [w13,w23,w38,w55,w105,w177,w302] z))) [w13,w23,w38,w55,w105,w192,w296] (n (n (n (n z [w13,w23,w38,w55,w105,w263,w296] z) [w13,w23,w38,w55,w105,w296,w313] z) [w13,w23,w38,w55,w113,w177,w296] (n (n z [w13,w23,w38,w55,w158,w205,w313] z) [w13,w23,w38,w55,w177,w296,w313] z)) [w13,w23,w38,w55,w205,w296,w313] (n (n (n z [w13,w23,w38,w55,w296,w313] z) [w13,w23,w38,w60,w73,w205,w313] z) [w13,w23,w38,w60,w105,w177,w296] (n z [w13,w23,w38,w73,w105,w205,w260] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaabab : t6aaaabab.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaaaba := (n t6aaaabaa [w13,w23,w38,w55,w73,w105,w204] t6aaaabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaaba : t6aaaaba.all (blocked 5 t5) = true := by
  simp only [t6aaaaba, ReplayTree.all, n, ht6aaaabaa, ht6aaaabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaaabba := (n (n (n (n (n z [w13,w23,w38,w105,w158,w205,w263] z) [w13,w23,w46,w55,w73,w205,w313] z) [w13,w23,w46,w55,w105,w177,w296] (n (n z [w13,w23,w55,w69,w105,w205,w238] z) [w13,w23,w55,w73,w105,w205,w234] z)) [w13,w23,w55,w73,w105,w205,w238] (n (n (n z [w13,w23,w55,w73,w105,w205,w245] z) [w13,w23,w55,w73,w105,w213,w238] z) [w13,w23,w55,w73,w105,w222,w238] (n (n z [w13,w23,w55,w73,w113,w205,w238] z) [w13,w23,w55,w73,w121,w205,w238] z))) [w13,w23,w55,w73,w134,w205,w313] (n (n (n (n z [w13,w23,w55,w73,w205,w238,w313] z) [w13,w23,w55,w84,w105,w205,w238] z) [w13,w23,w55,w91,w105,w205,w238] (n (n z [w13,w23,w55,w105,w131,w177,w205] z) [w13,w23,w55,w105,w134,w173,w205] z)) [w13,w23,w55,w105,w134,w177,w205] (n (n (n z [w13,w23,w55,w105,w134,w177,w213] z) [w13,w23,w55,w105,w134,w177,w222] z) [w13,w23,w55,w105,w134,w177,w296] (n z [w13,w23,w55,w105,w134,w192,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaabba : t6aaaabba.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaaabbb := (n (n (n (n (n z [w13,w23,w55,w105,w134,w205,w238] z) [w13,w23,w55,w105,w134,w205,w263] z) [w13,w23,w55,w105,w134,w205,w313] (n (n z [w13,w23,w55,w105,w139,w177,w205] z) [w13,w23,w55,w105,w158,w205,w238] z)) [w13,w23,w55,w105,w177,w238,w296] (n (n (n z [w13,w23,w55,w105,w205,w238,w296] z) [w13,w23,w55,w113,w134,w177,w205] z) [w13,w23,w55,w121,w134,w177,w205] (n z [w13,w23,w60,w73,w105,w205,w238] z))) [w13,w23,w60,w105,w134,w177,w205] (n (n (n (n z [w13,w27,w38,w55,w73,w205,w313] z) [w13,w27,w38,w55,w105,w177,w296] z) [w13,w37,w55,w73,w105,w177,w205] (n (n z [w13,w38,w55,w65,w73,w205,w313] z) [w13,w38,w55,w65,w105,w177,w296] z)) [w13,w38,w55,w69,w105,w177,w222] (n (n (n z [w13,w38,w55,w69,w121,w177,w205] z) [w13,w38,w55,w73,w105,w173,w222] z) [w13,w38,w55,w73,w105,w177,w211] (n z [w13,w38,w55,w73,w105,w177,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaabbb : t6aaaabbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaaabb := (n t6aaaabba [w13,w23,w55,w105,w134,w195,w205] t6aaaabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaabb : t6aaaabb.all (blocked 5 t5) = true := by
  simp only [t6aaaabb, ReplayTree.all, n, ht6aaaabba, ht6aaaabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaaab := (n t6aaaaba [w13,w23,w38,w105,w156,w177,w205] t6aaaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaab : t6aaaab.all (blocked 5 t5) = true := by
  simp only [t6aaaab, ReplayTree.all, n, ht6aaaaba, ht6aaaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaaa := (n t6aaaaa [w11,w23,w55,w91,w105,w205,w238] t6aaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaa : t6aaaa.all (blocked 5 t5) = true := by
  simp only [t6aaaa, ReplayTree.all, n, ht6aaaaa, ht6aaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaabaaa := (n (n (n (n (n z [w13,w38,w55,w73,w105,w195,w222] z) [w13,w38,w55,w73,w105,w222,w238] z) [w13,w38,w55,w73,w105,w222,w263] (n (n z [w13,w38,w55,w73,w110,w177,w205] z) [w13,w38,w55,w73,w113,w177,w222] z)) [w13,w38,w55,w73,w121,w173,w205] (n (n (n z [w13,w38,w55,w73,w121,w177,w205] z) [w13,w38,w55,w73,w121,w177,w213] z) [w13,w38,w55,w73,w121,w177,w222] (n (n z [w13,w38,w55,w73,w121,w177,w296] z) [w13,w38,w55,w73,w121,w192,w205] z))) [w13,w38,w55,w73,w121,w195,w205] (n (n (n (n z [w13,w38,w55,w73,w121,w205,w238] z) [w13,w38,w55,w73,w121,w205,w263] z) [w13,w38,w55,w73,w121,w205,w313] (n (n z [w13,w38,w55,w73,w177,w222,w313] z) [w13,w38,w55,w73,w205,w222,w313] z)) [w13,w38,w55,w84,w105,w177,w222] (n (n (n z [w13,w38,w55,w84,w121,w177,w205] z) [w13,w38,w55,w91,w105,w177,w222] z) [w13,w38,w55,w91,w121,w177,w205] (n z [w13,w38,w55,w105,w121,w177,w296] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaabaaa : t6aaabaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaabaab := (n (n (n (n (n z [w13,w38,w55,w105,w158,w177,w222] z) [w13,w38,w55,w105,w177,w222,w296] z) [w13,w38,w55,w121,w134,w177,w205] (n (n z [w13,w38,w55,w121,w158,w177,w205] z) [w13,w38,w58,w73,w105,w177,w205] z)) [w13,w38,w60,w73,w105,w177,w222] (n (n (n z [w13,w38,w60,w73,w121,w177,w205] z) [w13,w38,w63,w73,w105,w177,w222] z) [w13,w38,w63,w73,w121,w177,w205] (n (n z [w13,w38,w65,w73,w105,w205,w263] z) [w13,w38,w65,w105,w158,w177,w205] z))) [w13,w46,w55,w73,w105,w177,w222] (n (n (n (n z [w13,w46,w55,w73,w121,w177,w205] z) [w13,w55,w65,w73,w105,w205,w238] z) [w13,w55,w65,w105,w134,w177,w205] (n (n z [w13,w55,w73,w105,w177,w222,w238] z) [w13,w55,w73,w105,w205,w222,w238] z)) [w13,w55,w73,w105,w222,w238] (n (n (n z [w13,w55,w73,w121,w134,w177,w205] z) [w13,w55,w105,w121,w134,w177,w205] z) [w13,w55,w121,w134,w177,w205] (n z [w14,w23,w38,w55,w73,w205,w313] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaabaab : t6aaabaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaabaa := (n t6aaabaaa [w13,w38,w55,w105,w134,w177,w222] t6aaabaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaabaa : t6aaabaa.all (blocked 5 t5) = true := by
  simp only [t6aaabaa, ReplayTree.all, n, ht6aaabaaa, ht6aaabaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaababa := (n (n (n (n (n z [w14,w23,w55,w73,w105,w205,w238] z) [w14,w23,w55,w105,w134,w177,w205] z) [w14,w38,w55,w73,w105,w177,w222] (n (n z [w14,w38,w55,w73,w121,w177,w205] z) [w15,w23,w38,w55,w73,w205,w313] z)) [w15,w23,w38,w55,w105,w177,w296] (n (n (n z [w15,w23,w55,w73,w105,w205,w238] z) [w15,w23,w55,w105,w134,w177,w205] z) [w15,w38,w55,w73,w105,w177,w222] (n (n z [w15,w38,w55,w73,w121,w177,w205] z) [w16,w23,w38,w55,w73,w205,w313] z))) [w16,w23,w38,w55,w105,w177,w296] (n (n (n (n z [w16,w23,w55,w73,w105,w205,w238] z) [w16,w23,w55,w105,w134,w177,w205] z) [w16,w38,w55,w73,w105,w177,w222] (n (n z [w16,w38,w55,w73,w121,w177,w205] z) [w17,w22,w38,w55,w73,w205,w313] z)) [w17,w22,w38,w55,w105,w177,w296] (n (n (n z [w17,w22,w55,w73,w105,w205,w238] z) [w17,w22,w55,w105,w134,w177,w205] z) [w17,w23,w27,w38,w55,w296,w313] (n z [w17,w23,w28,w38,w55,w296,w313] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaababa : t6aaababa.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaababb := (n (n (n (n (n z [w17,w23,w28,w55,w105,w134,w173] z) [w17,w23,w28,w73,w105,w238,w261] z) [w17,w23,w32,w38,w55,w296,w313] (n (n z [w17,w23,w32,w38,w159,w177,w296] z) [w17,w23,w32,w55,w69,w205,w238] z)) [w17,w23,w32,w134,w159,w177,w205] (n (n (n z [w17,w23,w36,w38,w55,w296,w313] z) [w17,w23,w37,w55,w73,w205,w313] z) [w17,w23,w37,w55,w105,w177,w296] (n (n z [w17,w23,w38,w47,w55,w296,w313] z) [w17,w23,w38,w50,w55,w296,w313] z))) [w17,w23,w38,w55,w59,w296,w313] (n (n (n (n z [w17,w23,w38,w55,w63,w296,w313] z) [w17,w23,w38,w55,w65,w296,w313] z) [w17,w23,w38,w55,w69,w105,w204] (n (n z [w17,w23,w38,w55,w69,w173,w329] z) [w17,w23,w38,w55,w69,w177,w229] z)) [w17,w23,w38,w55,w69,w205,w226] (n (n (n z [w17,w23,w38,w55,w69,w205,w309] z) [w17,w23,w38,w55,w69,w205,w313] z) [w17,w23,w38,w55,w69,w205,w352] (n z [w17,w23,w38,w55,w69,w292,w313] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaababb : t6aaababb.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaabab := (n t6aaababa [w17,w23,w28,w38,w73,w261,w313] t6aaababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaabab : t6aaabab.all (blocked 5 t5) = true := by
  simp only [t6aaabab, ReplayTree.all, n, ht6aaababa, ht6aaababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaaba := (n t6aaabaa [w14,w23,w38,w55,w105,w177,w296] t6aaabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaba : t6aaaba.all (blocked 5 t5) = true := by
  simp only [t6aaaba, ReplayTree.all, n, ht6aaabaa, ht6aaabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaabbaa := (n (n (n (n (n z [w17,w23,w38,w55,w70,w205,w313] z) [w17,w23,w38,w55,w71,w205,w313] z) [w17,w23,w38,w55,w72,w205,w313] (n (n z [w17,w23,w38,w55,w73,w105,w204] z) [w17,w23,w38,w55,w73,w121,w204] z)) [w17,w23,w38,w55,w73,w125,w173] (n (n (n z [w17,w23,w38,w55,w73,w204,w313] z) [w17,w23,w38,w55,w73,w204,w328] z) [w17,w23,w38,w55,w73,w205,w309] (n (n z [w17,w23,w38,w55,w73,w205,w310] z) [w17,w23,w38,w55,w73,w205,w311] z))) [w17,w23,w38,w55,w73,w205,w312] (n (n (n (n z [w17,w23,w38,w55,w73,w205,w313] z) [w17,w23,w38,w55,w73,w205,w316] z) [w17,w23,w38,w55,w73,w205,w319] (n (n z [w17,w23,w38,w55,w73,w205,w328] z) [w17,w23,w38,w55,w73,w205,w331] z)) [w17,w23,w38,w55,w73,w205,w350] (n (n (n z [w17,w23,w38,w55,w73,w207,w313] z) [w17,w23,w38,w55,w73,w208,w313] z) [w17,w23,w38,w55,w73,w211,w313] (n z [w17,w23,w38,w55,w73,w213,w313] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaabbaa : t6aaabbaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaabbab := (n (n (n (n (n z [w17,w23,w38,w55,w73,w249,w313] z) [w17,w23,w38,w55,w73,w251,w309] z) [w17,w23,w38,w55,w73,w292,w313] (n (n z [w17,w23,w38,w55,w73,w296,w309] z) [w17,w23,w38,w55,w73,w296,w313] z)) [w17,w23,w38,w55,w74,w205,w313] (n (n (n z [w17,w23,w38,w55,w75,w205,w313] z) [w17,w23,w38,w55,w79,w205,w313] z) [w17,w23,w38,w55,w84,w205,w313] (n (n z [w17,w23,w38,w55,w91,w105,w204] z) [w17,w23,w38,w55,w91,w205,w309] z))) [w17,w23,w38,w55,w91,w296,w313] (n (n (n (n z [w17,w23,w38,w55,w96,w296,w313] z) [w17,w23,w38,w55,w100,w105,w173] z) [w17,w23,w38,w55,w100,w205,w313] (n (n z [w17,w23,w38,w55,w103,w173,w205] z) [w17,w23,w38,w55,w103,w177,w205] z)) [w17,w23,w38,w55,w103,w177,w222] (n (n (n z [w17,w23,w38,w55,w103,w177,w296] z) [w17,w23,w38,w55,w103,w177,w326] z) [w17,w23,w38,w55,w103,w195,w205] (n z [w17,w23,w38,w55,w103,w205,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaabbab : t6aaabbab.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaabba := (n t6aaabbaa [w17,w23,w38,w55,w73,w229,w313] t6aaabbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaabba : t6aaabba.all (blocked 5 t5) = true := by
  simp only [t6aaabba, ReplayTree.all, n, ht6aaabbaa, ht6aaabbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaabbba := (n (n (n (n (n z [w17,w23,w38,w55,w103,w205,w312] z) [w17,w23,w38,w55,w103,w205,w313] z) [w17,w23,w38,w55,w104,w205,w313] (n (n z [w17,w23,w38,w55,w105,w134,w204] z) [w17,w23,w38,w55,w105,w158,w204] z)) [w17,w23,w38,w55,w105,w173,w292] (n (n (n z [w17,w23,w38,w55,w105,w173,w296] z) [w17,w23,w38,w55,w105,w173,w349] z) [w17,w23,w38,w55,w105,w174,w296] (n (n z [w17,w23,w38,w55,w105,w175,w296] z) [w17,w23,w38,w55,w105,w176,w296] z))) [w17,w23,w38,w55,w105,w177,w292] (n (n (n (n z [w17,w23,w38,w55,w105,w177,w293] z) [w17,w23,w38,w55,w105,w177,w294] z) [w17,w23,w38,w55,w105,w177,w295] (n (n z [w17,w23,w38,w55,w105,w177,w296] z) [w17,w23,w38,w55,w105,w177,w299] z)) [w17,w23,w38,w55,w105,w177,w302] (n (n (n z [w17,w23,w38,w55,w105,w177,w326] z) [w17,w23,w38,w55,w105,w177,w327] z) [w17,w23,w38,w55,w105,w177,w347] (n z [w17,w23,w38,w55,w105,w178,w296] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaabbba : t6aaabbba.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaabbbb := (n (n (n (n (n z [w17,w23,w38,w55,w105,w183,w296] z) [w17,w23,w38,w55,w105,w192,w296] z) [w17,w23,w38,w55,w105,w195,w292] (n (n z [w17,w23,w38,w55,w105,w204,w295] z) [w17,w23,w38,w55,w105,w204,w296] z)) [w17,w23,w38,w55,w105,w205,w277] (n (n (n z [w17,w23,w38,w55,w105,w209,w296] z) [w17,w23,w38,w55,w105,w226,w296] z) [w17,w23,w38,w55,w105,w232,w296] (n z [w17,w23,w38,w55,w105,w238,w292] z))) [w17,w23,w38,w55,w105,w260,w296] (n (n (n (n z [w17,w23,w38,w55,w105,w263,w292] z) [w17,w23,w38,w55,w105,w263,w295] z) [w17,w23,w38,w55,w105,w263,w296] (n (n z [w17,w23,w38,w55,w105,w277,w296] z) [w17,w23,w38,w55,w105,w279,w292] z)) [w17,w23,w38,w55,w105,w279,w296] (n (n (n z [w17,w23,w38,w55,w105,w292,w313] z) [w17,w23,w38,w55,w105,w296,w309] z) [w17,w23,w38,w55,w105,w296,w313] (n z [w17,w23,w38,w55,w105,w296,w357] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaabbbb : t6aaabbbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaabbb := (n t6aaabbba [w17,w23,w38,w55,w105,w179,w296] t6aaabbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaabbb : t6aaabbb.all (blocked 5 t5) = true := by
  simp only [t6aaabbb, ReplayTree.all, n, ht6aaabbba, ht6aaabbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaabb := (n t6aaabba [w17,w23,w38,w55,w103,w205,w263] t6aaabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaabb : t6aaabb.all (blocked 5 t5) = true := by
  simp only [t6aaabb, ReplayTree.all, n, ht6aaabba, ht6aaabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaab := (n t6aaaba [w17,w23,w38,w55,w69,w296,w313] t6aaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaab : t6aaab.all (blocked 5 t5) = true := by
  simp only [t6aaab, ReplayTree.all, n, ht6aaaba, ht6aaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaa := (n t6aaaa [w13,w38,w55,w73,w105,w192,w222] t6aaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaa : t6aaa.all (blocked 5 t5) = true := by
  simp only [t6aaa, ReplayTree.all, n, ht6aaaa, ht6aaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aabaaaa := (n (n (n (n (n z [w17,w23,w38,w55,w108,w177,w296] z) [w17,w23,w38,w55,w109,w177,w296] z) [w17,w23,w38,w55,w110,w177,w296] (n (n z [w17,w23,w38,w55,w113,w177,w296] z) [w17,w23,w38,w55,w116,w296,w313] z)) [w17,w23,w38,w55,w121,w296,w313] (n (n (n z [w17,w23,w38,w55,w125,w177,w296] z) [w17,w23,w38,w55,w128,w205,w313] z) [w17,w23,w38,w55,w134,w205,w309] (n (n z [w17,w23,w38,w55,w134,w296,w313] z) [w17,w23,w38,w55,w146,w177,w296] z))) [w17,w23,w38,w55,w149,w177,w292] (n (n (n (n z [w17,w23,w38,w55,w149,w296,w313] z) [w17,w23,w38,w55,w156,w205,w313] z) [w17,w23,w38,w55,w158,w205,w309] (n (n z [w17,w23,w38,w55,w158,w205,w312] z) [w17,w23,w38,w55,w158,w205,w313] z)) [w17,w23,w38,w55,w158,w296,w313] (n (n (n z [w17,w23,w38,w55,w159,w296,w313] z) [w17,w23,w38,w55,w173,w296,w309] z) [w17,w23,w38,w55,w173,w296,w313] (n z [w17,w23,w38,w55,w177,w292,w313] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabaaaa : t6aabaaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6aabaaab := (n (n (n (n (n z [w17,w23,w38,w55,w177,w296,w313] z) [w17,w23,w38,w55,w195,w296,w313] z) [w17,w23,w38,w55,w201,w296,w313] (n (n z [w17,w23,w38,w55,w205,w277,w313] z) [w17,w23,w38,w55,w205,w278,w309] z)) [w17,w23,w38,w55,w205,w278,w313] (n (n (n z [w17,w23,w38,w55,w205,w292,w313] z) [w17,w23,w38,w55,w205,w296,w309] z) [w17,w23,w38,w55,w205,w296,w313] (n (n z [w17,w23,w38,w55,w205,w313,w355] z) [w17,w23,w38,w55,w210,w296,w313] z))) [w17,w23,w38,w55,w215,w296,w313] (n (n (n (n z [w17,w23,w38,w55,w222,w296,w313] z) [w17,w23,w38,w55,w238,w296,w313] z) [w17,w23,w38,w55,w251,w296,w313] (n (n z [w17,w23,w38,w55,w261,w296,w313] z) [w17,w23,w38,w55,w263,w296,w313] z)) [w17,w23,w38,w55,w277,w296,w313] (n (n (n z [w17,w23,w38,w55,w280,w296,w313] z) [w17,w23,w38,w55,w292,w313] z) [w17,w23,w38,w55,w296,w296,w313] (n z [w17,w23,w38,w55,w296,w297,w313] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabaaab : t6aabaaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6aabaaa := (n t6aabaaaa [w17,w23,w38,w55,w177,w296,w309] t6aabaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabaaa : t6aabaaa.all (blocked 5 t5) = true := by
  simp only [t6aabaaa, ReplayTree.all, n, ht6aabaaaa, ht6aabaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aabaaba := (n (n (n (n (n z [w17,w23,w38,w55,w296,w307,w313] z) [w17,w23,w38,w55,w296,w309] z) [w17,w23,w38,w55,w296,w313] (n (n z [w17,w23,w38,w55,w296,w313,w313] z) [w17,w23,w38,w55,w296,w313,w314] z)) [w17,w23,w38,w55,w296,w313,w321] (n (n (n z [w17,w23,w38,w55,w296,w313,w324] z) [w17,w23,w38,w55,w296,w313,w329] z) [w17,w23,w38,w55,w296,w313,w330] (n (n z [w17,w23,w38,w55,w296,w313,w332] z) [w17,w23,w38,w55,w296,w313,w333] z))) [w17,w23,w38,w55,w296,w313,w349] (n (n (n (n z [w17,w23,w38,w55,w296,w313,w352] z) [w17,w23,w38,w55,w296,w313,w355] z) [w17,w23,w38,w55,w296,w313,w357] (n (n z [w17,w23,w38,w56,w73,w205,w313] z) [w17,w23,w38,w57,w105,w177,w296] z)) [w17,w23,w38,w58,w73,w205,w313] (n (n (n z [w17,w23,w38,w58,w105,w177,w296] z) [w17,w23,w38,w60,w73,w205,w313] z) [w17,w23,w38,w60,w105,w177,w296] (n z [w17,w23,w38,w63,w73,w105,w204] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabaaba : t6aabaaba.all (blocked 5 t5) = true := by
  decide +kernel
def t6aabaabb := (n (n (n (n (n z [w17,w23,w38,w63,w103,w177,w205] z) [w17,w23,w38,w63,w105,w177,w292] z) [w17,w23,w38,w63,w105,w263,w296] (n (n z [w17,w23,w38,w63,w158,w205,w313] z) [w17,w23,w38,w65,w105,w263,w296] z)) [w17,w23,w38,w65,w158,w205,w313] (n (n (n z [w17,w23,w38,w69,w105,w205,w260] z) [w17,w23,w38,w69,w156,w205,w313] z) [w17,w23,w38,w73,w105,w204,w260] (n (n z [w17,w23,w38,w73,w105,w204,w261] z) [w17,w23,w38,w73,w105,w205,w260] z))) [w17,w23,w38,w73,w105,w205,w262] (n (n (n (n z [w17,w23,w38,w73,w105,w205,w268] z) [w17,w23,w38,w73,w105,w209,w261] z) [w17,w23,w38,w73,w105,w210,w260] (n (n z [w17,w23,w38,w73,w105,w222,w260] z) [w17,w23,w38,w73,w105,w251,w260] z)) [w17,w23,w38,w73,w105,w260,w296] (n (n (n z [w17,w23,w38,w73,w105,w260,w329] z) [w17,w23,w38,w73,w121,w205,w260] z) [w17,w23,w38,w73,w125,w177,w261] (n z [w17,w23,w38,w73,w156,w205,w313] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabaabb : t6aabaabb.all (blocked 5 t5) = true := by
  decide +kernel
def t6aabaab := (n t6aabaaba [w17,w23,w38,w63,w73,w205,w309] t6aabaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabaab : t6aabaab.all (blocked 5 t5) = true := by
  simp only [t6aabaab, ReplayTree.all, n, ht6aabaaba, ht6aabaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aabaa := (n t6aabaaa [w17,w23,w38,w55,w296,w304,w313] t6aabaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabaa : t6aabaa.all (blocked 5 t5) = true := by
  simp only [t6aabaa, ReplayTree.all, n, ht6aabaaa, ht6aabaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aababaa := (n (n (n (n (n z [w17,w23,w38,w73,w205,w260,w309] z) [w17,w23,w38,w73,w205,w260,w313] z) [w17,w23,w38,w91,w105,w205,w260] (n (n z [w17,w23,w38,w103,w156,w177,w205] z) [w17,w23,w38,w103,w158,w205,w263] z)) [w17,w23,w38,w103,w159,w177,w205] (n (n (n z [w17,w23,w38,w104,w159,w177,w205] z) [w17,w23,w38,w105,w134,w205,w260] z) [w17,w23,w38,w105,w156,w173,w205] (n (n z [w17,w23,w38,w105,w156,w177,w205] z) [w17,w23,w38,w105,w156,w177,w222] z))) [w17,w23,w38,w105,w156,w177,w292] (n (n (n (n z [w17,w23,w38,w105,w156,w177,w296] z) [w17,w23,w38,w105,w156,w195,w205] z) [w17,w23,w38,w105,w156,w205,w238] (n (n z [w17,w23,w38,w105,w156,w205,w263] z) [w17,w23,w38,w105,w156,w205,w279] z)) [w17,w23,w38,w105,w156,w205,w313] (n (n (n z [w17,w23,w38,w105,w156,w205,w356] z) [w17,w23,w38,w105,w157,w177,w205] z) [w17,w23,w38,w105,w158,w204,w263] (n z [w17,w23,w38,w105,w158,w205,w260] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aababaa : t6aababaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6aababab := (n (n (n (n (n z [w17,w23,w38,w105,w158,w205,w271] z) [w17,w23,w38,w105,w158,w205,w357] z) [w17,w23,w38,w105,w158,w222,w263] (n (n z [w17,w23,w38,w105,w158,w263,w296] z) [w17,w23,w38,w105,w165,w177,w205] z)) [w17,w23,w38,w105,w166,w205,w263] (n (n (n z [w17,w23,w38,w105,w166,w205,w271] z) [w17,w23,w38,w105,w173,w260,w296] z) [w17,w23,w38,w105,w177,w260,w296] (n (n z [w17,w23,w38,w105,w205,w260,w278] z) [w17,w23,w38,w105,w205,w260,w296] z))) [w17,w23,w38,w105,w205,w260,w354] (n (n (n (n z [w17,w23,w38,w105,w205,w263,w355] z) [w17,w23,w38,w105,w260,w296] z) [w17,w23,w38,w105,w261,w263,w296] (n (n z [w17,w23,w38,w105,w263,w296,w355] z) [w17,w23,w38,w107,w156,w177,w205] z)) [w17,w23,w38,w121,w156,w177,w205] (n (n (n z [w17,w23,w38,w121,w158,w205,w263] z) [w17,w23,w38,w149,w156,w177,w205] z) [w17,w23,w38,w156,w177,w205,w313] (n z [w17,w23,w38,w156,w177,w205,w329] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aababab : t6aababab.all (blocked 5 t5) = true := by
  decide +kernel
def t6aababa := (n t6aababaa [w17,w23,w38,w105,w158,w205,w263] t6aababab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aababa : t6aababa.all (blocked 5 t5) = true := by
  simp only [t6aababa, ReplayTree.all, n, ht6aababaa, ht6aababab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aababba := (n (n (n (n (n z [w17,w23,w38,w158,w159,w205,w313] z) [w17,w23,w38,w158,w205,w263,w313] z) [w17,w23,w38,w158,w205,w313,w357] (n (n z [w17,w23,w39,w55,w73,w205,w313] z) [w17,w23,w39,w55,w105,w177,w296] z)) [w17,w23,w40,w55,w73,w205,w313] (n (n (n z [w17,w23,w40,w55,w105,w177,w296] z) [w17,w23,w41,w55,w73,w205,w313] z) [w17,w23,w41,w55,w105,w177,w296] (n (n z [w17,w23,w42,w55,w73,w205,w313] z) [w17,w23,w42,w55,w105,w177,w296] z))) [w17,w23,w46,w55,w73,w205,w313] (n (n (n (n z [w17,w23,w46,w55,w105,w177,w296] z) [w17,w23,w51,w55,w73,w105,w173] z) [w17,w23,w51,w55,w73,w205,w313] (n (n z [w17,w23,w51,w55,w105,w177,w296] z) [w17,w23,w51,w73,w105,w177,w261] z)) [w17,w23,w53,w55,w69,w177,w205] (n (n (n z [w17,w23,w53,w55,w73,w205,w313] z) [w17,w23,w53,w55,w105,w177,w296] z) [w17,w23,w53,w73,w159,w177,w205] (n z [w17,w23,w55,w69,w105,w205,w234] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aababba : t6aababba.all (blocked 5 t5) = true := by
  decide +kernel
def t6aababbb := (n (n (n (n (n z [w17,w23,w55,w69,w105,w205,w339] z) [w17,w23,w55,w69,w105,w222,w238] z) [w17,w23,w55,w69,w105,w238,w292] (n (n z [w17,w23,w55,w69,w107,w205,w238] z) [w17,w23,w55,w69,w121,w205,w238] z)) [w17,w23,w55,w69,w131,w205,w313] (n (n (n z [w17,w23,w55,w69,w134,w205,w313] z) [w17,w23,w55,w69,w149,w205,w238] z) [w17,w23,w55,w69,w205,w238,w313] (n z [w17,w23,w55,w69,w205,w238,w329] z))) [w17,w23,w55,w69,w205,w238,w352] (n (n (n (n z [w17,w23,w55,w70,w105,w205,w238] z) [w17,w23,w55,w71,w105,w205,w238] z) [w17,w23,w55,w72,w105,w205,w238] (n (n z [w17,w23,w55,w73,w103,w205,w238] z) [w17,w23,w55,w73,w105,w134,w204] z)) [w17,w23,w55,w73,w105,w204,w238] (n (n (n z [w17,w23,w55,w73,w105,w204,w250] z) [w17,w23,w55,w73,w105,w205,w234] z) [w17,w23,w55,w73,w105,w205,w235] (n z [w17,w23,w55,w73,w105,w205,w236] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aababbb : t6aababbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6aababb := (n t6aababba [w17,w23,w55,w69,w105,w205,w238] t6aababbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aababb : t6aababb.all (blocked 5 t5) = true := by
  simp only [t6aababb, ReplayTree.all, n, ht6aababba, ht6aababbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aabab := (n t6aababa [w17,w23,w38,w156,w205,w313] t6aababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabab : t6aabab.all (blocked 5 t5) = true := by
  simp only [t6aabab, ReplayTree.all, n, ht6aababa, ht6aababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaba := (n t6aabaa [w17,w23,w38,w73,w159,w177,w229] t6aabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaba : t6aaba.all (blocked 5 t5) = true := by
  simp only [t6aaba, ReplayTree.all, n, ht6aabaa, ht6aabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aabbaaa := (n (n (n (n (n z [w17,w23,w55,w73,w105,w205,w238] z) [w17,w23,w55,w73,w105,w205,w239] z) [w17,w23,w55,w73,w105,w205,w245] (n (n z [w17,w23,w55,w73,w105,w205,w250] z) [w17,w23,w55,w73,w105,w205,w252] z)) [w17,w23,w55,w73,w105,w205,w259] (n (n (n z [w17,w23,w55,w73,w105,w205,w339] z) [w17,w23,w55,w73,w105,w206,w238] z) [w17,w23,w55,w73,w105,w208,w238] (n (n z [w17,w23,w55,w73,w105,w211,w238] z) [w17,w23,w55,w73,w105,w213,w238] z))) [w17,w23,w55,w73,w105,w222,w234] (n (n (n (n z [w17,w23,w55,w73,w105,w222,w238] z) [w17,w23,w55,w73,w105,w229,w238] z) [w17,w23,w55,w73,w105,w234,w329] (n (n z [w17,w23,w55,w73,w105,w238,w249] z) [w17,w23,w55,w73,w105,w238,w292] z)) [w17,w23,w55,w73,w106,w205,w238] (n (n (n z [w17,w23,w55,w73,w108,w205,w238] z) [w17,w23,w55,w73,w109,w205,w238] z) [w17,w23,w55,w73,w110,w205,w238] (n z [w17,w23,w55,w73,w113,w205,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabbaaa : t6aabbaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6aabbaab := (n (n (n (n (n z [w17,w23,w55,w73,w121,w205,w238] z) [w17,w23,w55,w73,w121,w222,w238] z) [w17,w23,w55,w73,w125,w205,w238] (n (n z [w17,w23,w55,w73,w131,w205,w313] z) [w17,w23,w55,w73,w134,w205,w309] z)) [w17,w23,w55,w73,w134,w205,w313] (n (n (n z [w17,w23,w55,w73,w134,w296,w313] z) [w17,w23,w55,w73,w146,w205,w238] z) [w17,w23,w55,w73,w205,w234,w309] (n (n z [w17,w23,w55,w73,w205,w234,w313] z) [w17,w23,w55,w73,w205,w238,w309] z))) [w17,w23,w55,w73,w205,w238,w313] (n (n (n (n z [w17,w23,w55,w73,w205,w238,w324] z) [w17,w23,w55,w73,w205,w313,w340] z) [w17,w23,w55,w73,w222,w238,w313] (n (n z [w17,w23,w55,w73,w238,w296,w313] z) [w17,w23,w55,w74,w105,w205,w238] z)) [w17,w23,w55,w75,w105,w205,w238] (n (n (n z [w17,w23,w55,w76,w105,w205,w238] z) [w17,w23,w55,w77,w105,w205,w238] z) [w17,w23,w55,w79,w105,w205,w238] (n z [w17,w23,w55,w84,w105,w205,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabbaab : t6aabbaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6aabbaa := (n t6aabbaaa [w17,w23,w55,w73,w121,w205,w234] t6aabbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabbaa : t6aabbaa.all (blocked 5 t5) = true := by
  simp only [t6aabbaa, ReplayTree.all, n, ht6aabbaaa, ht6aabbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aabbaba := (n (n (n (n (n z [w17,w23,w55,w91,w105,w205,w234] z) [w17,w23,w55,w91,w105,w205,w238] z) [w17,w23,w55,w91,w105,w222,w238] (n (n z [w17,w23,w55,w91,w121,w205,w238] z) [w17,w23,w55,w91,w134,w205,w313] z)) [w17,w23,w55,w96,w134,w205,w313] (n (n (n z [w17,w23,w55,w100,w105,w205,w238] z) [w17,w23,w55,w103,w105,w205,w238] z) [w17,w23,w55,w103,w134,w177,w205] (n (n z [w17,w23,w55,w103,w147,w177,w205] z) [w17,w23,w55,w103,w158,w205,w238] z))) [w17,w23,w55,w103,w177,w205,w238] (n (n (n (n z [w17,w23,w55,w103,w205,w238] z) [w17,w23,w55,w104,w105,w205,w238] z) [w17,w23,w55,w105,w128,w205,w238] (n (n z [w17,w23,w55,w105,w130,w177,w205] z) [w17,w23,w55,w105,w131,w173,w205] z)) [w17,w23,w55,w105,w131,w177,w205] (n (n (n z [w17,w23,w55,w105,w131,w177,w222] z) [w17,w23,w55,w105,w131,w177,w292] z) [w17,w23,w55,w105,w131,w177,w296] (n z [w17,w23,w55,w105,w131,w195,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabbaba : t6aabbaba.all (blocked 5 t5) = true := by
  decide +kernel
def t6aabbabb := (n (n (n (n (n z [w17,w23,w55,w105,w131,w205,w263] z) [w17,w23,w55,w105,w131,w205,w279] z) [w17,w23,w55,w105,w131,w205,w313] (n (n z [w17,w23,w55,w105,w131,w205,w339] z) [w17,w23,w55,w105,w132,w177,w205] z)) [w17,w23,w55,w105,w133,w177,w205] (n (n (n z [w17,w23,w55,w105,w134,w173,w205] z) [w17,w23,w55,w105,w134,w173,w210] z) [w17,w23,w55,w105,w134,w173,w222] (n z [w17,w23,w55,w105,w134,w173,w251] z))) [w17,w23,w55,w105,w134,w173,w296] (n (n (n (n z [w17,w23,w55,w105,w134,w173,w329] z) [w17,w23,w55,w105,w134,w173,w349] z) [w17,w23,w55,w105,w134,w174,w205] (n (n z [w17,w23,w55,w105,w134,w175,w205] z) [w17,w23,w55,w105,w134,w176,w205] z)) [w17,w23,w55,w105,w134,w177,w204] (n (n (n z [w17,w23,w55,w105,w134,w177,w205] z) [w17,w23,w55,w105,w134,w177,w206] z) [w17,w23,w55,w105,w134,w177,w207] (n z [w17,w23,w55,w105,w134,w177,w208] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabbabb : t6aabbabb.all (blocked 5 t5) = true := by
  decide +kernel
def t6aabbab := (n t6aabbaba [w17,w23,w55,w105,w131,w205,w238] t6aabbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabbab : t6aabbab.all (blocked 5 t5) = true := by
  simp only [t6aabbab, ReplayTree.all, n, ht6aabbaba, ht6aabbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aabba := (n t6aabbaa [w17,w23,w55,w87,w105,w205,w238] t6aabbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabba : t6aabba.all (blocked 5 t5) = true := by
  simp only [t6aabba, ReplayTree.all, n, ht6aabbaa, ht6aabbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aabbbaa := (n (n (n (n (n z [w17,w23,w55,w105,w134,w177,w213] z) [w17,w23,w55,w105,w134,w177,w222] z) [w17,w23,w55,w105,w134,w177,w229] (n (n z [w17,w23,w55,w105,w134,w177,w249] z) [w17,w23,w55,w105,w134,w177,w292] z)) [w17,w23,w55,w105,w134,w177,w296] (n (n (n z [w17,w23,w55,w105,w134,w177,w307] z) [w17,w23,w55,w105,w134,w178,w205] z) [w17,w23,w55,w105,w134,w179,w205] (n (n z [w17,w23,w55,w105,w134,w180,w205] z) [w17,w23,w55,w105,w134,w181,w205] z))) [w17,w23,w55,w105,w134,w183,w205] (n (n (n (n z [w17,w23,w55,w105,w134,w189,w205] z) [w17,w23,w55,w105,w134,w192,w205] z) [w17,w23,w55,w105,w134,w195,w205] (n (n z [w17,w23,w55,w105,w134,w195,w222] z) [w17,w23,w55,w105,w134,w204] z)) [w17,w23,w55,w105,w134,w204,w205] (n (n (n z [w17,w23,w55,w105,w134,w204,w263] z) [w17,w23,w55,w105,w134,w205,w209] z) [w17,w23,w55,w105,w134,w205,w226] (n z [w17,w23,w55,w105,w134,w205,w232] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabbbaa : t6aabbbaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6aabbbab := (n (n (n (n (n z [w17,w23,w55,w105,w134,w205,w238] z) [w17,w23,w55,w105,w134,w205,w248] z) [w17,w23,w55,w105,w134,w205,w260] (n (n z [w17,w23,w55,w105,w134,w205,w263] z) [w17,w23,w55,w105,w134,w205,w265] z)) [w17,w23,w55,w105,w134,w205,w271] (n (n (n z [w17,w23,w55,w105,w134,w205,w279] z) [w17,w23,w55,w105,w134,w205,w309] z) [w17,w23,w55,w105,w134,w205,w313] (n (n z [w17,w23,w55,w105,w134,w205,w321] z) [w17,w23,w55,w105,w134,w205,w352] z))) [w17,w23,w55,w105,w134,w205,w357] (n (n (n (n z [w17,w23,w55,w105,w134,w222,w238] z) [w17,w23,w55,w105,w134,w222,w263] z) [w17,w23,w55,w105,w134,w263,w296] (n (n z [w17,w23,w55,w105,w134,w296,w313] z) [w17,w23,w55,w105,w135,w177,w205] z)) [w17,w23,w55,w105,w139,w177,w205] (n (n (n z [w17,w23,w55,w105,w144,w205,w238] z) [w17,w23,w55,w105,w145,w177,w205] z) [w17,w23,w55,w105,w147,w177,w205] (n z [w17,w23,w55,w105,w148,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabbbab : t6aabbbab.all (blocked 5 t5) = true := by
  decide +kernel
def t6aabbba := (n t6aabbbaa [w17,w23,w55,w105,w134,w205,w234] t6aabbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabbba : t6aabbba.all (blocked 5 t5) = true := by
  simp only [t6aabbba, ReplayTree.all, n, ht6aabbbaa, ht6aabbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aabbbba := (n (n (n (n (n z [w17,w23,w55,w105,w158,w205,w234] z) [w17,w23,w55,w105,w158,w205,w238] z) [w17,w23,w55,w105,w158,w222,w238] (n (n z [w17,w23,w55,w105,w161,w205,w238] z) [w17,w23,w55,w105,w166,w205,w238] z)) [w17,w23,w55,w105,w173,w205,w338] (n (n (n z [w17,w23,w55,w105,w173,w234,w296] z) [w17,w23,w55,w105,w173,w238,w296] z) [w17,w23,w55,w105,w177,w205,w338] (n (n z [w17,w23,w55,w105,w177,w234,w296] z) [w17,w23,w55,w105,w177,w238,w292] z))) [w17,w23,w55,w105,w177,w238,w296] (n (n (n (n z [w17,w23,w55,w105,w177,w296,w340] z) [w17,w23,w55,w105,w195,w238,w296] z) [w17,w23,w55,w105,w201,w238,w296] (n (n z [w17,w23,w55,w105,w205,w234,w278] z) [w17,w23,w55,w105,w205,w234,w296] z)) [w17,w23,w55,w105,w205,w234,w338] (n (n (n z [w17,w23,w55,w105,w205,w238,w278] z) [w17,w23,w55,w105,w205,w238,w292] z) [w17,w23,w55,w105,w205,w238,w296] (n z [w17,w23,w55,w105,w205,w238,w304] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabbbba : t6aabbbba.all (blocked 5 t5) = true := by
  decide +kernel
def t6aabbbbb := (n (n (n (n (n z [w17,w23,w55,w105,w205,w238,w355] z) [w17,w23,w55,w105,w210,w238,w296] z) [w17,w23,w55,w105,w215,w238,w296] (n (n z [w17,w23,w55,w105,w222,w238,w296] z) [w17,w23,w55,w105,w238,w261,w296] z)) [w17,w23,w55,w105,w238,w263,w296] (n (n (n z [w17,w23,w55,w105,w238,w292] z) [w17,w23,w55,w105,w238,w296,w313] z) [w17,w23,w55,w105,w238,w296,w329] (n z [w17,w23,w55,w106,w134,w177,w205] z))) [w17,w23,w55,w107,w134,w205,w313] (n (n (n (n z [w17,w23,w55,w109,w134,w177,w205] z) [w17,w23,w55,w110,w134,w177,w205] z) [w17,w23,w55,w113,w134,w177,w205] (n (n z [w17,w23,w55,w116,w134,w205,w313] z) [w17,w23,w55,w121,w131,w177,w205] z)) [w17,w23,w55,w121,w134,w173,w205] (n (n (n z [w17,w23,w55,w121,w134,w177,w205] z) [w17,w23,w55,w121,w134,w177,w222] z) [w17,w23,w55,w121,w134,w177,w296] (n z [w17,w23,w55,w121,w134,w195,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabbbbb : t6aabbbbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6aabbbb := (n t6aabbbba [w17,w23,w55,w105,w205,w238,w349] t6aabbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabbbb : t6aabbbb.all (blocked 5 t5) = true := by
  simp only [t6aabbbb, ReplayTree.all, n, ht6aabbbba, ht6aabbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aabbb := (n t6aabbba [w17,w23,w55,w105,w156,w205,w238] t6aabbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabbb : t6aabbb.all (blocked 5 t5) = true := by
  simp only [t6aabbb, ReplayTree.all, n, ht6aabbba, ht6aabbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aabb := (n t6aabba [w17,w23,w55,w105,w134,w177,w211] t6aabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabb : t6aabb.all (blocked 5 t5) = true := by
  simp only [t6aabb, ReplayTree.all, n, ht6aabba, ht6aabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aab := (n t6aaba [w17,w23,w55,w73,w105,w205,w237] t6aabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aab : t6aab.all (blocked 5 t5) = true := by
  simp only [t6aab, ReplayTree.all, n, ht6aaba, ht6aabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aa := (n t6aaa [w17,w23,w38,w55,w107,w296,w313] t6aab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aa : t6aa.all (blocked 5 t5) = true := by
  simp only [t6aa, ReplayTree.all, n, ht6aaa, ht6aab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abaaaaa := (n (n (n (n (n z [w17,w23,w55,w121,w134,w205,w263] z) [w17,w23,w55,w121,w134,w205,w313] z) [w17,w23,w55,w121,w158,w205,w238] (n (n z [w17,w23,w55,w125,w134,w177,w205] z) [w17,w23,w55,w131,w177,w205,w329] z)) [w17,w23,w55,w134,w146,w177,w205] (n (n (n z [w17,w23,w55,w134,w158,w205,w313] z) [w17,w23,w55,w134,w159,w205,w313] z) [w17,w23,w55,w134,w173,w205,w309] (n (n z [w17,w23,w55,w134,w177,w205,w309] z) [w17,w23,w55,w134,w177,w296,w313] z))) [w17,w23,w55,w134,w205,w296,w313] (n (n (n (n z [w17,w23,w55,w134,w205,w309] z) [w17,w23,w55,w134,w205,w313,w329] z) [w17,w23,w55,w134,w296,w313] (n (n z [w17,w23,w55,w158,w205,w238,w313] z) [w17,w23,w55,w177,w238,w296,w313] z)) [w17,w23,w55,w205,w238,w296,w313] (n (n (n z [w17,w23,w55,w238,w296,w313] z) [w17,w23,w56,w73,w105,w205,w238] z) [w17,w23,w57,w105,w134,w177,w205] (n z [w17,w23,w58,w73,w105,w205,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaaaaa : t6abaaaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6abaaaab := (n (n (n (n (n z [w17,w23,w59,w73,w105,w177,w249] z) [w17,w23,w59,w73,w146,w177,w205] z) [w17,w23,w60,w73,w105,w205,w238] (n (n z [w17,w23,w60,w105,w134,w177,w205] z) [w17,w23,w63,w73,w105,w205,w234] z)) [w17,w23,w63,w105,w131,w177,w205] (n (n (n z [w17,w23,w63,w105,w134,w205,w238] z) [w17,w23,w63,w105,w134,w205,w263] z) [w17,w23,w63,w105,w158,w205,w238] (n (n z [w17,w23,w65,w105,w134,w205,w263] z) [w17,w23,w65,w105,w158,w205,w238] z))) [w17,w23,w69,w105,w156,w205,w238] (n (n (n (n z [w17,w23,w73,w105,w134,w205,w260] z) [w17,w23,w73,w105,w156,w205,w238] z) [w17,w23,w73,w105,w205,w234,w260] (n (n z [w17,w23,w73,w105,w205,w238,w260] z) [w17,w23,w105,w131,w156,w177,w205] z)) [w17,w23,w105,w134,w156,w177,w205] (n (n (n z [w17,w23,w105,w134,w158,w205,w263] z) [w17,w23,w105,w134,w173,w205,w260] z) [w17,w23,w105,w134,w177,w205,w260] (n z [w17,w23,w105,w134,w205,w260] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaaaab : t6abaaaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6abaaaa := (n t6abaaaaa [w17,w23,w58,w105,w134,w177,w205] t6abaaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaaaa : t6abaaaa.all (blocked 5 t5) = true := by
  simp only [t6abaaaa, ReplayTree.all, n, ht6abaaaaa, ht6abaaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abaaaba := (n (n (n (n (n z [w17,w23,w105,w156,w177,w205,w238] z) [w17,w23,w105,w156,w205,w238] z) [w17,w23,w105,w158,w159,w205,w238] (n (n z [w17,w23,w105,w158,w205,w238,w263] z) [w17,w24,w38,w55,w73,w205,w313] z)) [w17,w24,w38,w55,w105,w177,w296] (n (n (n z [w17,w24,w55,w73,w105,w205,w238] z) [w17,w25,w38,w55,w73,w205,w313] z) [w17,w25,w38,w55,w105,w177,w296] (n (n z [w17,w25,w55,w105,w134,w177,w205] z) [w17,w27,w55,w73,w105,w222,w238] z))) [w17,w27,w55,w73,w121,w205,w238] (n (n (n (n z [w17,w27,w55,w105,w134,w177,w222] z) [w17,w27,w55,w121,w134,w177,w205] z) [w17,w28,w38,w55,w73,w121,w173] (n (n z [w17,w28,w55,w73,w105,w222,w238] z) [w17,w28,w55,w121,w134,w177,w205] z)) [w17,w31,w38,w55,w73,w105,w173] (n (n (n z [w17,w31,w38,w55,w73,w205,w313] z) [w17,w31,w38,w55,w105,w177,w296] z) [w17,w31,w55,w73,w105,w205,w238] (n z [w17,w31,w55,w105,w134,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaaaba : t6abaaaba.all (blocked 5 t5) = true := by
  decide +kernel
def t6abaaabb := (n (n (n (n (n z [w17,w32,w55,w73,w105,w222,w238] z) [w17,w32,w55,w121,w134,w177,w205] z) [w17,w35,w38,w55,w69,w177,w205] (n (n z [w17,w35,w38,w55,w73,w205,w313] z) [w17,w35,w38,w55,w105,w177,w296] z)) [w17,w35,w55,w73,w105,w205,w238] (n (n (n z [w17,w35,w55,w105,w134,w177,w205] z) [w17,w36,w55,w73,w105,w222,w238] z) [w17,w36,w55,w121,w134,w177,w205] (n (n z [w17,w36,w59,w73,w105,w177,w222] z) [w17,w36,w59,w73,w121,w177,w205] z))) [w17,w37,w55,w73,w105,w177,w222] (n (n (n (n z [w17,w37,w55,w73,w121,w177,w205] z) [w17,w38,w45,w55,w73,w205,w313] z) [w17,w38,w45,w55,w105,w177,w296] (n (n z [w17,w38,w55,w69,w94,w205,w313] z) [w17,w38,w55,w69,w105,w173,w222] z)) [w17,w38,w55,w69,w105,w177,w222] (n (n (n z [w17,w38,w55,w69,w105,w177,w305] z) [w17,w38,w55,w69,w105,w195,w222] z) [w17,w38,w55,w69,w105,w222,w238] (n z [w17,w38,w55,w69,w105,w222,w263] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaaabb : t6abaaabb.all (blocked 5 t5) = true := by
  decide +kernel
def t6abaaab := (n t6abaaaba [w17,w32,w38,w55,w69,w177,w222] t6abaaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaaab : t6abaaab.all (blocked 5 t5) = true := by
  simp only [t6abaaab, ReplayTree.all, n, ht6abaaaba, ht6abaaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abaaa := (n t6abaaaa [w17,w23,w105,w134,w205,w261,w263] t6abaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaaa : t6abaaa.all (blocked 5 t5) = true := by
  simp only [t6abaaa, ReplayTree.all, n, ht6abaaaa, ht6abaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abaabaa := (n (n (n (n (n z [w17,w38,w55,w69,w107,w177,w222] z) [w17,w38,w55,w69,w121,w173,w205] z) [w17,w38,w55,w69,w121,w177,w205] (n (n z [w17,w38,w55,w69,w121,w177,w222] z) [w17,w38,w55,w69,w121,w177,w292] z)) [w17,w38,w55,w69,w121,w177,w296] (n (n (n z [w17,w38,w55,w69,w121,w195,w205] z) [w17,w38,w55,w69,w121,w205,w238] z) [w17,w38,w55,w69,w121,w205,w263] (n (n z [w17,w38,w55,w69,w121,w205,w279] z) [w17,w38,w55,w69,w121,w205,w313] z))) [w17,w38,w55,w69,w149,w177,w222] (n (n (n (n z [w17,w38,w55,w69,w177,w205,w336] z) [w17,w38,w55,w69,w177,w222,w313] z) [w17,w38,w55,w69,w177,w222,w329] (n (n z [w17,w38,w55,w69,w177,w222,w336] z) [w17,w38,w55,w69,w205,w222,w313] z)) [w17,w38,w55,w70,w105,w177,w222] (n (n (n z [w17,w38,w55,w70,w121,w177,w205] z) [w17,w38,w55,w71,w105,w177,w222] z) [w17,w38,w55,w71,w121,w177,w205] (n z [w17,w38,w55,w72,w105,w177,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaabaa : t6abaabaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6abaabab := (n (n (n (n (n z [w17,w38,w55,w73,w94,w205,w313] z) [w17,w38,w55,w73,w103,w177,w222] z) [w17,w38,w55,w73,w105,w121,w204] (n (n z [w17,w38,w55,w73,w105,w173,w222] z) [w17,w38,w55,w73,w105,w173,w336] z)) [w17,w38,w55,w73,w105,w174,w222] (n (n (n z [w17,w38,w55,w73,w105,w175,w222] z) [w17,w38,w55,w73,w105,w176,w222] z) [w17,w38,w55,w73,w105,w177,w220] (n (n z [w17,w38,w55,w73,w105,w177,w221] z) [w17,w38,w55,w73,w105,w177,w222] z))) [w17,w38,w55,w73,w105,w177,w231] (n (n (n (n z [w17,w38,w55,w73,w105,w177,w254] z) [w17,w38,w55,w73,w105,w177,w305] z) [w17,w38,w55,w73,w105,w179,w222] (n (n z [w17,w38,w55,w73,w105,w180,w222] z) [w17,w38,w55,w73,w105,w181,w222] z)) [w17,w38,w55,w73,w105,w182,w222] (n (n (n z [w17,w38,w55,w73,w105,w183,w222] z) [w17,w38,w55,w73,w105,w184,w222] z) [w17,w38,w55,w73,w105,w189,w222] (n z [w17,w38,w55,w73,w105,w192,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaabab : t6abaabab.all (blocked 5 t5) = true := by
  decide +kernel
def t6abaaba := (n t6abaabaa [w17,w38,w55,w72,w121,w177,w205] t6abaabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaaba : t6abaaba.all (blocked 5 t5) = true := by
  simp only [t6abaaba, ReplayTree.all, n, ht6abaabaa, ht6abaabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abaabba := (n (n (n (n (n z [w17,w38,w55,w73,w105,w204,w220] z) [w17,w38,w55,w73,w105,w204,w222] z) [w17,w38,w55,w73,w105,w209,w222] (n (n z [w17,w38,w55,w73,w105,w220,w263] z) [w17,w38,w55,w73,w105,w222,w226] z)) [w17,w38,w55,w73,w105,w222,w232] (n (n (n z [w17,w38,w55,w73,w105,w222,w234] z) [w17,w38,w55,w73,w105,w222,w238] z) [w17,w38,w55,w73,w105,w222,w248] (n (n z [w17,w38,w55,w73,w105,w222,w260] z) [w17,w38,w55,w73,w105,w222,w263] z))) [w17,w38,w55,w73,w105,w222,w265] (n (n (n (n z [w17,w38,w55,w73,w105,w222,w271] z) [w17,w38,w55,w73,w105,w222,w279] z) [w17,w38,w55,w73,w106,w177,w222] (n (n z [w17,w38,w55,w73,w108,w177,w222] z) [w17,w38,w55,w73,w109,w177,w222] z)) [w17,w38,w55,w73,w110,w177,w222] (n (n (n z [w17,w38,w55,w73,w113,w177,w222] z) [w17,w38,w55,w73,w119,w177,w205] z) [w17,w38,w55,w73,w120,w177,w205] (n z [w17,w38,w55,w73,w121,w173,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaabba : t6abaabba.all (blocked 5 t5) = true := by
  decide +kernel
def t6abaabbb := (n (n (n (n (n z [w17,w38,w55,w73,w121,w173,w222] z) [w17,w38,w55,w73,w121,w173,w251] z) [w17,w38,w55,w73,w121,w173,w296] (n (n z [w17,w38,w55,w73,w121,w173,w329] z) [w17,w38,w55,w73,w121,w173,w336] z)) [w17,w38,w55,w73,w121,w174,w205] (n (n (n z [w17,w38,w55,w73,w121,w175,w205] z) [w17,w38,w55,w73,w121,w176,w205] z) [w17,w38,w55,w73,w121,w177,w204] (n z [w17,w38,w55,w73,w121,w177,w205] z))) [w17,w38,w55,w73,w121,w177,w206] (n (n (n (n z [w17,w38,w55,w73,w121,w177,w207] z) [w17,w38,w55,w73,w121,w177,w208] z) [w17,w38,w55,w73,w121,w177,w211] (n (n z [w17,w38,w55,w73,w121,w177,w213] z) [w17,w38,w55,w73,w121,w177,w222] z)) [w17,w38,w55,w73,w121,w177,w229] (n (n (n z [w17,w38,w55,w73,w121,w177,w249] z) [w17,w38,w55,w73,w121,w177,w292] z) [w17,w38,w55,w73,w121,w177,w296] (n z [w17,w38,w55,w73,w121,w177,w307] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaabbb : t6abaabbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6abaabb := (n t6abaabba [w17,w38,w55,w73,w121,w173,w210] t6abaabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaabb : t6abaabb.all (blocked 5 t5) = true := by
  simp only [t6abaabb, ReplayTree.all, n, ht6abaabba, ht6abaabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abaab := (n t6abaaba [w17,w38,w55,w73,w105,w195,w222] t6abaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaab : t6abaab.all (blocked 5 t5) = true := by
  simp only [t6abaab, ReplayTree.all, n, ht6abaaba, ht6abaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abaa := (n t6abaaa [w17,w38,w55,w69,w105,w222,w279] t6abaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaa : t6abaa.all (blocked 5 t5) = true := by
  simp only [t6abaa, ReplayTree.all, n, ht6abaaa, ht6abaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6ababaaa := (n (n (n (n (n z [w17,w38,w55,w73,w121,w179,w205] z) [w17,w38,w55,w73,w121,w180,w205] z) [w17,w38,w55,w73,w121,w181,w205] (n (n z [w17,w38,w55,w73,w121,w183,w205] z) [w17,w38,w55,w73,w121,w189,w205] z)) [w17,w38,w55,w73,w121,w192,w205] (n (n (n z [w17,w38,w55,w73,w121,w195,w205] z) [w17,w38,w55,w73,w121,w195,w222] z) [w17,w38,w55,w73,w121,w204] (n (n z [w17,w38,w55,w73,w121,w204,w205] z) [w17,w38,w55,w73,w121,w204,w263] z))) [w17,w38,w55,w73,w121,w205,w209] (n (n (n (n z [w17,w38,w55,w73,w121,w205,w226] z) [w17,w38,w55,w73,w121,w205,w232] z) [w17,w38,w55,w73,w121,w205,w234] (n (n z [w17,w38,w55,w73,w121,w205,w238] z) [w17,w38,w55,w73,w121,w205,w248] z)) [w17,w38,w55,w73,w121,w205,w260] (n (n (n z [w17,w38,w55,w73,w121,w205,w263] z) [w17,w38,w55,w73,w121,w205,w265] z) [w17,w38,w55,w73,w121,w205,w271] (n z [w17,w38,w55,w73,w121,w205,w279] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6ababaaa : t6ababaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6ababaab := (n (n (n (n (n z [w17,w38,w55,w73,w121,w205,w313] z) [w17,w38,w55,w73,w121,w205,w321] z) [w17,w38,w55,w73,w121,w205,w352] (n (n z [w17,w38,w55,w73,w121,w205,w357] z) [w17,w38,w55,w73,w121,w222,w238] z)) [w17,w38,w55,w73,w121,w222,w263] (n (n (n z [w17,w38,w55,w73,w121,w263,w296] z) [w17,w38,w55,w73,w121,w296,w313] z) [w17,w38,w55,w73,w125,w177,w222] (n (n z [w17,w38,w55,w73,w127,w177,w205] z) [w17,w38,w55,w73,w146,w177,w222] z))) [w17,w38,w55,w73,w151,w177,w205] (n (n (n (n z [w17,w38,w55,w73,w173,w205,w322] z) [w17,w38,w55,w73,w173,w222,w309] z) [w17,w38,w55,w73,w173,w222,w313] (n (n z [w17,w38,w55,w73,w177,w205,w322] z) [w17,w38,w55,w73,w177,w222,w309] z)) [w17,w38,w55,w73,w177,w222,w313] (n (n (n z [w17,w38,w55,w73,w177,w222,w324] z) [w17,w38,w55,w73,w195,w222,w313] z) [w17,w38,w55,w73,w198,w205,w309] (n z [w17,w38,w55,w73,w198,w205,w313] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6ababaab : t6ababaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6ababaa := (n t6ababaaa [w17,w38,w55,w73,w121,w205,w309] t6ababaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6ababaa : t6ababaa.all (blocked 5 t5) = true := by
  simp only [t6ababaa, ReplayTree.all, n, ht6ababaaa, ht6ababaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abababa := (n (n (n (n (n z [w17,w38,w55,w73,w205,w222,w313] z) [w17,w38,w55,w73,w205,w309,w322] z) [w17,w38,w55,w73,w205,w313,w336] (n (n z [w17,w38,w55,w73,w210,w222,w313] z) [w17,w38,w55,w73,w215,w222,w313] z)) [w17,w38,w55,w73,w222,w238,w313] (n (n (n z [w17,w38,w55,w73,w222,w251,w313] z) [w17,w38,w55,w73,w222,w261,w313] z) [w17,w38,w55,w73,w222,w263,w313] (n (n z [w17,w38,w55,w73,w222,w280,w313] z) [w17,w38,w55,w73,w222,w296,w313] z))) [w17,w38,w55,w74,w105,w177,w222] (n (n (n (n z [w17,w38,w55,w75,w105,w177,w222] z) [w17,w38,w55,w75,w121,w177,w205] z) [w17,w38,w55,w76,w105,w177,w222] (n (n z [w17,w38,w55,w76,w121,w177,w205] z) [w17,w38,w55,w77,w105,w177,w222] z)) [w17,w38,w55,w77,w121,w177,w205] (n (n (n z [w17,w38,w55,w78,w121,w177,w205] z) [w17,w38,w55,w79,w105,w177,w222] z) [w17,w38,w55,w79,w121,w177,w205] (n z [w17,w38,w55,w80,w121,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abababa : t6abababa.all (blocked 5 t5) = true := by
  decide +kernel
def t6abababb := (n (n (n (n (n z [w17,w38,w55,w84,w121,w177,w205] z) [w17,w38,w55,w87,w105,w177,w222] z) [w17,w38,w55,w87,w121,w177,w205] (n (n z [w17,w38,w55,w91,w105,w173,w222] z) [w17,w38,w55,w91,w105,w177,w222] z)) [w17,w38,w55,w91,w105,w195,w222] (n (n (n z [w17,w38,w55,w91,w105,w222,w238] z) [w17,w38,w55,w91,w105,w222,w263] z) [w17,w38,w55,w91,w121,w173,w205] (n (n z [w17,w38,w55,w91,w121,w177,w205] z) [w17,w38,w55,w91,w121,w177,w222] z))) [w17,w38,w55,w91,w121,w177,w296] (n (n (n (n z [w17,w38,w55,w91,w121,w195,w205] z) [w17,w38,w55,w91,w121,w205,w238] z) [w17,w38,w55,w91,w121,w205,w263] (n (n z [w17,w38,w55,w91,w121,w205,w313] z) [w17,w38,w55,w94,w105,w177,w292] z)) [w17,w38,w55,w94,w105,w177,w296] (n (n (n z [w17,w38,w55,w94,w105,w205,w279] z) [w17,w38,w55,w100,w105,w177,w222] z) [w17,w38,w55,w100,w121,w177,w205] (n z [w17,w38,w55,w103,w105,w177,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abababb : t6abababb.all (blocked 5 t5) = true := by
  decide +kernel
def t6ababab := (n t6abababa [w17,w38,w55,w84,w105,w177,w222] t6abababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6ababab : t6ababab.all (blocked 5 t5) = true := by
  simp only [t6ababab, ReplayTree.all, n, ht6abababa, ht6abababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6ababa := (n t6ababaa [w17,w38,w55,w73,w205,w222,w309] t6ababab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6ababa : t6ababa.all (blocked 5 t5) = true := by
  simp only [t6ababa, ReplayTree.all, n, ht6ababaa, ht6ababab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6ababbaa := (n (n (n (n (n z [w17,w38,w55,w103,w121,w177,w205] z) [w17,w38,w55,w103,w158,w177,w222] z) [w17,w38,w55,w103,w177,w205,w222] (n (n z [w17,w38,w55,w103,w177,w222] z) [w17,w38,w55,w104,w105,w177,w222] z)) [w17,w38,w55,w104,w121,w177,w205] (n (n (n z [w17,w38,w55,w105,w121,w173,w296] z) [w17,w38,w55,w105,w121,w177,w292] z) [w17,w38,w55,w105,w121,w177,w296] (n (n z [w17,w38,w55,w105,w121,w263,w296] z) [w17,w38,w55,w105,w121,w296,w313] z))) [w17,w38,w55,w105,w128,w177,w222] (n (n (n (n z [w17,w38,w55,w105,w131,w177,w222] z) [w17,w38,w55,w105,w134,w173,w222] z) [w17,w38,w55,w105,w134,w177,w222] (n (n z [w17,w38,w55,w105,w134,w195,w222] z) [w17,w38,w55,w105,w134,w222,w238] z)) [w17,w38,w55,w105,w134,w222,w263] (n (n (n z [w17,w38,w55,w105,w144,w177,w222] z) [w17,w38,w55,w105,w156,w177,w222] z) [w17,w38,w55,w105,w158,w173,w222] (n z [w17,w38,w55,w105,w158,w177,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6ababbaa : t6ababbaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6ababbab := (n (n (n (n (n z [w17,w38,w55,w105,w158,w222,w238] z) [w17,w38,w55,w105,w158,w222,w263] z) [w17,w38,w55,w105,w161,w177,w222] (n (n z [w17,w38,w55,w105,w166,w177,w222] z) [w17,w38,w55,w105,w173,w198,w296] z)) [w17,w38,w55,w105,w173,w222,w278] (n (n (n z [w17,w38,w55,w105,w173,w222,w296] z) [w17,w38,w55,w105,w177,w198,w296] z) [w17,w38,w55,w105,w177,w222,w278] (n (n z [w17,w38,w55,w105,w177,w222,w292] z) [w17,w38,w55,w105,w177,w222,w296] z))) [w17,w38,w55,w105,w177,w222,w304] (n (n (n (n z [w17,w38,w55,w105,w177,w222,w349] z) [w17,w38,w55,w105,w177,w222,w355] z) [w17,w38,w55,w105,w177,w292,w305] (n (n z [w17,w38,w55,w105,w177,w296,w336] z) [w17,w38,w55,w105,w195,w222,w296] z)) [w17,w38,w55,w105,w198,w205,w278] (n (n (n z [w17,w38,w55,w105,w222,w238,w296] z) [w17,w38,w55,w105,w222,w263,w296] z) [w17,w38,w55,w105,w222,w296,w313] (n z [w17,w38,w55,w107,w121,w177,w296] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6ababbab : t6ababbab.all (blocked 5 t5) = true := by
  decide +kernel
def t6ababba := (n t6ababbaa [w17,w38,w55,w105,w158,w195,w222] t6ababbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6ababba : t6ababba.all (blocked 5 t5) = true := by
  simp only [t6ababba, ReplayTree.all, n, ht6ababbaa, ht6ababbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6ababbba := (n (n (n (n (n z [w17,w38,w55,w119,w158,w177,w205] z) [w17,w38,w55,w121,w128,w177,w205] z) [w17,w38,w55,w121,w131,w177,w205] (n (n z [w17,w38,w55,w121,w134,w173,w205] z) [w17,w38,w55,w121,w134,w177,w205] z)) [w17,w38,w55,w121,w134,w177,w222] (n (n (n z [w17,w38,w55,w121,w134,w177,w296] z) [w17,w38,w55,w121,w134,w195,w205] z) [w17,w38,w55,w121,w134,w205,w238] (n (n z [w17,w38,w55,w121,w134,w205,w263] z) [w17,w38,w55,w121,w134,w205,w313] z))) [w17,w38,w55,w121,w144,w177,w205] (n (n (n (n z [w17,w38,w55,w121,w149,w177,w296] z) [w17,w38,w55,w121,w156,w177,w205] z) [w17,w38,w55,w121,w158,w173,w205] (n (n z [w17,w38,w55,w121,w158,w177,w205] z) [w17,w38,w55,w121,w158,w177,w222] z)) [w17,w38,w55,w121,w158,w177,w296] (n (n (n z [w17,w38,w55,w121,w158,w195,w205] z) [w17,w38,w55,w121,w158,w205,w238] z) [w17,w38,w55,w121,w158,w205,w263] (n z [w17,w38,w55,w121,w158,w205,w313] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6ababbba : t6ababbba.all (blocked 5 t5) = true := by
  decide +kernel
def t6ababbbb := (n (n (n (n (n z [w17,w38,w55,w121,w161,w177,w205] z) [w17,w38,w55,w121,w166,w177,w205] z) [w17,w38,w55,w121,w173,w205,w278] (n (n z [w17,w38,w55,w121,w177,w205,w278] z) [w17,w38,w55,w121,w177,w280,w296] z)) [w17,w38,w55,w121,w177,w296,w313] (n (n (n z [w17,w38,w55,w121,w205,w296,w313] z) [w17,w38,w55,w121,w296,w313] z) [w17,w38,w55,w158,w177,w222,w313] (n z [w17,w38,w55,w158,w205,w222,w313] z))) [w17,w38,w55,w177,w222,w296,w313] (n (n (n (n z [w17,w38,w55,w205,w222,w296,w313] z) [w17,w38,w55,w222,w296,w313] z) [w17,w38,w56,w73,w105,w177,w222] (n (n z [w17,w38,w56,w73,w121,w177,w205] z) [w17,w38,w57,w73,w105,w177,w222] z)) [w17,w38,w57,w73,w121,w177,w205] (n (n (n z [w17,w38,w58,w73,w105,w177,w222] z) [w17,w38,w58,w73,w121,w177,w205] z) [w17,w38,w60,w73,w105,w177,w222] (n z [w17,w38,w60,w73,w121,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6ababbbb : t6ababbbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6ababbb := (n t6ababbba [w17,w38,w55,w121,w159,w177,w296] t6ababbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6ababbb : t6ababbb.all (blocked 5 t5) = true := by
  simp only [t6ababbb, ReplayTree.all, n, ht6ababbba, ht6ababbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6ababb := (n t6ababba [w17,w38,w55,w116,w121,w177,w296] t6ababbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6ababb : t6ababb.all (blocked 5 t5) = true := by
  simp only [t6ababb, ReplayTree.all, n, ht6ababba, ht6ababbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abab := (n t6ababa [w17,w38,w55,w103,w119,w177,w205] t6ababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abab : t6abab.all (blocked 5 t5) = true := by
  simp only [t6abab, ReplayTree.all, n, ht6ababa, ht6ababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aba := (n t6abaa [w17,w38,w55,w73,w121,w178,w205] t6abab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aba : t6aba.all (blocked 5 t5) = true := by
  simp only [t6aba, ReplayTree.all, n, ht6abaa, ht6abab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abbaaaa := (n (n (n (n (n z [w17,w38,w63,w69,w121,w177,w205] z) [w17,w38,w63,w73,w105,w173,w222] z) [w17,w38,w63,w73,w105,w177,w222] (n (n z [w17,w38,w63,w73,w105,w195,w222] z) [w17,w38,w63,w73,w105,w222,w238] z)) [w17,w38,w63,w73,w105,w222,w263] (n (n (n z [w17,w38,w63,w73,w105,w222,w271] z) [w17,w38,w63,w73,w121,w173,w205] z) [w17,w38,w63,w73,w121,w177,w205] (n (n z [w17,w38,w63,w73,w121,w177,w222] z) [w17,w38,w63,w73,w121,w195,w205] z))) [w17,w38,w63,w73,w121,w205,w238] (n (n (n (n z [w17,w38,w63,w73,w121,w205,w263] z) [w17,w38,w63,w73,w121,w205,w271] z) [w17,w38,w63,w73,w121,w205,w313] (n (n z [w17,w38,w63,w91,w105,w177,w222] z) [w17,w38,w63,w91,w121,w177,w205] z)) [w17,w38,w63,w105,w134,w177,w222] (n (n (n z [w17,w38,w63,w105,w158,w177,w222] z) [w17,w38,w63,w105,w166,w177,w222] z) [w17,w38,w63,w105,w177,w222,w296] (n z [w17,w38,w63,w121,w134,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbaaaa : t6abbaaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbaaab := (n (n (n (n (n z [w17,w38,w63,w121,w166,w177,w205] z) [w17,w38,w65,w73,w105,w222,w263] z) [w17,w38,w65,w73,w121,w205,w263] (n (n z [w17,w38,w65,w105,w158,w177,w222] z) [w17,w38,w65,w121,w158,w177,w205] z)) [w17,w38,w69,w105,w156,w177,w222] (n (n (n z [w17,w38,w69,w121,w156,w177,w205] z) [w17,w38,w73,w105,w121,w205,w260] z) [w17,w38,w73,w105,w156,w177,w222] (n (n z [w17,w38,w73,w105,w158,w222,w263] z) [w17,w38,w73,w105,w173,w222,w260] z))) [w17,w38,w73,w105,w177,w222,w260] (n (n (n (n z [w17,w38,w73,w105,w198,w205,w260] z) [w17,w38,w73,w105,w205,w222,w260] z) [w17,w38,w73,w105,w222,w260] (n (n z [w17,w38,w73,w105,w222,w261,w263] z) [w17,w38,w73,w105,w222,w263,w273] z)) [w17,w38,w73,w121,w156,w177,w205] (n (n (n z [w17,w38,w73,w121,w158,w205,w263] z) [w17,w38,w73,w121,w173,w205,w260] z) [w17,w38,w73,w121,w177,w205,w260] (n z [w17,w38,w73,w121,w205,w260] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbaaab : t6abbaaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbaaa := (n t6abbaaaa [w17,w38,w63,w121,w158,w177,w205] t6abbaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbaaa : t6abbaaa.all (blocked 5 t5) = true := by
  simp only [t6abbaaa, ReplayTree.all, n, ht6abbaaaa, ht6abbaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abbaaba := (n (n (n (n (n z [w17,w38,w94,w105,w156,w177,w205] z) [w17,w38,w105,w121,w156,w177,w205] z) [w17,w38,w105,w121,w158,w205,w263] (n (n z [w17,w38,w105,w156,w177,w205,w222] z) [w17,w38,w105,w156,w177,w222] z)) [w17,w38,w105,w158,w159,w177,w222] (n (n (n z [w17,w38,w105,w158,w177,w222,w263] z) [w17,w38,w105,w158,w205,w222,w263] z) [w17,w38,w105,w158,w222,w263] (n (n z [w17,w38,w121,w156,w177,w205] z) [w17,w38,w121,w158,w159,w177,w205] z))) [w17,w38,w121,w158,w169,w177,w205] (n (n (n (n z [w17,w38,w121,w158,w177,w205,w263] z) [w17,w38,w121,w158,w205,w263] z) [w17,w39,w55,w73,w121,w177,w205] (n (n z [w17,w40,w55,w73,w105,w177,w222] z) [w17,w40,w55,w73,w121,w177,w205] z)) [w17,w41,w55,w73,w105,w177,w222] (n (n (n z [w17,w42,w55,w73,w105,w177,w222] z) [w17,w42,w55,w73,w121,w177,w205] z) [w17,w45,w55,w73,w105,w205,w238] (n z [w17,w45,w55,w105,w134,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbaaba : t6abbaaba.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbaabb := (n (n (n (n (n z [w17,w46,w55,w73,w105,w177,w222] z) [w17,w46,w55,w73,w121,w177,w205] z) [w17,w47,w55,w73,w105,w222,w238] (n (n z [w17,w47,w55,w73,w121,w205,w238] z) [w17,w47,w55,w105,w134,w177,w222] z)) [w17,w47,w55,w121,w134,w177,w205] (n (n (n z [w17,w47,w58,w73,w105,w177,w205] z) [w17,w50,w55,w73,w105,w222,w238] z) [w17,w50,w55,w73,w121,w205,w238] (n (n z [w17,w50,w55,w105,w134,w177,w222] z) [w17,w50,w55,w121,w134,w177,w205] z))) [w17,w51,w55,w73,w105,w177,w222] (n (n (n (n z [w17,w51,w55,w73,w121,w177,w205] z) [w17,w53,w55,w73,w105,w177,w222] z) [w17,w53,w55,w73,w121,w177,w205] (n (n z [w17,w55,w59,w73,w105,w222,w238] z) [w17,w55,w59,w73,w121,w205,w238] z)) [w17,w55,w59,w105,w134,w177,w222] (n (n (n z [w17,w55,w59,w121,w134,w177,w205] z) [w17,w55,w63,w73,w105,w222,w238] z) [w17,w55,w63,w121,w134,w177,w205] (n z [w17,w55,w65,w73,w105,w222,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbaabb : t6abbaabb.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbaab := (n t6abbaaba [w17,w45,w59,w73,w105,w177,w205] t6abbaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbaab : t6abbaab.all (blocked 5 t5) = true := by
  simp only [t6abbaab, ReplayTree.all, n, ht6abbaaba, ht6abbaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abbaa := (n t6abbaaa [w17,w38,w73,w121,w205,w261,w263] t6abbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbaa : t6abbaa.all (blocked 5 t5) = true := by
  simp only [t6abbaa, ReplayTree.all, n, ht6abbaaa, ht6abbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abbabaa := (n (n (n (n (n z [w17,w55,w65,w105,w134,w177,w222] z) [w17,w55,w65,w121,w134,w177,w205] z) [w17,w55,w69,w73,w105,w222,w238] (n (n z [w17,w55,w69,w94,w105,w205,w238] z) [w17,w55,w69,w105,w131,w177,w222] z)) [w17,w55,w69,w105,w177,w222,w238] (n (n (n z [w17,w55,w69,w105,w205,w222,w238] z) [w17,w55,w69,w105,w222,w238] z) [w17,w55,w69,w121,w131,w177,w205] (n (n z [w17,w55,w69,w121,w134,w177,w205] z) [w17,w55,w73,w91,w105,w222,w238] z))) [w17,w55,w73,w94,w105,w205,w238] (n (n (n (n z [w17,w55,w73,w96,w105,w222,w238] z) [w17,w55,w73,w96,w121,w205,w238] z) [w17,w55,w73,w105,w107,w222,w238] (n (n z [w17,w55,w73,w105,w116,w222,w238] z) [w17,w55,w73,w105,w121,w205,w234] z)) [w17,w55,w73,w105,w121,w222,w238] (n (n (n z [w17,w55,w73,w105,w131,w177,w222] z) [w17,w55,w73,w105,w134,w222,w238] z) [w17,w55,w73,w105,w149,w222,w238] (n z [w17,w55,w73,w105,w158,w222,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbabaa : t6abbabaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbabab := (n (n (n (n (n z [w17,w55,w73,w105,w173,w222,w234] z) [w17,w55,w73,w105,w173,w222,w238] z) [w17,w55,w73,w105,w177,w222,w234] (n (n z [w17,w55,w73,w105,w177,w222,w238] z) [w17,w55,w73,w105,w182,w222,w238] z)) [w17,w55,w73,w105,w195,w222,w238] (n (n (n z [w17,w55,w73,w105,w198,w205,w234] z) [w17,w55,w73,w105,w198,w205,w238] z) [w17,w55,w73,w105,w201,w222,w238] (n (n z [w17,w55,w73,w105,w205,w222,w234] z) [w17,w55,w73,w105,w205,w222,w238] z))) [w17,w55,w73,w105,w210,w222,w238] (n (n (n (n z [w17,w55,w73,w105,w215,w222,w238] z) [w17,w55,w73,w105,w222,w222,w238] z) [w17,w55,w73,w105,w222,w223,w238] (n (n z [w17,w55,w73,w105,w222,w224,w238] z) [w17,w55,w73,w105,w222,w234] z)) [w17,w55,w73,w105,w222,w238] (n (n (n z [w17,w55,w73,w105,w222,w238,w238] z) [w17,w55,w73,w105,w222,w238,w246] z) [w17,w55,w73,w105,w222,w238,w248] (n z [w17,w55,w73,w105,w222,w238,w251] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbabab : t6abbabab.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbaba := (n t6abbabaa [w17,w55,w73,w105,w159,w222,w238] t6abbabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbaba : t6abbaba.all (blocked 5 t5) = true := by
  simp only [t6abbaba, ReplayTree.all, n, ht6abbabaa, ht6abbabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abbabba := (n (n (n (n (n z [w17,w55,w73,w105,w222,w238,w256] z) [w17,w55,w73,w105,w222,w238,w258] z) [w17,w55,w73,w105,w222,w238,w261] (n (n z [w17,w55,w73,w105,w222,w238,w263] z) [w17,w55,w73,w105,w222,w238,w265] z)) [w17,w55,w73,w105,w222,w238,w273] (n (n (n z [w17,w55,w73,w105,w222,w238,w280] z) [w17,w55,w73,w105,w222,w238,w296] z) [w17,w55,w73,w105,w222,w238,w307] (n (n z [w17,w55,w73,w105,w222,w238,w313] z) [w17,w55,w73,w105,w222,w238,w329] z))) [w17,w55,w73,w105,w222,w238,w336] (n (n (n (n z [w17,w55,w73,w105,w222,w238,w340] z) [w17,w55,w73,w105,w222,w238,w352] z) [w17,w55,w73,w121,w131,w177,w205] (n (n z [w17,w55,w73,w121,w134,w173,w205] z) [w17,w55,w73,w121,w134,w177,w205] z)) [w17,w55,w73,w121,w134,w177,w222] (n (n (n z [w17,w55,w73,w121,w134,w177,w296] z) [w17,w55,w73,w121,w134,w195,w205] z) [w17,w55,w73,w121,w134,w205,w238] (n z [w17,w55,w73,w121,w134,w205,w263] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbabba : t6abbabba.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbabbb := (n (n (n (n (n z [w17,w55,w73,w121,w173,w205,w234] z) [w17,w55,w73,w121,w177,w205,w234] z) [w17,w55,w73,w121,w177,w222,w238] (n (n z [w17,w55,w73,w121,w205,w222,w238] z) [w17,w55,w73,w121,w205,w234] z)) [w17,w55,w73,w121,w205,w238,w251] (n (n (n z [w17,w55,w73,w121,w222,w238] z) [w17,w55,w73,w177,w222,w238,w313] z) [w17,w55,w73,w205,w222,w238,w313] (n z [w17,w55,w73,w222,w238,w313] z))) [w17,w55,w78,w121,w134,w177,w205] (n (n (n (n z [w17,w55,w91,w105,w177,w222,w238] z) [w17,w55,w91,w105,w205,w222,w238] z) [w17,w55,w91,w105,w222,w238] (n (n z [w17,w55,w91,w121,w134,w177,w205] z) [w17,w55,w94,w105,w131,w177,w205] z)) [w17,w55,w94,w105,w134,w177,w205] (n (n (n z [w17,w55,w96,w121,w134,w177,w205] z) [w17,w55,w105,w121,w131,w177,w205] z) [w17,w55,w105,w121,w134,w173,w205] (n z [w17,w55,w105,w121,w134,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbabbb : t6abbabbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbabb := (n t6abbabba [w17,w55,w73,w121,w134,w205,w313] t6abbabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbabb : t6abbabb.all (blocked 5 t5) = true := by
  simp only [t6abbabb, ReplayTree.all, n, ht6abbabba, ht6abbabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abbab := (n t6abbaba [w17,w55,w73,w105,w222,w238,w253] t6abbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbab : t6abbab.all (blocked 5 t5) = true := by
  simp only [t6abbab, ReplayTree.all, n, ht6abbaba, ht6abbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abba := (n t6abbaa [w17,w55,w65,w73,w121,w205,w238] t6abbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abba : t6abba.all (blocked 5 t5) = true := by
  simp only [t6abba, ReplayTree.all, n, ht6abbaa, ht6abbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abbbaaa := (n (n (n (n (n z [w17,w55,w105,w121,w134,w177,w296] z) [w17,w55,w105,w121,w134,w195,w205] z) [w17,w55,w105,w121,w134,w205,w238] (n (n z [w17,w55,w105,w121,w134,w205,w263] z) [w17,w55,w105,w121,w134,w205,w313] z)) [w17,w55,w105,w131,w177,w205,w222] (n (n (n z [w17,w55,w105,w131,w177,w222] z) [w17,w55,w105,w134,w149,w177,w222] z) [w17,w55,w105,w134,w173,w198,w205] (n (n z [w17,w55,w105,w134,w177,w198,w205] z) [w17,w55,w105,w134,w177,w201,w222] z))) [w17,w55,w105,w134,w177,w222,w238] (n (n (n (n z [w17,w55,w105,w134,w205,w222,w238] z) [w17,w55,w105,w134,w222,w238] z) [w17,w55,w105,w158,w177,w222,w238] (n (n z [w17,w55,w105,w158,w205,w222,w238] z) [w17,w55,w105,w158,w222,w238] z)) [w17,w55,w105,w177,w222,w238,w296] (n (n (n z [w17,w55,w105,w205,w222,w238,w296] z) [w17,w55,w105,w222,w238,w296] z) [w17,w55,w107,w121,w134,w177,w205] (n z [w17,w55,w116,w121,w134,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbbaaa : t6abbbaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbbaab := (n (n (n (n (n z [w17,w55,w121,w122,w134,w177,w205] z) [w17,w55,w121,w123,w134,w177,w205] z) [w17,w55,w121,w131,w177,w205] (n (n z [w17,w55,w121,w134,w134,w177,w205] z) [w17,w55,w121,w134,w140,w177,w205] z)) [w17,w55,w121,w134,w144,w177,w205] (n (n (n z [w17,w55,w121,w134,w149,w177,w205] z) [w17,w55,w121,w134,w150,w177,w205] z) [w17,w55,w121,w134,w154,w177,w205] (n (n z [w17,w55,w121,w134,w155,w177,w205] z) [w17,w55,w121,w134,w158,w177,w205] z))) [w17,w55,w121,w134,w159,w177,w205] (n (n (n (n z [w17,w55,w121,w134,w161,w177,w205] z) [w17,w55,w121,w134,w169,w177,w205] z) [w17,w55,w121,w134,w173,w177,w205] (n (n z [w17,w55,w121,w134,w173,w205] z) [w17,w55,w121,w134,w177,w195,w205] z)) [w17,w55,w121,w134,w177,w201,w205] (n (n (n z [w17,w55,w121,w134,w177,w205] z) [w17,w55,w121,w134,w177,w205,w210] z) [w17,w55,w121,w134,w177,w205,w215] (n z [w17,w55,w121,w134,w177,w205,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbbaab : t6abbbaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbbaa := (n t6abbbaaa [w17,w55,w121,w121,w134,w177,w205] t6abbbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbbaa : t6abbbaa.all (blocked 5 t5) = true := by
  simp only [t6abbbaa, ReplayTree.all, n, ht6abbbaaa, ht6abbbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abbbaba := (n (n (n (n (n z [w17,w55,w121,w134,w177,w205,w251] z) [w17,w55,w121,w134,w177,w205,w261] z) [w17,w55,w121,w134,w177,w205,w263] (n (n z [w17,w55,w121,w134,w177,w205,w280] z) [w17,w55,w121,w134,w177,w205,w296] z)) [w17,w55,w121,w134,w177,w205,w313] (n (n (n z [w17,w55,w121,w134,w177,w205,w324] z) [w17,w55,w121,w134,w177,w205,w329] z) [w17,w55,w121,w134,w177,w205,w336] (n (n z [w17,w55,w121,w134,w177,w205,w340] z) [w17,w55,w121,w134,w177,w205,w349] z))) [w17,w55,w121,w134,w177,w222] (n (n (n (n z [w17,w55,w121,w134,w177,w296] z) [w17,w55,w121,w134,w195,w205] z) [w17,w55,w121,w134,w205,w238] (n (n z [w17,w55,w121,w134,w205,w263] z) [w17,w55,w121,w134,w205,w313] z)) [w18,w23,w38,w55,w73,w205,w313] (n (n (n z [w18,w23,w38,w55,w105,w177,w296] z) [w18,w23,w55,w73,w105,w205,w238] z) [w18,w23,w55,w105,w134,w177,w205] (n z [w18,w38,w55,w73,w121,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbbaba : t6abbbaba.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbbabb := (n (n (n (n (n z [w19,w23,w38,w55,w105,w177,w296] z) [w19,w23,w55,w73,w105,w205,w238] z) [w19,w23,w55,w105,w134,w177,w205] (n (n z [w19,w38,w55,w73,w105,w177,w222] z) [w19,w38,w55,w73,w121,w177,w205] z)) [w20,w23,w38,w55,w73,w205,w313] (n (n (n z [w20,w23,w38,w55,w105,w177,w296] z) [w20,w23,w55,w73,w105,w205,w238] z) [w20,w23,w55,w105,w134,w177,w205] (n z [w20,w38,w55,w73,w105,w177,w222] z))) [w21,w23,w38,w55,w73,w205,w313] (n (n (n (n z [w21,w23,w38,w55,w105,w177,w296] z) [w21,w23,w55,w73,w105,w205,w238] z) [w21,w23,w55,w105,w134,w177,w205] (n (n z [w21,w38,w55,w73,w105,w177,w222] z) [w21,w38,w55,w73,w121,w177,w205] z)) [w22,w23,w38,w55,w73,w205,w313] (n (n (n z [w22,w23,w38,w55,w105,w177,w296] z) [w22,w23,w55,w73,w105,w205,w238] z) [w22,w23,w55,w105,w134,w177,w205] (n z [w22,w36,w55,w73,w105,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbbabb : t6abbbabb.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbbab := (n t6abbbaba [w19,w23,w38,w55,w73,w205,w313] t6abbbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbbab : t6abbbab.all (blocked 5 t5) = true := by
  simp only [t6abbbab, ReplayTree.all, n, ht6abbbaba, ht6abbbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abbba := (n t6abbbaa [w17,w55,w121,w134,w177,w205,w238] t6abbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbba : t6abbba.all (blocked 5 t5) = true := by
  simp only [t6abbba, ReplayTree.all, n, ht6abbbaa, ht6abbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abbbbaa := (n (n (n (n (n z [w22,w38,w50,w55,w105,w177,w296] z) [w22,w38,w55,w69,w105,w177,w205] z) [w22,w38,w55,w73,w105,w173,w205] (n (n z [w22,w38,w55,w73,w105,w177,w205] z) [w22,w38,w55,w73,w105,w177,w221] z)) [w22,w38,w55,w73,w105,w177,w222] (n (n (n z [w22,w38,w55,w73,w105,w177,w296] z) [w22,w38,w55,w73,w105,w195,w205] z) [w22,w38,w55,w73,w105,w200,w205] (n (n z [w22,w38,w55,w73,w105,w205,w238] z) [w22,w38,w55,w73,w105,w205,w248] z))) [w22,w38,w55,w73,w105,w205,w263] (n (n (n (n z [w22,w38,w55,w73,w105,w205,w313] z) [w22,w38,w55,w73,w120,w177,w205] z) [w22,w38,w55,w73,w121,w177,w205] (n (n z [w22,w38,w55,w73,w177,w205,w313] z) [w22,w38,w55,w73,w205,w313] z)) [w22,w38,w55,w91,w105,w177,w205] (n (n (n z [w22,w38,w55,w95,w105,w177,w205] z) [w22,w38,w55,w105,w134,w177,w205] z) [w22,w38,w55,w105,w144,w177,w205] (n z [w22,w38,w55,w105,w158,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbbbaa : t6abbbbaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbbbab := (n (n (n (n (n z [w22,w38,w55,w105,w177,w296] z) [w22,w38,w63,w73,w105,w177,w205] z) [w22,w38,w64,w73,w105,w177,w205] (n (n z [w22,w46,w55,w73,w105,w177,w205] z) [w22,w47,w55,w73,w105,w177,w205] z)) [w22,w50,w55,w73,w105,w205,w238] (n (n (n z [w22,w50,w55,w105,w134,w177,w205] z) [w22,w55,w73,w105,w134,w177,w205] z) [w22,w55,w73,w105,w149,w177,w205] (n (n z [w22,w55,w73,w105,w177,w205,w238] z) [w22,w55,w73,w105,w177,w205,w251] z))) [w22,w55,w73,w105,w205,w238] (n (n (n (n z [w22,w55,w73,w105,w205,w238,w248] z) [w22,w55,w105,w134,w144,w177,w205] z) [w22,w55,w105,w134,w177,w205] (n (n z [w23,w26,w38,w55,w73,w205,w313] z) [w23,w26,w38,w55,w105,w177,w296] z)) [w23,w26,w55,w73,w105,w205,w238] (n (n (n z [w23,w26,w55,w105,w134,w177,w205] z) [w23,w27,w55,w91,w105,w205,w238] z) [w23,w27,w55,w105,w134,w195,w205] (n z [w23,w28,w38,w55,w91,w105,w173] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbbbab : t6abbbbab.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbbba := (n t6abbbbaa [w22,w38,w55,w105,w177,w205,w296] t6abbbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbbba : t6abbbba.all (blocked 5 t5) = true := by
  simp only [t6abbbba, ReplayTree.all, n, ht6abbbbaa, ht6abbbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abbbbba := (n (n (n (n (n z [w23,w28,w38,w63,w105,w177,w296] z) [w23,w28,w38,w91,w105,w177,w261] z) [w23,w28,w55,w91,w105,w205,w238] (n (n z [w23,w28,w55,w105,w134,w195,w205] z) [w23,w30,w38,w55,w73,w205,w313] z)) [w23,w30,w38,w55,w105,w177,w296] (n (n (n z [w23,w30,w55,w73,w105,w205,w238] z) [w23,w30,w55,w105,w134,w177,w205] z) [w23,w32,w38,w55,w69,w195,w205] (n (n z [w23,w32,w38,w63,w69,w177,w205] z) [w23,w32,w38,w63,w73,w205,w313] z))) [w23,w32,w38,w73,w159,w195,w205] (n (n (n (n z [w23,w32,w55,w91,w105,w205,w238] z) [w23,w32,w55,w105,w134,w195,w205] z) [w23,w34,w38,w55,w73,w205,w313] (n (n z [w23,w34,w38,w55,w105,w177,w296] z) [w23,w34,w55,w73,w105,w205,w238] z)) [w23,w34,w55,w105,w134,w177,w205] (n (n (n z [w23,w36,w50,w55,w73,w205,w313] z) [w23,w36,w50,w55,w105,w177,w296] z) [w23,w36,w55,w73,w105,w205,w248] (n z [w23,w36,w55,w91,w105,w205,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbbbba : t6abbbbba.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbbbbb := (n (n (n (n (n z [w23,w36,w55,w105,w144,w177,w205] z) [w23,w36,w59,w73,w105,w195,w205] z) [w23,w36,w59,w91,w105,w177,w205] (n (n z [w23,w36,w63,w73,w105,w205,w238] z) [w23,w36,w63,w105,w134,w177,w205] z)) [w23,w36,w68,w73,w105,w177,w205] (n (n (n z [w23,w37,w55,w73,w105,w195,w205] z) [w23,w37,w55,w91,w105,w177,w205] z) [w23,w37,w63,w73,w105,w177,w205] (n z [w23,w38,w43,w55,w73,w205,w313] z))) [w23,w38,w43,w55,w105,w177,w296] (n (n (n (n z [w23,w38,w46,w55,w73,w205,w313] z) [w23,w38,w46,w55,w105,w177,w296] z) [w23,w38,w50,w55,w69,w205,w313] (n (n z [w23,w38,w50,w55,w73,w105,w204] z) [w23,w38,w50,w55,w73,w205,w309] z)) [w23,w38,w50,w55,w73,w205,w313] (n (n (n z [w23,w38,w50,w55,w73,w296,w313] z) [w23,w38,w50,w55,w103,w177,w205] z) [w23,w38,w50,w55,w105,w173,w296] (n z [w23,w38,w50,w55,w105,w177,w292] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbbbbb : t6abbbbbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbbbb := (n t6abbbbba [w23,w36,w55,w105,w134,w195,w205] t6abbbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbbbb : t6abbbbb.all (blocked 5 t5) = true := by
  simp only [t6abbbbb, ReplayTree.all, n, ht6abbbbba, ht6abbbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abbbb := (n t6abbbba [w23,w28,w38,w63,w73,w105,w173] t6abbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbbb : t6abbbb.all (blocked 5 t5) = true := by
  simp only [t6abbbb, ReplayTree.all, n, ht6abbbba, ht6abbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abbb := (n t6abbba [w22,w38,w50,w55,w73,w205,w313] t6abbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbb : t6abbb.all (blocked 5 t5) = true := by
  simp only [t6abbb, ReplayTree.all, n, ht6abbba, ht6abbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abb := (n t6abba [w17,w55,w105,w121,w134,w177,w222] t6abbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abb : t6abb.all (blocked 5 t5) = true := by
  simp only [t6abb, ReplayTree.all, n, ht6abba, ht6abbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6ab := (n t6aba [w17,w38,w63,w69,w105,w177,w222] t6abb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6ab : t6ab.all (blocked 5 t5) = true := by
  simp only [t6ab, ReplayTree.all, n, ht6aba, ht6abb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6a := (n t6aa [w17,w23,w55,w121,w134,w205,w238] t6ab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6a : t6a.all (blocked 5 t5) = true := by
  simp only [t6a, ReplayTree.all, n, ht6aa, ht6ab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baaaaaa := (n (n (n (n (n z [w23,w38,w50,w55,w105,w263,w296] z) [w23,w38,w50,w55,w105,w296,w313] z) [w23,w38,w50,w55,w158,w205,w313] (n (n z [w23,w38,w50,w55,w177,w296,w313] z) [w23,w38,w50,w55,w205,w296,w313] z)) [w23,w38,w50,w55,w296,w313] (n (n (n z [w23,w38,w50,w73,w105,w205,w260] z) [w23,w38,w50,w105,w156,w177,w205] z) [w23,w38,w50,w105,w158,w205,w263] (n (n z [w23,w38,w55,w60,w73,w205,w313] z) [w23,w38,w55,w60,w105,w177,w296] z))) [w23,w38,w55,w63,w69,w205,w313] (n (n (n (n z [w23,w38,w55,w63,w73,w105,w204] z) [w23,w38,w55,w63,w73,w205,w309] z) [w23,w38,w55,w63,w73,w205,w313] (n (n z [w23,w38,w55,w63,w73,w296,w313] z) [w23,w38,w55,w63,w103,w177,w205] z)) [w23,w38,w55,w63,w105,w173,w296] (n (n (n z [w23,w38,w55,w63,w105,w177,w292] z) [w23,w38,w55,w63,w105,w177,w296] z) [w23,w38,w55,w63,w105,w263,w296] (n z [w23,w38,w55,w63,w105,w296,w313] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaaaaa : t6baaaaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6baaaaab := (n (n (n (n (n z [w23,w38,w55,w63,w177,w296,w313] z) [w23,w38,w55,w63,w205,w296,w313] z) [w23,w38,w55,w63,w296,w313] (n (n z [w23,w38,w55,w68,w73,w205,w313] z) [w23,w38,w55,w68,w105,w177,w296] z)) [w23,w38,w55,w69,w87,w205,w313] (n (n (n z [w23,w38,w55,w69,w91,w205,w313] z) [w23,w38,w55,w69,w105,w189,w205] z) [w23,w38,w55,w69,w105,w192,w205] (n (n z [w23,w38,w55,w69,w105,w195,w205] z) [w23,w38,w55,w69,w105,w195,w222] z))) [w23,w38,w55,w69,w105,w195,w292] (n (n (n (n z [w23,w38,w55,w69,w105,w205,w248] z) [w23,w38,w55,w69,w105,w205,w271] z) [w23,w38,w55,w69,w105,w205,w288] (n (n z [w23,w38,w55,w69,w107,w195,w205] z) [w23,w38,w55,w69,w121,w195,w205] z)) [w23,w38,w55,w69,w149,w195,w205] (n (n (n z [w23,w38,w55,w69,w195,w205,w313] z) [w23,w38,w55,w69,w195,w205,w329] z) [w23,w38,w55,w70,w105,w195,w205] (n z [w23,w38,w55,w71,w105,w195,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaaaab : t6baaaaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6baaaaa := (n t6baaaaaa [w23,w38,w55,w63,w158,w205,w313] t6baaaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaaaa : t6baaaaa.all (blocked 5 t5) = true := by
  simp only [t6baaaaa, ReplayTree.all, n, ht6baaaaaa, ht6baaaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baaaaba := (n (n (n (n (n z [w23,w38,w55,w73,w84,w205,w313] z) [w23,w38,w55,w73,w87,w205,w313] z) [w23,w38,w55,w73,w91,w105,w204] (n (n z [w23,w38,w55,w73,w91,w205,w309] z) [w23,w38,w55,w73,w91,w205,w313] z)) [w23,w38,w55,w73,w91,w296,w313] (n (n (n z [w23,w38,w55,w73,w103,w195,w205] z) [w23,w38,w55,w73,w105,w184,w205] z) [w23,w38,w55,w73,w105,w184,w222] (n (n z [w23,w38,w55,w73,w105,w189,w205] z) [w23,w38,w55,w73,w105,w189,w222] z))) [w23,w38,w55,w73,w105,w189,w251] (n (n (n (n z [w23,w38,w55,w73,w105,w189,w329] z) [w23,w38,w55,w73,w105,w190,w205] z) [w23,w38,w55,w73,w105,w191,w205] (n (n z [w23,w38,w55,w73,w105,w192,w205] z) [w23,w38,w55,w73,w105,w192,w213] z)) [w23,w38,w55,w73,w105,w192,w222] (n (n (n z [w23,w38,w55,w73,w105,w192,w296] z) [w23,w38,w55,w73,w105,w193,w205] z) [w23,w38,w55,w73,w105,w194,w205] (n z [w23,w38,w55,w73,w105,w195,w204] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaaaba : t6baaaaba.all (blocked 5 t5) = true := by
  decide +kernel
def t6baaaabb := (n (n (n (n (n z [w23,w38,w55,w73,w105,w195,w206] z) [w23,w38,w55,w73,w105,w195,w207] z) [w23,w38,w55,w73,w105,w195,w211] (n (n z [w23,w38,w55,w73,w105,w195,w213] z) [w23,w38,w55,w73,w105,w195,w222] z)) [w23,w38,w55,w73,w105,w195,w229] (n (n (n z [w23,w38,w55,w73,w105,w195,w249] z) [w23,w38,w55,w73,w105,w195,w292] z) [w23,w38,w55,w73,w105,w196,w205] (n (n z [w23,w38,w55,w73,w105,w200,w205] z) [w23,w38,w55,w73,w105,w202,w205] z))) [w23,w38,w55,w73,w105,w204,w214] (n (n (n (n z [w23,w38,w55,w73,w105,w204,w271] z) [w23,w38,w55,w73,w105,w205,w214] z) [w23,w38,w55,w73,w105,w205,w217] (n (n z [w23,w38,w55,w73,w105,w205,w228] z) [w23,w38,w55,w73,w105,w205,w240] z)) [w23,w38,w55,w73,w105,w205,w244] (n (n (n z [w23,w38,w55,w73,w105,w205,w245] z) [w23,w38,w55,w73,w105,w205,w248] z) [w23,w38,w55,w73,w105,w205,w268] (n z [w23,w38,w55,w73,w105,w205,w270] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaaabb : t6baaaabb.all (blocked 5 t5) = true := by
  decide +kernel
def t6baaaab := (n t6baaaaba [w23,w38,w55,w73,w105,w195,w205] t6baaaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaaab : t6baaaab.all (blocked 5 t5) = true := by
  simp only [t6baaaab, ReplayTree.all, n, ht6baaaaba, ht6baaaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baaaa := (n t6baaaaa [w23,w38,w55,w72,w105,w195,w205] t6baaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaaa : t6baaaa.all (blocked 5 t5) = true := by
  simp only [t6baaaa, ReplayTree.all, n, ht6baaaaa, ht6baaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baaabaa := (n (n (n (n (n z [w23,w38,w55,w73,w105,w205,w276] z) [w23,w38,w55,w73,w105,w205,w288] z) [w23,w38,w55,w73,w105,w222,w248] (n (n z [w23,w38,w55,w73,w105,w222,w271] z) [w23,w38,w55,w73,w106,w195,w205] z)) [w23,w38,w55,w73,w108,w195,w205] (n (n (n z [w23,w38,w55,w73,w109,w195,w205] z) [w23,w38,w55,w73,w110,w195,w205] z) [w23,w38,w55,w73,w113,w177,w213] (n (n z [w23,w38,w55,w73,w113,w192,w205] z) [w23,w38,w55,w73,w113,w195,w205] z))) [w23,w38,w55,w73,w121,w189,w205] (n (n (n (n z [w23,w38,w55,w73,w121,w192,w205] z) [w23,w38,w55,w73,w121,w195,w205] z) [w23,w38,w55,w73,w121,w195,w222] (n (n z [w23,w38,w55,w73,w121,w205,w248] z) [w23,w38,w55,w73,w121,w205,w271] z)) [w23,w38,w55,w73,w125,w195,w205] (n (n (n z [w23,w38,w55,w73,w144,w205,w313] z) [w23,w38,w55,w73,w146,w195,w205] z) [w23,w38,w55,w73,w166,w205,w313] (n z [w23,w38,w55,w73,w189,w205,w309] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaabaa : t6baaabaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6baaabab := (n (n (n (n (n z [w23,w38,w55,w73,w192,w205,w313] z) [w23,w38,w55,w73,w192,w205,w319] z) [w23,w38,w55,w73,w195,w205,w309] (n (n z [w23,w38,w55,w73,w195,w205,w313] z) [w23,w38,w55,w73,w195,w205,w324] z)) [w23,w38,w55,w73,w195,w222,w313] (n (n (n z [w23,w38,w55,w73,w195,w296,w313] z) [w23,w38,w55,w73,w205,w248,w313] z) [w23,w38,w55,w73,w205,w271,w313] (n (n z [w23,w38,w55,w73,w205,w289,w313] z) [w23,w38,w55,w74,w105,w195,w205] z))) [w23,w38,w55,w75,w105,w195,w205] (n (n (n (n z [w23,w38,w55,w76,w105,w195,w205] z) [w23,w38,w55,w77,w105,w195,w205] z) [w23,w38,w55,w79,w105,w195,w205] (n (n z [w23,w38,w55,w80,w105,w177,w205] z) [w23,w38,w55,w80,w121,w177,w205] z)) [w23,w38,w55,w84,w105,w173,w205] (n (n (n z [w23,w38,w55,w84,w105,w177,w205] z) [w23,w38,w55,w84,w105,w177,w213] z) [w23,w38,w55,w84,w105,w177,w222] (n z [w23,w38,w55,w84,w105,w177,w296] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaabab : t6baaabab.all (blocked 5 t5) = true := by
  decide +kernel
def t6baaaba := (n t6baaabaa [w23,w38,w55,w73,w189,w205,w313] t6baaabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaaba : t6baaaba.all (blocked 5 t5) = true := by
  simp only [t6baaaba, ReplayTree.all, n, ht6baaabaa, ht6baaabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baaabba := (n (n (n (n (n z [w23,w38,w55,w84,w105,w192,w205] z) [w23,w38,w55,w84,w105,w195,w205] z) [w23,w38,w55,w84,w105,w205,w238] (n (n z [w23,w38,w55,w84,w105,w205,w263] z) [w23,w38,w55,w84,w105,w205,w313] z)) [w23,w38,w55,w84,w113,w177,w205] (n (n (n z [w23,w38,w55,w84,w121,w177,w205] z) [w23,w38,w55,w84,w177,w205,w313] z) [w23,w38,w55,w84,w205,w313] (n (n z [w23,w38,w55,w85,w105,w177,w205] z) [w23,w38,w55,w87,w105,w173,w205] z))) [w23,w38,w55,w87,w105,w177,w205] (n (n (n (n z [w23,w38,w55,w87,w105,w177,w222] z) [w23,w38,w55,w87,w105,w177,w292] z) [w23,w38,w55,w87,w105,w177,w296] (n (n z [w23,w38,w55,w87,w105,w195,w205] z) [w23,w38,w55,w87,w105,w205,w238] z)) [w23,w38,w55,w87,w105,w205,w263] (n (n (n z [w23,w38,w55,w87,w105,w205,w279] z) [w23,w38,w55,w87,w105,w205,w288] z) [w23,w38,w55,w87,w105,w205,w313] (n z [w23,w38,w55,w87,w121,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaabba : t6baaabba.all (blocked 5 t5) = true := by
  decide +kernel
def t6baaabbb := (n (n (n (n (n z [w23,w38,w55,w87,w177,w205,w329] z) [w23,w38,w55,w88,w105,w177,w205] z) [w23,w38,w55,w89,w105,w177,w205] (n (n z [w23,w38,w55,w90,w105,w177,w205] z) [w23,w38,w55,w91,w96,w205,w313] z)) [w23,w38,w55,w91,w103,w177,w205] (n (n (n z [w23,w38,w55,w91,w105,w173,w205] z) [w23,w38,w55,w91,w105,w173,w210] z) [w23,w38,w55,w91,w105,w173,w222] (n z [w23,w38,w55,w91,w105,w173,w251] z))) [w23,w38,w55,w91,w105,w173,w296] (n (n (n (n z [w23,w38,w55,w91,w105,w173,w329] z) [w23,w38,w55,w91,w105,w174,w205] z) [w23,w38,w55,w91,w105,w175,w205] (n (n z [w23,w38,w55,w91,w105,w176,w205] z) [w23,w38,w55,w91,w105,w177,w204] z)) [w23,w38,w55,w91,w105,w177,w205] (n (n (n z [w23,w38,w55,w91,w105,w177,w206] z) [w23,w38,w55,w91,w105,w177,w207] z) [w23,w38,w55,w91,w105,w177,w208] (n z [w23,w38,w55,w91,w105,w177,w211] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaabbb : t6baaabbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6baaabb := (n t6baaabba [w23,w38,w55,w87,w149,w177,w205] t6baaabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaabb : t6baaabb.all (blocked 5 t5) = true := by
  simp only [t6baaabb, ReplayTree.all, n, ht6baaabba, ht6baaabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baaab := (n t6baaaba [w23,w38,w55,w84,w105,w177,w302] t6baaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaab : t6baaab.all (blocked 5 t5) = true := by
  simp only [t6baaab, ReplayTree.all, n, ht6baaaba, ht6baaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baaa := (n t6baaaa [w23,w38,w55,w73,w105,w205,w271] t6baaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaa : t6baaa.all (blocked 5 t5) = true := by
  simp only [t6baaa, ReplayTree.all, n, ht6baaaa, ht6baaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baabaaa := (n (n (n (n (n z [w23,w38,w55,w91,w105,w177,w222] z) [w23,w38,w55,w91,w105,w177,w229] z) [w23,w38,w55,w91,w105,w177,w249] (n (n z [w23,w38,w55,w91,w105,w177,w292] z) [w23,w38,w55,w91,w105,w177,w296] z)) [w23,w38,w55,w91,w105,w177,w307] (n (n (n z [w23,w38,w55,w91,w105,w178,w205] z) [w23,w38,w55,w91,w105,w179,w205] z) [w23,w38,w55,w91,w105,w180,w205] (n (n z [w23,w38,w55,w91,w105,w181,w205] z) [w23,w38,w55,w91,w105,w183,w205] z))) [w23,w38,w55,w91,w105,w189,w205] (n (n (n (n z [w23,w38,w55,w91,w105,w192,w205] z) [w23,w38,w55,w91,w105,w195,w205] z) [w23,w38,w55,w91,w105,w195,w222] (n (n z [w23,w38,w55,w91,w105,w204] z) [w23,w38,w55,w91,w105,w204,w205] z)) [w23,w38,w55,w91,w105,w204,w263] (n (n (n z [w23,w38,w55,w91,w105,w205,w209] z) [w23,w38,w55,w91,w105,w205,w226] z) [w23,w38,w55,w91,w105,w205,w232] (n z [w23,w38,w55,w91,w105,w205,w234] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baabaaa : t6baabaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6baabaab := (n (n (n (n (n z [w23,w38,w55,w91,w105,w205,w248] z) [w23,w38,w55,w91,w105,w205,w260] z) [w23,w38,w55,w91,w105,w205,w263] (n (n z [w23,w38,w55,w91,w105,w205,w265] z) [w23,w38,w55,w91,w105,w205,w271] z)) [w23,w38,w55,w91,w105,w205,w279] (n (n (n z [w23,w38,w55,w91,w105,w205,w309] z) [w23,w38,w55,w91,w105,w205,w313] z) [w23,w38,w55,w91,w105,w205,w321] (n (n z [w23,w38,w55,w91,w105,w205,w352] z) [w23,w38,w55,w91,w105,w205,w357] z))) [w23,w38,w55,w91,w105,w222,w238] (n (n (n (n z [w23,w38,w55,w91,w105,w222,w263] z) [w23,w38,w55,w91,w105,w263,w296] z) [w23,w38,w55,w91,w105,w296,w313] (n (n z [w23,w38,w55,w91,w106,w177,w205] z) [w23,w38,w55,w91,w107,w205,w313] z)) [w23,w38,w55,w91,w108,w177,w205] (n (n (n z [w23,w38,w55,w91,w110,w177,w205] z) [w23,w38,w55,w91,w113,w177,w205] z) [w23,w38,w55,w91,w121,w173,w205] (n z [w23,w38,w55,w91,w121,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baabaab : t6baabaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6baabaa := (n t6baabaaa [w23,w38,w55,w91,w105,w205,w238] t6baabaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baabaa : t6baabaa.all (blocked 5 t5) = true := by
  simp only [t6baabaa, ReplayTree.all, n, ht6baabaaa, ht6baabaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baababa := (n (n (n (n (n z [w23,w38,w55,w91,w121,w177,w296] z) [w23,w38,w55,w91,w121,w195,w205] z) [w23,w38,w55,w91,w121,w205,w238] (n (n z [w23,w38,w55,w91,w121,w205,w263] z) [w23,w38,w55,w91,w121,w205,w313] z)) [w23,w38,w55,w91,w125,w177,w205] (n (n (n z [w23,w38,w55,w91,w134,w205,w313] z) [w23,w38,w55,w91,w146,w177,w205] z) [w23,w38,w55,w91,w149,w205,w313] (n (n z [w23,w38,w55,w91,w158,w205,w313] z) [w23,w38,w55,w91,w159,w205,w313] z))) [w23,w38,w55,w91,w173,w205,w309] (n (n (n (n z [w23,w38,w55,w91,w177,w205,w309] z) [w23,w38,w55,w91,w177,w296,w313] z) [w23,w38,w55,w91,w205,w296,w313] (n (n z [w23,w38,w55,w91,w205,w309] z) [w23,w38,w55,w91,w205,w313,w329] z)) [w23,w38,w55,w91,w296,w313] (n (n (n z [w23,w38,w55,w92,w105,w177,w205] z) [w23,w38,w55,w95,w105,w177,w205] z) [w23,w38,w55,w98,w105,w177,w205] (n z [w23,w38,w55,w100,w105,w195,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baababa : t6baababa.all (blocked 5 t5) = true := by
  decide +kernel
def t6baababb := (n (n (n (n (n z [w23,w38,w55,w103,w105,w195,w205] z) [w23,w38,w55,w103,w114,w177,w205] z) [w23,w38,w55,w103,w158,w195,w205] (n (n z [w23,w38,w55,w103,w166,w177,w205] z) [w23,w38,w55,w103,w177,w195,w205] z)) [w23,w38,w55,w103,w195,w205] (n (n (n z [w23,w38,w55,w104,w105,w195,w205] z) [w23,w38,w55,w105,w114,w177,w205] z) [w23,w38,w55,w105,w115,w177,w205] (n (n z [w23,w38,w55,w105,w128,w195,w205] z) [w23,w38,w55,w105,w131,w195,w205] z))) [w23,w38,w55,w105,w134,w189,w205] (n (n (n (n z [w23,w38,w55,w105,w134,w192,w205] z) [w23,w38,w55,w105,w134,w195,w205] z) [w23,w38,w55,w105,w134,w195,w222] (n (n z [w23,w38,w55,w105,w134,w205,w248] z) [w23,w38,w55,w105,w134,w205,w271] z)) [w23,w38,w55,w105,w136,w177,w205] (n (n (n z [w23,w38,w55,w105,w139,w177,w205] z) [w23,w38,w55,w105,w142,w177,w205] z) [w23,w38,w55,w105,w144,w173,w205] (n z [w23,w38,w55,w105,w144,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baababb : t6baababb.all (blocked 5 t5) = true := by
  decide +kernel
def t6baabab := (n t6baababa [w23,w38,w55,w102,w105,w177,w205] t6baababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baabab : t6baabab.all (blocked 5 t5) = true := by
  simp only [t6baabab, ReplayTree.all, n, ht6baababa, ht6baababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baaba := (n t6baabaa [w23,w38,w55,w91,w121,w177,w222] t6baabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaba : t6baaba.all (blocked 5 t5) = true := by
  simp only [t6baaba, ReplayTree.all, n, ht6baabaa, ht6baabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baabbaa := (n (n (n (n (n z [w23,w38,w55,w105,w144,w177,w296] z) [w23,w38,w55,w105,w144,w195,w205] z) [w23,w38,w55,w105,w144,w205,w238] (n (n z [w23,w38,w55,w105,w144,w205,w248] z) [w23,w38,w55,w105,w144,w205,w263] z)) [w23,w38,w55,w105,w144,w205,w313] (n (n (n z [w23,w38,w55,w105,w156,w195,w205] z) [w23,w38,w55,w105,w158,w189,w205] z) [w23,w38,w55,w105,w158,w192,w205] (n (n z [w23,w38,w55,w105,w158,w195,w205] z) [w23,w38,w55,w105,w158,w195,w222] z))) [w23,w38,w55,w105,w158,w205,w248] (n (n (n (n z [w23,w38,w55,w105,w158,w205,w271] z) [w23,w38,w55,w105,w161,w195,w205] z) [w23,w38,w55,w105,w163,w177,w205] (n (n z [w23,w38,w55,w105,w165,w177,w205] z) [w23,w38,w55,w105,w166,w173,w205] z)) [w23,w38,w55,w105,w166,w177,w205] (n (n (n z [w23,w38,w55,w105,w166,w177,w222] z) [w23,w38,w55,w105,w166,w177,w296] z) [w23,w38,w55,w105,w166,w195,w205] (n z [w23,w38,w55,w105,w166,w205,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baabbaa : t6baabbaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6baabbab := (n (n (n (n (n z [w23,w38,w55,w105,w166,w205,w271] z) [w23,w38,w55,w105,w166,w205,w313] z) [w23,w38,w55,w105,w172,w177,w205] (n (n z [w23,w38,w55,w105,w173,w189,w296] z) [w23,w38,w55,w105,w173,w195,w296] z)) [w23,w38,w55,w105,w173,w205,w286] (n (n (n z [w23,w38,w55,w105,w177,w189,w296] z) [w23,w38,w55,w105,w177,w192,w296] z) [w23,w38,w55,w105,w177,w195,w292] (n (n z [w23,w38,w55,w105,w177,w195,w296] z) [w23,w38,w55,w105,w177,w205,w286] z))) [w23,w38,w55,w105,w177,w248,w296] (n (n (n (n z [w23,w38,w55,w105,w177,w271,w296] z) [w23,w38,w55,w105,w177,w289,w296] z) [w23,w38,w55,w105,w189,w205,w278] (n (n z [w23,w38,w55,w105,w189,w205,w286] z) [w23,w38,w55,w105,w189,w205,w296] z)) [w23,w38,w55,w105,w192,w205,w296] (n (n (n z [w23,w38,w55,w105,w192,w296] z) [w23,w38,w55,w105,w195,w201,w296] z) [w23,w38,w55,w105,w195,w205,w278] (n z [w23,w38,w55,w105,w195,w205,w292] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baabbab : t6baabbab.all (blocked 5 t5) = true := by
  decide +kernel
def t6baabba := (n t6baabbaa [w23,w38,w55,w105,w166,w205,w263] t6baabbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baabba : t6baabba.all (blocked 5 t5) = true := by
  simp only [t6baabba, ReplayTree.all, n, ht6baabbaa, ht6baabbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baabbba := (n (n (n (n (n z [w23,w38,w55,w105,w195,w205,w304] z) [w23,w38,w55,w105,w195,w205,w349] z) [w23,w38,w55,w105,w195,w205,w355] (n (n z [w23,w38,w55,w105,w195,w210,w296] z) [w23,w38,w55,w105,w195,w222,w296] z)) [w23,w38,w55,w105,w195,w238,w296] (n (n (n z [w23,w38,w55,w105,w195,w251,w296] z) [w23,w38,w55,w105,w195,w261,w296] z) [w23,w38,w55,w105,w195,w263,w296] (n (n z [w23,w38,w55,w105,w195,w292] z) [w23,w38,w55,w105,w195,w296,w313] z))) [w23,w38,w55,w105,w195,w296,w329] (n (n (n (n z [w23,w38,w55,w105,w205,w248,w296] z) [w23,w38,w55,w105,w205,w271,w296] z) [w23,w38,w55,w105,w263,w271,w296] (n (n z [w23,w38,w55,w121,w134,w195,w205] z) [w23,w38,w55,w121,w144,w177,w205] z)) [w23,w38,w55,w121,w158,w195,w205] (n (n (n z [w23,w38,w55,w121,w166,w177,w205] z) [w23,w38,w55,w158,w166,w205,w313] z) [w23,w38,w55,w158,w195,w205,w313] (n z [w23,w38,w55,w177,w195,w296,w313] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baabbba : t6baabbba.all (blocked 5 t5) = true := by
  decide +kernel
def t6baabbbb := (n (n (n (n (n z [w23,w38,w55,w195,w296,w313] z) [w23,w38,w56,w73,w105,w195,w205] z) [w23,w38,w56,w91,w105,w177,w205] (n (n z [w23,w38,w57,w73,w105,w195,w205] z) [w23,w38,w57,w91,w105,w177,w205] z)) [w23,w38,w58,w73,w105,w195,w205] (n (n (n z [w23,w38,w58,w91,w105,w177,w205] z) [w23,w38,w59,w63,w73,w205,w313] z) [w23,w38,w59,w63,w105,w177,w296] (n z [w23,w38,w60,w69,w105,w177,w205] z))) [w23,w38,w60,w73,w105,w173,w205] (n (n (n (n z [w23,w38,w60,w73,w105,w177,w205] z) [w23,w38,w60,w73,w105,w177,w213] z) [w23,w38,w60,w73,w105,w177,w222] (n (n z [w23,w38,w60,w73,w105,w177,w296] z) [w23,w38,w60,w73,w105,w192,w205] z)) [w23,w38,w60,w73,w105,w195,w205] (n (n (n z [w23,w38,w60,w73,w105,w205,w238] z) [w23,w38,w60,w73,w105,w205,w263] z) [w23,w38,w60,w73,w105,w205,w270] (n z [w23,w38,w60,w73,w105,w205,w313] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baabbbb : t6baabbbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6baabbb := (n t6baabbba [w23,w38,w55,w195,w205,w296,w313] t6baabbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baabbb : t6baabbb.all (blocked 5 t5) = true := by
  simp only [t6baabbb, ReplayTree.all, n, ht6baabbba, ht6baabbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baabb := (n t6baabba [w23,w38,w55,w105,w195,w205,w296] t6baabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baabb : t6baabb.all (blocked 5 t5) = true := by
  simp only [t6baabb, ReplayTree.all, n, ht6baabba, ht6baabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baab := (n t6baaba [w23,w38,w55,w105,w144,w177,w222] t6baabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baab : t6baab.all (blocked 5 t5) = true := by
  simp only [t6baab, ReplayTree.all, n, ht6baaba, ht6baabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baa := (n t6baaa [w23,w38,w55,w91,w105,w177,w213] t6baab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baa : t6baa.all (blocked 5 t5) = true := by
  simp only [t6baa, ReplayTree.all, n, ht6baaa, ht6baab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6babaaaa := (n (n (n (n (n z [w23,w38,w60,w73,w121,w177,w205] z) [w23,w38,w60,w73,w177,w205,w313] z) [w23,w38,w60,w73,w205,w313] (n (n z [w23,w38,w60,w84,w105,w177,w205] z) [w23,w38,w60,w91,w105,w177,w205] z)) [w23,w38,w60,w105,w134,w177,w205] (n (n (n z [w23,w38,w60,w105,w158,w177,w205] z) [w23,w38,w60,w105,w163,w177,w205] z) [w23,w38,w60,w105,w177,w205,w296] (n (n z [w23,w38,w60,w105,w177,w296] z) [w23,w38,w61,w73,w105,w177,w205] z))) [w23,w38,w62,w73,w105,w177,w205] (n (n (n (n z [w23,w38,w63,w65,w73,w205,w313] z) [w23,w38,w63,w65,w105,w177,w296] z) [w23,w38,w63,w69,w105,w173,w205] (n (n z [w23,w38,w63,w69,w105,w177,w205] z) [w23,w38,w63,w69,w105,w177,w222] z)) [w23,w38,w63,w69,w105,w177,w292] (n (n (n z [w23,w38,w63,w69,w105,w195,w205] z) [w23,w38,w63,w69,w105,w205,w238] z) [w23,w38,w63,w69,w105,w205,w263] (n z [w23,w38,w63,w69,w105,w205,w271] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babaaaa : t6babaaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6babaaab := (n (n (n (n (n z [w23,w38,w63,w69,w105,w205,w313] z) [w23,w38,w63,w69,w121,w177,w205] z) [w23,w38,w63,w69,w149,w177,w205] (n (n z [w23,w38,w63,w69,w177,w205,w329] z) [w23,w38,w63,w70,w105,w177,w205] z)) [w23,w38,w63,w71,w105,w177,w205] (n (n (n z [w23,w38,w63,w72,w105,w177,w205] z) [w23,w38,w63,w73,w103,w177,w205] z) [w23,w38,w63,w73,w105,w173,w205] (n (n z [w23,w38,w63,w73,w105,w173,w222] z) [w23,w38,w63,w73,w105,w173,w251] z))) [w23,w38,w63,w73,w105,w173,w329] (n (n (n (n z [w23,w38,w63,w73,w105,w174,w205] z) [w23,w38,w63,w73,w105,w175,w205] z) [w23,w38,w63,w73,w105,w176,w205] (n (n z [w23,w38,w63,w73,w105,w177,w204] z) [w23,w38,w63,w73,w105,w177,w205] z)) [w23,w38,w63,w73,w105,w177,w206] (n (n (n z [w23,w38,w63,w73,w105,w177,w207] z) [w23,w38,w63,w73,w105,w177,w211] z) [w23,w38,w63,w73,w105,w177,w213] (n z [w23,w38,w63,w73,w105,w177,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babaaab : t6babaaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6babaaa := (n t6babaaaa [w23,w38,w63,w69,w105,w205,w279] t6babaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babaaa : t6babaaa.all (blocked 5 t5) = true := by
  simp only [t6babaaa, ReplayTree.all, n, ht6babaaaa, ht6babaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6babaaba := (n (n (n (n (n z [w23,w38,w63,w73,w105,w177,w249] z) [w23,w38,w63,w73,w105,w177,w292] z) [w23,w38,w63,w73,w105,w178,w205] (n (n z [w23,w38,w63,w73,w105,w179,w205] z) [w23,w38,w63,w73,w105,w180,w205] z)) [w23,w38,w63,w73,w105,w181,w205] (n (n (n z [w23,w38,w63,w73,w105,w183,w205] z) [w23,w38,w63,w73,w105,w189,w205] z) [w23,w38,w63,w73,w105,w192,w205] (n (n z [w23,w38,w63,w73,w105,w195,w205] z) [w23,w38,w63,w73,w105,w195,w222] z))) [w23,w38,w63,w73,w105,w204] (n (n (n (n z [w23,w38,w63,w73,w105,w204,w205] z) [w23,w38,w63,w73,w105,w204,w263] z) [w23,w38,w63,w73,w105,w204,w271] (n (n z [w23,w38,w63,w73,w105,w205,w209] z) [w23,w38,w63,w73,w105,w205,w226] z)) [w23,w38,w63,w73,w105,w205,w232] (n (n (n z [w23,w38,w63,w73,w105,w205,w234] z) [w23,w38,w63,w73,w105,w205,w238] z) [w23,w38,w63,w73,w105,w205,w248] (n z [w23,w38,w63,w73,w105,w205,w260] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babaaba : t6babaaba.all (blocked 5 t5) = true := by
  decide +kernel
def t6babaabb := (n (n (n (n (n z [w23,w38,w63,w73,w105,w205,w265] z) [w23,w38,w63,w73,w105,w205,w268] z) [w23,w38,w63,w73,w105,w205,w271] (n (n z [w23,w38,w63,w73,w105,w205,w276] z) [w23,w38,w63,w73,w105,w205,w279] z)) [w23,w38,w63,w73,w105,w205,w309] (n (n (n z [w23,w38,w63,w73,w105,w205,w313] z) [w23,w38,w63,w73,w105,w205,w321] z) [w23,w38,w63,w73,w105,w205,w352] (n (n z [w23,w38,w63,w73,w105,w205,w357] z) [w23,w38,w63,w73,w105,w205,w365] z))) [w23,w38,w63,w73,w105,w222,w238] (n (n (n (n z [w23,w38,w63,w73,w105,w222,w263] z) [w23,w38,w63,w73,w105,w222,w271] z) [w23,w38,w63,w73,w105,w263,w296] (n (n z [w23,w38,w63,w73,w106,w177,w205] z) [w23,w38,w63,w73,w107,w205,w313] z)) [w23,w38,w63,w73,w108,w177,w205] (n (n (n z [w23,w38,w63,w73,w110,w177,w205] z) [w23,w38,w63,w73,w113,w177,w205] z) [w23,w38,w63,w73,w121,w173,w205] (n z [w23,w38,w63,w73,w121,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babaabb : t6babaabb.all (blocked 5 t5) = true := by
  decide +kernel
def t6babaab := (n t6babaaba [w23,w38,w63,w73,w105,w205,w263] t6babaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babaab : t6babaab.all (blocked 5 t5) = true := by
  simp only [t6babaab, ReplayTree.all, n, ht6babaaba, ht6babaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6babaa := (n t6babaaa [w23,w38,w63,w73,w105,w177,w229] t6babaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babaa : t6babaa.all (blocked 5 t5) = true := by
  simp only [t6babaa, ReplayTree.all, n, ht6babaaa, ht6babaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bababaa := (n (n (n (n (n z [w23,w38,w63,w73,w121,w195,w205] z) [w23,w38,w63,w73,w121,w205,w238] z) [w23,w38,w63,w73,w121,w205,w263] (n (n z [w23,w38,w63,w73,w121,w205,w271] z) [w23,w38,w63,w73,w121,w205,w313] z)) [w23,w38,w63,w73,w125,w177,w205] (n (n (n z [w23,w38,w63,w73,w146,w177,w205] z) [w23,w38,w63,w73,w149,w205,w313] z) [w23,w38,w63,w73,w158,w205,w313] (n (n z [w23,w38,w63,w73,w159,w205,w313] z) [w23,w38,w63,w73,w173,w205,w309] z))) [w23,w38,w63,w73,w177,w205,w309] (n (n (n (n z [w23,w38,w63,w73,w205,w261,w313] z) [w23,w38,w63,w73,w205,w309] z) [w23,w38,w63,w73,w205,w313,w329] (n (n z [w23,w38,w63,w74,w105,w177,w205] z) [w23,w38,w63,w75,w105,w177,w205] z)) [w23,w38,w63,w76,w105,w177,w205] (n (n (n z [w23,w38,w63,w77,w105,w177,w205] z) [w23,w38,w63,w79,w105,w177,w205] z) [w23,w38,w63,w84,w105,w177,w205] (n z [w23,w38,w63,w87,w105,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bababaa : t6bababaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6bababab := (n (n (n (n (n z [w23,w38,w63,w91,w105,w177,w205] z) [w23,w38,w63,w91,w105,w177,w222] z) [w23,w38,w63,w91,w105,w195,w205] (n (n z [w23,w38,w63,w91,w105,w205,w238] z) [w23,w38,w63,w91,w105,w205,w263] z)) [w23,w38,w63,w91,w105,w205,w271] (n (n (n z [w23,w38,w63,w91,w105,w205,w313] z) [w23,w38,w63,w91,w121,w177,w205] z) [w23,w38,w63,w100,w105,w177,w205] (n (n z [w23,w38,w63,w103,w105,w177,w205] z) [w23,w38,w63,w103,w158,w177,w205] z))) [w23,w38,w63,w103,w166,w177,w205] (n (n (n (n z [w23,w38,w63,w103,w177,w205] z) [w23,w38,w63,w104,w105,w177,w205] z) [w23,w38,w63,w105,w128,w177,w205] (n (n z [w23,w38,w63,w105,w131,w177,w205] z) [w23,w38,w63,w105,w134,w173,w205] z)) [w23,w38,w63,w105,w134,w177,w205] (n (n (n z [w23,w38,w63,w105,w134,w177,w222] z) [w23,w38,w63,w105,w134,w195,w205] z) [w23,w38,w63,w105,w134,w205,w238] (n z [w23,w38,w63,w105,w134,w205,w263] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bababab : t6bababab.all (blocked 5 t5) = true := by
  decide +kernel
def t6bababa := (n t6bababaa [w23,w38,w63,w91,w105,w173,w205] t6bababab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bababa : t6bababa.all (blocked 5 t5) = true := by
  simp only [t6bababa, ReplayTree.all, n, ht6bababaa, ht6bababab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bababba := (n (n (n (n (n z [w23,w38,w63,w105,w134,w205,w313] z) [w23,w38,w63,w105,w144,w177,w205] z) [w23,w38,w63,w105,w156,w177,w205] (n (n z [w23,w38,w63,w105,w158,w173,w205] z) [w23,w38,w63,w105,w158,w177,w205] z)) [w23,w38,w63,w105,w158,w177,w222] (n (n (n z [w23,w38,w63,w105,w158,w195,w205] z) [w23,w38,w63,w105,w158,w205,w238] z) [w23,w38,w63,w105,w158,w205,w263] (n (n z [w23,w38,w63,w105,w158,w205,w271] z) [w23,w38,w63,w105,w158,w205,w313] z))) [w23,w38,w63,w105,w159,w177,w296] (n (n (n (n z [w23,w38,w63,w105,w161,w177,w205] z) [w23,w38,w63,w105,w165,w177,w205] z) [w23,w38,w63,w105,w166,w173,w205] (n (n z [w23,w38,w63,w105,w166,w177,w205] z) [w23,w38,w63,w105,w166,w177,w222] z)) [w23,w38,w63,w105,w166,w195,w205] (n (n (n z [w23,w38,w63,w105,w166,w205,w238] z) [w23,w38,w63,w105,w166,w205,w263] z) [w23,w38,w63,w105,w166,w205,w271] (n z [w23,w38,w63,w105,w166,w205,w313] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bababba : t6bababba.all (blocked 5 t5) = true := by
  decide +kernel
def t6bababbb := (n (n (n (n (n z [w23,w38,w63,w105,w173,w205,w278] z) [w23,w38,w63,w105,w173,w205,w296] z) [w23,w38,w63,w105,w177,w205,w278] (n (n z [w23,w38,w63,w105,w177,w205,w292] z) [w23,w38,w63,w105,w177,w205,w296] z)) [w23,w38,w63,w105,w177,w205,w304] (n (n (n z [w23,w38,w63,w105,w177,w205,w349] z) [w23,w38,w63,w105,w177,w205,w355] z) [w23,w38,w63,w105,w177,w205,w362] (n z [w23,w38,w63,w105,w177,w210,w296] z))) [w23,w38,w63,w105,w177,w222,w296] (n (n (n (n z [w23,w38,w63,w105,w177,w251,w296] z) [w23,w38,w63,w105,w177,w261,w296] z) [w23,w38,w63,w105,w177,w263,w296] (n (n z [w23,w38,w63,w105,w177,w292] z) [w23,w38,w63,w105,w177,w296,w329] z)) [w23,w38,w63,w105,w195,w205,w296] (n (n (n z [w23,w38,w63,w105,w205,w238,w296] z) [w23,w38,w63,w105,w205,w263,w296] z) [w23,w38,w63,w105,w205,w271,w296] (n z [w23,w38,w63,w105,w205,w296,w313] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bababbb : t6bababbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6bababb := (n t6bababba [w23,w38,w63,w105,w172,w177,w205] t6bababbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bababb : t6bababb.all (blocked 5 t5) = true := by
  simp only [t6bababb, ReplayTree.all, n, ht6bababba, ht6bababbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6babab := (n t6bababa [w23,w38,w63,w105,w134,w205,w271] t6bababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babab : t6babab.all (blocked 5 t5) = true := by
  simp only [t6babab, ReplayTree.all, n, ht6bababa, ht6bababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baba := (n t6babaa [w23,w38,w63,w73,w121,w177,w222] t6babab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baba : t6baba.all (blocked 5 t5) = true := by
  simp only [t6baba, ReplayTree.all, n, ht6babaa, ht6babab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6babbaaa := (n (n (n (n (n z [w23,w38,w63,w121,w134,w177,w205] z) [w23,w38,w63,w121,w158,w177,w205] z) [w23,w38,w63,w121,w166,w177,w205] (n (n z [w23,w38,w63,w158,w177,w205,w313] z) [w23,w38,w63,w158,w205,w313] z)) [w23,w38,w64,w73,w105,w177,w205] (n (n (n z [w23,w38,w65,w73,w105,w205,w271] z) [w23,w38,w65,w91,w105,w205,w263] z) [w23,w38,w65,w105,w158,w195,w205] (n (n z [w23,w38,w65,w105,w166,w177,w205] z) [w23,w38,w66,w73,w105,w177,w205] z))) [w23,w38,w67,w73,w105,w205,w271] (n (n (n (n z [w23,w38,w67,w105,w166,w177,w205] z) [w23,w38,w69,w105,w156,w195,w205] z) [w23,w38,w69,w105,w165,w177,w205] (n (n z [w23,w38,w73,w91,w105,w205,w260] z) [w23,w38,w73,w105,w156,w195,w205] z)) [w23,w38,w73,w105,w158,w205,w271] (n (n (n z [w23,w38,w73,w105,w165,w177,w205] z) [w23,w38,w73,w105,w166,w205,w263] z) [w23,w38,w73,w105,w166,w205,w271] (n z [w23,w38,w73,w105,w173,w205,w268] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babbaaa : t6babbaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6babbaab := (n (n (n (n (n z [w23,w38,w73,w105,w189,w205,w260] z) [w23,w38,w73,w105,w189,w205,w268] z) [w23,w38,w73,w105,w195,w205,w260] (n (n z [w23,w38,w73,w105,w205,w260,w268] z) [w23,w38,w73,w105,w205,w261,w271] z)) [w23,w38,w73,w105,w205,w268] (n (n (n z [w23,w38,w73,w105,w205,w269,w271] z) [w23,w38,w87,w105,w156,w177,w205] z) [w23,w38,w87,w105,w165,w177,w205] (n (n z [w23,w38,w91,w105,w156,w177,w205] z) [w23,w38,w91,w105,w158,w205,w263] z))) [w23,w38,w91,w105,w166,w205,w263] (n (n (n (n z [w23,w38,w91,w105,w173,w205,w260] z) [w23,w38,w91,w105,w177,w205,w260] z) [w23,w38,w91,w105,w205,w260] (n (n z [w23,w38,w91,w105,w205,w261,w263] z) [w23,w38,w105,w156,w165,w177,w205] z)) [w23,w38,w105,w156,w177,w195,w205] (n (n (n z [w23,w38,w105,w156,w195,w205] z) [w23,w38,w105,w158,w159,w195,w205] z) [w23,w38,w105,w158,w166,w205,w263] (n z [w23,w38,w105,w158,w177,w205,w271] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babbaab : t6babbaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6babbaa := (n t6babbaaa [w23,w38,w73,w105,w177,w205,w268] t6babbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babbaa : t6babbaa.all (blocked 5 t5) = true := by
  simp only [t6babbaa, ReplayTree.all, n, ht6babbaaa, ht6babbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6babbaba := (n (n (n (n (n z [w23,w38,w105,w158,w195,w205,w271] z) [w23,w38,w105,w158,w205,w263,w271] z) [w23,w38,w105,w158,w205,w271] (n (n z [w23,w38,w105,w159,w166,w177,w205] z) [w23,w38,w105,w165,w177,w205] z)) [w23,w38,w105,w166,w167,w177,w205] (n (n (n z [w23,w38,w105,w166,w177,w205,w263] z) [w23,w38,w105,w166,w177,w205,w271] z) [w23,w38,w105,w166,w205,w263] (n (n z [w23,w38,w105,w166,w205,w271] z) [w23,w39,w55,w73,w105,w195,w205] z))) [w23,w39,w55,w91,w105,w177,w205] (n (n (n (n z [w23,w39,w63,w73,w105,w177,w205] z) [w23,w40,w55,w73,w105,w195,w205] z) [w23,w40,w55,w91,w105,w177,w205] (n (n z [w23,w41,w55,w73,w105,w195,w205] z) [w23,w41,w55,w91,w105,w177,w205] z)) [w23,w41,w63,w73,w105,w177,w205] (n (n (n z [w23,w42,w55,w73,w105,w195,w205] z) [w23,w42,w55,w91,w105,w177,w205] z) [w23,w43,w55,w73,w105,w205,w238] (n z [w23,w43,w55,w105,w134,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babbaba : t6babbaba.all (blocked 5 t5) = true := by
  decide +kernel
def t6babbabb := (n (n (n (n (n z [w23,w46,w55,w73,w105,w173,w205] z) [w23,w46,w55,w73,w105,w177,w205] z) [w23,w46,w55,w73,w105,w177,w213] (n (n z [w23,w46,w55,w73,w105,w177,w222] z) [w23,w46,w55,w73,w105,w177,w296] z)) [w23,w46,w55,w73,w105,w192,w205] (n (n (n z [w23,w46,w55,w73,w105,w195,w205] z) [w23,w46,w55,w73,w105,w205,w238] z) [w23,w46,w55,w73,w105,w205,w245] (n z [w23,w46,w55,w73,w105,w205,w263] z))) [w23,w46,w55,w73,w105,w205,w313] (n (n (n (n z [w23,w46,w55,w73,w113,w177,w205] z) [w23,w46,w55,w73,w121,w177,w205] z) [w23,w46,w55,w73,w177,w205,w313] (n (n z [w23,w46,w55,w73,w205,w313] z) [w23,w46,w55,w84,w105,w177,w205] z)) [w23,w46,w55,w91,w105,w177,w205] (n (n (n z [w23,w46,w55,w105,w134,w177,w205] z) [w23,w46,w55,w105,w139,w177,w205] z) [w23,w46,w55,w105,w158,w177,w205] (n z [w23,w46,w55,w105,w177,w205,w296] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babbabb : t6babbabb.all (blocked 5 t5) = true := by
  decide +kernel
def t6babbab := (n t6babbaba [w23,w46,w55,w69,w105,w177,w205] t6babbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babbab : t6babbab.all (blocked 5 t5) = true := by
  simp only [t6babbab, ReplayTree.all, n, ht6babbaba, ht6babbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6babba := (n t6babbaa [w23,w38,w105,w158,w195,w205,w263] t6babbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babba : t6babba.all (blocked 5 t5) = true := by
  simp only [t6babba, ReplayTree.all, n, ht6babbaa, ht6babbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6babbbaa := (n (n (n (n (n z [w23,w46,w60,w73,w105,w177,w205] z) [w23,w46,w63,w73,w105,w177,w205] z) [w23,w47,w50,w55,w73,w205,w313] (n (n z [w23,w47,w50,w55,w105,w177,w296] z) [w23,w47,w55,w73,w105,w205,w248] z)) [w23,w47,w55,w91,w105,w205,w238] (n (n (n z [w23,w47,w55,w105,w134,w195,w205] z) [w23,w47,w55,w105,w144,w177,w205] z) [w23,w47,w63,w73,w105,w205,w238] (n (n z [w23,w47,w63,w105,w134,w177,w205] z) [w23,w48,w55,w73,w105,w177,w205] z))) [w23,w49,w55,w73,w105,w177,w205] (n (n (n (n z [w23,w50,w55,w69,w105,w205,w238] z) [w23,w50,w55,w69,w149,w177,w205] z) [w23,w50,w55,w73,w105,w173,w251] (n (n z [w23,w50,w55,w73,w105,w177,w249] z) [w23,w50,w55,w73,w105,w205,w232] z)) [w23,w50,w55,w73,w105,w205,w234] (n (n (n z [w23,w50,w55,w73,w105,w205,w238] z) [w23,w50,w55,w73,w105,w205,w352] z) [w23,w50,w55,w73,w105,w222,w238] (n z [w23,w50,w55,w73,w121,w205,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babbbaa : t6babbbaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6babbbab := (n (n (n (n (n z [w23,w50,w55,w73,w146,w177,w205] z) [w23,w50,w55,w73,w149,w205,w313] z) [w23,w50,w55,w73,w205,w238,w313] (n (n z [w23,w50,w55,w73,w205,w251,w313] z) [w23,w50,w55,w73,w205,w313,w352] z)) [w23,w50,w55,w91,w105,w205,w238] (n (n (n z [w23,w50,w55,w105,w128,w177,w205] z) [w23,w50,w55,w105,w131,w177,w205] z) [w23,w50,w55,w105,w134,w173,w205] (n (n z [w23,w50,w55,w105,w134,w177,w205] z) [w23,w50,w55,w105,w134,w177,w222] z))) [w23,w50,w55,w105,w134,w177,w296] (n (n (n (n z [w23,w50,w55,w105,w134,w195,w205] z) [w23,w50,w55,w105,w134,w205,w238] z) [w23,w50,w55,w105,w134,w205,w248] (n (n z [w23,w50,w55,w105,w134,w205,w263] z) [w23,w50,w55,w105,w134,w205,w313] z)) [w23,w50,w55,w105,w144,w205,w238] (n (n (n z [w23,w50,w55,w105,w149,w177,w296] z) [w23,w50,w55,w105,w158,w205,w238] z) [w23,w50,w55,w105,w177,w205,w349] (n z [w23,w50,w55,w105,w177,w238,w296] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babbbab : t6babbbab.all (blocked 5 t5) = true := by
  decide +kernel
def t6babbba := (n t6babbbaa [w23,w50,w55,w73,w134,w205,w313] t6babbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babbba : t6babbba.all (blocked 5 t5) = true := by
  simp only [t6babbba, ReplayTree.all, n, ht6babbbaa, ht6babbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6babbbba := (n (n (n (n (n z [w23,w50,w55,w105,w177,w296,w349] z) [w23,w50,w55,w105,w205,w238,w296] z) [w23,w50,w55,w121,w134,w177,w205] (n (n z [w23,w51,w55,w73,w105,w195,w205] z) [w23,w51,w55,w91,w105,w177,w205] z)) [w23,w51,w63,w73,w105,w177,w205] (n (n (n z [w23,w53,w55,w73,w105,w195,w205] z) [w23,w53,w55,w91,w105,w177,w205] z) [w23,w53,w63,w73,w105,w177,w205] (n (n z [w23,w55,w59,w91,w105,w205,w238] z) [w23,w55,w59,w105,w134,w195,w205] z))) [w23,w55,w60,w73,w105,w205,w238] (n (n (n (n z [w23,w55,w60,w105,w134,w177,w205] z) [w23,w55,w63,w69,w105,w205,w238] z) [w23,w55,w63,w73,w105,w205,w234] (n (n z [w23,w55,w63,w73,w105,w205,w238] z) [w23,w55,w63,w73,w105,w222,w238] z)) [w23,w55,w63,w73,w121,w205,w238] (n (n (n z [w23,w55,w63,w73,w134,w205,w313] z) [w23,w55,w63,w73,w205,w238,w313] z) [w23,w55,w63,w91,w105,w205,w238] (n z [w23,w55,w63,w105,w131,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babbbba : t6babbbba.all (blocked 5 t5) = true := by
  decide +kernel
def t6babbbbb := (n (n (n (n (n z [w23,w55,w63,w105,w134,w177,w205] z) [w23,w55,w63,w105,w134,w177,w222] z) [w23,w55,w63,w105,w134,w177,w296] (n (n z [w23,w55,w63,w105,w134,w195,w205] z) [w23,w55,w63,w105,w134,w205,w238] z)) [w23,w55,w63,w105,w134,w205,w263] (n (n (n z [w23,w55,w63,w105,w134,w205,w271] z) [w23,w55,w63,w105,w134,w205,w313] z) [w23,w55,w63,w105,w158,w205,w238] (n z [w23,w55,w63,w105,w166,w205,w238] z))) [w23,w55,w63,w105,w177,w238,w296] (n (n (n (n z [w23,w55,w63,w105,w205,w238,w296] z) [w23,w55,w63,w121,w134,w177,w205] z) [w23,w55,w65,w91,w105,w205,w238] (n (n z [w23,w55,w65,w105,w134,w195,w205] z) [w23,w55,w68,w73,w105,w205,w238] z)) [w23,w55,w68,w105,w134,w177,w205] (n (n (n z [w23,w55,w69,w87,w105,w205,w238] z) [w23,w55,w69,w91,w105,w205,w238] z) [w23,w55,w69,w105,w131,w195,w205] (n z [w23,w55,w69,w105,w134,w195,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babbbbb : t6babbbbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6babbbb := (n t6babbbba [w23,w55,w63,w105,w134,w173,w205] t6babbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babbbb : t6babbbb.all (blocked 5 t5) = true := by
  simp only [t6babbbb, ReplayTree.all, n, ht6babbbba, ht6babbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6babbb := (n t6babbba [w23,w50,w55,w105,w177,w251,w296] t6babbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babbb : t6babbb.all (blocked 5 t5) = true := by
  simp only [t6babbb, ReplayTree.all, n, ht6babbba, ht6babbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6babb := (n t6babba [w23,w46,w55,w105,w177,w296] t6babbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babb : t6babb.all (blocked 5 t5) = true := by
  simp only [t6babb, ReplayTree.all, n, ht6babba, ht6babbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bab := (n t6baba [w23,w38,w63,w105,w263,w296] t6babb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bab : t6bab.all (blocked 5 t5) = true := by
  simp only [t6bab, ReplayTree.all, n, ht6baba, ht6babb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6ba := (n t6baa [w23,w38,w60,w73,w113,w177,w205] t6bab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6ba : t6ba.all (blocked 5 t5) = true := by
  simp only [t6ba, ReplayTree.all, n, ht6baa, ht6bab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbaaaaa := (n (n (n (n (n z [w23,w55,w69,w105,w205,w238,w248] z) [w23,w55,w73,w84,w105,w205,w238] z) [w23,w55,w73,w87,w105,w205,w238] (n (n z [w23,w55,w73,w91,w105,w205,w234] z) [w23,w55,w73,w91,w105,w205,w238] z)) [w23,w55,w73,w91,w105,w222,w238] (n (n (n z [w23,w55,w73,w91,w121,w205,w238] z) [w23,w55,w73,w91,w134,w205,w313] z) [w23,w55,w73,w91,w205,w238,w313] (n (n z [w23,w55,w73,w105,w131,w195,w205] z) [w23,w55,w73,w105,w134,w189,w205] z))) [w23,w55,w73,w105,w134,w192,w205] (n (n (n (n z [w23,w55,w73,w105,w134,w195,w205] z) [w23,w55,w73,w105,w134,w195,w222] z) [w23,w55,w73,w105,w134,w205,w248] (n (n z [w23,w55,w73,w105,w134,w205,w271] z) [w23,w55,w73,w105,w139,w177,w205] z)) [w23,w55,w73,w105,w144,w205,w238] (n (n (n z [w23,w55,w73,w105,w149,w205,w248] z) [w23,w55,w73,w105,w166,w205,w238] z) [w23,w55,w73,w105,w177,w205,w245] (n z [w23,w55,w73,w105,w189,w205,w234] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaaaaa : t6bbaaaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbaaaab := (n (n (n (n (n z [w23,w55,w73,w105,w192,w205,w238] z) [w23,w55,w73,w105,w192,w205,w245] z) [w23,w55,w73,w105,w195,w205,w234] (n (n z [w23,w55,w73,w105,w195,w205,w238] z) [w23,w55,w73,w105,w195,w205,w340] z)) [w23,w55,w73,w105,w195,w222,w238] (n (n (n z [w23,w55,w73,w105,w195,w238,w296] z) [w23,w55,w73,w105,w205,w234,w244] z) [w23,w55,w73,w105,w205,w238,w245] (n (n z [w23,w55,w73,w105,w205,w238,w248] z) [w23,w55,w73,w105,w205,w238,w271] z))) [w23,w55,w73,w105,w205,w238,w276] (n (n (n (n z [w23,w55,w73,w105,w205,w238,w289] z) [w23,w55,w73,w105,w205,w238,w346] z) [w23,w55,w73,w105,w205,w245] (n (n z [w23,w55,w73,w105,w205,w246,w248] z) [w23,w55,w73,w105,w205,w248,w251] z)) [w23,w55,w73,w105,w205,w248,w253] (n (n (n z [w23,w55,w73,w105,w205,w248,w340] z) [w23,w55,w73,w105,w205,w248,w352] z) [w23,w55,w73,w105,w222,w238,w248] (n z [w23,w55,w73,w121,w134,w195,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaaaab : t6bbaaaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbaaaa := (n t6bbaaaaa [w23,w55,w73,w105,w189,w205,w238] t6bbaaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaaaa : t6bbaaaa.all (blocked 5 t5) = true := by
  simp only [t6bbaaaa, ReplayTree.all, n, ht6bbaaaaa, ht6bbaaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbaaaba := (n (n (n (n (n z [w23,w55,w73,w121,w205,w238,w248] z) [w23,w55,w73,w134,w144,w205,w313] z) [w23,w55,w73,w134,w195,w205,w313] (n (n z [w23,w55,w73,w195,w205,w238,w313] z) [w23,w55,w73,w205,w238,w248,w313] z)) [w23,w55,w84,w105,w134,w177,w205] (n (n (n z [w23,w55,w84,w105,w139,w177,w205] z) [w23,w55,w84,w105,w177,w205,w238] z) [w23,w55,w84,w105,w205,w238] (n (n z [w23,w55,w87,w105,w131,w177,w205] z) [w23,w55,w87,w105,w134,w177,w205] z))) [w23,w55,w87,w105,w177,w205,w238] (n (n (n (n z [w23,w55,w87,w105,w205,w238] z) [w23,w55,w91,w91,w105,w205,w238] z) [w23,w55,w91,w96,w105,w205,w238] (n (n z [w23,w55,w91,w99,w105,w205,w238] z) [w23,w55,w91,w105,w107,w205,w238] z)) [w23,w55,w91,w105,w116,w205,w238] (n (n (n z [w23,w55,w91,w105,w117,w205,w238] z) [w23,w55,w91,w105,w121,w205,w238] z) [w23,w55,w91,w105,w131,w177,w205] (n z [w23,w55,w91,w105,w134,w173,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaaaba : t6bbaaaba.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbaaabb := (n (n (n (n (n z [w23,w55,w91,w105,w134,w177,w222] z) [w23,w55,w91,w105,w134,w177,w296] z) [w23,w55,w91,w105,w134,w195,w205] (n (n z [w23,w55,w91,w105,w134,w205,w238] z) [w23,w55,w91,w105,w134,w205,w263] z)) [w23,w55,w91,w105,w134,w205,w313] (n (n (n z [w23,w55,w91,w105,w144,w205,w238] z) [w23,w55,w91,w105,w149,w205,w238] z) [w23,w55,w91,w105,w158,w205,w238] (n (n z [w23,w55,w91,w105,w159,w205,w238] z) [w23,w55,w91,w105,w166,w205,w238] z))) [w23,w55,w91,w105,w173,w205,w234] (n (n (n (n z [w23,w55,w91,w105,w173,w205,w238] z) [w23,w55,w91,w105,w177,w205,w234] z) [w23,w55,w91,w105,w177,w205,w238] (n (n z [w23,w55,w91,w105,w177,w205,w340] z) [w23,w55,w91,w105,w177,w222,w238] z)) [w23,w55,w91,w105,w177,w238,w296] (n (n (n z [w23,w55,w91,w105,w195,w205,w238] z) [w23,w55,w91,w105,w201,w205,w238] z) [w23,w55,w91,w105,w205,w210,w238] (n z [w23,w55,w91,w105,w205,w215,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaaabb : t6bbaaabb.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbaaab := (n t6bbaaaba [w23,w55,w91,w105,w134,w177,w205] t6bbaaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaaab : t6bbaaab.all (blocked 5 t5) = true := by
  simp only [t6bbaaab, ReplayTree.all, n, ht6bbaaaba, ht6bbaaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbaaa := (n t6bbaaaa [w23,w55,w73,w121,w195,w205,w238] t6bbaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaaa : t6bbaaa.all (blocked 5 t5) = true := by
  simp only [t6bbaaa, ReplayTree.all, n, ht6bbaaaa, ht6bbaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbaabaa := (n (n (n (n (n z [w23,w55,w91,w105,w205,w234] z) [w23,w55,w91,w105,w205,w238] z) [w23,w55,w91,w105,w205,w238,w238] (n (n z [w23,w55,w91,w105,w205,w238,w246] z) [w23,w55,w91,w105,w205,w238,w248] z)) [w23,w55,w91,w105,w205,w238,w251] (n (n (n z [w23,w55,w91,w105,w205,w238,w253] z) [w23,w55,w91,w105,w205,w238,w261] z) [w23,w55,w91,w105,w205,w238,w263] (n (n z [w23,w55,w91,w105,w205,w238,w265] z) [w23,w55,w91,w105,w205,w238,w280] z))) [w23,w55,w91,w105,w205,w238,w289] (n (n (n (n z [w23,w55,w91,w105,w205,w238,w296] z) [w23,w55,w91,w105,w205,w238,w304] z) [w23,w55,w91,w105,w205,w238,w313] (n (n z [w23,w55,w91,w105,w205,w238,w329] z) [w23,w55,w91,w105,w205,w238,w340] z)) [w23,w55,w91,w105,w205,w238,w346] (n (n (n z [w23,w55,w91,w105,w205,w238,w352] z) [w23,w55,w91,w105,w222,w238] z) [w23,w55,w91,w121,w134,w177,w205] (n z [w23,w55,w91,w121,w177,w205,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaabaa : t6bbaabaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbaabab := (n (n (n (n (n z [w23,w55,w91,w134,w177,w205,w313] z) [w23,w55,w91,w134,w205,w313] z) [w23,w55,w96,w105,w134,w195,w205] (n (n z [w23,w55,w105,w107,w134,w195,w205] z) [w23,w55,w105,w116,w134,w195,w205] z)) [w23,w55,w105,w121,w134,w195,w205] (n (n (n z [w23,w55,w105,w131,w142,w177,w205] z) [w23,w55,w105,w131,w177,w195,w205] z) [w23,w55,w105,w131,w195,w205] (n (n z [w23,w55,w105,w134,w134,w195,w205] z) [w23,w55,w105,w134,w139,w177,w205] z))) [w23,w55,w105,w134,w140,w195,w205] (n (n (n (n z [w23,w55,w105,w134,w144,w173,w205] z) [w23,w55,w105,w134,w144,w177,w205] z) [w23,w55,w105,w134,w144,w177,w222] (n (n z [w23,w55,w105,w134,w144,w177,w296] z) [w23,w55,w105,w134,w144,w195,w205] z)) [w23,w55,w105,w134,w144,w205,w238] (n (n (n z [w23,w55,w105,w134,w144,w205,w263] z) [w23,w55,w105,w134,w144,w205,w313] z) [w23,w55,w105,w134,w149,w195,w205] (n z [w23,w55,w105,w134,w150,w195,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaabab : t6bbaabab.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbaaba := (n t6bbaabaa [w23,w55,w91,w121,w205,w238] t6bbaabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaaba : t6bbaaba.all (blocked 5 t5) = true := by
  simp only [t6bbaaba, ReplayTree.all, n, ht6bbaabaa, ht6bbaabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbaabba := (n (n (n (n (n z [w23,w55,w105,w134,w159,w195,w205] z) [w23,w55,w105,w134,w161,w195,w205] z) [w23,w55,w105,w134,w166,w177,w205] (n (n z [w23,w55,w105,w134,w172,w177,w205] z) [w23,w55,w105,w134,w173,w189,w205] z)) [w23,w55,w105,w134,w173,w195,w205] (n (n (n z [w23,w55,w105,w134,w177,w189,w205] z) [w23,w55,w105,w134,w177,w192,w205] z) [w23,w55,w105,w134,w177,w195,w205] (n (n z [w23,w55,w105,w134,w177,w195,w222] z) [w23,w55,w105,w134,w177,w195,w296] z))) [w23,w55,w105,w134,w177,w205,w248] (n (n (n (n z [w23,w55,w105,w134,w177,w205,w271] z) [w23,w55,w105,w134,w177,w205,w289] z) [w23,w55,w105,w134,w177,w205,w346] (n (n z [w23,w55,w105,w134,w189,w205] z) [w23,w55,w105,w134,w192,w205] z)) [w23,w55,w105,w134,w195,w195,w205] (n (n (n z [w23,w55,w105,w134,w195,w201,w205] z) [w23,w55,w105,w134,w195,w203,w205] z) [w23,w55,w105,w134,w195,w205] (n z [w23,w55,w105,w134,w195,w205,w210] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaabba : t6bbaabba.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbaabbb := (n (n (n (n (n z [w23,w55,w105,w134,w195,w205,w218] z) [w23,w55,w105,w134,w195,w205,w222] z) [w23,w55,w105,w134,w195,w205,w238] (n (n z [w23,w55,w105,w134,w195,w205,w248] z) [w23,w55,w105,w134,w195,w205,w251] z)) [w23,w55,w105,w134,w195,w205,w261] (n (n (n z [w23,w55,w105,w134,w195,w205,w263] z) [w23,w55,w105,w134,w195,w205,w271] z) [w23,w55,w105,w134,w195,w205,w280] (n z [w23,w55,w105,w134,w195,w205,w289] z))) [w23,w55,w105,w134,w195,w205,w296] (n (n (n (n z [w23,w55,w105,w134,w195,w205,w313] z) [w23,w55,w105,w134,w195,w205,w321] z) [w23,w55,w105,w134,w195,w205,w329] (n (n z [w23,w55,w105,w134,w195,w205,w340] z) [w23,w55,w105,w134,w195,w205,w346] z)) [w23,w55,w105,w134,w195,w205,w349] (n (n (n z [w23,w55,w105,w134,w195,w222] z) [w23,w55,w105,w134,w205,w238,w248] z) [w23,w55,w105,w134,w205,w248] (n z [w23,w55,w105,w134,w205,w263,w271] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaabbb : t6bbaabbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbaabb := (n t6bbaabba [w23,w55,w105,w134,w195,w205,w215] t6bbaabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaabb : t6bbaabb.all (blocked 5 t5) = true := by
  simp only [t6bbaabb, ReplayTree.all, n, ht6bbaabba, ht6bbaabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbaab := (n t6bbaaba [w23,w55,w105,w134,w158,w195,w205] t6bbaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaab : t6bbaab.all (blocked 5 t5) = true := by
  simp only [t6bbaab, ReplayTree.all, n, ht6bbaaba, ht6bbaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbaa := (n t6bbaaa [w23,w55,w91,w105,w205,w222,w238] t6bbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaa : t6bbaa.all (blocked 5 t5) = true := by
  simp only [t6bbaa, ReplayTree.all, n, ht6bbaaa, ht6bbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbabaaa := (n (n (n (n (n z [w23,w55,w105,w139,w177,w205] z) [w23,w55,w105,w140,w144,w177,w205] z) [w23,w55,w105,w144,w149,w177,w205] (n (n z [w23,w55,w105,w144,w150,w177,w205] z) [w23,w55,w105,w144,w177,w205,w238] z)) [w23,w55,w105,w144,w177,w205,w251] (n (n (n z [w23,w55,w105,w144,w177,w205,w340] z) [w23,w55,w105,w144,w177,w205,w349] z) [w23,w55,w105,w144,w205,w238] (n (n z [w23,w55,w105,w158,w166,w205,w238] z) [w23,w55,w105,w158,w195,w205,w238] z))) [w23,w55,w105,w158,w205,w238,w248] (n (n (n (n z [w23,w55,w105,w166,w177,w205,w238] z) [w23,w55,w105,w166,w205,w238] z) [w23,w55,w105,w177,w195,w238,w296] (n (n z [w23,w55,w105,w177,w238,w248,w296] z) [w23,w55,w105,w195,w205,w238,w296] z)) [w23,w55,w105,w195,w238,w296] (n (n (n z [w23,w55,w105,w205,w238,w248,w296] z) [w23,w55,w121,w134,w144,w177,w205] z) [w23,w55,w121,w134,w177,w195,w205] (n z [w23,w55,w121,w134,w195,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbabaaa : t6bbabaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbabaab := (n (n (n (n (n z [w23,w59,w63,w105,w134,w177,w205] z) [w23,w60,w73,w105,w134,w177,w205] z) [w23,w60,w73,w105,w177,w205,w238] (n (n z [w23,w60,w73,w105,w205,w238] z) [w23,w60,w105,w134,w177,w205] z)) [w23,w63,w65,w73,w105,w205,w238] (n (n (n z [w23,w63,w65,w105,w134,w177,w205] z) [w23,w63,w69,w105,w131,w177,w205] z) [w23,w63,w73,w105,w131,w177,w205] (n (n z [w23,w63,w73,w105,w134,w205,w238] z) [w23,w63,w73,w105,w134,w205,w263] z))) [w23,w63,w73,w105,w149,w205,w238] (n (n (n (n z [w23,w63,w73,w105,w158,w205,w238] z) [w23,w63,w73,w105,w159,w205,w238] z) [w23,w63,w73,w105,w173,w205,w234] (n (n z [w23,w63,w73,w105,w177,w205,w234] z) [w23,w63,w73,w105,w205,w234] z)) [w23,w63,w73,w105,w205,w238,w251] (n (n (n z [w23,w63,w73,w105,w205,w238,w261] z) [w23,w63,w105,w131,w177,w205] z) [w23,w63,w105,w134,w149,w177,w205] (n z [w23,w63,w105,w134,w159,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbabaab : t6bbabaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbabaa := (n t6bbabaaa [w23,w59,w63,w73,w105,w205,w238] t6bbabaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbabaa : t6bbabaa.all (blocked 5 t5) = true := by
  simp only [t6bbabaa, ReplayTree.all, n, ht6bbabaaa, ht6bbabaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbababa := (n (n (n (n (n z [w23,w63,w105,w134,w177,w205,w251] z) [w23,w63,w105,w134,w177,w205,w261] z) [w23,w63,w105,w134,w177,w205,w263] (n (n z [w23,w63,w105,w134,w205,w238] z) [w23,w63,w105,w134,w205,w263] z)) [w23,w63,w105,w158,w177,w205,w238] (n (n (n z [w23,w63,w105,w158,w205,w238] z) [w24,w38,w55,w73,w105,w195,w205] z) [w24,w38,w63,w73,w105,w177,w205] (n (n z [w25,w38,w55,w91,w105,w177,w205] z) [w25,w38,w63,w73,w105,w177,w205] z))) [w26,w38,w55,w73,w105,w177,w222] (n (n (n (n z [w26,w38,w55,w73,w121,w177,w205] z) [w26,w47,w55,w73,w105,w177,w205] z) [w27,w38,w55,w73,w105,w195,w222] (n (n z [w27,w38,w55,w73,w121,w195,w205] z) [w27,w38,w55,w91,w105,w177,w222] z)) [w27,w38,w55,w91,w121,w177,w205] (n (n (n z [w27,w38,w63,w73,w105,w177,w222] z) [w27,w38,w63,w73,w121,w177,w205] z) [w27,w46,w55,w73,w105,w177,w205] (n z [w28,w38,w55,w73,w105,w195,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbababa : t6bbababa.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbababb := (n (n (n (n (n z [w28,w38,w63,w73,w105,w177,w222] z) [w28,w38,w63,w73,w121,w177,w205] z) [w29,w38,w55,w73,w105,w177,w222] (n (n z [w29,w38,w63,w73,w105,w177,w222] z) [w30,w38,w55,w73,w105,w177,w222] z)) [w30,w38,w55,w73,w121,w177,w205] (n (n (n z [w31,w38,w55,w73,w105,w195,w205] z) [w31,w38,w55,w91,w105,w177,w205] z) [w31,w38,w63,w73,w105,w177,w205] (n z [w32,w38,w55,w73,w105,w195,w222] z))) [w32,w38,w55,w91,w121,w177,w205] (n (n (n (n z [w32,w38,w63,w73,w105,w177,w222] z) [w32,w38,w63,w73,w121,w177,w205] z) [w33,w38,w55,w73,w121,w177,w205] (n (n z [w33,w38,w63,w73,w121,w177,w205] z) [w34,w38,w55,w73,w105,w177,w222] z)) [w34,w38,w55,w73,w121,w177,w205] (n (n (n z [w35,w38,w55,w73,w105,w195,w205] z) [w35,w38,w55,w91,w105,w177,w205] z) [w35,w38,w63,w73,w105,w177,w205] (n z [w36,w38,w55,w73,w105,w195,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbababb : t6bbababb.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbabab := (n t6bbababa [w28,w38,w55,w91,w121,w177,w205] t6bbababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbabab : t6bbabab.all (blocked 5 t5) = true := by
  simp only [t6bbabab, ReplayTree.all, n, ht6bbababa, ht6bbababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbaba := (n t6bbabaa [w23,w63,w105,w134,w177,w205,w238] t6bbabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaba : t6bbaba.all (blocked 5 t5) = true := by
  simp only [t6bbaba, ReplayTree.all, n, ht6bbabaa, ht6bbabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbabbaa := (n (n (n (n (n z [w36,w38,w63,w73,w105,w177,w222] z) [w36,w38,w63,w73,w121,w177,w205] z) [w36,w50,w55,w73,w105,w177,w222] (n (n z [w36,w50,w55,w73,w121,w177,w205] z) [w38,w43,w55,w73,w105,w177,w222] z)) [w38,w43,w55,w73,w121,w177,w205] (n (n (n z [w38,w45,w55,w73,w105,w195,w205] z) [w38,w45,w55,w91,w105,w177,w205] z) [w38,w45,w63,w73,w105,w177,w205] (n (n z [w38,w46,w55,w73,w105,w177,w222] z) [w38,w46,w55,w73,w121,w177,w205] z))) [w38,w47,w55,w73,w105,w195,w222] (n (n (n (n z [w38,w47,w55,w73,w121,w195,w205] z) [w38,w47,w55,w91,w105,w177,w222] z) [w38,w47,w55,w91,w121,w177,w205] (n (n z [w38,w47,w63,w73,w105,w177,w222] z) [w38,w47,w63,w73,w121,w177,w205] z)) [w38,w50,w55,w69,w105,w177,w222] (n (n (n z [w38,w50,w55,w69,w121,w177,w205] z) [w38,w50,w55,w73,w105,w173,w222] z) [w38,w50,w55,w73,w105,w177,w221] (n z [w38,w50,w55,w73,w105,w177,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbabbaa : t6bbabbaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbabbab := (n (n (n (n (n z [w38,w50,w55,w73,w105,w222,w238] z) [w38,w50,w55,w73,w105,w222,w248] z) [w38,w50,w55,w73,w105,w222,w263] (n (n z [w38,w50,w55,w73,w120,w177,w205] z) [w38,w50,w55,w73,w121,w173,w205] z)) [w38,w50,w55,w73,w121,w177,w205] (n (n (n z [w38,w50,w55,w73,w121,w177,w222] z) [w38,w50,w55,w73,w121,w177,w296] z) [w38,w50,w55,w73,w121,w195,w205] (n (n z [w38,w50,w55,w73,w121,w205,w238] z) [w38,w50,w55,w73,w121,w205,w248] z))) [w38,w50,w55,w73,w121,w205,w263] (n (n (n (n z [w38,w50,w55,w73,w121,w205,w313] z) [w38,w50,w55,w73,w177,w222,w313] z) [w38,w50,w55,w73,w205,w222,w313] (n (n z [w38,w50,w55,w91,w105,w177,w222] z) [w38,w50,w55,w91,w121,w177,w205] z)) [w38,w50,w55,w105,w121,w177,w296] (n (n (n z [w38,w50,w55,w105,w134,w177,w222] z) [w38,w50,w55,w105,w144,w177,w222] z) [w38,w50,w55,w105,w158,w177,w222] (n z [w38,w50,w55,w105,w177,w222,w296] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbabbab : t6bbabbab.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbabba := (n t6bbabbaa [w38,w50,w55,w73,w105,w195,w222] t6bbabbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbabba : t6bbabba.all (blocked 5 t5) = true := by
  simp only [t6bbabba, ReplayTree.all, n, ht6bbabbaa, ht6bbabbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbabbba := (n (n (n (n (n z [w38,w50,w55,w121,w144,w177,w205] z) [w38,w50,w55,w121,w158,w177,w205] z) [w38,w50,w63,w73,w105,w177,w222] (n (n z [w38,w50,w63,w73,w121,w177,w205] z) [w38,w55,w59,w73,w105,w195,w222] z)) [w38,w55,w59,w91,w121,w177,w205] (n (n (n z [w38,w55,w60,w73,w105,w177,w222] z) [w38,w55,w60,w73,w121,w177,w205] z) [w38,w55,w63,w69,w105,w177,w222] (n (n z [w38,w55,w63,w69,w121,w177,w205] z) [w38,w55,w63,w73,w105,w173,w222] z))) [w38,w55,w63,w73,w105,w177,w222] (n (n (n (n z [w38,w55,w63,w73,w105,w195,w222] z) [w38,w55,w63,w73,w105,w222,w238] z) [w38,w55,w63,w73,w105,w222,w263] (n (n z [w38,w55,w63,w73,w105,w222,w271] z) [w38,w55,w63,w73,w121,w173,w205] z)) [w38,w55,w63,w73,w121,w177,w205] (n (n (n z [w38,w55,w63,w73,w121,w177,w222] z) [w38,w55,w63,w73,w121,w177,w296] z) [w38,w55,w63,w73,w121,w195,w205] (n z [w38,w55,w63,w73,w121,w205,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbabbba : t6bbabbba.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbabbbb := (n (n (n (n (n z [w38,w55,w63,w73,w121,w205,w271] z) [w38,w55,w63,w73,w121,w205,w313] z) [w38,w55,w63,w73,w177,w222,w313] (n (n z [w38,w55,w63,w73,w205,w222,w313] z) [w38,w55,w63,w91,w105,w177,w222] z)) [w38,w55,w63,w91,w121,w177,w205] (n (n (n z [w38,w55,w63,w105,w121,w177,w296] z) [w38,w55,w63,w105,w134,w177,w222] z) [w38,w55,w63,w105,w158,w177,w222] (n z [w38,w55,w63,w105,w166,w177,w222] z))) [w38,w55,w63,w105,w177,w222,w296] (n (n (n (n z [w38,w55,w63,w121,w134,w177,w205] z) [w38,w55,w63,w121,w158,w177,w205] z) [w38,w55,w63,w121,w166,w177,w205] (n (n z [w38,w55,w65,w73,w105,w192,w205] z) [w38,w55,w65,w73,w105,w195,w222] z)) [w38,w55,w65,w73,w121,w195,w205] (n (n (n z [w38,w55,w65,w84,w105,w177,w205] z) [w38,w55,w65,w91,w105,w177,w222] z) [w38,w55,w65,w91,w121,w177,w205] (n z [w38,w55,w68,w73,w105,w177,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbabbbb : t6bbabbbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbabbb := (n t6bbabbba [w38,w55,w63,w73,w121,w205,w263] t6bbabbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbabbb : t6bbabbb.all (blocked 5 t5) = true := by
  simp only [t6bbabbb, ReplayTree.all, n, ht6bbabbba, ht6bbabbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbabb := (n t6bbabba [w38,w50,w55,w121,w134,w177,w205] t6bbabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbabb : t6bbabb.all (blocked 5 t5) = true := by
  simp only [t6bbabb, ReplayTree.all, n, ht6bbabba, ht6bbabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbab := (n t6bbaba [w36,w38,w55,w91,w121,w177,w205] t6bbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbab : t6bbab.all (blocked 5 t5) = true := by
  simp only [t6bbab, ReplayTree.all, n, ht6bbaba, ht6bbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bba := (n t6bbaa [w23,w55,w105,w134,w205,w271] t6bbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bba : t6bba.all (blocked 5 t5) = true := by
  simp only [t6bba, ReplayTree.all, n, ht6bbaa, ht6bbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbbaaaa := (n (n (n (n (n z [w38,w55,w69,w73,w105,w195,w222] z) [w38,w55,w69,w87,w105,w177,w222] z) [w38,w55,w69,w87,w121,w177,w205] (n (n z [w38,w55,w69,w91,w121,w177,w205] z) [w38,w55,w69,w94,w105,w195,w205] z)) [w38,w55,w69,w105,w177,w195,w222] (n (n (n z [w38,w55,w69,w105,w195,w205,w222] z) [w38,w55,w69,w105,w195,w222] z) [w38,w55,w73,w80,w121,w177,w205] (n (n z [w38,w55,w73,w84,w121,w177,w205] z) [w38,w55,w73,w87,w105,w177,w222] z))) [w38,w55,w73,w87,w121,w177,w205] (n (n (n (n z [w38,w55,w73,w91,w105,w195,w222] z) [w38,w55,w73,w91,w121,w173,w205] z) [w38,w55,w73,w91,w121,w177,w205] (n (n z [w38,w55,w73,w91,w121,w177,w222] z) [w38,w55,w73,w91,w121,w177,w296] z)) [w38,w55,w73,w91,w121,w195,w205] (n (n (n z [w38,w55,w73,w91,w121,w205,w238] z) [w38,w55,w73,w91,w121,w205,w263] z) [w38,w55,w73,w91,w121,w205,w313] (n z [w38,w55,w73,w94,w105,w195,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbaaaa : t6bbbaaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbaaab := (n (n (n (n (n z [w38,w55,w73,w96,w121,w195,w205] z) [w38,w55,w73,w105,w107,w195,w222] z) [w38,w55,w73,w105,w116,w195,w222] (n (n z [w38,w55,w73,w105,w121,w189,w205] z) [w38,w55,w73,w105,w121,w195,w222] z)) [w38,w55,w73,w105,w134,w195,w222] (n (n (n z [w38,w55,w73,w105,w149,w195,w222] z) [w38,w55,w73,w105,w158,w195,w222] z) [w38,w55,w73,w105,w159,w195,w222] (n (n z [w38,w55,w73,w105,w173,w189,w222] z) [w38,w55,w73,w105,w173,w195,w222] z))) [w38,w55,w73,w105,w177,w184,w222] (n (n (n (n z [w38,w55,w73,w105,w177,w189,w222] z) [w38,w55,w73,w105,w177,w192,w222] z) [w38,w55,w73,w105,w177,w195,w222] (n (n z [w38,w55,w73,w105,w177,w222,w248] z) [w38,w55,w73,w105,w177,w222,w271] z)) [w38,w55,w73,w105,w184,w195,w222] (n (n (n z [w38,w55,w73,w105,w184,w205,w222] z) [w38,w55,w73,w105,w184,w222] z) [w38,w55,w73,w105,w189,w198,w205] (n z [w38,w55,w73,w105,w189,w205,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbaaab : t6bbbaaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbaaa := (n t6bbbaaaa [w38,w55,w73,w96,w105,w195,w222] t6bbbaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbaaa : t6bbbaaa.all (blocked 5 t5) = true := by
  simp only [t6bbbaaa, ReplayTree.all, n, ht6bbbaaaa, ht6bbbaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbbaaba := (n (n (n (n (n z [w38,w55,w73,w105,w192,w205,w222] z) [w38,w55,w73,w105,w192,w222] z) [w38,w55,w73,w105,w195,w195,w222] (n (n z [w38,w55,w73,w105,w195,w198,w205] z) [w38,w55,w73,w105,w195,w201,w222] z)) [w38,w55,w73,w105,w195,w203,w222] (n (n (n z [w38,w55,w73,w105,w195,w205,w222] z) [w38,w55,w73,w105,w195,w210,w222] z) [w38,w55,w73,w105,w195,w215,w222] (n (n z [w38,w55,w73,w105,w195,w218,w222] z) [w38,w55,w73,w105,w195,w222] z))) [w38,w55,w73,w105,w195,w222,w222] (n (n (n (n z [w38,w55,w73,w105,w195,w222,w223] z) [w38,w55,w73,w105,w195,w222,w224] z) [w38,w55,w73,w105,w195,w222,w225] (n (n z [w38,w55,w73,w105,w195,w222,w238] z) [w38,w55,w73,w105,w195,w222,w248] z)) [w38,w55,w73,w105,w195,w222,w251] (n (n (n z [w38,w55,w73,w105,w195,w222,w256] z) [w38,w55,w73,w105,w195,w222,w261] z) [w38,w55,w73,w105,w195,w222,w263] (n z [w38,w55,w73,w105,w195,w222,w271] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbaaba : t6bbbaaba.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbaabb := (n (n (n (n (n z [w38,w55,w73,w105,w195,w222,w280] z) [w38,w55,w73,w105,w195,w222,w289] z) [w38,w55,w73,w105,w195,w222,w296] (n (n z [w38,w55,w73,w105,w195,w222,w307] z) [w38,w55,w73,w105,w195,w222,w313] z)) [w38,w55,w73,w105,w195,w222,w321] (n (n (n z [w38,w55,w73,w105,w195,w222,w329] z) [w38,w55,w73,w105,w195,w222,w336] z) [w38,w55,w73,w105,w205,w222,w248] (n (n z [w38,w55,w73,w105,w205,w222,w271] z) [w38,w55,w73,w105,w222,w238,w248] z))) [w38,w55,w73,w105,w222,w248] (n (n (n (n z [w38,w55,w73,w105,w222,w263,w271] z) [w38,w55,w73,w105,w222,w271] z) [w38,w55,w73,w121,w144,w177,w205] (n (n z [w38,w55,w73,w121,w166,w177,w205] z) [w38,w55,w73,w121,w173,w189,w205] z)) [w38,w55,w73,w121,w177,w189,w205] (n (n (n z [w38,w55,w73,w121,w177,w195,w222] z) [w38,w55,w73,w121,w189,w205] z) [w38,w55,w73,w121,w195,w205,w215] (n z [w38,w55,w73,w121,w195,w205,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbaabb : t6bbbaabb.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbaab := (n t6bbbaaba [w38,w55,w73,w105,w195,w222,w273] t6bbbaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbaab : t6bbbaab.all (blocked 5 t5) = true := by
  simp only [t6bbbaab, ReplayTree.all, n, ht6bbbaaba, ht6bbbaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbbaa := (n t6bbbaaa [w38,w55,w73,w105,w189,w222] t6bbbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbaa : t6bbbaa.all (blocked 5 t5) = true := by
  simp only [t6bbbaa, ReplayTree.all, n, ht6bbbaaa, ht6bbbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbbabaa := (n (n (n (n (n z [w38,w55,w73,w177,w195,w222,w313] z) [w38,w55,w73,w195,w205,w222,w313] z) [w38,w55,w73,w195,w222,w313] (n (n z [w38,w55,w80,w91,w121,w177,w205] z) [w38,w55,w80,w105,w121,w177,w205] z)) [w38,w55,w80,w121,w177,w205] (n (n (n z [w38,w55,w84,w105,w121,w177,w205] z) [w38,w55,w84,w121,w177,w205] z) [w38,w55,w87,w94,w105,w177,w205] (n (n z [w38,w55,w87,w105,w121,w177,w205] z) [w38,w55,w87,w105,w177,w205,w222] z))) [w38,w55,w87,w105,w177,w222] (n (n (n (n z [w38,w55,w87,w121,w177,w205] z) [w38,w55,w91,w91,w121,w177,w205] z) [w38,w55,w91,w94,w105,w177,w205] (n (n z [w38,w55,w91,w96,w121,w177,w205] z) [w38,w55,w91,w99,w121,w177,w205] z)) [w38,w55,w91,w105,w116,w177,w222] (n (n (n z [w38,w55,w91,w105,w121,w173,w205] z) [w38,w55,w91,w105,w121,w177,w205] z) [w38,w55,w91,w105,w121,w177,w222] (n z [w38,w55,w91,w105,w121,w177,w296] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbabaa : t6bbbabaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbabab := (n (n (n (n (n z [w38,w55,w91,w105,w121,w205,w238] z) [w38,w55,w91,w105,w121,w205,w263] z) [w38,w55,w91,w105,w121,w205,w313] (n (n z [w38,w55,w91,w105,w173,w198,w205] z) [w38,w55,w91,w105,w177,w195,w222] z)) [w38,w55,w91,w105,w177,w198,w205] (n (n (n z [w38,w55,w91,w105,w177,w201,w222] z) [w38,w55,w91,w105,w195,w205,w222] z) [w38,w55,w91,w105,w195,w222] (n (n z [w38,w55,w91,w107,w121,w177,w205] z) [w38,w55,w91,w116,w121,w177,w205] z))) [w38,w55,w91,w117,w121,w177,w205] (n (n (n (n z [w38,w55,w91,w121,w121,w177,w205] z) [w38,w55,w91,w121,w122,w177,w205] z) [w38,w55,w91,w121,w123,w177,w205] (n (n z [w38,w55,w91,w121,w124,w177,w205] z) [w38,w55,w91,w121,w134,w177,w205] z)) [w38,w55,w91,w121,w144,w177,w205] (n (n (n z [w38,w55,w91,w121,w149,w177,w205] z) [w38,w55,w91,w121,w154,w177,w205] z) [w38,w55,w91,w121,w158,w177,w205] (n z [w38,w55,w91,w121,w159,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbabab : t6bbbabab.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbaba := (n t6bbbabaa [w38,w55,w91,w105,w121,w195,w205] t6bbbabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbaba : t6bbbaba.all (blocked 5 t5) = true := by
  simp only [t6bbbaba, ReplayTree.all, n, ht6bbbabaa, ht6bbbabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbbabba := (n (n (n (n (n z [w38,w55,w91,w121,w169,w177,w205] z) [w38,w55,w91,w121,w173,w177,w205] z) [w38,w55,w91,w121,w173,w205] (n (n z [w38,w55,w91,w121,w177,w195,w205] z) [w38,w55,w91,w121,w177,w201,w205] z)) [w38,w55,w91,w121,w177,w205] (n (n (n z [w38,w55,w91,w121,w177,w205,w210] z) [w38,w55,w91,w121,w177,w205,w215] z) [w38,w55,w91,w121,w177,w205,w222] (n (n z [w38,w55,w91,w121,w177,w205,w238] z) [w38,w55,w91,w121,w177,w205,w251] z))) [w38,w55,w91,w121,w177,w205,w261] (n (n (n (n z [w38,w55,w91,w121,w177,w205,w263] z) [w38,w55,w91,w121,w177,w205,w280] z) [w38,w55,w91,w121,w177,w205,w289] (n (n z [w38,w55,w91,w121,w177,w205,w296] z) [w38,w55,w91,w121,w177,w205,w304] z)) [w38,w55,w91,w121,w177,w205,w313] (n (n (n z [w38,w55,w91,w121,w177,w205,w324] z) [w38,w55,w91,w121,w177,w205,w329] z) [w38,w55,w91,w121,w177,w205,w336] (n z [w38,w55,w91,w121,w177,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbabba : t6bbbabba.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbabbb := (n (n (n (n (n z [w38,w55,w91,w121,w195,w205] z) [w38,w55,w91,w121,w205,w238] z) [w38,w55,w91,w121,w205,w263] (n (n z [w38,w55,w91,w121,w205,w313] z) [w38,w55,w105,w121,w144,w177,w205] z)) [w38,w55,w105,w121,w166,w177,w205] (n (n (n z [w38,w55,w105,w134,w177,w195,w222] z) [w38,w55,w105,w134,w195,w205,w222] z) [w38,w55,w105,w134,w195,w222] (n z [w38,w55,w105,w158,w177,w195,w222] z))) [w38,w55,w105,w158,w195,w205,w222] (n (n (n (n z [w38,w55,w105,w158,w195,w222] z) [w38,w55,w105,w177,w195,w222,w296] z) [w38,w55,w105,w195,w205,w222,w296] (n (n z [w38,w55,w105,w195,w222,w296] z) [w38,w55,w121,w134,w144,w177,w205] z)) [w38,w55,w121,w144,w177,w205] (n (n (n z [w38,w55,w121,w158,w166,w177,w205] z) [w38,w55,w121,w166,w177,w205] z) [w38,w59,w63,w73,w105,w177,w222] (n z [w38,w59,w63,w73,w121,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbabbb : t6bbbabbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbabb := (n t6bbbabba [w38,w55,w91,w121,w177,w296] t6bbbabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbabb : t6bbbabb.all (blocked 5 t5) = true := by
  simp only [t6bbbabb, ReplayTree.all, n, ht6bbbabba, ht6bbbabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbbab := (n t6bbbaba [w38,w55,w91,w121,w166,w177,w205] t6bbbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbab : t6bbbab.all (blocked 5 t5) = true := by
  simp only [t6bbbab, ReplayTree.all, n, ht6bbbaba, ht6bbbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbba := (n t6bbbaa [w38,w55,w73,w121,w195,w222] t6bbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbba : t6bbba.all (blocked 5 t5) = true := by
  simp only [t6bbba, ReplayTree.all, n, ht6bbbaa, ht6bbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbbbaaa := (n (n (n (n (n z [w38,w60,w73,w105,w177,w205,w222] z) [w38,w60,w73,w105,w177,w222] z) [w38,w60,w73,w121,w177,w205] (n (n z [w38,w63,w63,w73,w105,w177,w222] z) [w38,w63,w63,w73,w121,w177,w205] z)) [w38,w63,w65,w73,w105,w177,w222] (n (n (n z [w38,w63,w65,w73,w121,w177,w205] z) [w38,w63,w67,w73,w105,w177,w222] z) [w38,w63,w67,w73,w121,w177,w205] (n (n z [w38,w63,w68,w73,w105,w177,w222] z) [w38,w63,w68,w73,w121,w177,w205] z))) [w38,w63,w69,w73,w105,w177,w222] (n (n (n (n z [w38,w63,w69,w73,w121,w177,w205] z) [w38,w63,w69,w94,w105,w177,w205] z) [w38,w63,w69,w105,w121,w177,w205] (n (n z [w38,w63,w69,w105,w177,w205,w222] z) [w38,w63,w69,w105,w177,w222] z)) [w38,w63,w69,w121,w177,w205] (n (n (n z [w38,w63,w73,w91,w105,w177,w222] z) [w38,w63,w73,w91,w121,w177,w205] z) [w38,w63,w73,w94,w105,w177,w205] (n z [w38,w63,w73,w96,w105,w177,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbbaaa : t6bbbbaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbbaab := (n (n (n (n (n z [w38,w63,w73,w105,w107,w177,w222] z) [w38,w63,w73,w105,w116,w177,w222] z) [w38,w63,w73,w105,w121,w173,w205] (n (n z [w38,w63,w73,w105,w121,w177,w205] z) [w38,w63,w73,w105,w121,w177,w222] z)) [w38,w63,w73,w105,w121,w195,w205] (n (n (n z [w38,w63,w73,w105,w121,w205,w238] z) [w38,w63,w73,w105,w121,w205,w263] z) [w38,w63,w73,w105,w121,w205,w271] (n (n z [w38,w63,w73,w105,w121,w205,w313] z) [w38,w63,w73,w105,w134,w177,w222] z))) [w38,w63,w73,w105,w149,w177,w222] (n (n (n (n z [w38,w63,w73,w105,w158,w177,w222] z) [w38,w63,w73,w105,w159,w177,w222] z) [w38,w63,w73,w105,w166,w177,w222] (n (n z [w38,w63,w73,w105,w167,w177,w222] z) [w38,w63,w73,w105,w173,w177,w222] z)) [w38,w63,w73,w105,w173,w198,w205] (n (n (n z [w38,w63,w73,w105,w173,w205,w222] z) [w38,w63,w73,w105,w173,w222] z) [w38,w63,w73,w105,w177,w195,w222] (n z [w38,w63,w73,w105,w177,w198,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbbaab : t6bbbbaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbbaa := (n t6bbbbaaa [w38,w63,w73,w96,w121,w177,w205] t6bbbbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbbaa : t6bbbbaa.all (blocked 5 t5) = true := by
  simp only [t6bbbbaa, ReplayTree.all, n, ht6bbbbaaa, ht6bbbbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbbbaba := (n (n (n (n (n z [w38,w63,w73,w105,w177,w205,w222] z) [w38,w63,w73,w105,w177,w205,w336] z) [w38,w63,w73,w105,w177,w210,w222] (n (n z [w38,w63,w73,w105,w177,w215,w222] z) [w38,w63,w73,w105,w177,w222] z)) [w38,w63,w73,w105,w177,w222,w222] (n (n (n z [w38,w63,w73,w105,w177,w222,w223] z) [w38,w63,w73,w105,w177,w222,w224] z) [w38,w63,w73,w105,w177,w222,w238] (n (n z [w38,w63,w73,w105,w177,w222,w251] z) [w38,w63,w73,w105,w177,w222,w256] z))) [w38,w63,w73,w105,w177,w222,w261] (n (n (n (n z [w38,w63,w73,w105,w177,w222,w263] z) [w38,w63,w73,w105,w177,w222,w269] z) [w38,w63,w73,w105,w177,w222,w271] (n (n z [w38,w63,w73,w105,w177,w222,w273] z) [w38,w63,w73,w105,w177,w222,w275] z)) [w38,w63,w73,w105,w177,w222,w280] (n (n (n z [w38,w63,w73,w105,w177,w222,w296] z) [w38,w63,w73,w105,w177,w222,w307] z) [w38,w63,w73,w105,w177,w222,w313] (n z [w38,w63,w73,w105,w177,w222,w329] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbbaba : t6bbbbaba.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbbabb := (n (n (n (n (n z [w38,w63,w73,w105,w195,w205,w222] z) [w38,w63,w73,w105,w195,w222] z) [w38,w63,w73,w105,w205,w222,w238] (n (n z [w38,w63,w73,w105,w205,w222,w263] z) [w38,w63,w73,w105,w205,w222,w271] z)) [w38,w63,w73,w105,w205,w222,w313] (n (n (n z [w38,w63,w73,w105,w222,w238] z) [w38,w63,w73,w105,w222,w263] z) [w38,w63,w73,w105,w222,w271] (n z [w38,w63,w73,w107,w121,w177,w205] z))) [w38,w63,w73,w116,w121,w177,w205] (n (n (n (n z [w38,w63,w73,w121,w121,w177,w205] z) [w38,w63,w73,w121,w122,w177,w205] z) [w38,w63,w73,w121,w123,w177,w205] (n (n z [w38,w63,w73,w121,w134,w177,w205] z) [w38,w63,w73,w121,w149,w177,w205] z)) [w38,w63,w73,w121,w154,w177,w205] (n (n (n z [w38,w63,w73,w121,w158,w177,w205] z) [w38,w63,w73,w121,w159,w177,w205] z) [w38,w63,w73,w121,w166,w177,w205] (n z [w38,w63,w73,w121,w167,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbbabb : t6bbbbabb.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbbab := (n t6bbbbaba [w38,w63,w73,w105,w177,w222,w336] t6bbbbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbbab : t6bbbbab.all (blocked 5 t5) = true := by
  simp only [t6bbbbab, ReplayTree.all, n, ht6bbbbaba, ht6bbbbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbbba := (n t6bbbbaa [w38,w63,w73,w105,w177,w201,w222] t6bbbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbba : t6bbbba.all (blocked 5 t5) = true := by
  simp only [t6bbbba, ReplayTree.all, n, ht6bbbbaa, ht6bbbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbbbbaa := (n (n (n (n (n z [w38,w63,w73,w121,w171,w177,w205] z) [w38,w63,w73,w121,w173,w177,w205] z) [w38,w63,w73,w121,w173,w205] (n (n z [w38,w63,w73,w121,w177,w195,w205] z) [w38,w63,w73,w121,w177,w201,w205] z)) [w38,w63,w73,w121,w177,w205] (n (n (n z [w38,w63,w73,w121,w177,w205,w210] z) [w38,w63,w73,w121,w177,w205,w215] z) [w38,w63,w73,w121,w177,w205,w222] (n (n z [w38,w63,w73,w121,w177,w205,w238] z) [w38,w63,w73,w121,w177,w205,w251] z))) [w38,w63,w73,w121,w177,w205,w261] (n (n (n (n z [w38,w63,w73,w121,w177,w205,w263] z) [w38,w63,w73,w121,w177,w205,w269] z) [w38,w63,w73,w121,w177,w205,w271] (n (n z [w38,w63,w73,w121,w177,w205,w280] z) [w38,w63,w73,w121,w177,w205,w296] z)) [w38,w63,w73,w121,w177,w205,w313] (n (n (n z [w38,w63,w73,w121,w177,w205,w324] z) [w38,w63,w73,w121,w177,w205,w329] z) [w38,w63,w73,w121,w177,w205,w336] (n z [w38,w63,w73,w121,w177,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbbbaa : t6bbbbbaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbbbab := (n (n (n (n (n z [w38,w63,w73,w121,w205,w238] z) [w38,w63,w73,w121,w205,w263] z) [w38,w63,w73,w121,w205,w271] (n (n z [w38,w63,w73,w121,w205,w313] z) [w38,w63,w91,w105,w121,w177,w205] z)) [w38,w63,w91,w105,w177,w205,w222] (n (n (n z [w38,w63,w91,w105,w177,w222] z) [w38,w63,w91,w121,w177,w205] z) [w38,w63,w105,w121,w134,w177,w205] (n (n z [w38,w63,w105,w121,w158,w177,w205] z) [w38,w63,w105,w121,w166,w177,w205] z))) [w38,w63,w105,w121,w177,w205,w296] (n (n (n (n z [w38,w63,w105,w134,w177,w205,w222] z) [w38,w63,w105,w134,w177,w222] z) [w38,w63,w105,w158,w177,w205,w222] (n (n z [w38,w63,w105,w158,w177,w222] z) [w38,w63,w105,w166,w177,w205,w222] z)) [w38,w63,w105,w166,w177,w222] (n (n (n z [w38,w63,w105,w177,w205,w222,w296] z) [w38,w63,w105,w177,w222,w296] z) [w38,w63,w121,w134,w177,w205] (n z [w38,w63,w121,w158,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbbbab : t6bbbbbab.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbbba := (n t6bbbbbaa [w38,w63,w73,w121,w195,w205] t6bbbbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbbba : t6bbbbba.all (blocked 5 t5) = true := by
  simp only [t6bbbbba, ReplayTree.all, n, ht6bbbbbaa, ht6bbbbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbbbbba := (n (n (n (n (n z [w45,w50,w55,w73,w105,w177,w205] z) [w46,w55,w65,w73,w105,w177,w205] z) [w46,w55,w73,w105,w121,w177,w205] (n (n z [w46,w55,w73,w105,w177,w205,w222] z) [w46,w55,w73,w105,w177,w222] z)) [w46,w55,w73,w121,w177,w205] (n (n (n z [w47,w50,w55,w73,w105,w177,w222] z) [w47,w50,w55,w73,w121,w177,w205] z) [w50,w55,w73,w105,w121,w205,w238] (n (n z [w50,w55,w73,w105,w134,w177,w222] z) [w50,w55,w73,w105,w149,w177,w222] z))) [w50,w55,w73,w105,w177,w222,w238] (n (n (n (n z [w50,w55,w73,w105,w177,w222,w251] z) [w50,w55,w73,w105,w177,w222,w256] z) [w50,w55,w73,w105,w205,w222,w238] (n (n z [w50,w55,w73,w105,w222,w238] z) [w50,w55,w73,w121,w134,w177,w205] z)) [w50,w55,w73,w121,w149,w177,w205] (n (n (n z [w50,w55,w73,w121,w154,w177,w205] z) [w50,w55,w73,w121,w177,w205,w238] z) [w50,w55,w73,w121,w177,w205,w251] (n z [w50,w55,w73,w121,w205,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbbbba : t6bbbbbba.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbbbbb := (n (n (n (n (n z [w50,w55,w105,w134,w177,w205,w222] z) [w50,w55,w105,w134,w177,w222] z) [w50,w55,w121,w134,w177,w205] (n (n z [w55,w63,w73,w105,w177,w222,w238] z) [w55,w63,w73,w105,w205,w222,w238] z)) [w55,w63,w73,w105,w222,w238] (n (n (n z [w55,w63,w73,w121,w134,w177,w205] z) [w55,w63,w105,w121,w134,w177,w205] z) [w55,w63,w121,w134,w177,w205] (n z [w55,w73,w91,w121,w134,w177,w205] z))) [w55,w73,w105,w177,w195,w222,w238] (n (n (n (n z [w55,w73,w105,w177,w222,w238,w248] z) [w55,w73,w105,w195,w205,w222,w238] z) [w55,w73,w105,w195,w222,w238] (n (n z [w55,w73,w105,w205,w222,w238,w248] z) [w55,w73,w105,w222,w238,w248] z)) [w55,w73,w121,w134,w144,w177,w205] (n (n (n z [w55,w91,w105,w121,w134,w177,w205] z) [w55,w91,w121,w134,w177,w205] z) [w55,w105,w121,w134,w144,w177,w205] (n z [w55,w121,w134,w144,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbbbbb : t6bbbbbbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbbbb := (n t6bbbbbba [w50,w55,w105,w121,w134,w177,w205] t6bbbbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbbbb : t6bbbbbb.all (blocked 5 t5) = true := by
  simp only [t6bbbbbb, ReplayTree.all, n, ht6bbbbbba, ht6bbbbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbbbb := (n t6bbbbba [w38,w63,w121,w166,w177,w205] t6bbbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbbb : t6bbbbb.all (blocked 5 t5) = true := by
  simp only [t6bbbbb, ReplayTree.all, n, ht6bbbbba, ht6bbbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbbb := (n t6bbbba [w38,w63,w73,w121,w169,w177,w205] t6bbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbb : t6bbbb.all (blocked 5 t5) = true := by
  simp only [t6bbbb, ReplayTree.all, n, ht6bbbba, ht6bbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbb := (n t6bbba [w38,w60,w73,w105,w121,w177,w205] t6bbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbb : t6bbb.all (blocked 5 t5) = true := by
  simp only [t6bbb, ReplayTree.all, n, ht6bbba, ht6bbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bb := (n t6bba [w38,w55,w68,w73,w121,w177,w205] t6bbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bb : t6bb.all (blocked 5 t5) = true := by
  simp only [t6bb, ReplayTree.all, n, ht6bba, ht6bbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6b := (n t6ba [w23,w55,w69,w105,w195,w205,w238] t6bb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6b : t6b.all (blocked 5 t5) = true := by
  simp only [t6b, ReplayTree.all, n, ht6ba, ht6bb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6 := (n t6a [w23,w38,w50,w55,w105,w177,w296] t6b)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6 : t6.all (blocked 5 t5) = true := by
  simp only [t6, ReplayTree.all, n, ht6a, ht6b, Bool.true_and, Bool.and_true]
  decide +kernel
theorem s6 : sound 6 t6 := layer_sound s5 ht6
def t7aaaaa := (n (n (n (n (n z [w0,w17,w23,w38,w55,w73,w205,w313] z) [w0,w17,w23,w38,w55,w105,w177,w296] (n z [w0,w17,w23,w55,w73,w105,w205,w238] z)) [w0,w17,w23,w55,w105,w134,w177,w205] (n (n z [w0,w17,w38,w55,w73,w105,w177,w222] z) [w0,w17,w38,w55,w73,w121,w177,w205] (n z [w0,w23,w38,w55,w73,w105,w195,w205] z))) [w0,w23,w38,w55,w91,w105,w177,w205] (n (n (n z [w0,w23,w38,w63,w73,w105,w177,w205] z) [w1,w17,w23,w38,w55,w73,w205,w313] (n z [w1,w17,w23,w38,w55,w105,w177,w296] z)) [w1,w17,w23,w55,w73,w105,w205,w238] (n (n z [w1,w17,w23,w55,w105,w134,w177,w205] z) [w1,w17,w38,w55,w73,w105,w177,w222] (n z [w1,w17,w38,w55,w73,w121,w177,w205] z)))) [w1,w23,w38,w55,w73,w105,w195,w205] (n (n (n (n z [w1,w23,w38,w55,w91,w105,w177,w205] z) [w1,w23,w38,w63,w73,w105,w177,w205] (n z [w2,w17,w23,w38,w55,w73,w205,w313] z)) [w2,w17,w23,w38,w55,w105,w177,w296] (n (n z [w2,w17,w23,w55,w73,w105,w205,w238] z) [w2,w17,w23,w55,w105,w134,w177,w205] (n z [w2,w17,w38,w55,w73,w105,w177,w222] z))) [w2,w17,w38,w55,w73,w121,w177,w205] (n (n (n z [w2,w23,w38,w55,w73,w105,w195,w205] z) [w2,w23,w38,w55,w91,w105,w177,w205] (n z [w2,w23,w38,w63,w73,w105,w177,w205] z)) [w3,w17,w23,w38,w55,w73,w205,w313] (n (n z [w3,w17,w23,w38,w55,w105,w177,w296] z) [w3,w17,w23,w55,w73,w105,w205,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aaaaa : t7aaaaa.all (blocked 6 t6) = true := by
  decide +kernel
def t7aaaab := (n (n (n (n (n z [w3,w17,w38,w55,w73,w105,w177,w222] z) [w3,w17,w38,w55,w73,w121,w177,w205] (n z [w3,w23,w38,w55,w73,w105,w195,w205] z)) [w3,w23,w38,w55,w91,w105,w177,w205] (n (n z [w3,w23,w38,w63,w73,w105,w177,w205] z) [w4,w17,w23,w38,w55,w73,w205,w313] (n z [w4,w17,w23,w38,w55,w105,w177,w296] z))) [w4,w17,w23,w55,w73,w105,w205,w238] (n (n (n z [w4,w17,w23,w55,w105,w134,w177,w205] z) [w4,w17,w38,w55,w73,w105,w177,w222] (n z [w4,w17,w38,w55,w73,w121,w177,w205] z)) [w4,w23,w38,w55,w73,w105,w195,w205] (n (n z [w4,w23,w38,w55,w91,w105,w177,w205] z) [w4,w23,w38,w63,w73,w105,w177,w205] (n z [w5,w17,w23,w38,w55,w73,w205,w313] z)))) [w5,w17,w23,w38,w55,w105,w177,w296] (n (n (n (n z [w5,w17,w23,w55,w73,w105,w205,w238] z) [w5,w17,w23,w55,w105,w134,w177,w205] (n z [w5,w17,w38,w55,w73,w105,w177,w222] z)) [w5,w17,w38,w55,w73,w121,w177,w205] (n (n z [w5,w23,w38,w55,w73,w105,w195,w205] z) [w5,w23,w38,w55,w91,w105,w177,w205] (n z [w5,w23,w38,w63,w73,w105,w177,w205] z))) [w6,w17,w23,w38,w55,w73,w205,w313] (n (n (n z [w6,w17,w23,w38,w55,w105,w177,w296] z) [w6,w17,w23,w55,w73,w105,w205,w238] (n z [w6,w17,w23,w55,w105,w134,w177,w205] z)) [w6,w17,w38,w55,w73,w105,w177,w222] (n (n z [w6,w17,w38,w55,w73,w121,w177,w205] z) [w6,w23,w38,w55,w73,w105,w195,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aaaab : t7aaaab.all (blocked 6 t6) = true := by
  decide +kernel
def t7aaaa := (n t7aaaaa [w3,w17,w23,w55,w105,w134,w177,w205] t7aaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aaaa : t7aaaa.all (blocked 6 t6) = true := by
  simp only [t7aaaa, ReplayTree.all, n, ht7aaaaa, ht7aaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7aaaba := (n (n (n (n (n z [w6,w23,w38,w63,w73,w105,w177,w205] z) [w7,w17,w23,w38,w55,w73,w205,w313] (n z [w7,w17,w23,w38,w55,w105,w177,w296] z)) [w7,w17,w23,w55,w73,w105,w205,w238] (n (n z [w7,w17,w23,w55,w105,w134,w177,w205] z) [w7,w17,w38,w55,w73,w105,w177,w222] (n z [w7,w17,w38,w55,w73,w121,w177,w205] z))) [w7,w23,w38,w55,w73,w105,w195,w205] (n (n (n z [w7,w23,w38,w55,w91,w105,w177,w205] z) [w7,w23,w38,w63,w73,w105,w177,w205] (n z [w8,w17,w23,w38,w55,w73,w205,w313] z)) [w8,w17,w23,w38,w55,w105,w177,w296] (n (n z [w8,w17,w23,w55,w73,w105,w205,w238] z) [w8,w17,w23,w55,w105,w134,w177,w205] (n z [w8,w17,w38,w55,w73,w105,w177,w222] z)))) [w8,w17,w38,w55,w73,w121,w177,w205] (n (n (n (n z [w8,w23,w38,w55,w73,w105,w195,w205] z) [w8,w23,w38,w55,w91,w105,w177,w205] (n z [w8,w23,w38,w63,w73,w105,w177,w205] z)) [w10,w17,w23,w38,w55,w73,w205,w313] (n (n z [w10,w17,w23,w38,w55,w105,w177,w296] z) [w10,w17,w23,w55,w73,w105,w205,w238] (n z [w10,w17,w23,w55,w105,w134,w177,w205] z))) [w10,w17,w38,w55,w73,w105,w177,w222] (n (n (n z [w10,w17,w38,w55,w73,w121,w177,w205] z) [w10,w23,w38,w55,w73,w105,w195,w205] (n z [w10,w23,w38,w55,w91,w105,w177,w205] z)) [w10,w23,w38,w63,w73,w105,w177,w205] (n (n z [w12,w13,w38,w55,w73,w105,w177,w205] z) [w12,w17,w23,w38,w55,w73,w205,w313] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aaaba : t7aaaba.all (blocked 6 t6) = true := by
  decide +kernel
def t7aaabb := (n (n (n (n (n z [w12,w17,w23,w55,w73,w105,w205,w238] z) [w12,w17,w23,w55,w105,w134,w177,w205] (n z [w12,w17,w38,w55,w73,w105,w177,w222] z)) [w12,w17,w38,w55,w73,w121,w177,w205] (n (n z [w12,w17,w47,w55,w73,w105,w177,w205] z) [w12,w23,w38,w55,w73,w105,w195,w205] (n z [w12,w23,w38,w55,w91,w105,w177,w205] z))) [w12,w23,w38,w63,w73,w105,w177,w205] (n (n (n z [w13,w17,w23,w38,w55,w73,w205,w313] z) [w13,w17,w23,w38,w55,w105,w177,w296] (n z [w13,w17,w23,w55,w73,w105,w205,w238] z)) [w13,w17,w23,w55,w105,w134,w177,w205] (n (n z [w13,w17,w38,w55,w73,w105,w177,w222] z) [w13,w17,w38,w55,w73,w121,w177,w205] (n z [w13,w23,w38,w55,w69,w105,w177,w205] z)))) [w13,w23,w38,w55,w73,w105,w173,w205] (n (n (n (n z [w13,w23,w38,w55,w73,w105,w177,w205] z) [w13,w23,w38,w55,w73,w105,w177,w213] (n z [w13,w23,w38,w55,w73,w105,w177,w222] z)) [w13,w23,w38,w55,w73,w105,w177,w296] (n (n z [w13,w23,w38,w55,w73,w105,w192,w205] z) [w13,w23,w38,w55,w73,w105,w195,w205] (n z [w13,w23,w38,w55,w73,w105,w205,w238] z))) [w13,w23,w38,w55,w73,w105,w205,w263] (n (n (n z [w13,w23,w38,w55,w73,w105,w205,w313] z) [w13,w23,w38,w55,w73,w113,w177,w205] (n z [w13,w23,w38,w55,w73,w121,w177,w205] z)) [w13,w23,w38,w55,w73,w177,w205,w313] (n (n z [w13,w23,w38,w55,w73,w205,w313] z) [w13,w23,w38,w55,w84,w105,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aaabb : t7aaabb.all (blocked 6 t6) = true := by
  decide +kernel
def t7aaab := (n t7aaaba [w12,w17,w23,w38,w55,w105,w177,w296] t7aaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aaab : t7aaab.all (blocked 6 t6) = true := by
  simp only [t7aaab, ReplayTree.all, n, ht7aaaba, ht7aaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7aaa := (n t7aaaa [w6,w23,w38,w55,w91,w105,w177,w205] t7aaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aaa : t7aaa.all (blocked 6 t6) = true := by
  simp only [t7aaa, ReplayTree.all, n, ht7aaaa, ht7aaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7aabaa := (n (n (n (n (n z [w13,w23,w38,w55,w105,w134,w177,w205] z) [w13,w23,w38,w55,w105,w158,w177,w205] (n z [w13,w23,w38,w55,w105,w177,w205,w296] z)) [w13,w23,w38,w55,w105,w177,w296] (n (n z [w13,w23,w38,w60,w73,w105,w177,w205] z) [w13,w23,w38,w63,w73,w105,w177,w205] (n z [w13,w23,w46,w55,w73,w105,w177,w205] z))) [w13,w23,w55,w73,w105,w134,w177,w205] (n (n (n z [w13,w23,w55,w73,w105,w177,w205,w238] z) [w13,w23,w55,w73,w105,w205,w238] (n z [w13,w23,w55,w105,w134,w177,w205] z)) [w13,w27,w38,w55,w73,w105,w177,w205] (n (n z [w13,w38,w55,w65,w73,w105,w177,w205] z) [w13,w38,w55,w73,w105,w121,w177,w205] (n z [w13,w38,w55,w73,w105,w177,w205,w222] z)))) [w13,w38,w55,w73,w105,w177,w222] (n (n (n (n z [w13,w38,w55,w73,w121,w177,w205] z) [w14,w23,w38,w55,w73,w105,w177,w205] (n z [w15,w23,w38,w55,w73,w105,w177,w205] z)) [w16,w23,w38,w55,w73,w105,w177,w205] (n (n z [w17,w22,w38,w55,w73,w105,w177,w205] z) [w17,w23,w27,w38,w55,w73,w205,w313] (n z [w17,w23,w27,w38,w55,w105,w177,w296] z))) [w17,w23,w27,w55,w73,w105,w205,w238] (n (n (n z [w17,w23,w27,w55,w105,w134,w177,w205] z) [w17,w23,w28,w38,w55,w73,w105,w173] (n z [w17,w23,w28,w38,w55,w73,w205,w313] z)) [w17,w23,w28,w38,w55,w105,w177,w296] (n (n z [w17,w23,w28,w38,w73,w105,w177,w261] z) [w17,w23,w28,w55,w73,w105,w205,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aabaa : t7aabaa.all (blocked 6 t6) = true := by
  decide +kernel
def t7aabab := (n (n (n (n (n z [w17,w23,w32,w38,w55,w69,w177,w205] z) [w17,w23,w32,w38,w55,w73,w205,w313] (n z [w17,w23,w32,w38,w55,w105,w177,w296] z)) [w17,w23,w32,w38,w73,w159,w177,w205] (n (n z [w17,w23,w32,w55,w73,w105,w205,w238] z) [w17,w23,w32,w55,w105,w134,w177,w205] (n z [w17,w23,w36,w38,w55,w73,w205,w313] z))) [w17,w23,w36,w38,w55,w105,w177,w296] (n (n (n z [w17,w23,w36,w55,w73,w105,w205,w238] z) [w17,w23,w36,w55,w105,w134,w177,w205] (n z [w17,w23,w36,w59,w73,w105,w177,w205] z)) [w17,w23,w37,w55,w73,w105,w177,w205] (n (n z [w17,w23,w38,w47,w55,w73,w205,w313] z) [w17,w23,w38,w47,w55,w105,w177,w296] (n z [w17,w23,w38,w50,w55,w73,w205,w313] z)))) [w17,w23,w38,w50,w55,w105,w177,w296] (n (n (n (n z [w17,w23,w38,w55,w59,w73,w205,w313] z) [w17,w23,w38,w55,w59,w105,w177,w296] (n z [w17,w23,w38,w55,w63,w73,w205,w313] z)) [w17,w23,w38,w55,w63,w105,w177,w296] (n (n z [w17,w23,w38,w55,w65,w73,w205,w313] z) [w17,w23,w38,w55,w65,w105,w177,w296] (n z [w17,w23,w38,w55,w69,w73,w205,w313] z))) [w17,w23,w38,w55,w69,w105,w173,w205] (n (n (n z [w17,w23,w38,w55,w69,w105,w177,w205] z) [w17,w23,w38,w55,w69,w105,w177,w222] (n z [w17,w23,w38,w55,w69,w105,w177,w292] z)) [w17,w23,w38,w55,w69,w105,w177,w296] (n (n z [w17,w23,w38,w55,w69,w105,w195,w205] z) [w17,w23,w38,w55,w69,w105,w205,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aabab : t7aabab.all (blocked 6 t6) = true := by
  decide +kernel
def t7aaba := (n t7aabaa [w17,w23,w28,w55,w105,w134,w177,w205] t7aabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aaba : t7aaba.all (blocked 6 t6) = true := by
  simp only [t7aaba, ReplayTree.all, n, ht7aabaa, ht7aabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7aabba := (n (n (n (n (n z [w17,w23,w38,w55,w69,w105,w205,w279] z) [w17,w23,w38,w55,w69,w105,w205,w313] (n z [w17,w23,w38,w55,w69,w107,w177,w205] z)) [w17,w23,w38,w55,w69,w121,w177,w205] (n (n z [w17,w23,w38,w55,w69,w149,w177,w205] z) [w17,w23,w38,w55,w69,w177,w205,w313] (n z [w17,w23,w38,w55,w69,w177,w205,w329] z))) [w17,w23,w38,w55,w69,w205,w313] (n (n (n z [w17,w23,w38,w55,w70,w105,w177,w205] z) [w17,w23,w38,w55,w71,w105,w177,w205] (n z [w17,w23,w38,w55,w72,w105,w177,w205] z)) [w17,w23,w38,w55,w73,w91,w205,w313] (n (n z [w17,w23,w38,w55,w73,w96,w205,w313] z) [w17,w23,w38,w55,w73,w103,w177,w205] (n z [w17,w23,w38,w55,w73,w105,w173,w205] z)))) [w17,w23,w38,w55,w73,w105,w173,w210] (n (n (n (n z [w17,w23,w38,w55,w73,w105,w173,w222] z) [w17,w23,w38,w55,w73,w105,w173,w251] (n z [w17,w23,w38,w55,w73,w105,w173,w296] z)) [w17,w23,w38,w55,w73,w105,w173,w329] (n (n z [w17,w23,w38,w55,w73,w105,w174,w205] z) [w17,w23,w38,w55,w73,w105,w175,w205] (n z [w17,w23,w38,w55,w73,w105,w176,w205] z))) [w17,w23,w38,w55,w73,w105,w177,w204] (n (n (n z [w17,w23,w38,w55,w73,w105,w177,w205] z) [w17,w23,w38,w55,w73,w105,w177,w206] (n z [w17,w23,w38,w55,w73,w105,w177,w207] z)) [w17,w23,w38,w55,w73,w105,w177,w208] (n (n z [w17,w23,w38,w55,w73,w105,w177,w211] z) [w17,w23,w38,w55,w73,w105,w177,w213] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aabba : t7aabba.all (blocked 6 t6) = true := by
  decide +kernel
def t7aabbb := (n (n (n (n (n z [w17,w23,w38,w55,w73,w105,w177,w229] z) [w17,w23,w38,w55,w73,w105,w177,w249] (n z [w17,w23,w38,w55,w73,w105,w177,w292] z)) [w17,w23,w38,w55,w73,w105,w177,w296] (n (n z [w17,w23,w38,w55,w73,w105,w177,w307] z) [w17,w23,w38,w55,w73,w105,w178,w205] (n z [w17,w23,w38,w55,w73,w105,w179,w205] z))) [w17,w23,w38,w55,w73,w105,w180,w205] (n (n (n z [w17,w23,w38,w55,w73,w105,w181,w205] z) [w17,w23,w38,w55,w73,w105,w183,w205] (n z [w17,w23,w38,w55,w73,w105,w189,w205] z)) [w17,w23,w38,w55,w73,w105,w192,w205] (n (n z [w17,w23,w38,w55,w73,w105,w195,w205] z) [w17,w23,w38,w55,w73,w105,w195,w222] (n z [w17,w23,w38,w55,w73,w105,w204] z)))) [w17,w23,w38,w55,w73,w105,w204,w205] (n (n (n (n z [w17,w23,w38,w55,w73,w105,w204,w263] z) [w17,w23,w38,w55,w73,w105,w205,w209] (n z [w17,w23,w38,w55,w73,w105,w205,w226] z)) [w17,w23,w38,w55,w73,w105,w205,w232] (n (n z [w17,w23,w38,w55,w73,w105,w205,w234] z) [w17,w23,w38,w55,w73,w105,w205,w238] (n z [w17,w23,w38,w55,w73,w105,w205,w248] z))) [w17,w23,w38,w55,w73,w105,w205,w260] (n (n (n z [w17,w23,w38,w55,w73,w105,w205,w263] z) [w17,w23,w38,w55,w73,w105,w205,w265] (n z [w17,w23,w38,w55,w73,w105,w205,w271] z)) [w17,w23,w38,w55,w73,w105,w205,w279] (n (n z [w17,w23,w38,w55,w73,w105,w205,w309] z) [w17,w23,w38,w55,w73,w105,w205,w313] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aabbb : t7aabbb.all (blocked 6 t6) = true := by
  decide +kernel
def t7aabb := (n t7aabba [w17,w23,w38,w55,w73,w105,w177,w222] t7aabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aabb : t7aabb.all (blocked 6 t6) = true := by
  simp only [t7aabb, ReplayTree.all, n, ht7aabba, ht7aabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7aab := (n t7aaba [w17,w23,w38,w55,w69,w105,w205,w263] t7aabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aab : t7aab.all (blocked 6 t6) = true := by
  simp only [t7aab, ReplayTree.all, n, ht7aaba, ht7aabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7aa := (n t7aaa [w13,w23,w38,w55,w91,w105,w177,w205] t7aab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aa : t7aa.all (blocked 6 t6) = true := by
  simp only [t7aa, ReplayTree.all, n, ht7aaa, ht7aab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7abaaa := (n (n (n (n (n z [w17,w23,w38,w55,w73,w105,w205,w352] z) [w17,w23,w38,w55,w73,w105,w205,w357] (n z [w17,w23,w38,w55,w73,w105,w222,w238] z)) [w17,w23,w38,w55,w73,w105,w222,w263] (n (n z [w17,w23,w38,w55,w73,w105,w263,w296] z) [w17,w23,w38,w55,w73,w105,w296,w313] (n z [w17,w23,w38,w55,w73,w106,w177,w205] z))) [w17,w23,w38,w55,w73,w107,w205,w313] (n (n (n z [w17,w23,w38,w55,w73,w108,w177,w205] z) [w17,w23,w38,w55,w73,w109,w177,w205] (n z [w17,w23,w38,w55,w73,w110,w177,w205] z)) [w17,w23,w38,w55,w73,w113,w177,w205] (n (n z [w17,w23,w38,w55,w73,w116,w205,w313] z) [w17,w23,w38,w55,w73,w121,w173,w205] (n z [w17,w23,w38,w55,w73,w121,w177,w205] z)))) [w17,w23,w38,w55,w73,w121,w177,w222] (n (n (n (n z [w17,w23,w38,w55,w73,w121,w177,w296] z) [w17,w23,w38,w55,w73,w121,w195,w205] (n z [w17,w23,w38,w55,w73,w121,w205,w238] z)) [w17,w23,w38,w55,w73,w121,w205,w263] (n (n z [w17,w23,w38,w55,w73,w121,w205,w313] z) [w17,w23,w38,w55,w73,w125,w177,w205] (n z [w17,w23,w38,w55,w73,w134,w205,w313] z))) [w17,w23,w38,w55,w73,w146,w177,w205] (n (n (n z [w17,w23,w38,w55,w73,w149,w205,w313] z) [w17,w23,w38,w55,w73,w158,w205,w313] (n z [w17,w23,w38,w55,w73,w159,w205,w313] z)) [w17,w23,w38,w55,w73,w173,w205,w309] (n (n z [w17,w23,w38,w55,w73,w173,w205,w313] z) [w17,w23,w38,w55,w73,w177,w205,w309] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7abaaa : t7abaaa.all (blocked 6 t6) = true := by
  decide +kernel
def t7abaab := (n (n (n (n (n z [w17,w23,w38,w55,w73,w177,w205,w324] z) [w17,w23,w38,w55,w73,w177,w222,w313] (n z [w17,w23,w38,w55,w73,w177,w296,w313] z)) [w17,w23,w38,w55,w73,w195,w205,w313] (n (n z [w17,w23,w38,w55,w73,w201,w205,w313] z) [w17,w23,w38,w55,w73,w205,w210,w313] (n z [w17,w23,w38,w55,w73,w205,w215,w313] z))) [w17,w23,w38,w55,w73,w205,w222,w313] (n (n (n z [w17,w23,w38,w55,w73,w205,w238,w313] z) [w17,w23,w38,w55,w73,w205,w251,w313] (n z [w17,w23,w38,w55,w73,w205,w261,w313] z)) [w17,w23,w38,w55,w73,w205,w263,w313] (n (n z [w17,w23,w38,w55,w73,w205,w280,w313] z) [w17,w23,w38,w55,w73,w205,w296,w313] (n z [w17,w23,w38,w55,w73,w205,w309] z)))) [w17,w23,w38,w55,w73,w205,w313] (n (n (n (n z [w17,w23,w38,w55,w73,w205,w313,w313] z) [w17,w23,w38,w55,w73,w205,w313,w314] (n z [w17,w23,w38,w55,w73,w205,w313,w321] z)) [w17,w23,w38,w55,w73,w205,w313,w324] (n (n z [w17,w23,w38,w55,w73,w205,w313,w329] z) [w17,w23,w38,w55,w73,w205,w313,w332] (n z [w17,w23,w38,w55,w73,w205,w313,w352] z))) [w17,w23,w38,w55,w73,w205,w313,w357] (n (n (n z [w17,w23,w38,w55,w73,w296,w313] z) [w17,w23,w38,w55,w74,w105,w177,w205] (n z [w17,w23,w38,w55,w75,w105,w177,w205] z)) [w17,w23,w38,w55,w76,w105,w177,w205] (n (n z [w17,w23,w38,w55,w77,w105,w177,w205] z) [w17,w23,w38,w55,w79,w105,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7abaab : t7abaab.all (blocked 6 t6) = true := by
  decide +kernel
def t7abaa := (n t7abaaa [w17,w23,w38,w55,w73,w177,w205,w313] t7abaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7abaa : t7abaa.all (blocked 6 t6) = true := by
  simp only [t7abaa, ReplayTree.all, n, ht7abaaa, ht7abaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7ababa := (n (n (n (n (n z [w17,w23,w38,w55,w87,w105,w177,w205] z) [w17,w23,w38,w55,w91,w105,w173,w205] (n z [w17,w23,w38,w55,w91,w105,w177,w205] z)) [w17,w23,w38,w55,w91,w105,w177,w222] (n (n z [w17,w23,w38,w55,w91,w105,w177,w296] z) [w17,w23,w38,w55,w91,w105,w195,w205] (n z [w17,w23,w38,w55,w91,w105,w205,w238] z))) [w17,w23,w38,w55,w91,w105,w205,w263] (n (n (n z [w17,w23,w38,w55,w91,w105,w205,w313] z) [w17,w23,w38,w55,w91,w121,w177,w205] (n z [w17,w23,w38,w55,w96,w105,w177,w296] z)) [w17,w23,w38,w55,w100,w105,w177,w205] (n (n z [w17,w23,w38,w55,w103,w105,w177,w205] z) [w17,w23,w38,w55,w103,w158,w177,w205] (n z [w17,w23,w38,w55,w103,w177,w205] z)))) [w17,w23,w38,w55,w104,w105,w177,w205] (n (n (n (n z [w17,w23,w38,w55,w105,w107,w177,w296] z) [w17,w23,w38,w55,w105,w116,w177,w296] (n z [w17,w23,w38,w55,w105,w121,w177,w296] z)) [w17,w23,w38,w55,w105,w128,w177,w205] (n (n z [w17,w23,w38,w55,w105,w131,w177,w205] z) [w17,w23,w38,w55,w105,w134,w173,w205] (n z [w17,w23,w38,w55,w105,w134,w177,w205] z))) [w17,w23,w38,w55,w105,w134,w177,w222] (n (n (n z [w17,w23,w38,w55,w105,w134,w177,w296] z) [w17,w23,w38,w55,w105,w134,w195,w205] (n z [w17,w23,w38,w55,w105,w134,w205,w238] z)) [w17,w23,w38,w55,w105,w134,w205,w263] (n (n z [w17,w23,w38,w55,w105,w134,w205,w313] z) [w17,w23,w38,w55,w105,w144,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7ababa : t7ababa.all (blocked 6 t6) = true := by
  decide +kernel
def t7ababb := (n (n (n (n (n z [w17,w23,w38,w55,w105,w156,w177,w205] z) [w17,w23,w38,w55,w105,w158,w173,w205] (n z [w17,w23,w38,w55,w105,w158,w177,w205] z)) [w17,w23,w38,w55,w105,w158,w177,w222] (n (n z [w17,w23,w38,w55,w105,w158,w177,w296] z) [w17,w23,w38,w55,w105,w158,w195,w205] (n z [w17,w23,w38,w55,w105,w158,w205,w238] z))) [w17,w23,w38,w55,w105,w158,w205,w263] (n (n (n z [w17,w23,w38,w55,w105,w158,w205,w313] z) [w17,w23,w38,w55,w105,w159,w177,w296] (n z [w17,w23,w38,w55,w105,w161,w177,w205] z)) [w17,w23,w38,w55,w105,w166,w177,w205] (n (n z [w17,w23,w38,w55,w105,w173,w177,w296] z) [w17,w23,w38,w55,w105,w173,w205,w278] (n z [w17,w23,w38,w55,w105,w173,w205,w296] z)))) [w17,w23,w38,w55,w105,w173,w296] (n (n (n (n z [w17,w23,w38,w55,w105,w177,w195,w296] z) [w17,w23,w38,w55,w105,w177,w201,w296] (n z [w17,w23,w38,w55,w105,w177,w205,w278] z)) [w17,w23,w38,w55,w105,w177,w205,w292] (n (n z [w17,w23,w38,w55,w105,w177,w205,w296] z) [w17,w23,w38,w55,w105,w177,w205,w304] (n z [w17,w23,w38,w55,w105,w177,w205,w349] z))) [w17,w23,w38,w55,w105,w177,w205,w355] (n (n (n z [w17,w23,w38,w55,w105,w177,w210,w296] z) [w17,w23,w38,w55,w105,w177,w215,w296] (n z [w17,w23,w38,w55,w105,w177,w222,w296] z)) [w17,w23,w38,w55,w105,w177,w238,w296] (n (n z [w17,w23,w38,w55,w105,w177,w251,w296] z) [w17,w23,w38,w55,w105,w177,w261,w296] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7ababb : t7ababb.all (blocked 6 t6) = true := by
  decide +kernel
def t7abab := (n t7ababa [w17,w23,w38,w55,w105,w149,w177,w296] t7ababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7abab : t7abab.all (blocked 6 t6) = true := by
  simp only [t7abab, ReplayTree.all, n, ht7ababa, ht7ababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7aba := (n t7abaa [w17,w23,w38,w55,w84,w105,w177,w205] t7abab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aba : t7aba.all (blocked 6 t6) = true := by
  simp only [t7aba, ReplayTree.all, n, ht7abaa, ht7abab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7abbaa := (n (n (n (n (n z [w17,w23,w38,w55,w105,w177,w280,w296] z) [w17,w23,w38,w55,w105,w177,w292] (n z [w17,w23,w38,w55,w105,w177,w296] z)) [w17,w23,w38,w55,w105,w177,w296,w296] (n (n z [w17,w23,w38,w55,w105,w177,w296,w297] z) [w17,w23,w38,w55,w105,w177,w296,w304] (n z [w17,w23,w38,w55,w105,w177,w296,w307] z))) [w17,w23,w38,w55,w105,w177,w296,w313] (n (n (n z [w17,w23,w38,w55,w105,w177,w296,w329] z) [w17,w23,w38,w55,w105,w177,w296,w330] (n z [w17,w23,w38,w55,w105,w177,w296,w349] z)) [w17,w23,w38,w55,w105,w177,w296,w355] (n (n z [w17,w23,w38,w55,w105,w195,w205,w296] z) [w17,w23,w38,w55,w105,w205,w238,w296] (n z [w17,w23,w38,w55,w105,w205,w263,w296] z)))) [w17,w23,w38,w55,w105,w205,w296,w313] (n (n (n (n z [w17,w23,w38,w55,w105,w263,w296] z) [w17,w23,w38,w55,w105,w296,w313] (n z [w17,w23,w38,w55,w121,w134,w177,w205] z)) [w17,w23,w38,w55,w121,w158,w177,w205] (n (n z [w17,w23,w38,w55,w158,w177,w205,w313] z) [w17,w23,w38,w55,w158,w205,w313] (n z [w17,w23,w38,w55,w177,w205,w296,w313] z))) [w17,w23,w38,w55,w177,w296,w313] (n (n (n z [w17,w23,w38,w55,w205,w296,w313] z) [w17,w23,w38,w55,w296,w313] (n z [w17,w23,w38,w56,w73,w105,w177,w205] z)) [w17,w23,w38,w57,w73,w105,w177,w205] (n (n z [w17,w23,w38,w58,w73,w105,w177,w205] z) [w17,w23,w38,w60,w73,w105,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7abbaa : t7abbaa.all (blocked 6 t6) = true := by
  decide +kernel
def t7abbab := (n (n (n (n (n z [w17,w23,w38,w63,w73,w105,w173,w205] z) [w17,w23,w38,w63,w73,w105,w177,w205] (n z [w17,w23,w38,w63,w73,w105,w177,w222] z)) [w17,w23,w38,w63,w73,w105,w195,w205] (n (n z [w17,w23,w38,w63,w73,w105,w205,w238] z) [w17,w23,w38,w63,w73,w105,w205,w263] (n z [w17,w23,w38,w63,w73,w105,w205,w271] z))) [w17,w23,w38,w63,w73,w105,w205,w313] (n (n (n z [w17,w23,w38,w63,w73,w121,w177,w205] z) [w17,w23,w38,w63,w91,w105,w177,w205] (n z [w17,w23,w38,w63,w105,w134,w177,w205] z)) [w17,w23,w38,w63,w105,w158,w177,w205] (n (n z [w17,w23,w38,w63,w105,w166,w177,w205] z) [w17,w23,w38,w63,w105,w177,w205,w296] (n z [w17,w23,w38,w65,w73,w105,w205,w263] z)))) [w17,w23,w38,w65,w105,w158,w177,w205] (n (n (n (n z [w17,w23,w38,w69,w105,w156,w177,w205] z) [w17,w23,w38,w73,w105,w156,w177,w205] (n z [w17,w23,w38,w73,w105,w158,w205,w263] z)) [w17,w23,w38,w73,w105,w173,w205,w260] (n (n z [w17,w23,w38,w73,w105,w177,w205,w260] z) [w17,w23,w38,w73,w105,w205,w260] (n z [w17,w23,w38,w73,w105,w205,w261,w263] z))) [w17,w23,w38,w105,w156,w177,w205] (n (n (n z [w17,w23,w38,w105,w158,w159,w177,w205] z) [w17,w23,w38,w105,w158,w177,w205,w263] (n z [w17,w23,w38,w105,w158,w205,w263] z)) [w17,w23,w39,w55,w73,w105,w177,w205] (n (n z [w17,w23,w40,w55,w73,w105,w177,w205] z) [w17,w23,w41,w55,w73,w105,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7abbab : t7abbab.all (blocked 6 t6) = true := by
  decide +kernel
def t7abba := (n t7abbaa [w17,w23,w38,w63,w69,w105,w177,w205] t7abbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7abba : t7abba.all (blocked 6 t6) = true := by
  simp only [t7abba, ReplayTree.all, n, ht7abbaa, ht7abbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7abbba := (n (n (n (n (n z [w17,w23,w46,w55,w73,w105,w177,w205] z) [w17,w23,w47,w55,w73,w105,w205,w238] (n z [w17,w23,w47,w55,w105,w134,w177,w205] z)) [w17,w23,w50,w55,w73,w105,w205,w238] (n (n z [w17,w23,w50,w55,w105,w134,w177,w205] z) [w17,w23,w51,w55,w73,w105,w177,w205] (n z [w17,w23,w53,w55,w73,w105,w177,w205] z))) [w17,w23,w55,w59,w73,w105,w205,w238] (n (n (n z [w17,w23,w55,w59,w105,w134,w177,w205] z) [w17,w23,w55,w63,w73,w105,w205,w238] (n z [w17,w23,w55,w63,w105,w134,w177,w205] z)) [w17,w23,w55,w65,w73,w105,w205,w238] (n (n z [w17,w23,w55,w65,w105,w134,w177,w205] z) [w17,w23,w55,w69,w73,w105,w205,w238] (n z [w17,w23,w55,w69,w105,w131,w177,w205] z)))) [w17,w23,w55,w69,w105,w134,w177,w205] (n (n (n (n z [w17,w23,w55,w69,w105,w177,w205,w238] z) [w17,w23,w55,w69,w105,w205,w238] (n z [w17,w23,w55,w73,w91,w105,w205,w238] z)) [w17,w23,w55,w73,w96,w105,w205,w238] (n (n z [w17,w23,w55,w73,w105,w107,w205,w238] z) [w17,w23,w55,w73,w105,w116,w205,w238] (n z [w17,w23,w55,w73,w105,w121,w205,w238] z))) [w17,w23,w55,w73,w105,w131,w177,w205] (n (n (n z [w17,w23,w55,w73,w105,w134,w173,w205] z) [w17,w23,w55,w73,w105,w134,w177,w205] (n z [w17,w23,w55,w73,w105,w134,w177,w222] z)) [w17,w23,w55,w73,w105,w134,w177,w296] (n (n z [w17,w23,w55,w73,w105,w134,w195,w205] z) [w17,w23,w55,w73,w105,w134,w205,w238] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7abbba : t7abbba.all (blocked 6 t6) = true := by
  decide +kernel
def t7abbbb := (n (n (n (n (n z [w17,w23,w55,w73,w105,w134,w205,w313] z) [w17,w23,w55,w73,w105,w149,w205,w238] (n z [w17,w23,w55,w73,w105,w158,w205,w238] z)) [w17,w23,w55,w73,w105,w159,w205,w238] (n (n z [w17,w23,w55,w73,w105,w173,w205,w234] z) [w17,w23,w55,w73,w105,w173,w205,w238] (n z [w17,w23,w55,w73,w105,w177,w205,w234] z))) [w17,w23,w55,w73,w105,w177,w205,w238] (n (n (n z [w17,w23,w55,w73,w105,w177,w205,w340] z) [w17,w23,w55,w73,w105,w177,w222,w238] (n z [w17,w23,w55,w73,w105,w177,w238,w296] z)) [w17,w23,w55,w73,w105,w195,w205,w238] (n (n z [w17,w23,w55,w73,w105,w201,w205,w238] z) [w17,w23,w55,w73,w105,w205,w210,w238] (n z [w17,w23,w55,w73,w105,w205,w215,w238] z)))) [w17,w23,w55,w73,w105,w205,w222,w238] (n (n (n (n z [w17,w23,w55,w73,w105,w205,w234] z) [w17,w23,w55,w73,w105,w205,w238] (n z [w17,w23,w55,w73,w105,w205,w238,w238] z)) [w17,w23,w55,w73,w105,w205,w238,w246] (n (n z [w17,w23,w55,w73,w105,w205,w238,w248] z) [w17,w23,w55,w73,w105,w205,w238,w251] (n z [w17,w23,w55,w73,w105,w205,w238,w253] z))) [w17,w23,w55,w73,w105,w205,w238,w261] (n (n (n z [w17,w23,w55,w73,w105,w205,w238,w263] z) [w17,w23,w55,w73,w105,w205,w238,w265] (n z [w17,w23,w55,w73,w105,w205,w238,w280] z)) [w17,w23,w55,w73,w105,w205,w238,w296] (n (n z [w17,w23,w55,w73,w105,w205,w238,w313] z) [w17,w23,w55,w73,w105,w205,w238,w329] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7abbbb : t7abbbb.all (blocked 6 t6) = true := by
  decide +kernel
def t7abbb := (n t7abbba [w17,w23,w55,w73,w105,w134,w205,w263] t7abbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7abbb : t7abbb.all (blocked 6 t6) = true := by
  simp only [t7abbb, ReplayTree.all, n, ht7abbba, ht7abbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7abb := (n t7abba [w17,w23,w42,w55,w73,w105,w177,w205] t7abbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7abb : t7abb.all (blocked 6 t6) = true := by
  simp only [t7abb, ReplayTree.all, n, ht7abba, ht7abbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7ab := (n t7aba [w17,w23,w38,w55,w105,w177,w263,w296] t7abb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7ab : t7ab.all (blocked 6 t6) = true := by
  simp only [t7ab, ReplayTree.all, n, ht7aba, ht7abb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7a := (n t7aa [w17,w23,w38,w55,w73,w105,w205,w321] t7ab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7a : t7a.all (blocked 6 t6) = true := by
  simp only [t7a, ReplayTree.all, n, ht7aa, ht7ab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7baaaa := (n (n (n (n (n z [w17,w23,w55,w73,w105,w205,w238,w352] z) [w17,w23,w55,w73,w105,w222,w238] (n z [w17,w23,w55,w73,w121,w134,w177,w205] z)) [w17,w23,w55,w73,w121,w177,w205,w238] (n (n z [w17,w23,w55,w73,w121,w205,w238] z) [w17,w23,w55,w73,w134,w177,w205,w313] (n z [w17,w23,w55,w73,w134,w205,w313] z))) [w17,w23,w55,w73,w177,w205,w238,w313] (n (n (n z [w17,w23,w55,w73,w205,w238,w313] z) [w17,w23,w55,w91,w105,w134,w177,w205] (n z [w17,w23,w55,w91,w105,w177,w205,w238] z)) [w17,w23,w55,w91,w105,w205,w238] (n (n z [w17,w23,w55,w96,w105,w134,w177,w205] z) [w17,w23,w55,w105,w107,w134,w177,w205] (n z [w17,w23,w55,w105,w116,w134,w177,w205] z)))) [w17,w23,w55,w105,w121,w134,w177,w205] (n (n (n (n z [w17,w23,w55,w105,w131,w177,w205] z) [w17,w23,w55,w105,w134,w134,w177,w205] (n z [w17,w23,w55,w105,w134,w140,w177,w205] z)) [w17,w23,w55,w105,w134,w144,w177,w205] (n (n z [w17,w23,w55,w105,w134,w149,w177,w205] z) [w17,w23,w55,w105,w134,w150,w177,w205] (n z [w17,w23,w55,w105,w134,w158,w177,w205] z))) [w17,w23,w55,w105,w134,w159,w177,w205] (n (n (n z [w17,w23,w55,w105,w134,w161,w177,w205] z) [w17,w23,w55,w105,w134,w173,w177,w205] (n z [w17,w23,w55,w105,w134,w173,w205] z)) [w17,w23,w55,w105,w134,w177,w195,w205] (n (n z [w17,w23,w55,w105,w134,w177,w201,w205] z) [w17,w23,w55,w105,w134,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7baaaa : t7baaaa.all (blocked 6 t6) = true := by
  decide +kernel
def t7baaab := (n (n (n (n (n z [w17,w23,w55,w105,w134,w177,w205,w215] z) [w17,w23,w55,w105,w134,w177,w205,w222] (n z [w17,w23,w55,w105,w134,w177,w205,w238] z)) [w17,w23,w55,w105,w134,w177,w205,w251] (n (n z [w17,w23,w55,w105,w134,w177,w205,w261] z) [w17,w23,w55,w105,w134,w177,w205,w263] (n z [w17,w23,w55,w105,w134,w177,w205,w280] z))) [w17,w23,w55,w105,w134,w177,w205,w296] (n (n (n z [w17,w23,w55,w105,w134,w177,w205,w313] z) [w17,w23,w55,w105,w134,w177,w205,w329] (n z [w17,w23,w55,w105,w134,w177,w205,w340] z)) [w17,w23,w55,w105,w134,w177,w205,w349] (n (n z [w17,w23,w55,w105,w134,w177,w222] z) [w17,w23,w55,w105,w134,w177,w296] (n z [w17,w23,w55,w105,w134,w195,w205] z)))) [w17,w23,w55,w105,w134,w205,w238] (n (n (n (n z [w17,w23,w55,w105,w134,w205,w263] z) [w17,w23,w55,w105,w134,w205,w313] (n z [w17,w23,w55,w105,w158,w177,w205,w238] z)) [w17,w23,w55,w105,w158,w205,w238] (n (n z [w17,w23,w55,w105,w177,w205,w238,w296] z) [w17,w23,w55,w105,w177,w238,w296] (n z [w17,w23,w55,w105,w205,w238,w296] z))) [w17,w23,w55,w121,w134,w177,w205] (n (n (n z [w17,w24,w38,w55,w73,w105,w177,w205] z) [w17,w25,w38,w55,w73,w105,w177,w205] (n z [w17,w27,w38,w55,w73,w105,w177,w222] z)) [w17,w27,w38,w55,w73,w121,w177,w205] (n (n z [w17,w28,w38,w55,w73,w105,w177,w222] z) [w17,w28,w38,w55,w73,w121,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7baaab : t7baaab.all (blocked 6 t6) = true := by
  decide +kernel
def t7baaa := (n t7baaaa [w17,w23,w55,w105,w134,w177,w205,w210] t7baaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7baaa : t7baaa.all (blocked 6 t6) = true := by
  simp only [t7baaa, ReplayTree.all, n, ht7baaaa, ht7baaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7baaba := (n (n (n (n (n z [w17,w32,w38,w55,w73,w105,w177,w222] z) [w17,w32,w38,w55,w73,w121,w177,w205] (n z [w17,w35,w38,w55,w73,w105,w177,w205] z)) [w17,w36,w38,w55,w73,w105,w177,w222] (n (n z [w17,w36,w38,w55,w73,w121,w177,w205] z) [w17,w38,w45,w55,w73,w105,w177,w205] (n z [w17,w38,w47,w55,w73,w105,w177,w222] z))) [w17,w38,w47,w55,w73,w121,w177,w205] (n (n (n z [w17,w38,w50,w55,w73,w105,w177,w222] z) [w17,w38,w50,w55,w73,w121,w177,w205] (n z [w17,w38,w55,w59,w73,w105,w177,w222] z)) [w17,w38,w55,w59,w73,w121,w177,w205] (n (n z [w17,w38,w55,w63,w73,w105,w177,w222] z) [w17,w38,w55,w63,w73,w121,w177,w205] (n z [w17,w38,w55,w65,w73,w105,w177,w222] z)))) [w17,w38,w55,w65,w73,w121,w177,w205] (n (n (n (n z [w17,w38,w55,w69,w73,w105,w177,w222] z) [w17,w38,w55,w69,w73,w121,w177,w205] (n z [w17,w38,w55,w69,w94,w105,w177,w205] z)) [w17,w38,w55,w69,w105,w121,w177,w205] (n (n z [w17,w38,w55,w69,w105,w177,w205,w222] z) [w17,w38,w55,w69,w105,w177,w222] (n z [w17,w38,w55,w69,w121,w177,w205] z))) [w17,w38,w55,w73,w91,w105,w177,w222] (n (n (n z [w17,w38,w55,w73,w91,w121,w177,w205] z) [w17,w38,w55,w73,w94,w105,w177,w205] (n z [w17,w38,w55,w73,w96,w105,w177,w222] z)) [w17,w38,w55,w73,w96,w121,w177,w205] (n (n z [w17,w38,w55,w73,w105,w107,w177,w222] z) [w17,w38,w55,w73,w105,w116,w177,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7baaba : t7baaba.all (blocked 6 t6) = true := by
  decide +kernel
def t7baabb := (n (n (n (n (n z [w17,w38,w55,w73,w105,w121,w177,w205] z) [w17,w38,w55,w73,w105,w121,w177,w222] (n z [w17,w38,w55,w73,w105,w121,w177,w296] z)) [w17,w38,w55,w73,w105,w121,w195,w205] (n (n z [w17,w38,w55,w73,w105,w121,w205,w238] z) [w17,w38,w55,w73,w105,w121,w205,w263] (n z [w17,w38,w55,w73,w105,w121,w205,w313] z))) [w17,w38,w55,w73,w105,w134,w177,w222] (n (n (n z [w17,w38,w55,w73,w105,w149,w177,w222] z) [w17,w38,w55,w73,w105,w158,w177,w222] (n z [w17,w38,w55,w73,w105,w159,w177,w222] z)) [w17,w38,w55,w73,w105,w173,w177,w222] (n (n z [w17,w38,w55,w73,w105,w173,w198,w205] z) [w17,w38,w55,w73,w105,w173,w205,w222] (n z [w17,w38,w55,w73,w105,w173,w222] z)))) [w17,w38,w55,w73,w105,w177,w195,w222] (n (n (n (n z [w17,w38,w55,w73,w105,w177,w198,w205] z) [w17,w38,w55,w73,w105,w177,w201,w222] (n z [w17,w38,w55,w73,w105,w177,w205,w222] z)) [w17,w38,w55,w73,w105,w177,w205,w336] (n (n z [w17,w38,w55,w73,w105,w177,w210,w222] z) [w17,w38,w55,w73,w105,w177,w215,w222] (n z [w17,w38,w55,w73,w105,w177,w222] z))) [w17,w38,w55,w73,w105,w177,w222,w222] (n (n (n z [w17,w38,w55,w73,w105,w177,w222,w223] z) [w17,w38,w55,w73,w105,w177,w222,w224] (n z [w17,w38,w55,w73,w105,w177,w222,w238] z)) [w17,w38,w55,w73,w105,w177,w222,w251] (n (n z [w17,w38,w55,w73,w105,w177,w222,w256] z) [w17,w38,w55,w73,w105,w177,w222,w261] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7baabb : t7baabb.all (blocked 6 t6) = true := by
  decide +kernel
def t7baab := (n t7baaba [w17,w38,w55,w73,w105,w121,w173,w205] t7baabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7baab : t7baab.all (blocked 6 t6) = true := by
  simp only [t7baab, ReplayTree.all, n, ht7baaba, ht7baabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7baa := (n t7baaa [w17,w31,w38,w55,w73,w105,w177,w205] t7baab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7baa : t7baa.all (blocked 6 t6) = true := by
  simp only [t7baa, ReplayTree.all, n, ht7baaa, ht7baab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7babaa := (n (n (n (n (n z [w17,w38,w55,w73,w105,w177,w222,w273] z) [w17,w38,w55,w73,w105,w177,w222,w280] (n z [w17,w38,w55,w73,w105,w177,w222,w296] z)) [w17,w38,w55,w73,w105,w177,w222,w307] (n (n z [w17,w38,w55,w73,w105,w177,w222,w313] z) [w17,w38,w55,w73,w105,w177,w222,w329] (n z [w17,w38,w55,w73,w105,w177,w222,w336] z))) [w17,w38,w55,w73,w105,w195,w205,w222] (n (n (n z [w17,w38,w55,w73,w105,w195,w222] z) [w17,w38,w55,w73,w105,w205,w222,w238] (n z [w17,w38,w55,w73,w105,w205,w222,w263] z)) [w17,w38,w55,w73,w105,w205,w222,w313] (n (n z [w17,w38,w55,w73,w105,w222,w238] z) [w17,w38,w55,w73,w105,w222,w263] (n z [w17,w38,w55,w73,w107,w121,w177,w205] z)))) [w17,w38,w55,w73,w116,w121,w177,w205] (n (n (n (n z [w17,w38,w55,w73,w121,w121,w177,w205] z) [w17,w38,w55,w73,w121,w122,w177,w205] (n z [w17,w38,w55,w73,w121,w123,w177,w205] z)) [w17,w38,w55,w73,w121,w134,w177,w205] (n (n z [w17,w38,w55,w73,w121,w149,w177,w205] z) [w17,w38,w55,w73,w121,w154,w177,w205] (n z [w17,w38,w55,w73,w121,w158,w177,w205] z))) [w17,w38,w55,w73,w121,w159,w177,w205] (n (n (n z [w17,w38,w55,w73,w121,w169,w177,w205] z) [w17,w38,w55,w73,w121,w173,w177,w205] (n z [w17,w38,w55,w73,w121,w173,w205] z)) [w17,w38,w55,w73,w121,w177,w195,w205] (n (n z [w17,w38,w55,w73,w121,w177,w201,w205] z) [w17,w38,w55,w73,w121,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7babaa : t7babaa.all (blocked 6 t6) = true := by
  decide +kernel
def t7babab := (n (n (n (n (n z [w17,w38,w55,w73,w121,w177,w205,w215] z) [w17,w38,w55,w73,w121,w177,w205,w222] (n z [w17,w38,w55,w73,w121,w177,w205,w238] z)) [w17,w38,w55,w73,w121,w177,w205,w251] (n (n z [w17,w38,w55,w73,w121,w177,w205,w261] z) [w17,w38,w55,w73,w121,w177,w205,w263] (n z [w17,w38,w55,w73,w121,w177,w205,w280] z))) [w17,w38,w55,w73,w121,w177,w205,w296] (n (n (n z [w17,w38,w55,w73,w121,w177,w205,w313] z) [w17,w38,w55,w73,w121,w177,w205,w324] (n z [w17,w38,w55,w73,w121,w177,w205,w329] z)) [w17,w38,w55,w73,w121,w177,w205,w336] (n (n z [w17,w38,w55,w73,w121,w177,w222] z) [w17,w38,w55,w73,w121,w177,w296] (n z [w17,w38,w55,w73,w121,w195,w205] z)))) [w17,w38,w55,w73,w121,w205,w238] (n (n (n (n z [w17,w38,w55,w73,w121,w205,w263] z) [w17,w38,w55,w73,w121,w205,w313] (n z [w17,w38,w55,w73,w177,w205,w222,w313] z)) [w17,w38,w55,w73,w177,w222,w313] (n (n z [w17,w38,w55,w73,w205,w222,w313] z) [w17,w38,w55,w91,w105,w121,w177,w205] (n z [w17,w38,w55,w91,w105,w177,w205,w222] z))) [w17,w38,w55,w91,w105,w177,w222] (n (n (n z [w17,w38,w55,w91,w121,w177,w205] z) [w17,w38,w55,w105,w121,w134,w177,w205] (n z [w17,w38,w55,w105,w121,w158,w177,w205] z)) [w17,w38,w55,w105,w121,w177,w205,w296] (n (n z [w17,w38,w55,w105,w121,w177,w296] z) [w17,w38,w55,w105,w134,w177,w205,w222] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7babab : t7babab.all (blocked 6 t6) = true := by
  decide +kernel
def t7baba := (n t7babaa [w17,w38,w55,w73,w121,w177,w205,w210] t7babab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7baba : t7baba.all (blocked 6 t6) = true := by
  simp only [t7baba, ReplayTree.all, n, ht7babaa, ht7babab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7babba := (n (n (n (n (n z [w17,w38,w55,w105,w158,w177,w205,w222] z) [w17,w38,w55,w105,w158,w177,w222] (n z [w17,w38,w55,w105,w177,w205,w222,w296] z)) [w17,w38,w55,w105,w177,w222,w296] (n (n z [w17,w38,w55,w121,w134,w177,w205] z) [w17,w38,w55,w121,w158,w177,w205] (n z [w17,w38,w63,w73,w105,w121,w177,w205] z))) [w17,w38,w63,w73,w105,w177,w205,w222] (n (n (n z [w17,w38,w63,w73,w105,w177,w222] z) [w17,w38,w63,w73,w121,w177,w205] (n z [w17,w55,w73,w105,w121,w134,w177,w205] z)) [w17,w55,w73,w105,w177,w205,w222,w238] (n (n z [w17,w55,w73,w105,w177,w222,w238] z) [w17,w55,w73,w105,w205,w222,w238] (n z [w17,w55,w73,w105,w222,w238] z)))) [w17,w55,w73,w121,w134,w177,w205] (n (n (n (n z [w17,w55,w105,w121,w134,w177,w205] z) [w17,w55,w121,w134,w177,w205] (n z [w18,w23,w38,w55,w73,w105,w177,w205] z)) [w19,w23,w38,w55,w73,w105,w177,w205] (n (n z [w20,w23,w38,w55,w73,w105,w177,w205] z) [w21,w23,w38,w55,w73,w105,w177,w205] (n z [w22,w23,w38,w55,w73,w105,w177,w205] z))) [w22,w38,w50,w55,w73,w105,w177,w205] (n (n (n z [w22,w38,w55,w73,w105,w177,w205] z) [w23,w26,w38,w55,w73,w105,w177,w205] (n z [w23,w27,w38,w55,w73,w105,w195,w205] z)) [w23,w27,w38,w55,w91,w105,w177,w205] (n (n z [w23,w27,w38,w63,w73,w105,w177,w205] z) [w23,w28,w38,w55,w73,w105,w195,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7babba : t7babba.all (blocked 6 t6) = true := by
  decide +kernel
def t7babbb := (n (n (n (n (n z [w23,w28,w38,w63,w73,w105,w177,w205] z) [w23,w30,w38,w55,w73,w105,w177,w205] (n z [w23,w32,w38,w55,w73,w105,w195,w205] z)) [w23,w32,w38,w55,w91,w105,w177,w205] (n (n z [w23,w32,w38,w63,w73,w105,w177,w205] z) [w23,w34,w38,w55,w73,w105,w177,w205] (n z [w23,w36,w38,w55,w73,w105,w195,w205] z))) [w23,w36,w38,w55,w91,w105,w177,w205] (n (n (n z [w23,w36,w38,w63,w73,w105,w177,w205] z) [w23,w36,w50,w55,w73,w105,w177,w205] (n z [w23,w38,w43,w55,w73,w105,w177,w205] z)) [w23,w38,w46,w55,w73,w105,w177,w205] (n (n z [w23,w38,w47,w55,w73,w105,w195,w205] z) [w23,w38,w47,w55,w91,w105,w177,w205] (n z [w23,w38,w47,w63,w73,w105,w177,w205] z)))) [w23,w38,w50,w55,w69,w105,w177,w205] (n (n (n (n z [w23,w38,w50,w55,w73,w105,w173,w205] z) [w23,w38,w50,w55,w73,w105,w177,w205] (n z [w23,w38,w50,w55,w73,w105,w177,w222] z)) [w23,w38,w50,w55,w73,w105,w177,w296] (n (n z [w23,w38,w50,w55,w73,w105,w195,w205] z) [w23,w38,w50,w55,w73,w105,w205,w238] (n z [w23,w38,w50,w55,w73,w105,w205,w248] z))) [w23,w38,w50,w55,w73,w105,w205,w263] (n (n (n z [w23,w38,w50,w55,w73,w105,w205,w313] z) [w23,w38,w50,w55,w73,w121,w177,w205] (n z [w23,w38,w50,w55,w73,w177,w205,w313] z)) [w23,w38,w50,w55,w73,w205,w313] (n (n z [w23,w38,w50,w55,w91,w105,w177,w205] z) [w23,w38,w50,w55,w105,w134,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7babbb : t7babbb.all (blocked 6 t6) = true := by
  decide +kernel
def t7babb := (n t7babba [w23,w28,w38,w55,w91,w105,w177,w205] t7babbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7babb : t7babb.all (blocked 6 t6) = true := by
  simp only [t7babb, ReplayTree.all, n, ht7babba, ht7babbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7bab := (n t7baba [w17,w38,w55,w105,w134,w177,w222] t7babb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bab : t7bab.all (blocked 6 t6) = true := by
  simp only [t7bab, ReplayTree.all, n, ht7baba, ht7babb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7ba := (n t7baa [w17,w38,w55,w73,w105,w177,w222,w263] t7bab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7ba : t7ba.all (blocked 6 t6) = true := by
  simp only [t7ba, ReplayTree.all, n, ht7baa, ht7bab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7bbaaa := (n (n (n (n (n z [w23,w38,w50,w55,w105,w158,w177,w205] z) [w23,w38,w50,w55,w105,w177,w205,w296] (n z [w23,w38,w50,w55,w105,w177,w296] z)) [w23,w38,w50,w63,w73,w105,w177,w205] (n (n z [w23,w38,w55,w59,w73,w105,w195,w205] z) [w23,w38,w55,w59,w91,w105,w177,w205] (n z [w23,w38,w55,w60,w73,w105,w177,w205] z))) [w23,w38,w55,w63,w69,w105,w177,w205] (n (n (n z [w23,w38,w55,w63,w73,w105,w173,w205] z) [w23,w38,w55,w63,w73,w105,w177,w205] (n z [w23,w38,w55,w63,w73,w105,w177,w222] z)) [w23,w38,w55,w63,w73,w105,w177,w296] (n (n z [w23,w38,w55,w63,w73,w105,w195,w205] z) [w23,w38,w55,w63,w73,w105,w205,w238] (n z [w23,w38,w55,w63,w73,w105,w205,w263] z)))) [w23,w38,w55,w63,w73,w105,w205,w271] (n (n (n (n z [w23,w38,w55,w63,w73,w105,w205,w313] z) [w23,w38,w55,w63,w73,w121,w177,w205] (n z [w23,w38,w55,w63,w73,w177,w205,w313] z)) [w23,w38,w55,w63,w73,w205,w313] (n (n z [w23,w38,w55,w63,w91,w105,w177,w205] z) [w23,w38,w55,w63,w105,w134,w177,w205] (n z [w23,w38,w55,w63,w105,w158,w177,w205] z))) [w23,w38,w55,w63,w105,w166,w177,w205] (n (n (n z [w23,w38,w55,w63,w105,w177,w205,w296] z) [w23,w38,w55,w63,w105,w177,w296] (n z [w23,w38,w55,w65,w73,w105,w195,w205] z)) [w23,w38,w55,w65,w91,w105,w177,w205] (n (n z [w23,w38,w55,w68,w73,w105,w177,w205] z) [w23,w38,w55,w69,w73,w105,w195,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bbaaa : t7bbaaa.all (blocked 6 t6) = true := by
  decide +kernel
def t7bbaab := (n (n (n (n (n z [w23,w38,w55,w69,w91,w105,w177,w205] z) [w23,w38,w55,w69,w105,w177,w195,w205] (n z [w23,w38,w55,w69,w105,w195,w205] z)) [w23,w38,w55,w73,w84,w105,w177,w205] (n (n z [w23,w38,w55,w73,w87,w105,w177,w205] z) [w23,w38,w55,w73,w91,w105,w173,w205] (n z [w23,w38,w55,w73,w91,w105,w177,w205] z))) [w23,w38,w55,w73,w91,w105,w177,w222] (n (n (n z [w23,w38,w55,w73,w91,w105,w177,w296] z) [w23,w38,w55,w73,w91,w105,w195,w205] (n z [w23,w38,w55,w73,w91,w105,w205,w238] z)) [w23,w38,w55,w73,w91,w105,w205,w263] (n (n z [w23,w38,w55,w73,w91,w105,w205,w313] z) [w23,w38,w55,w73,w91,w121,w177,w205] (n z [w23,w38,w55,w73,w91,w177,w205,w313] z)))) [w23,w38,w55,w73,w91,w205,w313] (n (n (n (n z [w23,w38,w55,w73,w96,w105,w195,w205] z) [w23,w38,w55,w73,w105,w107,w195,w205] (n z [w23,w38,w55,w73,w105,w116,w195,w205] z)) [w23,w38,w55,w73,w105,w121,w195,w205] (n (n z [w23,w38,w55,w73,w105,w134,w195,w205] z) [w23,w38,w55,w73,w105,w144,w177,w205] (n z [w23,w38,w55,w73,w105,w149,w195,w205] z))) [w23,w38,w55,w73,w105,w158,w195,w205] (n (n (n z [w23,w38,w55,w73,w105,w159,w195,w205] z) [w23,w38,w55,w73,w105,w166,w177,w205] (n z [w23,w38,w55,w73,w105,w173,w189,w205] z)) [w23,w38,w55,w73,w105,w173,w195,w205] (n (n z [w23,w38,w55,w73,w105,w177,w189,w205] z) [w23,w38,w55,w73,w105,w177,w192,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bbaab : t7bbaab.all (blocked 6 t6) = true := by
  decide +kernel
def t7bbaa := (n t7bbaaa [w23,w38,w55,w69,w87,w105,w177,w205] t7bbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bbaa : t7bbaa.all (blocked 6 t6) = true := by
  simp only [t7bbaa, ReplayTree.all, n, ht7bbaaa, ht7bbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7bbaba := (n (n (n (n (n z [w23,w38,w55,w73,w105,w177,w195,w222] z) [w23,w38,w55,w73,w105,w177,w195,w296] (n z [w23,w38,w55,w73,w105,w177,w205,w248] z)) [w23,w38,w55,w73,w105,w177,w205,w271] (n (n z [w23,w38,w55,w73,w105,w177,w205,w289] z) [w23,w38,w55,w73,w105,w189,w205] (n z [w23,w38,w55,w73,w105,w192,w205] z))) [w23,w38,w55,w73,w105,w195,w195,w205] (n (n (n z [w23,w38,w55,w73,w105,w195,w201,w205] z) [w23,w38,w55,w73,w105,w195,w203,w205] (n z [w23,w38,w55,w73,w105,w195,w205] z)) [w23,w38,w55,w73,w105,w195,w205,w210] (n (n z [w23,w38,w55,w73,w105,w195,w205,w215] z) [w23,w38,w55,w73,w105,w195,w205,w218] (n z [w23,w38,w55,w73,w105,w195,w205,w222] z)))) [w23,w38,w55,w73,w105,w195,w205,w238] (n (n (n (n z [w23,w38,w55,w73,w105,w195,w205,w248] z) [w23,w38,w55,w73,w105,w195,w205,w251] (n z [w23,w38,w55,w73,w105,w195,w205,w261] z)) [w23,w38,w55,w73,w105,w195,w205,w263] (n (n z [w23,w38,w55,w73,w105,w195,w205,w271] z) [w23,w38,w55,w73,w105,w195,w205,w280] (n z [w23,w38,w55,w73,w105,w195,w205,w289] z))) [w23,w38,w55,w73,w105,w195,w205,w296] (n (n (n z [w23,w38,w55,w73,w105,w195,w205,w313] z) [w23,w38,w55,w73,w105,w195,w205,w321] (n z [w23,w38,w55,w73,w105,w195,w205,w329] z)) [w23,w38,w55,w73,w105,w195,w222] (n (n z [w23,w38,w55,w73,w105,w205,w238,w248] z) [w23,w38,w55,w73,w105,w205,w248] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bbaba : t7bbaba.all (blocked 6 t6) = true := by
  decide +kernel
def t7bbabb := (n (n (n (n (n z [w23,w38,w55,w73,w105,w205,w271] z) [w23,w38,w55,w73,w121,w177,w195,w205] (n z [w23,w38,w55,w73,w121,w195,w205] z)) [w23,w38,w55,w73,w177,w195,w205,w313] (n (n z [w23,w38,w55,w73,w195,w205,w313] z) [w23,w38,w55,w84,w105,w177,w205] (n z [w23,w38,w55,w87,w105,w177,w205] z))) [w23,w38,w55,w91,w91,w105,w177,w205] (n (n (n z [w23,w38,w55,w91,w96,w105,w177,w205] z) [w23,w38,w55,w91,w99,w105,w177,w205] (n z [w23,w38,w55,w91,w105,w107,w177,w205] z)) [w23,w38,w55,w91,w105,w116,w177,w205] (n (n z [w23,w38,w55,w91,w105,w117,w177,w205] z) [w23,w38,w55,w91,w105,w121,w177,w205] (n z [w23,w38,w55,w91,w105,w134,w177,w205] z)))) [w23,w38,w55,w91,w105,w144,w177,w205] (n (n (n (n z [w23,w38,w55,w91,w105,w149,w177,w205] z) [w23,w38,w55,w91,w105,w158,w177,w205] (n z [w23,w38,w55,w91,w105,w159,w177,w205] z)) [w23,w38,w55,w91,w105,w166,w177,w205] (n (n z [w23,w38,w55,w91,w105,w173,w177,w205] z) [w23,w38,w55,w91,w105,w173,w205] (n z [w23,w38,w55,w91,w105,w177,w195,w205] z))) [w23,w38,w55,w91,w105,w177,w201,w205] (n (n (n z [w23,w38,w55,w91,w105,w177,w205] z) [w23,w38,w55,w91,w105,w177,w205,w210] (n z [w23,w38,w55,w91,w105,w177,w205,w215] z)) [w23,w38,w55,w91,w105,w177,w205,w222] (n (n z [w23,w38,w55,w91,w105,w177,w205,w238] z) [w23,w38,w55,w91,w105,w177,w205,w251] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bbabb : t7bbabb.all (blocked 6 t6) = true := by
  decide +kernel
def t7bbab := (n t7bbaba [w23,w38,w55,w73,w105,w205,w263,w271] t7bbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bbab : t7bbab.all (blocked 6 t6) = true := by
  simp only [t7bbab, ReplayTree.all, n, ht7bbaba, ht7bbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7bba := (n t7bbaa [w23,w38,w55,w73,w105,w177,w195,w205] t7bbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bba : t7bba.all (blocked 6 t6) = true := by
  simp only [t7bba, ReplayTree.all, n, ht7bbaa, ht7bbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7bbbaa := (n (n (n (n (n z [w23,w38,w55,w91,w105,w177,w205,w263] z) [w23,w38,w55,w91,w105,w177,w205,w280] (n z [w23,w38,w55,w91,w105,w177,w205,w289] z)) [w23,w38,w55,w91,w105,w177,w205,w296] (n (n z [w23,w38,w55,w91,w105,w177,w205,w304] z) [w23,w38,w55,w91,w105,w177,w205,w313] (n z [w23,w38,w55,w91,w105,w177,w205,w329] z))) [w23,w38,w55,w91,w105,w177,w222] (n (n (n z [w23,w38,w55,w91,w105,w177,w296] z) [w23,w38,w55,w91,w105,w195,w205] (n z [w23,w38,w55,w91,w105,w205,w238] z)) [w23,w38,w55,w91,w105,w205,w263] (n (n z [w23,w38,w55,w91,w105,w205,w313] z) [w23,w38,w55,w91,w121,w177,w205] (n z [w23,w38,w55,w105,w134,w144,w177,w205] z)))) [w23,w38,w55,w105,w134,w177,w195,w205] (n (n (n (n z [w23,w38,w55,w105,w134,w195,w205] z) [w23,w38,w55,w105,w144,w177,w205] (n z [w23,w38,w55,w105,w158,w166,w177,w205] z)) [w23,w38,w55,w105,w158,w177,w195,w205] (n (n z [w23,w38,w55,w105,w158,w195,w205] z) [w23,w38,w55,w105,w166,w177,w205] (n z [w23,w38,w55,w105,w177,w195,w205,w296] z))) [w23,w38,w55,w105,w177,w195,w296] (n (n (n z [w23,w38,w55,w105,w195,w205,w296] z) [w23,w38,w59,w63,w73,w105,w177,w205] (n z [w23,w38,w60,w73,w105,w177,w205] z)) [w23,w38,w63,w63,w73,w105,w177,w205] (n (n z [w23,w38,w63,w65,w73,w105,w177,w205] z) [w23,w38,w63,w67,w73,w105,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bbbaa : t7bbbaa.all (blocked 6 t6) = true := by
  decide +kernel
def t7bbbab := (n (n (n (n (n z [w23,w38,w63,w69,w73,w105,w177,w205] z) [w23,w38,w63,w69,w105,w177,w205] (n z [w23,w38,w63,w73,w91,w105,w177,w205] z)) [w23,w38,w63,w73,w96,w105,w177,w205] (n (n z [w23,w38,w63,w73,w105,w107,w177,w205] z) [w23,w38,w63,w73,w105,w116,w177,w205] (n z [w23,w38,w63,w73,w105,w121,w177,w205] z))) [w23,w38,w63,w73,w105,w134,w177,w205] (n (n (n z [w23,w38,w63,w73,w105,w149,w177,w205] z) [w23,w38,w63,w73,w105,w158,w177,w205] (n z [w23,w38,w63,w73,w105,w159,w177,w205] z)) [w23,w38,w63,w73,w105,w166,w177,w205] (n (n z [w23,w38,w63,w73,w105,w167,w177,w205] z) [w23,w38,w63,w73,w105,w173,w177,w205] (n z [w23,w38,w63,w73,w105,w173,w205] z)))) [w23,w38,w63,w73,w105,w177,w195,w205] (n (n (n (n z [w23,w38,w63,w73,w105,w177,w201,w205] z) [w23,w38,w63,w73,w105,w177,w205] (n z [w23,w38,w63,w73,w105,w177,w205,w210] z)) [w23,w38,w63,w73,w105,w177,w205,w215] (n (n z [w23,w38,w63,w73,w105,w177,w205,w222] z) [w23,w38,w63,w73,w105,w177,w205,w238] (n z [w23,w38,w63,w73,w105,w177,w205,w251] z))) [w23,w38,w63,w73,w105,w177,w205,w261] (n (n (n z [w23,w38,w63,w73,w105,w177,w205,w263] z) [w23,w38,w63,w73,w105,w177,w205,w269] (n z [w23,w38,w63,w73,w105,w177,w205,w271] z)) [w23,w38,w63,w73,w105,w177,w205,w280] (n (n z [w23,w38,w63,w73,w105,w177,w205,w296] z) [w23,w38,w63,w73,w105,w177,w205,w313] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bbbab : t7bbbab.all (blocked 6 t6) = true := by
  decide +kernel
def t7bbba := (n t7bbbaa [w23,w38,w63,w68,w73,w105,w177,w205] t7bbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bbba : t7bbba.all (blocked 6 t6) = true := by
  simp only [t7bbba, ReplayTree.all, n, ht7bbbaa, ht7bbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7bbbba := (n (n (n (n (n z [w23,w38,w63,w73,w105,w177,w222] z) [w23,w38,w63,w73,w105,w195,w205] (n z [w23,w38,w63,w73,w105,w205,w238] z)) [w23,w38,w63,w73,w105,w205,w263] (n (n z [w23,w38,w63,w73,w105,w205,w271] z) [w23,w38,w63,w73,w105,w205,w313] (n z [w23,w38,w63,w73,w121,w177,w205] z))) [w23,w38,w63,w91,w105,w177,w205] (n (n (n z [w23,w38,w63,w105,w134,w177,w205] z) [w23,w38,w63,w105,w158,w177,w205] (n z [w23,w38,w63,w105,w166,w177,w205] z)) [w23,w38,w63,w105,w177,w205,w296] (n (n z [w23,w46,w55,w73,w105,w177,w205] z) [w23,w47,w50,w55,w73,w105,w177,w205] (n z [w23,w50,w55,w73,w105,w134,w177,w205] z)))) [w23,w50,w55,w73,w105,w149,w177,w205] (n (n (n (n z [w23,w50,w55,w73,w105,w177,w205,w238] z) [w23,w50,w55,w73,w105,w177,w205,w251] (n z [w23,w50,w55,w73,w105,w205,w238] z)) [w23,w50,w55,w105,w134,w177,w205] (n (n z [w23,w55,w63,w73,w105,w134,w177,w205] z) [w23,w55,w63,w73,w105,w177,w205,w238] (n z [w23,w55,w63,w73,w105,w205,w238] z))) [w23,w55,w63,w105,w134,w177,w205] (n (n (n z [w23,w55,w73,w91,w105,w134,w177,w205] z) [w23,w55,w73,w91,w105,w177,w205,w238] (n z [w23,w55,w73,w91,w105,w205,w238] z)) [w23,w55,w73,w105,w134,w144,w177,w205] (n (n z [w23,w55,w73,w105,w134,w177,w195,w205] z) [w23,w55,w73,w105,w134,w195,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bbbba : t7bbbba.all (blocked 6 t6) = true := by
  decide +kernel
def t7bbbbb := (n (n (n (n (n z [w23,w55,w73,w105,w177,w205,w238,w248] z) [w23,w55,w73,w105,w195,w205,w238] (n z [w23,w55,w73,w105,w205,w238,w248] z)) [w23,w55,w91,w105,w134,w177,w205] (n (n z [w23,w55,w91,w105,w177,w205,w238] z) [w23,w55,w91,w105,w205,w238] (n z [w23,w55,w105,w134,w144,w177,w205] z))) [w23,w55,w105,w134,w177,w195,w205] (n (n (n z [w23,w55,w105,w134,w195,w205] z) [w38,w50,w55,w73,w105,w121,w177,w205] (n z [w38,w50,w55,w73,w105,w177,w205,w222] z)) [w38,w50,w55,w73,w105,w177,w222] (n (n z [w38,w50,w55,w73,w121,w177,w205] z) [w38,w55,w63,w73,w105,w121,w177,w205] z))) [w38,w55,w63,w73,w105,w177,w205,w222] (n (n (n (n z [w38,w55,w63,w73,w105,w177,w222] z) [w38,w55,w63,w73,w121,w177,w205] (n z [w38,w55,w73,w91,w105,w121,w177,w205] z)) [w38,w55,w73,w91,w121,w177,w205] (n (n z [w38,w55,w73,w105,w177,w195,w205,w222] z) [w38,w55,w73,w105,w177,w195,w222] (n z [w38,w55,w73,w105,w195,w205,w222] z))) [w38,w55,w73,w105,w195,w222] (n (n (n z [w38,w55,w91,w105,w121,w177,w205] z) [w38,w55,w91,w121,w177,w205] (n z [w38,w63,w73,w105,w121,w177,w205] z)) [w38,w63,w73,w105,w177,w205,w222] (n (n z [w38,w63,w73,w105,w177,w222] z) [w38,w63,w73,w121,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bbbbb : t7bbbbb.all (blocked 6 t6) = true := by
  decide +kernel
def t7bbbb := (n t7bbbba [w23,w55,w73,w105,w177,w195,w205,w238] t7bbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bbbb : t7bbbb.all (blocked 6 t6) = true := by
  simp only [t7bbbb, ReplayTree.all, n, ht7bbbba, ht7bbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7bbb := (n t7bbba [w23,w38,w63,w73,w105,w177,w205,w329] t7bbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bbb : t7bbb.all (blocked 6 t6) = true := by
  simp only [t7bbb, ReplayTree.all, n, ht7bbba, ht7bbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7bb := (n t7bba [w23,w38,w55,w91,w105,w177,w205,w261] t7bbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bb : t7bb.all (blocked 6 t6) = true := by
  simp only [t7bb, ReplayTree.all, n, ht7bba, ht7bbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7b := (n t7ba [w23,w38,w50,w55,w105,w144,w177,w205] t7bb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7b : t7b.all (blocked 6 t6) = true := by
  simp only [t7b, ReplayTree.all, n, ht7ba, ht7bb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7 := (n t7a [w17,w23,w55,w73,w105,w205,w238,w340] t7b)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7 : t7.all (blocked 6 t6) = true := by
  simp only [t7, ReplayTree.all, n, ht7a, ht7b, Bool.true_and, Bool.and_true]
  decide +kernel
theorem s7 : sound 7 t7 := layer_sound s6 ht7
def t8aa := (n (n (n (n (n z [w0,w17,w23,w38,w55,w73,w105,w177,w205] z) [w1,w17,w23,w38,w55,w73,w105,w177,w205] z) [w2,w17,w23,w38,w55,w73,w105,w177,w205] (n z [w3,w17,w23,w38,w55,w73,w105,w177,w205] z)) [w4,w17,w23,w38,w55,w73,w105,w177,w205] (n (n (n z [w5,w17,w23,w38,w55,w73,w105,w177,w205] z) [w6,w17,w23,w38,w55,w73,w105,w177,w205] z) [w7,w17,w23,w38,w55,w73,w105,w177,w205] (n z [w8,w17,w23,w38,w55,w73,w105,w177,w205] z))) [w10,w17,w23,w38,w55,w73,w105,w177,w205] (n (n (n (n z [w12,w17,w23,w38,w55,w73,w105,w177,w205] z) [w13,w17,w23,w38,w55,w73,w105,w177,w205] z) [w13,w23,w38,w55,w73,w105,w177,w205] (n z [w17,w23,w27,w38,w55,w73,w105,w177,w205] z)) [w17,w23,w28,w38,w55,w73,w105,w177,w205] (n (n (n z [w17,w23,w32,w38,w55,w73,w105,w177,w205] z) [w17,w23,w36,w38,w55,w73,w105,w177,w205] z) [w17,w23,w38,w47,w55,w73,w105,w177,w205] (n z [w17,w23,w38,w50,w55,w73,w105,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht8aa : t8aa.all (blocked 7 t7) = true := by
  decide +kernel
def t8ab := (n (n (n (n (n z [w17,w23,w38,w55,w63,w73,w105,w177,w205] z) [w17,w23,w38,w55,w65,w73,w105,w177,w205] z) [w17,w23,w38,w55,w69,w73,w105,w177,w205] (n z [w17,w23,w38,w55,w69,w105,w177,w205] z)) [w17,w23,w38,w55,w73,w91,w105,w177,w205] (n (n (n z [w17,w23,w38,w55,w73,w96,w105,w177,w205] z) [w17,w23,w38,w55,w73,w105,w107,w177,w205] z) [w17,w23,w38,w55,w73,w105,w116,w177,w205] (n z [w17,w23,w38,w55,w73,w105,w121,w177,w205] z))) [w17,w23,w38,w55,w73,w105,w134,w177,w205] (n (n (n (n z [w17,w23,w38,w55,w73,w105,w149,w177,w205] z) [w17,w23,w38,w55,w73,w105,w158,w177,w205] z) [w17,w23,w38,w55,w73,w105,w159,w177,w205] (n z [w17,w23,w38,w55,w73,w105,w173,w177,w205] z)) [w17,w23,w38,w55,w73,w105,w173,w205] (n (n (n z [w17,w23,w38,w55,w73,w105,w177,w195,w205] z) [w17,w23,w38,w55,w73,w105,w177,w201,w205] z) [w17,w23,w38,w55,w73,w105,w177,w205,w210] (n z [w17,w23,w38,w55,w73,w105,w177,w205,w215] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht8ab : t8ab.all (blocked 7 t7) = true := by
  decide +kernel
def t8a := (n t8aa [w17,w23,w38,w55,w59,w73,w105,w177,w205] t8ab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht8a : t8a.all (blocked 7 t7) = true := by
  simp only [t8a, ReplayTree.all, n, ht8aa, ht8ab, Bool.true_and, Bool.and_true]
  decide +kernel
def t8ba := (n (n (n (n (n z [w17,w23,w38,w55,w73,w105,w177,w205,w238] z) [w17,w23,w38,w55,w73,w105,w177,w205,w251] z) [w17,w23,w38,w55,w73,w105,w177,w205,w261] (n z [w17,w23,w38,w55,w73,w105,w177,w205,w263] z)) [w17,w23,w38,w55,w73,w105,w177,w205,w280] (n (n (n z [w17,w23,w38,w55,w73,w105,w177,w205,w296] z) [w17,w23,w38,w55,w73,w105,w177,w205,w313] z) [w17,w23,w38,w55,w73,w105,w177,w205,w329] (n z [w17,w23,w38,w55,w73,w105,w177,w222] z))) [w17,w23,w38,w55,w73,w105,w177,w296] (n (n (n (n z [w17,w23,w38,w55,w73,w105,w195,w205] z) [w17,w23,w38,w55,w73,w105,w205,w238] z) [w17,w23,w38,w55,w73,w105,w205,w263] (n z [w17,w23,w38,w55,w73,w105,w205,w313] z)) [w17,w23,w38,w55,w73,w121,w177,w205] (n (n (n z [w17,w23,w38,w55,w73,w177,w205,w313] z) [w17,w23,w38,w55,w73,w205,w313] z) [w17,w23,w38,w55,w91,w105,w177,w205] (n z [w17,w23,w38,w55,w105,w134,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht8ba : t8ba.all (blocked 7 t7) = true := by
  decide +kernel
def t8bb := (n (n (n (n (n z [w17,w23,w38,w55,w105,w177,w205,w296] z) [w17,w23,w38,w55,w105,w177,w296] z) [w17,w23,w38,w63,w73,w105,w177,w205] (n z [w17,w23,w55,w73,w105,w134,w177,w205] z)) [w17,w23,w55,w73,w105,w177,w205,w238] (n (n (n z [w17,w23,w55,w73,w105,w205,w238] z) [w17,w23,w55,w105,w134,w177,w205] z) [w17,w38,w55,w73,w105,w121,w177,w205] (n z [w17,w38,w55,w73,w105,w177,w205,w222] z))) [w17,w38,w55,w73,w105,w177,w222] (n (n (n (n z [w17,w38,w55,w73,w121,w177,w205] z) [w23,w38,w50,w55,w73,w105,w177,w205] z) [w23,w38,w55,w63,w73,w105,w177,w205] (n z [w23,w38,w55,w73,w91,w105,w177,w205] z)) [w23,w38,w55,w73,w105,w177,w195,w205] (n (n z [w23,w38,w55,w73,w105,w195,w205] z) [w23,w38,w55,w91,w105,w177,w205] (n z [w23,w38,w63,w73,w105,w177,w205] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht8bb : t8bb.all (blocked 7 t7) = true := by
  decide +kernel
def t8b := (n t8ba [w17,w23,w38,w55,w105,w158,w177,w205] t8bb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht8b : t8b.all (blocked 7 t7) = true := by
  simp only [t8b, ReplayTree.all, n, ht8ba, ht8bb, Bool.true_and, Bool.and_true]
  decide +kernel
def t8 := (n t8a [w17,w23,w38,w55,w73,w105,w177,w205,w222] t8b)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht8 : t8.all (blocked 7 t7) = true := by
  simp only [t8, ReplayTree.all, n, ht8a, ht8b, Bool.true_and, Bool.and_true]
  decide +kernel
theorem s8 : sound 8 t8 := layer_sound s7 ht8
def t9 := (n z [w17,w23,w38,w55,w73,w105,w177,w205] z)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht9 : t9.all (blocked 8 t8) = true := by
  decide +kernel
theorem s9 : sound 9 t9 := layer_sound s8 ht9
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem initial_cover : inputs.sublists.all (fun l => cuts l != -1 || t9.find (sortedW l)) = true := by
  decide +kernel

theorem no_small (C : Circuit) (hm : Monotone2 C) (hs : C.size ≤ 9)
    (hr : PEqualNP.Represents.Represents A C) : False := by
  obtain ⟨S, hsub, hl⟩ := compress (get_build C hm hr)
  have hl3 : live basicOps goal 9 S := extend_live hs hl
  let l := inputs.filter (fun w => decide (w ∈ S))
  have hlS : l.toFinset = S := by
    ext v
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hsub h), h⟩⟩
  have hnd : l.Nodup := inputs_nodup.filter _
  have hr' : live basicOps goal 9 l.toFinset := hlS ▸ hl3
  have hmem : l ∈ inputs.sublists := List.mem_sublists.mpr List.filter_sublist
  have hh := List.all_eq_true.mp initial_cover l hmem
  have hit : t9.find (sortedW l) = true := by simpa [cuts_full hr'] using hh
  have perm := sorted_perm l
  exact s9 _ hit (perm.nodup_iff.mpr hnd) (by simpa only [List.toFinset_eq_of_perm _ _ perm] using hr')
end PEqualNP.Outside.L_meta_60834.Aux.Bound

namespace PEqualNP.Outside.L_meta_60834.Aux.Transfer.Restriction

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_start (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_start gs w
  rw [ht]; simp [hl]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

abbrev Stat : Type := Bool ⊕ ℕ

def Stat.val (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | _ => (none, Sum.inl false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or) (hlen : ins.length ≤ 2)
    (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Sum.inl false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Sum.inl false)).val (wiresFrom acc.2 y) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_start r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Sum.inl false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Sum.inl false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_count (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (elim n gs acc).2.length + gs.countP (fun g => decide (k ∈ g.inputs))
      ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _; simp [elim]
  | cons g gs ih =>
    intro acc hok hk hc
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (by simp [elimStep]; omega)
      (by
        obtain ⟨c, hc⟩ := hc
        refine ⟨c, ?_⟩
        simp only [elimStep]
        rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
    rw [h3, List.length_cons, List.countP_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1
        · simpa using hnok.2
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      simp only [hkg, decide_true, ite_true]
      omega
    · have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      simp only [hkg, decide_false, Bool.false_eq_true, ite_false]
      omega

theorem getD_ofFn' {α : Type} (m : ℕ) (f : Fin m → α) (d : α) (j : Fin m) :
    (List.ofFn f).getD j.val d = f j := by
  simp [List.getD_eq_getElem?_getD]

end PEqualNP.Outside.L_meta_60834.Aux.Transfer.Restriction

namespace PEqualNP.Outside.L_meta_60834.Aux.Transfer.WireEval

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepWire x := rfl

lemma foldl_length (gs : List Gate) (w : List Bool) :
    (gs.foldl stepWire w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [stepWire]
    omega

lemma foldl_getD_lt2 (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl stepWire w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (stepWire w g).length := by simp [stepWire]; omega
    rw [ih (stepWire w g) hlt]
    simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_ge (w : List Bool) (i : ℕ) (hi : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

lemma foldl_getD_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    (gs.foldl stepWire w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i =>
        if i < w.length + j then (gs.foldl stepWire w).getD i false else false) := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g gs ih =>
    rw [List.foldl_cons]
    cases j with
    | zero =>
      have h1 : w.length < (stepWire w g).length := by simp [stepWire]
      rw [Nat.add_zero, foldl_getD_lt2 gs (stepWire w g) w.length h1]
      simp only [List.getElem_cons_zero]
      have h2 : (stepWire w g).getD w.length false =
          g.op.eval (g.inputs.map fun i => w.getD i false) := by
        simp [stepWire, List.getD_eq_getElem?_getD]
      rw [h2]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < w.length
      · rw [ite_eq_left hi, foldl_getD_lt2 gs (stepWire w g) i (by simp [stepWire]; omega)]
        simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · rw [ite_eq_right hi]; exact getD_ge w i (by omega)
    | succ j =>
      have hj' : j < gs.length := by simpa using hj
      have key := ih (stepWire w g) j hj'
      have hl : (stepWire w g).length = w.length + 1 := by simp [stepWire]
      rw [hl] at key
      have e : w.length + (j + 1) = w.length + 1 + j := by omega
      simp only [List.getElem_cons_succ]
      rw [e]
      exact key

def val (C : Circuit) (x : List Bool) (u : ℕ) : Bool := (C.wires x).getD u false

lemma eval_eq_val (C : Circuit) (x : List Bool) : C.eval x = val C x C.output := rfl

lemma gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hj]

lemma gateAt_mem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j ∈ C.gates := by
  rw [gateAt_eq hj]; exact List.getElem_mem hj

lemma val_input {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ} (hu : u < n) :
    val C x u = x.getD u false := by
  unfold val; rw [wires_eq_foldl]; exact foldl_getD_lt2 _ _ _ (by omega)

lemma val_ge {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ}
    (hu : n + C.gates.length ≤ u) : val C x u = false := by
  unfold val; apply getD_ge; rw [wires_eq_foldl, foldl_length]; omega

lemma val_gate {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {j : ℕ}
    (hj : j < C.gates.length) :
    val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
      if i < n + j then val C x i else false) := by
  subst hx
  rw [gateAt_eq hj]
  exact foldl_getD_gate C.gates x j hj

def OpMono (R : Bool → Bool → Prop) : Prop :=
  ∀ (op : GateOp), (op = GateOp.and ∨ op = GateOp.or) → ∀ (l : List ℕ) (f g : ℕ → Bool),
    (∀ i ∈ l, R (f i) (g i)) → R (op.eval (l.map f)) (op.eval (l.map g))

lemma opMono_eq : OpMono Eq := by
  intro op _ l f g h
  rw [List.map_congr_left h]

lemma opMono_imp : OpMono (fun a b => a = true → b = true) := by
  intro op hop l f g h
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
    intro h1 i hi; exact h i hi (h1 i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
    rintro ⟨i, hi, h1⟩; exact ⟨i, hi, h i hi h1⟩

lemma mono_ops {C : Circuit} (hM : Monotone2 C) :
    ∀ k < C.gates.length, (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or := by
  intro k hk
  exact (hM _ (gateAt_mem hk)).1

end PEqualNP.Outside.L_meta_60834.Aux.Transfer.WireEval

namespace PEqualNP.Outside.L_meta_60834.Aux.Transfer.DeleteInput

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

open PEqualNP.Outside.L_meta_60834.Aux.Transfer.Restriction PEqualNP.Outside.L_meta_60834.Aux.Transfer.WireEval

def pull {n m : ℕ} (source : Fin n → Option (Fin m)) (y : Fin m → Bool) (i : Fin n) : Bool :=
  ((source i).map y).getD false

def code {n m : ℕ} (source : Fin n → Option (Fin m)) (i : Fin n) : Stat :=
  match source i with
  | none => Sum.inl false
  | some j => Sum.inr j.val

theorem deleteInput {n m : ℕ} (C : Circuit) (mono : Monotone2 C) (source : Fin n → Option (Fin m))
    (p : Fin n) (removed : source p = none) (reader : ∃ g ∈ C.gates, p.val ∈ g.inputs)
    (rejects : ∃ y, circuitFun n C (pull source y) = false) :
    ∃ D : Circuit, Monotone2 D ∧ circuitFun m D = (fun y => circuitFun n C (pull source y)) ∧
      D.size < C.size := by
  let start : List Stat × List Gate := (List.ofFn (code source),[])
  let finish := elim m C.gates start
  have seed (y : Fin m → Bool) : Inv m (List.ofFn y) (List.ofFn (pull source y)) start := by
    refine ⟨by simp [start],?_⟩
    intro i
    by_cases inside : i < n
    · let t : Fin n := ⟨i,inside⟩
      change ((List.ofFn (code source)).getD t.val _).Valid (m+0) ∧
        ((List.ofFn (code source)).getD t.val _).val (List.ofFn y) = (List.ofFn (pull source y)).getD t.val _
      rw [getD_ofFn',getD_ofFn']
      cases h : source t with
      | none => simp [code,h,pull,Stat.Valid,Stat.val]
      | some u => simp [code,h,pull,Stat.Valid,Stat.val,u.isLt]
    · have a : start.1.getD i (Sum.inl false) = Sum.inl false :=
        List.getD_eq_default _ _ (by simp [start]; omega)
      have b : (List.ofFn (pull source y)).getD i false = false :=
        List.getD_eq_default _ _ (by simp; omega)
      rw [a,b]; exact ⟨trivial,rfl⟩
  have known : start.1.getD p.val (Sum.inl false) = Sum.inl false := by
    change (List.ofFn (code source)).getD p.val _ = _
    rw [getD_ofFn']; simp [code,removed]
  have limit := elim_count m p.val C.gates start mono (by simp [start]) ⟨false,known⟩
  have cost : finish.2.length + C.gates.countP (fun g => decide (p.val ∈ g.inputs)) ≤ C.size := by
    simpa [start,finish,Circuit.size] using limit
  obtain ⟨g,hg,read⟩ := reader
  have charge : 0 < C.gates.countP (fun h => decide (p.val ∈ h.inputs)) := by
    by_contra! zero
    exact (List.countP_eq_zero.mp (Nat.le_zero.mp zero) g hg) (decide_eq_true read)
  have short : finish.2.length < C.size := by omega
  let out := finish.1.getD C.output (Sum.inl false)
  have eval (y : Fin m → Bool) :
      out.val (wiresFrom finish.2 (List.ofFn y)) = circuitFun n C (pull source y) :=
    ((inv_elim m (List.ofFn y) (by simp) C.gates _ start mono (seed y)).2 C.output).2
  have legal : ∀ h ∈ finish.2, Ok h := elim_ok m C.gates start (by simp [start])
  cases result : out with
  | inr i =>
    refine ⟨⟨finish.2,i⟩,legal,?_,short⟩
    funext y
    have h := eval y
    rw [result] at h
    exact h
  | inl b =>
    have const (y : Fin m → Bool) : b = circuitFun n C (pull source y) := by
      have h := eval y
      rw [result] at h
      exact h
    obtain ⟨y,hy⟩ := rejects
    have off : b = false := (const y).trans hy
    refine ⟨⟨[],m⟩,by intro h mem; simp at mem,?_,by change 0 < C.size; omega⟩
    funext z
    change (List.ofFn z).getD m false = _
    rw [List.getD_eq_default _ _ (by simp)]
    exact off.symm.trans (const z)

theorem read_of_separation {n : ℕ} (C : Circuit) (mono : Monotone2 C) (p : Fin n)
    (out : C.output ≠ p.val) (x y : Fin n → Bool)
    (ordered : ∀ t, t ≠ p → x t = true → y t = true)
    (on : circuitFun n C x = true) (off : circuitFun n C y = false) :
    ∃ g ∈ C.gates, p.val ∈ g.inputs := by
  by_contra! unread
  have wires (w : ℕ) : w ≠ p.val → val C (List.ofFn x) w = true → val C (List.ofFn y) w = true := by
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro ne
      by_cases raw : w < n
      · let t : Fin n := ⟨w,raw⟩
        rw [val_input List.length_ofFn raw,val_input List.length_ofFn raw]
        simpa [t,raw] using ordered t (fun eq => ne (congrArg Fin.val eq))
      by_cases past : n+C.gates.length ≤ w
      · rw [val_ge List.length_ofFn past]; simp
      obtain ⟨k,rfl⟩ : ∃ k, w=n+k := ⟨w-n,by omega⟩
      have valid : k < C.gates.length := by omega
      rw [val_gate List.length_ofFn valid,val_gate List.length_ofFn valid]
      apply opMono_imp _ (mono_ops mono k valid)
      intro i hi
      by_cases earlier : i < n+k
      · simp only [earlier,ite_true]
        exact ih i earlier (fun eq => unread _ (gateAt_mem valid) (eq ▸ hi))
      · simp [earlier]
  have contradiction := wires C.output out on
  change circuitFun n C y = true at contradiction
  simp [off] at contradiction
end PEqualNP.Outside.L_meta_60834.Aux.Transfer.DeleteInput

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

namespace PEqualNP.Outside.L_meta_60834.Aux.Transfer

def mask {n m : ℕ} (t : ℕ) (u : Fin n) (v : Fin m) : Bool :=
  t.testBit (m * u.val + v.val)

def cell {n m : ℕ} (u : Fin n) (v : Fin m) (w : Fin (n + m)) : Bool :=
  (oneEach u v).getD w.val false

theorem cell_toList {n m : ℕ} (u : Fin n) (v : Fin m) :
    List.ofFn (cell u v) = oneEach u v := by
  apply List.ext_getElem
  · simp [oneEach]
  · intro i hi hj
    simp [cell, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

def dropWire {n m : ℕ} (p : ℕ) (i : Fin n) : Option (Fin m) :=
  let j := if i.val < p then i.val else i.val - 1
  if i.val = p then none else if h : j < m then some ⟨j, h⟩ else none

theorem smaller {n m n' m' : ℕ} (t t' : ℕ)
    (row : Fin n' → Fin n) (col : Fin m' → Fin m) (p : Fin (n + m))
    (a b c : Fin n × Fin m)
    (cert : mask t a.1 a.2 = true ∧ mask t b.1 b.2 = false ∧
      mask t c.1 c.2 = true ∧ cell c.1 c.2 p = false ∧
      (∀ i, i ≠ p → cell a.1 a.2 i = true → cell b.1 b.2 i = true) ∧
      (∀ u v, List.ofFn (DeleteInput.pull (dropWire (n := n+m) (m := n'+m') p.val) (cell u v)) =
        oneEach (row u) (col v)) ∧
      (∀ u v, mask t (row u) (col v) = mask t' u v) ∧
      (∃ (u : Fin n') (v : Fin m'), mask t' u v = false)) {k : ℕ} :
    RepSizeAtMost (@mask n m t) (k + 1) → RepSizeAtMost (@mask n' m' t') k := by
  rintro ⟨C, hm, hs, hr⟩
  obtain ⟨ha, hb, hc, cp, ordered, embed, table, u0, v0, off⟩ := cert
  have evalCell (u : Fin n) (v : Fin m) : circuitFun (n+m) C (cell u v) = mask t u v := by
    change C.eval (List.ofFn _) = _
    rw [cell_toList]
    exact hr u v
  have out : C.output ≠ p.val := by
    intro eq
    have h := (hr c.1 c.2).trans hc
    change WireEval.val C (oneEach c.1 c.2) C.output = true at h
    rw [eq, WireEval.val_input (n := n+m) (by simp [oneEach]) p.isLt] at h
    exact Bool.noConfusion (cp.symm.trans h)
  have reads := DeleteInput.read_of_separation C hm p out (cell a.1 a.2) (cell b.1 b.2)
    ordered ((evalCell _ _).trans ha) ((evalCell _ _).trans hb)
  let src := dropWire (n := n+m) (m := n'+m') p.val
  have compute (u : Fin n') (v : Fin m') :
      circuitFun (n+m) C (DeleteInput.pull src (cell u v)) = mask t' u v := by
    change C.eval (List.ofFn (DeleteInput.pull _ _)) = _
    rw [embed u v]
    exact (hr _ _).trans (table u v)
  obtain ⟨D, legal, eqv, size⟩ := DeleteInput.deleteInput C hm src p
    (by simp [src, dropWire]) reads ⟨cell u0 v0, (compute u0 v0).trans off⟩
  refine ⟨D, legal, by omega, ?_⟩
  intro u v
  rw [← cell_toList u v]
  change circuitFun (n'+m') D (cell u v) = _
  rw [eqv]
  exact compute u v

end PEqualNP.Outside.L_meta_60834.Aux.Transfer

namespace PEqualNP.Outside.L_meta_60834.Aux

open PEqualNP.Represents PEqualNP.Outside.L_meta_60834.Aux.Transfer

theorem dropFirst : RepSizeAtMost (@mask 4 6 1882099) 11 →
    RepSizeAtMost (@mask 4 5 103929) 10 := by
  exact smaller 1882099 103929 (id : Fin 4 → Fin 4) (Fin.succ : Fin 5 → Fin 6)
    4 (0,0) (0,2) (0,1) (by decide +kernel)

theorem dropSecond : RepSizeAtMost (@mask 4 5 103929) 10 →
    RepSizeAtMost (@mask 4 4 4732) 9 := by
  exact smaller 103929 4732 (id : Fin 4 → Fin 4) (Fin.succ : Fin 4 → Fin 5)
    4 (0,0) (0,1) (0,3) (by decide +kernel)

end PEqualNP.Outside.L_meta_60834.Aux

theorem PEqualNP.Outside.L_meta_60834 : (¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (1882099 : ℕ).testBit (6 * u.val + v.val)) 11)) := by
  intro h
  obtain ⟨C, hm, hs, hr⟩ := PEqualNP.Outside.L_meta_60834.Aux.dropSecond
    (PEqualNP.Outside.L_meta_60834.Aux.dropFirst h)
  exact PEqualNP.Outside.L_meta_60834.Aux.Bound.no_small C hm hs hr
