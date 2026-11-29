import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.Checker
import PEqualNP.Library.LRAT.Promise
import PEqualNP.Library.LRAT.PromiseN

namespace PEqualNP.Outside.L_meta_60880_aux

-- Credit: live-set search copied from the merged file L_meta_5469.lean (all-true case: L_meta_5475.lean), constants replaced by auto/fam_rep.py.

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def A : Fin 4 → Fin 6 → Bool := fun (u : Fin 4) (v : Fin 6) => (291571 : ℕ).testBit (6 * u.val + v.val)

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
  [0x7ffffffffffff800c006003001800c006003001800c006003,
   0x3fffffffff8000000000000007003801c00e007003801c00e007003801c,
   0x1fffffffffc000000000000000000000003801c00e007003801c00e007003801c00e0,
   0x3ffe000000000000000000000000000000007c03e01f00f807c03e01f00f807c03e01f00,
   0x3ffe0000007ffc000000fff8000000000fff800000000000000000000000000000000000,
   0xfff8000001fff0000000001fff000040020010008004002001000800400200100,
   0x1fff00000000000000000000000000000081440a205102881440a205102881440a205,
   0x3ffe0000000000000000000108884442221110888444222111088844422,
   0x3ffe000000212109084842421210908484242121090848,
   0x7ffc000000000424212109084842421210908484242121090]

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
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (143 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (143 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 143, differs i goal := by
  unfold differs
  decide +kernel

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

def possible (w : List W) (z : W) : Bool :=
  z == 0 || z == BitVec.allOnes 286 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

def bit (k : Fin 286) (z : W) : Bool := z[k.val]

theorem read_bit (w : List W) (i : ℕ) (k : Fin 286) :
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
    · exact ⟨BitVec.allOnes 286, by simp [possible], by simp [step, GateOp.eval, bit]; decide⟩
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
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 286 ∨ u ∈ available

theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 286 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 286 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 286 ∨ t ∈ available ∨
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
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by omega) (by omega) (cuts_full hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def posL : List (Fin 4 × Fin 6) :=
  [(0, 0), (0, 1), (0, 4), (0, 5), (1, 0), (1, 1), (1, 3), (2, 0), (2, 1), (2, 2), (3, 0)]

def negL : List (Fin 4 × Fin 6) :=
  [(0, 2), (0, 3), (1, 2), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 1), (3, 2), (3, 3), (3, 4),
   (3, 5)]

def samp (k : Fin 286) : Fin 4 × Fin 6 :=
  if k.val < 143 then negL.getD (k.val % 13) (0, 0) else posL.getD ((k.val - 143) / 13) (0, 0)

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
  compile C.gates C.output hg rawInputs inputs.toFinset initial_rep (rows_eval C hr)

theorem extend_live {m n : ℕ} {s : Finset W} (le : m ≤ n) (h : live basicOps goal m s) :
    live basicOps goal n s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem inputs_nodup : inputs.Nodup := by decide +kernel

def optimizedO (lo : ℕ) (known : List (ℕ × ℕ × List W)) : ℕ → ℕ → List W → Bool
  | 0, _, ws => ws == [goal]
  | k + 1, extra, ws => !(decide (lo ≤ k + 1) && known.contains (k + 1, extra, ws)) && (ws == [goal] ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimizedO lo known k) a b r))

theorem optimizedO_eq (lo : ℕ) (known : List (ℕ × ℕ × List W))
    (hk : ∀ t ∈ known, optimized t.1 t.2.1 t.2.2 = false) :
    ∀ (k extra : ℕ) (ws : List W), optimizedO lo known k extra ws = optimized k extra ws := by
  intro k
  induction k with
  | zero => intro extra ws; rfl
  | succ k ih =>
    intro extra ws
    have hf : optimizedO lo known k = optimized k := funext fun e => funext fun l => ih e l
    by_cases hm : lo ≤ k + 1 ∧ (k + 1, extra, ws) ∈ known
    · have h1 : optimized (k + 1) extra ws = false := hk _ hm.2
      have h2 : (decide (lo ≤ k + 1) && known.contains (k + 1, extra, ws)) = true := by simpa using hm
      rw [h1]
      simp only [optimizedO, h2, Bool.not_true, Bool.false_and]
    · have h2 : (decide (lo ≤ k + 1) && known.contains (k + 1, extra, ws)) = false := by simpa using hm
      simp only [optimizedO, optimized, h2, hf, Bool.not_false, Bool.true_and]

def kn0 : List (ℕ × ℕ × List W) := []

theorem hkn0 : ∀ t ∈ kn0, optimized t.1 t.2.1 t.2.2 = false := by
  intro t ht
  cases ht

def s0 : ℕ × ℕ × List W :=
  (8, 0, [0x3ffe0000007ffc000000ffffffffffffffff800c006003001800c006003001800c006003,
   0x3ffe0000007ffc000000fff8000000000fff800000000000000000000000000000000000,
   0x3fffffffff8000000000000007003801c00e007003801c00e007003801c,
   0x1fffffffffc000000000000000000000003801c00e007003801c00e007003801c00e0,
   0xfff8000001fff0000000001fff000040020010008004002001000800400200100,
   0x1fff00000000000000000000000000000081440a205102881440a205102881440a205,
   0x3ffe0000000000000000000108884442221110888444222111088844422,
   0x3ffe000000212109084842421210908484242121090848,
   0x7ffc000000000424212109084842421210908484242121090])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem st0 : optimizedO 7 kn0 s0.1 s0.2.1 s0.2.2 = false := by
  decide +kernel

def kn1 : List (ℕ × ℕ × List W) := s0 :: kn0

theorem hkn1 : ∀ t ∈ kn1, optimized t.1 t.2.1 t.2.2 = false :=
  List.forall_mem_cons.mpr ⟨(optimizedO_eq 7 kn0 hkn0 s0.1 s0.2.1 s0.2.2).symm.trans st0, hkn0⟩

def s1 : ℕ × ℕ × List W :=
  (8, 1, [0x1fff00000000000000007ffffffffffff881c40e207103881c40e207103881c40e207,
   0x3fffffffff8000000000000007003801c00e007003801c00e007003801c,
   0x1fffffffffc000000000000000000000003801c00e007003801c00e007003801c00e0,
   0x3ffe0000007ffc000000fff8000000000fff800000000000000000000000000000000000,
   0xfff8000001fff0000000001fff000040020010008004002001000800400200100,
   0x3ffe0000000000000000000108884442221110888444222111088844422,
   0x3ffe000000212109084842421210908484242121090848,
   0x7ffc000000000424212109084842421210908484242121090])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem st1 : optimizedO 7 kn1 s1.1 s1.2.1 s1.2.2 = false := by
  decide +kernel

def kn2 : List (ℕ × ℕ × List W) := s1 :: kn1

theorem hkn2 : ∀ t ∈ kn2, optimized t.1 t.2.1 t.2.2 = false :=
  List.forall_mem_cons.mpr ⟨(optimizedO_eq 7 kn1 hkn1 s1.1 s1.2.1 s1.2.2).symm.trans st1, hkn1⟩

def s2 : ℕ × ℕ × List W :=
  (8, 1, [0x3ffe0000007ffffffffffff908c846423211908c846423211908c846423,
   0x3fffffffff8000000000000007003801c00e007003801c00e007003801c,
   0x1fffffffffc000000000000000000000003801c00e007003801c00e007003801c00e0,
   0x3ffe0000007ffc000000fff8000000000fff800000000000000000000000000000000000,
   0xfff8000001fff0000000001fff000040020010008004002001000800400200100,
   0x1fff00000000000000000000000000000081440a205102881440a205102881440a205,
   0x3ffe000000212109084842421210908484242121090848,
   0x7ffc000000000424212109084842421210908484242121090])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem st2 : optimizedO 7 kn2 s2.1 s2.2.1 s2.2.2 = false := by
  decide +kernel

def kn3 : List (ℕ × ℕ × List W) := s2 :: kn2

theorem hkn3 : ∀ t ∈ kn3, optimized t.1 t.2.1 t.2.2 = false :=
  List.forall_mem_cons.mpr ⟨(optimizedO_eq 7 kn2 hkn2 s2.1 s2.2.1 s2.2.2).symm.trans st2, hkn2⟩

def s3 : ℕ × ℕ × List W :=
  (8, 0, [0x3ffe0000007ffffffffffff8000000000fff807003801c00e007003801c00e007003801c,
   0x3ffe0000007ffc000000fff8000000000fff800000000000000000000000000000000000,
   0x7ffffffffffff800c006003001800c006003001800c006003,
   0x1fffffffffc000000000000000000000003801c00e007003801c00e007003801c00e0,
   0xfff8000001fff0000000001fff000040020010008004002001000800400200100,
   0x1fff00000000000000000000000000000081440a205102881440a205102881440a205,
   0x3ffe0000000000000000000108884442221110888444222111088844422,
   0x3ffe000000212109084842421210908484242121090848,
   0x7ffc000000000424212109084842421210908484242121090])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem st3 : optimizedO 7 kn3 s3.1 s3.2.1 s3.2.2 = false := by
  decide +kernel

def kn4 : List (ℕ × ℕ × List W) := s3 :: kn3

theorem hkn4 : ∀ t ∈ kn4, optimized t.1 t.2.1 t.2.2 = false :=
  List.forall_mem_cons.mpr ⟨(optimizedO_eq 7 kn3 hkn3 s3.1 s3.2.1 s3.2.2).symm.trans st3, hkn3⟩

def s4 : ℕ × ℕ × List W :=
  (8, 1, [0x1fff0000003fffffffff8000000000000087443a21d10e887443a21d10e887443a21d,
   0x7ffffffffffff800c006003001800c006003001800c006003,
   0x1fffffffffc000000000000000000000003801c00e007003801c00e007003801c00e0,
   0x3ffe0000007ffc000000fff8000000000fff800000000000000000000000000000000000,
   0xfff8000001fff0000000001fff000040020010008004002001000800400200100,
   0x3ffe0000000000000000000108884442221110888444222111088844422,
   0x3ffe000000212109084842421210908484242121090848,
   0x7ffc000000000424212109084842421210908484242121090])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem st4 : optimizedO 7 kn4 s4.1 s4.2.1 s4.2.2 = false := by
  decide +kernel

def kn5 : List (ℕ × ℕ × List W) := s4 :: kn4

theorem hkn5 : ∀ t ∈ kn5, optimized t.1 t.2.1 t.2.2 = false :=
  List.forall_mem_cons.mpr ⟨(optimizedO_eq 7 kn4 hkn4 s4.1 s4.2.1 s4.2.2).symm.trans st4, hkn4⟩

def s5 : ℕ × ℕ × List W :=
  (8, 0, [0x3ffe0000000000000000000000000000000000000000000000000000000,
   0x3fffffffff8000000000000007003801c00e007003801c00e007003801c,
   0x7ffffffffffff800c006003001800c006003001800c006003,
   0x1fffffffffc000000000000000000000003801c00e007003801c00e007003801c00e0,
   0x3ffe0000007ffc000000fff8000000000fff800000000000000000000000000000000000,
   0xfff8000001fff0000000001fff000040020010008004002001000800400200100,
   0x1fff00000000000000000000000000000081440a205102881440a205102881440a205,
   0x3ffe000000212109084842421210908484242121090848,
   0x7ffc000000000424212109084842421210908484242121090])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem st5 : optimizedO 7 kn5 s5.1 s5.2.1 s5.2.2 = false := by
  decide +kernel

def kn6 : List (ℕ × ℕ × List W) := s5 :: kn5

theorem hkn6 : ∀ t ∈ kn6, optimized t.1 t.2.1 t.2.2 = false :=
  List.forall_mem_cons.mpr ⟨(optimizedO_eq 7 kn5 hkn5 s5.1 s5.2.1 s5.2.2).symm.trans st5, hkn5⟩

def s6 : ℕ × ℕ × List W :=
  (8, 1, [0x3fffffffff8003ffe00000021710b885c42e21710b885c42e21710b885c,
   0x7ffffffffffff800c006003001800c006003001800c006003,
   0x1fffffffffc000000000000000000000003801c00e007003801c00e007003801c00e0,
   0x3ffe0000007ffc000000fff8000000000fff800000000000000000000000000000000000,
   0xfff8000001fff0000000001fff000040020010008004002001000800400200100,
   0x1fff00000000000000000000000000000081440a205102881440a205102881440a205,
   0x3ffe0000000000000000000108884442221110888444222111088844422,
   0x7ffc000000000424212109084842421210908484242121090])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem st6 : optimizedO 7 kn6 s6.1 s6.2.1 s6.2.2 = false := by
  decide +kernel

def kn7 : List (ℕ × ℕ × List W) := s6 :: kn6

theorem hkn7 : ∀ t ∈ kn7, optimized t.1 t.2.1 t.2.2 = false :=
  List.forall_mem_cons.mpr ⟨(optimizedO_eq 7 kn6 hkn6 s6.1 s6.2.1 s6.2.2).symm.trans st6, hkn6⟩

def s7 : ℕ × ℕ × List W :=
  (8, 1, [0x3ffffffffffffc000000000427213909c84e427213909c84e427213909c,
   0x7ffffffffffff800c006003001800c006003001800c006003,
   0x1fffffffffc000000000000000000000003801c00e007003801c00e007003801c00e0,
   0x3ffe0000007ffc000000fff8000000000fff800000000000000000000000000000000000,
   0xfff8000001fff0000000001fff000040020010008004002001000800400200100,
   0x1fff00000000000000000000000000000081440a205102881440a205102881440a205,
   0x3ffe0000000000000000000108884442221110888444222111088844422,
   0x3ffe000000212109084842421210908484242121090848])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem st7 : optimizedO 7 kn7 s7.1 s7.2.1 s7.2.2 = false := by
  decide +kernel

def kn8 : List (ℕ × ℕ × List W) := s7 :: kn7

theorem hkn8 : ∀ t ∈ kn8, optimized t.1 t.2.1 t.2.2 = false :=
  List.forall_mem_cons.mpr ⟨(optimizedO_eq 7 kn7 hkn7 s7.1 s7.2.1 s7.2.2).symm.trans st7, hkn7⟩

def s8 : ℕ × ℕ × List W :=
  (8, 0, [0x3ffffffffffffc000000fff8000000000fff83801c00e007003801c00e007003801c00e0,
   0x3ffe0000007ffc000000fff8000000000fff800000000000000000000000000000000000,
   0x7ffffffffffff800c006003001800c006003001800c006003,
   0x3fffffffff8000000000000007003801c00e007003801c00e007003801c,
   0xfff8000001fff0000000001fff000040020010008004002001000800400200100,
   0x1fff00000000000000000000000000000081440a205102881440a205102881440a205,
   0x3ffe0000000000000000000108884442221110888444222111088844422,
   0x3ffe000000212109084842421210908484242121090848,
   0x7ffc000000000424212109084842421210908484242121090])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem st8 : optimizedO 7 kn8 s8.1 s8.2.1 s8.2.2 = false := by
  decide +kernel

def kn9 : List (ℕ × ℕ × List W) := s8 :: kn8

theorem hkn9 : ∀ t ∈ kn9, optimized t.1 t.2.1 t.2.2 = false :=
  List.forall_mem_cons.mpr ⟨(optimizedO_eq 7 kn8 hkn8 s8.1 s8.2.1 s8.2.2).symm.trans st8, hkn8⟩

def s9 : ℕ × ℕ × List W :=
  (8, 0, [0x1fff00000000000000000000000000000000000000000000000000000000000000000,
   0x1fffffffffc000000000000000000000003801c00e007003801c00e007003801c00e0,
   0x7ffffffffffff800c006003001800c006003001800c006003,
   0x3fffffffff8000000000000007003801c00e007003801c00e007003801c,
   0x3ffe0000007ffc000000fff8000000000fff800000000000000000000000000000000000,
   0xfff8000001fff0000000001fff000040020010008004002001000800400200100,
   0x3ffe0000000000000000000108884442221110888444222111088844422,
   0x3ffe000000212109084842421210908484242121090848,
   0x7ffc000000000424212109084842421210908484242121090])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem st9 : optimizedO 7 kn9 s9.1 s9.2.1 s9.2.2 = false := by
  decide +kernel

def kn10 : List (ℕ × ℕ × List W) := s9 :: kn9

theorem hkn10 : ∀ t ∈ kn10, optimized t.1 t.2.1 t.2.2 = false :=
  List.forall_mem_cons.mpr ⟨(optimizedO_eq 7 kn9 hkn9 s9.1 s9.2.1 s9.2.2).symm.trans st9, hkn9⟩

def s10 : ℕ × ℕ × List W :=
  (8, 1, [0x1ffffffffffffe000000000000000000013889c44e227113889c44e227113889c44e2,
   0x7ffffffffffff800c006003001800c006003001800c006003,
   0x3fffffffff8000000000000007003801c00e007003801c00e007003801c,
   0x3ffe0000007ffc000000fff8000000000fff800000000000000000000000000000000000,
   0xfff8000001fff0000000001fff000040020010008004002001000800400200100,
   0x1fff00000000000000000000000000000081440a205102881440a205102881440a205,
   0x3ffe000000212109084842421210908484242121090848,
   0x7ffc000000000424212109084842421210908484242121090])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem st10 : optimizedO 7 kn10 s10.1 s10.2.1 s10.2.2 = false := by
  decide +kernel

def kn11 : List (ℕ × ℕ × List W) := s10 :: kn10

theorem hkn11 : ∀ t ∈ kn11, optimized t.1 t.2.1 t.2.2 = false :=
  List.forall_mem_cons.mpr ⟨(optimizedO_eq 7 kn10 hkn10 s10.1 s10.2.1 s10.2.2).symm.trans st10, hkn10⟩

def s11 : ℕ × ℕ × List W :=
  (8, 1, [0x1fffffffffc0000000000003ffe00000023a11d08e847423a11d08e847423a11d08e8,
   0x7ffffffffffff800c006003001800c006003001800c006003,
   0x3fffffffff8000000000000007003801c00e007003801c00e007003801c,
   0x3ffe0000007ffc000000fff8000000000fff800000000000000000000000000000000000,
   0xfff8000001fff0000000001fff000040020010008004002001000800400200100,
   0x1fff00000000000000000000000000000081440a205102881440a205102881440a205,
   0x3ffe0000000000000000000108884442221110888444222111088844422,
   0x7ffc000000000424212109084842421210908484242121090])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem st11 : optimizedO 7 kn11 s11.1 s11.2.1 s11.2.2 = false := by
  decide +kernel

def kn12 : List (ℕ × ℕ × List W) := s11 :: kn11

theorem hkn12 : ∀ t ∈ kn12, optimized t.1 t.2.1 t.2.2 = false :=
  List.forall_mem_cons.mpr ⟨(optimizedO_eq 7 kn11 hkn11 s11.1 s11.2.1 s11.2.2).symm.trans st11, hkn11⟩

def s12 : ℕ × ℕ × List W :=
  (8, 1, [0x1fffffffffc0000000007ffc00000000043c21e10f087843c21e10f087843c21e10f0,
   0x7ffffffffffff800c006003001800c006003001800c006003,
   0x3fffffffff8000000000000007003801c00e007003801c00e007003801c,
   0x3ffe0000007ffc000000fff8000000000fff800000000000000000000000000000000000,
   0xfff8000001fff0000000001fff000040020010008004002001000800400200100,
   0x1fff00000000000000000000000000000081440a205102881440a205102881440a205,
   0x3ffe0000000000000000000108884442221110888444222111088844422,
   0x3ffe000000212109084842421210908484242121090848])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem st12 : optimizedO 7 kn12 s12.1 s12.2.1 s12.2.2 = false := by
  decide +kernel

def kn13 : List (ℕ × ℕ × List W) := s12 :: kn12

theorem hkn13 : ∀ t ∈ kn13, optimized t.1 t.2.1 t.2.2 = false :=
  List.forall_mem_cons.mpr ⟨(optimizedO_eq 7 kn12 hkn12 s12.1 s12.2.1 s12.2.2).symm.trans st12, hkn12⟩

def s13 : ℕ × ℕ × List W :=
  (7, 0, [0x7fffffe00000063631b18d8c6c63631b18d8c6c63631b18d8,
   0x3ffe000ffffffc001ffffff8000001ffffff840020010008004002001000800400200100,
   0x3ffe0000007ffc000000fff8000000000fff800000000000000000000000000000000000,
   0x7ffffffffffff800c006003001800c006003001800c006003,
   0x3fffffffff8000000000000007003801c00e007003801c00e007003801c,
   0x1fffffffffc000000000000000000000003801c00e007003801c00e007003801c00e0,
   0x1fff00000000000000000000000000000081440a205102881440a205102881440a205,
   0x3ffe0000000000000000000108884442221110888444222111088844422])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem st13 : optimizedO 7 kn13 s13.1 s13.2.1 s13.2.2 = false := by
  decide +kernel

def kn14 : List (ℕ × ℕ × List W) := s13 :: kn13

theorem hkn14 : ∀ t ∈ kn14, optimized t.1 t.2.1 t.2.2 = false :=
  List.forall_mem_cons.mpr ⟨(optimizedO_eq 7 kn13 hkn13 s13.1 s13.2.1 s13.2.2).symm.trans st13, hkn13⟩

def s14 : ℕ × ℕ × List W :=
  (8, 0, [0x3ffe000ffffffc001ffffff8000001ffffff840020010008004002001000800400200100,
   0x3ffe0000007ffc000000fff8000000000fff800000000000000000000000000000000000,
   0x7ffffffffffff800c006003001800c006003001800c006003,
   0x3fffffffff8000000000000007003801c00e007003801c00e007003801c,
   0x1fffffffffc000000000000000000000003801c00e007003801c00e007003801c00e0,
   0x1fff00000000000000000000000000000081440a205102881440a205102881440a205,
   0x3ffe0000000000000000000108884442221110888444222111088844422,
   0x3ffe000000212109084842421210908484242121090848,
   0x7ffc000000000424212109084842421210908484242121090])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem st14 : optimizedO 7 kn14 s14.1 s14.2.1 s14.2.2 = false := by
  decide +kernel

def kn15 : List (ℕ × ℕ × List W) := s14 :: kn14

theorem hkn15 : ∀ t ∈ kn15, optimized t.1 t.2.1 t.2.2 = false :=
  List.forall_mem_cons.mpr ⟨(optimizedO_eq 7 kn14 hkn14 s14.1 s14.2.1 s14.2.2).symm.trans st14, hkn14⟩

def s15 : ℕ × ℕ × List W :=
  (8, 0, [0x3ffffff0007ffc000000fff8000000000fff881440a205102881440a205102881440a205,
   0x3ffe0000007ffc000000fff8000000000fff800000000000000000000000000000000000,
   0x7ffffffffffff800c006003001800c006003001800c006003,
   0x3fffffffff8000000000000007003801c00e007003801c00e007003801c,
   0x1fffffffffc000000000000000000000003801c00e007003801c00e007003801c00e0,
   0xfff8000001fff0000000001fff000040020010008004002001000800400200100,
   0x3ffe0000000000000000000108884442221110888444222111088844422,
   0x3ffe000000212109084842421210908484242121090848,
   0x7ffc000000000424212109084842421210908484242121090])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem st15 : optimizedO 7 kn15 s15.1 s15.2.1 s15.2.2 = false := by
  decide +kernel

def kn16 : List (ℕ × ℕ × List W) := s15 :: kn15

theorem hkn16 : ∀ t ∈ kn16, optimized t.1 t.2.1 t.2.2 = false :=
  List.forall_mem_cons.mpr ⟨(optimizedO_eq 7 kn15 hkn15 s15.1 s15.2.1 s15.2.2).symm.trans st15, hkn15⟩

def s16 : ℕ × ℕ × List W :=
  (8, 0, [0x3ffe0000007fffffe000fff8000000000fff908884442221110888444222111088844422,
   0x3ffe0000007ffc000000fff8000000000fff800000000000000000000000000000000000,
   0x7ffffffffffff800c006003001800c006003001800c006003,
   0x3fffffffff8000000000000007003801c00e007003801c00e007003801c,
   0x1fffffffffc000000000000000000000003801c00e007003801c00e007003801c00e0,
   0xfff8000001fff0000000001fff000040020010008004002001000800400200100,
   0x1fff00000000000000000000000000000081440a205102881440a205102881440a205,
   0x3ffe000000212109084842421210908484242121090848,
   0x7ffc000000000424212109084842421210908484242121090])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem st16 : optimizedO 7 kn16 s16.1 s16.2.1 s16.2.2 = false := by
  decide +kernel

def kn17 : List (ℕ × ℕ × List W) := s16 :: kn16

theorem hkn17 : ∀ t ∈ kn17, optimized t.1 t.2.1 t.2.2 = false :=
  List.forall_mem_cons.mpr ⟨(optimizedO_eq 7 kn16 hkn16 s16.1 s16.2.1 s16.2.2).symm.trans st16, hkn16⟩

def s17 : ℕ × ℕ × List W :=
  (8, 0, [0x3ffe0000007ffc000000fff8003ffe000fffa12109084842421210908484242121090848,
   0x3ffe0000007ffc000000fff8000000000fff800000000000000000000000000000000000,
   0x7ffffffffffff800c006003001800c006003001800c006003,
   0x3fffffffff8000000000000007003801c00e007003801c00e007003801c,
   0x1fffffffffc000000000000000000000003801c00e007003801c00e007003801c00e0,
   0xfff8000001fff0000000001fff000040020010008004002001000800400200100,
   0x1fff00000000000000000000000000000081440a205102881440a205102881440a205,
   0x3ffe0000000000000000000108884442221110888444222111088844422,
   0x7ffc000000000424212109084842421210908484242121090])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem st17 : optimizedO 7 kn17 s17.1 s17.2.1 s17.2.2 = false := by
  decide +kernel

def kn18 : List (ℕ × ℕ × List W) := s17 :: kn17

theorem hkn18 : ∀ t ∈ kn18, optimized t.1 t.2.1 t.2.2 = false :=
  List.forall_mem_cons.mpr ⟨(optimizedO_eq 7 kn17 hkn17 s17.1 s17.2.1 s17.2.2).symm.trans st17, hkn17⟩

def s18 : ℕ × ℕ × List W :=
  (8, 0, [0x3ffe0000007ffc000000ffffffc000000fffc24212109084842421210908484242121090,
   0x3ffe0000007ffc000000fff8000000000fff800000000000000000000000000000000000,
   0x7ffffffffffff800c006003001800c006003001800c006003,
   0x3fffffffff8000000000000007003801c00e007003801c00e007003801c,
   0x1fffffffffc000000000000000000000003801c00e007003801c00e007003801c00e0,
   0xfff8000001fff0000000001fff000040020010008004002001000800400200100,
   0x1fff00000000000000000000000000000081440a205102881440a205102881440a205,
   0x3ffe0000000000000000000108884442221110888444222111088844422,
   0x3ffe000000212109084842421210908484242121090848])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem st18 : optimizedO 7 kn18 s18.1 s18.2.1 s18.2.2 = false := by
  decide +kernel

def kn19 : List (ℕ × ℕ × List W) := s18 :: kn18

theorem hkn19 : ∀ t ∈ kn19, optimized t.1 t.2.1 t.2.2 = false :=
  List.forall_mem_cons.mpr ⟨(optimizedO_eq 7 kn18 hkn18 s18.1 s18.2.1 s18.2.2).symm.trans st18, hkn18⟩

def s19 : ℕ × ℕ × List W :=
  (8, 0, [0x1ffffff8000001fff0000000001fff0000c1460a3051828c1460a3051828c1460a305,
   0xfff8000001fff0000000001fff000040020010008004002001000800400200100,
   0x7ffffffffffff800c006003001800c006003001800c006003,
   0x3fffffffff8000000000000007003801c00e007003801c00e007003801c,
   0x1fffffffffc000000000000000000000003801c00e007003801c00e007003801c00e0,
   0x3ffe0000007ffc000000fff8000000000fff800000000000000000000000000000000000,
   0x3ffe0000000000000000000108884442221110888444222111088844422,
   0x3ffe000000212109084842421210908484242121090848,
   0x7ffc000000000424212109084842421210908484242121090])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem st19 : optimizedO 7 kn19 s19.1 s19.2.1 s19.2.2 = false := by
  decide +kernel

def kn20 : List (ℕ × ℕ × List W) := s19 :: kn19

theorem hkn20 : ∀ t ∈ kn20, optimized t.1 t.2.1 t.2.2 = false :=
  List.forall_mem_cons.mpr ⟨(optimizedO_eq 7 kn19 hkn19 s19.1 s19.2.1 s19.2.2).symm.trans st19, hkn19⟩

def s20 : ℕ × ℕ × List W :=
  (8, 0, [0xfff8003ffffff0000000001fff0001488a445222911488a445222911488a44522,
   0xfff8000001fff0000000001fff000040020010008004002001000800400200100,
   0x7ffffffffffff800c006003001800c006003001800c006003,
   0x3fffffffff8000000000000007003801c00e007003801c00e007003801c,
   0x1fffffffffc000000000000000000000003801c00e007003801c00e007003801c00e0,
   0x3ffe0000007ffc000000fff8000000000fff800000000000000000000000000000000000,
   0x1fff00000000000000000000000000000081440a205102881440a205102881440a205,
   0x3ffe000000212109084842421210908484242121090848,
   0x7ffc000000000424212109084842421210908484242121090])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem st20 : optimizedO 7 kn20 s20.1 s20.2.1 s20.2.2 = false := by
  decide +kernel

def kn21 : List (ℕ × ℕ × List W) := s20 :: kn20

theorem hkn21 : ∀ t ∈ kn21, optimized t.1 t.2.1 t.2.2 = false :=
  List.forall_mem_cons.mpr ⟨(optimizedO_eq 7 kn20 hkn20 s20.1 s20.2.1 s20.2.2).symm.trans st20, hkn20⟩

def s21 : ℕ × ℕ × List W :=
  (7, 0, [0x3ffe000ffffffc001ffffff8000001ffffff840020010008004002001000800400200100,
   0x3ffe0000007ffc000000fff8000000000fff800000000000000000000000000000000000,
   0x7fffffe00000063631b18d8c6c63631b18d8c6c63631b18d8,
   0x7ffffffffffff800c006003001800c006003001800c006003,
   0x3fffffffff8000000000000007003801c00e007003801c00e007003801c,
   0x1fffffffffc000000000000000000000003801c00e007003801c00e007003801c00e0,
   0x1fff00000000000000000000000000000081440a205102881440a205102881440a205,
   0x3ffe0000000000000000000108884442221110888444222111088844422])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem st21 : optimizedO 7 kn21 s21.1 s21.2.1 s21.2.2 = false := by
  decide +kernel

def kn22 : List (ℕ × ℕ × List W) := s21 :: kn21

theorem hkn22 : ∀ t ∈ kn22, optimized t.1 t.2.1 t.2.2 = false :=
  List.forall_mem_cons.mpr ⟨(optimizedO_eq 7 kn21 hkn21 s21.1 s21.2.1 s21.2.2).symm.trans st21, hkn21⟩

def s22 : ℕ × ℕ × List W :=
  (8, 1, [0x7fffffe00000063631b18d8c6c63631b18d8c6c63631b18d8,
   0x7ffffffffffff800c006003001800c006003001800c006003,
   0x3fffffffff8000000000000007003801c00e007003801c00e007003801c,
   0x1fffffffffc000000000000000000000003801c00e007003801c00e007003801c00e0,
   0x3ffe0000007ffc000000fff8000000000fff800000000000000000000000000000000000,
   0xfff8000001fff0000000001fff000040020010008004002001000800400200100,
   0x1fff00000000000000000000000000000081440a205102881440a205102881440a205,
   0x3ffe0000000000000000000108884442221110888444222111088844422])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem st22 : optimizedO 7 kn22 s22.1 s22.2.1 s22.2.2 = false := by
  decide +kernel

def kn23 : List (ℕ × ℕ × List W) := s22 :: kn22

theorem hkn23 : ∀ t ∈ kn23, optimized t.1 t.2.1 t.2.2 = false :=
  List.forall_mem_cons.mpr ⟨(optimizedO_eq 7 kn22 hkn22 s22.1 s22.2.1 s22.2.2).symm.trans st22, hkn22⟩

def s23 : ℕ × ℕ × List W :=
  (9, 1, [0x7ffffffffffff800c006003001800c006003001800c006003,
   0x3fffffffff8000000000000007003801c00e007003801c00e007003801c,
   0x1fffffffffc000000000000000000000003801c00e007003801c00e007003801c00e0,
   0x3ffe0000007ffc000000fff8000000000fff800000000000000000000000000000000000,
   0xfff8000001fff0000000001fff000040020010008004002001000800400200100,
   0x1fff00000000000000000000000000000081440a205102881440a205102881440a205,
   0x3ffe0000000000000000000108884442221110888444222111088844422,
   0x3ffe000000212109084842421210908484242121090848,
   0x7ffc000000000424212109084842421210908484242121090])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem st23 : optimizedO 7 kn23 s23.1 s23.2.1 s23.2.2 = false := by
  decide +kernel

def kn24 : List (ℕ × ℕ × List W) := s23 :: kn23

theorem hkn24 : ∀ t ∈ kn24, optimized t.1 t.2.1 t.2.2 = false :=
  List.forall_mem_cons.mpr ⟨(optimizedO_eq 7 kn23 hkn23 s23.1 s23.2.1 s23.2.2).symm.trans st23, hkn23⟩

def s24 : ℕ × ℕ × List W :=
  (9, 0, [0x7ffffffffffff800c006003001800c006003001800c006003,
   0x3fffffffff8000000000000007003801c00e007003801c00e007003801c,
   0x1fffffffffc000000000000000000000003801c00e007003801c00e007003801c00e0,
   0x3ffe000000000000000000000000000000007c03e01f00f807c03e01f00f807c03e01f00,
   0x3ffe0000007ffc000000fff8000000000fff800000000000000000000000000000000000,
   0xfff8000001fff0000000001fff000040020010008004002001000800400200100,
   0x1fff00000000000000000000000000000081440a205102881440a205102881440a205,
   0x3ffe0000000000000000000108884442221110888444222111088844422,
   0x3ffe000000212109084842421210908484242121090848,
   0x7ffc000000000424212109084842421210908484242121090])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem st24 : optimizedO 7 kn24 s24.1 s24.2.1 s24.2.2 = false := by
  decide +kernel

def kn25 : List (ℕ × ℕ × List W) := s24 :: kn24

theorem hkn25 : ∀ t ∈ kn25, optimized t.1 t.2.1 t.2.2 = false :=
  List.forall_mem_cons.mpr ⟨(optimizedO_eq 7 kn24 hkn24 s24.1 s24.2.1 s24.2.2).symm.trans st24, hkn24⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem all_frontO : inputs.sublists.all
    (fun l => decide (10 < l.length) || !(optimizedO 7 kn25 9 (10 - l.length) l)) = true := by
  decide +kernel

theorem all_front : inputs.sublists.all
    (fun l => decide (10 < l.length) || !(optimized 9 (10 - l.length) l)) = true := by
  have hf : optimizedO 7 kn25 9 = optimized 9 :=
    funext fun e => funext fun l => optimizedO_eq 7 kn25 hkn25 9 e l
  rw [← hf]
  exact all_frontO

theorem no_small (C : Circuit) (hm : Monotone2 C) (hs : C.size ≤ 9)
    (hr : PEqualNP.Represents.Represents A C) : False := by
  obtain ⟨S, hsub, hl⟩ := compress (get_build C hm hr)
  have hl3 : live basicOps goal 9 S := extend_live hs hl
  let l := inputs.filter (fun w => decide (w ∈ S))
  have hlS : l.toFinset = S := by
    ext v
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨List.mem_toFinset.mp (hsub h), h⟩
  have hnd : l.Nodup := inputs_nodup.filter _
  have hcard := live_card hl3
  rw [← hlS, List.toFinset_card_of_nodup hnd] at hcard
  have hsearch := optimized_complete 9 l (10 - l.length) hnd (by omega) (hlS ▸ hl3)
  have hmem : l ∈ inputs.sublists := List.mem_sublists.mpr List.filter_sublist
  have hrow := List.all_eq_true.mp all_front l hmem
  have h4 : decide (10 < l.length) = false := by simp; omega
  rw [h4, hsearch] at hrow
  exact Bool.noConfusion hrow

end PEqualNP.Outside.L_meta_60880_aux

theorem PEqualNP.Outside.L_meta_60880 : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (291571 : ℕ).testBit (6 * u.val + v.val)) 9) := by
  rintro ⟨C, hm, hs, hr⟩
  exact PEqualNP.Outside.L_meta_60880_aux.no_small C hm (Nat.le_trans hs (by decide)) hr
