import Mathlib
import PEqualNP.Defs

-- The signed circuit search is adapted from L_meta_15189.
namespace PEqualNP.Outside.L_meta_85489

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

abbrev W := BitVec 664

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 332 := ((x >>> 332) ^^^ x).setWidth 332
def cuts (ws : List W) : BitVec 332 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 332) ++ (0 : BitVec 332)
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

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 332) (w : W) : Prop :=
  w.getLsbD (332+i.val) ≠ w.getLsbD i.val

set_option maxRecDepth 100000 in
theorem ops_differs (i : Fin 332) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra fail
  have ha : ¬ differs i a := fun h => fail (.inl h)
  have hb : ¬ differs i b := fun h => fail (.inr h)
  apply hd
  unfold differs at ha hb
  have ha' : a.getLsbD (332 + i.val) = a.getLsbD i.val := Classical.byContradiction ha
  have hb' : b.getLsbD (332 + i.val) = b.getLsbD i.val := Classical.byContradiction hb
  have hi : 332+i.val < 664 := by omega
  have hi' : i.val < 664 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha', hb']

set_option maxRecDepth 100000 in
theorem cuts_spec (ws : List W) (i : Fin 332) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

set_option maxRecDepth 100000 in
theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 332)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

set_option maxRecDepth 100000 in
theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  grind

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

set_option maxRecDepth 100000 in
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

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

set_option maxRecDepth 100000 in
theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

set_option maxRecDepth 100000 in
theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

set_option maxRecDepth 100000 in
theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 100000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 664 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 664)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

set_option maxRecDepth 100000 in
theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 664) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

set_option maxRecDepth 100000 in
private theorem read_bit (w : List W) (i : ℕ) (k : Fin 664) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 100000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 664) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change ((0 : BitVec 664))[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

set_option maxRecDepth 100000 in
theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 100000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 100000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact ⟨t, .inr eq.symm, ht⟩
    · exact ⟨t, .inl (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩

def Fk (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (4008241320 * 2 ^ 32 + 4005617792) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)


abbrev State := ℕ × List W

def branches (extra : ℕ) (a b : W) (r : List W) : List State :=
  (ops a b).flatMap fun w =>
    let v := sep w ||| cuts r
    (if v == -1 then [(extra, w :: r)] else []) ++
    (if (extra != 0) && (v ||| sep a == -1) then [(extra-1, w :: a :: r)] else []) ++
    (if (extra != 0) && (v ||| sep b == -1) then [(extra-1, w :: b :: r)] else []) ++
    (if (extra ≥ 2) && (v ||| sep a ||| sep b == -1) then [(extra-2, w :: a :: b :: r)] else [])

theorem any_guard (p : Bool) (x : State) (f : State → Bool) :
    (if p then [x] else []).any f = (p && f x) := by cases p <;> simp

theorem branch_eq (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) :
    dispatch extra next a b r = (branches extra a b r).any (fun x => next x.1 x.2) := by
  unfold dispatch branches
  rw [List.any_flatMap]
  dsimp only
  apply congrArg (List.any (ops a b))
  funext w
  simp only [List.any_append, any_guard]
  generalize (extra != 0) = b₁
  cases b₁ <;> simp [Bool.or_assoc, Bool.and_assoc]

def children (extra : ℕ) (ws : List W) : List State :=
  (pairs ws).flatMap fun (a,b,r) => branches extra a b r


-- A circuit without spare wire uses can only combine disjoint subcircuits.

theorem tightPotential {α : Type} [DecidableEq α] {ops : α → α → Finset α}
    (wt : α → ℕ) (sub : ∀ a b z, z ∈ ops a b → wt z ≤ wt a + wt b)
    {g : α} {k : ℕ} {s : Finset α} (run : live ops g k s) (tight : s.card = k+1) :
    wt g ≤ ∑ v ∈ s, wt v := by
  induction k generalizing s with
  | zero => change s = {g} at run; simp [run]
  | succ k ih =>
    rcases run with skip | ⟨a,ha,b,hb,ne,z,op,fresh,r,rfl,tail⟩
    · have sz := live_card skip; omega
    · have nz : z ∉ r := fun h => fresh (by simp [h])
      have card := live_card tail
      rw [Finset.card_insert_of_notMem nz] at card
      have h1 := Finset.card_insert_le a (insert b r)
      have h2 := Finset.card_insert_le b r
      have na : a ∉ insert b r := by
        intro h
        rw [Finset.insert_eq_of_mem h] at tight
        omega
      have nb : b ∉ r := by
        intro h
        rw [Finset.insert_eq_of_mem h] at tight
        have := Finset.card_insert_le a r
        omega
      have recur := ih tail (by rw [Finset.card_insert_of_notMem nz]; omega)
      rw [Finset.sum_insert nz] at recur
      rw [Finset.sum_insert na, Finset.sum_insert nb]
      have := sub a b z op
      omega

-- The six observations form two triples. A wire constant on each triple has weight zero.
-- A wire insensitive to either selected change has weight at most one.
def fewA (v : Fin 6 → Bool) := (v 0 == v 2) && (v 3 == v 5)
def fewB (v : Fin 6 → Bool) := (v 0 == v 1) && (v 3 == v 4)
def weight6 (b : Fin 6 → Bool) : ℕ :=
  if fewA b && fewB b then 0
  else if fewA b || fewB b then 1
  else if (b 0 == b 4) && (b 0 == b 5) && (b 1 == b 2) && (b 1 == b 3) && (b 0 != b 1)
    then 3 else 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem weight6Law : ∀ a b : Fin 6 → Bool,
    weight6 (fun j => a j && b j) ≤ weight6 a + weight6 b ∧
    weight6 (fun j => a j || b j) ≤ weight6 a + weight6 b ∧
    weight6 (fun j => a j && !b j) ≤ weight6 a + weight6 b ∧
    weight6 (fun j => b j && !a j) ≤ weight6 a + weight6 b := by decide +kernel

def weightAt (q : Fin 6 → Fin 664) (a : W) := weight6 (fun i => a[(q i).val])

theorem weightAtLaw (q : Fin 6 → Fin 664) (a b z : W) (h : z ∈ basicOps a b) :
    weightAt q z ≤ weightAt q a + weightAt q b := by
  have hw := weight6Law (fun i => a[(q i).val]) (fun i => b[(q i).val])
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · simpa [weightAt] using hw.1
  · simpa [weightAt] using hw.2.1
  · simpa [weightAt] using hw.2.2.1
  · simpa [weightAt] using hw.2.2.2


abbrev Lane := BitVec 25

def coords (i : Fin 25) : Fin 6 → Fin 664 :=
  ![⟨i,by omega⟩,⟨357+i,by omega⟩,⟨382+i,by omega⟩,
    ⟨332+i,by omega⟩,⟨25+i,by omega⟩,⟨50+i,by omega⟩]

def stripe (v : W) (n : ℕ) : Lane := (v >>> n).setWidth 25

def planeA (v : W) : Lane :=
  ~~~((stripe v 0 ^^^ stripe v 382) ||| (stripe v 332 ^^^ stripe v 50))

def planeB (v : W) : Lane :=
  ~~~((stripe v 0 ^^^ stripe v 357) ||| (stripe v 332 ^^^ stripe v 25))

theorem nXor (a b : Bool) : (!(a ^^ b)) = (a == b) := by cases a <;> cases b <;> rfl

theorem aPlane (i : Fin 25) (v : W) : (planeA v).getLsbD i =
    fewA (fun j => v[(coords i j).val]) := by
  simp (disch := omega) [planeA,stripe,fewA,coords,BitVec.getLsbD_eq_getElem,i.isLt]
  exact congrArg₂ (fun x y : Bool => x && y) (nXor ..) (nXor ..)
theorem bPlane (i : Fin 25) (v : W) : (planeB v).getLsbD i =
    fewB (fun j => v[(coords i j).val]) := by
  simp (disch := omega) [planeB,stripe,fewB,coords,BitVec.getLsbD_eq_getElem,i.isLt]
  exact congrArg₂ (fun x y : Bool => x && y) (nXor ..) (nXor ..)

-- Each bit position carries an independent six-row test. The three masks track sums at most zero, one and two.
def counts : List W → Lane × Lane × Lane
  | [] => (-1,-1,-1)
  | a :: ws =>
    let (z,u,t) := counts ws
    let A := planeA a
    let B := planeB a
    let none := A &&& B
    let one := A ||| B
    (z &&& none,(u &&& none) ||| (z &&& one),(t &&& none) ||| (u &&& one))

theorem counts_ok (i : Fin 25) (ws : List W) :
    let c := counts ws
    let s := (ws.map (weightAt (coords i))).sum
    (c.1.getLsbD i = true → s ≤ 0) ∧
    (c.2.1.getLsbD i = true → s ≤ 1) ∧
    (c.2.2.getLsbD i = true → s ≤ 2) := by
  induction ws with
  | nil => simp
  | cons a ws ih =>
    dsimp only at ih ⊢
    have hz (h : (planeA a &&& planeB a).getLsbD i = true) : weightAt (coords i) a = 0 := by
      simp only [BitVec.getLsbD_and,aPlane,bPlane] at h
      simp [weightAt,weight6,h]
    have hu (h : (planeA a ||| planeB a).getLsbD i = true) : weightAt (coords i) a ≤ 1 := by
      simp only [BitVec.getLsbD_or,aPlane,bPlane] at h
      unfold weightAt weight6
      split <;> simp [h]
    simp only [counts,List.map_cons,List.sum_cons]
    constructor
    · intro h
      rw [BitVec.getLsbD_and, Bool.and_eq_true] at h
      obtain ⟨r,s⟩ := h
      have := ih.1 r
      have := hz s
      omega
    constructor
    · intro h
      rw [BitVec.getLsbD_or,Bool.or_eq_true] at h
      rcases h with h|h <;> rw [BitVec.getLsbD_and, Bool.and_eq_true] at h
      · obtain ⟨r,s⟩ := h; have := ih.2.1 r; have := hz s; omega
      · obtain ⟨r,s⟩ := h; have := ih.1 r; have := hu s; omega
    · intro h
      rw [BitVec.getLsbD_or,Bool.or_eq_true] at h
      rcases h with h|h <;> rw [BitVec.getLsbD_and, Bool.and_eq_true] at h
      · obtain ⟨r,s⟩ := h; have := ih.2.2 r; have := hz s; omega
      · obtain ⟨r,s⟩ := h; have := ih.2.1 r; have := hu s; omega

set_option maxRecDepth 100000 in
theorem goal_three (g : W) (hg : g = goal ∨ g = ~~~goal) (i : Fin 25) :
    weightAt (coords i) g = 3 := by
  have all : ∀ j : Fin 25, weightAt (coords j) goal = 3 ∧
      weightAt (coords j) (~~~goal) = 3 := by decide +kernel
  rcases hg with rfl|rfl
  · exact (all i).1
  · exact (all i).2

theorem clear_if_live {g : W} (hg : g = goal ∨ g = ~~~goal) {k e : ℕ} {ws : List W}
    (hn : ws.Nodup) (room : e+ws.length = k+1) (h : live basicOps g k ws.toFinset) :
    (e == 0 && (counts ws).2.2 != 0) = false := by
  by_cases he : e = 0
  · subst e
    suffices hz : (counts ws).2.2 = 0 by simp [hz]
    apply BitVec.eq_of_getElem_eq
    intro j hj
    let i : Fin 25 := ⟨j,hj⟩
    have small := (counts_ok i ws).2.2
    have card : ws.toFinset.card = k+1 := by rw [List.toFinset_card_of_nodup hn]; omega
    have lb := tightPotential (weightAt (coords i)) (weightAtLaw (coords i)) h card
    rw [goal_three g hg i, List.sum_toFinset _ hn] at lb
    change 3 ≤ (ws.map (weightAt (coords i))).sum at lb
    have zero : (counts ws).2.2.getLsbD i = false := by
      cases hbit : (counts ws).2.2.getLsbD i with
      | false => rfl
      | true => have := small hbit; omega
    simpa [i,BitVec.getLsbD_eq_getElem,hj] using zero
  · simp [he]


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def fast : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => if extra == 0 && (counts ws).2.2 != 0 then false else (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (fast k) a b r)


set_option maxRecDepth 100000 in
theorem fast_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    fast n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [fast, singleton_list hn h]
  | succ k ih =>
    have guard := clear_if_live hg hn room h
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rw [fast, if_neg (by rw [guard]; decide)]
      rcases hg with rfl | rfl <;> simp [singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (fast k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (fast k) hop hk (by omega) (by omega) (cuts_full hg hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [fast, guard, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def fastSearch (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && fast n (n+1-ws.length) ws

set_option maxRecDepth 100000 in
theorem fastSearch_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : fastSearch n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', fast_complete hg n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

theorem boundFromFast {budget : ℕ} (inputs : List W) (width : inputs.length = 6)
    (nd : inputs.Nodup) (reject : fastSearch budget inputs = false)
    (sample : ∀ k : Fin 664, Fk (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = Fk x) :
    budget < binaryCost gs := by
  by_contra hnot
  have low : binaryCost gs ≤ budget := Nat.le_of_not_lt hnot
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 664) :
      (gs.foldl step (inputs.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 6) : Bool := bit k (inputs.getD i.val 0)
    have same : List.ofFn x = inputs.map (bit k) := by
      apply List.ext_getElem
      · simp [width]
      · intro i hi hj
        have hlt : i < inputs.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs, o⟩ (inputs.map (bit k)) = bit k (~~~goal)
    rw [← same, he]
    exact sample k
  obtain ⟨t, ht, run⟩ := compile gs o hg inputs inputs.toFinset init evaluate
  have lift {a c : ℕ} (h : a ≤ c) (hr : build basicOps t a inputs.toFinset) :
      build basicOps t c inputs.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact Bool.noConfusion (reject.symm.trans (fastSearch_complete ht budget inputs nd (lift low run)))



open PEqualNP.CircuitLowerBounds
theorem fast_layer (k e : ℕ) (ws : List W) :
    fast (k+1) e ws = (if e == 0 && (counts ws).2.2 != 0 then false else
    ((ws == [goal] || ws == [~~~goal]) || (children e ws).any (fun x => fast k x.1 x.2))) := by
  rw [fast]
  split
  · rfl
  · simp only [children,List.any_flatMap]
    apply congrArg (fun z => (ws == [goal] || ws == [~~~goal]) || z)
    apply congrArg (List.any (pairs ws))
    funext ⟨a,b,r⟩
    exact branch_eq ..


def col0 : W := ((((((((((3298534899712*2^60+317758860464160)*2^60+30992484157476)*2^60+5075622716514308)*2^60+27584564899872768)*2^60+4506075676049152)*2^60+277076934393600)*2^60+562941365583856)*2^60+140187732557760)*2^60+17873661054667824)*2^60+648582379792773248)

def col1 : W := ((((((((((2980776202387458*2^60+491847835145843050)*2^60+408241451870902308)*2^60+232897189365948502)*2^60+786648087857595992)*2^60+881825095184547584)*2^60+288225982400167680)*2^60+288230376151711728)*2^60+72057044416331712)*2^60+17873729740590911)*2^60+1080999970635592447)

def col2 : W := ((((((((((792680997027400368*2^60+10602774237731489)*2^60+6084906459556662)*2^60+581541977077265668)*2^60+104501499432032288)*2^60+131451562894589951)*2^60+864972599141072895)*2^60+865254069820719103)*2^60+1081004647923073023)*2^60+1152921435920923888)*2^60+720503913764027776)

def col3 : W := (((((((((((13*2^60+420383428010685276)*2^60+810668606527376597)*2^60+702843898886094976)*2^60+45090624402474680)*2^60+980743188326653326)*2^60+264604345139200)*2^60+281474972524543)*2^60+1152359654162956543)*2^60+1152780767118508031)*2^60+1152921504606826556)*2^60+260757872587239280)

def col4 : W := (((((((((((14*2^60+497451828645994504)*2^60+32924092915718)*2^60+1698326407050695)*2^60+415316345379813615)*2^60+9063480544043143)*2^60+1089323041931919359)*2^60+1152640029630144511)*2^60+1152920405095219455)*2^60+1152921504606830592)*2^60+18014398475945923)*2^60+503204257081442367)

def col5 : W := (((((((((((15*2^60+646815141566807151)*2^60+268457309330472984)*2^60+78831614574429944)*2^60+503345668060905520)*2^60+54043472579125729)*2^60+198477314990800895)*2^60+1152921504606838784)*2^60+255)*2^60+1152921504606846975)*2^60+1134907106097378267)*2^60+893263880167296783)

def col6 : W := (((((((((((15*2^60+1116467189064351631)*2^60+882176654340722463)*2^60+1017778365907601152)*2^60+504403398784123072)*2^60+72058694355026512)*2^60+84772453875711999)*2^60+1152921504606846975)*2^60+1152921504606846720)*2^60+0)*2^60+24399)*2^60+606537174347682496)

def state0 : State := (2, [col0, col1, col2, col3, col4, col5, col6])

def col7 : W := ((((((((((795658474694888114*2^60+502132850523110379)*2^60+414295365846301494)*2^60+809363543726699862)*2^60+863565022389755512)*2^60+1008770582403088383)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846975)

def state1 : State := (2, [col7, col1, col2, col3, col4, col5, col6])

def col8 : W := ((((((((((2977477667487746*2^60+491530076285378890)*2^60+408210459386744832)*2^60+227821566649434194)*2^60+759063522957723224)*2^60+877319019508498432)*2^60+287948905465774080)*2^60+287667434786127872)*2^60+71916856683773952)*2^60+68685923087)*2^60+432417590842819199)

def state2 : State := (2, [col8, col1, col2, col3, col4, col5, col6])

def col9 : W := ((((((((((792677698492500656*2^60+10285015377267329)*2^60+6053913975399186)*2^60+576466354360751360)*2^60+76916934532159520)*2^60+126945487218540799)*2^60+864695522206679295)*2^60+864691128455135247)*2^60+1080864460190515263)*2^60+1135047774866256064)*2^60+71921533971254528)

def state3 : State := (2, [col9, col1, col2, col3, col4, col5, col6])

def col10 : W := ((((((((((140737488388096*2^60+162129586587435072)*2^60+108086665952100352)*2^60+9042941973626896)*2^60+614754545625990152)*2^60+228700574416896)*2^60+277081220980480)*2^60+287668525707821296)*2^60+71916856549588928)*2^60+17873729740570684)*2^60+216280148846060144)

def state4 : State := (2, [col10, col1, col3, col2, col4, col5, col6])

def col11 : W := (((((((((((13*2^60+423223466724684638)*2^60+1140386855085784575)*2^60+1002998684804896932)*2^60+268944871794796286)*2^60+1152636730558259166)*2^60+881860998955269888)*2^60+288230376151711743)*2^60+1152921504606846975)*2^60+1152920954985250815)*2^60+1152921504606846783)*2^60+1125477694376771583)

def state5 : State := (2, [col11, col1, col3, col2, col4, col5, col6])

def col12 : W := ((((((((((2840038713999362*2^60+329718248558407978)*2^60+300154785918801956)*2^60+223854247392321606)*2^60+171893542231605840)*2^60+881596394610130688)*2^60+287948901179187200)*2^60+561850443890432)*2^60+140187866742784)*2^60+20227)*2^60+864719821789532303)

def state6 : State := (2, [col12, col1, col3, col2, col4, col5, col6])

def col13 : W := (((((((((((13*2^60+420242690522297180)*2^60+648539019939941525)*2^60+594757232933994624)*2^60+36047682428847784)*2^60+365988642700663174)*2^60+35903770722304)*2^60+4393751544063)*2^60+864691128455135247)*2^60+1080863910568919103)*2^60+1135047774866255872)*2^60+44477723741179136)

def state7 : State := (2, [col13, col1, col3, col2, col4, col5, col6])

def col14 : W := ((((((((((568447546163200*2^60+5497697116162)*2^60+571814766989316)*2^60+72902018989039686)*2^60+9059975850622976)*2^60+872586723610066688)*2^60+287948901175009024)*2^60+288229276640084208)*2^60+72057044416315392)*2^60+17873729707067139)*2^60+432408898096398399)

def state8 : State := (2, [col14, col1, col4, col2, col3, col5, col6])

def col15 : W := (((((((((((14*2^60+499864157302218762)*2^60+491875261541642606)*2^60+409367963510963687)*2^60+575311515756722431)*2^60+786651592551016159)*2^60+1098561413506400255)*2^60+1152917110855303167)*2^60+1152921504606846975)*2^60+1152921504606846912)*2^60+18014398509469695)*2^60+1151795329620636415)

def state9 : State := (2, [col15, col1, col4, col2, col3, col5, col6])

def col16 : W := ((((((((((2412328656224258*2^60+491842337448726888)*2^60+407669637103912992)*2^60+159995170376908816)*2^60+777588112006973016)*2^60+9238371574480896)*2^60+277081225158656)*2^60+1099511627520)*2^60+16320)*2^60+33523772)*2^60+648591072539194048)

def state10 : State := (2, [col16, col1, col4, col2, col3, col5, col6])

def col17 : W := (((((((((((14*2^60+496883381099831304)*2^60+27426395799556)*2^60+1126511640061379)*2^60+342414326390773929)*2^60+3504693420167)*2^60+216736318321852671)*2^60+864691128455135487)*2^60+864691128455135247)*2^60+1080864460190515200)*2^60+140668768878784)*2^60+70795358985043968)

def state11 : State := (2, [col17, col1, col4, col2, col3, col5, col6])

def col18 : W := ((((((((((2412328647835650*2^60+184999428443078664)*2^60+74327398375653408)*2^60+159923976997437456)*2^60+54043472579002432)*2^60+2201179127552)*2^60+288225982400159744)*2^60+240)*2^60+72057044416331712)*2^60+795)*2^60+864693894951010831)

def state12 : State := (2, [col18, col1, col5, col2, col3, col4, col6])

def col19 : W := (((((((((((15*2^60+647383589121358959)*2^60+575305716033237370)*2^60+412745668069678844)*2^60+576318880429416566)*2^60+786648087857719289)*2^60+1080300208996220927)*2^60+1152921504606846720)*2^60+288230376151711743)*2^60+1152921504606846975)*2^60+1152780835837968383)*2^60+1109569955851878399)

def state13 : State := (2, [col19, col1, col5, col2, col3, col4, col6])

def col20 : W := ((((((((((568447554551808*2^60+306848406702764386)*2^60+333914053495248900)*2^60+72973212368511046)*2^60+732604615278593560)*2^60+881822894005420032)*2^60+7936)*2^60+288230376151711488)*2^60+0)*2^60+17873729740590116)*2^60+216306075684581616)

def state14 : State := (2, [col20, col1, col5, col2, col3, col4, col6])

def col21 : W := (((((((((((15*2^60+644402812918971501)*2^60+83457880887394320)*2^60+4504216198776536)*2^60+343421691063468064)*2^60+123297)*2^60+198475113811673343)*2^60+864695522206679040)*2^60+15)*2^60+1080864460190515263)*2^60+1134907106097377472)*2^60+28569985216285952)

def state15 : State := (2, [col21, col1, col5, col2, col3, col4, col6])

def col22 : W := ((((((((((2836740175953922*2^60+293301323930599690)*2^60+291115494662995968)*2^60+216172782113783872)*2^60+268567120)*2^60+12398095270674176)*2^60+288225982400167680)*2^60+288230376151711488)*2^60+0)*2^60+20239)*2^60+576559814382981824)

def state16 : State := (3, [col22, col1, col2, col3, col4, col5])

def state17 : State := (2, [col22, col1, col6, col2, col3, col4, col5])

def col23 : W := (((((((((((15*2^60+1116611225090785167)*2^60+1080723165555965823)*2^60+1134904323115507492)*2^60+521127806036287702)*2^60+858706781944055384)*2^60+954199453789585407)*2^60+1152921504606846975)*2^60+1152921504606846960)*2^60+72057044416331712)*2^60+17873729740595071)*2^60+1110977330600293119)

def state18 : State := (2, [col23, col1, col6, col2, col3, col4, col5])

def col24 : W := ((((((((((144036026433536*2^60+198546511215243360)*2^60+117125957207906340)*2^60+16724407252164630)*2^60+786648087589028872)*2^60+869426999913873408)*2^60+0)*2^60+240)*2^60+72057044416331712)*2^60+17873729740570672)*2^60+504440156252610623)

def state19 : State := (3, [col24, col1, col2, col3, col4, col5])

def state20 : State := (2, [col24, col1, col6, col2, col3, col4, col5])

def col25 : W := (((((((((((15*2^60+1113630448888397709)*2^60+588875330410122773)*2^60+726662871244605184)*2^60+288230616670339200)*2^60+72058694086459392)*2^60+72374358605037823)*2^60+864695522206679295)*2^60+864691128455135232)*2^60+0)*2^60+4160)*2^60+29977359964700672)

def state21 : State := (2, [col25, col1, col6, col2, col3, col4, col5])

def col26 : W := ((((((((((72057594037994000*2^60+2234456737921)*2^60+281475245146112)*2^60+1134141965312)*2^60+76632160483678208)*2^60+171790303232)*2^60+281470681751551)*2^60+864692219376828671)*2^60+1080863910568935423)*2^60+1152921435920904240)*2^60+116570657896197376)

def state22 : State := (2, [col26, col2, col3, col1, col4, col5, col6])

def col27 : W := (((((((((((13*2^60+1141006831000091644)*2^60+821269146308370165)*2^60+708647330100505526)*2^60+626631467337775036)*2^60+1008612527275007406)*2^60+131715995449425919)*2^60+864972603431845887)*2^60+1152921504606846975)*2^60+1152921504472645631)*2^60+1152921504606846204)*2^60+864691128455069680)

def state23 : State := (2, [col27, col2, col3, col1, col4, col5, col6])

def col28 : W := ((((((((((720623402989406368*2^60+10600539780993568)*2^60+5803431214410550)*2^60+581540842935300356)*2^60+27869338948354080)*2^60+131451391104286719)*2^60+864691128459321344)*2^60+561850443890432)*2^60+140737354137600)*2^60+19648)*2^60+603933255867830400)

def state24 : State := (2, [col28, col2, col3, col1, col4, col5, col6])

def col29 : W := (((((((((((13*2^60+348325833972691276)*2^60+810666372070638676)*2^60+702562423640948864)*2^60+45089490260509368)*2^60+904111027842975118)*2^60+264432554835968)*2^60+4290772992)*2^60+287667434786127872)*2^60+71916856549572608)*2^60+68685922316)*2^60+144187214691041904)

def state25 : State := (2, [col29, col2, col3, col1, col4, col5, col6])

def col30 : W := ((((((((((144125119113986048*2^60+10035192184832)*2^60+1134765256237318)*2^60+562949978730500)*2^60+9010497789624320)*2^60+77124182265069567)*2^60+864691128455143423)*2^60+865252978896929023)*2^60+1081004647923056640)*2^60+18014329790022848)*2^60+70857034983849984)

def state26 : State := (2, [col30, col2, col4, col1, col3, col5, col6])

def col31 : W := (((((((((((14*2^60+1146007706559408824)*2^60+10625663138462375)*2^60+6648467610370039)*2^60+996295372478348783)*2^60+104554482186451111)*2^60+1143650422561439743)*2^60+1152921500316073983)*2^60+1152921496019009535)*2^60+1152921504606846975)*2^60+1152921504606846963)*2^60+1152851135861620159)

def state27 : State := (2, [col31, col2, col4, col1, col3, col5, col6])

def col32 : W := ((((((((((648555877913414320*2^60+10592739045546657)*2^60+4950141203319344)*2^60+580979027098535168)*2^60+95491001642407968)*2^60+54327380629520384)*2^60+281470685929472)*2^60+1090923790080)*2^60+16383)*2^60+1134907106130901040)*2^60+649646878780177792)

def state28 : State := (2, [col32, col2, col4, col1, col3, col5, col6])

def col33 : W := (((((((((((14*2^60+353326709532008456)*2^60+22888900730886)*2^60+563561150813377)*2^60+414753395401083115)*2^60+52982754418823)*2^60+1012198859666849792)*2^60+287948901175001088)*2^60+287667426198290432)*2^60+71916856683773952)*2^60+68685923075)*2^60+432347222097592383)

def state29 : State := (2, [col33, col2, col4, col1, col3, col5, col6])

def col34 : W := ((((((((((576498275285485600*2^60+9429411719806976)*2^60+4521331400049200)*2^60+4516865707606016)*2^60+18014398509498400)*2^60+54326942534500351)*2^60+864972599141064704)*2^60+255)*2^60+1081004647923073023)*2^60+1134907106097377488)*2^60+605032954259705088)

def state30 : State := (2, [col34, col2, col5, col1, col3, col4, col6])

def col35 : W := (((((((((((15*2^60+862997863308721919)*2^60+269630671848397497)*2^60+80395189633937406)*2^60+1080370779430565172)*2^60+140530573501659617)*2^60+275601935350890495)*2^60+1152921504606846975)*2^60+865254069820719103)*2^60+1152921504606846975)*2^60+1152921435920924667)*2^60+1008734839671619471)

def state31 : State := (2, [col35, col2, col5, col1, col3, col4, col6])

def col36 : W := ((((((((((216182721741914768*2^60+1173362517924513)*2^60+1563575059507462)*2^60+577025111369659652)*2^60+86487100922533888)*2^60+77124620360089600)*2^60+8191)*2^60+865254069820718848)*2^60+0)*2^60+18014329823546400)*2^60+115470959504322688)

def state32 : State := (2, [col36, col2, col5, col1, col3, col4, col6])

def col37 : W := (((((((((((15*2^60+70316866281321551)*2^60+259027897610666008)*2^60+74310283174380744)*2^60+498828802353299504)*2^60+36029074069627329)*2^60+144150372456300544)*2^60+287948905465774080)*2^60+0)*2^60+71916856683773952)*2^60+779)*2^60+288230925907591695)

def state33 : State := (2, [col37, col2, col5, col1, col3, col4, col6])

def col38 : W := ((((((((((792677695271275136*2^60+10144274667670017)*2^60+6051711999279872)*2^60+103079411712)*2^60+72058694086426624)*2^60+72339176380465151)*2^60+864972599141072895)*2^60+865254069820718848)*2^60+0)*2^60+23616)*2^60+606466805602455680)

def state34 : State := (2, [col38, col2, col6, col1, col3, col4, col5])

def col39 : W := (((((((((((15*2^60+1116470490820476863)*2^60+882635153910783935)*2^60+1017811560367877942)*2^60+1085945272781977028)*2^60+104501499700632176)*2^60+143884840389836799)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1081004647923073023)*2^60+1152921435920924671)*2^60+720574282509254592)

def state35 : State := (2, [col39, col2, col6, col1, col3, col4, col5])

def col40 : W := ((((((((((3301756125232*2^60+458499570061472)*2^60+33194460276790)*2^60+581541873997853956)*2^60+32442805345605664)*2^60+59112386514124800)*2^60+0)*2^60+255)*2^60+1081004647923073023)*2^60+1152921435920900272)*2^60+114037108161572096)

def state36 : State := (2, [col40, col2, col6, col1, col3, col4, col5])

def col41 : W := (((((((((((15*2^60+323789493793076495)*2^60+872032379673052446)*2^60+1011726653908321280)*2^60+504403295704711360)*2^60+268599888)*2^60+12433277495246848)*2^60+287948905465774080)*2^60+287667434786127872)*2^60+0)*2^60+783)*2^60+70368745226816)

def state37 : State := (2, [col41, col2, col6, col1, col3, col4, col5])

def col42 : W := (((((((((((12*2^60+343681496856403976)*2^60+18421928427524)*2^60+602572587136)*2^60+36028814232699048)*2^60+206158430342)*2^60+554050748416)*2^60+8191)*2^60+1152358554653425919)*2^60+1152780767118491648)*2^60+18014398475927552)*2^60+187503579072872496)

def state38 : State := (2, [col42, col3, col4, col1, col2, col5, col6])

def col43 : W := (((((((((((15*2^60+574153759800275804)*2^60+810683108691864791)*2^60+704541622720558535)*2^60+424378155549589247)*2^60+989806462712266127)*2^60+1089587092226310143)*2^60+1152921504602660863)*2^60+1152921504604750079)*2^60+1152921504606846975)*2^60+1152921504606844927)*2^60+576458550595809151)

def state39 : State := (2, [col43, col3, col4, col1, col2, col5, col6])

def col44 : W := (((((((((((1*2^60+76701931154281300)*2^60+810650184598949073)*2^60+702843296313507840)*2^60+9061810169775632)*2^60+980742982168222984)*2^60+264050294390784)*2^60+281474972516352)*2^60+1099509530624)*2^60+16383)*2^60+1134907106130899004)*2^60+73254293514366784)

def state40 : State := (2, [col44, col3, col4, col1, col2, col5, col6])

def col45 : W := (((((((((((2*2^60+153770331789590528)*2^60+14502164488194)*2^60+1697723834463559)*2^60+379287531147114567)*2^60+9063274385612801)*2^60+1089322487881170943)*2^60+1152640029630136320)*2^60+561850441793536)*2^60+140737488338944)*2^60+18371)*2^60+315700678008569871)

def state41 : State := (2, [col45, col3, col4, col1, col2, col5, col6])

def col46 : W := (((((((((((13*2^60+58969557914136652)*2^60+216173332406468624)*2^60+72058474732716160)*2^60+45088940335595568)*2^60+36028799166448000)*2^60+35188667023360)*2^60+281474972516352)*2^60+255)*2^60+1152780767118508031)*2^60+1134907106097377304)*2^60+1126741921894144)

def state42 : State := (2, [col46, col3, col5, col1, col2, col4, col6])

def col47 : W := (((((((((((15*2^60+1008229011663355775)*2^60+862952583451380957)*2^60+709617038727808760)*2^60+503347352127784632)*2^60+998757861739331055)*2^60+198706730668916735)*2^60+1152921504606846975)*2^60+1152359654162956543)*2^60+1152921504606846975)*2^60+1152921504606827519)*2^60+1152895010832641919)

def state43 : State := (2, [col47, col3, col5, col1, col2, col4, col6])

def col48 : W := ((((((((((361413870096548624*2^60+594495274120907973)*2^60+630785424153378816)*2^60+1684066879112)*2^60+944714389160205326)*2^60+229415678115840)*2^60+8191)*2^60+1152359654162956288)*2^60+0)*2^60+18014398509449252)*2^60+259631130665345136)

def state44 : State := (2, [col48, col3, col5, col1, col2, col4, col6])

def col49 : W := (((((((((((2*2^60+587845583652670499)*2^60+52283976924004360)*2^60+6773139841713784)*2^60+458256727725309952)*2^60+18014673412677729)*2^60+198442126323777535)*2^60+1152640029634322432)*2^60+0)*2^60+140737488338944)*2^60+963)*2^60+892137138245402639)

def state45 : State := (2, [col49, col3, col5, col1, col2, col4, col6])

def col50 : W := (((((((((((13*2^60+383932418526622476)*2^60+576481420524915733)*2^60+576742261774090240)*2^60+171799019648)*2^60+72057594037927936)*2^60+35188667023360)*2^60+281474972524543)*2^60+1152359654162956288)*2^60+0)*2^60+4108)*2^60+2885393457349184)

def state46 : State := (2, [col50, col3, col6, col1, col2, col4, col5])

def col51 : W := (((((((((((15*2^60+1152918198548414431)*2^60+1116363840343183327)*2^60+1143880003019605888)*2^60+549493851387578104)*2^60+980744288643751902)*2^60+85001869553827839)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152780767118508031)*2^60+1152921504606846847)*2^60+864409653477572592)

def state47 : State := (2, [col51, col3, col6, col1, col2, col4, col5])

def col52 : W := ((((((((((36451009484062800*2^60+234187186002460864)*2^60+126101637112004736)*2^60+45090452603455032)*2^60+908685594288725390)*2^60+229415678115840)*2^60+0)*2^60+255)*2^60+1152780767118508031)*2^60+1152921504606822448)*2^60+257872479129890096)

def state48 : State := (2, [col52, col3, col6, col1, col2, col4, col5])

def col53 : W := (((((((((((2*2^60+732534770537729155)*2^60+305695233815806730)*2^60+441036104133510912)*2^60+504403226985103424)*2^60+1100317098576)*2^60+84737265208688639)*2^60+1152640029634322432)*2^60+561850443890432)*2^60+0)*2^60+20291)*2^60+603651780890333312)

def state49 : State := (2, [col53, col3, col6, col1, col2, col4, col5])

def col54 : W := (((((((((((14*2^60+63403068242272264)*2^60+550292684800)*2^60+610120500416)*2^60+342273588860059680)*2^60+106625)*2^60+144115192370823167)*2^60+1152640029630136320)*2^60+255)*2^60+1152921504606830592)*2^60+963)*2^60+315674736137666575)

def state50 : State := (2, [col54, col4, col5, col1, col2, col3, col6])

def col55 : W := (((((((((((15*2^60+1080863901970529391)*2^60+268489683130703902)*2^60+80529330860980223)*2^60+576388424580659455)*2^60+63106953123062247)*2^60+1143685164551897087)*2^60+1152921504606846975)*2^60+1152920405095219455)*2^60+1152921504606846975)*2^60+1152921504573323227)*2^60+1080793401111072575)

def state51 : State := (2, [col55, col4, col5, col1, col2, col3, col6])

def col56 : W := ((((((((((434048760403722240*2^60+32373800230918)*2^60+1697716286550279)*2^60+73042756519753935)*2^60+9063480543936518)*2^60+945207849561096192)*2^60+8191)*2^60+1152920405095219200)*2^60+0)*2^60+18014398475944960)*2^60+187529520943775792)

def state52 : State := (2, [col56, col4, col5, col1, col2, col3, col6])

def col57 : W := (((((((((((1*2^60+583412073324534887)*2^60+268456759037788184)*2^60+78831004453929528)*2^60+161072079200845840)*2^60+54043472579019104)*2^60+54362122619977728)*2^60+281474976702464)*2^60+0)*2^60+16383)*2^60+1134907106097377304)*2^60+577589144029630208)

def state53 : State := (2, [col57, col4, col5, col1, col2, col3, col6])

def col58 : W := (((((((((((14*2^60+461140451764740104)*2^60+31818126196742)*2^60+1688884354221312)*2^60+360287970190033088)*2^60+1099511660544)*2^60+75448526552694783)*2^60+1152640029630144511)*2^60+1152920405095219200)*2^60+0)*2^60+18243)*2^60+30003576646402048)

def state54 : State := (2, [col58, col4, col6, col1, col2, col3, col5])

def col59 : W := (((((((((((15*2^60+1152778565945606031)*2^60+882177760307441439)*2^60+1017787807960430535)*2^60+559431773973903599)*2^60+81121075387409111)*2^60+1098646969254936575)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606830592)*2^60+18014398475952079)*2^60+1079737854782722815)

def state55 : State := (2, [col59, col4, col6, col1, col2, col3, col5])

def col60 : W := ((((((((((36311376881254400*2^60+1105966718976)*2^60+9442052829383)*2^60+55028375189780527)*2^60+9062381032382599)*2^60+1013874515379224576)*2^60+0)*2^60+255)*2^60+1152921504606830592)*2^60+18014398475927680)*2^60+473200680435040319)

def state56 : State := (2, [col60, col4, col6, col1, col2, col3, col5])

def col61 : W := (((((((((((1*2^60+655326737299611527)*2^60+882144836214525721)*2^60+1016089481553379840)*2^60+144115428594089984)*2^60+72057594843365968)*2^60+9323927323017216)*2^60+281474976702464)*2^60+1099511627520)*2^60+0)*2^60+6156)*2^60+576533597701280448)

def state57 : State := (2, [col61, col4, col6, col1, col2, col3, col5])

def col62 : W := (((((((((((15*2^60+610361926610729999)*2^60+15763148988481560)*2^60+6755433935013376)*2^60+432345770385997824)*2^60+32832)*2^60+316732363243519)*2^60+1152921504606838784)*2^60+0)*2^60+0)*2^60+4939)*2^60+603625562061144576)

def state58 : State := (2, [col62, col5, col6, col1, col2, col3, col4])

def col63 : W := (((((((((((15*2^60+1152920404020428783)*2^60+1134870814682713887)*2^60+1089854546547017720)*2^60+575403296459030768)*2^60+126102166934119409)*2^60+282933036503269375)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1134907106097397727)*2^60+896175492453834703)

def state59 : State := (2, [col63, col5, col6, col1, col2, col3, col4])

def col64 : W := ((((((((((36453214956077152*2^60+252694160341991424)*2^60+72076180639416568)*2^60+70999897674907696)*2^60+54043472579092897)*2^60+198160582627557376)*2^60+0)*2^60+255)*2^60+1152921504606846975)*2^60+1134907106097373328)*2^60+289638318106152207)

def state60 : State := (2, [col64, col5, col6, col1, col2, col3, col4])

def col65 : W := ((((((((((506105262453621632*2^60+866413505352240903)*2^60+1011022931972587776)*2^60+72057628398125248)*2^60+72058694354993680)*2^60+84455721512468480)*2^60+8191)*2^60+1152921504606846720)*2^60+0)*2^60+19460)*2^60+2911612286537920)

def state61 : State := (2, [col65, col5, col6, col1, col2, col3, col4])

def checkChild (t : State) := fast 7 t.1 t.2
def rest7 (s : State) (i : ℕ) := ((children s.1 s.2).drop i).any checkChild
def span7 (s : State) (i n : ℕ) := (((children s.1 s.2).drop i).take n).any checkChild

theorem restJoin (s : State) (i n : ℕ) (h : span7 s i n = false)
    (t : rest7 s (i+n) = false) : rest7 s i = false := by
  have split : rest7 s i = (span7 s i n || rest7 s (i+n)) := by
    unfold rest7 span7
    rw [← List.drop_drop, ← List.any_append, List.take_append_drop]
  rw [split,h,t]
  rfl

theorem rootBranch (s : State) (e : (s.1 == 0) = false)
    (no : (s.2 == [goal] || s.2 == [~~~goal]) = false)
    (h : rest7 s 0 = false) : fast 8 s.1 s.2 = false := by
  rw [fast_layer]
  have guard : (s.1 == 0 && (counts s.2).2.2 != 0) = false := by rw [e]; rfl
  simp only [guard,Bool.false_eq_true,↓reduceIte,no,Bool.false_or]
  have fn : checkChild = (fun x => fast 7 x.1 x.2) := rfl
  simpa only [rest7,List.drop_zero,fn] using h




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part0_0 : span7 state0 0 17 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part0_17 : span7 state0 17 23 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part0_40 : span7 state0 40 57 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part0_97 : span7 state0 97 23 = false := by decide +kernel

theorem rejectBranch0 : fast 8 state0.1 state0.2 = false := by
  apply rootBranch state0 rfl (by decide +kernel)
  apply restJoin state0 0 17 part0_0
  apply restJoin state0 17 23 part0_17
  apply restJoin state0 40 57 part0_40
  apply restJoin state0 97 23 part0_97
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part1_0 : span7 state1 0 12 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part1_12 : span7 state1 12 14 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part1_26 : span7 state1 26 12 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part1_38 : span7 state1 38 12 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part1_50 : span7 state1 50 12 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part1_62 : span7 state1 62 30 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part1_92 : span7 state1 92 44 = false := by decide +kernel

theorem rejectBranch1 : fast 8 state1.1 state1.2 = false := by
  apply rootBranch state1 rfl (by decide +kernel)
  apply restJoin state1 0 12 part1_0
  apply restJoin state1 12 14 part1_12
  apply restJoin state1 26 12 part1_26
  apply restJoin state1 38 12 part1_38
  apply restJoin state1 50 12 part1_50
  apply restJoin state1 62 30 part1_62
  apply restJoin state1 92 44 part1_92
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part2_0 : span7 state2 0 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part2_16 : span7 state2 16 22 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part2_38 : span7 state2 38 60 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part2_98 : span7 state2 98 22 = false := by decide +kernel

theorem rejectBranch2 : fast 8 state2.1 state2.2 = false := by
  apply rootBranch state2 rfl (by decide +kernel)
  apply restJoin state2 0 16 part2_0
  apply restJoin state2 16 22 part2_16
  apply restJoin state2 38 60 part2_38
  apply restJoin state2 98 22 part2_98
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part3_0 : span7 state3 0 14 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part3_14 : span7 state3 14 20 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part3_34 : span7 state3 34 20 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part3_54 : span7 state3 54 70 = false := by decide +kernel

theorem rejectBranch3 : fast 8 state3.1 state3.2 = false := by
  apply rootBranch state3 rfl (by decide +kernel)
  apply restJoin state3 0 14 part3_0
  apply restJoin state3 14 20 part3_14
  apply restJoin state3 34 20 part3_34
  apply restJoin state3 54 70 part3_54
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part4_0 : span7 state4 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part4_15 : span7 state4 15 19 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part4_34 : span7 state4 34 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part4_50 : span7 state4 50 76 = false := by decide +kernel

theorem rejectBranch4 : fast 8 state4.1 state4.2 = false := by
  apply rootBranch state4 rfl (by decide +kernel)
  apply restJoin state4 0 15 part4_0
  apply restJoin state4 15 19 part4_15
  apply restJoin state4 34 16 part4_34
  apply restJoin state4 50 76 part4_50
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part5_0 : span7 state5 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part5_15 : span7 state5 15 21 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part5_36 : span7 state5 36 17 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part5_53 : span7 state5 53 71 = false := by decide +kernel

theorem rejectBranch5 : fast 8 state5.1 state5.2 = false := by
  apply rootBranch state5 rfl (by decide +kernel)
  apply restJoin state5 0 15 part5_0
  apply restJoin state5 15 21 part5_15
  apply restJoin state5 36 17 part5_36
  apply restJoin state5 53 71 part5_53
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part6_0 : span7 state6 0 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part6_18 : span7 state6 18 20 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part6_38 : span7 state6 38 42 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part6_80 : span7 state6 80 42 = false := by decide +kernel

theorem rejectBranch6 : fast 8 state6.1 state6.2 = false := by
  apply rootBranch state6 rfl (by decide +kernel)
  apply restJoin state6 0 18 part6_0
  apply restJoin state6 18 20 part6_18
  apply restJoin state6 38 42 part6_38
  apply restJoin state6 80 42 part6_80
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part7_0 : span7 state7 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part7_15 : span7 state7 15 21 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part7_36 : span7 state7 36 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part7_54 : span7 state7 54 70 = false := by decide +kernel

theorem rejectBranch7 : fast 8 state7.1 state7.2 = false := by
  apply rootBranch state7 rfl (by decide +kernel)
  apply restJoin state7 0 15 part7_0
  apply restJoin state7 15 21 part7_15
  apply restJoin state7 36 18 part7_36
  apply restJoin state7 54 70 part7_54
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part8_0 : span7 state8 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part8_15 : span7 state8 15 21 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part8_36 : span7 state8 36 41 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part8_77 : span7 state8 77 45 = false := by decide +kernel

theorem rejectBranch8 : fast 8 state8.1 state8.2 = false := by
  apply rootBranch state8 rfl (by decide +kernel)
  apply restJoin state8 0 15 part8_0
  apply restJoin state8 15 21 part8_15
  apply restJoin state8 36 41 part8_36
  apply restJoin state8 77 45 part8_77
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part9_0 : span7 state9 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part9_15 : span7 state9 15 21 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part9_36 : span7 state9 36 17 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part9_53 : span7 state9 53 71 = false := by decide +kernel

theorem rejectBranch9 : fast 8 state9.1 state9.2 = false := by
  apply rootBranch state9 rfl (by decide +kernel)
  apply restJoin state9 0 15 part9_0
  apply restJoin state9 15 21 part9_15
  apply restJoin state9 36 17 part9_36
  apply restJoin state9 53 71 part9_53
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part10_0 : span7 state10 0 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part10_16 : span7 state10 16 20 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part10_36 : span7 state10 36 14 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part10_50 : span7 state10 50 76 = false := by decide +kernel

theorem rejectBranch10 : fast 8 state10.1 state10.2 = false := by
  apply rootBranch state10 rfl (by decide +kernel)
  apply restJoin state10 0 16 part10_0
  apply restJoin state10 16 20 part10_16
  apply restJoin state10 36 14 part10_36
  apply restJoin state10 50 76 part10_50
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part11_0 : span7 state11 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part11_15 : span7 state11 15 21 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part11_36 : span7 state11 36 19 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part11_55 : span7 state11 55 69 = false := by decide +kernel

theorem rejectBranch11 : fast 8 state11.1 state11.2 = false := by
  apply rootBranch state11 rfl (by decide +kernel)
  apply restJoin state11 0 15 part11_0
  apply restJoin state11 15 21 part11_15
  apply restJoin state11 36 19 part11_36
  apply restJoin state11 55 69 part11_55
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part12_0 : span7 state12 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part12_15 : span7 state12 15 23 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part12_38 : span7 state12 38 42 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part12_80 : span7 state12 80 42 = false := by decide +kernel

theorem rejectBranch12 : fast 8 state12.1 state12.2 = false := by
  apply rootBranch state12 rfl (by decide +kernel)
  apply restJoin state12 0 15 part12_0
  apply restJoin state12 15 23 part12_15
  apply restJoin state12 38 42 part12_38
  apply restJoin state12 80 42 part12_80
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part13_0 : span7 state13 0 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part13_13 : span7 state13 13 19 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part13_32 : span7 state13 32 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part13_50 : span7 state13 50 39 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part13_89 : span7 state13 89 39 = false := by decide +kernel

theorem rejectBranch13 : fast 8 state13.1 state13.2 = false := by
  apply rootBranch state13 rfl (by decide +kernel)
  apply restJoin state13 0 13 part13_0
  apply restJoin state13 13 19 part13_13
  apply restJoin state13 32 18 part13_32
  apply restJoin state13 50 39 part13_50
  apply restJoin state13 89 39 part13_89
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part14_0 : span7 state14 0 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part14_18 : span7 state14 18 20 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part14_38 : span7 state14 38 42 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part14_80 : span7 state14 80 42 = false := by decide +kernel

theorem rejectBranch14 : fast 8 state14.1 state14.2 = false := by
  apply rootBranch state14 rfl (by decide +kernel)
  apply restJoin state14 0 18 part14_0
  apply restJoin state14 18 20 part14_18
  apply restJoin state14 38 42 part14_38
  apply restJoin state14 80 42 part14_80
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part15_0 : span7 state15 0 14 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part15_14 : span7 state15 14 20 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part15_34 : span7 state15 34 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part15_52 : span7 state15 52 42 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part15_94 : span7 state15 94 34 = false := by decide +kernel

theorem rejectBranch15 : fast 8 state15.1 state15.2 = false := by
  apply rootBranch state15 rfl (by decide +kernel)
  apply restJoin state15 0 14 part15_0
  apply restJoin state15 14 20 part15_14
  apply restJoin state15 34 18 part15_34
  apply restJoin state15 52 42 part15_52
  apply restJoin state15 94 34 part15_94
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part16_0 : span7 state16 0 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part16_6 : span7 state16 6 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part16_12 : span7 state16 12 8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part16_20 : span7 state16 20 8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part16_28 : span7 state16 28 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part16_37 : span7 state16 37 8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part16_45 : span7 state16 45 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part16_54 : span7 state16 54 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part16_63 : span7 state16 63 1 = false := by decide +kernel

theorem rejectBranch16 : fast 8 state16.1 state16.2 = false := by
  apply rootBranch state16 rfl (by decide +kernel)
  apply restJoin state16 0 6 part16_0
  apply restJoin state16 6 6 part16_6
  apply restJoin state16 12 8 part16_12
  apply restJoin state16 20 8 part16_20
  apply restJoin state16 28 9 part16_28
  apply restJoin state16 37 8 part16_37
  apply restJoin state16 45 9 part16_45
  apply restJoin state16 54 9 part16_54
  apply restJoin state16 63 1 part16_63
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part17_0 : span7 state17 0 12 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part17_12 : span7 state17 12 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part17_23 : span7 state17 23 20 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part17_43 : span7 state17 43 19 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part17_62 : span7 state17 62 32 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part17_94 : span7 state17 94 35 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part17_129 : span7 state17 129 11 = false := by decide +kernel

theorem rejectBranch17 : fast 8 state17.1 state17.2 = false := by
  apply rootBranch state17 rfl (by decide +kernel)
  apply restJoin state17 0 12 part17_0
  apply restJoin state17 12 11 part17_12
  apply restJoin state17 23 20 part17_23
  apply restJoin state17 43 19 part17_43
  apply restJoin state17 62 32 part17_62
  apply restJoin state17 94 35 part17_94
  apply restJoin state17 129 11 part17_129
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part18_0 : span7 state18 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part18_15 : span7 state18 15 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part18_33 : span7 state18 33 26 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part18_59 : span7 state18 59 60 = false := by decide +kernel

theorem rejectBranch18 : fast 8 state18.1 state18.2 = false := by
  apply rootBranch state18 rfl (by decide +kernel)
  apply restJoin state18 0 15 part18_0
  apply restJoin state18 15 18 part18_15
  apply restJoin state18 33 26 part18_33
  apply restJoin state18 59 60 part18_59
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part19_0 : span7 state19 0 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part19_6 : span7 state19 6 8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part19_14 : span7 state19 14 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part19_23 : span7 state19 23 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part19_32 : span7 state19 32 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part19_41 : span7 state19 41 10 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part19_51 : span7 state19 51 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part19_60 : span7 state19 60 4 = false := by decide +kernel

theorem rejectBranch19 : fast 8 state19.1 state19.2 = false := by
  apply rootBranch state19 rfl (by decide +kernel)
  apply restJoin state19 0 6 part19_0
  apply restJoin state19 6 8 part19_6
  apply restJoin state19 14 9 part19_14
  apply restJoin state19 23 9 part19_23
  apply restJoin state19 32 9 part19_32
  apply restJoin state19 41 10 part19_41
  apply restJoin state19 51 9 part19_51
  apply restJoin state19 60 4 part19_60
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part20_0 : span7 state20 0 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part20_11 : span7 state20 11 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part20_22 : span7 state20 22 19 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part20_41 : span7 state20 41 17 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part20_58 : span7 state20 58 32 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part20_90 : span7 state20 90 20 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part20_110 : span7 state20 110 30 = false := by decide +kernel

theorem rejectBranch20 : fast 8 state20.1 state20.2 = false := by
  apply rootBranch state20 rfl (by decide +kernel)
  apply restJoin state20 0 11 part20_0
  apply restJoin state20 11 11 part20_11
  apply restJoin state20 22 19 part20_22
  apply restJoin state20 41 17 part20_41
  apply restJoin state20 58 32 part20_58
  apply restJoin state20 90 20 part20_90
  apply restJoin state20 110 30 part20_110
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part21_0 : span7 state21 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part21_15 : span7 state21 15 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part21_33 : span7 state21 33 27 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part21_60 : span7 state21 60 59 = false := by decide +kernel

theorem rejectBranch21 : fast 8 state21.1 state21.2 = false := by
  apply rootBranch state21 rfl (by decide +kernel)
  apply restJoin state21 0 15 part21_0
  apply restJoin state21 15 18 part21_15
  apply restJoin state21 33 27 part21_33
  apply restJoin state21 60 59 part21_60
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part22_0 : span7 state22 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part22_15 : span7 state22 15 19 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part22_34 : span7 state22 34 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part22_52 : span7 state22 52 74 = false := by decide +kernel

theorem rejectBranch22 : fast 8 state22.1 state22.2 = false := by
  apply rootBranch state22 rfl (by decide +kernel)
  apply restJoin state22 0 15 part22_0
  apply restJoin state22 15 19 part22_15
  apply restJoin state22 34 18 part22_34
  apply restJoin state22 52 74 part22_52
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part23_0 : span7 state23 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part23_15 : span7 state23 15 21 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part23_36 : span7 state23 36 17 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part23_53 : span7 state23 53 71 = false := by decide +kernel

theorem rejectBranch23 : fast 8 state23.1 state23.2 = false := by
  apply rootBranch state23 rfl (by decide +kernel)
  apply restJoin state23 0 15 part23_0
  apply restJoin state23 15 21 part23_15
  apply restJoin state23 36 17 part23_36
  apply restJoin state23 53 71 part23_53
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part24_0 : span7 state24 0 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part24_18 : span7 state24 18 20 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part24_38 : span7 state24 38 66 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part24_104 : span7 state24 104 18 = false := by decide +kernel

theorem rejectBranch24 : fast 8 state24.1 state24.2 = false := by
  apply rootBranch state24 rfl (by decide +kernel)
  apply restJoin state24 0 18 part24_0
  apply restJoin state24 18 20 part24_18
  apply restJoin state24 38 66 part24_38
  apply restJoin state24 104 18 part24_104
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part25_0 : span7 state25 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part25_15 : span7 state25 15 21 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part25_36 : span7 state25 36 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part25_52 : span7 state25 52 72 = false := by decide +kernel

theorem rejectBranch25 : fast 8 state25.1 state25.2 = false := by
  apply rootBranch state25 rfl (by decide +kernel)
  apply restJoin state25 0 15 part25_0
  apply restJoin state25 15 21 part25_15
  apply restJoin state25 36 16 part25_36
  apply restJoin state25 52 72 part25_52
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part26_0 : span7 state26 0 17 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part26_17 : span7 state26 17 21 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part26_38 : span7 state26 38 66 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part26_104 : span7 state26 104 18 = false := by decide +kernel

theorem rejectBranch26 : fast 8 state26.1 state26.2 = false := by
  apply rootBranch state26 rfl (by decide +kernel)
  apply restJoin state26 0 17 part26_0
  apply restJoin state26 17 21 part26_17
  apply restJoin state26 38 66 part26_38
  apply restJoin state26 104 18 part26_104
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part27_0 : span7 state27 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part27_15 : span7 state27 15 21 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part27_36 : span7 state27 36 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part27_52 : span7 state27 52 72 = false := by decide +kernel

theorem rejectBranch27 : fast 8 state27.1 state27.2 = false := by
  apply rootBranch state27 rfl (by decide +kernel)
  apply restJoin state27 0 15 part27_0
  apply restJoin state27 15 21 part27_15
  apply restJoin state27 36 16 part27_36
  apply restJoin state27 52 72 part27_52
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part28_0 : span7 state28 0 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part28_18 : span7 state28 18 20 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part28_38 : span7 state28 38 69 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part28_107 : span7 state28 107 15 = false := by decide +kernel

theorem rejectBranch28 : fast 8 state28.1 state28.2 = false := by
  apply rootBranch state28 rfl (by decide +kernel)
  apply restJoin state28 0 18 part28_0
  apply restJoin state28 18 20 part28_18
  apply restJoin state28 38 69 part28_38
  apply restJoin state28 107 15 part28_107
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part29_0 : span7 state29 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part29_15 : span7 state29 15 21 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part29_36 : span7 state29 36 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part29_54 : span7 state29 54 70 = false := by decide +kernel

theorem rejectBranch29 : fast 8 state29.1 state29.2 = false := by
  apply rootBranch state29 rfl (by decide +kernel)
  apply restJoin state29 0 15 part29_0
  apply restJoin state29 15 21 part29_15
  apply restJoin state29 36 18 part29_36
  apply restJoin state29 54 70 part29_54
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part30_0 : span7 state30 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part30_15 : span7 state30 15 19 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part30_34 : span7 state30 34 26 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part30_60 : span7 state30 60 66 = false := by decide +kernel

theorem rejectBranch30 : fast 8 state30.1 state30.2 = false := by
  apply rootBranch state30 rfl (by decide +kernel)
  apply restJoin state30 0 15 part30_0
  apply restJoin state30 15 19 part30_15
  apply restJoin state30 34 26 part30_34
  apply restJoin state30 60 66 part30_60
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part31_0 : span7 state31 0 17 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part31_17 : span7 state31 17 21 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part31_38 : span7 state31 38 67 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part31_105 : span7 state31 105 15 = false := by decide +kernel

theorem rejectBranch31 : fast 8 state31.1 state31.2 = false := by
  apply rootBranch state31 rfl (by decide +kernel)
  apply restJoin state31 0 17 part31_0
  apply restJoin state31 17 21 part31_17
  apply restJoin state31 38 67 part31_38
  apply restJoin state31 105 15 part31_105
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_0 : span7 state32 0 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_18 : span7 state32 18 20 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_38 : span7 state32 38 48 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_86 : span7 state32 86 40 = false := by decide +kernel

theorem rejectBranch32 : fast 8 state32.1 state32.2 = false := by
  apply rootBranch state32 rfl (by decide +kernel)
  apply restJoin state32 0 18 part32_0
  apply restJoin state32 18 20 part32_18
  apply restJoin state32 38 48 part32_38
  apply restJoin state32 86 40 part32_86
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part33_0 : span7 state33 0 17 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part33_17 : span7 state33 17 21 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part33_38 : span7 state33 38 67 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part33_105 : span7 state33 105 15 = false := by decide +kernel

theorem rejectBranch33 : fast 8 state33.1 state33.2 = false := by
  apply rootBranch state33 rfl (by decide +kernel)
  apply restJoin state33 0 17 part33_0
  apply restJoin state33 17 21 part33_17
  apply restJoin state33 38 67 part33_38
  apply restJoin state33 105 15 part33_105
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part34_0 : span7 state34 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part34_15 : span7 state34 15 21 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part34_36 : span7 state34 36 46 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part34_82 : span7 state34 82 42 = false := by decide +kernel

theorem rejectBranch34 : fast 8 state34.1 state34.2 = false := by
  apply rootBranch state34 rfl (by decide +kernel)
  apply restJoin state34 0 15 part34_0
  apply restJoin state34 15 21 part34_15
  apply restJoin state34 36 46 part34_36
  apply restJoin state34 82 42 part34_82
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part35_0 : span7 state35 0 17 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part35_17 : span7 state35 17 21 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part35_38 : span7 state35 38 44 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part35_82 : span7 state35 82 40 = false := by decide +kernel

theorem rejectBranch35 : fast 8 state35.1 state35.2 = false := by
  apply rootBranch state35 rfl (by decide +kernel)
  apply restJoin state35 0 17 part35_0
  apply restJoin state35 17 21 part35_17
  apply restJoin state35 38 44 part35_38
  apply restJoin state35 82 40 part35_82
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part36_0 : span7 state36 0 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part36_18 : span7 state36 18 20 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part36_38 : span7 state36 38 46 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part36_84 : span7 state36 84 40 = false := by decide +kernel

theorem rejectBranch36 : fast 8 state36.1 state36.2 = false := by
  apply rootBranch state36 rfl (by decide +kernel)
  apply restJoin state36 0 18 part36_0
  apply restJoin state36 18 20 part36_18
  apply restJoin state36 38 46 part36_38
  apply restJoin state36 84 40 part36_84
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part37_0 : span7 state37 0 17 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part37_17 : span7 state37 17 21 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part37_38 : span7 state37 38 44 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part37_82 : span7 state37 82 40 = false := by decide +kernel

theorem rejectBranch37 : fast 8 state37.1 state37.2 = false := by
  apply rootBranch state37 rfl (by decide +kernel)
  apply restJoin state37 0 17 part37_0
  apply restJoin state37 17 21 part37_17
  apply restJoin state37 38 44 part37_38
  apply restJoin state37 82 40 part37_82
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part38_0 : span7 state38 0 14 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part38_14 : span7 state38 14 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part38_32 : span7 state38 32 14 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part38_46 : span7 state38 46 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part38_59 : span7 state38 59 71 = false := by decide +kernel

theorem rejectBranch38 : fast 8 state38.1 state38.2 = false := by
  apply rootBranch state38 rfl (by decide +kernel)
  apply restJoin state38 0 14 part38_0
  apply restJoin state38 14 18 part38_14
  apply restJoin state38 32 14 part38_32
  apply restJoin state38 46 13 part38_46
  apply restJoin state38 59 71 part38_59
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part39_0 : span7 state39 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part39_15 : span7 state39 15 21 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part39_36 : span7 state39 36 12 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part39_48 : span7 state39 48 60 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part39_108 : span7 state39 108 18 = false := by decide +kernel

theorem rejectBranch39 : fast 8 state39.1 state39.2 = false := by
  apply rootBranch state39 rfl (by decide +kernel)
  apply restJoin state39 0 15 part39_0
  apply restJoin state39 15 21 part39_15
  apply restJoin state39 36 12 part39_36
  apply restJoin state39 48 60 part39_48
  apply restJoin state39 108 18 part39_108
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part40_0 : span7 state40 0 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part40_16 : span7 state40 16 20 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part40_36 : span7 state40 36 35 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part40_71 : span7 state40 71 53 = false := by decide +kernel

theorem rejectBranch40 : fast 8 state40.1 state40.2 = false := by
  apply rootBranch state40 rfl (by decide +kernel)
  apply restJoin state40 0 16 part40_0
  apply restJoin state40 16 20 part40_16
  apply restJoin state40 36 35 part40_36
  apply restJoin state40 71 53 part40_71
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part41_0 : span7 state41 0 17 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part41_17 : span7 state41 17 21 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part41_38 : span7 state41 38 67 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part41_105 : span7 state41 105 15 = false := by decide +kernel

theorem rejectBranch41 : fast 8 state41.1 state41.2 = false := by
  apply rootBranch state41 rfl (by decide +kernel)
  apply restJoin state41 0 17 part41_0
  apply restJoin state41 17 21 part41_17
  apply restJoin state41 38 67 part41_38
  apply restJoin state41 105 15 part41_105
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part42_0 : span7 state42 0 17 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part42_17 : span7 state42 17 21 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part42_38 : span7 state42 38 48 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part42_86 : span7 state42 86 36 = false := by decide +kernel

theorem rejectBranch42 : fast 8 state42.1 state42.2 = false := by
  apply rootBranch state42 rfl (by decide +kernel)
  apply restJoin state42 0 17 part42_0
  apply restJoin state42 17 21 part42_17
  apply restJoin state42 38 48 part42_38
  apply restJoin state42 86 36 part42_86
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part43_0 : span7 state43 0 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part43_13 : span7 state43 13 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part43_31 : span7 state43 31 8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part43_39 : span7 state43 39 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part43_48 : span7 state43 48 37 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part43_85 : span7 state43 85 38 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part43_123 : span7 state43 123 9 = false := by decide +kernel

theorem rejectBranch43 : fast 8 state43.1 state43.2 = false := by
  apply rootBranch state43 rfl (by decide +kernel)
  apply restJoin state43 0 13 part43_0
  apply restJoin state43 13 18 part43_13
  apply restJoin state43 31 8 part43_31
  apply restJoin state43 39 9 part43_39
  apply restJoin state43 48 37 part43_48
  apply restJoin state43 85 38 part43_85
  apply restJoin state43 123 9 part43_123
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part44_0 : span7 state44 0 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part44_16 : span7 state44 16 20 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part44_36 : span7 state44 36 37 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part44_73 : span7 state44 73 51 = false := by decide +kernel

theorem rejectBranch44 : fast 8 state44.1 state44.2 = false := by
  apply rootBranch state44 rfl (by decide +kernel)
  apply restJoin state44 0 16 part44_0
  apply restJoin state44 16 20 part44_16
  apply restJoin state44 36 37 part44_36
  apply restJoin state44 73 51 part44_73
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part45_0 : span7 state45 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part45_15 : span7 state45 15 23 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part45_38 : span7 state45 38 46 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part45_84 : span7 state45 84 42 = false := by decide +kernel

theorem rejectBranch45 : fast 8 state45.1 state45.2 = false := by
  apply rootBranch state45 rfl (by decide +kernel)
  apply restJoin state45 0 15 part45_0
  apply restJoin state45 15 23 part45_15
  apply restJoin state45 38 46 part45_38
  apply restJoin state45 84 42 part45_84
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part46_0 : span7 state46 0 17 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part46_17 : span7 state46 17 21 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part46_38 : span7 state46 38 44 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part46_82 : span7 state46 82 40 = false := by decide +kernel

theorem rejectBranch46 : fast 8 state46.1 state46.2 = false := by
  apply rootBranch state46 rfl (by decide +kernel)
  apply restJoin state46 0 17 part46_0
  apply restJoin state46 17 21 part46_17
  apply restJoin state46 38 44 part46_38
  apply restJoin state46 82 40 part46_82
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part47_0 : span7 state47 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part47_15 : span7 state47 15 21 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part47_36 : span7 state47 36 42 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part47_78 : span7 state47 78 46 = false := by decide +kernel

theorem rejectBranch47 : fast 8 state47.1 state47.2 = false := by
  apply rootBranch state47 rfl (by decide +kernel)
  apply restJoin state47 0 15 part47_0
  apply restJoin state47 15 21 part47_15
  apply restJoin state47 36 42 part47_36
  apply restJoin state47 78 46 part47_78
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part48_0 : span7 state48 0 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part48_18 : span7 state48 18 20 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part48_38 : span7 state48 38 46 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part48_84 : span7 state48 84 38 = false := by decide +kernel

theorem rejectBranch48 : fast 8 state48.1 state48.2 = false := by
  apply rootBranch state48 rfl (by decide +kernel)
  apply restJoin state48 0 18 part48_0
  apply restJoin state48 18 20 part48_18
  apply restJoin state48 38 46 part48_38
  apply restJoin state48 84 38 part48_84
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part49_0 : span7 state49 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part49_15 : span7 state49 15 23 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part49_38 : span7 state49 38 47 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part49_85 : span7 state49 85 39 = false := by decide +kernel

theorem rejectBranch49 : fast 8 state49.1 state49.2 = false := by
  apply rootBranch state49 rfl (by decide +kernel)
  apply restJoin state49 0 15 part49_0
  apply restJoin state49 15 23 part49_15
  apply restJoin state49 38 47 part49_38
  apply restJoin state49 85 39 part49_85
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part50_0 : span7 state50 0 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part50_13 : span7 state50 13 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part50_28 : span7 state50 28 12 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part50_40 : span7 state50 40 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part50_44 : span7 state50 44 12 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part50_56 : span7 state50 56 33 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part50_89 : span7 state50 89 32 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part50_121 : span7 state50 121 15 = false := by decide +kernel

theorem rejectBranch50 : fast 8 state50.1 state50.2 = false := by
  apply rootBranch state50 rfl (by decide +kernel)
  apply restJoin state50 0 13 part50_0
  apply restJoin state50 13 15 part50_13
  apply restJoin state50 28 12 part50_28
  apply restJoin state50 40 4 part50_40
  apply restJoin state50 44 12 part50_44
  apply restJoin state50 56 33 part50_56
  apply restJoin state50 89 32 part50_89
  apply restJoin state50 121 15 part50_121
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part51_0 : span7 state51 0 17 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part51_17 : span7 state51 17 21 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part51_38 : span7 state51 38 51 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part51_89 : span7 state51 89 33 = false := by decide +kernel

theorem rejectBranch51 : fast 8 state51.1 state51.2 = false := by
  apply rootBranch state51 rfl (by decide +kernel)
  apply restJoin state51 0 17 part51_0
  apply restJoin state51 17 21 part51_17
  apply restJoin state51 38 51 part51_38
  apply restJoin state51 89 33 part51_89
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part52_0 : span7 state52 0 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part52_16 : span7 state52 16 20 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part52_36 : span7 state52 36 43 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part52_79 : span7 state52 79 47 = false := by decide +kernel

theorem rejectBranch52 : fast 8 state52.1 state52.2 = false := by
  apply rootBranch state52 rfl (by decide +kernel)
  apply restJoin state52 0 16 part52_0
  apply restJoin state52 16 20 part52_16
  apply restJoin state52 36 43 part52_36
  apply restJoin state52 79 47 part52_79
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part53_0 : span7 state53 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part53_15 : span7 state53 15 19 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part53_34 : span7 state53 34 35 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part53_69 : span7 state53 69 55 = false := by decide +kernel

theorem rejectBranch53 : fast 8 state53.1 state53.2 = false := by
  apply rootBranch state53 rfl (by decide +kernel)
  apply restJoin state53 0 15 part53_0
  apply restJoin state53 15 19 part53_15
  apply restJoin state53 34 35 part53_34
  apply restJoin state53 69 55 part53_69
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part54_0 : span7 state54 0 17 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part54_17 : span7 state54 17 23 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part54_40 : span7 state54 40 80 = false := by decide +kernel

theorem rejectBranch54 : fast 8 state54.1 state54.2 = false := by
  apply rootBranch state54 rfl (by decide +kernel)
  apply restJoin state54 0 17 part54_0
  apply restJoin state54 17 23 part54_17
  apply restJoin state54 40 80 part54_40
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part55_0 : span7 state55 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part55_15 : span7 state55 15 19 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part55_34 : span7 state55 34 31 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part55_65 : span7 state55 65 61 = false := by decide +kernel

theorem rejectBranch55 : fast 8 state55.1 state55.2 = false := by
  apply rootBranch state55 rfl (by decide +kernel)
  apply restJoin state55 0 15 part55_0
  apply restJoin state55 15 19 part55_15
  apply restJoin state55 34 31 part55_34
  apply restJoin state55 65 61 part55_65
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part56_0 : span7 state56 0 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part56_18 : span7 state56 18 20 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part56_38 : span7 state56 38 63 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part56_101 : span7 state56 101 19 = false := by decide +kernel

theorem rejectBranch56 : fast 8 state56.1 state56.2 = false := by
  apply rootBranch state56 rfl (by decide +kernel)
  apply restJoin state56 0 18 part56_0
  apply restJoin state56 18 20 part56_18
  apply restJoin state56 38 63 part56_38
  apply restJoin state56 101 19 part56_101
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part57_0 : span7 state57 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part57_15 : span7 state57 15 21 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part57_36 : span7 state57 36 46 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part57_82 : span7 state57 82 44 = false := by decide +kernel

theorem rejectBranch57 : fast 8 state57.1 state57.2 = false := by
  apply rootBranch state57 rfl (by decide +kernel)
  apply restJoin state57 0 15 part57_0
  apply restJoin state57 15 21 part57_15
  apply restJoin state57 36 46 part57_36
  apply restJoin state57 82 44 part57_82
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part58_0 : span7 state58 0 17 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part58_17 : span7 state58 17 24 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part58_41 : span7 state58 41 79 = false := by decide +kernel

theorem rejectBranch58 : fast 8 state58.1 state58.2 = false := by
  apply rootBranch state58 rfl (by decide +kernel)
  apply restJoin state58 0 17 part58_0
  apply restJoin state58 17 24 part58_17
  apply restJoin state58 41 79 part58_41
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_0 : span7 state59 0 17 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_17 : span7 state59 17 23 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_40 : span7 state59 40 55 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_95 : span7 state59 95 27 = false := by decide +kernel

theorem rejectBranch59 : fast 8 state59.1 state59.2 = false := by
  apply rootBranch state59 rfl (by decide +kernel)
  apply restJoin state59 0 17 part59_0
  apply restJoin state59 17 23 part59_17
  apply restJoin state59 40 55 part59_40
  apply restJoin state59 95 27 part59_95
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part60_0 : span7 state60 0 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part60_18 : span7 state60 18 20 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part60_38 : span7 state60 38 76 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part60_114 : span7 state60 114 6 = false := by decide +kernel

theorem rejectBranch60 : fast 8 state60.1 state60.2 = false := by
  apply rootBranch state60 rfl (by decide +kernel)
  apply restJoin state60 0 18 part60_0
  apply restJoin state60 18 20 part60_18
  apply restJoin state60 38 76 part60_38
  apply restJoin state60 114 6 part60_114
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part61_0 : span7 state61 0 17 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part61_17 : span7 state61 17 23 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part61_40 : span7 state61 40 55 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part61_95 : span7 state61 95 27 = false := by decide +kernel

theorem rejectBranch61 : fast 8 state61.1 state61.2 = false := by
  apply rootBranch state61 rfl (by decide +kernel)
  apply restJoin state61 0 17 part61_0
  apply restJoin state61 17 23 part61_17
  apply restJoin state61 40 55 part61_40
  apply restJoin state61 95 27 part61_95
  decide +kernel

-- The low half holds positive rows and the high half holds negative rows.
def cubeRows : List W := [((((((((((2980776202387458*2^60+491847835145843050)*2^60+408241451870902308)*2^60+232897189365948502)*2^60+786648087857595992)*2^60+881825095184547584)*2^60+288225982400167680)*2^60+288230376151711728)*2^60+72057044416331712)*2^60+17873729740590911)*2^60+1080999970635592447), ((((((((((792680997027400368*2^60+10602774237731489)*2^60+6084906459556662)*2^60+581541977077265668)*2^60+104501499432032288)*2^60+131451562894589951)*2^60+864972599141072895)*2^60+865254069820719103)*2^60+1081004647923073023)*2^60+1152921435920923888)*2^60+720503913764027776), (((((((((((13*2^60+420383428010685276)*2^60+810668606527376597)*2^60+702843898886094976)*2^60+45090624402474680)*2^60+980743188326653326)*2^60+264604345139200)*2^60+281474972524543)*2^60+1152359654162956543)*2^60+1152780767118508031)*2^60+1152921504606826556)*2^60+260757872587239280), (((((((((((14*2^60+497451828645994504)*2^60+32924092915718)*2^60+1698326407050695)*2^60+415316345379813615)*2^60+9063480544043143)*2^60+1089323041931919359)*2^60+1152640029630144511)*2^60+1152920405095219455)*2^60+1152921504606830592)*2^60+18014398475945923)*2^60+503204257081442367), (((((((((((15*2^60+646815141566807151)*2^60+268457309330472984)*2^60+78831614574429944)*2^60+503345668060905520)*2^60+54043472579125729)*2^60+198477314990800895)*2^60+1152921504606838784)*2^60+255)*2^60+1152921504606846975)*2^60+1134907106097378267)*2^60+893263880167296783), (((((((((((15*2^60+1116467189064351631)*2^60+882176654340722463)*2^60+1017778365907601152)*2^60+504403398784123072)*2^60+72058694355026512)*2^60+84772453875711999)*2^60+1152921504606846975)*2^60+1152921504606846720)*2^60+0)*2^60+24399)*2^60+606537174347682496)]

set_option maxRecDepth 100000 in
theorem reject9 : fastSearch 9 cubeRows = false := by
  unfold fastSearch
  rw [← List.any_filter]
  have filtered : cubeRows.sublists.filter
      (fun ws => decide (ws.length ≤ 9+1) && (cuts ws == -1)) = [cubeRows] := by decide +kernel
  rw [filtered]
  change (fast 9 4 cubeRows || false) = false
  rw [Bool.or_false,fast_layer]
  have branchesK : children 4 cubeRows = [state0, state1, state2, state3, state4, state5, state6, state7, state8, state9, state10, state11, state12, state13, state14, state15, state16, state17, state18, state19, state20, state21, state22, state23, state24, state25, state26, state27, state28, state29, state30, state31, state32, state33, state34, state35, state36, state37, state38, state39, state40, state41, state42, state43, state44, state45, state46, state47, state48, state49, state50, state51, state52, state53, state54, state55, state56, state57, state58, state59, state60, state61] := by decide +kernel
  have head : (cubeRows == [goal] || cubeRows == [~~~goal]) = false := by decide +kernel
  simp only [Bool.false_and, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,head,Bool.false_or,branchesK,List.any_cons,List.any_nil,rejectBranch0, rejectBranch1, rejectBranch2, rejectBranch3, rejectBranch4, rejectBranch5, rejectBranch6, rejectBranch7, rejectBranch8, rejectBranch9, rejectBranch10, rejectBranch11, rejectBranch12, rejectBranch13, rejectBranch14, rejectBranch15, rejectBranch16, rejectBranch17, rejectBranch18, rejectBranch19, rejectBranch20, rejectBranch21, rejectBranch22, rejectBranch23, rejectBranch24, rejectBranch25, rejectBranch26, rejectBranch27, rejectBranch28, rejectBranch29, rejectBranch30, rejectBranch31, rejectBranch32, rejectBranch33, rejectBranch34, rejectBranch35, rejectBranch36, rejectBranch37, rejectBranch38, rejectBranch39, rejectBranch40, rejectBranch41, rejectBranch42, rejectBranch43, rejectBranch44, rejectBranch45, rejectBranch46, rejectBranch47, rejectBranch48, rejectBranch49, rejectBranch50, rejectBranch51, rejectBranch52, rejectBranch53, rejectBranch54, rejectBranch55, rejectBranch56, rejectBranch57, rejectBranch58, rejectBranch59, rejectBranch60, rejectBranch61]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem floor9 (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = Fk x) : 9 < binaryCost gs :=
  boundFromFast cubeRows rfl (by decide) reject9 (by decide +kernel) gs o hg he


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit :=
  ⟨[⟨.or, [2, 1]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [11, 9]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [12, 0]⟩, ⟨.and, [13, 1]⟩, ⟨.or, [15, 14]⟩],16⟩
theorem upper : Monotone2 witness ∧ witness.size = 11 ∧
    ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = Fk x := by
  refine ⟨?_,rfl,by decide +kernel⟩
  simp [Monotone2,witness]

theorem replacement (s : ℕ) (h : HasCircuitSize 6 Fk s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Fk x := by
  obtain ⟨⟨gs,o⟩,ok,cap,rep⟩ := h
  by_cases hm : Monotone2 (⟨gs,o⟩ : Circuit)
  · exact ⟨_,hm,cap,rep⟩
  have low := floor9 gs o (fun g hg => ok g hg) rep
  have le : binaryCost gs ≤ gs.length := List.length_filter_le _ _
  have ne : binaryCost gs ≠ gs.length := by
    intro same
    have all := List.length_filter_eq_length_iff.mp same
    apply hm
    intro g hg
    obtain ⟨op,arity⟩ := ok g hg
    refine ⟨?_,arity⟩
    change g.op = .and ∨ g.op = .or ∨ g.op = .not at op
    rcases op with ha | ho | hn
    · exact Or.inl ha
    · exact Or.inr ho
    · have real := all g hg
      simp [isBinary,hn] at real
  change gs.length ≤ s at cap
  refine ⟨witness,upper.1,?_,upper.2.2⟩
  rw [upper.2.1]
  omega

end PEqualNP.Outside.L_meta_85489

theorem PEqualNP.Outside.L_meta_85489 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241320 * 2 ^ 32 + 4005617792) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241320 * 2 ^ 32 + 4005617792) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_85489.replacement
