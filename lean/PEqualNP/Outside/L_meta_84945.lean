import Mathlib
import PEqualNP.Defs

-- The signed circuit search is adapted from L_meta_15189.
namespace PEqualNP.Outside.L_meta_84945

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

abbrev W := BitVec 562

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 281 := ((x >>> 281) ^^^ x).setWidth 281
def cuts (ws : List W) : BitVec 281 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 281) ++ (0 : BitVec 281)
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

def differs (i : Fin 281) (w : W) : Prop :=
  w.getLsbD (281+i.val) ≠ w.getLsbD i.val

set_option maxRecDepth 100000 in
theorem ops_differs (i : Fin 281) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra fail
  have ha : ¬ differs i a := fun h => fail (.inl h)
  have hb : ¬ differs i b := fun h => fail (.inr h)
  apply hd
  unfold differs at ha hb
  have ha' : a.getLsbD (281 + i.val) = a.getLsbD i.val := Classical.byContradiction ha
  have hb' : b.getLsbD (281 + i.val) = b.getLsbD i.val := Classical.byContradiction hb
  have hi : 281+i.val < 562 := by omega
  have hi' : i.val < 562 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha', hb']

set_option maxRecDepth 100000 in
theorem cuts_spec (ws : List W) (i : Fin 281) :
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
  change (cuts ws)[j] = (BitVec.allOnes 281)[j]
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
  · change reachable av (BitVec.allOnes 562 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 562)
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

private def bit (k : Fin 562) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

set_option maxRecDepth 100000 in
private theorem read_bit (w : List W) (i : ℕ) (k : Fin 562) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 562) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change ((0 : BitVec 562))[k.val] = false; simp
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
  Nat.testBit (3941132480 * 2 ^ 32 + 3938510848) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)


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

def weightAt (q : Fin 6 → Fin 562) (a : W) := weight6 (fun i => a[(q i).val])

theorem weightAtLaw (q : Fin 6 → Fin 562) (a b z : W) (h : z ∈ basicOps a b) :
    weightAt q z ≤ weightAt q a + weightAt q b := by
  have hw := weight6Law (fun i => a[(q i).val]) (fun i => b[(q i).val])
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · simpa [weightAt] using hw.1
  · simpa [weightAt] using hw.2.1
  · simpa [weightAt] using hw.2.2.1
  · simpa [weightAt] using hw.2.2.2


abbrev Lane := BitVec 11

def coords (i : Fin 11) : Fin 6 → Fin 562 :=
  ![⟨i,by omega⟩,⟨292+i,by omega⟩,⟨303+i,by omega⟩,
    ⟨281+i,by omega⟩,⟨11+i,by omega⟩,⟨22+i,by omega⟩]

def stripe (v : W) (n : ℕ) : Lane := (v >>> n).setWidth 11

def planeA (v : W) : Lane :=
  ~~~((stripe v 0 ^^^ stripe v 303) ||| (stripe v 281 ^^^ stripe v 22))

def planeB (v : W) : Lane :=
  ~~~((stripe v 0 ^^^ stripe v 292) ||| (stripe v 281 ^^^ stripe v 11))

theorem nXor (a b : Bool) : (!(a ^^ b)) = (a == b) := by cases a <;> cases b <;> rfl

theorem aPlane (i : Fin 11) (v : W) : (planeA v).getLsbD i =
    fewA (fun j => v[(coords i j).val]) := by
  simp (disch := omega) [planeA,stripe,fewA,coords,BitVec.getLsbD_eq_getElem,i.isLt]
  exact congrArg₂ (fun x y : Bool => x && y) (nXor ..) (nXor ..)
theorem bPlane (i : Fin 11) (v : W) : (planeB v).getLsbD i =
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

theorem counts_ok (i : Fin 11) (ws : List W) :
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
theorem goal_three (g : W) (hg : g = goal ∨ g = ~~~goal) (i : Fin 11) :
    weightAt (coords i) g = 3 := by
  have all : ∀ j : Fin 11, weightAt (coords j) goal = 3 ∧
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
    let i : Fin 11 := ⟨j,hj⟩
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
    (sample : ∀ k : Fin 562, Fk (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = Fk x) :
    budget < binaryCost gs := by
  by_contra hnot
  have low : binaryCost gs ≤ budget := Nat.le_of_not_lt hnot
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 562) :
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



def col0 : W := ((((((((45036185252266276*2^60+216172784337945729)*2^60+576460823178809860)*2^60+581529501455024896)*2^60+504413603628052481)*2^60+1143914309647040512)*2^60+36028728307613696)*2^60+575334989567131392)*2^60+35182476337648)

def col1 : W := (((((((((180*2^60+406077114751346028)*2^60+1080875673120543875)*2^60+576508124481369620)*2^60+591662714786104237)*2^60+1104575429651464191)*2^60+1143923101445095455)*2^60+1152921435895496959)*2^60+1152921504338444032)*2^60+144115187800208885)

def col2 : W := (((((((((1353730*2^60+785879429019605429)*2^60+239464891547297493)*2^60+762798125411785382)*2^60+962269762349666066)*2^60+551915253653303297)*2^60+1152912712808792032)*2^60+36028797018963712)*2^60+575334989835534335)*2^60+1008841499282975738)

def col3 : W := (((((((((2708828*2^60+4506170531094530)*2^60+406858128833730794)*2^60+949051158247447896)*2^60+1053089899898613824)*2^60+64145508362354689)*2^60+1152921500313976831)*2^60+1116927891959971839)*2^60+576460889742376959)*2^60+1152886322348658190)

def col4 : W := (((((((((4095595*2^60+242301589329547267)*2^60+646755206834446348)*2^60+562324208329687136)*2^60+63609177600963750)*2^60+585210665837264894)*2^60+2097151)*2^60+1152886320243146751)*2^60+1152921367167926271)*2^60+1152921504120108693)

def col5 : W := (((((((((4169615*2^60+900468806905880120)*2^60+54078414260371471)*2^60+572512390745416191)*2^60+105578892364121)*2^60+288276555640078335)*2^60+1152921504604749824)*2^60+8388607)*2^60+1152921504606814208)*2^60+352450923)

def col6 : W := (((((((((4188147*2^60+1125869000140398531)*2^60+1080370847851609856)*2^60+432627590839140736)*2^60+422453041957377)*2^60+144117387099111423)*2^60+1152921504606846975)*2^60+1152921504598458368)*2^60+0)*2^60+134349152)

def state0 : State := (1, [col0, col1, col2, col3, col4, col5, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch0 : fast 7 state0.1 state0.2 = false := by decide +kernel

def col7 : W := (((((((((1353910*2^60+1146920358518685181)*2^60+1104167780329895639)*2^60+762845426714345142)*2^60+972402975680745407)*2^60+1152077079676715007)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846975)

def state1 : State := (1, [col7, col1, col2, col3, col4, col5, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch1 : fast 7 state1.1 state1.2 = false := by decide +kernel

def col8 : W := (((((((((180*2^60+361040929499079752)*2^60+864702888782598146)*2^60+47301302559760)*2^60+10133213331079341)*2^60+600161826023411710)*2^60+8791798054943)*2^60+1116892707587883263)*2^60+577586514771312640)*2^60+144080005323871237)

def state2 : State := (1, [col8, col1, col2, col3, col4, col5, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch2 : fast 7 state2.1 state2.2 = false := by decide +kernel

def col9 : W := (((((((((1353730*2^60+740843243767339153)*2^60+23292107209351764)*2^60+186337302232975522)*2^60+380740260894641170)*2^60+47501650025250816)*2^60+8998403161751520)*2^60+68711350016)*2^60+268402943)*2^60+1008806316806638090)

def state3 : State := (1, [col9, col1, col2, col3, col4, col5, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch3 : fast 7 state3.1 state3.2 = false := by decide +kernel

def col10 : W := (((((((((20*2^60+360777850880)*2^60+360290237967241346)*2^60+576497036204053520)*2^60+582092494616002560)*2^60+18051233220657153)*2^60+1143923097152225311)*2^60+1116927823248621823)*2^60+576460889473974016)*2^60+144080005542020100)

def state4 : State := (1, [col10, col1, col3, col2, col4, col5, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch4 : fast 7 state4.1 state4.2 = false := by decide +kernel

def col11 : W := (((((((((2708988*2^60+410582924504589678)*2^60+1127443563987033323)*2^60+949062246524763996)*2^60+1062660120068715501)*2^60+1150669704793161727)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846975)

def state5 : State := (1, [col11, col1, col3, col2, col4, col5, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch5 : fast 7 state5.1 state5.2 = false := by decide +kernel

def col12 : W := (((((((((160*2^60+406076753973495148)*2^60+720585435153302529)*2^60+11088277316100)*2^60+9570220170101677)*2^60+1086524196430807038)*2^60+4292870144)*2^60+35993612646875136)*2^60+576460614864470016)*2^60+35182258188785)

def state6 : State := (1, [col12, col1, col3, col2, col4, col5, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch6 : fast 7 state6.1 state6.2 = false := by decide +kernel

def col13 : W := (((((((((2708808*2^60+4505809753243650)*2^60+46567890866489448)*2^60+372554122043394376)*2^60+470997405282611264)*2^60+46094275141697536)*2^60+8998403161751520)*2^60+68711350016)*2^60+268402943)*2^60+1008806316806638090)

def state7 : State := (1, [col13, col1, col3, col2, col4, col5, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch7 : fast 7 state7.1 state7.2 = false := by decide +kernel

def col14 : W := (((((((((32*2^60+72202729572794368)*2^60+576469694559551488)*2^60+2203587706880)*2^60+9007270139003044)*2^60+582113892411375614)*2^60+2064415)*2^60+1152886320242884863)*2^60+1152921367167926016)*2^60+144115187582039189)

def state8 : State := (1, [col14, col1, col4, col2, col3, col5, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch8 : fast 7 state8.1 state8.2 = false := by decide +kernel

def col15 : W := (((((((((4095743*2^60+576175974508098927)*2^60+1151161185395438735)*2^60+1138830129223349876)*2^60+646264622248064943)*2^60+1107672203077353471)*2^60+1143923101445128191)*2^60+1152921435895758847)*2^60+1152921504338444287)*2^60+1152921504338278389)

def state9 : State := (1, [col15, col1, col4, col2, col3, col5, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch9 : fast 7 state9.1 state9.2 = false := by decide +kernel

def col16 : W := (((((((((148*2^60+333874385178551660)*2^60+504405978560992387)*2^60+576505920893662740)*2^60+582655444647101193)*2^60+522461537240088577)*2^60+1143923101443031040)*2^60+35115652612096)*2^60+137170518016)*2^60+218169696)

def state10 : State := (1, [col16, col1, col4, col2, col3, col5, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch10 : fast 7 state10.1 state10.2 = false := by decide +kernel

def col17 : W := (((((((((4095563*2^60+170098859756752899)*2^60+70285512274894860)*2^60+562322004741980256)*2^60+54601907461960706)*2^60+3096773425889280)*2^60+32736)*2^60+261888)*2^60+255)*2^60+1008806316538069504)

def state11 : State := (1, [col17, col1, col4, col2, col3, col5, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch11 : fast 7 state11.1 state11.2 = false := by decide +kernel

def col18 : W := (((((((((132*2^60+297809974290105384)*2^60+3)*2^60+44066930860052)*2^60+8592032009)*2^60+288276006958006271)*2^60+1143923101443031040)*2^60+8126719)*2^60+1152921504338411520)*2^60+84013409)

def state12 : State := (1, [col18, col1, col5, col2, col3, col4, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch12 : fast 7 state12.1 state12.2 = false := by decide +kernel

def col19 : W := (((((((((4169663*2^60+1008735947367120764)*2^60+1134954087380915343)*2^60+1148976448295925759)*2^60+591768285086436349)*2^60+1104575978333536255)*2^60+1152921504606814239)*2^60+1152921435895758847)*2^60+1152921504606846720)*2^60+144115188068646399)

def state13 : State := (1, [col19, col1, col5, col2, col3, col4, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch13 : fast 7 state13.1 state13.2 = false := by decide +kernel

def col20 : W := (((((((((48*2^60+108267140461240644)*2^60+1080875673120543872)*2^60+576464057550509568)*2^60+591662706194072228)*2^60+816299422693457920)*2^60+2064415)*2^60+1152921435887370240)*2^60+32512)*2^60+144115187716195476)

def state14 : State := (1, [col20, col1, col5, col2, col3, col4, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch14 : fast 7 state14.1 state14.2 = false := by decide +kernel

def col21 : W := (((((((((4169483*2^60+602658832615774736)*2^60+54078414260371468)*2^60+572468323814556139)*2^60+105570300332112)*2^60+548682072064)*2^60+8998403161718784)*2^60+261888)*2^60+268402688)*2^60+268437514)

def state15 : State := (1, [col21, col1, col5, col2, col3, col4, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch15 : fast 7 state15.1 state15.2 = false := by decide +kernel

def col22 : W := (((((((((176*2^60+397056601097897280)*2^60+1008817872721417216)*2^60+805306368)*2^60+103104381441)*2^60+144116838417039359)*2^60+1143923101445095455)*2^60+1152921435887370240)*2^60+0)*2^60+134218080)

def state16 : State := (1, [col22, col1, col6, col2, col3, col4, col5])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch16 : fast 7 state16.1 state16.2 = false := by decide +kernel

def col23 : W := (((((((((4188151*2^60+1134889513793847279)*2^60+1152428648250736515)*2^60+1009135714515203988)*2^60+592085064723680173)*2^60+1104575978333536255)*2^60+1152921504606846975)*2^60+1152921504606585087)*2^60+1152921504338444032)*2^60+144115187800339957)

def state17 : State := (1, [col23, col1, col6, col2, col3, col4, col5])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch17 : fast 7 state17.1 state17.2 = false := by decide +kernel

def col24 : W := (((((((((4*2^60+9020513653448748)*2^60+72057800399126659)*2^60+576508123676063252)*2^60+591662611681722796)*2^60+960458591234424832)*2^60+0)*2^60+8126719)*2^60+1152921504338444032)*2^60+144115187665990805)

def state18 : State := (1, [col24, col1, col6, col2, col3, col4, col5])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch18 : fast 7 state18.1 state18.2 = false := by decide +kernel

def col25 : W := (((((((((4187971*2^60+728812399042501251)*2^60+71552975130192640)*2^60+432627590033834368)*2^60+422349937575936)*2^60+548682072064)*2^60+8998403161751520)*2^60+68711088128)*2^60+0)*2^60+131072)

def state19 : State := (1, [col25, col1, col6, col2, col3, col4, col5])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch19 : fast 7 state19.1 state19.2 = false := by decide +kernel

def col26 : W := ((((((((17196646400*2^60+72127962783678656)*2^60+577023702256850944)*2^60+871449826968076288)*2^60+45251499479007233)*2^60+1152912708515921888)*2^60+35184372088576)*2^60+137438953471)*2^60+1008806317024807434)

def state20 : State := (1, [col26, col2, col3, col1, col4, col5, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch20 : fast 7 state20.1 state20.2 = false := by decide +kernel

def col27 : W := (((((((((4062558*2^60+790385582354053559)*2^60+574195057597349631)*2^60+1134825581402382334)*2^60+1143909835280203602)*2^60+570809262536650753)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1151795742138957823)*2^60+1152921504606826494)

def state21 : State := (1, [col27, col2, col3, col1, col4, col5, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch21 : fast 7 state21.1 state21.2 = false := by decide +kernel

def col28 : W := (((((((((1353730*2^60+785879411822959029)*2^60+167336928763618837)*2^60+185774423154934438)*2^60+90819935381589778)*2^60+506663754174296064)*2^60+4292870144)*2^60+35993612646875136)*2^60+575334852396580864)*2^60+35182258168304)

def state22 : State := (1, [col28, col2, col3, col1, col4, col5, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch22 : fast 7 state22.1 state22.2 = false := by decide +kernel

def col29 : W := (((((((((2708828*2^60+4506153334448130)*2^60+334730166050052138)*2^60+372027455990596952)*2^60+181640072930537536)*2^60+18894008883347456)*2^60+8791798054943)*2^60+1116892707587883263)*2^60+576460752303423488)*2^60+144080005323850756)

def state23 : State := (1, [col29, col2, col3, col1, col4, col5, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch23 : fast 7 state23.1 state23.2 = false := by decide +kernel

def col30 : W := (((((((((1320962*2^60+164381390693994497)*2^60+22658787433259012)*2^60+181270718292426784)*2^60+18199116501746690)*2^60+2253997765292032)*2^60+2097120)*2^60+35993612655263488)*2^60+575334852396613631)*2^60+1008841498796237456)

def state24 : State := (1, [col30, col2, col4, col1, col3, col5, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch24 : fast 7 state24.1 state24.2 = false := by decide +kernel

def col31 : W := (((((((((4128363*2^60+863799627655158199)*2^60+863561310948484829)*2^60+1143851615449045734)*2^60+1007679823448883126)*2^60+1134871921725276159)*2^60+1152912712808792063)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846975)

def state25 : State := (1, [col31, col2, col4, col1, col3, col5, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch25 : fast 7 state25.1 state25.2 = false := by decide +kernel

def col32 : W := (((((((((32768*2^60+621498038325610932)*2^60+216806104114038481)*2^60+581527407119358598)*2^60+944070645847919376)*2^60+549661255888011265)*2^60+1152912712806694912)*2^60+35184363700224)*2^60+137438920704)*2^60+486738282)

def state26 : State := (1, [col32, col2, col4, col1, col3, col5, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch26 : fast 7 state26.1 state26.2 = false := by decide +kernel

def col33 : W := (((((((((2774633*2^60+77920198635552770)*2^60+624096419401187336)*2^60+381053490037260352)*2^60+45410061099217060)*2^60+582956668071972862)*2^60+31)*2^60+1116892707587883263)*2^60+577586514771312640)*2^60+144080005323871237)

def state27 : State := (1, [col33, col2, col4, col1, col3, col5, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch27 : fast 7 state27.1 state27.2 = false := by decide +kernel

def col34 : W := (((((((((1345538*2^60+605735289154967600)*2^60+18014432869253125)*2^60+184648512510673062)*2^60+35184378382608)*2^60+288241370196340737)*2^60+1152912712806694912)*2^60+8388352)*2^60+575334989835501568)*2^60+352397674)

def state28 : State := (1, [col34, col2, col5, col1, col3, col4, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch28 : fast 7 state28.1 state28.2 = false := by decide +kernel

def col35 : W := (((((((((4177807*2^60+1080612946770517949)*2^60+275528872938415839)*2^60+1150662003646528511)*2^60+962340156863647579)*2^60+551950439097040895)*2^60+1152921504606846944)*2^60+36028797018963967)*2^60+1152921504606846975)*2^60+1008841499283028987)

def state29 : State := (1, [col35, col2, col5, col1, col3, col4, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch29 : fast 7 state29.1 state29.2 = false := by decide +kernel

def col36 : W := (((((((((8192*2^60+180144139864637829)*2^60+221450458678044368)*2^60+578149612901112320)*2^60+962234577971283458)*2^60+263673883456962560)*2^60+2097120)*2^60+36028797010575360)*2^60+32767)*2^60+1008841498930578064)

def state30 : State := (1, [col36, col2, col5, col1, col3, col4, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch30 : fast 7 state30.1 state30.2 = false := by decide +kernel

def col37 : W := (((((((((2824077*2^60+294733517750912520)*2^60+36063981391118346)*2^60+387863878234743129)*2^60+70394513981513)*2^60+35185443737598)*2^60+8791798054912)*2^60+255)*2^60+577586514771312640)*2^60+53249)

def state31 : State := (1, [col37, col2, col5, col1, col3, col4, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch31 : fast 7 state31.1 state31.2 = false := by decide +kernel

def col38 : W := (((((((((1351682*2^60+758857779665443201)*2^60+167196190939588096)*2^60+144115737831669888)*2^60+140737530300928)*2^60+144117386027462657)*2^60+1152912712808792032)*2^60+36028797010575360)*2^60+0)*2^60+134349152)

def state32 : State := (1, [col38, col2, col6, col1, col3, col4, col5])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch32 : fast 7 state32.1 state32.2 = false := by decide +kernel

def col39 : W := (((((((((4190195*2^60+1152890649494560759)*2^60+1152639548459319253)*2^60+1051309978419256230)*2^60+962551477861322515)*2^60+551915254724952063)*2^60+1152921504606846975)*2^60+1152921504606846720)*2^60+575334989835534335)*2^60+1008841499282975738)

def state33 : State := (1, [col39, col2, col6, col1, col3, col4, col5])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch33 : fast 7 state33.1 state33.2 = false := by decide +kernel

def col40 : W := (((((((((2048*2^60+27021649354162228)*2^60+72268700607709397)*2^60+618682387580115494)*2^60+962129024819365138)*2^60+407797867625840640)*2^60+0)*2^60+8388352)*2^60+575334989835534335)*2^60+1008841499148626586)

def state34 : State := (1, [col40, col2, col6, col1, col3, col4, col5])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch34 : fast 7 state34.1 state34.2 = false := by decide +kernel

def col41 : W := (((((((((2836465*2^60+367011220474955330)*2^60+913174656912021760)*2^60+288511853007470848)*2^60+281715511656449)*2^60+1071648766)*2^60+8791798054943)*2^60+1116892707587883008)*2^60+0)*2^60+0)

def state35 : State := (1, [col41, col2, col6, col1, col3, col4, col5])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch35 : fast 7 state35.1 state35.2 = false := by decide +kernel

def col42 : W := (((((((((2643016*2^60+4503608225693698)*2^60+45370522686472200)*2^60+362966380649119808)*2^60+36398391839698944)*2^60+846623951290368)*2^60+2097151)*2^60+1116892707596271615)*2^60+576460752303456255)*2^60+1152886321861920260)

def state36 : State := (1, [col42, col3, col4, col1, col2, col5, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch36 : fast 7 state36.1 state36.2 = false := by decide +kernel

def col43 : W := (((((((((4161407*2^60+242304151634948099)*2^60+1008242812981704942)*2^60+1148408985928015224)*2^60+1080300685659878630)*2^60+648509550248329215)*2^60+1152921500313976831)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846623)

def state37 : State := (1, [col43, col3, col4, col1, col2, col5, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch37 : fast 7 state37.1 state37.2 = false := by decide +kernel

def col44 : W := (((((((((65812*2^60+2562305400832)*2^60+361487606147258594)*2^60+586084777598328088)*2^60+1016691508058914880)*2^60+63298884411064321)*2^60+1152921500311879680)*2^60+35184363700224)*2^60+137438920704)*2^60+486737930)

def state38 : State := (1, [col44, col3, col4, col1, col2, col5, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch38 : fast 7 state38.1 state38.2 = false := by decide +kernel

def col45 : W := (((((((((1452579*2^60+237797981103853569)*2^60+601384684147974148)*2^60+199357827680567328)*2^60+27210785761264806)*2^60+584364041885974526)*2^60+0)*2^60+35993612646875136)*2^60+576460614864470016)*2^60+35182258188433)

def state39 : State := (1, [col45, col3, col4, col1, col2, col5, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch39 : fast 7 state39.1 state39.2 = false := by decide +kernel

def col46 : W := (((((((((2692364*2^60+4505878187311104)*2^60+36063981391118346)*2^60+369770158618771800)*2^60+70394513981504)*2^60+37383393247233)*2^60+1152921500311879680)*2^60+8388607)*2^60+576460889742344192)*2^60+352421898)

def state40 : State := (1, [col46, col3, col5, col1, col2, col4, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch40 : fast 7 state40.1 state40.2 = false := by decide +kernel

def col47 : W := (((((((((4186079*2^60+900469099249663546)*2^60+424872561702983919)*2^60+1151793390374092287)*2^60+1053125084276996441)*2^60+352384680609185791)*2^60+1152921504606846975)*2^60+1116927891959971839)*2^60+1152921504606846975)*2^60+1152886322348687215)

def state41 : State := (1, [col47, col3, col5, col1, col2, col4, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch41 : fast 7 state41.1 state41.2 = false := by decide +kernel

def col48 : W := (((((((((16464*2^60+292343783426)*2^60+370794147442612448)*2^60+579280999628676096)*2^60+1053019505384632320)*2^60+64108124969107456)*2^60+2097151)*2^60+1116927891951583232)*2^60+32767)*2^60+1152886321996236292)

def state42 : State := (1, [col48, col3, col5, col1, col2, col4, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch42 : fast 7 state42.1 state42.2 = false := by decide +kernel

def col49 : W := (((((((((1477251*2^60+895962928718569016)*2^60+18014432869253125)*2^60+202742232126644391)*2^60+35184378382617)*2^60+288239172246831102)*2^60+4292870144)*2^60+0)*2^60+576460614864470016)*2^60+29025)

def state43 : State := (1, [col49, col3, col5, col1, col2, col4, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch43 : fast 7 state43.1 state43.2 = false := by decide +kernel

def col50 : W := (((((((((2704720*2^60+4506084547756034)*2^60+334448347475695616)*2^60+288511851128422656)*2^60+281646775402496)*2^60+2199021158401)*2^60+1152921500313976831)*2^60+1116927891951583232)*2^60+0)*2^60+134348800)

def state44 : State := (1, [col50, col3, col6, col1, col2, col4, col5])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch44 : fast 7 state44.1 state44.2 = false := by decide +kernel

def col51 : W := (((((((((4192255*2^60+1125869086123737027)*2^60+1152780629209645034)*2^60+1093166897958165976)*2^60+1053230706165168705)*2^60+208260696440307711)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+576460889742376959)*2^60+1152886322348658542)

def state45 : State := (1, [col51, col3, col6, col1, col2, col4, col5])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch45 : fast 7 state45.1 state45.2 = false := by decide +kernel

def col52 : W := (((((((((4108*2^60+85983338496)*2^60+72409781358035178)*2^60+660539307119025240)*2^60+1052808253123211328)*2^60+64143309341196288)*2^60+0)*2^60+8388607)*2^60+576460889742376959)*2^60+1152886322214309390)

def state46 : State := (1, [col52, col3, col6, col1, col2, col4, col5])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch46 : fast 7 state46.1 state46.2 = false := by decide +kernel

def col53 : W := (((((((((1483427*2^60+1121362915592642497)*2^60+745922500375914240)*2^60+144115739710718080)*2^60+140806266554881)*2^60+144115188077953022)*2^60+4292870144)*2^60+35993612646875136)*2^60+0)*2^60+352)

def state47 : State := (1, [col53, col3, col6, col1, col2, col4, col5])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch47 : fast 7 state47.1 state47.2 = false := by decide +kernel

def col54 : W := (((((((((4070923*2^60+25913302936719360)*2^60+54078414260273164)*2^60+558939898384482400)*2^60+105570300329984)*2^60+2199023255550)*2^60+0)*2^60+8388607)*2^60+1152921367167893504)*2^60+61441)

def state48 : State := (1, [col54, col4, col5, col1, col2, col3, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch48 : fast 7 state48.1 state48.2 = false := by decide +kernel

def col55 : W := (((((((((4194287*2^60+1116857093298708027)*2^60+646755206834544655)*2^60+575896700690620927)*2^60+63609186192997887)*2^60+873485022454087679)*2^60+1152921504606846975)*2^60+1152886320243146751)*2^60+1152921504606846975)*2^60+1152921504472498175)

def state49 : State := (1, [col55, col4, col5, col1, col2, col3, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch49 : fast 7 state49.1 state49.2 = false := by decide +kernel

def col56 : W := (((((((((24672*2^60+216388286392827907)*2^60+592676792574173184)*2^60+3384309945204736)*2^60+63503607300633766)*2^60+585208466814009344)*2^60+2097151)*2^60+1152886320234758144)*2^60+32767)*2^60+1152921504120047252)

def state50 : State := (1, [col56, col4, col5, col1, col2, col3, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch50 : fast 7 state50.1 state50.2 = false := by decide +kernel

def col57 : W := (((((((((98692*2^60+874555503969160760)*2^60+98307)*2^60+13572492360933791)*2^60+8592034137)*2^60+288274356616822785)*2^60+1152921504604749824)*2^60+0)*2^60+137438920704)*2^60+352389482)

def state51 : State := (1, [col57, col4, col5, col1, col2, col3, col6])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch51 : fast 7 state51.1 state51.2 = false := by decide +kernel

def col58 : W := (((((((((4089443*2^60+224265200587509763)*2^60+646332581649866752)*2^60+432627590302269440)*2^60+422418673827840)*2^60+2199023255550)*2^60+2097151)*2^60+1152886320234758144)*2^60+0)*2^60+0)

def state52 : State := (1, [col58, col4, col6, col1, col2, col3, col5])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch52 : fast 7 state52.1 state52.2 = false := by decide +kernel

def col59 : W := (((((((((4194299*2^60+1143905388882436035)*2^60+1080793473036189452)*2^60+562324208866558432)*2^60+63609211969093287)*2^60+729325853913120767)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921367167926271)*2^60+1152921504254457845)

def state53 : State := (2, [col59, col4, col1, col2, col3, col5])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch53 : fast 7 state53.1 state53.2 = false := by decide +kernel

def state54 : State := (1, [col59, col4, col6, col1, col2, col3, col5])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch54 : fast 7 state54.1 state54.2 = false := by decide +kernel

def col60 : W := (((((((((6152*2^60+18036388742037504)*2^60+422625184579596)*2^60+129696618027417696)*2^60+63186758927135910)*2^60+585208466814009344)*2^60+0)*2^60+8388607)*2^60+1152921367167926271)*2^60+1152921504120108693)

def state55 : State := (1, [col60, col4, col6, col1, col2, col3, col5])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch55 : fast 7 state55.1 state55.2 = false := by decide +kernel

def col61 : W := (((((((((98704*2^60+901603799552888768)*2^60+434038266201743104)*2^60+536871296)*2^60+34368129537)*2^60+144115188075855873)*2^60+1152921504604749824)*2^60+35184363700224)*2^60+0)*2^60+134349152)

def state56 : State := (2, [col61, col4, col1, col2, col3, col5])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch56 : fast 7 state56.1 state56.2 = false := by decide +kernel

def state57 : State := (1, [col61, col4, col6, col1, col2, col3, col5])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch57 : fast 7 state57.1 state57.2 = false := by decide +kernel

def col62 : W := (((((((((4163459*2^60+873420717682597376)*2^60+54078414260371456)*2^60+432627590570705280)*2^60+2049)*2^60+2199023255551)*2^60+1152921504604749824)*2^60+0)*2^60+0)*2^60+352)

def state58 : State := (1, [col62, col5, col6, col1, col2, col3, col4])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch58 : fast 7 state58.1 state58.2 = false := by decide +kernel

def col63 : W := (((((((((4194303*2^60+1152917089363681275)*2^60+1080370847851609871)*2^60+572512391013851647)*2^60+528031934319449)*2^60+432391743715934207)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606814208)*2^60+486799723)

def state59 : State := (1, [col63, col5, col6, col1, col2, col3, col4])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch59 : fast 7 state59.1 state59.2 = false := by decide +kernel

def col64 : W := (((((((((6156*2^60+27048089223282744)*2^60+15)*2^60+139884800174710911)*2^60+105578892362072)*2^60+288274356616822784)*2^60+0)*2^60+8388607)*2^60+1152921504606814208)*2^60+352450571)

def state60 : State := (1, [col64, col5, col6, col1, col2, col3, col4])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch60 : fast 7 state60.1 state60.2 = false := by decide +kernel

def col65 : W := (((((((((24688*2^60+252448282457801155)*2^60+1026292433591238400)*2^60+268435456)*2^60+422453041955328)*2^60+144115188075855872)*2^60+2097151)*2^60+1152921504598458368)*2^60+0)*2^60+134348800)

def state61 : State := (1, [col65, col5, col6, col1, col2, col3, col4])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rejectBranch61 : fast 7 state61.1 state61.2 = false := by decide +kernel

def cubeRows : List W := [(((((((((180*2^60+406077114751346028)*2^60+1080875673120543875)*2^60+576508124481369620)*2^60+591662714786104237)*2^60+1104575429651464191)*2^60+1143923101445095455)*2^60+1152921435895496959)*2^60+1152921504338444032)*2^60+144115187800208885), (((((((((1353730*2^60+785879429019605429)*2^60+239464891547297493)*2^60+762798125411785382)*2^60+962269762349666066)*2^60+551915253653303297)*2^60+1152912712808792032)*2^60+36028797018963712)*2^60+575334989835534335)*2^60+1008841499282975738), (((((((((2708828*2^60+4506170531094530)*2^60+406858128833730794)*2^60+949051158247447896)*2^60+1053089899898613824)*2^60+64145508362354689)*2^60+1152921500313976831)*2^60+1116927891959971839)*2^60+576460889742376959)*2^60+1152886322348658190), (((((((((4095595*2^60+242301589329547267)*2^60+646755206834446348)*2^60+562324208329687136)*2^60+63609177600963750)*2^60+585210665837264894)*2^60+2097151)*2^60+1152886320243146751)*2^60+1152921367167926271)*2^60+1152921504120108693), (((((((((4169615*2^60+900468806905880120)*2^60+54078414260371471)*2^60+572512390745416191)*2^60+105578892364121)*2^60+288276555640078335)*2^60+1152921504604749824)*2^60+8388607)*2^60+1152921504606814208)*2^60+352450923), (((((((((4188147*2^60+1125869000140398531)*2^60+1080370847851609856)*2^60+432627590839140736)*2^60+422453041957377)*2^60+144117387099111423)*2^60+1152921504606846975)*2^60+1152921504598458368)*2^60+0)*2^60+134349152)]

set_option maxRecDepth 100000 in
theorem reject8 : fastSearch 8 cubeRows = false := by
  unfold fastSearch
  rw [← List.any_filter]
  have filtered : cubeRows.sublists.filter
      (fun ws => decide (ws.length ≤ 8+1) && (cuts ws == -1)) = [cubeRows] := by decide +kernel
  rw [filtered]
  change (fast 8 3 cubeRows || false) = false
  rw [Bool.or_false,fast_layer]
  have branchesK : children 3 cubeRows = [state0, state1, state2, state3, state4, state5, state6, state7, state8, state9, state10, state11, state12, state13, state14, state15, state16, state17, state18, state19, state20, state21, state22, state23, state24, state25, state26, state27, state28, state29, state30, state31, state32, state33, state34, state35, state36, state37, state38, state39, state40, state41, state42, state43, state44, state45, state46, state47, state48, state49, state50, state51, state52, state53, state54, state55, state56, state57, state58, state59, state60, state61] := by decide +kernel
  have head : (cubeRows == [goal] || cubeRows == [~~~goal]) = false := by decide +kernel
  simp only [Bool.false_and, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,head,Bool.false_or,branchesK,List.any_cons,List.any_nil,rejectBranch0, rejectBranch1, rejectBranch2, rejectBranch3, rejectBranch4, rejectBranch5, rejectBranch6, rejectBranch7, rejectBranch8, rejectBranch9, rejectBranch10, rejectBranch11, rejectBranch12, rejectBranch13, rejectBranch14, rejectBranch15, rejectBranch16, rejectBranch17, rejectBranch18, rejectBranch19, rejectBranch20, rejectBranch21, rejectBranch22, rejectBranch23, rejectBranch24, rejectBranch25, rejectBranch26, rejectBranch27, rejectBranch28, rejectBranch29, rejectBranch30, rejectBranch31, rejectBranch32, rejectBranch33, rejectBranch34, rejectBranch35, rejectBranch36, rejectBranch37, rejectBranch38, rejectBranch39, rejectBranch40, rejectBranch41, rejectBranch42, rejectBranch43, rejectBranch44, rejectBranch45, rejectBranch46, rejectBranch47, rejectBranch48, rejectBranch49, rejectBranch50, rejectBranch51, rejectBranch52, rejectBranch53, rejectBranch54, rejectBranch55, rejectBranch56, rejectBranch57, rejectBranch58, rejectBranch59, rejectBranch60, rejectBranch61]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem floor8 (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = Fk x) : 8 < binaryCost gs :=
  boundFromFast cubeRows rfl (by decide) reject8 (by decide +kernel) gs o hg he


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit :=
  ⟨[⟨.and, [2, 1]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [12, 0]⟩, ⟨.or, [13, 6]⟩, ⟨.and, [14, 11]⟩],15⟩
theorem upper : Monotone2 witness ∧ witness.size = 10 ∧
    ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = Fk x := by
  refine ⟨?_,rfl,by decide +kernel⟩
  simp [Monotone2,witness]

theorem replacement (s : ℕ) (h : HasCircuitSize 6 Fk s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Fk x := by
  obtain ⟨⟨gs,o⟩,ok,cap,rep⟩ := h
  by_cases hm : Monotone2 (⟨gs,o⟩ : Circuit)
  · exact ⟨_,hm,cap,rep⟩
  have low := floor8 gs o (fun g hg => ok g hg) rep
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

end PEqualNP.Outside.L_meta_84945

theorem PEqualNP.Outside.L_meta_84945 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132480 * 2 ^ 32 + 3938510848) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132480 * 2 ^ 32 + 3938510848) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_84945.replacement
