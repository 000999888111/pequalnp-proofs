import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_86441.From_L_meta_39405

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

abbrev W := BitVec 256

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 128 := ((x >>> 128) ^^^ x).setWidth 128
def cuts (ws : List W) : BitVec 128 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 128) ++ (0 : BitVec 128)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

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

def differs (i : Fin 128) (w : W) : Prop :=
  w.getLsbD (128+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 128) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 128+i.val < 256 := by omega
  have hi' : i.val < 256 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 128) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 128)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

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

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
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

theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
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
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by omega) (by omega) (cuts_full hg hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) ws

theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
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
    by simp [sz, cuts_full hg hl', optimized_complete hg n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 5000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 256 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 256)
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

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 256) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 256) :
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

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 256) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0 : BitVec 256)[k.val] = false; simp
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

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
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

set_option maxRecDepth 4000 in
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

def target (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (4277075680 * 2 ^ 32 + 4277074048) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

theorem bound_from_search (inputs : List W) (width : inputs.length = 6)
    (nd : inputs.Nodup) (reject : search 7 inputs = false)
    (sample : ∀ k : Fin 256,
      target (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x) :
    7 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 256) :
      (gs.foldl step (inputs.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 6) : Bool := bit k (inputs.getD i.val 0)
    have same : List.ofFn x = inputs.map (bit k) := by
      apply List.ext_getElem
      · simp [width]
      · intro i hi hj
        have hlt : i < inputs.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (inputs.map (bit k)) = bit k (~~~goal)
    rw [← same, he]
    exact sample k
  obtain ⟨t, ht, run⟩ := compile gs o hg inputs inputs.toFinset init evaluate
  have lift {a b : ℕ} (h : a ≤ b) (hr : build basicOps t a inputs.toFinset) :
      build basicOps t b inputs.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact Bool.noConfusion (reject.symm.trans (search_complete ht 7 inputs nd (lift low run)))

def rows : List W :=
  [((0xc10120448c411899 : BitVec 64) ++ (0x950c25891554d755 : BitVec 64) ++ (0xc707e2cc9cc33999 : BitVec 64) ++ (0xea53ccc73cccc35f : BitVec 64) : BitVec 256),
   ((0x48024050a5044a61 : BitVec 64) ++ (0x8b031a4929572baa : BitVec 64) ++ (0xf807e570e70cce61 : BitVec 64) ++ (0xf4acf3383f3303af : BitVec 64) : BitVec 256),
   ((0x925089810290f02a : BitVec 64) ++ (0x58c5555270294c33 : BitVec 64) ++ (0xfff8f98307f0f07e : BitVec 64) ++ (0xa73043c0cc3c3d33 : BitVec 64) : BitVec 256),
   ((0x24a41602502f0054 : BitVec 64) ++ (0x263aaaa48e82b0cc : BitVec 64) ++ (0xffff1e03f83f007f : BitVec 64) ++ (0x59c0bc00f3c03ecc : BitVec 64) : BitVec 256),
   ((0x00301fa8003aa500 : BitVec 64) ++ (0x60f0c036c2a80000 : BitVec 64) ++ (0x00001ffc003fff80 : BitVec 64) ++ (0x000f003f0003c000 : BitVec 64) : BitVec 256),
   ((0x00c01fffffc00000 : BitVec 64) ++ (0x61f0c03fc3fc0300 : BitVec 64) ++ (0x00001fffffc00000 : BitVec 64) ++ (0x1ef03fc003fc00f0 : BitVec 64) : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.or, [1, 0]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [12, 13]⟩], 14⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject : search 7 rows = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem witness_ok : ∀ x : Fin 6 → Bool, Circuit.eval witness (List.ofFn x) = target x := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_ok : ∀ k : Fin 256, target (fun i => (rows.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
  decide +kernel

theorem solve (s : ℕ) (hs : HasCircuitSize 6 target s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x := by
  obtain ⟨C, fits, size, computes⟩ := hs
  by_cases hasNot : ∃ g ∈ C.gates, g.op = GateOp.not
  · obtain ⟨g, mem, op⟩ := hasNot
    have short : binaryCost C.gates < C.size :=
      (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr
        ⟨g, mem, by simp [isBinary, op]⟩
    have bound := bound_from_search rows rfl (by decide) reject sample_ok C.gates C.output fits computes
    refine ⟨witness, by simp [Monotone2, witness], ?_, witness_ok⟩
    change 9 ≤ s
    omega
  · refine ⟨C, ?_, size, computes⟩
    intro g mem
    obtain ⟨op, cap⟩ := fits g mem
    change g.op = .and ∨ g.op = .or ∨ g.op = .not at op
    exact ⟨op.elim Or.inl (fun h => h.elim Or.inr (fun eq => (hasNot ⟨g, mem, eq⟩).elim)), cap⟩

end PEqualNP.Outside.L_meta_86441.From_L_meta_39405

namespace PEqualNP.Outside.L_meta_86441.From_L_meta_39405

theorem sourceResult :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4277075680 * 2 ^ 32 + 4277074048) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4277075680 * 2 ^ 32 + 4277074048) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_86441.From_L_meta_39405.solve

end PEqualNP.Outside.L_meta_86441.From_L_meta_39405

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_86441.Transport

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem len_wires (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [wiresFrom]
  | cons g gs ih =>
    change (wiresFrom gs (w ++ [_])).length = _
    rw [ih]
    simp
    omega

theorem read_snoc_ne {α : Type} (L : List α) (a d : α) (j : Nat) (h : j ≠ L.length) :
    (L ++ [a]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem read_snoc_eq {α : Type} (L : List α) (a d : α) :
    (L ++ [a]).getD L.length d = a := by simp

theorem read_input {n j : Nat} (values : Fin n → Bool) (h : j < n) :
    (List.ofFn values).getD j false = values ⟨j,h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

def ld_dualGate (W : ℕ) (g : Gate) : Gate :=
  match g.op with
  | GateOp.and =>
      if g.inputs.all (fun i => decide (i < W)) then ⟨GateOp.or, g.inputs⟩
      else ⟨GateOp.and, []⟩
  | GateOp.or => ⟨GateOp.and, g.inputs.filter (fun i => decide (i < W))⟩
  | GateOp.not =>
      match g.inputs with
      | [] => ⟨GateOp.or, []⟩
      | i :: _ => if i < W then ⟨GateOp.not, [i]⟩ else ⟨GateOp.or, []⟩
  | _ => g

def ld_dualFrom : ℕ → List Gate → List Gate
  | _, [] => []
  | W, g :: gs => ld_dualGate W g :: ld_dualFrom (W + 1) gs

def ld_dual (n : ℕ) (gs : List Gate) : List Gate := ld_dualFrom n gs

theorem ld_length_dualFrom : ∀ (gs : List Gate) (W : ℕ), (ld_dualFrom W gs).length = gs.length
  | [], _ => rfl
  | _ :: gs, W => by simp [ld_dualFrom, ld_length_dualFrom gs (W + 1)]

theorem ld_dualGate_ok (W : ℕ) (g : Gate)
    (hg : (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ((ld_dualGate W g).op = GateOp.and ∨ (ld_dualGate W g).op = GateOp.or) ∧
      (ld_dualGate W g).inputs.length ≤ 2 := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hl⟩ := hg
  simp only at hop hl
  rcases hop with rfl | rfl
  · simp only [ld_dualGate]
    split_ifs <;> simp [hl]
  · simp only [ld_dualGate]
    exact ⟨by simp, le_trans (List.length_filter_le _ _) hl⟩

theorem ld_dualFrom_ok : ∀ (gs : List Gate) (W : ℕ),
    (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) →
    ∀ g ∈ ld_dualFrom W gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2
  | [], _, _ => by simp [ld_dualFrom]
  | g :: gs, W, h => by
    intro g' hg'
    simp only [ld_dualFrom, List.mem_cons] at hg'
    rcases hg' with rfl | hg'
    · exact ld_dualGate_ok W g (h g (by simp))
    · exact ld_dualFrom_ok gs (W + 1) (fun g'' hg'' => h g'' (by simp [hg''])) g' hg'

theorem ld_and_present (W : ℕ) (w v : List Bool)
    (hv : ∀ i < W, v.getD i false = !w.getD i false) :
    ∀ ins : List ℕ, ins.all (fun i => decide (i < W)) = true →
      (ins.map fun i => v.getD i false).any id = !(ins.map fun i => w.getD i false).all id
  | [], _ => rfl
  | i :: ins, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := ld_and_present W w v hv ins h.2
    simp only [List.map_cons, List.any_cons, List.all_cons, id] at ih ⊢
    rw [hv i h.1, ih]
    cases w.getD i false <;> simp

theorem ld_and_missing (W : ℕ) (w : List Bool) (hw : w.length = W) :
    ∀ ins : List ℕ, ins.all (fun i => decide (i < W)) = false →
      (ins.map fun i => w.getD i false).all id = false
  | [], h => by simp at h
  | i :: ins, h => by
    simp only [List.all_cons, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt] at h
    simp only [List.map_cons, List.all_cons, id, Bool.and_eq_false_iff]
    rcases h with h | h
    · left; rw [List.getD_eq_default _ _ (by omega)]
    · right; exact ld_and_missing W w hw ins h

theorem ld_or_dual (W : ℕ) (w v : List Bool) (hw : w.length = W)
    (hv : ∀ i < W, v.getD i false = !w.getD i false) :
    ∀ ins : List ℕ,
      ((ins.filter fun i => decide (i < W)).map fun i => v.getD i false).all id
        = !(ins.map fun i => w.getD i false).any id
  | [] => rfl
  | i :: ins => by
    have ih := ld_or_dual W w v hw hv ins
    by_cases hi : i < W
    · simp only [List.filter_cons, hi, decide_true, if_true, List.map_cons, List.all_cons,
        List.any_cons, id] at ih ⊢
      rw [hv i hi, ih]
      cases w.getD i false <;> simp
    · simp only [List.filter_cons, hi, decide_false, Bool.false_eq_true, if_false,
        List.map_cons, List.any_cons, id] at ih ⊢
      rw [ih, List.getD_eq_default _ _ (by omega)]
      simp

theorem ld_dualGate_eval (W : ℕ) (g : Gate) (hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (w v : List Bool) (hw : w.length = W)
    (hv : ∀ i < W, v.getD i false = !w.getD i false) :
    (ld_dualGate W g).op.eval ((ld_dualGate W g).inputs.map fun i => v.getD i false)
      = !(g.op.eval (g.inputs.map fun i => w.getD i false)) := by
  obtain ⟨op, ins⟩ := g
  simp only at hop
  rcases hop with rfl | rfl | rfl
  · simp only [ld_dualGate]
    by_cases ha : ins.all (fun i => decide (i < W)) = true
    · rw [if_pos ha]
      exact ld_and_present W w v hv ins ha
    · rw [if_neg ha]
      have ha' : ins.all (fun i => decide (i < W)) = false := by simpa using ha
      simp only [GateOp.eval]
      rw [ld_and_missing W w hw ins ha']
      rfl
  · simp only [ld_dualGate, GateOp.eval]
    exact ld_or_dual W w v hw hv ins

  · cases ins with
    | nil => rfl
    | cons i rest =>
      by_cases hi : i < W
      · simpa [ld_dualGate, hi, GateOp.eval] using hv i hi
      · have miss : w.getD i false = false := List.getD_eq_default _ _ (by omega)
        simpa [ld_dualGate, hi, GateOp.eval] using miss

theorem ld_wires_dual : ∀ (gs : List Gate) (W : ℕ) (w v : List Bool),
    (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) →
    w.length = W → v.length = W → (∀ i < W, v.getD i false = !w.getD i false) →
    ∀ i < W + gs.length,
      (wiresFrom (ld_dualFrom W gs) v).getD i false = !(wiresFrom gs w).getD i false
  | [], W, w, v, _, _, _, hv => by
    intro i hi
    simpa [ld_dualFrom, wiresFrom] using hv i (by simpa using hi)
  | g :: gs, W, w, v, hop, hw, hvl, hv => by
    intro i hi
    have e1 : wiresFrom (ld_dualFrom W (g :: gs)) v
        = wiresFrom (ld_dualFrom (W + 1) gs)
            (v ++ [(ld_dualGate W g).op.eval
              ((ld_dualGate W g).inputs.map fun i => v.getD i false)]) := rfl
    have e2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [e1, e2]
    refine ld_wires_dual gs (W + 1) _ _ (fun g' hg' => hop g' (by simp [hg']))
      (by simp [hw]) (by simp [hvl]) ?_ i (by simp at hi; omega)
    intro j hj
    rw [ld_dualGate_eval W g (hop g (by simp)) w v hw hv]
    by_cases hjW : j < W
    · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
      exact hv j hjW
    · have hj' : j = W := by omega
      subst hj'
      rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
      simp [hw, hvl]

def legal (negations : Bool) (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ (negations = true ∧ g.op = .not)) ∧ g.inputs.length ≤ 2

theorem fan_legal (C : Circuit) : FanInTwo C ↔ ∀ g ∈ C.gates, legal true g := by
  simp [FanInTwo, legal]

theorem mono_legal (C : Circuit) : Monotone2 C ↔ ∀ g ∈ C.gates, legal false g := by
  simp [Monotone2, legal]

theorem dualGate_legal (allow : Bool) (W : Nat) (g : Gate) (h : legal allow g) :
    legal allow (ld_dualGate W g) := by
  rcases g with ⟨op, ins⟩
  obtain ⟨hop, hlen⟩ := h
  change op = .and ∨ op = .or ∨ (allow = true ∧ op = .not) at hop
  rcases hop with rfl | rfl | ⟨ha,rfl⟩
  · simp only [ld_dualGate]; split_ifs <;> simp [legal, hlen]
  · exact ⟨Or.inl rfl, (List.length_filter_le _ _).trans hlen⟩
  · cases ins with
    | nil => simp [legal, ld_dualGate]
    | cons i is =>
      by_cases hi : i < W <;> simp [legal, ld_dualGate, ha, hi]

theorem dualFrom_legal (allow : Bool) (gs : List Gate) (W : Nat)
    (h : ∀ g ∈ gs, legal allow g) : ∀ g ∈ ld_dualFrom W gs, legal allow g := by
  induction gs generalizing W with
  | nil => simp [ld_dualFrom]
  | cons g rest ih =>
    intro h' hg'
    simp only [ld_dualFrom, List.mem_cons] at hg'
    rcases hg' with rfl | hg'
    · exact dualGate_legal allow W g (h g List.mem_cons_self)
    · exact ih (W+1) (fun u hu => h u (List.mem_cons_of_mem _ hu)) h' hg'

def flip (n : Nat) (C : Circuit) : Circuit := ⟨ld_dualFrom n C.gates, C.output⟩

theorem flip_size (n : Nat) (C : Circuit) : (flip n C).size = C.size := by
  exact ld_length_dualFrom C.gates n

theorem flip_eval {n : Nat} {C : Circuit} {allow : Bool} (h : ∀ g ∈ C.gates, legal allow g)
    (output : C.output < n + C.size) (x : Fin n → Bool) :
    (flip n C).eval (List.ofFn x) = !(C.eval (List.ofFn fun i => !x i)) := by
  apply ld_wires_dual C.gates n _ _ (fun g hg =>
    (h g hg).1.imp_right (fun k => k.imp_right And.right)) (by simp) (by simp) ?_ C.output output
  intro j hj
  rw [read_input _ hj, read_input _ hj, Bool.not_not]

def newIndex {n : Nat} (p : Fin n ≃ Fin n) (w : Nat) : Nat :=
  if h : w < n then (p ⟨w,h⟩).val else w

theorem newIndex_below {n W w : Nat} (p : Fin n ≃ Fin n) (hn : n ≤ W) (hw : w < W) :
    newIndex p w < W := by
  unfold newIndex
  split
  · exact lt_of_lt_of_le (Fin.isLt _) hn
  · exact hw

def renameGate {n : Nat} (p : Fin n ≃ Fin n) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (newIndex p)⟩

def rename {n : Nat} (p : Fin n ≃ Fin n) (C : Circuit) : Circuit :=
  ⟨C.gates.map (renameGate p), newIndex p C.output⟩

theorem rename_size {n : Nat} (p : Fin n ≃ Fin n) (C : Circuit) :
    (rename p C).size = C.size := by simp [rename, Circuit.size]

theorem rename_legal {n : Nat} (p : Fin n ≃ Fin n) (C : Circuit) (b : Bool)
    (h : ∀ g ∈ C.gates, legal b g) : ∀ g ∈ (rename p C).gates, legal b g := by
  intro u hu
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hu
  simpa [legal, renameGate] using h g hg

theorem rename_wires {n : Nat} (p : Fin n ≃ Fin n) (gs : List Gate)
    (u v : List Bool) (hlen : u.length = v.length) (hmin : n ≤ u.length)
    (hread : ∀ w, v.getD (newIndex p w) false = u.getD w false) :
    ∀ w, (wiresFrom (gs.map (renameGate p)) v).getD (newIndex p w) false =
      (wiresFrom gs u).getD w false := by
  induction gs generalizing u v with
  | nil => exact hread
  | cons g gs ih =>
    let e := g.op.eval (g.inputs.map fun w => u.getD w false)
    let e' := (renameGate p g).op.eval ((renameGate p g).inputs.map fun w => v.getD w false)
    have same : e' = e := by
      simp only [e, e', renameGate, List.map_map, Function.comp_def, hread]
    change ∀ w, (wiresFrom (gs.map (renameGate p)) (v ++ [e'])).getD (newIndex p w) false =
      (wiresFrom gs (u ++ [e])).getD w false
    rw [same]
    apply ih (u ++ [e]) (v ++ [e]) (by simp [hlen]) (by simp; omega)
    intro w
    by_cases on : w = u.length
    · subst w
      have fix : newIndex p u.length = v.length := by
        rw [newIndex, dif_neg (by omega), hlen]
      rw [fix, read_snoc_eq, read_snoc_eq]
    · have off : newIndex p w ≠ v.length := by
        by_cases hr : w < u.length
        · have := newIndex_below p hmin hr
          omega
        · have high : n ≤ w := by omega
          simp only [newIndex, show ¬w < n by omega, dite_false, ← hlen]
          exact on
      rw [read_snoc_ne _ _ _ _ off, read_snoc_ne _ _ _ _ on, hread]

theorem rename_eval {n : Nat} (p : Fin n ≃ Fin n) (C : Circuit) (x : Fin n → Bool) :
    (rename p C).eval (List.ofFn x) = C.eval (List.ofFn fun i => x (p i)) := by
  apply rename_wires p C.gates _ _ (by simp) (by simp) ?_ C.output
  intro w
  by_cases good : w < n
  · have hh : newIndex p w = (p ⟨w,good⟩).val := by simp [newIndex, good]
    rw [hh, read_input _ (Fin.isLt (p ⟨w,good⟩)), read_input _ good]
  · have hh : newIndex p w = w := by simp [newIndex, good]
    rw [hh, List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem transferRename {n : Nat} (p : Fin n ≃ Fin n) (f g : (Fin n → Bool) → Bool)
    (rule : ∀ x, f x = g (fun i => x (p i)))
    (base : ∀ s : Nat, HasCircuitSize n g s → ∃ C : Circuit,
      Monotone2 C ∧ C.size ≤ s ∧ ∀ x, C.eval (List.ofFn x) = g x)
    (s : Nat) (h : HasCircuitSize n f s) : ∃ C : Circuit,
      Monotone2 C ∧ C.size ≤ s ∧ ∀ x, C.eval (List.ofFn x) = f x := by
  obtain ⟨C, fan, small, value⟩ := h
  have translated : HasCircuitSize n g s := by
    refine ⟨rename p.symm C, (fan_legal _).mpr (rename_legal p.symm C true ((fan_legal C).mp fan)), ?_, ?_⟩
    · simpa only [rename_size] using small
    · intro x
      rw [rename_eval, value, rule]
      simp
  obtain ⟨D, mono, smallD, valueD⟩ := base s translated
  refine ⟨rename p D, (mono_legal _).mpr (rename_legal p D false ((mono_legal D).mp mono)), ?_, ?_⟩
  · simpa only [rename_size] using smallD
  · intro x
    rw [rename_eval, valueD, rule]

theorem valid_output {n : Nat} {C : Circuit} (x : Fin n → Bool)
    (yes : C.eval (List.ofFn x) = true) : C.output < n + C.size := by
  by_contra! h
  change (wiresFrom C.gates (List.ofFn x)).getD C.output false = true at yes
  have hlength : (wiresFrom C.gates (List.ofFn x)).length ≤ C.output := by
    rw [len_wires]
    simpa [Circuit.size] using h
  rw [List.getD_eq_default _ _ hlength] at yes
  contradiction

def moveDual {n : Nat} (p : Fin n ≃ Fin n) (C : Circuit) : Circuit := rename p (flip n C)

theorem move_size {n : Nat} (p : Fin n ≃ Fin n) (C : Circuit) :
    (moveDual p C).size = C.size := by rw [moveDual, rename_size, flip_size]

theorem move_legal {n : Nat} (p : Fin n ≃ Fin n) (C : Circuit) (allow : Bool)
    (h : ∀ g ∈ C.gates, legal allow g) : ∀ g ∈ (moveDual p C).gates, legal allow g :=
  rename_legal p _ allow (dualFrom_legal allow C.gates n h)

theorem move_eval {n : Nat} (p : Fin n ≃ Fin n) (C : Circuit) (allow : Bool)
    (h : ∀ g ∈ C.gates, legal allow g) (bound : C.output < n + C.size) (x : Fin n → Bool) :
    (moveDual p C).eval (List.ofFn x) = !C.eval (List.ofFn fun i => !x (p i)) := by
  rw [moveDual, rename_eval, flip_eval h bound]

theorem transfer {n : Nat} (p : Fin n ≃ Fin n) (f g : (Fin n → Bool) → Bool)
    (rule : ∀ x, f x = !(g fun i => !x (p i)))
    (hasF : f (fun _ => true) = true) (hasG : g (fun _ => true) = true)
    (base : ∀ (s : Nat), HasCircuitSize n g s → ∃ C : Circuit,
      Monotone2 C ∧ C.size ≤ s ∧ ∀ x, C.eval (List.ofFn x) = g x)
    (s : Nat) (h : HasCircuitSize n f s) : ∃ C : Circuit,
      Monotone2 C ∧ C.size ≤ s ∧ ∀ x, C.eval (List.ofFn x) = f x := by
  obtain ⟨C, fan, small, value⟩ := h
  have original := valid_output (fun _ => true) ((value _).trans hasF)
  have translated : HasCircuitSize n g s := by
    refine ⟨moveDual p.symm C, (fan_legal _).mpr (move_legal p.symm C true ((fan_legal C).mp fan)), ?_, ?_⟩
    · simpa only [move_size] using small
    · intro x
      rw [move_eval p.symm C true ((fan_legal C).mp fan) original]
      rw [value, rule]
      simp
  obtain ⟨D, mono, smallD, valueD⟩ := base s translated
  have output := valid_output (fun _ => true) ((valueD _).trans hasG)
  refine ⟨moveDual p D, (mono_legal _).mpr (move_legal p D false ((mono_legal D).mp mono)), ?_, ?_⟩
  · simpa only [move_size] using smallD
  · intro x
    rw [move_eval p D false ((mono_legal D).mp mono) output, valueD, rule]

end PEqualNP.Outside.L_meta_86441.Transport

namespace PEqualNP.Outside.L_meta_86441.TableRelation

def targetTable : (Fin 6 → Bool) → Bool := fun x : Fin 6 → Bool => Nat.testBit (3941132288 * 2 ^ 32 + 3938500608) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def sourceTable : (Fin 6 → Bool) → Bool := fun x : Fin 6 → Bool => Nat.testBit (4277075680 * 2 ^ 32 + 4277074048) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def inputOrder : Fin 6 → Fin 6 := ![1, 2, 3, 4, 0, 5]

theorem inputOrder_bijective : Function.Bijective inputOrder := by
  constructor
  · change ∀ a b : Fin 6, inputOrder a = inputOrder b → a = b
    decide +kernel
  · change ∀ b : Fin 6, ∃ a : Fin 6, inputOrder a = b
    decide +kernel

noncomputable def inputPerm : Fin 6 ≃ Fin 6 := Equiv.ofBijective inputOrder inputOrder_bijective

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem table_relation : ∀ x, targetTable x = !(sourceTable fun i => !x (inputPerm i)) := by
  change ∀ x, targetTable x = !(sourceTable fun i => !x (inputOrder i))
  decide +kernel

end PEqualNP.Outside.L_meta_86441.TableRelation

open PEqualNP.Outside.L_meta_86441.TableRelation in
theorem PEqualNP.Outside.L_meta_86441 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132288 * 2 ^ 32 + 3938500608) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132288 * 2 ^ 32 + 3938500608) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s h
  exact PEqualNP.Outside.L_meta_86441.Transport.transfer inputPerm targetTable sourceTable table_relation (by decide) (by decide) PEqualNP.Outside.L_meta_86441.From_L_meta_39405.sourceResult s h
