import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126561__k11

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
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#256)[k.val] = false; simp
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


abbrev Z := ℕ × ℕ

def st (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)
def bor (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
def band (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false y x
def bnot (x : Bool) : Bool := Bool.rec (motive := fun _ => Bool) true false x
theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := rfl
theorem bor_eq (x y : Bool) : bor x y = (x || y) := by cases x <;> rfl
theorem band_eq (x y : Bool) : band x y = (x && y) := by cases x <;> rfl
theorem bnot_eq (x : Bool) : bnot x = !x := by cases x <;> rfl

def sepN (P x : ℕ) : ℕ := Nat.mod (Nat.xor (Nat.shiftRight x 128) x) P
def enc (w : W) : Z := (w.toNat, (sep w).toNat)
def cutsZ (zs : List Z) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun z _ ih => Nat.lor z.2 ih) zs
def isGoalZ (G M : ℕ) (zs : List Z) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun z t _ => List.rec (motive := fun _ => Bool) (bor (Nat.beq z.1 G) (Nat.beq z.1 M)) (fun _ _ _ => false) t) zs
def revApp (pre t : List Z) : List Z :=
  List.rec (motive := fun _ => List Z → List Z) (fun acc => acc) (fun x _ ih acc => ih (x :: acc)) pre t
def stL (l : List Z) (k : List Z → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) (k []) (fun x t _ => k (x :: t)) l
def forceL (l : List Z) : (List Z → Bool) → Bool :=
  List.rec (motive := fun _ => (List Z → Bool) → Bool) (fun k => k [])
    (fun z _ ih k => st z.1 fun a => st z.2 fun b => ih (fun r => k ((a, b) :: r))) l
abbrev Z3 := Z × ℕ
def stripK (t : List Z3) : (List Z → Bool) → Bool :=
  List.rec (motive := fun _ => (List Z → Bool) → Bool) (fun k => k [])
    (fun p _ ih k => Prod.rec (motive := fun _ => Bool) (fun z _ => ih (fun r => k (z :: r))) p) t
def mkR (pre : List Z) (t : List Z3) (k : List Z → Bool) : Bool :=
  stripK t fun s => stL (revApp pre s) k
def sufFin (k : List Z3 → ℕ → Bool) (z : Z) (ts : List Z3) (c c' : ℕ) : Bool := k ((z, c) :: ts) c'
def sufStep (k : List Z3 → ℕ → Bool) (z : Z) (ts : List Z3) (c : ℕ) : Bool := st (Nat.lor z.2 c) (sufFin k z ts c)
def sufK (zs : List Z) : (List Z3 → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => (List Z3 → ℕ → Bool) → Bool) (fun k => k [] 0) (fun z _ ih k => ih (sufStep k z)) zs
def stepB (f : Z → List Z → List Z3 → ℕ → Bool) (t : List Z3) (ih : List Z → ℕ → Bool) (pre : List Z) (cp : ℕ)
    (zb : Z) (suf : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) (ih (zb :: pre) (Nat.lor zb.2 cp)) true (f zb pre t (Nat.lor cp suf))
def loopB (f : Z → List Z → List Z3 → ℕ → Bool) (t : List Z3) (pre : List Z) (cp : ℕ) : Bool :=
  List.rec (motive := fun _ => List Z → ℕ → Bool) (fun _ _ => false)
    (fun b t ih pre cp => Prod.rec (motive := fun _ => Bool) (stepB f t ih pre cp) b) t pre cp
def stepA (f : Z → Z → List Z → List Z3 → ℕ → Bool) (t : List Z3) (ih : List Z → ℕ → Bool) (pre : List Z) (cp : ℕ)
    (za : Z) (_suf : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) (ih (za :: pre) (Nat.lor za.2 cp)) true (loopB (f za) t pre cp)
def loopA (f : Z → Z → List Z → List Z3 → ℕ → Bool) (ws : List Z3) (pre : List Z) (cp : ℕ) : Bool :=
  List.rec (motive := fun _ => List Z → ℕ → Bool) (fun _ _ => false)
    (fun a t ih pre cp => Prod.rec (motive := fun _ => Bool) (stepA f t ih pre cp) a) ws pre cp
def tryZ (P M extra : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (r : List Z) (w : ℕ) : Bool :=
  st (sepN P w) fun sw => st (Nat.lor sw base) fun v =>
    bor (band (Nat.beq v M) (next extra ((w, sw) :: r)))
      (bor (band (bnot (Nat.beq extra 0)) (st (Nat.sub extra 1) fun e =>
              bor (band (Nat.beq (Nat.lor v a.2) M) (next e ((w, sw) :: a :: r)))
                  (band (Nat.beq (Nat.lor v b.2) M) (next e ((w, sw) :: b :: r)))))
           (band (Nat.ble 2 extra) (band (Nat.beq (Nat.lor (Nat.lor v a.2) b.2) M)
              (st (Nat.sub extra 2) fun e => next e ((w, sw) :: a :: b :: r)))))
def tryR (P M extra : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (pre : List Z) (t : List Z3) (w : ℕ) : Bool :=
  st (sepN P w) fun sw => st (Nat.lor sw base) fun v =>
    bor (band (Nat.beq v M) (mkR pre t fun r => next extra ((w, sw) :: r)))
      (bor (band (bnot (Nat.beq extra 0)) (st (Nat.sub extra 1) fun e =>
              bor (band (Nat.beq (Nat.lor v a.2) M) (mkR pre t fun r => next e ((w, sw) :: a :: r)))
                  (band (Nat.beq (Nat.lor v b.2) M) (mkR pre t fun r => next e ((w, sw) :: b :: r)))))
           (band (Nat.ble 2 extra) (band (Nat.beq (Nat.lor (Nat.lor v a.2) b.2) M)
              (st (Nat.sub extra 2) fun e => mkR pre t fun r => next e ((w, sw) :: a :: b :: r)))))
def dispB (P M F extra : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (r : List Z) : Bool :=
  bor (st (Nat.land a.1 b.1) (tryZ P M extra next base a b r))
    (bor (st (Nat.lor a.1 b.1) (tryZ P M extra next base a b r))
      (bor (st (Nat.land a.1 (Nat.sub F b.1)) (tryZ P M extra next base a b r))
           (st (Nat.land b.1 (Nat.sub F a.1)) (tryZ P M extra next base a b r))))
def dispR (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) : Bool :=
  bor (st (Nat.land a.1 b.1) (tryR P M extra next base a b pre t))
    (bor (st (Nat.lor a.1 b.1) (tryR P M extra next base a b pre t))
      (bor (st (Nat.land a.1 (Nat.sub F b.1)) (tryR P M extra next base a b pre t))
           (st (Nat.land b.1 (Nat.sub F a.1)) (tryR P M extra next base a b pre t))))
def dispH (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) : Bool :=
  Bool.rec (motive := fun _ => Bool) (dispR P M F extra next a b base pre t)
    (mkR pre t fun r => dispB P M F extra next base a b r) (Nat.ble 2 extra)
def dispZ (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (r : List Z) : Bool :=
  st (cutsZ r) fun base => dispB P M F extra next base a b r
def dispHf (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (base : ℕ) : Bool :=
  dispH P M F extra next a b base pre t
def try0d (nx : List Z → Bool) (w sw : ℕ) (r : List Z) : Bool := nx ((w, sw) :: r)
def try0e (nx : List Z → Bool) (pre : List Z) (t : List Z3) (w sw : ℕ) : Bool := mkR pre t (try0d nx w sw)
def try0c (P : ℕ) (nx : List Z → Bool) (pre : List Z) (t : List Z3) (w : ℕ) : Bool :=
  st (sepN P w) (try0e nx pre t w)
def disp0 (P M F : ℕ) (nx : List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (base : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false (st (Nat.land b.1 (Nat.sub F a.1)) (try0c P nx pre t))
          (Nat.beq (Nat.lor (sepN P (Nat.land b.1 (Nat.sub F a.1))) base) M))
        true
        (Bool.rec (motive := fun _ => Bool) false (st (Nat.land a.1 (Nat.sub F b.1)) (try0c P nx pre t))
          (Nat.beq (Nat.lor (sepN P (Nat.land a.1 (Nat.sub F b.1))) base) M)))
      true
      (Bool.rec (motive := fun _ => Bool) false (st (Nat.lor a.1 b.1) (try0c P nx pre t))
        (Nat.beq (Nat.lor (sepN P (Nat.lor a.1 b.1)) base) M)))
    true
    (Bool.rec (motive := fun _ => Bool) false (st (Nat.land a.1 b.1) (try0c P nx pre t))
      (Nat.beq (Nat.lor (sepN P (Nat.land a.1 b.1)) base) M))
def fastK (P M F : ℕ) (nx : List Z → Bool) (ts : List Z3) (_c : ℕ) : Bool := loopA (disp0 P M F nx) ts [] 0
def genK (P M F extra : ℕ) (next : ℕ → List Z → Bool) (ts : List Z3) (_c : ℕ) : Bool :=
  loopA (dispHf P M F extra next) ts [] 0
def optimizedZ (P M F G k : ℕ) : ℕ → List Z → Bool :=
  Nat.rec (motive := fun _ => ℕ → List Z → Bool) (fun _ zs => isGoalZ G M zs)
    (fun _ ih extra zs => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (sufK zs (genK P M F extra ih)) (sufK zs (fastK P M F (ih 0)))
        (Nat.beq extra 0))
      true (isGoalZ G M zs)) k
def zipK (P : ℕ) (ws : List ℕ) : (List Z → Bool) → Bool :=
  List.rec (motive := fun _ => (List Z → Bool) → Bool) (fun k => k [])
    (fun w _ ih k => st w fun w' => st (sepN P w') fun s => ih (fun r => k ((w', s) :: r))) ws
def searchZ (n : ℕ) (inputs : List ℕ) : Bool :=
  st (Nat.pow 2 128) fun P => st (Nat.sub P 1) fun M => st (Nat.sub (Nat.pow 2 256) 1) fun F => st (Nat.mul M P) fun G =>
    zipK P inputs fun zs => zs.sublists.any fun s0 => forceL s0 fun s =>
      decide (s.length ≤ n + 1) && (Nat.beq (cutsZ s) M && st (n + 1 - s.length) fun e => optimizedZ P M F G n e s)

theorem revApp_eq (pre t : List Z) : revApp pre t = pre.reverse ++ t := by
  induction pre generalizing t with
  | nil => rfl
  | cons x pre ih => show revApp pre (x :: t) = _; rw [ih]; simp

theorem stL_eq (l : List Z) (k : List Z → Bool) : stL l k = k l := by
  cases l <;> rfl

theorem forceL_eq (l : List Z) (k : List Z → Bool) : forceL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons z t ih =>
    show st z.1 (fun a => st z.2 fun b => forceL t (fun r => k ((a, b) :: r))) = _
    rw [st_eq, st_eq, ih]

def triples : List Z → List Z3
  | [] => []
  | z :: t => (z, cutsZ t) :: triples t

theorem strip_triples (t : List Z) : (triples t).map Prod.fst = t := by
  induction t with
  | nil => rfl
  | cons z t ih => simp [triples, ih]

theorem stripK_eq (t : List Z3) (k : List Z → Bool) : stripK t k = k (t.map Prod.fst) := by
  induction t generalizing k with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨z, c⟩ := p
    show stripK t (fun r => k (z :: r)) = _
    rw [ih]; rfl

theorem mkR_eq (pre : List Z) (t : List Z3) (k : List Z → Bool) :
    mkR pre t k = k (pre.reverse ++ t.map Prod.fst) := by
  unfold mkR
  rw [stripK_eq, stL_eq, revApp_eq]

theorem rec_or (x y : Bool) : Bool.rec (motive := fun _ => Bool) y true x = (x || y) := by cases x <;> rfl
theorem rec_and (x y : Bool) : Bool.rec (motive := fun _ => Bool) false y x = (x && y) := by cases x <;> rfl

theorem sufK_eq (zs : List Z) (k : List Z3 → ℕ → Bool) : sufK zs k = k (triples zs) (cutsZ zs) := by
  induction zs generalizing k with
  | nil => rfl
  | cons z t ih =>
    show sufK t (sufStep k z) = _
    rw [ih]; rfl

theorem cutsZ_append (x y : List Z) : cutsZ (x ++ y) = Nat.lor (cutsZ x) (cutsZ y) := by
  induction x with
  | nil => show cutsZ y = Nat.lor 0 (cutsZ y); simp
  | cons z t ih =>
    show Nat.lor z.2 (cutsZ (t ++ y)) = Nat.lor (Nat.lor z.2 (cutsZ t)) (cutsZ y)
    rw [ih]; exact (Nat.lor_assoc _ _ _).symm

theorem cutsZ_reverse (x : List Z) : cutsZ x.reverse = cutsZ x := by
  induction x with
  | nil => rfl
  | cons z t ih =>
    rw [List.reverse_cons, cutsZ_append, ih]
    show Nat.lor (cutsZ t) (Nat.lor z.2 0) = Nat.lor z.2 (cutsZ t)
    rw [show Nat.lor z.2 0 = z.2 from Nat.or_zero _]; exact Nat.lor_comm _ _

theorem loopB_eq (f : Z → List Z → List Z3 → ℕ → Bool) (g : Z → ℕ → List Z → Bool)
    (hf : ∀ b pre t base, f b pre t base = g b base (pre.reverse ++ t.map Prod.fst)) (t pre : List Z) :
    loopB f (triples t) pre (cutsZ pre) =
      (singles t).any (fun p => g p.1 (cutsZ (pre.reverse ++ p.2)) (pre.reverse ++ p.2)) := by
  induction t generalizing pre with
  | nil => rfl
  | cons b t ih =>
    show Bool.rec (motive := fun _ => Bool) (loopB f (triples t) (b :: pre) (Nat.lor b.2 (cutsZ pre))) true
      (f b pre (triples t) (Nat.lor (cutsZ pre) (cutsZ t))) = _
    rw [rec_or, hf, strip_triples, show Nat.lor b.2 (cutsZ pre) = cutsZ (b :: pre) from rfl, ih,
      ← cutsZ_reverse pre, ← cutsZ_append]
    simp [singles, List.any_map, Function.comp_def]

theorem loopA_eq (f : Z → Z → List Z → List Z3 → ℕ → Bool) (g : Z → Z → ℕ → List Z → Bool)
    (hf : ∀ a b pre t base, f a b pre t base = g a b base (pre.reverse ++ t.map Prod.fst)) (ws pre : List Z) :
    loopA f (triples ws) pre (cutsZ pre) =
      (pairs ws).any (fun p => g p.1 p.2.1 (cutsZ (pre.reverse ++ p.2.2)) (pre.reverse ++ p.2.2)) := by
  induction ws generalizing pre with
  | nil => rfl
  | cons a t ih =>
    show Bool.rec (motive := fun _ => Bool) (loopA f (triples t) (a :: pre) (Nat.lor a.2 (cutsZ pre))) true
      (loopB (f a) (triples t) pre (cutsZ pre)) = _
    rw [rec_or, loopB_eq (f a) (g a) (hf a), show Nat.lor a.2 (cutsZ pre) = cutsZ (a :: pre) from rfl, ih]
    simp [pairs, List.any_map, List.any_append, Function.comp_def]

theorem tryR_eq (P M extra : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (pre : List Z) (t : List Z3) (w : ℕ) :
    tryR P M extra next base a b pre t w = tryZ P M extra next base a b (pre.reverse ++ t.map Prod.fst) w := by
  unfold tryR tryZ
  simp only [mkR_eq]

theorem dispR_eq (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) :
    dispR P M F extra next a b base pre t = dispB P M F extra next base a b (pre.reverse ++ t.map Prod.fst) := by
  unfold dispR dispB
  simp only [st_eq, tryR_eq]

theorem dispH_eq (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) :
    dispH P M F extra next a b base pre t = dispB P M F extra next base a b (pre.reverse ++ t.map Prod.fst) := by
  unfold dispH
  cases Nat.ble 2 extra with
  | false => exact dispR_eq P M F extra next a b base pre t
  | true => exact mkR_eq pre t _

theorem tryZ_zero (P M : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (r : List Z) (w : ℕ) :
    tryZ P M 0 next base a b r w = (Nat.beq (Nat.lor (sepN P w) base) M && next 0 ((w, sepN P w) :: r)) := by
  unfold tryZ
  simp only [st_eq, bor_eq, band_eq, bnot_eq]
  simp [show Nat.ble 2 0 = false from rfl]

theorem disp0_eq (P M F : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (base : ℕ) :
    disp0 P M F (next 0) a b pre t base = dispB P M F 0 next base a b (pre.reverse ++ t.map Prod.fst) := by
  unfold disp0 dispB try0c try0e try0d
  simp only [st_eq, rec_or, rec_and, bor_eq, mkR_eq, tryZ_zero]

theorem optimizedZ_succ (P M F G k extra : ℕ) (zs : List Z) :
    optimizedZ P M F G (k + 1) extra zs =
      (isGoalZ G M zs || (pairs zs).any (fun p => dispZ P M F extra (optimizedZ P M F G k) p.1 p.2.1 p.2.2)) := by
  show Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (sufK zs (genK P M F extra (optimizedZ P M F G k)))
        (sufK zs (fastK P M F (optimizedZ P M F G k 0))) (Nat.beq extra 0))
      true (isGoalZ G M zs) = _
  rw [rec_or]
  congr 1
  cases he : Nat.beq extra 0 with
  | true =>
    have e0 : extra = 0 := Nat.eq_of_beq_eq_true he
    subst e0
    show sufK zs (fastK P M F (optimizedZ P M F G k 0)) = _
    rw [sufK_eq]
    have h := loopA_eq (disp0 P M F (optimizedZ P M F G k 0))
      (fun a b base r => dispB P M F 0 (optimizedZ P M F G k) base a b r)
      (fun a b pre t base => disp0_eq P M F _ a b pre t base) zs []
    rw [show cutsZ ([] : List Z) = 0 from rfl] at h
    show loopA (disp0 P M F (optimizedZ P M F G k 0)) (triples zs) [] 0 = _
    rw [h]
    simp [dispZ, st_eq]
  | false =>
    show sufK zs (genK P M F extra (optimizedZ P M F G k)) = _
    rw [sufK_eq]
    have h := loopA_eq (dispHf P M F extra (optimizedZ P M F G k))
      (fun a b base r => dispB P M F extra (optimizedZ P M F G k) base a b r)
      (fun a b pre t base => dispH_eq P M F extra _ a b base pre t) zs []
    rw [show cutsZ ([] : List Z) = 0 from rfl] at h
    show loopA (dispHf P M F extra (optimizedZ P M F G k)) (triples zs) [] 0 = _
    rw [h]
    simp [dispZ, st_eq]

theorem singles_map {α β : Type} (g : α → β) (l : List α) :
    singles (l.map g) = (singles l).map (fun p => (g p.1, p.2.map g)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [singles, ih, Function.comp_def]

theorem pairs_map {α β : Type} (g : α → β) (l : List α) :
    pairs (l.map g) = (pairs l).map (fun p => (g p.1, g p.2.1, p.2.2.map g)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [pairs, ih, singles_map, Function.comp_def]

theorem sepN_enc (w : W) : sepN (2 ^ 128) w.toNat = (sep w).toNat := by
  show ((w.toNat >>> 128) ^^^ w.toNat) % 2 ^ 128 = _
  rw [Nat.xor_mod_two_pow]
  simp [sep]

theorem cutsZ_enc (ws : List W) : cutsZ (ws.map enc) = (cuts ws).toNat := by
  induction ws with
  | nil => rfl
  | cons w t ih =>
    show Nat.lor (sep w).toNat (cutsZ (t.map enc)) = _
    rw [ih]; simp [cuts]

theorem beq_full (x : BitVec 128) : Nat.beq x.toNat (2 ^ 128 - 1) = (x == -1) := by
  rw [Bool.eq_iff_iff]
  simp [← BitVec.toNat_inj]

theorem beq_word (x y : W) : Nat.beq x.toNat y.toNat = (x == y) := by
  rw [Bool.eq_iff_iff]
  simp [← BitVec.toNat_inj]

theorem isGoalZ_enc (ws : List W) :
    isGoalZ goal.toNat (~~~goal).toNat (ws.map enc) = (ws == [goal] || ws == [~~~goal]) := by
  cases ws with
  | nil => rfl
  | cons w t =>
    cases t with
    | nil =>
      show bor (Nat.beq w.toNat goal.toNat) (Nat.beq w.toNat (~~~goal).toNat) = _
      rw [bor_eq, beq_word, beq_word]; simp
    | cons u t => simp [isGoalZ]

theorem tryZ_enc (extra : ℕ) (nextN : ℕ → List Z → Bool) (next : ℕ → List W → Bool)
    (hn : ∀ e l, nextN e (l.map enc) = next e l) (a b w : W) (r : List W) :
    tryZ (2 ^ 128) (2 ^ 128 - 1) extra nextN (cuts r).toNat (enc a) (enc b) (r.map enc) w.toNat =
      (((sep w ||| cuts r == -1) && next extra (w :: r)) ||
      ((extra != 0) && (((sep w ||| cuts r ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                         ((sep w ||| cuts r ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
      ((extra ≥ 2) && (sep w ||| cuts r ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))) := by
  have e1 : ((w.toNat, (sep w).toNat) :: r.map enc) = (w :: r).map enc := rfl
  have e2 : ((w.toNat, (sep w).toNat) :: enc a :: r.map enc) = (w :: a :: r).map enc := rfl
  have e3 : ((w.toNat, (sep w).toNat) :: enc b :: r.map enc) = (w :: b :: r).map enc := rfl
  have e4 : ((w.toNat, (sep w).toNat) :: enc a :: enc b :: r.map enc) = (w :: a :: b :: r).map enc := rfl
  have o1 : Nat.lor (sep w).toNat (cuts r).toNat = (sep w ||| cuts r).toNat := by simp
  have o2 : Nat.lor (sep w ||| cuts r).toNat (enc a).2 = (sep w ||| cuts r ||| sep a).toNat := by simp [enc]
  have o3 : Nat.lor (sep w ||| cuts r).toNat (enc b).2 = (sep w ||| cuts r ||| sep b).toNat := by simp [enc]
  have o4 : Nat.lor (sep w ||| cuts r ||| sep a).toNat (enc b).2 = (sep w ||| cuts r ||| sep a ||| sep b).toNat := by simp [enc]
  unfold tryZ
  simp only [st_eq, bor_eq, band_eq, bnot_eq]
  rw [sepN_enc, o1, o2, o3, o4, e1, e2, e3, e4, hn, hn, hn, hn, beq_full, beq_full, beq_full, beq_full]
  have hb : ∀ m : ℕ, Nat.beq (m + 1) 0 = false := fun _ => rfl
  have hl1 : Nat.ble 2 1 = false := rfl
  have hl2 : ∀ m : ℕ, Nat.ble 2 (m + 1 + 1) = true := fun m => by simp [Nat.ble_eq]
  cases extra with
  | zero => simp
  | succ m => cases m <;> simp [hb, hl1, hl2, Bool.or_assoc]

theorem dispZ_enc (extra : ℕ) (nextN : ℕ → List Z → Bool) (next : ℕ → List W → Bool)
    (hn : ∀ e l, nextN e (l.map enc) = next e l) (a b : W) (r : List W) :
    dispZ (2 ^ 128) (2 ^ 128 - 1) (2 ^ 256 - 1) extra nextN (enc a) (enc b) (r.map enc) = dispatch extra next a b r := by
  have a1 : Nat.land (enc a).1 (enc b).1 = (a &&& b).toNat := by simp [enc]
  have a2 : Nat.lor (enc a).1 (enc b).1 = (a ||| b).toNat := by simp [enc]
  have a3 : Nat.land (enc a).1 (Nat.sub (2 ^ 256 - 1) (enc b).1) = (a &&& ~~~b).toNat := by simp [enc]
  have a4 : Nat.land (enc b).1 (Nat.sub (2 ^ 256 - 1) (enc a).1) = (b &&& ~~~a).toNat := by simp [enc]
  unfold dispZ dispB
  simp only [st_eq, bor_eq]
  rw [cutsZ_enc, a1, a2, a3, a4, tryZ_enc extra nextN next hn, tryZ_enc extra nextN next hn,
    tryZ_enc extra nextN next hn, tryZ_enc extra nextN next hn]
  simp [dispatch, ops, Bool.or_assoc, BitVec.or_comm]

theorem optimizedZ_enc (k : ℕ) : ∀ (extra : ℕ) (ws : List W),
    optimizedZ (2 ^ 128) (2 ^ 128 - 1) (2 ^ 256 - 1) goal.toNat k extra (ws.map enc) = optimized k extra ws := by
  have gm : (2 ^ 128 - 1 : ℕ) = (~~~goal).toNat := by decide +kernel
  induction k with
  | zero =>
    intro extra ws
    show isGoalZ goal.toNat (2 ^ 128 - 1) (ws.map enc) = _
    rw [gm, isGoalZ_enc]; simp [optimized]
  | succ k ih =>
    intro extra ws
    rw [optimizedZ_succ, gm, isGoalZ_enc, pairs_map, List.any_map, ← gm]
    simp only [optimized]
    congr 1
    apply congrArg (fun f => List.any (pairs ws) f)
    funext p
    obtain ⟨a, b, r⟩ := p
    simpa using dispZ_enc extra _ _ ih a b r

theorem zipK_eq (P : ℕ) (ws : List ℕ) (k : List Z → Bool) :
    zipK P ws k = k (ws.map fun w => (w, sepN P w)) := by
  induction ws generalizing k with
  | nil => rfl
  | cons w t ih =>
    show st w (fun w' => st (sepN P w') fun s => zipK P t (fun r => k ((w', s) :: r))) = _
    rw [st_eq, st_eq, ih]; rfl

theorem searchZ_enc (n : ℕ) (inputs : List W) : searchZ n (inputs.map BitVec.toNat) = search n inputs := by
  have gm : (Nat.mul (Nat.sub (Nat.pow 2 128) 1) (Nat.pow 2 128)) = goal.toNat := by decide +kernel
  have hz : ((inputs.map BitVec.toNat).map fun w => (w, sepN (2 ^ 128) w)) = inputs.map enc := by
    rw [List.map_map]; apply List.map_congr_left; intro w _
    show (w.toNat, sepN (2 ^ 128) w.toNat) = enc w
    rw [sepN_enc]; rfl
  unfold searchZ search
  simp only [st_eq]
  rw [zipK_eq, gm]
  show ((List.map (fun w => (w, sepN (2 ^ 128) w)) (List.map BitVec.toNat inputs)).sublists.any _) = _
  rw [hz, List.sublists_map, List.any_map]
  apply congrArg (fun f => List.any inputs.sublists f)
  funext s
  simp only [Function.comp, forceL_eq, List.length_map, cutsZ_enc]
  rw [show Nat.sub (Nat.pow 2 128) 1 = 2 ^ 128 - 1 from rfl, show Nat.sub (Nat.pow 2 256) 1 = 2 ^ 256 - 1 from rfl,
    show Nat.pow 2 128 = 2 ^ 128 from rfl, beq_full, optimizedZ_enc, Bool.and_assoc]

theorem search_of_fast (n : ℕ) (inputs : List W) (h : searchZ n (inputs.map BitVec.toNat) = false) :
    search n inputs = false := by
  rw [← searchZ_enc]; exact h

def cP : ℕ := Nat.pow 2 128
def cM : ℕ := Nat.sub cP 1
def cF : ℕ := Nat.sub (Nat.pow 2 256) 1
def cG : ℕ := Nat.mul cM cP

def eqL (x y : List Z) : Bool :=
  List.rec (motive := fun _ => List Z → Bool)
    (fun y => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) y)
    (fun a _ ih y => List.rec (motive := fun _ => Bool) false
      (fun b t _ => band (Nat.beq a.1 b.1) (band (Nat.beq a.2 b.2) (ih t))) y) x y
def lookup (e : ℕ) (zs : List Z) (memo : List (ℕ × List Z)) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun m _ ih => bor (band (Nat.beq m.1 e) (eqL m.2 zs)) ih) memo
def optimizedM (P M F G : ℕ) (memo : List (ℕ × List Z)) (cut k : ℕ) : ℕ → List Z → Bool :=
  Nat.rec (motive := fun _ => ℕ → List Z → Bool) (fun _ zs => isGoalZ G M zs)
    (fun j ih extra zs => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (sufK zs (genK P M F extra ih)) (sufK zs (fastK P M F (ih 0)))
          (Nat.beq extra 0))
        true (isGoalZ G M zs))
      false (band (Nat.beq j cut) (lookup extra zs memo))) k
def zipMemo (P : ℕ) (mw : List (ℕ × List ℕ)) : (List (ℕ × List Z) → Bool) → Bool :=
  List.rec (motive := fun _ => (List (ℕ × List Z) → Bool) → Bool) (fun k => k [])
    (fun m _ ih k => st m.1 fun e => zipK P m.2 fun zs => ih (fun r => k ((e, zs) :: r))) mw
def anyRec (f : ℕ × List Z → Bool) (l : List (ℕ × List Z)) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun m _ ih => bor (f m) ih) l
def runG (mw : List (ℕ × List ℕ)) (cut k : ℕ) (group : List (ℕ × List ℕ)) : Bool :=
  st cP fun P => st cM fun M => st cF fun F => st cG fun G =>
    zipMemo P mw fun memo => zipMemo P group fun grp =>
      anyRec (fun m => optimizedM P M F G memo cut k m.1 m.2) grp
def runS (mw : List (ℕ × List ℕ)) (cut n : ℕ) (inputs : List ℕ) : Bool :=
  st cP fun P => st cM fun M => st cF fun F => st cG fun G =>
    zipMemo P mw fun memo => zipK P inputs fun zs => zs.sublists.any fun s0 => forceL s0 fun s =>
      decide (s.length ≤ n + 1) && (Nat.beq (cutsZ s) M && st (n + 1 - s.length) fun e => optimizedM P M F G memo cut n e s)
def zl (ws : List ℕ) : List Z := ws.map fun w => (w, sepN cP w)
def Dead (k e : ℕ) (ws : List ℕ) : Prop := optimizedZ cP cM cF cG k e (zl ws) = false

theorem eqL_eq : ∀ (x y : List Z), eqL x y = true → x = y := by
  intro x
  induction x with
  | nil =>
    intro y h
    cases y with
    | nil => rfl
    | cons b t => exact absurd (show false = true from h) (by decide)
  | cons a s ih =>
    intro y h
    cases y with
    | nil => exact absurd (show false = true from h) (by decide)
    | cons b t =>
      have h' : band (Nat.beq a.1 b.1) (band (Nat.beq a.2 b.2) (eqL s t)) = true := h
      rw [band_eq, band_eq] at h'
      simp only [Bool.and_eq_true] at h'
      obtain ⟨h1, h2, h3⟩ := h'
      rw [ih t h3, Prod.ext (Nat.eq_of_beq_eq_true h1) (Nat.eq_of_beq_eq_true h2)]

theorem lookup_mem (e : ℕ) (zs : List Z) : ∀ memo : List (ℕ × List Z), lookup e zs memo = true → (e, zs) ∈ memo := by
  intro memo
  induction memo with
  | nil => intro h; exact absurd (show false = true from h) (by decide)
  | cons m t ih =>
    intro h
    have h' : bor (band (Nat.beq m.1 e) (eqL m.2 zs)) (lookup e zs t) = true := h
    rw [bor_eq, band_eq] at h'
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h'
    rcases h' with ⟨h1, h2⟩ | h3
    · have hme : m = (e, zs) := Prod.ext (Nat.eq_of_beq_eq_true h1) (eqL_eq _ _ h2)
      rw [hme]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h3)

theorem optimizedM_eq (P M F G : ℕ) (memo : List (ℕ × List Z)) (cut : ℕ)
    (hm : ∀ m ∈ memo, optimizedZ P M F G (cut + 1) m.1 m.2 = false) :
    ∀ (k e : ℕ) (zs : List Z), optimizedM P M F G memo cut k e zs = optimizedZ P M F G k e zs := by
  intro k
  induction k with
  | zero => intro e zs; rfl
  | succ j ih =>
    intro e zs
    have hfun : optimizedM P M F G memo cut j = optimizedZ P M F G j := funext fun e => funext fun zs => ih e zs
    show Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (sufK zs (genK P M F e (optimizedM P M F G memo cut j)))
            (sufK zs (fastK P M F (optimizedM P M F G memo cut j 0))) (Nat.beq e 0))
          true (isGoalZ G M zs))
        false (band (Nat.beq j cut) (lookup e zs memo)) = optimizedZ P M F G (j + 1) e zs
    rw [hfun]
    cases hc : band (Nat.beq j cut) (lookup e zs memo) with
    | false => rfl
    | true =>
      rw [band_eq] at hc
      simp only [Bool.and_eq_true] at hc
      have hj := Nat.eq_of_beq_eq_true hc.1
      have hd := hm _ (lookup_mem e zs memo hc.2)
      subst hj
      exact hd.symm

theorem zipMemo_eq (P : ℕ) (mw : List (ℕ × List ℕ)) (k : List (ℕ × List Z) → Bool) :
    zipMemo P mw k = k (mw.map fun m => (m.1, m.2.map fun w => (w, sepN P w))) := by
  induction mw generalizing k with
  | nil => rfl
  | cons m t ih =>
    show st m.1 (fun e => zipK P m.2 fun zs => zipMemo P t (fun r => k ((e, zs) :: r))) = _
    rw [st_eq, zipK_eq, ih]; rfl

theorem anyRec_false (f : ℕ × List Z → Bool) : ∀ l : List (ℕ × List Z), anyRec f l = false → ∀ m ∈ l, f m = false := by
  intro l
  induction l with
  | nil => intro _ m hm; cases hm
  | cons a t ih =>
    intro h m hm
    have h' : bor (f a) (anyRec f t) = false := h
    rw [bor_eq] at h'
    simp only [Bool.or_eq_false_iff] at h'
    rcases List.mem_cons.mp hm with rfl | ht
    · exact h'.1
    · exact ih h'.2 m ht

theorem memo_dead (mw : List (ℕ × List ℕ)) (k : ℕ) (hm : ∀ m ∈ mw, Dead k m.1 m.2) :
    ∀ x ∈ (mw.map fun m => (m.1, m.2.map fun w => (w, sepN cP w))), optimizedZ cP cM cF cG k x.1 x.2 = false := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact hm y hy

theorem dead_group (mw : List (ℕ × List ℕ)) (cut k : ℕ) (group : List (ℕ × List ℕ))
    (hm : ∀ m ∈ mw, Dead (cut + 1) m.1 m.2) (h : runG mw cut k group = false) : ∀ m ∈ group, Dead k m.1 m.2 := by
  unfold runG at h
  simp only [st_eq, zipMemo_eq] at h
  intro m hmem
  have hd := anyRec_false _ _ h (m.1, m.2.map fun w => (w, sepN cP w)) (List.mem_map.mpr ⟨m, hmem, rfl⟩)
  rw [optimizedM_eq _ _ _ _ _ _ (memo_dead mw (cut + 1) hm)] at hd
  exact hd

theorem searchZ_c (n : ℕ) (inputs : List ℕ) : searchZ n inputs = ((zl inputs).sublists.any fun s =>
    decide (s.length ≤ n + 1) && (Nat.beq (cutsZ s) cM && optimizedZ cP cM cF cG n (n + 1 - s.length) s)) := by
  unfold searchZ
  simp only [st_eq, zipK_eq, forceL_eq]
  rfl

theorem search_of_run (mw : List (ℕ × List ℕ)) (cut n : ℕ) (inputs : List ℕ)
    (hm : ∀ m ∈ mw, Dead (cut + 1) m.1 m.2) (h : runS mw cut n inputs = false) : searchZ n inputs = false := by
  rw [searchZ_c]
  unfold runS at h
  simp only [st_eq, zipMemo_eq, zipK_eq, forceL_eq, optimizedM_eq _ _ _ _ _ _ (memo_dead mw (cut + 1) hm)] at h
  exact h

theorem all_nil {p : ℕ × List ℕ → Prop} : ∀ m ∈ ([] : List (ℕ × List ℕ)), p m := by
  intro m hm; cases hm

theorem all_append {p : ℕ × List ℕ → Prop} {l1 l2 : List (ℕ × List ℕ)} (h1 : ∀ m ∈ l1, p m) (h2 : ∀ m ∈ l2, p m) :
    ∀ m ∈ l1 ++ l2, p m := by
  intro m hm
  rcases List.mem_append.mp hm with h | h
  · exact h1 m h
  · exact h2 m h

def tbl : ℕ := Nat.lor (Nat.shiftLeft 0x0 64) 0xede100e1dd110011

def target (x : Fin 6 → Bool) : Bool :=
  Nat.testBit tbl (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

theorem bound_from_search (inputs : List W) (width : inputs.length = 6)
    (nd : inputs.Nodup) (reject : search 8 inputs = false)
    (sample : ∀ k : Fin 256,
      target (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x) :
    8 < binaryCost gs := by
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
  exact Bool.noConfusion (reject.symm.trans (search_complete ht 8 inputs nd (lift low run)))

def rows : List W := [(0x718f0e1e1e2512f9#64 ++ 0xdc38c7870f0f1289#64 ++ 0x31c70f0e0e000009#64 ++ 0xfc18e38787070000#64 : BitVec 256), (0x3c17e02d8d8a241c#64 ++ 0x1b1e0bf016c6c512#64 ++ 0x3e07f00f8f80000e#64 ++ 0x1f1f03f807c7c000#64 : BitVec 256), (0xab66dd4ff01cf14f#64 ++ 0xa055b36ea7f80e78#64 ++ 0x3fc7ff0ff01cf14f#64 ++ 0xe01fe3ff87f80e78#64 : BitVec 256), (0xc002448b7b6049ef#64 ++ 0xf6e0012245bdb024#64 ++ 0xc000000fffe0000f#64 ++ 0xffe0000007fff000#64 : BitVec 256), (0xfff80006d6bf0003#64 ++ 0x6d7ffc00036b5f80#64 ++ 0xfff8000fffff000f#64 ++ 0xfffffc0007ffff80#64 : BitVec 256), (0xd6fb77f04010818e#64 ++ 0xffeb7dbbf8200840#64 ++ 0xfffffff00000008f#64 ++ 0xfffffffff8000000#64 : BitVec 256)]

def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [11, 7]⟩, ⟨.or, [11, 7]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [15, 9]⟩], 16⟩

def x0 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x718f0e1e1e2512f9) 64) 0xdc38c7870f0f1289) 64) 0x31c70f0e0e000009) 64) 0xfc18e38787070000
def x1 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3c17e02d8d8a241c) 64) 0x1b1e0bf016c6c512) 64) 0x3e07f00f8f80000e) 64) 0x1f1f03f807c7c000
def x2 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xab66dd4ff01cf14f) 64) 0xa055b36ea7f80e78) 64) 0x3fc7ff0ff01cf14f) 64) 0xe01fe3ff87f80e78
def x3 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xc002448b7b6049ef) 64) 0xf6e0012245bdb024) 64) 0xc000000fffe0000f) 64) 0xffe0000007fff000
def x4 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfff80006d6bf0003) 64) 0x6d7ffc00036b5f80) 64) 0xfff8000fffff000f) 64) 0xfffffc0007ffff80
def x5 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xd6fb77f04010818e) 64) 0xffeb7dbbf8200840) 64) 0xfffffff00000008f) 64) 0xfffffffff8000000
def x6 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3c15a024848a2410) 64) 0x91e0ad012424512) 64) 0x3e07f00000000000) 64) 0x1f03f800000000
def x7 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x41880e12122512e1) 64) 0xc420c40709091289) 64) 0x1c00f0000000001) 64) 0xe000e00780000000
def x8 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xc000000252200003) 64) 0x6460000001291000) 64) 0xc000000fffe0000f) 64) 0xffe0000007fff000
def x9 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2904880fb00c7041) 64) 0x14824407d80638) 64) 0xff01cf140) 64) 0x7f80e78
def x10 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x549922b000000080) 64) 0x5faa4c9158000000) 64) 0xc03800f000000080) 64) 0x1fe01c0078000000
def x11 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x7d9fee3f9faf36fd) 64) 0xdf3ecff71fcfd79b) 64) 0x3fc7ff0f8f80000f) 64) 0xff1fe3ff87c7c000
def x12 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3c100004848a0000) 64) 0x91e080002424500) 64) 0x3e00000f8f80000e) 64) 0x1f1f000007c7c000
def x13 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfc17e4afffea6dff) 64) 0xfffe0bf257fff536) 64) 0xfe07f00fffe0000f) 64) 0xffff03f807fff000
def x14 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xc0000482726049e3) 64) 0xe4e0000241393024) 64) 0xc000000070600001) 64) 0xe0e0000000383000
def x15 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x7e0290900241c) 64) 0x120003f014848012) 64) 0x7f00000000000) 64) 0x3f800000000
def x16 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x318d0a1404051210) 64) 0x818c6850a020289) 64) 0x31c70f0000000000) 64) 0x18e38780000000
def x17 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfffa448fffff49ef) 64) 0xfffffd2247ffffa4) 64) 0xfff8000fffff000f) 64) 0xfffffc0007ffff80
def x18 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x70e18080012f8) 64) 0x900003870c040009) 64) 0x70f0000000000) 64) 0x38780000000
def x19 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3ff80004849f0000) 64) 0x91ffc0002424f80) 64) 0x3ff80000001f0000) 64) 0x1ffc0000000f80
def x20 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xeb66ddcffb7cf9ef) 64) 0xf6f5b36ee7fdbe7c) 64) 0xffc7ff0ffffcf14f) 64) 0xffffe3ff87fffe78
def x21 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x141120200d820410) 64) 0x1b0a08901006c102) 64) 0xf800000) 64) 0x1f0000000007c000
def x22 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2804800d8d8a2410) 64) 0x14024006c6c512) 64) 0xf8f800000) 64) 0x7c7c000
def x23 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xd6fb77fb7b70c9ef) 64) 0xffeb7dbbfdbdb864) 64) 0xffffffffffe0008f) 64) 0xfffffffffffff000
def x24 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xf18f4e9f7f655bff) 64) 0xfef8c7a74fbfb2ad) 64) 0xf1c70f0fffe0000f) 64) 0xfff8e38787fff000
def x25 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x7188000616250001) 64) 0x4c38c400030b1280) 64) 0x31c0000e0e000009) 64) 0xfc18e00007070000
def x26 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xffffe02fdfbf241f) 64) 0x7f7ffff017efdf92) 64) 0xfffff00fffff000f) 64) 0xfffffff807ffff80
def x27 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x8e700000c09a0002) 64) 0x2147380000604d00) 64) 0xce380001f1ff0006) 64) 0x3e71c0000f8ff80
def x28 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xc10e021818a2404) 64) 0x306087010c0c512) 64) 0xe00f00181800006) 64) 0x307007800c0c000
def x29 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2b649944801cb000) 64) 0x15b24ca2400e58) 64) 0x3fc7ff00001cf140) 64) 0x1fe3ff80000e78
def x30 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xffff0e1edebf12fb) 64) 0xfd7fff870f6f5f89) 64) 0xffff0f0fffff000f) 64) 0xffffff8787ffff80
def x31 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xbf77fd6ffd9ef55f) 64) 0xbb5fbbfeb7fecf7a) 64) 0x3fc7ff0fff9cf14f) 64) 0xff1fe3ff87ffce78
def x32 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfefff7fdcd9aa59e) 64) 0xffff7ffbfee6cd52) 64) 0xffffffff8f80008f) 64) 0xffffffffffc7c000
def x33 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2806c00d8008200c) 64) 0x14036006c00410) 64) 0x3e07f00f8000000e) 64) 0x1f03f807c00000
def x34 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x141360200000000c) 64) 0x1b0a09b010000000) 64) 0x3e07f0000000000e) 64) 0x1f1f03f800000000
def x35 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfffedd4ff6bff14f) 64) 0xed7fff6ea7fb5ff8) 64) 0xffffff0ffffff14f) 64) 0xffffffff87fffff8
def x36 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfffb77f6d6bf818f) 64) 0xfffffdbbfb6b5fc0) 64) 0xffffffffffff008f) 64) 0xffffffffffffff80
def x37 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x400000800b6008a0) 64) 0x56a000004005b004) 64) 0xc00000000fe00000) 64) 0x1fe000000007f000
def x38 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3007000c0c000018) 64) 0x1818038006060000) 64) 0x3007000e0e000008) 64) 0x1c18038007070000
def x39 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x508902100e2102b0) 64) 0x5c28448108071081) 64) 0xe000000) 64) 0x1c00000000070000
def x40 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2104080e1e251271) 64) 0x108204070f1289) 64) 0xe0e000000) 64) 0x7070000
def x41 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x5498000006a30000) 64) 0x4d2a4c0000035180) 64) 0xc03800000fe30000) 64) 0x1fe01c000007f180
def x42 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2900000696af0001) 64) 0x148000034b5780) 64) 0xfffff0000) 64) 0x7ffff80
def x43 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x16f9337000108000) 64) 0x90b7c99b8000840) 64) 0x3ffffff000000080) 64) 0x1ffffff8000000
def x44 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfbefdf5ffe3df3ff) 64) 0xfc7df7efafff1ef9) 64) 0x3fc7ff0ffe1cf14f) 64) 0xfc1fe3ff87ff0e78
def x45 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xf7ff7ffe5e3593ff) 64) 0xfffbffbfff2f1ac9) 64) 0xfffffffe0e00008f) 64) 0xffffffffff070000
def x46 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x4002040a1a2000e9) 64) 0xd4200102050d1000) 64) 0xe0e000009) 64) 0xfc00000007070000
def x47 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xb3b604861) 64) 0x59db024) 64) 0xfffe00000) 64) 0x7fff000
def x48 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x8000408161404906) 64) 0x22c0002040b0a024) 64) 0xc0000001f1e00006) 64) 0x3e0000000f8f000
def x49 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfffffffff01cf1cf) 64) 0xfffffffffff80e78) 64) 0xfffffffff01cf1cf) 64) 0xfffffffffff80e78
def x50 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x6dd492000f14c) 64) 0x8000036ea4900078) 64) 0x7ff000000f140) 64) 0x3ff80000078
def x51 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x377f00000818c) 64) 0x928001bbf8000040) 64) 0x7fff000000080) 64) 0x3fff8000000
def x52 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x83601d427014d143) 64) 0xa041b00ea1380a68) 64) 0x1c00f00701cf141) 64) 0xe000e00780380e78
def x53 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xc2e817d040108182) 64) 0xe4e1740be8200840) 64) 0xc1f80ff000000081) 64) 0xe0e0fc07f8000000
def x54 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xab600006d01c0003) 64) 0x2055b00003680e00) 64) 0x3fc0000ff01c000f) 64) 0xe01fe00007f80e00
def x55 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xd6f8000040100002) 64) 0x6d6b7c0000200800) 64) 0xfff800000000000f) 64) 0xfffffc0000000000
def x56 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x8002440b7000414f) 64) 0xa040012205b80020) 64) 0xff000000f) 64) 0xe000000007f80000
def x57 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x21060c0e10041049) 64) 0x8010830607080208) 64) 0x31c70f0e00000009) 64) 0xe018e38787000000
def x58 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x508b061000000088) 64) 0xdc28458308000000) 64) 0x31c70f0000000009) 64) 0xfc18e38780000000
def x59 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x24489294049ec) 64) 0x928001224494a024) 64) 0x0) 64) 0x0
def x60 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x826255404010810e) 64) 0xa041312aa0200840) 64) 0x3fc7ff000000000f) 64) 0xe01fe3ff80000000
def x61 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x240090900000c) 64) 0x1200012004848000) 64) 0xf8f80000e) 64) 0x1f00000007c7c000
def x62 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xc3e8000252350003) 64) 0x6461f40001291a80) 64) 0xc1f80000707f0001) 64) 0xe0e0fc0000383f80
def x63 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xc26255cb7b70c9ef) 64) 0xf6e1312ae5bdb864) 64) 0xffc7ff0fffe0000f) 64) 0xffffe3ff87fff000
def x64 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3c15a02d8d8a2410) 64) 0x1b1e0ad016c6c512) 64) 0xf8f800000) 64) 0x1f00000007c7c000
def x65 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xbe77f56dcd9aa51e) 64) 0xbb5f3bfab6e6cd52) 64) 0x3fc7ff0f8f80000f) 64) 0xff1fe3ff87c7c000
def x66 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x8260000040100002) 64) 0x2041300000200800) 64) 0x3fc000000000000f) 64) 0xe01fe00000000000
def x67 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x240000000000c) 64) 0x12000000000) 64) 0x3e07f0000000000e) 64) 0x1f03f800000000
def x68 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2040000000008) 64) 0x8000010200000000) 64) 0x31c70f0000000009) 64) 0xe018e38780000000
def x69 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x4000008b3b6048e1) 64) 0x56a00000459db024) 64) 0xc000000fffe00000) 64) 0x1fe0000007fff000
def x70 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x260114000108000) 64) 0x13008a0000840) 64) 0x3fc7ff0000000000) 64) 0x1fe3ff80000000
def x71 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x7d98000696af0001) 64) 0x4d3ecc00034b5780) 64) 0xc038000fffff0000) 64) 0x1fe01c0007ffff80
def x72 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x8260154040108102) 64) 0xa041300aa0200840) 64) 0x1c00f0000000001) 64) 0xe000e00780000000
def x73 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3c17e4adadca6dfc) 64) 0x9b9e0bf256d6e536) 64) 0x3e07f00f8f80000e) 64) 0x1f1f03f807c7c000
def x74 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x718f4e9f3f655bfd) 64) 0xdeb8c7a74f9fb2ad) 64) 0x31c70f0e0e000009) 64) 0xfc18e38787070000
def x75 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xab649946d01cb003) 64) 0x2055b24ca3680e58) 64) 0x3fc7ff0ff01cf14f) 64) 0xe01fe3ff87f80e78
def x76 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0) 64) 0x0) 64) 0x0) 64) 0x0
def x77 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x8a60d141e018e106) 64) 0x20453068a0f00c70) 64) 0xe00f001f01cf146) 64) 0x7007800f80e78
def x78 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x867071e040108106) 64) 0x23c33838f0200840) 64) 0xce38f0f000000086) 64) 0x3e71c7878000000
def x79 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xc00244804000018e) 64) 0xf6e0012240200000) 64) 0xc00000000000000f) 64) 0xffe0000000000000

def rowsN : List ℕ := [x0, x1, x2, x3, x4, x5]

theorem rows_nat : rows.map BitVec.toNat = rowsN := by
  decide +kernel

def g1 : List (ℕ × List ℕ) := [(1, [x6, x1, x3, x0, x2, x4, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1 : ∀ m ∈ g1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1 all_nil (by decide +kernel)

def g2 : List (ℕ × List ℕ) := [(2, [x7, x1, x2, x3, x4, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2 : ∀ m ∈ g2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2 all_nil (by decide +kernel)

def g3 : List (ℕ × List ℕ) := [(2, [x8, x3, x0, x1, x2, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3 : ∀ m ∈ g3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3 all_nil (by decide +kernel)

def g4 : List (ℕ × List ℕ) := [(1, [x8, x3, x4, x0, x1, x2, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4 : ∀ m ∈ g4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4 all_nil (by decide +kernel)

def g5 : List (ℕ × List ℕ) := [(2, [x9, x2, x0, x1, x3, x4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5 : ∀ m ∈ g5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5 all_nil (by decide +kernel)

def g6 : List (ℕ × List ℕ) := [(2, [x10, x5, x0, x1, x3, x4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6 : ∀ m ∈ g6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6 all_nil (by decide +kernel)

def g7 : List (ℕ × List ℕ) := [(1, [x11, x0, x1, x2, x3, x4, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7 : ∀ m ∈ g7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7 all_nil (by decide +kernel)

def g8 : List (ℕ × List ℕ) := [(1, [x12, x1, x4, x0, x2, x3, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8 : ∀ m ∈ g8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8 all_nil (by decide +kernel)

def g9 : List (ℕ × List ℕ) := [(1, [x13, x1, x3, x0, x2, x4, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9 : ∀ m ∈ g9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9 all_nil (by decide +kernel)

def g10 : List (ℕ × List ℕ) := [(1, [x7, x0, x1, x2, x3, x4, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10 : ∀ m ∈ g10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10 all_nil (by decide +kernel)

def g11 : List (ℕ × List ℕ) := [(1, [x14, x1, x3, x0, x2, x4, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11 : ∀ m ∈ g11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11 all_nil (by decide +kernel)

def g12 : List (ℕ × List ℕ) := [(1, [x15, x1, x4, x0, x2, x3, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12 : ∀ m ∈ g12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12 all_nil (by decide +kernel)

def g13 : List (ℕ × List ℕ) := [(1, [x16, x0, x3, x1, x2, x4, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13 : ∀ m ∈ g13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13 all_nil (by decide +kernel)

def g14 : List (ℕ × List ℕ) := [(1, [x17, x3, x4, x0, x1, x2, x5]), (1, [x18, x0, x4, x1, x2, x3, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14 : ∀ m ∈ g14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14 all_nil (by decide +kernel)

def g15 : List (ℕ × List ℕ) := [(1, [x19, x3, x4, x0, x1, x2, x5]), (1, [x20, x2, x3, x0, x1, x4, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15 : ∀ m ∈ g15, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15 all_nil (by decide +kernel)

def g16 : List (ℕ × List ℕ) := [(1, [x21, x1, x2, x0, x3, x4, x5]), (1, [x22, x1, x5, x0, x2, x3, x4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16 : ∀ m ∈ g16, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16 all_nil (by decide +kernel)

def g17 : List (ℕ × List ℕ) := [(1, [x23, x3, x5, x0, x1, x2, x4]), (1, [x24, x0, x3, x1, x2, x4, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17 : ∀ m ∈ g17, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17 all_nil (by decide +kernel)

def g18 : List (ℕ × List ℕ) := [(1, [x10, x2, x5, x0, x1, x3, x4]), (1, [x9, x2, x5, x0, x1, x3, x4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18 : ∀ m ∈ g18, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18 all_nil (by decide +kernel)

def g19 : List (ℕ × List ℕ) := [(1, [x25, x0, x4, x1, x2, x3, x5]), (1, [x26, x1, x4, x0, x2, x3, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19 : ∀ m ∈ g19, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19 all_nil (by decide +kernel)

def g20 : List (ℕ × List ℕ) := [(1, [x27, x0, x4, x1, x2, x3, x5]), (1, [x28, x0, x1, x2, x3, x4, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20 : ∀ m ∈ g20, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20 all_nil (by decide +kernel)

def g21 : List (ℕ × List ℕ) := [(1, [x29, x2, x3, x0, x1, x4, x5]), (1, [x30, x0, x4, x1, x2, x3, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21 : ∀ m ∈ g21, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21 all_nil (by decide +kernel)

def g22 : List (ℕ × List ℕ) := [(1, [x31, x1, x2, x0, x3, x4, x5]), (1, [x32, x1, x5, x0, x2, x3, x4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22 : ∀ m ∈ g22, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22 all_nil (by decide +kernel)

def g23 : List (ℕ × List ℕ) := [(1, [x33, x1, x2, x0, x3, x4, x5]), (1, [x34, x1, x5, x0, x2, x3, x4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23 : ∀ m ∈ g23, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23 all_nil (by decide +kernel)

def g24 : List (ℕ × List ℕ) := [(1, [x35, x2, x4, x0, x1, x3, x5]), (1, [x36, x4, x5, x0, x1, x2, x3])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24 : ∀ m ∈ g24, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24 all_nil (by decide +kernel)

def g25 : List (ℕ × List ℕ) := [(1, [x37, x2, x3, x0, x1, x4, x5]), (1, [x38, x0, x1, x2, x3, x4, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25 : ∀ m ∈ g25, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25 all_nil (by decide +kernel)

def g26 : List (ℕ × List ℕ) := [(1, [x39, x0, x2, x1, x3, x4, x5]), (1, [x40, x0, x5, x1, x2, x3, x4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26 : ∀ m ∈ g26, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26 all_nil (by decide +kernel)

def g27 : List (ℕ × List ℕ) := [(1, [x41, x2, x4, x0, x1, x3, x5]), (1, [x42, x4, x5, x0, x1, x2, x3])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27 : ∀ m ∈ g27, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27 all_nil (by decide +kernel)

def g28 : List (ℕ × List ℕ) := [(1, [x43, x3, x5, x0, x1, x2, x4]), (1, [x44, x0, x2, x1, x3, x4, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28 : ∀ m ∈ g28, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28 all_nil (by decide +kernel)

def g29 : List (ℕ × List ℕ) := [(1, [x45, x0, x5, x1, x2, x3, x4]), (1, [x46, x0, x3, x1, x2, x4, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29 : ∀ m ∈ g29, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29 all_nil (by decide +kernel)

def g30 : List (ℕ × List ℕ) := [(1, [x47, x3, x5, x0, x1, x2, x4]), (1, [x48, x0, x3, x1, x2, x4, x5]), (1, [x49, x2, x5, x0, x1, x3, x4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30 : ∀ m ∈ g30, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30 all_nil (by decide +kernel)

def g31 : List (ℕ × List ℕ) := [(1, [x50, x2, x4, x0, x1, x3, x5]), (1, [x51, x4, x5, x0, x1, x2, x3]), (1, [x52, x1, x2, x0, x3, x4, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31 : ∀ m ∈ g31, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31 all_nil (by decide +kernel)

def g32 : List (ℕ × List ℕ) := [(1, [x53, x1, x5, x0, x2, x3, x4]), (1, [x54, x2, x4, x0, x1, x3, x5]), (1, [x55, x4, x5, x0, x1, x2, x3])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32 : ∀ m ∈ g32, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32 all_nil (by decide +kernel)

def g33 : List (ℕ × List ℕ) := [(1, [x56, x2, x3, x0, x1, x4, x5]), (1, [x57, x0, x2, x1, x3, x4, x5]), (1, [x58, x0, x5, x1, x2, x3, x4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33 : ∀ m ∈ g33, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33 all_nil (by decide +kernel)

def g34 : List (ℕ × List ℕ) := [(2, [x59, x3, x60, x0, x1])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34 : ∀ m ∈ g34, Dead 6 m.1 m.2 :=
  dead_group [] 0 6 g34 all_nil (by decide +kernel)

def g35 : List (ℕ × List ℕ) := [(1, [x61, x1, x3, x60, x0, x4]), (2, [x11, x1, x60, x3, x4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35 : ∀ m ∈ g35, Dead 6 m.1 m.2 :=
  dead_group [] 0 6 g35 all_nil (by decide +kernel)

def g36 : List (ℕ × List ℕ) := [(1, [x59, x3, x4, x60, x0, x1]), (1, [x62, x1, x4, x60, x0, x3]), (1, [x6, x1, x3, x60, x0, x4]), (2, [x7, x1, x60, x3, x4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36 : ∀ m ∈ g36, Dead 6 m.1 m.2 :=
  dead_group [] 0 6 g36 all_nil (by decide +kernel)

def g37 : List (ℕ × List ℕ) := [(2, [x8, x3, x60, x0, x1]), (1, [x11, x0, x1, x60, x3, x4]), (1, [x8, x3, x4, x60, x0, x1]), (1, [x12, x1, x4, x60, x0, x3]), (1, [x63, x60, x3, x0, x1, x4]), (1, [x64, x60, x1, x0, x3, x4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37 : ∀ m ∈ g37, Dead 6 m.1 m.2 :=
  dead_group [] 0 6 g37 all_nil (by decide +kernel)

def g38 : List (ℕ × List ℕ) := [(1, [x65, x60, x1, x0, x3, x4]), (1, [x7, x0, x1, x60, x3, x4]), (1, [x13, x1, x3, x60, x0, x4]), (1, [x14, x1, x3, x60, x0, x4]), (1, [x66, x60, x4, x0, x1, x3]), (1, [x15, x1, x4, x60, x0, x3]), (1, [x17, x3, x4, x60, x0, x1]), (1, [x67, x60, x1, x0, x3, x4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38 : ∀ m ∈ g38, Dead 6 m.1 m.2 :=
  dead_group [] 0 6 g38 all_nil (by decide +kernel)

def g39 : List (ℕ × List ℕ) := [(1, [x16, x0, x3, x60, x1, x4]), (1, [x68, x60, x0, x1, x3, x4]), (1, [x18, x0, x4, x60, x1, x3]), (1, [x69, x60, x3, x0, x1, x4]), (1, [x19, x3, x4, x60, x0, x1]), (1, [x24, x0, x3, x60, x1, x4]), (1, [x28, x0, x1, x60, x3, x4]), (1, [x70, x60, x3, x0, x1, x4]), (1, [x71, x60, x4, x0, x1, x3]), (1, [x72, x60, x1, x0, x3, x4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39 : ∀ m ∈ g39, Dead 6 m.1 m.2 :=
  dead_group [] 0 6 g39 all_nil (by decide +kernel)

def g40 : List (ℕ × List ℕ) := [(1, [x25, x0, x4, x60, x1, x3])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40 : ∀ m ∈ g40, Dead 6 m.1 m.2 :=
  dead_group [] 0 6 g40 all_nil (by decide +kernel)

def g41 : List (ℕ × List ℕ) := [(3, [x60, x0, x1, x3, x4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41 : ∀ m ∈ g41, Dead 7 m.1 m.2 :=
  dead_group (g34 ++ (g35 ++ (g36 ++ (g37 ++ (g38 ++ (g39 ++ g40)))))) 5 7 g41 (all_append d34 (all_append d35 (all_append d36 (all_append d37 (all_append d38 (all_append d39 d40)))))) (by decide +kernel)

def g42 : List (ℕ × List ℕ) := [(2, [x60, x59, x3, x0, x1]), (1, [x61, x1, x59, x0, x2, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42 : ∀ m ∈ g42, Dead 6 m.1 m.2 :=
  dead_group [] 0 6 g42 all_nil (by decide +kernel)

def g43 : List (ℕ × List ℕ) := [(1, [x11, x1, x59, x3, x2, x5]), (1, [x60, x2, x59, x3, x0, x1]), (1, [x60, x5, x59, x3, x0, x1]), (1, [x73, x59, x3, x0, x2, x5]), (0, [x73, x59, x1, x3, x0, x2, x5]), (1, [x6, x1, x59, x0, x2, x5]), (1, [x7, x1, x59, x3, x2, x5]), (1, [x74, x59, x3, x1, x2, x5]), (1, [x75, x59, x3, x0, x1, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d43 : ∀ m ∈ g43, Dead 6 m.1 m.2 :=
  dead_group [] 0 6 g43 all_nil (by decide +kernel)

def g44 : List (ℕ × List ℕ) := [(2, [x59, x3, x0, x1, x2, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44 : ∀ m ∈ g44, Dead 7 m.1 m.2 :=
  dead_group (g42 ++ g43) 5 7 g44 (all_append d42 d43) (by decide +kernel)

def g45 : List (ℕ × List ℕ) := [(1, [x76, x60, x0, x1, x3, x4]), (2, [x60, x0, x1, x3, x4]), (1, [x60, x60, x0, x1, x3, x4]), (1, [x21, x1, x60, x0, x3, x4]), (1, [x20, x3, x60, x0, x1, x4]), (1, [x59, x3, x60, x2, x0, x1]), (1, [x29, x3, x60, x0, x1, x4]), (1, [x33, x1, x60, x0, x3, x4]), (1, [x11, x1, x60, x2, x3, x4]), (1, [x35, x4, x60, x0, x1, x3]), (1, [x39, x0, x60, x1, x3, x4]), (1, [x37, x3, x60, x0, x1, x4]), (1, [x31, x1, x60, x0, x3, x4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45 : ∀ m ∈ g45, Dead 6 m.1 m.2 :=
  dead_group [] 0 6 g45 all_nil (by decide +kernel)

def g46 : List (ℕ × List ℕ) := [(1, [x44, x0, x60, x1, x3, x4]), (1, [x41, x4, x60, x0, x1, x3]), (1, [x50, x4, x60, x0, x1, x3]), (1, [x57, x0, x60, x1, x3, x4]), (1, [x54, x4, x60, x0, x1, x3]), (1, [x52, x1, x60, x0, x3, x4]), (1, [x77, x0, x60, x1, x3, x4]), (1, [x56, x3, x60, x0, x1, x4]), (1, [x7, x1, x60, x2, x3, x4]), (1, [x8, x3, x60, x2, x0, x1])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46 : ∀ m ∈ g46, Dead 6 m.1 m.2 :=
  dead_group [] 0 6 g46 all_nil (by decide +kernel)

def g47 : List (ℕ × List ℕ) := [(2, [x60, x2, x0, x1, x3, x4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47 : ∀ m ∈ g47, Dead 7 m.1 m.2 :=
  dead_group (g45 ++ g46) 5 7 g47 (all_append d45 d46) (by decide +kernel)

def g48 : List (ℕ × List ℕ) := [(1, [x76, x60, x0, x1, x3, x4]), (2, [x60, x0, x1, x3, x4]), (1, [x60, x60, x0, x1, x3, x4]), (1, [x22, x1, x60, x0, x3, x4]), (1, [x23, x3, x60, x0, x1, x4]), (1, [x59, x3, x60, x5, x0, x1]), (1, [x43, x3, x60, x0, x1, x4]), (1, [x34, x1, x60, x0, x3, x4]), (1, [x11, x1, x60, x5, x3, x4]), (1, [x36, x4, x60, x0, x1, x3]), (1, [x40, x0, x60, x1, x3, x4]), (1, [x47, x3, x60, x0, x1, x4]), (1, [x32, x1, x60, x0, x3, x4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48 : ∀ m ∈ g48, Dead 6 m.1 m.2 :=
  dead_group [] 0 6 g48 all_nil (by decide +kernel)

def g49 : List (ℕ × List ℕ) := [(1, [x45, x0, x60, x1, x3, x4]), (1, [x42, x4, x60, x0, x1, x3]), (1, [x51, x4, x60, x0, x1, x3]), (1, [x58, x0, x60, x1, x3, x4]), (1, [x55, x4, x60, x0, x1, x3]), (1, [x53, x1, x60, x0, x3, x4]), (1, [x78, x0, x60, x1, x3, x4]), (1, [x79, x3, x60, x0, x1, x4]), (1, [x7, x1, x60, x5, x3, x4]), (1, [x8, x3, x60, x5, x0, x1])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49 : ∀ m ∈ g49, Dead 6 m.1 m.2 :=
  dead_group [] 0 6 g49 all_nil (by decide +kernel)

def g50 : List (ℕ × List ℕ) := [(2, [x60, x5, x0, x1, x3, x4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d50 : ∀ m ∈ g50, Dead 7 m.1 m.2 :=
  dead_group (g48 ++ g49) 5 7 g50 (all_append d48 d49) (by decide +kernel)

def g51 : List (ℕ × List ℕ) := [(1, [x60, x61, x1, x3, x0, x4]), (1, [x59, x61, x1, x0, x2, x5]), (1, [x11, x61, x3, x2, x4, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51 : ∀ m ∈ g51, Dead 6 m.1 m.2 :=
  dead_group [] 0 6 g51 all_nil (by decide +kernel)

def g52 : List (ℕ × List ℕ) := [(1, [x13, x61, x0, x2, x4, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52 : ∀ m ∈ g52, Dead 6 m.1 m.2 :=
  dead_group [] 0 6 g52 all_nil (by decide +kernel)

def g53 : List (ℕ × List ℕ) := [(1, [x61, x1, x3, x0, x2, x4, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53 : ∀ m ∈ g53, Dead 7 m.1 m.2 :=
  dead_group (g51 ++ g52) 5 7 g53 (all_append d51 d52) (by decide +kernel)

def g54 : List (ℕ × List ℕ) := [(2, [x60, x11, x1, x3, x4]), (1, [x61, x3, x11, x2, x4, x5]), (1, [x59, x3, x11, x1, x2, x5]), (1, [x62, x4, x11, x2, x3, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54 : ∀ m ∈ g54, Dead 6 m.1 m.2 :=
  dead_group [] 0 6 g54 all_nil (by decide +kernel)

def g55 : List (ℕ × List ℕ) := [(2, [x11, x1, x2, x3, x4, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55 : ∀ m ∈ g55, Dead 7 m.1 m.2 :=
  dead_group g54 5 7 g55 d54 (by decide +kernel)

def g56 : List (ℕ × List ℕ) := [(1, [x60, x59, x3, x4, x0, x1]), (1, [x19, x59, x0, x1, x2, x5]), (0, [x11, x1, x59, x3, x4, x2, x5]), (1, [x8, x59, x0, x1, x2, x5]), (0, [x62, x1, x59, x3, x0, x2, x5]), (0, [x61, x1, x59, x4, x0, x2, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56 : ∀ m ∈ g56, Dead 6 m.1 m.2 :=
  dead_group [] 0 6 g56 all_nil (by decide +kernel)

def g57 : List (ℕ × List ℕ) := [(1, [x59, x3, x4, x0, x1, x2, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57 : ∀ m ∈ g57, Dead 7 m.1 m.2 :=
  dead_group g56 5 7 g57 d56 (by decide +kernel)

def g58 : List (ℕ × List ℕ) := [(1, [x60, x62, x1, x4, x0, x3])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58 : ∀ m ∈ g58, Dead 6 m.1 m.2 :=
  dead_group [] 0 6 g58 all_nil (by decide +kernel)

def g59 : List (ℕ × List ℕ) := [(1, [x62, x1, x4, x0, x2, x3, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59 : ∀ m ∈ g59, Dead 7 m.1 m.2 :=
  dead_group g58 5 7 g59 d58 (by decide +kernel)

def g60 : List (ℕ × List ℕ) := [(1, [x60, x60, x0, x1, x3, x4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60 : ∀ m ∈ g60, Dead 6 m.1 m.2 :=
  dead_group [] 0 6 g60 all_nil (by decide +kernel)

def g61 : List (ℕ × List ℕ) := [(1, [x60, x2, x5, x0, x1, x3, x4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d61 : ∀ m ∈ g61, Dead 7 m.1 m.2 :=
  dead_group g60 5 7 g61 d60 (by decide +kernel)

def g62 : List (ℕ × List ℕ) := [(3, [x0, x1, x2, x3, x4, x5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d62 : ∀ m ∈ g62, Dead 8 m.1 m.2 :=
  dead_group (g1 ++ (g2 ++ (g3 ++ (g4 ++ (g5 ++ (g6 ++ (g7 ++ (g8 ++ (g9 ++ (g10 ++ (g11 ++ (g12 ++ (g13 ++ (g14 ++ (g15 ++ (g16 ++ (g17 ++ (g18 ++ (g19 ++ (g20 ++ (g21 ++ (g22 ++ (g23 ++ (g24 ++ (g25 ++ (g26 ++ (g27 ++ (g28 ++ (g29 ++ (g30 ++ (g31 ++ (g32 ++ (g33 ++ (g41 ++ (g44 ++ (g47 ++ (g50 ++ (g53 ++ (g55 ++ (g57 ++ (g59 ++ g61))))))))))))))))))))))))))))))))))))))))) 6 8 g62 (all_append d1 (all_append d2 (all_append d3 (all_append d4 (all_append d5 (all_append d6 (all_append d7 (all_append d8 (all_append d9 (all_append d10 (all_append d11 (all_append d12 (all_append d13 (all_append d14 (all_append d15 (all_append d16 (all_append d17 (all_append d18 (all_append d19 (all_append d20 (all_append d21 (all_append d22 (all_append d23 (all_append d24 (all_append d25 (all_append d26 (all_append d27 (all_append d28 (all_append d29 (all_append d30 (all_append d31 (all_append d32 (all_append d33 (all_append d41 (all_append d44 (all_append d47 (all_append d50 (all_append d53 (all_append d55 (all_append d57 (all_append d59 d61))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rejectN : searchZ 8 rowsN = false :=
  search_of_run g62 7 8 rowsN d62 (by decide +kernel)

theorem reject : search 8 rows = false :=
  search_of_fast 8 rows (by rw [rows_nat]; exact rejectN)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem witness_ok : ∀ x : Fin 6 → Bool, Circuit.eval witness (List.ofFn x) = target x := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_ok : ∀ k : Fin 256, target (fun i => (rows.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
  decide +kernel

def Below (w v : List Bool) : Prop :=
  w.length = v.length ∧ ∀ i, w.getD i false = true → v.getD i false = true

def plain (g : Gate) : Prop := g.op = GateOp.and ∨ g.op = GateOp.or

theorem below_snoc {w v : List Bool} (h : Below w v) {c e : Bool} (hc : c = true → e = true) :
    Below (w ++ [c]) (v ++ [e]) := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  rcases Nat.lt_trichotomy i w.length with lt | eq | gt
  · rw [List.getD_append _ _ _ _ lt] at hi
    rw [List.getD_append _ _ _ _ (h.1 ▸ lt)]
    exact h.2 i hi
  · subst eq
    rw [List.getD_append_right _ _ _ _ (Nat.le_refl _)] at hi
    rw [h.1, List.getD_append_right _ _ _ _ (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getD_cons_zero] at hi ⊢
    exact hc hi
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
    exact absurd hi (by simp)

theorem below_step {w v : List Bool} (h : Below w v) (g : Gate) (hg : plain g) :
    Below (step w g) (step v g) := by
  apply below_snoc h
  rcases hg with e | e
  · rw [e]
    simp only [GateOp.eval, List.all_eq_true, List.mem_map, id]
    rintro all x ⟨j, hj, rfl⟩
    exact h.2 j (all _ ⟨j, hj, rfl⟩)
  · rw [e]
    simp only [GateOp.eval, List.any_eq_true, List.mem_map, id]
    rintro ⟨x, ⟨j, hj, rfl⟩, hx⟩
    exact ⟨_, ⟨j, hj, rfl⟩, h.2 j hx⟩

theorem below_fold (gs : List Gate) (hg : ∀ g ∈ gs, plain g) :
    ∀ {w v : List Bool}, Below w v → Below (gs.foldl step w) (gs.foldl step v) := by
  induction gs with
  | nil => intro w v h; exact h
  | cons g gs ih =>
    intro w v h
    exact ih (fun t ht => hg t (List.mem_cons_of_mem _ ht)) (below_step h g (hg g List.mem_cons_self))

theorem below_inputs {n : ℕ} (x y : Fin n → Bool) (hxy : ∀ j, x j = true → y j = true) :
    Below (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp, fun i hi => ?_⟩
  by_cases h : i < n
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, h, dite_true, Option.getD_some] at hi ⊢
    exact hxy _ hi
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
    exact absurd hi (by simp)

theorem eval_fold (gs : List Gate) (o : ℕ) (x : List Bool) :
    Circuit.eval ⟨gs, o⟩ x = (gs.foldl step x).getD o false := rfl

theorem no_not {n : ℕ} (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, plain g)
    (x y : Fin n → Bool) (hxy : ∀ j, x j = true → y j = true)
    (hx : Circuit.eval ⟨gs, o⟩ (List.ofFn x) = true) : Circuit.eval ⟨gs, o⟩ (List.ofFn y) = true := by
  rw [eval_fold] at hx ⊢
  exact (below_fold gs hg (below_inputs x y hxy)).2 o hx

def reads (g : Gate) (w : List Bool) : Bool := (g.inputs.map fun i => w.getD i false).headD false

theorem reads_below (g : Gate) {w v : List Bool} (h : Below w v) (hr : reads g w = true) :
    reads g v = true := by
  unfold reads at hr ⊢
  cases hi : g.inputs with
  | nil => rw [hi] at hr; simp at hr
  | cons a rest =>
    rw [hi] at hr
    simp only [List.map_cons, List.headD_cons] at hr ⊢
    exact h.2 a hr

theorem one_drop {n : ℕ} (pre post : List Gate) (g : Gate) (o : ℕ) (hg : g.op = GateOp.not)
    (hpre : ∀ t ∈ pre, plain t) (hpost : ∀ t ∈ post, plain t)
    (x y : Fin n → Bool) (hxy : ∀ j, x j = true → y j = true)
    (hx : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x) = true)
    (hy : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn y) = false) :
    reads g (pre.foldl step (List.ofFn x)) = false ∧ reads g (pre.foldl step (List.ofFn y)) = true := by
  have early := below_fold pre hpre (below_inputs x y hxy)
  rw [eval_fold, List.foldl_append, List.foldl_cons] at hx hy
  have shape (w : List Bool) : step w g = w ++ [!reads g w] := by
    simp only [step, hg, GateOp.eval, reads]
  rw [shape] at hx hy
  cases rx : reads g (pre.foldl step (List.ofFn x)) <;>
    cases ry : reads g (pre.foldl step (List.ofFn y))
  · rw [rx] at hx; rw [ry] at hy
    have late := below_fold post hpost (below_snoc early (c := !false) (e := !false) id)
    rw [late.2 o hx] at hy
    exact absurd hy (by simp)
  · exact ⟨rfl, rfl⟩
  · rw [reads_below g early rx] at ry
    exact absurd ry (by simp)
  · rw [rx] at hx; rw [ry] at hy
    have late := below_fold post hpost (below_snoc early (c := !true) (e := !true) id)
    rw [late.2 o hx] at hy
    exact absurd hy (by simp)

theorem two_drops {n : ℕ} (pre post : List Gate) (g : Gate) (o : ℕ) (hg : g.op = GateOp.not)
    (hpre : ∀ t ∈ pre, plain t) (hpost : ∀ t ∈ post, plain t)
    (x1 x2 x3 x4 : Fin n → Bool)
    (h12 : ∀ j, x1 j = true → x2 j = true) (h23 : ∀ j, x2 j = true → x3 j = true)
    (h34 : ∀ j, x3 j = true → x4 j = true)
    (e1 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x1) = true)
    (e2 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x2) = false)
    (e3 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x3) = true)
    (e4 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x4) = false) : False := by
  have a := (one_drop pre post g o hg hpre hpost x1 x2 h12 e1 e2).2
  have b := (one_drop pre post g o hg hpre hpost x3 x4 h34 e3 e4).1
  rw [reads_below g (below_fold pre hpre (below_inputs x2 x3 h23)) a] at b
  exact absurd b (by simp)

theorem split_not (gs : List Gate) (hl : ∀ g ∈ gs, legal g) :
    (∀ g ∈ gs, plain g) ∨
    (binaryCost gs + 1 ≤ gs.length ∧ ∃ pre g post, gs = pre ++ g :: post ∧ g.op = GateOp.not ∧
      (∀ t ∈ pre, plain t) ∧ (∀ t ∈ post, plain t)) ∨
    binaryCost gs + 2 ≤ gs.length := by
  induction gs with
  | nil => exact .inl (by simp)
  | cons a t ih =>
    have cap : binaryCost t ≤ t.length := List.length_filter_le _ _
    rcases (hl a List.mem_cons_self).1 with op | op | op
    all_goals have ih := ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))
    · have cost : binaryCost (a :: t) = binaryCost t + 1 := by simp [binaryCost, isBinary, op]
      rcases ih with h0 | ⟨c, pre, g, post, e, hg, hpre, hpost⟩ | h2
      · exact .inl (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact .inl op
          · exact h0 g hg)
      · refine .inr (.inl ⟨by rw [cost, List.length_cons]; omega, a :: pre, g, post, by rw [e]; rfl, hg, ?_, hpost⟩)
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact .inl op
        · exact hpre u hu
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))
    · have cost : binaryCost (a :: t) = binaryCost t + 1 := by simp [binaryCost, isBinary, op]
      rcases ih with h0 | ⟨c, pre, g, post, e, hg, hpre, hpost⟩ | h2
      · exact .inl (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact .inr op
          · exact h0 g hg)
      · refine .inr (.inl ⟨by rw [cost, List.length_cons]; omega, a :: pre, g, post, by rw [e]; rfl, hg, ?_, hpost⟩)
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact .inr op
        · exact hpre u hu
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))
    · have cost : binaryCost (a :: t) = binaryCost t := by simp [binaryCost, isBinary, op]
      rcases ih with h0 | ⟨c, pre, g, post, e, hg, hpre, hpost⟩ | h2
      · exact .inr (.inl ⟨by rw [cost, List.length_cons]; omega, [], a, t, rfl, op, by simp, h0⟩)
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))

def p1 : Fin 6 → Bool := fun i => Nat.testBit 0 i.val
theorem v1 : target p1 = true := by decide +kernel
def p2 : Fin 6 → Bool := fun i => Nat.testBit 8 i.val
theorem v2 : target p2 = false := by decide +kernel
def p3 : Fin 6 → Bool := fun i => Nat.testBit 24 i.val
theorem v3 : target p3 = true := by decide +kernel
def p4 : Fin 6 → Bool := fun i => Nat.testBit 25 i.val
theorem v4 : target p4 = false := by decide +kernel
theorem le12 : ∀ j, p1 j = true → p2 j = true := by decide
theorem le23 : ∀ j, p2 j = true → p3 j = true := by decide
theorem le34 : ∀ j, p3 j = true → p4 j = true := by decide

theorem checked : HasCircuitSize 6 target 11 ∧ ∀ t : ℕ, HasCircuitSize 6 target t → 11 ≤ t := by
  constructor
  · exact ⟨witness, by simp [FanInTwo, witness], by decide, witness_ok⟩
  · rintro s ⟨C, fits, size, computes⟩
    have low := bound_from_search rows rfl (by decide) reject sample_ok C.gates C.output fits computes
    have cap : binaryCost C.gates ≤ C.gates.length := List.length_filter_le _ _
    change C.gates.length ≤ s at size
    rcases split_not C.gates fits with h0 | ⟨-, pre, g, post, e, hg, hpre, hpost⟩ | h2
    · have e := no_not C.gates C.output h0 p1 p2 le12 ((computes p1).trans v1)
      exact (Bool.false_ne_true (v2.symm.trans ((computes p2).symm.trans e))).elim
    · have val (x : Fin 6 → Bool) : Circuit.eval ⟨pre ++ g :: post, C.output⟩ (List.ofFn x) = target x := by
        rw [← e]; exact computes x
      exact (two_drops pre post g C.output hg hpre hpost p1 p2 p3 p4 le12 le23 le34
        ((val p1).trans v1) ((val p2).trans v2) ((val p3).trans v3) ((val p4).trans v4)).elim
    · omega

end PEqualNP.Outside.V_meta_126561__k11

theorem PEqualNP.Outside.V_meta_126561__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17140982626825338897 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧ ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17140982626825338897 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  PEqualNP.Outside.V_meta_126561__k11.checked
