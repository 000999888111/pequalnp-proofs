import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_77279__k10_aux.Binary.Signed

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

abbrev W := BitVec 64

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 32 := ((x >>> 32) ^^^ x).setWidth 32
def cuts (ws : List W) : BitVec 32 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 32) ++ (0 : BitVec 32)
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

def differs (i : Fin 32) (w : W) : Prop :=
  w.getLsbD (32+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 32) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 32+i.val < 64 := by omega
  have hi' : i.val < 64 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 32) :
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
  change (cuts ws)[j] = (BitVec.allOnes 32)[j]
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
  · change reachable av (BitVec.allOnes 64 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 64)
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

private def bit (k : Fin 64) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 64) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 64) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#64)[k.val] = false; simp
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

def targetFun (T : ℕ) (x : Fin 5 → Bool) : Bool :=
  Nat.testBit T (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)

theorem bound_from_search (T : ℕ) (inputs : List W) (width : inputs.length = 5)
    (nd : inputs.Nodup) (reject : search 7 inputs = false)
    (sample : ∀ k : Fin 64,
      targetFun T (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 5 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = targetFun T x) :
    7 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 64) :
      (gs.foldl step (inputs.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 5) : Bool := bit k (inputs.getD i.val 0)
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

end PEqualNP.Outside.V_meta_77279__k10_aux.Binary.Signed
namespace PEqualNP.Outside.V_meta_77279__k10_aux.Binary

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.V_meta_77279__k10_aux.Binary.Signed (legal isBinary binaryCost)

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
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
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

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
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

theorem simplify_legal (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1.toList, legal g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg; exact ⟨Or.inl rfl, by simp⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg; exact ⟨Or.inr (Or.inl rfl), by simp⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg; exact ⟨Or.inr (Or.inr rfl), by simp⟩
  · simp at hg
  · simp at hg

theorem isBinary_and (l : List ℕ) : isBinary ⟨GateOp.and, l⟩ = true := rfl
theorem isBinary_or (l : List ℕ) : isBinary ⟨GateOp.or, l⟩ = true := rfl
theorem isBinary_not (l : List ℕ) : isBinary ⟨GateOp.not, l⟩ = false := rfl

theorem simplify_binCost_le (op : GateOp) (m : ℕ) (ins : List Stat) :
    binaryCost (simplify op m ins).1.toList ≤ if isBinary ⟨op, []⟩ then 1 else 0 := by
  have hlen : ∀ o : Option Gate, binaryCost o.toList ≤ 1 := by
    intro o
    cases o with
    | none => simp [binaryCost]
    | some g => exact (List.length_filter_le _ _).trans (by simp)
  cases op
  · exact hlen _
  · exact hlen _
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simplify, simpNot, binaryCost, isBinary_not]
  · simp [simplify, binaryCost]
  · simp [simplify, binaryCost]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · rcases a with c | j <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · rcases a with c | j <;> rcases b with d | k <;> (try cases c) <;> (try cases d) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · rcases a with c | j <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · rcases a with c | j <;> rcases b with d | k <;> (try cases c) <;> (try cases d) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · rcases a with c | j <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem binaryCost_append (l1 l2 : List Gate) :
    binaryCost (l1 ++ l2) = binaryCost l1 + binaryCost l2 := by
  simp [binaryCost, List.filter_append]

theorem binaryCost_cons (g : Gate) (gs : List Gate) :
    binaryCost (g :: gs) = (if isBinary g then 1 else 0) + binaryCost gs := by
  simp only [binaryCost, List.filter_cons]
  cases isBinary g <;> simp [Nat.add_comm]

theorem elim_legal (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, legal g) → (∀ g ∈ (elim n gs acc).2, legal g) := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih
    intro g' hg'
    simp only [elimStep, List.mem_append] at hg'
    rcases hg' with hg' | hg'
    · exact h g' hg'
    · exact simplify_legal _ _ _ g' hg'

theorem elim_binCost_le (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    binaryCost (elim n gs acc).2 ≤ binaryCost acc.2 + binaryCost gs := by
  induction gs with
  | nil => intro acc; simp [elim, binaryCost]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : binaryCost (elimStep n acc g).2 ≤ binaryCost acc.2 + (if isBinary g then 1 else 0) := by
      simp only [elimStep, binaryCost_append]
      have hb := simplify_binCost_le g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))
      have heq : isBinary ⟨g.op, []⟩ = isBinary g := rfl
      rw [heq] at hb
      omega
    rw [elim_cons, binaryCost_cons]
    omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, legal g) → Inv n y w acc →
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
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def AgreeNonConst (st : List Stat) (w1 w2 : List Bool) : Prop :=
  st.length = w1.length ∧ st.length = w2.length ∧
  ∀ i : ℕ, (∃ j : ℕ, st.getD i (Sum.inl false) = Sum.inr j) → w1.getD i false = w2.getD i false

theorem elim_agree_of_eq_binCost (n : ℕ) (gs : List Gate) :
    ∀ (w1 w2 : List Bool) (acc : List Stat × List Gate),
      (∀ g ∈ gs, legal g) →
      AgreeNonConst acc.1 w1 w2 →
      binaryCost (elim n gs acc).2 = binaryCost acc.2 + binaryCost gs →
      AgreeNonConst (elim n gs acc).1 (wiresFrom gs w1) (wiresFrom gs w2) := by
  induction gs with
  | nil => intro w1 w2 acc _ hag _; exact hag
  | cons g gs ih =>
    intro w1 w2 acc hok hag heq
    have hstep_le : binaryCost (elimStep n acc g).2 ≤ binaryCost acc.2 + (if isBinary g then 1 else 0) := by
      simp only [elimStep, binaryCost_append]
      have hb := simplify_binCost_le g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))
      have heq' : isBinary ⟨g.op, []⟩ = isBinary g := rfl
      rw [heq'] at hb; omega
    have htail_le := elim_binCost_le n gs (elimStep n acc g)
    rw [elim_cons, binaryCost_cons] at heq
    have hstep_eq : binaryCost (elimStep n acc g).2 = binaryCost acc.2 + (if isBinary g then 1 else 0) := by omega
    have htail_eq : binaryCost (elim n gs (elimStep n acc g)).2 = binaryCost (elimStep n acc g).2 + binaryCost gs := by omega
    apply ih (w1 ++ [g.op.eval (g.inputs.map fun i => w1.getD i false)])
             (w2 ++ [g.op.eval (g.inputs.map fun i => w2.getD i false)])
             (elimStep n acc g)
             (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg')) _ htail_eq
    obtain ⟨hl1, hl2, hwi⟩ := hag
    refine ⟨by simp [elimStep, hl1], by simp [elimStep, hl2], ?_⟩
    intro i hi
    by_cases hil : i = acc.1.length
    · subst hil
      simp only [elimStep] at hi ⊢
      rw [getD_snoc_eq] at hi
      rw [hl1, getD_snoc_eq, ← hl1, hl2, getD_snoc_eq]
      have hgok := hok g List.mem_cons_self
      obtain ⟨op, args⟩ := g
      obtain ⟨hop, hlen⟩ := hgok
      dsimp only [elimStep] at hi hstep_eq
      rw [binaryCost_append] at hstep_eq
      rcases hop with rfl | rfl | rfl
      · rw [isBinary_and] at hstep_eq
        rcases args with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, l⟩⟩⟩
        · simp [simplify, simpAnd, binaryCost] at hstep_eq
        · rcases h1 : acc.1.getD k1 (Sum.inl false) with c | a
          · rw [List.map_cons, List.map_nil, h1] at hstep_eq
            simp [simplify, simpAnd, binaryCost] at hstep_eq
          · rw [List.map_cons, List.map_nil, h1] at hstep_eq
            simp [simplify, simpAnd, binaryCost] at hstep_eq
        · rcases h1 : acc.1.getD k1 (Sum.inl false) with c | a
          · rcases h2 : acc.1.getD k2 (Sum.inl false) with d | b <;>
              (rw [List.map_cons, List.map_cons, List.map_nil, h1, h2] at hstep_eq;
               simp [simplify, simpAnd, binaryCost] at hstep_eq)
          · rcases h2 : acc.1.getD k2 (Sum.inl false) with d | b
            · rw [List.map_cons, List.map_cons, List.map_nil, h1, h2] at hstep_eq
              simp [simplify, simpAnd, binaryCost] at hstep_eq
            · have e1 := hwi k1 ⟨a, h1⟩
              have e2 := hwi k2 ⟨b, h2⟩
              simp [GateOp.eval, List.getD_eq_getElem?_getD] at e1 e2 ⊢
              rw [e1, e2]
        · simp at hlen
      · rw [isBinary_or] at hstep_eq
        rcases args with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, l⟩⟩⟩
        · simp [simplify, simpOr, binaryCost] at hstep_eq
        · rcases h1 : acc.1.getD k1 (Sum.inl false) with c | a
          · rw [List.map_cons, List.map_nil, h1] at hstep_eq
            simp [simplify, simpOr, binaryCost] at hstep_eq
          · rw [List.map_cons, List.map_nil, h1] at hstep_eq
            simp [simplify, simpOr, binaryCost] at hstep_eq
        · rcases h1 : acc.1.getD k1 (Sum.inl false) with c | a
          · rcases h2 : acc.1.getD k2 (Sum.inl false) with d | b <;>
              (rw [List.map_cons, List.map_cons, List.map_nil, h1, h2] at hstep_eq;
               simp [simplify, simpOr, binaryCost] at hstep_eq)
          · rcases h2 : acc.1.getD k2 (Sum.inl false) with d | b
            · rw [List.map_cons, List.map_cons, List.map_nil, h1, h2] at hstep_eq
              simp [simplify, simpOr, binaryCost] at hstep_eq
            · have e1 := hwi k1 ⟨a, h1⟩
              have e2 := hwi k2 ⟨b, h2⟩
              simp [GateOp.eval, List.getD_eq_getElem?_getD] at e1 e2 ⊢
              rw [e1, e2]
        · simp at hlen
      · rcases args with _ | ⟨k1, l⟩
        · simp [simplify, simpNot] at hi
        · rcases h1 : acc.1.getD k1 (Sum.inl false) with c | a
          · rw [List.map_cons, h1] at hi
            simp [simplify, simpNot] at hi
          · have e1 := hwi k1 ⟨a, h1⟩
            simp [GateOp.eval, List.getD_eq_getElem?_getD] at e1 ⊢
            rw [e1]
    · simp only [elimStep] at hi ⊢
      rw [getD_snoc_ne _ _ _ _ hil] at hi
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact hwi i hi

def insAt {α : Type} {n : ℕ} (idx : Fin (n + 1)) (v : α) (y : Fin n → α) (k : Fin (n + 1)) : α :=
  if h1 : k.val < idx.val then y ⟨k.val, by omega⟩
  else if h2 : k.val = idx.val then v
  else y ⟨k.val - 1, by omega⟩

theorem drop_one_var {n : ℕ} (idx : Fin (n + 1)) (v : Bool) (F : (Fin (n + 1) → Bool) → Bool)
    (y_diff y0 y1 : Fin n → Bool)
    (hdiff : F (insAt idx false y_diff) ≠ F (insAt idx true y_diff))
    (hnc : F (insAt idx v y0) ≠ F (insAt idx v y1))
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin (n + 1) → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = F x) :
    ∃ (gs' : List Gate) (o' : ℕ), (∀ g ∈ gs', legal g) ∧ binaryCost gs' < binaryCost gs ∧
      ∀ y : Fin n → Bool, Circuit.eval ⟨gs', o'⟩ (List.ofFn y) = F (insAt idx v y) := by
  let initFn : Fin (n + 1) → Stat := insAt idx (Sum.inl v) (fun i : Fin n => Sum.inr i.val)
  let initSt : List Stat := List.ofFn initFn
  let res := elim n gs (initSt, [])
  have hgetFn : ∀ {α : Type} (f : Fin (n + 1) → α) (d : α) (i : ℕ) (hi : i < n + 1),
      (List.ofFn f).getD i d = f ⟨i, hi⟩ := by
    intro α f d i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]), Option.getD_some,
      List.getElem_ofFn]
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (List.ofFn (insAt idx v y)) (initSt, []) := by
    intro y
    refine ⟨by simp [initSt], ?_⟩
    intro i
    by_cases hi : i < n + 1
    · rw [show initSt.getD i (Sum.inl false) = initFn ⟨i, hi⟩ from hgetFn initFn _ i hi,
          hgetFn (insAt idx v y) false i hi]
      dsimp only [initFn, insAt]
      by_cases h1 : i < idx.val
      · simp only [h1, ↓reduceDIte, statValid, statVal, wiresFrom, List.foldl_nil, List.length_nil, Nat.add_zero]
        refine ⟨by omega, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
          Option.getD_some, List.getElem_ofFn]
      · by_cases h2 : i = idx.val
        · simp [h2, statValid, statVal]
        · simp only [h1, h2, ↓reduceDIte, statValid, statVal, wiresFrom, List.foldl_nil, List.length_nil, Nat.add_zero]
          refine ⟨by omega, ?_⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
            Option.getD_some, List.getElem_ofFn]
    · have h1 : initSt.getD i (Sum.inl false) = Sum.inl false :=
        List.getD_eq_default _ _ (by simp [initSt]; omega)
      have h2 : (List.ofFn (insAt idx v y)).getD i false = false :=
        List.getD_eq_default _ _ (by simp; omega)
      rw [h1, h2]; simp [statValid, statVal]
  have heval : ∀ y : Fin n → Bool,
      statVal (wiresFrom res.2 (List.ofFn y)) (res.1.getD o (Sum.inl false)) =
        F (insAt idx v y) := by
    intro y
    have hi := inv_elim n (List.ofFn y) (by simp) gs (List.ofFn (insAt idx v y)) (initSt, []) hg (hinv y)
    have h2 := (hi.2 o).2
    have h3 : (wiresFrom gs (List.ofFn (insAt idx v y))).getD o false =
        F (insAt idx v y) := he (insAt idx v y)
    exact h2.trans h3
  have hout_inr : ∃ o', res.1.getD o (Sum.inl false) = Sum.inr o' := by
    cases hst : res.1.getD o (Sum.inl false) with
    | inl c =>
      have e0 := heval y0; rw [hst] at e0
      have e1 := heval y1; rw [hst] at e1
      exact (hnc (e0.symm.trans e1)).elim
    | inr o' => exact ⟨o', rfl⟩
  obtain ⟨o', ho'⟩ := hout_inr
  have hlt : binaryCost res.2 < binaryCost gs := by
    have hle : binaryCost res.2 ≤ binaryCost ([] : List Gate) + binaryCost gs :=
      elim_binCost_le n gs (initSt, [])
    have h0 : binaryCost ([] : List Gate) = 0 := rfl
    by_contra hnot
    have heq : binaryCost res.2 = binaryCost ([] : List Gate) + binaryCost gs := by omega
    have hag0 : AgreeNonConst initSt
        (List.ofFn (insAt idx false y_diff)) (List.ofFn (insAt idx true y_diff)) := by
      refine ⟨by simp [initSt], by simp [initSt], ?_⟩
      intro i ⟨j, hj⟩
      by_cases hi : i < n + 1
      · rw [show initSt.getD i (Sum.inl false) = initFn ⟨i, hi⟩ from hgetFn initFn _ i hi] at hj
        rw [hgetFn (insAt idx false y_diff) false i hi, hgetFn (insAt idx true y_diff) false i hi]
        dsimp only [initFn, insAt] at hj ⊢
        by_cases h1 : i < idx.val
        · simp [h1]
        · by_cases h2 : i = idx.val
          · simp [h2] at hj
          · simp [h1, h2]
      · rw [List.getD_eq_default _ _ (by simp [initSt]; omega)] at hj
        cases hj
    have hag := elim_agree_of_eq_binCost n gs
      (List.ofFn (insAt idx false y_diff)) (List.ofFn (insAt idx true y_diff))
      (initSt, []) hg hag0 heq
    have hsame := hag.2.2 o ⟨o', ho'⟩
    have hf0 : (wiresFrom gs (List.ofFn (insAt idx false y_diff))).getD o false =
        F (insAt idx false y_diff) := he _
    have hf1 : (wiresFrom gs (List.ofFn (insAt idx true y_diff))).getD o false =
        F (insAt idx true y_diff) := he _
    exact hdiff (hf0.symm.trans (hsame.trans hf1))
  refine ⟨res.2, o', elim_legal n gs (initSt, []) (by simp), hlt, ?_⟩
  intro y
  have h := heval y
  rw [ho'] at h
  exact h

def rows : List Signed.W := [0x119c360d79ddb79,0x82e60c0c6bf72ece,0x7cf830e338fab4e7,0xfc000fff8c204fff,0xfc07f01fb44ff13f]
def target (x : Fin 6 → Bool) : Bool := Nat.testBit 0xeae8eac8eae8c888 (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
open Signed
def firstTest (i : Fin 10) : Bool :=
  let p := (pairs rows).getD i.val (0,0,[])
  dispatch 3 (optimized 6) p.1 p.2.1 p.2.2

set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem full_search_of (pairsNo : ∀ i : Fin 10, firstTest i = false) : search 7 rows = false := by
  have sufficient : ∀ ws ∈ rows.sublists, cuts ws = -1 → ws = rows := by decide +kernel
  cases h : search 7 rows with
  | false => rfl
  | true =>
    obtain ⟨ws,hw,hyes⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hyes
    have eq := sufficient ws hw hyes.1.2
    subst ws
    have possible := hyes.2
    change optimized 7 3 rows = true at possible
    have first : (rows == [goal] || rows == [~~~goal]) = false := by decide +kernel
    rw [optimized, first, Bool.false_or] at possible
    obtain ⟨p,hp,htrue⟩ := List.any_eq_true.mp possible
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hp
    have bound : (pairs rows).length = 10 := by decide +kernel
    have hn := pairsNo ⟨i, by omega⟩
    simp only [firstTest, List.getD_eq_getElem _ _ hi, he] at hn
    cases p with
    | mk a rest =>
      cases rest with
      | mk b r => exact Bool.noConfusion (hn.symm.trans htrue)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem first_0 : firstTest 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem first_1 : firstTest 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem first_2 : firstTest 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem first_3 : firstTest 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem first_4 : firstTest 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem first_5 : firstTest 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem first_6 : firstTest 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem first_7 : firstTest 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem first_8 : firstTest 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem first_9 : firstTest 9 = false := by decide +kernel
theorem rejects : search 7 rows = false := full_search_of (by
  intro i
  fin_cases i
  · exact first_0
  · exact first_1
  · exact first_2
  · exact first_3
  · exact first_4
  · exact first_5
  · exact first_6
  · exact first_7
  · exact first_8
  · exact first_9)

theorem binary_bound (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x) : 9 ≤ binaryCost gs := by
  obtain ⟨g5,o5,h5,l5,e5⟩ := drop_one_var (5 : Fin 6) false target (fun i => Nat.testBit 6 i.val)
    (fun _ => false) (fun _ => true) (by decide +kernel) (by decide +kernel) gs o hg he
  have de : ∀ y : Fin 5 → Bool, target (insAt (5 : Fin 6) false y) = Signed.targetFun 0xeae8c888 y := by decide +kernel
  have lb := Signed.bound_from_search 0xeae8c888 rows rfl (by decide +kernel) rejects
    (by decide +kernel) g5 o5 h5 (fun y => (e5 y).trans (de y))
  omega
end PEqualNP.Outside.V_meta_77279__k10_aux.Binary

namespace PEqualNP.Outside.V_meta_77279__k10_aux.Mono
private def bigNat_0 : ℕ := (Nat.lor (Nat.shiftLeft (0xffffffffffffffff : ℕ) 64) (0xffffffffffffffff : ℕ))
private def bigNat_1 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1 : ℕ) 64) (0x0 : ℕ)) 64) (0x0 : ℕ))
private def bigNat_2 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xffffffffffffffff : ℕ) 64) (0xffffffffffffffff : ℕ)) 64) (0xffffffffffffffff : ℕ)) 64) (0xffffffffffffffff : ℕ))
private def bigNat_3 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xc200800000220003 : ℕ) 64) (0x8401000000440007 : ℕ)) 64) (0xc00003fffe01fc03 : ℕ)) 64) (0x800007fffc03f807 : ℕ))
private def bigNat_4 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x43000218280443c : ℕ) 64) (0x860004305008878 : ℕ)) 64) (0xffc00001e003c : ℕ)) 64) (0x1ff800003c0078 : ℕ))
private def bigNat_5 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x10c420c0893c0 : ℕ) 64) (0x2188418112780 : ℕ)) 64) (0x3ff0000001e003c0 : ℕ)) 64) (0x7fe0000003c00780 : ℕ))
private def bigNat_6 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x39ce739c71552800 : ℕ) 64) (0x739ce738e2aa5000 : ℕ)) 64) (0x0 : ℕ)) 64) (0x0 : ℕ))
private def bigNat_7 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xca02808410660003 : ℕ) 64) (0x9405010820cc0007 : ℕ)) 64) (0x1f07c00006600cc : ℕ)) 64) (0x3e0f80000cc0198 : ℕ))
private def bigNat_8 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x54112881800c14 : ℕ) 64) (0xa8225103001828 : ℕ)) 64) (0x7e0000007f800f00 : ℕ)) 64) (0xfc000000ff001e01 : ℕ))
private def bigNat_9 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1080264024183140 : ℕ) 64) (0x21004c8048306280 : ℕ)) 64) (0x800f801f80183031 : ℕ)) 64) (0x1f003f00306062 : ℕ))
private def bigNat_10 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x252948134a01c2a8 : ℕ) 64) (0x4a52902694038550 : ℕ)) 64) (0x3e00001c002 : ℕ)) 64) (0x7c000038004 : ℕ))

abbrev W := BitVec 256
abbrev B := BitVec 128

def zero : W := 0
def one : W := BitVec.allOnes 256
def target : W := (0 : B) ++ (-1 : B)
def negW (a : W) : W := ~~~a
def binW (isOr : Bool) (a b : W) : W := if isOr then a ||| b else a &&& b
def sepW (d : Bool) (a : W) : B :=
  if d then a.setWidth 128 ^^^ (a >>> 128).setWidth 128
  else a.setWidth 128 &&& ~~~((a >>> 128).setWidth 128)
def cutsW (d : Bool) (ws : List W) : B := ws.foldr (fun w v => sepW d w ||| v) 0
def proper (a : W) : Prop := a ≠ zero ∧ a ≠ one

section LiveAON

theorem binW_comm (d : Bool) (a b : W) : binW d a b = binW d b a := by
  cases d <;> simp [binW, BitVec.and_comm, BitVec.or_comm]

theorem target_proper : proper target := by
  unfold proper target zero one; decide +kernel

def Live : ℕ → ℕ → Finset W → Prop
  | 0, t, S => t = 0 ∧ S = {target}
  | k + 1, t, S =>
    (∃ u U a, t = u + 1 ∧ S = insert a U ∧ proper a ∧ negW a ∉ insert a U ∧
      Live k u (insert (negW a) U)) ∨
    (∃ U a b d, S = insert a (insert b U) ∧ proper a ∧ proper b ∧ a ≠ b ∧
      binW d a b ∉ insert a (insert b U) ∧ Live k t (insert (binW d a b) U))

theorem Live.stop : Live 0 0 {target} := ⟨rfl, rfl⟩

theorem Live.unary {k t : ℕ} {U : Finset W} {a : W} (ha : proper a)
    (hfresh : negW a ∉ insert a U) (tail : Live k t (insert (negW a) U)) :
    Live (k + 1) (t + 1) (insert a U) := Or.inl ⟨_, _, _, rfl, rfl, ha, hfresh, tail⟩

theorem Live.binary {k t : ℕ} {U : Finset W} {a b : W} {d : Bool}
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : binW d a b ∉ insert a (insert b U)) (tail : Live k t (insert (binW d a b) U)) :
    Live (k + 1) t (insert a (insert b U)) := Or.inr ⟨_, _, _, _, rfl, ha, hb, hab, hfresh, tail⟩

theorem liveInd {P : ∀ k t S, Live k t S → Prop}
    (stop : P 0 0 {target} Live.stop)
    (unary : ∀ {k t : ℕ} {U : Finset W} {a : W} (ha : proper a)
      (hfresh : negW a ∉ insert a U) (tail : Live k t (insert (negW a) U)),
      P k t (insert (negW a) U) tail → P (k + 1) (t + 1) (insert a U) (Live.unary ha hfresh tail))
    (binary : ∀ {k t : ℕ} {U : Finset W} {a b : W} {d : Bool}
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : binW d a b ∉ insert a (insert b U)) (tail : Live k t (insert (binW d a b) U)),
      P k t (insert (binW d a b) U) tail → P (k + 1) t (insert a (insert b U)) (Live.binary ha hb hab hfresh tail))
    {k t S} (h : Live k t S) : P k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl, rfl⟩ := h
    exact stop
  | succ k ih =>
    rcases h with ⟨u, U, a, rfl, rfl, ha, hf, tail⟩ | ⟨U, a, b, d, rfl, ha, hb, hab, hf, tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)

theorem liveCases {P : ∀ k t S, Live k t S → Prop}
    (stop : P 0 0 {target} Live.stop)
    (unary : ∀ {k t : ℕ} {U : Finset W} {a : W} (ha : proper a)
      (hfresh : negW a ∉ insert a U) (tail : Live k t (insert (negW a) U)),
      P (k + 1) (t + 1) (insert a U) (Live.unary ha hfresh tail))
    (binary : ∀ {k t : ℕ} {U : Finset W} {a b : W} {d : Bool}
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : binW d a b ∉ insert a (insert b U)) (tail : Live k t (insert (binW d a b) U)),
      P (k + 1) t (insert a (insert b U)) (Live.binary ha hb hab hfresh tail))
    {k t S} (h : Live k t S) : P k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl, rfl⟩ := h
    exact stop
  | succ k _ =>
    rcases h with ⟨u, U, a, rfl, rfl, ha, hf, tail⟩ | ⟨U, a, b, d, rfl, ha, hb, hab, hf, tail⟩
    · exact unary ha hf tail
    · exact binary ha hb hab hf tail

theorem live_proper {k t S} (h : Live k t S) : ∀ a ∈ S, proper a := by
  induction h using liveInd with
  | stop => simpa using target_proper
  | unary ha _ _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb _ _ _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩

theorem live_size {k t S} (h : Live k t S) : t ≤ k ∧ S.card + t ≤ k + 1 := by
  induction h using liveInd with
  | stop => simp
  | @unary k t U a _ hf _ ih =>
    have hu : negW a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega, by omega⟩
  | @binary k t U a b d _ _ _ hf _ ih =>
    have hu : binW d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega, by omega⟩

theorem sepW_bit (d : Bool) (a : W) (i : Fin 128) :
    (sepW d a).getLsbD i.val =
      if d then (a.getLsbD i.val ^^ a.getLsbD (128 + i.val))
      else (a.getLsbD i.val && !(a.getLsbD (128 + i.val))) := by
  have hi : i.val < 128 := i.isLt
  cases d <;> simp [sepW, hi, Nat.add_comm]

theorem sep_unary (t : ℕ) (a : W) (i : Fin 128)
    (h : (sepW (decide (0 < t)) (negW a)).getLsbD i.val = true) :
    (sepW true a).getLsbD i.val = true := by
  have h1 : i.val < 256 := by omega
  have h2 : 128 + i.val < 256 := by omega
  rw [sepW_bit] at h ⊢
  simp only [negW, BitVec.getLsbD_not, h1, h2, decide_true, Bool.true_and] at h
  cases ht : decide (0 < t) <;> cases hx : a.getLsbD i.val <;> cases hy : a.getLsbD (128 + i.val) <;>
    simp_all

theorem sep_binary (t d : Bool) (a b : W) (i : Fin 128)
    (h : (sepW t (binW d a b)).getLsbD i.val = true) :
    (sepW t a).getLsbD i.val = true ∨ (sepW t b).getLsbD i.val = true := by
  rw [sepW_bit] at h
  rw [sepW_bit, sepW_bit]
  cases d <;> simp only [binW, Bool.false_eq_true, ite_true, ite_false, BitVec.getLsbD_and, BitVec.getLsbD_or] at h <;>
    cases t <;> cases ax : a.getLsbD i.val <;> cases ay : a.getLsbD (128 + i.val) <;>
    cases bx : b.getLsbD i.val <;> cases byy : b.getLsbD (128 + i.val) <;> simp_all

theorem sep_weaken (t : ℕ) (a : W) (i : Fin 128)
    (h : (sepW (decide (0 < t)) a).getLsbD i.val = true) :
    (sepW true a).getLsbD i.val = true := by
  rw [sepW_bit] at h ⊢
  cases ht : decide (0 < t) <;> cases ax : a.getLsbD i.val <;> cases ay : a.getLsbD (128 + i.val) <;>
    simp_all

theorem target_sep (i : Fin 128) : (sepW false target).getLsbD i.val = true := by
  revert i; decide +kernel

theorem live_sep {k t S} (h : Live k t S) (i : Fin 128) :
    ∃ a ∈ S, (sepW (decide (0 < t)) a).getLsbD i.val = true := by
  induction h using liveInd with
  | stop =>
    exact ⟨target, by simp, target_sep i⟩
  | unary _ _ _ ih =>
    obtain ⟨x, hx, h⟩ := ih
    simp only [Finset.mem_insert] at hx
    simp only [Nat.zero_lt_succ, decide_true]
    rcases hx with rfl | hU
    · exact ⟨_, Finset.mem_insert_self _ _, sep_unary _ _ i h⟩
    · exact ⟨x, Finset.mem_insert_of_mem hU, sep_weaken _ _ i h⟩
  | binary _ _ _ _ _ ih =>
    obtain ⟨x, hx, h⟩ := ih
    rcases Finset.mem_insert.mp hx with rfl | hU
    · rcases sep_binary _ _ _ _ i h with h | h
      · exact ⟨_, Finset.mem_insert_self _ _, h⟩
      · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), h⟩
    · exact ⟨x, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU), h⟩

theorem cutsW_spec (d : Bool) (ws : List W) (i : Fin 128) :
    (cutsW d ws).getLsbD i.val = true ↔ ∃ w ∈ ws, (sepW d w).getLsbD i.val = true := by
  induction ws with
  | nil => simp [cutsW]
  | cons a rest ih =>
    change (sepW d a ||| cutsW d rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    simp

theorem live_cover {k t S} {ws : List W} (h : Live k t S) (he : ws.toFinset = S) :
    cutsW (decide (0 < t)) ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  obtain ⟨a, ha, hsep⟩ := live_sep h ⟨j, hj⟩
  have hmem : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ ha)
  have hbit := (cutsW_spec (decide (0 < t)) ws ⟨j, hj⟩).mpr ⟨a, hmem, hsep⟩
  change (cutsW (decide (0 < t)) ws)[j] = (BitVec.allOnes 128)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem live_cover_true {k t S} {ws : List W} (h : Live k t S) (he : ws.toFinset = S) :
    cutsW true ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  obtain ⟨a, ha, hsep⟩ := live_sep h ⟨j, hj⟩
  have hmem : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ ha)
  have hbit := (cutsW_spec true ws ⟨j, hj⟩).mpr ⟨a, hmem, sep_weaken t a ⟨j, hj⟩ hsep⟩
  change (cutsW true ws)[j] = (BitVec.allOnes 128)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def keepChoices1 (a : W) (r : List W) : List (List W) := [r, a :: r]

theorem recover_kept1 {ws r : List W} {a : W} {needed : Finset W}
    (hp : ws.Perm (a :: r)) (hn : ws.Nodup) (hs : ws.toFinset = insert a needed) :
    ∃ kept ∈ keepChoices1 a r, kept.Nodup ∧ kept.toFinset = needed := by
  have har := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a r.toFinset := by
    ext v; simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a := by
    intro v
    have he : v ∈ insert a r.toFinset ↔ v ∈ insert a needed := by rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons] at har
    grind
  by_cases ha : a ∈ needed
  · refine ⟨a :: r, by simp [keepChoices1], har, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices1], (List.nodup_cons.mp har).2, ?_⟩
    ext v; simp [henne]; grind

def keepChoices2 (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept2 {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices2 a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v; simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : v ∈ insert a (insert b r.toFinset) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices2], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices2], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices2], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices2], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

end LiveAON

noncomputable section Fast

def M60 : ℕ := bigNat_0
def P60 : ℕ := bigNat_1
def M2  : ℕ := bigNat_2

def nneg (x : ℕ) : ℕ := Nat.sub M2 x

def nsep0 (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P60) (Nat.sub M60 (Nat.mod (Nat.shiftRight x 128) P60))

def nsep1 (x : ℕ) : ℕ :=
  Nat.xor (Nat.mod x P60) (Nat.mod (Nat.shiftRight x 128) P60)

def nsep (d : Bool) (x : ℕ) : ℕ := Bool.rec (nsep0 x) (nsep1 x) d

def ncuts (d : Bool) (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep d w) ih) ws

def len (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

def memN (w : ℕ) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => Bool.rec ih true (Nat.beq w x)) ws

def isFresh (w : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec (Bool.rec (Bool.rec true false (memN w ws)) false (Nat.beq w M2)) false (Nat.beq w 0)

def nisGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun w t _ => List.rec (motive := fun _ => Bool)
      (Nat.beq w M60) (fun _ _ _ => false) t) ws

def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w

def revK (xs : List ℕ) (acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc))
    xs acc

def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)

def orB (x y : Bool) : Bool := Bool.rec y true x

def uOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a sa base : ℕ) (pre post : List ℕ) : Bool :=
  frc (nneg a) (fun w2 =>
    Bool.rec false
      (revK pre post (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => call next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => call next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sa) M60))
            (Nat.ble (Nat.succ sz) maxNext))))
      (isFresh w2 ws))

def uAux (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (rest pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (uOne d maxNext sz next ws a (nsep d a) (Nat.lor preCut (ncuts d post)) pre post))
    rest pre preCut

def uScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  uAux d maxNext (len ws) next ws ws [] 0

def bOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  frc w (fun w2 =>
    Bool.rec false
      (revK mid post (fun m => revK pre m (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => call next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble (Nat.sub sz 1) maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => call next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sa) M60))
            (Nat.ble sz maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK b r (fun r1 => insK w2 r1 (fun c => call next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sb) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => call next c))))
            (Nat.ble (Nat.succ sz) maxNext)))))))
      (isFresh w2 ws))

def bPair (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.land a b))
      (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.lor a b))

def innerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep d b))) true
        (P a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post))
    rest mid midCut

def outerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (ws pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (innerAux d P a (nsep d a) pre preCut rest [] 0))
    ws pre preCut

def bScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  outerAux d (bPair d maxNext (len ws) next ws) ws [] 0

def nopt0 : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    (fun ws => nisGoal ws)
    (fun k1 ih ws =>
      Bool.rec
        (Bool.rec false (bScan false (Nat.succ k1) ih ws) (Nat.ble (len ws) (Nat.succ (Nat.succ k1))))
        true (nisGoal ws))

def noptStep (tn : ℕ) (prev : ℕ → List ℕ → Bool) : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    (fun _ => false)
    (fun k1 ih ws =>
      Bool.rec false
        (orB (uScan (decide (0 < tn)) (Nat.sub (Nat.succ k1) tn) (prev k1) ws)
             (bScan true (Nat.sub k1 tn) ih ws))
        (Bool.rec false (Nat.ble (len ws) (Nat.sub (Nat.succ k1) tn)) (Nat.ble tn k1)))

def noptT : ℕ → ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → Bool) nopt0 noptStep

def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

def cutR (d : Bool) (l : List ℕ) : ℕ := l.foldr (fun x c => Nat.lor c (nsep d x)) 0

def baseOfU (d : Bool) (pre post : List ℕ) : ℕ := Nat.lor (cutR d pre) (ncuts d post)
def rOfU (pre post : List ℕ) : List ℕ := pre.reverse ++ post

def baseOfB (d : Bool) (pre mid post : List ℕ) : ℕ :=
  Nat.lor (Nat.lor (cutR d pre) (cutR d mid)) (ncuts d post)
def rOfB (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def opsN (a b : ℕ) : List ℕ := [Nat.land a b, Nat.lor a b]

abbrev USplit := List ℕ × ℕ × List ℕ
abbrev BSplit := List ℕ × ℕ × List ℕ × ℕ × List ℕ

def uSplitAux : List ℕ → List ℕ → List USplit
  | [], _ => []
  | a :: post, pre => (pre, a, post) :: uSplitAux post (a :: pre)

def innerS (pre : List ℕ) (a : ℕ) : List ℕ → List ℕ → List BSplit
  | [], _ => []
  | b :: post, mid => (pre, a, mid, b, post) :: innerS pre a post (b :: mid)

def outerS : List ℕ → List ℕ → List BSplit
  | [], _ => []
  | a :: rest, pre => innerS pre a rest [] ++ outerS rest (a :: pre)

def kidsUOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (t : USplit) : List (List ℕ) :=
  let a := t.2.1
  let w := nneg a
  let base := baseOfU d t.1 t.2.2
  let r := rOfU t.1 t.2.2
  if isFresh w ws = true then
    (if Nat.ble sz maxNext = true then
       if Nat.beq (Nat.lor (nsep d w) base) M60 = true then [ins w r] else [] else []) ++
    (if Nat.ble (Nat.succ sz) maxNext = true then
       if Nat.beq (Nat.lor (Nat.lor (nsep d w) base) (nsep d a)) M60 = true then [ins w (ins a r)] else [] else [])
  else []

def kidsU (d : Bool) (maxNext : ℕ) (ws : List ℕ) : List (List ℕ) :=
  (uSplitAux ws []).flatMap (kidsUOne d maxNext (len ws) ws)

def kidsBOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ)
    (a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if isFresh w ws = true then
    (if Nat.ble (Nat.sub sz 1) maxNext = true then
       if Nat.beq (Nat.lor (nsep d w) base) M60 = true then [ins w r] else [] else []) ++
    ((if Nat.ble sz maxNext = true then
       if Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sa) M60 = true then [ins w (ins a r)] else [] else []) ++
    ((if Nat.ble sz maxNext = true then
       if Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sb) M60 = true then [ins w (ins b r)] else [] else []) ++
     (if Nat.ble (Nat.succ sz) maxNext = true then [ins w (ins a (ins b r))] else [])))
  else []

def kidsBPair (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (t : BSplit) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap
    (kidsBOne d maxNext sz ws t.2.1 t.2.2.2.1 (nsep d t.2.1) (nsep d t.2.2.2.1)
      (baseOfB d t.1 t.2.2.1 t.2.2.2.2) (rOfB t.1 t.2.2.1 t.2.2.2.2))

def kidsB (d : Bool) (maxNext : ℕ) (ws : List ℕ) : List (List ℕ) :=
  (outerS ws []).flatMap (kidsBPair d maxNext (len ws) ws)

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by
  cases w <;> rfl

theorem revK_eq (xs : List ℕ) : ∀ (acc : List ℕ) (k : List ℕ → Bool),
    revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro acc k; rfl
  | cons x xs ih =>
    intro acc k
    have e : revK (x :: xs) acc k = revK xs (x :: acc) k := rfl
    rw [e, ih]; simp

theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k : List ℕ → Bool, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : insK w (x :: xs) k =
        Bool.rec (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) := rfl
    rw [e, brec, ih]
    by_cases h : Nat.ble w x = true <;> simp [ins, h]

theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call; cases next c <;> rfl

theorem orB_eq (x y : Bool) : orB x y = (x || y) := by
  cases x <;> rfl

theorem uOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a : ℕ) (pre post : List ℕ) :
    uOne d maxNext sz next ws a (nsep d a) (baseOfU d pre post) pre post =
      (kidsUOne d maxNext sz ws (pre, a, post)).any next := by
  unfold uOne kidsUOne rOfU
  simp only [frc_eq, revK_eq, insK_eq, call_eq, orB_eq, brec]
  cases isFresh (nneg a) ws
  · simp
  · simp only [ite_true, List.any_append]
    generalize Nat.ble sz maxNext = b1
    generalize Nat.beq (Nat.lor (nsep d (nneg a)) (baseOfU d pre post)) M60 = c1
    generalize Nat.ble (Nat.succ sz) maxNext = b2
    generalize Nat.beq (Nat.lor (Nat.lor (nsep d (nneg a)) (baseOfU d pre post)) (nsep d a)) M60 = c2
    cases b1 <;> cases c1 <;> cases b2 <;> cases c2 <;> simp

theorem uAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rest pre : List ℕ,
    uAux d maxNext sz next ws rest pre (cutR d pre) =
      ((uSplitAux rest pre).flatMap (kidsUOne d maxNext sz ws)).any next := by
  intro rest
  induction rest with
  | nil => intro pre; rfl
  | cons a post ih =>
    intro pre
    have e : uAux d maxNext sz next ws (a :: post) pre (cutR d pre) =
        Bool.rec (uAux d maxNext sz next ws post (a :: pre) (Nat.lor (cutR d pre) (nsep d a)))
          true (uOne d maxNext sz next ws a (nsep d a) (Nat.lor (cutR d pre) (ncuts d post)) pre post) := rfl
    have c : Nat.lor (cutR d pre) (nsep d a) = cutR d (a :: pre) := rfl
    have hb : Nat.lor (cutR d pre) (ncuts d post) = baseOfU d pre post := rfl
    rw [e, brec, c, hb, ih, uOne_eq]
    simp only [uSplitAux, List.flatMap_cons, List.any_append]
    cases (kidsUOne d maxNext sz ws (pre, a, post)).any next <;> simp

theorem uScan_eq (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    uScan d maxNext next ws = (kidsU d maxNext ws).any next := by
  have z : (0 : ℕ) = cutR d [] := rfl
  unfold uScan kidsU
  rw [z, uAux_eq]

theorem bOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    bOne d maxNext sz next ws a b sa sb base pre mid post w =
      (kidsBOne d maxNext sz ws a b sa sb base (rOfB pre mid post) w).any next := by
  unfold bOne kidsBOne rOfB
  simp only [frc_eq, revK_eq, insK_eq, call_eq, orB_eq, brec]
  cases isFresh w ws
  · simp
  · simp only [ite_true, List.any_append]
    generalize Nat.ble (Nat.sub sz 1) maxNext = b1
    generalize Nat.beq (Nat.lor (nsep d w) base) M60 = c1
    generalize Nat.ble sz maxNext = b2
    generalize Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sa) M60 = c2
    generalize Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sb) M60 = c3
    generalize Nat.ble (Nat.succ sz) maxNext = b4
    cases b1 <;> cases c1 <;> cases b2 <;> cases c2 <;> cases c3 <;> cases b4 <;> simp

theorem bPair_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) :
    bPair d maxNext sz next ws a b sa sb base pre mid post =
      ((opsN a b).flatMap (kidsBOne d maxNext sz ws a b sa sb base (rOfB pre mid post))).any next := by
  unfold bPair opsN
  simp only [orB_eq, bOne_eq, List.flatMap_cons, List.flatMap_nil, List.any_append,
    List.any_nil, Bool.or_false]

def HP (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (t : BSplit) : Bool :=
  P t.2.1 t.2.2.2.1 (nsep d t.2.1) (nsep d t.2.2.2.1) (baseOfB d t.1 t.2.2.1 t.2.2.2.2)
    t.1 t.2.2.1 t.2.2.2.2

theorem innerAux_eq (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (a : ℕ) (pre : List ℕ) : ∀ rest mid : List ℕ,
    innerAux d P a (nsep d a) pre (cutR d pre) rest mid (cutR d mid) =
      (innerS pre a rest mid).any (HP d P) := by
  intro rest
  induction rest with
  | nil => intro mid; rfl
  | cons b post ih =>
    intro mid
    have e : innerAux d P a (nsep d a) pre (cutR d pre) (b :: post) mid (cutR d mid) =
        Bool.rec (innerAux d P a (nsep d a) pre (cutR d pre) post (b :: mid)
            (Nat.lor (cutR d mid) (nsep d b)))
          true (P a b (nsep d a) (nsep d b) (Nat.lor (Nat.lor (cutR d pre) (cutR d mid)) (ncuts d post))
            pre mid post) := rfl
    have c : Nat.lor (cutR d mid) (nsep d b) = cutR d (b :: mid) := rfl
    rw [e, brec, c, ih]
    simp only [innerS, List.any_cons, HP, baseOfB]
    cases P a b (nsep d a) (nsep d b) (Nat.lor (Nat.lor (cutR d pre) (cutR d mid)) (ncuts d post))
      pre mid post <;> simp

theorem outerAux_eq (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) :
    ∀ ws pre : List ℕ, outerAux d P ws pre (cutR d pre) = (outerS ws pre).any (HP d P) := by
  intro ws
  induction ws with
  | nil => intro pre; rfl
  | cons a rest ih =>
    intro pre
    have e : outerAux d P (a :: rest) pre (cutR d pre) =
        Bool.rec (outerAux d P rest (a :: pre) (Nat.lor (cutR d pre) (nsep d a))) true
          (innerAux d P a (nsep d a) pre (cutR d pre) rest [] 0) := rfl
    have c : Nat.lor (cutR d pre) (nsep d a) = cutR d (a :: pre) := rfl
    have z : (0 : ℕ) = cutR d [] := rfl
    rw [e, brec, c, ih, z, innerAux_eq]
    simp only [outerS, List.any_append]
    cases (innerS pre a rest []).any (HP d P) <;> simp

theorem HP_bPair (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    HP d (bPair d maxNext sz next ws) = fun t => (kidsBPair d maxNext sz ws t).any next := by
  funext t
  simp only [HP, bPair_eq, kidsBPair]

theorem bScan_eq (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    bScan d maxNext next ws = (kidsB d maxNext ws).any next := by
  have z : (0 : ℕ) = cutR d [] := rfl
  unfold bScan kidsB
  rw [z, outerAux_eq, HP_bPair, List.any_flatMap]

theorem noptT_zero_zero (ws : List ℕ) : noptT 0 0 ws = nisGoal ws := rfl

theorem noptT_zero_succ (k : ℕ) (ws : List ℕ) :
    noptT 0 (k + 1) ws =
      (nisGoal ws || (Nat.ble (len ws) (k + 2) && (kidsB false (k + 1) ws).any (noptT 0 k))) := by
  have e : noptT 0 (k + 1) ws =
      Bool.rec (Bool.rec false (bScan false (k + 1) (noptT 0 k) ws) (Nat.ble (len ws) (k + 2)))
        true (nisGoal ws) := rfl
  rw [e, brec, brec, bScan_eq]
  cases nisGoal ws <;> cases Nat.ble (len ws) (k + 2) <;> simp

theorem noptT_succ_succ (tn k : ℕ) (ws : List ℕ) :
    noptT (tn + 1) (k + 1) ws =
      (Nat.ble tn k && Nat.ble (len ws) (k + 1 - tn) &&
        ((kidsU (decide (0 < tn)) (k + 1 - tn) ws).any (noptT tn k) ||
         (kidsB true (k - tn) ws).any (noptT (tn + 1) k))) := by
  have e : noptT (tn + 1) (k + 1) ws =
      Bool.rec false
        (orB (uScan (decide (0 < tn)) (Nat.sub (Nat.succ k) tn) (noptT tn k) ws)
             (bScan true (Nat.sub k tn) (noptT (tn + 1) k) ws))
        (Bool.rec false (Nat.ble (len ws) (Nat.sub (Nat.succ k) tn)) (Nat.ble tn k)) := rfl
  rw [e, brec, brec, orB_eq, uScan_eq, bScan_eq]
  cases Nat.ble tn k <;> cases Nat.ble (len ws) (k + 1 - tn) <;> simp

end Fast

noncomputable section Bridge

theorem beq_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := h ▸ Nat.beq_refl a

theorem negOneP : (-1 : B).toNat = M60 := by decide +kernel
theorem oneW_toNat : one.toNat = M2 := by decide +kernel
theorem zeroW_toNat : zero.toNat = 0 := rfl

theorem nneg_toNat (w : W) : nneg w.toNat = (negW w).toNat := by
  have hM2 : M2 = 2 ^ 256 - 1 := by decide +kernel
  simp only [nneg, negW, BitVec.toNat_not, hM2]
  rfl

theorem nsep_toNat (d : Bool) (w : W) : nsep d w.toNat = (sepW d w).toNat := by
  cases d
  · simp only [nsep, nsep0, sepW, Bool.false_eq_true, ite_false, BitVec.toNat_and, BitVec.toNat_not,
      BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
    rfl
  · simp only [nsep, nsep1, sepW, ite_true, BitVec.toNat_xor,
      BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
    rfl

theorem ncuts_cons (d : Bool) (w : ℕ) (ws : List ℕ) :
    ncuts d (w :: ws) = Nat.lor (nsep d w) (ncuts d ws) := rfl

theorem cutsW_cons (d : Bool) (a : W) (l : List W) :
    cutsW d (a :: l) = sepW d a ||| cutsW d l := rfl

theorem ncuts_map (d : Bool) (l : List W) :
    ncuts d (l.map BitVec.toNat) = (cutsW d l).toNat := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, ncuts_cons, cutsW_cons, BitVec.toNat_or, ih, nsep_toNat]
    rfl

theorem ncuts_append (d : Bool) (l1 l2 : List ℕ) :
    ncuts d (l1 ++ l2) = Nat.lor (ncuts d l1) (ncuts d l2) := by
  induction l1 with
  | nil =>
    have e : ncuts d ([] : List ℕ) = 0 := rfl
    rw [List.nil_append, e]
    exact (Nat.zero_or _).symm
  | cons a l ih =>
    rw [List.cons_append, ncuts_cons, ih, ncuts_cons]
    exact (Nat.or_assoc _ _ _).symm

theorem cutR_eq (d : Bool) (l : List ℕ) : cutR d l = ncuts d l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : cutR d (a :: l) = Nat.lor (cutR d l) (nsep d a) := rfl
    rw [e, ih, ncuts_cons]
    exact Nat.or_comm _ _

theorem ncuts_reverse (d : Bool) (l : List ℕ) : ncuts d l.reverse = ncuts d l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e1 : ncuts d [a] = nsep d a ||| 0 := rfl
    have e2 : ncuts d (a :: l) = nsep d a ||| ncuts d l := rfl
    rw [List.reverse_cons, ncuts_append, ih, e1, e2]
    change (ncuts d l ||| (nsep d a ||| 0)) = (nsep d a ||| ncuts d l)
    rw [Nat.or_zero, Nat.or_comm]

theorem baseOfU_map (d : Bool) (xs zs : List W) :
    baseOfU d (xs.map BitVec.toNat).reverse (zs.map BitVec.toNat) =
      (cutsW d (xs ++ zs)).toNat := by
  rw [← ncuts_map, List.map_append, ncuts_append]
  unfold baseOfU
  rw [cutR_eq, ncuts_reverse]

theorem baseOfB_map (d : Bool) (xs ys zs : List W) :
    baseOfB d (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse (zs.map BitVec.toNat) =
      (cutsW d (xs ++ (ys ++ zs))).toNat := by
  rw [← ncuts_map, List.map_append, List.map_append, ncuts_append, ncuts_append]
  unfold baseOfB
  rw [cutR_eq, cutR_eq, ncuts_reverse, ncuts_reverse]
  exact Nat.or_assoc _ _ _

theorem len_eq (l : List ℕ) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : len (a :: l) = Nat.succ (len l) := rfl
    rw [e, ih]; rfl

theorem memN_eq (w : ℕ) (ws : List ℕ) : memN w ws = true ↔ w ∈ ws := by
  induction ws with
  | nil => simp [memN]
  | cons x xs ih =>
    have e : memN w (x :: xs) = Bool.rec (memN w xs) true (Nat.beq w x) := rfl
    rw [e, brec]
    cases h : Nat.beq w x
    · simp only [Bool.false_eq_true, ite_false, ih, List.mem_cons]
      have hne : w ≠ x := by intro he; subst he; simp at h
      simp [hne]
    · simp only [ite_true, true_iff, List.mem_cons]
      exact Or.inl (Nat.eq_of_beq_eq_true h)

theorem isFresh_true {w : W} {ws : List W} (hp : proper w) (hn : w ∉ ws) :
    isFresh w.toNat (ws.map BitVec.toNat) = true := by
  have hz : Nat.beq w.toNat 0 = false := by
    cases h : Nat.beq w.toNat 0
    · rfl
    · exfalso; apply hp.1; apply BitVec.eq_of_toNat_eq; exact Nat.eq_of_beq_eq_true h
  have ho : Nat.beq w.toNat M2 = false := by
    cases h : Nat.beq w.toNat M2
    · rfl
    · exfalso; apply hp.2; apply BitVec.eq_of_toNat_eq
      rw [oneW_toNat]; exact Nat.eq_of_beq_eq_true h
  have hm : memN w.toNat (ws.map BitVec.toNat) = false := by
    cases h : memN w.toNat (ws.map BitVec.toNat)
    · rfl
    · exfalso
      obtain ⟨x, hx, he⟩ := List.mem_map.mp ((memN_eq _ _).mp h)
      have : x = w := BitVec.eq_of_toNat_eq he
      exact hn (this ▸ hx)
  simp [isFresh, hz, ho, hm]

theorem opsN_map (op : Bool) (a b : W) : (binW op a b).toNat ∈ opsN a.toNat b.toNat := by
  cases op <;> simp [binW, opsN, BitVec.toNat_and, BitVec.toNat_or]

def insW (w : W) : List W → List W
  | [] => [w]
  | x :: xs => if Nat.ble w.toNat x.toNat = true then w :: x :: xs else x :: insW w xs

theorem insW_map (w : W) (l : List W) :
    (insW w l).map BitVec.toNat = ins w.toNat (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [insW, ins, List.map_cons]
    split_ifs
    · rfl
    · rw [List.map_cons, ih]

theorem insW_perm (w : W) (l : List W) : (insW w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [insW]
    split_ifs
    · exact .refl _
    · exact (ih.cons x).trans (.swap _ _ _)

theorem mem_uSplitAux (a : ℕ) (zs : List ℕ) : ∀ xs pre : List ℕ,
    (xs.reverse ++ pre, a, zs) ∈ uSplitAux (xs ++ a :: zs) pre := by
  intro xs
  induction xs with
  | nil => intro pre; simp [uSplitAux]
  | cons x xs ih =>
    intro pre
    simp only [List.cons_append, uSplitAux, List.reverse_cons, List.append_assoc]
    exact List.mem_cons_of_mem _ (ih (x :: pre))

theorem mem_innerS (pre : List ℕ) (a b : ℕ) (zs : List ℕ) : ∀ ys mid : List ℕ,
    (pre, a, ys.reverse ++ mid, b, zs) ∈ innerS pre a (ys ++ b :: zs) mid := by
  intro ys
  induction ys with
  | nil => intro mid; simp [innerS]
  | cons y ys ih =>
    intro mid
    simp only [List.cons_append, innerS, List.reverse_cons, List.append_assoc]
    exact List.mem_cons_of_mem _ (ih (y :: mid))

theorem mem_outerS (a b : ℕ) (ys zs : List ℕ) : ∀ xs pre : List ℕ,
    (xs.reverse ++ pre, a, ys.reverse, b, zs) ∈ outerS (xs ++ a :: (ys ++ b :: zs)) pre := by
  intro xs
  induction xs with
  | nil =>
    intro pre
    simp only [List.nil_append, List.reverse_nil, outerS]
    exact List.mem_append_left _ (by simpa using mem_innerS pre a b zs ys [])
  | cons x xs ih =>
    intro pre
    simp only [List.cons_append, outerS, List.reverse_cons, List.append_assoc]
    exact List.mem_append_right _ (ih (x :: pre))

theorem split_two {α : Type} {a b : α} {l : List α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    (∃ xs ys zs, l = xs ++ a :: (ys ++ b :: zs)) ∨ (∃ xs ys zs, l = xs ++ b :: (ys ++ a :: zs)) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  rcases List.mem_append.mp hb with h | h
  · obtain ⟨s1, s2, rfl⟩ := List.append_of_mem h
    exact .inr ⟨s1, s2, t, by simp⟩
  · rcases List.mem_cons.mp h with h | h
    · exact absurd h.symm hne
    · obtain ⟨t1, t2, rfl⟩ := List.append_of_mem h
      exact .inl ⟨s, t1, t2, rfl⟩

theorem nisGoal_target : nisGoal [target.toNat] = true := by decide +kernel

theorem guard1 {d : Bool} {z : W} {r : List W} (h : cutsW d (z :: r) = -1) :
    Nat.beq (Nat.lor (nsep d z.toNat) (cutsW d r).toNat) M60 = true := by
  rw [cutsW_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, ← nsep_toNat, negOneP] at e
  exact beq_of_eq e

theorem guard2 {d : Bool} {z a : W} {r : List W} (h : cutsW d (z :: a :: r) = -1) :
    Nat.beq (Nat.lor (Nat.lor (nsep d z.toNat) (cutsW d r).toNat) (nsep d a.toNat)) M60 = true := by
  rw [cutsW_cons, cutsW_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, BitVec.toNat_or, ← nsep_toNat, ← nsep_toNat, negOneP] at e
  refine beq_of_eq (Eq.trans ?_ e)
  change (nsep d z.toNat ||| (cutsW d r).toNat ||| nsep d a.toNat) =
    (nsep d z.toNat ||| (nsep d a.toNat ||| (cutsW d r).toNat))
  rw [Nat.or_assoc, Nat.or_comm (cutsW d r).toNat]

theorem uChild_exists {m tn k1 : ℕ} {ws : List W} {a : W} {U : Finset W}
    (hm : m ≤ k1) (hn : ws.Nodup) (hs : ws.toFinset = insert a U)
    (hfresh : negW a ∉ insert a U) (tail : Live m tn (insert (negW a) U)) :
    ∃ cW : List W, cW.Nodup ∧ Live m tn cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsU (decide (0 < tn)) (k1 + 1 - tn) (ws.map BitVec.toNat) := by
  have ha : a ∈ ws := List.mem_toFinset.mp (hs.symm ▸ Finset.mem_insert_self _ _)
  obtain ⟨xs, zs, hsplit⟩ := List.append_of_mem ha
  have perm : ws.Perm (a :: (xs ++ zs)) := hsplit ▸ List.perm_middle
  obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept1 perm hn hs
  have hznew : negW a ∉ kept := fun hu =>
    hfresh (Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hu))
  have hnd : (negW a :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
  have hl2 : Live m tn (negW a :: kept).toFinset := by simpa [hfin] using tail
  have hsz := live_size hl2
  rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hsz
  have hcut := live_cover hl2 rfl
  have hlen1 := perm.length_eq
  simp only [List.length_cons] at hlen1
  have hmap : ws.map BitVec.toNat = xs.map BitVec.toNat ++ a.toNat :: zs.map BitVec.toNat := by
    rw [hsplit]; simp
  have ht := mem_uSplitAux a.toNat (zs.map BitVec.toNat) (xs.map BitVec.toNat) []
  rw [List.append_nil, ← hmap] at ht
  have hfr : isFresh (nneg a.toNat) (ws.map BitVec.toNat) = true := by
    rw [nneg_toNat]
    exact isFresh_true (live_proper tail _ (Finset.mem_insert_self _ _))
      (fun h => hfresh (hs ▸ List.mem_toFinset.mpr h))
  have hr : rOfU (xs.map BitVec.toNat).reverse (zs.map BitVec.toNat) = (xs ++ zs).map BitVec.toNat := by
    simp [rOfU]
  have hbase := baseOfU_map (decide (0 < tn)) xs zs
  have hlenN : len (ws.map BitVec.toNat) = ws.length := by rw [len_eq, List.length_map]
  have live_of (cW : List W) (hp : cW.Perm (negW a :: kept)) : cW.Nodup ∧ Live m tn cW.toFinset := by
    refine ⟨hp.nodup_iff.mpr hnd, ?_⟩
    rw [List.toFinset_eq_of_perm _ _ hp]; exact hl2
  simp only [keepChoices1, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · refine ⟨insW (negW a) (xs ++ zs), (live_of _ (insW_perm _ _)).1, (live_of _ (insW_perm _ _)).2, ?_⟩
    rw [insW_map]
    refine List.mem_flatMap.mpr ⟨_, ht, ?_⟩
    unfold kidsUOne
    dsimp only
    rw [if_pos hfr]
    refine List.mem_append_left _ ?_
    have hle : Nat.ble (len (ws.map BitVec.toNat)) (k1 + 1 - tn) = true := by
      rw [hlenN]; apply Nat.ble_eq_true_of_le; omega
    rw [if_pos hle, hr, hbase, nneg_toNat, if_pos (guard1 hcut)]
    exact List.mem_singleton.mpr rfl
  · have hp : (insW (negW a) (insW a (xs ++ zs))).Perm (negW a :: a :: (xs ++ zs)) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons _)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2, ?_⟩
    rw [insW_map, insW_map]
    refine List.mem_flatMap.mpr ⟨_, ht, ?_⟩
    unfold kidsUOne
    dsimp only
    rw [if_pos hfr]
    refine List.mem_append_right _ ?_
    have hle : Nat.ble (Nat.succ (len (ws.map BitVec.toNat))) (k1 + 1 - tn) = true := by
      rw [hlenN]; apply Nat.ble_eq_true_of_le; simp only [List.length_cons] at hsz; omega
    rw [if_pos hle, hr, hbase, nneg_toNat, if_pos (guard2 hcut)]
    exact List.mem_singleton.mpr rfl

theorem bChild_of_split {m t k1 : ℕ} {ws xs ys zs : List W} {a b : W} {op : Bool} {U : Finset W}
    (hm : m ≤ k1) (hn : ws.Nodup) (hsplit : ws = xs ++ a :: (ys ++ b :: zs))
    (hs : ws.toFinset = insert a (insert b U))
    (hfresh : binW op a b ∉ insert a (insert b U)) (tail : Live m t (insert (binW op a b) U)) :
    ∃ cW : List W, cW.Nodup ∧ Live m t cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsB (decide (0 < t)) (k1 + 1 - t) (ws.map BitVec.toNat) := by
  have p1 : (xs ++ a :: (ys ++ b :: zs)).Perm (a :: (xs ++ (ys ++ b :: zs))) := List.perm_middle
  have p2 : (xs ++ (ys ++ b :: zs)).Perm (b :: (xs ++ (ys ++ zs))) := by
    rw [← List.append_assoc, ← List.append_assoc]; exact List.perm_middle
  have perm : ws.Perm (a :: b :: (xs ++ (ys ++ zs))) := hsplit ▸ p1.trans (p2.cons a)
  obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept2 perm hn hs
  let z := binW op a b
  have hznew : z ∉ kept := fun hu =>
    hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hu)))
  have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
  have hl2 : Live m t (z :: kept).toFinset := by simpa [z, hfin] using tail
  have hsz := live_size hl2
  rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hsz
  have hcut := live_cover hl2 rfl
  have hlen2 := perm.length_eq
  simp only [List.length_cons] at hlen2
  have hmap : ws.map BitVec.toNat = xs.map BitVec.toNat ++
      a.toNat :: (ys.map BitVec.toNat ++ b.toNat :: zs.map BitVec.toNat) := by
    rw [hsplit]; simp
  have ht := mem_outerS a.toNat b.toNat (ys.map BitVec.toNat) (zs.map BitVec.toNat)
    (xs.map BitVec.toNat) []
  rw [List.append_nil, ← hmap] at ht
  have hzN : z.toNat ∈ opsN a.toNat b.toNat := opsN_map op a b
  have hfr : isFresh z.toNat (ws.map BitVec.toNat) = true :=
    isFresh_true (live_proper tail _ (Finset.mem_insert_self _ _))
      (fun h => hfresh (hs ▸ List.mem_toFinset.mpr h))
  have hr : rOfB (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse (zs.map BitVec.toNat) =
      (xs ++ (ys ++ zs)).map BitVec.toNat := by simp [rOfB]
  have hbase := baseOfB_map (decide (0 < t)) xs ys zs
  have hlenN : len (ws.map BitVec.toNat) = ws.length := by rw [len_eq, List.length_map]
  have live_of (cW : List W) (hp : cW.Perm (z :: kept)) : cW.Nodup ∧ Live m t cW.toFinset := by
    refine ⟨hp.nodup_iff.mpr hnd, ?_⟩
    rw [List.toFinset_eq_of_perm _ _ hp]; exact hl2
  simp only [keepChoices2, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · refine ⟨insW z (xs ++ (ys ++ zs)), (live_of _ (insW_perm _ _)).1, (live_of _ (insW_perm _ _)).2, ?_⟩
    rw [insW_map]
    refine List.mem_flatMap.mpr ⟨_, ht, List.mem_flatMap.mpr ⟨z.toNat, hzN, ?_⟩⟩
    unfold kidsBOne
    rw [if_pos hfr]
    refine List.mem_append_left _ ?_
    have hle : Nat.ble (Nat.sub (len (ws.map BitVec.toNat)) 1) (k1 + 1 - t) = true := by
      rw [hlenN]; apply Nat.ble_eq_true_of_le; change ws.length - 1 ≤ k1 + 1 - t; omega
    rw [if_pos hle, hr, hbase, if_pos (guard1 hcut)]
    exact List.mem_singleton.mpr rfl
  · have hp : (insW z (insW a (xs ++ (ys ++ zs)))).Perm (z :: a :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2, ?_⟩
    rw [insW_map, insW_map]
    refine List.mem_flatMap.mpr ⟨_, ht, List.mem_flatMap.mpr ⟨z.toNat, hzN, ?_⟩⟩
    unfold kidsBOne
    rw [if_pos hfr]
    refine List.mem_append_right _ (List.mem_append_left _ ?_)
    have hle : Nat.ble (len (ws.map BitVec.toNat)) (k1 + 1 - t) = true := by
      rw [hlenN]; apply Nat.ble_eq_true_of_le; simp only [List.length_cons] at hsz; omega
    rw [if_pos hle, hr, hbase, if_pos (guard2 hcut)]
    exact List.mem_singleton.mpr rfl
  · have hp : (insW z (insW b (xs ++ (ys ++ zs)))).Perm (z :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2, ?_⟩
    rw [insW_map, insW_map]
    refine List.mem_flatMap.mpr ⟨_, ht, List.mem_flatMap.mpr ⟨z.toNat, hzN, ?_⟩⟩
    unfold kidsBOne
    rw [if_pos hfr]
    refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))
    have hle : Nat.ble (len (ws.map BitVec.toNat)) (k1 + 1 - t) = true := by
      rw [hlenN]; apply Nat.ble_eq_true_of_le; simp only [List.length_cons] at hsz; omega
    rw [if_pos hle, hr, hbase, if_pos (guard2 hcut)]
    exact List.mem_singleton.mpr rfl
  · have hp : (insW z (insW a (insW b (xs ++ (ys ++ zs))))).Perm
        (z :: a :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans (((insW_perm _ _).trans ((insW_perm _ _).cons a)).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2, ?_⟩
    rw [insW_map, insW_map, insW_map]
    refine List.mem_flatMap.mpr ⟨_, ht, List.mem_flatMap.mpr ⟨z.toNat, hzN, ?_⟩⟩
    unfold kidsBOne
    rw [if_pos hfr]
    refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ?_))
    have hle : Nat.ble (Nat.succ (len (ws.map BitVec.toNat))) (k1 + 1 - t) = true := by
      rw [hlenN]; apply Nat.ble_eq_true_of_le; simp only [List.length_cons] at hsz; omega
    rw [if_pos hle, hr]
    exact List.mem_singleton.mpr rfl

theorem bChild_exists {m t k1 : ℕ} {ws : List W} {a b : W} {op : Bool} {U : Finset W}
    (hm : m ≤ k1) (hn : ws.Nodup) (hab : a ≠ b) (hs : ws.toFinset = insert a (insert b U))
    (hfresh : binW op a b ∉ insert a (insert b U)) (tail : Live m t (insert (binW op a b) U)) :
    ∃ cW : List W, cW.Nodup ∧ Live m t cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsB (decide (0 < t)) (k1 + 1 - t) (ws.map BitVec.toNat) := by
  have ha : a ∈ ws := List.mem_toFinset.mp (hs.symm ▸ Finset.mem_insert_self _ _)
  have hb : b ∈ ws := List.mem_toFinset.mp (hs.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  rcases split_two ha hb hab with ⟨xs, ys, zs, e⟩ | ⟨xs, ys, zs, e⟩
  · exact bChild_of_split hm hn e hs hfresh tail
  · exact bChild_of_split (a := b) (b := a) (U := U) hm hn e (by rw [hs, Finset.insert_comm])
      (by rwa [binW_comm op b a, Finset.insert_comm])
      (by rwa [binW_comm op b a])

theorem noptT_complete : ∀ (k : ℕ) (m t : ℕ) (S : Finset W) (ws : List W),
    m ≤ k → ws.Nodup → ws.toFinset = S → Live m t S → noptT t k (ws.map BitVec.toNat) = true := by
  intro k
  induction k with
  | zero =>
    intro m t S ws hm hn hs hl
    have hm0 : m = 0 := by omega
    subst hm0
    obtain ⟨rfl, hS⟩ := hl
    rw [singleton_list hn (hs.trans hS)]
    exact nisGoal_target
  | succ k ih =>
    intro m t S ws hm hn hs hl
    have hsz := live_size hl
    rw [← hs, List.toFinset_card_of_nodup hn] at hsz
    have hlenN : len (ws.map BitVec.toNat) = ws.length := by rw [len_eq, List.length_map]
    induction hl using liveCases with
    | stop =>
      rw [noptT_zero_succ, singleton_list hn hs]
      simp [nisGoal_target]
    | @unary m' tn U a _ hf tail =>
      rw [noptT_succ_succ]
      have htk : Nat.ble tn k = true := Nat.ble_eq_true_of_le (by omega)
      have hlk : Nat.ble (len (ws.map BitVec.toNat)) (k + 1 - tn) = true := by
        rw [hlenN]; apply Nat.ble_eq_true_of_le; omega
      obtain ⟨cW, hcn, hcl, hmem⟩ := uChild_exists (by omega : m' ≤ k) hn hs hf tail
      have hrec := ih m' tn cW.toFinset cW (by omega) hcn rfl hcl
      simp only [htk, hlk, Bool.true_and, Bool.or_eq_true]
      exact Or.inl (List.any_eq_true.mpr ⟨_, hmem, hrec⟩)
    | @binary m' t U a b op _ _ hab hf tail =>
      obtain ⟨cW, hcn, hcl, hmem⟩ := bChild_exists (by omega : m' ≤ k) hn hab hs hf tail
      have hrec := ih m' t cW.toFinset cW (by omega) hcn rfl hcl
      cases t with
      | zero =>
        rw [noptT_zero_succ]
        have hlk : Nat.ble (len (ws.map BitVec.toNat)) (k + 2) = true := by
          rw [hlenN]; apply Nat.ble_eq_true_of_le; omega
        rw [hlk, Bool.true_and, Bool.or_eq_true]
        exact Or.inr (List.any_eq_true.mpr ⟨_, by simpa using hmem, hrec⟩)
      | succ tn =>
        rw [noptT_succ_succ]
        have htk : Nat.ble tn k = true := Nat.ble_eq_true_of_le (by omega)
        have hlk : Nat.ble (len (ws.map BitVec.toNat)) (k + 1 - tn) = true := by
          rw [hlenN]; apply Nat.ble_eq_true_of_le; omega
        simp only [htk, hlk, Bool.true_and, Bool.or_eq_true]
        refine Or.inr (List.any_eq_true.mpr ⟨_, ?_, hrec⟩)
        have : k + 1 - (tn + 1) = k - tn := by omega
        simpa [this] using hmem

def pickBitsN : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a :: l, m => if m % 2 = 1 then a :: pickBitsN l (m / 2) else pickBitsN l (m / 2)

def pickBitsW : List W → ℕ → List W
  | [], _ => []
  | a :: l, m => if m % 2 = 1 then a :: pickBitsW l (m / 2) else pickBitsW l (m / 2)

theorem pickBitsW_map (l : List W) (m : ℕ) :
    (pickBitsW l m).map BitVec.toNat = pickBitsN (l.map BitVec.toNat) m := by
  induction l generalizing m with
  | nil => rfl
  | cons a l ih =>
    simp only [pickBitsW, pickBitsN, List.map_cons]
    split_ifs <;> simp [ih]

theorem filter_eq_pickBitsW (p : W → Bool) (l : List W) :
    ∃ m < 2 ^ l.length, l.filter p = pickBitsW l m := by
  induction l with
  | nil => exact ⟨0, by simp, rfl⟩
  | cons a l ih =>
    obtain ⟨m, hm, heq⟩ := ih
    cases hp : p a
    · refine ⟨2 * m, by simp [Nat.pow_succ]; omega, ?_⟩
      simp [List.filter_cons, hp, pickBitsW, heq]
    · refine ⟨2 * m + 1, by simp [Nat.pow_succ]; omega, ?_⟩
      simp [List.filter_cons, hp, pickBitsW, heq, Nat.mul_add_div]

def isort (l : List ℕ) : List ℕ := l.foldr ins []

def sortK (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [])
    (fun x _ ih k => ih (fun s => frc x (fun x2 => insK x2 s k))) l k

theorem sortK_eq (l : List ℕ) : ∀ k : List ℕ → Bool, sortK l k = k (isort l) := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : sortK (x :: xs) k = sortK xs (fun s => frc x (fun x2 => insK x2 s k)) := rfl
    rw [e, ih, frc_eq, insK_eq]; rfl

def isortW (l : List W) : List W := l.foldr insW []

theorem isortW_map (l : List W) :
    (isortW l).map BitVec.toNat = isort (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have e1 : isortW (x :: xs) = insW x (isortW xs) := rfl
    have e2 : isort (x.toNat :: xs.map BitVec.toNat) =
        ins x.toNat (isort (xs.map BitVec.toNat)) := rfl
    rw [List.map_cons, e1, e2, insW_map, ih]

theorem isortW_perm (l : List W) : (isortW l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (insW_perm x (isortW xs)).trans (ih.cons x)

def rootsA (k t : ℕ) (insN : List ℕ) : List (List ℕ) :=
  ((List.range 64).map (pickBitsN insN)).filter
    (fun ws => Nat.ble ws.length (k + 1 - t) && Nat.beq (ncuts (decide (0 < t)) ws) M60)

def kidsA (k1 t : ℕ) (ws : List ℕ) : List (Bool × List ℕ) :=
  (if 0 < t then (kidsU (decide (0 < t - 1)) (k1 + 1 - (t - 1)) ws).map (fun c => (true, c)) else []) ++
  (kidsB (decide (0 < t)) (k1 + 1 - t) ws).map (fun c => (false, c))

def allKidsA (k1 t : ℕ) (insN : List ℕ) : List (Bool × List ℕ) :=
  (rootsA (k1 + 1) t insN).flatMap (fun ws => kidsA k1 t (isort ws))

def deadA (k1 t : ℕ) (p : Bool × List ℕ) : Bool :=
  sortK p.2 (fun c2 => Bool.rec true false (Bool.rec (noptT t k1 c2) (noptT (t - 1) k1 c2) p.1))

theorem deadA_eq (k1 t : ℕ) (isU : Bool) (c : List ℕ) :
    deadA k1 t (isU, c) = !(if isU then noptT (t - 1) k1 (isort c) else noptT t k1 (isort c)) := by
  unfold deadA
  rw [sortK_eq, brec, brec]
  cases isU
  · cases noptT t k1 (isort c) <;> rfl
  · cases noptT (t - 1) k1 (isort c) <;> rfl

theorem all_chunk {α : Type} (p : α → Bool) (l : List α) (i n : ℕ)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop (i + n)).all p = true) :
    (l.drop i).all p = true := by
  have e : (l.drop i).take n ++ l.drop (i + n) = l.drop i := by
    rw [← List.drop_drop]; exact List.take_append_drop n (l.drop i)
  rw [← e, List.all_append, h1, h2]; rfl

theorem all_first {α : Type} (p : α → Bool) (l : List α) (n : ℕ)
    (h1 : (l.take n).all p = true) (h2 : (l.drop n).all p = true) : l.all p = true := by
  have e : l.take n ++ l.drop n = l := List.take_append_drop n l
  rw [← e, List.all_append, h1, h2]; rfl

theorem all_next {α : Type} (p : α → Bool) (l : List α) (i n j : ℕ) (hj : i + n = j)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop j).all p = true) :
    (l.drop i).all p = true := by
  subst hj; exact all_chunk p l i n h1 h2

end Bridge

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def bit (k : Fin 256) (z : W) : Bool := z[k.val]

def gv (w : List W) (g : Gate) : W :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (binW false) one
  | .or => xs.foldr (binW true) zero
  | .not => negW (xs.headD zero)
  | _ => zero

def execute (gs : List Gate) (w : List W) : List W :=
  gs.foldl (fun l g => l ++ [gv l g]) w

def represented (w : List W) (v : W) : Prop := v ∈ w ∨ ¬proper v

theorem get_rep (w : List W) (i : ℕ) : represented w (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact Or.inr (fun h => h.1 rfl)
  | some a => exact Or.inl (List.mem_of_getElem? h)

theorem or_one (x : W) : x ||| one = one := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  rw [BitVec.getElem_or, one, BitVec.getElem_allOnes, Bool.or_true]

theorem binW_laws (a : W) :
    binW false a one = a ∧ binW true a zero = a ∧
    binW false a zero = zero ∧ binW true a one = one ∧
    binW false a a = a ∧ binW true a a = a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact BitVec.and_allOnes
  · exact BitVec.or_zero
  · exact BitVec.and_zero
  · exact or_one a
  · exact BitVec.and_self
  · exact BitVec.or_self

theorem negW_laws : negW zero = one ∧ negW one = zero := by
  constructor
  · apply BitVec.eq_of_getElem_eq; intro i hi; simp [negW, zero, one]
  · apply BitVec.eq_of_getElem_eq; intro i hi; simp [negW, zero, one]

theorem operand_cases {w : List W} {a : W} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)

def isNot (op : GateOp) : Bool := match op with | .not => true | _ => false

def witness (allow : Bool) (w : List W) (z : W) : Prop :=
  (allow = true ∧ ∃ a ∈ w, proper a ∧ z = negW a) ∨
  (∃ d a b, a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = binW d a b)

theorem bin_rep {w a b} (d : Bool) (ha : represented w a) (hb : represented w b) :
    represented w (binW d a b) ∨ witness false w (binW d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a0, az, ao, aa, aa'⟩ := binW_laws a
  obtain ⟨b1, b0, bz, bo, bb, bb'⟩ := binW_laws b
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · rw [binW_comm]; cases d <;> simp_all
  · rw [binW_comm]; cases d <;> simp_all
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · cases d <;> simp_all
  · cases d <;> simp_all
  by_cases he : a = b
  · subst b; cases d <;> simp_all
  exact Or.inr (Or.inr ⟨d, a, b, ham, hbm, hap, hbp, he, rfl⟩)

theorem gate_rep (w : List W) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    represented w (gv w g) ∨ witness (isNot g.op) w (gv w g) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  have nx (a : W) (ha : represented w a) : represented w (negW a) ∨ witness true w (negW a) := by
    rcases operand_cases ha with rfl | rfl | ⟨hm, hp⟩
    · exact Or.inl (negW_laws.1 ▸ ro)
    · exact Or.inl (negW_laws.2 ▸ rz)
    · exact Or.inr (Or.inl ⟨rfl, a, hm, hp, rfl⟩)
  cases l with
  | nil =>
    rcases ho with rfl | rfl | rfl
    · exact Or.inl ro
    · exact Or.inl rz
    · exact nx _ rz
  | cons i l =>
    cases l with
    | nil =>
      rcases ho with rfl | rfl | rfl
      · simpa only [gv, isNot, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
          (binW_laws _).1] using Or.inl (b := witness false w (w.getD i zero)) (get_rep w i)
      · simpa only [gv, isNot, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
          (binW_laws _).2.1] using Or.inl (b := witness false w (w.getD i zero)) (get_rep w i)
      · exact nx _ (get_rep w i)
    | cons j l =>
      cases l with
      | cons _ _ => simp at hl
      | nil =>
        rcases ho with rfl | rfl | rfl
        · simpa only [gv, isNot, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
            (binW_laws _).1] using bin_rep false (get_rep w i) (get_rep w j)
        · simpa only [gv, isNot, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
            (binW_laws _).2.1] using bin_rep true (get_rep w i) (get_rep w j)
        · exact nx _ (get_rep w i)

theorem pull_gate {flag : Bool} {w : List W} {z : W} {k t S} (h : Live k t S)
    (hz : represented w z ∨ witness flag w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' t' S', k' ≤ k + 1 ∧ t' ≤ t + flag.toNat ∧ Live k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, t, S, by omega, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | (⟨flagOn, a, ha, hp', eq⟩ | ⟨d, a, b, ha, hb, pa, pb, hab, eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (negW a)
        have ht : Live k t (insert (negW a) U) := by simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : negW a ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_, _, _, Nat.le_refl _, by simp [flagOn], Live.unary hp' hf ht,
          by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (binW d a b)
        have ht : Live k t (insert (binW d a b) U) := by simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : binW d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, _, Nat.le_refl _, by omega, Live.binary pa pb hab hf ht,
          by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k, t, S, by omega, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

theorem extract (gs : List Gate) (w : List W)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hout : target ∈ execute gs w) :
    ∃ k t S, k ≤ gs.length ∧ t ≤ gs.countP (fun g => isNot g.op) ∧ Live k t S ∧ ∀ a ∈ S, a ∈ w := by
  induction gs generalizing w with
  | nil => exact ⟨0, 0, {target}, by simp, by simp, Live.stop, by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k, t, S, hk, hcount, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (by simp [ha])) hout
    obtain ⟨l, u, T, hl, hcnt, hu, hT⟩ := pull_gate ht (gate_rep w g (legal g (by simp))) hs
    refine ⟨l, u, T, by simp; omega, ?_, hu, hT⟩
    cases hf : isNot g.op <;> simp [List.countP_cons, hf] at hcnt ⊢ <;> omega

theorem bit_zero (k : Fin 256) : bit k zero = false := by
  change (0#256)[k.val] = false; simp
theorem bit_one (k : Fin 256) : bit k one = true := by
  change (BitVec.allOnes 256)[k.val] = true; rw [BitVec.getElem_allOnes]
theorem bit_negW (k : Fin 256) (a : W) : bit k (negW a) = !(bit k a) := by
  simp [bit, negW]
theorem bit_binW (k : Fin 256) (d : Bool) (a b : W) :
    bit k (binW d a b) = if d then bit k a || bit k b else bit k a && bit k b := by
  cases d <;> simp [bit, binW]

theorem b_read (k : Fin 256) (w : List W) (j : ℕ) :
    (w.map (bit k)).getD j false = bit k (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero k).symm
  | some _ => rfl

theorem run_bit (k : Fin 256) (g : Gate) (w : List W)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit k (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit k)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one k
    | cons a l ih =>
      change bit k (binW false _ _) = (_ && _)
      rw [bit_binW]; exact congrArg (fun x => bit k (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero k
    | cons a l ih =>
      change bit k (binW true _ _) = (_ || _)
      rw [bit_binW]; exact congrArg (fun x => bit k (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit k (negW zero) = !false
      rw [bit_negW, bit_zero]
    | cons _ _ => exact bit_negW k _

theorem execute_bits (gs : List Gate) (k : Fin 256) (w : List W)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit k) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)])
      (w.map (bit k)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit k g w (hg g (by simp))]

def inputs : List W := [(BitVec.ofNat 256 (((((((((0 : ℕ) <<< 64 ||| 0x8e38e38e38e38e38) : ℕ) <<< 64 ||| 0xe38e38e38e38e38e) : ℕ) <<< 64 ||| 0xff03f03f03ffc0fc) : ℕ) <<< 64 ||| 0xfc0fff03f03f03f) : ℕ)), (BitVec.ofNat 256 (((((((((0 : ℕ) <<< 64 ||| 0x5145145145145145) : ℕ) <<< 64 ||| 0x1451451451451451) : ℕ) <<< 64 ||| 0xc0fc0fc0fff03f03) : ℕ) <<< 64 ||| 0xf03ffc0fc0fc0fff) : ℕ)), (BitVec.ofNat 256 (((((((((0 : ℕ) <<< 64 ||| 0xe79e79e79e79e79e) : ℕ) <<< 64 ||| 0x79e79e79e79e79e7) : ℕ) <<< 64 ||| 0xfc0ffffc003f03) : ℕ) <<< 64 ||| 0xffff000fc0ffffc0) : ℕ)), (BitVec.ofNat 256 (((((((((0 : ℕ) <<< 64 ||| 0xb2cb2cb2cb2cb2cb) : ℕ) <<< 64 ||| 0x2cb2cb2cb2cb2cb2) : ℕ) <<< 64 ||| 0x3f03f000fc0fc0fc) : ℕ) <<< 64 ||| 0x3f03f03f000fc0) : ℕ)), (BitVec.ofNat 256 (((((((((0 : ℕ) <<< 64 ||| 0x38e38e38e38e38e3) : ℕ) <<< 64 ||| 0x8e38e38e38e38e38) : ℕ) <<< 64 ||| 0x3ffff000000ff) : ℕ) <<< 64 ||| 0xffc000003ffff000) : ℕ)), (BitVec.ofNat 256 (((((((((0 : ℕ) <<< 64 ||| 0x3cf3cf3cf3cf3cf3) : ℕ) <<< 64 ||| 0xcf3cf3cf3cf3cf3c) : ℕ) <<< 64 ||| 0x3ffc0000000fff00) : ℕ) <<< 64 ||| 0x3ffc0000000) : ℕ))]
def edgeTest (x : Fin 6 → Bool) := Nat.testBit 16927037348127492232 (PEqualNP.MetaComplexity.tableIndex x)
def codes : List Nat := [3, 3, 3, 3, 3, 3, 14, 14, 14, 14, 14, 14, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 25, 25, 25, 25, 25, 25, 38, 38, 38, 38, 38, 38, 41, 41, 41, 41, 41, 41, 3, 3, 3, 3, 3, 3, 14, 14, 14, 14, 14, 14, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 25, 25, 25, 25, 25, 25, 38, 38, 38, 38, 38, 38, 41, 41, 41, 41, 41, 41, 3, 3, 3, 3, 3, 3, 14, 14, 14, 14, 14, 14, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 25, 25, 25, 25, 25, 25, 38, 38, 38, 38, 38, 38, 41, 41, 41, 41, 41, 41, 3, 3, 6, 13, 37, 49, 58, 60, 6, 13, 37, 49, 58, 60, 6, 13, 37, 49, 58, 60, 6, 13, 37, 49, 58, 60, 6, 13, 37, 49, 58, 60, 6, 13, 37, 49, 58, 60, 6, 13, 37, 49, 58, 60, 6, 13, 37, 49, 58, 60, 6, 13, 37, 49, 58, 60, 6, 13, 37, 49, 58, 60, 6, 13, 37, 49, 58, 60, 6, 13, 37, 49, 58, 60, 6, 13, 37, 49, 58, 60, 6, 13, 37, 49, 58, 60, 6, 13, 37, 49, 58, 60, 6, 13, 37, 49, 58, 60, 6, 13, 37, 49, 58, 60, 6, 13, 37, 49, 58, 60, 6, 13, 37, 49, 58, 60, 6, 13, 37, 49, 58, 60, 6, 13, 37, 49, 58, 60, 6, 13]
def sample (k : Fin 256) (i : Fin 6) : Bool := (codes.getD k.val 0).testBit i.val
theorem inputs_nodup : inputs.Nodup := by decide +kernel

theorem inputs_len : inputs.length = 6 := rfl

set_option maxRecDepth 32000 in
theorem sample_inputs : ∀ k : Fin 256,
    inputs.map (bit k) = List.ofFn (sample k) := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem sample_target : ∀ k : Fin 256, edgeTest (sample k) = bit k target := by
  decide +kernel

theorem circuit_target (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (hrep : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = edgeTest x) :
    target ∈ execute C.gates inputs := by
  let w := execute C.gates inputs
  have project (k : Fin 256) : bit k (w.getD C.output zero) = bit k target := by
    rw [← b_read]
    change ((execute C.gates inputs).map (bit k)).getD C.output false = _
    rw [execute_bits _ _ _ (fun g hg => (h g hg).1), sample_inputs k]
    exact (hrep (sample k)).trans (sample_target k)
  have et : w.getD C.output zero = target := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    exact project ⟨i, hi⟩
  have rep := get_rep w C.output
  rw [et] at rep
  exact rep.resolve_right (fun hn => hn target_proper)

end PEqualNP.Outside.V_meta_77279__k10_aux.Mono

namespace PEqualNP.Outside.V_meta_77279__k10_aux.Mono

def possible (k : ℕ) (xs : List ℕ) : Prop :=
  ∃ (m : ℕ) (w : List W), m ≤ k ∧ w.Nodup ∧ w.map BitVec.toNat = xs ∧ Live m 0 w.toFinset

def childrenOf (k : ℕ) (xs : List ℕ) := (kidsB false (k+1) xs).map isort

theorem nextPossible {k : ℕ} {xs : List ℕ} (hp : possible (k+1) xs) :
    nisGoal xs = true ∨ ∃ y ∈ childrenOf k xs, possible k y := by
  obtain ⟨m,w,hm,hn,rfl,hl⟩ := hp
  cases m with
  | zero =>
    obtain ⟨_,hs⟩ := hl
    rw [singleton_list hn hs]
    exact Or.inl nisGoal_target
  | succ m =>
    rcases hl with ⟨t,U,a,ht,_⟩ | ⟨U,a,b,op,he,_,_,hab,hf,tail⟩
    · omega
    · obtain ⟨v,vn,vl,vm⟩ := bChild_exists (by omega : m ≤ k) hn hab he hf tail
      have pp := isortW_perm v
      refine Or.inr ⟨isort (v.map BitVec.toNat), List.mem_map.mpr ⟨_,vm,rfl⟩, m,isortW v,by omega,pp.nodup_iff.mpr vn,isortW_map _,?_⟩
      rwa [List.toFinset_eq_of_perm _ _ pp]

theorem deadOf {k : ℕ} {xs : List ℕ} (hn : noptT 0 k xs = false) : ¬ possible k xs := by
  rintro ⟨m,v,hm,hv,rfl,hl⟩
  have yes := noptT_complete k m 0 v.toFinset v hm hv rfl hl
  simp [hn] at yes

theorem nodeDead {k : ℕ} {xs : List ℕ} (hn : nisGoal xs = false)
    (hs : ∀ y ∈ childrenOf k xs, ¬ possible k y) : ¬ possible (k+1) xs := by
  intro hp
  rcases nextPossible hp with h | ⟨y,hm,h⟩
  · simp [hn] at h
  · exact hs y hm h

end PEqualNP.Outside.V_meta_77279__k10_aux.Mono

namespace PEqualNP.Outside.V_meta_77279__k10_aux.Mono
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def allDead (k : ℕ) (xs : List (List ℕ)) := ∀ y ∈ xs, ¬ possible k y
theorem noneDead (k : ℕ) : allDead k [] := by simp [allDead]
theorem addDead {k : ℕ} {x : List ℕ} {xs : List (List ℕ)} (h : ¬ possible k x) (hs : allDead k xs) :
    allDead k (x::xs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact h
  · exact hs y hy
theorem branchDead {k : ℕ} {xs : List ℕ} (L : List (List ℕ)) (h0 : nisGoal xs = false)
    (he : childrenOf k xs = L) (h : allDead k L) : ¬ possible (k+1) xs :=
  nodeDead h0 (he ▸ h)
def word0 : ℕ := (0xfc000000003f000 + 0x3f00000000 * 2^64)
def word1 : ℕ := (0xf000000000fc0000 + 0xfc000000003 * 2^64)
def word2 : ℕ := (0x3f000000 + 0x3f000000000fc * 2^64)
def word3 : ℕ := (0xfc000000003f + 0xc000000003f00000 * 2^64)
def word4 : ℕ := (0x8208208208208208 * 2^128 + 0x820820820820820 * 2^192)
def word5 : ℕ := (0xfc000003f03f000 + 0x3f03f000000fc * 2^64 + 0x8208208208208208 * 2^128 + 0x820820820820820 * 2^192)
def word6 : ℕ := (0xfc0fc003f03f03f + 0xc003f03f03f000fc * 2^64 + 0x8208208208208208 * 2^128 + 0x820820820820820 * 2^192)
def word7 : ℕ := (0x3f000000000 + 0x3f000000000fc000 * 2^64 + 0xc30c30c30c30c30c * 2^128 + 0xc30c30c30c30c30 * 2^192)
def word8 : ℕ := (0xfc003f03f03f000 + 0x3f03f03f000fc0fc * 2^64 + 0xc30c30c30c30c30c * 2^128 + 0xc30c30c30c30c30 * 2^192)
def word9 : ℕ := (0x3f000000000fc0 + 0xfc000000 * 2^64 + 0x410410410410410 * 2^128 + 0x1041041041041041 * 2^192)
def word10 : ℕ := (0xf000000000fc0000 + 0xfc000000003 * 2^64 + 0x410410410410410 * 2^128 + 0x1041041041041041 * 2^192)
def word11 : ℕ := (0xf03f000000fc0fc0 + 0xfc0fc000003 * 2^64 + 0x410410410410410 * 2^128 + 0x1041041041041041 * 2^192)
def word12 : ℕ := (0xfc0000000 + 0xfc000000003f00 * 2^64 + 0x410410410410410 * 2^128 + 0x1041041041041041 * 2^192)
def word13 : ℕ := (0xf000000fc0fc0000 + 0xfc0fc000003f03 * 2^64 + 0x410410410410410 * 2^128 + 0x1041041041041041 * 2^192)
def word14 : ℕ := (0x820820820820820 * 2^128 + 0x2082082082082082 * 2^192)
def word15 : ℕ := (0xffc0000000fff000 + 0xfff00000003 * 2^64 + 0x820820820820820 * 2^128 + 0x2082082082082082 * 2^192)
def word16 : ℕ := (0xfc0000000 + 0xfc000000003f00 * 2^64 + 0x4924924924924924 * 2^128 + 0x2492492492492492 * 2^192)
def word17 : ℕ := (0xffc0000fc0fff000 + 0xfc0fff00003f03 * 2^64 + 0x4924924924924924 * 2^128 + 0x2492492492492492 * 2^192)
def word18 : ℕ := (0xffc000003ffff000 + 0x3ffff000000ff * 2^64 + 0x8a28a28a28a28a28 * 2^128 + 0x28a28a28a28a28a2 * 2^192)
def word19 : ℕ := (0x3ffc0000000 + 0x3ffc0000000fff00 * 2^64 + 0xcb2cb2cb2cb2cb2c * 2^128 + 0x2cb2cb2cb2cb2cb2 * 2^192)
def word20 : ℕ := (0x3f000000 + 0x3f000000000fc * 2^64 + 0xc30c30c30c30c30 * 2^128 + 0x30c30c30c30c30c3 * 2^192)
def word21 : ℕ := (0x3f00003f000fc0 + 0x3f000fc0000fc * 2^64 + 0xc30c30c30c30c30 * 2^128 + 0x30c30c30c30c30c3 * 2^192)
def word22 : ℕ := (0xf00000003ffc0000 + 0x3ffc0000000ff * 2^64 + 0xc30c30c30c30c30 * 2^128 + 0x30c30c30c30c30c3 * 2^192)
def word23 : ℕ := (0xffc000003ffff000 + 0x3ffff000000ff * 2^64 + 0xc30c30c30c30c30 * 2^128 + 0x30c30c30c30c30c3 * 2^192)
def word24 : ℕ := (0x3f000000000 + 0x3f000000000fc000 * 2^64 + 0xc30c30c30c30c30 * 2^128 + 0x30c30c30c30c30c3 * 2^192)
def word25 : ℕ := (0x3f03f000000 + 0x3f03f000000fc0fc * 2^64 + 0xc30c30c30c30c30 * 2^128 + 0x30c30c30c30c30c3 * 2^192)
def word26 : ℕ := (0x3ffc0000000 + 0x3ffc0000000fff00 * 2^64 + 0xc30c30c30c30c30 * 2^128 + 0x30c30c30c30c30c3 * 2^192)
def word27 : ℕ := (0x3ffc0000000 + 0x3ffc0000000fff00 * 2^64 + 0x4d34d34d34d34d34 * 2^128 + 0x34d34d34d34d34d3 * 2^192)
def word28 : ℕ := (0x8e38e38e38e38e38 * 2^128 + 0x38e38e38e38e38e3 * 2^192)
def word29 : ℕ := (0xffc000003ffff000 + 0x3ffff000000ff * 2^64 + 0x8e38e38e38e38e38 * 2^128 + 0x38e38e38e38e38e3 * 2^192)
def word30 : ℕ := (0xfc0000000 + 0xfc000000003f00 * 2^64 + 0x8e38e38e38e38e38 * 2^128 + 0x38e38e38e38e38e3 * 2^192)
def word31 : ℕ := (0x3f000000000 + 0x3f000000000fc000 * 2^64 + 0x8e38e38e38e38e38 * 2^128 + 0x38e38e38e38e38e3 * 2^192)
def word32 : ℕ := (0x3ffc0000000 + 0x3ffc0000000fff00 * 2^64 + 0xcf3cf3cf3cf3cf3c * 2^128 + 0x3cf3cf3cf3cf3cf3 * 2^192)
def word33 : ℕ := (0xffc003ffc0fff000 + 0x3ffc0fff000fff03 * 2^64 + 0xcf3cf3cf3cf3cf3c * 2^128 + 0x3cf3cf3cf3cf3cf3 * 2^192)
def word34 : ℕ := (0xfc003ffff03f000 + 0x3ffff03f000ffffc * 2^64 + 0xcf3cf3cf3cf3cf3c * 2^128 + 0x3cf3cf3cf3cf3cf3 * 2^192)
def word35 : ℕ := (0xffc003fffffff000 + 0x3fffffff000fffff * 2^64 + 0xcf3cf3cf3cf3cf3c * 2^128 + 0x3cf3cf3cf3cf3cf3 * 2^192)
def word36 : ℕ := (0xf03f000fc0fc0fc0 + 0xfc0fc0fc003f03 * 2^64 + 0x1041041041041041 * 2^128 + 0x4104104104104104 * 2^192)
def word37 : ℕ := (0xf03ffc0fc0fc0fff + 0xc0fc0fc0fff03f03 * 2^64 + 0x1041041041041041 * 2^128 + 0x4104104104104104 * 2^192)
def word38 : ℕ := (0xf03f000fc0fc0fc0 + 0xfc0fc0fc003f03 * 2^64 + 0x1451451451451451 * 2^128 + 0x5145145145145145 * 2^192)
def word39 : ℕ := (0xf03ffc0fc0fc0fff + 0xc0fc0fc0fff03f03 * 2^64 + 0x1451451451451451 * 2^128 + 0x5145145145145145 * 2^192)
def word40 : ℕ := (0xfffffc0fffffffff + 0xc0fffffffff03fff * 2^64 + 0x9659659659659659 * 2^128 + 0x5965965965965965 * 2^192)
def word41 : ℕ := (0xffff000fc0ffffc0 + 0xfc0ffffc003f03 * 2^64 + 0x1861861861861861 * 2^128 + 0x6186186186186186 * 2^192)
def word42 : ℕ := (0xfffffc0fc0ffffff + 0xc0fc0ffffff03f03 * 2^64 + 0x1c71c71c71c71c71 * 2^128 + 0x71c71c71c71c71c7 * 2^192)
def word43 : ℕ := (0xfffffc0fffffffff + 0xc0fffffffff03fff * 2^64 + 0x9e79e79e79e79e79 * 2^128 + 0x79e79e79e79e79e7 * 2^192)
def word44 : ℕ := (0xf03fffffc0fc0fff + 0xfffc0fc0ffffff03 * 2^64 + 0xdf7df7df7df7df7d * 2^128 + 0x7df7df7df7df7df7 * 2^192)
def word45 : ℕ := (0xffffffffffffffff + 0xffffffffffffffff * 2^64 + 0xdf7df7df7df7df7d * 2^128 + 0x7df7df7df7df7df7 * 2^192)
def word46 : ℕ := (0x3f03f000000 + 0x3f03f000000fc0fc * 2^64 + 0x2082082082082082 * 2^128 + 0x8208208208208208 * 2^192)
def word47 : ℕ := (0xfff03f00003f + 0xff03f00003ffc0fc * 2^64 + 0x2082082082082082 * 2^128 + 0x8208208208208208 * 2^192)
def word48 : ℕ := (0xfc000000003f000 + 0x3f00000000 * 2^64 + 0x6186186186186186 * 2^128 + 0x8618618618618618 * 2^192)
def word49 : ℕ := (0xfc003f03f03f000 + 0x3f03f03f000fc0fc * 2^64 + 0x6186186186186186 * 2^128 + 0x8618618618618618 * 2^192)
def word50 : ℕ := (0xfc003f03f03f000 + 0x3f03f03f000fc0fc * 2^64 + 0xa28a28a28a28a28a * 2^128 + 0x8a28a28a28a28a28 * 2^192)
def word51 : ℕ := (0xfc0fff03f03f03f + 0xff03f03f03ffc0fc * 2^64 + 0xe38e38e38e38e38e * 2^128 + 0x8e38e38e38e38e38 * 2^192)
def word52 : ℕ := (0x3f000000000fc0 + 0xfc000000 * 2^64 + 0x28a28a28a28a28a2 * 2^128 + 0xa28a28a28a28a28a * 2^192)
def word53 : ℕ := (0xffff000000ffffc0 + 0xffffc000003 * 2^64 + 0x28a28a28a28a28a2 * 2^128 + 0xa28a28a28a28a28a * 2^192)
def word54 : ℕ := (0x3f03f03f000fc0 + 0x3f03f000fc0fc0fc * 2^64 + 0x28a28a28a28a28a2 * 2^128 + 0xa28a28a28a28a28a * 2^192)
def word55 : ℕ := (0xffc0fff03ffff03f + 0xff03ffff03ffc0ff * 2^64 + 0xebaebaebaebaebae * 2^128 + 0xaebaebaebaebaeba * 2^192)
def word56 : ℕ := (0x3f03f03f000fc0 + 0x3f03f000fc0fc0fc * 2^64 + 0x2cb2cb2cb2cb2cb2 * 2^128 + 0xb2cb2cb2cb2cb2cb * 2^192)
def word57 : ℕ := (0xffff03f03fffffc0 + 0x3f03fffffc0fc0ff * 2^64 + 0x2cb2cb2cb2cb2cb2 * 2^128 + 0xb2cb2cb2cb2cb2cb * 2^192)
def word58 : ℕ := (0xfff03f03f03ffc0 + 0x3f03f03ffc0fc0fc * 2^64 + 0xaebaebaebaebaeba * 2^128 + 0xbaebaebaebaebaeb * 2^192)
def word59 : ℕ := (0xffff03f03fffffc0 + 0x3f03fffffc0fc0ff * 2^64 + 0xaebaebaebaebaeba * 2^128 + 0xbaebaebaebaebaeb * 2^192)
def word60 : ℕ := (0x3f03ffff000fc0 + 0x3ffff000fc0ffffc * 2^64 + 0xefbefbefbefbefbe * 2^128 + 0xbefbefbefbefbefb * 2^192)
def word61 : ℕ := (0xffff03ffffffffc0 + 0x3ffffffffc0fffff * 2^64 + 0xefbefbefbefbefbe * 2^128 + 0xbefbefbefbefbefb * 2^192)
def word62 : ℕ := (0xffffff03f03ffff + 0xff03f03fffffc0fc * 2^64 + 0xefbefbefbefbefbe * 2^128 + 0xbefbefbefbefbefb * 2^192)
def word63 : ℕ := (0xffc0fff03ffff03f + 0xff03ffff03ffc0ff * 2^64 + 0xefbefbefbefbefbe * 2^128 + 0xbefbefbefbefbefb * 2^192)
def word64 : ℕ := (0xfffffff03fffffff + 0xff03ffffffffc0ff * 2^64 + 0xefbefbefbefbefbe * 2^128 + 0xbefbefbefbefbefb * 2^192)
def word65 : ℕ := (0xfc0ffffff03f03f + 0xfffff03f03fffffc * 2^64 + 0xefbefbefbefbefbe * 2^128 + 0xbefbefbefbefbefb * 2^192)
def word66 : ℕ := (0xffc0fffffffff03f + 0xffffffff03ffffff * 2^64 + 0xefbefbefbefbefbe * 2^128 + 0xbefbefbefbefbefb * 2^192)
def word67 : ℕ := (0xffffffffffffffff + 0xffffffffffffffff * 2^64 + 0xf7df7df7df7df7df * 2^128 + 0xdf7df7df7df7df7d * 2^192)
def word68 : ℕ := (0xf03f000fc0fc0fc0 + 0xfc0fc0fc003f03 * 2^64 + 0x38e38e38e38e38e3 * 2^128 + 0xe38e38e38e38e38e * 2^192)
def word69 : ℕ := (0xffff000fc0ffffc0 + 0xfc0ffffc003f03 * 2^64 + 0x79e79e79e79e79e7 * 2^128 + 0xe79e79e79e79e79e * 2^192)
def word70 : ℕ := (0xffff000fffffffc0 + 0xfffffffc003fff * 2^64 + 0xfbefbefbefbefbef * 2^128 + 0xefbefbefbefbefbe * 2^192)
def word71 : ℕ := (0xffffffffffffffff + 0xffffffffffffffff * 2^64 + 0xfbefbefbefbefbef * 2^128 + 0xefbefbefbefbefbe * 2^192)
def word72 : ℕ := (0xf03ffffffffc0fff + 0xffffffc0ffffffff * 2^64 + 0x3cf3cf3cf3cf3cf3 * 2^128 + 0xf3cf3cf3cf3cf3cf * 2^192)
def word73 : ℕ := (0xffff03ffffffffc0 + 0x3ffffffffc0fffff * 2^64 + 0x7df7df7df7df7df7 * 2^128 + 0xf7df7df7df7df7df * 2^192)
def word74 : ℕ := (0xfffffc0fc0ffffff + 0xc0fc0ffffff03f03 * 2^64 + 0x7df7df7df7df7df7 * 2^128 + 0xf7df7df7df7df7df * 2^192)
def word75 : ℕ := (0xffffffffffffffff + 0xffffffffffffffff * 2^64 + 0x7df7df7df7df7df7 * 2^128 + 0xf7df7df7df7df7df * 2^192)
def word76 : ℕ := (0xffffffffffffffff + 0xffffffffffffffff * 2^64 + 0xbefbefbefbefbefb * 2^128 + 0xfbefbefbefbefbef * 2^192)
def word77 : ℕ := (0xffff000fffffffc0 + 0xfffffffc003fff * 2^64 + 0xffffffffffffffff * 2^128 + 0xffffffffffffffff * 2^192)
def word78 : ℕ := (0xffff03ffc0ffffc0 + 0x3ffc0ffffc0fff03 * 2^64 + 0xffffffffffffffff * 2^128 + 0xffffffffffffffff * 2^192)
def word79 : ℕ := (0xffff03ffffffffc0 + 0x3ffffffffc0fffff * 2^64 + 0xffffffffffffffff * 2^128 + 0xffffffffffffffff * 2^192)
def word80 : ℕ := (0xfffffc0fffffffff + 0xc0fffffffff03fff * 2^64 + 0xffffffffffffffff * 2^128 + 0xffffffffffffffff * 2^192)
def word81 : ℕ := (0xf03ffffffffc0fff + 0xffffffc0ffffffff * 2^64 + 0xffffffffffffffff * 2^128 + 0xffffffffffffffff * 2^192)

def state0 : List ℕ := [word28, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed0 : ¬ possible 8 state0 := deadOf (by decide +kernel)

def state1 : List ℕ := [word10, word29, word35, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1 : ¬ possible 7 state1 := deadOf (by decide +kernel)

def state2 : List ℕ := [word35, word39, word43, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed2 : ¬ possible 7 state2 := deadOf (by decide +kernel)

def state3 : List ℕ := [word29, word35, word39, word43, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed3 : ¬ possible 7 state3 := deadOf (by decide +kernel)

def state4 : List ℕ := [word5, word35, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed4 : ¬ possible 7 state4 := deadOf (by decide +kernel)

def state5 : List ℕ := [word5, word29, word35, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed5 : ¬ possible 7 state5 := deadOf (by decide +kernel)

def state6 : List ℕ := [word29, word35, word39, word51, word56, word63, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed6 : ¬ possible 7 state6 := deadOf (by decide +kernel)

def state7 : List ℕ := [word20, word29, word35, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed7 : ¬ possible 7 state7 := deadOf (by decide +kernel)

def state8 : List ℕ := [word35, word39, word51, word56, word59, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed8 : ¬ possible 7 state8 := deadOf (by decide +kernel)

def state9 : List ℕ := [word29, word35, word39, word51, word56, word59, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed9 : ¬ possible 7 state9 := deadOf (by decide +kernel)

def state10 : List ℕ := [word15, word35, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed10 : ¬ possible 7 state10 := deadOf (by decide +kernel)

def state11 : List ℕ := [word15, word29, word35, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed11 : ¬ possible 7 state11 := deadOf (by decide +kernel)

def state12 : List ℕ := [word29, word35, word39, word51, word56, word69, word77]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed12 : ¬ possible 7 state12 := deadOf (by decide +kernel)

def state13 : List ℕ := [word13, word29, word35, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed13 : ¬ possible 7 state13 := deadOf (by decide +kernel)

def state14 : List ℕ := [word29, word35, word39, word45, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed14 : ¬ possible 7 state14 := deadOf (by decide +kernel)

def state15 : List ℕ := [word8, word29, word35, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed15 : ¬ possible 7 state15 := deadOf (by decide +kernel)

def state16 : List ℕ := [word29, word35, word39, word51, word56, word66, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed16 : ¬ possible 7 state16 := deadOf (by decide +kernel)

def state17 : List ℕ := [word25, word29, word35, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed17 : ¬ possible 7 state17 := deadOf (by decide +kernel)

def state18 : List ℕ := [word29, word35, word39, word51, word56, word61, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed18 : ¬ possible 7 state18 := deadOf (by decide +kernel)

def state19 : List ℕ := [word17, word29, word35, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed19 : ¬ possible 7 state19 := deadOf (by decide +kernel)

def state20 : List ℕ := [word29, word35, word39, word51, word56, word69, word79]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed20 : ¬ possible 7 state20 := deadOf (by decide +kernel)

def state21 : List ℕ := [word3, word29, word35, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed21 : ¬ possible 7 state21 := deadOf (by decide +kernel)

def state22 : List ℕ := [word29, word35, word39, word51, word56, word67, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed22 : ¬ possible 7 state22 := deadOf (by decide +kernel)

def state23 : List ℕ := [word9, word29, word35, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed23 : ¬ possible 7 state23 := deadOf (by decide +kernel)

def state24 : List ℕ := [word29, word35, word39, word51, word56, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed24 : ¬ possible 7 state24 := deadOf (by decide +kernel)

def state25 : List ℕ := [word29, word35, word36, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed25 : ¬ possible 7 state25 := deadOf (by decide +kernel)

def state26 : List ℕ := [word29, word35, word39, word51, word56, word69, word74]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed26 : ¬ possible 7 state26 := deadOf (by decide +kernel)

def state27 : List ℕ := [word29, word35, word39, word46, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed27 : ¬ possible 7 state27 := deadOf (by decide +kernel)

def state28 : List ℕ := [word29, word35, word39, word51, word56, word62, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed28 : ¬ possible 7 state28 := deadOf (by decide +kernel)

def state29 : List ℕ := [word29, word35, word39, word48, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed29 : ¬ possible 7 state29 := deadOf (by decide +kernel)

def state30 : List ℕ := [word29, word35, word39, word51, word56, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed30 : ¬ possible 7 state30 := deadOf (by decide +kernel)

def state31 : List ℕ := [word29, word35, word39, word51, word52, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed31 : ¬ possible 7 state31 := deadOf (by decide +kernel)

def state32 : List ℕ := [word29, word35, word39, word51, word56, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed32 : ¬ possible 7 state32 := deadOf (by decide +kernel)

def state33 : List ℕ := [word29, word35, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed33 : ¬ possible 8 state33 := by
  apply branchDead [state1, state2, state3, state4, state5, state6, state7, state8, state9, state10, state11, state12, state13, state14, state15, state16, state17, state18, state19, state20, state21, state22, state23, state24, state25, state26, state27, state28, state29, state30, state31, state32] (by decide +kernel) (by decide +kernel)
  exact (addDead closed1 (addDead closed2 (addDead closed3 (addDead closed4 (addDead closed5 (addDead closed6 (addDead closed7 (addDead closed8 (addDead closed9 (addDead closed10 (addDead closed11 (addDead closed12 (addDead closed13 (addDead closed14 (addDead closed15 (addDead closed16 (addDead closed17 (addDead closed18 (addDead closed19 (addDead closed20 (addDead closed21 (addDead closed22 (addDead closed23 (addDead closed24 (addDead closed25 (addDead closed26 (addDead closed27 (addDead closed28 (addDead closed29 (addDead closed30 (addDead closed31 (addDead closed32 (noneDead 7)))))))))))))))))))))))))))))))))

def state34 : List ℕ := [word29, word32, word35, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed34 : ¬ possible 8 state34 := deadOf (by decide +kernel)

def state35 : List ℕ := [word10, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed35 : ¬ possible 8 state35 := deadOf (by decide +kernel)

def state36 : List ℕ := [word28, word29, word32, word39, word43, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed36 : ¬ possible 7 state36 := deadOf (by decide +kernel)

def state37 : List ℕ := [word32, word35, word39, word43, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed37 : ¬ possible 7 state37 := deadOf (by decide +kernel)

def state38 : List ℕ := [word29, word32, word35, word39, word43, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed38 : ¬ possible 7 state38 := deadOf (by decide +kernel)

def state39 : List ℕ := [word10, word32, word39, word43, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed39 : ¬ possible 7 state39 := deadOf (by decide +kernel)

def state40 : List ℕ := [word10, word29, word32, word39, word43, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed40 : ¬ possible 7 state40 := deadOf (by decide +kernel)

def state41 : List ℕ := [word5, word29, word32, word39, word43, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed41 : ¬ possible 7 state41 := deadOf (by decide +kernel)

def state42 : List ℕ := [word32, word39, word43, word51, word56, word63, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed42 : ¬ possible 7 state42 := deadOf (by decide +kernel)

def state43 : List ℕ := [word29, word32, word39, word43, word51, word56, word63, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed43 : ¬ possible 7 state43 := deadOf (by decide +kernel)

def state44 : List ℕ := [word20, word29, word32, word39, word43, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed44 : ¬ possible 7 state44 := deadOf (by decide +kernel)

def state45 : List ℕ := [word32, word39, word43, word51, word56, word59, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed45 : ¬ possible 7 state45 := deadOf (by decide +kernel)

def state46 : List ℕ := [word29, word32, word39, word43, word51, word56, word59, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed46 : ¬ possible 7 state46 := deadOf (by decide +kernel)

def state47 : List ℕ := [word15, word32, word39, word43, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed47 : ¬ possible 7 state47 := deadOf (by decide +kernel)

def state48 : List ℕ := [word15, word29, word32, word39, word43, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed48 : ¬ possible 7 state48 := deadOf (by decide +kernel)

def state49 : List ℕ := [word29, word32, word39, word43, word51, word56, word69, word77]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed49 : ¬ possible 7 state49 := deadOf (by decide +kernel)

def state50 : List ℕ := [word12, word29, word32, word39, word43, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed50 : ¬ possible 7 state50 := deadOf (by decide +kernel)

def state51 : List ℕ := [word29, word32, word39, word43, word44, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed51 : ¬ possible 7 state51 := deadOf (by decide +kernel)

def state52 : List ℕ := [word29, word30, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed52 : ¬ possible 7 state52 := deadOf (by decide +kernel)

def state53 : List ℕ := [word29, word30, word32, word39, word43, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed53 : ¬ possible 7 state53 := deadOf (by decide +kernel)

def state54 : List ℕ := [word29, word32, word39, word45, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed54 : ¬ possible 7 state54 := deadOf (by decide +kernel)

def state55 : List ℕ := [word29, word32, word39, word43, word45, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed55 : ¬ possible 7 state55 := deadOf (by decide +kernel)

def state56 : List ℕ := [word7, word29, word32, word39, word43, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed56 : ¬ possible 7 state56 := deadOf (by decide +kernel)

def state57 : List ℕ := [word29, word32, word39, word43, word51, word56, word65, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed57 : ¬ possible 7 state57 := deadOf (by decide +kernel)

def state58 : List ℕ := [word24, word29, word32, word39, word43, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed58 : ¬ possible 7 state58 := deadOf (by decide +kernel)

def state59 : List ℕ := [word29, word32, word39, word43, word51, word56, word60, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed59 : ¬ possible 7 state59 := deadOf (by decide +kernel)

def state60 : List ℕ := [word16, word29, word32, word39, word43, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed60 : ¬ possible 7 state60 := deadOf (by decide +kernel)

def state61 : List ℕ := [word29, word32, word39, word43, word51, word56, word69, word78]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed61 : ¬ possible 7 state61 := deadOf (by decide +kernel)

def state62 : List ℕ := [word3, word29, word32, word39, word43, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed62 : ¬ possible 7 state62 := deadOf (by decide +kernel)

def state63 : List ℕ := [word29, word32, word39, word43, word51, word56, word67, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed63 : ¬ possible 7 state63 := deadOf (by decide +kernel)

def state64 : List ℕ := [word9, word29, word32, word39, word43, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed64 : ¬ possible 7 state64 := deadOf (by decide +kernel)

def state65 : List ℕ := [word29, word32, word39, word43, word51, word56, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed65 : ¬ possible 7 state65 := deadOf (by decide +kernel)

def state66 : List ℕ := [word29, word32, word36, word39, word43, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed66 : ¬ possible 7 state66 := deadOf (by decide +kernel)

def state67 : List ℕ := [word29, word32, word39, word43, word51, word56, word69, word74]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed67 : ¬ possible 7 state67 := deadOf (by decide +kernel)

def state68 : List ℕ := [word6, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed68 : ¬ possible 7 state68 := deadOf (by decide +kernel)

def state69 : List ℕ := [word6, word29, word32, word39, word43, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed69 : ¬ possible 7 state69 := deadOf (by decide +kernel)

def state70 : List ℕ := [word21, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed70 : ¬ possible 7 state70 := deadOf (by decide +kernel)

def state71 : List ℕ := [word21, word29, word32, word39, word43, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed71 : ¬ possible 7 state71 := deadOf (by decide +kernel)

def state72 : List ℕ := [word29, word32, word39, word51, word56, word69, word76]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed72 : ¬ possible 7 state72 := deadOf (by decide +kernel)

def state73 : List ℕ := [word29, word32, word39, word43, word51, word56, word69, word76]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed73 : ¬ possible 7 state73 := deadOf (by decide +kernel)

def state74 : List ℕ := [word29, word32, word39, word41, word51, word56]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed74 : ¬ possible 7 state74 := deadOf (by decide +kernel)

def state75 : List ℕ := [word29, word32, word39, word41, word43, word51, word56]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed75 : ¬ possible 7 state75 := deadOf (by decide +kernel)

def state76 : List ℕ := [word29, word32, word39, word41, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed76 : ¬ possible 7 state76 := deadOf (by decide +kernel)

def state77 : List ℕ := [word29, word32, word39, word41, word43, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed77 : ¬ possible 7 state77 := deadOf (by decide +kernel)

def state78 : List ℕ := [word29, word32, word39, word51, word56, word69, word80]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed78 : ¬ possible 7 state78 := deadOf (by decide +kernel)

def state79 : List ℕ := [word29, word32, word39, word43, word51, word56, word69, word80]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed79 : ¬ possible 7 state79 := deadOf (by decide +kernel)

def state80 : List ℕ := [word29, word32, word39, word43, word46, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed80 : ¬ possible 7 state80 := deadOf (by decide +kernel)

def state81 : List ℕ := [word29, word32, word39, word43, word51, word56, word62, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed81 : ¬ possible 7 state81 := deadOf (by decide +kernel)

def state82 : List ℕ := [word29, word32, word39, word43, word48, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed82 : ¬ possible 7 state82 := deadOf (by decide +kernel)

def state83 : List ℕ := [word29, word32, word39, word43, word51, word56, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed83 : ¬ possible 7 state83 := deadOf (by decide +kernel)

def state84 : List ℕ := [word29, word32, word39, word43, word51, word52, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed84 : ¬ possible 7 state84 := deadOf (by decide +kernel)

def state85 : List ℕ := [word29, word32, word39, word43, word51, word56, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed85 : ¬ possible 7 state85 := deadOf (by decide +kernel)

def state86 : List ℕ := [word29, word32, word39, word43, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed86 : ¬ possible 8 state86 := by
  apply branchDead [state36, state2, state3, state37, state38, state39, state40, state41, state42, state43, state44, state45, state46, state47, state48, state49, state50, state51, state52, state53, state54, state55, state56, state57, state58, state59, state60, state61, state62, state63, state64, state65, state66, state67, state68, state69, state70, state71, state72, state73, state74, state75, state76, state77, state78, state79, state80, state81, state82, state83, state84, state85] (by decide +kernel) (by decide +kernel)
  exact (addDead closed36 (addDead closed2 (addDead closed3 (addDead closed37 (addDead closed38 (addDead closed39 (addDead closed40 (addDead closed41 (addDead closed42 (addDead closed43 (addDead closed44 (addDead closed45 (addDead closed46 (addDead closed47 (addDead closed48 (addDead closed49 (addDead closed50 (addDead closed51 (addDead closed52 (addDead closed53 (addDead closed54 (addDead closed55 (addDead closed56 (addDead closed57 (addDead closed58 (addDead closed59 (addDead closed60 (addDead closed61 (addDead closed62 (addDead closed63 (addDead closed64 (addDead closed65 (addDead closed66 (addDead closed67 (addDead closed68 (addDead closed69 (addDead closed70 (addDead closed71 (addDead closed72 (addDead closed73 (addDead closed74 (addDead closed75 (addDead closed76 (addDead closed77 (addDead closed78 (addDead closed79 (addDead closed80 (addDead closed81 (addDead closed82 (addDead closed83 (addDead closed84 (addDead closed85 (noneDead 7)))))))))))))))))))))))))))))))))))))))))))))))))))))

def state87 : List ℕ := [word4, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed87 : ¬ possible 7 state87 := deadOf (by decide +kernel)

def state88 : List ℕ := [word4, word5, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed88 : ¬ possible 7 state88 := deadOf (by decide +kernel)

def state89 : List ℕ := [word29, word34, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed89 : ¬ possible 7 state89 := deadOf (by decide +kernel)

def state90 : List ℕ := [word5, word29, word34, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed90 : ¬ possible 7 state90 := deadOf (by decide +kernel)

def state91 : List ℕ := [word29, word32, word34, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed91 : ¬ possible 7 state91 := deadOf (by decide +kernel)

def state92 : List ℕ := [word5, word29, word32, word34, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed92 : ¬ possible 7 state92 := deadOf (by decide +kernel)

def state93 : List ℕ := [word29, word32, word39, word40, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed93 : ¬ possible 7 state93 := deadOf (by decide +kernel)

def state94 : List ℕ := [word5, word29, word32, word39, word40, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed94 : ¬ possible 7 state94 := deadOf (by decide +kernel)

def state95 : List ℕ := [word2, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed95 : ¬ possible 7 state95 := deadOf (by decide +kernel)

def state96 : List ℕ := [word2, word5, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed96 : ¬ possible 7 state96 := deadOf (by decide +kernel)

def state97 : List ℕ := [word29, word32, word39, word51, word56, word58, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed97 : ¬ possible 7 state97 := deadOf (by decide +kernel)

def state98 : List ℕ := [word5, word29, word32, word39, word51, word56, word58, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed98 : ¬ possible 7 state98 := deadOf (by decide +kernel)

def state99 : List ℕ := [word0, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed99 : ¬ possible 7 state99 := deadOf (by decide +kernel)

def state100 : List ℕ := [word0, word5, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed100 : ¬ possible 7 state100 := deadOf (by decide +kernel)

def state101 : List ℕ := [word29, word32, word39, word51, word56, word69, word70]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed101 : ¬ possible 7 state101 := deadOf (by decide +kernel)

def state102 : List ℕ := [word5, word29, word32, word39, word51, word56, word69, word70]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed102 : ¬ possible 7 state102 := deadOf (by decide +kernel)

def state103 : List ℕ := [word5, word28, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed103 : ¬ possible 7 state103 := deadOf (by decide +kernel)

def state104 : List ℕ := [word5, word32, word35, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed104 : ¬ possible 7 state104 := deadOf (by decide +kernel)

def state105 : List ℕ := [word5, word29, word32, word35, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed105 : ¬ possible 7 state105 := deadOf (by decide +kernel)

def state106 : List ℕ := [word5, word10, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed106 : ¬ possible 7 state106 := deadOf (by decide +kernel)

def state107 : List ℕ := [word5, word10, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed107 : ¬ possible 7 state107 := deadOf (by decide +kernel)

def state108 : List ℕ := [word5, word32, word39, word51, word56, word63, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed108 : ¬ possible 7 state108 := deadOf (by decide +kernel)

def state109 : List ℕ := [word5, word29, word32, word39, word51, word56, word63, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed109 : ¬ possible 7 state109 := deadOf (by decide +kernel)

def state110 : List ℕ := [word5, word20, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed110 : ¬ possible 7 state110 := deadOf (by decide +kernel)

def state111 : List ℕ := [word5, word32, word39, word51, word56, word59, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed111 : ¬ possible 7 state111 := deadOf (by decide +kernel)

def state112 : List ℕ := [word5, word29, word32, word39, word51, word56, word59, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed112 : ¬ possible 7 state112 := deadOf (by decide +kernel)

def state113 : List ℕ := [word5, word15, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed113 : ¬ possible 7 state113 := deadOf (by decide +kernel)

def state114 : List ℕ := [word5, word15, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed114 : ¬ possible 7 state114 := deadOf (by decide +kernel)

def state115 : List ℕ := [word5, word29, word32, word39, word51, word56, word69, word77]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed115 : ¬ possible 7 state115 := deadOf (by decide +kernel)

def state116 : List ℕ := [word5, word12, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed116 : ¬ possible 7 state116 := deadOf (by decide +kernel)

def state117 : List ℕ := [word5, word29, word32, word39, word44, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed117 : ¬ possible 7 state117 := deadOf (by decide +kernel)

def state118 : List ℕ := [word5, word7, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed118 : ¬ possible 7 state118 := deadOf (by decide +kernel)

def state119 : List ℕ := [word5, word29, word32, word39, word51, word56, word65, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed119 : ¬ possible 7 state119 := deadOf (by decide +kernel)

def state120 : List ℕ := [word5, word24, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed120 : ¬ possible 7 state120 := deadOf (by decide +kernel)

def state121 : List ℕ := [word5, word29, word32, word39, word51, word56, word60, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed121 : ¬ possible 7 state121 := deadOf (by decide +kernel)

def state122 : List ℕ := [word5, word16, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed122 : ¬ possible 7 state122 := deadOf (by decide +kernel)

def state123 : List ℕ := [word5, word29, word32, word39, word51, word56, word69, word78]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed123 : ¬ possible 7 state123 := deadOf (by decide +kernel)

def state124 : List ℕ := [word3, word5, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed124 : ¬ possible 7 state124 := deadOf (by decide +kernel)

def state125 : List ℕ := [word5, word29, word32, word39, word51, word56, word67, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed125 : ¬ possible 7 state125 := deadOf (by decide +kernel)

def state126 : List ℕ := [word5, word9, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed126 : ¬ possible 7 state126 := deadOf (by decide +kernel)

def state127 : List ℕ := [word5, word29, word32, word39, word51, word56, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed127 : ¬ possible 7 state127 := deadOf (by decide +kernel)

def state128 : List ℕ := [word5, word29, word32, word36, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed128 : ¬ possible 7 state128 := deadOf (by decide +kernel)

def state129 : List ℕ := [word5, word29, word32, word39, word51, word56, word69, word74]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed129 : ¬ possible 7 state129 := deadOf (by decide +kernel)

def state130 : List ℕ := [word5, word29, word32, word39, word46, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed130 : ¬ possible 7 state130 := deadOf (by decide +kernel)

def state131 : List ℕ := [word5, word29, word32, word39, word51, word56, word62, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed131 : ¬ possible 7 state131 := deadOf (by decide +kernel)

def state132 : List ℕ := [word5, word29, word32, word39, word48, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed132 : ¬ possible 7 state132 := deadOf (by decide +kernel)

def state133 : List ℕ := [word5, word29, word32, word39, word51, word56, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed133 : ¬ possible 7 state133 := deadOf (by decide +kernel)

def state134 : List ℕ := [word5, word29, word32, word39, word51, word52, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed134 : ¬ possible 7 state134 := deadOf (by decide +kernel)

def state135 : List ℕ := [word5, word29, word32, word39, word51, word56, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed135 : ¬ possible 7 state135 := deadOf (by decide +kernel)

def state136 : List ℕ := [word5, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed136 : ¬ possible 8 state136 := by
  apply branchDead [state87, state88, state89, state90, state91, state92, state93, state94, state95, state96, state97, state98, state99, state100, state101, state102, state103, state4, state5, state104, state105, state106, state107, state41, state108, state109, state110, state111, state112, state113, state114, state115, state116, state117, state118, state119, state120, state121, state122, state123, state124, state125, state126, state127, state128, state129, state130, state131, state132, state133, state134, state135] (by decide +kernel) (by decide +kernel)
  exact (addDead closed87 (addDead closed88 (addDead closed89 (addDead closed90 (addDead closed91 (addDead closed92 (addDead closed93 (addDead closed94 (addDead closed95 (addDead closed96 (addDead closed97 (addDead closed98 (addDead closed99 (addDead closed100 (addDead closed101 (addDead closed102 (addDead closed103 (addDead closed4 (addDead closed5 (addDead closed104 (addDead closed105 (addDead closed106 (addDead closed107 (addDead closed41 (addDead closed108 (addDead closed109 (addDead closed110 (addDead closed111 (addDead closed112 (addDead closed113 (addDead closed114 (addDead closed115 (addDead closed116 (addDead closed117 (addDead closed118 (addDead closed119 (addDead closed120 (addDead closed121 (addDead closed122 (addDead closed123 (addDead closed124 (addDead closed125 (addDead closed126 (addDead closed127 (addDead closed128 (addDead closed129 (addDead closed130 (addDead closed131 (addDead closed132 (addDead closed133 (addDead closed134 (addDead closed135 (noneDead 7)))))))))))))))))))))))))))))))))))))))))))))))))))))

def state137 : List ℕ := [word29, word32, word39, word51, word56, word63, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed137 : ¬ possible 8 state137 := deadOf (by decide +kernel)

def state138 : List ℕ := [word20, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed138 : ¬ possible 8 state138 := deadOf (by decide +kernel)

def state139 : List ℕ := [word28, word29, word32, word39, word51, word56, word59, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed139 : ¬ possible 7 state139 := deadOf (by decide +kernel)

def state140 : List ℕ := [word32, word35, word39, word51, word56, word59, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed140 : ¬ possible 7 state140 := deadOf (by decide +kernel)

def state141 : List ℕ := [word29, word32, word35, word39, word51, word56, word59, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed141 : ¬ possible 7 state141 := deadOf (by decide +kernel)

def state142 : List ℕ := [word10, word29, word32, word39, word51, word56, word59, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed142 : ¬ possible 7 state142 := deadOf (by decide +kernel)

def state143 : List ℕ := [word29, word32, word39, word51, word56, word59, word63, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed143 : ¬ possible 7 state143 := deadOf (by decide +kernel)

def state144 : List ℕ := [word20, word29, word32, word39, word51, word56, word59, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed144 : ¬ possible 7 state144 := deadOf (by decide +kernel)

def state145 : List ℕ := [word15, word29, word32, word39, word51, word56, word59, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed145 : ¬ possible 7 state145 := deadOf (by decide +kernel)

def state146 : List ℕ := [word29, word32, word39, word51, word56, word59, word69, word77]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed146 : ¬ possible 7 state146 := deadOf (by decide +kernel)

def state147 : List ℕ := [word12, word29, word32, word39, word51, word56, word59, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed147 : ¬ possible 7 state147 := deadOf (by decide +kernel)

def state148 : List ℕ := [word29, word32, word39, word44, word51, word56, word59, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed148 : ¬ possible 7 state148 := deadOf (by decide +kernel)

def state149 : List ℕ := [word7, word29, word32, word39, word51, word56, word59, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed149 : ¬ possible 7 state149 := deadOf (by decide +kernel)

def state150 : List ℕ := [word29, word32, word39, word51, word56, word59, word65, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed150 : ¬ possible 7 state150 := deadOf (by decide +kernel)

def state151 : List ℕ := [word24, word29, word32, word39, word51, word56, word59, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed151 : ¬ possible 7 state151 := deadOf (by decide +kernel)

def state152 : List ℕ := [word29, word32, word39, word51, word56, word59, word60, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed152 : ¬ possible 7 state152 := deadOf (by decide +kernel)

def state153 : List ℕ := [word29, word31, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed153 : ¬ possible 7 state153 := deadOf (by decide +kernel)

def state154 : List ℕ := [word29, word31, word32, word39, word51, word56, word59, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed154 : ¬ possible 7 state154 := deadOf (by decide +kernel)

def state155 : List ℕ := [word29, word32, word39, word51, word56, word61, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed155 : ¬ possible 7 state155 := deadOf (by decide +kernel)

def state156 : List ℕ := [word29, word32, word39, word51, word56, word59, word61, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed156 : ¬ possible 7 state156 := deadOf (by decide +kernel)

def state157 : List ℕ := [word16, word29, word32, word39, word51, word56, word59, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed157 : ¬ possible 7 state157 := deadOf (by decide +kernel)

def state158 : List ℕ := [word29, word32, word39, word51, word56, word59, word69, word78]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed158 : ¬ possible 7 state158 := deadOf (by decide +kernel)

def state159 : List ℕ := [word3, word29, word32, word39, word51, word56, word59, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed159 : ¬ possible 7 state159 := deadOf (by decide +kernel)

def state160 : List ℕ := [word29, word32, word39, word51, word56, word59, word67, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed160 : ¬ possible 7 state160 := deadOf (by decide +kernel)

def state161 : List ℕ := [word9, word29, word32, word39, word51, word56, word59, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed161 : ¬ possible 7 state161 := deadOf (by decide +kernel)

def state162 : List ℕ := [word29, word32, word39, word51, word59, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed162 : ¬ possible 7 state162 := deadOf (by decide +kernel)

def state163 : List ℕ := [word29, word32, word39, word51, word56, word59, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed163 : ¬ possible 7 state163 := deadOf (by decide +kernel)

def state164 : List ℕ := [word11, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed164 : ¬ possible 7 state164 := deadOf (by decide +kernel)

def state165 : List ℕ := [word11, word29, word32, word39, word51, word56, word59, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed165 : ¬ possible 7 state165 := deadOf (by decide +kernel)

def state166 : List ℕ := [word29, word32, word39, word51, word56, word59, word69, word76]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed166 : ¬ possible 7 state166 := deadOf (by decide +kernel)

def state167 : List ℕ := [word29, word32, word36, word39, word51, word56, word59, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed167 : ¬ possible 7 state167 := deadOf (by decide +kernel)

def state168 : List ℕ := [word29, word32, word39, word51, word56, word59, word69, word74]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed168 : ¬ possible 7 state168 := deadOf (by decide +kernel)

def state169 : List ℕ := [word29, word32, word39, word46, word51, word59, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed169 : ¬ possible 7 state169 := deadOf (by decide +kernel)

def state170 : List ℕ := [word29, word32, word39, word46, word51, word56, word59, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed170 : ¬ possible 7 state170 := deadOf (by decide +kernel)

def state171 : List ℕ := [word29, word32, word39, word51, word56, word59, word62, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed171 : ¬ possible 7 state171 := deadOf (by decide +kernel)

def state172 : List ℕ := [word29, word32, word39, word50, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed172 : ¬ possible 7 state172 := deadOf (by decide +kernel)

def state173 : List ℕ := [word29, word32, word39, word50, word51, word56, word59, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed173 : ¬ possible 7 state173 := deadOf (by decide +kernel)

def state174 : List ℕ := [word29, word32, word39, word51, word56, word64, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed174 : ¬ possible 7 state174 := deadOf (by decide +kernel)

def state175 : List ℕ := [word29, word32, word39, word51, word56, word59, word64, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed175 : ¬ possible 7 state175 := deadOf (by decide +kernel)

def state176 : List ℕ := [word29, word32, word39, word48, word51, word56, word59, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed176 : ¬ possible 7 state176 := deadOf (by decide +kernel)

def state177 : List ℕ := [word29, word32, word39, word51, word56, word59, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed177 : ¬ possible 7 state177 := deadOf (by decide +kernel)

def state178 : List ℕ := [word29, word32, word39, word51, word52, word56, word59, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed178 : ¬ possible 7 state178 := deadOf (by decide +kernel)

def state179 : List ℕ := [word29, word32, word39, word51, word59, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed179 : ¬ possible 7 state179 := deadOf (by decide +kernel)

def state180 : List ℕ := [word29, word32, word39, word51, word56, word59, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed180 : ¬ possible 7 state180 := deadOf (by decide +kernel)

def state181 : List ℕ := [word29, word32, word39, word51, word53, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed181 : ¬ possible 7 state181 := deadOf (by decide +kernel)

def state182 : List ℕ := [word29, word32, word39, word51, word53, word56, word59, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed182 : ¬ possible 7 state182 := deadOf (by decide +kernel)

def state183 : List ℕ := [word29, word32, word39, word51, word56, word69, word79]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed183 : ¬ possible 7 state183 := deadOf (by decide +kernel)

def state184 : List ℕ := [word29, word32, word39, word51, word56, word59, word69, word79]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed184 : ¬ possible 7 state184 := deadOf (by decide +kernel)

def state185 : List ℕ := [word29, word32, word39, word51, word56, word59, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed185 : ¬ possible 8 state185 := by
  apply branchDead [state139, state8, state9, state140, state141, state142, state45, state46, state111, state112, state143, state144, state145, state146, state147, state148, state149, state150, state151, state152, state153, state154, state155, state156, state157, state158, state159, state160, state161, state162, state163, state164, state165, state72, state166, state167, state168, state169, state170, state171, state172, state173, state174, state175, state176, state177, state178, state179, state180, state181, state182, state183, state184] (by decide +kernel) (by decide +kernel)
  exact (addDead closed139 (addDead closed8 (addDead closed9 (addDead closed140 (addDead closed141 (addDead closed142 (addDead closed45 (addDead closed46 (addDead closed111 (addDead closed112 (addDead closed143 (addDead closed144 (addDead closed145 (addDead closed146 (addDead closed147 (addDead closed148 (addDead closed149 (addDead closed150 (addDead closed151 (addDead closed152 (addDead closed153 (addDead closed154 (addDead closed155 (addDead closed156 (addDead closed157 (addDead closed158 (addDead closed159 (addDead closed160 (addDead closed161 (addDead closed162 (addDead closed163 (addDead closed164 (addDead closed165 (addDead closed72 (addDead closed166 (addDead closed167 (addDead closed168 (addDead closed169 (addDead closed170 (addDead closed171 (addDead closed172 (addDead closed173 (addDead closed174 (addDead closed175 (addDead closed176 (addDead closed177 (addDead closed178 (addDead closed179 (addDead closed180 (addDead closed181 (addDead closed182 (addDead closed183 (addDead closed184 (noneDead 7))))))))))))))))))))))))))))))))))))))))))))))))))))))

def state186 : List ℕ := [word14, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed186 : ¬ possible 7 state186 := deadOf (by decide +kernel)

def state187 : List ℕ := [word14, word15, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed187 : ¬ possible 7 state187 := deadOf (by decide +kernel)

def state188 : List ℕ := [word29, word33, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed188 : ¬ possible 7 state188 := deadOf (by decide +kernel)

def state189 : List ℕ := [word15, word29, word33, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed189 : ¬ possible 7 state189 := deadOf (by decide +kernel)

def state190 : List ℕ := [word29, word32, word33, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed190 : ¬ possible 7 state190 := deadOf (by decide +kernel)

def state191 : List ℕ := [word15, word29, word32, word33, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed191 : ¬ possible 7 state191 := deadOf (by decide +kernel)

def state192 : List ℕ := [word1, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed192 : ¬ possible 7 state192 := deadOf (by decide +kernel)

def state193 : List ℕ := [word1, word15, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed193 : ¬ possible 7 state193 := deadOf (by decide +kernel)

def state194 : List ℕ := [word29, word32, word39, word42, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed194 : ¬ possible 7 state194 := deadOf (by decide +kernel)

def state195 : List ℕ := [word15, word29, word32, word39, word42, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed195 : ¬ possible 7 state195 := deadOf (by decide +kernel)

def state196 : List ℕ := [word0, word15, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed196 : ¬ possible 7 state196 := deadOf (by decide +kernel)

def state197 : List ℕ := [word29, word32, word39, word51, word55, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed197 : ¬ possible 7 state197 := deadOf (by decide +kernel)

def state198 : List ℕ := [word15, word29, word32, word39, word51, word55, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed198 : ¬ possible 7 state198 := deadOf (by decide +kernel)

def state199 : List ℕ := [word29, word32, word39, word51, word57, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed199 : ¬ possible 7 state199 := deadOf (by decide +kernel)

def state200 : List ℕ := [word15, word29, word32, word39, word51, word57, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed200 : ¬ possible 7 state200 := deadOf (by decide +kernel)

def state201 : List ℕ := [word29, word32, word39, word51, word56, word57, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed201 : ¬ possible 7 state201 := deadOf (by decide +kernel)

def state202 : List ℕ := [word15, word29, word32, word39, word51, word56, word57, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed202 : ¬ possible 7 state202 := deadOf (by decide +kernel)

def state203 : List ℕ := [word15, word28, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed203 : ¬ possible 7 state203 := deadOf (by decide +kernel)

def state204 : List ℕ := [word15, word32, word35, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed204 : ¬ possible 7 state204 := deadOf (by decide +kernel)

def state205 : List ℕ := [word15, word29, word32, word35, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed205 : ¬ possible 7 state205 := deadOf (by decide +kernel)

def state206 : List ℕ := [word10, word15, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed206 : ¬ possible 7 state206 := deadOf (by decide +kernel)

def state207 : List ℕ := [word15, word29, word32, word39, word51, word56, word63, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed207 : ¬ possible 7 state207 := deadOf (by decide +kernel)

def state208 : List ℕ := [word15, word20, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed208 : ¬ possible 7 state208 := deadOf (by decide +kernel)

def state209 : List ℕ := [word15, word20, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed209 : ¬ possible 7 state209 := deadOf (by decide +kernel)

def state210 : List ℕ := [word15, word29, word32, word39, word51, word56, word69, word77]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed210 : ¬ possible 7 state210 := deadOf (by decide +kernel)

def state211 : List ℕ := [word12, word15, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed211 : ¬ possible 7 state211 := deadOf (by decide +kernel)

def state212 : List ℕ := [word15, word29, word32, word39, word44, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed212 : ¬ possible 7 state212 := deadOf (by decide +kernel)

def state213 : List ℕ := [word7, word15, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed213 : ¬ possible 7 state213 := deadOf (by decide +kernel)

def state214 : List ℕ := [word15, word29, word32, word39, word51, word56, word65, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed214 : ¬ possible 7 state214 := deadOf (by decide +kernel)

def state215 : List ℕ := [word15, word24, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed215 : ¬ possible 7 state215 := deadOf (by decide +kernel)

def state216 : List ℕ := [word15, word29, word32, word39, word51, word56, word60, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed216 : ¬ possible 7 state216 := deadOf (by decide +kernel)

def state217 : List ℕ := [word15, word16, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed217 : ¬ possible 7 state217 := deadOf (by decide +kernel)

def state218 : List ℕ := [word15, word29, word32, word39, word51, word56, word69, word78]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed218 : ¬ possible 7 state218 := deadOf (by decide +kernel)

def state219 : List ℕ := [word3, word15, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed219 : ¬ possible 7 state219 := deadOf (by decide +kernel)

def state220 : List ℕ := [word15, word29, word32, word39, word51, word56, word67, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed220 : ¬ possible 7 state220 := deadOf (by decide +kernel)

def state221 : List ℕ := [word9, word15, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed221 : ¬ possible 7 state221 := deadOf (by decide +kernel)

def state222 : List ℕ := [word15, word29, word32, word39, word51, word56, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed222 : ¬ possible 7 state222 := deadOf (by decide +kernel)

def state223 : List ℕ := [word15, word29, word32, word36, word39, word51, word56]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed223 : ¬ possible 7 state223 := deadOf (by decide +kernel)

def state224 : List ℕ := [word15, word29, word32, word36, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed224 : ¬ possible 7 state224 := deadOf (by decide +kernel)

def state225 : List ℕ := [word15, word29, word32, word39, word51, word56, word69, word74]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed225 : ¬ possible 7 state225 := deadOf (by decide +kernel)

def state226 : List ℕ := [word15, word29, word32, word39, word46, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed226 : ¬ possible 7 state226 := deadOf (by decide +kernel)

def state227 : List ℕ := [word15, word29, word32, word39, word51, word56, word62, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed227 : ¬ possible 7 state227 := deadOf (by decide +kernel)

def state228 : List ℕ := [word15, word29, word32, word39, word48, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed228 : ¬ possible 7 state228 := deadOf (by decide +kernel)

def state229 : List ℕ := [word15, word29, word32, word39, word51, word56, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed229 : ¬ possible 7 state229 := deadOf (by decide +kernel)

def state230 : List ℕ := [word15, word29, word32, word39, word51, word56, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed230 : ¬ possible 7 state230 := deadOf (by decide +kernel)

def state231 : List ℕ := [word15, word29, word32, word39, word51, word52, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed231 : ¬ possible 7 state231 := deadOf (by decide +kernel)

def state232 : List ℕ := [word15, word29, word32, word39, word51, word56, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed232 : ¬ possible 7 state232 := deadOf (by decide +kernel)

def state233 : List ℕ := [word15, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed233 : ¬ possible 8 state233 := by
  apply branchDead [state186, state187, state188, state189, state190, state191, state192, state193, state194, state195, state99, state196, state197, state198, state186, state187, state199, state200, state201, state202, state203, state10, state11, state204, state205, state206, state47, state48, state113, state114, state207, state208, state209, state145, state210, state211, state212, state213, state214, state215, state216, state217, state218, state219, state220, state221, state222, state223, state224, state225, state226, state227, state228, state229, state230, state231, state232] (by decide +kernel) (by decide +kernel)
  exact (addDead closed186 (addDead closed187 (addDead closed188 (addDead closed189 (addDead closed190 (addDead closed191 (addDead closed192 (addDead closed193 (addDead closed194 (addDead closed195 (addDead closed99 (addDead closed196 (addDead closed197 (addDead closed198 (addDead closed186 (addDead closed187 (addDead closed199 (addDead closed200 (addDead closed201 (addDead closed202 (addDead closed203 (addDead closed10 (addDead closed11 (addDead closed204 (addDead closed205 (addDead closed206 (addDead closed47 (addDead closed48 (addDead closed113 (addDead closed114 (addDead closed207 (addDead closed208 (addDead closed209 (addDead closed145 (addDead closed210 (addDead closed211 (addDead closed212 (addDead closed213 (addDead closed214 (addDead closed215 (addDead closed216 (addDead closed217 (addDead closed218 (addDead closed219 (addDead closed220 (addDead closed221 (addDead closed222 (addDead closed223 (addDead closed224 (addDead closed225 (addDead closed226 (addDead closed227 (addDead closed228 (addDead closed229 (addDead closed230 (addDead closed231 (addDead closed232 (noneDead 7))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def state234 : List ℕ := [word29, word32, word39, word51, word56, word69, word77]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed234 : ¬ possible 8 state234 := deadOf (by decide +kernel)

def state235 : List ℕ := [word12, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed235 : ¬ possible 8 state235 := deadOf (by decide +kernel)

def state236 : List ℕ := [word29, word32, word39, word44, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed236 : ¬ possible 8 state236 := deadOf (by decide +kernel)

def state237 : List ℕ := [word7, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed237 : ¬ possible 8 state237 := deadOf (by decide +kernel)

def state238 : List ℕ := [word29, word32, word39, word51, word56, word65, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed238 : ¬ possible 8 state238 := deadOf (by decide +kernel)

def state239 : List ℕ := [word24, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed239 : ¬ possible 8 state239 := deadOf (by decide +kernel)

def state240 : List ℕ := [word29, word32, word39, word51, word56, word60, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed240 : ¬ possible 8 state240 := deadOf (by decide +kernel)

def state241 : List ℕ := [word16, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed241 : ¬ possible 8 state241 := deadOf (by decide +kernel)

def state242 : List ℕ := [word29, word32, word39, word51, word56, word69, word78]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed242 : ¬ possible 8 state242 := deadOf (by decide +kernel)

def state243 : List ℕ := [word3, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed243 : ¬ possible 8 state243 := deadOf (by decide +kernel)

def state244 : List ℕ := [word29, word32, word39, word51, word56, word67, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed244 : ¬ possible 8 state244 := deadOf (by decide +kernel)

def state245 : List ℕ := [word9, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed245 : ¬ possible 8 state245 := deadOf (by decide +kernel)

def state246 : List ℕ := [word28, word29, word32, word39, word51, word56, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed246 : ¬ possible 7 state246 := deadOf (by decide +kernel)

def state247 : List ℕ := [word29, word32, word35, word39, word51, word56, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed247 : ¬ possible 7 state247 := deadOf (by decide +kernel)

def state248 : List ℕ := [word10, word29, word32, word39, word51, word56, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed248 : ¬ possible 7 state248 := deadOf (by decide +kernel)

def state249 : List ℕ := [word29, word32, word39, word51, word56, word63, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed249 : ¬ possible 7 state249 := deadOf (by decide +kernel)

def state250 : List ℕ := [word20, word29, word32, word39, word51, word56, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed250 : ¬ possible 7 state250 := deadOf (by decide +kernel)

def state251 : List ℕ := [word29, word32, word39, word51, word56, word69, word72, word77]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed251 : ¬ possible 7 state251 := deadOf (by decide +kernel)

def state252 : List ℕ := [word22, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed252 : ¬ possible 7 state252 := deadOf (by decide +kernel)

def state253 : List ℕ := [word22, word29, word32, word39, word51, word56, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed253 : ¬ possible 7 state253 := deadOf (by decide +kernel)

def state254 : List ℕ := [word29, word32, word39, word51, word56, word69, word72, word76]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed254 : ¬ possible 7 state254 := deadOf (by decide +kernel)

def state255 : List ℕ := [word12, word29, word32, word39, word51, word56, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed255 : ¬ possible 7 state255 := deadOf (by decide +kernel)

def state256 : List ℕ := [word29, word32, word39, word44, word51, word56, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed256 : ¬ possible 7 state256 := deadOf (by decide +kernel)

def state257 : List ℕ := [word7, word29, word32, word39, word51, word56, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed257 : ¬ possible 7 state257 := deadOf (by decide +kernel)

def state258 : List ℕ := [word29, word32, word39, word51, word56, word65, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed258 : ¬ possible 7 state258 := deadOf (by decide +kernel)

def state259 : List ℕ := [word24, word29, word32, word39, word51, word56, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed259 : ¬ possible 7 state259 := deadOf (by decide +kernel)

def state260 : List ℕ := [word29, word32, word39, word51, word60, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed260 : ¬ possible 7 state260 := deadOf (by decide +kernel)

def state261 : List ℕ := [word29, word32, word39, word51, word56, word60, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed261 : ¬ possible 7 state261 := deadOf (by decide +kernel)

def state262 : List ℕ := [word16, word29, word32, word39, word51, word56, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed262 : ¬ possible 7 state262 := deadOf (by decide +kernel)

def state263 : List ℕ := [word29, word32, word39, word51, word56, word69, word72, word78]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed263 : ¬ possible 7 state263 := deadOf (by decide +kernel)

def state264 : List ℕ := [word26, word29, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed264 : ¬ possible 7 state264 := deadOf (by decide +kernel)

def state265 : List ℕ := [word26, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed265 : ¬ possible 7 state265 := deadOf (by decide +kernel)

def state266 : List ℕ := [word26, word29, word39, word51, word56, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed266 : ¬ possible 7 state266 := deadOf (by decide +kernel)

def state267 : List ℕ := [word26, word29, word32, word39, word51, word56, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed267 : ¬ possible 7 state267 := deadOf (by decide +kernel)

def state268 : List ℕ := [word29, word32, word39, word51, word56, word69, word81]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed268 : ¬ possible 7 state268 := deadOf (by decide +kernel)

def state269 : List ℕ := [word29, word32, word39, word51, word56, word69, word72, word81]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed269 : ¬ possible 7 state269 := deadOf (by decide +kernel)

def state270 : List ℕ := [word3, word29, word32, word39, word51, word56, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed270 : ¬ possible 7 state270 := deadOf (by decide +kernel)

def state271 : List ℕ := [word29, word32, word39, word51, word56, word67, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed271 : ¬ possible 7 state271 := deadOf (by decide +kernel)

def state272 : List ℕ := [word9, word29, word32, word39, word51, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed272 : ¬ possible 7 state272 := deadOf (by decide +kernel)

def state273 : List ℕ := [word9, word29, word32, word39, word51, word56, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed273 : ¬ possible 7 state273 := deadOf (by decide +kernel)

def state274 : List ℕ := [word29, word32, word36, word39, word51, word56, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed274 : ¬ possible 7 state274 := deadOf (by decide +kernel)

def state275 : List ℕ := [word29, word32, word39, word51, word56, word69, word72, word74]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed275 : ¬ possible 7 state275 := deadOf (by decide +kernel)

def state276 : List ℕ := [word29, word32, word39, word46, word51, word56, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed276 : ¬ possible 7 state276 := deadOf (by decide +kernel)

def state277 : List ℕ := [word29, word32, word39, word51, word62, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed277 : ¬ possible 7 state277 := deadOf (by decide +kernel)

def state278 : List ℕ := [word29, word32, word39, word51, word56, word62, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed278 : ¬ possible 7 state278 := deadOf (by decide +kernel)

def state279 : List ℕ := [word29, word32, word39, word48, word51, word56, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed279 : ¬ possible 7 state279 := deadOf (by decide +kernel)

def state280 : List ℕ := [word29, word32, word39, word51, word56, word69, word71, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed280 : ¬ possible 7 state280 := deadOf (by decide +kernel)

def state281 : List ℕ := [word29, word32, word39, word47, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed281 : ¬ possible 7 state281 := deadOf (by decide +kernel)

def state282 : List ℕ := [word29, word32, word39, word47, word51, word56, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed282 : ¬ possible 7 state282 := deadOf (by decide +kernel)

def state283 : List ℕ := [word29, word32, word39, word51, word52, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed283 : ¬ possible 7 state283 := deadOf (by decide +kernel)

def state284 : List ℕ := [word29, word32, word39, word51, word52, word56, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed284 : ¬ possible 7 state284 := deadOf (by decide +kernel)

def state285 : List ℕ := [word29, word32, word39, word51, word56, word69, word72, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed285 : ¬ possible 7 state285 := deadOf (by decide +kernel)

def state286 : List ℕ := [word29, word32, word39, word51, word56, word68, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed286 : ¬ possible 7 state286 := deadOf (by decide +kernel)

def state287 : List ℕ := [word29, word32, word39, word51, word56, word68, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed287 : ¬ possible 7 state287 := deadOf (by decide +kernel)

def state288 : List ℕ := [word29, word32, word39, word51, word56, word69, word75]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed288 : ¬ possible 7 state288 := deadOf (by decide +kernel)

def state289 : List ℕ := [word29, word32, word39, word51, word56, word69, word72, word75]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed289 : ¬ possible 7 state289 := deadOf (by decide +kernel)

def state290 : List ℕ := [word29, word32, word39, word51, word56, word69, word72]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed290 : ¬ possible 8 state290 := by
  apply branchDead [state246, state24, state247, state248, state65, state127, state249, state250, state162, state163, state222, state251, state252, state253, state72, state254, state255, state256, state257, state258, state259, state260, state261, state262, state263, state264, state265, state266, state267, state268, state269, state270, state271, state272, state273, state274, state275, state276, state277, state278, state279, state280, state281, state282, state283, state284, state285, state286, state287, state288, state289] (by decide +kernel) (by decide +kernel)
  exact (addDead closed246 (addDead closed24 (addDead closed247 (addDead closed248 (addDead closed65 (addDead closed127 (addDead closed249 (addDead closed250 (addDead closed162 (addDead closed163 (addDead closed222 (addDead closed251 (addDead closed252 (addDead closed253 (addDead closed72 (addDead closed254 (addDead closed255 (addDead closed256 (addDead closed257 (addDead closed258 (addDead closed259 (addDead closed260 (addDead closed261 (addDead closed262 (addDead closed263 (addDead closed264 (addDead closed265 (addDead closed266 (addDead closed267 (addDead closed268 (addDead closed269 (addDead closed270 (addDead closed271 (addDead closed272 (addDead closed273 (addDead closed274 (addDead closed275 (addDead closed276 (addDead closed277 (addDead closed278 (addDead closed279 (addDead closed280 (addDead closed281 (addDead closed282 (addDead closed283 (addDead closed284 (addDead closed285 (addDead closed286 (addDead closed287 (addDead closed288 (addDead closed289 (noneDead 7))))))))))))))))))))))))))))))))))))))))))))))))))))

def state291 : List ℕ := [word29, word32, word36, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed291 : ¬ possible 8 state291 := deadOf (by decide +kernel)

def state292 : List ℕ := [word29, word32, word39, word51, word56, word69, word74]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed292 : ¬ possible 8 state292 := deadOf (by decide +kernel)

def state293 : List ℕ := [word29, word32, word39, word46, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed293 : ¬ possible 8 state293 := deadOf (by decide +kernel)

def state294 : List ℕ := [word29, word32, word39, word51, word56, word62, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed294 : ¬ possible 8 state294 := deadOf (by decide +kernel)

def state295 : List ℕ := [word29, word32, word39, word48, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed295 : ¬ possible 8 state295 := deadOf (by decide +kernel)

def state296 : List ℕ := [word28, word29, word32, word39, word51, word56, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed296 : ¬ possible 7 state296 := deadOf (by decide +kernel)

def state297 : List ℕ := [word29, word32, word35, word39, word51, word56, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed297 : ¬ possible 7 state297 := deadOf (by decide +kernel)

def state298 : List ℕ := [word10, word29, word32, word39, word51, word56, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed298 : ¬ possible 7 state298 := deadOf (by decide +kernel)

def state299 : List ℕ := [word29, word32, word39, word51, word56, word63, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed299 : ¬ possible 7 state299 := deadOf (by decide +kernel)

def state300 : List ℕ := [word20, word29, word32, word39, word51, word56, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed300 : ¬ possible 7 state300 := deadOf (by decide +kernel)

def state301 : List ℕ := [word29, word32, word39, word51, word56, word69, word71, word77]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed301 : ¬ possible 7 state301 := deadOf (by decide +kernel)

def state302 : List ℕ := [word18, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed302 : ¬ possible 7 state302 := deadOf (by decide +kernel)

def state303 : List ℕ := [word18, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed303 : ¬ possible 7 state303 := deadOf (by decide +kernel)

def state304 : List ℕ := [word18, word32, word39, word51, word56, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed304 : ¬ possible 7 state304 := deadOf (by decide +kernel)

def state305 : List ℕ := [word18, word29, word32, word39, word51, word56, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed305 : ¬ possible 7 state305 := deadOf (by decide +kernel)

def state306 : List ℕ := [word12, word29, word32, word39, word51, word56, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed306 : ¬ possible 7 state306 := deadOf (by decide +kernel)

def state307 : List ℕ := [word29, word32, word39, word44, word51, word56, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed307 : ¬ possible 7 state307 := deadOf (by decide +kernel)

def state308 : List ℕ := [word7, word29, word32, word39, word51, word56, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed308 : ¬ possible 7 state308 := deadOf (by decide +kernel)

def state309 : List ℕ := [word29, word32, word39, word51, word56, word65, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed309 : ¬ possible 7 state309 := deadOf (by decide +kernel)

def state310 : List ℕ := [word24, word29, word32, word39, word51, word56, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed310 : ¬ possible 7 state310 := deadOf (by decide +kernel)

def state311 : List ℕ := [word29, word32, word39, word51, word56, word60, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed311 : ¬ possible 7 state311 := deadOf (by decide +kernel)

def state312 : List ℕ := [word16, word29, word32, word39, word51, word56, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed312 : ¬ possible 7 state312 := deadOf (by decide +kernel)

def state313 : List ℕ := [word29, word32, word39, word51, word56, word69, word71, word78]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed313 : ¬ possible 7 state313 := deadOf (by decide +kernel)

def state314 : List ℕ := [word19, word29, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed314 : ¬ possible 7 state314 := deadOf (by decide +kernel)

def state315 : List ℕ := [word19, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed315 : ¬ possible 7 state315 := deadOf (by decide +kernel)

def state316 : List ℕ := [word19, word29, word39, word51, word56, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed316 : ¬ possible 7 state316 := deadOf (by decide +kernel)

def state317 : List ℕ := [word19, word29, word32, word39, word51, word56, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed317 : ¬ possible 7 state317 := deadOf (by decide +kernel)

def state318 : List ℕ := [word3, word29, word32, word39, word51, word56, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed318 : ¬ possible 7 state318 := deadOf (by decide +kernel)

def state319 : List ℕ := [word29, word32, word39, word51, word56, word67, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed319 : ¬ possible 7 state319 := deadOf (by decide +kernel)

def state320 : List ℕ := [word9, word29, word32, word39, word51, word56, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed320 : ¬ possible 7 state320 := deadOf (by decide +kernel)

def state321 : List ℕ := [word29, word32, word36, word39, word51, word56, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed321 : ¬ possible 7 state321 := deadOf (by decide +kernel)

def state322 : List ℕ := [word29, word32, word39, word51, word56, word71, word74]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed322 : ¬ possible 7 state322 := deadOf (by decide +kernel)

def state323 : List ℕ := [word29, word32, word39, word51, word56, word69, word71, word74]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed323 : ¬ possible 7 state323 := deadOf (by decide +kernel)

def state324 : List ℕ := [word29, word32, word37, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed324 : ¬ possible 7 state324 := deadOf (by decide +kernel)

def state325 : List ℕ := [word29, word32, word37, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed325 : ¬ possible 7 state325 := deadOf (by decide +kernel)

def state326 : List ℕ := [word29, word32, word37, word51, word56, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed326 : ¬ possible 7 state326 := deadOf (by decide +kernel)

def state327 : List ℕ := [word29, word32, word37, word39, word51, word56, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed327 : ¬ possible 7 state327 := deadOf (by decide +kernel)

def state328 : List ℕ := [word29, word32, word39, word46, word51, word56, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed328 : ¬ possible 7 state328 := deadOf (by decide +kernel)

def state329 : List ℕ := [word29, word32, word39, word51, word56, word62, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed329 : ¬ possible 7 state329 := deadOf (by decide +kernel)

def state330 : List ℕ := [word29, word32, word39, word48, word51, word56, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed330 : ¬ possible 7 state330 := deadOf (by decide +kernel)

def state331 : List ℕ := [word29, word32, word39, word48, word51, word56, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed331 : ¬ possible 7 state331 := deadOf (by decide +kernel)

def state332 : List ℕ := [word29, word32, word39, word51, word52, word56, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed332 : ¬ possible 7 state332 := deadOf (by decide +kernel)

def state333 : List ℕ := [word29, word32, word39, word51, word56, word71, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed333 : ¬ possible 7 state333 := deadOf (by decide +kernel)

def state334 : List ℕ := [word29, word32, word39, word51, word56, word69, word71, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed334 : ¬ possible 7 state334 := deadOf (by decide +kernel)

def state335 : List ℕ := [word29, word32, word39, word51, word54, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed335 : ¬ possible 7 state335 := deadOf (by decide +kernel)

def state336 : List ℕ := [word29, word32, word39, word51, word54, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed336 : ¬ possible 7 state336 := deadOf (by decide +kernel)

def state337 : List ℕ := [word29, word32, word39, word51, word54, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed337 : ¬ possible 7 state337 := deadOf (by decide +kernel)

def state338 : List ℕ := [word29, word32, word39, word51, word54, word56, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed338 : ¬ possible 7 state338 := deadOf (by decide +kernel)

def state339 : List ℕ := [word29, word32, word39, word51, word56, word69, word71]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed339 : ¬ possible 8 state339 := by
  apply branchDead [state296, state30, state297, state298, state83, state133, state299, state300, state177, state229, state230, state301, state302, state303, state304, state305, state306, state307, state308, state309, state310, state311, state312, state313, state314, state315, state316, state317, state318, state319, state320, state280, state321, state322, state323, state324, state325, state326, state327, state328, state329, state330, state331, state332, state333, state334, state335, state336, state337, state338] (by decide +kernel) (by decide +kernel)
  exact (addDead closed296 (addDead closed30 (addDead closed297 (addDead closed298 (addDead closed83 (addDead closed133 (addDead closed299 (addDead closed300 (addDead closed177 (addDead closed229 (addDead closed230 (addDead closed301 (addDead closed302 (addDead closed303 (addDead closed304 (addDead closed305 (addDead closed306 (addDead closed307 (addDead closed308 (addDead closed309 (addDead closed310 (addDead closed311 (addDead closed312 (addDead closed313 (addDead closed314 (addDead closed315 (addDead closed316 (addDead closed317 (addDead closed318 (addDead closed319 (addDead closed320 (addDead closed280 (addDead closed321 (addDead closed322 (addDead closed323 (addDead closed324 (addDead closed325 (addDead closed326 (addDead closed327 (addDead closed328 (addDead closed329 (addDead closed330 (addDead closed331 (addDead closed332 (addDead closed333 (addDead closed334 (addDead closed335 (addDead closed336 (addDead closed337 (addDead closed338 (noneDead 7)))))))))))))))))))))))))))))))))))))))))))))))))))

def state340 : List ℕ := [word29, word32, word39, word51, word52, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed340 : ¬ possible 8 state340 := deadOf (by decide +kernel)

def state341 : List ℕ := [word28, word29, word32, word39, word51, word56, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed341 : ¬ possible 7 state341 := deadOf (by decide +kernel)

def state342 : List ℕ := [word29, word32, word35, word39, word51, word56, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed342 : ¬ possible 7 state342 := deadOf (by decide +kernel)

def state343 : List ℕ := [word10, word29, word32, word39, word51, word56, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed343 : ¬ possible 7 state343 := deadOf (by decide +kernel)

def state344 : List ℕ := [word29, word32, word39, word51, word56, word63, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed344 : ¬ possible 7 state344 := deadOf (by decide +kernel)

def state345 : List ℕ := [word20, word29, word32, word39, word51, word56, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed345 : ¬ possible 7 state345 := deadOf (by decide +kernel)

def state346 : List ℕ := [word29, word32, word39, word51, word56, word69, word73, word77]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed346 : ¬ possible 7 state346 := deadOf (by decide +kernel)

def state347 : List ℕ := [word23, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed347 : ¬ possible 7 state347 := deadOf (by decide +kernel)

def state348 : List ℕ := [word23, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed348 : ¬ possible 7 state348 := deadOf (by decide +kernel)

def state349 : List ℕ := [word23, word32, word39, word51, word56, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed349 : ¬ possible 7 state349 := deadOf (by decide +kernel)

def state350 : List ℕ := [word23, word29, word32, word39, word51, word56, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed350 : ¬ possible 7 state350 := deadOf (by decide +kernel)

def state351 : List ℕ := [word29, word32, word39, word51, word56, word69, word73, word79]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed351 : ¬ possible 7 state351 := deadOf (by decide +kernel)

def state352 : List ℕ := [word12, word29, word32, word39, word51, word56, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed352 : ¬ possible 7 state352 := deadOf (by decide +kernel)

def state353 : List ℕ := [word29, word32, word39, word44, word51, word56, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed353 : ¬ possible 7 state353 := deadOf (by decide +kernel)

def state354 : List ℕ := [word7, word29, word32, word39, word51, word56, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed354 : ¬ possible 7 state354 := deadOf (by decide +kernel)

def state355 : List ℕ := [word29, word32, word39, word51, word56, word65, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed355 : ¬ possible 7 state355 := deadOf (by decide +kernel)

def state356 : List ℕ := [word24, word29, word32, word39, word51, word56, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed356 : ¬ possible 7 state356 := deadOf (by decide +kernel)

def state357 : List ℕ := [word29, word32, word39, word51, word56, word60, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed357 : ¬ possible 7 state357 := deadOf (by decide +kernel)

def state358 : List ℕ := [word16, word29, word32, word39, word51, word56, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed358 : ¬ possible 7 state358 := deadOf (by decide +kernel)

def state359 : List ℕ := [word29, word32, word39, word51, word56, word69, word73, word78]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed359 : ¬ possible 7 state359 := deadOf (by decide +kernel)

def state360 : List ℕ := [word27, word29, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed360 : ¬ possible 7 state360 := deadOf (by decide +kernel)

def state361 : List ℕ := [word27, word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed361 : ¬ possible 7 state361 := deadOf (by decide +kernel)

def state362 : List ℕ := [word27, word29, word39, word51, word56, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed362 : ¬ possible 7 state362 := deadOf (by decide +kernel)

def state363 : List ℕ := [word27, word29, word32, word39, word51, word56, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed363 : ¬ possible 7 state363 := deadOf (by decide +kernel)

def state364 : List ℕ := [word3, word29, word32, word39, word51, word56, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed364 : ¬ possible 7 state364 := deadOf (by decide +kernel)

def state365 : List ℕ := [word29, word32, word39, word51, word56, word67, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed365 : ¬ possible 7 state365 := deadOf (by decide +kernel)

def state366 : List ℕ := [word9, word29, word32, word39, word51, word56, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed366 : ¬ possible 7 state366 := deadOf (by decide +kernel)

def state367 : List ℕ := [word29, word32, word36, word39, word51, word56, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed367 : ¬ possible 7 state367 := deadOf (by decide +kernel)

def state368 : List ℕ := [word29, word32, word36, word39, word51, word56, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed368 : ¬ possible 7 state368 := deadOf (by decide +kernel)

def state369 : List ℕ := [word29, word32, word39, word51, word56, word69, word73, word74]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed369 : ¬ possible 7 state369 := deadOf (by decide +kernel)

def state370 : List ℕ := [word29, word32, word38, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed370 : ¬ possible 7 state370 := deadOf (by decide +kernel)

def state371 : List ℕ := [word29, word32, word38, word39, word51, word56, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed371 : ¬ possible 7 state371 := deadOf (by decide +kernel)

def state372 : List ℕ := [word29, word32, word39, word51, word56, word69, word73, word75]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed372 : ¬ possible 7 state372 := deadOf (by decide +kernel)

def state373 : List ℕ := [word29, word32, word39, word46, word51, word56, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed373 : ¬ possible 7 state373 := deadOf (by decide +kernel)

def state374 : List ℕ := [word29, word32, word39, word51, word56, word62, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed374 : ¬ possible 7 state374 := deadOf (by decide +kernel)

def state375 : List ℕ := [word29, word32, word39, word48, word51, word56, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed375 : ¬ possible 7 state375 := deadOf (by decide +kernel)

def state376 : List ℕ := [word29, word32, word39, word49, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed376 : ¬ possible 7 state376 := deadOf (by decide +kernel)

def state377 : List ℕ := [word29, word32, word39, word49, word51, word56, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed377 : ¬ possible 7 state377 := deadOf (by decide +kernel)

def state378 : List ℕ := [word29, word32, word39, word51, word52, word56, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed378 : ¬ possible 7 state378 := deadOf (by decide +kernel)

def state379 : List ℕ := [word29, word32, word39, word51, word56, word69, word73]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed379 : ¬ possible 8 state379 := by
  apply branchDead [state341, state32, state342, state343, state85, state135, state344, state345, state179, state180, state232, state346, state347, state348, state349, state350, state183, state351, state352, state353, state354, state355, state356, state357, state358, state359, state360, state361, state362, state363, state183, state351, state364, state365, state366, state285, state367, state368, state369, state370, state371, state288, state372, state373, state374, state375, state333, state334, state376, state377, state378] (by decide +kernel) (by decide +kernel)
  exact (addDead closed341 (addDead closed32 (addDead closed342 (addDead closed343 (addDead closed85 (addDead closed135 (addDead closed344 (addDead closed345 (addDead closed179 (addDead closed180 (addDead closed232 (addDead closed346 (addDead closed347 (addDead closed348 (addDead closed349 (addDead closed350 (addDead closed183 (addDead closed351 (addDead closed352 (addDead closed353 (addDead closed354 (addDead closed355 (addDead closed356 (addDead closed357 (addDead closed358 (addDead closed359 (addDead closed360 (addDead closed361 (addDead closed362 (addDead closed363 (addDead closed183 (addDead closed351 (addDead closed364 (addDead closed365 (addDead closed366 (addDead closed285 (addDead closed367 (addDead closed368 (addDead closed369 (addDead closed370 (addDead closed371 (addDead closed288 (addDead closed372 (addDead closed373 (addDead closed374 (addDead closed375 (addDead closed333 (addDead closed334 (addDead closed376 (addDead closed377 (addDead closed378 (noneDead 7))))))))))))))))))))))))))))))))))))))))))))))))))))

def state380 : List ℕ := [word29, word32, word39, word51, word56, word69]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed380 : ¬ possible 9 state380 := by
  apply branchDead [state0, state33, state34, state35, state86, state136, state137, state138, state185, state233, state234, state235, state236, state237, state238, state239, state240, state241, state242, state243, state244, state245, state290, state291, state292, state293, state294, state295, state339, state340, state379] (by decide +kernel) (by decide +kernel)
  exact (addDead closed0 (addDead closed33 (addDead closed34 (addDead closed35 (addDead closed86 (addDead closed136 (addDead closed137 (addDead closed138 (addDead closed185 (addDead closed233 (addDead closed234 (addDead closed235 (addDead closed236 (addDead closed237 (addDead closed238 (addDead closed239 (addDead closed240 (addDead closed241 (addDead closed242 (addDead closed243 (addDead closed244 (addDead closed245 (addDead closed290 (addDead closed291 (addDead closed292 (addDead closed293 (addDead closed294 (addDead closed295 (addDead closed339 (addDead closed340 (addDead closed379 (noneDead 8))))))))))))))))))))))))))))))))

theorem root_excluded (m : ℕ) (hm : m ≤ 9) (S : Finset W) (hl : Live m 0 S) (hsub : ∀ a ∈ S, a ∈ inputs) : False := by
  classical
  let v := inputs.filter (fun a => decide (a ∈ S))
  have hv_nd : v.Nodup := inputs_nodup.filter _
  have hv_eq : v.toFinset = S := by
    ext a
    simp only [v, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsub a h, h⟩⟩
  obtain ⟨idx, hidx, hvm⟩ := filter_eq_pickBitsW (fun a => decide (a ∈ S)) inputs
  have hidx_lt : idx < 64 := by simpa [inputs_len] using hidx
  have hsz := live_size hl
  rw [← hv_eq, List.toFinset_card_of_nodup hv_nd] at hsz
  have hcov := live_cover hl hv_eq
  have hroot : v.map BitVec.toNat ∈ rootsA 9 0 (inputs.map BitVec.toNat) := by
    unfold rootsA
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx_lt, ?_⟩, ?_⟩
    · rw [← pickBitsW_map, ← hvm]
    · rw [Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · apply Nat.ble_eq_true_of_le
        rw [List.length_map]; omega
      · rw [ncuts_map, hcov, negOneP]
        exact Nat.beq_refl _
  let vs := isortW v
  have hvp : vs.Perm v := isortW_perm v
  have hvs_nd : vs.Nodup := hvp.nodup_iff.mpr hv_nd
  have hvs_eq : vs.toFinset = S := (List.toFinset_eq_of_perm _ _ hvp).trans hv_eq
  have hvs_map : vs.map BitVec.toNat = isort (v.map BitVec.toNat) := isortW_map v
  have uniqueRoot : rootsA 9 0 (inputs.map BitVec.toNat) = [inputs.map BitVec.toNat] := by decide +kernel
  rw [uniqueRoot, List.mem_singleton] at hroot
  have hcon : isort (inputs.map BitVec.toNat) = state380 := by decide +kernel
  apply closed380
  exact ⟨m, vs, hm, hvs_nd, hvs_map.trans ((congrArg isort hroot).trans hcon), hvs_eq.symm ▸ hl⟩

theorem main (C : Circuit) (hlegal : PEqualNP.MetaComplexity.FanInTwo C)
    (hsize : C.size ≤ 9) (hnot : ∀ g ∈ C.gates, g.op ≠ GateOp.not)
    (hrep : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = edgeTest x) : False := by
  obtain ⟨m, t, S, hm, ht, hl, hs⟩ := extract C.gates inputs hlegal (circuit_target C hlegal hrep)
  have hc : C.gates.countP (fun g => isNot g.op) = 0 := by
    apply List.countP_eq_zero.mpr
    intro g hg
    have h := hnot g hg
    cases e : g.op <;> simp_all [isNot]
  have et : t = 0 := by omega
  subst t
  exact root_excluded m (hm.trans hsize) S hl hs

end PEqualNP.Outside.V_meta_77279__k10_aux.Mono

namespace PEqualNP.Outside.V_meta_77279__k10_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.or, [4,5]⟩, ⟨.or, [3,6]⟩, ⟨.and, [7,2]⟩, ⟨.or, [8,0]⟩, ⟨.and, [4,2]⟩, ⟨.or, [10,3]⟩, ⟨.and, [6,11]⟩, ⟨.and, [12,0]⟩, ⟨.or, [1,13]⟩, ⟨.and, [9,14]⟩], 15⟩

set_option maxRecDepth 8000 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927037348127492232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 := by
  exact ⟨witness, by simp [FanInTwo, witness], by decide +kernel, by decide +kernel⟩

end PEqualNP.Outside.V_meta_77279__k10_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.V_meta_77279__k10_aux in
theorem PEqualNP.Outside.V_meta_77279__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927037348127492232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927037348127492232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  refine ⟨upper, ?_⟩
  rintro t ⟨C, legal, size, computes⟩
  by_contra h
  have short : C.size ≤ 9 := by omega
  by_cases hn : ∃ g ∈ C.gates, g.op = GateOp.not
  · obtain ⟨g, mem, op⟩ := hn
    have lost : Binary.Signed.binaryCost C.gates < C.size :=
      (List.length_filter_lt_length_iff_exists (p := Binary.Signed.isBinary)).mpr
        ⟨g, mem, by simp [Binary.Signed.isBinary, op]⟩
    have bound := Binary.binary_bound C.gates C.output legal computes
    omega
  · exact Mono.main C legal short (fun g hg he => hn ⟨g, hg, he⟩) computes
