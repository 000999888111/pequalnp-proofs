import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_94207__k9

-- The signed live-wire search and its soundness follow L-meta-8623, L-meta-8463 and L-meta-1449,
-- Apache-2.0 (generic part copied, word width and input count adapted).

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

-- Bit positions 0 through 731 sample false rows and 732 through 1463 sample true rows.
abbrev W := BitVec 1464
-- Free complementation leaves four binary choices up to output polarity.
def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 732 := ((x >>> 732) ^^^ x).setWidth 732
def cuts (ws : List W) : BitVec 732 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 732) ++ (0 : BitVec 732)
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

def differs (i : Fin 732) (w : W) : Prop :=
  w.getLsbD (732+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 732) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 732+i.val < 1464 := by omega
  have hi' : i.val < 1464 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 732) :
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
  change (cuts ws)[j] = (BitVec.allOnes 732)[j]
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
  · change reachable av (BitVec.allOnes 1464 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 1464)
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

private def bit (k : Fin 1464) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 1464) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 1464) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#1464)[k.val] = false; simp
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
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : goal ≠ 0) zero)
    · exact False.elim ((by decide : goal ≠ ~~~0) ones)
    · exact ⟨t, .inl eq.symm, ht⟩
    · exact ⟨t, .inr (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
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

-- Splitting the search into small kernel checks.
theorem bool_glue (c1 c2 c3 c4 d1 d2 n1 n2 n3 n4 : Bool)
    (h1 : c1 = true → n1 = false) (h2 : (d1 && c2) = true → n2 = false)
    (h3 : (d1 && c3) = true → n3 = false) (h4 : (d2 && c4) = true → n4 = false) :
    ((c1 && n1) || (d1 && ((c2 && n2) || (c3 && n3))) || ((d2 && c4) && n4)) = false := by
  revert h1 h2 h3 h4
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases d1 <;> cases d2 <;>
    cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> decide

-- The sixteen candidate branches of `dispatch`: four gate results, each keeping none, a, b or both.
def cand (extra : ℕ) (a b : W) (r : List W) : List (Bool × ℕ × List W) :=
  (ops a b).flatMap fun w =>
    [((sep w ||| cuts r == -1), extra, w :: r),
     ((extra != 0) && (sep w ||| cuts r ||| sep a == -1), extra - 1, w :: a :: r),
     ((extra != 0) && (sep w ||| cuts r ||| sep b == -1), extra - 1, w :: b :: r),
     ((extra ≥ 2) && (sep w ||| cuts r ||| sep a ||| sep b == -1), extra - 2, w :: a :: b :: r)]

theorem dispatch_false (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W)
    (h : ∀ p ∈ cand extra a b r, p.1 = true → next p.2.1 p.2.2 = false) :
    dispatch extra next a b r = false := by
  simp only [dispatch]
  rw [List.any_eq_false]
  intro w hw
  have hc : ∀ p ∈ [((sep w ||| cuts r == -1), extra, w :: r),
      ((extra != 0) && (sep w ||| cuts r ||| sep a == -1), extra - 1, w :: a :: r),
      ((extra != 0) && (sep w ||| cuts r ||| sep b == -1), extra - 1, w :: b :: r),
      ((extra ≥ 2) && (sep w ||| cuts r ||| sep a ||| sep b == -1), extra - 2, w :: a :: b :: r)],
      p.1 = true → next p.2.1 p.2.2 = false :=
    fun p hp => h p (List.mem_flatMap.mpr ⟨w, hw, hp⟩)
  have h1 := hc ((sep w ||| cuts r == -1), extra, w :: r) (by simp)
  have h2 := hc (((extra != 0) && (sep w ||| cuts r ||| sep a == -1)), extra - 1, w :: a :: r) (by simp)
  have h3 := hc (((extra != 0) && (sep w ||| cuts r ||| sep b == -1)), extra - 1, w :: b :: r) (by simp)
  have h4 := hc (((extra ≥ 2) && (sep w ||| cuts r ||| sep a ||| sep b == -1)), extra - 2,
    w :: a :: b :: r) (by simp)
  dsimp only at h1 h2 h3 h4
  rw [Bool.not_eq_true]
  exact bool_glue _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

theorem cand_of_idx (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W)
    (h : ∀ i : ℕ, i < 16 → ((cand extra a b r).getD i (false, 0, [])).1 = true →
      next ((cand extra a b r).getD i (false, 0, [])).2.1
        ((cand extra a b r).getD i (false, 0, [])).2.2 = false) :
    dispatch extra next a b r = false := by
  apply dispatch_false
  intro p hp
  obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hp
  have hlen : (cand extra a b r).length = 16 := rfl
  have hh := h i (hlen ▸ hi)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hpi] at hh
  exact hh

-- From gen_hybrid.py (L-meta-8689 here): an `optimized` node is false when each first-pair part is.
theorem optimized_of_parts (K E np : ℕ) (v : List W)
    (hdone : (v == [goal] || v == [~~~goal]) = false)
    (hlen : (pairs v).length = np)
    (hparts : ∀ j : ℕ, j < np → dispatch E (optimized K) ((pairs v).getD j (0, 0, [])).1
        ((pairs v).getD j (0, 0, [])).2.1 ((pairs v).getD j (0, 0, [])).2.2 = false) :
    optimized (K + 1) E v = false := by
  simp only [optimized, hdone, Bool.false_or]
  rw [List.any_eq_false]
  intro p hp
  obtain ⟨j, hj, hpj⟩ := List.getElem_of_mem hp
  have h := hparts j (hlen ▸ hj)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hpj] at h
  obtain ⟨a, b, r⟩ := p
  exact fun hc => Bool.false_ne_true (h.symm.trans hc)

-- The sample rows are all 732 pairs of a true row and a false row of the table.
def inputs : List W := [0x3f03f03f000fc0fc0fc003f03f03f03f03f03f03f000fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc003f03f03f03f03f03f03f03f03f03f03f03f03f03f03f000fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0xfc003ffc003f000fff000fc003ffc003ffc003ffc003f000fff000fff000fff000fff000fff000fff000fff000fc003ffc003ffc003ffc003ffc003ffc003ffc003ffc003f000fff000fff000fff000fff000fff000fff000fff000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0xffffc000003ffff000000ffffc000003fffffc000003ffff000000ffffff000000ffffff000000ffffff000000ffffc000003fffffc000003fffffc000003fffffc000003ffff000000ffffff000000ffffff000000ffffff000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0xffffffffffc0000000000ffffffffffc000000000003ffffffffff000000000000ffffffffffff000000000000ffffffffffc000000000003fffffffffffc000000000003ffffffffff000000000000ffffffffffff000000000000befbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbef, 0xfffffffffffffffffffff00000000000000000000003ffffffffffffffffffffff000000000000000000000000ffffffffffffffffffffffc000000000000000000000003ffffffffffffffffffffff000000000000000000000000df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7, 0xfffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000ebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaeba, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3c]

def targetFun (x : Fin 7 → Bool) : Bool :=
  (169473973274533425115065594101805088767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

theorem inputs_distinct : inputs.Nodup := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem sample_rows : ∀ j : Fin 1464,
    targetFun (fun k => (inputs.getD k.val 0)[j.val]) = goal[j.val] := by
  decide +kernel

theorem bound_from_impossible (n : ℕ)
    (impossible : ∀ t, t = goal ∨ t = ~~~goal → build basicOps t n inputs.toFinset → False)
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = targetFun x) :
    n < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 1464) :
      (gs.foldl step (inputs.map (bit k))).getD o false = bit k goal := by
    let x (j : Fin 7) : Bool := bit k (inputs.getD j.val 0)
    have width : inputs.length = 7 := rfl
    have same : List.ofFn x = inputs.map (bit k) := by
      apply List.ext_getElem
      · simp [width]
      · intro j hj hsmall
        have hlt : j < inputs.length := by simpa using hsmall
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (inputs.map (bit k)) = bit k goal
    rw [← same, he]
    exact sample_rows k
  obtain ⟨t,ht,run⟩ := compile gs o hg inputs inputs.toFinset init evaluate
  have lift {a b : ℕ} (h : a ≤ b) (hr : build basicOps t a inputs.toFinset) :
      build basicOps t b inputs.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact impossible t ht (lift low run)

-- The search is split by the first pair of live wires: one kernel check per pair.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0 : dispatch 1 (optimized 6) ((pairs inputs).getD 0 (0, 0, [])).1 ((pairs inputs).getD 0 (0, 0, [])).2.1 ((pairs inputs).getD 0 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1 : dispatch 1 (optimized 6) ((pairs inputs).getD 1 (0, 0, [])).1 ((pairs inputs).getD 1 (0, 0, [])).2.1 ((pairs inputs).getD 1 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_2 : dispatch 1 (optimized 6) ((pairs inputs).getD 2 (0, 0, [])).1 ((pairs inputs).getD 2 (0, 0, [])).2.1 ((pairs inputs).getD 2 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_3 : dispatch 1 (optimized 6) ((pairs inputs).getD 3 (0, 0, [])).1 ((pairs inputs).getD 3 (0, 0, [])).2.1 ((pairs inputs).getD 3 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_4 : dispatch 1 (optimized 6) ((pairs inputs).getD 4 (0, 0, [])).1 ((pairs inputs).getD 4 (0, 0, [])).2.1 ((pairs inputs).getD 4 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5 : dispatch 1 (optimized 6) ((pairs inputs).getD 5 (0, 0, [])).1 ((pairs inputs).getD 5 (0, 0, [])).2.1 ((pairs inputs).getD 5 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6 : dispatch 1 (optimized 6) ((pairs inputs).getD 6 (0, 0, [])).1 ((pairs inputs).getD 6 (0, 0, [])).2.1 ((pairs inputs).getD 6 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7 : dispatch 1 (optimized 6) ((pairs inputs).getD 7 (0, 0, [])).1 ((pairs inputs).getD 7 (0, 0, [])).2.1 ((pairs inputs).getD 7 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8 : dispatch 1 (optimized 6) ((pairs inputs).getD 8 (0, 0, [])).1 ((pairs inputs).getD 8 (0, 0, [])).2.1 ((pairs inputs).getD 8 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9 : dispatch 1 (optimized 6) ((pairs inputs).getD 9 (0, 0, [])).1 ((pairs inputs).getD 9 (0, 0, [])).2.1 ((pairs inputs).getD 9 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_10 : dispatch 1 (optimized 6) ((pairs inputs).getD 10 (0, 0, [])).1 ((pairs inputs).getD 10 (0, 0, [])).2.1 ((pairs inputs).getD 10 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11 : dispatch 1 (optimized 6) ((pairs inputs).getD 11 (0, 0, [])).1 ((pairs inputs).getD 11 (0, 0, [])).2.1 ((pairs inputs).getD 11 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12 : dispatch 1 (optimized 6) ((pairs inputs).getD 12 (0, 0, [])).1 ((pairs inputs).getD 12 (0, 0, [])).2.1 ((pairs inputs).getD 12 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13 : dispatch 1 (optimized 6) ((pairs inputs).getD 13 (0, 0, [])).1 ((pairs inputs).getD 13 (0, 0, [])).2.1 ((pairs inputs).getD 13 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_14 : dispatch 1 (optimized 6) ((pairs inputs).getD 14 (0, 0, [])).1 ((pairs inputs).getD 14 (0, 0, [])).2.1 ((pairs inputs).getD 14 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_15 : dispatch 1 (optimized 6) ((pairs inputs).getD 15 (0, 0, [])).1 ((pairs inputs).getD 15 (0, 0, [])).2.1 ((pairs inputs).getD 15 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_16 : dispatch 1 (optimized 6) ((pairs inputs).getD 16 (0, 0, [])).1 ((pairs inputs).getD 16 (0, 0, [])).2.1 ((pairs inputs).getD 16 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_17 : dispatch 1 (optimized 6) ((pairs inputs).getD 17 (0, 0, [])).1 ((pairs inputs).getD 17 (0, 0, [])).2.1 ((pairs inputs).getD 17 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_18 : dispatch 1 (optimized 6) ((pairs inputs).getD 18 (0, 0, [])).1 ((pairs inputs).getD 18 (0, 0, [])).2.1 ((pairs inputs).getD 18 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_19 : dispatch 1 (optimized 6) ((pairs inputs).getD 19 (0, 0, [])).1 ((pairs inputs).getD 19 (0, 0, [])).2.1 ((pairs inputs).getD 19 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_20 : dispatch 1 (optimized 6) ((pairs inputs).getD 20 (0, 0, [])).1 ((pairs inputs).getD 20 (0, 0, [])).2.1 ((pairs inputs).getD 20 (0, 0, [])).2.2 = false := by
  decide +kernel

theorem pairs_count : (pairs inputs).length = 21 := by decide +kernel

theorem parts : ∀ j : ℕ, j < 21 → dispatch 1 (optimized 6) ((pairs inputs).getD j (0, 0, [])).1
    ((pairs inputs).getD j (0, 0, [])).2.1 ((pairs inputs).getD j (0, 0, [])).2.2 = false
  | 0, _ => part_0
  | 1, _ => part_1
  | 2, _ => part_2
  | 3, _ => part_3
  | 4, _ => part_4
  | 5, _ => part_5
  | 6, _ => part_6
  | 7, _ => part_7
  | 8, _ => part_8
  | 9, _ => part_9
  | 10, _ => part_10
  | 11, _ => part_11
  | 12, _ => part_12
  | 13, _ => part_13
  | 14, _ => part_14
  | 15, _ => part_15
  | 16, _ => part_16
  | 17, _ => part_17
  | 18, _ => part_18
  | 19, _ => part_19
  | 20, _ => part_20
  | j + 21, h => absurd h (by omega)

set_option maxRecDepth 8000 in
theorem only_root : inputs.sublists.filter
    (fun ws => decide (ws.length ≤ 7 + 1) && (cuts ws == -1)) = [inputs] := by
  decide +kernel

theorem reject_small : search 7 inputs = false := by
  have hdone : (inputs == [goal] || inputs == [~~~goal]) = false := by decide +kernel
  have hopt : optimized (6 + 1) 1 inputs = false := by
    simp only [optimized, hdone, Bool.false_or]
    rw [List.any_eq_false]
    intro p hp
    obtain ⟨j, hj, hpj⟩ := List.getElem_of_mem hp
    have h := parts j (by rw [← pairs_count]; exact hj)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hpj] at h
    obtain ⟨a, b, r⟩ := p
    exact fun hc => Bool.false_ne_true (h.symm.trans hc)
  rw [search, List.any_eq_false]
  intro ws hws hc
  cases hcond : (decide (ws.length ≤ 7 + 1) && (cuts ws == -1)) with
  | false =>
    rw [hcond, Bool.false_and] at hc
    exact Bool.false_ne_true hc
  | true =>
    have hroot : ws ∈ inputs.sublists.filter
        (fun ws => decide (ws.length ≤ 7 + 1) && (cuts ws == -1)) := List.mem_filter.mpr ⟨hws, hcond⟩
    rw [only_root, List.mem_singleton] at hroot
    subst hroot
    rw [hcond, Bool.true_and] at hc
    exact Bool.false_ne_true (hopt.symm.trans hc)

theorem no_small (t : W) (sign : t = goal ∨ t = ~~~goal)
    (run : build basicOps t 7 inputs.toFinset) : False :=
  Bool.noConfusion ((search_complete sign 7 inputs inputs_distinct run).symm.trans reject_small)

-- A circuit of AND and OR gates only computes a monotone function (AND is List.all, OR is List.any), so a circuit
-- for a table that is not monotone has a NOT gate: its binary gates are fewer than its gates.
theorem snoc_true {l : List Bool} {v : Bool} {i : ℕ} (h : (l ++ [v]).getD i false = true) :
    (i < l.length ∧ l.getD i false = true) ∨ (i = l.length ∧ v = true) := by
  rcases Nat.lt_or_ge i l.length with hlt | hge
  · left
    exact ⟨hlt, by rwa [List.getD_append _ _ _ _ hlt] at h⟩
  · right
    rw [List.getD_append_right _ _ _ _ hge] at h
    rcases Nat.eq_zero_or_pos (i - l.length) with h0 | hpos
    · rw [h0, List.getD_cons_zero] at h
      exact ⟨by omega, h⟩
    · rw [List.getD_eq_default _ _ (by simp; omega)] at h
      exact absurd h Bool.false_ne_true

theorem andor_mono (gs : List Gate) (hb : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ (x y : List Bool), x.length = y.length → (∀ i, x.getD i false = true → y.getD i false = true) →
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).getD i false = true →
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) y).getD i false = true := by
  induction gs with
  | nil =>
    intro x y _ hxy
    simpa using hxy
  | cons g gs ih =>
    intro x y hlen hxy
    simp only [List.foldl_cons]
    have hv : g.op.eval (g.inputs.map fun i => x.getD i false) = true →
        g.op.eval (g.inputs.map fun i => y.getD i false) = true := by
      rcases hb g (List.mem_cons_self ..) with h | h <;> rw [h] <;> simp only [GateOp.eval]
      · intro hx
        rw [List.all_eq_true] at hx ⊢
        intro b hbm
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hbm
        exact hxy j (hx _ (List.mem_map.mpr ⟨j, hj, rfl⟩))
      · intro hx
        rw [List.any_eq_true] at hx ⊢
        obtain ⟨b, hbm, hbv⟩ := hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hbm
        exact ⟨_, List.mem_map.mpr ⟨j, hj, rfl⟩, hxy j hbv⟩
    apply ih (fun g' hg' => hb g' (List.mem_cons_of_mem _ hg'))
    · simp [hlen]
    · intro i hi
      rcases snoc_true hi with ⟨hlt, hx⟩ | ⟨rfl, hx⟩
      · rw [List.getD_append _ _ _ _ (hlen ▸ hlt)]
        exact hxy i hx
      · rw [hlen, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
        exact hv hx

theorem ofFn_le (lo hi : Fin 7 → Bool) (hle : ∀ i : Fin 7, lo i = true → hi i = true) :
    ∀ i, (List.ofFn lo).getD i false = true → (List.ofFn hi).getD i false = true := by
  intro i h
  rcases Nat.lt_or_ge i 7 with h6 | h6
  · have e1 : (List.ofFn lo).getD i false = lo ⟨i, h6⟩ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp [h6]
    have e2 : (List.ofFn hi).getD i false = hi ⟨i, h6⟩ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp [h6]
    rw [e1] at h
    rw [e2]
    exact hle _ h
  · rw [List.getD_eq_default _ _ (by simp; omega)] at h
    exact absurd h Bool.false_ne_true

theorem not_needed (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g) (f : (Fin 7 → Bool) → Bool)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = f x)
    (lo hi : Fin 7 → Bool) (hle : ∀ i : Fin 7, lo i = true → hi i = true)
    (hlo : f lo = true) (hhi : f hi = false) :
    binaryCost gs < gs.length := by
  unfold binaryCost
  rw [List.length_filter_lt_length_iff_exists]
  by_contra hall
  have hb : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro g hgm
    rcases (hg g hgm).1 with h | h | h
    · exact .inl h
    · exact .inr h
    · exact absurd ⟨g, hgm, by simp [isBinary, h]⟩ hall
  have hm := andor_mono gs hb (List.ofFn lo) (List.ofFn hi) (by simp) (ofFn_le lo hi hle) o
  have h1 := he lo
  have h2 := he hi
  unfold Circuit.eval Circuit.wires at h1 h2
  rw [hlo] at h1
  rw [hhi] at h2
  have h3 := hm h1
  rw [h2] at h3
  exact Bool.false_ne_true h3

-- An AND/OR/NOT gate list of size 9 (one NOT gate); the output is the wire produced by the last gate.
def witness : List Gate := [⟨.and, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [12, 13]⟩, ⟨.not, [14]⟩]

theorem witness_legal : ∀ g ∈ witness, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
    g.inputs.length ≤ 2 := by
  simp [witness]

theorem witness_size : witness.length = 9 := rfl

set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 7 → Bool, Circuit.eval ⟨witness, 15⟩ (List.ofFn x) = targetFun x := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem table_eq : ∀ x : Fin 7 → Bool,
    (169473973274533425115065594101805088767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) = targetFun x := by
  decide +kernel

theorem witness_fanin : PEqualNP.MetaComplexity.FanInTwo ⟨witness, 15⟩ := by
  unfold PEqualNP.MetaComplexity.FanInTwo
  intro g hg
  obtain ⟨hop, hlen⟩ := witness_legal g hg
  refine ⟨?_, hlen⟩
  rcases hop with h | h | h <;> simp [h]

theorem value_upper : PEqualNP.MetaComplexity.HasCircuitSize 7
    (fun x : Fin 7 → Bool => (169473973274533425115065594101805088767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 :=
  ⟨⟨witness, 15⟩, witness_fanin, by decide, fun x => (witness_eval x).trans (table_eq x).symm⟩

theorem value_lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 7
    (fun x : Fin 7 → Bool => (169473973274533425115065594101805088767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 9 ≤ t := by
  obtain ⟨⟨gates, o⟩, hF, hs, hr⟩ := h
  have hF' : ∀ g ∈ gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2 := hF
  have hg : ∀ g ∈ gates, legal g := by
    intro g hgm
    obtain ⟨hop, hlen⟩ := hF' g hgm
    unfold legal
    refine ⟨?_, hlen⟩
    exact hop
  have he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn x) = targetFun x :=
    fun x => (hr x).trans (table_eq x)
  have bound := bound_from_impossible 7 no_small gates o hg he
  have hnot := not_needed gates o hg targetFun he (fun i => (15 : ℕ).testBit i.val) (fun i => (31 : ℕ).testBit i.val)
    (by decide) (by decide +kernel) (by decide +kernel)
  have hle : binaryCost gates ≤ gates.length := by
    unfold binaryCost
    exact List.length_filter_le _ _
  have hsz : Circuit.size ⟨gates, o⟩ = gates.length := rfl
  omega

end PEqualNP.Outside.V_meta_94207__k9

theorem PEqualNP.Outside.V_meta_94207__k9 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (169473973274533425115065594101805088767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (169473973274533425115065594101805088767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94207__k9.value_upper, PEqualNP.Outside.V_meta_94207__k9.value_lower⟩
