import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93420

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

abbrev W := BitVec 174
def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 87 := ((x >>> 87) ^^^ x).setWidth 87
def cuts (ws : List W) : BitVec 87 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 87) ++ (0 : BitVec 87)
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

def differs (i : Fin 87) (w : W) : Prop :=
  w.getLsbD (87+i.val) ≠ w.getLsbD i.val

set_option maxRecDepth 100000 in
theorem ops_differs (i : Fin 87) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 87+i.val < 174 := by omega
  have hi' : i.val < 174 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

set_option maxRecDepth 100000 in
theorem cuts_spec (ws : List W) (i : Fin 87) :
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
  change (cuts ws)[j] = (BitVec.allOnes 87)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

set_option maxRecDepth 100000 in
theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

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

def dispatchOp (extra : ℕ) (next : ℕ → List W → Bool) (a b w : W) (r : List W) : Bool :=
  let base := cuts r
  let v := sep w ||| base
  ((v == -1) && next extra (w :: r)) ||
  ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                     ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
  ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  (ops a b).any fun w => dispatchOp extra next a b w r

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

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
    simp only [dispatchOp, cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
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
  · change reachable av (BitVec.allOnes 174 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 174)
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

private def bit (k : Fin 174) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

set_option maxRecDepth 100000 in
private theorem read_bit (w : List W) (i : ℕ) (k : Fin 174) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 174) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (BitVec.ofNat 174 0)[k.val] = false; simp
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

def F (x : Fin 6 → Bool) : Bool := let g6 := x 0 && x 4; let g7 := g6 && x 3; let g8 := g7 || x 5; let g9 := g8 && x 0; let g10 := g9 && x 1; let g11 := g10 || x 2; let g12 := g9 || x 1; let g13 := g12 && g11; let g14 := g6 || x 3; let g15 := g14 && g13; g15

theorem bound_from_search (inputs : List W) (width : inputs.length = 6)
    (nd : inputs.Nodup) (reject : search 8 inputs = false)
    (sample : ∀ k : Fin 174, F (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = F x) :
    8 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 174) :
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
  have lift {a c : ℕ} (h : a ≤ c) (hr : build basicOps t a inputs.toFinset) :
      build basicOps t c inputs.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact Bool.noConfusion (reject.symm.trans (search_complete ht 8 inputs nd (lift low run)))

def r0 : W := 0x000fc07f0e1861ef0cffbb56bfe4de0177d7debbff76
def r1 : W := 0x01f03effb6668673331c3fabeabf6ffedd6de76e79ff
def r2 : W := 0x3e003f7fdb87187cc3e3c3fd555fb7ffaebaf9d7cf9f
def r3 : W := 0x3fffc1806df81f80fc03fc3de79b3bfff83f6bfc97fb
def r4 : W := 0x3ffffe0071ffe000fffc004e79ecc403ffc095fffa24
def r5 : W := 0x3fffffff81ffffff000000739e70f803fffffe012440

theorem dispatchOp_false {extra : ℕ} {next : ℕ → List W → Bool} {a b w : W} {r : List W}
    (h1 : (sep w ||| cuts r == -1) = false ∨ next extra (w :: r) = false)
    (h2 : (sep w ||| cuts r ||| sep a == -1) = false ∨ next (extra - 1) (w :: a :: r) = false)
    (h3 : (sep w ||| cuts r ||| sep b == -1) = false ∨ next (extra - 1) (w :: b :: r) = false)
    (h4 : (sep w ||| cuts r ||| sep a ||| sep b == -1) = false ∨ next (extra - 2) (w :: a :: b :: r) = false) :
    dispatchOp extra next a b w r = false := by
  simp only [dispatchOp]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;>
    simp only [h1, h2, h3, h4, Bool.and_false, Bool.false_and, Bool.or_self]

def rows : List W := [r0, r1, r2, r3, r4, r5]

theorem only_full : ∀ ws ∈ rows.sublists, (decide (ws.length ≤ 9) && (cuts ws == -1)) = true → ws = rows := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_0_1_0_3 : optimized 7 1 [r0 &&& r1, r0, r1, r2, r3, r4, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_0_1_0 : dispatchOp 3 (optimized 7) r0 r1 (r0 &&& r1) [r2, r3, r4, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_0_1_0_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_0_1_1_3 : optimized 7 1 [r0 ||| r1, r0, r1, r2, r3, r4, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_0_1_1 : dispatchOp 3 (optimized 7) r0 r1 (r0 ||| r1) [r2, r3, r4, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_0_1_1_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_0_1_2_3 : optimized 7 1 [r0 &&& ~~~r1, r0, r1, r2, r3, r4, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_0_1_2 : dispatchOp 3 (optimized 7) r0 r1 (r0 &&& ~~~r1) [r2, r3, r4, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_0_1_2_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_0_1_3_3 : optimized 7 1 [r1 &&& ~~~r0, r0, r1, r2, r3, r4, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_0_1_3 : dispatchOp 3 (optimized 7) r0 r1 (r1 &&& ~~~r0) [r2, r3, r4, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_0_1_3_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_0_2_0_3 : optimized 7 1 [r0 &&& r2, r0, r2, r1, r3, r4, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_0_2_0 : dispatchOp 3 (optimized 7) r0 r2 (r0 &&& r2) [r1, r3, r4, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_0_2_0_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_0_2_1_3 : optimized 7 1 [r0 ||| r2, r0, r2, r1, r3, r4, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_0_2_1 : dispatchOp 3 (optimized 7) r0 r2 (r0 ||| r2) [r1, r3, r4, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_0_2_1_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_0_2_2_3 : optimized 7 1 [r0 &&& ~~~r2, r0, r2, r1, r3, r4, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_0_2_2 : dispatchOp 3 (optimized 7) r0 r2 (r0 &&& ~~~r2) [r1, r3, r4, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_0_2_2_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_0_2_3_3 : optimized 7 1 [r2 &&& ~~~r0, r0, r2, r1, r3, r4, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_0_2_3 : dispatchOp 3 (optimized 7) r0 r2 (r2 &&& ~~~r0) [r1, r3, r4, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_0_2_3_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_0_3_0_3 : optimized 7 1 [r0 &&& r3, r0, r3, r1, r2, r4, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_0_3_0 : dispatchOp 3 (optimized 7) r0 r3 (r0 &&& r3) [r1, r2, r4, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_0_3_0_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_0_3_1_3 : optimized 7 1 [r0 ||| r3, r0, r3, r1, r2, r4, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_0_3_1 : dispatchOp 3 (optimized 7) r0 r3 (r0 ||| r3) [r1, r2, r4, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_0_3_1_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_0_3_2_3 : optimized 7 1 [r0 &&& ~~~r3, r0, r3, r1, r2, r4, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_0_3_2 : dispatchOp 3 (optimized 7) r0 r3 (r0 &&& ~~~r3) [r1, r2, r4, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_0_3_2_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_0_3_3_3 : optimized 7 1 [r3 &&& ~~~r0, r0, r3, r1, r2, r4, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_0_3_3 : dispatchOp 3 (optimized 7) r0 r3 (r3 &&& ~~~r0) [r1, r2, r4, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_0_3_3_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_0_4_0_1 : optimized 7 2 [r0 &&& r4, r0, r1, r2, r3, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_0_4_0_3 : optimized 7 1 [r0 &&& r4, r0, r4, r1, r2, r3, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_0_4_0 : dispatchOp 3 (optimized 7) r0 r4 (r0 &&& r4) [r1, r2, r3, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inr q_0_4_0_1) (Or.inl (by decide +kernel)) (Or.inr q_0_4_0_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_0_4_1_3 : optimized 7 1 [r0 ||| r4, r0, r4, r1, r2, r3, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_0_4_1 : dispatchOp 3 (optimized 7) r0 r4 (r0 ||| r4) [r1, r2, r3, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_0_4_1_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_0_4_2_1 : optimized 7 2 [r0 &&& ~~~r4, r0, r1, r2, r3, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_0_4_2_3 : optimized 7 1 [r0 &&& ~~~r4, r0, r4, r1, r2, r3, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_0_4_2 : dispatchOp 3 (optimized 7) r0 r4 (r0 &&& ~~~r4) [r1, r2, r3, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inr q_0_4_2_1) (Or.inl (by decide +kernel)) (Or.inr q_0_4_2_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_0_4_3_3 : optimized 7 1 [r4 &&& ~~~r0, r0, r4, r1, r2, r3, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_0_4_3 : dispatchOp 3 (optimized 7) r0 r4 (r4 &&& ~~~r0) [r1, r2, r3, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_0_4_3_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_0_5_0_1 : optimized 7 2 [r0 &&& r5, r0, r1, r2, r3, r4] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_0_5_0_3 : optimized 7 1 [r0 &&& r5, r0, r5, r1, r2, r3, r4] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_0_5_0 : dispatchOp 3 (optimized 7) r0 r5 (r0 &&& r5) [r1, r2, r3, r4] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inr q_0_5_0_1) (Or.inl (by decide +kernel)) (Or.inr q_0_5_0_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_0_5_1_3 : optimized 7 1 [r0 ||| r5, r0, r5, r1, r2, r3, r4] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_0_5_1 : dispatchOp 3 (optimized 7) r0 r5 (r0 ||| r5) [r1, r2, r3, r4] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_0_5_1_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_0_5_2_1 : optimized 7 2 [r0 &&& ~~~r5, r0, r1, r2, r3, r4] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_0_5_2_3 : optimized 7 1 [r0 &&& ~~~r5, r0, r5, r1, r2, r3, r4] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_0_5_2 : dispatchOp 3 (optimized 7) r0 r5 (r0 &&& ~~~r5) [r1, r2, r3, r4] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inr q_0_5_2_1) (Or.inl (by decide +kernel)) (Or.inr q_0_5_2_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_0_5_3_3 : optimized 7 1 [r5 &&& ~~~r0, r0, r5, r1, r2, r3, r4] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_0_5_3 : dispatchOp 3 (optimized 7) r0 r5 (r5 &&& ~~~r0) [r1, r2, r3, r4] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_0_5_3_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_1_2_0_3 : optimized 7 1 [r1 &&& r2, r1, r2, r0, r3, r4, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_1_2_0 : dispatchOp 3 (optimized 7) r1 r2 (r1 &&& r2) [r0, r3, r4, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_1_2_0_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_1_2_1_3 : optimized 7 1 [r1 ||| r2, r1, r2, r0, r3, r4, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_1_2_1 : dispatchOp 3 (optimized 7) r1 r2 (r1 ||| r2) [r0, r3, r4, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_1_2_1_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_1_2_2_3 : optimized 7 1 [r1 &&& ~~~r2, r1, r2, r0, r3, r4, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_1_2_2 : dispatchOp 3 (optimized 7) r1 r2 (r1 &&& ~~~r2) [r0, r3, r4, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_1_2_2_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_1_2_3_3 : optimized 7 1 [r2 &&& ~~~r1, r1, r2, r0, r3, r4, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_1_2_3 : dispatchOp 3 (optimized 7) r1 r2 (r2 &&& ~~~r1) [r0, r3, r4, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_1_2_3_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_1_3_0_3 : optimized 7 1 [r1 &&& r3, r1, r3, r0, r2, r4, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_1_3_0 : dispatchOp 3 (optimized 7) r1 r3 (r1 &&& r3) [r0, r2, r4, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_1_3_0_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_1_3_1_3 : optimized 7 1 [r1 ||| r3, r1, r3, r0, r2, r4, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_1_3_1 : dispatchOp 3 (optimized 7) r1 r3 (r1 ||| r3) [r0, r2, r4, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_1_3_1_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_1_3_2_3 : optimized 7 1 [r1 &&& ~~~r3, r1, r3, r0, r2, r4, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_1_3_2 : dispatchOp 3 (optimized 7) r1 r3 (r1 &&& ~~~r3) [r0, r2, r4, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_1_3_2_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_1_3_3_3 : optimized 7 1 [r3 &&& ~~~r1, r1, r3, r0, r2, r4, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_1_3_3 : dispatchOp 3 (optimized 7) r1 r3 (r3 &&& ~~~r1) [r0, r2, r4, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_1_3_3_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_1_4_0_3 : optimized 7 1 [r1 &&& r4, r1, r4, r0, r2, r3, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_1_4_0 : dispatchOp 3 (optimized 7) r1 r4 (r1 &&& r4) [r0, r2, r3, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_1_4_0_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_1_4_1_3 : optimized 7 1 [r1 ||| r4, r1, r4, r0, r2, r3, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_1_4_1 : dispatchOp 3 (optimized 7) r1 r4 (r1 ||| r4) [r0, r2, r3, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_1_4_1_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_1_4_2_3 : optimized 7 1 [r1 &&& ~~~r4, r1, r4, r0, r2, r3, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_1_4_2 : dispatchOp 3 (optimized 7) r1 r4 (r1 &&& ~~~r4) [r0, r2, r3, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_1_4_2_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_1_4_3_3 : optimized 7 1 [r4 &&& ~~~r1, r1, r4, r0, r2, r3, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_1_4_3 : dispatchOp 3 (optimized 7) r1 r4 (r4 &&& ~~~r1) [r0, r2, r3, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_1_4_3_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_1_5_0_3 : optimized 7 1 [r1 &&& r5, r1, r5, r0, r2, r3, r4] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_1_5_0 : dispatchOp 3 (optimized 7) r1 r5 (r1 &&& r5) [r0, r2, r3, r4] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_1_5_0_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_1_5_1_3 : optimized 7 1 [r1 ||| r5, r1, r5, r0, r2, r3, r4] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_1_5_1 : dispatchOp 3 (optimized 7) r1 r5 (r1 ||| r5) [r0, r2, r3, r4] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_1_5_1_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_1_5_2_3 : optimized 7 1 [r1 &&& ~~~r5, r1, r5, r0, r2, r3, r4] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_1_5_2 : dispatchOp 3 (optimized 7) r1 r5 (r1 &&& ~~~r5) [r0, r2, r3, r4] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_1_5_2_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_1_5_3_3 : optimized 7 1 [r5 &&& ~~~r1, r1, r5, r0, r2, r3, r4] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_1_5_3 : dispatchOp 3 (optimized 7) r1 r5 (r5 &&& ~~~r1) [r0, r2, r3, r4] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_1_5_3_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_2_3_0_3 : optimized 7 1 [r2 &&& r3, r2, r3, r0, r1, r4, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_2_3_0 : dispatchOp 3 (optimized 7) r2 r3 (r2 &&& r3) [r0, r1, r4, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_2_3_0_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_2_3_1_3 : optimized 7 1 [r2 ||| r3, r2, r3, r0, r1, r4, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_2_3_1 : dispatchOp 3 (optimized 7) r2 r3 (r2 ||| r3) [r0, r1, r4, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_2_3_1_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_2_3_2_3 : optimized 7 1 [r2 &&& ~~~r3, r2, r3, r0, r1, r4, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_2_3_2 : dispatchOp 3 (optimized 7) r2 r3 (r2 &&& ~~~r3) [r0, r1, r4, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_2_3_2_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_2_3_3_3 : optimized 7 1 [r3 &&& ~~~r2, r2, r3, r0, r1, r4, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_2_3_3 : dispatchOp 3 (optimized 7) r2 r3 (r3 &&& ~~~r2) [r0, r1, r4, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_2_3_3_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_2_4_0_3 : optimized 7 1 [r2 &&& r4, r2, r4, r0, r1, r3, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_2_4_0 : dispatchOp 3 (optimized 7) r2 r4 (r2 &&& r4) [r0, r1, r3, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_2_4_0_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_2_4_1_3 : optimized 7 1 [r2 ||| r4, r2, r4, r0, r1, r3, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_2_4_1 : dispatchOp 3 (optimized 7) r2 r4 (r2 ||| r4) [r0, r1, r3, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_2_4_1_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_2_4_2_3 : optimized 7 1 [r2 &&& ~~~r4, r2, r4, r0, r1, r3, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_2_4_2 : dispatchOp 3 (optimized 7) r2 r4 (r2 &&& ~~~r4) [r0, r1, r3, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_2_4_2_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_2_4_3_3 : optimized 7 1 [r4 &&& ~~~r2, r2, r4, r0, r1, r3, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_2_4_3 : dispatchOp 3 (optimized 7) r2 r4 (r4 &&& ~~~r2) [r0, r1, r3, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_2_4_3_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_2_5_0_3 : optimized 7 1 [r2 &&& r5, r2, r5, r0, r1, r3, r4] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_2_5_0 : dispatchOp 3 (optimized 7) r2 r5 (r2 &&& r5) [r0, r1, r3, r4] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_2_5_0_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_2_5_1_3 : optimized 7 1 [r2 ||| r5, r2, r5, r0, r1, r3, r4] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_2_5_1 : dispatchOp 3 (optimized 7) r2 r5 (r2 ||| r5) [r0, r1, r3, r4] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_2_5_1_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_2_5_2_3 : optimized 7 1 [r2 &&& ~~~r5, r2, r5, r0, r1, r3, r4] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_2_5_2 : dispatchOp 3 (optimized 7) r2 r5 (r2 &&& ~~~r5) [r0, r1, r3, r4] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_2_5_2_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_2_5_3_3 : optimized 7 1 [r5 &&& ~~~r2, r2, r5, r0, r1, r3, r4] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_2_5_3 : dispatchOp 3 (optimized 7) r2 r5 (r5 &&& ~~~r2) [r0, r1, r3, r4] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_2_5_3_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_3_4_0_3 : optimized 7 1 [r3 &&& r4, r3, r4, r0, r1, r2, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_3_4_0 : dispatchOp 3 (optimized 7) r3 r4 (r3 &&& r4) [r0, r1, r2, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_3_4_0_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_3_4_1_3 : optimized 7 1 [r3 ||| r4, r3, r4, r0, r1, r2, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_3_4_1 : dispatchOp 3 (optimized 7) r3 r4 (r3 ||| r4) [r0, r1, r2, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_3_4_1_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_3_4_2_3 : optimized 7 1 [r3 &&& ~~~r4, r3, r4, r0, r1, r2, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_3_4_2 : dispatchOp 3 (optimized 7) r3 r4 (r3 &&& ~~~r4) [r0, r1, r2, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_3_4_2_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_3_4_3_3 : optimized 7 1 [r4 &&& ~~~r3, r3, r4, r0, r1, r2, r5] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_3_4_3 : dispatchOp 3 (optimized 7) r3 r4 (r4 &&& ~~~r3) [r0, r1, r2, r5] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_3_4_3_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_3_5_0_3 : optimized 7 1 [r3 &&& r5, r3, r5, r0, r1, r2, r4] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_3_5_0 : dispatchOp 3 (optimized 7) r3 r5 (r3 &&& r5) [r0, r1, r2, r4] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_3_5_0_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_3_5_1_3 : optimized 7 1 [r3 ||| r5, r3, r5, r0, r1, r2, r4] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_3_5_1 : dispatchOp 3 (optimized 7) r3 r5 (r3 ||| r5) [r0, r1, r2, r4] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_3_5_1_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_3_5_2_3 : optimized 7 1 [r3 &&& ~~~r5, r3, r5, r0, r1, r2, r4] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_3_5_2 : dispatchOp 3 (optimized 7) r3 r5 (r3 &&& ~~~r5) [r0, r1, r2, r4] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_3_5_2_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_3_5_3_3 : optimized 7 1 [r5 &&& ~~~r3, r3, r5, r0, r1, r2, r4] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_3_5_3 : dispatchOp 3 (optimized 7) r3 r5 (r5 &&& ~~~r3) [r0, r1, r2, r4] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_3_5_3_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_4_5_0_3 : optimized 7 1 [r4 &&& r5, r4, r5, r0, r1, r2, r3] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_4_5_0 : dispatchOp 3 (optimized 7) r4 r5 (r4 &&& r5) [r0, r1, r2, r3] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_4_5_0_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_4_5_1_3 : optimized 7 1 [r4 ||| r5, r4, r5, r0, r1, r2, r3] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_4_5_1 : dispatchOp 3 (optimized 7) r4 r5 (r4 ||| r5) [r0, r1, r2, r3] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_4_5_1_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_4_5_2_3 : optimized 7 1 [r4 &&& ~~~r5, r4, r5, r0, r1, r2, r3] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_4_5_2 : dispatchOp 3 (optimized 7) r4 r5 (r4 &&& ~~~r5) [r0, r1, r2, r3] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_4_5_2_3)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem q_4_5_3_3 : optimized 7 1 [r5 &&& ~~~r4, r4, r5, r0, r1, r2, r3] = false := by
  decide +kernel
set_option maxRecDepth 32000 in
theorem p_4_5_3 : dispatchOp 3 (optimized 7) r4 r5 (r5 &&& ~~~r4) [r0, r1, r2, r3] = false :=
  dispatchOp_false (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)) (Or.inr q_4_5_3_3)

set_option maxRecDepth 32000 in
theorem opt_rows : optimized 8 3 rows = false := by
  rw [optimized]
  simp only [rows, pairs, singles, dispatch, ops,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.any_cons, List.any_nil, Bool.or_false,
    p_0_1_0, p_0_1_1, p_0_1_2, p_0_1_3, p_0_2_0, p_0_2_1, p_0_2_2, p_0_2_3, p_0_3_0, p_0_3_1, p_0_3_2, p_0_3_3, p_0_4_0, p_0_4_1, p_0_4_2, p_0_4_3, p_0_5_0, p_0_5_1, p_0_5_2, p_0_5_3, p_1_2_0, p_1_2_1, p_1_2_2, p_1_2_3, p_1_3_0, p_1_3_1, p_1_3_2, p_1_3_3, p_1_4_0, p_1_4_1, p_1_4_2, p_1_4_3, p_1_5_0, p_1_5_1, p_1_5_2, p_1_5_3, p_2_3_0, p_2_3_1, p_2_3_2, p_2_3_3, p_2_4_0, p_2_4_1, p_2_4_2, p_2_4_3, p_2_5_0, p_2_5_1, p_2_5_2, p_2_5_3, p_3_4_0, p_3_4_1, p_3_4_2, p_3_4_3, p_3_5_0, p_3_5_1, p_3_5_2, p_3_5_3, p_4_5_0, p_4_5_1, p_4_5_2, p_4_5_3]
  decide +kernel

theorem reject : search 8 rows = false := by
  unfold search
  rw [List.any_eq_false]
  intro ws hws
  cases h : (decide (ws.length ≤ 9) && (cuts ws == -1))
  · simp
  · have heq := only_full ws hws h
    subst heq
    simpa [rows] using opt_rows

set_option maxRecDepth 8000 in
theorem bound (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = F x) : 8 < binaryCost gs :=
  bound_from_search rows rfl (by decide +kernel) reject (by decide +kernel) gs o hg he

theorem bridge : ∀ x : Fin 6 → Bool, Nat.testBit (3903383552 * 2 ^ 32 + 3900751872) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) = F x := by
  decide +kernel

def wg : List PEqualNP.CircuitLowerBounds.Gate := [⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 13]⟩]

theorem wfits : PEqualNP.MetaComplexity.Monotone2 ⟨wg, 15⟩ := by
  intro g hg
  simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem weval : ∀ x : Fin 6 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨wg, 15⟩ (List.ofFn x) = Nat.testBit (3903383552 * 2 ^ 32 + 3900751872) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel

end PEqualNP.Outside.L_meta_93420

theorem PEqualNP.Outside.L_meta_93420 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3903383552 * 2 ^ 32 + 3900751872) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3903383552 * 2 ^ 32 + 3900751872) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s ⟨C, hfan, hsize, heval⟩
  by_cases hasNot : ∃ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not
  · obtain ⟨g, mem, op⟩ := hasNot
    have short : PEqualNP.Outside.L_meta_93420.binaryCost C.gates < C.gates.length :=
      (List.length_filter_lt_length_iff_exists (p := PEqualNP.Outside.L_meta_93420.isBinary)).mpr
        ⟨g, mem, by simp [PEqualNP.Outside.L_meta_93420.isBinary, op]⟩
    have hleg : ∀ g ∈ C.gates, PEqualNP.Outside.L_meta_93420.legal g := by
      intro g hg
      obtain ⟨hop, hlen⟩ := hfan g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
      exact ⟨hop, hlen⟩
    have hb := PEqualNP.Outside.L_meta_93420.bound C.gates C.output hleg (fun x => (heval x).trans (PEqualNP.Outside.L_meta_93420.bridge x))
    have hsz : C.size = C.gates.length := rfl
    have hl : (⟨PEqualNP.Outside.L_meta_93420.wg, 15⟩ : PEqualNP.CircuitLowerBounds.Circuit).size = 10 := rfl
    exact ⟨⟨PEqualNP.Outside.L_meta_93420.wg, 15⟩, PEqualNP.Outside.L_meta_93420.wfits, by omega, PEqualNP.Outside.L_meta_93420.weval⟩
  · refine ⟨C, ?_, hsize, heval⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    refine ⟨?_, hlen⟩
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hasNot ⟨g, hg, h⟩).elim
