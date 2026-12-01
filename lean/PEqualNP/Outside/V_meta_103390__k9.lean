import PEqualNP.Defs

-- The live-wire completeness proof follows the Apache-2.0 development in L_meta_15189 and V_meta_77159.
namespace PEqualNP.Outside.V_meta_103390__k9_aux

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

abbrev W := BitVec 1242

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 621 := ((x >>> 621) ^^^ x).setWidth 621
def cuts (ws : List W) : BitVec 621 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 621) ++ (0 : BitVec 621)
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

def differs (i : Fin 621) (w : W) : Prop :=
  w.getLsbD (621+i.val) ≠ w.getLsbD i.val

set_option maxRecDepth 100000 in
theorem ops_differs (i : Fin 621) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra fail
  have ha : ¬ differs i a := fun h => fail (.inl h)
  have hb : ¬ differs i b := fun h => fail (.inr h)
  apply hd
  unfold differs at ha hb
  have ha' : a.getLsbD (621 + i.val) = a.getLsbD i.val := Classical.byContradiction ha
  have hb' : b.getLsbD (621 + i.val) = b.getLsbD i.val := Classical.byContradiction hb
  have hi : 621+i.val < 1242 := by omega
  have hi' : i.val < 1242 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha', hb']

set_option maxRecDepth 100000 in
theorem cuts_spec (ws : List W) (i : Fin 621) :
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
  change (cuts ws)[j] = (BitVec.allOnes 621)[j]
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
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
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
  · change reachable av (BitVec.allOnes 1242 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 1242)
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

private def bit (k : Fin 1242) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

set_option maxRecDepth 100000 in
private theorem read_bit (w : List W) (i : ℕ) (k : Fin 1242) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 1242) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change ((0 : BitVec 1242))[k.val] = false; simp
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

def Fk (x : Fin 7 → Bool) : Bool :=
  Nat.testBit ((268435455 * 2^50 + 1125899638422528) * 2^50 + 246290604621824) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)

theorem bound_from_search (inputs : List W) (width : inputs.length = 7)
    (nd : inputs.Nodup) (reject : search 8 inputs = false)
    (sample : ∀ k : Fin 1242, Fk (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = Fk x) :
    8 < binaryCost gs := by
  by_contra hnot
  have low : binaryCost gs ≤ 8 := Nat.le_of_not_lt hnot
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 1242) :
      (gs.foldl step (inputs.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 7) : Bool := bit k (inputs.getD i.val 0)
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
  exact Bool.noConfusion (reject.symm.trans (search_complete ht 8 inputs nd (lift low run)))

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

theorem optimized_layer (k e : ℕ) (ws : List W) :
    optimized (k+1) e ws = ((ws == [goal] || ws == [~~~goal]) ||
      (children e ws).any (fun x => optimized k x.1 x.2)) := by
  simp only [optimized, children, List.any_flatMap]
  apply congrArg (fun z => (ws == [goal] || ws == [~~~goal]) || z)
  apply congrArg (List.any (pairs ws))
  funext ⟨a,b,r⟩
  exact branch_eq ..

theorem reject_of_children {k e : ℕ} {ws : List W} {layer : List State}
    (stop : (ws == [goal] || ws == [~~~goal]) = false)
    (split : children e ws = layer)
    (reject : (layer.any fun s => optimized k s.1 s.2) = false) :
    optimized (k+1) e ws = false := by rw [optimized_layer, stop, split, reject]; rfl



abbrev Rejected (k : ℕ) := {s : State // optimized k s.1 s.2 = false}

def leaf (k e : ℕ) (ws : List W) (check : optimized k e ws = false := by decide +kernel) :
    Rejected k := ⟨(e,ws),check⟩

theorem reject_list (k : ℕ) (xs : List (Rejected k)) :
    ((xs.map Subtype.val).any fun s => optimized k s.1 s.2) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.any_cons,x.property,ih,Bool.false_or]

def node (k e : ℕ) (ws : List W) (xs : List (Rejected k))
    (stop : (ws == [goal] || ws == [~~~goal]) = false := by decide +kernel)
    (split : children e ws = xs.map Subtype.val := by decide +kernel) : Rejected (k+1) :=
  ⟨(e,ws),reject_of_children stop split (reject_list k xs)⟩


def w0 : W := ((((((((((((((((((((((((3912831868360 * 2^50 + 489314653757983) * 2^50 + 427151725560567) * 2^50 + 581570315516866) * 2^50 + 131606537810440) * 2^50 + 1090117197872193) * 2^50 + 544294217195999) * 2^50 + 440105156353526) * 2^50 + 286387765279726) * 2^50 + 660886880330576) * 2^50 + 808675787069375) * 2^50 + 747841508866632) * 2^50 + 712444334602303) * 2^50 + 567313906548608) * 2^50 + 1121518973349919) * 2^50 + 985711637954304) * 2^50 + 70300091777031) * 2^50 + 1123701420326912) * 2^50 + 280926293591039) * 2^50 + 563224764235768) * 2^50 + 4396973031360) * 2^50 + 17587891085311) * 2^50 + 844425466986496) * 2^50 + 281470681744383) * 2^50 + 1108307724992511)
def w1 : W := ((((((((((((((((((((((((4329452791824 * 2^50 + 527465002794850) * 2^50 + 9066071982971) * 2^50 + 979948464618991) * 2^50 + 458513813331837) * 2^50 + 143027520921070) * 2^50 + 70439338374786) * 2^50 + 35764123428896) * 2^50 + 572278349664322) * 2^50 + 731316359903099) * 2^50 + 967290384056579) * 2^50 + 897409487847277) * 2^50 + 1085924668571711) * 2^50 + 1121502128750592) * 2^50 + 1125882727235552) * 2^50 + 549755289600) * 2^50 + 70368677068807) * 2^50 + 1125899369971712) * 2^50 + 281473902969855) * 2^50 + 1125625028952063) * 2^50 + 1121501860593663) * 2^50 + 1108307720806399) * 2^50 + 1125899906842623) * 2^50 + 844424930132991) * 2^50 + 1125899902648320)
def w2 : W := ((((((((((((((((((((((((1905757519872 * 2^50 + 545219244459012) * 2^50 + 17967717772288) * 2^50 + 550028566263) * 2^50 + 839887251112976) * 2^50 + 286036585737975) * 2^50 + 835343255355652) * 2^50 + 71500433440507) * 2^50 + 1054021515747460) * 2^50 + 856807822998013) * 2^50 + 127375506992093) * 2^50 + 67610064376718) * 2^50 + 1105253726420928) * 2^50 + 268435455) * 2^50 + 262143) * 2^50 + 1125350151028736) * 2^50 + 70368744177656) * 2^50 + 0) * 2^50 + 281474976709632) * 2^50 + 16383) * 2^50 + 1125899906580480) * 2^50 + 8191) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623)
def w3 : W := ((((((((((((((((((((((((3151964897021 * 2^50 + 562949953947656) * 2^50 + 35647015860157) * 2^50 + 1053296688758784) * 2^50 + 70403649308704) * 2^50 + 571987203651451) * 2^50 + 980622501673967) * 2^50 + 839924341542977) * 2^50 + 17871427092743) * 2^50 + 21457152754430) * 2^50 + 991686707580398) * 2^50 + 1057450444680432) * 2^50 + 1115794115133439) * 2^50 + 1125899638407168) * 2^50 + 262143) * 2^50 + 1125899906842623) * 2^50 + 1055531162664960) * 2^50 + 0) * 2^50 + 281474976710655) * 2^50 + 1125899906826240) * 2^50 + 0) * 2^50 + 8191) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623)
def w4 : W := ((((((((((((((((((((((((4361201102686 * 2^50 + 833343238156207) * 2^50 + 772406918512672) * 2^50 + 35201560350724) * 2^50 + 2200097259584) * 2^50 + 17593126680700) * 2^50 + 136472718015503) * 2^50 + 848756372127996) * 2^50 + 69286148113392) * 2^50 + 32951005872992) * 2^50 + 1119268241928688) * 2^50 + 1123973078191872) * 2^50 + 845455925706751) * 2^50 + 1125899906842623) * 2^50 + 1125899906580480) * 2^50 + 0) * 2^50 + 0) * 2^50 + 0) * 2^50 + 281474976710655) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 1125899906834432) * 2^50 + 536870911) * 2^50 + 1125899906841600) * 2^50 + 0)
def w5 : W := ((((((((((((((((((((((((3738566119327 * 2^50 + 274825961525199) * 2^50 + 913746645497918) * 2^50 + 68203023441671) * 2^50 + 848687652135038) * 2^50 + 34635687919616) * 2^50 + 67141640) * 2^50 + 2200097521792) * 2^50 + 35192964121088) * 2^50 + 32985348834176) * 2^50 + 1123735210294784) * 2^50 + 1125627174326271) * 2^50 + 1099245289471) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 844424930131968) * 2^50 + 0) * 2^50 + 0) * 2^50 + 0) * 2^50 + 536870911) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623)
def w6 : W := ((((((((((((((((((((((((36574859296 * 2^50 + 283691315105808) * 2^50 + 70857359868864) * 2^50 + 1056596834771064) * 2^50 + 136406030094208) * 2^50 + 1090989339378561) * 2^50 + 987226017038832) * 2^50 + 136371669835521) * 2^50 + 1056063868664839) * 2^50 + 1090732681591808) * 2^50 + 7) * 2^50 + 28672) * 2^50 + 7696583491583) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 1125899369971712) * 2^50 + 0) * 2^50 + 0)
def w7 : W := w0 &&& w1
def w8 : W := w0 ||| w1
def w9 : W := w0 &&& ~~~w1
def w10 : W := w8 &&& w2
def w11 : W := w2 &&& ~~~w8
def w12 : W := w8 &&& w3
def w13 : W := w3 &&& ~~~w8
def w14 : W := w8 ||| w4
def w15 : W := w8 &&& ~~~w4
def w16 : W := w8 &&& w5
def w17 : W := w5 &&& ~~~w8
def w18 : W := w8 ||| w6
def w19 : W := w8 &&& ~~~w6
def w20 : W := w1 &&& w2
def w21 : W := w2 &&& ~~~w1
def w22 : W := w1 &&& w3
def w23 : W := w3 &&& ~~~w1
def w24 : W := w1 ||| w4
def w25 : W := w1 &&& ~~~w4
def w26 : W := w1 ||| w5
def w27 : W := w1 &&& ~~~w5
def w28 : W := w1 &&& w6
def w29 : W := w6 &&& ~~~w1
def w30 : W := w2 &&& w3
def w31 : W := w2 &&& ~~~w3
def w32 : W := w3 &&& ~~~w2
def w33 : W := w9 &&& w2
def w34 : W := w2 &&& ~~~w9
def w35 : W := w9 &&& w3
def w36 : W := w3 &&& ~~~w9
def w37 : W := w9 ||| w4
def w38 : W := w9 &&& ~~~w4
def w39 : W := w9 &&& w5
def w40 : W := w5 &&& ~~~w9
def w41 : W := w9 ||| w6
def w42 : W := w9 &&& ~~~w6
def w43 : W := w1 &&& ~~~w0
def w44 : W := w0 &&& w2
def w45 : W := w2 &&& ~~~w0
def w46 : W := w10 ||| w1
def w47 : W := w30 &&& w0
def w48 : W := w3 &&& ~~~w44
def w49 : W := w44 ||| w4
def w50 : W := w44 &&& ~~~w4
def w51 : W := w44 &&& w5
def w52 : W := w5 &&& ~~~w44
def w53 : W := w44 ||| w6
def w54 : W := w44 &&& ~~~w6
def w55 : W := w0 ||| w2
def w56 : W := w0 &&& ~~~w2
def w57 : W := w11 ||| w1
def w58 : W := w30 &&& ~~~w0
def w59 : W := w3 &&& ~~~w45
def w60 : W := w45 ||| w4
def w61 : W := w45 &&& ~~~w4
def w62 : W := w45 &&& w5
def w63 : W := w5 &&& ~~~w45
def w64 : W := w45 ||| w6
def w65 : W := w45 &&& ~~~w6
def w66 : W := w0 &&& w3
def w67 : W := w3 &&& ~~~w0
def w68 : W := w12 ||| w1
def w69 : W := w2 &&& ~~~w47
def w70 : W := w66 ||| w4
def w71 : W := w66 &&& ~~~w4
def w72 : W := w66 &&& w5
def w73 : W := w5 &&& ~~~w66
def w74 : W := w66 ||| w6
def w75 : W := w66 &&& ~~~w6
def w76 : W := w0 ||| w3
def w77 : W := w0 &&& ~~~w3
def w78 : W := w13 ||| w1
def w79 : W := w2 &&& ~~~w48
def w80 : W := w67 ||| w4
def w81 : W := w67 &&& ~~~w4
def w82 : W := w67 &&& w5
def w83 : W := w5 &&& ~~~w67
def w84 : W := w67 ||| w6
def w85 : W := w67 &&& ~~~w6
def w86 : W := w0 &&& w4
def w87 : W := w0 ||| w4
def w88 : W := w0 &&& ~~~w4
def w89 : W := w14 &&& ~~~w1
def w90 : W := w49 &&& w2
def w91 : W := w70 &&& w3
def w92 : W := w87 &&& w5
def w93 : W := w5 &&& ~~~w87
def w94 : W := w87 ||| w6
def w95 : W := w87 &&& ~~~w6
def w96 : W := w4 ||| w5
def w97 : W := w4 &&& ~~~w5
def w98 : W := w4 &&& w6
def w99 : W := w6 &&& ~~~w4
def w100 : W := w15 ||| w1
def w101 : W := w2 &&& ~~~w50
def w102 : W := w3 &&& ~~~w71
def w103 : W := w88 &&& w5
def w104 : W := w5 &&& ~~~w88
def w105 : W := w88 ||| w6
def w106 : W := w88 &&& ~~~w6
def w107 : W := w4 &&& ~~~w0
def w108 : W := w0 &&& w5
def w109 : W := w5 &&& ~~~w0
def w110 : W := w16 ||| w1
def w111 : W := w1 &&& ~~~w108
def w112 : W := w2 &&& ~~~w51
def w113 : W := w3 &&& ~~~w72
def w114 : W := w92 ||| w4
def w115 : W := w4 &&& ~~~w108
def w116 : W := w108 ||| w6
def w117 : W := w108 &&& ~~~w6
def w118 : W := w0 ||| w5
def w119 : W := w0 &&& ~~~w5
def w120 : W := w17 ||| w1
def w121 : W := w2 &&& ~~~w52
def w122 : W := w3 &&& ~~~w73
def w123 : W := w93 ||| w4
def w124 : W := w109 ||| w6
def w125 : W := w109 &&& ~~~w6
def w126 : W := w0 &&& w6
def w127 : W := w0 ||| w6
def w128 : W := w0 &&& ~~~w6
def w129 : W := w18 &&& ~~~w1
def w130 : W := w53 &&& w2
def w131 : W := w74 &&& w3
def w132 : W := w94 &&& ~~~w4
def w133 : W := w116 &&& w5
def w134 : W := w19 ||| w1
def w135 : W := w1 &&& ~~~w128
def w136 : W := w2 &&& ~~~w54
def w137 : W := w3 &&& ~~~w75
def w138 : W := w95 ||| w4
def w139 : W := w4 &&& ~~~w128
def w140 : W := w5 &&& ~~~w117
def w141 : W := w6 &&& ~~~w0
def w142 : W := w55 &&& w1
def w143 : W := w142 ||| w0
def w144 : W := w1 &&& ~~~w56
def w145 : W := w0 &&& ~~~w144
def w146 : W := w30 &&& w1
def w147 : W := w3 &&& ~~~w20
def w148 : W := w20 ||| w4
def w149 : W := w20 &&& ~~~w4
def w150 : W := w2 &&& w5
def w151 : W := w5 &&& ~~~w2
def w152 : W := w2 ||| w6
def w153 : W := w2 &&& ~~~w6
def w154 : W := w1 ||| w2
def w155 : W := w1 &&& ~~~w2
def w156 : W := w30 &&& ~~~w1
def w157 : W := w3 &&& ~~~w21
def w158 : W := w21 ||| w4
def w159 : W := w21 &&& ~~~w4
def w160 : W := w76 &&& w1
def w161 : W := w160 ||| w0
def w162 : W := w1 &&& ~~~w77
def w163 : W := w0 &&& ~~~w162
def w164 : W := w2 &&& ~~~w22
def w165 : W := w22 ||| w4
def w166 : W := w22 &&& ~~~w4
def w167 : W := w3 &&& w5
def w168 : W := w5 &&& ~~~w3
def w169 : W := w3 ||| w6
def w170 : W := w3 &&& ~~~w6
def w171 : W := w1 ||| w3
def w172 : W := w1 &&& ~~~w3
def w173 : W := w2 &&& ~~~w23
def w174 : W := w23 ||| w4
def w175 : W := w23 &&& ~~~w4
def w176 : W := w1 &&& w4
def w177 : W := w24 &&& w2
def w178 : W := w24 &&& w3
def w179 : W := w1 &&& ~~~w107
def w180 : W := w179 ||| w0
def w181 : W := w1 &&& ~~~w86
def w182 : W := w0 &&& ~~~w181
def w183 : W := w2 &&& ~~~w25
def w184 : W := w3 &&& ~~~w25
def w185 : W := w4 &&& ~~~w1
def w186 : W := w1 &&& w5
def w187 : W := w5 &&& ~~~w1
def w188 : W := w1 ||| w6
def w189 : W := w1 &&& ~~~w6
def w190 : W := w30 ||| w0
def w191 : W := w0 &&& ~~~w30
def w192 : W := w30 ||| w1
def w193 : W := w1 &&& ~~~w30
def w194 : W := w30 &&& w4
def w195 : W := w30 ||| w4
def w196 : W := w30 &&& ~~~w4
def w197 : W := w4 &&& ~~~w30
def w198 : W := w30 &&& w5
def w199 : W := w30 ||| w5
def w200 : W := w30 &&& ~~~w5
def w201 : W := w5 &&& ~~~w30
def w202 : W := w30 &&& w6
def w203 : W := w30 ||| w6
def w204 : W := w30 &&& ~~~w6
def w205 : W := w6 &&& ~~~w30
def w206 : W := w4 &&& w5
def w207 : W := w5 &&& ~~~w4
def w208 : W := w4 ||| w6
def w209 : W := w4 &&& ~~~w6
def w210 : W := w5 &&& w6
def w211 : W := w5 ||| w6
def w212 : W := w5 &&& ~~~w6
def w213 : W := w6 &&& ~~~w5
def w214 : W := w7 &&& ~~~w0
def w215 : W := w2 &&& w4
def w216 : W := w2 ||| w4
def w217 : W := w2 &&& ~~~w4
def w218 : W := w4 &&& ~~~w2
def w219 : W := w2 ||| w5
def w220 : W := w2 &&& ~~~w5
def w221 : W := w2 &&& w6
def w222 : W := w6 &&& ~~~w2
def w223 : W := w3 &&& w4
def w224 : W := w3 ||| w4
def w225 : W := w3 &&& ~~~w4
def w226 : W := w4 &&& ~~~w3
def w227 : W := w3 ||| w5
def w228 : W := w3 &&& ~~~w5
def w229 : W := w3 &&& w6
def w230 : W := w6 &&& ~~~w3
def w231 : W := w2 ||| w3
def w232 : W := w55 &&& ~~~w3
def w233 : W := w232 ||| w0
def w234 : W := w56 ||| w3
def w235 : W := w234 &&& w0
def w236 : W := w31 ||| w1
def w237 : W := w1 &&& ~~~w31
def w238 : W := w234 &&& ~~~w2
def w239 : W := w238 ||| w0
def w240 : W := w232 ||| w2
def w241 : W := w240 &&& w0
def w242 : W := w32 ||| w1
def w243 : W := w1 &&& ~~~w32
def c1 := leaf 7 0 [w7, w0, w1, w2, w3, w4, w5, w6]
def c3 := leaf 6 0 [w1, w8, w2, w3, w4, w5, w6]
def c4 := leaf 6 0 [w8, w1, w2, w3, w4, w5, w6]
def c5 := leaf 6 0 [w9, w8, w2, w3, w4, w5, w6]
def c6 := leaf 6 0 [w9, w1, w2, w3, w4, w5, w6]
def c7 := leaf 6 0 [w10, w2, w1, w3, w4, w5, w6]
def c8 := leaf 6 0 [w11, w2, w1, w3, w4, w5, w6]
def c9 := leaf 6 0 [w12, w3, w1, w2, w4, w5, w6]
def c10 := leaf 6 0 [w13, w3, w1, w2, w4, w5, w6]
def c11 := leaf 6 0 [w14, w4, w1, w2, w3, w5, w6]
def c12 := leaf 6 0 [w15, w4, w1, w2, w3, w5, w6]
def c13 := leaf 6 0 [w16, w5, w1, w2, w3, w4, w6]
def c14 := leaf 6 0 [w17, w5, w1, w2, w3, w4, w6]
def c15 := leaf 6 0 [w18, w6, w1, w2, w3, w4, w5]
def c16 := leaf 6 0 [w19, w6, w1, w2, w3, w4, w5]
def c17 := leaf 6 0 [w20, w2, w8, w3, w4, w5, w6]
def c18 := leaf 6 0 [w21, w2, w8, w3, w4, w5, w6]
def c19 := leaf 6 0 [w22, w3, w8, w2, w4, w5, w6]
def c20 := leaf 6 0 [w23, w3, w8, w2, w4, w5, w6]
def c21 := leaf 6 0 [w24, w4, w8, w2, w3, w5, w6]
def c22 := leaf 6 0 [w25, w4, w8, w2, w3, w5, w6]
def c23 := leaf 6 0 [w26, w5, w8, w2, w3, w4, w6]
def c24 := leaf 6 0 [w27, w5, w8, w2, w3, w4, w6]
def c25 := leaf 6 0 [w28, w6, w8, w2, w3, w4, w5]
def c26 := leaf 6 0 [w29, w6, w8, w2, w3, w4, w5]
def c27 := leaf 6 1 [w30, w8, w1, w4, w5, w6]
def c28 := leaf 6 0 [w30, w2, w8, w1, w4, w5, w6]
def c29 := leaf 6 0 [w30, w3, w8, w1, w4, w5, w6]
def c30 := leaf 6 0 [w31, w2, w8, w1, w4, w5, w6]
def c31 := leaf 6 0 [w32, w3, w8, w1, w4, w5, w6]
def c2 := node 6 1 [w8, w1, w2, w3, w4, w5, w6] [c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31]
def c32 := leaf 7 0 [w8, w0, w1, w2, w3, w4, w5, w6]
def c34 := leaf 6 0 [w8, w9, w2, w3, w4, w5, w6]
def c35 := leaf 6 0 [w1, w9, w2, w3, w4, w5, w6]
def c36 := leaf 6 0 [w33, w2, w1, w3, w4, w5, w6]
def c37 := leaf 6 0 [w34, w2, w1, w3, w4, w5, w6]
def c38 := leaf 6 0 [w35, w3, w1, w2, w4, w5, w6]
def c39 := leaf 6 0 [w36, w3, w1, w2, w4, w5, w6]
def c40 := leaf 6 0 [w37, w4, w1, w2, w3, w5, w6]
def c41 := leaf 6 0 [w38, w4, w1, w2, w3, w5, w6]
def c42 := leaf 6 0 [w39, w5, w1, w2, w3, w4, w6]
def c43 := leaf 6 0 [w40, w5, w1, w2, w3, w4, w6]
def c44 := leaf 6 0 [w41, w6, w1, w2, w3, w4, w5]
def c45 := leaf 6 0 [w42, w6, w1, w2, w3, w4, w5]
def c46 := leaf 6 0 [w20, w2, w9, w3, w4, w5, w6]
def c47 := leaf 6 0 [w21, w2, w9, w3, w4, w5, w6]
def c48 := leaf 6 0 [w22, w3, w9, w2, w4, w5, w6]
def c49 := leaf 6 0 [w23, w3, w9, w2, w4, w5, w6]
def c50 := leaf 6 0 [w24, w4, w9, w2, w3, w5, w6]
def c51 := leaf 6 0 [w25, w4, w9, w2, w3, w5, w6]
def c52 := leaf 6 1 [w30, w9, w1, w4, w5, w6]
def c53 := leaf 6 0 [w30, w2, w9, w1, w4, w5, w6]
def c54 := leaf 6 0 [w30, w3, w9, w1, w4, w5, w6]
def c55 := leaf 6 0 [w31, w2, w9, w1, w4, w5, w6]
def c56 := leaf 6 0 [w32, w3, w9, w1, w4, w5, w6]
def c33 := node 6 1 [w9, w1, w2, w3, w4, w5, w6] [c34, c4, c6, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56]
def c57 := leaf 7 0 [w9, w0, w1, w2, w3, w4, w5, w6]
def c58 := leaf 7 0 [w43, w0, w1, w2, w3, w4, w5, w6]
def c60 := leaf 6 0 [w44, w2, w1, w3, w4, w5, w6]
def c61 := leaf 6 0 [w2, w44, w1, w3, w4, w5, w6]
def c62 := leaf 6 0 [w45, w44, w1, w3, w4, w5, w6]
def c63 := leaf 6 0 [w45, w2, w1, w3, w4, w5, w6]
def c64 := leaf 6 0 [w46, w1, w2, w3, w4, w5, w6]
def c65 := leaf 6 0 [w33, w1, w2, w3, w4, w5, w6]
def c66 := leaf 6 0 [w47, w3, w2, w1, w4, w5, w6]
def c67 := leaf 6 0 [w48, w3, w2, w1, w4, w5, w6]
def c68 := leaf 6 0 [w49, w4, w2, w1, w3, w5, w6]
def c69 := leaf 6 0 [w50, w4, w2, w1, w3, w5, w6]
def c70 := leaf 6 0 [w51, w5, w2, w1, w3, w4, w6]
def c71 := leaf 6 0 [w52, w5, w2, w1, w3, w4, w6]
def c72 := leaf 6 0 [w53, w6, w2, w1, w3, w4, w5]
def c73 := leaf 6 0 [w54, w6, w2, w1, w3, w4, w5]
def c74 := leaf 6 0 [w20, w2, w44, w3, w4, w5, w6]
def c75 := leaf 6 0 [w21, w2, w44, w3, w4, w5, w6]
def c76 := leaf 6 1 [w30, w44, w1, w4, w5, w6]
def c77 := leaf 6 0 [w30, w2, w44, w1, w4, w5, w6]
def c78 := leaf 6 0 [w30, w3, w44, w1, w4, w5, w6]
def c79 := leaf 6 0 [w31, w2, w44, w1, w4, w5, w6]
def c80 := leaf 6 0 [w32, w3, w44, w1, w4, w5, w6]
def c81 := leaf 6 0 [w22, w3, w44, w2, w4, w5, w6]
def c82 := leaf 6 0 [w23, w3, w44, w2, w4, w5, w6]
def c83 := leaf 6 0 [w24, w4, w44, w2, w3, w5, w6]
def c84 := leaf 6 0 [w25, w4, w44, w2, w3, w5, w6]
def c59 := node 6 1 [w44, w2, w1, w3, w4, w5, w6] [c60, c61, c62, c63, c64, c65, c66, c67, c68, c69, c70, c71, c72, c73, c74, c75, c76, c77, c78, c79, c80, c81, c82, c83, c84]
def c85 := leaf 7 0 [w44, w0, w2, w1, w3, w4, w5, w6]
def c86 := leaf 7 0 [w55, w0, w2, w1, w3, w4, w5, w6]
def c87 := leaf 7 0 [w56, w0, w2, w1, w3, w4, w5, w6]
def c89 := leaf 6 0 [w2, w45, w1, w3, w4, w5, w6]
def c90 := leaf 6 0 [w44, w45, w1, w3, w4, w5, w6]
def c91 := leaf 6 0 [w57, w1, w2, w3, w4, w5, w6]
def c92 := leaf 6 0 [w11, w1, w2, w3, w4, w5, w6]
def c93 := leaf 6 0 [w58, w3, w2, w1, w4, w5, w6]
def c94 := leaf 6 0 [w59, w3, w2, w1, w4, w5, w6]
def c95 := leaf 6 0 [w60, w4, w2, w1, w3, w5, w6]
def c96 := leaf 6 0 [w61, w4, w2, w1, w3, w5, w6]
def c97 := leaf 6 0 [w62, w5, w2, w1, w3, w4, w6]
def c98 := leaf 6 0 [w63, w5, w2, w1, w3, w4, w6]
def c99 := leaf 6 0 [w64, w6, w2, w1, w3, w4, w5]
def c100 := leaf 6 0 [w65, w6, w2, w1, w3, w4, w5]
def c101 := leaf 6 0 [w20, w2, w45, w3, w4, w5, w6]
def c102 := leaf 6 0 [w21, w2, w45, w3, w4, w5, w6]
def c103 := leaf 6 1 [w30, w45, w1, w4, w5, w6]
def c104 := leaf 6 0 [w30, w2, w45, w1, w4, w5, w6]
def c105 := leaf 6 0 [w30, w3, w45, w1, w4, w5, w6]
def c106 := leaf 6 0 [w31, w2, w45, w1, w4, w5, w6]
def c107 := leaf 6 0 [w32, w3, w45, w1, w4, w5, w6]
def c108 := leaf 6 0 [w22, w3, w45, w2, w4, w5, w6]
def c109 := leaf 6 0 [w23, w3, w45, w2, w4, w5, w6]
def c110 := leaf 6 0 [w24, w4, w45, w2, w3, w5, w6]
def c111 := leaf 6 0 [w25, w4, w45, w2, w3, w5, w6]
def c88 := node 6 1 [w45, w2, w1, w3, w4, w5, w6] [c63, c89, c90, c60, c91, c92, c93, c94, c95, c96, c97, c98, c99, c100, c101, c102, c103, c104, c105, c106, c107, c108, c109, c110, c111]
def c112 := leaf 7 0 [w45, w0, w2, w1, w3, w4, w5, w6]
def c114 := leaf 6 0 [w66, w3, w1, w2, w4, w5, w6]
def c115 := leaf 6 0 [w3, w66, w1, w2, w4, w5, w6]
def c116 := leaf 6 0 [w67, w66, w1, w2, w4, w5, w6]
def c117 := leaf 6 0 [w67, w3, w1, w2, w4, w5, w6]
def c118 := leaf 6 0 [w68, w1, w3, w2, w4, w5, w6]
def c119 := leaf 6 0 [w35, w1, w3, w2, w4, w5, w6]
def c120 := leaf 6 0 [w47, w2, w3, w1, w4, w5, w6]
def c121 := leaf 6 0 [w69, w2, w3, w1, w4, w5, w6]
def c122 := leaf 6 0 [w70, w4, w3, w1, w2, w5, w6]
def c123 := leaf 6 0 [w71, w4, w3, w1, w2, w5, w6]
def c124 := leaf 6 0 [w72, w5, w3, w1, w2, w4, w6]
def c125 := leaf 6 0 [w73, w5, w3, w1, w2, w4, w6]
def c126 := leaf 6 0 [w74, w6, w3, w1, w2, w4, w5]
def c127 := leaf 6 0 [w75, w6, w3, w1, w2, w4, w5]
def c128 := leaf 6 0 [w22, w3, w66, w2, w4, w5, w6]
def c129 := leaf 6 0 [w23, w3, w66, w2, w4, w5, w6]
def c130 := leaf 6 1 [w30, w66, w1, w4, w5, w6]
def c131 := leaf 6 0 [w30, w3, w66, w1, w4, w5, w6]
def c132 := leaf 6 0 [w30, w2, w66, w1, w4, w5, w6]
def c133 := leaf 6 0 [w32, w3, w66, w1, w4, w5, w6]
def c134 := leaf 6 0 [w31, w2, w66, w1, w4, w5, w6]
def c135 := leaf 6 0 [w20, w2, w66, w3, w4, w5, w6]
def c136 := leaf 6 0 [w21, w2, w66, w3, w4, w5, w6]
def c137 := leaf 6 0 [w24, w4, w66, w3, w2, w5, w6]
def c138 := leaf 6 0 [w25, w4, w66, w3, w2, w5, w6]
def c113 := node 6 1 [w66, w3, w1, w2, w4, w5, w6] [c114, c115, c116, c117, c118, c119, c120, c121, c122, c123, c124, c125, c126, c127, c128, c129, c130, c131, c132, c133, c134, c135, c136, c137, c138]
def c139 := leaf 7 0 [w66, w0, w3, w1, w2, w4, w5, w6]
def c140 := leaf 7 0 [w76, w0, w3, w1, w2, w4, w5, w6]
def c141 := leaf 7 0 [w77, w0, w3, w1, w2, w4, w5, w6]
def c143 := leaf 6 0 [w3, w67, w1, w2, w4, w5, w6]
def c144 := leaf 6 0 [w66, w67, w1, w2, w4, w5, w6]
def c145 := leaf 6 0 [w78, w1, w3, w2, w4, w5, w6]
def c146 := leaf 6 0 [w13, w1, w3, w2, w4, w5, w6]
def c147 := leaf 6 0 [w58, w2, w3, w1, w4, w5, w6]
def c148 := leaf 6 0 [w79, w2, w3, w1, w4, w5, w6]
def c149 := leaf 6 0 [w80, w4, w3, w1, w2, w5, w6]
def c150 := leaf 6 0 [w81, w4, w3, w1, w2, w5, w6]
def c151 := leaf 6 0 [w82, w5, w3, w1, w2, w4, w6]
def c152 := leaf 6 0 [w83, w5, w3, w1, w2, w4, w6]
def c153 := leaf 6 0 [w84, w6, w3, w1, w2, w4, w5]
def c154 := leaf 6 0 [w85, w6, w3, w1, w2, w4, w5]
def c155 := leaf 6 0 [w22, w3, w67, w2, w4, w5, w6]
def c156 := leaf 6 0 [w23, w3, w67, w2, w4, w5, w6]
def c157 := leaf 6 1 [w30, w67, w1, w4, w5, w6]
def c158 := leaf 6 0 [w30, w3, w67, w1, w4, w5, w6]
def c159 := leaf 6 0 [w30, w2, w67, w1, w4, w5, w6]
def c160 := leaf 6 0 [w32, w3, w67, w1, w4, w5, w6]
def c161 := leaf 6 0 [w31, w2, w67, w1, w4, w5, w6]
def c162 := leaf 6 0 [w20, w2, w67, w3, w4, w5, w6]
def c163 := leaf 6 0 [w21, w2, w67, w3, w4, w5, w6]
def c164 := leaf 6 0 [w24, w4, w67, w3, w2, w5, w6]
def c165 := leaf 6 0 [w25, w4, w67, w3, w2, w5, w6]
def c142 := node 6 1 [w67, w3, w1, w2, w4, w5, w6] [c117, c143, c144, c114, c145, c146, c147, c148, c149, c150, c151, c152, c153, c154, c155, c156, c157, c158, c159, c160, c161, c162, c163, c164, c165]
def c166 := leaf 7 0 [w67, w0, w3, w1, w2, w4, w5, w6]
def c167 := leaf 7 0 [w86, w0, w4, w1, w2, w3, w5, w6]
def c169 := leaf 6 0 [w4, w87, w1, w2, w3, w5, w6]
def c170 := leaf 6 0 [w87, w4, w1, w2, w3, w5, w6]
def c171 := leaf 6 0 [w88, w87, w1, w2, w3, w5, w6]
def c172 := leaf 6 0 [w88, w4, w1, w2, w3, w5, w6]
def c173 := leaf 6 0 [w14, w1, w4, w2, w3, w5, w6]
def c174 := leaf 6 0 [w89, w1, w4, w2, w3, w5, w6]
def c175 := leaf 6 0 [w90, w2, w4, w1, w3, w5, w6]
def c176 := leaf 6 0 [w61, w2, w4, w1, w3, w5, w6]
def c177 := leaf 6 0 [w91, w3, w4, w1, w2, w5, w6]
def c178 := leaf 6 0 [w81, w3, w4, w1, w2, w5, w6]
def c179 := leaf 6 0 [w92, w5, w4, w1, w2, w3, w6]
def c180 := leaf 6 0 [w93, w5, w4, w1, w2, w3, w6]
def c181 := leaf 6 0 [w94, w6, w4, w1, w2, w3, w5]
def c182 := leaf 6 0 [w95, w6, w4, w1, w2, w3, w5]
def c183 := leaf 6 0 [w24, w4, w87, w2, w3, w5, w6]
def c184 := leaf 6 0 [w25, w4, w87, w2, w3, w5, w6]
def c185 := leaf 6 0 [w96, w5, w87, w1, w2, w3, w6]
def c186 := leaf 6 0 [w97, w5, w87, w1, w2, w3, w6]
def c187 := leaf 6 0 [w98, w6, w87, w1, w2, w3, w5]
def c188 := leaf 6 0 [w99, w6, w87, w1, w2, w3, w5]
def c189 := leaf 6 0 [w20, w2, w87, w4, w3, w5, w6]
def c190 := leaf 6 0 [w21, w2, w87, w4, w3, w5, w6]
def c191 := leaf 6 0 [w22, w3, w87, w4, w2, w5, w6]
def c192 := leaf 6 0 [w23, w3, w87, w4, w2, w5, w6]
def c193 := leaf 6 1 [w30, w87, w4, w1, w5, w6]
def c194 := leaf 6 0 [w30, w2, w87, w4, w1, w5, w6]
def c195 := leaf 6 0 [w30, w3, w87, w4, w1, w5, w6]
def c196 := leaf 6 0 [w31, w2, w87, w4, w1, w5, w6]
def c197 := leaf 6 0 [w32, w3, w87, w4, w1, w5, w6]
def c168 := node 6 1 [w87, w4, w1, w2, w3, w5, w6] [c169, c170, c171, c172, c173, c174, c175, c176, c177, c178, c179, c180, c181, c182, c183, c184, c185, c186, c187, c188, c189, c190, c191, c192, c193, c194, c195, c196, c197]
def c198 := leaf 7 0 [w87, w0, w4, w1, w2, w3, w5, w6]
def c200 := leaf 6 0 [w87, w88, w1, w2, w3, w5, w6]
def c201 := leaf 6 0 [w4, w88, w1, w2, w3, w5, w6]
def c202 := leaf 6 0 [w100, w1, w4, w2, w3, w5, w6]
def c203 := leaf 6 0 [w38, w1, w4, w2, w3, w5, w6]
def c204 := leaf 6 0 [w50, w2, w4, w1, w3, w5, w6]
def c205 := leaf 6 0 [w101, w2, w4, w1, w3, w5, w6]
def c206 := leaf 6 0 [w71, w3, w4, w1, w2, w5, w6]
def c207 := leaf 6 0 [w102, w3, w4, w1, w2, w5, w6]
def c208 := leaf 6 0 [w103, w5, w4, w1, w2, w3, w6]
def c209 := leaf 6 0 [w104, w5, w4, w1, w2, w3, w6]
def c210 := leaf 6 0 [w105, w6, w4, w1, w2, w3, w5]
def c211 := leaf 6 0 [w106, w6, w4, w1, w2, w3, w5]
def c212 := leaf 6 0 [w24, w4, w88, w2, w3, w5, w6]
def c213 := leaf 6 0 [w25, w4, w88, w2, w3, w5, w6]
def c214 := leaf 6 0 [w20, w2, w88, w4, w3, w5, w6]
def c215 := leaf 6 0 [w21, w2, w88, w4, w3, w5, w6]
def c216 := leaf 6 0 [w22, w3, w88, w4, w2, w5, w6]
def c217 := leaf 6 0 [w23, w3, w88, w4, w2, w5, w6]
def c218 := leaf 6 1 [w30, w88, w4, w1, w5, w6]
def c219 := leaf 6 0 [w30, w2, w88, w4, w1, w5, w6]
def c220 := leaf 6 0 [w30, w3, w88, w4, w1, w5, w6]
def c221 := leaf 6 0 [w31, w2, w88, w4, w1, w5, w6]
def c222 := leaf 6 0 [w32, w3, w88, w4, w1, w5, w6]
def c199 := node 6 1 [w88, w4, w1, w2, w3, w5, w6] [c200, c170, c172, c201, c202, c203, c204, c205, c206, c207, c208, c209, c210, c211, c212, c213, c214, c215, c216, c217, c218, c219, c220, c221, c222]
def c223 := leaf 7 0 [w88, w0, w4, w1, w2, w3, w5, w6]
def c224 := leaf 7 0 [w107, w0, w4, w1, w2, w3, w5, w6]
def c226 := leaf 6 0 [w108, w5, w1, w2, w3, w4, w6]
def c227 := leaf 6 0 [w5, w108, w1, w2, w3, w4, w6]
def c228 := leaf 6 0 [w109, w108, w1, w2, w3, w4, w6]
def c229 := leaf 6 0 [w109, w5, w1, w2, w3, w4, w6]
def c230 := leaf 6 1 [w110, w5, w2, w3, w4, w6]
def c231 := leaf 6 0 [w110, w108, w5, w2, w3, w4, w6]
def c232 := leaf 6 0 [w110, w1, w5, w2, w3, w4, w6]
def c233 := leaf 6 0 [w39, w1, w5, w2, w3, w4, w6]
def c234 := leaf 6 0 [w111, w108, w5, w2, w3, w4, w6]
def c235 := leaf 6 0 [w51, w2, w5, w1, w3, w4, w6]
def c236 := leaf 6 0 [w112, w2, w5, w1, w3, w4, w6]
def c237 := leaf 6 0 [w72, w3, w5, w1, w2, w4, w6]
def c238 := leaf 6 0 [w113, w3, w5, w1, w2, w4, w6]
def c239 := leaf 6 1 [w114, w5, w1, w2, w3, w6]
def c240 := leaf 6 0 [w114, w108, w5, w1, w2, w3, w6]
def c241 := leaf 6 0 [w114, w4, w5, w1, w2, w3, w6]
def c242 := leaf 6 0 [w103, w4, w5, w1, w2, w3, w6]
def c243 := leaf 6 0 [w115, w108, w5, w1, w2, w3, w6]
def c244 := leaf 6 0 [w116, w6, w5, w1, w2, w3, w4]
def c245 := leaf 6 0 [w117, w6, w5, w1, w2, w3, w4]
def c246 := leaf 6 0 [w20, w2, w108, w5, w3, w4, w6]
def c247 := leaf 6 0 [w21, w2, w108, w5, w3, w4, w6]
def c248 := leaf 6 0 [w22, w3, w108, w5, w2, w4, w6]
def c249 := leaf 6 0 [w23, w3, w108, w5, w2, w4, w6]
def c250 := leaf 6 0 [w24, w4, w108, w5, w2, w3, w6]
def c251 := leaf 6 0 [w25, w4, w108, w5, w2, w3, w6]
def c252 := leaf 6 1 [w30, w108, w5, w1, w4, w6]
def c253 := leaf 6 0 [w30, w2, w108, w5, w1, w4, w6]
def c254 := leaf 6 0 [w30, w3, w108, w5, w1, w4, w6]
def c255 := leaf 6 0 [w31, w2, w108, w5, w1, w4, w6]
def c256 := leaf 6 0 [w32, w3, w108, w5, w1, w4, w6]
def c225 := node 6 1 [w108, w5, w1, w2, w3, w4, w6] [c226, c227, c228, c229, c230, c231, c232, c233, c234, c235, c236, c237, c238, c239, c240, c241, c242, c243, c244, c245, c246, c247, c248, c249, c250, c251, c252, c253, c254, c255, c256]
def c257 := leaf 7 0 [w108, w0, w5, w1, w2, w3, w4, w6]
def c258 := leaf 7 0 [w118, w0, w5, w1, w2, w3, w4, w6]
def c259 := leaf 7 0 [w119, w0, w5, w1, w2, w3, w4, w6]
def c261 := leaf 6 0 [w5, w109, w1, w2, w3, w4, w6]
def c262 := leaf 6 0 [w108, w109, w1, w2, w3, w4, w6]
def c263 := leaf 6 0 [w120, w1, w5, w2, w3, w4, w6]
def c264 := leaf 6 0 [w17, w1, w5, w2, w3, w4, w6]
def c265 := leaf 6 0 [w62, w2, w5, w1, w3, w4, w6]
def c266 := leaf 6 0 [w121, w2, w5, w1, w3, w4, w6]
def c267 := leaf 6 0 [w82, w3, w5, w1, w2, w4, w6]
def c268 := leaf 6 0 [w122, w3, w5, w1, w2, w4, w6]
def c269 := leaf 6 0 [w123, w4, w5, w1, w2, w3, w6]
def c270 := leaf 6 0 [w93, w4, w5, w1, w2, w3, w6]
def c271 := leaf 6 0 [w124, w6, w5, w1, w2, w3, w4]
def c272 := leaf 6 0 [w125, w6, w5, w1, w2, w3, w4]
def c273 := leaf 6 0 [w20, w2, w109, w5, w3, w4, w6]
def c274 := leaf 6 0 [w21, w2, w109, w5, w3, w4, w6]
def c275 := leaf 6 0 [w22, w3, w109, w5, w2, w4, w6]
def c276 := leaf 6 0 [w23, w3, w109, w5, w2, w4, w6]
def c277 := leaf 6 0 [w24, w4, w109, w5, w2, w3, w6]
def c278 := leaf 6 0 [w25, w4, w109, w5, w2, w3, w6]
def c279 := leaf 6 1 [w30, w109, w5, w1, w4, w6]
def c280 := leaf 6 0 [w30, w2, w109, w5, w1, w4, w6]
def c281 := leaf 6 0 [w30, w3, w109, w5, w1, w4, w6]
def c282 := leaf 6 0 [w31, w2, w109, w5, w1, w4, w6]
def c283 := leaf 6 0 [w32, w3, w109, w5, w1, w4, w6]
def c260 := node 6 1 [w109, w5, w1, w2, w3, w4, w6] [c229, c261, c262, c226, c263, c264, c265, c266, c267, c268, c269, c270, c271, c272, c273, c274, c275, c276, c277, c278, c279, c280, c281, c282, c283]
def c284 := leaf 7 0 [w109, w0, w5, w1, w2, w3, w4, w6]
def c285 := leaf 7 0 [w126, w0, w6, w1, w2, w3, w4, w5]
def c287 := leaf 6 0 [w6, w127, w1, w2, w3, w4, w5]
def c288 := leaf 6 0 [w127, w6, w1, w2, w3, w4, w5]
def c289 := leaf 6 0 [w128, w127, w1, w2, w3, w4, w5]
def c290 := leaf 6 0 [w128, w6, w1, w2, w3, w4, w5]
def c291 := leaf 6 0 [w18, w1, w6, w2, w3, w4, w5]
def c292 := leaf 6 0 [w129, w1, w6, w2, w3, w4, w5]
def c293 := leaf 6 0 [w130, w2, w6, w1, w3, w4, w5]
def c294 := leaf 6 0 [w65, w2, w6, w1, w3, w4, w5]
def c295 := leaf 6 0 [w131, w3, w6, w1, w2, w4, w5]
def c296 := leaf 6 0 [w85, w3, w6, w1, w2, w4, w5]
def c297 := leaf 6 0 [w94, w4, w6, w1, w2, w3, w5]
def c298 := leaf 6 0 [w132, w4, w6, w1, w2, w3, w5]
def c299 := leaf 6 0 [w133, w5, w6, w1, w2, w3, w4]
def c300 := leaf 6 0 [w125, w5, w6, w1, w2, w3, w4]
def c301 := leaf 6 0 [w20, w2, w127, w6, w3, w4, w5]
def c302 := leaf 6 0 [w21, w2, w127, w6, w3, w4, w5]
def c303 := leaf 6 0 [w22, w3, w127, w6, w2, w4, w5]
def c304 := leaf 6 0 [w23, w3, w127, w6, w2, w4, w5]
def c305 := leaf 6 0 [w24, w4, w127, w6, w2, w3, w5]
def c306 := leaf 6 0 [w25, w4, w127, w6, w2, w3, w5]
def c307 := leaf 6 1 [w30, w127, w6, w1, w4, w5]
def c308 := leaf 6 0 [w30, w2, w127, w6, w1, w4, w5]
def c309 := leaf 6 0 [w30, w3, w127, w6, w1, w4, w5]
def c310 := leaf 6 0 [w31, w2, w127, w6, w1, w4, w5]
def c311 := leaf 6 0 [w32, w3, w127, w6, w1, w4, w5]
def c286 := node 6 1 [w127, w6, w1, w2, w3, w4, w5] [c287, c288, c289, c290, c291, c292, c293, c294, c295, c296, c297, c298, c299, c300, c301, c302, c303, c304, c305, c306, c307, c308, c309, c310, c311]
def c312 := leaf 7 0 [w127, w0, w6, w1, w2, w3, w4, w5]
def c314 := leaf 6 0 [w127, w128, w1, w2, w3, w4, w5]
def c315 := leaf 6 0 [w6, w128, w1, w2, w3, w4, w5]
def c316 := leaf 6 1 [w134, w6, w2, w3, w4, w5]
def c317 := leaf 6 0 [w134, w128, w6, w2, w3, w4, w5]
def c318 := leaf 6 0 [w134, w1, w6, w2, w3, w4, w5]
def c319 := leaf 6 0 [w42, w1, w6, w2, w3, w4, w5]
def c320 := leaf 6 0 [w135, w128, w6, w2, w3, w4, w5]
def c321 := leaf 6 0 [w54, w2, w6, w1, w3, w4, w5]
def c322 := leaf 6 0 [w136, w2, w6, w1, w3, w4, w5]
def c323 := leaf 6 0 [w75, w3, w6, w1, w2, w4, w5]
def c324 := leaf 6 0 [w137, w3, w6, w1, w2, w4, w5]
def c325 := leaf 6 1 [w138, w6, w1, w2, w3, w5]
def c326 := leaf 6 0 [w138, w128, w6, w1, w2, w3, w5]
def c327 := leaf 6 0 [w138, w4, w6, w1, w2, w3, w5]
def c328 := leaf 6 0 [w106, w4, w6, w1, w2, w3, w5]
def c329 := leaf 6 0 [w139, w128, w6, w1, w2, w3, w5]
def c330 := leaf 6 0 [w117, w5, w6, w1, w2, w3, w4]
def c331 := leaf 6 0 [w140, w5, w6, w1, w2, w3, w4]
def c332 := leaf 6 0 [w20, w2, w128, w6, w3, w4, w5]
def c333 := leaf 6 0 [w21, w2, w128, w6, w3, w4, w5]
def c334 := leaf 6 0 [w22, w3, w128, w6, w2, w4, w5]
def c335 := leaf 6 0 [w23, w3, w128, w6, w2, w4, w5]
def c336 := leaf 6 0 [w24, w4, w128, w6, w2, w3, w5]
def c337 := leaf 6 0 [w25, w4, w128, w6, w2, w3, w5]
def c338 := leaf 6 1 [w30, w128, w6, w1, w4, w5]
def c339 := leaf 6 0 [w30, w2, w128, w6, w1, w4, w5]
def c340 := leaf 6 0 [w30, w3, w128, w6, w1, w4, w5]
def c341 := leaf 6 0 [w31, w2, w128, w6, w1, w4, w5]
def c342 := leaf 6 0 [w32, w3, w128, w6, w1, w4, w5]
def c313 := node 6 1 [w128, w6, w1, w2, w3, w4, w5] [c314, c288, c290, c315, c316, c317, c318, c319, c320, c321, c322, c323, c324, c325, c326, c327, c328, c329, c330, c331, c332, c333, c334, c335, c336, c337, c338, c339, c340, c341, c342]
def c343 := leaf 7 0 [w128, w0, w6, w1, w2, w3, w4, w5]
def c344 := leaf 7 0 [w141, w0, w6, w1, w2, w3, w4, w5]
def c346 := leaf 6 0 [w20, w2, w0, w3, w4, w5, w6]
def c347 := leaf 6 0 [w2, w20, w0, w3, w4, w5, w6]
def c348 := leaf 6 0 [w21, w20, w0, w3, w4, w5, w6]
def c349 := leaf 6 0 [w21, w2, w0, w3, w4, w5, w6]
def c350 := leaf 6 0 [w143, w20, w2, w3, w4, w5, w6]
def c351 := leaf 6 0 [w145, w20, w2, w3, w4, w5, w6]
def c352 := leaf 6 0 [w146, w3, w2, w0, w4, w5, w6]
def c353 := leaf 6 0 [w147, w3, w2, w0, w4, w5, w6]
def c354 := leaf 6 0 [w148, w4, w2, w0, w3, w5, w6]
def c355 := leaf 6 0 [w149, w4, w2, w0, w3, w5, w6]
def c356 := leaf 6 0 [w44, w2, w20, w3, w4, w5, w6]
def c357 := leaf 6 0 [w45, w2, w20, w3, w4, w5, w6]
def c358 := leaf 6 1 [w30, w20, w0, w4, w5, w6]
def c359 := leaf 6 0 [w30, w2, w20, w0, w4, w5, w6]
def c360 := leaf 6 0 [w30, w3, w20, w0, w4, w5, w6]
def c361 := leaf 6 0 [w31, w2, w20, w0, w4, w5, w6]
def c362 := leaf 6 0 [w32, w3, w20, w0, w4, w5, w6]
def c363 := leaf 6 0 [w150, w5, w20, w0, w3, w4, w6]
def c364 := leaf 6 0 [w151, w5, w20, w0, w3, w4, w6]
def c365 := leaf 6 0 [w152, w6, w20, w0, w3, w4, w5]
def c366 := leaf 6 0 [w153, w6, w20, w0, w3, w4, w5]
def c367 := leaf 6 0 [w66, w3, w20, w2, w4, w5, w6]
def c368 := leaf 6 0 [w67, w3, w20, w2, w4, w5, w6]
def c369 := leaf 6 0 [w87, w4, w20, w2, w3, w5, w6]
def c370 := leaf 6 0 [w88, w4, w20, w2, w3, w5, w6]
def c371 := leaf 6 0 [w108, w5, w20, w2, w3, w4, w6]
def c372 := leaf 6 0 [w109, w5, w20, w2, w3, w4, w6]
def c373 := leaf 6 0 [w127, w6, w20, w2, w3, w4, w5]
def c374 := leaf 6 0 [w128, w6, w20, w2, w3, w4, w5]
def c345 := node 6 1 [w20, w2, w0, w3, w4, w5, w6] [c346, c347, c348, c349, c350, c351, c352, c353, c354, c355, c356, c357, c358, c359, c360, c361, c362, c363, c364, c365, c366, c367, c368, c369, c370, c371, c372, c373, c374]
def c375 := leaf 7 0 [w20, w1, w2, w0, w3, w4, w5, w6]
def c376 := leaf 7 0 [w154, w1, w2, w0, w3, w4, w5, w6]
def c377 := leaf 7 0 [w155, w1, w2, w0, w3, w4, w5, w6]
def c379 := leaf 6 0 [w2, w21, w0, w3, w4, w5, w6]
def c380 := leaf 6 0 [w20, w21, w0, w3, w4, w5, w6]
def c381 := leaf 6 0 [w33, w21, w2, w3, w4, w5, w6]
def c382 := leaf 6 0 [w11, w21, w2, w3, w4, w5, w6]
def c383 := leaf 6 0 [w156, w3, w2, w0, w4, w5, w6]
def c384 := leaf 6 0 [w157, w3, w2, w0, w4, w5, w6]
def c385 := leaf 6 0 [w158, w4, w2, w0, w3, w5, w6]
def c386 := leaf 6 0 [w159, w4, w2, w0, w3, w5, w6]
def c387 := leaf 6 0 [w44, w2, w21, w3, w4, w5, w6]
def c388 := leaf 6 0 [w45, w2, w21, w3, w4, w5, w6]
def c389 := leaf 6 1 [w30, w21, w0, w4, w5, w6]
def c390 := leaf 6 0 [w30, w2, w21, w0, w4, w5, w6]
def c391 := leaf 6 0 [w30, w3, w21, w0, w4, w5, w6]
def c392 := leaf 6 0 [w31, w2, w21, w0, w4, w5, w6]
def c393 := leaf 6 0 [w32, w3, w21, w0, w4, w5, w6]
def c394 := leaf 6 0 [w66, w3, w21, w2, w4, w5, w6]
def c395 := leaf 6 0 [w67, w3, w21, w2, w4, w5, w6]
def c396 := leaf 6 0 [w87, w4, w21, w2, w3, w5, w6]
def c397 := leaf 6 0 [w88, w4, w21, w2, w3, w5, w6]
def c398 := leaf 6 0 [w108, w5, w21, w2, w3, w4, w6]
def c399 := leaf 6 0 [w109, w5, w21, w2, w3, w4, w6]
def c400 := leaf 6 0 [w127, w6, w21, w2, w3, w4, w5]
def c401 := leaf 6 0 [w128, w6, w21, w2, w3, w4, w5]
def c378 := node 6 1 [w21, w2, w0, w3, w4, w5, w6] [c349, c379, c380, c346, c381, c382, c383, c384, c385, c386, c387, c388, c389, c390, c391, c392, c393, c394, c395, c396, c397, c398, c399, c400, c401]
def c402 := leaf 7 0 [w21, w1, w2, w0, w3, w4, w5, w6]
def c404 := leaf 6 0 [w22, w3, w0, w2, w4, w5, w6]
def c405 := leaf 6 0 [w3, w22, w0, w2, w4, w5, w6]
def c406 := leaf 6 0 [w23, w22, w0, w2, w4, w5, w6]
def c407 := leaf 6 0 [w23, w3, w0, w2, w4, w5, w6]
def c408 := leaf 6 0 [w161, w22, w3, w2, w4, w5, w6]
def c409 := leaf 6 0 [w163, w22, w3, w2, w4, w5, w6]
def c410 := leaf 6 0 [w146, w2, w3, w0, w4, w5, w6]
def c411 := leaf 6 0 [w164, w2, w3, w0, w4, w5, w6]
def c412 := leaf 6 0 [w165, w4, w3, w0, w2, w5, w6]
def c413 := leaf 6 0 [w166, w4, w3, w0, w2, w5, w6]
def c414 := leaf 6 0 [w66, w3, w22, w2, w4, w5, w6]
def c415 := leaf 6 0 [w67, w3, w22, w2, w4, w5, w6]
def c416 := leaf 6 1 [w30, w22, w0, w4, w5, w6]
def c417 := leaf 6 0 [w30, w3, w22, w0, w4, w5, w6]
def c418 := leaf 6 0 [w30, w2, w22, w0, w4, w5, w6]
def c419 := leaf 6 0 [w32, w3, w22, w0, w4, w5, w6]
def c420 := leaf 6 0 [w31, w2, w22, w0, w4, w5, w6]
def c421 := leaf 6 0 [w167, w5, w22, w0, w2, w4, w6]
def c422 := leaf 6 0 [w168, w5, w22, w0, w2, w4, w6]
def c423 := leaf 6 0 [w169, w6, w22, w0, w2, w4, w5]
def c424 := leaf 6 0 [w170, w6, w22, w0, w2, w4, w5]
def c425 := leaf 6 0 [w44, w2, w22, w3, w4, w5, w6]
def c426 := leaf 6 0 [w45, w2, w22, w3, w4, w5, w6]
def c427 := leaf 6 0 [w87, w4, w22, w3, w2, w5, w6]
def c428 := leaf 6 0 [w88, w4, w22, w3, w2, w5, w6]
def c429 := leaf 6 0 [w108, w5, w22, w3, w2, w4, w6]
def c430 := leaf 6 0 [w109, w5, w22, w3, w2, w4, w6]
def c431 := leaf 6 0 [w127, w6, w22, w3, w2, w4, w5]
def c432 := leaf 6 0 [w128, w6, w22, w3, w2, w4, w5]
def c403 := node 6 1 [w22, w3, w0, w2, w4, w5, w6] [c404, c405, c406, c407, c408, c409, c410, c411, c412, c413, c414, c415, c416, c417, c418, c419, c420, c421, c422, c423, c424, c425, c426, c427, c428, c429, c430, c431, c432]
def c433 := leaf 7 0 [w22, w1, w3, w0, w2, w4, w5, w6]
def c434 := leaf 7 0 [w171, w1, w3, w0, w2, w4, w5, w6]
def c435 := leaf 7 0 [w172, w1, w3, w0, w2, w4, w5, w6]
def c437 := leaf 6 0 [w3, w23, w0, w2, w4, w5, w6]
def c438 := leaf 6 0 [w22, w23, w0, w2, w4, w5, w6]
def c439 := leaf 6 0 [w35, w23, w3, w2, w4, w5, w6]
def c440 := leaf 6 0 [w13, w23, w3, w2, w4, w5, w6]
def c441 := leaf 6 0 [w156, w2, w3, w0, w4, w5, w6]
def c442 := leaf 6 0 [w173, w2, w3, w0, w4, w5, w6]
def c443 := leaf 6 0 [w174, w4, w3, w0, w2, w5, w6]
def c444 := leaf 6 0 [w175, w4, w3, w0, w2, w5, w6]
def c445 := leaf 6 0 [w66, w3, w23, w2, w4, w5, w6]
def c446 := leaf 6 0 [w67, w3, w23, w2, w4, w5, w6]
def c447 := leaf 6 1 [w30, w23, w0, w4, w5, w6]
def c448 := leaf 6 0 [w30, w3, w23, w0, w4, w5, w6]
def c449 := leaf 6 0 [w30, w2, w23, w0, w4, w5, w6]
def c450 := leaf 6 0 [w32, w3, w23, w0, w4, w5, w6]
def c451 := leaf 6 0 [w31, w2, w23, w0, w4, w5, w6]
def c452 := leaf 6 0 [w44, w2, w23, w3, w4, w5, w6]
def c453 := leaf 6 0 [w45, w2, w23, w3, w4, w5, w6]
def c454 := leaf 6 0 [w87, w4, w23, w3, w2, w5, w6]
def c455 := leaf 6 0 [w88, w4, w23, w3, w2, w5, w6]
def c456 := leaf 6 0 [w108, w5, w23, w3, w2, w4, w6]
def c457 := leaf 6 0 [w109, w5, w23, w3, w2, w4, w6]
def c458 := leaf 6 0 [w127, w6, w23, w3, w2, w4, w5]
def c459 := leaf 6 0 [w128, w6, w23, w3, w2, w4, w5]
def c436 := node 6 1 [w23, w3, w0, w2, w4, w5, w6] [c407, c437, c438, c404, c439, c440, c441, c442, c443, c444, c445, c446, c447, c448, c449, c450, c451, c452, c453, c454, c455, c456, c457, c458, c459]
def c460 := leaf 7 0 [w23, w1, w3, w0, w2, w4, w5, w6]
def c461 := leaf 7 0 [w176, w1, w4, w0, w2, w3, w5, w6]
def c463 := leaf 6 0 [w4, w24, w0, w2, w3, w5, w6]
def c464 := leaf 6 0 [w24, w4, w0, w2, w3, w5, w6]
def c465 := leaf 6 0 [w25, w24, w0, w2, w3, w5, w6]
def c466 := leaf 6 0 [w25, w4, w0, w2, w3, w5, w6]
def c467 := leaf 6 0 [w14, w24, w4, w2, w3, w5, w6]
def c468 := leaf 6 0 [w38, w24, w4, w2, w3, w5, w6]
def c469 := leaf 6 0 [w177, w2, w4, w0, w3, w5, w6]
def c470 := leaf 6 0 [w159, w2, w4, w0, w3, w5, w6]
def c471 := leaf 6 0 [w178, w3, w4, w0, w2, w5, w6]
def c472 := leaf 6 0 [w175, w3, w4, w0, w2, w5, w6]
def c473 := leaf 6 0 [w87, w4, w24, w2, w3, w5, w6]
def c474 := leaf 6 0 [w88, w4, w24, w2, w3, w5, w6]
def c475 := leaf 6 0 [w96, w5, w24, w0, w2, w3, w6]
def c476 := leaf 6 0 [w97, w5, w24, w0, w2, w3, w6]
def c477 := leaf 6 0 [w98, w6, w24, w0, w2, w3, w5]
def c478 := leaf 6 0 [w99, w6, w24, w0, w2, w3, w5]
def c479 := leaf 6 0 [w44, w2, w24, w4, w3, w5, w6]
def c480 := leaf 6 0 [w45, w2, w24, w4, w3, w5, w6]
def c481 := leaf 6 0 [w66, w3, w24, w4, w2, w5, w6]
def c482 := leaf 6 0 [w67, w3, w24, w4, w2, w5, w6]
def c483 := leaf 6 0 [w108, w5, w24, w4, w2, w3, w6]
def c484 := leaf 6 0 [w109, w5, w24, w4, w2, w3, w6]
def c485 := leaf 6 0 [w127, w6, w24, w4, w2, w3, w5]
def c486 := leaf 6 0 [w128, w6, w24, w4, w2, w3, w5]
def c487 := leaf 6 1 [w30, w24, w4, w0, w5, w6]
def c488 := leaf 6 0 [w30, w2, w24, w4, w0, w5, w6]
def c489 := leaf 6 0 [w30, w3, w24, w4, w0, w5, w6]
def c490 := leaf 6 0 [w31, w2, w24, w4, w0, w5, w6]
def c491 := leaf 6 0 [w32, w3, w24, w4, w0, w5, w6]
def c462 := node 6 1 [w24, w4, w0, w2, w3, w5, w6] [c463, c464, c465, c466, c467, c468, c469, c470, c471, c472, c473, c474, c475, c476, c477, c478, c479, c480, c481, c482, c483, c484, c485, c486, c487, c488, c489, c490, c491]
def c492 := leaf 7 0 [w24, w1, w4, w0, w2, w3, w5, w6]
def c494 := leaf 6 0 [w24, w25, w0, w2, w3, w5, w6]
def c495 := leaf 6 0 [w4, w25, w0, w2, w3, w5, w6]
def c496 := leaf 6 0 [w180, w25, w4, w2, w3, w5, w6]
def c497 := leaf 6 0 [w182, w25, w4, w2, w3, w5, w6]
def c498 := leaf 6 0 [w149, w2, w4, w0, w3, w5, w6]
def c499 := leaf 6 0 [w183, w2, w4, w0, w3, w5, w6]
def c500 := leaf 6 0 [w166, w3, w4, w0, w2, w5, w6]
def c501 := leaf 6 0 [w184, w3, w4, w0, w2, w5, w6]
def c502 := leaf 6 0 [w87, w4, w25, w2, w3, w5, w6]
def c503 := leaf 6 0 [w88, w4, w25, w2, w3, w5, w6]
def c504 := leaf 6 0 [w44, w2, w25, w4, w3, w5, w6]
def c505 := leaf 6 0 [w45, w2, w25, w4, w3, w5, w6]
def c506 := leaf 6 0 [w66, w3, w25, w4, w2, w5, w6]
def c507 := leaf 6 0 [w67, w3, w25, w4, w2, w5, w6]
def c508 := leaf 6 0 [w108, w5, w25, w4, w2, w3, w6]
def c509 := leaf 6 0 [w109, w5, w25, w4, w2, w3, w6]
def c510 := leaf 6 0 [w127, w6, w25, w4, w2, w3, w5]
def c511 := leaf 6 0 [w128, w6, w25, w4, w2, w3, w5]
def c512 := leaf 6 1 [w30, w25, w4, w0, w5, w6]
def c513 := leaf 6 0 [w30, w2, w25, w4, w0, w5, w6]
def c514 := leaf 6 0 [w30, w3, w25, w4, w0, w5, w6]
def c515 := leaf 6 0 [w31, w2, w25, w4, w0, w5, w6]
def c516 := leaf 6 0 [w32, w3, w25, w4, w0, w5, w6]
def c493 := node 6 1 [w25, w4, w0, w2, w3, w5, w6] [c494, c464, c466, c495, c496, c497, c498, c499, c500, c501, c502, c503, c504, c505, c506, c507, c508, c509, c510, c511, c512, c513, c514, c515, c516]
def c517 := leaf 7 0 [w25, w1, w4, w0, w2, w3, w5, w6]
def c518 := leaf 7 0 [w185, w1, w4, w0, w2, w3, w5, w6]
def c519 := leaf 7 0 [w186, w1, w5, w0, w2, w3, w4, w6]
def c520 := leaf 7 0 [w26, w1, w5, w0, w2, w3, w4, w6]
def c521 := leaf 7 0 [w27, w1, w5, w0, w2, w3, w4, w6]
def c522 := leaf 7 0 [w187, w1, w5, w0, w2, w3, w4, w6]
def c523 := leaf 7 0 [w28, w1, w6, w0, w2, w3, w4, w5]
def c524 := leaf 7 0 [w188, w1, w6, w0, w2, w3, w4, w5]
def c525 := leaf 7 0 [w189, w1, w6, w0, w2, w3, w4, w5]
def c526 := leaf 7 0 [w29, w1, w6, w0, w2, w3, w4, w5]
def c528 := leaf 6 1 [w47, w30, w1, w4, w5, w6]
def c529 := leaf 6 0 [w47, w30, w0, w1, w4, w5, w6]
def c530 := leaf 6 0 [w190, w30, w0, w1, w4, w5, w6]
def c531 := leaf 6 1 [w58, w30, w1, w4, w5, w6]
def c532 := leaf 6 0 [w58, w30, w0, w1, w4, w5, w6]
def c533 := leaf 6 0 [w191, w30, w0, w1, w4, w5, w6]
def c534 := leaf 6 1 [w146, w30, w0, w4, w5, w6]
def c535 := leaf 6 0 [w146, w30, w1, w0, w4, w5, w6]
def c536 := leaf 6 0 [w192, w30, w1, w0, w4, w5, w6]
def c537 := leaf 6 1 [w156, w30, w0, w4, w5, w6]
def c538 := leaf 6 0 [w156, w30, w1, w0, w4, w5, w6]
def c539 := leaf 6 0 [w193, w30, w1, w0, w4, w5, w6]
def c540 := leaf 6 0 [w194, w30, w4, w0, w1, w5, w6]
def c541 := leaf 6 0 [w195, w30, w4, w0, w1, w5, w6]
def c542 := leaf 6 0 [w196, w30, w4, w0, w1, w5, w6]
def c543 := leaf 6 0 [w197, w30, w4, w0, w1, w5, w6]
def c544 := leaf 6 0 [w198, w30, w5, w0, w1, w4, w6]
def c545 := leaf 6 0 [w199, w30, w5, w0, w1, w4, w6]
def c546 := leaf 6 0 [w200, w30, w5, w0, w1, w4, w6]
def c547 := leaf 6 0 [w201, w30, w5, w0, w1, w4, w6]
def c548 := leaf 6 0 [w202, w30, w6, w0, w1, w4, w5]
def c549 := leaf 6 0 [w203, w30, w6, w0, w1, w4, w5]
def c550 := leaf 6 0 [w204, w30, w6, w0, w1, w4, w5]
def c551 := leaf 6 0 [w205, w30, w6, w0, w1, w4, w5]
def c552 := leaf 6 0 [w7, w0, w1, w30, w4, w5, w6]
def c553 := leaf 6 1 [w8, w1, w30, w4, w5, w6]
def c554 := leaf 6 0 [w8, w0, w1, w30, w4, w5, w6]
def c555 := leaf 6 1 [w9, w1, w30, w4, w5, w6]
def c556 := leaf 6 0 [w9, w0, w1, w30, w4, w5, w6]
def c557 := leaf 6 0 [w43, w0, w1, w30, w4, w5, w6]
def c558 := leaf 6 0 [w86, w0, w4, w30, w1, w5, w6]
def c559 := leaf 6 1 [w87, w4, w30, w1, w5, w6]
def c560 := leaf 6 0 [w87, w0, w4, w30, w1, w5, w6]
def c561 := leaf 6 1 [w88, w4, w30, w1, w5, w6]
def c562 := leaf 6 0 [w88, w0, w4, w30, w1, w5, w6]
def c563 := leaf 6 0 [w107, w0, w4, w30, w1, w5, w6]
def c564 := leaf 6 1 [w108, w5, w30, w1, w4, w6]
def c565 := leaf 6 0 [w108, w0, w5, w30, w1, w4, w6]
def c566 := leaf 6 0 [w118, w0, w5, w30, w1, w4, w6]
def c567 := leaf 6 0 [w119, w0, w5, w30, w1, w4, w6]
def c568 := leaf 6 1 [w109, w5, w30, w1, w4, w6]
def c569 := leaf 6 0 [w109, w0, w5, w30, w1, w4, w6]
def c570 := leaf 6 0 [w126, w0, w6, w30, w1, w4, w5]
def c571 := leaf 6 1 [w127, w6, w30, w1, w4, w5]
def c572 := leaf 6 0 [w127, w0, w6, w30, w1, w4, w5]
def c573 := leaf 6 1 [w128, w6, w30, w1, w4, w5]
def c574 := leaf 6 0 [w128, w0, w6, w30, w1, w4, w5]
def c575 := leaf 6 0 [w141, w0, w6, w30, w1, w4, w5]
def c576 := leaf 6 0 [w176, w1, w4, w30, w0, w5, w6]
def c577 := leaf 6 1 [w24, w4, w30, w0, w5, w6]
def c578 := leaf 6 0 [w24, w1, w4, w30, w0, w5, w6]
def c579 := leaf 6 1 [w25, w4, w30, w0, w5, w6]
def c580 := leaf 6 0 [w25, w1, w4, w30, w0, w5, w6]
def c581 := leaf 6 0 [w185, w1, w4, w30, w0, w5, w6]
def c582 := leaf 6 0 [w186, w1, w5, w30, w0, w4, w6]
def c583 := leaf 6 0 [w26, w1, w5, w30, w0, w4, w6]
def c584 := leaf 6 0 [w27, w1, w5, w30, w0, w4, w6]
def c585 := leaf 6 0 [w187, w1, w5, w30, w0, w4, w6]
def c586 := leaf 6 0 [w28, w1, w6, w30, w0, w4, w5]
def c587 := leaf 6 0 [w188, w1, w6, w30, w0, w4, w5]
def c588 := leaf 6 0 [w189, w1, w6, w30, w0, w4, w5]
def c589 := leaf 6 0 [w29, w1, w6, w30, w0, w4, w5]
def c590 := leaf 6 0 [w206, w4, w5, w30, w0, w1, w6]
def c591 := leaf 6 0 [w96, w4, w5, w30, w0, w1, w6]
def c592 := leaf 6 0 [w97, w4, w5, w30, w0, w1, w6]
def c593 := leaf 6 0 [w207, w4, w5, w30, w0, w1, w6]
def c594 := leaf 6 0 [w98, w4, w6, w30, w0, w1, w5]
def c595 := leaf 6 0 [w208, w4, w6, w30, w0, w1, w5]
def c596 := leaf 6 0 [w209, w4, w6, w30, w0, w1, w5]
def c597 := leaf 6 0 [w99, w4, w6, w30, w0, w1, w5]
def c598 := leaf 6 0 [w210, w5, w6, w30, w0, w1, w4]
def c599 := leaf 6 0 [w211, w5, w6, w30, w0, w1, w4]
def c600 := leaf 6 0 [w212, w5, w6, w30, w0, w1, w4]
def c601 := leaf 6 0 [w213, w5, w6, w30, w0, w1, w4]
def c527 := node 6 2 [w30, w0, w1, w4, w5, w6] [c528, c529, c530, c531, c532, c533, c534, c535, c536, c537, c538, c539, c540, c541, c542, c543, c544, c545, c546, c547, c548, c549, c550, c551, c552, c553, c554, c555, c556, c557, c558, c559, c560, c561, c562, c563, c564, c565, c566, c567, c568, c569, c570, c571, c572, c573, c574, c575, c576, c577, c578, c579, c580, c581, c582, c583, c584, c585, c586, c587, c588, c589, c590, c591, c592, c593, c594, c595, c596, c597, c598, c599, c600, c601]
def c603 := leaf 6 1 [w30, w0, w1, w4, w5, w6]
def c604 := leaf 6 0 [w30, w30, w0, w1, w4, w5, w6]
def c605 := leaf 6 0 [w30, w2, w0, w1, w4, w5, w6]
def c606 := leaf 6 0 [w2, w30, w0, w1, w4, w5, w6]
def c607 := leaf 6 0 [w214, w30, w0, w1, w4, w5, w6]
def c608 := leaf 6 0 [w31, w30, w0, w1, w4, w5, w6]
def c609 := leaf 6 0 [w31, w2, w0, w1, w4, w5, w6]
def c610 := leaf 6 0 [w47, w30, w2, w1, w4, w5, w6]
def c611 := leaf 6 0 [w58, w30, w2, w1, w4, w5, w6]
def c612 := leaf 6 0 [w146, w30, w2, w0, w4, w5, w6]
def c613 := leaf 6 0 [w156, w30, w2, w0, w4, w5, w6]
def c614 := leaf 6 1 [w44, w30, w1, w4, w5, w6]
def c615 := leaf 6 0 [w44, w2, w30, w1, w4, w5, w6]
def c616 := leaf 6 0 [w44, w0, w30, w1, w4, w5, w6]
def c617 := leaf 6 0 [w55, w0, w30, w1, w4, w5, w6]
def c618 := leaf 6 1 [w45, w30, w1, w4, w5, w6]
def c619 := leaf 6 0 [w45, w2, w30, w1, w4, w5, w6]
def c620 := leaf 6 0 [w45, w0, w30, w1, w4, w5, w6]
def c621 := leaf 6 0 [w56, w0, w30, w1, w4, w5, w6]
def c622 := leaf 6 1 [w20, w30, w0, w4, w5, w6]
def c623 := leaf 6 0 [w20, w2, w30, w0, w4, w5, w6]
def c624 := leaf 6 0 [w20, w1, w30, w0, w4, w5, w6]
def c625 := leaf 6 0 [w154, w1, w30, w0, w4, w5, w6]
def c626 := leaf 6 1 [w21, w30, w0, w4, w5, w6]
def c627 := leaf 6 0 [w21, w2, w30, w0, w4, w5, w6]
def c628 := leaf 6 0 [w21, w1, w30, w0, w4, w5, w6]
def c629 := leaf 6 0 [w155, w1, w30, w0, w4, w5, w6]
def c630 := leaf 6 0 [w215, w4, w30, w0, w1, w5, w6]
def c631 := leaf 6 0 [w216, w4, w30, w0, w1, w5, w6]
def c632 := leaf 6 0 [w217, w4, w30, w0, w1, w5, w6]
def c633 := leaf 6 0 [w218, w4, w30, w0, w1, w5, w6]
def c634 := leaf 6 0 [w150, w5, w30, w0, w1, w4, w6]
def c635 := leaf 6 0 [w219, w5, w30, w0, w1, w4, w6]
def c636 := leaf 6 0 [w220, w5, w30, w0, w1, w4, w6]
def c637 := leaf 6 0 [w151, w5, w30, w0, w1, w4, w6]
def c638 := leaf 6 0 [w221, w6, w30, w0, w1, w4, w5]
def c639 := leaf 6 0 [w152, w6, w30, w0, w1, w4, w5]
def c640 := leaf 6 0 [w153, w6, w30, w0, w1, w4, w5]
def c641 := leaf 6 0 [w222, w6, w30, w0, w1, w4, w5]
def c642 := leaf 6 0 [w8, w1, w30, w2, w4, w5, w6]
def c643 := leaf 6 0 [w9, w1, w30, w2, w4, w5, w6]
def c644 := leaf 6 0 [w87, w4, w30, w2, w1, w5, w6]
def c645 := leaf 6 0 [w88, w4, w30, w2, w1, w5, w6]
def c646 := leaf 6 0 [w108, w5, w30, w2, w1, w4, w6]
def c647 := leaf 6 0 [w109, w5, w30, w2, w1, w4, w6]
def c648 := leaf 6 0 [w127, w6, w30, w2, w1, w4, w5]
def c649 := leaf 6 0 [w128, w6, w30, w2, w1, w4, w5]
def c650 := leaf 6 0 [w24, w4, w30, w2, w0, w5, w6]
def c651 := leaf 6 0 [w25, w4, w30, w2, w0, w5, w6]
def c602 := node 6 1 [w30, w2, w0, w1, w4, w5, w6] [c603, c604, c605, c606, c607, c608, c609, c610, c611, c612, c613, c614, c615, c616, c617, c618, c619, c620, c621, c622, c623, c624, c625, c626, c627, c628, c629, c630, c631, c632, c633, c634, c635, c636, c637, c638, c639, c640, c641, c642, c643, c644, c645, c646, c647, c648, c649, c650, c651]
def c653 := leaf 6 0 [w30, w3, w0, w1, w4, w5, w6]
def c654 := leaf 6 0 [w3, w30, w0, w1, w4, w5, w6]
def c655 := leaf 6 0 [w32, w30, w0, w1, w4, w5, w6]
def c656 := leaf 6 0 [w32, w3, w0, w1, w4, w5, w6]
def c657 := leaf 6 0 [w47, w30, w3, w1, w4, w5, w6]
def c658 := leaf 6 0 [w58, w30, w3, w1, w4, w5, w6]
def c659 := leaf 6 0 [w146, w30, w3, w0, w4, w5, w6]
def c660 := leaf 6 0 [w156, w30, w3, w0, w4, w5, w6]
def c661 := leaf 6 1 [w66, w30, w1, w4, w5, w6]
def c662 := leaf 6 0 [w66, w3, w30, w1, w4, w5, w6]
def c663 := leaf 6 0 [w66, w0, w30, w1, w4, w5, w6]
def c664 := leaf 6 0 [w76, w0, w30, w1, w4, w5, w6]
def c665 := leaf 6 1 [w67, w30, w1, w4, w5, w6]
def c666 := leaf 6 0 [w67, w3, w30, w1, w4, w5, w6]
def c667 := leaf 6 0 [w67, w0, w30, w1, w4, w5, w6]
def c668 := leaf 6 0 [w77, w0, w30, w1, w4, w5, w6]
def c669 := leaf 6 1 [w22, w30, w0, w4, w5, w6]
def c670 := leaf 6 0 [w22, w3, w30, w0, w4, w5, w6]
def c671 := leaf 6 0 [w22, w1, w30, w0, w4, w5, w6]
def c672 := leaf 6 0 [w171, w1, w30, w0, w4, w5, w6]
def c673 := leaf 6 1 [w23, w30, w0, w4, w5, w6]
def c674 := leaf 6 0 [w23, w3, w30, w0, w4, w5, w6]
def c675 := leaf 6 0 [w23, w1, w30, w0, w4, w5, w6]
def c676 := leaf 6 0 [w172, w1, w30, w0, w4, w5, w6]
def c677 := leaf 6 0 [w223, w4, w30, w0, w1, w5, w6]
def c678 := leaf 6 0 [w224, w4, w30, w0, w1, w5, w6]
def c679 := leaf 6 0 [w225, w4, w30, w0, w1, w5, w6]
def c680 := leaf 6 0 [w226, w4, w30, w0, w1, w5, w6]
def c681 := leaf 6 0 [w167, w5, w30, w0, w1, w4, w6]
def c682 := leaf 6 0 [w227, w5, w30, w0, w1, w4, w6]
def c683 := leaf 6 0 [w228, w5, w30, w0, w1, w4, w6]
def c684 := leaf 6 0 [w168, w5, w30, w0, w1, w4, w6]
def c685 := leaf 6 0 [w229, w6, w30, w0, w1, w4, w5]
def c686 := leaf 6 0 [w169, w6, w30, w0, w1, w4, w5]
def c687 := leaf 6 0 [w170, w6, w30, w0, w1, w4, w5]
def c688 := leaf 6 0 [w230, w6, w30, w0, w1, w4, w5]
def c689 := leaf 6 0 [w8, w1, w30, w3, w4, w5, w6]
def c690 := leaf 6 0 [w9, w1, w30, w3, w4, w5, w6]
def c691 := leaf 6 0 [w87, w4, w30, w3, w1, w5, w6]
def c692 := leaf 6 0 [w88, w4, w30, w3, w1, w5, w6]
def c693 := leaf 6 0 [w108, w5, w30, w3, w1, w4, w6]
def c694 := leaf 6 0 [w109, w5, w30, w3, w1, w4, w6]
def c695 := leaf 6 0 [w127, w6, w30, w3, w1, w4, w5]
def c696 := leaf 6 0 [w128, w6, w30, w3, w1, w4, w5]
def c697 := leaf 6 0 [w24, w4, w30, w3, w0, w5, w6]
def c698 := leaf 6 0 [w25, w4, w30, w3, w0, w5, w6]
def c652 := node 6 1 [w30, w3, w0, w1, w4, w5, w6] [c603, c604, c653, c654, c607, c655, c656, c657, c658, c659, c660, c661, c662, c663, c664, c665, c666, c667, c668, c669, c670, c671, c672, c673, c674, c675, c676, c677, c678, c679, c680, c681, c682, c683, c684, c685, c686, c687, c688, c689, c690, c691, c692, c693, c694, c695, c696, c697, c698]
def c700 := leaf 6 0 [w2, w3, w0, w1, w4, w5, w6]
def c701 := leaf 6 0 [w3, w2, w0, w1, w4, w5, w6]
def c702 := leaf 6 0 [w231, w30, w0, w1, w4, w5, w6]
def c703 := leaf 6 0 [w44, w30, w3, w1, w4, w5, w6]
def c704 := leaf 6 0 [w45, w30, w3, w1, w4, w5, w6]
def c705 := leaf 6 0 [w20, w30, w3, w0, w4, w5, w6]
def c706 := leaf 6 0 [w21, w30, w3, w0, w4, w5, w6]
def c707 := leaf 6 0 [w66, w30, w2, w1, w4, w5, w6]
def c708 := leaf 6 0 [w67, w30, w2, w1, w4, w5, w6]
def c709 := leaf 6 0 [w22, w30, w2, w0, w4, w5, w6]
def c710 := leaf 6 0 [w23, w30, w2, w0, w4, w5, w6]
def c699 := node 6 0 [w30, w2, w3, w0, w1, w4, w5, w6] [c653, c700, c605, c701, c120, c147, c410, c441, c604, c702, c608, c655, c703, c704, c705, c706, c707, c708, c709, c710]
def c711 := leaf 7 0 [w231, w2, w3, w0, w1, w4, w5, w6]
def c713 := leaf 6 0 [w2, w31, w0, w1, w4, w5, w6]
def c714 := leaf 6 0 [w30, w31, w0, w1, w4, w5, w6]
def c715 := leaf 6 0 [w233, w31, w2, w1, w4, w5, w6]
def c716 := leaf 6 0 [w235, w31, w2, w1, w4, w5, w6]
def c717 := leaf 6 0 [w236, w31, w2, w0, w4, w5, w6]
def c718 := leaf 6 0 [w237, w31, w2, w0, w4, w5, w6]
def c719 := leaf 6 0 [w44, w2, w31, w1, w4, w5, w6]
def c720 := leaf 6 0 [w45, w2, w31, w1, w4, w5, w6]
def c721 := leaf 6 0 [w20, w2, w31, w0, w4, w5, w6]
def c722 := leaf 6 0 [w21, w2, w31, w0, w4, w5, w6]
def c723 := leaf 6 0 [w8, w1, w31, w2, w4, w5, w6]
def c724 := leaf 6 0 [w9, w1, w31, w2, w4, w5, w6]
def c725 := leaf 6 0 [w87, w4, w31, w2, w1, w5, w6]
def c726 := leaf 6 0 [w88, w4, w31, w2, w1, w5, w6]
def c727 := leaf 6 0 [w108, w5, w31, w2, w1, w4, w6]
def c728 := leaf 6 0 [w109, w5, w31, w2, w1, w4, w6]
def c729 := leaf 6 0 [w127, w6, w31, w2, w1, w4, w5]
def c730 := leaf 6 0 [w128, w6, w31, w2, w1, w4, w5]
def c731 := leaf 6 0 [w24, w4, w31, w2, w0, w5, w6]
def c732 := leaf 6 0 [w25, w4, w31, w2, w0, w5, w6]
def c712 := node 6 1 [w31, w2, w0, w1, w4, w5, w6] [c609, c713, c603, c714, c605, c715, c716, c717, c718, c719, c720, c721, c722, c723, c724, c725, c726, c727, c728, c729, c730, c731, c732]
def c733 := leaf 7 0 [w31, w2, w3, w0, w1, w4, w5, w6]
def c735 := leaf 6 0 [w3, w32, w0, w1, w4, w5, w6]
def c736 := leaf 6 0 [w30, w32, w0, w1, w4, w5, w6]
def c737 := leaf 6 0 [w239, w32, w3, w1, w4, w5, w6]
def c738 := leaf 6 0 [w241, w32, w3, w1, w4, w5, w6]
def c739 := leaf 6 0 [w242, w32, w3, w0, w4, w5, w6]
def c740 := leaf 6 0 [w243, w32, w3, w0, w4, w5, w6]
def c741 := leaf 6 0 [w66, w3, w32, w1, w4, w5, w6]
def c742 := leaf 6 0 [w67, w3, w32, w1, w4, w5, w6]
def c743 := leaf 6 0 [w22, w3, w32, w0, w4, w5, w6]
def c744 := leaf 6 0 [w23, w3, w32, w0, w4, w5, w6]
def c745 := leaf 6 0 [w8, w1, w32, w3, w4, w5, w6]
def c746 := leaf 6 0 [w9, w1, w32, w3, w4, w5, w6]
def c747 := leaf 6 0 [w87, w4, w32, w3, w1, w5, w6]
def c748 := leaf 6 0 [w88, w4, w32, w3, w1, w5, w6]
def c749 := leaf 6 0 [w108, w5, w32, w3, w1, w4, w6]
def c750 := leaf 6 0 [w109, w5, w32, w3, w1, w4, w6]
def c751 := leaf 6 0 [w127, w6, w32, w3, w1, w4, w5]
def c752 := leaf 6 0 [w128, w6, w32, w3, w1, w4, w5]
def c753 := leaf 6 0 [w24, w4, w32, w3, w0, w5, w6]
def c754 := leaf 6 0 [w25, w4, w32, w3, w0, w5, w6]
def c734 := node 6 1 [w32, w3, w0, w1, w4, w5, w6] [c656, c735, c603, c736, c653, c737, c738, c739, c740, c741, c742, c743, c744, c745, c746, c747, c748, c749, c750, c751, c752, c753, c754]
def c755 := leaf 7 0 [w32, w2, w3, w0, w1, w4, w5, w6]
def c756 := leaf 7 0 [w215, w2, w4, w0, w1, w3, w5, w6]
def c757 := leaf 7 0 [w216, w2, w4, w0, w1, w3, w5, w6]
def c758 := leaf 7 0 [w217, w2, w4, w0, w1, w3, w5, w6]
def c759 := leaf 7 0 [w218, w2, w4, w0, w1, w3, w5, w6]
def c760 := leaf 7 0 [w150, w2, w5, w0, w1, w3, w4, w6]
def c761 := leaf 7 0 [w219, w2, w5, w0, w1, w3, w4, w6]
def c762 := leaf 7 0 [w220, w2, w5, w0, w1, w3, w4, w6]
def c763 := leaf 7 0 [w151, w2, w5, w0, w1, w3, w4, w6]
def c764 := leaf 7 0 [w221, w2, w6, w0, w1, w3, w4, w5]
def c765 := leaf 7 0 [w152, w2, w6, w0, w1, w3, w4, w5]
def c766 := leaf 7 0 [w153, w2, w6, w0, w1, w3, w4, w5]
def c767 := leaf 7 0 [w222, w2, w6, w0, w1, w3, w4, w5]
def c768 := leaf 7 0 [w223, w3, w4, w0, w1, w2, w5, w6]
def c769 := leaf 7 0 [w224, w3, w4, w0, w1, w2, w5, w6]
def c770 := leaf 7 0 [w225, w3, w4, w0, w1, w2, w5, w6]
def c771 := leaf 7 0 [w226, w3, w4, w0, w1, w2, w5, w6]
def c772 := leaf 7 0 [w167, w3, w5, w0, w1, w2, w4, w6]
def c773 := leaf 7 0 [w227, w3, w5, w0, w1, w2, w4, w6]
def c774 := leaf 7 0 [w228, w3, w5, w0, w1, w2, w4, w6]
def c775 := leaf 7 0 [w168, w3, w5, w0, w1, w2, w4, w6]
def c776 := leaf 7 0 [w229, w3, w6, w0, w1, w2, w4, w5]
def c777 := leaf 7 0 [w169, w3, w6, w0, w1, w2, w4, w5]
def c778 := leaf 7 0 [w170, w3, w6, w0, w1, w2, w4, w5]
def c779 := leaf 7 0 [w230, w3, w6, w0, w1, w2, w4, w5]
def c780 := leaf 7 0 [w206, w4, w5, w0, w1, w2, w3, w6]
def c781 := leaf 7 0 [w96, w4, w5, w0, w1, w2, w3, w6]
def c782 := leaf 7 0 [w97, w4, w5, w0, w1, w2, w3, w6]
def c783 := leaf 7 0 [w207, w4, w5, w0, w1, w2, w3, w6]
def c784 := leaf 7 0 [w98, w4, w6, w0, w1, w2, w3, w5]
def c785 := leaf 7 0 [w208, w4, w6, w0, w1, w2, w3, w5]
def c786 := leaf 7 0 [w209, w4, w6, w0, w1, w2, w3, w5]
def c787 := leaf 7 0 [w99, w4, w6, w0, w1, w2, w3, w5]
def c788 := leaf 7 0 [w210, w5, w6, w0, w1, w2, w3, w4]
def c789 := leaf 7 0 [w211, w5, w6, w0, w1, w2, w3, w4]
def c790 := leaf 7 0 [w212, w5, w6, w0, w1, w2, w3, w4]
def c791 := leaf 7 0 [w213, w5, w6, w0, w1, w2, w3, w4]
def c0 := node 7 2 [w0, w1, w2, w3, w4, w5, w6] [c1, c2, c32, c33, c57, c58, c59, c85, c86, c87, c88, c112, c113, c139, c140, c141, c142, c166, c167, c168, c198, c199, c223, c224, c225, c257, c258, c259, c260, c284, c285, c286, c312, c313, c343, c344, c345, c375, c376, c377, c378, c402, c403, c433, c434, c435, c436, c460, c461, c462, c492, c493, c517, c518, c519, c520, c521, c522, c523, c524, c525, c526, c527, c602, c652, c699, c711, c712, c733, c734, c755, c756, c757, c758, c759, c760, c761, c762, c763, c764, c765, c766, c767, c768, c769, c770, c771, c772, c773, c774, c775, c776, c777, c778, c779, c780, c781, c782, c783, c784, c785, c786, c787, c788, c789, c790, c791]

def inputs : List W := [w0, w1, w2, w3, w4, w5, w6]
theorem rootFalse : optimized 8 (9-inputs.length) inputs = false := c0.property

theorem reject : search 8 inputs = false := by
  unfold search
  rw [← List.any_filter]
  have only : inputs.sublists.filter (fun ws => decide (ws.length ≤ 9) && (cuts ws == -1)) = [inputs] := by decide +kernel
  rw [only]
  simp only [List.any_cons,List.any_nil,Bool.or_false]
  exact rootFalse

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem lower (t : ℕ) (h : HasCircuitSize 7 Fk t) : 9 ≤ t := by
  obtain ⟨C,legal,sz,table⟩ := h
  have hb := bound_from_search inputs rfl (by decide +kernel) reject (by decide +kernel)
    C.gates C.output (fun g hg => legal g hg) table
  have le : binaryCost C.gates ≤ C.size := List.length_filter_le _ _
  omega

def witness : Circuit := ⟨[⟨.and,[2,3]⟩, ⟨.and,[7,1]⟩, ⟨.or,[8,4]⟩, ⟨.or,[9,0]⟩, ⟨.and,[10,5]⟩, ⟨.and,[11,7]⟩, ⟨.or,[12,6]⟩, ⟨.or,[9,5]⟩, ⟨.and,[14,13]⟩],15⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem upper : HasCircuitSize 7 Fk 9 := by
  refine ⟨witness,?_,by decide +kernel,by decide +kernel⟩
  simp [FanInTwo,witness]

end PEqualNP.Outside.V_meta_103390__k9_aux

theorem PEqualNP.Outside.V_meta_103390__k9 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (((268435455 * 2^50 + 1125899638422528) * 2^50 + 246290604621824) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (((268435455 * 2^50 + 1125899638422528) * 2^50 + 246290604621824) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_103390__k9_aux.upper, PEqualNP.Outside.V_meta_103390__k9_aux.lower⟩
