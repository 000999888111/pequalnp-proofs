import Mathlib
import PEqualNP.Defs

-- The signed circuit search is adapted from L_meta_15189.
namespace PEqualNP.Outside.V_meta_71464__k9_aux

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

abbrev W := BitVec 108

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 54 := ((x >>> 54) ^^^ x).setWidth 54
def cuts (ws : List W) : BitVec 54 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 54) ++ (0 : BitVec 54)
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

def differs (i : Fin 54) (w : W) : Prop :=
  w.getLsbD (54+i.val) ≠ w.getLsbD i.val

set_option maxRecDepth 100000 in
theorem ops_differs (i : Fin 54) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra fail
  have ha : ¬ differs i a := fun h => fail (.inl h)
  have hb : ¬ differs i b := fun h => fail (.inr h)
  apply hd
  unfold differs at ha hb
  have ha' : a.getLsbD (54 + i.val) = a.getLsbD i.val := Classical.byContradiction ha
  have hb' : b.getLsbD (54 + i.val) = b.getLsbD i.val := Classical.byContradiction hb
  have hi : 54+i.val < 108 := by omega
  have hi' : i.val < 108 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha', hb']

set_option maxRecDepth 100000 in
theorem cuts_spec (ws : List W) (i : Fin 54) :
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
  change (cuts ws)[j] = (BitVec.allOnes 54)[j]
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
  · change reachable av (BitVec.allOnes 108 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 108)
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

private def bit (k : Fin 108) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

set_option maxRecDepth 100000 in
private theorem read_bit (w : List W) (i : ℕ) (k : Fin 108) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 108) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change ((0 : BitVec 108))[k.val] = false; simp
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
  Nat.testBit 18369895542385604608 (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

theorem bound_from_search (inputs : List W) (width : inputs.length = 6)
    (nd : inputs.Nodup) (reject : search 8 inputs = false)
    (sample : ∀ k : Fin 108, Fk (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = Fk x) :
    8 < binaryCost gs := by
  by_contra hnot
  have low : binaryCost gs ≤ 8 := Nat.le_of_not_lt hnot
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 108) :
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
  exact Bool.noConfusion (reject.symm.trans (search_complete ht 8 inputs nd (lift low run)))

-- The two halves of each input column encode the 54 directed cube edges
-- on which the function changes. A valid circuit must distinguish every pair.
def rowsK : List W := [(283696922423907 * 2 ^ 54 + 886343782232679 : W), (1206796422879109 * 2 ^ 54 + 3616925917527943 : W), (4750593542275752 * 2 ^ 54 + 13759167236916216 : W), (13230818611691862 * 2 ^ 54 + 17735105442219007 : W), (16807134807566336 * 2 ^ 54 + 18012199553334272 : W), (17730701558284288 * 2 ^ 54 + 18014398442373120 : W)]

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


-- Each state records the remaining allowance for reused wires and the live
-- wires. The cut lemmas check small subtrees directly and combine them
-- with the exhaustive children of each larger subtree.
def w0 : W := 283696922423907 * 2 ^ 54 + 886343782232679
def w1 : W := 1206796422879109 * 2 ^ 54 + 3616925917527943
def w2 : W := 4750593542275752 * 2 ^ 54 + 13759167236916216
def w3 : W := 13230818611691862 * 2 ^ 54 + 17735105442219007
def w4 : W := 16807134807566336 * 2 ^ 54 + 18012199553334272
def w5 : W := 17730701558284288 * 2 ^ 54 + 18014398442373120
def s0 : State := (3, [w0, w1, w2, w3, w4, w5])
def w6 : W := 4563931649 * 2 ^ 54 + 82414416391
def s1 : State := (1, [w6, w0, w1, w2, w3, w4, w5])
def s2 : State := (0, [w6, w0, w1, w2, w3, w4, w5])
def s3 : State := (1, [w0, w1, w2, w3, w4, w5])
def s4 : State := (0, [w0, w6, w1, w2, w3, w4, w5])
def s5 : State := (0, [w0, w0, w1, w2, w3, w4, w5])
def w7 : W := 0 * 2 ^ 54 + 0
def s6 : State := (0, [w7, w0, w1, w2, w3, w4, w5])
def w8 : W := 283692358492258 * 2 ^ 54 + 886261367816288
def s7 : State := (0, [w8, w6, w1, w2, w3, w4, w5])
def s8 : State := (0, [w8, w0, w1, w2, w3, w4, w5])
def s9 : State := (0, [w6, w1, w0, w2, w3, w4, w5])
def s10 : State := (1, [w1, w0, w2, w3, w4, w5])
def s11 : State := (0, [w1, w6, w0, w2, w3, w4, w5])
def s12 : State := (0, [w1, w1, w0, w2, w3, w4, w5])
def s13 : State := (0, [w7, w1, w0, w2, w3, w4, w5])
def w9 : W := 1206791858947460 * 2 ^ 54 + 3616843503111552
def s14 : State := (0, [w9, w6, w0, w2, w3, w4, w5])
def s15 : State := (0, [w9, w1, w0, w2, w3, w4, w5])
def w10 : W := 4295492096 * 2 ^ 54 + 12885426688
def s16 : State := (0, [w10, w2, w0, w1, w3, w4, w5])
def w11 : W := 4750593810715305 * 2 ^ 54 + 13759236765905919
def s17 : State := (1, [w11, w0, w1, w3, w4, w5])
def s18 : State := (0, [w11, w6, w0, w1, w3, w4, w5])
def s19 : State := (0, [w11, w2, w0, w1, w3, w4, w5])
def w12 : W := 268439553 * 2 ^ 54 + 69528989703
def s20 : State := (0, [w12, w2, w0, w1, w3, w4, w5])
def w13 : W := 4750589246783656 * 2 ^ 54 + 13759154351489528
def s21 : State := (1, [w13, w0, w1, w3, w4, w5])
def s22 : State := (0, [w13, w6, w0, w1, w3, w4, w5])
def s23 : State := (0, [w13, w2, w0, w1, w3, w4, w5])
def w14 : W := 0 * 2 ^ 54 + 68723671559
def s24 : State := (0, [w14, w3, w0, w1, w2, w4, w5])
def w15 : W := 13230823175623511 * 2 ^ 54 + 17735119132963839
def s25 : State := (0, [w15, w3, w0, w1, w2, w4, w5])
def w16 : W := 4563931649 * 2 ^ 54 + 13690744832
def s26 : State := (0, [w16, w3, w0, w1, w2, w4, w5])
def w17 : W := 13230818611691862 * 2 ^ 54 + 17735036718547448
def s27 : State := (0, [w17, w3, w0, w1, w2, w4, w5])
def w18 : W := 0 * 2 ^ 54 + 4730880
def s28 : State := (0, [w18, w4, w0, w1, w2, w3, w5])
def w19 : W := 16807139371497985 * 2 ^ 54 + 18012281963019783
def s29 : State := (0, [w19, w4, w0, w1, w2, w3, w5])
def w20 : W := 4563931649 * 2 ^ 54 + 82409685511
def s30 : State := (0, [w20, w4, w0, w1, w2, w3, w5])
def w21 : W := 16807134807566336 * 2 ^ 54 + 18012199548603392
def s31 : State := (0, [w21, w4, w0, w1, w2, w3, w5])
def w22 : W := 0 * 2 ^ 54 + 82409684992
def s32 : State := (0, [w22, w5, w0, w1, w2, w3, w4])
def w23 : W := 17730706122215937 * 2 ^ 54 + 18014398447104519
def s33 : State := (0, [w23, w5, w0, w1, w2, w3, w4])
def w24 : W := 4563931649 * 2 ^ 54 + 4731399
def s34 : State := (0, [w24, w5, w0, w1, w2, w3, w4])
def w25 : W := 17730701558284288 * 2 ^ 54 + 18014316032688128
def s35 : State := (0, [w25, w5, w0, w1, w2, w3, w4])
def w26 : W := 1490488781371367 * 2 ^ 54 + 4503187285344231
def s36 : State := (1, [w26, w6, w2, w3, w4, w5])
def s37 : State := (0, [w26, w0, w6, w2, w3, w4, w5])
def s38 : State := (0, [w26, w1, w6, w2, w3, w4, w5])
def s39 : State := (0, [w8, w1, w6, w2, w3, w4, w5])
def s40 : State := (0, [w9, w0, w6, w2, w3, w4, w5])
def w27 : W := 0 * 2 ^ 54 + 886343743832064
def s41 : State := (0, [w27, w0, w6, w1, w2, w3, w4])
def w28 : W := 283696922423907 * 2 ^ 54 + 38400615
def s42 : State := (0, [w28, w0, w6, w1, w2, w3, w4])
def w29 : W := 0 * 2 ^ 54 + 3615194240400384
def s43 : State := (0, [w29, w4, w6, w0, w2, w3, w5])
def w30 : W := 16807134807566336 * 2 ^ 54 + 14397005312933888
def s44 : State := (0, [w30, w4, w6, w0, w2, w3, w5])
def s45 : State := (1, [w26, w0, w1, w2, w3, w4, w5])
def s46 : State := (0, [w0, w26, w1, w2, w3, w4, w5])
def s47 : State := (0, [w26, w0, w1, w2, w3, w4, w5])
def s48 : State := (0, [w9, w26, w1, w2, w3, w4, w5])
def s49 : State := (0, [w9, w0, w1, w2, w3, w4, w5])
def s50 : State := (0, [w1, w26, w0, w2, w3, w4, w5])
def s51 : State := (0, [w26, w1, w0, w2, w3, w4, w5])
def s52 : State := (0, [w8, w26, w0, w2, w3, w4, w5])
def s53 : State := (0, [w8, w1, w0, w2, w3, w4, w5])
def w31 : W := 70932459307680 * 2 ^ 54 + 247956012778464
def s54 : State := (0, [w31, w2, w0, w1, w3, w4, w5])
def w32 : W := 6170149864339439 * 2 ^ 54 + 18014398509481983
def s55 : State := (0, [w32, w2, w0, w1, w3, w4, w5])
def w33 : W := 1419556322063687 * 2 ^ 54 + 4255231272565767
def s56 : State := (0, [w33, w2, w0, w1, w3, w4, w5])
def w34 : W := 4679661082968072 * 2 ^ 54 + 13511211224137752
def s57 : State := (0, [w34, w2, w0, w1, w3, w4, w5])
def w35 : W := 1408560333324614 * 2 ^ 54 + 4223894218081255
def s58 : State := (0, [w35, w3, w0, w1, w2, w4, w5])
def w36 : W := 13312747059738615 * 2 ^ 54 + 18014398509481983
def s59 : State := (0, [w36, w3, w0, w1, w2, w4, w5])
def w37 : W := 81928448046753 * 2 ^ 54 + 279293067262976
def s60 : State := (0, [w37, w3, w0, w1, w2, w4, w5])
def w38 : W := 11822258278367248 * 2 ^ 54 + 13511211224137752
def s61 : State := (0, [w38, w3, w0, w1, w2, w4, w5])
def w39 : W := 283674037755904 * 2 ^ 54 + 4501400646056960
def s62 : State := (1, [w39, w0, w1, w2, w3, w5])
def s63 : State := (0, [w39, w26, w0, w1, w2, w3, w5])
def s64 : State := (0, [w39, w4, w0, w1, w2, w3, w5])
def w40 : W := 18013949551181799 * 2 ^ 54 + 18013986192621543
def s65 : State := (0, [w40, w4, w0, w1, w2, w3, w5])
def w41 : W := 1206814743615463 * 2 ^ 54 + 1786639287271
def s66 : State := (1, [w41, w0, w1, w2, w3, w5])
def s67 : State := (0, [w41, w26, w0, w1, w2, w3, w5])
def s68 : State := (0, [w41, w4, w0, w1, w2, w3, w5])
def w42 : W := 16523460769810432 * 2 ^ 54 + 13510798907277312
def s69 : State := (0, [w42, w4, w0, w1, w2, w3, w5])
def w43 : W := 1206791857766400 * 2 ^ 54 + 4503187243401216
def s70 : State := (1, [w43, w0, w1, w2, w3, w4])
def s71 : State := (0, [w43, w26, w0, w1, w2, w3, w4])
def s72 : State := (0, [w43, w5, w0, w1, w2, w3, w4])
def w44 : W := 18014398481889255 * 2 ^ 54 + 18014398484316135
def s73 : State := (0, [w44, w5, w0, w1, w2, w3, w4])
def w45 : W := 283696923604967 * 2 ^ 54 + 41943015
def s74 : State := (1, [w45, w0, w1, w2, w3, w4])
def s75 : State := (0, [w45, w26, w0, w1, w2, w3, w4])
def s76 : State := (0, [w45, w5, w0, w1, w2, w3, w4])
def w46 : W := 16523909700517888 * 2 ^ 54 + 13511211198971904
def s77 : State := (0, [w46, w5, w0, w1, w2, w3, w4])
def s78 : State := (1, [w6, w26, w2, w3, w4, w5])
def s79 : State := (0, [w6, w0, w26, w2, w3, w4, w5])
def s80 : State := (0, [w6, w1, w26, w2, w3, w4, w5])
def s81 : State := (0, [w8, w0, w26, w2, w3, w4, w5])
def s82 : State := (0, [w9, w1, w26, w2, w3, w4, w5])
def w47 : W := 16807157692234339 * 2 ^ 54 + 18012336925179495
def s83 : State := (0, [w47, w4, w26, w1, w2, w3, w5])
def w48 : W := 22884668003 * 2 ^ 54 + 137371845223
def s84 : State := (0, [w48, w4, w26, w1, w2, w3, w5])
def s85 : State := (0, [w27, w0, w26, w1, w2, w3, w4])
def s86 : State := (0, [w28, w0, w26, w1, w2, w3, w4])
def w49 : W := 5886458579605421 * 2 ^ 54 + 17163324768649215
def s87 : State := (0, [w49, w2, w26, w0, w3, w4, w5])
def w50 : W := 1135865037329669 * 2 ^ 54 + 3404157531732999
def s88 : State := (0, [w50, w2, w26, w0, w3, w4, w5])
def w51 : W := 17730706123396997 * 2 ^ 54 + 18014398450646919
def s89 : State := (0, [w51, w5, w26, w0, w2, w3, w4])
def w52 : W := 4565112709 * 2 ^ 54 + 8273799
def s90 : State := (0, [w52, w5, w26, w0, w2, w3, w4])
def s91 : State := (1, [w8, w0, w1, w2, w3, w4, w5])
def s92 : State := (0, [w0, w8, w1, w2, w3, w4, w5])
def s93 : State := (0, [w6, w8, w1, w2, w3, w4, w5])
def s94 : State := (0, [w26, w8, w0, w2, w3, w4, w5])
def s95 : State := (0, [w1, w8, w0, w2, w3, w4, w5])
def w53 : W := 1073758240 * 2 ^ 54 + 35187626983520
def s96 : State := (0, [w53, w2, w0, w1, w3, w4, w5])
def w54 : W := 5034284827009770 * 2 ^ 54 + 14610240977748984
def s97 : State := (0, [w54, w2, w0, w1, w3, w4, w5])
def w55 : W := 283691284734018 * 2 ^ 54 + 851073740832768
def s98 : State := (0, [w55, w2, w0, w1, w3, w4, w5])
def w56 : W := 4750592468517512 * 2 ^ 54 + 13723979609932696
def s99 : State := (0, [w56, w2, w0, w1, w3, w4, w5])
def w57 : W := 281492194328642 * 2 ^ 54 + 844476503294048
def s100 : State := (0, [w57, w3, w0, w1, w2, w4, w5])
def w58 : W := 13233018775855478 * 2 ^ 54 + 17776890306741247
def s101 : State := (0, [w58, w3, w0, w1, w2, w4, w5])
def w59 : W := 2200164163616 * 2 ^ 54 + 41784864522240
def s102 : State := (0, [w59, w3, w0, w1, w2, w4, w5])
def w60 : W := 12949326417363220 * 2 ^ 54 + 16890628938924959
def s103 : State := (0, [w60, w3, w0, w1, w2, w4, w5])
def w61 : W := 283674037755904 * 2 ^ 54 + 886206405656576
def s104 : State := (0, [w61, w4, w0, w1, w2, w3, w5])
def w62 : W := 16807153128302690 * 2 ^ 54 + 18012254515493984
def s105 : State := (0, [w62, w4, w0, w1, w2, w3, w5])
def w63 : W := 18320736354 * 2 ^ 54 + 54962159712
def s106 : State := (0, [w63, w4, w0, w1, w2, w3, w5])
def w64 : W := 16523460769810432 * 2 ^ 54 + 17125993147677696
def s107 : State := (0, [w64, w4, w0, w1, w2, w3, w5])
def w65 : W := 0 * 2 ^ 54 + 886261334147072
def s108 : State := (0, [w65, w5, w0, w1, w2, w3, w4])
def w66 : W := 18014393916776546 * 2 ^ 54 + 18014398476042336
def s109 : State := (0, [w66, w5, w0, w1, w2, w3, w4])
def w67 : W := 283692358492258 * 2 ^ 54 + 33669216
def s110 : State := (0, [w67, w5, w0, w1, w2, w3, w4])
def w68 : W := 17730701558284288 * 2 ^ 54 + 17128137108226048
def s111 : State := (0, [w68, w5, w0, w1, w2, w3, w4])
def s112 : State := (0, [w6, w1, w8, w2, w3, w4, w5])
def s113 : State := (0, [w26, w0, w8, w2, w3, w4, w5])
def s114 : State := (1, [w9, w8, w2, w3, w4, w5])
def s115 : State := (0, [w9, w0, w8, w2, w3, w4, w5])
def s116 : State := (0, [w9, w1, w8, w2, w3, w4, w5])
def s117 : State := (0, [w47, w4, w8, w1, w2, w3, w5])
def s118 : State := (0, [w48, w4, w8, w1, w2, w3, w5])
def s119 : State := (0, [w27, w0, w8, w1, w2, w3, w4])
def s120 : State := (0, [w28, w0, w8, w1, w2, w3, w4])
def s121 : State := (0, [w29, w4, w8, w0, w2, w3, w5])
def s122 : State := (0, [w30, w4, w8, w0, w2, w3, w5])
def s123 : State := (1, [w9, w0, w1, w2, w3, w4, w5])
def s124 : State := (0, [w26, w9, w1, w2, w3, w4, w5])
def s125 : State := (0, [w0, w9, w1, w2, w3, w4, w5])
def s126 : State := (0, [w1, w9, w0, w2, w3, w4, w5])
def s127 : State := (0, [w6, w9, w0, w2, w3, w4, w5])
def w69 : W := 70927090057344 * 2 ^ 54 + 212755500368256
def s128 : State := (0, [w69, w2, w0, w1, w3, w4, w5])
def w70 : W := 5886458311165868 * 2 ^ 54 + 17163255239659512
def s129 : State := (0, [w70, w2, w0, w1, w3, w4, w5])
def w71 : W := 1135864768890116 * 2 ^ 54 + 3404088002743296
def s130 : State := (0, [w71, w2, w0, w1, w3, w4, w5])
def w72 : W := 4679666452218408 * 2 ^ 54 + 13546411736547960
def s131 : State := (0, [w72, w2, w0, w1, w3, w4, w5])
def w73 : W := 1127068138995972 * 2 ^ 54 + 3379348991115648
def s132 : State := (0, [w73, w3, w0, w1, w2, w4, w5])
def w74 : W := 13310542331643350 * 2 ^ 54 + 17972599954214911
def s133 : State := (0, [w74, w3, w0, w1, w2, w4, w5])
def w75 : W := 79723719951488 * 2 ^ 54 + 237494511995904
def s134 : State := (0, [w75, w3, w0, w1, w2, w4, w5])
def w76 : W := 12103750472695890 * 2 ^ 54 + 14355756451103359
def s135 : State := (0, [w76, w3, w0, w1, w2, w4, w5])
def w77 : W := 0 * 2 ^ 54 + 3615194235669504
def s136 : State := (0, [w77, w4, w0, w1, w2, w3, w5])
def w78 : W := 18013926666513796 * 2 ^ 54 + 18013848820776320
def s137 : State := (0, [w78, w4, w0, w1, w2, w3, w5])
def w79 : W := 1206791858947460 * 2 ^ 54 + 1649267442048
def s138 : State := (0, [w79, w4, w0, w1, w2, w3, w5])
def w80 : W := 16807134807566336 * 2 ^ 54 + 14397005317664768
def s139 : State := (0, [w80, w4, w0, w1, w2, w3, w5])
def w81 : W := 1206791857766400 * 2 ^ 54 + 3616843499569152
def s140 : State := (0, [w81, w5, w0, w1, w2, w3, w4])
def w82 : W := 17730701559465348 * 2 ^ 54 + 18014398445915520
def s141 : State := (1, [w82, w0, w1, w2, w3, w4])
def s142 : State := (0, [w82, w9, w0, w1, w2, w3, w4])
def s143 : State := (0, [w82, w5, w0, w1, w2, w3, w4])
def w83 : W := 1181060 * 2 ^ 54 + 3542400
def s144 : State := (0, [w83, w5, w0, w1, w2, w3, w4])
def w84 : W := 16523909700517888 * 2 ^ 54 + 14397554942803968
def s145 : State := (1, [w84, w0, w1, w2, w3, w4])
def s146 : State := (0, [w84, w9, w0, w1, w2, w3, w4])
def s147 : State := (0, [w84, w5, w0, w1, w2, w3, w4])
def s148 : State := (0, [w6, w0, w9, w2, w3, w4, w5])
def s149 : State := (0, [w26, w1, w9, w2, w3, w4, w5])
def s150 : State := (1, [w8, w9, w2, w3, w4, w5])
def s151 : State := (0, [w8, w0, w9, w2, w3, w4, w5])
def s152 : State := (0, [w8, w1, w9, w2, w3, w4, w5])
def s153 : State := (0, [w27, w0, w9, w1, w2, w3, w4])
def s154 : State := (0, [w28, w0, w9, w1, w2, w3, w4])
def s155 : State := (0, [w49, w2, w9, w0, w3, w4, w5])
def s156 : State := (0, [w50, w2, w9, w0, w3, w4, w5])
def s157 : State := (0, [w51, w5, w9, w0, w2, w3, w4])
def s158 : State := (0, [w52, w5, w9, w0, w2, w3, w4])
def w85 : W := 5369250336 * 2 ^ 54 + 35200512410208
def s159 : State := (1, [w85, w0, w2, w1, w3, w4, w5])
def s160 : State := (0, [w85, w0, w2, w1, w3, w4, w5])
def s161 : State := (1, [w0, w2, w1, w3, w4, w5])
def s162 : State := (0, [w0, w85, w2, w1, w3, w4, w5])
def s163 : State := (0, [w0, w0, w2, w1, w3, w4, w5])
def s164 : State := (0, [w7, w0, w2, w1, w3, w4, w5])
def w86 : W := 283691553173571 * 2 ^ 54 + 851143269822471
def s165 : State := (0, [w86, w85, w2, w1, w3, w4, w5])
def s166 : State := (0, [w86, w0, w2, w1, w3, w4, w5])
def s167 : State := (0, [w85, w2, w0, w1, w3, w4, w5])
def s168 : State := (1, [w2, w0, w1, w3, w4, w5])
def s169 : State := (0, [w2, w85, w0, w1, w3, w4, w5])
def s170 : State := (0, [w2, w2, w0, w1, w3, w4, w5])
def s171 : State := (0, [w7, w2, w0, w1, w3, w4, w5])
def w87 : W := 4750588173025416 * 2 ^ 54 + 13723966724506008
def s172 : State := (0, [w87, w85, w0, w1, w3, w4, w5])
def s173 : State := (0, [w87, w2, w0, w1, w3, w4, w5])
def s174 : State := (0, [w10, w1, w0, w2, w3, w4, w5])
def w88 : W := 1206797496637349 * 2 ^ 54 + 3652113544511463
def s175 : State := (1, [w88, w0, w2, w3, w4, w5])
def s176 : State := (0, [w88, w85, w0, w2, w3, w4, w5])
def s177 : State := (0, [w88, w1, w0, w2, w3, w4, w5])
def s178 : State := (0, [w53, w1, w0, w2, w3, w4, w5])
def w89 : W := 1206792127387013 * 2 ^ 54 + 3616913032101255
def s179 : State := (1, [w89, w0, w2, w3, w4, w5])
def s180 : State := (0, [w89, w85, w0, w2, w3, w4, w5])
def s181 : State := (0, [w89, w1, w0, w2, w3, w4, w5])
def w90 : W := 0 * 2 ^ 54 + 33555040
def s182 : State := (0, [w90, w3, w0, w2, w1, w4, w5])
def w91 : W := 13230823980942198 * 2 ^ 54 + 17770305921074175
def s183 : State := (0, [w91, w3, w0, w2, w1, w4, w5])
def w92 : W := 5369250336 * 2 ^ 54 + 35200478855168
def s184 : State := (0, [w92, w3, w0, w2, w1, w4, w5])
def w93 : W := 13230818611691862 * 2 ^ 54 + 17735105408663967
def s185 : State := (0, [w93, w3, w0, w2, w1, w4, w5])
def w94 : W := 0 * 2 ^ 54 + 35184406282240
def s186 : State := (0, [w94, w4, w0, w2, w1, w3, w5])
def w95 : W := 16807140176816672 * 2 ^ 54 + 18012215659462240
def s187 : State := (0, [w95, w4, w0, w2, w1, w3, w5])
def w96 : W := 5369250336 * 2 ^ 54 + 16106127968
def s188 : State := (0, [w96, w4, w0, w2, w1, w3, w5])
def w97 : W := 16807134807566336 * 2 ^ 54 + 17977015147052032
def s189 : State := (0, [w97, w4, w0, w2, w1, w3, w5])
def w98 : W := 0 * 2 ^ 54 + 35200478216192
def s190 : State := (0, [w98, w5, w0, w2, w1, w3, w4])
def w99 : W := 17730706927534624 * 2 ^ 54 + 18014398476567136
def s191 : State := (0, [w99, w5, w0, w2, w1, w3, w4])
def w100 : W := 5369250336 * 2 ^ 54 + 34194016
def s192 : State := (0, [w100, w5, w0, w2, w1, w3, w4])
def w101 : W := 17730701558284288 * 2 ^ 54 + 17979197964156928
def s193 : State := (0, [w101, w5, w0, w2, w1, w3, w4])
def w102 : W := 5034285095449323 * 2 ^ 54 + 14610310506738687
def s194 : State := (1, [w102, w85, w1, w3, w4, w5])
def s195 : State := (0, [w102, w0, w85, w1, w3, w4, w5])
def s196 : State := (0, [w102, w2, w85, w1, w3, w4, w5])
def s197 : State := (0, [w86, w2, w85, w1, w3, w4, w5])
def s198 : State := (0, [w87, w0, w85, w1, w3, w4, w5])
def s199 : State := (0, [w27, w0, w85, w2, w1, w3, w4])
def s200 : State := (0, [w28, w0, w85, w2, w1, w3, w4])
def w103 : W := 0 * 2 ^ 54 + 13512860525134840
def s201 : State := (0, [w103, w3, w85, w0, w1, w4, w5])
def w104 : W := 13230818611691862 * 2 ^ 54 + 4222244917084167
def s202 : State := (0, [w104, w3, w85, w0, w1, w4, w5])
def s203 : State := (1, [w102, w0, w2, w1, w3, w4, w5])
def s204 : State := (0, [w0, w102, w2, w1, w3, w4, w5])
def s205 : State := (0, [w102, w0, w2, w1, w3, w4, w5])
def s206 : State := (0, [w87, w102, w2, w1, w3, w4, w5])
def s207 : State := (0, [w87, w0, w2, w1, w3, w4, w5])
def s208 : State := (0, [w2, w102, w0, w1, w3, w4, w5])
def s209 : State := (0, [w102, w2, w0, w1, w3, w4, w5])
def s210 : State := (0, [w86, w102, w0, w1, w3, w4, w5])
def s211 : State := (0, [w86, w2, w0, w1, w3, w4, w5])
def w105 : W := 70931653988993 * 2 ^ 54 + 212837914784647
def s212 : State := (0, [w105, w1, w0, w2, w3, w4, w5])
def s213 : State := (0, [w32, w1, w0, w2, w3, w4, w5])
def w106 : W := 4963353441460330 * 2 ^ 54 + 14397472591954040
def s214 : State := (0, [w106, w1, w0, w2, w3, w4, w5])
def s215 : State := (0, [w71, w1, w0, w2, w3, w4, w5])
def w107 : W := 281492194328642 * 2 ^ 54 + 14357405718545407
def s216 : State := (1, [w107, w0, w2, w1, w4, w5])
def s217 : State := (0, [w107, w102, w0, w2, w1, w4, w5])
def s218 : State := (0, [w107, w3, w0, w2, w1, w4, w5])
def w108 : W := 17983611512812543 * 2 ^ 54 + 17988010230412287
def s219 : State := (0, [w108, w3, w0, w2, w1, w4, w5])
def w109 : W := 4752792901120681 * 2 ^ 54 + 252904788193280
def s220 : State := (1, [w109, w0, w2, w1, w4, w5])
def s221 : State := (0, [w109, w102, w0, w2, w1, w4, w5])
def s222 : State := (0, [w109, w3, w0, w2, w1, w4, w5])
def w110 : W := 12949326417363220 * 2 ^ 54 + 3377699723673600
def s223 : State := (0, [w110, w3, w0, w2, w1, w4, w5])
def w111 : W := 4963195534286848 * 2 ^ 54 + 14608111550590976
def s224 : State := (0, [w111, w4, w0, w2, w1, w3, w5])
def w112 : W := 16878224368728811 * 2 ^ 54 + 18014398509481983
def s225 : State := (0, [w112, w4, w0, w2, w1, w3, w5])
def w113 : W := 71089561162475 * 2 ^ 54 + 2198956147711
def s226 : State := (0, [w113, w4, w0, w2, w1, w3, w5])
def w114 : W := 11843939273279488 * 2 ^ 54 + 3404088002743296
def s227 : State := (0, [w114, w4, w0, w2, w1, w3, w5])
def w115 : W := 4750588164177920 * 2 ^ 54 + 14610310442778624
def s228 : State := (1, [w115, w0, w2, w1, w3, w4])
def s229 : State := (0, [w115, w102, w0, w2, w1, w3, w4])
def s230 : State := (0, [w115, w5, w0, w2, w1, w3, w4])
def w116 : W := 18014398489555691 * 2 ^ 54 + 18014398506333183
def s231 : State := (0, [w116, w5, w0, w2, w1, w3, w4])
def w117 : W := 283696931271403 * 2 ^ 54 + 63960063
def s232 : State := (1, [w117, w0, w2, w1, w3, w4])
def s233 : State := (0, [w117, w102, w0, w2, w1, w3, w4])
def s234 : State := (0, [w117, w5, w0, w2, w1, w3, w4])
def w118 : W := 12980113394106368 * 2 ^ 54 + 3404087999594496
def s235 : State := (0, [w118, w5, w0, w2, w1, w3, w4])
def s236 : State := (1, [w85, w102, w1, w3, w4, w5])
def s237 : State := (0, [w85, w0, w102, w1, w3, w4, w5])
def s238 : State := (0, [w85, w2, w102, w1, w3, w4, w5])
def s239 : State := (0, [w86, w0, w102, w1, w3, w4, w5])
def s240 : State := (0, [w87, w2, w102, w1, w3, w4, w5])
def w119 : W := 13233023339787127 * 2 ^ 54 + 17776903997486079
def s241 : State := (0, [w119, w3, w102, w2, w1, w4, w5])
def w120 : W := 2204728095265 * 2 ^ 54 + 41798555267072
def s242 : State := (0, [w120, w3, w102, w2, w1, w4, w5])
def s243 : State := (0, [w27, w0, w102, w2, w1, w3, w4])
def s244 : State := (0, [w28, w0, w102, w2, w1, w3, w4])
def s245 : State := (0, [w49, w1, w102, w0, w3, w4, w5])
def w121 : W := 4679662156726312 * 2 ^ 54 + 13546398851121272
def s246 : State := (0, [w121, w1, w102, w0, w3, w4, w5])
def w122 : W := 17730706936382120 * 2 ^ 54 + 18014398502126584
def s247 : State := (0, [w122, w5, w102, w0, w1, w3, w4])
def w123 : W := 5378097832 * 2 ^ 54 + 59753464
def s248 : State := (0, [w123, w5, w102, w0, w1, w3, w4])
def s249 : State := (1, [w86, w0, w2, w1, w3, w4, w5])
def s250 : State := (0, [w0, w86, w2, w1, w3, w4, w5])
def s251 : State := (0, [w85, w86, w2, w1, w3, w4, w5])
def s252 : State := (0, [w102, w86, w0, w1, w3, w4, w5])
def s253 : State := (0, [w2, w86, w0, w1, w3, w4, w5])
def s254 : State := (0, [w12, w1, w0, w2, w3, w4, w5])
def w124 : W := 1490487707613127 * 2 ^ 54 + 4467999658360711
def s255 : State := (0, [w124, w1, w0, w2, w3, w4, w5])
def s256 : State := (0, [w55, w1, w0, w2, w3, w4, w5])
def w125 : W := 1206796154439556 * 2 ^ 54 + 3616856388538240
def s257 : State := (0, [w125, w1, w0, w2, w3, w4, w5])
def w126 : W := 281492194328642 * 2 ^ 54 + 844545193410567
def s258 : State := (0, [w126, w3, w0, w2, w1, w4, w5])
def w127 : W := 13233017970536791 * 2 ^ 54 + 17741703518630911
def s259 : State := (0, [w127, w3, w0, w2, w1, w4, w5])
def w128 : W := 2199358844929 * 2 ^ 54 + 6598076411904
def s260 : State := (0, [w128, w3, w0, w2, w1, w4, w5])
def w129 : W := 12949326417363220 * 2 ^ 54 + 16890560248808440
def s261 : State := (0, [w129, w3, w0, w2, w1, w4, w5])
def w130 : W := 283674037755904 * 2 ^ 54 + 851022004105216
def s262 : State := (0, [w130, w4, w0, w2, w1, w3, w5])
def w131 : W := 16807152322984003 * 2 ^ 54 + 18012320819051527
def s263 : State := (0, [w131, w4, w0, w2, w1, w3, w5])
def w132 : W := 17515417667 * 2 ^ 54 + 121265717255
def s264 : State := (0, [w132, w4, w0, w2, w1, w3, w5])
def w133 : W := 16523460769810432 * 2 ^ 54 + 17161177549229056
def s265 : State := (0, [w133, w4, w0, w2, w1, w3, w5])
def w134 : W := 0 * 2 ^ 54 + 851143265615872
def s266 : State := (0, [w134, w5, w0, w2, w1, w3, w4])
def w135 : W := 18014393111457859 * 2 ^ 54 + 18014398446579719
def s267 : State := (0, [w135, w5, w0, w2, w1, w3, w4])
def w136 : W := 283691553173571 * 2 ^ 54 + 4206599
def s268 : State := (0, [w136, w5, w0, w2, w1, w3, w4])
def w137 : W := 17730701558284288 * 2 ^ 54 + 17163255176757248
def s269 : State := (0, [w137, w5, w0, w2, w1, w3, w4])
def s270 : State := (0, [w85, w2, w86, w1, w3, w4, w5])
def s271 : State := (0, [w102, w0, w86, w1, w3, w4, w5])
def s272 : State := (1, [w87, w86, w1, w3, w4, w5])
def s273 : State := (0, [w87, w0, w86, w1, w3, w4, w5])
def s274 : State := (0, [w87, w2, w86, w1, w3, w4, w5])
def s275 : State := (0, [w119, w3, w86, w2, w1, w4, w5])
def s276 : State := (0, [w120, w3, w86, w2, w1, w4, w5])
def s277 : State := (0, [w27, w0, w86, w2, w1, w3, w4])
def s278 : State := (0, [w28, w0, w86, w2, w1, w3, w4])
def s279 : State := (0, [w103, w3, w86, w0, w1, w4, w5])
def s280 : State := (0, [w104, w3, w86, w0, w1, w4, w5])
def s281 : State := (1, [w87, w0, w2, w1, w3, w4, w5])
def s282 : State := (0, [w102, w87, w2, w1, w3, w4, w5])
def s283 : State := (0, [w0, w87, w2, w1, w3, w4, w5])
def s284 : State := (0, [w2, w87, w0, w1, w3, w4, w5])
def s285 : State := (0, [w85, w87, w0, w1, w3, w4, w5])
def s286 : State := (0, [w69, w1, w0, w2, w3, w4, w5])
def w138 : W := 5886457505847181 * 2 ^ 54 + 17128137141665695
def s287 : State := (0, [w138, w1, w0, w2, w3, w4, w5])
def s288 : State := (0, [w34, w1, w0, w2, w3, w4, w5])
def w139 : W := 1135869332821765 * 2 ^ 54 + 3404170417159687
def s289 : State := (0, [w139, w1, w0, w2, w3, w4, w5])
def w140 : W := 0 * 2 ^ 54 + 13512860491579800
def s290 : State := (0, [w140, w3, w0, w2, w1, w4, w5])
def w141 : W := 17981406784717278 * 2 ^ 54 + 17946211675145215
def s291 : State := (0, [w141, w3, w0, w2, w1, w4, w5])
def w142 : W := 4750588173025416 * 2 ^ 54 + 211106232926208
def s292 : State := (0, [w142, w3, w0, w2, w1, w4, w5])
def w143 : W := 13230818611691862 * 2 ^ 54 + 4222244950639207
def s293 : State := (0, [w143, w3, w0, w2, w1, w4, w5])
def w144 : W := 4679521496530944 * 2 ^ 54 + 13721905140203520
def s294 : State := (0, [w144, w4, w0, w2, w1, w3, w5])
def w145 : W := 16878201484060808 * 2 ^ 54 + 18014261137636760
def s295 : State := (0, [w145, w4, w0, w2, w1, w3, w5])
def w146 : W := 71066676494472 * 2 ^ 54 + 2061584302488
def s296 : State := (0, [w146, w4, w0, w2, w1, w3, w5])
def w147 : W := 12127613311035392 * 2 ^ 54 + 4290294413130752
def s297 : State := (0, [w147, w4, w0, w2, w1, w3, w5])
def w148 : W := 4750588164177920 * 2 ^ 54 + 13723966698946560
def s298 : State := (0, [w148, w5, w0, w2, w1, w3, w4])
def w149 : W := 17730701567131784 * 2 ^ 54 + 18014398467932568
def s299 : State := (1, [w149, w0, w2, w1, w3, w4])
def s300 : State := (0, [w149, w87, w0, w2, w1, w3, w4])
def s301 : State := (0, [w149, w5, w0, w2, w1, w3, w4])
def w150 : W := 8847496 * 2 ^ 54 + 25559448
def s302 : State := (0, [w150, w5, w0, w2, w1, w3, w4])
def w151 : W := 12980113394106368 * 2 ^ 54 + 4290431743426560
def s303 : State := (1, [w151, w0, w2, w1, w3, w4])
def s304 : State := (0, [w151, w87, w0, w2, w1, w3, w4])
def s305 : State := (0, [w151, w5, w0, w2, w1, w3, w4])
def s306 : State := (0, [w85, w0, w87, w1, w3, w4, w5])
def s307 : State := (0, [w102, w2, w87, w1, w3, w4, w5])
def s308 : State := (1, [w86, w87, w1, w3, w4, w5])
def s309 : State := (0, [w86, w0, w87, w1, w3, w4, w5])
def s310 : State := (0, [w86, w2, w87, w1, w3, w4, w5])
def s311 : State := (0, [w27, w0, w87, w2, w1, w3, w4])
def s312 : State := (0, [w28, w0, w87, w2, w1, w3, w4])
def s313 : State := (0, [w49, w1, w87, w0, w3, w4, w5])
def s314 : State := (0, [w121, w1, w87, w0, w3, w4, w5])
def s315 : State := (0, [w122, w5, w87, w0, w1, w3, w4])
def s316 : State := (0, [w123, w5, w87, w0, w1, w3, w4])
def w152 : W := 281492194328642 * 2 ^ 54 + 844545226965607
def s317 : State := (1, [w152, w0, w3, w1, w2, w4, w5])
def s318 : State := (0, [w152, w0, w3, w1, w2, w4, w5])
def s319 : State := (1, [w0, w3, w1, w2, w4, w5])
def s320 : State := (0, [w0, w152, w3, w1, w2, w4, w5])
def s321 : State := (0, [w0, w0, w3, w1, w2, w4, w5])
def s322 : State := (0, [w7, w0, w3, w1, w2, w4, w5])
def s323 : State := (0, [w120, w152, w3, w1, w2, w4, w5])
def s324 : State := (0, [w120, w0, w3, w1, w2, w4, w5])
def s325 : State := (0, [w152, w3, w0, w1, w2, w4, w5])
def s326 : State := (1, [w3, w0, w1, w2, w4, w5])
def s327 : State := (0, [w3, w152, w0, w1, w2, w4, w5])
def s328 : State := (0, [w3, w3, w0, w1, w2, w4, w5])
def s329 : State := (0, [w7, w3, w0, w1, w2, w4, w5])
def w153 : W := 12949326417363220 * 2 ^ 54 + 16890560215253400
def s330 : State := (0, [w153, w152, w0, w1, w2, w4, w5])
def s331 : State := (0, [w153, w3, w0, w1, w2, w4, w5])
def s332 : State := (0, [w14, w1, w0, w3, w2, w4, w5])
def w154 : W := 1488288617207751 * 2 ^ 54 + 4461402420821991
def s333 : State := (0, [w154, w1, w0, w3, w2, w4, w5])
def s334 : State := (0, [w57, w1, w0, w3, w2, w4, w5])
def w155 : W := 1206796422879109 * 2 ^ 54 + 3616857193856384
def s335 : State := (0, [w155, w1, w0, w3, w2, w4, w5])
def s336 : State := (0, [w90, w2, w0, w3, w1, w4, w5])
def w156 : W := 5032085736604394 * 2 ^ 54 + 14603712430326783
def s337 : State := (0, [w156, w2, w0, w3, w1, w4, w5])
def s338 : State := (0, [w126, w2, w0, w3, w1, w4, w5])
def w157 : W := 4750593542275752 * 2 ^ 54 + 13759167203361176
def s339 : State := (0, [w157, w2, w0, w3, w1, w4, w5])
def w158 : W := 281475014459392 * 2 ^ 54 + 844424967880704
def s340 : State := (0, [w158, w4, w0, w3, w1, w2, w5])
def w159 : W := 16807151987435586 * 2 ^ 54 + 18012319812419175
def s341 : State := (1, [w159, w0, w3, w1, w2, w5])
def s342 : State := (0, [w159, w152, w0, w3, w1, w2, w5])
def s343 : State := (0, [w159, w4, w0, w3, w1, w2, w5])
def w160 : W := 17179869250 * 2 ^ 54 + 120259084903
def s344 : State := (0, [w160, w4, w0, w3, w1, w2, w5])
def w161 : W := 16525659793106944 * 2 ^ 54 + 17167774585453568
def s345 : State := (1, [w161, w0, w3, w1, w2, w5])
def s346 : State := (0, [w161, w152, w0, w3, w1, w2, w5])
def s347 : State := (0, [w161, w4, w0, w3, w1, w2, w5])
def w162 : W := 0 * 2 ^ 54 + 844545189216256
def s348 : State := (0, [w162, w5, w0, w3, w1, w2, w4])
def w163 : W := 18012193752612930 * 2 ^ 54 + 18014398480122471
def s349 : State := (0, [w163, w5, w0, w3, w1, w2, w4])
def w164 : W := 281492194328642 * 2 ^ 54 + 37749351
def s350 : State := (0, [w164, w5, w0, w3, w1, w2, w4])
def w165 : W := 17730701558284288 * 2 ^ 54 + 17169853253156864
def s351 : State := (0, [w165, w5, w0, w3, w1, w2, w4])
def s352 : State := (1, [w119, w152, w1, w2, w4, w5])
def s353 : State := (0, [w119, w0, w152, w1, w2, w4, w5])
def s354 : State := (0, [w119, w3, w152, w1, w2, w4, w5])
def s355 : State := (0, [w120, w3, w152, w1, w2, w4, w5])
def s356 : State := (0, [w153, w0, w152, w1, w2, w4, w5])
def s357 : State := (0, [w27, w0, w152, w3, w1, w2, w4])
def s358 : State := (0, [w28, w0, w152, w3, w1, w2, w4])
def s359 : State := (0, [w103, w2, w152, w0, w1, w4, w5])
def w166 : W := 4750593542275752 * 2 ^ 54 + 246306711781376
def s360 : State := (0, [w166, w2, w152, w0, w1, w4, w5])
def s361 : State := (1, [w119, w0, w3, w1, w2, w4, w5])
def s362 : State := (0, [w0, w119, w3, w1, w2, w4, w5])
def s363 : State := (0, [w119, w0, w3, w1, w2, w4, w5])
def s364 : State := (0, [w153, w119, w3, w1, w2, w4, w5])
def s365 : State := (0, [w153, w0, w3, w1, w2, w4, w5])
def s366 : State := (0, [w3, w119, w0, w1, w2, w4, w5])
def s367 : State := (0, [w119, w3, w0, w1, w2, w4, w5])
def s368 : State := (0, [w120, w119, w0, w1, w2, w4, w5])
def s369 : State := (0, [w120, w3, w0, w1, w2, w4, w5])
def w167 : W := 1127072702927621 * 2 ^ 54 + 3379431405532039
def s370 : State := (0, [w167, w1, w0, w3, w2, w4, w5])
def s371 : State := (0, [w36, w1, w0, w3, w2, w4, w5])
def w168 : W := 12105950636859506 * 2 ^ 54 + 14397472591954040
def s372 : State := (0, [w168, w1, w0, w3, w2, w4, w5])
def s373 : State := (0, [w75, w1, w0, w3, w2, w4, w5])
def w169 : W := 5369250336 * 2 ^ 54 + 13548061003990008
def s374 : State := (1, [w169, w0, w3, w1, w4, w5])
def s375 : State := (0, [w169, w119, w0, w3, w1, w4, w5])
def s376 : State := (0, [w169, w2, w0, w3, w1, w4, w5])
def s377 : State := (0, [w108, w2, w0, w3, w1, w4, w5])
def w170 : W := 13233017970536791 * 2 ^ 54 + 4228842993496071
def s378 : State := (1, [w170, w0, w3, w1, w4, w5])
def s379 : State := (0, [w170, w119, w0, w3, w1, w4, w5])
def s380 : State := (0, [w170, w2, w0, w3, w1, w4, w5])
def s381 : State := (0, [w142, w2, w0, w3, w1, w4, w5])
def w171 : W := 12105623078477824 * 2 ^ 54 + 17774705041338368
def s382 : State := (0, [w171, w4, w0, w3, w1, w2, w5])
def w172 : W := 17934535068875639 * 2 ^ 54 + 18014398509481983
def s383 : State := (0, [w172, w4, w0, w3, w1, w2, w5])
def w173 : W := 1127400261309303 * 2 ^ 54 + 2198956147711
def s384 : State := (0, [w173, w4, w0, w3, w1, w2, w5])
def w174 : W := 4701511729088512 * 2 ^ 54 + 237494511995904
def s385 : State := (0, [w174, w4, w0, w3, w1, w2, w5])
def w175 : W := 12949326397440000 * 2 ^ 54 + 17776903930773504
def s386 : State := (1, [w175, w0, w3, w1, w2, w4])
def s387 : State := (0, [w175, w119, w0, w3, w1, w2, w4])
def s388 : State := (0, [w175, w5, w0, w3, w1, w2, w4])
def w176 : W := 18014398500631415 * 2 ^ 54 + 18014398509085695
def s389 : State := (0, [w176, w5, w0, w3, w1, w2, w4])
def w177 : W := 283696942347127 * 2 ^ 54 + 66712575
def s390 : State := (1, [w177, w0, w3, w1, w2, w4])
def s391 : State := (0, [w177, w119, w0, w3, w1, w2, w4])
def s392 : State := (0, [w177, w5, w0, w3, w1, w2, w4])
def w178 : W := 4781375160844288 * 2 ^ 54 + 237494511599616
def s393 : State := (0, [w178, w5, w0, w3, w1, w2, w4])
def s394 : State := (1, [w152, w119, w1, w2, w4, w5])
def s395 : State := (0, [w152, w0, w119, w1, w2, w4, w5])
def s396 : State := (0, [w152, w3, w119, w1, w2, w4, w5])
def s397 : State := (0, [w120, w0, w119, w1, w2, w4, w5])
def s398 : State := (0, [w153, w3, w119, w1, w2, w4, w5])
def s399 : State := (0, [w102, w2, w119, w3, w1, w4, w5])
def s400 : State := (0, [w86, w2, w119, w3, w1, w4, w5])
def s401 : State := (0, [w27, w0, w119, w3, w1, w2, w4])
def s402 : State := (0, [w28, w0, w119, w3, w1, w2, w4])
def w179 : W := 17934529364076886 * 2 ^ 54 + 18014381396721663
def s403 : State := (0, [w179, w4, w119, w0, w1, w2, w5])
def w180 : W := 1127394556510550 * 2 ^ 54 + 2181843387391
def s404 : State := (0, [w180, w4, w119, w0, w1, w2, w5])
def w181 : W := 18012193772536150 * 2 ^ 54 + 18014398508434431
def s405 : State := (0, [w181, w5, w119, w0, w1, w2, w4])
def w182 : W := 281492214251862 * 2 ^ 54 + 66061311
def s406 : State := (0, [w182, w5, w119, w0, w1, w2, w4])
def s407 : State := (1, [w120, w0, w3, w1, w2, w4, w5])
def s408 : State := (0, [w0, w120, w3, w1, w2, w4, w5])
def s409 : State := (0, [w152, w120, w3, w1, w2, w4, w5])
def s410 : State := (0, [w119, w120, w0, w1, w2, w4, w5])
def s411 : State := (0, [w3, w120, w0, w1, w2, w4, w5])
def s412 : State := (0, [w16, w1, w0, w3, w2, w4, w5])
def w183 : W := 1208996587042725 * 2 ^ 54 + 3658710782050183
def s413 : State := (0, [w183, w1, w0, w3, w2, w4, w5])
def s414 : State := (0, [w59, w1, w0, w3, w2, w4, w5])
def w184 : W := 1206791858947460 * 2 ^ 54 + 3616912226783111
def s415 : State := (0, [w184, w1, w0, w3, w2, w4, w5])
def s416 : State := (0, [w92, w2, w0, w3, w1, w4, w5])
def w185 : W := 4752792901120681 * 2 ^ 54 + 13765765313328120
def s417 : State := (0, [w185, w2, w0, w3, w1, w4, w5])
def s418 : State := (0, [w128, w2, w0, w3, w1, w4, w5])
def w186 : W := 4750588173025416 * 2 ^ 54 + 13723966758061048
def s419 : State := (0, [w186, w2, w0, w3, w1, w4, w5])
def w187 : W := 2199023296512 * 2 ^ 54 + 41781442506752
def s420 : State := (0, [w187, w4, w0, w3, w1, w2, w5])
def w188 : W := 16807140512365089 * 2 ^ 54 + 18012216666094592
def s421 : State := (0, [w188, w4, w0, w3, w1, w2, w5])
def w189 : W := 5704798753 * 2 ^ 54 + 17112760320
def s422 : State := (0, [w189, w4, w0, w3, w1, w2, w5])
def w190 : W := 16804935784269824 * 2 ^ 54 + 17970418110827520
def s423 : State := (0, [w190, w4, w0, w3, w1, w2, w5])
def w191 : W := 0 * 2 ^ 54 + 41798554615808
def s424 : State := (0, [w191, w5, w0, w3, w1, w2, w4])
def w192 : W := 17732906286379553 * 2 ^ 54 + 18014398443024384
def s425 : State := (0, [w192, w5, w0, w3, w1, w2, w4])
def w193 : W := 2204728095265 * 2 ^ 54 + 651264
def s426 : State := (0, [w193, w5, w0, w3, w1, w2, w4])
def w194 : W := 17730701558284288 * 2 ^ 54 + 17972599887757312
def s427 : State := (0, [w194, w5, w0, w3, w1, w2, w4])
def s428 : State := (0, [w152, w3, w120, w1, w2, w4, w5])
def s429 : State := (0, [w119, w0, w120, w1, w2, w4, w5])
def s430 : State := (1, [w153, w120, w1, w2, w4, w5])
def s431 : State := (0, [w153, w0, w120, w1, w2, w4, w5])
def s432 : State := (0, [w153, w3, w120, w1, w2, w4, w5])
def s433 : State := (0, [w102, w2, w120, w3, w1, w4, w5])
def s434 : State := (0, [w86, w2, w120, w3, w1, w4, w5])
def s435 : State := (0, [w27, w0, w120, w3, w1, w2, w4])
def s436 : State := (0, [w28, w0, w120, w3, w1, w2, w4])
def s437 : State := (0, [w103, w2, w120, w0, w1, w4, w5])
def s438 : State := (0, [w166, w2, w120, w0, w1, w4, w5])
def s439 : State := (1, [w153, w0, w3, w1, w2, w4, w5])
def s440 : State := (0, [w119, w153, w3, w1, w2, w4, w5])
def s441 : State := (0, [w0, w153, w3, w1, w2, w4, w5])
def s442 : State := (0, [w3, w153, w0, w1, w2, w4, w5])
def s443 : State := (0, [w152, w153, w0, w1, w2, w4, w5])
def s444 : State := (0, [w73, w1, w0, w3, w2, w4, w5])
def w195 : W := 13029054701246357 * 2 ^ 54 + 17128137141665695
def s445 : State := (0, [w195, w1, w0, w3, w2, w4, w5])
def s446 : State := (0, [w38, w1, w0, w3, w2, w4, w5])
def w196 : W := 79728283883137 * 2 ^ 54 + 237576926412295
def s447 : State := (0, [w196, w1, w0, w3, w2, w4, w5])
def s448 : State := (0, [w140, w2, w0, w3, w1, w4, w5])
def w197 : W := 17699919959638972 * 2 ^ 54 + 17136866960589816
def s449 : State := (0, [w197, w2, w0, w3, w1, w4, w5])
def s450 : State := (0, [w110, w2, w0, w3, w1, w4, w5])
def w198 : W := 4750593542275752 * 2 ^ 54 + 246306745336416
def s451 : State := (0, [w198, w2, w0, w3, w1, w4, w5])
def w199 : W := 11821949040721920 * 2 ^ 54 + 16888498630950912
def s452 : State := (0, [w199, w4, w0, w3, w1, w2, w5])
def w200 : W := 17934512184207636 * 2 ^ 54 + 18014261137636760
def s453 : State := (0, [w200, w4, w0, w3, w1, w2, w5])
def w201 : W := 1127377376641300 * 2 ^ 54 + 2061584302488
def s454 : State := (0, [w201, w4, w0, w3, w1, w2, w5])
def w202 : W := 4985185766844416 * 2 ^ 54 + 1123700922383360
def s455 : State := (0, [w202, w4, w0, w3, w1, w2, w5])
def w203 : W := 12949326397440000 * 2 ^ 54 + 16890560186941440
def s456 : State := (0, [w203, w5, w0, w3, w1, w2, w4])
def w204 : W := 17730701578207508 * 2 ^ 54 + 18014398470685080
def s457 : State := (1, [w204, w0, w3, w1, w2, w4])
def s458 : State := (0, [w204, w153, w0, w3, w1, w2, w4])
def s459 : State := (0, [w204, w5, w0, w3, w1, w2, w4])
def w205 : W := 19923220 * 2 ^ 54 + 28311960
def s460 : State := (0, [w205, w5, w0, w3, w1, w2, w4])
def w206 : W := 4781375160844288 * 2 ^ 54 + 1123838255431680
def s461 : State := (1, [w206, w0, w3, w1, w2, w4])
def s462 : State := (0, [w206, w153, w0, w3, w1, w2, w4])
def s463 : State := (0, [w206, w5, w0, w3, w1, w2, w4])
def s464 : State := (0, [w152, w0, w153, w1, w2, w4, w5])
def s465 : State := (0, [w119, w3, w153, w1, w2, w4, w5])
def s466 : State := (1, [w120, w153, w1, w2, w4, w5])
def s467 : State := (0, [w120, w0, w153, w1, w2, w4, w5])
def s468 : State := (0, [w120, w3, w153, w1, w2, w4, w5])
def s469 : State := (0, [w27, w0, w153, w3, w1, w2, w4])
def s470 : State := (0, [w28, w0, w153, w3, w1, w2, w4])
def s471 : State := (0, [w179, w4, w153, w0, w1, w2, w5])
def s472 : State := (0, [w180, w4, w153, w0, w1, w2, w5])
def s473 : State := (0, [w181, w5, w153, w0, w1, w2, w4])
def s474 : State := (0, [w182, w5, w153, w0, w1, w2, w4])
def w207 : W := 283674037755904 * 2 ^ 54 + 886206410387456
def s475 : State := (1, [w207, w0, w4, w1, w2, w3, w5])
def s476 : State := (0, [w207, w0, w4, w1, w2, w3, w5])
def s477 : State := (1, [w0, w4, w1, w2, w3, w5])
def s478 : State := (0, [w0, w207, w4, w1, w2, w3, w5])
def s479 : State := (0, [w0, w0, w4, w1, w2, w3, w5])
def s480 : State := (0, [w7, w0, w4, w1, w2, w3, w5])
def s481 : State := (0, [w48, w207, w4, w1, w2, w3, w5])
def s482 : State := (0, [w48, w0, w4, w1, w2, w3, w5])
def s483 : State := (0, [w207, w4, w0, w1, w2, w3, w5])
def s484 : State := (1, [w4, w0, w1, w2, w3, w5])
def s485 : State := (0, [w4, w207, w0, w1, w2, w3, w5])
def s486 : State := (0, [w4, w4, w0, w1, w2, w3, w5])
def s487 : State := (0, [w7, w4, w0, w1, w2, w3, w5])
def w208 : W := 16523460769810432 * 2 ^ 54 + 17125993142946816
def s488 : State := (0, [w208, w207, w0, w1, w2, w3, w5])
def s489 : State := (0, [w208, w4, w0, w1, w2, w3, w5])
def s490 : State := (0, [w18, w1, w0, w4, w2, w3, w5])
def w209 : W := 1490470460635013 * 2 ^ 54 + 4503132323184519
def s491 : State := (0, [w209, w1, w0, w4, w2, w3, w5])
def s492 : State := (0, [w61, w1, w0, w4, w2, w3, w5])
def w210 : W := 1206796422879109 * 2 ^ 54 + 3616925912797063
def s493 : State := (0, [w210, w1, w0, w4, w2, w3, w5])
def s494 : State := (0, [w94, w2, w0, w4, w1, w3, w5])
def w211 : W := 5034267580031656 * 2 ^ 54 + 14610189241021432
def s495 : State := (0, [w211, w2, w0, w4, w1, w3, w5])
def s496 : State := (0, [w130, w2, w0, w4, w1, w3, w5])
def w212 : W := 4750593542275752 * 2 ^ 54 + 13723982830633976
def s497 : State := (0, [w212, w2, w0, w4, w1, w3, w5])
def s498 : State := (0, [w158, w3, w0, w4, w1, w2, w5])
def w213 : W := 13233017634988374 * 2 ^ 54 + 17776886884725759
def s499 : State := (1, [w213, w0, w4, w1, w2, w5])
def s500 : State := (0, [w213, w207, w0, w4, w1, w2, w5])
def s501 : State := (0, [w213, w3, w0, w4, w1, w2, w5])
def s502 : State := (0, [w187, w3, w0, w4, w1, w2, w5])
def w214 : W := 12949343597232470 * 2 ^ 54 + 16890680474338303
def s503 : State := (1, [w214, w0, w4, w1, w2, w5])
def s504 : State := (0, [w214, w207, w0, w4, w1, w2, w5])
def s505 : State := (0, [w214, w3, w0, w4, w1, w2, w5])
def w215 : W := 0 * 2 ^ 54 + 886206371987456
def s506 : State := (0, [w215, w5, w0, w4, w1, w2, w3])
def w216 : W := 18014375596040192 * 2 ^ 54 + 18014398480773120
def s507 : State := (0, [w216, w5, w0, w4, w1, w2, w3])
def w217 : W := 283674037755904 * 2 ^ 54 + 38400000
def s508 : State := (0, [w217, w5, w0, w4, w1, w2, w3])
def w218 : W := 17730701558284288 * 2 ^ 54 + 17128192070385664
def s509 : State := (0, [w218, w5, w0, w4, w1, w2, w3])
def s510 : State := (1, [w47, w207, w1, w2, w3, w5])
def s511 : State := (0, [w47, w0, w207, w1, w2, w3, w5])
def s512 : State := (0, [w47, w4, w207, w1, w2, w3, w5])
def s513 : State := (0, [w48, w4, w207, w1, w2, w3, w5])
def s514 : State := (0, [w208, w0, w207, w1, w2, w3, w5])
def s515 : State := (0, [w27, w0, w207, w4, w1, w2, w3])
def s516 : State := (0, [w28, w0, w207, w4, w1, w2, w3])
def s517 : State := (0, [w29, w1, w207, w0, w2, w3, w5])
def w219 : W := 1206796422879109 * 2 ^ 54 + 1731677127559
def s518 : State := (0, [w219, w1, w207, w0, w2, w3, w5])
def s519 : State := (1, [w47, w0, w4, w1, w2, w3, w5])
def s520 : State := (0, [w0, w47, w4, w1, w2, w3, w5])
def s521 : State := (0, [w47, w0, w4, w1, w2, w3, w5])
def s522 : State := (0, [w208, w47, w4, w1, w2, w3, w5])
def s523 : State := (0, [w208, w0, w4, w1, w2, w3, w5])
def s524 : State := (0, [w4, w47, w0, w1, w2, w3, w5])
def s525 : State := (0, [w47, w4, w0, w1, w2, w3, w5])
def s526 : State := (0, [w48, w47, w0, w1, w2, w3, w5])
def s527 : State := (0, [w48, w4, w0, w1, w2, w3, w5])
def w220 : W := 4563931649 * 2 ^ 54 + 3615276650085895
def s528 : State := (1, [w220, w0, w4, w2, w3, w5])
def s529 : State := (0, [w220, w47, w0, w4, w2, w3, w5])
def s530 : State := (0, [w220, w1, w0, w4, w2, w3, w5])
def s531 : State := (0, [w40, w1, w0, w4, w2, w3, w5])
def w221 : W := 16807153128302690 * 2 ^ 54 + 14397060275093600
def s532 : State := (1, [w221, w0, w4, w2, w3, w5])
def s533 : State := (0, [w221, w47, w0, w4, w2, w3, w5])
def s534 : State := (0, [w221, w1, w0, w4, w2, w3, w5])
def s535 : State := (0, [w79, w1, w0, w4, w2, w3, w5])
def w222 : W := 4679526865781280 * 2 ^ 54 + 13757105652613728
def s536 : State := (0, [w222, w2, w0, w4, w1, w3, w5])
def s537 : State := (0, [w112, w2, w0, w4, w1, w3, w5])
def w223 : W := 12127630826453059 * 2 ^ 54 + 4255231272565767
def s538 : State := (0, [w223, w2, w0, w4, w1, w3, w5])
def s539 : State := (0, [w146, w2, w0, w4, w1, w3, w5])
def w224 : W := 12103441235050562 * 2 ^ 54 + 17733043857916519
def s540 : State := (0, [w224, w3, w0, w4, w1, w2, w5])
def s541 : State := (0, [w172, w3, w0, w4, w1, w2, w5])
def w225 : W := 4703716457183777 * 2 ^ 54 + 279293067262976
def s542 : State := (0, [w225, w3, w0, w4, w1, w2, w5])
def s543 : State := (0, [w201, w3, w0, w4, w1, w2, w5])
def w226 : W := 16523460742217728 * 2 ^ 54 + 18012336858071040
def s544 : State := (1, [w226, w0, w4, w1, w2, w3])
def s545 : State := (0, [w226, w47, w0, w4, w1, w2, w3])
def s546 : State := (0, [w226, w5, w0, w4, w1, w2, w3])
def w227 : W := 18014398508300899 * 2 ^ 54 + 18014398509481575
def s547 : State := (0, [w227, w5, w0, w4, w1, w2, w3])
def w228 : W := 283696950016611 * 2 ^ 54 + 67108455
def s548 : State := (1, [w228, w0, w4, w1, w2, w3])
def s549 : State := (0, [w228, w47, w0, w4, w1, w2, w3])
def s550 : State := (0, [w228, w5, w0, w4, w1, w2, w3])
def w229 : W := 1207240816066560 * 2 ^ 54 + 2061584302080
def s551 : State := (0, [w229, w5, w0, w4, w1, w2, w3])
def s552 : State := (1, [w207, w47, w1, w2, w3, w5])
def s553 : State := (0, [w207, w0, w47, w1, w2, w3, w5])
def s554 : State := (0, [w207, w4, w47, w1, w2, w3, w5])
def s555 : State := (0, [w48, w0, w47, w1, w2, w3, w5])
def s556 : State := (0, [w208, w4, w47, w1, w2, w3, w5])
def s557 : State := (0, [w26, w1, w47, w4, w2, w3, w5])
def s558 : State := (0, [w8, w1, w47, w4, w2, w3, w5])
def s559 : State := (0, [w27, w0, w47, w4, w1, w2, w3])
def s560 : State := (0, [w28, w0, w47, w4, w1, w2, w3])
def s561 : State := (0, [w179, w3, w47, w0, w1, w2, w5])
def w230 : W := 4703710752385024 * 2 ^ 54 + 279275954502656
def s562 : State := (0, [w230, w3, w47, w0, w1, w2, w5])
def w231 : W := 18014375623632896 * 2 ^ 54 + 18014398509480960
def s563 : State := (0, [w231, w5, w47, w0, w1, w2, w3])
def w232 : W := 283674065348608 * 2 ^ 54 + 67107840
def s564 : State := (0, [w232, w5, w47, w0, w1, w2, w3])
def s565 : State := (1, [w48, w0, w4, w1, w2, w3, w5])
def s566 : State := (0, [w0, w48, w4, w1, w2, w3, w5])
def s567 : State := (0, [w207, w48, w4, w1, w2, w3, w5])
def s568 : State := (0, [w47, w48, w0, w1, w2, w3, w5])
def s569 : State := (0, [w4, w48, w0, w1, w2, w3, w5])
def s570 : State := (0, [w20, w1, w0, w4, w2, w3, w5])
def w233 : W := 1206814743615463 * 2 ^ 54 + 3616980879687655
def s571 : State := (0, [w233, w1, w0, w4, w2, w3, w5])
def s572 : State := (0, [w63, w1, w0, w4, w2, w3, w5])
def w234 : W := 1206791858947460 * 2 ^ 54 + 3616843507842432
def s573 : State := (0, [w234, w1, w0, w4, w2, w3, w5])
def s574 : State := (0, [w96, w2, w0, w4, w1, w3, w5])
def w235 : W := 4750611057693419 * 2 ^ 54 + 13759288502633471
def s575 : State := (0, [w235, w2, w0, w4, w1, w3, w5])
def s576 : State := (0, [w132, w2, w0, w4, w1, w3, w5])
def w236 : W := 4750588173025416 * 2 ^ 54 + 13759151130788248
def s577 : State := (0, [w236, w2, w0, w4, w1, w3, w5])
def s578 : State := (0, [w160, w3, w0, w4, w1, w2, w5])
def w237 : W := 13230824316490615 * 2 ^ 54 + 17735122554979327
def s579 : State := (0, [w237, w3, w0, w4, w1, w2, w5])
def s580 : State := (0, [w189, w3, w0, w4, w1, w2, w5])
def w238 : W := 13230801431822612 * 2 ^ 54 + 17734985183134104
def s581 : State := (0, [w238, w3, w0, w4, w1, w2, w5])
def w239 : W := 0 * 2 ^ 54 + 137371844608
def s582 : State := (0, [w239, w5, w0, w4, w1, w2, w3])
def w240 : W := 17730724442952291 * 2 ^ 54 + 18014398442373735
def s583 : State := (0, [w240, w5, w0, w4, w1, w2, w3])
def w241 : W := 22884668003 * 2 ^ 54 + 615
def s584 : State := (0, [w241, w5, w0, w4, w1, w2, w3])
def w242 : W := 17730701558284288 * 2 ^ 54 + 18014261070528512
def s585 : State := (0, [w242, w5, w0, w4, w1, w2, w3])
def s586 : State := (0, [w207, w4, w48, w1, w2, w3, w5])
def s587 : State := (0, [w47, w0, w48, w1, w2, w3, w5])
def s588 : State := (1, [w208, w48, w1, w2, w3, w5])
def s589 : State := (0, [w208, w0, w48, w1, w2, w3, w5])
def s590 : State := (0, [w208, w4, w48, w1, w2, w3, w5])
def s591 : State := (0, [w26, w1, w48, w4, w2, w3, w5])
def s592 : State := (0, [w8, w1, w48, w4, w2, w3, w5])
def s593 : State := (0, [w27, w0, w48, w4, w1, w2, w3])
def s594 : State := (0, [w28, w0, w48, w4, w1, w2, w3])
def s595 : State := (0, [w29, w1, w48, w0, w2, w3, w5])
def s596 : State := (0, [w219, w1, w48, w0, w2, w3, w5])
def s597 : State := (1, [w208, w0, w4, w1, w2, w3, w5])
def s598 : State := (0, [w47, w208, w4, w1, w2, w3, w5])
def s599 : State := (0, [w0, w208, w4, w1, w2, w3, w5])
def s600 : State := (0, [w4, w208, w0, w1, w2, w3, w5])
def s601 : State := (0, [w207, w208, w0, w1, w2, w3, w5])
def s602 : State := (0, [w77, w1, w0, w4, w2, w3, w5])
def w243 : W := 17730257192689541 * 2 ^ 54 + 17127724824805255
def s603 : State := (0, [w243, w1, w0, w4, w2, w3, w5])
def s604 : State := (0, [w42, w1, w0, w4, w2, w3, w5])
def w244 : W := 1206796422879109 * 2 ^ 54 + 1731681858439
def s605 : State := (0, [w244, w1, w0, w4, w2, w3, w5])
def s606 : State := (0, [w144, w2, w0, w4, w1, w3, w5])
def w245 : W := 16594532815555240 * 2 ^ 54 + 17163255239659512
def s607 : State := (0, [w245, w2, w0, w4, w1, w3, w5])
def s608 : State := (0, [w114, w2, w0, w4, w1, w3, w5])
def w246 : W := 71072045744808 * 2 ^ 54 + 37262096712696
def s609 : State := (0, [w246, w2, w0, w4, w1, w3, w5])
def s610 : State := (0, [w199, w3, w0, w4, w1, w2, w5])
def w247 : W := 17932330340780374 * 2 ^ 54 + 17972599954214911
def s611 : State := (0, [w247, w3, w0, w4, w1, w2, w5])
def s612 : State := (0, [w174, w3, w0, w4, w1, w2, w5])
def w248 : W := 1408869570969942 * 2 ^ 54 + 846606811268095
def s613 : State := (0, [w248, w3, w0, w4, w1, w2, w5])
def w249 : W := 16523460742217728 * 2 ^ 54 + 17125993114238976
def s614 : State := (0, [w249, w5, w0, w4, w1, w2, w3])
def w250 : W := 17730701585876992 * 2 ^ 54 + 18014398471080960
def s615 : State := (1, [w250, w0, w4, w1, w2, w3])
def s616 : State := (0, [w250, w208, w0, w4, w1, w2, w3])
def s617 : State := (0, [w250, w5, w0, w4, w1, w2, w3])
def w251 : W := 27592704 * 2 ^ 54 + 28707840
def s618 : State := (0, [w251, w5, w0, w4, w1, w2, w3])
def w252 : W := 1207240816066560 * 2 ^ 54 + 888405328134144
def s619 : State := (1, [w252, w0, w4, w1, w2, w3])
def s620 : State := (0, [w252, w208, w0, w4, w1, w2, w3])
def s621 : State := (0, [w252, w5, w0, w4, w1, w2, w3])
def s622 : State := (0, [w207, w0, w208, w1, w2, w3, w5])
def s623 : State := (0, [w47, w4, w208, w1, w2, w3, w5])
def s624 : State := (1, [w48, w208, w1, w2, w3, w5])
def s625 : State := (0, [w48, w0, w208, w1, w2, w3, w5])
def s626 : State := (0, [w48, w4, w208, w1, w2, w3, w5])
def s627 : State := (0, [w27, w0, w208, w4, w1, w2, w3])
def s628 : State := (0, [w28, w0, w208, w4, w1, w2, w3])
def s629 : State := (0, [w179, w3, w208, w0, w1, w2, w5])
def s630 : State := (0, [w230, w3, w208, w0, w1, w2, w5])
def s631 : State := (0, [w231, w5, w208, w0, w1, w2, w3])
def s632 : State := (0, [w232, w5, w208, w0, w1, w2, w3])
def s633 : State := (2, [w27, w0, w1, w2, w3, w4])
def s634 : State := (1, [w27, w0, w1, w2, w3, w4])
def s635 : State := (0, [w27, w27, w0, w1, w2, w3, w4])
def s636 : State := (1, [w0, w27, w1, w2, w3, w4])
def s637 : State := (0, [w0, w27, w0, w1, w2, w3, w4])
def s638 : State := (0, [w7, w27, w0, w1, w2, w3, w4])
def s639 : State := (1, [w28, w27, w1, w2, w3, w4])
def s640 : State := (1, [w28, w0, w1, w2, w3, w4])
def s641 : State := (0, [w28, w27, w0, w1, w2, w3, w4])
def s642 : State := (0, [w22, w27, w1, w0, w2, w3, w4])
def w253 : W := 1206796422879109 * 2 ^ 54 + 4503187251675015
def s643 : State := (1, [w253, w27, w0, w2, w3, w4])
def s644 : State := (0, [w253, w27, w1, w0, w2, w3, w4])
def s645 : State := (0, [w65, w27, w1, w0, w2, w3, w4])
def w254 : W := 1206796422879109 * 2 ^ 54 + 3616843507842951
def s646 : State := (1, [w254, w27, w0, w2, w3, w4])
def s647 : State := (0, [w254, w27, w1, w0, w2, w3, w4])
def s648 : State := (0, [w98, w27, w2, w0, w1, w3, w4])
def w255 : W := 4750593542275752 * 2 ^ 54 + 14610310502532088
def s649 : State := (1, [w255, w27, w0, w1, w3, w4])
def s650 : State := (0, [w255, w27, w2, w0, w1, w3, w4])
def s651 : State := (0, [w134, w27, w2, w0, w1, w3, w4])
def w256 : W := 4750593542275752 * 2 ^ 54 + 13723966758700024
def s652 : State := (1, [w256, w27, w0, w1, w3, w4])
def s653 : State := (0, [w256, w27, w2, w0, w1, w3, w4])
def s654 : State := (0, [w162, w27, w3, w0, w1, w2, w4])
def w257 : W := 13230818611691862 * 2 ^ 54 + 17776903996834815
def s655 : State := (1, [w257, w27, w0, w1, w2, w4])
def s656 : State := (0, [w257, w27, w3, w0, w1, w2, w4])
def s657 : State := (0, [w191, w27, w3, w0, w1, w2, w4])
def w258 : W := 13230818611691862 * 2 ^ 54 + 16890560253002751
def s658 : State := (1, [w258, w27, w0, w1, w2, w4])
def s659 : State := (0, [w258, w27, w3, w0, w1, w2, w4])
def s660 : State := (0, [w215, w27, w4, w0, w1, w2, w3])
def w259 : W := 16807134807566336 * 2 ^ 54 + 18012336925178880
def s661 : State := (1, [w259, w27, w0, w1, w2, w3])
def s662 : State := (0, [w259, w27, w4, w0, w1, w2, w3])
def s663 : State := (0, [w239, w27, w4, w0, w1, w2, w3])
def w260 : W := 16807134807566336 * 2 ^ 54 + 17125993181346816
def s664 : State := (1, [w260, w27, w0, w1, w2, w3])
def s665 : State := (0, [w260, w27, w4, w0, w1, w2, w3])
def s666 : State := (0, [w6, w0, w1, w27, w2, w3, w4])
def s667 : State := (0, [w26, w0, w1, w27, w2, w3, w4])
def s668 : State := (0, [w8, w0, w1, w27, w2, w3, w4])
def s669 : State := (0, [w9, w0, w1, w27, w2, w3, w4])
def s670 : State := (0, [w85, w0, w2, w27, w1, w3, w4])
def s671 : State := (0, [w102, w0, w2, w27, w1, w3, w4])
def s672 : State := (0, [w86, w0, w2, w27, w1, w3, w4])
def s673 : State := (0, [w87, w0, w2, w27, w1, w3, w4])
def s674 : State := (0, [w152, w0, w3, w27, w1, w2, w4])
def s675 : State := (0, [w119, w0, w3, w27, w1, w2, w4])
def s676 : State := (0, [w120, w0, w3, w27, w1, w2, w4])
def s677 : State := (0, [w153, w0, w3, w27, w1, w2, w4])
def s678 : State := (0, [w207, w0, w4, w27, w1, w2, w3])
def s679 : State := (0, [w47, w0, w4, w27, w1, w2, w3])
def s680 : State := (0, [w48, w0, w4, w27, w1, w2, w3])
def s681 : State := (0, [w208, w0, w4, w27, w1, w2, w3])
def w261 : W := 70931385549440 * 2 ^ 54 + 212768385794944
def s682 : State := (0, [w261, w1, w2, w27, w0, w3, w4])
def s683 : State := (0, [w49, w1, w2, w27, w0, w3, w4])
def s684 : State := (0, [w50, w1, w2, w27, w0, w3, w4])
def s685 : State := (0, [w121, w1, w2, w27, w0, w3, w4])
def w262 : W := 1127068138995972 * 2 ^ 54 + 3379417714787207
def s686 : State := (0, [w262, w1, w3, w27, w0, w2, w4])
def w263 : W := 13310546895574999 * 2 ^ 54 + 17972613644959743
def s687 : State := (0, [w263, w1, w3, w27, w0, w2, w4])
def w264 : W := 79728283883137 * 2 ^ 54 + 237508202740736
def s688 : State := (0, [w264, w1, w3, w27, w0, w2, w4])
def w265 : W := 12103750472695890 * 2 ^ 54 + 14355687727431800
def s689 : State := (0, [w265, w1, w3, w27, w0, w2, w4])
def s690 : State := (0, [w29, w1, w4, w27, w0, w2, w3])
def w266 : W := 18013931230445445 * 2 ^ 54 + 18013931230461831
def s691 : State := (0, [w266, w1, w4, w27, w0, w2, w3])
def s692 : State := (0, [w219, w1, w4, w27, w0, w2, w3])
def s693 : State := (0, [w30, w1, w4, w27, w0, w2, w3])
def s694 : State := (0, [w103, w2, w3, w27, w0, w1, w4])
def w267 : W := 17981412153967614 * 2 ^ 54 + 17981412154000383
def s695 : State := (0, [w267, w2, w3, w27, w0, w1, w4])
def s696 : State := (0, [w166, w2, w3, w27, w0, w1, w4])
def s697 : State := (0, [w104, w2, w3, w27, w0, w1, w4])
def w268 : W := 4679521496530944 * 2 ^ 54 + 13757089546485760
def s698 : State := (0, [w268, w2, w4, w27, w0, w1, w3])
def w269 : W := 16878206853311144 * 2 ^ 54 + 18014277243764728
def s699 : State := (0, [w269, w2, w4, w27, w0, w1, w3])
def w270 : W := 71072045744808 * 2 ^ 54 + 2077690430456
def s700 : State := (0, [w270, w2, w4, w27, w0, w1, w3])
def w271 : W := 12127613311035392 * 2 ^ 54 + 4255110006848512
def s701 : State := (0, [w271, w2, w4, w27, w0, w1, w3])
def w272 : W := 12103424055181312 * 2 ^ 54 + 17732923598831616
def s702 : State := (0, [w272, w3, w4, w27, w0, w1, w2])
def s703 : State := (0, [w179, w3, w4, w27, w0, w1, w2])
def s704 : State := (0, [w180, w3, w4, w27, w0, w1, w2])
def s705 : State := (0, [w230, w3, w4, w27, w0, w1, w2])
def s706 : State := (1, [w27, w0, w5, w1, w2, w3, w4])
def s707 : State := (0, [w27, w0, w5, w1, w2, w3, w4])
def s708 : State := (1, [w0, w5, w1, w2, w3, w4])
def s709 : State := (0, [w0, w27, w5, w1, w2, w3, w4])
def s710 : State := (0, [w0, w0, w5, w1, w2, w3, w4])
def s711 : State := (0, [w7, w0, w5, w1, w2, w3, w4])
def s712 : State := (0, [w28, w27, w5, w1, w2, w3, w4])
def s713 : State := (0, [w28, w0, w5, w1, w2, w3, w4])
def s714 : State := (0, [w27, w5, w0, w1, w2, w3, w4])
def s715 : State := (1, [w5, w0, w1, w2, w3, w4])
def s716 : State := (0, [w5, w27, w0, w1, w2, w3, w4])
def s717 : State := (0, [w5, w5, w0, w1, w2, w3, w4])
def s718 : State := (0, [w7, w5, w0, w1, w2, w3, w4])
def w273 : W := 17730701558284288 * 2 ^ 54 + 17128054698541056
def s719 : State := (0, [w273, w27, w0, w1, w2, w3, w4])
def s720 : State := (0, [w273, w5, w0, w1, w2, w3, w4])
def s721 : State := (0, [w22, w1, w0, w5, w2, w3, w4])
def s722 : State := (1, [w253, w0, w5, w2, w3, w4])
def s723 : State := (0, [w253, w27, w0, w5, w2, w3, w4])
def s724 : State := (0, [w253, w1, w0, w5, w2, w3, w4])
def s725 : State := (0, [w65, w1, w0, w5, w2, w3, w4])
def s726 : State := (1, [w254, w0, w5, w2, w3, w4])
def s727 : State := (0, [w254, w27, w0, w5, w2, w3, w4])
def s728 : State := (0, [w254, w1, w0, w5, w2, w3, w4])
def s729 : State := (0, [w98, w2, w0, w5, w1, w3, w4])
def s730 : State := (1, [w255, w0, w5, w1, w3, w4])
def s731 : State := (0, [w255, w27, w0, w5, w1, w3, w4])
def s732 : State := (0, [w255, w2, w0, w5, w1, w3, w4])
def s733 : State := (0, [w134, w2, w0, w5, w1, w3, w4])
def s734 : State := (1, [w256, w0, w5, w1, w3, w4])
def s735 : State := (0, [w256, w27, w0, w5, w1, w3, w4])
def s736 : State := (0, [w256, w2, w0, w5, w1, w3, w4])
def s737 : State := (0, [w162, w3, w0, w5, w1, w2, w4])
def s738 : State := (1, [w257, w0, w5, w1, w2, w4])
def s739 : State := (0, [w257, w27, w0, w5, w1, w2, w4])
def s740 : State := (0, [w257, w3, w0, w5, w1, w2, w4])
def s741 : State := (0, [w191, w3, w0, w5, w1, w2, w4])
def s742 : State := (1, [w258, w0, w5, w1, w2, w4])
def s743 : State := (0, [w258, w27, w0, w5, w1, w2, w4])
def s744 : State := (0, [w258, w3, w0, w5, w1, w2, w4])
def s745 : State := (0, [w215, w4, w0, w5, w1, w2, w3])
def s746 : State := (1, [w259, w0, w5, w1, w2, w3])
def s747 : State := (0, [w259, w27, w0, w5, w1, w2, w3])
def s748 : State := (0, [w259, w4, w0, w5, w1, w2, w3])
def s749 : State := (0, [w239, w4, w0, w5, w1, w2, w3])
def s750 : State := (1, [w260, w0, w5, w1, w2, w3])
def s751 : State := (0, [w260, w27, w0, w5, w1, w2, w3])
def s752 : State := (0, [w260, w4, w0, w5, w1, w2, w3])
def s753 : State := (0, [w27, w0, w27, w1, w2, w3, w4])
def w274 : W := 18014398480708195 * 2 ^ 54 + 18014398480773735
def s754 : State := (1, [w274, w27, w1, w2, w3, w4])
def s755 : State := (0, [w274, w0, w27, w1, w2, w3, w4])
def s756 : State := (0, [w274, w5, w27, w1, w2, w3, w4])
def s757 : State := (0, [w28, w0, w27, w1, w2, w3, w4])
def s758 : State := (0, [w28, w5, w27, w1, w2, w3, w4])
def s759 : State := (0, [w273, w0, w27, w1, w2, w3, w4])
def w275 : W := 1206791857766400 * 2 ^ 54 + 3616925909254144
def s760 : State := (0, [w275, w1, w27, w0, w2, w3, w4])
def s761 : State := (0, [w51, w1, w27, w0, w2, w3, w4])
def w276 : W := 16523909700517888 * 2 ^ 54 + 14397472533118976
def s762 : State := (0, [w276, w1, w27, w0, w2, w3, w4])
def s763 : State := (0, [w52, w1, w27, w0, w2, w3, w4])
def w277 : W := 4750588164177920 * 2 ^ 54 + 13759167177162752
def s764 : State := (0, [w277, w2, w27, w0, w1, w3, w4])
def s765 : State := (0, [w122, w2, w27, w0, w1, w3, w4])
def w278 : W := 12980113394106368 * 2 ^ 54 + 4255231265210368
def s766 : State := (0, [w278, w2, w27, w0, w1, w3, w4])
def s767 : State := (0, [w123, w2, w27, w0, w1, w3, w4])
def w279 : W := 12949326397440000 * 2 ^ 54 + 17735105376157696
def s768 : State := (0, [w279, w3, w27, w0, w1, w2, w4])
def s769 : State := (0, [w181, w3, w27, w0, w1, w2, w4])
def w280 : W := 4781375160844288 * 2 ^ 54 + 279293066215424
def s770 : State := (0, [w280, w3, w27, w0, w1, w2, w4])
def s771 : State := (0, [w182, w3, w27, w0, w1, w2, w4])
def w281 : W := 16523460742217728 * 2 ^ 54 + 18012199486226432
def s772 : State := (0, [w281, w4, w27, w0, w1, w2, w3])
def s773 : State := (0, [w231, w4, w27, w0, w1, w2, w3])
def w282 : W := 1207240816066560 * 2 ^ 54 + 2198956146688
def s774 : State := (0, [w282, w4, w27, w0, w1, w2, w3])
def s775 : State := (0, [w232, w4, w27, w0, w1, w2, w3])
def s776 : State := (1, [w274, w0, w5, w1, w2, w3, w4])
def s777 : State := (0, [w0, w274, w5, w1, w2, w3, w4])
def s778 : State := (0, [w274, w0, w5, w1, w2, w3, w4])
def s779 : State := (0, [w273, w274, w5, w1, w2, w3, w4])
def s780 : State := (0, [w273, w0, w5, w1, w2, w3, w4])
def s781 : State := (0, [w5, w274, w0, w1, w2, w3, w4])
def s782 : State := (0, [w274, w5, w0, w1, w2, w3, w4])
def s783 : State := (0, [w28, w274, w0, w1, w2, w3, w4])
def s784 : State := (0, [w28, w5, w0, w1, w2, w3, w4])
def w283 : W := 1206796421698049 * 2 ^ 54 + 3616925913985543
def s785 : State := (0, [w283, w1, w0, w5, w2, w3, w4])
def s786 : State := (0, [w44, w1, w0, w5, w2, w3, w4])
def w284 : W := 16807602059010146 * 2 ^ 54 + 14397472566788192
def s787 : State := (0, [w284, w1, w0, w5, w2, w3, w4])
def s788 : State := (0, [w83, w1, w0, w5, w2, w3, w4])
def w285 : W := 4750593533428256 * 2 ^ 54 + 13759167211356768
def s789 : State := (0, [w285, w2, w0, w5, w1, w3, w4])
def s790 : State := (0, [w116, w2, w0, w5, w1, w3, w4])
def w286 : W := 13263804947279939 * 2 ^ 54 + 4255231269416967
def s791 : State := (0, [w286, w2, w0, w5, w1, w3, w4])
def s792 : State := (0, [w150, w2, w0, w5, w1, w3, w4])
def w287 : W := 13230818591768642 * 2 ^ 54 + 17735105413907047
def s793 : State := (0, [w287, w3, w0, w5, w1, w2, w4])
def s794 : State := (0, [w176, w3, w0, w5, w1, w2, w4])
def w288 : W := 4783579888939553 * 2 ^ 54 + 279293066866688
def s795 : State := (0, [w288, w3, w0, w5, w1, w2, w4])
def s796 : State := (0, [w205, w3, w0, w5, w1, w2, w4])
def w289 : W := 16807134779973632 * 2 ^ 54 + 18012199524626432
def s797 : State := (0, [w289, w4, w0, w5, w1, w2, w3])
def s798 : State := (0, [w227, w4, w0, w5, w1, w2, w3])
def w290 : W := 1207263700734563 * 2 ^ 54 + 2198956147303
def s799 : State := (0, [w290, w4, w0, w5, w1, w2, w3])
def s800 : State := (0, [w251, w4, w0, w5, w1, w2, w3])
def s801 : State := (1, [w27, w274, w1, w2, w3, w4])
def s802 : State := (0, [w27, w0, w274, w1, w2, w3, w4])
def s803 : State := (0, [w27, w5, w274, w1, w2, w3, w4])
def s804 : State := (0, [w28, w0, w274, w1, w2, w3, w4])
def s805 : State := (0, [w273, w5, w274, w1, w2, w3, w4])
def s806 : State := (2, [w28, w0, w1, w2, w3, w4])
def s807 : State := (0, [w28, w28, w0, w1, w2, w3, w4])
def s808 : State := (1, [w0, w28, w1, w2, w3, w4])
def s809 : State := (0, [w0, w28, w0, w1, w2, w3, w4])
def s810 : State := (0, [w7, w28, w0, w1, w2, w3, w4])
def s811 : State := (1, [w27, w28, w1, w2, w3, w4])
def s812 : State := (0, [w27, w28, w0, w1, w2, w3, w4])
def s813 : State := (0, [w24, w28, w1, w0, w2, w3, w4])
def w291 : W := 1490488781371367 * 2 ^ 54 + 3616925951197159
def s814 : State := (0, [w291, w28, w1, w0, w2, w3, w4])
def s815 : State := (0, [w67, w28, w1, w0, w2, w3, w4])
def w292 : W := 1206791858947460 * 2 ^ 54 + 3616925912796544
def s816 : State := (0, [w292, w28, w1, w0, w2, w3, w4])
def s817 : State := (0, [w100, w28, w2, w0, w1, w3, w4])
def w293 : W := 5034285095449323 * 2 ^ 54 + 13759167241122815
def s818 : State := (0, [w293, w28, w2, w0, w1, w3, w4])
def s819 : State := (0, [w136, w28, w2, w0, w1, w3, w4])
def w294 : W := 4750588173025416 * 2 ^ 54 + 13759167202722200
def s820 : State := (0, [w294, w28, w2, w0, w1, w3, w4])
def s821 : State := (0, [w164, w28, w3, w0, w1, w2, w4])
def w295 : W := 13233023339787127 * 2 ^ 54 + 17735105442870271
def s822 : State := (0, [w295, w28, w3, w0, w1, w2, w4])
def s823 : State := (0, [w193, w28, w3, w0, w1, w2, w4])
def w296 : W := 12949326417363220 * 2 ^ 54 + 17735105404469656
def s824 : State := (0, [w296, w28, w3, w0, w1, w2, w4])
def s825 : State := (0, [w217, w28, w4, w0, w1, w2, w3])
def w297 : W := 16807157692234339 * 2 ^ 54 + 18012199553334887
def s826 : State := (0, [w297, w28, w4, w0, w1, w2, w3])
def s827 : State := (0, [w241, w28, w4, w0, w1, w2, w3])
def w298 : W := 16523460769810432 * 2 ^ 54 + 18012199514934272
def s828 : State := (0, [w298, w28, w4, w0, w1, w2, w3])
def s829 : State := (0, [w6, w0, w1, w28, w2, w3, w4])
def s830 : State := (0, [w26, w0, w1, w28, w2, w3, w4])
def s831 : State := (0, [w8, w0, w1, w28, w2, w3, w4])
def s832 : State := (0, [w9, w0, w1, w28, w2, w3, w4])
def s833 : State := (0, [w85, w0, w2, w28, w1, w3, w4])
def s834 : State := (0, [w102, w0, w2, w28, w1, w3, w4])
def s835 : State := (0, [w86, w0, w2, w28, w1, w3, w4])
def s836 : State := (0, [w87, w0, w2, w28, w1, w3, w4])
def s837 : State := (0, [w152, w0, w3, w28, w1, w2, w4])
def s838 : State := (0, [w119, w0, w3, w28, w1, w2, w4])
def s839 : State := (0, [w120, w0, w3, w28, w1, w2, w4])
def s840 : State := (0, [w153, w0, w3, w28, w1, w2, w4])
def s841 : State := (0, [w207, w0, w4, w28, w1, w2, w3])
def s842 : State := (0, [w47, w0, w4, w28, w1, w2, w3])
def s843 : State := (0, [w48, w0, w4, w28, w1, w2, w3])
def s844 : State := (0, [w208, w0, w4, w28, w1, w2, w3])
def s845 : State := (0, [w261, w1, w2, w28, w0, w3, w4])
def s846 : State := (0, [w49, w1, w2, w28, w0, w3, w4])
def s847 : State := (0, [w50, w1, w2, w28, w0, w3, w4])
def s848 : State := (0, [w121, w1, w2, w28, w0, w3, w4])
def s849 : State := (0, [w262, w1, w3, w28, w0, w2, w4])
def s850 : State := (0, [w263, w1, w3, w28, w0, w2, w4])
def s851 : State := (0, [w264, w1, w3, w28, w0, w2, w4])
def s852 : State := (0, [w265, w1, w3, w28, w0, w2, w4])
def s853 : State := (0, [w29, w1, w4, w28, w0, w2, w3])
def s854 : State := (0, [w266, w1, w4, w28, w0, w2, w3])
def s855 : State := (0, [w219, w1, w4, w28, w0, w2, w3])
def s856 : State := (0, [w30, w1, w4, w28, w0, w2, w3])
def s857 : State := (0, [w103, w2, w3, w28, w0, w1, w4])
def s858 : State := (0, [w267, w2, w3, w28, w0, w1, w4])
def s859 : State := (0, [w166, w2, w3, w28, w0, w1, w4])
def s860 : State := (0, [w104, w2, w3, w28, w0, w1, w4])
def s861 : State := (0, [w268, w2, w4, w28, w0, w1, w3])
def s862 : State := (0, [w269, w2, w4, w28, w0, w1, w3])
def s863 : State := (0, [w270, w2, w4, w28, w0, w1, w3])
def s864 : State := (0, [w271, w2, w4, w28, w0, w1, w3])
def s865 : State := (0, [w272, w3, w4, w28, w0, w1, w2])
def s866 : State := (0, [w179, w3, w4, w28, w0, w1, w2])
def s867 : State := (0, [w180, w3, w4, w28, w0, w1, w2])
def s868 : State := (0, [w230, w3, w4, w28, w0, w1, w2])
def s869 : State := (1, [w28, w0, w5, w1, w2, w3, w4])
def s870 : State := (0, [w0, w28, w5, w1, w2, w3, w4])
def s871 : State := (0, [w27, w28, w5, w1, w2, w3, w4])
def s872 : State := (0, [w274, w28, w0, w1, w2, w3, w4])
def s873 : State := (0, [w5, w28, w0, w1, w2, w3, w4])
def s874 : State := (0, [w24, w1, w0, w5, w2, w3, w4])
def s875 : State := (0, [w291, w1, w0, w5, w2, w3, w4])
def s876 : State := (0, [w67, w1, w0, w5, w2, w3, w4])
def s877 : State := (0, [w292, w1, w0, w5, w2, w3, w4])
def s878 : State := (0, [w100, w2, w0, w5, w1, w3, w4])
def s879 : State := (0, [w293, w2, w0, w5, w1, w3, w4])
def s880 : State := (0, [w136, w2, w0, w5, w1, w3, w4])
def s881 : State := (0, [w294, w2, w0, w5, w1, w3, w4])
def s882 : State := (0, [w164, w3, w0, w5, w1, w2, w4])
def s883 : State := (0, [w295, w3, w0, w5, w1, w2, w4])
def s884 : State := (0, [w193, w3, w0, w5, w1, w2, w4])
def s885 : State := (0, [w296, w3, w0, w5, w1, w2, w4])
def s886 : State := (0, [w217, w4, w0, w5, w1, w2, w3])
def s887 : State := (0, [w297, w4, w0, w5, w1, w2, w3])
def s888 : State := (0, [w241, w4, w0, w5, w1, w2, w3])
def s889 : State := (0, [w298, w4, w0, w5, w1, w2, w3])
def s890 : State := (0, [w27, w0, w28, w1, w2, w3, w4])
def s891 : State := (0, [w27, w5, w28, w1, w2, w3, w4])
def s892 : State := (0, [w274, w0, w28, w1, w2, w3, w4])
def s893 : State := (0, [w28, w0, w28, w1, w2, w3, w4])
def s894 : State := (1, [w273, w28, w1, w2, w3, w4])
def s895 : State := (0, [w273, w0, w28, w1, w2, w3, w4])
def s896 : State := (0, [w273, w5, w28, w1, w2, w3, w4])
def s897 : State := (0, [w275, w1, w28, w0, w2, w3, w4])
def s898 : State := (0, [w51, w1, w28, w0, w2, w3, w4])
def s899 : State := (0, [w276, w1, w28, w0, w2, w3, w4])
def s900 : State := (0, [w52, w1, w28, w0, w2, w3, w4])
def s901 : State := (0, [w277, w2, w28, w0, w1, w3, w4])
def s902 : State := (0, [w122, w2, w28, w0, w1, w3, w4])
def s903 : State := (0, [w278, w2, w28, w0, w1, w3, w4])
def s904 : State := (0, [w123, w2, w28, w0, w1, w3, w4])
def s905 : State := (0, [w279, w3, w28, w0, w1, w2, w4])
def s906 : State := (0, [w181, w3, w28, w0, w1, w2, w4])
def s907 : State := (0, [w280, w3, w28, w0, w1, w2, w4])
def s908 : State := (0, [w182, w3, w28, w0, w1, w2, w4])
def s909 : State := (0, [w281, w4, w28, w0, w1, w2, w3])
def s910 : State := (0, [w231, w4, w28, w0, w1, w2, w3])
def s911 : State := (0, [w282, w4, w28, w0, w1, w2, w3])
def s912 : State := (0, [w232, w4, w28, w0, w1, w2, w3])
def s913 : State := (1, [w273, w0, w5, w1, w2, w3, w4])
def s914 : State := (0, [w274, w273, w5, w1, w2, w3, w4])
def s915 : State := (0, [w0, w273, w5, w1, w2, w3, w4])
def s916 : State := (0, [w5, w273, w0, w1, w2, w3, w4])
def s917 : State := (0, [w27, w273, w0, w1, w2, w3, w4])
def s918 : State := (0, [w81, w1, w0, w5, w2, w3, w4])
def w299 : W := 17730706123396997 * 2 ^ 54 + 17128137116499847
def s919 : State := (0, [w299, w1, w0, w5, w2, w3, w4])
def s920 : State := (0, [w46, w1, w0, w5, w2, w3, w4])
def w300 : W := 4565112709 * 2 ^ 54 + 82417958791
def s921 : State := (0, [w300, w1, w0, w5, w2, w3, w4])
def s922 : State := (0, [w148, w2, w0, w5, w1, w3, w4])
def w301 : W := 17730706936382120 * 2 ^ 54 + 17163255236510712
def s923 : State := (0, [w301, w2, w0, w5, w1, w3, w4])
def s924 : State := (0, [w118, w2, w0, w5, w1, w3, w4])
def w302 : W := 5378097832 * 2 ^ 54 + 35200537969656
def s925 : State := (0, [w302, w2, w0, w5, w1, w3, w4])
def s926 : State := (0, [w203, w3, w0, w5, w1, w2, w4])
def w303 : W := 18012193772536150 * 2 ^ 54 + 17972599953818623
def s927 : State := (0, [w303, w3, w0, w5, w1, w2, w4])
def s928 : State := (0, [w178, w3, w0, w5, w1, w2, w4])
def w304 : W := 281492214251862 * 2 ^ 54 + 844545255277567
def s929 : State := (0, [w304, w3, w0, w5, w1, w2, w4])
def s930 : State := (0, [w249, w4, w0, w5, w1, w2, w3])
def w305 : W := 18014375623632896 * 2 ^ 54 + 18014261137636352
def s931 : State := (0, [w305, w4, w0, w5, w1, w2, w3])
def s932 : State := (0, [w229, w4, w0, w5, w1, w2, w3])
def w306 : W := 283674065348608 * 2 ^ 54 + 886206439095296
def s933 : State := (0, [w306, w4, w0, w5, w1, w2, w3])
def s934 : State := (0, [w27, w0, w273, w1, w2, w3, w4])
def s935 : State := (0, [w274, w5, w273, w1, w2, w3, w4])
def s936 : State := (1, [w28, w273, w1, w2, w3, w4])
def s937 : State := (0, [w28, w0, w273, w1, w2, w3, w4])
def s938 : State := (0, [w28, w5, w273, w1, w2, w3, w4])
def s939 : State := (1, [w261, w1, w2, w0, w3, w4, w5])
def s940 : State := (0, [w261, w1, w2, w0, w3, w4, w5])
def s941 : State := (1, [w1, w2, w0, w3, w4, w5])
def s942 : State := (0, [w1, w261, w2, w0, w3, w4, w5])
def s943 : State := (0, [w1, w1, w2, w0, w3, w4, w5])
def s944 : State := (0, [w7, w1, w2, w0, w3, w4, w5])
def s945 : State := (0, [w50, w261, w2, w0, w3, w4, w5])
def s946 : State := (0, [w50, w1, w2, w0, w3, w4, w5])
def s947 : State := (0, [w261, w2, w1, w0, w3, w4, w5])
def s948 : State := (1, [w2, w1, w0, w3, w4, w5])
def s949 : State := (0, [w2, w261, w1, w0, w3, w4, w5])
def s950 : State := (0, [w2, w2, w1, w0, w3, w4, w5])
def s951 : State := (0, [w7, w2, w1, w0, w3, w4, w5])
def s952 : State := (0, [w121, w261, w1, w0, w3, w4, w5])
def s953 : State := (0, [w121, w2, w1, w0, w3, w4, w5])
def s954 : State := (0, [w10, w0, w1, w2, w3, w4, w5])
def w307 : W := 354624012481251 * 2 ^ 54 + 1099099282600935
def s955 : State := (0, [w307, w0, w1, w2, w3, w4, w5])
def s956 : State := (0, [w69, w0, w1, w2, w3, w4, w5])
def w308 : W := 283692626931811 * 2 ^ 54 + 886330896805991
def s957 : State := (0, [w308, w0, w1, w2, w3, w4, w5])
def w309 : W := 0 * 2 ^ 54 + 1649267442560
def s958 : State := (0, [w309, w3, w1, w2, w0, w4, w5])
def w310 : W := 13301749997241302 * 2 ^ 54 + 17946224560571391
def s959 : State := (0, [w310, w3, w1, w2, w0, w4, w5])
def w311 : W := 70931385549440 * 2 ^ 54 + 211119118352384
def s960 : State := (0, [w311, w3, w1, w2, w0, w4, w5])
def w312 : W := 13230818611691862 * 2 ^ 54 + 17733456174776447
def s961 : State := (0, [w312, w3, w1, w2, w0, w4, w5])
def w313 : W := 0 * 2 ^ 54 + 211106233450496
def s962 : State := (0, [w313, w4, w1, w2, w0, w3, w5])
def w314 : W := 16878066193115776 * 2 ^ 54 + 18013861705678720
def s963 : State := (0, [w314, w4, w1, w2, w0, w3, w5])
def w315 : W := 70931385549440 * 2 ^ 54 + 1662152344448
def s964 : State := (0, [w315, w4, w1, w2, w0, w3, w5])
def w316 : W := 16807134807566336 * 2 ^ 54 + 17801093319883776
def s965 : State := (0, [w316, w4, w1, w2, w0, w3, w5])
def w317 : W := 70927089926144 * 2 ^ 54 + 212768384876544
def s966 : State := (0, [w317, w5, w1, w2, w0, w3, w4])
def w318 : W := 17730705853907584 * 2 ^ 54 + 18014398443291520
def s967 : State := (0, [w318, w5, w1, w2, w0, w3, w4])
def w319 : W := 4295623296 * 2 ^ 54 + 918400
def s968 : State := (0, [w319, w5, w1, w2, w0, w3, w4])
def w320 : W := 17659774468358144 * 2 ^ 54 + 17801630057496576
def s969 : State := (0, [w320, w5, w1, w2, w0, w3, w4])
def s970 : State := (1, [w49, w261, w0, w3, w4, w5])
def s971 : State := (0, [w49, w1, w261, w0, w3, w4, w5])
def s972 : State := (0, [w49, w2, w261, w0, w3, w4, w5])
def s973 : State := (0, [w50, w2, w261, w0, w3, w4, w5])
def s974 : State := (0, [w121, w1, w261, w0, w3, w4, w5])
def s975 : State := (0, [w27, w0, w261, w1, w2, w3, w4])
def s976 : State := (0, [w28, w0, w261, w1, w2, w3, w4])
def s977 : State := (1, [w49, w1, w2, w0, w3, w4, w5])
def s978 : State := (0, [w1, w49, w2, w0, w3, w4, w5])
def s979 : State := (0, [w49, w1, w2, w0, w3, w4, w5])
def s980 : State := (0, [w121, w49, w2, w0, w3, w4, w5])
def s981 : State := (0, [w121, w1, w2, w0, w3, w4, w5])
def s982 : State := (0, [w2, w49, w1, w0, w3, w4, w5])
def s983 : State := (0, [w49, w2, w1, w0, w3, w4, w5])
def s984 : State := (0, [w50, w49, w1, w0, w3, w4, w5])
def s985 : State := (0, [w50, w2, w1, w0, w3, w4, w5])
def w321 : W := 5637689889 * 2 ^ 54 + 35270041399911
def s986 : State := (0, [w321, w0, w1, w2, w3, w4, w5])
def s987 : State := (0, [w32, w0, w1, w2, w3, w4, w5])
def w322 : W := 5886452941915532 * 2 ^ 54 + 17128054727249304
def s988 : State := (0, [w322, w0, w1, w2, w3, w4, w5])
def s989 : State := (0, [w55, w0, w1, w2, w3, w4, w5])
def w323 : W := 1127068138995972 * 2 ^ 54 + 16890628972479487
def s990 : State := (1, [w323, w1, w2, w0, w4, w5])
def s991 : State := (0, [w323, w49, w1, w2, w0, w4, w5])
def s992 : State := (0, [w323, w3, w1, w2, w0, w4, w5])
def w324 : W := 17990209052301311 * 2 ^ 54 + 18007801238388735
def s993 : State := (0, [w324, w3, w1, w2, w0, w4, w5])
def w325 : W := 4759390440609449 * 2 ^ 54 + 272695796169728
def s994 : State := (1, [w325, w1, w2, w0, w4, w5])
def s995 : State := (0, [w325, w49, w1, w2, w0, w4, w5])
def s996 : State := (0, [w325, w3, w1, w2, w0, w4, w5])
def w326 : W := 12103750472695890 * 2 ^ 54 + 844476469739520
def s997 : State := (0, [w326, w3, w1, w2, w0, w4, w5])
def w327 : W := 4679521496530944 * 2 ^ 54 + 17161177553435648
def s998 : State := (1, [w327, w1, w2, w0, w3, w5])
def s999 : State := (0, [w327, w49, w1, w2, w0, w3, w5])
def s1000 : State := (0, [w327, w4, w1, w2, w0, w3, w5])
def w328 : W := 18014071890640813 * 2 ^ 54 + 18014346768547839
def s1001 : State := (0, [w328, w4, w1, w2, w0, w3, w5])
def w329 : W := 1206937083074477 * 2 ^ 54 + 2147215213567
def s1002 : State := (1, [w329, w1, w2, w0, w3, w5])
def s1003 : State := (0, [w329, w49, w1, w2, w0, w3, w5])
def s1004 : State := (0, [w329, w4, w1, w2, w0, w3, w5])
def w330 : W := 12127613311035392 * 2 ^ 54 + 851021999898624
def s1005 : State := (0, [w330, w4, w1, w2, w0, w3, w5])
def w331 : W := 5886452932018176 * 2 ^ 54 + 17163324701540352
def s1006 : State := (0, [w331, w5, w1, w2, w0, w3, w4])
def w332 : W := 17730707205871533 * 2 ^ 54 + 18014398509481983
def s1007 : State := (0, [w332, w5, w1, w2, w0, w3, w4])
def w333 : W := 5647587245 * 2 ^ 54 + 67108863
def s1008 : State := (0, [w333, w5, w1, w2, w0, w3, w4])
def w334 : W := 11844248626266112 * 2 ^ 54 + 851073740832768
def s1009 : State := (0, [w334, w5, w1, w2, w0, w3, w4])
def s1010 : State := (1, [w261, w49, w0, w3, w4, w5])
def s1011 : State := (0, [w261, w1, w49, w0, w3, w4, w5])
def s1012 : State := (0, [w261, w2, w49, w0, w3, w4, w5])
def s1013 : State := (0, [w50, w1, w49, w0, w3, w4, w5])
def s1014 : State := (0, [w121, w2, w49, w0, w3, w4, w5])
def s1015 : State := (0, [w26, w0, w49, w2, w3, w4, w5])
def s1016 : State := (0, [w9, w0, w49, w2, w3, w4, w5])
def s1017 : State := (0, [w263, w3, w49, w2, w0, w4, w5])
def s1018 : State := (0, [w264, w3, w49, w2, w0, w4, w5])
def s1019 : State := (0, [w29, w4, w49, w2, w0, w3, w5])
def s1020 : State := (0, [w30, w4, w49, w2, w0, w3, w5])
def s1021 : State := (0, [w102, w0, w49, w1, w3, w4, w5])
def s1022 : State := (0, [w87, w0, w49, w1, w3, w4, w5])
def s1023 : State := (0, [w103, w3, w49, w1, w0, w4, w5])
def s1024 : State := (0, [w104, w3, w49, w1, w0, w4, w5])
def s1025 : State := (0, [w269, w4, w49, w1, w0, w3, w5])
def s1026 : State := (0, [w270, w4, w49, w1, w0, w3, w5])
def s1027 : State := (0, [w27, w0, w49, w1, w2, w3, w4])
def s1028 : State := (0, [w28, w0, w49, w1, w2, w3, w4])
def s1029 : State := (1, [w50, w1, w2, w0, w3, w4, w5])
def s1030 : State := (0, [w1, w50, w2, w0, w3, w4, w5])
def s1031 : State := (0, [w261, w50, w2, w0, w3, w4, w5])
def s1032 : State := (0, [w49, w50, w1, w0, w3, w4, w5])
def s1033 : State := (0, [w2, w50, w1, w0, w3, w4, w5])
def s1034 : State := (0, [w12, w0, w1, w2, w3, w4, w5])
def w335 : W := 1419561691314023 * 2 ^ 54 + 4290431784975975
def s1035 : State := (0, [w335, w0, w1, w2, w3, w4, w5])
def s1036 : State := (0, [w71, w0, w1, w2, w3, w4, w5])
def w336 : W := 283696653984354 * 2 ^ 54 + 886274253242976
def s1037 : State := (0, [w336, w0, w1, w2, w3, w4, w5])
def w337 : W := 1127068138995972 * 2 ^ 54 + 3377768447344647
def s1038 : State := (0, [w337, w3, w1, w2, w0, w4, w5])
def w338 : W := 13239615510025559 * 2 ^ 54 + 17761494526607359
def s1039 : State := (0, [w338, w3, w1, w2, w0, w4, w5])
def w339 : W := 8796898333697 * 2 ^ 54 + 26389084388352
def s1040 : State := (0, [w339, w3, w1, w2, w0, w4, w5])
def w340 : W := 12103750472695890 * 2 ^ 54 + 14357336994874360
def s1041 : State := (0, [w340, w3, w1, w2, w0, w4, w5])
def w341 : W := 0 * 2 ^ 54 + 3404088006949888
def s1042 : State := (0, [w341, w4, w1, w2, w0, w3, w5])
def w342 : W := 17942999844896005 * 2 ^ 54 + 18012269078117383
def s1043 : State := (0, [w342, w4, w1, w2, w0, w3, w5])
def w343 : W := 1135865037329669 * 2 ^ 54 + 69524783111
def s1044 : State := (0, [w343, w4, w1, w2, w0, w3, w5])
def w344 : W := 16807134807566336 * 2 ^ 54 + 14608111546384384
def s1045 : State := (0, [w344, w4, w1, w2, w0, w3, w5])
def w345 : W := 1135864767840256 * 2 ^ 54 + 3404157524377600
def s1046 : State := (0, [w345, w5, w1, w2, w0, w3, w4])
def w346 : W := 17730701827773701 * 2 ^ 54 + 18014398449728519
def s1047 : State := (0, [w346, w5, w1, w2, w0, w3, w4])
def w347 : W := 269489413 * 2 ^ 54 + 7355399
def s1048 : State := (0, [w347, w5, w1, w2, w0, w3, w4])
def w348 : W := 16594836790444032 * 2 ^ 54 + 14610240917995520
def s1049 : State := (0, [w348, w5, w1, w2, w0, w3, w4])
def s1050 : State := (0, [w261, w2, w50, w0, w3, w4, w5])
def s1051 : State := (0, [w49, w1, w50, w0, w3, w4, w5])
def s1052 : State := (1, [w121, w50, w0, w3, w4, w5])
def s1053 : State := (0, [w121, w1, w50, w0, w3, w4, w5])
def s1054 : State := (0, [w121, w2, w50, w0, w3, w4, w5])
def s1055 : State := (0, [w26, w0, w50, w2, w3, w4, w5])
def s1056 : State := (0, [w9, w0, w50, w2, w3, w4, w5])
def s1057 : State := (0, [w263, w3, w50, w2, w0, w4, w5])
def s1058 : State := (0, [w264, w3, w50, w2, w0, w4, w5])
def s1059 : State := (0, [w29, w4, w50, w2, w0, w3, w5])
def s1060 : State := (0, [w30, w4, w50, w2, w0, w3, w5])
def s1061 : State := (0, [w27, w0, w50, w1, w2, w3, w4])
def s1062 : State := (0, [w28, w0, w50, w1, w2, w3, w4])
def s1063 : State := (1, [w121, w1, w2, w0, w3, w4, w5])
def s1064 : State := (0, [w49, w121, w2, w0, w3, w4, w5])
def s1065 : State := (0, [w1, w121, w2, w0, w3, w4, w5])
def s1066 : State := (0, [w2, w121, w1, w0, w3, w4, w5])
def s1067 : State := (0, [w261, w121, w1, w0, w3, w4, w5])
def s1068 : State := (0, [w53, w0, w1, w2, w3, w4, w5])
def w349 : W := 4963358005391979 * 2 ^ 54 + 14397555006370431
def s1069 : State := (0, [w349, w0, w1, w2, w3, w4, w5])
def s1070 : State := (0, [w34, w0, w1, w2, w3, w4, w5])
def w350 : W := 283695848665667 * 2 ^ 54 + 851156155249159
def s1071 : State := (0, [w350, w0, w1, w2, w3, w4, w5])
def w351 : W := 0 * 2 ^ 54 + 13511211257692280
def s1072 : State := (0, [w351, w3, w1, w2, w0, w4, w5])
def w352 : W := 17910480768418174 * 2 ^ 54 + 17770293035647999
def s1073 : State := (0, [w352, w3, w1, w2, w0, w4, w5])
def w353 : W := 4679662156726312 * 2 ^ 54 + 35187593428992
def s1074 : State := (0, [w353, w3, w1, w2, w0, w4, w5])
def w354 : W := 13230818611691862 * 2 ^ 54 + 4223894184526727
def s1075 : State := (0, [w354, w3, w1, w2, w0, w4, w5])
def w355 : W := 4679521496530944 * 2 ^ 54 + 13545983313035264
def s1076 : State := (0, [w355, w4, w1, w2, w0, w3, w5])
def w356 : W := 16807275467761704 * 2 ^ 54 + 18012615091420280
def s1077 : State := (0, [w356, w4, w1, w2, w0, w3, w5])
def w357 : W := 140660195368 * 2 ^ 54 + 415538086008
def s1078 : State := (0, [w357, w4, w1, w2, w0, w3, w5])
def w358 : W := 12127613311035392 * 2 ^ 54 + 4466216240299008
def s1079 : State := (0, [w358, w4, w1, w2, w0, w3, w5])
def w359 : W := 4679661074251776 * 2 ^ 54 + 13546398792286208
def s1080 : State := (0, [w359, w5, w1, w2, w0, w3, w4])
def w360 : W := 17730702640758824 * 2 ^ 54 + 18014398501208184
def s1081 : State := (0, [w360, w5, w1, w2, w0, w3, w4])
def w361 : W := 1082474536 * 2 ^ 54 + 58835064
def s1082 : State := (0, [w361, w5, w1, w2, w0, w3, w4])
def w362 : W := 13051040484032512 * 2 ^ 54 + 4467999650086912
def s1083 : State := (0, [w362, w5, w1, w2, w0, w3, w4])
def s1084 : State := (0, [w261, w1, w121, w0, w3, w4, w5])
def s1085 : State := (0, [w49, w2, w121, w0, w3, w4, w5])
def s1086 : State := (1, [w50, w121, w0, w3, w4, w5])
def s1087 : State := (0, [w50, w1, w121, w0, w3, w4, w5])
def s1088 : State := (0, [w50, w2, w121, w0, w3, w4, w5])
def s1089 : State := (0, [w102, w0, w121, w1, w3, w4, w5])
def s1090 : State := (0, [w87, w0, w121, w1, w3, w4, w5])
def s1091 : State := (0, [w103, w3, w121, w1, w0, w4, w5])
def s1092 : State := (0, [w104, w3, w121, w1, w0, w4, w5])
def s1093 : State := (0, [w269, w4, w121, w1, w0, w3, w5])
def s1094 : State := (0, [w270, w4, w121, w1, w0, w3, w5])
def s1095 : State := (0, [w27, w0, w121, w1, w2, w3, w4])
def s1096 : State := (0, [w28, w0, w121, w1, w2, w3, w4])
def s1097 : State := (1, [w262, w1, w3, w0, w2, w4, w5])
def s1098 : State := (0, [w262, w1, w3, w0, w2, w4, w5])
def s1099 : State := (1, [w1, w3, w0, w2, w4, w5])
def s1100 : State := (0, [w1, w262, w3, w0, w2, w4, w5])
def s1101 : State := (0, [w1, w1, w3, w0, w2, w4, w5])
def s1102 : State := (0, [w7, w1, w3, w0, w2, w4, w5])
def s1103 : State := (0, [w264, w262, w3, w0, w2, w4, w5])
def s1104 : State := (0, [w264, w1, w3, w0, w2, w4, w5])
def s1105 : State := (0, [w262, w3, w1, w0, w2, w4, w5])
def s1106 : State := (1, [w3, w1, w0, w2, w4, w5])
def s1107 : State := (0, [w3, w262, w1, w0, w2, w4, w5])
def s1108 : State := (0, [w3, w3, w1, w0, w2, w4, w5])
def s1109 : State := (0, [w7, w3, w1, w0, w2, w4, w5])
def s1110 : State := (0, [w265, w262, w1, w0, w2, w4, w5])
def s1111 : State := (0, [w265, w3, w1, w0, w2, w4, w5])
def s1112 : State := (0, [w14, w0, w1, w3, w2, w4, w5])
def w363 : W := 1410765061419879 * 2 ^ 54 + 4265692773348327
def s1113 : State := (0, [w363, w0, w1, w3, w2, w4, w5])
def s1114 : State := (0, [w73, w0, w1, w3, w2, w4, w5])
def w364 : W := 283696922423907 * 2 ^ 54 + 886275058561120
def s1115 : State := (0, [w364, w0, w1, w3, w2, w4, w5])
def s1116 : State := (0, [w309, w2, w1, w3, w0, w4, w5])
def w365 : W := 5877661681271724 * 2 ^ 54 + 17136935684260863
def s1117 : State := (0, [w365, w2, w1, w3, w0, w4, w5])
def s1118 : State := (0, [w337, w2, w1, w3, w0, w4, w5])
def w366 : W := 4750593542275752 * 2 ^ 54 + 13757517969473656
def s1119 : State := (0, [w366, w2, w1, w3, w0, w4, w5])
def w367 : W := 0 * 2 ^ 54 + 3377699727867904
def s1120 : State := (0, [w367, w4, w1, w3, w0, w2, w5])
def w368 : W := 17934202946562308 * 2 ^ 54 + 18013917540253575
def s1121 : State := (0, [w368, w4, w1, w3, w0, w2, w5])
def w369 : W := 1127068138995972 * 2 ^ 54 + 1717986919303
def s1122 : State := (0, [w369, w4, w1, w3, w0, w2, w5])
def w370 : W := 16807134807566336 * 2 ^ 54 + 14634499825466368
def s1123 : State := (0, [w370, w4, w1, w3, w0, w2, w5])
def w371 : W := 1127068137947136 * 2 ^ 54 + 3379417707446272
def s1124 : State := (0, [w371, w5, w1, w3, w0, w2, w4])
def w372 : W := 17730701559333124 * 2 ^ 54 + 18014398449714055
def s1125 : State := (1, [w372, w1, w3, w0, w2, w4])
def s1126 : State := (0, [w372, w262, w1, w3, w0, w2, w4])
def s1127 : State := (0, [w372, w5, w1, w3, w0, w2, w4])
def w373 : W := 1048836 * 2 ^ 54 + 7340935
def s1128 : State := (0, [w373, w5, w1, w3, w0, w2, w4])
def w374 : W := 16603633420337152 * 2 ^ 54 + 14634980734926848
def s1129 : State := (1, [w374, w1, w3, w0, w2, w4])
def s1130 : State := (0, [w374, w262, w1, w3, w0, w2, w4])
def s1131 : State := (0, [w374, w5, w1, w3, w0, w2, w4])
def s1132 : State := (1, [w263, w262, w0, w2, w4, w5])
def s1133 : State := (0, [w263, w1, w262, w0, w2, w4, w5])
def s1134 : State := (0, [w263, w3, w262, w0, w2, w4, w5])
def s1135 : State := (0, [w264, w3, w262, w0, w2, w4, w5])
def s1136 : State := (0, [w265, w1, w262, w0, w2, w4, w5])
def s1137 : State := (0, [w29, w4, w262, w3, w0, w2, w5])
def s1138 : State := (0, [w30, w4, w262, w3, w0, w2, w5])
def s1139 : State := (0, [w103, w2, w262, w1, w0, w4, w5])
def s1140 : State := (0, [w166, w2, w262, w1, w0, w4, w5])
def s1141 : State := (0, [w27, w0, w262, w1, w3, w2, w4])
def s1142 : State := (0, [w28, w0, w262, w1, w3, w2, w4])
def s1143 : State := (1, [w263, w1, w3, w0, w2, w4, w5])
def s1144 : State := (0, [w1, w263, w3, w0, w2, w4, w5])
def s1145 : State := (0, [w263, w1, w3, w0, w2, w4, w5])
def s1146 : State := (0, [w265, w263, w3, w0, w2, w4, w5])
def s1147 : State := (0, [w265, w1, w3, w0, w2, w4, w5])
def s1148 : State := (0, [w3, w263, w1, w0, w2, w4, w5])
def s1149 : State := (0, [w263, w3, w1, w0, w2, w4, w5])
def s1150 : State := (0, [w264, w263, w1, w0, w2, w4, w5])
def s1151 : State := (0, [w264, w3, w1, w0, w2, w4, w5])
def w375 : W := 281496758260291 * 2 ^ 54 + 844558917710439
def s1152 : State := (0, [w375, w0, w1, w3, w2, w4, w5])
def s1153 : State := (0, [w36, w0, w1, w3, w2, w4, w5])
def w376 : W := 13029050137314708 * 2 ^ 54 + 17128054727249304
def s1154 : State := (0, [w376, w0, w1, w3, w2, w4, w5])
def s1155 : State := (0, [w59, w0, w1, w3, w2, w4, w5])
def w377 : W := 70931385549440 * 2 ^ 54 + 13723979643487224
def s1156 : State := (0, [w377, w2, w1, w3, w0, w4, w5])
def s1157 : State := (0, [w324, w2, w1, w3, w0, w4, w5])
def w378 : W := 13239615510025559 * 2 ^ 54 + 4248634001472519
def s1158 : State := (0, [w378, w2, w1, w3, w0, w4, w5])
def s1159 : State := (0, [w353, w2, w1, w3, w0, w4, w5])
def w379 : W := 12103424055181312 * 2 ^ 54 + 17970418111364096
def s1160 : State := (0, [w379, w4, w1, w3, w0, w2, w5])
def w380 : W := 18014257647960023 * 2 ^ 54 + 18014395086929919
def s1161 : State := (0, [w380, w4, w1, w3, w0, w2, w5])
def w381 : W := 1207122840393687 * 2 ^ 54 + 2195533595647
def s1162 : State := (0, [w381, w4, w1, w3, w0, w2, w5])
def w382 : W := 4703710752385024 * 2 ^ 54 + 41781441970176
def s1163 : State := (0, [w382, w4, w1, w3, w0, w2, w5])
def w383 : W := 13029050117259264 * 2 ^ 54 + 17972613577965568
def s1164 : State := (0, [w383, w5, w1, w3, w0, w2, w4])
def w384 : W := 18012198336600023 * 2 ^ 54 + 18014398509367295
def s1165 : State := (0, [w384, w5, w1, w3, w0, w2, w4])
def w385 : W := 281496778315735 * 2 ^ 54 + 66994175
def s1166 : State := (0, [w385, w5, w1, w3, w0, w2, w4])
def w386 : W := 4701651441025024 * 2 ^ 54 + 41784864407552
def s1167 : State := (0, [w386, w5, w1, w3, w0, w2, w4])
def s1168 : State := (1, [w262, w263, w0, w2, w4, w5])
def s1169 : State := (0, [w262, w1, w263, w0, w2, w4, w5])
def s1170 : State := (0, [w262, w3, w263, w0, w2, w4, w5])
def s1171 : State := (0, [w264, w1, w263, w0, w2, w4, w5])
def s1172 : State := (0, [w265, w3, w263, w0, w2, w4, w5])
def s1173 : State := (0, [w49, w2, w263, w3, w0, w4, w5])
def s1174 : State := (0, [w50, w2, w263, w3, w0, w4, w5])
def s1175 : State := (0, [w179, w4, w263, w1, w0, w2, w5])
def s1176 : State := (0, [w180, w4, w263, w1, w0, w2, w5])
def s1177 : State := (0, [w27, w0, w263, w1, w3, w2, w4])
def s1178 : State := (0, [w28, w0, w263, w1, w3, w2, w4])
def s1179 : State := (1, [w264, w1, w3, w0, w2, w4, w5])
def s1180 : State := (0, [w1, w264, w3, w0, w2, w4, w5])
def s1181 : State := (0, [w262, w264, w3, w0, w2, w4, w5])
def s1182 : State := (0, [w263, w264, w1, w0, w2, w4, w5])
def s1183 : State := (0, [w3, w264, w1, w0, w2, w4, w5])
def s1184 : State := (0, [w16, w0, w1, w3, w2, w4, w5])
def w387 : W := 363420642375395 * 2 ^ 54 + 1123838294228583
def s1185 : State := (0, [w387, w0, w1, w3, w2, w4, w5])
def s1186 : State := (0, [w75, w0, w1, w3, w2, w4, w5])
def w388 : W := 283692358492258 * 2 ^ 54 + 886330091487847
def s1187 : State := (0, [w388, w0, w1, w3, w2, w4, w5])
def s1188 : State := (0, [w311, w2, w1, w3, w0, w4, w5])
def w389 : W := 4759390440609449 * 2 ^ 54 + 13785556321304568
def s1189 : State := (1, [w389, w1, w3, w0, w4, w5])
def s1190 : State := (0, [w389, w264, w1, w3, w0, w4, w5])
def s1191 : State := (0, [w389, w2, w1, w3, w0, w4, w5])
def s1192 : State := (0, [w339, w2, w1, w3, w0, w4, w5])
def w390 : W := 4679662156726312 * 2 ^ 54 + 13548048118563832
def s1193 : State := (1, [w390, w1, w3, w0, w4, w5])
def s1194 : State := (0, [w390, w264, w1, w3, w0, w4, w5])
def s1195 : State := (0, [w390, w2, w1, w3, w0, w4, w5])
def w391 : W := 0 * 2 ^ 54 + 237494512532480
def s1196 : State := (0, [w391, w4, w1, w3, w0, w2, w5])
def w392 : W := 16886863091449473 * 2 ^ 54 + 18012213243542528
def s1197 : State := (0, [w392, w4, w1, w3, w0, w2, w5])
def w393 : W := 79728283883137 * 2 ^ 54 + 13690208256
def s1198 : State := (0, [w393, w4, w1, w3, w0, w2, w5])
def w394 : W := 16807134807566336 * 2 ^ 54 + 17774705040801792
def s1199 : State := (0, [w394, w4, w1, w3, w0, w2, w5])
def w395 : W := 79723719819264 * 2 ^ 54 + 237508201807872
def s1200 : State := (0, [w395, w5, w1, w3, w0, w2, w4])
def w396 : W := 17730706122348161 * 2 ^ 54 + 18014398443305984
def s1201 : State := (0, [w396, w5, w1, w3, w0, w2, w4])
def w397 : W := 4564063873 * 2 ^ 54 + 932864
def s1202 : State := (0, [w397, w5, w1, w3, w0, w2, w4])
def w398 : W := 17650977838465024 * 2 ^ 54 + 17776890240565248
def s1203 : State := (0, [w398, w5, w1, w3, w0, w2, w4])
def s1204 : State := (0, [w262, w3, w264, w0, w2, w4, w5])
def s1205 : State := (0, [w263, w1, w264, w0, w2, w4, w5])
def s1206 : State := (1, [w265, w264, w0, w2, w4, w5])
def s1207 : State := (0, [w265, w1, w264, w0, w2, w4, w5])
def s1208 : State := (0, [w265, w3, w264, w0, w2, w4, w5])
def s1209 : State := (0, [w49, w2, w264, w3, w0, w4, w5])
def s1210 : State := (0, [w50, w2, w264, w3, w0, w4, w5])
def s1211 : State := (0, [w103, w2, w264, w1, w0, w4, w5])
def s1212 : State := (0, [w166, w2, w264, w1, w0, w4, w5])
def s1213 : State := (0, [w27, w0, w264, w1, w3, w2, w4])
def s1214 : State := (0, [w28, w0, w264, w1, w3, w2, w4])
def s1215 : State := (1, [w265, w1, w3, w0, w2, w4, w5])
def s1216 : State := (0, [w263, w265, w3, w0, w2, w4, w5])
def s1217 : State := (0, [w1, w265, w3, w0, w2, w4, w5])
def s1218 : State := (0, [w3, w265, w1, w0, w2, w4, w5])
def s1219 : State := (0, [w262, w265, w1, w0, w2, w4, w5])
def s1220 : State := (0, [w57, w0, w1, w3, w2, w4, w5])
def w399 : W := 12105955200791155 * 2 ^ 54 + 14397555006370431
def s1221 : State := (0, [w399, w0, w1, w3, w2, w4, w5])
def s1222 : State := (0, [w38, w0, w1, w3, w2, w4, w5])
def w400 : W := 2204728095265 * 2 ^ 54 + 41867278938631
def s1223 : State := (0, [w400, w0, w1, w3, w2, w4, w5])
def s1224 : State := (0, [w351, w2, w1, w3, w0, w4, w5])
def w401 : W := 16854344014971642 * 2 ^ 54 + 14603643706655736
def s1225 : State := (0, [w401, w2, w1, w3, w0, w4, w5])
def s1226 : State := (0, [w326, w2, w1, w3, w0, w4, w5])
def w402 : W := 4750593542275752 * 2 ^ 54 + 247955979223936
def s1227 : State := (0, [w402, w2, w1, w3, w0, w4, w5])
def w403 : W := 12103424055181312 * 2 ^ 54 + 14355223870963712
def s1228 : State := (0, [w403, w4, w1, w3, w0, w2, w5])
def w404 : W := 16807461225080914 * 2 ^ 54 + 18012663409802360
def s1229 : State := (1, [w404, w1, w3, w0, w2, w5])
def s1230 : State := (0, [w404, w265, w1, w3, w0, w2, w5])
def s1231 : State := (0, [w404, w4, w1, w3, w0, w2, w5])
def w405 : W := 326417514578 * 2 ^ 54 + 463856468088
def s1232 : State := (0, [w405, w4, w1, w3, w0, w2, w5])
def w406 : W := 4703710752385024 * 2 ^ 54 + 3656975682370560
def s1233 : State := (1, [w406, w1, w3, w0, w2, w5])
def s1234 : State := (0, [w406, w265, w1, w3, w0, w2, w5])
def s1235 : State := (0, [w406, w4, w1, w3, w0, w2, w5])
def w407 : W := 11822258259492864 * 2 ^ 54 + 14355687668711424
def s1236 : State := (0, [w407, w5, w1, w3, w0, w2, w4])
def w408 : W := 18012193771487314 * 2 ^ 54 + 18014398501093496
def s1237 : State := (0, [w408, w5, w1, w3, w0, w2, w4])
def w409 : W := 281492213203026 * 2 ^ 54 + 58720376
def s1238 : State := (0, [w409, w5, w1, w3, w0, w2, w4])
def w410 : W := 5908443298791424 * 2 ^ 54 + 3658710773661696
def s1239 : State := (0, [w410, w5, w1, w3, w0, w2, w4])
def s1240 : State := (0, [w262, w1, w265, w0, w2, w4, w5])
def s1241 : State := (0, [w263, w3, w265, w0, w2, w4, w5])
def s1242 : State := (1, [w264, w265, w0, w2, w4, w5])
def s1243 : State := (0, [w264, w1, w265, w0, w2, w4, w5])
def s1244 : State := (0, [w264, w3, w265, w0, w2, w4, w5])
def s1245 : State := (0, [w29, w4, w265, w3, w0, w2, w5])
def s1246 : State := (0, [w30, w4, w265, w3, w0, w2, w5])
def s1247 : State := (0, [w179, w4, w265, w1, w0, w2, w5])
def s1248 : State := (0, [w180, w4, w265, w1, w0, w2, w5])
def s1249 : State := (0, [w27, w0, w265, w1, w3, w2, w4])
def s1250 : State := (0, [w28, w0, w265, w1, w3, w2, w4])
def s1251 : State := (1, [w29, w1, w4, w0, w2, w3, w5])
def s1252 : State := (0, [w29, w1, w4, w0, w2, w3, w5])
def s1253 : State := (1, [w1, w4, w0, w2, w3, w5])
def s1254 : State := (0, [w1, w29, w4, w0, w2, w3, w5])
def s1255 : State := (0, [w1, w1, w4, w0, w2, w3, w5])
def s1256 : State := (0, [w7, w1, w4, w0, w2, w3, w5])
def s1257 : State := (0, [w219, w29, w4, w0, w2, w3, w5])
def s1258 : State := (0, [w219, w1, w4, w0, w2, w3, w5])
def s1259 : State := (0, [w29, w4, w1, w0, w2, w3, w5])
def s1260 : State := (1, [w4, w1, w0, w2, w3, w5])
def s1261 : State := (0, [w4, w29, w1, w0, w2, w3, w5])
def s1262 : State := (0, [w4, w4, w1, w0, w2, w3, w5])
def s1263 : State := (0, [w7, w4, w1, w0, w2, w3, w5])
def s1264 : State := (0, [w30, w29, w1, w0, w2, w3, w5])
def s1265 : State := (0, [w30, w4, w1, w0, w2, w3, w5])
def s1266 : State := (0, [w18, w0, w1, w4, w2, w3, w5])
def w411 : W := 283696922423907 * 2 ^ 54 + 4501538017902183
def s1267 : State := (1, [w411, w1, w4, w2, w3, w5])
def s1268 : State := (0, [w411, w29, w1, w4, w2, w3, w5])
def s1269 : State := (0, [w411, w0, w1, w4, w2, w3, w5])
def s1270 : State := (0, [w77, w0, w1, w4, w2, w3, w5])
def w412 : W := 283696922423907 * 2 ^ 54 + 886343777501799
def s1271 : State := (1, [w412, w1, w4, w2, w3, w5])
def s1272 : State := (0, [w412, w29, w1, w4, w2, w3, w5])
def s1273 : State := (0, [w412, w0, w1, w4, w2, w3, w5])
def s1274 : State := (0, [w313, w2, w1, w4, w0, w3, w5])
def w413 : W := 4750593542275752 * 2 ^ 54 + 17163255243866104
def s1275 : State := (1, [w413, w1, w4, w0, w3, w5])
def s1276 : State := (0, [w413, w29, w1, w4, w0, w3, w5])
def s1277 : State := (0, [w413, w2, w1, w4, w0, w3, w5])
def s1278 : State := (0, [w341, w2, w1, w4, w0, w3, w5])
def w414 : W := 4750593542275752 * 2 ^ 54 + 13548061003465720
def s1279 : State := (1, [w414, w1, w4, w0, w3, w5])
def s1280 : State := (0, [w414, w29, w1, w4, w0, w3, w5])
def s1281 : State := (0, [w414, w2, w1, w4, w0, w3, w5])
def s1282 : State := (0, [w367, w3, w1, w4, w0, w2, w5])
def w415 : W := 13230818611691862 * 2 ^ 54 + 17972599954751487
def s1283 : State := (1, [w415, w1, w4, w0, w2, w5])
def s1284 : State := (0, [w415, w29, w1, w4, w0, w2, w5])
def s1285 : State := (0, [w415, w3, w1, w4, w0, w2, w5])
def s1286 : State := (0, [w391, w3, w1, w4, w0, w2, w5])
def w416 : W := 13230818611691862 * 2 ^ 54 + 14357405714351103
def s1287 : State := (1, [w416, w1, w4, w0, w2, w5])
def s1288 : State := (0, [w416, w29, w1, w4, w0, w2, w5])
def s1289 : State := (0, [w416, w3, w1, w4, w0, w2, w5])
def w417 : W := 0 * 2 ^ 54 + 3615194232127488
def s1290 : State := (0, [w417, w5, w1, w4, w0, w2, w3])
def w418 : W := 17730701558284288 * 2 ^ 54 + 18014398450646016
def s1291 : State := (1, [w418, w1, w4, w0, w2, w3])
def s1292 : State := (0, [w418, w29, w1, w4, w0, w2, w3])
def s1293 : State := (0, [w418, w5, w1, w4, w0, w2, w3])
def w419 : W := 0 * 2 ^ 54 + 8272896
def s1294 : State := (0, [w419, w5, w1, w4, w0, w2, w3])
def w420 : W := 17730701558284288 * 2 ^ 54 + 14399204210245632
def s1295 : State := (1, [w420, w1, w4, w0, w2, w3])
def s1296 : State := (0, [w420, w29, w1, w4, w0, w2, w3])
def s1297 : State := (0, [w420, w5, w1, w4, w0, w2, w3])
def s1298 : State := (1, [w266, w29, w0, w2, w3, w5])
def s1299 : State := (0, [w266, w1, w29, w0, w2, w3, w5])
def s1300 : State := (0, [w266, w4, w29, w0, w2, w3, w5])
def s1301 : State := (0, [w219, w4, w29, w0, w2, w3, w5])
def s1302 : State := (0, [w30, w1, w29, w0, w2, w3, w5])
def s1303 : State := (0, [w6, w0, w29, w4, w2, w3, w5])
def s1304 : State := (0, [w8, w0, w29, w4, w2, w3, w5])
def s1305 : State := (0, [w49, w2, w29, w4, w0, w3, w5])
def s1306 : State := (0, [w50, w2, w29, w4, w0, w3, w5])
def s1307 : State := (0, [w262, w3, w29, w4, w0, w2, w5])
def s1308 : State := (0, [w265, w3, w29, w4, w0, w2, w5])
def s1309 : State := (0, [w51, w5, w29, w4, w0, w2, w3])
def s1310 : State := (0, [w52, w5, w29, w4, w0, w2, w3])
def s1311 : State := (0, [w207, w0, w29, w1, w2, w3, w5])
def s1312 : State := (0, [w48, w0, w29, w1, w2, w3, w5])
def s1313 : State := (0, [w268, w2, w29, w1, w0, w3, w5])
def s1314 : State := (0, [w270, w2, w29, w1, w0, w3, w5])
def s1315 : State := (0, [w179, w3, w29, w1, w0, w2, w5])
def s1316 : State := (0, [w230, w3, w29, w1, w0, w2, w5])
def s1317 : State := (0, [w231, w5, w29, w1, w0, w2, w3])
def s1318 : State := (0, [w232, w5, w29, w1, w0, w2, w3])
def s1319 : State := (0, [w27, w0, w29, w1, w4, w2, w3])
def s1320 : State := (0, [w28, w0, w29, w1, w4, w2, w3])
def s1321 : State := (1, [w266, w1, w4, w0, w2, w3, w5])
def s1322 : State := (0, [w1, w266, w4, w0, w2, w3, w5])
def s1323 : State := (0, [w266, w1, w4, w0, w2, w3, w5])
def s1324 : State := (0, [w30, w266, w4, w0, w2, w3, w5])
def s1325 : State := (0, [w30, w1, w4, w0, w2, w3, w5])
def s1326 : State := (0, [w4, w266, w1, w0, w2, w3, w5])
def s1327 : State := (0, [w266, w4, w1, w0, w2, w3, w5])
def s1328 : State := (0, [w219, w266, w1, w0, w2, w3, w5])
def s1329 : State := (0, [w219, w4, w1, w0, w2, w3, w5])
def w421 : W := 283678601687553 * 2 ^ 54 + 886288820072967
def s1330 : State := (0, [w421, w0, w1, w4, w2, w3, w5])
def s1331 : State := (0, [w40, w0, w1, w4, w2, w3, w5])
def w422 : W := 17730252628757892 * 2 ^ 54 + 17127642410388864
def s1332 : State := (0, [w422, w0, w1, w4, w2, w3, w5])
def s1333 : State := (0, [w63, w0, w1, w4, w2, w3, w5])
def w423 : W := 4750452882080384 * 2 ^ 54 + 13758751698830208
def s1334 : State := (0, [w423, w2, w1, w4, w0, w3, w5])
def s1335 : State := (0, [w328, w2, w1, w4, w0, w3, w5])
def w424 : W := 13263478348365061 * 2 ^ 54 + 4255179531631623
def s1336 : State := (0, [w424, w2, w1, w4, w0, w3, w5])
def s1337 : State := (0, [w357, w2, w1, w4, w0, w3, w5])
def w425 : W := 13230492194177284 * 2 ^ 54 + 17734641585750919
def s1338 : State := (0, [w425, w3, w1, w4, w0, w2, w5])
def s1339 : State := (0, [w380, w3, w1, w4, w0, w2, w5])
def w426 : W := 4783439036268161 * 2 ^ 54 + 279289644710912
def s1340 : State := (0, [w426, w3, w1, w4, w0, w2, w5])
def s1341 : State := (0, [w405, w3, w1, w4, w0, w2, w5])
def w427 : W := 17730252599984128 * 2 ^ 54 + 18013931163353088
def s1342 : State := (0, [w427, w5, w1, w4, w0, w2, w3])
def w428 : W := 18014380188745605 * 2 ^ 54 + 18014398509481863
def s1343 : State := (0, [w428, w5, w1, w4, w0, w2, w3])
def w429 : W := 283678630461317 * 2 ^ 54 + 67108743
def s1344 : State := (0, [w429, w5, w1, w4, w0, w2, w3])
def w430 : W := 448958300160 * 2 ^ 54 + 467279020032
def s1345 : State := (0, [w430, w5, w1, w4, w0, w2, w3])
def s1346 : State := (1, [w29, w266, w0, w2, w3, w5])
def s1347 : State := (0, [w29, w1, w266, w0, w2, w3, w5])
def s1348 : State := (0, [w29, w4, w266, w0, w2, w3, w5])
def s1349 : State := (0, [w219, w1, w266, w0, w2, w3, w5])
def s1350 : State := (0, [w30, w4, w266, w0, w2, w3, w5])
def s1351 : State := (0, [w27, w0, w266, w1, w4, w2, w3])
def s1352 : State := (0, [w28, w0, w266, w1, w4, w2, w3])
def s1353 : State := (1, [w219, w1, w4, w0, w2, w3, w5])
def s1354 : State := (0, [w1, w219, w4, w0, w2, w3, w5])
def s1355 : State := (0, [w29, w219, w4, w0, w2, w3, w5])
def s1356 : State := (0, [w266, w219, w1, w0, w2, w3, w5])
def s1357 : State := (0, [w4, w219, w1, w0, w2, w3, w5])
def s1358 : State := (0, [w20, w0, w1, w4, w2, w3, w5])
def w431 : W := 1490488781371367 * 2 ^ 54 + 887993049674727
def s1359 : State := (0, [w431, w0, w1, w4, w2, w3, w5])
def s1360 : State := (0, [w79, w0, w1, w4, w2, w3, w5])
def w432 : W := 283692358492258 * 2 ^ 54 + 886261372547168
def s1361 : State := (0, [w432, w0, w1, w4, w2, w3, w5])
def s1362 : State := (0, [w315, w2, w1, w4, w0, w3, w5])
def w433 : W := 5886458579605421 * 2 ^ 54 + 13759236761699327
def s1363 : State := (0, [w433, w2, w1, w4, w0, w3, w5])
def s1364 : State := (0, [w343, w2, w1, w4, w0, w3, w5])
def w434 : W := 4679662156726312 * 2 ^ 54 + 13757505084571768
def s1365 : State := (0, [w434, w2, w1, w4, w0, w3, w5])
def s1366 : State := (0, [w369, w3, w1, w4, w0, w2, w5])
def w435 : W := 13310546895574999 * 2 ^ 54 + 17735119132427263
def s1367 : State := (0, [w435, w3, w1, w4, w0, w2, w5])
def s1368 : State := (0, [w393, w3, w1, w4, w0, w2, w5])
def w436 : W := 12103750472695890 * 2 ^ 54 + 17733387455299704
def s1369 : State := (0, [w436, w3, w1, w4, w0, w2, w5])
def w437 : W := 1206791857766400 * 2 ^ 54 + 1731677126656
def s1370 : State := (0, [w437, w5, w1, w4, w0, w2, w3])
def w438 : W := 17730706123396997 * 2 ^ 54 + 18014398442374023
def s1371 : State := (0, [w438, w5, w1, w4, w0, w2, w3])
def w439 : W := 4565112709 * 2 ^ 54 + 903
def s1372 : State := (0, [w439, w5, w1, w4, w0, w2, w3])
def w440 : W := 16523909700517888 * 2 ^ 54 + 18012666765246464
def s1373 : State := (0, [w440, w5, w1, w4, w0, w2, w3])
def s1374 : State := (0, [w29, w4, w219, w0, w2, w3, w5])
def s1375 : State := (0, [w266, w1, w219, w0, w2, w3, w5])
def s1376 : State := (1, [w30, w219, w0, w2, w3, w5])
def s1377 : State := (0, [w30, w1, w219, w0, w2, w3, w5])
def s1378 : State := (0, [w30, w4, w219, w0, w2, w3, w5])
def s1379 : State := (0, [w207, w0, w219, w1, w2, w3, w5])
def s1380 : State := (0, [w48, w0, w219, w1, w2, w3, w5])
def s1381 : State := (0, [w268, w2, w219, w1, w0, w3, w5])
def s1382 : State := (0, [w270, w2, w219, w1, w0, w3, w5])
def s1383 : State := (0, [w179, w3, w219, w1, w0, w2, w5])
def s1384 : State := (0, [w230, w3, w219, w1, w0, w2, w5])
def s1385 : State := (0, [w231, w5, w219, w1, w0, w2, w3])
def s1386 : State := (0, [w232, w5, w219, w1, w0, w2, w3])
def s1387 : State := (0, [w27, w0, w219, w1, w4, w2, w3])
def s1388 : State := (0, [w28, w0, w219, w1, w4, w2, w3])
def s1389 : State := (1, [w30, w1, w4, w0, w2, w3, w5])
def s1390 : State := (0, [w266, w30, w4, w0, w2, w3, w5])
def s1391 : State := (0, [w1, w30, w4, w0, w2, w3, w5])
def s1392 : State := (0, [w4, w30, w1, w0, w2, w3, w5])
def s1393 : State := (0, [w29, w30, w1, w0, w2, w3, w5])
def s1394 : State := (0, [w61, w0, w1, w4, w2, w3, w5])
def w441 : W := 16807157692234339 * 2 ^ 54 + 14397142689509991
def s1395 : State := (0, [w441, w0, w1, w4, w2, w3, w5])
def s1396 : State := (0, [w42, w0, w1, w4, w2, w3, w5])
def w442 : W := 22884668003 * 2 ^ 54 + 137376576103
def s1397 : State := (0, [w442, w0, w1, w4, w2, w3, w5])
def s1398 : State := (0, [w355, w2, w1, w4, w0, w3, w5])
def w443 : W := 16878206853311144 * 2 ^ 54 + 14610189236814840
def s1399 : State := (0, [w443, w2, w1, w4, w0, w3, w5])
def s1400 : State := (0, [w330, w2, w1, w4, w0, w3, w5])
def w444 : W := 71072045744808 * 2 ^ 54 + 213183923880952
def s1401 : State := (0, [w444, w2, w1, w4, w0, w3, w5])
def s1402 : State := (0, [w403, w3, w1, w4, w0, w2, w5])
def w445 : W := 17934529364076886 * 2 ^ 54 + 17776886884189183
def s1403 : State := (0, [w445, w3, w1, w4, w0, w2, w5])
def s1404 : State := (0, [w382, w3, w1, w4, w0, w2, w5])
def w446 : W := 1127394556510550 * 2 ^ 54 + 3379881571255295
def s1405 : State := (0, [w446, w3, w1, w4, w0, w2, w5])
def w447 : W := 16523460742217728 * 2 ^ 54 + 14397005254098944
def s1406 : State := (0, [w447, w5, w1, w4, w0, w2, w3])
def w448 : W := 18014375623632896 * 2 ^ 54 + 18014398501208064
def s1407 : State := (0, [w448, w5, w1, w4, w0, w2, w3])
def w449 : W := 283674065348608 * 2 ^ 54 + 58834944
def s1408 : State := (0, [w449, w5, w1, w4, w0, w2, w3])
def w450 : W := 1207240816066560 * 2 ^ 54 + 3617393188274176
def s1409 : State := (0, [w450, w5, w1, w4, w0, w2, w3])
def s1410 : State := (0, [w29, w1, w30, w0, w2, w3, w5])
def s1411 : State := (0, [w266, w4, w30, w0, w2, w3, w5])
def s1412 : State := (1, [w219, w30, w0, w2, w3, w5])
def s1413 : State := (0, [w219, w1, w30, w0, w2, w3, w5])
def s1414 : State := (0, [w219, w4, w30, w0, w2, w3, w5])
def s1415 : State := (0, [w6, w0, w30, w4, w2, w3, w5])
def s1416 : State := (0, [w8, w0, w30, w4, w2, w3, w5])
def s1417 : State := (0, [w49, w2, w30, w4, w0, w3, w5])
def s1418 : State := (0, [w50, w2, w30, w4, w0, w3, w5])
def s1419 : State := (0, [w262, w3, w30, w4, w0, w2, w5])
def s1420 : State := (0, [w265, w3, w30, w4, w0, w2, w5])
def s1421 : State := (0, [w51, w5, w30, w4, w0, w2, w3])
def s1422 : State := (0, [w52, w5, w30, w4, w0, w2, w3])
def s1423 : State := (0, [w27, w0, w30, w1, w4, w2, w3])
def s1424 : State := (0, [w28, w0, w30, w1, w4, w2, w3])
def s1425 : State := (1, [w275, w1, w5, w0, w2, w3, w4])
def s1426 : State := (0, [w275, w1, w5, w0, w2, w3, w4])
def s1427 : State := (1, [w1, w5, w0, w2, w3, w4])
def s1428 : State := (0, [w1, w275, w5, w0, w2, w3, w4])
def s1429 : State := (0, [w1, w1, w5, w0, w2, w3, w4])
def s1430 : State := (0, [w7, w1, w5, w0, w2, w3, w4])
def s1431 : State := (0, [w52, w275, w5, w0, w2, w3, w4])
def s1432 : State := (0, [w52, w1, w5, w0, w2, w3, w4])
def s1433 : State := (0, [w275, w5, w1, w0, w2, w3, w4])
def s1434 : State := (1, [w5, w1, w0, w2, w3, w4])
def s1435 : State := (0, [w5, w275, w1, w0, w2, w3, w4])
def s1436 : State := (0, [w5, w5, w1, w0, w2, w3, w4])
def s1437 : State := (0, [w7, w5, w1, w0, w2, w3, w4])
def s1438 : State := (0, [w276, w275, w1, w0, w2, w3, w4])
def s1439 : State := (0, [w276, w5, w1, w0, w2, w3, w4])
def s1440 : State := (0, [w22, w0, w1, w5, w2, w3, w4])
def w451 : W := 1490488780190307 * 2 ^ 54 + 4503187281801831
def s1441 : State := (0, [w451, w0, w1, w5, w2, w3, w4])
def s1442 : State := (0, [w81, w0, w1, w5, w2, w3, w4])
def w452 : W := 283696922423907 * 2 ^ 54 + 886261372547687
def s1443 : State := (0, [w452, w0, w1, w5, w2, w3, w4])
def s1444 : State := (0, [w317, w2, w1, w5, w0, w3, w4])
def w453 : W := 5886458310116008 * 2 ^ 54 + 17163324761293816
def s1445 : State := (0, [w453, w2, w1, w5, w0, w3, w4])
def s1446 : State := (0, [w345, w2, w1, w5, w0, w3, w4])
def w454 : W := 4679666452349608 * 2 ^ 54 + 13546398852039672
def s1447 : State := (0, [w454, w2, w1, w5, w0, w3, w4])
def s1448 : State := (0, [w371, w3, w1, w5, w0, w2, w4])
def w455 : W := 13310542331511126 * 2 ^ 54 + 17972613644026879
def s1449 : State := (0, [w455, w3, w1, w5, w0, w2, w4])
def s1450 : State := (0, [w395, w3, w1, w5, w0, w2, w4])
def w456 : W := 12103750473744726 * 2 ^ 54 + 14355687734772735
def s1451 : State := (0, [w456, w3, w1, w5, w0, w2, w4])
def s1452 : State := (0, [w417, w4, w1, w5, w0, w2, w3])
def w457 : W := 18013926665332736 * 2 ^ 54 + 18013931230460928
def s1453 : State := (0, [w457, w4, w1, w5, w0, w2, w3])
def s1454 : State := (0, [w437, w4, w1, w5, w0, w2, w3])
def w458 : W := 16807134807566336 * 2 ^ 54 + 14397005321206784
def s1455 : State := (0, [w458, w4, w1, w5, w0, w2, w3])
def s1456 : State := (1, [w51, w275, w0, w2, w3, w4])
def s1457 : State := (0, [w51, w1, w275, w0, w2, w3, w4])
def s1458 : State := (0, [w51, w5, w275, w0, w2, w3, w4])
def s1459 : State := (0, [w52, w5, w275, w0, w2, w3, w4])
def s1460 : State := (0, [w276, w1, w275, w0, w2, w3, w4])
def s1461 : State := (0, [w27, w0, w275, w1, w2, w3, w4])
def s1462 : State := (0, [w28, w0, w275, w1, w2, w3, w4])
def s1463 : State := (1, [w51, w1, w5, w0, w2, w3, w4])
def s1464 : State := (0, [w1, w51, w5, w0, w2, w3, w4])
def s1465 : State := (0, [w51, w1, w5, w0, w2, w3, w4])
def s1466 : State := (0, [w276, w51, w5, w0, w2, w3, w4])
def s1467 : State := (0, [w276, w1, w5, w0, w2, w3, w4])
def s1468 : State := (0, [w5, w51, w1, w0, w2, w3, w4])
def s1469 : State := (0, [w51, w5, w1, w0, w2, w3, w4])
def s1470 : State := (0, [w52, w51, w1, w0, w2, w3, w4])
def s1471 : State := (0, [w52, w5, w1, w0, w2, w3, w4])
def w459 : W := 4563931649 * 2 ^ 54 + 886343748563463
def s1472 : State := (0, [w459, w0, w1, w5, w2, w3, w4])
def s1473 : State := (0, [w44, w0, w1, w5, w2, w3, w4])
def w460 : W := 17730701559465348 * 2 ^ 54 + 17128054702083456
def s1474 : State := (0, [w460, w0, w1, w5, w2, w3, w4])
def s1475 : State := (0, [w67, w0, w1, w5, w2, w3, w4])
def w461 : W := 4750592459801216 * 2 ^ 54 + 13759167178081152
def s1476 : State := (0, [w461, w2, w1, w5, w0, w3, w4])
def s1477 : State := (0, [w332, w2, w1, w5, w0, w3, w4])
def w462 : W := 12980113663595781 * 2 ^ 54 + 4255231272565767
def s1478 : State := (0, [w462, w2, w1, w5, w0, w3, w4])
def s1479 : State := (0, [w361, w2, w1, w5, w0, w3, w4])
def w463 : W := 12949326398488836 * 2 ^ 54 + 17735105383498631
def s1480 : State := (0, [w463, w3, w1, w5, w0, w2, w4])
def s1481 : State := (0, [w384, w3, w1, w5, w0, w2, w4])
def w464 : W := 4781379724908161 * 2 ^ 54 + 279293067148288
def s1482 : State := (0, [w464, w3, w1, w5, w0, w2, w4])
def s1483 : State := (0, [w409, w3, w1, w5, w0, w2, w4])
def w465 : W := 16523460742217728 * 2 ^ 54 + 18012199494499328
def s1484 : State := (0, [w465, w4, w1, w5, w0, w2, w3])
def s1485 : State := (0, [w428, w4, w1, w5, w0, w2, w3])
def w466 : W := 1207245381179269 * 2 ^ 54 + 2198956147591
def s1486 : State := (0, [w466, w4, w1, w5, w0, w2, w3])
def s1487 : State := (0, [w449, w4, w1, w5, w0, w2, w3])
def s1488 : State := (1, [w275, w51, w0, w2, w3, w4])
def s1489 : State := (0, [w275, w1, w51, w0, w2, w3, w4])
def s1490 : State := (0, [w275, w5, w51, w0, w2, w3, w4])
def s1491 : State := (0, [w52, w1, w51, w0, w2, w3, w4])
def s1492 : State := (0, [w276, w5, w51, w0, w2, w3, w4])
def s1493 : State := (0, [w26, w0, w51, w5, w2, w3, w4])
def s1494 : State := (0, [w9, w0, w51, w5, w2, w3, w4])
def s1495 : State := (0, [w29, w4, w51, w5, w0, w2, w3])
def s1496 : State := (0, [w30, w4, w51, w5, w0, w2, w3])
def s1497 : State := (0, [w27, w0, w51, w1, w2, w3, w4])
def s1498 : State := (0, [w28, w0, w51, w1, w2, w3, w4])
def s1499 : State := (0, [w181, w3, w51, w1, w0, w2, w4])
def s1500 : State := (0, [w280, w3, w51, w1, w0, w2, w4])
def s1501 : State := (0, [w231, w4, w51, w1, w0, w2, w3])
def s1502 : State := (0, [w282, w4, w51, w1, w0, w2, w3])
def s1503 : State := (1, [w52, w1, w5, w0, w2, w3, w4])
def s1504 : State := (0, [w1, w52, w5, w0, w2, w3, w4])
def s1505 : State := (0, [w275, w52, w5, w0, w2, w3, w4])
def s1506 : State := (0, [w51, w52, w1, w0, w2, w3, w4])
def s1507 : State := (0, [w5, w52, w1, w0, w2, w3, w4])
def s1508 : State := (0, [w24, w0, w1, w5, w2, w3, w4])
def w467 : W := 283696923604967 * 2 ^ 54 + 886343785775079
def s1509 : State := (0, [w467, w0, w1, w5, w2, w3, w4])
def s1510 : State := (0, [w83, w0, w1, w5, w2, w3, w4])
def w468 : W := 283692358492258 * 2 ^ 54 + 886343777501280
def s1511 : State := (0, [w468, w0, w1, w5, w2, w3, w4])
def s1512 : State := (0, [w319, w2, w1, w5, w0, w3, w4])
def w469 : W := 4750593811765165 * 2 ^ 54 + 13759167244271615
def s1513 : State := (0, [w469, w2, w1, w5, w0, w3, w4])
def s1514 : State := (0, [w347, w2, w1, w5, w0, w3, w4])
def w470 : W := 4750589246652456 * 2 ^ 54 + 13759167235997816
def s1515 : State := (0, [w470, w2, w1, w5, w0, w3, w4])
def s1516 : State := (0, [w373, w3, w1, w5, w0, w2, w4])
def w471 : W := 13230823175755735 * 2 ^ 54 + 17735105443151871
def s1517 : State := (0, [w471, w3, w1, w5, w0, w2, w4])
def s1518 : State := (0, [w397, w3, w1, w5, w0, w2, w4])
def w472 : W := 13230818610643026 * 2 ^ 54 + 17735105434878072
def s1519 : State := (0, [w472, w3, w1, w5, w0, w2, w4])
def s1520 : State := (0, [w419, w4, w1, w5, w0, w2, w3])
def w473 : W := 16807139372679045 * 2 ^ 54 + 18012199553335175
def s1521 : State := (0, [w473, w4, w1, w5, w0, w2, w3])
def s1522 : State := (0, [w439, w4, w1, w5, w0, w2, w3])
def w474 : W := 16807134807566336 * 2 ^ 54 + 18012199545061376
def s1523 : State := (0, [w474, w4, w1, w5, w0, w2, w3])
def s1524 : State := (0, [w275, w5, w52, w0, w2, w3, w4])
def s1525 : State := (0, [w51, w1, w52, w0, w2, w3, w4])
def s1526 : State := (1, [w276, w52, w0, w2, w3, w4])
def s1527 : State := (0, [w276, w1, w52, w0, w2, w3, w4])
def s1528 : State := (0, [w276, w5, w52, w0, w2, w3, w4])
def s1529 : State := (0, [w26, w0, w52, w5, w2, w3, w4])
def s1530 : State := (0, [w9, w0, w52, w5, w2, w3, w4])
def s1531 : State := (0, [w29, w4, w52, w5, w0, w2, w3])
def s1532 : State := (0, [w30, w4, w52, w5, w0, w2, w3])
def s1533 : State := (0, [w27, w0, w52, w1, w2, w3, w4])
def s1534 : State := (0, [w28, w0, w52, w1, w2, w3, w4])
def s1535 : State := (1, [w276, w1, w5, w0, w2, w3, w4])
def s1536 : State := (0, [w51, w276, w5, w0, w2, w3, w4])
def s1537 : State := (0, [w1, w276, w5, w0, w2, w3, w4])
def s1538 : State := (0, [w5, w276, w1, w0, w2, w3, w4])
def s1539 : State := (0, [w275, w276, w1, w0, w2, w3, w4])
def s1540 : State := (0, [w65, w0, w1, w5, w2, w3, w4])
def w475 : W := 16807606622941795 * 2 ^ 54 + 14397554981204583
def s1541 : State := (0, [w475, w0, w1, w5, w2, w3, w4])
def s1542 : State := (0, [w46, w0, w1, w5, w2, w3, w4])
def w476 : W := 283696922423907 * 2 ^ 54 + 82448085607
def s1543 : State := (0, [w476, w0, w1, w5, w2, w3, w4])
def s1544 : State := (0, [w359, w2, w1, w5, w0, w3, w4])
def w477 : W := 16594842168541864 * 2 ^ 54 + 14610240977748984
def s1545 : State := (0, [w477, w2, w1, w5, w0, w3, w4])
def s1546 : State := (0, [w334, w2, w1, w5, w0, w3, w4])
def w478 : W := 70932468023976 * 2 ^ 54 + 212768444630008
def s1547 : State := (0, [w478, w2, w1, w5, w0, w3, w4])
def s1548 : State := (0, [w407, w3, w1, w5, w0, w2, w4])
def w479 : W := 17932470052716886 * 2 ^ 54 + 17776890306626559
def s1549 : State := (0, [w479, w3, w1, w5, w0, w2, w4])
def s1550 : State := (0, [w386, w3, w1, w5, w0, w2, w4])
def w480 : W := 1408560352198998 * 2 ^ 54 + 3379417773507583
def s1551 : State := (0, [w480, w3, w1, w5, w0, w2, w4])
def s1552 : State := (0, [w447, w4, w1, w5, w0, w2, w3])
def w481 : W := 16807583765866496 * 2 ^ 54 + 18012666832354304
def s1553 : State := (1, [w481, w1, w5, w0, w2, w3])
def s1554 : State := (0, [w481, w276, w1, w5, w0, w2, w3])
def s1555 : State := (0, [w481, w4, w1, w5, w0, w2, w3])
def s1556 : State := (0, [w430, w4, w1, w5, w0, w2, w3])
def w482 : W := 283674065348608 * 2 ^ 54 + 3615194299235328
def s1557 : State := (1, [w482, w1, w5, w0, w2, w3])
def s1558 : State := (0, [w482, w276, w1, w5, w0, w2, w3])
def s1559 : State := (0, [w482, w4, w1, w5, w0, w2, w3])
def s1560 : State := (0, [w275, w1, w276, w0, w2, w3, w4])
def s1561 : State := (0, [w51, w5, w276, w0, w2, w3, w4])
def s1562 : State := (1, [w52, w276, w0, w2, w3, w4])
def s1563 : State := (0, [w52, w1, w276, w0, w2, w3, w4])
def s1564 : State := (0, [w52, w5, w276, w0, w2, w3, w4])
def s1565 : State := (0, [w27, w0, w276, w1, w2, w3, w4])
def s1566 : State := (0, [w28, w0, w276, w1, w2, w3, w4])
def s1567 : State := (0, [w181, w3, w276, w1, w0, w2, w4])
def s1568 : State := (0, [w280, w3, w276, w1, w0, w2, w4])
def s1569 : State := (0, [w231, w4, w276, w1, w0, w2, w3])
def s1570 : State := (0, [w282, w4, w276, w1, w0, w2, w3])
def s1571 : State := (1, [w103, w2, w3, w0, w1, w4, w5])
def s1572 : State := (0, [w103, w2, w3, w0, w1, w4, w5])
def s1573 : State := (1, [w2, w3, w0, w1, w4, w5])
def s1574 : State := (0, [w2, w103, w3, w0, w1, w4, w5])
def s1575 : State := (0, [w2, w2, w3, w0, w1, w4, w5])
def s1576 : State := (0, [w7, w2, w3, w0, w1, w4, w5])
def s1577 : State := (0, [w166, w103, w3, w0, w1, w4, w5])
def s1578 : State := (0, [w166, w2, w3, w0, w1, w4, w5])
def s1579 : State := (0, [w103, w3, w2, w0, w1, w4, w5])
def s1580 : State := (1, [w3, w2, w0, w1, w4, w5])
def s1581 : State := (0, [w3, w103, w2, w0, w1, w4, w5])
def s1582 : State := (0, [w3, w3, w2, w0, w1, w4, w5])
def s1583 : State := (0, [w7, w3, w2, w0, w1, w4, w5])
def s1584 : State := (0, [w104, w103, w2, w0, w1, w4, w5])
def s1585 : State := (0, [w104, w3, w2, w0, w1, w4, w5])
def s1586 : State := (0, [w90, w0, w2, w3, w1, w4, w5])
def w483 : W := 283696922423907 * 2 ^ 54 + 14399204273812479
def s1587 : State := (1, [w483, w2, w3, w1, w4, w5])
def s1588 : State := (0, [w483, w103, w2, w3, w1, w4, w5])
def s1589 : State := (0, [w483, w0, w2, w3, w1, w4, w5])
def s1590 : State := (0, [w140, w0, w2, w3, w1, w4, w5])
def w484 : W := 283696922423907 * 2 ^ 54 + 886343748677639
def s1591 : State := (1, [w484, w2, w3, w1, w4, w5])
def s1592 : State := (0, [w484, w103, w2, w3, w1, w4, w5])
def s1593 : State := (0, [w484, w0, w2, w3, w1, w4, w5])
def s1594 : State := (0, [w309, w1, w2, w3, w0, w4, w5])
def w485 : W := 1206796422879109 * 2 ^ 54 + 17128137175220223
def s1595 : State := (1, [w485, w2, w3, w0, w4, w5])
def s1596 : State := (0, [w485, w103, w2, w3, w0, w4, w5])
def s1597 : State := (0, [w485, w1, w2, w3, w0, w4, w5])
def s1598 : State := (0, [w351, w1, w2, w3, w0, w4, w5])
def w486 : W := 1206796422879109 * 2 ^ 54 + 3615276650085383
def s1599 : State := (1, [w486, w2, w3, w0, w4, w5])
def s1600 : State := (0, [w486, w103, w2, w3, w0, w4, w5])
def s1601 : State := (0, [w486, w1, w2, w3, w0, w4, w5])
def w487 : W := 0 * 2 ^ 54 + 13510798940831744
def s1602 : State := (0, [w487, w4, w2, w3, w0, w1, w5])
def w488 : W := 16807134807566336 * 2 ^ 54 + 18014261137637368
def s1603 : State := (1, [w488, w2, w3, w0, w1, w5])
def s1604 : State := (0, [w488, w103, w2, w3, w0, w1, w5])
def s1605 : State := (0, [w488, w4, w2, w3, w0, w1, w5])
def w489 : W := 0 * 2 ^ 54 + 2061584303096
def s1606 : State := (0, [w489, w4, w2, w3, w0, w1, w5])
def w490 : W := 16807134807566336 * 2 ^ 54 + 4501400612502528
def s1607 : State := (1, [w490, w2, w3, w0, w1, w5])
def s1608 : State := (0, [w490, w103, w2, w3, w0, w1, w5])
def s1609 : State := (0, [w490, w4, w2, w3, w0, w1, w5])
def w491 : W := 0 * 2 ^ 54 + 13512860466413568
def s1610 : State := (0, [w491, w5, w2, w3, w0, w1, w4])
def w492 : W := 17730701558284288 * 2 ^ 54 + 18014398501094392
def s1611 : State := (1, [w492, w2, w3, w0, w1, w4])
def s1612 : State := (0, [w492, w103, w2, w3, w0, w1, w4])
def s1613 : State := (0, [w492, w5, w2, w3, w0, w1, w4])
def w493 : W := 0 * 2 ^ 54 + 58721272
def s1614 : State := (0, [w493, w5, w2, w3, w0, w1, w4])
def w494 : W := 17730701558284288 * 2 ^ 54 + 4501537975959552
def s1615 : State := (1, [w494, w2, w3, w0, w1, w4])
def s1616 : State := (0, [w494, w103, w2, w3, w0, w1, w4])
def s1617 : State := (0, [w494, w5, w2, w3, w0, w1, w4])
def s1618 : State := (1, [w267, w103, w0, w1, w4, w5])
def s1619 : State := (0, [w267, w2, w103, w0, w1, w4, w5])
def s1620 : State := (0, [w267, w3, w103, w0, w1, w4, w5])
def s1621 : State := (0, [w166, w3, w103, w0, w1, w4, w5])
def s1622 : State := (0, [w104, w2, w103, w0, w1, w4, w5])
def s1623 : State := (0, [w85, w0, w103, w3, w1, w4, w5])
def s1624 : State := (0, [w86, w0, w103, w3, w1, w4, w5])
def s1625 : State := (0, [w49, w1, w103, w3, w0, w4, w5])
def s1626 : State := (0, [w121, w1, w103, w3, w0, w4, w5])
def s1627 : State := (0, [w268, w4, w103, w3, w0, w1, w5])
def s1628 : State := (0, [w271, w4, w103, w3, w0, w1, w5])
def s1629 : State := (0, [w122, w5, w103, w3, w0, w1, w4])
def s1630 : State := (0, [w123, w5, w103, w3, w0, w1, w4])
def s1631 : State := (0, [w152, w0, w103, w2, w1, w4, w5])
def s1632 : State := (0, [w120, w0, w103, w2, w1, w4, w5])
def s1633 : State := (0, [w262, w1, w103, w2, w0, w4, w5])
def s1634 : State := (0, [w264, w1, w103, w2, w0, w4, w5])
def s1635 : State := (0, [w179, w4, w103, w2, w0, w1, w5])
def s1636 : State := (0, [w180, w4, w103, w2, w0, w1, w5])
def s1637 : State := (0, [w181, w5, w103, w2, w0, w1, w4])
def s1638 : State := (0, [w182, w5, w103, w2, w0, w1, w4])
def s1639 : State := (0, [w27, w0, w103, w2, w3, w1, w4])
def s1640 : State := (0, [w28, w0, w103, w2, w3, w1, w4])
def s1641 : State := (1, [w267, w2, w3, w0, w1, w4, w5])
def s1642 : State := (0, [w2, w267, w3, w0, w1, w4, w5])
def s1643 : State := (0, [w267, w2, w3, w0, w1, w4, w5])
def s1644 : State := (0, [w104, w267, w3, w0, w1, w4, w5])
def s1645 : State := (0, [w104, w2, w3, w0, w1, w4, w5])
def s1646 : State := (0, [w3, w267, w2, w0, w1, w4, w5])
def s1647 : State := (0, [w267, w3, w2, w0, w1, w4, w5])
def s1648 : State := (0, [w166, w267, w2, w0, w1, w4, w5])
def s1649 : State := (0, [w166, w3, w2, w0, w1, w4, w5])
def w495 : W := 281497563578978 * 2 ^ 54 + 879745705820775
def s1650 : State := (0, [w495, w0, w2, w3, w1, w4, w5])
def s1651 : State := (0, [w108, w0, w2, w3, w1, w4, w5])
def w496 : W := 17699914590388636 * 2 ^ 54 + 17101666448179608
def s1652 : State := (0, [w496, w0, w2, w3, w1, w4, w5])
def s1653 : State := (0, [w128, w0, w2, w3, w1, w4, w5])
def w497 : W := 1197999524545412 * 2 ^ 54 + 3590536833139591
def s1654 : State := (0, [w497, w1, w2, w3, w0, w4, w5])
def s1655 : State := (0, [w324, w1, w2, w3, w0, w4, w5])
def w498 : W := 16783412629422202 * 2 ^ 54 + 14390875320860792
def s1656 : State := (0, [w498, w1, w2, w3, w0, w4, w5])
def s1657 : State := (0, [w339, w1, w2, w3, w0, w4, w5])
def w499 : W := 16782945551712256 * 2 ^ 54 + 17979214204485632
def s1658 : State := (0, [w499, w4, w2, w3, w0, w1, w5])
def w500 : W := 18005601409821694 * 2 ^ 54 + 18014397502849023
def s1659 : State := (0, [w500, w4, w2, w3, w0, w1, w5])
def w501 : W := 1198466602255358 * 2 ^ 54 + 2197949514751
def s1660 : State := (0, [w501, w4, w2, w3, w0, w1, w5])
def w502 : W := 24189255854080 * 2 ^ 54 + 32985348848640
def s1661 : State := (0, [w502, w4, w2, w3, w0, w1, w5])
def w503 : W := 17699914561617920 * 2 ^ 54 + 17981412086906880
def s1662 : State := (0, [w503, w5, w2, w3, w0, w1, w4])
def w504 : W := 18012199150633982 * 2 ^ 54 + 18014398509466623
def s1663 : State := (0, [w504, w5, w2, w3, w0, w1, w4])
def w505 : W := 281497592349694 * 2 ^ 54 + 67093503
def s1664 : State := (0, [w505, w5, w2, w3, w0, w1, w4])
def w506 : W := 30786996666368 * 2 ^ 54 + 32986355466240
def s1665 : State := (0, [w506, w5, w2, w3, w0, w1, w4])
def s1666 : State := (1, [w103, w267, w0, w1, w4, w5])
def s1667 : State := (0, [w103, w2, w267, w0, w1, w4, w5])
def s1668 : State := (0, [w103, w3, w267, w0, w1, w4, w5])
def s1669 : State := (0, [w166, w2, w267, w0, w1, w4, w5])
def s1670 : State := (0, [w104, w3, w267, w0, w1, w4, w5])
def s1671 : State := (0, [w27, w0, w267, w2, w3, w1, w4])
def s1672 : State := (0, [w28, w0, w267, w2, w3, w1, w4])
def s1673 : State := (1, [w166, w2, w3, w0, w1, w4, w5])
def s1674 : State := (0, [w2, w166, w3, w0, w1, w4, w5])
def s1675 : State := (0, [w103, w166, w3, w0, w1, w4, w5])
def s1676 : State := (0, [w267, w166, w2, w0, w1, w4, w5])
def s1677 : State := (0, [w3, w166, w2, w0, w1, w4, w5])
def s1678 : State := (0, [w92, w0, w2, w3, w1, w4, w5])
def w507 : W := 5034285095449323 * 2 ^ 54 + 1097450015158887
def s1679 : State := (0, [w507, w0, w2, w3, w1, w4, w5])
def s1680 : State := (0, [w142, w0, w2, w3, w1, w4, w5])
def w508 : W := 283691553173571 * 2 ^ 54 + 851143303377511
def s1681 : State := (0, [w508, w0, w2, w3, w1, w4, w5])
def s1682 : State := (0, [w311, w1, w2, w3, w0, w4, w5])
def w509 : W := 5886458579605421 * 2 ^ 54 + 3652113510956935
def s1683 : State := (0, [w509, w1, w2, w3, w0, w4, w5])
def s1684 : State := (0, [w353, w1, w2, w3, w0, w4, w5])
def w510 : W := 1135865037329669 * 2 ^ 54 + 3405806799175559
def s1685 : State := (0, [w510, w1, w2, w3, w0, w4, w5])
def w511 : W := 4679521496530944 * 2 ^ 54 + 246290605654016
def s1686 : State := (0, [w511, w4, w2, w3, w0, w1, w5])
def w512 : W := 16878206853311144 * 2 ^ 54 + 18012215659461632
def s1687 : State := (0, [w512, w4, w2, w3, w0, w1, w5])
def w513 : W := 71072045744808 * 2 ^ 54 + 16106127360
def s1688 : State := (0, [w513, w4, w2, w3, w0, w1, w5])
def w514 : W := 12127613311035392 * 2 ^ 54 + 17765908947680256
def s1689 : State := (0, [w514, w4, w2, w3, w0, w1, w5])
def w515 : W := 4750588164177920 * 2 ^ 54 + 246306710749184
def s1690 : State := (0, [w515, w5, w2, w3, w0, w1, w4])
def w516 : W := 17730706936382120 * 2 ^ 54 + 18014398443405312
def s1691 : State := (0, [w516, w5, w2, w3, w0, w1, w4])
def w517 : W := 5378097832 * 2 ^ 54 + 1032192
def s1692 : State := (0, [w517, w5, w2, w3, w0, w1, w4])
def w518 : W := 12980113394106368 * 2 ^ 54 + 17768091731623936
def s1693 : State := (0, [w518, w5, w2, w3, w0, w1, w4])
def s1694 : State := (0, [w103, w3, w166, w0, w1, w4, w5])
def s1695 : State := (0, [w267, w2, w166, w0, w1, w4, w5])
def s1696 : State := (1, [w104, w166, w0, w1, w4, w5])
def s1697 : State := (0, [w104, w2, w166, w0, w1, w4, w5])
def s1698 : State := (0, [w104, w3, w166, w0, w1, w4, w5])
def s1699 : State := (0, [w152, w0, w166, w2, w1, w4, w5])
def s1700 : State := (0, [w120, w0, w166, w2, w1, w4, w5])
def s1701 : State := (0, [w262, w1, w166, w2, w0, w4, w5])
def s1702 : State := (0, [w264, w1, w166, w2, w0, w4, w5])
def s1703 : State := (0, [w179, w4, w166, w2, w0, w1, w5])
def s1704 : State := (0, [w180, w4, w166, w2, w0, w1, w5])
def s1705 : State := (0, [w181, w5, w166, w2, w0, w1, w4])
def s1706 : State := (0, [w182, w5, w166, w2, w0, w1, w4])
def s1707 : State := (0, [w27, w0, w166, w2, w3, w1, w4])
def s1708 : State := (0, [w28, w0, w166, w2, w3, w1, w4])
def s1709 : State := (1, [w104, w2, w3, w0, w1, w4, w5])
def s1710 : State := (0, [w267, w104, w3, w0, w1, w4, w5])
def s1711 : State := (0, [w2, w104, w3, w0, w1, w4, w5])
def s1712 : State := (0, [w3, w104, w2, w0, w1, w4, w5])
def s1713 : State := (0, [w103, w104, w2, w0, w1, w4, w5])
def s1714 : State := (0, [w126, w0, w2, w3, w1, w4, w5])
def w519 : W := 13233023339787127 * 2 ^ 54 + 4264043505906279
def s1715 : State := (0, [w519, w0, w2, w3, w1, w4, w5])
def s1716 : State := (0, [w110, w0, w2, w3, w1, w4, w5])
def w520 : W := 2204728095265 * 2 ^ 54 + 41798588822112
def s1717 : State := (0, [w520, w0, w2, w3, w1, w4, w5])
def s1718 : State := (0, [w337, w1, w2, w3, w0, w4, w5])
def w521 : W := 13310546895574999 * 2 ^ 54 + 4461402387267463
def s1719 : State := (0, [w521, w1, w2, w3, w0, w4, w5])
def s1720 : State := (0, [w326, w1, w2, w3, w0, w4, w5])
def w522 : W := 79728283883137 * 2 ^ 54 + 239157470183296
def s1721 : State := (0, [w522, w1, w2, w3, w0, w4, w5])
def w523 : W := 12103424055181312 * 2 ^ 54 + 4222124657999872
def s1722 : State := (0, [w523, w4, w2, w3, w0, w1, w5])
def w524 : W := 17934529364076886 * 2 ^ 54 + 18012319812418567
def s1723 : State := (0, [w524, w4, w2, w3, w0, w1, w5])
def w525 : W := 1127394556510550 * 2 ^ 54 + 120259084295
def s1724 : State := (0, [w525, w4, w2, w3, w0, w1, w5])
def w526 : W := 4703710752385024 * 2 ^ 54 + 13790074895334400
def s1725 : State := (0, [w526, w4, w2, w3, w0, w1, w5])
def w527 : W := 12949326397440000 * 2 ^ 54 + 4222244909744128
def s1726 : State := (0, [w527, w5, w2, w3, w0, w1, w4])
def w528 : W := 18012193772536150 * 2 ^ 54 + 18014398449713159
def s1727 : State := (0, [w528, w5, w2, w3, w0, w1, w4])
def w529 : W := 281492214251862 * 2 ^ 54 + 7340039
def s1728 : State := (0, [w529, w5, w2, w3, w0, w1, w4])
def w530 : W := 4781375160844288 * 2 ^ 54 + 13792153532628992
def s1729 : State := (0, [w530, w5, w2, w3, w0, w1, w4])
def s1730 : State := (0, [w103, w2, w104, w0, w1, w4, w5])
def s1731 : State := (0, [w267, w3, w104, w0, w1, w4, w5])
def s1732 : State := (1, [w166, w104, w0, w1, w4, w5])
def s1733 : State := (0, [w166, w2, w104, w0, w1, w4, w5])
def s1734 : State := (0, [w166, w3, w104, w0, w1, w4, w5])
def s1735 : State := (0, [w85, w0, w104, w3, w1, w4, w5])
def s1736 : State := (0, [w86, w0, w104, w3, w1, w4, w5])
def s1737 : State := (0, [w49, w1, w104, w3, w0, w4, w5])
def s1738 : State := (0, [w121, w1, w104, w3, w0, w4, w5])
def s1739 : State := (0, [w268, w4, w104, w3, w0, w1, w5])
def s1740 : State := (0, [w271, w4, w104, w3, w0, w1, w5])
def s1741 : State := (0, [w122, w5, w104, w3, w0, w1, w4])
def s1742 : State := (0, [w123, w5, w104, w3, w0, w1, w4])
def s1743 : State := (0, [w27, w0, w104, w2, w3, w1, w4])
def s1744 : State := (0, [w28, w0, w104, w2, w3, w1, w4])
def s1745 : State := (1, [w268, w2, w4, w0, w1, w3, w5])
def s1746 : State := (0, [w268, w2, w4, w0, w1, w3, w5])
def s1747 : State := (1, [w2, w4, w0, w1, w3, w5])
def s1748 : State := (0, [w2, w268, w4, w0, w1, w3, w5])
def s1749 : State := (0, [w2, w2, w4, w0, w1, w3, w5])
def s1750 : State := (0, [w7, w2, w4, w0, w1, w3, w5])
def s1751 : State := (0, [w270, w268, w4, w0, w1, w3, w5])
def s1752 : State := (0, [w270, w2, w4, w0, w1, w3, w5])
def s1753 : State := (0, [w268, w4, w2, w0, w1, w3, w5])
def s1754 : State := (1, [w4, w2, w0, w1, w3, w5])
def s1755 : State := (0, [w4, w268, w2, w0, w1, w3, w5])
def s1756 : State := (0, [w4, w4, w2, w0, w1, w3, w5])
def s1757 : State := (0, [w7, w4, w2, w0, w1, w3, w5])
def s1758 : State := (0, [w271, w268, w2, w0, w1, w3, w5])
def s1759 : State := (0, [w271, w4, w2, w0, w1, w3, w5])
def s1760 : State := (0, [w94, w0, w2, w4, w1, w3, w5])
def w531 : W := 4963218418954851 * 2 ^ 54 + 14608248922436199
def s1761 : State := (0, [w531, w0, w2, w4, w1, w3, w5])
def s1762 : State := (0, [w144, w0, w2, w4, w1, w3, w5])
def w532 : W := 283696922423907 * 2 ^ 54 + 851159375950439
def s1763 : State := (0, [w532, w0, w2, w4, w1, w3, w5])
def s1764 : State := (0, [w313, w1, w2, w4, w0, w3, w5])
def w533 : W := 5886317919410053 * 2 ^ 54 + 17162909230563207
def s1765 : State := (0, [w533, w1, w2, w4, w0, w3, w5])
def s1766 : State := (0, [w355, w1, w2, w4, w0, w3, w5])
def w534 : W := 1206796422879109 * 2 ^ 54 + 3405819684077447
def s1767 : State := (0, [w534, w1, w2, w4, w0, w3, w5])
def s1768 : State := (0, [w487, w3, w2, w4, w0, w1, w5])
def w535 : W := 17910340108222806 * 2 ^ 54 + 17981396047873023
def s1769 : State := (0, [w535, w3, w2, w4, w0, w1, w5])
def s1770 : State := (0, [w511, w3, w2, w4, w0, w1, w5])
def w536 : W := 13230818611691862 * 2 ^ 54 + 4224306501387263
def s1771 : State := (0, [w536, w3, w2, w4, w0, w1, w5])
def w537 : W := 4679521487814656 * 2 ^ 54 + 13757089486733312
def s1772 : State := (0, [w537, w5, w2, w4, w0, w1, w3])
def w538 : W := 17730701567000576 * 2 ^ 54 + 18014398502125568
def s1773 : State := (1, [w538, w2, w4, w0, w1, w3])
def s1774 : State := (0, [w538, w268, w2, w4, w0, w1, w3])
def s1775 : State := (0, [w538, w5, w2, w4, w0, w1, w3])
def w539 : W := 8716288 * 2 ^ 54 + 59752448
def s1776 : State := (0, [w539, w5, w2, w4, w0, w1, w3])
def w540 : W := 13051180070469632 * 2 ^ 54 + 4257308955639808
def s1777 : State := (1, [w540, w2, w4, w0, w1, w3])
def s1778 : State := (0, [w540, w268, w2, w4, w0, w1, w3])
def s1779 : State := (0, [w540, w5, w2, w4, w0, w1, w3])
def s1780 : State := (1, [w269, w268, w0, w1, w3, w5])
def s1781 : State := (0, [w269, w2, w268, w0, w1, w3, w5])
def s1782 : State := (0, [w269, w4, w268, w0, w1, w3, w5])
def s1783 : State := (0, [w270, w4, w268, w0, w1, w3, w5])
def s1784 : State := (0, [w271, w2, w268, w0, w1, w3, w5])
def s1785 : State := (0, [w103, w3, w268, w4, w0, w1, w5])
def s1786 : State := (0, [w104, w3, w268, w4, w0, w1, w5])
def s1787 : State := (0, [w29, w1, w268, w2, w0, w3, w5])
def s1788 : State := (0, [w219, w1, w268, w2, w0, w3, w5])
def s1789 : State := (0, [w27, w0, w268, w2, w4, w1, w3])
def s1790 : State := (0, [w28, w0, w268, w2, w4, w1, w3])
def s1791 : State := (1, [w269, w2, w4, w0, w1, w3, w5])
def s1792 : State := (0, [w2, w269, w4, w0, w1, w3, w5])
def s1793 : State := (0, [w269, w2, w4, w0, w1, w3, w5])
def s1794 : State := (0, [w271, w269, w4, w0, w1, w3, w5])
def s1795 : State := (0, [w271, w2, w4, w0, w1, w3, w5])
def s1796 : State := (0, [w4, w269, w2, w0, w1, w3, w5])
def s1797 : State := (0, [w269, w4, w2, w0, w1, w3, w5])
def s1798 : State := (0, [w270, w269, w2, w0, w1, w3, w5])
def s1799 : State := (0, [w270, w4, w2, w0, w1, w3, w5])
def w541 : W := 283679407006240 * 2 ^ 54 + 886222516515424
def s1800 : State := (0, [w541, w0, w2, w4, w1, w3, w5])
def s1801 : State := (0, [w112, w0, w2, w4, w1, w3, w5])
def w542 : W := 16594527446304904 * 2 ^ 54 + 17128054727249304
def s1802 : State := (0, [w542, w0, w2, w4, w1, w3, w5])
def s1803 : State := (0, [w132, w0, w2, w4, w1, w3, w5])
def w543 : W := 70931385549440 * 2 ^ 54 + 3616856392744832
def s1804 : State := (0, [w543, w1, w2, w4, w0, w3, w5])
def s1805 : State := (0, [w328, w1, w2, w4, w0, w3, w5])
def w544 : W := 16807275467761704 * 2 ^ 54 + 14397420851019896
def s1806 : State := (0, [w544, w1, w2, w4, w0, w3, w5])
def s1807 : State := (0, [w343, w1, w2, w4, w0, w3, w5])
def w545 : W := 12103424055181312 * 2 ^ 54 + 17734985183134712
def s1808 : State := (0, [w545, w3, w2, w4, w0, w1, w5])
def s1809 : State := (0, [w500, w3, w2, w4, w0, w1, w5])
def w546 : W := 4774782798129832 * 2 ^ 54 + 279292060630016
def s1810 : State := (0, [w546, w3, w2, w4, w0, w1, w5])
def s1811 : State := (0, [w525, w3, w2, w4, w0, w1, w5])
def w547 : W := 16594527418580992 * 2 ^ 54 + 18014277176655872
def s1812 : State := (0, [w547, w5, w2, w4, w0, w1, w3])
def w548 : W := 18014380993014440 * 2 ^ 54 + 18014398509481976
def s1813 : State := (0, [w548, w5, w2, w4, w0, w1, w3])
def w549 : W := 283679434730152 * 2 ^ 54 + 67108856
def s1814 : State := (0, [w549, w5, w2, w4, w0, w1, w3])
def w550 : W := 1136174139703296 * 2 ^ 54 + 121265717248
def s1815 : State := (0, [w550, w5, w2, w4, w0, w1, w3])
def s1816 : State := (1, [w268, w269, w0, w1, w3, w5])
def s1817 : State := (0, [w268, w2, w269, w0, w1, w3, w5])
def s1818 : State := (0, [w268, w4, w269, w0, w1, w3, w5])
def s1819 : State := (0, [w270, w2, w269, w0, w1, w3, w5])
def s1820 : State := (0, [w271, w4, w269, w0, w1, w3, w5])
def s1821 : State := (0, [w49, w1, w269, w4, w0, w3, w5])
def s1822 : State := (0, [w121, w1, w269, w4, w0, w3, w5])
def s1823 : State := (0, [w179, w3, w269, w2, w0, w1, w5])
def s1824 : State := (0, [w230, w3, w269, w2, w0, w1, w5])
def s1825 : State := (0, [w27, w0, w269, w2, w4, w1, w3])
def s1826 : State := (0, [w28, w0, w269, w2, w4, w1, w3])
def s1827 : State := (1, [w270, w2, w4, w0, w1, w3, w5])
def s1828 : State := (0, [w2, w270, w4, w0, w1, w3, w5])
def s1829 : State := (0, [w268, w270, w4, w0, w1, w3, w5])
def s1830 : State := (0, [w269, w270, w2, w0, w1, w3, w5])
def s1831 : State := (0, [w4, w270, w2, w0, w1, w3, w5])
def s1832 : State := (0, [w96, w0, w2, w4, w1, w3, w5])
def w551 : W := 354763598918379 * 2 ^ 54 + 888405366535167
def s1833 : State := (0, [w551, w0, w2, w4, w1, w3, w5])
def s1834 : State := (0, [w146, w0, w2, w4, w1, w3, w5])
def w552 : W := 283691553173571 * 2 ^ 54 + 886327676104711
def s1835 : State := (0, [w552, w0, w2, w4, w1, w3, w5])
def s1836 : State := (0, [w315, w1, w2, w4, w0, w3, w5])
def w553 : W := 1206937083074477 * 2 ^ 54 + 3617341455613951
def s1837 : State := (1, [w553, w2, w4, w0, w3, w5])
def s1838 : State := (0, [w553, w270, w2, w4, w0, w3, w5])
def s1839 : State := (0, [w553, w1, w2, w4, w0, w3, w5])
def s1840 : State := (0, [w357, w1, w2, w4, w0, w3, w5])
def w554 : W := 1135865037329669 * 2 ^ 54 + 3615263765183495
def s1841 : State := (1, [w554, w2, w4, w0, w3, w5])
def s1842 : State := (0, [w554, w270, w2, w4, w0, w3, w5])
def s1843 : State := (0, [w554, w1, w2, w4, w0, w3, w5])
def s1844 : State := (0, [w489, w3, w2, w4, w0, w1, w5])
def w555 : W := 13301890657436670 * 2 ^ 54 + 17735121548346367
def s1845 : State := (0, [w555, w3, w2, w4, w0, w1, w5])
def s1846 : State := (0, [w513, w3, w2, w4, w0, w1, w5])
def w556 : W := 13230818611691862 * 2 ^ 54 + 17733043857915911
def s1847 : State := (0, [w556, w3, w2, w4, w0, w1, w5])
def w557 : W := 71066676363264 * 2 ^ 54 + 2077690429440
def s1848 : State := (0, [w557, w5, w2, w4, w0, w1, w3])
def w558 : W := 17730706927665832 * 2 ^ 54 + 18014398442374136
def s1849 : State := (0, [w558, w5, w2, w4, w0, w1, w3])
def w559 : W := 5369381544 * 2 ^ 54 + 1016
def s1850 : State := (0, [w559, w5, w2, w4, w0, w1, w3])
def w560 : W := 17659634881921024 * 2 ^ 54 + 18012320751943680
def s1851 : State := (0, [w560, w5, w2, w4, w0, w1, w3])
def s1852 : State := (0, [w268, w4, w270, w0, w1, w3, w5])
def s1853 : State := (0, [w269, w2, w270, w0, w1, w3, w5])
def s1854 : State := (1, [w271, w270, w0, w1, w3, w5])
def s1855 : State := (0, [w271, w2, w270, w0, w1, w3, w5])
def s1856 : State := (0, [w271, w4, w270, w0, w1, w3, w5])
def s1857 : State := (0, [w49, w1, w270, w4, w0, w3, w5])
def s1858 : State := (0, [w121, w1, w270, w4, w0, w3, w5])
def s1859 : State := (0, [w29, w1, w270, w2, w0, w3, w5])
def s1860 : State := (0, [w219, w1, w270, w2, w0, w3, w5])
def s1861 : State := (0, [w27, w0, w270, w2, w4, w1, w3])
def s1862 : State := (0, [w28, w0, w270, w2, w4, w1, w3])
def s1863 : State := (1, [w271, w2, w4, w0, w1, w3, w5])
def s1864 : State := (0, [w269, w271, w4, w0, w1, w3, w5])
def s1865 : State := (0, [w2, w271, w4, w0, w1, w3, w5])
def s1866 : State := (0, [w4, w271, w2, w0, w1, w3, w5])
def s1867 : State := (0, [w268, w271, w2, w0, w1, w3, w5])
def s1868 : State := (0, [w130, w0, w2, w4, w1, w3, w5])
def w561 : W := 12127636195703395 * 2 ^ 54 + 4290431784975975
def s1869 : State := (0, [w561, w0, w2, w4, w1, w3, w5])
def s1870 : State := (0, [w114, w0, w2, w4, w1, w3, w5])
def w562 : W := 22884668003 * 2 ^ 54 + 35321778127463
def s1871 : State := (0, [w562, w0, w2, w4, w1, w3, w5])
def s1872 : State := (0, [w341, w1, w2, w4, w0, w3, w5])
def w563 : W := 13334409733914501 * 2 ^ 54 + 4467947917426567
def s1873 : State := (0, [w563, w1, w2, w4, w0, w3, w5])
def s1874 : State := (0, [w330, w1, w2, w4, w0, w3, w5])
def w564 : W := 1206796422879109 * 2 ^ 54 + 212837910578055
def s1875 : State := (0, [w564, w1, w2, w4, w0, w3, w5])
def s1876 : State := (0, [w523, w3, w2, w4, w0, w1, w5])
def w565 : W := 13255007867545942 * 2 ^ 54 + 17768090791067647
def s1877 : State := (1, [w565, w2, w4, w0, w1, w5])
def s1878 : State := (0, [w565, w271, w2, w4, w0, w1, w5])
def s1879 : State := (0, [w565, w3, w2, w4, w0, w1, w5])
def s1880 : State := (0, [w502, w3, w2, w4, w0, w1, w5])
def w566 : W := 1127394556510550 * 2 ^ 54 + 13512980784219135
def s1881 : State := (1, [w566, w2, w4, w0, w1, w5])
def s1882 : State := (0, [w566, w271, w2, w4, w0, w1, w5])
def s1883 : State := (0, [w566, w3, w2, w4, w0, w1, w5])
def w567 : W := 11843939254403072 * 2 ^ 54 + 4255109999493120
def s1884 : State := (0, [w567, w5, w2, w4, w0, w1, w3])
def w568 : W := 18014375614916608 * 2 ^ 54 + 18014398449728512
def s1885 : State := (0, [w568, w5, w2, w4, w0, w1, w3])
def w569 : W := 283674056632320 * 2 ^ 54 + 7355392
def s1886 : State := (0, [w569, w5, w2, w4, w0, w1, w3])
def w570 : W := 5886762303881216 * 2 ^ 54 + 13759288442880000
def s1887 : State := (0, [w570, w5, w2, w4, w0, w1, w3])
def s1888 : State := (0, [w268, w2, w271, w0, w1, w3, w5])
def s1889 : State := (0, [w269, w4, w271, w0, w1, w3, w5])
def s1890 : State := (1, [w270, w271, w0, w1, w3, w5])
def s1891 : State := (0, [w270, w2, w271, w0, w1, w3, w5])
def s1892 : State := (0, [w270, w4, w271, w0, w1, w3, w5])
def s1893 : State := (0, [w103, w3, w271, w4, w0, w1, w5])
def s1894 : State := (0, [w104, w3, w271, w4, w0, w1, w5])
def s1895 : State := (0, [w179, w3, w271, w2, w0, w1, w5])
def s1896 : State := (0, [w230, w3, w271, w2, w0, w1, w5])
def s1897 : State := (0, [w27, w0, w271, w2, w4, w1, w3])
def s1898 : State := (0, [w28, w0, w271, w2, w4, w1, w3])
def s1899 : State := (1, [w277, w2, w5, w0, w1, w3, w4])
def s1900 : State := (0, [w277, w2, w5, w0, w1, w3, w4])
def s1901 : State := (1, [w2, w5, w0, w1, w3, w4])
def s1902 : State := (0, [w2, w277, w5, w0, w1, w3, w4])
def s1903 : State := (0, [w2, w2, w5, w0, w1, w3, w4])
def s1904 : State := (0, [w7, w2, w5, w0, w1, w3, w4])
def s1905 : State := (0, [w123, w277, w5, w0, w1, w3, w4])
def s1906 : State := (0, [w123, w2, w5, w0, w1, w3, w4])
def s1907 : State := (0, [w277, w5, w2, w0, w1, w3, w4])
def s1908 : State := (1, [w5, w2, w0, w1, w3, w4])
def s1909 : State := (0, [w5, w277, w2, w0, w1, w3, w4])
def s1910 : State := (0, [w5, w5, w2, w0, w1, w3, w4])
def s1911 : State := (0, [w7, w5, w2, w0, w1, w3, w4])
def s1912 : State := (0, [w278, w277, w2, w0, w1, w3, w4])
def s1913 : State := (0, [w278, w5, w2, w0, w1, w3, w4])
def s1914 : State := (0, [w98, w0, w2, w5, w1, w3, w4])
def w571 : W := 5034285086601827 * 2 ^ 54 + 14610310481179239
def s1915 : State := (0, [w571, w0, w2, w5, w1, w3, w4])
def s1916 : State := (0, [w148, w0, w2, w5, w1, w3, w4])
def w572 : W := 283696922423907 * 2 ^ 54 + 851143304016487
def s1917 : State := (0, [w572, w0, w2, w5, w1, w3, w4])
def s1918 : State := (0, [w317, w1, w2, w5, w0, w3, w4])
def w573 : W := 5886457497130885 * 2 ^ 54 + 17163324709814151
def s1919 : State := (0, [w573, w1, w2, w5, w0, w3, w4])
def s1920 : State := (0, [w359, w1, w2, w5, w0, w3, w4])
def w574 : W := 1135869332952965 * 2 ^ 54 + 3404157532651399
def s1921 : State := (0, [w574, w1, w2, w5, w0, w3, w4])
def s1922 : State := (0, [w491, w3, w2, w5, w0, w1, w4])
def w575 : W := 17981406775869782 * 2 ^ 54 + 17981412152968191
def s1923 : State := (0, [w575, w3, w2, w5, w0, w1, w4])
def s1924 : State := (0, [w515, w3, w2, w5, w0, w1, w4])
def w576 : W := 13230818611691862 * 2 ^ 54 + 4222244975805439
def s1925 : State := (0, [w576, w3, w2, w5, w0, w1, w4])
def s1926 : State := (0, [w537, w4, w2, w5, w0, w1, w3])
def w577 : W := 16878201483929600 * 2 ^ 54 + 18014277243763712
def s1927 : State := (0, [w577, w4, w2, w5, w0, w1, w3])
def s1928 : State := (0, [w557, w4, w2, w5, w0, w1, w3])
def w578 : W := 12127613319751680 * 2 ^ 54 + 4255110066600960
def s1929 : State := (0, [w578, w4, w2, w5, w0, w1, w3])
def s1930 : State := (1, [w122, w277, w0, w1, w3, w4])
def s1931 : State := (0, [w122, w2, w277, w0, w1, w3, w4])
def s1932 : State := (0, [w122, w5, w277, w0, w1, w3, w4])
def s1933 : State := (0, [w123, w5, w277, w0, w1, w3, w4])
def s1934 : State := (0, [w278, w2, w277, w0, w1, w3, w4])
def s1935 : State := (0, [w27, w0, w277, w2, w1, w3, w4])
def s1936 : State := (0, [w28, w0, w277, w2, w1, w3, w4])
def s1937 : State := (1, [w122, w2, w5, w0, w1, w3, w4])
def s1938 : State := (0, [w2, w122, w5, w0, w1, w3, w4])
def s1939 : State := (0, [w122, w2, w5, w0, w1, w3, w4])
def s1940 : State := (0, [w278, w122, w5, w0, w1, w3, w4])
def s1941 : State := (0, [w278, w2, w5, w0, w1, w3, w4])
def s1942 : State := (0, [w5, w122, w2, w0, w1, w3, w4])
def s1943 : State := (0, [w122, w5, w2, w0, w1, w3, w4])
def s1944 : State := (0, [w123, w122, w2, w0, w1, w3, w4])
def s1945 : State := (0, [w123, w5, w2, w0, w1, w3, w4])
def w579 : W := 5369250336 * 2 ^ 54 + 886343778026080
def s1946 : State := (0, [w579, w0, w2, w5, w1, w3, w4])
def s1947 : State := (0, [w116, w0, w2, w5, w1, w3, w4])
def w580 : W := 17730701567131784 * 2 ^ 54 + 17128054724100504
def s1948 : State := (0, [w580, w0, w2, w5, w1, w3, w4])
def s1949 : State := (0, [w136, w0, w2, w5, w1, w3, w4])
def w581 : W := 1206796153389696 * 2 ^ 54 + 3616925910172544
def s1950 : State := (0, [w581, w1, w2, w5, w0, w3, w4])
def s1951 : State := (0, [w332, w1, w2, w5, w0, w3, w4])
def w582 : W := 16523910782992424 * 2 ^ 54 + 14397472591954040
def s1952 : State := (0, [w582, w1, w2, w5, w0, w3, w4])
def s1953 : State := (0, [w347, w1, w2, w5, w0, w3, w4])
def w583 : W := 12949326397440000 * 2 ^ 54 + 17735105434878968
def s1954 : State := (0, [w583, w3, w2, w5, w0, w1, w4])
def s1955 : State := (0, [w504, w3, w2, w5, w0, w1, w4])
def w584 : W := 4781380538942120 * 2 ^ 54 + 279293067247616
def s1956 : State := (0, [w584, w3, w2, w5, w0, w1, w4])
def s1957 : State := (0, [w529, w3, w2, w5, w0, w1, w4])
def w585 : W := 16523460750934016 * 2 ^ 54 + 18012199545978880
def s1958 : State := (0, [w585, w4, w2, w5, w0, w1, w3])
def s1959 : State := (0, [w548, w4, w2, w5, w0, w1, w3])
def w586 : W := 1207246185448104 * 2 ^ 54 + 2198956147704
def s1960 : State := (0, [w586, w4, w2, w5, w0, w1, w3])
def s1961 : State := (0, [w569, w4, w2, w5, w0, w1, w3])
def s1962 : State := (1, [w277, w122, w0, w1, w3, w4])
def s1963 : State := (0, [w277, w2, w122, w0, w1, w3, w4])
def s1964 : State := (0, [w277, w5, w122, w0, w1, w3, w4])
def s1965 : State := (0, [w123, w2, w122, w0, w1, w3, w4])
def s1966 : State := (0, [w278, w5, w122, w0, w1, w3, w4])
def s1967 : State := (0, [w102, w0, w122, w5, w1, w3, w4])
def s1968 : State := (0, [w87, w0, w122, w5, w1, w3, w4])
def s1969 : State := (0, [w103, w3, w122, w5, w0, w1, w4])
def s1970 : State := (0, [w104, w3, w122, w5, w0, w1, w4])
def s1971 : State := (0, [w27, w0, w122, w2, w1, w3, w4])
def s1972 : State := (0, [w28, w0, w122, w2, w1, w3, w4])
def s1973 : State := (0, [w181, w3, w122, w2, w0, w1, w4])
def s1974 : State := (0, [w280, w3, w122, w2, w0, w1, w4])
def s1975 : State := (0, [w231, w4, w122, w2, w0, w1, w3])
def s1976 : State := (0, [w282, w4, w122, w2, w0, w1, w3])
def s1977 : State := (1, [w123, w2, w5, w0, w1, w3, w4])
def s1978 : State := (0, [w2, w123, w5, w0, w1, w3, w4])
def s1979 : State := (0, [w277, w123, w5, w0, w1, w3, w4])
def s1980 : State := (0, [w122, w123, w2, w0, w1, w3, w4])
def s1981 : State := (0, [w5, w123, w2, w0, w1, w3, w4])
def s1982 : State := (0, [w100, w0, w2, w5, w1, w3, w4])
def w587 : W := 283696931271403 * 2 ^ 54 + 886343807792127
def s1983 : State := (0, [w587, w0, w2, w5, w1, w3, w4])
def s1984 : State := (0, [w150, w0, w2, w5, w1, w3, w4])
def w588 : W := 283691553173571 * 2 ^ 54 + 886343748038663
def s1985 : State := (0, [w588, w0, w2, w5, w1, w3, w4])
def s1986 : State := (0, [w319, w1, w2, w5, w0, w3, w4])
def w589 : W := 1206797505353645 * 2 ^ 54 + 3616925976363007
def s1987 : State := (0, [w589, w1, w2, w5, w0, w3, w4])
def s1988 : State := (0, [w361, w1, w2, w5, w0, w3, w4])
def w590 : W := 1206792127255813 * 2 ^ 54 + 3616925916609543
def s1989 : State := (0, [w590, w1, w2, w5, w0, w3, w4])
def s1990 : State := (0, [w493, w3, w2, w5, w0, w1, w4])
def w591 : W := 13230823989789694 * 2 ^ 54 + 17735105443251199
def s1991 : State := (0, [w591, w3, w2, w5, w0, w1, w4])
def s1992 : State := (0, [w517, w3, w2, w5, w0, w1, w4])
def w592 : W := 13230818611691862 * 2 ^ 54 + 17735105383497735
def s1993 : State := (0, [w592, w3, w2, w5, w0, w1, w4])
def s1994 : State := (0, [w539, w4, w2, w5, w0, w1, w3])
def w593 : W := 16807140176947880 * 2 ^ 54 + 18012199553335288
def s1995 : State := (0, [w593, w4, w2, w5, w0, w1, w3])
def s1996 : State := (0, [w559, w4, w2, w5, w0, w1, w3])
def w594 : W := 16807134798850048 * 2 ^ 54 + 18012199493581824
def s1997 : State := (0, [w594, w4, w2, w5, w0, w1, w3])
def s1998 : State := (0, [w277, w5, w123, w0, w1, w3, w4])
def s1999 : State := (0, [w122, w2, w123, w0, w1, w3, w4])
def s2000 : State := (1, [w278, w123, w0, w1, w3, w4])
def s2001 : State := (0, [w278, w2, w123, w0, w1, w3, w4])
def s2002 : State := (0, [w278, w5, w123, w0, w1, w3, w4])
def s2003 : State := (0, [w102, w0, w123, w5, w1, w3, w4])
def s2004 : State := (0, [w87, w0, w123, w5, w1, w3, w4])
def s2005 : State := (0, [w103, w3, w123, w5, w0, w1, w4])
def s2006 : State := (0, [w104, w3, w123, w5, w0, w1, w4])
def s2007 : State := (0, [w27, w0, w123, w2, w1, w3, w4])
def s2008 : State := (0, [w28, w0, w123, w2, w1, w3, w4])
def s2009 : State := (1, [w278, w2, w5, w0, w1, w3, w4])
def s2010 : State := (0, [w122, w278, w5, w0, w1, w3, w4])
def s2011 : State := (0, [w2, w278, w5, w0, w1, w3, w4])
def s2012 : State := (0, [w5, w278, w2, w0, w1, w3, w4])
def s2013 : State := (0, [w277, w278, w2, w0, w1, w3, w4])
def s2014 : State := (0, [w134, w0, w2, w5, w1, w3, w4])
def w595 : W := 13263810316530275 * 2 ^ 54 + 4290431781827175
def s2015 : State := (0, [w595, w0, w2, w5, w1, w3, w4])
def s2016 : State := (0, [w118, w0, w2, w5, w1, w3, w4])
def w596 : W := 283696922423907 * 2 ^ 54 + 35200516616807
def s2017 : State := (0, [w596, w0, w2, w5, w1, w3, w4])
def s2018 : State := (0, [w345, w1, w2, w5, w0, w3, w4])
def w597 : W := 13051045049145221 * 2 ^ 54 + 4467999658360711
def s2019 : State := (0, [w597, w1, w2, w5, w0, w3, w4])
def s2020 : State := (0, [w334, w1, w2, w5, w0, w3, w4])
def w598 : W := 70931655038853 * 2 ^ 54 + 212768393150343
def s2021 : State := (0, [w598, w1, w2, w5, w0, w3, w4])
def s2022 : State := (0, [w527, w3, w2, w5, w0, w1, w4])
def w599 : W := 13261605608358230 * 2 ^ 54 + 17768091797685247
def s2023 : State := (1, [w599, w2, w5, w0, w1, w4])
def s2024 : State := (0, [w599, w278, w2, w5, w0, w1, w4])
def s2025 : State := (0, [w599, w3, w2, w5, w0, w1, w4])
def s2026 : State := (0, [w506, w3, w2, w5, w0, w1, w4])
def w600 : W := 281492214251862 * 2 ^ 54 + 13512860532474879
def s2027 : State := (1, [w600, w2, w5, w0, w1, w4])
def s2028 : State := (0, [w600, w278, w2, w5, w0, w1, w4])
def s2029 : State := (0, [w600, w3, w2, w5, w0, w1, w4])
def s2030 : State := (0, [w567, w4, w2, w5, w0, w1, w3])
def w601 : W := 17943308947269632 * 2 ^ 54 + 18012320819051520
def s2031 : State := (0, [w601, w4, w2, w5, w0, w1, w3])
def s2032 : State := (0, [w550, w4, w2, w5, w0, w1, w3])
def w602 : W := 4963195553163264 * 2 ^ 54 + 13757089553841152
def s2033 : State := (0, [w602, w4, w2, w5, w0, w1, w3])
def s2034 : State := (0, [w277, w2, w278, w0, w1, w3, w4])
def s2035 : State := (0, [w122, w5, w278, w0, w1, w3, w4])
def s2036 : State := (1, [w123, w278, w0, w1, w3, w4])
def s2037 : State := (0, [w123, w2, w278, w0, w1, w3, w4])
def s2038 : State := (0, [w123, w5, w278, w0, w1, w3, w4])
def s2039 : State := (0, [w27, w0, w278, w2, w1, w3, w4])
def s2040 : State := (0, [w28, w0, w278, w2, w1, w3, w4])
def s2041 : State := (0, [w181, w3, w278, w2, w0, w1, w4])
def s2042 : State := (0, [w280, w3, w278, w2, w0, w1, w4])
def s2043 : State := (0, [w231, w4, w278, w2, w0, w1, w3])
def s2044 : State := (0, [w282, w4, w278, w2, w0, w1, w3])
def s2045 : State := (1, [w272, w3, w4, w0, w1, w2, w5])
def s2046 : State := (0, [w272, w3, w4, w0, w1, w2, w5])
def s2047 : State := (1, [w3, w4, w0, w1, w2, w5])
def s2048 : State := (0, [w3, w272, w4, w0, w1, w2, w5])
def s2049 : State := (0, [w3, w3, w4, w0, w1, w2, w5])
def s2050 : State := (0, [w7, w3, w4, w0, w1, w2, w5])
def s2051 : State := (0, [w180, w272, w4, w0, w1, w2, w5])
def s2052 : State := (0, [w180, w3, w4, w0, w1, w2, w5])
def s2053 : State := (0, [w272, w4, w3, w0, w1, w2, w5])
def s2054 : State := (1, [w4, w3, w0, w1, w2, w5])
def s2055 : State := (0, [w4, w272, w3, w0, w1, w2, w5])
def s2056 : State := (0, [w4, w4, w3, w0, w1, w2, w5])
def s2057 : State := (0, [w7, w4, w3, w0, w1, w2, w5])
def s2058 : State := (0, [w230, w272, w3, w0, w1, w2, w5])
def s2059 : State := (0, [w230, w4, w3, w0, w1, w2, w5])
def s2060 : State := (0, [w158, w0, w3, w4, w1, w2, w5])
def w603 : W := 12105645963145827 * 2 ^ 54 + 17774842413183591
def s2061 : State := (0, [w603, w0, w3, w4, w1, w2, w5])
def s2062 : State := (0, [w199, w0, w3, w4, w1, w2, w5])
def w604 : W := 2221907964515 * 2 ^ 54 + 41918814351975
def s2063 : State := (0, [w604, w0, w3, w4, w1, w2, w5])
def s2064 : State := (0, [w367, w1, w3, w4, w0, w2, w5])
def w605 : W := 13310220478060421 * 2 ^ 54 + 17972149788491655
def s2065 : State := (0, [w605, w1, w3, w4, w0, w2, w5])
def s2066 : State := (0, [w403, w1, w3, w4, w0, w2, w5])
def w606 : W := 1206796422879109 * 2 ^ 54 + 239226189660039
def s2067 : State := (0, [w606, w1, w3, w4, w0, w2, w5])
def s2068 : State := (0, [w487, w2, w3, w4, w0, w1, w5])
def w607 : W := 16854017597457064 * 2 ^ 54 + 17981291894916088
def s2069 : State := (0, [w607, w2, w3, w4, w0, w1, w5])
def s2070 : State := (0, [w523, w2, w3, w4, w0, w1, w5])
def w608 : W := 4750593542275752 * 2 ^ 54 + 248368296084472
def s2071 : State := (0, [w608, w2, w3, w4, w0, w1, w5])
def w609 : W := 11821949021847552 * 2 ^ 54 + 17732923532771328
def s2072 : State := (0, [w609, w5, w3, w4, w0, w1, w2])
def w610 : W := 18012176591618048 * 2 ^ 54 + 18014398508433408
def s2073 : State := (0, [w610, w5, w3, w4, w0, w1, w2])
def w611 : W := 281475033333760 * 2 ^ 54 + 66060288
def s2074 : State := (0, [w611, w5, w3, w4, w0, w1, w2])
def w612 : W := 5908752536436736 * 2 ^ 54 + 281474909601792
def s2075 : State := (0, [w612, w5, w3, w4, w0, w1, w2])
def s2076 : State := (1, [w179, w272, w0, w1, w2, w5])
def s2077 : State := (0, [w179, w3, w272, w0, w1, w2, w5])
def s2078 : State := (0, [w179, w4, w272, w0, w1, w2, w5])
def s2079 : State := (0, [w180, w4, w272, w0, w1, w2, w5])
def s2080 : State := (0, [w230, w3, w272, w0, w1, w2, w5])
def s2081 : State := (0, [w27, w0, w272, w3, w4, w1, w2])
def s2082 : State := (0, [w28, w0, w272, w3, w4, w1, w2])
def s2083 : State := (1, [w179, w3, w4, w0, w1, w2, w5])
def s2084 : State := (0, [w3, w179, w4, w0, w1, w2, w5])
def s2085 : State := (0, [w179, w3, w4, w0, w1, w2, w5])
def s2086 : State := (0, [w230, w179, w4, w0, w1, w2, w5])
def s2087 : State := (0, [w230, w3, w4, w0, w1, w2, w5])
def s2088 : State := (0, [w4, w179, w3, w0, w1, w2, w5])
def s2089 : State := (0, [w179, w4, w3, w0, w1, w2, w5])
def s2090 : State := (0, [w180, w179, w3, w0, w1, w2, w5])
def s2091 : State := (0, [w180, w4, w3, w0, w1, w2, w5])
def w613 : W := 283691217625154 * 2 ^ 54 + 886326669472359
def s2092 : State := (0, [w613, w0, w3, w4, w1, w2, w5])
def s2093 : State := (0, [w172, w0, w3, w4, w1, w2, w5])
def w614 : W := 17650838146451732 * 2 ^ 54 + 17128054727249304
def s2094 : State := (0, [w614, w0, w3, w4, w1, w2, w5])
def s2095 : State := (0, [w189, w0, w3, w4, w1, w2, w5])
def w615 : W := 1127068138995972 * 2 ^ 54 + 3616912227319687
def s2096 : State := (1, [w615, w3, w4, w0, w2, w5])
def s2097 : State := (0, [w615, w179, w3, w4, w0, w2, w5])
def s2098 : State := (0, [w615, w1, w3, w4, w0, w2, w5])
def s2099 : State := (0, [w380, w1, w3, w4, w0, w2, w5])
def w616 : W := 16807461225080914 * 2 ^ 54 + 14397469169401976
def s2100 : State := (1, [w616, w3, w4, w0, w2, w5])
def s2101 : State := (0, [w616, w179, w3, w4, w0, w2, w5])
def s2102 : State := (0, [w616, w1, w3, w4, w0, w2, w5])
def s2103 : State := (0, [w393, w1, w3, w4, w0, w2, w5])
def w617 : W := 4679521496530944 * 2 ^ 54 + 13759151130788856
def s2104 : State := (1, [w617, w3, w4, w0, w1, w5])
def s2105 : State := (0, [w617, w179, w3, w4, w0, w1, w5])
def s2106 : State := (0, [w617, w2, w3, w4, w0, w1, w5])
def s2107 : State := (0, [w500, w2, w3, w4, w0, w1, w5])
def w618 : W := 13255007867545942 * 2 ^ 54 + 4255230265932807
def s2108 : State := (1, [w618, w3, w4, w0, w1, w5])
def s2109 : State := (0, [w618, w179, w3, w4, w0, w1, w5])
def s2110 : State := (0, [w618, w2, w3, w4, w0, w1, w5])
def s2111 : State := (0, [w513, w2, w3, w4, w0, w1, w5])
def w619 : W := 17650838117810176 * 2 ^ 54 + 18014381329612800
def s2112 : State := (0, [w619, w5, w3, w4, w0, w1, w2])
def w620 : W := 18014392804550998 * 2 ^ 54 + 18014398509481983
def s2113 : State := (0, [w620, w5, w3, w4, w0, w1, w2])
def w621 : W := 283691246266710 * 2 ^ 54 + 67108863
def s2114 : State := (0, [w621, w5, w3, w4, w0, w1, w2])
def w622 : W := 79863440474112 * 2 ^ 54 + 17112760320
def s2115 : State := (0, [w622, w5, w3, w4, w0, w1, w2])
def s2116 : State := (1, [w272, w179, w0, w1, w2, w5])
def s2117 : State := (0, [w272, w3, w179, w0, w1, w2, w5])
def s2118 : State := (0, [w272, w4, w179, w0, w1, w2, w5])
def s2119 : State := (0, [w180, w3, w179, w0, w1, w2, w5])
def s2120 : State := (0, [w230, w4, w179, w0, w1, w2, w5])
def s2121 : State := (0, [w119, w0, w179, w4, w1, w2, w5])
def s2122 : State := (0, [w153, w0, w179, w4, w1, w2, w5])
def s2123 : State := (0, [w263, w1, w179, w4, w0, w2, w5])
def s2124 : State := (0, [w265, w1, w179, w4, w0, w2, w5])
def s2125 : State := (0, [w103, w2, w179, w4, w0, w1, w5])
def s2126 : State := (0, [w166, w2, w179, w4, w0, w1, w5])
def s2127 : State := (0, [w47, w0, w179, w3, w1, w2, w5])
def s2128 : State := (0, [w208, w0, w179, w3, w1, w2, w5])
def s2129 : State := (0, [w29, w1, w179, w3, w0, w2, w5])
def s2130 : State := (0, [w219, w1, w179, w3, w0, w2, w5])
def s2131 : State := (0, [w269, w2, w179, w3, w0, w1, w5])
def s2132 : State := (0, [w271, w2, w179, w3, w0, w1, w5])
def s2133 : State := (0, [w27, w0, w179, w3, w4, w1, w2])
def s2134 : State := (0, [w28, w0, w179, w3, w4, w1, w2])
def s2135 : State := (1, [w180, w3, w4, w0, w1, w2, w5])
def s2136 : State := (0, [w3, w180, w4, w0, w1, w2, w5])
def s2137 : State := (0, [w272, w180, w4, w0, w1, w2, w5])
def s2138 : State := (0, [w179, w180, w3, w0, w1, w2, w5])
def s2139 : State := (0, [w4, w180, w3, w0, w1, w2, w5])
def s2140 : State := (0, [w160, w0, w3, w4, w1, w2, w5])
def w623 : W := 1411074299065207 * 2 ^ 54 + 888405366535167
def s2141 : State := (0, [w623, w0, w3, w4, w1, w2, w5])
def s2142 : State := (0, [w201, w0, w3, w4, w1, w2, w5])
def w624 : W := 283679742554657 * 2 ^ 54 + 886223523147776
def s2143 : State := (0, [w624, w0, w3, w4, w1, w2, w5])
def s2144 : State := (0, [w369, w1, w3, w4, w0, w2, w5])
def w625 : W := 1207122840393687 * 2 ^ 54 + 3617389773996031
def s2145 : State := (0, [w625, w1, w3, w4, w0, w2, w5])
def s2146 : State := (0, [w405, w1, w3, w4, w0, w2, w5])
def w626 : W := 79728283883137 * 2 ^ 54 + 3615207930608640
def s2147 : State := (0, [w626, w1, w3, w4, w0, w2, w5])
def s2148 : State := (0, [w489, w2, w3, w4, w0, w1, w5])
def w627 : W := 5877988098786302 * 2 ^ 54 + 13759287496000511
def s2149 : State := (0, [w627, w2, w3, w4, w0, w1, w5])
def s2150 : State := (0, [w525, w2, w3, w4, w0, w1, w5])
def w628 : W := 4750593542275752 * 2 ^ 54 + 13757105652613120
def s2151 : State := (0, [w628, w2, w3, w4, w0, w1, w5])
def w629 : W := 1127377375592448 * 2 ^ 54 + 2181843386368
def s2152 : State := (0, [w629, w5, w3, w4, w0, w1, w2])
def w630 : W := 17730718739202390 * 2 ^ 54 + 18014398442374143
def s2153 : State := (0, [w630, w5, w3, w4, w0, w1, w2])
def w631 : W := 17180918102 * 2 ^ 54 + 1023
def s2154 : State := (0, [w631, w5, w3, w4, w0, w1, w2])
def w632 : W := 16603324182691840 * 2 ^ 54 + 18012216598986752
def s2155 : State := (0, [w632, w5, w3, w4, w0, w1, w2])
def s2156 : State := (0, [w272, w4, w180, w0, w1, w2, w5])
def s2157 : State := (0, [w179, w3, w180, w0, w1, w2, w5])
def s2158 : State := (1, [w230, w180, w0, w1, w2, w5])
def s2159 : State := (0, [w230, w3, w180, w0, w1, w2, w5])
def s2160 : State := (0, [w230, w4, w180, w0, w1, w2, w5])
def s2161 : State := (0, [w119, w0, w180, w4, w1, w2, w5])
def s2162 : State := (0, [w153, w0, w180, w4, w1, w2, w5])
def s2163 : State := (0, [w263, w1, w180, w4, w0, w2, w5])
def s2164 : State := (0, [w265, w1, w180, w4, w0, w2, w5])
def s2165 : State := (0, [w103, w2, w180, w4, w0, w1, w5])
def s2166 : State := (0, [w166, w2, w180, w4, w0, w1, w5])
def s2167 : State := (0, [w27, w0, w180, w3, w4, w1, w2])
def s2168 : State := (0, [w28, w0, w180, w3, w4, w1, w2])
def s2169 : State := (1, [w230, w3, w4, w0, w1, w2, w5])
def s2170 : State := (0, [w179, w230, w4, w0, w1, w2, w5])
def s2171 : State := (0, [w3, w230, w4, w0, w1, w2, w5])
def s2172 : State := (0, [w4, w230, w3, w0, w1, w2, w5])
def s2173 : State := (0, [w272, w230, w3, w0, w1, w2, w5])
def s2174 : State := (0, [w187, w0, w3, w4, w1, w2, w5])
def w633 : W := 4985208651512419 * 2 ^ 54 + 1123838294228583
def s2175 : State := (0, [w633, w0, w3, w4, w1, w2, w5])
def s2176 : State := (0, [w174, w0, w3, w4, w1, w2, w5])
def w634 : W := 281497899127395 * 2 ^ 54 + 844562339725927
def s2177 : State := (0, [w634, w0, w3, w4, w1, w2, w5])
def s2178 : State := (0, [w391, w1, w3, w4, w0, w2, w5])
def w635 : W := 5910507175264133 * 2 ^ 54 + 3658707359498119
def s2179 : State := (0, [w635, w1, w3, w4, w0, w2, w5])
def s2180 : State := (0, [w382, w1, w3, w4, w0, w2, w5])
def w636 : W := 1206796422879109 * 2 ^ 54 + 3379431404995463
def s2181 : State := (0, [w636, w1, w3, w4, w0, w2, w5])
def s2182 : State := (0, [w511, w2, w3, w4, w0, w1, w5])
def w637 : W := 4774782798129832 * 2 ^ 54 + 13792152585764856
def s2183 : State := (0, [w637, w2, w3, w4, w0, w1, w5])
def s2184 : State := (0, [w502, w2, w3, w4, w0, w1, w5])
def w638 : W := 71072045744808 * 2 ^ 54 + 13512876631262200
def s2185 : State := (0, [w638, w2, w3, w4, w0, w1, w5])
def w639 : W := 4701511720370176 * 2 ^ 54 + 279275953455104
def s2186 : State := (0, [w639, w5, w3, w4, w0, w1, w2])
def w640 : W := 17732900590299136 * 2 ^ 54 + 18014398443420672
def s2187 : State := (0, [w640, w5, w3, w4, w0, w1, w2])
def w641 : W := 2199032014848 * 2 ^ 54 + 1047552
def s2188 : State := (0, [w641, w5, w3, w4, w0, w1, w2])
def w642 : W := 13029189837914112 * 2 ^ 54 + 17735122488918016
def s2189 : State := (0, [w642, w5, w3, w4, w0, w1, w2])
def s2190 : State := (0, [w272, w3, w230, w0, w1, w2, w5])
def s2191 : State := (0, [w179, w4, w230, w0, w1, w2, w5])
def s2192 : State := (1, [w180, w230, w0, w1, w2, w5])
def s2193 : State := (0, [w180, w3, w230, w0, w1, w2, w5])
def s2194 : State := (0, [w180, w4, w230, w0, w1, w2, w5])
def s2195 : State := (0, [w47, w0, w230, w3, w1, w2, w5])
def s2196 : State := (0, [w208, w0, w230, w3, w1, w2, w5])
def s2197 : State := (0, [w29, w1, w230, w3, w0, w2, w5])
def s2198 : State := (0, [w219, w1, w230, w3, w0, w2, w5])
def s2199 : State := (0, [w269, w2, w230, w3, w0, w1, w5])
def s2200 : State := (0, [w271, w2, w230, w3, w0, w1, w5])
def s2201 : State := (0, [w27, w0, w230, w3, w4, w1, w2])
def s2202 : State := (0, [w28, w0, w230, w3, w4, w1, w2])
def s2203 : State := (1, [w279, w3, w5, w0, w1, w2, w4])
def s2204 : State := (0, [w279, w3, w5, w0, w1, w2, w4])
def s2205 : State := (1, [w3, w5, w0, w1, w2, w4])
def s2206 : State := (0, [w3, w279, w5, w0, w1, w2, w4])
def s2207 : State := (0, [w3, w3, w5, w0, w1, w2, w4])
def s2208 : State := (0, [w7, w3, w5, w0, w1, w2, w4])
def s2209 : State := (0, [w182, w279, w5, w0, w1, w2, w4])
def s2210 : State := (0, [w182, w3, w5, w0, w1, w2, w4])
def s2211 : State := (0, [w279, w5, w3, w0, w1, w2, w4])
def s2212 : State := (1, [w5, w3, w0, w1, w2, w4])
def s2213 : State := (0, [w5, w279, w3, w0, w1, w2, w4])
def s2214 : State := (0, [w5, w5, w3, w0, w1, w2, w4])
def s2215 : State := (0, [w7, w5, w3, w0, w1, w2, w4])
def s2216 : State := (0, [w280, w279, w3, w0, w1, w2, w4])
def s2217 : State := (0, [w280, w5, w3, w0, w1, w2, w4])
def s2218 : State := (0, [w162, w0, w3, w5, w1, w2, w4])
def w643 : W := 13233023319863907 * 2 ^ 54 + 17776903969174119
def s2219 : State := (0, [w643, w0, w3, w5, w1, w2, w4])
def s2220 : State := (0, [w203, w0, w3, w5, w1, w2, w4])
def w644 : W := 283696922423907 * 2 ^ 54 + 41798593016423
def s2221 : State := (0, [w644, w0, w3, w5, w1, w2, w4])
def s2222 : State := (0, [w371, w1, w3, w5, w0, w2, w4])
def w645 : W := 13029054682371973 * 2 ^ 54 + 17972613586239367
def s2223 : State := (0, [w645, w1, w3, w5, w0, w2, w4])
def s2224 : State := (0, [w407, w1, w3, w5, w0, w2, w4])
def w646 : W := 79728284931973 * 2 ^ 54 + 237508210081671
def s2225 : State := (0, [w646, w1, w3, w5, w0, w2, w4])
def s2226 : State := (0, [w491, w2, w3, w5, w0, w1, w4])
def w647 : W := 17699919939715752 * 2 ^ 54 + 17981412146660344
def s2227 : State := (0, [w647, w2, w3, w5, w0, w1, w4])
def s2228 : State := (0, [w527, w2, w3, w5, w0, w1, w4])
def w648 : W := 4750593542275752 * 2 ^ 54 + 246306770502648
def s2229 : State := (0, [w648, w2, w3, w5, w0, w1, w4])
def s2230 : State := (0, [w609, w4, w3, w5, w0, w1, w2])
def w649 : W := 17934512183158784 * 2 ^ 54 + 18014381396720640
def s2231 : State := (0, [w649, w4, w3, w5, w0, w1, w2])
def s2232 : State := (0, [w629, w4, w3, w5, w0, w1, w2])
def w650 : W := 4985185785718784 * 2 ^ 54 + 279276020562944
def s2233 : State := (0, [w650, w4, w3, w5, w0, w1, w2])
def s2234 : State := (1, [w181, w279, w0, w1, w2, w4])
def s2235 : State := (0, [w181, w3, w279, w0, w1, w2, w4])
def s2236 : State := (0, [w181, w5, w279, w0, w1, w2, w4])
def s2237 : State := (0, [w182, w5, w279, w0, w1, w2, w4])
def s2238 : State := (0, [w280, w3, w279, w0, w1, w2, w4])
def s2239 : State := (0, [w27, w0, w279, w3, w1, w2, w4])
def s2240 : State := (0, [w28, w0, w279, w3, w1, w2, w4])
def s2241 : State := (1, [w181, w3, w5, w0, w1, w2, w4])
def s2242 : State := (0, [w3, w181, w5, w0, w1, w2, w4])
def s2243 : State := (0, [w181, w3, w5, w0, w1, w2, w4])
def s2244 : State := (0, [w280, w181, w5, w0, w1, w2, w4])
def s2245 : State := (0, [w280, w3, w5, w0, w1, w2, w4])
def s2246 : State := (0, [w5, w181, w3, w0, w1, w2, w4])
def s2247 : State := (0, [w181, w5, w3, w0, w1, w2, w4])
def s2248 : State := (0, [w182, w181, w3, w0, w1, w2, w4])
def s2249 : State := (0, [w182, w5, w3, w0, w1, w2, w4])
def w651 : W := 281492194328642 * 2 ^ 54 + 886343781581415
def s2250 : State := (0, [w651, w0, w3, w5, w1, w2, w4])
def s2251 : State := (0, [w176, w0, w3, w5, w1, w2, w4])
def w652 : W := 17730701578207508 * 2 ^ 54 + 17128054726853016
def s2252 : State := (0, [w652, w0, w3, w5, w1, w2, w4])
def s2253 : State := (0, [w193, w0, w3, w5, w1, w2, w4])
def w653 : W := 1206791858815236 * 2 ^ 54 + 3616925916595079
def s2254 : State := (0, [w653, w1, w3, w5, w0, w2, w4])
def s2255 : State := (0, [w384, w1, w3, w5, w0, w2, w4])
def w654 : W := 16805401913720914 * 2 ^ 54 + 14397472591839352
def s2256 : State := (0, [w654, w1, w3, w5, w0, w2, w4])
def s2257 : State := (0, [w397, w1, w3, w5, w0, w2, w4])
def w655 : W := 4750588164177920 * 2 ^ 54 + 13759167235884024
def s2258 : State := (0, [w655, w2, w3, w5, w0, w1, w4])
def s2259 : State := (0, [w504, w2, w3, w5, w0, w1, w4])
def w656 : W := 13261605608358230 * 2 ^ 54 + 4255231272550407
def s2260 : State := (0, [w656, w2, w3, w5, w0, w1, w4])
def s2261 : State := (0, [w517, w2, w3, w5, w0, w1, w4])
def w657 : W := 16804935775551488 * 2 ^ 54 + 18012199552286720
def s2262 : State := (0, [w657, w4, w3, w5, w0, w1, w2])
def s2263 : State := (0, [w620, w4, w3, w5, w0, w1, w2])
def w658 : W := 1207257996984662 * 2 ^ 54 + 2198956147711
def s2264 : State := (0, [w658, w4, w3, w5, w0, w1, w2])
def s2265 : State := (0, [w641, w4, w3, w5, w0, w1, w2])
def s2266 : State := (1, [w279, w181, w0, w1, w2, w4])
def s2267 : State := (0, [w279, w3, w181, w0, w1, w2, w4])
def s2268 : State := (0, [w279, w5, w181, w0, w1, w2, w4])
def s2269 : State := (0, [w182, w3, w181, w0, w1, w2, w4])
def s2270 : State := (0, [w280, w5, w181, w0, w1, w2, w4])
def s2271 : State := (0, [w119, w0, w181, w5, w1, w2, w4])
def s2272 : State := (0, [w153, w0, w181, w5, w1, w2, w4])
def s2273 : State := (0, [w103, w2, w181, w5, w0, w1, w4])
def s2274 : State := (0, [w166, w2, w181, w5, w0, w1, w4])
def s2275 : State := (0, [w27, w0, w181, w3, w1, w2, w4])
def s2276 : State := (0, [w28, w0, w181, w3, w1, w2, w4])
def s2277 : State := (0, [w51, w1, w181, w3, w0, w2, w4])
def s2278 : State := (0, [w276, w1, w181, w3, w0, w2, w4])
def s2279 : State := (0, [w122, w2, w181, w3, w0, w1, w4])
def s2280 : State := (0, [w278, w2, w181, w3, w0, w1, w4])
def s2281 : State := (1, [w182, w3, w5, w0, w1, w2, w4])
def s2282 : State := (0, [w3, w182, w5, w0, w1, w2, w4])
def s2283 : State := (0, [w279, w182, w5, w0, w1, w2, w4])
def s2284 : State := (0, [w181, w182, w3, w0, w1, w2, w4])
def s2285 : State := (0, [w5, w182, w3, w0, w1, w2, w4])
def s2286 : State := (0, [w164, w0, w3, w5, w1, w2, w4])
def w659 : W := 283696942347127 * 2 ^ 54 + 886343810544639
def s2287 : State := (0, [w659, w0, w3, w5, w1, w2, w4])
def s2288 : State := (0, [w205, w0, w3, w5, w1, w2, w4])
def w660 : W := 2204728095265 * 2 ^ 54 + 886343744483328
def s2289 : State := (0, [w660, w0, w3, w5, w1, w2, w4])
def s2290 : State := (0, [w373, w1, w3, w5, w0, w2, w4])
def w661 : W := 1488288636082135 * 2 ^ 54 + 3616925976248319
def s2291 : State := (0, [w661, w1, w3, w5, w0, w2, w4])
def s2292 : State := (0, [w409, w1, w3, w5, w0, w2, w4])
def w662 : W := 1206796421830273 * 2 ^ 54 + 3616925910187008
def s2293 : State := (0, [w662, w1, w3, w5, w0, w2, w4])
def s2294 : State := (0, [w493, w2, w3, w5, w0, w1, w4])
def w663 : W := 5032085756527614 * 2 ^ 54 + 13759167244256255
def s2295 : State := (0, [w663, w2, w3, w5, w0, w1, w4])
def s2296 : State := (0, [w529, w2, w3, w5, w0, w1, w4])
def w664 : W := 4750593542275752 * 2 ^ 54 + 13759167178194944
def s2297 : State := (0, [w664, w2, w3, w5, w0, w1, w4])
def s2298 : State := (0, [w611, w4, w3, w5, w0, w1, w2])
def w665 : W := 16807151988484438 * 2 ^ 54 + 18012199553335295
def s2299 : State := (0, [w665, w4, w3, w5, w0, w1, w2])
def s2300 : State := (0, [w631, w4, w3, w5, w0, w1, w2])
def w666 : W := 16525659774232576 * 2 ^ 54 + 18012199487273984
def s2301 : State := (0, [w666, w4, w3, w5, w0, w1, w2])
def s2302 : State := (0, [w279, w5, w182, w0, w1, w2, w4])
def s2303 : State := (0, [w181, w3, w182, w0, w1, w2, w4])
def s2304 : State := (1, [w280, w182, w0, w1, w2, w4])
def s2305 : State := (0, [w280, w3, w182, w0, w1, w2, w4])
def s2306 : State := (0, [w280, w5, w182, w0, w1, w2, w4])
def s2307 : State := (0, [w119, w0, w182, w5, w1, w2, w4])
def s2308 : State := (0, [w153, w0, w182, w5, w1, w2, w4])
def s2309 : State := (0, [w103, w2, w182, w5, w0, w1, w4])
def s2310 : State := (0, [w166, w2, w182, w5, w0, w1, w4])
def s2311 : State := (0, [w27, w0, w182, w3, w1, w2, w4])
def s2312 : State := (0, [w28, w0, w182, w3, w1, w2, w4])
def s2313 : State := (1, [w280, w3, w5, w0, w1, w2, w4])
def s2314 : State := (0, [w181, w280, w5, w0, w1, w2, w4])
def s2315 : State := (0, [w3, w280, w5, w0, w1, w2, w4])
def s2316 : State := (0, [w5, w280, w3, w0, w1, w2, w4])
def s2317 : State := (0, [w279, w280, w3, w0, w1, w2, w4])
def s2318 : State := (0, [w191, w0, w3, w5, w1, w2, w4])
def w667 : W := 5065072083268195 * 2 ^ 54 + 1123838293832295
def s2319 : State := (0, [w667, w0, w3, w5, w1, w2, w4])
def s2320 : State := (0, [w178, w0, w3, w5, w1, w2, w4])
def w668 : W := 283696922423907 * 2 ^ 54 + 844545227616871
def s2321 : State := (0, [w668, w0, w3, w5, w1, w2, w4])
def s2322 : State := (0, [w395, w1, w3, w5, w0, w2, w4])
def w669 : W := 5908447863904133 * 2 ^ 54 + 3658710781935495
def s2323 : State := (0, [w669, w1, w3, w5, w0, w2, w4])
def s2324 : State := (0, [w386, w1, w3, w5, w0, w2, w4])
def w670 : W := 1127072703059845 * 2 ^ 54 + 3379417715720071
def s2325 : State := (0, [w670, w1, w3, w5, w0, w2, w4])
def s2326 : State := (0, [w515, w2, w3, w5, w0, w1, w4])
def w671 : W := 4781380538942120 * 2 ^ 54 + 13792153592382456
def s2327 : State := (1, [w671, w3, w5, w0, w1, w4])
def s2328 : State := (0, [w671, w280, w3, w5, w0, w1, w4])
def s2329 : State := (0, [w671, w2, w3, w5, w0, w1, w4])
def s2330 : State := (0, [w506, w2, w3, w5, w0, w1, w4])
def w672 : W := 5378097832 * 2 ^ 54 + 13512860526167032
def s2331 : State := (1, [w672, w3, w5, w0, w1, w4])
def s2332 : State := (0, [w672, w280, w3, w5, w0, w1, w4])
def s2333 : State := (0, [w672, w2, w3, w5, w0, w1, w4])
def s2334 : State := (0, [w639, w4, w3, w5, w0, w1, w2])
def w673 : W := 16886998248040448 * 2 ^ 54 + 18012216666094592
def s2335 : State := (0, [w673, w4, w3, w5, w0, w1, w2])
def s2336 : State := (0, [w622, w4, w3, w5, w0, w1, w2])
def w674 : W := 12105623087196160 * 2 ^ 54 + 17732923599879168
def s2337 : State := (0, [w674, w4, w3, w5, w0, w1, w2])
def s2338 : State := (0, [w279, w3, w280, w0, w1, w2, w4])
def s2339 : State := (0, [w181, w5, w280, w0, w1, w2, w4])
def s2340 : State := (1, [w182, w280, w0, w1, w2, w4])
def s2341 : State := (0, [w182, w3, w280, w0, w1, w2, w4])
def s2342 : State := (0, [w182, w5, w280, w0, w1, w2, w4])
def s2343 : State := (0, [w27, w0, w280, w3, w1, w2, w4])
def s2344 : State := (0, [w28, w0, w280, w3, w1, w2, w4])
def s2345 : State := (0, [w51, w1, w280, w3, w0, w2, w4])
def s2346 : State := (0, [w276, w1, w280, w3, w0, w2, w4])
def s2347 : State := (0, [w122, w2, w280, w3, w0, w1, w4])
def s2348 : State := (0, [w278, w2, w280, w3, w0, w1, w4])
def s2349 : State := (1, [w281, w4, w5, w0, w1, w2, w3])
def s2350 : State := (0, [w281, w4, w5, w0, w1, w2, w3])
def s2351 : State := (1, [w4, w5, w0, w1, w2, w3])
def s2352 : State := (0, [w4, w281, w5, w0, w1, w2, w3])
def s2353 : State := (0, [w4, w4, w5, w0, w1, w2, w3])
def s2354 : State := (0, [w7, w4, w5, w0, w1, w2, w3])
def s2355 : State := (0, [w232, w281, w5, w0, w1, w2, w3])
def s2356 : State := (0, [w232, w4, w5, w0, w1, w2, w3])
def s2357 : State := (0, [w281, w5, w4, w0, w1, w2, w3])
def s2358 : State := (1, [w5, w4, w0, w1, w2, w3])
def s2359 : State := (0, [w5, w281, w4, w0, w1, w2, w3])
def s2360 : State := (0, [w5, w5, w4, w0, w1, w2, w3])
def s2361 : State := (0, [w7, w5, w4, w0, w1, w2, w3])
def s2362 : State := (0, [w282, w281, w4, w0, w1, w2, w3])
def s2363 : State := (0, [w282, w5, w4, w0, w1, w2, w3])
def s2364 : State := (0, [w215, w0, w4, w5, w1, w2, w3])
def w675 : W := 16807157664641635 * 2 ^ 54 + 18012336896471655
def s2365 : State := (0, [w675, w0, w4, w5, w1, w2, w3])
def s2366 : State := (0, [w249, w0, w4, w5, w1, w2, w3])
def w676 : W := 283696922423907 * 2 ^ 54 + 137410245223
def s2367 : State := (0, [w676, w0, w4, w5, w1, w2, w3])
def s2368 : State := (0, [w417, w1, w4, w5, w0, w2, w3])
def w677 : W := 17730257165096837 * 2 ^ 54 + 18013931171626887
def s2369 : State := (0, [w677, w1, w4, w5, w0, w2, w3])
def s2370 : State := (0, [w447, w1, w4, w5, w0, w2, w3])
def w678 : W := 1206796422879109 * 2 ^ 54 + 1731685400455
def s2371 : State := (0, [w678, w1, w4, w5, w0, w2, w3])
def s2372 : State := (0, [w537, w2, w4, w5, w0, w1, w3])
def w679 : W := 16594532796678824 * 2 ^ 54 + 18014277236409336
def s2373 : State := (0, [w679, w2, w4, w5, w0, w1, w3])
def s2374 : State := (0, [w567, w2, w4, w5, w0, w1, w3])
def w680 : W := 71072054461096 * 2 ^ 54 + 2077750182904
def s2375 : State := (0, [w680, w2, w4, w5, w0, w1, w3])
def s2376 : State := (0, [w609, w3, w4, w5, w0, w1, w2])
def w681 : W := 17932330332062038 * 2 ^ 54 + 18014381395674111
def s2377 : State := (0, [w681, w3, w4, w5, w0, w1, w2])
def s2378 : State := (0, [w639, w3, w4, w5, w0, w1, w2])
def w682 : W := 1408869589844310 * 2 ^ 54 + 2181909447679
def s2379 : State := (0, [w682, w3, w4, w5, w0, w1, w2])
def s2380 : State := (1, [w231, w281, w0, w1, w2, w3])
def s2381 : State := (0, [w231, w4, w281, w0, w1, w2, w3])
def s2382 : State := (0, [w231, w5, w281, w0, w1, w2, w3])
def s2383 : State := (0, [w232, w5, w281, w0, w1, w2, w3])
def s2384 : State := (0, [w282, w4, w281, w0, w1, w2, w3])
def s2385 : State := (0, [w27, w0, w281, w4, w1, w2, w3])
def s2386 : State := (0, [w28, w0, w281, w4, w1, w2, w3])
def s2387 : State := (1, [w231, w4, w5, w0, w1, w2, w3])
def s2388 : State := (0, [w4, w231, w5, w0, w1, w2, w3])
def s2389 : State := (0, [w231, w4, w5, w0, w1, w2, w3])
def s2390 : State := (0, [w282, w231, w5, w0, w1, w2, w3])
def s2391 : State := (0, [w282, w4, w5, w0, w1, w2, w3])
def s2392 : State := (0, [w5, w231, w4, w0, w1, w2, w3])
def s2393 : State := (0, [w231, w5, w4, w0, w1, w2, w3])
def s2394 : State := (0, [w232, w231, w4, w0, w1, w2, w3])
def s2395 : State := (0, [w232, w5, w4, w0, w1, w2, w3])
def w683 : W := 283674037755904 * 2 ^ 54 + 886343782232064
def s2396 : State := (0, [w683, w0, w4, w5, w1, w2, w3])
def s2397 : State := (0, [w227, w0, w4, w5, w1, w2, w3])
def w684 : W := 17730701585876992 * 2 ^ 54 + 17128054727248896
def s2398 : State := (0, [w684, w0, w4, w5, w1, w2, w3])
def s2399 : State := (0, [w241, w0, w4, w5, w1, w2, w3])
def w685 : W := 1206791857766400 * 2 ^ 54 + 3616925917527040
def s2400 : State := (0, [w685, w1, w4, w5, w0, w2, w3])
def s2401 : State := (0, [w428, w1, w4, w5, w0, w2, w3])
def w686 : W := 16807583765866496 * 2 ^ 54 + 14397472591953920
def s2402 : State := (0, [w686, w1, w4, w5, w0, w2, w3])
def s2403 : State := (0, [w439, w1, w4, w5, w0, w2, w3])
def w687 : W := 4750588172894208 * 2 ^ 54 + 13759167236915200
def s2404 : State := (0, [w687, w2, w4, w5, w0, w1, w3])
def s2405 : State := (0, [w548, w2, w4, w5, w0, w1, w3])
def w688 : W := 13263787450738688 * 2 ^ 54 + 4255231272565760
def s2406 : State := (0, [w688, w2, w4, w5, w0, w1, w3])
def s2407 : State := (0, [w559, w2, w4, w5, w0, w1, w3])
def w689 : W := 13230801430773760 * 2 ^ 54 + 17735105442217984
def s2408 : State := (0, [w689, w3, w4, w5, w0, w1, w2])
def s2409 : State := (0, [w620, w3, w4, w5, w0, w1, w2])
def w690 : W := 4783574192859136 * 2 ^ 54 + 279293067262976
def s2410 : State := (0, [w690, w3, w4, w5, w0, w1, w2])
def s2411 : State := (0, [w631, w3, w4, w5, w0, w1, w2])
def s2412 : State := (1, [w281, w231, w0, w1, w2, w3])
def s2413 : State := (0, [w281, w4, w231, w0, w1, w2, w3])
def s2414 : State := (0, [w281, w5, w231, w0, w1, w2, w3])
def s2415 : State := (0, [w232, w4, w231, w0, w1, w2, w3])
def s2416 : State := (0, [w282, w5, w231, w0, w1, w2, w3])
def s2417 : State := (0, [w47, w0, w231, w5, w1, w2, w3])
def s2418 : State := (0, [w208, w0, w231, w5, w1, w2, w3])
def s2419 : State := (0, [w29, w1, w231, w5, w0, w2, w3])
def s2420 : State := (0, [w219, w1, w231, w5, w0, w2, w3])
def s2421 : State := (0, [w27, w0, w231, w4, w1, w2, w3])
def s2422 : State := (0, [w28, w0, w231, w4, w1, w2, w3])
def s2423 : State := (0, [w51, w1, w231, w4, w0, w2, w3])
def s2424 : State := (0, [w276, w1, w231, w4, w0, w2, w3])
def s2425 : State := (0, [w122, w2, w231, w4, w0, w1, w3])
def s2426 : State := (0, [w278, w2, w231, w4, w0, w1, w3])
def s2427 : State := (1, [w232, w4, w5, w0, w1, w2, w3])
def s2428 : State := (0, [w4, w232, w5, w0, w1, w2, w3])
def s2429 : State := (0, [w281, w232, w5, w0, w1, w2, w3])
def s2430 : State := (0, [w231, w232, w4, w0, w1, w2, w3])
def s2431 : State := (0, [w5, w232, w4, w0, w1, w2, w3])
def s2432 : State := (0, [w217, w0, w4, w5, w1, w2, w3])
def w691 : W := 283696950016611 * 2 ^ 54 + 886343810940519
def s2433 : State := (0, [w691, w0, w4, w5, w1, w2, w3])
def s2434 : State := (0, [w251, w0, w4, w5, w1, w2, w3])
def w692 : W := 22884668003 * 2 ^ 54 + 886343743832679
def s2435 : State := (0, [w692, w0, w4, w5, w1, w2, w3])
def s2436 : State := (0, [w419, w1, w4, w5, w0, w2, w3])
def w693 : W := 1490470488227717 * 2 ^ 54 + 3616925976362887
def s2437 : State := (0, [w693, w1, w4, w5, w0, w2, w3])
def s2438 : State := (0, [w449, w1, w4, w5, w0, w2, w3])
def w694 : W := 1206796422879109 * 2 ^ 54 + 3616925909255047
def s2439 : State := (0, [w694, w1, w4, w5, w0, w2, w3])
def s2440 : State := (0, [w539, w2, w4, w5, w0, w1, w3])
def w695 : W := 5034267598908072 * 2 ^ 54 + 13759167244271608
def s2441 : State := (0, [w695, w2, w4, w5, w0, w1, w3])
def s2442 : State := (0, [w569, w2, w4, w5, w0, w1, w3])
def w696 : W := 4750593533559464 * 2 ^ 54 + 13759167177163768
def s2443 : State := (0, [w696, w2, w4, w5, w0, w1, w3])
def s2444 : State := (0, [w611, w3, w4, w5, w0, w1, w2])
def w697 : W := 13233017643706710 * 2 ^ 54 + 17735105443266559
def s2445 : State := (0, [w697, w3, w4, w5, w0, w1, w2])
def s2446 : State := (0, [w641, w3, w4, w5, w0, w1, w2])
def w698 : W := 12949343578358102 * 2 ^ 54 + 17735105376158719
def s2447 : State := (0, [w698, w3, w4, w5, w0, w1, w2])
def s2448 : State := (0, [w281, w5, w232, w0, w1, w2, w3])
def s2449 : State := (0, [w231, w4, w232, w0, w1, w2, w3])
def s2450 : State := (1, [w282, w232, w0, w1, w2, w3])
def s2451 : State := (0, [w282, w4, w232, w0, w1, w2, w3])
def s2452 : State := (0, [w282, w5, w232, w0, w1, w2, w3])
def s2453 : State := (0, [w47, w0, w232, w5, w1, w2, w3])
def s2454 : State := (0, [w208, w0, w232, w5, w1, w2, w3])
def s2455 : State := (0, [w29, w1, w232, w5, w0, w2, w3])
def s2456 : State := (0, [w219, w1, w232, w5, w0, w2, w3])
def s2457 : State := (0, [w27, w0, w232, w4, w1, w2, w3])
def s2458 : State := (0, [w28, w0, w232, w4, w1, w2, w3])
def s2459 : State := (1, [w282, w4, w5, w0, w1, w2, w3])
def s2460 : State := (0, [w231, w282, w5, w0, w1, w2, w3])
def s2461 : State := (0, [w4, w282, w5, w0, w1, w2, w3])
def s2462 : State := (0, [w5, w282, w4, w0, w1, w2, w3])
def s2463 : State := (0, [w281, w282, w4, w0, w1, w2, w3])
def s2464 : State := (0, [w239, w0, w4, w5, w1, w2, w3])
def w699 : W := 1490937738490467 * 2 ^ 54 + 888405366534759
def s2465 : State := (0, [w699, w0, w4, w5, w1, w2, w3])
def s2466 : State := (0, [w229, w0, w4, w5, w1, w2, w3])
def w700 : W := 283696922423907 * 2 ^ 54 + 886206410388071
def s2467 : State := (0, [w700, w0, w4, w5, w1, w2, w3])
def s2468 : State := (0, [w437, w1, w4, w5, w0, w2, w3])
def w701 : W := 1207245381179269 * 2 ^ 54 + 3617393196547975
def s2469 : State := (1, [w701, w4, w5, w0, w2, w3])
def s2470 : State := (0, [w701, w282, w4, w5, w0, w2, w3])
def s2471 : State := (0, [w701, w1, w4, w5, w0, w2, w3])
def s2472 : State := (0, [w430, w1, w4, w5, w0, w2, w3])
def w702 : W := 4565112709 * 2 ^ 54 + 3615194240401287
def s2473 : State := (1, [w702, w4, w5, w0, w2, w3])
def s2474 : State := (0, [w702, w282, w4, w5, w0, w2, w3])
def s2475 : State := (0, [w702, w1, w4, w5, w0, w2, w3])
def s2476 : State := (0, [w557, w2, w4, w5, w0, w1, w3])
def w703 : W := 5886767681979048 * 2 ^ 54 + 13759288502633464
def s2477 : State := (0, [w703, w2, w4, w5, w0, w1, w3])
def s2478 : State := (0, [w550, w2, w4, w5, w0, w1, w3])
def w704 : W := 4679526865912488 * 2 ^ 54 + 13757089546486776
def s2479 : State := (0, [w704, w2, w4, w5, w0, w1, w3])
def s2480 : State := (0, [w629, w3, w4, w5, w0, w1, w2])
def w705 : W := 13310682052165974 * 2 ^ 54 + 17735122554979327
def s2481 : State := (0, [w705, w3, w4, w5, w0, w1, w2])
def s2482 : State := (0, [w622, w3, w4, w5, w0, w1, w2])
def w706 : W := 12103441236099414 * 2 ^ 54 + 17732923598832639
def s2483 : State := (0, [w706, w3, w4, w5, w0, w1, w2])
def s2484 : State := (0, [w281, w4, w282, w0, w1, w2, w3])
def s2485 : State := (0, [w231, w5, w282, w0, w1, w2, w3])
def s2486 : State := (1, [w232, w282, w0, w1, w2, w3])
def s2487 : State := (0, [w232, w4, w282, w0, w1, w2, w3])
def s2488 : State := (0, [w232, w5, w282, w0, w1, w2, w3])
def s2489 : State := (0, [w27, w0, w282, w4, w1, w2, w3])
def s2490 : State := (0, [w28, w0, w282, w4, w1, w2, w3])
def s2491 : State := (0, [w51, w1, w282, w4, w0, w2, w3])
def s2492 : State := (0, [w276, w1, w282, w4, w0, w2, w3])
def s2493 : State := (0, [w122, w2, w282, w4, w0, w1, w3])
def s2494 : State := (0, [w278, w2, w282, w4, w0, w1, w3])
theorem cut2 : optimized 6 s2.1 s2.2 = false := by
  decide +kernel
theorem cut3 : optimized 6 s3.1 s3.2 = false := by
  decide +kernel
theorem cut4 : optimized 6 s4.1 s4.2 = false := by
  decide +kernel
theorem cut5 : optimized 6 s5.1 s5.2 = false := by
  decide +kernel
theorem cut6 : optimized 6 s6.1 s6.2 = false := by
  decide +kernel
theorem cut7 : optimized 6 s7.1 s7.2 = false := by
  decide +kernel
theorem cut8 : optimized 6 s8.1 s8.2 = false := by
  decide +kernel
theorem cut9 : optimized 6 s9.1 s9.2 = false := by
  decide +kernel
theorem cut10 : optimized 6 s10.1 s10.2 = false := by
  decide +kernel
theorem cut11 : optimized 6 s11.1 s11.2 = false := by
  decide +kernel
theorem cut12 : optimized 6 s12.1 s12.2 = false := by
  decide +kernel
theorem cut13 : optimized 6 s13.1 s13.2 = false := by
  decide +kernel
theorem cut14 : optimized 6 s14.1 s14.2 = false := by
  decide +kernel
theorem cut15 : optimized 6 s15.1 s15.2 = false := by
  decide +kernel
theorem cut16 : optimized 6 s16.1 s16.2 = false := by
  decide +kernel
theorem cut17 : optimized 6 s17.1 s17.2 = false := by
  decide +kernel
theorem cut18 : optimized 6 s18.1 s18.2 = false := by
  decide +kernel
theorem cut19 : optimized 6 s19.1 s19.2 = false := by
  decide +kernel
theorem cut20 : optimized 6 s20.1 s20.2 = false := by
  decide +kernel
theorem cut21 : optimized 6 s21.1 s21.2 = false := by
  decide +kernel
theorem cut22 : optimized 6 s22.1 s22.2 = false := by
  decide +kernel
theorem cut23 : optimized 6 s23.1 s23.2 = false := by
  decide +kernel
theorem cut24 : optimized 6 s24.1 s24.2 = false := by
  decide +kernel
theorem cut25 : optimized 6 s25.1 s25.2 = false := by
  decide +kernel
theorem cut26 : optimized 6 s26.1 s26.2 = false := by
  decide +kernel
theorem cut27 : optimized 6 s27.1 s27.2 = false := by
  decide +kernel
theorem cut28 : optimized 6 s28.1 s28.2 = false := by
  decide +kernel
theorem cut29 : optimized 6 s29.1 s29.2 = false := by
  decide +kernel
theorem cut30 : optimized 6 s30.1 s30.2 = false := by
  decide +kernel
theorem cut31 : optimized 6 s31.1 s31.2 = false := by
  decide +kernel
theorem cut32 : optimized 6 s32.1 s32.2 = false := by
  decide +kernel
theorem cut33 : optimized 6 s33.1 s33.2 = false := by
  decide +kernel
theorem cut34 : optimized 6 s34.1 s34.2 = false := by
  decide +kernel
theorem cut35 : optimized 6 s35.1 s35.2 = false := by
  decide +kernel
theorem cut36 : optimized 6 s36.1 s36.2 = false := by
  decide +kernel
theorem cut37 : optimized 6 s37.1 s37.2 = false := by
  decide +kernel
theorem cut38 : optimized 6 s38.1 s38.2 = false := by
  decide +kernel
theorem cut39 : optimized 6 s39.1 s39.2 = false := by
  decide +kernel
theorem cut40 : optimized 6 s40.1 s40.2 = false := by
  decide +kernel
theorem cut41 : optimized 6 s41.1 s41.2 = false := by
  decide +kernel
theorem cut42 : optimized 6 s42.1 s42.2 = false := by
  decide +kernel
theorem cut43 : optimized 6 s43.1 s43.2 = false := by
  decide +kernel
theorem cut44 : optimized 6 s44.1 s44.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut1 : optimized 7 s1.1 s1.2 = false := by
  apply reject_of_children (k := 6) (layer := [s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9, cut10, cut11, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19, cut20, cut21, cut22, cut23, cut24, cut25, cut26, cut27, cut28, cut29, cut30, cut31, cut32, cut33, cut34, cut35, cut36, cut37, cut38, cut39, cut40, cut41, cut42, cut43, cut44]
theorem cut46 : optimized 6 s46.1 s46.2 = false := by
  decide +kernel
theorem cut47 : optimized 6 s47.1 s47.2 = false := by
  decide +kernel
theorem cut48 : optimized 6 s48.1 s48.2 = false := by
  decide +kernel
theorem cut49 : optimized 6 s49.1 s49.2 = false := by
  decide +kernel
theorem cut50 : optimized 6 s50.1 s50.2 = false := by
  decide +kernel
theorem cut51 : optimized 6 s51.1 s51.2 = false := by
  decide +kernel
theorem cut52 : optimized 6 s52.1 s52.2 = false := by
  decide +kernel
theorem cut53 : optimized 6 s53.1 s53.2 = false := by
  decide +kernel
theorem cut54 : optimized 6 s54.1 s54.2 = false := by
  decide +kernel
theorem cut55 : optimized 6 s55.1 s55.2 = false := by
  decide +kernel
theorem cut56 : optimized 6 s56.1 s56.2 = false := by
  decide +kernel
theorem cut57 : optimized 6 s57.1 s57.2 = false := by
  decide +kernel
theorem cut58 : optimized 6 s58.1 s58.2 = false := by
  decide +kernel
theorem cut59 : optimized 6 s59.1 s59.2 = false := by
  decide +kernel
theorem cut60 : optimized 6 s60.1 s60.2 = false := by
  decide +kernel
theorem cut61 : optimized 6 s61.1 s61.2 = false := by
  decide +kernel
theorem cut62 : optimized 6 s62.1 s62.2 = false := by
  decide +kernel
theorem cut63 : optimized 6 s63.1 s63.2 = false := by
  decide +kernel
theorem cut64 : optimized 6 s64.1 s64.2 = false := by
  decide +kernel
theorem cut65 : optimized 6 s65.1 s65.2 = false := by
  decide +kernel
theorem cut66 : optimized 6 s66.1 s66.2 = false := by
  decide +kernel
theorem cut67 : optimized 6 s67.1 s67.2 = false := by
  decide +kernel
theorem cut68 : optimized 6 s68.1 s68.2 = false := by
  decide +kernel
theorem cut69 : optimized 6 s69.1 s69.2 = false := by
  decide +kernel
theorem cut70 : optimized 6 s70.1 s70.2 = false := by
  decide +kernel
theorem cut71 : optimized 6 s71.1 s71.2 = false := by
  decide +kernel
theorem cut72 : optimized 6 s72.1 s72.2 = false := by
  decide +kernel
theorem cut73 : optimized 6 s73.1 s73.2 = false := by
  decide +kernel
theorem cut74 : optimized 6 s74.1 s74.2 = false := by
  decide +kernel
theorem cut75 : optimized 6 s75.1 s75.2 = false := by
  decide +kernel
theorem cut76 : optimized 6 s76.1 s76.2 = false := by
  decide +kernel
theorem cut77 : optimized 6 s77.1 s77.2 = false := by
  decide +kernel
theorem cut78 : optimized 6 s78.1 s78.2 = false := by
  decide +kernel
theorem cut79 : optimized 6 s79.1 s79.2 = false := by
  decide +kernel
theorem cut80 : optimized 6 s80.1 s80.2 = false := by
  decide +kernel
theorem cut81 : optimized 6 s81.1 s81.2 = false := by
  decide +kernel
theorem cut82 : optimized 6 s82.1 s82.2 = false := by
  decide +kernel
theorem cut83 : optimized 6 s83.1 s83.2 = false := by
  decide +kernel
theorem cut84 : optimized 6 s84.1 s84.2 = false := by
  decide +kernel
theorem cut85 : optimized 6 s85.1 s85.2 = false := by
  decide +kernel
theorem cut86 : optimized 6 s86.1 s86.2 = false := by
  decide +kernel
theorem cut87 : optimized 6 s87.1 s87.2 = false := by
  decide +kernel
theorem cut88 : optimized 6 s88.1 s88.2 = false := by
  decide +kernel
theorem cut89 : optimized 6 s89.1 s89.2 = false := by
  decide +kernel
theorem cut90 : optimized 6 s90.1 s90.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut45 : optimized 7 s45.1 s45.2 = false := by
  apply reject_of_children (k := 6) (layer := [s3, s46, s5, s47, s48, s49, s6, s10, s50, s12, s51, s52, s53, s13, s54, s55, s56, s57, s58, s59, s60, s61, s62, s63, s64, s65, s66, s67, s68, s69, s70, s71, s72, s73, s74, s75, s76, s77, s78, s79, s80, s81, s82, s83, s84, s85, s86, s87, s88, s89, s90]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut3, cut46, cut5, cut47, cut48, cut49, cut6, cut10, cut50, cut12, cut51, cut52, cut53, cut13, cut54, cut55, cut56, cut57, cut58, cut59, cut60, cut61, cut62, cut63, cut64, cut65, cut66, cut67, cut68, cut69, cut70, cut71, cut72, cut73, cut74, cut75, cut76, cut77, cut78, cut79, cut80, cut81, cut82, cut83, cut84, cut85, cut86, cut87, cut88, cut89, cut90]
theorem cut92 : optimized 6 s92.1 s92.2 = false := by
  decide +kernel
theorem cut93 : optimized 6 s93.1 s93.2 = false := by
  decide +kernel
theorem cut94 : optimized 6 s94.1 s94.2 = false := by
  decide +kernel
theorem cut95 : optimized 6 s95.1 s95.2 = false := by
  decide +kernel
theorem cut96 : optimized 6 s96.1 s96.2 = false := by
  decide +kernel
theorem cut97 : optimized 6 s97.1 s97.2 = false := by
  decide +kernel
theorem cut98 : optimized 6 s98.1 s98.2 = false := by
  decide +kernel
theorem cut99 : optimized 6 s99.1 s99.2 = false := by
  decide +kernel
theorem cut100 : optimized 6 s100.1 s100.2 = false := by
  decide +kernel
theorem cut101 : optimized 6 s101.1 s101.2 = false := by
  decide +kernel
theorem cut102 : optimized 6 s102.1 s102.2 = false := by
  decide +kernel
theorem cut103 : optimized 6 s103.1 s103.2 = false := by
  decide +kernel
theorem cut104 : optimized 6 s104.1 s104.2 = false := by
  decide +kernel
theorem cut105 : optimized 6 s105.1 s105.2 = false := by
  decide +kernel
theorem cut106 : optimized 6 s106.1 s106.2 = false := by
  decide +kernel
theorem cut107 : optimized 6 s107.1 s107.2 = false := by
  decide +kernel
theorem cut108 : optimized 6 s108.1 s108.2 = false := by
  decide +kernel
theorem cut109 : optimized 6 s109.1 s109.2 = false := by
  decide +kernel
theorem cut110 : optimized 6 s110.1 s110.2 = false := by
  decide +kernel
theorem cut111 : optimized 6 s111.1 s111.2 = false := by
  decide +kernel
theorem cut112 : optimized 6 s112.1 s112.2 = false := by
  decide +kernel
theorem cut113 : optimized 6 s113.1 s113.2 = false := by
  decide +kernel
theorem cut114 : optimized 6 s114.1 s114.2 = false := by
  decide +kernel
theorem cut115 : optimized 6 s115.1 s115.2 = false := by
  decide +kernel
theorem cut116 : optimized 6 s116.1 s116.2 = false := by
  decide +kernel
theorem cut117 : optimized 6 s117.1 s117.2 = false := by
  decide +kernel
theorem cut118 : optimized 6 s118.1 s118.2 = false := by
  decide +kernel
theorem cut119 : optimized 6 s119.1 s119.2 = false := by
  decide +kernel
theorem cut120 : optimized 6 s120.1 s120.2 = false := by
  decide +kernel
theorem cut121 : optimized 6 s121.1 s121.2 = false := by
  decide +kernel
theorem cut122 : optimized 6 s122.1 s122.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut91 : optimized 7 s91.1 s91.2 = false := by
  apply reject_of_children (k := 6) (layer := [s8, s3, s92, s5, s6, s93, s2, s13, s94, s51, s53, s10, s95, s12, s96, s97, s98, s99, s100, s101, s102, s103, s104, s105, s106, s107, s108, s109, s110, s111, s112, s113, s114, s115, s116, s117, s118, s119, s120, s121, s122]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut8, cut3, cut92, cut5, cut6, cut93, cut2, cut13, cut94, cut51, cut53, cut10, cut95, cut12, cut96, cut97, cut98, cut99, cut100, cut101, cut102, cut103, cut104, cut105, cut106, cut107, cut108, cut109, cut110, cut111, cut112, cut113, cut114, cut115, cut116, cut117, cut118, cut119, cut120, cut121, cut122]
theorem cut124 : optimized 6 s124.1 s124.2 = false := by
  decide +kernel
theorem cut125 : optimized 6 s125.1 s125.2 = false := by
  decide +kernel
theorem cut126 : optimized 6 s126.1 s126.2 = false := by
  decide +kernel
theorem cut127 : optimized 6 s127.1 s127.2 = false := by
  decide +kernel
theorem cut128 : optimized 6 s128.1 s128.2 = false := by
  decide +kernel
theorem cut129 : optimized 6 s129.1 s129.2 = false := by
  decide +kernel
theorem cut130 : optimized 6 s130.1 s130.2 = false := by
  decide +kernel
theorem cut131 : optimized 6 s131.1 s131.2 = false := by
  decide +kernel
theorem cut132 : optimized 6 s132.1 s132.2 = false := by
  decide +kernel
theorem cut133 : optimized 6 s133.1 s133.2 = false := by
  decide +kernel
theorem cut134 : optimized 6 s134.1 s134.2 = false := by
  decide +kernel
theorem cut135 : optimized 6 s135.1 s135.2 = false := by
  decide +kernel
theorem cut136 : optimized 6 s136.1 s136.2 = false := by
  decide +kernel
theorem cut137 : optimized 6 s137.1 s137.2 = false := by
  decide +kernel
theorem cut138 : optimized 6 s138.1 s138.2 = false := by
  decide +kernel
theorem cut139 : optimized 6 s139.1 s139.2 = false := by
  decide +kernel
theorem cut140 : optimized 6 s140.1 s140.2 = false := by
  decide +kernel
theorem cut141 : optimized 6 s141.1 s141.2 = false := by
  decide +kernel
theorem cut142 : optimized 6 s142.1 s142.2 = false := by
  decide +kernel
theorem cut143 : optimized 6 s143.1 s143.2 = false := by
  decide +kernel
theorem cut144 : optimized 6 s144.1 s144.2 = false := by
  decide +kernel
theorem cut145 : optimized 6 s145.1 s145.2 = false := by
  decide +kernel
theorem cut146 : optimized 6 s146.1 s146.2 = false := by
  decide +kernel
theorem cut147 : optimized 6 s147.1 s147.2 = false := by
  decide +kernel
theorem cut148 : optimized 6 s148.1 s148.2 = false := by
  decide +kernel
theorem cut149 : optimized 6 s149.1 s149.2 = false := by
  decide +kernel
theorem cut150 : optimized 6 s150.1 s150.2 = false := by
  decide +kernel
theorem cut151 : optimized 6 s151.1 s151.2 = false := by
  decide +kernel
theorem cut152 : optimized 6 s152.1 s152.2 = false := by
  decide +kernel
theorem cut153 : optimized 6 s153.1 s153.2 = false := by
  decide +kernel
theorem cut154 : optimized 6 s154.1 s154.2 = false := by
  decide +kernel
theorem cut155 : optimized 6 s155.1 s155.2 = false := by
  decide +kernel
theorem cut156 : optimized 6 s156.1 s156.2 = false := by
  decide +kernel
theorem cut157 : optimized 6 s157.1 s157.2 = false := by
  decide +kernel
theorem cut158 : optimized 6 s158.1 s158.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut123 : optimized 7 s123.1 s123.2 = false := by
  apply reject_of_children (k := 6) (layer := [s6, s124, s47, s49, s3, s125, s5, s15, s10, s126, s12, s13, s127, s9, s128, s129, s130, s131, s132, s133, s134, s135, s136, s137, s138, s139, s140, s141, s142, s143, s144, s145, s146, s147, s148, s149, s150, s151, s152, s153, s154, s155, s156, s157, s158]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut6, cut124, cut47, cut49, cut3, cut125, cut5, cut15, cut10, cut126, cut12, cut13, cut127, cut9, cut128, cut129, cut130, cut131, cut132, cut133, cut134, cut135, cut136, cut137, cut138, cut139, cut140, cut141, cut142, cut143, cut144, cut145, cut146, cut147, cut148, cut149, cut150, cut151, cut152, cut153, cut154, cut155, cut156, cut157, cut158]
theorem cut160 : optimized 6 s160.1 s160.2 = false := by
  decide +kernel
theorem cut161 : optimized 6 s161.1 s161.2 = false := by
  decide +kernel
theorem cut162 : optimized 6 s162.1 s162.2 = false := by
  decide +kernel
theorem cut163 : optimized 6 s163.1 s163.2 = false := by
  decide +kernel
theorem cut164 : optimized 6 s164.1 s164.2 = false := by
  decide +kernel
theorem cut165 : optimized 6 s165.1 s165.2 = false := by
  decide +kernel
theorem cut166 : optimized 6 s166.1 s166.2 = false := by
  decide +kernel
theorem cut167 : optimized 6 s167.1 s167.2 = false := by
  decide +kernel
theorem cut168 : optimized 6 s168.1 s168.2 = false := by
  decide +kernel
theorem cut169 : optimized 6 s169.1 s169.2 = false := by
  decide +kernel
theorem cut170 : optimized 6 s170.1 s170.2 = false := by
  decide +kernel
theorem cut171 : optimized 6 s171.1 s171.2 = false := by
  decide +kernel
theorem cut172 : optimized 6 s172.1 s172.2 = false := by
  decide +kernel
theorem cut173 : optimized 6 s173.1 s173.2 = false := by
  decide +kernel
theorem cut174 : optimized 6 s174.1 s174.2 = false := by
  decide +kernel
theorem cut175 : optimized 6 s175.1 s175.2 = false := by
  decide +kernel
theorem cut176 : optimized 6 s176.1 s176.2 = false := by
  decide +kernel
theorem cut177 : optimized 6 s177.1 s177.2 = false := by
  decide +kernel
theorem cut178 : optimized 6 s178.1 s178.2 = false := by
  decide +kernel
theorem cut179 : optimized 6 s179.1 s179.2 = false := by
  decide +kernel
theorem cut180 : optimized 6 s180.1 s180.2 = false := by
  decide +kernel
theorem cut181 : optimized 6 s181.1 s181.2 = false := by
  decide +kernel
theorem cut182 : optimized 6 s182.1 s182.2 = false := by
  decide +kernel
theorem cut183 : optimized 6 s183.1 s183.2 = false := by
  decide +kernel
theorem cut184 : optimized 6 s184.1 s184.2 = false := by
  decide +kernel
theorem cut185 : optimized 6 s185.1 s185.2 = false := by
  decide +kernel
theorem cut186 : optimized 6 s186.1 s186.2 = false := by
  decide +kernel
theorem cut187 : optimized 6 s187.1 s187.2 = false := by
  decide +kernel
theorem cut188 : optimized 6 s188.1 s188.2 = false := by
  decide +kernel
theorem cut189 : optimized 6 s189.1 s189.2 = false := by
  decide +kernel
theorem cut190 : optimized 6 s190.1 s190.2 = false := by
  decide +kernel
theorem cut191 : optimized 6 s191.1 s191.2 = false := by
  decide +kernel
theorem cut192 : optimized 6 s192.1 s192.2 = false := by
  decide +kernel
theorem cut193 : optimized 6 s193.1 s193.2 = false := by
  decide +kernel
theorem cut194 : optimized 6 s194.1 s194.2 = false := by
  decide +kernel
theorem cut195 : optimized 6 s195.1 s195.2 = false := by
  decide +kernel
theorem cut196 : optimized 6 s196.1 s196.2 = false := by
  decide +kernel
theorem cut197 : optimized 6 s197.1 s197.2 = false := by
  decide +kernel
theorem cut198 : optimized 6 s198.1 s198.2 = false := by
  decide +kernel
theorem cut199 : optimized 6 s199.1 s199.2 = false := by
  decide +kernel
theorem cut200 : optimized 6 s200.1 s200.2 = false := by
  decide +kernel
theorem cut201 : optimized 6 s201.1 s201.2 = false := by
  decide +kernel
theorem cut202 : optimized 6 s202.1 s202.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut159 : optimized 7 s159.1 s159.2 = false := by
  apply reject_of_children (k := 6) (layer := [s160, s161, s162, s163, s164, s165, s166, s167, s168, s169, s170, s171, s172, s173, s174, s175, s176, s177, s178, s179, s180, s181, s182, s183, s184, s185, s186, s187, s188, s189, s190, s191, s192, s193, s194, s195, s196, s197, s198, s199, s200, s201, s202]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut160, cut161, cut162, cut163, cut164, cut165, cut166, cut167, cut168, cut169, cut170, cut171, cut172, cut173, cut174, cut175, cut176, cut177, cut178, cut179, cut180, cut181, cut182, cut183, cut184, cut185, cut186, cut187, cut188, cut189, cut190, cut191, cut192, cut193, cut194, cut195, cut196, cut197, cut198, cut199, cut200, cut201, cut202]
theorem cut204 : optimized 6 s204.1 s204.2 = false := by
  decide +kernel
theorem cut205 : optimized 6 s205.1 s205.2 = false := by
  decide +kernel
theorem cut206 : optimized 6 s206.1 s206.2 = false := by
  decide +kernel
theorem cut207 : optimized 6 s207.1 s207.2 = false := by
  decide +kernel
theorem cut208 : optimized 6 s208.1 s208.2 = false := by
  decide +kernel
theorem cut209 : optimized 6 s209.1 s209.2 = false := by
  decide +kernel
theorem cut210 : optimized 6 s210.1 s210.2 = false := by
  decide +kernel
theorem cut211 : optimized 6 s211.1 s211.2 = false := by
  decide +kernel
theorem cut212 : optimized 6 s212.1 s212.2 = false := by
  decide +kernel
theorem cut213 : optimized 6 s213.1 s213.2 = false := by
  decide +kernel
theorem cut214 : optimized 6 s214.1 s214.2 = false := by
  decide +kernel
theorem cut215 : optimized 6 s215.1 s215.2 = false := by
  decide +kernel
theorem cut216 : optimized 6 s216.1 s216.2 = false := by
  decide +kernel
theorem cut217 : optimized 6 s217.1 s217.2 = false := by
  decide +kernel
theorem cut218 : optimized 6 s218.1 s218.2 = false := by
  decide +kernel
theorem cut219 : optimized 6 s219.1 s219.2 = false := by
  decide +kernel
theorem cut220 : optimized 6 s220.1 s220.2 = false := by
  decide +kernel
theorem cut221 : optimized 6 s221.1 s221.2 = false := by
  decide +kernel
theorem cut222 : optimized 6 s222.1 s222.2 = false := by
  decide +kernel
theorem cut223 : optimized 6 s223.1 s223.2 = false := by
  decide +kernel
theorem cut224 : optimized 6 s224.1 s224.2 = false := by
  decide +kernel
theorem cut225 : optimized 6 s225.1 s225.2 = false := by
  decide +kernel
theorem cut226 : optimized 6 s226.1 s226.2 = false := by
  decide +kernel
theorem cut227 : optimized 6 s227.1 s227.2 = false := by
  decide +kernel
theorem cut228 : optimized 6 s228.1 s228.2 = false := by
  decide +kernel
theorem cut229 : optimized 6 s229.1 s229.2 = false := by
  decide +kernel
theorem cut230 : optimized 6 s230.1 s230.2 = false := by
  decide +kernel
theorem cut231 : optimized 6 s231.1 s231.2 = false := by
  decide +kernel
theorem cut232 : optimized 6 s232.1 s232.2 = false := by
  decide +kernel
theorem cut233 : optimized 6 s233.1 s233.2 = false := by
  decide +kernel
theorem cut234 : optimized 6 s234.1 s234.2 = false := by
  decide +kernel
theorem cut235 : optimized 6 s235.1 s235.2 = false := by
  decide +kernel
theorem cut236 : optimized 6 s236.1 s236.2 = false := by
  decide +kernel
theorem cut237 : optimized 6 s237.1 s237.2 = false := by
  decide +kernel
theorem cut238 : optimized 6 s238.1 s238.2 = false := by
  decide +kernel
theorem cut239 : optimized 6 s239.1 s239.2 = false := by
  decide +kernel
theorem cut240 : optimized 6 s240.1 s240.2 = false := by
  decide +kernel
theorem cut241 : optimized 6 s241.1 s241.2 = false := by
  decide +kernel
theorem cut242 : optimized 6 s242.1 s242.2 = false := by
  decide +kernel
theorem cut243 : optimized 6 s243.1 s243.2 = false := by
  decide +kernel
theorem cut244 : optimized 6 s244.1 s244.2 = false := by
  decide +kernel
theorem cut245 : optimized 6 s245.1 s245.2 = false := by
  decide +kernel
theorem cut246 : optimized 6 s246.1 s246.2 = false := by
  decide +kernel
theorem cut247 : optimized 6 s247.1 s247.2 = false := by
  decide +kernel
theorem cut248 : optimized 6 s248.1 s248.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut203 : optimized 7 s203.1 s203.2 = false := by
  apply reject_of_children (k := 6) (layer := [s161, s204, s163, s205, s206, s207, s164, s168, s208, s170, s209, s210, s211, s171, s212, s213, s214, s215, s216, s217, s218, s219, s220, s221, s222, s223, s224, s225, s226, s227, s228, s229, s230, s231, s232, s233, s234, s235, s236, s237, s238, s239, s240, s241, s242, s243, s244, s245, s246, s247, s248]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut161, cut204, cut163, cut205, cut206, cut207, cut164, cut168, cut208, cut170, cut209, cut210, cut211, cut171, cut212, cut213, cut214, cut215, cut216, cut217, cut218, cut219, cut220, cut221, cut222, cut223, cut224, cut225, cut226, cut227, cut228, cut229, cut230, cut231, cut232, cut233, cut234, cut235, cut236, cut237, cut238, cut239, cut240, cut241, cut242, cut243, cut244, cut245, cut246, cut247, cut248]
theorem cut250 : optimized 6 s250.1 s250.2 = false := by
  decide +kernel
theorem cut251 : optimized 6 s251.1 s251.2 = false := by
  decide +kernel
theorem cut252 : optimized 6 s252.1 s252.2 = false := by
  decide +kernel
theorem cut253 : optimized 6 s253.1 s253.2 = false := by
  decide +kernel
theorem cut254 : optimized 6 s254.1 s254.2 = false := by
  decide +kernel
theorem cut255 : optimized 6 s255.1 s255.2 = false := by
  decide +kernel
theorem cut256 : optimized 6 s256.1 s256.2 = false := by
  decide +kernel
theorem cut257 : optimized 6 s257.1 s257.2 = false := by
  decide +kernel
theorem cut258 : optimized 6 s258.1 s258.2 = false := by
  decide +kernel
theorem cut259 : optimized 6 s259.1 s259.2 = false := by
  decide +kernel
theorem cut260 : optimized 6 s260.1 s260.2 = false := by
  decide +kernel
theorem cut261 : optimized 6 s261.1 s261.2 = false := by
  decide +kernel
theorem cut262 : optimized 6 s262.1 s262.2 = false := by
  decide +kernel
theorem cut263 : optimized 6 s263.1 s263.2 = false := by
  decide +kernel
theorem cut264 : optimized 6 s264.1 s264.2 = false := by
  decide +kernel
theorem cut265 : optimized 6 s265.1 s265.2 = false := by
  decide +kernel
theorem cut266 : optimized 6 s266.1 s266.2 = false := by
  decide +kernel
theorem cut267 : optimized 6 s267.1 s267.2 = false := by
  decide +kernel
theorem cut268 : optimized 6 s268.1 s268.2 = false := by
  decide +kernel
theorem cut269 : optimized 6 s269.1 s269.2 = false := by
  decide +kernel
theorem cut270 : optimized 6 s270.1 s270.2 = false := by
  decide +kernel
theorem cut271 : optimized 6 s271.1 s271.2 = false := by
  decide +kernel
theorem cut272 : optimized 6 s272.1 s272.2 = false := by
  decide +kernel
theorem cut273 : optimized 6 s273.1 s273.2 = false := by
  decide +kernel
theorem cut274 : optimized 6 s274.1 s274.2 = false := by
  decide +kernel
theorem cut275 : optimized 6 s275.1 s275.2 = false := by
  decide +kernel
theorem cut276 : optimized 6 s276.1 s276.2 = false := by
  decide +kernel
theorem cut277 : optimized 6 s277.1 s277.2 = false := by
  decide +kernel
theorem cut278 : optimized 6 s278.1 s278.2 = false := by
  decide +kernel
theorem cut279 : optimized 6 s279.1 s279.2 = false := by
  decide +kernel
theorem cut280 : optimized 6 s280.1 s280.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut249 : optimized 7 s249.1 s249.2 = false := by
  apply reject_of_children (k := 6) (layer := [s166, s161, s250, s163, s164, s251, s160, s171, s252, s209, s211, s168, s253, s170, s254, s255, s256, s257, s258, s259, s260, s261, s262, s263, s264, s265, s266, s267, s268, s269, s270, s271, s272, s273, s274, s275, s276, s277, s278, s279, s280]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut166, cut161, cut250, cut163, cut164, cut251, cut160, cut171, cut252, cut209, cut211, cut168, cut253, cut170, cut254, cut255, cut256, cut257, cut258, cut259, cut260, cut261, cut262, cut263, cut264, cut265, cut266, cut267, cut268, cut269, cut270, cut271, cut272, cut273, cut274, cut275, cut276, cut277, cut278, cut279, cut280]
theorem cut282 : optimized 6 s282.1 s282.2 = false := by
  decide +kernel
theorem cut283 : optimized 6 s283.1 s283.2 = false := by
  decide +kernel
theorem cut284 : optimized 6 s284.1 s284.2 = false := by
  decide +kernel
theorem cut285 : optimized 6 s285.1 s285.2 = false := by
  decide +kernel
theorem cut286 : optimized 6 s286.1 s286.2 = false := by
  decide +kernel
theorem cut287 : optimized 6 s287.1 s287.2 = false := by
  decide +kernel
theorem cut288 : optimized 6 s288.1 s288.2 = false := by
  decide +kernel
theorem cut289 : optimized 6 s289.1 s289.2 = false := by
  decide +kernel
theorem cut290 : optimized 6 s290.1 s290.2 = false := by
  decide +kernel
theorem cut291 : optimized 6 s291.1 s291.2 = false := by
  decide +kernel
theorem cut292 : optimized 6 s292.1 s292.2 = false := by
  decide +kernel
theorem cut293 : optimized 6 s293.1 s293.2 = false := by
  decide +kernel
theorem cut294 : optimized 6 s294.1 s294.2 = false := by
  decide +kernel
theorem cut295 : optimized 6 s295.1 s295.2 = false := by
  decide +kernel
theorem cut296 : optimized 6 s296.1 s296.2 = false := by
  decide +kernel
theorem cut297 : optimized 6 s297.1 s297.2 = false := by
  decide +kernel
theorem cut298 : optimized 6 s298.1 s298.2 = false := by
  decide +kernel
theorem cut299 : optimized 6 s299.1 s299.2 = false := by
  decide +kernel
theorem cut300 : optimized 6 s300.1 s300.2 = false := by
  decide +kernel
theorem cut301 : optimized 6 s301.1 s301.2 = false := by
  decide +kernel
theorem cut302 : optimized 6 s302.1 s302.2 = false := by
  decide +kernel
theorem cut303 : optimized 6 s303.1 s303.2 = false := by
  decide +kernel
theorem cut304 : optimized 6 s304.1 s304.2 = false := by
  decide +kernel
theorem cut305 : optimized 6 s305.1 s305.2 = false := by
  decide +kernel
theorem cut306 : optimized 6 s306.1 s306.2 = false := by
  decide +kernel
theorem cut307 : optimized 6 s307.1 s307.2 = false := by
  decide +kernel
theorem cut308 : optimized 6 s308.1 s308.2 = false := by
  decide +kernel
theorem cut309 : optimized 6 s309.1 s309.2 = false := by
  decide +kernel
theorem cut310 : optimized 6 s310.1 s310.2 = false := by
  decide +kernel
theorem cut311 : optimized 6 s311.1 s311.2 = false := by
  decide +kernel
theorem cut312 : optimized 6 s312.1 s312.2 = false := by
  decide +kernel
theorem cut313 : optimized 6 s313.1 s313.2 = false := by
  decide +kernel
theorem cut314 : optimized 6 s314.1 s314.2 = false := by
  decide +kernel
theorem cut315 : optimized 6 s315.1 s315.2 = false := by
  decide +kernel
theorem cut316 : optimized 6 s316.1 s316.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut281 : optimized 7 s281.1 s281.2 = false := by
  apply reject_of_children (k := 6) (layer := [s164, s282, s205, s207, s161, s283, s163, s173, s168, s284, s170, s171, s285, s167, s286, s287, s288, s289, s290, s291, s292, s293, s294, s295, s296, s297, s298, s299, s300, s301, s302, s303, s304, s305, s306, s307, s308, s309, s310, s311, s312, s313, s314, s315, s316]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut164, cut282, cut205, cut207, cut161, cut283, cut163, cut173, cut168, cut284, cut170, cut171, cut285, cut167, cut286, cut287, cut288, cut289, cut290, cut291, cut292, cut293, cut294, cut295, cut296, cut297, cut298, cut299, cut300, cut301, cut302, cut303, cut304, cut305, cut306, cut307, cut308, cut309, cut310, cut311, cut312, cut313, cut314, cut315, cut316]
theorem cut318 : optimized 6 s318.1 s318.2 = false := by
  decide +kernel
theorem cut319 : optimized 6 s319.1 s319.2 = false := by
  decide +kernel
theorem cut320 : optimized 6 s320.1 s320.2 = false := by
  decide +kernel
theorem cut321 : optimized 6 s321.1 s321.2 = false := by
  decide +kernel
theorem cut322 : optimized 6 s322.1 s322.2 = false := by
  decide +kernel
theorem cut323 : optimized 6 s323.1 s323.2 = false := by
  decide +kernel
theorem cut324 : optimized 6 s324.1 s324.2 = false := by
  decide +kernel
theorem cut325 : optimized 6 s325.1 s325.2 = false := by
  decide +kernel
theorem cut326 : optimized 6 s326.1 s326.2 = false := by
  decide +kernel
theorem cut327 : optimized 6 s327.1 s327.2 = false := by
  decide +kernel
theorem cut328 : optimized 6 s328.1 s328.2 = false := by
  decide +kernel
theorem cut329 : optimized 6 s329.1 s329.2 = false := by
  decide +kernel
theorem cut330 : optimized 6 s330.1 s330.2 = false := by
  decide +kernel
theorem cut331 : optimized 6 s331.1 s331.2 = false := by
  decide +kernel
theorem cut332 : optimized 6 s332.1 s332.2 = false := by
  decide +kernel
theorem cut333 : optimized 6 s333.1 s333.2 = false := by
  decide +kernel
theorem cut334 : optimized 6 s334.1 s334.2 = false := by
  decide +kernel
theorem cut335 : optimized 6 s335.1 s335.2 = false := by
  decide +kernel
theorem cut336 : optimized 6 s336.1 s336.2 = false := by
  decide +kernel
theorem cut337 : optimized 6 s337.1 s337.2 = false := by
  decide +kernel
theorem cut338 : optimized 6 s338.1 s338.2 = false := by
  decide +kernel
theorem cut339 : optimized 6 s339.1 s339.2 = false := by
  decide +kernel
theorem cut340 : optimized 6 s340.1 s340.2 = false := by
  decide +kernel
theorem cut341 : optimized 6 s341.1 s341.2 = false := by
  decide +kernel
theorem cut342 : optimized 6 s342.1 s342.2 = false := by
  decide +kernel
theorem cut343 : optimized 6 s343.1 s343.2 = false := by
  decide +kernel
theorem cut344 : optimized 6 s344.1 s344.2 = false := by
  decide +kernel
theorem cut345 : optimized 6 s345.1 s345.2 = false := by
  decide +kernel
theorem cut346 : optimized 6 s346.1 s346.2 = false := by
  decide +kernel
theorem cut347 : optimized 6 s347.1 s347.2 = false := by
  decide +kernel
theorem cut348 : optimized 6 s348.1 s348.2 = false := by
  decide +kernel
theorem cut349 : optimized 6 s349.1 s349.2 = false := by
  decide +kernel
theorem cut350 : optimized 6 s350.1 s350.2 = false := by
  decide +kernel
theorem cut351 : optimized 6 s351.1 s351.2 = false := by
  decide +kernel
theorem cut352 : optimized 6 s352.1 s352.2 = false := by
  decide +kernel
theorem cut353 : optimized 6 s353.1 s353.2 = false := by
  decide +kernel
theorem cut354 : optimized 6 s354.1 s354.2 = false := by
  decide +kernel
theorem cut355 : optimized 6 s355.1 s355.2 = false := by
  decide +kernel
theorem cut356 : optimized 6 s356.1 s356.2 = false := by
  decide +kernel
theorem cut357 : optimized 6 s357.1 s357.2 = false := by
  decide +kernel
theorem cut358 : optimized 6 s358.1 s358.2 = false := by
  decide +kernel
theorem cut359 : optimized 6 s359.1 s359.2 = false := by
  decide +kernel
theorem cut360 : optimized 6 s360.1 s360.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut317 : optimized 7 s317.1 s317.2 = false := by
  apply reject_of_children (k := 6) (layer := [s318, s319, s320, s321, s322, s323, s324, s325, s326, s327, s328, s329, s330, s331, s332, s333, s334, s335, s336, s337, s338, s339, s340, s341, s342, s343, s344, s345, s346, s347, s348, s349, s350, s351, s352, s353, s354, s355, s356, s357, s358, s359, s360]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut318, cut319, cut320, cut321, cut322, cut323, cut324, cut325, cut326, cut327, cut328, cut329, cut330, cut331, cut332, cut333, cut334, cut335, cut336, cut337, cut338, cut339, cut340, cut341, cut342, cut343, cut344, cut345, cut346, cut347, cut348, cut349, cut350, cut351, cut352, cut353, cut354, cut355, cut356, cut357, cut358, cut359, cut360]
theorem cut362 : optimized 6 s362.1 s362.2 = false := by
  decide +kernel
theorem cut363 : optimized 6 s363.1 s363.2 = false := by
  decide +kernel
theorem cut364 : optimized 6 s364.1 s364.2 = false := by
  decide +kernel
theorem cut365 : optimized 6 s365.1 s365.2 = false := by
  decide +kernel
theorem cut366 : optimized 6 s366.1 s366.2 = false := by
  decide +kernel
theorem cut367 : optimized 6 s367.1 s367.2 = false := by
  decide +kernel
theorem cut368 : optimized 6 s368.1 s368.2 = false := by
  decide +kernel
theorem cut369 : optimized 6 s369.1 s369.2 = false := by
  decide +kernel
theorem cut370 : optimized 6 s370.1 s370.2 = false := by
  decide +kernel
theorem cut371 : optimized 6 s371.1 s371.2 = false := by
  decide +kernel
theorem cut372 : optimized 6 s372.1 s372.2 = false := by
  decide +kernel
theorem cut373 : optimized 6 s373.1 s373.2 = false := by
  decide +kernel
theorem cut374 : optimized 6 s374.1 s374.2 = false := by
  decide +kernel
theorem cut375 : optimized 6 s375.1 s375.2 = false := by
  decide +kernel
theorem cut376 : optimized 6 s376.1 s376.2 = false := by
  decide +kernel
theorem cut377 : optimized 6 s377.1 s377.2 = false := by
  decide +kernel
theorem cut378 : optimized 6 s378.1 s378.2 = false := by
  decide +kernel
theorem cut379 : optimized 6 s379.1 s379.2 = false := by
  decide +kernel
theorem cut380 : optimized 6 s380.1 s380.2 = false := by
  decide +kernel
theorem cut381 : optimized 6 s381.1 s381.2 = false := by
  decide +kernel
theorem cut382 : optimized 6 s382.1 s382.2 = false := by
  decide +kernel
theorem cut383 : optimized 6 s383.1 s383.2 = false := by
  decide +kernel
theorem cut384 : optimized 6 s384.1 s384.2 = false := by
  decide +kernel
theorem cut385 : optimized 6 s385.1 s385.2 = false := by
  decide +kernel
theorem cut386 : optimized 6 s386.1 s386.2 = false := by
  decide +kernel
theorem cut387 : optimized 6 s387.1 s387.2 = false := by
  decide +kernel
theorem cut388 : optimized 6 s388.1 s388.2 = false := by
  decide +kernel
theorem cut389 : optimized 6 s389.1 s389.2 = false := by
  decide +kernel
theorem cut390 : optimized 6 s390.1 s390.2 = false := by
  decide +kernel
theorem cut391 : optimized 6 s391.1 s391.2 = false := by
  decide +kernel
theorem cut392 : optimized 6 s392.1 s392.2 = false := by
  decide +kernel
theorem cut393 : optimized 6 s393.1 s393.2 = false := by
  decide +kernel
theorem cut394 : optimized 6 s394.1 s394.2 = false := by
  decide +kernel
theorem cut395 : optimized 6 s395.1 s395.2 = false := by
  decide +kernel
theorem cut396 : optimized 6 s396.1 s396.2 = false := by
  decide +kernel
theorem cut397 : optimized 6 s397.1 s397.2 = false := by
  decide +kernel
theorem cut398 : optimized 6 s398.1 s398.2 = false := by
  decide +kernel
theorem cut399 : optimized 6 s399.1 s399.2 = false := by
  decide +kernel
theorem cut400 : optimized 6 s400.1 s400.2 = false := by
  decide +kernel
theorem cut401 : optimized 6 s401.1 s401.2 = false := by
  decide +kernel
theorem cut402 : optimized 6 s402.1 s402.2 = false := by
  decide +kernel
theorem cut403 : optimized 6 s403.1 s403.2 = false := by
  decide +kernel
theorem cut404 : optimized 6 s404.1 s404.2 = false := by
  decide +kernel
theorem cut405 : optimized 6 s405.1 s405.2 = false := by
  decide +kernel
theorem cut406 : optimized 6 s406.1 s406.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut361 : optimized 7 s361.1 s361.2 = false := by
  apply reject_of_children (k := 6) (layer := [s319, s362, s321, s363, s364, s365, s322, s326, s366, s328, s367, s368, s369, s329, s370, s371, s372, s373, s374, s375, s376, s377, s378, s379, s380, s381, s382, s383, s384, s385, s386, s387, s388, s389, s390, s391, s392, s393, s394, s395, s396, s397, s398, s399, s400, s401, s402, s403, s404, s405, s406]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut319, cut362, cut321, cut363, cut364, cut365, cut322, cut326, cut366, cut328, cut367, cut368, cut369, cut329, cut370, cut371, cut372, cut373, cut374, cut375, cut376, cut377, cut378, cut379, cut380, cut381, cut382, cut383, cut384, cut385, cut386, cut387, cut388, cut389, cut390, cut391, cut392, cut393, cut394, cut395, cut396, cut397, cut398, cut399, cut400, cut401, cut402, cut403, cut404, cut405, cut406]
theorem cut408 : optimized 6 s408.1 s408.2 = false := by
  decide +kernel
theorem cut409 : optimized 6 s409.1 s409.2 = false := by
  decide +kernel
theorem cut410 : optimized 6 s410.1 s410.2 = false := by
  decide +kernel
theorem cut411 : optimized 6 s411.1 s411.2 = false := by
  decide +kernel
theorem cut412 : optimized 6 s412.1 s412.2 = false := by
  decide +kernel
theorem cut413 : optimized 6 s413.1 s413.2 = false := by
  decide +kernel
theorem cut414 : optimized 6 s414.1 s414.2 = false := by
  decide +kernel
theorem cut415 : optimized 6 s415.1 s415.2 = false := by
  decide +kernel
theorem cut416 : optimized 6 s416.1 s416.2 = false := by
  decide +kernel
theorem cut417 : optimized 6 s417.1 s417.2 = false := by
  decide +kernel
theorem cut418 : optimized 6 s418.1 s418.2 = false := by
  decide +kernel
theorem cut419 : optimized 6 s419.1 s419.2 = false := by
  decide +kernel
theorem cut420 : optimized 6 s420.1 s420.2 = false := by
  decide +kernel
theorem cut421 : optimized 6 s421.1 s421.2 = false := by
  decide +kernel
theorem cut422 : optimized 6 s422.1 s422.2 = false := by
  decide +kernel
theorem cut423 : optimized 6 s423.1 s423.2 = false := by
  decide +kernel
theorem cut424 : optimized 6 s424.1 s424.2 = false := by
  decide +kernel
theorem cut425 : optimized 6 s425.1 s425.2 = false := by
  decide +kernel
theorem cut426 : optimized 6 s426.1 s426.2 = false := by
  decide +kernel
theorem cut427 : optimized 6 s427.1 s427.2 = false := by
  decide +kernel
theorem cut428 : optimized 6 s428.1 s428.2 = false := by
  decide +kernel
theorem cut429 : optimized 6 s429.1 s429.2 = false := by
  decide +kernel
theorem cut430 : optimized 6 s430.1 s430.2 = false := by
  decide +kernel
theorem cut431 : optimized 6 s431.1 s431.2 = false := by
  decide +kernel
theorem cut432 : optimized 6 s432.1 s432.2 = false := by
  decide +kernel
theorem cut433 : optimized 6 s433.1 s433.2 = false := by
  decide +kernel
theorem cut434 : optimized 6 s434.1 s434.2 = false := by
  decide +kernel
theorem cut435 : optimized 6 s435.1 s435.2 = false := by
  decide +kernel
theorem cut436 : optimized 6 s436.1 s436.2 = false := by
  decide +kernel
theorem cut437 : optimized 6 s437.1 s437.2 = false := by
  decide +kernel
theorem cut438 : optimized 6 s438.1 s438.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut407 : optimized 7 s407.1 s407.2 = false := by
  apply reject_of_children (k := 6) (layer := [s324, s319, s408, s321, s322, s409, s318, s329, s410, s367, s369, s326, s411, s328, s412, s413, s414, s415, s416, s417, s418, s419, s420, s421, s422, s423, s424, s425, s426, s427, s428, s429, s430, s431, s432, s433, s434, s435, s436, s437, s438]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut324, cut319, cut408, cut321, cut322, cut409, cut318, cut329, cut410, cut367, cut369, cut326, cut411, cut328, cut412, cut413, cut414, cut415, cut416, cut417, cut418, cut419, cut420, cut421, cut422, cut423, cut424, cut425, cut426, cut427, cut428, cut429, cut430, cut431, cut432, cut433, cut434, cut435, cut436, cut437, cut438]
theorem cut440 : optimized 6 s440.1 s440.2 = false := by
  decide +kernel
theorem cut441 : optimized 6 s441.1 s441.2 = false := by
  decide +kernel
theorem cut442 : optimized 6 s442.1 s442.2 = false := by
  decide +kernel
theorem cut443 : optimized 6 s443.1 s443.2 = false := by
  decide +kernel
theorem cut444 : optimized 6 s444.1 s444.2 = false := by
  decide +kernel
theorem cut445 : optimized 6 s445.1 s445.2 = false := by
  decide +kernel
theorem cut446 : optimized 6 s446.1 s446.2 = false := by
  decide +kernel
theorem cut447 : optimized 6 s447.1 s447.2 = false := by
  decide +kernel
theorem cut448 : optimized 6 s448.1 s448.2 = false := by
  decide +kernel
theorem cut449 : optimized 6 s449.1 s449.2 = false := by
  decide +kernel
theorem cut450 : optimized 6 s450.1 s450.2 = false := by
  decide +kernel
theorem cut451 : optimized 6 s451.1 s451.2 = false := by
  decide +kernel
theorem cut452 : optimized 6 s452.1 s452.2 = false := by
  decide +kernel
theorem cut453 : optimized 6 s453.1 s453.2 = false := by
  decide +kernel
theorem cut454 : optimized 6 s454.1 s454.2 = false := by
  decide +kernel
theorem cut455 : optimized 6 s455.1 s455.2 = false := by
  decide +kernel
theorem cut456 : optimized 6 s456.1 s456.2 = false := by
  decide +kernel
theorem cut457 : optimized 6 s457.1 s457.2 = false := by
  decide +kernel
theorem cut458 : optimized 6 s458.1 s458.2 = false := by
  decide +kernel
theorem cut459 : optimized 6 s459.1 s459.2 = false := by
  decide +kernel
theorem cut460 : optimized 6 s460.1 s460.2 = false := by
  decide +kernel
theorem cut461 : optimized 6 s461.1 s461.2 = false := by
  decide +kernel
theorem cut462 : optimized 6 s462.1 s462.2 = false := by
  decide +kernel
theorem cut463 : optimized 6 s463.1 s463.2 = false := by
  decide +kernel
theorem cut464 : optimized 6 s464.1 s464.2 = false := by
  decide +kernel
theorem cut465 : optimized 6 s465.1 s465.2 = false := by
  decide +kernel
theorem cut466 : optimized 6 s466.1 s466.2 = false := by
  decide +kernel
theorem cut467 : optimized 6 s467.1 s467.2 = false := by
  decide +kernel
theorem cut468 : optimized 6 s468.1 s468.2 = false := by
  decide +kernel
theorem cut469 : optimized 6 s469.1 s469.2 = false := by
  decide +kernel
theorem cut470 : optimized 6 s470.1 s470.2 = false := by
  decide +kernel
theorem cut471 : optimized 6 s471.1 s471.2 = false := by
  decide +kernel
theorem cut472 : optimized 6 s472.1 s472.2 = false := by
  decide +kernel
theorem cut473 : optimized 6 s473.1 s473.2 = false := by
  decide +kernel
theorem cut474 : optimized 6 s474.1 s474.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut439 : optimized 7 s439.1 s439.2 = false := by
  apply reject_of_children (k := 6) (layer := [s322, s440, s363, s365, s319, s441, s321, s331, s326, s442, s328, s329, s443, s325, s444, s445, s446, s447, s448, s449, s450, s451, s452, s453, s454, s455, s456, s457, s458, s459, s460, s461, s462, s463, s464, s465, s466, s467, s468, s469, s470, s471, s472, s473, s474]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut322, cut440, cut363, cut365, cut319, cut441, cut321, cut331, cut326, cut442, cut328, cut329, cut443, cut325, cut444, cut445, cut446, cut447, cut448, cut449, cut450, cut451, cut452, cut453, cut454, cut455, cut456, cut457, cut458, cut459, cut460, cut461, cut462, cut463, cut464, cut465, cut466, cut467, cut468, cut469, cut470, cut471, cut472, cut473, cut474]
theorem cut476 : optimized 6 s476.1 s476.2 = false := by
  decide +kernel
theorem cut477 : optimized 6 s477.1 s477.2 = false := by
  decide +kernel
theorem cut478 : optimized 6 s478.1 s478.2 = false := by
  decide +kernel
theorem cut479 : optimized 6 s479.1 s479.2 = false := by
  decide +kernel
theorem cut480 : optimized 6 s480.1 s480.2 = false := by
  decide +kernel
theorem cut481 : optimized 6 s481.1 s481.2 = false := by
  decide +kernel
theorem cut482 : optimized 6 s482.1 s482.2 = false := by
  decide +kernel
theorem cut483 : optimized 6 s483.1 s483.2 = false := by
  decide +kernel
theorem cut484 : optimized 6 s484.1 s484.2 = false := by
  decide +kernel
theorem cut485 : optimized 6 s485.1 s485.2 = false := by
  decide +kernel
theorem cut486 : optimized 6 s486.1 s486.2 = false := by
  decide +kernel
theorem cut487 : optimized 6 s487.1 s487.2 = false := by
  decide +kernel
theorem cut488 : optimized 6 s488.1 s488.2 = false := by
  decide +kernel
theorem cut489 : optimized 6 s489.1 s489.2 = false := by
  decide +kernel
theorem cut490 : optimized 6 s490.1 s490.2 = false := by
  decide +kernel
theorem cut491 : optimized 6 s491.1 s491.2 = false := by
  decide +kernel
theorem cut492 : optimized 6 s492.1 s492.2 = false := by
  decide +kernel
theorem cut493 : optimized 6 s493.1 s493.2 = false := by
  decide +kernel
theorem cut494 : optimized 6 s494.1 s494.2 = false := by
  decide +kernel
theorem cut495 : optimized 6 s495.1 s495.2 = false := by
  decide +kernel
theorem cut496 : optimized 6 s496.1 s496.2 = false := by
  decide +kernel
theorem cut497 : optimized 6 s497.1 s497.2 = false := by
  decide +kernel
theorem cut498 : optimized 6 s498.1 s498.2 = false := by
  decide +kernel
theorem cut499 : optimized 6 s499.1 s499.2 = false := by
  decide +kernel
theorem cut500 : optimized 6 s500.1 s500.2 = false := by
  decide +kernel
theorem cut501 : optimized 6 s501.1 s501.2 = false := by
  decide +kernel
theorem cut502 : optimized 6 s502.1 s502.2 = false := by
  decide +kernel
theorem cut503 : optimized 6 s503.1 s503.2 = false := by
  decide +kernel
theorem cut504 : optimized 6 s504.1 s504.2 = false := by
  decide +kernel
theorem cut505 : optimized 6 s505.1 s505.2 = false := by
  decide +kernel
theorem cut506 : optimized 6 s506.1 s506.2 = false := by
  decide +kernel
theorem cut507 : optimized 6 s507.1 s507.2 = false := by
  decide +kernel
theorem cut508 : optimized 6 s508.1 s508.2 = false := by
  decide +kernel
theorem cut509 : optimized 6 s509.1 s509.2 = false := by
  decide +kernel
theorem cut510 : optimized 6 s510.1 s510.2 = false := by
  decide +kernel
theorem cut511 : optimized 6 s511.1 s511.2 = false := by
  decide +kernel
theorem cut512 : optimized 6 s512.1 s512.2 = false := by
  decide +kernel
theorem cut513 : optimized 6 s513.1 s513.2 = false := by
  decide +kernel
theorem cut514 : optimized 6 s514.1 s514.2 = false := by
  decide +kernel
theorem cut515 : optimized 6 s515.1 s515.2 = false := by
  decide +kernel
theorem cut516 : optimized 6 s516.1 s516.2 = false := by
  decide +kernel
theorem cut517 : optimized 6 s517.1 s517.2 = false := by
  decide +kernel
theorem cut518 : optimized 6 s518.1 s518.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut475 : optimized 7 s475.1 s475.2 = false := by
  apply reject_of_children (k := 6) (layer := [s476, s477, s478, s479, s480, s481, s482, s483, s484, s485, s486, s487, s488, s489, s490, s491, s492, s493, s494, s495, s496, s497, s498, s499, s500, s501, s502, s503, s504, s505, s506, s507, s508, s509, s510, s511, s512, s513, s514, s515, s516, s517, s518]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut476, cut477, cut478, cut479, cut480, cut481, cut482, cut483, cut484, cut485, cut486, cut487, cut488, cut489, cut490, cut491, cut492, cut493, cut494, cut495, cut496, cut497, cut498, cut499, cut500, cut501, cut502, cut503, cut504, cut505, cut506, cut507, cut508, cut509, cut510, cut511, cut512, cut513, cut514, cut515, cut516, cut517, cut518]
theorem cut520 : optimized 6 s520.1 s520.2 = false := by
  decide +kernel
theorem cut521 : optimized 6 s521.1 s521.2 = false := by
  decide +kernel
theorem cut522 : optimized 6 s522.1 s522.2 = false := by
  decide +kernel
theorem cut523 : optimized 6 s523.1 s523.2 = false := by
  decide +kernel
theorem cut524 : optimized 6 s524.1 s524.2 = false := by
  decide +kernel
theorem cut525 : optimized 6 s525.1 s525.2 = false := by
  decide +kernel
theorem cut526 : optimized 6 s526.1 s526.2 = false := by
  decide +kernel
theorem cut527 : optimized 6 s527.1 s527.2 = false := by
  decide +kernel
theorem cut528 : optimized 6 s528.1 s528.2 = false := by
  decide +kernel
theorem cut529 : optimized 6 s529.1 s529.2 = false := by
  decide +kernel
theorem cut530 : optimized 6 s530.1 s530.2 = false := by
  decide +kernel
theorem cut531 : optimized 6 s531.1 s531.2 = false := by
  decide +kernel
theorem cut532 : optimized 6 s532.1 s532.2 = false := by
  decide +kernel
theorem cut533 : optimized 6 s533.1 s533.2 = false := by
  decide +kernel
theorem cut534 : optimized 6 s534.1 s534.2 = false := by
  decide +kernel
theorem cut535 : optimized 6 s535.1 s535.2 = false := by
  decide +kernel
theorem cut536 : optimized 6 s536.1 s536.2 = false := by
  decide +kernel
theorem cut537 : optimized 6 s537.1 s537.2 = false := by
  decide +kernel
theorem cut538 : optimized 6 s538.1 s538.2 = false := by
  decide +kernel
theorem cut539 : optimized 6 s539.1 s539.2 = false := by
  decide +kernel
theorem cut540 : optimized 6 s540.1 s540.2 = false := by
  decide +kernel
theorem cut541 : optimized 6 s541.1 s541.2 = false := by
  decide +kernel
theorem cut542 : optimized 6 s542.1 s542.2 = false := by
  decide +kernel
theorem cut543 : optimized 6 s543.1 s543.2 = false := by
  decide +kernel
theorem cut544 : optimized 6 s544.1 s544.2 = false := by
  decide +kernel
theorem cut545 : optimized 6 s545.1 s545.2 = false := by
  decide +kernel
theorem cut546 : optimized 6 s546.1 s546.2 = false := by
  decide +kernel
theorem cut547 : optimized 6 s547.1 s547.2 = false := by
  decide +kernel
theorem cut548 : optimized 6 s548.1 s548.2 = false := by
  decide +kernel
theorem cut549 : optimized 6 s549.1 s549.2 = false := by
  decide +kernel
theorem cut550 : optimized 6 s550.1 s550.2 = false := by
  decide +kernel
theorem cut551 : optimized 6 s551.1 s551.2 = false := by
  decide +kernel
theorem cut552 : optimized 6 s552.1 s552.2 = false := by
  decide +kernel
theorem cut553 : optimized 6 s553.1 s553.2 = false := by
  decide +kernel
theorem cut554 : optimized 6 s554.1 s554.2 = false := by
  decide +kernel
theorem cut555 : optimized 6 s555.1 s555.2 = false := by
  decide +kernel
theorem cut556 : optimized 6 s556.1 s556.2 = false := by
  decide +kernel
theorem cut557 : optimized 6 s557.1 s557.2 = false := by
  decide +kernel
theorem cut558 : optimized 6 s558.1 s558.2 = false := by
  decide +kernel
theorem cut559 : optimized 6 s559.1 s559.2 = false := by
  decide +kernel
theorem cut560 : optimized 6 s560.1 s560.2 = false := by
  decide +kernel
theorem cut561 : optimized 6 s561.1 s561.2 = false := by
  decide +kernel
theorem cut562 : optimized 6 s562.1 s562.2 = false := by
  decide +kernel
theorem cut563 : optimized 6 s563.1 s563.2 = false := by
  decide +kernel
theorem cut564 : optimized 6 s564.1 s564.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut519 : optimized 7 s519.1 s519.2 = false := by
  apply reject_of_children (k := 6) (layer := [s477, s520, s479, s521, s522, s523, s480, s484, s524, s486, s525, s526, s527, s487, s528, s529, s530, s531, s532, s533, s534, s535, s536, s537, s538, s539, s540, s541, s542, s543, s544, s545, s546, s547, s548, s549, s550, s551, s552, s553, s554, s555, s556, s557, s558, s559, s560, s561, s562, s563, s564]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut477, cut520, cut479, cut521, cut522, cut523, cut480, cut484, cut524, cut486, cut525, cut526, cut527, cut487, cut528, cut529, cut530, cut531, cut532, cut533, cut534, cut535, cut536, cut537, cut538, cut539, cut540, cut541, cut542, cut543, cut544, cut545, cut546, cut547, cut548, cut549, cut550, cut551, cut552, cut553, cut554, cut555, cut556, cut557, cut558, cut559, cut560, cut561, cut562, cut563, cut564]
theorem cut566 : optimized 6 s566.1 s566.2 = false := by
  decide +kernel
theorem cut567 : optimized 6 s567.1 s567.2 = false := by
  decide +kernel
theorem cut568 : optimized 6 s568.1 s568.2 = false := by
  decide +kernel
theorem cut569 : optimized 6 s569.1 s569.2 = false := by
  decide +kernel
theorem cut570 : optimized 6 s570.1 s570.2 = false := by
  decide +kernel
theorem cut571 : optimized 6 s571.1 s571.2 = false := by
  decide +kernel
theorem cut572 : optimized 6 s572.1 s572.2 = false := by
  decide +kernel
theorem cut573 : optimized 6 s573.1 s573.2 = false := by
  decide +kernel
theorem cut574 : optimized 6 s574.1 s574.2 = false := by
  decide +kernel
theorem cut575 : optimized 6 s575.1 s575.2 = false := by
  decide +kernel
theorem cut576 : optimized 6 s576.1 s576.2 = false := by
  decide +kernel
theorem cut577 : optimized 6 s577.1 s577.2 = false := by
  decide +kernel
theorem cut578 : optimized 6 s578.1 s578.2 = false := by
  decide +kernel
theorem cut579 : optimized 6 s579.1 s579.2 = false := by
  decide +kernel
theorem cut580 : optimized 6 s580.1 s580.2 = false := by
  decide +kernel
theorem cut581 : optimized 6 s581.1 s581.2 = false := by
  decide +kernel
theorem cut582 : optimized 6 s582.1 s582.2 = false := by
  decide +kernel
theorem cut583 : optimized 6 s583.1 s583.2 = false := by
  decide +kernel
theorem cut584 : optimized 6 s584.1 s584.2 = false := by
  decide +kernel
theorem cut585 : optimized 6 s585.1 s585.2 = false := by
  decide +kernel
theorem cut586 : optimized 6 s586.1 s586.2 = false := by
  decide +kernel
theorem cut587 : optimized 6 s587.1 s587.2 = false := by
  decide +kernel
theorem cut588 : optimized 6 s588.1 s588.2 = false := by
  decide +kernel
theorem cut589 : optimized 6 s589.1 s589.2 = false := by
  decide +kernel
theorem cut590 : optimized 6 s590.1 s590.2 = false := by
  decide +kernel
theorem cut591 : optimized 6 s591.1 s591.2 = false := by
  decide +kernel
theorem cut592 : optimized 6 s592.1 s592.2 = false := by
  decide +kernel
theorem cut593 : optimized 6 s593.1 s593.2 = false := by
  decide +kernel
theorem cut594 : optimized 6 s594.1 s594.2 = false := by
  decide +kernel
theorem cut595 : optimized 6 s595.1 s595.2 = false := by
  decide +kernel
theorem cut596 : optimized 6 s596.1 s596.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut565 : optimized 7 s565.1 s565.2 = false := by
  apply reject_of_children (k := 6) (layer := [s482, s477, s566, s479, s480, s567, s476, s487, s568, s525, s527, s484, s569, s486, s570, s571, s572, s573, s574, s575, s576, s577, s578, s579, s580, s581, s582, s583, s584, s585, s586, s587, s588, s589, s590, s591, s592, s593, s594, s595, s596]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut482, cut477, cut566, cut479, cut480, cut567, cut476, cut487, cut568, cut525, cut527, cut484, cut569, cut486, cut570, cut571, cut572, cut573, cut574, cut575, cut576, cut577, cut578, cut579, cut580, cut581, cut582, cut583, cut584, cut585, cut586, cut587, cut588, cut589, cut590, cut591, cut592, cut593, cut594, cut595, cut596]
theorem cut598 : optimized 6 s598.1 s598.2 = false := by
  decide +kernel
theorem cut599 : optimized 6 s599.1 s599.2 = false := by
  decide +kernel
theorem cut600 : optimized 6 s600.1 s600.2 = false := by
  decide +kernel
theorem cut601 : optimized 6 s601.1 s601.2 = false := by
  decide +kernel
theorem cut602 : optimized 6 s602.1 s602.2 = false := by
  decide +kernel
theorem cut603 : optimized 6 s603.1 s603.2 = false := by
  decide +kernel
theorem cut604 : optimized 6 s604.1 s604.2 = false := by
  decide +kernel
theorem cut605 : optimized 6 s605.1 s605.2 = false := by
  decide +kernel
theorem cut606 : optimized 6 s606.1 s606.2 = false := by
  decide +kernel
theorem cut607 : optimized 6 s607.1 s607.2 = false := by
  decide +kernel
theorem cut608 : optimized 6 s608.1 s608.2 = false := by
  decide +kernel
theorem cut609 : optimized 6 s609.1 s609.2 = false := by
  decide +kernel
theorem cut610 : optimized 6 s610.1 s610.2 = false := by
  decide +kernel
theorem cut611 : optimized 6 s611.1 s611.2 = false := by
  decide +kernel
theorem cut612 : optimized 6 s612.1 s612.2 = false := by
  decide +kernel
theorem cut613 : optimized 6 s613.1 s613.2 = false := by
  decide +kernel
theorem cut614 : optimized 6 s614.1 s614.2 = false := by
  decide +kernel
theorem cut615 : optimized 6 s615.1 s615.2 = false := by
  decide +kernel
theorem cut616 : optimized 6 s616.1 s616.2 = false := by
  decide +kernel
theorem cut617 : optimized 6 s617.1 s617.2 = false := by
  decide +kernel
theorem cut618 : optimized 6 s618.1 s618.2 = false := by
  decide +kernel
theorem cut619 : optimized 6 s619.1 s619.2 = false := by
  decide +kernel
theorem cut620 : optimized 6 s620.1 s620.2 = false := by
  decide +kernel
theorem cut621 : optimized 6 s621.1 s621.2 = false := by
  decide +kernel
theorem cut622 : optimized 6 s622.1 s622.2 = false := by
  decide +kernel
theorem cut623 : optimized 6 s623.1 s623.2 = false := by
  decide +kernel
theorem cut624 : optimized 6 s624.1 s624.2 = false := by
  decide +kernel
theorem cut625 : optimized 6 s625.1 s625.2 = false := by
  decide +kernel
theorem cut626 : optimized 6 s626.1 s626.2 = false := by
  decide +kernel
theorem cut627 : optimized 6 s627.1 s627.2 = false := by
  decide +kernel
theorem cut628 : optimized 6 s628.1 s628.2 = false := by
  decide +kernel
theorem cut629 : optimized 6 s629.1 s629.2 = false := by
  decide +kernel
theorem cut630 : optimized 6 s630.1 s630.2 = false := by
  decide +kernel
theorem cut631 : optimized 6 s631.1 s631.2 = false := by
  decide +kernel
theorem cut632 : optimized 6 s632.1 s632.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut597 : optimized 7 s597.1 s597.2 = false := by
  apply reject_of_children (k := 6) (layer := [s480, s598, s521, s523, s477, s599, s479, s489, s484, s600, s486, s487, s601, s483, s602, s603, s604, s605, s606, s607, s608, s609, s610, s611, s612, s613, s614, s615, s616, s617, s618, s619, s620, s621, s622, s623, s624, s625, s626, s627, s628, s629, s630, s631, s632]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut480, cut598, cut521, cut523, cut477, cut599, cut479, cut489, cut484, cut600, cut486, cut487, cut601, cut483, cut602, cut603, cut604, cut605, cut606, cut607, cut608, cut609, cut610, cut611, cut612, cut613, cut614, cut615, cut616, cut617, cut618, cut619, cut620, cut621, cut622, cut623, cut624, cut625, cut626, cut627, cut628, cut629, cut630, cut631, cut632]
theorem cut634 : optimized 6 s634.1 s634.2 = false := by
  decide +kernel
theorem cut635 : optimized 6 s635.1 s635.2 = false := by
  decide +kernel
theorem cut636 : optimized 6 s636.1 s636.2 = false := by
  decide +kernel
theorem cut637 : optimized 6 s637.1 s637.2 = false := by
  decide +kernel
theorem cut638 : optimized 6 s638.1 s638.2 = false := by
  decide +kernel
theorem cut639 : optimized 6 s639.1 s639.2 = false := by
  decide +kernel
theorem cut640 : optimized 6 s640.1 s640.2 = false := by
  decide +kernel
theorem cut641 : optimized 6 s641.1 s641.2 = false := by
  decide +kernel
theorem cut642 : optimized 6 s642.1 s642.2 = false := by
  decide +kernel
theorem cut643 : optimized 6 s643.1 s643.2 = false := by
  decide +kernel
theorem cut644 : optimized 6 s644.1 s644.2 = false := by
  decide +kernel
theorem cut645 : optimized 6 s645.1 s645.2 = false := by
  decide +kernel
theorem cut646 : optimized 6 s646.1 s646.2 = false := by
  decide +kernel
theorem cut647 : optimized 6 s647.1 s647.2 = false := by
  decide +kernel
theorem cut648 : optimized 6 s648.1 s648.2 = false := by
  decide +kernel
theorem cut649 : optimized 6 s649.1 s649.2 = false := by
  decide +kernel
theorem cut650 : optimized 6 s650.1 s650.2 = false := by
  decide +kernel
theorem cut651 : optimized 6 s651.1 s651.2 = false := by
  decide +kernel
theorem cut652 : optimized 6 s652.1 s652.2 = false := by
  decide +kernel
theorem cut653 : optimized 6 s653.1 s653.2 = false := by
  decide +kernel
theorem cut654 : optimized 6 s654.1 s654.2 = false := by
  decide +kernel
theorem cut655 : optimized 6 s655.1 s655.2 = false := by
  decide +kernel
theorem cut656 : optimized 6 s656.1 s656.2 = false := by
  decide +kernel
theorem cut657 : optimized 6 s657.1 s657.2 = false := by
  decide +kernel
theorem cut658 : optimized 6 s658.1 s658.2 = false := by
  decide +kernel
theorem cut659 : optimized 6 s659.1 s659.2 = false := by
  decide +kernel
theorem cut660 : optimized 6 s660.1 s660.2 = false := by
  decide +kernel
theorem cut661 : optimized 6 s661.1 s661.2 = false := by
  decide +kernel
theorem cut662 : optimized 6 s662.1 s662.2 = false := by
  decide +kernel
theorem cut663 : optimized 6 s663.1 s663.2 = false := by
  decide +kernel
theorem cut664 : optimized 6 s664.1 s664.2 = false := by
  decide +kernel
theorem cut665 : optimized 6 s665.1 s665.2 = false := by
  decide +kernel
theorem cut666 : optimized 6 s666.1 s666.2 = false := by
  decide +kernel
theorem cut667 : optimized 6 s667.1 s667.2 = false := by
  decide +kernel
theorem cut668 : optimized 6 s668.1 s668.2 = false := by
  decide +kernel
theorem cut669 : optimized 6 s669.1 s669.2 = false := by
  decide +kernel
theorem cut670 : optimized 6 s670.1 s670.2 = false := by
  decide +kernel
theorem cut671 : optimized 6 s671.1 s671.2 = false := by
  decide +kernel
theorem cut672 : optimized 6 s672.1 s672.2 = false := by
  decide +kernel
theorem cut673 : optimized 6 s673.1 s673.2 = false := by
  decide +kernel
theorem cut674 : optimized 6 s674.1 s674.2 = false := by
  decide +kernel
theorem cut675 : optimized 6 s675.1 s675.2 = false := by
  decide +kernel
theorem cut676 : optimized 6 s676.1 s676.2 = false := by
  decide +kernel
theorem cut677 : optimized 6 s677.1 s677.2 = false := by
  decide +kernel
theorem cut678 : optimized 6 s678.1 s678.2 = false := by
  decide +kernel
theorem cut679 : optimized 6 s679.1 s679.2 = false := by
  decide +kernel
theorem cut680 : optimized 6 s680.1 s680.2 = false := by
  decide +kernel
theorem cut681 : optimized 6 s681.1 s681.2 = false := by
  decide +kernel
theorem cut682 : optimized 6 s682.1 s682.2 = false := by
  decide +kernel
theorem cut683 : optimized 6 s683.1 s683.2 = false := by
  decide +kernel
theorem cut684 : optimized 6 s684.1 s684.2 = false := by
  decide +kernel
theorem cut685 : optimized 6 s685.1 s685.2 = false := by
  decide +kernel
theorem cut686 : optimized 6 s686.1 s686.2 = false := by
  decide +kernel
theorem cut687 : optimized 6 s687.1 s687.2 = false := by
  decide +kernel
theorem cut688 : optimized 6 s688.1 s688.2 = false := by
  decide +kernel
theorem cut689 : optimized 6 s689.1 s689.2 = false := by
  decide +kernel
theorem cut690 : optimized 6 s690.1 s690.2 = false := by
  decide +kernel
theorem cut691 : optimized 6 s691.1 s691.2 = false := by
  decide +kernel
theorem cut692 : optimized 6 s692.1 s692.2 = false := by
  decide +kernel
theorem cut693 : optimized 6 s693.1 s693.2 = false := by
  decide +kernel
theorem cut694 : optimized 6 s694.1 s694.2 = false := by
  decide +kernel
theorem cut695 : optimized 6 s695.1 s695.2 = false := by
  decide +kernel
theorem cut696 : optimized 6 s696.1 s696.2 = false := by
  decide +kernel
theorem cut697 : optimized 6 s697.1 s697.2 = false := by
  decide +kernel
theorem cut698 : optimized 6 s698.1 s698.2 = false := by
  decide +kernel
theorem cut699 : optimized 6 s699.1 s699.2 = false := by
  decide +kernel
theorem cut700 : optimized 6 s700.1 s700.2 = false := by
  decide +kernel
theorem cut701 : optimized 6 s701.1 s701.2 = false := by
  decide +kernel
theorem cut702 : optimized 6 s702.1 s702.2 = false := by
  decide +kernel
theorem cut703 : optimized 6 s703.1 s703.2 = false := by
  decide +kernel
theorem cut704 : optimized 6 s704.1 s704.2 = false := by
  decide +kernel
theorem cut705 : optimized 6 s705.1 s705.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut633 : optimized 7 s633.1 s633.2 = false := by
  apply reject_of_children (k := 6) (layer := [s634, s635, s636, s637, s638, s639, s640, s641, s642, s643, s644, s645, s646, s647, s648, s649, s650, s651, s652, s653, s654, s655, s656, s657, s658, s659, s660, s661, s662, s663, s664, s665, s666, s667, s668, s669, s670, s671, s672, s673, s674, s675, s676, s677, s678, s679, s680, s681, s682, s683, s684, s685, s686, s687, s688, s689, s690, s691, s692, s693, s694, s695, s696, s697, s698, s699, s700, s701, s702, s703, s704, s705]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut634, cut635, cut636, cut637, cut638, cut639, cut640, cut641, cut642, cut643, cut644, cut645, cut646, cut647, cut648, cut649, cut650, cut651, cut652, cut653, cut654, cut655, cut656, cut657, cut658, cut659, cut660, cut661, cut662, cut663, cut664, cut665, cut666, cut667, cut668, cut669, cut670, cut671, cut672, cut673, cut674, cut675, cut676, cut677, cut678, cut679, cut680, cut681, cut682, cut683, cut684, cut685, cut686, cut687, cut688, cut689, cut690, cut691, cut692, cut693, cut694, cut695, cut696, cut697, cut698, cut699, cut700, cut701, cut702, cut703, cut704, cut705]
theorem cut707 : optimized 6 s707.1 s707.2 = false := by
  decide +kernel
theorem cut708 : optimized 6 s708.1 s708.2 = false := by
  decide +kernel
theorem cut709 : optimized 6 s709.1 s709.2 = false := by
  decide +kernel
theorem cut710 : optimized 6 s710.1 s710.2 = false := by
  decide +kernel
theorem cut711 : optimized 6 s711.1 s711.2 = false := by
  decide +kernel
theorem cut712 : optimized 6 s712.1 s712.2 = false := by
  decide +kernel
theorem cut713 : optimized 6 s713.1 s713.2 = false := by
  decide +kernel
theorem cut714 : optimized 6 s714.1 s714.2 = false := by
  decide +kernel
theorem cut715 : optimized 6 s715.1 s715.2 = false := by
  decide +kernel
theorem cut716 : optimized 6 s716.1 s716.2 = false := by
  decide +kernel
theorem cut717 : optimized 6 s717.1 s717.2 = false := by
  decide +kernel
theorem cut718 : optimized 6 s718.1 s718.2 = false := by
  decide +kernel
theorem cut719 : optimized 6 s719.1 s719.2 = false := by
  decide +kernel
theorem cut720 : optimized 6 s720.1 s720.2 = false := by
  decide +kernel
theorem cut721 : optimized 6 s721.1 s721.2 = false := by
  decide +kernel
theorem cut722 : optimized 6 s722.1 s722.2 = false := by
  decide +kernel
theorem cut723 : optimized 6 s723.1 s723.2 = false := by
  decide +kernel
theorem cut724 : optimized 6 s724.1 s724.2 = false := by
  decide +kernel
theorem cut725 : optimized 6 s725.1 s725.2 = false := by
  decide +kernel
theorem cut726 : optimized 6 s726.1 s726.2 = false := by
  decide +kernel
theorem cut727 : optimized 6 s727.1 s727.2 = false := by
  decide +kernel
theorem cut728 : optimized 6 s728.1 s728.2 = false := by
  decide +kernel
theorem cut729 : optimized 6 s729.1 s729.2 = false := by
  decide +kernel
theorem cut730 : optimized 6 s730.1 s730.2 = false := by
  decide +kernel
theorem cut731 : optimized 6 s731.1 s731.2 = false := by
  decide +kernel
theorem cut732 : optimized 6 s732.1 s732.2 = false := by
  decide +kernel
theorem cut733 : optimized 6 s733.1 s733.2 = false := by
  decide +kernel
theorem cut734 : optimized 6 s734.1 s734.2 = false := by
  decide +kernel
theorem cut735 : optimized 6 s735.1 s735.2 = false := by
  decide +kernel
theorem cut736 : optimized 6 s736.1 s736.2 = false := by
  decide +kernel
theorem cut737 : optimized 6 s737.1 s737.2 = false := by
  decide +kernel
theorem cut738 : optimized 6 s738.1 s738.2 = false := by
  decide +kernel
theorem cut739 : optimized 6 s739.1 s739.2 = false := by
  decide +kernel
theorem cut740 : optimized 6 s740.1 s740.2 = false := by
  decide +kernel
theorem cut741 : optimized 6 s741.1 s741.2 = false := by
  decide +kernel
theorem cut742 : optimized 6 s742.1 s742.2 = false := by
  decide +kernel
theorem cut743 : optimized 6 s743.1 s743.2 = false := by
  decide +kernel
theorem cut744 : optimized 6 s744.1 s744.2 = false := by
  decide +kernel
theorem cut745 : optimized 6 s745.1 s745.2 = false := by
  decide +kernel
theorem cut746 : optimized 6 s746.1 s746.2 = false := by
  decide +kernel
theorem cut747 : optimized 6 s747.1 s747.2 = false := by
  decide +kernel
theorem cut748 : optimized 6 s748.1 s748.2 = false := by
  decide +kernel
theorem cut749 : optimized 6 s749.1 s749.2 = false := by
  decide +kernel
theorem cut750 : optimized 6 s750.1 s750.2 = false := by
  decide +kernel
theorem cut751 : optimized 6 s751.1 s751.2 = false := by
  decide +kernel
theorem cut752 : optimized 6 s752.1 s752.2 = false := by
  decide +kernel
theorem cut753 : optimized 6 s753.1 s753.2 = false := by
  decide +kernel
theorem cut754 : optimized 6 s754.1 s754.2 = false := by
  decide +kernel
theorem cut755 : optimized 6 s755.1 s755.2 = false := by
  decide +kernel
theorem cut756 : optimized 6 s756.1 s756.2 = false := by
  decide +kernel
theorem cut757 : optimized 6 s757.1 s757.2 = false := by
  decide +kernel
theorem cut758 : optimized 6 s758.1 s758.2 = false := by
  decide +kernel
theorem cut759 : optimized 6 s759.1 s759.2 = false := by
  decide +kernel
theorem cut760 : optimized 6 s760.1 s760.2 = false := by
  decide +kernel
theorem cut761 : optimized 6 s761.1 s761.2 = false := by
  decide +kernel
theorem cut762 : optimized 6 s762.1 s762.2 = false := by
  decide +kernel
theorem cut763 : optimized 6 s763.1 s763.2 = false := by
  decide +kernel
theorem cut764 : optimized 6 s764.1 s764.2 = false := by
  decide +kernel
theorem cut765 : optimized 6 s765.1 s765.2 = false := by
  decide +kernel
theorem cut766 : optimized 6 s766.1 s766.2 = false := by
  decide +kernel
theorem cut767 : optimized 6 s767.1 s767.2 = false := by
  decide +kernel
theorem cut768 : optimized 6 s768.1 s768.2 = false := by
  decide +kernel
theorem cut769 : optimized 6 s769.1 s769.2 = false := by
  decide +kernel
theorem cut770 : optimized 6 s770.1 s770.2 = false := by
  decide +kernel
theorem cut771 : optimized 6 s771.1 s771.2 = false := by
  decide +kernel
theorem cut772 : optimized 6 s772.1 s772.2 = false := by
  decide +kernel
theorem cut773 : optimized 6 s773.1 s773.2 = false := by
  decide +kernel
theorem cut774 : optimized 6 s774.1 s774.2 = false := by
  decide +kernel
theorem cut775 : optimized 6 s775.1 s775.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut706 : optimized 7 s706.1 s706.2 = false := by
  apply reject_of_children (k := 6) (layer := [s707, s708, s709, s710, s711, s712, s713, s634, s635, s714, s715, s716, s717, s638, s718, s719, s720, s721, s722, s723, s724, s725, s726, s727, s728, s729, s730, s731, s732, s733, s734, s735, s736, s737, s738, s739, s740, s741, s742, s743, s744, s745, s746, s747, s748, s749, s750, s751, s752, s753, s754, s755, s756, s639, s757, s758, s759, s760, s761, s762, s763, s764, s765, s766, s767, s768, s769, s770, s771, s772, s773, s774, s775]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut707, cut708, cut709, cut710, cut711, cut712, cut713, cut634, cut635, cut714, cut715, cut716, cut717, cut638, cut718, cut719, cut720, cut721, cut722, cut723, cut724, cut725, cut726, cut727, cut728, cut729, cut730, cut731, cut732, cut733, cut734, cut735, cut736, cut737, cut738, cut739, cut740, cut741, cut742, cut743, cut744, cut745, cut746, cut747, cut748, cut749, cut750, cut751, cut752, cut753, cut754, cut755, cut756, cut639, cut757, cut758, cut759, cut760, cut761, cut762, cut763, cut764, cut765, cut766, cut767, cut768, cut769, cut770, cut771, cut772, cut773, cut774, cut775]
theorem cut777 : optimized 6 s777.1 s777.2 = false := by
  decide +kernel
theorem cut778 : optimized 6 s778.1 s778.2 = false := by
  decide +kernel
theorem cut779 : optimized 6 s779.1 s779.2 = false := by
  decide +kernel
theorem cut780 : optimized 6 s780.1 s780.2 = false := by
  decide +kernel
theorem cut781 : optimized 6 s781.1 s781.2 = false := by
  decide +kernel
theorem cut782 : optimized 6 s782.1 s782.2 = false := by
  decide +kernel
theorem cut783 : optimized 6 s783.1 s783.2 = false := by
  decide +kernel
theorem cut784 : optimized 6 s784.1 s784.2 = false := by
  decide +kernel
theorem cut785 : optimized 6 s785.1 s785.2 = false := by
  decide +kernel
theorem cut786 : optimized 6 s786.1 s786.2 = false := by
  decide +kernel
theorem cut787 : optimized 6 s787.1 s787.2 = false := by
  decide +kernel
theorem cut788 : optimized 6 s788.1 s788.2 = false := by
  decide +kernel
theorem cut789 : optimized 6 s789.1 s789.2 = false := by
  decide +kernel
theorem cut790 : optimized 6 s790.1 s790.2 = false := by
  decide +kernel
theorem cut791 : optimized 6 s791.1 s791.2 = false := by
  decide +kernel
theorem cut792 : optimized 6 s792.1 s792.2 = false := by
  decide +kernel
theorem cut793 : optimized 6 s793.1 s793.2 = false := by
  decide +kernel
theorem cut794 : optimized 6 s794.1 s794.2 = false := by
  decide +kernel
theorem cut795 : optimized 6 s795.1 s795.2 = false := by
  decide +kernel
theorem cut796 : optimized 6 s796.1 s796.2 = false := by
  decide +kernel
theorem cut797 : optimized 6 s797.1 s797.2 = false := by
  decide +kernel
theorem cut798 : optimized 6 s798.1 s798.2 = false := by
  decide +kernel
theorem cut799 : optimized 6 s799.1 s799.2 = false := by
  decide +kernel
theorem cut800 : optimized 6 s800.1 s800.2 = false := by
  decide +kernel
theorem cut801 : optimized 6 s801.1 s801.2 = false := by
  decide +kernel
theorem cut802 : optimized 6 s802.1 s802.2 = false := by
  decide +kernel
theorem cut803 : optimized 6 s803.1 s803.2 = false := by
  decide +kernel
theorem cut804 : optimized 6 s804.1 s804.2 = false := by
  decide +kernel
theorem cut805 : optimized 6 s805.1 s805.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut776 : optimized 7 s776.1 s776.2 = false := by
  apply reject_of_children (k := 6) (layer := [s708, s777, s710, s778, s779, s780, s711, s715, s781, s717, s782, s640, s783, s784, s718, s785, s786, s787, s788, s789, s790, s791, s792, s793, s794, s795, s796, s797, s798, s799, s800, s801, s802, s803, s804, s805]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut708, cut777, cut710, cut778, cut779, cut780, cut711, cut715, cut781, cut717, cut782, cut640, cut783, cut784, cut718, cut785, cut786, cut787, cut788, cut789, cut790, cut791, cut792, cut793, cut794, cut795, cut796, cut797, cut798, cut799, cut800, cut801, cut802, cut803, cut804, cut805]
theorem cut807 : optimized 6 s807.1 s807.2 = false := by
  decide +kernel
theorem cut808 : optimized 6 s808.1 s808.2 = false := by
  decide +kernel
theorem cut809 : optimized 6 s809.1 s809.2 = false := by
  decide +kernel
theorem cut810 : optimized 6 s810.1 s810.2 = false := by
  decide +kernel
theorem cut811 : optimized 6 s811.1 s811.2 = false := by
  decide +kernel
theorem cut812 : optimized 6 s812.1 s812.2 = false := by
  decide +kernel
theorem cut813 : optimized 6 s813.1 s813.2 = false := by
  decide +kernel
theorem cut814 : optimized 6 s814.1 s814.2 = false := by
  decide +kernel
theorem cut815 : optimized 6 s815.1 s815.2 = false := by
  decide +kernel
theorem cut816 : optimized 6 s816.1 s816.2 = false := by
  decide +kernel
theorem cut817 : optimized 6 s817.1 s817.2 = false := by
  decide +kernel
theorem cut818 : optimized 6 s818.1 s818.2 = false := by
  decide +kernel
theorem cut819 : optimized 6 s819.1 s819.2 = false := by
  decide +kernel
theorem cut820 : optimized 6 s820.1 s820.2 = false := by
  decide +kernel
theorem cut821 : optimized 6 s821.1 s821.2 = false := by
  decide +kernel
theorem cut822 : optimized 6 s822.1 s822.2 = false := by
  decide +kernel
theorem cut823 : optimized 6 s823.1 s823.2 = false := by
  decide +kernel
theorem cut824 : optimized 6 s824.1 s824.2 = false := by
  decide +kernel
theorem cut825 : optimized 6 s825.1 s825.2 = false := by
  decide +kernel
theorem cut826 : optimized 6 s826.1 s826.2 = false := by
  decide +kernel
theorem cut827 : optimized 6 s827.1 s827.2 = false := by
  decide +kernel
theorem cut828 : optimized 6 s828.1 s828.2 = false := by
  decide +kernel
theorem cut829 : optimized 6 s829.1 s829.2 = false := by
  decide +kernel
theorem cut830 : optimized 6 s830.1 s830.2 = false := by
  decide +kernel
theorem cut831 : optimized 6 s831.1 s831.2 = false := by
  decide +kernel
theorem cut832 : optimized 6 s832.1 s832.2 = false := by
  decide +kernel
theorem cut833 : optimized 6 s833.1 s833.2 = false := by
  decide +kernel
theorem cut834 : optimized 6 s834.1 s834.2 = false := by
  decide +kernel
theorem cut835 : optimized 6 s835.1 s835.2 = false := by
  decide +kernel
theorem cut836 : optimized 6 s836.1 s836.2 = false := by
  decide +kernel
theorem cut837 : optimized 6 s837.1 s837.2 = false := by
  decide +kernel
theorem cut838 : optimized 6 s838.1 s838.2 = false := by
  decide +kernel
theorem cut839 : optimized 6 s839.1 s839.2 = false := by
  decide +kernel
theorem cut840 : optimized 6 s840.1 s840.2 = false := by
  decide +kernel
theorem cut841 : optimized 6 s841.1 s841.2 = false := by
  decide +kernel
theorem cut842 : optimized 6 s842.1 s842.2 = false := by
  decide +kernel
theorem cut843 : optimized 6 s843.1 s843.2 = false := by
  decide +kernel
theorem cut844 : optimized 6 s844.1 s844.2 = false := by
  decide +kernel
theorem cut845 : optimized 6 s845.1 s845.2 = false := by
  decide +kernel
theorem cut846 : optimized 6 s846.1 s846.2 = false := by
  decide +kernel
theorem cut847 : optimized 6 s847.1 s847.2 = false := by
  decide +kernel
theorem cut848 : optimized 6 s848.1 s848.2 = false := by
  decide +kernel
theorem cut849 : optimized 6 s849.1 s849.2 = false := by
  decide +kernel
theorem cut850 : optimized 6 s850.1 s850.2 = false := by
  decide +kernel
theorem cut851 : optimized 6 s851.1 s851.2 = false := by
  decide +kernel
theorem cut852 : optimized 6 s852.1 s852.2 = false := by
  decide +kernel
theorem cut853 : optimized 6 s853.1 s853.2 = false := by
  decide +kernel
theorem cut854 : optimized 6 s854.1 s854.2 = false := by
  decide +kernel
theorem cut855 : optimized 6 s855.1 s855.2 = false := by
  decide +kernel
theorem cut856 : optimized 6 s856.1 s856.2 = false := by
  decide +kernel
theorem cut857 : optimized 6 s857.1 s857.2 = false := by
  decide +kernel
theorem cut858 : optimized 6 s858.1 s858.2 = false := by
  decide +kernel
theorem cut859 : optimized 6 s859.1 s859.2 = false := by
  decide +kernel
theorem cut860 : optimized 6 s860.1 s860.2 = false := by
  decide +kernel
theorem cut861 : optimized 6 s861.1 s861.2 = false := by
  decide +kernel
theorem cut862 : optimized 6 s862.1 s862.2 = false := by
  decide +kernel
theorem cut863 : optimized 6 s863.1 s863.2 = false := by
  decide +kernel
theorem cut864 : optimized 6 s864.1 s864.2 = false := by
  decide +kernel
theorem cut865 : optimized 6 s865.1 s865.2 = false := by
  decide +kernel
theorem cut866 : optimized 6 s866.1 s866.2 = false := by
  decide +kernel
theorem cut867 : optimized 6 s867.1 s867.2 = false := by
  decide +kernel
theorem cut868 : optimized 6 s868.1 s868.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut806 : optimized 7 s806.1 s806.2 = false := by
  apply reject_of_children (k := 6) (layer := [s640, s807, s808, s809, s810, s811, s634, s812, s813, s814, s815, s816, s817, s818, s819, s820, s821, s822, s823, s824, s825, s826, s827, s828, s829, s830, s831, s832, s833, s834, s835, s836, s837, s838, s839, s840, s841, s842, s843, s844, s845, s846, s847, s848, s849, s850, s851, s852, s853, s854, s855, s856, s857, s858, s859, s860, s861, s862, s863, s864, s865, s866, s867, s868]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut640, cut807, cut808, cut809, cut810, cut811, cut634, cut812, cut813, cut814, cut815, cut816, cut817, cut818, cut819, cut820, cut821, cut822, cut823, cut824, cut825, cut826, cut827, cut828, cut829, cut830, cut831, cut832, cut833, cut834, cut835, cut836, cut837, cut838, cut839, cut840, cut841, cut842, cut843, cut844, cut845, cut846, cut847, cut848, cut849, cut850, cut851, cut852, cut853, cut854, cut855, cut856, cut857, cut858, cut859, cut860, cut861, cut862, cut863, cut864, cut865, cut866, cut867, cut868]
theorem cut870 : optimized 6 s870.1 s870.2 = false := by
  decide +kernel
theorem cut871 : optimized 6 s871.1 s871.2 = false := by
  decide +kernel
theorem cut872 : optimized 6 s872.1 s872.2 = false := by
  decide +kernel
theorem cut873 : optimized 6 s873.1 s873.2 = false := by
  decide +kernel
theorem cut874 : optimized 6 s874.1 s874.2 = false := by
  decide +kernel
theorem cut875 : optimized 6 s875.1 s875.2 = false := by
  decide +kernel
theorem cut876 : optimized 6 s876.1 s876.2 = false := by
  decide +kernel
theorem cut877 : optimized 6 s877.1 s877.2 = false := by
  decide +kernel
theorem cut878 : optimized 6 s878.1 s878.2 = false := by
  decide +kernel
theorem cut879 : optimized 6 s879.1 s879.2 = false := by
  decide +kernel
theorem cut880 : optimized 6 s880.1 s880.2 = false := by
  decide +kernel
theorem cut881 : optimized 6 s881.1 s881.2 = false := by
  decide +kernel
theorem cut882 : optimized 6 s882.1 s882.2 = false := by
  decide +kernel
theorem cut883 : optimized 6 s883.1 s883.2 = false := by
  decide +kernel
theorem cut884 : optimized 6 s884.1 s884.2 = false := by
  decide +kernel
theorem cut885 : optimized 6 s885.1 s885.2 = false := by
  decide +kernel
theorem cut886 : optimized 6 s886.1 s886.2 = false := by
  decide +kernel
theorem cut887 : optimized 6 s887.1 s887.2 = false := by
  decide +kernel
theorem cut888 : optimized 6 s888.1 s888.2 = false := by
  decide +kernel
theorem cut889 : optimized 6 s889.1 s889.2 = false := by
  decide +kernel
theorem cut890 : optimized 6 s890.1 s890.2 = false := by
  decide +kernel
theorem cut891 : optimized 6 s891.1 s891.2 = false := by
  decide +kernel
theorem cut892 : optimized 6 s892.1 s892.2 = false := by
  decide +kernel
theorem cut893 : optimized 6 s893.1 s893.2 = false := by
  decide +kernel
theorem cut894 : optimized 6 s894.1 s894.2 = false := by
  decide +kernel
theorem cut895 : optimized 6 s895.1 s895.2 = false := by
  decide +kernel
theorem cut896 : optimized 6 s896.1 s896.2 = false := by
  decide +kernel
theorem cut897 : optimized 6 s897.1 s897.2 = false := by
  decide +kernel
theorem cut898 : optimized 6 s898.1 s898.2 = false := by
  decide +kernel
theorem cut899 : optimized 6 s899.1 s899.2 = false := by
  decide +kernel
theorem cut900 : optimized 6 s900.1 s900.2 = false := by
  decide +kernel
theorem cut901 : optimized 6 s901.1 s901.2 = false := by
  decide +kernel
theorem cut902 : optimized 6 s902.1 s902.2 = false := by
  decide +kernel
theorem cut903 : optimized 6 s903.1 s903.2 = false := by
  decide +kernel
theorem cut904 : optimized 6 s904.1 s904.2 = false := by
  decide +kernel
theorem cut905 : optimized 6 s905.1 s905.2 = false := by
  decide +kernel
theorem cut906 : optimized 6 s906.1 s906.2 = false := by
  decide +kernel
theorem cut907 : optimized 6 s907.1 s907.2 = false := by
  decide +kernel
theorem cut908 : optimized 6 s908.1 s908.2 = false := by
  decide +kernel
theorem cut909 : optimized 6 s909.1 s909.2 = false := by
  decide +kernel
theorem cut910 : optimized 6 s910.1 s910.2 = false := by
  decide +kernel
theorem cut911 : optimized 6 s911.1 s911.2 = false := by
  decide +kernel
theorem cut912 : optimized 6 s912.1 s912.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut869 : optimized 7 s869.1 s869.2 = false := by
  apply reject_of_children (k := 6) (layer := [s713, s708, s870, s710, s711, s871, s707, s810, s718, s872, s782, s640, s807, s784, s715, s873, s717, s874, s875, s876, s877, s878, s879, s880, s881, s882, s883, s884, s885, s886, s887, s888, s889, s811, s890, s891, s892, s893, s894, s895, s896, s897, s898, s899, s900, s901, s902, s903, s904, s905, s906, s907, s908, s909, s910, s911, s912]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut713, cut708, cut870, cut710, cut711, cut871, cut707, cut810, cut718, cut872, cut782, cut640, cut807, cut784, cut715, cut873, cut717, cut874, cut875, cut876, cut877, cut878, cut879, cut880, cut881, cut882, cut883, cut884, cut885, cut886, cut887, cut888, cut889, cut811, cut890, cut891, cut892, cut893, cut894, cut895, cut896, cut897, cut898, cut899, cut900, cut901, cut902, cut903, cut904, cut905, cut906, cut907, cut908, cut909, cut910, cut911, cut912]
theorem cut914 : optimized 6 s914.1 s914.2 = false := by
  decide +kernel
theorem cut915 : optimized 6 s915.1 s915.2 = false := by
  decide +kernel
theorem cut916 : optimized 6 s916.1 s916.2 = false := by
  decide +kernel
theorem cut917 : optimized 6 s917.1 s917.2 = false := by
  decide +kernel
theorem cut918 : optimized 6 s918.1 s918.2 = false := by
  decide +kernel
theorem cut919 : optimized 6 s919.1 s919.2 = false := by
  decide +kernel
theorem cut920 : optimized 6 s920.1 s920.2 = false := by
  decide +kernel
theorem cut921 : optimized 6 s921.1 s921.2 = false := by
  decide +kernel
theorem cut922 : optimized 6 s922.1 s922.2 = false := by
  decide +kernel
theorem cut923 : optimized 6 s923.1 s923.2 = false := by
  decide +kernel
theorem cut924 : optimized 6 s924.1 s924.2 = false := by
  decide +kernel
theorem cut925 : optimized 6 s925.1 s925.2 = false := by
  decide +kernel
theorem cut926 : optimized 6 s926.1 s926.2 = false := by
  decide +kernel
theorem cut927 : optimized 6 s927.1 s927.2 = false := by
  decide +kernel
theorem cut928 : optimized 6 s928.1 s928.2 = false := by
  decide +kernel
theorem cut929 : optimized 6 s929.1 s929.2 = false := by
  decide +kernel
theorem cut930 : optimized 6 s930.1 s930.2 = false := by
  decide +kernel
theorem cut931 : optimized 6 s931.1 s931.2 = false := by
  decide +kernel
theorem cut932 : optimized 6 s932.1 s932.2 = false := by
  decide +kernel
theorem cut933 : optimized 6 s933.1 s933.2 = false := by
  decide +kernel
theorem cut934 : optimized 6 s934.1 s934.2 = false := by
  decide +kernel
theorem cut935 : optimized 6 s935.1 s935.2 = false := by
  decide +kernel
theorem cut936 : optimized 6 s936.1 s936.2 = false := by
  decide +kernel
theorem cut937 : optimized 6 s937.1 s937.2 = false := by
  decide +kernel
theorem cut938 : optimized 6 s938.1 s938.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut913 : optimized 7 s913.1 s913.2 = false := by
  apply reject_of_children (k := 6) (layer := [s711, s914, s778, s780, s708, s915, s710, s720, s715, s916, s717, s718, s634, s917, s714, s918, s919, s920, s921, s922, s923, s924, s925, s926, s927, s928, s929, s930, s931, s932, s933, s934, s935, s936, s937, s938]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut711, cut914, cut778, cut780, cut708, cut915, cut710, cut720, cut715, cut916, cut717, cut718, cut634, cut917, cut714, cut918, cut919, cut920, cut921, cut922, cut923, cut924, cut925, cut926, cut927, cut928, cut929, cut930, cut931, cut932, cut933, cut934, cut935, cut936, cut937, cut938]
theorem cut940 : optimized 6 s940.1 s940.2 = false := by
  decide +kernel
theorem cut941 : optimized 6 s941.1 s941.2 = false := by
  decide +kernel
theorem cut942 : optimized 6 s942.1 s942.2 = false := by
  decide +kernel
theorem cut943 : optimized 6 s943.1 s943.2 = false := by
  decide +kernel
theorem cut944 : optimized 6 s944.1 s944.2 = false := by
  decide +kernel
theorem cut945 : optimized 6 s945.1 s945.2 = false := by
  decide +kernel
theorem cut946 : optimized 6 s946.1 s946.2 = false := by
  decide +kernel
theorem cut947 : optimized 6 s947.1 s947.2 = false := by
  decide +kernel
theorem cut948 : optimized 6 s948.1 s948.2 = false := by
  decide +kernel
theorem cut949 : optimized 6 s949.1 s949.2 = false := by
  decide +kernel
theorem cut950 : optimized 6 s950.1 s950.2 = false := by
  decide +kernel
theorem cut951 : optimized 6 s951.1 s951.2 = false := by
  decide +kernel
theorem cut952 : optimized 6 s952.1 s952.2 = false := by
  decide +kernel
theorem cut953 : optimized 6 s953.1 s953.2 = false := by
  decide +kernel
theorem cut954 : optimized 6 s954.1 s954.2 = false := by
  decide +kernel
theorem cut955 : optimized 6 s955.1 s955.2 = false := by
  decide +kernel
theorem cut956 : optimized 6 s956.1 s956.2 = false := by
  decide +kernel
theorem cut957 : optimized 6 s957.1 s957.2 = false := by
  decide +kernel
theorem cut958 : optimized 6 s958.1 s958.2 = false := by
  decide +kernel
theorem cut959 : optimized 6 s959.1 s959.2 = false := by
  decide +kernel
theorem cut960 : optimized 6 s960.1 s960.2 = false := by
  decide +kernel
theorem cut961 : optimized 6 s961.1 s961.2 = false := by
  decide +kernel
theorem cut962 : optimized 6 s962.1 s962.2 = false := by
  decide +kernel
theorem cut963 : optimized 6 s963.1 s963.2 = false := by
  decide +kernel
theorem cut964 : optimized 6 s964.1 s964.2 = false := by
  decide +kernel
theorem cut965 : optimized 6 s965.1 s965.2 = false := by
  decide +kernel
theorem cut966 : optimized 6 s966.1 s966.2 = false := by
  decide +kernel
theorem cut967 : optimized 6 s967.1 s967.2 = false := by
  decide +kernel
theorem cut968 : optimized 6 s968.1 s968.2 = false := by
  decide +kernel
theorem cut969 : optimized 6 s969.1 s969.2 = false := by
  decide +kernel
theorem cut970 : optimized 6 s970.1 s970.2 = false := by
  decide +kernel
theorem cut971 : optimized 6 s971.1 s971.2 = false := by
  decide +kernel
theorem cut972 : optimized 6 s972.1 s972.2 = false := by
  decide +kernel
theorem cut973 : optimized 6 s973.1 s973.2 = false := by
  decide +kernel
theorem cut974 : optimized 6 s974.1 s974.2 = false := by
  decide +kernel
theorem cut975 : optimized 6 s975.1 s975.2 = false := by
  decide +kernel
theorem cut976 : optimized 6 s976.1 s976.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut939 : optimized 7 s939.1 s939.2 = false := by
  apply reject_of_children (k := 6) (layer := [s940, s941, s942, s943, s944, s945, s946, s947, s948, s949, s950, s951, s952, s953, s954, s955, s956, s957, s958, s959, s960, s961, s962, s963, s964, s965, s966, s967, s968, s969, s970, s971, s972, s973, s974, s975, s976]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut940, cut941, cut942, cut943, cut944, cut945, cut946, cut947, cut948, cut949, cut950, cut951, cut952, cut953, cut954, cut955, cut956, cut957, cut958, cut959, cut960, cut961, cut962, cut963, cut964, cut965, cut966, cut967, cut968, cut969, cut970, cut971, cut972, cut973, cut974, cut975, cut976]
theorem cut978 : optimized 6 s978.1 s978.2 = false := by
  decide +kernel
theorem cut979 : optimized 6 s979.1 s979.2 = false := by
  decide +kernel
theorem cut980 : optimized 6 s980.1 s980.2 = false := by
  decide +kernel
theorem cut981 : optimized 6 s981.1 s981.2 = false := by
  decide +kernel
theorem cut982 : optimized 6 s982.1 s982.2 = false := by
  decide +kernel
theorem cut983 : optimized 6 s983.1 s983.2 = false := by
  decide +kernel
theorem cut984 : optimized 6 s984.1 s984.2 = false := by
  decide +kernel
theorem cut985 : optimized 6 s985.1 s985.2 = false := by
  decide +kernel
theorem cut986 : optimized 6 s986.1 s986.2 = false := by
  decide +kernel
theorem cut987 : optimized 6 s987.1 s987.2 = false := by
  decide +kernel
theorem cut988 : optimized 6 s988.1 s988.2 = false := by
  decide +kernel
theorem cut989 : optimized 6 s989.1 s989.2 = false := by
  decide +kernel
theorem cut990 : optimized 6 s990.1 s990.2 = false := by
  decide +kernel
theorem cut991 : optimized 6 s991.1 s991.2 = false := by
  decide +kernel
theorem cut992 : optimized 6 s992.1 s992.2 = false := by
  decide +kernel
theorem cut993 : optimized 6 s993.1 s993.2 = false := by
  decide +kernel
theorem cut994 : optimized 6 s994.1 s994.2 = false := by
  decide +kernel
theorem cut995 : optimized 6 s995.1 s995.2 = false := by
  decide +kernel
theorem cut996 : optimized 6 s996.1 s996.2 = false := by
  decide +kernel
theorem cut997 : optimized 6 s997.1 s997.2 = false := by
  decide +kernel
theorem cut998 : optimized 6 s998.1 s998.2 = false := by
  decide +kernel
theorem cut999 : optimized 6 s999.1 s999.2 = false := by
  decide +kernel
theorem cut1000 : optimized 6 s1000.1 s1000.2 = false := by
  decide +kernel
theorem cut1001 : optimized 6 s1001.1 s1001.2 = false := by
  decide +kernel
theorem cut1002 : optimized 6 s1002.1 s1002.2 = false := by
  decide +kernel
theorem cut1003 : optimized 6 s1003.1 s1003.2 = false := by
  decide +kernel
theorem cut1004 : optimized 6 s1004.1 s1004.2 = false := by
  decide +kernel
theorem cut1005 : optimized 6 s1005.1 s1005.2 = false := by
  decide +kernel
theorem cut1006 : optimized 6 s1006.1 s1006.2 = false := by
  decide +kernel
theorem cut1007 : optimized 6 s1007.1 s1007.2 = false := by
  decide +kernel
theorem cut1008 : optimized 6 s1008.1 s1008.2 = false := by
  decide +kernel
theorem cut1009 : optimized 6 s1009.1 s1009.2 = false := by
  decide +kernel
theorem cut1010 : optimized 6 s1010.1 s1010.2 = false := by
  decide +kernel
theorem cut1011 : optimized 6 s1011.1 s1011.2 = false := by
  decide +kernel
theorem cut1012 : optimized 6 s1012.1 s1012.2 = false := by
  decide +kernel
theorem cut1013 : optimized 6 s1013.1 s1013.2 = false := by
  decide +kernel
theorem cut1014 : optimized 6 s1014.1 s1014.2 = false := by
  decide +kernel
theorem cut1015 : optimized 6 s1015.1 s1015.2 = false := by
  decide +kernel
theorem cut1016 : optimized 6 s1016.1 s1016.2 = false := by
  decide +kernel
theorem cut1017 : optimized 6 s1017.1 s1017.2 = false := by
  decide +kernel
theorem cut1018 : optimized 6 s1018.1 s1018.2 = false := by
  decide +kernel
theorem cut1019 : optimized 6 s1019.1 s1019.2 = false := by
  decide +kernel
theorem cut1020 : optimized 6 s1020.1 s1020.2 = false := by
  decide +kernel
theorem cut1021 : optimized 6 s1021.1 s1021.2 = false := by
  decide +kernel
theorem cut1022 : optimized 6 s1022.1 s1022.2 = false := by
  decide +kernel
theorem cut1023 : optimized 6 s1023.1 s1023.2 = false := by
  decide +kernel
theorem cut1024 : optimized 6 s1024.1 s1024.2 = false := by
  decide +kernel
theorem cut1025 : optimized 6 s1025.1 s1025.2 = false := by
  decide +kernel
theorem cut1026 : optimized 6 s1026.1 s1026.2 = false := by
  decide +kernel
theorem cut1027 : optimized 6 s1027.1 s1027.2 = false := by
  decide +kernel
theorem cut1028 : optimized 6 s1028.1 s1028.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut977 : optimized 7 s977.1 s977.2 = false := by
  apply reject_of_children (k := 6) (layer := [s941, s978, s943, s979, s980, s981, s944, s948, s982, s950, s983, s984, s985, s951, s986, s987, s988, s989, s990, s991, s992, s993, s994, s995, s996, s997, s998, s999, s1000, s1001, s1002, s1003, s1004, s1005, s1006, s1007, s1008, s1009, s1010, s1011, s1012, s1013, s1014, s1015, s1016, s1017, s1018, s1019, s1020, s1021, s1022, s1023, s1024, s1025, s1026, s1027, s1028]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut941, cut978, cut943, cut979, cut980, cut981, cut944, cut948, cut982, cut950, cut983, cut984, cut985, cut951, cut986, cut987, cut988, cut989, cut990, cut991, cut992, cut993, cut994, cut995, cut996, cut997, cut998, cut999, cut1000, cut1001, cut1002, cut1003, cut1004, cut1005, cut1006, cut1007, cut1008, cut1009, cut1010, cut1011, cut1012, cut1013, cut1014, cut1015, cut1016, cut1017, cut1018, cut1019, cut1020, cut1021, cut1022, cut1023, cut1024, cut1025, cut1026, cut1027, cut1028]
theorem cut1030 : optimized 6 s1030.1 s1030.2 = false := by
  decide +kernel
theorem cut1031 : optimized 6 s1031.1 s1031.2 = false := by
  decide +kernel
theorem cut1032 : optimized 6 s1032.1 s1032.2 = false := by
  decide +kernel
theorem cut1033 : optimized 6 s1033.1 s1033.2 = false := by
  decide +kernel
theorem cut1034 : optimized 6 s1034.1 s1034.2 = false := by
  decide +kernel
theorem cut1035 : optimized 6 s1035.1 s1035.2 = false := by
  decide +kernel
theorem cut1036 : optimized 6 s1036.1 s1036.2 = false := by
  decide +kernel
theorem cut1037 : optimized 6 s1037.1 s1037.2 = false := by
  decide +kernel
theorem cut1038 : optimized 6 s1038.1 s1038.2 = false := by
  decide +kernel
theorem cut1039 : optimized 6 s1039.1 s1039.2 = false := by
  decide +kernel
theorem cut1040 : optimized 6 s1040.1 s1040.2 = false := by
  decide +kernel
theorem cut1041 : optimized 6 s1041.1 s1041.2 = false := by
  decide +kernel
theorem cut1042 : optimized 6 s1042.1 s1042.2 = false := by
  decide +kernel
theorem cut1043 : optimized 6 s1043.1 s1043.2 = false := by
  decide +kernel
theorem cut1044 : optimized 6 s1044.1 s1044.2 = false := by
  decide +kernel
theorem cut1045 : optimized 6 s1045.1 s1045.2 = false := by
  decide +kernel
theorem cut1046 : optimized 6 s1046.1 s1046.2 = false := by
  decide +kernel
theorem cut1047 : optimized 6 s1047.1 s1047.2 = false := by
  decide +kernel
theorem cut1048 : optimized 6 s1048.1 s1048.2 = false := by
  decide +kernel
theorem cut1049 : optimized 6 s1049.1 s1049.2 = false := by
  decide +kernel
theorem cut1050 : optimized 6 s1050.1 s1050.2 = false := by
  decide +kernel
theorem cut1051 : optimized 6 s1051.1 s1051.2 = false := by
  decide +kernel
theorem cut1052 : optimized 6 s1052.1 s1052.2 = false := by
  decide +kernel
theorem cut1053 : optimized 6 s1053.1 s1053.2 = false := by
  decide +kernel
theorem cut1054 : optimized 6 s1054.1 s1054.2 = false := by
  decide +kernel
theorem cut1055 : optimized 6 s1055.1 s1055.2 = false := by
  decide +kernel
theorem cut1056 : optimized 6 s1056.1 s1056.2 = false := by
  decide +kernel
theorem cut1057 : optimized 6 s1057.1 s1057.2 = false := by
  decide +kernel
theorem cut1058 : optimized 6 s1058.1 s1058.2 = false := by
  decide +kernel
theorem cut1059 : optimized 6 s1059.1 s1059.2 = false := by
  decide +kernel
theorem cut1060 : optimized 6 s1060.1 s1060.2 = false := by
  decide +kernel
theorem cut1061 : optimized 6 s1061.1 s1061.2 = false := by
  decide +kernel
theorem cut1062 : optimized 6 s1062.1 s1062.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut1029 : optimized 7 s1029.1 s1029.2 = false := by
  apply reject_of_children (k := 6) (layer := [s946, s941, s1030, s943, s944, s1031, s940, s951, s1032, s983, s985, s948, s1033, s950, s1034, s1035, s1036, s1037, s1038, s1039, s1040, s1041, s1042, s1043, s1044, s1045, s1046, s1047, s1048, s1049, s1050, s1051, s1052, s1053, s1054, s1055, s1056, s1057, s1058, s1059, s1060, s1061, s1062]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut946, cut941, cut1030, cut943, cut944, cut1031, cut940, cut951, cut1032, cut983, cut985, cut948, cut1033, cut950, cut1034, cut1035, cut1036, cut1037, cut1038, cut1039, cut1040, cut1041, cut1042, cut1043, cut1044, cut1045, cut1046, cut1047, cut1048, cut1049, cut1050, cut1051, cut1052, cut1053, cut1054, cut1055, cut1056, cut1057, cut1058, cut1059, cut1060, cut1061, cut1062]
theorem cut1064 : optimized 6 s1064.1 s1064.2 = false := by
  decide +kernel
theorem cut1065 : optimized 6 s1065.1 s1065.2 = false := by
  decide +kernel
theorem cut1066 : optimized 6 s1066.1 s1066.2 = false := by
  decide +kernel
theorem cut1067 : optimized 6 s1067.1 s1067.2 = false := by
  decide +kernel
theorem cut1068 : optimized 6 s1068.1 s1068.2 = false := by
  decide +kernel
theorem cut1069 : optimized 6 s1069.1 s1069.2 = false := by
  decide +kernel
theorem cut1070 : optimized 6 s1070.1 s1070.2 = false := by
  decide +kernel
theorem cut1071 : optimized 6 s1071.1 s1071.2 = false := by
  decide +kernel
theorem cut1072 : optimized 6 s1072.1 s1072.2 = false := by
  decide +kernel
theorem cut1073 : optimized 6 s1073.1 s1073.2 = false := by
  decide +kernel
theorem cut1074 : optimized 6 s1074.1 s1074.2 = false := by
  decide +kernel
theorem cut1075 : optimized 6 s1075.1 s1075.2 = false := by
  decide +kernel
theorem cut1076 : optimized 6 s1076.1 s1076.2 = false := by
  decide +kernel
theorem cut1077 : optimized 6 s1077.1 s1077.2 = false := by
  decide +kernel
theorem cut1078 : optimized 6 s1078.1 s1078.2 = false := by
  decide +kernel
theorem cut1079 : optimized 6 s1079.1 s1079.2 = false := by
  decide +kernel
theorem cut1080 : optimized 6 s1080.1 s1080.2 = false := by
  decide +kernel
theorem cut1081 : optimized 6 s1081.1 s1081.2 = false := by
  decide +kernel
theorem cut1082 : optimized 6 s1082.1 s1082.2 = false := by
  decide +kernel
theorem cut1083 : optimized 6 s1083.1 s1083.2 = false := by
  decide +kernel
theorem cut1084 : optimized 6 s1084.1 s1084.2 = false := by
  decide +kernel
theorem cut1085 : optimized 6 s1085.1 s1085.2 = false := by
  decide +kernel
theorem cut1086 : optimized 6 s1086.1 s1086.2 = false := by
  decide +kernel
theorem cut1087 : optimized 6 s1087.1 s1087.2 = false := by
  decide +kernel
theorem cut1088 : optimized 6 s1088.1 s1088.2 = false := by
  decide +kernel
theorem cut1089 : optimized 6 s1089.1 s1089.2 = false := by
  decide +kernel
theorem cut1090 : optimized 6 s1090.1 s1090.2 = false := by
  decide +kernel
theorem cut1091 : optimized 6 s1091.1 s1091.2 = false := by
  decide +kernel
theorem cut1092 : optimized 6 s1092.1 s1092.2 = false := by
  decide +kernel
theorem cut1093 : optimized 6 s1093.1 s1093.2 = false := by
  decide +kernel
theorem cut1094 : optimized 6 s1094.1 s1094.2 = false := by
  decide +kernel
theorem cut1095 : optimized 6 s1095.1 s1095.2 = false := by
  decide +kernel
theorem cut1096 : optimized 6 s1096.1 s1096.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut1063 : optimized 7 s1063.1 s1063.2 = false := by
  apply reject_of_children (k := 6) (layer := [s944, s1064, s979, s981, s941, s1065, s943, s953, s948, s1066, s950, s951, s1067, s947, s1068, s1069, s1070, s1071, s1072, s1073, s1074, s1075, s1076, s1077, s1078, s1079, s1080, s1081, s1082, s1083, s1084, s1085, s1086, s1087, s1088, s1089, s1090, s1091, s1092, s1093, s1094, s1095, s1096]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut944, cut1064, cut979, cut981, cut941, cut1065, cut943, cut953, cut948, cut1066, cut950, cut951, cut1067, cut947, cut1068, cut1069, cut1070, cut1071, cut1072, cut1073, cut1074, cut1075, cut1076, cut1077, cut1078, cut1079, cut1080, cut1081, cut1082, cut1083, cut1084, cut1085, cut1086, cut1087, cut1088, cut1089, cut1090, cut1091, cut1092, cut1093, cut1094, cut1095, cut1096]
theorem cut1098 : optimized 6 s1098.1 s1098.2 = false := by
  decide +kernel
theorem cut1099 : optimized 6 s1099.1 s1099.2 = false := by
  decide +kernel
theorem cut1100 : optimized 6 s1100.1 s1100.2 = false := by
  decide +kernel
theorem cut1101 : optimized 6 s1101.1 s1101.2 = false := by
  decide +kernel
theorem cut1102 : optimized 6 s1102.1 s1102.2 = false := by
  decide +kernel
theorem cut1103 : optimized 6 s1103.1 s1103.2 = false := by
  decide +kernel
theorem cut1104 : optimized 6 s1104.1 s1104.2 = false := by
  decide +kernel
theorem cut1105 : optimized 6 s1105.1 s1105.2 = false := by
  decide +kernel
theorem cut1106 : optimized 6 s1106.1 s1106.2 = false := by
  decide +kernel
theorem cut1107 : optimized 6 s1107.1 s1107.2 = false := by
  decide +kernel
theorem cut1108 : optimized 6 s1108.1 s1108.2 = false := by
  decide +kernel
theorem cut1109 : optimized 6 s1109.1 s1109.2 = false := by
  decide +kernel
theorem cut1110 : optimized 6 s1110.1 s1110.2 = false := by
  decide +kernel
theorem cut1111 : optimized 6 s1111.1 s1111.2 = false := by
  decide +kernel
theorem cut1112 : optimized 6 s1112.1 s1112.2 = false := by
  decide +kernel
theorem cut1113 : optimized 6 s1113.1 s1113.2 = false := by
  decide +kernel
theorem cut1114 : optimized 6 s1114.1 s1114.2 = false := by
  decide +kernel
theorem cut1115 : optimized 6 s1115.1 s1115.2 = false := by
  decide +kernel
theorem cut1116 : optimized 6 s1116.1 s1116.2 = false := by
  decide +kernel
theorem cut1117 : optimized 6 s1117.1 s1117.2 = false := by
  decide +kernel
theorem cut1118 : optimized 6 s1118.1 s1118.2 = false := by
  decide +kernel
theorem cut1119 : optimized 6 s1119.1 s1119.2 = false := by
  decide +kernel
theorem cut1120 : optimized 6 s1120.1 s1120.2 = false := by
  decide +kernel
theorem cut1121 : optimized 6 s1121.1 s1121.2 = false := by
  decide +kernel
theorem cut1122 : optimized 6 s1122.1 s1122.2 = false := by
  decide +kernel
theorem cut1123 : optimized 6 s1123.1 s1123.2 = false := by
  decide +kernel
theorem cut1124 : optimized 6 s1124.1 s1124.2 = false := by
  decide +kernel
theorem cut1125 : optimized 6 s1125.1 s1125.2 = false := by
  decide +kernel
theorem cut1126 : optimized 6 s1126.1 s1126.2 = false := by
  decide +kernel
theorem cut1127 : optimized 6 s1127.1 s1127.2 = false := by
  decide +kernel
theorem cut1128 : optimized 6 s1128.1 s1128.2 = false := by
  decide +kernel
theorem cut1129 : optimized 6 s1129.1 s1129.2 = false := by
  decide +kernel
theorem cut1130 : optimized 6 s1130.1 s1130.2 = false := by
  decide +kernel
theorem cut1131 : optimized 6 s1131.1 s1131.2 = false := by
  decide +kernel
theorem cut1132 : optimized 6 s1132.1 s1132.2 = false := by
  decide +kernel
theorem cut1133 : optimized 6 s1133.1 s1133.2 = false := by
  decide +kernel
theorem cut1134 : optimized 6 s1134.1 s1134.2 = false := by
  decide +kernel
theorem cut1135 : optimized 6 s1135.1 s1135.2 = false := by
  decide +kernel
theorem cut1136 : optimized 6 s1136.1 s1136.2 = false := by
  decide +kernel
theorem cut1137 : optimized 6 s1137.1 s1137.2 = false := by
  decide +kernel
theorem cut1138 : optimized 6 s1138.1 s1138.2 = false := by
  decide +kernel
theorem cut1139 : optimized 6 s1139.1 s1139.2 = false := by
  decide +kernel
theorem cut1140 : optimized 6 s1140.1 s1140.2 = false := by
  decide +kernel
theorem cut1141 : optimized 6 s1141.1 s1141.2 = false := by
  decide +kernel
theorem cut1142 : optimized 6 s1142.1 s1142.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut1097 : optimized 7 s1097.1 s1097.2 = false := by
  apply reject_of_children (k := 6) (layer := [s1098, s1099, s1100, s1101, s1102, s1103, s1104, s1105, s1106, s1107, s1108, s1109, s1110, s1111, s1112, s1113, s1114, s1115, s1116, s1117, s1118, s1119, s1120, s1121, s1122, s1123, s1124, s1125, s1126, s1127, s1128, s1129, s1130, s1131, s1132, s1133, s1134, s1135, s1136, s1137, s1138, s1139, s1140, s1141, s1142]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut1098, cut1099, cut1100, cut1101, cut1102, cut1103, cut1104, cut1105, cut1106, cut1107, cut1108, cut1109, cut1110, cut1111, cut1112, cut1113, cut1114, cut1115, cut1116, cut1117, cut1118, cut1119, cut1120, cut1121, cut1122, cut1123, cut1124, cut1125, cut1126, cut1127, cut1128, cut1129, cut1130, cut1131, cut1132, cut1133, cut1134, cut1135, cut1136, cut1137, cut1138, cut1139, cut1140, cut1141, cut1142]
theorem cut1144 : optimized 6 s1144.1 s1144.2 = false := by
  decide +kernel
theorem cut1145 : optimized 6 s1145.1 s1145.2 = false := by
  decide +kernel
theorem cut1146 : optimized 6 s1146.1 s1146.2 = false := by
  decide +kernel
theorem cut1147 : optimized 6 s1147.1 s1147.2 = false := by
  decide +kernel
theorem cut1148 : optimized 6 s1148.1 s1148.2 = false := by
  decide +kernel
theorem cut1149 : optimized 6 s1149.1 s1149.2 = false := by
  decide +kernel
theorem cut1150 : optimized 6 s1150.1 s1150.2 = false := by
  decide +kernel
theorem cut1151 : optimized 6 s1151.1 s1151.2 = false := by
  decide +kernel
theorem cut1152 : optimized 6 s1152.1 s1152.2 = false := by
  decide +kernel
theorem cut1153 : optimized 6 s1153.1 s1153.2 = false := by
  decide +kernel
theorem cut1154 : optimized 6 s1154.1 s1154.2 = false := by
  decide +kernel
theorem cut1155 : optimized 6 s1155.1 s1155.2 = false := by
  decide +kernel
theorem cut1156 : optimized 6 s1156.1 s1156.2 = false := by
  decide +kernel
theorem cut1157 : optimized 6 s1157.1 s1157.2 = false := by
  decide +kernel
theorem cut1158 : optimized 6 s1158.1 s1158.2 = false := by
  decide +kernel
theorem cut1159 : optimized 6 s1159.1 s1159.2 = false := by
  decide +kernel
theorem cut1160 : optimized 6 s1160.1 s1160.2 = false := by
  decide +kernel
theorem cut1161 : optimized 6 s1161.1 s1161.2 = false := by
  decide +kernel
theorem cut1162 : optimized 6 s1162.1 s1162.2 = false := by
  decide +kernel
theorem cut1163 : optimized 6 s1163.1 s1163.2 = false := by
  decide +kernel
theorem cut1164 : optimized 6 s1164.1 s1164.2 = false := by
  decide +kernel
theorem cut1165 : optimized 6 s1165.1 s1165.2 = false := by
  decide +kernel
theorem cut1166 : optimized 6 s1166.1 s1166.2 = false := by
  decide +kernel
theorem cut1167 : optimized 6 s1167.1 s1167.2 = false := by
  decide +kernel
theorem cut1168 : optimized 6 s1168.1 s1168.2 = false := by
  decide +kernel
theorem cut1169 : optimized 6 s1169.1 s1169.2 = false := by
  decide +kernel
theorem cut1170 : optimized 6 s1170.1 s1170.2 = false := by
  decide +kernel
theorem cut1171 : optimized 6 s1171.1 s1171.2 = false := by
  decide +kernel
theorem cut1172 : optimized 6 s1172.1 s1172.2 = false := by
  decide +kernel
theorem cut1173 : optimized 6 s1173.1 s1173.2 = false := by
  decide +kernel
theorem cut1174 : optimized 6 s1174.1 s1174.2 = false := by
  decide +kernel
theorem cut1175 : optimized 6 s1175.1 s1175.2 = false := by
  decide +kernel
theorem cut1176 : optimized 6 s1176.1 s1176.2 = false := by
  decide +kernel
theorem cut1177 : optimized 6 s1177.1 s1177.2 = false := by
  decide +kernel
theorem cut1178 : optimized 6 s1178.1 s1178.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut1143 : optimized 7 s1143.1 s1143.2 = false := by
  apply reject_of_children (k := 6) (layer := [s1099, s1144, s1101, s1145, s1146, s1147, s1102, s1106, s1148, s1108, s1149, s1150, s1151, s1109, s1152, s1153, s1154, s1155, s1156, s1157, s1158, s1159, s1160, s1161, s1162, s1163, s1164, s1165, s1166, s1167, s1168, s1169, s1170, s1171, s1172, s1173, s1174, s1175, s1176, s1177, s1178]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut1099, cut1144, cut1101, cut1145, cut1146, cut1147, cut1102, cut1106, cut1148, cut1108, cut1149, cut1150, cut1151, cut1109, cut1152, cut1153, cut1154, cut1155, cut1156, cut1157, cut1158, cut1159, cut1160, cut1161, cut1162, cut1163, cut1164, cut1165, cut1166, cut1167, cut1168, cut1169, cut1170, cut1171, cut1172, cut1173, cut1174, cut1175, cut1176, cut1177, cut1178]
theorem cut1180 : optimized 6 s1180.1 s1180.2 = false := by
  decide +kernel
theorem cut1181 : optimized 6 s1181.1 s1181.2 = false := by
  decide +kernel
theorem cut1182 : optimized 6 s1182.1 s1182.2 = false := by
  decide +kernel
theorem cut1183 : optimized 6 s1183.1 s1183.2 = false := by
  decide +kernel
theorem cut1184 : optimized 6 s1184.1 s1184.2 = false := by
  decide +kernel
theorem cut1185 : optimized 6 s1185.1 s1185.2 = false := by
  decide +kernel
theorem cut1186 : optimized 6 s1186.1 s1186.2 = false := by
  decide +kernel
theorem cut1187 : optimized 6 s1187.1 s1187.2 = false := by
  decide +kernel
theorem cut1188 : optimized 6 s1188.1 s1188.2 = false := by
  decide +kernel
theorem cut1189 : optimized 6 s1189.1 s1189.2 = false := by
  decide +kernel
theorem cut1190 : optimized 6 s1190.1 s1190.2 = false := by
  decide +kernel
theorem cut1191 : optimized 6 s1191.1 s1191.2 = false := by
  decide +kernel
theorem cut1192 : optimized 6 s1192.1 s1192.2 = false := by
  decide +kernel
theorem cut1193 : optimized 6 s1193.1 s1193.2 = false := by
  decide +kernel
theorem cut1194 : optimized 6 s1194.1 s1194.2 = false := by
  decide +kernel
theorem cut1195 : optimized 6 s1195.1 s1195.2 = false := by
  decide +kernel
theorem cut1196 : optimized 6 s1196.1 s1196.2 = false := by
  decide +kernel
theorem cut1197 : optimized 6 s1197.1 s1197.2 = false := by
  decide +kernel
theorem cut1198 : optimized 6 s1198.1 s1198.2 = false := by
  decide +kernel
theorem cut1199 : optimized 6 s1199.1 s1199.2 = false := by
  decide +kernel
theorem cut1200 : optimized 6 s1200.1 s1200.2 = false := by
  decide +kernel
theorem cut1201 : optimized 6 s1201.1 s1201.2 = false := by
  decide +kernel
theorem cut1202 : optimized 6 s1202.1 s1202.2 = false := by
  decide +kernel
theorem cut1203 : optimized 6 s1203.1 s1203.2 = false := by
  decide +kernel
theorem cut1204 : optimized 6 s1204.1 s1204.2 = false := by
  decide +kernel
theorem cut1205 : optimized 6 s1205.1 s1205.2 = false := by
  decide +kernel
theorem cut1206 : optimized 6 s1206.1 s1206.2 = false := by
  decide +kernel
theorem cut1207 : optimized 6 s1207.1 s1207.2 = false := by
  decide +kernel
theorem cut1208 : optimized 6 s1208.1 s1208.2 = false := by
  decide +kernel
theorem cut1209 : optimized 6 s1209.1 s1209.2 = false := by
  decide +kernel
theorem cut1210 : optimized 6 s1210.1 s1210.2 = false := by
  decide +kernel
theorem cut1211 : optimized 6 s1211.1 s1211.2 = false := by
  decide +kernel
theorem cut1212 : optimized 6 s1212.1 s1212.2 = false := by
  decide +kernel
theorem cut1213 : optimized 6 s1213.1 s1213.2 = false := by
  decide +kernel
theorem cut1214 : optimized 6 s1214.1 s1214.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut1179 : optimized 7 s1179.1 s1179.2 = false := by
  apply reject_of_children (k := 6) (layer := [s1104, s1099, s1180, s1101, s1102, s1181, s1098, s1109, s1182, s1149, s1151, s1106, s1183, s1108, s1184, s1185, s1186, s1187, s1188, s1189, s1190, s1191, s1192, s1193, s1194, s1195, s1196, s1197, s1198, s1199, s1200, s1201, s1202, s1203, s1204, s1205, s1206, s1207, s1208, s1209, s1210, s1211, s1212, s1213, s1214]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut1104, cut1099, cut1180, cut1101, cut1102, cut1181, cut1098, cut1109, cut1182, cut1149, cut1151, cut1106, cut1183, cut1108, cut1184, cut1185, cut1186, cut1187, cut1188, cut1189, cut1190, cut1191, cut1192, cut1193, cut1194, cut1195, cut1196, cut1197, cut1198, cut1199, cut1200, cut1201, cut1202, cut1203, cut1204, cut1205, cut1206, cut1207, cut1208, cut1209, cut1210, cut1211, cut1212, cut1213, cut1214]
theorem cut1216 : optimized 6 s1216.1 s1216.2 = false := by
  decide +kernel
theorem cut1217 : optimized 6 s1217.1 s1217.2 = false := by
  decide +kernel
theorem cut1218 : optimized 6 s1218.1 s1218.2 = false := by
  decide +kernel
theorem cut1219 : optimized 6 s1219.1 s1219.2 = false := by
  decide +kernel
theorem cut1220 : optimized 6 s1220.1 s1220.2 = false := by
  decide +kernel
theorem cut1221 : optimized 6 s1221.1 s1221.2 = false := by
  decide +kernel
theorem cut1222 : optimized 6 s1222.1 s1222.2 = false := by
  decide +kernel
theorem cut1223 : optimized 6 s1223.1 s1223.2 = false := by
  decide +kernel
theorem cut1224 : optimized 6 s1224.1 s1224.2 = false := by
  decide +kernel
theorem cut1225 : optimized 6 s1225.1 s1225.2 = false := by
  decide +kernel
theorem cut1226 : optimized 6 s1226.1 s1226.2 = false := by
  decide +kernel
theorem cut1227 : optimized 6 s1227.1 s1227.2 = false := by
  decide +kernel
theorem cut1228 : optimized 6 s1228.1 s1228.2 = false := by
  decide +kernel
theorem cut1229 : optimized 6 s1229.1 s1229.2 = false := by
  decide +kernel
theorem cut1230 : optimized 6 s1230.1 s1230.2 = false := by
  decide +kernel
theorem cut1231 : optimized 6 s1231.1 s1231.2 = false := by
  decide +kernel
theorem cut1232 : optimized 6 s1232.1 s1232.2 = false := by
  decide +kernel
theorem cut1233 : optimized 6 s1233.1 s1233.2 = false := by
  decide +kernel
theorem cut1234 : optimized 6 s1234.1 s1234.2 = false := by
  decide +kernel
theorem cut1235 : optimized 6 s1235.1 s1235.2 = false := by
  decide +kernel
theorem cut1236 : optimized 6 s1236.1 s1236.2 = false := by
  decide +kernel
theorem cut1237 : optimized 6 s1237.1 s1237.2 = false := by
  decide +kernel
theorem cut1238 : optimized 6 s1238.1 s1238.2 = false := by
  decide +kernel
theorem cut1239 : optimized 6 s1239.1 s1239.2 = false := by
  decide +kernel
theorem cut1240 : optimized 6 s1240.1 s1240.2 = false := by
  decide +kernel
theorem cut1241 : optimized 6 s1241.1 s1241.2 = false := by
  decide +kernel
theorem cut1242 : optimized 6 s1242.1 s1242.2 = false := by
  decide +kernel
theorem cut1243 : optimized 6 s1243.1 s1243.2 = false := by
  decide +kernel
theorem cut1244 : optimized 6 s1244.1 s1244.2 = false := by
  decide +kernel
theorem cut1245 : optimized 6 s1245.1 s1245.2 = false := by
  decide +kernel
theorem cut1246 : optimized 6 s1246.1 s1246.2 = false := by
  decide +kernel
theorem cut1247 : optimized 6 s1247.1 s1247.2 = false := by
  decide +kernel
theorem cut1248 : optimized 6 s1248.1 s1248.2 = false := by
  decide +kernel
theorem cut1249 : optimized 6 s1249.1 s1249.2 = false := by
  decide +kernel
theorem cut1250 : optimized 6 s1250.1 s1250.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut1215 : optimized 7 s1215.1 s1215.2 = false := by
  apply reject_of_children (k := 6) (layer := [s1102, s1216, s1145, s1147, s1099, s1217, s1101, s1111, s1106, s1218, s1108, s1109, s1219, s1105, s1220, s1221, s1222, s1223, s1224, s1225, s1226, s1227, s1228, s1229, s1230, s1231, s1232, s1233, s1234, s1235, s1236, s1237, s1238, s1239, s1240, s1241, s1242, s1243, s1244, s1245, s1246, s1247, s1248, s1249, s1250]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut1102, cut1216, cut1145, cut1147, cut1099, cut1217, cut1101, cut1111, cut1106, cut1218, cut1108, cut1109, cut1219, cut1105, cut1220, cut1221, cut1222, cut1223, cut1224, cut1225, cut1226, cut1227, cut1228, cut1229, cut1230, cut1231, cut1232, cut1233, cut1234, cut1235, cut1236, cut1237, cut1238, cut1239, cut1240, cut1241, cut1242, cut1243, cut1244, cut1245, cut1246, cut1247, cut1248, cut1249, cut1250]
theorem cut1252 : optimized 6 s1252.1 s1252.2 = false := by
  decide +kernel
theorem cut1253 : optimized 6 s1253.1 s1253.2 = false := by
  decide +kernel
theorem cut1254 : optimized 6 s1254.1 s1254.2 = false := by
  decide +kernel
theorem cut1255 : optimized 6 s1255.1 s1255.2 = false := by
  decide +kernel
theorem cut1256 : optimized 6 s1256.1 s1256.2 = false := by
  decide +kernel
theorem cut1257 : optimized 6 s1257.1 s1257.2 = false := by
  decide +kernel
theorem cut1258 : optimized 6 s1258.1 s1258.2 = false := by
  decide +kernel
theorem cut1259 : optimized 6 s1259.1 s1259.2 = false := by
  decide +kernel
theorem cut1260 : optimized 6 s1260.1 s1260.2 = false := by
  decide +kernel
theorem cut1261 : optimized 6 s1261.1 s1261.2 = false := by
  decide +kernel
theorem cut1262 : optimized 6 s1262.1 s1262.2 = false := by
  decide +kernel
theorem cut1263 : optimized 6 s1263.1 s1263.2 = false := by
  decide +kernel
theorem cut1264 : optimized 6 s1264.1 s1264.2 = false := by
  decide +kernel
theorem cut1265 : optimized 6 s1265.1 s1265.2 = false := by
  decide +kernel
theorem cut1266 : optimized 6 s1266.1 s1266.2 = false := by
  decide +kernel
theorem cut1267 : optimized 6 s1267.1 s1267.2 = false := by
  decide +kernel
theorem cut1268 : optimized 6 s1268.1 s1268.2 = false := by
  decide +kernel
theorem cut1269 : optimized 6 s1269.1 s1269.2 = false := by
  decide +kernel
theorem cut1270 : optimized 6 s1270.1 s1270.2 = false := by
  decide +kernel
theorem cut1271 : optimized 6 s1271.1 s1271.2 = false := by
  decide +kernel
theorem cut1272 : optimized 6 s1272.1 s1272.2 = false := by
  decide +kernel
theorem cut1273 : optimized 6 s1273.1 s1273.2 = false := by
  decide +kernel
theorem cut1274 : optimized 6 s1274.1 s1274.2 = false := by
  decide +kernel
theorem cut1275 : optimized 6 s1275.1 s1275.2 = false := by
  decide +kernel
theorem cut1276 : optimized 6 s1276.1 s1276.2 = false := by
  decide +kernel
theorem cut1277 : optimized 6 s1277.1 s1277.2 = false := by
  decide +kernel
theorem cut1278 : optimized 6 s1278.1 s1278.2 = false := by
  decide +kernel
theorem cut1279 : optimized 6 s1279.1 s1279.2 = false := by
  decide +kernel
theorem cut1280 : optimized 6 s1280.1 s1280.2 = false := by
  decide +kernel
theorem cut1281 : optimized 6 s1281.1 s1281.2 = false := by
  decide +kernel
theorem cut1282 : optimized 6 s1282.1 s1282.2 = false := by
  decide +kernel
theorem cut1283 : optimized 6 s1283.1 s1283.2 = false := by
  decide +kernel
theorem cut1284 : optimized 6 s1284.1 s1284.2 = false := by
  decide +kernel
theorem cut1285 : optimized 6 s1285.1 s1285.2 = false := by
  decide +kernel
theorem cut1286 : optimized 6 s1286.1 s1286.2 = false := by
  decide +kernel
theorem cut1287 : optimized 6 s1287.1 s1287.2 = false := by
  decide +kernel
theorem cut1288 : optimized 6 s1288.1 s1288.2 = false := by
  decide +kernel
theorem cut1289 : optimized 6 s1289.1 s1289.2 = false := by
  decide +kernel
theorem cut1290 : optimized 6 s1290.1 s1290.2 = false := by
  decide +kernel
theorem cut1291 : optimized 6 s1291.1 s1291.2 = false := by
  decide +kernel
theorem cut1292 : optimized 6 s1292.1 s1292.2 = false := by
  decide +kernel
theorem cut1293 : optimized 6 s1293.1 s1293.2 = false := by
  decide +kernel
theorem cut1294 : optimized 6 s1294.1 s1294.2 = false := by
  decide +kernel
theorem cut1295 : optimized 6 s1295.1 s1295.2 = false := by
  decide +kernel
theorem cut1296 : optimized 6 s1296.1 s1296.2 = false := by
  decide +kernel
theorem cut1297 : optimized 6 s1297.1 s1297.2 = false := by
  decide +kernel
theorem cut1298 : optimized 6 s1298.1 s1298.2 = false := by
  decide +kernel
theorem cut1299 : optimized 6 s1299.1 s1299.2 = false := by
  decide +kernel
theorem cut1300 : optimized 6 s1300.1 s1300.2 = false := by
  decide +kernel
theorem cut1301 : optimized 6 s1301.1 s1301.2 = false := by
  decide +kernel
theorem cut1302 : optimized 6 s1302.1 s1302.2 = false := by
  decide +kernel
theorem cut1303 : optimized 6 s1303.1 s1303.2 = false := by
  decide +kernel
theorem cut1304 : optimized 6 s1304.1 s1304.2 = false := by
  decide +kernel
theorem cut1305 : optimized 6 s1305.1 s1305.2 = false := by
  decide +kernel
theorem cut1306 : optimized 6 s1306.1 s1306.2 = false := by
  decide +kernel
theorem cut1307 : optimized 6 s1307.1 s1307.2 = false := by
  decide +kernel
theorem cut1308 : optimized 6 s1308.1 s1308.2 = false := by
  decide +kernel
theorem cut1309 : optimized 6 s1309.1 s1309.2 = false := by
  decide +kernel
theorem cut1310 : optimized 6 s1310.1 s1310.2 = false := by
  decide +kernel
theorem cut1311 : optimized 6 s1311.1 s1311.2 = false := by
  decide +kernel
theorem cut1312 : optimized 6 s1312.1 s1312.2 = false := by
  decide +kernel
theorem cut1313 : optimized 6 s1313.1 s1313.2 = false := by
  decide +kernel
theorem cut1314 : optimized 6 s1314.1 s1314.2 = false := by
  decide +kernel
theorem cut1315 : optimized 6 s1315.1 s1315.2 = false := by
  decide +kernel
theorem cut1316 : optimized 6 s1316.1 s1316.2 = false := by
  decide +kernel
theorem cut1317 : optimized 6 s1317.1 s1317.2 = false := by
  decide +kernel
theorem cut1318 : optimized 6 s1318.1 s1318.2 = false := by
  decide +kernel
theorem cut1319 : optimized 6 s1319.1 s1319.2 = false := by
  decide +kernel
theorem cut1320 : optimized 6 s1320.1 s1320.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut1251 : optimized 7 s1251.1 s1251.2 = false := by
  apply reject_of_children (k := 6) (layer := [s1252, s1253, s1254, s1255, s1256, s1257, s1258, s1259, s1260, s1261, s1262, s1263, s1264, s1265, s1266, s1267, s1268, s1269, s1270, s1271, s1272, s1273, s1274, s1275, s1276, s1277, s1278, s1279, s1280, s1281, s1282, s1283, s1284, s1285, s1286, s1287, s1288, s1289, s1290, s1291, s1292, s1293, s1294, s1295, s1296, s1297, s1298, s1299, s1300, s1301, s1302, s1303, s1304, s1305, s1306, s1307, s1308, s1309, s1310, s1311, s1312, s1313, s1314, s1315, s1316, s1317, s1318, s1319, s1320]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut1252, cut1253, cut1254, cut1255, cut1256, cut1257, cut1258, cut1259, cut1260, cut1261, cut1262, cut1263, cut1264, cut1265, cut1266, cut1267, cut1268, cut1269, cut1270, cut1271, cut1272, cut1273, cut1274, cut1275, cut1276, cut1277, cut1278, cut1279, cut1280, cut1281, cut1282, cut1283, cut1284, cut1285, cut1286, cut1287, cut1288, cut1289, cut1290, cut1291, cut1292, cut1293, cut1294, cut1295, cut1296, cut1297, cut1298, cut1299, cut1300, cut1301, cut1302, cut1303, cut1304, cut1305, cut1306, cut1307, cut1308, cut1309, cut1310, cut1311, cut1312, cut1313, cut1314, cut1315, cut1316, cut1317, cut1318, cut1319, cut1320]
theorem cut1322 : optimized 6 s1322.1 s1322.2 = false := by
  decide +kernel
theorem cut1323 : optimized 6 s1323.1 s1323.2 = false := by
  decide +kernel
theorem cut1324 : optimized 6 s1324.1 s1324.2 = false := by
  decide +kernel
theorem cut1325 : optimized 6 s1325.1 s1325.2 = false := by
  decide +kernel
theorem cut1326 : optimized 6 s1326.1 s1326.2 = false := by
  decide +kernel
theorem cut1327 : optimized 6 s1327.1 s1327.2 = false := by
  decide +kernel
theorem cut1328 : optimized 6 s1328.1 s1328.2 = false := by
  decide +kernel
theorem cut1329 : optimized 6 s1329.1 s1329.2 = false := by
  decide +kernel
theorem cut1330 : optimized 6 s1330.1 s1330.2 = false := by
  decide +kernel
theorem cut1331 : optimized 6 s1331.1 s1331.2 = false := by
  decide +kernel
theorem cut1332 : optimized 6 s1332.1 s1332.2 = false := by
  decide +kernel
theorem cut1333 : optimized 6 s1333.1 s1333.2 = false := by
  decide +kernel
theorem cut1334 : optimized 6 s1334.1 s1334.2 = false := by
  decide +kernel
theorem cut1335 : optimized 6 s1335.1 s1335.2 = false := by
  decide +kernel
theorem cut1336 : optimized 6 s1336.1 s1336.2 = false := by
  decide +kernel
theorem cut1337 : optimized 6 s1337.1 s1337.2 = false := by
  decide +kernel
theorem cut1338 : optimized 6 s1338.1 s1338.2 = false := by
  decide +kernel
theorem cut1339 : optimized 6 s1339.1 s1339.2 = false := by
  decide +kernel
theorem cut1340 : optimized 6 s1340.1 s1340.2 = false := by
  decide +kernel
theorem cut1341 : optimized 6 s1341.1 s1341.2 = false := by
  decide +kernel
theorem cut1342 : optimized 6 s1342.1 s1342.2 = false := by
  decide +kernel
theorem cut1343 : optimized 6 s1343.1 s1343.2 = false := by
  decide +kernel
theorem cut1344 : optimized 6 s1344.1 s1344.2 = false := by
  decide +kernel
theorem cut1345 : optimized 6 s1345.1 s1345.2 = false := by
  decide +kernel
theorem cut1346 : optimized 6 s1346.1 s1346.2 = false := by
  decide +kernel
theorem cut1347 : optimized 6 s1347.1 s1347.2 = false := by
  decide +kernel
theorem cut1348 : optimized 6 s1348.1 s1348.2 = false := by
  decide +kernel
theorem cut1349 : optimized 6 s1349.1 s1349.2 = false := by
  decide +kernel
theorem cut1350 : optimized 6 s1350.1 s1350.2 = false := by
  decide +kernel
theorem cut1351 : optimized 6 s1351.1 s1351.2 = false := by
  decide +kernel
theorem cut1352 : optimized 6 s1352.1 s1352.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut1321 : optimized 7 s1321.1 s1321.2 = false := by
  apply reject_of_children (k := 6) (layer := [s1253, s1322, s1255, s1323, s1324, s1325, s1256, s1260, s1326, s1262, s1327, s1328, s1329, s1263, s1330, s1331, s1332, s1333, s1334, s1335, s1336, s1337, s1338, s1339, s1340, s1341, s1342, s1343, s1344, s1345, s1346, s1347, s1348, s1349, s1350, s1351, s1352]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut1253, cut1322, cut1255, cut1323, cut1324, cut1325, cut1256, cut1260, cut1326, cut1262, cut1327, cut1328, cut1329, cut1263, cut1330, cut1331, cut1332, cut1333, cut1334, cut1335, cut1336, cut1337, cut1338, cut1339, cut1340, cut1341, cut1342, cut1343, cut1344, cut1345, cut1346, cut1347, cut1348, cut1349, cut1350, cut1351, cut1352]
theorem cut1354 : optimized 6 s1354.1 s1354.2 = false := by
  decide +kernel
theorem cut1355 : optimized 6 s1355.1 s1355.2 = false := by
  decide +kernel
theorem cut1356 : optimized 6 s1356.1 s1356.2 = false := by
  decide +kernel
theorem cut1357 : optimized 6 s1357.1 s1357.2 = false := by
  decide +kernel
theorem cut1358 : optimized 6 s1358.1 s1358.2 = false := by
  decide +kernel
theorem cut1359 : optimized 6 s1359.1 s1359.2 = false := by
  decide +kernel
theorem cut1360 : optimized 6 s1360.1 s1360.2 = false := by
  decide +kernel
theorem cut1361 : optimized 6 s1361.1 s1361.2 = false := by
  decide +kernel
theorem cut1362 : optimized 6 s1362.1 s1362.2 = false := by
  decide +kernel
theorem cut1363 : optimized 6 s1363.1 s1363.2 = false := by
  decide +kernel
theorem cut1364 : optimized 6 s1364.1 s1364.2 = false := by
  decide +kernel
theorem cut1365 : optimized 6 s1365.1 s1365.2 = false := by
  decide +kernel
theorem cut1366 : optimized 6 s1366.1 s1366.2 = false := by
  decide +kernel
theorem cut1367 : optimized 6 s1367.1 s1367.2 = false := by
  decide +kernel
theorem cut1368 : optimized 6 s1368.1 s1368.2 = false := by
  decide +kernel
theorem cut1369 : optimized 6 s1369.1 s1369.2 = false := by
  decide +kernel
theorem cut1370 : optimized 6 s1370.1 s1370.2 = false := by
  decide +kernel
theorem cut1371 : optimized 6 s1371.1 s1371.2 = false := by
  decide +kernel
theorem cut1372 : optimized 6 s1372.1 s1372.2 = false := by
  decide +kernel
theorem cut1373 : optimized 6 s1373.1 s1373.2 = false := by
  decide +kernel
theorem cut1374 : optimized 6 s1374.1 s1374.2 = false := by
  decide +kernel
theorem cut1375 : optimized 6 s1375.1 s1375.2 = false := by
  decide +kernel
theorem cut1376 : optimized 6 s1376.1 s1376.2 = false := by
  decide +kernel
theorem cut1377 : optimized 6 s1377.1 s1377.2 = false := by
  decide +kernel
theorem cut1378 : optimized 6 s1378.1 s1378.2 = false := by
  decide +kernel
theorem cut1379 : optimized 6 s1379.1 s1379.2 = false := by
  decide +kernel
theorem cut1380 : optimized 6 s1380.1 s1380.2 = false := by
  decide +kernel
theorem cut1381 : optimized 6 s1381.1 s1381.2 = false := by
  decide +kernel
theorem cut1382 : optimized 6 s1382.1 s1382.2 = false := by
  decide +kernel
theorem cut1383 : optimized 6 s1383.1 s1383.2 = false := by
  decide +kernel
theorem cut1384 : optimized 6 s1384.1 s1384.2 = false := by
  decide +kernel
theorem cut1385 : optimized 6 s1385.1 s1385.2 = false := by
  decide +kernel
theorem cut1386 : optimized 6 s1386.1 s1386.2 = false := by
  decide +kernel
theorem cut1387 : optimized 6 s1387.1 s1387.2 = false := by
  decide +kernel
theorem cut1388 : optimized 6 s1388.1 s1388.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut1353 : optimized 7 s1353.1 s1353.2 = false := by
  apply reject_of_children (k := 6) (layer := [s1258, s1253, s1354, s1255, s1256, s1355, s1252, s1263, s1356, s1327, s1329, s1260, s1357, s1262, s1358, s1359, s1360, s1361, s1362, s1363, s1364, s1365, s1366, s1367, s1368, s1369, s1370, s1371, s1372, s1373, s1374, s1375, s1376, s1377, s1378, s1379, s1380, s1381, s1382, s1383, s1384, s1385, s1386, s1387, s1388]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut1258, cut1253, cut1354, cut1255, cut1256, cut1355, cut1252, cut1263, cut1356, cut1327, cut1329, cut1260, cut1357, cut1262, cut1358, cut1359, cut1360, cut1361, cut1362, cut1363, cut1364, cut1365, cut1366, cut1367, cut1368, cut1369, cut1370, cut1371, cut1372, cut1373, cut1374, cut1375, cut1376, cut1377, cut1378, cut1379, cut1380, cut1381, cut1382, cut1383, cut1384, cut1385, cut1386, cut1387, cut1388]
theorem cut1390 : optimized 6 s1390.1 s1390.2 = false := by
  decide +kernel
theorem cut1391 : optimized 6 s1391.1 s1391.2 = false := by
  decide +kernel
theorem cut1392 : optimized 6 s1392.1 s1392.2 = false := by
  decide +kernel
theorem cut1393 : optimized 6 s1393.1 s1393.2 = false := by
  decide +kernel
theorem cut1394 : optimized 6 s1394.1 s1394.2 = false := by
  decide +kernel
theorem cut1395 : optimized 6 s1395.1 s1395.2 = false := by
  decide +kernel
theorem cut1396 : optimized 6 s1396.1 s1396.2 = false := by
  decide +kernel
theorem cut1397 : optimized 6 s1397.1 s1397.2 = false := by
  decide +kernel
theorem cut1398 : optimized 6 s1398.1 s1398.2 = false := by
  decide +kernel
theorem cut1399 : optimized 6 s1399.1 s1399.2 = false := by
  decide +kernel
theorem cut1400 : optimized 6 s1400.1 s1400.2 = false := by
  decide +kernel
theorem cut1401 : optimized 6 s1401.1 s1401.2 = false := by
  decide +kernel
theorem cut1402 : optimized 6 s1402.1 s1402.2 = false := by
  decide +kernel
theorem cut1403 : optimized 6 s1403.1 s1403.2 = false := by
  decide +kernel
theorem cut1404 : optimized 6 s1404.1 s1404.2 = false := by
  decide +kernel
theorem cut1405 : optimized 6 s1405.1 s1405.2 = false := by
  decide +kernel
theorem cut1406 : optimized 6 s1406.1 s1406.2 = false := by
  decide +kernel
theorem cut1407 : optimized 6 s1407.1 s1407.2 = false := by
  decide +kernel
theorem cut1408 : optimized 6 s1408.1 s1408.2 = false := by
  decide +kernel
theorem cut1409 : optimized 6 s1409.1 s1409.2 = false := by
  decide +kernel
theorem cut1410 : optimized 6 s1410.1 s1410.2 = false := by
  decide +kernel
theorem cut1411 : optimized 6 s1411.1 s1411.2 = false := by
  decide +kernel
theorem cut1412 : optimized 6 s1412.1 s1412.2 = false := by
  decide +kernel
theorem cut1413 : optimized 6 s1413.1 s1413.2 = false := by
  decide +kernel
theorem cut1414 : optimized 6 s1414.1 s1414.2 = false := by
  decide +kernel
theorem cut1415 : optimized 6 s1415.1 s1415.2 = false := by
  decide +kernel
theorem cut1416 : optimized 6 s1416.1 s1416.2 = false := by
  decide +kernel
theorem cut1417 : optimized 6 s1417.1 s1417.2 = false := by
  decide +kernel
theorem cut1418 : optimized 6 s1418.1 s1418.2 = false := by
  decide +kernel
theorem cut1419 : optimized 6 s1419.1 s1419.2 = false := by
  decide +kernel
theorem cut1420 : optimized 6 s1420.1 s1420.2 = false := by
  decide +kernel
theorem cut1421 : optimized 6 s1421.1 s1421.2 = false := by
  decide +kernel
theorem cut1422 : optimized 6 s1422.1 s1422.2 = false := by
  decide +kernel
theorem cut1423 : optimized 6 s1423.1 s1423.2 = false := by
  decide +kernel
theorem cut1424 : optimized 6 s1424.1 s1424.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut1389 : optimized 7 s1389.1 s1389.2 = false := by
  apply reject_of_children (k := 6) (layer := [s1256, s1390, s1323, s1325, s1253, s1391, s1255, s1265, s1260, s1392, s1262, s1263, s1393, s1259, s1394, s1395, s1396, s1397, s1398, s1399, s1400, s1401, s1402, s1403, s1404, s1405, s1406, s1407, s1408, s1409, s1410, s1411, s1412, s1413, s1414, s1415, s1416, s1417, s1418, s1419, s1420, s1421, s1422, s1423, s1424]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut1256, cut1390, cut1323, cut1325, cut1253, cut1391, cut1255, cut1265, cut1260, cut1392, cut1262, cut1263, cut1393, cut1259, cut1394, cut1395, cut1396, cut1397, cut1398, cut1399, cut1400, cut1401, cut1402, cut1403, cut1404, cut1405, cut1406, cut1407, cut1408, cut1409, cut1410, cut1411, cut1412, cut1413, cut1414, cut1415, cut1416, cut1417, cut1418, cut1419, cut1420, cut1421, cut1422, cut1423, cut1424]
theorem cut1426 : optimized 6 s1426.1 s1426.2 = false := by
  decide +kernel
theorem cut1427 : optimized 6 s1427.1 s1427.2 = false := by
  decide +kernel
theorem cut1428 : optimized 6 s1428.1 s1428.2 = false := by
  decide +kernel
theorem cut1429 : optimized 6 s1429.1 s1429.2 = false := by
  decide +kernel
theorem cut1430 : optimized 6 s1430.1 s1430.2 = false := by
  decide +kernel
theorem cut1431 : optimized 6 s1431.1 s1431.2 = false := by
  decide +kernel
theorem cut1432 : optimized 6 s1432.1 s1432.2 = false := by
  decide +kernel
theorem cut1433 : optimized 6 s1433.1 s1433.2 = false := by
  decide +kernel
theorem cut1434 : optimized 6 s1434.1 s1434.2 = false := by
  decide +kernel
theorem cut1435 : optimized 6 s1435.1 s1435.2 = false := by
  decide +kernel
theorem cut1436 : optimized 6 s1436.1 s1436.2 = false := by
  decide +kernel
theorem cut1437 : optimized 6 s1437.1 s1437.2 = false := by
  decide +kernel
theorem cut1438 : optimized 6 s1438.1 s1438.2 = false := by
  decide +kernel
theorem cut1439 : optimized 6 s1439.1 s1439.2 = false := by
  decide +kernel
theorem cut1440 : optimized 6 s1440.1 s1440.2 = false := by
  decide +kernel
theorem cut1441 : optimized 6 s1441.1 s1441.2 = false := by
  decide +kernel
theorem cut1442 : optimized 6 s1442.1 s1442.2 = false := by
  decide +kernel
theorem cut1443 : optimized 6 s1443.1 s1443.2 = false := by
  decide +kernel
theorem cut1444 : optimized 6 s1444.1 s1444.2 = false := by
  decide +kernel
theorem cut1445 : optimized 6 s1445.1 s1445.2 = false := by
  decide +kernel
theorem cut1446 : optimized 6 s1446.1 s1446.2 = false := by
  decide +kernel
theorem cut1447 : optimized 6 s1447.1 s1447.2 = false := by
  decide +kernel
theorem cut1448 : optimized 6 s1448.1 s1448.2 = false := by
  decide +kernel
theorem cut1449 : optimized 6 s1449.1 s1449.2 = false := by
  decide +kernel
theorem cut1450 : optimized 6 s1450.1 s1450.2 = false := by
  decide +kernel
theorem cut1451 : optimized 6 s1451.1 s1451.2 = false := by
  decide +kernel
theorem cut1452 : optimized 6 s1452.1 s1452.2 = false := by
  decide +kernel
theorem cut1453 : optimized 6 s1453.1 s1453.2 = false := by
  decide +kernel
theorem cut1454 : optimized 6 s1454.1 s1454.2 = false := by
  decide +kernel
theorem cut1455 : optimized 6 s1455.1 s1455.2 = false := by
  decide +kernel
theorem cut1456 : optimized 6 s1456.1 s1456.2 = false := by
  decide +kernel
theorem cut1457 : optimized 6 s1457.1 s1457.2 = false := by
  decide +kernel
theorem cut1458 : optimized 6 s1458.1 s1458.2 = false := by
  decide +kernel
theorem cut1459 : optimized 6 s1459.1 s1459.2 = false := by
  decide +kernel
theorem cut1460 : optimized 6 s1460.1 s1460.2 = false := by
  decide +kernel
theorem cut1461 : optimized 6 s1461.1 s1461.2 = false := by
  decide +kernel
theorem cut1462 : optimized 6 s1462.1 s1462.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut1425 : optimized 7 s1425.1 s1425.2 = false := by
  apply reject_of_children (k := 6) (layer := [s1426, s1427, s1428, s1429, s1430, s1431, s1432, s1433, s1434, s1435, s1436, s1437, s1438, s1439, s1440, s1441, s1442, s1443, s1444, s1445, s1446, s1447, s1448, s1449, s1450, s1451, s1452, s1453, s1454, s1455, s1456, s1457, s1458, s1459, s1460, s1461, s1462]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut1426, cut1427, cut1428, cut1429, cut1430, cut1431, cut1432, cut1433, cut1434, cut1435, cut1436, cut1437, cut1438, cut1439, cut1440, cut1441, cut1442, cut1443, cut1444, cut1445, cut1446, cut1447, cut1448, cut1449, cut1450, cut1451, cut1452, cut1453, cut1454, cut1455, cut1456, cut1457, cut1458, cut1459, cut1460, cut1461, cut1462]
theorem cut1464 : optimized 6 s1464.1 s1464.2 = false := by
  decide +kernel
theorem cut1465 : optimized 6 s1465.1 s1465.2 = false := by
  decide +kernel
theorem cut1466 : optimized 6 s1466.1 s1466.2 = false := by
  decide +kernel
theorem cut1467 : optimized 6 s1467.1 s1467.2 = false := by
  decide +kernel
theorem cut1468 : optimized 6 s1468.1 s1468.2 = false := by
  decide +kernel
theorem cut1469 : optimized 6 s1469.1 s1469.2 = false := by
  decide +kernel
theorem cut1470 : optimized 6 s1470.1 s1470.2 = false := by
  decide +kernel
theorem cut1471 : optimized 6 s1471.1 s1471.2 = false := by
  decide +kernel
theorem cut1472 : optimized 6 s1472.1 s1472.2 = false := by
  decide +kernel
theorem cut1473 : optimized 6 s1473.1 s1473.2 = false := by
  decide +kernel
theorem cut1474 : optimized 6 s1474.1 s1474.2 = false := by
  decide +kernel
theorem cut1475 : optimized 6 s1475.1 s1475.2 = false := by
  decide +kernel
theorem cut1476 : optimized 6 s1476.1 s1476.2 = false := by
  decide +kernel
theorem cut1477 : optimized 6 s1477.1 s1477.2 = false := by
  decide +kernel
theorem cut1478 : optimized 6 s1478.1 s1478.2 = false := by
  decide +kernel
theorem cut1479 : optimized 6 s1479.1 s1479.2 = false := by
  decide +kernel
theorem cut1480 : optimized 6 s1480.1 s1480.2 = false := by
  decide +kernel
theorem cut1481 : optimized 6 s1481.1 s1481.2 = false := by
  decide +kernel
theorem cut1482 : optimized 6 s1482.1 s1482.2 = false := by
  decide +kernel
theorem cut1483 : optimized 6 s1483.1 s1483.2 = false := by
  decide +kernel
theorem cut1484 : optimized 6 s1484.1 s1484.2 = false := by
  decide +kernel
theorem cut1485 : optimized 6 s1485.1 s1485.2 = false := by
  decide +kernel
theorem cut1486 : optimized 6 s1486.1 s1486.2 = false := by
  decide +kernel
theorem cut1487 : optimized 6 s1487.1 s1487.2 = false := by
  decide +kernel
theorem cut1488 : optimized 6 s1488.1 s1488.2 = false := by
  decide +kernel
theorem cut1489 : optimized 6 s1489.1 s1489.2 = false := by
  decide +kernel
theorem cut1490 : optimized 6 s1490.1 s1490.2 = false := by
  decide +kernel
theorem cut1491 : optimized 6 s1491.1 s1491.2 = false := by
  decide +kernel
theorem cut1492 : optimized 6 s1492.1 s1492.2 = false := by
  decide +kernel
theorem cut1493 : optimized 6 s1493.1 s1493.2 = false := by
  decide +kernel
theorem cut1494 : optimized 6 s1494.1 s1494.2 = false := by
  decide +kernel
theorem cut1495 : optimized 6 s1495.1 s1495.2 = false := by
  decide +kernel
theorem cut1496 : optimized 6 s1496.1 s1496.2 = false := by
  decide +kernel
theorem cut1497 : optimized 6 s1497.1 s1497.2 = false := by
  decide +kernel
theorem cut1498 : optimized 6 s1498.1 s1498.2 = false := by
  decide +kernel
theorem cut1499 : optimized 6 s1499.1 s1499.2 = false := by
  decide +kernel
theorem cut1500 : optimized 6 s1500.1 s1500.2 = false := by
  decide +kernel
theorem cut1501 : optimized 6 s1501.1 s1501.2 = false := by
  decide +kernel
theorem cut1502 : optimized 6 s1502.1 s1502.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut1463 : optimized 7 s1463.1 s1463.2 = false := by
  apply reject_of_children (k := 6) (layer := [s1427, s1464, s1429, s1465, s1466, s1467, s1430, s1434, s1468, s1436, s1469, s1470, s1471, s1437, s1472, s1473, s1474, s1475, s1476, s1477, s1478, s1479, s1480, s1481, s1482, s1483, s1484, s1485, s1486, s1487, s1488, s1489, s1490, s1491, s1492, s1493, s1494, s1495, s1496, s1497, s1498, s1499, s1500, s1501, s1502]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut1427, cut1464, cut1429, cut1465, cut1466, cut1467, cut1430, cut1434, cut1468, cut1436, cut1469, cut1470, cut1471, cut1437, cut1472, cut1473, cut1474, cut1475, cut1476, cut1477, cut1478, cut1479, cut1480, cut1481, cut1482, cut1483, cut1484, cut1485, cut1486, cut1487, cut1488, cut1489, cut1490, cut1491, cut1492, cut1493, cut1494, cut1495, cut1496, cut1497, cut1498, cut1499, cut1500, cut1501, cut1502]
theorem cut1504 : optimized 6 s1504.1 s1504.2 = false := by
  decide +kernel
theorem cut1505 : optimized 6 s1505.1 s1505.2 = false := by
  decide +kernel
theorem cut1506 : optimized 6 s1506.1 s1506.2 = false := by
  decide +kernel
theorem cut1507 : optimized 6 s1507.1 s1507.2 = false := by
  decide +kernel
theorem cut1508 : optimized 6 s1508.1 s1508.2 = false := by
  decide +kernel
theorem cut1509 : optimized 6 s1509.1 s1509.2 = false := by
  decide +kernel
theorem cut1510 : optimized 6 s1510.1 s1510.2 = false := by
  decide +kernel
theorem cut1511 : optimized 6 s1511.1 s1511.2 = false := by
  decide +kernel
theorem cut1512 : optimized 6 s1512.1 s1512.2 = false := by
  decide +kernel
theorem cut1513 : optimized 6 s1513.1 s1513.2 = false := by
  decide +kernel
theorem cut1514 : optimized 6 s1514.1 s1514.2 = false := by
  decide +kernel
theorem cut1515 : optimized 6 s1515.1 s1515.2 = false := by
  decide +kernel
theorem cut1516 : optimized 6 s1516.1 s1516.2 = false := by
  decide +kernel
theorem cut1517 : optimized 6 s1517.1 s1517.2 = false := by
  decide +kernel
theorem cut1518 : optimized 6 s1518.1 s1518.2 = false := by
  decide +kernel
theorem cut1519 : optimized 6 s1519.1 s1519.2 = false := by
  decide +kernel
theorem cut1520 : optimized 6 s1520.1 s1520.2 = false := by
  decide +kernel
theorem cut1521 : optimized 6 s1521.1 s1521.2 = false := by
  decide +kernel
theorem cut1522 : optimized 6 s1522.1 s1522.2 = false := by
  decide +kernel
theorem cut1523 : optimized 6 s1523.1 s1523.2 = false := by
  decide +kernel
theorem cut1524 : optimized 6 s1524.1 s1524.2 = false := by
  decide +kernel
theorem cut1525 : optimized 6 s1525.1 s1525.2 = false := by
  decide +kernel
theorem cut1526 : optimized 6 s1526.1 s1526.2 = false := by
  decide +kernel
theorem cut1527 : optimized 6 s1527.1 s1527.2 = false := by
  decide +kernel
theorem cut1528 : optimized 6 s1528.1 s1528.2 = false := by
  decide +kernel
theorem cut1529 : optimized 6 s1529.1 s1529.2 = false := by
  decide +kernel
theorem cut1530 : optimized 6 s1530.1 s1530.2 = false := by
  decide +kernel
theorem cut1531 : optimized 6 s1531.1 s1531.2 = false := by
  decide +kernel
theorem cut1532 : optimized 6 s1532.1 s1532.2 = false := by
  decide +kernel
theorem cut1533 : optimized 6 s1533.1 s1533.2 = false := by
  decide +kernel
theorem cut1534 : optimized 6 s1534.1 s1534.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut1503 : optimized 7 s1503.1 s1503.2 = false := by
  apply reject_of_children (k := 6) (layer := [s1432, s1427, s1504, s1429, s1430, s1505, s1426, s1437, s1506, s1469, s1471, s1434, s1507, s1436, s1508, s1509, s1510, s1511, s1512, s1513, s1514, s1515, s1516, s1517, s1518, s1519, s1520, s1521, s1522, s1523, s1524, s1525, s1526, s1527, s1528, s1529, s1530, s1531, s1532, s1533, s1534]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut1432, cut1427, cut1504, cut1429, cut1430, cut1505, cut1426, cut1437, cut1506, cut1469, cut1471, cut1434, cut1507, cut1436, cut1508, cut1509, cut1510, cut1511, cut1512, cut1513, cut1514, cut1515, cut1516, cut1517, cut1518, cut1519, cut1520, cut1521, cut1522, cut1523, cut1524, cut1525, cut1526, cut1527, cut1528, cut1529, cut1530, cut1531, cut1532, cut1533, cut1534]
theorem cut1536 : optimized 6 s1536.1 s1536.2 = false := by
  decide +kernel
theorem cut1537 : optimized 6 s1537.1 s1537.2 = false := by
  decide +kernel
theorem cut1538 : optimized 6 s1538.1 s1538.2 = false := by
  decide +kernel
theorem cut1539 : optimized 6 s1539.1 s1539.2 = false := by
  decide +kernel
theorem cut1540 : optimized 6 s1540.1 s1540.2 = false := by
  decide +kernel
theorem cut1541 : optimized 6 s1541.1 s1541.2 = false := by
  decide +kernel
theorem cut1542 : optimized 6 s1542.1 s1542.2 = false := by
  decide +kernel
theorem cut1543 : optimized 6 s1543.1 s1543.2 = false := by
  decide +kernel
theorem cut1544 : optimized 6 s1544.1 s1544.2 = false := by
  decide +kernel
theorem cut1545 : optimized 6 s1545.1 s1545.2 = false := by
  decide +kernel
theorem cut1546 : optimized 6 s1546.1 s1546.2 = false := by
  decide +kernel
theorem cut1547 : optimized 6 s1547.1 s1547.2 = false := by
  decide +kernel
theorem cut1548 : optimized 6 s1548.1 s1548.2 = false := by
  decide +kernel
theorem cut1549 : optimized 6 s1549.1 s1549.2 = false := by
  decide +kernel
theorem cut1550 : optimized 6 s1550.1 s1550.2 = false := by
  decide +kernel
theorem cut1551 : optimized 6 s1551.1 s1551.2 = false := by
  decide +kernel
theorem cut1552 : optimized 6 s1552.1 s1552.2 = false := by
  decide +kernel
theorem cut1553 : optimized 6 s1553.1 s1553.2 = false := by
  decide +kernel
theorem cut1554 : optimized 6 s1554.1 s1554.2 = false := by
  decide +kernel
theorem cut1555 : optimized 6 s1555.1 s1555.2 = false := by
  decide +kernel
theorem cut1556 : optimized 6 s1556.1 s1556.2 = false := by
  decide +kernel
theorem cut1557 : optimized 6 s1557.1 s1557.2 = false := by
  decide +kernel
theorem cut1558 : optimized 6 s1558.1 s1558.2 = false := by
  decide +kernel
theorem cut1559 : optimized 6 s1559.1 s1559.2 = false := by
  decide +kernel
theorem cut1560 : optimized 6 s1560.1 s1560.2 = false := by
  decide +kernel
theorem cut1561 : optimized 6 s1561.1 s1561.2 = false := by
  decide +kernel
theorem cut1562 : optimized 6 s1562.1 s1562.2 = false := by
  decide +kernel
theorem cut1563 : optimized 6 s1563.1 s1563.2 = false := by
  decide +kernel
theorem cut1564 : optimized 6 s1564.1 s1564.2 = false := by
  decide +kernel
theorem cut1565 : optimized 6 s1565.1 s1565.2 = false := by
  decide +kernel
theorem cut1566 : optimized 6 s1566.1 s1566.2 = false := by
  decide +kernel
theorem cut1567 : optimized 6 s1567.1 s1567.2 = false := by
  decide +kernel
theorem cut1568 : optimized 6 s1568.1 s1568.2 = false := by
  decide +kernel
theorem cut1569 : optimized 6 s1569.1 s1569.2 = false := by
  decide +kernel
theorem cut1570 : optimized 6 s1570.1 s1570.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut1535 : optimized 7 s1535.1 s1535.2 = false := by
  apply reject_of_children (k := 6) (layer := [s1430, s1536, s1465, s1467, s1427, s1537, s1429, s1439, s1434, s1538, s1436, s1437, s1539, s1433, s1540, s1541, s1542, s1543, s1544, s1545, s1546, s1547, s1548, s1549, s1550, s1551, s1552, s1553, s1554, s1555, s1556, s1557, s1558, s1559, s1560, s1561, s1562, s1563, s1564, s1565, s1566, s1567, s1568, s1569, s1570]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut1430, cut1536, cut1465, cut1467, cut1427, cut1537, cut1429, cut1439, cut1434, cut1538, cut1436, cut1437, cut1539, cut1433, cut1540, cut1541, cut1542, cut1543, cut1544, cut1545, cut1546, cut1547, cut1548, cut1549, cut1550, cut1551, cut1552, cut1553, cut1554, cut1555, cut1556, cut1557, cut1558, cut1559, cut1560, cut1561, cut1562, cut1563, cut1564, cut1565, cut1566, cut1567, cut1568, cut1569, cut1570]
theorem cut1572 : optimized 6 s1572.1 s1572.2 = false := by
  decide +kernel
theorem cut1573 : optimized 6 s1573.1 s1573.2 = false := by
  decide +kernel
theorem cut1574 : optimized 6 s1574.1 s1574.2 = false := by
  decide +kernel
theorem cut1575 : optimized 6 s1575.1 s1575.2 = false := by
  decide +kernel
theorem cut1576 : optimized 6 s1576.1 s1576.2 = false := by
  decide +kernel
theorem cut1577 : optimized 6 s1577.1 s1577.2 = false := by
  decide +kernel
theorem cut1578 : optimized 6 s1578.1 s1578.2 = false := by
  decide +kernel
theorem cut1579 : optimized 6 s1579.1 s1579.2 = false := by
  decide +kernel
theorem cut1580 : optimized 6 s1580.1 s1580.2 = false := by
  decide +kernel
theorem cut1581 : optimized 6 s1581.1 s1581.2 = false := by
  decide +kernel
theorem cut1582 : optimized 6 s1582.1 s1582.2 = false := by
  decide +kernel
theorem cut1583 : optimized 6 s1583.1 s1583.2 = false := by
  decide +kernel
theorem cut1584 : optimized 6 s1584.1 s1584.2 = false := by
  decide +kernel
theorem cut1585 : optimized 6 s1585.1 s1585.2 = false := by
  decide +kernel
theorem cut1586 : optimized 6 s1586.1 s1586.2 = false := by
  decide +kernel
theorem cut1587 : optimized 6 s1587.1 s1587.2 = false := by
  decide +kernel
theorem cut1588 : optimized 6 s1588.1 s1588.2 = false := by
  decide +kernel
theorem cut1589 : optimized 6 s1589.1 s1589.2 = false := by
  decide +kernel
theorem cut1590 : optimized 6 s1590.1 s1590.2 = false := by
  decide +kernel
theorem cut1591 : optimized 6 s1591.1 s1591.2 = false := by
  decide +kernel
theorem cut1592 : optimized 6 s1592.1 s1592.2 = false := by
  decide +kernel
theorem cut1593 : optimized 6 s1593.1 s1593.2 = false := by
  decide +kernel
theorem cut1594 : optimized 6 s1594.1 s1594.2 = false := by
  decide +kernel
theorem cut1595 : optimized 6 s1595.1 s1595.2 = false := by
  decide +kernel
theorem cut1596 : optimized 6 s1596.1 s1596.2 = false := by
  decide +kernel
theorem cut1597 : optimized 6 s1597.1 s1597.2 = false := by
  decide +kernel
theorem cut1598 : optimized 6 s1598.1 s1598.2 = false := by
  decide +kernel
theorem cut1599 : optimized 6 s1599.1 s1599.2 = false := by
  decide +kernel
theorem cut1600 : optimized 6 s1600.1 s1600.2 = false := by
  decide +kernel
theorem cut1601 : optimized 6 s1601.1 s1601.2 = false := by
  decide +kernel
theorem cut1602 : optimized 6 s1602.1 s1602.2 = false := by
  decide +kernel
theorem cut1603 : optimized 6 s1603.1 s1603.2 = false := by
  decide +kernel
theorem cut1604 : optimized 6 s1604.1 s1604.2 = false := by
  decide +kernel
theorem cut1605 : optimized 6 s1605.1 s1605.2 = false := by
  decide +kernel
theorem cut1606 : optimized 6 s1606.1 s1606.2 = false := by
  decide +kernel
theorem cut1607 : optimized 6 s1607.1 s1607.2 = false := by
  decide +kernel
theorem cut1608 : optimized 6 s1608.1 s1608.2 = false := by
  decide +kernel
theorem cut1609 : optimized 6 s1609.1 s1609.2 = false := by
  decide +kernel
theorem cut1610 : optimized 6 s1610.1 s1610.2 = false := by
  decide +kernel
theorem cut1611 : optimized 6 s1611.1 s1611.2 = false := by
  decide +kernel
theorem cut1612 : optimized 6 s1612.1 s1612.2 = false := by
  decide +kernel
theorem cut1613 : optimized 6 s1613.1 s1613.2 = false := by
  decide +kernel
theorem cut1614 : optimized 6 s1614.1 s1614.2 = false := by
  decide +kernel
theorem cut1615 : optimized 6 s1615.1 s1615.2 = false := by
  decide +kernel
theorem cut1616 : optimized 6 s1616.1 s1616.2 = false := by
  decide +kernel
theorem cut1617 : optimized 6 s1617.1 s1617.2 = false := by
  decide +kernel
theorem cut1618 : optimized 6 s1618.1 s1618.2 = false := by
  decide +kernel
theorem cut1619 : optimized 6 s1619.1 s1619.2 = false := by
  decide +kernel
theorem cut1620 : optimized 6 s1620.1 s1620.2 = false := by
  decide +kernel
theorem cut1621 : optimized 6 s1621.1 s1621.2 = false := by
  decide +kernel
theorem cut1622 : optimized 6 s1622.1 s1622.2 = false := by
  decide +kernel
theorem cut1623 : optimized 6 s1623.1 s1623.2 = false := by
  decide +kernel
theorem cut1624 : optimized 6 s1624.1 s1624.2 = false := by
  decide +kernel
theorem cut1625 : optimized 6 s1625.1 s1625.2 = false := by
  decide +kernel
theorem cut1626 : optimized 6 s1626.1 s1626.2 = false := by
  decide +kernel
theorem cut1627 : optimized 6 s1627.1 s1627.2 = false := by
  decide +kernel
theorem cut1628 : optimized 6 s1628.1 s1628.2 = false := by
  decide +kernel
theorem cut1629 : optimized 6 s1629.1 s1629.2 = false := by
  decide +kernel
theorem cut1630 : optimized 6 s1630.1 s1630.2 = false := by
  decide +kernel
theorem cut1631 : optimized 6 s1631.1 s1631.2 = false := by
  decide +kernel
theorem cut1632 : optimized 6 s1632.1 s1632.2 = false := by
  decide +kernel
theorem cut1633 : optimized 6 s1633.1 s1633.2 = false := by
  decide +kernel
theorem cut1634 : optimized 6 s1634.1 s1634.2 = false := by
  decide +kernel
theorem cut1635 : optimized 6 s1635.1 s1635.2 = false := by
  decide +kernel
theorem cut1636 : optimized 6 s1636.1 s1636.2 = false := by
  decide +kernel
theorem cut1637 : optimized 6 s1637.1 s1637.2 = false := by
  decide +kernel
theorem cut1638 : optimized 6 s1638.1 s1638.2 = false := by
  decide +kernel
theorem cut1639 : optimized 6 s1639.1 s1639.2 = false := by
  decide +kernel
theorem cut1640 : optimized 6 s1640.1 s1640.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut1571 : optimized 7 s1571.1 s1571.2 = false := by
  apply reject_of_children (k := 6) (layer := [s1572, s1573, s1574, s1575, s1576, s1577, s1578, s1579, s1580, s1581, s1582, s1583, s1584, s1585, s1586, s1587, s1588, s1589, s1590, s1591, s1592, s1593, s1594, s1595, s1596, s1597, s1598, s1599, s1600, s1601, s1602, s1603, s1604, s1605, s1606, s1607, s1608, s1609, s1610, s1611, s1612, s1613, s1614, s1615, s1616, s1617, s1618, s1619, s1620, s1621, s1622, s1623, s1624, s1625, s1626, s1627, s1628, s1629, s1630, s1631, s1632, s1633, s1634, s1635, s1636, s1637, s1638, s1639, s1640]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut1572, cut1573, cut1574, cut1575, cut1576, cut1577, cut1578, cut1579, cut1580, cut1581, cut1582, cut1583, cut1584, cut1585, cut1586, cut1587, cut1588, cut1589, cut1590, cut1591, cut1592, cut1593, cut1594, cut1595, cut1596, cut1597, cut1598, cut1599, cut1600, cut1601, cut1602, cut1603, cut1604, cut1605, cut1606, cut1607, cut1608, cut1609, cut1610, cut1611, cut1612, cut1613, cut1614, cut1615, cut1616, cut1617, cut1618, cut1619, cut1620, cut1621, cut1622, cut1623, cut1624, cut1625, cut1626, cut1627, cut1628, cut1629, cut1630, cut1631, cut1632, cut1633, cut1634, cut1635, cut1636, cut1637, cut1638, cut1639, cut1640]
theorem cut1642 : optimized 6 s1642.1 s1642.2 = false := by
  decide +kernel
theorem cut1643 : optimized 6 s1643.1 s1643.2 = false := by
  decide +kernel
theorem cut1644 : optimized 6 s1644.1 s1644.2 = false := by
  decide +kernel
theorem cut1645 : optimized 6 s1645.1 s1645.2 = false := by
  decide +kernel
theorem cut1646 : optimized 6 s1646.1 s1646.2 = false := by
  decide +kernel
theorem cut1647 : optimized 6 s1647.1 s1647.2 = false := by
  decide +kernel
theorem cut1648 : optimized 6 s1648.1 s1648.2 = false := by
  decide +kernel
theorem cut1649 : optimized 6 s1649.1 s1649.2 = false := by
  decide +kernel
theorem cut1650 : optimized 6 s1650.1 s1650.2 = false := by
  decide +kernel
theorem cut1651 : optimized 6 s1651.1 s1651.2 = false := by
  decide +kernel
theorem cut1652 : optimized 6 s1652.1 s1652.2 = false := by
  decide +kernel
theorem cut1653 : optimized 6 s1653.1 s1653.2 = false := by
  decide +kernel
theorem cut1654 : optimized 6 s1654.1 s1654.2 = false := by
  decide +kernel
theorem cut1655 : optimized 6 s1655.1 s1655.2 = false := by
  decide +kernel
theorem cut1656 : optimized 6 s1656.1 s1656.2 = false := by
  decide +kernel
theorem cut1657 : optimized 6 s1657.1 s1657.2 = false := by
  decide +kernel
theorem cut1658 : optimized 6 s1658.1 s1658.2 = false := by
  decide +kernel
theorem cut1659 : optimized 6 s1659.1 s1659.2 = false := by
  decide +kernel
theorem cut1660 : optimized 6 s1660.1 s1660.2 = false := by
  decide +kernel
theorem cut1661 : optimized 6 s1661.1 s1661.2 = false := by
  decide +kernel
theorem cut1662 : optimized 6 s1662.1 s1662.2 = false := by
  decide +kernel
theorem cut1663 : optimized 6 s1663.1 s1663.2 = false := by
  decide +kernel
theorem cut1664 : optimized 6 s1664.1 s1664.2 = false := by
  decide +kernel
theorem cut1665 : optimized 6 s1665.1 s1665.2 = false := by
  decide +kernel
theorem cut1666 : optimized 6 s1666.1 s1666.2 = false := by
  decide +kernel
theorem cut1667 : optimized 6 s1667.1 s1667.2 = false := by
  decide +kernel
theorem cut1668 : optimized 6 s1668.1 s1668.2 = false := by
  decide +kernel
theorem cut1669 : optimized 6 s1669.1 s1669.2 = false := by
  decide +kernel
theorem cut1670 : optimized 6 s1670.1 s1670.2 = false := by
  decide +kernel
theorem cut1671 : optimized 6 s1671.1 s1671.2 = false := by
  decide +kernel
theorem cut1672 : optimized 6 s1672.1 s1672.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut1641 : optimized 7 s1641.1 s1641.2 = false := by
  apply reject_of_children (k := 6) (layer := [s1573, s1642, s1575, s1643, s1644, s1645, s1576, s1580, s1646, s1582, s1647, s1648, s1649, s1583, s1650, s1651, s1652, s1653, s1654, s1655, s1656, s1657, s1658, s1659, s1660, s1661, s1662, s1663, s1664, s1665, s1666, s1667, s1668, s1669, s1670, s1671, s1672]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut1573, cut1642, cut1575, cut1643, cut1644, cut1645, cut1576, cut1580, cut1646, cut1582, cut1647, cut1648, cut1649, cut1583, cut1650, cut1651, cut1652, cut1653, cut1654, cut1655, cut1656, cut1657, cut1658, cut1659, cut1660, cut1661, cut1662, cut1663, cut1664, cut1665, cut1666, cut1667, cut1668, cut1669, cut1670, cut1671, cut1672]
theorem cut1674 : optimized 6 s1674.1 s1674.2 = false := by
  decide +kernel
theorem cut1675 : optimized 6 s1675.1 s1675.2 = false := by
  decide +kernel
theorem cut1676 : optimized 6 s1676.1 s1676.2 = false := by
  decide +kernel
theorem cut1677 : optimized 6 s1677.1 s1677.2 = false := by
  decide +kernel
theorem cut1678 : optimized 6 s1678.1 s1678.2 = false := by
  decide +kernel
theorem cut1679 : optimized 6 s1679.1 s1679.2 = false := by
  decide +kernel
theorem cut1680 : optimized 6 s1680.1 s1680.2 = false := by
  decide +kernel
theorem cut1681 : optimized 6 s1681.1 s1681.2 = false := by
  decide +kernel
theorem cut1682 : optimized 6 s1682.1 s1682.2 = false := by
  decide +kernel
theorem cut1683 : optimized 6 s1683.1 s1683.2 = false := by
  decide +kernel
theorem cut1684 : optimized 6 s1684.1 s1684.2 = false := by
  decide +kernel
theorem cut1685 : optimized 6 s1685.1 s1685.2 = false := by
  decide +kernel
theorem cut1686 : optimized 6 s1686.1 s1686.2 = false := by
  decide +kernel
theorem cut1687 : optimized 6 s1687.1 s1687.2 = false := by
  decide +kernel
theorem cut1688 : optimized 6 s1688.1 s1688.2 = false := by
  decide +kernel
theorem cut1689 : optimized 6 s1689.1 s1689.2 = false := by
  decide +kernel
theorem cut1690 : optimized 6 s1690.1 s1690.2 = false := by
  decide +kernel
theorem cut1691 : optimized 6 s1691.1 s1691.2 = false := by
  decide +kernel
theorem cut1692 : optimized 6 s1692.1 s1692.2 = false := by
  decide +kernel
theorem cut1693 : optimized 6 s1693.1 s1693.2 = false := by
  decide +kernel
theorem cut1694 : optimized 6 s1694.1 s1694.2 = false := by
  decide +kernel
theorem cut1695 : optimized 6 s1695.1 s1695.2 = false := by
  decide +kernel
theorem cut1696 : optimized 6 s1696.1 s1696.2 = false := by
  decide +kernel
theorem cut1697 : optimized 6 s1697.1 s1697.2 = false := by
  decide +kernel
theorem cut1698 : optimized 6 s1698.1 s1698.2 = false := by
  decide +kernel
theorem cut1699 : optimized 6 s1699.1 s1699.2 = false := by
  decide +kernel
theorem cut1700 : optimized 6 s1700.1 s1700.2 = false := by
  decide +kernel
theorem cut1701 : optimized 6 s1701.1 s1701.2 = false := by
  decide +kernel
theorem cut1702 : optimized 6 s1702.1 s1702.2 = false := by
  decide +kernel
theorem cut1703 : optimized 6 s1703.1 s1703.2 = false := by
  decide +kernel
theorem cut1704 : optimized 6 s1704.1 s1704.2 = false := by
  decide +kernel
theorem cut1705 : optimized 6 s1705.1 s1705.2 = false := by
  decide +kernel
theorem cut1706 : optimized 6 s1706.1 s1706.2 = false := by
  decide +kernel
theorem cut1707 : optimized 6 s1707.1 s1707.2 = false := by
  decide +kernel
theorem cut1708 : optimized 6 s1708.1 s1708.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut1673 : optimized 7 s1673.1 s1673.2 = false := by
  apply reject_of_children (k := 6) (layer := [s1578, s1573, s1674, s1575, s1576, s1675, s1572, s1583, s1676, s1647, s1649, s1580, s1677, s1582, s1678, s1679, s1680, s1681, s1682, s1683, s1684, s1685, s1686, s1687, s1688, s1689, s1690, s1691, s1692, s1693, s1694, s1695, s1696, s1697, s1698, s1699, s1700, s1701, s1702, s1703, s1704, s1705, s1706, s1707, s1708]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut1578, cut1573, cut1674, cut1575, cut1576, cut1675, cut1572, cut1583, cut1676, cut1647, cut1649, cut1580, cut1677, cut1582, cut1678, cut1679, cut1680, cut1681, cut1682, cut1683, cut1684, cut1685, cut1686, cut1687, cut1688, cut1689, cut1690, cut1691, cut1692, cut1693, cut1694, cut1695, cut1696, cut1697, cut1698, cut1699, cut1700, cut1701, cut1702, cut1703, cut1704, cut1705, cut1706, cut1707, cut1708]
theorem cut1710 : optimized 6 s1710.1 s1710.2 = false := by
  decide +kernel
theorem cut1711 : optimized 6 s1711.1 s1711.2 = false := by
  decide +kernel
theorem cut1712 : optimized 6 s1712.1 s1712.2 = false := by
  decide +kernel
theorem cut1713 : optimized 6 s1713.1 s1713.2 = false := by
  decide +kernel
theorem cut1714 : optimized 6 s1714.1 s1714.2 = false := by
  decide +kernel
theorem cut1715 : optimized 6 s1715.1 s1715.2 = false := by
  decide +kernel
theorem cut1716 : optimized 6 s1716.1 s1716.2 = false := by
  decide +kernel
theorem cut1717 : optimized 6 s1717.1 s1717.2 = false := by
  decide +kernel
theorem cut1718 : optimized 6 s1718.1 s1718.2 = false := by
  decide +kernel
theorem cut1719 : optimized 6 s1719.1 s1719.2 = false := by
  decide +kernel
theorem cut1720 : optimized 6 s1720.1 s1720.2 = false := by
  decide +kernel
theorem cut1721 : optimized 6 s1721.1 s1721.2 = false := by
  decide +kernel
theorem cut1722 : optimized 6 s1722.1 s1722.2 = false := by
  decide +kernel
theorem cut1723 : optimized 6 s1723.1 s1723.2 = false := by
  decide +kernel
theorem cut1724 : optimized 6 s1724.1 s1724.2 = false := by
  decide +kernel
theorem cut1725 : optimized 6 s1725.1 s1725.2 = false := by
  decide +kernel
theorem cut1726 : optimized 6 s1726.1 s1726.2 = false := by
  decide +kernel
theorem cut1727 : optimized 6 s1727.1 s1727.2 = false := by
  decide +kernel
theorem cut1728 : optimized 6 s1728.1 s1728.2 = false := by
  decide +kernel
theorem cut1729 : optimized 6 s1729.1 s1729.2 = false := by
  decide +kernel
theorem cut1730 : optimized 6 s1730.1 s1730.2 = false := by
  decide +kernel
theorem cut1731 : optimized 6 s1731.1 s1731.2 = false := by
  decide +kernel
theorem cut1732 : optimized 6 s1732.1 s1732.2 = false := by
  decide +kernel
theorem cut1733 : optimized 6 s1733.1 s1733.2 = false := by
  decide +kernel
theorem cut1734 : optimized 6 s1734.1 s1734.2 = false := by
  decide +kernel
theorem cut1735 : optimized 6 s1735.1 s1735.2 = false := by
  decide +kernel
theorem cut1736 : optimized 6 s1736.1 s1736.2 = false := by
  decide +kernel
theorem cut1737 : optimized 6 s1737.1 s1737.2 = false := by
  decide +kernel
theorem cut1738 : optimized 6 s1738.1 s1738.2 = false := by
  decide +kernel
theorem cut1739 : optimized 6 s1739.1 s1739.2 = false := by
  decide +kernel
theorem cut1740 : optimized 6 s1740.1 s1740.2 = false := by
  decide +kernel
theorem cut1741 : optimized 6 s1741.1 s1741.2 = false := by
  decide +kernel
theorem cut1742 : optimized 6 s1742.1 s1742.2 = false := by
  decide +kernel
theorem cut1743 : optimized 6 s1743.1 s1743.2 = false := by
  decide +kernel
theorem cut1744 : optimized 6 s1744.1 s1744.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut1709 : optimized 7 s1709.1 s1709.2 = false := by
  apply reject_of_children (k := 6) (layer := [s1576, s1710, s1643, s1645, s1573, s1711, s1575, s1585, s1580, s1712, s1582, s1583, s1713, s1579, s1714, s1715, s1716, s1717, s1718, s1719, s1720, s1721, s1722, s1723, s1724, s1725, s1726, s1727, s1728, s1729, s1730, s1731, s1732, s1733, s1734, s1735, s1736, s1737, s1738, s1739, s1740, s1741, s1742, s1743, s1744]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut1576, cut1710, cut1643, cut1645, cut1573, cut1711, cut1575, cut1585, cut1580, cut1712, cut1582, cut1583, cut1713, cut1579, cut1714, cut1715, cut1716, cut1717, cut1718, cut1719, cut1720, cut1721, cut1722, cut1723, cut1724, cut1725, cut1726, cut1727, cut1728, cut1729, cut1730, cut1731, cut1732, cut1733, cut1734, cut1735, cut1736, cut1737, cut1738, cut1739, cut1740, cut1741, cut1742, cut1743, cut1744]
theorem cut1746 : optimized 6 s1746.1 s1746.2 = false := by
  decide +kernel
theorem cut1747 : optimized 6 s1747.1 s1747.2 = false := by
  decide +kernel
theorem cut1748 : optimized 6 s1748.1 s1748.2 = false := by
  decide +kernel
theorem cut1749 : optimized 6 s1749.1 s1749.2 = false := by
  decide +kernel
theorem cut1750 : optimized 6 s1750.1 s1750.2 = false := by
  decide +kernel
theorem cut1751 : optimized 6 s1751.1 s1751.2 = false := by
  decide +kernel
theorem cut1752 : optimized 6 s1752.1 s1752.2 = false := by
  decide +kernel
theorem cut1753 : optimized 6 s1753.1 s1753.2 = false := by
  decide +kernel
theorem cut1754 : optimized 6 s1754.1 s1754.2 = false := by
  decide +kernel
theorem cut1755 : optimized 6 s1755.1 s1755.2 = false := by
  decide +kernel
theorem cut1756 : optimized 6 s1756.1 s1756.2 = false := by
  decide +kernel
theorem cut1757 : optimized 6 s1757.1 s1757.2 = false := by
  decide +kernel
theorem cut1758 : optimized 6 s1758.1 s1758.2 = false := by
  decide +kernel
theorem cut1759 : optimized 6 s1759.1 s1759.2 = false := by
  decide +kernel
theorem cut1760 : optimized 6 s1760.1 s1760.2 = false := by
  decide +kernel
theorem cut1761 : optimized 6 s1761.1 s1761.2 = false := by
  decide +kernel
theorem cut1762 : optimized 6 s1762.1 s1762.2 = false := by
  decide +kernel
theorem cut1763 : optimized 6 s1763.1 s1763.2 = false := by
  decide +kernel
theorem cut1764 : optimized 6 s1764.1 s1764.2 = false := by
  decide +kernel
theorem cut1765 : optimized 6 s1765.1 s1765.2 = false := by
  decide +kernel
theorem cut1766 : optimized 6 s1766.1 s1766.2 = false := by
  decide +kernel
theorem cut1767 : optimized 6 s1767.1 s1767.2 = false := by
  decide +kernel
theorem cut1768 : optimized 6 s1768.1 s1768.2 = false := by
  decide +kernel
theorem cut1769 : optimized 6 s1769.1 s1769.2 = false := by
  decide +kernel
theorem cut1770 : optimized 6 s1770.1 s1770.2 = false := by
  decide +kernel
theorem cut1771 : optimized 6 s1771.1 s1771.2 = false := by
  decide +kernel
theorem cut1772 : optimized 6 s1772.1 s1772.2 = false := by
  decide +kernel
theorem cut1773 : optimized 6 s1773.1 s1773.2 = false := by
  decide +kernel
theorem cut1774 : optimized 6 s1774.1 s1774.2 = false := by
  decide +kernel
theorem cut1775 : optimized 6 s1775.1 s1775.2 = false := by
  decide +kernel
theorem cut1776 : optimized 6 s1776.1 s1776.2 = false := by
  decide +kernel
theorem cut1777 : optimized 6 s1777.1 s1777.2 = false := by
  decide +kernel
theorem cut1778 : optimized 6 s1778.1 s1778.2 = false := by
  decide +kernel
theorem cut1779 : optimized 6 s1779.1 s1779.2 = false := by
  decide +kernel
theorem cut1780 : optimized 6 s1780.1 s1780.2 = false := by
  decide +kernel
theorem cut1781 : optimized 6 s1781.1 s1781.2 = false := by
  decide +kernel
theorem cut1782 : optimized 6 s1782.1 s1782.2 = false := by
  decide +kernel
theorem cut1783 : optimized 6 s1783.1 s1783.2 = false := by
  decide +kernel
theorem cut1784 : optimized 6 s1784.1 s1784.2 = false := by
  decide +kernel
theorem cut1785 : optimized 6 s1785.1 s1785.2 = false := by
  decide +kernel
theorem cut1786 : optimized 6 s1786.1 s1786.2 = false := by
  decide +kernel
theorem cut1787 : optimized 6 s1787.1 s1787.2 = false := by
  decide +kernel
theorem cut1788 : optimized 6 s1788.1 s1788.2 = false := by
  decide +kernel
theorem cut1789 : optimized 6 s1789.1 s1789.2 = false := by
  decide +kernel
theorem cut1790 : optimized 6 s1790.1 s1790.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut1745 : optimized 7 s1745.1 s1745.2 = false := by
  apply reject_of_children (k := 6) (layer := [s1746, s1747, s1748, s1749, s1750, s1751, s1752, s1753, s1754, s1755, s1756, s1757, s1758, s1759, s1760, s1761, s1762, s1763, s1764, s1765, s1766, s1767, s1768, s1769, s1770, s1771, s1772, s1773, s1774, s1775, s1776, s1777, s1778, s1779, s1780, s1781, s1782, s1783, s1784, s1785, s1786, s1787, s1788, s1789, s1790]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut1746, cut1747, cut1748, cut1749, cut1750, cut1751, cut1752, cut1753, cut1754, cut1755, cut1756, cut1757, cut1758, cut1759, cut1760, cut1761, cut1762, cut1763, cut1764, cut1765, cut1766, cut1767, cut1768, cut1769, cut1770, cut1771, cut1772, cut1773, cut1774, cut1775, cut1776, cut1777, cut1778, cut1779, cut1780, cut1781, cut1782, cut1783, cut1784, cut1785, cut1786, cut1787, cut1788, cut1789, cut1790]
theorem cut1792 : optimized 6 s1792.1 s1792.2 = false := by
  decide +kernel
theorem cut1793 : optimized 6 s1793.1 s1793.2 = false := by
  decide +kernel
theorem cut1794 : optimized 6 s1794.1 s1794.2 = false := by
  decide +kernel
theorem cut1795 : optimized 6 s1795.1 s1795.2 = false := by
  decide +kernel
theorem cut1796 : optimized 6 s1796.1 s1796.2 = false := by
  decide +kernel
theorem cut1797 : optimized 6 s1797.1 s1797.2 = false := by
  decide +kernel
theorem cut1798 : optimized 6 s1798.1 s1798.2 = false := by
  decide +kernel
theorem cut1799 : optimized 6 s1799.1 s1799.2 = false := by
  decide +kernel
theorem cut1800 : optimized 6 s1800.1 s1800.2 = false := by
  decide +kernel
theorem cut1801 : optimized 6 s1801.1 s1801.2 = false := by
  decide +kernel
theorem cut1802 : optimized 6 s1802.1 s1802.2 = false := by
  decide +kernel
theorem cut1803 : optimized 6 s1803.1 s1803.2 = false := by
  decide +kernel
theorem cut1804 : optimized 6 s1804.1 s1804.2 = false := by
  decide +kernel
theorem cut1805 : optimized 6 s1805.1 s1805.2 = false := by
  decide +kernel
theorem cut1806 : optimized 6 s1806.1 s1806.2 = false := by
  decide +kernel
theorem cut1807 : optimized 6 s1807.1 s1807.2 = false := by
  decide +kernel
theorem cut1808 : optimized 6 s1808.1 s1808.2 = false := by
  decide +kernel
theorem cut1809 : optimized 6 s1809.1 s1809.2 = false := by
  decide +kernel
theorem cut1810 : optimized 6 s1810.1 s1810.2 = false := by
  decide +kernel
theorem cut1811 : optimized 6 s1811.1 s1811.2 = false := by
  decide +kernel
theorem cut1812 : optimized 6 s1812.1 s1812.2 = false := by
  decide +kernel
theorem cut1813 : optimized 6 s1813.1 s1813.2 = false := by
  decide +kernel
theorem cut1814 : optimized 6 s1814.1 s1814.2 = false := by
  decide +kernel
theorem cut1815 : optimized 6 s1815.1 s1815.2 = false := by
  decide +kernel
theorem cut1816 : optimized 6 s1816.1 s1816.2 = false := by
  decide +kernel
theorem cut1817 : optimized 6 s1817.1 s1817.2 = false := by
  decide +kernel
theorem cut1818 : optimized 6 s1818.1 s1818.2 = false := by
  decide +kernel
theorem cut1819 : optimized 6 s1819.1 s1819.2 = false := by
  decide +kernel
theorem cut1820 : optimized 6 s1820.1 s1820.2 = false := by
  decide +kernel
theorem cut1821 : optimized 6 s1821.1 s1821.2 = false := by
  decide +kernel
theorem cut1822 : optimized 6 s1822.1 s1822.2 = false := by
  decide +kernel
theorem cut1823 : optimized 6 s1823.1 s1823.2 = false := by
  decide +kernel
theorem cut1824 : optimized 6 s1824.1 s1824.2 = false := by
  decide +kernel
theorem cut1825 : optimized 6 s1825.1 s1825.2 = false := by
  decide +kernel
theorem cut1826 : optimized 6 s1826.1 s1826.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut1791 : optimized 7 s1791.1 s1791.2 = false := by
  apply reject_of_children (k := 6) (layer := [s1747, s1792, s1749, s1793, s1794, s1795, s1750, s1754, s1796, s1756, s1797, s1798, s1799, s1757, s1800, s1801, s1802, s1803, s1804, s1805, s1806, s1807, s1808, s1809, s1810, s1811, s1812, s1813, s1814, s1815, s1816, s1817, s1818, s1819, s1820, s1821, s1822, s1823, s1824, s1825, s1826]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut1747, cut1792, cut1749, cut1793, cut1794, cut1795, cut1750, cut1754, cut1796, cut1756, cut1797, cut1798, cut1799, cut1757, cut1800, cut1801, cut1802, cut1803, cut1804, cut1805, cut1806, cut1807, cut1808, cut1809, cut1810, cut1811, cut1812, cut1813, cut1814, cut1815, cut1816, cut1817, cut1818, cut1819, cut1820, cut1821, cut1822, cut1823, cut1824, cut1825, cut1826]
theorem cut1828 : optimized 6 s1828.1 s1828.2 = false := by
  decide +kernel
theorem cut1829 : optimized 6 s1829.1 s1829.2 = false := by
  decide +kernel
theorem cut1830 : optimized 6 s1830.1 s1830.2 = false := by
  decide +kernel
theorem cut1831 : optimized 6 s1831.1 s1831.2 = false := by
  decide +kernel
theorem cut1832 : optimized 6 s1832.1 s1832.2 = false := by
  decide +kernel
theorem cut1833 : optimized 6 s1833.1 s1833.2 = false := by
  decide +kernel
theorem cut1834 : optimized 6 s1834.1 s1834.2 = false := by
  decide +kernel
theorem cut1835 : optimized 6 s1835.1 s1835.2 = false := by
  decide +kernel
theorem cut1836 : optimized 6 s1836.1 s1836.2 = false := by
  decide +kernel
theorem cut1837 : optimized 6 s1837.1 s1837.2 = false := by
  decide +kernel
theorem cut1838 : optimized 6 s1838.1 s1838.2 = false := by
  decide +kernel
theorem cut1839 : optimized 6 s1839.1 s1839.2 = false := by
  decide +kernel
theorem cut1840 : optimized 6 s1840.1 s1840.2 = false := by
  decide +kernel
theorem cut1841 : optimized 6 s1841.1 s1841.2 = false := by
  decide +kernel
theorem cut1842 : optimized 6 s1842.1 s1842.2 = false := by
  decide +kernel
theorem cut1843 : optimized 6 s1843.1 s1843.2 = false := by
  decide +kernel
theorem cut1844 : optimized 6 s1844.1 s1844.2 = false := by
  decide +kernel
theorem cut1845 : optimized 6 s1845.1 s1845.2 = false := by
  decide +kernel
theorem cut1846 : optimized 6 s1846.1 s1846.2 = false := by
  decide +kernel
theorem cut1847 : optimized 6 s1847.1 s1847.2 = false := by
  decide +kernel
theorem cut1848 : optimized 6 s1848.1 s1848.2 = false := by
  decide +kernel
theorem cut1849 : optimized 6 s1849.1 s1849.2 = false := by
  decide +kernel
theorem cut1850 : optimized 6 s1850.1 s1850.2 = false := by
  decide +kernel
theorem cut1851 : optimized 6 s1851.1 s1851.2 = false := by
  decide +kernel
theorem cut1852 : optimized 6 s1852.1 s1852.2 = false := by
  decide +kernel
theorem cut1853 : optimized 6 s1853.1 s1853.2 = false := by
  decide +kernel
theorem cut1854 : optimized 6 s1854.1 s1854.2 = false := by
  decide +kernel
theorem cut1855 : optimized 6 s1855.1 s1855.2 = false := by
  decide +kernel
theorem cut1856 : optimized 6 s1856.1 s1856.2 = false := by
  decide +kernel
theorem cut1857 : optimized 6 s1857.1 s1857.2 = false := by
  decide +kernel
theorem cut1858 : optimized 6 s1858.1 s1858.2 = false := by
  decide +kernel
theorem cut1859 : optimized 6 s1859.1 s1859.2 = false := by
  decide +kernel
theorem cut1860 : optimized 6 s1860.1 s1860.2 = false := by
  decide +kernel
theorem cut1861 : optimized 6 s1861.1 s1861.2 = false := by
  decide +kernel
theorem cut1862 : optimized 6 s1862.1 s1862.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut1827 : optimized 7 s1827.1 s1827.2 = false := by
  apply reject_of_children (k := 6) (layer := [s1752, s1747, s1828, s1749, s1750, s1829, s1746, s1757, s1830, s1797, s1799, s1754, s1831, s1756, s1832, s1833, s1834, s1835, s1836, s1837, s1838, s1839, s1840, s1841, s1842, s1843, s1844, s1845, s1846, s1847, s1848, s1849, s1850, s1851, s1852, s1853, s1854, s1855, s1856, s1857, s1858, s1859, s1860, s1861, s1862]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut1752, cut1747, cut1828, cut1749, cut1750, cut1829, cut1746, cut1757, cut1830, cut1797, cut1799, cut1754, cut1831, cut1756, cut1832, cut1833, cut1834, cut1835, cut1836, cut1837, cut1838, cut1839, cut1840, cut1841, cut1842, cut1843, cut1844, cut1845, cut1846, cut1847, cut1848, cut1849, cut1850, cut1851, cut1852, cut1853, cut1854, cut1855, cut1856, cut1857, cut1858, cut1859, cut1860, cut1861, cut1862]
theorem cut1864 : optimized 6 s1864.1 s1864.2 = false := by
  decide +kernel
theorem cut1865 : optimized 6 s1865.1 s1865.2 = false := by
  decide +kernel
theorem cut1866 : optimized 6 s1866.1 s1866.2 = false := by
  decide +kernel
theorem cut1867 : optimized 6 s1867.1 s1867.2 = false := by
  decide +kernel
theorem cut1868 : optimized 6 s1868.1 s1868.2 = false := by
  decide +kernel
theorem cut1869 : optimized 6 s1869.1 s1869.2 = false := by
  decide +kernel
theorem cut1870 : optimized 6 s1870.1 s1870.2 = false := by
  decide +kernel
theorem cut1871 : optimized 6 s1871.1 s1871.2 = false := by
  decide +kernel
theorem cut1872 : optimized 6 s1872.1 s1872.2 = false := by
  decide +kernel
theorem cut1873 : optimized 6 s1873.1 s1873.2 = false := by
  decide +kernel
theorem cut1874 : optimized 6 s1874.1 s1874.2 = false := by
  decide +kernel
theorem cut1875 : optimized 6 s1875.1 s1875.2 = false := by
  decide +kernel
theorem cut1876 : optimized 6 s1876.1 s1876.2 = false := by
  decide +kernel
theorem cut1877 : optimized 6 s1877.1 s1877.2 = false := by
  decide +kernel
theorem cut1878 : optimized 6 s1878.1 s1878.2 = false := by
  decide +kernel
theorem cut1879 : optimized 6 s1879.1 s1879.2 = false := by
  decide +kernel
theorem cut1880 : optimized 6 s1880.1 s1880.2 = false := by
  decide +kernel
theorem cut1881 : optimized 6 s1881.1 s1881.2 = false := by
  decide +kernel
theorem cut1882 : optimized 6 s1882.1 s1882.2 = false := by
  decide +kernel
theorem cut1883 : optimized 6 s1883.1 s1883.2 = false := by
  decide +kernel
theorem cut1884 : optimized 6 s1884.1 s1884.2 = false := by
  decide +kernel
theorem cut1885 : optimized 6 s1885.1 s1885.2 = false := by
  decide +kernel
theorem cut1886 : optimized 6 s1886.1 s1886.2 = false := by
  decide +kernel
theorem cut1887 : optimized 6 s1887.1 s1887.2 = false := by
  decide +kernel
theorem cut1888 : optimized 6 s1888.1 s1888.2 = false := by
  decide +kernel
theorem cut1889 : optimized 6 s1889.1 s1889.2 = false := by
  decide +kernel
theorem cut1890 : optimized 6 s1890.1 s1890.2 = false := by
  decide +kernel
theorem cut1891 : optimized 6 s1891.1 s1891.2 = false := by
  decide +kernel
theorem cut1892 : optimized 6 s1892.1 s1892.2 = false := by
  decide +kernel
theorem cut1893 : optimized 6 s1893.1 s1893.2 = false := by
  decide +kernel
theorem cut1894 : optimized 6 s1894.1 s1894.2 = false := by
  decide +kernel
theorem cut1895 : optimized 6 s1895.1 s1895.2 = false := by
  decide +kernel
theorem cut1896 : optimized 6 s1896.1 s1896.2 = false := by
  decide +kernel
theorem cut1897 : optimized 6 s1897.1 s1897.2 = false := by
  decide +kernel
theorem cut1898 : optimized 6 s1898.1 s1898.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut1863 : optimized 7 s1863.1 s1863.2 = false := by
  apply reject_of_children (k := 6) (layer := [s1750, s1864, s1793, s1795, s1747, s1865, s1749, s1759, s1754, s1866, s1756, s1757, s1867, s1753, s1868, s1869, s1870, s1871, s1872, s1873, s1874, s1875, s1876, s1877, s1878, s1879, s1880, s1881, s1882, s1883, s1884, s1885, s1886, s1887, s1888, s1889, s1890, s1891, s1892, s1893, s1894, s1895, s1896, s1897, s1898]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut1750, cut1864, cut1793, cut1795, cut1747, cut1865, cut1749, cut1759, cut1754, cut1866, cut1756, cut1757, cut1867, cut1753, cut1868, cut1869, cut1870, cut1871, cut1872, cut1873, cut1874, cut1875, cut1876, cut1877, cut1878, cut1879, cut1880, cut1881, cut1882, cut1883, cut1884, cut1885, cut1886, cut1887, cut1888, cut1889, cut1890, cut1891, cut1892, cut1893, cut1894, cut1895, cut1896, cut1897, cut1898]
theorem cut1900 : optimized 6 s1900.1 s1900.2 = false := by
  decide +kernel
theorem cut1901 : optimized 6 s1901.1 s1901.2 = false := by
  decide +kernel
theorem cut1902 : optimized 6 s1902.1 s1902.2 = false := by
  decide +kernel
theorem cut1903 : optimized 6 s1903.1 s1903.2 = false := by
  decide +kernel
theorem cut1904 : optimized 6 s1904.1 s1904.2 = false := by
  decide +kernel
theorem cut1905 : optimized 6 s1905.1 s1905.2 = false := by
  decide +kernel
theorem cut1906 : optimized 6 s1906.1 s1906.2 = false := by
  decide +kernel
theorem cut1907 : optimized 6 s1907.1 s1907.2 = false := by
  decide +kernel
theorem cut1908 : optimized 6 s1908.1 s1908.2 = false := by
  decide +kernel
theorem cut1909 : optimized 6 s1909.1 s1909.2 = false := by
  decide +kernel
theorem cut1910 : optimized 6 s1910.1 s1910.2 = false := by
  decide +kernel
theorem cut1911 : optimized 6 s1911.1 s1911.2 = false := by
  decide +kernel
theorem cut1912 : optimized 6 s1912.1 s1912.2 = false := by
  decide +kernel
theorem cut1913 : optimized 6 s1913.1 s1913.2 = false := by
  decide +kernel
theorem cut1914 : optimized 6 s1914.1 s1914.2 = false := by
  decide +kernel
theorem cut1915 : optimized 6 s1915.1 s1915.2 = false := by
  decide +kernel
theorem cut1916 : optimized 6 s1916.1 s1916.2 = false := by
  decide +kernel
theorem cut1917 : optimized 6 s1917.1 s1917.2 = false := by
  decide +kernel
theorem cut1918 : optimized 6 s1918.1 s1918.2 = false := by
  decide +kernel
theorem cut1919 : optimized 6 s1919.1 s1919.2 = false := by
  decide +kernel
theorem cut1920 : optimized 6 s1920.1 s1920.2 = false := by
  decide +kernel
theorem cut1921 : optimized 6 s1921.1 s1921.2 = false := by
  decide +kernel
theorem cut1922 : optimized 6 s1922.1 s1922.2 = false := by
  decide +kernel
theorem cut1923 : optimized 6 s1923.1 s1923.2 = false := by
  decide +kernel
theorem cut1924 : optimized 6 s1924.1 s1924.2 = false := by
  decide +kernel
theorem cut1925 : optimized 6 s1925.1 s1925.2 = false := by
  decide +kernel
theorem cut1926 : optimized 6 s1926.1 s1926.2 = false := by
  decide +kernel
theorem cut1927 : optimized 6 s1927.1 s1927.2 = false := by
  decide +kernel
theorem cut1928 : optimized 6 s1928.1 s1928.2 = false := by
  decide +kernel
theorem cut1929 : optimized 6 s1929.1 s1929.2 = false := by
  decide +kernel
theorem cut1930 : optimized 6 s1930.1 s1930.2 = false := by
  decide +kernel
theorem cut1931 : optimized 6 s1931.1 s1931.2 = false := by
  decide +kernel
theorem cut1932 : optimized 6 s1932.1 s1932.2 = false := by
  decide +kernel
theorem cut1933 : optimized 6 s1933.1 s1933.2 = false := by
  decide +kernel
theorem cut1934 : optimized 6 s1934.1 s1934.2 = false := by
  decide +kernel
theorem cut1935 : optimized 6 s1935.1 s1935.2 = false := by
  decide +kernel
theorem cut1936 : optimized 6 s1936.1 s1936.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut1899 : optimized 7 s1899.1 s1899.2 = false := by
  apply reject_of_children (k := 6) (layer := [s1900, s1901, s1902, s1903, s1904, s1905, s1906, s1907, s1908, s1909, s1910, s1911, s1912, s1913, s1914, s1915, s1916, s1917, s1918, s1919, s1920, s1921, s1922, s1923, s1924, s1925, s1926, s1927, s1928, s1929, s1930, s1931, s1932, s1933, s1934, s1935, s1936]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut1900, cut1901, cut1902, cut1903, cut1904, cut1905, cut1906, cut1907, cut1908, cut1909, cut1910, cut1911, cut1912, cut1913, cut1914, cut1915, cut1916, cut1917, cut1918, cut1919, cut1920, cut1921, cut1922, cut1923, cut1924, cut1925, cut1926, cut1927, cut1928, cut1929, cut1930, cut1931, cut1932, cut1933, cut1934, cut1935, cut1936]
theorem cut1938 : optimized 6 s1938.1 s1938.2 = false := by
  decide +kernel
theorem cut1939 : optimized 6 s1939.1 s1939.2 = false := by
  decide +kernel
theorem cut1940 : optimized 6 s1940.1 s1940.2 = false := by
  decide +kernel
theorem cut1941 : optimized 6 s1941.1 s1941.2 = false := by
  decide +kernel
theorem cut1942 : optimized 6 s1942.1 s1942.2 = false := by
  decide +kernel
theorem cut1943 : optimized 6 s1943.1 s1943.2 = false := by
  decide +kernel
theorem cut1944 : optimized 6 s1944.1 s1944.2 = false := by
  decide +kernel
theorem cut1945 : optimized 6 s1945.1 s1945.2 = false := by
  decide +kernel
theorem cut1946 : optimized 6 s1946.1 s1946.2 = false := by
  decide +kernel
theorem cut1947 : optimized 6 s1947.1 s1947.2 = false := by
  decide +kernel
theorem cut1948 : optimized 6 s1948.1 s1948.2 = false := by
  decide +kernel
theorem cut1949 : optimized 6 s1949.1 s1949.2 = false := by
  decide +kernel
theorem cut1950 : optimized 6 s1950.1 s1950.2 = false := by
  decide +kernel
theorem cut1951 : optimized 6 s1951.1 s1951.2 = false := by
  decide +kernel
theorem cut1952 : optimized 6 s1952.1 s1952.2 = false := by
  decide +kernel
theorem cut1953 : optimized 6 s1953.1 s1953.2 = false := by
  decide +kernel
theorem cut1954 : optimized 6 s1954.1 s1954.2 = false := by
  decide +kernel
theorem cut1955 : optimized 6 s1955.1 s1955.2 = false := by
  decide +kernel
theorem cut1956 : optimized 6 s1956.1 s1956.2 = false := by
  decide +kernel
theorem cut1957 : optimized 6 s1957.1 s1957.2 = false := by
  decide +kernel
theorem cut1958 : optimized 6 s1958.1 s1958.2 = false := by
  decide +kernel
theorem cut1959 : optimized 6 s1959.1 s1959.2 = false := by
  decide +kernel
theorem cut1960 : optimized 6 s1960.1 s1960.2 = false := by
  decide +kernel
theorem cut1961 : optimized 6 s1961.1 s1961.2 = false := by
  decide +kernel
theorem cut1962 : optimized 6 s1962.1 s1962.2 = false := by
  decide +kernel
theorem cut1963 : optimized 6 s1963.1 s1963.2 = false := by
  decide +kernel
theorem cut1964 : optimized 6 s1964.1 s1964.2 = false := by
  decide +kernel
theorem cut1965 : optimized 6 s1965.1 s1965.2 = false := by
  decide +kernel
theorem cut1966 : optimized 6 s1966.1 s1966.2 = false := by
  decide +kernel
theorem cut1967 : optimized 6 s1967.1 s1967.2 = false := by
  decide +kernel
theorem cut1968 : optimized 6 s1968.1 s1968.2 = false := by
  decide +kernel
theorem cut1969 : optimized 6 s1969.1 s1969.2 = false := by
  decide +kernel
theorem cut1970 : optimized 6 s1970.1 s1970.2 = false := by
  decide +kernel
theorem cut1971 : optimized 6 s1971.1 s1971.2 = false := by
  decide +kernel
theorem cut1972 : optimized 6 s1972.1 s1972.2 = false := by
  decide +kernel
theorem cut1973 : optimized 6 s1973.1 s1973.2 = false := by
  decide +kernel
theorem cut1974 : optimized 6 s1974.1 s1974.2 = false := by
  decide +kernel
theorem cut1975 : optimized 6 s1975.1 s1975.2 = false := by
  decide +kernel
theorem cut1976 : optimized 6 s1976.1 s1976.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut1937 : optimized 7 s1937.1 s1937.2 = false := by
  apply reject_of_children (k := 6) (layer := [s1901, s1938, s1903, s1939, s1940, s1941, s1904, s1908, s1942, s1910, s1943, s1944, s1945, s1911, s1946, s1947, s1948, s1949, s1950, s1951, s1952, s1953, s1954, s1955, s1956, s1957, s1958, s1959, s1960, s1961, s1962, s1963, s1964, s1965, s1966, s1967, s1968, s1969, s1970, s1971, s1972, s1973, s1974, s1975, s1976]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut1901, cut1938, cut1903, cut1939, cut1940, cut1941, cut1904, cut1908, cut1942, cut1910, cut1943, cut1944, cut1945, cut1911, cut1946, cut1947, cut1948, cut1949, cut1950, cut1951, cut1952, cut1953, cut1954, cut1955, cut1956, cut1957, cut1958, cut1959, cut1960, cut1961, cut1962, cut1963, cut1964, cut1965, cut1966, cut1967, cut1968, cut1969, cut1970, cut1971, cut1972, cut1973, cut1974, cut1975, cut1976]
theorem cut1978 : optimized 6 s1978.1 s1978.2 = false := by
  decide +kernel
theorem cut1979 : optimized 6 s1979.1 s1979.2 = false := by
  decide +kernel
theorem cut1980 : optimized 6 s1980.1 s1980.2 = false := by
  decide +kernel
theorem cut1981 : optimized 6 s1981.1 s1981.2 = false := by
  decide +kernel
theorem cut1982 : optimized 6 s1982.1 s1982.2 = false := by
  decide +kernel
theorem cut1983 : optimized 6 s1983.1 s1983.2 = false := by
  decide +kernel
theorem cut1984 : optimized 6 s1984.1 s1984.2 = false := by
  decide +kernel
theorem cut1985 : optimized 6 s1985.1 s1985.2 = false := by
  decide +kernel
theorem cut1986 : optimized 6 s1986.1 s1986.2 = false := by
  decide +kernel
theorem cut1987 : optimized 6 s1987.1 s1987.2 = false := by
  decide +kernel
theorem cut1988 : optimized 6 s1988.1 s1988.2 = false := by
  decide +kernel
theorem cut1989 : optimized 6 s1989.1 s1989.2 = false := by
  decide +kernel
theorem cut1990 : optimized 6 s1990.1 s1990.2 = false := by
  decide +kernel
theorem cut1991 : optimized 6 s1991.1 s1991.2 = false := by
  decide +kernel
theorem cut1992 : optimized 6 s1992.1 s1992.2 = false := by
  decide +kernel
theorem cut1993 : optimized 6 s1993.1 s1993.2 = false := by
  decide +kernel
theorem cut1994 : optimized 6 s1994.1 s1994.2 = false := by
  decide +kernel
theorem cut1995 : optimized 6 s1995.1 s1995.2 = false := by
  decide +kernel
theorem cut1996 : optimized 6 s1996.1 s1996.2 = false := by
  decide +kernel
theorem cut1997 : optimized 6 s1997.1 s1997.2 = false := by
  decide +kernel
theorem cut1998 : optimized 6 s1998.1 s1998.2 = false := by
  decide +kernel
theorem cut1999 : optimized 6 s1999.1 s1999.2 = false := by
  decide +kernel
theorem cut2000 : optimized 6 s2000.1 s2000.2 = false := by
  decide +kernel
theorem cut2001 : optimized 6 s2001.1 s2001.2 = false := by
  decide +kernel
theorem cut2002 : optimized 6 s2002.1 s2002.2 = false := by
  decide +kernel
theorem cut2003 : optimized 6 s2003.1 s2003.2 = false := by
  decide +kernel
theorem cut2004 : optimized 6 s2004.1 s2004.2 = false := by
  decide +kernel
theorem cut2005 : optimized 6 s2005.1 s2005.2 = false := by
  decide +kernel
theorem cut2006 : optimized 6 s2006.1 s2006.2 = false := by
  decide +kernel
theorem cut2007 : optimized 6 s2007.1 s2007.2 = false := by
  decide +kernel
theorem cut2008 : optimized 6 s2008.1 s2008.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut1977 : optimized 7 s1977.1 s1977.2 = false := by
  apply reject_of_children (k := 6) (layer := [s1906, s1901, s1978, s1903, s1904, s1979, s1900, s1911, s1980, s1943, s1945, s1908, s1981, s1910, s1982, s1983, s1984, s1985, s1986, s1987, s1988, s1989, s1990, s1991, s1992, s1993, s1994, s1995, s1996, s1997, s1998, s1999, s2000, s2001, s2002, s2003, s2004, s2005, s2006, s2007, s2008]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut1906, cut1901, cut1978, cut1903, cut1904, cut1979, cut1900, cut1911, cut1980, cut1943, cut1945, cut1908, cut1981, cut1910, cut1982, cut1983, cut1984, cut1985, cut1986, cut1987, cut1988, cut1989, cut1990, cut1991, cut1992, cut1993, cut1994, cut1995, cut1996, cut1997, cut1998, cut1999, cut2000, cut2001, cut2002, cut2003, cut2004, cut2005, cut2006, cut2007, cut2008]
theorem cut2010 : optimized 6 s2010.1 s2010.2 = false := by
  decide +kernel
theorem cut2011 : optimized 6 s2011.1 s2011.2 = false := by
  decide +kernel
theorem cut2012 : optimized 6 s2012.1 s2012.2 = false := by
  decide +kernel
theorem cut2013 : optimized 6 s2013.1 s2013.2 = false := by
  decide +kernel
theorem cut2014 : optimized 6 s2014.1 s2014.2 = false := by
  decide +kernel
theorem cut2015 : optimized 6 s2015.1 s2015.2 = false := by
  decide +kernel
theorem cut2016 : optimized 6 s2016.1 s2016.2 = false := by
  decide +kernel
theorem cut2017 : optimized 6 s2017.1 s2017.2 = false := by
  decide +kernel
theorem cut2018 : optimized 6 s2018.1 s2018.2 = false := by
  decide +kernel
theorem cut2019 : optimized 6 s2019.1 s2019.2 = false := by
  decide +kernel
theorem cut2020 : optimized 6 s2020.1 s2020.2 = false := by
  decide +kernel
theorem cut2021 : optimized 6 s2021.1 s2021.2 = false := by
  decide +kernel
theorem cut2022 : optimized 6 s2022.1 s2022.2 = false := by
  decide +kernel
theorem cut2023 : optimized 6 s2023.1 s2023.2 = false := by
  decide +kernel
theorem cut2024 : optimized 6 s2024.1 s2024.2 = false := by
  decide +kernel
theorem cut2025 : optimized 6 s2025.1 s2025.2 = false := by
  decide +kernel
theorem cut2026 : optimized 6 s2026.1 s2026.2 = false := by
  decide +kernel
theorem cut2027 : optimized 6 s2027.1 s2027.2 = false := by
  decide +kernel
theorem cut2028 : optimized 6 s2028.1 s2028.2 = false := by
  decide +kernel
theorem cut2029 : optimized 6 s2029.1 s2029.2 = false := by
  decide +kernel
theorem cut2030 : optimized 6 s2030.1 s2030.2 = false := by
  decide +kernel
theorem cut2031 : optimized 6 s2031.1 s2031.2 = false := by
  decide +kernel
theorem cut2032 : optimized 6 s2032.1 s2032.2 = false := by
  decide +kernel
theorem cut2033 : optimized 6 s2033.1 s2033.2 = false := by
  decide +kernel
theorem cut2034 : optimized 6 s2034.1 s2034.2 = false := by
  decide +kernel
theorem cut2035 : optimized 6 s2035.1 s2035.2 = false := by
  decide +kernel
theorem cut2036 : optimized 6 s2036.1 s2036.2 = false := by
  decide +kernel
theorem cut2037 : optimized 6 s2037.1 s2037.2 = false := by
  decide +kernel
theorem cut2038 : optimized 6 s2038.1 s2038.2 = false := by
  decide +kernel
theorem cut2039 : optimized 6 s2039.1 s2039.2 = false := by
  decide +kernel
theorem cut2040 : optimized 6 s2040.1 s2040.2 = false := by
  decide +kernel
theorem cut2041 : optimized 6 s2041.1 s2041.2 = false := by
  decide +kernel
theorem cut2042 : optimized 6 s2042.1 s2042.2 = false := by
  decide +kernel
theorem cut2043 : optimized 6 s2043.1 s2043.2 = false := by
  decide +kernel
theorem cut2044 : optimized 6 s2044.1 s2044.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut2009 : optimized 7 s2009.1 s2009.2 = false := by
  apply reject_of_children (k := 6) (layer := [s1904, s2010, s1939, s1941, s1901, s2011, s1903, s1913, s1908, s2012, s1910, s1911, s2013, s1907, s2014, s2015, s2016, s2017, s2018, s2019, s2020, s2021, s2022, s2023, s2024, s2025, s2026, s2027, s2028, s2029, s2030, s2031, s2032, s2033, s2034, s2035, s2036, s2037, s2038, s2039, s2040, s2041, s2042, s2043, s2044]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut1904, cut2010, cut1939, cut1941, cut1901, cut2011, cut1903, cut1913, cut1908, cut2012, cut1910, cut1911, cut2013, cut1907, cut2014, cut2015, cut2016, cut2017, cut2018, cut2019, cut2020, cut2021, cut2022, cut2023, cut2024, cut2025, cut2026, cut2027, cut2028, cut2029, cut2030, cut2031, cut2032, cut2033, cut2034, cut2035, cut2036, cut2037, cut2038, cut2039, cut2040, cut2041, cut2042, cut2043, cut2044]
theorem cut2046 : optimized 6 s2046.1 s2046.2 = false := by
  decide +kernel
theorem cut2047 : optimized 6 s2047.1 s2047.2 = false := by
  decide +kernel
theorem cut2048 : optimized 6 s2048.1 s2048.2 = false := by
  decide +kernel
theorem cut2049 : optimized 6 s2049.1 s2049.2 = false := by
  decide +kernel
theorem cut2050 : optimized 6 s2050.1 s2050.2 = false := by
  decide +kernel
theorem cut2051 : optimized 6 s2051.1 s2051.2 = false := by
  decide +kernel
theorem cut2052 : optimized 6 s2052.1 s2052.2 = false := by
  decide +kernel
theorem cut2053 : optimized 6 s2053.1 s2053.2 = false := by
  decide +kernel
theorem cut2054 : optimized 6 s2054.1 s2054.2 = false := by
  decide +kernel
theorem cut2055 : optimized 6 s2055.1 s2055.2 = false := by
  decide +kernel
theorem cut2056 : optimized 6 s2056.1 s2056.2 = false := by
  decide +kernel
theorem cut2057 : optimized 6 s2057.1 s2057.2 = false := by
  decide +kernel
theorem cut2058 : optimized 6 s2058.1 s2058.2 = false := by
  decide +kernel
theorem cut2059 : optimized 6 s2059.1 s2059.2 = false := by
  decide +kernel
theorem cut2060 : optimized 6 s2060.1 s2060.2 = false := by
  decide +kernel
theorem cut2061 : optimized 6 s2061.1 s2061.2 = false := by
  decide +kernel
theorem cut2062 : optimized 6 s2062.1 s2062.2 = false := by
  decide +kernel
theorem cut2063 : optimized 6 s2063.1 s2063.2 = false := by
  decide +kernel
theorem cut2064 : optimized 6 s2064.1 s2064.2 = false := by
  decide +kernel
theorem cut2065 : optimized 6 s2065.1 s2065.2 = false := by
  decide +kernel
theorem cut2066 : optimized 6 s2066.1 s2066.2 = false := by
  decide +kernel
theorem cut2067 : optimized 6 s2067.1 s2067.2 = false := by
  decide +kernel
theorem cut2068 : optimized 6 s2068.1 s2068.2 = false := by
  decide +kernel
theorem cut2069 : optimized 6 s2069.1 s2069.2 = false := by
  decide +kernel
theorem cut2070 : optimized 6 s2070.1 s2070.2 = false := by
  decide +kernel
theorem cut2071 : optimized 6 s2071.1 s2071.2 = false := by
  decide +kernel
theorem cut2072 : optimized 6 s2072.1 s2072.2 = false := by
  decide +kernel
theorem cut2073 : optimized 6 s2073.1 s2073.2 = false := by
  decide +kernel
theorem cut2074 : optimized 6 s2074.1 s2074.2 = false := by
  decide +kernel
theorem cut2075 : optimized 6 s2075.1 s2075.2 = false := by
  decide +kernel
theorem cut2076 : optimized 6 s2076.1 s2076.2 = false := by
  decide +kernel
theorem cut2077 : optimized 6 s2077.1 s2077.2 = false := by
  decide +kernel
theorem cut2078 : optimized 6 s2078.1 s2078.2 = false := by
  decide +kernel
theorem cut2079 : optimized 6 s2079.1 s2079.2 = false := by
  decide +kernel
theorem cut2080 : optimized 6 s2080.1 s2080.2 = false := by
  decide +kernel
theorem cut2081 : optimized 6 s2081.1 s2081.2 = false := by
  decide +kernel
theorem cut2082 : optimized 6 s2082.1 s2082.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut2045 : optimized 7 s2045.1 s2045.2 = false := by
  apply reject_of_children (k := 6) (layer := [s2046, s2047, s2048, s2049, s2050, s2051, s2052, s2053, s2054, s2055, s2056, s2057, s2058, s2059, s2060, s2061, s2062, s2063, s2064, s2065, s2066, s2067, s2068, s2069, s2070, s2071, s2072, s2073, s2074, s2075, s2076, s2077, s2078, s2079, s2080, s2081, s2082]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut2046, cut2047, cut2048, cut2049, cut2050, cut2051, cut2052, cut2053, cut2054, cut2055, cut2056, cut2057, cut2058, cut2059, cut2060, cut2061, cut2062, cut2063, cut2064, cut2065, cut2066, cut2067, cut2068, cut2069, cut2070, cut2071, cut2072, cut2073, cut2074, cut2075, cut2076, cut2077, cut2078, cut2079, cut2080, cut2081, cut2082]
theorem cut2084 : optimized 6 s2084.1 s2084.2 = false := by
  decide +kernel
theorem cut2085 : optimized 6 s2085.1 s2085.2 = false := by
  decide +kernel
theorem cut2086 : optimized 6 s2086.1 s2086.2 = false := by
  decide +kernel
theorem cut2087 : optimized 6 s2087.1 s2087.2 = false := by
  decide +kernel
theorem cut2088 : optimized 6 s2088.1 s2088.2 = false := by
  decide +kernel
theorem cut2089 : optimized 6 s2089.1 s2089.2 = false := by
  decide +kernel
theorem cut2090 : optimized 6 s2090.1 s2090.2 = false := by
  decide +kernel
theorem cut2091 : optimized 6 s2091.1 s2091.2 = false := by
  decide +kernel
theorem cut2092 : optimized 6 s2092.1 s2092.2 = false := by
  decide +kernel
theorem cut2093 : optimized 6 s2093.1 s2093.2 = false := by
  decide +kernel
theorem cut2094 : optimized 6 s2094.1 s2094.2 = false := by
  decide +kernel
theorem cut2095 : optimized 6 s2095.1 s2095.2 = false := by
  decide +kernel
theorem cut2096 : optimized 6 s2096.1 s2096.2 = false := by
  decide +kernel
theorem cut2097 : optimized 6 s2097.1 s2097.2 = false := by
  decide +kernel
theorem cut2098 : optimized 6 s2098.1 s2098.2 = false := by
  decide +kernel
theorem cut2099 : optimized 6 s2099.1 s2099.2 = false := by
  decide +kernel
theorem cut2100 : optimized 6 s2100.1 s2100.2 = false := by
  decide +kernel
theorem cut2101 : optimized 6 s2101.1 s2101.2 = false := by
  decide +kernel
theorem cut2102 : optimized 6 s2102.1 s2102.2 = false := by
  decide +kernel
theorem cut2103 : optimized 6 s2103.1 s2103.2 = false := by
  decide +kernel
theorem cut2104 : optimized 6 s2104.1 s2104.2 = false := by
  decide +kernel
theorem cut2105 : optimized 6 s2105.1 s2105.2 = false := by
  decide +kernel
theorem cut2106 : optimized 6 s2106.1 s2106.2 = false := by
  decide +kernel
theorem cut2107 : optimized 6 s2107.1 s2107.2 = false := by
  decide +kernel
theorem cut2108 : optimized 6 s2108.1 s2108.2 = false := by
  decide +kernel
theorem cut2109 : optimized 6 s2109.1 s2109.2 = false := by
  decide +kernel
theorem cut2110 : optimized 6 s2110.1 s2110.2 = false := by
  decide +kernel
theorem cut2111 : optimized 6 s2111.1 s2111.2 = false := by
  decide +kernel
theorem cut2112 : optimized 6 s2112.1 s2112.2 = false := by
  decide +kernel
theorem cut2113 : optimized 6 s2113.1 s2113.2 = false := by
  decide +kernel
theorem cut2114 : optimized 6 s2114.1 s2114.2 = false := by
  decide +kernel
theorem cut2115 : optimized 6 s2115.1 s2115.2 = false := by
  decide +kernel
theorem cut2116 : optimized 6 s2116.1 s2116.2 = false := by
  decide +kernel
theorem cut2117 : optimized 6 s2117.1 s2117.2 = false := by
  decide +kernel
theorem cut2118 : optimized 6 s2118.1 s2118.2 = false := by
  decide +kernel
theorem cut2119 : optimized 6 s2119.1 s2119.2 = false := by
  decide +kernel
theorem cut2120 : optimized 6 s2120.1 s2120.2 = false := by
  decide +kernel
theorem cut2121 : optimized 6 s2121.1 s2121.2 = false := by
  decide +kernel
theorem cut2122 : optimized 6 s2122.1 s2122.2 = false := by
  decide +kernel
theorem cut2123 : optimized 6 s2123.1 s2123.2 = false := by
  decide +kernel
theorem cut2124 : optimized 6 s2124.1 s2124.2 = false := by
  decide +kernel
theorem cut2125 : optimized 6 s2125.1 s2125.2 = false := by
  decide +kernel
theorem cut2126 : optimized 6 s2126.1 s2126.2 = false := by
  decide +kernel
theorem cut2127 : optimized 6 s2127.1 s2127.2 = false := by
  decide +kernel
theorem cut2128 : optimized 6 s2128.1 s2128.2 = false := by
  decide +kernel
theorem cut2129 : optimized 6 s2129.1 s2129.2 = false := by
  decide +kernel
theorem cut2130 : optimized 6 s2130.1 s2130.2 = false := by
  decide +kernel
theorem cut2131 : optimized 6 s2131.1 s2131.2 = false := by
  decide +kernel
theorem cut2132 : optimized 6 s2132.1 s2132.2 = false := by
  decide +kernel
theorem cut2133 : optimized 6 s2133.1 s2133.2 = false := by
  decide +kernel
theorem cut2134 : optimized 6 s2134.1 s2134.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut2083 : optimized 7 s2083.1 s2083.2 = false := by
  apply reject_of_children (k := 6) (layer := [s2047, s2084, s2049, s2085, s2086, s2087, s2050, s2054, s2088, s2056, s2089, s2090, s2091, s2057, s2092, s2093, s2094, s2095, s2096, s2097, s2098, s2099, s2100, s2101, s2102, s2103, s2104, s2105, s2106, s2107, s2108, s2109, s2110, s2111, s2112, s2113, s2114, s2115, s2116, s2117, s2118, s2119, s2120, s2121, s2122, s2123, s2124, s2125, s2126, s2127, s2128, s2129, s2130, s2131, s2132, s2133, s2134]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut2047, cut2084, cut2049, cut2085, cut2086, cut2087, cut2050, cut2054, cut2088, cut2056, cut2089, cut2090, cut2091, cut2057, cut2092, cut2093, cut2094, cut2095, cut2096, cut2097, cut2098, cut2099, cut2100, cut2101, cut2102, cut2103, cut2104, cut2105, cut2106, cut2107, cut2108, cut2109, cut2110, cut2111, cut2112, cut2113, cut2114, cut2115, cut2116, cut2117, cut2118, cut2119, cut2120, cut2121, cut2122, cut2123, cut2124, cut2125, cut2126, cut2127, cut2128, cut2129, cut2130, cut2131, cut2132, cut2133, cut2134]
theorem cut2136 : optimized 6 s2136.1 s2136.2 = false := by
  decide +kernel
theorem cut2137 : optimized 6 s2137.1 s2137.2 = false := by
  decide +kernel
theorem cut2138 : optimized 6 s2138.1 s2138.2 = false := by
  decide +kernel
theorem cut2139 : optimized 6 s2139.1 s2139.2 = false := by
  decide +kernel
theorem cut2140 : optimized 6 s2140.1 s2140.2 = false := by
  decide +kernel
theorem cut2141 : optimized 6 s2141.1 s2141.2 = false := by
  decide +kernel
theorem cut2142 : optimized 6 s2142.1 s2142.2 = false := by
  decide +kernel
theorem cut2143 : optimized 6 s2143.1 s2143.2 = false := by
  decide +kernel
theorem cut2144 : optimized 6 s2144.1 s2144.2 = false := by
  decide +kernel
theorem cut2145 : optimized 6 s2145.1 s2145.2 = false := by
  decide +kernel
theorem cut2146 : optimized 6 s2146.1 s2146.2 = false := by
  decide +kernel
theorem cut2147 : optimized 6 s2147.1 s2147.2 = false := by
  decide +kernel
theorem cut2148 : optimized 6 s2148.1 s2148.2 = false := by
  decide +kernel
theorem cut2149 : optimized 6 s2149.1 s2149.2 = false := by
  decide +kernel
theorem cut2150 : optimized 6 s2150.1 s2150.2 = false := by
  decide +kernel
theorem cut2151 : optimized 6 s2151.1 s2151.2 = false := by
  decide +kernel
theorem cut2152 : optimized 6 s2152.1 s2152.2 = false := by
  decide +kernel
theorem cut2153 : optimized 6 s2153.1 s2153.2 = false := by
  decide +kernel
theorem cut2154 : optimized 6 s2154.1 s2154.2 = false := by
  decide +kernel
theorem cut2155 : optimized 6 s2155.1 s2155.2 = false := by
  decide +kernel
theorem cut2156 : optimized 6 s2156.1 s2156.2 = false := by
  decide +kernel
theorem cut2157 : optimized 6 s2157.1 s2157.2 = false := by
  decide +kernel
theorem cut2158 : optimized 6 s2158.1 s2158.2 = false := by
  decide +kernel
theorem cut2159 : optimized 6 s2159.1 s2159.2 = false := by
  decide +kernel
theorem cut2160 : optimized 6 s2160.1 s2160.2 = false := by
  decide +kernel
theorem cut2161 : optimized 6 s2161.1 s2161.2 = false := by
  decide +kernel
theorem cut2162 : optimized 6 s2162.1 s2162.2 = false := by
  decide +kernel
theorem cut2163 : optimized 6 s2163.1 s2163.2 = false := by
  decide +kernel
theorem cut2164 : optimized 6 s2164.1 s2164.2 = false := by
  decide +kernel
theorem cut2165 : optimized 6 s2165.1 s2165.2 = false := by
  decide +kernel
theorem cut2166 : optimized 6 s2166.1 s2166.2 = false := by
  decide +kernel
theorem cut2167 : optimized 6 s2167.1 s2167.2 = false := by
  decide +kernel
theorem cut2168 : optimized 6 s2168.1 s2168.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut2135 : optimized 7 s2135.1 s2135.2 = false := by
  apply reject_of_children (k := 6) (layer := [s2052, s2047, s2136, s2049, s2050, s2137, s2046, s2057, s2138, s2089, s2091, s2054, s2139, s2056, s2140, s2141, s2142, s2143, s2144, s2145, s2146, s2147, s2148, s2149, s2150, s2151, s2152, s2153, s2154, s2155, s2156, s2157, s2158, s2159, s2160, s2161, s2162, s2163, s2164, s2165, s2166, s2167, s2168]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut2052, cut2047, cut2136, cut2049, cut2050, cut2137, cut2046, cut2057, cut2138, cut2089, cut2091, cut2054, cut2139, cut2056, cut2140, cut2141, cut2142, cut2143, cut2144, cut2145, cut2146, cut2147, cut2148, cut2149, cut2150, cut2151, cut2152, cut2153, cut2154, cut2155, cut2156, cut2157, cut2158, cut2159, cut2160, cut2161, cut2162, cut2163, cut2164, cut2165, cut2166, cut2167, cut2168]
theorem cut2170 : optimized 6 s2170.1 s2170.2 = false := by
  decide +kernel
theorem cut2171 : optimized 6 s2171.1 s2171.2 = false := by
  decide +kernel
theorem cut2172 : optimized 6 s2172.1 s2172.2 = false := by
  decide +kernel
theorem cut2173 : optimized 6 s2173.1 s2173.2 = false := by
  decide +kernel
theorem cut2174 : optimized 6 s2174.1 s2174.2 = false := by
  decide +kernel
theorem cut2175 : optimized 6 s2175.1 s2175.2 = false := by
  decide +kernel
theorem cut2176 : optimized 6 s2176.1 s2176.2 = false := by
  decide +kernel
theorem cut2177 : optimized 6 s2177.1 s2177.2 = false := by
  decide +kernel
theorem cut2178 : optimized 6 s2178.1 s2178.2 = false := by
  decide +kernel
theorem cut2179 : optimized 6 s2179.1 s2179.2 = false := by
  decide +kernel
theorem cut2180 : optimized 6 s2180.1 s2180.2 = false := by
  decide +kernel
theorem cut2181 : optimized 6 s2181.1 s2181.2 = false := by
  decide +kernel
theorem cut2182 : optimized 6 s2182.1 s2182.2 = false := by
  decide +kernel
theorem cut2183 : optimized 6 s2183.1 s2183.2 = false := by
  decide +kernel
theorem cut2184 : optimized 6 s2184.1 s2184.2 = false := by
  decide +kernel
theorem cut2185 : optimized 6 s2185.1 s2185.2 = false := by
  decide +kernel
theorem cut2186 : optimized 6 s2186.1 s2186.2 = false := by
  decide +kernel
theorem cut2187 : optimized 6 s2187.1 s2187.2 = false := by
  decide +kernel
theorem cut2188 : optimized 6 s2188.1 s2188.2 = false := by
  decide +kernel
theorem cut2189 : optimized 6 s2189.1 s2189.2 = false := by
  decide +kernel
theorem cut2190 : optimized 6 s2190.1 s2190.2 = false := by
  decide +kernel
theorem cut2191 : optimized 6 s2191.1 s2191.2 = false := by
  decide +kernel
theorem cut2192 : optimized 6 s2192.1 s2192.2 = false := by
  decide +kernel
theorem cut2193 : optimized 6 s2193.1 s2193.2 = false := by
  decide +kernel
theorem cut2194 : optimized 6 s2194.1 s2194.2 = false := by
  decide +kernel
theorem cut2195 : optimized 6 s2195.1 s2195.2 = false := by
  decide +kernel
theorem cut2196 : optimized 6 s2196.1 s2196.2 = false := by
  decide +kernel
theorem cut2197 : optimized 6 s2197.1 s2197.2 = false := by
  decide +kernel
theorem cut2198 : optimized 6 s2198.1 s2198.2 = false := by
  decide +kernel
theorem cut2199 : optimized 6 s2199.1 s2199.2 = false := by
  decide +kernel
theorem cut2200 : optimized 6 s2200.1 s2200.2 = false := by
  decide +kernel
theorem cut2201 : optimized 6 s2201.1 s2201.2 = false := by
  decide +kernel
theorem cut2202 : optimized 6 s2202.1 s2202.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut2169 : optimized 7 s2169.1 s2169.2 = false := by
  apply reject_of_children (k := 6) (layer := [s2050, s2170, s2085, s2087, s2047, s2171, s2049, s2059, s2054, s2172, s2056, s2057, s2173, s2053, s2174, s2175, s2176, s2177, s2178, s2179, s2180, s2181, s2182, s2183, s2184, s2185, s2186, s2187, s2188, s2189, s2190, s2191, s2192, s2193, s2194, s2195, s2196, s2197, s2198, s2199, s2200, s2201, s2202]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut2050, cut2170, cut2085, cut2087, cut2047, cut2171, cut2049, cut2059, cut2054, cut2172, cut2056, cut2057, cut2173, cut2053, cut2174, cut2175, cut2176, cut2177, cut2178, cut2179, cut2180, cut2181, cut2182, cut2183, cut2184, cut2185, cut2186, cut2187, cut2188, cut2189, cut2190, cut2191, cut2192, cut2193, cut2194, cut2195, cut2196, cut2197, cut2198, cut2199, cut2200, cut2201, cut2202]
theorem cut2204 : optimized 6 s2204.1 s2204.2 = false := by
  decide +kernel
theorem cut2205 : optimized 6 s2205.1 s2205.2 = false := by
  decide +kernel
theorem cut2206 : optimized 6 s2206.1 s2206.2 = false := by
  decide +kernel
theorem cut2207 : optimized 6 s2207.1 s2207.2 = false := by
  decide +kernel
theorem cut2208 : optimized 6 s2208.1 s2208.2 = false := by
  decide +kernel
theorem cut2209 : optimized 6 s2209.1 s2209.2 = false := by
  decide +kernel
theorem cut2210 : optimized 6 s2210.1 s2210.2 = false := by
  decide +kernel
theorem cut2211 : optimized 6 s2211.1 s2211.2 = false := by
  decide +kernel
theorem cut2212 : optimized 6 s2212.1 s2212.2 = false := by
  decide +kernel
theorem cut2213 : optimized 6 s2213.1 s2213.2 = false := by
  decide +kernel
theorem cut2214 : optimized 6 s2214.1 s2214.2 = false := by
  decide +kernel
theorem cut2215 : optimized 6 s2215.1 s2215.2 = false := by
  decide +kernel
theorem cut2216 : optimized 6 s2216.1 s2216.2 = false := by
  decide +kernel
theorem cut2217 : optimized 6 s2217.1 s2217.2 = false := by
  decide +kernel
theorem cut2218 : optimized 6 s2218.1 s2218.2 = false := by
  decide +kernel
theorem cut2219 : optimized 6 s2219.1 s2219.2 = false := by
  decide +kernel
theorem cut2220 : optimized 6 s2220.1 s2220.2 = false := by
  decide +kernel
theorem cut2221 : optimized 6 s2221.1 s2221.2 = false := by
  decide +kernel
theorem cut2222 : optimized 6 s2222.1 s2222.2 = false := by
  decide +kernel
theorem cut2223 : optimized 6 s2223.1 s2223.2 = false := by
  decide +kernel
theorem cut2224 : optimized 6 s2224.1 s2224.2 = false := by
  decide +kernel
theorem cut2225 : optimized 6 s2225.1 s2225.2 = false := by
  decide +kernel
theorem cut2226 : optimized 6 s2226.1 s2226.2 = false := by
  decide +kernel
theorem cut2227 : optimized 6 s2227.1 s2227.2 = false := by
  decide +kernel
theorem cut2228 : optimized 6 s2228.1 s2228.2 = false := by
  decide +kernel
theorem cut2229 : optimized 6 s2229.1 s2229.2 = false := by
  decide +kernel
theorem cut2230 : optimized 6 s2230.1 s2230.2 = false := by
  decide +kernel
theorem cut2231 : optimized 6 s2231.1 s2231.2 = false := by
  decide +kernel
theorem cut2232 : optimized 6 s2232.1 s2232.2 = false := by
  decide +kernel
theorem cut2233 : optimized 6 s2233.1 s2233.2 = false := by
  decide +kernel
theorem cut2234 : optimized 6 s2234.1 s2234.2 = false := by
  decide +kernel
theorem cut2235 : optimized 6 s2235.1 s2235.2 = false := by
  decide +kernel
theorem cut2236 : optimized 6 s2236.1 s2236.2 = false := by
  decide +kernel
theorem cut2237 : optimized 6 s2237.1 s2237.2 = false := by
  decide +kernel
theorem cut2238 : optimized 6 s2238.1 s2238.2 = false := by
  decide +kernel
theorem cut2239 : optimized 6 s2239.1 s2239.2 = false := by
  decide +kernel
theorem cut2240 : optimized 6 s2240.1 s2240.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut2203 : optimized 7 s2203.1 s2203.2 = false := by
  apply reject_of_children (k := 6) (layer := [s2204, s2205, s2206, s2207, s2208, s2209, s2210, s2211, s2212, s2213, s2214, s2215, s2216, s2217, s2218, s2219, s2220, s2221, s2222, s2223, s2224, s2225, s2226, s2227, s2228, s2229, s2230, s2231, s2232, s2233, s2234, s2235, s2236, s2237, s2238, s2239, s2240]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut2204, cut2205, cut2206, cut2207, cut2208, cut2209, cut2210, cut2211, cut2212, cut2213, cut2214, cut2215, cut2216, cut2217, cut2218, cut2219, cut2220, cut2221, cut2222, cut2223, cut2224, cut2225, cut2226, cut2227, cut2228, cut2229, cut2230, cut2231, cut2232, cut2233, cut2234, cut2235, cut2236, cut2237, cut2238, cut2239, cut2240]
theorem cut2242 : optimized 6 s2242.1 s2242.2 = false := by
  decide +kernel
theorem cut2243 : optimized 6 s2243.1 s2243.2 = false := by
  decide +kernel
theorem cut2244 : optimized 6 s2244.1 s2244.2 = false := by
  decide +kernel
theorem cut2245 : optimized 6 s2245.1 s2245.2 = false := by
  decide +kernel
theorem cut2246 : optimized 6 s2246.1 s2246.2 = false := by
  decide +kernel
theorem cut2247 : optimized 6 s2247.1 s2247.2 = false := by
  decide +kernel
theorem cut2248 : optimized 6 s2248.1 s2248.2 = false := by
  decide +kernel
theorem cut2249 : optimized 6 s2249.1 s2249.2 = false := by
  decide +kernel
theorem cut2250 : optimized 6 s2250.1 s2250.2 = false := by
  decide +kernel
theorem cut2251 : optimized 6 s2251.1 s2251.2 = false := by
  decide +kernel
theorem cut2252 : optimized 6 s2252.1 s2252.2 = false := by
  decide +kernel
theorem cut2253 : optimized 6 s2253.1 s2253.2 = false := by
  decide +kernel
theorem cut2254 : optimized 6 s2254.1 s2254.2 = false := by
  decide +kernel
theorem cut2255 : optimized 6 s2255.1 s2255.2 = false := by
  decide +kernel
theorem cut2256 : optimized 6 s2256.1 s2256.2 = false := by
  decide +kernel
theorem cut2257 : optimized 6 s2257.1 s2257.2 = false := by
  decide +kernel
theorem cut2258 : optimized 6 s2258.1 s2258.2 = false := by
  decide +kernel
theorem cut2259 : optimized 6 s2259.1 s2259.2 = false := by
  decide +kernel
theorem cut2260 : optimized 6 s2260.1 s2260.2 = false := by
  decide +kernel
theorem cut2261 : optimized 6 s2261.1 s2261.2 = false := by
  decide +kernel
theorem cut2262 : optimized 6 s2262.1 s2262.2 = false := by
  decide +kernel
theorem cut2263 : optimized 6 s2263.1 s2263.2 = false := by
  decide +kernel
theorem cut2264 : optimized 6 s2264.1 s2264.2 = false := by
  decide +kernel
theorem cut2265 : optimized 6 s2265.1 s2265.2 = false := by
  decide +kernel
theorem cut2266 : optimized 6 s2266.1 s2266.2 = false := by
  decide +kernel
theorem cut2267 : optimized 6 s2267.1 s2267.2 = false := by
  decide +kernel
theorem cut2268 : optimized 6 s2268.1 s2268.2 = false := by
  decide +kernel
theorem cut2269 : optimized 6 s2269.1 s2269.2 = false := by
  decide +kernel
theorem cut2270 : optimized 6 s2270.1 s2270.2 = false := by
  decide +kernel
theorem cut2271 : optimized 6 s2271.1 s2271.2 = false := by
  decide +kernel
theorem cut2272 : optimized 6 s2272.1 s2272.2 = false := by
  decide +kernel
theorem cut2273 : optimized 6 s2273.1 s2273.2 = false := by
  decide +kernel
theorem cut2274 : optimized 6 s2274.1 s2274.2 = false := by
  decide +kernel
theorem cut2275 : optimized 6 s2275.1 s2275.2 = false := by
  decide +kernel
theorem cut2276 : optimized 6 s2276.1 s2276.2 = false := by
  decide +kernel
theorem cut2277 : optimized 6 s2277.1 s2277.2 = false := by
  decide +kernel
theorem cut2278 : optimized 6 s2278.1 s2278.2 = false := by
  decide +kernel
theorem cut2279 : optimized 6 s2279.1 s2279.2 = false := by
  decide +kernel
theorem cut2280 : optimized 6 s2280.1 s2280.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut2241 : optimized 7 s2241.1 s2241.2 = false := by
  apply reject_of_children (k := 6) (layer := [s2205, s2242, s2207, s2243, s2244, s2245, s2208, s2212, s2246, s2214, s2247, s2248, s2249, s2215, s2250, s2251, s2252, s2253, s2254, s2255, s2256, s2257, s2258, s2259, s2260, s2261, s2262, s2263, s2264, s2265, s2266, s2267, s2268, s2269, s2270, s2271, s2272, s2273, s2274, s2275, s2276, s2277, s2278, s2279, s2280]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut2205, cut2242, cut2207, cut2243, cut2244, cut2245, cut2208, cut2212, cut2246, cut2214, cut2247, cut2248, cut2249, cut2215, cut2250, cut2251, cut2252, cut2253, cut2254, cut2255, cut2256, cut2257, cut2258, cut2259, cut2260, cut2261, cut2262, cut2263, cut2264, cut2265, cut2266, cut2267, cut2268, cut2269, cut2270, cut2271, cut2272, cut2273, cut2274, cut2275, cut2276, cut2277, cut2278, cut2279, cut2280]
theorem cut2282 : optimized 6 s2282.1 s2282.2 = false := by
  decide +kernel
theorem cut2283 : optimized 6 s2283.1 s2283.2 = false := by
  decide +kernel
theorem cut2284 : optimized 6 s2284.1 s2284.2 = false := by
  decide +kernel
theorem cut2285 : optimized 6 s2285.1 s2285.2 = false := by
  decide +kernel
theorem cut2286 : optimized 6 s2286.1 s2286.2 = false := by
  decide +kernel
theorem cut2287 : optimized 6 s2287.1 s2287.2 = false := by
  decide +kernel
theorem cut2288 : optimized 6 s2288.1 s2288.2 = false := by
  decide +kernel
theorem cut2289 : optimized 6 s2289.1 s2289.2 = false := by
  decide +kernel
theorem cut2290 : optimized 6 s2290.1 s2290.2 = false := by
  decide +kernel
theorem cut2291 : optimized 6 s2291.1 s2291.2 = false := by
  decide +kernel
theorem cut2292 : optimized 6 s2292.1 s2292.2 = false := by
  decide +kernel
theorem cut2293 : optimized 6 s2293.1 s2293.2 = false := by
  decide +kernel
theorem cut2294 : optimized 6 s2294.1 s2294.2 = false := by
  decide +kernel
theorem cut2295 : optimized 6 s2295.1 s2295.2 = false := by
  decide +kernel
theorem cut2296 : optimized 6 s2296.1 s2296.2 = false := by
  decide +kernel
theorem cut2297 : optimized 6 s2297.1 s2297.2 = false := by
  decide +kernel
theorem cut2298 : optimized 6 s2298.1 s2298.2 = false := by
  decide +kernel
theorem cut2299 : optimized 6 s2299.1 s2299.2 = false := by
  decide +kernel
theorem cut2300 : optimized 6 s2300.1 s2300.2 = false := by
  decide +kernel
theorem cut2301 : optimized 6 s2301.1 s2301.2 = false := by
  decide +kernel
theorem cut2302 : optimized 6 s2302.1 s2302.2 = false := by
  decide +kernel
theorem cut2303 : optimized 6 s2303.1 s2303.2 = false := by
  decide +kernel
theorem cut2304 : optimized 6 s2304.1 s2304.2 = false := by
  decide +kernel
theorem cut2305 : optimized 6 s2305.1 s2305.2 = false := by
  decide +kernel
theorem cut2306 : optimized 6 s2306.1 s2306.2 = false := by
  decide +kernel
theorem cut2307 : optimized 6 s2307.1 s2307.2 = false := by
  decide +kernel
theorem cut2308 : optimized 6 s2308.1 s2308.2 = false := by
  decide +kernel
theorem cut2309 : optimized 6 s2309.1 s2309.2 = false := by
  decide +kernel
theorem cut2310 : optimized 6 s2310.1 s2310.2 = false := by
  decide +kernel
theorem cut2311 : optimized 6 s2311.1 s2311.2 = false := by
  decide +kernel
theorem cut2312 : optimized 6 s2312.1 s2312.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut2281 : optimized 7 s2281.1 s2281.2 = false := by
  apply reject_of_children (k := 6) (layer := [s2210, s2205, s2282, s2207, s2208, s2283, s2204, s2215, s2284, s2247, s2249, s2212, s2285, s2214, s2286, s2287, s2288, s2289, s2290, s2291, s2292, s2293, s2294, s2295, s2296, s2297, s2298, s2299, s2300, s2301, s2302, s2303, s2304, s2305, s2306, s2307, s2308, s2309, s2310, s2311, s2312]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut2210, cut2205, cut2282, cut2207, cut2208, cut2283, cut2204, cut2215, cut2284, cut2247, cut2249, cut2212, cut2285, cut2214, cut2286, cut2287, cut2288, cut2289, cut2290, cut2291, cut2292, cut2293, cut2294, cut2295, cut2296, cut2297, cut2298, cut2299, cut2300, cut2301, cut2302, cut2303, cut2304, cut2305, cut2306, cut2307, cut2308, cut2309, cut2310, cut2311, cut2312]
theorem cut2314 : optimized 6 s2314.1 s2314.2 = false := by
  decide +kernel
theorem cut2315 : optimized 6 s2315.1 s2315.2 = false := by
  decide +kernel
theorem cut2316 : optimized 6 s2316.1 s2316.2 = false := by
  decide +kernel
theorem cut2317 : optimized 6 s2317.1 s2317.2 = false := by
  decide +kernel
theorem cut2318 : optimized 6 s2318.1 s2318.2 = false := by
  decide +kernel
theorem cut2319 : optimized 6 s2319.1 s2319.2 = false := by
  decide +kernel
theorem cut2320 : optimized 6 s2320.1 s2320.2 = false := by
  decide +kernel
theorem cut2321 : optimized 6 s2321.1 s2321.2 = false := by
  decide +kernel
theorem cut2322 : optimized 6 s2322.1 s2322.2 = false := by
  decide +kernel
theorem cut2323 : optimized 6 s2323.1 s2323.2 = false := by
  decide +kernel
theorem cut2324 : optimized 6 s2324.1 s2324.2 = false := by
  decide +kernel
theorem cut2325 : optimized 6 s2325.1 s2325.2 = false := by
  decide +kernel
theorem cut2326 : optimized 6 s2326.1 s2326.2 = false := by
  decide +kernel
theorem cut2327 : optimized 6 s2327.1 s2327.2 = false := by
  decide +kernel
theorem cut2328 : optimized 6 s2328.1 s2328.2 = false := by
  decide +kernel
theorem cut2329 : optimized 6 s2329.1 s2329.2 = false := by
  decide +kernel
theorem cut2330 : optimized 6 s2330.1 s2330.2 = false := by
  decide +kernel
theorem cut2331 : optimized 6 s2331.1 s2331.2 = false := by
  decide +kernel
theorem cut2332 : optimized 6 s2332.1 s2332.2 = false := by
  decide +kernel
theorem cut2333 : optimized 6 s2333.1 s2333.2 = false := by
  decide +kernel
theorem cut2334 : optimized 6 s2334.1 s2334.2 = false := by
  decide +kernel
theorem cut2335 : optimized 6 s2335.1 s2335.2 = false := by
  decide +kernel
theorem cut2336 : optimized 6 s2336.1 s2336.2 = false := by
  decide +kernel
theorem cut2337 : optimized 6 s2337.1 s2337.2 = false := by
  decide +kernel
theorem cut2338 : optimized 6 s2338.1 s2338.2 = false := by
  decide +kernel
theorem cut2339 : optimized 6 s2339.1 s2339.2 = false := by
  decide +kernel
theorem cut2340 : optimized 6 s2340.1 s2340.2 = false := by
  decide +kernel
theorem cut2341 : optimized 6 s2341.1 s2341.2 = false := by
  decide +kernel
theorem cut2342 : optimized 6 s2342.1 s2342.2 = false := by
  decide +kernel
theorem cut2343 : optimized 6 s2343.1 s2343.2 = false := by
  decide +kernel
theorem cut2344 : optimized 6 s2344.1 s2344.2 = false := by
  decide +kernel
theorem cut2345 : optimized 6 s2345.1 s2345.2 = false := by
  decide +kernel
theorem cut2346 : optimized 6 s2346.1 s2346.2 = false := by
  decide +kernel
theorem cut2347 : optimized 6 s2347.1 s2347.2 = false := by
  decide +kernel
theorem cut2348 : optimized 6 s2348.1 s2348.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut2313 : optimized 7 s2313.1 s2313.2 = false := by
  apply reject_of_children (k := 6) (layer := [s2208, s2314, s2243, s2245, s2205, s2315, s2207, s2217, s2212, s2316, s2214, s2215, s2317, s2211, s2318, s2319, s2320, s2321, s2322, s2323, s2324, s2325, s2326, s2327, s2328, s2329, s2330, s2331, s2332, s2333, s2334, s2335, s2336, s2337, s2338, s2339, s2340, s2341, s2342, s2343, s2344, s2345, s2346, s2347, s2348]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut2208, cut2314, cut2243, cut2245, cut2205, cut2315, cut2207, cut2217, cut2212, cut2316, cut2214, cut2215, cut2317, cut2211, cut2318, cut2319, cut2320, cut2321, cut2322, cut2323, cut2324, cut2325, cut2326, cut2327, cut2328, cut2329, cut2330, cut2331, cut2332, cut2333, cut2334, cut2335, cut2336, cut2337, cut2338, cut2339, cut2340, cut2341, cut2342, cut2343, cut2344, cut2345, cut2346, cut2347, cut2348]
theorem cut2350 : optimized 6 s2350.1 s2350.2 = false := by
  decide +kernel
theorem cut2351 : optimized 6 s2351.1 s2351.2 = false := by
  decide +kernel
theorem cut2352 : optimized 6 s2352.1 s2352.2 = false := by
  decide +kernel
theorem cut2353 : optimized 6 s2353.1 s2353.2 = false := by
  decide +kernel
theorem cut2354 : optimized 6 s2354.1 s2354.2 = false := by
  decide +kernel
theorem cut2355 : optimized 6 s2355.1 s2355.2 = false := by
  decide +kernel
theorem cut2356 : optimized 6 s2356.1 s2356.2 = false := by
  decide +kernel
theorem cut2357 : optimized 6 s2357.1 s2357.2 = false := by
  decide +kernel
theorem cut2358 : optimized 6 s2358.1 s2358.2 = false := by
  decide +kernel
theorem cut2359 : optimized 6 s2359.1 s2359.2 = false := by
  decide +kernel
theorem cut2360 : optimized 6 s2360.1 s2360.2 = false := by
  decide +kernel
theorem cut2361 : optimized 6 s2361.1 s2361.2 = false := by
  decide +kernel
theorem cut2362 : optimized 6 s2362.1 s2362.2 = false := by
  decide +kernel
theorem cut2363 : optimized 6 s2363.1 s2363.2 = false := by
  decide +kernel
theorem cut2364 : optimized 6 s2364.1 s2364.2 = false := by
  decide +kernel
theorem cut2365 : optimized 6 s2365.1 s2365.2 = false := by
  decide +kernel
theorem cut2366 : optimized 6 s2366.1 s2366.2 = false := by
  decide +kernel
theorem cut2367 : optimized 6 s2367.1 s2367.2 = false := by
  decide +kernel
theorem cut2368 : optimized 6 s2368.1 s2368.2 = false := by
  decide +kernel
theorem cut2369 : optimized 6 s2369.1 s2369.2 = false := by
  decide +kernel
theorem cut2370 : optimized 6 s2370.1 s2370.2 = false := by
  decide +kernel
theorem cut2371 : optimized 6 s2371.1 s2371.2 = false := by
  decide +kernel
theorem cut2372 : optimized 6 s2372.1 s2372.2 = false := by
  decide +kernel
theorem cut2373 : optimized 6 s2373.1 s2373.2 = false := by
  decide +kernel
theorem cut2374 : optimized 6 s2374.1 s2374.2 = false := by
  decide +kernel
theorem cut2375 : optimized 6 s2375.1 s2375.2 = false := by
  decide +kernel
theorem cut2376 : optimized 6 s2376.1 s2376.2 = false := by
  decide +kernel
theorem cut2377 : optimized 6 s2377.1 s2377.2 = false := by
  decide +kernel
theorem cut2378 : optimized 6 s2378.1 s2378.2 = false := by
  decide +kernel
theorem cut2379 : optimized 6 s2379.1 s2379.2 = false := by
  decide +kernel
theorem cut2380 : optimized 6 s2380.1 s2380.2 = false := by
  decide +kernel
theorem cut2381 : optimized 6 s2381.1 s2381.2 = false := by
  decide +kernel
theorem cut2382 : optimized 6 s2382.1 s2382.2 = false := by
  decide +kernel
theorem cut2383 : optimized 6 s2383.1 s2383.2 = false := by
  decide +kernel
theorem cut2384 : optimized 6 s2384.1 s2384.2 = false := by
  decide +kernel
theorem cut2385 : optimized 6 s2385.1 s2385.2 = false := by
  decide +kernel
theorem cut2386 : optimized 6 s2386.1 s2386.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut2349 : optimized 7 s2349.1 s2349.2 = false := by
  apply reject_of_children (k := 6) (layer := [s2350, s2351, s2352, s2353, s2354, s2355, s2356, s2357, s2358, s2359, s2360, s2361, s2362, s2363, s2364, s2365, s2366, s2367, s2368, s2369, s2370, s2371, s2372, s2373, s2374, s2375, s2376, s2377, s2378, s2379, s2380, s2381, s2382, s2383, s2384, s2385, s2386]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut2350, cut2351, cut2352, cut2353, cut2354, cut2355, cut2356, cut2357, cut2358, cut2359, cut2360, cut2361, cut2362, cut2363, cut2364, cut2365, cut2366, cut2367, cut2368, cut2369, cut2370, cut2371, cut2372, cut2373, cut2374, cut2375, cut2376, cut2377, cut2378, cut2379, cut2380, cut2381, cut2382, cut2383, cut2384, cut2385, cut2386]
theorem cut2388 : optimized 6 s2388.1 s2388.2 = false := by
  decide +kernel
theorem cut2389 : optimized 6 s2389.1 s2389.2 = false := by
  decide +kernel
theorem cut2390 : optimized 6 s2390.1 s2390.2 = false := by
  decide +kernel
theorem cut2391 : optimized 6 s2391.1 s2391.2 = false := by
  decide +kernel
theorem cut2392 : optimized 6 s2392.1 s2392.2 = false := by
  decide +kernel
theorem cut2393 : optimized 6 s2393.1 s2393.2 = false := by
  decide +kernel
theorem cut2394 : optimized 6 s2394.1 s2394.2 = false := by
  decide +kernel
theorem cut2395 : optimized 6 s2395.1 s2395.2 = false := by
  decide +kernel
theorem cut2396 : optimized 6 s2396.1 s2396.2 = false := by
  decide +kernel
theorem cut2397 : optimized 6 s2397.1 s2397.2 = false := by
  decide +kernel
theorem cut2398 : optimized 6 s2398.1 s2398.2 = false := by
  decide +kernel
theorem cut2399 : optimized 6 s2399.1 s2399.2 = false := by
  decide +kernel
theorem cut2400 : optimized 6 s2400.1 s2400.2 = false := by
  decide +kernel
theorem cut2401 : optimized 6 s2401.1 s2401.2 = false := by
  decide +kernel
theorem cut2402 : optimized 6 s2402.1 s2402.2 = false := by
  decide +kernel
theorem cut2403 : optimized 6 s2403.1 s2403.2 = false := by
  decide +kernel
theorem cut2404 : optimized 6 s2404.1 s2404.2 = false := by
  decide +kernel
theorem cut2405 : optimized 6 s2405.1 s2405.2 = false := by
  decide +kernel
theorem cut2406 : optimized 6 s2406.1 s2406.2 = false := by
  decide +kernel
theorem cut2407 : optimized 6 s2407.1 s2407.2 = false := by
  decide +kernel
theorem cut2408 : optimized 6 s2408.1 s2408.2 = false := by
  decide +kernel
theorem cut2409 : optimized 6 s2409.1 s2409.2 = false := by
  decide +kernel
theorem cut2410 : optimized 6 s2410.1 s2410.2 = false := by
  decide +kernel
theorem cut2411 : optimized 6 s2411.1 s2411.2 = false := by
  decide +kernel
theorem cut2412 : optimized 6 s2412.1 s2412.2 = false := by
  decide +kernel
theorem cut2413 : optimized 6 s2413.1 s2413.2 = false := by
  decide +kernel
theorem cut2414 : optimized 6 s2414.1 s2414.2 = false := by
  decide +kernel
theorem cut2415 : optimized 6 s2415.1 s2415.2 = false := by
  decide +kernel
theorem cut2416 : optimized 6 s2416.1 s2416.2 = false := by
  decide +kernel
theorem cut2417 : optimized 6 s2417.1 s2417.2 = false := by
  decide +kernel
theorem cut2418 : optimized 6 s2418.1 s2418.2 = false := by
  decide +kernel
theorem cut2419 : optimized 6 s2419.1 s2419.2 = false := by
  decide +kernel
theorem cut2420 : optimized 6 s2420.1 s2420.2 = false := by
  decide +kernel
theorem cut2421 : optimized 6 s2421.1 s2421.2 = false := by
  decide +kernel
theorem cut2422 : optimized 6 s2422.1 s2422.2 = false := by
  decide +kernel
theorem cut2423 : optimized 6 s2423.1 s2423.2 = false := by
  decide +kernel
theorem cut2424 : optimized 6 s2424.1 s2424.2 = false := by
  decide +kernel
theorem cut2425 : optimized 6 s2425.1 s2425.2 = false := by
  decide +kernel
theorem cut2426 : optimized 6 s2426.1 s2426.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut2387 : optimized 7 s2387.1 s2387.2 = false := by
  apply reject_of_children (k := 6) (layer := [s2351, s2388, s2353, s2389, s2390, s2391, s2354, s2358, s2392, s2360, s2393, s2394, s2395, s2361, s2396, s2397, s2398, s2399, s2400, s2401, s2402, s2403, s2404, s2405, s2406, s2407, s2408, s2409, s2410, s2411, s2412, s2413, s2414, s2415, s2416, s2417, s2418, s2419, s2420, s2421, s2422, s2423, s2424, s2425, s2426]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut2351, cut2388, cut2353, cut2389, cut2390, cut2391, cut2354, cut2358, cut2392, cut2360, cut2393, cut2394, cut2395, cut2361, cut2396, cut2397, cut2398, cut2399, cut2400, cut2401, cut2402, cut2403, cut2404, cut2405, cut2406, cut2407, cut2408, cut2409, cut2410, cut2411, cut2412, cut2413, cut2414, cut2415, cut2416, cut2417, cut2418, cut2419, cut2420, cut2421, cut2422, cut2423, cut2424, cut2425, cut2426]
theorem cut2428 : optimized 6 s2428.1 s2428.2 = false := by
  decide +kernel
theorem cut2429 : optimized 6 s2429.1 s2429.2 = false := by
  decide +kernel
theorem cut2430 : optimized 6 s2430.1 s2430.2 = false := by
  decide +kernel
theorem cut2431 : optimized 6 s2431.1 s2431.2 = false := by
  decide +kernel
theorem cut2432 : optimized 6 s2432.1 s2432.2 = false := by
  decide +kernel
theorem cut2433 : optimized 6 s2433.1 s2433.2 = false := by
  decide +kernel
theorem cut2434 : optimized 6 s2434.1 s2434.2 = false := by
  decide +kernel
theorem cut2435 : optimized 6 s2435.1 s2435.2 = false := by
  decide +kernel
theorem cut2436 : optimized 6 s2436.1 s2436.2 = false := by
  decide +kernel
theorem cut2437 : optimized 6 s2437.1 s2437.2 = false := by
  decide +kernel
theorem cut2438 : optimized 6 s2438.1 s2438.2 = false := by
  decide +kernel
theorem cut2439 : optimized 6 s2439.1 s2439.2 = false := by
  decide +kernel
theorem cut2440 : optimized 6 s2440.1 s2440.2 = false := by
  decide +kernel
theorem cut2441 : optimized 6 s2441.1 s2441.2 = false := by
  decide +kernel
theorem cut2442 : optimized 6 s2442.1 s2442.2 = false := by
  decide +kernel
theorem cut2443 : optimized 6 s2443.1 s2443.2 = false := by
  decide +kernel
theorem cut2444 : optimized 6 s2444.1 s2444.2 = false := by
  decide +kernel
theorem cut2445 : optimized 6 s2445.1 s2445.2 = false := by
  decide +kernel
theorem cut2446 : optimized 6 s2446.1 s2446.2 = false := by
  decide +kernel
theorem cut2447 : optimized 6 s2447.1 s2447.2 = false := by
  decide +kernel
theorem cut2448 : optimized 6 s2448.1 s2448.2 = false := by
  decide +kernel
theorem cut2449 : optimized 6 s2449.1 s2449.2 = false := by
  decide +kernel
theorem cut2450 : optimized 6 s2450.1 s2450.2 = false := by
  decide +kernel
theorem cut2451 : optimized 6 s2451.1 s2451.2 = false := by
  decide +kernel
theorem cut2452 : optimized 6 s2452.1 s2452.2 = false := by
  decide +kernel
theorem cut2453 : optimized 6 s2453.1 s2453.2 = false := by
  decide +kernel
theorem cut2454 : optimized 6 s2454.1 s2454.2 = false := by
  decide +kernel
theorem cut2455 : optimized 6 s2455.1 s2455.2 = false := by
  decide +kernel
theorem cut2456 : optimized 6 s2456.1 s2456.2 = false := by
  decide +kernel
theorem cut2457 : optimized 6 s2457.1 s2457.2 = false := by
  decide +kernel
theorem cut2458 : optimized 6 s2458.1 s2458.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut2427 : optimized 7 s2427.1 s2427.2 = false := by
  apply reject_of_children (k := 6) (layer := [s2356, s2351, s2428, s2353, s2354, s2429, s2350, s2361, s2430, s2393, s2395, s2358, s2431, s2360, s2432, s2433, s2434, s2435, s2436, s2437, s2438, s2439, s2440, s2441, s2442, s2443, s2444, s2445, s2446, s2447, s2448, s2449, s2450, s2451, s2452, s2453, s2454, s2455, s2456, s2457, s2458]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut2356, cut2351, cut2428, cut2353, cut2354, cut2429, cut2350, cut2361, cut2430, cut2393, cut2395, cut2358, cut2431, cut2360, cut2432, cut2433, cut2434, cut2435, cut2436, cut2437, cut2438, cut2439, cut2440, cut2441, cut2442, cut2443, cut2444, cut2445, cut2446, cut2447, cut2448, cut2449, cut2450, cut2451, cut2452, cut2453, cut2454, cut2455, cut2456, cut2457, cut2458]
theorem cut2460 : optimized 6 s2460.1 s2460.2 = false := by
  decide +kernel
theorem cut2461 : optimized 6 s2461.1 s2461.2 = false := by
  decide +kernel
theorem cut2462 : optimized 6 s2462.1 s2462.2 = false := by
  decide +kernel
theorem cut2463 : optimized 6 s2463.1 s2463.2 = false := by
  decide +kernel
theorem cut2464 : optimized 6 s2464.1 s2464.2 = false := by
  decide +kernel
theorem cut2465 : optimized 6 s2465.1 s2465.2 = false := by
  decide +kernel
theorem cut2466 : optimized 6 s2466.1 s2466.2 = false := by
  decide +kernel
theorem cut2467 : optimized 6 s2467.1 s2467.2 = false := by
  decide +kernel
theorem cut2468 : optimized 6 s2468.1 s2468.2 = false := by
  decide +kernel
theorem cut2469 : optimized 6 s2469.1 s2469.2 = false := by
  decide +kernel
theorem cut2470 : optimized 6 s2470.1 s2470.2 = false := by
  decide +kernel
theorem cut2471 : optimized 6 s2471.1 s2471.2 = false := by
  decide +kernel
theorem cut2472 : optimized 6 s2472.1 s2472.2 = false := by
  decide +kernel
theorem cut2473 : optimized 6 s2473.1 s2473.2 = false := by
  decide +kernel
theorem cut2474 : optimized 6 s2474.1 s2474.2 = false := by
  decide +kernel
theorem cut2475 : optimized 6 s2475.1 s2475.2 = false := by
  decide +kernel
theorem cut2476 : optimized 6 s2476.1 s2476.2 = false := by
  decide +kernel
theorem cut2477 : optimized 6 s2477.1 s2477.2 = false := by
  decide +kernel
theorem cut2478 : optimized 6 s2478.1 s2478.2 = false := by
  decide +kernel
theorem cut2479 : optimized 6 s2479.1 s2479.2 = false := by
  decide +kernel
theorem cut2480 : optimized 6 s2480.1 s2480.2 = false := by
  decide +kernel
theorem cut2481 : optimized 6 s2481.1 s2481.2 = false := by
  decide +kernel
theorem cut2482 : optimized 6 s2482.1 s2482.2 = false := by
  decide +kernel
theorem cut2483 : optimized 6 s2483.1 s2483.2 = false := by
  decide +kernel
theorem cut2484 : optimized 6 s2484.1 s2484.2 = false := by
  decide +kernel
theorem cut2485 : optimized 6 s2485.1 s2485.2 = false := by
  decide +kernel
theorem cut2486 : optimized 6 s2486.1 s2486.2 = false := by
  decide +kernel
theorem cut2487 : optimized 6 s2487.1 s2487.2 = false := by
  decide +kernel
theorem cut2488 : optimized 6 s2488.1 s2488.2 = false := by
  decide +kernel
theorem cut2489 : optimized 6 s2489.1 s2489.2 = false := by
  decide +kernel
theorem cut2490 : optimized 6 s2490.1 s2490.2 = false := by
  decide +kernel
theorem cut2491 : optimized 6 s2491.1 s2491.2 = false := by
  decide +kernel
theorem cut2492 : optimized 6 s2492.1 s2492.2 = false := by
  decide +kernel
theorem cut2493 : optimized 6 s2493.1 s2493.2 = false := by
  decide +kernel
theorem cut2494 : optimized 6 s2494.1 s2494.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut2459 : optimized 7 s2459.1 s2459.2 = false := by
  apply reject_of_children (k := 6) (layer := [s2354, s2460, s2389, s2391, s2351, s2461, s2353, s2363, s2358, s2462, s2360, s2361, s2463, s2357, s2464, s2465, s2466, s2467, s2468, s2469, s2470, s2471, s2472, s2473, s2474, s2475, s2476, s2477, s2478, s2479, s2480, s2481, s2482, s2483, s2484, s2485, s2486, s2487, s2488, s2489, s2490, s2491, s2492, s2493, s2494]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut2354, cut2460, cut2389, cut2391, cut2351, cut2461, cut2353, cut2363, cut2358, cut2462, cut2360, cut2361, cut2463, cut2357, cut2464, cut2465, cut2466, cut2467, cut2468, cut2469, cut2470, cut2471, cut2472, cut2473, cut2474, cut2475, cut2476, cut2477, cut2478, cut2479, cut2480, cut2481, cut2482, cut2483, cut2484, cut2485, cut2486, cut2487, cut2488, cut2489, cut2490, cut2491, cut2492, cut2493, cut2494]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut0 : optimized 8 s0.1 s0.2 = false := by
  apply reject_of_children (k := 7) (layer := [s1, s45, s91, s123, s159, s203, s249, s281, s317, s361, s407, s439, s475, s519, s565, s597, s633, s706, s776, s806, s869, s913, s939, s977, s1029, s1063, s1097, s1143, s1179, s1215, s1251, s1321, s1353, s1389, s1425, s1463, s1503, s1535, s1571, s1641, s1673, s1709, s1745, s1791, s1827, s1863, s1899, s1937, s1977, s2009, s2045, s2083, s2135, s2169, s2203, s2241, s2281, s2313, s2349, s2387, s2427, s2459]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut1, cut45, cut91, cut123, cut159, cut203, cut249, cut281, cut317, cut361, cut407, cut439, cut475, cut519, cut565, cut597, cut633, cut706, cut776, cut806, cut869, cut913, cut939, cut977, cut1029, cut1063, cut1097, cut1143, cut1179, cut1215, cut1251, cut1321, cut1353, cut1389, cut1425, cut1463, cut1503, cut1535, cut1571, cut1641, cut1673, cut1709, cut1745, cut1791, cut1827, cut1863, cut1899, cut1937, cut1977, cut2009, cut2045, cut2083, cut2135, cut2169, cut2203, cut2241, cut2281, cut2313, cut2349, cut2387, cut2427, cut2459]
theorem rejectK : search 8 rowsK = false := by
  unfold search
  rw [← List.any_filter]
  have filtered : rowsK.sublists.filter
      (fun ws => decide (ws.length ≤ 8+1) && (cuts ws == -1)) = [rowsK] := by decide +kernel
  rw [filtered]
  change (optimized 8 3 rowsK || false) = false
  exact (Bool.or_false _).trans cut0

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem boundK (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = Fk x) : 8 < binaryCost gs :=
  bound_from_search rowsK rfl (by decide) rejectK (by decide +kernel) gs o hg he


def witness : Circuit :=
  ⟨[⟨.and, [1, 0]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [12, 0]⟩, ⟨.or, [13, 11]⟩], 14⟩

open PEqualNP.MetaComplexity

theorem upper : HasCircuitSize 6 Fk 9 := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel

theorem lower (t : ℕ) (h : HasCircuitSize 6 Fk t) : 9 ≤ t := by
  obtain ⟨⟨gs, o⟩, fits, size, computes⟩ := h
  have lb := boundK gs o (fun g hg => fits g hg) computes
  have cap : binaryCost gs ≤ gs.length := List.length_filter_le _ _
  change gs.length ≤ t at size
  omega

end PEqualNP.Outside.V_meta_71464__k9_aux

theorem PEqualNP.Outside.V_meta_71464__k9 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369895542385604608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369895542385604608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_71464__k9_aux.upper, PEqualNP.Outside.V_meta_71464__k9_aux.lower⟩
