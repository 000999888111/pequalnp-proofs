import Mathlib
import PEqualNP.Defs

-- The signed circuit search and witness are adapted from L_meta_15189.
namespace PEqualNP.Outside.V_meta_71362__k8_aux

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

abbrev W := BitVec 100

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 50 := ((x >>> 50) ^^^ x).setWidth 50
def cuts (ws : List W) : BitVec 50 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 50) ++ (0 : BitVec 50)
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

def differs (i : Fin 50) (w : W) : Prop :=
  w.getLsbD (50+i.val) ≠ w.getLsbD i.val

set_option maxRecDepth 100000 in
theorem ops_differs (i : Fin 50) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra fail
  have ha : ¬ differs i a := fun h => fail (.inl h)
  have hb : ¬ differs i b := fun h => fail (.inr h)
  apply hd
  unfold differs at ha hb
  have ha' : a.getLsbD (50 + i.val) = a.getLsbD i.val := Classical.byContradiction ha
  have hb' : b.getLsbD (50 + i.val) = b.getLsbD i.val := Classical.byContradiction hb
  have hi : 50+i.val < 100 := by omega
  have hi' : i.val < 100 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha', hb']

set_option maxRecDepth 100000 in
theorem cuts_spec (ws : List W) (i : Fin 50) :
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
  change (cuts ws)[j] = (BitVec.allOnes 50)[j]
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
  · change reachable av (BitVec.allOnes 100 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 100)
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

private def bit (k : Fin 100) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

set_option maxRecDepth 100000 in
private theorem read_bit (w : List W) (i : ℕ) (k : Fin 100) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 100) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change ((0 : BitVec 100))[k.val] = false; simp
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
  Nat.testBit 16764870103230627840 (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

theorem bound_from_search (inputs : List W) (width : inputs.length = 6)
    (nd : inputs.Nodup) (reject : search 7 inputs = false)
    (sample : ∀ k : Fin 100, Fk (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = Fk x) :
    7 < binaryCost gs := by
  by_contra hnot
  have low : binaryCost gs ≤ 7 := Nat.le_of_not_lt hnot
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 100) :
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
  exact Bool.noConfusion (reject.symm.trans (search_complete ht 7 inputs nd (lift low run)))

def rowsK : List W :=
  [(58120416229112 * 2 ^ 50 + 140722452299768 : W),
   (433387355029019 * 2 ^ 50 + 1000830458723903 : W),
   (795249939909485 * 2 ^ 50 + 1112463340670975 : W),
   (980796319453238 * 2 ^ 50 + 1121535955824703 : W),
   (1107998487276928 * 2 ^ 50 + 1125865551298496 : W),
   (1125865236725760 * 2 ^ 50 + 1125899902648320 : W)]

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


private def w0 : W := 58120416229112 * 2 ^ 50 + 140722452299768

private def w1 : W := 433387355029019 * 2 ^ 50 + 1000830458723903

private def w2 : W := 795249939909485 * 2 ^ 50 + 1112463340670975

private def w3 : W := 980796319453238 * 2 ^ 50 + 1121535955824703

private def w4 : W := 1107998487276928 * 2 ^ 50 + 1125865551298496

private def w5 : W := 1125865236725760 * 2 ^ 50 + 1125899902648320

private def s0 : State := (2, [w0, w1, w2, w3, w4, w5])

private def w6 : W := 34665936408 * 2 ^ 50 + 15653004181048

private def s1 : State := (0, [w6, w0, w1, w2, w3, w4, w5])

private def s2 : State := (0, [w0, w1, w2, w3, w4, w5])

private def s3 : State := (0, [w1, w0, w2, w3, w4, w5])

private def w7 : W := 0 * 2 ^ 50 + 15653004115968

private def s4 : State := (0, [w7, w0, w1, w2, w3, w4])

private def w8 : W := 34665936408 * 2 ^ 50 + 65080

private def s5 : State := (0, [w8, w0, w1, w2, w3, w4])

private def w9 : W := 491473105321723 * 2 ^ 50 + 1125899906842623

private def s6 : State := (0, [w9, w6, w2, w3, w4, w5])

private def w10 : W := 40235253785728 * 2 ^ 50 + 140703129141184

private def s7 : State := (0, [w10, w6, w1, w2, w3, w5])

private def w11 : W := 290276707962898 * 2 ^ 50 + 998390653055039

private def s8 : State := (0, [w11, w6, w0, w2, w4, w5])

private def s9 : State := (0, [w9, w0, w1, w2, w3, w4, w5])

private def w12 : W := 58085750292704 * 2 ^ 50 + 125069448118720

private def s10 : State := (0, [w12, w0, w1, w2, w3, w4, w5])

private def w13 : W := 433352689092611 * 2 ^ 50 + 985177454542855

private def s11 : State := (0, [w13, w0, w1, w2, w3, w4, w5])

private def w14 : W := 17884344549992 * 2 ^ 50 + 127285886128120

private def s12 : State := (0, [w14, w0, w2, w1, w3, w4, w5])

private def w15 : W := 835486011588605 * 2 ^ 50 + 1125899906842623

private def s13 : State := (0, [w15, w0, w2, w1, w3, w4, w5])

private def w16 : W := 40236071679120 * 2 ^ 50 + 13436566171648

private def s14 : State := (0, [w16, w0, w2, w1, w3, w4, w5])

private def w17 : W := 777365595359493 * 2 ^ 50 + 985177454542855

private def s15 : State := (0, [w17, w0, w2, w1, w3, w4, w5])

private def w18 : W := 57192590037040 * 2 ^ 50 + 136358501281848

private def s16 : State := (0, [w18, w0, w3, w1, w2, w4, w5])

private def w19 : W := 981724145645310 * 2 ^ 50 + 1125899906842623

private def s17 : State := (0, [w19, w0, w3, w1, w2, w4, w5])

private def w20 : W := 927826192072 * 2 ^ 50 + 4363951017920

private def s18 : State := (0, [w20, w0, w3, w1, w2, w4, w5])

private def w21 : W := 923603729416198 * 2 ^ 50 + 985177454542855

private def s19 : State := (0, [w21, w0, w3, w1, w2, w4, w5])

private def s20 : State := (1, [w10, w0, w1, w2, w3, w5])

private def s21 : State := (0, [w10, w0, w1, w2, w3, w5])

private def s22 : State := (0, [w0, w10, w1, w2, w3, w5])

private def w22 : W := 17885162443384 * 2 ^ 50 + 19323158584

private def s23 : State := (0, [w22, w10, w1, w2, w3, w5])

private def s24 : State := (0, [w22, w0, w1, w2, w3, w5])

private def s25 : State := (0, [w6, w1, w10, w2, w3, w5])

private def s26 : State := (0, [w13, w1, w10, w2, w3, w5])

private def w23 : W := 58085750079488 * 2 ^ 50 + 140722451775488

private def s27 : State := (1, [w23, w10, w1, w2, w3])

private def s28 : State := (0, [w23, w0, w10, w1, w2, w3])

private def s29 : State := (0, [w23, w5, w10, w1, w2, w3])

private def w24 : W := 34666149624 * 2 ^ 50 + 524280

private def s30 : State := (0, [w24, w0, w10, w1, w2, w3])

private def w25 : W := 1067779486646272 * 2 ^ 50 + 985177450872832

private def s31 : State := (0, [w25, w5, w10, w1, w2, w3])

private def s32 : State := (0, [w11, w1, w10, w0, w2, w5])

private def w26 : W := 143110647066121 * 2 ^ 50 + 2439805668864

private def s33 : State := (0, [w26, w1, w10, w0, w2, w5])

private def w27 : W := 433352687484928 * 2 ^ 50 + 1000830454988800

private def s34 : State := (0, [w27, w1, w10, w0, w2, w3])

private def w28 : W := 34667544091 * 2 ^ 50 + 3735103

private def s35 : State := (0, [w28, w1, w10, w0, w2, w3])

private def s36 : State := (0, [w10, w0, w4, w1, w2, w3, w5])

private def w29 : W := 1125883649720312 * 2 ^ 50 + 1125884874457080

private def s37 : State := (0, [w29, w0, w4, w1, w2, w3, w5])

private def s38 : State := (1, [w22, w0, w1, w2, w3, w5])

private def s39 : State := (0, [w22, w0, w4, w1, w2, w3, w5])

private def w30 : W := 1067763233491200 * 2 ^ 50 + 985162422157312

private def s40 : State := (0, [w30, w0, w4, w1, w2, w3, w5])

private def s41 : State := (1, [w23, w0, w1, w2, w3, w4])

private def s42 : State := (0, [w23, w0, w1, w2, w3, w4])

private def s43 : State := (0, [w0, w23, w1, w2, w3, w4])

private def s44 : State := (0, [w24, w23, w1, w2, w3, w4])

private def s45 : State := (0, [w24, w0, w1, w2, w3, w4])

private def s46 : State := (0, [w7, w1, w0, w2, w3, w4])

private def w31 : W := 433387355029019 * 2 ^ 50 + 985177454607935

private def s47 : State := (0, [w31, w1, w0, w2, w3, w4])

private def w32 : W := 981689748148278 * 2 ^ 50 + 1125899906838591

private def s48 : State := (0, [w32, w23, w0, w1, w2, w4])

private def w33 : W := 923603998068790 * 2 ^ 50 + 985177455063103

private def s49 : State := (0, [w33, w23, w0, w1, w2, w4])

private def s50 : State := (1, [w10, w23, w1, w2, w3])

private def s51 : State := (0, [w10, w0, w23, w1, w2, w3])

private def s52 : State := (0, [w10, w4, w23, w1, w2, w3])

private def s53 : State := (0, [w22, w0, w23, w1, w2, w3])

private def s54 : State := (0, [w30, w4, w23, w1, w2, w3])

private def s55 : State := (0, [w11, w1, w23, w0, w2, w4])

private def s56 : State := (0, [w26, w1, w23, w0, w2, w4])

private def s57 : State := (0, [w23, w0, w5, w1, w2, w3, w4])

private def w34 : W := 1125899902875384 * 2 ^ 50 + 1125899903172600

private def s58 : State := (0, [w34, w0, w5, w1, w2, w3, w4])

private def s59 : State := (1, [w24, w0, w1, w2, w3, w4])

private def s60 : State := (0, [w24, w0, w5, w1, w2, w3, w4])

private def s61 : State := (0, [w25, w0, w5, w1, w2, w3, w4])

private def w35 : W := 142938827393545 * 2 ^ 50 + 987393892552255

private def s62 : State := (0, [w35, w1, w2, w0, w3, w4, w5])

private def w36 : W := 1085698467544959 * 2 ^ 50 + 1125899906842623

private def s63 : State := (0, [w36, w1, w2, w0, w3, w4, w5])

private def w37 : W := 290448527635474 * 2 ^ 50 + 13436566171648

private def s64 : State := (0, [w37, w1, w2, w0, w3, w4, w5])

private def w38 : W := 652311112515940 * 2 ^ 50 + 125069448118720

private def s65 : State := (0, [w38, w1, w2, w0, w3, w4, w5])

private def s66 : State := (1, [w11, w1, w0, w2, w4, w5])

private def s67 : State := (0, [w11, w1, w0, w2, w4, w5])

private def s68 : State := (0, [w1, w11, w0, w2, w4, w5])

private def s69 : State := (0, [w26, w11, w0, w2, w4, w5])

private def s70 : State := (0, [w26, w1, w0, w2, w4, w5])

private def s71 : State := (0, [w6, w0, w11, w2, w4, w5])

private def s72 : State := (0, [w12, w0, w11, w2, w4, w5])

private def s73 : State := (1, [w27, w11, w0, w2, w4])

private def s74 : State := (0, [w27, w1, w11, w0, w2, w4])

private def s75 : State := (0, [w27, w5, w11, w0, w2, w4])

private def s76 : State := (0, [w28, w1, w11, w0, w2, w4])

private def w39 : W := 692512549240832 * 2 ^ 50 + 125069447659520

private def s77 : State := (0, [w39, w5, w11, w0, w2, w4])

private def s78 : State := (0, [w10, w0, w11, w1, w2, w5])

private def s79 : State := (0, [w22, w0, w11, w1, w2, w5])

private def s80 : State := (0, [w23, w0, w11, w1, w2, w4])

private def s81 : State := (0, [w24, w0, w11, w1, w2, w4])

private def s82 : State := (0, [w11, w1, w3, w0, w2, w4, w5])

private def w40 : W := 1123906966519359 * 2 ^ 50 + 1123975761493567

private def s83 : State := (0, [w40, w1, w3, w0, w2, w4, w5])

private def s84 : State := (1, [w26, w1, w0, w2, w4, w5])

private def s85 : State := (0, [w26, w1, w3, w0, w2, w4, w5])

private def w41 : W := 690519611490340 * 2 ^ 50 + 123145302769664

private def s86 : State := (0, [w41, w1, w3, w0, w2, w4, w5])

private def w42 : W := 433379381652480 * 2 ^ 50 + 1000796103179776

private def s87 : State := (0, [w42, w1, w4, w0, w2, w3, w5])

private def w43 : W := 1108006460653467 * 2 ^ 50 + 1125899906842623

private def s88 : State := (0, [w43, w1, w4, w0, w2, w3, w5])

private def w44 : W := 7973376539 * 2 ^ 50 + 34355544127

private def s89 : State := (0, [w44, w1, w4, w0, w2, w3, w5])

private def w45 : W := 674619105624448 * 2 ^ 50 + 125069448118720

private def s90 : State := (0, [w45, w1, w4, w0, w2, w3, w5])

private def s91 : State := (1, [w27, w1, w0, w2, w3, w4])

private def s92 : State := (0, [w27, w1, w0, w2, w3, w4])

private def s93 : State := (0, [w1, w27, w0, w2, w3, w4])

private def s94 : State := (0, [w28, w27, w0, w2, w3, w4])

private def s95 : State := (0, [w28, w1, w0, w2, w3, w4])

private def w46 : W := 58120416229112 * 2 ^ 50 + 125069448183800

private def s96 : State := (0, [w46, w0, w1, w2, w3, w4])

private def w47 : W := 1108006154464640 * 2 ^ 50 + 1125899906842560

private def s97 : State := (0, [w47, w27, w1, w0, w2, w3])

private def w48 : W := 674653466979712 * 2 ^ 50 + 125069451853760

private def s98 : State := (0, [w48, w27, w1, w0, w2, w3])

private def s99 : State := (1, [w11, w27, w0, w2, w4])

private def s100 : State := (0, [w11, w1, w27, w0, w2, w4])

private def s101 : State := (0, [w11, w3, w27, w0, w2, w4])

private def s102 : State := (0, [w26, w1, w27, w0, w2, w4])

private def s103 : State := (0, [w41, w3, w27, w0, w2, w4])

private def s104 : State := (0, [w10, w0, w27, w1, w2, w3])

private def s105 : State := (0, [w22, w0, w27, w1, w2, w3])

private def s106 : State := (0, [w27, w1, w5, w0, w2, w3, w4])

private def w49 : W := 1125899904269851 * 2 ^ 50 + 1125899906383423

private def s107 : State := (0, [w49, w1, w5, w0, w2, w3, w4])

private def s108 : State := (1, [w28, w1, w0, w2, w3, w4])

private def s109 : State := (0, [w28, w1, w5, w0, w2, w3, w4])

private def s110 : State := (0, [w39, w1, w5, w0, w2, w3, w4])

private def w50 : W := 650936655872036 * 2 ^ 50 + 1108339937181759

private def s111 : State := (0, [w50, w2, w3, w0, w1, w4, w5])

private def w51 : W := 1125109603490687 * 2 ^ 50 + 1125659359313919

private def s112 : State := (0, [w51, w2, w3, w0, w1, w4, w5])

private def w52 : W := 144313284037449 * 2 ^ 50 + 4123403489216

private def s113 : State := (0, [w52, w2, w3, w0, w1, w4, w5])

private def w53 : W := 329859663581202 * 2 ^ 50 + 13196018642944

private def s114 : State := (0, [w53, w2, w3, w0, w1, w4, w5])

private def w54 : W := 777354723723520 * 2 ^ 50 + 1112430893535168

private def s115 : State := (0, [w54, w2, w4, w0, w1, w3, w5])

private def w55 : W := 1125893703462893 * 2 ^ 50 + 1125897998434303

private def s116 : State := (0, [w55, w2, w4, w0, w1, w3, w5])

private def w56 : W := 17895216185965 * 2 ^ 50 + 32447135807

private def s117 : State := (0, [w56, w2, w4, w0, w1, w3, w5])

private def w57 : W := 330643763553408 * 2 ^ 50 + 13434657763328

private def s118 : State := (0, [w57, w2, w4, w0, w1, w3, w5])

private def w58 : W := 795249903403008 * 2 ^ 50 + 1112463336538112

private def s119 : State := (0, [w58, w2, w5, w0, w1, w3, w4])

private def w59 : W := 1125865273232237 * 2 ^ 50 + 1125899906781183

private def s120 : State := (0, [w59, w2, w5, w0, w1, w3, w4])

private def w60 : W := 36506477 * 2 ^ 50 + 4132863

private def s121 : State := (0, [w60, w2, w5, w0, w1, w3, w4])

private def w61 : W := 330615333322752 * 2 ^ 50 + 13436566110208

private def s122 : State := (0, [w61, w2, w5, w0, w1, w3, w4])

private def w62 : W := 963172189519872 * 2 ^ 50 + 1121501864521728

private def s123 : State := (0, [w62, w3, w4, w0, w1, w2, w5])

private def w63 : W := 1125622617210294 * 2 ^ 50 + 1125899642601471

private def s124 : State := (0, [w63, w3, w4, w0, w1, w2, w5])

private def w64 : W := 17624129933366 * 2 ^ 50 + 34091302975

private def s125 : State := (0, [w64, w3, w4, w0, w1, w2, w5])

private def w65 : W := 144826297757056 * 2 ^ 50 + 4363686776768

private def s126 : State := (0, [w65, w3, w4, w0, w1, w2, w5])

private def w66 : W := 980796047360000 * 2 ^ 50 + 1121535951634432

private def s127 : State := (0, [w66, w3, w5, w0, w1, w2, w4])

private def w67 : W := 1125865508818998 * 2 ^ 50 + 1125899906838591

private def s128 : State := (0, [w67, w3, w5, w0, w1, w2, w4])

private def w68 : W := 272093238 * 2 ^ 50 + 4190271

private def s129 : State := (0, [w68, w3, w5, w0, w1, w2, w4])

private def w69 : W := 145069189365760 * 2 ^ 50 + 4363951013888

private def s130 : State := (0, [w69, w3, w5, w0, w1, w2, w4])

private def w70 : W := 1107964123414528 * 2 ^ 50 + 1125865547104256

private def s131 : State := (0, [w70, w4, w5, w0, w1, w2, w3])

private def w71 : W := 1125899600588160 * 2 ^ 50 + 1125899906842560

private def s132 : State := (0, [w71, w4, w5, w0, w1, w2, w3])

private def w72 : W := 34363862400 * 2 ^ 50 + 4194240

private def s133 : State := (0, [w72, w4, w5, w0, w1, w2, w3])

private def w73 : W := 17901113311232 * 2 ^ 50 + 34355544064

private def s134 : State := (0, [w73, w4, w5, w0, w1, w2, w3])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut2 : optimized 5 s2.1 s2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut3 : optimized 5 s3.1 s3.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut4 : optimized 5 s4.1 s4.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut5 : optimized 5 s5.1 s5.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut6 : optimized 5 s6.1 s6.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut7 : optimized 5 s7.1 s7.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut8 : optimized 5 s8.1 s8.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut1 : optimized 6 s1.1 s1.2 = false := by
  apply reject_of_children (k := 5) (layer := [s2, s3, s4, s5, s6, s7, s8]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut2, cut3, cut4, cut5, cut6, cut7, cut8]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut9 : optimized 6 s9.1 s9.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut10 : optimized 6 s10.1 s10.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut11 : optimized 6 s11.1 s11.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut12 : optimized 6 s12.1 s12.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut13 : optimized 6 s13.1 s13.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut14 : optimized 6 s14.1 s14.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut15 : optimized 6 s15.1 s15.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut16 : optimized 6 s16.1 s16.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut17 : optimized 6 s17.1 s17.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut18 : optimized 6 s18.1 s18.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut19 : optimized 6 s19.1 s19.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut21 : optimized 5 s21.1 s21.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut22 : optimized 5 s22.1 s22.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut23 : optimized 5 s23.1 s23.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut24 : optimized 5 s24.1 s24.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut25 : optimized 5 s25.1 s25.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut26 : optimized 5 s26.1 s26.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut27 : optimized 5 s27.1 s27.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut28 : optimized 5 s28.1 s28.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut29 : optimized 5 s29.1 s29.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut30 : optimized 5 s30.1 s30.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut31 : optimized 5 s31.1 s31.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut32 : optimized 5 s32.1 s32.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut33 : optimized 5 s33.1 s33.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut34 : optimized 5 s34.1 s34.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut35 : optimized 5 s35.1 s35.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut20 : optimized 6 s20.1 s20.2 = false := by
  apply reject_of_children (k := 5) (layer := [s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut21, cut22, cut23, cut24, cut25, cut26, cut27, cut28, cut29, cut30, cut31, cut32, cut33, cut34, cut35]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut36 : optimized 6 s36.1 s36.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut37 : optimized 6 s37.1 s37.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut38 : optimized 6 s38.1 s38.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut39 : optimized 6 s39.1 s39.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut40 : optimized 6 s40.1 s40.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut42 : optimized 5 s42.1 s42.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut43 : optimized 5 s43.1 s43.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut44 : optimized 5 s44.1 s44.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut45 : optimized 5 s45.1 s45.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut46 : optimized 5 s46.1 s46.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut47 : optimized 5 s47.1 s47.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut48 : optimized 5 s48.1 s48.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut49 : optimized 5 s49.1 s49.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut50 : optimized 5 s50.1 s50.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut51 : optimized 5 s51.1 s51.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut52 : optimized 5 s52.1 s52.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut53 : optimized 5 s53.1 s53.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut54 : optimized 5 s54.1 s54.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut55 : optimized 5 s55.1 s55.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut56 : optimized 5 s56.1 s56.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut41 : optimized 6 s41.1 s41.2 = false := by
  apply reject_of_children (k := 5) (layer := [s42, s43, s44, s45, s46, s47, s48, s49, s50, s51, s52, s53, s54, s55, s56]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut42, cut43, cut44, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55, cut56]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut57 : optimized 6 s57.1 s57.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut58 : optimized 6 s58.1 s58.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut59 : optimized 6 s59.1 s59.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut60 : optimized 6 s60.1 s60.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut61 : optimized 6 s61.1 s61.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut62 : optimized 6 s62.1 s62.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut63 : optimized 6 s63.1 s63.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut64 : optimized 6 s64.1 s64.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut65 : optimized 6 s65.1 s65.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut67 : optimized 5 s67.1 s67.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut68 : optimized 5 s68.1 s68.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut69 : optimized 5 s69.1 s69.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut70 : optimized 5 s70.1 s70.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut71 : optimized 5 s71.1 s71.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut72 : optimized 5 s72.1 s72.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut73 : optimized 5 s73.1 s73.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut74 : optimized 5 s74.1 s74.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut75 : optimized 5 s75.1 s75.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut76 : optimized 5 s76.1 s76.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut77 : optimized 5 s77.1 s77.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut78 : optimized 5 s78.1 s78.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut79 : optimized 5 s79.1 s79.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut80 : optimized 5 s80.1 s80.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut81 : optimized 5 s81.1 s81.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut66 : optimized 6 s66.1 s66.2 = false := by
  apply reject_of_children (k := 5) (layer := [s67, s68, s69, s70, s71, s72, s73, s74, s75, s76, s77, s78, s79, s80, s81]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut67, cut68, cut69, cut70, cut71, cut72, cut73, cut74, cut75, cut76, cut77, cut78, cut79, cut80, cut81]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut82 : optimized 6 s82.1 s82.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut83 : optimized 6 s83.1 s83.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut84 : optimized 6 s84.1 s84.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut85 : optimized 6 s85.1 s85.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut86 : optimized 6 s86.1 s86.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut87 : optimized 6 s87.1 s87.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut88 : optimized 6 s88.1 s88.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut89 : optimized 6 s89.1 s89.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut90 : optimized 6 s90.1 s90.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut92 : optimized 5 s92.1 s92.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut93 : optimized 5 s93.1 s93.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut94 : optimized 5 s94.1 s94.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut95 : optimized 5 s95.1 s95.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut96 : optimized 5 s96.1 s96.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut97 : optimized 5 s97.1 s97.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut98 : optimized 5 s98.1 s98.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut99 : optimized 5 s99.1 s99.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut100 : optimized 5 s100.1 s100.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut101 : optimized 5 s101.1 s101.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut102 : optimized 5 s102.1 s102.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut103 : optimized 5 s103.1 s103.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut104 : optimized 5 s104.1 s104.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut105 : optimized 5 s105.1 s105.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut91 : optimized 6 s91.1 s91.2 = false := by
  apply reject_of_children (k := 5) (layer := [s92, s93, s94, s95, s4, s96, s97, s98, s99, s100, s101, s102, s103, s104, s105]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut92, cut93, cut94, cut95, cut4, cut96, cut97, cut98, cut99, cut100, cut101, cut102, cut103, cut104, cut105]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut106 : optimized 6 s106.1 s106.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut107 : optimized 6 s107.1 s107.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut108 : optimized 6 s108.1 s108.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut109 : optimized 6 s109.1 s109.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut110 : optimized 6 s110.1 s110.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut111 : optimized 6 s111.1 s111.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut112 : optimized 6 s112.1 s112.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut113 : optimized 6 s113.1 s113.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut114 : optimized 6 s114.1 s114.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut115 : optimized 6 s115.1 s115.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut116 : optimized 6 s116.1 s116.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut117 : optimized 6 s117.1 s117.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut118 : optimized 6 s118.1 s118.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut119 : optimized 6 s119.1 s119.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut120 : optimized 6 s120.1 s120.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut121 : optimized 6 s121.1 s121.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut122 : optimized 6 s122.1 s122.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut123 : optimized 6 s123.1 s123.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut124 : optimized 6 s124.1 s124.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut125 : optimized 6 s125.1 s125.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut126 : optimized 6 s126.1 s126.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut127 : optimized 6 s127.1 s127.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut128 : optimized 6 s128.1 s128.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut129 : optimized 6 s129.1 s129.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut130 : optimized 6 s130.1 s130.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut131 : optimized 6 s131.1 s131.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut132 : optimized 6 s132.1 s132.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut133 : optimized 6 s133.1 s133.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut134 : optimized 6 s134.1 s134.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cut0 : optimized 7 s0.1 s0.2 = false := by
  apply reject_of_children (k := 6) (layer := [s1, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s36, s37, s38, s39, s40, s41, s57, s58, s59, s60, s61, s62, s63, s64, s65, s66, s82, s83, s84, s85, s86, s87, s88, s89, s90, s91, s106, s107, s108, s109, s110, s111, s112, s113, s114, s115, s116, s117, s118, s119, s120, s121, s122, s123, s124, s125, s126, s127, s128, s129, s130, s131, s132, s133, s134]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut1, cut9, cut10, cut11, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19, cut20, cut36, cut37, cut38, cut39, cut40, cut41, cut57, cut58, cut59, cut60, cut61, cut62, cut63, cut64, cut65, cut66, cut82, cut83, cut84, cut85, cut86, cut87, cut88, cut89, cut90, cut91, cut106, cut107, cut108, cut109, cut110, cut111, cut112, cut113, cut114, cut115, cut116, cut117, cut118, cut119, cut120, cut121, cut122, cut123, cut124, cut125, cut126, cut127, cut128, cut129, cut130, cut131, cut132, cut133, cut134]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem rejectK : search 7 rowsK = false := by
  unfold search
  rw [← List.any_filter]
  have filtered : rowsK.sublists.filter
      (fun ws => decide (ws.length ≤ 7+1) && (cuts ws == -1)) = [rowsK] := by decide +kernel
  rw [filtered]
  change (optimized 7 2 rowsK || false) = false
  exact (Bool.or_false _).trans cut0

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem boundK (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = Fk x) : 7 < binaryCost gs :=
  bound_from_search rowsK rfl (by decide) rejectK (by decide +kernel) gs o hg he


def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [9, 12]⟩], 13⟩

open PEqualNP.MetaComplexity

theorem upper : HasCircuitSize 6 Fk 8 := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel

theorem lower (t : ℕ) (h : HasCircuitSize 6 Fk t) : 8 ≤ t := by
  obtain ⟨⟨gs, o⟩, fits, size, computes⟩ := h
  have lb := boundK gs o (fun g hg => fits g hg) computes
  have cap : binaryCost gs ≤ gs.length := List.length_filter_le _ _
  change gs.length ≤ t at size
  omega

end PEqualNP.Outside.V_meta_71362__k8_aux

theorem PEqualNP.Outside.V_meta_71362__k8 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16764870103230627840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16764870103230627840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_71362__k8_aux.upper, PEqualNP.Outside.V_meta_71362__k8_aux.lower⟩
