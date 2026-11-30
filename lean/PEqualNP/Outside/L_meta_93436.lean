import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93436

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

abbrev W := BitVec 96
def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 48 := ((x >>> 48) ^^^ x).setWidth 48
def cuts (ws : List W) : BitVec 48 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 48) ++ (0 : BitVec 48)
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

def differs (i : Fin 48) (w : W) : Prop :=
  w.getLsbD (48+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 48) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 48+i.val < 96 := by omega
  have hi' : i.val < 96 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 48) :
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
  change (cuts ws)[j] = (BitVec.allOnes 48)[j]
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

def insertW (v : W) : List W → List W
  | [] => [v]
  | x :: xs => if v ≤ x then v :: x :: xs else x :: insertW v xs

def ordered (ws : List W) := ws.foldr insertW []

theorem insertW_perm (v : W) (ws : List W) : (insertW v ws).Perm (v :: ws) := by
  induction ws with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [insertW]
    split
    · exact .refl _
    · exact (ih.cons x).trans (.swap _ _ _)

theorem ordered_perm (ws : List W) : (ordered ws).Perm ws := by
  induction ws with
  | nil => exact .refl _
  | cons x xs ih => exact (insertW_perm x (ordered xs)).trans (ih.cons x)

def children (k : ℕ) (ws : List W) : List (List W) := (pairs ws).flatMap fun (a,b,r) =>
  (ops a b).flatMap fun z =>
    (keepChoices a b r).filterMap fun kept =>
      if kept.length ≤ k ∧ cuts (z :: kept) = -1 then some (ordered (z :: kept)) else none

def earlier : List W → List W → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: l, b :: r => if a = b then earlier l r else decide (a.toNat < b.toNat)

def containsKey (q : List W) : BinaryTree (List W) → Bool
  | .nil => false
  | .node a l r => if q = a then true else if earlier q a then containsKey q l else containsKey q r

def everyKey (f : List W → Bool) : BinaryTree (List W) → Bool
  | .nil => true
  | .node a l r => f a && everyKey f l && everyKey f r

theorem every_at {f : List W → Bool} {q : List W} (tr : BinaryTree (List W))
    (ha : everyKey f tr = true) (hm : containsKey q tr = true) : f q = true := by
  induction tr with
  | nil => contradiction
  | node a l r il ir =>
    simp only [everyKey,Bool.and_eq_true] at ha
    simp only [containsKey] at hm
    split at hm
    next e => simpa [e] using ha.1.1
    next e =>
      split at hm
      · exact il ha.1.2 hm
      · exact ir ha.2 hm

def Closed (k : Nat) (tr : BinaryTree (List W)) : Prop :=
  ∀ (g : W), g = goal ∨ g = ~~~goal → ∀ ws : List W,
    ws.Nodup → ws.length ≤ 9 → containsKey ws tr = true → ¬ live basicOps g k ws.toFinset

def doneTest (s : List W) : Bool := s == [goal] || s == [~~~goal]

theorem closed_nil (tr : BinaryTree (List W)) (hc : everyKey (fun q => !doneTest q) tr = true) :
    Closed 0 tr := by
  intro g hg ws hn hl hm h
  have hy := every_at tr hc hm
  have eq := singleton_list hn h
  rcases hg with rfl | rfl <;> simp [eq,doneTest] at hy

def rowOK (k : Nat) (tr : BinaryTree (List W)) (ws : List W) :=
  !doneTest ws && (children k ws).all (fun child => containsKey child tr)

theorem perm_set {u v : List W} (p : u.Perm v) : u.toFinset = v.toFinset := by
  ext a
  simpa only [List.mem_toFinset] using (p.mem_iff : a ∈ u ↔ a ∈ v)

theorem closed_next (k : Nat) (hk : k < 9) (tr next : BinaryTree (List W))
    (hnext : Closed k next) (hc : everyKey (rowOK k next) tr = true) :
    Closed (k+1) tr := by
  intro g hg ws hn hl hm h
  have hy := every_at tr hc hm
  simp only [rowOK,Bool.and_eq_true,List.all_eq_true] at hy
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · have eq := singleton_list hn done
    rcases hg with rfl | rfl <;> simp [eq,doneTest] at hy
  · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have go {a b : W} (hp : ws.Perm (a :: b :: r)) (hmem : (a,b,r) ∈ pairs ws)
        (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) : False := by
      obtain ⟨kept, hkeep, hnk, hfin⟩ := recover_kept hp hn hset
      have hznew : z ∉ kept := by
        intro hu
        apply hout
        rw [hset]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
      have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
      have hraw : live basicOps g k (z :: kept).toFinset := by simpa [hfin] using tail
      have hc := live_card hraw
      rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
      have hp' := ordered_perm (z :: kept)
      have mem : ordered (z :: kept) ∈ children k ws := by
        apply List.mem_flatMap.mpr
        refine ⟨(a,b,r),hmem,List.mem_flatMap.mpr ⟨z,List.mem_toFinset.mp hop,?_⟩⟩
        exact List.mem_filterMap.mpr ⟨kept,hkeep,by simp [show kept.length ≤ k by omega,cuts_full hg hraw]⟩
      have sz : (ordered (z :: kept)).length ≤ 9 := by rw [hp'.length_eq]; simp only [List.length_cons]; omega
      apply hnext g hg _ (hp'.nodup_iff.mpr hnd) sz (hy.2 _ mem)
      rwa [perm_set hp']
    rcases hm with direct | swap
    · exact go hp direct hs hz
    · exact go (hp.trans (.swap _ _ _)) swap (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)

def startOK (n : Nat) (tr : BinaryTree (List W)) (ws : List W) : Bool :=
  !(decide (ws.length ≤ n+1) && (cuts ws == -1)) || containsKey (ordered ws) tr

theorem no_build (n : Nat) (tr : BinaryTree (List W)) (ins : List W) (nd : ins.Nodup)
    (small : ins.length ≤ 9) (hc : Closed n tr) (hi : ins.sublists.all (startOK n tr) = true)
    (g : W) (hg : g = goal ∨ g = ~~~goal) : ¬ build basicOps g n ins.toFinset := by
  intro hb
  classical
  obtain ⟨s,hs,hl⟩ := compress hb
  let ws := ins.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd := nd.filter (fun u => decide (u ∈ s))
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have size := live_card hl'
  rw [List.toFinset_card_of_nodup (show ws.Nodup from hnd)] at size
  have sub : ws.Sublist ins := List.filter_sublist ..
  have key := List.all_eq_true.mp hi ws (List.mem_sublists.mpr sub)
  have perm := ordered_perm ws
  apply hc g hg (ordered ws) (perm.nodup_iff.mpr hnd) (by rw [perm.length_eq]; exact sub.length_le.trans small) ?_
  · rwa [perm_set perm]
  · simpa [startOK,size,cuts_full hg hl'] using key

open PEqualNP.CircuitLowerBounds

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
  · change reachable av (BitVec.allOnes 96 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 96)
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

private def bit (k : Fin 96) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 96) :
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

theorem evalAnd (xs : List Bool) : GateOp.and.eval xs = xs.all id := rfl
theorem evalOr (xs : List Bool) : GateOp.or.eval xs = xs.any id := rfl
theorem evalNot (xs : List Bool) : GateOp.not.eval xs = !(xs.headD false) := rfl

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 96) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> try simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#96)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, evalAnd, evalOr, evalNot, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      BitVec.getElem_zero,bit0,Bool.not_false] <;> rfl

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
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> try simp at cap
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
    · exact ⟨t, .inr (by rw [eq, BitVec.not_not]), ht⟩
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
theorem bound_from_search (T n : ℕ) (ins : List W) (nd : ins.Nodup)
    (row : ∀ j : Fin 96, Nat.testBit T (∑ i : Fin 6, if (ins.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val])
    (width : ins.length = 6) (rejection : ∀ z, z = goal ∨ z = ~~~goal → ¬ build basicOps z n ins.toFinset)
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) =
      Nat.testBit T (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0)) : n < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ ins, holds ins.toFinset u := fun u hu =>
    .inr (.inr ⟨u,List.mem_toFinset.mpr hu,.inl rfl⟩)
  have evaluate (k : Fin 96) :
      (gs.foldl step (ins.map (bit k))).getD o false = bit k goal := by
    let x (i : Fin 6) : Bool := bit k (ins.getD i.val 0)
    have same : List.ofFn x = ins.map (bit k) := by
      apply List.ext_getElem
      · simp [width]
      · intro i hi hj
        have hlt : i < ins.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (ins.map (bit k)) = bit k goal
    rw [← same, he]
    exact row k
  obtain ⟨t,ht,run⟩ := compile gs o hg ins ins.toFinset init evaluate
  have lift {a b : ℕ} (h : a ≤ b) (hr : build basicOps t a ins.toFinset) : build basicOps t b ins.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact rejection t ht (lift low run)

theorem replace (T m : ℕ) (ins : List W) (nd : ins.Nodup)
    (row : ∀ j : Fin 96, Nat.testBit T (∑ i : Fin 6, if (ins.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val])
    (width : ins.length = 6) (rejection : ∀ z, z = goal ∨ z = ~~~goal → ¬ build basicOps z (m-2) ins.toFinset)
    (upper : ∃ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
      ∧ gs.length = m ∧ ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) =
        Nat.testBit T (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0))
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) =
      Nat.testBit T (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0)) :
    ∃ (ds : List Gate) (p : ℕ), (∀ g ∈ ds, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
      ∧ ds.length ≤ gs.length ∧ ∀ x : Fin 6 → Bool, Circuit.eval ⟨ds,p⟩ (List.ofFn x) =
        Nat.testBit T (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0) := by
  by_cases present : ∃ g ∈ gs, g.op = .not
  · obtain ⟨g,hm,hn⟩ := present
    have cut : binaryCost gs < gs.length := (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr ⟨g,hm,by simp [isBinary, hn]⟩
    have b := bound_from_search T (m-2) ins nd row width rejection gs o hg he
    obtain ⟨ds,p,ok,size,ev⟩ := upper
    exact ⟨ds,p,ok,by omega,ev⟩
  · refine ⟨gs,o,?_,le_rfl,he⟩
    intro g hm
    obtain ⟨hop,cap⟩ := hg g hm
    exact ⟨hop.elim Or.inl (fun h => h.elim Or.inr (fun eq => (present ⟨g,hm,eq⟩).elim)),cap⟩

def v0 : W := 0xfffffffe1ff0ae773bb61b6
def v1 : W := 0xf3087c3fffffe3086c36dd6d
def v2 : W := 0xfc0f87c3ffffdc0e8741badb
def v3 : W := 0xfff007fc7e38bfd006ec7638
def v4 : W := 0xfffff8007fc07fbdd8006fc0
def v5 : W := 0xffffffff8000f57bbddf8000
def v6 : W := 0xf07fbfc00003f06eb7767b6
def v7 : W := 0xfffffffe1ff0063319b0000
def v8 : W := 0x7fff0a8442207dff
def v9 : W := 0xfcf783c01e00e9ef1f8dbcdb
def v10 : W := 0x61ff0a84422061b6
def v11 : W := 0xf00ff8039fc7b5377557178e
def v12 : W := 0xcf7843f803f9cb5b436b2ad
def v13 : W := 0x3f07fc3803fa3b35f41d51b
def v14 : W := 0xffffc01f8c06ddeec19f8
def v15 : W := 0x3ff803f81c763de81adcce3
def v16 : W := 0xcf87bc381c75cd86adaab55
def v17 : W := 0xf00007ff9e3f755aabbb0e76
def v18 : W := 0x7fff0a8442206ff6
def v19 : W := 0xf3f0783c1e00d6e9f4fadb6d
def v20 : W := 0x7ff80a8442207ff8
def v21 : W := 0x7fff0a8442207bff
def v22 : W := 0x7fff0a84422077be
def v23 : W := 0x7ff803f804227fb903f
def v24 : W := 0x7ff803f804225ff902d
def v25 : W := 0xcf783c07fff1673d1e95d6d
def v26 : W := 0x7ff8038804227ff9038
def v27 : W := 0xff803fe384aabbb33f638
def v28 : W := 0x3e1ff0a86633361b6
def v29 : W := 0xfff000007e003f9000006600
def v30 : W := 0x7ff803f804225df9009
def v31 : W := 0x7ff803f804227df901b
def v32 : W := 0x3f0783c7fff29753a9e3adb
def v33 : W := 0x7ff803f804227bf903f
def v34 : W := 0x7ffffc08ac665dfefc0
def v35 : W := 0xff80381c0402ff91389c0
def v36 : W := 0x7ff803f804227ff103e
def v37 : W := 0xfff007fc7e00bfd004cc6600
def v38 : W := 0xff80381c7402bf9138945
def v39 : W := 0xff80381c7402bb9138841
def v40 : W := 0x3087c3fe1ff020060324124
def v41 : W := 0xfffffff80000063319b0000
def v42 : W := 0xfffff8007fc06bad58006dc0
def v43 : W := 0xfffffffc0000f5799ccc0000
def v44 : W := 0xfffff8007e007fb998006600
def v45 : W := 0xff80381c7402ff11389c7
def v46 : W := 0xff80381c7402fb91388c3
def v47 : W := 0xff80381c7402ff91309c6
def v48 : W := 0xfff007fc7e38a34004ac5428
def v49 : W := 0xfc0f87c3ffffc00a05019849
def v50 : W := 0xfc0f87c3ffffc80e0701b8db
def v51 : W := 0xfffff8007fc0632958004d40
def v52 : W := 0xfff007fc7e38abc006ac7438
def v53 : W := 0xffffffff9e00e16b3d9f9c49
def v54 : W := 0xffffffff8000e16b3d9f8000
def v55 : W := 0x3f0783c000023f170be4524
def v56 : W := 0x3f0783c0000237178be4524
def v57 : W := 0xffffffffffffc06b359b9849
def v58 : W := 0x3f0783c000023e178be4524
def v59 : W := 0xcf783c000001c7793c92292
def v60 : W := 0x3f0783c000023f178ba4524
def v61 : W := 0xff80381c7402f791389c7
def v62 : W := 0xc0f87c3e1ff080603012092
def v63 : W := 0xfffff8007fc05c2d90002ac0
def v64 : W := 0xfff007fc7e38bd5006cc3218
def v65 : W := 0xf3087c3fffffe1082c169849
def v66 : W := 0xfffff8007fc07d3d98002ac0
def v67 : W := 0xf00000001e00f5188c449a49
def v68 : W := 0xf3087c3fffffc2086432d96d
def v69 : W := 0xf3087c3fffffc00824129849
def v70 : W := 0xfff007fc7e389ec006e87238
def v71 : W := 0xfff007fc7e389c4006c83218
def v72 : W := 0xfffff8007fc05eadd0006bc0
def v73 : W := 0xffffffff8000d46bb5db8000
def v74 : W := 0xcf783c000001cf713c92292
def v75 : W := 0xffffffff9e00d46bb5db9a49
def v76 : W := 0xcf783c000001ce793c92292
def v77 : W := 0xfffffffe1ff026371bb4124
def v78 : W := 0xcf783c000001cf793892292
def v79 : W := 0xff007fc0000004000880000
def v80 : W := 0xfffff8007e003fb110006600
def v81 : W := 0xf00000001e00f5188c449c49
def v82 : W := 0xfffff8007fc07739d8004d40
def v83 : W := 0xfff007fc7e38b75004ec5428
def v84 : W := 0xff7fbfc00003573b9df0000
def v85 : W := 0xf0fffffe1ff0a06633361b6
def v86 : W := 0xf0080403ffffc00804009849
def v87 : W := 0xfffffffffffff57bbddf9849
def v88 : W := 0xff007fc60380ac002a86030
def v89 : W := 0xfc0f87c3ffff9c060741329a
def v90 : W := 0xffffffff8000b57335df0000
def v91 : W := 0xf3087c3fffffa3006436552c
def v92 : W := 0xfffff8007fc03fb550006780
def v93 : W := 0xffff80061c00aa550006180
def v94 : W := 0xf3087c3fffff630868324d64
def v95 : W := 0xfff87ffe1ff0ac603a960b2
def v96 : W := 0xfc0007c07e389c0006403218
def v97 : W := 0xff87fffe1ff0ac062ba6134
def v98 : W := 0xf300043c7e38a30004245428
def v99 : W := 0xffff8000000002110000000
def v100 : W := 0xfff007fc7e003fd000886600
def v101 : W := 0xfc0f87c3ffff5c0e83012ad2
def v102 : W := 0xfc0f87c3ffffd40a85419849
def v103 : W := 0xfffffffe1ff0867339b2092
def v104 : W := 0xfffffff80001473b1db0000
def v105 : W := 0xffffc3fe1ff0aa5703261a4
def v106 : W := 0xf30878007fc0630848004d40
def v107 : W := 0xfff007fc7e383fd002a86630
def v108 : W := 0xffffffff8000757bb99b0000
def v109 : W := 0xffffffc0000006110880000
def v110 : W := 0xfffffc3e1ff0aa753016192
def v111 : W := 0xfc0f80007fc05c0c80002ac0
def v112 : W := 0xfc0f87c3ffff1c0603012292
def v113 : W := 0xf3087c3fffff230060324524
def v114 : W := 0xfff007fc7fffbfd446ec77be
def v115 : W := 0xfffff8007fff7fbdda206ff6
def v116 : W := 0xfffffff9e000063319b1a49
def v117 : W := 0xfffffff8000406bb99b8000
def v118 : W := 0xfffffff80002173399f0000
def v119 : W := 0xfffffff8000806335df8000
def v120 : W := 0xff0fffffffffff0eef77ffff
def v121 : W := 0xfffffff9e000063319b1c49
def v122 : W := 0xfff007fc7e38b55004cc1008
def v123 : W := 0xfffff8007fc0753998000840
def v124 : W := 0xf3087c3f8000e1082c168000
def v125 : W := 0xfc0f87c38000d40a85418000
def v126 : W := 0xf3087c3f9e00e1082c169c49
def v127 : W := 0xfc0f87c39e00d40a85419a49
def v128 : W := 0xf0f80403ffffc0e914889849
def v129 : W := 0xf00ff803fe38bfb337777638
def v130 : W := 0xf00007ffffc07fdee99b6fc0
def v131 : W := 0xf0f80403ffffc07914889849
def v132 : W := 0xf3087bc07fc0634a4b894d52
def v133 : W := 0xf307843c7e38a327152554aa
def v134 : W := 0xfc0f803c7fc05c4ca0ba2ae4
def v135 : W := 0xf3087c3f9e00e98c2e16bcdb
def v136 : W := 0xfc007fc07e389c217652331c
def v137 : W := 0xf3f0783c7fffdc6db6dabadb
def v138 : W := 0xfffffffc0000757998880000
def v139 : W := 0xfc0f87c39e00d68ac561db6d
def v140 : W := 0xfffffffc0000b57114cc0000
def v141 : W := 0xfffffffc1e00f5799ccc1e48
def v142 : W := 0xfffffffc0000f5799ccc8000
def v143 : W := 0xfff007fc1e00b55004cc1608
def v144 : W := 0xfff007fc01c0b55444cc09c0
def v145 : W := 0xfff007fc0000b55004cc0000
def v146 : W := 0xfffff8007e00773998004400
def v147 : W := 0xfffff8001e00753998000600
def v148 : W := 0xfff00003fe073f9221136606
def v149 : W := 0xfffff8007e007d3998002200
def v150 : W := 0xfff007fc1e00b55004cc1408
def v151 : W := 0xfffff8001e00753998000c40
def v152 : W := 0xfff007fc1e00b55004cc0600
def v153 : W := 0xfffff8001e00753998000e40
def v154 : W := 0xfffff8000000753998000000
def v155 : W := 0xfff007fc1e00b55004cc1208
def v156 : W := 0xfffff8001e00753998000a40
def v157 : W := 0xfff007fc7e00b75004cc4400
def v158 : W := 0xfff007fc1fc7b55444cc178e
def v159 : W := 0xfffff8007e007fb998006e40
def v160 : W := 0xfff007fc7e00bd5004cc2200
def v161 : W := 0xfffff8001e3f75399a200e76
def v162 : W := 0xfff007fc7e00bfd004cc7608
def v163 : W := 0xfffff800003875399a201038
def v164 : W := 0xf000000061ffff9cce64e1b6
def v165 : W := 0xfcf783c07fffe36b5daddd6d
def v166 : W := 0xffffffff9e00f57bbddf8e40
def v167 : W := 0xffffffff9e00f57bbddf9a49
def v168 : W := 0xffffffff9e00f57bbddf9608
def v169 : W := 0xffffffff9e00f57bbddf9c49
def v170 : W := 0xfff00003fe003f922113e600
def v171 : W := 0x7c3803f80020741901b
def v172 : W := 0x3f07800000023b158004500
def v173 : W := 0x60380a8002206030
def v174 : W := 0x1c00004400009c0
def v175 : W := 0xa84422061b6
def v176 : W := 0x88402002092
def v177 : W := 0x28040204124
def v178 : W := 0x3f000002200036
def v179 : W := 0x38000002201038
def v180 : W := 0x1e00000000001c49
def v181 : W := 0x1e00000000001a49
def v182 : W := 0x1c7000440000186
def v183 : W := 0x61ff020040204124
def v184 : W := 0xf3087c3fffffeb8c6e36fdff
def v185 : W := 0x61f80a84422061b0
def v186 : W := 0x61c00a8440006180
def v187 : W := 0x61ff080402002092
def v188 : W := 0xfc0f87c3ffffde8ec761fbff
def v189 : W := 0x43f803f80002436902d
def v190 : W := 0xcf7800000001cb590002280
def v191 : W := 0x7ff803f004223bb0036
def v192 : W := 0xf00000001e00751888000e40
def v193 : W := 0x7fc0038804006ec1038
def v194 : W := 0xff80001c0402dd80009c0
def v195 : W := 0x8780381c7400868128945
def v196 : W := 0xcf003c000001cd002c82210
def v197 : W := 0xf800381c7400e810188c3
def v198 : W := 0x3f0003c000023d000ac4420
def v199 : W := 0xff80381c7002771130186
def v200 : W := 0xf00000001e00b51004441608
def v201 : W := 0xffffffffffffebef7fbffdff
def v202 : W := 0x300783c0000230068364524
def v203 : W := 0xc0783c000001c0683412292
def v204 : W := 0x3f0783c000002e170ba4124
def v205 : W := 0xf00000001e00d40884409a49
def v206 : W := 0xfffffffe1c00ae7719b6180
def v207 : W := 0xffffffffffff7ffffbbb6ff6
def v208 : W := 0xcf783c0000008e713892092
def v209 : W := 0xf00000001e00e1080c049c49
def v210 : W := 0xffffffffffffdeeff7fbfbff
def v211 : W := 0xffffffffffffbff777ff77be
def v212 : W := 0xfffffff800002e371bb4124
def v213 : W := 0xfffffff81c70067719b0186
def v214 : W := 0xfffffff803f006333bb0036
def v215 : W := 0xfffffff800008e7339b2092
def v216 : W := 0xfffffffe0380ae333bb6030
def v217 : W := 0xffff87ffffffffde87edfefb
def v218 : W := 0xfffffc3fffffffbdfc36ffed
def v219 : W := 0xfff87fffffffffd86efeff7d
def v220 : W := 0xf3087c3fffffe1082c169c49
def v221 : W := 0xffffffc3ffffffbfdf41ffdb
def v222 : W := 0xfffffffc7ff8fffddeec7ff8
def v223 : W := 0xfc0f87c3ffffd40a85419a49
def v224 : W := 0xfff007fc1e38b55006ec1638
def v225 : W := 0xfff007fc1e00bdd006cc3618
def v226 : W := 0xfff007fc1e00b7d004ec5628
def v227 : W := 0xfff007fc7e38b75004ec5628
def v228 : W := 0xfffff8001e0077b9d8004f40
def v229 : W := 0xfff007fc7e38bd5006cc3618
def v230 : W := 0xfffff8001fc0753dd8000fc0
def v231 : W := 0xfffff8001e007dbd98002ec0
def v232 : W := 0xfffff8007fc07fbdda006fd2
def v233 : W := 0xfffff8007fc07d3d98002ec0
def v234 : W := 0xfffff8007fc07739d8004f40
def v235 : W := 0xfffff8007fc07fbdd8206fe4
def v236 : W := 0xfffff8007fff7fbdd8206fe4
def v237 : W := 0xfffff8007ff87fbdda206ff0
def v238 : W := 0xfffff8007fc77fbdd8006fc6
def v239 : W := 0xfffff8007fff7fbdda006fd2
def v240 : W := 0xfff007fc7fffbfd046ec773c
def v241 : W := 0xfff007fc7e3fbfd006ec763e
def v242 : W := 0xfff007fc7e38bfd406ec76ba
def v243 : W := 0xfff007fc7e38bfd046ec773c
def v244 : W := 0xfff007fc7ff8bfd446ec77b8
def v245 : W := 0xfff007fc7fffbfd406ec76ba
def v246 : W := 0x7e380a8002207638
def v247 : W := 0xff8038000402bb9138000
def v248 : W := 0xf00000001e00f5188c448e40
def v249 : W := 0xf00000000000f5188c448000
def v250 : W := 0xfffffffffff0ae773bb77be
def v251 : W := 0xfffffffffff0ae773bb6ff6
def v252 : W := 0xf3087c3fffffe3886c36dd6d
def v253 : W := 0xfffffffffff0ae773bb7dff
def v254 : W := 0xfffffffffff0ae773bb7bff
def v255 : W := 0x61ff0a84422065b6
def v256 : W := 0xf00000001e00f5188c449608
def v257 : W := 0x61ff0a84422063b6
def v258 : W := 0x61ff0a84422071be
def v259 : W := 0x61ff0a84422069f7
def v260 : W := 0x61ff0a84422069f6
def v261 : W := 0x61ff0a84422071bf
def v262 : W := 0x7fc00a8440006fc0
def v263 : W := 0x7ff8000804225df8000
def v264 : W := 0xfff007fc7ff8bfd446ec7ff8
def v265 : W := 0xfffff8007ff87fbdda207ff8
def v266 : W := 0x7fff020040205d6d
def v267 : W := 0xcf783c00000147391c90000
def v268 : W := 0x7ff80a84422077b8
def v269 : W := 0x7ff80a8442206ff0
def v270 : W := 0x7fff080402003adb
def v271 : W := 0x3f0783c00002171389e0000
def v272 : W := 0xfc0f87c3ffffdc8e8741badb
def v273 : W := 0x7fff0a84422067b6
def v274 : W := 0x7fff0a8442206df6
def v275 : W := 0x7fff0a8442206bf6
def v276 : W := 0x7fff0a84422073be
def v277 : W := 0x7fff0a84422075be
def v278 : W := 0x7fff0a84422079ff
def v279 : W := 0xfc0f87ffffffdc4ea7fbbaff
def v280 : W := 0x3c0000004020ba0024
def v281 : W := 0x7fff0a8442207ffe
def v282 : W := 0x7fff0a8442207ffd
def v283 : W := 0x7fff0a8442207ffb
def v284 : W := 0x38007000221130006
def v285 : W := 0x38000000221138000
def v286 : W := 0x7fff0a8442207fff
def v287 : W := 0xf3087fffffffe34a6fbfdd7f
def v288 : W := 0x3c00000004203890012
def v289 : W := 0xf3087fffffffe34a6dffdd6d
def v290 : W := 0xfc0f87ffffffdc4ea7dfbadb
def v291 : W := 0xfff007fffe3fbfd227ff763e
def v292 : W := 0xfff007fffe38bfd227fff638
def v293 : W := 0xf00000007fc07f9cc8006fc0
def v294 : W := 0x7ff80000042219b0000
def v295 : W := 0xffffffff803ff57bbdff902d
def v296 : W := 0xffffffff8038f57bbfff9038
def v297 : W := 0x7ff8000804225df9008
def v298 : W := 0xffffffff803ff57bbfdf901b
def v299 : W := 0x7ff803f804225bf902d
def v300 : W := 0x7ff8038804227ff1038
def v301 : W := 0x7ff8038804225ff9028
def v302 : W := 0x7ff8000804225df9009
def v303 : W := 0x7ff8038804227df9018
def v304 : W := 0xfffffffffe38fffbbffff638
def v305 : W := 0xfffffffe1ff8ae777ff71be
def v306 : W := 0xfffffffe1ff8ae777fbf1bf
def v307 : W := 0xfffffffe1ff8ae777bff1bf
def v308 : W := 0xfffffffffffff77bfdffdd6d
def v309 : W := 0x7ff803f804227bf103e
def v310 : W := 0x7ff803f804227bb903f
def v311 : W := 0x7ff803f804227db901b
def v312 : W := 0xfffffffffffffd7fbfdfbadb
def v313 : W := 0x7ff803f804227fb103e
def v314 : W := 0x7ff803f804227ff903f
def v315 : W := 0x7ff803f804227ff903d
def v316 : W := 0x7ff803f804227ff903b
def v317 : W := 0x7ff803f804227ff903e
def v318 : W := 0x7ffe1ff0ac663bb61b6
def v319 : W := 0x78000000002170120104
def v320 : W := 0xffffffffffc0fffffddfefc0
def v321 : W := 0x780000000002711010082
def v322 : W := 0xfc0fffc3ffffdc2ff753bbdf
def v323 : W := 0xf30ffc3fffffe32f7d37ddef
def v324 : W := 0x80403e1ff0a84422061b6
def v325 : W := 0xf30ffc3fffffe32bfd37dd6d
def v326 : W := 0xfc0fffc3ffffdc2fbf53badb
def v327 : W := 0xfffff803ffc07fbff913efc0
def v328 : W := 0xff8038000002331130000
def v329 : W := 0xf00000007e38bf9006647638
def v330 : W := 0xfffff803ffc77fbff9136fc6
def v331 : W := 0xff80381c0402bf9138940
def v332 : W := 0xff8038000402bb9138840
def v333 : W := 0xffffffff81c7f57bfddf8945
def v334 : W := 0xffffffff81c0f57ffddf89c0
def v335 : W := 0xffffffff81c7f57fbddf88c3
def v336 : W := 0xff8038000402bb9138841
def v337 : W := 0xff80381c0402ff91309c0
def v338 : W := 0xff80381c0402fb91388c0
def v339 : W := 0xfffffffe1ff4aeff3bbe9f7
def v340 : W := 0xfffffffe1ff4aef7bbbe9f7
def v341 : W := 0xfffffffe1ff4aeffbbb69f6
def v342 : W := 0xff80381c7402b79138945
def v343 : W := 0xff80381c7402f711389c7
def v344 : W := 0xff80381c7402f791309c6
def v345 : W := 0xff80381c7402fb11388c3
def v346 : W := 0xff80381c7402ff11309c6
def v347 : W := 0xff803e1ff0aa7733361b6
def v348 : W := 0xff80381c7402ff91389c6
def v349 : W := 0xff80381c7402ff91389c5
def v350 : W := 0xff80381c7402ff91389c3
def v351 : W := 0xff80381c7402ff91389c7
def v352 : W := 0xfffff81ff006773bb01b6
def v353 : W := 0xf00000000000e110880000
def v354 : W := 0xf000000000007110880000
def v355 : W := 0xf3f87c3fffffe3e97cbedd6d
def v356 : W := 0xf3f87c3fffffe3797cbedd6d
def v357 : W := 0x3087c3f8000000020120000
def v358 : W := 0xffffffffffffe36b7dbfdd6d
def v359 : W := 0x3087c3fe1ff230068364524
def v360 : W := 0xffffffffffffabe777bf75be
def v361 : W := 0xffffffffffff6bef7bbb6df6
def v362 : W := 0xffffffffffffcaef77bbf9ff
def v363 : W := 0x3087c3fe1ff0a84623261b6
def v364 : W := 0x30ffc3fe1ff0227713341a6
def v365 : W := 0x3087fffe1ff024263bb4136
def v366 : W := 0xfff07ffc7e38bff176fe773c
def v367 : W := 0x3f0783c00000061309a0000
def v368 : W := 0xf00000007fffdc0c8640badb
def v369 : W := 0xfffff83c7fc07ffdf8ba6fe4
def v370 : W := 0xfffffffe1ff2bf773bf65b6
def v371 : W := 0xfffffffe1ff2be77bbf65b6
def v372 : W := 0xfffffffe1ff2bf77bbb65b6
def v373 : W := 0xf00000007fffe3084c24dd6d
def v374 : W := 0xf0080403ffffc80c0600badb
def v375 : W := 0x3f0783c0000236178be4524
def v376 : W := 0xffffffff8000f77bfdffc524
def v377 : W := 0x3f0783c000023e178ba4524
def v378 : W := 0x3f0783c000023e170be4524
def v379 : W := 0x3f0783c000023f170ba4524
def v380 : W := 0x3f0783c61ff0ae572ba61b6
def v381 : W := 0x3f0783c000023f178be4524
def v382 : W := 0x3f87c3fe1ff02e170ba4124
def v383 : W := 0xfcff87c3ffffdcef97c9badb
def v384 : W := 0xfcff87c3ffffdc7f97c9badb
def v385 : W := 0xc0f87c38000000201010000
def v386 : W := 0xffffffffffffdc6fb7dbbadb
def v387 : W := 0xffffffffffff9ee777fb73be
def v388 : W := 0xffffffffffff5eeff3bb6bf6
def v389 : W := 0xc0f87c3e1ff0a86432161b6
def v390 : W := 0xf0080403ffffc2084420dd6d
def v391 : W := 0xfffffbc07fc07fffdb896fd2
def v392 : W := 0xc0fffc3e1ff082773132196
def v393 : W := 0xc0f87ffe1ff084623bb20b6
def v394 : W := 0xfff787fc7e38bff717ed76ba
def v395 : W := 0xcf783c00000006311890000
def v396 : W := 0xfffffffe1ff1ef773fb63b6
def v397 : W := 0xfffffffe1ff1ee7f3fb63b6
def v398 : W := 0xfffffffe1ff1ef7f3bb63b6
def v399 : W := 0xcf783c000001c6793c92292
def v400 : W := 0xffffffff8000fd7fbfdfa292
def v401 : W := 0xcf783c000001ce713c92292
def v402 : W := 0xcf783c000001ce793892292
def v403 : W := 0xcf783c061ff0ae753a961b6
def v404 : W := 0xcf783c000001cf793c92292
def v405 : W := 0xcff87c3e1ff08e713892092
def v406 : W := 0xfffffffffe38bff337ff7638
def v407 : W := 0xcf783c000001cf713892292
def v408 : W := 0xc0f87c3e1ff1c0683412292
def v409 : W := 0x80403e1ff000000000000
def v410 : W := 0xffffffffffc07ffff99b6fc0
def v411 : W := 0xff007fc61ff0ac442a861b6
def v412 : W := 0xffffffffffff3ff773bb67b6
def v413 : W := 0xff7ffff8000b573bddf8000
def v414 : W := 0xff7fbfc00002173399f0000
def v415 : W := 0xff7fbfc00001473b1db0000
def v416 : W := 0xff7fbfc00000063319b0000
def v417 : W := 0xffffbff8000757bb9df8000
def v418 : W := 0xffff80061ff0aa5522061b6
def v419 : W := 0xffffffc61f80ae552a861b0
def v420 : W := 0xfffffffe1ff1ef7f3fb61b6
def v421 : W := 0xfffffffe1ff8ae777ffe1b6
def v422 : W := 0xfffffffe1ff4aeffbbbe1b6
def v423 : W := 0xfffffffe1ff2bf77bbf61b6
def v424 : W := 0xf00000001e00c00804009849
def v425 : W := 0xf00000001e00f5188c409e49
def v426 : W := 0xf00000001e00f5180c449e49
def v427 : W := 0xf00000001e00f5088c449e49
def v428 : W := 0xf00000001e00f5188c049e49
def v429 : W := 0xf00000001e00f51884449e49
def v430 : W := 0xf300783c1e00e3086c36dd6d
def v431 : W := 0xffffffffe1ffdeeff7fbe1b6
def v432 : W := 0xfc0783c01e00dc0e8741badb
def v433 : W := 0xf3087c3fe1ffe3086c36c124
def v434 : W := 0xfc0f87c3e1ffdc0e8741a092
def v435 : W := 0xffffffffe1ff7ffffbbb61b6
def v436 : W := 0xffffffffe1ffbff777ff61b6
def v437 : W := 0xffffffffe1fffd7fbfdfa092
def v438 : W := 0xffffffffe1fff77bfdffc124
def v439 : W := 0xffffffffe1ffebef7fbfe1b6
def v440 : W := 0xffffffffe1ffffffffffe1b6
def v441 : W := 0xfffffff8000006331db0000
def v442 : W := 0xfffffff80000063319f0000
def v443 : W := 0xfffffff80000063319b8000
def v444 : W := 0xfffffff80000063399b0000
def v445 : W := 0xfffffff8000a1733ddf8000
def v446 : W := 0xfffffff8000406b399b8000
def v447 : W := 0xfffffff80002163399f0000
def v448 : W := 0xfffffff8000147331db0000
def v449 : W := 0xfffffff80001463b1db0000
def v450 : W := 0xfffffff80000073319b0000
def v451 : W := 0xfffffff80001473b19b0000
def v452 : W := 0xfffffff80002173399b0000
def v453 : W := 0xfffffff80002173319f0000
def v454 : W := 0xfffffff80003573b9df0000
def v455 : W := 0xfffffff80008063359f8000
def v456 : W := 0xfffffff8000406bb99b0000
def v457 : W := 0xfffffff8000406bb19b8000
def v458 : W := 0xfffffff8000617bb99f8000
def v459 : W := 0xfffffff8000547bb9db8000
def v460 : W := 0xfffffff8000806335df0000
def v461 : W := 0xfffffff8000806335db8000
def v462 : W := 0xfffffff80009473b5df8000
def v463 : W := 0xfffffff81ff006773bb01b6
def v464 : W := 0xfffffff80070063319b0006
def v465 : W := 0xfffffff8000c06bbddf8000
def v466 : W := 0xfffffffe1ff026373bb4136
def v467 : W := 0xfffffffe1ff02e371bb4124
def v468 : W := 0xfffffffe1ff026771bb41a6
def v469 : W := 0xfffffff80000063b19b0000
def v470 : W := 0xf00000007fffeb8c4e24fdff
def v471 : W := 0xfffffffe1ff0ae373bb6134
def v472 : W := 0xfffffffe1ff0867739b2196
def v473 : W := 0xfffffffe1ff086733bb20b6
def v474 : W := 0xfffffffe1ff0aa7733361b6
def v475 : W := 0xfffffffe1ff0a6773bb61b6
def v476 : W := 0xfffffffe1ff08e7339b2092
def v477 : W := 0xfffffffe1ff0ac663bb61b6
def v478 : W := 0xfffffffe1ff0ae753a961b2
def v479 : W := 0xfffffffe1ff0ae733bb60b2
def v480 : W := 0xfffffffe1ff0ae572ba61b4
def v481 : W := 0xfffffffe1ff0ae7739b6192
def v482 : W := 0xfffffffe1ff0ae771bb61a4
def v483 : W := 0xf00000007fffbf94466477be
def v484 : W := 0xf00000007fff7f9cca206ff6
def v485 : W := 0xf00000007ff8ff9cce647ff8
def v486 : W := 0xf00000007fffde8cc660fbff
def v487 : W := 0xf00f87c3ffffc00e874198db
def v488 : W := 0xff0ffffffffffd0eaf57badb
def v489 : W := 0xff0fffffffffde0ee773fbff
def v490 : W := 0xff0fffff8000f50aad578000
def v491 : W := 0xff0ffffffffff70aed77dd6d
def v492 : W := 0xff0fffffffffeb0e6f37fdff
def v493 : W := 0xf0080403ffffca8c4620f9ff
def v494 : W := 0xf0087c3fffffc0086c36996d
def v495 : W := 0xfff87fffffffebc86ebefd7d
def v496 : W := 0xfff87fffffffbfd066fe773c
def v497 : W := 0xfff87ffffffff7586cfedd6d
def v498 : W := 0xfffffc3ffffff739fc36dd6d
def v499 : W := 0xfffffc3fffffebad7c36fded
def v500 : W := 0xfffffc3fffff7fbdf8326fe4
def v501 : W := 0xf3087c3fffff420860324964
def v502 : W := 0xf3087c3fffff630868364d64
def v503 : W := 0xf3087c3fffff63086832cd65
def v504 : W := 0xf3087c3fffff630868325d6d
def v505 : W := 0xf3087c3fffff82006432512c
def v506 : W := 0xf3087c3fffffc2086436d96d
def v507 : W := 0xf3087c3fffffa3006436d52d
def v508 : W := 0xf3087c3fffffa30064365d6d
def v509 : W := 0xf3087c3fffffa3006c36552c
def v510 : W := 0xf3087c3fffffc2086432dd6d
def v511 : W := 0xf3087c3fffffc2086c32d96d
def v512 : W := 0xffffffc3fffffd3f9f41badb
def v513 : W := 0xf3f007fc1e38b7d006ec5638
def v514 : W := 0xf3087c3fffffe3086c32dd6d
def v515 : W := 0xf3087c3fffffe3084c24dd69
def v516 : W := 0xf3087c3fffffe3082c36dc69
def v517 : W := 0xf3087c3fffffe1086c16994d
def v518 : W := 0xf3087c3fffffe3086c16dd49
def v519 : W := 0xf3087c3fffffe3086436dd6d
def v520 : W := 0xf3087c3fffffe3086c36d52c
def v521 : W := 0xf3087c3fffffe3086c36cd64
def v522 : W := 0xf3087c3fffffe3086c365d6c
def v523 : W := 0xf3087c3fffffe3086c36d96d
def v524 : W := 0xffff87ffffffdece87e9fafb
def v525 : W := 0xf3fff8001fc077bdd8004fc0
def v526 : W := 0xf3f007fc7e38a3d006ec5438
def v527 : W := 0xffff87ffffffbfd607ed76ba
def v528 : W := 0xf3fff8007fc063bdd8004dc0
def v529 : W := 0xffffffc3ffff7fbfdb016fd2
def v530 : W := 0xffff87fffffffd5e87cdbadb
def v531 : W := 0xffffffc3ffffdeafd741fbdb
def v532 : W := 0xfc0f87c3ffff480e030128d2
def v533 : W := 0xfc0f87c3ffff5c0e83412ad2
def v534 : W := 0xfc0f87c3ffff5c0e83013adb
def v535 : W := 0xfc0f87c3ffff5c0e8301aad3
def v536 : W := 0xfc0f87c3ffff88060701309a
def v537 : W := 0xfc0f87c3ffffdc0c8640bad9
def v538 : W := 0xfc0f87c3ffffc80e8701b8db
def v539 : W := 0xfc0f87c3ffff9c068741329a
def v540 : W := 0xfc0f87c3ffff9c060741b29b
def v541 : W := 0xfc0f87c3ffff9c0607413adb
def v542 : W := 0xfc0f87c3ffffc80e0701badb
def v543 : W := 0xfc0f87c3ffffc80e0741b8db
def v544 : W := 0xfc0f87c3ffffd40e854198cb
def v545 : W := 0xfc0f87c3ffffd40a8741985b
def v546 : W := 0xfc0f87c3ffffdc0a8741ba59
def v547 : W := 0xfcfff8007fc05cbdd8002bc0
def v548 : W := 0xfc0f87c3ffffdc0e8741b29a
def v549 : W := 0xfc0f87c3ffffdc0e8701badb
def v550 : W := 0xfc0f87c3ffffdc0e8541bac9
def v551 : W := 0xfc0f87c3ffffdc0e0741badb
def v552 : W := 0xfc0f87c3ffffdc0e8741aad2
def v553 : W := 0xfc0f87c3ffffdc0e87413ada
def v554 : W := 0xfcf007fc7e389cd006ec3238
def v555 : W := 0xfcf007fc1e38bdd006ec3638
def v556 : W := 0xfc0f87c3ffffdc0e8741b8db
def v557 : W := 0xfcfff8001fc07dbdd8002fc0
def v558 : W := 0xfffffffc7fc0fffddccc6fc0
def v559 : W := 0xfffffffc7e38fff99eec7638
def v560 : W := 0xfffffffc7ff87ffddaa86ff0
def v561 : W := 0xf3087c3fffffe1082c36986d
def v562 : W := 0xfff003fc7e003fd002ec6630
def v563 : W := 0xfff003fc1e00bfd006ec7638
def v564 : W := 0xfffffffffe38fd7bbfdfb218
def v565 : W := 0xfffffffffe00fffbbddfe600
def v566 : W := 0xfffffffffe38f77bbdffd428
def v567 : W := 0xfff007fc7e389ed006e87238
def v568 : W := 0xfff007fc7e00bfd006cc6610
def v569 : W := 0xfff007fc7e00bfd004ec6620
def v570 : W := 0xfff007fc7e382bc002a86430
def v571 : W := 0xfff007fc7e381ec002a86230
def v572 : W := 0xfff007fc7e383fd002e86630
def v573 : W := 0xfff007fc7e383fd002ac6630
def v574 : W := 0xfff007fc7e383fd002a87638
def v575 : W := 0xfff007fc7e388ac006a87038
def v576 : W := 0xfff007fc7e389ec006e87638
def v577 : W := 0xfff007fc7e389ec006ec7238
def v578 : W := 0xfff007fc7e38abc006ec7438
def v579 : W := 0xfff007fc7e38abc006ac7638
def v580 : W := 0xfff007fc7e38abd006ac7438
def v581 : W := 0xfff007fc7e38b7d004ec5428
def v582 : W := 0xfff007fc7e38b75006ec5438
def v583 : W := 0xfff007fc7e38bdd006cc3218
def v584 : W := 0xfff007fc7e38bd5006ec3238
def v585 : W := 0xfff007fc7e38bf5006ec7638
def v586 : W := 0xfff7fbfc0000f57bbddf8000
def v587 : W := 0xfff007fc7e38bfd006ec6630
def v588 : W := 0xfff007fc7e38bfd006ac7638
def v589 : W := 0xfff007fc7e38bfd004ec7628
def v590 : W := 0xfff007fc7e38bfc006ec7638
def v591 : W := 0xfff007fc7e38bfd006e87638
def v592 : W := 0xfff007fc7e38bfd006cc7618
def v593 : W := 0xfff7f8001e007fbdd8006fc0
def v594 : W := 0xfff007fc7e38bfd006ec7438
def v595 : W := 0xfff007fc7e38bfd006ec7238
def v596 : W := 0xfff7f8007e003fb5d8006780
def v597 : W := 0xfff7fffc0000b573bddf0000
def v598 : W := 0xffffffffffc0fd7fbddfaac0
def v599 : W := 0xffffffffffc0f77bfddfcd40
def v600 : W := 0xfffff8007fc01ea550006380
def v601 : W := 0xfffff8007e007fbd98006680
def v602 : W := 0xfffff8007e007fb9d8006700
def v603 : W := 0xfffff8007fc02ba550006580
def v604 : W := 0xfffff8007fc0773dd8004dc0
def v605 : W := 0xfffff8007fc05ebdd0006bc0
def v606 : W := 0xfffff8007fc03fb558006780
def v607 : W := 0xfffff8007fc03fb550006fc0
def v608 : W := 0xfffff8007fc04aad500069c0
def v609 : W := 0xfffff8007fc03fb5d0006780
def v610 : W := 0xfffff8007fc05eadd0006fc0
def v611 : W := 0xfffff8007fc05eadd8006bc0
def v612 : W := 0xfffff8007fc06bbd58006dc0
def v613 : W := 0xfffff8007fc06badd8006dc0
def v614 : W := 0xfffff8007fc06bad58006fc0
def v615 : W := 0xfffff8007fc07fbd98006ec0
def v616 : W := 0xfffff8007fc07f3dd8006fc0
def v617 : W := 0xfffff8007fc077b9d8004d40
def v618 : W := 0xfffff8007fc07dbd98002ac0
def v619 : W := 0xfffff8007fc07d3dd8002bc0
def v620 : W := 0xfffff8007fc07fb9d8006f40
def v621 : W := 0xfffff8007fc07fadd8006fc0
def v622 : W := 0xfffff8007fc07f9cc8006fc0
def v623 : W := 0xfffff8007fc07fbd58006fc0
def v624 : W := 0xfffffbfc0000757bb9df0000
def v625 : W := 0xfffff8007fc07fbdd8006bc0
def v626 : W := 0xfffff8007fc07fbdd8006780
def v627 : W := 0xfffff8007fc07fbdd0006fc0
def v628 : W := 0xfffff8007fc07fbdd8006dc0
def v629 : W := 0xfff007fc7e38bf9006647638
def v630 : W := 0xffffffff8000e16b3ddf8000
def v631 : W := 0xffffffff8000a163359f0000
def v632 : W := 0xffffffff80003573319b0000
def v633 : W := 0xfffffffc0000f57b9dcd0000
def v634 : W := 0xffffffff8000616b399b0000
def v635 : W := 0xffffffff8000546bb19b0000
def v636 : W := 0xffffffff8000757bb9db0000
def v637 : W := 0xffffffff8000757bb99f0000
def v638 : W := 0xffffffff8000757bb99b8000
def v639 : W := 0xffffffff8000946335db0000
def v640 : W := 0xffffffff8000b5733ddf0000
def v641 : W := 0xffffffff8000b57335df8000
def v642 : W := 0xffffffff8000c06b359b8000
def v643 : W := 0xffffffff8000b573b5df0000
def v644 : W := 0xffffffff8000d47bb5db8000
def v645 : W := 0xffffffff8000d46bbddb8000
def v646 : W := 0xffffffff8000d46bb5df8000
def v647 : W := 0xffffffff8000f57bbddb8000
def v648 : W := 0xffffffff8000f579bcde8000
def v649 : W := 0xffffffff8000f53bbd578000
def v650 : W := 0xffffffff8000e17b3d9f8000
def v651 : W := 0xffffffff8000e16bbd9f8000
def v652 : W := 0xffffffff8000f56bbddf8000
def v653 : W := 0xffffffff8000f55aaddf8000
def v654 : W := 0xffffffff8000f57bb5df8000
def v655 : W := 0xffffffff8000f57b9dcd8000
def v656 : W := 0xffffffff8000f57b3ddf8000
def v657 : W := 0xffffffff8000f57bbd9f8000
def v658 : W := 0xffffffff8000f57bbddf8840
def v659 : W := 0xffffffff8000f57bbddf8200
def v660 : W := 0xffffffff8000f57bbddf0000
def v661 : W := 0xffffffff8000f57bbddf8400
def v662 : W := 0xffffffff8000f57bbddf9009
def v663 : W := 0xffffffff8000f57bbddf9008
def v664 : W := 0xffffffff8000f57bbddf8841
def v665 : W := 0xffffffff8007f57bbddf8003
def v666 : W := 0xffffffffffc0f57bbddf8840
def v667 : W := 0xffffffff81c7f57bbddf8841
def v668 : W := 0xffffffff803ff57bbddf9009
def v669 : W := 0xffffffff8007f57bbddf8006
def v670 : W := 0xffffffff9e00b57335df1608
def v671 : W := 0xffffffff9e00757bb99b0e40
def v672 : W := 0xffffffff9e00f57bbddf8a40
def v673 : W := 0xffffffff9e00f57bbddf8600
def v674 : W := 0xffffffff9e00f57bbddf8c40
def v675 : W := 0xffffffff9e00f57bbddf9408
def v676 : W := 0xffffffff9e00f57bbddf9208
def v677 : W := 0xffffffff9e00f57bbddf9849
def v678 : W := 0xffffffffe1fff57bbddf8000
def v679 : W := 0xffffffff9e00f57bbddf9e49
def v680 : W := 0xffffffff9e00f57bbddf9e48
def v681 : W := 0xfffffffffe38f57bbddf9008
def v682 : W := 0xfffff8007fc07fbdda006fd0
def v683 : W := 0xfffff8007fc07fbdd800efc1
def v684 : W := 0xfffffffffffff57bbddf9a49
def v685 : W := 0xfffff8007fc07fbdd800efc0
def v686 : W := 0xfffffffffffff57bbddf9c49
def v687 : W := 0xfffff8007fc07fbdd8206fe0
def v688 : W := 0xfffff8007fc07fbdd8046fc0
def v689 : W := 0xfffff8007fc07fbdd8406fc0
def v690 : W := 0xfffff8007fc77fbdd8006fc5
def v691 : W := 0xfffff8007fc77fbdd8006fc3
def v692 : W := 0xfffff803ffc77fbdd800efc1
def v693 : W := 0xffffffff8007f57bbddf8005
def v694 : W := 0xfff007fffe3fbfd006ecf639
def v695 : W := 0xfff007fc7e38bfd406ec76b8
def v696 : W := 0xfff007fc7e38bfd006ecf639
def v697 : W := 0xfffffc3c7ff87fbdd8206fe0
def v698 : W := 0xfffffc03ffff7fbdd8006fc0
def v699 : W := 0xfffffbc07fc07fbdda406fd0
def v700 : W := 0xfff007fc7e38bfd006ecf638
def v701 : W := 0xffffffc07ff87fbdda006fd0
def v702 : W := 0xfff007fc7e38bfd046ec7738
def v703 : W := 0xfff007fc7e38bfd00eec7638
def v704 : W := 0xfff007fc7e38bfd086ec7638
def v705 : W := 0xfff007fc7e3fbfd006ec763d
def v706 : W := 0xfff007fc7e3fbfd006ec763b
def v707 : W := 0xf3087c3fffffe3086c76dd6d
def v708 : W := 0xfc0f87c3ffffdc0e8745badb
def v709 : W := 0xfff807ffffffbfd006ec7638
def v710 : W := 0xfff787fc7e38bfd486ec76b8
def v711 : W := 0xfff07ffc7e38bfd04eec7738
def v712 : W := 0xffff87fc7ff8bfd406ec76b8
def v713 : W := 0xfff87ffc7ff8bfd046ec7738
def v714 : W := 0xfc0f87c3ffffdc1e8741badb
def v715 : W := 0xfc0f87c3ffffdc0e8f41badb
def v716 : W := 0xfcff87c3ffffdc9e8741badb
def v717 : W := 0xf3087c3fffffe3186c36dd6d
def v718 : W := 0xf3087c3fffffe308ec36dd6d
def v719 : W := 0xf3f87c3fffffe3986c36dd6d
def v720 : W := 0xfffffffffff0ae773bb67b6
def v721 : W := 0xfffffffe1ff0ae773bb65b6
def v722 : W := 0xfffffffe1ff0ae773bb63b6
def v723 : W := 0xfc0f87c3fffffd1e8f45badb
def v724 : W := 0xf3087c3ffffff718ec76dd6d
def v725 : W := 0xf00000001e00f5188c449849
def v726 : W := 0xf00000001e00f5188c449e49
def v727 : W := 0xfffff83c7fc07fbdd8246fe0
def v728 : W := 0xfffffffc0000f579bcde0000
def v729 : W := 0xfffffffc7ff8bff556ec77b8
def v730 : W := 0x211008000400
def v731 : W := 0x88002002210
def v732 : W := 0x28000204420
def v733 : W := 0x0
def v734 : W := 0x20040204524
def v735 : W := 0x28040004500
def v736 : W := 0x80402002292
def v737 : W := 0x141000400200
def v738 : W := 0x88400002280
def v739 : W := 0x140080400200
def v740 : W := 0x210008040400
def v741 : W := 0x141080400000
def v742 : W := 0x141080000200
def v743 : W := 0x211000040400
def v744 : W := 0x400888008000
def v745 : W := 0x400880008841
def v746 : W := 0x400808008841
def v747 : W := 0x211008040000
def v748 : W := 0x400888000840
def v749 : W := 0x800004441008
def v750 : W := 0x800004409009
def v751 : W := 0x800004049009
def v752 : W := 0x800004448000
def v753 : W := 0x3f00000200101b
def v754 : W := 0x3f00000020102d
def v755 : W := 0x1c70004000008c3
def v756 : W := 0x1c7000040000945
def v757 : W := 0x1e00000000001608
def v758 : W := 0x1e00000000000e40
def v759 : W := 0x7e38080002003218
def v760 : W := 0x7e38020000205428
def v761 : W := 0x7e000a8000006600
def v762 : W := 0x7fc0020040004d40
def v763 : W := 0x7fc0080400002ac0
def v764 : W := 0x7fff0a8440207fed
def v765 : W := 0x7fff000000001849
def v766 : W := 0x7fff0a8042207f7d
def v767 : W := 0x7fff0a0442207fff
def v768 : W := 0x7fff0a8402207efb
def v769 : W := 0x7fff0a8442007fdb
def v770 : W := 0x38007000020128005
def v771 : W := 0x3c0000000020360024
def v772 : W := 0x38007000201018003
def v773 : W := 0x3c0000004000ac0020
def v774 : W := 0x3c00000004002c80010
def v775 : W := 0x3c00000000203410012
def v776 : W := 0x3c00000004201c90000
def v777 : W := 0x43f8000800024168000
def v778 : W := 0x43c0038800004241028
def v779 : W := 0x403803f800004009009
def v780 : W := 0x43f803f000020320024
def v781 : W := 0x7c38000800205418000
def v782 : W := 0x7c00038800006401018
def v783 : W := 0x43fffff82006436dd6d
def v784 : W := 0x7c3803f000203010012
def v785 : W := 0x7fc0000804004cc0000
def v786 : W := 0x7c3ffff88060741badb
def v787 : W := 0x7fc0038004002a80030
def v788 : W := 0x3c00000040209e0000
def v789 : W := 0x7fc7e388ac006ec7638
def v790 : W := 0x7ff803f804207ed903b
def v791 : W := 0x7ff803f804026fe903d
def v792 : W := 0x7ff803f80022777903f
def v793 : W := 0x780000000000681010082
def v794 : W := 0x7ff803f804227ff8036
def v795 : W := 0x78000000002158000100
def v796 : W := 0x78000000002138120000
def v797 : W := 0x78000000000068120104
def v798 : W := 0x780000000002590000080
def v799 : W := 0x780000000002391010000
def v800 : W := 0x8000381c7400800008841
def v801 : W := 0x8780381c7000060120104
def v802 : W := 0x878038000400828128000
def v803 : W := 0x8780001c0400848000940
def v804 : W := 0xff80001c0002550000180
def v805 : W := 0xf800381c7000601010082
def v806 : W := 0xf800001c0400c800008c0
def v807 : W := 0x87c3f81ffc0086c36996d
def v808 : W := 0x87803ffff42086832dd6d
def v809 : W := 0xf80038000400a81018000
def v810 : W := 0xf87c381ffc00e874198db
def v811 : W := 0xf8003ffff480e8301badb
def v812 : W := 0xff8000000402998000000
def v813 : W := 0xff8007fc04aadd8006fc0
def v814 : W := 0xff80381c7400ee91389c7
def v815 : W := 0xff80381c7402df81289c5
def v816 : W := 0xff80381c7402fd90189c3
def v817 : W := 0xff80381c7402ff9138186
def v818 : W := 0xfffff8000c06bbddf8000
def v819 : W := 0xf00000000000b110000000
def v820 : W := 0xf00000000000d000880000
def v821 : W := 0x308783f81c763086836cd65
def v822 : W := 0x300783c0000210028160000
def v823 : W := 0x30078000000230048004500
def v824 : W := 0x300043c6038020000204020
def v825 : W := 0x300003c0000230000244420
def v826 : W := 0x300783c0000020060324124
def v827 : W := 0x3007c3f803fa3006c36d52d
def v828 : W := 0x300783c7fff230068365d6d
def v829 : W := 0x308780061c0020040004100
def v830 : W := 0x3087c3fffff020060325d6d
def v831 : W := 0x3087c3fe1ff82006436d12d
def v832 : W := 0x3087c3fe1ff42086832c965
def v833 : W := 0x3f0003c00002150008c0000
def v834 : W := 0x3f0003c000002c000a84020
def v835 : W := 0x3f000000000239000004400
def v836 : W := 0x3f0003c7e382bd002ac7638
def v837 : W := 0x3f078000000213118000000
def v838 : W := 0x3f07800000002a150004100
def v839 : W := 0x3f007fc0038a3d006ec5438
def v840 : W := 0x3f078007fc02bb558006fc0
def v841 : W := 0x3f0783c000023d068be4524
def v842 : W := 0x3f0783c000023b178364524
def v843 : W := 0x3f0783c000023f158ac4520
def v844 : W := 0x3f0783c000023f138be4420
def v845 : W := 0x3f0783c000023f1789e4500
def v846 : W := 0x3fff83f81c702e771bb41a6
def v847 : W := 0x3f07fff8000a1733ddf8000
def v848 : W := 0x3f0783c000023f178be4124
def v849 : W := 0x3fff80001c063bdd8004dc0
def v850 : W := 0x3f07fff803f02e373bb4136
def v851 : W := 0x3fff83f8000617bb99f8000
def v852 : W := 0xc0783c00000140281410000
def v853 : W := 0xc07800000001c0480002280
def v854 : W := 0xc0007c06038080002002010
def v855 : W := 0xc0003c000001c0002402210
def v856 : W := 0xc0783c00000080603012092
def v857 : W := 0xc0f800061c0080400002080
def v858 : W := 0xc0783c07fff1c0683413adb
def v859 : W := 0xc0787c3803f9c068741b29b
def v860 : W := 0xc0f83c381c75c0e8341aad3
def v861 : W := 0xcf003c00000145000c80000
def v862 : W := 0xc0f87c3ffff080603013adb
def v863 : W := 0xc0f87c3e1ff480e8301a8d3
def v864 : W := 0xc0f87c3e1ff88060741b09b
def v865 : W := 0xcf0000000001c9000002200
def v866 : W := 0xcf003c0000008c002882010
def v867 : W := 0xcf007fc00389cd006ec3238
def v868 : W := 0xcf003c07e381ed002e87638
def v869 : W := 0xcf78000000008a510002080
def v870 : W := 0xcf780007fc01eb5d0006fc0
def v871 : W := 0xcf783c000001cd683c92292
def v872 : W := 0xcf783c000001cb793412292
def v873 : W := 0xcf783c000001cf592c82290
def v874 : W := 0xcf783c000001cf393c92210
def v875 : W := 0xcf783c000001cf791c92280
def v876 : W := 0xcf787ff803f08e733bb20b6
def v877 : W := 0xcf783c000001cf793c92092
def v878 : W := 0xcf787ff80009473b5df8000
def v879 : W := 0xcfffbc38000547bb9db8000
def v880 : W := 0xcfff80001c05cbdd8002bc0
def v881 : W := 0xcfffbc381c708e7739b2196
def v882 : W := 0xff003fc00003fd002ec6630
def v883 : W := 0xff0000060000a8000006000
def v884 : W := 0xff07ffc60380ae172ba6134
def v885 : W := 0xff007fc60382bd002ac6430
def v886 : W := 0xff007fc60381ed002e86230
def v887 : W := 0xff007fc7e380ac002a87638
def v888 : W := 0xff007fc60388ac006ec7038
def v889 : W := 0xff007ffe03f0ac223bb6036
def v890 : W := 0xff7fbfc00000ae773bb61b6
def v891 : W := 0xff7f80000003fb5d8006780
def v892 : W := 0xff787fc60380ae713a960b2
def v893 : W := 0xcf780000000143190000000
def v894 : W := 0xffff8007fc00aa550006fc0
def v895 : W := 0xffff80061c04aadd80069c0
def v896 : W := 0xffff80061c02bb558006580
def v897 : W := 0xffff80061c01eb5d0006380
def v898 : W := 0xffffbc061c00ae753896192
def v899 : W := 0xffff83c61c00ae570ba61a4
def v900 : W := 0xffff803e1c70aa771136186
def v901 : W := 0xf00000000000d40884408000
def v902 : W := 0xf00000000000b51004440000
def v903 : W := 0xf00000000000751888000000
def v904 : W := 0xf00000000000e1080c048000
def v905 : W := 0xf00000001e00610808000c40
def v906 : W := 0xf00000001e00540880000a40
def v907 : W := 0xf00000001e00351000000600
def v908 : W := 0xf00000001e00a10004041408
def v909 : W := 0xf00000001e00940004401208
def v910 : W := 0xf00000001e00f5188c441e48
def v911 : W := 0xf00007ff8000f55aaddf8000
def v912 : W := 0xf00007c39e3fd40a87419a5b
def v913 : W := 0xf000043f9e3fe1082c369c6d
def v914 : W := 0xf00004007e38800004001008
def v915 : W := 0xf00007fc1e38b55006ec1638
def v916 : W := 0xf00804038000c00804008000
def v917 : W := 0xf00800007fc0400800000840
def v918 : W := 0xf008043fffffc0082436986d
def v919 : W := 0xf0080403ffffd40884409a49
def v920 : W := 0xf0080403ffffe1080c049c49
def v921 : W := 0xf00f8403ffffc00e850198cb
def v922 : W := 0xf0087c03ffffc0086c12994d
def v923 : W := 0xf00878039fc7e1086c169d4d
def v924 : W := 0xf00807c3ffffc00a0741985b
def v925 : W := 0xf00f80039fc7d40e85419acb
def v926 : W := 0xf30000007e00230000004400
def v927 : W := 0xf00ff8038000f53bbd578000
def v928 : W := 0xf00ff8001fc0753dd8000fc0
def v929 : W := 0xf300043c0000a10004040000
def v930 : W := 0xf30007fc7e38a34006ec5438
def v931 : W := 0xf300043c7e38ab8006247638
def v932 : W := 0xf300043c7fffa30044245d6d
def v933 : W := 0xf300043c7e38e3080c24dc69
def v934 : W := 0xf300043c7e38b71004645628
def v935 : W := 0xf300043ffe3fa3002436d42d
def v936 : W := 0xf308043fffffe3080424dc69
def v937 : W := 0xf3007c3c7e38a3006c36552c
def v938 : W := 0xf30878000000610808000000
def v939 : W := 0xf308783c7fc0630868364d64
def v940 : W := 0xf30878007fff630848205d6d
def v941 : W := 0xf30878007fc0e3084c04dd49
def v942 : W := 0xf30878007fc07718c8004f40
def v943 : W := 0xf3087803ffc763086812cd45
def v944 : W := 0xf3087c3c7ff8e3084c245d68
def v945 : W := 0xf3087c03ffffe3084c00dd49
def v946 : W := 0xf3087c3f81c7e1086c168945
def v947 : W := 0xf3087c3f8000f518ac568000
def v948 : W := 0xf3087c3f8000e3086c36c524
def v949 : W := 0xf3087c3f803fe1082c36902d
def v950 : W := 0xf3087c3ffe38e3082c36d428
def v951 : W := 0xf3087c3fffc0e3086c16cd40
def v952 : W := 0xf3087c3fffffeb8c6c36ffed
def v953 : W := 0xf3087c3fffffeb0c6e36ffff
def v954 : W := 0xf3087c3fffffeb886e36ff7d
def v955 : W := 0xf3087c3ffffff708ec76df6d
def v956 : W := 0xf3087c3ffffff7186c76df6d
def v957 : W := 0xf30878007fc06b8c48006fc0
def v958 : W := 0xf3f87c3fffffe3b97c36dd6d
def v959 : W := 0xf3087fffffffe30a6f77dd7f
def v960 : W := 0xf3087fff8000e14a2ddf8000
def v961 : W := 0xf3087fffffffe3486efedd7d
def v962 : W := 0xf30ffc3f8000e12bbd178000
def v963 : W := 0xf30ff8007fc0632dd8004dc0
def v964 : W := 0xf30ffc3fffffe30eed37ddef
def v965 : W := 0xf3f078001e0077b9d8004f40
def v966 : W := 0xf3f0003c1e00b7d004ec5628
def v967 : W := 0xf30ffc3fffffe32dfc36dded
def v968 : W := 0xf3f0043c7e38a3d004ac5428
def v969 : W := 0xf3f87c3f8000e1793c9e8000
def v970 : W := 0xf3f878007fc063b958004d40
def v971 : W := 0xf3f0783c0000f579bcde8000
def v972 : W := 0xfc0007c07e389e8006607638
def v973 : W := 0xfc0000007e001c0000002200
def v974 : W := 0xf3f87c3fffffe3d86cbedd6d
def v975 : W := 0xfc0007c00000940004400000
def v976 : W := 0xfc0007fc7e389c4006ec3238
def v977 : W := 0xfc0007c07fff9c0406403adb
def v978 : W := 0xfc0007c07e38dc088640ba59
def v979 : W := 0xfc0007c07e38bd1006443618
def v980 : W := 0xfc0007c3fe3f9c020741b21b
def v981 : W := 0xfc0787c07e389c068741329a
def v982 : W := 0xfc0807c3ffffdc080640ba59
def v983 : W := 0xfc0f87c3803fd40a8741901b
def v984 : W := 0xfc0f8003ffc75c0e8101aac3
def v985 : W := 0xfc0f80007fc0dc0c8440bac9
def v986 : W := 0xfc0f80007fc07d1c88002ec0
def v987 : W := 0xfc0f80007fc05e8cc0006fc0
def v988 : W := 0xfc0f80007fff5c0c82003adb
def v989 : W := 0xfc0f87c07ff8dc0c86403ad8
def v990 : W := 0xfc0f8403ffffdc0c8400bac9
def v991 : W := 0xfc0f83c07fc05c0e83412ad2
def v992 : W := 0xfc0f87c38000dc0e8741a292
def v993 : W := 0xfc0f87c38000f51a8d458000
def v994 : W := 0xfc0f87c3ffc0dc0e8541aac0
def v995 : W := 0xfc0f87c381c7d40e854188c3
def v996 : W := 0xfc0f87c3fe38dc0a8741b218
def v997 : W := 0xfc0f80000000540880000000
def v998 : W := 0xf3087c3ffffff718ec36df6d
def v999 : W := 0xfcf007c07e389cd006c83218
def v1000 : W := 0xfc0f87ffffffdc4e87edbafb
def v1001 : W := 0xfc0f87c3fffffd1e8745bedb
def v1002 : W := 0xfc0f87c3ffffde8ec741ffdb
def v1003 : W := 0xfc0f87c3ffffde8e8761fefb
def v1004 : W := 0xfc0f87c3fffffd0e8f45bedb
def v1005 : W := 0xfc0f87ff8000d44aa5df8000
def v1006 : W := 0xfc0f87c3fffffd1e8f41bedb
def v1007 : W := 0xfc0f87ffffffdc0ea777baff
def v1008 : W := 0xfc0fffc3ffffdc0eef53bbdf
def v1009 : W := 0xfc0ff8007fc05c2dd8002bc0
def v1010 : W := 0xfc0fffc38000d42bbd538000
def v1011 : W := 0xfc0fffc3ffffdc2fdf41bbdb
def v1012 : W := 0xfcf003c01e00bdd006cc3618
def v1013 : W := 0xff087fffffffff086e76ff7d
def v1014 : W := 0xfcff80007fc05cbd90002ac0
def v1015 : W := 0xfcf783c00000f57b9dcd8000
def v1016 : W := 0xfcf780001e007dbd98002ec0
def v1017 : W := 0xfcff87c38000d47b95c98000
def v1018 : W := 0xfcff87c3ffffdcde87c9badb
def v1019 : W := 0xfcff87c3ffffdcbf9741badb
def v1020 : W := 0xff0007fc7e38bf0006647638
def v1021 : W := 0xff0ffc3fffffff0cec36ffed
def v1022 : W := 0xff0ff8007fc07f0cc8006fc0
def v1023 : W := 0xff0f87ffffffff0e8765fefb
def v1024 : W := 0xff0fffc3ffffff0ecf41ffdb
def v1025 : W := 0xfff000007e383f9002207638
def v1026 : W := 0xfff000000000351000000000
def v1027 : W := 0xfff000007e007f9888006e40
def v1028 : W := 0xfff000007e00bf9004447608
def v1029 : W := 0xfff007c07e38bf9006407618
def v1030 : W := 0xfff003c07e003fd002c86610
def v1031 : W := 0xfff0003c7e003fd000ac6620
def v1032 : W := 0xfff000007fc03f9440006fc0
def v1033 : W := 0xfff0043c7e38bf9004247628
def v1034 : W := 0xfff007fc0038b55006ec1038
def v1035 : W := 0xfff007fc0000bdd006cc2210
def v1036 : W := 0xfff007fc0000b7d004ec4420
def v1037 : W := 0xfff007fc0000f5588ccc8000
def v1038 : W := 0xfff007fc6038bfd006ec6030
def v1039 : W := 0xfff007fffe3fbfd207edf63b
def v1040 : W := 0xfff007fc7e38ffd886ecfe79
def v1041 : W := 0xfff007fc7e38ffd80eecfe79
def v1042 : W := 0xfff007fc7fffbfd406ec7efb
def v1043 : W := 0xfff007fc7e38ffd88eecf638
def v1044 : W := 0xfff007fc7e38ffd88eec7e78
def v1045 : W := 0xfff007fc7fffbfd046ec7f7d
def v1046 : W := 0xfff007ff8000b55225df8000
def v1047 : W := 0xfff007fffe3fbfd026fef63d
def v1048 : W := 0xfff787fc7e38bfd687ed76ba
def v1049 : W := 0xfff07ffc7e38bff13efe7638
def v1050 : W := 0xfff07ffc0000b5713cde0000
def v1051 : W := 0xfff078007e003fb158006700
def v1052 : W := 0xfff07ffc7e38bfd06efe773c
def v1053 : W := 0xfff780007e003fb590006680
def v1054 : W := 0xfff07ffc7e38bff15eec7738
def v1055 : W := 0xfff787fc0000b57395cd0000
def v1056 : W := 0xfff878007fc07f9848006f40
def v1057 : W := 0xfff787fc7e38bff596ec76b8
def v1058 : W := 0xfff787fc7e38bff397ed7638
def v1059 : W := 0xfff807ffffffffd806ecfe79
def v1060 : W := 0xfff87fff8000f5582cde8000
def v1061 : W := 0xfff87ffc7ff8ffd84eec7f78
def v1062 : W := 0xfff87c3fffffff986c36ff6d
def v1063 : W := 0xfff87ffffe38ffd82efef638
def v1064 : W := 0xfffff8000000f5399c448000
def v1065 : W := 0xffff87c3ffffff9e8741fedb
def v1066 : W := 0xffff80007fc07f9c80006ec0
def v1067 : W := 0xffff87fffe38ffda87edf638
def v1068 : W := 0xffff87ff8000f55a85cd8000
def v1069 : W := 0xffff87fc7ff8ffdc86ec7ef8
def v1070 : W := 0xfffff800000077b9d8004500
def v1071 : W := 0xfffff80000007dbd98002280
def v1072 : W := 0xfffff80001c0753dd80009c0
def v1073 : W := 0xfffff80061c07fbdd8006180
def v1074 : W := 0xfffff83c7fc07ffdd8ac6fe0
def v1075 : W := 0xfffff8007fff7fbdd8207fed
def v1076 : W := 0xfffff8007fc0ffbddc04ffc9
def v1077 : W := 0xfffff8007fc0ffbddc44efc0
def v1078 : W := 0xfffff8007fc0ffbddc447fc8
def v1079 : W := 0xfffff8007fc0ffbddc40ffc9
def v1080 : W := 0xfffff803ffc77fbdf812efc5
def v1081 : W := 0xfffff8038000753bb9138000
def v1082 : W := 0xfffff8007fff7fbdda007fdb
def v1083 : W := 0xfffff83c00007579b89e0000
def v1084 : W := 0xfffff803ffc77fbfd901efc3
def v1085 : W := 0xfffff83c7fc07fbdf8366fe4
def v1086 : W := 0xfffffc3f8000f539bc168000
def v1087 : W := 0xfffffbc07fc07ffddac86fd0
def v1088 : W := 0xfffffbc00000757b99c90000
def v1089 : W := 0xfffff83c7fc07ffdf89e6fc0
def v1090 : W := 0xfffffbc07fc07fbfdb416fd2
def v1091 : W := 0xfffffc03ffffffbddc00ffc9
def v1092 : W := 0xfffffbc07fc07fffd9c96fc0
def v1093 : W := 0xfffffc3c7ff8ffbddc247fe8
def v1094 : W := 0xfffffc3fffc0ffbdfc16efc0
def v1095 : W := 0xffffffc3ffc0ffbfdd41efc0
def v1096 : W := 0xffffffc38000f53b9d418000
def v1097 : W := 0xffffffc07ff8ffbdde407fd8
def v1098 : W := 0xffffffff8000fdfbbfdfa210
def v1099 : W := 0xffffffff8000f7fbfdffc124
def v1100 : W := 0xffffffff8000f7fbfddfc500
def v1101 : W := 0xffffffff8000f7fbbdffc420
def v1102 : W := 0xffffffff8000fdffbfdfa092
def v1103 : W := 0xffffffff8000fdffbddfa280
def v1104 : W := 0xffffffff803ff57bbfff8036
def v1105 : W := 0xffffffff81c7f57ffddf8186
def v1106 : W := 0xffffffffe1c0fffffddfe180
def v1107 : W := 0xffffffffe038fffbbfffe030
def v1108 : W := 0xfffffffffff8fffffffffff8
def v1109 : W := 0xfffffffffffffffff7ffffff
def v1110 : W := 0xfffffffffffffffbffffff7d
def v1111 : W := 0xffffffffffffffdeefffffff
def v1112 : W := 0xffffffffffffffbfff77ffff
def v1113 : W := 0xffffffffffffff7fffffffff
def v1114 : W := 0xffffffffffffffefffffffff
def v1115 : W := 0xffffffffffffffffbffffefb
def v1116 : W := 0xffffffffffffffff7fffffff
def v1117 : W := 0xfffffffffffffffdfefefffd
def v1118 : W := 0xffffffffffffffffdfedfffb
def v1119 : W := 0xffffffffffffffffffff7ffe
def v1120 : W := 0xffffffffffffffffffdfffdb
def v1121 : W := 0xffffffffffffffffffbfffff
def v1122 : W := 0xfffffffffffffffffdffffed
def v1123 : W := 0xfffffffffffffffffffbffff
def v1124 : W := 0xfffffffffffffffffffffbff
def v1125 : W := 0xfffffffffffffffffffff7be
def v1126 : W := 0xffffffffffffffffffffeff6
def v1127 : W := 0xfffffffffffffffffffffdff
def v1128 : W := 0xfc0f87c3ffffde0ec761ffff

def ins6 : List W := [v0, v1, v2, v3, v4, v5]
theorem nd6 : ins6.Nodup := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem rows6 : ∀ j : Fin 96, Nat.testBit (3936921728 * 2 ^ 32 + 3229646976) (∑ i : Fin 6, if (ins6.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val] := by decide +kernel
def tree_0 : BinaryTree (List W) := .nil
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_0 : everyKey (fun q => !doneTest q) tree_0 = true := by decide +kernel
theorem closed_0 : Closed 0 tree_0 := closed_nil tree_0 ok_tree_0
def tree_1 : BinaryTree (List W) := .nil
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_1 : everyKey (rowOK 0 tree_0) tree_1 = true := by decide +kernel
theorem closed_1 : Closed 1 tree_1 := closed_next 0 (by decide) tree_1 tree_0 closed_0 ok_tree_1
def tree_2 : BinaryTree (List W) := .nil
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_2 : everyKey (rowOK 1 tree_1) tree_2 = true := by decide +kernel
theorem closed_2 : Closed 2 tree_2 := closed_next 1 (by decide) tree_2 tree_1 closed_1 ok_tree_2
def tree_3 : BinaryTree (List W) := (.node [v6,v7,v3,v4] .nil .nil)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_3 : everyKey (rowOK 2 tree_2) tree_3 = true := by decide +kernel
theorem closed_3 : Closed 3 tree_3 := closed_next 2 (by decide) tree_3 tree_2 closed_2 ok_tree_3
def tree_4lll : BinaryTree (List W) := (.node [v8,v2,v9,v3,v4] (.node [v10,v11,v1,v2,v4] (.node [v10,v12,v0,v2,v3] (.node [v10,v13,v0,v1,v3] (.node [v10,v14,v0,v1,v2] .nil .nil) (.node [v10,v15,v0,v1,v4] .nil .nil)) (.node [v10,v6,v0,v3,v4] (.node [v10,v16,v0,v2,v4] .nil .nil) (.node [v10,v17,v1,v2,v3] .nil .nil))) (.node [v18,v17,v1,v2,v3] (.node [v10,v2,v9,v3,v4] (.node [v10,v1,v19,v3,v4] .nil .nil) (.node [v20,v14,v0,v1,v2] .nil .nil)) (.node [v21,v1,v19,v3,v4] (.node [v22,v11,v1,v2,v4] .nil .nil) .nil))) (.node [v23,v1,v19,v3,v5] (.node [v24,v25,v0,v2,v3] (.node [v26,v27,v0,v1,v2] (.node [v28,v0,v1,v2,v29] .nil .nil) (.node [v30,v7,v1,v2,v3] .nil .nil)) (.node [v31,v32,v0,v1,v3] (.node [v33,v2,v9,v3,v5] .nil .nil) .nil)) (.node [v34,v0,v1,v2,v3] (.node [v34,v35,v0,v1,v2] (.node [v36,v11,v1,v2,v5] .nil .nil) (.node [v34,v0,v1,v2,v37] .nil .nil)) (.node [v38,v25,v0,v2,v4] (.node [v39,v7,v1,v2,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lll : everyKey (rowOK 3 tree_3) tree_4lll = true := by decide +kernel
def tree_4llr : BinaryTree (List W) := (.node [v40,v41,v2,v3,v42] (.node [v14,v0,v1,v2,v43] (.node [v27,v0,v1,v2,v44] (.node [v45,v1,v19,v4,v5] (.node [v46,v32,v0,v1,v4] .nil .nil) (.node [v47,v17,v1,v2,v5] .nil .nil)) (.node [v14,v41,v0,v1,v2] (.node [v27,v0,v1,v2,v4] .nil .nil) .nil)) (.node [v40,v41,v2,v48,v4] (.node [v40,v41,v49,v3,v4] (.node [v14,v0,v1,v2,v5] .nil .nil) (.node [v40,v41,v50,v3,v4] .nil .nil)) (.node [v40,v41,v2,v3,v51] (.node [v40,v41,v2,v52,v4] .nil .nil) .nil))) (.node [v40,v2,v3,v4,v53] (.node [v40,v2,v52,v42,v5] (.node [v40,v50,v3,v42,v5] (.node [v40,v50,v52,v4,v5] .nil .nil) (.node [v40,v50,v3,v4,v54] .nil .nil)) (.node [v40,v2,v3,v42,v54] (.node [v40,v2,v52,v4,v54] .nil .nil) .nil)) (.node [v55,v11,v1,v4,v5] (.node [v56,v25,v0,v3,v4] (.node [v40,v2,v3,v4,v57] .nil .nil) (.node [v58,v9,v3,v4,v5] .nil .nil)) (.node [v32,v59,v0,v3,v4] (.node [v60,v17,v1,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4llr : everyKey (rowOK 3 tree_3) tree_4llr = true := by decide +kernel
def tree_4ll : BinaryTree (List W) := .node [v61,v2,v9,v4,v5] tree_4lll tree_4llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4ll : everyKey (rowOK 3 tree_3) tree_4ll = true := by
  change (_ && everyKey _ tree_4lll && everyKey _ tree_4llr) = true
  rw [ok_tree_4lll, ok_tree_4llr]
  decide +kernel
def tree_4lrl : BinaryTree (List W) := (.node [v62,v41,v1,v3,v63] (.node [v13,v0,v1,v3,v5] (.node [v32,v0,v1,v3,v4] (.node [v32,v0,v1,v64,v4] (.node [v32,v0,v65,v3,v4] .nil .nil) (.node [v32,v0,v1,v3,v66] .nil .nil)) (.node [v13,v41,v0,v1,v3] (.node [v32,v67,v1,v3,v4] .nil .nil) .nil)) (.node [v62,v41,v68,v3,v4] (.node [v15,v0,v1,v4,v5] (.node [v15,v41,v0,v1,v4] .nil .nil) (.node [v62,v41,v69,v3,v4] .nil .nil)) (.node [v62,v41,v1,v70,v4] (.node [v62,v41,v1,v71,v4] .nil .nil) .nil))) (.node [v62,v1,v3,v72,v73] (.node [v62,v68,v3,v4,v73] (.node [v62,v68,v70,v4,v5] (.node [v62,v41,v1,v3,v72] .nil .nil) (.node [v62,v68,v3,v72,v5] .nil .nil)) (.node [v62,v1,v70,v4,v73] (.node [v62,v1,v70,v72,v5] .nil .nil) .nil)) (.node [v74,v11,v2,v4,v5] (.node [v62,v1,v3,v4,v57] (.node [v62,v1,v3,v4,v75] .nil .nil) (.node [v76,v19,v3,v4,v5] .nil .nil)) (.node [v25,v77,v2,v3,v4] (.node [v78,v17,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrl : everyKey (rowOK 3 tree_3) tree_4lrl = true := by decide +kernel
def tree_4lrr : BinaryTree (List W) := (.node [v79,v0,v1,v2,v80] (.node [v16,v41,v0,v2,v4] (.node [v25,v81,v2,v3,v4] (.node [v25,v0,v2,v3,v82] (.node [v25,v0,v2,v83,v4] .nil .nil) (.node [v25,v0,v2,v3,v4] .nil .nil)) (.node [v12,v0,v2,v3,v5] (.node [v12,v41,v0,v2,v3] .nil .nil) .nil)) (.node [v6,v0,v3,v4,v5] (.node [v6,v84,v0,v3,v4] (.node [v16,v0,v2,v4,v5] .nil .nil) (.node [v6,v41,v0,v3,v4] .nil .nil)) (.node [v85,v41,v86,v3,v4] (.node [v6,v0,v3,v4,v87] .nil .nil) .nil))) (.node [v88,v1,v89,v4,v90] (.node [v88,v91,v2,v92,v5] (.node [v88,v41,v1,v89,v4] (.node [v88,v41,v91,v2,v4] .nil .nil) (.node [v88,v91,v89,v4,v5] .nil .nil)) (.node [v88,v1,v89,v92,v5] (.node [v88,v91,v2,v4,v90] .nil .nil) .nil)) (.node [v93,v41,v94,v2,v3] (.node [v95,v41,v1,v96,v4] (.node [v97,v41,v98,v2,v4] .nil .nil) (.node [v99,v0,v1,v2,v100] .nil .nil)) (.node [v93,v94,v101,v3,v5] (.node [v93,v41,v1,v101,v3] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrr : everyKey (rowOK 3 tree_3) tree_4lrr = true := by decide +kernel
def tree_4lr : BinaryTree (List W) := .node [v25,v0,v102,v3,v4] tree_4lrl tree_4lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lr : everyKey (rowOK 3 tree_3) tree_4lr = true := by
  change (_ && everyKey _ tree_4lrl && everyKey _ tree_4lrr) = true
  rw [ok_tree_4lrl, ok_tree_4lrr]
  decide +kernel
def tree_4l : BinaryTree (List W) := .node [v32,v103,v1,v3,v4] tree_4ll tree_4lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4l : everyKey (rowOK 3 tree_3) tree_4l = true := by
  change (_ && everyKey _ tree_4ll && everyKey _ tree_4lr) = true
  rw [ok_tree_4ll, ok_tree_4lr]
  decide +kernel
def tree_4rll : BinaryTree (List W) := (.node [v104,v2,v9,v3,v4] (.node [v41,v17,v1,v2,v3] (.node [v105,v41,v106,v2,v3] (.node [v93,v1,v101,v107,v5] (.node [v93,v94,v2,v3,v108] .nil .nil) (.node [v93,v1,v101,v3,v108] .nil .nil)) (.node [v109,v0,v1,v2,v29] (.node [v110,v41,v1,v111,v3] .nil .nil) .nil)) (.node [v41,v1,v112,v3,v4] (.node [v41,v113,v2,v3,v4] (.node [v41,v11,v1,v2,v4] .nil .nil) (.node [v41,v1,v19,v3,v4] .nil .nil)) (.node [v41,v2,v9,v3,v4] (.node [v41,v1,v2,v114,v115] .nil .nil) .nil))) (.node [v7,v65,v2,v3,v4] (.node [v116,v1,v2,v3,v4] (.node [v117,v11,v1,v2,v4] (.node [v118,v1,v19,v3,v4] .nil .nil) (.node [v119,v17,v1,v2,v3] .nil .nil)) (.node [v7,v86,v120,v3,v4] (.node [v121,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v7,v1,v2,v3,v4] (.node [v7,v1,v2,v122,v4] (.node [v7,v1,v102,v3,v4] .nil .nil) (.node [v7,v1,v2,v3,v123] .nil .nil)) (.node [v77,v124,v2,v83,v4] (.node [v77,v124,v102,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rll : everyKey (rowOK 3 tree_3) tree_4rll = true := by decide +kernel
def tree_4rlr : BinaryTree (List W) := (.node [v0,v124,v102,v83,v4] (.node [v103,v1,v102,v3,v4] (.node [v103,v1,v125,v64,v4] (.node [v77,v65,v2,v3,v4] (.node [v77,v126,v2,v3,v4] .nil .nil) (.node [v103,v65,v125,v3,v4] .nil .nil)) (.node [v103,v1,v127,v3,v4] (.node [v103,v1,v125,v3,v66] .nil .nil) .nil)) (.node [v0,v128,v3,v4,v5] (.node [v0,v129,v1,v2,v4] (.node [v0,v130,v1,v2,v3] .nil .nil) (.node [v0,v131,v3,v4,v5] .nil .nil)) (.node [v0,v132,v2,v3,v5] (.node [v0,v133,v2,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v134,v3,v5] (.node [v0,v65,v125,v3,v66] (.node [v0,v135,v2,v3,v4] (.node [v0,v124,v102,v3,v82] .nil .nil) (.node [v0,v65,v125,v64,v4] .nil .nil)) (.node [v0,v1,v136,v4,v5] (.node [v0,v1,v137,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v29,v43] (.node [v0,v1,v2,v29,v138] (.node [v0,v1,v139,v3,v4] .nil .nil) (.node [v0,v1,v2,v29,v140] .nil .nil)) (.node [v0,v1,v2,v29,v141] (.node [v0,v1,v2,v29,v142] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rlr : everyKey (rowOK 3 tree_3) tree_4rlr = true := by decide +kernel
def tree_4rl : BinaryTree (List W) := .node [v77,v124,v2,v3,v82] tree_4rll tree_4rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rl : everyKey (rowOK 3 tree_3) tree_4rl = true := by
  change (_ && everyKey _ tree_4rll && everyKey _ tree_4rlr) = true
  rw [ok_tree_4rll, ok_tree_4rlr]
  decide +kernel
def tree_4rrl : BinaryTree (List W) := (.node [v0,v1,v2,v143,v44] (.node [v0,v1,v2,v144,v4] (.node [v0,v1,v2,v145,v146] (.node [v0,v1,v2,v145,v147] (.node [v0,v1,v2,v148,v5] .nil .nil) (.node [v0,v1,v2,v145,v80] .nil .nil)) (.node [v0,v1,v2,v145,v44] (.node [v0,v1,v2,v145,v149] .nil .nil) .nil)) (.node [v0,v1,v2,v150,v151] (.node [v0,v1,v2,v152,v153] (.node [v0,v1,v2,v152,v154] .nil .nil) (.node [v0,v1,v2,v155,v156] .nil .nil)) (.node [v0,v1,v2,v143,v153] (.node [v0,v1,v2,v143,v147] .nil .nil) .nil))) (.node [v0,v1,v2,v37,v153] (.node [v0,v1,v2,v157,v154] (.node [v0,v1,v2,v158,v4] (.node [v0,v1,v2,v143,v159] .nil .nil) (.node [v0,v1,v2,v100,v154] .nil .nil)) (.node [v0,v1,v2,v37,v154] (.node [v0,v1,v2,v160,v154] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v161] (.node [v0,v1,v2,v122,v123] (.node [v0,v1,v2,v162,v153] .nil .nil) (.node [v0,v1,v2,v3,v163] .nil .nil)) (.node [v164,v1,v2,v143,v4] (.node [v0,v2,v165,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrl : everyKey (rowOK 3 tree_3) tree_4rrl = true := by decide +kernel
def tree_4rrr : BinaryTree (List W) := (.node [v11,v1,v2,v4,v5] (.node [v17,v1,v2,v3,v108] (.node [v17,v94,v2,v3,v5] (.node [v164,v1,v2,v3,v115] (.node [v164,v1,v2,v3,v4] .nil .nil) (.node [v164,v1,v2,v114,v4] .nil .nil)) (.node [v17,v1,v2,v107,v5] (.node [v17,v1,v101,v3,v5] .nil .nil) .nil)) (.node [v11,v1,v89,v4,v5] (.node [v17,v1,v2,v3,v166] (.node [v17,v1,v2,v3,v5] .nil .nil) (.node [v11,v91,v2,v4,v5] .nil .nil)) (.node [v11,v1,v2,v4,v90] (.node [v11,v1,v2,v92,v5] .nil .nil) .nil))) (.node [v1,v19,v3,v4,v167] (.node [v1,v19,v3,v72,v5] (.node [v68,v19,v3,v4,v5] (.node [v11,v1,v2,v4,v168] .nil .nil) (.node [v1,v19,v70,v4,v5] .nil .nil)) (.node [v1,v19,v3,v4,v5] (.node [v1,v19,v3,v4,v73] .nil .nil) .nil)) (.node [v2,v9,v3,v4,v54] (.node [v2,v9,v52,v4,v5] (.node [v50,v9,v3,v4,v5] .nil .nil) (.node [v2,v9,v3,v42,v5] .nil .nil)) (.node [v2,v9,v3,v4,v169] (.node [v2,v9,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrr : everyKey (rowOK 3 tree_3) tree_4rrr = true := by decide +kernel
def tree_4rr : BinaryTree (List W) := .node [v164,v1,v2,v3,v153] tree_4rrl tree_4rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rr : everyKey (rowOK 3 tree_3) tree_4rr = true := by
  change (_ && everyKey _ tree_4rrl && everyKey _ tree_4rrr) = true
  rw [ok_tree_4rrl, ok_tree_4rrr]
  decide +kernel
def tree_4r : BinaryTree (List W) := .node [v0,v1,v2,v170,v5] tree_4rl tree_4rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4r : everyKey (rowOK 3 tree_3) tree_4r = true := by
  change (_ && everyKey _ tree_4rl && everyKey _ tree_4rr) = true
  rw [ok_tree_4rl, ok_tree_4rr]
  decide +kernel
def tree_4 : BinaryTree (List W) := .node [v93,v94,v2,v107,v5] tree_4l tree_4r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4 : everyKey (rowOK 3 tree_3) tree_4 = true := by
  change (_ && everyKey _ tree_4l && everyKey _ tree_4r) = true
  rw [ok_tree_4l, ok_tree_4r]
  decide +kernel
theorem closed_4 : Closed 4 tree_4 := closed_next 3 (by decide) tree_4 tree_3 closed_3 ok_tree_4
def tree_5lllll : BinaryTree (List W) := (.node [v10,v171,v172,v0,v1,v3] (.node [v173,v0,v1,v2,v114,v4] (.node [v174,v0,v1,v2,v145,v4] (.node [v175,v0,v1,v2,v3,v4] (.node [v176,v0,v126,v2,v3,v4] (.node [v177,v0,v1,v127,v3,v4] .nil .nil) .nil) (.node [v178,v0,v1,v2,v3,v153] (.node [v179,v0,v1,v2,v3,v154] .nil .nil) .nil)) (.node [v180,v41,v1,v2,v3,v4] (.node [v181,v41,v1,v2,v3,v4] (.node [v182,v0,v1,v2,v143,v4] .nil .nil) .nil) (.node [v173,v0,v1,v2,v3,v153] .nil .nil))) (.node [v183,v0,v184,v2,v3,v4] (.node [v185,v0,v1,v2,v3,v4] (.node [v186,v0,v1,v2,v3,v115] (.node [v186,v0,v1,v2,v143,v4] .nil .nil) .nil) (.node [v183,v77,v1,v2,v3,v4] (.node [v183,v41,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v187,v0,v1,v188,v3,v4] (.node [v187,v103,v1,v2,v3,v4] (.node [v187,v41,v1,v2,v3,v4] .nil .nil) .nil) (.node [v10,v189,v190,v0,v2,v3] .nil .nil)))) (.node [v10,v35,v0,v1,v2,v4] (.node [v10,v31,v0,v1,v2,v3] (.node [v10,v191,v192,v1,v2,v3] (.node [v10,v26,v0,v1,v2,v3] (.node [v10,v193,v194,v0,v1,v2] .nil .nil) .nil) (.node [v10,v33,v0,v1,v2,v3] (.node [v10,v24,v0,v1,v2,v3] .nil .nil) .nil)) (.node [v10,v195,v196,v0,v2,v4] (.node [v10,v36,v0,v1,v2,v3] (.node [v10,v23,v0,v1,v2,v3] .nil .nil) .nil) (.node [v10,v197,v198,v0,v1,v4] .nil .nil))) (.node [v10,v45,v0,v1,v2,v4] (.node [v10,v61,v0,v1,v2,v4] (.node [v10,v38,v0,v1,v2,v4] (.node [v10,v199,v200,v1,v2,v4] .nil .nil) .nil) (.node [v10,v46,v0,v1,v2,v4] .nil .nil)) (.node [v10,v40,v2,v3,v4,v201] (.node [v10,v202,v203,v0,v3,v4] (.node [v10,v47,v0,v1,v2,v4] .nil .nil) .nil) (.node [v10,v204,v205,v1,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllll : everyKey (rowOK 4 tree_4) tree_5lllll = true := by decide +kernel
def tree_5llllr : BinaryTree (List W) := (.node [v10,v206,v1,v2,v3,v4] (.node [v10,v93,v1,v2,v3,v207] (.node [v10,v59,v0,v2,v3,v4] (.node [v10,v60,v0,v1,v3,v4] (.node [v10,v55,v0,v1,v3,v4] (.node [v10,v58,v0,v1,v3,v4] .nil .nil) .nil) (.node [v10,v208,v209,v2,v3,v4] (.node [v10,v62,v1,v3,v4,v210] .nil .nil) .nil)) (.node [v10,v78,v0,v2,v3,v4] (.node [v10,v74,v0,v2,v3,v4] (.node [v10,v76,v0,v2,v3,v4] .nil .nil) .nil) (.node [v10,v88,v1,v2,v4,v211] .nil .nil))) (.node [v10,v212,v1,v2,v3,v4] (.node [v10,v41,v1,v2,v3,v4] (.node [v10,v41,v1,v2,v3,v153] (.node [v10,v41,v1,v2,v143,v4] .nil .nil) .nil) (.node [v10,v41,v1,v2,v114,v4] (.node [v10,v41,v1,v2,v3,v115] .nil .nil) .nil)) (.node [v10,v213,v1,v2,v3,v4] (.node [v10,v214,v1,v2,v3,v4] (.node [v10,v215,v1,v2,v3,v4] .nil .nil) .nil) (.node [v10,v216,v1,v2,v3,v4] .nil .nil)))) (.node [v10,v0,v1,v96,v217,v4] (.node [v10,v0,v94,v2,v3,v4] (.node [v10,v0,v86,v120,v3,v4] (.node [v10,v103,v1,v2,v3,v4] (.node [v10,v77,v1,v2,v3,v4] .nil .nil) .nil) (.node [v10,v0,v106,v2,v3,v218] (.node [v10,v0,v98,v2,v219,v4] .nil .nil) .nil)) (.node [v10,v0,v65,v2,v3,v4] (.node [v10,v0,v68,v2,v3,v4] (.node [v10,v0,v91,v2,v3,v4] .nil .nil) .nil) (.node [v10,v0,v220,v2,v3,v4] .nil .nil))) (.node [v10,v0,v1,v102,v3,v4] (.node [v10,v0,v1,v89,v3,v4] (.node [v10,v0,v1,v101,v3,v4] (.node [v10,v0,v1,v111,v3,v221] .nil .nil) .nil) (.node [v10,v0,v1,v50,v3,v4] .nil .nil)) (.node [v10,v0,v1,v2,v143,v153] (.node [v10,v0,v1,v2,v29,v222] (.node [v10,v0,v1,v223,v3,v4] .nil .nil) .nil) (.node [v10,v0,v1,v2,v143,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllr : everyKey (rowOK 4 tree_4) tree_5llllr = true := by decide +kernel
def tree_5llll : BinaryTree (List W) := .node [v10,v56,v0,v1,v3,v4] tree_5lllll tree_5llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llll : everyKey (rowOK 4 tree_4) tree_5llll = true := by
  change (_ && everyKey _ tree_5lllll && everyKey _ tree_5llllr) = true
  rw [ok_tree_5lllll, ok_tree_5llllr]
  decide +kernel
def tree_5lllrl : BinaryTree (List W) := (.node [v10,v0,v1,v2,v3,v82] (.node [v10,v0,v1,v2,v64,v4] (.node [v10,v0,v1,v2,v107,v4] (.node [v10,v0,v1,v2,v224,v4] (.node [v10,v0,v1,v2,v225,v4] (.node [v10,v0,v1,v2,v226,v4] .nil .nil) .nil) (.node [v10,v0,v1,v2,v162,v4] (.node [v10,v0,v1,v2,v37,v4] .nil .nil) .nil)) (.node [v10,v0,v1,v2,v83,v4] (.node [v10,v0,v1,v2,v52,v4] (.node [v10,v0,v1,v2,v70,v4] .nil .nil) .nil) (.node [v10,v0,v1,v2,v227,v4] .nil .nil))) (.node [v10,v0,v1,v2,v3,v44] (.node [v10,v0,v1,v2,v3,v228] (.node [v10,v0,v1,v2,v3,v153] (.node [v10,v0,v1,v2,v229,v4] .nil .nil) .nil) (.node [v10,v0,v1,v2,v3,v230] (.node [v10,v0,v1,v2,v3,v231] .nil .nil) .nil)) (.node [v10,v0,v1,v2,v3,v72] (.node [v10,v0,v1,v2,v3,v92] (.node [v10,v0,v1,v2,v3,v159] .nil .nil) .nil) (.node [v10,v0,v1,v2,v3,v42] .nil .nil)))) (.node [v10,v0,v1,v2,v3,v115] (.node [v10,v0,v1,v2,v3,v232] (.node [v10,v0,v1,v2,v3,v233] (.node [v10,v0,v1,v2,v3,v66] (.node [v10,v0,v1,v2,v3,v234] .nil .nil) .nil) (.node [v10,v0,v1,v2,v3,v235] (.node [v10,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v10,v0,v1,v2,v3,v236] (.node [v10,v0,v1,v2,v3,v237] (.node [v10,v0,v1,v2,v3,v238] .nil .nil) .nil) (.node [v10,v0,v1,v2,v3,v239] .nil .nil))) (.node [v10,v0,v1,v2,v240,v4] (.node [v10,v0,v1,v2,v241,v4] (.node [v10,v0,v1,v2,v242,v4] (.node [v10,v0,v1,v2,v243,v4] .nil .nil) .nil) (.node [v10,v0,v1,v2,v244,v4] .nil .nil)) (.node [v10,v0,v1,v2,v114,v4] (.node [v10,v0,v1,v2,v114,v153] (.node [v10,v0,v1,v2,v245,v4] .nil .nil) .nil) (.node [v10,v0,v1,v2,v114,v115] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrl : everyKey (rowOK 4 tree_4) tree_5lllrl = true := by decide +kernel
def tree_5lllrr : BinaryTree (List W) := (.node [v246,v247,v0,v1,v2,v4] (.node [v10,v248,v1,v2,v3,v4] (.node [v10,v249,v1,v2,v143,v4] (.node [v10,v250,v1,v2,v3,v4] (.node [v10,v251,v1,v2,v3,v4] (.node [v10,v0,v252,v2,v3,v4] .nil .nil) .nil) (.node [v10,v253,v1,v2,v3,v4] (.node [v10,v254,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v10,v249,v1,v2,v3,v115] (.node [v10,v249,v1,v2,v3,v4] (.node [v10,v249,v1,v2,v3,v153] .nil .nil) .nil) (.node [v10,v249,v1,v2,v114,v4] .nil .nil))) (.node [v255,v0,v1,v2,v3,v4] (.node [v10,v81,v1,v2,v3,v4] (.node [v10,v67,v1,v2,v3,v4] (.node [v10,v256,v1,v2,v3,v4] .nil .nil) .nil) (.node [v257,v0,v1,v2,v3,v4] (.node [v10,v164,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v258,v0,v1,v2,v3,v4] (.node [v259,v0,v1,v2,v3,v4] (.node [v260,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v261,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v262,v0,v1,v2,v3,v115] (.node [v262,v263,v0,v1,v2,v3] (.node [v246,v0,v1,v2,v3,v44] (.node [v246,v0,v1,v2,v3,v153] (.node [v246,v27,v0,v1,v2,v4] .nil .nil) .nil) (.node [v246,v0,v1,v2,v114,v4] (.node [v246,v0,v1,v2,v264,v4] .nil .nil) .nil)) (.node [v262,v0,v1,v2,v37,v4] (.node [v262,v0,v1,v2,v143,v4] (.node [v262,v34,v0,v1,v2,v3] .nil .nil) .nil) (.node [v262,v0,v1,v2,v3,v265] .nil .nil))) (.node [v266,v267,v0,v2,v3,v4] (.node [v20,v0,v1,v2,v29,v222] (.node [v268,v0,v1,v2,v3,v4] (.node [v269,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v20,v0,v1,v2,v3,v4] .nil .nil)) (.node [v266,v0,v184,v2,v3,v4] (.node [v266,v77,v1,v2,v3,v4] (.node [v266,v25,v0,v2,v3,v4] .nil .nil) .nil) (.node [v270,v271,v0,v1,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrr : everyKey (rowOK 4 tree_4) tree_5lllrr = true := by decide +kernel
def tree_5lllr : BinaryTree (List W) := .node [v10,v0,v1,v272,v3,v4] tree_5lllrl tree_5lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllr : everyKey (rowOK 4 tree_4) tree_5lllr = true := by
  change (_ && everyKey _ tree_5lllrl && everyKey _ tree_5lllrr) = true
  rw [ok_tree_5lllrl, ok_tree_5lllrr]
  decide +kernel
def tree_5lll : BinaryTree (List W) := .node [v10,v0,v1,v2,v143,v115] tree_5llll tree_5lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lll : everyKey (rowOK 4 tree_4) tree_5lll = true := by
  change (_ && everyKey _ tree_5llll && everyKey _ tree_5lllr) = true
  rw [ok_tree_5llll, ok_tree_5lllr]
  decide +kernel
def tree_5llrll : BinaryTree (List W) := (.node [v22,v74,v0,v2,v3,v4] (.node [v18,v0,v94,v2,v3,v4] (.node [v18,v263,v0,v1,v2,v3] (.node [v273,v0,v1,v2,v3,v4] (.node [v270,v0,v1,v188,v3,v4] (.node [v270,v103,v1,v2,v3,v4] .nil .nil) .nil) (.node [v274,v0,v1,v2,v3,v4] (.node [v275,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v18,v78,v0,v2,v3,v4] (.node [v18,v60,v0,v1,v3,v4] (.node [v18,v47,v0,v1,v2,v4] .nil .nil) .nil) (.node [v18,v93,v1,v2,v3,v207] .nil .nil))) (.node [v276,v0,v1,v2,v3,v4] (.node [v18,v0,v1,v2,v3,v154] (.node [v18,v0,v1,v2,v107,v4] (.node [v18,v0,v1,v101,v3,v4] .nil .nil) .nil) (.node [v18,v0,v1,v2,v3,v115] (.node [v18,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v22,v247,v0,v1,v2,v4] (.node [v22,v36,v0,v1,v2,v3] (.node [v277,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v22,v55,v0,v1,v3,v4] .nil .nil)))) (.node [v21,v62,v1,v3,v4,v210] (.node [v22,v0,v1,v2,v3,v4] (.node [v22,v0,v1,v89,v3,v4] (.node [v22,v0,v91,v2,v3,v4] (.node [v22,v88,v1,v2,v4,v211] .nil .nil) .nil) (.node [v22,v0,v1,v2,v3,v92] (.node [v22,v0,v1,v2,v145,v4] .nil .nil) .nil)) (.node [v21,v23,v0,v1,v2,v3] (.node [v278,v0,v1,v2,v3,v4] (.node [v22,v0,v1,v2,v114,v4] .nil .nil) .nil) (.node [v21,v45,v0,v1,v2,v4] .nil .nil))) (.node [v21,v0,v1,v2,v3,v4] (.node [v21,v0,v1,v2,v70,v4] (.node [v21,v0,v68,v2,v3,v4] (.node [v21,v76,v0,v2,v3,v4] .nil .nil) .nil) (.node [v21,v0,v1,v2,v3,v72] .nil .nil)) (.node [v8,v40,v2,v3,v4,v201] (.node [v8,v61,v0,v1,v2,v4] (.node [v8,v33,v0,v1,v2,v3] .nil .nil) .nil) (.node [v8,v58,v0,v1,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrll : everyKey (rowOK 4 tree_4) tree_5llrll = true := by decide +kernel
def tree_5llrlr : BinaryTree (List W) := (.node [v171,v0,v1,v279,v3,v5] (.node [v280,v0,v1,v111,v3,v5] (.node [v281,v0,v1,v2,v3,v4] (.node [v8,v0,v1,v2,v3,v4] (.node [v8,v0,v1,v2,v3,v42] (.node [v8,v0,v1,v2,v52,v4] .nil .nil) .nil) (.node [v282,v0,v1,v2,v3,v4] (.node [v283,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v284,v0,v1,v2,v29,v5] (.node [v285,v0,v1,v2,v29,v5] (.node [v286,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v28,v0,v1,v2,v3,v4] .nil .nil))) (.node [v189,v0,v287,v2,v3,v5] (.node [v189,v190,v0,v2,v3,v5] (.node [v189,v190,v41,v0,v2,v3] (.node [v288,v0,v106,v2,v3,v5] .nil .nil) .nil) (.node [v189,v0,v289,v2,v3,v5] (.node [v189,v12,v0,v2,v3,v5] .nil .nil) .nil)) (.node [v171,v13,v0,v1,v3,v5] (.node [v171,v172,v0,v1,v3,v5] (.node [v171,v172,v41,v0,v1,v3] .nil .nil) .nil) (.node [v171,v0,v1,v290,v3,v5] .nil .nil)))) (.node [v263,v0,v1,v101,v3,v5] (.node [v193,v0,v1,v2,v291,v5] (.node [v193,v14,v0,v1,v2,v5] (.node [v193,v194,v0,v1,v2,v5] (.node [v193,v194,v41,v0,v1,v2] .nil .nil) .nil) (.node [v193,v0,v1,v2,v292,v5] (.node [v193,v0,v1,v2,v3,v43] .nil .nil) .nil)) (.node [v263,v0,v293,v1,v2,v3] (.node [v263,v34,v0,v1,v2,v3] (.node [v294,v0,v293,v1,v2,v3] .nil .nil) .nil) (.node [v263,v0,v94,v2,v3,v5] .nil .nil))) (.node [v263,v0,v1,v2,v3,v295] (.node [v263,v0,v1,v2,v3,v153] (.node [v263,v0,v1,v2,v107,v5] (.node [v263,v0,v1,v2,v37,v5] .nil .nil) .nil) (.node [v263,v0,v1,v2,v3,v296] .nil .nil)) (.node [v297,v0,v1,v2,v3,v5] (.node [v263,v0,v1,v2,v3,v166] (.node [v263,v0,v1,v2,v3,v298] .nil .nil) .nil) (.node [v297,v0,v1,v2,v3,v168] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlr : everyKey (rowOK 4 tree_4) tree_5llrlr = true := by decide +kernel
def tree_5llrl : BinaryTree (List W) := .node [v8,v0,v1,v50,v3,v4] tree_5llrll tree_5llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrl : everyKey (rowOK 4 tree_4) tree_5llrl = true := by
  change (_ && everyKey _ tree_5llrll && everyKey _ tree_5llrlr) = true
  rw [ok_tree_5llrll, ok_tree_5llrlr]
  decide +kernel
def tree_5llrrl : BinaryTree (List W) := (.node [v299,v0,v1,v2,v3,v5] (.node [v191,v119,v192,v1,v2,v3] (.node [v300,v0,v1,v2,v3,v5] (.node [v301,v0,v1,v2,v3,v5] (.node [v302,v0,v1,v2,v3,v169] (.node [v302,v0,v1,v2,v3,v167] .nil .nil) .nil) (.node [v300,v41,v0,v1,v2,v3] (.node [v303,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v26,v0,v1,v2,v3,v5] (.node [v26,v0,v1,v2,v145,v304] (.node [v26,v41,v0,v1,v2,v3] .nil .nil) .nil) (.node [v191,v41,v192,v1,v2,v3] .nil .nil))) (.node [v191,v305,v1,v2,v3,v5] (.node [v191,v0,v1,v2,v107,v5] (.node [v191,v0,v1,v101,v3,v5] (.node [v191,v0,v94,v2,v3,v5] .nil .nil) .nil) (.node [v191,v306,v1,v2,v3,v5] (.node [v191,v307,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v191,v17,v1,v2,v3,v5] (.node [v191,v192,v1,v2,v3,v166] (.node [v191,v192,v1,v2,v3,v5] .nil .nil) .nil) (.node [v299,v41,v0,v1,v2,v3] .nil .nil)))) (.node [v24,v81,v1,v2,v3,v5] (.node [v24,v77,v1,v2,v3,v5] (.node [v24,v38,v0,v1,v2,v5] (.node [v30,v0,v1,v2,v3,v87] (.node [v30,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v24,v41,v0,v1,v2,v3] (.node [v24,v56,v0,v1,v3,v5] .nil .nil) .nil)) (.node [v24,v0,v1,v2,v83,v5] (.node [v24,v0,v1,v102,v3,v5] (.node [v24,v0,v124,v2,v3,v308] .nil .nil) .nil) (.node [v24,v0,v1,v2,v3,v5] .nil .nil))) (.node [v33,v58,v0,v1,v3,v5] (.node [v33,v61,v0,v1,v2,v5] (.node [v309,v0,v1,v2,v3,v5] (.node [v310,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v33,v40,v2,v3,v5,v201] .nil .nil)) (.node [v33,v0,v1,v2,v52,v5] (.node [v33,v0,v1,v50,v3,v5] (.node [v33,v41,v0,v1,v2,v3] .nil .nil) .nil) (.node [v33,v0,v1,v2,v3,v54] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrl : everyKey (rowOK 4 tree_4) tree_5llrrl = true := by decide +kernel
def tree_5llrrr : BinaryTree (List W) := (.node [v36,v55,v0,v1,v3,v5] (.node [v31,v67,v1,v2,v3,v5] (.node [v31,v103,v1,v2,v3,v5] (.node [v31,v46,v0,v1,v2,v5] (.node [v311,v0,v1,v2,v3,v5] (.node [v311,v41,v0,v1,v2,v3] .nil .nil) .nil) (.node [v31,v41,v0,v1,v2,v3] (.node [v31,v59,v0,v2,v3,v5] .nil .nil) .nil)) (.node [v31,v0,v1,v2,v64,v5] (.node [v31,v0,v1,v125,v3,v312] (.node [v31,v0,v65,v2,v3,v5] .nil .nil) .nil) (.node [v31,v0,v1,v2,v3,v5] .nil .nil))) (.node [v23,v41,v0,v1,v2,v3] (.node [v23,v62,v1,v3,v5,v210] (.node [v23,v45,v0,v1,v2,v5] (.node [v313,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v23,v76,v0,v2,v3,v5] .nil .nil)) (.node [v23,v0,v1,v2,v3,v73] (.node [v23,v0,v1,v2,v70,v5] (.node [v23,v0,v68,v2,v3,v5] .nil .nil) .nil) (.node [v23,v0,v1,v2,v3,v5] .nil .nil)))) (.node [v314,v0,v1,v2,v3,v5] (.node [v36,v0,v1,v2,v3,v90] (.node [v36,v41,v0,v1,v2,v3] (.node [v36,v88,v1,v2,v5,v211] (.node [v36,v74,v0,v2,v3,v5] .nil .nil) .nil) (.node [v36,v0,v1,v89,v3,v5] (.node [v36,v0,v91,v2,v3,v5] .nil .nil) .nil)) (.node [v315,v0,v1,v2,v3,v5] (.node [v316,v0,v1,v2,v3,v5] (.node [v36,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v317,v0,v1,v2,v3,v5] .nil .nil))) (.node [v34,v0,v1,v2,v3,v4] (.node [v34,v0,v1,v2,v3] (.node [v318,v192,v1,v2,v3,v5] (.node [v318,v41,v1,v2,v3,v4] .nil .nil) .nil) (.node [v34,v0,v1,v2,v3,v154] .nil .nil)) (.node [v319,v0,v1,v96,v4,v5] (.node [v34,v0,v1,v2,v3,v320] (.node [v34,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v321,v0,v98,v2,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrr : everyKey (rowOK 4 tree_4) tree_5llrrr = true := by decide +kernel
def tree_5llrr : BinaryTree (List W) := .node [v33,v0,v1,v2,v3,v5] tree_5llrrl tree_5llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrr : everyKey (rowOK 4 tree_4) tree_5llrr = true := by
  change (_ && everyKey _ tree_5llrrl && everyKey _ tree_5llrrr) = true
  rw [ok_tree_5llrrl, ok_tree_5llrrr]
  decide +kernel
def tree_5llr : BinaryTree (List W) := .node [v302,v0,v1,v2,v3,v5] tree_5llrl tree_5llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llr : everyKey (rowOK 4 tree_4) tree_5llr = true := by
  change (_ && everyKey _ tree_5llrl && everyKey _ tree_5llrr) = true
  rw [ok_tree_5llrl, ok_tree_5llrr]
  decide +kernel
def tree_5ll : BinaryTree (List W) := .node [v270,v32,v0,v1,v3,v4] tree_5lll tree_5llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5ll : everyKey (rowOK 4 tree_4) tree_5ll = true := by
  change (_ && everyKey _ tree_5lll && everyKey _ tree_5llr) = true
  rw [ok_tree_5lll, ok_tree_5llr]
  decide +kernel
def tree_5lrlll : BinaryTree (List W) := (.node [v247,v0,v1,v2,v44,v5] (.node [v197,v0,v1,v322,v4,v5] (.node [v195,v0,v323,v2,v4,v5] (.node [v195,v196,v0,v2,v4,v5] (.node [v195,v196,v41,v0,v2,v4] (.node [v324,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v195,v0,v325,v2,v4,v5] (.node [v195,v16,v0,v2,v4,v5] .nil .nil) .nil)) (.node [v197,v15,v0,v1,v4,v5] (.node [v197,v198,v0,v1,v4,v5] (.node [v197,v198,v41,v0,v1,v4] .nil .nil) .nil) (.node [v197,v0,v1,v326,v4,v5] .nil .nil))) (.node [v247,v27,v0,v1,v2,v4] (.node [v194,v0,v1,v2,v327,v5] (.node [v194,v0,v1,v2,v4,v43] (.node [v194,v14,v0,v1,v2,v5] .nil .nil) .nil) (.node [v328,v0,v329,v1,v2,v4] (.node [v194,v0,v1,v2,v330,v5] .nil .nil) .nil)) (.node [v247,v0,v1,v89,v4,v5] (.node [v247,v0,v91,v2,v4,v5] (.node [v247,v0,v329,v1,v2,v4] .nil .nil) .nil) (.node [v247,v0,v1,v2,v143,v4] .nil .nil)))) (.node [v331,v0,v1,v2,v4,v5] (.node [v332,v0,v1,v2,v4,v5] (.node [v247,v0,v1,v2,v4,v333] (.node [v247,v0,v1,v2,v4,v334] (.node [v247,v0,v1,v2,v92,v5] .nil .nil) .nil) (.node [v247,v0,v1,v2,v4,v168] (.node [v247,v0,v1,v2,v4,v335] .nil .nil) .nil)) (.node [v336,v0,v1,v2,v4,v167] (.node [v336,v0,v1,v2,v4,v5] (.node [v332,v0,v1,v2,v4,v166] .nil .nil) .nil) (.node [v336,v0,v1,v2,v4,v169] .nil .nil))) (.node [v35,v0,v1,v2,v154,v320] (.node [v337,v0,v1,v2,v4,v5] (.node [v337,v41,v0,v1,v2,v4] (.node [v338,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v35,v41,v0,v1,v2,v4] .nil .nil)) (.node [v199,v117,v200,v1,v2,v4] (.node [v199,v41,v200,v1,v2,v4] (.node [v35,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v199,v0,v91,v2,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlll : everyKey (rowOK 4 tree_4) tree_5lrlll = true := by decide +kernel
def tree_5lrllr : BinaryTree (List W) := (.node [v61,v40,v2,v4,v5,v201] (.node [v39,v0,v1,v2,v4,v87] (.node [v199,v200,v1,v2,v4,v168] (.node [v199,v339,v1,v2,v4,v5] (.node [v199,v340,v1,v2,v4,v5] (.node [v199,v0,v1,v2,v92,v5] .nil .nil) .nil) (.node [v199,v200,v1,v2,v4,v5] (.node [v199,v341,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v342,v0,v1,v2,v4,v5] (.node [v342,v41,v0,v1,v2,v4] (.node [v199,v11,v1,v2,v4,v5] .nil .nil) .nil) (.node [v39,v0,v1,v2,v4,v5] .nil .nil))) (.node [v38,v0,v1,v2,v82,v5] (.node [v38,v77,v1,v2,v4,v5] (.node [v38,v41,v0,v1,v2,v4] (.node [v38,v56,v0,v1,v4,v5] .nil .nil) .nil) (.node [v38,v0,v1,v102,v4,v5] (.node [v38,v0,v124,v2,v4,v308] .nil .nil) .nil)) (.node [v343,v0,v1,v2,v4,v5] (.node [v38,v81,v1,v2,v4,v5] (.node [v38,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v344,v0,v1,v2,v4,v5] .nil .nil)))) (.node [v46,v103,v1,v2,v4,v5] (.node [v61,v0,v1,v2,v4,v5] (.node [v61,v0,v1,v50,v4,v5] (.node [v61,v41,v0,v1,v2,v4] (.node [v61,v58,v0,v1,v4,v5] .nil .nil) .nil) (.node [v61,v0,v1,v2,v4,v54] (.node [v61,v0,v1,v2,v42,v5] .nil .nil) .nil)) (.node [v46,v59,v0,v2,v4,v5] (.node [v345,v0,v1,v2,v4,v5] (.node [v345,v41,v0,v1,v2,v4] .nil .nil) .nil) (.node [v46,v41,v0,v1,v2,v4] .nil .nil))) (.node [v46,v67,v1,v2,v4,v5] (.node [v46,v0,v1,v2,v66,v5] (.node [v46,v0,v1,v125,v4,v312] (.node [v46,v0,v65,v2,v4,v5] .nil .nil) .nil) (.node [v46,v0,v1,v2,v4,v5] .nil .nil)) (.node [v45,v76,v0,v2,v4,v5] (.node [v45,v62,v1,v4,v5,v210] (.node [v346,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v45,v41,v0,v1,v2,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllr : everyKey (rowOK 4 tree_4) tree_5lrllr = true := by decide +kernel
def tree_5lrll : BinaryTree (List W) := .node [v199,v0,v1,v89,v4,v5] tree_5lrlll tree_5lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrll : everyKey (rowOK 4 tree_4) tree_5lrll = true := by
  change (_ && everyKey _ tree_5lrlll && everyKey _ tree_5lrllr) = true
  rw [ok_tree_5lrlll, ok_tree_5lrllr]
  decide +kernel
def tree_5lrlrl : BinaryTree (List W) := (.node [v27,v0,v1,v2,v4,v304] (.node [v47,v0,v1,v2,v4,v5] (.node [v47,v93,v1,v2,v5,v207] (.node [v45,v0,v1,v2,v4,v5] (.node [v45,v0,v1,v2,v4,v73] (.node [v45,v0,v1,v2,v72,v5] .nil .nil) .nil) (.node [v47,v78,v0,v2,v4,v5] (.node [v47,v60,v0,v1,v4,v5] .nil .nil) .nil)) (.node [v47,v0,v1,v101,v4,v5] (.node [v47,v0,v94,v2,v4,v5] (.node [v47,v41,v0,v1,v2,v4] .nil .nil) .nil) (.node [v47,v0,v1,v2,v4,v108] .nil .nil))) (.node [v347,v200,v1,v2,v4,v5] (.node [v348,v0,v1,v2,v4,v5] (.node [v349,v0,v1,v2,v4,v5] (.node [v350,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v347,v41,v1,v2,v3,v4] (.node [v351,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v27,v0,v1,v2,v4] (.node [v27,v0,v1,v2,v3,v4] (.node [v27,v0,v1,v2,v145,v4] .nil .nil) .nil) (.node [v27,v0,v1,v2,v4,v5] .nil .nil)))) (.node [v202,v62,v41,v1,v3,v4] (.node [v352,v41,v1,v2,v3,v4] (.node [v14,v0,v1,v2,v4,v5] (.node [v14,v0,v1,v2,v3,v5] (.node [v14,v0,v1,v2,v29,v5] .nil .nil) .nil) (.node [v14,v0,v1,v2,v5] (.node [v14,v0,v1,v2,v222,v5] .nil .nil) .nil)) (.node [v202,v203,v41,v0,v3,v4] (.node [v353,v0,v86,v3,v4,v5] (.node [v354,v0,v86,v3,v4,v5] .nil .nil) .nil) (.node [v202,v203,v0,v3,v4,v5] .nil .nil))) (.node [v40,v58,v3,v4,v5,v201] (.node [v202,v0,v355,v3,v4,v5] (.node [v202,v0,v356,v3,v4,v5] (.node [v202,v6,v0,v3,v4,v5] .nil .nil) .nil) (.node [v357,v0,v2,v3,v4,v358] .nil .nil)) (.node [v40,v190,v41,v2,v3,v4] (.node [v40,v196,v41,v2,v3,v4] (.node [v40,v203,v41,v2,v3,v4] .nil .nil) .nil) (.node [v40,v41,v209,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrl : everyKey (rowOK 4 tree_4) tree_5lrlrl = true := by decide +kernel
def tree_5lrlrr : BinaryTree (List W) := (.node [v359,v41,v1,v2,v3,v4] (.node [v40,v50,v3,v4,v5,v201] (.node [v40,v41,v2,v3,v4,v201] (.node [v40,v41,v106,v2,v3,v4] (.node [v40,v41,v98,v2,v3,v4] (.node [v40,v41,v86,v2,v3,v4] .nil .nil) .nil) (.node [v40,v41,v2,v3,v4,v358] (.node [v40,v41,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v40,v0,v2,v3,v42,v5] (.node [v40,v0,v2,v52,v4,v5] (.node [v40,v0,v50,v3,v4,v5] .nil .nil) .nil) (.node [v40,v1,v2,v3,v4,v54] .nil .nil))) (.node [v40,v2,v3,v4,v5,v360] (.node [v40,v2,v3,v42,v5,v201] (.node [v40,v2,v52,v4,v5,v201] (.node [v40,v2,v9,v3,v4,v5] .nil .nil) .nil) (.node [v40,v2,v3,v4,v5,v361] (.node [v40,v2,v3,v4,v54,v201] .nil .nil) .nil)) (.node [v40,v2,v3,v4,v5,v201] (.node [v40,v2,v3,v4,v5,v358] (.node [v40,v2,v3,v4,v5,v362] .nil .nil) .nil) (.node [v363,v41,v1,v2,v3,v4] .nil .nil)))) (.node [v204,v118,v205,v1,v3,v4] (.node [v172,v13,v0,v1,v3,v5] (.node [v198,v15,v0,v1,v4,v5] (.node [v364,v41,v1,v2,v3,v4] (.node [v365,v41,v1,v2,v3,v4] .nil .nil) .nil) (.node [v198,v0,v1,v366,v4,v5] (.node [v198,v62,v41,v1,v3,v4] .nil .nil) .nil)) (.node [v367,v0,v368,v1,v3,v4] (.node [v172,v0,v1,v3,v369,v5] (.node [v172,v62,v41,v1,v3,v4] .nil .nil) .nil) (.node [v204,v41,v205,v1,v3,v4] .nil .nil))) (.node [v204,v370,v1,v3,v4,v5] (.node [v204,v0,v1,v3,v72,v5] (.node [v204,v0,v1,v70,v4,v5] (.node [v204,v0,v68,v3,v4,v5] .nil .nil) .nil) (.node [v204,v371,v1,v3,v4,v5] .nil .nil)) (.node [v204,v205,v1,v3,v4,v167] (.node [v204,v205,v1,v3,v4,v5] (.node [v204,v372,v1,v3,v4,v5] .nil .nil) .nil) (.node [v204,v1,v19,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrr : everyKey (rowOK 4 tree_4) tree_5lrlrr = true := by decide +kernel
def tree_5lrlr : BinaryTree (List W) := .node [v40,v41,v373,v2,v3,v4] tree_5lrlrl tree_5lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlr : everyKey (rowOK 4 tree_4) tree_5lrlr = true := by
  change (_ && everyKey _ tree_5lrlrl && everyKey _ tree_5lrlrr) = true
  rw [ok_tree_5lrlrl, ok_tree_5lrlrr]
  decide +kernel
def tree_5lrl : BinaryTree (List W) := .node [v45,v0,v68,v2,v4,v5] tree_5lrll tree_5lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrl : everyKey (rowOK 4 tree_4) tree_5lrl = true := by
  change (_ && everyKey _ tree_5lrll && everyKey _ tree_5lrlr) = true
  rw [ok_tree_5lrll, ok_tree_5lrlr]
  decide +kernel
def tree_5lrrll : BinaryTree (List W) := (.node [v58,v0,v1,v3,v42,v5] (.node [v56,v41,v0,v1,v3,v4] (.node [v271,v0,v1,v102,v3,v4] (.node [v271,v0,v368,v1,v3,v4] (.node [v271,v77,v1,v2,v3,v4] (.node [v271,v267,v0,v86,v3,v4] .nil .nil) .nil) (.node [v271,v0,v65,v3,v4,v5] (.node [v271,v0,v374,v1,v3,v4] .nil .nil) .nil)) (.node [v375,v41,v0,v1,v3,v4] (.node [v271,v0,v1,v3,v4,v87] (.node [v271,v0,v1,v3,v4,v376] .nil .nil) .nil) (.node [v375,v0,v1,v3,v4,v5] .nil .nil))) (.node [v56,v81,v1,v3,v4,v5] (.node [v56,v0,v1,v83,v4,v5] (.node [v56,v0,v124,v3,v4,v308] (.node [v56,v77,v1,v3,v4,v5] .nil .nil) .nil) (.node [v56,v0,v1,v3,v4,v5] (.node [v56,v0,v1,v3,v82,v5] .nil .nil) .nil)) (.node [v58,v41,v0,v1,v3,v4] (.node [v377,v0,v1,v3,v4,v5] (.node [v378,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v58,v0,v1,v52,v4,v5] .nil .nil)))) (.node [v60,v78,v0,v3,v4,v5] (.node [v55,v41,v0,v1,v3,v4] (.node [v379,v0,v1,v3,v4,v5] (.node [v58,v0,v1,v3,v4,v5] (.node [v58,v0,v1,v3,v4,v54] .nil .nil) .nil) (.node [v55,v88,v1,v4,v5,v211] (.node [v55,v74,v0,v3,v4,v5] .nil .nil) .nil)) (.node [v55,v0,v1,v3,v4,v90] (.node [v55,v0,v1,v3,v92,v5] (.node [v55,v0,v91,v3,v4,v5] .nil .nil) .nil) (.node [v55,v0,v1,v3,v4,v5] .nil .nil))) (.node [v60,v0,v1,v3,v4,v108] (.node [v60,v0,v94,v3,v4,v5] (.node [v60,v41,v0,v1,v3,v4] (.node [v60,v93,v1,v3,v5,v207] .nil .nil) .nil) (.node [v60,v0,v1,v107,v4,v5] .nil .nil)) (.node [v380,v41,v1,v2,v3,v4] (.node [v381,v0,v1,v3,v4,v5] (.node [v60,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v32,v0,v1,v125,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrll : everyKey (rowOK 4 tree_4) tree_5lrrll = true := by decide +kernel
def tree_5lrrlr : BinaryTree (List W) := (.node [v62,v41,v86,v1,v3,v4] (.node [v15,v0,v1,v2,v4,v5] (.node [v13,v0,v1,v3,v4,v5] (.node [v32,v0,v1,v3,v4,v312] (.node [v32,v0,v1,v3,v4,v5] (.node [v32,v0,v1,v3,v4] .nil .nil) .nil) (.node [v13,v0,v1,v2,v3,v5] (.node [v13,v0,v1,v111,v3,v5] .nil .nil) .nil)) (.node [v382,v41,v1,v2,v3,v4] (.node [v13,v0,v1,v3,v5] (.node [v13,v0,v1,v3,v221,v5] .nil .nil) .nil) (.node [v15,v0,v1,v96,v4,v5] .nil .nil))) (.node [v203,v0,v383,v3,v4,v5] (.node [v15,v0,v1,v4,v5] (.node [v15,v0,v1,v217,v4,v5] (.node [v15,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v203,v0,v384,v3,v4,v5] (.node [v203,v6,v0,v3,v4,v5] .nil .nil) .nil)) (.node [v62,v41,v205,v1,v3,v4] (.node [v62,v76,v3,v4,v5,v210] (.node [v385,v0,v1,v3,v4,v386] .nil .nil) .nil) (.node [v62,v41,v368,v1,v3,v4] .nil .nil)))) (.node [v62,v1,v2,v3,v4,v73] (.node [v62,v0,v68,v3,v4,v5] (.node [v62,v41,v1,v2,v3,v4] (.node [v62,v41,v1,v111,v3,v4] (.node [v62,v41,v1,v96,v3,v4] .nil .nil) .nil) (.node [v62,v41,v1,v3,v4,v210] (.node [v62,v41,v1,v3,v4,v386] .nil .nil) .nil)) (.node [v62,v68,v3,v4,v5,v210] (.node [v62,v0,v1,v3,v72,v5] (.node [v62,v0,v1,v70,v4,v5] .nil .nil) .nil) (.node [v62,v1,v19,v3,v4,v5] .nil .nil))) (.node [v62,v1,v3,v4,v5,v387] (.node [v62,v1,v3,v4,v73,v210] (.node [v62,v1,v3,v72,v5,v210] (.node [v62,v1,v70,v4,v5,v210] .nil .nil) .nil) (.node [v62,v1,v3,v4,v5,v388] .nil .nil)) (.node [v62,v1,v3,v4,v5,v210] (.node [v62,v1,v3,v4,v5,v386] (.node [v62,v1,v3,v4,v5,v362] .nil .nil) .nil) (.node [v389,v41,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlr : everyKey (rowOK 4 tree_4) tree_5lrrlr = true := by decide +kernel
def tree_5lrrl : BinaryTree (List W) := .node [v32,v0,v1,v2,v3,v4] tree_5lrrll tree_5lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrl : everyKey (rowOK 4 tree_4) tree_5lrrl = true := by
  change (_ && everyKey _ tree_5lrrll && everyKey _ tree_5lrrlr) = true
  rw [ok_tree_5lrrll, ok_tree_5lrrlr]
  decide +kernel
def tree_5lrrrl : BinaryTree (List W) := (.node [v267,v0,v390,v2,v3,v4] (.node [v208,v0,v2,v52,v4,v5] (.node [v190,v0,v2,v3,v391,v5] (.node [v196,v16,v0,v2,v4,v5] (.node [v392,v41,v1,v2,v3,v4] (.node [v393,v41,v1,v2,v3,v4] .nil .nil) .nil) (.node [v190,v12,v0,v2,v3,v5] (.node [v196,v0,v2,v394,v4,v5] .nil .nil) .nil)) (.node [v208,v104,v209,v2,v3,v4] (.node [v208,v41,v209,v2,v3,v4] (.node [v395,v0,v373,v2,v3,v4] .nil .nil) .nil) (.node [v208,v0,v50,v3,v4,v5] .nil .nil))) (.node [v208,v209,v2,v3,v4,v169] (.node [v208,v396,v2,v3,v4,v5] (.node [v208,v397,v2,v3,v4,v5] (.node [v208,v0,v2,v3,v42,v5] .nil .nil) .nil) (.node [v208,v209,v2,v3,v4,v5] (.node [v208,v398,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v267,v103,v1,v2,v3,v4] (.node [v267,v25,v0,v2,v3,v4] (.node [v208,v2,v9,v3,v4,v5] .nil .nil) .nil) (.node [v267,v0,v373,v2,v3,v4] .nil .nil)))) (.node [v59,v0,v2,v3,v66,v5] (.node [v399,v0,v2,v3,v4,v5] (.node [v267,v0,v2,v3,v4,v400] (.node [v267,v0,v102,v3,v4,v5] (.node [v267,v0,v65,v2,v3,v4] .nil .nil) .nil) (.node [v399,v41,v0,v2,v3,v4] (.node [v267,v0,v2,v3,v4,v87] .nil .nil) .nil)) (.node [v59,v0,v125,v3,v4,v312] (.node [v59,v103,v2,v3,v4,v5] (.node [v59,v41,v0,v2,v3,v4] .nil .nil) .nil) (.node [v59,v0,v2,v64,v4,v5] .nil .nil))) (.node [v76,v41,v0,v2,v3,v4] (.node [v401,v0,v2,v3,v4,v5] (.node [v59,v67,v2,v3,v4,v5] (.node [v59,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v402,v0,v2,v3,v4,v5] .nil .nil)) (.node [v76,v0,v2,v3,v4,v73] (.node [v76,v0,v2,v3,v72,v5] (.node [v76,v0,v2,v70,v4,v5] .nil .nil) .nil) (.node [v76,v0,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrl : everyKey (rowOK 4 tree_4) tree_5lrrrl = true := by decide +kernel
def tree_5lrrrr : BinaryTree (List W) := (.node [v12,v0,v1,v2,v3,v5] (.node [v78,v0,v2,v3,v4,v108] (.node [v74,v0,v2,v3,v4,v5] (.node [v74,v0,v89,v3,v4,v5] (.node [v74,v41,v0,v2,v3,v4] (.node [v74,v88,v2,v4,v5,v211] .nil .nil) .nil) (.node [v74,v0,v2,v3,v4,v90] (.node [v74,v0,v2,v3,v92,v5] .nil .nil) .nil)) (.node [v78,v0,v101,v3,v4,v5] (.node [v78,v41,v0,v2,v3,v4] (.node [v78,v93,v2,v3,v5,v207] .nil .nil) .nil) (.node [v78,v0,v2,v107,v4,v5] .nil .nil))) (.node [v25,v0,v1,v2,v3,v4] (.node [v403,v41,v1,v2,v3,v4] (.node [v404,v0,v2,v3,v4,v5] (.node [v78,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v25,v0,v124,v2,v3,v4] .nil .nil)) (.node [v25,v0,v2,v3,v4,v308] (.node [v25,v0,v2,v3,v4,v5] (.node [v25,v0,v2,v3,v4] .nil .nil) .nil) (.node [v12,v0,v106,v2,v3,v5] .nil .nil)))) (.node [v6,v0,v1,v3,v4,v5] (.node [v16,v0,v2,v3,v4,v5] (.node [v12,v0,v2,v3,v5] (.node [v12,v0,v2,v3,v218,v5] (.node [v12,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v16,v0,v1,v2,v4,v5] (.node [v16,v0,v98,v2,v4,v5] .nil .nil) .nil)) (.node [v405,v41,v1,v2,v3,v4] (.node [v16,v0,v2,v4,v5] (.node [v16,v0,v2,v219,v4,v5] .nil .nil) .nil) (.node [v6,v0,v86,v3,v4,v5] .nil .nil))) (.node [v85,v0,v86,v3,v4,v5] (.node [v6,v0,v3,v4,v5] (.node [v6,v0,v120,v3,v4,v5] (.node [v6,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v85,v41,v1,v2,v3,v4] .nil .nil)) (.node [v88,v0,v91,v2,v4,v5] (.node [v88,v41,v1,v2,v4,v211] (.node [v79,v0,v1,v2,v4,v406] .nil .nil) .nil) (.node [v88,v0,v1,v89,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrr : everyKey (rowOK 4 tree_4) tree_5lrrrr = true := by decide +kernel
def tree_5lrrr : BinaryTree (List W) := .node [v407,v0,v2,v3,v4,v5] tree_5lrrrl tree_5lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrr : everyKey (rowOK 4 tree_4) tree_5lrrr = true := by
  change (_ && everyKey _ tree_5lrrrl && everyKey _ tree_5lrrrr) = true
  rw [ok_tree_5lrrrl, ok_tree_5lrrrr]
  decide +kernel
def tree_5lrr : BinaryTree (List W) := .node [v408,v41,v1,v2,v3,v4] tree_5lrrl tree_5lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrr : everyKey (rowOK 4 tree_4) tree_5lrr = true := by
  change (_ && everyKey _ tree_5lrrl && everyKey _ tree_5lrrr) = true
  rw [ok_tree_5lrrl, ok_tree_5lrrr]
  decide +kernel
def tree_5lr : BinaryTree (List W) := .node [v271,v32,v0,v1,v3,v4] tree_5lrl tree_5lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lr : everyKey (rowOK 4 tree_4) tree_5lr = true := by
  change (_ && everyKey _ tree_5lrl && everyKey _ tree_5lrr) = true
  rw [ok_tree_5lrl, ok_tree_5lrr]
  decide +kernel
def tree_5l : BinaryTree (List W) := .node [v409,v41,v1,v2,v3,v4] tree_5ll tree_5lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5l : everyKey (rowOK 4 tree_4) tree_5l = true := by
  change (_ && everyKey _ tree_5ll && everyKey _ tree_5lr) = true
  rw [ok_tree_5ll, ok_tree_5lr]
  decide +kernel
def tree_5rllll : BinaryTree (List W) := (.node [v99,v0,v1,v2,v3,v410] (.node [v411,v1,v2,v4,v5,v211] (.node [v88,v1,v2,v4,v5,v412] (.node [v88,v1,v89,v4,v5,v211] (.node [v88,v91,v2,v4,v5,v211] (.node [v88,v11,v1,v2,v4,v5] .nil .nil) .nil) (.node [v88,v1,v2,v4,v90,v211] (.node [v88,v1,v2,v92,v5,v211] .nil .nil) .nil)) (.node [v88,v1,v2,v4,v5,v211] (.node [v88,v1,v2,v4,v5,v360] (.node [v88,v1,v2,v4,v5,v387] .nil .nil) .nil) (.node [v411,v41,v1,v2,v3,v4] .nil .nil))) (.node [v413,v0,v1,v2,v3,v4] (.node [v414,v0,v1,v2,v3,v4] (.node [v415,v0,v1,v2,v3,v4] (.node [v416,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v84,v0,v1,v2,v3,v4] (.node [v84,v0,v86,v120,v3,v4] .nil .nil) .nil)) (.node [v95,v41,v1,v2,v3,v4] (.node [v97,v0,v98,v2,v4,v5] (.node [v97,v41,v1,v2,v3,v4] .nil .nil) .nil) (.node [v95,v0,v1,v96,v4,v5] .nil .nil)))) (.node [v93,v1,v2,v3,v5,v388] (.node [v93,v94,v2,v3,v5,v207] (.node [v93,v0,v1,v101,v3,v5] (.node [v93,v0,v94,v2,v3,v5] (.node [v93,v41,v1,v2,v3,v207] .nil .nil) .nil) (.node [v93,v17,v1,v2,v3,v5] (.node [v93,v0,v1,v2,v107,v5] .nil .nil) .nil)) (.node [v93,v1,v2,v3,v108,v207] (.node [v93,v1,v2,v107,v5,v207] (.node [v93,v1,v101,v3,v5,v207] .nil .nil) .nil) (.node [v93,v1,v2,v3,v5,v412] .nil .nil))) (.node [v417,v0,v1,v2,v3,v4] (.node [v418,v41,v1,v2,v3,v4] (.node [v93,v1,v2,v3,v5,v207] (.node [v93,v1,v2,v3,v5,v361] .nil .nil) .nil) (.node [v418,v1,v2,v3,v5,v207] .nil .nil)) (.node [v110,v41,v1,v2,v3,v4] (.node [v105,v0,v106,v2,v3,v5] (.node [v105,v41,v1,v2,v3,v4] .nil .nil) .nil) (.node [v110,v0,v1,v111,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllll : everyKey (rowOK 4 tree_4) tree_5rllll = true := by decide +kernel
def tree_5rlllr : BinaryTree (List W) := (.node [v41,v0,v1,v2,v37,v4] (.node [v41,v0,v65,v2,v3,v4] (.node [v41,v0,v106,v2,v3,v218] (.node [v41,v103,v1,v2,v3,v4] (.node [v41,v77,v1,v2,v3,v4] (.node [v419,v0,v1,v2,v29,v5] .nil .nil) .nil) (.node [v41,v0,v98,v2,v219,v4] (.node [v41,v0,v86,v120,v3,v4] .nil .nil) .nil)) (.node [v41,v0,v69,v2,v3,v4] (.node [v41,v0,v91,v2,v3,v4] (.node [v41,v0,v94,v2,v3,v4] .nil .nil) .nil) (.node [v41,v0,v68,v2,v3,v4] .nil .nil))) (.node [v41,v0,v1,v50,v3,v4] (.node [v41,v0,v1,v101,v3,v4] (.node [v41,v0,v1,v111,v3,v221] (.node [v41,v0,v1,v96,v217,v4] .nil .nil) .nil) (.node [v41,v0,v1,v49,v3,v4] (.node [v41,v0,v1,v89,v3,v4] .nil .nil) .nil)) (.node [v41,v0,v1,v2,v143,v4] (.node [v41,v0,v1,v2,v29,v222] (.node [v41,v0,v1,v102,v3,v4] .nil .nil) .nil) (.node [v41,v0,v1,v2,v100,v4] .nil .nil)))) (.node [v41,v0,v1,v2,v3,v92] (.node [v41,v0,v1,v2,v83,v4] (.node [v41,v0,v1,v2,v70,v4] (.node [v41,v0,v1,v2,v71,v4] (.node [v41,v0,v1,v2,v107,v4] .nil .nil) .nil) (.node [v41,v0,v1,v2,v52,v4] (.node [v41,v0,v1,v2,v48,v4] .nil .nil) .nil)) (.node [v41,v0,v1,v2,v3,v80] (.node [v41,v0,v1,v2,v3,v153] (.node [v41,v0,v1,v2,v64,v4] .nil .nil) .nil) (.node [v41,v0,v1,v2,v3,v44] .nil .nil))) (.node [v41,v0,v1,v2,v3,v82] (.node [v41,v0,v1,v2,v3,v51] (.node [v41,v0,v1,v2,v3,v72] (.node [v41,v0,v1,v2,v3,v63] .nil .nil) .nil) (.node [v41,v0,v1,v2,v3,v42] .nil .nil)) (.node [v41,v0,v1,v2,v3,v115] (.node [v41,v0,v1,v2,v3,v4] (.node [v41,v0,v1,v2,v3,v66] .nil .nil) .nil) (.node [v41,v0,v1,v2,v114,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllr : everyKey (rowOK 4 tree_4) tree_5rlllr = true := by decide +kernel
def tree_5rlll : BinaryTree (List W) := .node [v109,v0,v1,v2,v3,v4] tree_5rllll tree_5rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlll : everyKey (rowOK 4 tree_4) tree_5rlll = true := by
  change (_ && everyKey _ tree_5rllll && everyKey _ tree_5rlllr) = true
  rw [ok_tree_5rllll, ok_tree_5rlllr]
  decide +kernel
def tree_5rllrl : BinaryTree (List W) := (.node [v41,v126,v1,v2,v3,v4] (.node [v41,v205,v1,v2,v3,v4] (.node [v41,v372,v1,v2,v3,v4] (.node [v41,v420,v1,v2,v3,v4] (.node [v41,v398,v1,v2,v3,v4] (.node [v41,v396,v1,v2,v3,v4] .nil .nil) .nil) (.node [v41,v370,v1,v2,v3,v4] (.node [v41,v371,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v41,v421,v1,v2,v3,v4] (.node [v41,v422,v1,v2,v3,v4] (.node [v41,v423,v1,v2,v3,v4] .nil .nil) .nil) (.node [v41,v424,v1,v2,v3,v4] .nil .nil))) (.node [v41,v425,v1,v2,v3,v4] (.node [v41,v426,v1,v2,v3,v4] (.node [v41,v427,v1,v2,v3,v4] (.node [v41,v209,v1,v2,v3,v4] .nil .nil) .nil) (.node [v41,v428,v1,v2,v3,v4] (.node [v41,v429,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v41,v164,v1,v2,v3,v4] (.node [v41,v81,v1,v2,v3,v4] (.node [v41,v67,v1,v2,v3,v4] .nil .nil) .nil) (.node [v41,v430,v1,v2,v3,v4] .nil .nil)))) (.node [v41,v1,v2,v3,v4,v431] (.node [v41,v1,v2,v3,v4,v53] (.node [v41,v1,v127,v2,v3,v4] (.node [v41,v1,v432,v2,v3,v4] (.node [v41,v433,v1,v2,v3,v4] .nil .nil) .nil) (.node [v41,v1,v2,v3,v4,v75] (.node [v41,v1,v434,v2,v3,v4] .nil .nil) .nil)) (.node [v41,v1,v2,v3,v4,v435] (.node [v41,v1,v2,v3,v4,v169] (.node [v41,v1,v2,v3,v4,v167] .nil .nil) .nil) (.node [v41,v1,v2,v3,v4,v436] .nil .nil))) (.node [v41,v1,v2,v3,v4,v412] (.node [v41,v1,v2,v3,v4,v437] (.node [v41,v1,v2,v3,v4,v438] (.node [v41,v1,v2,v3,v4,v439] .nil .nil) .nil) (.node [v41,v1,v2,v3,v4,v440] .nil .nil)) (.node [v441,v0,v1,v2,v3,v4] (.node [v442,v0,v1,v2,v3,v4] (.node [v443,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v444,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrl : everyKey (rowOK 4 tree_4) tree_5rllrl = true := by decide +kernel
def tree_5rllrr : BinaryTree (List W) := (.node [v445,v0,v1,v2,v3,v4] (.node [v446,v0,v1,v2,v3,v4] (.node [v447,v0,v1,v2,v3,v4] (.node [v448,v0,v1,v2,v3,v4] (.node [v449,v0,v1,v2,v3,v4] (.node [v450,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v104,v0,v1,v2,v3,v4] (.node [v451,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v118,v0,v1,v2,v3,v4] (.node [v452,v0,v1,v2,v3,v4] (.node [v453,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v454,v0,v1,v2,v3,v4] .nil .nil))) (.node [v455,v0,v1,v2,v3,v4] (.node [v117,v0,v1,v2,v3,v4] (.node [v456,v0,v1,v2,v3,v4] (.node [v457,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v458,v0,v1,v2,v3,v4] (.node [v459,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v119,v0,v1,v2,v3,v4] (.node [v460,v0,v1,v2,v3,v4] (.node [v461,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v462,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v77,v1,v102,v3,v4,v5] (.node [v7,v1,v2,v3,v4] (.node [v463,v1,v2,v3,v4,v5] (.node [v464,v0,v1,v2,v3,v4] (.node [v465,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v7,v86,v1,v2,v3,v4] (.node [v7,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v77,v124,v1,v2,v3,v4] (.node [v7,v1,v2,v3,v4,v87] (.node [v7,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v77,v124,v2,v3,v4,v308] .nil .nil))) (.node [v466,v1,v2,v3,v4,v5] (.node [v77,v1,v2,v3,v4,v5] (.node [v77,v1,v2,v3,v82,v5] (.node [v77,v1,v2,v83,v4,v5] .nil .nil) .nil) (.node [v77,v1,v2,v3,v4,v312] .nil .nil)) (.node [v103,v65,v2,v3,v4,v5] (.node [v467,v1,v2,v3,v4,v5] (.node [v468,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v103,v1,v125,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrr : everyKey (rowOK 4 tree_4) tree_5rllrr = true := by decide +kernel
def tree_5rllr : BinaryTree (List W) := .node [v469,v0,v1,v2,v3,v4] tree_5rllrl tree_5rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllr : everyKey (rowOK 4 tree_4) tree_5rllr = true := by
  change (_ && everyKey _ tree_5rllrl && everyKey _ tree_5rllrr) = true
  rw [ok_tree_5rllrl, ok_tree_5rllrr]
  decide +kernel
def tree_5rll : BinaryTree (List W) := .node [v41,v397,v1,v2,v3,v4] tree_5rlll tree_5rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rll : everyKey (rowOK 4 tree_4) tree_5rll = true := by
  change (_ && everyKey _ tree_5rlll && everyKey _ tree_5rllr) = true
  rw [ok_tree_5rlll, ok_tree_5rllr]
  decide +kernel
def tree_5rlrll : BinaryTree (List W) := (.node [v0,v470,v1,v2,v3,v4] (.node [v471,v1,v2,v3,v4,v5] (.node [v472,v1,v2,v3,v4,v5] (.node [v103,v1,v2,v3,v4,v5] (.node [v103,v1,v2,v3,v66,v5] (.node [v103,v1,v2,v64,v4,v5] .nil .nil) .nil) (.node [v473,v1,v2,v3,v4,v5] (.node [v103,v1,v2,v3,v4,v308] .nil .nil) .nil)) (.node [v474,v1,v2,v3,v4,v5] (.node [v475,v1,v2,v3,v4,v5] (.node [v476,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v477,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v164,v1,v2,v3,v4] (.node [v478,v1,v2,v3,v4,v5] (.node [v479,v1,v2,v3,v4,v5] (.node [v480,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v481,v1,v2,v3,v4,v5] (.node [v482,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v483,v1,v2,v3,v4] (.node [v0,v484,v1,v2,v3,v4] (.node [v0,v485,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v486,v1,v2,v3,v4] .nil .nil)))) (.node [v0,v487,v1,v3,v4,v5] (.node [v0,v86,v488,v3,v4,v5] (.node [v0,v86,v489,v3,v4,v5] (.node [v0,v86,v490,v3,v4,v5] (.node [v0,v17,v1,v2,v3,v5] .nil .nil) .nil) (.node [v0,v86,v491,v3,v4,v5] (.node [v0,v86,v492,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v493,v1,v2,v3,v4] (.node [v0,v86,v120,v3,v4,v87] (.node [v0,v86,v120,v3,v4,v5] .nil .nil) .nil) (.node [v0,v494,v2,v3,v4,v5] .nil .nil))) (.node [v0,v98,v2,v219,v4,v5] (.node [v0,v98,v2,v495,v4,v5] (.node [v0,v98,v2,v496,v4,v5] (.node [v0,v11,v1,v2,v4,v5] .nil .nil) .nil) (.node [v0,v98,v2,v497,v4,v5] .nil .nil)) (.node [v0,v106,v2,v3,v498,v5] (.node [v0,v106,v2,v3,v499,v5] (.node [v0,v106,v2,v3,v500,v5] .nil .nil) .nil) (.node [v0,v106,v2,v3,v218,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrll : everyKey (rowOK 4 tree_4) tree_5rlrll = true := by decide +kernel
def tree_5rlrlr : BinaryTree (List W) := (.node [v0,v91,v2,v3,v4,v90] (.node [v0,v94,v2,v107,v4,v5] (.node [v0,v124,v2,v3,v4,v308] (.node [v0,v124,v2,v3,v82,v308] (.node [v0,v124,v2,v83,v4,v308] (.node [v0,v124,v102,v3,v4,v308] .nil .nil) .nil) (.node [v0,v124,v2,v3,v4,v87] (.node [v0,v124,v2,v3,v4,v358] .nil .nil) .nil)) (.node [v0,v501,v2,v3,v4,v5] (.node [v0,v113,v2,v3,v4,v5] (.node [v0,v126,v2,v3,v4,v308] .nil .nil) .nil) (.node [v0,v94,v101,v3,v4,v5] .nil .nil))) (.node [v0,v502,v2,v3,v4,v5] (.node [v0,v94,v2,v3,v4,v5] (.node [v0,v94,v2,v3,v4,v108] (.node [v0,v94,v2,v3,v154,v5] .nil .nil) .nil) (.node [v0,v503,v2,v3,v4,v5] (.node [v0,v504,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v91,v2,v145,v4,v5] (.node [v0,v91,v89,v3,v4,v5] (.node [v0,v505,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v91,v2,v3,v92,v5] .nil .nil)))) (.node [v0,v506,v2,v3,v4,v5] (.node [v0,v68,v2,v70,v4,v5] (.node [v0,v507,v2,v3,v4,v5] (.node [v0,v508,v2,v3,v4,v5] (.node [v0,v91,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v69,v2,v3,v4,v5] (.node [v0,v509,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v68,v2,v3,v4,v5] (.node [v0,v68,v2,v3,v4,v73] (.node [v0,v68,v2,v3,v72,v5] .nil .nil) .nil) (.node [v0,v510,v2,v3,v4,v5] .nil .nil))) (.node [v0,v65,v2,v3,v66,v5] (.node [v0,v65,v125,v3,v4,v312] (.node [v0,v65,v125,v3,v4,v5] (.node [v0,v511,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v65,v2,v64,v4,v5] .nil .nil)) (.node [v0,v65,v2,v3,v4,v308] (.node [v0,v65,v2,v3,v4,v87] (.node [v0,v65,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v220,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlr : everyKey (rowOK 4 tree_4) tree_5rlrlr = true := by decide +kernel
def tree_5rlrl : BinaryTree (List W) := .node [v0,v124,v102,v3,v4,v5] tree_5rlrll tree_5rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrl : everyKey (rowOK 4 tree_4) tree_5rlrl = true := by
  change (_ && everyKey _ tree_5rlrll && everyKey _ tree_5rlrlr) = true
  rw [ok_tree_5rlrll, ok_tree_5rlrlr]
  decide +kernel
def tree_5rlrrl : BinaryTree (List W) := (.node [v0,v1,v111,v3,v512,v5] (.node [v0,v1,v513,v2,v4,v5] (.node [v0,v514,v2,v3,v4,v5] (.node [v0,v515,v2,v3,v4,v5] (.node [v0,v516,v2,v3,v4,v5] (.node [v0,v517,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v518,v2,v3,v4,v5] (.node [v0,v519,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v520,v2,v3,v4,v5] (.node [v0,v521,v2,v3,v4,v5] (.node [v0,v522,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v523,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v96,v524,v4,v5] (.node [v0,v1,v525,v2,v3,v5] (.node [v0,v1,v19,v3,v4,v5] (.node [v0,v1,v526,v2,v4,v5] .nil .nil) .nil) (.node [v0,v1,v96,v527,v4,v5] (.node [v0,v1,v528,v2,v3,v5] .nil .nil) .nil)) (.node [v0,v1,v111,v3,v529,v5] (.node [v0,v1,v96,v217,v4,v5] (.node [v0,v1,v96,v530,v4,v5] .nil .nil) .nil) (.node [v0,v1,v111,v3,v531,v5] .nil .nil)))) (.node [v0,v1,v101,v3,v154,v5] (.node [v0,v1,v125,v3,v4,v312] (.node [v0,v1,v125,v3,v66,v312] (.node [v0,v1,v125,v64,v4,v312] (.node [v0,v1,v111,v3,v221,v5] .nil .nil) .nil) (.node [v0,v1,v125,v3,v4,v87] (.node [v0,v1,v125,v3,v4,v386] .nil .nil) .nil)) (.node [v0,v1,v532,v3,v4,v5] (.node [v0,v1,v112,v3,v4,v5] (.node [v0,v1,v127,v3,v4,v312] .nil .nil) .nil) (.node [v0,v1,v101,v107,v4,v5] .nil .nil))) (.node [v0,v1,v533,v3,v4,v5] (.node [v0,v1,v534,v3,v4,v5] (.node [v0,v1,v101,v3,v4,v5] (.node [v0,v1,v101,v3,v4,v108] .nil .nil) .nil) (.node [v0,v1,v535,v3,v4,v5] .nil .nil)) (.node [v0,v1,v89,v3,v92,v5] (.node [v0,v1,v89,v145,v4,v5] (.node [v0,v1,v536,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v89,v3,v4,v90] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrl : everyKey (rowOK 4 tree_4) tree_5rlrrl = true := by decide +kernel
def tree_5rlrrr : BinaryTree (List W) := (.node [v0,v1,v537,v3,v4,v5] (.node [v0,v1,v538,v3,v4,v5] (.node [v0,v1,v50,v3,v42,v5] (.node [v0,v1,v539,v3,v4,v5] (.node [v0,v1,v540,v3,v4,v5] (.node [v0,v1,v541,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v50,v52,v4,v5] (.node [v0,v1,v49,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v542,v3,v4,v5] (.node [v0,v1,v50,v3,v4,v5] (.node [v0,v1,v50,v3,v4,v54] .nil .nil) .nil) (.node [v0,v1,v543,v3,v4,v5] .nil .nil))) (.node [v0,v1,v102,v3,v4,v312] (.node [v0,v1,v102,v3,v4,v5] (.node [v0,v1,v102,v3,v82,v5] (.node [v0,v1,v102,v83,v4,v5] .nil .nil) .nil) (.node [v0,v1,v102,v3,v4,v87] .nil .nil)) (.node [v0,v1,v544,v3,v4,v5] (.node [v0,v1,v545,v3,v4,v5] (.node [v0,v1,v223,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v546,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v547,v3,v5] (.node [v0,v1,v548,v3,v4,v5] (.node [v0,v1,v549,v3,v4,v5] (.node [v0,v1,v550,v3,v4,v5] (.node [v0,v1,v551,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v552,v3,v4,v5] (.node [v0,v1,v553,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v554,v4,v5] (.node [v0,v1,v2,v555,v4,v5] (.node [v0,v1,v556,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v557,v3,v5] .nil .nil))) (.node [v0,v1,v2,v29,v43,v222] (.node [v0,v1,v2,v29,v4,v43] (.node [v0,v1,v2,v29,v3,v43] (.node [v0,v1,v2,v29,v145,v154] .nil .nil) .nil) (.node [v0,v1,v2,v29,v43] .nil .nil)) (.node [v0,v1,v2,v29,v558,v5] (.node [v0,v1,v2,v29,v559,v5] (.node [v0,v1,v2,v29,v43,v5] .nil .nil) .nil) (.node [v0,v1,v2,v29,v560,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrr : everyKey (rowOK 4 tree_4) tree_5rlrrr = true := by decide +kernel
def tree_5rlrr : BinaryTree (List W) := .node [v0,v1,v89,v3,v4,v5] tree_5rlrrl tree_5rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrr : everyKey (rowOK 4 tree_4) tree_5rlrr = true := by
  change (_ && everyKey _ tree_5rlrrl && everyKey _ tree_5rlrrr) = true
  rw [ok_tree_5rlrrl, ok_tree_5rlrrr]
  decide +kernel
def tree_5rlr : BinaryTree (List W) := .node [v0,v561,v2,v3,v4,v5] tree_5rlrl tree_5rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlr : everyKey (rowOK 4 tree_4) tree_5rlr = true := by
  change (_ && everyKey _ tree_5rlrl && everyKey _ tree_5rlrr) = true
  rw [ok_tree_5rlrl, ok_tree_5rlrr]
  decide +kernel
def tree_5rl : BinaryTree (List W) := .node [v103,v1,v125,v3,v4,v312] tree_5rll tree_5rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rl : everyKey (rowOK 4 tree_4) tree_5rl = true := by
  change (_ && everyKey _ tree_5rll && everyKey _ tree_5rlr) = true
  rw [ok_tree_5rll, ok_tree_5rlr]
  decide +kernel
def tree_5rrlll : BinaryTree (List W) := (.node [v0,v1,v2,v155,v4,v167] (.node [v0,v1,v2,v145,v92,v5] (.node [v0,v1,v2,v145,v114,v4] (.node [v0,v1,v2,v562,v4,v5] (.node [v0,v1,v2,v563,v4,v5] (.node [v0,v1,v2,v29,v222,v5] .nil .nil) .nil) (.node [v0,v1,v2,v145,v3,v44] (.node [v0,v1,v2,v145,v3,v153] .nil .nil) .nil)) (.node [v0,v1,v2,v145,v44,v5] (.node [v0,v1,v2,v145,v44,v4] (.node [v0,v1,v2,v145,v44] .nil .nil) .nil) (.node [v0,v1,v2,v145,v44,v304] .nil .nil))) (.node [v0,v1,v2,v145,v4,v564] (.node [v0,v1,v2,v145,v4,v565] (.node [v0,v1,v2,v145,v4,v168] (.node [v0,v1,v2,v145,v4,v559] .nil .nil) .nil) (.node [v0,v1,v2,v145,v4,v566] (.node [v0,v1,v2,v145,v4,v406] .nil .nil) .nil)) (.node [v0,v1,v2,v152,v4,v166] (.node [v0,v1,v2,v152,v4,v5] (.node [v0,v1,v2,v145,v4,v304] .nil .nil) .nil) (.node [v0,v1,v2,v155,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v143,v4,v304] (.node [v0,v1,v2,v143,v153] (.node [v0,v1,v2,v143,v3,v153] (.node [v0,v1,v2,v150,v4,v169] (.node [v0,v1,v2,v150,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v143,v154,v4] (.node [v0,v1,v2,v143,v114,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v143,v4,v5] (.node [v0,v1,v2,v143,v153,v5] (.node [v0,v1,v2,v143,v153,v4] .nil .nil) .nil) (.node [v0,v1,v2,v143,v4,v168] .nil .nil))) (.node [v0,v1,v2,v100,v4,v5] (.node [v0,v1,v2,v225,v4,v5] (.node [v0,v1,v2,v226,v4,v5] (.node [v0,v1,v2,v143,v115,v5] .nil .nil) .nil) (.node [v0,v1,v2,v224,v4,v5] .nil .nil)) (.node [v0,v1,v2,v37,v3,v154] (.node [v0,v1,v2,v160,v4,v5] (.node [v0,v1,v2,v157,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v37,v154] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlll : everyKey (rowOK 4 tree_4) tree_5rrlll = true := by decide +kernel
def tree_5rrllr : BinaryTree (List W) := (.node [v0,v1,v2,v567,v4,v5] (.node [v0,v1,v2,v107,v4,v5] (.node [v0,v1,v2,v568,v4,v5] (.node [v0,v1,v2,v37,v4,v5] (.node [v0,v1,v2,v37,v154,v320] (.node [v0,v1,v2,v37,v154,v5] .nil .nil) .nil) (.node [v0,v1,v2,v569,v4,v5] (.node [v0,v1,v2,v162,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v107,v154,v5] (.node [v0,v1,v2,v570,v4,v5] (.node [v0,v1,v2,v571,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v107,v4,v108] .nil .nil))) (.node [v0,v1,v2,v70,v72,v5] (.node [v0,v1,v2,v572,v4,v5] (.node [v0,v1,v2,v573,v4,v5] (.node [v0,v1,v2,v574,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v71,v4,v5] (.node [v0,v1,v2,v575,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v576,v4,v5] (.node [v0,v1,v2,v70,v4,v5] (.node [v0,v1,v2,v70,v4,v73] .nil .nil) .nil) (.node [v0,v1,v2,v577,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v83,v4,v5] (.node [v0,v1,v2,v578,v4,v5] (.node [v0,v1,v2,v52,v4,v54] (.node [v0,v1,v2,v52,v42,v5] (.node [v0,v1,v2,v48,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v579,v4,v5] (.node [v0,v1,v2,v52,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v122,v4,v87] (.node [v0,v1,v2,v122,v4,v5] (.node [v0,v1,v2,v580,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v83,v82,v5] .nil .nil))) (.node [v0,v1,v2,v64,v4,v5] (.node [v0,v1,v2,v581,v4,v5] (.node [v0,v1,v2,v582,v4,v5] (.node [v0,v1,v2,v227,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v64,v66,v5] .nil .nil)) (.node [v0,v1,v2,v583,v4,v5] (.node [v0,v1,v2,v584,v4,v5] (.node [v0,v1,v2,v229,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v585,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllr : everyKey (rowOK 4 tree_4) tree_5rrllr = true := by decide +kernel
def tree_5rrll : BinaryTree (List W) := .node [v0,v1,v2,v37,v154,v4] tree_5rrlll tree_5rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrll : everyKey (rowOK 4 tree_4) tree_5rrll = true := by
  change (_ && everyKey _ tree_5rrlll && everyKey _ tree_5rrllr) = true
  rw [ok_tree_5rrlll, ok_tree_5rrllr]
  decide +kernel
def tree_5rrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v147,v168] (.node [v0,v1,v2,v3,v586,v4] (.node [v0,v1,v2,v587,v4,v5] (.node [v0,v1,v2,v588,v4,v5] (.node [v0,v1,v2,v589,v4,v5] (.node [v0,v1,v2,v590,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v591,v4,v5] (.node [v0,v1,v2,v592,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v593,v5] (.node [v0,v1,v2,v594,v4,v5] (.node [v0,v1,v2,v595,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v596,v5] .nil .nil))) (.node [v0,v1,v2,v3,v154,v410] (.node [v0,v1,v2,v3,v154,v558] (.node [v0,v1,v2,v3,v154,v115] (.node [v0,v1,v2,v3,v597,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v154,v565] (.node [v0,v1,v2,v3,v154,v166] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v154,v320] (.node [v0,v1,v2,v3,v154,v598] (.node [v0,v1,v2,v3,v154,v599] .nil .nil) .nil) (.node [v0,v1,v2,v3,v147,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v230,v5] (.node [v0,v1,v2,v3,v153,v5] (.node [v0,v1,v2,v3,v151,v5] (.node [v0,v1,v2,v3,v156,v167] (.node [v0,v1,v2,v3,v156,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v153,v115] (.node [v0,v1,v2,v3,v151,v169] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v228,v5] (.node [v0,v1,v2,v3,v153,v320] (.node [v0,v1,v2,v3,v153,v166] .nil .nil) .nil) (.node [v0,v1,v2,v3,v231,v5] .nil .nil))) (.node [v0,v1,v2,v3,v159,v5] (.node [v0,v1,v2,v3,v149,v5] (.node [v0,v1,v2,v3,v146,v5] (.node [v0,v1,v2,v3,v80,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v44,v5] .nil .nil)) (.node [v0,v1,v2,v3,v600,v5] (.node [v0,v1,v2,v3,v601,v5] (.node [v0,v1,v2,v3,v602,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v603,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrl : everyKey (rowOK 4 tree_4) tree_5rrlrl = true := by decide +kernel
def tree_5rrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v604,v5] (.node [v0,v1,v2,v3,v605,v5] (.node [v0,v1,v2,v3,v63,v5] (.node [v0,v1,v2,v3,v606,v5] (.node [v0,v1,v2,v3,v607,v5] (.node [v0,v1,v2,v3,v92,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v608,v5] (.node [v0,v1,v2,v3,v609,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v610,v5] (.node [v0,v1,v2,v3,v72,v5] (.node [v0,v1,v2,v3,v72,v73] .nil .nil) .nil) (.node [v0,v1,v2,v3,v611,v5] .nil .nil))) (.node [v0,v1,v2,v3,v612,v5] (.node [v0,v1,v2,v3,v42,v5] (.node [v0,v1,v2,v3,v42,v54] (.node [v0,v1,v2,v3,v51,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v613,v5] (.node [v0,v1,v2,v3,v614,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v82,v5] (.node [v0,v1,v2,v3,v123,v87] (.node [v0,v1,v2,v3,v123,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v234,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v615,v5] (.node [v0,v1,v2,v3,v616,v5] (.node [v0,v1,v2,v3,v233,v5] (.node [v0,v1,v2,v3,v66,v5] (.node [v0,v1,v2,v3,v617,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v618,v5] (.node [v0,v1,v2,v3,v619,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v620,v5] (.node [v0,v1,v2,v3,v621,v5] (.node [v0,v1,v2,v3,v622,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v623,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v624] (.node [v0,v1,v2,v3,v625,v5] (.node [v0,v1,v2,v3,v626,v5] (.node [v0,v1,v2,v3,v627,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v628,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v43] (.node [v0,v1,v2,v3,v4,v140] (.node [v0,v1,v2,v3,v4,v138] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v142] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrr : everyKey (rowOK 4 tree_4) tree_5rrlrr = true := by decide +kernel
def tree_5rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v92,v90] tree_5rrlrl tree_5rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlr : everyKey (rowOK 4 tree_4) tree_5rrlr = true := by
  change (_ && everyKey _ tree_5rrlrl && everyKey _ tree_5rrlrr) = true
  rw [ok_tree_5rrlrl, ok_tree_5rrlrr]
  decide +kernel
def tree_5rrl : BinaryTree (List W) := .node [v0,v1,v2,v629,v4,v5] tree_5rrll tree_5rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrl : everyKey (rowOK 4 tree_4) tree_5rrl = true := by
  change (_ && everyKey _ tree_5rrll && everyKey _ tree_5rrlr) = true
  rw [ok_tree_5rrll, ok_tree_5rrlr]
  decide +kernel
def tree_5rrrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v630] (.node [v0,v1,v2,v3,v4,v631] (.node [v0,v1,v2,v3,v4,v108] (.node [v0,v1,v2,v3,v4,v632] (.node [v0,v1,v2,v3,v4,v141] (.node [v0,v1,v2,v3,v4,v633] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v634] (.node [v0,v1,v2,v3,v4,v635] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v636] (.node [v0,v1,v2,v3,v4,v637] (.node [v0,v1,v2,v3,v4,v638] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v639] .nil .nil))) (.node [v0,v1,v2,v3,v4,v73] (.node [v0,v1,v2,v3,v4,v640] (.node [v0,v1,v2,v3,v4,v641] (.node [v0,v1,v2,v3,v4,v90] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v642] (.node [v0,v1,v2,v3,v4,v643] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v644] (.node [v0,v1,v2,v3,v4,v645] (.node [v0,v1,v2,v3,v4,v646] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v54] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v647] (.node [v0,v1,v2,v3,v4,v648] (.node [v0,v1,v2,v3,v4,v649] (.node [v0,v1,v2,v3,v4,v650] (.node [v0,v1,v2,v3,v4,v651] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v652] (.node [v0,v1,v2,v3,v4,v653] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v654] (.node [v0,v1,v2,v3,v4,v655] (.node [v0,v1,v2,v3,v4,v656] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v657] .nil .nil))) (.node [v0,v1,v2,v3,v4,v658] (.node [v0,v1,v2,v3,v4,v659] (.node [v0,v1,v2,v3,v4,v5] (.node [v0,v1,v2,v3,v4,v660] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v661] .nil .nil)) (.node [v0,v1,v2,v3,v4,v662] (.node [v0,v1,v2,v3,v4,v663] (.node [v0,v1,v2,v3,v4,v664] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v665] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrll : everyKey (rowOK 4 tree_4) tree_5rrrll = true := by decide +kernel
def tree_5rrrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v666] (.node [v0,v1,v2,v3,v4,v166] (.node [v0,v1,v2,v3,v4,v75] (.node [v0,v1,v2,v3,v4,v667] (.node [v0,v1,v2,v3,v4,v668] (.node [v0,v1,v2,v3,v4,v669] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v670] (.node [v0,v1,v2,v3,v4,v671] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v672] (.node [v0,v1,v2,v3,v4,v673] (.node [v0,v1,v2,v3,v4,v53] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v674] .nil .nil))) (.node [v0,v1,v2,v3,v4,v169] (.node [v0,v1,v2,v3,v4,v168] (.node [v0,v1,v2,v3,v4,v675] (.node [v0,v1,v2,v3,v4,v676] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v167] (.node [v0,v1,v2,v3,v4,v677] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v678] (.node [v0,v1,v2,v3,v4,v679] (.node [v0,v1,v2,v3,v4,v680] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v681] .nil .nil)))) (.node [v0,v1,v2,v3,v682,v5] (.node [v0,v1,v2,v3,v683,v5] (.node [v0,v1,v2,v3,v4,v684] (.node [v0,v1,v2,v3,v4,v87] (.node [v0,v1,v2,v3,v4,v57] .nil .nil) .nil) (.node [v0,v1,v2,v3,v685,v5] (.node [v0,v1,v2,v3,v4,v686] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v235,v5] (.node [v0,v1,v2,v3,v687,v5] (.node [v0,v1,v2,v3,v688,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v689,v5] .nil .nil))) (.node [v0,v1,v2,v3,v237,v5] (.node [v0,v1,v2,v3,v690,v5] (.node [v0,v1,v2,v3,v691,v5] (.node [v0,v1,v2,v3,v232,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v238,v5] .nil .nil)) (.node [v0,v1,v2,v3,v115,v5] (.node [v0,v1,v2,v3,v239,v5] (.node [v0,v1,v2,v3,v236,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v692,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlr : everyKey (rowOK 4 tree_4) tree_5rrrlr = true := by decide +kernel
def tree_5rrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v693] tree_5rrrll tree_5rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrl : everyKey (rowOK 4 tree_4) tree_5rrrl = true := by
  change (_ && everyKey _ tree_5rrrll && everyKey _ tree_5rrrlr) = true
  rw [ok_tree_5rrrll, ok_tree_5rrrlr]
  decide +kernel
def tree_5rrrrl : BinaryTree (List W) := (.node [v0,v1,v2,v694,v4,v5] (.node [v0,v1,v2,v695,v4,v5] (.node [v0,v1,v2,v696,v4,v5] (.node [v0,v1,v2,v3,v697,v5] (.node [v0,v1,v2,v3,v698,v5] (.node [v0,v1,v2,v3,v699,v5] .nil .nil) .nil) (.node [v0,v1,v2,v700,v4,v5] (.node [v0,v1,v2,v3,v701,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v243,v4,v5] (.node [v0,v1,v2,v702,v4,v5] (.node [v0,v1,v2,v703,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v704,v4,v5] .nil .nil))) (.node [v0,v1,v2,v240,v4,v5] (.node [v0,v1,v2,v705,v4,v5] (.node [v0,v1,v2,v706,v4,v5] (.node [v0,v1,v2,v242,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v244,v4,v5] (.node [v0,v1,v2,v241,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v114,v4,v5] (.node [v0,v1,v2,v114,v153,v5] (.node [v0,v1,v2,v245,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v114,v115,v5] .nil .nil)))) (.node [v0,v707,v2,v3,v4,v5] (.node [v0,v1,v708,v3,v4,v5] (.node [v0,v1,v2,v709,v4,v5] (.node [v0,v1,v2,v710,v4,v5] (.node [v0,v1,v2,v711,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v712,v4,v5] (.node [v0,v1,v2,v713,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v272,v3,v4,v5] (.node [v0,v1,v714,v3,v4,v5] (.node [v0,v1,v715,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v716,v3,v4,v5] .nil .nil))) (.node [v0,v2,v9,v3,v4,v5] (.node [v0,v252,v2,v3,v4,v5] (.node [v0,v717,v2,v3,v4,v5] (.node [v0,v718,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v719,v2,v3,v4,v5] .nil .nil)) (.node [v720,v1,v2,v3,v4,v5] (.node [v721,v1,v2,v3,v4,v5] (.node [v722,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v249,v164,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrl : everyKey (rowOK 4 tree_4) tree_5rrrrl = true := by decide +kernel
def tree_5rrrrr : BinaryTree (List W) := (.node [v81,v1,v102,v3,v4,v5] (.node [v209,v2,v9,v3,v4,v5] (.node [v205,v1,v2,v3,v4,v75] (.node [v200,v11,v1,v2,v4,v5] (.node [v192,v17,v1,v2,v3,v5] (.node [v249,v1,v2,v3,v4,v169] .nil .nil) .nil) (.node [v205,v1,v2,v3,v4,v73] (.node [v205,v1,v19,v3,v4,v5] .nil .nil) .nil)) (.node [v209,v1,v2,v3,v4,v53] (.node [v209,v1,v2,v3,v4,v54] (.node [v205,v1,v723,v3,v4,v5] .nil .nil) .nil) (.node [v209,v724,v2,v3,v4,v5] .nil .nil))) (.node [v67,v1,v2,v64,v4,v5] (.node [v67,v65,v2,v3,v4,v5] (.node [v725,v1,v2,v3,v4,v87] (.node [v725,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v67,v1,v125,v3,v4,v312] .nil .nil)) (.node [v67,v1,v2,v3,v4,v167] (.node [v67,v1,v2,v3,v4,v5] (.node [v67,v1,v2,v3,v66,v5] .nil .nil) .nil) (.node [v81,v124,v2,v3,v4,v308] .nil .nil)))) (.node [v17,v1,v2,v3,v5,v207] (.node [v164,v1,v2,v3,v4] (.node [v81,v1,v2,v3,v4,v5] (.node [v81,v1,v2,v3,v82,v5] (.node [v81,v1,v2,v83,v4,v5] .nil .nil) .nil) (.node [v726,v1,v2,v3,v4,v5] (.node [v81,v1,v2,v3,v4,v169] .nil .nil) .nil)) (.node [v17,v1,v2,v3,v4,v5] (.node [v164,v1,v2,v3,v4,v440] (.node [v164,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v17,v1,v2,v3,v5] .nil .nil))) (.node [v1,v19,v3,v4,v5] (.node [v11,v1,v2,v4,v5,v211] (.node [v11,v1,v2,v4,v5] (.node [v11,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1,v19,v2,v3,v4,v5] .nil .nil)) (.node [v2,v9,v3,v4,v5] (.node [v1,v2,v9,v3,v4,v5] (.node [v1,v19,v3,v4,v5,v210] .nil .nil) .nil) (.node [v2,v9,v3,v4,v5,v201] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrr : everyKey (rowOK 4 tree_4) tree_5rrrrr = true := by decide +kernel
def tree_5rrrr : BinaryTree (List W) := .node [v249,v1,v2,v3,v4,v167] tree_5rrrrl tree_5rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrr : everyKey (rowOK 4 tree_4) tree_5rrrr = true := by
  change (_ && everyKey _ tree_5rrrrl && everyKey _ tree_5rrrrr) = true
  rw [ok_tree_5rrrrl, ok_tree_5rrrrr]
  decide +kernel
def tree_5rrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v727,v5] tree_5rrrl tree_5rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrr : everyKey (rowOK 4 tree_4) tree_5rrr = true := by
  change (_ && everyKey _ tree_5rrrl && everyKey _ tree_5rrrr) = true
  rw [ok_tree_5rrrl, ok_tree_5rrrr]
  decide +kernel
def tree_5rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v728] tree_5rrl tree_5rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rr : everyKey (rowOK 4 tree_4) tree_5rr = true := by
  change (_ && everyKey _ tree_5rrl && everyKey _ tree_5rrr) = true
  rw [ok_tree_5rrl, ok_tree_5rrr]
  decide +kernel
def tree_5r : BinaryTree (List W) := .node [v0,v1,v2,v29,v729,v5] tree_5rl tree_5rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5r : everyKey (rowOK 4 tree_4) tree_5r = true := by
  change (_ && everyKey _ tree_5rl && everyKey _ tree_5rr) = true
  rw [ok_tree_5rl, ok_tree_5rr]
  decide +kernel
def tree_5 : BinaryTree (List W) := .node [v88,v0,v1,v2,v92,v5] tree_5l tree_5r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5 : everyKey (rowOK 4 tree_4) tree_5 = true := by
  change (_ && everyKey _ tree_5l && everyKey _ tree_5r) = true
  rw [ok_tree_5l, ok_tree_5r]
  decide +kernel
theorem closed_5 : Closed 5 tree_5 := closed_next 4 (by decide) tree_5 tree_4 closed_4 ok_tree_5
def tree_6lllll : BinaryTree (List W) := (.node [v730,v0,v1,v2,v3,v4,v5] (.node [v731,v0,v1,v2,v3,v4,v5] (.node [v732,v0,v1,v2,v3,v4,v5] (.node [v733,v0,v1,v2,v3,v4,v5] (.node [v733,v41,v0,v1,v2,v3,v4] (.node [v733,v10,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v734,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v177,v0,v1,v2,v3,v4,v5] (.node [v177,v10,v0,v1,v2,v3,v4] (.node [v735,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v736,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v737,v0,v1,v2,v3,v4,v5] (.node [v176,v0,v1,v2,v3,v4,v5] (.node [v176,v10,v0,v1,v2,v3,v4] (.node [v738,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v739,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v740,v0,v1,v2,v3,v4,v5] (.node [v741,v0,v1,v2,v3,v4,v5] (.node [v742,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v743,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v179,v0,v1,v2,v3,v4,v5] (.node [v744,v0,v1,v2,v3,v4,v5] (.node [v745,v0,v1,v2,v3,v4,v5] (.node [v746,v0,v1,v2,v3,v4,v5] (.node [v747,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v748,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v749,v0,v1,v2,v3,v4,v5] (.node [v750,v0,v1,v2,v3,v4,v5] (.node [v751,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v752,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v174,v0,v1,v2,v3,v4,v5] (.node [v178,v10,v0,v1,v2,v3,v4] (.node [v753,v0,v1,v2,v3,v4,v5] (.node [v754,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v178,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v182,v10,v0,v1,v2,v3,v4] (.node [v755,v0,v1,v2,v3,v4,v5] (.node [v756,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v182,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllll : everyKey (rowOK 5 tree_5) tree_6lllll = true := by decide +kernel
def tree_6llllr : BinaryTree (List W) := (.node [v10,v263,v0,v1,v2,v3,v4] (.node [v187,v10,v0,v1,v2,v3,v4] (.node [v173,v0,v1,v2,v3,v4,v5] (.node [v180,v0,v1,v2,v3,v4,v5] (.node [v181,v0,v1,v2,v3,v4,v5] (.node [v757,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v173,v10,v0,v1,v2,v3,v4] .nil .nil)) (.node [v183,v10,v0,v1,v2,v3,v4] (.node [v186,v0,v1,v2,v3,v4,v5] (.node [v186,v10,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v183,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v10,v266,v0,v1,v2,v3,v4] (.node [v10,v246,v0,v1,v2,v3,v4] (.node [v10,v10,v0,v1,v2,v3,v4] (.node [v187,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v10,v262,v0,v1,v2,v3,v4] .nil .nil)) (.node [v10,v171,v0,v1,v2,v3,v4] (.node [v10,v189,v0,v1,v2,v3,v4] (.node [v10,v270,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v10,v193,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v10,v172,v0,v1,v2,v3,v4] (.node [v10,v247,v0,v1,v2,v3,v4] (.node [v10,v197,v0,v1,v2,v3,v4] (.node [v10,v195,v0,v1,v2,v3,v4] (.node [v10,v191,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v10,v194,v0,v1,v2,v3,v4] .nil .nil)) (.node [v10,v40,v0,v1,v2,v3,v4] (.node [v10,v202,v0,v1,v2,v3,v4] (.node [v10,v199,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v10,v198,v0,v1,v2,v3,v4] .nil .nil))) (.node [v10,v196,v0,v1,v2,v3,v4] (.node [v10,v203,v0,v1,v2,v3,v4] (.node [v10,v271,v0,v1,v2,v3,v4] (.node [v10,v204,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v10,v62,v0,v1,v2,v3,v4] .nil .nil)) (.node [v10,v208,v0,v1,v2,v3,v4] (.node [v10,v190,v0,v1,v2,v3,v4] .nil .nil) (.node [v10,v267,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllr : everyKey (rowOK 5 tree_5) tree_6llllr = true := by decide +kernel
def tree_6llll : BinaryTree (List W) := .node [v758,v0,v1,v2,v3,v4,v5] tree_6lllll tree_6llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llll : everyKey (rowOK 5 tree_5) tree_6llll = true := by
  change (_ && everyKey _ tree_6lllll && everyKey _ tree_6llllr) = true
  rw [ok_tree_6lllll, ok_tree_6llllr]
  decide +kernel
def tree_6lllrl : BinaryTree (List W) := (.node [v10,v0,v1,v127,v2,v3,v4] (.node [v10,v0,v209,v1,v2,v3,v4] (.node [v10,v0,v0,v1,v2,v3,v4] (.node [v10,v41,v1,v2,v3,v4] (.node [v10,v41,v0,v1,v2,v3,v4] (.node [v10,v93,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v10,v41,v1,v2,v3,v4,v5] .nil .nil)) (.node [v10,v0,v200,v1,v2,v3,v4] (.node [v10,v0,v192,v1,v2,v3,v4] (.node [v10,v0,v249,v1,v2,v3,v4] .nil .nil) .nil) (.node [v10,v0,v205,v1,v2,v3,v4] .nil .nil))) (.node [v10,v0,v126,v1,v2,v3,v4] (.node [v10,v0,v106,v1,v2,v3,v4] (.node [v10,v0,v98,v1,v2,v3,v4] (.node [v10,v0,v86,v1,v2,v3,v4] .nil .nil) .nil) (.node [v10,v0,v124,v1,v2,v3,v4] .nil .nil)) (.node [v10,v0,v1,v111,v2,v3,v4] (.node [v10,v0,v1,v96,v2,v3,v4] (.node [v10,v0,v1,v184,v2,v3,v4] .nil .nil) .nil) (.node [v10,v0,v1,v125,v2,v3,v4] .nil .nil)))) (.node [v10,v0,v1,v2,v3,v217,v4] (.node [v10,v0,v1,v2,v143,v3,v4] (.node [v10,v0,v1,v2,v29,v3,v4] (.node [v10,v0,v1,v2,v120,v3,v4] (.node [v10,v0,v1,v2,v188,v3,v4] .nil .nil) .nil) (.node [v10,v0,v1,v2,v145,v3,v4] .nil .nil)) (.node [v10,v0,v1,v2,v3,v114,v4] (.node [v10,v0,v1,v2,v143,v4,v5] (.node [v10,v0,v1,v2,v143,v4] .nil .nil) .nil) (.node [v10,v0,v1,v2,v3,v219,v4] .nil .nil))) (.node [v10,v0,v1,v2,v3,v4] (.node [v10,v0,v1,v2,v3,v153,v4] (.node [v10,v0,v1,v2,v3,v153] (.node [v10,v0,v1,v2,v3,v154,v4] .nil .nil) .nil) (.node [v10,v0,v1,v2,v3,v153,v5] .nil .nil)) (.node [v10,v0,v1,v2,v3,v4,v221] (.node [v10,v0,v1,v2,v3,v4,v218] (.node [v10,v0,v1,v2,v3,v4,v115] .nil .nil) .nil) (.node [v10,v0,v1,v2,v3,v4,v222] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrl : everyKey (rowOK 5 tree_5) tree_6lllrl = true := by decide +kernel
def tree_6lllrr : BinaryTree (List W) := (.node [v246,v247,v0,v1,v2,v3,v4] (.node [v10,v0,v1,v2,v3,v115] (.node [v10,v0,v1,v2,v3,v4,v211] (.node [v10,v0,v1,v2,v3,v4,v320] (.node [v10,v0,v1,v2,v3,v4,v304] (.node [v10,v0,v1,v2,v3,v4,v440] .nil .nil) .nil) (.node [v10,v0,v1,v2,v3,v4,v207] .nil .nil)) (.node [v10,v0,v1,v2,v3,v4,v308] (.node [v10,v0,v1,v2,v3,v4,v201] (.node [v10,v0,v1,v2,v3,v4,v210] .nil .nil) .nil) (.node [v10,v0,v1,v2,v3,v4,v312] .nil .nil))) (.node [v10,v249,v1,v2,v3,v4,v5] (.node [v10,v0,v1,v2,v114,v4,v5] (.node [v10,v0,v1,v2,v114,v4] (.node [v10,v0,v1,v2,v3,v115,v5] .nil .nil) .nil) (.node [v10,v249,v1,v2,v3,v4] .nil .nil)) (.node [v759,v0,v1,v2,v3,v4,v5] (.node [v760,v0,v1,v2,v3,v4,v5] (.node [v761,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v246,v262,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v262,v263,v0,v1,v2,v3] (.node [v246,v0,v1,v2,v3,v154,v4] (.node [v246,v41,v0,v1,v2,v3,v4] (.node [v246,v247,v0,v1,v2,v4,v5] (.node [v246,v247,v0,v1,v2,v4] .nil .nil) .nil) (.node [v246,v0,v1,v2,v145,v4,v5] .nil .nil)) (.node [v762,v0,v1,v2,v3,v4,v5] (.node [v246,v0,v1,v2,v3,v4,v304] (.node [v246,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v763,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v262,v0,v1,v2,v3,v154,v5] (.node [v262,v41,v0,v1,v2,v3,v4] (.node [v262,v263,v0,v1,v2,v3,v5] (.node [v262,v263,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v262,v0,v1,v2,v145,v3,v4] .nil .nil)) (.node [v262,v0,v1,v2,v3,v4,v320] (.node [v262,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v20,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrr : everyKey (rowOK 5 tree_5) tree_6lllrr = true := by decide +kernel
def tree_6lllr : BinaryTree (List W) := .node [v10,v0,v1,v2,v3,v4,v5] tree_6lllrl tree_6lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllr : everyKey (rowOK 5 tree_5) tree_6lllr = true := by
  change (_ && everyKey _ tree_6lllrl && everyKey _ tree_6lllrr) = true
  rw [ok_tree_6lllrl, ok_tree_6lllrr]
  decide +kernel
def tree_6lll : BinaryTree (List W) := .node [v10,v88,v0,v1,v2,v3,v4] tree_6llll tree_6lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lll : everyKey (rowOK 5 tree_5) tree_6lll = true := by
  change (_ && everyKey _ tree_6llll && everyKey _ tree_6lllr) = true
  rw [ok_tree_6llll, ok_tree_6lllr]
  decide +kernel
def tree_6llrll : BinaryTree (List W) := (.node [v764,v0,v1,v2,v3,v4,v5] (.node [v270,v271,v0,v1,v2,v3,v4] (.node [v266,v267,v0,v2,v3,v4,v5] (.node [v266,v267,v0,v1,v2,v3,v4] (.node [v765,v0,v1,v2,v3,v4,v5] (.node [v20,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v266,v267,v0,v2,v3,v4] .nil .nil)) (.node [v266,v0,v1,v2,v3,v4,v5] (.node [v266,v0,v124,v2,v3,v4,v5] (.node [v266,v41,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v266,v0,v1,v2,v3,v4,v308] .nil .nil))) (.node [v270,v0,v1,v2,v3,v4,v5] (.node [v270,v41,v0,v1,v2,v3,v4] (.node [v270,v271,v0,v1,v3,v4,v5] (.node [v270,v271,v0,v1,v3,v4] .nil .nil) .nil) (.node [v270,v0,v1,v125,v3,v4,v5] .nil .nil)) (.node [v766,v0,v1,v2,v3,v4,v5] (.node [v767,v0,v1,v2,v3,v4,v5] (.node [v270,v0,v1,v2,v3,v4,v312] .nil .nil) .nil) (.node [v768,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v21,v0,v1,v2,v3,v4,v210] (.node [v22,v0,v1,v2,v3,v4] (.node [v18,v0,v1,v2,v3,v4,v5] (.node [v18,v0,v1,v2,v3,v4] (.node [v769,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v18,v0,v1,v2,v3,v4,v207] .nil .nil)) (.node [v21,v0,v1,v2,v3,v4] (.node [v22,v0,v1,v2,v3,v4,v211] (.node [v22,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v21,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v770,v0,v1,v2,v3,v4,v5] (.node [v8,v0,v1,v2,v3,v4,v201] (.node [v8,v0,v1,v2,v3,v4,v5] (.node [v8,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v285,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v771,v0,v1,v2,v3,v4,v5] (.node [v284,v0,v1,v2,v3,v4,v5] (.node [v772,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v773,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrll : everyKey (rowOK 5 tree_5) tree_6llrll = true := by decide +kernel
def tree_6llrlr : BinaryTree (List W) := (.node [v189,v0,v1,v2,v3,v218,v5] (.node [v189,v263,v0,v1,v2,v3,v5] (.node [v288,v0,v1,v2,v3,v4,v5] (.node [v774,v0,v1,v2,v3,v4,v5] (.node [v775,v0,v1,v2,v3,v4,v5] (.node [v280,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v776,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v777,v0,v1,v2,v3,v4,v5] (.node [v778,v0,v1,v2,v3,v4,v5] (.node [v779,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v780,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v189,v93,v0,v1,v2,v3,v5] (.node [v189,v190,v0,v2,v3,v4,v5] (.node [v189,v190,v0,v1,v2,v3,v5] (.node [v189,v191,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v189,v190,v0,v2,v3,v5] .nil .nil)) (.node [v189,v0,v1,v2,v3,v154,v5] (.node [v189,v0,v106,v2,v3,v4,v5] (.node [v189,v41,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v189,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v171,v93,v0,v1,v2,v3,v5] (.node [v171,v263,v0,v1,v2,v3,v5] (.node [v781,v0,v1,v2,v3,v4,v5] (.node [v782,v0,v1,v2,v3,v4,v5] (.node [v783,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v784,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v171,v172,v0,v1,v3,v4,v5] (.node [v171,v172,v0,v1,v2,v3,v5] (.node [v171,v191,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v171,v172,v0,v1,v3,v5] .nil .nil))) (.node [v171,v0,v1,v2,v3,v221,v5] (.node [v171,v0,v1,v2,v3,v154,v5] (.node [v171,v0,v1,v111,v3,v4,v5] (.node [v171,v41,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v171,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v785,v0,v1,v2,v3,v4,v5] (.node [v786,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v787,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlr : everyKey (rowOK 5 tree_5) tree_6llrlr = true := by decide +kernel
def tree_6llrl : BinaryTree (List W) := .node [v788,v0,v1,v2,v3,v4,v5] tree_6llrll tree_6llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrl : everyKey (rowOK 5 tree_5) tree_6llrl = true := by
  change (_ && everyKey _ tree_6llrll && everyKey _ tree_6llrlr) = true
  rw [ok_tree_6llrll, ok_tree_6llrlr]
  decide +kernel
def tree_6llrrl : BinaryTree (List W) := (.node [v263,v0,v1,v2,v3,v4,v5] (.node [v193,v0,v1,v2,v3,v222,v5] (.node [v193,v93,v0,v1,v2,v3,v5] (.node [v193,v194,v0,v1,v2,v4,v5] (.node [v193,v194,v0,v1,v2,v3,v5] (.node [v193,v191,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v193,v194,v0,v1,v2,v5] .nil .nil)) (.node [v193,v0,v1,v2,v3,v154,v5] (.node [v193,v0,v1,v2,v29,v4,v5] (.node [v193,v41,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v193,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v263,v0,v192,v1,v2,v3,v5] (.node [v294,v0,v1,v2,v3,v4,v5] (.node [v294,v41,v0,v1,v2,v3,v4] (.node [v789,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v263,v41,v0,v1,v2,v3,v4] .nil .nil)) (.node [v263,v0,v1,v2,v29,v3,v5] (.node [v263,v0,v1,v111,v2,v3,v5] (.node [v263,v0,v106,v1,v2,v3,v5] .nil .nil) .nil) (.node [v263,v0,v1,v2,v3,v154,v4] .nil .nil)))) (.node [v191,v0,v1,v111,v2,v3,v5] (.node [v26,v0,v1,v2,v3,v5,v304] (.node [v26,v0,v1,v2,v3,v4,v5] (.node [v263,v0,v1,v2,v3,v5,v207] (.node [v263,v0,v1,v2,v3,v5,v320] .nil .nil) .nil) (.node [v26,v0,v1,v2,v3,v5] .nil .nil)) (.node [v191,v0,v192,v1,v2,v3,v5] (.node [v191,v41,v0,v1,v2,v3,v4] (.node [v191,v93,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v191,v0,v106,v1,v2,v3,v5] .nil .nil))) (.node [v191,v192,v1,v2,v3,v5] (.node [v191,v0,v1,v2,v3,v5,v207] (.node [v191,v0,v1,v2,v3,v4,v5] (.node [v191,v0,v1,v2,v29,v3,v5] .nil .nil) .nil) (.node [v191,v192,v1,v2,v3,v4,v5] .nil .nil)) (.node [v790,v0,v1,v2,v3,v4,v5] (.node [v791,v0,v1,v2,v3,v4,v5] (.node [v792,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v24,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrl : everyKey (rowOK 5 tree_5) tree_6llrrl = true := by decide +kernel
def tree_6llrrr : BinaryTree (List W) := (.node [v793,v0,v1,v2,v3,v4,v5] (.node [v23,v0,v1,v2,v3,v5,v210] (.node [v31,v0,v1,v2,v3,v4,v5] (.node [v33,v0,v1,v2,v3,v5] (.node [v33,v0,v1,v2,v3,v4,v5] (.node [v24,v0,v1,v2,v3,v5,v308] .nil .nil) .nil) (.node [v33,v0,v1,v2,v3,v5,v201] .nil .nil)) (.node [v23,v0,v1,v2,v3,v4,v5] (.node [v31,v0,v1,v2,v3,v5,v312] (.node [v31,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v23,v0,v1,v2,v3,v5] .nil .nil))) (.node [v318,v0,v1,v2,v3,v4,v5] (.node [v36,v0,v1,v2,v3,v5,v211] (.node [v36,v0,v1,v2,v3,v5] (.node [v36,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v794,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v795,v0,v1,v2,v3,v4,v5] (.node [v796,v0,v1,v2,v3,v4,v5] (.node [v797,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v319,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v195,v199,v0,v1,v2,v4,v5] (.node [v409,v0,v1,v2,v3,v4,v5] (.node [v321,v0,v1,v2,v3,v4,v5] (.node [v798,v0,v1,v2,v3,v4,v5] (.node [v799,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v800,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v801,v0,v1,v2,v3,v4,v5] (.node [v802,v0,v1,v2,v3,v4,v5] (.node [v803,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v195,v247,v0,v1,v2,v4,v5] .nil .nil))) (.node [v195,v41,v0,v1,v2,v3,v4] (.node [v195,v196,v0,v2,v4,v5] (.node [v195,v196,v0,v2,v3,v4,v5] (.node [v195,v196,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v195,v88,v0,v1,v2,v4,v5] .nil .nil)) (.node [v195,v0,v1,v2,v145,v4,v5] (.node [v195,v0,v98,v2,v3,v4,v5] .nil .nil) (.node [v195,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrr : everyKey (rowOK 5 tree_5) tree_6llrrr = true := by decide +kernel
def tree_6llrr : BinaryTree (List W) := .node [v24,v0,v1,v2,v3,v5] tree_6llrrl tree_6llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrr : everyKey (rowOK 5 tree_5) tree_6llrr = true := by
  change (_ && everyKey _ tree_6llrrl && everyKey _ tree_6llrrr) = true
  rw [ok_tree_6llrrl, ok_tree_6llrrr]
  decide +kernel
def tree_6llr : BinaryTree (List W) := .node [v193,v263,v0,v1,v2,v3,v5] tree_6llrl tree_6llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llr : everyKey (rowOK 5 tree_5) tree_6llr = true := by
  change (_ && everyKey _ tree_6llrl && everyKey _ tree_6llrr) = true
  rw [ok_tree_6llrl, ok_tree_6llrr]
  decide +kernel
def tree_6ll : BinaryTree (List W) := .node [v20,v0,v1,v2,v3,v4,v222] tree_6lll tree_6llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6ll : everyKey (rowOK 5 tree_5) tree_6ll = true := by
  change (_ && everyKey _ tree_6lll && everyKey _ tree_6llr) = true
  rw [ok_tree_6lll, ok_tree_6llr]
  decide +kernel
def tree_6lrlll : BinaryTree (List W) := (.node [v804,v0,v1,v2,v3,v4,v5] (.node [v197,v198,v0,v1,v4,v5] (.node [v805,v0,v1,v2,v3,v4,v5] (.node [v806,v0,v1,v2,v3,v4,v5] (.node [v807,v0,v1,v2,v3,v4,v5] (.node [v808,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v809,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v197,v198,v0,v1,v2,v4,v5] (.node [v197,v199,v0,v1,v2,v4,v5] (.node [v197,v247,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v197,v198,v0,v1,v3,v4,v5] .nil .nil))) (.node [v197,v0,v1,v2,v3,v4,v5] (.node [v197,v0,v1,v96,v3,v4,v5] (.node [v197,v41,v0,v1,v2,v3,v4] (.node [v197,v88,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v197,v0,v1,v2,v145,v4,v5] .nil .nil)) (.node [v810,v0,v1,v2,v3,v4,v5] (.node [v811,v0,v1,v2,v3,v4,v5] (.node [v197,v0,v1,v2,v217,v4,v5] .nil .nil) .nil) (.node [v812,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v328,v41,v0,v1,v2,v3,v4] (.node [v194,v0,v1,v2,v29,v3,v5] (.node [v194,v88,v0,v1,v2,v4,v5] (.node [v194,v199,v0,v1,v2,v4,v5] (.node [v194,v247,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v194,v41,v0,v1,v2,v3,v4] .nil .nil)) (.node [v194,v0,v1,v2,v4,v222,v5] (.node [v194,v0,v1,v2,v3,v4,v5] (.node [v194,v0,v1,v2,v145,v4,v5] .nil .nil) .nil) (.node [v813,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v247,v0,v1,v96,v2,v4,v5] (.node [v247,v0,v200,v1,v2,v4,v5] (.node [v247,v41,v0,v1,v2,v3,v4] (.node [v328,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v247,v0,v98,v1,v2,v4,v5] .nil .nil)) (.node [v247,v0,v1,v2,v3,v4,v5] (.node [v247,v0,v1,v2,v145,v3,v4] (.node [v247,v0,v1,v2,v29,v4,v5] .nil .nil) .nil) (.node [v247,v0,v1,v2,v4,v5,v304] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlll : everyKey (rowOK 5 tree_5) tree_6lrlll = true := by decide +kernel
def tree_6lrllr : BinaryTree (List W) := (.node [v61,v0,v1,v2,v4,v5] (.node [v199,v0,v1,v2,v3,v4,v5] (.node [v199,v41,v0,v1,v2,v3,v4] (.node [v35,v0,v1,v2,v4,v5,v320] (.node [v35,v0,v1,v2,v4,v5] (.node [v35,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v199,v88,v1,v2,v3,v4,v5] .nil .nil)) (.node [v199,v0,v1,v96,v2,v4,v5] (.node [v199,v0,v98,v1,v2,v4,v5] (.node [v199,v0,v200,v1,v2,v4,v5] .nil .nil) .nil) (.node [v199,v0,v1,v2,v29,v4,v5] .nil .nil))) (.node [v38,v0,v1,v2,v3,v4,v5] (.node [v199,v200,v1,v2,v4,v5] (.node [v199,v200,v1,v2,v3,v4,v5] (.node [v199,v0,v1,v2,v4,v5,v211] .nil .nil) .nil) (.node [v814,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v815,v0,v1,v2,v3,v4,v5] (.node [v38,v0,v1,v2,v4,v5,v308] (.node [v38,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v61,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v47,v0,v1,v2,v4,v5] (.node [v816,v0,v1,v2,v3,v4,v5] (.node [v46,v0,v1,v2,v4,v5] (.node [v46,v0,v1,v2,v3,v4,v5] (.node [v61,v0,v1,v2,v4,v5,v201] .nil .nil) .nil) (.node [v46,v0,v1,v2,v4,v5,v312] .nil .nil)) (.node [v45,v0,v1,v2,v4,v5,v210] (.node [v45,v0,v1,v2,v4,v5] (.node [v45,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v47,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v352,v0,v1,v2,v3,v4,v5] (.node [v347,v0,v1,v2,v3,v4,v5] (.node [v817,v0,v1,v2,v3,v4,v5] (.node [v47,v0,v1,v2,v4,v5,v207] .nil .nil) .nil) (.node [v818,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v819,v0,v1,v2,v3,v4,v5] (.node [v354,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v820,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllr : everyKey (rowOK 5 tree_5) tree_6lrllr = true := by decide +kernel
def tree_6lrll : BinaryTree (List W) := .node [v247,v0,v1,v2,v4,v5,v211] tree_6lrlll tree_6lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrll : everyKey (rowOK 5 tree_5) tree_6lrll = true := by
  change (_ && everyKey _ tree_6lrlll && everyKey _ tree_6lrllr) = true
  rw [ok_tree_6lrlll, ok_tree_6lrllr]
  decide +kernel
def tree_6lrlrl : BinaryTree (List W) := (.node [v821,v0,v1,v2,v3,v4,v5] (.node [v202,v203,v0,v3,v4,v5] (.node [v822,v0,v1,v2,v3,v4,v5] (.node [v823,v0,v1,v2,v3,v4,v5] (.node [v824,v0,v1,v2,v3,v4,v5] (.node [v825,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v826,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v202,v203,v0,v1,v3,v4,v5] (.node [v202,v271,v0,v1,v3,v4,v5] (.node [v202,v204,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v202,v203,v0,v2,v3,v4,v5] .nil .nil))) (.node [v202,v0,v1,v2,v3,v4,v5] (.node [v202,v0,v86,v2,v3,v4,v5] (.node [v202,v41,v0,v1,v2,v3,v4] (.node [v202,v62,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v202,v0,v1,v125,v3,v4,v5] .nil .nil)) (.node [v827,v0,v1,v2,v3,v4,v5] (.node [v828,v0,v1,v2,v3,v4,v5] (.node [v202,v0,v1,v120,v3,v4,v5] .nil .nil) .nil) (.node [v829,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v40,v0,v209,v2,v3,v4,v5] (.node [v40,v190,v0,v2,v3,v4,v5] (.node [v40,v203,v0,v2,v3,v4,v5] (.node [v357,v0,v1,v2,v3,v4,v5] (.node [v357,v41,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v40,v196,v0,v2,v3,v4,v5] .nil .nil)) (.node [v40,v41,v1,v2,v3,v4] (.node [v40,v41,v0,v1,v2,v3,v4] (.node [v40,v208,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v40,v41,v1,v2,v3,v4,v5] .nil .nil))) (.node [v40,v0,v2,v3,v4,v5,v201] (.node [v40,v0,v106,v2,v3,v4,v5] (.node [v40,v0,v98,v2,v3,v4,v5] (.node [v40,v0,v86,v2,v3,v4,v5] .nil .nil) .nil) (.node [v40,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v40,v2,v3,v4,v5,v201] (.node [v40,v1,v2,v3,v4,v5,v201] (.node [v40,v249,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v363,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrl : everyKey (rowOK 5 tree_5) tree_6lrlrl = true := by decide +kernel
def tree_6lrlrr : BinaryTree (List W) := (.node [v172,v62,v0,v1,v3,v4,v5] (.node [v198,v62,v0,v1,v3,v4,v5] (.node [v364,v0,v1,v2,v3,v4,v5] (.node [v830,v0,v1,v2,v3,v4,v5] (.node [v831,v0,v1,v2,v3,v4,v5] (.node [v832,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v365,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v833,v0,v1,v2,v3,v4,v5] (.node [v834,v0,v1,v2,v3,v4,v5] (.node [v835,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v198,v204,v0,v1,v3,v4,v5] .nil .nil))) (.node [v836,v0,v1,v2,v3,v4,v5] (.node [v198,v0,v1,v2,v3,v4,v5] (.node [v198,v0,v1,v96,v2,v4,v5] (.node [v198,v41,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v198,v0,v1,v3,v217,v4,v5] .nil .nil)) (.node [v837,v0,v1,v2,v3,v4,v5] (.node [v838,v0,v1,v2,v3,v4,v5] (.node [v839,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v172,v204,v0,v1,v3,v4,v5] .nil .nil)))) (.node [v204,v0,v205,v1,v3,v4,v5] (.node [v840,v0,v1,v2,v3,v4,v5] (.node [v172,v0,v1,v2,v3,v4,v5] (.node [v172,v0,v1,v111,v2,v3,v5] (.node [v172,v41,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v172,v0,v1,v3,v4,v221,v5] .nil .nil)) (.node [v204,v62,v1,v2,v3,v4,v5] (.node [v367,v0,v1,v2,v3,v4,v5] (.node [v367,v41,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v204,v41,v0,v1,v2,v3,v4] .nil .nil))) (.node [v204,v0,v1,v3,v4,v5,v210] (.node [v204,v0,v1,v111,v3,v4,v5] (.node [v204,v0,v1,v96,v3,v4,v5] (.node [v204,v0,v86,v1,v3,v4,v5] .nil .nil) .nil) (.node [v204,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v204,v205,v1,v3,v4,v5] (.node [v204,v205,v1,v2,v3,v4,v5] .nil .nil) (.node [v271,v267,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrr : everyKey (rowOK 5 tree_5) tree_6lrlrr = true := by decide +kernel
def tree_6lrlr : BinaryTree (List W) := .node [v359,v0,v1,v2,v3,v4,v5] tree_6lrlrl tree_6lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlr : everyKey (rowOK 5 tree_5) tree_6lrlr = true := by
  change (_ && everyKey _ tree_6lrlrl && everyKey _ tree_6lrlrr) = true
  rw [ok_tree_6lrlrl, ok_tree_6lrlrr]
  decide +kernel
def tree_6lrl : BinaryTree (List W) := .node [v353,v0,v1,v2,v3,v4,v5] tree_6lrll tree_6lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrl : everyKey (rowOK 5 tree_5) tree_6lrl = true := by
  change (_ && everyKey _ tree_6lrll && everyKey _ tree_6lrlr) = true
  rw [ok_tree_6lrll, ok_tree_6lrlr]
  decide +kernel
def tree_6lrrll : BinaryTree (List W) := (.node [v60,v0,v1,v2,v3,v4,v5] (.node [v841,v0,v1,v2,v3,v4,v5] (.node [v271,v0,v1,v3,v4,v5,v312] (.node [v271,v0,v1,v2,v3,v4,v5] (.node [v271,v0,v1,v125,v2,v3,v4] (.node [v271,v0,v86,v1,v3,v4,v5] .nil .nil) .nil) (.node [v271,v0,v1,v2,v3,v4,v308] .nil .nil)) (.node [v56,v0,v1,v3,v4,v5,v308] (.node [v56,v0,v1,v3,v4,v5] (.node [v56,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v842,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v843,v0,v1,v2,v3,v4,v5] (.node [v58,v0,v1,v3,v4,v5,v201] (.node [v58,v0,v1,v3,v4,v5] (.node [v58,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v844,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v55,v0,v1,v3,v4,v5,v211] (.node [v55,v0,v1,v3,v4,v5] (.node [v55,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v845,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v846,v0,v1,v2,v3,v4,v5] (.node [v847,v0,v1,v2,v3,v4,v5] (.node [v848,v0,v1,v2,v3,v4,v5] (.node [v60,v0,v1,v3,v4,v5,v207] (.node [v60,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v380,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v849,v0,v1,v2,v3,v4,v5] (.node [v382,v0,v1,v2,v3,v4,v5] (.node [v850,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v851,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v852,v0,v1,v2,v3,v4,v5] (.node [v853,v0,v1,v2,v3,v4,v5] (.node [v854,v0,v1,v2,v3,v4,v5] (.node [v855,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v856,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v203,v41,v0,v1,v2,v3,v4] (.node [v203,v267,v0,v2,v3,v4,v5] (.node [v203,v208,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v203,v0,v86,v1,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrll : everyKey (rowOK 5 tree_5) tree_6lrrll = true := by decide +kernel
def tree_6lrrlr : BinaryTree (List W) := (.node [v62,v1,v3,v4,v5,v210] (.node [v62,v41,v1,v2,v3,v4] (.node [v857,v0,v1,v2,v3,v4,v5] (.node [v858,v0,v1,v2,v3,v4,v5] (.node [v203,v0,v2,v120,v3,v4,v5] (.node [v203,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v859,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v385,v0,v1,v2,v3,v4,v5] (.node [v385,v41,v0,v1,v2,v3,v4] (.node [v860,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v62,v41,v0,v1,v2,v3,v4] .nil .nil))) (.node [v62,v0,v1,v111,v3,v4,v5] (.node [v62,v0,v86,v1,v3,v4,v5] (.node [v62,v0,v205,v1,v3,v4,v5] (.node [v62,v41,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v62,v0,v1,v96,v3,v4,v5] .nil .nil)) (.node [v62,v249,v1,v2,v3,v4,v5] (.node [v62,v0,v1,v3,v4,v5,v210] (.node [v62,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v62,v1,v2,v3,v4,v5,v210] .nil .nil)))) (.node [v861,v0,v1,v2,v3,v4,v5] (.node [v862,v0,v1,v2,v3,v4,v5] (.node [v863,v0,v1,v2,v3,v4,v5] (.node [v408,v0,v1,v2,v3,v4,v5] (.node [v389,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v864,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v865,v0,v1,v2,v3,v4,v5] (.node [v392,v0,v1,v2,v3,v4,v5] (.node [v393,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v866,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v196,v0,v2,v3,v219,v4,v5] (.node [v196,v0,v98,v1,v2,v4,v5] (.node [v196,v41,v0,v1,v2,v3,v4] (.node [v196,v208,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v196,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v867,v0,v1,v2,v3,v4,v5] (.node [v868,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v869,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlr : everyKey (rowOK 5 tree_5) tree_6lrrlr = true := by decide +kernel
def tree_6lrrl : BinaryTree (List W) := .node [v203,v0,v124,v2,v3,v4,v5] tree_6lrrll tree_6lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrl : everyKey (rowOK 5 tree_5) tree_6lrrl = true := by
  change (_ && everyKey _ tree_6lrrll && everyKey _ tree_6lrrlr) = true
  rw [ok_tree_6lrrll, ok_tree_6lrrlr]
  decide +kernel
def tree_6lrrrl : BinaryTree (List W) := (.node [v267,v0,v124,v1,v2,v3,v4] (.node [v208,v0,v209,v2,v3,v4,v5] (.node [v190,v0,v2,v3,v4,v218,v5] (.node [v190,v0,v106,v1,v2,v3,v5] (.node [v190,v41,v0,v1,v2,v3,v4] (.node [v190,v208,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v190,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v395,v0,v1,v2,v3,v4,v5] (.node [v395,v41,v0,v1,v2,v3,v4] (.node [v870,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v208,v41,v0,v1,v2,v3,v4] .nil .nil))) (.node [v208,v0,v2,v3,v4,v5,v201] (.node [v208,v0,v106,v2,v3,v4,v5] (.node [v208,v0,v98,v2,v3,v4,v5] (.node [v208,v0,v86,v2,v3,v4,v5] .nil .nil) .nil) (.node [v208,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v267,v41,v0,v1,v2,v3,v4] (.node [v208,v209,v2,v3,v4,v5] (.node [v208,v209,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v267,v0,v86,v2,v3,v4,v5] .nil .nil)))) (.node [v76,v0,v2,v3,v4,v5] (.node [v59,v0,v2,v3,v4,v5] (.node [v267,v0,v2,v3,v4,v5,v308] (.node [v267,v0,v1,v2,v3,v4,v312] (.node [v267,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v59,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v871,v0,v1,v2,v3,v4,v5] (.node [v872,v0,v1,v2,v3,v4,v5] (.node [v59,v0,v2,v3,v4,v5,v312] .nil .nil) .nil) (.node [v76,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v74,v0,v2,v3,v4,v5] (.node [v873,v0,v1,v2,v3,v4,v5] (.node [v874,v0,v1,v2,v3,v4,v5] (.node [v76,v0,v2,v3,v4,v5,v210] .nil .nil) .nil) (.node [v74,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v875,v0,v1,v2,v3,v4,v5] (.node [v74,v0,v2,v3,v4,v5,v211] .nil .nil) (.node [v78,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrl : everyKey (rowOK 5 tree_5) tree_6lrrrl = true := by decide +kernel
def tree_6lrrrr : BinaryTree (List W) := (.node [v88,v0,v1,v2,v3,v4,v5] (.node [v85,v0,v1,v2,v3,v4,v5] (.node [v876,v0,v1,v2,v3,v4,v5] (.node [v403,v0,v1,v2,v3,v4,v5] (.node [v877,v0,v1,v2,v3,v4,v5] (.node [v78,v0,v2,v3,v4,v5,v207] .nil .nil) .nil) (.node [v878,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v879,v0,v1,v2,v3,v4,v5] (.node [v880,v0,v1,v2,v3,v4,v5] (.node [v405,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v881,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v88,v41,v0,v1,v2,v3,v4] (.node [v79,v41,v0,v1,v2,v3,v4] (.node [v882,v0,v1,v2,v3,v4,v5] (.node [v883,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v79,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v88,v0,v1,v96,v2,v4,v5] (.node [v88,v0,v98,v1,v2,v4,v5] (.node [v88,v0,v200,v1,v2,v4,v5] .nil .nil) .nil) (.node [v88,v0,v1,v2,v29,v4,v5] .nil .nil)))) (.node [v884,v0,v1,v2,v3,v4,v5] (.node [v885,v0,v1,v2,v3,v4,v5] (.node [v88,v1,v2,v4,v5,v211] (.node [v88,v1,v2,v3,v4,v5,v211] (.node [v88,v0,v1,v2,v4,v5,v211] .nil .nil) .nil) (.node [v886,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v887,v0,v1,v2,v3,v4,v5] (.node [v411,v0,v1,v2,v3,v4,v5] (.node [v888,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v889,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v84,v0,v1,v2,v3,v4] (.node [v890,v0,v1,v2,v3,v4,v5] (.node [v891,v0,v1,v2,v3,v4,v5] (.node [v892,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v84,v0,v86,v1,v2,v3,v4] .nil .nil)) (.node [v97,v0,v1,v2,v3,v4,v5] (.node [v84,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v95,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrr : everyKey (rowOK 5 tree_5) tree_6lrrrr = true := by decide +kernel
def tree_6lrrr : BinaryTree (List W) := .node [v78,v0,v2,v3,v4,v5] tree_6lrrrl tree_6lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrr : everyKey (rowOK 5 tree_5) tree_6lrrr = true := by
  change (_ && everyKey _ tree_6lrrrl && everyKey _ tree_6lrrrr) = true
  rw [ok_tree_6lrrrl, ok_tree_6lrrrr]
  decide +kernel
def tree_6lrr : BinaryTree (List W) := .node [v893,v0,v1,v2,v3,v4,v5] tree_6lrrl tree_6lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrr : everyKey (rowOK 5 tree_5) tree_6lrr = true := by
  change (_ && everyKey _ tree_6lrrl && everyKey _ tree_6lrrr) = true
  rw [ok_tree_6lrrl, ok_tree_6lrrr]
  decide +kernel
def tree_6lr : BinaryTree (List W) := .node [v271,v41,v0,v1,v2,v3,v4] tree_6lrl tree_6lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lr : everyKey (rowOK 5 tree_5) tree_6lr = true := by
  change (_ && everyKey _ tree_6lrl && everyKey _ tree_6lrr) = true
  rw [ok_tree_6lrl, ok_tree_6lrr]
  decide +kernel
def tree_6l : BinaryTree (List W) := .node [v195,v0,v1,v2,v219,v4,v5] tree_6ll tree_6lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6l : everyKey (rowOK 5 tree_5) tree_6l = true := by
  change (_ && everyKey _ tree_6ll && everyKey _ tree_6lr) = true
  rw [ok_tree_6ll, ok_tree_6lr]
  decide +kernel
def tree_6rllll : BinaryTree (List W) := (.node [v110,v0,v1,v2,v3,v4,v5] (.node [v93,v1,v2,v3,v5,v207] (.node [v93,v0,v1,v111,v2,v3,v5] (.node [v93,v0,v192,v1,v2,v3,v5] (.node [v93,v41,v0,v1,v2,v3,v4] (.node [v99,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v93,v0,v106,v1,v2,v3,v5] .nil .nil)) (.node [v93,v0,v1,v2,v3,v5,v207] (.node [v93,v0,v1,v2,v3,v4,v5] (.node [v93,v0,v1,v2,v29,v3,v5] .nil .nil) .nil) (.node [v93,v1,v2,v3,v4,v5,v207] .nil .nil))) (.node [v894,v0,v1,v2,v3,v4,v5] (.node [v895,v0,v1,v2,v3,v4,v5] (.node [v896,v0,v1,v2,v3,v4,v5] (.node [v897,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v418,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v898,v0,v1,v2,v3,v4,v5] (.node [v899,v0,v1,v2,v3,v4,v5] (.node [v900,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v105,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v41,v0,v293,v1,v2,v3,v4] (.node [v41,v0,v192,v1,v2,v3,v4] (.node [v41,v0,v0,v1,v2,v3,v4] (.node [v41,v41,v0,v1,v2,v3,v4] (.node [v419,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v41,v0,v249,v1,v2,v3,v4] .nil .nil)) (.node [v41,v0,v209,v1,v2,v3,v4] (.node [v41,v0,v205,v1,v2,v3,v4] (.node [v41,v0,v200,v1,v2,v3,v4] .nil .nil) .nil) (.node [v41,v0,v329,v1,v2,v3,v4] .nil .nil))) (.node [v41,v0,v106,v1,v2,v3,v4] (.node [v41,v0,v86,v1,v2,v3,v4] (.node [v41,v0,v373,v1,v2,v3,v4] (.node [v41,v0,v368,v1,v2,v3,v4] .nil .nil) .nil) (.node [v41,v0,v98,v1,v2,v3,v4] .nil .nil)) (.node [v41,v0,v1,v111,v2,v3,v4] (.node [v41,v0,v1,v96,v2,v3,v4] (.node [v41,v0,v124,v1,v2,v3,v4] .nil .nil) .nil) (.node [v41,v0,v1,v125,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllll : everyKey (rowOK 5 tree_5) tree_6rllll = true := by decide +kernel
def tree_6rlllr : BinaryTree (List W) := (.node [v41,v0,v1,v2,v3,v4,v358] (.node [v41,v0,v1,v2,v3,v4,v5] (.node [v41,v0,v1,v2,v3,v154,v4] (.node [v41,v0,v1,v2,v3,v219,v4] (.node [v41,v0,v1,v2,v145,v3,v4] (.node [v41,v0,v1,v2,v29,v3,v4] .nil .nil) .nil) (.node [v41,v0,v1,v2,v3,v217,v4] .nil .nil)) (.node [v41,v0,v1,v2,v3,v4,v221] (.node [v41,v0,v1,v2,v3,v4,v218] (.node [v41,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v41,v0,v1,v2,v3,v4,v222] .nil .nil))) (.node [v41,v0,v1,v2,v3,v4,v320] (.node [v41,v0,v1,v2,v3,v4,v304] (.node [v41,v0,v1,v2,v3,v4,v406] (.node [v41,v0,v1,v2,v3,v4,v440] .nil .nil) .nil) (.node [v41,v0,v1,v2,v3,v4,v410] .nil .nil)) (.node [v41,v0,v1,v2,v3,v4,v386] (.node [v41,v0,v1,v2,v3,v4,v211] (.node [v41,v0,v1,v2,v3,v4,v207] .nil .nil) .nil) (.node [v41,v0,v1,v2,v3,v4,v210] .nil .nil)))) (.node [v212,v0,v1,v2,v3,v4,v5] (.node [v41,v205,v1,v2,v3,v4,v5] (.node [v41,v0,v1,v2,v3,v4,v312] (.node [v41,v0,v1,v2,v3,v4,v308] (.node [v41,v0,v1,v2,v3,v4,v201] .nil .nil) .nil) (.node [v41,v205,v1,v2,v3,v4] .nil .nil)) (.node [v41,v1,v2,v3,v4,v5,v440] (.node [v41,v209,v1,v2,v3,v4,v5] (.node [v41,v209,v1,v2,v3,v4] .nil .nil) .nil) (.node [v41,v1,v2,v3,v4,v440] .nil .nil))) (.node [v118,v0,v205,v1,v2,v3,v4] (.node [v104,v0,v1,v2,v3,v4] (.node [v104,v0,v209,v1,v2,v3,v4] (.node [v215,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v104,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v118,v0,v1,v2,v3,v4,v5] (.node [v118,v0,v1,v2,v3,v4] .nil .nil) (.node [v117,v0,v200,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllr : everyKey (rowOK 5 tree_5) tree_6rlllr = true := by decide +kernel
def tree_6rlll : BinaryTree (List W) := .node [v41,v0,v1,v2,v120,v3,v4] tree_6rllll tree_6rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlll : everyKey (rowOK 5 tree_5) tree_6rlll = true := by
  change (_ && everyKey _ tree_6rllll && everyKey _ tree_6rlllr) = true
  rw [ok_tree_6rllll, ok_tree_6rlllr]
  decide +kernel
def tree_6rllrl : BinaryTree (List W) := (.node [v0,v371,v1,v2,v3,v4,v5] (.node [v77,v1,v2,v3,v4,v5] (.node [v214,v0,v1,v2,v3,v4,v5] (.node [v119,v0,v1,v2,v3,v4] (.node [v119,v0,v192,v1,v2,v3,v4] (.node [v117,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v119,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v206,v0,v1,v2,v3,v4,v5] (.node [v216,v0,v1,v2,v3,v4,v5] (.node [v213,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v77,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v0,v1,v2,v3,v4,v5] (.node [v103,v1,v2,v3,v4,v5] (.node [v103,v0,v1,v2,v3,v4,v5] (.node [v77,v1,v2,v3,v4,v5,v308] .nil .nil) .nil) (.node [v103,v1,v2,v3,v4,v5,v312] .nil .nil)) (.node [v0,v398,v1,v2,v3,v4,v5] (.node [v0,v396,v1,v2,v3,v4,v5] (.node [v0,v397,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v420,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v305,v1,v2,v3,v4,v5] (.node [v0,v339,v1,v2,v3,v4,v5] (.node [v0,v423,v1,v2,v3,v4,v5] (.node [v0,v372,v1,v2,v3,v4,v5] (.node [v0,v370,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v340,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v307,v1,v2,v3,v4,v5] (.node [v0,v422,v1,v2,v3,v4,v5] (.node [v0,v341,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v306,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v253,v1,v2,v3,v4,v5] (.node [v0,v250,v1,v2,v3,v4,v5] (.node [v0,v251,v1,v2,v3,v4,v5] (.node [v0,v421,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v254,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v901,v1,v2,v3,v4,v5] (.node [v0,v902,v1,v2,v3,v4,v5] (.node [v0,v903,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v904,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrl : everyKey (rowOK 5 tree_5) tree_6rllrl = true := by decide +kernel
def tree_6rllrr : BinaryTree (List W) := (.node [v0,v428,v1,v2,v3,v4,v5] (.node [v0,v200,v1,v2,v3,v4,v5] (.node [v0,v192,v1,v2,v3,v4,v5] (.node [v0,v905,v1,v2,v3,v4,v5] (.node [v0,v906,v1,v2,v3,v4,v5] (.node [v0,v907,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v192,v1,v2,v3,v154,v5] .nil .nil)) (.node [v0,v908,v1,v2,v3,v4,v5] (.node [v0,v909,v1,v2,v3,v4,v5] (.node [v0,v192,v1,v2,v3,v4,v166] .nil .nil) .nil) (.node [v0,v200,v1,v2,v145,v4,v5] .nil .nil))) (.node [v0,v209,v1,v2,v3,v4,v5] (.node [v0,v205,v1,v2,v3,v4,v5] (.node [v0,v424,v1,v2,v3,v4,v5] (.node [v0,v200,v1,v2,v3,v4,v168] .nil .nil) .nil) (.node [v0,v205,v1,v2,v3,v4,v167] .nil .nil)) (.node [v0,v426,v1,v2,v3,v4,v5] (.node [v0,v427,v1,v2,v3,v4,v5] (.node [v0,v209,v1,v2,v3,v4,v169] .nil .nil) .nil) (.node [v0,v429,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v373,v1,v2,v3,v4,v5] (.node [v0,v67,v1,v2,v3,v4,v5] (.node [v0,v248,v1,v2,v3,v4,v5] (.node [v0,v910,v1,v2,v3,v4,v5] (.node [v0,v425,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v256,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v293,v1,v2,v3,v4,v5] (.node [v0,v329,v1,v2,v3,v4,v5] (.node [v0,v81,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v368,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v911,v1,v2,v3,v4,v5] (.node [v0,v912,v1,v2,v3,v4,v5] (.node [v0,v913,v1,v2,v3,v4,v5] (.node [v0,v914,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v915,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v916,v1,v2,v3,v4,v5] (.node [v0,v917,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v86,v124,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrr : everyKey (rowOK 5 tree_5) tree_6rllrr = true := by decide +kernel
def tree_6rllr : BinaryTree (List W) := .node [v0,v249,v1,v2,v3,v4,v5] tree_6rllrl tree_6rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllr : everyKey (rowOK 5 tree_5) tree_6rllr = true := by
  change (_ && everyKey _ tree_6rllrl && everyKey _ tree_6rllrr) = true
  rw [ok_tree_6rllrl, ok_tree_6rllrr]
  decide +kernel
def tree_6rll : BinaryTree (List W) := .node [v117,v0,v1,v2,v3,v4] tree_6rlll tree_6rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rll : everyKey (rowOK 5 tree_5) tree_6rll = true := by
  change (_ && everyKey _ tree_6rlll && everyKey _ tree_6rllr) = true
  rw [ok_tree_6rlll, ok_tree_6rllr]
  decide +kernel
def tree_6rlrll : BinaryTree (List W) := (.node [v0,v98,v1,v2,v145,v4,v5] (.node [v0,v918,v1,v2,v3,v4,v5] (.node [v0,v86,v120,v3,v4,v5] (.node [v0,v86,v1,v120,v3,v4,v5] (.node [v0,v86,v1,v2,v3,v4,v87] (.node [v0,v86,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v86,v2,v120,v3,v4,v5] .nil .nil)) (.node [v0,v919,v1,v2,v3,v4,v5] (.node [v0,v374,v1,v2,v3,v4,v5] (.node [v0,v390,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v920,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v921,v1,v2,v3,v4,v5] (.node [v0,v922,v1,v2,v3,v4,v5] (.node [v0,v923,v1,v2,v3,v4,v5] (.node [v0,v924,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v925,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v926,v1,v2,v3,v4,v5] (.node [v0,v927,v1,v2,v3,v4,v5] (.node [v0,v928,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v929,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v930,v1,v2,v3,v4,v5] (.node [v0,v931,v1,v2,v3,v4,v5] (.node [v0,v98,v2,v3,v219,v4,v5] (.node [v0,v98,v1,v2,v219,v4,v5] (.node [v0,v98,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v98,v2,v219,v4,v5] .nil .nil)) (.node [v0,v932,v1,v2,v3,v4,v5] (.node [v0,v933,v1,v2,v3,v4,v5] (.node [v0,v934,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v935,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v106,v1,v2,v3,v154,v5] (.node [v0,v936,v1,v2,v3,v4,v5] (.node [v0,v937,v1,v2,v3,v4,v5] (.node [v0,v430,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v938,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v106,v2,v3,v4,v218,v5] (.node [v0,v106,v1,v2,v3,v218,v5] (.node [v0,v106,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v106,v2,v3,v218,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrll : everyKey (rowOK 5 tree_5) tree_6rlrll = true := by decide +kernel
def tree_6rlrlr : BinaryTree (List W) := (.node [v0,v94,v1,v2,v3,v4,v5] (.node [v0,v124,v2,v3,v4,v5,v308] (.node [v0,v939,v1,v2,v3,v4,v5] (.node [v0,v940,v1,v2,v3,v4,v5] (.node [v0,v941,v1,v2,v3,v4,v5] (.node [v0,v942,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v943,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v124,v1,v2,v3,v4,v5] (.node [v0,v944,v1,v2,v3,v4,v5] (.node [v0,v945,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v124,v1,v2,v3,v4,v308] .nil .nil))) (.node [v0,v946,v1,v2,v3,v4,v5] (.node [v0,v947,v1,v2,v3,v4,v5] (.node [v0,v948,v1,v2,v3,v4,v5] (.node [v0,v124,v2,v3,v4,v308] .nil .nil) .nil) (.node [v0,v949,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v950,v1,v2,v3,v4,v5] (.node [v0,v433,v1,v2,v3,v4,v5] (.node [v0,v126,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v951,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v65,v2,v3,v4,v5] (.node [v0,v91,v2,v3,v4,v5,v211] (.node [v0,v91,v1,v2,v3,v4,v5] (.node [v0,v94,v2,v3,v4,v5,v207] (.node [v0,v94,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v91,v2,v3,v4,v5] .nil .nil)) (.node [v0,v68,v2,v3,v4,v5,v210] (.node [v0,v68,v2,v3,v4,v5] (.node [v0,v68,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v65,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v952,v2,v3,v4,v5] (.node [v0,v1,v953,v2,v3,v4,v5] (.node [v0,v1,v1,v2,v3,v4,v5] (.node [v0,v65,v2,v3,v4,v5,v312] .nil .nil) .nil) (.node [v0,v1,v954,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v955,v2,v3,v4,v5] (.node [v0,v1,v184,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v956,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlr : everyKey (rowOK 5 tree_5) tree_6rlrlr = true := by decide +kernel
def tree_6rlrl : BinaryTree (List W) := .node [v0,v957,v1,v2,v3,v4,v5] tree_6rlrll tree_6rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrl : everyKey (rowOK 5 tree_5) tree_6rlrl = true := by
  change (_ && everyKey _ tree_6rlrll && everyKey _ tree_6rlrlr) = true
  rw [ok_tree_6rlrll, ok_tree_6rlrlr]
  decide +kernel
def tree_6rlrrl : BinaryTree (List W) := (.node [v0,v1,v958,v2,v3,v4,v5] (.node [v0,v1,v325,v2,v3,v4,v5] (.node [v0,v1,v289,v2,v3,v4,v5] (.node [v0,v1,v959,v2,v3,v4,v5] (.node [v0,v1,v960,v2,v3,v4,v5] (.node [v0,v1,v724,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v961,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v962,v2,v3,v4,v5] (.node [v0,v1,v963,v2,v3,v4,v5] (.node [v0,v1,v287,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v964,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v965,v2,v3,v4,v5] (.node [v0,v1,v966,v2,v3,v4,v5] (.node [v0,v1,v323,v2,v3,v4,v5] (.node [v0,v1,v967,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v968,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v969,v2,v3,v4,v5] (.node [v0,v1,v970,v2,v3,v4,v5] (.node [v0,v1,v971,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v356,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v972,v2,v3,v4,v5] (.node [v0,v1,v96,v2,v145,v4,v5] (.node [v0,v1,v973,v2,v3,v4,v5] (.node [v0,v1,v355,v2,v3,v4,v5] (.node [v0,v1,v974,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v975,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v96,v3,v217,v4,v5] (.node [v0,v1,v96,v2,v217,v4,v5] (.node [v0,v1,v96,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v96,v217,v4,v5] .nil .nil))) (.node [v0,v1,v976,v2,v3,v4,v5] (.node [v0,v1,v977,v2,v3,v4,v5] (.node [v0,v1,v978,v2,v3,v4,v5] (.node [v0,v1,v979,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v980,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v981,v2,v3,v4,v5] (.node [v0,v1,v432,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v982,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrl : everyKey (rowOK 5 tree_5) tree_6rlrrl = true := by decide +kernel
def tree_6rlrrr : BinaryTree (List W) := (.node [v0,v1,v983,v2,v3,v4,v5] (.node [v0,v1,v984,v2,v3,v4,v5] (.node [v0,v1,v111,v3,v221,v5] (.node [v0,v1,v111,v2,v3,v221,v5] (.node [v0,v1,v111,v2,v3,v4,v5] (.node [v0,v1,v111,v2,v3,v154,v5] .nil .nil) .nil) (.node [v0,v1,v111,v3,v4,v221,v5] .nil .nil)) (.node [v0,v1,v985,v2,v3,v4,v5] (.node [v0,v1,v986,v2,v3,v4,v5] (.node [v0,v1,v987,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v988,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v125,v2,v3,v4,v312] (.node [v0,v1,v989,v2,v3,v4,v5] (.node [v0,v1,v990,v2,v3,v4,v5] (.node [v0,v1,v991,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v125,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v992,v2,v3,v4,v5] (.node [v0,v1,v125,v3,v4,v312] (.node [v0,v1,v125,v3,v4,v5,v312] .nil .nil) .nil) (.node [v0,v1,v993,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v89,v3,v4,v5] (.node [v0,v1,v994,v2,v3,v4,v5] (.node [v0,v1,v434,v2,v3,v4,v5] (.node [v0,v1,v127,v2,v3,v4,v5] (.node [v0,v1,v995,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v996,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v101,v3,v4,v5,v207] (.node [v0,v1,v101,v3,v4,v5] (.node [v0,v1,v101,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v89,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v102,v2,v3,v4,v5] (.node [v0,v1,v50,v3,v4,v5] (.node [v0,v1,v50,v2,v3,v4,v5] (.node [v0,v1,v89,v3,v4,v5,v211] .nil .nil) .nil) (.node [v0,v1,v50,v3,v4,v5,v201] .nil .nil)) (.node [v0,v1,v102,v3,v4,v5,v308] (.node [v0,v1,v102,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrr : everyKey (rowOK 5 tree_5) tree_6rlrrr = true := by decide +kernel
def tree_6rlrr : BinaryTree (List W) := .node [v0,v1,v997,v2,v3,v4,v5] tree_6rlrrl tree_6rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrr : everyKey (rowOK 5 tree_5) tree_6rlrr = true := by
  change (_ && everyKey _ tree_6rlrrl && everyKey _ tree_6rlrrr) = true
  rw [ok_tree_6rlrrl, ok_tree_6rlrrr]
  decide +kernel
def tree_6rlr : BinaryTree (List W) := .node [v0,v1,v998,v2,v3,v4,v5] tree_6rlrl tree_6rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlr : everyKey (rowOK 5 tree_5) tree_6rlr = true := by
  change (_ && everyKey _ tree_6rlrl && everyKey _ tree_6rlrr) = true
  rw [ok_tree_6rlrl, ok_tree_6rlrr]
  decide +kernel
def tree_6rl : BinaryTree (List W) := .node [v0,v86,v1,v125,v3,v4,v5] tree_6rll tree_6rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rl : everyKey (rowOK 5 tree_5) tree_6rl = true := by
  change (_ && everyKey _ tree_6rll && everyKey _ tree_6rlr) = true
  rw [ok_tree_6rll, ok_tree_6rlr]
  decide +kernel
def tree_6rrlll : BinaryTree (List W) := (.node [v0,v1,v2,v999,v3,v4,v5] (.node [v0,v1,v2,v1000,v3,v4,v5] (.node [v0,v1,v2,v1001,v3,v4,v5] (.node [v0,v1,v2,v188,v3,v4,v5] (.node [v0,v1,v2,v1002,v3,v4,v5] (.node [v0,v1,v2,v1003,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1004,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1005,v3,v4,v5] (.node [v0,v1,v2,v723,v3,v4,v5] (.node [v0,v1,v2,v1006,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1007,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v1008,v3,v4,v5] (.node [v0,v1,v2,v1009,v3,v4,v5] (.node [v0,v1,v2,v279,v3,v4,v5] (.node [v0,v1,v2,v290,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1010,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v322,v3,v4,v5] (.node [v0,v1,v2,v1011,v3,v4,v5] (.node [v0,v1,v2,v326,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1012,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v1013,v3,v4,v5] (.node [v0,v1,v2,v384,v3,v4,v5] (.node [v0,v1,v2,v1014,v3,v4,v5] (.node [v0,v1,v2,v1015,v3,v4,v5] (.node [v0,v1,v2,v1016,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1017,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v383,v3,v4,v5] (.node [v0,v1,v2,v1018,v3,v4,v5] (.node [v0,v1,v2,v1019,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1020,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v490,v3,v4,v5] (.node [v0,v1,v2,v1021,v3,v4,v5] (.node [v0,v1,v2,v1022,v3,v4,v5] (.node [v0,v1,v2,v1023,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1024,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v491,v3,v4,v5] (.node [v0,v1,v2,v492,v3,v4,v5] (.node [v0,v1,v2,v489,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v488,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlll : everyKey (rowOK 5 tree_5) tree_6rrlll = true := by decide +kernel
def tree_6rrllr : BinaryTree (List W) := (.node [v0,v1,v2,v145,v4,v5,v211] (.node [v0,v1,v2,v1025,v3,v4,v5] (.node [v0,v1,v2,v29,v3,v222,v5] (.node [v0,v1,v2,v29,v3,v154,v5] (.node [v0,v1,v2,v29,v145,v4,v5] (.node [v0,v1,v2,v1026,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v29,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1027,v3,v4,v5] (.node [v0,v1,v2,v29,v222,v5] (.node [v0,v1,v2,v29,v4,v222,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1028,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v1029,v3,v4,v5] (.node [v0,v1,v2,v1030,v3,v4,v5] (.node [v0,v1,v2,v1031,v3,v4,v5] (.node [v0,v1,v2,v1032,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1033,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v145,v3,v4,v304] (.node [v0,v1,v2,v145,v3,v4,v5] (.node [v0,v1,v2,v145,v3,v154,v4] .nil .nil) .nil) (.node [v0,v1,v2,v145,v4,v5,v304] .nil .nil)))) (.node [v0,v1,v2,v37,v4,v5] (.node [v0,v1,v2,v1034,v3,v4,v5] (.node [v0,v1,v2,v1035,v3,v4,v5] (.node [v0,v1,v2,v1036,v3,v4,v5] (.node [v0,v1,v2,v145,v4,v304] .nil .nil) .nil) (.node [v0,v1,v2,v1037,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1038,v3,v4,v5] (.node [v0,v1,v2,v143,v4,v5] (.node [v0,v1,v2,v143,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v37,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v70,v3,v4,v5] (.node [v0,v1,v2,v107,v4,v5] (.node [v0,v1,v2,v107,v3,v4,v5] (.node [v0,v1,v2,v37,v4,v5,v320] .nil .nil) .nil) (.node [v0,v1,v2,v107,v4,v5,v207] .nil .nil)) (.node [v0,v1,v2,v70,v4,v5,v210] (.node [v0,v1,v2,v70,v4,v5] .nil .nil) (.node [v0,v1,v2,v52,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllr : everyKey (rowOK 5 tree_5) tree_6rrllr = true := by decide +kernel
def tree_6rrll : BinaryTree (List W) := .node [v0,v1,v2,v120,v3,v4,v5] tree_6rrlll tree_6rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrll : everyKey (rowOK 5 tree_5) tree_6rrll = true := by
  change (_ && everyKey _ tree_6rrlll && everyKey _ tree_6rrllr) = true
  rw [ok_tree_6rrlll, ok_tree_6rrllr]
  decide +kernel
def tree_6rrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v1039,v4,v5] (.node [v0,v1,v2,v3,v1040,v4,v5] (.node [v0,v1,v2,v64,v3,v4,v5] (.node [v0,v1,v2,v83,v4,v5] (.node [v0,v1,v2,v83,v3,v4,v5] (.node [v0,v1,v2,v52,v4,v5,v201] .nil .nil) .nil) (.node [v0,v1,v2,v83,v4,v5,v308] .nil .nil)) (.node [v0,v1,v2,v3,v3,v4,v5] (.node [v0,v1,v2,v64,v4,v5,v312] (.node [v0,v1,v2,v64,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1041,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v1042,v4,v5] (.node [v0,v1,v2,v3,v264,v4,v5] (.node [v0,v1,v2,v3,v1043,v4,v5] (.node [v0,v1,v2,v3,v1044,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1045,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v292,v4,v5] (.node [v0,v1,v2,v3,v1046,v4,v5] (.node [v0,v1,v2,v3,v114,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1047,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v1048,v4,v5] (.node [v0,v1,v2,v3,v1049,v4,v5] (.node [v0,v1,v2,v3,v1050,v4,v5] (.node [v0,v1,v2,v3,v1051,v4,v5] (.node [v0,v1,v2,v3,v291,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1052,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1053,v4,v5] (.node [v0,v1,v2,v3,v366,v4,v5] (.node [v0,v1,v2,v3,v1054,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1055,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v1056,v4,v5] (.node [v0,v1,v2,v3,v394,v4,v5] (.node [v0,v1,v2,v3,v1057,v4,v5] (.node [v0,v1,v2,v3,v1058,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1059,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1060,v4,v5] (.node [v0,v1,v2,v3,v1061,v4,v5] (.node [v0,v1,v2,v3,v1062,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1063,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrl : everyKey (rowOK 5 tree_5) tree_6rrlrl = true := by decide +kernel
def tree_6rrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v1064,v4,v5] (.node [v0,v1,v2,v3,v524,v4,v5] (.node [v0,v1,v2,v3,v1065,v4,v5] (.node [v0,v1,v2,v3,v219,v4,v5] (.node [v0,v1,v2,v3,v497,v4,v5] (.node [v0,v1,v2,v3,v495,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1066,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1067,v4,v5] (.node [v0,v1,v2,v3,v1068,v4,v5] (.node [v0,v1,v2,v3,v1069,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v527,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v154,v5,v320] (.node [v0,v1,v2,v3,v154,v4,v5] (.node [v0,v1,v2,v3,v217,v4,v5] (.node [v0,v1,v2,v3,v530,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v154,v4,v320] .nil .nil)) (.node [v0,v1,v2,v3,v1070,v4,v5] (.node [v0,v1,v2,v3,v154,v320] (.node [v0,v1,v2,v3,v154,v5,v207] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1071,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v92,v5,v211] (.node [v0,v1,v2,v3,v44,v4,v5] (.node [v0,v1,v2,v3,v153,v5] (.node [v0,v1,v2,v3,v153,v4,v5] (.node [v0,v1,v2,v3,v1072,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1073,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v92,v4,v5] (.node [v0,v1,v2,v3,v44,v5,v304] (.node [v0,v1,v2,v3,v44,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v92,v5] .nil .nil))) (.node [v0,v1,v2,v3,v42,v5] (.node [v0,v1,v2,v3,v72,v5,v210] (.node [v0,v1,v2,v3,v72,v5] (.node [v0,v1,v2,v3,v72,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v42,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v82,v4,v5] (.node [v0,v1,v2,v3,v42,v5,v201] .nil .nil) (.node [v0,v1,v2,v3,v82,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrr : everyKey (rowOK 5 tree_5) tree_6rrlrr = true := by decide +kernel
def tree_6rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v496,v4,v5] tree_6rrlrl tree_6rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlr : everyKey (rowOK 5 tree_5) tree_6rrlr = true := by
  change (_ && everyKey _ tree_6rrlrl && everyKey _ tree_6rrlrr) = true
  rw [ok_tree_6rrlrl, ok_tree_6rrlrr]
  decide +kernel
def tree_6rrl : BinaryTree (List W) := .node [v0,v1,v2,v52,v4,v5] tree_6rrll tree_6rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrl : everyKey (rowOK 5 tree_5) tree_6rrl = true := by
  change (_ && everyKey _ tree_6rrll && everyKey _ tree_6rrlr) = true
  rw [ok_tree_6rrll, ok_tree_6rrlr]
  decide +kernel
def tree_6rrrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v1074,v5] (.node [v0,v1,v2,v3,v4,v1075,v5] (.node [v0,v1,v2,v3,v4,v1076,v5] (.node [v0,v1,v2,v3,v66,v5,v312] (.node [v0,v1,v2,v3,v66,v5] (.node [v0,v1,v2,v3,v66,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1077,v5] (.node [v0,v1,v2,v3,v4,v1078,v5] (.node [v0,v1,v2,v3,v4,v1079,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v265,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1080,v5] (.node [v0,v1,v2,v3,v4,v1081,v5] (.node [v0,v1,v2,v3,v4,v115,v5] (.node [v0,v1,v2,v3,v4,v1082,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v327,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1083,v5] (.node [v0,v1,v2,v3,v4,v330,v5] (.node [v0,v1,v2,v3,v4,v1084,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1085,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v1086,v5] (.node [v0,v1,v2,v3,v4,v1087,v5] (.node [v0,v1,v2,v3,v4,v1088,v5] (.node [v0,v1,v2,v3,v4,v369,v5] (.node [v0,v1,v2,v3,v4,v1089,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1090,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1091,v5] (.node [v0,v1,v2,v3,v4,v391,v5] (.node [v0,v1,v2,v3,v4,v1092,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1093,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v218,v5] (.node [v0,v1,v2,v3,v4,v499,v5] (.node [v0,v1,v2,v3,v4,v500,v5] (.node [v0,v1,v2,v3,v4,v1094,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v498,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1095,v5] (.node [v0,v1,v2,v3,v4,v1096,v5] (.node [v0,v1,v2,v3,v4,v1097,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v529,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrll : everyKey (rowOK 5 tree_5) tree_6rrrll = true := by decide +kernel
def tree_6rrrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v54] (.node [v0,v1,v2,v3,v4,v222,v5] (.node [v0,v1,v2,v3,v4,v43,v5] (.node [v0,v1,v2,v3,v4,v43] (.node [v0,v1,v2,v3,v4,v221,v5] (.node [v0,v1,v2,v3,v4,v512,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v43,v222] .nil .nil)) (.node [v0,v1,v2,v3,v4,v560,v5] (.node [v0,v1,v2,v3,v4,v558,v5] (.node [v0,v1,v2,v3,v4,v559,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v729,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v90,v5] (.node [v0,v1,v2,v3,v4,v108,v207] (.node [v0,v1,v2,v3,v4,v108,v5] (.node [v0,v1,v2,v3,v4,v108] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v90] .nil .nil)) (.node [v0,v1,v2,v3,v4,v73,v5] (.node [v0,v1,v2,v3,v4,v73] (.node [v0,v1,v2,v3,v4,v90,v211] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v73,v210] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v1098] (.node [v0,v1,v2,v3,v4,v5,v376] (.node [v0,v1,v2,v3,v4,v5] (.node [v0,v1,v2,v3,v4,v54,v201] (.node [v0,v1,v2,v3,v4,v54,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1099] (.node [v0,v1,v2,v3,v4,v5,v1100] (.node [v0,v1,v2,v3,v4,v5,v1101] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v400] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v298] (.node [v0,v1,v2,v3,v4,v5,v296] (.node [v0,v1,v2,v3,v4,v5,v1102] (.node [v0,v1,v2,v3,v4,v5,v1103] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v295] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v334] (.node [v0,v1,v2,v3,v4,v5,v1104] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v333] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlr : everyKey (rowOK 5 tree_5) tree_6rrrlr = true := by decide +kernel
def tree_6rrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v531,v5] tree_6rrrll tree_6rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrl : everyKey (rowOK 5 tree_5) tree_6rrrl = true := by
  change (_ && everyKey _ tree_6rrrll && everyKey _ tree_6rrrlr) = true
  rw [ok_tree_6rrrll, ok_tree_6rrrlr]
  decide +kernel
def tree_6rrrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5,v410] (.node [v0,v1,v2,v3,v4,v5,v431] (.node [v0,v1,v2,v3,v4,v5,v169] (.node [v0,v1,v2,v3,v4,v5,v168] (.node [v0,v1,v2,v3,v4,v5,v166] (.node [v0,v1,v2,v3,v4,v5,v1105] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v167] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v435] (.node [v0,v1,v2,v3,v4,v5,v1106] (.node [v0,v1,v2,v3,v4,v5,v1107] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v436] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v565] (.node [v0,v1,v2,v3,v4,v5,v437] (.node [v0,v1,v2,v3,v4,v5,v438] (.node [v0,v1,v2,v3,v4,v5,v439] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v440] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v564] (.node [v0,v1,v2,v3,v4,v5,v566] (.node [v0,v1,v2,v3,v4,v5,v406] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v304] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v360] (.node [v0,v1,v2,v3,v4,v5,v412] (.node [v0,v1,v2,v3,v4,v5,v320] (.node [v0,v1,v2,v3,v4,v5,v598] (.node [v0,v1,v2,v3,v4,v5,v599] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1108] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v207] (.node [v0,v1,v2,v3,v4,v5,v361] (.node [v0,v1,v2,v3,v4,v5,v388] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v387] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v358] (.node [v0,v1,v2,v3,v4,v5,v386] (.node [v0,v1,v2,v3,v4,v5,v362] (.node [v0,v1,v2,v3,v4,v5,v211] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v210] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v87] (.node [v0,v1,v2,v3,v4,v5,v201] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v308] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrl : everyKey (rowOK 5 tree_5) tree_6rrrrl = true := by decide +kernel
def tree_6rrrrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v166] (.node [v0,v1,v2,v3,v4,v5,v1109] (.node [v0,v1,v2,v3,v4,v5,v1110] (.node [v0,v1,v2,v3,v4,v5,v1111] (.node [v0,v1,v2,v3,v4,v5,v1112] (.node [v0,v1,v2,v3,v4,v5,v1113] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1114] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1115] (.node [v0,v1,v2,v3,v4,v5,v1116] (.node [v0,v1,v2,v3,v4,v5,v1117] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1118] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v1119] (.node [v0,v1,v2,v3,v4,v5,v1120] (.node [v0,v1,v2,v3,v4,v5,v1121] (.node [v0,v1,v2,v3,v4,v5,v1122] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1123] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1124] (.node [v0,v1,v2,v3,v4,v5,v1125] (.node [v0,v1,v2,v3,v4,v5,v1126] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1127] .nil .nil)))) (.node [v249,v1,v2,v3,v4,v5,v440] (.node [v0,v1,v2,v3,v4,v308,v312] (.node [v0,v1,v2,v3,v4,v169] (.node [v0,v1,v2,v3,v4,v167] (.node [v0,v1,v2,v3,v4,v168] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v87] .nil .nil)) (.node [v249,v205,v1,v2,v3,v4,v5] (.node [v0,v1,v2,v114,v4,v5] (.node [v0,v1,v2,v3,v115,v5] .nil .nil) .nil) (.node [v249,v209,v1,v2,v3,v4,v5] .nil .nil))) (.node [v67,v1,v2,v3,v4,v5] (.node [v205,v1,v2,v3,v4,v5,v210] (.node [v200,v1,v2,v3,v4,v5,v211] (.node [v192,v1,v2,v3,v4,v5,v207] .nil .nil) .nil) (.node [v209,v1,v2,v3,v4,v5,v201] .nil .nil)) (.node [v81,v1,v2,v3,v4,v5] (.node [v67,v1,v2,v3,v4,v5,v312] .nil .nil) (.node [v81,v1,v2,v3,v4,v5,v308] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrr : everyKey (rowOK 5 tree_5) tree_6rrrrr = true := by decide +kernel
def tree_6rrrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v312] tree_6rrrrl tree_6rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrr : everyKey (rowOK 5 tree_5) tree_6rrrr = true := by
  change (_ && everyKey _ tree_6rrrrl && everyKey _ tree_6rrrrr) = true
  rw [ok_tree_6rrrrl, ok_tree_6rrrrr]
  decide +kernel
def tree_6rrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v335] tree_6rrrl tree_6rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrr : everyKey (rowOK 5 tree_5) tree_6rrr = true := by
  change (_ && everyKey _ tree_6rrrl && everyKey _ tree_6rrrr) = true
  rw [ok_tree_6rrrl, ok_tree_6rrrr]
  decide +kernel
def tree_6rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v82,v5,v308] tree_6rrl tree_6rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rr : everyKey (rowOK 5 tree_5) tree_6rr = true := by
  change (_ && everyKey _ tree_6rrl && everyKey _ tree_6rrr) = true
  rw [ok_tree_6rrl, ok_tree_6rrr]
  decide +kernel
def tree_6r : BinaryTree (List W) := .node [v0,v1,v2,v1128,v3,v4,v5] tree_6rl tree_6rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6r : everyKey (rowOK 5 tree_5) tree_6r = true := by
  change (_ && everyKey _ tree_6rl && everyKey _ tree_6rr) = true
  rw [ok_tree_6rl, ok_tree_6rr]
  decide +kernel
def tree_6 : BinaryTree (List W) := .node [v99,v41,v0,v1,v2,v3,v4] tree_6l tree_6r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6 : everyKey (rowOK 5 tree_5) tree_6 = true := by
  change (_ && everyKey _ tree_6l && everyKey _ tree_6r) = true
  rw [ok_tree_6l, ok_tree_6r]
  decide +kernel
theorem closed_6 : Closed 6 tree_6 := closed_next 5 (by decide) tree_6 tree_5 closed_5 ok_tree_6
def tree_7l : BinaryTree (List W) := (.node [v199,v0,v1,v2,v3,v4,v5] (.node [v171,v0,v1,v2,v3,v4,v5] (.node [v262,v0,v1,v2,v3,v4,v5] (.node [v10,v0,v1,v2,v3,v4,v5] (.node [v10,v0,v1,v2,v3,v4] .nil .nil) (.node [v246,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v270,v0,v1,v2,v3,v4,v5] (.node [v266,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v189,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v195,v0,v1,v2,v3,v4,v5] (.node [v263,v0,v1,v2,v3,v4,v5] (.node [v193,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v191,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v194,v0,v1,v2,v3,v4,v5] (.node [v197,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v247,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v62,v0,v1,v2,v3,v4,v5] (.node [v172,v0,v1,v2,v3,v4,v5] (.node [v40,v0,v1,v2,v3,v4,v5] (.node [v202,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v198,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v271,v0,v1,v2,v3,v4,v5] (.node [v204,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v203,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v267,v0,v1,v2,v3,v4,v5] (.node [v190,v0,v1,v2,v3,v4,v5] (.node [v196,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v208,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v93,v0,v1,v2,v3,v4,v5] (.node [v88,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v41,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7l : everyKey (rowOK 6 tree_6) tree_7l = true := by decide +kernel
def tree_7r : BinaryTree (List W) := (.node [v0,v1,v2,v3,v219,v4,v5] (.node [v0,v106,v1,v2,v3,v4,v5] (.node [v0,v205,v1,v2,v3,v4,v5] (.node [v0,v192,v1,v2,v3,v4,v5] (.node [v0,v249,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v200,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v86,v1,v2,v3,v4,v5] (.node [v0,v209,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v98,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v125,v2,v3,v4,v5] (.node [v0,v1,v96,v2,v3,v4,v5] (.node [v0,v124,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v111,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v29,v3,v4,v5] (.node [v0,v1,v2,v120,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v145,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v320] (.node [v0,v1,v2,v3,v4,v221,v5] (.node [v0,v1,v2,v3,v154,v4,v5] (.node [v0,v1,v2,v3,v217,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v218,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v440] (.node [v0,v1,v2,v3,v4,v222,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v304] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v201] (.node [v0,v1,v2,v3,v4,v5,v211] (.node [v0,v1,v2,v3,v4,v5,v207] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v210] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v312] (.node [v0,v1,v2,v3,v4,v5,v308] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7r : everyKey (rowOK 6 tree_6) tree_7r = true := by decide +kernel
def tree_7 : BinaryTree (List W) := .node [v41,v0,v1,v2,v3,v4,v5] tree_7l tree_7r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7 : everyKey (rowOK 6 tree_6) tree_7 = true := by
  change (_ && everyKey _ tree_7l && everyKey _ tree_7r) = true
  rw [ok_tree_7l, ok_tree_7r]
  decide +kernel
theorem closed_7 : Closed 7 tree_7 := closed_next 6 (by decide) tree_7 tree_6 closed_6 ok_tree_7
def tree_8 : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5] .nil .nil)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_8 : everyKey (rowOK 7 tree_7) tree_8 = true := by decide +kernel
theorem closed_8 : Closed 8 tree_8 := closed_next 7 (by decide) tree_8 tree_7 closed_7 ok_tree_8
theorem lower6 : ∀ z, z = goal ∨ z = ~~~goal → ¬ build basicOps z 8 ins6.toFinset := @no_build 8 tree_8 ins6 nd6 (by decide) closed_8 (by decide +kernel)
def gates6 : List Gate := [⟨.and, [0, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [13, 7]⟩, ⟨.and, [14, 11]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem upper6 : ∃ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧ gs.length = 10 ∧ ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = Nat.testBit (3936921728 * 2 ^ 32 + 3229646976) (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0) := by
  exact ⟨gates6, 15, by simp [gates6], rfl, by decide +kernel⟩

end PEqualNP.Outside.L_meta_93436

open PEqualNP.Outside.L_meta_93436 in
theorem PEqualNP.Outside.L_meta_93436 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3936921728 * 2 ^ 32 + 3229646976) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3936921728 * 2 ^ 32 + 3229646976) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s h
  obtain ⟨C, basis, size, computes⟩ := h
  obtain ⟨gates, output, mono, bound, correct⟩ :=
    replace (3936921728 * 2 ^ 32 + 3229646976) 10 ins6 nd6 rows6 rfl
      lower6 upper6 C.gates C.output basis computes
  exact ⟨⟨gates, output⟩, mono, bound.trans size, correct⟩
