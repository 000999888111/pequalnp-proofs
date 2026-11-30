import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88525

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

abbrev W := BitVec 128

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 64 := ((x >>> 64) ^^^ x).setWidth 64
def cuts (ws : List W) : BitVec 64 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 64) ++ (0 : BitVec 64)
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

def differs (i : Fin 64) (w : W) : Prop :=
  w.getLsbD (64+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 64) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 64+i.val < 128 := by omega
  have hi' : i.val < 128 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 64) :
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
  change (cuts ws)[j] = (BitVec.allOnes 64)[j]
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

def insertW (x : W) : List W → List W
  | [] => [x]
  | y :: ys => if x.toNat ≤ y.toNat then x :: y :: ys else y :: insertW x ys

def canon : List W → List W
  | [] => []
  | x :: xs => insertW x (canon xs)

theorem insertW_perm (x : W) : ∀ l : List W, (insertW x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold insertW
    split
    · exact List.Perm.refl _
    · exact ((insertW_perm x ys).cons y).trans (List.Perm.swap _ _ _)

theorem canon_perm : ∀ l : List W, (canon l).Perm l
  | [] => List.Perm.refl _
  | x :: xs => (insertW_perm x (canon xs)).trans ((canon_perm xs).cons x)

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
    (pairs ws).any (fun (a, b, r) => dispatch extra (fun e l => optimized k e (canon l)) a b r)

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
          dispatch extra (fun e l => optimized k e (canon l)) a b r = true := by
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
        have hcn : (canon (z :: kept)).Perm (z :: kept) := canon_perm _
        apply dispatch_complete (k := k) (extra := extra) (fun e l => optimized k e (canon l)) hop hk (by omega) (by omega) (cuts_full hg hl)
        refine ih _ _ (hcn.nodup_iff.mpr hnd) ?_ (by rw [List.toFinset_eq_of_perm _ _ hcn]; exact hl)
        rw [hcn.length_eq]; simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) (canon ws)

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
  have hcn : (canon ws).Perm ws := canon_perm ws
  have hopt : optimized n (n+1-ws.length) (canon ws) = true :=
    optimized_complete hg n (canon ws) _ (hcn.nodup_iff.mpr hnd) (by rw [hcn.length_eq]; omega) (by rw [List.toFinset_eq_of_perm _ _ hcn]; exact hl')
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', hopt]⟩

def kidsOf (extra : ℕ) (a b : W) (r : List W) (w : W) : List (ℕ × List W) :=
  let v := sep w ||| cuts r
  (if v == -1 then [(extra, canon (w :: r))] else []) ++
  (if extra != 0 && (v ||| sep a == -1) then [(extra - 1, canon (w :: a :: r))] else []) ++
  (if extra != 0 && (v ||| sep b == -1) then [(extra - 1, canon (w :: b :: r))] else []) ++
  (if extra ≥ 2 && (v ||| sep a ||| sep b == -1) then [(extra - 2, canon (w :: a :: b :: r))] else [])

def children (c : ℕ × List W) : List (ℕ × List W) :=
  (pairs c.2).flatMap fun p => (ops p.1 p.2.1).flatMap fun w => kidsOf c.1 p.1 p.2.1 p.2.2 w

def goalFree (ws : List W) : Bool := !(ws == [goal] || ws == [~~~goal])

theorem dispatch_false {extra k : ℕ} {a b : W} {r : List W}
    (h : ∀ w ∈ ops a b, ∀ c ∈ kidsOf extra a b r w, optimized k c.1 c.2 = false) :
    dispatch extra (fun e l => optimized k e (canon l)) a b r = false := by
  unfold dispatch
  rw [List.any_eq_false]
  intro w hw hcon
  have h1 := h w hw
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at hcon
  rcases hcon with (⟨hv, hn⟩ | ⟨hx, (⟨hv, hn⟩ | ⟨hv, hn⟩)⟩) | ⟨⟨hx, hv⟩, hn⟩
  · have := h1 (extra, canon (w :: r)) (by simp [kidsOf, hv])
    simp_all
  · have := h1 (extra - 1, canon (w :: a :: r)) (by simp [kidsOf, hv, hx])
    simp_all
  · have := h1 (extra - 1, canon (w :: b :: r)) (by simp [kidsOf, hv, hx])
    simp_all
  · have := h1 (extra - 2, canon (w :: a :: b :: r)) (by simp [kidsOf, hv, hx])
    simp_all

theorem opt_false {k e : ℕ} {ws : List W} (hg : goalFree ws = true)
    (h : ∀ c ∈ children (e, ws), optimized k c.1 c.2 = false) :
    optimized (k + 1) e ws = false := by
  unfold optimized
  rw [Bool.or_eq_false_iff]
  refine ⟨by simpa [goalFree] using hg, ?_⟩
  rw [List.any_eq_false]
  rintro ⟨a, b, r⟩ hx hcon
  have key := dispatch_false (extra := e) (k := k) (a := a) (b := b) (r := r)
    (fun w hw c hc => h c (List.mem_flatMap.mpr ⟨(a, b, r), hx, List.mem_flatMap.mpr ⟨w, hw, hc⟩⟩))
  simp_all

def FalseAt (k : ℕ) (L : List (ℕ × List W)) : Prop := ∀ c ∈ L, optimized k c.1 c.2 = false

theorem falseAt_expand {k : ℕ} {L : List (ℕ × List W)}
    (hg : ∀ c ∈ L, goalFree c.2 = true) (h : FalseAt k (L.flatMap children)) : FalseAt (k + 1) L := by
  intro c hc
  exact opt_false (hg c hc) (fun c' hc' => h c' (List.mem_flatMap.mpr ⟨c, hc, hc'⟩))

def expandN : ℕ → List (ℕ × List W) → List (ℕ × List W)
  | 0, L => L
  | d + 1, L => expandN d (L.flatMap children)

def allGoalFree : ℕ → List (ℕ × List W) → Bool
  | 0, _ => true
  | d + 1, L => L.all (fun c => goalFree c.2) && allGoalFree d (L.flatMap children)

theorem falseAt_expandN : ∀ (d : ℕ) {j : ℕ} {L : List (ℕ × List W)},
    allGoalFree d L = true → FalseAt j (expandN d L) → FalseAt (j + d) L
  | 0, _, _, _, h => h
  | d + 1, j, L, hg, h => by
    simp only [allGoalFree, Bool.and_eq_true, List.all_eq_true] at hg
    exact falseAt_expand hg.1 (falseAt_expandN d hg.2 h)

def level0 (n : ℕ) (inputs : List W) : List (ℕ × List W) :=
  (inputs.sublists.filter (fun ws => decide (ws.length ≤ n + 1) && (cuts ws == -1))).map
    (fun ws => (n + 1 - ws.length, canon ws))

theorem search_of_false {n : ℕ} {inputs : List W} (h : FalseAt n (level0 n inputs)) :
    search n inputs = false := by
  unfold search
  rw [List.any_eq_false]
  intro ws hws hcon
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcon
  obtain ⟨⟨hl, hc⟩, ho⟩ := hcon
  have hmem : (n + 1 - ws.length, canon ws) ∈ level0 n inputs := by
    simp only [level0, List.mem_map, List.mem_filter]
    exact ⟨ws, ⟨hws, by simp [hl, hc]⟩, rfl⟩
  have := h _ hmem
  simp_all

theorem search_false_of_chunks {n d j : ℕ} {inputs : List W} (hj : j + d = n)
    (hg : allGoalFree d (level0 n inputs) = true)
    (hl : FalseAt j (expandN d (level0 n inputs))) : search n inputs = false := by
  subst hj
  exact search_of_false (falseAt_expandN d hg hl)

def chunkOK (j : ℕ) (L : List (ℕ × List W)) : Bool := L.all fun c => !optimized j c.1 c.2

theorem falseAt_of_chunkOK {j : ℕ} {L : List (ℕ × List W)} (h : chunkOK j L = true) : FalseAt j L := by
  intro c hc
  have := List.all_eq_true.mp h c hc
  simpa using this

def hashW (acc : ℕ) (w : W) : ℕ := (acc * 31 + w.toNat) % 1000003

def hashS (nb : ℕ) (c : ℕ × List W) : ℕ := (c.2.foldl hashW c.1) % nb

def inB (bk : List (List (ℕ × List W))) (c : ℕ × List W) : Bool :=
  (bk.getD (hashS bk.length c) []).any fun x => decide (x = c)

theorem inB_mem {bk : List (List (ℕ × List W))} {c : ℕ × List W} (h : inB bk c = true) :
    c ∈ bk.flatten := by
  unfold inB at h
  rw [List.any_eq_true] at h
  obtain ⟨x, hx, hxc⟩ := h
  have hxc' : x = c := of_decide_eq_true hxc
  subst hxc'
  rw [List.mem_flatten]
  by_cases hi : hashS bk.length x < bk.length
  · exact ⟨bk.getD (hashS bk.length x) [], by simp [List.getD_eq_getElem?_getD, hi], hx⟩
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi)] at hx

def windowsF (j : ℕ) (L : List (List (ℕ × List W))) (a : ℕ) : List ℕ → Bool
  | [] => (L.drop a).isEmpty
  | s :: rest => chunkOK j ((L.drop a).take s).flatten && windowsF j L (a + s) rest

theorem falseAt_of_windowsF {j : ℕ} {L : List (List (ℕ × List W))} :
    ∀ (sizes : List ℕ) (a : ℕ), windowsF j L a sizes = true → FalseAt j (L.drop a).flatten
  | [], a, h => by
    intro c hc
    simp only [windowsF, List.isEmpty_iff] at h
    rw [h] at hc
    simp at hc
  | s :: rest, a, h => by
    simp only [windowsF, Bool.and_eq_true] at h
    have h1 := falseAt_of_chunkOK h.1
    have h2 := falseAt_of_windowsF rest (a + s) h.2
    intro c hc
    have split : L.drop a = (L.drop a).take s ++ L.drop (a + s) := by
      rw [← List.drop_drop, List.take_append_drop]
    rw [split, List.flatten_append] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h1 c hc
    · exact h2 c hc

theorem windowsF_cons {j : ℕ} {L : List (List (ℕ × List W))} {a s : ℕ} {rest : List ℕ}
    (h1 : chunkOK j ((L.drop a).take s).flatten = true)
    (h2 : windowsF j L (a + s) rest = true) : windowsF j L a (s :: rest) = true := by
  simp [windowsF, h1, h2]

theorem windowsF_nil {j : ℕ} {L : List (List (ℕ × List W))} {a : ℕ} (h : (L.drop a).isEmpty = true) :
    windowsF j L a [] = true := h

theorem dispatch_mono {extra : ℕ} {n1 n2 : ℕ → List W → Bool} (a b : W) (r : List W)
    (h : ∀ e l, n2 e l = true → n1 e l = true) :
    dispatch extra n2 a b r = true → dispatch extra n1 a b r = true := by
  unfold dispatch
  simp only [List.any_eq_true]
  rintro ⟨w, hw, hx⟩
  refine ⟨w, hw, ?_⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hx ⊢
  rcases hx with (⟨hv, hn⟩ | ⟨hx1, (⟨hv, hn⟩ | ⟨hv, hn⟩)⟩) | ⟨⟨hx1, hv⟩, hn⟩
  · exact Or.inl (Or.inl ⟨hv, h _ _ hn⟩)
  · exact Or.inl (Or.inr ⟨hx1, Or.inl ⟨hv, h _ _ hn⟩⟩)
  · exact Or.inl (Or.inr ⟨hx1, Or.inr ⟨hv, h _ _ hn⟩⟩)
  · exact Or.inr ⟨⟨hx1, hv⟩, h _ _ hn⟩

def optB (S : ℕ × List W → Bool) : ℕ → ℕ → List W → Bool
  | 0, e, ws => S (e, ws)
  | k + 1, e, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch e (fun e' l => optB S k e' (canon l)) a b r)

theorem optB_sound (S : ℕ × List W → Bool) (J : ℕ)
    (hS : ∀ c, S c = false → optimized J c.1 c.2 = false) :
    ∀ (k e : ℕ) (ws : List W), optB S k e ws = false → optimized (J + k) e ws = false
  | 0, e, ws, h => hS (e, ws) h
  | k + 1, e, ws, h => by
    have ih := optB_sound S J hS k
    unfold optB at h
    rw [Bool.or_eq_false_iff] at h
    show optimized ((J + k) + 1) e ws = false
    unfold optimized
    rw [Bool.or_eq_false_iff]
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    rw [List.any_eq_false] at h2 ⊢
    rintro ⟨a, b, r⟩ hp hcon
    apply h2 (a, b, r) hp
    refine dispatch_mono a b r ?_ hcon
    intro e' l hl
    by_contra hne
    have hf : optB S k e' (canon l) = false := by simpa using hne
    have := ih e' (canon l) hf
    simp_all

def chunkB (S : ℕ × List W → Bool) (d : ℕ) (L : List (ℕ × List W)) : Bool :=
  L.all fun c => !optB S d c.1 c.2

def windowsG (f : List (ℕ × List W) → Bool) (L : List (ℕ × List W)) (a : ℕ) : List ℕ → Bool
  | [] => (L.drop a).isEmpty
  | s :: rest => f ((L.drop a).take s) && windowsG f L (a + s) rest

theorem windowsG_sound {f : List (ℕ × List W) → Bool} {P : ℕ × List W → Prop}
    (hf : ∀ X, f X = true → ∀ c ∈ X, P c) {L : List (ℕ × List W)} :
    ∀ (sizes : List ℕ) (a : ℕ), windowsG f L a sizes = true → ∀ c ∈ L.drop a, P c
  | [], a, h => by
    intro c hc
    simp only [windowsG, List.isEmpty_iff] at h
    rw [h] at hc
    simp at hc
  | s :: rest, a, h => by
    simp only [windowsG, Bool.and_eq_true] at h
    have h1 := hf _ h.1
    have h2 := windowsG_sound hf rest (a + s) h.2
    intro c hc
    have split : L.drop a = (L.drop a).take s ++ L.drop (a + s) := by
      rw [← List.drop_drop, List.take_append_drop]
    rw [split] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h1 c hc
    · exact h2 c hc

theorem windowsG_cons {f : List (ℕ × List W) → Bool} {L : List (ℕ × List W)} {a s : ℕ} {rest : List ℕ}
    (h1 : f ((L.drop a).take s) = true) (h2 : windowsG f L (a + s) rest = true) :
    windowsG f L a (s :: rest) = true := by
  simp [windowsG, h1, h2]

theorem windowsG_nil {f : List (ℕ × List W) → Bool} {L : List (ℕ × List W)} {a : ℕ}
    (h : (L.drop a).isEmpty = true) : windowsG f L a [] = true := h

theorem search_false_B {n dp J d : ℕ} {inputs : List W} {bk : List (List (ℕ × List W))} {sa sb : List ℕ}
    (hj : J + d + dp = n)
    (hg : allGoalFree dp (level0 n inputs) = true)
    (hB : windowsF J bk 0 sb = true)
    (hA : windowsG (chunkB (fun c => !inB bk c) d) (expandN dp (level0 n inputs)) 0 sa = true) :
    search n inputs = false := by
  have hBF : FalseAt J bk.flatten := by
    have := falseAt_of_windowsF sb 0 hB
    simpa using this
  have hS : ∀ c, (fun c => !inB bk c) c = false → optimized J c.1 c.2 = false := by
    intro c hc
    have hin : inB bk c = true := by simpa using hc
    exact hBF c (inB_mem hin)
  have hP : ∀ c ∈ (expandN dp (level0 n inputs)).drop 0, optB (fun c => !inB bk c) d c.1 c.2 = false := by
    refine windowsG_sound (P := fun c => optB (fun c => !inB bk c) d c.1 c.2 = false) ?_ sa 0 hA
    intro X hX c hc
    have := List.all_eq_true.mp hX c hc
    simpa using this
  have hF : FalseAt (J + d) (expandN dp (level0 n inputs)) := by
    intro c hc
    exact optB_sound _ J hS d c.1 c.2 (hP c (by simpa using hc))
  exact search_false_of_chunks (j := J + d) (d := dp) hj hg hF

theorem getD_mem_or_nil {α : Type} (l : List (List α)) (i : ℕ) :
    l.getD i [] ∈ l ∨ l.getD i [] = [] := by
  by_cases hi : i < l.length
  · left
    simp [List.getD_eq_getElem?_getD, hi]
  · right
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi)]

def inB2 (g nb : ℕ) (bk2 : List (List (List (ℕ × List W)))) (c : ℕ × List W) : Bool :=
  ((bk2.getD (hashS nb c / g) []).getD (hashS nb c % g) []).any fun x => decide (x = c)

theorem inB2_mem {g nb : ℕ} {bk2 : List (List (List (ℕ × List W)))} {c : ℕ × List W}
    (h : inB2 g nb bk2 c = true) : c ∈ bk2.flatten.flatten := by
  unfold inB2 at h
  rw [List.any_eq_true] at h
  obtain ⟨x, hx, hxc⟩ := h
  have hxc' : x = c := of_decide_eq_true hxc
  subst hxc'
  have hG := getD_mem_or_nil bk2 (hashS nb x / g)
  have hB := getD_mem_or_nil (bk2.getD (hashS nb x / g) []) (hashS nb x % g)
  rw [List.mem_flatten]
  rcases hB with hB | hB
  · rcases hG with hG | hG
    · exact ⟨_, List.mem_flatten.mpr ⟨_, hG, hB⟩, hx⟩
    · rw [hG] at hB
      simp at hB
  · rw [hB] at hx
    simp at hx

theorem search_false_B2 {n dp J d g nb : ℕ} {inputs : List W} {bk2 : List (List (List (ℕ × List W)))} {sa sb : List ℕ}
    (hj : J + d + dp = n)
    (hg : allGoalFree dp (level0 n inputs) = true)
    (hB : windowsF J bk2.flatten 0 sb = true)
    (hA : windowsG (chunkB (fun c => !inB2 g nb bk2 c) d) (expandN dp (level0 n inputs)) 0 sa = true) :
    search n inputs = false := by
  have hBF : FalseAt J bk2.flatten.flatten := by
    have := falseAt_of_windowsF sb 0 hB
    simpa using this
  have hS : ∀ c, (fun c => !inB2 g nb bk2 c) c = false → optimized J c.1 c.2 = false := by
    intro c hc
    have hin : inB2 g nb bk2 c = true := by simpa using hc
    exact hBF c (inB2_mem hin)
  have hP : ∀ c ∈ (expandN dp (level0 n inputs)).drop 0, optB (fun c => !inB2 g nb bk2 c) d c.1 c.2 = false := by
    refine windowsG_sound (P := fun c => optB (fun c => !inB2 g nb bk2 c) d c.1 c.2 = false) ?_ sa 0 hA
    intro X hX c hc
    have := List.all_eq_true.mp hX c hc
    simpa using this
  have hF : FalseAt (J + d) (expandN dp (level0 n inputs)) := by
    intro c hc
    exact optB_sound _ J hS d c.1 c.2 (hP c (by simpa using hc))
  exact search_false_of_chunks (j := J + d) (d := dp) hj hg hF

theorem search_false_C2 {n dp J d g1 nb1 g2 nb2 : ℕ} {inputs : List W}
    {bkA bkB : List (List (List (ℕ × List W)))} {sa sb sc : List ℕ}
    (hj : J + 1 + d + dp = n)
    (hg : allGoalFree dp (level0 n inputs) = true)
    (hC : windowsF J bkB.flatten 0 sc = true)
    (hB : windowsG (chunkB (fun c => !inB2 g2 nb2 bkB c) 1) bkA.flatten.flatten 0 sb = true)
    (hA : windowsG (chunkB (fun c => !inB2 g1 nb1 bkA c) d) (expandN dp (level0 n inputs)) 0 sa = true) :
    search n inputs = false := by
  have hCF : FalseAt J bkB.flatten.flatten := by
    have := falseAt_of_windowsF sc 0 hC
    simpa using this
  have hS2 : ∀ c, (fun c => !inB2 g2 nb2 bkB c) c = false → optimized J c.1 c.2 = false := by
    intro c hc
    have hin : inB2 g2 nb2 bkB c = true := by simpa using hc
    exact hCF c (inB2_mem hin)
  have hP2 : ∀ c ∈ bkA.flatten.flatten, optimized (J + 1) c.1 c.2 = false := by
    have h1 : ∀ c ∈ (bkA.flatten.flatten).drop 0, optB (fun c => !inB2 g2 nb2 bkB c) 1 c.1 c.2 = false := by
      refine windowsG_sound (P := fun c => optB (fun c => !inB2 g2 nb2 bkB c) 1 c.1 c.2 = false) ?_ sb 0 hB
      intro X hX c hc
      have := List.all_eq_true.mp hX c hc
      simpa using this
    intro c hc
    exact optB_sound _ J hS2 1 c.1 c.2 (h1 c (by simpa using hc))
  have hS1 : ∀ c, (fun c => !inB2 g1 nb1 bkA c) c = false → optimized (J + 1) c.1 c.2 = false := by
    intro c hc
    have hin : inB2 g1 nb1 bkA c = true := by simpa using hc
    exact hP2 c (inB2_mem hin)
  have hP : ∀ c ∈ (expandN dp (level0 n inputs)).drop 0, optB (fun c => !inB2 g1 nb1 bkA c) d c.1 c.2 = false := by
    refine windowsG_sound (P := fun c => optB (fun c => !inB2 g1 nb1 bkA c) d c.1 c.2 = false) ?_ sa 0 hA
    intro X hX c hc
    have := List.all_eq_true.mp hX c hc
    simpa using this
  have hF : FalseAt (J + 1 + d) (expandN dp (level0 n inputs)) := by
    intro c hc
    exact optB_sound _ (J + 1) hS1 d c.1 c.2 (hP c (by simpa using hc))
  exact search_false_of_chunks (j := J + 1 + d) (d := dp) hj hg hF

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
  · change reachable av (BitVec.allOnes 128 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 128)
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

private def bit (k : Fin 128) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 128) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 128) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#128)[k.val] = false; simp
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
  Nat.testBit (4008372928 * 2 ^ 32 + 4004169856) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

theorem bound_from_search (inputs : List W) (width : inputs.length = 6)
    (nd : inputs.Nodup) (reject : search 8 inputs = false)
    (sample : ∀ k : Fin 128,
      target (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x) :
    8 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 128) :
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

def rows : List W :=
  [(0x80002a35e042561b#64 ++ 0xdf447e7fe0c7fe3f#64 : BitVec 128),
   (0x8119988c2d1930ed#64 ++ 0xffbb998c7f3933ff#64 : BitVec 128),
   (0x04c2e17057c1c346#64 ++ 0xeec3e1f07fc1c3c7#64 : BitVec 128),
   (0x08ec01da82ee03b0#64 ++ 0x7dfc01ff83fe03f8#64 : BitVec 128),
   (0x12f7d40003b5a800#64 ++ 0x77fffe0003fffc00#64 : BitVec 128),
   (0x22ff7fef78000000#64 ++ 0x7afffffffc000000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [13, 14]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x04c2c14017818144 0x208381801f0001c0

def z1 : W := mkw 0x08ec01da82ee03b0 0x7dfc01ff83fe03f8

def z2 : W := mkw 0x0ceee1fad7efc3f6 0xffffe1ffffffc3ff

def z3 : W := mkw 0x12f7d40003b5a800 0x77fffe0003fffc00

def z4 : W := mkw 0x22ff7fef78000000 0x7afffffffc000000

def z5 : W := mkw 0x80002a35e042561b 0xdf447e7fe0c7fe3f

def z6 : W := mkw 0x8119988c2d1930ed 0xffbb998c7f3933ff

def z7 : W := mkw 0x0000800005010044 0xee8381807f0103c7

def z8 : W := mkw 0x08e4015282e60310 0x0044007380c60000

def z9 : W := mkw 0x0ce6e172d7e7c356 0xeec7e1f3ffc7c3c7

def z10 : W := mkw 0x04c2e17057c1c346 0xeec3e1f07fc1c3c7

def z11 : W := mkw 0x22ffffef79112000 0x7fffffffff393000

def z12 : W := mkw 0x00193aad68000000 0x7afffffffc000000

def z13 : W := mkw 0x00002231c0424612 0x0044667380c6cc00

def z14 : W := mkw 0x04c2e371d7c3c756 0xeec7e7f3ffc7cfc7

def z15 : W := mkw 0x082c008a802e00b0 0x113c000f803e0038

def z16 : W := mkw 0x24082bff7c404346 0x880001fffc0003c7

def z17 : W := mkw 0x08ec01ca82ae01b0 0x31bc018f833e01f8

def z18 : W := mkw 0x0402e0305541c246 0xce43e0707cc1c207

def z19 : W := mkw 0x12e6440002a48800 0x75fc660003fecc00

def z20 : W := mkw 0x06f7f57057c1c346 0xfefffff07fc1c3c7

def z21 : W := mkw 0x02f77e2560000000 0x7afffe7fe0000000

def z22 : W := mkw 0x8108088c2c0810ed 0xdf00198c7c0133ff

def z23 : W := mkw 0x08ec2bffe2ee03b0 0x7ffc7fffe3fe03f8

def z24 : W := mkw 0x92f7d41083f7fe1b 0xf7fffe0003fffe3f

def z25 : W := mkw 0x22e6676350000000 0x6ac7e7f3fc000000

def z26 : W := mkw 0x00080088000800a0 0x7db8018c033803f8

def z27 : W := mkw 0x89fd99deafff33fd 0xffff99ffffff33ff

def z28 : W := mkw 0x1affd48a83bfa8b0 0x77fffe0f83fffc38

def z29 : W := mkw 0x22137e2578000000 0x0203fe007c000000

def z30 : W := mkw 0x00e4014200000000 0x0044007380000000

def z31 : W := mkw 0x80002a256000540b 0x82007e006001fc07

def z32 : W := mkw 0x811198042d11304d 0x820398007c013007

def z33 : W := mkw 0x00fd19ce28000000 0x7aff99fffc000000

def z34 : W := mkw 0x32ffd5ca1bb5a800 0x20bb81801f380000

def z35 : W := mkw 0x12f7d40003b5a800 0x20bb800003380000

def z36 : W := mkw 0x80002a35e042561b 0x8800007fe000023f

def z37 : W := mkw 0x011990880d1920e4 0x20bb81801f3801c0

def z38 : W := mkw 0x8108088c2c0810ed 0x8800018c7c0003ff

def z39 : W := mkw 0x00ec01ca000800a0 0x7dfc01ff833803f8

def z40 : W := mkw 0xa3ffffef7d1930ed 0xffffffffff3933ff

def z41 : W := mkw 0x26e6e77357c1c346 0xeec7e7f3ffc1c3c7

def z42 : W := mkw 0x22e6676350000000 0x0044667380000000

def z43 : W := mkw 0x81008000051930ed 0x85000000033933ff

def z44 : W := mkw 0x8000080420001009 0xdf00180c6001323f

def z45 : W := mkw 0x8119babded5b76ff 0xffffffffffffffff

def z46 : W := mkw 0x0000a03045414246 0xeec3e1f07fc1c3c7

def z47 : W := mkw 0x0000800005010044 0x84000000030103c7

def z48 : W := mkw 0x0019188c28000000 0x1038180c00000000

def z49 : W := mkw 0x8000aa35e543565f 0xffc7ffffffc7ffff

def z50 : W := mkw 0x80002a35e042561b 0x8a007e7fe001fe3f

def z51 : W := mkw 0x32ffffef7bb5a800 0x7ffffffffffffc00

def z52 : W := mkw 0xa2ff7ffff842561b 0xfffffffffcc7fe3f

def z53 : W := mkw 0x0400a17055414346 0xee8381f07f0103c7

def z54 : W := mkw 0x040260205000c002 0x000060000000c000

def z55 : W := mkw 0x81199a8dad1b34fd 0xffbf9f8fff3f3fff

def z56 : W := mkw 0x2aff7fef7aac01a0 0x7affffffff3801c0

def z57 : W := mkw 0x04c2c01007c1c346 0xe6c3e00003c1c3c7

def z58 : W := mkw 0x20082bef78000000 0x5a447ffffc000000

def z59 : W := mkw 0x12e6440002a48800 0x0044660000c6cc00

def z60 : W := mkw 0x32ff7fef7aa48800 0x7afffffffcc6cc00

def z61 : W := mkw 0x00ec01da80420210 0x7dfc01ff80c60238

def z62 : W := mkw 0x88082bffe04a57bb 0x880001ffe00003ff

def z63 : W := mkw 0x88ec2bffe2ee57bb 0xfffc7fffe3ffffff

def z64 : W := mkw 0x0400a03047c1c346 0xce40607063c1c3c7

def z65 : W := mkw 0x00c2616050000000 0x6ac3e1f07c000000

def z66 : W := mkw 0x8119188c281830a9 0x7bbb998c7c383038

def z67 : W := mkw 0x0000203040404202 0xce40607060c1c207

def z68 : W := mkw 0x84c2eb75f7c3d75f 0xffc7ffffffc7ffff

def z69 : W := mkw 0x0008008800000000 0x78b8018c00000000

def z70 : W := mkw 0x0800001082ee03b0 0x0500000003fe03f8

def z71 : W := mkw 0x0402e1705541c346 0x8a03e1f07c01c3c7

def z72 : W := mkw 0x00c0815007c10344 0xeec381f07fc103c7

def z73 : W := mkw 0x800000108042561b 0xd7447e0000c7fe3f

def z74 : W := mkw 0xa2ff7ffff842561b 0xfafffffffc00023f

def z75 : W := mkw 0x1011900003b5a800 0x77bb980003fffc00

def z76 : W := mkw 0x23ffffef7d1920e4 0x7affffffff3801c0

def z77 : W := mkw 0x20082bef78000000 0x080001fffc000000

def z78 : W := mkw 0x04c2617052c0c302 0x6ac3e1f07cc0c000

def z79 : W := mkw 0x00080098804a02b0 0x7dfc01ff83fe03f8

def z80 : W := mkw 0x80002a35e042561b 0x87007e0060c7fe3f

def z81 : W := mkw 0xa313fe257d11304d 0x8203fe007c013007

def z82 : W := mkw 0x0000203040404202 0xdf447e7060c7fe07

def z83 : W := mkw 0x0cec21fad6ee43f6 0xfdfc01fffffe03ff

def z84 : W := mkw 0x080801da804a03b0 0x080001ff800003f8

def z85 : W := mkw 0x02f7540000000000 0x72fffe0000000000

def z86 : W := mkw 0x1000800003b5a800 0x0500000003fffc00

def z87 : W := mkw 0x00ec01ca02a40000 0x7dfc01ff83fe0000

def z88 : W := mkw 0x08e4001082ee03b0 0x75fc000003fe03f8

def z89 : W := mkw 0x0000000000000000 0x57447e0000c7fc00

def z90 : W := mkw 0x8119988c2d1930ed 0xa8bb818c7f3803ff

def z91 : W := mkw 0x00c2e16055010044 0xeec3e1f07f0103c7

def z92 : W := mkw 0x02f7d40001112000 0x77fffe0003393000

def z93 : W := mkw 0x22fd1fcf28000000 0x78fc1fff80000000

def z94 : W := mkw 0x16f7f57057f5eb46 0xfffffff07fffffc7

def z95 : W := mkw 0x8119188c281830a9 0x1138180c00383038

def z96 : W := mkw 0x2aff7ffffaee03b0 0x7ffffffffffe03f8

def z97 : W := mkw 0x22ffffef7d010044 0xfeffffffff0103c7

def z98 : W := mkw 0x81fd988c2fbd30ed 0xffff998c7fff33ff

def z99 : W := mkw 0x1213d4000111a800 0x0203fe000001fc00

def z100 : W := mkw 0x1affd5da83ffabb0 0x7fffffff83fffff8

def z101 : W := mkw 0x22f77e2578000000 0x72fffe007c000000

def z102 : W := mkw 0x08ec01ca02ac01a0 0x20b80180033801c0

def z103 : W := mkw 0x00e4001082e60210 0x7dfc007f83fe0238

def z104 : W := mkw 0x00c0000002800000 0x64c0000003c00000

def z105 : W := mkw 0x00ee61ea50000000 0x7affe1fffc000000

def z106 : W := mkw 0x85dbfbfdffdbf7ff 0xffffffffffffffff

def z107 : W := mkw 0x32ffd5ca1bb5a800 0x77ffff801ffffc00

def z108 : W := mkw 0x0000000000000000 0x0000000000000000

def z109 : W := mkw 0x22ff7fef780800a0 0x7fffffffff3803f8

def z110 : W := mkw 0x1213d4000111a800 0x77bbfe000339fc00

def z111 : W := mkw 0xb3ffffef7fbdb8ed 0xffffffffffffffff

def z112 : W := mkw 0x81082abdec4a56ff 0x880001fffc0003ff

def z113 : W := mkw 0x0400217054404346 0x880001f07c0003c7

def z114 : W := mkw 0x08c801da82ca03b0 0x6cc001ff83c003f8

def z115 : W := mkw 0x8119988c2d1930ed 0x31bb998c1f3831f8

def z116 : W := mkw 0x80000a05a0021419 0x11041e0f80063c38

def z117 : W := mkw 0x93ffdc8c2bbdb8a9 0x77fffe0c03fffc38

def z118 : W := mkw 0x221b7fef78000000 0x0a03fffffc000000

def z119 : W := mkw 0x22ff7fef78000000 0x7ffffffffcc7fc00

def z120 : W := mkw 0x93ffdc8c2fbdb8ed 0xffffff8c7fffffff

def z121 : W := mkw 0x04c2e17053c1c302 0x66c3e07003c1c000

def z122 : W := mkw 0x1afd15da82fe2bb0 0x7dfc1fff83fe3ff8

def z123 : W := mkw 0x0019188c28000000 0x7abb998c7c000000

def z124 : W := mkw 0x00c2400000000000 0x62c3e00000000000

def z125 : W := mkw 0x2224060300000000 0x0004060380000000

def z126 : W := mkw 0x00002a2560000000 0x5a447e7fe0000000

def z127 : W := mkw 0x00ec01ca00000000 0x78fc01ff80000000

def z128 : W := mkw 0xa33d9e8f2d1930ed 0xffbf9f8fff3933ff

def z129 : W := mkw 0x02e6440000000000 0x0044660000000000

def z130 : W := mkw 0x00c2c00003818000 0x2083800003000000

def z131 : W := mkw 0x08ec01da82ee03b0 0x117c007f80fe0038

def z132 : W := mkw 0x04c2e1605501c046 0xeac3e1f07c01c007

def z133 : W := mkw 0x00080088000800a0 0x20b80180033801c0

def z134 : W := mkw 0x14c2e17057f5eb46 0xefc3e1f07fffffc7

def z135 : W := mkw 0x00c26b6570000000 0x7ac7fffffc000000

def z136 : W := mkw 0x8111180428103009 0x0000180000003000

def z137 : W := mkw 0x00002231c0424612 0xce446673e0c7ce07

def z138 : W := mkw 0x92f7fe35e3f7fe1b 0xfffffe7fe3fffe3f

def z139 : W := mkw 0x26ffffff7fc1c346 0xfeffffffffc1c3c7

def z140 : W := mkw 0x80002a256000540b 0xda447e7fe001fc07

def z141 : W := mkw 0x1000000002a48800 0x0000000000c6cc00

def z142 : W := mkw 0x082c01da806e03b0 0x193c01ff803e03f8

def z143 : W := mkw 0x2213540018000000 0x000380001c000000

def z144 : W := mkw 0x0400801007c1c346 0x8400000003c1c3c7

def z145 : W := mkw 0x08c0015082ee03b0 0x6dc001f003fe03f8

def z146 : W := mkw 0x04c2617052c0c302 0x0040607000c0c000

def z147 : W := mkw 0x00e4000002a40000 0x75fc000003fe0000

def z148 : W := mkw 0x22ff7fef7aa40000 0x7ffffffffffe0000

def z149 : W := mkw 0x8402ea35f543d65f 0xdf47fe7ffcc7fe3f

def z150 : W := mkw 0x84002b75f442575f 0xdf447ffffcc7ffff

def z151 : W := mkw 0x04c0815007c1c346 0xecc001f003c1c3c7

def z152 : W := mkw 0x01008000051920e4 0x00000000033801c0

def z153 : W := mkw 0x85dbf9fc7fd9f3ef 0xfffbf9fc7ff9f3ff

def z154 : W := mkw 0x16f7f57053f5eb02 0x77fffe7003fffc00

def z155 : W := mkw 0x0000000000000000 0x4640600000c1c000

def z156 : W := mkw 0xa7ffffff7fd9f3ef 0xfffffffffff9f3ff

def z157 : W := mkw 0x0800000002ac01a0 0x00000000033801c0

def z158 : W := mkw 0x0011900001112000 0x77fffe0003fffc00

def z159 : W := mkw 0x1235140000342800 0x113c1e00003e3c00

def z160 : W := mkw 0x223d1e8f28000000 0x103c1e0f80000000

def z161 : W := mkw 0x22ff5fcf38000000 0x30bf9f8f9c000000

def z162 : W := mkw 0x22ff7ffff8424612 0x7afffffffcc6cc00

def z163 : W := mkw 0x0000800003818000 0x0400000003c1c000

def z164 : W := mkw 0x1202440000008800 0x000066000000cc00

def z165 : W := mkw 0x12d3d4000391a800 0x66c3fe0003c1fc00

def z166 : W := mkw 0x0000000004000044 0x880001807c0003c7

def z167 : W := mkw 0x0213540000000000 0x0203fe0000000000

def z168 : W := mkw 0x1efff5fad7ffebf6 0xffffffffffffffff

def z169 : W := mkw 0x1ae6455282e68b10 0x0044667380c6cc00

def z170 : W := mkw 0x00e4000002a40000 0x77fc7e0003fffc00

def z171 : W := mkw 0x04c26371d2c2c712 0x0044667380c6cc00

def z172 : W := mkw 0x04c2414012808100 0x0000000000000000

def z173 : W := mkw 0x04c2c15017c18344 0x6cc381f01fc003c0

def z174 : W := mkw 0x04cae1f857c9c3e6 0xfffbe1fc7ff9c3ff

def z175 : W := mkw 0x04c2e16057818144 0x6ac3e1f07f0001c0

def z176 : W := mkw 0x80e42a35e2e6561b 0xfffc7e7fe3fffe3f

def z177 : W := mkw 0x00c2c15003c18300 0x6ec3e1f003c1c3c0

def z178 : W := mkw 0x32f7fe257bb5a800 0x77fffe007ffffc00

def z179 : W := mkw 0x8111ba35ed53765f 0xdf47fe7ffcc7fe3f

def z180 : W := mkw 0x0000000000000000 0x0044660000c6cc00

def z181 : W := mkw 0x0011900001112000 0x77bb980003393000

def z182 : W := mkw 0xa3ff7fef781830a9 0x7bfffffffc383038

def z183 : W := mkw 0x88002a35e2ee57bb 0xdf447e7fe3ffffff

def z184 : W := mkw 0x04c2e170d7c3c356 0xffc7e1ffffc7c3ff

def z185 : W := mkw 0x800000108042561b 0x8500000000c7fe3f

def z186 : W := mkw 0x81191a8da81a34b9 0x113c1e0f803e3c38

def z187 : W := mkw 0x002c008a00000000 0x103c000f80000000

def z188 : W := mkw 0x1235140000342800 0x577c7e0000fffc00

def z189 : W := mkw 0x22f77f6778000000 0x0247fe73fc000000

def z190 : W := mkw 0x81082abdec4a56ff 0xdf447ffffcc7ffff

def z191 : W := mkw 0x0402e0205501c046 0x8203e0007c01c007

def z192 : W := mkw 0x00c2c00003818000 0x66c3e00003c1c000

def z193 : W := mkw 0x80002a256000540b 0xdf007e0c6001fe3f

def z194 : W := mkw 0x08fd91da83ff23b0 0x7fff99ff83ff33f8

def z195 : W := mkw 0x04dbf9fc7fc1c346 0xfefbf9fc7fc1c3c7

def z196 : W := mkw 0x04e6e17057e5c346 0xffffe1f07fffc3c7

def z197 : W := mkw 0x0402e03057c1c346 0x8603e0007fc1c3c7

def z198 : W := mkw 0x8108888c2d1930ed 0x8d00018c7f3933ff

def z199 : W := mkw 0x8119989cad5b76ff 0xffbb998c7fffffff

def z200 : W := mkw 0x80002030c042561b 0xcf40607060c7fe3f

def z201 : W := mkw 0xa2137e35f842561b 0xdf47fe7ffcc7fe3f

def z202 : W := mkw 0x83ffdc8c2d1930ed 0xffffff8c7f3933ff

def z203 : W := mkw 0x81119000051930ed 0xf7bb9800033933ff

def z204 : W := mkw 0x00c2617050404202 0xeec3e1f07cc1c207

def z205 : W := mkw 0xa33d1e8f281830a9 0x113c1e0f80383038

def z206 : W := mkw 0x2aee67fbd2ee03b0 0x7dfc67ff83fe03f8

def z207 : W := mkw 0x1800801083ffabb0 0x0500000003fffff8

def z208 : W := mkw 0x04c0217056c04346 0xecc001f07fc003c7

def z209 : W := mkw 0x12f7d40003b5a800 0x75ff800003fe0000

def z210 : W := mkw 0x200801ca18000000 0x000001801c000000

def z211 : W := mkw 0x04c2eb7577c1c346 0xfec7ffffffc1c3c7

def z212 : W := mkw 0x81008010855b76ff 0x8500000003ffffff

def z213 : W := mkw 0x84002b75f442575f 0x880001fffc0003ff

def z214 : W := mkw 0x10e4800003b5a800 0x75fc000003fffc00

def z215 : W := mkw 0x00c0217042c04302 0xeec061f063c1c3c7

def z216 : W := mkw 0x22ff7fef78000000 0x28bb81fffc000000

def z217 : W := mkw 0x92f7de05a3b7bc19 0x77fffe0f83fffc38

def z218 : W := mkw 0x8919989cafff33fd 0xffbb998c7fff33ff

def z219 : W := mkw 0x04c2e17057c1c346 0xffc7fff07fc7ffc7

def z220 : W := mkw 0x80c02b75e2c2571b 0xffc47fffe3c7ffff

def z221 : W := mkw 0x933d9c8c2d3d38ed 0xffbf9f8c7f3f3fff

def z222 : W := mkw 0x00c0015002c00300 0x6cc001f003c003c0

def z223 : W := mkw 0x80002a25e0021419 0x5b447e7fe0063c38

def z224 : W := mkw 0x01191088081820a0 0x0038000000380000

def z225 : W := mkw 0x16f7f57057f5eb46 0xeefbe1f07ff9c3c7

def z226 : W := mkw 0x8000080420001009 0x1100180c00003038

def z227 : W := mkw 0x810080000511304d 0x8000000000013007

def z228 : W := mkw 0x2000236350000000 0x0000007380000000

def z229 : W := mkw 0x08ec01da82ee03b0 0x084401ff80c603f8

def z230 : W := mkw 0x1aee45da82ee8bb0 0x7dfc67ff83fecff8

def z231 : W := mkw 0x8400aa35e7c3d75f 0xdf447e7fe3c7ffff

def z232 : W := mkw 0x08ec01da82ee03b0 0x28b801ff833803f8

def z233 : W := mkw 0x0c00801087efc3f6 0x8500000003ffc3ff

def z234 : W := mkw 0xa119bbef7d1930ed 0xffbb99ffff3933ff

def z235 : W := mkw 0x00c2e03043c1c202 0xeec3e07063c1c207

def z236 : W := mkw 0x0011100000102000 0x1138180000383000

def z237 : W := mkw 0x00c2617052c00300 0x6ec3e1f07fc003c0

def z238 : W := mkw 0x04c2e17057c1c346 0x8243e0707cc1c007

def z239 : W := mkw 0x97fffdfc7ffdfbef 0xfffffffc7fffffff

def z240 : W := mkw 0x9affffffe3ffffbb 0xffffffffe3ffffff

def z241 : W := mkw 0x00ec01ca00000000 0x20b8018000000000

def z242 : W := mkw 0x12f5140002b42800 0x75fc1e0003fe3c00

def z243 : W := mkw 0x0808008a800a00b0 0x0000000f80000038

def z244 : W := mkw 0x12f7540002b4a800 0x117c7e0000fefc00

def z245 : W := mkw 0x08ec01da82ee03b0 0x7ffc7fff83fffff8

def z246 : W := mkw 0x04c2e17057c1c346 0x20c3e1f01fc0c1c0

def z247 : W := mkw 0x00c2c00003818000 0x77c7fe0003c7fc00

def z248 : W := mkw 0x223d3eaf68000000 0x5a7c7e7fe0000000

def z249 : W := mkw 0x12f7d40007b5a844 0xffffff807fffffc7

def z250 : W := mkw 0x26ff7fff7ac0c302 0x7afffffffcc0c000

def z251 : W := mkw 0x04c2e0205781c046 0xe6c3e0007fc1c007

def z252 : W := mkw 0x8900801087ff33fd 0x8500000003ff33ff

def z253 : W := mkw 0x04c2e17057c1c346 0xa88381f07f0003c7

def z254 : W := mkw 0x16f7d41007f5eb46 0xf7fffe0003ffffc7

def z255 : W := mkw 0x0000000000000000 0x5d00000c00000238

def z256 : W := mkw 0x00002231c0424612 0x5d44667f80c6ce38

def z257 : W := mkw 0x22ff55ca18000000 0x20bb81801c000000

def z258 : W := mkw 0x8400801087c3d75f 0x8500000003c7ffff

def z259 : W := mkw 0x00e4000002a40000 0x20b8000003380000

def z260 : W := mkw 0x2aff7ffffae60310 0x7afffffffcc60000

def z261 : W := mkw 0x12e6c40003a58800 0x66c7e60003c7cc00

def z262 : W := mkw 0x8119baad6d1974ef 0xffbbff8c7f39ffff

def z263 : W := mkw 0x08000000802e00b0 0x01000000003e0038

def z264 : W := mkw 0x00e4015002e40300 0x7dfc01f003fe03c0

def z265 : W := mkw 0x00db79ec78000000 0x7afbf9fc7c000000

def z266 : W := mkw 0x8119989cad5b32fd 0xffff99ffffff33ff

def z267 : W := mkw 0x08e4015282e60310 0x5d44007f80c60238

def z268 : W := mkw 0x8108088c2c0810ed 0xfdb8018c7f3803ff

def z269 : W := mkw 0x8011980421113009 0xffbb980c6339323f

def z270 : W := mkw 0x20193bef78000000 0x7abb99fffc000000

def z271 : W := mkw 0x22ff7fef78000000 0x107c7e7f80000000

def z272 : W := mkw 0xa3ffddce3d1930ed 0xffbb998c7f3933ff

def z273 : W := mkw 0x04c2617052c0c302 0xce40607060c1c207

def z274 : W := mkw 0x08ec01da82ee03b0 0x25b8018003fe03f8

def z275 : W := mkw 0x02f7756050000000 0x7afffff07c000000

def z276 : W := mkw 0x8008088c200810a9 0xffb8198c633933ff

def z277 : W := mkw 0x05dbd1c81f99a1e4 0x20bb81801f3801c0

def z278 : W := mkw 0x00ec2bef60000000 0x7afc7fffe0000000

def z279 : W := mkw 0x84c2eb7577c1d74f 0xeec3fff07fc1ffc7

def z280 : W := mkw 0x04c2617052c0c302 0x6cc061f003c0c3c0

def z281 : W := mkw 0x933d1c8c283c38a9 0x113c1e0c003e3c38

def z282 : W := mkw 0x00c0015002c00300 0x0040007000c00000

def z283 : W := mkw 0x32ff7fef78342800 0x7bfffffffc3e3c00

def z284 : W := mkw 0x1213d4000111a800 0x0003800000000000

def z285 : W := mkw 0x0400801007c1c346 0xee8381807fc1c3c7

def z286 : W := mkw 0x882c2abfe06e56bb 0xdf7c7e7fe0fffe3f

def z287 : W := mkw 0x20ca6bef78000000 0x6ac3e1fffc000000

def z288 : W := mkw 0xa6ffffffffc3d75f 0xffffffffffc7ffff

def z289 : W := mkw 0x00c801d802c803a0 0x7df801fc03f803f8

def z290 : W := mkw 0x1a3d148a803e28b0 0x113c1e0f803e3c38

def z291 : W := mkw 0x100080000111a800 0x000000000001fc00

def z292 : W := mkw 0x84c26b75f2c2d71b 0xdf447e7fe0c7fe3f

def z293 : W := mkw 0x00080088000800a0 0x1138000c00380038

def z294 : W := mkw 0x3afffffffbffabb0 0x7ffffffffffffff8

def z295 : W := mkw 0x0011180428000000 0x020398007c000000

def z296 : W := mkw 0x0000001080420210 0x5d44007f80c60238

def z297 : W := mkw 0x00088088050900e4 0xffbb818c7f3903ff

def z298 : W := mkw 0x1613f4205511e846 0x8203fe007c01fc07

def z299 : W := mkw 0x0019188c280800a0 0x7fbb998c7f3803f8

def z300 : W := mkw 0x0000000080020010 0x1104000f80060038

def z301 : W := mkw 0x0000001080420210 0x0500000000c60238

def z302 : W := mkw 0xa2ff7fef78001009 0xfffffffffc01323f

def z303 : W := mkw 0x0000000000000000 0x6a8381807c000000

def z304 : W := mkw 0x00e4000002a40000 0x0044000000c60000

def z305 : W := mkw 0x0800001082ee03b0 0x5d44007f83fe03f8

def z306 : W := mkw 0x0cc2e170d7efc3f6 0xefc3e1f07fffc3ff

def z307 : W := mkw 0x00ec008802ac00a0 0x7dfc018c03fe03f8

def z308 : W := mkw 0x000801ca00000000 0x080001ff80000000

def z309 : W := mkw 0x1213d4000111a800 0x5747fe0000c7fc00

def z310 : W := mkw 0x85cae9fc7fc9d3ef 0xeec3e1fc7fc1c3ff

def z311 : W := mkw 0x22ff7fff78404202 0xfefffffffcc1c207

def z312 : W := mkw 0x00c2c00007818044 0xeec3e1807fc1c3c7

def z313 : W := mkw 0x0ce66172d2e6c312 0x0044607380c6c000

def z314 : W := mkw 0x0000001080420210 0x0800007f80000238

def z315 : W := mkw 0x80000a15a042561b 0x95041e0f80c7fe3f

def z316 : W := mkw 0x89ec09deaeee13fd 0xfdfc01fffffe03ff

def z317 : W := mkw 0x80000a0520001409 0x00001e0000003c00

def z318 : W := mkw 0x80000a05a0021419 0x0000000f80000038

def z319 : W := mkw 0x16d3f57057d1eb46 0xeec3fff07fc1ffc7

def z320 : W := mkw 0x22ff55ca18000000 0x78ff81ff9c000000

def z321 : W := mkw 0x18ec81da83ffabb0 0x7dfc01ff83fffff8

def z322 : W := mkw 0x0000800001010000 0x6683800003010000

def z323 : W := mkw 0x893d188ea83e30b9 0x113c180f803e3038

def z324 : W := mkw 0x1211140000102800 0x00001e0000003c00

def z325 : W := mkw 0x223d1e8f28000000 0x7abf9f8ffc000000

def z326 : W := mkw 0x08ec01ca802e00b0 0x79fc01ff803e0038

def z327 : W := mkw 0x16e6657052e4cb02 0x0044667000c6cc00

def z328 : W := mkw 0xa2ff7fef7800540b 0xfafffffffc01fc07

def z329 : W := mkw 0x8000080420001009 0x8200180060013007

def z330 : W := mkw 0x80002a25e002541b 0x93047e0fe007fc3f

def z331 : W := mkw 0x16e6e57057e5cb46 0xeec7e7f07fc7cfc7

def z332 : W := mkw 0x1235940003b5a800 0x153c1e0003fffc00

def z333 : W := mkw 0x26e6677352c0c302 0x0044667380c0c000

def z334 : W := mkw 0x800000000000540b 0x800000000001fc07

def z335 : W := mkw 0x08ec01da82ee03b0 0x20fc01f383fe01c0

def z336 : W := mkw 0x8119988c291930a9 0x77bb980c03393038

def z337 : W := mkw 0x93f7dc042fb5b84d 0xf7fffe007ffffc07

def z338 : W := mkw 0x8119188c2c1830ed 0x9938198c7c3833ff

def z339 : W := mkw 0x02f7d40003818000 0x76fffe0003c1c000

def z340 : W := mkw 0x89fd19deaafe33b9 0x7dfc19ff83fe33f8

def z341 : W := mkw 0x89fdbbffefff77ff 0xffffffffffffffff

def z342 : W := mkw 0x011190000d112044 0x000380001c000000

def z343 : W := mkw 0x00c2e16053818000 0x6ec3e1f07fc1c000

def z344 : W := mkw 0x12e66631c2e6ce12 0x0044667380c6cc00

def z345 : W := mkw 0x8119baad6d1930ed 0xffffffffff3933ff

def z346 : W := mkw 0x2ae66773d2e60310 0x0044667380c60000

def z347 : W := mkw 0x04c2617054404346 0xeac3e1f07c0003c7

def z348 : W := mkw 0x02f7540000000000 0x77fffe0000c7fc00

def z349 : W := mkw 0x80000a05a0021419 0x57447e0f80c7fc38

def z350 : W := mkw 0x0ceee1fa57edc3e6 0xeefbe1f07ff9c3c7

def z351 : W := mkw 0x9213fe256111fc0b 0x8203fe006001fc07

def z352 : W := mkw 0x8519b9fc7d5973ef 0xffbb99fc7f3933ff

def z353 : W := mkw 0x22ff75ea58000000 0x6afbe1f07c000000

def z354 : W := mkw 0x2aff55da9aee03b0 0x7dff81ff9ffe03f8

def z355 : W := mkw 0x28082bfff84a03b0 0x080001fffc0003f8

def z356 : W := mkw 0x85d3f9747fd1f34f 0xeec3f9f07fc1f3c7

def z357 : W := mkw 0x0000001080424612 0x0000000000c6cc00

def z358 : W := mkw 0x2613fe257d01c046 0x8203fe007c01c007

def z359 : W := mkw 0x89ec81da87ff33fd 0xfdfc01ff83ff33ff

def z360 : W := mkw 0x85dbd9cc3f99b1ed 0xffbb998c7f3933ff

def z361 : W := mkw 0x323d1e8f28342800 0x113c1e0f803e3c00

def z362 : W := mkw 0x80002a35e042561b 0x99041e7fe0063e3f

def z363 : W := mkw 0x931bdc8c2d19b8ed 0xffbbff8c7f39ffff

def z364 : W := mkw 0x16f7d54017b5a944 0x77ffff801ffffdc0

def z365 : W := mkw 0x0000020180020410 0x0004060380060c00

def z366 : W := mkw 0x24caebff7fc1c346 0xeec3e1ffffc1c3c7

def z367 : W := mkw 0x9100800007bdb8ed 0x8500000003ffffff

def z368 : W := mkw 0x92e66e35e2e6de1b 0xdf447e7fe0c7fe3f

def z369 : W := mkw 0x0c0821fad44a43f6 0x880001fffc0003ff

def z370 : W := mkw 0x16f7d54017b5a944 0x20bb81801f3801c0

def z371 : W := mkw 0x8011ba35e153761b 0xfffffe7fe3fffe3f

def z372 : W := mkw 0xa23d3ebfe842561b 0xdf7c7e7fe0c7fe3f

def z373 : W := mkw 0x0402e0205501c046 0xee83e1807f01c3c7

def z374 : W := mkw 0x8111ba256d11744f 0x8203fe007c01fc07

def z375 : W := mkw 0x1235940001352800 0x77bf9e00033f3c00

def z376 : W := mkw 0x080801da804a03b0 0x5d4401ff80c603f8

def z377 : W := mkw 0x08e4015282e60310 0x75fc007383fe0000

def z378 : W := mkw 0x0cee61fad2eec3b2 0x7dfc61ff83fec3f8

def z379 : W := mkw 0x81000000040810ed 0x80000000000003ff

def z380 : W := mkw 0x93fffebdeffffeff 0xffffffffffffffff

def z381 : W := mkw 0x8ceeebfff7efd7ff 0xffffffffffffffff

def z382 : W := mkw 0x80000a15a0421619 0x5d441e7f80c63e38

def z383 : W := mkw 0x851bf8ac7d19f0ef 0xffbbf98c7f39f3ff

def z384 : W := mkw 0x1000800003b5a800 0x0000000003380000

def z385 : W := mkw 0x04c2c14017818144 0x66c3e1801fc1c1c0

def z386 : W := mkw 0x26ff7fff7c404346 0xfafffffffc0003c7

def z387 : W := mkw 0x12ffd5ca03b5a800 0x7fffffff83fffc00

def z388 : W := mkw 0x12f7d40003b5a800 0x22bbfe000339fc00

def z389 : W := mkw 0x81008804251930ed 0xdf00180c633933ff

def z390 : W := mkw 0xa1082bef7c0810ed 0x880001fffc0003ff

def z391 : W := mkw 0x09fd91da8fff23f4 0x7dff81ff9ffe03f8

def z392 : W := mkw 0x00002030c0424212 0xdf44607fe0c7c23f

def z393 : W := mkw 0x80000814a0421219 0xdf44187fe0c7323f

def z394 : W := mkw 0x22ee67eb50000000 0x78fc67ff80000000

def z395 : W := mkw 0x00002231c0424612 0x0000007380000000

def z396 : W := mkw 0x04c2617056c0c346 0x884061f07cc0c3c7

def z397 : W := mkw 0x800000108042561b 0xdd44007f80c7fe3f

def z398 : W := mkw 0x0000222140004402 0x000066000000cc00

def z399 : W := mkw 0x0000080420000000 0x5a00180c60000000

def z400 : W := mkw 0x08ec21fac2ee43b2 0xfffc61ffe3ffc3ff

def z401 : W := mkw 0xa3ffffef7d11304d 0xfafffffffc013007

def z402 : W := mkw 0x1000800003b5a800 0x57447e0003fffc00

def z403 : W := mkw 0x0400217050404302 0x0000007000000000

def z404 : W := mkw 0x08ec01da02ec03a0 0x6cf801f003f803c0

def z405 : W := mkw 0x8500801007d9f3ef 0x8500000003f9f3ff

def z406 : W := mkw 0x80002a35e042561b 0x8d00007fe0c7fe3f

def z407 : W := mkw 0x93f7d40007bdb8ed 0xf7fffe0003ffffff

def z408 : W := mkw 0x22ee6fef78000000 0x084467fffc000000

def z409 : W := mkw 0x81000000001830a9 0x0100000000383038

def z410 : W := mkw 0x0cec81da87efc3f6 0xfdfc01ff83ffc3ff

def z411 : W := mkw 0x92351e05a0363c19 0x113c1e0f803e3c38

def z412 : W := mkw 0x08ec01ca02ac01a0 0x75fc018003fe01c0

def z413 : W := mkw 0x81d999dc2fd933ed 0xfffb99fc7ff933ff

def z414 : W := mkw 0x2a3d1e8fa82e00b0 0x113c1e0f803e0038

def z415 : W := mkw 0x32ffffef7bb5a800 0x7affffffff380000

def z416 : W := mkw 0x85c2e17057d9f3ef 0xefc3e1f07ff9f3ff

def z417 : W := mkw 0x1224040000240800 0x0004060000060c00

def z418 : W := mkw 0x12f7d41083f7aa10 0x7ffffe7f83fffe38

def z419 : W := mkw 0x082c009a82ee03b0 0x153c000f83fe03f8

def z420 : W := mkw 0x0000001080420210 0x5f447e7f80c7fe38

def z421 : W := mkw 0x00002a2560000000 0x0800007fe0000000

def z422 : W := mkw 0xa3ff7fef7c0810ed 0xfafffffffc0003ff

def z423 : W := mkw 0x08ee61fad2ee03b0 0x7fffe1fffffe03f8

def z424 : W := mkw 0xaaff7ffffaee57bb 0xffffffffffffffff

def z425 : W := mkw 0x0000800005010044 0x820380007c010007

def z426 : W := mkw 0x12f7d40003b5a800 0x25bb800003fffc00

def z427 : W := mkw 0x893d988ead3f30fd 0xffbf998fff3f33ff

def z428 : W := mkw 0x26ffd5ca1f818144 0x20bb81801f0001c0

def z429 : W := mkw 0x080801da804a03b0 0x7db801ff833803f8

def z430 : W := mkw 0x8119b8bc6d5972ef 0xfffbf9fc7ff9f3ff

def z431 : W := mkw 0x22ff7fef78000000 0x22bbff807c000000

def z432 : W := mkw 0x9000aa35e3f7fe1b 0xdf447e7fe3fffe3f

def z433 : W := mkw 0x12f7540000342800 0x73fffe00003e3c00

def z434 : W := mkw 0x0ceec1da97ef83f4 0x7dff81ff9ffe03f8

def z435 : W := mkw 0x0000800005010044 0x208381801f0001c0

def z436 : W := mkw 0x12f7f56053b5a800 0x7ffffff07ffffc00

def z437 : W := mkw 0x22ff77eb58000000 0x20ffe7f39c000000

def z438 : W := mkw 0x0400001002c0c302 0x0000000000c0c000

def z439 : W := mkw 0x00c2616050000000 0x0040607000000000

def z440 : W := mkw 0x81193abde85a76bb 0xdf7c7e7fe0fffe3f

def z441 : W := mkw 0x08000010804a03b0 0x00000000000003f8

def z442 : W := mkw 0x88082bffe04a57bb 0xdf447fffe0c7ffff

def z443 : W := mkw 0x1affd5ca03bda9a0 0x77ffff8003fffdc0

def z444 : W := mkw 0x81dbd88c2f99b0ed 0xfffbf98c7ff9f3ff

def z445 : W := mkw 0x0019988c29112000 0x7fbb998c7f393000

def z446 : W := mkw 0x8dfff9fefffff3ff 0xfffff9fffffff3ff

def z447 : W := mkw 0x04d3f17057d1e346 0xfffbf9f07ff9f3c7

def z448 : W := mkw 0x0000015000400300 0x080001f0000003c0

def z449 : W := mkw 0x08ec81da87ef03f4 0xffff81ffffff03ff

def z450 : W := mkw 0x00f5900003b52000 0x77ff980003ff3000

def z451 : W := mkw 0x22e66f6770000000 0x5a447e7fe0000000

def z452 : W := mkw 0x080801da82ee03b0 0x0d0001ff83fe03f8

def z453 : W := mkw 0x0000000000000000 0xce00000060010207

def z454 : W := mkw 0x88ec0bdfa2ee17b9 0x7dfc1fff83fe3ff8

def z455 : W := mkw 0x2aff55ca1aac01a0 0x20bb81801f3801c0

def z456 : W := mkw 0x80002a35e042561b 0x8844667fe0c6ce3f

def z457 : W := mkw 0x8119188c281830a9 0x7db8198c033833f8

def z458 : W := mkw 0x26d3ff757fc1c346 0xeec3fff07fc1c3c7

def z459 : W := mkw 0x2202662150000000 0x0000660000000000

def z460 : W := mkw 0x80002a35e042561b 0x11447e7f80c6fc38

def z461 : W := mkw 0x9119988c2fbdb8ed 0xffbb998c7fffffff

def z462 : W := mkw 0x80002231c042561b 0x8544667380c7fe3f

def z463 : W := mkw 0x0008088c28000000 0x0800018c7c000000

def z464 : W := mkw 0x23ffd5ca1d1920e4 0x20bb81801f3801c0

def z465 : W := mkw 0x0000000000000000 0x6c800180030003c0

def z466 : W := mkw 0x81dbf9ec7d1930ed 0xfffbf9fc7f3933ff

def z467 : W := mkw 0x00000000000800a0 0x05000000033803f8

def z468 : W := mkw 0x221b7ead78000000 0x7abbff8c7c000000

def z469 : W := mkw 0x12f7f631c3f7ee12 0x77fffe7383fffc00

def z470 : W := mkw 0x223f7eaf78000000 0x123ffe0ffc000000

def z471 : W := mkw 0x040080000501c046 0x800000000001c007

def z472 : W := mkw 0x811198042d11304d 0xee8399807f0133c7

def z473 : W := mkw 0x00000a0520000000 0x10041e0f80000000

def z474 : W := mkw 0x1af7d41083ffabb0 0x77fffe0003fffff8

def z475 : W := mkw 0x22ff55ca18000000 0x72ffff801c000000

def z476 : W := mkw 0x00c0015082c20310 0x7dc401ff83c603f8

def z477 : W := mkw 0x88ec09dea2ee13b9 0xfffc19ffe3ff33ff

def z478 : W := mkw 0x00c2400002808000 0x0040600000c0c000

def z479 : W := mkw 0x8402ea257501d44f 0x8203fe007c01fc07

def z480 : W := mkw 0x8119babded5b76ff 0xffbb99ffff3933ff

def z481 : W := mkw 0x05dbf1f85fd9e3e6 0xeefbe1f07ff9c3c7

def z482 : W := mkw 0x81088088051930ed 0xfdb8018c033933ff

def z483 : W := mkw 0x00e6c00003a58000 0x77ffe00003ffc000

def z484 : W := mkw 0x0000000002a40000 0x0500000003fe0000

def z485 : W := mkw 0x00080088000800a0 0x0800018c000003f8

def z486 : W := mkw 0x22f7776350000000 0x72fffe7380000000

def z487 : W := mkw 0x82f77e35e042561b 0xfffffe7fe0c7fe3f

def z488 : W := mkw 0xb2fffffffbf7fe1b 0xfffffffffffffe3f

def z489 : W := mkw 0x10c2c00003b5a800 0x67c3e00003fffc00

def z490 : W := mkw 0x800088042501104d 0xff83998c7f0133ff

def z491 : W := mkw 0x26ffffef7d01c046 0xfafffffffc01c007

def z492 : W := mkw 0x22d37f6578000000 0x6ac3fff07c000000

def z493 : W := mkw 0x8519989c2fd9f3ef 0xffbb998c7ff9f3ff

def z494 : W := mkw 0x850829fc7c4853ef 0x880001fc7c0003ff

def z495 : W := mkw 0x08ec01da804a03b0 0x78fc01ff800003f8

def z496 : W := mkw 0x0019108808000000 0x20bb81801c000000

def z497 : W := mkw 0x811198042d11304d 0xf7bb98007f393007

def z498 : W := mkw 0x88e42b77e2e6571b 0xdf447e7fe0c7fe3f

def z499 : W := mkw 0x0000000000000000 0x5700180000013000

def z500 : W := mkw 0x00002231c0424612 0x57447e7380c7fc00

def z501 : W := mkw 0x08ec23fbc2ee47b2 0x7dfc67ff83fecff8

def z502 : W := mkw 0x0000203040404202 0x8800007060000207

def z503 : W := mkw 0x04c2e1605781c146 0xa283e1807f01c1c7

def z504 : W := mkw 0x8108088c280810a9 0x0000000c00000038

def z505 : W := mkw 0x00002a35e0420210 0x5f447e7fe0c60238

def z506 : W := mkw 0x84c2e97477c1d34f 0xffc3f9fc7fc1f3ff

def z507 : W := mkw 0x082c008a002c00a0 0x0038000000380000

def z508 : W := mkw 0x2afd1fdfaaee03b0 0x7dfc1fff83fe03f8

def z509 : W := mkw 0x011990880d1920e4 0x7dbb818c1f3803f8

def z510 : W := mkw 0x80002a35e042561b 0xdf00187fe001323f

def z511 : W := mkw 0x800028346040520b 0xdf40787c60c1f23f

def z512 : W := mkw 0x1237d4000135a800 0x133ffe00003ffc00

def z513 : W := mkw 0x12f7d40003b5a800 0x66fbe00003f9c000

def z514 : W := mkw 0x223d3fef78000000 0x183c1ffffc000000

def z515 : W := mkw 0x0000000000000000 0x11041e0000063c00

def z516 : W := mkw 0x8119988c2d1930ed 0xffffff8c7fffffff

def z517 : W := mkw 0x0400202054004046 0x800000007c000007

def z518 : W := mkw 0xa2137e257800540b 0x8203fe007c01fc07

def z519 : W := mkw 0x0000202040004002 0x820060006001c007

def z520 : W := mkw 0x0000001000404202 0x8400000000c1c207

def z521 : W := mkw 0x1affd5da83ffabb0 0x7dff81ff83fe03f8

def z522 : W := mkw 0x32e6676352a48800 0x0044667380c6cc00

def z523 : W := mkw 0x12f7d40003b5a800 0x20ffe60003fecc00

def z524 : W := mkw 0x92353e35e0767e1b 0xdf7c7e7fe0fffe3f

def z525 : W := mkw 0x223d148a08000000 0x0038000000000000

def z526 : W := mkw 0x8119188c281830a9 0xdf38180c6039323f

def z527 : W := mkw 0x84c2e170d7c3d75f 0xefc3e1f07fc7ffff

def z528 : W := mkw 0x08fd19deaaee03b0 0x7fff99fffffe03f8

def z529 : W := mkw 0x80002a2560001009 0xdf447e7fe001323f

def z530 : W := mkw 0x04c2c14017818144 0xee8381807f0103c7

def z531 : W := mkw 0x08e4015282e60310 0x6cc401f383c603c0

def z532 : W := mkw 0x22137e2578000000 0x5a47fe7ffc000000

def z533 : W := mkw 0x13ffd4880fbda8e4 0x20bb81801f3801c0

def z534 : W := mkw 0x00ec01da02c00300 0x7cfc01ff83c003c0

def z535 : W := mkw 0x0400001004404346 0x80000000000003c7

def z536 : W := mkw 0x32f7f76353b5a800 0x77fffe7383fffc00

def z537 : W := mkw 0x09fd91ca0fbd21e4 0x20bb81801f3801c0

def z538 : W := mkw 0x8513f8247d11f04f 0x8203f8007c01f007

def z539 : W := mkw 0x22ff7ffff8420210 0x7ffffffffcc60238

def z540 : W := mkw 0x80082abde04a56bb 0xfffc7fffe3ffffff

def z541 : W := mkw 0x0000000000000000 0x02007e000001fc00

def z542 : W := mkw 0x12f7d40003b5a800 0x77bb980003393000

def z543 : W := mkw 0x8119988c2d1930ed 0x9538180c033933ff

def z544 : W := mkw 0x12f7d40003b5a800 0x0247fe0000c7fc00

def z545 : W := mkw 0x22e6454210000000 0x0000000000000000

def z546 : W := mkw 0x80c26b75f042561b 0xffc7fffffcc7fe3f

def z547 : W := mkw 0x00002a3560404202 0xde447e7fe0c1c207

def z548 : W := mkw 0x12f7d40003b5a800 0x31bf9e00033e3c00

def z549 : W := mkw 0x00e4000000000000 0x70fc000000000000

def z550 : W := mkw 0x89fd99ce2fbd31ed 0xffbb998c7f3933ff

def z551 : W := mkw 0x3213fe257911a800 0x0203fe007c01fc00

def z552 : W := mkw 0x80002a35e042561b 0xda447e7fe000023f

def z553 : W := mkw 0x00002a35e0424612 0x5a447e7fe0c6cc00

def z554 : W := mkw 0x8000000080021419 0x0100000000063c38

def z555 : W := mkw 0x0000000000000000 0x75b8000003380000

def z556 : W := mkw 0x04c2e17057c1c346 0x8440607003c1c3c7

def z557 : W := mkw 0x08e4015282ee03b0 0x0544007383fe03f8

def z558 : W := mkw 0x12f7d55003f5ab00 0x7ffffff003ffffc0

def z559 : W := mkw 0x08ec008a82ae00b0 0x75fc000f83fe0038

def z560 : W := mkw 0x0019988c2d010044 0xfebb998c7f0103c7

def z561 : W := mkw 0x8119988c2d11304d 0xfabb998c7c013007

def z562 : W := mkw 0x0ceec1ca17ad81e4 0x20bb81801f3801c0

def z563 : W := mkw 0x8119988c2d1930ed 0xa2bb99807f3931c7

def z564 : W := mkw 0x12e6440002a48800 0x0000000000000000

def z565 : W := mkw 0x2aff7feff82e00b0 0x7bfffffffc3e0038

def z566 : W := mkw 0x16f7f42057b5e846 0xf7fffe007ffffc07

def z567 : W := mkw 0x00c2414010000000 0x208381801c000000

def z568 : W := mkw 0x0011100000000000 0x72bb980000000000

def z569 : W := mkw 0x010800880c0800e4 0x000001801c0001c0

def z570 : W := mkw 0x0000216050000000 0x080001f07c000000

def z571 : W := mkw 0x0235140000000000 0x103c1e0000000000

def z572 : W := mkw 0x22e66773d0424612 0x0044667380c6cc00

def z573 : W := mkw 0x80002a356040560b 0xce407e7060c1fe07

def z574 : W := mkw 0x80002a35e042561b 0xce40607fe0c1c23f

def z575 : W := mkw 0x8108888c2d0910ed 0xee83818c7f0103ff

def z576 : W := mkw 0x082c008a802e00b0 0x7dbc018f833e03f8

def z577 : W := mkw 0x9bffdddeafffbbfd 0xffffffffffffffff

def z578 : W := mkw 0x1213d40003b5a800 0x0703fe0003fffc00

def z579 : W := mkw 0x12f7540002a48800 0x72fffe0000c6cc00

def z580 : W := mkw 0x93ffdc8c2fbdb8ed 0xffbb998c7f3933ff

def z581 : W := mkw 0x88ec2bffe2ee57bb 0xfdfc01ffe3fe03ff

def z582 : W := mkw 0x00c0014002800100 0x20800180030001c0

def z583 : W := mkw 0x12e6440002a48800 0x57447e0000c7fc00

def z584 : W := mkw 0x80c2ea35e3c3d61b 0xffc7fe7fe3c7fe3f

def z585 : W := mkw 0x0000000000000000 0x5544000000c60000

def z586 : W := mkw 0x0000800001112000 0x0500000003393000

def z587 : W := mkw 0x81fd99ce2d1930ed 0xffff99ffff3933ff

def z588 : W := mkw 0x96f7ff75f7f7ff5f 0xffffffffffffffff

def z589 : W := mkw 0x08e4014202a40100 0x0000000000000000

def z590 : W := mkw 0x12f7f43043f5ea02 0xfffffe7063fffe07

def z591 : W := mkw 0x0800001082e60310 0x0000000000c60000

def z592 : W := mkw 0x80002a256000540b 0x8000000060000007

def z593 : W := mkw 0x0000001000400200 0x4c40007000c00200

def z594 : W := mkw 0x0000202040000000 0x4a40607060000000

def z595 : W := mkw 0x20ec2bef78000000 0x78fc01fffc000000

def z596 : W := mkw 0x0000000000000000 0x5844007f80000000

def z597 : W := mkw 0x92f7fe2563b5fc0b 0xf7fffe0063fffc07

def z598 : W := mkw 0x02ff5c8c28000000 0x7affff8c7c000000

def z599 : W := mkw 0x32ffde8f2bb5a800 0x77fffe0f83fffc00

def z600 : W := mkw 0x00d3d0000391a000 0x77fbf80003f9f000

def z601 : W := mkw 0x28ec2bfffaee03b0 0x7dfc01fffffe03f8

def z602 : W := mkw 0x0011900001112000 0x0203980000013000

def z603 : W := mkw 0x80ec2bffe042561b 0xfffc7fffe0c7fe3f

def z604 : W := mkw 0x1000000000342800 0x01000000003e3c00

def z605 : W := mkw 0x00199088011920a0 0x7fbb998c033933f8

def z606 : W := mkw 0x02ff55ca00000000 0x7affffff80000000

def z607 : W := mkw 0x2aff7ffff84a03b0 0x7afffffffc0003f8

def z608 : W := mkw 0x8019188c28001009 0xffbb998c7c01323f

def z609 : W := mkw 0x0400014014000144 0x000001801c0001c0

def z610 : W := mkw 0x082c009a806e02b0 0x5d7c007f80fe0238

def z611 : W := mkw 0x00002a2560000000 0x02007e0060000000

def z612 : W := mkw 0x20080a8f28000000 0x0000000f80000000

def z613 : W := mkw 0x0119988c2d1920e4 0x7abb998c7f3801c0

def z614 : W := mkw 0x02f7540002a40000 0x77fffe0003fe0000

def z615 : W := mkw 0xa31bfead7d1930ed 0xffbbff8c7f3933ff

def z616 : W := mkw 0x882c0a8fa02e14b9 0x113c1e0f803e3c38

def z617 : W := mkw 0x08ec01ca02ac01a0 0x7db8018c033803f8

def z618 : W := mkw 0x80002a256000540b 0xd7447e0060c7fc07

def z619 : W := mkw 0x8800001082ee57bb 0x8500000003ffffff

def z620 : W := mkw 0x0808009882ee03b0 0x7db8018c03fe03f8

def z621 : W := mkw 0x8100aa35e55b76ff 0xdf447e7fe3ffffff

def z622 : W := mkw 0x22ffffef7b818000 0x7effffffffc1c000

def z623 : W := mkw 0x1400801007f5eb46 0x8500000003ffffc7

def z624 : W := mkw 0x0000000000000000 0x0500000000c7fc00

def z625 : W := mkw 0x12f7d40003b5a800 0x72fffe0003380000

def z626 : W := mkw 0x1235140000342800 0x0038000000380000

def z627 : W := mkw 0x04eee1fa57c1c346 0xfeffe1ffffc1c3c7

def z628 : W := mkw 0x0402c00015018044 0x000380001c000000

def z629 : W := mkw 0x12ffd48803bda8a0 0x7fffff8c03fffff8

def z630 : W := mkw 0x0002c00001018000 0x0203e0000001c000

def z631 : W := mkw 0x0000001080420210 0x0044007380c60000

def z632 : W := mkw 0x8119988c2d1930ed 0x8a03998c7c0133ff

def z633 : W := mkw 0x810008042c00104d 0x800000007c000007

def z634 : W := mkw 0x81008000051930ed 0xef8381807f3933ff

def z635 : W := mkw 0x811990880d1930ed 0xa5bb81801f3933ff

def z636 : W := mkw 0x0400800007818144 0x00000000030001c0

def z637 : W := mkw 0x1af7d55283f7ab10 0x77fffe7383fffc00

def z638 : W := mkw 0x08ec01da82e60310 0x78fc01ff80c60000

def z639 : W := mkw 0x92f7dc0423b5b809 0xfffffe0c63fffe3f

def z640 : W := mkw 0x00c0014000000000 0x68c001f000000000

def z641 : W := mkw 0x22111e0528000000 0x00001e0000000000

def z642 : W := mkw 0x9213fe35e153fe1b 0xdf47fe7fe0c7fe3f

def z643 : W := mkw 0x0000000000000000 0x52447e0000000000

def z644 : W := mkw 0x84c2eb75f7c3d75f 0xeec3e1ffffc1c3ff

def z645 : W := mkw 0x890809deac4a13fd 0x880001fffc0003ff

def z646 : W := mkw 0xa0082bfff842561b 0xdf447ffffcc7fe3f

def z647 : W := mkw 0x12ffdc8c2bb5a800 0x7fffff8c7ffffc00

def z648 : W := mkw 0x80002a35e042561b 0xdd44007fe0c6023f

def z649 : W := mkw 0xa2e66f77f042561b 0xdf447e7fe0c7fe3f

def z650 : W := mkw 0x36ffffff7ff5eb46 0xffffffffffffffc7

def z651 : W := mkw 0x0800015280420310 0x0000007380000000

def z652 : W := mkw 0x8119988c2d1930ed 0x933b980c7c39303f

def z653 : W := mkw 0x0000203040404202 0x0040607000c0c000

def z654 : W := mkw 0x20002a2578000000 0x000000007c000000

def z655 : W := mkw 0x00002a2560000000 0x5f447e7fe0c7fc00

def z656 : W := mkw 0x12f7fe2563b5a800 0x7ffffe7fe3fffc00

def z657 : W := mkw 0xa3fffffffd5b76ff 0xffffffffffffffff

def z658 : W := mkw 0x32ffffef7911a800 0x7afffffffc01fc00

def z659 : W := mkw 0x08eec1da83ef83b0 0x7fffe1ff83ffc3f8

def z660 : W := mkw 0x8000080420001009 0x8800000c6000023f

def z661 : W := mkw 0x9313dc042d11b84d 0x8203fe007c01fc07

def z662 : W := mkw 0x0000222140000000 0x0044667380000000

def z663 : W := mkw 0x08ec01ca02ac01a0 0x78fc01ff833801c0

def z664 : W := mkw 0x12e6c40003b5a800 0x0544660003fffc00

def z665 : W := mkw 0x011990880d1920e4 0xeebb81807f3903c7

def z666 : W := mkw 0x0ccae1fad7cbc3f6 0xeec3e1ffffc1c3ff

def z667 : W := mkw 0x891999dead5b33fd 0xffbb99ffff3933ff

def z668 : W := mkw 0x8000000000001009 0x850000000001323f

def z669 : W := mkw 0x80000814a042561b 0xdf00180c60c7fe3f

def z670 : W := mkw 0x26fff5fa5fc1c346 0xeefbe1f07fc1c3c7

def z671 : W := mkw 0x02f7540000000000 0x20bb800000000000

def z672 : W := mkw 0x0011900001112000 0x20bb800003380000

def z673 : W := mkw 0x22ff7fff7ac00300 0x7effffffffc003c0

def z674 : W := mkw 0x0002602050000000 0x0203e0007c000000

def z675 : W := mkw 0xabffffffffff33fd 0xffffffffffff33ff

def z676 : W := mkw 0x88ec01da82ee57bb 0xfdfc01ff83ffffff

def z677 : W := mkw 0x9000801083f7fe1b 0x8500000003fffe3f

def z678 : W := mkw 0x0011900005112044 0xffbb99807f3933c7

def z679 : W := mkw 0x080801ca000801a0 0x00000180000001c0

def z680 : W := mkw 0x13ffd4880fbda8e4 0x77ffff801ffffdc0

def z681 : W := mkw 0x0000001002c00300 0x0400000003c003c0

def z682 : W := mkw 0x80000a05a0021419 0xdf041e0fe0073e3f

def z683 : W := mkw 0x22ff5e8f28000000 0x72fffe0f80000000

def z684 : W := mkw 0x26ffffef7f818144 0x7affffffff0001c0

def z685 : W := mkw 0x80002a35e042561b 0x82447e73e0c7fc07

def z686 : W := mkw 0x0400217054404346 0xce4061f07cc1c3c7

def z687 : W := mkw 0x8000080420001009 0xdf447e0c60c7fe3f

def z688 : W := mkw 0xa23d1e8fa8021419 0x113c1e0f80063c38

def z689 : W := mkw 0x0aff55da82ee03b0 0x7fffffff83fe03f8

def z690 : W := mkw 0x04c2c15017c1c346 0xa48381801fc1c3c7

def z691 : W := mkw 0x22ff5dce38000000 0x7abb998c7c000000

def z692 : W := mkw 0x1affd5ca03bda9a0 0x20bb8180033801c0

def z693 : W := mkw 0x08e42373c2e64712 0x0044667380c6cc00

def z694 : W := mkw 0x0400a17057c1c346 0x8c0001f07fc1c3c7

def z695 : W := mkw 0xa0082bfff842561b 0x880001fffc00023f

def z696 : W := mkw 0x80193abde842561b 0xfffffffffcc7fe3f

def z697 : W := mkw 0x2effffffffefc3f6 0xffffffffffffc3ff

def z698 : W := mkw 0x12f7d4000111a800 0x72fffe000001fc00

def z699 : W := mkw 0x8119188c2c0810ed 0xfabb998c7c0003ff

def z700 : W := mkw 0xa2ff7feff8021419 0x7bfffffffc063c38

def z701 : W := mkw 0x800000108042561b 0x800000000000023f

def z702 : W := mkw 0x0824000280260010 0x0004000380060000

def z703 : W := mkw 0x811198042d11304d 0xdf03980c7c01323f

def z704 : W := mkw 0x0024000000240000 0x113c0000003e0000

def z705 : W := mkw 0x811198042d1930ed 0x870398007f3933ff

def z706 : W := mkw 0x011990880d1920e4 0x77bb99801f3931c0

def z707 : W := mkw 0x04c2e170d7c3c356 0xeec7e1f3ffc7c3c7

def z708 : W := mkw 0x0019988c2d0900e4 0xffbb998c7f3903ff

def z709 : W := mkw 0x1635357054746b46 0x993c1ff07c3e3fc7

def z710 : W := mkw 0x9119188c283c38a9 0x1138180c003e3c38

def z711 : W := mkw 0x22ff7fef78102000 0x7bfffffffc383000

def z712 : W := mkw 0x8119188c281830a9 0x0000180c00003038

def z713 : W := mkw 0x22ff7fef78000000 0x7fffffffff380000

def z714 : W := mkw 0x001919ce28000000 0x7abb99fffc000000

def z715 : W := mkw 0x04c2e1605781c146 0xee83e1807f01c3c7

def z716 : W := mkw 0x0119b2b9cd5b66f6 0x20ffe7f39ffecdc0

def z717 : W := mkw 0x1bffd5ca0fbda9e4 0x20bb81801f3801c0

def z718 : W := mkw 0x00ca61ea50000000 0x6ac3e1fffc000000

def z719 : W := mkw 0x22f77e2578000000 0x7afffe7ffc000000

def z720 : W := mkw 0x12f7d40003b5a800 0x7ffffe7f83fffc00

def z721 : W := mkw 0x00e6616250000000 0x6ac7e1f3fc000000

def z722 : W := mkw 0x26e6e57257c1c346 0xeec3e1f07fc1c3c7

def z723 : W := mkw 0x32ff7fef7aa48800 0x7afffffffc000000

def z724 : W := mkw 0x22ff7fef78000000 0x7effffffff0003c0

def z725 : W := mkw 0x12f7d40007b5a844 0xf7fffe007ffffc07

def z726 : W := mkw 0xa3ff7fef780810a9 0x7afffffffc000038

def z727 : W := mkw 0x22ff7fef7aa40000 0x7afffffffcc60000

def z728 : W := mkw 0x12f7d40003b5a800 0x22fffe0003fffc00

def z729 : W := mkw 0x223d3eaf68000000 0x7afffffffc000000

def z730 : W := mkw 0x26c2e77157c1c346 0xeec3e7f07fc1c3c7

def z731 : W := mkw 0x81082abde84a56bb 0x8800007fe000023f

def z732 : W := mkw 0x04c2e371d7c3c756 0xffc7e7ffffc7cfff

def z733 : W := mkw 0x85082bfdfc4a57ff 0x880001fffc0003ff

def z734 : W := mkw 0x04c2e37157c1c346 0xeec7e7f3ffc1c3c7

def z735 : W := mkw 0x0c2ee0aad52fc0f6 0x933fe00ffc3fc03f

def z736 : W := mkw 0x32ff7fef7ab4a800 0x7bfffffffcfefc00

def z737 : W := mkw 0x221b7fef78000000 0x7abbfffffc000000

def z738 : W := mkw 0x20fd3bef78000000 0x7aff99fffc000000

def z739 : W := mkw 0x0000801007c10344 0xee8381807fc103c7

def z740 : W := mkw 0x8119988c2d1930ed 0xadbb818c7f3933ff

def z741 : W := mkw 0x81fd188c2abc30a9 0x75fc180c03fe3038

def z742 : W := mkw 0x22e6e76355010044 0xeec7e7f3ff0103c7

def z743 : W := mkw 0x811990880d1930ed 0xefbb81807f3933ff

def z744 : W := mkw 0x12f7d40003b5a800 0x31fffe0003fefc00

def z745 : W := mkw 0x12f7d40003b5a800 0x7ffffe0c03fffe38

def z746 : W := mkw 0xb3ff7fef783c38a9 0x7bfffffffc3e3c38

def z747 : W := mkw 0x1a1bd5da815babb0 0x0a03ffff8001fff8

def z748 : W := mkw 0x22ff77eb58000000 0x72fffff39c000000

def z749 : W := mkw 0xa2ff55da9842561b 0xa5bb81801cc7fe3f

def z750 : W := mkw 0x22ff7fef7a800100 0x7affffffff0001c0

def z751 : W := mkw 0x33ffd5ca1fbda8e4 0x20bb81801f3801c0

def z752 : W := mkw 0x263d9e9f2fc1c346 0x943c1e0f83c1c3c7

def z753 : W := mkw 0x04e6e17057e5c346 0xeefbe1f07ff9c3c7

def z754 : W := mkw 0x040080000501c046 0xee8381807f01c3c7

def z755 : W := mkw 0x080801da804a03b0 0x7dfc01ff83fe03f8

def z756 : W := mkw 0x1aec05da82ee0bb0 0x7dfc07ff83fe0ff8

def z757 : W := mkw 0x12f7d40007b5a844 0x77ffff801ffffdc0

def z758 : W := mkw 0x00ec01ca02ac00a0 0x7dfc01ff83fe03f8

def z759 : W := mkw 0x14c2e17057f5eb46 0xffc7fff07fffffc7

def z760 : W := mkw 0x12f7d40003b5a800 0x7fffff807ffffc00

def z761 : W := mkw 0x04c2e17057c1c346 0xa683e1807fc1c3c7

def z762 : W := mkw 0x92f7fe35e3f7fe1b 0xa8bb807fe338023f

def z763 : W := mkw 0x80002a35e042561b 0x93447e7fe0c7fc3f

def z764 : W := mkw 0x14c2e17057f5eb46 0xeec3e1f07ff9c3c7

def z765 : W := mkw 0x0000800007818044 0xee8381807fc1c3c7

def z766 : W := mkw 0x0002c00005018044 0xee83e1807f01c3c7

def z767 : W := mkw 0x88ec2bef62ac55ab 0xa2b87f806339fdc7

def z768 : W := mkw 0x85db79fc7ad8f3ab 0x1178787c00f8f038

def z769 : W := mkw 0x32ff7fef78240800 0x7afffffffc060c00

def z770 : W := mkw 0x22ff7fef78000000 0xfefffffffc010207

def z771 : W := mkw 0x080801da82ee03b0 0x7db801ff83fe03f8

def z772 : W := mkw 0x8919188ca83e30b9 0x1138180c003e3038

def z773 : W := mkw 0x8c082bfff44a57ff 0x880001fffc0003ff

def z774 : W := mkw 0x8119988c2d1930ed 0xffbbff8c7f39ffff

def z775 : W := mkw 0xab3d1e8fa83e30b9 0x113c1e0f803e3038

def z776 : W := mkw 0x12f7d54003b5a900 0x77ffff8003fffdc0

def z777 : W := mkw 0x2aff7fef782c00a0 0x7afffffffc380000

def z778 : W := mkw 0x04c2e17057e5c346 0xefc3e1f07fffc3c7

def z779 : W := mkw 0x8119988c2d1930ed 0xfdbb818c7f3803ff

def z780 : W := mkw 0x12f7d40003b5a800 0x137ffe0000fffc00

def z781 : W := mkw 0x20193bef78000000 0x7afffffffc000000

def z782 : W := mkw 0x1237d4000135a800 0x577ffe0000fffc00

def z783 : W := mkw 0x20ca6bef78000000 0x288381fffc000000

def z784 : W := mkw 0x22ff7fef78000000 0x7ffffffffc000238

def z785 : W := mkw 0x80002a2560001009 0xdf447e7fe0c7fe3f

def z786 : W := mkw 0x00c2c00007818044 0xee8381807f0103c7

def z787 : W := mkw 0x2aff7fef7aac01a0 0x7ffffffffffe01c0

def z788 : W := mkw 0x0cec01da82eec3b2 0x7dfc01ff83fec3f8

def z789 : W := mkw 0x0000815005410344 0xee8381f07f0103c7

def z790 : W := mkw 0x04c2e17057c1c346 0xeec3fff07fc1ffc7

def z791 : W := mkw 0x00c0814005010044 0xeec381f07f0103c7

def z792 : W := mkw 0x8019189ca842561b 0xffbb998c7cc7fe3f

def z793 : W := mkw 0x16f7d54017b5a944 0xffffff807fffffc7

def z794 : W := mkw 0x08ec01da82ee03b0 0x31fc01ff83fe01f8

def z795 : W := mkw 0x20082bef78000000 0x6a8381fffc000000

def z796 : W := mkw 0x1235140000342800 0x117c7e0000fefc00

def z797 : W := mkw 0x93199c8c2d1938ed 0xffbb9f8c7f393fff

def z798 : W := mkw 0x16f7d40007b5a944 0x77fffe0003fffdc0

def z799 : W := mkw 0x22db7fef78000000 0x6ac3fffffc000000

def z800 : W := mkw 0x22e6676350000000 0x20c7e7f39c000000

def z801 : W := mkw 0x3008abef7bb5a800 0x0d0001fffffffc00

def z802 : W := mkw 0x801198042511304d 0xffbb998c7f3933ff

def z803 : W := mkw 0xa2ff7fef7800540b 0xfffffffffc01fe3f

def z804 : W := mkw 0x04c2e371d7c3c756 0xeec3e1f3ffc1c3c7

def z805 : W := mkw 0x00026a2570000000 0x5a47fe7ffc000000

def z806 : W := mkw 0x08ec01da82ee03b0 0xfffc01ffe3ff03ff

def z807 : W := mkw 0x0400a17055414346 0x8a0381f07c0103c7

def z808 : W := mkw 0x93ee4c8c2eac98ed 0x8844678c7cc6cfff

def z809 : W := mkw 0x082c009a806e02b0 0x7dfc01ff83fe03f8

def z810 : W := mkw 0x0ce66373d2e6c712 0x0044667380c6cc00

def z811 : W := mkw 0x1235940003b5a800 0x577c7e0003fffc00

def z812 : W := mkw 0x89fd19deaafe33b9 0x117c187f80fe3038

def z813 : W := mkw 0x2a137e35faee03b0 0x0703fe007ffe03f8

def z814 : W := mkw 0x04e6e17057e5c346 0xfffffff07fffffc7

def z815 : W := mkw 0x04c2c15017c1c346 0xee8381807fc1c3c7

def z816 : W := mkw 0x223f7eaf78000000 0x5a7ffe7ffc000000

def z817 : W := mkw 0x08ec01da82ee03b0 0x39bc01ff833e03f8

def z818 : W := mkw 0x0800801087ef03f4 0x8500000003ff03ff

def z819 : W := mkw 0x12f7d40003b5a800 0x7fffff8003ffffc0

def z820 : W := mkw 0x08ee41da82ee83b0 0x7dfc61ff83fec3f8

def z821 : W := mkw 0x9400801087f7ff5f 0x8500000003ffffff

def z822 : W := mkw 0x9119988c2bbdb8a9 0x1538180c03fffc38

def z823 : W := mkw 0x1aee45da82ee8bb0 0x7ffc7fff83fffff8

def z824 : W := mkw 0x22f7776350000000 0x7afffff3fc000000

def z825 : W := mkw 0x80002a35e042561b 0xffc7fffffcc7fe3f

def z826 : W := mkw 0x08ec01da82ee43b2 0xfdfc01ff83ffc3ff

def z827 : W := mkw 0x0402e1705541c346 0x880381f07c0003c7

def z828 : W := mkw 0xa3e6e763551930ed 0x85446673833933ff

def z829 : W := mkw 0x080801da804a03b0 0x28b801ff833803f8

def z830 : W := mkw 0x26ff7fef7800c002 0x7afffffffc00c000

def z831 : W := mkw 0x12f7d40003b5a800 0x157c7e0003fffc00

def z832 : W := mkw 0x00f5900003b52000 0x77fffe0003fffc00

def z833 : W := mkw 0x04c2e17057c1c346 0xaa83e1f07f01c3c7

def z834 : W := mkw 0x893d1a8fa83e34b9 0x113c1e0f803e3c38

def z835 : W := mkw 0x89f59956aff7335d 0x82479873fcc73007

def z836 : W := mkw 0x000801ca000800a0 0x7db801ff833803f8

def z837 : W := mkw 0x22e66f6770000000 0x7ac7fffffc000000

def z838 : W := mkw 0x8119988c2d1930ed 0xffffff8c7f3933ff

def z839 : W := mkw 0x32ff7fef7ab42800 0x7ffffffffffe3c00

def z840 : W := mkw 0x00c0814007810144 0xee8381807f0103c7

def z841 : W := mkw 0x0000a16055010044 0xee8381f07f0103c7

def z842 : W := mkw 0x20c2636350000000 0x6ac3e1f3fc000000

def z843 : W := mkw 0x80002a35e042561b 0x95447e7f80c7fe3f

def z844 : W := mkw 0x0011100000102000 0x577c7e0000fffc00

def z845 : W := mkw 0x22ff7fef78000000 0x28ffe7fffc000000

def z846 : W := mkw 0x81191a8d281830a9 0x113c1e0f80383038

def z847 : W := mkw 0x08ee41da92ee03b0 0x7dff81ff9ffe03f8

def z848 : W := mkw 0x84c2cb45b783955d 0x31879f8f9f063df8

def z849 : W := mkw 0x9119988c2d19b8ed 0xffbb998c7f39ffff

def z850 : W := mkw 0x833d1c8c281830a9 0x113c1e0c00383038

def z851 : W := mkw 0x00c2e03047c1c246 0xeec3e1f07fc1c3c7

def z852 : W := mkw 0x08e4815287e70354 0xeec781f3ffc703c7

def z853 : W := mkw 0x8119189ca85a32b9 0x5d7c187f80fe3238

def z854 : W := mkw 0x04c2e17057c1c346 0xee8381f07f0103c7

def z855 : W := mkw 0x00c2636150000000 0x6ac7e7f3fc000000

def z856 : W := mkw 0x0900801087ff23f4 0x0500000003fe03f8

def z857 : W := mkw 0x0000a231c5434656 0xeec7e7f3ffc7cfc7

def z858 : W := mkw 0x22ee6fef78000000 0x6ac7e7fffc000000

def z859 : W := mkw 0x22f77f6778000000 0x72fffe73fc000000

def z860 : W := mkw 0x2ae66773d2e64712 0x0044667380c6cc00

def z861 : W := mkw 0x8119988c2d1930ed 0xfabb998c7f3803ff

def z862 : W := mkw 0x32ff7fef78342800 0x7ffffffffcfffc00

def z863 : W := mkw 0x22ff7fef78000000 0x127ffe7ffc000000

def z864 : W := mkw 0x04e6e17057c1c346 0xfeffe1f07fc1c3c7

def z865 : W := mkw 0x10e4800003b5a800 0x77fc7e0003fffc00

def z866 : W := mkw 0x89082bffec4a57ff 0x880001fffc0003ff

def z867 : W := mkw 0x0000a02045014046 0xee83e1807f01c3c7

def z868 : W := mkw 0x04c2c14017818144 0xeec3e1807fc1c3c7

def z869 : W := mkw 0x23ff7fef781820a0 0x7afffffffc380000

def z870 : W := mkw 0x22ff5fcf38000000 0x78ff9fff9c000000

def z871 : W := mkw 0x22ff7fef78000000 0x38bf9ffffc000000

def z872 : W := mkw 0x12f7540002b4a800 0x73fffe0000fefc00

def z873 : W := mkw 0x08ec01da82ee03b0 0x7db801ff833803f8

def z874 : W := mkw 0x22f77f6778000000 0x6ac7fff3fc000000

def z875 : W := mkw 0x8019188c280810a9 0xffbb998c7f3933ff

def z876 : W := mkw 0x8119988c2d1930ed 0xffbb998c7fffffff

def z877 : W := mkw 0x00db7bed78000000 0x7afffffffc000000

def z878 : W := mkw 0x1effd5ca17bda9e4 0x20bb81801f3801c0

def z879 : W := mkw 0x8d00801087fff3ff 0x8500000003fff3ff

def z880 : W := mkw 0x0400801087c3c356 0x8500000003c7c3ff

def z881 : W := mkw 0x22ff7fef78000000 0x7ffffffffcc60000

def z882 : W := mkw 0x0cc2e172d7c3c356 0xeec3e1f3ffc1c3c7

def z883 : W := mkw 0x93191c8c281838a9 0x11381e0c00383c38

def z884 : W := mkw 0x22f7776358000000 0x0047e6739c000000

def z885 : W := mkw 0xb33d1e8f283c38a9 0x113c1e0f803e3c38

def z886 : W := mkw 0x082c01da806e03b0 0x7dbc01ff833e03f8

def z887 : W := mkw 0x08ec01da82ee03b0 0x6cf801ff83f803f8

def z888 : W := mkw 0x00c2e17055414246 0xeec3e1f07fc1c3c7

def z889 : W := mkw 0x0c00801087ef83f4 0x0500000003fe03f8

def z890 : W := mkw 0x04c2e17057c1c346 0xfffbe1f07ff9c3c7

def z891 : W := mkw 0x011990880d1920e4 0xffbb818c7f3903ff

def z892 : W := mkw 0x0400a03047c1c346 0xeec3e1f07fc1c3c7

def z893 : W := mkw 0x08ec01da82ee47b2 0x7dfc01ff83fecff8

def z894 : W := mkw 0x04c2e17057c1c346 0xffc7e1f07fc7c3c7

def z895 : W := mkw 0x04c2617056c04346 0xeec3e1f07fc003c7

def z896 : W := mkw 0x22ff7fef78000000 0x30ffffff9c000000

def z897 : W := mkw 0x0000800005010044 0x8a0381807c0103c7

def z898 : W := mkw 0x04c2e1605781c146 0xe6c3e1807fc1c1c7

def z899 : W := mkw 0x0000800005010044 0xff8399807f0133c7

def z900 : W := mkw 0x22137e2578000000 0x0a03fe7ffc000000

def z901 : W := mkw 0x00c0a17047c14346 0xeec3e1f07fc1c3c7

def z902 : W := mkw 0x32f7d54213b5a800 0x77fffe0003fffc00

def z903 : W := mkw 0x22ff7fef7aac00a0 0x7ffffffffffe03f8

def z904 : W := mkw 0x81008010855b32fd 0x8500000003ff33ff

def z905 : W := mkw 0x04c2e170d7c3c356 0xefc3e1f07fc7c3ff

def z906 : W := mkw 0x933d1c8c283c38a9 0x1138180c00383038

def z907 : W := mkw 0x04c2e16057818144 0xeec3e1f07f0103c7

def z908 : W := mkw 0x8108888c2d0910ed 0xffbb818c7f3903ff

def z909 : W := mkw 0x12f7540002b4a800 0x75fc7e0003fefc00

def z910 : W := mkw 0x22fd1fcf28000000 0x7aff9ffffc000000

def z911 : W := mkw 0x22f77f6778000000 0x5a47fe7ffc000000

def z912 : W := mkw 0x22ff55ca18000000 0x20ff81f39c000000

def z913 : W := mkw 0x0000800005112044 0xef8381807f3933c7

def z914 : W := mkw 0x00c801d882ca03b0 0x7dfc01ff83fe03f8

def z915 : W := mkw 0x20193bef78000000 0x0a0399fffc000000

def z916 : W := mkw 0x00199088051920e4 0xffbb998c7f3933ff

def z917 : W := mkw 0x12f7d40003b5a800 0xfffffe0063fffe07

def z918 : W := mkw 0x36e6e77357e5cb46 0xeec7e7f3ffc7cfc7

def z919 : W := mkw 0x0000801085430254 0xffc781ffffc703ff

def z920 : W := mkw 0x22ff7fef780800a0 0x7bfffffffc380038

def z921 : W := mkw 0x1237d40003b5a800 0x173ffe0003fffc00

def z922 : W := mkw 0x22e6676350000000 0x0247e673fc000000

def z923 : W := mkw 0x32ff7fef78342800 0x7afffffffc380000

def z924 : W := mkw 0x81193abde85a76bb 0x117c7e7f80fefc38

def z925 : W := mkw 0x8119988c2d1930ed 0xffff998c7fff33ff

def z926 : W := mkw 0x80002a35e042561b 0x8a447e7fe0c7fe3f

def z927 : W := mkw 0x22ff7fef78240000 0x7bfffffffc3e0000

def z928 : W := mkw 0x12f7d40003b5a800 0x27bbfe0003fffc00

def z929 : W := mkw 0x0000800005010044 0xff83818c7f0103ff

def z930 : W := mkw 0x81199a8d2d1934ed 0xffbb9f8c7f393fff

def z931 : W := mkw 0x22ff77eb58000000 0x6affe7f3fc000000

def z932 : W := mkw 0x04c2e170d7c3c756 0xeec3e1f07fc7cfc7

def z933 : W := mkw 0x9613fe257511fc4f 0x8203fe007c01fc07

def z934 : W := mkw 0x9900801087ffbbfd 0x8500000003ffffff

def z935 : W := mkw 0x221b7ead78000000 0x7afffffffc000000

def z936 : W := mkw 0x80002a35e042561b 0xffc47fffe3c7ffff

def z937 : W := mkw 0x0cc2e170d7e7c356 0xeec3e1f07fc7c3c7

def z938 : W := mkw 0xa3ff7fef78103009 0x7afffffffc003000

def z939 : W := mkw 0x0cee41da92ee83b0 0x7dfc01ff83fe03f8

def z940 : W := mkw 0x02f7540002a40000 0x77fffe0003fffc00

def z941 : W := mkw 0x22ff5dce38000000 0x7aff99fffc000000

def z942 : W := mkw 0x00002030c0424212 0xdf447e7fe0c7fe3f

def z943 : W := mkw 0x12f7540002b4a800 0x577c7e0000fffc00

def z944 : W := mkw 0x0aee45da82ee03b0 0x7dfc67ff83fe03f8

def z945 : W := mkw 0x0402e1705541c346 0xce43e1f07cc1c3c7

def z946 : W := mkw 0x80000814a0421219 0xdf447e7fe0c7fe3f

def z947 : W := mkw 0xa713fe257d11f04f 0x8203fe007c01f007

def z948 : W := mkw 0x06e6e57057c1c346 0xeec7e7f07fc1c3c7

def z949 : W := mkw 0x1aee45da82ee8bb0 0x7dfc01ff83fe03f8

def z950 : W := mkw 0x0000801005414246 0xee8381807fc1c3c7

def z951 : W := mkw 0x04c2e1605781c146 0xeac3e1f07f01c1c7

def z952 : W := mkw 0x8119188ca81a34b9 0x1138180c003e3c38

def z953 : W := mkw 0x08ec01ca802e00b0 0x7dfc01ff833e03f8

def z954 : W := mkw 0x04c2617054404346 0xeec3e1f07cc1c3c7

def z955 : W := mkw 0x8119988c2d1930ed 0xaabb998c7f3933ff

def z956 : W := mkw 0x02ff7ead68000000 0x7afffffffc000000

def z957 : W := mkw 0x20ca6bef78000000 0x7ac7fffffc000000

def z958 : W := mkw 0x0019188c28000000 0x7aff99fffc000000

def z959 : W := mkw 0x00c2617052c04302 0xeec3e1f07fc1c3c7

def z960 : W := mkw 0x00c2c14015010044 0xee8381807f0103c7

def z961 : W := mkw 0x22ff7fef78004002 0xfafffffffc01c007

def z962 : W := mkw 0x2ee6e773d7e7c356 0xeec7e7f3ffc7c3c7

def z963 : W := mkw 0x04e6e170d7e7c356 0xffffe1ffffffc3ff

def z964 : W := mkw 0x800000108042561b 0xdf447e7f80c7fe3f

def z965 : W := mkw 0x0024000000240000 0x577c7e0000fffc00

def z966 : W := mkw 0x813d188e281830a9 0x113c180f80383038

def z967 : W := mkw 0x0400800007818144 0xee8381807f0103c7

def z968 : W := mkw 0x88082abfe04a56bb 0x8800007fe000023f

def z969 : W := mkw 0x08ec01da82ee03b0 0x28fc01ff83fe03f8

def z970 : W := mkw 0xa2137e35f842561b 0x8703fe007cc7fe3f

def z971 : W := mkw 0x1af7d54203b5a900 0x77fffe0003fffc00

def z972 : W := mkw 0x0c00801087e7c356 0x8400000003c7c3c7

def z973 : W := mkw 0x8119988c2d1930ed 0xffff99ffff3933ff

def z974 : W := mkw 0x22ff7fef78000000 0x7efffffffcc1c000

def z975 : W := mkw 0x800080108543565f 0x8500000003c7ffff

def z976 : W := mkw 0x04c2e1605781c146 0xa08381807f0001c7

def z977 : W := mkw 0x00fd3bef68000000 0x7afffffffc000000

def z978 : W := mkw 0x1000800007b5a844 0xef8381807fffffc7

def z979 : W := mkw 0x8119188c281830a9 0x0038180000383000

def z980 : W := mkw 0x20ee6bef78000000 0x7affe1fffc000000

def z981 : W := mkw 0x223f7fef78000000 0x1a3ffffffc000000

def z982 : W := mkw 0x04c2c15017c18344 0xeec381f07fc103c7

def z983 : W := mkw 0x24c2e37357c1c346 0xeec3e1f3ffc1c3c7

def z984 : W := mkw 0x0000a03045414246 0xee8381f07f0103c7

def z985 : W := mkw 0x02ff5dce28000000 0x7afffffffc000000

def z986 : W := mkw 0x0ce6e172d7e7c356 0xffffe1f3ffffc3c7

def z987 : W := mkw 0x8513fa257d11f44f 0x8203fe007c01fc07

def z988 : W := mkw 0x04c2e17057c1c346 0xa2c3e1f07fc1c1c7

def z989 : W := mkw 0x22ff7fef78000000 0x22fffff3fc000000

def z990 : W := mkw 0x22ff7fef780800a0 0x7affffffff3801c0

def z991 : W := mkw 0xa3ff7fef781830a9 0x7fffffffff3833f8

def z992 : W := mkw 0xaa3d1e8fa82e14b9 0x113c1e0f803e3c38

def z993 : W := mkw 0x22ee67eb50000000 0x7affe7fffc000000

def z994 : W := mkw 0xb313fe257d11b84d 0x8203fe007c01fc07

def z995 : W := mkw 0x00ec01da804a02b0 0x7dfc01ff83fe03f8

def z996 : W := mkw 0xa2ff7fef7800540b 0xfafffffffc000007

def z997 : W := mkw 0x22ff7fef78000000 0x78ff81fffc000000

def z998 : W := mkw 0x8119188c281830a9 0x113c1e0c003e3c38

def z999 : W := mkw 0x9313fe256d11fc4f 0x8203fe007c01fc07

def z1000 : W := mkw 0x08ec01da82ee03b0 0x7ffc61ff83ffc3f8

def z1001 : W := mkw 0x04c2e17057c1c346 0xa8c3e1f07fc0c3c7

def z1002 : W := mkw 0x08ec01da82ee03b0 0x78fc01ff833803f8

def z1003 : W := mkw 0x04c2e17057c1c346 0xeec7e7f07fc7cfc7

def z1004 : W := mkw 0x1235940001352800 0x77fffe0003fffc00

def z1005 : W := mkw 0x0402e0305541c246 0xeec3e1f07fc1c3c7

def z1006 : W := mkw 0x04c2c01007c1c346 0xeec3e1807fc1c3c7

def z1007 : W := mkw 0x22d37f6578000000 0x7ac7fffffc000000

def z1008 : W := mkw 0xa2ff7fef7800540b 0xfffffffffcc7fc07

def z1009 : W := mkw 0x22137f6778000000 0x0203fe73fc000000

def z1010 : W := mkw 0x1213d40003b5a800 0x77bbfe0003fffc00

def z1011 : W := mkw 0x933d1e8da83e3cb9 0x113c1e0f803e3c38

def z1012 : W := mkw 0xa1082bfffc4a56ff 0x880001fffc0003ff

def z1013 : W := mkw 0x00002a2560000000 0x7ac7fffffc000000

def z1014 : W := mkw 0x22ff7fef78000000 0x7ffffffffc013000

def z1015 : W := mkw 0xa3199e8d2d1930ed 0xffbb9f8c7f3933ff

def z1016 : W := mkw 0x02f77f6570000000 0x7afffffffc000000

def z1017 : W := mkw 0x8100aa25651930ed 0xdf447e7fe33933ff

def z1018 : W := mkw 0x80002a35e042561b 0xfffc7e7fe3fffe3f

def z1019 : W := mkw 0x22ff7fef78004402 0x7afffffffc00cc00

def z1020 : W := mkw 0x04c2617056c0c346 0xeac3e1f07cc0c3c7

def z1021 : W := mkw 0x81008010855b76ff 0x85000000033933ff

def z1022 : W := mkw 0x04c2e17057c1c346 0xecc381f07fc003c7

def z1023 : W := mkw 0x0402617054404346 0x8a03e1f07c0003c7

def z1024 : W := mkw 0xa2ff7fef78001009 0xfafffffffc013007

def z1025 : W := mkw 0x2ee66773d2e6c312 0x0044667380c6c000

def z1026 : W := mkw 0x08ec01da82ee03b0 0x157c007f83fe03f8

def z1027 : W := mkw 0xa3ff7fef781830a9 0x117c7e7f80383038

def z1028 : W := mkw 0x0000a02045010044 0xeec3e1f07f0103c7

def z1029 : W := mkw 0x0402e1605501c146 0x8203e1807c01c1c7

def z1030 : W := mkw 0x2aff55da9aee03b0 0x25bb81801ffe03f8

def z1031 : W := mkw 0xa8082bfff84a57bb 0x880001fffc0003ff

def z1032 : W := mkw 0xa2ff7fef78001009 0x7bfffffffc003038

def z1033 : W := mkw 0x22ff7fef78000000 0x0a47fffffc000000

def z1034 : W := mkw 0x04e6e17257c1c346 0xeec7e1f3ffc1c3c7

def z1035 : W := mkw 0x0400801087c3c756 0x8400000003c7cfc7

def z1036 : W := mkw 0x0819189caaee03b0 0x7fbb998c7ffe03f8

def z1037 : W := mkw 0x04c2617054404346 0xa88381f07c0003c7

def z1038 : W := mkw 0x8119188c280810a9 0x1038180c00000038

def z1039 : W := mkw 0x12f7d40007b5a844 0xf7fffe0003ffffc7

def z1040 : W := mkw 0x8919188ea81a30b9 0x1138180f80383038

def z1041 : W := mkw 0x12e6440002a48800 0x77fc7e0003fffc00

def z1042 : W := mkw 0x08ec01da82ee03b0 0x7fff81fffffe03f8

def z1043 : W := mkw 0x0402e03057c1c346 0xee83e1807fc1c3c7

def z1044 : W := mkw 0x00fd11ca08000000 0x78ff81ff9c000000

def z1045 : W := mkw 0x04c2e0205781c046 0xeec3e1807fc1c3c7

def z1046 : W := mkw 0x00c2616050000000 0x7ac7e1fffc000000

def z1047 : W := mkw 0x8008888c250910ed 0xffbb998c7f3933ff

def z1048 : W := mkw 0x0400a17055414346 0xeec3e1f07fc1c3c7

def z1049 : W := mkw 0x22ff7fef780800a0 0x7afffffffc0003f8

def z1050 : W := mkw 0x8119188c281830a9 0x5738180c00393038

def z1051 : W := mkw 0xa33d1e8f280810a9 0x103c1e0f80000038

def z1052 : W := mkw 0x00080088000800a0 0x7dfc01ff833803f8

def z1053 : W := mkw 0x08ec01ca02ac01a0 0x7dfc01ff833803f8

def z1054 : W := mkw 0x08ec01da82ee03b0 0x7dfc67ff83fecff8

def z1055 : W := mkw 0x26ff7fef7a808100 0x7afffffffc000000

def z1056 : W := mkw 0x00d3d0000391a000 0x77fffe0003fffc00

def z1057 : W := mkw 0x04c0a17057c14346 0xeec381f07fc103c7

def z1058 : W := mkw 0x81119000051930ed 0xffbb99807f3933ff

def z1059 : W := mkw 0xa0002a35f842561b 0xdf447e7ffcc7fe3f

def z1060 : W := mkw 0x04c2e17055414346 0xeec3e1f07f0103c7

def z1061 : W := mkw 0x08ec01ca82ae01b0 0x79fc01ff833e01f8

def z1062 : W := mkw 0x04c2e17057c1c346 0xfec7e1ffffc1c3c7

def z1063 : W := mkw 0x04c2c14017818144 0xa28381807f0101c7

def z1064 : W := mkw 0x1011900003b5a800 0x77fffe0003fffc00

def z1065 : W := mkw 0x32ff7fef7aa48800 0x7ffffffffffecc00

def z1066 : W := mkw 0x8c00801087efd7ff 0x8500000003ffffff

def z1067 : W := mkw 0x04c2e17057c1c346 0xfec7fff07fc1c3c7

def z1068 : W := mkw 0x0c00801087cbc3f6 0x8400000003c1c3ff

def z1069 : W := mkw 0x8119188ca81a30b9 0x113c180f803e3038

def z1070 : W := mkw 0x22ff7fef7aa40000 0x7ffffffffffffc00

def z1071 : W := mkw 0x04c2e170d7c3c356 0xeec3e1ffffc1c3ff

def z1072 : W := mkw 0x04c2e37157c1c746 0xeec3e7f07fc1cfc7

def z1073 : W := mkw 0x9100801087fffeff 0x8500000003ffffff

def z1074 : W := mkw 0x8119988c291930a9 0x1538180c03393038

def z1075 : W := mkw 0x04c2c14017818144 0xa88381807f0003c7

def z1076 : W := mkw 0x00ee6bef70000000 0x7afffffffc000000

def z1077 : W := mkw 0x8119988c2d1930ed 0xfffbf98c7ff9f3ff

def z1078 : W := mkw 0x2aff7fef780801a0 0x7afffffffc0001c0

def z1079 : W := mkw 0xa3191e8d281830a9 0x11381e0c00383038

def z1080 : W := mkw 0x0402c00015018044 0xee8381807f0103c7

def z1081 : W := mkw 0x0000800005010044 0xffbb81807f3903c7

def z1082 : W := mkw 0x221b7fef78000000 0x5a47fffffc000000

def z1083 : W := mkw 0x22ff7fef7a800000 0x7effffffffc00000

def z1084 : W := mkw 0x0402e0205501c046 0xa283e1807f01c1c7

def z1085 : W := mkw 0x2aff7fef7aa40100 0x7afffffffc000000

def z1086 : W := mkw 0x0402e17057c1c346 0x8e03e1f07fc1c3c7

def z1087 : W := mkw 0x8119988c2d1930ed 0xb9bb998c7f3833ff

def z1088 : W := mkw 0x81191a8d281834a9 0x11381e0c00383c38

def z1089 : W := mkw 0x08ec01da82ee03b0 0x7dfc01ff83fffff8

def z1090 : W := mkw 0x2aee45da92ee03b0 0x7dfc01ff83fe03f8

def z1091 : W := mkw 0x14c2e17057d1eb46 0xeec3e1f07fc1ffc7

def z1092 : W := mkw 0x26e6e773d7c3c756 0xeec7e7f3ffc7cfc7

def z1093 : W := mkw 0x810080108553765f 0x8500000000c7fe3f

def z1094 : W := mkw 0x12f7540000342800 0x77fffe0000fffc00

def z1095 : W := mkw 0x12e6c40007a58844 0xeec7e7807fc7cfc7

def z1096 : W := mkw 0x32f7d4001bb5a800 0x77fffe001ffffc00

def z1097 : W := mkw 0x8900801087ff77ff 0x8500000003ffffff

def z1098 : W := mkw 0x0000800005010044 0xeec3e1807fc1c3c7

def z1099 : W := mkw 0x32ff7fef78102800 0x7afffffffc003c00

def z1100 : W := mkw 0x08ec01da82ee03b0 0x7ffc7fff83fe03f8

def z1101 : W := mkw 0x0400814015010144 0xee8381807f0103c7

def z1102 : W := mkw 0x0400a17055414346 0xa88381f07f0003c7

def z1103 : W := mkw 0x200a6bef78000000 0x0a03e1fffc000000

def z1104 : W := mkw 0xa1199a8f2d1930ed 0xffbb998fff3933ff

def z1105 : W := mkw 0x00e4015082e60310 0x7dfc01ff83fe03f8

def z1106 : W := mkw 0x22ff7fef78000000 0x7bfffffffc063c00

def z1107 : W := mkw 0x04c2e170d7c3c356 0xffc7ffffffc7ffff

def z1108 : W := mkw 0x0400801005414346 0xee8381807f0103c7

def z1109 : W := mkw 0xa33d1c8e281830a9 0x1138180c00383038

def z1110 : W := mkw 0x16e6e57057f5eb46 0xefc7e7f07fffffc7

def z1111 : W := mkw 0xa2ff7fef78001409 0x7afffffffc003c00

def z1112 : W := mkw 0x22ff7fef7aa40000 0x7affffffff380000

def z1113 : W := mkw 0x1ee6e572d7e7cb56 0xeec7e7f3ffc7cfc7

def z1114 : W := mkw 0x04c2e17057c1c346 0xeac3e1f07f0003c7

def z1115 : W := mkw 0x04c2e17057c1c346 0xefc3e1f07fc7ffc7

def z1116 : W := mkw 0xa2ff7fef78001009 0xfafffffffc00023f

def z1117 : W := mkw 0x8119188c281830a9 0x5d38180c00383238

def z1118 : W := mkw 0x8400801087c3d75f 0x8400000003c1c3ff

def z1119 : W := mkw 0x8111ba256d11744f 0x820398007c013007

def z1120 : W := mkw 0x1c00801087ffebf6 0x8500000003ffffff

def z1121 : W := mkw 0x22ff55ca18000000 0x28bb81ff9c000000

def z1122 : W := mkw 0x81ec81ca051930ed 0xfdfc01ff833933ff

def z1123 : W := mkw 0x12f5140002b42800 0x77fc7e0003fffc00

def z1124 : W := mkw 0x8119988c2d1930ed 0xffbf9f8c7f3f3fff

def z1125 : W := mkw 0x08c801da82ca03b0 0x7df801ff83f803f8

def z1126 : W := mkw 0x00c0800007810044 0xeec381807fc103c7

def z1127 : W := mkw 0x16c2e57057c1cb46 0xeec3e7f07fc1cfc7

def z1128 : W := mkw 0x0ce6e17257e5c346 0xeec3e1f07fc1c3c7

def z1129 : W := mkw 0x22ff77eb58000000 0x78ffe7ff9c000000

def z1130 : W := mkw 0x00c2c00005010044 0xeec3e1807f0103c7

def z1131 : W := mkw 0x221b7fef78000000 0x080381fffc000000

def z1132 : W := mkw 0x0ce6e373d7e7c756 0xeec7e7f3ffc7cfc7

def z1133 : W := mkw 0x18ec01da82ee8bb0 0x7dfc01ff83fecff8

def z1134 : W := mkw 0x0400217054404346 0xea8381f07c0003c7

def z1135 : W := mkw 0x00ec01ca00000000 0x7aff81fffc000000

def z1136 : W := mkw 0xa2ff7fef78001009 0xfffffffffcc7fe3f

def z1137 : W := mkw 0x00ff79ee78000000 0x7afff9fffc000000

def z1138 : W := mkw 0x082c009a82ee03b0 0x5d7c007f83fe03f8

def z1139 : W := mkw 0x00ee41ca10000000 0x78ff81ff9c000000

def z1140 : W := mkw 0x00ec009882ee02b0 0x7dfc01ff83fe03f8

def z1141 : W := mkw 0x0ce6e172d7e7c356 0xffc7e1ffffc7c3ff

def z1142 : W := mkw 0x04e6e17057e5c346 0xeec7e1f07fc7c3c7

def z1143 : W := mkw 0x00e4800007a50044 0xffff81807fff03c7

def z1144 : W := mkw 0x00c2616054000044 0xeac3e1f07c0003c7

def z1145 : W := mkw 0x12f7d54013b5a800 0x77ffff801ffffc00

def z1146 : W := mkw 0x0000000000000000 0x77fc7e0003fffc00

def z1147 : W := mkw 0x81088088051930ed 0xffbb818c7f3933ff

def z1148 : W := mkw 0x0400a02055014046 0xee8381807f0103c7

def z1149 : W := mkw 0x14e6e17057f5eb46 0xffffe1f07fffffc7

def z1150 : W := mkw 0x8119988c2d1930ed 0xeebb818c7f3903ff

def z1151 : W := mkw 0x02f7d40001112000 0x77fffe0003fffc00

def z1152 : W := mkw 0x0000800005010044 0xffc7ff807fc7ffc7

def z1153 : W := mkw 0x16f7d40017b5a844 0x77fffe001ffffc00

def z1154 : W := mkw 0x223d3fef78000000 0x7abf9ffffc000000

def z1155 : W := mkw 0x08ec01da82ee03b0 0x7ffc19ff83ff33f8

def z1156 : W := mkw 0x0402e0205501c046 0x8a03e1807c01c3c7

def z1157 : W := mkw 0x22137e2578000000 0x0247fe73fc000000

def z1158 : W := mkw 0x0002e02055010044 0xee83e1807f0103c7

def z1159 : W := mkw 0x14c2e17057e5cb46 0xeec3e1f07fc7cfc7

def z1160 : W := mkw 0x0000800005010044 0xa88381807f0003c7

def z1161 : W := mkw 0x04c0815007c1c346 0xeec381f07fc1c3c7

def z1162 : W := mkw 0x81191a8da81a34b9 0x1138180f80383038

def z1163 : W := mkw 0x00e6c00003a58000 0x77fffe0003fffc00

def z1164 : W := mkw 0x08ee41da82ee03b0 0x7fffe1ff83fe03f8

def z1165 : W := mkw 0x22ff7fef7a808000 0x7afffffffcc0c000

def z1166 : W := mkw 0x8500801087dbf7ff 0x8500000003ffffff

def z1167 : W := mkw 0x12f7d54203b5a800 0x77fffe7383fffc00

def z1168 : W := mkw 0x0000800005010044 0xa28381807f0101c7

def z1169 : W := mkw 0x89008010855b33fd 0x85000000033933ff

def z1170 : W := mkw 0x8119188c2c0810ed 0xffbb998c7f3803ff

def z1171 : W := mkw 0xa313fe257d11744f 0x8203fe007c01fc07

def z1172 : W := mkw 0x00c2c15007c18344 0xeec3e1f07fc1c3c7

def z1173 : W := mkw 0x13f7d4000fb5a844 0x77fffe001ffffc00

def z1174 : W := mkw 0x8119188c281830a9 0x577c7e0c00fffc38

def z1175 : W := mkw 0x04c2e1705541c346 0xeac3e1f07c01c3c7

def z1176 : W := mkw 0xa1191a8f281830a9 0x1138180f80383038

def z1177 : W := mkw 0x8119188c281830a9 0x0038000c00380038

def z1178 : W := mkw 0x02ff75ea50000000 0x7afffffffc000000

def z1179 : W := mkw 0x16e66771d2e6cf12 0x0044667380c6cc00

def z1180 : W := mkw 0xa111ba257d11304d 0x820398007c013007

def z1181 : W := mkw 0x16f7d54013b5a900 0x77fffe0003fffc00

def z1182 : W := mkw 0x16e6e57057e5cb46 0xffffe7f07fffcfc7

def z1183 : W := mkw 0x082c01da82ee03b0 0x1d3c01ff83fe03f8

def z1184 : W := mkw 0x93ff5c8c2abcb8a9 0x117c7e0c00fefc38

def z1185 : W := mkw 0x00ec01da02c803a0 0x7dfc01ff83f803f8

def z1186 : W := mkw 0x04c2e17057c1c346 0x8a43e1f07cc1c3c7

def z1187 : W := mkw 0x28ec01da9aee03b0 0x7dfc01ff9ffe03f8

def z1188 : W := mkw 0x04c2e17057c1c346 0xffc3f9f07fc1f3c7

def z1189 : W := mkw 0x22ff77eb58000000 0x20bb81f39c000000

def z1190 : W := mkw 0x22ff75ea58000000 0x7affe1fffc000000

def z1191 : W := mkw 0x32ff7fef7aa48800 0x7ffffffffcc7fc00

def z1192 : W := mkw 0x00c2e17057c10344 0xeec3e1f07fc103c7

def z1193 : W := mkw 0x22ff7fef78000000 0x6afbe1fffc000000

def z1194 : W := mkw 0xa3ff7fef781830a9 0xfffffffffc39323f

def z1195 : W := mkw 0xa2ff7fef780810a9 0xffffffffff3933ff

def z1196 : W := mkw 0x1213d4000111a800 0x77fffe0003fffc00

def z1197 : W := mkw 0x00c26b6570000000 0x6ac3e1fffc000000

def z1198 : W := mkw 0x22ff55ca18000000 0x7affffff9c000000

def z1199 : W := mkw 0x08ec01da82ee03b0 0x2db801ff83fe03f8

def z1200 : W := mkw 0x08e4001082ee03b0 0x7dfc007f83fe03f8

def z1201 : W := mkw 0x00080098804a02b0 0x7db801ff833803f8

def z1202 : W := mkw 0x80082abde04a56bb 0x880001ffe00003ff

def z1203 : W := mkw 0x0400a17057c1c346 0xee8381f07fc1c3c7

def z1204 : W := mkw 0x04c2e17057d1e346 0xefc3e1f07ff9f3c7

def z1205 : W := mkw 0x22ff7fef78000000 0x2abbfffffc000000

def z1206 : W := mkw 0x0402e1705541c346 0xee83e1f07f01c3c7

def z1207 : W := mkw 0x32ff7fef78008800 0x7afffffffc00cc00

def z1208 : W := mkw 0x00113a2568000000 0x5a47fe7ffc000000

def z1209 : W := mkw 0x0808009882ee03b0 0x7dfc01ff83fe03f8

def z1210 : W := mkw 0x04c2e1605501c046 0xeec3e1f07f01c3c7

def z1211 : W := mkw 0x16e6e771d7e7cf56 0xeec7e7f3ffc7cfc7

def z1212 : W := mkw 0x12f7d54003b5a800 0x7ffffff003fffc00

def z1213 : W := mkw 0x0000000004000044 0xea8381807c0003c7

def z1214 : W := mkw 0x8119188c281830a9 0x75b8180c03383038

def z1215 : W := mkw 0x22ff7fef78000000 0x7afffffffcc6cc00

def z1216 : W := mkw 0x840080108543d65f 0x8500000000c7fe3f

def z1217 : W := mkw 0x22ff7fef78000000 0x7afffffffc01fc00

def z1218 : W := mkw 0x1ee66572d2e6cb12 0x0044667380c6cc00

def z1219 : W := mkw 0x08ec01da82ee03b0 0x7dfc1fff83fe3ff8

def z1220 : W := mkw 0x04c2e17057c1c346 0xffc3e1fc7fc1c3ff

def z1221 : W := mkw 0x00c2e16057818044 0xeec3e1f07fc1c3c7

def z1222 : W := mkw 0x00193aad68000000 0x7abb99fffc000000

def z1223 : W := mkw 0x8111ba256d11304d 0x8203fe007c013007

def z1224 : W := mkw 0x81199a8d2d1930ed 0xffbf9f8fff3933ff

def z1225 : W := mkw 0x813d188c283c30a9 0x113c180c003e3038

def z1226 : W := mkw 0x08ec01da804a03b0 0x7dfc01ff833803f8

def z1227 : W := mkw 0x22ff7fef78000000 0x7abb99fffc000000

def z1228 : W := mkw 0x16e6e57057e5cb46 0xffc7fff07fc7ffc7

def z1229 : W := mkw 0x9b3d1c8ea83e38b9 0x113c1e0f803e3c38

def z1230 : W := mkw 0x20db7bef78000000 0x7afbf9fffc000000

def z1231 : W := mkw 0x0000801005410244 0xeec381f07fc103c7

def z1232 : W := mkw 0xa33d1e8fa81a34b9 0x113c1e0f803e3c38

def z1233 : W := mkw 0x20193bef78000000 0x28bb81fffc000000

def z1234 : W := mkw 0x16e6e57057e5cb46 0xeec3e1f07fc1c3c7

def z1235 : W := mkw 0x2aff7fef7aac01a0 0x7fffffffff3803f8

def z1236 : W := mkw 0x893d188e283c30a9 0x1138180c00383038

def z1237 : W := mkw 0x04c2e17057c1c346 0xac8381f07fc1c3c7

def z1238 : W := mkw 0x04c2e371d7c3c756 0xffc7fff3ffc7ffc7

def z1239 : W := mkw 0x8119988c2d1930ed 0xa7bb99807f3933ff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(1,[z7,z8,z1,z3,z4,z5]),(1,[z1,z9,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z11,z5,z6]),(1,[z12,z10,z1,z3,z5,z6]),(0,[z13,z14,z1,z3,z4,z5,z6])],[(0,[z10,z15,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z16,z5,z6]),(0,[z10,z17,z1,z3,z4,z5,z6]),(0,[z18,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z19,z3,z4,z5,z6]),(0,[z10,z20,z1,z3,z4,z5,z6]),(0,[z21,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z22,z6]),(0,[z10,z1,z23,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z24])],[(1,[z10,z1,z3,z25,z5,z6]),(0,[z26,z10,z3,z4,z5,z6,z27])],[(0,[z10,z1,z3,z28,z4,z5,z6]),(0,[z10,z1,z3,z29,z4,z5,z6]),(0,[z30,z10,z1,z3,z4,z5,z6]),(0,[z10,z3,z4,z31,z5,z32,z6]),(0,[z33,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z34,z5,z6]),(1,[z10,z1,z35,z4,z36,z6]),(0,[z37,z10,z1,z3,z4,z5,z38]),(0,[z39,z10,z3,z4,z5,z6,z40]),(1,[z1,z3,z4,z41,z5,z6]),(0,[z10,z1,z3,z42,z4,z5,z43]),(1,[z10,z1,z3,z4,z44,z45]),(1,[z46,z1,z3,z4,z5,z6])],[(0,[z47,z10,z1,z3,z4,z5,z6]),(0,[z48,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z49,z6]),(0,[z10,z1,z3,z4,z50,z5,z6]),(0,[z10,z1,z3,z51,z5,z6,z52]),(1,[z53,z1,z3,z4,z5,z6]),(0,[z39,z10,z1,z3,z4,z5,z6])],[(0,[z54,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z55]),(0,[z10,z1,z3,z4,z56,z5,z6]),(0,[z33,z10,z1,z3,z5,z6,z27]),(0,[z57,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z58,z4,z5,z6]),(0,[z10,z1,z59,z3,z60,z5,z6]),(0,[z61,z10,z1,z3,z4,z5,z6])],[(0,[z10,z1,z4,z5,z6,z62,z63]),(0,[z64,z10,z1,z3,z4,z5,z6])],[(0,[z65,z10,z1,z3,z42,z5,z6]),(0,[z10,z1,z3,z4,z5,z66,z6]),(0,[z67,z10,z1,z3,z4,z6,z68]),(0,[z69,z10,z1,z3,z4,z5,z6]),(0,[z26,z10,z8,z3,z4,z5,z6])]],
   [[(0,[z7,z70,z1,z3,z4,z5,z6]),(1,[z71,z1,z3,z4,z5,z6]),(0,[z72,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z73,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z74]),(1,[z39,z10,z3,z4,z5,z6]),(0,[z10,z1,z75,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z76,z5,z6])],[(0,[z10,z1,z3,z4,z5,z6,z63]),(0,[z26,z10,z1,z3,z4,z5,z27]),(0,[z10,z1,z3,z77,z4,z5,z6]),(0,[z78,z10,z1,z3,z4,z5,z6]),(1,[z79,z10,z3,z4,z5,z6])],[(0,[z10,z1,z3,z4,z80,z5,z6]),(1,[z10,z3,z4,z5,z6,z81])],[(0,[z82,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z83,z3,z4,z5,z6]),(0,[z26,z10,z84,z3,z4,z5,z6]),(0,[z85,z10,z1,z86,z4,z5,z6]),(0,[z87,z10,z1,z3,z4,z5,z6]),(0,[z10,z88,z1,z3,z4,z5,z6]),(0,[z89,z10,z1,z3,z4,z5,z90]),(1,[z91,z1,z3,z4,z5,z6]),(0,[z92,z10,z1,z3,z4,z5,z6]),(1,[z13,z37,z10,z1,z3,z4])],[(0,[z10,z1,z3,z93,z4,z5,z6]),(0,[z0,z1,z3,z94,z4,z5,z6]),(1,[z1,z3,z4,z5,z95,z6]),(0,[z10,z1,z3,z96,z51,z5,z6]),(0,[z37,z10,z1,z3,z4,z5,z6])],[(0,[z7,z1,z3,z77,z4,z5,z6]),(0,[z10,z1,z3,z4,z97,z5,z6]),(0,[z84,z1,z3,z4,z5,z95,z6]),(0,[z10,z1,z3,z4,z5,z6,z98]),(0,[z10,z99,z3,z100,z4,z5,z6]),(0,[z10,z1,z3,z101,z4,z5,z6]),(0,[z10,z102,z3,z4,z31,z5,z6]),(0,[z103,z10,z1,z3,z4,z5,z6])],[(0,[z104,z10,z1,z3,z4,z5,z6]),(0,[z105,z10,z1,z2,z3,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z106]),(0,[z10,z1,z3,z4,z5,z6,z52]),(0,[z10,z1,z3,z4,z107,z5,z6])],[(0,[z108,z7,z1,z3,z4,z5,z6]),(0,[z13,z7,z1,z3,z4,z5,z6]),(1,[z10,z1,z3,z109,z5,z6]),(0,[z10,z1,z110,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z111]),(0,[z10,z1,z4,z5,z112,z6,z45])]],
   [[(0,[z113,z1,z3,z4,z5,z95,z6]),(0,[z10,z114,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z115,z6]),(0,[z0,z10,z1,z3,z4,z116,z6]),(0,[z70,z1,z3,z4,z5,z95,z6]),(0,[z1,z3,z4,z5,z95,z6,z117]),(1,[z10,z1,z3,z118,z5,z6]),(0,[z10,z1,z3,z4,z119,z5,z6]),(0,[z10,z1,z3,z4,z5,z45,z120]),(0,[z121,z10,z1,z3,z4,z5,z6])],[(0,[z10,z1,z3,z122,z4,z5,z6]),(0,[z7,z8,z1,z3,z4,z5,z6]),(0,[z123,z10,z1,z3,z5,z6,z40])],[(0,[z124,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z125,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z52]),(0,[z10,z1,z3,z4,z5,z6,z6]),(0,[z126,z10,z1,z3,z5,z43,z6])],[(0,[z65,z127,z10,z1,z3,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z128]),(0,[z129,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z38,z6]),(0,[z126,z123,z10,z1,z3,z5,z6])],[(0,[z130,z10,z1,z3,z4,z5,z6]),(0,[z7,z131,z1,z3,z4,z5,z6])],[(0,[z127,z10,z3,z4,z96,z5,z6]),(0,[z132,z10,z1,z3,z4,z5,z6]),(0,[z133,z10,z1,z3,z4,z5,z6]),(0,[z1,z86,z3,z134,z4,z5,z6]),(0,[z10,z1,z35,z3,z4,z36,z6])],[(0,[z135,z10,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z6]),(0,[z1,z3,z4,z5,z136,z95,z6]),(0,[z137,z1,z3,z4,z5,z95,z6]),(0,[z10,z3,z29,z4,z96,z5,z6]),(0,[z10,z1,z35,z3,z4,z6,z138]),(0,[z10,z1,z3,z5,z43,z6,z40])],[(0,[z1,z3,z4,z139,z5,z95,z6]),(0,[z10,z1,z3,z4,z140,z5,z6]),(0,[z10,z1,z141,z3,z4,z5,z6]),(0,[z89,z10,z1,z3,z4,z5,z6])]],
   [[(0,[z10,z142,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z143,z4,z5,z6])],[(0,[z144,z10,z1,z3,z139,z5,z6]),(0,[z10,z145,z1,z3,z4,z5,z6]),(0,[z146,z10,z1,z3,z4,z5,z95]),(0,[z147,z10,z1,z3,z148,z5,z6]),(0,[z126,z10,z1,z3,z96,z5,z6]),(0,[z10,z1,z3,z4,z44,z6,z45])],[(0,[z10,z1,z3,z4,z5,z6,z149]),(0,[z10,z1,z3,z4,z5,z6,z150]),(0,[z10,z70,z1,z3,z5,z43,z6]),(0,[z151,z10,z1,z3,z4,z5,z6]),(0,[z152,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z81])],[(0,[z10,z1,z3,z4,z5,z6,z153]),(0,[z10,z1,z3,z154,z4,z5,z6]),(0,[z1,z3,z4,z31,z5,z95,z6]),(0,[z26,z10,z3,z29,z4,z5,z6]),(0,[z10,z1,z86,z3,z51,z5,z6])],[(0,[z155,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z156]),(0,[z10,z157,z1,z3,z4,z5,z6]),(0,[z158,z10,z1,z3,z4,z5,z6])],[(0,[z89,z10,z1,z159,z4,z5,z6]),(1,[z144,z1,z3,z160,z5,z6]),(0,[z10,z1,z3,z161,z4,z5,z6]),(0,[z7,z10,z1,z3,z4,z5,z95]),(0,[z1,z3,z4,z5,z95,z6,z138]),(0,[z10,z1,z3,z4,z162,z5,z6])],[(0,[z163,z10,z1,z3,z4,z5,z6]),(0,[z126,z7,z1,z3,z4,z5,z6]),(0,[z10,z1,z164,z3,z4,z5,z6])],[(0,[z10,z1,z165,z3,z4,z5,z6]),(0,[z166,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z153]),(0,[z167,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z77,z5,z43,z6])]],
   [[(0,[z10,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z29,z42,z5,z6])],[(0,[z10,z1,z3,z118,z4,z5,z6]),(0,[z10,z70,z1,z3,z96,z5,z6]),(1,[z10,z8,z3,z4,z5,z32])],[(0,[z10,z1,z3,z168,z4,z5,z6]),(0,[z1,z99,z3,z4,z5,z95,z6]),(0,[z10,z1,z3,z169,z4,z5,z6]),(0,[z170,z10,z1,z4,z5,z6,z63])],[(0,[z10,z1,z2,z3,z4,z5,z6]),(0,[z10,z1,z159,z4,z5,z6,z120]),(0,[z65,z10,z1,z3,z139,z5,z6]),(0,[z171,z10,z1,z3,z4,z5,z6]),(0,[z172,z10,z1,z3,z4,z5,z6]),(0,[z173,z10,z1,z3,z4,z5,z6]),(0,[z10,z174,z1,z3,z4,z5,z6]),(0,[z175,z10,z1,z3,z4,z5,z6])],[(0,[z10,z1,z3,z4,z5,z176,z6]),(0,[z177,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z178,z5,z6]),(0,[z10,z1,z3,z4,z5,z179,z6]),(0,[z180,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z90,z6]),(0,[z181,z10,z1,z4,z36,z5,z6]),(0,[z181,z10,z1,z59,z4,z5,z6])],[(1,[z10,z1,z3,z5,z6,z182]),(0,[z10,z1,z3,z4,z5,z6,z183]),(1,[z184,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z185,z5,z6]),(0,[z1,z3,z4,z5,z186,z6,z45])],[(0,[z187,z10,z1,z3,z4,z5,z6]),(1,[z10,z1,z3,z60,z5,z6])],[(0,[z10,z1,z188,z3,z4,z5,z6]),(0,[z26,z10,z1,z3,z189,z5,z6]),(1,[z26,z10,z3,z4,z5,z27]),(0,[z10,z1,z3,z4,z5,z190,z6]),(0,[z37,z10,z1,z3,z4,z6,z45])]],
   [[(0,[z191,z10,z2,z3,z4,z5,z6]),(0,[z7,z192,z1,z3,z4,z5,z6]),(0,[z10,z8,z1,z3,z4,z5,z27]),(0,[z10,z1,z3,z4,z193,z5,z6]),(0,[z10,z1,z194,z3,z4,z5,z6]),(0,[z10,z195,z1,z3,z4,z5,z6])],[(0,[z7,z1,z3,z4,z185,z5,z6]),(0,[z147,z196,z1,z3,z4,z5,z6]),(0,[z10,z196,z1,z3,z4,z5,z6]),(0,[z197,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z198,z6]),(0,[z10,z1,z3,z4,z5,z6,z199])],[(0,[z10,z1,z3,z4,z5,z136,z6]),(0,[z10,z1,z3,z4,z200,z5,z6]),(0,[z10,z84,z3,z4,z5,z32,z6]),(0,[z10,z1,z3,z4,z5,z6,z201]),(0,[z10,z1,z3,z4,z5,z6,z202]),(0,[z10,z1,z3,z4,z5,z203,z6]),(0,[z126,z10,z1,z3,z4,z6,z52]),(0,[z204,z10,z1,z3,z4,z5,z6]),(0,[z123,z10,z1,z3,z4,z5,z40])],[(0,[z10,z1,z3,z4,z4,z5,z6]),(1,[z7,z1,z3,z4,z5,z6]),(0,[z1,z86,z3,z4,z5,z95,z6]),(0,[z181,z1,z3,z4,z5,z95,z6]),(0,[z1,z3,z4,z5,z95,z6,z45]),(0,[z127,z10,z1,z3,z29,z5,z6]),(0,[z89,z10,z1,z4,z5,z6,z138])],[(0,[z65,z113,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z42,z4,z5,z6]),(1,[z1,z3,z4,z5,z6,z205]),(0,[z10,z1,z3,z4,z206,z5,z6])],[(0,[z65,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z116,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z27]),(0,[z85,z10,z1,z3,z4,z5,z6])],[(0,[z65,z1,z3,z4,z139,z5,z6]),(0,[z1,z3,z4,z116,z5,z6,z68]),(0,[z10,z1,z3,z207,z4,z5,z6]),(0,[z208,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z209,z3,z4,z5,z6]),(0,[z10,z1,z3,z210,z4,z5,z6]),(0,[z10,z211,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z5,z212,z6,z45])],[(0,[z10,z1,z94,z4,z36,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z213]),(0,[z10,z84,z99,z3,z4,z5,z6]),(0,[z10,z1,z214,z3,z4,z5,z6]),(0,[z215,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z216,z4,z5,z6])]],
   [[(0,[z10,z1,z3,z4,z5,z6,z217]),(0,[z147,z10,z1,z99,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z218]),(0,[z26,z10,z1,z3,z4,z5,z32]),(0,[z89,z219,z1,z3,z4,z5,z6]),(0,[z89,z181,z10,z1,z4,z5,z6])],[(0,[z10,z1,z3,z4,z5,z220,z6]),(0,[z10,z1,z3,z4,z5,z6,z221]),(0,[z7,z1,z3,z4,z5,z6,z27]),(0,[z126,z10,z1,z3,z4,z185,z6])],[(0,[z222,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z223,z5,z6]),(0,[z224,z10,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z51,z5,z95,z6]),(0,[z10,z1,z3,z225,z4,z5,z6])],[(0,[z10,z1,z3,z4,z226,z5,z6]),(0,[z13,z1,z3,z4,z5,z95,z6]),(0,[z108,z1,z3,z4,z5,z95,z6]),(0,[z10,z1,z3,z4,z5,z227,z6]),(0,[z10,z1,z86,z3,z77,z5,z6]),(0,[z10,z1,z3,z228,z4,z5,z6]),(0,[z10,z229,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z112,z6])],[(1,[z7,z1,z3,z4,z5,z153]),(0,[z26,z1,z3,z4,z5,z95,z6]),(1,[z89,z10,z1,z4,z6,z138]),(1,[z10,z3,z230,z4,z5,z6])],[(0,[z1,z3,z160,z4,z139,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z231]),(0,[z89,z10,z232,z3,z4,z5,z6])],[],[(0,[z10,z1,z233,z2,z3,z5,z6]),(0,[z0,z10,z1,z3,z4,z6,z68]),(0,[z10,z1,z3,z4,z5,z6,z234]),(0,[z235,z10,z1,z3,z4,z5,z6])]],
   [[(0,[z236,z10,z1,z3,z4,z5,z6]),(0,[z127,z10,z3,z4,z5,z32,z6]),(0,[z237,z10,z1,z3,z4,z5,z6]),(0,[z12,z10,z1,z3,z5,z6,z45])],[(1,[z10,z1,z3,z148,z5,z6]),(0,[z10,z3,z29,z4,z5,z32,z6]),(0,[z10,z102,z1,z3,z56,z5,z6]),(0,[z238,z10,z1,z3,z4,z5,z6]),(1,[z1,z3,z134,z4,z5,z6]),(0,[z10,z219,z1,z3,z4,z5,z6]),(0,[z181,z10,z1,z4,z5,z6,z120])],[(0,[z10,z1,z3,z4,z5,z6,z239]),(0,[z10,z102,z3,z100,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z240]),(0,[z241,z10,z1,z3,z4,z5,z6]),(0,[z85,z10,z1,z4,z51,z5,z6]),(0,[z10,z1,z59,z3,z4,z5,z120])],[(0,[z10,z1,z242,z3,z4,z5,z6]),(0,[z10,z243,z1,z3,z4,z5,z6])],[(0,[z65,z1,z3,z94,z4,z5,z6]),(1,[z10,z1,z244,z4,z5,z6]),(0,[z89,z10,z245,z3,z4,z5,z6])],[(0,[z26,z127,z10,z3,z4,z5,z6]),(0,[z246,z10,z1,z3,z4,z5,z6])],[(0,[z113,z1,z3,z4,z5,z6,z68]),(0,[z247,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z248,z4,z5,z6]),(0,[z147,z10,z3,z100,z4,z5,z6]),(0,[z10,z1,z3,z96,z5,z6,z40]),(0,[z10,z1,z3,z42,z5,z43,z6])],[(1,[z7,z1,z249,z4,z5,z6]),(0,[z10,z1,z3,z4,z250,z5,z6]),(0,[z251,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z5,z6,z252,z27]),(0,[z89,z253,z1,z3,z4,z5,z6]),(0,[z10,z1,z4,z36,z5,z6,z138]),(0,[z46,z1,z3,z4,z5,z6,z45])]],
   [[(0,[z10,z1,z3,z254,z4,z5,z6]),(0,[z1,z59,z3,z4,z5,z95,z6]),(0,[z1,z3,z4,z5,z95,z6,z182]),(0,[z255,z10,z1,z3,z4,z5,z6]),(1,[z10,z102,z3,z4,z31,z6]),(0,[z256,z10,z1,z3,z4,z5,z6])],[(0,[z126,z10,z1,z3,z257,z5,z6])],[(0,[z192,z113,z1,z3,z4,z5,z6]),(1,[z10,z1,z3,z5,z6,z258]),(0,[z126,z1,z3,z4,z5,z95,z6]),(0,[z259,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z260,z5,z6])],[(0,[z192,z10,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z116,z5,z95,z6]),(0,[z10,z1,z261,z3,z4,z5,z6]),(0,[z127,z10,z1,z3,z5,z6,z52]),(0,[z10,z1,z3,z4,z5,z6,z262])],[(0,[z10,z263,z1,z3,z4,z5,z6]),(0,[z264,z10,z1,z3,z4,z5,z6]),(0,[z265,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z266]),(0,[z10,z1,z3,z230,z4,z5,z6]),(0,[z91,z10,z1,z3,z4,z5,z6]),(0,[z10,z267,z1,z3,z4,z5,z6])],[(0,[z7,z65,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z44,z5,z6]),(0,[z10,z1,z3,z4,z5,z268,z6]),(0,[z10,z1,z3,z42,z96,z5,z6]),(0,[z10,z1,z3,z4,z5,z269,z6]),(1,[z10,z1,z3,z270,z5,z6]),(0,[z37,z10,z1,z3,z4,z44,z5])],[(0,[z10,z1,z3,z271,z4,z5,z6]),(0,[z10,z1,z77,z4,z51,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z272]),(0,[z273,z10,z1,z3,z4,z5,z6])],[(0,[z144,z10,z1,z3,z5,z6,z40]),(0,[z10,z274,z1,z3,z4,z5,z6]),(1,[z1,z3,z4,z5,z186,z6])]],
   [[(0,[z7,z15,z1,z3,z4,z5,z6]),(0,[z275,z10,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z95,z6,z40]),(0,[z10,z1,z3,z25,z5,z95,z6]),(0,[z10,z1,z3,z4,z5,z276,z6]),(0,[z10,z1,z3,z185,z5,z6,z52])],[(0,[z7,z144,z1,z3,z4,z5,z6]),(0,[z10,z277,z1,z3,z4,z5,z6]),(0,[z1,z3,z77,z4,z5,z95,z6]),(0,[z10,z70,z1,z3,z257,z5,z6]),(0,[z278,z10,z1,z3,z4,z5,z6])],[(0,[z1,z3,z4,z5,z95,z6,z68]),(0,[z7,z1,z3,z29,z4,z5,z6]),(0,[z48,z1,z3,z4,z5,z95,z6]),(0,[z10,z1,z3,z4,z5,z6,z279]),(0,[z280,z10,z1,z3,z4,z5,z6]),(1,[z1,z3,z4,z5,z6,z281])],[(0,[z282,z10,z1,z3,z4,z5,z6]),(1,[z10,z1,z3,z283,z5,z6]),(0,[z7,z1,z3,z4,z5,z49,z6]),(0,[z10,z1,z284,z3,z4,z5,z6]),(0,[z285,z1,z3,z42,z4,z5,z6])],[(0,[z10,z1,z3,z4,z5,z6,z286]),(0,[z10,z1,z3,z287,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z288]),(0,[z289,z10,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z226,z5,z95,z6]),(0,[z10,z1,z3,z290,z4,z5,z6]),(0,[z10,z1,z291,z3,z4,z5,z6]),(0,[z10,z1,z35,z3,z4,z5,z6])],[(0,[z10,z1,z3,z4,z5,z6,z292]),(0,[z293,z1,z3,z4,z5,z95,z6]),(0,[z10,z1,z3,z4,z294,z5,z6]),(0,[z295,z10,z1,z3,z4,z5,z6]),(0,[z296,z10,z3,z4,z5,z32,z6])],[(0,[z297,z10,z1,z2,z3,z4,z5]),(0,[z10,z1,z3,z298,z4,z5,z6]),(0,[z89,z147,z10,z1,z4,z5,z6]),(0,[z299,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z252]),(0,[z10,z1,z3,z77,z257,z5,z6]),(0,[z10,z1,z3,z257,z185,z5,z6])],[(0,[z191,z1,z3,z4,z5,z6,z68]),(0,[z300,z10,z1,z3,z4,z5,z6]),(0,[z301,z10,z1,z3,z4,z5,z6]),(0,[z10,z8,z1,z3,z4,z5,z32]),(1,[z10,z1,z3,z5,z6,z302])]],
   [[(0,[z1,z3,z94,z160,z4,z5,z6]),(0,[z303,z10,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z63]),(0,[z304,z10,z1,z3,z4,z5,z6]),(0,[z10,z305,z1,z3,z4,z5,z6]),(0,[z13,z10,z1,z3,z4,z5,z45])],[(1,[z146,z1,z3,z4,z5,z95]),(0,[z1,z3,z29,z4,z5,z95,z6]),(0,[z10,z1,z306,z3,z4,z5,z6]),(0,[z307,z10,z1,z3,z4,z5,z6])],[(0,[z192,z1,z3,z94,z4,z5,z6]),(0,[z37,z1,z3,z4,z5,z95,z6]),(0,[z10,z84,z1,z3,z4,z5,z6]),(0,[z308,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z309,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z310]),(0,[z10,z1,z3,z4,z5,z212,z6])],[(0,[z10,z1,z3,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z311,z5,z6]),(1,[z1,z3,z5,z95,z6,z182]),(0,[z312,z10,z1,z3,z4,z5,z6])],[(0,[z10,z1,z313,z2,z3,z4,z5]),(0,[z10,z1,z159,z3,z283,z5,z6]),(0,[z7,z1,z3,z4,z97,z5,z6]),(0,[z314,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z257,z4,z5,z6])],[(0,[z10,z1,z3,z4,z315,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z316])],[(0,[z10,z1,z3,z4,z317,z5,z6]),(0,[z10,z1,z3,z4,z318,z5,z6]),(0,[z67,z1,z3,z4,z5,z95,z6]),(0,[z10,z1,z3,z319,z4,z5,z6]),(0,[z123,z10,z70,z1,z3,z5,z6]),(0,[z10,z1,z3,z320,z31,z5,z6]),(0,[z10,z1,z3,z321,z4,z5,z6])],[(0,[z322,z10,z1,z3,z4,z5,z6]),(1,[z1,z3,z4,z5,z6,z323])]],
   [[(0,[z10,z1,z324,z3,z4,z5,z6]),(0,[z144,z10,z1,z3,z51,z5,z6]),(0,[z10,z1,z3,z325,z4,z5,z6])],[(0,[z10,z326,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z62]),(0,[z26,z10,z3,z4,z31,z5,z6]),(0,[z10,z1,z86,z77,z4,z5,z6]),(0,[z10,z1,z59,z3,z4,z5,z38])],[(0,[z10,z1,z3,z327,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z38,z6]),(1,[z10,z1,z3,z5,z6,z328]),(0,[z10,z1,z3,z4,z329,z5,z6])],[(0,[z10,z1,z3,z4,z330,z5,z6]),(1,[z10,z1,z188,z4,z5,z6]),(1,[z1,z3,z331,z4,z5,z6])],[(0,[z10,z1,z332,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z333,z5,z6]),(0,[z10,z1,z3,z4,z334,z5,z6]),(0,[z10,z335,z1,z3,z4,z5,z6])],[(0,[z222,z191,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z336,z6]),(0,[z7,z0,z1,z3,z4,z5,z6]),(0,[z89,z1,z3,z4,z5,z95,z6]),(0,[z1,z3,z4,z5,z95,z6,z120]),(0,[z10,z1,z3,z4,z5,z6,z337])],[(0,[z10,z1,z3,z4,z5,z338,z6]),(0,[z339,z10,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z95,z6,z340]),(0,[z1,z3,z25,z4,z5,z95,z6]),(0,[z10,z3,z4,z31,z5,z6,z63]),(0,[z10,z1,z3,z4,z5,z6,z341]),(0,[z342,z10,z1,z3,z4,z5,z6]),(0,[z343,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z344,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z345])],[(0,[z1,z2,z3,z4,z5,z6,z68]),(0,[z1,z3,z4,z5,z95,z95,z6]),(0,[z10,z1,z3,z4,z346,z5,z6]),(0,[z10,z102,z1,z3,z4,z5,z6]),(1,[z347,z1,z3,z4,z5,z6]),(0,[z348,z10,z1,z3,z4,z5,z6])]],
   [[(0,[z127,z10,z1,z3,z4,z5,z6])],[(0,[z10,z1,z3,z4,z349,z5,z6]),(0,[z10,z1,z350,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z351]),(0,[z123,z10,z1,z3,z185,z5,z6])],[(0,[z192,z10,z1,z94,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z352]),(0,[z65,z10,z1,z3,z51,z5,z6]),(0,[z10,z1,z3,z353,z4,z5,z6]),(0,[z10,z1,z59,z3,z4,z5,z6])],[(1,[z192,z1,z94,z4,z5,z6]),(0,[z146,z10,z1,z3,z4,z5,z6]),(0,[z147,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z354,z5,z6]),(1,[z10,z1,z4,z5,z112,z6])],[(0,[z191,z1,z3,z4,z5,z95,z6]),(0,[z10,z1,z3,z4,z139,z5,z6])],[(1,[z222,z2,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z355,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z356]),(0,[z10,z1,z59,z4,z5,z38,z6])],[(0,[z7,z113,z1,z3,z4,z5,z6]),(0,[z357,z10,z1,z3,z4,z5,z6])],[(0,[z10,z1,z3,z4,z358,z5,z6]),(0,[z7,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z249,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z138]),(0,[z10,z1,z3,z4,z5,z6,z359])]],
   [[(0,[z7,z1,z3,z4,z139,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z360]),(0,[z10,z1,z3,z4,z361,z5,z6])],[(0,[z10,z1,z3,z4,z362,z5,z6]),(0,[z144,z1,z3,z4,z5,z95,z6]),(0,[z47,z7,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z363]),(0,[z10,z1,z3,z77,z96,z5,z6])],[(0,[z7,z1,z2,z3,z4,z5,z6]),(1,[z10,z1,z364,z4,z5,z6]),(0,[z365,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z366,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z367]),(0,[z10,z1,z3,z4,z5,z6,z368]),(1,[z158,z10,z1,z4,z5,z6])],[(0,[z10,z1,z369,z3,z4,z5,z6]),(0,[z10,z1,z3,z370,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z371,z6])],[(0,[z10,z1,z3,z4,z5,z6,z372]),(0,[z146,z10,z1,z3,z4,z5,z153]),(0,[z373,z8,z1,z3,z4,z5,z6]),(1,[z85,z10,z1,z51,z5,z6]),(0,[z10,z3,z4,z5,z374,z6,z45])],[(0,[z7,z123,z1,z3,z4,z5,z6]),(0,[z10,z1,z375,z3,z4,z5,z6]),(0,[z10,z376,z1,z3,z4,z5,z6]),(0,[z10,z377,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z42,z257,z5,z6])],[(0,[z1,z159,z3,z94,z4,z5,z6]),(0,[z10,z1,z378,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z379,z6]),(0,[z10,z1,z3,z4,z5,z6,z380])],[(0,[z10,z1,z3,z4,z5,z6,z381]),(0,[z10,z1,z3,z4,z382,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z383]),(0,[z10,z1,z384,z3,z4,z5,z6]),(0,[z385,z10,z1,z3,z4,z5,z6])]],
   [[(0,[z144,z10,z1,z3,z77,z5,z6]),(0,[z7,z10,z1,z3,z4,z5,z153])],[(0,[z10,z1,z3,z4,z386,z5,z6]),(0,[z10,z1,z3,z387,z4,z5,z6]),(0,[z10,z1,z388,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z389,z6]),(0,[z10,z1,z3,z4,z5,z6,z390]),(0,[z10,z1,z391,z3,z4,z5,z6])],[(1,[z105,z10,z1,z3,z5,z6]),(0,[z392,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z94,z4,z5,z6]),(0,[z10,z1,z244,z3,z4,z5,z6]),(0,[z347,z1,z86,z3,z4,z5,z6])],[(0,[z10,z1,z3,z160,z4,z5,z6]),(0,[z65,z1,z3,z4,z5,z95,z6]),(0,[z85,z1,z3,z4,z5,z95,z6]),(0,[z10,z1,z3,z4,z393,z5,z6]),(0,[z10,z1,z3,z394,z4,z5,z6]),(0,[z395,z10,z1,z3,z4,z5,z6]),(0,[z396,z10,z1,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z95,z6]),(0,[z7,z1,z3,z4,z116,z5,z6]),(0,[z10,z1,z3,z4,z109,z5,z6])],[(0,[z67,z7,z1,z3,z4,z5,z6]),(1,[z127,z10,z3,z96,z5,z6]),(0,[z10,z1,z3,z4,z397,z5,z6]),(0,[z296,z10,z1,z3,z4,z5,z6]),(0,[z398,z10,z1,z3,z4,z5,z6]),(0,[z399,z10,z1,z3,z4,z5,z6])],[(0,[z7,z1,z3,z94,z4,z5,z6]),(0,[z10,z1,z400,z3,z4,z5,z6]),(0,[z1,z3,z4,z185,z5,z95,z6]),(0,[z10,z1,z3,z4,z5,z6,z401]),(0,[z53,z1,z59,z3,z4,z5,z6]),(1,[z126,z10,z1,z3,z6,z52]),(0,[z10,z1,z402,z3,z4,z5,z6]),(0,[z10,z14,z1,z3,z4,z5,z6])],[(0,[z403,z10,z1,z3,z4,z5,z6]),(0,[z10,z404,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z405]),(0,[z10,z1,z3,z4,z406,z5,z6]),(0,[z53,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z407])]],
   [[(0,[z222,z1,z3,z4,z5,z95,z6]),(0,[z224,z1,z3,z4,z5,z95,z6]),(0,[z10,z1,z3,z408,z4,z5,z6])],[(0,[z191,z15,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z409,z6]),(0,[z10,z1,z3,z270,z4,z5,z6])],[(0,[z65,z10,z1,z3,z77,z5,z6]),(0,[z10,z1,z410,z3,z4,z5,z6]),(0,[z1,z3,z160,z4,z5,z95,z6]),(0,[z10,z1,z3,z51,z5,z43,z6]),(0,[z10,z1,z3,z4,z5,z6,z411]),(0,[z10,z412,z1,z3,z4,z5,z6])],[(0,[z10,z1,z3,z4,z5,z6,z413]),(0,[z7,z10,z1,z249,z4,z5,z6]),(0,[z146,z10,z8,z1,z3,z4,z5]),(0,[z10,z1,z3,z4,z414,z5,z6]),(0,[z10,z1,z3,z29,z51,z5,z6]),(0,[z10,z1,z3,z4,z415,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z416])],[(0,[z10,z1,z417,z3,z4,z5,z6]),(0,[z89,z7,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z95,z6,z63])],[(0,[z113,z0,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z43,z95,z6]),(0,[z10,z1,z3,z418,z4,z5,z6]),(0,[z10,z1,z3,z5,z6,z52,z40])],[(0,[z10,z419,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z36,z5,z95,z6]),(0,[z236,z1,z3,z4,z5,z95,z6]),(0,[z420,z10,z1,z3,z4,z5,z6]),(0,[z421,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z422])],[(0,[z222,z10,z2,z3,z4,z5,z6]),(0,[z10,z1,z423,z3,z4,z5,z6]),(0,[z135,z10,z1,z3,z5,z6,z68]),(0,[z7,z10,z8,z1,z3,z4,z5]),(0,[z26,z146,z10,z1,z3,z4,z5]),(0,[z1,z261,z3,z4,z5,z95,z6]),(0,[z10,z1,z3,z4,z5,z6,z424])]],
   [[(0,[z425,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z426,z3,z4,z5,z6])],[(0,[z15,z1,z3,z4,z5,z95,z6]),(0,[z10,z1,z3,z4,z5,z6,z427]),(0,[z10,z1,z59,z94,z4,z5,z6]),(0,[z10,z1,z3,z4,z428,z5,z6]),(0,[z1,z3,z4,z5,z95,z6,z52]),(0,[z10,z429,z59,z3,z4,z5,z6]),(0,[z158,z10,z1,z4,z5,z6,z45])],[(0,[z10,z1,z3,z4,z5,z6,z430]),(0,[z10,z1,z3,z431,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z432]),(1,[z10,z429,z3,z4,z5,z6])],[(0,[z10,z1,z433,z3,z4,z5,z6]),(0,[z10,z1,z434,z3,z4,z5,z6]),(1,[z10,z1,z3,z257,z185,z6])],[(0,[z67,z1,z3,z4,z5,z6,z68]),(0,[z435,z10,z1,z3,z4,z5,z6]),(0,[z126,z10,z1,z3,z29,z5,z6]),(0,[z10,z1,z3,z4,z31,z5,z6]),(0,[z123,z10,z1,z3,z42,z5,z6]),(0,[z10,z1,z3,z4,z5,z43,z6]),(0,[z13,z10,z1,z3,z4,z44,z6])],[(0,[z10,z1,z3,z436,z4,z5,z6]),(0,[z10,z1,z3,z5,z6,z258,z68]),(0,[z1,z3,z4,z5,z95,z6,z6]),(0,[z10,z84,z3,z4,z5,z6,z63]),(0,[z123,z10,z1,z3,z4,z5,z43]),(0,[z10,z1,z3,z437,z4,z5,z6])],[(0,[z1,z3,z94,z4,z5,z95,z6]),(0,[z438,z10,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z95,z6]),(0,[z26,z10,z3,z100,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z205]),(0,[z285,z10,z1,z3,z4,z5,z6])],[(0,[z10,z1,z94,z4,z5,z6,z120]),(0,[z439,z10,z1,z3,z4,z5,z6]),(1,[z67,z1,z3,z4,z6,z68]),(0,[z1,z3,z4,z5,z95,z440,z6]),(0,[z10,z441,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z442]),(0,[z10,z1,z3,z443,z4,z5,z6])]],
   [[(0,[z10,z1,z3,z4,z5,z6,z444]),(0,[z7,z1,z3,z4,z5,z43,z6]),(0,[z445,z10,z1,z3,z4,z5,z6])],[],[(0,[z113,z1,z2,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z446]),(0,[z10,z447,z1,z3,z4,z5,z6])],[(0,[z448,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z449,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z96,z5,z6]),(0,[z450,z10,z1,z3,z4,z5,z6]),(0,[z89,z10,z1,z35,z4,z5,z6]),(0,[z10,z1,z35,z4,z36,z5,z6]),(0,[z10,z1,z3,z4,z60,z5,z6]),(0,[z10,z1,z3,z451,z4,z5,z6])],[(0,[z192,z10,z1,z159,z4,z5,z6]),(0,[z10,z1,z159,z3,z4,z5,z6]),(1,[z0,z1,z3,z4,z116,z6]),(1,[z196,z1,z3,z4,z5,z6]),(0,[z10,z70,z1,z3,z29,z5,z6]),(0,[z10,z452,z1,z3,z4,z5,z6])],[(0,[z453,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z454]),(0,[z7,z1,z3,z271,z4,z5,z6]),(0,[z7,z181,z1,z3,z4,z5,z6]),(0,[z137,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z455,z5,z6]),(0,[z10,z1,z3,z4,z456,z5,z6])],[(0,[z10,z1,z3,z4,z5,z457,z6]),(0,[z191,z0,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z95,z6,z153]),(0,[z10,z1,z3,z96,z185,z5,z6]),(0,[z10,z1,z3,z4,z458,z5,z6]),(0,[z10,z1,z3,z459,z4,z5,z6])],[(0,[z10,z1,z3,z4,z460,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z461]),(0,[z1,z59,z3,z331,z4,z5,z6]),(0,[z10,z1,z3,z4,z462,z5,z6])]],
   [[(0,[z123,z127,z10,z1,z3,z5,z6]),(0,[z463,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z464,z5,z6])],[(0,[z465,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z466]),(0,[z10,z84,z102,z3,z4,z5,z6]),(0,[z10,z84,z1,z4,z36,z5,z6]),(0,[z467,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z468,z4,z5,z6]),(0,[z10,z1,z3,z469,z4,z5,z6])],[(0,[z10,z1,z3,z470,z4,z5,z6]),(0,[z471,z10,z1,z3,z4,z5,z6]),(0,[z7,z191,z1,z3,z4,z5,z6]),(0,[z0,z10,z1,z188,z4,z5,z6]),(0,[z10,z1,z3,z4,z36,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z40]),(1,[z10,z3,z4,z5,z374,z6])],[(0,[z10,z1,z3,z4,z5,z472,z6]),(0,[z473,z10,z1,z3,z4,z5,z6]),(0,[z7,z1,z35,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z32,z95,z6]),(0,[z10,z1,z3,z474,z4,z5,z6]),(0,[z10,z1,z3,z134,z4,z5,z6]),(0,[z10,z1,z3,z475,z4,z5,z6])],[(0,[z65,z10,z1,z3,z5,z6,z40]),(0,[z476,z10,z1,z3,z4,z5,z6])],[(0,[z10,z3,z100,z4,z5,z32,z6]),(0,[z10,z1,z3,z4,z5,z6,z477])],[(0,[z478,z10,z1,z3,z4,z5,z6]),(0,[z127,z144,z10,z1,z3,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z479]),(0,[z10,z1,z3,z4,z5,z6,z480]),(0,[z10,z481,z1,z3,z4,z5,z6])],[(0,[z10,z1,z3,z4,z5,z482,z6])]],
   [[(0,[z483,z10,z1,z3,z4,z5,z6]),(0,[z144,z10,z1,z3,z160,z5,z6]),(0,[z484,z10,z1,z3,z4,z5,z6]),(0,[z485,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z486,z4,z5,z6])],[(0,[z7,z84,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z487]),(0,[z10,z1,z3,z4,z5,z6,z488])],[(1,[z65,z1,z3,z139,z5,z6]),(0,[z10,z1,z489,z3,z4,z5,z6])],[(0,[z10,z1,z3,z4,z5,z490,z6]),(0,[z7,z1,z3,z257,z4,z5,z6]),(0,[z1,z3,z4,z5,z409,z95,z6]),(0,[z10,z1,z3,z437,z44,z5,z6])],[(0,[z10,z1,z3,z4,z491,z5,z6]),(0,[z10,z1,z3,z492,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z493]),(0,[z10,z1,z3,z4,z5,z6,z494]),(0,[z1,z3,z4,z5,z38,z95,z6]),(0,[z10,z495,z1,z3,z4,z5,z6]),(1,[z219,z1,z3,z4,z5,z6]),(0,[z126,z10,z1,z3,z5,z6,z52]),(0,[z496,z10,z1,z3,z4,z5,z6])],[(0,[z10,z1,z3,z4,z5,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z117]),(0,[z10,z1,z3,z4,z5,z497,z6]),(0,[z10,z1,z3,z189,z4,z5,z6]),(0,[z10,z1,z9,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z498]),(0,[z499,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z4,z5,z38,z6,z120]),(0,[z500,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z501,z3,z4,z5,z6])],[(0,[z502,z10,z1,z3,z4,z5,z6]),(1,[z7,z1,z3,z4,z5,z95]),(0,[z10,z1,z3,z4,z148,z5,z6]),(1,[z10,z1,z3,z320,z5,z6])],[]],
   [[(0,[z1,z3,z4,z5,z95,z6,z27]),(0,[z296,z503,z1,z3,z4,z5,z6]),(1,[z10,z1,z3,z56,z5,z6]),(1,[z10,z1,z3,z216,z5,z6]),(1,[z123,z10,z1,z3,z5,z40]),(0,[z10,z1,z3,z4,z41,z5,z6])],[(0,[z10,z1,z3,z4,z5,z504,z6]),(0,[z0,z10,z1,z364,z4,z5,z6]),(1,[z7,z1,z244,z4,z5,z6]),(0,[z505,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z506])],[(0,[z10,z507,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z508,z5,z6]),(0,[z7,z85,z1,z3,z4,z5,z6]),(0,[z147,z10,z1,z4,z36,z5,z6]),(0,[z509,z10,z1,z3,z4,z5,z6]),(0,[z10,z8,z3,z4,z5,z32,z6]),(0,[z10,z1,z3,z4,z510,z5,z6]),(0,[z10,z1,z3,z4,z5,z374,z6])],[(0,[z10,z1,z3,z4,z511,z5,z6]),(0,[z10,z1,z86,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z51,z5,z6]),(0,[z10,z3,z4,z5,z6,z81,z40])],[(0,[z10,z1,z512,z3,z4,z5,z6]),(0,[z10,z1,z513,z3,z4,z5,z6]),(0,[z10,z70,z1,z3,z5,z6,z52]),(0,[z10,z1,z3,z4,z44,z5,z45])],[(0,[z10,z1,z3,z514,z4,z5,z6]),(0,[z1,z159,z3,z4,z5,z95,z6]),(0,[z515,z10,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z96,z5,z95,z6]),(0,[z147,z71,z1,z3,z4,z5,z6]),(0,[z85,z10,z1,z3,z51,z5,z6]),(1,[z10,z1,z3,z4,z5,z516])],[(0,[z517,z10,z1,z3,z4,z5,z6]),(0,[z113,z10,z1,z94,z4,z5,z6]),(0,[z7,z102,z1,z3,z4,z5,z6]),(0,[z127,z1,z3,z4,z5,z95,z6]),(0,[z10,z1,z3,z4,z5,z6,z518])],[(1,[z297,z10,z1,z3,z4,z5]),(0,[z519,z10,z1,z3,z4,z5,z6]),(0,[z520,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z258]),(0,[z7,z1,z3,z4,z51,z5,z6]),(0,[z10,z1,z3,z521,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z120])]],
   [[(0,[z296,z10,z3,z4,z5,z6,z63]),(0,[z10,z1,z3,z4,z522,z5,z6]),(0,[z10,z1,z3,z42,z4,z5,z40])],[(0,[z105,z10,z1,z3,z4,z5,z6]),(0,[z7,z1,z59,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z95,z6]),(0,[z10,z1,z3,z77,z5,z6,z52]),(0,[z10,z1,z523,z3,z4,z5,z6])],[(0,[z108,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z524]),(0,[z10,z1,z3,z525,z4,z5,z6]),(0,[z123,z10,z1,z3,z4,z5,z6]),(0,[z13,z10,z1,z3,z4,z5,z6])],[(0,[z10,z1,z3,z4,z5,z526,z6]),(0,[z7,z147,z1,z3,z4,z5,z6]),(0,[z26,z10,z1,z3,z4,z5,z6]),(1,[z10,z1,z3,z119,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z527]),(0,[z10,z1,z528,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z529,z5,z6]),(0,[z12,z10,z1,z3,z4,z5,z6]),(1,[z530,z1,z3,z4,z5,z6])],[(0,[z7,z26,z10,z1,z3,z4,z5]),(0,[z531,z1,z3,z4,z5,z95,z6]),(0,[z10,z1,z3,z532,z4,z5,z6])],[(0,[z1,z3,z100,z4,z5,z95,z6]),(0,[z147,z10,z1,z3,z118,z5,z6]),(0,[z89,z10,z84,z1,z4,z5,z6]),(0,[z10,z1,z3,z29,z5,z6,z40]),(0,[z10,z1,z3,z533,z4,z5,z6])],[(0,[z534,z10,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z249,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z138]),(1,[z503,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z32,z6])],[(0,[z535,z10,z1,z3,z4,z5,z6]),(0,[z170,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z536,z5,z6])]],
   [[(0,[z10,z1,z3,z4,z283,z5,z6]),(0,[z10,z84,z1,z100,z4,z5,z6]),(1,[z10,z84,z99,z4,z5,z6]),(0,[z10,z1,z537,z3,z4,z5,z6])],[(0,[z10,z1,z3,z4,z5,z6,z538]),(0,[z10,z1,z3,z100,z4,z5,z6]),(0,[z10,z1,z3,z4,z539,z5,z6]),(0,[z10,z1,z3,z4,z5,z540,z6])],[(0,[z7,z1,z3,z4,z5,z32,z6]),(0,[z1,z3,z257,z4,z5,z95,z6])],[(0,[z10,z1,z99,z3,z4,z5,z6]),(0,[z541,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z542,z3,z4,z5,z6])],[(0,[z1,z3,z94,z4,z5,z6,z68]),(0,[z10,z1,z3,z4,z5,z543,z6]),(0,[z296,z10,z102,z3,z4,z5,z6]),(0,[z10,z1,z544,z3,z4,z5,z6]),(0,[z10,z1,z3,z545,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z302]),(0,[z10,z1,z3,z44,z5,z6,z302])],[(0,[z10,z1,z3,z4,z5,z546,z6]),(0,[z303,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z100,z4,z5,z6])],[(0,[z547,z10,z1,z3,z4,z5,z6]),(0,[z91,z1,z3,z4,z5,z6,z40])],[(0,[z7,z1,z99,z3,z4,z5,z6]),(1,[z373,z1,z3,z4,z5,z6]),(1,[z181,z10,z1,z4,z5,z120])]],
   [[(0,[z10,z1,z548,z3,z4,z5,z6]),(0,[z549,z10,z1,z3,z4,z5,z6]),(0,[z127,z10,z70,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z550]),(0,[z10,z1,z3,z4,z551,z5,z6]),(0,[z10,z1,z3,z4,z552,z5,z6]),(0,[z553,z10,z1,z3,z4,z5,z6]),(1,[z10,z1,z3,z437,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z45])],[(0,[z7,z1,z244,z3,z4,z5,z6]),(0,[z127,z10,z1,z3,z5,z43,z6]),(0,[z8,z1,z9,z3,z4,z5,z6]),(0,[z126,z10,z1,z3,z4,z5,z6])],[(0,[z166,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z554,z5,z6]),(0,[z7,z1,z3,z160,z4,z5,z6]),(1,[z10,z1,z3,z4,z5,z90])],[(0,[z296,z26,z10,z3,z4,z5,z6]),(0,[z10,z232,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z281,z120])],[(0,[z322,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z45]),(0,[z71,z10,z1,z3,z4,z5,z6])],[(0,[z1,z3,z4,z5,z504,z95,z6]),(0,[z555,z10,z1,z3,z4,z5,z6]),(0,[z10,z102,z1,z3,z532,z5,z6]),(0,[z85,z10,z1,z3,z77,z5,z6]),(0,[z181,z10,z1,z3,z4,z5,z120]),(0,[z556,z10,z1,z3,z4,z5,z6]),(0,[z10,z557,z1,z3,z4,z5,z6])],[(0,[z10,z1,z3,z558,z4,z5,z6]),(0,[z10,z59,z3,z230,z4,z5,z6]),(0,[z10,z1,z3,z185,z5,z43,z6]),(1,[z10,z1,z3,z42,z5,z43])],[(0,[z10,z559,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z328])]],
   [[(0,[z127,z10,z1,z3,z96,z5,z6])],[(0,[z560,z10,z1,z3,z4,z5,z6]),(0,[z147,z10,z1,z100,z4,z5,z6]),(0,[z10,z70,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z561,z6])],[(0,[z10,z1,z562,z3,z4,z5,z6]),(0,[z7,z146,z1,z3,z4,z5,z6]),(0,[z10,z184,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z563,z6]),(0,[z373,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z564,z3,z4,z5,z6]),(0,[z79,z10,z3,z4,z5,z6,z45])],[(0,[z10,z1,z3,z4,z565,z5,z6]),(0,[z67,z0,z1,z3,z4,z5,z6]),(1,[z135,z10,z1,z3,z5,z6]),(0,[z147,z10,z84,z3,z4,z5,z6])],[(0,[z297,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z566,z4,z5,z6]),(0,[z191,z10,z15,z3,z4,z5,z6]),(0,[z293,z10,z1,z3,z4,z5,z6]),(0,[z567,z10,z1,z3,z4,z5,z6]),(0,[z568,z10,z1,z3,z4,z5,z6]),(0,[z569,z10,z1,z3,z4,z5,z6])],[(0,[z570,z10,z1,z3,z4,z5,z6]),(0,[z571,z10,z1,z3,z4,z5,z6]),(0,[z8,z1,z3,z4,z5,z95,z6]),(0,[z10,z1,z3,z257,z4,z6,z52]),(0,[z10,z1,z3,z572,z4,z5,z6])],[(1,[z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z573,z5,z6]),(0,[z10,z1,z3,z4,z574,z5,z6])],[(0,[z10,z1,z3,z4,z5,z575,z6]),(0,[z0,z1,z3,z4,z116,z5,z6]),(0,[z10,z576,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z577]),(0,[z10,z1,z578,z3,z4,z5,z6]),(0,[z10,z1,z579,z3,z4,z5,z6])]],
   [[(0,[z10,z1,z3,z4,z5,z6,z580]),(0,[z10,z1,z3,z4,z5,z6,z581]),(0,[z10,z1,z3,z42,z5,z6,z52])],[(0,[z582,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z583,z3,z4,z5,z6])],[(0,[z10,z1,z313,z3,z4,z5,z6]),(0,[z113,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z584,z6]),(0,[z10,z1,z3,z25,z4,z5,z6]),(0,[z10,z8,z1,z3,z4,z5,z6])],[(1,[z113,z1,z159,z4,z5,z6]),(0,[z10,z1,z159,z4,z36,z5,z6]),(0,[z10,z1,z159,z59,z4,z5,z6]),(0,[z7,z1,z3,z4,z31,z5,z6]),(0,[z585,z10,z1,z3,z4,z5,z6]),(0,[z10,z102,z1,z3,z4,z6,z63]),(0,[z586,z10,z1,z3,z4,z5,z6])],[(0,[z192,z1,z3,z4,z5,z95,z6]),(1,[z10,z1,z3,z287,z5,z6]),(0,[z65,z144,z1,z3,z4,z5,z6]),(0,[z7,z7,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z587]),(1,[z10,z1,z4,z5,z6,z62]),(0,[z10,z1,z3,z257,z51,z5,z6]),(0,[z10,z1,z3,z257,z4,z185,z6]),(0,[z13,z37,z10,z1,z3,z4,z5])],[(0,[z10,z1,z3,z4,z5,z6,z588]),(0,[z67,z10,z1,z3,z4,z5,z6]),(0,[z7,z37,z1,z3,z4,z5,z6]),(0,[z10,z131,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z182]),(0,[z10,z589,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z323,z27])],[(0,[z10,z1,z3,z590,z4,z5,z6]),(0,[z10,z591,z1,z3,z4,z5,z6])],[(0,[z144,z10,z70,z1,z3,z5,z6]),(0,[z10,z1,z3,z4,z592,z5,z6])]],
   [[(0,[z593,z10,z1,z3,z4,z5,z6]),(0,[z113,z10,z1,z159,z4,z5,z6]),(0,[z594,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z595,z4,z5,z6]),(0,[z596,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z597]),(0,[z598,z10,z1,z3,z4,z5,z6])],[(0,[z10,z1,z3,z4,z599,z5,z6]),(0,[z600,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z440,z6]),(0,[z10,z1,z3,z4,z601,z5,z6])],[(0,[z10,z1,z233,z3,z4,z5,z6]),(0,[z7,z1,z449,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z96,z5,z6]),(0,[z602,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z603,z6]),(0,[z72,z1,z3,z4,z5,z6,z27]),(0,[z13,z530,z1,z3,z4,z5,z6])],[(0,[z7,z1,z159,z3,z4,z5,z6]),(0,[z10,z1,z604,z3,z4,z5,z6]),(0,[z10,z531,z1,z3,z4,z5,z6]),(0,[z605,z10,z1,z3,z4,z5,z6]),(1,[z170,z10,z1,z4,z5,z6])],[(0,[z10,z1,z3,z77,z29,z5,z6]),(0,[z296,z184,z1,z3,z4,z5,z6])],[(0,[z10,z1,z159,z3,z287,z5,z6]),(0,[z606,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z607,z5,z6]),(0,[z10,z1,z3,z4,z5,z608,z6])],[(0,[z10,z1,z1,z3,z4,z5,z6]),(0,[z609,z10,z1,z3,z4,z5,z6]),(0,[z10,z610,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z460,z5,z6]),(0,[z611,z10,z1,z3,z4,z5,z6])],[(0,[z10,z1,z3,z612,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z68]),(0,[z89,z10,z1,z4,z5,z38,z6]),(0,[z613,z10,z1,z3,z4,z5,z6])]],
   [[(0,[z222,z10,z15,z3,z4,z5,z6]),(0,[z614,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z615])],[(0,[z65,z10,z70,z1,z3,z5,z6]),(0,[z7,z1,z3,z4,z36,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z40]),(0,[z10,z1,z3,z4,z5,z6,z616]),(1,[z33,z10,z1,z3,z5,z6]),(1,[z14,z1,z3,z4,z5,z6]),(0,[z10,z617,z1,z3,z4,z5,z6])],[(1,[z191,z15,z3,z4,z5,z6]),(0,[z113,z1,z3,z160,z4,z5,z6]),(0,[z144,z10,z1,z3,z185,z5,z6]),(0,[z296,z7,z1,z3,z4,z5,z6]),(1,[z10,z1,z249,z4,z5,z6]),(0,[z10,z1,z3,z4,z618,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z619]),(0,[z312,z1,z3,z4,z5,z6,z120]),(0,[z10,z620,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z621,z6])],[(0,[z191,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z622,z5,z6]),(0,[z10,z1,z3,z623,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z68])],[(0,[z10,z84,z1,z99,z4,z5,z6]),(0,[z624,z10,z1,z3,z4,z5,z6]),(0,[z181,z10,z1,z3,z4,z5,z38]),(0,[z10,z1,z625,z3,z4,z5,z6])],[(0,[z10,z1,z626,z3,z4,z5,z6]),(0,[z7,z10,z1,z244,z4,z5,z6]),(0,[z10,z627,z1,z3,z4,z5,z6]),(0,[z10,z102,z1,z3,z4,z31,z6])],[(0,[z628,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z629,z4,z5,z6])],[(0,[z630,z10,z1,z3,z4,z5,z6]),(0,[z631,z10,z1,z3,z4,z5,z6]),(0,[z123,z10,z1,z3,z51,z5,z6])]],
   [[(1,[z10,z1,z313,z3,z4,z5]),(0,[z144,z10,z1,z3,z4,z5,z6]),(0,[z67,z10,z1,z3,z4,z116,z6]),(0,[z10,z1,z3,z4,z5,z632,z6]),(0,[z89,z10,z1,z3,z4,z36,z6]),(0,[z79,z10,z1,z3,z4,z5,z6]),(0,[z530,z10,z1,z3,z4,z5,z6])],[(0,[z10,z1,z3,z4,z5,z633,z6]),(0,[z296,z10,z1,z3,z4,z6,z63]),(1,[z10,z1,z3,z532,z5,z6]),(0,[z10,z1,z3,z31,z5,z6,z328]),(0,[z89,z10,z1,z3,z4,z6,z138]),(0,[z10,z1,z59,z3,z270,z5,z6])],[(0,[z10,z1,z3,z4,z5,z634,z6]),(1,[z147,z10,z100,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z635,z6])],[(0,[z636,z10,z1,z3,z4,z5,z6]),(1,[z296,z10,z3,z4,z6,z63]),(0,[z10,z1,z3,z637,z4,z5,z6]),(0,[z10,z638,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z639])],[(0,[z640,z10,z1,z3,z4,z5,z6]),(1,[z10,z1,z233,z3,z5,z6]),(0,[z10,z1,z3,z641,z4,z5,z6]),(0,[z65,z10,z1,z3,z185,z5,z6]),(1,[z7,z26,z1,z3,z4,z5]),(1,[z10,z232,z3,z4,z5,z6]),(0,[z37,z10,z1,z3,z4,z5,z120]),(0,[z10,z1,z3,z4,z5,z186,z6])],[(0,[z65,z10,z1,z3,z160,z5,z6]),(0,[z425,z7,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z642]),(0,[z643,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z644]),(0,[z181,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z42,z4,z5,z6])],[(0,[z10,z1,z3,z4,z5,z6,z645]),(0,[z10,z1,z3,z4,z5,z6,z646]),(0,[z10,z1,z3,z647,z4,z5,z6]),(1,[z285,z1,z3,z4,z5,z6])],[(0,[z10,z1,z3,z4,z5,z6,z281]),(0,[z13,z37,z10,z1,z3,z4,z6])]],
   [[(0,[z10,z1,z3,z4,z648,z5,z6]),(0,[z127,z10,z1,z3,z257,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z649])],[(0,[z10,z1,z3,z4,z650,z5,z6]),(0,[z435,z7,z1,z3,z4,z5,z6]),(0,[z10,z651,z1,z3,z4,z5,z6]),(1,[z10,z70,z3,z29,z5,z6]),(1,[z10,z1,z3,z5,z6,z252])],[(0,[z10,z1,z3,z4,z5,z652,z6]),(0,[z191,z1,z3,z94,z4,z5,z6]),(0,[z653,z10,z1,z3,z4,z5,z6]),(0,[z7,z1,z86,z3,z4,z5,z6]),(0,[z46,z10,z1,z3,z4,z5,z6])],[(0,[z126,z65,z10,z1,z3,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z340]),(0,[z10,z1,z3,z654,z4,z5,z6]),(0,[z655,z10,z1,z3,z4,z5,z6]),(1,[z10,z245,z3,z4,z5,z6]),(0,[z10,z1,z4,z36,z5,z38,z6]),(0,[z10,z1,z3,z656,z4,z5,z6])],[(0,[z146,z1,z3,z4,z5,z95,z6]),(0,[z147,z1,z3,z4,z5,z95,z6]),(0,[z10,z1,z3,z4,z5,z6,z657]),(0,[z1,z3,z4,z5,z6,z205,z40])],[(0,[z10,z1,z3,z4,z658,z5,z6]),(1,[z312,z1,z3,z4,z5,z6]),(1,[z10,z1,z3,z5,z212,z6])],[(0,[z10,z1,z659,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z120]),(1,[z1,z3,z25,z5,z95,z6]),(0,[z10,z70,z3,z29,z4,z5,z6]),(1,[z253,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z660,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z661]),(0,[z662,z10,z1,z3,z4,z5,z6]),(0,[z10,z663,z1,z3,z4,z5,z6]),(0,[z10,z1,z664,z3,z4,z5,z6])],[(0,[z126,z144,z10,z1,z3,z5,z6]),(0,[z665,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z666,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z667]),(0,[z347,z10,z1,z3,z4,z5,z6])]],
   [[(0,[z144,z1,z3,z160,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z95,z6]),(0,[z7,z26,z1,z3,z4,z5,z6]),(0,[z123,z1,z3,z4,z5,z95,z6]),(0,[z10,z1,z3,z5,z95,z6,z182]),(0,[z10,z3,z100,z4,z5,z6,z63]),(0,[z10,z1,z3,z4,z668,z5,z6]),(0,[z10,z1,z3,z4,z669,z5,z6])],[(1,[z10,z1,z86,z77,z5,z6]),(0,[z253,z10,z1,z3,z4,z5,z6]),(0,[z89,z10,z1,z3,z216,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z516]),(0,[z10,z1,z3,z4,z670,z5,z6])],[(0,[z222,z1,z2,z3,z4,z5,z6]),(0,[z453,z7,z1,z3,z4,z5,z6]),(0,[z671,z10,z1,z3,z4,z5,z6]),(0,[z672,z10,z1,z3,z4,z5,z6])],[(0,[z10,z1,z3,z4,z673,z5,z6]),(0,[z674,z10,z1,z3,z4,z5,z6]),(0,[z89,z10,z1,z94,z4,z5,z6]),(0,[z113,z1,z159,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z675]),(0,[z296,z10,z1,z3,z4,z31,z6]),(0,[z10,z1,z3,z4,z5,z6,z676])],[(0,[z26,z10,z1,z3,z109,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z323]),(0,[z10,z1,z3,z4,z5,z6,z677])],[(0,[z113,z191,z1,z3,z4,z5,z6]),(0,[z678,z10,z1,z3,z4,z5,z6]),(0,[z10,z429,z1,z3,z4,z5,z6]),(0,[z1,z3,z42,z4,z41,z5,z6])],[(0,[z465,z7,z1,z3,z4,z5,z6]),(0,[z10,z679,z1,z3,z4,z5,z6]),(0,[z89,z10,z1,z3,z4,z5,z516]),(0,[z10,z1,z3,z680,z4,z5,z6])],[(0,[z10,z1,z3,z364,z4,z5,z6]),(1,[z72,z1,z3,z4,z5,z6]),(0,[z123,z10,z1,z3,z77,z5,z6])]],
   [[(0,[z681,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z682,z5,z6]),(0,[z1,z35,z3,z4,z5,z95,z6]),(0,[z10,z1,z3,z331,z4,z5,z6])],[(0,[z10,z1,z3,z683,z4,z5,z6]),(0,[z10,z1,z3,z4,z684,z5,z6]),(0,[z7,z127,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z44,z5,z95,z6]),(0,[z10,z1,z3,z4,z685,z5,z6]),(0,[z686,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z687,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z688])],[(0,[z1,z2,z3,z94,z4,z5,z6]),(0,[z503,z10,z1,z3,z4,z5,z6]),(0,[z10,z3,z4,z5,z32,z6,z27]),(0,[z10,z1,z689,z3,z4,z5,z6]),(0,[z690,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z691,z4,z5,z6])],[(0,[z15,z1,z2,z3,z4,z5,z6]),(0,[z102,z1,z3,z4,z5,z95,z6]),(0,[z10,z1,z3,z692,z4,z5,z6]),(0,[z10,z693,z1,z3,z4,z5,z6]),(0,[z694,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z245,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z695]),(0,[z10,z1,z3,z4,z5,z696,z6])],[(0,[z7,z222,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z697,z5,z6]),(0,[z10,z1,z698,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z699,z6]),(0,[z89,z10,z1,z3,z119,z5,z6]),(1,[z10,z1,z59,z4,z5,z38]),(0,[z10,z1,z3,z4,z5,z38,z45])],[(0,[z144,z10,z1,z3,z42,z5,z6]),(0,[z0,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z6,z700]),(0,[z10,z1,z3,z29,z185,z5,z6]),(0,[z10,z1,z3,z320,z4,z5,z6]),(0,[z10,z1,z3,z4,z701,z5,z6])],[(0,[z10,z702,z1,z3,z4,z5,z6]),(0,[z296,z1,z3,z4,z5,z95,z6]),(0,[z1,z3,z42,z4,z5,z95,z6]),(0,[z10,z1,z3,z4,z5,z703,z6]),(0,[z10,z1,z3,z257,z5,z6,z40]),(0,[z10,z1,z3,z4,z44,z5,z6])],[(0,[z704,z10,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z705,z6]),(1,[z10,z1,z3,z189,z5,z6]),(0,[z706,z10,z1,z3,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z1,z489,z94,z4,z5,z6]),(0,[z67,z1,z3,z6,z258,z68]),(0,[z14,z1,z3,z4,z5,z6]),(0,[z33,z10,z1,z3,z5,z6]),(0,[z707,z1,z3,z4,z5,z6]),(0,[z10,z1,z5,z212,z112,z6])],[(0,[z144,z1,z3,z41,z5,z6]),(0,[z7,z1,z3,z25,z5,z95]),(0,[z7,z1,z3,z437,z5,z6]),(0,[z1,z3,z331,z270,z5,z6])],[(0,[z708,z10,z1,z3,z4,z5]),(0,[z1,z3,z709,z4,z5,z6]),(0,[z1,z3,z94,z287,z5,z6]),(0,[z39,z3,z4,z5,z95,z6]),(0,[z1,z3,z4,z5,z6,z710]),(0,[z1,z3,z42,z41,z5,z43])],[(0,[z0,z1,z3,z4,z382,z6]),(0,[z10,z1,z3,z711,z5,z6]),(0,[z453,z1,z3,z4,z49,z6]),(0,[z7,z1,z3,z4,z5,z90]),(0,[z1,z3,z4,z5,z712,z6]),(0,[z79,z3,z4,z5,z95,z6]),(0,[z10,z1,z3,z713,z5,z6]),(0,[z714,z10,z1,z3,z5,z6]),(0,[z715,z1,z3,z4,z5,z6]),(0,[z37,z716,z10,z1,z3,z4])],[(0,[z10,z1,z3,z717,z4,z6]),(0,[z718,z10,z1,z3,z5,z6]),(0,[z10,z1,z3,z719,z5,z6]),(0,[z10,z1,z720,z4,z5,z6]),(0,[z721,z1,z9,z3,z5,z6]),(0,[z1,z3,z4,z722,z5,z6])],[(0,[z7,z1,z3,z4,z5,z336]),(0,[z1,z3,z320,z5,z95,z6]),(0,[z10,z1,z3,z723,z5,z6]),(0,[z285,z1,z3,z42,z5,z43])],[(0,[z7,z1,z3,z724,z5,z6]),(0,[z7,z1,z725,z4,z5,z6])],[(0,[z7,z1,z3,z4,z5,z652]),(0,[z297,z113,z1,z3,z4,z5]),(0,[z53,z1,z94,z4,z5,z6]),(0,[z1,z3,z5,z95,z6,z726]),(0,[z10,z1,z3,z727,z5,z6]),(0,[z10,z84,z245,z4,z5,z6]),(0,[z10,z1,z3,z140,z6,z52]),(0,[z10,z1,z728,z4,z5,z6]),(0,[z12,z10,z3,z5,z374,z6])]],
   [[(0,[z10,z1,z3,z729,z5,z6]),(0,[z7,z1,z3,z4,z5,z269]),(0,[z10,z1,z3,z532,z5,z6]),(0,[z1,z3,z4,z730,z5,z6])],[(0,[z184,z1,z3,z4,z5,z6]),(0,[z1,z4,z5,z731,z95,z6]),(0,[z147,z10,z100,z4,z5,z6]),(0,[z732,z1,z3,z4,z5,z6]),(0,[z253,z1,z3,z4,z5,z90]),(0,[z10,z429,z3,z60,z5,z6])],[(0,[z10,z1,z4,z5,z6,z733]),(0,[z296,z10,z3,z4,z6,z63]),(0,[z734,z1,z3,z4,z5,z6])],[(0,[z10,z1,z233,z3,z5,z6]),(0,[z191,z735,z3,z4,z5,z6]),(0,[z7,z1,z3,z736,z5,z6]),(0,[z7,z26,z1,z3,z4,z5]),(0,[z10,z1,z3,z737,z5,z6]),(0,[z10,z1,z3,z738,z5,z6]),(0,[z739,z1,z3,z4,z5,z6]),(0,[z296,z503,z3,z4,z6,z63]),(0,[z26,z10,z3,z320,z5,z6]),(0,[z10,z1,z3,z4,z5,z740])],[(0,[z1,z313,z9,z3,z4,z5]),(0,[z144,z1,z3,z5,z6,z527]),(0,[z1,z3,z4,z5,z6,z741]),(0,[z79,z12,z10,z3,z5,z6])],[(0,[z483,z1,z94,z4,z5,z6]),(0,[z392,z1,z3,z4,z6,z68]),(0,[z1,z3,z742,z4,z5,z6])],[(0,[z10,z1,z3,z4,z5,z743]),(0,[z7,z1,z744,z4,z5,z6]),(0,[z12,z1,z3,z5,z95,z6]),(0,[z10,z1,z745,z4,z5,z6]),(0,[z1,z3,z5,z6,z281,z746]),(0,[z46,z1,z3,z5,z212,z6])],[(0,[z7,z1,z3,z4,z5,z6]),(0,[z65,z211,z1,z3,z5,z6]),(0,[z7,z1,z3,z257,z185,z6]),(0,[z429,z3,z4,z5,z95,z6]),(0,[z10,z3,z747,z4,z5,z6]),(0,[z10,z1,z3,z748,z5,z6]),(0,[z126,z10,z1,z3,z6,z749])]],
   [[(0,[z10,z1,z3,z750,z5,z6]),(0,[z1,z3,z4,z5,z6,z205]),(0,[z1,z244,z249,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z635]),(0,[z26,z10,z3,z4,z5,z667]),(0,[z10,z1,z3,z4,z751,z6])],[(0,[z1,z3,z752,z139,z5,z6]),(0,[z753,z1,z3,z4,z5,z6]),(0,[z754,z1,z3,z4,z5,z6]),(0,[z10,z755,z3,z4,z5,z6]),(0,[z716,z10,z1,z3,z4,z44])],[(0,[z10,z3,z756,z4,z5,z6]),(0,[z10,z1,z757,z4,z5,z6]),(0,[z123,z91,z1,z3,z5,z40])],[(0,[z758,z10,z3,z4,z5,z6]),(0,[z1,z3,z759,z4,z5,z6])],[(0,[z135,z1,z3,z5,z95,z6]),(0,[z26,z72,z1,z3,z4,z5]),(0,[z10,z1,z402,z77,z5,z6])],[(0,[z253,z1,z3,z4,z5,z6]),(0,[z10,z1,z159,z4,z5,z516]),(0,[z10,z1,z760,z4,z5,z6]),(0,[z7,z1,z4,z5,z6,z62]),(0,[z761,z1,z3,z4,z5,z6]),(0,[z10,z1,z4,z6,z762,z138]),(0,[z10,z1,z3,z257,z6,z749]),(0,[z716,z10,z1,z3,z4,z6])],[(0,[z10,z1,z3,z4,z763,z6]),(0,[z0,z1,z3,z4,z349,z6]),(0,[z347,z1,z3,z77,z5,z6]),(0,[z1,z3,z764,z4,z5,z6]),(0,[z765,z1,z3,z4,z5,z6])],[(0,[z7,z1,z3,z169,z4,z5]),(0,[z296,z7,z26,z3,z4,z5]),(1,[z10,z747,z4,z5,z6]),(0,[z766,z1,z3,z4,z5,z6]),(1,[z10,z3,z4,z6,z767])]],
   [[(0,[z7,z1,z3,z4,z5,z615]),(0,[z7,z1,z3,z4,z5,z153]),(0,[z1,z3,z4,z5,z6,z768]),(0,[z232,z3,z4,z5,z95,z6]),(0,[z10,z3,z230,z4,z5,z6]),(0,[z10,z1,z86,z77,z5,z6]),(0,[z89,z10,z1,z4,z6,z138]),(0,[z13,z37,z530,z1,z3,z4])],[(0,[z10,z1,z3,z769,z5,z6]),(0,[z7,z1,z3,z770,z5,z6]),(0,[z10,z771,z3,z4,z5,z6])],[(0,[z312,z1,z159,z4,z5,z6])],[(0,[z253,z1,z159,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z772]),(0,[z10,z1,z3,z44,z212,z45])],[(0,[z10,z1,z4,z5,z6,z773]),(0,[z10,z1,z244,z736,z5,z6]),(0,[z10,z1,z3,z4,z5,z774]),(0,[z1,z3,z4,z5,z6,z775]),(0,[z10,z1,z3,z437,z44,z45])],[(0,[z1,z3,z134,z4,z5,z6]),(0,[z1,z3,z623,z160,z5,z6])],[(0,[z10,z1,z776,z4,z5,z6]),(0,[z72,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z777,z5,z6]),(0,[z435,z1,z3,z4,z460,z6]),(0,[z1,z3,z5,z6,z205,z182]),(0,[z778,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z779]),(0,[z53,z1,z59,z4,z5,z38]),(0,[z10,z59,z230,z4,z5,z38])],[(0,[z113,z1,z244,z4,z5,z6]),(0,[z7,z1,z780,z4,z5,z6]),(0,[z10,z1,z3,z781,z5,z6])]],
   [[(0,[z10,z1,z782,z4,z5,z6]),(0,[z10,z1,z244,z4,z5,z6]),(0,[z10,z1,z59,z4,z5,z575]),(0,[z10,z1,z188,z783,z5,z6]),(0,[z10,z3,z29,z109,z5,z6]),(0,[z10,z1,z3,z784,z5,z6]),(0,[z10,z1,z3,z4,z785,z6]),(0,[z786,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z787,z5,z6])],[(0,[z10,z788,z3,z4,z5,z6]),(0,[z26,z3,z4,z5,z95,z27]),(0,[z1,z35,z4,z36,z95,z6]),(0,[z789,z1,z3,z4,z5,z6]),(0,[z790,z1,z3,z4,z5,z6]),(0,[z12,z10,z1,z3,z44,z45])],[(0,[z7,z1,z3,z4,z346,z5]),(0,[z791,z1,z3,z4,z5,z6]),(0,[z10,z3,z29,z5,z6,z401]),(0,[z10,z3,z4,z31,z179,z6]),(0,[z10,z1,z3,z5,z792,z6]),(0,[z39,z3,z4,z5,z6,z205]),(0,[z530,z1,z793,z4,z5,z6])],[(0,[z113,z1,z332,z4,z5,z6]),(0,[z135,z113,z1,z3,z5,z6]),(0,[z10,z794,z3,z4,z5,z6]),(0,[z7,z1,z249,z4,z5,z6]),(0,[z10,z1,z3,z795,z5,z6]),(0,[z530,z1,z796,z4,z5,z6])],[(0,[z10,z1,z3,z4,z5,z797]),(0,[z10,z1,z798,z4,z5,z6])],[(0,[z10,z1,z3,z799,z5,z6]),(0,[z10,z1,z3,z800,z5,z6]),(0,[z1,z249,z4,z5,z95,z6]),(0,[z10,z1,z77,z801,z5,z6]),(0,[z1,z3,z331,z60,z5,z6])],[(0,[z10,z1,z3,z4,z5,z802]),(0,[z65,z1,z3,z5,z6,z205]),(0,[z296,z3,z4,z95,z6,z63]),(0,[z196,z1,z3,z148,z5,z6]),(0,[z10,z1,z3,z189,z5,z6]),(0,[z10,z1,z3,z5,z6,z803]),(0,[z804,z1,z3,z4,z5,z6])],[(0,[z1,z9,z3,z4,z5,z6]),(0,[z805,z10,z1,z3,z5,z6]),(0,[z10,z806,z3,z4,z5,z6]),(0,[z7,z8,z1,z3,z4,z5]),(0,[z1,z3,z4,z5,z95,z90]),(0,[z807,z1,z3,z4,z5,z6]),(0,[z10,z1,z4,z5,z808,z120])]],
   [[(0,[z181,z10,z1,z4,z5,z516]),(0,[z10,z429,z3,z270,z5,z6])],[(0,[z7,z1,z313,z3,z4,z5]),(0,[z10,z809,z3,z4,z5,z6]),(0,[z1,z449,z249,z4,z5,z6]),(0,[z1,z3,z118,z5,z95,z6]),(0,[z123,z10,z1,z3,z5,z234])],[(0,[z10,z1,z810,z3,z4,z5]),(0,[z191,z559,z3,z4,z5,z6]),(0,[z1,z159,z249,z4,z5,z6]),(0,[z10,z1,z811,z4,z5,z6]),(0,[z65,z1,z3,z5,z6,z182]),(0,[z1,z3,z4,z41,z5,z6]),(0,[z144,z1,z3,z271,z5,z6]),(0,[z144,z1,z3,z5,z6,z205]),(0,[z7,z1,z3,z320,z5,z6]),(0,[z1,z3,z4,z5,z6,z812]),(0,[z33,z1,z3,z5,z95,z6]),(0,[z10,z3,z4,z813,z5,z6]),(0,[z814,z1,z3,z4,z5,z6]),(0,[z10,z1,z35,z4,z36,z6]),(0,[z815,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z44,z45])],[(0,[z10,z1,z3,z816,z5,z6]),(0,[z10,z817,z3,z4,z5,z6]),(0,[z7,z818,z1,z3,z5,z6])],[(0,[z7,z1,z819,z4,z5,z6]),(0,[z7,z1,z3,z216,z5,z6]),(0,[z7,z1,z249,z4,z5,z153]),(0,[z10,z1,z4,z5,z731,z6])],[(0,[z10,z820,z3,z4,z5,z6]),(0,[z10,z1,z3,z5,z6,z821]),(0,[z7,z232,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z822]),(0,[z10,z70,z3,z813,z5,z6])],[(0,[z7,z702,z1,z3,z4,z5]),(0,[z1,z3,z4,z5,z6,z281]),(0,[z10,z3,z823,z4,z5,z6])],[(0,[z297,z0,z1,z3,z4,z5]),(0,[z10,z1,z3,z824,z5,z6]),(0,[z10,z1,z3,z4,z825,z6]),(0,[z10,z826,z3,z4,z5,z6]),(0,[z39,z10,z3,z4,z5,z6]),(0,[z170,z827,z1,z4,z5,z6]),(0,[z10,z1,z3,z5,z6,z828]),(0,[z10,z829,z3,z4,z5,z6])]],
   [[(0,[z10,z1,z3,z830,z5,z6]),(0,[z10,z1,z831,z4,z5,z6]),(0,[z79,z10,z3,z4,z5,z6]),(0,[z832,z10,z1,z4,z5,z6])],[(0,[z53,z1,z159,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z516]),(0,[z85,z1,z51,z5,z95,z6]),(0,[z833,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z834]),(0,[z10,z3,z4,z5,z835,z27]),(0,[z10,z1,z4,z5,z38,z480])],[(0,[z7,z70,z3,z29,z5,z6]),(0,[z7,z1,z3,z5,z6,z252]),(0,[z836,z10,z3,z4,z5,z6])],[(0,[z1,z3,z4,z5,z95,z6]),(0,[z10,z1,z3,z837,z5,z6]),(0,[z10,z19,z100,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z838]),(0,[z253,z232,z3,z4,z5,z6]),(0,[z10,z1,z3,z5,z6,z302]),(0,[z91,z3,z4,z5,z6,z81])],[(0,[z10,z1,z3,z839,z5,z6]),(0,[z1,z3,z4,z5,z95,z128]),(0,[z7,z245,z3,z4,z5,z6]),(0,[z840,z1,z3,z4,z5,z6]),(0,[z841,z1,z3,z4,z5,z6])],[(0,[z10,z1,z3,z842,z5,z6])],[(0,[z7,z1,z3,z4,z843,z6]),(0,[z7,z1,z3,z5,z212,z6]),(0,[z844,z10,z1,z4,z5,z6]),(0,[z71,z1,z3,z118,z5,z6]),(0,[z10,z620,z3,z29,z5,z6])],[(0,[z1,z3,z216,z5,z95,z6]),(0,[z170,z814,z1,z4,z5,z6]),(0,[z10,z1,z3,z845,z5,z6]),(0,[z1,z3,z4,z5,z846,z6])]],
   [[(0,[z105,z1,z3,z94,z5,z6]),(0,[z1,z3,z94,z25,z5,z6]),(0,[z10,z847,z3,z4,z5,z6]),(0,[z10,z3,z169,z4,z5,z32]),(0,[z10,z1,z4,z5,z6,z808])],[(1,[z1,z3,z4,z6,z848]),(0,[z373,z8,z3,z4,z5,z32])],[(0,[z1,z3,z4,z44,z95,z45]),(0,[z253,z245,z3,z4,z5,z6])],[(0,[z1,z159,z709,z4,z5,z6]),(0,[z67,z1,z3,z4,z6,z848]),(0,[z1,z3,z4,z116,z6,z848]),(0,[z7,z1,z244,z4,z5,z95]),(0,[z1,z3,z42,z5,z43,z95]),(0,[z10,z1,z3,z4,z5,z849]),(0,[z1,z3,z4,z5,z6,z850]),(0,[z851,z1,z3,z4,z5,z6])],[(0,[z10,z1,z3,z185,z6,z231]),(0,[z852,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z853,z6]),(0,[z10,z1,z3,z257,z80,z6]),(0,[z854,z1,z3,z4,z5,z6]),(0,[z855,z10,z1,z3,z5,z6]),(0,[z10,z1,z856,z3,z5,z6])],[(0,[z857,z1,z3,z4,z5,z6]),(0,[z1,z3,z858,z5,z95,z6]),(0,[z3,z4,z5,z95,z6,z81]),(0,[z147,z196,z100,z4,z5,z6]),(0,[z10,z1,z3,z859,z5,z6]),(0,[z299,z127,z10,z3,z5,z6]),(0,[z10,z1,z3,z4,z860,z5]),(0,[z10,z1,z3,z4,z5,z861]),(0,[z855,z14,z1,z3,z5,z6])],[(0,[z297,z222,z1,z3,z4,z5]),(0,[z113,z1,z188,z4,z5,z6]),(0,[z10,z1,z3,z862,z5,z6]),(0,[z146,z1,z3,z5,z95,z182])],[(0,[z10,z1,z188,z4,z5,z6]),(0,[z7,z1,z3,z863,z5,z6]),(0,[z7,z26,z3,z29,z4,z5]),(0,[z8,z852,z1,z3,z4,z5]),(0,[z293,z3,z4,z5,z6,z340]),(0,[z864,z1,z3,z4,z5,z6]),(0,[z10,z1,z865,z4,z5,z6]),(0,[z10,z1,z4,z5,z6,z866]),(0,[z10,z102,z3,z320,z31,z6])]],
   [[(0,[z10,z3,z4,z31,z6,z767]),(0,[z867,z1,z3,z4,z5,z6]),(0,[z868,z1,z3,z4,z5,z6])],[(0,[z1,z3,z869,z5,z95,z6]),(0,[z10,z102,z3,z56,z31,z6]),(0,[z72,z1,z3,z5,z6,z252])],[(0,[z10,z1,z3,z870,z5,z6]),(0,[z10,z1,z3,z871,z5,z6]),(0,[z10,z1,z3,z42,z5,z543]),(0,[z7,z1,z872,z4,z5,z6]),(0,[z10,z8,z378,z3,z4,z5]),(0,[z10,z873,z3,z4,z5,z6])],[(0,[z1,z3,z874,z5,z95,z6]),(0,[z10,z1,z3,z4,z5,z875]),(0,[z10,z3,z4,z5,z6,z835]),(0,[z10,z1,z3,z4,z5,z876])],[(0,[z678,z10,z1,z4,z5,z120]),(0,[z144,z1,z3,z160,z5,z6]),(0,[z126,z10,z1,z3,z546,z6]),(0,[z877,z10,z1,z3,z5,z6]),(0,[z1,z3,z837,z5,z95,z6]),(0,[z127,z10,z3,z5,z227,z6]),(0,[z10,z1,z3,z42,z5,z482]),(1,[z10,z1,z4,z6,z762])],[(0,[z10,z1,z3,z878,z4,z6]),(0,[z10,z1,z3,z5,z6,z879]),(0,[z7,z531,z1,z3,z4,z5]),(0,[z7,z1,z59,z4,z5,z38]),(0,[z10,z3,z29,z813,z5,z6]),(0,[z880,z10,z1,z3,z5,z6]),(0,[z10,z1,z3,z522,z5,z43])],[(0,[z65,z1,z3,z650,z5,z6]),(0,[z166,z1,z244,z4,z5,z6]),(0,[z10,z1,z3,z881,z5,z6]),(0,[z1,z882,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z883]),(0,[z10,z1,z3,z884,z5,z6]),(0,[z1,z3,z4,z5,z6,z885])],[(0,[z297,z105,z10,z1,z3,z5]),(0,[z192,z1,z94,z4,z5,z6]),(0,[z10,z886,z3,z4,z5,z6]),(0,[z10,z887,z3,z4,z5,z6]),(0,[z10,z1,z4,z801,z5,z6]),(0,[z888,z1,z3,z4,z5,z6])]],
   [[(0,[z10,z70,z410,z3,z5,z6]),(0,[z10,z1,z889,z3,z5,z6]),(0,[z0,z1,z188,z4,z116,z6]),(0,[z127,z10,z528,z3,z5,z6]),(0,[z10,z3,z4,z5,z32,z615]),(0,[z10,z8,z3,z4,z5,z32]),(0,[z72,z33,z1,z3,z5,z6]),(0,[z123,z39,z10,z3,z5,z40]),(0,[z10,z1,z3,z4,z5,z828]),(0,[z13,z716,z10,z1,z3,z4])],[(0,[z10,z1,z3,z5,z66,z40]),(0,[z39,z144,z10,z3,z5,z6]),(0,[z890,z1,z3,z4,z5,z6])],[(0,[z891,z10,z1,z3,z4,z5]),(0,[z7,z1,z3,z4,z5,z66]),(0,[z7,z1,z3,z42,z5,z43]),(0,[z880,z184,z1,z3,z5,z6]),(0,[z10,z1,z3,z4,z5,z835]),(0,[z892,z1,z3,z4,z5,z6]),(0,[z10,z893,z3,z4,z5,z6]),(0,[z46,z158,z1,z4,z5,z6])],[(0,[z123,z10,z3,z5,z81,z40])],[(0,[z113,z1,z242,z4,z5,z6]),(0,[z10,z1,z3,z5,z6,z182]),(0,[z894,z1,z3,z4,z5,z6]),(0,[z895,z1,z3,z4,z5,z6])],[(0,[z10,z1,z3,z60,z5,z6])],[(0,[z222,z105,z2,z3,z5,z6]),(0,[z10,z1,z364,z4,z5,z6]),(0,[z7,z1,z3,z896,z5,z6]),(0,[z897,z1,z3,z4,z5,z6]),(0,[z898,z1,z3,z4,z5,z6]),(0,[z26,z10,z3,z4,z5,z27]),(0,[z899,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z900,z5,z6])],[(0,[z297,z222,z2,z3,z4,z5]),(0,[z7,z1,z3,z4,z5,z115]),(0,[z901,z1,z3,z4,z5,z6]),(0,[z10,z1,z4,z902,z5,z6])]],
   [[(0,[z7,z105,z1,z3,z5,z6]),(0,[z67,z135,z1,z3,z6,z68]),(0,[z10,z1,z3,z903,z5,z6]),(0,[z123,z10,z1,z3,z5,z345])],[(0,[z1,z2,z364,z4,z5,z6]),(0,[z7,z174,z1,z3,z4,z5]),(0,[z10,z102,z3,z4,z618,z6]),(0,[z10,z1,z3,z5,z904,z6])],[(0,[z264,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z95,z221]),(0,[z1,z244,z4,z5,z95,z6]),(0,[z905,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z906]),(0,[z907,z1,z3,z4,z5,z6])],[(0,[z10,z1,z3,z4,z5,z908]),(0,[z10,z1,z909,z4,z5,z6]),(0,[z10,z1,z3,z910,z5,z6]),(0,[z1,z249,z4,z5,z6,z68]),(0,[z7,z3,z4,z5,z6,z81]),(0,[z147,z10,z100,z118,z5,z6])],[(0,[z385,z1,z94,z4,z5,z6]),(0,[z1,z3,z5,z95,z6,z258]),(0,[z10,z1,z3,z911,z5,z6]),(0,[z10,z3,z320,z5,z32,z6]),(0,[z10,z1,z3,z912,z5,z6]),(0,[z913,z1,z3,z4,z5,z6])],[(0,[z914,z10,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z95,z516]),(0,[z10,z1,z3,z915,z5,z6]),(0,[z500,z37,z10,z1,z3,z4])],[(0,[z916,z10,z1,z3,z4,z5]),(0,[z10,z1,z917,z4,z5,z6]),(0,[z844,z1,z4,z5,z95,z6]),(0,[z1,z3,z4,z918,z5,z6]),(0,[z53,z3,z230,z4,z5,z6])],[(0,[z1,z3,z327,z4,z5,z95]),(0,[z0,z1,z364,z4,z116,z6]),(0,[z79,z10,z3,z5,z212,z6])]],
   [[(0,[z105,z10,z1,z313,z3,z5]),(0,[z7,z1,z3,z287,z5,z6]),(0,[z919,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z109,z5,z6]),(0,[z1,z3,z920,z5,z95,z6])],[(0,[z10,z1,z921,z4,z5,z6]),(0,[z10,z1,z3,z922,z5,z6]),(0,[z10,z1,z3,z923,z5,z6]),(0,[z1,z3,z4,z333,z5,z95]),(0,[z7,z26,z449,z3,z4,z5]),(0,[z7,z1,z3,z118,z5,z6]),(0,[z1,z3,z4,z5,z924,z6]),(0,[z1,z4,z5,z95,z6,z62]),(0,[z10,z84,z309,z4,z5,z6]),(0,[z10,z88,z3,z29,z5,z6]),(0,[z10,z274,z3,z29,z5,z6]),(0,[z10,z3,z4,z5,z6,z767])],[(0,[z147,z71,z100,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z925]),(0,[z10,z1,z3,z4,z926,z6]),(1,[z10,z3,z813,z5,z6]),(0,[z126,z10,z1,z3,z6,z52])],[(0,[z10,z1,z3,z927,z5,z6]),(0,[z10,z1,z928,z4,z5,z6]),(0,[z929,z1,z3,z4,z5,z6])],[(0,[z1,z3,z160,z5,z6,z182]),(0,[z7,z26,z1,z3,z109,z5]),(0,[z655,z10,z1,z3,z6,z52])],[(0,[z10,z1,z3,z4,z5,z930]),(0,[z15,z3,z4,z5,z6,z340]),(0,[z10,z1,z3,z931,z5,z6]),(0,[z425,z1,z249,z4,z5,z6]),(0,[z7,z605,z1,z3,z4,z5]),(0,[z10,z1,z3,z5,z43,z199]),(0,[z932,z1,z3,z4,z5,z6])],[(0,[z10,z3,z4,z5,z6,z933]),(0,[z65,z1,z3,z16,z5,z6]),(0,[z10,z1,z3,z5,z6,z934]),(0,[z10,z1,z3,z935,z5,z6]),(0,[z429,z3,z331,z4,z5,z6])],[(0,[z7,z26,z127,z3,z4,z5]),(0,[z1,z3,z4,z5,z768,z153]),(0,[z89,z10,z1,z4,z371,z6])]],
   [[(0,[z247,z1,z94,z4,z5,z6]),(0,[z1,z159,z4,z5,z6,z117]),(0,[z7,z1,z3,z4,z936,z6]),(0,[z10,z1,z3,z148,z5,z6]),(0,[z1,z937,z3,z4,z5,z6])],[(0,[z10,z1,z3,z858,z5,z6]),(0,[z1,z86,z77,z5,z95,z6]),(0,[z1,z3,z5,z95,z6,z302]),(0,[z89,z10,z1,z4,z516,z138])],[(0,[z10,z1,z3,z5,z6,z938]),(0,[z144,z1,z306,z3,z5,z6]),(0,[z10,z939,z3,z4,z5,z6]),(0,[z1,z59,z4,z5,z38,z95]),(0,[z940,z10,z1,z4,z5,z6]),(0,[z10,z1,z3,z941,z5,z6])],[(1,[z1,z3,z752,z5,z6]),(0,[z1,z3,z4,z752,z5,z6]),(0,[z10,z8,z3,z4,z5,z835])],[(0,[z942,z10,z1,z3,z4,z6]),(0,[z10,z1,z943,z4,z5,z6]),(0,[z10,z1,z3,z5,z43,z218]),(0,[z10,z944,z3,z4,z5,z6]),(1,[z10,z1,z3,z5,z828]),(0,[z3,z4,z5,z6,z81,z205])],[(0,[z945,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z946,z6]),(0,[z10,z663,z3,z96,z5,z6]),(0,[z26,z10,z3,z4,z5,z266]),(0,[z10,z1,z3,z42,z5,z828]),(1,[z716,z10,z1,z3,z4]),(0,[z3,z4,z5,z374,z186,z6])],[(0,[z10,z3,z4,z5,z6,z947]),(0,[z10,z1,z744,z4,z5,z6]),(0,[z7,z147,z100,z4,z5,z6]),(0,[z10,z429,z3,z4,z5,z6]),(0,[z948,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z6,z848]),(0,[z127,z10,z3,z813,z5,z6]),(0,[z10,z102,z3,z4,z31,z6]),(0,[z10,z3,z949,z4,z5,z6]),(0,[z950,z1,z3,z4,z5,z6]),(0,[z46,z1,z3,z4,z44,z45]),(0,[z158,z10,z4,z5,z374,z6])]],
   [[],[(0,[z10,z1,z3,z5,z6,z258]),(0,[z1,z3,z4,z5,z95,z55]),(0,[z10,z1,z3,z4,z5,z768]),(0,[z158,z10,z1,z4,z5,z120])],[(0,[z65,z1,z3,z97,z5,z6]),(0,[z7,z26,z3,z4,z5,z27]),(0,[z951,z1,z3,z4,z5,z6]),(0,[z1,z3,z842,z5,z6,z281]),(0,[z1,z3,z4,z5,z952,z6])],[],[(0,[z10,z953,z3,z4,z5,z6]),(0,[z1,z3,z5,z95,z6,z328]),(0,[z10,z1,z3,z270,z5,z6]),(0,[z954,z1,z3,z4,z5,z6])],[(0,[z297,z1,z3,z94,z4,z5]),(0,[z7,z1,z3,z532,z5,z6]),(0,[z10,z1,z3,z4,z5,z955]),(0,[z89,z10,z1,z4,z90,z138]),(0,[z956,z10,z1,z3,z5,z6]),(0,[z79,z10,z3,z4,z44,z45])],[(0,[z10,z1,z3,z957,z5,z6]),(0,[z1,z3,z4,z5,z186,z6]),(0,[z958,z10,z1,z3,z5,z6]),(0,[z91,z39,z3,z4,z5,z6])],[(0,[z47,z1,z3,z271,z5,z6]),(0,[z7,z26,z3,z4,z31,z5]),(0,[z10,z99,z747,z4,z5,z6]),(0,[z959,z1,z3,z4,z5,z6]),(0,[z960,z1,z3,z4,z5,z6])]],
   [[(0,[z196,z1,z3,z4,z5,z6]),(0,[z7,z1,z233,z3,z5,z6]),(0,[z10,z1,z3,z961,z5,z6]),(0,[z7,z127,z3,z96,z5,z6]),(0,[z1,z3,z4,z962,z5,z6]),(0,[z158,z10,z1,z4,z5,z516]),(0,[z963,z1,z3,z4,z5,z6])],[(0,[z10,z1,z3,z4,z6,z848]),(0,[z10,z1,z3,z4,z964,z6])],[(0,[z965,z10,z1,z4,z5,z6]),(0,[z10,z1,z3,z283,z5,z6]),(0,[z7,z158,z1,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z966]),(0,[z967,z1,z3,z4,z5,z6])],[(0,[z10,z1,z4,z5,z6,z968]),(0,[z10,z84,z544,z4,z5,z6]),(0,[z26,z72,z3,z4,z5,z27]),(0,[z26,z3,z4,z5,z323,z27]),(0,[z10,z969,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z687,z45])],[(0,[z1,z3,z711,z5,z95,z6]),(0,[z10,z1,z3,z5,z6,z970]),(0,[z127,z10,z3,z354,z5,z6]),(0,[z10,z1,z971,z4,z5,z6]),(0,[z1,z972,z9,z3,z5,z6]),(0,[z39,z10,z3,z257,z5,z6])],[(0,[z222,z735,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z973]),(0,[z33,z1,z3,z5,z6,z323])],[(0,[z10,z1,z3,z974,z5,z6]),(0,[z10,z1,z3,z5,z975,z6]),(0,[z976,z1,z3,z4,z5,z6]),(0,[z10,z3,z4,z5,z374,z6]),(0,[z977,z10,z1,z3,z5,z6])],[(0,[z10,z1,z780,z4,z5,z6]),(0,[z113,z1,z159,z283,z5,z6]),(0,[z7,z1,z757,z4,z5,z6]),(0,[z1,z978,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z234]),(0,[z1,z3,z4,z5,z979,z6]),(0,[z299,z10,z1,z3,z5,z40]),(1,[z10,z1,z4,z5,z808])]],
   [[(0,[z10,z1,z3,z980,z5,z6]),(0,[z146,z1,z3,z4,z5,z95]),(0,[z39,z10,z3,z109,z5,z6])],[(0,[z10,z1,z3,z981,z5,z6]),(0,[z191,z1,z364,z4,z5,z6]),(0,[z65,z1,z3,z752,z5,z6]),(0,[z296,z7,z3,z4,z6,z63]),(0,[z982,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z983,z5,z6]),(0,[z984,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z808])],[(0,[z7,z1,z760,z4,z5,z6]),(0,[z1,z3,z5,z95,z6,z182]),(0,[z7,z1,z3,z4,z5,z268]),(0,[z146,z1,z9,z3,z4,z5]),(0,[z985,z10,z1,z3,z5,z6]),(0,[z1,z986,z3,z4,z5,z6])],[(0,[z10,z3,z4,z5,z6,z987]),(0,[z7,z1,z3,z4,z763,z6])],[(0,[z7,z33,z1,z3,z5,z6]),(0,[z147,z10,z100,z148,z5,z6]),(0,[z988,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z989,z5,z6]),(0,[z10,z1,z4,z5,z38,z808])],[(0,[z144,z1,z3,z752,z5,z6]),(0,[z7,z1,z86,z77,z5,z6]),(0,[z7,z3,z230,z4,z5,z6]),(0,[z10,z70,z3,z5,z6,z518]),(0,[z10,z1,z3,z990,z5,z6])],[(0,[z1,z3,z4,z5,z6,z323]),(0,[z10,z1,z3,z5,z6,z991]),(0,[z137,z224,z1,z3,z4,z6]),(0,[z1,z3,z4,z5,z6,z992]),(0,[z170,z10,z245,z4,z5,z6]),(0,[z3,z331,z230,z4,z5,z6])],[(0,[z192,z1,z249,z4,z5,z6]),(0,[z1,z3,z993,z5,z95,z6]),(0,[z10,z84,z4,z5,z6,z581]),(0,[z10,z3,z4,z5,z6,z994]),(0,[z995,z10,z3,z4,z5,z6])]],
   [[(0,[z1,z249,z4,z5,z49,z6]),(0,[z1,z3,z119,z5,z95,z6])],[(0,[z7,z1,z244,z736,z5,z6]),(0,[z146,z1,z3,z4,z5,z768]),(0,[z89,z1,z4,z95,z6,z138]),(0,[z1,z3,z270,z5,z95,z6]),(0,[z10,z1,z3,z5,z6,z996]),(0,[z10,z1,z3,z997,z5,z6]),(0,[z10,z1,z3,z5,z6,z328]),(0,[z10,z70,z3,z5,z6,z359]),(0,[z1,z3,z4,z5,z998,z6]),(0,[z10,z3,z4,z5,z6,z999]),(0,[z181,z1,z4,z5,z281,z120]),(0,[z79,z3,z4,z5,z186,z6])],[(0,[z1,z3,z331,z4,z5,z6]),(0,[z89,z196,z1,z4,z5,z6]),(0,[z10,z102,z3,z532,z31,z6]),(0,[z10,z1,z3,z5,z6,z746])],[(0,[z10,z1000,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z262]),(0,[z10,z1,z3,z119,z5,z90]),(0,[z1001,z1,z3,z4,z5,z6]),(0,[z10,z1,z59,z60,z5,z38])],[(0,[z170,z10,z84,z4,z5,z6]),(0,[z10,z1,z3,z56,z5,z6]),(0,[z10,z1,z3,z455,z185,z6]),(0,[z10,z1,z3,z216,z5,z6]),(0,[z10,z1002,z3,z4,z5,z6]),(0,[z1003,z1,z3,z4,z5,z6]),(0,[z123,z10,z1,z3,z5,z40])],[(0,[z7,z1,z3,z4,z5,z444]),(0,[z10,z1,z1004,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z526]),(0,[z7,z1,z244,z4,z5,z6]),(0,[z147,z100,z4,z5,z95,z6]),(0,[z3,z230,z4,z5,z95,z6]),(0,[z127,z10,z3,z109,z5,z6]),(0,[z1005,z1,z3,z4,z5,z6]),(0,[z1006,z1,z3,z4,z5,z6])],[(0,[z735,z2,z3,z4,z5,z6]),(0,[z347,z1,z3,z4,z5,z6]),(0,[z296,z10,z3,z4,z6,z767])],[(0,[z10,z1,z3,z1007,z5,z6]),(0,[z89,z7,z1,z4,z6,z138]),(0,[z13,z7,z37,z1,z3,z4]),(0,[z10,z1,z3,z5,z6,z1008]),(0,[z26,z10,z3,z189,z5,z27]),(0,[z10,z1,z3,z1009,z5,z6]),(0,[z10,z1,z3,z185,z6,z749])]],
   [[(0,[z7,z1,z3,z795,z5,z6]),(0,[z7,z794,z3,z4,z5,z6]),(0,[z10,z1,z1010,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1011]),(0,[z1,z59,z331,z4,z5,z38]),(0,[z158,z10,z1,z4,z5,z38]),(0,[z39,z10,z3,z5,z43,z6])],[(0,[z10,z1,z3,z4,z6,z762]),(0,[z10,z1,z4,z5,z6,z1012])],[(0,[z7,z1,z3,z4,z5,z543]),(0,[z560,z1,z3,z4,z5,z95]),(0,[z303,z1,z3,z97,z5,z6]),(0,[z1013,z10,z1,z3,z5,z6]),(0,[z1,z4,z5,z112,z95,z6]),(0,[z614,z10,z1,z51,z5,z6]),(0,[z10,z1,z3,z1014,z5,z6]),(0,[z10,z1,z4,z5,z112,z6]),(0,[z126,z10,z1,z3,z696,z6])],[(0,[z10,z1,z3,z4,z5,z1015]),(0,[z1016,z10,z1,z3,z5,z6]),(0,[z171,z1,z3,z4,z5,z95]),(0,[z10,z1,z3,z783,z5,z6]),(0,[z7,z1,z3,z5,z95,z182]),(0,[z7,z1,z3,z189,z5,z6]),(0,[z53,z1,z3,z60,z5,z6]),(0,[z10,z1,z3,z5,z1017,z6])],[(0,[z222,z2,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z482]),(0,[z10,z1,z3,z4,z1018,z6]),(0,[z10,z1,z3,z1019,z5,z6]),(0,[z10,z1,z4,z5,z38,z516]),(0,[z12,z1,z3,z5,z186,z6])],[(0,[z1,z188,z94,z4,z5,z6]),(0,[z1,z3,z25,z139,z5,z6]),(0,[z1,z3,z437,z5,z95,z6]),(0,[z1020,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z5,z1021,z6]),(0,[z10,z1,z3,z4,z6,z749])],[(0,[z7,z1,z3,z4,z5,z466]),(0,[z7,z1,z3,z25,z5,z6]),(0,[z7,z39,z3,z4,z5,z6]),(0,[z1022,z1,z3,z4,z5,z6]),(0,[z1023,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z5,z6,z1024])],[(0,[z10,z1,z3,z4,z1025,z5]),(0,[z10,z1026,z3,z4,z5,z6]),(0,[z7,z1,z35,z4,z36,z6]),(0,[z1,z3,z4,z5,z6,z1027]),(0,[z7,z1,z3,z4,z44,z45]),(0,[z39,z10,z3,z96,z5,z6]),(0,[z10,z1,z3,z119,z5,z6]),(0,[z1028,z1,z3,z4,z5,z6])]],
   [[(0,[z1,z3,z4,z5,z472,z95]),(0,[z192,z1,z709,z4,z5,z6]),(0,[z1,z3,z5,z95,z6,z938]),(0,[z26,z10,z3,z4,z5,z835]),(0,[z10,z1,z86,z801,z5,z6]),(0,[z10,z1,z4,z5,z6,z762]),(0,[z1029,z1,z3,z4,z5,z6])],[(0,[z158,z10,z1,z4,z5,z6])],[(0,[z10,z1,z747,z4,z5,z6]),(0,[z10,z1,z3,z1030,z5,z6]),(0,[z10,z1,z4,z5,z6,z1031]),(0,[z10,z1,z3,z4,z6,z767])],[(0,[z10,z1,z3,z5,z6,z1032]),(0,[z10,z1,z3,z1033,z5,z6]),(0,[z147,z10,z747,z4,z5,z6]),(0,[z1034,z1,z3,z4,z5,z6]),(0,[z85,z10,z1,z51,z5,z6]),(0,[z1035,z10,z1,z3,z5,z6])],[(0,[z297,z10,z1,z233,z3,z5]),(0,[z7,z1,z3,z4,z825,z6]),(0,[z10,z84,z99,z4,z5,z6]),(0,[z10,z1036,z1,z3,z5,z6]),(0,[z1037,z1,z3,z4,z5,z6]),(0,[z1035,z14,z1,z3,z5,z6])],[(0,[z7,z1,z831,z4,z5,z6]),(0,[z7,z26,z84,z3,z4,z5]),(0,[z1,z3,z4,z5,z1038,z6]),(0,[z348,z10,z1,z51,z5,z6]),(0,[z79,z158,z10,z4,z5,z6])],[(0,[z1,z735,z3,z4,z5,z6]),(0,[z10,z1,z1039,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1040]),(0,[z10,z1,z1041,z4,z5,z6]),(0,[z89,z10,z232,z4,z6,z138])],[(1,[z1,z709,z4,z5,z6]),(0,[z1,z3,z287,z5,z95,z6]),(0,[z7,z1042,z3,z4,z5,z6]),(0,[z1043,z1,z3,z4,z5,z6]),(0,[z26,z10,z3,z109,z5,z27]),(0,[z10,z1,z3,z257,z669,z6]),(0,[z1044,z10,z1,z3,z5,z6])]],
   [[(0,[z1,z3,z4,z5,z490,z95]),(0,[z7,z1,z3,z5,z6,z302]),(0,[z1045,z1,z3,z4,z5,z6]),(0,[z1046,z184,z1,z3,z5,z6])],[(0,[z105,z10,z1,z3,z5,z6]),(0,[z10,z1,z3,z4,z5,z1047]),(0,[z7,z1,z3,z4,z5,z493]),(0,[z10,z1,z244,z795,z5,z6]),(0,[z1,z3,z56,z5,z95,z6]),(0,[z1048,z1,z3,z4,z5,z6]),(0,[z10,z1,z583,z4,z5,z38])],[(0,[z10,z1,z3,z1049,z5,z6])],[(0,[z10,z1,z3,z752,z5,z6]),(0,[z1,z3,z4,z5,z1050,z6]),(0,[z10,z1,z3,z529,z6,z52])],[(0,[z65,z1,z249,z4,z5,z6]),(0,[z170,z10,z100,z4,z5,z6]),(0,[z127,z10,z3,z96,z5,z6]),(0,[z10,z429,z59,z4,z5,z38]),(0,[z10,z1,z3,z437,z5,z6])],[(0,[z7,z299,z1,z3,z4,z5]),(0,[z420,z10,z3,z4,z6,z63]),(0,[z219,z1,z3,z216,z5,z6]),(0,[z1,z3,z4,z5,z6,z1051]),(0,[z1052,z10,z3,z4,z5,z6]),(0,[z10,z1053,z3,z4,z5,z6])],[(0,[z89,z10,z1,z4,z6,z524]),(0,[z0,z1,z3,z4,z460,z6]),(0,[z7,z1,z3,z4,z5,z345]),(0,[z10,z1,z3,z4,z5,z90])],[(0,[z1,z3,z148,z5,z95,z6]),(0,[z8,z3,z4,z5,z32,z95]),(0,[z10,z1054,z3,z4,z5,z6])]],
   [[(0,[z222,z233,z2,z3,z5,z6]),(0,[z65,z39,z10,z3,z5,z6]),(0,[z10,z1,z3,z1055,z5,z6]),(0,[z8,z9,z3,z4,z5,z32])],[(0,[z10,z1,z3,z724,z5,z6]),(0,[z10,z1,z725,z4,z5,z6]),(0,[z53,z1,z244,z4,z5,z6]),(0,[z10,z1,z3,z5,z43,z828]),(0,[z158,z12,z10,z1,z5,z6])],[(0,[z1,z3,z4,z5,z95,z427]),(0,[z7,z1,z3,z4,z5,z352]),(0,[z1056,z10,z1,z4,z5,z6]),(0,[z1,z3,z25,z5,z409,z6]),(0,[z71,z1,z3,z148,z5,z6]),(0,[z1057,z1,z3,z4,z5,z6]),(0,[z26,z33,z10,z3,z5,z6]),(0,[z10,z232,z3,z216,z5,z6]),(0,[z10,z1,z59,z270,z5,z38]),(0,[z123,z10,z1,z3,z5,z828])],[(0,[z10,z1,z3,z4,z5,z1058]),(0,[z102,z3,z4,z31,z95,z6]),(0,[z10,z1,z3,z4,z6,z1059]),(0,[z1060,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z998,z516])],[(0,[z10,z1061,z3,z4,z5,z6]),(0,[z7,z1,z188,z4,z5,z6]),(0,[z1062,z1,z3,z4,z5,z6]),(0,[z1063,z1,z3,z4,z5,z6])],[(0,[z1,z3,z189,z5,z95,z6]),(0,[z10,z1,z1064,z4,z5,z6])],[(0,[z7,z26,z1,z244,z4,z5]),(0,[z7,z509,z1,z3,z4,z5]),(0,[z7,z12,z1,z3,z5,z6]),(0,[z10,z1,z3,z736,z5,z6]),(0,[z10,z1,z3,z1065,z5,z6]),(0,[z10,z1,z3,z216,z5,z516])],[(0,[z10,z1,z3,z5,z6,z1066]),(0,[z7,z26,z1,z249,z4,z5]),(0,[z10,z102,z3,z31,z6,z328]),(0,[z1067,z1,z3,z4,z5,z6])]],
   [[(1,[z735,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z360]),(0,[z10,z1,z1068,z3,z5,z6]),(0,[z219,z1,z3,z119,z5,z6])],[(0,[z1,z261,z94,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z363]),(0,[z1,z3,z5,z212,z95,z6]),(0,[z10,z747,z100,z4,z5,z6]),(0,[z1,z3,z4,z5,z1069,z6]),(0,[z10,z1,z3,z1070,z5,z6]),(1,[z10,z1,z3,z6,z749])],[(0,[z10,z1,z3,z4,z5,z6]),(0,[z531,z2,z3,z4,z5,z6]),(0,[z7,z293,z1,z3,z4,z5]),(0,[z253,z1,z188,z4,z5,z6]),(0,[z7,z181,z1,z4,z5,z120]),(0,[z1071,z1,z3,z4,z5,z6]),(0,[z1072,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z5,z6,z1073]),(0,[z53,z1,z3,z270,z5,z6]),(0,[z10,z1,z3,z257,z185,z6])],[(0,[z1,z3,z160,z752,z5,z6]),(0,[z1,z3,z4,z5,z6,z848]),(0,[z1,z3,z4,z5,z1074,z6]),(0,[z1075,z1,z3,z4,z5,z6])],[],[(0,[z1076,z10,z1,z3,z5,z6]),(0,[z10,z1,z3,z4,z5,z1077]),(0,[z7,z8,z3,z4,z5,z32]),(0,[z10,z1,z3,z1078,z5,z6]),(0,[z1,z3,z4,z5,z6,z1079]),(0,[z1080,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z257,z73,z6]),(0,[z10,z232,z3,z119,z5,z6])],[(0,[z65,z627,z1,z3,z5,z6]),(0,[z67,z1,z3,z4,z6,z68]),(0,[z123,z1,z3,z5,z95,z40]),(0,[z1081,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z1082,z5,z6])],[(0,[z10,z1,z3,z1083,z5,z6]),(0,[z7,z1,z3,z4,z5,z383]),(0,[z127,z10,z423,z3,z5,z6]),(0,[z1,z3,z4,z5,z95,z768]),(0,[z196,z1,z4,z36,z5,z6])]],
   [[(0,[z10,z1,z4,z5,z6,z62]),(1,[z10,z1,z801,z5,z6]),(0,[z1084,z1,z3,z4,z5,z6])],[(0,[z222,z449,z3,z4,z5,z6]),(0,[z7,z135,z1,z3,z5,z6]),(0,[z7,z1,z3,z5,z6,z182]),(0,[z531,z3,z4,z5,z136,z6]),(0,[z158,z1,z4,z5,z95,z6]),(0,[z10,z1,z3,z1085,z5,z6]),(0,[z347,z1,z86,z77,z5,z6]),(0,[z10,z1,z3,z119,z5,z516])],[(0,[z7,z1,z3,z60,z5,z6]),(0,[z1086,z1,z3,z4,z5,z6]),(0,[z10,z3,z4,z6,z767,z63]),(0,[z296,z10,z3,z4,z540,z6]),(0,[z10,z1,z3,z801,z5,z6])],[(0,[z0,z1,z3,z4,z116,z6]),(0,[z7,z1,z364,z4,z5,z6])],[(0,[z10,z1,z3,z4,z5,z1087]),(0,[z10,z1,z332,z77,z5,z6]),(0,[z10,z1,z3,z770,z5,z6]),(0,[z0,z1,z249,z4,z5,z6]),(0,[z146,z1,z3,z25,z5,z95]),(0,[z1,z3,z532,z5,z95,z6])],[(0,[z1,z3,z4,z5,z1088,z6])],[(0,[z170,z10,z1,z1070,z5,z6]),(0,[z10,z1,z4,z36,z190,z6])],[(0,[z297,z15,z1,z3,z4,z5]),(0,[z191,z131,z3,z4,z5,z6]),(0,[z170,z10,z1,z4,z5,z6]),(0,[z219,z1,z3,z4,z5,z90])]],
   [[(0,[z7,z1,z909,z4,z5,z6]),(0,[z10,z1089,z3,z4,z5,z6]),(0,[z10,z1,z59,z4,z5,z808]),(0,[z10,z3,z4,z1090,z5,z6]),(0,[z1,z3,z4,z44,z186,z45]),(0,[z158,z10,z1,z5,z212,z6])],[(0,[z126,z10,z1,z3,z6,z201]),(0,[z10,z1,z3,z5,z828,z40]),(0,[z46,z79,z3,z4,z5,z6])],[(0,[z7,z1,z3,z4,z5,z276]),(0,[z196,z1,z3,z118,z5,z6]),(0,[z1,z3,z1091,z4,z5,z6]),(0,[z123,z1,z3,z5,z205,z40])],[(0,[z7,z1,z3,z4,z5,z413]),(0,[z7,z26,z131,z3,z4,z5]),(0,[z7,z1,z917,z4,z5,z6]),(0,[z127,z3,z96,z5,z95,z6]),(0,[z10,z1,z3,z216,z5,z90]),(0,[z10,z3,z230,z60,z5,z6]),(0,[z1,z3,z4,z1092,z5,z6]),(0,[z716,z10,z1,z3,z4,z45])],[(0,[z303,z1,z249,z4,z5,z6]),(0,[z10,z232,z3,z4,z5,z90])],[(0,[z222,z313,z2,z3,z4,z5]),(0,[z191,z610,z3,z4,z5,z6]),(0,[z322,z1,z249,z4,z5,z6]),(0,[z7,z123,z1,z3,z5,z40]),(0,[z26,z33,z10,z3,z5,z27])],[(0,[z191,z15,z3,z4,z5,z6]),(0,[z10,z1,z249,z4,z5,z6]),(0,[z123,z10,z1,z3,z5,z587]),(0,[z10,z1,z3,z5,z1093,z6])],[(0,[z10,z1,z1094,z4,z5,z6]),(0,[z1,z1095,z3,z4,z5,z6]),(0,[z10,z1,z4,z1096,z5,z6])]],
   [[(0,[z7,z297,z1,z3,z4,z5]),(0,[z10,z1,z3,z5,z6,z1097]),(0,[z89,z253,z1,z4,z6,z138]),(0,[z1098,z1,z3,z4,z5,z6]),(0,[z10,z3,z4,z44,z374,z45])],[(0,[z1,z2,z249,z4,z5,z6]),(0,[z10,z1,z3,z1099,z5,z6]),(0,[z15,z735,z3,z4,z5,z6]),(0,[z65,z1,z3,z139,z5,z6]),(0,[z137,z1,z3,z4,z6,z68]),(0,[z7,z289,z1,z3,z4,z5]),(0,[z1,z3,z5,z95,z6,z1032]),(0,[z1,z3,z931,z5,z95,z6]),(0,[z10,z1100,z3,z4,z5,z6]),(0,[z1101,z1,z3,z4,z5,z6]),(0,[z46,z12,z1,z3,z5,z6]),(0,[z1102,z1,z3,z4,z5,z6])],[(0,[z10,z1,z3,z1103,z5,z6]),(0,[z10,z1,z3,z4,z5,z1104]),(0,[z1105,z10,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z430]),(0,[z1,z249,z271,z4,z5,z6]),(0,[z7,z8,z1,z244,z4,z5])],[(0,[z105,z1,z3,z5,z95,z6]),(0,[z219,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z1106,z5,z6]),(0,[z7,z8,z1,z249,z4,z5]),(0,[z1107,z1,z3,z4,z5,z6]),(0,[z1108,z1,z3,z4,z5,z6]),(0,[z10,z245,z3,z4,z5,z90]),(0,[z1,z3,z4,z5,z6,z1109]),(0,[z1,z3,z1110,z4,z5,z6])],[(0,[z10,z1,z313,z3,z4,z5]),(0,[z10,z1,z3,z5,z6,z1111]),(0,[z1,z3,z4,z5,z575,z95]),(0,[z1,z188,z4,z5,z95,z6]),(0,[z10,z1,z3,z1112,z5,z6]),(0,[z1,z3,z1113,z4,z5,z6]),(0,[z1114,z1,z3,z4,z5,z6])],[(0,[z7,z1,z3,z4,z5,z95]),(0,[z7,z1,z3,z148,z5,z6]),(0,[z10,z1,z3,z320,z5,z6]),(0,[z721,z10,z1,z3,z5,z6]),(0,[z1,z4,z5,z112,z186,z6])],[(0,[z7,z85,z1,z51,z5,z6]),(0,[z10,z818,z1,z3,z5,z6]),(0,[z245,z3,z4,z5,z95,z6]),(0,[z1,z3,z25,z5,z6,z117]),(0,[z1115,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z5,z6,z1116])],[(0,[z10,z1,z819,z4,z5,z6]),(0,[z1,z313,z3,z4,z5,z95]),(0,[z82,z1,z3,z4,z6,z68]),(0,[z65,z1,z3,z366,z5,z6]),(0,[z7,z1,z9,z3,z4,z5]),(0,[z1,z3,z109,z5,z95,z6]),(0,[z1,z3,z4,z5,z1117,z6]),(0,[z89,z219,z1,z4,z6,z138]),(0,[z10,z1,z3,z5,z6,z1118]),(0,[z10,z3,z4,z5,z1119,z6]),(0,[z46,z1,z4,z5,z112,z6])]],
   [[(0,[z297,z1,z3,z4,z5,z95]),(0,[z10,z1,z3,z1120,z5,z6]),(0,[z144,z1,z3,z25,z5,z6]),(0,[z1,z3,z824,z5,z95,z6]),(0,[z10,z232,z3,z4,z5,z6]),(0,[z10,z1,z3,z1121,z5,z6]),(0,[z10,z1,z3,z5,z6,z1122]),(0,[z10,z1,z4,z36,z6,z762]),(0,[z123,z39,z10,z3,z5,z6])],[(0,[z10,z1,z1123,z4,z5,z6]),(0,[z10,z1,z3,z4,z5,z1124]),(0,[z10,z1125,z3,z4,z5,z6]),(0,[z144,z1,z3,z361,z5,z6]),(0,[z7,z1,z943,z4,z5,z6]),(0,[z126,z7,z1,z3,z6,z52]),(0,[z1,z3,z25,z41,z5,z6]),(0,[z1126,z1,z3,z4,z5,z6])],[(0,[z10,z1,z233,z313,z3,z5]),(0,[z285,z1,z3,z4,z5,z6]),(0,[z1,z3,z25,z5,z504,z6]),(0,[z1,z3,z1127,z4,z5,z6]),(0,[z1,z1128,z3,z4,z5,z6]),(0,[z10,z1,z3,z1129,z5,z6]),(0,[z1130,z1,z3,z4,z5,z6]),(0,[z10,z1,z664,z77,z5,z6])],[(0,[z7,z429,z3,z4,z5,z6]),(0,[z10,z1,z3,z1131,z5,z6]),(0,[z1,z1132,z3,z4,z5,z6]),(0,[z10,z3,z1133,z4,z5,z6]),(0,[z1134,z1,z3,z4,z5,z6])],[(0,[z135,z1,z3,z94,z5,z6]),(0,[z1,z364,z4,z5,z95,z6]),(0,[z7,z102,z3,z4,z31,z6]),(0,[z1135,z10,z1,z3,z5,z6]),(0,[z84,z99,z4,z5,z95,z6]),(0,[z296,z184,z3,z4,z6,z63]),(0,[z10,z1,z3,z4,z5,z516]),(0,[z10,z1,z3,z5,z6,z1136])],[(0,[z1137,z10,z1,z3,z5,z6]),(0,[z7,z1,z3,z4,z5,z457]),(0,[z10,z1138,z3,z4,z5,z6]),(0,[z126,z1,z3,z95,z6,z52]),(0,[z10,z70,z3,z29,z5,z6]),(0,[z10,z1,z3,z5,z6,z252]),(0,[z79,z10,z4,z5,z112,z6]),(0,[z10,z4,z5,z112,z374,z6])],[(0,[z297,z10,z1,z3,z4,z5]),(0,[z10,z1,z370,z4,z36,z6]),(0,[z65,z1,z3,z386,z5,z6]),(0,[z113,z1,z709,z4,z5,z6]),(0,[z7,z1,z3,z5,z6,z258]),(0,[z1139,z10,z1,z3,z5,z6]),(0,[z7,z1,z3,z4,z5,z768]),(0,[z10,z1,z801,z51,z5,z6]),(0,[z158,z10,z1,z4,z44,z45]),(0,[z12,z10,z1,z5,z112,z6])],[(0,[z7,z1,z3,z4,z5,z338]),(0,[z10,z1,z709,z4,z5,z6]),(0,[z7,z806,z3,z4,z5,z6]),(0,[z7,z1,z344,z3,z4,z5]),(0,[z10,z245,z3,z4,z5,z6]),(1,[z10,z3,z4,z5,z835]),(0,[z1140,z10,z3,z4,z5,z6]),(0,[z39,z10,z3,z5,z6,z52]),(0,[z1,z1141,z3,z4,z5,z6])]],
   [[(0,[z827,z1,z3,z4,z5,z6])],[(0,[z312,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z4,z843,z6]),(0,[z7,z1,z3,z270,z5,z6]),(0,[z7,z1,z244,z4,z5,z153]),(0,[z48,z1,z3,z5,z6,z182]),(0,[z1142,z1,z3,z4,z5,z6]),(0,[z10,z102,z3,z4,z6,z767]),(0,[z10,z1,z579,z51,z5,z6]),(0,[z10,z1,z3,z5,z212,z6])],[(0,[z105,z113,z1,z3,z5,z6]),(0,[z1,z709,z94,z4,z5,z6]),(0,[z530,z1,z3,z4,z5,z6]),(0,[z1,z3,z25,z5,z95,z6]),(0,[z1143,z1,z3,z4,z5,z6]),(0,[z1144,z1,z3,z4,z5,z6])],[(0,[z10,z1,z188,z862,z5,z6]),(0,[z10,z1,z4,z36,z6,z442]),(0,[z1,z3,z5,z6,z252,z323])],[(0,[z10,z1,z1145,z4,z5,z6]),(0,[z10,z1,z3,z5,z608,z40]),(0,[z10,z1,z4,z44,z112,z45])],[(0,[z503,z1,z3,z4,z5,z6]),(0,[z89,z10,z1,z4,z176,z6]),(0,[z10,z1,z3,z813,z5,z6]),(0,[z1146,z10,z1,z4,z5,z6]),(0,[z181,z10,z1,z4,z5,z808])],[(0,[z10,z1,z3,z4,z5,z1147]),(0,[z1148,z1,z3,z4,z5,z6]),(0,[z87,z10,z3,z96,z5,z6]),(0,[z1,z3,z1149,z4,z5,z6]),(0,[z1046,z10,z1,z3,z5,z6])],[(0,[z297,z1,z3,z4,z5,z68]),(0,[z7,z1,z3,z283,z5,z6]),(0,[z10,z1,z3,z4,z5,z1150]),(0,[z170,z1,z4,z5,z95,z6]),(0,[z1151,z10,z1,z4,z5,z6])]],
   [[(0,[z1,z244,z94,z4,z5,z6]),(0,[z1,z261,z4,z5,z504,z6]),(0,[z1,z3,z60,z5,z95,z6]),(0,[z170,z10,z1,z1131,z5,z6])],[(0,[z10,z1,z3,z5,z6,z726]),(0,[z7,z1,z249,z4,z5,z95]),(0,[z1152,z1,z3,z4,z5,z6])],[(0,[z10,z1,z3,z863,z5,z6]),(0,[z1,z233,z3,z5,z95,z6]),(0,[z10,z1,z1153,z4,z5,z6]),(0,[z10,z1,z3,z1154,z5,z6]),(0,[z10,z1155,z3,z4,z5,z6]),(0,[z10,z3,z230,z270,z5,z6]),(0,[z1156,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z1157,z5,z6])],[(0,[z293,z297,z1,z3,z4,z5]),(0,[z67,z1,z3,z4,z49,z6]),(0,[z7,z1,z3,z5,z975,z6]),(0,[z7,z3,z4,z5,z374,z6]),(0,[z236,z1,z4,z5,z6,z117])],[(0,[z1158,z1,z3,z4,z5,z6]),(0,[z1,z3,z1159,z4,z5,z6]),(0,[z1160,z1,z3,z4,z5,z90])],[(0,[z10,z1,z3,z993,z5,z6]),(0,[z10,z1,z872,z4,z5,z6]),(0,[z1161,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z1162,z6])],[(0,[z373,z1,z3,z4,z5,z6]),(0,[z1163,z10,z1,z4,z5,z6]),(0,[z10,z1164,z3,z4,z5,z6]),(0,[z10,z1,z3,z1165,z5,z6]),(0,[z181,z10,z1,z4,z5,z120])],[(0,[z1,z3,z4,z5,z634,z95]),(0,[z10,z1,z3,z5,z6,z1166]),(0,[z7,z1,z3,z4,z5,z203]),(0,[z10,z1,z1167,z4,z5,z6]),(0,[z10,z1,z214,z77,z5,z6]),(0,[z10,z3,z4,z5,z32,z835]),(0,[z89,z10,z245,z4,z6,z138]),(0,[z10,z1,z3,z6,z749,z52])]],
   [[(0,[z10,z735,z3,z4,z5,z6]),(0,[z26,z10,z3,z5,z252,z27]),(0,[z85,z10,z1,z801,z5,z6]),(0,[z10,z1,z59,z4,z5,z38])],[(0,[z1168,z1,z3,z4,z5,z6]),(0,[z7,z79,z3,z4,z5,z6]),(0,[z10,z1,z3,z5,z6,z1169]),(0,[z10,z1,z3,z4,z5,z1170]),(0,[z219,z232,z3,z4,z5,z6]),(0,[z10,z3,z4,z5,z6,z1171]),(0,[z10,z1,z3,z185,z621,z6])],[(0,[z1098,z1,z3,z4,z5,z516])],[(0,[z1172,z1,z3,z4,z5,z6]),(0,[z10,z3,z813,z96,z5,z6]),(0,[z10,z1,z1173,z4,z5,z6])],[(0,[z1,z3,z4,z5,z1174,z6]),(0,[z1,z3,z257,z185,z95,z6]),(0,[z1175,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1176]),(0,[z1,z3,z4,z5,z1177,z90]),(0,[z12,z10,z1,z3,z5,z6]),(0,[z10,z1,z3,z42,z5,z389]),(0,[z1,z3,z5,z212,z186,z6])],[(0,[z1178,z10,z1,z3,z5,z6]),(0,[z10,z1,z3,z1179,z4,z5]),(0,[z113,z1,z3,z25,z5,z6]),(0,[z465,z449,z3,z4,z5,z6]),(0,[z312,z1,z249,z4,z5,z6]),(0,[z10,z3,z4,z5,z6,z1180]),(0,[z219,z1,z3,z4,z5,z516]),(0,[z10,z1,z3,z42,z5,z43])],[(0,[z10,z1,z3,z25,z5,z6]),(0,[z10,z1,z1181,z4,z5,z6]),(0,[z7,z1,z3,z5,z6,z328]),(0,[z296,z170,z10,z4,z6,z63]),(0,[z10,z1,z972,z3,z5,z6]),(0,[z1,z3,z1182,z4,z5,z6]),(0,[z13,z37,z14,z1,z3,z4])],[(0,[z10,z1183,z3,z4,z5,z6]),(0,[z46,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1184]),(0,[z3,z4,z5,z374,z95,z6]),(0,[z53,z429,z3,z4,z5,z6])]],
   [[(0,[z53,z1,z3,z4,z5,z6]),(0,[z1185,z10,z3,z4,z5,z6]),(0,[z425,z131,z3,z4,z5,z6]),(0,[z1160,z1,z3,z4,z5,z6]),(0,[z219,z245,z3,z4,z5,z6])],[(0,[z191,z1,z249,z4,z5,z6]),(0,[z10,z1,z3,z896,z5,z6]),(0,[z7,z170,z1,z4,z5,z6]),(0,[z7,z1,z3,z56,z5,z6]),(0,[z7,z26,z8,z3,z4,z5]),(0,[z1186,z1,z3,z4,z5,z6]),(0,[z10,z3,z4,z1187,z5,z6]),(0,[z1188,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z1189,z5,z6])],[(0,[z10,z1,z3,z1190,z5,z6]),(0,[z135,z10,z1,z3,z5,z6]),(0,[z10,z232,z3,z4,z5,z516]),(0,[z89,z10,z1,z4,z6,z762]),(0,[z10,z1,z3,z1191,z5,z6])],[(0,[z476,z2,z3,z4,z5,z6]),(0,[z10,z1,z94,z4,z5,z516]),(0,[z1,z3,z4,z116,z440,z6]),(0,[z147,z10,z245,z4,z5,z6]),(0,[z1192,z1,z3,z4,z5,z6])],[(0,[z71,z1,z3,z4,z5,z6]),(0,[z678,z1,z3,z4,z5,z95]),(0,[z10,z1,z3,z1193,z5,z6]),(0,[z10,z1,z3,z5,z6,z1194]),(0,[z7,z1135,z1,z3,z5,z6]),(0,[z33,z10,z3,z5,z32,z6]),(0,[z10,z245,z3,z216,z5,z6]),(0,[z158,z1,z4,z5,z186,z6]),(0,[z10,z3,z5,z212,z374,z6])],[(0,[z26,z10,z3,z4,z5,z587]),(0,[z296,z10,z4,z6,z62,z63]),(0,[z10,z1,z3,z5,z6,z1195]),(0,[z10,z1,z1196,z4,z5,z6]),(0,[z1197,z10,z1,z3,z5,z6])],[(0,[z7,z693,z1,z3,z4,z5]),(1,[z1,z3,z4,z5,z768]),(0,[z10,z1,z3,z1198,z5,z6]),(0,[z10,z3,z4,z5,z6,z81]),(0,[z10,z1199,z3,z4,z5,z6]),(0,[z10,z1200,z3,z4,z5,z6]),(0,[z1201,z10,z3,z4,z5,z6])],[(0,[z10,z1042,z3,z4,z5,z6]),(0,[z91,z1,z3,z4,z5,z6]),(0,[z1,z249,z160,z4,z5,z6]),(0,[z7,z1,z4,z5,z112,z6]),(0,[z10,z1,z4,z5,z1202,z6]),(0,[z1203,z1,z3,z4,z5,z6]),(0,[z1204,z1,z3,z4,z5,z6]),(0,[z253,z1,z3,z216,z5,z6]),(0,[z13,z37,z10,z1,z3,z4])]],
   [[(0,[z312,z1,z94,z4,z5,z6]),(0,[z1,z3,z4,z5,z1177,z6]),(0,[z10,z1,z3,z1205,z5,z6]),(0,[z1206,z1,z3,z4,z5,z6]),(0,[z10,z1,z3,z1207,z5,z6]),(0,[z1208,z10,z1,z3,z5,z6]),(0,[z181,z312,z1,z4,z5,z120]),(0,[z10,z1209,z3,z4,z5,z6])],[(0,[z253,z1,z94,z4,z5,z6]),(0,[z10,z1,z433,z51,z5,z6]),(0,[z435,z1,z249,z4,z5,z6]),(0,[z1,z3,z4,z226,z440,z6]),(0,[z1210,z1,z3,z4,z5,z6]),(0,[z10,z245,z3,z4,z5,z516]),(0,[z1,z3,z1211,z4,z5,z6])],[(0,[z10,z1,z1212,z4,z5,z6]),(0,[z113,z1,z159,z4,z5,z6]),(0,[z113,z1,z3,z287,z5,z6]),(0,[z10,z1,z3,z869,z5,z6]),(0,[z1213,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z1214,z6]),(0,[z10,z84,z747,z4,z5,z6]),(0,[z89,z10,z1,z216,z6,z138]),(0,[z10,z1,z3,z1215,z5,z6])],[(0,[z10,z1,z3,z5,z6,z1216]),(0,[z10,z1,z3,z287,z5,z6]),(0,[z10,z1,z3,z1217,z5,z6]),(0,[z10,z1,z3,z109,z5,z6]),(0,[z72,z8,z1,z3,z4,z5])],[(0,[z1,z3,z4,z6,z848,z68]),(0,[z7,z1026,z3,z4,z5,z6]),(0,[z7,z1,z3,z119,z5,z6]),(0,[z10,z1,z3,z118,z5,z6]),(0,[z253,z1,z3,z4,z5,z516])],[],[(0,[z10,z1,z3,z1218,z4,z5]),(0,[z10,z1,z3,z874,z5,z6]),(0,[z10,z1219,z3,z4,z5,z6]),(0,[z70,z3,z29,z5,z95,z6]),(0,[z1,z3,z25,z5,z6,z182]),(0,[z1220,z1,z3,z4,z5,z6]),(0,[z10,z3,z4,z5,z32,z262]),(0,[z1221,z1,z3,z4,z5,z6]),(0,[z1222,z10,z1,z3,z5,z6]),(0,[z10,z3,z4,z5,z1223,z6]),(0,[z46,z3,z4,z5,z374,z6])],[(0,[z10,z1,z3,z4,z5,z1224]),(0,[z1,z3,z4,z5,z6,z1225]),(0,[z10,z1226,z3,z4,z5,z6]),(0,[z10,z245,z3,z119,z5,z6]),(0,[z10,z1,z3,z1227,z5,z6]),(0,[z1,z3,z1228,z4,z5,z6])]],
   [[(0,[z113,z1,z159,z287,z5,z6]),(0,[z1,z3,z283,z5,z95,z6]),(0,[z665,z1,z3,z4,z5,z95]),(0,[z7,z26,z1,z3,z189,z5]),(0,[z1,z3,z4,z5,z6,z1229])],[(0,[z10,z1,z3,z1230,z5,z6]),(0,[z1013,z7,z1,z3,z5,z6]),(0,[z7,z84,z99,z4,z5,z6]),(0,[z1231,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1232]),(0,[z10,z1,z3,z1233,z5,z6])],[(0,[z7,z852,z1,z3,z4,z5]),(0,[z26,z10,z449,z3,z4,z5]),(0,[z39,z10,z3,z29,z5,z6]),(0,[z253,z1,z3,z119,z5,z6]),(0,[z1,z3,z1234,z4,z5,z6]),(0,[z716,z10,z1,z3,z4,z5]),(0,[z10,z1,z793,z4,z5,z6]),(0,[z10,z1,z3,z1235,z5,z6])],[(0,[z10,z1,z3,z4,z936,z6]),(0,[z7,z1,z1039,z4,z5,z6]),(0,[z1,z3,z5,z95,z6,z252]),(0,[z1,z3,z4,z5,z6,z1236]),(0,[z1237,z1,z3,z4,z5,z6]),(0,[z10,z1,z796,z4,z5,z6])],[(0,[z10,z1,z3,z920,z5,z6]),(0,[z1238,z1,z3,z4,z5,z6])],[(0,[z65,z1,z3,z41,z5,z6]),(0,[z10,z1,z3,z4,z5,z1239]),(0,[z1,z86,z134,z77,z5,z6]),(0,[z89,z10,z1,z119,z6,z138]),(0,[z10,z1,z35,z4,z6,z762]),(0,[z10,z1,z3,z44,z45,z302])],[(0,[z7,z1,z244,z795,z5,z6]),(0,[z7,z26,z3,z100,z4,z5]),(0,[z181,z1,z4,z5,z95,z120]),(0,[z347,z1,z3,z51,z5,z6])],[(0,[z10,z1,z3,z5,z6,z749])]]]

def SA : ℕ × List W → Bool := fun c => !inB2 8 256 bkA c

def SB : ℕ × List W → Bool := fun c => !inB2 8 256 bkB c

def parents : List (ℕ × List W) := expandN 0 (level0 8 rows)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem gf : allGoalFree 0 (level0 8 rows) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa0 : chunkB SA 2 ((parents.drop 0).take 1) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem paend : ((parents.drop 1)).isEmpty = true := by
  decide +kernel

theorem windowsA : windowsG (chunkB SA 2) parents 0 [1] = true :=
  windowsG_cons pa0 (windowsG_nil paend)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 521) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 521).take 523) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1044).take 222) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1266)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [521, 523, 222] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 103).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 103).take 101).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 204).take 52).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [103, 101, 52] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_nil pcend)))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 8) (nb1 := 256) (g2 := 8) (nb2 := 256) (by norm_num) gf windowsC windowsB windowsA

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem witness_ok : ∀ x : Fin 6 → Bool, Circuit.eval witness (List.ofFn x) = target x := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_ok : ∀ k : Fin 128, target (fun i => (rows.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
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
    change 10 ≤ s
    omega
  · refine ⟨C, ?_, size, computes⟩
    intro g mem
    obtain ⟨op, cap⟩ := fits g mem
    change g.op = .and ∨ g.op = .or ∨ g.op = .not at op
    exact ⟨op.elim Or.inl (fun h => h.elim Or.inr (fun eq => (hasNot ⟨g, mem, eq⟩).elim)), cap⟩

end PEqualNP.Outside.L_meta_88525

theorem PEqualNP.Outside.L_meta_88525 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008372928 * 2 ^ 32 + 4004169856) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008372928 * 2 ^ 32 + 4004169856) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_88525.solve