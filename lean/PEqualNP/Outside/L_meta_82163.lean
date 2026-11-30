import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_82163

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
  Nat.testBit (4008241384 * 2 ^ 32 + 3907578080) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x800071451628b171#64 ++ 0xff90f3cf3e79f3f3#64 : BitVec 128),
   (0x000704924a9254b4#64 ++ 0x7fef0cf3cf9e7cfc#64 : BitVec 128),
   (0x00b00a28a1450a0a#64 ++ 0xdfb00f3cf1e78f1f#64 : BitVec 128),
   (0x147bb03f01f80fc0#64 ++ 0x74fff03f01f80fe0#64 : BitVec 128),
   (0x097ddfc001ffe000#64 ++ 0x797fffc001fff000#64 : BitVec 128),
   (0x0e3eeffffc000000#64 ++ 0x6e7ffffffe000000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [11, 2]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [7, 14]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x0000000000000000 0xdf90030c30618313

def z1 : W := mkw 0x000704924a9254b4 0x7fef0cf3cf9e7cfc

def z2 : W := mkw 0x00b00a28a1450a0a 0xdfb00f3cf1e78f1f

def z3 : W := mkw 0x097ddfc001ffe000 0x797fffc001fff000

def z4 : W := mkw 0x0e3eeffffc000000 0x6e7ffffffe000000

def z5 : W := mkw 0x147bb03f01f80fc0 0x74fff03f01f80fe0

def z6 : W := mkw 0x800071451628b171 0x2000f0c30e1870e0

def z7 : W := mkw 0x0f7ffffffdffe000 0x7f7ffffffffff000

def z8 : W := mkw 0x800071451628b171 0xff90f3cf3e79f3f3

def z9 : W := mkw 0x000200124a0014b4 0x06800033ce000cfc

def z10 : W := mkw 0x083ccfc000000000 0x687fffc000000000

def z11 : W := mkw 0x0ebeeffffd450a0a 0xffffffffffe78f1f

def z12 : W := mkw 0x0003001200900480 0x204f0003001800e0

def z13 : W := mkw 0x144bb01700b805c0 0x204ff003001800e0

def z14 : W := mkw 0x944bf15716b8b5f1 0xffdff3cf3e79f3f3

def z15 : W := mkw 0x0602003ae8000000 0x00000030c0000000

def z16 : W := mkw 0x09045fc0002fe000 0x7910ffc0007ff000

def z17 : W := mkw 0x0602203ffe0014b4 0x0680003ffe000cfc

def z18 : W := mkw 0x00b00a28a1450a0a 0x80300f3cf1e78f0f

def z19 : W := mkw 0x147bb03f01f80fc0 0xfffff33f31f98ff3

def z20 : W := mkw 0x0079900001f80000 0x707ff00001f80000

def z21 : W := mkw 0x1d7fffff01ffefc0 0x7dffffff01ffffe0

def z22 : W := mkw 0x00b00a28a1450a0a 0x8010030c30618303

def z23 : W := mkw 0x14fbba3fa1fd0fca 0xffffff3ff1ff8fff

def z24 : W := mkw 0x0003001200900480 0x74ef003301980ce0

def z25 : W := mkw 0x000051400028a000 0x7910f3c00079f000

def z26 : W := mkw 0x094dd5c000bae000 0x204ff0c000187000

def z27 : W := mkw 0x1d7fbebf01ff4fc0 0x74fffc3f01fe0fe0

def z28 : W := mkw 0x0e3feffffc924000 0x7f7fffffff9e7000

def z29 : W := mkw 0x00b00a28a1450a0a 0x00200c30c1860c0c

def z30 : W := mkw 0x00010000029254b4 0x11800000019e7cfc

def z31 : W := mkw 0x008704924bd75ebe 0xffef0cf3cfffffff

def z32 : W := mkw 0x043aa03f00000000 0x647ff03f00000000

def z33 : W := mkw 0x1e7ffffffdf80fc0 0x7efffffffff80fe0

def z34 : W := mkw 0x083dcfc000924000 0x797fffc0019e7000

def z35 : W := mkw 0x094ddfc000bfe000 0x294fffc0001ff000

def z36 : W := mkw 0x0000614514000000 0x6e10f3cf3e000000

def z37 : W := mkw 0x00050480029254b4 0x79ef0cc0019e7cfc

def z38 : W := mkw 0x0000000000000000 0x5fa00c30c1860c1c

def z39 : W := mkw 0x000704924a9254b4 0x204f00c30e1870e0

def z40 : W := mkw 0x0a044fc0fe025034 0x0b000fc0fe06701c

def z41 : W := mkw 0x000555c000bae000 0x797fffc001fff000

def z42 : W := mkw 0x0000000000000000 0x0000000000000000

def z43 : W := mkw 0x800010000228b171 0x918000000079f3f3

def z44 : W := mkw 0x0000300500280140 0x7490f00f007803e0

def z45 : W := mkw 0x947bf17f17f8bff1 0xfffff3ff3ff9fff3

def z46 : W := mkw 0x800071451428a141 0xdf90f30c30618313

def z47 : W := mkw 0x0e0ee5d75c000000 0x6e6ffcf3ce000000

def z48 : W := mkw 0x0979db4001ffe000 0x1110f30001fff000

def z49 : W := mkw 0x0a3ccfc0fc000000 0x6a7fffc0fe000000

def z50 : W := mkw 0x1402203f00000fc0 0x0480003f00000fe0

def z51 : W := mkw 0x894df5c516baf171 0x204ff0c30e1870e0

def z52 : W := mkw 0x1efffffffdfd0fca 0xffffffffffff8fff

def z53 : W := mkw 0x9402203f16001ff1 0x8680003f3e000ff3

def z54 : W := mkw 0x80b07b6db76dbb7b 0xffb0ffffffffffff

def z55 : W := mkw 0x0f78fb6db56da000 0x0010f30c30618000

def z56 : W := mkw 0x093ccfc00007e000 0x697fffc00007f000

def z57 : W := mkw 0x1041100001f80fc0 0x1080000001f80fe0

def z58 : W := mkw 0x1478802801400a00 0x0000000000000000

def z59 : W := mkw 0x800775d75ebaf5f5 0xffffffffffffffff

def z60 : W := mkw 0x800775d75ebaf5f5 0xffdff3cf3e79f3f3

def z61 : W := mkw 0x0030302d01680b40 0x74b0f03f01f80fe0

def z62 : W := mkw 0x0079b00501f80140 0x74fff00f01f803e0

def z63 : W := mkw 0x09fddfe8a1ffea0a 0xfffffffcf1ffff1f

def z64 : W := mkw 0x094d848000924000 0x004f000000000000

def z65 : W := mkw 0x1d4ff5d700bae5c0 0x204ff0c3001870e0

def z66 : W := mkw 0x8a047fc5fe28b171 0xff90ffcffe79f3f3

def z67 : W := mkw 0x800030050228b171 0xf590f00f0079f3f3

def z68 : W := mkw 0x0141100001ffe000 0x1100000001fff000

def z69 : W := mkw 0x0003301700b805c0 0x74fff03f01f80fe0

def z70 : W := mkw 0x000704924a9254b4 0x6e6f0cf3ce1870e0

def z71 : W := mkw 0x147b803a01d00e80 0x006f003001800c00

def z72 : W := mkw 0x197ddfc001ffefc0 0x79ffffc001ffffe0

def z73 : W := mkw 0x0682203ffc000a0a 0x8680003ffe000f1f

def z74 : W := mkw 0x1071102801f80fc0 0x54b0003c01f80fe0

def z75 : W := mkw 0x0007049248924000 0x7f6f0cf3cf9e7000

def z76 : W := mkw 0x0e3eeffffe001030 0x7ffffffffe1870f0

def z77 : W := mkw 0x000665d75c000000 0x6e7ffffffe000000

def z78 : W := mkw 0x0f7fffd75dffe000 0x797fffc30ffff000

def z79 : W := mkw 0x0000000002001030 0x7f8000c30e1870f0

def z80 : W := mkw 0x0049900000b80000 0x204ff00000180000

def z81 : W := mkw 0x800714924abaf5f5 0xffef0cf3cfffffff

def z82 : W := mkw 0x0079d14001f8a000 0x797ff3c001f9f000

def z83 : W := mkw 0x097ddfc001ffe000 0x7ffffff0c1fffc1c

def z84 : W := mkw 0x097ddfc001ffe000 0x205ff3c00079f000

def z85 : W := mkw 0x097d8e8001d74000 0x006f0c0001860000

def z86 : W := mkw 0x0e3eeffffc000000 0x206ffcf3ce000000

def z87 : W := mkw 0x0978db40016da000 0x0010f30000618000

def z88 : W := mkw 0x09054fc00097e000 0x796f0fc0019ff000

def z89 : W := mkw 0x00800a00a005000a 0x8b000f00f007801f

def z90 : W := mkw 0x04baaa3fa1450a0a 0xffffff3ff1e78f1f

def z91 : W := mkw 0x1d7dffed01ffeb40 0x797fffcc01fff300

def z92 : W := mkw 0x080cc5c000000000 0x204ff0c000000000

def z93 : W := mkw 0x0e0ee5d75c000000 0x204ff0c30e000000

def z94 : W := mkw 0x9478f16d1568ab41 0x8010f30c30618303

def z95 : W := mkw 0x0030000001400000 0x5030000001e00000

def z96 : W := mkw 0x0080000001450a0a 0x9180000001e78f1f

def z97 : W := mkw 0x800041401600b031 0x8b0003c03e01f013

def z98 : W := mkw 0x1041100003fa5ff4 0x1180000001fe7ffc

def z99 : W := mkw 0x1478b02d01680b40 0x0010f00c00600300

def z100 : W := mkw 0x0005048000924000 0x796f0cc0019e7000

def z101 : W := mkw 0x1041100000b805c0 0x00000000001800e0

def z102 : W := mkw 0x1432203f01400fc0 0x54b0003f01e00fe0

def z103 : W := mkw 0x0e0ee5d75c000000 0x6e5ff3cf3e000000

def z104 : W := mkw 0x0000614514000000 0x0010f30c30000000

def z105 : W := mkw 0x0a040e80e8000000 0x00000c00c0000000

def z106 : W := mkw 0x0e3eeffffc000000 0x7fffffffff860c1c

def z107 : W := mkw 0x09fddfe8a1ffea0a 0xf97fffcc31fff303

def z108 : W := mkw 0x00800028a0000a0a 0x8680003cf0000f1f

def z109 : W := mkw 0x0e3feffffc900480 0x7effffffff980ce0

def z110 : W := mkw 0x0000614514000000 0xff90f3cf3e618313

def z111 : W := mkw 0x010000000007e000 0x010000000007f000

def z112 : W := mkw 0x0e066ffffc000000 0x0e000ffffe000000

def z113 : W := mkw 0x8a044fc0fe00b031 0x8b000fc0fe01f013

def z114 : W := mkw 0x0e388a28a0000000 0x0000000000000000

def z115 : W := mkw 0x8000300516281171 0xf690f00f3e7803f3

def z116 : W := mkw 0x097fdfd24bfff4b4 0x7ffffff3cffffcfc

def z117 : W := mkw 0x147fb4bf49fa4fc4 0x74fffc3fc1fe0fec

def z118 : W := mkw 0x00300a0001450000 0x59300f0001e78000

def z119 : W := mkw 0x883cffc51628b171 0xffffffcf3e79f3f3

def z120 : W := mkw 0x897dffc517fff171 0xffffffcf3ffff3f3

def z121 : W := mkw 0x000404804a025034 0x0b000cc0ce06701c

def z122 : W := mkw 0x147fb4bf4bfa5ff4 0x7ffffcffcffe7ffc

def z123 : W := mkw 0x0e3e8ebae8000000 0x006f0c30c0000000

def z124 : W := mkw 0x8e3efffffe28b171 0xfffffffffe79f3f3

def z125 : W := mkw 0x0e3eeffffc000000 0x205ff3cf3e000000

def z126 : W := mkw 0x0e3eeffffd450000 0x7f7fffffffe78000

def z127 : W := mkw 0x0030002801400a00 0x54b0003c01e00f00

def z128 : W := mkw 0x0033003a01d00e80 0x74ff003f01f80fe0

def z129 : W := mkw 0x80b07b6db56dab4b 0xdfb0ff3cf1e78f1f

def z130 : W := mkw 0x8000200516001171 0x8680000f3e0003f3

def z131 : W := mkw 0x1043101201f80fc0 0x74ef003301f80fe0

def z132 : W := mkw 0x144bb01700b805c0 0x74dff00f007803e0

def z133 : W := mkw 0x0e3eaebffc000000 0x066f0c3ffe000000

def z134 : W := mkw 0x000000004a001034 0x02000000ce00001c

def z135 : W := mkw 0x147bba3f01fd0fc0 0x7dffff3f01ff8fe0

def z136 : W := mkw 0x0e3ecffae8000000 0x687ffff0c0000000

def z137 : W := mkw 0x0000000000000000 0x4e200c30c0000000

def z138 : W := mkw 0x147bb03f01f80fc0 0x7ffffc3fc1fe0ffc

def z139 : W := mkw 0x083ccfe8a0000000 0x6e7ffffcf0000000

def z140 : W := mkw 0x00300a28a0000000 0x4e300f3cf0000000

def z141 : W := mkw 0x043ae17f14000000 0x6e7ff3ff3e000000

def z142 : W := mkw 0x144bb01700b805c0 0x74eff03301980ce0

def z143 : W := mkw 0x043aa03f01400a00 0x74fff03f01e00f00

def z144 : W := mkw 0x0004048048024004 0x00000c00c006000c

def z145 : W := mkw 0x800071451628b171 0xab00f3c33e19f0f3

def z146 : W := mkw 0x0e3cefedb4000000 0x687fffcc30000000

def z147 : W := mkw 0x14f8ba2da16d0b4a 0xdfb0ff3cf1e78f1f

def z148 : W := mkw 0x0f7ffffffcbae000 0x6e7ffffffe187000

def z149 : W := mkw 0x0a0445c05c000000 0x000000c00e000000

def z150 : W := mkw 0x147b803a01d00e80 0x54ff003c01e00f00

def z151 : W := mkw 0x000734974aba55f4 0x7ffffcffcffe7ffc

def z152 : W := mkw 0x0e3eefd75c000000 0x687fffc30e000000

def z153 : W := mkw 0x1e78fb6db5680b40 0x0010f30c30600300

def z154 : W := mkw 0x0e3feffffc924484 0x6e7fffffff860c0c

def z155 : W := mkw 0x8000200516001171 0xdf90030f3e6183f3

def z156 : W := mkw 0x0000000002001030 0xff9003cf3e79f3f3

def z157 : W := mkw 0x0006049248000000 0x6e6f0cf3ce000000

def z158 : W := mkw 0x0c3eefff00000000 0x6c7fffff00000000

def z159 : W := mkw 0x0007049248924484 0x006f0c30c1860c0c

def z160 : W := mkw 0x0000000000000000 0x9180000000618313

def z161 : W := mkw 0x0000000000000000 0x5f80000000000010

def z162 : W := mkw 0x0a044fc0fc000000 0x0a000fc0fe000000

def z163 : W := mkw 0x144bb03f00b80fc0 0x24cff03f00180fe0

def z164 : W := mkw 0x00360ebae8000000 0x6e7f0ffffe000000

def z165 : W := mkw 0x007b901201f80480 0x74fff03301f80ce0

def z166 : W := mkw 0x0e0fe5d75e9254b4 0x204ff0c30e1870e0

def z167 : W := mkw 0x09044fc00007e000 0x09000fc00007f000

def z168 : W := mkw 0x144b801200900480 0x004f000000000000

def z169 : W := mkw 0x8602203ffe001171 0x8680003ffe0003f3

def z170 : W := mkw 0x0602203ffc000000 0x0600003ffe000000

def z171 : W := mkw 0x800041401600b031 0xff8003c33e19f0f3

def z172 : W := mkw 0x09040e8000074000 0x00000c0000060000

def z173 : W := mkw 0x097ddfe801ffea00 0x7dfffffc01ffff00

def z174 : W := mkw 0x00300a28a1450000 0x5f300f3cf1e78000

def z175 : W := mkw 0x000755d24abaf4b4 0x7ffffff3cffffcfc

def z176 : W := mkw 0x014714924bfff4b4 0x7fef0cf3cffffcfc

def z177 : W := mkw 0x000704924a9254b4 0x74ef00f30f987ce0

def z178 : W := mkw 0x043fa4bf4a9254b4 0x7ffffcffcf9e7cfc

def z179 : W := mkw 0x14fbb03f01fd0fca 0xf5fff03f01ff8fff

def z180 : W := mkw 0x167bb03ffdf80fc0 0x76fff03ffff80fe0

def z181 : W := mkw 0x1402303f00280fc0 0x7490f03f00780fe0

def z182 : W := mkw 0x1041300501f80fc0 0x7490f00f01f80fe0

def z183 : W := mkw 0x0e3eeffffe0014b4 0x6efffffffe000cfc

def z184 : W := mkw 0x8ebeffffff6dbb7b 0xffffffffffffffff

def z185 : W := mkw 0x0000614514000000 0x2000f0c30e000000

def z186 : W := mkw 0x14fbba3fa1fd0fca 0x74fffc3fc1fe0fec

def z187 : W := mkw 0x80b02a2db7451b7b 0xdfb00f3fffe78fff

def z188 : W := mkw 0x000051400028a000 0x0010f30000618000

def z189 : W := mkw 0x0000000000000000 0xdfb00f3cf1e78f1f

def z190 : W := mkw 0x01711a0001ffe000 0x59300f0001fff000

def z191 : W := mkw 0x097ddfc000bae000 0x687fffc000187000

def z192 : W := mkw 0x9478f16d1768bb71 0xff90f3cf3e79f3f3

def z193 : W := mkw 0x00b70ebaebd75ebe 0xffff0fffffffffff

def z194 : W := mkw 0x0000300500280140 0x2000f003001800e0

def z195 : W := mkw 0x0000000000000000 0x5910030000618000

def z196 : W := mkw 0x147bba3fa1f80fc0 0x7effff3ff1f80fe0

def z197 : W := mkw 0x040aa01700000000 0x204ff00300000000

def z198 : W := mkw 0x094dd5c000bae000 0x796ffcc0019e7000

def z199 : W := mkw 0x0f3eeffffc07e000 0x6f7ffffffe07f000

def z200 : W := mkw 0x8e3eeffffe00b031 0xef7ffffffe01f013

def z201 : W := mkw 0x00300a28a0000000 0x00200c30c0000000

def z202 : W := mkw 0x09344fc00147e000 0x59300fc001e7f000

def z203 : W := mkw 0x0001000000924484 0x0000000001860c0c

def z204 : W := mkw 0x000200124a0014b4 0x5fa00c33cf860cfc

def z205 : W := mkw 0x097dd5c001fae000 0x707ff0c001f87000

def z206 : W := mkw 0x947bb03f17f81ff1 0xf6fff03f3ff80ff3

def z207 : W := mkw 0x00800028a0000a0a 0x8000000c30000303

def z208 : W := mkw 0x0001000000900480 0x1080000001980ce0

def z209 : W := mkw 0x8e0ef5d75e28b171 0x204ff0c30e1870e0

def z210 : W := mkw 0x800010000228b171 0xff8000c30e79f3f3

def z211 : W := mkw 0x0002001248000484 0x00000030c0000c0c

def z212 : W := mkw 0x0003001200900480 0x7fef0c33c19e0cfc

def z213 : W := mkw 0x043a803a00000000 0x006f003000000000

def z214 : W := mkw 0x147b903a01f80fc0 0x10ef003001f80fe0

def z215 : W := mkw 0x800071451628b171 0xa010f3cf3e79f3e3

def z216 : W := mkw 0x8001100002baf5f5 0x9180000001ffffff

def z217 : W := mkw 0x0030002800000000 0x4430003c00000000

def z218 : W := mkw 0x800010000228b171 0xdf90030c3079f3f3

def z219 : W := mkw 0x000704924a9254b4 0x7fcf00c30e1870f0

def z220 : W := mkw 0x09fddfe8a1ffea0a 0x797ffff0c1fffc0c

def z221 : W := mkw 0x000604924a0014b4 0x6eef0cf3ce000cfc

def z222 : W := mkw 0x8141100003fff171 0x9180000001fff3f3

def z223 : W := mkw 0x8000200516001171 0x000000030e0000e0

def z224 : W := mkw 0x0006049248000000 0x7fef0cf3cf860c1c

def z225 : W := mkw 0x0004048000000000 0x686f0cc000000000

def z226 : W := mkw 0x0000000001400a00 0x1080000001e00f00

def z227 : W := mkw 0x0000000000000000 0x54a0003001800c00

def z228 : W := mkw 0x14ffbebfebff5ffe 0xffffffffffffffff

def z229 : W := mkw 0x800071451628b171 0xffb0ffffffffffff

def z230 : W := mkw 0x00799a0001fd0000 0x797fff0001ff8000

def z231 : W := mkw 0x0b044fc0fc07e000 0x0b000fc0fe07f000

def z232 : W := mkw 0x000071450028a140 0x7d90f3cf0079f3e0

def z233 : W := mkw 0x0141100003fff4b4 0x1180000001fffcfc

def z234 : W := mkw 0x060220175c000000 0x000000030e000000

def z235 : W := mkw 0x1c7fffff01f80fc0 0x7cffffff01f80fe0

def z236 : W := mkw 0x0e38eb6db4000000 0x0010f30c30000000

def z237 : W := mkw 0x897dffc515ffe141 0xf97fffcc31fff303

def z238 : W := mkw 0x147fb4bf4bfa5ff4 0x74fff0ff0ff87fe0

def z239 : W := mkw 0x0ebeeffffd450a0a 0xee7ffffffe618303

def z240 : W := mkw 0x0005048000924000 0x7fef0cf0c19e7c1c

def z241 : W := mkw 0x000404804a025034 0x5fa00cf0cf867c1c

def z242 : W := mkw 0x000051400228b030 0x7f90f3c30e79f0f0

def z243 : W := mkw 0x0ffffffffdffea0a 0xffffffffffffff1f

def z244 : W := mkw 0x894df5c516baf171 0xffdff3cf3e79f3f3

def z245 : W := mkw 0x8141714517fff171 0xff90f3cf3ffff3f3

def z246 : W := mkw 0x1400202d00000b40 0x0000000c00000300

def z247 : W := mkw 0x09f8db68a16daa0a 0x8010f30c30618303

def z248 : W := mkw 0x0000100000280000 0x7010f00000780000

def z249 : W := mkw 0x0007049248924484 0x5fef0c30c1860c1c

def z250 : W := mkw 0x0838cb4000000000 0x0010f30000000000

def z251 : W := mkw 0x8e3efffffc28a141 0xee7ffffffe618303

def z252 : W := mkw 0x00b00a28a1450a0a 0x5fa00c30c1860c1c

def z253 : W := mkw 0x09844fc0a007e00a 0x8b000fc0f007f01f

def z254 : W := mkw 0x00800028a1450a0a 0x9780003cf1e78f1f

def z255 : W := mkw 0x094fd5d24abaf4b4 0x7feffcf3cf9e7cfc

def z256 : W := mkw 0x1479b02d01f80fc0 0x1090f00c01f80fe0

def z257 : W := mkw 0x800010000028a141 0x8000000000618303

def z258 : W := mkw 0x063aa03ffc000000 0x667ff03ffe000000

def z259 : W := mkw 0x00300a28a0000000 0xdfb00f3cf0618313

def z260 : W := mkw 0x094dd5c001ffe000 0x314ff0c001fff000

def z261 : W := mkw 0x0a344fe8fc000000 0x4e300ffcfe000000

def z262 : W := mkw 0x097ddfe8a1ffe000 0x7f7ffffcf1fff000

def z263 : W := mkw 0x800071451628b171 0x6e10f3cf3e1870e0

def z264 : W := mkw 0x8e3ffffffebaf5f5 0xffffffffffffffff

def z265 : W := mkw 0x00800028a0000a0a 0xdfa00c3cf1860f1f

def z266 : W := mkw 0x00306b6db4000000 0x6e30fffffe000000

def z267 : W := mkw 0x00b00a00a145000a 0xdb300f00f1e7801f

def z268 : W := mkw 0x147bb01701f805c0 0x707ff00301f800e0

def z269 : W := mkw 0x800061451600b031 0xef10f3cf3e01f013

def z270 : W := mkw 0x00800a00a005000a 0xdfa00f30f1878c1f

def z271 : W := mkw 0x000300124a9014b4 0x76ef0033cf980cfc

def z272 : W := mkw 0x1d7fdffa01ffee80 0x797ffff001fffc00

def z273 : W := mkw 0x1e4ff5d75cb805c0 0x204ff0c30e1800e0

def z274 : W := mkw 0x00b00a28a3451a3a 0xffb00fffffffffff

def z275 : W := mkw 0x0000614516001030 0x7f90f3cf3e1870f0

def z276 : W := mkw 0x0402203f00000000 0x0400003f00000000

def z277 : W := mkw 0x00b00a28a005000a 0xcf300f3cf007801f

def z278 : W := mkw 0x0e3feffffe9254b4 0x7fffffffff9e7cfc

def z279 : W := mkw 0x00b50ea8a1d74a0a 0xffff0ffcf1ffff1f

def z280 : W := mkw 0x0007049248924484 0x74ef0c33c19e0cec

def z281 : W := mkw 0x0600202db4000000 0x0000000c30000000

def z282 : W := mkw 0x147bb03f03f81ff0 0x7ffff0ff0ff87ff0

def z283 : W := mkw 0x00b30a3aa1d50e8a 0xffff0f3ff1ff8fff

def z284 : W := mkw 0x0000000000000000 0x5490000c00600300

def z285 : W := mkw 0x0ab44fe8fd450a0a 0xdfb00ffcffe78f1f

def z286 : W := mkw 0x00300a0001450000 0x00200c0001860000

def z287 : W := mkw 0x0005048000924000 0x204f00c000187000

def z288 : W := mkw 0x104714924bfa5ff4 0x7fef0cf3cffe7ffc

def z289 : W := mkw 0x0141100000bae000 0x0000000000187000

def z290 : W := mkw 0x01c1100001ffea0a 0x9180000001ffff1f

def z291 : W := mkw 0x0000300500280140 0x0010f00c00600300

def z292 : W := mkw 0x000404804a025034 0x000000c00e007000

def z293 : W := mkw 0x0079800001d00000 0x006f000001800000

def z294 : W := mkw 0x147b903a01f80e80 0x707ff03001f80c00

def z295 : W := mkw 0x09044fc04a07f034 0x0b000fc0ce07f01c

def z296 : W := mkw 0x1602203ffc000fc0 0x0680003ffe000fe0

def z297 : W := mkw 0x0000000000000000 0x74800003001800e0

def z298 : W := mkw 0x800071451428a141 0xf910f3cc3079f303

def z299 : W := mkw 0x80307b6db628b171 0xffb0fffffe79f3f3

def z300 : W := mkw 0x0ebeeffffc000a0a 0xeefffffffe000f1f

def z301 : W := mkw 0x10c1100001fd0fca 0x9180000001ff8fff

def z302 : W := mkw 0x0ebeeffffd450a0a 0x6e7fffffff860c0c

def z303 : W := mkw 0x090445c00002e000 0x000000c000007000

def z304 : W := mkw 0x09fddfc0a1ffe00a 0xfb7fffc0f1fff01f

def z305 : W := mkw 0x00b00a28a1450a0a 0x0000000000000000

def z306 : W := mkw 0x0eb8eb6db5450a0a 0x8010f30c30618303

def z307 : W := mkw 0x0e08e14514000000 0x0000f00000000000

def z308 : W := mkw 0x0e3cefedfc000000 0x0a10ffccfe000000

def z309 : W := mkw 0x000404804a025034 0x7f800cc3ce1e70fc

def z310 : W := mkw 0x097ddfc003fff4b4 0x79ffffc001fffcfc

def z311 : W := mkw 0x0ebe8ebae9450a0a 0x006f0c30c1860c0c

def z312 : W := mkw 0x14022017000005c0 0x00000003000000e0

def z313 : W := mkw 0x06322a3ffc000000 0x4e300f3ffe000000

def z314 : W := mkw 0x0000000002025034 0x010000000006701c

def z315 : W := mkw 0x1478b02d01680b40 0x7490f00f007803e0

def z316 : W := mkw 0x800220175e0015f5 0x8680003ffe000fff

def z317 : W := mkw 0x0000000001450000 0x1100000001e78000

def z318 : W := mkw 0x0179900001ffe000 0x717ff00001fff000

def z319 : W := mkw 0x0000000002001030 0x11800000001870f0

def z320 : W := mkw 0x0e3eeffffc000000 0x007fff3cf0000000

def z321 : W := mkw 0x00800a00a005000a 0x8000030030018003

def z322 : W := mkw 0x1e3eeffffc000fc0 0x6efffffffe000fe0

def z323 : W := mkw 0x800041401400a001 0x8000030030018003

def z324 : W := mkw 0x000041400000a000 0x090003c00001f000

def z325 : W := mkw 0x00b00a28a1450a0a 0x59300f30c1e78c0c

def z326 : W := mkw 0x9041714517f8bff1 0xff90f3cf3ff9fff3

def z327 : W := mkw 0x800071451428a141 0x8010f30c30618303

def z328 : W := mkw 0x1dffffffa1ffefca 0xfffffffff1ffffff

def z329 : W := mkw 0x800071451628b171 0x7910f3c30e79f0e0

def z330 : W := mkw 0x000504804a9254b4 0x1b800cc0cf9e7cfc

def z331 : W := mkw 0x097ddfc04bfff034 0x7b7fffc0cffff01c

def z332 : W := mkw 0x800051401628b031 0xfb10f3c03e79f013

def z333 : W := mkw 0x0a074fd2fe9254b4 0x7fef0ff3ff9e7cfc

def z334 : W := mkw 0x1d7fffff4bfffff4 0x7fffffffcffffffc

def z335 : W := mkw 0x147b803a01d00e80 0x74ef003301980ce0

def z336 : W := mkw 0x8e3eeffffe001171 0xeefffffffe0003f3

def z337 : W := mkw 0x0e3f8ebaea9254b4 0x7fef0cf3cf9e7cfc

def z338 : W := mkw 0x89fdffedb7fffb7b 0xffffffffffffffff

def z339 : W := mkw 0x00300a0001450000 0xdfb00f0c31e78313

def z340 : W := mkw 0x1478b02d01680b40 0x54b0f03c01e00f00

def z341 : W := mkw 0x0000200500000140 0x0480000f000003e0

def z342 : W := mkw 0x89044fc01607f031 0x8b000fc03e07f013

def z343 : W := mkw 0x1d7bfb7f01fdafc0 0x74fff33f01f98fe0

def z344 : W := mkw 0x0e0e849248000000 0x004f000000000000

def z345 : W := mkw 0x14f8ba2da16d0b4a 0x8010f30c30618303

def z346 : W := mkw 0x800041401600b031 0x000000c00e007000

def z347 : W := mkw 0x0080000001450a0a 0xdfa00c30c1e78f1f

def z348 : W := mkw 0x09fd8ea8a1d74a0a 0x006f0c30c1860c0c

def z349 : W := mkw 0x0000000002001030 0x068000030e0000f0

def z350 : W := mkw 0x083ccfc001450000 0x797fffc001e78000

def z351 : W := mkw 0x800445c05e02f035 0x8b000fc0fe07f01f

def z352 : W := mkw 0x8080202db6001b7b 0x8680003ffe000fff

def z353 : W := mkw 0x1448b00500280140 0x0000f00000000000

def z354 : W := mkw 0x00b00a28a1450a0a 0xdf90030c30618313

def z355 : W := mkw 0x800775d75ebaf5f5 0x7feffcf3cf9e7cfc

def z356 : W := mkw 0x043ea4bf48000000 0x6e7ffcffce000000

def z357 : W := mkw 0x800775d75ebaf5f5 0x204ff0c30e1870e0

def z358 : W := mkw 0x000051400028a000 0x2000f0c000187000

def z359 : W := mkw 0x0e7ffffffdf80000 0x7e7ffffffff80000

def z360 : W := mkw 0x00010000029254b4 0x7f8000c30f9e7cfc

def z361 : W := mkw 0x00370ebaea9254b4 0x7fff0fffff9e7cfc

def z362 : W := mkw 0x14fb8a3aa1d50e8a 0x006f0c30c1860c0c

def z363 : W := mkw 0x0f7ffffffffff4b4 0x7ffffffffffffcfc

def z364 : W := mkw 0x8e0ef5d75e28b171 0xffdff3cf3e79f3f3

def z365 : W := mkw 0x094dd5c000bae000 0x795ff3c00079f000

def z366 : W := mkw 0x000200124a0014b4 0x7f8000f3ce187cfc

def z367 : W := mkw 0x09004b400005a000 0x0000030000018000

def z368 : W := mkw 0x0001000000900000 0x706f000001980000

def z369 : W := mkw 0x0000000000000000 0x790000c000187000

def z370 : W := mkw 0x897ddfc003fff171 0xf9ffffc001fff3f3

def z371 : W := mkw 0x0a046fc5fc000000 0x6e10ffcffe000000

def z372 : W := mkw 0x80b07b6db76dbb7b 0xff90f3cf3e79f3f3

def z373 : W := mkw 0x147fb4bf01fa4fc0 0x7dfffcff01fe7fe0

def z374 : W := mkw 0x0a844fc0fc05000a 0x8b000fc0fe07801f

def z375 : W := mkw 0x14fbba3fa1fd0fca 0xf4fff33f31f98fe3

def z376 : W := mkw 0x0145148001ffe000 0x796f0cc001fff000

def z377 : W := mkw 0x000200124a0014b4 0x000000030e0000e0

def z378 : W := mkw 0x094fd5d24abaf4b4 0x204ff0c30e1870e0

def z379 : W := mkw 0x1403203f00900fc0 0x74ef003f01980fe0

def z380 : W := mkw 0x00b00a28a1450a0a 0xd4b0033c31e18f03

def z381 : W := mkw 0x0e38eb6db4000000 0x6e10f3cf3e000000

def z382 : W := mkw 0x097f8e924bd754b4 0x7fef0cf3cf9e7cfc

def z383 : W := mkw 0x000504804a925034 0x7b6f0cc0cf9e701c

def z384 : W := mkw 0x00b00a28a1450a0a 0x9190030c31e78f1f

def z385 : W := mkw 0x00300a2801450a00 0x5db00f3c01e78f00

def z386 : W := mkw 0x80b07b6db56dab4b 0x8010f30c30618303

def z387 : W := mkw 0x00300a28a1400a00 0x5eb00f3cf1e00f00

def z388 : W := mkw 0x0080000001450a0a 0x8000000000618303

def z389 : W := mkw 0x947ff5ff5ffafff5 0xffffffffffffffff

def z390 : W := mkw 0x0e3aeb7fb4000000 0x647ff33f30000000

def z391 : W := mkw 0x800071451428a141 0xf490f30f307983e3

def z392 : W := mkw 0x9041100003f8bff1 0x9180000001f9fff3

def z393 : W := mkw 0x000704924a9254b4 0x11ef0c30c19e7cfc

def z394 : W := mkw 0x144bb01701f80fc0 0x30cff00301f80fe0

def z395 : W := mkw 0x0e3eeffffd400a00 0x7effffffffe00f00

def z396 : W := mkw 0x0e3ee5ff5c000000 0x647ff0ff0e000000

def z397 : W := mkw 0x00b00a28a1450a0a 0x4e300f3cf1860c0c

def z398 : W := mkw 0x0000000000000000 0x6e0000c30e000000

def z399 : W := mkw 0x1482203fa0000fca 0x8680003ff0000fff

def z400 : W := mkw 0x0eb8eb6db5450a0a 0xdfb0ff3cf1e78f1f

def z401 : W := mkw 0x0e0eefd7fc000000 0x2a4fffc3fe000000

def z402 : W := mkw 0x0002001200000480 0x0480003300000ce0

def z403 : W := mkw 0x097fdfd249ffe484 0x797ffff0c1fffc0c

def z404 : W := mkw 0x1e7efffffd680b40 0x6e7ffffffe600300

def z405 : W := mkw 0x097d8e8001d74000 0x796f0cc0019e7000

def z406 : W := mkw 0x80801000036dbb7b 0x9180000001ffffff

def z407 : W := mkw 0x800475c55e2af175 0xff90ffcffe7ff3ff

def z408 : W := mkw 0x000604924a0254b4 0x0f800cf3ce067cfc

def z409 : W := mkw 0x000704924a9254b4 0x06ef0c33cf860cfc

def z410 : W := mkw 0x8079f14517f8b171 0xfffff3cf3ff9f3f3

def z411 : W := mkw 0x0978db40016da000 0x5930ff0001e78000

def z412 : W := mkw 0x0ebeeffffc05000a 0xef7ffffffe07801f

def z413 : W := mkw 0x947bf17f15f8afc1 0xf4fff33f31f98fe3

def z414 : W := mkw 0x0005048000924000 0x006f0c0001860000

def z415 : W := mkw 0x0e0ee5fffc000000 0x264ff0fffe000000

def z416 : W := mkw 0x00030012029254b4 0x75ef0033019e7cfc

def z417 : W := mkw 0x00800a00a005000a 0x00000c00c006000c

def z418 : W := mkw 0x00010000029254b4 0x5fa00c30c19e7cfc

def z419 : W := mkw 0x003704ba4bd25eb4 0x7fff0cffcffe7ffc

def z420 : W := mkw 0x0006049248000000 0x006f0c30c0000000

def z421 : W := mkw 0x0000300502281170 0x7f90f0cf0e7873f0

def z422 : W := mkw 0x00370e924bd754b4 0x7fff0ff3cffffcfc

def z423 : W := mkw 0x1402203f4a001ff4 0x0680003fce000ffc

def z424 : W := mkw 0x80807145176dbb7b 0xff90f3cf3fffffff

def z425 : W := mkw 0x143aa03f00000fc0 0x64fff03f00000fe0

def z426 : W := mkw 0x00b06b6db5450a0a 0xffb0ffffffe78f1f

def z427 : W := mkw 0x000051400028a000 0xff90f3cc3079f313

def z428 : W := mkw 0x800071451628b171 0xb180f0c30e79f3f3

def z429 : W := mkw 0x097cdfc0016da000 0x687fffc000618000

def z430 : W := mkw 0x000704924a9254b4 0xffff0fffffffffff

def z431 : W := mkw 0x0007049248924484 0x796f0cf0c19e7c0c

def z432 : W := mkw 0x800071451628b171 0x9190f30c3079f3f3

def z433 : W := mkw 0x097ddfc001ffe000 0x206ffcc0019e7000

def z434 : W := mkw 0x9402717f1628bff1 0xff90f3ff3e79fff3

def z435 : W := mkw 0x0f7f8ebae9d74000 0x006f0c30c1860000

def z436 : W := mkw 0x01f11a28a1ffea0a 0xdfb00f3cf1ffff1f

def z437 : W := mkw 0x0f7fdffae9ffe000 0x797ffff0c1fff000

def z438 : W := mkw 0x0004048048000000 0x0a000cc0ce000000

def z439 : W := mkw 0x083ecfd248000000 0x6e7ffff3ce000000

def z440 : W := mkw 0x8e3efffffe28b171 0x6e7ffffffe1870e0

def z441 : W := mkw 0x1479b02d01f80b40 0x707ff00c01f80300

def z442 : W := mkw 0x043ba03f00900480 0x74fff03f01980ce0

def z443 : W := mkw 0x0006049248000000 0x204f00c30e000000

def z444 : W := mkw 0x147ab03f01680fc0 0x0490f03f00600fe0

def z445 : W := mkw 0x097cdfc0016fe000 0x0910ffc00067f000

def z446 : W := mkw 0x097ddfc003fff030 0x7fffffc30ffff0f0

def z447 : W := mkw 0x09fddfc001ffea0a 0xf9ffffc001ffff1f

def z448 : W := mkw 0x00b00a28a1450a0a 0x8690033cf0618f1f

def z449 : W := mkw 0x1f7ffffffdffefc0 0x7fffffffffffffe0

def z450 : W := mkw 0x00b00a0001450a0a 0xd9b00f0001e78f1f

def z451 : W := mkw 0x800051401628b171 0x9b8003c03e79f3f3

def z452 : W := mkw 0x0002001200000000 0x646f003300000000

def z453 : W := mkw 0x157bb03f01ffefc0 0x75fff03f01ffffe0

def z454 : W := mkw 0x00b60ebae9450a0a 0xffff0fffffe78f1f

def z455 : W := mkw 0x0978db40016da000 0x7910f3c00079f000

def z456 : W := mkw 0x0079902801f80a00 0x74fff03c01f80f00

def z457 : W := mkw 0x14b22a3fa1450fca 0xdfb00f3ff1e78fff

def z458 : W := mkw 0x0030002801400a00 0xdfb0033c31e18f13

def z459 : W := mkw 0x14fbb03fa1f80fca 0xf6fff03ff1f80fff

def z460 : W := mkw 0x0e3eeffffc000000 0xfffffffffe618313

def z461 : W := mkw 0x00b00a28a0000a0a 0xceb00f3cf0000f1f

def z462 : W := mkw 0x00800a00a005000a 0xdf900f0cf067831f

def z463 : W := mkw 0x0007049248924484 0x6e6f0cf3cf860c0c

def z464 : W := mkw 0x800071451628b171 0xa680f0cf3e1873f3

def z465 : W := mkw 0x0007049248900480 0x7eef0cf3cf980ce0

def z466 : W := mkw 0x06b22a3ffd450a0a 0xdfb00f3fffe78f1f

def z467 : W := mkw 0x0000414000000000 0x6810f3c000000000

def z468 : W := mkw 0x060624bffc000000 0x6e6f0cfffe000000

def z469 : W := mkw 0x1d78fb6d016dab40 0x0010f30c00618300

def z470 : W := mkw 0x0e3eaebfe8000000 0x647ffc3fc0000000

def z471 : W := mkw 0x0003001200900480 0x006f003001800c00

def z472 : W := mkw 0x0f4ff5d75cbae000 0x204ff0c30e187000

def z473 : W := mkw 0x8000000002001171 0x80800000000003f3

def z474 : W := mkw 0x087ddfc001f80000 0x787fffc001f80000

def z475 : W := mkw 0x8978fb45156da141 0x8010f30c30618303

def z476 : W := mkw 0x1443303f01f80fc0 0x1480003f01f80fe0

def z477 : W := mkw 0x000704924a9254b4 0x0b6f0cf0cf867c1c

def z478 : W := mkw 0x94fbfb7fb7fdbffb 0xffffffffffffffff

def z479 : W := mkw 0x043ab03f00280140 0x74fff03f007803e0

def z480 : W := mkw 0x147fb4bf49f80fc0 0x7efffcffcff80fe0

def z481 : W := mkw 0x800061451600b171 0x8f8003cf3e01f3f3

def z482 : W := mkw 0x8001714516baf5f5 0xff90f3cf3fffffff

def z483 : W := mkw 0x00305b40016da000 0x7930ffc001fff000

def z484 : W := mkw 0x0948d1400028a000 0x0000f00000000000

def z485 : W := mkw 0x140724bf4a925ff4 0x7fef0cffcf9e7ffc

def z486 : W := mkw 0x00b70ebae9d74e8e 0x006f0c30c1860c0c

def z487 : W := mkw 0x1e7f8ebae9d00e80 0x006f0c30c1800c00

def z488 : W := mkw 0x0000000002001030 0x0b0000c00e007010

def z489 : W := mkw 0x1e7ff5ff5df80fc0 0x74fff0ff0ff80fe0

def z490 : W := mkw 0x0e3feffffe9254b4 0x6e7ffffffe1870e0

def z491 : W := mkw 0x0000002800000a00 0x0480003c00000f00

def z492 : W := mkw 0x8602717ffe28b171 0xff90f3fffe79f3f3

def z493 : W := mkw 0x083cdfc00028a000 0x797fffc00079f000

def z494 : W := mkw 0x00800000a000000a 0x82000000f000001f

def z495 : W := mkw 0x1000000000000fc0 0x0080000000000fe0

def z496 : W := mkw 0x147bb03f01f80fc0 0x205ff00f007803e0

def z497 : W := mkw 0x0030002801400a00 0x0020003001800c00

def z498 : W := mkw 0x0e38eb6db4000000 0x4e30ff3cf0000000

def z499 : W := mkw 0x0004048000024000 0x09000cc000067000

def z500 : W := mkw 0x00000a0000050000 0x09000f0000078000

def z501 : W := mkw 0x007f94924bfa54b4 0x7ffffcf3cffe7cfc

def z502 : W := mkw 0x147bf17f01f8afc0 0x7dfff3ff01f9ffe0

def z503 : W := mkw 0x000704924a9254b4 0x206f0cf3cf9e7cec

def z504 : W := mkw 0x01401000016da000 0x0000000000618000

def z505 : W := mkw 0x0e3aeb7ffc000000 0x0610f33ffe000000

def z506 : W := mkw 0x0438a02d00000000 0x0010f00c00000000

def z507 : W := mkw 0x800575c516baf171 0xffffffcf3ffff3f3

def z508 : W := mkw 0x09ffdffaebfffebe 0xffffffffffffffff

def z509 : W := mkw 0x0141514001ffe000 0x7910f3c001fff000

def z510 : W := mkw 0x0000000002001030 0x200000c30e1870e0

def z511 : W := mkw 0x0e3ecffafc000000 0x0a6f0ff0fe000000

def z512 : W := mkw 0x0e3f8ebae8924484 0x006f0c30c1860c0c

def z513 : W := mkw 0x0000714514280140 0x7e90f3cf3e7803e0

def z514 : W := mkw 0x843af17f1628b171 0xfffff3ff3e79f3f3

def z515 : W := mkw 0x800071451628b171 0x8b10f3cc3e61f313

def z516 : W := mkw 0x0000300500280140 0xff90f30f307983f3

def z517 : W := mkw 0x14fb8a3aa1d50e8a 0xdfff0f3cf1e78f1f

def z518 : W := mkw 0x00300a28a0000000 0x0010030c30000000

def z519 : W := mkw 0x097d9e8001ffe000 0x116f0c0001fff000

def z520 : W := mkw 0x0e3e8ebae8000000 0x4e7f0f3cf0000000

def z521 : W := mkw 0x000300124a9254b4 0x17800033cf9e7cfc

def z522 : W := mkw 0x0b7ddfc0fdffe000 0x7b7fffc0fffff000

def z523 : W := mkw 0x9d7fffff17fffff1 0xffffffff3ffffff3

def z524 : W := mkw 0x147bf17f15f80fc0 0x7efff3ff3ff80fe0

def z525 : W := mkw 0x00010000029254b4 0x00000000001870e0

def z526 : W := mkw 0x0000000000000000 0x00200c30c1860c0c

def z527 : W := mkw 0x0081000003d75ebe 0x9180000001ffffff

def z528 : W := mkw 0x0001000000924000 0x11000000019e7000

def z529 : W := mkw 0x09788a0001450000 0x0000000000000000

def z530 : W := mkw 0x00b03a2da16d0b4a 0xffb0ff3ff1ff8fff

def z531 : W := mkw 0x1d7ff5ff01faefc0 0x74fff0ff01f87fe0

def z532 : W := mkw 0x947bb03f03f8bff1 0xf5fff03f01f9fff3

def z533 : W := mkw 0x00b00a28a1450a0a 0x8b200f30f1878c1f

def z534 : W := mkw 0x043aaa3fa0000000 0x6e7fff3ff0000000

def z535 : W := mkw 0x0005048002925030 0x7fef0cc30f9e70f0

def z536 : W := mkw 0x8978fb45176db171 0xff90f3cf3e79f3f3

def z537 : W := mkw 0x000604924a025034 0x6f6f0cf3ce06701c

def z538 : W := mkw 0x800071451628b171 0x7f80f0c30e1870f0

def z539 : W := mkw 0x1079900001f80fc0 0x70fff00001f80fe0

def z540 : W := mkw 0x000604924a001030 0x7fef0cf3ce1870f0

def z541 : W := mkw 0x097dffc515ffe000 0x7f7fffcf3ffff000

def z542 : W := mkw 0x00b00028a1400a0a 0xd6b0003cf1e00f1f

def z543 : W := mkw 0x800675d75e28b171 0xfffffffffe79f3f3

def z544 : W := mkw 0x00f99a28a1fd0a0a 0xffffff3cf1ff8f1f

def z545 : W := mkw 0x0000100000280140 0x10800000007803e0

def z546 : W := mkw 0x0030002801400a00 0x5fb00c3cc1e60f1c

def z547 : W := mkw 0x1e7fbebfe9f80fc0 0x74fffc3fc1f80fe0

def z548 : W := mkw 0x00b00a28a1450a0a 0x54b00c3cc1e60f0c

def z549 : W := mkw 0x80804b40b605b03b 0x8b000fc0fe07f01f

def z550 : W := mkw 0x800071451428a141 0xee10f3cf3e618303

def z551 : W := mkw 0x0e0fe5d75e9254b4 0x7feffcf3cf9e7cfc

def z552 : W := mkw 0x89047fc5162ff171 0xff90ffcf3e7ff3f3

def z553 : W := mkw 0x00840e80ea07503e 0x8b000fc0fe07f01f

def z554 : W := mkw 0x08bccfe8a1450a0a 0xfffffffcf1e78f1f

def z555 : W := mkw 0x097dcfc001d7e000 0x096f0fc00187f000

def z556 : W := mkw 0x00b10a28a3d75ebe 0xdfb00f3cf1ffffff

def z557 : W := mkw 0x09b44fe8a147ea0a 0xdfb00ffcf1e7ff1f

def z558 : W := mkw 0x097dffc501ffe140 0x7dffffcf01fff3e0

def z559 : W := mkw 0x0000000000000000 0x0b000c00c006001c

def z560 : W := mkw 0x147bb03f00b805c0 0x647ff03f001800e0

def z561 : W := mkw 0x0a064fd2fc000000 0x6e6f0ff3fe000000

def z562 : W := mkw 0x047bb03f01f80000 0x747ff03f01f80000

def z563 : W := mkw 0x097d9e8001ff4000 0x707ffc0001fe0000

def z564 : W := mkw 0x00300a28a0000000 0x5fb00f3cf1860c1c

def z565 : W := mkw 0x144fb4974aba55f4 0x7feffcf3cf9e7cfc

def z566 : W := mkw 0x008000000005000a 0x810000000007801f

def z567 : W := mkw 0x0ebe8ebae9450a0a 0xdfff0f3cf1e78f1f

def z568 : W := mkw 0x00800028a0000a0a 0xdf90033cf0618f1f

def z569 : W := mkw 0x097ddfc001ffe000 0xffffffcc31fff313

def z570 : W := mkw 0x800071451428a141 0x0000f00000000000

def z571 : W := mkw 0x897ddfc017fff031 0xfb7fffc03ffff013

def z572 : W := mkw 0x097f8e9249d74484 0x006f0c30c1860c0c

def z573 : W := mkw 0x8000200516001171 0xff8000cf3e1873f3

def z574 : W := mkw 0x0000200500000000 0x6410f00f00000000

def z575 : W := mkw 0x0000414014000000 0x0a0003c03e000000

def z576 : W := mkw 0x8f7ffffffffff171 0xfffffffffffff3f3

def z577 : W := mkw 0x09455fc001ffe000 0x19000fc001fff000

def z578 : W := mkw 0x0030002801400a00 0x0010000c00600300

def z579 : W := mkw 0x00030012029014b0 0x7fef00f30f987cf0

def z580 : W := mkw 0x083cefc514000000 0x6e7fffcf3e000000

def z581 : W := mkw 0x1e7ffffffffa5ff4 0x7ffffffffffe7ffc

def z582 : W := mkw 0x0e3efffffc28a000 0x7f7ffffffe79f000

def z583 : W := mkw 0x147bb03f03fa5ff4 0x75fff03f01fe7ffc

def z584 : W := mkw 0x0038800000000000 0x607ff00000000000

def z585 : W := mkw 0x0007049200924480 0x7def0cf3019e7ce0

def z586 : W := mkw 0x0000000000000000 0x8b00030030018013

def z587 : W := mkw 0x09fd8ea8a1d74a0a 0xdfff0f3cf1e78f1f

def z588 : W := mkw 0x0080000001450a0a 0x0000000001860c0c

def z589 : W := mkw 0x800071451628b171 0x7490f0cf0e7873e0

def z590 : W := mkw 0x02000000fc000000 0x02000000fe000000

def z591 : W := mkw 0x1e7bfb7fb5f80fc0 0x74fff33f31f80fe0

def z592 : W := mkw 0x097dcfc001d74000 0x687fffc001860000

def z593 : W := mkw 0x800030051628b171 0x9780000f3e79f3f3

def z594 : W := mkw 0x1e7ffffffcb805c0 0x6e7ffffffe1800e0

def z595 : W := mkw 0x1040100001680b40 0x0000000000600300

def z596 : W := mkw 0x097fdfd201ffe480 0x7dfffff301fffce0

def z597 : W := mkw 0x800271575e28b5f5 0xff90f3fffe79ffff

def z598 : W := mkw 0x800745d25e92f4b5 0xffef0ff3ff9ffcff

def z599 : W := mkw 0x800071451628b171 0x8690f30f3e6183f3

def z600 : W := mkw 0x060724bffe9254b4 0x7fef0cffff9e7cfc

def z601 : W := mkw 0x147ba03f01d00fc0 0x04ef003f01800fe0

def z602 : W := mkw 0x80b77fffffffffff 0xffffffffffffffff

def z603 : W := mkw 0x000704924a9254b4 0x2b4f0cc3ce1e70fc

def z604 : W := mkw 0x147f84ba4bd25eb4 0x7fef0cf3cf9e7cfc

def z605 : W := mkw 0x00000a00a0000000 0x0a000f00f0000000

def z606 : W := mkw 0x944bf15716b8b5f1 0x204ff0c30e1870e0

def z607 : W := mkw 0x09f8db68a16daa0a 0xdfb0ff3cf1e78f1f

def z608 : W := mkw 0x00800028a0000a0a 0x00000030c0000c0c

def z609 : W := mkw 0x097fdfd249ffe000 0x7f7ffff3cffff000

def z610 : W := mkw 0x80807b45b62db17b 0xff90ffcffe7ff3ff

def z611 : W := mkw 0x897dffc517fff171 0x797fffc30ffff0e0

def z612 : W := mkw 0x147ab03f01680b40 0x647ff03f00600300

def z613 : W := mkw 0x000071451428a000 0x7f10f3cf3e79f000

def z614 : W := mkw 0x8003715716b8b5f1 0xfffff3ff3ff9fff3

def z615 : W := mkw 0x800041401600b031 0xdf9003cc3e61f313

def z616 : W := mkw 0x00b0002801450a0a 0xd5b0003c01e78f1f

def z617 : W := mkw 0x00b70ebaebd75ebe 0x7fef0cf3cf9e7cfc

def z618 : W := mkw 0x00000000020014b4 0x0080000000000cfc

def z619 : W := mkw 0x0000000000000000 0x1180000001860c1c

def z620 : W := mkw 0x8080716db628bb7b 0xff90f3fffe79ffff

def z621 : W := mkw 0x00300a0001450000 0x5fb00f30c1e78c1c

def z622 : W := mkw 0x00b00a28a1450a0a 0xd9300f0c31e78303

def z623 : W := mkw 0x1d7fffd701ffe5c0 0x797fffc301fff0e0

def z624 : W := mkw 0x1141100001ffefc0 0x1180000001ffffe0

def z625 : W := mkw 0x007d948001fa4000 0x797ffcc001fe7000

def z626 : W := mkw 0x0080000001450a0a 0xdf90030c31e78f1f

def z627 : W := mkw 0x00350e8001d74000 0x797f0fc001fff000

def z628 : W := mkw 0x8000000016001031 0x820000003e000013

def z629 : W := mkw 0x147f84ba49d24e84 0x006f0c30c1860c0c

def z630 : W := mkw 0x0002001248000000 0x06000033ce000000

def z631 : W := mkw 0x00b40ea8eb475a3e 0xdfb00ffcffe7ff1f

def z632 : W := mkw 0x10f11a28a1fd0fca 0xdfb00f3cf1ff8fff

def z633 : W := mkw 0x00b20a3aeb451ebe 0xdfb00f3fffe78fff

def z634 : W := mkw 0x0979db4001fda000 0x707ff30001f98000

def z635 : W := mkw 0x00b70ebae9d74e8e 0xdfff0f3cf1e78f1f

def z636 : W := mkw 0x147bb03f01f80fc0 0x206ff03301980ce0

def z637 : W := mkw 0x000010000028a000 0x110000000079f000

def z638 : W := mkw 0x097fdfd24bfff4b4 0x797fffc30ffff0e0

def z639 : W := mkw 0x147bb03f01f80fc0 0x007ff03c01e00f00

def z640 : W := mkw 0x0e3e8ebae8000000 0x6e6f0cf3ce000000

def z641 : W := mkw 0x0000000000000000 0x8680000c30000313

def z642 : W := mkw 0x0000000002001030 0x7fa00cf3cf9e7cfc

def z643 : W := mkw 0x083c8e8000000000 0x006f0c0000000000

def z644 : W := mkw 0x8e38fb6db428a141 0x8010f30c30618303

def z645 : W := mkw 0x0f7efffffd6da000 0x6e7ffffffe618000

def z646 : W := mkw 0x0080000000000a0a 0x8080000000000f1f

def z647 : W := mkw 0x144fb4974aba55f4 0x204ff0c30e1870e0

def z648 : W := mkw 0x083fcfd24a9254b4 0x7ffffff3cf9e7cfc

def z649 : W := mkw 0x8000614516001171 0xee90f3cf3e0003f3

def z650 : W := mkw 0x147ba03f01d00e80 0x647ff03f01800c00

def z651 : W := mkw 0x80b04b68b745ba3b 0xdfb00ffcffe7ff1f

def z652 : W := mkw 0x0078900001680000 0x0010f00000600000

def z653 : W := mkw 0x000765d75e9254b4 0x7fffffffff9e7cfc

def z654 : W := mkw 0x0000000000000000 0x59200c0001860000

def z655 : W := mkw 0x00000028a0000000 0x0600003cf0000000

def z656 : W := mkw 0x0141000001d74000 0x0000000001860000

def z657 : W := mkw 0x00300a0001450000 0x0010030000618000

def z658 : W := mkw 0x000704924a9254b4 0x31cf00c30f9e7cfc

def z659 : W := mkw 0x0000000000000000 0x06800030c0000c1c

def z660 : W := mkw 0x0f7dffedb5ffe000 0x797fffcc31fff000

def z661 : W := mkw 0x1d7f8eba01d74e80 0x006f0c3001860c00

def z662 : W := mkw 0x008704baea925ebe 0xffef0cffff9e7fff

def z663 : W := mkw 0x00300a0000000000 0x48300f0000000000

def z664 : W := mkw 0x097d8e8001d74000 0x597f0f0001e78000

def z665 : W := mkw 0x00870e92ea9754be 0xffef0ff3ff9ffcff

def z666 : W := mkw 0x800051400228b171 0xf990f3c00079f3f3

def z667 : W := mkw 0x09074fd24a97f4b4 0x7fef0ff3cf9ffcfc

def z668 : W := mkw 0x00b00a28a1450a0a 0x86a00c3cf1860f1f

def z669 : W := mkw 0x0602617ffc000000 0x6e10f3fffe000000

def z670 : W := mkw 0x0000000000000000 0x8010030c30618303

def z671 : W := mkw 0x800010000228b171 0x00000000001870e0

def z672 : W := mkw 0x0000000000000000 0x4e10030c30000000

def z673 : W := mkw 0x1e7feffffdd00e80 0x6e7fffffff800c00

def z674 : W := mkw 0x800000000200b031 0x810000000001f013

def z675 : W := mkw 0x80b01a28a36dbb7b 0xdfb00f3cf1ffffff

def z676 : W := mkw 0x0a004b40b4000000 0x0000030030000000

def z677 : W := mkw 0x00b00a28a1450a0a 0x91a00c30c1e78f1f

def z678 : W := mkw 0x8000200514000141 0x8000000c30000303

def z679 : W := mkw 0x897fffd75ffff5f5 0xffffffffffffffff

def z680 : W := mkw 0x0000200514000000 0x0600000f3e000000

def z681 : W := mkw 0x147bb03f4bf81ff4 0x76fff03fcff80ffc

def z682 : W := mkw 0x00b00a28a1450a0a 0xce300f3cf0618303

def z683 : W := mkw 0x80307b45176db171 0xffb0ffcf3ffff3f3

def z684 : W := mkw 0x00800a00a1450a0a 0x9b800f00f1e78f1f

def z685 : W := mkw 0x0d7fffff01ffe000 0x7d7fffff01fff000

def z686 : W := mkw 0x0082003aea001ebe 0x8680003ffe000fff

def z687 : W := mkw 0x00b00a28a1450a0a 0x8b100f0cf067831f

def z688 : W := mkw 0x0e3eeffffe025034 0x6f7ffffffe06701c

def z689 : W := mkw 0x00b05b68a16daa0a 0xffb0fffcf1ffff1f

def z690 : W := mkw 0x000704924a9254b4 0x796f0cc30f9e70e0

def z691 : W := mkw 0x00800a28a0050a0a 0x8f800f3cf0078f1f

def z692 : W := mkw 0x800724975e9255f5 0xffef0cffff9e7fff

def z693 : W := mkw 0x0ebfefffffd75ebe 0xffffffffffffffff

def z694 : W := mkw 0x000704924a9254b4 0x26cf00f3ce187cfc

def z695 : W := mkw 0x08044fc000000000 0x08000fc000000000

def z696 : W := mkw 0x0041100001f80000 0x1000000001f80000

def z697 : W := mkw 0x8030716d1768bb71 0xffb0f3ff3ff9fff3

def z698 : W := mkw 0x097ddfc001ffe000 0x007fff0001e78000

def z699 : W := mkw 0x947bf17f17f8bff1 0x74fff0ff0ff87fe0

def z700 : W := mkw 0x9e7ffffffff8bff1 0xfffffffffff9fff3

def z701 : W := mkw 0x8e38fb6db628b171 0xff90f3cf3e79f3f3

def z702 : W := mkw 0x0e3efffffc280140 0x7efffffffe7803e0

def z703 : W := mkw 0x0007049248924484 0x004f000000000000

def z704 : W := mkw 0x1402003a00000e80 0x0000003000000c00

def z705 : W := mkw 0x0f7feffffdd74000 0x6e7fffffff860000

def z706 : W := mkw 0x1041000001d00e80 0x0000000001800c00

def z707 : W := mkw 0x00b00a28a1450a0a 0xffb00f3ff1ff8fff

def z708 : W := mkw 0x0141100002baf4b4 0x11800000019e7cfc

def z709 : W := mkw 0x094ddfc000bfe000 0x204ffcc0001e7000

def z710 : W := mkw 0x097ddfc001ffe000 0x707ff3c001f9f000

def z711 : W := mkw 0x0e3eeffffd450000 0x7fffffffffe78c1c

def z712 : W := mkw 0x097ddfc001ffe484 0x797fffc001fffc0c

def z713 : W := mkw 0x8001100002b8b5f1 0x9180000001f9fff3

def z714 : W := mkw 0x14fbb03f01f80fca 0xf4fff03f01f80fff

def z715 : W := mkw 0x147bba1701fd05c0 0x797fff0301ff80e0

def z716 : W := mkw 0x80b07b6db76dbb7b 0x2020fcf3cf9e7cec

def z717 : W := mkw 0x0a0ccfc0fc000000 0x2a4fffc0fe000000

def z718 : W := mkw 0x147bb03f01f80fc0 0x7efffc3fc1f80fe0

def z719 : W := mkw 0x097dd5e801faea00 0x74fff0fc01f87f00

def z720 : W := mkw 0x040ea49748000000 0x6e6ffcf3ce000000

def z721 : W := mkw 0x0ebeeffffd450a0a 0xfeffffffffe18f03

def z722 : W := mkw 0x147bb03f01f80fc0 0x7efff33f31f80fe0

def z723 : W := mkw 0x040ea49748000000 0x204ff0c30e000000

def z724 : W := mkw 0x0e3eeffffc000000 0xffffffffffe78f1f

def z725 : W := mkw 0x8001100002baf5f5 0x918000000079f3f3

def z726 : W := mkw 0x144bb01701f80fc0 0x204ff003007803e0

def z727 : W := mkw 0x09cdd5e8a0baea0a 0xa6cff0fcf0187f1f

def z728 : W := mkw 0x8eb8fb6db56dab4b 0x8010f30c30618303

def z729 : W := mkw 0x0f3eeffffd47e000 0x7f7fffffffe7f000

def z730 : W := mkw 0x0402203f4a0014b4 0x0680003fce000cfc

def z731 : W := mkw 0x147bb03f00b805c0 0x74fff03f01980ce0

def z732 : W := mkw 0x147bb03f49f80fc0 0x76fff03fcff80fe0

def z733 : W := mkw 0x147bb03fa1f80fc0 0x76fff03ff1f80fe0

def z734 : W := mkw 0x157bba3f01ffefc0 0x7dffff3f01ffffe0

def z735 : W := mkw 0x087ddfc001fa4000 0x797fffc001fe7000

def z736 : W := mkw 0x800071451628b171 0xffb0fffffe79f3f3

def z737 : W := mkw 0x14f88a28a1450a0a 0xdfb00f3cf1e78f1f

def z738 : W := mkw 0x0e3eeffffc000000 0xef7ffffffe018013

def z739 : W := mkw 0x06baaa3ffd450a0a 0xffffff3fffe78f1f

def z740 : W := mkw 0x8a344fe8fe00b031 0xdfb00ffcfe61f313

def z741 : W := mkw 0x16fbb03ffdf80fca 0xf6fff03ffff80fff

def z742 : W := mkw 0x097ddfe8a1ffea00 0x7ffffffcf1ffff00

def z743 : W := mkw 0x144bb01700b805c0 0x646ff033001800e0

def z744 : W := mkw 0x89044fc00207f031 0x89000fc00007f013

def z745 : W := mkw 0x1d066fff0007efc0 0x0d800fff0007ffe0

def z746 : W := mkw 0x157bb03f01ff4fc0 0x74fff03f01fe0fe0

def z747 : W := mkw 0x1e3eeffffc000e80 0x6e7ffffffe000c00

def z748 : W := mkw 0x147bb03f01f80fc0 0x707ff00f01f803e0

def z749 : W := mkw 0x097ddfe8a1ffe000 0x797fffcc31fff000

def z750 : W := mkw 0x080ce5c514000000 0x6e5ff3cf3e000000

def z751 : W := mkw 0x1041100003f81ff0 0x1180000001f87ff0

def z752 : W := mkw 0x083cdfc0016da000 0x797fffc001fff000

def z753 : W := mkw 0x0e0ee5d75c000000 0x264ff0cf3e000000

def z754 : W := mkw 0x00b00a28a1450a0a 0x86b00f3cf1e78f1f

def z755 : W := mkw 0x06322a3ffe0014b4 0x5fb00f3fff860cfc

def z756 : W := mkw 0x144bb01700b80fc0 0x20cff00300180fe0

def z757 : W := mkw 0x0e3eeffffd400000 0x7e7fffffffe00000

def z758 : W := mkw 0x08044fc04a025034 0x0b000fc0ce06701c

def z759 : W := mkw 0x043aa03f00000000 0x6e7ff0ff0e000000

def z760 : W := mkw 0x0e3eeffffc000000 0x7f7ffffffe618000

def z761 : W := mkw 0x15fbb03f01ffefca 0xf5fff03f01ffffff

def z762 : W := mkw 0x0f3eeffffc05a000 0x6e7ffffffe018000

def z763 : W := mkw 0x043aa03f00000000 0x74fff03f001800e0

def z764 : W := mkw 0x1ebeeffffc000fca 0xeefffffffe000fff

def z765 : W := mkw 0x09fddfc001ffea0a 0x797fffc001fffc0c

def z766 : W := mkw 0x8041100003f8b171 0x9180000001f9f3f3

def z767 : W := mkw 0x094dd5c000bae000 0x314ff0c00079f000

def z768 : W := mkw 0x0ebeeffffd450a0a 0xef7fffffff878c1f

def z769 : W := mkw 0x947bc17a17d0beb1 0x8b6f03f03f81fc13

def z770 : W := mkw 0x1e0ee5ff5c000fc0 0x24cff0ff0e000fe0

def z771 : W := mkw 0x00366ffffc000000 0x6e7ffffffe000000

def z772 : W := mkw 0x0e0eeffffc000000 0x2e4ffffffe000000

def z773 : W := mkw 0x8081100003ffffff 0x9180000001ffffff

def z774 : W := mkw 0x144bb03f00b80fc0 0x204ff00f001803e0

def z775 : W := mkw 0x097ddfc001ffe000 0x204ff0c000187000

def z776 : W := mkw 0x0b7ddfe8fdffe000 0x7f7ffffcfffff000

def z777 : W := mkw 0x167bba3ffdf80fc0 0x7effff3ffff80fe0

def z778 : W := mkw 0x10f11a28a3ff5ffe 0xdfb00f3cf1ffffff

def z779 : W := mkw 0x0e3eeffffc000000 0x204ff0c30e000000

def z780 : W := mkw 0x09844fc0ea07f03e 0x8b000fc0fe07f01f

def z781 : W := mkw 0x097ddfc001ffe000 0x316ffcc001fff000

def z782 : W := mkw 0x14baaa3fa1450fca 0xffffff3ff1e78fff

def z783 : W := mkw 0x800071451628b171 0xb190f3cf3e79f3f3

def z784 : W := mkw 0x800071451628b171 0xf490f3cf3e79f3e3

def z785 : W := mkw 0x0ebeeffffc05000a 0xfffffffffe67831f

def z786 : W := mkw 0x0ebeeffffc000a0a 0x6e7ffffffe000c0c

def z787 : W := mkw 0x1041100002ba55f4 0x11800000019e7cfc

def z788 : W := mkw 0x007b9a1201fd0480 0x7fffff33c1ff8cfc

def z789 : W := mkw 0x0005148000ba4000 0x797ffcc001fe7000

def z790 : W := mkw 0x097ddfc001ffe000 0x295fffc0007ff000

def z791 : W := mkw 0x000704924a9254b4 0x7fff0ff3cffffcfc

def z792 : W := mkw 0x147bb03f00b805c0 0x74fff03f007803e0

def z793 : W := mkw 0x0b4dd5c05cbae000 0x204ff0c00e187000

def z794 : W := mkw 0x0079900001f80000 0x74fff00301f800e0

def z795 : W := mkw 0x000704924a9254b4 0x7fff0fffff9e7cfc

def z796 : W := mkw 0x097ddfc000bae000 0x797fffc00079f000

def z797 : W := mkw 0x0ebeeffffd450a0a 0x7f7fffffffe78c0c

def z798 : W := mkw 0x8ab44fe8ff45ba3b 0xdfb00ffcffe7ff1f

def z799 : W := mkw 0x1e7eeffffd400a00 0x6e7ffffffe000000

def z800 : W := mkw 0x007b901201f80480 0x707ff00301f800e0

def z801 : W := mkw 0x014555c001ffe000 0x797fffc001fff000

def z802 : W := mkw 0x0e3eeffffc000000 0x687ffff3ce000000

def z803 : W := mkw 0x083dcfc001d74000 0x797fffc001fff000

def z804 : W := mkw 0x0e0ee5d75c000000 0x206ffcf3ce000000

def z805 : W := mkw 0x90f11a28a3fdbffb 0xdfb00f3cf1ffffff

def z806 : W := mkw 0x14fbb03f01fd0fca 0xf4fff03f01f98fe3

def z807 : W := mkw 0x097dd5c001ffe000 0x717ff0c001fff000

def z808 : W := mkw 0x0079900001f80140 0x70fff00001f803e0

def z809 : W := mkw 0x09344fc04b47f034 0x5fb00ff0cfe7fc1c

def z810 : W := mkw 0x097d9e8001ff4000 0x797ffcc001fe7000

def z811 : W := mkw 0x004b901200b80480 0x74eff03301980ce0

def z812 : W := mkw 0x01799a0001ffe000 0x797fff0001fff000

def z813 : W := mkw 0x043ba03f00900480 0x647ff03f001800e0

def z814 : W := mkw 0x944ff5d75ebaf5f5 0x204ff0c30e1870e0

def z815 : W := mkw 0x094dd5c000bae000 0x206ffcc0019e7000

def z816 : W := mkw 0x043aeb7fb4000000 0x6e7ffffffe000000

def z817 : W := mkw 0x0141100003fff4b4 0x1100000001fff0e0

def z818 : W := mkw 0x1041100003f81ff4 0x1080000001f80ffc

def z819 : W := mkw 0x0003301700b805c0 0x204ff003001800e0

def z820 : W := mkw 0x0e8eefd7fc05000a 0xab4fffc3fe07801f

def z821 : W := mkw 0x083cefc515450000 0xffffffcf3fe78313

def z822 : W := mkw 0x0a0cc5c05c000000 0x204ff0c00e000000

def z823 : W := mkw 0x14fbb03f01fd0fca 0xfffffc3fc1ff8fff

def z824 : W := mkw 0x0a044fc0fe001030 0x0b000fc0fe007010

def z825 : W := mkw 0x080cd5c00028a000 0x204ff0c000187000

def z826 : W := mkw 0x097ddfc001ffe000 0xf9ffffc001fff313

def z827 : W := mkw 0x00300a28a0000000 0xdfb00f3cf1e78f1f

def z828 : W := mkw 0x147bb01701f805c0 0x206ff003019800e0

def z829 : W := mkw 0x097ddfc001ffe000 0x7dffffc301fff0e0

def z830 : W := mkw 0x0e0eefd75c000000 0x284fffc30e000000

def z831 : W := mkw 0x097ddfc001ffe000 0x797ffff0c1fffc0c

def z832 : W := mkw 0x0a344fe8fe025034 0x5fb00ffcff867c1c

def z833 : W := mkw 0x043bb03f00b805c0 0x74fff03f01f80fe0

def z834 : W := mkw 0x097adb524b6db4b4 0x0690f333ce618cfc

def z835 : W := mkw 0x89844fc0b607f03b 0x8b000fc0fe07f01f

def z836 : W := mkw 0x0ebeeffffd450a0a 0xfffffffffe618313

def z837 : W := mkw 0x0ebeeffffc00000a 0xee7ffffffe00001f

def z838 : W := mkw 0x9041100003f8bff1 0x1080000001f87fe0

def z839 : W := mkw 0x10f99a28a1fd0fca 0xffffff3cf1ff8fff

def z840 : W := mkw 0x14fbb03fa1fd0fca 0xf7fff03ff1ff8fff

def z841 : W := mkw 0x800775d75cbae5c5 0x807fff3cf1e78f0f

def z842 : W := mkw 0x890445c01602f031 0x8b0003c03e01f013

def z843 : W := mkw 0x0743303ffdffe000 0x1700003ffffff000

def z844 : W := mkw 0x04baeb7fb5450a0a 0xffffffffffe78f1f

def z845 : W := mkw 0x090ccfc00007e000 0x294fffc00007f000

def z846 : W := mkw 0x0a844fc0fe07503e 0x8b000fc0fe07f01f

def z847 : W := mkw 0x8682203ffe001b7b 0x8680003ffe000fff

def z848 : W := mkw 0x0c3eefff14000000 0x6e7fffff3e000000

def z849 : W := mkw 0x0e0ee5d75c000000 0x205ff3cf3e000000

def z850 : W := mkw 0x8a844fc0fe05b03b 0x8b000fc0fe07f01f

def z851 : W := mkw 0x094dd5c001fae000 0x304ff0c001f87000

def z852 : W := mkw 0x0e3eeffffc000000 0x6e6ffcf3ce000000

def z853 : W := mkw 0x143aa03f01400fc0 0x74fff03f01e00fe0

def z854 : W := mkw 0x167bb03f5df80fc0 0x74fff03f0ff80fe0

def z855 : W := mkw 0x157bb03f01fdafc0 0x74fff03f01f98fe0

def z856 : W := mkw 0x097ddfe8a1ffe000 0x7ffffffcf1fffc1c

def z857 : W := mkw 0x8602203ffe001031 0x8600003ffe000013

def z858 : W := mkw 0x9041100003fafff5 0x9180000001ffffff

def z859 : W := mkw 0x06b22a3fff451ebe 0xdfb00f3fffe78fff

def z860 : W := mkw 0x140220174a0015f4 0x06800033ce000cfc

def z861 : W := mkw 0x0003301700b805c0 0x74dff00f007803e0

def z862 : W := mkw 0x14fbb03fa1f80fca 0xfffff33ff1f98fff

def z863 : W := mkw 0x8001100002baf5f5 0x11800000019e7cfc

def z864 : W := mkw 0x09fddfe8a1ffea0a 0xf9fffff0c1ffff1f

def z865 : W := mkw 0x0e3ee5fffc000000 0x667ff0fffe000000

def z866 : W := mkw 0x097ddfc001fae000 0x787fffc001f87000

def z867 : W := mkw 0x00b00a28a1450a0a 0x91b00f3cf1e78f1f

def z868 : W := mkw 0x14fbba3fa1fd0fca 0xfffff33f31f98ff3

def z869 : W := mkw 0x14ff8ebae9d74e8e 0x006f0c30c1860c0c

def z870 : W := mkw 0x194dd5c001faefc0 0x30cff0c001f87fe0

def z871 : W := mkw 0x0e0eefd7fc000000 0x6e5fffcffe000000

def z872 : W := mkw 0x1a455fc0fdf80fc0 0x1a800fc0fff80fe0

def z873 : W := mkw 0x097ddfc001ffe000 0x315ff3c001fff000

def z874 : W := mkw 0x147bb01701f80fc0 0x70fff00301f80fe0

def z875 : W := mkw 0x000645d248000000 0x6e7ffff3ce000000

def z876 : W := mkw 0x0a044fc0fe001034 0x0a000fc0fe00001c

def z877 : W := mkw 0x097dcfc001d74000 0x797fffc0019e7000

def z878 : W := mkw 0x0bfddfc0fdffe00a 0xfb7fffc0fffff01f

def z879 : W := mkw 0x147bb03f01f80fc0 0x24dff03f00780fe0

def z880 : W := mkw 0x0e39eb6db69254b4 0x1190f30c319e7cfc

def z881 : W := mkw 0x0e3eeffffc000000 0x2a5fffcffe000000

def z882 : W := mkw 0x147cb4ad4b6a5b74 0x0b10fcccce66731c

def z883 : W := mkw 0x09cdd5c001ffea0a 0xb1cff0c001ffff1f

def z884 : W := mkw 0x14fbba3fa1fd0fca 0x7dffff3fc1ff8fec

def z885 : W := mkw 0x00b70ebaebd75ebe 0xa05f03cf3e79f3e3

def z886 : W := mkw 0x0e3eeffffc000000 0x6e5ff3cf3e000000

def z887 : W := mkw 0x09044fc00207f034 0x09000fc00007f01c

def z888 : W := mkw 0x000555c000bae000 0x204ff0c000187000

def z889 : W := mkw 0x043ae17f15400a00 0xfffff3ff3fe18f13

def z890 : W := mkw 0x14fbb03f01fd0fca 0x74fff03f01fe0fec

def z891 : W := mkw 0x063aaa3ffc000000 0x6e7fff3ffe000000

def z892 : W := mkw 0x007d9e8001ff4000 0x797fffc001fff000

def z893 : W := mkw 0x89f8fb6db56dab4b 0x8010f30c30618303

def z894 : W := mkw 0x0b455fc0fdffe000 0x1b000fc0fffff000

def z895 : W := mkw 0x000704924a9254b4 0x2b6f0cf3cf9e7cfc

def z896 : W := mkw 0x8e3eeffffc000141 0xee7ffffffe000303

def z897 : W := mkw 0x097ddfc001ffe000 0x207fffc001fff000

def z898 : W := mkw 0x800220175e0015f5 0x8680000f3e0003f3

def z899 : W := mkw 0x144bb01700b805c0 0x206ff03301980ce0

def z900 : W := mkw 0x14cbba17a0bd05ca 0xab4fff03f01f80ff

def z901 : W := mkw 0x14fbba3fa1fd0fca 0xf6fffc3ff1fe0fff

def z902 : W := mkw 0x09fddfe8a1ffea0a 0x206ffcf0c19e7c0c

def z903 : W := mkw 0x0e3eeffffd400a00 0xffffffffffe18f13

def z904 : W := mkw 0x094dd5c000bae000 0x314ff0c0019e7000

def z905 : W := mkw 0x800071451628b171 0xa690f3cf3e79f3f3

def z906 : W := mkw 0x0979db4001ffe000 0x717ff30001fff000

def z907 : W := mkw 0x0e3ee5d75c000000 0x607ff0c30e000000

def z908 : W := mkw 0x00b55fe8a1ffea0a 0xfffffffcf1ffff1f

def z909 : W := mkw 0x0179900001fae000 0x707ff00001f87000

def z910 : W := mkw 0x147bb03f01f80fc0 0x7dfffc3f01fe0fe0

def z911 : W := mkw 0x0e3eeffffd450000 0x6e7ffffffe618000

def z912 : W := mkw 0x94f8fb6db56dab4b 0x8010f30c30618303

def z913 : W := mkw 0x09fddfe8a1ffea0a 0xffffffcc31fff313

def z914 : W := mkw 0x0005048002925030 0x7fef0cf3cf9e7cfc

def z915 : W := mkw 0x040ba01700900480 0x74eff03301980ce0

def z916 : W := mkw 0x060aa03ffc000000 0x264ff03ffe000000

def z917 : W := mkw 0x0e3eeffffc000000 0x067fff3ffe000000

def z918 : W := mkw 0x097ddfc001ffe000 0x097fffc001e7f000

def z919 : W := mkw 0x81c1100003fffb7b 0x9180000001ffffff

def z920 : W := mkw 0x060220175e0014b4 0x06800033ce000cfc

def z921 : W := mkw 0x14fbba3fa1f80fca 0xfeffff3ff1f80fff

def z922 : W := mkw 0x01711a0003fff4b4 0x5fb00f30c1fffcfc

def z923 : W := mkw 0x097ddfc000bae000 0x797fffc0019e7000

def z924 : W := mkw 0x144bb03f01f80fc0 0x34cff03f01f80fe0

def z925 : W := mkw 0x0079900001f8a000 0x717ff00001f9f000

def z926 : W := mkw 0x00b00a28a1450a0a 0xffb00ffcf1ffff1f

def z927 : W := mkw 0x0b7ddfc05dffe000 0x797fffc00ffff000

def z928 : W := mkw 0x00f9ba2da1fd0b4a 0xffffff3ff1ff8fff

def z929 : W := mkw 0x0eb88a28a1450a0a 0xdfb00f3cf1e78f1f

def z930 : W := mkw 0x8602203ffe001171 0x0600003ffe0000e0

def z931 : W := mkw 0x094ddfc000bfe000 0x796fffc0019ff000

def z932 : W := mkw 0x000704924a9254b4 0x7fff0cffcffe7ffc

def z933 : W := mkw 0x0f0ee5d75c02e000 0x204ff0c30e007000

def z934 : W := mkw 0x0001100002baf4b4 0x1180000001fffcfc

def z935 : W := mkw 0x0ebeeffffd450a0a 0xa05ff3cf3e618303

def z936 : W := mkw 0x80b22a3fff451fff 0xdfb00f3fffe78fff

def z937 : W := mkw 0x040ab01700280140 0x74dff00f007803e0

def z938 : W := mkw 0x09b44fe8eb47fa3e 0xdfb00ffcffe7ff1f

def z939 : W := mkw 0x14fbba3fa1fd0fca 0x7ffffc3fc1fe0ffc

def z940 : W := mkw 0x800445c05e02f035 0x8b0003c03e01f013

def z941 : W := mkw 0x0e3eeffffc024000 0x6f7ffffffe067000

def z942 : W := mkw 0x083cefedb4000000 0x6e7ffffffe000000

def z943 : W := mkw 0x1e3eeffffd400fc0 0x7effffffffe00fe0

def z944 : W := mkw 0x040ae15714000000 0x6e5ff3cf3e000000

def z945 : W := mkw 0x0e3eeffffc000000 0x7efffffffe1800e0

def z946 : W := mkw 0x0049b00500b80140 0x74dff00f007803e0

def z947 : W := mkw 0x10f99a0001fd0fca 0xf9ffff0001ff8fff

def z948 : W := mkw 0x003d848000924000 0x797ffcc0019e7000

def z949 : W := mkw 0x8001100002baf171 0x9180000001fff3f3

def z950 : W := mkw 0x0f7eeffffd450000 0x6e7ffffffe000000

def z951 : W := mkw 0x147bb03f01f80fc0 0x204ff003001800e0

def z952 : W := mkw 0x0e3eeffffc000000 0x266ffcfffe000000

def z953 : W := mkw 0x140aa017000005c0 0x204ff003000000e0

def z954 : W := mkw 0x000665d75c000000 0x6e6ffcf3ce000000

def z955 : W := mkw 0x0e0ee5fffc000000 0x204ff0cf3e000000

def z956 : W := mkw 0x197ddfc001ffeb40 0x797fffc001fff300

def z957 : W := mkw 0x0ebeeffffd45000a 0xff7fffffffe7801f

def z958 : W := mkw 0x090445c04a02f034 0x0b000cc0ce06701c

def z959 : W := mkw 0x083cdfc00028a000 0x687fffc000187000

def z960 : W := mkw 0x147bb03f01f80fc0 0x04fff03f01e00fe0

def z961 : W := mkw 0x000445c05e025034 0x0b000fc0fe06701c

def z962 : W := mkw 0x0e0ee5d75c000000 0x7feffcf3cf860c1c

def z963 : W := mkw 0x947bb03f15f80fc1 0xf4fff03f31f80fe3

def z964 : W := mkw 0x0079d14001f8a000 0x707ff0c001f87000

def z965 : W := mkw 0x8a044fc0fe00b031 0x0a000fc0fe007000

def z966 : W := mkw 0x083ccfc000024000 0x697fffc000067000

def z967 : W := mkw 0x800220175e0015f5 0x000000030e0000e0

def z968 : W := mkw 0x0e3ee5ff5d400a00 0x74fff0ff0fe00f00

def z969 : W := mkw 0x0e3eeffffc000000 0x7f7ffffffe187000

def z970 : W := mkw 0x083ccfc000000000 0x6e7fffc30e000000

def z971 : W := mkw 0x0049d14000b8a000 0x795ff3c00079f000

def z972 : W := mkw 0x00030012029014b0 0x7fef0cf3cf9e7cfc

def z973 : W := mkw 0x144bb01700b805c0 0x705ff003007800e0

def z974 : W := mkw 0x9602203ffe001ff1 0x8680003ffe000ff3

def z975 : W := mkw 0x0e3eeffffd400a00 0x6e7ffffffe600300

def z976 : W := mkw 0x093dcfc00097e000 0x797fffc0019ff000

def z977 : W := mkw 0x083ddfc000bae000 0x797fffc001fff000

def z978 : W := mkw 0x000665d75c000000 0x204ff0c30e000000

def z979 : W := mkw 0x08bcefedb5450a0a 0xffffffffffe78f1f

def z980 : W := mkw 0x09fddfc001ffea0a 0xfffffff0c1ffff1f

def z981 : W := mkw 0x0e3ecffae8000000 0x6e7ffff3ce000000

def z982 : W := mkw 0x147bb03f01f80fc0 0x647ff03f01980ce0

def z983 : W := mkw 0x0ebeeffffd400a0a 0xfeffffffffe00f1f

def z984 : W := mkw 0x01f99a28a1ffea0a 0xffffff3cf1ffff1f

def z985 : W := mkw 0x1079900001f805c0 0x707ff00001f800e0

def z986 : W := mkw 0x0ebeeffffc000a0a 0xfffffffffe618f1f

def z987 : W := mkw 0x09fddfc001ffe00a 0xf97fffc001fff01f

def z988 : W := mkw 0x8402203f16001171 0x8680003f3e0003f3

def z989 : W := mkw 0x8a044fc0fe02f035 0x8b000fc0fe07f01f

def z990 : W := mkw 0x043ba03f01d00e80 0x74fff03f01f80fe0

def z991 : W := mkw 0x89344fc01747f031 0xdfb00fcc3fe7f313

def z992 : W := mkw 0x8e3e9ebaea28b171 0x91ef0c30c079f3f3

def z993 : W := mkw 0x043aa03f14000000 0x667ff03f3e000000

def z994 : W := mkw 0x0a3ccfe8fc000000 0x6e7ffffcfe000000

def z995 : W := mkw 0x00800a28a1450a0a 0x9f800f3cf1e78f1f

def z996 : W := mkw 0x097dd5c001fae000 0x206ff0c001987000

def z997 : W := mkw 0x000704924a9254b4 0x31ef0cf3cf9e7cfc

def z998 : W := mkw 0x093ccfc00147e000 0x797fffc001e7f000

def z999 : W := mkw 0x14fbba3fa1fd0fca 0xfeffff3ff1f98fe3

def z1000 : W := mkw 0x197ddfe801ffefc0 0x7dfffffc01ffffe0

def z1001 : W := mkw 0x0033303f01f80fc0 0x74fff03f01f80fe0

def z1002 : W := mkw 0x043aa03f48000000 0x667ff03fce000000

def z1003 : W := mkw 0x004d948000ba4000 0x204ff0c000187000

def z1004 : W := mkw 0x0e3eefd75c000000 0x206ffcc30e000000

def z1005 : W := mkw 0x080ec5d248000000 0x204ff0c30e000000

def z1006 : W := mkw 0x0e3eeffffc024004 0x6e7ffffffe06000c

def z1007 : W := mkw 0x0602203ffe001034 0x0600003ffe00001c

def z1008 : W := mkw 0x097ddfc001ffe000 0x7f7fffcc31fff000

def z1009 : W := mkw 0x1049900000b805c0 0x204ff000001800e0

def z1010 : W := mkw 0x800220175e0015f5 0x06800033ce000cfc

def z1011 : W := mkw 0x8e3eeffffc00a001 0xee7ffffffe018003

def z1012 : W := mkw 0x083ccfc014000000 0x6a7fffc03e000000

def z1013 : W := mkw 0x0e0ee5d75c000000 0x6e7ffffffe000000

def z1014 : W := mkw 0x144bb01701f80fc0 0x74dff00f01f80fe0

def z1015 : W := mkw 0x1402203f02001ff4 0x0480003f00000ffc

def z1016 : W := mkw 0x094dd5c000bae000 0x205ff3c00079f000

def z1017 : W := mkw 0x144bb01700b805c0 0x205ff00f007803e0

def z1018 : W := mkw 0x800445c05e02f035 0x0b000cc0ce06701c

def z1019 : W := mkw 0x09fddfc001ffea0a 0xf97fffc001fff303

def z1020 : W := mkw 0x147bba3f01fd0fc0 0x74fff33f01f98fe0

def z1021 : W := mkw 0x9432203f17401ff1 0xdfb0033f3fe18ff3

def z1022 : W := mkw 0x947bb03f01f8afc1 0xf4fff03f01f98fe3

def z1023 : W := mkw 0x1402203f02001ff0 0x0680003f0e000ff0

def z1024 : W := mkw 0x097d9e8001ffe000 0x717ffc0001fff000

def z1025 : W := mkw 0x043eaebfe8000000 0x6e7ffffffe000000

def z1026 : W := mkw 0x083ecfd248000000 0x687fffc30e000000

def z1027 : W := mkw 0x800445c05e00b031 0x8b000fc0fe01f013

def z1028 : W := mkw 0x0e0ee5ff5c000000 0x244ff0ff0e000000

def z1029 : W := mkw 0x0e3ee5ff5c000000 0x6e7ff3ff3e000000

def z1030 : W := mkw 0x147b903a01f80fc0 0x70fff03001f80fe0

def z1031 : W := mkw 0x143aa03f000005c0 0x647ff03f000000e0

def z1032 : W := mkw 0x080ec5d248000000 0x6e6ffcf3ce000000

def z1033 : W := mkw 0x147bba3f01fd0fc0 0x7fffff3fc1ff8ffc

def z1034 : W := mkw 0x157bb03f01faefc0 0x74fff03f01f87fe0

def z1035 : W := mkw 0x147bb03f01f80fc0 0x647ff03f007803e0

def z1036 : W := mkw 0x0e0ee5d7fc000000 0x224ff0c3fe000000

def z1037 : W := mkw 0x040ab01700280140 0x204ff003001800e0

def z1038 : W := mkw 0x0e3eeffffc000000 0x207ffffffe000000

def z1039 : W := mkw 0x00b00a28a1450a0a 0x8b300f3cf1e78f1f

def z1040 : W := mkw 0x043ab03f01680b40 0x74fff03f01f80fe0

def z1041 : W := mkw 0x8602203ffe0015f5 0x8680003ffe000fff

def z1042 : W := mkw 0x14cbb03fa0b80fca 0xa6cff03ff0180fff

def z1043 : W := mkw 0x0e3eeffffc000000 0x647ff3ff3e000000

def z1044 : W := mkw 0x14fbb03fa1f80fca 0x74fff03fc1f80fec

def z1045 : W := mkw 0x1ebeeffffd450fca 0xffffffffffe78fff

def z1046 : W := mkw 0x89044fc05e07f035 0x8b000fc0fe07f01f

def z1047 : W := mkw 0x09fddfe8a1ffea0a 0x7f7ffffcf1fffc0c

def z1048 : W := mkw 0x0e3eeffffc000000 0xee7ffffffe618303

def z1049 : W := mkw 0x0ebeeffffd450a0a 0xef7ffffffe67831f

def z1050 : W := mkw 0x04beaebfe9450a0a 0xffffffffffe78f1f

def z1051 : W := mkw 0x14fbba3fa1fd0fca 0x74fff03f01f80fe0

def z1052 : W := mkw 0x147bb03f01fa4fc4 0x74fff03f01fe0fec

def z1053 : W := mkw 0x107b901201f80fc0 0x74fff03301f80fe0

def z1054 : W := mkw 0x14fbba3fa1fd0fca 0xfdffff3f31ff8fe3

def z1055 : W := mkw 0x097ddfc001ffe000 0x7f7fffc30ffff000

def z1056 : W := mkw 0x043baa3fa0900480 0x7fffff3ff19e0cfc

def z1057 : W := mkw 0x097ddfe801ffea00 0x797fffcc01fff300

def z1058 : W := mkw 0x140aa03f00000fc0 0x24cff03f00000fe0

def z1059 : W := mkw 0x000555c000bae000 0x796ffcc0019e7000

def z1060 : W := mkw 0x083ccfc000000000 0x797fffc000187000

def z1061 : W := mkw 0x147bb03f00b80fc0 0x64fff03f00180fe0

def z1062 : W := mkw 0x1482203fea001ffe 0x8680003ffe000fff

def z1063 : W := mkw 0x090cc5c00002e000 0x204ff0c000007000

def z1064 : W := mkw 0x097dd5c001fae000 0x797ffcc001fe7000

def z1065 : W := mkw 0x0001300500b80140 0x74fff00f01f803e0

def z1066 : W := mkw 0x144bb01701f80fc0 0x74eff03301f80fe0

def z1067 : W := mkw 0x000665d75c000000 0xffffffffffe78f1f

def z1068 : W := mkw 0x9402203f16001ff1 0x0480003f0e000fe0

def z1069 : W := mkw 0x093cdfc0002fe000 0x797fffc0007ff000

def z1070 : W := mkw 0x00b33a3fa1fd0fca 0xffffff3ff1ff8fff

def z1071 : W := mkw 0x080cd5c00028a000 0x795ff3c00079f000

def z1072 : W := mkw 0x0ebeeffffd450a0a 0xee7fffffffe78f0f

def z1073 : W := mkw 0x094dd5c000bae000 0x705ff0c000787000

def z1074 : W := mkw 0x094dd5c001ffe000 0x796ffcc001fff000

def z1075 : W := mkw 0x0e3eeffffc000484 0x6e7ffffffe000c0c

def z1076 : W := mkw 0x097ddfc001ffe000 0x7dffffcc01fff300

def z1077 : W := mkw 0x147ba03f01d00fc0 0x64fff03f01800fe0

def z1078 : W := mkw 0x00800a00a005000a 0xdfb00f3cf1e78f1f

def z1079 : W := mkw 0x14fbba3fa1fd0fca 0x7effff3ff1fe0fec

def z1080 : W := mkw 0x097ddfc001ffe000 0x707ffcc001fe7000

def z1081 : W := mkw 0x097ddfe801ffea00 0xfffffffc31ffff13

def z1082 : W := mkw 0x147ba03f01d00e80 0x74fff03f01980ce0

def z1083 : W := mkw 0x093ccfc00002e000 0x687fffc000007000

def z1084 : W := mkw 0x097ddfc000bae000 0x206ffcc000187000

def z1085 : W := mkw 0x0e8ee5d75d450a0a 0xb1cff0c30fe78f1f

def z1086 : W := mkw 0x1079902801f80fc0 0x74fff03c01f80fe0

def z1087 : W := mkw 0x097ddfe8a1ffe000 0xfffffffcf1fff313

def z1088 : W := mkw 0x0f066ffffc07e000 0x0f000ffffe07f000

def z1089 : W := mkw 0x0000300502281170 0xff90f3cf3e79f3f3

def z1090 : W := mkw 0x1e0ee5d75c0005c0 0x204ff0c30e0000e0

def z1091 : W := mkw 0x097ddfc015ffe000 0x7b7fffc03ffff000

def z1092 : W := mkw 0x0079b00501f80140 0x707ff00301f800e0

def z1093 : W := mkw 0x0e0ee5d75c000000 0x264ff0f3ce000000

def z1094 : W := mkw 0x80b11a28a3ffffff 0xdfb00f3cf1ffffff

def z1095 : W := mkw 0x000704924a9254b4 0x26ef0cf3cf9e7cfc

def z1096 : W := mkw 0x1041100002ba55f4 0x00000000001870e0

def z1097 : W := mkw 0x004d948000ba4000 0x796ffcc0019e7000

def z1098 : W := mkw 0x14b22a3feb451ffe 0xdfb00f3fffe78fff

def z1099 : W := mkw 0x0b4ddfc0fcbae000 0x2a4fffc0fe187000

def z1100 : W := mkw 0x017d948001ffe000 0x797ffcc001fff000

def z1101 : W := mkw 0x0079900001f80480 0x70fff00001f80ce0

def z1102 : W := mkw 0x800220175e0015f5 0xdfb00f3fffe78fff

def z1103 : W := mkw 0x147ab03f01680fc0 0x64fff03f00600fe0

def z1104 : W := mkw 0x0179d14001ffe000 0x797ff3c001fff000

def z1105 : W := mkw 0x090445c04a02f034 0x000000c00e007000

def z1106 : W := mkw 0x097ddfe801ffe000 0x7d7ffffc01fff000

def z1107 : W := mkw 0x097ddfc001ffe140 0x79ffffc001fff3e0

def z1108 : W := mkw 0x1432203f4b401ff4 0x5fb00c3fcfe60ffc

def z1109 : W := mkw 0x0e3ee5ff5c000000 0x205ff0cf0e000000

def z1110 : W := mkw 0x0079900001f80000 0x797ff0c001f87000

def z1111 : W := mkw 0x083eefd75c000000 0x6e7ffffffe000000

def z1112 : W := mkw 0x0079ba0501fd0140 0xffffff0f31ff83f3

def z1113 : W := mkw 0x0e0ee5fffc000000 0x6e6ffcfffe000000

def z1114 : W := mkw 0x0ebeeffffd450a0a 0xeefffffffe618f1f

def z1115 : W := mkw 0x90c1100003fdbffb 0x9180000001ffffff

def z1116 : W := mkw 0x8001100002baf5f5 0x00000000001870e0

def z1117 : W := mkw 0x860220175e001171 0x8680000f3e0003f3

def z1118 : W := mkw 0x0e3eeffffc000480 0x6efffffffe000ce0

def z1119 : W := mkw 0x0e3aeb7fb4000000 0x6e7ff3ff3e000000

def z1120 : W := mkw 0x0682203ffe001ebe 0x8680003ffe000fff

def z1121 : W := mkw 0x007bb01701f805c0 0x74fff03f01f80fe0

def z1122 : W := mkw 0x060665fffc000000 0x6e7ffffffe000000

def z1123 : W := mkw 0x0141100003fff034 0x1100000001fff01c

def z1124 : W := mkw 0x0006249748000000 0x6e7ffcffce000000

def z1125 : W := mkw 0x043ab03f00280140 0x647ff03f001800e0

def z1126 : W := mkw 0x147bb03f01f80fc0 0x707ff03301f80ce0

def z1127 : W := mkw 0x083ccfc048000000 0x6a7fffc0ce000000

def z1128 : W := mkw 0x8001100002baf5f5 0xdfb00f3cf1ffffff

def z1129 : W := mkw 0x094ddfc001ffe000 0x394fffc001fff000

def z1130 : W := mkw 0x04bbaa3fa1d50e8a 0xffffff3ff1ff8fff

def z1131 : W := mkw 0x097ddfe801ffea00 0x7ffffffcc1ffff1c

def z1132 : W := mkw 0x0a0445c05e025034 0x0b000cc0ce06701c

def z1133 : W := mkw 0x8141100003fff031 0x9100000001fff013

def z1134 : W := mkw 0x800071451628b171 0xff90f3cf3fffffff

def z1135 : W := mkw 0x004b901200b80480 0x204ff003001800e0

def z1136 : W := mkw 0x144bb03f00b80fc0 0x204ff03300180ce0

def z1137 : W := mkw 0x094dd5c001ffe000 0x795ff3c001fff000

def z1138 : W := mkw 0x1403303f00b80fc0 0x74fff03f01f80fe0

def z1139 : W := mkw 0x144bb01700b805c0 0x24cff00f001803e0

def z1140 : W := mkw 0x80844fc0fe07f03f 0x8b000fc0fe07f01f

def z1141 : W := mkw 0x144bb01700b805c0 0xffdff30f307983f3

def z1142 : W := mkw 0x147bb03f01f80fc0 0xf5fff03f01f98ff3

def z1143 : W := mkw 0x0e0ee5d75c000000 0x686ffcc30e000000

def z1144 : W := mkw 0x09fddfe8a1ffea0a 0xfdfffffc31ffff03

def z1145 : W := mkw 0x147bb03f01f80fc0 0x207ff03f01f80fe0

def z1146 : W := mkw 0x0030002801400a00 0xdfb00f3cf1e78f1f

def z1147 : W := mkw 0x800220175e001171 0x8680003ffe0003f3

def z1148 : W := mkw 0x0e3eeffffc000000 0x7f7fffffff860000

def z1149 : W := mkw 0x800071451628b171 0xf910f3cf3e79f3e3

def z1150 : W := mkw 0x0fbeeffffc07e00a 0xef7ffffffe07f01f

def z1151 : W := mkw 0x14cbb01701fd0fca 0xb1cff00301ff8fff

def z1152 : W := mkw 0x0149900001ffe000 0x314ff00001fff000

def z1153 : W := mkw 0x147bb01701f805c0 0x205ff003007800e0

def z1154 : W := mkw 0x147bb03f01f80fc0 0x76fff03fc1f80ffc

def z1155 : W := mkw 0x15fbba3fa1ffefca 0xffffff3ff1ffffff

def z1156 : W := mkw 0x1602203ffe001ff4 0x0680003ffe000ffc

def z1157 : W := mkw 0x0e0ee5d75c000000 0x2a4ff3c33e000000

def z1158 : W := mkw 0x097ddfc001ffe480 0x79ffffc001fffce0

def z1159 : W := mkw 0x080dc5c000924000 0x204ff0c000187000

def z1160 : W := mkw 0x007b903a01f80e80 0x74fff03f01f80fe0

def z1161 : W := mkw 0x147bba3f01fd0fc0 0xffffff3f31ff8ff3

def z1162 : W := mkw 0x0ebf8ebae9d74e8e 0x006f0c30c1860c0c

def z1163 : W := mkw 0x09fddfe8a1ffea0a 0xf9ffffcc31ffff1f

def z1164 : W := mkw 0x097cdfc0016fe000 0x697fffc00067f000

def z1165 : W := mkw 0x0003301700b805c0 0xffffff3ff1ff8fff

def z1166 : W := mkw 0x0e3eefd75c000000 0x6e7fffcf3e000000

def z1167 : W := mkw 0x087ddfc001f8a000 0x797fffc001f9f000

def z1168 : W := mkw 0x0e3eeffffc00a000 0x6f7ffffffe01f000

def z1169 : W := mkw 0x1d7bba3f01fd0fc0 0x74fff03f01f80fe0

def z1170 : W := mkw 0x0e0eefd7fc000000 0x204ff3c33e000000

def z1171 : W := mkw 0x09ff8ebae9d74e8e 0x006f0c30c1860c0c

def z1172 : W := mkw 0x000455c00028a000 0x797fffc00079f000

def z1173 : W := mkw 0x81711a0003fff171 0xdfb00f0c31fff3f3

def z1174 : W := mkw 0x8a0445c05e00b031 0x8b0003c03e01f013

def z1175 : W := mkw 0x897dae8517d75171 0x86ef0c0f3f8603f3

def z1176 : W := mkw 0x0e3cefedb4000000 0x6e7fffcf3e000000

def z1177 : W := mkw 0x8141100002baf171 0x918000000079f3f3

def z1178 : W := mkw 0x083dcfc000924000 0x687fffc000187000

def z1179 : W := mkw 0x894ff5d75ebaf5f5 0x204ff0c30e1870e0

def z1180 : W := mkw 0x097ddfc049ffe000 0x7b7fffc0cffff000

def z1181 : W := mkw 0x097ddfc001ffe000 0x7fffffc001fff010

def z1182 : W := mkw 0x097dd5c000bae000 0x607ff0c000187000

def z1183 : W := mkw 0x1e3eeffffc000b40 0x6e7ffffffe000300

def z1184 : W := mkw 0x0002615714000000 0x6e7ff3ff3e000000

def z1185 : W := mkw 0x0bfddfe8fdffea0a 0xfffffffcffffff1f

def z1186 : W := mkw 0x09f88a28a1450a0a 0xdfb00f3cf1e78f1f

def z1187 : W := mkw 0x147bb03f00b805c0 0x205ff00f001800e0

def z1188 : W := mkw 0x063aa03f5c000000 0x647ff03f0e000000

def z1189 : W := mkw 0x144bb03f00b80fc0 0x74eff03f01980fe0

def z1190 : W := mkw 0x14fbb03fa1f80fca 0xfffffc3ff1fe0fff

def z1191 : W := mkw 0x0000614516001030 0xff90f3cf3e79f3f3

def z1192 : W := mkw 0x0e0ee5d75c000000 0x645ff0cf0e000000

def z1193 : W := mkw 0x0e3eeffffc000000 0x7ffffffffe000010

def z1194 : W := mkw 0x0141100002baf4b4 0x00000000001870e0

def z1195 : W := mkw 0x097ddfc0a1ffe000 0x7b7fffc0f1fff000

def z1196 : W := mkw 0x144bb01701f805c0 0x304ff00301f800e0

def z1197 : W := mkw 0x0a3cefc5fc000000 0x6e7fffcffe000000

def z1198 : W := mkw 0x09fddfe8a1ffea0a 0x7dfffffcc1ffff0c

def z1199 : W := mkw 0x007dd5c001fae000 0x797fffc001fff000

def z1200 : W := mkw 0x094dd5c000bae000 0xffdff3cc3079f313

def z1201 : W := mkw 0x097dcfc001d7e000 0x697fffc00187f000

def z1202 : W := mkw 0x800071451628b171 0xff90ffcffe7ff3ff

def z1203 : W := mkw 0x007d94a801fa4a00 0x7ffffcfcc1fe7f1c

def z1204 : W := mkw 0x144bb01700b805c0 0x74cff003001800e0

def z1205 : W := mkw 0x147bb03f01f80fc0 0x75fff03f01fe0ffc

def z1206 : W := mkw 0x1043301701f80fc0 0x74fff03f01f80fe0

def z1207 : W := mkw 0x144bb01700b805c0 0x7feffc33c19e0cfc

def z1208 : W := mkw 0x167bb03fb5f80fc0 0x74fff03f31f80fe0

def z1209 : W := mkw 0x080dc5c000924000 0x796ffcc0019e7000

def z1210 : W := mkw 0x1041100003fa5ff4 0x1080000001f87fe0

def z1211 : W := mkw 0x060aa0175c000000 0x204ff0030e000000

def z1212 : W := mkw 0x0002301700280140 0x74fff03f007803e0

def z1213 : W := mkw 0x09fddfe8a1ffe00a 0xff7ffffcf1fff01f

def z1214 : W := mkw 0x08bcdfe8a16daa0a 0xfffffffcf1ffff1f

def z1215 : W := mkw 0x9402203f02001ff1 0x8480003f00000ff3

def z1216 : W := mkw 0x890445c01602f031 0x000000c00e007000

def z1217 : W := mkw 0x0e3eeffffc000000 0x7effffffff800c00

def z1218 : W := mkw 0x01c1100003fffebe 0x9180000001ffffff

def z1219 : W := mkw 0x8082203ffe001fff 0x8680003ffe000fff

def z1220 : W := mkw 0x0a3ccfc05c000000 0x687fffc00e000000

def z1221 : W := mkw 0x09fddfe8a1ffea0a 0x7ffffff0c1fffc1c

def z1222 : W := mkw 0x097ddfe8a0bae000 0x6e7ffffcf0187000

def z1223 : W := mkw 0x147bb01701f805c0 0x74fff00f01f803e0

def z1224 : W := mkw 0x06baa03ffd400a0a 0xf6fff03fffe00f1f

def z1225 : W := mkw 0x047bb03f01f80480 0x74fff03f01f80ce0

def z1226 : W := mkw 0x19fddfc001ffefca 0xf9ffffc001ffffff

def z1227 : W := mkw 0x0979db4001fda000 0x797ff3c001f9f000

def z1228 : W := mkw 0x00b00a28a1450a0a 0xffb00fffffe78f1f

def z1229 : W := mkw 0x083cdfe8a028a000 0xfffffffcf079f313

def z1230 : W := mkw 0x000555c000bae000 0xfffffffcf1ffff1f

def z1231 : W := mkw 0x1479b02d01f80b40 0x74fff00f01f803e0

def z1232 : W := mkw 0x09fddfe8a1ffea0a 0xff7ffffcf1fff303

def z1233 : W := mkw 0x0e8ee5fffc000a0a 0xa6cff0fffe000f1f

def z1234 : W := mkw 0x147bb03f49f80fc4 0x74fff03fc1f80fec

def z1235 : W := mkw 0x000445c04a02f034 0x0b000fc0ce07f01c

def z1236 : W := mkw 0x094dd5c000bae000 0x294ff3c00019f000

def z1237 : W := mkw 0x167bb03fe9f80fc0 0x74fff03fc1f80fe0

def z1238 : W := mkw 0x09cddfc0a0bfe00a 0xab4fffc0f01ff01f

def z1239 : W := mkw 0x147bb03f00b805c0 0x206ff033001800e0

def z1240 : W := mkw 0x083ecffae8000000 0x6e7ffffffe000000

def z1241 : W := mkw 0x097ddfc000bae000 0x205ff3c000187000

def z1242 : W := mkw 0x097ddfc001ffe000 0x296fffc0019ff000

def z1243 : W := mkw 0x0e0ee5fffc000000 0x204ff0f3ce000000

def z1244 : W := mkw 0x09fddfe8a1ffea0a 0x797fffc001fff000

def z1245 : W := mkw 0x097cdfc0016da000 0x797fffc00079f000

def z1246 : W := mkw 0x094ddfc000bfe000 0x204ff3c00019f000

def z1247 : W := mkw 0x0079d16801f8aa00 0xfffff3fc31f9ff13

def z1248 : W := mkw 0x1479b02d01f80fc0 0x70fff00c01f80fe0

def z1249 : W := mkw 0x147bb03f01f80fc0 0xf4fff33f31f98fe3

def z1250 : W := mkw 0x0a3ecfd2fc000000 0x6e7ffff3fe000000

def z1251 : W := mkw 0x0a044fc0fe025034 0x0a000fc0fe007000

def z1252 : W := mkw 0x047bb03f01f80140 0x74fff03f01f803e0

def z1253 : W := mkw 0x003e849248000000 0x6e7ffcf3ce000000

def z1254 : W := mkw 0x197ddfc001ffe5c0 0x797fffc001fff0e0

def z1255 : W := mkw 0x94022017160015f1 0x8680000f3e0003f3

def z1256 : W := mkw 0x000220175e0014b4 0x0680003ffe000cfc

def z1257 : W := mkw 0x08becffae9450a0a 0xffffffffffe78f1f

def z1258 : W := mkw 0x09fddfe8a1ffea0a 0xfb7fffccf1fff31f

def z1259 : W := mkw 0x1049900001f80fc0 0x30cff00001f80fe0

def z1260 : W := mkw 0x147bb03f01f80fc0 0xffffff3ff1ff8fff

def z1261 : W := mkw 0x10c1100003ff5ffe 0x9180000001ffffff

def z1262 : W := mkw 0x0e3eeffffd450000 0x6e7fffffff860000

def z1263 : W := mkw 0x0e3eeffffc050000 0x6f7ffffffe078000

def z1264 : W := mkw 0x147bb03f01fd0fc0 0x75fff03f01ff8fe0

def z1265 : W := mkw 0x09fddfc001ffea0a 0xffffffcc31ffff1f

def z1266 : W := mkw 0x0e3eeffffc000000 0x265ff3fffe000000

def z1267 : W := mkw 0x14fbba3fa1fd0fca 0xa05ff30f307983e3

def z1268 : W := mkw 0x0ebeeffffc05000a 0xffffffffff878c1f

def z1269 : W := mkw 0x0ebeeffffd450a0a 0x206ffcf3cf860c0c

def z1270 : W := mkw 0x1079b00501f80fc0 0x74fff00f01f80fe0

def z1271 : W := mkw 0x0079db4001fda000 0x797fffc001fff000

def z1272 : W := mkw 0x09fddfc0a1ffe00a 0xffffffccf1fff31f

def z1273 : W := mkw 0x0f3eeffffc02e000 0x6e7ffffffe007000

def z1274 : W := mkw 0x040ae15714000000 0x204ff0c30e000000

def z1275 : W := mkw 0x14fbb03fa1f80fca 0xf4fff03f31f80fe3

def z1276 : W := mkw 0x144bb01700b805c0 0x74fff03f01f80fe0

def z1277 : W := mkw 0x800071451628b171 0xff90f3fffe79ffff

def z1278 : W := mkw 0x094dd5c000bae000 0x794ff0c000187000

def z1279 : W := mkw 0x09044fc00207f030 0x0b000fc00e07f010

def z1280 : W := mkw 0x0e3eeffffc000a00 0x6efffffffe000f00

def z1281 : W := mkw 0x1543303f01ffefc0 0x1580003f01ffffe0

def z1282 : W := mkw 0x0c3eefff48000000 0x6e7fffffce000000

def z1283 : W := mkw 0x097ddfe8a1ffe000 0x797ffff0c1fff000

def z1284 : W := mkw 0x1643303ffdf80fc0 0x1680003ffff80fe0

def z1285 : W := mkw 0x89b44fe8b747fa3b 0xdfb00ffcffe7ff1f

def z1286 : W := mkw 0x097ddfc001ffe000 0x796ffcc0019e7000

def z1287 : W := mkw 0x94b22a3fb7451ffb 0xdfb00f3fffe78fff

def z1288 : W := mkw 0x060220175e0014b4 0x000000030e0000e0

def z1289 : W := mkw 0x1e3eeffffc0005c0 0x6e7ffffffe0000e0

def z1290 : W := mkw 0x8141100003fff171 0x1100000001fff0e0

def z1291 : W := mkw 0x0602203ffe001030 0x0680003ffe0000f0

def z1292 : W := mkw 0x000704924a9254b4 0x6e6f0cf3cf9e7cec

def z1293 : W := mkw 0x0ab44fe8ff475a3e 0xdfb00ffcffe7ff1f

def z1294 : W := mkw 0x154bb01700bae5c0 0x204ff003001870e0

def z1295 : W := mkw 0x147bba3fa1f80fc0 0xffffff3ff1f98ff3

def z1296 : W := mkw 0x147bb03f01f80fc0 0xf6fff03f31f80ff3

def z1297 : W := mkw 0x0041100003fa54b4 0x1180000001fe7cfc

def z1298 : W := mkw 0x800445c05e02f035 0x000000c00e007000

def z1299 : W := mkw 0x094ddfc000bfe000 0x795fffc0007ff000

def z1300 : W := mkw 0x094dd5c000bae000 0x686ffcc000187000

def z1301 : W := mkw 0x0e3eefd75c000000 0x205ff3c30e000000

def z1302 : W := mkw 0x0079b02d01f80b40 0x74fff03f01f80fe0

def z1303 : W := mkw 0x09bccfe8a147ea0a 0xfffffffcf1e7ff1f

def z1304 : W := mkw 0x0e0eefd7fc000000 0x6e6ffff3fe000000

def z1305 : W := mkw 0x8e0ff5d75ebaf5f5 0x204ff0c30e1870e0

def z1306 : W := mkw 0x000704924a9254b4 0x796f0cf3cf9e7cec

def z1307 : W := mkw 0x9482203fb6001ffb 0x8680003ffe000fff

def z1308 : W := mkw 0x9041100002b8b5f1 0x918000000079f3f3

def z1309 : W := mkw 0x0038e14514000000 0x6e7ff3cf3e000000

def z1310 : W := mkw 0x1d7ddfe801ffea00 0x797fffc001fff000

def z1311 : W := mkw 0x147bb03f01f80fc0 0x74fffc3fc1fe0fec

def z1312 : W := mkw 0x043ee5ff5c000000 0x6e7ffffffe000000

def z1313 : W := mkw 0x0ebeeffffd450a0a 0x7fffffffff860c1c

def z1314 : W := mkw 0x94022017160015f1 0x000000030e0000e0

def z1315 : W := mkw 0x144bb01700b805c0 0x30cff00301980ce0

def z1316 : W := mkw 0x0e3cefedfc000000 0x6a7fffccfe000000

def z1317 : W := mkw 0x0e3eeffffc000000 0x2a6ffff3fe000000

def z1318 : W := mkw 0x1141100003fffff4 0x1180000001fffffc

def z1319 : W := mkw 0x147bba3f01fd0fc0 0x74fffc3f01fe0fe0

def z1320 : W := mkw 0x000604924a001030 0x7fef0cf3cf9e7cfc

def z1321 : W := mkw 0x0ebeeffffc000a0a 0xffffffffff860f1f

def z1322 : W := mkw 0x043ea4bf49400a00 0x7ffffcffcfe60f1c

def z1323 : W := mkw 0x147bba3fa0b805c0 0x6e7fff3ff01800e0

def z1324 : W := mkw 0x147bb03f01f80fc0 0x74dff00f007803e0

def z1325 : W := mkw 0x9141100003fffff1 0x9180000001fffff3

def z1326 : W := mkw 0x0f0eefd75c07e000 0x294fffc30e07f000

def z1327 : W := mkw 0x9071102803f8bff1 0xdfb0033c31f9fff3

def z1328 : W := mkw 0x0e3eeffffc000000 0x687fffcf3e000000

def z1329 : W := mkw 0x0ebeeffffc05000a 0x6e7ffffffe06000c

def z1330 : W := mkw 0x147bb03f01f80fc0 0x74eff03301980ce0

def z1331 : W := mkw 0x16fbba3ffdfd0fca 0xffffff3fffff8fff

def z1332 : W := mkw 0x000665d75c000000 0x6e5ff3cf3e000000

def z1333 : W := mkw 0x0e3ee5ff5c000000 0x6e7ffcffce000000

def z1334 : W := mkw 0x8b044fc0fe07f031 0x8b000fc0fe07f013

def z1335 : W := mkw 0x147bba3f01f80fc0 0x7cffff3f01f80fe0

def z1336 : W := mkw 0x097ddfc001ffe000 0xf97fffcc31fff303

def z1337 : W := mkw 0x09044fc04a07f034 0x09000fc00e07f000

def z1338 : W := mkw 0x0e3eeffffc000140 0x6efffffffe0003e0

def z1339 : W := mkw 0x097ddfc001ffea00 0x79ffffc001ffff00

def z1340 : W := mkw 0x800071451628b171 0xee10f3cf3e79f3e3

def z1341 : W := mkw 0x800071451628b171 0xab10f3cf3e79f3f3

def z1342 : W := mkw 0x0003101200b80480 0x74fff03301f80ce0

def z1343 : W := mkw 0x0e3eeffffc000000 0x647ffcffce000000

def z1344 : W := mkw 0x147bba3fa1f80fc0 0x74fff33f31f80fe0

def z1345 : W := mkw 0x197ddfc001ffee80 0x797fffc001fffc00

def z1346 : W := mkw 0x083ccfc00000a000 0x697fffc00001f000

def z1347 : W := mkw 0x097ddfc001ffe000 0x795ff3c00079f000

def z1348 : W := mkw 0x0079900001fa4000 0x717ff00001fe7000

def z1349 : W := mkw 0x097dd5c001fae000 0x205ff0c000787000

def z1350 : W := mkw 0x0038b00500280140 0x74fff00f007803e0

def z1351 : W := mkw 0x0080000001450a0a 0xdfb00f3cf1e78f1f

def z1352 : W := mkw 0x144bb01700b805c0 0x30cff003007803e0

def z1353 : W := mkw 0x043ae17f14000000 0x647ff0ff0e000000

def z1354 : W := mkw 0x0abccfe8fd450a0a 0xfffffffcffe78f1f

def z1355 : W := mkw 0x094dd5c001ffe000 0x204ff0c00079f000

def z1356 : W := mkw 0x147bba3fa1f80fc0 0x7fffff3ff1fe0ffc

def z1357 : W := mkw 0x19fddfe8a1ffefca 0xfffffffcf1ffffff

def z1358 : W := mkw 0x063ae17ffc000000 0x6e7ff3fffe000000

def z1359 : W := mkw 0x147bb03f01f80fc0 0x24eff03f01980fe0

def z1360 : W := mkw 0x0049d14000b8a000 0x204ff0c000187000

def z1361 : W := mkw 0x094dd5c001ffe000 0x204ff0c0019e7000

def z1362 : W := mkw 0x0b044fc0fe07f034 0x0b000fc0fe07f01c

def z1363 : W := mkw 0x0049b00500b80140 0x204ff003001800e0

def z1364 : W := mkw 0x0038d1400028a000 0x797ff3c00079f000

def z1365 : W := mkw 0x0a066fd7fc000000 0x6e7ffffffe000000

def z1366 : W := mkw 0x0f3eeffffc074000 0x6e7ffffffe060000

def z1367 : W := mkw 0x0e3ecffafc000000 0x6a7ffff0fe000000

def z1368 : W := mkw 0x86b22a3fff451b7b 0xdfb00f3fffe78fff

def z1369 : W := mkw 0x147bb03f01f80fc0 0x10fff03c01f80fe0

def z1370 : W := mkw 0x000704924a9254b4 0x74ef0cf3cf9e7cec

def z1371 : W := mkw 0x81f11a28a3fffb7b 0xdfb00f3cf1ffffff

def z1372 : W := mkw 0x097ddfc001ffe000 0x687fffc00079f000

def z1373 : W := mkw 0x094dd5c000bae000 0x797fffc001fff000

def z1374 : W := mkw 0x14fbba3fa1fd0fca 0xf6fff33ff1f98fff

def z1375 : W := mkw 0x897ddfc015ffe001 0xf97fffc031fff003

def z1376 : W := mkw 0x80b44fe8ff47fa3f 0xdfb00ffcffe7ff1f

def z1377 : W := mkw 0x000051400228b030 0xff90f3cf3e79f3f3

def z1378 : W := mkw 0x8141100003fff5f5 0x9180000001ffffff

def z1379 : W := mkw 0x0b7ddfc0b5ffe000 0x797fffc031fff000

def z1380 : W := mkw 0x0e0ee5d75c000000 0x6e4ff0c30e000000

def z1381 : W := mkw 0x097ddfe801ffea00 0x797ffff001fffc00

def z1382 : W := mkw 0x0e3eefff5c000000 0x6c7fffff0e000000

def z1383 : W := mkw 0x000220174a0015f4 0x0680003fce000ffc

def z1384 : W := mkw 0x097ddfc001ffe000 0x7f7ffff0c1fff000

def z1385 : W := mkw 0x04baba3fa16d0b4a 0xffffff3ff1ff8fff

def z1386 : W := mkw 0x147bb03f01f80fc0 0x7dfff33f01f98fe0

def z1387 : W := mkw 0x0b7ddfc0e9ffe000 0x797fffc0c1fff000

def z1388 : W := mkw 0x147b903a01f80e80 0x74fff03301f80ce0

def z1389 : W := mkw 0x09bccfe8a007e00a 0xef7ffffcf007f01f

def z1390 : W := mkw 0x0e3eeffffc000000 0x6e7fffffff860c0c

def z1391 : W := mkw 0x0e3eefd7fc000000 0x6a7fffc3fe000000

def z1392 : W := mkw 0x0e3eeffffd450a00 0x7fffffffffe78f00

def z1393 : W := mkw 0x080ce5c514000000 0x204ff0c30e000000

def z1394 : W := mkw 0x000704924a9254b4 0xffef0ff3ff9ffcff

def z1395 : W := mkw 0x800445c01602f031 0x8b000fc03e07f013

def z1396 : W := mkw 0x097ddfc001ffe000 0x7dfffff001fffc00

def z1397 : W := mkw 0x0141100003fff030 0x1180000001fff0f0

def z1398 : W := mkw 0x860220175e001171 0x000000030e0000e0

def z1399 : W := mkw 0x8141100002baf171 0x00000000001870e0

def z1400 : W := mkw 0x00b88a28a1450a0a 0xffffff3cf1e78f1f

def z1401 : W := mkw 0x043aa03f00000480 0x64fff03f00000ce0

def z1402 : W := mkw 0x1071102803fa5ff4 0x5fb00c3cc1fe7ffc

def z1403 : W := mkw 0x194dd5c000bae5c0 0x204ff0c0001870e0

def z1404 : W := mkw 0x147bb01700b805c0 0x607ff003001800e0

def z1405 : W := mkw 0x0e0ee5fffc000000 0x6e5ff3fffe000000

def z1406 : W := mkw 0x14fbba3f01fd0fca 0xfdffff3f01ff8fff

def z1407 : W := mkw 0x800071451628b171 0xffb0ffcf3ffff3f3

def z1408 : W := mkw 0x097ddfc001ffe000 0xfffffffcf1ffff1f

def z1409 : W := mkw 0x094dd5c000bfe000 0x214ff0c0001ff000

def z1410 : W := mkw 0x800445c05e02f035 0xdfb00ffcffe7ff1f

def z1411 : W := mkw 0x147bb03f01fa4fc0 0x75fff03f01fe7fe0

def z1412 : W := mkw 0x154bb01701ffe5c0 0x314ff00301fff0e0

def z1413 : W := mkw 0x094dd5c000bae000 0x7feffcf0c19e7c1c

def z1414 : W := mkw 0x143ba03f00900fc0 0x74fff03f01980fe0

def z1415 : W := mkw 0x0e3eeffffc000000 0xeefffffffe000313

def z1416 : W := mkw 0x0e3eaebffc000000 0x667ffc3ffe000000

def z1417 : W := mkw 0x00f9db68a1fdaa0a 0xfffffffcf1ffff1f

def z1418 : W := mkw 0x0e0ee5d75c000000 0xffdff3cf3e618313

def z1419 : W := mkw 0x000555c000bae000 0x795ff3c00079f000

def z1420 : W := mkw 0x147bb01701f805c0 0x74fff03301f80ce0

def z1421 : W := mkw 0x08bdcfe8a1d74a0a 0xfffffffcf1ffff1f

def z1422 : W := mkw 0x0003201700900480 0x74fff03f01980ce0

def z1423 : W := mkw 0x14fbba3fa1fd0fca 0xf5fff33f31ff8fff

def z1424 : W := mkw 0x097ddfc001ffe000 0x79ffffc001fffc1c

def z1425 : W := mkw 0x0e3eeffffd450000 0xffffffffffe78313

def z1426 : W := mkw 0x00fb9a3aa1fd0e8a 0xffffff3ff1ff8fff

def z1427 : W := mkw 0x9041100003f81ff1 0x9080000001f80ff3

def z1428 : W := mkw 0x147bb03f01f80fc0 0x7efff0ff0ff80fe0

def z1429 : W := mkw 0x097ddfc000bfe000 0x697fffc0001ff000

def z1430 : W := mkw 0x147bba3fa1fd0fc0 0x7fffff3ff1ff8fe0

def z1431 : W := mkw 0x0003301700b805c0 0x74eff03301980ce0

def z1432 : W := mkw 0x897ddfc001ffe141 0xf97fffc001fff303

def z1433 : W := mkw 0x80022017160015f1 0x8680003f3e000ff3

def z1434 : W := mkw 0x147bb03f01f805c0 0x747ff03f01f800e0

def z1435 : W := mkw 0x09fddfc0a1ffe00a 0xf97fffc031fff003

def z1436 : W := mkw 0x0e3eeffffc000000 0x7efffffffe600300

def z1437 : W := mkw 0x043aa03f00000140 0x64fff03f000003e0

def z1438 : W := mkw 0x147bb03f01f80fc0 0x7ffff03f01f80ff0

def z1439 : W := mkw 0x8a044fc0fe001031 0x8a000fc0fe000013

def z1440 : W := mkw 0x1402203f4a001ff4 0x0480003f0e000fe0

def z1441 : W := mkw 0x144bb01700b805c0 0x24cff03300180ce0

def z1442 : W := mkw 0x86322a3ffe001171 0xdfb00f3ffe6183f3

def z1443 : W := mkw 0x0e3eaebfe8000000 0x6e7ffcffce000000

def z1444 : W := mkw 0x00b66ffffd450a0a 0xffffffffffe78f1f

def z1445 : W := mkw 0x0ebeeffffd450a0a 0xeeffffffff860f1f

def z1446 : W := mkw 0x0e3eeffffc000000 0x0a7ffffcfe000000

def z1447 : W := mkw 0x14fbba3fa1fd0fca 0x206ffc33c19e0cec

def z1448 : W := mkw 0x0ebeeffffc050a0a 0xeffffffffe078f1f

def z1449 : W := mkw 0x147bb03f01f80fc0 0x30dff00f01f80fe0

def z1450 : W := mkw 0x0e3eefd75c000000 0x6e7ffff3ce000000

def z1451 : W := mkw 0x140220174a0015f4 0x000000030e0000e0

def z1452 : W := mkw 0x9402203f5e001ff5 0x8680003ffe000fff

def z1453 : W := mkw 0x0e0ee5d75c000000 0x685ff3c30e000000

def z1454 : W := mkw 0x144bb01700b805c0 0x706ff003019800e0

def z1455 : W := mkw 0x09055fc000bfe000 0x797fffc001fff000

def z1456 : W := mkw 0x143ab03f00280fc0 0x74fff03f00780fe0

def z1457 : W := mkw 0x01f11a28a3fffebe 0xdfb00f3cf1ffffff

def z1458 : W := mkw 0x083dcfe8a0924000 0x7ffffffcf19e7c1c

def z1459 : W := mkw 0x147bba3fa1f80fc0 0x74fffc3fc1f80fe0

def z1460 : W := mkw 0x144bb03f00b805c0 0x244ff03f001800e0

def z1461 : W := mkw 0x0a0445c05e025034 0x000000c00e007000

def z1462 : W := mkw 0x000545c000924000 0x797fffc0019e7000

def z1463 : W := mkw 0x0ebeeffffd450a0a 0x7effffffffe60f0c

def z1464 : W := mkw 0x063ea4bffc000000 0x6e7ffcfffe000000

def z1465 : W := mkw 0x0fbeeffffd47ea0a 0xffffffffffe7ff1f

def z1466 : W := mkw 0x09fddfc0a1ffea0a 0xfbffffc0f1ffff1f

def z1467 : W := mkw 0x00800028a0000a0a 0xdfb00f3cf1e78f1f

def z1468 : W := mkw 0x094ddfc000bae000 0x284fffc000187000

def z1469 : W := mkw 0x00355fc001ffe000 0x797fffc001fff000

def z1470 : W := mkw 0x0f7ddfe8a1ffe000 0x797fffc001fff000

def z1471 : W := mkw 0x0e3eefd75d450000 0x797fffc30fe78000

def z1472 : W := mkw 0x097ddfc001ffe000 0xfb7fffc031fff013

def z1473 : W := mkw 0x09fddfe801ffea0a 0xfdfffffc01ffff1f

def z1474 : W := mkw 0x09fddfe8a1ffea0a 0xa05ff3cc3079f303

def z1475 : W := mkw 0x0abccfc0fd45000a 0xfb7fffc0ffe7801f

def z1476 : W := mkw 0x000465c514000000 0x6e7fffcf3e000000

def z1477 : W := mkw 0x0ebeeffffd450a0a 0x6e7ffffffe000000

def z1478 : W := mkw 0x094dd5c000bae000 0x706ff0c001987000

def z1479 : W := mkw 0x0e3eeffffc000000 0x6f7ffffffe06001c

def z1480 : W := mkw 0x097ddfc049ffe004 0x797fffc0c1fff00c

def z1481 : W := mkw 0x09fddfe8a1ffea0a 0xf97ffffcf1ffff0f

def z1482 : W := mkw 0x097ddfc001ffe000 0x117fff0001fff000

def z1483 : W := mkw 0x14baaa3fa0000fca 0xeeffff3ff0000fff

def z1484 : W := mkw 0x164bb03ffcb805c0 0x264ff03ffe1800e0

def z1485 : W := mkw 0x164bb0175cb805c0 0x204ff0030e1800e0

def z1486 : W := mkw 0x094dd5c000bae000 0x685ff3c000187000

def z1487 : W := mkw 0x007d948001fa4000 0x707ff0c001f87000

def z1488 : W := mkw 0x147bb03f01f80fc0 0x7dfff0ff01f87fe0

def z1489 : W := mkw 0x0e0ee5d75c000000 0x2a4ffcc3ce000000

def z1490 : W := mkw 0x147ab03f01680b40 0x74fff03f007803e0

def z1491 : W := mkw 0x0ebeeffffc000a0a 0xee7ffffffe000303

def z1492 : W := mkw 0x0001100002ba55f4 0x1180000001fe7ffc

def z1493 : W := mkw 0x097ddfc001ffe000 0x687fffc0019e7000

def z1494 : W := mkw 0x0ebeeffffd450a0a 0xff7fffffffe78303

def z1495 : W := mkw 0x09fddfc0a1ffe00a 0x797fffc0c1fff00c

def z1496 : W := mkw 0x144bb03f00b80fc0 0x74dff03f00780fe0

def z1497 : W := mkw 0x003b801200900480 0x74fff03301980ce0

def z1498 : W := mkw 0x147bb03f01f8afc0 0x75fff03f01f9ffe0

def z1499 : W := mkw 0x0e0eefd7fc000000 0x204ffcc3ce000000

def z1500 : W := mkw 0x800071451628b171 0xffb0f3ff3ff9fff3

def z1501 : W := mkw 0x147bb03f01f80fc0 0x30eff03301f80fe0

def z1502 : W := mkw 0x09fddfe8a1ffea0a 0xfb7ffff0f1fffc1f

def z1503 : W := mkw 0x0e3eeffffd400a00 0x7fffffffffe60f1c

def z1504 : W := mkw 0x0149900000bae000 0x204ff00000187000

def z1505 : W := mkw 0x01f9902801ffea0a 0xf5fff03c01ffff1f

def z1506 : W := mkw 0x043aba3fa0280140 0xffffff3ff07983f3

def z1507 : W := mkw 0x0e3aeb7ffc000000 0x667ff33ffe000000

def z1508 : W := mkw 0x19455fc001ffefc0 0x19800fc001ffffe0

def z1509 : W := mkw 0x09fddfc0a1ffe00a 0xfffffff0f1fffc1f

def z1510 : W := mkw 0x0e0ee5d75c000000 0x646ff0f30e000000

def z1511 : W := mkw 0x000704924a9254b4 0xffef0cf3cfffffff

def z1512 : W := mkw 0x083cefc514000000 0x687fffc30e000000

def z1513 : W := mkw 0x0602203ffe0014b4 0x0600003ffe0000e0

def z1514 : W := mkw 0x0001514000b8a000 0x797ff3c001f9f000

def z1515 : W := mkw 0x00fd9ea8a1ff4a0a 0xfffffffcf1ffff1f

def z1516 : W := mkw 0x000704924a9254b4 0xffef0cffff9e7fff

def z1517 : W := mkw 0x097ddfc001ffe000 0x7b7fffc0c1fff01c

def z1518 : W := mkw 0x083ecfd249450000 0x7ffffff3cfe78c1c

def z1519 : W := mkw 0x89044fc01607f031 0x09000fc00e07f000

def z1520 : W := mkw 0x144bb01701f80fc0 0x204ff00301980ce0

def z1521 : W := mkw 0x1e7bba3fa1f80fc0 0x74fff03f01f80fe0

def z1522 : W := mkw 0x0e3ee5ff5c000000 0x206ff0f30e000000

def z1523 : W := mkw 0x00300a0001450000 0xdfb00f3cf1e78f1f

def z1524 : W := mkw 0x144bb01700b805c0 0x645ff00f001800e0

def z1525 : W := mkw 0x14fbba3fa1fd0fca 0xf5fffc3fc1ff8fff

def z1526 : W := mkw 0x14fbb03f01fd0fca 0xfffff33f31ff8fff

def z1527 : W := mkw 0x8a0445c05e00b031 0x000000c00e007000

def z1528 : W := mkw 0x88044fc01600b031 0x8b000fc03e01f013

def z1529 : W := mkw 0x1e066ffffc000fc0 0x0e800ffffe000fe0

def z1530 : W := mkw 0x0ebeeffffc05000a 0xee7ffffffe018003

def z1531 : W := mkw 0x094dd5c000bae000 0x294ffcc0001e7000

def z1532 : W := mkw 0x0e3eeffffd400a00 0x6e7fffffff800c00

def z1533 : W := mkw 0x097dd5c001fae000 0x797ff3c001f9f000

def z1534 : W := mkw 0x9041100002b8b5f1 0x00000000001870e0

def z1535 : W := mkw 0x147bb03f15f80fc0 0x76fff03f3ff80fe0

def z1536 : W := mkw 0x040ba01700900480 0x204ff003001800e0

def z1537 : W := mkw 0x043ea4bf48000000 0x647ff0ff0e000000

def z1538 : W := mkw 0x14fbba3fa1fd0fca 0xf4ffff3ff1ff8fef

def z1539 : W := mkw 0x0e3eeffffc000000 0x6efffffffe000c1c

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z7,z5,z8])],[(0,[z9,z1,z2,z10,z4,z5,z8]),(0,[z1,z2,z3,z4,z11,z5,z8])],[(0,[z12,z1,z2,z3,z4,z13,z8]),(0,[z1,z2,z3,z4,z5,z8,z14]),(0,[z1,z2,z15,z3,z4,z5,z8]),(0,[z1,z2,z16,z3,z4,z5,z8])],[],[(0,[z1,z2,z17,z3,z4,z5,z8]),(0,[z1,z18,z2,z3,z4,z5,z8]),(0,[z0,z1,z2,z3,z4,z19,z8]),(1,[z1,z20,z2,z4,z21,z8])],[(0,[z1,z22,z2,z3,z4,z13,z8]),(0,[z9,z1,z2,z3,z4,z23,z8]),(0,[z24,z1,z2,z3,z4,z5,z8]),(0,[z25,z1,z2,z26,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z27,z8])],[(0,[z1,z2,z3,z4,z28,z5,z8]),(0,[z1,z29,z2,z3,z4,z13,z8])],[(0,[z30,z1,z2,z3,z4,z13,z8])],[(0,[z1,z31,z2,z3,z4,z5,z8]),(0,[z1,z2,z32,z3,z5,z33,z8])],[(1,[z1,z2,z34,z4,z5,z8]),(1,[z1,z2,z35,z4,z5,z8]),(0,[z36,z1,z2,z3,z4,z13,z8]),(0,[z37,z1,z2,z3,z4,z5,z8])],[(0,[z38,z39,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z40,z4,z5,z8]),(1,[z41,z1,z2,z4,z5,z8]),(0,[z1,z2,z2,z26,z4,z5,z8]),(0,[z42,z1,z2,z3,z4,z23,z8]),(0,[z1,z2,z32,z3,z4,z13,z8]),(0,[z1,z2,z32,z3,z5,z43,z8]),(0,[z44,z1,z2,z3,z4,z8,z45])],[(0,[z1,z2,z3,z4,z5,z46,z8]),(1,[z1,z2,z3,z47,z5,z8]),(0,[z1,z22,z2,z3,z11,z5,z8]),(0,[z1,z2,z48,z3,z4,z5,z8]),(0,[z1,z2,z3,z49,z50,z5,z8])],[(0,[z1,z2,z34,z3,z4,z5,z8]),(0,[z1,z29,z2,z3,z11,z5,z8]),(0,[z1,z2,z3,z4,z13,z8,z14]),(0,[z1,z2,z3,z4,z5,z8,z51])],[(0,[z1,z1,z2,z3,z4,z5,z8]),(0,[z30,z1,z2,z3,z11,z5,z8]),(0,[z1,z2,z3,z4,z23,z52,z8]),(0,[z1,z2,z4,z5,z8,z53,z45])],[(0,[z1,z2,z3,z11,z7,z5,z8]),(0,[z1,z2,z3,z4,z23,z8,z54]),(0,[z1,z2,z3,z4,z55,z5,z8]),(0,[z1,z2,z56,z4,z57,z5,z8])],[(0,[z1,z2,z3,z4,z58,z5,z8]),(0,[z41,z1,z2,z4,z5,z8,z59]),(0,[z1,z2,z3,z11,z11,z5,z8]),(0,[z36,z1,z2,z3,z11,z5,z8])]],
   [[(0,[z1,z2,z3,z4,z5,z8,z60]),(0,[z44,z1,z2,z26,z4,z5,z8]),(0,[z1,z61,z2,z3,z4,z5,z8]),(1,[z1,z62,z2,z3,z4,z8])],[(1,[z1,z2,z63,z4,z5,z8]),(0,[z1,z2,z64,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z65,z8]),(0,[z1,z2,z3,z4,z5,z8,z66]),(0,[z1,z2,z3,z4,z5,z67,z8])],[(0,[z1,z2,z68,z63,z4,z5,z8])],[(0,[z69,z1,z2,z3,z4,z8,z59]),(0,[z1,z2,z26,z63,z4,z5,z8])],[(0,[z70,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z13,z71,z8]),(1,[z1,z2,z4,z5,z72,z8])],[],[(0,[z1,z2,z73,z3,z11,z5,z8]),(0,[z1,z2,z3,z4,z74,z5,z8]),(0,[z75,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z53])],[(0,[z44,z24,z1,z2,z3,z4,z8]),(0,[z1,z2,z3,z4,z76,z5,z8]),(1,[z77,z1,z2,z3,z5,z8]),(0,[z44,z1,z2,z32,z3,z4,z8])],[(0,[z1,z2,z3,z4,z78,z5,z8])],[(0,[z79,z1,z2,z3,z4,z5,z8]),(0,[z1,z80,z2,z3,z4,z13,z8]),(0,[z1,z2,z3,z4,z5,z8,z81]),(1,[z1,z82,z2,z4,z5,z8])],[(0,[z38,z1,z2,z83,z4,z5,z8]),(0,[z1,z2,z84,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z59,z54]),(0,[z1,z2,z85,z63,z4,z5,z8]),(1,[z1,z2,z3,z86,z5,z8]),(1,[z1,z2,z3,z49,z5,z8])],[(0,[z9,z2,z87,z3,z4,z5,z8]),(0,[z1,z2,z88,z3,z4,z5,z8]),(0,[z1,z89,z3,z4,z13,z5,z8]),(0,[z1,z2,z90,z3,z4,z5,z8])],[(0,[z1,z2,z3,z4,z5,z91,z8]),(1,[z1,z2,z26,z4,z13,z8]),(0,[z1,z2,z92,z3,z93,z5,z8]),(0,[z1,z2,z3,z4,z5,z19,z8]),(0,[z1,z2,z3,z4,z5,z8,z94])],[(0,[z1,z95,z2,z3,z4,z5,z8])],[(0,[z1,z96,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z71,z97,z8])],[(1,[z1,z2,z3,z98,z5,z8]),(0,[z1,z2,z26,z4,z99,z5,z8]),(0,[z1,z2,z3,z7,z57,z5,z8])]],
   [[(0,[z9,z100,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z101,z5,z8])],[(0,[z1,z2,z26,z4,z102,z5,z8]),(1,[z1,z2,z3,z103,z5,z8]),(0,[z25,z1,z20,z2,z4,z5,z8])],[(0,[z104,z1,z2,z3,z4,z5,z8])],[(0,[z1,z2,z3,z93,z5,z21,z8]),(0,[z25,z1,z2,z3,z4,z13,z8]),(0,[z1,z2,z3,z105,z4,z5,z8])],[(1,[z1,z2,z3,z106,z5,z8]),(1,[z1,z2,z107,z4,z5,z8]),(0,[z1,z108,z2,z3,z4,z5,z8])],[(0,[z1,z2,z3,z4,z109,z5,z8]),(0,[z110,z1,z2,z3,z4,z5,z8])],[(0,[z9,z1,z2,z3,z11,z5,z8]),(1,[z1,z2,z3,z4,z19,z8]),(0,[z1,z2,z3,z4,z97,z8,z45])],[(0,[z1,z89,z2,z3,z93,z5,z8]),(0,[z1,z2,z111,z3,z4,z5,z8])],[(0,[z1,z20,z2,z63,z4,z5,z8]),(0,[z1,z2,z2,z3,z4,z13,z8]),(0,[z1,z2,z3,z112,z4,z5,z8]),(1,[z1,z2,z3,z4,z8,z113])],[(0,[z1,z2,z3,z114,z4,z5,z8])],[(0,[z39,z1,z22,z3,z4,z5,z8]),(0,[z1,z22,z2,z26,z4,z5,z8]),(0,[z1,z2,z26,z4,z71,z5,z8])],[(0,[z42,z1,z2,z3,z11,z5,z8]),(0,[z1,z2,z3,z4,z5,z115,z8])],[(0,[z1,z2,z26,z116,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z117,z8]),(0,[z1,z118,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z119])],[(0,[z38,z1,z2,z3,z4,z5,z8]),(0,[z39,z1,z2,z3,z4,z23,z8]),(0,[z1,z2,z63,z4,z5,z8,z120])],[(0,[z121,z1,z2,z3,z4,z97,z8]),(0,[z1,z2,z3,z63,z4,z23,z8]),(0,[z1,z2,z3,z11,z101,z5,z8]),(0,[z44,z1,z2,z3,z4,z13,z8])],[(0,[z24,z2,z3,z4,z5,z122,z8]),(0,[z1,z2,z3,z123,z4,z5,z124])]],
   [[(1,[z1,z2,z3,z125,z5,z8]),(0,[z1,z118,z2,z3,z126,z5,z8]),(0,[z1,z127,z2,z3,z93,z5,z8])],[(0,[z1,z128,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z129]),(0,[z1,z2,z3,z4,z5,z130,z8])],[(0,[z1,z2,z3,z4,z131,z5,z8]),(1,[z1,z2,z3,z4,z132,z8]),(0,[z1,z2,z3,z133,z4,z5,z8]),(1,[z1,z2,z85,z4,z5,z130])],[(0,[z134,z1,z2,z3,z4,z5,z8]),(1,[z1,z2,z3,z4,z135,z8]),(0,[z1,z2,z3,z93,z5,z8,z45]),(0,[z1,z2,z3,z136,z4,z5,z8])],[(0,[z137,z1,z2,z3,z4,z5,z8]),(0,[z1,z3,z4,z5,z6,z8,z54])],[(0,[z38,z1,z2,z3,z4,z138,z8])],[(0,[z100,z1,z2,z4,z5,z130,z8]),(0,[z24,z1,z2,z3,z4,z97,z8]),(0,[z1,z2,z139,z63,z4,z5,z8]),(0,[z1,z140,z96,z3,z4,z5,z8]),(0,[z1,z2,z141,z3,z4,z5,z8])],[(1,[z1,z2,z3,z4,z142,z8]),(0,[z1,z2,z3,z4,z5,z122,z8]),(0,[z1,z2,z143,z3,z11,z5,z8])],[(0,[z144,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z145,z8]),(0,[z1,z2,z3,z4,z5,z8,z124])],[(0,[z1,z2,z3,z146,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z147,z8]),(0,[z1,z2,z26,z4,z148,z5,z8])],[(0,[z2,z87,z3,z116,z4,z5,z8]),(0,[z1,z2,z3,z4,z99,z23,z8])],[(0,[z9,z1,z2,z87,z4,z5,z8]),(0,[z1,z2,z3,z149,z4,z23,z8]),(0,[z1,z2,z3,z4,z13,z130,z8]),(0,[z1,z2,z3,z4,z150,z5,z8]),(0,[z1,z151,z2,z3,z4,z5,z8])],[(0,[z30,z1,z2,z3,z57,z5,z8]),(0,[z1,z108,z2,z3,z152,z5,z8]),(0,[z1,z2,z3,z4,z5,z33,z8])],[(0,[z1,z2,z3,z83,z4,z5,z8]),(0,[z1,z2,z26,z4,z7,z5,z8]),(0,[z1,z2,z3,z4,z5,z153,z8])],[(1,[z1,z2,z3,z40,z4,z8]),(0,[z1,z2,z3,z4,z5,z5,z8]),(0,[z1,z2,z26,z4,z11,z5,z8]),(0,[z1,z2,z3,z4,z23,z6,z8]),(0,[z36,z1,z2,z3,z57,z5,z8]),(0,[z1,z2,z3,z4,z5,z43,z8])],[(0,[z1,z2,z3,z4,z154,z5,z8]),(0,[z1,z2,z3,z4,z5,z155,z8]),(0,[z1,z2,z3,z11,z5,z130,z8]),(1,[z1,z3,z4,z13,z23,z8])]],
   [[(0,[z1,z2,z3,z125,z4,z5,z8]),(0,[z156,z1,z2,z3,z4,z5,z8]),(0,[z157,z1,z2,z10,z3,z5,z8]),(0,[z1,z2,z3,z158,z4,z5,z8])],[(0,[z1,z2,z3,z4,z13,z122,z8]),(0,[z159,z1,z2,z3,z4,z23,z8]),(0,[z1,z3,z93,z4,z11,z5,z8]),(0,[z160,z1,z2,z3,z4,z5,z8])],[(0,[z161,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z50,z23,z8])],[(0,[z1,z2,z3,z57,z5,z33,z8]),(0,[z1,z2,z3,z162,z4,z57,z8])],[(0,[z1,z2,z87,z63,z4,z5,z8]),(0,[z1,z2,z3,z4,z163,z5,z8])],[(0,[z1,z164,z2,z3,z4,z5,z8]),(0,[z1,z165,z2,z3,z116,z4,z8]),(0,[z9,z1,z2,z26,z4,z5,z8]),(0,[z1,z2,z3,z166,z4,z5,z8]),(0,[z1,z2,z3,z11,z5,z122,z8]),(0,[z1,z2,z10,z63,z4,z5,z8]),(0,[z1,z2,z167,z3,z93,z5,z8]),(0,[z1,z2,z3,z4,z168,z5,z8]),(0,[z1,z2,z3,z57,z5,z43,z8]),(0,[z1,z2,z3,z4,z5,z8,z169])],[(0,[z1,z2,z3,z4,z5,z138,z8]),(0,[z100,z1,z2,z170,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z171,z8]),(0,[z1,z127,z2,z35,z4,z5,z8]),(0,[z1,z2,z172,z3,z4,z5,z8]),(0,[z36,z1,z2,z3,z5,z8,z124])],[(0,[z1,z2,z3,z116,z4,z23,z8]),(0,[z1,z127,z2,z173,z4,z5,z8])],[(0,[z39,z1,z2,z3,z4,z13,z8]),(1,[z1,z2,z26,z93,z5,z8]),(0,[z1,z2,z3,z4,z13,z43,z8]),(0,[z1,z174,z2,z3,z4,z5,z8]),(0,[z1,z175,z2,z3,z4,z5,z8])],[(0,[z1,z2,z176,z3,z4,z5,z8])],[(0,[z30,z1,z2,z3,z5,z43,z8]),(0,[z42,z1,z2,z26,z4,z5,z8])],[(1,[z1,z2,z3,z93,z23,z8]),(0,[z177,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z178,z3,z4,z5,z8])],[(0,[z1,z2,z3,z11,z5,z43,z8])],[],[(0,[z39,z1,z2,z3,z11,z5,z8]),(0,[z1,z96,z2,z3,z4,z179,z8]),(0,[z1,z2,z3,z4,z5,z180,z8])],[(0,[z1,z2,z3,z63,z11,z5,z8]),(0,[z25,z1,z2,z3,z93,z5,z8]),(0,[z1,z2,z3,z4,z181,z5,z8]),(0,[z1,z2,z3,z4,z182,z5,z8])]],
   [[(0,[z1,z2,z3,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z183,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z184]),(0,[z185,z1,z2,z3,z93,z5,z8]),(0,[z1,z29,z2,z3,z4,z186,z8]),(0,[z1,z2,z3,z4,z5,z8,z187])],[(0,[z188,z1,z2,z3,z4,z5,z8]),(1,[z1,z2,z4,z5,z8,z53])],[],[(0,[z1,z2,z3,z4,z23,z97,z8]),(1,[z1,z2,z32,z3,z33,z8])],[(0,[z189,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z2,z3,z93,z5,z8]),(0,[z1,z2,z190,z3,z4,z5,z8])],[(0,[z100,z1,z2,z3,z4,z5,z8]),(0,[z121,z1,z2,z3,z4,z23,z8]),(0,[z1,z2,z191,z3,z4,z5,z8])],[(0,[z1,z2,z3,z4,z5,z8,z192])],[(0,[z1,z2,z193,z63,z4,z5,z8])],[],[(0,[z25,z9,z1,z2,z4,z5,z8]),(0,[z194,z1,z2,z3,z4,z5,z8]),(0,[z1,z20,z2,z3,z4,z57,z8])],[(0,[z195,z1,z2,z3,z4,z5,z8]),(0,[z1,z140,z2,z3,z4,z196,z8]),(0,[z44,z1,z2,z3,z93,z5,z8]),(0,[z1,z2,z197,z3,z4,z13,z8])],[(1,[z1,z2,z198,z4,z5,z8]),(0,[z1,z2,z63,z4,z50,z5,z8]),(0,[z1,z2,z167,z3,z199,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z200])],[(0,[z159,z1,z2,z3,z4,z13,z8])],[(0,[z24,z1,z2,z3,z4,z23,z8]),(0,[z1,z201,z2,z3,z4,z5,z8]),(0,[z1,z2,z202,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z50,z13,z8]),(0,[z36,z1,z2,z3,z123,z5,z8])],[(0,[z203,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z11,z5,z8,z184])],[(0,[z204,z1,z2,z26,z4,z5,z8]),(0,[z1,z89,z2,z205,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z206])]],
   [[(0,[z1,z207,z2,z3,z4,z5,z8]),(0,[z208,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z170,z63,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z209])],[(0,[z9,z1,z20,z2,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z210,z8])],[(0,[z211,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z63,z4,z5,z8,z59]),(0,[z159,z1,z2,z3,z11,z5,z8]),(0,[z212,z1,z2,z3,z4,z23,z8]),(0,[z1,z2,z213,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z214,z5,z8])],[(0,[z9,z1,z2,z3,z4,z13,z8])],[],[(0,[z1,z2,z3,z4,z5,z215,z8]),(1,[z1,z2,z3,z5,z8,z216]),(0,[z1,z217,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z218,z8]),(0,[z219,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z220,z4,z5,z8]),(0,[z221,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z222])],[(1,[z1,z2,z3,z93,z13,z8])],[(0,[z121,z1,z2,z3,z4,z99,z8]),(0,[z1,z2,z63,z4,z5,z223,z8]),(0,[z224,z1,z2,z3,z4,z5,z8])],[(0,[z1,z2,z3,z116,z11,z5,z8]),(0,[z42,z1,z2,z3,z4,z13,z8])],[(0,[z1,z118,z108,z3,z4,z5,z8]),(0,[z0,z1,z2,z3,z4,z5,z8])],[(0,[z225,z1,z2,z3,z4,z5,z8]),(0,[z226,z1,z2,z3,z4,z5,z8])],[(0,[z227,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z23,z228,z8])],[(1,[z1,z2,z3,z4,z5,z229]),(0,[z1,z2,z3,z4,z5,z52,z8])],[(0,[z39,z1,z2,z26,z4,z5,z8])],[(0,[z157,z1,z2,z3,z4,z5,z8]),(0,[z159,z1,z2,z3,z4,z5,z59]),(0,[z1,z2,z3,z4,z5,z179,z8]),(0,[z1,z230,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z231,z4,z5,z8]),(0,[z232,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z4,z5,z130,z8,z120])],[(0,[z1,z2,z233,z3,z116,z5,z8]),(0,[z1,z2,z234,z63,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z235,z8]),(0,[z1,z2,z10,z4,z7,z5,z8])]],
   [[(0,[z121,z1,z2,z3,z4,z13,z8])],[(0,[z1,z2,z26,z236,z4,z5,z8]),(0,[z79,z1,z2,z3,z4,z23,z8]),(0,[z1,z2,z3,z4,z5,z8,z237]),(0,[z1,z2,z3,z4,z23,z8,z45])],[(0,[z38,z1,z2,z3,z4,z5,z215]),(0,[z1,z2,z3,z4,z5,z238,z8]),(0,[z1,z22,z2,z3,z239,z5,z8])],[(0,[z240,z1,z2,z3,z4,z5,z8]),(0,[z241,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z57,z5,z8])],[(0,[z1,z22,z2,z3,z93,z5,z8]),(0,[z1,z165,z2,z3,z4,z5,z8])],[(0,[z242,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z243,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z244]),(0,[z1,z29,z2,z3,z93,z5,z8])],[(0,[z30,z1,z2,z3,z93,z5,z8]),(0,[z121,z1,z2,z3,z11,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z245])],[(0,[z1,z2,z3,z4,z246,z5,z8]),(0,[z1,z2,z3,z247,z4,z5,z8]),(0,[z248,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z167,z4,z50,z5,z8]),(1,[z1,z2,z3,z162,z57,z8])],[(0,[z36,z1,z2,z3,z93,z5,z8])],[(0,[z1,z2,z32,z3,z93,z5,z8]),(0,[z249,z1,z2,z3,z4,z5,z8])],[(0,[z1,z2,z250,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z251]),(0,[z1,z2,z3,z11,z5,z52,z8]),(0,[z1,z2,z3,z4,z23,z23,z8])],[(0,[z1,z252,z2,z3,z4,z5,z8]),(0,[z1,z2,z26,z4,z5,z43,z8]),(0,[z1,z29,z3,z4,z5,z6,z8])],[(0,[z1,z2,z26,z4,z5,z155,z8])],[(0,[z1,z2,z253,z63,z4,z5,z8]),(1,[z1,z3,z93,z11,z5,z8]),(0,[z1,z254,z2,z3,z4,z5,z8]),(0,[z1,z2,z68,z170,z4,z5,z8]),(0,[z25,z1,z2,z3,z4,z5,z130])],[(0,[z24,z1,z2,z3,z11,z5,z8]),(0,[z1,z2,z255,z3,z4,z5,z8]),(0,[z1,z2,z68,z3,z162,z5,z8])],[(0,[z1,z2,z3,z4,z256,z5,z8]),(0,[z1,z2,z3,z4,z5,z257,z8]),(0,[z1,z2,z258,z167,z3,z5,z8]),(0,[z1,z259,z2,z3,z4,z5,z8])]],
   [[(1,[z1,z2,z260,z4,z5,z8]),(0,[z1,z2,z3,z261,z4,z5,z8])],[(0,[z159,z1,z2,z26,z4,z5,z8]),(0,[z1,z140,z2,z262,z4,z5,z8]),(0,[z1,z2,z3,z11,z57,z5,z8]),(0,[z1,z2,z3,z4,z5,z263,z8])],[(0,[z38,z1,z22,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z264]),(0,[z44,z1,z2,z3,z162,z4,z8])],[(0,[z1,z265,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z11,z243,z5,z8]),(0,[z1,z266,z2,z3,z4,z5,z8])],[(0,[z1,z118,z2,z3,z4,z23,z8]),(0,[z1,z267,z2,z3,z4,z5,z8])],[(0,[z38,z1,z2,z3,z4,z23,z8]),(0,[z1,z2,z3,z4,z268,z5,z8]),(0,[z1,z2,z3,z4,z13,z8,z124]),(0,[z1,z2,z3,z4,z5,z269,z8])],[(0,[z1,z270,z2,z3,z4,z5,z8]),(0,[z271,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z272,z8])],[(0,[z1,z2,z3,z4,z5,z273,z8])],[(0,[z1,z2,z274,z3,z4,z5,z8]),(0,[z1,z89,z2,z63,z4,z5,z8]),(0,[z1,z2,z260,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z71,z23,z8])],[(0,[z275,z1,z2,z3,z4,z5,z8]),(1,[z1,z140,z3,z11,z5,z8]),(0,[z1,z2,z3,z11,z5,z8,z124]),(0,[z1,z2,z3,z4,z13,z33,z8]),(0,[z1,z2,z276,z3,z4,z5,z8]),(0,[z1,z277,z2,z3,z4,z5,z8])],[(0,[z1,z2,z34,z4,z278,z5,z8]),(0,[z1,z2,z63,z63,z4,z5,z8]),(0,[z1,z140,z2,z3,z4,z23,z8]),(0,[z1,z2,z3,z162,z4,z33,z8])],[(1,[z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z279,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z13,z5,z8]),(0,[z280,z1,z2,z3,z4,z5,z8])],[(0,[z1,z2,z281,z3,z4,z5,z8]),(0,[z1,z2,z3,z236,z4,z23,z8]),(0,[z1,z2,z3,z4,z5,z282,z8]),(0,[z1,z2,z3,z63,z4,z13,z8]),(0,[z1,z2,z68,z3,z4,z5,z8]),(0,[z1,z2,z3,z162,z4,z5,z8])],[(0,[z1,z2,z283,z3,z4,z5,z8]),(0,[z1,z2,z26,z3,z4,z5,z8]),(0,[z1,z2,z3,z11,z5,z33,z8])],[(1,[z121,z2,z3,z4,z99,z8]),(0,[z1,z2,z3,z5,z8,z216,z59]),(0,[z284,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z285,z4,z5,z8])],[(0,[z9,z1,z2,z3,z93,z5,z8])]],
   [[(0,[z189,z1,z3,z4,z5,z8,z59]),(0,[z1,z286,z2,z3,z4,z5,z8]),(0,[z1,z118,z3,z63,z4,z5,z8]),(0,[z287,z1,z2,z26,z4,z5,z8]),(0,[z1,z2,z3,z4,z288,z5,z8])],[(0,[z1,z127,z2,z63,z4,z5,z8]),(0,[z1,z2,z289,z3,z4,z5,z8]),(0,[z1,z2,z3,z162,z4,z50,z8])],[(0,[z79,z1,z2,z3,z11,z5,z8]),(0,[z1,z2,z290,z63,z4,z5,z8])],[(1,[z1,z2,z3,z4,z138,z8]),(0,[z291,z1,z2,z3,z4,z5,z8]),(0,[z292,z1,z2,z3,z4,z23,z8]),(0,[z1,z293,z2,z3,z4,z5,z8])],[(0,[z1,z2,z85,z3,z4,z5,z8])],[(0,[z121,z1,z2,z26,z4,z5,z8]),(0,[z1,z20,z2,z4,z7,z5,z8]),(0,[z1,z2,z3,z4,z294,z5,z8])],[(1,[z1,z2,z295,z3,z4,z8]),(0,[z1,z2,z63,z4,z99,z5,z8]),(1,[z1,z2,z3,z4,z163,z8]),(0,[z25,z1,z2,z4,z5,z8,z120]),(0,[z1,z2,z3,z4,z5,z296,z8])],[(0,[z30,z1,z2,z3,z278,z5,z8]),(0,[z297,z1,z2,z3,z4,z5,z8])],[(0,[z1,z2,z3,z4,z5,z298,z8]),(0,[z1,z2,z3,z4,z5,z8,z299])],[(0,[z1,z108,z2,z3,z300,z5,z8]),(0,[z1,z2,z3,z11,z13,z5,z8]),(0,[z1,z2,z3,z93,z5,z8,z120]),(0,[z1,z2,z3,z4,z301,z5,z8]),(1,[z1,z2,z3,z302,z5,z8])],[(0,[z1,z2,z303,z3,z4,z5,z8]),(0,[z1,z2,z3,z304,z4,z5,z8])],[(0,[z1,z305,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z306,z11,z5,z8]),(0,[z1,z2,z3,z4,z7,z23,z8]),(1,[z1,z2,z3,z4,z180,z8]),(0,[z1,z2,z4,z50,z5,z130,z8])],[(0,[z1,z2,z3,z307,z4,z5,z8]),(0,[z121,z1,z2,z32,z3,z4,z8]),(0,[z1,z2,z3,z4,z11,z23,z8])],[(1,[z100,z2,z116,z4,z5,z8]),(0,[z24,z1,z2,z26,z4,z5,z8]),(0,[z1,z108,z2,z3,z11,z5,z8]),(0,[z1,z2,z3,z4,z5,z6,z8])],[(0,[z1,z2,z3,z308,z4,z5,z8]),(0,[z79,z1,z2,z3,z4,z5,z59]),(0,[z110,z1,z2,z3,z11,z5,z8])],[(0,[z309,z1,z2,z3,z4,z5,z8])]],
   [[(0,[z1,z2,z3,z310,z4,z5,z8]),(0,[z1,z2,z3,z4,z311,z5,z8]),(0,[z1,z2,z10,z4,z5,z130,z8]),(0,[z1,z20,z2,z3,z4,z33,z8])],[(0,[z1,z2,z63,z4,z71,z5,z8])],[(0,[z1,z2,z63,z4,z312,z5,z8]),(0,[z1,z2,z313,z3,z4,z5,z8]),(0,[z1,z20,z2,z3,z4,z5,z8])],[(0,[z314,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z315,z5,z8]),(1,[z1,z2,z3,z152,z5,z8])],[(0,[z24,z1,z2,z32,z3,z4,z8]),(0,[z1,z2,z3,z4,z5,z8,z316]),(0,[z317,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z23,z21,z8]),(0,[z1,z2,z3,z4,z312,z13,z8]),(1,[z1,z2,z318,z4,z5,z8])],[(0,[z1,z2,z3,z116,z4,z13,z8]),(0,[z157,z1,z2,z68,z3,z5,z8]),(0,[z319,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z63,z236,z4,z5,z8]),(0,[z1,z2,z3,z320,z4,z5,z8]),(0,[z1,z118,z2,z3,z11,z5,z8]),(0,[z1,z140,z2,z3,z4,z13,z8]),(0,[z36,z1,z2,z3,z4,z5,z124]),(0,[z1,z2,z4,z5,z8,z169,z124])],[(0,[z38,z1,z2,z3,z11,z5,z8]),(0,[z1,z321,z2,z3,z4,z5,z8]),(0,[z79,z159,z2,z3,z4,z5,z8]),(0,[z1,z2,z167,z63,z4,z5,z8]),(1,[z1,z2,z3,z5,z322,z8])],[(0,[z1,z2,z3,z236,z4,z13,z8]),(0,[z1,z2,z3,z4,z5,z323,z8]),(0,[z1,z2,z3,z4,z13,z6,z8]),(0,[z1,z62,z2,z3,z4,z8,z120])],[(0,[z1,z2,z3,z93,z4,z5,z8]),(0,[z324,z1,z2,z3,z4,z5,z8])],[(0,[z100,z1,z2,z10,z4,z5,z8]),(0,[z1,z2,z64,z26,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z196,z8]),(0,[z1,z325,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z326])],[(0,[z1,z2,z3,z93,z5,z327,z8]),(0,[z1,z2,z63,z4,z5,z328,z8])],[(0,[z1,z2,z3,z4,z239,z5,z8]),(0,[z1,z2,z3,z4,z5,z329,z8]),(0,[z1,z140,z2,z3,z11,z5,z8]),(0,[z1,z2,z3,z11,z5,z6,z8]),(0,[z330,z1,z2,z3,z4,z5,z8])],[(0,[z1,z2,z3,z331,z4,z5,z8]),(1,[z1,z2,z63,z4,z23,z8]),(0,[z1,z2,z170,z10,z3,z5,z8]),(0,[z1,z2,z3,z4,z5,z332,z8])],[(0,[z159,z2,z193,z3,z4,z5,z8]),(0,[z100,z1,z2,z3,z4,z23,z8]),(0,[z1,z2,z3,z236,z11,z5,z8]),(0,[z1,z2,z3,z333,z4,z5,z8])],[(0,[z1,z2,z3,z4,z5,z334,z8]),(0,[z1,z2,z3,z4,z335,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z336]),(0,[z1,z2,z3,z4,z337,z5,z8])],[]],
   [[(0,[z1,z2,z63,z4,z5,z8,z338]),(0,[z1,z2,z139,z3,z4,z5,z8]),(0,[z1,z2,z26,z4,z57,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z54])],[(0,[z25,z100,z1,z2,z4,z5,z8]),(0,[z79,z1,z2,z26,z4,z5,z8]),(0,[z41,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z26,z4,z5,z130,z8]),(0,[z1,z2,z10,z3,z162,z5,z8])],[(0,[z24,z1,z2,z3,z4,z99,z8]),(0,[z1,z339,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z97,z8])],[(0,[z1,z2,z3,z4,z340,z5,z8]),(0,[z341,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z8,z342,z120])],[(0,[z1,z2,z63,z4,z7,z5,z8])],[(0,[z1,z2,z3,z4,z5,z343,z8]),(0,[z1,z2,z63,z4,z11,z5,z8]),(0,[z1,z127,z3,z4,z5,z23,z8])],[(0,[z1,z96,z2,z26,z4,z5,z8]),(0,[z1,z2,z3,z4,z7,z13,z8])],[(0,[z39,z1,z2,z3,z93,z5,z8]),(0,[z157,z1,z2,z3,z236,z5,z8]),(0,[z1,z2,z26,z4,z5,z122,z8]),(0,[z1,z2,z3,z4,z11,z13,z8])],[(0,[z1,z2,z3,z63,z93,z5,z8]),(0,[z1,z2,z26,z4,z5,z8,z124]),(0,[z1,z2,z3,z344,z4,z5,z8]),(0,[z1,z2,z3,z4,z345,z23,z8]),(0,[z1,z2,z3,z4,z23,z346,z8]),(0,[z1,z2,z85,z4,z5,z130,z8])],[(0,[z2,z3,z236,z4,z278,z5,z8]),(0,[z1,z347,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z348,z4,z5,z8]),(0,[z1,z96,z2,z3,z4,z23,z8])],[(0,[z349,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z350,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z13,z8,z54])],[(1,[z1,z2,z83,z4,z5,z8]),(0,[z24,z1,z2,z3,z4,z13,z8]),(0,[z1,z2,z3,z4,z5,z8,z351]),(1,[z1,z2,z3,z4,z179,z8])],[(0,[z1,z108,z2,z26,z4,z5,z8]),(0,[z1,z2,z26,z4,z5,z33,z8]),(0,[z1,z2,z3,z4,z13,z97,z8]),(0,[z1,z2,z3,z4,z5,z8,z352])],[(0,[z1,z2,z3,z4,z353,z5,z8]),(0,[z39,z1,z3,z4,z5,z6,z8]),(0,[z1,z354,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z355]),(0,[z1,z2,z3,z162,z4,z97,z8])],[(0,[z1,z2,z87,z3,z4,z5,z8]),(0,[z1,z2,z3,z11,z5,z8,z54]),(1,[z1,z2,z141,z3,z5,z8])],[(1,[z1,z2,z356,z3,z5,z8]),(0,[z1,z108,z2,z3,z4,z23,z8]),(0,[z1,z2,z10,z3,z4,z5,z8])]],
   [[(1,[z1,z3,z4,z5,z8,z357]),(0,[z1,z2,z3,z11,z5,z97,z8])],[(0,[z1,z140,z3,z4,z11,z5,z8])],[(0,[z44,z1,z20,z2,z3,z4,z8])],[(0,[z1,z2,z198,z3,z4,z5,z8]),(0,[z1,z2,z32,z170,z3,z5,z8]),(0,[z1,z2,z3,z4,z199,z5,z8]),(1,[z1,z2,z4,z5,z8,z169])],[(0,[z1,z118,z2,z26,z4,z5,z8]),(0,[z25,z1,z2,z4,z50,z5,z8])],[(0,[z38,z1,z2,z26,z4,z5,z8]),(0,[z1,z2,z17,z4,z278,z5,z8]),(0,[z358,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z149,z93,z5,z8]),(0,[z1,z2,z3,z4,z359,z5,z8]),(0,[z360,z1,z2,z3,z4,z5,z8])],[(0,[z1,z2,z356,z3,z5,z122,z8]),(1,[z189,z1,z3,z4,z5,z8]),(0,[z1,z361,z2,z3,z4,z5,z8]),(0,[z1,z20,z2,z4,z5,z130,z8])],[(0,[z1,z2,z3,z4,z5,z8,z229]),(1,[z1,z2,z63,z4,z13,z8]),(0,[z1,z2,z3,z4,z5,z362,z8])],[(0,[z1,z2,z3,z4,z363,z5,z8]),(0,[z1,z2,z26,z4,z13,z5,z8])],[(0,[z1,z2,z26,z162,z4,z5,z8]),(0,[z1,z2,z197,z3,z93,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z364]),(1,[z1,z127,z3,z4,z23,z8]),(1,[z1,z2,z365,z4,z5,z8]),(0,[z366,z1,z2,z3,z4,z5,z8])],[(0,[z1,z2,z3,z4,z5,z228,z8]),(0,[z1,z140,z2,z26,z4,z5,z8])],[(0,[z159,z1,z2,z3,z93,z5,z8])],[(0,[z1,z2,z367,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z8,z351,z59])],[(1,[z1,z2,z63,z11,z5,z8]),(0,[z1,z2,z170,z4,z7,z5,z8])],[(0,[z368,z1,z2,z3,z4,z5,z8]),(0,[z369,z1,z2,z3,z4,z5,z8]),(0,[z100,z1,z2,z3,z11,z5,z8]),(0,[z1,z2,z3,z4,z278,z5,z8]),(0,[z1,z2,z3,z93,z5,z8,z59]),(0,[z1,z2,z3,z4,z5,z327,z54]),(0,[z1,z2,z3,z4,z5,z8,z370]),(0,[z1,z2,z3,z371,z4,z5,z8])],[(0,[z1,z22,z2,z3,z47,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z372]),(0,[z1,z2,z3,z4,z5,z373,z8]),(0,[z79,z1,z2,z3,z4,z13,z8]),(0,[z1,z108,z2,z3,z4,z268,z8])]],
   [[(0,[z30,z157,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z374,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z45])],[(0,[z1,z2,z3,z4,z5,z375,z8]),(0,[z1,z2,z3,z116,z93,z5,z8]),(0,[z1,z2,z376,z3,z4,z5,z8])],[(1,[z1,z2,z3,z126,z5,z8]),(0,[z377,z1,z2,z63,z4,z5,z8])],[(0,[z1,z2,z378,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z379,z5,z8]),(0,[z1,z380,z2,z3,z4,z5,z8])],[(0,[z39,z22,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z381,z4,z5,z8]),(0,[z1,z96,z2,z3,z4,z13,z8]),(0,[z1,z2,z3,z382,z4,z5,z8]),(0,[z1,z2,z3,z4,z8,z113,z124])],[(0,[z1,z22,z2,z63,z4,z5,z8])],[(0,[z1,z29,z2,z63,z4,z5,z8]),(0,[z1,z2,z3,z4,z101,z13,z8]),(0,[z383,z1,z2,z3,z4,z5,z8])],[(0,[z1,z384,z2,z3,z4,z5,z8]),(0,[z30,z1,z2,z63,z4,z5,z8]),(0,[z42,z1,z2,z3,z93,z5,z8]),(0,[z1,z29,z2,z3,z4,z5,z54]),(0,[z1,z385,z2,z3,z4,z5,z8]),(0,[z1,z2,z167,z3,z4,z57,z8])],[(0,[z1,z2,z3,z4,z5,z8,z386]),(0,[z1,z387,z2,z3,z4,z5,z8])],[(0,[z1,z388,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z98,z5,z8]),(0,[z36,z1,z2,z63,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z23,z8]),(0,[z1,z2,z3,z4,z132,z5,z8])],[(0,[z1,z2,z32,z63,z4,z5,z8]),(0,[z1,z108,z2,z3,z4,z13,z8]),(0,[z1,z2,z26,z4,z5,z6,z8]),(0,[z1,z96,z2,z3,z11,z5,z8]),(0,[z1,z2,z3,z4,z13,z8,z45]),(0,[z1,z2,z170,z3,z4,z5,z8])],[(0,[z1,z2,z3,z4,z5,z8,z389]),(0,[z1,z2,z3,z390,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z391,z8]),(0,[z1,z2,z3,z4,z5,z8,z392])],[(0,[z393,z1,z2,z3,z4,z5,z8])],[(0,[z1,z2,z3,z123,z4,z5,z8])],[(0,[z1,z2,z3,z4,z106,z5,z8]),(1,[z38,z193,z3,z4,z5,z8]),(0,[z77,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z327,z6]),(0,[z1,z2,z3,z4,z394,z5,z8]),(0,[z1,z2,z3,z11,z5,z8,z45]),(1,[z1,z2,z3,z395,z5,z8])],[(0,[z121,z1,z2,z3,z93,z5,z8]),(0,[z1,z2,z3,z396,z4,z5,z8])]],
   [[(0,[z159,z2,z3,z4,z5,z327,z8]),(0,[z1,z2,z68,z10,z4,z5,z8]),(1,[z36,z1,z2,z3,z5,z124])],[(0,[z1,z2,z26,z85,z4,z5,z8])],[(0,[z1,z118,z2,z3,z4,z13,z8]),(0,[z1,z2,z3,z262,z4,z5,z8]),(0,[z1,z397,z2,z3,z4,z5,z8])],[(0,[z38,z1,z2,z3,z4,z13,z8]),(0,[z100,z1,z2,z87,z4,z5,z8]),(0,[z398,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z13,z23,z8]),(1,[z1,z2,z220,z4,z5,z8])],[(0,[z1,z2,z68,z3,z4,z23,z8]),(0,[z1,z2,z3,z162,z4,z23,z8]),(0,[z1,z2,z85,z3,z4,z5,z120])],[(0,[z1,z2,z63,z4,z5,z130,z8]),(0,[z1,z2,z26,z93,z4,z5,z8])],[(0,[z69,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z399,z23,z8]),(0,[z1,z29,z2,z3,z103,z5,z8])],[(0,[z157,z1,z2,z3,z11,z5,z8]),(0,[z24,z1,z2,z3,z93,z5,z8]),(0,[z1,z2,z3,z11,z5,z23,z8]),(0,[z1,z29,z2,z3,z4,z5,z6])],[(0,[z1,z22,z2,z107,z4,z5,z8]),(0,[z1,z2,z3,z4,z400,z5,z8]),(0,[z1,z2,z3,z4,z23,z327,z8]),(1,[z1,z2,z3,z401,z5,z8])],[(0,[z402,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z234,z3,z4,z5,z8])],[(0,[z1,z2,z3,z403,z4,z5,z8]),(0,[z1,z2,z170,z3,z4,z180,z8]),(0,[z1,z20,z2,z3,z4,z50,z8])],[(0,[z1,z2,z63,z4,z5,z122,z8])],[(0,[z157,z2,z3,z4,z278,z5,z8]),(0,[z1,z2,z3,z4,z5,z404,z8]),(0,[z1,z2,z405,z3,z4,z5,z8]),(0,[z1,z2,z63,z4,z5,z8,z124])],[(0,[z100,z1,z2,z26,z4,z5,z8]),(0,[z1,z2,z26,z4,z5,z8,z54]),(0,[z1,z2,z3,z4,z5,z8,z406])],[],[(0,[z1,z2,z26,z4,z5,z97,z8])]],
   [[(0,[z9,z1,z2,z63,z4,z5,z8]),(0,[z1,z2,z63,z4,z5,z33,z8])],[(0,[z38,z2,z193,z3,z4,z5,z8]),(0,[z1,z2,z3,z93,z236,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z407]),(0,[z408,z1,z2,z3,z4,z5,z8]),(0,[z409,z1,z2,z3,z4,z5,z8])],[(1,[z1,z165,z2,z3,z4,z8]),(0,[z1,z2,z63,z4,z5,z43,z8]),(0,[z1,z2,z303,z3,z4,z23,z8])],[(0,[z25,z1,z2,z63,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z410])],[(0,[z1,z2,z411,z3,z4,z5,z8]),(0,[z36,z30,z1,z2,z3,z5,z8]),(0,[z1,z2,z3,z4,z306,z5,z8]),(1,[z1,z2,z3,z412,z5,z8]),(1,[z1,z2,z68,z170,z5,z8])],[(0,[z38,z1,z2,z84,z4,z5,z8]),(0,[z1,z2,z3,z4,z13,z99,z8]),(0,[z1,z2,z3,z4,z5,z8,z413]),(0,[z1,z2,z26,z4,z5,z8,z244])],[(0,[z414,z1,z2,z3,z4,z5,z8]),(0,[z1,z118,z2,z3,z415,z5,z8]),(0,[z1,z2,z3,z152,z4,z5,z8]),(1,[z1,z2,z3,z4,z196,z8]),(0,[z416,z1,z2,z3,z4,z5,z8])],[(0,[z1,z2,z92,z3,z4,z5,z8]),(0,[z1,z417,z2,z3,z4,z5,z8]),(0,[z1,z29,z2,z3,z4,z132,z8])],[(0,[z1,z2,z2,z63,z4,z5,z8]),(0,[z418,z1,z2,z3,z93,z5,z8])],[(0,[z1,z419,z2,z3,z4,z5,z8])],[(0,[z420,z1,z2,z3,z4,z5,z8]),(0,[z421,z1,z2,z3,z4,z5,z8])],[(0,[z1,z22,z2,z3,z4,z142,z8]),(0,[z79,z1,z2,z3,z93,z5,z8]),(0,[z1,z2,z3,z4,z168,z13,z8])],[(0,[z1,z422,z2,z3,z4,z5,z8])],[(0,[z1,z2,z4,z423,z5,z122,z8])],[(0,[z44,z1,z2,z63,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z424]),(0,[z1,z2,z170,z4,z5,z130,z8])],[(0,[z44,z1,z2,z3,z4,z5,z97])]],
   [[(1,[z39,z22,z3,z4,z5,z8]),(1,[z1,z2,z3,z300,z5,z8])],[(0,[z1,z2,z3,z4,z425,z5,z8]),(0,[z1,z2,z426,z3,z4,z5,z8]),(0,[z44,z1,z2,z3,z4,z71,z8])],[(0,[z1,z2,z3,z93,z99,z5,z8]),(0,[z427,z1,z2,z63,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z428,z8]),(0,[z1,z89,z2,z3,z4,z5,z8])],[(0,[z1,z2,z429,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z21,z8])],[(0,[z9,z1,z2,z4,z50,z5,z8]),(0,[z121,z1,z20,z2,z3,z4,z8]),(0,[z77,z1,z2,z3,z5,z8,z59]),(0,[z1,z96,z2,z191,z4,z5,z8]),(0,[z0,z1,z2,z3,z4,z23,z8]),(0,[z1,z430,z2,z3,z4,z5,z8]),(0,[z1,z2,z68,z3,z7,z5,z8]),(1,[z1,z2,z56,z4,z5,z8])],[(0,[z1,z2,z68,z3,z11,z5,z8]),(0,[z1,z2,z3,z162,z11,z5,z8]),(0,[z431,z1,z2,z3,z4,z5,z8])],[(0,[z1,z2,z3,z4,z5,z432,z8]),(0,[z157,z1,z2,z26,z4,z5,z8]),(0,[z1,z2,z26,z3,z11,z5,z8]),(0,[z0,z1,z2,z433,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z434])],[(0,[z121,z1,z2,z3,z162,z4,z8])],[(1,[z1,z2,z3,z4,z8,z351]),(0,[z1,z2,z3,z4,z435,z5,z8]),(0,[z1,z2,z436,z3,z4,z5,z8])],[(0,[z100,z1,z20,z2,z4,z5,z8]),(0,[z9,z1,z2,z116,z4,z5,z8]),(0,[z157,z1,z2,z3,z4,z23,z8]),(0,[z1,z230,z2,z3,z4,z23,z8])],[(0,[z1,z2,z289,z3,z11,z5,z8]),(0,[z1,z2,z3,z93,z50,z5,z8])],[(0,[z100,z1,z2,z3,z4,z13,z8]),(0,[z1,z2,z26,z4,z278,z5,z8]),(0,[z1,z127,z2,z3,z4,z5,z8]),(0,[z1,z2,z32,z3,z4,z57,z8]),(0,[z1,z2,z3,z4,z437,z5,z8])],[(0,[z438,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z290,z3,z4,z5,z8])],[(0,[z1,z2,z439,z3,z4,z5,z8]),(0,[z1,z2,z26,z4,z5,z8,z45]),(0,[z1,z2,z3,z93,z71,z5,z8]),(0,[z1,z2,z3,z4,z13,z21,z8]),(0,[z1,z2,z3,z4,z5,z8,z440])],[(0,[z1,z2,z3,z4,z441,z5,z8]),(0,[z1,z2,z442,z3,z4,z278,z8]),(0,[z1,z118,z2,z3,z93,z5,z8]),(0,[z1,z2,z3,z4,z57,z23,z8]),(0,[z1,z2,z3,z162,z4,z21,z8])],[(0,[z38,z1,z2,z3,z93,z5,z8]),(1,[z1,z2,z17,z4,z5,z8]),(0,[z24,z1,z2,z3,z162,z4,z8]),(0,[z194,z1,z2,z3,z4,z13,z8]),(0,[z1,z2,z3,z123,z4,z5,z43])]],
   [[(0,[z1,z2,z433,z3,z4,z5,z8]),(0,[z1,z2,z3,z86,z4,z5,z8])],[(0,[z1,z2,z3,z11,z5,z21,z8]),(0,[z443,z1,z2,z3,z93,z5,z8])],[(0,[z1,z2,z3,z4,z444,z5,z8]),(0,[z1,z2,z445,z3,z4,z5,z8]),(0,[z1,z2,z3,z446,z4,z5,z8]),(0,[z1,z96,z2,z447,z4,z5,z8])],[(1,[z1,z2,z3,z4,z5,z215]),(0,[z1,z448,z2,z3,z4,z5,z8]),(0,[z1,z2,z35,z3,z4,z5,z8]),(0,[z1,z2,z202,z3,z4,z13,z8]),(0,[z1,z2,z3,z4,z5,z449,z8]),(0,[z1,z450,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z451,z8])],[(0,[z1,z2,z193,z3,z4,z5,z8]),(0,[z452,z1,z2,z3,z4,z5,z8]),(0,[z1,z140,z2,z3,z93,z5,z8])],[(0,[z2,z3,z4,z99,z5,z122,z8]),(0,[z1,z2,z3,z4,z5,z453,z8])],[(0,[z1,z2,z87,z3,z4,z23,z8]),(0,[z1,z2,z454,z3,z4,z5,z8]),(0,[z1,z2,z455,z3,z4,z5,z8]),(0,[z1,z456,z2,z63,z4,z5,z8]),(0,[z1,z2,z26,z4,z5,z23,z8]),(0,[z1,z20,z2,z3,z4,z97,z8]),(0,[z1,z2,z3,z4,z5,z457,z8]),(0,[z1,z458,z2,z3,z4,z5,z8])],[(0,[z1,z108,z2,z3,z4,z459,z8]),(0,[z1,z2,z3,z4,z5,z346,z8]),(0,[z0,z1,z2,z3,z460,z5,z8])],[(0,[z39,z1,z2,z63,z4,z5,z8]),(1,[z1,z2,z304,z4,z5,z8])],[(0,[z1,z2,z3,z4,z142,z5,z8]),(0,[z1,z461,z2,z3,z4,z5,z8]),(0,[z1,z462,z2,z3,z4,z5,z8])],[(0,[z1,z2,z26,z123,z4,z5,z8]),(0,[z1,z2,z3,z4,z23,z8,z120]),(0,[z463,z1,z2,z3,z4,z5,z8])],[(0,[z30,z1,z2,z32,z3,z5,z8]),(0,[z1,z2,z3,z4,z5,z464,z8])],[(0,[z465,z1,z2,z3,z4,z5,z8])],[(1,[z1,z2,z262,z4,z5,z8]),(0,[z1,z2,z466,z3,z4,z5,z8]),(1,[z25,z1,z2,z4,z5,z120]),(0,[z36,z1,z2,z32,z3,z5,z8])],[(0,[z22,z2,z193,z3,z4,z5,z8]),(1,[z1,z2,z3,z4,z375,z8]),(0,[z467,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z167,z3,z4,z33,z8])],[(0,[z1,z22,z2,z198,z4,z5,z8]),(0,[z1,z2,z468,z3,z4,z5,z8]),(0,[z0,z1,z2,z3,z4,z13,z8]),(1,[z1,z2,z3,z4,z453,z8]),(0,[z1,z2,z3,z4,z5,z469,z8]),(0,[z44,z1,z2,z3,z4,z5,z45]),(0,[z1,z2,z3,z470,z4,z5,z8])]],
   [[(0,[z471,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z103,z4,z5,z8]),(0,[z1,z2,z68,z3,z4,z453,z8]),(0,[z1,z2,z167,z3,z4,z5,z8])],[(0,[z36,z157,z1,z2,z3,z5,z8]),(1,[z159,z2,z3,z4,z5,z327]),(0,[z1,z2,z3,z4,z472,z5,z8]),(0,[z1,z2,z3,z4,z5,z473,z8])],[(0,[z1,z2,z3,z4,z5,z6,z59]),(1,[z1,z2,z4,z5,z8,z316])],[(0,[z30,z1,z2,z10,z3,z5,z8]),(0,[z224,z1,z2,z3,z11,z5,z8])],[(0,[z157,z1,z2,z3,z4,z13,z8]),(0,[z157,z1,z2,z3,z5,z43,z8]),(0,[z1,z2,z68,z26,z4,z5,z8]),(0,[z1,z2,z474,z3,z4,z5,z8])],[(0,[z1,z2,z26,z26,z4,z5,z8]),(0,[z0,z1,z2,z3,z11,z5,z8]),(0,[z36,z1,z2,z10,z3,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z475])],[(0,[z1,z2,z3,z4,z278,z23,z8]),(1,[z1,z2,z442,z3,z4,z8]),(1,[z1,z2,z3,z4,z23,z8])],[(0,[z1,z2,z63,z4,z57,z5,z8]),(0,[z1,z2,z3,z4,z476,z5,z8]),(0,[z44,z1,z2,z167,z3,z4,z8])],[(0,[z1,z2,z26,z3,z4,z23,z8]),(1,[z1,z2,z433,z4,z5,z8]),(0,[z477,z1,z2,z3,z4,z5,z8])],[(0,[z1,z2,z3,z4,z5,z8,z8]),(0,[z1,z2,z63,z4,z243,z5,z8]),(0,[z1,z2,z289,z26,z4,z5,z8]),(0,[z241,z1,z2,z3,z4,z13,z8]),(0,[z1,z2,z3,z4,z57,z13,z8])],[(0,[z1,z2,z3,z4,z23,z8,z478]),(1,[z1,z2,z479,z3,z4,z8])],[(0,[z185,z1,z2,z3,z4,z5,z8])],[(0,[z159,z1,z2,z63,z4,z5,z8]),(1,[z1,z26,z63,z4,z5,z8])],[(0,[z1,z2,z3,z4,z5,z480,z8])],[],[(0,[z1,z2,z85,z3,z4,z23,z8]),(0,[z1,z2,z3,z4,z5,z481,z8])]],
   [[(0,[z1,z2,z3,z4,z5,z8,z482]),(0,[z1,z483,z2,z3,z4,z5,z8])],[(0,[z1,z2,z484,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z459,z8]),(0,[z1,z2,z3,z4,z485,z5,z8])],[(0,[z1,z2,z303,z26,z4,z5,z8])],[(0,[z1,z2,z486,z3,z4,z5,z8]),(0,[z39,z2,z3,z4,z5,z8,z59]),(0,[z1,z2,z350,z3,z11,z5,z8]),(0,[z1,z2,z3,z4,z5,z487,z8])],[(0,[z39,z1,z193,z3,z4,z5,z8]),(0,[z488,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z93,z5,z489,z8]),(0,[z1,z127,z89,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z301,z23,z8])],[(0,[z1,z2,z3,z4,z490,z5,z8]),(0,[z30,z2,z3,z236,z4,z5,z8]),(0,[z491,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z492]),(1,[z1,z2,z493,z4,z5,z8])],[(1,[z1,z2,z63,z93,z5,z8]),(0,[z1,z494,z2,z3,z4,z5,z8]),(1,[z1,z2,z3,z4,z268,z8]),(0,[z1,z2,z190,z3,z93,z5,z8]),(0,[z1,z2,z3,z93,z74,z5,z8]),(0,[z1,z2,z3,z261,z4,z13,z8]),(0,[z1,z2,z3,z4,z495,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z342]),(0,[z1,z2,z479,z3,z4,z8,z124])],[(0,[z38,z1,z2,z3,z4,z496,z8]),(0,[z100,z1,z2,z3,z93,z5,z8]),(0,[z1,z2,z87,z3,z11,z5,z8]),(0,[z1,z2,z3,z4,z122,z23,z8]),(0,[z1,z497,z2,z3,z4,z5,z8]),(0,[z1,z2,z10,z3,z7,z5,z8])],[(0,[z1,z3,z4,z5,z8,z357,z59]),(0,[z42,z1,z2,z63,z4,z5,z8]),(0,[z1,z2,z10,z3,z11,z5,z8])],[(0,[z1,z2,z3,z498,z4,z5,z8]),(0,[z499,z1,z2,z3,z4,z5,z8]),(1,[z1,z2,z3,z460,z5,z8])],[(0,[z1,z2,z3,z415,z4,z5,z8]),(0,[z1,z2,z313,z26,z4,z5,z8]),(0,[z1,z20,z2,z26,z4,z5,z8])],[(0,[z500,z1,z2,z3,z4,z5,z8])],[(0,[z1,z501,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z502,z8]),(0,[z1,z2,z479,z3,z4,z5,z8])],[(0,[z1,z20,z2,z3,z4,z23,z8])],[(0,[z0,z503,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z186,z8])],[(0,[z1,z2,z504,z3,z4,z5,z8]),(0,[z1,z2,z63,z4,z13,z5,z8]),(0,[z1,z108,z26,z3,z4,z5,z8])]],
   [[(0,[z1,z2,z3,z505,z4,z5,z8]),(0,[z121,z1,z2,z63,z4,z5,z8]),(0,[z1,z2,z63,z162,z4,z5,z8]),(0,[z1,z2,z26,z4,z5,z21,z8]),(0,[z1,z2,z68,z3,z5,z33,z8]),(1,[z1,z2,z3,z4,z8,z342])],[(0,[z1,z2,z506,z3,z4,z5,z8]),(1,[z1,z2,z3,z4,z13,z8]),(0,[z1,z2,z3,z4,z13,z13,z8])],[(0,[z1,z2,z68,z3,z4,z13,z8]),(0,[z1,z2,z3,z162,z4,z13,z8]),(0,[z1,z2,z68,z3,z5,z43,z8])],[(0,[z1,z2,z3,z4,z5,z8,z507]),(0,[z1,z2,z348,z63,z4,z5,z8]),(0,[z1,z2,z26,z3,z4,z13,z8]),(0,[z1,z96,z2,z3,z93,z5,z8]),(0,[z1,z2,z3,z93,z4,z23,z8])],[(0,[z0,z1,z2,z26,z4,z5,z8]),(0,[z1,z2,z3,z447,z4,z5,z8])],[(0,[z1,z2,z3,z508,z4,z5,z8]),(0,[z1,z2,z509,z3,z4,z5,z8])],[(0,[z510,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z32,z3,z162,z5,z8]),(0,[z1,z2,z3,z511,z4,z5,z8])],[(0,[z1,z2,z3,z4,z5,z327,z8]),(1,[z1,z2,z3,z11,z5,z8])],[(0,[z1,z2,z3,z5,z8,z222,z120])],[(0,[z1,z2,z3,z4,z512,z5,z8]),(0,[z1,z108,z2,z3,z93,z5,z8]),(0,[z1,z2,z3,z374,z11,z5,z8]),(0,[z1,z2,z3,z173,z4,z5,z8]),(0,[z513,z1,z2,z3,z4,z5,z8])],[(0,[z1,z2,z85,z3,z4,z13,z8])],[(0,[z1,z2,z3,z311,z11,z5,z8]),(0,[z1,z29,z2,z365,z4,z5,z8])],[(0,[z377,z1,z2,z3,z4,z5,z8]),(0,[z12,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z295,z3,z116,z4,z8])],[],[(0,[z1,z2,z116,z63,z4,z5,z8])],[(0,[z1,z22,z2,z3,z4,z5,z8]),(0,[z24,z1,z20,z2,z3,z4,z8]),(0,[z1,z2,z3,z4,z23,z8,z59]),(0,[z1,z140,z2,z3,z4,z394,z8])]],
   [[(1,[z157,z2,z3,z278,z5,z8]),(0,[z1,z2,z85,z3,z11,z5,z8]),(0,[z1,z29,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z514])],[(0,[z30,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z13,z327,z8]),(0,[z1,z2,z63,z4,z5,z6,z8]),(0,[z1,z2,z3,z401,z4,z5,z8]),(0,[z1,z2,z167,z3,z4,z97,z8])],[(0,[z1,z2,z3,z4,z5,z515,z8]),(0,[z1,z2,z32,z3,z4,z33,z8])],[(1,[z1,z2,z84,z4,z5,z8]),(0,[z516,z1,z2,z3,z4,z5,z8]),(1,[z1,z2,z3,z396,z5,z8]),(0,[z36,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z517,z8])],[(0,[z1,z518,z2,z3,z4,z5,z8]),(1,[z79,z2,z3,z4,z5,z59]),(0,[z1,z2,z32,z3,z4,z5,z8]),(0,[z1,z2,z519,z3,z4,z5,z8])],[(1,[z1,z2,z233,z3,z5,z8]),(0,[z1,z2,z3,z11,z5,z327,z8]),(0,[z1,z2,z3,z520,z4,z5,z8]),(0,[z521,z1,z2,z3,z4,z5,z8]),(0,[z1,z20,z2,z4,z5,z21,z8]),(0,[z1,z2,z3,z522,z4,z5,z8])],[(0,[z1,z2,z3,z4,z5,z8,z523]),(0,[z1,z2,z3,z4,z5,z524,z8])],[(0,[z1,z2,z10,z26,z4,z5,z8]),(0,[z1,z2,z318,z3,z4,z5,z8]),(0,[z1,z2,z3,z5,z8,z392,z45])],[(0,[z38,z1,z3,z4,z5,z6,z8]),(0,[z525,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z362,z23,z8]),(0,[z1,z20,z2,z3,z4,z13,z8])],[(0,[z157,z1,z2,z3,z57,z5,z8]),(0,[z1,z2,z442,z3,z4,z5,z8])],[(0,[z526,z1,z2,z3,z4,z5,z8]),(0,[z1,z527,z2,z3,z4,z5,z8]),(0,[z528,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z529,z3,z4,z5,z8]),(0,[z1,z2,z10,z3,z4,z23,z8]),(1,[z1,z2,z258,z3,z5,z8]),(0,[z1,z2,z530,z3,z4,z5,z8])],[(0,[z24,z121,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z531,z8]),(0,[z1,z20,z2,z68,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z532]),(0,[z1,z533,z2,z3,z4,z5,z8])],[(0,[z1,z2,z63,z93,z4,z5,z8])],[(1,[z1,z118,z63,z4,z5,z8]),(0,[z358,z1,z2,z26,z4,z5,z8]),(0,[z1,z2,z534,z3,z4,z5,z8]),(0,[z535,z1,z2,z3,z4,z5,z8])],[(0,[z1,z2,z26,z87,z4,z5,z8]),(0,[z1,z20,z2,z3,z11,z5,z8]),(0,[z1,z2,z3,z93,z4,z13,z8]),(0,[z1,z127,z2,z3,z395,z5,z8]),(0,[z1,z29,z2,z3,z302,z5,z8]),(0,[z25,z1,z2,z170,z4,z5,z8])],[(0,[z0,z39,z1,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z536]),(0,[z537,z1,z2,z3,z4,z5,z8])]],
   [[(0,[z0,z430,z2,z3,z4,z5,z8]),(1,[z503,z2,z3,z4,z5,z8])],[(0,[z1,z2,z3,z4,z5,z538,z8]),(1,[z1,z2,z3,z4,z539,z8]),(0,[z540,z1,z2,z3,z4,z5,z8])],[(0,[z1,z2,z3,z4,z5,z8,z216]),(0,[z1,z2,z3,z541,z4,z5,z8])],[(0,[z1,z80,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z93,z7,z5,z8]),(0,[z1,z542,z2,z3,z4,z5,z8])],[(0,[z1,z2,z3,z4,z5,z8,z543]),(0,[z1,z2,z3,z4,z5,z8,z357]),(0,[z1,z2,z63,z4,z5,z8,z54]),(0,[z1,z2,z3,z93,z11,z5,z8])],[(0,[z1,z29,z2,z220,z4,z5,z8]),(0,[z1,z2,z544,z3,z4,z5,z8]),(0,[z545,z1,z2,z3,z4,z5,z8])],[(1,[z1,z2,z26,z4,z5,z8]),(0,[z1,z2,z63,z4,z5,z97,z8])],[(0,[z1,z546,z2,z3,z4,z5,z8]),(0,[z1,z20,z2,z3,z4,z21,z8]),(0,[z1,z2,z3,z4,z5,z547,z8]),(0,[z1,z548,z2,z3,z4,z5,z8])],[(0,[z1,z127,z2,z3,z401,z5,z8]),(0,[z1,z2,z167,z3,z4,z50,z8]),(1,[z1,z2,z3,z5,z8,z222])],[(0,[z121,z1,z2,z167,z3,z4,z8]),(0,[z1,z2,z3,z4,z5,z8,z549])],[(0,[z1,z2,z3,z4,z5,z550,z8]),(0,[z1,z2,z3,z551,z4,z5,z8]),(1,[z1,z89,z3,z4,z13,z8])],[(0,[z1,z89,z2,z3,z412,z5,z8])],[(0,[z1,z2,z193,z3,z4,z23,z8]),(0,[z1,z2,z3,z4,z5,z8,z552])],[(0,[z1,z2,z4,z50,z5,z21,z8]),(0,[z25,z1,z2,z3,z4,z5,z8])],[(0,[z1,z553,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z93,z551,z5,z8]),(0,[z1,z2,z3,z162,z93,z5,z8]),(0,[z1,z2,z554,z3,z4,z5,z8]),(0,[z1,z2,z555,z3,z4,z5,z8])],[(0,[z1,z118,z2,z63,z4,z5,z8])]],
   [[(0,[z1,z2,z556,z3,z4,z5,z8])],[(0,[z2,z3,z4,z5,z327,z8,z59]),(1,[z1,z2,z191,z4,z5,z8]),(0,[z1,z2,z3,z557,z4,z5,z8]),(0,[z1,z2,z3,z558,z4,z5,z8])],[(0,[z1,z2,z2,z3,z4,z5,z8]),(0,[z1,z2,z170,z26,z4,z5,z8]),(0,[z1,z2,z10,z4,z5,z21,z8])],[(0,[z1,z2,z3,z4,z353,z13,z8]),(0,[z1,z2,z10,z3,z5,z33,z8])],[(0,[z559,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z87,z3,z4,z13,z8]),(0,[z1,z96,z2,z3,z4,z560,z8]),(0,[z1,z2,z3,z4,z71,z5,z97])],[(0,[z1,z140,z2,z63,z4,z5,z8]),(0,[z1,z2,z170,z3,z4,z23,z8]),(0,[z1,z2,z10,z3,z4,z13,z8]),(0,[z1,z2,z10,z3,z5,z43,z8])],[(0,[z1,z2,z3,z561,z4,z5,z8]),(0,[z1,z2,z562,z3,z4,z5,z8]),(0,[z1,z82,z2,z3,z4,z5,z8]),(0,[z1,z2,z563,z3,z4,z5,z8])],[(1,[z9,z2,z87,z4,z5,z8]),(0,[z1,z564,z2,z3,z4,z5,z8]),(0,[z79,z2,z3,z4,z5,z8,z59]),(0,[z1,z2,z3,z4,z565,z5,z8]),(0,[z1,z2,z3,z162,z57,z5,z8])],[(0,[z1,z566,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z123,z4,z23,z8]),(0,[z44,z1,z2,z3,z4,z5,z8])],[(0,[z1,z2,z3,z4,z5,z399,z8]),(0,[z1,z2,z3,z4,z5,z8,z120])],[],[(0,[z1,z2,z295,z3,z4,z5,z8]),(0,[z1,z2,z3,z278,z11,z5,z8]),(0,[z1,z2,z143,z3,z4,z5,z8]),(0,[z1,z2,z3,z93,z78,z5,z8])],[(0,[z427,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z50,z5,z322,z8]),(0,[z1,z2,z3,z4,z567,z5,z8])],[(0,[z503,z1,z2,z3,z4,z5,z8]),(0,[z1,z568,z2,z3,z4,z5,z8])],[(1,[z1,z2,z3,z4,z459,z8]),(0,[z1,z2,z3,z307,z93,z5,z8]),(0,[z1,z2,z3,z4,z5,z345,z8]),(0,[z1,z2,z3,z569,z4,z5,z8]),(0,[z1,z2,z141,z3,z5,z8,z45])],[(0,[z1,z2,z3,z4,z5,z570,z8]),(1,[z1,z2,z447,z4,z5,z8]),(0,[z1,z2,z493,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z571])]],
   [[],[(0,[z1,z2,z3,z572,z4,z5,z8])],[(0,[z2,z193,z3,z4,z5,z8,z59]),(0,[z1,z2,z3,z4,z5,z573,z8]),(0,[z1,z2,z63,z4,z278,z5,z8]),(1,[z430,z2,z3,z4,z5,z8]),(0,[z574,z1,z2,z3,z4,z5,z8])],[(0,[z38,z1,z2,z3,z106,z5,z8]),(0,[z1,z2,z247,z63,z4,z5,z8]),(0,[z1,z2,z3,z4,z13,z8,z120]),(0,[z575,z1,z2,z3,z4,z5,z8])],[(0,[z1,z2,z3,z4,z278,z13,z8]),(0,[z1,z2,z26,z4,z5,z327,z8]),(0,[z1,z2,z63,z4,z5,z8,z45]),(1,[z1,z2,z3,z123,z5,z43])],[(0,[z1,z2,z3,z93,z5,z218,z8]),(0,[z1,z2,z3,z4,z5,z8,z576]),(0,[z1,z2,z577,z3,z4,z5,z8]),(0,[z1,z2,z32,z3,z4,z97,z8]),(0,[z36,z1,z2,z3,z4,z5,z43])],[(1,[z44,z1,z2,z3,z4,z45])],[(0,[z1,z578,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z11,z5,z8,z120]),(0,[z579,z1,z2,z3,z4,z5,z8])],[(0,[z1,z2,z3,z4,z4,z5,z8]),(0,[z30,z1,z2,z68,z3,z5,z8]),(0,[z1,z2,z580,z3,z5,z8,z120])],[(0,[z1,z2,z3,z4,z5,z581,z8]),(0,[z1,z2,z3,z4,z5,z8,z478])],[(0,[z36,z1,z2,z68,z3,z5,z8]),(0,[z1,z2,z3,z4,z582,z5,z8])],[(0,[z1,z2,z3,z4,z5,z583,z8]),(0,[z24,z1,z2,z63,z4,z5,z8]),(1,[z1,z2,z3,z4,z186,z8]),(0,[z1,z584,z2,z3,z4,z5,z8])],[(0,[z1,z2,z3,z4,z126,z5,z8]),(0,[z585,z1,z2,z3,z4,z5,z8])],[(0,[z1,z2,z193,z3,z11,z5,z8]),(0,[z1,z2,z63,z4,z5,z23,z8]),(0,[z586,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z170,z4,z5,z21,z8]),(0,[z1,z2,z3,z587,z4,z5,z8]),(0,[z1,z2,z162,z522,z4,z5,z8])],[(0,[z9,z1,z2,z4,z5,z130,z8]),(0,[z1,z588,z2,z3,z4,z5,z8]),(0,[z0,z1,z2,z3,z93,z5,z8]),(0,[z1,z2,z3,z4,z5,z589,z8])],[(0,[z121,z2,z3,z4,z99,z5,z8]),(0,[z1,z2,z92,z26,z4,z5,z8]),(0,[z1,z89,z2,z304,z4,z5,z8]),(0,[z1,z2,z590,z3,z4,z5,z8])]],
   [[(0,[z1,z2,z3,z4,z5,z591,z8]),(0,[z1,z456,z2,z3,z4,z5,z8]),(0,[z1,z2,z170,z3,z4,z13,z8]),(0,[z1,z2,z592,z3,z4,z5,z8])],[(0,[z1,z118,z2,z3,z4,z135,z8]),(0,[z1,z2,z63,z123,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z593,z8])],[(0,[z39,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z594,z8])],[(0,[z157,z1,z2,z3,z93,z5,z8]),(0,[z1,z2,z3,z4,z595,z5,z8]),(0,[z1,z2,z3,z596,z4,z5,z8]),(0,[z1,z2,z3,z93,z57,z5,z8]),(0,[z1,z2,z3,z123,z4,z13,z8]),(0,[z1,z2,z318,z162,z4,z5,z8])],[(0,[z1,z2,z3,z4,z5,z8,z597]),(0,[z1,z2,z3,z93,z5,z130,z8]),(0,[z1,z2,z3,z4,z5,z8,z598])],[(0,[z1,z2,z3,z4,z5,z599,z8])],[(0,[z1,z2,z170,z3,z11,z5,z8]),(0,[z1,z2,z3,z4,z302,z5,z8]),(0,[z1,z2,z600,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z601,z5,z8])],[(0,[z1,z2,z3,z4,z5,z8,z602]),(0,[z1,z96,z3,z93,z4,z5,z8]),(0,[z603,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z23,z328,z8]),(0,[z1,z2,z580,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z604,z8])],[(0,[z100,z1,z2,z63,z4,z5,z8]),(1,[z1,z2,z3,z415,z5,z8]),(0,[z1,z2,z26,z4,z5,z531,z8]),(0,[z605,z1,z2,z3,z4,z5,z8]),(1,[z0,z1,z3,z4,z5,z54])],[(0,[z1,z2,z167,z3,z11,z5,z8]),(0,[z1,z2,z3,z123,z11,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z606])],[(0,[z30,z1,z2,z3,z236,z5,z8]),(0,[z1,z2,z3,z93,z5,z122,z8]),(0,[z1,z2,z3,z344,z93,z5,z8]),(1,[z1,z29,z3,z4,z5,z6]),(1,[z1,z2,z10,z7,z5,z8])],[(1,[z69,z1,z2,z3,z4,z8]),(0,[z1,z2,z3,z93,z5,z8,z124])],[(0,[z1,z2,z3,z607,z4,z5,z8]),(0,[z1,z2,z32,z3,z4,z50,z8])],[(0,[z1,z2,z73,z3,z4,z5,z8]),(0,[z1,z89,z2,z3,z4,z23,z8])],[(0,[z9,z1,z2,z170,z4,z5,z8]),(0,[z1,z608,z2,z3,z4,z5,z8])],[(0,[z1,z2,z3,z609,z4,z5,z8]),(0,[z79,z1,z2,z63,z4,z5,z8]),(1,[z1,z2,z3,z11,z23,z8]),(0,[z1,z2,z3,z93,z5,z33,z8]),(0,[z1,z2,z3,z4,z5,z8,z610])]],
   [[(0,[z1,z2,z3,z149,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z611])],[(0,[z1,z2,z3,z4,z612,z5,z8]),(0,[z1,z2,z3,z93,z5,z43,z8]),(0,[z1,z2,z4,z7,z50,z5,z8])],[(0,[z613,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z167,z3,z4,z21,z8])],[(0,[z1,z2,z3,z4,z5,z8,z614]),(1,[z1,z108,z26,z4,z5,z8]),(0,[z1,z127,z2,z26,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z615,z8]),(0,[z1,z2,z3,z4,z5,z322,z8])],[(0,[z1,z96,z2,z63,z4,z5,z8]),(0,[z1,z2,z197,z3,z4,z5,z8]),(0,[z1,z2,z85,z3,z4,z5,z130])],[(0,[z1,z2,z258,z3,z4,z5,z8]),(0,[z1,z616,z2,z3,z4,z5,z8])],[(0,[z1,z2,z3,z107,z4,z5,z8]),(0,[z159,z1,z2,z3,z4,z5,z8]),(0,[z1,z127,z2,z3,z4,z23,z8])],[(0,[z0,z1,z3,z4,z5,z8,z54]),(0,[z1,z2,z617,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z50,z5,z8])],[],[(0,[z618,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z49,z4,z5,z8])],[(0,[z1,z108,z2,z63,z4,z5,z8]),(0,[z1,z2,z493,z4,z5,z8,z124])],[(0,[z619,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z93,z13,z5,z8]),(0,[z516,z1,z2,z3,z4,z23,z8])],[(0,[z1,z2,z193,z26,z4,z5,z8]),(0,[z100,z1,z2,z4,z50,z5,z8]),(1,[z1,z2,z439,z3,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z620]),(0,[z1,z2,z32,z3,z4,z23,z8])],[(0,[z9,z1,z2,z3,z4,z5,z8]),(0,[z1,z621,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z13,z615,z8])],[(1,[z1,z2,z3,z239,z5,z8]),(0,[z1,z622,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z59]),(0,[z1,z2,z3,z4,z412,z5,z8]),(0,[z1,z2,z3,z4,z5,z623,z8]),(0,[z1,z2,z3,z4,z624,z5,z8])],[(0,[z1,z625,z2,z3,z4,z5,z8]),(0,[z159,z1,z2,z3,z4,z5,z327]),(0,[z1,z62,z2,z3,z4,z5,z8])]],
   [[(0,[z1,z2,z3,z4,z496,z5,z8]),(1,[z1,z2,z3,z93,z5,z8]),(0,[z1,z2,z68,z3,z4,z425,z8]),(0,[z1,z2,z170,z3,z4,z539,z8]),(0,[z1,z626,z2,z3,z4,z5,z8])],[(0,[z100,z1,z2,z116,z4,z5,z8]),(0,[z1,z2,z68,z3,z93,z5,z8])],[(0,[z42,z1,z2,z3,z4,z5,z8]),(0,[z1,z627,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z423,z5,z8]),(0,[z1,z2,z26,z3,z93,z5,z8]),(0,[z1,z2,z3,z93,z123,z5,z8]),(1,[z1,z2,z580,z3,z5,z8])],[(0,[z38,z1,z2,z63,z4,z5,z8]),(0,[z38,z0,z1,z3,z4,z5,z8]),(0,[z121,z1,z2,z3,z4,z122,z8]),(0,[z1,z2,z3,z253,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z223,z8])],[(0,[z157,z1,z2,z3,z278,z5,z8]),(0,[z24,z1,z2,z167,z3,z4,z8]),(0,[z1,z2,z3,z4,z5,z628,z8])],[(0,[z1,z2,z3,z4,z5,z629,z8]),(0,[z1,z2,z3,z11,z50,z5,z8])],[(0,[z1,z2,z233,z3,z4,z5,z8]),(0,[z630,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z631,z3,z4,z5,z8]),(0,[z1,z2,z26,z4,z5,z8,z120])],[(0,[z1,z2,z63,z4,z5,z21,z8]),(0,[z1,z2,z3,z4,z632,z5,z8])],[(0,[z1,z2,z633,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z13,z8,z59]),(0,[z1,z2,z167,z26,z4,z5,z8]),(0,[z1,z89,z2,z3,z4,z13,z8]),(0,[z1,z2,z3,z4,z13,z623,z8])],[(0,[z1,z2,z634,z3,z4,z5,z8]),(0,[z1,z2,z85,z3,z93,z5,z8])],[(0,[z121,z1,z2,z3,z4,z5,z8])],[(0,[z1,z2,z635,z3,z4,z5,z8]),(0,[z1,z2,z167,z3,z4,z23,z8]),(0,[z0,z1,z2,z3,z4,z636,z8]),(0,[z1,z20,z2,z167,z4,z5,z8])],[(0,[z1,z2,z3,z98,z5,z122,z8]),(0,[z1,z2,z3,z11,z5,z8,z59])],[(0,[z1,z2,z3,z93,z5,z6,z8]),(0,[z25,z1,z2,z3,z4,z5,z120])],[(1,[z1,z2,z26,z4,z23,z8]),(0,[z1,z89,z2,z3,z11,z5,z8]),(0,[z637,z1,z2,z3,z4,z5,z8])],[(0,[z1,z2,z3,z638,z4,z5,z8]),(0,[z1,z2,z3,z40,z4,z278,z8])]],
   [[(0,[z1,z2,z3,z4,z639,z5,z8]),(0,[z1,z2,z3,z640,z4,z5,z8])],[(0,[z641,z1,z2,z3,z4,z5,z8]),(0,[z1,z127,z2,z3,z4,z13,z8]),(0,[z642,z1,z2,z3,z4,z5,z8]),(0,[z25,z1,z2,z10,z4,z5,z8]),(0,[z25,z1,z2,z85,z4,z5,z8])],[],[(0,[z1,z2,z643,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z644])],[],[(0,[z1,z2,z3,z4,z645,z5,z8]),(0,[z1,z646,z2,z3,z4,z5,z8]),(0,[z25,z1,z2,z3,z4,z23,z8]),(0,[z1,z2,z170,z3,z57,z5,z8])],[(0,[z159,z39,z2,z3,z4,z5,z8]),(0,[z1,z2,z439,z3,z116,z5,z8]),(0,[z1,z2,z3,z4,z647,z5,z8]),(1,[z1,z2,z3,z199,z5,z8])],[(0,[z204,z1,z2,z3,z4,z5,z8]),(0,[z1,z127,z2,z3,z11,z5,z8]),(0,[z1,z20,z2,z3,z93,z5,z8]),(1,[z1,z2,z173,z4,z5,z8]),(0,[z212,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z648,z3,z4,z5,z8])],[],[(0,[z1,z2,z484,z26,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z649,z8]),(0,[z1,z2,z3,z4,z650,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z651])],[(0,[z1,z2,z193,z3,z4,z13,z8]),(0,[z1,z652,z2,z3,z4,z5,z8]),(0,[z1,z2,z2,z3,z4,z23,z8]),(0,[z1,z2,z205,z3,z4,z5,z8]),(0,[z1,z89,z2,z3,z396,z5,z8])],[(0,[z38,z1,z2,z3,z4,z5,z229]),(0,[z1,z2,z234,z3,z93,z5,z8]),(0,[z1,z653,z2,z3,z4,z5,z8])],[(0,[z654,z1,z2,z3,z4,z5,z8]),(0,[z655,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z32,z3,z7,z5,z8]),(0,[z1,z2,z656,z3,z4,z5,z8])],[(0,[z1,z657,z2,z3,z4,z5,z8]),(0,[z1,z2,z32,z3,z11,z5,z8]),(0,[z1,z2,z3,z93,z93,z5,z8]),(0,[z1,z2,z365,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z539,z5,z8])],[(0,[z658,z1,z2,z3,z4,z5,z8])],[(0,[z38,z1,z193,z3,z4,z5,z8])]],
   [[(0,[z659,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z660,z5,z8]),(0,[z1,z2,z3,z93,z5,z8,z54]),(0,[z44,z1,z2,z3,z4,z23,z8])],[(0,[z525,z1,z2,z3,z11,z5,z8]),(0,[z1,z2,z3,z4,z5,z489,z8]),(0,[z1,z2,z3,z4,z5,z661,z8])],[(0,[z38,z1,z2,z3,z125,z5,z8]),(0,[z1,z662,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z93,z5,z97,z8]),(0,[z1,z2,z3,z4,z23,z130,z8])],[(0,[z1,z663,z2,z3,z4,z5,z8]),(0,[z418,z1,z2,z3,z4,z5,z8]),(1,[z1,z2,z522,z4,z5,z8])],[(0,[z1,z2,z356,z3,z4,z5,z8]),(0,[z1,z3,z4,z13,z5,z23,z8]),(0,[z1,z2,z664,z3,z4,z5,z8])],[(0,[z1,z665,z2,z3,z4,z5,z8])],[(1,[z1,z625,z2,z4,z5,z8]),(0,[z1,z2,z3,z63,z4,z5,z8]),(0,[z1,z2,z167,z3,z4,z13,z8]),(0,[z1,z2,z3,z4,z5,z666,z8]),(0,[z1,z2,z32,z3,z4,z21,z8]),(0,[z1,z2,z667,z3,z4,z5,z8]),(0,[z1,z668,z2,z3,z4,z5,z8]),(0,[z1,z2,z669,z3,z4,z5,z8]),(0,[z1,z2,z3,z123,z5,z43,z8])],[(0,[z1,z2,z3,z4,z71,z5,z45])],[(1,[z1,z2,z3,z4,z496,z8]),(0,[z1,z2,z10,z167,z4,z5,z8])],[(0,[z670,z1,z2,z3,z4,z5,z8]),(0,[z1,z625,z2,z4,z5,z122,z8]),(0,[z1,z2,z3,z4,z5,z671,z8]),(0,[z1,z2,z3,z4,z23,z8,z124]),(0,[z1,z2,z3,z4,z5,z72,z8])],[(0,[z672,z1,z2,z3,z4,z5,z8]),(0,[z0,z1,z2,z569,z4,z5,z8])],[(0,[z1,z2,z3,z4,z395,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z113]),(0,[z1,z2,z3,z4,z5,z673,z8])],[],[(0,[z1,z89,z2,z26,z4,z5,z8]),(0,[z1,z2,z3,z4,z23,z33,z8]),(1,[z1,z2,z3,z4,z636,z8]),(0,[z1,z2,z3,z4,z5,z674,z8]),(0,[z1,z2,z3,z4,z5,z8,z675])],[(1,[z1,z2,z3,z5,z8,z392]),(1,[z1,z2,z3,z4,z71,z97])],[(0,[z1,z2,z3,z676,z4,z5,z8]),(0,[z79,z1,z2,z3,z4,z5,z327]),(1,[z1,z2,z26,z11,z5,z8]),(0,[z1,z2,z3,z4,z23,z43,z8]),(0,[z1,z2,z3,z4,z13,z594,z8])]],
   [[(0,[z1,z677,z2,z3,z4,z5,z8])],[(1,[z1,z2,z3,z4,z560,z8]),(0,[z0,z1,z29,z3,z4,z5,z8])],[(0,[z1,z22,z2,z3,z4,z375,z8]),(0,[z1,z2,z3,z4,z99,z5,z8])],[(0,[z1,z2,z3,z4,z5,z678,z8]),(0,[z1,z2,z87,z3,z93,z5,z8]),(0,[z1,z2,z68,z4,z50,z5,z8])],[(0,[z1,z2,z3,z4,z5,z8,z679]),(0,[z1,z2,z3,z4,z102,z5,z8]),(0,[z1,z2,z26,z4,z50,z5,z8]),(0,[z1,z140,z2,z260,z4,z5,z8]),(0,[z1,z2,z10,z3,z93,z5,z8])],[],[(0,[z1,z2,z3,z4,z5,z135,z8]),(0,[z25,z1,z2,z3,z11,z5,z8])],[(0,[z1,z2,z3,z11,z5,z671,z8]),(0,[z680,z1,z2,z3,z4,z5,z8])],[(0,[z1,z29,z2,z26,z4,z5,z8]),(1,[z1,z2,z205,z4,z5,z8])],[(0,[z1,z2,z3,z4,z5,z681,z8]),(0,[z30,z1,z2,z26,z4,z5,z8]),(0,[z1,z2,z3,z93,z5,z8,z364])],[(0,[z1,z22,z2,z3,z4,z23,z8]),(0,[z1,z682,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z683])],[(0,[z1,z2,z26,z4,z5,z8,z59]),(0,[z36,z1,z2,z26,z4,z5,z8]),(1,[z1,z2,z3,z4,z394,z8]),(0,[z1,z2,z2,z3,z11,z5,z8]),(0,[z1,z2,z3,z4,z560,z5,z8]),(0,[z1,z29,z2,z3,z4,z23,z8]),(0,[z1,z684,z2,z3,z4,z5,z8]),(0,[z1,z2,z4,z57,z5,z72,z8]),(0,[z1,z2,z56,z3,z4,z5,z8])],[(0,[z443,z1,z2,z3,z4,z5,z8]),(0,[z30,z1,z2,z3,z4,z23,z8]),(0,[z1,z2,z32,z26,z4,z5,z8]),(1,[z1,z2,z167,z4,z50,z8]),(0,[z1,z2,z3,z685,z4,z5,z8]),(0,[z1,z2,z3,z5,z43,z8,z124])],[(0,[z1,z686,z2,z3,z4,z5,z8]),(1,[z1,z2,z4,z423,z5,z8]),(0,[z1,z2,z3,z4,z13,z565,z8]),(0,[z1,z2,z3,z4,z71,z5,z8])],[(0,[z1,z2,z3,z93,z278,z5,z8]),(0,[z1,z687,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z688,z5,z8]),(0,[z1,z2,z3,z4,z312,z5,z8]),(0,[z36,z1,z2,z3,z4,z23,z8]),(0,[z1,z2,z689,z3,z4,z5,z8])],[(0,[z1,z2,z3,z116,z4,z5,z8]),(0,[z0,z1,z2,z63,z4,z5,z8]),(0,[z690,z1,z2,z3,z4,z5,z8]),(0,[z1,z140,z2,z3,z4,z5,z8])]],
   [[(0,[z1,z2,z3,z47,z4,z5,z8]),(0,[z1,z2,z3,z11,z99,z5,z8]),(0,[z1,z26,z3,z63,z4,z5,z8]),(0,[z1,z2,z3,z4,z636,z5,z8]),(0,[z0,z1,z2,z3,z4,z5,z54]),(0,[z1,z691,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z692])],[(0,[z1,z2,z3,z4,z693,z5,z8]),(0,[z1,z2,z3,z236,z4,z5,z8]),(0,[z44,z1,z2,z3,z11,z5,z8])],[(0,[z44,z121,z1,z2,z3,z4,z8]),(0,[z1,z2,z4,z5,z8,z316,z59]),(1,[z1,z2,z3,z4,z425,z8])],[(0,[z694,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z460,z5,z8]),(0,[z1,z2,z170,z167,z4,z5,z8])],[(0,[z100,z2,z3,z116,z4,z5,z8]),(0,[z157,z1,z2,z63,z4,z5,z8]),(0,[z1,z118,z2,z3,z4,z163,z8]),(0,[z1,z2,z695,z3,z4,z5,z8])],[(0,[z157,z1,z2,z32,z3,z5,z8]),(0,[z1,z696,z2,z3,z4,z5,z8])],[(0,[z1,z2,z193,z3,z93,z5,z8]),(0,[z1,z2,z3,z4,z5,z328,z8]),(0,[z1,z82,z2,z4,z5,z8,z45])],[(1,[z1,z96,z3,z93,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z697])],[(0,[z287,z1,z2,z3,z4,z5,z8]),(0,[z292,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z698,z3,z4,z5,z8]),(0,[z1,z2,z534,z3,z4,z23,z8]),(0,[z0,z1,z2,z3,z86,z5,z8])],[(0,[z240,z1,z2,z63,z4,z5,z8]),(0,[z1,z2,z63,z508,z4,z5,z8]),(0,[z1,z2,z3,z93,z5,z23,z8]),(0,[z1,z2,z3,z4,z5,z8,z699])],[],[(0,[z1,z2,z63,z4,z5,z327,z8]),(0,[z1,z80,z2,z26,z4,z5,z8]),(0,[z1,z2,z3,z11,z71,z5,z8]),(0,[z1,z2,z68,z170,z3,z5,z8]),(0,[z1,z2,z3,z4,z5,z8,z700])],[(0,[z1,z2,z3,z4,z5,z8,z338]),(0,[z1,z2,z26,z255,z4,z5,z8]),(0,[z1,z2,z3,z4,z148,z5,z8]),(1,[z1,z2,z569,z4,z5,z8])],[(0,[z1,z2,z3,z4,z5,z8,z701]),(0,[z1,z2,z3,z4,z300,z5,z8]),(1,[z1,z2,z3,z11,z13,z8]),(0,[z1,z2,z3,z4,z702,z5,z8])],[(0,[z703,z1,z2,z3,z4,z5,z8]),(0,[z24,z1,z2,z3,z4,z122,z8]),(0,[z1,z2,z3,z4,z704,z5,z8]),(0,[z1,z2,z3,z4,z705,z5,z8]),(0,[z1,z2,z3,z4,z706,z5,z8])],[(1,[z24,z2,z3,z4,z122,z8]),(0,[z1,z2,z3,z11,z693,z5,z8]),(0,[z1,z2,z170,z3,z93,z5,z8])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z157,z1,z2,z56,z5,z8]),(0,[z1,z707,z3,z4,z5,z8]),(0,[z1,z127,z3,z395,z23,z8])],[(0,[z1,z2,z708,z26,z5,z8]),(0,[z1,z616,z3,z4,z23,z8]),(0,[z430,z2,z3,z4,z19,z8])],[(0,[z1,z2,z63,z415,z5,z8]),(0,[z1,z2,z709,z4,z5,z8])],[(0,[z1,z2,z710,z4,z5,z8]),(0,[z1,z2,z3,z711,z5,z8]),(0,[z1,z62,z2,z3,z8,z222])],[(0,[z1,z2,z712,z4,z5,z8]),(0,[z1,z2,z3,z5,z8,z713]),(0,[z77,z1,z2,z26,z5,z8]),(0,[z1,z29,z63,z4,z5,z6]),(0,[z1,z2,z3,z4,z714,z8]),(0,[z1,z277,z3,z11,z5,z8]),(0,[z1,z2,z580,z5,z130,z8])],[(0,[z121,z2,z3,z4,z345,z8]),(0,[z159,z2,z3,z4,z5,z327]),(0,[z1,z2,z3,z4,z715,z8]),(0,[z1,z3,z11,z632,z5,z8]),(0,[z1,z2,z3,z395,z5,z8]),(0,[z1,z2,z569,z93,z5,z8]),(0,[z1,z2,z3,z103,z186,z8]),(0,[z1,z29,z3,z4,z5,z716])],[(0,[z1,z2,z3,z4,z13,z229]),(0,[z1,z2,z4,z5,z8,z316]),(0,[z1,z2,z26,z717,z5,z8]),(0,[z1,z554,z3,z4,z23,z8]),(0,[z1,z2,z167,z4,z399,z8])],[(0,[z1,z2,z3,z4,z718,z8]),(0,[z1,z165,z2,z439,z3,z8])],[(0,[z24,z2,z3,z93,z122,z8]),(0,[z1,z2,z719,z4,z5,z8]),(0,[z1,z2,z253,z4,z312,z8]),(0,[z1,z2,z720,z3,z13,z8]),(0,[z1,z2,z10,z582,z5,z8])],[(0,[z1,z2,z3,z721,z5,z8]),(0,[z1,z2,z3,z162,z688,z8]),(0,[z1,z2,z3,z4,z722,z8])],[(0,[z1,z2,z3,z4,z23,z8]),(0,[z1,z2,z442,z3,z4,z8]),(0,[z1,z2,z723,z3,z5,z8]),(0,[z1,z2,z3,z724,z5,z8]),(0,[z1,z63,z4,z5,z457,z8]),(0,[z1,z26,z587,z4,z5,z8]),(0,[z1,z127,z3,z401,z23,z8])],[(0,[z1,z2,z3,z5,z8,z725])],[(0,[z1,z2,z3,z4,z726,z8])],[(0,[z1,z2,z3,z125,z13,z8]),(0,[z1,z347,z3,z93,z5,z8]),(0,[z1,z108,z727,z4,z5,z8]),(0,[z2,z3,z11,z5,z8,z728]),(0,[z1,z20,z2,z93,z21,z8]),(0,[z1,z2,z3,z729,z13,z8]),(0,[z1,z2,z10,z522,z5,z8]),(0,[z1,z2,z730,z4,z5,z8])],[(0,[z1,z2,z3,z4,z731,z8]),(0,[z1,z2,z3,z4,z732,z8]),(0,[z1,z2,z32,z3,z449,z8])],[(0,[z79,z2,z3,z5,z216,z59]),(0,[z1,z339,z63,z4,z5,z8]),(0,[z1,z2,z3,z401,z5,z8]),(0,[z1,z2,z3,z112,z57,z8])]],
   [[(0,[z1,z2,z442,z34,z4,z8]),(0,[z1,z2,z4,z13,z8,z316]),(0,[z1,z2,z3,z4,z733,z8]),(0,[z1,z2,z3,z4,z734,z8]),(0,[z1,z2,z534,z3,z52,z8])],[(0,[z1,z2,z735,z4,z5,z8])],[(0,[z1,z2,z3,z4,z5,z736]),(0,[z1,z2,z34,z93,z5,z8]),(0,[z1,z3,z4,z5,z737,z8]),(0,[z1,z2,z35,z93,z5,z8]),(0,[z1,z2,z3,z738,z5,z8]),(0,[z1,z2,z739,z3,z5,z8])],[(0,[z1,z2,z84,z106,z5,z8]),(0,[z1,z2,z3,z4,z8,z740]),(0,[z1,z2,z318,z4,z50,z8])],[(0,[z2,z193,z3,z4,z5,z229]),(0,[z1,z448,z26,z4,z5,z8]),(0,[z1,z2,z11,z5,z8,z316]),(0,[z1,z2,z3,z4,z741,z8]),(0,[z1,z29,z3,z103,z5,z6]),(0,[z1,z2,z742,z4,z5,z8])],[(0,[z1,z2,z198,z4,z375,z8]),(0,[z1,z2,z3,z4,z743,z8]),(0,[z1,z63,z4,z472,z5,z8]),(0,[z1,z2,z63,z5,z8,z222]),(0,[z1,z2,z3,z4,z8,z744])],[(0,[z1,z2,z4,z50,z745,z8]),(0,[z1,z2,z4,z8,z169,z113]),(0,[z1,z2,z141,z3,z97,z8])],[(0,[z1,z2,z3,z40,z93,z8]),(0,[z1,z2,z3,z4,z746,z8]),(0,[z1,z2,z167,z49,z5,z8]),(0,[z1,z2,z3,z5,z747,z8])],[(0,[z1,z2,z3,z4,z748,z8]),(0,[z1,z2,z84,z4,z5,z229]),(0,[z1,z2,z749,z4,z5,z8]),(0,[z1,z546,z3,z4,z23,z8]),(0,[z1,z2,z750,z3,z5,z8]),(0,[z1,z2,z3,z302,z23,z8]),(0,[z1,z2,z231,z4,z50,z8])],[(0,[z1,z165,z2,z3,z4,z8]),(0,[z1,z26,z607,z4,z5,z8]),(0,[z1,z2,z3,z751,z5,z8]),(0,[z1,z2,z752,z11,z5,z8]),(0,[z1,z2,z493,z4,z5,z8]),(0,[z1,z2,z3,z753,z5,z8])],[(0,[z1,z754,z3,z4,z5,z8]),(0,[z1,z2,z295,z63,z4,z8]),(0,[z1,z2,z755,z4,z5,z8]),(0,[z1,z2,z63,z93,z5,z8]),(0,[z1,z2,z260,z4,z13,z8])],[(0,[z121,z2,z3,z4,z8,z598]),(0,[z1,z140,z3,z11,z196,z8]),(0,[z1,z2,z3,z4,z756,z8])],[(0,[z1,z2,z3,z757,z5,z8]),(0,[z1,z2,z758,z3,z4,z8])],[(0,[z1,z2,z759,z3,z5,z8]),(0,[z1,z2,z3,z760,z5,z8]),(0,[z1,z2,z3,z4,z196,z8]),(0,[z1,z2,z3,z460,z5,z8]),(0,[z1,z2,z56,z162,z5,z8])],[(0,[z1,z2,z63,z4,z761,z8]),(0,[z1,z544,z3,z11,z5,z8])],[(0,[z1,z2,z84,z125,z5,z8]),(0,[z1,z2,z3,z762,z5,z8]),(0,[z1,z2,z763,z3,z4,z8]),(0,[z1,z2,z3,z5,z764,z8])]],
   [[(0,[z1,z2,z260,z11,z5,z8]),(0,[z1,z2,z765,z4,z5,z8]),(0,[z1,z2,z3,z5,z8,z766]),(0,[z1,z2,z767,z4,z5,z8]),(0,[z1,z2,z3,z768,z5,z8]),(1,[z1,z2,z3,z4,z769])],[(0,[z36,z1,z2,z63,z5,z124]),(0,[z1,z2,z3,z5,z770,z8])],[(0,[z1,z771,z2,z3,z5,z8]),(0,[z1,z2,z3,z772,z5,z8]),(0,[z1,z2,z3,z152,z23,z8]),(0,[z1,z82,z2,z93,z5,z8]),(0,[z503,z2,z3,z4,z19,z8])],[(0,[z1,z2,z3,z5,z8,z773]),(0,[z1,z2,z3,z4,z774,z8]),(0,[z1,z2,z775,z4,z5,z8]),(0,[z1,z2,z3,z149,z57,z8]),(0,[z1,z2,z534,z3,z33,z8]),(0,[z1,z2,z318,z4,z23,z8]),(0,[z1,z2,z776,z4,z5,z8]),(0,[z1,z2,z167,z4,z72,z8])],[(0,[z1,z26,z4,z5,z8,z357]),(0,[z1,z2,z26,z5,z8,z216]),(0,[z1,z2,z3,z415,z135,z8]),(0,[z1,z2,z26,z4,z777,z8])],[(0,[z1,z2,z3,z778,z5,z8]),(0,[z189,z1,z3,z779,z5,z8]),(0,[z1,z2,z780,z63,z4,z8]),(0,[z1,z2,z26,z93,z13,z8]),(0,[z1,z2,z781,z4,z5,z8]),(0,[z1,z29,z3,z4,z132,z6]),(0,[z1,z2,z3,z4,z782,z8])],[(0,[z1,z2,z3,z4,z5,z783]),(0,[z1,z2,z3,z4,z5,z784]),(0,[z157,z2,z442,z3,z278,z8]),(0,[z1,z127,z3,z11,z23,z8]),(0,[z1,z2,z365,z11,z5,z8]),(0,[z1,z2,z190,z170,z5,z8]),(0,[z1,z2,z3,z785,z5,z8])],[(0,[z39,z22,z3,z4,z5,z8]),(0,[z1,z2,z83,z4,z5,z215]),(0,[z189,z1,z3,z4,z8,z351]),(0,[z1,z2,z3,z300,z5,z8]),(0,[z1,z2,z3,z786,z5,z8]),(0,[z1,z2,z3,z787,z5,z8])],[(0,[z1,z788,z2,z3,z4,z8]),(0,[z1,z2,z32,z3,z480,z8]),(0,[z789,z1,z2,z4,z5,z8])],[(0,[z1,z2,z790,z4,z5,z8]),(0,[z1,z564,z3,z11,z5,z8]),(0,[z1,z556,z3,z11,z5,z8]),(0,[z791,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z792,z8]),(0,[z1,z2,z793,z4,z5,z8])],[(0,[z1,z794,z2,z3,z4,z8]),(0,[z795,z2,z3,z4,z5,z8])],[(0,[z1,z2,z3,z11,z5,z8]),(0,[z1,z2,z107,z239,z5,z8]),(0,[z157,z1,z2,z442,z3,z8]),(0,[z1,z4,z5,z8,z316,z357]),(0,[z1,z2,z63,z4,z459,z8]),(0,[z1,z3,z11,z5,z8,z675]),(0,[z1,z2,z796,z4,z5,z8]),(0,[z1,z2,z56,z4,z5,z8]),(0,[z1,z2,z3,z797,z5,z8]),(0,[z1,z2,z3,z5,z43,z326]),(0,[z1,z2,z3,z4,z8,z798])],[(0,[z100,z1,z2,z439,z5,z8]),(0,[z1,z20,z2,z596,z4,z8]),(0,[z1,z2,z3,z5,z799,z8]),(0,[z1,z118,z63,z4,z135,z8]),(0,[z1,z2,z92,z148,z5,z8])],[(0,[z1,z800,z2,z3,z4,z8]),(0,[z1,z2,z107,z93,z5,z8]),(0,[z1,z2,z801,z4,z5,z8]),(0,[z1,z2,z3,z802,z5,z8]),(0,[z1,z2,z3,z93,z560,z8])],[(0,[z1,z2,z803,z4,z5,z8]),(0,[z24,z625,z2,z4,z122,z8]),(0,[z121,z2,z3,z11,z99,z8]),(0,[z1,z2,z3,z804,z5,z8]),(0,[z1,z2,z3,z5,z8,z805])],[(0,[z1,z2,z3,z4,z806,z8]),(0,[z1,z2,z807,z4,z5,z8]),(0,[z1,z808,z2,z3,z4,z8])]],
   [[(0,[z1,z2,z809,z3,z4,z8]),(0,[z1,z2,z810,z4,z5,z8]),(0,[z377,z2,z247,z4,z5,z8]),(0,[z1,z811,z2,z3,z4,z8]),(0,[z1,z461,z3,z11,z5,z8]),(0,[z1,z2,z812,z93,z5,z8]),(0,[z1,z2,z3,z23,z8,z222])],[(0,[z1,z2,z63,z123,z5,z43]),(0,[z1,z26,z557,z4,z5,z8]),(0,[z1,z96,z3,z93,z560,z8]),(0,[z1,z2,z3,z93,z8,z113]),(0,[z1,z2,z90,z3,z33,z8]),(0,[z1,z2,z162,z57,z72,z8])],[(0,[z157,z653,z2,z3,z5,z8]),(0,[z1,z2,z569,z4,z636,z8]),(0,[z1,z2,z3,z162,z624,z8])],[(0,[z1,z2,z3,z11,z138,z8]),(0,[z1,z2,z813,z3,z4,z8]),(0,[z1,z3,z4,z5,z8,z814]),(0,[z1,z2,z815,z4,z5,z8]),(0,[z1,z385,z3,z4,z23,z8]),(0,[z1,z2,z816,z3,z5,z8])],[(0,[z1,z2,z93,z423,z5,z8]),(0,[z44,z1,z2,z3,z4,z769])],[(0,[z1,z2,z817,z3,z5,z8]),(0,[z1,z2,z3,z818,z5,z8]),(0,[z819,z1,z2,z3,z4,z8]),(0,[z1,z2,z3,z820,z5,z8]),(0,[z1,z2,z7,z476,z5,z8])],[(0,[z1,z2,z3,z11,z163,z8]),(0,[z1,z2,z26,z162,z57,z8]),(0,[z1,z2,z821,z3,z5,z8]),(0,[z1,z2,z3,z822,z5,z8])],[(0,[z1,z2,z3,z4,z823,z8]),(0,[z1,z2,z3,z396,z5,z8]),(0,[z1,z2,z170,z4,z453,z8])],[(0,[z1,z2,z198,z4,z13,z8]),(0,[z1,z454,z3,z93,z5,z8]),(0,[z79,z2,z3,z4,z5,z59]),(0,[z1,z2,z3,z824,z4,z8]),(0,[z1,z2,z825,z4,z5,z8]),(0,[z1,z2,z826,z4,z5,z8]),(0,[z1,z2,z4,z7,z539,z8]),(0,[z1,z2,z258,z3,z57,z8])],[(0,[z1,z2,z233,z3,z5,z8]),(0,[z1,z827,z3,z4,z5,z8]),(0,[z1,z20,z2,z4,z65,z8]),(0,[z1,z2,z3,z4,z828,z8])],[(0,[z1,z2,z83,z4,z23,z8]),(0,[z1,z2,z829,z4,z5,z8]),(0,[z1,z2,z3,z830,z5,z8])],[(0,[z1,z2,z3,z11,z180,z8]),(0,[z1,z2,z3,z93,z132,z8]),(0,[z1,z2,z85,z93,z5,z130])],[(0,[z1,z2,z831,z4,z5,z8]),(0,[z1,z2,z3,z832,z4,z8]),(0,[z1,z2,z833,z3,z4,z8]),(0,[z1,z2,z3,z93,z135,z8]),(0,[z25,z1,z2,z4,z342,z120])],[(0,[z100,z2,z116,z11,z5,z8]),(0,[z9,z2,z834,z4,z5,z8]),(0,[z1,z2,z63,z4,z8,z835]),(0,[z1,z544,z26,z4,z5,z8]),(0,[z1,z2,z141,z3,z23,z8])],[(0,[z1,z2,z3,z239,z142,z8]),(0,[z1,z2,z356,z3,z23,z8]),(0,[z1,z2,z3,z836,z5,z8]),(0,[z1,z2,z3,z837,z5,z8]),(0,[z1,z2,z190,z234,z5,z8]),(0,[z1,z2,z3,z162,z74,z8])],[(0,[z1,z2,z3,z5,z8,z838]),(0,[z1,z2,z3,z4,z839,z8]),(0,[z25,z1,z2,z580,z5,z120])]],
   [[(0,[z1,z2,z3,z93,z142,z8]),(0,[z1,z2,z32,z26,z33,z8]),(0,[z1,z2,z3,z4,z840,z8])],[(0,[z1,z2,z4,z5,z130,z597]),(0,[z79,z2,z3,z4,z5,z841]),(0,[z189,z1,z4,z5,z8,z316]),(0,[z1,z2,z3,z4,z8,z842]),(1,[z1,z2,z843,z5,z8]),(0,[z1,z2,z170,z167,z57,z8]),(0,[z1,z2,z844,z3,z5,z8])],[(0,[z1,z2,z63,z4,z496,z8]),(0,[z189,z39,z3,z4,z5,z8]),(0,[z100,z1,z2,z49,z5,z8]),(0,[z1,z140,z262,z11,z5,z8]),(0,[z1,z2,z845,z93,z5,z8]),(0,[z1,z254,z3,z4,z23,z8]),(0,[z1,z2,z4,z745,z21,z8])],[(0,[z24,z501,z2,z3,z4,z8]),(0,[z1,z2,z356,z63,z5,z8]),(0,[z1,z2,z3,z846,z11,z8]),(0,[z1,z2,z4,z5,z8,z847]),(0,[z1,z2,z3,z848,z5,z8])],[(0,[z503,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z849,z5,z8]),(0,[z1,z2,z262,z4,z5,z8]),(0,[z1,z2,z3,z11,z8,z850]),(0,[z1,z2,z318,z11,z5,z8]),(0,[z25,z1,z2,z4,z5,z120]),(0,[z1,z2,z851,z4,z5,z8])],[(0,[z1,z2,z3,z4,z375,z8]),(0,[z1,z2,z3,z852,z5,z8]),(0,[z24,z2,z4,z423,z122,z8]),(0,[z189,z1,z3,z4,z23,z8]),(0,[z189,z1,z3,z724,z5,z8]),(0,[z0,z1,z63,z4,z5,z54]),(0,[z1,z127,z26,z4,z23,z8]),(0,[z1,z2,z3,z4,z539,z8])],[(0,[z1,z554,z26,z4,z5,z8]),(0,[z1,z80,z2,z4,z531,z8]),(0,[z1,z2,z3,z11,z853,z8]),(0,[z1,z2,z3,z93,z854,z8]),(0,[z1,z2,z3,z4,z453,z8])],[(0,[z1,z2,z63,z4,z636,z8]),(0,[z36,z1,z2,z479,z3,z124])],[(0,[z1,z2,z3,z4,z855,z8]),(0,[z1,z2,z856,z4,z5,z8]),(0,[z1,z3,z93,z400,z5,z8]),(0,[z1,z2,z63,z4,z71,z97]),(0,[z1,z140,z26,z11,z5,z8]),(0,[z1,z2,z365,z4,z23,z8])],[(0,[z1,z2,z4,z5,z8,z857])],[(0,[z1,z2,z26,z4,z5,z8]),(0,[z38,z193,z3,z4,z5,z215]),(0,[z1,z2,z3,z5,z8,z858]),(0,[z41,z1,z4,z5,z8,z357])],[(0,[z1,z2,z859,z4,z5,z8]),(0,[z1,z140,z3,z11,z23,z8]),(0,[z1,z2,z4,z860,z5,z8])],[(0,[z861,z1,z2,z3,z4,z8]),(0,[z1,z2,z63,z11,z23,z8]),(0,[z1,z3,z557,z4,z23,z8]),(0,[z1,z2,z3,z4,z862,z8])],[(0,[z121,z2,z26,z4,z99,z8]),(0,[z1,z2,z68,z73,z5,z8]),(0,[z1,z2,z3,z5,z8,z863]),(0,[z1,z2,z3,z425,z322,z8]),(0,[z1,z2,z318,z4,z21,z8]),(0,[z1,z2,z864,z4,z5,z8])],[(0,[z1,z625,z2,z98,z5,z8]),(0,[z1,z274,z63,z4,z5,z8]),(0,[z1,z2,z26,z126,z5,z8]),(0,[z1,z89,z3,z4,z13,z8]),(0,[z0,z1,z3,z86,z5,z54]),(0,[z1,z2,z167,z199,z50,z8])],[(0,[z1,z2,z356,z423,z5,z8]),(0,[z69,z1,z2,z4,z8,z316]),(0,[z1,z2,z3,z865,z5,z8]),(0,[z1,z2,z433,z4,z5,z8]),(0,[z1,z461,z26,z4,z5,z8]),(0,[z1,z2,z866,z4,z5,z8]),(0,[z1,z2,z112,z4,z21,z8]),(0,[z1,z2,z167,z50,z322,z8])]],
   [[(0,[z1,z2,z350,z243,z5,z8]),(0,[z1,z530,z3,z4,z13,z8]),(0,[z1,z2,z3,z86,z636,z8]),(0,[z1,z2,z68,z843,z5,z8])],[(0,[z1,z867,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z868,z8]),(0,[z1,z2,z3,z126,z23,z8]),(0,[z1,z2,z11,z5,z8,z847]),(0,[z1,z2,z479,z3,z4,z8]),(0,[z1,z2,z32,z3,z524,z8])],[(0,[z1,z2,z26,z4,z138,z8]),(0,[z1,z2,z3,z4,z5,z869]),(0,[z1,z2,z4,z5,z870,z8]),(0,[z1,z2,z3,z871,z5,z8]),(0,[z1,z2,z3,z57,z872,z8])],[(0,[z1,z2,z873,z4,z5,z8]),(0,[z1,z26,z63,z4,z5,z8]),(0,[z1,z2,z3,z4,z874,z8]),(0,[z1,z2,z3,z149,z301,z8]),(0,[z875,z1,z2,z3,z5,z8])],[(0,[z1,z2,z295,z3,z11,z8]),(0,[z1,z2,z3,z876,z4,z8]),(0,[z1,z2,z877,z4,z5,z8]),(0,[z1,z2,z878,z11,z5,z8]),(0,[z110,z1,z2,z3,z5,z124]),(0,[z1,z2,z3,z261,z101,z8])],[(0,[z1,z2,z83,z4,z13,z8]),(0,[z1,z2,z3,z106,z496,z8]),(0,[z1,z2,z26,z4,z163,z8]),(0,[z36,z1,z2,z3,z5,z364]),(0,[z1,z2,z843,z10,z5,z8])],[(0,[z1,z2,z3,z4,z879,z8]),(0,[z2,z3,z880,z278,z5,z8]),(0,[z1,z2,z98,z423,z5,z8]),(0,[z41,z1,z2,z93,z5,z8]),(0,[z0,z1,z3,z4,z5,z716])],[],[(0,[z1,z2,z3,z881,z5,z8]),(0,[z1,z2,z3,z4,z882,z8]),(0,[z1,z63,z4,z5,z8,z357]),(0,[z1,z2,z883,z4,z5,z8]),(0,[z1,z63,z93,z11,z5,z8]),(0,[z1,z2,z26,z302,z5,z8]),(0,[z1,z2,z141,z3,z13,z8])],[(0,[z1,z2,z3,z4,z884,z8])],[(0,[z38,z885,z3,z4,z5,z8]),(0,[z100,z175,z2,z4,z5,z8]),(0,[z1,z2,z26,z4,z180,z8]),(0,[z1,z3,z93,z11,z13,z8]),(0,[z0,z1,z3,z4,z19,z54])],[(0,[z1,z2,z83,z11,z5,z8]),(0,[z1,z2,z3,z886,z5,z8]),(0,[z1,z2,z63,z239,z5,z8]),(0,[z1,z2,z887,z3,z4,z8]),(0,[z888,z1,z2,z4,z5,z8]),(0,[z1,z267,z63,z4,z5,z8]),(0,[z1,z2,z889,z3,z5,z8]),(0,[z1,z2,z3,z11,z179,z8]),(0,[z1,z2,z3,z4,z890,z8]),(0,[z1,z2,z93,z5,z72,z8]),(0,[z1,z544,z3,z4,z13,z8])],[(0,[z1,z2,z63,z4,z425,z8]),(0,[z1,z2,z891,z3,z23,z8])],[(0,[z38,z193,z3,z4,z23,z8]),(0,[z79,z2,z4,z5,z316,z59]),(0,[z1,z2,z3,z4,z268,z8]),(0,[z1,z2,z3,z395,z23,z8]),(0,[z1,z2,z3,z872,z33,z8])],[(0,[z1,z892,z2,z4,z5,z8]),(0,[z189,z1,z775,z4,z5,z8]),(0,[z2,z63,z4,z5,z8,z893])],[(0,[z100,z2,z116,z4,z23,z8]),(0,[z36,z1,z2,z3,z23,z124]),(0,[z1,z2,z3,z894,z5,z8]),(0,[z1,z2,z318,z4,z453,z8]),(0,[z1,z2,z167,z49,z50,z8])]],
   [[(0,[z1,z2,z3,z5,z872,z8])],[(0,[z1,z2,z3,z125,z496,z8]),(0,[z1,z96,z63,z93,z5,z8]),(0,[z895,z2,z3,z4,z5,z8])],[(0,[z1,z2,z3,z5,z8,z896]),(0,[z24,z1,z625,z2,z4,z8]),(0,[z1,z2,z26,z152,z5,z8]),(0,[z1,z2,z220,z4,z23,z8])],[(0,[z1,z2,z897,z4,z5,z8]),(0,[z38,z430,z3,z4,z5,z8]),(0,[z1,z2,z4,z5,z8,z898]),(0,[z1,z2,z3,z4,z899,z8]),(0,[z1,z127,z3,z4,z900,z8]),(0,[z1,z2,z365,z4,z13,z8]),(0,[z1,z2,z3,z4,z901,z8])],[(0,[z1,z2,z902,z4,z5,z8])],[(0,[z1,z2,z3,z11,z8,z351]),(0,[z1,z2,z26,z4,z853,z8]),(0,[z1,z2,z303,z4,z102,z8]),(0,[z1,z2,z26,z5,z322,z8]),(0,[z1,z2,z304,z412,z5,z8]),(0,[z1,z2,z3,z903,z5,z8])],[(0,[z430,z2,z3,z4,z5,z8]),(0,[z1,z2,z904,z4,z5,z8]),(0,[z189,z1,z3,z11,z5,z8]),(0,[z1,z140,z3,z11,z13,z8]),(0,[z1,z426,z3,z93,z5,z8])],[(0,[z1,z2,z3,z4,z5,z905]),(0,[z1,z2,z906,z4,z5,z8]),(0,[z1,z2,z442,z63,z4,z8]),(0,[z1,z2,z63,z11,z13,z8]),(0,[z1,z2,z3,z401,z23,z8]),(0,[z1,z2,z3,z907,z5,z8]),(0,[z1,z2,z3,z4,z8,z342])],[(0,[z1,z2,z3,z4,z13,z8]),(0,[z1,z2,z908,z4,z5,z8]),(0,[z1,z2,z141,z26,z5,z8]),(0,[z1,z2,z909,z4,z5,z8]),(0,[z1,z3,z4,z23,z273,z8])],[(0,[z1,z2,z3,z4,z910,z8]),(0,[z24,z2,z63,z4,z122,z8]),(0,[z1,z2,z3,z4,z97,z552])],[(0,[z1,z2,z3,z911,z5,z8]),(0,[z2,z3,z4,z23,z8,z912]),(0,[z44,z1,z2,z3,z4,z45])],[(0,[z1,z2,z170,z183,z5,z8]),(0,[z1,z2,z913,z4,z5,z8]),(0,[z914,z2,z3,z4,z5,z8]),(0,[z1,z2,z915,z3,z93,z8])],[(0,[z1,z2,z17,z11,z5,z8]),(0,[z1,z2,z3,z126,z13,z8]),(0,[z110,z1,z2,z3,z5,z184]),(0,[z1,z2,z916,z3,z13,z8]),(0,[z1,z2,z68,z170,z453,z8])],[(0,[z1,z2,z3,z917,z5,z8]),(0,[z1,z2,z918,z4,z5,z8])],[(0,[z1,z2,z63,z5,z8,z919])],[(0,[z1,z2,z295,z3,z93,z8]),(0,[z1,z2,z920,z93,z5,z8]),(0,[z1,z2,z3,z4,z186,z8]),(0,[z1,z2,z569,z86,z5,z8]),(0,[z1,z2,z3,z4,z921,z8]),(0,[z1,z2,z3,z8,z222,z342])]],
   [[(0,[z1,z2,z922,z3,z5,z8]),(0,[z1,z2,z26,z412,z5,z8]),(0,[z1,z2,z303,z4,z50,z8])],[(0,[z1,z2,z107,z4,z142,z8]),(0,[z1,z2,z923,z4,z5,z8]),(0,[z1,z2,z3,z4,z924,z8]),(0,[z1,z925,z2,z4,z5,z8])],[(0,[z1,z926,z3,z4,z5,z8]),(0,[z1,z2,z3,z93,z19,z8]),(0,[z1,z2,z68,z522,z5,z8])],[(0,[z1,z2,z63,z199,z5,z8]),(0,[z1,z2,z92,z7,z5,z8]),(0,[z1,z2,z927,z93,z5,z8]),(0,[z1,z2,z68,z170,z23,z8]),(0,[z1,z2,z3,z412,z23,z8])],[(0,[z1,z548,z3,z4,z23,z8]),(0,[z1,z2,z928,z3,z4,z8])],[(0,[z1,z2,z3,z93,z5,z229]),(0,[z1,z2,z63,z47,z5,z8]),(0,[z1,z3,z4,z929,z5,z8]),(0,[z1,z174,z63,z4,z5,z8]),(0,[z1,z2,z3,z152,z268,z8]),(0,[z516,z1,z2,z3,z4,z45]),(0,[z1,z2,z4,z5,z8,z930])],[(0,[z1,z2,z931,z4,z5,z8]),(0,[z1,z165,z2,z63,z4,z8]),(0,[z1,z2,z3,z302,z13,z8])],[(0,[z157,z2,z3,z278,z5,z8]),(0,[z30,z1,z2,z3,z425,z8]),(0,[z24,z2,z3,z98,z122,z8])],[(0,[z38,z193,z3,z4,z13,z8]),(0,[z79,z69,z2,z3,z4,z59]),(0,[z932,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z933,z5,z8]),(0,[z934,z1,z2,z3,z5,z8])],[(0,[z1,z29,z365,z4,z5,z6]),(0,[z1,z2,z10,z541,z5,z8])],[(0,[z1,z2,z84,z4,z5,z8]),(0,[z1,z2,z3,z935,z5,z8]),(0,[z100,z2,z116,z4,z13,z8]),(0,[z1,z2,z4,z5,z8,z936]),(0,[z1,z2,z26,z4,z179,z8]),(0,[z1,z2,z10,z148,z5,z8]),(0,[z1,z2,z937,z3,z4,z8]),(0,[z36,z1,z2,z3,z13,z124]),(0,[z44,z1,z2,z141,z3,z45])],[(0,[z1,z3,z4,z5,z6,z229]),(0,[z1,z2,z3,z938,z4,z8]),(0,[z1,z2,z3,z4,z939,z8]),(0,[z1,z2,z32,z7,z50,z8])],[(0,[z1,z2,z3,z415,z5,z8]),(0,[z1,z2,z3,z4,z745,z8])],[(0,[z1,z2,z220,z4,z13,z8]),(0,[z1,z2,z3,z302,z186,z8])],[(0,[z38,z193,z3,z11,z5,z8]),(0,[z1,z2,z3,z4,z8,z940]),(0,[z1,z29,z3,z4,z5,z6]),(0,[z1,z2,z10,z7,z5,z8])],[(0,[z39,z22,z3,z4,z23,z8]),(0,[z69,z1,z2,z3,z4,z8]),(1,[z1,z727,z4,z5,z8]),(0,[z1,z2,z3,z300,z23,z8]),(0,[z1,z2,z258,z3,z33,z8])]],
   [[(0,[z1,z2,z3,z941,z5,z8]),(0,[z121,z1,z625,z2,z4,z8]),(0,[z1,z2,z942,z3,z5,z8]),(0,[z1,z2,z3,z152,z13,z8]),(0,[z25,z1,z62,z2,z4,z120])],[(0,[z100,z2,z439,z116,z5,z8]),(0,[z1,z2,z3,z5,z943,z8]),(0,[z1,z2,z944,z3,z13,z8]),(0,[z1,z2,z318,z4,z13,z8]),(0,[z1,z2,z258,z3,z5,z8])],[(0,[z1,z2,z84,z4,z138,z8]),(0,[z1,z2,z3,z945,z5,z8]),(0,[z1,z946,z2,z3,z4,z8]),(0,[z1,z254,z26,z4,z5,z8]),(0,[z1,z466,z3,z93,z5,z8]),(0,[z1,z2,z3,z4,z947,z8]),(0,[z1,z948,z2,z4,z5,z8])],[(0,[z1,z2,z3,z5,z8,z949]),(0,[z1,z2,z295,z26,z4,z8]),(0,[z1,z2,z3,z950,z5,z8]),(0,[z1,z3,z4,z13,z147,z8]),(0,[z1,z2,z3,z4,z951,z8]),(0,[z1,z2,z3,z952,z5,z8]),(0,[z1,z2,z220,z11,z5,z8]),(0,[z1,z2,z56,z4,z23,z8]),(0,[z1,z2,z3,z4,z953,z8]),(0,[z1,z2,z202,z4,z312,z8]),(0,[z954,z1,z2,z3,z5,z8])],[(0,[z1,z2,z10,z28,z5,z8]),(0,[z1,z2,z3,z955,z5,z8]),(0,[z1,z165,z2,z233,z3,z8]),(0,[z1,z2,z4,z5,z956,z8]),(0,[z1,z2,z26,z4,z8,z351]),(0,[z1,z3,z5,z8,z216,z357]),(0,[z1,z118,z63,z4,z5,z8]),(0,[z1,z2,z63,z49,z5,z8])],[(0,[z189,z1,z26,z4,z5,z8]),(0,[z1,z2,z191,z4,z179,z8]),(0,[z1,z2,z3,z957,z5,z8]),(0,[z1,z2,z3,z4,z769,z45])],[(0,[z1,z2,z958,z3,z4,z8]),(0,[z1,z3,z93,z13,z23,z8]),(0,[z1,z2,z959,z4,z5,z8])],[(0,[z1,z2,z3,z4,z960,z8]),(0,[z1,z108,z26,z4,z5,z8]),(0,[z1,z2,z3,z415,z163,z8]),(0,[z1,z3,z4,z5,z8,z716]),(0,[z1,z2,z4,z539,z72,z8]),(0,[z25,z1,z2,z4,z539,z8]),(0,[z961,z1,z2,z3,z4,z8])],[(0,[z1,z2,z3,z962,z5,z8]),(0,[z1,z2,z107,z47,z5,z8]),(0,[z1,z2,z3,z4,z8,z963]),(0,[z1,z118,z63,z126,z5,z8]),(0,[z1,z964,z2,z4,z5,z8]),(0,[z1,z2,z170,z3,z425,z8])],[(0,[z2,z3,z4,z5,z882,z8]),(0,[z1,z2,z63,z98,z5,z8]),(0,[z1,z2,z260,z93,z5,z8]),(0,[z1,z2,z3,z4,z8,z965])],[(0,[z1,z2,z966,z4,z5,z8]),(0,[z1,z2,z4,z5,z8,z967]),(0,[z159,z2,z3,z4,z5,z841]),(0,[z204,z2,z484,z4,z5,z8]),(0,[z1,z2,z3,z968,z5,z8])],[(0,[z1,z2,z3,z969,z5,z8]),(0,[z1,z2,z970,z3,z5,z8]),(0,[z69,z1,z2,z3,z8,z216]),(0,[z1,z2,z63,z5,z8,z392]),(0,[z1,z2,z92,z78,z5,z8]),(0,[z1,z616,z3,z93,z5,z8]),(0,[z1,z971,z2,z4,z5,z8])],[(0,[z972,z2,z3,z4,z23,z8]),(0,[z1,z29,z3,z302,z5,z6]),(0,[z1,z2,z3,z4,z973,z8]),(0,[z1,z2,z4,z5,z8,z974])],[(0,[z1,z2,z3,z11,z741,z8]),(0,[z1,z2,z32,z3,z594,z8]),(0,[z44,z1,z2,z3,z4,z410])],[(0,[z1,z2,z63,z106,z5,z8]),(0,[z1,z2,z3,z975,z5,z8]),(0,[z1,z2,z17,z4,z23,z8]),(0,[z1,z2,z976,z4,z5,z8]),(0,[z1,z2,z977,z4,z5,z8]),(0,[z978,z1,z3,z5,z8,z357]),(0,[z1,z2,z63,z4,z560,z8]),(0,[z1,z2,z3,z412,z13,z8]),(0,[z1,z2,z68,z170,z13,z8]),(0,[z1,z2,z979,z3,z5,z8])],[(0,[z1,z2,z26,z4,z5,z215]),(0,[z1,z2,z980,z4,z5,z8]),(0,[z24,z2,z3,z4,z565,z8]),(0,[z1,z118,z63,z4,z163,z8]),(0,[z1,z2,z3,z5,z8,z222])]],
   [[(0,[z2,z87,z834,z4,z5,z8])],[(0,[z1,z2,z3,z981,z5,z8]),(0,[z1,z631,z3,z4,z23,z8]),(0,[z1,z2,z3,z4,z982,z8]),(0,[z1,z2,z258,z3,z180,z8]),(0,[z1,z2,z3,z983,z5,z8]),(0,[z1,z2,z984,z4,z5,z8])],[(0,[z1,z2,z3,z4,z23,z215]),(0,[z1,z2,z63,z4,z8,z113]),(0,[z1,z2,z3,z4,z985,z8]),(0,[z1,z677,z3,z93,z5,z8]),(0,[z1,z2,z3,z986,z5,z8])],[(0,[z1,z2,z447,z4,z179,z8]),(0,[z1,z2,z987,z4,z5,z8]),(0,[z1,z29,z220,z4,z5,z6]),(0,[z1,z2,z4,z5,z8,z988]),(0,[z1,z82,z2,z5,z8,z392])],[(0,[z1,z2,z3,z4,z8,z989]),(0,[z69,z41,z1,z2,z4,z8]),(0,[z1,z2,z990,z3,z11,z8]),(0,[z1,z2,z3,z4,z8,z991]),(0,[z1,z2,z544,z4,z21,z8]),(0,[z1,z62,z2,z4,z130,z8]),(0,[z1,z2,z3,z5,z8,z992])],[(0,[z100,z2,z834,z4,z5,z8]),(0,[z1,z20,z2,z7,z57,z8])],[(0,[z1,z2,z233,z63,z5,z8]),(0,[z1,z2,z3,z11,z196,z8]),(0,[z1,z2,z10,z78,z5,z8]),(0,[z1,z2,z580,z3,z5,z8]),(0,[z1,z2,z3,z231,z57,z8]),(0,[z1,z2,z993,z3,z5,z8]),(0,[z1,z2,z3,z162,z632,z8])],[(0,[z121,z2,z3,z93,z99,z8]),(0,[z1,z2,z63,z994,z5,z8]),(0,[z1,z2,z304,z4,z23,z8]),(0,[z1,z2,z3,z4,z71,z615]),(0,[z1,z995,z3,z4,z5,z8]),(0,[z1,z2,z996,z4,z5,z8])],[(0,[z1,z2,z191,z4,z5,z8]),(0,[z1,z2,z63,z4,z394,z8]),(0,[z1,z2,z3,z4,z761,z8]),(0,[z997,z2,z3,z4,z5,z8]),(0,[z1,z2,z93,z5,z8,z53]),(0,[z1,z2,z998,z4,z13,z8]),(0,[z1,z82,z2,z141,z5,z8])],[(0,[z1,z378,z63,z4,z5,z8]),(0,[z1,z80,z2,z4,z623,z8]),(0,[z1,z2,z3,z13,z8,z222]),(0,[z1,z2,z197,z3,z594,z8])],[(0,[z1,z2,z3,z4,z999,z8]),(0,[z79,z2,z3,z4,z351,z59]),(0,[z1,z2,z4,z5,z1000,z8]),(0,[z1,z2,z10,z4,z453,z8]),(0,[z1,z2,z577,z4,z50,z8])],[(0,[z1,z1001,z2,z3,z4,z8]),(0,[z1,z2,z3,z47,z142,z8]),(0,[z1,z2,z1002,z3,z5,z8]),(0,[z1,z1003,z2,z4,z5,z8]),(0,[z1,z2,z3,z1004,z5,z8])],[(0,[z1,z2,z3,z93,z138,z8]),(0,[z1,z2,z1005,z3,z5,z8]),(0,[z1,z2,z356,z3,z13,z8]),(0,[z1,z2,z3,z1006,z5,z8]),(0,[z1,z2,z63,z4,z132,z8]),(0,[z1,z2,z262,z4,z23,z8]),(0,[z25,z1,z2,z4,z23,z120])],[(0,[z1,z2,z3,z4,z496,z229]),(0,[z38,z193,z26,z4,z5,z8]),(0,[z1,z2,z1007,z4,z5,z8]),(0,[z1,z2,z63,z4,z135,z8]),(0,[z1,z2,z26,z395,z5,z8]),(0,[z1,z2,z1008,z4,z5,z8]),(0,[z1,z2,z3,z4,z1009,z8]),(0,[z1,z2,z4,z5,z8,z1010])],[(0,[z9,z2,z87,z4,z5,z8]),(0,[z1,z2,z3,z5,z8,z1011]),(0,[z1,z2,z998,z11,z5,z8]),(0,[z1,z2,z32,z3,z322,z8]),(0,[z1,z2,z1012,z3,z5,z8])],[(0,[z1,z2,z3,z1013,z5,z8]),(0,[z1,z2,z3,z93,z163,z8]),(0,[z1,z108,z26,z152,z5,z8]),(0,[z1,z2,z3,z4,z1014,z8])]],
   [[(0,[z39,z22,z3,z11,z5,z8]),(0,[z1,z2,z34,z40,z4,z8])],[(0,[z1,z2,z63,z4,z142,z8]),(0,[z1,z2,z4,z1015,z5,z8]),(0,[z1,z3,z4,z647,z23,z8]),(0,[z1,z2,z1016,z4,z5,z8]),(0,[z1,z2,z3,z4,z1017,z8]),(0,[z1,z2,z3,z4,z8,z1018])],[(0,[z1,z2,z1019,z4,z5,z8]),(0,[z241,z2,z3,z4,z353,z8])],[(0,[z1,z2,z3,z4,z1020,z8]),(0,[z189,z1,z3,z4,z13,z8]),(0,[z1,z2,z4,z5,z8,z1021]),(0,[z1,z450,z3,z93,z5,z8]),(0,[z1,z2,z56,z7,z5,z8])],[(0,[z157,z1,z2,z3,z425,z8]),(0,[z1,z2,z56,z11,z5,z8]),(0,[z1,z2,z3,z93,z180,z8]),(0,[z1,z230,z2,z4,z328,z8])],[(0,[z1,z2,z198,z239,z5,z8]),(0,[z1,z2,z3,z4,z8,z1022]),(0,[z1,z2,z4,z1023,z5,z8]),(0,[z1,z2,z3,z4,z459,z8]),(0,[z1,z2,z68,z162,z50,z8]),(0,[z1,z20,z2,z558,z4,z8])],[(0,[z1,z2,z447,z4,z5,z8]),(0,[z1,z2,z3,z23,z8,z392]),(0,[z1,z2,z1024,z4,z5,z8])],[(0,[z1,z2,z1025,z3,z5,z8]),(0,[z1,z2,z1026,z3,z5,z8]),(0,[z1,z2,z198,z93,z5,z8]),(0,[z1,z2,z3,z4,z8,z1027]),(0,[z1,z2,z63,z4,z854,z8]),(0,[z1,z2,z26,z401,z5,z8]),(0,[z1,z2,z433,z4,z23,z8]),(0,[z1,z2,z3,z1028,z5,z8])],[(0,[z1,z2,z63,z40,z4,z8]),(0,[z1,z2,z3,z1029,z5,z8]),(0,[z1,z2,z3,z4,z1030,z8])],[(0,[z1,z2,z17,z4,z13,z8]),(0,[z1,z2,z63,z4,z1031,z8])],[(0,[z1,z2,z1032,z26,z5,z8])],[(0,[z1,z2,z3,z4,z1033,z8]),(0,[z1,z2,z173,z4,z5,z8]),(0,[z1,z2,z3,z4,z1034,z8]),(0,[z1,z2,z3,z123,z5,z43])],[(0,[z1,z2,z3,z4,z1035,z8]),(0,[z1,z2,z356,z26,z5,z8]),(0,[z1,z18,z3,z4,z23,z8]),(0,[z1,z2,z3,z103,z132,z8]),(0,[z1,z2,z3,z1036,z5,z8]),(0,[z1,z2,z3,z4,z71,z769])],[(0,[z1,z2,z3,z4,z13,z215]),(0,[z1,z3,z4,z632,z13,z8]),(0,[z1,z2,z1037,z3,z4,z8]),(0,[z1,z2,z365,z4,z186,z8]),(0,[z1,z2,z3,z57,z180,z8]),(0,[z1,z2,z4,z5,z745,z8])],[(0,[z1,z2,z3,z1038,z5,z8]),(0,[z1,z1039,z3,z4,z5,z8]),(0,[z1,z3,z727,z4,z5,z8]),(0,[z1,z2,z479,z63,z4,z8]),(0,[z1,z3,z11,z5,z8,z209]),(0,[z1,z2,z1040,z3,z4,z8]),(0,[z1,z2,z68,z170,z539,z8])],[(0,[z1,z2,z262,z4,z196,z8])]],
   [[(0,[z1,z165,z2,z3,z11,z8]),(0,[z1,z2,z4,z5,z8,z1041]),(0,[z1,z2,z3,z4,z1042,z8])],[(0,[z1,z2,z3,z1043,z5,z8]),(0,[z1,z2,z68,z310,z5,z8]),(0,[z1,z2,z3,z4,z1044,z8]),(0,[z1,z2,z3,z5,z1045,z8]),(0,[z1,z20,z2,z4,z624,z8])],[(0,[z1,z2,z3,z4,z8,z1046]),(0,[z1,z2,z3,z5,z43,z482]),(0,[z2,z274,z3,z4,z5,z59]),(0,[z79,z41,z2,z4,z5,z59]),(0,[z1,z2,z304,z4,z13,z8]),(0,[z1,z2,z258,z3,z97,z8]),(0,[z1,z2,z1047,z4,z5,z8]),(0,[z1,z2,z141,z5,z8,z53])],[(0,[z1,z2,z3,z11,z5,z215])],[(0,[z1,z2,z3,z1048,z5,z8]),(0,[z1,z20,z2,z4,z373,z8]),(0,[z1,z2,z4,z50,z681,z8]),(0,[z1,z2,z3,z1049,z5,z8]),(0,[z1,z2,z493,z4,z23,z8])],[(0,[z1,z2,z1050,z3,z5,z8]),(0,[z1,z2,z63,z93,z23,z8]),(0,[z1,z2,z26,z4,z196,z8]),(0,[z1,z2,z26,z460,z5,z8])],[(0,[z1,z2,z3,z4,z1051,z8]),(0,[z1,z892,z2,z4,z23,z8])],[(0,[z1,z2,z3,z4,z1052,z8]),(0,[z1,z2,z3,z4,z8,z835]),(0,[z1,z89,z3,z412,z13,z8]),(0,[z1,z2,z522,z4,z5,z8])],[(0,[z1,z2,z233,z295,z3,z8]),(0,[z1,z2,z3,z4,z1053,z8]),(0,[z157,z2,z17,z278,z5,z8]),(0,[z1,z456,z2,z4,z328,z8]),(0,[z1,z2,z304,z11,z5,z8]),(0,[z1,z2,z3,z460,z23,z8]),(0,[z1,z684,z3,z4,z13,z8])],[(0,[z189,z193,z3,z4,z5,z8]),(0,[z9,z1,z165,z2,z4,z8]),(0,[z1,z2,z3,z4,z1054,z8]),(0,[z1,z2,z1055,z4,z5,z8]),(0,[z1,z2,z1056,z3,z4,z8]),(0,[z1,z2,z3,z311,z5,z43])],[(0,[z39,z22,z3,z4,z375,z8]),(0,[z1,z2,z1057,z4,z5,z8]),(0,[z1,z625,z2,z4,z5,z8]),(0,[z204,z2,z87,z4,z5,z8]),(0,[z1,z2,z3,z93,z1058,z8]),(0,[z1,z2,z433,z460,z5,z8]),(0,[z1059,z1,z2,z4,z5,z8])],[(0,[z1,z2,z1060,z4,z5,z8]),(0,[z1,z2,z3,z4,z1061,z8]),(0,[z1,z2,z3,z395,z13,z8]),(0,[z1,z2,z4,z1062,z23,z8])],[(0,[z1,z2,z3,z4,z496,z8]),(0,[z1,z584,z2,z7,z5,z8])],[(0,[z1,z265,z26,z4,z5,z8]),(0,[z1,z2,z3,z152,z459,z8]),(0,[z1,z2,z1063,z4,z5,z8]),(0,[z1,z2,z262,z11,z5,z8]),(0,[z25,z1,z2,z11,z5,z120]),(0,[z1,z2,z10,z162,z21,z8])],[(0,[z1,z2,z3,z11,z375,z8]),(0,[z1,z2,z1064,z4,z5,z8]),(0,[z1065,z1,z2,z3,z4,z8]),(0,[z189,z1,z3,z4,z951,z8]),(0,[z1,z2,z289,z170,z5,z8]),(0,[z1,z2,z569,z4,z19,z8])],[(0,[z1,z2,z84,z4,z5,z215]),(0,[z39,z22,z26,z4,z5,z8]),(0,[z1,z2,z3,z4,z1066,z8]),(0,[z1067,z1,z2,z3,z5,z8]),(0,[z1,z2,z26,z300,z5,z8]),(0,[z1,z2,z3,z11,z453,z8]),(0,[z0,z1,z3,z4,z5,z54]),(0,[z1,z2,z4,z5,z8,z1068]),(0,[z1,z2,z1069,z4,z5,z8])]],
   [[(0,[z157,z2,z3,z880,z5,z8]),(0,[z1,z2,z1070,z3,z4,z8]),(0,[z1,z2,z1071,z93,z5,z8]),(0,[z1,z2,z3,z4,z900,z8])],[(0,[z159,z2,z3,z11,z5,z327]),(0,[z1,z2,z3,z4,z636,z8]),(0,[z44,z1,z2,z4,z53,z45])],[(0,[z1,z2,z3,z1072,z5,z8]),(0,[z1,z2,z3,z8,z216,z351]),(0,[z1,z2,z1073,z4,z5,z8])],[(0,[z1,z2,z1074,z4,z5,z8]),(0,[z1,z2,z26,z11,z5,z8]),(0,[z1,z2,z3,z149,z74,z8]),(0,[z185,z1,z2,z3,z5,z364])],[(0,[z1,z2,z83,z93,z5,z8]),(0,[z1,z2,z3,z1075,z5,z8]),(0,[z1,z2,z260,z4,z394,z8]),(0,[z1,z2,z3,z93,z179,z8]),(0,[z1,z2,z1076,z4,z5,z8]),(0,[z1,z3,z4,z900,z23,z8]),(0,[z1,z2,z304,z396,z5,z8]),(0,[z1,z2,z3,z4,z1077,z8])],[(0,[z1,z2,z3,z401,z13,z8])],[(0,[z1,z1078,z3,z4,z5,z8]),(0,[z1,z689,z26,z4,z5,z8]),(0,[z1,z2,z3,z11,z23,z8]),(0,[z1,z584,z2,z4,z21,z8]),(0,[z1,z2,z3,z4,z1079,z8])],[(0,[z1,z2,z63,z86,z5,z8]),(0,[z44,z1,z2,z63,z4,z45]),(0,[z1,z2,z1080,z4,z5,z8]),(0,[z1,z2,z220,z4,z186,z8]),(0,[z1,z2,z1081,z4,z5,z8])],[(0,[z1,z2,z3,z780,z4,z8]),(0,[z1,z2,z3,z4,z1082,z8]),(0,[z1,z2,z433,z11,z5,z8]),(0,[z1,z2,z1083,z4,z5,z8]),(0,[z1,z2,z3,z162,z476,z8]),(0,[z1,z2,z1084,z4,z5,z8])],[(0,[z1,z3,z93,z1085,z5,z8]),(0,[z1,z2,z3,z93,z1086,z8]),(0,[z2,z3,z4,z5,z8,z912]),(0,[z1,z2,z170,z5,z8,z336]),(0,[z1,z2,z49,z5,z21,z8]),(0,[z1,z2,z258,z3,z50,z8])],[(0,[z819,z1,z3,z4,z8,z357]),(0,[z427,z1,z2,z4,z5,z120]),(0,[z1,z2,z891,z26,z5,z8]),(0,[z1,z2,z1087,z4,z5,z8])],[(0,[z2,z885,z3,z4,z5,z8]),(0,[z618,z1,z2,z10,z5,z8]),(0,[z1,z2,z68,z313,z5,z8]),(0,[z1,z2,z4,z1088,z5,z8])],[(0,[z1,z26,z63,z11,z5,z8]),(0,[z1,z2,z290,z170,z5,z8]),(0,[z1,z2,z32,z3,z489,z8]),(0,[z1089,z1,z2,z3,z4,z23]),(0,[z1,z2,z3,z5,z1090,z8]),(0,[z1,z2,z1091,z4,z5,z8])],[(0,[z38,z193,z84,z4,z5,z8]),(0,[z1,z18,z3,z11,z5,z8]),(0,[z36,z1,z2,z26,z5,z124]),(0,[z1,z1092,z2,z3,z4,z8]),(0,[z1,z2,z843,z3,z5,z8])],[(0,[z1,z2,z63,z103,z5,z8]),(0,[z1,z2,z816,z3,z23,z8])],[(0,[z1,z2,z3,z1093,z5,z8]),(0,[z157,z2,z3,z278,z23,z8]),(0,[z189,z1,z3,z93,z5,z8]),(0,[z1,z2,z493,z4,z13,z8])]],
   [[(0,[z1,z2,z3,z5,z8,z1094]),(0,[z1095,z2,z3,z4,z5,z8]),(0,[z1,z2,z63,z93,z13,z8]),(0,[z1,z2,z3,z4,z5,z716])],[(0,[z1,z2,z3,z1096,z5,z8]),(0,[z1,z1097,z2,z4,z5,z8]),(0,[z430,z2,z3,z460,z5,z8])],[(0,[z1,z2,z4,z5,z1098,z8]),(0,[z1,z2,z3,z300,z268,z8]),(0,[z1,z2,z1099,z4,z5,z8]),(0,[z1,z127,z3,z93,z23,z8]),(0,[z1,z2,z365,z93,z5,z8]),(0,[z1,z2,z3,z396,z23,z8])],[(0,[z1,z2,z439,z3,z5,z8]),(0,[z1,z2,z1100,z4,z5,z8]),(0,[z79,z2,z3,z4,z23,z59]),(0,[z1,z2,z63,z4,z19,z8]),(0,[z1,z554,z3,z93,z5,z8]),(0,[z1,z2,z3,z460,z13,z8]),(0,[z44,z1,z2,z141,z3,z8])],[(0,[z1,z2,z233,z3,z23,z8]),(0,[z1,z1101,z2,z3,z4,z8]),(0,[z1,z2,z4,z5,z8,z1102])],[(0,[z1,z2,z3,z239,z5,z8]),(0,[z1,z140,z3,z1085,z5,z8]),(0,[z1,z2,z493,z11,z5,z8]),(0,[z75,z1,z2,z10,z5,z8])],[(0,[z1,z2,z63,z4,z5,z229]),(0,[z0,z1,z3,z4,z5,z229]),(0,[z1,z2,z3,z4,z1103,z8]),(0,[z1,z2,z3,z11,z268,z8]),(0,[z1,z2,z3,z4,z425,z8])],[(0,[z1,z2,z3,z93,z5,z8]),(0,[z1,z2,z1104,z4,z5,z8])],[(0,[z1,z2,z197,z3,z489,z8]),(0,[z1,z2,z32,z3,z674,z8])],[(0,[z1,z2,z26,z4,z8,z842]),(0,[z1,z2,z776,z4,z13,z8])],[],[(0,[z1,z2,z1105,z3,z4,z8]),(0,[z1,z96,z3,z93,z5,z8]),(0,[z1,z2,z1106,z4,z5,z8]),(0,[z1,z89,z304,z4,z13,z8]),(0,[z1,z2,z1107,z4,z5,z8])],[(0,[z1,z2,z4,z1108,z5,z8]),(0,[z69,z1,z2,z63,z4,z8]),(0,[z77,z1,z2,z5,z8,z316]),(0,[z1,z118,z63,z4,z23,z8]),(0,[z1,z2,z4,z23,z72,z8]),(0,[z1,z2,z3,z86,z19,z8]),(0,[z36,z1,z2,z3,z5,z514])],[(0,[z1,z2,z63,z125,z5,z8]),(0,[z39,z22,z3,z4,z13,z8]),(0,[z1,z2,z26,z4,z375,z8]),(0,[z1,z2,z3,z1109,z5,z8]),(0,[z1,z1110,z2,z4,z5,z8]),(0,[z1,z2,z942,z63,z5,z8]),(0,[z1,z2,z3,z300,z13,z8]),(0,[z1,z2,z3,z787,z13,z8])],[(0,[z1,z2,z1111,z3,z5,z8]),(0,[z240,z2,z508,z4,z5,z8]),(0,[z1,z2,z258,z63,z5,z8]),(0,[z1,z2,z750,z26,z5,z8]),(0,[z1,z2,z26,z4,z453,z8]),(0,[z1,z1112,z2,z3,z4,z8]),(0,[z1,z2,z170,z199,z5,z8])],[(0,[z1,z2,z3,z1113,z5,z8]),(0,[z1,z2,z3,z1114,z5,z8]),(0,[z1,z165,z2,z26,z4,z8]),(0,[z157,z2,z178,z3,z5,z8]),(0,[z224,z2,z3,z693,z5,z8]),(0,[z503,z2,z3,z4,z23,z8]),(0,[z1,z2,z3,z23,z8,z1115]),(0,[z1,z2,z56,z5,z33,z8])]],
   [[(0,[z1,z2,z3,z5,z8,z1116]),(0,[z159,z2,z26,z4,z5,z327]),(0,[z1,z2,z569,z4,z5,z8]),(0,[z1,z2,z3,z11,z8,z342]),(0,[z1,z2,z93,z5,z8,z1117]),(0,[z1,z2,z167,z4,z296,z8])],[(0,[z1,z2,z63,z162,z57,z8]),(0,[z1,z2,z3,z11,z13,z8]),(0,[z1,z2,z56,z4,z13,z8]),(0,[z503,z2,z433,z4,z5,z8]),(0,[z1,z2,z56,z5,z43,z8])],[(0,[z1,z2,z3,z1118,z5,z8]),(0,[z1,z2,z3,z1119,z5,z8])],[(0,[z1,z2,z1120,z4,z5,z8]),(0,[z1,z1121,z2,z3,z4,z8]),(0,[z1,z2,z1122,z3,z5,z8]),(0,[z24,z2,z3,z4,z122,z8]),(0,[z1,z2,z1123,z3,z5,z8]),(0,[z1,z466,z63,z4,z5,z8]),(0,[z1124,z1,z2,z3,z5,z8])],[(0,[z1,z2,z442,z3,z11,z8]),(0,[z1,z2,z290,z234,z5,z8]),(0,[z1,z2,z1125,z3,z4,z8])],[(0,[z1,z2,z26,z4,z23,z8]),(0,[z1,z2,z3,z4,z1126,z8])],[(0,[z1,z2,z1127,z3,z5,z8]),(0,[z1,z2,z5,z8,z216,z316])],[(0,[z38,z193,z3,z93,z5,z8]),(0,[z1,z2,z3,z5,z8,z1128]),(0,[z1,z2,z1129,z4,z5,z8])],[(0,[z100,z501,z2,z4,z5,z8]),(0,[z1,z2,z3,z5,z8,z919]),(0,[z1,z2,z479,z3,z11,z8]),(0,[z1,z127,z35,z4,z23,z8]),(0,[z1,z20,z2,z4,z21,z8])],[(0,[z1,z2,z3,z106,z5,z229]),(0,[z100,z2,z116,z93,z5,z8]),(0,[z1,z127,z173,z4,z23,z8]),(0,[z1,z89,z3,z4,z900,z8])],[(0,[z1,z2,z1130,z3,z4,z8]),(0,[z1,z2,z1131,z4,z5,z8]),(0,[z1,z2,z803,z11,z5,z8]),(0,[z44,z1,z2,z3,z4,z514])],[(0,[z22,z885,z3,z4,z5,z8]),(0,[z1,z2,z198,z4,z142,z8]),(0,[z1,z26,z727,z4,z5,z8]),(0,[z1,z2,z3,z1132,z4,z8]),(0,[z1,z2,z3,z4,z362,z346]),(0,[z1,z2,z10,z167,z33,z8])],[(0,[z1,z2,z83,z4,z496,z8]),(0,[z1,z2,z220,z93,z5,z8])],[(0,[z642,z2,z3,z4,z5,z59]),(0,[z1,z2,z35,z4,z5,z8]),(0,[z1,z2,z3,z4,z23,z869]),(0,[z1,z2,z3,z396,z13,z8]),(0,[z1,z2,z3,z199,z5,z8])],[(0,[z79,z2,z3,z4,z13,z59]),(0,[z1,z26,z63,z4,z23,z8]),(0,[z1,z2,z32,z3,z872,z8]),(0,[z1,z2,z3,z5,z8,z1133])],[(0,[z1,z2,z233,z3,z13,z8])]],
   [[(0,[z1,z2,z3,z4,z5,z1134]),(0,[z1,z1135,z2,z3,z4,z8]),(0,[z36,z1,z2,z3,z5,z543]),(0,[z1,z625,z2,z356,z5,z8]),(0,[z1,z2,z191,z4,z23,z8]),(0,[z1,z2,z318,z93,z5,z8]),(0,[z1,z2,z3,z4,z1136,z8])],[(0,[z9,z2,z4,z485,z5,z8]),(0,[z1,z2,z1137,z4,z5,z8])],[(0,[z1,z2,z3,z4,z1138,z8]),(0,[z503,z2,z3,z460,z5,z8]),(0,[z1,z2,z3,z4,z1139,z8])],[(0,[z1,z2,z84,z11,z5,z8]),(0,[z121,z1,z2,z318,z4,z8]),(0,[z1,z2,z10,z243,z5,z8]),(0,[z1,z2,z580,z63,z5,z8]),(0,[z1,z2,z3,z4,z5,z992])],[(0,[z1,z2,z3,z4,z8,z1140]),(0,[z79,z2,z3,z11,z5,z59]),(0,[z1,z2,z3,z162,z101,z8]),(0,[z1,z2,z3,z4,z1141,z8]),(0,[z1,z62,z2,z3,z4,z8])],[(0,[z1,z2,z3,z125,z5,z229]),(0,[z1,z2,z26,z4,z268,z8]),(0,[z1,z2,z32,z3,z702,z8]),(0,[z36,z1,z2,z479,z3,z8])],[(0,[z9,z2,z87,z4,z23,z8]),(0,[z1,z811,z2,z26,z4,z8]),(0,[z1,z2,z3,z4,z1142,z8])],[(0,[z1,z2,z3,z1143,z5,z8]),(0,[z25,z1,z2,z4,z5,z119])],[(0,[z1,z2,z708,z3,z5,z8]),(0,[z1,z20,z2,z4,z449,z8])],[(0,[z1,z2,z1144,z4,z5,z8])],[(0,[z1,z2,z3,z4,z1145,z8]),(0,[z1,z2,z262,z4,z13,z8]),(0,[z503,z2,z3,z4,z13,z8]),(0,[z25,z1,z2,z4,z13,z120]),(0,[z1,z20,z2,z4,z453,z8])],[(0,[z77,z1,z2,z3,z5,z8]),(1,[z1,z63,z11,z23,z8])],[(0,[z1,z1146,z3,z4,z5,z8]),(0,[z1,z108,z26,z300,z5,z8])],[(0,[z1,z2,z4,z5,z8,z1147]),(0,[z1,z118,z63,z11,z5,z8])],[(0,[z1,z2,z3,z1148,z5,z8]),(0,[z1,z3,z166,z11,z5,z8]),(0,[z430,z2,z26,z4,z5,z8]),(0,[z1,z2,z447,z4,z23,z8]),(0,[z1,z2,z173,z395,z5,z8]),(0,[z1,z2,z3,z261,z57,z8]),(0,[z1,z2,z3,z49,z5,z8])],[(0,[z1,z2,z3,z4,z5,z1149]),(0,[z1,z2,z233,z26,z5,z8]),(0,[z1,z2,z442,z3,z93,z8]),(0,[z1,z2,z63,z1150,z5,z8]),(0,[z1,z2,z26,z4,z8,z342]),(0,[z1,z2,z3,z4,z1151,z8])]],
   [[(0,[z1,z2,z26,z4,z13,z8]),(0,[z1,z63,z4,z5,z8,z51]),(0,[z503,z2,z3,z11,z5,z8]),(0,[z1,z2,z1152,z4,z5,z8])],[(0,[z1,z2,z3,z4,z1153,z8]),(0,[z1,z2,z3,z11,z539,z8]),(0,[z1,z2,z143,z3,z33,z8]),(0,[z430,z2,z3,z4,z23,z8]),(0,[z1,z2,z4,z860,z13,z8])],[(0,[z1,z2,z198,z47,z5,z8])],[(0,[z1,z2,z3,z4,z1154,z8]),(0,[z1,z2,z3,z98,z5,z8]),(0,[z1,z108,z3,z11,z23,z8]),(0,[z1,z2,z3,z4,z1155,z8]),(0,[z1,z2,z3,z123,z23,z43]),(0,[z430,z2,z433,z4,z5,z8])],[(0,[z1,z2,z442,z17,z4,z8]),(0,[z1,z2,z4,z5,z1156,z8]),(0,[z1,z450,z63,z4,z5,z8])],[(0,[z79,z77,z2,z3,z5,z59]),(0,[z1,z3,z4,z8,z351,z357]),(0,[z1,z63,z4,z5,z65,z8]),(0,[z1,z2,z63,z4,z180,z8]),(0,[z1,z2,z433,z4,z13,z8]),(0,[z1,z2,z3,z5,z8,z392]),(0,[z1,z2,z3,z4,z71,z97]),(0,[z1,z2,z3,z1157,z5,z8])],[(0,[z1,z20,z2,z3,z322,z8])],[(0,[z1,z3,z93,z5,z8,z357]),(0,[z1,z727,z63,z4,z5,z8])],[(0,[z1,z2,z3,z106,z5,z8]),(0,[z1,z2,z107,z4,z5,z8]),(0,[z1,z2,z1158,z4,z5,z8]),(0,[z1,z2,z167,z4,z102,z8]),(0,[z1,z2,z3,z4,z560,z8]),(0,[z1,z2,z173,z401,z5,z8])],[(0,[z39,z22,z3,z93,z5,z8]),(0,[z1,z2,z1159,z4,z5,z8]),(0,[z1,z26,z63,z4,z13,z8]),(0,[z1,z2,z3,z162,z322,z8])],[(0,[z1,z1160,z2,z3,z4,z8]),(0,[z1,z668,z26,z4,z5,z8]),(0,[z1,z89,z3,z11,z13,z8]),(0,[z1,z2,z93,z5,z8,z169]),(0,[z25,z1,z2,z5,z222,z120])],[(0,[z41,z1,z2,z5,z8,z216]),(0,[z1,z2,z3,z11,z985,z8]),(0,[z1,z96,z3,z93,z179,z8]),(0,[z1,z2,z812,z4,z5,z8]),(0,[z12,z2,z3,z4,z565,z8]),(0,[z1,z2,z3,z162,z425,z8]),(0,[z1,z2,z3,z4,z1161,z8])],[(0,[z1,z2,z3,z4,z1162,z5]),(0,[z1,z2,z1163,z4,z5,z8]),(0,[z1,z2,z1164,z4,z5,z8]),(0,[z1165,z1,z2,z3,z4,z8]),(0,[z1,z2,z3,z1166,z5,z8]),(0,[z1,z2,z1167,z4,z5,z8]),(0,[z1,z2,z3,z4,z8,z113])],[(0,[z510,z2,z3,z4,z5,z59]),(0,[z1,z691,z26,z4,z5,z8]),(0,[z1,z2,z56,z93,z5,z8]),(0,[z1,z2,z3,z1168,z5,z8])],[(0,[z1,z165,z2,z3,z93,z8]),(0,[z1,z2,z3,z4,z1169,z8]),(0,[z1,z2,z3,z1170,z5,z8]),(0,[z1,z2,z63,z1171,z4,z5]),(0,[z1,z2,z3,z4,z97,z66])],[(0,[z38,z193,z3,z4,z496,z8]),(0,[z1,z2,z439,z295,z3,z8]),(0,[z157,z2,z26,z278,z5,z8]),(0,[z1,z2,z205,z4,z5,z8]),(0,[z1,z254,z3,z93,z5,z8]),(0,[z1,z2,z3,z13,z8,z392]),(0,[z613,z1,z2,z10,z5,z8])]],
   [[(0,[z1,z2,z3,z106,z138,z8]),(0,[z2,z3,z880,z4,z5,z8]),(0,[z1,z2,z4,z8,z316,z351]),(0,[z1,z2,z139,z7,z5,z8]),(0,[z1,z140,z3,z11,z394,z8])],[(0,[z100,z1,z165,z2,z4,z8]),(0,[z1172,z1,z2,z4,z5,z8]),(0,[z1,z2,z3,z93,z8,z351]),(0,[z1,z2,z3,z994,z5,z8]),(0,[z1,z2,z191,z11,z5,z8]),(0,[z1,z90,z3,z4,z13,z8]),(0,[z1,z2,z68,z112,z5,z8])],[(0,[z1,z2,z63,z5,z8,z216]),(0,[z1,z2,z26,z396,z5,z8]),(0,[z1,z2,z3,z4,z394,z8]),(0,[z1,z2,z3,z5,z8,z1173]),(0,[z1,z2,z3,z4,z8,z1174]),(0,[z1,z2,z49,z522,z5,z8]),(0,[z1,z2,z3,z4,z5,z1175]),(0,[z1,z2,z493,z5,z43,z8])],[(0,[z1,z2,z3,z1176,z5,z8]),(0,[z1,z2,z442,z26,z4,z8]),(0,[z79,z2,z26,z4,z5,z59]),(0,[z1,z2,z3,z5,z8,z1177]),(0,[z1,z2,z167,z4,z50,z8])],[(0,[z1,z2,z1178,z4,z5,z8]),(0,[z1,z2,z4,z423,z5,z8]),(0,[z1,z3,z4,z5,z8,z1179]),(0,[z1,z2,z1180,z4,z5,z8]),(0,[z69,z1,z3,z4,z8,z357])],[(0,[z1,z2,z84,z4,z23,z8]),(0,[z1,z2,z1181,z4,z5,z8]),(0,[z1,z2,z1182,z4,z5,z8])],[(0,[z1,z2,z3,z5,z1183,z8]),(0,[z30,z1,z2,z34,z5,z8]),(0,[z1,z29,z26,z4,z5,z6]),(0,[z1,z2,z3,z4,z132,z8]),(0,[z1,z89,z3,z396,z13,z8]),(0,[z1,z2,z85,z4,z5,z130])],[(0,[z9,z2,z87,z11,z5,z8]),(0,[z1184,z1,z2,z3,z5,z8]),(0,[z24,z2,z356,z3,z122,z8]),(0,[z121,z2,z3,z333,z4,z8]),(0,[z189,z430,z3,z4,z5,z8]),(0,[z1,z2,z3,z415,z23,z8]),(0,[z1,z2,z1185,z4,z5,z8]),(0,[z1,z2,z479,z26,z4,z8]),(0,[z0,z1,z3,z4,z23,z54])],[(0,[z1,z3,z1186,z4,z5,z8]),(0,[z1,z2,z17,z93,z5,z8]),(0,[z1,z2,z3,z4,z1187,z8]),(0,[z24,z1,z2,z318,z4,z8]),(0,[z1,z2,z1188,z3,z5,z8]),(0,[z1,z3,z11,z5,z273,z8])],[(0,[z1,z2,z3,z4,z1189,z8]),(0,[z1,z2,z3,z4,z1190,z8]),(0,[z79,z3,z4,z5,z357,z59]),(0,[z2,z3,z4,z5,z8,z841]),(0,[z1,z2,z26,z5,z943,z8]),(0,[z1,z29,z3,z4,z23,z6]),(0,[z1,z2,z10,z7,z23,z8]),(0,[z1,z2,z4,z23,z8,z53]),(0,[z36,z1,z2,z5,z169,z124])],[(0,[z1191,z1,z2,z3,z4,z5]),(0,[z121,z1,z2,z356,z3,z8]),(0,[z1,z2,z3,z300,z459,z8]),(0,[z1,z2,z3,z374,z101,z8]),(0,[z1,z2,z3,z1192,z5,z8])],[(0,[z1,z2,z3,z4,z142,z8]),(0,[z1,z2,z3,z1193,z5,z8]),(0,[z1,z2,z1194,z3,z5,z8]),(0,[z1,z2,z1195,z4,z5,z8]),(0,[z1,z2,z557,z4,z50,z8]),(1,[z1,z2,z3,z5,z992])],[(0,[z1,z2,z3,z93,z5,z215]),(0,[z1,z118,z727,z4,z5,z8]),(0,[z1,z2,z258,z3,z23,z8]),(0,[z430,z2,z3,z4,z13,z8]),(0,[z1,z2,z3,z4,z1196,z8]),(0,[z1,z2,z3,z1197,z5,z8]),(0,[z1,z2,z1198,z4,z5,z8])],[(0,[z39,z3,z4,z5,z8,z355]),(0,[z1,z1199,z2,z4,z5,z8])],[(0,[z2,z3,z4,z5,z841,z59]),(0,[z1,z2,z1200,z4,z5,z8]),(0,[z1,z2,z3,z11,z459,z8]),(0,[z1,z2,z554,z7,z5,z8]),(0,[z1,z2,z1201,z4,z5,z8])],[(0,[z503,z2,z26,z4,z5,z8]),(0,[z1,z2,z447,z11,z5,z8]),(0,[z1,z3,z93,z567,z5,z8])]],
   [[(0,[z1,z2,z3,z4,z5,z1202]),(0,[z1,z1203,z2,z4,z5,z8]),(0,[z1,z2,z3,z4,z1204,z8]),(0,[z1,z2,z26,z4,z539,z8]),(0,[z1,z626,z3,z93,z5,z8])],[(0,[z1,z2,z3,z4,z854,z8]),(0,[z1,z2,z304,z93,z5,z8]),(0,[z1,z20,z2,z4,z502,z8])],[(0,[z1,z2,z3,z4,z1205,z8]),(0,[z1,z2,z3,z40,z4,z8]),(0,[z1,z2,z3,z4,z1206,z8]),(0,[z1,z2,z11,z423,z5,z8]),(0,[z1,z108,z26,z4,z23,z8]),(0,[z430,z2,z3,z11,z5,z8]),(0,[z1,z2,z4,z539,z130,z8]),(0,[z465,z1,z2,z32,z3,z8])],[(0,[z1,z2,z3,z4,z1207,z8]),(0,[z1,z2,z3,z4,z1208,z8]),(0,[z1,z2,z3,z4,z1031,z8]),(0,[z1,z2,z1209,z93,z5,z8]),(0,[z1,z3,z4,z13,z23,z8]),(0,[z1,z2,z3,z4,z5,z769])],[(0,[z1,z2,z3,z1210,z5,z8]),(0,[z1,z2,z3,z11,z1034,z8]),(0,[z1,z2,z909,z11,z5,z8]),(0,[z1,z2,z1211,z3,z5,z8]),(0,[z1,z2,z3,z302,z132,z8])],[(0,[z1,z2,z3,z239,z375,z8]),(0,[z1212,z1,z2,z3,z4,z8]),(0,[z1,z2,z63,z4,z179,z8]),(0,[z1,z2,z1213,z4,z5,z8])],[(0,[z1,z2,z93,z5,z8,z316]),(0,[z25,z1,z2,z93,z5,z120]),(1,[z1,z2,z4,z745,z8]),(0,[z1,z2,z1214,z4,z5,z8]),(0,[z1,z2,z4,z5,z8,z1215])],[(0,[z1,z2,z3,z93,z375,z8]),(0,[z1,z2,z26,z5,z8,z222]),(0,[z1,z684,z3,z93,z5,z8]),(0,[z1,z2,z3,z4,z8,z1216])],[(0,[z1,z687,z3,z4,z13,z8])],[(0,[z1,z2,z3,z1217,z5,z8]),(0,[z1,z2,z1218,z3,z5,z8]),(0,[z1,z2,z4,z5,z8,z1219]),(0,[z1,z2,z167,z331,z4,z8]),(0,[z1,z89,z26,z4,z13,z8]),(0,[z1,z2,z3,z1220,z5,z8]),(0,[z1,z2,z3,z425,z33,z8])],[(0,[z159,z2,z3,z93,z5,z327]),(0,[z1,z2,z1221,z4,z5,z8]),(0,[z1,z2,z1222,z4,z5,z8]),(0,[z1,z3,z63,z11,z23,z8]),(0,[z1,z2,z3,z4,z1223,z8]),(0,[z0,z1,z3,z460,z5,z54]),(0,[z1,z2,z4,z50,z8,z206])],[(0,[z1,z2,z439,z3,z23,z8]),(0,[z1,z2,z3,z11,z186,z8]),(0,[z1,z691,z3,z4,z13,z8]),(0,[z1,z2,z3,z425,z43,z8])],[(0,[z1,z2,z1224,z3,z5,z8])],[(0,[z1,z2,z3,z239,z23,z8]),(0,[z157,z2,z3,z278,z13,z8]),(0,[z1,z2,z3,z23,z8,z216])],[(0,[z1,z2,z1225,z3,z4,z8]),(0,[z1,z2,z4,z23,z1226,z8]),(0,[z516,z1,z2,z3,z4,z478]),(0,[z1,z2,z199,z50,z5,z8])],[(0,[z156,z2,z3,z4,z5,z59]),(0,[z1,z2,z1227,z4,z5,z8]),(0,[z1,z2,z3,z93,z23,z8])]],
   [[(0,[z1,z2,z84,z4,z13,z8]),(0,[z1,z2,z34,z4,z5,z8]),(0,[z1,z2,z439,z63,z5,z8]),(0,[z1,z1228,z3,z4,z5,z8]),(0,[z1,z20,z2,z4,z745,z8])],[(0,[z41,z1,z2,z4,z5,z8]),(0,[z1,z2,z1229,z4,z5,z8]),(0,[z1,z3,z11,z13,z23,z8]),(0,[z1,z691,z3,z11,z5,z8]),(0,[z1,z2,z143,z3,z52,z8]),(0,[z1,z2,z580,z3,z23,z8])],[(0,[z1,z2,z3,z47,z5,z8]),(0,[z1230,z1,z2,z4,z5,z8]),(0,[z1,z2,z3,z415,z13,z8]),(0,[z1,z108,z26,z4,z268,z8])],[(0,[z1,z4,z5,z8,z967,z357]),(0,[z1,z127,z63,z4,z23,z8]),(0,[z1,z2,z289,z73,z5,z8]),(0,[z1,z2,z10,z231,z5,z8])],[(0,[z1,z2,z3,z4,z1231,z8]),(0,[z1,z2,z1232,z4,z5,z8]),(0,[z1,z2,z3,z1233,z5,z8]),(0,[z1,z29,z3,z4,z13,z6]),(0,[z1,z2,z10,z7,z13,z8])],[(0,[z1,z2,z4,z5,z1062,z8]),(0,[z1,z2,z3,z4,z1234,z8]),(0,[z287,z2,z255,z4,z5,z8]),(0,[z1,z2,z3,z93,z734,z8]),(0,[z1,z2,z205,z412,z5,z8]),(0,[z1235,z1,z2,z3,z4,z8]),(0,[z36,z1,z2,z56,z5,z8]),(0,[z1,z2,z1236,z4,z5,z8])],[(0,[z1,z140,z63,z11,z5,z8]),(0,[z1,z2,z3,z4,z1237,z8]),(0,[z1,z2,z4,z5,z130,z1175])],[(0,[z189,z69,z1,z3,z4,z8]),(0,[z2,z3,z4,z5,z327,z841]),(0,[z1,z2,z1238,z4,z5,z8]),(0,[z1,z2,z258,z3,z13,z8]),(0,[z1,z2,z32,z3,z33,z8])],[(0,[z1,z2,z63,z4,z5,z8]),(0,[z1,z2,z83,z106,z5,z8]),(0,[z0,z1,z3,z11,z5,z54]),(0,[z1,z2,z3,z4,z1239,z8])],[(0,[z1,z2,z1240,z3,z5,z8]),(0,[z1,z2,z1241,z4,z5,z8]),(0,[z241,z2,z3,z4,z99,z8]),(0,[z1,z2,z479,z3,z43,z8])],[(0,[z1,z118,z63,z4,z13,z8]),(0,[z1,z29,z3,z11,z5,z6]),(0,[z1,z2,z1242,z4,z5,z8]),(0,[z1,z2,z3,z1243,z5,z8])],[(0,[z121,z2,z63,z4,z99,z8]),(0,[z1,z2,z4,z5,z72,z8])],[(0,[z1,z2,z63,z126,z5,z8]),(0,[z1,z2,z3,z344,z5,z218]),(1,[z1,z3,z4,z5,z716])],[(0,[z1,z2,z1244,z4,z5,z8]),(0,[z1,z2,z1245,z4,z5,z8]),(0,[z44,z1,z2,z3,z4,z614]),(0,[z1,z2,z26,z4,z459,z8]),(0,[z1,z108,z26,z4,z13,z8])],[(0,[z157,z2,z3,z40,z278,z8]),(0,[z1,z2,z1246,z4,z5,z8]),(0,[z1,z1247,z2,z4,z5,z8]),(0,[z1,z2,z493,z93,z5,z8]),(0,[z1,z2,z3,z5,z8,z1115])],[(0,[z1,z2,z3,z4,z1248,z8]),(0,[z24,z1,z2,z356,z3,z8]),(0,[z1,z2,z68,z170,z425,z8])]],
   [[(0,[z1,z2,z63,z4,z138,z8]),(0,[z25,z1,z2,z4,z5,z244]),(0,[z1,z2,z35,z395,z5,z8]),(0,[z1,z462,z3,z4,z13,z8]),(0,[z1,z82,z2,z4,z5,z8]),(0,[z25,z1,z2,z49,z5,z8])],[(0,[z1,z2,z3,z4,z1249,z8]),(0,[z1,z2,z3,z1250,z5,z8]),(0,[z1,z2,z3,z880,z5,z8]),(0,[z1,z2,z3,z86,z5,z8]),(0,[z1,z971,z2,z4,z13,z8]),(0,[z1,z2,z10,z199,z5,z8]),(0,[z1,z2,z68,z4,z539,z8])],[(0,[z100,z2,z648,z4,z5,z8]),(0,[z1,z2,z3,z93,z196,z8]),(0,[z1,z2,z1025,z3,z23,z8])],[(0,[z1,z2,z3,z1251,z4,z8]),(0,[z157,z1,z2,z34,z5,z8]),(0,[z1,z2,z63,z4,z163,z8]),(0,[z1,z108,z26,z11,z5,z8]),(0,[z1,z2,z26,z4,z1034,z8]),(0,[z1,z2,z26,z123,z5,z43]),(0,[z1,z2,z197,z3,z33,z8]),(0,[z1,z458,z3,z4,z23,z8]),(0,[z1,z2,z365,z103,z5,z8])],[(0,[z1,z2,z83,z125,z5,z8]),(0,[z1,z2,z3,z4,z496,z215]),(0,[z1,z63,z4,z5,z8,z187]),(0,[z44,z1,z2,z3,z11,z45]),(0,[z1,z2,z1252,z3,z4,z8]),(0,[z1,z1253,z2,z3,z5,z8])],[(0,[z69,z1,z2,z26,z4,z8]),(0,[z1,z3,z4,z23,z8,z357]),(0,[z1,z2,z1040,z3,z11,z8]),(0,[z1,z2,z4,z5,z1254,z8]),(0,[z1,z2,z3,z199,z23,z8]),(0,[z1,z2,z4,z13,z72,z8]),(0,[z1,z2,z4,z5,z8,z1255])],[(0,[z1,z2,z63,z302,z5,z8]),(0,[z1,z2,z479,z3,z93,z8]),(0,[z1,z2,z173,z4,z23,z8]),(0,[z1,z2,z258,z3,z21,z8]),(0,[z1,z2,z162,z4,z72,z8]),(0,[z1256,z1,z2,z4,z5,z8])],[(0,[z1,z2,z1257,z3,z5,z8]),(0,[z314,z1,z2,z32,z3,z8]),(0,[z1,z2,z1258,z4,z5,z8]),(0,[z1,z2,z3,z4,z1259,z8]),(0,[z1,z2,z258,z26,z5,z8])],[(0,[z38,z193,z63,z4,z5,z8]),(0,[z1,z946,z2,z26,z4,z8]),(0,[z1,z2,z3,z103,z5,z8]),(0,[z1,z2,z4,z23,z8,z169])],[(0,[z1,z2,z3,z4,z1260,z8]),(0,[z1,z2,z11,z5,z72,z8]),(0,[z1,z2,z32,z3,z180,z8])],[(0,[z1,z2,z3,z1261,z5,z8]),(0,[z39,z22,z3,z239,z5,z8]),(0,[z1,z2,z26,z4,z186,z8]),(0,[z1,z2,z35,z401,z5,z8])],[(0,[z1,z2,z3,z1262,z5,z8]),(0,[z1,z2,z3,z311,z5,z671])],[(0,[z1,z2,z3,z1263,z5,z8]),(0,[z1,z2,z580,z3,z13,z8])],[(0,[z1,z2,z3,z4,z1264,z8]),(0,[z427,z1,z2,z4,z5,z338]),(0,[z1,z2,z3,z4,z19,z8])],[(0,[z1,z118,z63,z415,z5,z8]),(0,[z1,z2,z191,z4,z13,z8]),(0,[z36,z1,z2,z493,z5,z124]),(0,[z1,z2,z1265,z4,z5,z8])],[(0,[z1,z2,z3,z1266,z5,z8]),(0,[z1,z2,z3,z4,z1267,z8]),(0,[z1,z2,z3,z1268,z5,z8]),(0,[z1,z2,z3,z1269,z5,z8]),(0,[z1,z2,z4,z13,z1254,z8]),(0,[z1,z2,z4,z13,z8,z1255]),(0,[z1,z2,z843,z4,z5,z8]),(0,[z1,z20,z2,z68,z33,z8]),(0,[z1,z2,z3,z4,z1270,z8])]],
   [[(0,[z1,z2,z3,z4,z5,z229]),(0,[z1,z2,z63,z152,z5,z8]),(0,[z1,z2,z3,z1085,z5,z8])],[(0,[z1,z62,z2,z63,z4,z8]),(0,[z1,z1271,z2,z4,z5,z8]),(0,[z1,z2,z10,z3,z180,z8]),(0,[z1,z2,z1272,z4,z5,z8])],[(0,[z30,z2,z3,z5,z8,z81]),(0,[z1,z2,z522,z4,z23,z8]),(0,[z1,z2,z720,z3,z5,z8])],[(0,[z1,z2,z63,z5,z322,z8]),(0,[z1,z2,z3,z1273,z5,z8]),(0,[z1,z2,z11,z5,z1254,z8]),(0,[z1,z2,z1274,z3,z5,z8])],[(0,[z1,z2,z3,z4,z1275,z8]),(0,[z1,z2,z3,z4,z1276,z8]),(0,[z9,z2,z87,z4,z13,z8]),(0,[z1,z96,z3,z1085,z5,z8]),(0,[z1,z2,z365,z4,z132,z8]),(0,[z25,z1,z2,z4,z5,z1175]),(0,[z1,z2,z3,z4,z97,z769])],[(0,[z1,z2,z3,z4,z5,z1277]),(0,[z1,z625,z2,z4,z23,z8])],[(0,[z1,z2,z1278,z4,z5,z8]),(0,[z41,z77,z1,z2,z5,z8]),(0,[z1,z2,z32,z4,z72,z8])],[(0,[z1,z2,z3,z125,z5,z8]),(0,[z1,z2,z26,z415,z5,z8]),(0,[z0,z1,z26,z4,z5,z54]),(0,[z1,z2,z3,z729,z5,z8])],[(0,[z1,z2,z3,z4,z138,z229]),(0,[z1,z2,z1279,z3,z4,z8]),(0,[z1,z2,z3,z1280,z5,z8]),(0,[z1,z2,z4,z5,z1281,z8])],[(0,[z1,z2,z3,z1282,z5,z8]),(0,[z69,z1,z2,z3,z11,z8]),(0,[z1,z2,z26,z4,z636,z8]),(0,[z1,z2,z1283,z4,z5,z8]),(0,[z1,z2,z3,z5,z1284,z8]),(0,[z1,z2,z3,z162,z872,z8]),(0,[z1,z2,z3,z5,z992,z124])],[(0,[z1,z2,z3,z4,z135,z8]),(0,[z1,z2,z3,z4,z8,z1285])],[(0,[z38,z193,z3,z106,z5,z8]),(0,[z1,z2,z1286,z4,z5,z8]),(0,[z1,z2,z3,z162,z57,z8])],[(0,[z69,z77,z1,z2,z3,z8]),(0,[z1,z2,z1120,z11,z5,z8]),(0,[z1,z2,z447,z4,z13,z8]),(0,[z443,z2,z3,z551,z5,z8]),(0,[z0,z1,z433,z4,z5,z54]),(0,[z1,z2,z4,z5,z8,z1287])],[(0,[z1,z2,z1288,z4,z5,z8]),(0,[z79,z2,z3,z93,z5,z59]),(0,[z1,z2,z63,z5,z1289,z8]),(0,[z1,z2,z253,z4,z50,z8]),(0,[z1,z2,z220,z103,z5,z8]),(0,[z1,z2,z3,z5,z8,z1290])],[(0,[z1,z2,z1291,z4,z5,z8]),(0,[z1,z2,z3,z126,z135,z8]),(0,[z1,z2,z63,z412,z5,z8]),(0,[z1,z2,z26,z11,z23,z8]),(0,[z1292,z2,z3,z4,z5,z8]),(0,[z1,z2,z433,z4,z636,z8])],[(0,[z1,z2,z3,z125,z138,z8]),(0,[z1,z2,z3,z1293,z4,z8]),(0,[z44,z1,z2,z3,z93,z45])]],
   [[(0,[z1,z26,z4,z13,z23,z8]),(0,[z1,z2,z845,z4,z5,z8]),(0,[z1,z3,z4,z13,z457,z8])],[(0,[z1,z385,z63,z4,z5,z8]),(0,[z1,z2,z173,z4,z13,z8]),(0,[z1,z2,z3,z123,z13,z43]),(0,[z0,z503,z3,z4,z5,z54]),(0,[z1,z2,z3,z4,z1294,z8]),(0,[z36,z1,z2,z3,z113,z124]),(0,[z1,z2,z3,z4,z1295,z8])],[(0,[z1,z140,z260,z11,z5,z8])],[(0,[z1,z274,z3,z4,z23,z8]),(0,[z1,z2,z3,z4,z1296,z8]),(0,[z1,z2,z303,z4,z399,z8]),(0,[z1,z2,z1083,z4,z23,z8]),(0,[z1,z1297,z2,z3,z5,z8])],[(0,[z39,z22,z3,z47,z5,z8]),(0,[z1,z2,z3,z4,z8,z1298]),(0,[z1,z2,z260,z4,z5,z8])],[(0,[z1,z2,z1299,z4,z5,z8])],[(0,[z1,z2,z1300,z4,z5,z8]),(0,[z1,z3,z4,z1085,z5,z8]),(0,[z1,z2,z56,z199,z5,z8])],[(0,[z38,z193,z3,z125,z5,z8]),(0,[z1,z2,z3,z1301,z5,z8]),(0,[z1,z1160,z2,z63,z4,z8]),(0,[z1,z1302,z2,z3,z4,z8]),(0,[z1,z2,z173,z11,z5,z8]),(0,[z1,z2,z32,z3,z52,z8]),(0,[z1,z2,z205,z4,z23,z8]),(0,[z1,z2,z3,z4,z872,z8])],[(0,[z1,z2,z1303,z4,z5,z8])],[(0,[z1,z2,z3,z846,z4,z8]),(0,[z1,z2,z3,z1304,z5,z8]),(0,[z1,z3,z4,z5,z8,z1305]),(0,[z1306,z2,z3,z4,z5,z8]),(0,[z1,z2,z262,z93,z5,z8]),(0,[z503,z2,z3,z93,z5,z8]),(0,[z1,z3,z285,z4,z23,z8]),(0,[z1,z2,z4,z23,z8,z1307]),(0,[z1,z2,z3,z5,z8,z1308]),(0,[z1,z1309,z2,z3,z5,z8])],[(0,[z1,z2,z4,z5,z1310,z8]),(0,[z1,z2,z3,z93,z539,z8])],[(0,[z1,z2,z3,z4,z1311,z8]),(0,[z100,z2,z295,z116,z4,z8]),(0,[z1,z2,z1312,z3,z5,z8]),(0,[z41,z1,z2,z4,z8,z351]),(0,[z1,z2,z3,z93,z453,z8]),(0,[z1,z2,z167,z3,z322,z8])],[(0,[z1,z2,z4,z423,z23,z8]),(0,[z1,z2,z3,z1313,z5,z8]),(0,[z1,z2,z4,z5,z8,z1314])],[(0,[z1,z2,z26,z239,z5,z8]),(0,[z9,z2,z4,z5,z8,z692]),(0,[z1,z2,z63,z4,z1086,z8]),(0,[z1,z2,z522,z4,z13,z8])],[(0,[z1,z2,z3,z4,z1315,z8]),(0,[z1,z3,z4,z8,z1298,z357]),(0,[z1,z2,z348,z4,z5,z130]),(0,[z1,z2,z3,z717,z5,z8]),(0,[z1,z2,z26,z4,z425,z8]),(0,[z1,z2,z3,z23,z322,z8]),(0,[z1,z2,z220,z4,z132,z8])],[(0,[z1,z2,z3,z1316,z5,z8]),(0,[z1,z2,z26,z93,z5,z8]),(0,[z1,z3,z11,z472,z5,z8]),(0,[z1,z2,z937,z3,z93,z8]),(0,[z1,z2,z3,z1317,z5,z8]),(1,[z1,z3,z4,z900,z8]),(0,[z1,z2,z3,z460,z636,z8])]],
   [[(0,[z39,z2,z3,z4,z5,z229]),(0,[z1,z2,z3,z1318,z5,z8]),(0,[z1,z625,z2,z4,z13,z8]),(0,[z1,z2,z3,z4,z1319,z8]),(0,[z1320,z2,z3,z4,z5,z8]),(0,[z1,z2,z4,z5,z130,z434])],[(0,[z189,z41,z1,z4,z5,z8]),(0,[z1,z82,z2,z4,z97,z8])],[(0,[z1,z2,z63,z4,z8,z351])],[(0,[z1,z2,z3,z1321,z5,z8]),(0,[z1,z2,z1322,z3,z5,z8]),(0,[z189,z1,z63,z4,z5,z8]),(0,[z249,z2,z3,z4,z5,z327]),(0,[z1,z96,z26,z93,z5,z8]),(0,[z44,z1,z2,z26,z4,z45]),(0,[z1,z2,z3,z4,z1323,z8]),(0,[z1,z2,z522,z11,z5,z8]),(0,[z1,z89,z3,z93,z13,z8]),(0,[z1,z2,z3,z13,z8,z1308])],[(0,[z1,z2,z3,z4,z1324,z8]),(0,[z9,z1,z2,z4,z539,z8]),(0,[z69,z1,z2,z3,z93,z8]),(0,[z189,z1,z3,z4,z5,z54]),(0,[z1,z2,z433,z93,z5,z8]),(0,[z1,z2,z3,z5,z8,z1325]),(0,[z1,z2,z318,z162,z57,z8])],[(0,[z1,z2,z1188,z63,z5,z8]),(0,[z1,z2,z3,z1326,z5,z8]),(0,[z1,z2,z3,z5,z8,z1327]),(0,[z0,z1,z3,z4,z13,z54]),(0,[z430,z2,z3,z4,z636,z8])],[(0,[z1,z625,z2,z11,z5,z8]),(0,[z1,z96,z3,z93,z23,z8]),(0,[z1,z2,z915,z3,z4,z8]),(0,[z1,z533,z3,z4,z13,z8])],[(0,[z1,z2,z3,z1328,z5,z8]),(0,[z1,z2,z3,z57,z8,z532])],[(0,[z1,z2,z3,z11,z496,z8]),(0,[z77,z1,z2,z3,z8,z351]),(0,[z1,z26,z63,z93,z5,z8]),(0,[z1,z2,z3,z1329,z5,z8]),(0,[z1,z2,z4,z5,z8,z53])],[(0,[z1,z2,z3,z4,z1330,z8]),(0,[z1,z2,z3,z1150,z5,z8]),(0,[z1,z2,z26,z11,z13,z8]),(0,[z1,z2,z3,z4,z1331,z8]),(0,[z1,z2,z68,z5,z296,z8])],[(0,[z1332,z1,z2,z3,z5,z8]),(0,[z2,z834,z116,z4,z5,z8]),(0,[z1,z108,z26,z4,z459,z8]),(0,[z1,z2,z191,z93,z5,z8]),(0,[z1,z3,z4,z23,z8,z606])],[(0,[z1,z2,z3,z1333,z5,z8]),(0,[z24,z2,z26,z4,z122,z8]),(0,[z1,z2,z569,z4,z23,z8]),(0,[z1,z2,z3,z4,z8,z1334])],[(0,[z1,z2,z3,z4,z1335,z8])],[(0,[z1,z2,z63,z4,z5,z215]),(0,[z39,z22,z107,z4,z5,z8]),(0,[z1,z2,z1336,z4,z5,z8]),(0,[z1,z2,z3,z11,z636,z8]),(0,[z1,z2,z4,z5,z8,z1117]),(0,[z1,z584,z2,z3,z33,z8])],[(0,[z1,z2,z1337,z3,z4,z8]),(0,[z1,z633,z63,z4,z5,z8]),(0,[z1,z2,z3,z11,z71,z97]),(0,[z1,z29,z3,z4,z186,z6])],[(0,[z1089,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z180,z8])]],
   [[(0,[z1,z2,z83,z4,z5,z229]),(0,[z9,z2,z87,z93,z5,z8]),(0,[z9,z2,z600,z4,z5,z8]),(0,[z1,z90,z3,z93,z5,z8]),(0,[z1,z2,z3,z1338,z5,z8])],[(0,[z1,z2,z107,z11,z5,z8]),(0,[z1,z2,z3,z11,z560,z8])],[(0,[z1,z2,z198,z4,z5,z8]),(1,[z885,z3,z4,z5,z8]),(0,[z39,z3,z4,z5,z6,z59]),(0,[z1,z2,z3,z47,z375,z8]),(0,[z212,z2,z3,z4,z122,z8]),(0,[z1,z2,z3,z93,z268,z8]),(0,[z1,z2,z1339,z4,z5,z8]),(0,[z1,z2,z4,z13,z8,z53]),(0,[z1,z2,z32,z3,z273,z8]),(0,[z1,z2,z318,z4,z57,z8])],[(0,[z1,z2,z3,z4,z5,z1340]),(0,[z1,z2,z3,z4,z5,z1341]),(0,[z1,z283,z3,z4,z13,z8]),(0,[z1,z20,z2,z4,z531,z8]),(0,[z1342,z1,z2,z3,z4,z8])],[(0,[z1,z274,z3,z11,z5,z8]),(0,[z189,z1,z3,z4,z5,z6]),(0,[z189,z1,z3,z4,z1260,z8]),(0,[z1,z542,z3,z4,z23,z8]),(0,[z1,z2,z3,z1343,z5,z8])],[(0,[z39,z354,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z1344,z8]),(0,[z1,z2,z139,z243,z5,z8]),(0,[z1,z2,z26,z199,z5,z8]),(0,[z194,z1,z2,z3,z4,z14]),(0,[z1,z2,z4,z5,z1345,z8]),(0,[z1,z2,z1346,z4,z5,z8])],[(0,[z1,z2,z1347,z4,z5,z8]),(0,[z1,z1348,z2,z4,z5,z8]),(0,[z1,z2,z1349,z4,z5,z8]),(0,[z1,z2,z1218,z63,z5,z8]),(0,[z1,z2,z11,z5,z8,z53])],[(0,[z1,z2,z3,z93,z459,z8]),(0,[z1,z1097,z2,z4,z13,z8]),(0,[z1,z1350,z2,z3,z4,z8]),(0,[z1,z2,z68,z466,z5,z8])],[(0,[z1,z2,z3,z1171,z4,z5]),(0,[z240,z2,z116,z4,z5,z8]),(0,[z1,z2,z34,z4,z23,z8]),(0,[z1,z684,z63,z4,z5,z8]),(0,[z1,z2,z205,z11,z5,z8]),(0,[z1,z2,z3,z4,z8,z850]),(0,[z1,z2,z447,z93,z5,z8]),(0,[z1,z2,z35,z4,z23,z8])],[(0,[z1,z2,z439,z3,z13,z8]),(0,[z1,z1351,z3,z4,z5,z8]),(0,[z41,z1,z2,z4,z23,z8]),(0,[z1,z2,z3,z4,z1352,z8])],[(0,[z1,z2,z3,z47,z23,z8]),(0,[z1,z2,z1353,z3,z5,z8]),(0,[z1,z2,z3,z1354,z5,z8]),(0,[z44,z1,z2,z318,z4,z8])],[(0,[z189,z1,z3,z4,z5,z229]),(0,[z1,z2,z3,z239,z13,z8]),(0,[z1,z2,z1355,z4,z5,z8]),(0,[z159,z2,z63,z4,z5,z327]),(0,[z1,z2,z63,z395,z5,z8]),(0,[z1,z2,z3,z11,z394,z8]),(0,[z430,z2,z3,z93,z5,z8]),(0,[z1,z2,z3,z162,z301,z8]),(0,[z1,z267,z3,z4,z13,z8])],[(0,[z1,z2,z3,z5,z8,z216]),(0,[z1,z2,z3,z4,z777,z8]),(0,[z1,z2,z167,z11,z50,z8]),(0,[z1,z2,z3,z93,z8,z342])],[(0,[z1,z2,z3,z4,z1356,z8]),(0,[z1,z2,z4,z5,z1357,z8]),(0,[z1,z2,z3,z93,z13,z8]),(0,[z1,z2,z920,z4,z5,z8]),(0,[z1,z2,z4,z5,z1226,z8]),(0,[z1,z2,z1358,z3,z5,z8])],[(0,[z1,z270,z3,z4,z13,z8]),(0,[z1,z2,z3,z4,z1359,z8]),(0,[z1,z1360,z2,z4,z5,z8]),(0,[z1,z2,z569,z460,z5,z8]),(0,[z1,z2,z580,z3,z8,z342]),(0,[z1,z2,z1361,z4,z5,z8])],[(0,[z1,z2,z3,z1362,z4,z8]),(0,[z1,z2,z958,z26,z4,z8]),(1,[z1,z2,z3,z872,z8])]],
   [[(0,[z1,z2,z3,z106,z5,z215]),(0,[z39,z22,z3,z4,z142,z8]),(0,[z24,z2,z3,z4,z882,z8]),(0,[z1,z2,z63,z4,z23,z8]),(0,[z1,z63,z4,z11,z23,z8]),(0,[z1,z1363,z2,z3,z4,z8]),(0,[z1,z1364,z2,z4,z5,z8])],[(0,[z1,z2,z3,z1365,z5,z8]),(0,[z1,z96,z3,z93,z13,z8]),(0,[z1,z2,z927,z4,z5,z8]),(0,[z1,z2,z10,z5,z449,z8]),(0,[z1,z2,z3,z7,z425,z8]),(0,[z1,z2,z32,z3,z296,z8])],[(0,[z1,z2,z3,z11,z425,z8]),(0,[z1,z2,z3,z1366,z5,z8])],[],[(0,[z100,z2,z255,z4,z5,z8]),(0,[z1,z2,z32,z63,z33,z8]),(0,[z1,z2,z3,z93,z186,z8]),(0,[z1,z2,z205,z396,z5,z8]),(0,[z1,z2,z3,z1367,z5,z8]),(0,[z1,z2,z4,z5,z8,z1368])],[(0,[z1,z2,z3,z4,z1369,z8]),(0,[z1,z2,z63,z401,z5,z8]),(0,[z1,z2,z348,z4,z5,z223]),(0,[z1,z2,z3,z4,z1058,z8]),(0,[z1370,z2,z3,z4,z5,z8]),(0,[z1,z2,z202,z4,z50,z8]),(0,[z1,z2,z167,z4,z745,z8]),(0,[z1,z2,z3,z5,z8,z1371])],[(0,[z1,z2,z1372,z4,z5,z8]),(0,[z1,z2,z1373,z4,z5,z8]),(0,[z1,z2,z3,z4,z1374,z8]),(0,[z1,z2,z4,z5,z8,z1375]),(0,[z77,z1,z2,z3,z23,z8]),(0,[z1,z2,z3,z13,z8,z216]),(0,[z1,z2,z1240,z63,z5,z8]),(0,[z1,z2,z569,z4,z13,z8]),(0,[z503,z2,z3,z4,z636,z8])],[(0,[z1,z2,z26,z4,z496,z8]),(0,[z1,z2,z3,z4,z8,z1376])],[(0,[z1377,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z5,z8,z1378]),(0,[z1,z2,z1379,z4,z5,z8]),(0,[z1,z2,z3,z1380,z5,z8]),(0,[z1,z2,z350,z7,z5,z8]),(0,[z1,z82,z2,z4,z23,z8])],[(0,[z1,z2,z439,z26,z5,z8]),(0,[z1,z2,z1381,z4,z5,z8]),(0,[z1,z2,z3,z86,z23,z8]),(0,[z1,z2,z3,z49,z23,z8])],[(0,[z1,z2,z3,z1382,z5,z8]),(0,[z1383,z1,z2,z4,z5,z8])],[(0,[z1,z2,z1384,z4,z5,z8]),(0,[z1,z2,z107,z4,z375,z8]),(0,[z2,z3,z4,z882,z122,z8]),(0,[z77,z1,z2,z63,z5,z8]),(0,[z1,z2,z1071,z4,z5,z8]),(0,[z1,z2,z1385,z3,z4,z8])],[(0,[z1,z2,z3,z125,z5,z215]),(0,[z1,z2,z3,z4,z1386,z8]),(0,[z1,z2,z569,z11,z5,z8]),(0,[z44,z1,z2,z3,z4,z14])],[(0,[z1,z2,z26,z5,z8,z392]),(0,[z1,z2,z26,z4,z71,z97]),(0,[z1,z3,z4,z13,z517,z8]),(0,[z1,z2,z4,z50,z453,z8]),(0,[z1,z2,z1387,z4,z5,z8])],[(0,[z1,z2,z3,z4,z1388,z8]),(0,[z1,z2,z3,z98,z23,z8]),(0,[z1,z2,z1389,z4,z5,z8])],[(0,[z1,z2,z83,z4,z5,z8]),(0,[z1,z2,z84,z93,z5,z8]),(0,[z1,z2,z3,z1390,z5,z8]),(0,[z24,z2,z3,z11,z122,z8]),(0,[z1,z380,z3,z4,z23,z8]),(0,[z1,z2,z3,z1391,z5,z8]),(0,[z1,z2,z580,z26,z5,z8]),(0,[z1,z2,z3,z4,z179,z8]),(0,[z1,z2,z10,z472,z5,z8]),(0,[z1,z2,z10,z5,z473,z8]),(0,[z1,z2,z3,z1392,z5,z8])]],
   [[(0,[z1,z2,z26,z4,z560,z8]),(0,[z1,z2,z752,z4,z5,z8]),(0,[z1,z2,z1393,z3,z5,z8]),(0,[z1,z2,z3,z103,z23,z8]),(0,[z1394,z2,z3,z4,z5,z8]),(0,[z585,z1,z20,z2,z4,z8])],[(0,[z1,z2,z3,z4,z8,z1395]),(0,[z77,z1,z3,z5,z8,z357]),(0,[z1,z2,z167,z4,z539,z8]),(0,[z1,z20,z2,z199,z5,z8])],[(0,[z1,z2,z141,z3,z5,z8])],[(0,[z1,z2,z3,z106,z23,z8]),(0,[z1,z2,z1396,z4,z5,z8]),(0,[z38,z193,z3,z4,z5,z229]),(0,[z1,z2,z107,z4,z23,z8]),(0,[z1,z2,z63,z4,z196,z8]),(0,[z1,z2,z63,z460,z5,z8]),(0,[z1,z29,z3,z93,z5,z6]),(0,[z1,z2,z35,z4,z13,z8]),(0,[z1,z2,z3,z199,z13,z8]),(0,[z1,z2,z167,z4,z457,z8])],[(0,[z1,z3,z4,z5,z8,z357]),(0,[z134,z1,z20,z2,z4,z8]),(0,[z1,z2,z1397,z3,z5,z8]),(0,[z1,z2,z4,z5,z8,z1398]),(0,[z1,z2,z262,z4,z394,z8]),(0,[z1,z3,z93,z11,z5,z8]),(0,[z1,z20,z2,z11,z21,z8])],[(0,[z1,z384,z3,z93,z5,z8]),(0,[z1,z2,z3,z5,z8,z1399]),(0,[z1,z1400,z3,z4,z5,z8])],[(0,[z1,z279,z26,z4,z5,z8]),(0,[z1,z2,z17,z40,z4,z8]),(0,[z1,z2,z812,z4,z23,z8])],[(0,[z1,z2,z83,z4,z138,z8]),(0,[z1,z2,z1401,z3,z4,z8]),(0,[z1,z2,z3,z57,z583,z8]),(0,[z1,z2,z3,z1402,z5,z8]),(0,[z1,z2,z4,z23,z8,z316]),(0,[z1,z2,z4,z5,z8,z169]),(0,[z1,z62,z2,z580,z3,z8])],[(0,[z1,z2,z4,z5,z1403,z8])],[(0,[z1,z885,z3,z4,z5,z8]),(0,[z1,z2,z34,z11,z5,z8]),(0,[z1,z118,z63,z93,z5,z8]),(0,[z1,z2,z35,z11,z5,z8]),(0,[z292,z2,z3,z4,z345,z8]),(0,[z1,z1271,z2,z4,z23,z8]),(0,[z1,z2,z3,z4,z1404,z8]),(0,[z1,z2,z85,z4,z5,z1175]),(0,[z1,z2,z3,z5,z43,z992])],[(0,[z41,z1,z2,z11,z5,z8]),(0,[z2,z3,z4,z5,z8,z893]),(0,[z1,z2,z26,z4,z394,z8]),(0,[z1,z3,z4,z23,z8,z651])],[(0,[z121,z1,z2,z258,z3,z8]),(0,[z1,z2,z3,z1405,z5,z8]),(0,[z1,z2,z26,z5,z8,z1177]),(0,[z1,z174,z3,z11,z5,z8]),(0,[z1,z2,z3,z1273,z23,z8]),(0,[z1,z89,z205,z4,z13,z8]),(0,[z1,z2,z4,z5,z1175,z120])],[(0,[z1,z108,z26,z93,z5,z8]),(0,[z1,z2,z167,z4,z476,z8]),(0,[z1,z2,z436,z170,z5,z8]),(0,[z1,z2,z3,z4,z1406,z8]),(0,[z1,z2,z162,z522,z57,z8])],[(0,[z1,z2,z3,z4,z5,z1407]),(0,[z39,z22,z63,z4,z5,z8]),(0,[z1,z2,z1408,z4,z5,z8]),(0,[z1,z2,z365,z4,z5,z8]),(0,[z1,z2,z63,z300,z5,z8]),(0,[z1,z325,z63,z4,z5,z8]),(0,[z1,z127,z3,z4,z23,z8]),(0,[z1,z2,z1409,z4,z5,z8])],[(0,[z121,z2,z3,z4,z882,z8]),(0,[z1,z2,z3,z4,z8,z1410])],[(0,[z1,z2,z3,z125,z23,z8])]],
   [[(0,[z1,z2,z3,z4,z1411,z8]),(0,[z24,z2,z178,z3,z4,z8]),(0,[z1,z140,z3,z11,z5,z8]),(0,[z1,z2,z3,z4,z1412,z8])],[(0,[z77,z1,z2,z3,z13,z8]),(0,[z1,z2,z63,z11,z5,z8]),(0,[z1,z2,z289,z313,z5,z8]),(0,[z1191,z1,z2,z3,z11,z5]),(0,[z1,z2,z85,z4,z23,z130]),(0,[z1,z230,z2,z4,z21,z8]),(0,[z1,z2,z68,z5,z8,z370])],[(0,[z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z1413,z4,z5,z8]),(0,[z1,z2,z3,z4,z1414,z8]),(0,[z1,z682,z3,z11,z5,z8]),(0,[z1,z2,z3,z1415,z5,z8]),(0,[z1,z3,z1085,z11,z5,z8]),(0,[z1,z2,z3,z1416,z5,z8]),(0,[z1,z2,z1417,z4,z5,z8])],[(0,[z1,z2,z26,z4,z142,z8]),(0,[z1,z2,z3,z1418,z5,z8])],[(0,[z1419,z1,z2,z4,z5,z8]),(0,[z1,z2,z3,z4,z1420,z8]),(0,[z1,z2,z1421,z4,z5,z8]),(0,[z1,z2,z3,z49,z13,z8]),(0,[z1422,z1,z2,z3,z4,z8])],[(0,[z1,z2,z3,z4,z1423,z8]),(0,[z121,z2,z3,z4,z99,z8]),(0,[z503,z2,z569,z4,z5,z8]),(0,[z1,z2,z3,z5,z43,z245])],[(0,[z1,z2,z1424,z4,z5,z8]),(0,[z1,z621,z63,z4,z5,z8]),(0,[z121,z2,z667,z3,z4,z8]),(0,[z1,z2,z3,z126,z5,z8]),(0,[z1,z2,z1152,z4,z13,z8]),(0,[z1,z2,z916,z3,z5,z8]),(0,[z1,z2,z3,z1425,z5,z8]),(0,[z1,z2,z493,z4,z8,z113])],[(0,[z1,z2,z1426,z3,z4,z8]),(0,[z888,z1,z4,z5,z8,z357]),(0,[z1,z2,z3,z5,z8,z1427])],[(1,[z2,z834,z4,z5,z8]),(0,[z1,z2,z3,z4,z1428,z8]),(0,[z1,z2,z1429,z4,z5,z8]),(0,[z1,z2,z3,z460,z19,z8]),(0,[z36,z1,z2,z3,z5,z119]),(0,[z1,z2,z3,z4,z1430,z8])],[(0,[z1,z2,z3,z98,z13,z8]),(0,[z1,z82,z2,z11,z5,z8]),(0,[z1431,z1,z2,z3,z4,z8])],[(0,[z1,z2,z3,z4,z138,z8]),(0,[z1,z2,z990,z3,z4,z8]),(0,[z1,z2,z4,z5,z8,z1432]),(0,[z1,z2,z93,z5,z1000,z8]),(0,[z1,z2,z3,z285,z57,z8])],[(0,[z30,z1,z2,z442,z3,z8]),(0,[z1,z2,z4,z5,z8,z1433]),(0,[z1,z2,z365,z302,z5,z8])],[(0,[z224,z2,z3,z278,z5,z8]),(0,[z1,z2,z3,z4,z1434,z8]),(1,[z1,z2,z4,z5,z1175]),(0,[z1,z2,z5,z8,z392,z53])],[(0,[z1,z2,z1435,z4,z5,z8]),(0,[z1,z2,z295,z3,z4,z8]),(0,[z1,z2,z3,z4,z163,z8]),(0,[z1,z2,z63,z396,z5,z8]),(0,[z1,z2,z3,z1436,z5,z8]),(0,[z1,z3,z4,z5,z716,z54]),(0,[z1,z2,z1437,z3,z4,z8]),(0,[z44,z1,z82,z2,z4,z45])],[(0,[z1,z2,z3,z106,z13,z8]),(0,[z1,z2,z3,z4,z1438,z8]),(0,[z1,z2,z107,z4,z13,z8]),(0,[z79,z2,z63,z4,z5,z59]),(0,[z1,z2,z167,z4,z312,z8]),(0,[z25,z1,z2,z4,z5,z410]),(0,[z1,z20,z2,z4,z72,z8]),(0,[z1,z2,z3,z4,z8,z1439])],[(0,[z1,z2,z4,z1440,z5,z8]),(0,[z1,z2,z3,z4,z1441,z8]),(0,[z1,z2,z4,z5,z8,z1442])]],
   [[(0,[z159,z2,z3,z4,z5,z46]),(0,[z1,z2,z3,z1443,z5,z8]),(0,[z1,z2,z1444,z3,z5,z8]),(0,[z1,z2,z3,z302,z5,z8]),(0,[z1,z2,z3,z23,z764,z8]),(0,[z1,z2,z3,z1445,z5,z8])],[(0,[z1,z2,z3,z1446,z5,z8]),(0,[z1,z2,z3,z126,z163,z8]),(0,[z1,z2,z891,z3,z5,z8]),(0,[z1,z436,z3,z11,z5,z8]),(0,[z1,z96,z191,z93,z5,z8]),(0,[z1,z2,z3,z4,z1447,z8]),(0,[z1,z2,z3,z1448,z5,z8]),(0,[z1,z2,z3,z162,z8,z200])],[(0,[z38,z193,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z1449,z8]),(0,[z1,z2,z3,z1450,z5,z8]),(0,[z1,z2,z3,z4,z362,z97]),(0,[z1,z2,z32,z522,z5,z8]),(0,[z1,z2,z479,z4,z8,z169])],[(0,[z1,z622,z63,z4,z5,z8]),(0,[z1,z2,z4,z1451,z5,z8]),(0,[z1,z2,z4,z5,z8,z1452]),(0,[z1,z2,z3,z1453,z5,z8])],[(0,[z1,z3,z4,z5,z6,z60]),(0,[z100,z2,z116,z4,z5,z8]),(0,[z1,z2,z3,z4,z1454,z8]),(0,[z1,z2,z1455,z4,z5,z8]),(0,[z189,z77,z1,z3,z5,z8]),(0,[z1,z1302,z2,z63,z4,z8]),(0,[z1,z542,z26,z4,z5,z8]),(0,[z1,z2,z3,z374,z57,z8]),(0,[z1,z2,z3,z1220,z23,z8]),(0,[z1,z2,z3,z4,z1456,z8]),(0,[z36,z1,z2,z3,z5,z124])],[(0,[z1,z456,z2,z4,z21,z8]),(0,[z1,z2,z205,z4,z13,z8])],[(0,[z1,z2,z1457,z3,z5,z8]),(0,[z1,z2,z1458,z4,z5,z8]),(0,[z1,z2,z3,z4,z1459,z8]),(0,[z1,z2,z3,z11,z19,z8]),(0,[z1,z2,z49,z7,z5,z8])],[(0,[z1,z2,z84,z4,z496,z8]),(0,[z100,z165,z2,z116,z4,z8]),(0,[z189,z1,z3,z5,z8,z216]),(0,[z1,z2,z220,z4,z5,z8]),(0,[z1,z2,z26,z93,z23,z8]),(0,[z1,z568,z26,z4,z5,z8]),(0,[z1,z2,z3,z994,z13,z8]),(0,[z1,z2,z843,z7,z5,z8]),(0,[z1,z2,z3,z4,z1460,z8]),(0,[z1,z2,z170,z577,z5,z8])],[(0,[z1,z2,z3,z1461,z4,z8]),(0,[z1,z2,z3,z11,z1162,z5]),(0,[z1,z2,z3,z11,z8,z113]),(0,[z1,z2,z4,z5,z8,z1307]),(0,[z513,z1,z2,z32,z3,z8])],[(0,[z1,z2,z3,z11,z5,z229]),(0,[z39,z885,z3,z4,z5,z8]),(0,[z1,z2,z170,z624,z5,z8]),(0,[z1,z2,z167,z4,z8,z571]),(0,[z1,z2,z318,z4,z33,z8]),(0,[z1462,z1,z2,z4,z5,z8])],[(0,[z38,z193,z3,z4,z138,z8]),(0,[z1,z2,z26,z47,z5,z8]),(0,[z1,z2,z4,z423,z13,z8]),(0,[z1,z2,z3,z152,z5,z8]),(0,[z503,z2,z63,z4,z5,z8])],[(0,[z1,z2,z63,z4,z375,z8]),(0,[z25,z1,z2,z4,z5,z507]),(0,[z1,z2,z63,z4,z539,z8]),(0,[z1,z2,z944,z3,z5,z8]),(0,[z1,z2,z318,z4,z5,z8]),(0,[z1,z2,z170,z843,z5,z8]),(0,[z1,z2,z3,z4,z8,z769]),(0,[z1,z2,z3,z1463,z5,z8])],[(0,[z100,z1,z2,z4,z539,z8]),(0,[z1,z2,z1464,z3,z5,z8]),(0,[z157,z2,z648,z3,z5,z8]),(0,[z1,z2,z63,z4,z453,z8]),(0,[z1,z2,z3,z1465,z5,z8]),(0,[z1,z2,z85,z4,z13,z130]),(0,[z1,z2,z1466,z4,z5,z8])],[(0,[z1,z1467,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z853,z8]),(0,[z1,z2,z3,z5,z322,z8]),(0,[z1,z2,z1468,z4,z5,z8])],[(0,[z1,z1469,z2,z4,z5,z8]),(0,[z1,z2,z4,z1470,z5,z8]),(0,[z1,z2,z3,z1471,z5,z8]),(0,[z1,z62,z2,z3,z11,z8]),(0,[z1,z2,z1472,z4,z5,z8]),(0,[z0,z1,z3,z4,z636,z54]),(0,[z1,z2,z577,z3,z33,z8])],[(0,[z1,z2,z260,z4,z196,z8]),(0,[z1,z96,z447,z93,z5,z8]),(0,[z1,z3,z4,z5,z900,z8]),(0,[z1,z2,z1473,z4,z5,z8])]],
   [[(0,[z1,z2,z1474,z4,z5,z8]),(0,[z24,z1,z2,z258,z3,z8]),(0,[z1,z2,z727,z4,z5,z8]),(0,[z1,z2,z173,z93,z5,z8])],[(0,[z1,z2,z3,z1475,z5,z8])],[(0,[z39,z430,z3,z4,z5,z8]),(0,[z1476,z1,z2,z3,z5,z8]),(0,[z1,z2,z3,z11,z132,z8]),(0,[z1,z2,z85,z11,z5,z130]),(0,[z212,z2,z3,z4,z228,z8])],[(0,[z1,z2,z3,z1477,z5,z8]),(0,[z30,z1,z2,z56,z5,z8]),(0,[z1,z2,z1478,z4,z5,z8]),(0,[z1,z2,z3,z11,z135,z8]),(0,[z503,z2,z3,z86,z5,z8]),(0,[z44,z1,z82,z2,z4,z8])],[(0,[z1,z2,z3,z1479,z5,z8]),(0,[z9,z1,z2,z439,z5,z8]),(0,[z1,z2,z1480,z4,z5,z8]),(0,[z1,z89,z63,z4,z13,z8]),(0,[z1,z2,z56,z162,z57,z8])],[(0,[z1,z2,z1481,z4,z5,z8]),(0,[z1,z2,z220,z302,z5,z8])],[(0,[z1,z2,z1482,z4,z5,z8]),(1,[z2,z3,z4,z5,z841]),(0,[z1,z2,z3,z4,z1483,z8]),(0,[z1,z20,z2,z4,z623,z8])],[(0,[z1,z2,z3,z11,z142,z8]),(0,[z1,z96,z63,z4,z23,z8]),(0,[z1,z63,z4,z13,z23,z8]),(0,[z1,z2,z3,z5,z1289,z8]),(0,[z1,z387,z3,z11,z5,z8]),(0,[z1,z2,z3,z4,z1484,z8]),(0,[z1,z2,z3,z13,z322,z8]),(0,[z430,z2,z569,z4,z5,z8]),(0,[z1,z2,z3,z4,z1485,z8]),(0,[z1,z2,z1486,z4,z5,z8]),(0,[z44,z1,z2,z3,z392,z45])],[(0,[z1,z1487,z2,z4,z5,z8]),(0,[z1,z2,z3,z4,z1488,z8]),(0,[z1,z2,z3,z1489,z5,z8]),(0,[z1,z2,z3,z412,z5,z8]),(0,[z1,z2,z68,z170,z5,z8])],[(0,[z1,z2,z3,z4,z1490,z8]),(0,[z24,z151,z2,z3,z4,z8]),(0,[z1,z2,z26,z86,z5,z8]),(0,[z1,z2,z26,z49,z5,z8]),(0,[z1,z3,z4,z13,z900,z8]),(0,[z36,z1,z2,z3,z425,z8]),(0,[z232,z1,z20,z2,z4,z8])],[(0,[z1,z2,z3,z1491,z5,z8]),(0,[z1,z2,z198,z4,z23,z8]),(0,[z1,z18,z63,z4,z5,z8]),(0,[z1,z89,z63,z11,z5,z8])],[(0,[z2,z834,z3,z4,z5,z8]),(0,[z1,z63,z11,z5,z23,z8]),(0,[z1,z20,z2,z4,z328,z8]),(0,[z1,z2,z878,z4,z5,z8]),(0,[z1,z2,z479,z493,z4,z8]),(0,[z1492,z1,z2,z3,z5,z8])],[(0,[z189,z79,z3,z4,z5,z59]),(0,[z1,z252,z3,z4,z5,z6]),(0,[z1,z2,z1493,z4,z5,z8]),(0,[z1,z2,z522,z93,z5,z8]),(0,[z1,z20,z2,z4,z628,z8])],[],[(0,[z1,z2,z3,z1494,z5,z8]),(0,[z1,z2,z26,z98,z5,z8]),(0,[z1,z2,z433,z86,z5,z8])],[(0,[z1,z2,z834,z4,z5,z8]),(0,[z1,z625,z2,z93,z5,z8]),(0,[z1,z2,z26,z4,z1259,z8])]],
   [[(0,[z1,z2,z26,z103,z5,z8]),(0,[z1,z436,z26,z4,z5,z8]),(0,[z1,z2,z3,z1132,z93,z8]),(0,[z1,z2,z1495,z4,z5,z8])],[(0,[z1,z2,z3,z93,z496,z8]),(0,[z1,z2,z3,z4,z1496,z8]),(0,[z1,z90,z63,z4,z5,z8]),(0,[z1,z26,z93,z11,z5,z8]),(0,[z1,z2,z3,z13,z1289,z8]),(0,[z1,z1497,z2,z3,z4,z8]),(0,[z1,z2,z3,z4,z1498,z8]),(0,[z1,z2,z3,z1499,z5,z8])],[(0,[z1,z2,z3,z4,z5,z1500]),(0,[z1,z2,z3,z4,z1501,z8]),(0,[z1,z2,z998,z4,z5,z8]),(0,[z1,z2,z4,z5,z130,z492])],[(0,[z1,z2,z26,z106,z5,z8]),(0,[z1,z2,z63,z4,z268,z8]),(0,[z1,z2,z1502,z4,z5,z8])],[(0,[z1,z2,z32,z3,z109,z8]),(0,[z1,z2,z3,z1503,z5,z8]),(0,[z1,z2,z64,z4,z5,z155]),(0,[z1,z2,z1032,z3,z5,z8]),(0,[z0,z1,z3,z93,z5,z54]),(0,[z1,z2,z170,z56,z5,z8])],[(0,[z885,z193,z3,z4,z5,z8]),(0,[z1,z2,z26,z4,z19,z8]),(0,[z1,z2,z3,z1261,z23,z8]),(0,[z1,z2,z522,z57,z5,z8])],[(0,[z1,z2,z356,z3,z5,z8]),(0,[z1,z2,z34,z4,z13,z8]),(0,[z1,z2,z1504,z4,z5,z8]),(0,[z1,z2,z3,z93,z636,z8])],[(0,[z100,z2,z233,z116,z5,z8]),(0,[z41,z1,z2,z4,z13,z8]),(0,[z1,z2,z3,z4,z1086,z8]),(0,[z358,z1,z2,z4,z5,z244]),(0,[z1,z2,z26,z4,z8,z113]),(0,[z1,z2,z3,z93,z71,z97])],[(0,[z1,z2,z26,z4,z5,z229]),(0,[z1,z2,z3,z47,z13,z8]),(0,[z978,z1,z2,z3,z5,z8]),(0,[z189,z1,z1408,z4,z5,z8]),(0,[z1,z2,z1505,z4,z5,z8]),(0,[z1,z397,z3,z11,z5,z8]),(0,[z1,z2,z68,z170,z180,z8])],[(0,[z1,z2,z85,z4,z5,z155]),(0,[z1320,z2,z3,z11,z5,z8]),(0,[z1,z62,z2,z3,z93,z8]),(0,[z1,z2,z3,z123,z5,z218]),(0,[z1,z2,z927,z4,z23,z8]),(0,[z1,z2,z1506,z3,z4,z8]),(0,[z0,z430,z3,z4,z5,z54])],[(0,[z1,z2,z3,z1507,z5,z8]),(0,[z9,z1,z2,z49,z5,z8]),(0,[z2,z3,z4,z99,z882,z8]),(0,[z1,z2,z3,z779,z5,z8]),(0,[z1,z2,z433,z4,z19,z8])],[(0,[z1,z2,z3,z4,z23,z229]),(0,[z1,z2,z26,z1273,z5,z8]),(0,[z1,z2,z3,z4,z1508,z8]),(0,[z1,z2,z4,z5,z8,z1175])],[(0,[z1,z2,z3,z4,z8,z351]),(0,[z430,z2,z63,z4,z5,z8])],[(0,[z189,z1,z3,z4,z5,z8]),(0,[z1,z2,z1509,z4,z5,z8]),(0,[z1,z2,z63,z4,z8,z342]),(0,[z430,z2,z3,z4,z5,z54]),(0,[z0,z1,z569,z4,z5,z54]),(0,[z1,z2,z32,z170,z21,z8]),(0,[z25,z1,z62,z2,z4,z8])],[(0,[z1,z2,z3,z1510,z5,z8]),(1,[z2,z3,z4,z882,z8]),(0,[z1,z2,z3,z4,z97,z407]),(0,[z1,z2,z63,z4,z13,z8]),(0,[z1,z80,z2,z4,z21,z8]),(0,[z1,z2,z191,z4,z560,z8]),(0,[z1511,z2,z3,z4,z5,z8]),(0,[z1,z2,z1512,z3,z5,z8])],[(0,[z1,z2,z26,z125,z5,z8]),(0,[z1,z2,z1513,z4,z5,z8]),(0,[z1514,z1,z2,z4,z5,z8]),(0,[z1,z2,z1515,z4,z5,z8]),(0,[z1516,z2,z3,z4,z5,z8]),(0,[z1,z2,z258,z167,z50,z8]),(0,[z25,z1,z2,z580,z5,z8])]],
   [[(0,[z1,z2,z68,z234,z5,z8])],[(0,[z1,z2,z1517,z4,z5,z8]),(0,[z1,z2,z1518,z3,z5,z8]),(0,[z1,z3,z4,z13,z8,z357]),(0,[z914,z2,z63,z4,z5,z8]),(0,[z1,z2,z26,z4,z132,z8]),(0,[z1,z2,z205,z93,z5,z8]),(0,[z972,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z8,z1519]),(0,[z1,z2,z3,z4,z1520,z8])],[(0,[z38,z193,z83,z4,z5,z8]),(0,[z1,z2,z3,z4,z1521,z8]),(0,[z1,z2,z26,z4,z135,z8]),(0,[z1,z3,z4,z23,z65,z8])],[(0,[z1,z2,z17,z4,z5,z8]),(0,[z1,z3,z5,z8,z1116,z357]),(0,[z1,z259,z3,z11,z5,z8]),(0,[z1,z3,z285,z93,z5,z8])],[(0,[z9,z2,z247,z4,z5,z8]),(0,[z1,z2,z3,z93,z394,z8]),(0,[z1,z2,z3,z93,z8,z1174]),(0,[z1,z2,z4,z13,z8,z169]),(0,[z1,z2,z4,z539,z21,z8]),(0,[z1,z2,z3,z1522,z5,z8])],[(0,[z1,z1523,z3,z4,z5,z8]),(0,[z157,z2,z34,z278,z5,z8]),(0,[z1,z3,z11,z5,z8,z357]),(0,[z1377,z1,z2,z63,z4,z5]),(0,[z1,z2,z63,z4,z186,z8]),(0,[z1,z2,z167,z93,z50,z8]),(0,[z430,z2,z3,z86,z5,z8]),(0,[z1,z2,z3,z4,z1524,z8])],[(0,[z1,z82,z2,z4,z13,z8]),(0,[z1,z2,z3,z4,z1525,z8]),(0,[z36,z1,z2,z3,z5,z992]),(0,[z1,z2,z3,z4,z1526,z8])],[(0,[z1,z2,z3,z4,z5,z215]),(0,[z39,z22,z198,z4,z5,z8]),(0,[z1,z2,z10,z609,z5,z8]),(0,[z157,z2,z3,z551,z5,z8]),(0,[z1,z2,z3,z86,z13,z8]),(0,[z1,z2,z49,z5,z130,z8])],[(0,[z1,z2,z11,z5,z8,z169]),(0,[z1,z2,z3,z4,z8,z1527]),(0,[z1,z2,z3,z4,z8,z1528]),(0,[z1,z2,z3,z4,z1529,z8])],[(0,[z1,z2,z3,z1530,z5,z8]),(0,[z1,z2,z1531,z4,z5,z8]),(0,[z1,z387,z3,z4,z23,z8]),(0,[z1,z2,z68,z3,z180,z8])],[(0,[z1,z2,z3,z1532,z5,z8]),(0,[z1,z2,z1533,z4,z5,z8]),(0,[z1,z2,z68,z49,z5,z8])],[(0,[z1,z2,z198,z11,z5,z8]),(0,[z1,z2,z3,z5,z8,z1534]),(0,[z1,z2,z3,z93,z425,z8]),(0,[z1,z2,z3,z4,z168,z615]),(0,[z1,z3,z4,z5,z6,z716]),(0,[z1,z2,z3,z4,z1535,z8])],[(0,[z1,z2,z3,z40,z11,z8]),(0,[z1,z2,z1536,z3,z4,z8]),(0,[z1,z2,z304,z4,z5,z8]),(0,[z1,z3,z93,z11,z23,z8]),(0,[z1,z2,z447,z4,z560,z8]),(0,[z1,z2,z318,z4,z97,z8]),(0,[z36,z1,z2,z493,z5,z8])],[(0,[z157,z2,z63,z278,z5,z8]),(0,[z1,z2,z26,z40,z4,z8]),(0,[z1,z2,z3,z4,z5,z841]),(0,[z1,z62,z2,z26,z4,z8]),(0,[z430,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z123,z5,z992])],[(0,[z1,z2,z1537,z3,z5,z8]),(0,[z1,z2,z3,z4,z1538,z8]),(0,[z1,z2,z1209,z4,z5,z8]),(0,[z1,z2,z3,z103,z13,z8]),(0,[z1,z277,z3,z4,z13,z8])],[(0,[z1,z2,z3,z1539,z5,z8]),(0,[z1,z2,z3,z4,z138,z215]),(0,[z1,z2,z141,z63,z5,z8]),(0,[z1,z2,z260,z4,z23,z8]),(1,[z1,z3,z1085,z5,z8]),(0,[z2,z3,z4,z5,z8,z728]),(0,[z44,z1,z2,z258,z3,z8])]]]

def SA : ℕ × List W → Bool := fun c => !inB2 16 512 bkA c

def SB : ℕ × List W → Bool := fun c => !inB2 16 512 bkB c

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 482) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 482).take 490) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 972).take 480) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1452).take 167) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1619)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [482, 490, 480, 167] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_nil pbend))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 111).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 111).take 111).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 222).take 113).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 335).take 107).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 442).take 70).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [111, 111, 113, 107, 70] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_nil pcend)))))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 16) (nb1 := 512) (g2 := 16) (nb2 := 512) (by norm_num) gf windowsC windowsB windowsA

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

end PEqualNP.Outside.L_meta_82163

theorem PEqualNP.Outside.L_meta_82163 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241384 * 2 ^ 32 + 3907578080) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241384 * 2 ^ 32 + 3907578080) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_82163.solve