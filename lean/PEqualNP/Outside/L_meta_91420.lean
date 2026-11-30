import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_91420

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
  Nat.testBit (2863179912 * 2 ^ 32 + 2827520128) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0xda00039d3ab3ab5b#64 ++ 0xffffffffffffffff#64 : BitVec 128),
   (0x69002842855855ad#64 ++ 0xff9f684387f87fff#64 : BitVec 128),
   (0x30a9306cd98d98c6#64 ++ 0x3ad5b07cf98f98c7#64 : BitVec 128),
   (0x8064bd80ee0ee0f0#64 ++ 0xc367bf80fe0fe0f8#64 : BitVec 128),
   (0x001c7ef7000f7e00#64 ++ 0x0479ffff000fff00#64 : BitVec 128),
   (0x0003ff7bf7e00000#64 ++ 0x007e3ffffff00000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [0, 14]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x0003ff7bf7e00000 0x007e3ffffff00000

def z1 : W := mkw 0x001b427f11e11e00 0x0418407f01f01f00

def z2 : W := mkw 0x001c7ef7000f7e00 0x0479ffff000fff00

def z3 : W := mkw 0x30a9306cd98d98c6 0x3ad5b07cf98f98c7

def z4 : W := mkw 0x69002842855855ad 0xff9f684387f87fff

def z5 : W := mkw 0x8064bd80ee0ee0f0 0xc367bf80fe0fe0f8

def z6 : W := mkw 0xda00039d3ab3ab5b 0xffffffffffffffff

def z7 : W := mkw 0xda00bf9dfeb3ab5b 0xffffffffffffffff

def z8 : W := mkw 0x0000031932a00000 0x007e3ffffff00000

def z9 : W := mkw 0x80608100ee0080f0 0xc3060000fe0000f8

def z10 : W := mkw 0x9000018c3a83a852 0xfbf7bffcff8ff8ff

def z11 : W := mkw 0x80002980ae0ae0f0 0xc367bf80fe0fe0f8

def z12 : W := mkw 0x30bc7ef7080ffec6 0x3ef9ffff000fffc7

def z13 : W := mkw 0x4800284285500109 0xff9f684387f87fff

def z14 : W := mkw 0x001c0295000f7e00 0x0479ffff000fff00

def z15 : W := mkw 0x1000000c18818842 0x3ad5b07cf98f98c7

def z16 : W := mkw 0x30a10008d98080c6 0x3a840000f98000c7

def z17 : W := mkw 0x80448d8026026030 0xc1220f8006006038

def z18 : W := mkw 0xe964bdc2ef5ef5fd 0xffffffc3ffffffff

def z19 : W := mkw 0x20a93060c10c1084 0x0000000000000000

def z20 : W := mkw 0xa0edbde0ef0ef0f4 0xc367bf80fe0fe0f8

def z21 : W := mkw 0x30bd7effd98ffec6 0x3efdfffff98fffc7

def z22 : W := mkw 0x9200039d3aa3aa52 0x006097bc78078000

def z23 : W := mkw 0x0000029500032a00 0x0479ffff000fff00

def z24 : W := mkw 0x0003d73972a00000 0x007e3ffffff00000

def z25 : W := mkw 0x0064bc00c40c40a0 0x0000000000000000

def z26 : W := mkw 0x5a00021d10b10b0b 0x3c98407f01f01f07

def z27 : W := mkw 0x00003c0000000000 0x00603f8000000000

def z28 : W := mkw 0x0020bd00ee0c80c0 0x0267bf80fe0f80c0

def z29 : W := mkw 0x0001386ad5c00000 0x005e387ffff00000

def z30 : W := mkw 0x7b002a5f95f95faf 0xff9f687f87f87fff

def z31 : W := mkw 0x00203000c80c80c0 0x0245b000f80f80c0

def z32 : W := mkw 0x4800000000100109 0xff9f684387f87fff

def z33 : W := mkw 0xcb000b9326726739 0xc52a4f8306706738

def z34 : W := mkw 0xfb002bdfbffbffff 0xffffffffffffffff

def z35 : W := mkw 0x0000284200085400 0x0419684300087f00

def z36 : W := mkw 0x30a9102cd98588c6 0x3ac4903cf98780c7

def z37 : W := mkw 0xca00039122322319 0xc52a4f8306706738

def z38 : W := mkw 0x001c7ce6000f7e00 0x0401c000000fff00

def z39 : W := mkw 0x69000802855045ad 0xff8e480387f067ff

def z40 : W := mkw 0x69002040855811ad 0xfb97204087f818ff

def z41 : W := mkw 0xfaa933fdfbbfbbdf 0xffffffffffffffff

def z42 : W := mkw 0x6903ff7bf7f855ad 0xffff7ffffff87fff

def z43 : W := mkw 0xda03ff7bfff0815b 0xfbfe3ffffff000ff

def z44 : W := mkw 0x69a93862c55c55ad 0xff9f684387f87fff

def z45 : W := mkw 0x800001802a02a050 0xc367bf80fe0fe0f8

def z46 : W := mkw 0x00038108f7e00000 0x00060000fff00000

def z47 : W := mkw 0x001c0084000f7e00 0x0401c000000fff00

def z48 : W := mkw 0x0003fc62c5400000 0x0000000000000000

def z49 : W := mkw 0xda0000840813ab5b 0xff81c000000fffff

def z50 : W := mkw 0x8064bdc2ee0ef4f0 0xc77fffc3fe0ffff8

def z51 : W := mkw 0x0003d739f7e00000 0x006617bcfff00000

def z52 : W := mkw 0xda64bf9dfebfebfb 0xffffffffffffffff

def z53 : W := mkw 0x8067bd88ffeee0f0 0xc367bf80ffffe0f8

def z54 : W := mkw 0x00013068d1800000 0x0054307cf9800000

def z55 : W := mkw 0x0002cf1326600000 0x002a0f8306700000

def z56 : W := mkw 0x680020408118118d 0xff9f684387f87fff

def z57 : W := mkw 0x00007e7300000000 0x00783fff00000000

def z58 : W := mkw 0x001fd7bd72a72a00 0x006097bc78078000

def z59 : W := mkw 0x0000031932a00000 0x006017bc78000000

def z60 : W := mkw 0x8067fde2ef4ee0f0 0xc367bf80fe0fe0f8

def z61 : W := mkw 0x1008306c188d9842 0x3ad5b07cf98f98c7

def z62 : W := mkw 0xda1c7fff3abfff5b 0xffffffffffffffff

def z63 : W := mkw 0x690000000010150d 0x3c80400000001f07

def z64 : W := mkw 0x0000bd00e6000000 0x00663f80fe000000

def z65 : W := mkw 0x0003ff7bf7e85400 0x047f7ffffff87f00

def z66 : W := mkw 0x00043c80000e6000 0x0061bf80000fe000

def z67 : W := mkw 0x10bd7eff588ffe42 0x0479ffff780fff00

def z68 : W := mkw 0x4800000000100109 0xc50a480306706738

def z69 : W := mkw 0x30a80004080d98c6 0x3a818000000f98c7

def z70 : W := mkw 0x0003d73972a00000 0x006017bc78000000

def z71 : W := mkw 0x80043d802a0ee050 0xc367bf80fe0fe0f8

def z72 : W := mkw 0x4902cf1326704529 0xc52a4f8306706738

def z73 : W := mkw 0x69000000001855ad 0xff81400000087fff

def z74 : W := mkw 0x10a9302cd88d88c2 0x0245b03cf80f80c0

def z75 : W := mkw 0x0064940040040000 0x0000000000000000

def z76 : W := mkw 0x0000284285400000 0x001e284387f00000

def z77 : W := mkw 0x3089006c11811806 0x3890007c01801807

def z78 : W := mkw 0xda0001083ab0815b 0xfb860000fff000ff

def z79 : W := mkw 0x20edbc60c50c50a4 0x0000000000000000

def z80 : W := mkw 0x806495806a06a050 0x0060978078078000

def z81 : W := mkw 0x807cfff7ee0ffef0 0xc77ffffffe0ffff8

def z82 : W := mkw 0x10a9102c58858842 0x3ad5b07cf98f98c7

def z83 : W := mkw 0x30bd30ecd98ffec6 0x3ed5f07cf98fffc7

def z84 : W := mkw 0x0018427700011e00 0x0418407f00001f00

def z85 : W := mkw 0x4900080204504529 0xc50a480306706738

def z86 : W := mkw 0xb0a931ecfb8fb8d6 0xfbf7bffcff8ff8ff

def z87 : W := mkw 0x10abd73d7aa58842 0x006097bc78078000

def z88 : W := mkw 0x00144e9300026600 0x04284f8300006700

def z89 : W := mkw 0x00002800840840a0 0xc3072800860860f8

def z90 : W := mkw 0x1020300cd88d88c2 0x3ad5b07cf98f98c7

def z91 : W := mkw 0x0000000000000000 0x0000000000000000

def z92 : W := mkw 0xda144f9f3ab3ef5b 0xffffffffffffffff

def z93 : W := mkw 0x30abff7fffed98c6 0x3affbfffffff98c7

def z94 : W := mkw 0x80640080080ee0f0 0xc3018000000fe0f8

def z95 : W := mkw 0x807cfde2ee0ef4f0 0xc367bf80fe0fe0f8

def z96 : W := mkw 0x69002842855855ad 0xc50a480306706738

def z97 : W := mkw 0x0003ff7bf7e840a0 0xc37f3ffffff860f8

def z98 : W := mkw 0xda03fffffff3ab5b 0xffffffffffffffff

def z99 : W := mkw 0x30a9386ed98ddcc6 0x3eddf87ff98fffc7

def z100 : W := mkw 0x1000000818808042 0x3a840000f98000c7

def z101 : W := mkw 0x2003ff7bf7e81084 0x3aff3ffffff818c7

def z102 : W := mkw 0x0003ff73e7600000 0x002a0f8306700000

def z103 : W := mkw 0x00002b5bb7e00000 0x007e3ffffff00000

def z104 : W := mkw 0x00002ad7000b7e00 0x0479ffff000fff00

def z105 : W := mkw 0xda0002950813ab5b 0xfff9ffff000fffff

def z106 : W := mkw 0x001d7effd18f7e00 0x047dfffff98fff00

def z107 : W := mkw 0xda64bd84ee1febfb 0xffe7ff80fe0fffff

def z108 : W := mkw 0xfaa10108fbb081df 0xfb860000fff000ff

def z109 : W := mkw 0x4900080204504529 0xff9f684387f87fff

def z110 : W := mkw 0x0000427300000000 0x0018007f00000000

def z111 : W := mkw 0xda1c0084081fff5b 0xff81c000000fffff

def z112 : W := mkw 0x20a93060c10c1084 0x3a952040818818c7

def z113 : W := mkw 0xda0343ff3bf3ab5b 0xffffffffffffffff

def z114 : W := mkw 0x0003406201400000 0x0000000000000000

def z115 : W := mkw 0xca00010022300119 0xc102000006700038

def z116 : W := mkw 0x001c56b500072a00 0x006097bc00078000

def z117 : W := mkw 0x8067fffbffe6a050 0x007ebffffff78000

def z118 : W := mkw 0x0000004200001400 0x0418404300001f00

def z119 : W := mkw 0xda00039d3ab3ab5b 0xfbe697bcfff780ff

def z120 : W := mkw 0x00203000c00c0080 0x0000000000000000

def z121 : W := mkw 0x5a1c7eff10bf7f0b 0x3cf9ffff01ffff07

def z122 : W := mkw 0x00013379f3a00000 0x007e3ffffff00000

def z123 : W := mkw 0xfb000084081bffff 0xff81c000000fffff

def z124 : W := mkw 0x0003fe7bd5e00000 0x0018007f01f00000

def z125 : W := mkw 0x00008d0026000000 0x00220f8006000000

def z126 : W := mkw 0x0100080204404420 0x0000000000000000

def z127 : W := mkw 0x691ffffff7ff7fad 0xffffffffffffffff

def z128 : W := mkw 0x30a93064c90d98c6 0x3a818000000f98c7

def z129 : W := mkw 0x1001306cd9818842 0x3ad5b07cf98f98c7

def z130 : W := mkw 0x1000029d1883aa42 0x3efdfffff98fffc7

def z131 : W := mkw 0xda608108feb081fb 0xfb860000fff000ff

def z132 : W := mkw 0x00000000840000a0 0xc3060000860000f8

def z133 : W := mkw 0x0064bc00c40c40a0 0xc3072800860860f8

def z134 : W := mkw 0x69000000001001ad 0xfb800000000000ff

def z135 : W := mkw 0xda0001083ab0815b 0xff9f6843fff87fff

def z136 : W := mkw 0x0000021500010a00 0x0418407f00001f00

def z137 : W := mkw 0x4900284285504529 0xc51e684387f06738

def z138 : W := mkw 0x00083064000d1800 0x0051b07c000f9800

def z139 : W := mkw 0x0003c37bf7e00000 0x001e007ffff00000

def z140 : W := mkw 0x0000008400032a00 0x0401c000000fff00

def z141 : W := mkw 0x0003ff7b72a00000 0x00783fff78000000

def z142 : W := mkw 0x101c7eff188ffe42 0x3efdfffff98fffc7

def z143 : W := mkw 0x007cfef7c40f7ea0 0x0479ffff000fff00

def z144 : W := mkw 0x5800000c1891894b 0xffdff87fffffffff

def z145 : W := mkw 0x001c7c66000d5c00 0x0051b07c000f9800

def z146 : W := mkw 0x690000420150150d 0x3c98404301f01f07

def z147 : W := mkw 0x00004e1300000000 0x00280f8300000000

def z148 : W := mkw 0x001ffc62c54c5400 0x0000000000000000

def z149 : W := mkw 0x806495806a06a050 0xc367bf80fe0fe0f8

def z150 : W := mkw 0x691c7ef7855f7fad 0xffffffff87ffffff

def z151 : W := mkw 0x0003d77b73e00000 0x007817ff79f00000

def z152 : W := mkw 0x001c7ef7000f7e00 0x006097bc00078000

def z153 : W := mkw 0x001c7ce2000e7400 0x0061bf80000fe000

def z154 : W := mkw 0x0000284200000000 0x0018284300000000

def z155 : W := mkw 0x69000000855001ad 0xfb86000087f000ff

def z156 : W := mkw 0x0000bd00e60840a0 0xc3673f80fe0860f8

def z157 : W := mkw 0xb0edbdecff8ff8f6 0xfbf7bffcff8ff8ff

def z158 : W := mkw 0x00043e95000f6a00 0x0479ffff000fff00

def z159 : W := mkw 0x0000080200004400 0x0408480300006700

def z160 : W := mkw 0x800001802a02a050 0x0060978078078000

def z161 : W := mkw 0xc864bd80ee1ee1f9 0xffffffc3ffffffff

def z162 : W := mkw 0x3089006c19819846 0x3ad5b07cf98f98c7

def z163 : W := mkw 0x10a9102c58858842 0x0040903c78078000

def z164 : W := mkw 0x0003ff7bf7e00000 0x006017bc78000000

def z165 : W := mkw 0x48002800841841a9 0xff9f684387f87fff

def z166 : W := mkw 0x30b9727fd98d9ec6 0x3eddf07ff98f9fc7

def z167 : W := mkw 0x001c7c62000c5400 0x0000000000000000

def z168 : W := mkw 0x8000018022022010 0xc1220f8006006038

def z169 : W := mkw 0x0000563100000000 0x006017bc00000000

def z170 : W := mkw 0x001c008400072a00 0x0000800000078000

def z171 : W := mkw 0x001c7c62000c5400 0x0419684300087f00

def z172 : W := mkw 0x8064bc80cc0ee0f0 0xc3018000000fe0f8

def z173 : W := mkw 0x9264bf9dfeafeaf2 0xc367bfbcfe0fe0f8

def z174 : W := mkw 0x6964bc42c55c55ad 0xff9f684387f87fff

def z175 : W := mkw 0x69002842001855ad 0xff99684300087fff

def z176 : W := mkw 0x20abfc62c54c1084 0x0000000000000000

def z177 : W := mkw 0x79a9306cd99dddef 0xffd5f07cf98fffff

def z178 : W := mkw 0x0003cf1bf7e00000 0x002e0f83fff00000

def z179 : W := mkw 0xca448f9126326339 0xc52a4f8306706738

def z180 : W := mkw 0x001c28c6000f7e00 0x0419e843000fff00

def z181 : W := mkw 0x5a18427f10b11f0b 0x3c98407f01f01f07

def z182 : W := mkw 0x800001002a008050 0xc3060000fe0000f8

def z183 : W := mkw 0x0003a94af7e00000 0x001e2843fff00000

def z184 : W := mkw 0x21002842854854a4 0x0419684300087f00

def z185 : W := mkw 0x30a9337dfbad98c6 0x3affbfffffff98c7

def z186 : W := mkw 0x201c7ef7810f7e84 0x3efdffff818fffc7

def z187 : W := mkw 0x1000000c18818842 0x0040903c78078000

def z188 : W := mkw 0x0000029100022200 0x04284f8300006700

def z189 : W := mkw 0xe96428c28d5ef5fd 0xff9fe84387ffffff

def z190 : W := mkw 0xa064bdc0ef0ef0f4 0xfbf7bfc0ff8ff8ff

def z191 : W := mkw 0xca03fffbf7f22319 0xc57e7ffffff06738

def z192 : W := mkw 0x2103ff7bf7e854a4 0x007e3ffffff00000

def z193 : W := mkw 0x80608180ee02a0f0 0xc367bf80fe0fe0f8

def z194 : W := mkw 0x00144c0200004400 0x0000000000000000

def z195 : W := mkw 0x000832f5000f3a00 0x0479ffff000fff00

def z196 : W := mkw 0x0000000000000000 0x0419684300087f00

def z197 : W := mkw 0xfaa80084081fbbdf 0xff81c000000fffff

def z198 : W := mkw 0x92a913bd7aa7aa52 0x006097bc78078000

def z199 : W := mkw 0x80203180ea0ea0d0 0xc367bf80fe0fe0f8

def z200 : W := mkw 0x78a9306cd99d99cf 0xffdff87fffffffff

def z201 : W := mkw 0x5a03427f11f10b0b 0x3c98407f01f01f07

def z202 : W := mkw 0x000c3ce4000f7800 0x0071bffc000ff800

def z203 : W := mkw 0x0000008000022000 0x0061bf80000fe000

def z204 : W := mkw 0x801c7ff72a0ffe50 0xc77ffffffe0ffff8

def z205 : W := mkw 0x8067fffbffeee0f0 0xc37fbfffffffe0f8

def z206 : W := mkw 0x30a83004c80d98c6 0x3ac5b000f80f98c7

def z207 : W := mkw 0x0003b168f7e00000 0x0056307cfff00000

def z208 : W := mkw 0x001ffffff7ef7e00 0x047fffffffffff00

def z209 : W := mkw 0x001c7fff32af7e00 0x047fffffffffff00

def z210 : W := mkw 0x8003fffbffe2a050 0xc37fbfffffffe0f8

def z211 : W := mkw 0x0003427b11e00000 0x0018007f01f00000

def z212 : W := mkw 0x2000204081081084 0x3a952040818818c7

def z213 : W := mkw 0x0000000085400000 0x0006000087f00000

def z214 : W := mkw 0xda00031d3ab18b5b 0xff9e407ffff01fff

def z215 : W := mkw 0xb0e18108ff8080f6 0xfb860000ff8000ff

def z216 : W := mkw 0xca00039522332b19 0xc57bffff067fff38

def z217 : W := mkw 0x20013068d1881084 0x3ad5307cf98818c7

def z218 : W := mkw 0xe964bd80ef5ee1fd 0xfbe7bf80ffffe0ff

def z219 : W := mkw 0x30a9386eddcd98c6 0x3adfb87fffff98c7

def z220 : W := mkw 0x0000284200085400 0x0000000000000000

def z221 : W := mkw 0x79a9386eddddddef 0xffdff87fffffffff

def z222 : W := mkw 0x0000000400010800 0x0051b07c000f9800

def z223 : W := mkw 0x0018406200001400 0x0000000000000000

def z224 : W := mkw 0xf9edbdeeffdffdff 0xffffffffffffffff

def z225 : W := mkw 0x0003727bd1e00000 0x005c307ff9f00000

def z226 : W := mkw 0xda007fff3ab3ab5b 0xffffffffffffffff

def z227 : W := mkw 0xda00039d3ab3ab5b 0x3cf8d7ff79f79f07

def z228 : W := mkw 0x0002cc0204400000 0x0000000000000000

def z229 : W := mkw 0xda1fffffffffff5b 0xffffffffffffffff

def z230 : W := mkw 0x0000000008008040 0x0245b000f80f80c0

def z231 : W := mkw 0x1000000408018842 0x3a818000000f98c7

def z232 : W := mkw 0x6903ff7bf7f0150d 0x3cfe7ffffff01f07

def z233 : W := mkw 0x3089206c91891886 0x3a95207c818818c7

def z234 : W := mkw 0x0000bf19f6a00000 0x007e3ffffff00000

def z235 : W := mkw 0x920001083aa08052 0x0000000078000000

def z236 : W := mkw 0x0003bd08f7e00000 0x00663f80fff00000

def z237 : W := mkw 0x0000000000000000 0x3a952040818818c7

def z238 : W := mkw 0xfb03fffffffbffff 0xffffffffffffffff

def z239 : W := mkw 0x30a1000cd98188c6 0x3ad5b07cf98f98c7

def z240 : W := mkw 0x7aa9327dd9bd9bcf 0x3eddf07ff9ff9fc7

def z241 : W := mkw 0xfb0028c68d5bffff 0xff9fe84387ffffff

def z242 : W := mkw 0x69002842855855ad 0xfb86000087f000ff

def z243 : W := mkw 0x0000000810800000 0x0054307cf9800000

def z244 : W := mkw 0x0003d42040000000 0x0000000000000000

def z245 : W := mkw 0x0000031122200000 0x002a0f8306700000

def z246 : W := mkw 0x001c7e77000d5e00 0x0418407f00001f00

def z247 : W := mkw 0x806400800806a050 0x0000800000078000

def z248 : W := mkw 0x0000204000081000 0x0011204000081800

def z249 : W := mkw 0x21000000854000a4 0x0000000000000000

def z250 : W := mkw 0x001c0000000c5400 0x0000000000000000

def z251 : W := mkw 0x30bd7c6ed98ddcc6 0x3ad5b07cf98f98c7

def z252 : W := mkw 0x00203800cc0cc0e0 0xc347b800fe0fe0f8

def z253 : W := mkw 0x30bd76fdd98fbac6 0x3af5b7fcf98f98c7

def z254 : W := mkw 0x69002842855855ad 0xff81400000087fff

def z255 : W := mkw 0xca1c7ff7223f7f19 0xc57bffff067fff38

def z256 : W := mkw 0x20bd7ef7c10f7e84 0x0479ffff000fff00

def z257 : W := mkw 0x0000080004004020 0xc102080006006038

def z258 : W := mkw 0x0003fc6ad5c00000 0x0054307cf9800000

def z259 : W := mkw 0x69002b5bb7f855ad 0xffff7ffffff87fff

def z260 : W := mkw 0xfaa1039dfbb3abdf 0xffffffffffffffff

def z261 : W := mkw 0x21002842854854a4 0x0000000000000000

def z262 : W := mkw 0x0003437b33e00000 0x007e3ffffff00000

def z263 : W := mkw 0xa164bdc2ef4ef4f4 0xc367bf80fe0fe0f8

def z264 : W := mkw 0x30abf77dfbad98c6 0x3af5b7fcf98f98c7

def z265 : W := mkw 0x90edbdacfe8fe8f2 0xc367bfbcfe0fe0f8

def z266 : W := mkw 0x0064bc00cc0cc0e0 0x0245b000f80f80c0

def z267 : W := mkw 0xda002bdf3abbff5b 0xffffffffffffffff

def z268 : W := mkw 0x5a03ff7ff7f10b0b 0x3cfe7ffffff01f07

def z269 : W := mkw 0x00043c80840e60a0 0xc367bf80860fe0f8

def z270 : W := mkw 0xb2a933fdfbafbad6 0x3af5b7fcf98f98c7

def z271 : W := mkw 0xc964bd82ee5ee5f9 0xc76fff83fe7fe7f8

def z272 : W := mkw 0x49002802845845a9 0xc70f6803867867f8

def z273 : W := mkw 0x1003ff7fffe18842 0x3affbfffffff98c7

def z274 : W := mkw 0x80600000080080f0 0xc3000000000000f8

def z275 : W := mkw 0xca0003912a32a359 0xc76fff83fe7fe7f8

def z276 : W := mkw 0x0002c71122200000 0x0020078000000000

def z277 : W := mkw 0xda0000000810815b 0xfb800000000000ff

def z278 : W := mkw 0xfa0023ddbbbbbbdf 0xffffffffffffffff

def z279 : W := mkw 0x80448d802e02e070 0xc367bf80fe0fe0f8

def z280 : W := mkw 0x30a12048d98890c6 0x3a952040f98818c7

def z281 : W := mkw 0xca00039122322319 0xffbf6fc387f87fff

def z282 : W := mkw 0xeb002bd3a77a77bd 0xffbf6fc387f87fff

def z283 : W := mkw 0x0000000000000000 0xc3072800860860f8

def z284 : W := mkw 0xfaa930ecd99fbbdf 0xffd5f07cf98fffff

def z285 : W := mkw 0x921c57bd3aa7aa52 0x006097bc78078000

def z286 : W := mkw 0x8064bdc2ef4ee0f0 0xc37fbfc3ffffe0f8

def z287 : W := mkw 0xfaabffffffffbbdf 0xffffffffffffffff

def z288 : W := mkw 0x30abfc6eddcd98c6 0x3ad5b07cf98f98c7

def z289 : W := mkw 0x0002ff7326600000 0x007a3fff06700000

def z290 : W := mkw 0x0000200080080080 0x02052000800800c0

def z291 : W := mkw 0x0023ff7bffec80c0 0x027fbfffffff80c0

def z292 : W := mkw 0xda0003193ab0815b 0xfbfe3ffffff000ff

def z293 : W := mkw 0xda0133fdfbb3ab5b 0xffffffffffffffff

def z294 : W := mkw 0x30ad3cecd98ff8c6 0x3af5bffcf98ff8c7

def z295 : W := mkw 0x001c7ef7840f7ea0 0xc77fffff860ffff8

def z296 : W := mkw 0x20abff7bf7ec1084 0x007e3ffffff00000

def z297 : W := mkw 0xda002b9dbebbebfb 0xffffffffffffffff

def z298 : W := mkw 0x7b00025f11f11f0f 0x3c98407f01f01f07

def z299 : W := mkw 0xda038108fff0815b 0xfb860000fff000ff

def z300 : W := mkw 0x5a00000400110b0b 0x3c80400000001f07

def z301 : W := mkw 0xfaa9316cfbbd99df 0xfbd7b07cffff98ff

def z302 : W := mkw 0x0003df3b76e00000 0x006a1fbf7e700000

def z303 : W := mkw 0x001c7eb5000f6a00 0x0061bfbc000fe000

def z304 : W := mkw 0x0004148000062000 0x0060978000078000

def z305 : W := mkw 0x4a00021100300309 0x0408400300700700

def z306 : W := mkw 0x00007c6200000000 0x0000000000000000

def z307 : W := mkw 0x001c4e97000f7e00 0x0429cf83000fff00

def z308 : W := mkw 0xe90029c2af5af5fd 0xffffffc3ffffffff

def z309 : W := mkw 0x000bff7ff7ed1800 0x007fbfffffff9800

def z310 : W := mkw 0x0002cf1b36e00000 0x007e3ffffff00000

def z311 : W := mkw 0x00043cc2000e7400 0x0479ffc3000fff00

def z312 : W := mkw 0x4803ff7bf7f00109 0xffff7ffffff87fff

def z313 : W := mkw 0x001c56b5000f7e00 0x0461d7bc000fff00

def z314 : W := mkw 0x4800031932b00109 0xffff7ffffff87fff

def z315 : W := mkw 0x807cffb5ee0feaf0 0xc367bfbcfe0fe0f8

def z316 : W := mkw 0x00080004000d1800 0x00018000000f9800

def z317 : W := mkw 0x001c56f700073e00 0x0478d7ff00079f00

def z318 : W := mkw 0x8000bd80ee02a050 0xc367bf80fe0fe0f8

def z319 : W := mkw 0x9203d7bd7aa3aa52 0x006097bc78078000

def z320 : W := mkw 0x691c7c62855c55ad 0xff9f684387f87fff

def z321 : W := mkw 0x30a9386cdd8dd8e6 0xfbd7b87cff8ff8ff

def z322 : W := mkw 0x4800000000100109 0x3c98404301f01f07

def z323 : W := mkw 0x001c7ef700072a00 0x0078bfff00078000

def z324 : W := mkw 0x6900bd42e75855ad 0xffff7fc3fff87fff

def z325 : W := mkw 0x0003fd6af7e00000 0x00060000fff00000

def z326 : W := mkw 0x30edbc6cdd8dd8e6 0x3ad5b07cf98f98c7

def z327 : W := mkw 0x8060b100ee0c80f0 0xc347b000fe0f80f8

def z328 : W := mkw 0xb0edb5ecfb8fb8d6 0x3af5b7fcf98f98c7

def z329 : W := mkw 0x21002842854854a4 0xc3072800860860f8

def z330 : W := mkw 0x0001006811800000 0x0010007c01800000

def z331 : W := mkw 0x00043c00000c4000 0x0000000000000000

def z332 : W := mkw 0x7a89027d11b11b0f 0x3c98407f01f01f07

def z333 : W := mkw 0xca00008000122319 0xc500400000006738

def z334 : W := mkw 0x00187277000d1e00 0x0459f07f000f9f00

def z335 : W := mkw 0xfb000108bff081ff 0xfb860000fff000ff

def z336 : W := mkw 0x31a9386eddcddce6 0x3ad5b07cf98f98c7

def z337 : W := mkw 0x69002ad7855b7fad 0xffffffff87ffffff

def z338 : W := mkw 0x8067ffb9feaee0f0 0xc367bfbcfe0fe0f8

def z339 : W := mkw 0x0000029500032a00 0x006097bc00078000

def z340 : W := mkw 0x10a9306c588d9842 0x0051b07c780f9800

def z341 : W := mkw 0x30a932fdd98fbac6 0x3efdfffff98fffc7

def z342 : W := mkw 0x8047fffbf7e26030 0xc17e3ffffff06038

def z343 : W := mkw 0x9064bd8cfe8fe8f2 0xfbf7bffcff8ff8ff

def z344 : W := mkw 0x001c7ef3000e7600 0x04284f8300006700

def z345 : W := mkw 0xda20339dfabfabdb 0xffffffffffffffff

def z346 : W := mkw 0xda00010c3ab1895b 0xfbd7b07cffff98ff

def z347 : W := mkw 0x69000000001855ad 0xff9f684387f87fff

def z348 : W := mkw 0x0067fc62c54c40a0 0x0000000000000000

def z349 : W := mkw 0x0003fe73c5400000 0x00783fff00000000

def z350 : W := mkw 0x1200021d10a10a02 0x0000003c00000000

def z351 : W := mkw 0x30a97e7fd98d98c6 0x3afdbffff98f98c7

def z352 : W := mkw 0x00083060000c1000 0x0000000000000000

def z353 : W := mkw 0x691c7ef7015f7f0d 0x3cf9ffff01ffff07

def z354 : W := mkw 0xca144f9322326719 0xc52a4f8306706738

def z355 : W := mkw 0x9264979d7aa7aa52 0x006097bc78078000

def z356 : W := mkw 0xfabd7ffffbbfffdf 0xffffffffffffffff

def z357 : W := mkw 0x20002840850850a4 0xfb972840878878ff

def z358 : W := mkw 0x0003423910a00000 0x0000003c00000000

def z359 : W := mkw 0x920000840803aa52 0x0000800000078000

def z360 : W := mkw 0xb0efffffffeff8f6 0xfbffbffffffff8ff

def z361 : W := mkw 0x0000000000085400 0x0401400000087f00

def z362 : W := mkw 0x0000000000000000 0x001e284387f00000

def z363 : W := mkw 0x69002842855855ad 0x3c98404301f01f07

def z364 : W := mkw 0x9200039d3aa3aa52 0x007ebffffff78000

def z365 : W := mkw 0xfb00039d3abbffff 0xffffffffffffffff

def z366 : W := mkw 0x1089002c10810802 0x0000003c00000000

def z367 : W := mkw 0x00213068d98c80c0 0x0255b07cf98f80c0

def z368 : W := mkw 0x0007fffbf7ee6000 0x007fbfffffffe000

def z369 : W := mkw 0xfa8903fd3bb3bb5f 0xffffffffffffffff

def z370 : W := mkw 0xda0003952a33ab5b 0xffabcf83067fffff

def z371 : W := mkw 0x001ffef7c54f7e00 0x0479ffff000fff00

def z372 : W := mkw 0x80638108ffe080f0 0xc3060000fff000f8

def z373 : W := mkw 0x1000000c10810802 0x3890007c01801807

def z374 : W := mkw 0xda00039d3ab3ab5b 0xffe1d7bc780fffff

def z375 : W := mkw 0x00040080000e6000 0x00018000000fe000

def z376 : W := mkw 0x69036a7b95f855ad 0xff9f687f87f87fff

def z377 : W := mkw 0xc9448d8226526539 0xc52a4f8306706738

def z378 : W := mkw 0x0000021910a00000 0x0018007f01f00000

def z379 : W := mkw 0x001c7e73000c5400 0x00783fff00000000

def z380 : W := mkw 0x79a828468d5dddef 0xff9fe84387ffffff

def z381 : W := mkw 0x8064bd806a0ee050 0x0061bf80780fe000

def z382 : W := mkw 0x30a83064080d98c6 0x3ad1b07c000f98c7

def z383 : W := mkw 0x0000280000084000 0x0001280000086000

def z384 : W := mkw 0x0000ff73e6000000 0x007e3ffffe000000

def z385 : W := mkw 0x0003fd62e7400000 0x00663f80fe000000

def z386 : W := mkw 0x79a10008ddd081ef 0xfb860000fff000ff

def z387 : W := mkw 0xca64bf91ee3ee3f9 0xc76fff83fe7fe7f8

def z388 : W := mkw 0x80648180ee0ee0f0 0xc3078000fe0fe0f8

def z389 : W := mkw 0x8064bf95ee0feaf0 0xc77ffffffe0ffff8

def z390 : W := mkw 0x001c42f7000f7e00 0x0419c07f000fff00

def z391 : W := mkw 0x00147e93000e6600 0x0469ff83000fe700

def z392 : W := mkw 0x8066ff93ee6ee0f0 0xc36fbf83fe7fe0f8

def z393 : W := mkw 0x0000021100000000 0x00783fff00000000

def z394 : W := mkw 0x20083064810d1884 0x3ad5b07c818f98c7

def z395 : W := mkw 0x30a38108ffe080c6 0x3a860000fff000c7

def z396 : W := mkw 0x3000204c998998c6 0x3ad5b07cf98f98c7

def z397 : W := mkw 0x9203ffffffe3aa52 0x007ebffffff78000

def z398 : W := mkw 0x8040810026000030 0xc102000006000038

def z399 : W := mkw 0x10a1000858808042 0x0000000078000000

def z400 : W := mkw 0x00007f7b32a00000 0x007e3ffffff00000

def z401 : W := mkw 0xfaa8039d3abfbbdf 0xffffffffffffffff

def z402 : W := mkw 0x30abb16cffed98c6 0x3ad7b07cffff98c7

def z403 : W := mkw 0x80649580ee06a0f0 0xc3669780fe0780f8

def z404 : W := mkw 0x0003cf7b37e00000 0x003a0fff07f00000

def z405 : W := mkw 0x0000010832a00000 0x00060000fff00000

def z406 : W := mkw 0x8064bd80ee0ee0f0 0x0060978078078000

def z407 : W := mkw 0x30a93068d98c90c6 0x3a840000f98000c7

def z408 : W := mkw 0x8064bd80e60e60b0 0xc1220f8006006038

def z409 : W := mkw 0xb0fdffffff8ffef6 0xffffffffff8fffff

def z410 : W := mkw 0xda1c57bd3ab7ab5b 0xffffffffffffffff

def z411 : W := mkw 0x30a9106c59859846 0x38d0907c79879807

def z412 : W := mkw 0xdaa913bd7ab7ab5b 0xffffffffffffffff

def z413 : W := mkw 0x30a8000c188d98c6 0x3ad5b07cf98f98c7

def z414 : W := mkw 0x4800000000100109 0xfb86000087f000ff

def z415 : W := mkw 0x1000031d3aa18842 0x3affbfffffff98c7

def z416 : W := mkw 0x001efff7266f7e00 0x047bffff067fff00

def z417 : W := mkw 0x0000039d32a32a00 0x047fffffffffff00

def z418 : W := mkw 0xda002bdfbff3ab5b 0xffffffffffffffff

def z419 : W := mkw 0x3099427f11811e06 0x3c98407f01801f07

def z420 : W := mkw 0x7900284e9dd9ddef 0xffdff87fffffffff

def z421 : W := mkw 0x807cfff76a0ffe50 0x0479ffff780fff00

def z422 : W := mkw 0xda448f9d3eb3eb7b 0xffffffffffffffff

def z423 : W := mkw 0x481c7ef7001f7f09 0xffffffff87ffffff

def z424 : W := mkw 0x20a93060c90c90c4 0x0245b000f80f80c0

def z425 : W := mkw 0x00087e77000d1800 0x0079bfff000f9800

def z426 : W := mkw 0x5a00029d10b32b0b 0x3cf9ffff01ffff07

def z427 : W := mkw 0x001842f700033e00 0x0479ffff000fff00

def z428 : W := mkw 0x807cbd84ee0ffef0 0xc767ff80fe0ffff8

def z429 : W := mkw 0x3088000400011806 0x3880000000001807

def z430 : W := mkw 0x20bd7c62c10c5484 0x0000000000000000

def z431 : W := mkw 0x4800000000100109 0xff81400000087fff

def z432 : W := mkw 0x20203040c90c90c4 0x3ad5b040f98f98c7

def z433 : W := mkw 0x20a80000000c1084 0x0000000000000000

def z434 : W := mkw 0x00002842854840a0 0xc31f284387f860f8

def z435 : W := mkw 0x6903427b11f0150d 0x3c98407f01f01f07

def z436 : W := mkw 0x0000950062000000 0x0060178078000000

def z437 : W := mkw 0x00608000c40000a0 0x0000000000000000

def z438 : W := mkw 0x0001bd68f7800000 0x00763ffcff800000

def z439 : W := mkw 0x00038319f7e00000 0x007e3ffffff00000

def z440 : W := mkw 0x30a00000080080c6 0x3a800000000000c7

def z441 : W := mkw 0x30a82044890d98c6 0x3a95a040818f98c7

def z442 : W := mkw 0x4800284200185509 0xff9f684387f87fff

def z443 : W := mkw 0x69083866855d5dad 0xffdff87f87ffffff

def z444 : W := mkw 0xda1c039d3abfff5b 0xffffffffffffffff

def z445 : W := mkw 0xda640084081febfb 0xff81c000000fffff

def z446 : W := mkw 0x80649d806e06e070 0xc1629f807e07e038

def z447 : W := mkw 0x79a9306cdddd99ef 0xfbd7b07cffff98ff

def z448 : W := mkw 0xda64bd88febee1fb 0xfbe7bf80ffffe0ff

def z449 : W := mkw 0x30bfffffffeffec6 0x3effffffffffffc7

def z450 : W := mkw 0x0067ff7bf7ec40a0 0x007e3ffffff00000

def z451 : W := mkw 0x001fff7bf7ec5400 0x007e3ffffff00000

def z452 : W := mkw 0x4903ff7bf7f04529 0xc57e7ffffff06738

def z453 : W := mkw 0x2000000081000084 0x3a840000818000c7

def z454 : W := mkw 0x00037e7b11e00000 0x00783fff01f00000

def z455 : W := mkw 0xda00029d18b3ab5b 0xff99c07f01ffffff

def z456 : W := mkw 0x0009306cd18d1800 0x0055b07cf98f9800

def z457 : W := mkw 0x10a8000408058842 0x0000800000078000

def z458 : W := mkw 0xda1c7ef7081fff5b 0xfff9ffff000fffff

def z459 : W := mkw 0x69002800855841ad 0xfb87280087f860ff

def z460 : W := mkw 0xe944adc2a75a75bd 0xffbf6fc387f87fff

def z461 : W := mkw 0xda64979d7ab7ab5b 0xffffffffffffffff

def z462 : W := mkw 0x90ed95ac7a87a852 0x006097bc78078000

def z463 : W := mkw 0x0000010022000000 0x00663f80fe000000

def z464 : W := mkw 0x30a9000cd98d98c6 0x3a858000f98f98c7

def z465 : W := mkw 0x8064bd00ee0cc0f0 0xc3060000fe0000f8

def z466 : W := mkw 0x0000280084000000 0x0006280086000000

def z467 : W := mkw 0x00640000000c40a0 0x0000000000000000

def z468 : W := mkw 0x00448c0004004020 0x0000000000000000

def z469 : W := mkw 0x00047ef3000e6000 0x0079bfff000fe000

def z470 : W := mkw 0x00007ef700032a00 0x0479ffff000fff00

def z471 : W := mkw 0xb0e5bd88ff8ee0f6 0xfbe7bf80ff8fe0ff

def z472 : W := mkw 0x0016cf9326626600 0x042a4f8306706700

def z473 : W := mkw 0x30bc0084080ffec6 0x3e81c000000fffc7

def z474 : W := mkw 0xfb0003df3bf3bf5f 0xffffffffffffffff

def z475 : W := mkw 0x5a00000810b0010b 0x3880000001f00007

def z476 : W := mkw 0x807c0084080ffef0 0xc701c000000ffff8

def z477 : W := mkw 0x9200039d3aa3aa52 0xc367bfbcfe0fe0f8

def z478 : W := mkw 0x001c7ef7854f7e00 0x047fffff87ffff00

def z479 : W := mkw 0xe964bd80ee1ef5fd 0xffe7ff80fe0fffff

def z480 : W := mkw 0xda0001842a13ab5b 0xffe7ff80fe0fffff

def z481 : W := mkw 0x69000000855855ad 0xff87400087f87fff

def z482 : W := mkw 0x10bd56bd5887aa42 0x006097bc78078000

def z483 : W := mkw 0x211c7ef7854f7ea4 0x0479ffff000fff00

def z484 : W := mkw 0x806401802a0ee0f0 0xc367bf80fe0fe0f8

def z485 : W := mkw 0x30a9102c588d98c6 0x3ac1903c780f98c7

def z486 : W := mkw 0x4900000200500509 0x0408400300700700

def z487 : W := mkw 0x8200039122222210 0x0020078000000000

def z488 : W := mkw 0xdb000b9f3ef3ef7b 0xffffffffffffffff

def z489 : W := mkw 0x8064bf99feaee0f0 0xc37fbfffffffe0f8

def z490 : W := mkw 0x8063ff7bffe080f0 0xc37e3ffffff000f8

def z491 : W := mkw 0x0000080204400000 0x000a080306700000

def z492 : W := mkw 0xb0ed30ecd98ff8f6 0xfbd5b07cf98ff8ff

def z493 : W := mkw 0x8065bde8ff8ee0f0 0xc377bffcff8fe0f8

def z494 : W := mkw 0x807cd7b56a07aa50 0x006097bc78078000

def z495 : W := mkw 0x0001102850800000 0x0040103c78000000

def z496 : W := mkw 0xfb00039dbff3abff 0xffffffffffffffff

def z497 : W := mkw 0x001c56b500072a00 0x0479ffff000fff00

def z498 : W := mkw 0x69002842855001ad 0xfb9e284387f000ff

def z499 : W := mkw 0x69038108f7f001ad 0xfb860000fff000ff

def z500 : W := mkw 0x2100004201401404 0x0000000000000000

def z501 : W := mkw 0x80643c80080ee0f0 0xc361bf80000fe0f8

def z502 : W := mkw 0xda67ffffffffebfb 0xffffffffffffffff

def z503 : W := mkw 0x5a00031d32b10b0b 0x3cfe7ffffff01f07

def z504 : W := mkw 0x800000800802a050 0xc3018000000fe0f8

def z505 : W := mkw 0x8067d7b97aa6a050 0x006097bc78078000

def z506 : W := mkw 0xda0833fd3abfbb5b 0xffffffffffffffff

def z507 : W := mkw 0x003c7ef7c80ffec0 0x067dfffff80fffc0

def z508 : W := mkw 0x79a80004081dddef 0xff81c000000fffff

def z509 : W := mkw 0x001fffff72af7e00 0x0479ffff780fff00

def z510 : W := mkw 0xca02cf9326722319 0xc52a4f8306706738

def z511 : W := mkw 0x69203842cd5cd5ed 0xffdff843ffffffff

def z512 : W := mkw 0x0003f779f3a00000 0x007437fcf9800000

def z513 : W := mkw 0x8044bd80e6026030 0xc1663f80fe006038

def z514 : W := mkw 0x0014469100022200 0x0020078000000000

def z515 : W := mkw 0x69000042855015ad 0xff9e404387f01fff

def z516 : W := mkw 0x69043cc2855e75ad 0xffffffc387ffffff

def z517 : W := mkw 0x2000004001001004 0x3890004001801807

def z518 : W := mkw 0x00146ed3000a7600 0x04396fc300087f00

def z519 : W := mkw 0x00017e7bd1800000 0x007c3ffff9800000

def z520 : W := mkw 0xe97cfff7ef5ffffd 0xffffffffffffffff

def z521 : W := mkw 0x0000204081000000 0x0014204081800000

def z522 : W := mkw 0x8074ff93ee0ee6f0 0xc76fff83fe0fe7f8

def z523 : W := mkw 0x8044bd80260e6030 0xc163bf80060fe038

def z524 : W := mkw 0x0020100048048040 0x0040900078078000

def z525 : W := mkw 0x9200039d3aa3aa52 0x0479ffff780fff00

def z526 : W := mkw 0x21002842854854a4 0x3a952040818818c7

def z527 : W := mkw 0x69000000855001ad 0xff9f684387f87fff

def z528 : W := mkw 0x00007e7385400000 0x007e3fff87f00000

def z529 : W := mkw 0x309d7eff118f7e06 0x3cf9ffff018fff07

def z530 : W := mkw 0x8046cf9326626030 0xc12a0f8306706038

def z531 : W := mkw 0x0003ff39f6a00000 0x00663fbcfe000000

def z532 : W := mkw 0x2000284285481084 0x3a9f284387f818c7

def z533 : W := mkw 0x30a9306cd18d1886 0x3890007c01801807

def z534 : W := mkw 0x0064bc80c40e60a0 0x0061bf80000fe000

def z535 : W := mkw 0x6903fc62c55855ad 0xff9f684387f87fff

def z536 : W := mkw 0x690028428550150d 0x3c9e684387f01f07

def z537 : W := mkw 0x001bff7ff7e11e00 0x047e7ffffff01f00

def z538 : W := mkw 0x4900000000104529 0xc500400000006738

def z539 : W := mkw 0x0000004201400000 0x0018004301f00000

def z540 : W := mkw 0x0064bd00e60c40a0 0x00663f80fe000000

def z541 : W := mkw 0x21a93862c54c54a4 0x0000000000000000

def z542 : W := mkw 0x921c7fff3aaffe52 0x0479ffff780fff00

def z543 : W := mkw 0x0003810872a00000 0x0000000078000000

def z544 : W := mkw 0x0018000400011e00 0x0400400000001f00

def z545 : W := mkw 0xda0000840813ab5b 0xff9fe84387ffffff

def z546 : W := mkw 0x308b427f11e11806 0x3898007f01f01807

def z547 : W := mkw 0x00144e9700036e00 0x0479ffff000fff00

def z548 : W := mkw 0xda00008c1893ab5b 0xffd5f07cf98fffff

def z549 : W := mkw 0x69007e73855855ad 0xffff7fff87f87fff

def z550 : W := mkw 0xda1843ff3ab3bf5b 0xffffffffffffffff

def z551 : W := mkw 0x0002810026600000 0x0002000006700000

def z552 : W := mkw 0x30a13008d98c80c6 0x3ac5b000f98f80c7

def z553 : W := mkw 0x308bff7ff7e11806 0x38fe3ffffff01807

def z554 : W := mkw 0x0003fc62c5400000 0x001e284387f00000

def z555 : W := mkw 0x8044ad80a60a60b0 0xc3272f80860860f8

def z556 : W := mkw 0xe9608100ef5081fd 0xfb860000fff000ff

def z557 : W := mkw 0x7989286e95d95daf 0xff9f687f87f87fff

def z558 : W := mkw 0xda03d7bd7ab3ab5b 0xffffffffffffffff

def z559 : W := mkw 0x001c5eb700076e00 0x0468dfbf0007e700

def z560 : W := mkw 0xca00039932b22319 0xc57e7ffffff06738

def z561 : W := mkw 0x30a3ff7bffe080c6 0x3afe3ffffff000c7

def z562 : W := mkw 0x691c28c6855f7fad 0xff9fe84387ffffff

def z563 : W := mkw 0x30a9306cd98d98c6 0x0040903c78078000

def z564 : W := mkw 0x0008102400050800 0x0040903c00078000

def z565 : W := mkw 0x00083866000d5c00 0x0459f87f000fff00

def z566 : W := mkw 0x69002040811855ad 0xff95604081887fff

def z567 : W := mkw 0xfb00294abff8d5ff 0xff9f6843fff87fff

def z568 : W := mkw 0xda64039d3abfebfb 0xffffffffffffffff

def z569 : W := mkw 0x0017fffbf7e26600 0x047e7ffffff06700

def z570 : W := mkw 0x0002ef53a7600000 0x003e2fc387f00000

def z571 : W := mkw 0x001cfff7e60f7e00 0x047ffffffe0fff00

def z572 : W := mkw 0x2089006001001004 0x0000000000000000

def z573 : W := mkw 0x30ab727fd9ed98c6 0x3addb07ff9ff98c7

def z574 : W := mkw 0x690020428158158d 0x3e9d604381f81fc7

def z575 : W := mkw 0x0014008000026600 0x0400400000006700

def z576 : W := mkw 0x30a9006cd98198c6 0x3a94007cf98018c7

def z577 : W := mkw 0x6902ef53a77855ad 0xffbf6fc387f87fff

def z578 : W := mkw 0xc80001802a12a159 0xffffffc3ffffffff

def z579 : W := mkw 0x69002800841855ad 0xff87680086087fff

def z580 : W := mkw 0x21002842854854a4 0x001e284387f00000

def z581 : W := mkw 0x6903ff7bf7f001ad 0xfbfe3ffffff000ff

def z582 : W := mkw 0x211c7c62854c54a4 0x0000000000000000

def z583 : W := mkw 0x00002842840854a0 0xc71f684386087ff8

def z584 : W := mkw 0xe960a942ef58d5fd 0xff9f6843fff87fff

def z585 : W := mkw 0x69186a7785595fad 0xff9f687f87f87fff

def z586 : W := mkw 0xb0ec0084080ff8f6 0xfb818000000ff8ff

def z587 : W := mkw 0x69146ed3855a77ad 0xffbf6fc387f87fff

def z588 : W := mkw 0x3089306cd1811806 0x38d4307cf9801807

def z589 : W := mkw 0x9200039d3aa3aa52 0x3af5b7fcf98f98c7

def z590 : W := mkw 0x807c7ef7080ffef0 0xc779ffff000ffff8

def z591 : W := mkw 0xda60839dfeb3abfb 0xffffffffffffffff

def z592 : W := mkw 0x20a93068d18c1084 0x0054307cf9800000

def z593 : W := mkw 0x7989006e11d11d0f 0x3c98407f01f01f07

def z594 : W := mkw 0x2103fc62c54854a4 0x0000000000000000

def z595 : W := mkw 0x691c0084001f7fad 0xff81c000000fffff

def z596 : W := mkw 0x001f7eff11ef7e00 0x0479ffff01ffff00

def z597 : W := mkw 0x4800029500132b09 0xffffffff87ffffff

def z598 : W := mkw 0x00008100e6000000 0x00060000fe000000

def z599 : W := mkw 0x00007e7300085400 0x04797fff00087f00

def z600 : W := mkw 0x806495806a0ee0f0 0xc3619780780fe0f8

def z601 : W := mkw 0xfb1c7fffbfffffff 0xffffffffffffffff

def z602 : W := mkw 0x0003fffff7e32a00 0x047fffffffffff00

def z603 : W := mkw 0x20a93064c10d1884 0x0051b07c000f9800

def z604 : W := mkw 0xda00039d3ab3ab5b 0xc56adfbf7e77e738

def z605 : W := mkw 0x690000000150010d 0x3880000001f00007

def z606 : W := mkw 0x8060a900ee08c0f0 0xc3072800fe0860f8

def z607 : W := mkw 0x8064b580ea0ea0d0 0x0265b780f80f80c0

def z608 : W := mkw 0xda00039d32b32b1b 0xfdba4fff07f07f3f

def z609 : W := mkw 0x805cfff7260f7e30 0xc57bffff060fff38

def z610 : W := mkw 0x79a9306ed9dd9dcf 0x3eddf07ff9ff9fc7

def z611 : W := mkw 0x79a1284addd8d5ef 0xff9f6843fff87fff

def z612 : W := mkw 0x00a9102040040000 0x0000000000000000

def z613 : W := mkw 0x00187e7700011e00 0x04787fff00001f00

def z614 : W := mkw 0xb0ecbd84ee0ff8f6 0xfbe7bf80fe0ff8ff

def z615 : W := mkw 0x0002421300600000 0x0008000300700000

def z616 : W := mkw 0x001c542000040000 0x0000000000000000

def z617 : W := mkw 0x00036a7b95e00000 0x001e287f87f00000

def z618 : W := mkw 0x0000284285485400 0x041f684387f87f00

def z619 : W := mkw 0x5a00021d18b18b4b 0x3eddf07ff9ff9fc7

def z620 : W := mkw 0xfaedbffdffbffbff 0xffffffffffffffff

def z621 : W := mkw 0x00283064c80d98c0 0x0255b07cf80f98c0

def z622 : W := mkw 0x8060bd00ee0080f0 0xc3663f80fe0000f8

def z623 : W := mkw 0x690008420550552d 0xfd9a484307f07f3f

def z624 : W := mkw 0x30a9006c198d98c6 0x3a91807c018f98c7

def z625 : W := mkw 0x001ffffff7e72a00 0x007ebffffff78000

def z626 : W := mkw 0x2000000000081084 0x3a810000000818c7

def z627 : W := mkw 0x8054cf9326026630 0xc52a4f8306006738

def z628 : W := mkw 0xb0e9b16cff8d98f6 0xfbd7b07cff8f98ff

def z629 : W := mkw 0x690000420150150d 0xff9f684387f87fff

def z630 : W := mkw 0x800003952a03aa50 0xc77ffffffe0ffff8

def z631 : W := mkw 0x10abff7fffe58842 0x007ebffffff78000

def z632 : W := mkw 0x806cbde4ee0ff8f0 0xc377bffcfe0ff8f8

def z633 : W := mkw 0x00003000c0000000 0x00443000f8000000

def z634 : W := mkw 0xda02cf9f3ef3ab5b 0xffffffffffffffff

def z635 : W := mkw 0xfb64bfdfffffffff 0xffffffffffffffff

def z636 : W := mkw 0x5a00021d10b10b0b 0xff9f687f87f87fff

def z637 : W := mkw 0x00040c8000026000 0x00200f8000006000

def z638 : W := mkw 0x3089306c118d1806 0x38d1b07c018f9807

def z639 : W := mkw 0x00038000c5400000 0x0000000000000000

def z640 : W := mkw 0x800003993aa2a050 0xc37fbfffffffe0f8

def z641 : W := mkw 0xda0003993ab2a35b 0xffae4f83fff067ff

def z642 : W := mkw 0x007cfc62c40c54a0 0x0000000000000000

def z643 : W := mkw 0x001c76f5000f3a00 0x0071b7fc000f9800

def z644 : W := mkw 0x2000284281085484 0x3e9d684381887fc7

def z645 : W := mkw 0x00147ef300026600 0x04787fff00006700

def z646 : W := mkw 0x20a10000c1000084 0x0000000000000000

def z647 : W := mkw 0x80643080c80ee0f0 0xc345b000f80fe0f8

def z648 : W := mkw 0x0018423500010a00 0x0000003c00000000

def z649 : W := mkw 0x79abff7ffffdddef 0xffffffffffffffff

def z650 : W := mkw 0x001c4ef700037e00 0x04384fff00007f00

def z651 : W := mkw 0x00186a7700095e00 0x0419687f00087f00

def z652 : W := mkw 0x0003000811e00000 0x0000000001f00000

def z653 : W := mkw 0x2164bc42c54c54a4 0x0000000000000000

def z654 : W := mkw 0x6901386ad5d855ad 0xffdf787ffff87fff

def z655 : W := mkw 0x8044858022022010 0x0020078000000000

def z656 : W := mkw 0x00003000000c0000 0x0041b000000f8000

def z657 : W := mkw 0x0008006400011800 0x0010007c00001800

def z658 : W := mkw 0x69000042015855ad 0xff99404301f87fff

def z659 : W := mkw 0x30a13068d98080c6 0x3ad4307cf98000c7

def z660 : W := mkw 0x49144e9304526729 0xc52a4f8306706738

def z661 : W := mkw 0x80648d80ee02e0f0 0xc3260f80fe0060f8

def z662 : W := mkw 0x79bd7effdddfffef 0xffffffffffffffff

def z663 : W := mkw 0x00200000c80080c0 0x02040000f80000c0

def z664 : W := mkw 0x0000bc00c4000000 0x0000000000000000

def z665 : W := mkw 0x80648d802e0ee0f0 0xc3238f80060fe0f8

def z666 : W := mkw 0xfba93bffffffffff 0xffffffffffffffff

def z667 : W := mkw 0xda00018c3ab3ab5b 0xff87c000ffffffff

def z668 : W := mkw 0x8064bd80ee06a050 0x0066bf80fe078000

def z669 : W := mkw 0x0000bd42e7400000 0x007e3fc3fff00000

def z670 : W := mkw 0xda03839dfff3ab5b 0xffffffffffffffff

def z671 : W := mkw 0x0000284285400000 0x0000000000000000

def z672 : W := mkw 0x10a9306cd9858842 0x0054b07cf9878000

def z673 : W := mkw 0x00002800840840a0 0x0000000000000000

def z674 : W := mkw 0x69000802045855ad 0xff8b480306787fff

def z675 : W := mkw 0x807fffffffeffef0 0xc77ffffffffffff8

def z676 : W := mkw 0x00013060c1000000 0x0000000000000000

def z677 : W := mkw 0x3081000811800006 0x3880000001800007

def z678 : W := mkw 0x21000000000854a4 0x0000000000000000

def z679 : W := mkw 0xe9640080081ef5fd 0xff81c000000fffff

def z680 : W := mkw 0x00000000000840a0 0xc3010000000860f8

def z681 : W := mkw 0x690028420158550d 0x3c99684301f87f07

def z682 : W := mkw 0x0004bd80e60e6000 0x0067bf80fe0fe000

def z683 : W := mkw 0x691c7ef7001f7fad 0xfff9ffff000fffff

def z684 : W := mkw 0x0002ff13e6600000 0x006e3f83fe700000

def z685 : W := mkw 0x806428808c0ee0f0 0xc307a800860fe0f8

def z686 : W := mkw 0x00243c80c80ee0c0 0x0265bf80f80fe0c0

def z687 : W := mkw 0xda043f9d3abfeb5b 0xffffffffffffffff

def z688 : W := mkw 0x4900000004500129 0xc102000006700038

def z689 : W := mkw 0x6903a94af7f855ad 0xff9f6843fff87fff

def z690 : W := mkw 0x6918427701511f0d 0x3c98407f01f01f07

def z691 : W := mkw 0x491c7ef7045f7f29 0xc57bffff067fff38

def z692 : W := mkw 0x8044008000026030 0xc100000000006038

def z693 : W := mkw 0x2000204081081084 0x0000000000000000

def z694 : W := mkw 0x0000306000000000 0x0050307c00000000

def z695 : W := mkw 0x30a9bd6cff8d98c6 0x3af7bffcff8f98c7

def z696 : W := mkw 0xe967fffbfffef5fd 0xffffffffffffffff

def z697 : W := mkw 0x001c30e4000f7e00 0x0451f07c000fff00

def z698 : W := mkw 0x0010421300000600 0x0408400300000700

def z699 : W := mkw 0x4900284204585529 0xc51b684306787f38

def z700 : W := mkw 0xda7cfffffebffffb 0xffffffffffffffff

def z701 : W := mkw 0x8064fff3ee0ee0f0 0xc37fbffffe0fe0f8

def z702 : W := mkw 0x00010008d1800000 0x00040000f9800000

def z703 : W := mkw 0x00200000080c80c0 0x02018000000f80c0

def z704 : W := mkw 0xda0001883ab2a15b 0xfbe7bf80ffffe0ff

def z705 : W := mkw 0x806081006a008050 0x0000000078000000

def z706 : W := mkw 0x001c3c84000f7e00 0x0461ff80000fff00

def z707 : W := mkw 0x69002800855841ad 0xff9f684387f87fff

def z708 : W := mkw 0x30e9b06cdd8d98e6 0x3ad5b07cf98f98c7

def z709 : W := mkw 0x0000031932a00000 0x047f7ffffff87f00

def z710 : W := mkw 0x4900000000104529 0xff9f684387f87fff

def z711 : W := mkw 0x2103ff7bf7e854a4 0x047f7ffffff87f00

def z712 : W := mkw 0x201c7ef7850f7ea4 0xffffffff878fffff

def z713 : W := mkw 0x30aacf172e6d98c6 0x3aab8f83067f98c7

def z714 : W := mkw 0x0002431b32e00000 0x007e3ffffff00000

def z715 : W := mkw 0x00017f7bf3a00000 0x007e3ffffff00000

def z716 : W := mkw 0xfb640084081fffff 0xff81c000000fffff

def z717 : W := mkw 0x806495806a06a050 0xc3669780fe0780f8

def z718 : W := mkw 0x0003ff7bf7e00000 0x3aff3ffffff818c7

def z719 : W := mkw 0x8043ff7bf7e00030 0xc17e3ffffff00038

def z720 : W := mkw 0xa164bdc2ef4ef4f4 0xc77fffc3fe0ffff8

def z721 : W := mkw 0x001c2ad7000f7e00 0x0479ffff000fff00

def z722 : W := mkw 0x00037e7bd1e00000 0x007c3ffff9f00000

def z723 : W := mkw 0x800001802a02a050 0xc1629f807e07e038

def z724 : W := mkw 0x8064bd82ee4ee0f0 0xc36fbf83fe7fe0f8

def z725 : W := mkw 0x680000000018118d 0xff9f684387f87fff

def z726 : W := mkw 0xca00039122322319 0xc53b6fc306787f38

def z727 : W := mkw 0x0003d73972a00000 0x006a1fbf7e700000

def z728 : W := mkw 0x217cfef7c54f7ea4 0x0479ffff000fff00

def z729 : W := mkw 0xca44039122326339 0xc52a4f8306706738

def z730 : W := mkw 0xdaa800840817ab5b 0xff81c000000fffff

def z731 : W := mkw 0x007ffef7c54f7ea0 0x0479ffff000fff00

def z732 : W := mkw 0x00040295000f6a00 0x0479ffff000fff00

def z733 : W := mkw 0x48000000841001a9 0xff9f684387f87fff

def z734 : W := mkw 0x4900000200500509 0xff9f684387f87fff

def z735 : W := mkw 0x1028306cd88d98c2 0x3ad5b07cf98f98c7

def z736 : W := mkw 0x79bc0084081fffef 0xff81c000000fffff

def z737 : W := mkw 0x0003df3b76e00000 0x007e3ffffff00000

def z738 : W := mkw 0x8064bd80ee0ee0f0 0xc37fbfc3ffffe0f8

def z739 : W := mkw 0x001c7ef7000f7e00 0x0478d7ff00079f00

def z740 : W := mkw 0xe9638108fff081fd 0xfb860000fff000ff

def z741 : W := mkw 0x20002359b3a81084 0x3aff3ffffff818c7

def z742 : W := mkw 0x6903d73972b855ad 0xffe157bc78087fff

def z743 : W := mkw 0xb0cd8dec37837836 0xf9b20ffc0780783f

def z744 : W := mkw 0xeaa933f1e33e339d 0xc52a4f8306706738

def z745 : W := mkw 0x7aa9327dd1bd1b8f 0x3c98407f01f01f07

def z746 : W := mkw 0x0067ff7bf7ec40a0 0xc37f3ffffff860f8

def z747 : W := mkw 0x69000042855855ad 0xff9f404387f87fff

def z748 : W := mkw 0x30a9306cd98d98c6 0x3eddf87ff98fffc7

def z749 : W := mkw 0x806495806a06a0f0 0xc3609780780780f8

def z750 : W := mkw 0xca00039122322319 0xc72f6f83867867f8

def z751 : W := mkw 0x69002842001855ad 0xff9f684387f87fff

def z752 : W := mkw 0x2003ff7bf7e850a4 0xfbff3ffffff878ff

def z753 : W := mkw 0x001c56b500072a00 0x0478d7ff00079f00

def z754 : W := mkw 0x30a9006c198d98c6 0x3ad5b07cf98f98c7

def z755 : W := mkw 0x0000031932a00000 0x006a1fbf7e700000

def z756 : W := mkw 0x920113bd7aa3aa52 0x006097bc78078000

def z757 : W := mkw 0x2103ff7bf7e854a4 0xc37f3ffffff860f8

def z758 : W := mkw 0x80edbda0ee0ee0f0 0xc367bf80fe0fe0f8

def z759 : W := mkw 0x8065bde0ef0ee0f0 0xc367bf80fe0fe0f8

def z760 : W := mkw 0x00087e77000d5c00 0x0479ffff000fff00

def z761 : W := mkw 0x0003831972a00000 0x007e3ffffff00000

def z762 : W := mkw 0x2167ff7bf7ec54a4 0x007e3ffffff00000

def z763 : W := mkw 0xda1c7d6a3abcd55b 0xfb860000fff000ff

def z764 : W := mkw 0x001842b500032a00 0x0479ffff000fff00

def z765 : W := mkw 0x30a9000cd98d98c6 0x3ad5b07cf98f98c7

def z766 : W := mkw 0x2009306cd18d1884 0x3ad5b07cf98f98c7

def z767 : W := mkw 0x69642842855c55ad 0xff9f684387f87fff

def z768 : W := mkw 0x8078c377ee019ef0 0xc71e407ffe001ff8

def z769 : W := mkw 0x0001bd6af7c00000 0x007e3ffffff00000

def z770 : W := mkw 0xfaa38108fff081df 0xfb860000fff000ff

def z771 : W := mkw 0xda0028848c1bebfb 0xff87e800860fffff

def z772 : W := mkw 0x0014029500036e00 0x0479ffff000fff00

def z773 : W := mkw 0x1021306cd98d88c2 0x3ad5b07cf98f98c7

def z774 : W := mkw 0x8064bd80ee0ef4f0 0xc767ff80fe0ffff8

def z775 : W := mkw 0x80200180ea02a0d0 0xc367bf80fe0fe0f8

def z776 : W := mkw 0x001f818cf7ef7e00 0x0407c000ffffff00

def z777 : W := mkw 0x1003fc6eddc18842 0x3ad5b07cf98f98c7

def z778 : W := mkw 0x8044bd802e0ee070 0xc367bf80fe0fe0f8

def z779 : W := mkw 0xc80003993ab2a159 0xffffffffffffffff

def z780 : W := mkw 0x800095806a02a050 0xc367bf80fe0fe0f8

def z781 : W := mkw 0x921843bd3aa3aa52 0x006097bc78078000

def z782 : W := mkw 0xda6000840813abfb 0xff81c000000fffff

def z783 : W := mkw 0x0003cf7bf7e00000 0x003e0ffffff00000

def z784 : W := mkw 0x4900000004500129 0xff9f684387f87fff

def z785 : W := mkw 0x0003ff7bf7e854a0 0xc77f7ffffff87ff8

def z786 : W := mkw 0x0003437b33e00000 0x007817ff79f00000

def z787 : W := mkw 0xda03fce6cd53ab5b 0xff81c000000fffff

def z788 : W := mkw 0x0002c71932a00000 0x007e3ffffff00000

def z789 : W := mkw 0x4800284200100109 0xff9f684387f87fff

def z790 : W := mkw 0x30bd306cd98ddcc6 0x3ad5b07cf98f98c7

def z791 : W := mkw 0x0003df7b77e00000 0x007a1fff7ff00000

def z792 : W := mkw 0x0003d77b73e00000 0x007e3ffffff00000

def z793 : W := mkw 0x31a9386eddcddce6 0x3eddf87ff98fffc7

def z794 : W := mkw 0x0003737bf3e00000 0x007e3ffffff00000

def z795 : W := mkw 0x001872f7000f3e00 0x0479ffff000fff00

def z796 : W := mkw 0x69a82842855c55ad 0xff9f684387f87fff

def z797 : W := mkw 0x80448d802e02e070 0xc1629f807e07e038

def z798 : W := mkw 0x10a9102c58858842 0x3ac1903c780f98c7

def z799 : W := mkw 0xa064bdc2ef0ef4f4 0xffffffc3ff8fffff

def z800 : W := mkw 0x00144e9700036e00 0x0468dfbf0007e700

def z801 : W := mkw 0x806001802a02a0f0 0xc367bf80fe0fe0f8

def z802 : W := mkw 0x30a9306cddcd98c6 0x3ad7b07cffff98c7

def z803 : W := mkw 0xda0001083ab0815b 0xfb872800fff860ff

def z804 : W := mkw 0xda64bc84cc1febfb 0xff81c000000fffff

def z805 : W := mkw 0x0000029500032a00 0x0461d7bc000fff00

def z806 : W := mkw 0x30a9102cd98d98c6 0x3ac5903cf98f98c7

def z807 : W := mkw 0x20abff7bf7ec1084 0x3aff3ffffff818c7

def z808 : W := mkw 0x211ffc62c54c54a4 0x0000000000000000

def z809 : W := mkw 0x921c7fff3aaffe52 0x006097bc78078000

def z810 : W := mkw 0xca02839126722319 0xc52a4f8306706738

def z811 : W := mkw 0x4803fc62c5500109 0xff9f684387f87fff

def z812 : W := mkw 0x804401802a02e070 0xc367bf80fe0fe0f8

def z813 : W := mkw 0x0003b379f7e00000 0x007e3ffffff00000

def z814 : W := mkw 0x691b427f11f11f0d 0x3c98407f01f01f07

def z815 : W := mkw 0x8064bd80ee0ee0f0 0xc3669780fe0780f8

def z816 : W := mkw 0x8064bdc2ee0ef4f0 0xc367bf80fe0fe0f8

def z817 : W := mkw 0x001c7ef7000f7e00 0x0461d7bc000fff00

def z818 : W := mkw 0xe97c0084081ffffd 0xff81c000000fffff

def z819 : W := mkw 0x0003d73972a00000 0x007817ff79f00000

def z820 : W := mkw 0x00000295000b7e00 0x0479ffff000fff00

def z821 : W := mkw 0x1000204c99818842 0x3ad5b07cf98f98c7

def z822 : W := mkw 0x30a9306c598d9846 0x38d1b07c798f9807

def z823 : W := mkw 0x69000042015855ad 0xff9f684387f87fff

def z824 : W := mkw 0xda6400840817ab5b 0xff81c000000fffff

def z825 : W := mkw 0xda000084081bff5b 0xff81c000000fffff

def z826 : W := mkw 0x30b9706ed98d9cc6 0x3ad5b07cf98f98c7

def z827 : W := mkw 0xfaa930e4c91fbbdf 0xff81c000000fffff

def z828 : W := mkw 0xfb0000840813abff 0xff81c000000fffff

def z829 : W := mkw 0x0003bf19f7e00000 0x007e3ffffff00000

def z830 : W := mkw 0x5a18021d10b11f0b 0x3c98407f01f01f07

def z831 : W := mkw 0x80008d802e02a050 0xc367bf80fe0fe0f8

def z832 : W := mkw 0x69000042855015ad 0xff9f684387f87fff

def z833 : W := mkw 0x00010319f3a00000 0x007e3ffffff00000

def z834 : W := mkw 0xcb448f9326726739 0xc52a4f8306706738

def z835 : W := mkw 0x691c56b585572bad 0xfbe697bc87f780ff

def z836 : W := mkw 0x30a9306cd98d98c6 0x3adfb87fffff98c7

def z837 : W := mkw 0x4800000000185509 0xff9f684387f87fff

def z838 : W := mkw 0x211c7ef7854f7ea4 0xc77fffff860ffff8

def z839 : W := mkw 0x21002ad7854b7ea4 0x0479ffff000fff00

def z840 : W := mkw 0x8164bd82ee4ee4f0 0xc367bf80fe0fe0f8

def z841 : W := mkw 0xda0001083ab0815b 0xfb9e2843fff000ff

def z842 : W := mkw 0x3089306cd9819846 0x3ad5b07cf98f98c7

def z843 : W := mkw 0x921c039d3aa7aa52 0x006097bc78078000

def z844 : W := mkw 0x0003ff7bf7e84000 0x007f3ffffff86000

def z845 : W := mkw 0x0003ff39f7e00000 0x00663fbcfff00000

def z846 : W := mkw 0x001c7eb5000f7e00 0x0461ffbc000fff00

def z847 : W := mkw 0x00002a95000b6a00 0x0479ffff000fff00

def z848 : W := mkw 0xc954cf9326526739 0xc52a4f8306706738

def z849 : W := mkw 0x001c76f7000f3e00 0x0479f7ff000f9f00

def z850 : W := mkw 0x8067fda0ee0ee0f0 0xc367bf80fe0fe0f8

def z851 : W := mkw 0x0067ff7bf7e40000 0x007e3ffffff00000

def z852 : W := mkw 0xca40839126322339 0xc52a4f8306706738

def z853 : W := mkw 0x30a9386eddcdd8e6 0xfbdfb87ffffff8ff

def z854 : W := mkw 0xca002b91a63a63b9 0xc72f6f83867867f8

def z855 : W := mkw 0x001c56b5000f7e00 0x0479ffff000fff00

def z856 : W := mkw 0x00047ef7000f6a00 0x0479ffff000fff00

def z857 : W := mkw 0x31a9386eddcddce6 0x3adfb87fffff98c7

def z858 : W := mkw 0x3000000c998188c6 0x3ad5b07cf98f98c7

def z859 : W := mkw 0x001c7ef7854f7e00 0x0479ffff000fff00

def z860 : W := mkw 0x4800004201500109 0xff9f684387f87fff

def z861 : W := mkw 0x806742fb19eee0f0 0xc319807f01ffe0f8

def z862 : W := mkw 0xca10439322322719 0xc52a4f8306706738

def z863 : W := mkw 0x21abff7bf7ec54a4 0x007e3ffffff00000

def z864 : W := mkw 0x20fdfef7c50f7ea4 0x0479ffff000fff00

def z865 : W := mkw 0x2103ff7bf7e000a4 0x007e3ffffff00000

def z866 : W := mkw 0x3089006c19819846 0x38d0907c79879807

def z867 : W := mkw 0x5a89023d10b10b0b 0x3c98407f01f01f07

def z868 : W := mkw 0xf9e18108ffd081ff 0xfb860000fff000ff

def z869 : W := mkw 0x30a9306ed9cd98c6 0x3addb07ff9ff98c7

def z870 : W := mkw 0x001c56b500076e00 0x0460d7bc0007e700

def z871 : W := mkw 0x30a9386edd8ddce6 0xffdff87fff8fffff

def z872 : W := mkw 0x8064fde2ee0ee0f0 0xc367bf80fe0fe0f8

def z873 : W := mkw 0x001c4ef7000f7e00 0x0439cfff000fff00

def z874 : W := mkw 0x69000842055855ad 0xff9b484307f87fff

def z875 : W := mkw 0x481c7c62001c5509 0xff9f684387f87fff

def z876 : W := mkw 0x0003f779f3a00000 0x007e3ffffff00000

def z877 : W := mkw 0x30ab706ed9cd98c6 0x3ad5b07cf98f98c7

def z878 : W := mkw 0x9202c79d3aa3aa52 0x006097bc78078000

def z879 : W := mkw 0x1001102c58818842 0x3ad5b07cf98f98c7

def z880 : W := mkw 0x00002b19b6a840a0 0xc37f3ffffff860f8

def z881 : W := mkw 0x0064bf19f6ac40a0 0x007e3ffffff00000

def z882 : W := mkw 0x011c7ef7044f7e20 0x0479ffff000fff00

def z883 : W := mkw 0x5a00021d10b10b0b 0x3e9d607f81f81fc7

def z884 : W := mkw 0x8000bd80ee0ae0f0 0xc367bf80fe0fe0f8

def z885 : W := mkw 0x0003d73972a00000 0x006617bcfff00000

def z886 : W := mkw 0x001c7ef7000f7ea0 0xc779ffff000ffff8

def z887 : W := mkw 0xda0000840813ab5b 0xff99e843000fffff

def z888 : W := mkw 0xcb00039126722339 0xc52a4f8306706738

def z889 : W := mkw 0x5a00021d10b10b0b 0x0408403f00700700

def z890 : W := mkw 0x00047ef3000e7400 0x0479ffff000fff00

def z891 : W := mkw 0x001c5ef700077e00 0x0478dfff0007ff00

def z892 : W := mkw 0x80002180aa0aa0d0 0xc367bf80fe0fe0f8

def z893 : W := mkw 0xb3002bdfbfebfef6 0x006097bc78078000

def z894 : W := mkw 0x1000280c9c89c8e2 0xfbd7b87cff8ff8ff

def z895 : W := mkw 0x001c7ef7000f7e00 0xc77fffff860ffff8

def z896 : W := mkw 0x00147ef700036e00 0x0479ffff000fff00

def z897 : W := mkw 0x0010429700032e00 0x0479ffff000fff00

def z898 : W := mkw 0x5a64be1dd4bd4bab 0x3c98407f01f01f07

def z899 : W := mkw 0x48002842841855a9 0xff9f684387f87fff

def z900 : W := mkw 0x0001037933a00000 0x007e3ffffff00000

def z901 : W := mkw 0x30edb46cd98d98c6 0x3ad5b07cf98f98c7

def z902 : W := mkw 0x0003ff7bf7e80080 0x027f3ffffff800c0

def z903 : W := mkw 0x0003d73976e00000 0x006217bc7e700000

def z904 : W := mkw 0x001ffef7c54f7e00 0x047fffff87ffff00

def z905 : W := mkw 0x30abf46cd98d98c6 0x3ad5b07cf98f98c7

def z906 : W := mkw 0x0000031932a00000 0x007817ff79f00000

def z907 : W := mkw 0x31a9306ed9cd9cc6 0x3ad5b07cf98f98c7

def z908 : W := mkw 0xda6001083ab081fb 0xfb860000fff000ff

def z909 : W := mkw 0x30a97c6ed98d98c6 0x3ad5b07cf98f98c7

def z910 : W := mkw 0x0002ff73e6600000 0x007e3ffffe700000

def z911 : W := mkw 0x30a1000cd98188c6 0x3ac4903cf98780c7

def z912 : W := mkw 0x69002040855811ad 0xff9f684387f87fff

def z913 : W := mkw 0x0000971972a00000 0x007e3ffffff00000

def z914 : W := mkw 0xa0edbde0ef0ef0f4 0xfbf7bfc0ff8ff8ff

def z915 : W := mkw 0x000bff7bf7ec1000 0x007e3ffffff00000

def z916 : W := mkw 0x00003319f2a00000 0x007e3ffffff00000

def z917 : W := mkw 0xcb02cf9326726739 0xc52a4f8306706738

def z918 : W := mkw 0x80008180ee02a050 0xc367bf80fe0fe0f8

def z919 : W := mkw 0x5a01027d11b10b0b 0x3c98407f01f01f07

def z920 : W := mkw 0x806495806e06a070 0xc16297807e078038

def z921 : W := mkw 0x30bd7c6ed98ddcc6 0x3eddf87ff98fffc7

def z922 : W := mkw 0x0013ff7bf7e00600 0x047e7ffffff00700

def z923 : W := mkw 0xca44879122322319 0xc52a4f8306706738

def z924 : W := mkw 0x2003ff7bf7e85484 0x3eff7ffffff87fc7

def z925 : W := mkw 0x10a9306c588d9842 0x3ad5b07cf98f98c7

def z926 : W := mkw 0xda64bd08febcc1fb 0xfb860000fff000ff

def z927 : W := mkw 0x201c7ef7010f7e04 0x3cf9ffff018fff07

def z928 : W := mkw 0x30a9306cd98d98c6 0x3ac1903c780f98c7

def z929 : W := mkw 0xa164bd80ee0ef4f4 0xc367bf80fe0fe0f8

def z930 : W := mkw 0x59a9182e5cd5cd6b 0xc54ad83f7e77e738

def z931 : W := mkw 0x8064b580ea0ea0d0 0xc367bf80fe0fe0f8

def z932 : W := mkw 0xca00039122322319 0xc520478000006738

def z933 : W := mkw 0x5a18423d10b10b0b 0x3c98407f01f01f07

def z934 : W := mkw 0x001c56b500072a00 0x0468dfbf0007e700

def z935 : W := mkw 0x0002cf1b36e00000 0x006a1fbf7e700000

def z936 : W := mkw 0x8064bd80ee0ee0f0 0xc1629f807e07e038

def z937 : W := mkw 0x0063ff7bf7e000a0 0x007e3ffffff00000

def z938 : W := mkw 0x69007c62855855ad 0xff9f684387f87fff

def z939 : W := mkw 0x804081802e02a070 0xc367bf80fe0fe0f8

def z940 : W := mkw 0x2003ff7bf7e01004 0x38fe3ffffff01807

def z941 : W := mkw 0x007c7ef7000f7ea0 0x0479ffff000fff00

def z942 : W := mkw 0xca02439322722319 0xc52a4f8306706738

def z943 : W := mkw 0xfb0001083ab081ff 0xfb860000fff000ff

def z944 : W := mkw 0xfaa93168fbbc91df 0xfb860000fff000ff

def z945 : W := mkw 0x800029802a0ae050 0xc367bf80fe0fe0f8

def z946 : W := mkw 0x00abff7bf7e40000 0x007e3ffffff00000

def z947 : W := mkw 0x00243c80cc0ee0e0 0xc367bf80fe0fe0f8

def z948 : W := mkw 0x0007ff7bf7ec4000 0x007e3ffffff00000

def z949 : W := mkw 0x0047ff7bf7e04020 0x007e3ffffff00000

def z950 : W := mkw 0x001c0295000f7e00 0x0461d7bc000fff00

def z951 : W := mkw 0xca000b9322326719 0xc52a4f8306706738

def z952 : W := mkw 0x0000ff73e7400000 0x007e3ffffff00000

def z953 : W := mkw 0x001c7ef700072a00 0x0479ffff000fff00

def z954 : W := mkw 0xa164bdc2ef4ef4f4 0xc37fbfc3ffffe0f8

def z955 : W := mkw 0x30b54e9bd982e6c6 0x3eac4f83f98067c7

def z956 : W := mkw 0x001c4ef700037e00 0x0479ffff000fff00

def z957 : W := mkw 0x000032f500032a00 0x0479ffff000fff00

def z958 : W := mkw 0x5a08027d10b11b0b 0x3c98407f01f01f07

def z959 : W := mkw 0x802001802a0ea0d0 0xc367bf80fe0fe0f8

def z960 : W := mkw 0xe96495c26b56b55d 0x3cf8d7c379f79f07

def z961 : W := mkw 0x001c7ef7854f7ea0 0xc77fffff87fffff8

def z962 : W := mkw 0x9214479d3aa3aa52 0x006097bc78078000

def z963 : W := mkw 0x211c7ef7854f7ea4 0x047fffff87ffff00

def z964 : W := mkw 0x4900284204585529 0xff9f684387f87fff

def z965 : W := mkw 0x000002d700033e00 0x0479ffff000fff00

def z966 : W := mkw 0x30a9102c588d98c6 0x3ad5b07cf98f98c7

def z967 : W := mkw 0x4800280000184109 0xff9f684387f87fff

def z968 : W := mkw 0x800001802a0ae0f0 0xc367bf80fe0fe0f8

def z969 : W := mkw 0x49002802845845a9 0xff9f684387f87fff

def z970 : W := mkw 0xa064bd80ee0ef0f4 0xfbe7bf80fe0ff8ff

def z971 : W := mkw 0x0003d739f7e00000 0x007e3ffffff00000

def z972 : W := mkw 0x69003c42855855ad 0xffff7fc387f87fff

def z973 : W := mkw 0x20213068d98c90c4 0x3ad5b07cf98f98c7

def z974 : W := mkw 0x800001802a02a050 0xc77fffc3fe0ffff8

def z975 : W := mkw 0x31bd7c6eddcddce6 0x3ad5b07cf98f98c7

def z976 : W := mkw 0x00083af7000f7e00 0x0479ffff000fff00

def z977 : W := mkw 0x8064bd806a0ee050 0xc367bf80fe0fe0f8

def z978 : W := mkw 0x0000337932a00000 0x007e3ffffff00000

def z979 : W := mkw 0x0000ff7bf6a00000 0x007e3ffffff00000

def z980 : W := mkw 0xca00039122322319 0x0428478300700700

def z981 : W := mkw 0x69edbc62c55c55ad 0xff9f684387f87fff

def z982 : W := mkw 0x00002ad700032a00 0x0479ffff000fff00

def z983 : W := mkw 0xcb144f9326726739 0xc52a4f8306706738

def z984 : W := mkw 0xa164bdc2ef4ef4f4 0xfbf7bfc0ff8ff8ff

def z985 : W := mkw 0x20a93379f3ac1084 0x007e3ffffff00000

def z986 : W := mkw 0x5a03fe7fd5f10b0b 0x3c98407f01f01f07

def z987 : W := mkw 0xda1400840813ef5b 0xff81c000000fffff

def z988 : W := mkw 0xca03fff3e7722319 0xc52a4f8306706738

def z989 : W := mkw 0x30a9306cd98d98c6 0x3ac4903cf98780c7

def z990 : W := mkw 0x80643c80c80ee0f0 0xc365bf80f80fe0f8

def z991 : W := mkw 0x806495806a0ee0f0 0xc367bf80fe0fe0f8

def z992 : W := mkw 0x30a9306cd98d98c6 0xfbd7b87cff8ff8ff

def z993 : W := mkw 0x691ffc62c55c55ad 0xff9f684387f87fff

def z994 : W := mkw 0x8064bd80ef4ee0f0 0xc367bf80ffffe0f8

def z995 : W := mkw 0xca02c79122322319 0xc52a4f8306706738

def z996 : W := mkw 0x0014469500032a00 0x0479ffff000fff00

def z997 : W := mkw 0x5a03021d11f10b0b 0x3c98407f01f01f07

def z998 : W := mkw 0x0003cf1bf7e00000 0x007e3ffffff00000

def z999 : W := mkw 0xda200084081fabdb 0xff81c000000fffff

def z1000 : W := mkw 0x1000000c18818842 0x3ac1903c780f98c7

def z1001 : W := mkw 0x801c7de22a0ef450 0xc367bf80fe0fe0f8

def z1002 : W := mkw 0x211fff7bf7ec54a4 0x007e3ffffff00000

def z1003 : W := mkw 0x800029c2af42a050 0xc37fbfc3ffffe0f8

def z1004 : W := mkw 0x00002b5b32a00000 0x007e3ffffff00000

def z1005 : W := mkw 0x30bffc6eddcddcc6 0x3ad5b07cf98f98c7

def z1006 : W := mkw 0x8064bd806a0ee0f0 0xc361bf80780fe0f8

def z1007 : W := mkw 0x6903a842c55855ad 0xff9f684387f87fff

def z1008 : W := mkw 0x92a8039d3aa7aa52 0x006097bc78078000

def z1009 : W := mkw 0x20283064c90d98c4 0x3ad5b07cf98f98c7

def z1010 : W := mkw 0xda002908beb8c1fb 0xfb872800fff860ff

def z1011 : W := mkw 0x0003ff7bf7e00000 0x006a1fbf7e700000

def z1012 : W := mkw 0x1000300cd8818842 0x3ad5b07cf98f98c7

def z1013 : W := mkw 0x9264039d3aa7aa52 0x006097bc78078000

def z1014 : W := mkw 0xfaa000840813abdf 0xff81c000000fffff

def z1015 : W := mkw 0x0003ff7bf7e00000 0x007817ff79f00000

def z1016 : W := mkw 0x7a81021d11b10b0f 0x3c98407f01f01f07

def z1017 : W := mkw 0xda0001083ab0815b 0x3880000079f00007

def z1018 : W := mkw 0xd800018c3a93a95b 0xffffffffffffffff

def z1019 : W := mkw 0x2167fc62c54c54a4 0x0000000000000000

def z1020 : W := mkw 0xfba80084081fffff 0xff81c000000fffff

def z1021 : W := mkw 0x80648d802e0ee0f0 0xc367bf80fe0fe0f8

def z1022 : W := mkw 0x5a00025f11f10b0b 0x3c98407f01f01f07

def z1023 : W := mkw 0xa00021c0ab0ab0d4 0xfbf7bfc0ff8ff8ff

def z1024 : W := mkw 0x30a9006cd98d98c6 0x3a95807cf98f98c7

def z1025 : W := mkw 0x3081000c19818846 0x3ad5b07cf98f98c7

def z1026 : W := mkw 0x1020100c58858842 0x3ad5b07cf98f98c7

def z1027 : W := mkw 0x920813bd3aa7aa52 0x006097bc78078000

def z1028 : W := mkw 0x30a9386eddcddcc6 0x3edff87fffffffc7

def z1029 : W := mkw 0x20bd7ef7c10f7e84 0x3efdffff818fffc7

def z1030 : W := mkw 0x30a9386cd98dd8c6 0x3ad5b87cf98ff8c7

def z1031 : W := mkw 0x2103ff7bf7e854a4 0x3aff3ffffff818c7

def z1032 : W := mkw 0x80649d806e0ee0f0 0xc3639f807e0fe0f8

def z1033 : W := mkw 0x001f7ef7014f7e00 0x0479ffff000fff00

def z1034 : W := mkw 0x5800029d1893ab4b 0xffffffffffffffff

def z1035 : W := mkw 0x211c7ef7854f7ea4 0x3efdffff818fffc7

def z1036 : W := mkw 0x0003ff7bf7e00000 0x047f7ffffff87f00

def z1037 : W := mkw 0x69036862855855ad 0xff9f684387f87fff

def z1038 : W := mkw 0x920343bd3aa3aa52 0x006097bc78078000

def z1039 : W := mkw 0x5a1c7e7f10bd5f0b 0x3c98407f01f01f07

def z1040 : W := mkw 0x001c3e95000f7e00 0x0479ffff000fff00

def z1041 : W := mkw 0x69003862855855ad 0xffdf787f87f87fff

def z1042 : W := mkw 0x4900284285504529 0xff9f684387f87fff

def z1043 : W := mkw 0xda080084081fbb5b 0xff81c000000fffff

def z1044 : W := mkw 0x00002a95840b6aa0 0xc77fffff860ffff8

def z1045 : W := mkw 0x0003cf7b37e00000 0x007e3ffffff00000

def z1046 : W := mkw 0x001d7ef7c10f7e00 0x0479ffff000fff00

def z1047 : W := mkw 0xca14479122322319 0xc52a4f8306706738

def z1048 : W := mkw 0xa0e5bd80ef0ee0f4 0xc367bf80fe0fe0f8

def z1049 : W := mkw 0x69186862855855ad 0xff9f684387f87fff

def z1050 : W := mkw 0x00080295000f3a00 0x0479ffff000fff00

def z1051 : W := mkw 0x000c3ef5000f7a00 0x0479ffff000fff00

def z1052 : W := mkw 0x007fff7bf7ec54a0 0x007e3ffffff00000

def z1053 : W := mkw 0x30a9306c588d98c6 0x3ad1b07c780f98c7

def z1054 : W := mkw 0x5a00021d10b10b0b 0x3c80403c00001f07

def z1055 : W := mkw 0x0002ff1bf6e00000 0x007e3ffffff00000

def z1056 : W := mkw 0xb0e9306cd98d98f6 0xfbd5b07cf98f98ff

def z1057 : W := mkw 0xda638108fff081fb 0xfb860000fff000ff

def z1058 : W := mkw 0x30a8000c188d98c6 0x3ac1903c780f98c7

def z1059 : W := mkw 0x001c56f7000f7e00 0x0479d7ff000fff00

def z1060 : W := mkw 0xfb608108fff081ff 0xfb860000fff000ff

def z1061 : W := mkw 0x92abd7bd7aa7aa52 0x006097bc78078000

def z1062 : W := mkw 0x4800004200101509 0xff9f684387f87fff

def z1063 : W := mkw 0xfa8800840813bb5f 0xff81c000000fffff

def z1064 : W := mkw 0x800001802a02a050 0xfbf7bfc0ff8ff8ff

def z1065 : W := mkw 0x0003df3bf7e00000 0x006e1fbffff00000

def z1066 : W := mkw 0x0003d77bf7e00000 0x007e17fffff00000

def z1067 : W := mkw 0x001fff7bf7e40000 0x007e3ffffff00000

def z1068 : W := mkw 0x48002842855841a9 0xff9f684387f87fff

def z1069 : W := mkw 0x0000029500032a00 0x0478d7ff00079f00

def z1070 : W := mkw 0x8064b580ee0ea0f0 0xc367b780fe0f80f8

def z1071 : W := mkw 0x0003ff7bf7e01400 0x047e7ffffff01f00

def z1072 : W := mkw 0x001c56f700073e00 0x0479ffff000fff00

def z1073 : W := mkw 0x001c56b700072e00 0x0468d7bf00078700

def z1074 : W := mkw 0xca00039122322319 0xc53e6fc387f06738

def z1075 : W := mkw 0x0003d73b72e00000 0x006817bf78700000

def z1076 : W := mkw 0x30a1306cd98188c6 0x3ad5b07cf98f98c7

def z1077 : W := mkw 0x30a9386cdd8dd8e6 0x3ad5b07cf98f98c7

def z1078 : W := mkw 0x00017e7bd5c00000 0x007e3ffffff00000

def z1079 : W := mkw 0x00000b1b36e00000 0x007e3ffffff00000

def z1080 : W := mkw 0x806401802a0ee0f0 0xc3619780780fe0f8

def z1081 : W := mkw 0x1008102c18858842 0x3ad5b07cf98f98c7

def z1082 : W := mkw 0x00008319f6a00000 0x007e3ffffff00000

def z1083 : W := mkw 0x001c7ef7000f7e00 0x3efdffff818fffc7

def z1084 : W := mkw 0x3089306cd18d1806 0x38d5b07cf98f9807

def z1085 : W := mkw 0x805c7ef7000f7e30 0xc579ffff000fff38

def z1086 : W := mkw 0x007cfef7c40f7ea0 0xc77fffff860ffff8

def z1087 : W := mkw 0x0003d73973e00000 0x006017bc79f00000

def z1088 : W := mkw 0xda4081083eb0817b 0xfb860000fff000ff

def z1089 : W := mkw 0x007cfef7400f7e00 0x0479ffff000fff00

def z1090 : W := mkw 0x8064bd80ee0ee0f0 0xc77fffc3fe0ffff8

def z1091 : W := mkw 0x80002980ae02a050 0xc367bf80fe0fe0f8

def z1092 : W := mkw 0x1001000cd9818842 0x3ad5b07cf98f98c7

def z1093 : W := mkw 0x201c7ef7854f7e84 0x3effffff87ffffc7

def z1094 : W := mkw 0x69083862855c55ad 0xff9f684387f87fff

def z1095 : W := mkw 0x0018029500033e00 0x0479ffff000fff00

def z1096 : W := mkw 0xda00294abff0815b 0xfb9e2843fff000ff

def z1097 : W := mkw 0xa064bd80ef0ee0f4 0xfbe7bf80ff8fe0ff

def z1098 : W := mkw 0x7a00025d11b11b0f 0x3c98407f01f01f07

def z1099 : W := mkw 0xf9ec0084081ffdff 0xff81c000000fffff

def z1100 : W := mkw 0x1064bc0cdc8dc8e2 0x3ad5b07cf98f98c7

def z1101 : W := mkw 0x001842f700033e00 0x0478d7ff00079f00

def z1102 : W := mkw 0x8064bde0ee0ee0f0 0xc377bffcfe0fe0f8

def z1103 : W := mkw 0xfb0000840813bf5f 0xff81c000000fffff

def z1104 : W := mkw 0x30a9306cd98588c6 0x3ad4b07cf98780c7

def z1105 : W := mkw 0x80648180ee0ee0f0 0xc367bf80fe0fe0f8

def z1106 : W := mkw 0x00003295000f2a00 0x0479ffff000fff00

def z1107 : W := mkw 0x0020bd00ee0cc0e0 0xc367bf80fe0fe0f8

def z1108 : W := mkw 0x20bfff7bf7ec5484 0x007e3ffffff00000

def z1109 : W := mkw 0x30fdfc6edd8ddce6 0x3ad5b07cf98f98c7

def z1110 : W := mkw 0x1000204c18899842 0x3ad5b07cf98f98c7

def z1111 : W := mkw 0x80000180ae02a0f0 0xc367bf80fe0fe0f8

def z1112 : W := mkw 0x000042f700032a00 0x0479ffff000fff00

def z1113 : W := mkw 0x69003842855c55ad 0xffdff84387ffffff

def z1114 : W := mkw 0x68a93060c11c118d 0xff9f684387f87fff

def z1115 : W := mkw 0x30a1300cd98d88c6 0x3ad5b07cf98f98c7

def z1116 : W := mkw 0x8060bd00ee0c80f0 0xc367bf80fe0f80f8

def z1117 : W := mkw 0x001c7ef7840f7e00 0x047fffff860fff00

def z1118 : W := mkw 0xfaa001083ab081df 0xfb860000fff000ff

def z1119 : W := mkw 0x7a99427f11b11f0f 0x3c98407f01f01f07

def z1120 : W := mkw 0x8064bdc2ee0ee0f0 0xc37fbfc3fe0fe0f8

def z1121 : W := mkw 0x8060bd80ee02a0f0 0xc367bf80fe0fe0f8

def z1122 : W := mkw 0x00004e9700032a00 0x0479ffff000fff00

def z1123 : W := mkw 0x48000000001841a9 0xff9f684387f87fff

def z1124 : W := mkw 0x001bff7bf7e01400 0x007e3ffffff00000

def z1125 : W := mkw 0x21bd7c62c54c54a4 0x0000000000000000

def z1126 : W := mkw 0x7b00021d11f10b0f 0x3c98407f01f01f07

def z1127 : W := mkw 0xda1800840813bf5b 0xff81c000000fffff

def z1128 : W := mkw 0x8044bd80ee02e070 0xc367bf80fe0fe0f8

def z1129 : W := mkw 0x0002ff7b36e00000 0x007e3ffffff00000

def z1130 : W := mkw 0x30a9006cd98198c6 0x3ad5b07cf98f98c7

def z1131 : W := mkw 0x10a9102c58858842 0x3ac4903cf98780c7

def z1132 : W := mkw 0x1089002c18818842 0x3ad5b07cf98f98c7

def z1133 : W := mkw 0x0000437b32a00000 0x007e3ffffff00000

def z1134 : W := mkw 0xda7c0084081ffffb 0xff81c000000fffff

def z1135 : W := mkw 0xda0000840813ab5b 0xff95e040818fffff

def z1136 : W := mkw 0x690008420550552d 0xff9f684387f87fff

def z1137 : W := mkw 0xda6081087ab0815b 0xfb860000fff000ff

def z1138 : W := mkw 0x807ffde2ef4ef4f0 0xc367bf80fe0fe0f8

def z1139 : W := mkw 0x0000035b33e00000 0x007e3ffffff00000

def z1140 : W := mkw 0xca040f9122326319 0xc52a4f8306706738

def z1141 : W := mkw 0x92bd57bd7aa7aa52 0x006097bc78078000

def z1142 : W := mkw 0x80649580ee06a0f0 0xc367bf80fe0fe0f8

def z1143 : W := mkw 0x0003f77bf3e00000 0x007c37fff9f00000

def z1144 : W := mkw 0x69000802855045ad 0xff9f684387f87fff

def z1145 : W := mkw 0x920057bd3aa3aa52 0x006097bc78078000

def z1146 : W := mkw 0xcb00039322722719 0xc52a4f8306706738

def z1147 : W := mkw 0x3000000c188998c6 0x3ad5b07cf98f98c7

def z1148 : W := mkw 0x3020304cd98d98c6 0x3ad5b07cf98f98c7

def z1149 : W := mkw 0x001c7ef7014f7e00 0x0479ffff01ffff00

def z1150 : W := mkw 0x806495806a06a050 0xc1629f807e07e038

def z1151 : W := mkw 0x69000842855055ad 0xff9e484387f07fff

def z1152 : W := mkw 0x4800204000181109 0xff9f684387f87fff

def z1153 : W := mkw 0x80243d80ea0ee0d0 0xc367bf80fe0fe0f8

def z1154 : W := mkw 0x1000300c188d8842 0x3ad5b07cf98f98c7

def z1155 : W := mkw 0x1000000c18818842 0x3adfb87fffff98c7

def z1156 : W := mkw 0x00040e9500036a00 0x0479ffff000fff00

def z1157 : W := mkw 0x4800200080180189 0xff9f684387f87fff

def z1158 : W := mkw 0xdb0000840813ef7b 0xff81c000000fffff

def z1159 : W := mkw 0x800009802e02e070 0xc367bf80fe0fe0f8

def z1160 : W := mkw 0x69013862c55855ad 0xff9f684387f87fff

def z1161 : W := mkw 0x001fff7bf7ec5400 0x047f7ffffff87f00

def z1162 : W := mkw 0x0017ff7bf7e04400 0x007e3ffffff00000

def z1163 : W := mkw 0x8064bd80ee0ee0f0 0xc3619780780fe0f8

def z1164 : W := mkw 0x20a932f5c10f3a84 0x0479ffff000fff00

def z1165 : W := mkw 0x00008f1936a00000 0x007e3ffffff00000

def z1166 : W := mkw 0x001c56b500072a00 0x0461d7bc000fff00

def z1167 : W := mkw 0x30effc6eddcdd8e6 0x3ad5b07cf98f98c7

def z1168 : W := mkw 0xa0fdfde2ef0ef4f4 0xc367bf80fe0fe0f8

def z1169 : W := mkw 0xda0000840813ab5b 0xff87e800860fffff

def z1170 : W := mkw 0x6902ec42855855ad 0xff9f684387f87fff

def z1171 : W := mkw 0x001c7ef7000f7e00 0x047fffff87ffff00

def z1172 : W := mkw 0x30a83064c80d98c6 0x3ad5b07cf80f98c7

def z1173 : W := mkw 0xa164bd80ef4ee0f4 0xc367bf80fe0fe0f8

def z1174 : W := mkw 0x0103ff7bf7e04420 0x007e3ffffff00000

def z1175 : W := mkw 0x209d7ef7010f7e04 0x0479ffff000fff00

def z1176 : W := mkw 0x30a93c6cd98d98c6 0x3af5bffcf98f98c7

def z1177 : W := mkw 0x80643d802a0ee0f0 0xc367bf80fe0fe0f8

def z1178 : W := mkw 0x001e7ef7006f7e00 0x0479ffff007fff00

def z1179 : W := mkw 0x00087ef7000f3a00 0x0479ffff000fff00

def z1180 : W := mkw 0x4800284285585509 0xff9f684387f87fff

def z1181 : W := mkw 0x00043ed7000f7e00 0x0479ffff000fff00

def z1182 : W := mkw 0xda0000840813ab5b 0xc500c0000007e738

def z1183 : W := mkw 0x806495806a06e070 0xc16097807807e038

def z1184 : W := mkw 0x31abfc6eddcddce6 0x3ad5b07cf98f98c7

def z1185 : W := mkw 0x0000029500032a00 0x0468dfbf0007e700

def z1186 : W := mkw 0x00007f7bb7e00000 0x007e3ffffff00000

def z1187 : W := mkw 0x00bd7ef7400f7e00 0x0479ffff000fff00

def z1188 : W := mkw 0x7a8b427f11f11b0f 0x3c98407f01f01f07

def z1189 : W := mkw 0x0003ff7bf7ec0000 0x007fbfffffff8000

def z1190 : W := mkw 0x806401802a06a050 0xc367bf80fe0fe0f8

def z1191 : W := mkw 0x9244879d3aa3aa52 0x006097bc78078000

def z1192 : W := mkw 0x807cfde2ee0ef4f0 0xc77fffc3fe0ffff8

def z1193 : W := mkw 0x9204179d3aa7aa52 0x006097bc78078000

def z1194 : W := mkw 0x1008000c188d9842 0x3ad5b07cf98f98c7

def z1195 : W := mkw 0x8064bd80ee0ee0f0 0xfbf7bfc0ff8ff8ff

def z1196 : W := mkw 0x8064bdc2ef4ef4f0 0xc77fffc3fffffff8

def z1197 : W := mkw 0x3008306c998d98c6 0x3ad5b07cf98f98c7

def z1198 : W := mkw 0xfa000108bbb081df 0xfb860000fff000ff

def z1199 : W := mkw 0x001c7ef7840f7ea0 0x0479ffff000fff00

def z1200 : W := mkw 0x1000284e9dc18842 0x3adfb87fffff98c7

def z1201 : W := mkw 0xca000b9326722319 0xc52a4f8306706738

def z1202 : W := mkw 0x30a9386cdd8d98c6 0x3ad7b87cff8f98c7

def z1203 : W := mkw 0xda1c7ce6081fff5b 0xff81c000000fffff

def z1204 : W := mkw 0x927cd7bd7aa7aa52 0x006097bc78078000

def z1205 : W := mkw 0x69002040811855ad 0xff9f684387f87fff

def z1206 : W := mkw 0x00187ef700033e00 0x0479ffff000fff00

def z1207 : W := mkw 0xda4400840813eb7b 0xff81c000000fffff

def z1208 : W := mkw 0x0003ff39f6a00000 0x007e3ffffff00000

def z1209 : W := mkw 0xfa0020c4891bbbdf 0xff95e040818fffff

def z1210 : W := mkw 0x5a10421f10b10f0b 0x3c98407f01f01f07

def z1211 : W := mkw 0x00002359b3a00000 0x007e3ffffff00000

def z1212 : W := mkw 0x217cfc62c54c54a4 0x0000000000000000

def z1213 : W := mkw 0x0000031932a00000 0x006617bcfff00000

def z1214 : W := mkw 0x21bd7ef7c54f7ea4 0x0479ffff000fff00

def z1215 : W := mkw 0x10a9302cd88d88c2 0x3ad5b07cf98f98c7

def z1216 : W := mkw 0x00002b5b32a85400 0x047f7ffffff87f00

def z1217 : W := mkw 0x69003842c55855ad 0xffdf7843fff87fff

def z1218 : W := mkw 0x7b18427f11f11f0f 0x3c98407f01f01f07

def z1219 : W := mkw 0x30a0000c188188c6 0x3ad5b07cf98f98c7

def z1220 : W := mkw 0xfa8101083bb0815f 0xfb860000fff000ff

def z1221 : W := mkw 0x000022d5000b3a00 0x0479ffff000fff00

def z1222 : W := mkw 0x001c7eb5000f6a00 0x0479ffff000fff00

def z1223 : W := mkw 0xa0effde2ef4ef0f4 0xc367bf80fe0fe0f8

def z1224 : W := mkw 0x5a00025f10b11f0b 0x3c98407f01f01f07

def z1225 : W := mkw 0x8064bdc0ee0ef0f0 0xc377bfc0fe0ff8f8

def z1226 : W := mkw 0x5a00021d10b10b0b 0x3880003c01f00007

def z1227 : W := mkw 0x0002831936e00000 0x007e3ffffff00000

def z1228 : W := mkw 0x806cbde0ee0ef0f0 0xc367bf80fe0fe0f8

def z1229 : W := mkw 0x0001bf79f7a00000 0x007e3ffffff00000

def z1230 : W := mkw 0x690020428158158d 0xff9f684387f87fff

def z1231 : W := mkw 0x92a1039d7aa3aa52 0x006097bc78078000

def z1232 : W := mkw 0xda0001083ab0815b 0xfb972040fff818ff

def z1233 : W := mkw 0x80643180ea0ee0f0 0xc367bf80fe0fe0f8

def z1234 : W := mkw 0x4800204081100109 0xff9f684387f87fff

def z1235 : W := mkw 0x3089206c998998c6 0x3ad5b07cf98f98c7

def z1236 : W := mkw 0x30a9106c59859846 0x3ad5b07cf98f98c7

def z1237 : W := mkw 0x691c2842855c55ad 0xff9f684387f87fff

def z1238 : W := mkw 0xca008f9126322319 0xc52a4f8306706738

def z1239 : W := mkw 0x798b427f11f11d0f 0x3c98407f01f01f07

def z1240 : W := mkw 0x0003ff7b73e00000 0x00783fff79f00000

def z1241 : W := mkw 0x00038319f7e00000 0x006617bcfff00000

def z1242 : W := mkw 0x8067fde2ef4ee0f0 0xc37fbfc3ffffe0f8

def z1243 : W := mkw 0x9203ffffffe3aa52 0x006097bc78078000

def z1244 : W := mkw 0xfae18108ffb081ff 0xfb860000fff000ff

def z1245 : W := mkw 0x7a00225d91b91b8f 0x3e9d607f81f81fc7

def z1246 : W := mkw 0x8020bd80ee0ea0d0 0xc367bf80fe0fe0f8

def z1247 : W := mkw 0xfb0028c68d5bffff 0xff81c000000fffff

def z1248 : W := mkw 0x30ad3c6cd98dd8c6 0x3ad5b07cf98f98c7

def z1249 : W := mkw 0x00037f7b33e00000 0x007e3ffffff00000

def z1250 : W := mkw 0x8066bd80ee6ee0f0 0xc367bf80fe7fe0f8

def z1251 : W := mkw 0xda1c00840817ab5b 0xff81c000000fffff

def z1252 : W := mkw 0x30edbc6cdd8dd8e6 0xfbd7b87cff8ff8ff

def z1253 : W := mkw 0x0000031932a00000 0xc37f3ffffff860f8

def z1254 : W := mkw 0x80649d80ee06e0f0 0xc3669f80fe07e0f8

def z1255 : W := mkw 0xa17cfde2ef4ef4f4 0xc367bf80fe0fe0f8

def z1256 : W := mkw 0x30a9386ed98d98c6 0x3addb87ff98f98c7

def z1257 : W := mkw 0x8004bd80ee0ee050 0xc367bf80fe0fe0f8

def z1258 : W := mkw 0xeb002bd3a77a77bd 0xc52a4f8306706738

def z1259 : W := mkw 0x31a9386eddcddce6 0xfbd7b87cff8ff8ff

def z1260 : W := mkw 0x001c5eb7000f7e00 0x0469dfbf000fff00

def z1261 : W := mkw 0x001c56b500073e00 0x0460d7bc00079f00

def z1262 : W := mkw 0x00146ed7000b7e00 0x0479ffff000fff00

def z1263 : W := mkw 0x5a00021d10b10b0b 0x3c99687f01f87f07

def z1264 : W := mkw 0x800001802a02a050 0xc3619780780fe0f8

def z1265 : W := mkw 0x30a9102c588588c6 0x3ac0903c780780c7

def z1266 : W := mkw 0x10a8000c18858842 0x3ad5b07cf98f98c7

def z1267 : W := mkw 0x6900bc42c55855ad 0xff9f684387f87fff

def z1268 : W := mkw 0x30abfc6eddcd98c6 0x3adfb87fffff98c7

def z1269 : W := mkw 0x0004169500072a00 0x0479ffff000fff00

def z1270 : W := mkw 0x001c76f5000f3a00 0x0479ffff000fff00

def z1271 : W := mkw 0x80642980ae0ee0f0 0xc367bf80fe0fe0f8

def z1272 : W := mkw 0x20bffef7c54f7e84 0x0479ffff000fff00

def z1273 : W := mkw 0x0000031932a00000 0x3aff3ffffff818c7

def z1274 : W := mkw 0xda0001083ab0815b 0xc10200007e700038

def z1275 : W := mkw 0x5a03423d10b10b0b 0x3c98407f01f01f07

def z1276 : W := mkw 0x1020000cd88188c2 0x3ad5b07cf98f98c7

def z1277 : W := mkw 0x921fd7bd7aa7aa52 0x006097bc78078000

def z1278 : W := mkw 0x00000319b7e00000 0x007e3ffffff00000

def z1279 : W := mkw 0x5b00021f10f10f0b 0x3c98407f01f01f07

def z1280 : W := mkw 0xa10029c2af4af4f4 0xc367bf80fe0fe0f8

def z1281 : W := mkw 0x00187e77000d1e00 0x0479ffff000f9f00

def z1282 : W := mkw 0x0003ff7bf7e00000 0x006617bcfff00000

def z1283 : W := mkw 0x001c3ce4000f7e00 0x0471fffc000fff00

def z1284 : W := mkw 0xca002bd3223a7719 0xc53b6fc306787f38

def z1285 : W := mkw 0x001c7ef7c00f7e00 0x047dfffff80fff00

def z1286 : W := mkw 0x30a9302cd98d88c6 0x3ac5b03cf98f80c7

def z1287 : W := mkw 0x208bff7bf7e01004 0x007e3ffffff00000

def z1288 : W := mkw 0x806495806a06a050 0xc3619780780fe0f8

def z1289 : W := mkw 0x0003ff7bf7e04400 0x047e7ffffff06700

def z1290 : W := mkw 0x0003ff7bf7e840a0 0x007e3ffffff00000

def z1291 : W := mkw 0x9260839d7aa3aa52 0x006097bc78078000

def z1292 : W := mkw 0x9220139d7aa7aa52 0x006097bc78078000

def z1293 : W := mkw 0x0000029500032a00 0x047fffff87ffff00

def z1294 : W := mkw 0x4864bc00c41c41a9 0xff9f684387f87fff

def z1295 : W := mkw 0x69000802855855ad 0xff8f480387f87fff

def z1296 : W := mkw 0x0000029500032a00 0x3efdffff818fffc7

def z1297 : W := mkw 0xfba10108fff081ff 0xfb860000fff000ff

def z1298 : W := mkw 0x001c7ef7044f7e00 0x047bffff067fff00

def z1299 : W := mkw 0x1000000c18818842 0x3ac4903cf98780c7

def z1300 : W := mkw 0xfa000084081bbbdf 0xff81c000000fffff

def z1301 : W := mkw 0x001c7ef7810f7e00 0x047dffff818fff00

def z1302 : W := mkw 0x5a00427f10b10b0b 0x3c98407f01f01f07

def z1303 : W := mkw 0x8044bd80e60e6030 0xc167bf80fe0fe038

def z1304 : W := mkw 0x680000400110110d 0xff9f684387f87fff

def z1305 : W := mkw 0x5a1b427f11f11f0b 0x3c98407f01f01f07

def z1306 : W := mkw 0x001c029500072a00 0x0479ffff000fff00

def z1307 : W := mkw 0x30a9306cd98d98c6 0x38d0907c79879807

def z1308 : W := mkw 0x001efef7044f7e00 0x0479ffff000fff00

def z1309 : W := mkw 0x680000008110018d 0xff9f684387f87fff

def z1310 : W := mkw 0x1000284e1889dc42 0x3eddf87ff98fffc7

def z1311 : W := mkw 0x2003ff7bf7e81084 0x007e3ffffff00000

def z1312 : W := mkw 0x0003ff3bf6e00000 0x006e3fbffe700000

def z1313 : W := mkw 0x21edbc62c54c54a4 0x0000000000000000

def z1314 : W := mkw 0x800401802a0ee050 0xc367bf80fe0fe0f8

def z1315 : W := mkw 0x10a9102c58858842 0x38d0907c79879807

def z1316 : W := mkw 0x21abfc62c54c54a4 0x0000000000000000

def z1317 : W := mkw 0xda0028c6081bff5b 0xff99e843000fffff

def z1318 : W := mkw 0x30a9306cd9859846 0x38d4b07cf9879807

def z1319 : W := mkw 0x30ed306cd98dd8e6 0x3ad5b07cf98f98c7

def z1320 : W := mkw 0x8064b580ea0ee0f0 0xc365b780f80fe0f8

def z1321 : W := mkw 0x00003e9500032a00 0x0479ffff000fff00

def z1322 : W := mkw 0x80608180ee02a0f0 0xc3669780fe0780f8

def z1323 : W := mkw 0x69203842c55c55ad 0xff9f684387f87fff

def z1324 : W := mkw 0x00147e97000f6e00 0x0479ffff000fff00

def z1325 : W := mkw 0x30ab306cd9ed98c6 0x3ad5b07cf9ff98c7

def z1326 : W := mkw 0x0003f779f7e00000 0x007637fcfff00000

def z1327 : W := mkw 0x0003ab5bf7e00000 0x007e3ffffff00000

def z1328 : W := mkw 0xca00039122322319 0xc122078006700038

def z1329 : W := mkw 0xfabc0084081fffdf 0xff81c000000fffff

def z1330 : W := mkw 0x69bd7c62c55c55ad 0xff9f684387f87fff

def z1331 : W := mkw 0x201c7ef7810f7e84 0x0479ffff000fff00

def z1332 : W := mkw 0x928903bd3aa3aa52 0x006097bc78078000

def z1333 : W := mkw 0x001cfef7c40f7e00 0x0479ffff000fff00

def z1334 : W := mkw 0xda200108fab081db 0xfb860000fff000ff

def z1335 : W := mkw 0x0023ff7bf7ec0080 0x007e3ffffff00000

def z1336 : W := mkw 0x80003d802a02a050 0xc367bf80fe0fe0f8

def z1337 : W := mkw 0x9264bf9dfeafeaf2 0x006097bc78078000

def z1338 : W := mkw 0x8074bd80ee0ee6f0 0xc767ff80fe0fe7f8

def z1339 : W := mkw 0x30a9106c598d98c6 0x3ad1907c798f98c7

def z1340 : W := mkw 0x30a9306cd98dd8e6 0xfbd5b07cf98ff8ff

def z1341 : W := mkw 0x001c7f7b32ac5400 0x007e3ffffff00000

def z1342 : W := mkw 0x80648d80ee02e0f0 0xc367bf80fe0fe0f8

def z1343 : W := mkw 0x8060b180ee0ea0f0 0xc367bf80fe0fe0f8

def z1344 : W := mkw 0x31a9306cd98ddce6 0x3ad5b07cf98f98c7

def z1345 : W := mkw 0x69a12842c55855ad 0xff9f684387f87fff

def z1346 : W := mkw 0x00003f1932a00000 0x007e3ffffff00000

def z1347 : W := mkw 0x3089306c198d9846 0x3ad5b07cf98f98c7

def z1348 : W := mkw 0xa064bdc2ef4ef0f4 0xfbffbfc3fffff8ff

def z1349 : W := mkw 0x0002ef5bb7e00000 0x007e3ffffff00000

def z1350 : W := mkw 0x0003433932a00000 0x007e3ffffff00000

def z1351 : W := mkw 0xfb00294abff8d5ff 0xfb860000fff000ff

def z1352 : W := mkw 0x003c7ef7c00f7e80 0x0479ffff000fff00

def z1353 : W := mkw 0x211c7ef7000f7ea4 0x0479ffff000fff00

def z1354 : W := mkw 0xda0000840813ab5b 0x3c80c00000079f07

def z1355 : W := mkw 0x0003031933e00000 0x007e3ffffff00000

def z1356 : W := mkw 0xca004f9322322319 0xc52a4f8306706738

def z1357 : W := mkw 0x8064bdc0ef0ee0f0 0xc377bfc0ff8fe0f8

def z1358 : W := mkw 0x804485802a02a050 0xc367bf80fe0fe0f8

def z1359 : W := mkw 0x800415802a06a050 0xc367bf80fe0fe0f8

def z1360 : W := mkw 0x7b002a5f95f95faf 0x3c98407f01f01f07

def z1361 : W := mkw 0x80649580ee0ee0f0 0xc3679780fe0fe0f8

def z1362 : W := mkw 0xb2a933fdfbafbad6 0x006097bc78078000

def z1363 : W := mkw 0x4800080200104509 0xff9f684387f87fff

def z1364 : W := mkw 0x92ed97bd7aa7aa52 0x006097bc78078000

def z1365 : W := mkw 0x7b00021d10b11f0f 0x3c98407f01f01f07

def z1366 : W := mkw 0x3001306cd98998c6 0x3ad5b07cf98f98c7

def z1367 : W := mkw 0x0003ff7bf7e00000 0xc37f3ffffff860f8

def z1368 : W := mkw 0x8064bd80ee06e070 0xc166bf80fe07e038

def z1369 : W := mkw 0x00002ad785432a00 0x047fffff87ffff00

def z1370 : W := mkw 0xdaa101087ab0815b 0xfb860000fff000ff

def z1371 : W := mkw 0x690000000150010d 0xff9f684387f87fff

def z1372 : W := mkw 0x30a9306ed98d9cc6 0x3eddf07ff98f9fc7

def z1373 : W := mkw 0x30a8204c998d98c6 0x3ad5b07cf98f98c7

def z1374 : W := mkw 0x4916cf9326726729 0xc52a4f8306706738

def z1375 : W := mkw 0x9203839d7aa3aa52 0x006097bc78078000

def z1376 : W := mkw 0x001c4e97000f7e00 0x0479ffff000fff00

def z1377 : W := mkw 0x5800031d3ab1894b 0xffffffffffffffff

def z1378 : W := mkw 0x30a9302cd88d98c6 0x3ac5b03cf80f98c7

def z1379 : W := mkw 0x7b89027f11f11f0f 0x3c98407f01f01f07

def z1380 : W := mkw 0x00147ef3000e6600 0x0479ffff000fe700

def z1381 : W := mkw 0x6967fc62c55c55ad 0xff9f684387f87fff

def z1382 : W := mkw 0xca16cf9326726719 0xc52a4f8306706738

def z1383 : W := mkw 0x001c5eb700076e00 0x0479ffff000fff00

def z1384 : W := mkw 0x5a02421f10f10b0b 0x3c98407f01f01f07

def z1385 : W := mkw 0x30a9386ed98ddcc6 0x3ad5b07cf98f98c7

def z1386 : W := mkw 0x79a38108fff081ef 0xfb860000fff000ff

def z1387 : W := mkw 0xda040084081feb5b 0xff81c000000fffff

def z1388 : W := mkw 0x001c7ef7000f7e00 0x0468dfbf0007e700

def z1389 : W := mkw 0x0003ff7bf7e04020 0xc17e3ffffff06038

def z1390 : W := mkw 0x5a002a5f95f10b0b 0x3c9e687f87f01f07

def z1391 : W := mkw 0x1000200c988988c2 0x3ad5b07cf98f98c7

def z1392 : W := mkw 0x2003ff7bf7e00084 0x3afe3ffffff000c7

def z1393 : W := mkw 0x7999427f11d11f0f 0x3c98407f01f01f07

def z1394 : W := mkw 0x005cfef7040f7e20 0x0479ffff000fff00

def z1395 : W := mkw 0x201c7ef7000f7e84 0x3ef9ffff000fffc7

def z1396 : W := mkw 0x8067bd80ef4ee0f0 0xc367bf80fe0fe0f8

def z1397 : W := mkw 0x697cfc62c55c55ad 0xff9f684387f87fff

def z1398 : W := mkw 0xda0301083bf0815b 0xfb860000fff000ff

def z1399 : W := mkw 0xca1c7ff3223e7719 0xc52a4f8306706738

def z1400 : W := mkw 0x211c7ef7014f7e04 0x0479ffff000fff00

def z1401 : W := mkw 0x30a9102c59858846 0x38c0903c79878007

def z1402 : W := mkw 0xfb0001083bf0815f 0xfb860000fff000ff

def z1403 : W := mkw 0x69000802045855ad 0xff9f684387f87fff

def z1404 : W := mkw 0x69abfc62c55c55ad 0xff9f684387f87fff

def z1405 : W := mkw 0x001c42f7000f7e00 0x0479ffff000fff00

def z1406 : W := mkw 0x69002800841855ad 0xff9f684387f87fff

def z1407 : W := mkw 0x5a002a5f10b95f0b 0x3c99687f01f87f07

def z1408 : W := mkw 0x807cbd80ee0ef4f0 0xc367bf80fe0fe0f8

def z1409 : W := mkw 0x800001802a02a050 0xc37fbfc3ffffe0f8

def z1410 : W := mkw 0x1020000c188d88c2 0x3ad5b07cf98f98c7

def z1411 : W := mkw 0x1009306cd98d9842 0x3ad5b07cf98f98c7

def z1412 : W := mkw 0x4800080004104129 0xff9f684387f87fff

def z1413 : W := mkw 0x6960a842c55855ad 0xff9f684387f87fff

def z1414 : W := mkw 0xda000084081bebfb 0xff81c000000fffff

def z1415 : W := mkw 0x80003180ea02a050 0xc367bf80fe0fe0f8

def z1416 : W := mkw 0x2103ff7bf7e01404 0x007e3ffffff00000

def z1417 : W := mkw 0x001c7ef7800f7e80 0x067dffff800fffc0

def z1418 : W := mkw 0xa1edbde2ef4ef4f4 0xc367bf80fe0fe0f8

def z1419 : W := mkw 0x0000029500032a00 0xc77fffff860ffff8

def z1420 : W := mkw 0x3000004c19819846 0x3ad5b07cf98f98c7

def z1421 : W := mkw 0xca54cf9326326739 0xc52a4f8306706738

def z1422 : W := mkw 0x00036b7bb7e00000 0x007e3ffffff00000

def z1423 : W := mkw 0x80648d80ee0ee0f0 0xc3278f80fe0fe0f8

def z1424 : W := mkw 0x8003fde2ef42a050 0xc367bf80fe0fe0f8

def z1425 : W := mkw 0x8064bdc2ef4ee0f0 0xc367bf80fe0fe0f8

def z1426 : W := mkw 0x69002842855001ad 0xff9f684387f87fff

def z1427 : W := mkw 0x0064be95c40f6aa0 0x0479ffff000fff00

def z1428 : W := mkw 0x8074fd82ee0ee4f0 0xc367bf80fe0fe0f8

def z1429 : W := mkw 0x001c7ef7040f7e20 0xc57bffff060fff38

def z1430 : W := mkw 0x00000a9700036e00 0x0479ffff000fff00

def z1431 : W := mkw 0x9267d7bd7aa7aa52 0x006097bc78078000

def z1432 : W := mkw 0x5a00021d10b10b0b 0x3c9e687f87f01f07

def z1433 : W := mkw 0x31a9306cddcd98e6 0x3ad5b07cf98f98c7

def z1434 : W := mkw 0x4800080204500109 0xff9f684387f87fff

def z1435 : W := mkw 0x4800280084100109 0xff9f684387f87fff

def z1436 : W := mkw 0x10a1000c58818842 0x3ad5b07cf98f98c7

def z1437 : W := mkw 0x0003ff7bf7e000a0 0xc37e3ffffff000f8

def z1438 : W := mkw 0x101c7c6e188ddc42 0x3ad5b07cf98f98c7

def z1439 : W := mkw 0xda010108fbb0815b 0xfb860000fff000ff

def z1440 : W := mkw 0x8064bd80ee06a0f0 0xc366bf80fe0780f8

def z1441 : W := mkw 0xca64bf91e63e63b9 0xc52a4f8306706738

def z1442 : W := mkw 0x0003ff7bf7e85400 0x007e3ffffff00000

def z1443 : W := mkw 0xfa002148bbb891df 0xfb972040fff818ff

def z1444 : W := mkw 0x8044ad80ae0ae0f0 0xc367bf80fe0fe0f8

def z1445 : W := mkw 0xb0e4bd80ee0ee0f6 0xfbe7bf80fe0fe0ff

def z1446 : W := mkw 0x80043d80ae0ee0f0 0xc367bf80fe0fe0f8

def z1447 : W := mkw 0xc80003952a13ab59 0xffffffffffffffff

def z1448 : W := mkw 0x0004bd80e60e60a0 0xc367bf80fe0fe0f8

def z1449 : W := mkw 0x69146c42855855ad 0xff9f684387f87fff

def z1450 : W := mkw 0x20a3ff7bf7e00084 0x007e3ffffff00000

def z1451 : W := mkw 0x7b03427f11f11f0f 0x3c98407f01f01f07

def z1452 : W := mkw 0x000056b500032a00 0x0479ffff000fff00

def z1453 : W := mkw 0x0001133972a00000 0x007e3ffffff00000

def z1454 : W := mkw 0x0000bf5bf7e00000 0x007e3ffffff00000

def z1455 : W := mkw 0x20bc7ef7000f7e84 0x0479ffff000fff00

def z1456 : W := mkw 0x0003c37bf7e00000 0x007e3ffffff00000

def z1457 : W := mkw 0x000c3ce6000f7c00 0x0479ffff000fff00

def z1458 : W := mkw 0x7a88021d10b11b0f 0x3c98407f01f01f07

def z1459 : W := mkw 0x1000000c18818842 0x3eddf87ff98fffc7

def z1460 : W := mkw 0xfb038108fff081ff 0xfb860000fff000ff

def z1461 : W := mkw 0x807cfda0ee0ee0f0 0xc367bf80fe0fe0f8

def z1462 : W := mkw 0x69000000855855ad 0xff9f684387f87fff

def z1463 : W := mkw 0x680028428118558d 0xff9f684387f87fff

def z1464 : W := mkw 0x3088000c18819846 0x3ad5b07cf98f98c7

def z1465 : W := mkw 0x806081806a02a050 0xc367bf80fe0fe0f8

def z1466 : W := mkw 0x9200979d7aa3aa52 0x006097bc78078000

def z1467 : W := mkw 0x802011806a06a050 0xc367bf80fe0fe0f8

def z1468 : W := mkw 0xda0281083ef0815b 0xfb860000fff000ff

def z1469 : W := mkw 0x000802f500033a00 0x0479ffff000fff00

def z1470 : W := mkw 0x1000306c18818842 0x3ad5b07cf98f98c7

def z1471 : W := mkw 0x69000000001001ad 0xff9f684387f87fff

def z1472 : W := mkw 0x30a9106cd98598c6 0x3ad4907cf98798c7

def z1473 : W := mkw 0x30abb06cddcd98c6 0x3ad5b07cf98f98c7

def z1474 : W := mkw 0x0000573932a00000 0x007e3ffffff00000

def z1475 : W := mkw 0x0003ff7bf7e81000 0x007f3ffffff81800

def z1476 : W := mkw 0x30a9386eddcd98c6 0x3ad5b07cf98f98c7

def z1477 : W := mkw 0x69892862855855ad 0xff9f684387f87fff

def z1478 : W := mkw 0xda0000840813ab5b 0xfb808000000780ff

def z1479 : W := mkw 0x8064bd80ee06a050 0xc367bf80fe0fe0f8

def z1480 : W := mkw 0x69043c42855c55ad 0xff9f684387f87fff

def z1481 : W := mkw 0xca14039122326719 0xc52a4f8306706738

def z1482 : W := mkw 0xca46cf9326726339 0xc52a4f8306706738

def z1483 : W := mkw 0x3100284e9dc9dce6 0x3ad5b07cf98f98c7

def z1484 : W := mkw 0xa167fde2ef4ef4f4 0xc367bf80fe0fe0f8

def z1485 : W := mkw 0x10a9306cd9858842 0x3ad5b07cf98f98c7

def z1486 : W := mkw 0x30a9102c58859846 0x38c0903c78079807

def z1487 : W := mkw 0x0003bd68f7e00000 0x00763ffcfff00000

def z1488 : W := mkw 0x0003fef7c5432a00 0x0479ffff000fff00

def z1489 : W := mkw 0x8066fd82ee4ee0f0 0xc367bf80fe0fe0f8

def z1490 : W := mkw 0xcb00039122326739 0xc52a4f8306706738

def z1491 : W := mkw 0x30a9bc6cdd8d98c6 0x3ad5b07cf98f98c7

def z1492 : W := mkw 0x4800000085500109 0xff9f684387f87fff

def z1493 : W := mkw 0xa0ecbd80ee0ef0f4 0xc367bf80fe0fe0f8

def z1494 : W := mkw 0xda03fd6afff0815b 0xfb860000fff000ff

def z1495 : W := mkw 0x30b9306cd98d9ec6 0x3ed5f07cf98f9fc7

def z1496 : W := mkw 0xa064bdc0ef0ef0f4 0xc367bf80fe0fe0f8

def z1497 : W := mkw 0x20efff7bf7ec50a4 0x007e3ffffff00000

def z1498 : W := mkw 0x001c76f5000f7e00 0x0471f7fc000fff00

def z1499 : W := mkw 0x00004f1b32a00000 0x007e3ffffff00000

def z1500 : W := mkw 0x800029c22a0af450 0xc77fffc3fe0ffff8

def z1501 : W := mkw 0x30a9306cdd8d98e6 0xfbd7b07cff8f98ff

def z1502 : W := mkw 0x30a13068d98c80c6 0x3ad5b07cf98f80c7

def z1503 : W := mkw 0x001ffef7400f7e00 0x0479ffff000fff00

def z1504 : W := mkw 0x1000000c18818842 0x38d0907c79879807

def z1505 : W := mkw 0xdb0001083ef0817b 0xfb860000fff000ff

def z1506 : W := mkw 0x3083ff7bf7e00006 0x38fe3ffffff00007

def z1507 : W := mkw 0xca002bd3a7722319 0xc53e6fc387f06738

def z1508 : W := mkw 0x001c7eb7000f6e00 0x0469ffbf000fe700

def z1509 : W := mkw 0x4800039d32b32b09 0xffffffffffffffff

def z1510 : W := mkw 0x309c7ef7000f7e06 0x3cf9ffff000fff07

def z1511 : W := mkw 0xda008108feb0815b 0xfb860000fff000ff

def z1512 : W := mkw 0x8064bd806e0ee070 0xc163bf807e0fe038

def z1513 : W := mkw 0x68002840851851ad 0xff9f684387f87fff

def z1514 : W := mkw 0x690028420158550d 0xff9f684387f87fff

def z1515 : W := mkw 0x001c7ef700076e00 0x0478ffff0007e700

def z1516 : W := mkw 0x1008006c18819842 0x3ad5b07cf98f98c7

def z1517 : W := mkw 0x00002b19b6a00000 0x007e3ffffff00000

def z1518 : W := mkw 0xda000108beb081fb 0xfb860000fff000ff

def z1519 : W := mkw 0x30a9306cd98ddcc6 0x3ed5f07cf98fffc7

def z1520 : W := mkw 0x00013b7bf7e00000 0x007e3ffffff00000

def z1521 : W := mkw 0x21002b5bb7e854a4 0x007e3ffffff00000

def z1522 : W := mkw 0x690028428550150d 0xff9f684387f87fff

def z1523 : W := mkw 0xda0381087ab0815b 0xfb860000fff000ff

def z1524 : W := mkw 0xfb1c0084081fffff 0xff81c000000fffff

def z1525 : W := mkw 0x30a9102cd98588c6 0x3ad5b07cf98f98c7

def z1526 : W := mkw 0x0003ff7b72a00000 0x007e3ffffff00000

def z1527 : W := mkw 0x001c7ef700073e00 0x0478ffff00079f00

def z1528 : W := mkw 0x8064bd82ee0ee4f0 0xc76fff83fe0fe7f8

def z1529 : W := mkw 0xda000108bff0815b 0xfb860000fff000ff

def z1530 : W := mkw 0x00186af7000b7e00 0x0479ffff000fff00

def z1531 : W := mkw 0x1000000c18818842 0xfbd7b87cff8ff8ff

def z1532 : W := mkw 0x211ffef7c54f7ea4 0x0479ffff000fff00

def z1533 : W := mkw 0xa0a931e0eb0eb0d4 0xc367bf80fe0fe0f8

def z1534 : W := mkw 0x31edbc6eddcddce6 0x3ad5b07cf98f98c7

def z1535 : W := mkw 0x30a8306c188d98c6 0x3ad5b07cf98f98c7

def z1536 : W := mkw 0x0003ff7b76e00000 0x007a3fff7e700000

def z1537 : W := mkw 0x30bd746cd98d98c6 0x3ad5b07cf98f98c7

def z1538 : W := mkw 0x680028428558118d 0xff9f684387f87fff

def z1539 : W := mkw 0x000812b500072a00 0x0479ffff000fff00

def z1540 : W := mkw 0x80649d806e06e070 0xc367bf80fe0fe0f8

def z1541 : W := mkw 0xda0001083ab0815b 0xfb800000780000ff

def z1542 : W := mkw 0xc946cf9326726539 0xc52a4f8306706738

def z1543 : W := mkw 0x001c32f5000f7e00 0x0479ffff000fff00

def z1544 : W := mkw 0x30a1204cd98998c6 0x3ad5b07cf98f98c7

def z1545 : W := mkw 0x30a8300cd88d98c6 0x3ad5b07cf98f98c7

def z1546 : W := mkw 0xca000b9126326339 0xc52a4f8306706738

def z1547 : W := mkw 0xfaec0084081ffbff 0xff81c000000fffff

def z1548 : W := mkw 0x800001802a02a050 0xc3669780fe0780f8

def z1549 : W := mkw 0x1001006c19818842 0x3ad5b07cf98f98c7

def z1550 : W := mkw 0x8060a980ee0ae0f0 0xc367bf80fe0fe0f8

def z1551 : W := mkw 0x80203980ee0ee0f0 0xc367bf80fe0fe0f8

def z1552 : W := mkw 0x200022d5810b3a84 0x3efdffff818fffc7

def z1553 : W := mkw 0x00007ef7000b7e00 0x0479ffff000fff00

def z1554 : W := mkw 0x690000000010150d 0xff9f684387f87fff

def z1555 : W := mkw 0x6944ac42855855ad 0xff9f684387f87fff

def z1556 : W := mkw 0x800031802a0ea050 0xc367bf80fe0fe0f8

def z1557 : W := mkw 0x80040d802a02e050 0xc367bf80fe0fe0f8

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z7]),(0,[z8,z2,z3,z4,z9,z5,z6]),(0,[z8,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z10,z6]),(0,[z0,z2,z3,z4,z11,z5,z6])],[(0,[z0,z2,z3,z12,z4,z5,z6]),(0,[z0,z2,z3,z13,z4,z5,z6]),(0,[z0,z14,z2,z3,z4,z5,z6]),(0,[z0,z2,z15,z16,z4,z5,z6]),(0,[z0,z2,z3,z4,z17,z6,z18]),(0,[z0,z2,z19,z3,z4,z20,z6])],[(0,[z0,z2,z3,z21,z5,z22,z6]),(1,[z23,z0,z15,z4,z5,z6]),(1,[z24,z2,z3,z4,z5,z6]),(0,[z0,z2,z25,z3,z26,z4,z6])],[(0,[z27,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z28,z3,z4,z5,z6]),(0,[z29,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z30,z5,z6])],[(0,[z0,z2,z31,z3,z32,z5,z6]),(0,[z0,z2,z4,z5,z33,z6,z34])],[(0,[z35,z0,z2,z36,z4,z5,z6]),(1,[z0,z2,z19,z4,z5,z37]),(0,[z0,z2,z3,z32,z4,z5,z22])],[(0,[z8,z38,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z39,z4,z5,z6]),(0,[z0,z2,z15,z21,z4,z5,z6]),(0,[z0,z2,z3,z40,z4,z5,z6]),(0,[z0,z2,z3,z26,z4,z6,z41])],[(0,[z0,z2,z3,z26,z4,z42,z6]),(0,[z0,z2,z3,z4,z5,z6,z43])],[(0,[z8,z35,z2,z3,z4,z5,z6]),(1,[z23,z8,z3,z4,z5,z6]),(0,[z0,z2,z3,z32,z17,z5,z6]),(1,[z0,z2,z3,z44,z5,z6]),(1,[z0,z2,z3,z4,z45,z6])],[(0,[z46,z47,z2,z3,z4,z5,z6]),(0,[z48,z2,z3,z4,z5,z49,z6]),(0,[z0,z2,z3,z4,z5,z50,z6])],[(0,[z35,z51,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z45,z37,z6]),(0,[z0,z2,z3,z4,z5,z6,z52])],[(0,[z0,z2,z3,z4,z5,z53,z6]),(0,[z54,z55,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z56,z4,z5,z6])],[(0,[z57,z0,z47,z3,z4,z5,z6]),(0,[z0,z2,z58,z3,z4,z5,z6]),(0,[z59,z8,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z60,z6]),(0,[z0,z2,z61,z4,z5,z6,z62])],[(0,[z0,z2,z3,z63,z4,z5,z6]),(0,[z64,z0,z2,z3,z4,z5,z6]),(0,[z35,z65,z2,z3,z4,z5,z6]),(0,[z0,z66,z2,z15,z4,z5,z6]),(0,[z0,z2,z67,z3,z4,z5,z6]),(0,[z0,z2,z3,z68,z32,z5,z6])],[(0,[z0,z2,z69,z3,z4,z45,z6]),(0,[z70,z0,z2,z15,z4,z5,z6]),(0,[z23,z0,z2,z4,z5,z37,z6]),(0,[z0,z2,z3,z4,z71,z6,z62])],[(0,[z0,z2,z3,z72,z4,z5,z6]),(0,[z0,z2,z73,z4,z5,z37,z6]),(0,[z0,z2,z16,z3,z5,z22,z6]),(1,[z23,z0,z3,z32,z5,z6]),(0,[z0,z2,z3,z4,z5,z20,z6]),(0,[z0,z2,z3,z4,z5,z6,z18]),(0,[z0,z2,z74,z3,z4,z5,z6]),(0,[z0,z2,z75,z3,z4,z5,z6])]],
   [[(0,[z76,z0,z2,z4,z5,z37,z6]),(0,[z0,z77,z3,z4,z5,z78,z6]),(0,[z0,z2,z79,z3,z4,z5,z6]),(0,[z0,z2,z4,z17,z5,z37,z6]),(0,[z0,z2,z3,z26,z4,z80,z6])],[(0,[z54,z2,z3,z4,z5,z49,z6]),(0,[z0,z2,z15,z4,z5,z81,z6]),(0,[z0,z3,z32,z4,z5,z78,z6]),(0,[z0,z3,z26,z4,z5,z78,z6]),(1,[z0,z2,z82,z4,z5,z6])],[(0,[z0,z2,z3,z83,z4,z5,z6]),(0,[z0,z84,z2,z3,z4,z9,z6]),(0,[z0,z2,z3,z85,z26,z4,z6]),(0,[z0,z2,z3,z4,z45,z86,z6])],[(0,[z0,z2,z87,z3,z4,z5,z6]),(1,[z0,z14,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z22,z49,z6]),(0,[z0,z88,z2,z3,z26,z4,z6]),(0,[z89,z0,z2,z3,z5,z6,z18]),(0,[z0,z2,z90,z3,z4,z5,z6])],[(0,[z91,z0,z2,z15,z4,z5,z6])],[(0,[z8,z84,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z92])],[(0,[z57,z0,z2,z3,z4,z45,z6]),(0,[z0,z2,z3,z93,z4,z5,z6]),(0,[z0,z2,z4,z94,z5,z37,z6]),(0,[z0,z2,z3,z4,z5,z95,z6]),(0,[z0,z2,z15,z96,z4,z5,z6]),(0,[z0,z2,z19,z3,z4,z5,z41]),(0,[z89,z97,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z98]),(0,[z35,z0,z2,z99,z4,z5,z6]),(0,[z0,z100,z3,z4,z5,z78,z6]),(0,[z0,z2,z101,z3,z4,z5,z6]),(0,[z102,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z15,z3,z4,z5,z37]),(1,[z103,z2,z3,z4,z5,z6]),(0,[z103,z0,z2,z3,z4,z5,z6]),(0,[z104,z0,z3,z4,z5,z6,z34]),(0,[z0,z2,z3,z4,z5,z6,z34])],[(0,[z0,z2,z3,z4,z5,z105,z6]),(0,[z0,z2,z77,z3,z4,z17,z6])],[(0,[z0,z2,z106,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z45,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z107]),(1,[z0,z3,z4,z5,z6,z108]),(1,[z0,z2,z3,z109,z5,z6])],[(1,[z54,z2,z93,z4,z5,z6]),(0,[z0,z66,z2,z3,z32,z5,z6])],[(0,[z110,z0,z2,z3,z4,z5,z6]),(0,[z23,z0,z47,z3,z4,z5,z6]),(0,[z70,z0,z2,z3,z32,z5,z6]),(0,[z23,z0,z3,z4,z5,z78,z6]),(1,[z2,z3,z4,z5,z6,z111]),(0,[z0,z2,z3,z4,z17,z80,z6]),(1,[z0,z2,z26,z4,z37,z6])],[(0,[z0,z2,z112,z3,z5,z22,z6])],[(0,[z76,z0,z3,z4,z5,z78,z6]),(0,[z0,z2,z3,z4,z5,z6,z113]),(0,[z114,z0,z2,z3,z4,z5,z6]),(1,[z8,z2,z15,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z115,z6]),(0,[z0,z116,z2,z3,z5,z22,z6]),(0,[z0,z2,z3,z4,z5,z117,z6])],[(0,[z0,z2,z21,z4,z5,z37,z6]),(0,[z118,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z119,z6]),(0,[z0,z2,z120,z3,z4,z5,z6]),(0,[z0,z2,z3,z121,z4,z5,z6])],[(0,[z46,z0,z2,z15,z4,z5,z6]),(0,[z0,z2,z3,z4,z42,z5,z6]),(0,[z0,z84,z2,z4,z5,z37,z6]),(0,[z122,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z41])]],
   [[(1,[z2,z3,z4,z5,z6,z123]),(0,[z124,z0,z2,z3,z4,z45,z6])],[(0,[z125,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z94,z5,z22,z6]),(0,[z2,z3,z4,z9,z5,z49,z6]),(0,[z0,z2,z126,z3,z4,z5,z6]),(0,[z91,z0,z2,z3,z32,z5,z6])],[(0,[z0,z2,z3,z4,z127,z5,z6]),(0,[z8,z2,z128,z3,z4,z5,z6]),(0,[z0,z2,z129,z4,z5,z6,z98]),(0,[z0,z2,z130,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z131])],[(0,[z132,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z77,z4,z17,z5,z6]),(0,[z0,z2,z3,z32,z5,z22,z6]),(0,[z2,z3,z4,z5,z6,z123,z34]),(0,[z0,z2,z133,z3,z5,z22,z6]),(0,[z0,z2,z3,z26,z5,z22,z6])],[(0,[z0,z2,z3,z134,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z135,z6]),(0,[z136,z0,z2,z3,z26,z4,z6])],[(0,[z0,z2,z3,z73,z4,z5,z6]),(0,[z0,z88,z116,z3,z4,z5,z6]),(0,[z23,z0,z2,z3,z4,z45,z6]),(0,[z0,z2,z4,z5,z37,z6,z6])],[(0,[z0,z2,z3,z137,z4,z5,z6]),(0,[z70,z0,z2,z3,z73,z5,z6]),(0,[z0,z138,z2,z3,z5,z22,z6]),(0,[z139,z0,z2,z3,z4,z5,z6])],[(0,[z76,z0,z2,z3,z4,z45,z6]),(0,[z140,z2,z3,z4,z5,z49,z6]),(0,[z141,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z15,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z94,z5,z6]),(1,[z23,z0,z3,z4,z5,z62]),(1,[z0,z3,z26,z4,z78,z6])],[(0,[z0,z2,z15,z142,z4,z5,z6]),(0,[z0,z2,z143,z3,z4,z5,z6])],[(1,[z8,z2,z3,z32,z5,z6]),(0,[z2,z15,z3,z4,z5,z49,z6]),(0,[z0,z2,z3,z144,z4,z5,z6]),(0,[z0,z145,z2,z4,z5,z37,z6]),(0,[z0,z2,z146,z4,z5,z37,z6])],[(0,[z147,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z148,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z149,z6])],[(0,[z46,z0,z2,z3,z32,z5,z6]),(1,[z70,z2,z3,z73,z5,z6]),(0,[z0,z2,z15,z4,z150,z5,z6]),(0,[z89,z151,z2,z3,z4,z5,z6]),(0,[z0,z152,z2,z3,z32,z5,z6]),(0,[z0,z153,z2,z3,z26,z4,z6])],[(0,[z154,z0,z2,z3,z4,z5,z6]),(0,[z23,z0,z3,z155,z4,z5,z6])],[(0,[z23,z57,z0,z3,z4,z5,z6]),(0,[z156,z0,z2,z3,z4,z5,z6]),(0,[z23,z0,z3,z4,z5,z157,z6])],[(0,[z0,z158,z2,z3,z4,z5,z6])]],
   [[(0,[z2,z3,z4,z5,z49,z6,z98]),(0,[z159,z0,z2,z3,z4,z5,z6]),(0,[z35,z0,z2,z3,z26,z4,z6]),(0,[z0,z2,z3,z4,z160,z5,z6]),(0,[z0,z2,z3,z32,z5,z161,z6]),(1,[z0,z2,z162,z4,z5,z6])],[],[(0,[z8,z89,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z45,z6,z98]),(0,[z0,z2,z163,z3,z5,z22,z6]),(0,[z164,z0,z2,z3,z32,z5,z6]),(1,[z0,z2,z3,z165,z5,z6])],[(0,[z0,z2,z3,z4,z81,z6,z18]),(0,[z0,z2,z3,z166,z4,z5,z6]),(0,[z0,z84,z3,z4,z9,z5,z6]),(0,[z0,z167,z2,z15,z4,z5,z6]),(0,[z0,z2,z3,z4,z168,z5,z6])],[(0,[z169,z0,z2,z3,z4,z5,z6]),(0,[z0,z170,z2,z3,z4,z5,z6]),(0,[z64,z0,z2,z3,z4,z94,z6]),(0,[z0,z2,z3,z4,z5,z6,z111]),(0,[z0,z171,z2,z3,z5,z22,z6]),(0,[z0,z2,z3,z26,z4,z6,z52])],[(0,[z0,z2,z3,z4,z172,z5,z6]),(0,[z89,z0,z2,z3,z26,z4,z6]),(0,[z0,z2,z3,z5,z22,z173,z6]),(1,[z0,z2,z3,z174,z5,z6])],[(0,[z0,z2,z3,z175,z4,z5,z6]),(0,[z0,z2,z176,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z177,z5,z6]),(0,[z178,z0,z2,z3,z4,z5,z6]),(0,[z0,z84,z2,z3,z4,z45,z6]),(0,[z0,z2,z4,z5,z179,z6,z52])],[(0,[z0,z180,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z181,z4,z5,z6]),(0,[z0,z3,z4,z182,z5,z78,z6])],[(0,[z183,z0,z2,z3,z4,z5,z6]),(0,[z0,z184,z3,z4,z5,z78,z6])],[(0,[z8,z2,z3,z185,z4,z5,z6]),(0,[z0,z2,z186,z3,z4,z5,z6]),(0,[z0,z2,z187,z3,z4,z5,z6]),(0,[z0,z2,z77,z3,z32,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z123])],[(0,[z188,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z189]),(0,[z23,z0,z167,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z190,z6]),(0,[z0,z2,z15,z4,z5,z6,z6]),(0,[z0,z2,z4,z5,z37,z191,z6]),(0,[z0,z2,z25,z4,z5,z37,z6]),(1,[z2,z192,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z78,z6]),(0,[z0,z167,z2,z3,z4,z193,z6]),(0,[z0,z2,z25,z3,z174,z5,z6])],[(0,[z0,z194,z2,z3,z4,z5,z6]),(0,[z0,z195,z2,z3,z4,z5,z6])],[(0,[z196,z0,z2,z3,z4,z5,z6]),(1,[z2,z3,z4,z5,z6,z197]),(0,[z0,z2,z3,z5,z198,z6,z41]),(1,[z0,z2,z3,z4,z199,z6]),(0,[z0,z2,z3,z4,z200,z5,z6])],[(1,[z0,z2,z3,z201,z4,z6]),(0,[z51,z0,z2,z3,z4,z5,z6]),(0,[z0,z202,z2,z3,z4,z5,z6])]],
   [[(1,[z35,z0,z3,z150,z5,z6]),(0,[z203,z23,z0,z3,z4,z5,z6]),(0,[z0,z167,z2,z3,z32,z5,z6]),(0,[z0,z2,z3,z4,z204,z5,z6])],[(0,[z57,z2,z3,z4,z5,z49,z6]),(0,[z0,z2,z3,z5,z205,z22,z6]),(0,[z0,z2,z206,z3,z4,z5,z6]),(0,[z207,z0,z2,z3,z4,z5,z6]),(1,[z0,z3,z4,z5,z78,z6]),(0,[z0,z2,z3,z26,z4,z6,z34])],[(0,[z0,z2,z208,z3,z5,z22,z6]),(0,[z8,z88,z2,z3,z4,z5,z6]),(0,[z0,z2,z209,z3,z4,z5,z6]),(0,[z35,z0,z116,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z33,z6]),(0,[z0,z2,z3,z4,z210,z5,z6])],[(0,[z211,z0,z2,z3,z4,z94,z6]),(0,[z0,z2,z3,z32,z5,z6,z18])],[(1,[z0,z2,z129,z4,z5,z6]),(0,[z0,z2,z212,z3,z32,z5,z6]),(0,[z0,z2,z100,z15,z4,z5,z6])],[(0,[z213,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z214,z6]),(0,[z0,z2,z3,z4,z5,z215,z6])],[(0,[z0,z2,z3,z4,z5,z216,z6]),(0,[z0,z2,z3,z32,z80,z5,z6]),(0,[z0,z2,z3,z32,z26,z5,z6]),(0,[z0,z2,z3,z32,z4,z5,z34])],[(0,[z23,z54,z0,z3,z4,z5,z6]),(0,[z0,z2,z217,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z218]),(0,[z0,z2,z3,z5,z22,z6,z6])],[(1,[z23,z0,z3,z5,z22,z6])],[],[(1,[z0,z2,z219,z4,z5,z6]),(0,[z220,z0,z2,z3,z4,z5,z6]),(0,[z23,z0,z3,z4,z221,z5,z6]),(0,[z222,z0,z2,z15,z4,z5,z6])],[(0,[z0,z3,z4,z5,z78,z6,z98]),(0,[z0,z2,z36,z3,z4,z5,z6]),(0,[z0,z223,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z32,z5,z6,z62]),(0,[z0,z2,z3,z4,z5,z6,z224]),(0,[z225,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z226]),(0,[z0,z88,z2,z4,z5,z37,z6]),(0,[z0,z2,z3,z99,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z227,z6])],[(0,[z228,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z229]),(0,[z8,z2,z3,z155,z4,z5,z6]),(0,[z230,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z22,z37,z6])],[(0,[z57,z0,z3,z4,z5,z78,z6]),(0,[z55,z0,z2,z15,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z157,z6]),(0,[z0,z2,z231,z15,z4,z5,z6]),(0,[z0,z2,z3,z4,z232,z5,z6]),(0,[z0,z2,z233,z3,z4,z5,z6]),(0,[z234,z0,z2,z3,z4,z5,z6])]],
   [[(0,[z23,z2,z3,z4,z5,z49,z6]),(1,[z0,z2,z3,z5,z198,z6]),(0,[z0,z2,z3,z5,z235,z22,z6])],[(0,[z236,z0,z2,z3,z4,z5,z6]),(1,[z23,z0,z3,z4,z5,z78])],[(0,[z76,z2,z3,z4,z5,z49,z6]),(0,[z23,z0,z3,z21,z4,z5,z6]),(0,[z237,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z15,z26,z4,z6]),(0,[z0,z2,z25,z3,z4,z45,z6])],[(0,[z0,z2,z3,z32,z42,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z238]),(0,[z0,z66,z2,z3,z5,z22,z6]),(0,[z23,z0,z84,z3,z4,z5,z6]),(0,[z0,z167,z2,z239,z4,z5,z6]),(0,[z0,z167,z2,z3,z4,z95,z6]),(0,[z0,z2,z3,z32,z5,z6,z41]),(0,[z0,z2,z3,z4,z240,z5,z6])],[(0,[z57,z46,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z241]),(0,[z0,z2,z3,z242,z4,z5,z6]),(0,[z0,z2,z192,z3,z4,z5,z6])],[(0,[z8,z57,z2,z3,z4,z5,z6]),(0,[z0,z47,z2,z3,z26,z4,z6]),(0,[z243,z0,z2,z3,z4,z5,z6]),(0,[z244,z0,z2,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z205,z78,z6]),(0,[z245,z8,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z49,z78,z6]),(0,[z0,z3,z85,z4,z5,z78,z6]),(0,[z0,z246,z2,z3,z4,z5,z6])],[],[(0,[z0,z2,z3,z26,z73,z4,z6]),(0,[z8,z0,z2,z15,z4,z5,z6]),(0,[z2,z3,z155,z4,z5,z49,z6]),(0,[z0,z2,z3,z4,z45,z78,z6]),(0,[z0,z2,z3,z4,z5,z6,z197])],[(0,[z0,z2,z3,z4,z247,z5,z6]),(0,[z248,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z249,z3,z4,z5,z6])],[(0,[z0,z2,z69,z3,z4,z5,z6]),(0,[z0,z88,z3,z4,z5,z78,z6]),(0,[z0,z2,z3,z4,z45,z9,z6]),(0,[z0,z167,z2,z3,z4,z5,z62])],[(0,[z0,z250,z2,z3,z4,z5,z6]),(1,[z0,z2,z251,z4,z5,z6]),(0,[z0,z2,z252,z3,z4,z5,z6]),(0,[z91,z0,z2,z3,z5,z22,z6])],[(0,[z0,z2,z3,z26,z146,z4,z6])],[(0,[z55,z0,z2,z3,z32,z5,z6]),(0,[z0,z2,z3,z253,z4,z5,z6])],[(0,[z0,z2,z3,z254,z4,z5,z6]),(1,[z2,z3,z26,z4,z49,z6]),(0,[z23,z0,z3,z4,z5,z81,z6]),(0,[z0,z2,z3,z4,z5,z255,z6])],[(0,[z0,z2,z3,z17,z5,z22,z6]),(1,[z0,z256,z3,z4,z5,z6])],[(0,[z211,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z15,z212,z4,z5,z6]),(0,[z257,z0,z2,z3,z4,z5,z6]),(0,[z258,z0,z2,z4,z5,z37,z6])]],
   [[(0,[z8,z2,z3,z4,z259,z5,z6]),(0,[z0,z2,z3,z201,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z260]),(0,[z0,z2,z3,z146,z4,z6,z18]),(0,[z0,z2,z261,z3,z4,z5,z22]),(0,[z262,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z4,z42,z5,z37,z6]),(0,[z0,z2,z3,z4,z5,z263,z6])],[(0,[z0,z2,z3,z264,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z265,z6]),(0,[z0,z2,z3,z85,z4,z45,z6]),(0,[z0,z2,z266,z3,z4,z5,z6])],[(1,[z8,z2,z3,z5,z22,z6]),(0,[z0,z88,z2,z3,z4,z45,z6]),(0,[z0,z2,z3,z4,z5,z6,z267]),(1,[z0,z2,z77,z4,z17,z6]),(0,[z0,z2,z3,z26,z268,z4,z6])],[(0,[z8,z0,z2,z3,z32,z5,z6]),(0,[z0,z269,z2,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z235,z78,z6]),(0,[z0,z2,z3,z4,z5,z270,z6])],[(0,[z46,z0,z2,z3,z5,z22,z6]),(0,[z0,z2,z3,z4,z5,z271,z6]),(0,[z0,z2,z3,z272,z4,z5,z6]),(0,[z0,z2,z15,z273,z4,z5,z6])],[(0,[z0,z2,z3,z4,z274,z5,z6]),(0,[z0,z2,z3,z4,z5,z205,z6])],[(0,[z0,z47,z116,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z149,z5,z6])],[(0,[z0,z2,z163,z93,z4,z5,z6]),(0,[z2,z212,z101,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z275,z6]),(1,[z0,z2,z32,z5,z37,z6])],[(0,[z276,z0,z2,z3,z4,z5,z6]),(0,[z76,z0,z2,z219,z4,z5,z6]),(0,[z2,z3,z4,z5,z277,z49,z6]),(0,[z35,z0,z2,z4,z5,z37,z6]),(0,[z0,z2,z3,z4,z5,z6,z278]),(0,[z0,z2,z3,z4,z279,z5,z6])],[(0,[z70,z2,z208,z3,z4,z5,z6]),(0,[z0,z2,z280,z3,z4,z5,z6]),(0,[z0,z2,z15,z32,z4,z5,z6]),(0,[z0,z2,z15,z26,z4,z5,z6])],[(0,[z8,z2,z3,z4,z221,z5,z6]),(0,[z124,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z42,z5,z22,z6]),(0,[z48,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z181,z4,z6,z62])],[(0,[z0,z2,z3,z4,z5,z281,z6]),(0,[z0,z2,z3,z4,z5,z6,z282]),(0,[z283,z0,z2,z3,z4,z45,z6])],[(0,[z0,z2,z93,z4,z5,z37,z6]),(0,[z0,z2,z3,z4,z5,z6,z284]),(0,[z0,z16,z3,z4,z5,z78,z6]),(0,[z0,z2,z3,z5,z285,z6,z62]),(0,[z102,z0,z2,z15,z4,z5,z6]),(0,[z89,z0,z2,z4,z5,z37,z6])],[(0,[z2,z31,z3,z4,z5,z49,z6]),(0,[z0,z2,z3,z155,z4,z45,z6]),(0,[z0,z84,z3,z4,z5,z78,z6]),(0,[z0,z2,z85,z4,z221,z5,z6]),(0,[z0,z2,z273,z3,z4,z5,z6])]],
   [[(1,[z0,z2,z3,z4,z286,z6]),(0,[z0,z3,z4,z5,z78,z78,z6]),(0,[z0,z2,z19,z3,z26,z4,z6])],[(0,[z0,z2,z3,z4,z5,z6,z287]),(0,[z0,z3,z73,z4,z5,z78,z6]),(0,[z64,z0,z2,z3,z32,z5,z6]),(0,[z0,z2,z3,z288,z4,z5,z6]),(0,[z289,z0,z2,z3,z4,z5,z6]),(0,[z290,z0,z2,z3,z4,z5,z6])],[(0,[z0,z3,z4,z17,z5,z78,z6]),(0,[z0,z2,z291,z3,z4,z5,z6]),(0,[z0,z2,z77,z3,z5,z22,z6]),(0,[z0,z2,z3,z32,z200,z5,z6])],[(0,[z0,z2,z69,z4,z221,z5,z6]),(0,[z8,z2,z3,z21,z4,z5,z6]),(1,[z0,z2,z3,z4,z11,z6])],[(0,[z0,z2,z3,z4,z5,z292,z6]),(0,[z54,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z293])],[(0,[z0,z2,z3,z294,z4,z5,z6]),(1,[z0,z3,z32,z5,z78,z6]),(0,[z0,z2,z15,z4,z17,z5,z6]),(0,[z89,z0,z295,z3,z4,z5,z6])],[(1,[z2,z3,z4,z5,z49,z6]),(0,[z0,z2,z3,z26,z4,z49,z6]),(0,[z35,z0,z2,z3,z155,z5,z6]),(0,[z35,z0,z3,z4,z5,z78,z6]),(1,[z0,z2,z61,z4,z5,z6]),(0,[z2,z19,z296,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z297]),(0,[z0,z2,z3,z4,z298,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z299]),(0,[z2,z3,z300,z4,z5,z49,z6]),(0,[z0,z3,z4,z5,z78,z6,z301]),(0,[z302,z2,z212,z3,z4,z5,z6])],[(0,[z0,z3,z4,z94,z5,z78,z6]),(0,[z23,z0,z3,z4,z150,z5,z6])],[(0,[z0,z167,z2,z3,z5,z22,z6]),(0,[z0,z303,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z93,z32,z5,z6]),(0,[z0,z304,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z146,z4,z80,z6]),(0,[z0,z2,z25,z162,z4,z5,z6]),(0,[z0,z2,z3,z305,z26,z4,z6])],[(0,[z306,z0,z2,z3,z4,z5,z6]),(0,[z0,z307,z2,z3,z4,z5,z6]),(0,[z0,z3,z4,z150,z5,z81,z6]),(0,[z0,z2,z3,z4,z5,z6,z308])],[(0,[z0,z309,z2,z3,z4,z5,z6]),(0,[z0,z2,z212,z3,z4,z190,z6]),(1,[z310,z2,z3,z4,z5,z6])],[(1,[z3,z4,z5,z49,z78,z6]),(0,[z0,z261,z3,z4,z5,z78,z6]),(0,[z0,z2,z212,z3,z5,z22,z6]),(0,[z0,z311,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z45,z45,z6])],[(0,[z8,z2,z3,z4,z5,z81,z6]),(0,[z2,z3,z4,z5,z49,z6,z6]),(0,[z23,z0,z19,z3,z4,z5,z6]),(0,[z0,z2,z15,z15,z4,z5,z6]),(0,[z0,z2,z3,z4,z199,z6,z41]),(0,[z0,z2,z3,z32,z312,z5,z6]),(0,[z0,z2,z3,z312,z4,z5,z6])],[(0,[z0,z313,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z314,z4,z5,z6])]],
   [[(0,[z0,z3,z21,z4,z5,z78,z6]),(0,[z35,z0,z2,z3,z4,z45,z6]),(0,[z0,z2,z3,z4,z5,z315,z6]),(0,[z0,z2,z31,z3,z5,z22,z6])],[(0,[z0,z316,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z5,z22,z6,z62]),(0,[z0,z2,z3,z4,z44,z5,z6]),(1,[z0,z317,z3,z4,z5,z6]),(0,[z0,z2,z3,z32,z5,z6,z52])],[(0,[z0,z2,z3,z4,z318,z6,z98]),(0,[z0,z167,z2,z3,z4,z5,z78])],[(0,[z57,z0,z208,z3,z4,z5,z6]),(0,[z0,z2,z3,z5,z319,z6,z98]),(1,[z0,z2,z3,z320,z5,z6]),(1,[z0,z2,z321,z4,z5,z6]),(0,[z0,z2,z3,z322,z26,z4,z6])],[(0,[z0,z2,z208,z3,z26,z4,z6]),(0,[z8,z47,z2,z3,z4,z5,z6]),(1,[z76,z2,z3,z42,z5,z6]),(0,[z0,z323,z2,z3,z4,z5,z6])],[],[(0,[z0,z2,z3,z4,z324,z5,z6]),(0,[z325,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z326,z4,z5,z6])],[(0,[z0,z2,z3,z21,z26,z4,z6]),(0,[z0,z2,z3,z4,z327,z5,z6]),(0,[z23,z0,z3,z4,z5,z6,z6]),(0,[z0,z2,z3,z4,z5,z328,z6]),(0,[z0,z3,z4,z5,z6,z131,z52]),(0,[z0,z2,z329,z3,z4,z5,z6])],[(0,[z330,z0,z2,z3,z4,z5,z6]),(0,[z0,z331,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z332,z5,z6]),(0,[z0,z2,z261,z3,z32,z5,z6])],[],[(0,[z140,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z333,z6]),(0,[z0,z334,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z109,z4,z5,z6]),(0,[z0,z317,z2,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z6,z335,z34]),(0,[z0,z2,z3,z336,z4,z5,z6])],[(0,[z23,z0,z3,z4,z337,z5,z6]),(0,[z0,z2,z15,z3,z32,z5,z6]),(0,[z0,z2,z3,z300,z26,z4,z6])],[(0,[z0,z2,z3,z4,z5,z338,z6]),(0,[z339,z0,z2,z3,z5,z22,z6]),(1,[z0,z2,z4,z5,z179,z6])],[(0,[z0,z2,z340,z3,z4,z5,z6]),(0,[z0,z2,z3,z146,z5,z22,z6])],[(0,[z0,z47,z2,z4,z5,z37,z6]),(0,[z23,z0,z3,z341,z4,z5,z6]),(0,[z0,z2,z3,z4,z193,z5,z6]),(0,[z0,z2,z3,z4,z342,z5,z6]),(0,[z0,z2,z3,z4,z5,z343,z6]),(0,[z0,z2,z3,z32,z5,z6,z34])],[(0,[z76,z0,z2,z3,z4,z286,z6]),(0,[z0,z2,z3,z4,z5,z49,z6]),(0,[z91,z23,z0,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z26,z4,z205,z6]),(0,[z0,z2,z187,z15,z4,z5,z6]),(0,[z0,z2,z15,z4,z5,z22,z6]),(0,[z0,z344,z2,z3,z4,z5,z6]),(0,[z310,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z345]),(0,[z0,z2,z15,z146,z4,z5,z6]),(0,[z262,z2,z25,z3,z4,z5,z6])],[(0,[z23,z0,z208,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z346,z6]),(1,[z302,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z347,z4,z5,z6]),(0,[z0,z2,z16,z3,z26,z4,z6])],[(0,[z55,z0,z2,z3,z5,z22,z6]),(0,[z0,z2,z348,z3,z4,z5,z6]),(0,[z0,z84,z2,z3,z4,z81,z6]),(0,[z349,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z350,z3,z4,z5,z6])],[(1,[z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z351,z4,z5,z6]),(0,[z0,z208,z3,z4,z5,z78,z6]),(0,[z0,z3,z4,z5,z49,z78,z6]),(0,[z0,z352,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z197,z41])],[(0,[z0,z69,z3,z4,z5,z78,z6]),(0,[z70,z0,z2,z3,z5,z22,z6]),(0,[z8,z138,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z353,z5,z6])],[(0,[z0,z2,z3,z4,z94,z6,z18]),(1,[z0,z2,z4,z5,z354,z6]),(0,[z0,z19,z3,z4,z5,z78,z6]),(0,[z24,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z26,z4,z45,z5])],[(0,[z8,z2,z3,z4,z150,z5,z6]),(0,[z0,z3,z4,z5,z78,z6,z6]),(0,[z0,z2,z3,z5,z355,z6,z52])],[(0,[z0,z2,z3,z4,z5,z6,z356]),(0,[z0,z2,z357,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z37,z6,z18])],[(0,[z0,z47,z3,z4,z5,z78,z6])],[(0,[z358,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z5,z359,z22,z6]),(0,[z0,z2,z3,z5,z22,z22,z6])],[(0,[z0,z2,z3,z4,z5,z360,z6]),(0,[z8,z0,z2,z3,z5,z22,z6]),(0,[z2,z212,z3,z4,z5,z49,z6])],[(0,[z361,z0,z2,z3,z4,z5,z6]),(0,[z362,z0,z2,z3,z4,z5,z6]),(0,[z23,z211,z0,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z37,z6]),(0,[z0,z2,z3,z4,z182,z45,z6])],[(0,[z0,z2,z3,z32,z94,z5,z6]),(0,[z8,z2,z19,z3,z4,z5,z6]),(0,[z0,z2,z129,z3,z4,z5,z6]),(1,[z0,z88,z16,z4,z5,z6]),(0,[z0,z2,z4,z9,z5,z37,z6]),(0,[z0,z2,z3,z363,z4,z45,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z364,z6])],[(0,[z0,z2,z3,z4,z5,z6,z365]),(0,[z0,z2,z366,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z6,z108,z41])],[(0,[z0,z2,z367,z3,z4,z5,z6]),(0,[z2,z3,z4,z45,z5,z49,z6]),(0,[z23,z0,z16,z3,z4,z5,z6]),(0,[z0,z116,z2,z3,z26,z4,z6]),(0,[z0,z368,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z37,z6,z62]),(0,[z0,z2,z3,z4,z5,z6,z369]),(1,[z0,z2,z15,z4,z45,z6]),(0,[z0,z2,z295,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z370,z6]),(0,[z0,z2,z371,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z279,z6])],[(0,[z57,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z372,z5,z6])],[(0,[z0,z47,z2,z3,z4,z45,z6]),(0,[z48,z0,z2,z3,z347,z5,z6]),(0,[z0,z116,z2,z3,z155,z5,z6]),(0,[z0,z2,z373,z3,z4,z5,z6]),(0,[z230,z0,z2,z15,z4,z5,z6]),(1,[z0,z2,z3,z26,z4,z45])],[(0,[z0,z2,z3,z4,z5,z374,z6]),(0,[z0,z2,z3,z26,z4,z150,z6]),(0,[z0,z2,z3,z4,z5,z86,z6])],[(0,[z0,z375,z2,z3,z4,z5,z6]),(0,[z64,z0,z2,z15,z4,z5,z6])],[(0,[z0,z2,z3,z4,z376,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z6]),(0,[z0,z25,z3,z4,z5,z78,z6]),(0,[z0,z2,z3,z4,z5,z377,z6]),(0,[z0,z2,z3,z32,z26,z4,z6]),(0,[z0,z2,z3,z26,z26,z4,z6])],[(0,[z378,z8,z2,z3,z4,z5,z6]),(0,[z0,z2,z19,z4,z5,z37,z6])],[(0,[z91,z8,z2,z3,z4,z5,z6]),(1,[z2,z3,z32,z5,z49,z6]),(0,[z0,z379,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z37,z6,z41])],[(0,[z0,z2,z3,z4,z380,z5,z6]),(0,[z35,z2,z3,z4,z5,z49,z6]),(0,[z0,z138,z2,z3,z26,z4,z6]),(0,[z0,z2,z3,z4,z381,z5,z6]),(0,[z0,z2,z3,z32,z155,z5,z6])],[(0,[z243,z0,z2,z15,z4,z5,z6])],[(0,[z0,z2,z382,z3,z4,z5,z6]),(0,[z383,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z45,z157,z6])],[(0,[z384,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z174,z5,z6])],[(0,[z0,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z9,z5,z6]),(1,[z0,z2,z3,z32,z45,z6])]],
   [[(0,[z0,z2,z15,z4,z5,z6,z18]),(0,[z0,z2,z3,z146,z80,z5,z6]),(0,[z385,z0,z2,z3,z4,z5,z6])],[(0,[z8,z54,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z94,z80,z6]),(0,[z2,z3,z4,z5,z81,z49,z6])],[(0,[z8,z2,z208,z3,z4,z5,z6]),(0,[z0,z2,z3,z93,z5,z22,z6]),(0,[z23,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z386,z5,z6]),(0,[z0,z2,z4,z17,z5,z157,z6]),(0,[z0,z2,z15,z4,z80,z5,z6]),(0,[z0,z2,z3,z4,z5,z387,z6])],[(0,[z0,z2,z3,z4,z388,z5,z6])],[(0,[z76,z0,z2,z3,z4,z5,z6]),(0,[z0,z38,z2,z3,z4,z5,z6]),(0,[z0,z19,z256,z3,z4,z5,z6])],[(0,[z211,z0,z2,z15,z4,z5,z6]),(0,[z0,z88,z3,z4,z150,z5,z6]),(0,[z23,z0,z3,z32,z4,z5,z6]),(0,[z23,z0,z3,z26,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z389,z6]),(0,[z0,z158,z3,z4,z5,z6,z52])],[(0,[z23,z76,z0,z3,z4,z5,z6]),(0,[z0,z390,z2,z3,z4,z5,z6]),(0,[z0,z2,z163,z3,z26,z4,z6]),(0,[z0,z391,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z392,z6]),(0,[z393,z23,z0,z3,z4,z5,z6]),(0,[z0,z2,z15,z4,z5,z6,z62])],[(0,[z0,z2,z394,z3,z4,z5,z6])],[(0,[z116,z2,z3,z4,z5,z49,z6])],[(0,[z0,z2,z395,z3,z4,z5,z6]),(0,[z0,z2,z396,z4,z5,z6,z34]),(0,[z0,z2,z3,z4,z11,z6,z34]),(0,[z0,z2,z3,z4,z5,z397,z6])],[(0,[z0,z2,z3,z4,z398,z5,z6]),(0,[z0,z2,z399,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z235,z6]),(0,[z0,z2,z3,z5,z22,z6,z18])],[(0,[z0,z2,z208,z4,z5,z37,z6])],[(0,[z0,z2,z163,z69,z4,z5,z6]),(0,[z400,z0,z2,z3,z4,z5,z6]),(0,[z89,z0,z3,z4,z5,z78,z6])],[(0,[z0,z2,z3,z4,z5,z6,z401]),(0,[z136,z0,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z15,z4,z42,z5,z6]),(0,[z0,z2,z19,z3,z44,z5,z6]),(0,[z0,z2,z19,z3,z4,z45,z6])],[(1,[z0,z2,z3,z13,z5,z6]),(0,[z339,z23,z0,z3,z4,z5,z6]),(0,[z23,z0,z3,z4,z17,z5,z6]),(0,[z0,z2,z261,z3,z5,z22,z6])],[(0,[z0,z2,z3,z73,z5,z22,z6]),(0,[z23,z0,z77,z3,z4,z5,z6]),(0,[z0,z2,z31,z3,z26,z4,z6])],[(0,[z0,z2,z3,z402,z4,z5,z6]),(0,[z0,z3,z4,z42,z5,z78,z6]),(0,[z211,z0,z2,z3,z32,z5,z6]),(0,[z8,z2,z16,z3,z4,z5,z6]),(0,[z48,z0,z2,z15,z4,z5,z6]),(0,[z0,z2,z3,z32,z5,z49,z6]),(0,[z0,z2,z3,z4,z403,z5,z6]),(0,[z404,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z108]),(0,[z245,z0,z2,z4,z5,z37,z6]),(0,[z0,z2,z3,z4,z45,z6,z6]),(0,[z0,z2,z3,z165,z4,z5,z6])],[(0,[z405,z8,z2,z3,z4,z5,z6]),(0,[z8,z66,z2,z3,z4,z5,z6]),(0,[z0,z84,z2,z3,z4,z5,z6]),(1,[z0,z167,z3,z4,z5,z78]),(0,[z0,z2,z15,z3,z5,z22,z6]),(0,[z0,z2,z3,z4,z406,z5,z6]),(1,[z0,z3,z4,z5,z6,z335])],[(0,[z8,z211,z2,z3,z4,z5,z6]),(0,[z138,z2,z3,z4,z5,z49,z6]),(0,[z23,z0,z163,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z157,z6,z18])],[(0,[z0,z2,z15,z73,z4,z5,z6]),(0,[z23,z8,z0,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z98]),(0,[z0,z2,z407,z3,z4,z5,z6])],[(0,[z70,z0,z2,z3,z42,z5,z6]),(0,[z0,z2,z3,z4,z408,z5,z6]),(0,[z0,z153,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z409,z6]),(0,[z0,z2,z3,z4,z5,z6,z410]),(0,[z0,z2,z3,z26,z4,z37,z6]),(0,[z89,z0,z2,z3,z4,z45,z6]),(0,[z0,z2,z3,z4,z45,z5,z6])],[(0,[z0,z2,z3,z4,z5,z198,z6]),(0,[z0,z2,z411,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z412]),(1,[z0,z2,z3,z32,z26,z6])],[(0,[z54,z0,z2,z15,z4,z5,z6]),(0,[z55,z0,z2,z93,z4,z5,z6]),(0,[z0,z2,z413,z3,z4,z5,z6]),(0,[z0,z88,z2,z16,z4,z5,z6]),(0,[z0,z2,z3,z414,z4,z5,z6]),(0,[z0,z212,z186,z3,z4,z5,z6])],[(0,[z0,z2,z415,z3,z4,z5,z6]),(0,[z0,z2,z416,z3,z4,z5,z6]),(0,[z0,z84,z3,z4,z150,z5,z6]),(1,[z0,z4,z5,z37,z78,z6]),(0,[z0,z2,z3,z5,z22,z6,z41])],[(0,[z417,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z418]),(0,[z0,z2,z419,z3,z4,z5,z6]),(0,[z0,z2,z16,z4,z5,z37,z6]),(1,[z23,z0,z3,z26,z4,z6])],[(0,[z0,z3,z414,z4,z5,z78,z6])],[(1,[z0,z2,z3,z347,z5,z6]),(0,[z0,z3,z146,z4,z5,z78,z6]),(0,[z0,z2,z3,z4,z221,z45,z6]),(0,[z0,z2,z15,z4,z420,z5,z6]),(0,[z0,z145,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z421,z6])]],
   [[(0,[z0,z3,z93,z4,z5,z78,z6]),(0,[z48,z0,z2,z3,z32,z5,z6]),(0,[z0,z88,z2,z21,z4,z5,z6]),(0,[z23,z0,z31,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z422]),(0,[z0,z2,z3,z423,z4,z5,z6]),(0,[z0,z2,z424,z3,z4,z5,z6])],[(0,[z0,z425,z2,z3,z4,z5,z6]),(0,[z8,z116,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z426,z4,z5,z6]),(0,[z0,z2,z19,z3,z109,z5,z6]),(1,[z0,z427,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z428,z6]),(0,[z64,z211,z2,z3,z4,z5,z6])],[(0,[z0,z2,z429,z3,z4,z5,z6]),(0,[z393,z8,z2,z3,z4,z5,z6]),(0,[z0,z2,z430,z3,z4,z5,z6]),(0,[z35,z0,z3,z4,z150,z5,z6])],[(0,[z0,z2,z3,z431,z4,z5,z6]),(0,[z0,z2,z3,z26,z4,z9,z6]),(0,[z0,z2,z432,z3,z4,z5,z6]),(0,[z0,z2,z3,z32,z423,z5,z6])],[(0,[z0,z2,z155,z4,z5,z37,z6])],[(0,[z0,z2,z433,z3,z4,z5,z6]),(0,[z434,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z187,z3,z5,z22,z6])],[(0,[z8,z2,z3,z32,z4,z5,z6]),(0,[z8,z2,z3,z26,z4,z5,z6]),(0,[z0,z2,z3,z21,z4,z45,z6])],[(0,[z54,z0,z2,z3,z32,z5,z6]),(0,[z0,z2,z3,z4,z435,z5,z6]),(0,[z436,z0,z2,z3,z4,z5,z6]),(0,[z0,z66,z2,z3,z26,z4,z6]),(0,[z0,z2,z437,z3,z4,z5,z6]),(0,[z438,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z56,z5,z6,z41]),(0,[z0,z2,z4,z5,z37,z6,z52])],[(0,[z70,z0,z2,z3,z26,z4,z6]),(0,[z0,z2,z3,z4,z80,z205,z6]),(0,[z0,z195,z3,z4,z5,z6,z41])],[(0,[z0,z2,z90,z4,z5,z6,z52])],[(0,[z0,z116,z2,z4,z5,z37,z6]),(0,[z439,z167,z2,z3,z4,z5,z6])],[(0,[z0,z2,z440,z3,z4,z5,z6]),(0,[z0,z2,z441,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z45,z81,z6]),(0,[z23,z0,z3,z4,z5,z22,z6]),(0,[z0,z2,z163,z77,z4,z5,z6])],[(0,[z0,z2,z3,z32,z5,z205,z6]),(0,[z0,z3,z21,z4,z150,z5,z6]),(0,[z0,z2,z21,z4,z221,z5,z6]),(0,[z23,z0,z3,z146,z4,z5,z6]),(0,[z0,z2,z3,z442,z4,z5,z6]),(1,[z0,z2,z15,z4,z5,z37])],[(0,[z8,z76,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z443,z5,z6]),(0,[z378,z0,z2,z3,z26,z4,z6])],[(0,[z0,z2,z3,z4,z5,z6,z444]),(0,[z91,z0,z2,z3,z26,z4,z6])]],
   [[(1,[z64,z2,z3,z4,z205,z6]),(0,[z0,z88,z16,z3,z4,z5,z6]),(0,[z203,z0,z2,z3,z4,z45,z6]),(0,[z0,z2,z25,z3,z4,z5,z6]),(1,[z2,z3,z4,z5,z6,z445])],[(0,[z0,z2,z212,z3,z4,z446,z6]),(1,[z0,z2,z5,z22,z37,z6])],[(0,[z8,z2,z3,z4,z17,z5,z6]),(0,[z23,z0,z88,z3,z4,z5,z6]),(1,[z0,z15,z4,z5,z78,z6]),(1,[z0,z2,z3,z45,z22,z6]),(0,[z0,z2,z3,z26,z121,z4,z6])],[(0,[z8,z2,z77,z3,z4,z5,z6]),(0,[z88,z2,z3,z4,z5,z49,z6]),(0,[z0,z2,z3,z4,z447,z5,z6]),(0,[z0,z3,z4,z5,z78,z6,z448])],[(0,[z0,z138,z2,z4,z5,z37,z6]),(0,[z0,z2,z16,z3,z4,z45,z6]),(0,[z0,z2,z261,z3,z4,z5,z34])],[(0,[z0,z2,z3,z449,z4,z5,z6]),(0,[z0,z2,z4,z5,z37,z6,z34]),(0,[z196,z0,z2,z3,z32,z5,z6]),(0,[z2,z25,z450,z3,z4,z5,z6])],[(0,[z8,z2,z163,z3,z4,z5,z6]),(1,[z2,z451,z3,z4,z5,z6]),(0,[z0,z2,z3,z452,z4,z5,z6]),(0,[z0,z2,z261,z3,z4,z263,z6])],[(0,[z0,z344,z2,z15,z4,z5,z6])],[(1,[z8,z2,z3,z26,z4,z6]),(0,[z0,z2,z3,z185,z4,z5,z6]),(0,[z0,z16,z3,z21,z4,z5,z6]),(0,[z0,z2,z453,z3,z4,z5,z6]),(0,[z0,z116,z3,z4,z5,z78,z6]),(0,[z454,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z455,z6]),(0,[z2,z3,z4,z80,z5,z49,z6])],[(0,[z0,z456,z2,z3,z4,z5,z6]),(0,[z46,z0,z2,z3,z26,z4,z6]),(0,[z0,z2,z93,z4,z221,z5,z6]),(0,[z70,z2,z3,z73,z4,z5,z6]),(0,[z0,z2,z3,z363,z4,z5,z6])],[(0,[z0,z2,z457,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z49,z6,z458]),(0,[z2,z3,z4,z221,z5,z49,z6]),(0,[z0,z2,z3,z459,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z78,z6]),(0,[z0,z2,z3,z4,z5,z6,z460]),(0,[z0,z2,z3,z4,z5,z6,z461])],[(0,[z0,z2,z3,z4,z5,z462,z6]),(0,[z237,z0,z2,z15,z4,z5,z6])],[(0,[z64,z0,z2,z3,z5,z22,z6]),(0,[z8,z8,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z9,z5,z22,z6]),(0,[z23,z0,z2,z3,z4,z5,z62]),(1,[z0,z2,z15,z4,z5,z6]),(0,[z0,z2,z3,z321,z4,z5,z6])],[(0,[z463,z8,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z37,z49,z6]),(1,[z0,z3,z5,z22,z78,z6]),(0,[z0,z2,z15,z4,z5,z6,z52])],[(0,[z0,z2,z464,z3,z4,z5,z6]),(0,[z46,z70,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z45,z94,z6]),(0,[z0,z2,z15,z3,z4,z5,z41])]],
   [[(0,[z0,z2,z3,z26,z4,z6,z98]),(0,[z23,z0,z3,z4,z465,z5,z6]),(0,[z0,z2,z3,z85,z4,z5,z6]),(0,[z0,z2,z163,z4,z5,z37,z6])],[(0,[z8,z2,z31,z3,z4,z5,z6]),(0,[z23,z48,z0,z3,z4,z5,z6]),(0,[z0,z88,z2,z3,z4,z5,z6]),(0,[z0,z138,z3,z4,z5,z78,z6])],[(0,[z466,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z467,z3,z4,z5,z6]),(0,[z0,z116,z2,z3,z4,z45,z6]),(0,[z0,z2,z3,z4,z45,z210,z6])],[(0,[z0,z208,z3,z4,z150,z5,z6]),(0,[z89,z2,z3,z4,z5,z49,z6]),(0,[z0,z3,z4,z5,z22,z78,z6])],[(0,[z0,z2,z468,z3,z4,z5,z6])],[(0,[z46,z2,z3,z4,z42,z5,z6])],[(1,[z0,z2,z3,z4,z193,z6])],[(0,[z0,z2,z3,z219,z4,z5,z6]),(0,[z0,z469,z2,z3,z4,z5,z6]),(0,[z470,z0,z3,z4,z5,z6,z98]),(0,[z0,z2,z3,z4,z5,z471,z6]),(0,[z0,z2,z77,z3,z26,z4,z6])],[(0,[z0,z472,z2,z3,z4,z5,z6]),(0,[z0,z47,z3,z4,z150,z5,z6]),(0,[z0,z2,z3,z473,z4,z5,z6]),(0,[z0,z2,z4,z5,z37,z6,z282]),(0,[z0,z2,z3,z4,z5,z6,z474]),(0,[z0,z2,z3,z32,z4,z45,z6]),(0,[z0,z2,z3,z26,z4,z45,z6]),(0,[z0,z2,z3,z475,z26,z4,z6])],[(0,[z0,z2,z3,z4,z5,z476,z6]),(0,[z237,z0,z2,z3,z32,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z445])],[(0,[z0,z2,z15,z93,z4,z5,z6]),(0,[z0,z116,z3,z155,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z477,z6]),(1,[z0,z2,z3,z32,z5,z6]),(0,[z0,z2,z3,z5,z22,z6,z52])],[(0,[z57,z0,z2,z15,z4,z5,z6]),(0,[z2,z3,z4,z5,z49,z6,z62]),(0,[z0,z138,z2,z3,z4,z45,z6]),(0,[z0,z2,z31,z4,z5,z37,z6]),(0,[z0,z2,z15,z4,z5,z6,z34]),(0,[z0,z2,z142,z3,z4,z5,z6]),(0,[z283,z0,z2,z3,z4,z5,z6])],[(0,[z76,z0,z478,z3,z4,z5,z6]),(0,[z211,z0,z2,z3,z5,z22,z6]),(0,[z23,z0,z3,z4,z5,z6,z18]),(0,[z0,z2,z3,z4,z320,z5,z6]),(0,[z0,z2,z373,z15,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z479]),(0,[z0,z2,z3,z4,z5,z480,z6]),(0,[z8,z2,z3,z4,z5,z22,z6]),(0,[z0,z2,z3,z155,z4,z5,z6]),(0,[z0,z2,z3,z4,z150,z45,z6])],[(0,[z0,z2,z3,z481,z4,z5,z6]),(0,[z8,z2,z3,z146,z4,z5,z6]),(0,[z0,z2,z482,z3,z4,z5,z6]),(0,[z0,z167,z2,z3,z26,z4,z6]),(0,[z89,z0,z317,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z45,z52])],[(0,[z23,z0,z3,z4,z80,z5,z6]),(1,[z0,z483,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z69,z3,z32,z5,z6]),(0,[z23,z70,z0,z3,z4,z5,z6]),(0,[z89,z0,z2,z321,z4,z5,z6])],[(0,[z48,z0,z2,z3,z4,z484,z6]),(0,[z2,z3,z4,z5,z157,z49,z6]),(1,[z2,z4,z5,z37,z49,z6]),(0,[z0,z3,z4,z9,z5,z78,z6]),(1,[z0,z2,z3,z5,z285,z6])],[(0,[z2,z163,z3,z4,z5,z49,z6]),(0,[z0,z2,z212,z3,z26,z4,z6]),(0,[z362,z0,z2,z3,z32,z5,z6])],[(0,[z0,z2,z485,z3,z4,z5,z6]),(0,[z0,z2,z3,z486,z4,z5,z6]),(0,[z0,z2,z15,z4,z5,z6,z41]),(0,[z0,z2,z261,z3,z26,z4,z6])],[(0,[z0,z66,z2,z3,z4,z9,z6]),(0,[z23,z0,z3,z4,z5,z6,z62]),(0,[z258,z0,z2,z3,z4,z5,z6])],[(1,[z400,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z487,z6]),(0,[z0,z2,z3,z4,z5,z6,z488])],[(1,[z23,z0,z4,z5,z37,z6])],[(0,[z8,z2,z3,z4,z5,z489,z6]),(0,[z0,z2,z3,z4,z490,z5,z6]),(0,[z0,z2,z3,z251,z4,z5,z6]),(0,[z0,z2,z163,z3,z4,z45,z6]),(0,[z0,z2,z3,z5,z22,z6,z34])],[(0,[z57,z0,z2,z3,z32,z5,z6]),(0,[z222,z23,z0,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z332,z6,z41]),(0,[z0,z2,z256,z3,z4,z5,z6])],[(0,[z491,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z492,z6]),(0,[z48,z0,z2,z3,z5,z22,z6])],[(0,[z0,z2,z3,z4,z5,z493,z6]),(0,[z0,z2,z3,z4,z5,z494,z6]),(0,[z23,z0,z2,z15,z4,z5,z6]),(0,[z0,z15,z3,z4,z5,z78,z6]),(1,[z0,z2,z31,z4,z157,z6])],[(0,[z495,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z496]),(0,[z23,z325,z0,z3,z4,z5,z6])],[(0,[z76,z0,z2,z15,z4,z5,z6]),(0,[z23,z0,z3,z4,z42,z5,z6]),(0,[z0,z2,z15,z4,z94,z5,z6]),(0,[z23,z0,z3,z4,z5,z6,z41])],[(1,[z57,z208,z3,z4,z5,z6]),(0,[z0,z2,z15,z69,z4,z5,z6]),(1,[z0,z2,z239,z4,z5,z6]),(1,[z0,z497,z3,z4,z5,z6]),(1,[z234,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z498,z4,z5,z6]),(0,[z0,z2,z3,z4,z499,z5,z6]),(0,[z35,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z4,z5,z6])]],
   [[(0,[z23,z0,z212,z3,z4,z5,z6]),(0,[z0,z2,z3,z32,z85,z5,z6]),(0,[z0,z2,z4,z168,z5,z37,z6]),(0,[z0,z2,z500,z3,z4,z5,z6])],[(0,[z54,z0,z2,z3,z5,z22,z6]),(0,[z0,z66,z2,z4,z5,z37,z6]),(0,[z23,z0,z261,z3,z4,z5,z6]),(1,[z0,z195,z3,z4,z5,z6]),(0,[z0,z2,z3,z5,z22,z270,z6])],[(0,[z70,z0,z2,z4,z5,z37,z6]),(0,[z23,z0,z3,z73,z4,z5,z6]),(0,[z0,z2,z31,z3,z4,z45,z6])],[(0,[z0,z2,z3,z4,z501,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z502]),(0,[z89,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z268,z4,z5,z6])],[(0,[z0,z2,z3,z503,z4,z5,z6]),(0,[z0,z2,z128,z3,z4,z5,z6]),(0,[z2,z3,z4,z504,z5,z49,z6]),(1,[z439,z2,z3,z4,z5,z6])],[(0,[z167,z2,z3,z4,z5,z49,z6]),(0,[z0,z2,z3,z26,z4,z78,z6]),(0,[z0,z2,z3,z305,z4,z5,z6]),(0,[z0,z2,z3,z32,z5,z37,z6])],[(0,[z0,z2,z3,z4,z5,z505,z6]),(0,[z2,z3,z4,z150,z5,z49,z6]),(0,[z0,z2,z3,z4,z5,z6,z506]),(0,[z23,z0,z2,z3,z4,z5,z78]),(0,[z0,z3,z4,z5,z78,z6,z62])],[(0,[z0,z2,z208,z3,z4,z45,z6]),(0,[z64,z0,z2,z3,z4,z205,z6]),(1,[z2,z15,z4,z5,z49,z6]),(0,[z23,z0,z2,z3,z32,z5,z6]),(0,[z0,z2,z4,z5,z115,z37,z6])],[(0,[z8,z48,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z318,z5,z6]),(0,[z91,z0,z2,z4,z5,z37,z6])],[(0,[z76,z0,z2,z3,z32,z5,z6]),(0,[z23,z64,z0,z3,z4,z5,z6]),(0,[z0,z2,z507,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z332,z6])],[(0,[z55,z0,z2,z3,z26,z4,z6]),(0,[z0,z2,z4,z5,z37,z49,z6]),(0,[z0,z2,z3,z4,z508,z5,z6])],[(0,[z0,z2,z509,z3,z4,z5,z6]),(1,[z8,z2,z3,z4,z5,z49]),(0,[z0,z2,z4,z5,z510,z6,z98]),(0,[z0,z84,z2,z15,z4,z5,z6])],[(0,[z48,z0,z2,z3,z4,z60,z6]),(1,[z0,z2,z212,z221,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z18]),(1,[z23,z0,z3,z4,z45,z6]),(0,[z0,z2,z3,z4,z511,z5,z6])],[(0,[z70,z2,z3,z93,z4,z5,z6]),(0,[z0,z66,z3,z4,z5,z78,z6])],[(0,[z55,z70,z2,z3,z4,z5,z6]),(0,[z59,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z163,z3,z85,z5,z6])]],
   [[(1,[z0,z478,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z80,z5,z6]),(0,[z512,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z45,z5,z37,z6])],[(0,[z55,z0,z2,z69,z4,z5,z6]),(0,[z0,z2,z3,z4,z513,z5,z6]),(0,[z2,z3,z73,z4,z42,z5,z6]),(1,[z8,z2,z4,z5,z37,z6]),(0,[z0,z514,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z515,z4,z5,z6]),(1,[z0,z2,z411,z4,z5,z6])],[(0,[z8,z0,z2,z3,z26,z4,z6])],[(0,[z46,z0,z2,z4,z5,z37,z6]),(1,[z2,z3,z5,z22,z49,z6]),(0,[z0,z2,z3,z4,z516,z5,z6]),(0,[z0,z2,z517,z3,z4,z5,z6])],[(0,[z47,z2,z3,z4,z5,z49,z6]),(0,[z76,z0,z2,z3,z73,z5,z6]),(0,[z0,z518,z2,z3,z4,z5,z6])],[(0,[z55,z2,z3,z4,z42,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z62]),(0,[z519,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z520]),(0,[z91,z0,z3,z4,z5,z78,z6]),(0,[z0,z2,z82,z261,z4,z5,z6])],[(0,[z521,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z522,z6]),(0,[z0,z2,z3,z4,z523,z5,z6]),(0,[z0,z2,z3,z32,z9,z5,z6]),(0,[z0,z2,z524,z3,z4,z5,z6])],[(0,[z8,z70,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z525,z6]),(0,[z0,z66,z2,z3,z4,z45,z6]),(0,[z0,z84,z2,z3,z32,z5,z6]),(0,[z0,z2,z3,z26,z4,z157,z6]),(0,[z0,z2,z261,z336,z4,z5,z6])],[(0,[z70,z0,z2,z3,z4,z45,z6])],[(0,[z0,z2,z31,z77,z4,z5,z6]),(0,[z0,z2,z526,z4,z5,z37,z6])],[(1,[z0,z2,z3,z4,z484,z6]),(0,[z0,z167,z2,z3,z527,z5,z6]),(0,[z0,z2,z4,z5,z37,z255,z6])],[(0,[z528,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z182,z5,z6])],[(0,[z8,z2,z3,z4,z42,z5,z6]),(0,[z8,z167,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z41]),(1,[z470,z0,z3,z4,z5,z6]),(0,[z0,z2,z529,z3,z4,z5,z6])],[(1,[z8,z3,z4,z5,z78,z6])],[(0,[z64,z0,z2,z3,z26,z4,z6]),(0,[z0,z2,z3,z4,z530,z5,z6]),(0,[z0,z2,z15,z4,z5,z343,z6]),(0,[z310,z2,z19,z3,z4,z5,z6]),(0,[z531,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z414,z32,z5,z6]),(0,[z91,z0,z2,z3,z4,z45,z6])]],
   [[(0,[z46,z0,z47,z3,z4,z5,z6]),(0,[z46,z0,z3,z4,z5,z78,z6]),(0,[z2,z77,z3,z4,z5,z49,z6]),(0,[z0,z2,z15,z4,z5,z49,z6]),(0,[z0,z2,z4,z5,z81,z37,z6]),(0,[z0,z2,z77,z4,z5,z37,z6])],[(0,[z8,z2,z212,z3,z4,z5,z6]),(0,[z2,z3,z32,z4,z5,z49,z6]),(0,[z2,z3,z26,z4,z5,z49,z6]),(0,[z0,z2,z4,z5,z354,z6,z62]),(0,[z0,z2,z3,z4,z298,z6,z34])],[(0,[z0,z2,z532,z3,z4,z5,z6]),(0,[z8,z2,z261,z3,z4,z5,z6]),(1,[z0,z116,z3,z155,z5,z6]),(1,[z0,z2,z3,z4,z190,z6]),(0,[z0,z2,z3,z96,z4,z5,z6]),(0,[z0,z2,z350,z3,z5,z22,z6])],[(0,[z0,z47,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z73,z4,z5,z6]),(0,[z2,z3,z4,z5,z333,z49,z6]),(0,[z23,z0,z138,z3,z4,z5,z6]),(0,[z0,z2,z533,z3,z4,z45,z6])],[(1,[z2,z296,z3,z4,z5,z6])],[(0,[z8,z2,z15,z3,z4,z5,z6]),(1,[z8,z2,z3,z4,z5,z98]),(0,[z0,z2,z3,z4,z5,z6,z301])],[(0,[z0,z2,z3,z4,z5,z286,z6]),(0,[z2,z3,z4,z5,z49,z6,z18])],[(0,[z0,z3,z155,z4,z5,z78,z6]),(0,[z0,z167,z2,z4,z5,z37,z6]),(0,[z0,z2,z25,z15,z4,z5,z6])],[(0,[z0,z2,z3,z93,z26,z4,z6]),(1,[z8,z2,z3,z4,z45,z6]),(1,[z0,z138,z21,z4,z5,z6]),(0,[z0,z2,z534,z3,z4,z5,z6]),(0,[z0,z2,z3,z431,z32,z5,z6])],[(0,[z0,z2,z69,z3,z5,z22,z6]),(0,[z0,z2,z3,z4,z205,z6,z18]),(0,[z48,z0,z2,z3,z535,z5,z6]),(0,[z0,z2,z3,z4,z9,z80,z6]),(0,[z0,z2,z3,z4,z5,z179,z6])],[(0,[z46,z0,z2,z3,z4,z45,z6]),(0,[z0,z2,z3,z536,z4,z5,z6]),(0,[z23,z0,z3,z4,z5,z6,z52])],[(0,[z0,z2,z3,z5,z81,z22,z6]),(0,[z0,z537,z2,z3,z4,z5,z6]),(0,[z0,z2,z212,z4,z5,z37,z6]),(0,[z0,z2,z3,z32,z406,z5,z6]),(0,[z0,z261,z483,z3,z4,z5,z6]),(0,[z0,z497,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z538,z4,z5,z6]),(0,[z76,z0,z2,z485,z4,z5,z6]),(0,[z0,z2,z3,z5,z22,z49,z6]),(0,[z0,z2,z261,z4,z5,z37,z6]),(0,[z0,z2,z305,z4,z5,z37,z6]),(0,[z0,z2,z112,z3,z4,z5,z6]),(1,[z0,z143,z3,z4,z5,z6])],[(0,[z539,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z32,z5,z6,z98]),(0,[z0,z2,z540,z3,z4,z5,z6]),(0,[z0,z2,z541,z3,z4,z5,z6])],[(0,[z2,z69,z3,z93,z4,z5,z6]),(0,[z379,z2,z3,z4,z5,z49,z6]),(0,[z0,z2,z19,z3,z4,z5,z37]),(0,[z0,z2,z3,z26,z4,z6,z6])],[(0,[z405,z0,z3,z4,z5,z78,z6]),(0,[z0,z2,z3,z32,z45,z5,z6]),(0,[z0,z2,z3,z4,z5,z542,z6])]],
   [[(0,[z543,z0,z2,z3,z4,z5,z6]),(0,[z0,z544,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z545,z6]),(0,[z8,z64,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z45,z6,z62]),(0,[z104,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z157,z6])],[(0,[z0,z2,z546,z3,z4,z5,z6]),(0,[z243,z8,z2,z3,z4,z5,z6]),(0,[z0,z2,z451,z3,z4,z5,z6]),(0,[z0,z2,z163,z85,z4,z5,z6]),(0,[z0,z2,z31,z3,z4,z157,z6]),(1,[z0,z547,z3,z4,z5,z6])],[(0,[z0,z2,z3,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z548,z6]),(1,[z0,z2,z3,z4,z50,z6]),(0,[z0,z2,z133,z3,z4,z5,z6])],[(0,[z0,z167,z3,z4,z5,z78,z6]),(0,[z0,z2,z25,z3,z32,z5,z6])],[(0,[z0,z2,z3,z4,z549,z5,z6]),(0,[z0,z2,z3,z4,z5,z354,z6]),(0,[z0,z2,z3,z4,z5,z173,z6])],[(0,[z2,z208,z3,z4,z42,z5,z6]),(0,[z23,z0,z3,z93,z4,z5,z6]),(1,[z0,z2,z3,z4,z60,z6]),(1,[z48,z2,z3,z4,z5,z49]),(0,[z2,z3,z4,z5,z49,z6,z41]),(0,[z0,z2,z3,z4,z5,z6,z550]),(0,[z302,z0,z2,z3,z4,z5,z6])],[(0,[z551,z0,z2,z3,z4,z5,z6]),(0,[z54,z0,z2,z93,z4,z5,z6]),(0,[z35,z0,z2,z3,z150,z5,z6]),(0,[z23,z0,z3,z4,z5,z6,z34]),(0,[z0,z2,z77,z3,z4,z45,z6])],[(0,[z0,z88,z2,z15,z4,z5,z6]),(0,[z0,z2,z3,z4,z150,z5,z6])],[(0,[z0,z3,z4,z5,z78,z6,z43]),(0,[z0,z3,z4,z5,z277,z78,z6]),(0,[z0,z2,z15,z3,z26,z4,z6]),(1,[z0,z2,z3,z4,z20,z6]),(0,[z0,z2,z3,z160,z5,z22,z6])],[(0,[z0,z2,z15,z4,z5,z205,z6]),(0,[z0,z2,z552,z3,z4,z5,z6]),(0,[z0,z2,z553,z3,z4,z5,z6])],[],[(1,[z0,z186,z3,z4,z5,z6]),(0,[z122,z2,z3,z4,z5,z6,z41])],[(0,[z0,z2,z296,z3,z4,z5,z6]),(0,[z554,z0,z2,z3,z4,z5,z6])],[(0,[z0,z167,z2,z3,z4,z45,z6]),(0,[z0,z2,z3,z4,z555,z5,z6]),(0,[z0,z2,z3,z4,z45,z17,z6]),(0,[z0,z2,z19,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z556])],[(0,[z0,z2,z3,z4,z484,z5,z6]),(0,[z188,z23,z0,z3,z4,z5,z6]),(0,[z0,z31,z3,z4,z5,z78,z6]),(0,[z0,z2,z3,z4,z557,z5,z6]),(1,[z262,z2,z3,z4,z5,z6]),(0,[z0,z427,z25,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z6,z558]),(0,[z0,z2,z3,z26,z155,z4,z6]),(0,[z23,z0,z2,z3,z5,z22,z6]),(1,[z0,z2,z3,z4,z95,z6]),(0,[z0,z559,z2,z3,z4,z5,z6])],[(0,[z0,z3,z4,z5,z78,z6,z18])],[(0,[z0,z2,z3,z4,z5,z560,z6]),(0,[z76,z0,z2,z3,z5,z22,z6]),(0,[z0,z2,z3,z4,z259,z5,z6]),(0,[z0,z2,z212,z3,z4,z45,z6]),(0,[z0,z2,z3,z4,z45,z80,z6])],[(0,[z55,z0,z2,z4,z5,z37,z6]),(0,[z0,z2,z561,z3,z4,z5,z6]),(0,[z196,z23,z0,z3,z4,z5,z6])],[(0,[z70,z2,z3,z4,z5,z49,z6]),(0,[z0,z171,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z562,z5,z6]),(0,[z8,z0,z2,z3,z4,z5,z49]),(0,[z0,z88,z2,z3,z32,z5,z6]),(0,[z0,z2,z563,z3,z4,z5,z6])],[(1,[z55,z2,z69,z4,z5,z6]),(0,[z0,z564,z2,z3,z4,z5,z6]),(0,[z0,z66,z84,z3,z4,z5,z6]),(1,[z97,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z504,z45,z6]),(1,[z0,z2,z3,z5,z355,z6])],[(0,[z57,z2,z208,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z6]),(0,[z48,z0,z2,z288,z4,z5,z6]),(0,[z0,z2,z3,z26,z4,z81,z6]),(0,[z23,z0,z15,z3,z4,z5,z6]),(0,[z0,z2,z162,z3,z4,z5,z6])],[(0,[z23,z0,z3,z4,z94,z5,z6]),(0,[z48,z0,z2,z413,z4,z5,z6])],[(0,[z0,z565,z2,z3,z4,z5,z6])],[(0,[z91,z2,z3,z4,z5,z49,z6])],[(0,[z0,z2,z3,z566,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z52]),(0,[z8,z0,z2,z4,z5,z37,z6]),(0,[z0,z2,z3,z4,z337,z5,z6]),(0,[z0,z2,z19,z3,z4,z279,z6]),(0,[z0,z2,z3,z4,z45,z22,z6])],[(0,[z0,z2,z3,z4,z5,z5,z6]),(0,[z140,z23,z0,z3,z4,z5,z6])],[(0,[z0,z3,z4,z5,z78,z6,z567]),(0,[z0,z2,z3,z4,z221,z5,z6]),(1,[z0,z2,z4,z45,z37,z6])],[(0,[z0,z2,z3,z4,z5,z6,z448])],[(0,[z0,z116,z208,z3,z4,z5,z6]),(0,[z283,z0,z2,z3,z32,z5,z6])]],
   [[(0,[z55,z0,z3,z4,z5,z78,z6]),(1,[z0,z2,z485,z4,z5,z6]),(0,[z0,z66,z3,z4,z5,z81,z6])],[(0,[z0,z2,z3,z4,z5,z6,z568]),(0,[z0,z569,z2,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z78,z6,z41]),(0,[z570,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z322,z4,z5,z6])],[(0,[z0,z2,z208,z3,z4,z5,z6]),(0,[z70,z0,z3,z4,z5,z78,z6]),(0,[z0,z2,z571,z3,z4,z5,z6]),(0,[z0,z116,z3,z21,z4,z5,z6]),(0,[z0,z2,z3,z4,z9,z6,z18]),(0,[z0,z2,z3,z32,z5,z78,z6]),(0,[z0,z2,z572,z3,z4,z5,z6]),(0,[z0,z2,z3,z146,z4,z45,z6])],[(1,[z0,z2,z3,z535,z5,z6]),(0,[z0,z138,z2,z16,z4,z5,z6])],[],[(0,[z46,z2,z3,z4,z5,z49,z6]),(0,[z0,z2,z3,z573,z4,z5,z6]),(0,[z0,z2,z3,z21,z4,z5,z6]),(0,[z35,z0,z2,z15,z4,z5,z6]),(0,[z0,z2,z3,z574,z4,z5,z6])],[(0,[z0,z575,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z93,z4,z5,z6]),(0,[z0,z2,z184,z3,z4,z5,z6]),(0,[z0,z2,z4,z80,z5,z37,z6])],[(0,[z245,z0,z2,z3,z4,z5,z6]),(0,[z64,z0,z2,z4,z5,z37,z6]),(0,[z8,z2,z3,z4,z5,z6,z34]),(0,[z8,z0,z3,z4,z5,z78,z6]),(0,[z0,z138,z2,z21,z4,z5,z6]),(0,[z0,z2,z15,z4,z408,z5,z6])],[(0,[z211,z0,z2,z3,z4,z205,z6]),(0,[z0,z2,z3,z300,z4,z5,z6]),(0,[z0,z2,z4,z221,z5,z37,z6])],[(0,[z55,z0,z2,z3,z4,z45,z6]),(0,[z0,z2,z3,z26,z4,z94,z6]),(0,[z0,z2,z212,z3,z85,z5,z6])],[(0,[z0,z138,z3,z21,z4,z5,z6]),(0,[z0,z2,z576,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z298,z6])],[(0,[z0,z2,z4,z5,z37,z37,z6]),(1,[z151,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z577,z5,z6]),(0,[z0,z116,z3,z4,z5,z81,z6]),(0,[z0,z2,z3,z4,z5,z191,z6])],[(0,[z70,z2,z3,z4,z5,z205,z6]),(0,[z203,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z15,z77,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z578,z6]),(0,[z0,z2,z3,z45,z5,z22,z6])],[(0,[z2,z3,z4,z94,z5,z205,z6]),(0,[z0,z2,z3,z579,z4,z5,z6]),(0,[z8,z0,z2,z3,z4,z5,z98]),(0,[z0,z2,z580,z3,z4,z5,z6]),(0,[z0,z2,z163,z16,z4,z5,z6])]],
   [[(0,[z23,z55,z0,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z81,z6])],[(0,[z470,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z4,z5,z510,z6]),(0,[z0,z2,z3,z4,z581,z5,z6]),(0,[z0,z2,z3,z4,z80,z157,z6])],[(0,[z8,z0,z2,z3,z4,z45,z6]),(0,[z0,z2,z16,z3,z4,z5,z6]),(0,[z35,z0,z2,z3,z32,z5,z6]),(0,[z0,z2,z4,z5,z487,z37,z6]),(1,[z0,z2,z396,z4,z5,z6])],[(0,[z0,z66,z2,z3,z4,z5,z6]),(0,[z463,z0,z2,z3,z4,z45,z6])],[(0,[z2,z3,z4,z5,z49,z6,z52]),(0,[z0,z2,z582,z3,z4,z5,z6]),(0,[z583,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z221,z5,z22,z6])],[(0,[z2,z3,z4,z5,z205,z49,z6]),(0,[z2,z3,z85,z4,z5,z49,z6]),(0,[z0,z2,z3,z4,z5,z6,z584]),(0,[z0,z2,z3,z32,z5,z157,z6])],[(0,[z0,z3,z4,z5,z6,z299,z98]),(1,[z0,z66,z3,z4,z81,z6]),(1,[z0,z2,z3,z5,z22,z6]),(0,[z0,z2,z261,z3,z4,z149,z6]),(0,[z0,z2,z3,z4,z45,z6,z52])],[(0,[z0,z2,z3,z4,z585,z5,z6]),(0,[z0,z2,z3,z4,z5,z586,z6]),(0,[z0,z2,z77,z3,z4,z157,z6]),(1,[z0,z2,z3,z56,z5,z6])],[(1,[z0,z3,z4,z5,z6,z131])],[(0,[z8,z2,z3,z4,z94,z5,z6]),(0,[z0,z2,z3,z4,z587,z5,z6]),(0,[z0,z3,z4,z5,z115,z78,z6]),(1,[z0,z2,z3,z32,z5,z22])],[(0,[z0,z2,z588,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z285,z6]),(0,[z151,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z61,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z589,z6]),(0,[z0,z2,z3,z4,z45,z6,z18])],[(0,[z0,z2,z3,z4,z5,z590,z6]),(0,[z23,z0,z3,z4,z5,z49,z6]),(0,[z0,z2,z3,z4,z5,z6,z591])],[(0,[z0,z2,z592,z3,z4,z5,z6]),(0,[z0,z212,z3,z4,z5,z78,z6]),(0,[z0,z2,z25,z3,z5,z22,z6])],[(1,[z0,z2,z3,z5,z319,z6]),(1,[z0,z2,z3,z4,z403,z6])],[(0,[z23,z0,z66,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z593,z5,z6]),(0,[z0,z2,z4,z5,z157,z37,z6]),(0,[z103,z2,z3,z4,z5,z6,z34])]],
   [[(0,[z2,z3,z93,z4,z42,z5,z6]),(0,[z0,z2,z594,z3,z4,z5,z6]),(0,[z0,z116,z2,z3,z4,z5,z6])],[(0,[z211,z0,z2,z3,z26,z4,z6]),(0,[z2,z3,z4,z5,z49,z6,z34]),(0,[z0,z2,z3,z4,z595,z5,z6]),(0,[z0,z2,z4,z5,z37,z387,z6])],[(0,[z76,z0,z2,z3,z42,z5,z6]),(1,[z211,z2,z3,z4,z94,z6]),(1,[z0,z2,z413,z4,z5,z6]),(0,[z0,z3,z4,z45,z5,z78,z6]),(0,[z0,z2,z15,z4,z5,z37,z6]),(1,[z0,z158,z3,z4,z5,z6])],[(0,[z0,z2,z2,z3,z4,z5,z6]),(0,[z0,z2,z596,z3,z4,z5,z6]),(1,[z8,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z49,z6,z107]),(0,[z0,z2,z3,z597,z4,z5,z6]),(0,[z0,z2,z3,z4,z45,z6,z34]),(0,[z0,z2,z82,z3,z4,z5,z6])],[(0,[z57,z0,z2,z3,z5,z22,z6]),(0,[z598,z0,z2,z3,z4,z5,z6]),(0,[z23,z0,z3,z242,z4,z5,z6])],[(0,[z599,z0,z2,z3,z4,z5,z6]),(0,[z23,z23,z0,z3,z4,z5,z6])],[(0,[z211,z70,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z172,z5,z6]),(0,[z0,z3,z4,z9,z5,z81,z6]),(0,[z89,z0,z2,z3,z146,z5,z6]),(0,[z0,z2,z3,z32,z4,z5,z6]),(0,[z0,z2,z3,z26,z4,z5,z6])],[(0,[z0,z66,z2,z3,z4,z81,z6])],[(0,[z0,z2,z3,z93,z4,z45,z6]),(0,[z76,z0,z2,z3,z4,z600,z6]),(0,[z84,z2,z3,z4,z5,z49,z6]),(0,[z0,z2,z3,z4,z5,z6,z601]),(0,[z0,z602,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z181,z4,z6]),(0,[z0,z2,z603,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z604,z6])],[(0,[z23,z46,z0,z3,z4,z5,z6]),(0,[z23,z0,z69,z3,z4,z5,z6]),(0,[z0,z138,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z605,z4,z5,z6])],[(0,[z0,z47,z2,z15,z4,z5,z6])],[(0,[z362,z8,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z606,z5,z6]),(0,[z0,z603,z3,z4,z5,z78,z6]),(0,[z0,z2,z3,z4,z45,z6,z41])],[(0,[z211,z2,z3,z4,z42,z5,z6]),(0,[z48,z0,z371,z3,z4,z5,z6]),(0,[z0,z2,z16,z4,z221,z5,z6]),(0,[z0,z2,z3,z4,z607,z5,z6])],[(1,[z0,z2,z36,z4,z5,z6]),(0,[z0,z2,z3,z85,z5,z22,z6]),(0,[z0,z2,z3,z4,z5,z608,z6]),(0,[z0,z2,z3,z4,z609,z5,z6]),(0,[z0,z2,z3,z4,z610,z5,z6])],[(1,[z0,z313,z3,z4,z5,z6]),(0,[z48,z0,z2,z3,z26,z4,z6]),(0,[z2,z16,z3,z4,z5,z49,z6]),(0,[z0,z88,z2,z3,z5,z22,z6]),(0,[z0,z2,z3,z4,z611,z5,z6]),(0,[z0,z2,z612,z3,z4,z5,z6]),(0,[z0,z2,z3,z5,z22,z37,z6])],[(0,[z0,z3,z4,z5,z78,z6,z52])]],
   [[(0,[z0,z613,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z42,z45,z6]),(0,[z2,z3,z73,z4,z5,z49,z6]),(1,[z23,z3,z4,z5,z49,z6]),(0,[z0,z2,z3,z32,z221,z5,z6]),(0,[z0,z2,z15,z85,z4,z5,z6]),(0,[z0,z2,z3,z4,z17,z5,z6])],[(0,[z2,z3,z4,z17,z5,z49,z6]),(1,[z51,z2,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z81,z78,z6])],[(0,[z0,z2,z3,z4,z5,z614,z6]),(0,[z8,z2,z209,z3,z4,z5,z6]),(0,[z0,z2,z15,z4,z9,z5,z6]),(0,[z0,z2,z163,z4,z5,z157,z6]),(1,[z0,z2,z3,z146,z80,z6]),(0,[z0,z2,z25,z3,z4,z5,z52]),(1,[z2,z450,z3,z4,z5,z6])],[(0,[z615,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z37,z6,z98]),(0,[z0,z3,z155,z4,z150,z5,z6]),(0,[z0,z2,z4,z150,z5,z37,z6]),(0,[z0,z616,z2,z3,z4,z5,z6]),(1,[z0,z2,z15,z32,z5,z6]),(0,[z617,z0,z2,z3,z4,z5,z6])],[(0,[z55,z2,z3,z4,z5,z49,z6]),(0,[z211,z2,z3,z4,z94,z5,z6]),(1,[z65,z2,z3,z4,z5,z6]),(0,[z0,z2,z163,z3,z4,z5,z6]),(0,[z188,z0,z2,z4,z5,z37,z6]),(1,[z0,z2,z4,z5,z33,z6])],[(0,[z618,z0,z2,z3,z4,z5,z6]),(0,[z54,z0,z2,z3,z26,z4,z6]),(0,[z23,z0,z3,z4,z5,z205,z6]),(0,[z0,z2,z3,z619,z4,z5,z6]),(0,[z0,z2,z261,z3,z4,z45,z6]),(1,[z0,z2,z90,z4,z5,z6])],[(0,[z0,z47,z2,z3,z32,z5,z6]),(0,[z8,z55,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z73,z4,z45,z6])],[(0,[z2,z3,z4,z94,z5,z49,z6]),(0,[z0,z2,z3,z4,z5,z6,z620])],[(0,[z0,z2,z621,z3,z4,z5,z6]),(0,[z0,z2,z15,z3,z4,z45,z6]),(0,[z0,z497,z261,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z445,z52])],[(0,[z0,z2,z3,z4,z622,z5,z6]),(0,[z0,z2,z3,z155,z5,z22,z6]),(0,[z0,z2,z3,z623,z4,z5,z6])],[(1,[z0,z2,z3,z4,z263,z6])],[(0,[z0,z3,z4,z5,z78,z6,z34])],[(0,[z54,z0,z2,z69,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z49,z6]),(0,[z2,z261,z3,z4,z5,z49,z6]),(0,[z89,z0,z2,z3,z4,z80,z6])],[(0,[z0,z2,z624,z3,z4,z5,z6]),(0,[z0,z2,z625,z3,z4,z5,z6]),(1,[z0,z559,z3,z4,z5,z6]),(0,[z0,z2,z31,z4,z5,z157,z6]),(0,[z89,z0,z2,z411,z4,z5,z6])],[(0,[z0,z2,z3,z4,z600,z5,z6]),(1,[z0,z2,z99,z4,z5,z6]),(0,[z0,z2,z3,z4,z446,z5,z6])]],
   [[(0,[z0,z2,z626,z3,z4,z5,z6]),(0,[z23,z8,z2,z3,z4,z5,z6]),(0,[z2,z3,z21,z4,z5,z49,z6]),(0,[z0,z2,z3,z4,z627,z5,z6]),(0,[z0,z2,z3,z4,z80,z81,z6]),(0,[z0,z2,z3,z4,z5,z628,z6]),(0,[z2,z3,z4,z5,z6,z111,z62]),(0,[z0,z167,z2,z251,z4,z5,z6]),(0,[z0,z2,z163,z3,z221,z5,z6]),(0,[z0,z2,z31,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z504,z5,z6]),(0,[z0,z2,z3,z341,z4,z5,z6]),(1,[z0,z2,z3,z629,z5,z6])],[(0,[z55,z2,z69,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z630,z5,z6]),(0,[z0,z2,z3,z442,z5,z6,z62]),(0,[z0,z2,z25,z3,z26,z4,z5])],[],[(0,[z23,z0,z116,z3,z4,z5,z6]),(0,[z0,z2,z3,z32,z5,z81,z6]),(0,[z0,z84,z2,z3,z5,z22,z6])],[(0,[z0,z2,z631,z3,z4,z5,z6]),(0,[z2,z261,z192,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z168,z45,z6])],[(0,[z0,z2,z3,z4,z5,z632,z6]),(0,[z0,z2,z15,z19,z4,z5,z6]),(1,[z0,z2,z3,z26,z22,z6])],[(0,[z46,z0,z208,z3,z4,z5,z6])],[(1,[z0,z2,z3,z4,z71,z6])],[(0,[z633,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z634]),(0,[z0,z2,z3,z68,z4,z5,z6]),(0,[z0,z2,z483,z3,z4,z5,z6]),(0,[z0,z2,z329,z3,z26,z4,z6])],[(0,[z8,z2,z69,z3,z4,z5,z6]),(0,[z0,z2,z15,z4,z5,z6,z98]),(0,[z0,z2,z100,z3,z4,z5,z6]),(0,[z234,z2,z3,z4,z5,z6,z52])],[(0,[z35,z0,z2,z3,z5,z22,z6]),(1,[z23,z0,z3,z4,z5,z6]),(1,[z0,z2,z3,z442,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z635]),(0,[z0,z2,z3,z636,z4,z5,z6]),(0,[z0,z2,z3,z5,z22,z397,z6])],[(0,[z0,z2,z3,z4,z5,z277,z6]),(1,[z0,z2,z3,z4,z600,z6]),(0,[z0,z2,z239,z3,z4,z5,z6]),(0,[z0,z2,z77,z4,z221,z5,z6]),(0,[z0,z2,z3,z26,z4,z221,z6]),(0,[z0,z2,z15,z4,z45,z5,z6]),(0,[z0,z2,z450,z3,z4,z5,z6])],[(0,[z76,z0,z313,z3,z4,z5,z6]),(0,[z0,z637,z2,z3,z4,z5,z6]),(0,[z0,z2,z638,z3,z4,z5,z6]),(1,[z0,z3,z4,z45,z78,z6]),(0,[z0,z559,z212,z3,z4,z5,z6]),(0,[z89,z0,z2,z15,z4,z5,z6])],[(0,[z639,z0,z2,z3,z4,z5,z6]),(1,[z46,z47,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z640,z5,z6]),(0,[z8,z2,z3,z254,z4,z5,z6]),(0,[z0,z65,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z641,z6]),(0,[z0,z547,z19,z3,z4,z5,z6]),(0,[z0,z2,z32,z4,z5,z37,z6]),(0,[z0,z2,z26,z4,z5,z37,z6])]],
   [[(0,[z8,z46,z2,z3,z4,z5,z6])],[(0,[z0,z2,z642,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z333,z37,z6]),(1,[z89,z0,z2,z3,z6,z18]),(0,[z0,z2,z3,z4,z5,z6,z335])],[(0,[z0,z2,z19,z3,z32,z5,z6]),(0,[z0,z97,z2,z3,z4,z5,z6])],[(0,[z0,z643,z2,z3,z4,z5,z6])],[(0,[z0,z2,z644,z3,z4,z5,z6])],[(0,[z0,z2,z231,z3,z4,z5,z6]),(1,[z0,z2,z15,z4,z5,z41]),(0,[z0,z2,z3,z80,z5,z22,z6])],[(0,[z2,z208,z3,z4,z5,z49,z6]),(0,[z0,z645,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z489,z6]),(0,[z0,z2,z3,z5,z22,z6,z98]),(1,[z0,z2,z3,z4,z318,z6]),(1,[z0,z371,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z49,z49,z6])],[(0,[z2,z69,z3,z4,z5,z49,z6]),(0,[z70,z0,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z205,z6]),(0,[z0,z2,z163,z21,z4,z5,z6]),(0,[z0,z2,z646,z3,z4,z5,z6]),(0,[z0,z2,z350,z3,z26,z4,z6])],[(0,[z0,z2,z3,z4,z647,z5,z6]),(0,[z64,z0,z3,z4,z5,z78,z6]),(0,[z0,z2,z3,z13,z5,z6,z98]),(0,[z2,z19,z3,z4,z5,z49,z6]),(0,[z0,z138,z88,z3,z4,z5,z6]),(0,[z0,z2,z3,z527,z4,z5,z6]),(1,[z0,z2,z3,z26,z4,z6])],[(0,[z0,z2,z208,z15,z4,z5,z6]),(0,[z0,z116,z2,z3,z150,z5,z6]),(0,[z0,z2,z4,z5,z37,z78,z6]),(0,[z0,z2,z563,z3,z32,z5,z6])],[(0,[z2,z3,z4,z42,z5,z205,z6]),(0,[z211,z0,z2,z4,z5,z37,z6]),(0,[z0,z648,z2,z3,z4,z5,z6]),(0,[z89,z0,z2,z3,z32,z5,z6])],[(0,[z0,z2,z3,z4,z649,z5,z6]),(0,[z35,z0,z2,z3,z4,z50,z6]),(0,[z0,z2,z3,z26,z4,z6,z62])],[(0,[z378,z0,z2,z3,z4,z5,z6]),(0,[z2,z540,z3,z4,z5,z49,z6]),(0,[z59,z0,z2,z3,z5,z22,z6])],[(0,[z91,z0,z2,z3,z4,z5,z6]),(0,[z0,z650,z2,z3,z4,z5,z6]),(0,[z0,z2,z266,z4,z5,z37,z6]),(0,[z0,z651,z2,z3,z4,z5,z6])],[(0,[z652,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z69,z3,z26,z4,z6]),(0,[z463,z0,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z49,z6,z241]),(1,[z0,z2,z163,z85,z5,z6]),(0,[z0,z2,z653,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z45,z5,z52]),(0,[z0,z2,z3,z165,z5,z6,z52])],[(0,[z0,z2,z3,z32,z150,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z465,z5,z6]),(0,[z0,z2,z3,z5,z487,z22,z6]),(0,[z230,z0,z2,z3,z4,z45,z6])],[(0,[z0,z2,z3,z4,z654,z5,z6]),(0,[z48,z0,z2,z3,z4,z5,z49]),(0,[z0,z2,z3,z4,z655,z5,z6]),(0,[z0,z2,z68,z4,z5,z37,z6]),(0,[z0,z2,z533,z3,z4,z5,z6])],[(0,[z64,z0,z2,z3,z4,z45,z6])],[(0,[z656,z0,z2,z3,z4,z5,z6]),(0,[z0,z657,z2,z3,z4,z5,z6])],[(0,[z64,z2,z3,z4,z5,z205,z6]),(1,[z0,z2,z288,z4,z5,z6]),(0,[z2,z592,z3,z4,z5,z49,z6]),(0,[z0,z2,z3,z4,z5,z6,z458])],[(0,[z0,z2,z3,z658,z4,z5,z6]),(0,[z0,z2,z15,z163,z4,z5,z6]),(0,[z0,z2,z3,z322,z32,z5,z6])],[(0,[z57,z0,z2,z3,z26,z4,z6]),(0,[z0,z2,z208,z3,z32,z5,z6]),(0,[z0,z2,z659,z3,z4,z5,z6]),(0,[z0,z2,z3,z660,z4,z5,z6]),(0,[z89,z0,z2,z3,z4,z6,z18]),(0,[z0,z2,z3,z26,z4,z240,z6])],[(0,[z211,z0,z3,z4,z5,z78,z6]),(0,[z48,z0,z2,z4,z5,z37,z6]),(0,[z0,z2,z3,z4,z661,z5,z6]),(0,[z0,z2,z3,z4,z662,z5,z6]),(1,[z0,z84,z3,z4,z9,z6]),(0,[z0,z246,z2,z3,z4,z45,z6]),(0,[z0,z2,z373,z3,z26,z4,z6])],[(0,[z46,z0,z2,z3,z4,z5,z6]),(0,[z2,z25,z3,z4,z5,z49,z6]),(0,[z0,z2,z663,z3,z4,z5,z6]),(0,[z23,z89,z0,z3,z4,z5,z6]),(0,[z167,z2,z451,z3,z4,z5,z6]),(0,[z0,z152,z2,z3,z4,z5,z6])],[(0,[z664,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z21,z32,z5,z6]),(0,[z0,z167,z2,z3,z320,z5,z6]),(0,[z0,z3,z4,z80,z5,z78,z6]),(0,[z0,z2,z4,z221,z5,z157,z6]),(0,[z0,z2,z3,z26,z4,z17,z6]),(0,[z0,z2,z15,z261,z4,z5,z6])],[(0,[z0,z2,z478,z3,z4,z5,z6]),(0,[z0,z2,z3,z201,z4,z6,z98]),(0,[z24,z2,z261,z3,z4,z5,z6])],[(0,[z0,z3,z4,z221,z5,z78,z6])],[(0,[z0,z2,z3,z4,z665,z5,z6])],[(1,[z0,z3,z4,z5,z6,z299]),(0,[z23,z0,z25,z3,z4,z5,z6]),(0,[z0,z2,z163,z212,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z666]),(1,[z0,z2,z15,z5,z22,z6])],[(0,[z0,z2,z3,z4,z5,z667,z6]),(0,[z23,z0,z3,z4,z5,z37,z6]),(0,[z0,z3,z4,z5,z37,z78,z6]),(0,[z0,z2,z3,z32,z5,z6,z6]),(0,[z164,z0,z2,z3,z4,z5,z6])],[(0,[z54,z0,z2,z4,z5,z37,z6]),(0,[z0,z2,z3,z4,z668,z5,z6]),(0,[z0,z2,z15,z4,z5,z78,z6]),(0,[z0,z2,z526,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z80,z5,z6]),(0,[z0,z2,z3,z4,z5,z355,z6])]],
   [[(0,[z0,z47,z2,z3,z5,z22,z6]),(0,[z2,z3,z4,z5,z359,z49,z6]),(0,[z669,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z670]),(0,[z211,z0,z2,z3,z4,z45,z6]),(0,[z0,z2,z3,z26,z4,z30,z6])],[(0,[z0,z2,z3,z4,z45,z205,z6]),(0,[z0,z2,z3,z629,z4,z5,z6]),(0,[z385,z0,z2,z3,z26,z4,z6])],[],[(0,[z671,z0,z2,z3,z4,z5,z6]),(0,[z48,z0,z3,z4,z5,z78,z6]),(0,[z136,z23,z0,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z62])],[(0,[z0,z2,z672,z3,z4,z5,z6]),(0,[z23,z0,z2,z3,z26,z4,z6]),(0,[z0,z2,z77,z3,z4,z5,z6]),(0,[z673,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z80,z5,z6,z18])],[(0,[z0,z2,z16,z3,z32,z5,z6]),(0,[z0,z2,z3,z475,z4,z5,z6]),(0,[z0,z534,z3,z4,z5,z78,z6]),(0,[z0,z2,z3,z26,z4,z22,z6])],[(0,[z405,z0,z2,z3,z4,z5,z6]),(0,[z76,z0,z2,z3,z26,z4,z6]),(0,[z0,z116,z2,z15,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z359,z6]),(0,[z2,z3,z4,z5,z49,z6,z284]),(0,[z0,z2,z3,z4,z5,z6,z567])],[(0,[z0,z2,z3,z674,z4,z5,z6]),(0,[z0,z2,z3,z4,z71,z5,z6]),(1,[z0,z2,z326,z4,z5,z6])],[(1,[z0,z2,z3,z4,z446,z6])],[(0,[z54,z2,z3,z93,z4,z5,z6]),(0,[z48,z0,z2,z3,z4,z5,z98]),(0,[z0,z2,z3,z4,z5,z510,z6]),(0,[z2,z231,z3,z4,z5,z49,z6]),(0,[z0,z2,z3,z5,z22,z78,z6])],[(0,[z0,z2,z3,z4,z5,z675,z6]),(0,[z676,z0,z2,z3,z4,z5,z6]),(0,[z54,z0,z3,z4,z5,z78,z6]),(0,[z76,z70,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z535,z5,z6]),(0,[z0,z2,z677,z3,z4,z5,z6]),(0,[z0,z167,z2,z3,z4,z5,z6])],[(0,[z0,z2,z678,z3,z4,z5,z6]),(0,[z66,z2,z3,z4,z5,z49,z6]),(0,[z23,z0,z3,z85,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z679]),(1,[z0,z2,z336,z4,z5,z6])],[(0,[z680,z0,z2,z3,z4,z5,z6]),(0,[z48,z0,z2,z3,z4,z45,z6]),(0,[z0,z2,z3,z681,z4,z5,z6])],[(0,[z23,z0,z3,z4,z9,z5,z6])]],
   [[(0,[z0,z138,z2,z15,z4,z5,z6]),(0,[z0,z2,z212,z3,z4,z5,z6]),(1,[z122,z2,z3,z4,z5,z6]),(0,[z0,z2,z25,z326,z4,z5,z6])],[(0,[z23,z35,z0,z3,z4,z5,z6]),(0,[z0,z2,z15,z155,z4,z5,z6]),(0,[z0,z3,z4,z5,z157,z78,z6]),(0,[z0,z2,z261,z3,z4,z5,z6])],[(0,[z0,z682,z2,z3,z4,z5,z6]),(0,[z76,z2,z3,z4,z42,z5,z6]),(0,[z2,z580,z3,z4,z5,z49,z6]),(1,[z2,z3,z4,z45,z49,z6]),(0,[z0,z2,z3,z150,z5,z22,z6]),(0,[z0,z163,z3,z4,z5,z78,z6]),(0,[z0,z2,z15,z4,z5,z157,z6])],[(0,[z2,z3,z4,z42,z5,z49,z6]),(0,[z400,z2,z3,z4,z5,z6,z62]),(0,[z0,z2,z31,z3,z4,z17,z6])],[(0,[z0,z2,z3,z4,z683,z5,z6]),(0,[z0,z116,z2,z3,z32,z5,z6]),(0,[z684,z0,z2,z3,z4,z5,z6]),(0,[z0,z547,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z685,z5,z6]),(0,[z0,z2,z686,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z687]),(1,[z0,z2,z3,z527,z5,z6]),(0,[z0,z2,z3,z4,z160,z45,z6])],[(0,[z393,z0,z2,z3,z4,z5,z6]),(0,[z54,z0,z2,z3,z4,z45,z6]),(0,[z2,z3,z431,z4,z5,z49,z6]),(0,[z0,z84,z2,z3,z26,z4,z6]),(0,[z23,z0,z3,z4,z5,z389,z6]),(0,[z0,z25,z143,z3,z4,z5,z6])],[(0,[z0,z2,z3,z688,z4,z5,z6]),(0,[z0,z2,z396,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z45,z6,z308])],[],[(0,[z0,z2,z3,z4,z689,z5,z6]),(0,[z48,z0,z14,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z690,z5,z6]),(0,[z0,z2,z3,z32,z32,z5,z6]),(0,[z554,z0,z2,z3,z5,z22,z6])],[(0,[z0,z2,z212,z3,z221,z5,z6]),(0,[z0,z2,z3,z4,z420,z5,z6]),(0,[z0,z2,z19,z3,z5,z22,z6]),(0,[z0,z2,z25,z3,z629,z5,z6])],[(0,[z0,z2,z3,z691,z4,z5,z6]),(0,[z0,z2,z3,z5,z22,z542,z6])],[(0,[z0,z2,z3,z4,z692,z5,z6]),(0,[z64,z2,z3,z4,z5,z49,z6]),(0,[z0,z138,z2,z3,z32,z5,z6])],[(0,[z8,z2,z25,z3,z4,z5,z6]),(0,[z0,z2,z3,z5,z22,z157,z6]),(0,[z0,z2,z3,z4,z45,z204,z6])],[(0,[z8,z2,z3,z4,z5,z37,z6]),(0,[z2,z3,z146,z4,z5,z49,z6]),(0,[z339,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z22,z6])]],
   [[(0,[z2,z3,z93,z4,z5,z49,z6]),(0,[z0,z2,z3,z146,z4,z5,z6])],[(0,[z439,z0,z2,z3,z4,z5,z6]),(0,[z0,z3,z475,z4,z5,z78,z6]),(1,[z0,z2,z4,z5,z37,z6])],[(0,[z0,z2,z693,z3,z4,z5,z6]),(0,[z0,z427,z2,z3,z4,z5,z6]),(0,[z0,z2,z424,z3,z26,z4,z6])],[(0,[z694,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z205,z37,z6]),(0,[z222,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z85,z4,z5,z37,z6]),(0,[z89,z0,z2,z3,z5,z22,z6]),(1,[z104,z0,z3,z4,z5,z6])],[(0,[z0,z2,z3,z695,z4,z5,z6])],[(0,[z0,z2,z3,z32,z73,z5,z6])],[(0,[z23,z0,z3,z4,z5,z6,z98]),(0,[z35,z0,z2,z3,z4,z403,z6]),(0,[z0,z3,z4,z150,z5,z78,z6]),(0,[z23,z0,z407,z3,z4,z5,z6]),(0,[z0,z2,z3,z26,z4,z6,z18])],[(0,[z47,z2,z208,z3,z4,z5,z6]),(0,[z0,z2,z69,z4,z5,z37,z6]),(0,[z0,z2,z3,z4,z5,z6,z696]),(0,[z0,z2,z3,z4,z5,z319,z6]),(0,[z0,z2,z31,z15,z4,z5,z6])],[(0,[z55,z0,z2,z3,z4,z5,z6]),(0,[z0,z697,z2,z3,z4,z5,z6]),(0,[z0,z698,z2,z3,z4,z5,z6]),(0,[z0,z84,z116,z3,z4,z5,z6]),(0,[z23,z0,z3,z4,z45,z5,z6]),(1,[z0,z295,z3,z4,z5,z6])],[(0,[z0,z2,z3,z699,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z700]),(0,[z23,z0,z602,z3,z4,z5,z6]),(0,[z0,z2,z163,z3,z32,z5,z6]),(0,[z0,z2,z3,z32,z146,z5,z6])],[(0,[z0,z2,z3,z4,z5,z701,z6]),(0,[z0,z2,z212,z4,z221,z5,z6])],[(0,[z702,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z703,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z45,z49,z6])],[(0,[z211,z2,z3,z4,z5,z49,z6]),(0,[z0,z2,z3,z4,z5,z161,z6])],[(0,[z0,z2,z3,z4,z5,z704,z6]),(0,[z349,z0,z3,z4,z5,z78,z6]),(1,[z0,z2,z3,z32,z5,z34])],[(0,[z8,z2,z3,z85,z4,z5,z6]),(0,[z0,z2,z3,z4,z705,z5,z6]),(1,[z2,z101,z3,z4,z5,z6]),(0,[z0,z2,z15,z4,z221,z5,z6]),(0,[z0,z2,z3,z4,z199,z5,z6])],[(0,[z57,z0,z2,z4,z5,z37,z6]),(0,[z0,z706,z2,z3,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z3,z155,z5,z6,z567]),(0,[z0,z2,z3,z707,z5,z6]),(0,[z0,z2,z708,z4,z5,z6]),(0,[z0,z2,z212,z221,z5,z6]),(0,[z0,z2,z619,z4,z5,z37])],[(0,[z2,z3,z32,z26,z49,z6]),(0,[z2,z3,z4,z263,z49,z6]),(0,[z709,z2,z3,z4,z5,z6]),(0,[z0,z2,z15,z320,z5,z6]),(0,[z0,z32,z5,z37,z78,z6]),(0,[z0,z2,z4,z332,z37,z6])],[(0,[z0,z2,z3,z710,z5,z6]),(0,[z0,z3,z5,z285,z78,z6]),(0,[z0,z143,z3,z174,z5,z6])],[(0,[z8,z2,z3,z165,z5,z6]),(0,[z0,z2,z31,z22,z157,z6])],[(0,[z0,z478,z3,z4,z5,z6]),(0,[z0,z2,z15,z4,z5,z37]),(0,[z0,z2,z321,z5,z22,z6])],[(0,[z8,z2,z4,z5,z37,z6])],[(0,[z158,z3,z4,z5,z49,z6]),(0,[z711,z3,z4,z5,z78,z6]),(0,[z2,z15,z192,z4,z5,z6]),(0,[z2,z15,z4,z5,z6,z197])],[(0,[z64,z2,z3,z4,z205,z6])],[(0,[z23,z8,z261,z3,z4,z5])],[(0,[z0,z15,z4,z5,z78,z6]),(0,[z0,z712,z3,z4,z5,z6])],[(0,[z2,z713,z93,z4,z5,z6]),(0,[z2,z3,z713,z4,z5,z6]),(0,[z714,z2,z3,z4,z5,z6])],[(0,[z715,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z716]),(0,[z0,z2,z396,z4,z45,z6])],[(0,[z400,z2,z61,z4,z5,z6]),(0,[z0,z2,z3,z4,z717,z6]),(0,[z718,z2,z3,z32,z5,z6])],[(0,[z0,z288,z4,z5,z78,z6]),(0,[z2,z3,z4,z719,z5,z6])],[(0,[z0,z2,z219,z5,z22,z6]),(0,[z0,z3,z4,z332,z78,z6]),(0,[z0,z3,z4,z720,z78,z6])],[(0,[z0,z2,z3,z4,z484,z6]),(0,[z8,z2,z3,z4,z199,z6])],[(0,[z0,z721,z3,z4,z5,z6]),(0,[z0,z2,z129,z5,z319,z6]),(0,[z722,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z723,z6]),(0,[z0,z2,z3,z56,z45,z6])],[],[(0,[z8,z3,z4,z5,z78,z6]),(0,[z0,z2,z5,z319,z510,z6]),(0,[z2,z3,z5,z22,z6,z197])],[(0,[z54,z2,z185,z4,z5,z6]),(0,[z2,z3,z4,z190,z49,z6]),(0,[z2,z3,z56,z5,z49,z6]),(0,[z0,z2,z3,z322,z80,z6]),(0,[z103,z2,z3,z4,z298,z6])],[(0,[z0,z2,z15,z4,z5,z6]),(0,[z2,z321,z4,z5,z49,z6]),(0,[z35,z0,z3,z150,z50,z6]),(0,[z23,z0,z3,z144,z4,z5]),(0,[z23,z0,z26,z4,z37,z6])],[(0,[z0,z2,z3,z4,z724,z6]),(0,[z55,z69,z4,z5,z78,z6]),(0,[z0,z2,z3,z725,z5,z6]),(0,[z8,z2,z129,z4,z5,z6]),(0,[z0,z2,z4,z5,z726,z6]),(0,[z583,z0,z3,z150,z5,z6]),(0,[z0,z3,z5,z22,z78,z6])],[(0,[z0,z2,z90,z165,z5,z6]),(0,[z2,z450,z3,z174,z5,z6])],[(0,[z23,z0,z3,z4,z5,z444]),(0,[z89,z2,z3,z49,z6,z18]),(0,[z23,z310,z3,z4,z5,z6]),(0,[z727,z2,z4,z5,z37,z6])],[(0,[z2,z296,z3,z4,z5,z6]),(0,[z23,z0,z25,z3,z32,z5]),(0,[z0,z728,z3,z4,z5,z6])],[(0,[z0,z2,z4,z5,z729,z6]),(0,[z8,z2,z19,z4,z5,z37]),(0,[z8,z2,z3,z4,z5,z98]),(0,[z104,z0,z4,z5,z33,z6])],[],[(0,[z35,z0,z36,z150,z5,z6]),(0,[z2,z3,z4,z5,z6,z730]),(0,[z0,z158,z3,z4,z45,z6])],[(0,[z2,z326,z4,z5,z49,z6]),(0,[z0,z138,z21,z4,z5,z6]),(0,[z35,z51,z3,z150,z5,z6]),(0,[z0,z2,z45,z22,z37,z6])],[(0,[z0,z731,z3,z4,z5,z6]),(0,[z0,z2,z15,z45,z22,z6])],[(0,[z0,z2,z485,z4,z286,z6]),(0,[z23,z0,z3,z4,z71,z62]),(0,[z0,z2,z251,z5,z22,z6])],[(0,[z23,z0,z3,z4,z5,z641]),(0,[z0,z2,z130,z4,z5,z37]),(0,[z23,z3,z4,z5,z6,z123]),(0,[z0,z2,z162,z629,z5,z6])]],
   [[],[(0,[z0,z2,z3,z32,z5,z6]),(0,[z0,z732,z3,z4,z5,z6]),(0,[z23,z0,z3,z527,z5,z6]),(0,[z23,z0,z3,z442,z5,z62]),(0,[z0,z2,z3,z320,z95,z6]),(0,[z0,z2,z3,z636,z4,z45])],[(0,[z0,z2,z3,z733,z5,z6]),(0,[z0,z5,z22,z37,z78,z6])],[(0,[z8,z2,z15,z26,z4,z6]),(0,[z0,z2,z3,z734,z5,z6]),(0,[z0,z2,z4,z149,z37,z6])],[(0,[z0,z2,z735,z4,z5,z6])],[(0,[z0,z2,z3,z13,z201,z6]),(0,[z0,z14,z288,z4,z5,z6]),(0,[z2,z3,z4,z736,z5,z6])],[(0,[z0,z547,z3,z4,z5,z6]),(0,[z0,z2,z36,z4,z45,z6]),(0,[z2,z101,z3,z4,z446,z6])],[(0,[z0,z313,z3,z4,z45,z6]),(0,[z0,z644,z3,z150,z5,z6]),(0,[z450,z3,z4,z5,z78,z6]),(0,[z737,z2,z3,z4,z5,z6]),(0,[z97,z2,z321,z4,z5,z6])],[(0,[z2,z217,z93,z4,z5,z6]),(0,[z439,z2,z3,z320,z5,z6]),(0,[z0,z2,z3,z32,z738,z6])],[(0,[z122,z2,z3,z26,z4,z6]),(0,[z0,z3,z4,z332,z6,z108]),(0,[z0,z2,z146,z80,z37,z6]),(0,[z0,z739,z3,z32,z5,z6])],[(0,[z0,z3,z4,z5,z6,z740]),(0,[z0,z3,z4,z318,z6,z299])],[(0,[z2,z741,z3,z4,z5,z6]),(0,[z51,z2,z3,z4,z45,z6]),(0,[z262,z427,z3,z4,z5,z6])],[(0,[z2,z3,z73,z742,z5,z6])],[(0,[z8,z3,z4,z5,z6,z108]),(0,[z35,z0,z99,z150,z5,z6]),(0,[z24,z2,z336,z4,z5,z6])],[(0,[z0,z3,z4,z5,z78,z260]),(0,[z65,z2,z3,z4,z45,z6]),(0,[z23,z0,z3,z174,z5,z6]),(0,[z23,z0,z3,z26,z4,z62]),(0,[z24,z2,z3,z4,z263,z6])],[(0,[z8,z2,z26,z4,z37,z6]),(0,[z0,z3,z4,z150,z50,z6])],[(0,[z46,z47,z4,z5,z37,z6]),(0,[z0,z3,z4,z149,z78,z6])],[(0,[z0,z2,z176,z3,z32,z5]),(0,[z0,z2,z31,z4,z743,z6])],[(0,[z76,z2,z485,z42,z5,z6]),(0,[z0,z2,z3,z4,z5,z744]),(0,[z0,z3,z4,z45,z131,z52])],[(0,[z0,z565,z21,z4,z5,z6]),(0,[z0,z2,z3,z4,z745,z6])],[(0,[z234,z2,z3,z4,z5,z6]),(0,[z0,z116,z3,z40,z5,z6]),(0,[z0,z497,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z95,z6]),(0,[z2,z746,z3,z5,z22,z6])],[(0,[z0,z2,z3,z747,z5,z6]),(0,[z23,z0,z748,z4,z5,z6])],[(0,[z0,z2,z3,z4,z749,z6]),(0,[z2,z32,z5,z37,z49,z6]),(0,[z0,z3,z146,z80,z78,z6])],[(0,[z2,z3,z5,z285,z49,z6]),(0,[z0,z559,z3,z4,z45,z6]),(0,[z0,z295,z4,z5,z37,z6]),(0,[z0,z2,z4,z5,z750,z6]),(0,[z89,z0,z2,z3,z578,z6])],[(0,[z0,z2,z3,z751,z5,z6]),(0,[z23,z0,z3,z201,z4,z6]),(0,[z0,z371,z4,z5,z37,z6]),(0,[z0,z2,z99,z4,z45,z6]),(0,[z2,z752,z3,z4,z5,z6])],[(0,[z35,z0,z3,z423,z5,z6])],[(0,[z55,z2,z69,z4,z5,z6]),(0,[z0,z2,z61,z5,z22,z6])],[(0,[z439,z2,z3,z4,z5,z6])],[(0,[z8,z3,z26,z4,z78,z6]),(0,[z0,z2,z4,z403,z37,z6]),(0,[z0,z2,z44,z5,z37,z6]),(0,[z104,z0,z3,z26,z4,z6]),(0,[z0,z753,z3,z4,z5,z6])],[(0,[z0,z2,z754,z4,z5,z6]),(0,[z755,z2,z3,z4,z5,z6]),(0,[z151,z2,z321,z4,z5,z6])],[(0,[z0,z2,z3,z5,z756,z6]),(0,[z2,z15,z4,z5,z49,z6]),(0,[z0,z2,z187,z96,z5,z6]),(0,[z104,z0,z3,z32,z5,z34])],[(0,[z47,z3,z4,z5,z6,z458]),(0,[z0,z2,z15,z13,z5,z6]),(0,[z0,z138,z142,z4,z5,z6]),(0,[z2,z757,z3,z4,z5,z6])]],
   [[],[(0,[z0,z2,z3,z4,z758,z6]),(0,[z0,z2,z15,z4,z199,z41]),(0,[z3,z4,z5,z6,z131,z445])],[(0,[z2,z288,z4,z5,z49,z6]),(0,[z0,z167,z15,z4,z5,z78])],[(0,[z0,z116,z3,z498,z5,z6]),(0,[z23,z0,z219,z4,z5,z6]),(0,[z2,z3,z4,z332,z49,z6])],[(0,[z208,z3,z4,z5,z667,z6]),(0,[z0,z2,z3,z4,z759,z6]),(0,[z8,z2,z3,z13,z5,z98]),(0,[z23,z0,z3,z4,z45,z6]),(0,[z0,z2,z3,z442,z45,z6])],[(0,[z0,z760,z3,z4,z5,z6]),(0,[z186,z3,z4,z5,z49,z6]),(0,[z0,z317,z3,z5,z22,z6])],[(0,[z0,z2,z77,z4,z555,z6])],[(0,[z0,z2,z3,z535,z5,z6]),(0,[z761,z2,z3,z4,z5,z6]),(0,[z2,z101,z3,z26,z4,z6]),(0,[z0,z2,z373,z4,z17,z6]),(0,[z2,z762,z3,z4,z5,z6])],[(0,[z378,z2,z3,z4,z172,z6]),(0,[z0,z2,z129,z4,z318,z6]),(0,[z23,z0,z3,z32,z45,z5]),(0,[z0,z3,z4,z5,z78,z763]),(0,[z0,z2,z15,z32,z26,z6])],[(0,[z8,z2,z3,z174,z5,z6]),(0,[z23,z0,z3,z5,z198,z6]),(0,[z0,z3,z44,z5,z78,z6]),(0,[z0,z764,z3,z4,z5,z6])],[(0,[z0,z2,z765,z4,z5,z6]),(0,[z362,z2,z3,z259,z5,z6]),(0,[z2,z3,z5,z22,z49,z6]),(0,[z0,z4,z45,z37,z78,z6])],[(0,[z0,z2,z766,z4,z5,z6]),(0,[z0,z2,z3,z767,z5,z6]),(0,[z0,z66,z4,z81,z37,z6]),(0,[z0,z3,z4,z9,z768,z6]),(0,[z769,z2,z3,z4,z5,z6]),(0,[z0,z2,z563,z68,z5,z6])],[(0,[z0,z3,z4,z5,z6,z770]),(0,[z0,z313,z3,z4,z286,z6]),(0,[z2,z3,z4,z5,z6,z771]),(0,[z0,z2,z61,z181,z4,z6]),(0,[z0,z3,z4,z11,z6,z335])],[(0,[z0,z772,z3,z4,z5,z6]),(0,[z0,z2,z15,z347,z5,z6]),(0,[z0,z2,z3,z484,z22,z6]),(0,[z23,z0,z82,z4,z5,z6])],[(0,[z0,z116,z3,z26,z155,z6]),(0,[z0,z2,z25,z26,z4,z37])],[(0,[z35,z0,z3,z150,z403,z6]),(0,[z23,z439,z3,z4,z5,z6]),(0,[z0,z167,z3,z32,z5,z78]),(0,[z243,z2,z273,z4,z5,z6])],[],[(0,[z0,z2,z773,z4,z5,z6]),(0,[z0,z2,z144,z4,z5,z37])],[(0,[z0,z2,z3,z4,z774,z6]),(0,[z0,z2,z3,z4,z775,z6])],[(0,[z0,z2,z3,z5,z22,z558]),(0,[z23,z65,z3,z4,z5,z6]),(0,[z23,z0,z251,z4,z5,z6])],[(1,[z776,z3,z4,z5,z6]),(0,[z8,z2,z321,z4,z5,z6])],[(0,[z23,z0,z3,z109,z5,z6])],[(0,[z0,z2,z777,z4,z5,z6])],[(0,[z2,z5,z22,z37,z49,z6]),(0,[z0,z2,z3,z4,z778,z6]),(0,[z0,z3,z4,z193,z78,z6]),(0,[z302,z2,z3,z5,z22,z6])],[(0,[z0,z2,z148,z3,z32,z5]),(0,[z2,z3,z4,z5,z49,z292]),(0,[z59,z2,z3,z254,z5,z6])],[(0,[z167,z3,z4,z5,z49,z78]),(0,[z0,z2,z5,z285,z354,z6]),(0,[z0,z2,z3,z4,z190,z6]),(0,[z0,z145,z4,z5,z115,z6])],[(0,[z0,z2,z176,z4,z5,z37]),(0,[z0,z2,z3,z4,z5,z779]),(0,[z0,z2,z3,z4,z780,z6]),(0,[z0,z2,z3,z5,z781,z6]),(0,[z0,z2,z3,z181,z22,z6]),(0,[z0,z2,z82,z26,z4,z6])],[(0,[z2,z3,z4,z324,z205,z6])],[(0,[z0,z14,z3,z26,z4,z6]),(0,[z0,z2,z326,z174,z5,z6])],[(0,[z2,z3,z4,z5,z6,z782])],[(0,[z8,z2,z219,z4,z5,z6]),(0,[z64,z2,z15,z4,z205,z6]),(0,[z0,z2,z3,z44,z45,z6])],[]],
   [[(0,[z76,z313,z3,z42,z5,z6]),(0,[z783,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z784,z5,z6]),(0,[z785,z2,z3,z4,z5,z6]),(0,[z0,z2,z5,z22,z179,z6]),(0,[z786,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z5,z49,z787]),(0,[z23,z0,z32,z5,z37,z6])],[(0,[z0,z2,z3,z5,z319,z6]),(0,[z0,z167,z3,z4,z95,z78]),(0,[z0,z15,z4,z5,z37,z78]),(0,[z788,z2,z3,z4,z5,z6]),(0,[z122,z2,z4,z5,z37,z6])],[(0,[z0,z2,z3,z789,z5,z6]),(0,[z0,z2,z790,z4,z5,z6]),(0,[z0,z88,z16,z5,z22,z6]),(0,[z0,z3,z597,z4,z5,z78]),(0,[z0,z2,z4,z743,z157,z6])],[(0,[z8,z2,z3,z5,z198,z6])],[(0,[z2,z3,z4,z149,z49,z6]),(0,[z791,z2,z3,z4,z5,z6])],[(0,[z0,z2,z413,z4,z5,z6]),(0,[z792,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z80,z173,z6])],[(0,[z618,z2,z3,z42,z5,z6]),(0,[z23,z0,z4,z5,z37,z62]),(0,[z0,z2,z793,z4,z5,z6]),(0,[z794,z2,z3,z4,z5,z6]),(0,[z0,z795,z3,z4,z5,z6])],[(0,[z0,z2,z3,z796,z5,z6]),(0,[z0,z2,z3,z32,z181,z6]),(0,[z0,z167,z3,z4,z5,z763]),(0,[z0,z2,z15,z32,z5,z37]),(0,[z97,z317,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z797,z6])],[(0,[z23,z0,z3,z4,z286,z6]),(0,[z0,z2,z798,z4,z5,z6]),(0,[z0,z2,z3,z4,z799,z6]),(0,[z439,z167,z3,z4,z5,z78]),(0,[z0,z3,z4,z45,z6,z108])],[(0,[z54,z2,z415,z4,z5,z6]),(0,[z0,z2,z3,z26,z320,z6]),(0,[z0,z800,z3,z5,z22,z6])],[(0,[z0,z2,z3,z4,z801,z6]),(0,[z0,z2,z802,z4,z5,z6]),(0,[z434,z2,z3,z42,z5,z6]),(0,[z64,z2,z3,z32,z205,z6]),(0,[z2,z3,z146,z80,z49,z6]),(0,[z0,z3,z4,z5,z803,z6])],[(0,[z0,z2,z5,z22,z354,z6]),(0,[z122,z2,z3,z4,z199,z6])],[(0,[z2,z3,z4,z5,z6,z804]),(0,[z2,z451,z3,z4,z193,z6]),(0,[z0,z2,z3,z5,z22,z281])],[(0,[z805,z0,z3,z4,z5,z6]),(0,[z8,z2,z251,z4,z5,z6]),(0,[z0,z2,z3,z26,z45,z22])],[(0,[z0,z2,z806,z4,z5,z6]),(0,[z393,z208,z3,z4,z5,z6]),(0,[z122,z3,z4,z5,z78,z6]),(0,[z2,z807,z3,z4,z5,z6])],[(0,[z2,z3,z4,z45,z6,z123]),(0,[z158,z3,z4,z5,z6,z445])],[(0,[z0,z2,z808,z3,z4,z5]),(0,[z0,z2,z3,z5,z809,z6]),(0,[z0,z2,z266,z305,z4,z6])],[(0,[z0,z2,z4,z5,z810,z6]),(0,[z0,z2,z3,z811,z5,z6]),(0,[z0,z2,z326,z4,z45,z6])],[(0,[z0,z2,z3,z4,z812,z6]),(0,[z0,z186,z3,z4,z5,z6]),(0,[z0,z2,z4,z221,z190,z6])],[(0,[z0,z2,z3,z26,z629,z6])],[(0,[z70,z2,z3,z5,z364,z6]),(0,[z0,z2,z3,z4,z45,z455]),(0,[z104,z0,z4,z5,z37,z6])],[(0,[z813,z2,z3,z4,z5,z6]),(0,[z0,z2,z396,z4,z11,z6]),(0,[z0,z2,z336,z4,z45,z6])],[(0,[z0,z2,z3,z4,z814,z6]),(0,[z0,z2,z3,z536,z80,z6]),(0,[z0,z2,z3,z4,z815,z6]),(0,[z0,z2,z3,z4,z816,z6]),(0,[z0,z2,z3,z574,z80,z6]),(0,[z0,z2,z3,z146,z80,z6]),(0,[z0,z2,z25,z3,z32,z26])],[(0,[z8,z817,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z818]),(0,[z0,z2,z15,z32,z5,z6]),(0,[z819,z2,z3,z26,z4,z6])],[(1,[z0,z2,z4,z743,z6]),(0,[z547,z296,z3,z4,z5,z6]),(0,[z0,z2,z162,z26,z4,z6])],[(0,[z820,z0,z3,z4,z5,z6]),(0,[z0,z2,z90,z4,z5,z6])],[(0,[z0,z2,z821,z4,z5,z6]),(0,[z0,z2,z3,z5,z22,z578]),(0,[z0,z2,z3,z146,z30,z6])],[(0,[z8,z2,z32,z5,z37,z6]),(0,[z0,z2,z15,z4,z45,z52])],[(0,[z2,z3,z742,z42,z5,z6]),(0,[z0,z2,z822,z4,z5,z6]),(0,[z23,z192,z3,z4,z5,z6]),(0,[z237,z0,z2,z420,z5,z6]),(0,[z0,z547,z15,z4,z5,z6])],[(0,[z0,z2,z3,z823,z5,z6]),(0,[z2,z3,z44,z5,z49,z6]),(0,[z23,z0,z3,z4,z5,z550]),(0,[z151,z317,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z824]),(0,[z0,z2,z3,z322,z406,z6])],[(0,[z2,z4,z45,z37,z49,z6]),(0,[z2,z3,z4,z5,z825,z6]),(0,[z0,z2,z15,z5,z285,z6])]],
   [[(0,[z0,z15,z32,z5,z78,z6]),(0,[z2,z101,z4,z5,z37,z6])],[(0,[z0,z2,z3,z4,z45,z214]),(0,[z0,z2,z826,z4,z5,z6])],[(0,[z2,z3,z4,z5,z6,z827]),(0,[z2,z3,z4,z5,z6,z828]),(0,[z0,z4,z5,z354,z78,z6]),(0,[z310,z2,z3,z26,z4,z6])],[(0,[z829,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z286,z6]),(0,[z23,z8,z3,z4,z5,z49]),(0,[z2,z451,z239,z4,z5,z6]),(0,[z2,z192,z3,z26,z4,z6])],[(0,[z0,z2,z85,z5,z281,z6]),(0,[z0,z2,z3,z22,z20,z6]),(0,[z0,z2,z3,z629,z5,z6])],[(0,[z0,z2,z3,z830,z4,z6]),(0,[z0,z2,z3,z4,z831,z6]),(0,[z0,z2,z3,z832,z5,z6]),(0,[z0,z2,z4,z5,z744,z41])],[(0,[z434,z0,z2,z3,z6,z18])],[(0,[z451,z3,z4,z5,z78,z6]),(0,[z0,z2,z3,z165,z45,z6])],[(0,[z8,z3,z32,z5,z78,z6]),(0,[z833,z2,z3,z4,z5,z6]),(0,[z3,z4,z5,z78,z6,z123]),(0,[z0,z2,z4,z5,z834,z6]),(0,[z0,z2,z3,z32,z45,z52])],[(0,[z8,z2,z61,z4,z5,z6]),(0,[z0,z547,z3,z32,z5,z6])],[(0,[z0,z2,z15,z4,z95,z6]),(0,[z0,z497,z15,z4,z5,z6]),(0,[z234,z2,z15,z4,z5,z6])],[(0,[z2,z3,z4,z193,z49,z6]),(0,[z35,z0,z3,z835,z5,z6]),(0,[z23,z0,z541,z3,z4,z5])],[(0,[z8,z2,z836,z4,z5,z6]),(0,[z0,z186,z4,z221,z5,z6])],[(0,[z417,z0,z2,z3,z32,z5]),(0,[z0,z2,z129,z201,z4,z6])],[(0,[z0,z396,z4,z5,z6,z335])],[(0,[z0,z2,z3,z837,z5,z6]),(0,[z0,z2,z3,z4,z600,z6]),(0,[z70,z2,z3,z5,z397,z6])],[(0,[z0,z2,z4,z318,z37,z6]),(0,[z23,z0,z3,z4,z5,z506]),(0,[z0,z2,z4,z5,z37,z422]),(0,[z0,z838,z3,z4,z5,z6])],[(0,[z0,z2,z5,z319,z37,z6]),(0,[z439,z2,z15,z4,z5,z6])],[(0,[z8,z89,z2,z3,z6,z18]),(0,[z0,z839,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z840,z6]),(0,[z0,z2,z109,z5,z37,z6])],[(0,[z0,z3,z4,z5,z841,z6]),(0,[z0,z2,z842,z4,z5,z6]),(0,[z0,z2,z239,z4,z193,z6])],[(0,[z0,z2,z3,z5,z843,z6]),(0,[z8,z317,z3,z4,z5,z6]),(0,[z0,z14,z4,z5,z37,z6]),(0,[z0,z3,z155,z835,z5,z6])],[(0,[z844,z2,z3,z4,z5,z6]),(0,[z845,z2,z3,z4,z5,z6])],[(0,[z102,z2,z69,z4,z5,z6]),(0,[z0,z846,z3,z4,z5,z6]),(0,[z0,z2,z3,z5,z22,z545])],[(0,[z70,z2,z219,z4,z5,z6]),(0,[z245,z2,z128,z4,z5,z6]),(0,[z0,z2,z3,z32,z95,z6]),(0,[z0,z2,z432,z4,z157,z6]),(0,[z847,z0,z3,z4,z5,z6]),(0,[z234,z2,z3,z32,z5,z6]),(0,[z0,z497,z3,z32,z5,z6])],[(0,[z2,z176,z3,z4,z5,z49]),(0,[z8,z2,z15,z4,z5,z49]),(0,[z0,z2,z4,z5,z848,z6]),(0,[z0,z2,z396,z4,z5,z6]),(0,[z0,z849,z3,z4,z5,z6])],[(0,[z0,z371,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z105]),(0,[z0,z2,z3,z4,z850,z6]),(0,[z0,z2,z3,z4,z318,z6]),(0,[z0,z2,z129,z4,z45,z6])],[(0,[z23,z0,z15,z4,z45,z6]),(0,[z24,z2,z3,z4,z45,z6])],[(0,[z23,z0,z3,z4,z279,z6]),(0,[z2,z851,z3,z4,z5,z6]),(0,[z2,z3,z4,z45,z445,z52])],[(0,[z0,z2,z3,z600,z22,z6]),(0,[z0,z66,z3,z4,z81,z6]),(0,[z0,z2,z3,z4,z5,z763]),(0,[z0,z2,z3,z446,z22,z6])],[(0,[z0,z3,z4,z318,z78,z6]),(0,[z0,z2,z3,z60,z22,z6]),(0,[z23,z0,z3,z26,z4,z45]),(0,[z0,z2,z3,z56,z5,z6]),(0,[z0,z2,z19,z44,z5,z37]),(0,[z0,z2,z19,z4,z45,z37])],[(0,[z439,z2,z3,z32,z5,z6]),(0,[z89,z151,z2,z3,z6,z18]),(0,[z0,z158,z4,z5,z179,z6])]],
   [[(0,[z0,z2,z3,z314,z5,z22]),(0,[z0,z2,z4,z5,z852,z6]),(0,[z0,z3,z109,z5,z78,z6]),(0,[z0,z2,z3,z45,z198,z6])],[(0,[z0,z2,z853,z4,z5,z6]),(0,[z23,z8,z3,z4,z45,z6])],[(0,[z8,z427,z3,z4,z5,z6]),(0,[z0,z2,z3,z442,z26,z6]),(0,[z0,z2,z163,z272,z5,z6]),(0,[z0,z2,z4,z5,z854,z6])],[(0,[z8,z2,z3,z4,z5,z558])],[(0,[z0,z855,z3,z4,z5,z6]),(0,[z0,z856,z3,z4,z5,z6]),(0,[z0,z2,z857,z4,z5,z6]),(0,[z24,z2,z82,z4,z5,z6])],[(0,[z0,z2,z858,z4,z5,z6]),(0,[z103,z2,z3,z32,z5,z34])],[(0,[z8,z2,z3,z32,z5,z49]),(0,[z48,z2,z3,z347,z5,z49])],[(0,[z8,z2,z541,z3,z4,z5])],[(0,[z0,z2,z288,z4,z5,z6]),(0,[z0,z859,z3,z4,z5,z6]),(0,[z23,z0,z3,z32,z45,z6]),(0,[z2,z15,z4,z5,z6,z445]),(0,[z89,z0,z2,z321,z6,z18])],[(0,[z0,z2,z3,z860,z5,z6]),(0,[z0,z158,z3,z4,z5,z6])],[(0,[z2,z451,z3,z5,z22,z6]),(0,[z0,z2,z3,z32,z5,z477])],[(0,[z0,z2,z3,z4,z861,z6]),(0,[z470,z0,z15,z4,z5,z6]),(0,[z0,z84,z3,z4,z9,z6])],[(0,[z54,z2,z273,z4,z5,z6]),(0,[z0,z2,z4,z5,z862,z6]),(0,[z2,z863,z3,z4,z5,z6]),(0,[z0,z2,z411,z32,z5,z6])],[(0,[z0,z2,z3,z26,z355,z6])],[(0,[z0,z864,z3,z4,z5,z6])],[(0,[z0,z116,z3,z459,z5,z6]),(0,[z2,z865,z3,z4,z5,z6]),(0,[z23,z0,z3,z4,z11,z6]),(0,[z0,z2,z19,z109,z5,z37]),(0,[z0,z2,z866,z4,z5,z6])],[(0,[z0,z2,z15,z4,z190,z6]),(0,[z0,z2,z3,z867,z4,z6]),(0,[z0,z2,z163,z5,z270,z6]),(0,[z103,z2,z3,z4,z45,z6])],[(0,[z0,z3,z4,z5,z6,z299]),(0,[z0,z15,z483,z4,z5,z6]),(0,[z0,z2,z3,z32,z26,z34])],[(0,[z439,z2,z3,z4,z95,z6])],[(0,[z8,z88,z16,z4,z5,z6]),(0,[z0,z3,z4,z5,z6,z868])],[(0,[z0,z2,z869,z4,z5,z6]),(0,[z0,z256,z3,z44,z5,z6]),(0,[z2,z3,z5,z22,z6,z445])],[(0,[z0,z870,z3,z4,z5,z6]),(0,[z2,z15,z32,z5,z49,z6]),(0,[z0,z2,z3,z4,z720,z6])],[(0,[z211,z3,z4,z94,z78,z6]),(0,[z8,z2,z15,z4,z45,z6])],[(0,[z8,z2,z3,z4,z279,z6]),(0,[z2,z4,z5,z354,z49,z6]),(0,[z0,z2,z871,z4,z5,z6])],[(0,[z470,z0,z3,z32,z5,z6]),(0,[z0,z2,z32,z45,z37,z6])],[(0,[z51,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z480]),(0,[z23,z8,z0,z3,z32,z5]),(0,[z0,z84,z3,z121,z4,z6])],[],[(0,[z0,z2,z3,z4,z872,z6]),(0,[z0,z195,z3,z4,z332,z6]),(0,[z310,z2,z4,z5,z37,z6]),(0,[z0,z2,z3,z11,z22,z6])],[(0,[z65,z2,z3,z4,z5,z6]),(0,[z0,z873,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z33,z6])],[(0,[z0,z2,z3,z874,z5,z6]),(0,[z104,z3,z4,z5,z49,z6]),(0,[z0,z2,z3,z32,z190,z6]),(0,[z0,z2,z4,z157,z608,z6]),(0,[z2,z192,z4,z5,z37,z6])],[(0,[z70,z2,z3,z4,z286,z6]),(0,[z0,z2,z3,z4,z446,z6]),(0,[z24,z2,z3,z4,z149,z6])],[(0,[z48,z2,z3,z4,z484,z49]),(0,[z0,z2,z3,z875,z5,z6]),(0,[z876,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z877,z4,z5,z6]),(0,[z0,z427,z3,z629,z5,z6])],[(0,[z0,z2,z3,z5,z878,z6]),(0,[z0,z2,z879,z4,z5,z6]),(0,[z880,z2,z3,z4,z5,z6]),(0,[z23,z0,z3,z4,z45,z62])],[(0,[z2,z881,z3,z4,z5,z6]),(0,[z0,z882,z3,z4,z5,z6])],[(0,[z8,z2,z3,z32,z45,z6]),(0,[z0,z2,z3,z32,z5,z589]),(0,[z0,z483,z3,z5,z22,z6])],[(0,[z48,z2,z15,z4,z5,z49]),(0,[z0,z2,z3,z883,z4,z6]),(0,[z0,z2,z541,z3,z4,z45])],[(0,[z0,z2,z3,z4,z884,z6]),(0,[z70,z2,z3,z73,z45,z6]),(0,[z0,z2,z3,z13,z318,z6]),(0,[z0,z559,z3,z4,z5,z6]),(0,[z885,z2,z3,z4,z5,z6]),(0,[z89,z0,z2,z3,z161,z6]),(0,[z283,z0,z2,z3,z161,z6])],[(0,[z0,z2,z99,z4,z5,z6]),(0,[z0,z2,z4,z5,z37,z488])],[],[(0,[z0,z886,z3,z4,z5,z6]),(0,[z23,z0,z2,z15,z32,z5]),(0,[z310,z3,z4,z5,z78,z6]),(0,[z245,z2,z4,z5,z191,z6])],[(0,[z64,z2,z3,z4,z640,z6]),(0,[z2,z3,z4,z5,z887,z6]),(0,[z400,z2,z3,z5,z22,z6])],[(0,[z417,z57,z3,z4,z5,z6]),(0,[z2,z532,z3,z42,z5,z6])],[(0,[z211,z2,z3,z503,z4,z6]),(0,[z8,z2,z3,z4,z5,z578]),(0,[z35,z0,z3,z26,z150,z6]),(0,[z0,z2,z4,z5,z888,z6]),(0,[z0,z2,z3,z889,z4,z6])],[(0,[z0,z890,z3,z4,z5,z6]),(0,[z0,z891,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z892,z6])],[(0,[z2,z3,z442,z5,z6,z111]),(0,[z0,z2,z3,z5,z893,z34]),(0,[z124,z2,z3,z4,z504,z6])],[(0,[z0,z478,z485,z4,z5,z6]),(0,[z0,z2,z894,z4,z5,z6]),(0,[z2,z15,z4,z5,z197,z41]),(0,[z0,z2,z3,z174,z45,z6])],[(0,[z0,z88,z280,z4,z5,z6]),(0,[z0,z2,z3,z4,z71,z6]),(0,[z0,z15,z4,z5,z6,z335]),(0,[z310,z2,z19,z4,z5,z37]),(0,[z0,z2,z653,z3,z26,z4]),(0,[z0,z895,z3,z32,z5,z6])],[(0,[z0,z896,z3,z4,z5,z6]),(0,[z0,z2,z251,z527,z5,z6]),(0,[z0,z897,z3,z4,z5,z6]),(0,[z237,z0,z2,z200,z5,z6]),(0,[z0,z2,z3,z898,z4,z5])],[(0,[z57,z208,z3,z5,z22,z6]),(0,[z48,z2,z3,z32,z5,z49]),(0,[z0,z2,z239,z5,z22,z6])],[(0,[z0,z2,z3,z442,z5,z6])],[(0,[z2,z3,z4,z318,z49,z6]),(0,[z0,z2,z3,z899,z5,z6]),(0,[z900,z2,z3,z4,z5,z6]),(0,[z0,z2,z901,z4,z5,z6])],[],[(0,[z0,z2,z3,z26,z319,z6]),(0,[z2,z3,z109,z5,z49,z6]),(0,[z902,z2,z3,z4,z5,z6]),(0,[z0,z195,z3,z5,z22,z6])],[(0,[z903,z2,z3,z4,z5,z6]),(0,[z0,z904,z3,z5,z22,z6])],[(0,[z0,z2,z905,z4,z5,z6]),(0,[z906,z2,z3,z4,z5,z6]),(0,[z0,z186,z3,z32,z5,z6]),(0,[z0,z2,z907,z4,z5,z6]),(0,[z0,z2,z3,z22,z263,z6])],[(0,[z8,z3,z4,z5,z6,z335]),(0,[z89,z0,z2,z3,z6,z18]),(0,[z283,z0,z2,z3,z6,z18])],[(0,[z35,z0,z3,z150,z45,z6]),(0,[z0,z3,z4,z5,z78,z496]),(0,[z0,z3,z165,z5,z78,z6]),(0,[z0,z2,z321,z4,z45,z6]),(0,[z262,z143,z3,z4,z5,z6])],[(0,[z0,z3,z4,z5,z6,z908]),(0,[z48,z2,z3,z4,z60,z49]),(0,[z23,z234,z3,z4,z5,z6])],[(0,[z0,z2,z909,z4,z5,z6]),(0,[z8,z2,z31,z4,z157,z6]),(0,[z910,z2,z3,z4,z5,z6]),(0,[z23,z0,z3,z45,z22,z6]),(0,[z400,z2,z3,z181,z4,z6]),(0,[z0,z2,z212,z26,z221,z6]),(0,[z0,z2,z3,z32,z815,z6]),(0,[z0,z3,z5,z22,z6,z335])],[(0,[z140,z3,z4,z5,z6,z458]),(0,[z196,z0,z3,z150,z5,z6]),(0,[z0,z2,z911,z4,z5,z6])],[(0,[z0,z2,z3,z912,z5,z6]),(0,[z913,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z914,z6])],[(0,[z915,z2,z3,z4,z5,z6]),(0,[z0,z116,z3,z5,z542,z6]),(0,[z916,z2,z3,z4,z5,z6]),(0,[z0,z2,z90,z32,z5,z6])],[(0,[z0,z2,z3,z26,z4,z6])]],
   [[(0,[z0,z2,z4,z5,z917,z6]),(0,[z8,z4,z5,z37,z78,z6]),(0,[z138,z21,z4,z5,z49,z6])],[(0,[z0,z2,z3,z4,z918,z6]),(0,[z0,z2,z212,z200,z5,z6]),(0,[z0,z2,z3,z32,z5,z34])],[(0,[z0,z2,z3,z919,z4,z6]),(0,[z2,z101,z3,z4,z5,z6]),(0,[z0,z2,z3,z146,z406,z6]),(0,[z0,z2,z90,z4,z45,z52])],[(0,[z0,z2,z219,z4,z45,z6]),(0,[z230,z0,z2,z4,z86,z6])],[(0,[z0,z478,z3,z5,z22,z6]),(0,[z64,z2,z3,z4,z210,z6]),(0,[z0,z2,z3,z4,z920,z6]),(0,[z0,z2,z921,z4,z5,z6])],[(0,[z0,z485,z4,z5,z78,z6]),(0,[z8,z3,z4,z5,z299,z98]),(0,[z922,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z923,z6])],[(0,[z0,z3,z4,z81,z214,z6]),(0,[z0,z2,z3,z165,z26,z6]),(0,[z427,z450,z3,z4,z5,z6])],[(0,[z0,z2,z15,z4,z600,z6]),(0,[z8,z2,z3,z4,z5,z545])],[(0,[z35,z65,z3,z150,z5,z6])],[(0,[z2,z924,z3,z4,z5,z6]),(0,[z0,z2,z925,z4,z5,z6])],[(0,[z0,z3,z4,z5,z6,z926]),(0,[z0,z927,z3,z4,z5,z6])],[(0,[z2,z15,z5,z22,z49,z6])],[(0,[z0,z2,z4,z286,z37,z6]),(0,[z23,z0,z61,z4,z5,z62]),(0,[z0,z2,z3,z44,z5,z6])],[(0,[z97,z2,z3,z4,z6,z18])],[(0,[z0,z2,z928,z4,z5,z6])],[(0,[z0,z2,z3,z4,z929,z6]),(0,[z196,z0,z3,z337,z5,z6]),(0,[z0,z2,z930,z4,z5,z6]),(0,[z0,z2,z3,z4,z931,z6]),(0,[z0,z2,z77,z4,z168,z6]),(0,[z0,z2,z526,z5,z487,z6])],[(0,[z0,z2,z15,z594,z4,z5]),(0,[z23,z0,z15,z3,z32,z5]),(0,[z0,z2,z163,z930,z5,z6])],[(0,[z0,z2,z15,z4,z318,z6]),(0,[z234,z2,z90,z4,z5,z6])],[(0,[z0,z2,z4,z5,z932,z6]),(0,[z0,z138,z130,z4,z5,z6]),(0,[z0,z2,z3,z933,z4,z6]),(0,[z136,z0,z3,z4,z9,z6])],[(0,[z0,z3,z442,z5,z78,z6]),(0,[z0,z2,z251,z4,z45,z6]),(0,[z0,z934,z4,z5,z37,z6]),(0,[z935,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z32,z600,z6]),(0,[z8,z2,z4,z5,z510,z98]),(0,[z0,z66,z15,z4,z81,z6])],[(0,[z0,z2,z15,z4,z936,z6]),(0,[z0,z2,z15,z56,z5,z6])],[],[(0,[z48,z2,z3,z535,z5,z49]),(0,[z88,z16,z4,z5,z49,z6]),(0,[z2,z937,z3,z4,z5,z6])],[(0,[z0,z2,z3,z938,z5,z6]),(0,[z0,z3,z4,z5,z768,z6]),(0,[z2,z296,z3,z5,z22,z6])],[(0,[z618,z0,z3,z150,z5,z6]),(0,[z8,z2,z3,z4,z5,z548]),(0,[z0,z3,z4,z286,z78,z6]),(0,[z470,z0,z3,z5,z319,z6]),(0,[z188,z0,z4,z5,z255,z6])],[(0,[z0,z2,z3,z4,z939,z6]),(0,[z2,z940,z3,z4,z5,z6])],[],[(0,[z0,z138,z21,z5,z22,z6]),(0,[z2,z101,z4,z221,z5,z6])],[(0,[z0,z941,z3,z4,z5,z6]),(0,[z0,z2,z396,z32,z5,z6])],[(0,[z54,z2,z93,z4,z5,z6]),(0,[z0,z2,z4,z5,z942,z6]),(0,[z0,z2,z3,z32,z318,z6])],[(0,[z2,z3,z4,z5,z6,z111]),(0,[z0,z3,z4,z5,z6,z943]),(0,[z188,z0,z407,z4,z5,z6]),(0,[z0,z3,z4,z5,z6,z944])]],
   [[(0,[z211,z2,z15,z4,z94,z6]),(0,[z0,z158,z15,z4,z5,z6]),(0,[z0,z143,z3,z5,z22,z6]),(0,[z136,z0,z3,z121,z4,z6])],[(0,[z0,z2,z3,z4,z945,z6]),(0,[z0,z66,z3,z32,z81,z6]),(0,[z2,z946,z3,z4,z5,z6])],[(0,[z8,z0,z2,z3,z32,z45]),(0,[z0,z2,z3,z32,z936,z6])],[(0,[z2,z3,z4,z5,z364,z49]),(0,[z8,z116,z3,z155,z5,z6]),(0,[z0,z2,z163,z699,z5,z6]),(0,[z0,z163,z186,z4,z5,z6])],[(0,[z0,z776,z3,z4,z5,z6]),(0,[z339,z0,z3,z5,z542,z6])],[(0,[z0,z483,z3,z26,z4,z6])],[(0,[z0,z2,z947,z3,z4,z6]),(0,[z0,z88,z4,z5,z255,z6]),(0,[z948,z2,z3,z4,z5,z6]),(0,[z23,z0,z3,z32,z26,z6]),(0,[z23,z0,z239,z4,z5,z6]),(0,[z2,z949,z3,z4,z5,z6]),(0,[z0,z547,z3,z5,z22,z6])],[],[(0,[z0,z2,z219,z4,z286,z6]),(0,[z0,z950,z3,z4,z5,z6])],[(0,[z0,z2,z644,z221,z5,z6]),(0,[z0,z2,z4,z5,z951,z6]),(0,[z952,z2,z3,z4,z5,z6])],[(0,[z0,z953,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z193,z6]),(0,[z2,z3,z4,z954,z49,z6])],[(0,[z23,z0,z3,z347,z5,z6]),(0,[z0,z955,z21,z4,z5,z6]),(0,[z0,z956,z3,z4,z5,z6])],[(0,[z0,z313,z15,z4,z5,z6]),(0,[z0,z2,z288,z32,z5,z6]),(0,[z167,z451,z3,z4,z5,z78]),(0,[z2,z163,z101,z4,z5,z6])],[(0,[z957,z0,z3,z4,z5,z6]),(0,[z55,z2,z713,z4,z5,z6]),(0,[z211,z2,z3,z32,z94,z6]),(0,[z0,z2,z3,z958,z4,z6]),(0,[z0,z167,z3,z26,z4,z78]),(0,[z0,z158,z3,z32,z5,z6])],[(0,[z0,z2,z3,z4,z959,z6]),(0,[z2,z3,z165,z5,z49,z6]),(0,[z0,z2,z320,z5,z37,z6]),(0,[z0,z2,z3,z5,z6,z960])],[(0,[z0,z961,z3,z4,z5,z6]),(0,[z0,z2,z61,z4,z45,z6]),(0,[z0,z186,z3,z4,z190,z6])],[(0,[z8,z2,z15,z261,z4,z5]),(0,[z0,z2,z3,z5,z962,z6]),(0,[z51,z2,z15,z4,z5,z6])],[(0,[z0,z2,z3,z201,z22,z6]),(0,[z963,z3,z4,z5,z49,z6]),(0,[z0,z2,z3,z964,z5,z6]),(0,[z965,z0,z3,z4,z5,z6]),(0,[z0,z158,z3,z4,z45,z52])],[(0,[z70,z2,z73,z5,z37,z6]),(0,[z23,z0,z3,z4,z332,z6]),(0,[z0,z4,z5,z33,z78,z6])],[(0,[z0,z2,z966,z4,z5,z6]),(0,[z8,z483,z3,z4,z5,z6]),(0,[z65,z2,z15,z4,z5,z6]),(0,[z819,z2,z3,z4,z5,z6])],[(0,[z23,z8,z2,z3,z32,z5]),(0,[z0,z2,z162,z4,z5,z6]),(0,[z0,z2,z26,z22,z37,z6])],[(0,[z0,z2,z3,z967,z5,z6]),(0,[z23,z0,z212,z221,z5,z6]),(0,[z0,z163,z85,z5,z78,z6]),(0,[z0,z2,z15,z4,z446,z6])],[(0,[z48,z2,z413,z4,z5,z49]),(0,[z0,z2,z3,z165,z5,z6])],[(0,[z0,z2,z3,z4,z968,z6]),(0,[z8,z104,z3,z4,z5,z6]),(0,[z0,z2,z4,z50,z37,z6]),(0,[z89,z0,z3,z78,z6,z18])],[(0,[z0,z2,z4,z5,z37,z6]),(0,[z0,z2,z4,z600,z37,z6]),(0,[z0,z2,z36,z32,z5,z6]),(0,[z0,z2,z3,z969,z5,z6])],[(0,[z0,z313,z3,z32,z5,z6]),(0,[z23,z0,z15,z4,z5,z37]),(0,[z0,z2,z3,z442,z181,z6])],[(0,[z0,z2,z15,z4,z5,z370]),(0,[z55,z2,z69,z5,z22,z6]),(0,[z0,z2,z3,z4,z970,z6]),(0,[z2,z485,z4,z5,z49,z6]),(0,[z97,z2,z3,z5,z22,z6]),(0,[z0,z317,z3,z4,z45,z6])],[(0,[z23,z3,z4,z5,z49,z78]),(0,[z0,z3,z320,z5,z78,z6]),(0,[z103,z2,z3,z4,z11,z6])],[(0,[z0,z559,z15,z4,z5,z6])],[(0,[z76,z2,z3,z42,z45,z6]),(0,[z51,z2,z3,z32,z5,z6]),(0,[z971,z2,z3,z4,z5,z6]),(0,[z23,z0,z3,z4,z5,z687])],[(0,[z0,z2,z36,z4,z50,z6])],[]],
   [[(0,[z0,z2,z3,z972,z5,z6]),(0,[z65,z2,z3,z32,z5,z6]),(0,[z234,z158,z3,z4,z5,z6])],[(0,[z2,z3,z73,z5,z545,z6]),(0,[z8,z2,z239,z4,z5,z6]),(0,[z0,z3,z26,z22,z78,z6])],[(0,[z2,z3,z4,z5,z6,z197]),(0,[z0,z2,z973,z4,z5,z6]),(0,[z0,z2,z3,z4,z974,z6]),(0,[z0,z2,z975,z4,z5,z6]),(0,[z0,z2,z3,z32,z446,z6]),(0,[z0,z976,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z199,z6])],[],[(0,[z8,z2,z3,z4,z5,z670]),(0,[z23,z0,z3,z4,z484,z6]),(0,[z2,z261,z3,z5,z22,z49]),(0,[z0,z3,z4,z50,z78,z6]),(0,[z0,z2,z3,z4,z977,z6]),(0,[z0,z2,z165,z5,z179,z6])],[(0,[z0,z3,z4,z5,z78,z6]),(0,[z8,z195,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z45,z227])],[(0,[z0,z478,z3,z26,z4,z6]),(0,[z0,z2,z15,z4,z71,z6]),(0,[z0,z2,z15,z4,z5,z278]),(0,[z0,z2,z15,z26,z4,z37])],[(0,[z2,z3,z4,z5,z787,z98]),(0,[z559,z3,z4,z5,z49,z6]),(0,[z2,z3,z431,z5,z6,z241]),(0,[z0,z427,z3,z4,z45,z6])],[(0,[z0,z2,z129,z4,z5,z6]),(0,[z0,z3,z32,z5,z6,z299]),(0,[z2,z3,z442,z5,z49,z6]),(0,[z978,z2,z3,z4,z5,z6])],[(0,[z24,z2,z3,z4,z5,z6]),(0,[z23,z0,z15,z4,z5,z6]),(0,[z2,z3,z26,z4,z6,z111]),(0,[z0,z2,z15,z442,z5,z6]),(0,[z0,z559,z3,z32,z5,z6])],[(0,[z0,z2,z99,z32,z5,z6]),(0,[z0,z483,z336,z4,z5,z6])],[(0,[z979,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z32,z5,z10])],[(0,[z302,z2,z3,z4,z45,z6]),(0,[z0,z2,z19,z4,z5,z37]),(0,[z0,z2,z4,z5,z980,z6])],[(0,[z8,z2,z3,z4,z332,z6]),(0,[z48,z0,z2,z3,z32,z45]),(0,[z0,z2,z3,z32,z5,z267]),(0,[z0,z2,z3,z981,z5,z6])],[(0,[z2,z3,z4,z286,z49,z6])],[(0,[z2,z415,z3,z4,z5,z49]),(0,[z982,z0,z3,z4,z5,z6]),(0,[z23,z8,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z983,z6]),(0,[z0,z2,z3,z4,z984,z6])],[(0,[z8,z2,z212,z221,z5,z6]),(0,[z2,z985,z3,z4,z5,z6]),(0,[z3,z4,z5,z49,z6,z299]),(0,[z0,z2,z3,z986,z4,z6]),(0,[z151,z2,z3,z5,z22,z6])],[(0,[z0,z2,z15,z4,z5,z293]),(0,[z8,z2,z485,z4,z5,z6]),(0,[z470,z0,z3,z4,z318,z6]),(0,[z0,z2,z424,z4,z157,z6])],[(0,[z2,z3,z4,z5,z6,z987])],[(0,[z0,z2,z4,z5,z988,z6]),(0,[z23,z296,z3,z4,z5,z6]),(0,[z23,z103,z3,z4,z5,z6]),(0,[z0,z2,z3,z32,z71,z6]),(0,[z0,z2,z3,z32,z5,z278])],[(0,[z8,z478,z3,z4,z5,z6]),(0,[z2,z3,z503,z4,z5,z49]),(0,[z0,z2,z3,z146,z6,z960])],[(0,[z23,z0,z3,z4,z5,z78])],[(0,[z23,z0,z3,z32,z5,z6]),(0,[z0,z2,z15,z26,z4,z6])],[(0,[z23,z0,z989,z4,z5,z6]),(0,[z0,z2,z5,z198,z37,z6]),(0,[z0,z2,z4,z45,z37,z52])],[(0,[z23,z0,z3,z314,z4,z5]),(0,[z0,z88,z16,z4,z45,z6])],[(0,[z0,z2,z3,z32,z5,z374]),(0,[z0,z2,z4,z511,z157,z6])],[(0,[z0,z2,z3,z4,z990,z6]),(0,[z0,z2,z3,z4,z991,z6]),(0,[z2,z296,z3,z26,z4,z6]),(0,[z0,z2,z992,z4,z5,z6])],[(0,[z230,z0,z2,z4,z157,z6]),(0,[z0,z2,z3,z26,z56,z6])],[(0,[z0,z2,z3,z993,z5,z6]),(0,[z0,z2,z3,z4,z994,z6]),(0,[z0,z2,z4,z5,z995,z6]),(0,[z23,z0,z3,z4,z50,z6]),(0,[z0,z996,z3,z4,z5,z6])],[(0,[z0,z2,z3,z997,z4,z6]),(0,[z0,z2,z930,z221,z5,z6])],[(0,[z2,z93,z4,z5,z370,z6]),(0,[z103,z2,z3,z4,z5,z6]),(0,[z0,z138,z21,z26,z4,z6]),(0,[z0,z2,z68,z5,z6,z282]),(0,[z0,z483,z4,z5,z37,z6]),(0,[z89,z0,z2,z350,z3,z6]),(0,[z262,z2,z3,z629,z5,z6])],[(0,[z8,z2,z3,z4,z484,z6]),(0,[z23,z0,z3,z4,z60,z6]),(0,[z998,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z15,z4,z5,z6,z131])],[(0,[z2,z3,z4,z5,z6,z999]),(0,[z2,z3,z5,z198,z6,z197])],[(0,[z76,z2,z3,z42,z286,z6]),(0,[z70,z2,z3,z26,z73,z6]),(0,[z8,z2,z4,z5,z510,z6]),(0,[z0,z256,z3,z4,z5,z6]),(0,[z23,z0,z3,z4,z20,z6])],[(0,[z0,z2,z15,z44,z5,z6]),(0,[z0,z2,z3,z332,z22,z6])],[(0,[z405,z47,z3,z4,z5,z6]),(0,[z0,z3,z5,z198,z78,z6]),(0,[z0,z3,z4,z45,z78,z52]),(0,[z89,z0,z2,z3,z6,z308]),(0,[z283,z0,z2,z3,z6,z308])],[(0,[z0,z2,z1000,z4,z5,z6]),(0,[z0,z2,z5,z22,z510,z6]),(0,[z116,z3,z155,z5,z49,z6])],[(0,[z0,z2,z413,z5,z22,z6]),(0,[z0,z2,z3,z4,z1001,z6]),(0,[z0,z167,z4,z5,z37,z78])],[(0,[z8,z2,z3,z5,z22,z6]),(0,[z2,z4,z5,z33,z49,z6]),(0,[z0,z2,z526,z221,z5,z6]),(0,[z0,z2,z77,z4,z17,z6])],[(0,[z2,z1002,z3,z4,z5,z6]),(0,[z0,z547,z3,z26,z4,z6])],[(0,[z0,z2,z3,z4,z1003,z6]),(0,[z2,z336,z4,z5,z49,z6]),(0,[z23,z0,z3,z4,z95,z6])],[(0,[z48,z371,z3,z4,z5,z49]),(0,[z2,z163,z85,z5,z49,z6]),(0,[z1004,z2,z3,z4,z5,z6]),(0,[z0,z2,z442,z5,z354,z6])],[],[(0,[z8,z138,z21,z4,z5,z6]),(0,[z2,z3,z26,z4,z6,z197]),(0,[z0,z295,z3,z4,z6,z18]),(0,[z0,z3,z5,z22,z6,z131])],[(0,[z0,z2,z3,z109,z279,z6])],[(0,[z0,z2,z1005,z4,z5,z6]),(0,[z0,z2,z3,z4,z1006,z6]),(0,[z55,z2,z128,z4,z5,z6])],[(0,[z0,z2,z3,z1007,z5,z6]),(0,[z0,z3,z26,z4,z78,z6]),(0,[z23,z0,z3,z5,z355,z6]),(0,[z24,z483,z3,z4,z5,z6]),(0,[z0,z427,z162,z4,z5,z6])],[(0,[z0,z2,z3,z5,z1008,z6]),(0,[z8,z143,z3,z4,z5,z6]),(0,[z2,z3,z320,z5,z49,z6]),(0,[z0,z2,z1009,z4,z5,z6]),(0,[z0,z3,z4,z5,z6,z1010]),(0,[z1011,z2,z3,z4,z5,z6])],[(0,[z0,z2,z1012,z4,z5,z6]),(0,[z0,z4,z5,z179,z78,z6])],[(0,[z0,z2,z3,z5,z1013,z6]),(0,[z0,z2,z3,z930,z5,z6]),(0,[z0,z2,z928,z32,z5,z6])],[(0,[z8,z2,z3,z4,z5,z7]),(0,[z0,z2,z129,z13,z5,z6]),(0,[z0,z2,z3,z681,z80,z6])],[],[(0,[z2,z3,z4,z5,z6,z1014]),(0,[z0,z66,z3,z4,z630,z6]),(0,[z0,z2,z533,z4,z168,z6])],[(0,[z2,z3,z26,z22,z49,z6]),(0,[z23,z0,z4,z45,z37,z6]),(0,[z0,z497,z3,z26,z4,z6]),(0,[z234,z2,z3,z26,z4,z6])],[(0,[z64,z2,z3,z4,z489,z6]),(0,[z8,z2,z3,z4,z50,z6]),(0,[z0,z2,z25,z15,z32,z5]),(0,[z0,z195,z15,z4,z5,z41])],[(0,[z48,z2,z288,z4,z5,z49])],[(0,[z8,z2,z3,z181,z4,z6]),(0,[z2,z3,z4,z50,z49,z6]),(0,[z23,z15,z4,z5,z49,z6]),(0,[z0,z2,z36,z4,z403,z6])],[(0,[z2,z3,z4,z5,z49,z6]),(0,[z0,z2,z485,z4,z600,z6]),(0,[z8,z2,z3,z4,z60,z6]),(0,[z0,z2,z90,z5,z22,z6])],[(0,[z2,z3,z26,z4,z45,z49])],[(0,[z55,z2,z69,z26,z4,z6]),(0,[z8,z2,z3,z597,z4,z5]),(0,[z23,z0,z3,z535,z5,z6]),(0,[z2,z451,z3,z527,z5,z6]),(0,[z1015,z2,z3,z4,z45,z6])],[(0,[z8,z2,z3,z4,z20,z6]),(0,[z0,z2,z3,z4,z1016,z6]),(0,[z0,z61,z4,z5,z78,z6]),(0,[z439,z2,z3,z26,z4,z6])],[(0,[z0,z753,z3,z26,z4,z6])],[(0,[z0,z478,z4,z5,z37,z6]),(0,[z0,z2,z15,z4,z5,z369]),(0,[z0,z2,z15,z4,z332,z41]),(0,[z0,z3,z5,z198,z6,z108])]],
   [[(0,[z0,z3,z13,z5,z6,z299]),(0,[z0,z3,z4,z5,z1017,z6])],[(0,[z0,z559,z3,z4,z190,z6])],[(0,[z54,z2,z93,z32,z5,z6]),(0,[z0,z2,z26,z4,z45,z37]),(0,[z2,z82,z192,z4,z5,z6])],[(0,[z54,z93,z4,z5,z78,z6]),(0,[z2,z69,z713,z4,z5,z6]),(0,[z55,z2,z4,z5,z560,z6]),(0,[z0,z3,z835,z150,z5,z6]),(0,[z0,z2,z3,z4,z5,z1018])],[(0,[z76,z2,z3,z5,z359,z6]),(0,[z0,z2,z1019,z3,z4,z5]),(0,[z2,z3,z4,z5,z49,z568]),(0,[z8,z2,z3,z26,z4,z49]),(0,[z23,z0,z3,z4,z298,z6]),(0,[z0,z2,z326,z32,z5,z6])],[(0,[z23,z3,z5,z22,z49,z6]),(0,[z0,z82,z4,z5,z78,z6]),(0,[z2,z3,z4,z5,z6,z1020]),(0,[z2,z3,z4,z11,z6,z123]),(0,[z0,z2,z3,z149,z22,z6]),(0,[z450,z143,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z1021,z6]),(0,[z0,z158,z90,z4,z5,z6])],[(0,[z2,z69,z4,z5,z548,z6]),(0,[z0,z2,z3,z1022,z4,z6]),(0,[z8,z2,z15,z32,z4,z5]),(0,[z0,z2,z321,z4,z5,z6])],[(0,[z0,z2,z3,z4,z1023,z6]),(0,[z0,z2,z3,z26,z4,z477])],[(0,[z0,z2,z5,z22,z33,z6])],[(0,[z0,z2,z1024,z4,z5,z6]),(0,[z0,z2,z4,z5,z37,z634]),(0,[z2,z3,z4,z861,z205,z6]),(0,[z8,z2,z3,z5,z355,z6]),(0,[z0,z2,z1025,z4,z5,z6]),(0,[z0,z2,z411,z26,z4,z6]),(0,[z0,z2,z1026,z4,z5,z6])],[(0,[z0,z2,z3,z32,z5,z365])],[(0,[z2,z3,z4,z504,z6,z107]),(0,[z0,z2,z3,z527,z193,z6]),(0,[z89,z0,z2,z3,z6,z960])],[(0,[z0,z2,z15,z165,z5,z6]),(0,[z310,z2,z3,z4,z279,z6]),(0,[z192,z483,z3,z4,z5,z6])],[(0,[z0,z153,z3,z4,z81,z6]),(0,[z23,z0,z3,z4,z190,z6]),(0,[z0,z2,z251,z320,z5,z6]),(0,[z0,z143,z3,z629,z5,z6])],[],[(0,[z0,z2,z3,z314,z4,z45]),(0,[z211,z2,z3,z4,z861,z6]),(0,[z203,z0,z3,z4,z389,z6]),(0,[z0,z2,z4,z5,z179,z6])],[(0,[z0,z2,z219,z4,z5,z6]),(0,[z8,z2,z4,z45,z37,z6])],[(0,[z46,z47,z3,z5,z22,z6]),(0,[z54,z2,z4,z5,z333,z6]),(0,[z0,z2,z3,z5,z1027,z6])],[(0,[z2,z296,z4,z5,z37,z6])],[(0,[z0,z2,z1028,z4,z5,z6]),(0,[z8,z2,z4,z5,z37,z98]),(0,[z23,z0,z3,z4,z5,z119]),(0,[z0,z186,z3,z4,z446,z6]),(0,[z0,z1029,z3,z5,z22,z6])],[(0,[z0,z15,z4,z45,z78,z6])],[(0,[z0,z2,z1030,z4,z5,z6]),(0,[z2,z3,z32,z5,z6,z111]),(1,[z0,z2,z15,z32,z45]),(0,[z2,z1031,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z1032,z6]),(0,[z0,z1033,z3,z4,z5,z6]),(0,[z8,z2,z3,z535,z5,z6]),(0,[z23,z0,z3,z5,z319,z6]),(0,[z0,z2,z3,z1034,z4,z5]),(0,[z23,z0,z3,z4,z403,z6])],[(0,[z0,z1035,z3,z4,z5,z6]),(0,[z1036,z2,z3,z32,z5,z6]),(0,[z2,z3,z165,z5,z6,z445])],[(0,[z0,z2,z3,z1037,z5,z6]),(0,[z8,z2,z582,z3,z4,z5]),(0,[z2,z3,z5,z198,z49,z6]),(0,[z2,z3,z4,z45,z49,z52]),(0,[z0,z2,z15,z5,z22,z41]),(0,[z0,z2,z15,z4,z199,z6])],[(0,[z0,z2,z3,z26,z4,z640]),(0,[z0,z2,z3,z5,z1038,z6]),(0,[z0,z371,z3,z5,z22,z6])],[(0,[z23,z0,z413,z4,z5,z6])],[(0,[z0,z2,z4,z5,z354,z6]),(0,[z2,z3,z4,z71,z6,z111]),(0,[z0,z2,z4,z263,z37,z6])],[(0,[z0,z2,z3,z1039,z4,z6]),(0,[z0,z2,z77,z4,z408,z6])],[(0,[z55,z2,z4,z5,z191,z6]),(0,[z8,z3,z4,z45,z78,z6]),(0,[z0,z2,z3,z165,z45,z52])],[(0,[z0,z1040,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z298,z6]),(0,[z0,z4,z5,z37,z6,z299]),(0,[z2,z451,z3,z4,z45,z6]),(0,[z0,z2,z3,z4,z45,z608])]],
   [[(0,[z0,z2,z415,z3,z32,z5]),(0,[z24,z2,z15,z4,z5,z6])],[(0,[z0,z2,z251,z4,z5,z6]),(0,[z0,z547,z4,z5,z37,z6])],[(0,[z349,z208,z3,z4,z5,z6]),(0,[z122,z195,z3,z4,z5,z6]),(0,[z2,z450,z3,z629,z5,z6])],[(0,[z0,z2,z239,z527,z5,z6])],[(0,[z23,z0,z3,z4,z5,z226]),(0,[z2,z3,z26,z4,z49,z6])],[],[(0,[z0,z2,z3,z1041,z5,z6]),(0,[z0,z2,z3,z1042,z5,z6]),(0,[z211,z2,z3,z4,z504,z6]),(0,[z23,z8,z15,z4,z5,z6]),(0,[z2,z4,z5,z179,z49,z6]),(0,[z0,z2,z3,z32,z199,z6])],[(0,[z2,z3,z4,z5,z6,z1043]),(0,[z0,z2,z357,z3,z6,z18])],[(0,[z776,z208,z3,z4,z5,z6]),(0,[z47,z776,z3,z4,z5,z6]),(0,[z0,z313,z3,z4,z600,z6]),(0,[z0,z2,z288,z5,z22,z6]),(0,[z0,z116,z3,z155,z45,z6])],[(0,[z1044,z0,z3,z4,z5,z6]),(0,[z1045,z2,z3,z4,z5,z6])],[(0,[z122,z2,z3,z4,z332,z6])],[(0,[z0,z1046,z3,z4,z5,z6]),(0,[z0,z817,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z1047,z6]),(0,[z0,z3,z414,z5,z6,z567])],[(0,[z0,z2,z129,z32,z5,z6]),(0,[z23,z0,z3,z4,z815,z6]),(0,[z23,z0,z3,z146,z80,z6]),(0,[z0,z2,z3,z193,z22,z6]),(0,[z0,z2,z187,z5,z270,z6])],[(0,[z8,z2,z3,z32,z5,z22]),(0,[z0,z2,z3,z4,z1048,z6]),(0,[z0,z66,z3,z81,z22,z6]),(0,[z0,z2,z3,z1049,z5,z6]),(0,[z23,z0,z15,z32,z5,z6]),(0,[z0,z2,z4,z5,z37,z744]),(0,[z24,z2,z3,z32,z5,z6]),(0,[z234,z2,z3,z165,z5,z6])],[(0,[z0,z1050,z3,z4,z5,z6]),(0,[z101,z186,z3,z4,z5,z6]),(0,[z0,z1051,z3,z4,z5,z6])],[(0,[z23,z0,z90,z4,z5,z6]),(0,[z0,z497,z4,z5,z37,z6]),(0,[z234,z2,z4,z5,z37,z6]),(0,[z0,z2,z866,z5,z22,z6])],[(0,[z2,z1052,z3,z4,z5,z6]),(0,[z0,z84,z3,z9,z22,z6]),(0,[z0,z2,z19,z32,z5,z37]),(0,[z0,z2,z4,z984,z37,z6])],[],[(0,[z0,z2,z1053,z4,z5,z6]),(0,[z8,z2,z3,z4,z403,z6]),(0,[z8,z2,z3,z5,z319,z6]),(0,[z2,z61,z4,z5,z49,z6])],[(0,[z0,z2,z3,z1054,z4,z6]),(0,[z211,z2,z3,z4,z685,z6]),(0,[z23,z8,z3,z32,z5,z6]),(0,[z0,z2,z4,z298,z33,z6])],[(0,[z23,z0,z3,z4,z263,z6]),(0,[z1055,z2,z3,z4,z5,z6])],[(0,[z0,z186,z3,z26,z4,z6]),(0,[z103,z2,z15,z4,z5,z6]),(0,[z0,z547,z19,z4,z5,z37])],[(0,[z8,z2,z413,z4,z5,z6]),(0,[z0,z2,z582,z3,z4,z45]),(0,[z439,z2,z4,z5,z37,z6])],[(0,[z379,z208,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z1056,z6]),(0,[z0,z3,z4,z5,z6,z1057]),(0,[z0,z2,z1058,z4,z5,z6]),(0,[z2,z746,z3,z4,z5,z6])],[(0,[z0,z1059,z3,z4,z5,z6]),(0,[z0,z483,z3,z4,z45,z6])],[(0,[z0,z99,z4,z150,z5,z6]),(0,[z2,z3,z32,z5,z6,z197]),(0,[z0,z3,z4,z5,z6,z1060])],[(0,[z2,z82,z4,z5,z49,z6]),(0,[z23,z0,z3,z629,z5,z6]),(0,[z0,z2,z26,z4,z179,z6])],[(0,[z57,z602,z3,z4,z5,z6]),(0,[z0,z2,z3,z5,z1061,z6]),(0,[z0,z2,z3,z1062,z5,z6]),(0,[z2,z3,z4,z5,z6,z1063])],[(0,[z0,z3,z32,z5,z78,z6]),(0,[z234,z3,z4,z5,z78,z6]),(0,[z0,z212,z186,z221,z5,z6]),(0,[z0,z2,z3,z4,z1064,z6]),(0,[z97,z295,z3,z4,z5,z6]),(0,[z0,z2,z90,z26,z4,z6])],[(0,[z8,z2,z4,z5,z37,z49]),(0,[z1065,z2,z3,z4,z5,z6]),(0,[z0,z2,z61,z4,z5,z6]),(0,[z1066,z2,z3,z4,z5,z6]),(0,[z2,z1067,z3,z4,z5,z6]),(0,[z463,z2,z3,z4,z210,z6])],[(0,[z0,z2,z3,z1068,z5,z6]),(0,[z379,z3,z4,z5,z277,z6]),(0,[z0,z116,z3,z4,z50,z6]),(0,[z400,z2,z3,z4,z45,z6])],[(0,[z8,z2,z3,z4,z5,z226]),(0,[z0,z152,z3,z155,z5,z6]),(0,[z1069,z0,z3,z4,z5,z6]),(0,[z23,z0,z3,z26,z22,z6])]],
   [[(0,[z0,z2,z836,z4,z5,z6]),(0,[z2,z594,z3,z4,z5,z49]),(0,[z0,z2,z3,z4,z1070,z6]),(0,[z1071,z2,z3,z4,z5,z6]),(0,[z0,z1072,z3,z4,z5,z6]),(0,[z24,z497,z3,z4,z5,z6]),(0,[z554,z2,z3,z5,z359,z6])],[(0,[z0,z145,z21,z4,z5,z6]),(0,[z0,z1073,z3,z4,z5,z6])],[(0,[z0,z3,z4,z71,z78,z6]),(0,[z0,z2,z3,z4,z743,z6]),(0,[z103,z2,z3,z32,z5,z6])],[(0,[z0,z2,z4,z5,z1074,z6]),(0,[z439,z3,z4,z5,z78,z6])],[(0,[z164,z2,z3,z73,z5,z6]),(0,[z3,z4,z5,z49,z78,z6]),(0,[z0,z2,z15,z4,z5,z641]),(0,[z122,z2,z3,z5,z22,z6])],[(0,[z23,z0,z3,z4,z600,z6]),(0,[z2,z212,z101,z221,z5,z6]),(0,[z1075,z2,z3,z4,z5,z6]),(0,[z262,z2,z3,z4,z45,z6])],[(0,[z57,z208,z3,z4,z45,z6]),(0,[z0,z2,z26,z4,z354,z6]),(0,[z0,z2,z239,z4,z45,z6])],[(0,[z0,z2,z1076,z4,z5,z6]),(0,[z8,z2,z3,z146,z80,z6]),(0,[z1011,z2,z15,z4,z5,z6]),(0,[z0,z2,z1077,z4,z5,z6])],[(0,[z8,z2,z15,z32,z5,z6]),(0,[z1078,z2,z3,z4,z5,z6]),(0,[z0,z317,z3,z4,z5,z6]),(0,[z1079,z2,z3,z4,z5,z6]),(0,[z2,z396,z4,z5,z6,z123]),(0,[z0,z2,z3,z4,z1080,z6])],[(0,[z0,z2,z415,z4,z5,z37]),(0,[z0,z2,z1081,z4,z5,z6]),(0,[z1082,z2,z3,z4,z5,z6]),(0,[z0,z1083,z15,z4,z5,z6])],[(0,[z70,z2,z15,z73,z5,z6]),(0,[z2,z15,z4,z45,z49,z6]),(0,[z0,z195,z3,z4,z45,z6])],[(0,[z0,z2,z1084,z4,z5,z6])],[(0,[z0,z3,z4,z1085,z5,z6]),(0,[z23,z8,z3,z4,z5,z62]),(0,[z140,z325,z3,z4,z5,z6])],[(0,[z65,z116,z3,z4,z5,z6])],[(0,[z23,z0,z15,z4,z5,z41]),(0,[z0,z1086,z3,z5,z22,z6])],[(0,[z8,z2,z3,z4,z263,z6]),(0,[z23,z0,z3,z4,z318,z6]),(0,[z0,z66,z3,z4,z204,z6]),(0,[z1087,z2,z3,z4,z5,z6]),(0,[z0,z167,z251,z4,z5,z78]),(0,[z0,z3,z4,z5,z6,z1088]),(0,[z0,z195,z3,z5,z198,z6]),(0,[z0,z1089,z3,z4,z5,z6]),(0,[z0,z2,z133,z350,z3,z6])],[(0,[z0,z2,z3,z4,z1090,z6]),(0,[z0,z2,z181,z4,z37,z6])],[(0,[z8,z2,z3,z4,z5,z787]),(0,[z66,z3,z4,z81,z49,z6]),(0,[z0,z3,z426,z4,z5,z78])],[(0,[z0,z2,z3,z4,z1091,z6]),(0,[z23,z0,z3,z4,z5,z763]),(0,[z0,z2,z5,z285,z37,z6]),(0,[z151,z295,z3,z4,z5,z6])],[(0,[z55,z2,z441,z4,z5,z6]),(0,[z0,z2,z15,z174,z5,z6]),(0,[z0,z838,z3,z26,z4,z6])],[(0,[z0,z2,z532,z221,z5,z6]),(0,[z258,z2,z93,z4,z5,z6]),(0,[z0,z2,z642,z3,z32,z5]),(0,[z0,z3,z5,z355,z78,z6]),(0,[z0,z2,z15,z4,z5,z275]),(0,[z1011,z2,z3,z32,z5,z6])],[(0,[z0,z2,z1092,z4,z5,z6]),(0,[z0,z1093,z3,z4,z5,z6]),(0,[z8,z2,z3,z629,z5,z6]),(0,[z0,z3,z201,z4,z6,z299]),(0,[z0,z427,z3,z4,z5,z6]),(0,[z0,z2,z212,z221,z45,z6])],[(0,[z0,z2,z485,z4,z45,z6]),(0,[z0,z19,z256,z4,z5,z37]),(0,[z0,z1083,z3,z32,z5,z6])],[(0,[z0,z116,z99,z4,z5,z6]),(0,[z104,z0,z3,z5,z22,z6])],[(0,[z0,z478,z219,z4,z5,z6]),(0,[z0,z2,z3,z1094,z5,z6])],[(0,[z0,z478,z3,z4,z45,z6]),(0,[z0,z2,z3,z26,z44,z6])],[(0,[z0,z1095,z3,z4,z5,z6]),(0,[z8,z2,z3,z26,z22,z6]),(0,[z0,z534,z3,z475,z4,z6])],[(0,[z208,z3,z4,z549,z5,z6]),(0,[z0,z3,z4,z5,z6,z1096]),(0,[z547,z3,z4,z5,z49,z6]),(0,[z0,z2,z396,z26,z4,z6])],[(0,[z0,z2,z3,z4,z1097,z6]),(0,[z0,z2,z3,z4,z1098,z6])],[(0,[z23,z0,z288,z4,z5,z6]),(0,[z0,z2,z3,z4,z45,z687]),(0,[z0,z84,z3,z4,z182,z6]),(0,[z0,z3,z181,z4,z78,z6]),(0,[z2,z3,z4,z5,z6,z1099]),(0,[z0,z2,z1100,z4,z5,z6]),(0,[z0,z2,z396,z32,z5,z34]),(0,[z0,z1101,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z1102,z6]),(0,[z35,z0,z15,z150,z5,z6]),(0,[z2,z3,z4,z5,z6,z1103])],[(0,[z0,z2,z1104,z4,z5,z6]),(0,[z470,z0,z129,z4,z5,z6])]],
   [[(0,[z8,z2,z3,z4,z600,z6])],[(0,[z0,z2,z3,z4,z1105,z6]),(0,[z0,z2,z527,z5,z37,z6]),(0,[z0,z2,z4,z168,z387,z6])],[(1,[z8,z2,z3,z32,z45]),(0,[z8,z2,z3,z201,z4,z98]),(0,[z51,z2,z99,z4,z5,z6]),(0,[z2,z101,z3,z5,z22,z6]),(0,[z1106,z0,z3,z4,z5,z6]),(0,[z0,z2,z3,z32,z5,z474])],[(0,[z8,z470,z3,z4,z5,z98]),(0,[z2,z239,z4,z5,z49,z6]),(0,[z0,z84,z3,z4,z606,z6])],[(0,[z0,z2,z1107,z3,z4,z6]),(0,[z2,z3,z4,z5,z6,z445]),(0,[z2,z1108,z3,z4,z5,z6]),(0,[z0,z2,z1109,z4,z5,z6]),(0,[z0,z15,z4,z5,z108,z41]),(0,[z2,z3,z4,z199,z6,z197]),(0,[z0,z2,z921,z5,z22,z6])],[(0,[z65,z2,z99,z4,z5,z6]),(0,[z0,z2,z1110,z4,z5,z6]),(0,[z0,z2,z5,z22,z37,z6])],[(0,[z528,z208,z3,z4,z5,z6]),(0,[z0,z88,z16,z4,z5,z6]),(0,[z0,z559,z3,z4,z446,z6]),(0,[z0,z2,z336,z4,z263,z6])],[(0,[z405,z38,z3,z4,z5,z6]),(0,[z0,z2,z13,z5,z37,z6]),(0,[z0,z3,z4,z199,z78,z6]),(0,[z0,z2,z163,z5,z589,z6])],[(0,[z0,z2,z3,z4,z1111,z6]),(0,[z0,z2,z326,z629,z5,z6])],[(0,[z1112,z0,z3,z4,z5,z6]),(0,[z8,z2,z15,z4,z5,z41]),(0,[z8,z295,z3,z4,z5,z6]),(0,[z0,z2,z3,z1113,z5,z6])],[(0,[z8,z371,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z318,z6]),(0,[z0,z2,z288,z26,z4,z6]),(0,[z0,z2,z3,z4,z279,z6]),(0,[z0,z2,z3,z5,z893,z6])],[(0,[z0,z2,z3,z5,z22,z410]),(0,[z0,z2,z321,z32,z5,z6]),(0,[z0,z158,z3,z26,z4,z6])],[],[(0,[z23,z97,z3,z4,z5,z6]),(0,[z2,z4,z5,z37,z6,z111]),(0,[z0,z2,z3,z1114,z5,z6]),(0,[z2,z296,z3,z4,z45,z6]),(0,[z0,z800,z3,z4,z5,z6]),(0,[z262,z2,z162,z4,z5,z6])],[(0,[z8,z2,z3,z4,z45,z98]),(0,[z0,z2,z4,z318,z510,z6]),(0,[z0,z2,z3,z45,z319,z6]),(0,[z0,z3,z527,z5,z78,z6]),(0,[z0,z186,z4,z5,z37,z6])],[(0,[z0,z14,z3,z4,z484,z6]),(0,[z164,z2,z3,z431,z5,z6])],[(0,[z0,z2,z1115,z4,z5,z6])],[(0,[z0,z2,z3,z4,z1116,z6]),(0,[z0,z1117,z3,z4,z5,z6]),(0,[z2,z3,z32,z5,z49,z6]),(0,[z0,z138,z21,z4,z45,z6])],[(0,[z0,z3,z4,z5,z6,z1118]),(0,[z64,z3,z4,z205,z78,z6]),(0,[z8,z2,z163,z85,z5,z6])],[(0,[z0,z2,z3,z318,z22,z6]),(0,[z23,z0,z3,z4,z446,z6]),(0,[z89,z97,z2,z3,z6,z18])],[(0,[z0,z3,z13,z5,z78,z6]),(0,[z0,z2,z3,z4,z1119,z6]),(0,[z0,z2,z3,z322,z30,z6])],[(0,[z0,z2,z3,z4,z1120,z6]),(0,[z23,z54,z93,z4,z5,z6]),(0,[z0,z2,z219,z32,z5,z6]),(0,[z0,z2,z82,z5,z22,z6]),(0,[z0,z143,z3,z4,z45,z6])],[(0,[z0,z2,z3,z4,z1121,z6]),(0,[z1122,z0,z3,z4,z5,z6]),(0,[z0,z2,z77,z17,z22,z6])],[(0,[z0,z313,z3,z26,z4,z6]),(0,[z76,z2,z3,z742,z5,z6]),(0,[z0,z2,z3,z1123,z5,z6]),(0,[z0,z14,z3,z5,z22,z6]),(0,[z2,z3,z4,z71,z49,z6]),(0,[z1124,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z45,z7]),(0,[z14,z3,z4,z5,z49,z6]),(0,[z0,z2,z1125,z3,z4,z5]),(0,[z0,z2,z3,z4,z1126,z6]),(0,[z0,z3,z26,z4,z45,z78]),(0,[z0,z4,z5,z33,z6,z335])],[(0,[z183,z47,z3,z4,z5,z6])],[(0,[z0,z184,z3,z150,z5,z6])],[(0,[z8,z84,z3,z4,z9,z6]),(0,[z51,z2,z3,z26,z4,z6]),(0,[z2,z3,z4,z5,z6,z1127]),(0,[z0,z2,z629,z5,z37,z6])],[(0,[z48,z2,z3,z4,z5,z787]),(0,[z195,z3,z4,z5,z6,z197])],[(0,[z46,z180,z3,z4,z5,z6]),(0,[z222,z0,z142,z4,z5,z6])],[(0,[z54,z2,z93,z5,z22,z6]),(0,[z0,z2,z3,z4,z1128,z6]),(0,[z0,z478,z3,z4,z286,z6]),(0,[z1129,z2,z3,z4,z5,z6]),(0,[z65,z2,z3,z26,z4,z6]),(0,[z23,z0,z3,z4,z5,z267]),(0,[z35,z0,z3,z597,z5,z6]),(0,[z0,z2,z1130,z4,z5,z6]),(0,[z0,z3,z4,z20,z78,z6]),(0,[z262,z3,z4,z5,z78,z6]),(0,[z2,z296,z3,z109,z5,z6])],[]],
   [[(0,[z0,z2,z1131,z4,z5,z6])],[(0,[z0,z15,z4,z5,z6,z108])],[(0,[z583,z0,z2,z3,z6,z18]),(0,[z0,z2,z4,z279,z37,z6]),(0,[z0,z2,z1132,z4,z5,z6]),(0,[z0,z2,z3,z4,z45,z52])],[(0,[z0,z66,z3,z4,z389,z6])],[(0,[z1133,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z442,z71,z6])],[(0,[z0,z2,z3,z5,z285,z6]),(0,[z2,z3,z4,z5,z6,z1134]),(0,[z0,z2,z251,z32,z5,z6]),(0,[z2,z3,z4,z5,z1135,z6]),(0,[z0,z2,z4,z5,z589,z37]),(0,[z0,z2,z3,z1136,z5,z6]),(0,[z0,z3,z4,z5,z6,z1137])],[(0,[z0,z2,z3,z4,z1138,z6]),(1,[z0,z2,z930,z5,z6])],[(0,[z554,z2,z3,z42,z5,z6]),(0,[z203,z0,z3,z4,z81,z6]),(0,[z0,z559,z3,z26,z4,z6]),(0,[z1139,z2,z3,z4,z5,z6]),(0,[z0,z2,z32,z5,z179,z6]),(0,[z234,z2,z4,z5,z179,z6])],[(0,[z23,z0,z3,z4,z5,z346]),(0,[z0,z2,z99,z26,z4,z6]),(0,[z0,z2,z4,z5,z1140,z6]),(0,[z0,z3,z629,z5,z78,z6]),(0,[z2,z15,z4,z5,z6,z123]),(0,[z0,z950,z3,z5,z22,z6])],[(0,[z0,z2,z3,z26,z4,z10]),(0,[z2,z450,z3,z4,z45,z6])],[(0,[z0,z14,z3,z4,z60,z6]),(0,[z0,z2,z3,z5,z1141,z6])],[(0,[z64,z2,z3,z4,z861,z6]),(0,[z211,z2,z3,z94,z22,z6]),(0,[z0,z2,z3,z4,z1142,z6]),(0,[z0,z3,z4,z5,z6,z335]),(0,[z1143,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z144,z4,z5]),(0,[z0,z2,z3,z1144,z5,z6])],[(0,[z0,z2,z3,z5,z1145,z6]),(0,[z0,z3,z5,z22,z6,z108])],[(0,[z0,z2,z15,z4,z286,z6]),(0,[z0,z2,z31,z4,z157,z6]),(0,[z0,z2,z4,z5,z1146,z6]),(0,[z0,z2,z3,z5,z22,z461]),(0,[z2,z3,z26,z4,z6,z445])],[(0,[z55,z2,z69,z4,z45,z6]),(0,[z0,z2,z1147,z4,z5,z6]),(0,[z0,z3,z4,z279,z78,z6]),(0,[z0,z2,z4,z298,z37,z6]),(0,[z97,z2,z3,z4,z45,z6]),(0,[z0,z2,z1148,z4,z5,z6]),(0,[z0,z817,z3,z32,z5,z6]),(0,[z104,z0,z3,z4,z298,z6])],[(0,[z0,z1149,z3,z4,z5,z6]),(0,[z8,z2,z25,z3,z32,z5]),(0,[z0,z15,z26,z4,z78,z6]),(0,[z2,z4,z5,z37,z6,z197]),(0,[z0,z2,z3,z4,z1150,z6]),(0,[z2,z4,z5,z179,z6,z445])],[(0,[z0,z2,z3,z1151,z5,z6]),(0,[z0,z2,z15,z4,z5,z604]),(0,[z0,z2,z321,z4,z80,z6]),(0,[z196,z0,z3,z423,z5,z6])],[(0,[z76,z478,z3,z42,z5,z6]),(0,[z2,z3,z181,z4,z49,z6]),(0,[z0,z2,z3,z1152,z5,z6]),(0,[z0,z2,z3,z4,z1153,z6])],[(0,[z0,z2,z1154,z4,z5,z6]),(0,[z0,z4,z5,z37,z78,z6]),(0,[z0,z2,z32,z5,z354,z6]),(0,[z0,z2,z3,z109,z20,z6]),(0,[z0,z2,z32,z5,z33,z34])],[(0,[z2,z3,z5,z22,z6,z123]),(0,[z0,z2,z162,z5,z22,z6])],[(0,[z0,z90,z4,z5,z78,z6])],[(0,[z0,z138,z955,z4,z5,z6]),(0,[z23,z0,z3,z32,z5,z34])],[(0,[z0,z2,z1155,z4,z5,z6]),(0,[z470,z3,z4,z5,z49,z6]),(0,[z0,z116,z155,z5,z37,z6]),(0,[z0,z1156,z3,z4,z5,z6])],[(0,[z0,z2,z251,z4,z95,z6])],[(0,[z8,z2,z3,z527,z5,z6]),(0,[z0,z2,z4,z71,z354,z6]),(0,[z0,z2,z3,z1157,z5,z6]),(0,[z0,z2,z3,z32,z298,z34])],[(0,[z2,z451,z3,z320,z5,z6])],[(0,[z0,z2,z3,z32,z286,z6]),(0,[z0,z2,z4,z1150,z37,z6])],[(0,[z0,z2,z3,z535,z45,z6]),(0,[z2,z3,z4,z199,z49,z6]),(0,[z0,z3,z4,z298,z78,z6])],[(0,[z23,z101,z3,z4,z5,z6]),(0,[z302,z2,z212,z221,z5,z6]),(0,[z2,z3,z4,z5,z6,z1158]),(0,[z0,z2,z3,z4,z1159,z6]),(0,[z310,z2,z3,z5,z22,z6]),(0,[z0,z143,z162,z4,z5,z6])],[(0,[z0,z2,z3,z1160,z5,z6]),(0,[z0,z2,z3,z32,z5,z604]),(0,[z0,z2,z4,z5,z743,z6]),(0,[z2,z1161,z3,z5,z22,z6])],[(0,[z8,z2,z3,z4,z5,z49]),(0,[z1162,z2,z3,z4,z5,z6]),(0,[z439,z2,z251,z4,z5,z6]),(0,[z0,z317,z15,z4,z5,z6]),(0,[z2,z192,z3,z5,z22,z6]),(0,[z0,z2,z5,z355,z179,z6])]],
   [[(0,[z70,z2,z3,z566,z5,z6]),(0,[z8,z2,z3,z4,z1163,z6]),(0,[z23,z0,z3,z4,z5,z410]),(0,[z0,z1164,z3,z4,z5,z6]),(0,[z1165,z2,z3,z4,z5,z6])],[(0,[z23,z0,z3,z44,z5,z6]),(0,[z0,z2,z61,z32,z5,z6]),(0,[z0,z2,z3,z636,z146,z6])],[(0,[z76,z2,z15,z42,z5,z6]),(0,[z0,z1166,z3,z4,z5,z6]),(0,[z102,z2,z231,z4,z5,z6]),(0,[z0,z158,z3,z165,z5,z6])],[(0,[z0,z2,z1167,z4,z5,z6]),(0,[z2,z3,z527,z5,z49,z6]),(0,[z2,z798,z4,z5,z49,z6]),(0,[z0,z2,z3,z56,z199,z6])],[(0,[z0,z2,z3,z4,z1168,z6]),(0,[z0,z158,z4,z5,z37,z6]),(0,[z2,z3,z4,z5,z1169,z6]),(0,[z0,z2,z836,z32,z5,z6])],[(0,[z0,z2,z411,z4,z5,z6]),(0,[z151,z2,z3,z4,z45,z6])],[(0,[z0,z2,z3,z1170,z5,z6]),(0,[z8,z1171,z3,z4,z5,z6])],[(0,[z0,z14,z3,z535,z5,z6]),(0,[z0,z2,z4,z193,z37,z6])],[(0,[z0,z2,z1172,z4,z5,z6]),(0,[z0,z2,z129,z5,z22,z6]),(0,[z0,z2,z3,z4,z1173,z6]),(0,[z0,z2,z61,z5,z285,z6]),(0,[z2,z1174,z3,z4,z5,z6]),(0,[z0,z1175,z3,z4,z5,z6])],[(0,[z8,z0,z2,z15,z32,z5]),(0,[z2,z3,z13,z5,z49,z6]),(0,[z0,z2,z3,z144,z4,z45])],[(0,[z0,z2,z1176,z4,z5,z6]),(0,[z0,z2,z3,z320,z193,z6])],[(0,[z0,z2,z3,z4,z1177,z6]),(0,[z0,z84,z4,z9,z37,z6])],[(0,[z0,z427,z15,z4,z5,z6]),(0,[z0,z317,z3,z32,z5,z6])],[(0,[z2,z451,z3,z4,z5,z6]),(0,[z0,z129,z4,z5,z6,z299]),(0,[z0,z82,z483,z4,z5,z6])],[(0,[z0,z1178,z3,z4,z5,z6])],[(0,[z23,z3,z4,z5,z111,z62])],[(0,[z0,z313,z4,z5,z37,z6]),(0,[z8,z2,z3,z201,z4,z6]),(0,[z0,z2,z15,z582,z4,z5]),(0,[z0,z3,z165,z5,z6,z131])],[(0,[z470,z0,z3,z4,z5,z6]),(0,[z0,z1179,z3,z4,z5,z6]),(0,[z2,z3,z4,z640,z5,z49]),(0,[z8,z2,z3,z32,z5,z34]),(0,[z8,z470,z3,z4,z5,z6]),(0,[z302,z2,z15,z4,z5,z6]),(0,[z59,z2,z3,z5,z397,z6]),(0,[z2,z450,z162,z4,z5,z6])],[(0,[z143,z3,z4,z5,z49,z6]),(0,[z0,z2,z3,z32,z45,z22])],[(0,[z2,z3,z4,z20,z49,z6]),(0,[z310,z2,z3,z4,z20,z6])],[(0,[z0,z2,z3,z1180,z5,z6]),(0,[z211,z2,z3,z4,z172,z6]),(0,[z195,z3,z4,z5,z49,z6]),(0,[z51,z2,z4,z5,z37,z6]),(0,[z0,z2,z181,z4,z354,z6]),(0,[z0,z2,z3,z32,z1090,z6])],[(0,[z23,z0,z3,z5,z22,z78]),(0,[z0,z1181,z3,z4,z5,z6])],[(0,[z2,z3,z4,z5,z1182,z6]),(0,[z0,z116,z3,z155,z5,z6])],[(0,[z65,z2,z4,z5,z37,z6]),(0,[z0,z2,z3,z32,z5,z227])],[(0,[z23,z0,z19,z3,z32,z5])],[(0,[z393,z602,z3,z4,z5,z6]),(0,[z0,z427,z3,z32,z5,z6])],[(0,[z0,z2,z3,z4,z1183,z6]),(0,[z23,z3,z4,z5,z6,z111]),(0,[z103,z2,z396,z4,z5,z6])],[(0,[z0,z2,z413,z4,z45,z6]),(0,[z0,z2,z3,z5,z22,z135])],[(0,[z8,z2,z3,z4,z45,z6])],[(0,[z0,z3,z4,z45,z6,z299]),(0,[z2,z3,z629,z5,z49,z6]),(0,[z0,z2,z3,z4,z193,z6]),(0,[z0,z2,z3,z332,z198,z6]),(0,[z0,z2,z3,z898,z4,z45])],[(0,[z0,z2,z1184,z4,z5,z6]),(0,[z0,z2,z3,z318,z319,z6]),(0,[z1185,z0,z3,z4,z5,z6]),(0,[z302,z2,z3,z32,z5,z6]),(0,[z2,z3,z56,z5,z6,z197])],[]],
   [[(0,[z54,z2,z93,z26,z4,z6]),(0,[z8,z2,z3,z4,z5,z418]),(0,[z70,z2,z3,z742,z5,z6]),(0,[z8,z2,z3,z32,z45,z5]),(0,[z1186,z2,z3,z4,z5,z6]),(0,[z0,z559,z4,z5,z37,z6])],[(0,[z51,z3,z4,z5,z78,z6]),(0,[z0,z2,z239,z320,z5,z6]),(0,[z0,z3,z56,z5,z78,z6]),(0,[z0,z1187,z3,z4,z5,z6]),(0,[z0,z2,z15,z4,z279,z6])],[(0,[z0,z256,z3,z5,z22,z6])],[],[(0,[z2,z3,z4,z94,z861,z6]),(0,[z2,z3,z4,z279,z49,z6]),(0,[z65,z3,z4,z5,z78,z6]),(0,[z23,z0,z3,z4,z149,z6])],[(0,[z8,z2,z82,z4,z5,z6]),(0,[z2,z15,z26,z4,z49,z6]),(0,[z2,z296,z3,z4,z279,z6])],[(0,[z0,z2,z3,z4,z1188,z6]),(0,[z0,z14,z413,z4,z5,z6]),(0,[z1189,z2,z3,z4,z5,z6]),(0,[z122,z2,z15,z4,z5,z41]),(0,[z0,z2,z3,z6,z960,z18]),(0,[z0,z2,z3,z898,z4,z52])],[(0,[z54,z2,z713,z4,z5,z6]),(0,[z0,z2,z3,z4,z1190,z6]),(0,[z8,z14,z3,z4,z5,z6]),(0,[z0,z2,z15,z4,z5,z281]),(0,[z0,z2,z4,z5,z10,z37]),(0,[z0,z2,z3,z5,z1191,z6]),(0,[z0,z2,z3,z4,z1192,z6])],[(0,[z2,z4,z5,z37,z49,z6]),(0,[z0,z2,z3,z5,z1193,z6]),(0,[z258,z2,z4,z5,z333,z6]),(0,[z0,z895,z3,z4,z5,z6]),(0,[z0,z2,z4,z45,z33,z6]),(0,[z0,z153,z3,z475,z4,z6])],[(0,[z0,z3,z201,z4,z78,z6]),(0,[z23,z0,z162,z4,z5,z6])],[(0,[z0,z2,z1194,z4,z5,z6]),(0,[z48,z2,z3,z4,z5,z49]),(0,[z2,z90,z4,z5,z49,z6]),(0,[z0,z88,z16,z32,z5,z6]),(0,[z0,z2,z3,z4,z1195,z6]),(0,[z0,z2,z3,z26,z4,z369])],[(0,[z23,z0,z3,z165,z5,z6])],[(0,[z400,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z1196,z6])],[(0,[z8,z2,z3,z109,z5,z6]),(0,[z0,z36,z4,z5,z78,z6]),(0,[z885,z3,z4,z5,z78,z6]),(0,[z0,z2,z15,z32,z45,z6])],[(0,[z0,z2,z3,z286,z22,z6]),(0,[z0,z2,z4,z5,z37,z346]),(0,[z0,z2,z1197,z4,z5,z6]),(0,[z400,z2,z4,z5,z354,z6]),(0,[z0,z3,z4,z5,z6,z1198]),(0,[z0,z2,z3,z32,z279,z6]),(0,[z0,z1199,z3,z4,z5,z6])],[(0,[z0,z2,z1200,z4,z5,z6]),(1,[z0,z955,z4,z5,z6])],[],[(0,[z0,z2,z4,z5,z1201,z6]),(0,[z2,z3,z42,z5,z374,z6]),(0,[z2,z3,z4,z298,z49,z6])],[],[(0,[z262,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z26,z4,z704]),(0,[z0,z547,z3,z4,z279,z6]),(0,[z0,z317,z411,z4,z5,z6])],[(0,[z57,z208,z3,z4,z5,z6]),(0,[z48,z0,z2,z15,z32,z5]),(0,[z0,z2,z239,z4,z5,z6])],[(0,[z2,z3,z73,z5,z6,z241]),(0,[z0,z2,z3,z26,z4,z630]),(0,[z0,z2,z15,z4,z5,z578]),(0,[z0,z171,z3,z5,z235,z6])],[],[(0,[z23,z0,z3,z4,z5,z667]),(0,[z0,z2,z1202,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1203]),(0,[z23,z0,z3,z4,z199,z6]),(0,[z0,z2,z541,z3,z5,z22])],[(0,[z0,z195,z3,z4,z5,z6])],[(0,[z222,z0,z341,z4,z5,z6])],[(0,[z0,z2,z3,z5,z1204,z6]),(0,[z0,z2,z373,z4,z408,z6]),(0,[z0,z2,z3,z629,z45,z6])],[(0,[z57,z3,z4,z5,z277,z6]),(0,[z2,z3,z32,z5,z6,z445])],[(0,[z0,z2,z3,z1205,z5,z6]),(0,[z2,z219,z4,z42,z5,z6]),(0,[z470,z0,z3,z13,z5,z6]),(0,[z339,z0,z3,z155,z5,z6])],[(0,[z570,z2,z69,z4,z5,z6]),(0,[z0,z1206,z3,z4,z5,z6]),(0,[z23,z0,z129,z4,z5,z6]),(0,[z23,z3,z4,z5,z6,z197]),(0,[z2,z3,z4,z5,z6,z1207]),(0,[z1208,z2,z3,z4,z5,z6]),(0,[z103,z2,z4,z5,z33,z6]),(0,[z0,z2,z82,z4,z263,z6])],[(0,[z2,z3,z4,z5,z6,z1209]),(0,[z0,z2,z3,z1210,z4,z6])],[(0,[z8,z2,z3,z4,z149,z6])]],
   [[(0,[z101,z3,z4,z5,z78,z6]),(0,[z1211,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z332,z6])],[(0,[z23,z0,z19,z4,z5,z37])],[(0,[z23,z0,z3,z32,z4,z45])],[(0,[z0,z2,z1212,z3,z4,z5])],[(0,[z0,z2,z485,z4,z5,z6]),(0,[z0,z2,z219,z4,z600,z6]),(0,[z8,z2,z162,z4,z5,z6]),(0,[z2,z540,z3,z300,z4,z6]),(0,[z0,z2,z373,z4,z240,z6])],[],[(0,[z1213,z2,z3,z4,z5,z6]),(0,[z0,z2,z79,z3,z32,z5]),(0,[z0,z2,z4,z5,z6,z744])],[(0,[z46,z47,z3,z4,z45,z6]),(0,[z0,z1214,z3,z4,z5,z6]),(0,[z122,z3,z4,z5,z6,z108])],[(0,[z0,z2,z1215,z4,z5,z6])],[(1,[z2,z3,z742,z5,z6]),(0,[z1216,z2,z3,z4,z5,z6])],[(0,[z0,z2,z129,z26,z4,z6])],[(0,[z295,z3,z4,z5,z49,z6]),(0,[z0,z3,z150,z5,z119,z6]),(0,[z0,z84,z3,z4,z465,z6]),(0,[z23,z0,z15,z26,z4,z6]),(0,[z0,z167,z3,z4,z193,z78]),(0,[z24,z2,z3,z26,z4,z6])],[(0,[z0,z3,z155,z5,z135,z6]),(0,[z89,z0,z295,z3,z6,z18])],[(0,[z0,z2,z3,z1217,z5,z6])],[(0,[z0,z2,z15,z4,z45,z41]),(0,[z2,z3,z4,z332,z6,z197]),(0,[z0,z2,z19,z26,z4,z37]),(0,[z0,z295,z3,z4,z45,z6]),(0,[z0,z2,z3,z4,z45,z297]),(0,[z1015,z2,z3,z32,z5,z6])],[(0,[z0,z371,z3,z4,z45,z6]),(0,[z0,z2,z3,z4,z1218,z6]),(0,[z0,z116,z3,z835,z5,z6]),(0,[z23,z302,z3,z4,z5,z6]),(0,[z0,z2,z32,z5,z37,z34])],[(0,[z0,z2,z1219,z4,z5,z6]),(0,[z23,z0,z3,z4,z5,z135]),(0,[z0,z3,z4,z5,z6,z1220]),(0,[z0,z2,z19,z3,z32,z45])],[(0,[z23,z8,z3,z26,z4,z6]),(0,[z1221,z0,z3,z4,z5,z6]),(0,[z0,z1222,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z667]),(0,[z0,z2,z31,z32,z157,z6])],[(0,[z0,z2,z3,z26,z527,z6]),(0,[z0,z2,z15,z5,z198,z41]),(0,[z2,z3,z5,z355,z6,z445])],[(0,[z0,z582,z3,z4,z5,z78])],[(0,[z0,z2,z4,z5,z510,z6])],[(0,[z0,z2,z3,z4,z1223,z6]),(0,[z313,z3,z4,z5,z49,z6]),(0,[z23,z151,z3,z4,z5,z6]),(0,[z302,z2,z3,z4,z190,z6]),(0,[z0,z2,z336,z4,z149,z6])],[(0,[z325,z47,z3,z4,z5,z6]),(0,[z23,z0,z3,z26,z4,z78]),(0,[z0,z2,z163,z85,z45,z6])],[(0,[z0,z138,z341,z4,z5,z6]),(0,[z0,z2,z3,z26,z285,z6])],[(0,[z0,z2,z3,z50,z22,z6]),(0,[z0,z2,z3,z1224,z4,z6]),(0,[z234,z2,z3,z4,z45,z52])],[(0,[z0,z2,z3,z5,z22,z6]),(0,[z8,z167,z2,z3,z32,z5]),(0,[z0,z2,z3,z4,z1225,z6]),(0,[z0,z2,z3,z1226,z4,z6])],[(0,[z0,z2,z3,z4,z936,z6])],[(0,[z2,z93,z4,z654,z5,z6]),(0,[z8,z3,z4,z5,z49,z78]),(0,[z1227,z2,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z6,z131]),(0,[z23,z0,z77,z4,z17,z6]),(0,[z0,z3,z32,z5,z78,z34])],[(0,[z8,z2,z3,z32,z4,z45]),(0,[z0,z2,z288,z4,z45,z6]),(0,[z0,z2,z3,z4,z1228,z6]),(0,[z1229,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z1230,z5,z6])],[(0,[z46,z3,z4,z5,z292,z6]),(0,[z8,z35,z3,z150,z5,z6]),(0,[z2,z3,z201,z4,z49,z6]),(0,[z0,z84,z3,z426,z4,z6])],[(0,[z0,z2,z3,z5,z1231,z6])]],
   [[(0,[z405,z3,z4,z5,z6,z43]),(0,[z103,z2,z3,z26,z4,z6])],[(0,[z317,z3,z4,z5,z49,z6]),(0,[z0,z2,z3,z619,z4,z45]),(0,[z2,z19,z296,z4,z5,z37])],[(0,[z2,z36,z4,z5,z49,z6]),(0,[z0,z2,z3,z71,z285,z6]),(0,[z0,z167,z239,z4,z5,z78]),(0,[z0,z3,z32,z5,z6,z335])],[(0,[z0,z143,z3,z4,z5,z6])],[(0,[z2,z451,z15,z4,z5,z6]),(0,[z0,z2,z15,z4,z5,z608]),(0,[z0,z256,z3,z26,z4,z6])],[(0,[z2,z25,z3,z26,z4,z49]),(0,[z0,z2,z989,z4,z5,z6]),(0,[z0,z3,z4,z5,z1232,z6])],[(0,[z0,z2,z3,z4,z1233,z6]),(0,[z211,z2,z3,z4,z94,z6]),(0,[z211,z2,z4,z94,z37,z6]),(0,[z2,z192,z336,z4,z5,z6])],[(0,[z0,z2,z3,z1234,z5,z6]),(0,[z0,z2,z1235,z4,z5,z6]),(0,[z104,z3,z4,z5,z6,z123]),(0,[z2,z192,z3,z4,z263,z6])],[],[(0,[z0,z313,z219,z4,z5,z6]),(0,[z0,z2,z3,z4,z45,z345])],[(0,[z3,z4,z5,z49,z6,z335]),(0,[z0,z2,z3,z4,z50,z6]),(0,[z0,z2,z1236,z4,z5,z6])],[(0,[z2,z3,z4,z45,z6,z111])],[(0,[z0,z2,z3,z181,z4,z6]),(0,[z0,z3,z45,z22,z78,z6]),(0,[z0,z2,z3,z1192,z22,z6])],[(0,[z0,z2,z3,z4,z60,z6]),(0,[z0,z116,z15,z155,z5,z6])],[(0,[z0,z3,z5,z319,z6,z299]),(0,[z0,z2,z3,z22,z190,z6])],[(0,[z0,z2,z3,z1237,z5,z6]),(0,[z0,z2,z4,z5,z1238,z6]),(0,[z0,z2,z79,z4,z5,z37])],[(0,[z0,z2,z3,z4,z1239,z6]),(0,[z1240,z2,z3,z4,z5,z6]),(0,[z302,z186,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z20,z6]),(0,[z0,z2,z3,z32,z26,z22])],[(0,[z0,z2,z36,z4,z5,z6]),(0,[z2,z451,z3,z32,z5,z6]),(0,[z0,z2,z424,z305,z4,z6])],[(0,[z0,z313,z3,z4,z5,z6]),(0,[z8,z256,z3,z4,z5,z6])],[(0,[z2,z711,z3,z4,z5,z6]),(0,[z0,z2,z541,z4,z5,z37])],[(0,[z0,z2,z15,z4,z5,z216]),(0,[z0,z2,z15,z4,z193,z6]),(0,[z1241,z2,z3,z5,z22,z6]),(0,[z0,z2,z3,z4,z1242,z6])],[(0,[z23,z3,z4,z5,z49,z6]),(0,[z0,z2,z3,z5,z1243,z6]),(0,[z0,z3,z4,z5,z6,z1244])],[(0,[z8,z2,z3,z26,z4,z45])],[(0,[z0,z219,z4,z5,z78,z6]),(0,[z23,z76,z3,z42,z5,z6]),(0,[z2,z450,z3,z4,z5,z6]),(0,[z8,z2,z77,z4,z17,z6]),(0,[z0,z167,z2,z3,z32,z45]),(0,[z0,z2,z1058,z5,z22,z6])],[(0,[z0,z2,z3,z4,z1245,z6])],[(0,[z0,z2,z3,z4,z1246,z6]),(0,[z0,z2,z524,z4,z157,z6]),(0,[z122,z2,z3,z4,z45,z6]),(0,[z0,z2,z3,z45,z22,z52])],[(0,[z2,z3,z4,z5,z6,z1247]),(0,[z0,z2,z1248,z4,z5,z6])],[(0,[z0,z518,z16,z4,z5,z6]),(0,[z1249,z2,z3,z4,z5,z6]),(0,[z0,z31,z4,z157,z78,z6])],[(0,[z0,z2,z3,z4,z1250,z6]),(0,[z35,z0,z150,z5,z37,z6]),(0,[z23,z0,z321,z4,z5,z6]),(0,[z23,z0,z3,z320,z5,z6])],[(0,[z97,z2,z3,z4,z5,z6]),(0,[z463,z2,z3,z4,z205,z6]),(0,[z2,z3,z4,z5,z6,z1251]),(0,[z0,z2,z3,z5,z355,z6]),(0,[z0,z2,z1252,z4,z5,z6])],[(0,[z76,z2,z3,z42,z600,z6]),(0,[z0,z2,z3,z527,z45,z6]),(0,[z122,z2,z3,z5,z198,z6]),(0,[z1253,z2,z3,z4,z5,z6])],[(0,[z0,z2,z26,z4,z510,z6]),(0,[z0,z2,z3,z4,z1254,z6]),(0,[z0,z2,z3,z4,z1255,z6]),(0,[z0,z2,z3,z26,z4,z275])]],
   [[(0,[z0,z2,z1256,z4,z5,z6])],[(0,[z0,z2,z3,z4,z1257,z6]),(0,[z0,z129,z4,z5,z78,z6]),(0,[z65,z3,z4,z150,z5,z6]),(0,[z0,z2,z3,z32,z193,z6]),(0,[z0,z2,z15,z4,z1195,z6]),(0,[z0,z2,z4,z5,z6,z1258]),(0,[z0,z2,z1259,z4,z5,z6])],[(0,[z0,z1260,z3,z4,z5,z6]),(0,[z0,z1261,z3,z4,z5,z6]),(0,[z0,z3,z4,z630,z5,z78]),(0,[z0,z1262,z3,z4,z5,z6])],[(0,[z400,z2,z15,z4,z5,z6])],[(0,[z0,z2,z3,z1263,z4,z6]),(0,[z3,z4,z5,z78,z6,z111]),(0,[z2,z451,z3,z4,z95,z6]),(0,[z0,z2,z4,z45,z37,z6]),(0,[z24,z2,z4,z5,z37,z6])],[(0,[z0,z2,z3,z4,z1264,z6]),(0,[z23,z0,z4,z5,z179,z6]),(0,[z0,z2,z85,z5,z6,z282])],[(0,[z2,z3,z32,z5,z22,z49]),(0,[z0,z3,z26,z4,z6,z131])],[(0,[z8,z2,z3,z4,z11,z6]),(0,[z48,z3,z4,z5,z49,z78])],[(0,[z0,z304,z3,z4,z81,z6]),(0,[z230,z0,z2,z4,z343,z6]),(0,[z0,z4,z5,z179,z6,z131])],[(0,[z0,z2,z1265,z4,z5,z6]),(0,[z0,z2,z165,z5,z37,z6]),(0,[z0,z2,z321,z26,z4,z6])],[(0,[z23,z8,z4,z5,z37,z6]),(0,[z3,z26,z4,z49,z78,z6]),(0,[z262,z2,z15,z4,z5,z6]),(0,[z0,z483,z3,z32,z5,z6])],[(0,[z57,z208,z15,z4,z5,z6]),(0,[z0,z2,z1266,z4,z5,z6]),(0,[z0,z2,z3,z1267,z5,z6]),(0,[z0,z2,z3,z347,z484,z6]),(0,[z23,z24,z3,z4,z5,z6]),(0,[z0,z3,z4,z717,z78,z6]),(0,[z0,z2,z1268,z4,z5,z6])],[(0,[z0,z3,z4,z403,z78,z6]),(0,[z0,z1269,z3,z4,z5,z6]),(0,[z104,z0,z3,z4,z45,z6])],[(0,[z0,z2,z3,z32,z630,z5]),(0,[z0,z2,z32,z5,z22,z37])],[(0,[z2,z148,z3,z4,z5,z49]),(0,[z2,z3,z4,z45,z6,z197]),(0,[z0,z2,z3,z32,z1195,z6])],[(0,[z23,z0,z3,z4,z5,z6]),(0,[z0,z195,z15,z4,z5,z6])],[(0,[z23,z0,z4,z5,z37,z78]),(0,[z400,z2,z3,z32,z5,z6]),(0,[z0,z1270,z3,z4,z5,z6])],[(0,[z2,z3,z32,z5,z49,z34]),(0,[z0,z642,z3,z4,z5,z78]),(0,[z0,z3,z4,z45,z78,z6]),(0,[z23,z0,z4,z5,z354,z6]),(0,[z24,z3,z4,z5,z78,z6])],[(0,[z2,z69,z4,z5,z6,z284]),(0,[z0,z2,z3,z4,z1271,z6]),(0,[z136,z0,z3,z4,z465,z6]),(0,[z2,z4,z5,z37,z6,z445]),(0,[z0,z2,z3,z4,z298,z6])],[(0,[z47,z3,z4,z5,z105,z6]),(0,[z0,z2,z219,z26,z4,z6]),(0,[z151,z2,z3,z4,z5,z6]),(0,[z89,z0,z2,z37,z6,z18])],[(0,[z0,z1272,z3,z4,z5,z6]),(0,[z2,z3,z4,z94,z480,z6]),(0,[z2,z90,z4,z5,z6,z445])],[(0,[z1273,z2,z3,z4,z5,z6]),(0,[z0,z427,z3,z5,z22,z6])],[(0,[z0,z3,z4,z5,z1274,z6]),(0,[z0,z2,z3,z32,z45,z34])],[(0,[z8,z2,z3,z320,z5,z6]),(0,[z400,z2,z3,z5,z285,z6]),(0,[z2,z101,z3,z4,z45,z6]),(0,[z0,z2,z15,z4,z332,z6]),(0,[z0,z2,z3,z146,z160,z6]),(0,[z262,z2,z3,z32,z5,z6])],[(0,[z57,z208,z3,z32,z5,z6]),(0,[z0,z3,z26,z4,z6,z299]),(0,[z0,z21,z4,z443,z5,z6]),(0,[z35,z0,z3,z5,z235,z6]),(0,[z0,z2,z239,z32,z5,z6])],[(0,[z103,z2,z4,z5,z37,z6])],[],[(0,[z0,z2,z3,z1275,z4,z6]),(0,[z0,z2,z1276,z4,z5,z6]),(0,[z439,z2,z3,z4,z193,z6]),(0,[z0,z2,z3,z32,z26,z45])],[(0,[z0,z603,z4,z5,z115,z6]),(0,[z0,z195,z3,z32,z5,z6]),(0,[z0,z2,z3,z45,z355,z52])],[(0,[z0,z2,z3,z5,z1277,z6]),(0,[z0,z2,z347,z5,z37,z6]),(0,[z0,z256,z4,z5,z37,z6]),(0,[z0,z1101,z3,z5,z22,z6])],[(0,[z0,z478,z15,z4,z5,z6]),(0,[z23,z8,z3,z4,z5,z98]),(0,[z1278,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z1279,z4,z6])],[(0,[z2,z3,z314,z4,z5,z49]),(0,[z23,z3,z26,z4,z49,z6]),(0,[z2,z4,z5,z354,z6,z111]),(0,[z0,z15,z256,z4,z5,z6]),(0,[z0,z2,z3,z4,z1280,z6])]],
   [[(0,[z0,z1281,z3,z4,z5,z6]),(0,[z8,z2,z4,z5,z179,z6]),(0,[z23,z1282,z3,z4,z5,z6]),(0,[z0,z2,z15,z261,z5,z22]),(0,[z0,z2,z3,z32,z5,z22])],[(0,[z0,z1283,z3,z4,z5,z6]),(0,[z0,z2,z3,z32,z201,z6]),(0,[z2,z3,z45,z22,z49,z6]),(0,[z0,z2,z4,z5,z1284,z6]),(0,[z0,z2,z15,z5,z22,z37])],[],[(0,[z0,z2,z442,z5,z37,z6]),(0,[z0,z2,z251,z26,z4,z6]),(0,[z0,z2,z26,z4,z33,z6])],[(0,[z0,z1285,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z49,z365]),(0,[z0,z2,z3,z32,z332,z6])],[(0,[z0,z2,z3,z4,z403,z6]),(0,[z0,z2,z4,z95,z37,z6])],[(0,[z0,z2,z3,z347,z60,z6]),(0,[z0,z2,z1286,z4,z5,z6]),(0,[z103,z3,z4,z5,z78,z6])],[(0,[z3,z4,z5,z78,z6,z197]),(0,[z2,z1287,z3,z4,z5,z6])],[(0,[z0,z2,z485,z32,z5,z6]),(0,[z0,z2,z3,z4,z1288,z6]),(0,[z0,z2,z3,z4,z45,z422])],[(0,[z0,z2,z15,z4,z484,z6]),(0,[z1289,z2,z3,z4,z5,z6]),(0,[z1290,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6]),(0,[z0,z3,z347,z5,z78,z6]),(0,[z0,z251,z4,z5,z78,z6]),(0,[z0,z2,z82,z4,z45,z6])],[(0,[z0,z478,z3,z32,z5,z6]),(0,[z0,z2,z239,z4,z95,z6]),(0,[z0,z411,z4,z5,z78,z6])],[(0,[z2,z219,z4,z5,z49,z6]),(0,[z8,z2,z4,z5,z354,z6]),(0,[z0,z14,z3,z4,z45,z6])],[(0,[z0,z413,z4,z5,z78,z6]),(0,[z0,z2,z31,z4,z10,z6])],[(0,[z23,z211,z3,z4,z94,z6]),(0,[z1166,z3,z4,z5,z49,z6])],[(0,[z0,z2,z3,z5,z1291,z6]),(0,[z0,z2,z61,z4,z71,z6]),(0,[z192,z3,z4,z5,z78,z6])],[(0,[z0,z2,z3,z503,z4,z45]),(0,[z2,z31,z4,z157,z49,z6]),(0,[z0,z2,z3,z5,z1292,z6])],[(0,[z8,z2,z3,z4,z738,z6]),(0,[z0,z2,z15,z5,z22,z6])],[(0,[z23,z0,z61,z4,z5,z6]),(0,[z0,z2,z61,z442,z5,z6]),(0,[z439,z2,z239,z4,z5,z6]),(0,[z0,z3,z4,z95,z78,z6]),(0,[z0,z2,z3,z109,z45,z6])],[(0,[z54,z2,z93,z4,z45,z6]),(0,[z1293,z0,z3,z4,z5,z6]),(0,[z8,z2,z3,z45,z22,z6]),(0,[z8,z2,z15,z4,z5,z98]),(0,[z0,z246,z3,z4,z9,z6]),(0,[z0,z2,z162,z174,z5,z6])],[(0,[z46,z776,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z6,z763]),(0,[z0,z152,z3,z414,z5,z6])],[(0,[z23,z0,z261,z3,z4,z45]),(0,[z0,z2,z163,z85,z26,z6]),(0,[z0,z2,z3,z1294,z5,z6])],[(0,[z0,z2,z3,z1295,z5,z6]),(0,[z76,z2,z42,z5,z37,z6]),(0,[z2,z129,z4,z5,z49,z6]),(0,[z0,z2,z3,z32,z484,z6])],[],[],[(0,[z1296,z0,z3,z4,z5,z6]),(0,[z0,z4,z5,z37,z6,z335])],[(0,[z23,z0,z3,z13,z5,z6]),(0,[z0,z3,z4,z5,z6,z1297]),(0,[z0,z143,z15,z4,z5,z6])],[(0,[z302,z2,z3,z4,z446,z6])],[(0,[z0,z1298,z3,z4,z5,z6]),(0,[z0,z2,z1299,z4,z5,z6]),(0,[z727,z2,z3,z4,z5,z6])],[(0,[z0,z2,z15,z314,z4,z5]),(0,[z0,z2,z326,z4,z5,z6])],[],[(0,[z478,z3,z4,z42,z5,z6]),(0,[z0,z84,z3,z4,z768,z6]),(0,[z0,z2,z61,z26,z4,z6]),(0,[z2,z296,z3,z32,z5,z6]),(0,[z0,z2,z3,z26,z174,z6])]],
   [[(0,[z8,z2,z3,z32,z5,z98]),(0,[z0,z651,z3,z4,z9,z6])],[(0,[z2,z3,z4,z403,z49,z6]),(0,[z4,z5,z37,z49,z78,z6]),(0,[z0,z2,z15,z4,z50,z6]),(0,[z0,z171,z3,z150,z5,z6]),(0,[z2,z3,z4,z5,z6,z1300]),(0,[z0,z2,z336,z4,z5,z6]),(0,[z0,z2,z3,z4,z6,z960])],[(0,[z0,z1301,z3,z4,z5,z6]),(0,[z302,z559,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z263,z6]),(0,[z0,z3,z4,z298,z6,z335]),(0,[z385,z2,z3,z300,z4,z6])],[(0,[z76,z3,z42,z5,z78,z6]),(0,[z0,z138,z21,z32,z5,z6]),(0,[z0,z2,z15,z181,z4,z6]),(0,[z0,z2,z3,z4,z45,z461])],[(0,[z2,z3,z4,z42,z286,z6]),(0,[z0,z2,z3,z4,z5,z787]),(0,[z0,z2,z15,z4,z60,z6]),(0,[z35,z3,z150,z5,z49,z6])],[(0,[z0,z2,z3,z1302,z4,z6]),(0,[z0,z2,z3,z4,z1303,z6]),(0,[z23,z0,z3,z4,z1090,z6])],[(1,[z2,z713,z4,z5,z6]),(0,[z2,z3,z4,z45,z49,z6]),(0,[z0,z2,z15,z597,z4,z5]),(0,[z0,z2,z3,z1304,z5,z6])],[(0,[z156,z2,z3,z4,z205,z6]),(0,[z0,z2,z430,z3,z32,z5]),(0,[z0,z116,z3,z5,z525,z6]),(0,[z0,z116,z3,z242,z5,z6]),(0,[z0,z2,z15,z4,z20,z6]),(0,[z0,z143,z3,z32,z5,z6]),(0,[z0,z2,z3,z160,z173,z6])],[(0,[z8,z2,z15,z3,z32,z5]),(1,[z23,z0,z3,z32,z45])],[(1,[z8,z2,z15,z32,z5]),(0,[z0,z2,z3,z4,z954,z6]),(0,[z0,z295,z321,z4,z5,z6]),(0,[z0,z2,z989,z32,z5,z6]),(0,[z0,z2,z162,z4,z45,z6])],[(0,[z0,z2,z3,z1305,z4,z6]),(0,[z0,z1306,z3,z4,z5,z6]),(0,[z0,z317,z3,z26,z4,z6]),(0,[z0,z2,z1307,z4,z45,z6])],[(0,[z2,z296,z3,z4,z20,z6])],[(0,[z0,z1308,z3,z4,z5,z6]),(0,[z0,z2,z32,z5,z510,z6]),(0,[z0,z2,z3,z26,z347,z6]),(0,[z0,z2,z15,z4,z5,z744]),(0,[z0,z2,z112,z5,z487,z6])],[(0,[z0,z2,z3,z1309,z5,z6]),(1,[z0,z2,z3,z6,z960]),(0,[z0,z2,z3,z26,z22,z6]),(0,[z0,z2,z82,z4,z149,z6])],[(0,[z23,z55,z69,z4,z5,z6]),(0,[z0,z2,z3,z32,z50,z6]),(0,[z0,z2,z1310,z4,z5,z6]),(0,[z0,z2,z3,z26,z4,z550]),(0,[z2,z1311,z3,z4,z5,z6]),(0,[z2,z450,z15,z4,z5,z6])],[(0,[z1312,z2,z3,z4,z5,z6])],[(0,[z8,z2,z261,z3,z4,z45]),(0,[z0,z2,z1313,z3,z4,z5])],[(0,[z0,z2,z3,z32,z60,z6]),(0,[z1036,z2,z3,z4,z5,z6]),(0,[z0,z15,z4,z5,z78,z41]),(0,[z0,z2,z212,z420,z5,z6]),(0,[z2,z1031,z4,z5,z37,z6]),(0,[z0,z497,z3,z5,z22,z6]),(0,[z234,z2,z3,z5,z22,z6])],[(0,[z310,z2,z3,z4,z45,z6]),(0,[z310,z2,z3,z44,z5,z6])],[(0,[z0,z2,z3,z4,z1314,z6]),(0,[z0,z1035,z4,z5,z37,z6]),(0,[z0,z3,z32,z5,z6,z131]),(0,[z234,z3,z4,z5,z6,z131]),(0,[z0,z2,z1315,z4,z5,z6])],[(0,[z0,z2,z1316,z3,z4,z5]),(0,[z59,z2,z3,z73,z5,z6]),(0,[z2,z3,z4,z5,z6,z1317]),(0,[z0,z138,z4,z5,z115,z6]),(0,[z0,z2,z4,z17,z275,z6]),(0,[z97,z2,z15,z4,z5,z6]),(0,[z0,z2,z15,z5,z355,z6]),(0,[z0,z2,z3,z32,z20,z6]),(0,[z2,z192,z3,z4,z45,z6])],[(0,[z46,z47,z3,z4,z5,z6]),(0,[z0,z2,z1318,z4,z5,z6]),(0,[z0,z2,z1319,z4,z5,z6]),(0,[z8,z2,z3,z13,z5,z6])],[(0,[z0,z2,z3,z4,z1320,z6])],[(0,[z70,z2,z3,z254,z5,z6]),(0,[z1321,z0,z3,z4,z5,z6]),(0,[z0,z2,z3,z71,z22,z6]),(0,[z497,z192,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z1322,z6]),(0,[z0,z1029,z3,z4,z5,z6]),(0,[z0,z427,z3,z26,z4,z6])],[(0,[z417,z2,z3,z4,z5,z49]),(0,[z8,z167,z3,z4,z5,z78]),(0,[z439,z2,z3,z5,z22,z6]),(0,[z0,z2,z3,z1323,z5,z6]),(0,[z0,z1324,z3,z4,z5,z6])],[(0,[z0,z2,z1325,z4,z5,z6]),(0,[z1326,z2,z3,z4,z5,z6]),(0,[z0,z26,z4,z37,z78,z6]),(0,[z0,z547,z3,z4,z20,z6])],[(0,[z23,z0,z5,z22,z37,z6])],[(0,[z3,z4,z5,z49,z6,z131]),(0,[z1327,z2,z3,z4,z5,z6]),(0,[z2,z450,z3,z32,z5,z6])],[(0,[z0,z2,z3,z535,z484,z6]),(0,[z0,z2,z4,z5,z1328,z6]),(0,[z0,z295,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z768,z6]),(0,[z302,z2,z3,z26,z4,z6]),(0,[z0,z2,z15,z4,z5,z41]),(0,[z0,z2,z4,z45,z179,z6])],[(0,[z436,z2,z3,z4,z205,z6]),(0,[z378,z2,z3,z4,z94,z6]),(0,[z2,z3,z4,z5,z6,z1329])],[(0,[z76,z2,z3,z259,z5,z6]),(0,[z2,z3,z4,z205,z455,z6]),(0,[z8,z2,z3,z32,z26,z6]),(0,[z0,z2,z3,z1330,z5,z6]),(0,[z0,z1331,z3,z4,z5,z6]),(0,[z0,z2,z3,z5,z1332,z6])],[(0,[z8,z2,z3,z5,z22,z49]),(0,[z0,z2,z535,z5,z37,z6]),(0,[z2,z3,z347,z5,z49,z6]),(0,[z2,z251,z4,z5,z49,z6]),(0,[z23,z3,z4,z5,z6,z445]),(0,[z0,z2,z212,z221,z190,z6])]],
   [[(0,[z0,z1333,z3,z4,z5,z6]),(0,[z2,z411,z4,z5,z49,z6])],[(0,[z55,z2,z69,z32,z5,z6]),(0,[z0,z2,z15,z535,z5,z6]),(0,[z97,z2,z3,z32,z5,z6])],[(0,[z2,z3,z4,z5,z49,z444]),(0,[z0,z3,z5,z319,z78,z6]),(0,[z2,z413,z4,z5,z49,z6]),(0,[z0,z2,z413,z347,z5,z6]),(0,[z0,z25,z3,z26,z4,z78])],[(0,[z8,z2,z3,z347,z5,z6]),(0,[z310,z2,z3,z109,z5,z6])],[(0,[z243,z2,z93,z4,z5,z6]),(0,[z23,z262,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z6,z1334])],[(0,[z0,z2,z163,z85,z5,z6]),(0,[z2,z1335,z3,z4,z5,z6]),(0,[z0,z2,z15,z3,z32,z45]),(0,[z0,z2,z411,z5,z22,z6])],[],[(0,[z0,z2,z3,z26,z535,z6]),(0,[z2,z3,z4,z95,z49,z6])],[(0,[z0,z2,z3,z4,z1336,z6]),(0,[z0,z88,z16,z26,z4,z6]),(0,[z0,z2,z4,z45,z354,z6]),(0,[z0,z2,z3,z5,z1337,z6]),(0,[z0,z483,z3,z4,z263,z6])],[(0,[z0,z2,z15,z4,z298,z6])],[(0,[z0,z2,z3,z4,z1338,z6]),(0,[z0,z3,z4,z835,z5,z6]),(0,[z23,z0,z3,z4,z45,z78]),(0,[z151,z2,z15,z4,z5,z6]),(0,[z89,z0,z317,z3,z6,z18])],[(0,[z371,z3,z4,z5,z49,z6]),(0,[z0,z3,z4,z9,z6,z448]),(0,[z0,z3,z5,z355,z6,z131])],[(0,[z470,z0,z4,z5,z510,z6]),(0,[z0,z3,z535,z5,z78,z6]),(0,[z23,z3,z32,z5,z49,z6]),(0,[z0,z2,z3,z597,z5,z22])],[(0,[z0,z2,z1339,z4,z5,z6]),(0,[z0,z2,z1340,z4,z5,z6]),(0,[z2,z1341,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z1342,z6]),(0,[z0,z2,z3,z4,z1343,z6]),(0,[z339,z0,z3,z242,z5,z6])],[(0,[z0,z2,z3,z26,z4,z480])],[(0,[z0,z88,z4,z5,z216,z6]),(0,[z0,z2,z992,z4,z45,z6])],[(0,[z0,z2,z1344,z4,z5,z6]),(0,[z0,z2,z430,z4,z5,z37]),(0,[z0,z2,z32,z5,z33,z6])],[(0,[z8,z2,z15,z4,z5,z37]),(0,[z470,z0,z3,z5,z22,z6]),(0,[z0,z2,z3,z1345,z5,z6]),(0,[z2,z4,z5,z33,z6,z123])],[(0,[z23,z3,z4,z5,z49,z62]),(0,[z1346,z2,z3,z4,z5,z6]),(0,[z559,z101,z3,z4,z5,z6]),(0,[z0,z2,z3,z22,z914,z6])],[(0,[z0,z2,z1347,z4,z5,z6]),(0,[z23,z0,z3,z4,z5,z578])],[(0,[z0,z2,z3,z4,z1348,z6]),(0,[z234,z2,z3,z5,z355,z6])],[(0,[z8,z2,z5,z22,z37,z6])],[(0,[z8,z15,z4,z5,z78,z6]),(0,[z1349,z2,z3,z4,z5,z6]),(0,[z1350,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z32,z298,z6])],[(0,[z0,z2,z3,z535,z60,z6]),(0,[z23,z89,z0,z3,z6,z18]),(0,[z0,z3,z4,z5,z6,z1351]),(0,[z23,z0,z3,z4,z45,z52]),(0,[z0,z1352,z3,z4,z5,z6]),(0,[z0,z2,z15,z32,z5,z22]),(0,[z0,z256,z3,z4,z45,z6]),(0,[z151,z2,z3,z32,z5,z6]),(0,[z104,z0,z3,z4,z11,z6]),(0,[z2,z192,z3,z4,z149,z6])],[(0,[z0,z1353,z3,z4,z5,z6]),(0,[z2,z348,z3,z4,z5,z49]),(0,[z0,z427,z326,z4,z5,z6])],[(0,[z0,z2,z3,z742,z5,z6]),(0,[z2,z3,z4,z5,z1354,z6]),(0,[z0,z99,z4,z5,z78,z6]),(0,[z1355,z2,z3,z4,z5,z6]),(0,[z0,z15,z5,z22,z78,z6]),(0,[z0,z2,z3,z44,z279,z6]),(0,[z203,z0,z3,z4,z204,z6])],[(0,[z23,z0,z3,z5,z285,z6])],[(0,[z0,z2,z4,z5,z1356,z6]),(0,[z495,z2,z93,z4,z5,z6]),(0,[z0,z2,z413,z4,z484,z6])],[(0,[z0,z2,z3,z4,z1357,z6]),(0,[z8,z2,z3,z4,z5,z634]),(0,[z0,z2,z15,z5,z319,z6]),(0,[z0,z16,z4,z5,z346,z6]),(0,[z0,z2,z15,z4,z403,z6]),(0,[z0,z2,z3,z4,z1358,z6]),(0,[z0,z2,z3,z199,z22,z6]),(0,[z0,z2,z3,z4,z5,z893])],[(0,[z0,z3,z4,z5,z6,z108]),(0,[z0,z2,z3,z4,z1359,z6]),(0,[z0,z2,z3,z4,z1360,z6]),(0,[z786,z2,z3,z5,z22,z6])],[(0,[z0,z2,z15,z4,z5,z560]),(0,[z0,z2,z77,z619,z4,z6])],[(0,[z0,z2,z3,z4,z1361,z6]),(0,[z0,z2,z85,z930,z5,z6]),(0,[z0,z2,z233,z4,z17,z6]),(0,[z0,z2,z26,z4,z37,z6])]],
   [[(0,[z0,z2,z3,z5,z1362,z6]),(0,[z0,z2,z3,z26,z4,z578])],[(0,[z8,z2,z15,z4,z5,z6]),(0,[z8,z2,z3,z5,z319,z98]),(0,[z0,z2,z3,z1363,z5,z6]),(0,[z296,z3,z4,z5,z78,z6]),(0,[z0,z2,z3,z5,z1364,z6]),(0,[z0,z2,z3,z32,z11,z34])],[(0,[z0,z2,z3,z4,z1365,z6]),(0,[z8,z3,z5,z22,z78,z6]),(0,[z0,z130,z3,z4,z5,z78])],[(0,[z0,z2,z1366,z4,z5,z6]),(0,[z2,z580,z3,z5,z359,z6]),(0,[z23,z0,z31,z4,z157,z6]),(0,[z0,z3,z32,z5,z22,z78]),(0,[z0,z317,z4,z5,z37,z6]),(0,[z1367,z2,z3,z4,z45,z6])],[(0,[z0,z2,z3,z4,z1368,z6]),(0,[z1369,z0,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z123]),(0,[z0,z2,z13,z5,z510,z6])],[(0,[z2,z3,z4,z5,z49,z401])],[(0,[z0,z4,z5,z510,z6,z299]),(0,[z2,z15,z4,z5,z49,z41]),(0,[z0,z2,z3,z32,z5,z119]),(0,[z0,z3,z4,z5,z6,z1370]),(0,[z0,z2,z133,z3,z6,z18])],[(0,[z122,z2,z3,z4,z5,z6]),(0,[z64,z2,z3,z205,z22,z6]),(0,[z97,z2,z3,z4,z80,z6])],[(0,[z0,z3,z32,z45,z78,z6]),(0,[z0,z256,z3,z109,z5,z6]),(0,[z97,z2,z411,z4,z5,z6])],[(0,[z0,z2,z3,z32,z403,z6]),(1,[z0,z2,z4,z5,z744])],[(0,[z48,z2,z3,z5,z22,z49])],[(0,[z0,z148,z3,z4,z5,z78]),(0,[z0,z2,z4,z484,z37,z6]),(0,[z0,z2,z3,z1371,z5,z6]),(0,[z0,z184,z3,z5,z235,z6])],[(0,[z2,z19,z4,z5,z37,z49]),(0,[z0,z2,z3,z527,z5,z6]),(0,[z23,z0,z3,z4,z5,z62]),(0,[z0,z1131,z4,z5,z78,z6]),(0,[z3,z4,z5,z6,z123,z335]),(0,[z2,z807,z3,z5,z22,z6])],[(0,[z0,z2,z413,z32,z5,z6]),(0,[z0,z2,z1372,z4,z5,z6])],[(0,[z8,z2,z3,z32,z5,z6]),(0,[z2,z26,z4,z37,z49,z6]),(0,[z23,z0,z4,z5,z354,z62])],[(0,[z0,z1083,z3,z4,z5,z6])],[(0,[z70,z2,z3,z73,z5,z6]),(0,[z0,z2,z1373,z4,z5,z6]),(0,[z70,z2,z3,z579,z5,z6]),(0,[z23,z48,z3,z4,z5,z49]),(0,[z0,z186,z3,z5,z22,z6]),(0,[z0,z2,z3,z109,z26,z6]),(0,[z0,z427,z4,z5,z37,z6])],[(0,[z0,z2,z15,z146,z80,z6]),(0,[z0,z1086,z3,z4,z5,z6])],[(0,[z0,z2,z1374,z4,z5,z6]),(0,[z0,z2,z3,z5,z1375,z6]),(0,[z2,z540,z3,z4,z205,z6]),(0,[z8,z2,z3,z4,z45,z52]),(0,[z497,z3,z4,z5,z49,z6])],[(0,[z0,z1376,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z1163,z6]),(0,[z8,z547,z3,z4,z5,z6]),(0,[z262,z2,z3,z5,z22,z6])],[(0,[z57,z209,z3,z4,z5,z6]),(0,[z0,z2,z3,z1377,z4,z5]),(0,[z0,z2,z1378,z4,z5,z6]),(0,[z0,z66,z3,z475,z4,z6])],[(0,[z0,z3,z4,z5,z78,z105]),(0,[z8,z2,z3,z5,z285,z6]),(0,[z0,z394,z21,z4,z5,z6]),(0,[z302,z2,z4,z5,z37,z6])],[(0,[z0,z371,z3,z347,z5,z6]),(0,[z0,z2,z413,z4,z60,z6]),(0,[z0,z2,z3,z4,z1379,z6])],[(0,[z0,z1380,z3,z4,z5,z6]),(0,[z362,z2,z3,z42,z5,z6]),(0,[z2,z3,z5,z319,z49,z6])],[(0,[z0,z2,z3,z1381,z5,z6]),(0,[z0,z3,z4,z484,z78,z6])],[(0,[z0,z2,z4,z5,z1382,z6]),(0,[z0,z1171,z3,z4,z5,z6]),(0,[z0,z2,z3,z201,z319,z6]),(0,[z0,z2,z15,z4,z263,z6]),(0,[z0,z195,z3,z56,z5,z6]),(0,[z0,z2,z3,z174,z5,z6])],[(0,[z0,z478,z3,z4,z600,z6]),(0,[z0,z344,z16,z4,z5,z6]),(0,[z104,z0,z3,z4,z5,z6]),(0,[z23,z0,z411,z4,z5,z6])],[(0,[z0,z2,z3,z835,z5,z6]),(0,[z89,z0,z2,z411,z6,z18])],[(0,[z0,z2,z3,z320,z45,z6])],[(0,[z0,z2,z15,z4,z5,z260]),(0,[z0,z2,z4,z11,z33,z6])],[(0,[z0,z1383,z3,z4,z5,z6]),(0,[z296,z256,z3,z4,z5,z6]),(0,[z151,z2,z411,z4,z5,z6])],[(0,[z0,z2,z15,z629,z5,z6])]],
   [[(0,[z0,z2,z3,z1384,z4,z6]),(0,[z0,z2,z748,z4,z5,z6]),(0,[z0,z2,z1385,z4,z5,z6])],[(0,[z0,z3,z4,z1386,z5,z6]),(0,[z8,z2,z3,z4,z95,z6]),(0,[z8,z497,z3,z4,z5,z6]),(0,[z2,z3,z535,z5,z49,z6]),(0,[z2,z3,z4,z5,z6,z1387]),(0,[z0,z3,z4,z768,z81,z6]),(0,[z0,z1388,z3,z4,z5,z6]),(0,[z0,z2,z3,z56,z332,z6])],[(0,[z302,z3,z4,z5,z78,z6]),(0,[z1389,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z201,z4,z6])],[(0,[z0,z2,z485,z5,z22,z6]),(0,[z0,z2,z3,z1390,z4,z6]),(0,[z0,z2,z288,z347,z5,z6]),(0,[z35,z0,z3,z150,z5,z6]),(0,[z0,z2,z112,z221,z5,z6]),(0,[z0,z2,z15,z26,z22,z6]),(0,[z0,z2,z3,z279,z22,z6]),(0,[z0,z2,z1391,z4,z5,z6])],[(0,[z2,z1392,z3,z4,z5,z6]),(0,[z0,z2,z336,z32,z5,z6])],[(0,[z0,z2,z3,z4,z1393,z6]),(0,[z0,z3,z4,z5,z216,z78]),(0,[z0,z2,z3,z32,z263,z6])],[(0,[z0,z3,z26,z4,z6,z108])],[(0,[z23,z451,z3,z4,z5,z6]),(0,[z310,z256,z3,z4,z5,z6])],[(0,[z2,z3,z4,z5,z6,z787]),(0,[z0,z1394,z3,z4,z5,z6]),(0,[z0,z2,z329,z3,z6,z18])],[(0,[z23,z64,z3,z4,z205,z6]),(0,[z0,z4,z5,z37,z6,z131])],[(0,[z0,z1395,z3,z4,z5,z6]),(0,[z70,z478,z3,z4,z5,z6]),(0,[z0,z116,z3,z414,z5,z6])],[(0,[z0,z2,z3,z4,z1396,z6]),(0,[z46,z47,z15,z4,z5,z6]),(0,[z0,z2,z3,z1397,z5,z6]),(0,[z0,z2,z77,z4,z743,z6]),(0,[z89,z0,z2,z15,z6,z18]),(0,[z0,z90,z4,z5,z6,z131])],[],[(0,[z2,z99,z4,z5,z49,z6]),(0,[z0,z3,z4,z516,z81,z6]),(0,[z0,z2,z31,z305,z4,z6]),(0,[z2,z3,z26,z4,z6,z123])],[(0,[z0,z2,z3,z4,z45,z6]),(0,[z478,z3,z4,z5,z49,z6]),(0,[z23,z0,z594,z3,z4,z5]),(0,[z0,z3,z4,z5,z6,z1398]),(0,[z0,z371,z3,z4,z484,z6]),(0,[z0,z2,z4,z5,z1399,z6]),(0,[z2,z451,z3,z26,z4,z6]),(0,[z0,z1400,z3,z4,z5,z6])],[(0,[z169,z208,z3,z4,z5,z6]),(0,[z483,z3,z4,z5,z49,z6]),(0,[z2,z3,z4,z45,z6,z445])],[(0,[z0,z2,z1401,z4,z5,z6]),(0,[z0,z2,z266,z4,z157,z6]),(0,[z0,z3,z4,z5,z6,z1402]),(0,[z0,z2,z3,z298,z22,z6])],[(0,[z23,z0,z3,z4,z193,z6])],[(0,[z599,z208,z3,z4,z5,z6]),(0,[z470,z0,z3,z26,z4,z6]),(0,[z0,z2,z413,z535,z5,z6]),(0,[z0,z295,z15,z4,z5,z6])],[(0,[z0,z2,z3,z1403,z5,z6]),(0,[z0,z371,z15,z4,z5,z6]),(0,[z0,z2,z3,z5,z198,z6])],[(0,[z0,z2,z3,z1404,z5,z6]),(0,[z0,z1405,z3,z4,z5,z6]),(0,[z0,z2,z3,z1406,z5,z6]),(0,[z8,z2,z411,z4,z5,z6]),(0,[z0,z2,z3,z1407,z4,z6]),(0,[z0,z2,z212,z144,z5,z6])],[(0,[z0,z2,z3,z4,z1408,z6]),(0,[z0,z2,z3,z4,z1409,z6]),(0,[z0,z2,z396,z5,z22,z6])],[(0,[z35,z0,z3,z337,z5,z6]),(0,[z0,z739,z3,z4,z45,z6])],[(0,[z23,z0,z15,z261,z4,z5]),(0,[z0,z2,z82,z4,z5,z6]),(0,[z0,z497,z336,z4,z5,z6])],[(0,[z46,z47,z3,z32,z5,z6]),(0,[z64,z2,z3,z300,z4,z6]),(0,[z0,z2,z3,z4,z45,z568]),(0,[z8,z2,z3,z4,z318,z98]),(0,[z0,z162,z4,z5,z78,z6]),(0,[z0,z2,z19,z4,z279,z37]),(0,[z0,z497,z3,z4,z263,z6])],[(0,[z0,z14,z3,z4,z5,z6]),(0,[z0,z167,z3,z527,z5,z78]),(0,[z0,z2,z90,z5,z355,z6])],[(0,[z70,z2,z3,z431,z5,z6]),(0,[z0,z2,z31,z4,z343,z6])],[(0,[z0,z313,z485,z4,z5,z6])],[(0,[z0,z2,z1410,z4,z5,z6]),(0,[z0,z2,z288,z4,z484,z6]),(0,[z2,z3,z32,z45,z49,z6]),(0,[z0,z344,z100,z4,z5,z6])],[(0,[z0,z2,z1411,z4,z5,z6]),(0,[z400,z2,z3,z4,z71,z6]),(0,[z0,z2,z3,z1412,z5,z6])],[(0,[z0,z963,z3,z4,z5,z6]),(0,[z0,z2,z3,z1413,z5,z6]),(0,[z0,z2,z3,z797,z22,z6])]],
   [[(0,[z2,z857,z4,z5,z49,z6]),(0,[z0,z2,z3,z109,z5,z6]),(0,[z0,z2,z15,z32,z5,z41]),(0,[z0,z295,z3,z32,z5,z6]),(0,[z0,z2,z3,z32,z5,z297]),(0,[z0,z3,z32,z5,z335,z34])],[(0,[z0,z371,z3,z32,z5,z6]),(0,[z400,z2,z3,z442,z5,z6])],[(0,[z76,z2,z3,z314,z5,z6]),(0,[z2,z3,z4,z5,z1414,z6]),(0,[z362,z2,z3,z312,z5,z6])],[(0,[z0,z2,z3,z4,z1415,z6]),(0,[z23,z4,z5,z37,z49,z6]),(0,[z0,z534,z3,z4,z81,z6])],[(0,[z0,z2,z212,z221,z446,z6]),(0,[z0,z2,z77,z4,z240,z6]),(0,[z2,z1416,z3,z4,z5,z6])],[(0,[z0,z2,z3,z32,z5,z364]),(0,[z23,z48,z0,z3,z32,z5]),(0,[z0,z84,z15,z4,z9,z6])],[(0,[z8,z2,z3,z4,z190,z6]),(0,[z0,z1417,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z1418,z6]),(0,[z1419,z0,z3,z4,z5,z6]),(0,[z0,z2,z1420,z4,z5,z6]),(0,[z0,z158,z3,z5,z22,z6]),(0,[z0,z2,z350,z329,z3,z6])],[(0,[z0,z2,z4,z5,z1421,z6]),(0,[z1422,z2,z3,z4,z5,z6])],[],[(0,[z3,z4,z5,z78,z6,z445])],[(0,[z0,z2,z3,z4,z1423,z6]),(0,[z2,z580,z3,z42,z5,z6]),(0,[z0,z2,z3,z4,z1424,z6]),(0,[z0,z371,z3,z4,z60,z6]),(0,[z2,z15,z296,z4,z5,z6])],[(0,[z0,z559,z212,z221,z5,z6])],[(0,[z48,z2,z3,z26,z4,z49]),(0,[z0,z2,z32,z5,z37,z6])],[(0,[z0,z2,z3,z4,z1425,z6]),(0,[z2,z3,z4,z484,z49,z6]),(0,[z23,z0,z3,z4,z5,z92])],[(0,[z0,z2,z3,z1426,z5,z6]),(0,[z400,z2,z3,z26,z4,z6]),(0,[z0,z2,z15,z4,z5,z345])],[(0,[z417,z0,z3,z4,z5,z78]),(0,[z0,z88,z407,z4,z5,z6]),(0,[z0,z1427,z3,z4,z5,z6]),(0,[z0,z256,z3,z4,z279,z6])],[],[(0,[z0,z2,z3,z4,z1428,z6]),(0,[z0,z2,z36,z5,z22,z6]),(0,[z0,z2,z3,z45,z285,z6]),(0,[z0,z2,z3,z636,z5,z22])],[(0,[z0,z313,z3,z5,z22,z6]),(1,[z0,z3,z4,z768,z6]),(0,[z0,z84,z3,z32,z9,z6]),(0,[z0,z2,z4,z71,z37,z6]),(0,[z0,z317,z321,z4,z5,z6]),(0,[z0,z2,z3,z4,z149,z6])],[(0,[z0,z1429,z3,z4,z5,z6]),(0,[z0,z2,z31,z4,z86,z6])],[(0,[z0,z2,z3,z4,z286,z6]),(0,[z0,z311,z3,z4,z81,z6]),(0,[z0,z2,z3,z4,z45,z591]),(0,[z0,z427,z3,z174,z5,z6])],[(0,[z262,z2,z3,z26,z4,z6])],[(0,[z57,z208,z3,z26,z4,z6]),(0,[z51,z2,z3,z5,z22,z6]),(1,[z0,z3,z4,z5,z763]),(0,[z0,z2,z239,z26,z4,z6])],[(0,[z0,z336,z4,z5,z78,z6]),(0,[z0,z3,z4,z45,z6,z335]),(0,[z2,z450,z3,z5,z22,z6])],[(0,[z46,z38,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z861,z6]),(0,[z0,z2,z288,z4,z60,z6]),(0,[z1430,z0,z3,z4,z5,z6]),(0,[z0,z2,z1307,z4,z5,z6])],[(0,[z23,z0,z485,z4,z5,z6]),(0,[z2,z3,z4,z742,z5,z6]),(0,[z0,z2,z201,z4,z510,z6]),(0,[z65,z2,z3,z5,z22,z6]),(0,[z1282,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z5,z1431,z6]),(0,[z0,z2,z3,z13,z45,z6]),(0,[z0,z195,z3,z26,z4,z6])],[(0,[z0,z2,z4,z446,z37,z6])],[(0,[z0,z2,z4,z60,z37,z6])],[(0,[z0,z2,z3,z1432,z4,z6]),(0,[z0,z167,z3,z4,z45,z78]),(0,[z0,z2,z1252,z5,z22,z6])],[(0,[z2,z592,z93,z4,z5,z6]),(0,[z0,z2,z1433,z4,z5,z6]),(0,[z122,z2,z15,z4,z5,z6])],[(0,[z0,z2,z3,z1434,z5,z6]),(0,[z76,z2,z219,z42,z5,z6]),(0,[z211,z2,z3,z268,z4,z6])]],
   [[(0,[z310,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z1435,z5,z6]),(0,[z8,z186,z3,z4,z5,z6]),(0,[z0,z2,z1436,z4,z5,z6]),(0,[z0,z2,z3,z32,z5,z893])],[(0,[z1437,z2,z3,z4,z5,z6]),(0,[z0,z2,z1438,z4,z5,z6]),(0,[z2,z1161,z3,z4,z5,z6])],[(0,[z0,z3,z4,z5,z6,z1439]),(0,[z2,z192,z3,z4,z5,z6]),(0,[z70,z3,z73,z5,z78,z6]),(0,[z0,z559,z3,z5,z22,z6]),(0,[z0,z2,z163,z96,z5,z6]),(0,[z0,z2,z4,z17,z387,z6])],[(0,[z0,z2,z3,z4,z1440,z6]),(0,[z0,z2,z99,z5,z22,z6]),(0,[z23,z0,z15,z4,z5,z62]),(0,[z0,z2,z15,z527,z5,z6]),(0,[z0,z2,z4,z5,z1441,z6])],[(0,[z0,z2,z5,z355,z37,z6])],[(0,[z1442,z2,z3,z4,z5,z6])],[(0,[z0,z2,z485,z26,z4,z6]),(0,[z51,z2,z3,z4,z50,z6]),(0,[z0,z3,z4,z5,z6,z1443]),(0,[z0,z295,z3,z4,z80,z6])],[(0,[z0,z2,z4,z5,z37,z548]),(0,[z0,z2,z594,z3,z4,z45]),(0,[z8,z2,z90,z4,z5,z6]),(0,[z0,z371,z3,z535,z5,z6]),(0,[z0,z564,z21,z4,z5,z6]),(0,[z0,z2,z3,z4,z1444,z6]),(0,[z0,z295,z411,z4,z5,z6])],[(0,[z0,z2,z3,z4,z1445,z6]),(0,[z76,z2,z3,z42,z5,z6]),(0,[z0,z3,z4,z600,z78,z6]),(0,[z0,z2,z3,z347,z45,z6]),(0,[z0,z2,z3,z4,z1446,z6]),(0,[z0,z2,z3,z426,z4,z45]),(0,[z2,z451,z4,z5,z37,z6]),(0,[z0,z3,z4,z446,z78,z6]),(0,[z0,z3,z4,z182,z6,z448])],[(0,[z0,z3,z4,z60,z78,z6]),(0,[z0,z21,z4,z5,z641,z6]),(0,[z65,z2,z3,z4,z50,z6]),(0,[z0,z2,z3,z4,z5,z1447]),(0,[z0,z158,z3,z5,z355,z6])],[(0,[z23,z0,z4,z5,z510,z6]),(0,[z0,z2,z563,z85,z5,z6])],[(0,[z0,z1448,z2,z3,z4,z6]),(0,[z15,z4,z5,z49,z78,z6]),(0,[z23,z0,z396,z4,z5,z6]),(0,[z122,z2,z3,z32,z5,z6]),(0,[z0,z2,z1268,z5,z22,z6])],[(0,[z140,z46,z3,z4,z5,z6]),(0,[z23,z70,z3,z73,z5,z6]),(0,[z470,z0,z4,z5,z37,z6]),(0,[z0,z2,z3,z1449,z5,z6]),(0,[z103,z3,z4,z5,z6,z335])],[(0,[z51,z2,z36,z4,z5,z6])],[(0,[z2,z162,z4,z5,z49,z6]),(0,[z2,z1450,z3,z4,z5,z6]),(0,[z0,z2,z396,z4,z298,z6])],[(0,[z0,z2,z3,z4,z1451,z6]),(0,[z23,z0,z3,z5,z22,z6]),(0,[z23,z400,z3,z4,z5,z6])],[(0,[z65,z2,z36,z4,z5,z6]),(0,[z23,z0,z3,z56,z5,z6]),(0,[z23,z0,z3,z32,z5,z62]),(0,[z0,z2,z15,z261,z4,z45])],[(0,[z1452,z0,z3,z4,z5,z6]),(0,[z1453,z2,z3,z4,z5,z6]),(0,[z104,z0,z15,z4,z5,z6]),(0,[z1454,z2,z3,z4,z5,z6])],[],[(0,[z0,z14,z3,z347,z5,z6]),(0,[z0,z2,z99,z4,z50,z6]),(0,[z0,z2,z3,z898,z4,z6])],[(0,[z0,z1455,z3,z4,z5,z6]),(0,[z0,z3,z32,z5,z6,z108])],[(0,[z0,z2,z288,z535,z5,z6]),(0,[z1456,z2,z3,z4,z5,z6]),(0,[z0,z1457,z3,z4,z5,z6])],[(0,[z0,z2,z713,z4,z5,z6]),(0,[z0,z2,z3,z4,z1458,z6]),(0,[z0,z2,z955,z4,z5,z6]),(0,[z188,z0,z16,z4,z5,z6]),(0,[z0,z2,z15,z4,z45,z37]),(0,[z262,z2,z326,z4,z5,z6])],[(0,[z302,z2,z3,z4,z5,z6]),(0,[z0,z2,z1459,z4,z5,z6]),(0,[z23,z0,z3,z5,z285,z62]),(0,[z0,z2,z4,z199,z37,z6]),(0,[z0,z2,z3,z32,z1163,z6])],[(0,[z0,z1388,z15,z4,z5,z6]),(0,[z0,z483,z3,z4,z149,z6])],[(0,[z0,z3,z4,z5,z6,z1460]),(0,[z0,z3,z955,z4,z5,z6]),(0,[z0,z2,z4,z11,z37,z6]),(0,[z0,z2,z911,z5,z22,z6])],[(0,[z0,z4,z5,z510,z78,z6]),(0,[z0,z2,z15,z201,z4,z6]),(0,[z0,z2,z3,z4,z1461,z6]),(0,[z2,z61,z4,z5,z6,z111])],[(0,[z0,z2,z3,z1462,z5,z6]),(0,[z0,z2,z15,z32,z5,z34]),(0,[z2,z3,z32,z5,z6,z123]),(0,[z104,z103,z3,z4,z5,z6])],[(0,[z0,z2,z15,z4,z5,z401]),(1,[z23,z8,z3,z32,z5]),(0,[z3,z4,z5,z49,z6,z108]),(0,[z0,z2,z3,z144,z5,z22])],[(0,[z0,z1171,z3,z32,z5,z6])],[(0,[z8,z2,z3,z26,z4,z98]),(0,[z0,z2,z3,z1463,z5,z6]),(0,[z0,z167,z2,z15,z32,z5]),(0,[z104,z0,z3,z32,z5,z6])],[]],
   [[(0,[z70,z2,z3,z175,z5,z6]),(0,[z0,z2,z1464,z4,z5,z6])],[(0,[z23,z0,z3,z181,z4,z6]),(0,[z0,z2,z3,z80,z6,z960])],[(0,[z64,z2,z4,z205,z37,z6])],[(0,[z0,z2,z3,z527,z95,z6])],[(0,[z245,z2,z69,z4,z5,z6]),(0,[z0,z2,z3,z4,z1465,z6]),(0,[z0,z2,z174,z5,z37,z6]),(0,[z0,z2,z748,z32,z5,z6])],[(0,[z0,z2,z3,z5,z1466,z6]),(0,[z48,z2,z4,z5,z37,z49]),(0,[z0,z2,z3,z4,z1467,z6]),(0,[z0,z1388,z3,z32,z5,z6]),(0,[z0,z143,z3,z26,z4,z6])],[(0,[z0,z3,z4,z5,z6,z1468]),(0,[z8,z2,z396,z4,z5,z6]),(0,[z0,z371,z413,z4,z5,z6]),(0,[z23,z0,z36,z4,z5,z6]),(0,[z0,z3,z4,z11,z78,z6]),(0,[z0,z1469,z3,z4,z5,z6]),(0,[z0,z2,z15,z4,z45,z6])],[(0,[z0,z2,z1470,z4,z5,z6]),(0,[z0,z2,z3,z1471,z5,z6]),(0,[z23,z51,z3,z4,z5,z6]),(0,[z400,z2,z4,z5,z37,z6]),(0,[z0,z2,z15,z4,z5,z412])],[(0,[z0,z2,z1472,z4,z5,z6])],[(0,[z0,z19,z4,z5,z37,z78]),(0,[z2,z101,z3,z32,z5,z6]),(0,[z0,z2,z3,z26,z4,z45])],[(0,[z0,z2,z1473,z4,z5,z6]),(0,[z8,z66,z3,z4,z81,z6]),(0,[z0,z3,z4,z9,z704,z6]),(0,[z439,z2,z3,z527,z5,z6]),(0,[z0,z212,z221,z5,z78,z6]),(0,[z0,z2,z212,z930,z5,z6]),(0,[z0,z2,z15,z32,z45,z5]),(0,[z2,z296,z3,z44,z5,z6])],[(0,[z8,z2,z3,z56,z5,z6]),(0,[z0,z2,z15,z5,z198,z6])],[(0,[z8,z3,z4,z5,z6,z131]),(0,[z1474,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z1080,z22,z6]),(0,[z0,z2,z3,z363,z160,z6])],[(0,[z0,z2,z3,z32,z640,z5]),(0,[z1475,z2,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z78,z591])],[(0,[z0,z2,z1476,z4,z5,z6]),(0,[z23,z0,z4,z5,z33,z6]),(0,[z0,z2,z3,z1477,z5,z6]),(0,[z0,z2,z4,z20,z37,z6]),(0,[z262,z2,z4,z5,z37,z6])],[(0,[z57,z208,z4,z5,z37,z6]),(0,[z23,z0,z15,z32,z4,z5])],[(0,[z385,z2,z3,z4,z205,z6]),(0,[z617,z2,z3,z4,z94,z6]),(0,[z2,z3,z4,z5,z1478,z6]),(0,[z935,z2,z3,z5,z22,z6])],[(0,[z0,z14,z15,z4,z5,z6]),(1,[z0,z3,z835,z5,z6]),(0,[z0,z3,z174,z5,z78,z6]),(0,[z1367,z2,z3,z4,z5,z6])],[(0,[z0,z2,z163,z137,z5,z6]),(0,[z0,z2,z3,z4,z1479,z6]),(0,[z393,z209,z3,z4,z5,z6]),(0,[z23,z450,z3,z4,z5,z6])],[(0,[z76,z2,z3,z312,z5,z6]),(0,[z0,z2,z4,z5,z37,z92]),(0,[z0,z2,z36,z26,z4,z6]),(0,[z0,z195,z4,z5,z37,z6]),(0,[z0,z2,z3,z32,z45,z6])],[(0,[z400,z3,z4,z5,z78,z6])],[(0,[z23,z8,z3,z32,z4,z5]),(0,[z8,z2,z288,z4,z5,z6]),(0,[z0,z15,z4,z5,z6,z299]),(0,[z0,z15,z186,z4,z5,z6])],[(0,[z8,z158,z3,z4,z5,z6])],[(0,[z0,z2,z3,z32,z5,z418]),(0,[z0,z2,z3,z1480,z5,z6]),(0,[z0,z2,z15,z109,z5,z6])],[(0,[z23,z0,z99,z4,z5,z6]),(0,[z0,z2,z252,z4,z157,z6]),(0,[z0,z547,z3,z4,z45,z6]),(0,[z0,z547,z3,z44,z5,z6]),(0,[z0,z934,z3,z4,z5,z6])],[(0,[z0,z2,z4,z5,z1481,z6]),(0,[z0,z2,z4,z5,z1482,z6]),(0,[z2,z450,z3,z26,z4,z6])],[(0,[z0,z2,z3,z4,z11,z6])],[],[(0,[z57,z776,z3,z4,z5,z6]),(0,[z0,z2,z82,z32,z5,z6])],[(0,[z2,z3,z4,z600,z49,z6]),(0,[z2,z3,z4,z446,z49,z6]),(0,[z0,z2,z1483,z4,z5,z6]),(0,[z0,z195,z3,z4,z199,z6]),(0,[z0,z2,z3,z227,z6,z18]),(0,[z0,z2,z326,z5,z22,z6])],[(0,[z8,z3,z4,z5,z6,z299]),(0,[z0,z14,z3,z32,z5,z6]),(0,[z2,z3,z4,z60,z49,z6]),(0,[z0,z16,z4,z5,z6,z301]),(0,[z2,z15,z101,z4,z5,z6])],[(0,[z0,z3,z4,z5,z78,z670]),(0,[z0,z2,z3,z4,z1484,z6]),(0,[z0,z2,z1485,z4,z5,z6]),(0,[z0,z2,z1486,z4,z5,z6]),(0,[z0,z3,z4,z199,z6,z108]),(0,[z0,z2,z3,z44,z20,z6]),(0,[z97,z2,z3,z26,z4,z6])]],
   [[],[(0,[z8,z2,z36,z4,z5,z6]),(0,[z0,z3,z5,z22,z6,z299]),(0,[z1487,z2,z3,z4,z5,z6]),(0,[z51,z2,z3,z4,z403,z6]),(0,[z23,z0,z3,z4,z71,z6]),(0,[z0,z2,z336,z5,z22,z6])],[(0,[z8,z313,z3,z4,z5,z6]),(0,[z1488,z0,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z1489,z6]),(0,[z0,z2,z4,z5,z1490,z6]),(0,[z0,z2,z1259,z26,z4,z6])],[(0,[z2,z3,z4,z1288,z49,z6]),(0,[z65,z2,z3,z4,z403,z6]),(0,[z23,z0,z3,z442,z5,z6]),(0,[z3,z4,z5,z6,z108,z197]),(0,[z2,z757,z3,z26,z4,z6])],[(0,[z0,z2,z1491,z4,z5,z6]),(0,[z0,z2,z3,z26,z4,z113]),(0,[z0,z88,z955,z4,z5,z6])],[(0,[z0,z2,z3,z1492,z5,z6]),(0,[z0,z2,z3,z4,z1493,z6]),(0,[z0,z3,z4,z5,z6,z1494]),(0,[z2,z3,z5,z355,z49,z6]),(0,[z0,z88,z100,z4,z5,z6]),(0,[z0,z497,z3,z4,z45,z6]),(0,[z234,z2,z3,z4,z45,z6]),(0,[z0,z143,z326,z4,z5,z6])],[(0,[z0,z2,z1495,z4,z5,z6]),(0,[z23,z122,z3,z4,z5,z6]),(0,[z0,z2,z3,z26,z198,z6]),(0,[z1015,z2,z3,z4,z5,z6])],[(0,[z0,z16,z955,z4,z5,z6]),(0,[z718,z2,z3,z4,z5,z6]),(0,[z0,z2,z212,z5,z487,z6])],[(0,[z8,z2,z4,z5,z33,z6]),(0,[z0,z77,z4,z17,z78,z6]),(0,[z0,z2,z3,z4,z1496,z6]),(0,[z0,z2,z15,z4,z149,z6]),(0,[z0,z547,z3,z109,z5,z6])],[(0,[z0,z2,z3,z320,z5,z6]),(0,[z2,z1497,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z446,z6])],[],[(0,[z0,z1498,z3,z4,z5,z6]),(0,[z439,z2,z3,z4,z45,z6])],[(0,[z1499,z2,z3,z4,z5,z6]),(0,[z0,z2,z99,z4,z403,z6]),(0,[z0,z2,z3,z4,z1500,z6]),(0,[z0,z2,z1501,z4,z5,z6])],[(0,[z0,z2,z1502,z4,z5,z6]),(0,[z0,z1503,z3,z4,z5,z6]),(0,[z2,z4,z5,z510,z49,z6]),(0,[z0,z2,z1504,z4,z5,z6]),(0,[z0,z2,z3,z363,z80,z6]),(0,[z0,z497,z82,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z370]),(0,[z2,z3,z4,z94,z6,z107])],[(0,[z23,z0,z3,z26,z4,z6]),(0,[z0,z3,z4,z5,z6,z1505])],[(0,[z8,z559,z3,z4,z5,z6]),(0,[z3,z32,z5,z49,z78,z6]),(0,[z2,z1506,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z113]),(0,[z8,z2,z99,z4,z5,z6]),(0,[z0,z430,z3,z4,z5,z78])],[(0,[z8,z2,z3,z4,z45,z49])],[(0,[z2,z3,z4,z5,z560,z49]),(0,[z23,z0,z3,z32,z5,z22]),(0,[z151,z2,z3,z26,z4,z6])],[(0,[z0,z2,z4,z5,z1507,z6]),(0,[z669,z2,z3,z4,z205,z6]),(0,[z243,z2,z185,z4,z5,z6]),(0,[z0,z1508,z3,z4,z5,z6]),(0,[z0,z2,z3,z32,z149,z6])],[(0,[z0,z2,z3,z1509,z4,z5]),(0,[z310,z2,z15,z4,z5,z6])],[(0,[z0,z1510,z3,z4,z5,z6]),(0,[z0,z2,z3,z13,z26,z6])],[(0,[z0,z3,z4,z5,z6,z1511]),(0,[z0,z2,z3,z4,z1512,z6]),(0,[z0,z3,z4,z5,z763,z62])],[(0,[z470,z0,z3,z201,z4,z6]),(0,[z0,z2,z411,z4,z45,z6]),(0,[z2,z450,z326,z4,z5,z6])],[(0,[z2,z3,z4,z11,z49,z6]),(0,[z0,z2,z3,z32,z5,z525]),(0,[z0,z2,z3,z1513,z5,z6]),(0,[z0,z2,z162,z32,z5,z6])],[(0,[z8,z2,z3,z4,z71,z6]),(0,[z0,z269,z3,z4,z81,z6]),(0,[z0,z2,z3,z597,z4,z45]),(0,[z0,z2,z3,z1514,z5,z6]),(0,[z0,z295,z3,z5,z22,z6]),(0,[z0,z2,z1307,z32,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6]),(0,[z0,z1515,z3,z4,z5,z6]),(0,[z0,z2,z15,z56,z5,z41]),(0,[z1282,z2,z3,z32,z5,z6])],[(0,[z0,z2,z1516,z4,z5,z6]),(0,[z0,z143,z4,z5,z37,z6]),(0,[z1517,z2,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z1518,z6])],[(0,[z8,z2,z3,z442,z5,z6]),(0,[z2,z212,z221,z5,z49,z6]),(0,[z0,z2,z32,z26,z37,z6])]],
   [[(0,[z0,z2,z1519,z4,z5,z6])],[(0,[z0,z2,z4,z45,z510,z6]),(0,[z0,z2,z3,z403,z22,z6]),(0,[z23,z0,z2,z3,z32,z45]),(0,[z2,z101,z3,z4,z190,z6]),(0,[z0,z2,z187,z85,z5,z6])],[(0,[z8,z2,z3,z4,z5,z374]),(0,[z1520,z2,z3,z4,z5,z6]),(0,[z0,z2,z15,z653,z4,z5])],[(0,[z2,z1521,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z738,z6]),(0,[z0,z2,z3,z1522,z5,z6]),(0,[z8,z3,z4,z5,z78,z98]),(0,[z310,z2,z3,z32,z5,z6])],[(0,[z0,z3,z4,z5,z6,z1523]),(0,[z0,z3,z4,z5,z525,z78]),(0,[z0,z739,z3,z4,z5,z6]),(0,[z0,z246,z3,z4,z182,z6])],[(0,[z470,z0,z3,z4,z45,z6]),(0,[z2,z3,z174,z5,z49,z6]),(0,[z23,z0,z15,z5,z22,z6]),(0,[z0,z2,z163,z68,z5,z6]),(0,[z0,z2,z3,z45,z22,z6]),(0,[z2,z192,z3,z32,z5,z6]),(0,[z24,z2,z3,z5,z22,z6])],[(0,[z8,z2,z3,z4,z5,z293]),(0,[z8,z2,z129,z4,z5,z98]),(0,[z2,z3,z4,z5,z6,z1524]),(0,[z0,z2,z15,z32,z4,z45])],[(0,[z0,z371,z288,z4,z5,z6]),(0,[z0,z3,z4,z45,z6,z131])],[(0,[z427,z3,z4,z5,z49,z6]),(0,[z0,z2,z1525,z4,z5,z6]),(0,[z1526,z2,z3,z4,z5,z6]),(0,[z0,z396,z4,z5,z78,z6]),(0,[z310,z547,z3,z4,z5,z6]),(0,[z0,z2,z19,z5,z22,z37]),(0,[z0,z497,z3,z4,z149,z6])],[(0,[z0,z2,z221,z5,z604,z6])],[(0,[z0,z2,z413,z26,z4,z6]),(0,[z0,z4,z5,z37,z6,z108])],[(0,[z8,z2,z3,z26,z4,z6]),(0,[z23,z8,z3,z5,z22,z6]),(0,[z349,z3,z4,z5,z277,z6]),(0,[z0,z3,z32,z26,z78,z6]),(0,[z0,z3,z4,z263,z78,z6])],[(0,[z0,z1527,z3,z4,z5,z6]),(0,[z463,z2,z3,z4,z489,z6]),(0,[z0,z2,z3,z4,z1528,z6])],[],[(0,[z23,z0,z15,z4,z5,z78]),(1,[z23,z0,z15,z32,z5]),(0,[z0,z2,z3,z32,z5,z488])],[(0,[z23,z0,z3,z4,z5,z292])],[(0,[z0,z3,z4,z5,z1529,z6]),(1,[z2,z3,z4,z5,z787]),(0,[z2,z451,z251,z4,z5,z6]),(0,[z0,z239,z4,z5,z78,z6]),(0,[z0,z2,z4,z190,z37,z6]),(0,[z0,z2,z56,z5,z37,z6])],[(0,[z2,z592,z4,z5,z333,z6]),(0,[z23,z0,z326,z4,z5,z6]),(0,[z2,z4,z5,z37,z6,z123]),(0,[z2,z450,z4,z5,z37,z6]),(0,[z0,z1530,z3,z4,z5,z6]),(0,[z0,z3,z26,z4,z6,z335]),(0,[z0,z2,z4,z45,z179,z52]),(0,[z262,z2,z3,z174,z5,z6])],[(0,[z3,z5,z22,z49,z78,z6]),(0,[z0,z2,z15,z4,z5,z506])],[(0,[z29,z2,z93,z4,z5,z6]),(0,[z23,z0,z653,z3,z4,z5]),(0,[z0,z2,z1531,z4,z5,z6])],[(0,[z0,z1532,z3,z4,z5,z6]),(0,[z23,z8,z3,z4,z5,z78]),(0,[z0,z2,z3,z32,z5,z496]),(0,[z0,z2,z3,z4,z1533,z6])],[(0,[z23,z0,z336,z4,z5,z6]),(0,[z0,z100,z4,z5,z6,z301]),(0,[z0,z2,z3,z199,z198,z6]),(0,[z378,z2,z3,z268,z4,z6])],[(0,[z0,z2,z321,z4,z6,z18]),(0,[z0,z2,z1534,z4,z5,z6]),(0,[z1241,z2,z3,z4,z5,z6])],[(0,[z2,z776,z3,z4,z5,z6]),(0,[z0,z167,z3,z320,z5,z78]),(0,[z97,z2,z4,z5,z37,z6]),(0,[z0,z2,z3,z80,z477,z6])],[(0,[z0,z2,z1535,z4,z5,z6]),(0,[z8,z2,z3,z44,z5,z6]),(0,[z0,z2,z201,z4,z37,z6])],[(0,[z1536,z2,z3,z4,z5,z6]),(0,[z2,z3,z181,z4,z6,z111])],[(0,[z8,z2,z928,z4,z5,z6]),(0,[z0,z2,z1537,z4,z5,z6]),(0,[z103,z2,z3,z5,z22,z6]),(0,[z2,z3,z4,z298,z6,z123])],[(0,[z0,z2,z3,z1538,z5,z6]),(0,[z76,z2,z3,z26,z42,z6]),(0,[z23,z0,z3,z32,z5,z78]),(0,[z2,z3,z5,z285,z6,z111]),(0,[z0,z1539,z3,z4,z5,z6])],[(0,[z0,z2,z348,z3,z32,z5]),(0,[z0,z2,z3,z4,z1540,z6]),(0,[z0,z895,z3,z4,z45,z6])],[(0,[z2,z77,z4,z17,z49,z6]),(0,[z0,z3,z4,z190,z78,z6])],[(0,[z48,z2,z3,z4,z45,z49]),(0,[z0,z321,z4,z5,z78,z6]),(0,[z0,z2,z19,z4,z20,z37]),(0,[z0,z2,z326,z26,z4,z6])]],
   [[(0,[z0,z2,z15,z26,z4,z45])],[(0,[z8,z2,z15,z5,z22,z6]),(0,[z23,z3,z4,z45,z49,z6]),(0,[z23,z0,z3,z4,z5,z214]),(0,[z0,z2,z251,z4,z193,z6]),(0,[z0,z2,z992,z32,z5,z6])],[],[(0,[z0,z3,z4,z5,z1541,z6]),(0,[z0,z2,z4,z5,z1542,z6]),(0,[z0,z483,z3,z4,z5,z6]),(0,[z23,z0,z3,z4,z5,z704]),(0,[z23,z1036,z3,z4,z5,z6]),(0,[z2,z15,z4,z5,z6,z111]),(0,[z0,z2,z336,z26,z4,z6])],[(0,[z0,z1543,z3,z4,z5,z6]),(0,[z0,z603,z21,z4,z5,z6])],[(0,[z2,z15,z4,z5,z37,z49]),(0,[z0,z2,z1544,z4,z5,z6]),(0,[z0,z2,z3,z181,z285,z6]),(0,[z97,z3,z4,z5,z78,z6]),(0,[z0,z186,z3,z4,z45,z6])],[(0,[z0,z2,z1545,z4,z5,z6]),(0,[z0,z2,z4,z5,z1546,z6])],[(0,[z0,z2,z3,z95,z22,z6]),(0,[z0,z326,z4,z5,z78,z6]),(0,[z0,z2,z3,z1322,z22,z6])],[(0,[z55,z2,z231,z4,z5,z6]),(0,[z0,z2,z3,z13,z5,z6]),(0,[z2,z3,z4,z5,z6,z1547]),(0,[z122,z2,z3,z56,z5,z6])],[(0,[z0,z2,z3,z4,z1548,z6]),(0,[z0,z256,z3,z32,z5,z6]),(0,[z0,z2,z3,z45,z355,z6])],[(0,[z48,z14,z3,z4,z5,z49]),(0,[z23,z0,z4,z5,z37,z6]),(0,[z0,z2,z3,z1242,z22,z6])],[(0,[z0,z2,z1549,z4,z5,z6]),(0,[z0,z66,z3,z4,z768,z6]),(0,[z0,z167,z3,z4,z5,z78])],[(0,[z23,z400,z3,z4,z5,z62]),(0,[z23,z0,z3,z5,z22,z62]),(0,[z0,z2,z90,z4,z45,z6])],[(0,[z8,z2,z326,z4,z5,z6]),(0,[z0,z2,z357,z221,z5,z6])],[(0,[z84,z3,z4,z9,z49,z6]),(0,[z2,z231,z4,z5,z6,z284]),(0,[z0,z2,z77,z32,z17,z6]),(0,[z151,z2,z4,z5,z37,z6]),(0,[z2,z3,z32,z5,z123,z34])],[(0,[z8,z2,z653,z3,z4,z5]),(0,[z0,z2,z3,z4,z1550,z6]),(0,[z2,z3,z5,z22,z6,z111]),(0,[z237,z0,z2,z221,z5,z6])],[(0,[z8,z2,z3,z4,z5,z455]),(0,[z124,z2,z3,z4,z94,z6]),(0,[z8,z2,z19,z3,z32,z5]),(0,[z0,z2,z3,z4,z1551,z6]),(0,[z0,z2,z4,z17,z743,z6]),(0,[z0,z2,z533,z4,z17,z6])],[(0,[z46,z3,z4,z5,z6,z43]),(0,[z8,z2,z336,z4,z5,z6]),(0,[z0,z2,z15,z4,z11,z6]),(0,[z0,z2,z3,z32,z26,z6])],[],[],[(0,[z256,z3,z4,z5,z49,z6]),(0,[z0,z2,z19,z4,z5,z744])],[(0,[z0,z256,z3,z4,z20,z6]),(0,[z1367,z2,z3,z32,z5,z6]),(0,[z0,z2,z1315,z26,z4,z6])],[(0,[z0,z2,z3,z347,z5,z6]),(0,[z0,z2,z130,z3,z32,z5]),(0,[z0,z1552,z3,z4,z5,z6]),(0,[z104,z0,z396,z4,z5,z6]),(0,[z0,z904,z3,z4,z5,z6])],[(0,[z46,z47,z3,z26,z4,z6]),(0,[z0,z2,z163,z4,z190,z6])],[],[(0,[z0,z3,z56,z5,z6,z108])],[(0,[z23,z0,z163,z85,z5,z6])],[(1,[z2,z3,z4,z861,z6]),(0,[z3,z4,z45,z49,z78,z6]),(0,[z151,z3,z4,z5,z78,z6])],[(0,[z1553,z0,z3,z4,z5,z6])],[(0,[z0,z2,z3,z1554,z5,z6]),(0,[z222,z0,z21,z4,z5,z6])],[(0,[z2,z396,z4,z5,z49,z6]),(0,[z23,z0,z3,z181,z4,z62]),(0,[z0,z793,z4,z5,z78,z6]),(0,[z0,z2,z3,z1555,z5,z6]),(0,[z0,z2,z15,z26,z4,z41]),(0,[z0,z295,z3,z26,z4,z6]),(0,[z0,z2,z3,z32,z11,z6])],[(0,[z0,z371,z3,z26,z4,z6]),(0,[z0,z2,z3,z4,z1556,z6]),(0,[z0,z2,z3,z4,z1557,z6]),(0,[z718,z2,z15,z4,z5,z6])]]]

def SA : ℕ × List W → Bool := fun c => !inB2 16 512 bkA c

def SB : ℕ × List W → Bool := fun c => !inB2 32 1024 bkB c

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 452) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 452).take 458) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 910).take 448) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1358).take 456) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb4 : chunkB SB 1 ((bkA.flatten.flatten.drop 1814).take 108) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1922)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [452, 458, 448, 456, 108] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_cons pb4 (windowsG_nil pbend)))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 159).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 159).take 163).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 322).take 150).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 472).take 163).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 635).take 147).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc5 : chunkOK 5 ((bkB.flatten.drop 782).take 152).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc6 : chunkOK 5 ((bkB.flatten.drop 934).take 90).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 1024)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [159, 163, 150, 163, 147, 152, 90] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_cons pc5 (windowsF_cons pc6 (windowsF_nil pcend)))))))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 16) (nb1 := 512) (g2 := 32) (nb2 := 1024) (by norm_num) gf windowsC windowsB windowsA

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

end PEqualNP.Outside.L_meta_91420

theorem PEqualNP.Outside.L_meta_91420 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (2863179912 * 2 ^ 32 + 2827520128) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (2863179912 * 2 ^ 32 + 2827520128) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_91420.solve