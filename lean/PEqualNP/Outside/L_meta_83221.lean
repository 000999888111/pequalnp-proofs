import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83221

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
  Nat.testBit (2827520128 * 2 ^ 32 + 2290122880) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x6888200f575daedb#64 ++ 0xffffffffffffffff#64 : BitVec 128),
   (0xa4441020abaed76d#64 ++ 0xeffbffe0ffffffff#64 : BitVec 128),
   (0xc2228ab730c361b6#64 ++ 0xf5bcdfff30c3e1ff#64 : BitVec 128),
   (0x01e1867bc0f47a38#64 ++ 0x18ce6dbfc0fc7e38#64 : BitVec 128),
   (0x001f81fdfd007dc0#64 ++ 0x1eef76ffff007fc0#64 : BitVec 128),
   (0x00007ffefefb8000#64 ++ 0x1f0f873fffff8000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [8, 14]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x001f81fdfd007dc0 0x1eef76ffff007fc0

def z1 : W := mkw 0x01e1867bc0f47a38 0x18ce6dbfc0fc7e38

def z2 : W := mkw 0x6888000101042edb 0xe0f078c000007fff

def z3 : W := mkw 0x6888200f575daedb 0xffffffffffffffff

def z4 : W := mkw 0xa4441020abaed76d 0xeffbffe0ffffffff

def z5 : W := mkw 0xc202088730432196 0xf5bcdfff30c3e1ff

def z6 : W := mkw 0x00007ffefefb8000 0x1f0f873fffff8000

def z7 : W := mkw 0x81e1867bc0f47b3c 0xf8fe7dffc0fc7fff

def z8 : W := mkw 0xc2228ab730c361b6 0xf5bcdfff30c3e1ff

def z9 : W := mkw 0x01fe07863df407f8 0x06211b403ffc01f8

def z10 : W := mkw 0x01ff87fffdf47ff8 0x1eef7ffffffc7ff8

def z11 : W := mkw 0xc200080710432096 0xf5bcdfff30c3e1ff

def z12 : W := mkw 0x4888200f54512892 0x1004001f00000000

def z13 : W := mkw 0x68802002035d865b 0xeffbffe0ffffffff

def z14 : W := mkw 0x0080000b40542a18 0x18ce6dbfc0fc7e38

def z15 : W := mkw 0xc222fffefefbc1a6 0xff3f977fffff81c7

def z16 : W := mkw 0x0080067bc0f42a18 0x18ce6dbfc0fc7e38

def z17 : W := mkw 0x40000ab730c32092 0xf5bcdfff30c3e1ff

def z18 : W := mkw 0x0008000d55002cc0 0x1eef76ffff007fc0

def z19 : W := mkw 0x00418079c0a47a28 0x18ce6dbfc0fc7e38

def z20 : W := mkw 0x20000000030c8649 0xeffbffe0ffffffff

def z21 : W := mkw 0xc2228ab4308341a6 0xe5309240300381c7

def z22 : W := mkw 0x0008000d55002cc0 0xffffffffffc3ffff

def z23 : W := mkw 0x001d014ddd003cc0 0x1eef76ffff007fc0

def z24 : W := mkw 0x20000000030c8649 0x0a432000cf3c1e00

def z25 : W := mkw 0x4000000710412092 0xf5bcdfff30c3e1ff

def z26 : W := mkw 0x00000ab630c30000 0x150c873f30c38000

def z27 : W := mkw 0x2888000001040e49 0x0040200000001e00

def z28 : W := mkw 0x68c8202fd7fdfefb 0xffffffffffffffff

def z29 : W := mkw 0x0000200e56598000 0x1f0f873fffff8000

def z30 : W := mkw 0x00018079c0007800 0x18ce64bfc0007e00

def z31 : W := mkw 0x0088000f55542ed8 0x1eef7ffffffc7ff8

def z32 : W := mkw 0x201781f0ab0cd749 0xeffbffe0ffffffff

def z33 : W := mkw 0x00040020a9005540 0x0eeb76e0ff007fc0

def z34 : W := mkw 0x2008000d570caec9 0xffffffffffffffff

def z35 : W := mkw 0xa45f91fdffaeffed 0xffffffffffffffff

def z36 : W := mkw 0x8080002b60d66b3c 0xfdfefffff0ffffff

def z37 : W := mkw 0x801f81fdfd827de4 0xffffffffffc3ffff

def z38 : W := mkw 0x681e21843f0985c3 0xe73192403f0381c7

def z39 : W := mkw 0xc23f8bfffdc37df6 0xffffffffffc3ffff

def z40 : W := mkw 0xa5659670abaed76d 0xeffbffe0ffffffff

def z41 : W := mkw 0xc3638ef7b0e371b6 0xf5bcdfff30c3e1ff

def z42 : W := mkw 0x01e1865bc0743a18 0x1846201fc03c1e00

def z43 : W := mkw 0x8000002020824124 0xe5b8dfe030c3e1ff

def z44 : W := mkw 0xe6669ab7bbeff7ff 0xffffffffffffffff

def z45 : W := mkw 0x0161867bc0f07820 0x18ce65bfc0fc7e00

def z46 : W := mkw 0x000401fcfd005540 0x1eef76ffff007fc0

def z47 : W := mkw 0x80000ab630c34124 0xf5bcdfff30c3e1ff

def z48 : W := mkw 0x00001026baeb8000 0x1f0f873fffff8000

def z49 : W := mkw 0xa5e5967bebfeff7d 0xffffffffffffffff

def z50 : W := mkw 0x0020823300c06030 0x108c4dbf00c06038

def z51 : W := mkw 0x6808200d5709acc3 0xfffff6ffff03ffc7

def z52 : W := mkw 0xeaaaaabf77dfefff 0xffffffffffffffff

def z53 : W := mkw 0x68082004170984c3 0xe73192403f0381c7

def z54 : W := mkw 0xeccc302fffffffff 0xffffffffffffffff

def z55 : W := mkw 0x000001fcfc000000 0x1e0f063fff000000

def z56 : W := mkw 0x0001867bc0f07800 0x18ce65bfc0fc7e00

def z57 : W := mkw 0x0060823380e47238 0x18ce6dbfc0fc7e38

def z58 : W := mkw 0xea0a79843f0b85c7 0xe73192403f0381c7

def z59 : W := mkw 0x245d1148cf2c9e49 0x0a432000cf3c1e00

def z60 : W := mkw 0xc222f549ce38e1b6 0xeab358c0cf3c61ff

def z61 : W := mkw 0x000007fefcf00000 0x1e0f073ffffc0000

def z62 : W := mkw 0x28882008471c8e49 0x0a432000cf3c1e00

def z63 : W := mkw 0x00157ffefefb9000 0x1f0f873fffff8000

def z64 : W := mkw 0x86669ab0a8a25124 0x0000000000000000

def z65 : W := mkw 0x00007e0202fb8000 0x0100810000ff8000

def z66 : W := mkw 0x001f800101007dc0 0x00e070c000007fc0

def z67 : W := mkw 0x845791f0a8a25124 0x0000000000000000

def z68 : W := mkw 0x20001020abae8649 0xeffbffe0ffffffff

def z69 : W := mkw 0x680879843f0b84c3 0xe73192403f0381c7

def z70 : W := mkw 0x0017fffefefbd100 0x1f0f873fffff8000

def z71 : W := mkw 0x01e1867be0f47b38 0x1cee7ffff0fc7ff8

def z72 : W := mkw 0x001e018d7d002dc0 0x1eef76ffff007fc0

def z73 : W := mkw 0x0161fffefefbd020 0x1f0f873fffff8000

def z74 : W := mkw 0x4808200d55012cc2 0x1eef76ffff007fc0

def z75 : W := mkw 0x00007ffefcf30000 0x1004001f00000000

def z76 : W := mkw 0x01c1067bc0f43a18 0x18ce6dbfc0fc7e38

def z77 : W := mkw 0x4000200f5659a092 0xffbfdfffffffe1ff

def z78 : W := mkw 0x00007ff8eeba8000 0x0a030000cf3c0000

def z79 : W := mkw 0xc2228001000061b6 0xe0b058c0000061ff

def z80 : W := mkw 0x489ba1df54512892 0x1004001f00000000

def z81 : W := mkw 0x0080000b40542a18 0x1846201fc03c1e00

def z82 : W := mkw 0x841f91fdfd027dc4 0x1eef76ffff007fc0

def z83 : W := mkw 0x83e38efbe0f67b3c 0x18ce6dbfc0fc7e38

def z84 : W := mkw 0x25c51448cb3c9e49 0x0a432000cf3c1e00

def z85 : W := mkw 0x244410008b2c9649 0x0a432000cf3c1e00

def z86 : W := mkw 0xc2228ab730c361b6 0x1004001f00000000

def z87 : W := mkw 0x823f8bfdfd827de4 0x1eef76ffff007fc0

def z88 : W := mkw 0x0080060b40f42a18 0x18ce6dbfc0fc7e38

def z89 : W := mkw 0x68802002025d821b 0xe110890000ff803f

def z90 : W := mkw 0xeccc000101047fff 0xe0f078c000007fff

def z91 : W := mkw 0x42228a9710412092 0xf5bcdfff30c3e1ff

def z92 : W := mkw 0x84441020a8a25124 0x0000000000000000

def z93 : W := mkw 0x87e79efbe8f67b3c 0x18ce6dbfc0fc7e38

def z94 : W := mkw 0x69e9a67fd7fdfefb 0xffffffffffffffff

def z95 : W := mkw 0x01c10448c0341a08 0x08422000c03c1e00

def z96 : W := mkw 0xa44c102dffaeffed 0xffffffffffffffff

def z97 : W := mkw 0x0161867080a05020 0x0000000000000000

def z98 : W := mkw 0x00001ab6baeb8000 0x1f0f873fffff8000

def z99 : W := mkw 0x0021867bc0f07830 0x18ce6dbfc0fc7e38

def z100 : W := mkw 0x000079843e0b8000 0x070182003f038000

def z101 : W := mkw 0x0040067ac0f45228 0x18ce6dbfc0fc7e38

def z102 : W := mkw 0x24447548cf3c9649 0x0a432000cf3c1e00

def z103 : W := mkw 0x689fa1ffff5dffdb 0xffffffffffffffff

def z104 : W := mkw 0xec0c30043f0b85c7 0xe73192403f0381c7

def z105 : W := mkw 0x680830043f0b84c3 0xe73192403f0381c7

def z106 : W := mkw 0xa45f800101047fed 0xe0f078c000007fff

def z107 : W := mkw 0xa40410002b0a8545 0xe73192403f0381c7

def z108 : W := mkw 0xa5a5965b6b5aad55 0xf735925f3f0381c7

def z109 : W := mkw 0xe60618843b0b85c7 0xe73192403f0381c7

def z110 : W := mkw 0x01f7dffbe8f67b38 0x18ce6dbfc0fc7e38

def z111 : W := mkw 0x001fdffdfda27dc0 0x1eef76ffff007fc0

def z112 : W := mkw 0x68880007134daedb 0xffffffffffffffff

def z113 : W := mkw 0x6888000301452edb 0xe1f0f9c000c3ffff

def z114 : W := mkw 0x0009807dd5007cc0 0x1eef76ffff007fc0

def z115 : W := mkw 0x2040002083acd669 0xeffbffe0ffffffff

def z116 : W := mkw 0x001d8179cd007c40 0x1acf64bfcf007e00

def z117 : W := mkw 0xc3e38efff0f77bbe 0xfdfefffff0ffffff

def z118 : W := mkw 0x001ffe0303fbfdc0 0x01e0f1c000ffffc0

def z119 : W := mkw 0x28882448c73c8e49 0x0a432000cf3c1e00

def z120 : W := mkw 0x001f81b53d007dc0 0x16ed76ff3f007fc0

def z121 : W := mkw 0x0080000b40502810 0x1004001f00000000

def z122 : W := mkw 0x01a1865b40542a18 0x18ce6dbfc0fc7e38

def z123 : W := mkw 0x40000a0710c32092 0xf5bcdfff30c3e1ff

def z124 : W := mkw 0xa44690b0abaed76d 0xeffbffe0ffffffff

def z125 : W := mkw 0x000401fcfd001440 0x1e4f263fff001e00

def z126 : W := mkw 0x00017ffefefb9800 0x1f4fa73fffff9e00

def z127 : W := mkw 0xa4c0100202fe823d 0xe110890000ff803f

def z128 : W := mkw 0x82228ab630c34124 0xf5bcdfff30c3e1ff

def z129 : W := mkw 0x0008803d55006cc0 0x1eef76ffff007fc0

def z130 : W := mkw 0x82228ab020824124 0x0000000000000000

def z131 : W := mkw 0x00005ff0a8a20000 0x0000000000000000

def z132 : W := mkw 0x001f800d55007dc0 0x1eef76ffff007fc0

def z133 : W := mkw 0x00c0002bc0f47a38 0x18ce6dbfc0fc7e38

def z134 : W := mkw 0x00a0823b40d46a38 0x18ce6dbfc0fc7e38

def z135 : W := mkw 0x000010b4baaa8000 0x1f0f873fffff8000

def z136 : W := mkw 0xa6779bf0abaed76d 0xeffbffe0ffffffff

def z137 : W := mkw 0x0000754ede798000 0x1f0f873fffff8000

def z138 : W := mkw 0xecdf800101047fff 0xe0f078c000007fff

def z139 : W := mkw 0x001781f0a8005100 0x0000000000000000

def z140 : W := mkw 0x001781f0a9005540 0x0eeb76e0ff007fc0

def z141 : W := mkw 0x689ba1df575daedb 0xffffffffffffffff

def z142 : W := mkw 0xe2228001010467ff 0xe0f078c000007fff

def z143 : W := mkw 0x000c002dfd007dc0 0x1eef76ffff007fc0

def z144 : W := mkw 0x289d7548cf3c9e49 0x0a432000cf3c1e00

def z145 : W := mkw 0x28882008471c8e49 0xeffbffe0ffffffff

def z146 : W := mkw 0x001e79843f0b85c0 0x072192403f0381c0

def z147 : W := mkw 0x001f81fdfc007980 0x1004001f00000000

def z148 : W := mkw 0x00007ff2aafb8000 0x0100810000ff8000

def z149 : W := mkw 0x00006e0e56598000 0x1f0f873fffff8000

def z150 : W := mkw 0xa6669ab0abaed76d 0xeffbffe0ffffffff

def z151 : W := mkw 0x0000000a42588000 0x1f0f873fffff8000

def z152 : W := mkw 0x2080000b435cae59 0xffffffffffffffff

def z153 : W := mkw 0x4202088710412092 0xf5bcdfff30c3e1ff

def z154 : W := mkw 0x85659670a8a25124 0x0000000000000000

def z155 : W := mkw 0x00002abe76db8000 0x1f0f873fffff8000

def z156 : W := mkw 0xa0000020238ec76d 0xeffbffe0ffffffff

def z157 : W := mkw 0x01e1867bc0f07830 0x1004001f00000000

def z158 : W := mkw 0x84447ffefefbd124 0x1f0f873fffff8000

def z159 : W := mkw 0x20040020ab0cd749 0xeffbffe0ffffffff

def z160 : W := mkw 0xa44400000104576d 0xe0f078c000007fff

def z161 : W := mkw 0xa4446fde5555576d 0xf0f478df00007fff

def z162 : W := mkw 0x0000000940002800 0x18ce64bfc0007e00

def z163 : W := mkw 0x0000267ed6f98000 0x1f0f873fffff8000

def z164 : W := mkw 0x29c92448c73c9e49 0x0a432000cf3c1e00

def z165 : W := mkw 0x01a1865b40502810 0x1004001f00000000

def z166 : W := mkw 0x4888200f54552a9a 0x18ce6dbfc0fc7e38

def z167 : W := mkw 0x0000777acef88000 0x1a0f053fcffc0000

def z168 : W := mkw 0xeccc200f575dffff 0xffffffffffffffff

def z169 : W := mkw 0x001f81fddd007cc0 0x1acf64bfcf007e00

def z170 : W := mkw 0x0040002080a45228 0x08ca6da0c0fc7e38

def z171 : W := mkw 0xa4459079ebaeff6d 0xffffffffffffffff

def z172 : W := mkw 0x69e9800101047efb 0xe0f078c000007fff

def z173 : W := mkw 0x0080002bc0547a18 0x18ce6dbfc0fc7e38

def z174 : W := mkw 0x800280b5308261a4 0xf5bcdfff30c3e1ff

def z175 : W := mkw 0x0161867380e47238 0x18ce6dbfc0fc7e38

def z176 : W := mkw 0x00001020aaaa8000 0x0f0b8720ffff8000

def z177 : W := mkw 0xa4447ffeffffd76d 0xffffffffffffffff

def z178 : W := mkw 0x68802007135da6db 0xffffffffffffffff

def z179 : W := mkw 0x6aaaaa9f575daedb 0xffffffffffffffff

def z180 : W := mkw 0xc4441027b8e371b6 0xf5bcdfff30c3e1ff

def z181 : W := mkw 0xa44410008b2cd76d 0xeffbffe0ffffffff

def z182 : W := mkw 0x680a2084370985c3 0xe73192403f0381c7

def z183 : W := mkw 0x68802007125da29b 0xf5bcdfff30ffe1ff

def z184 : W := mkw 0x001d0149cd003c40 0x1acf64bfcf007e00

def z185 : W := mkw 0x001781fdfc007900 0x1ecf66bfff007e00

def z186 : W := mkw 0x000280b530006180 0xf5bcdfff30c3e1ff

def z187 : W := mkw 0x845f91fdfda27de4 0x1eef76ffff007fc0

def z188 : W := mkw 0xe6601a0202ef823f 0xe110890000ff803f

def z189 : W := mkw 0x4020823710c160b2 0xf5bcdfff30c3e1ff

def z190 : W := mkw 0x49a9a65f54512892 0x1004001f00000000

def z191 : W := mkw 0x200079843f0b8441 0xe73192403f0381c7

def z192 : W := mkw 0xe6669021abaef7ff 0xeffbffe0ffffffff

def z193 : W := mkw 0x80001020aaaac124 0xefbbdfe0ffffe1ff

def z194 : W := mkw 0x680c20043f0985c3 0xe73192403f0381c7

def z195 : W := mkw 0x2000000003088441 0xe73192403f0381c7

def z196 : W := mkw 0xe2020884330b85c7 0xe73192403f0381c7

def z197 : W := mkw 0xa44c000101047fed 0xe0f078c000007fff

def z198 : W := mkw 0x21e1867bc3fcfe79 0xffffffffffffffff

def z199 : W := mkw 0xaccc3028efbedf6d 0x0a432000cf3c1e00

def z200 : W := mkw 0x4002008730412192 0xf5bcdfff30c3e1ff

def z201 : W := mkw 0x49e1a67bc0f57a3a 0x18ce6dbfc0fc7e38

def z202 : W := mkw 0x001781f5b8007180 0x14ac56ff300061c0

def z203 : W := mkw 0x001781f9e8007900 0x18ce64bfc0007e00

def z204 : W := mkw 0x6800200002098003 0xe110800000038007

def z205 : W := mkw 0x000a80bd75006dc0 0x1eef76ffff007fc0

def z206 : W := mkw 0x01e0060b40f42a38 0x18ce6dbfc0fc7e38

def z207 : W := mkw 0xc2200a0710c320b6 0xf5bcdfff30c3e1ff

def z208 : W := mkw 0x4002809710412092 0xf5bcdfff30c3e1ff

def z209 : W := mkw 0x00058079e9007d40 0x1eef76ffff007fc0

def z210 : W := mkw 0x8020823320c26134 0xf5bcdfff30c3e1ff

def z211 : W := mkw 0xe6668001010477ff 0xe0f078c000007fff

def z212 : W := mkw 0x00006fde56598000 0x1a07001fcf3c0000

def z213 : W := mkw 0x66669a979b6db6db 0x1a47201fcf3c1e00

def z214 : W := mkw 0x6888200f55552edb 0xf0f478df00007fff

def z215 : W := mkw 0x68807e0202ff821b 0xe110890000ff803f

def z216 : W := mkw 0x01e1dffbe8f67a38 0x18ce6dbfc0fc7e38

def z217 : W := mkw 0x289d2148cf1c9e49 0x0a432000cf3c1e00

def z218 : W := mkw 0x00006fde54510000 0x1004001f00000000

def z219 : W := mkw 0x00007ffaeefa8000 0x1a0f053fcffc0000

def z220 : W := mkw 0x001e000d55002dc0 0x1eef76ffff007fc0

def z221 : W := mkw 0x2000200e575d8649 0xffffffffffffffff

def z222 : W := mkw 0x24440000030c9649 0xeffbffe0ffffffff

def z223 : W := mkw 0x689d000101043edb 0xe0f078c000007fff

def z224 : W := mkw 0x4008200f5759acd2 0xffffffffffffffff

def z225 : W := mkw 0x6969a67497a9d4e3 0xe73192403f0381c7

def z226 : W := mkw 0xeccc1021abaeffff 0xeffbffe0ffffffff

def z227 : W := mkw 0x00007e0e56fb8000 0x1f0f873fffff8000

def z228 : W := mkw 0x2888200d571caec9 0x1eef76ffff3c7fc0

def z229 : W := mkw 0xa4649233abeef77d 0xffffffffffffffff

def z230 : W := mkw 0xe2200a0202cf823f 0xe110890000ff803f

def z231 : W := mkw 0x001b81dd54002880 0x1004001f00000000

def z232 : W := mkw 0xa440100002ae822d 0xe110890000ff803f

def z233 : W := mkw 0x00007548ce388000 0x0a030000cf3c0000

def z234 : W := mkw 0x40007ffffefba092 0xffbfdfffffffe1ff

def z235 : W := mkw 0x245d7548cf3c9e49 0x0a432000cf3c1e00

def z236 : W := mkw 0xa41e11843f0a85c5 0xe73192403f0381c7

def z237 : W := mkw 0x0000200846188000 0x0a030000cf3c0000

def z238 : W := mkw 0x69c9244fd77dbedb 0xffffffffffffffff

def z239 : W := mkw 0x000d807dfd007dc0 0x1eef76ffff007fc0

def z240 : W := mkw 0x001f81fdfda07dc0 0x1eef77fffffc7fc0

def z241 : W := mkw 0x01c18479c0347a08 0x18ce64bfc03c7e00

def z242 : W := mkw 0x6888200c571d8ecb 0x0a432000cf3c1e00

def z243 : W := mkw 0x85e5967be8f67b3c 0x18ce6dbfc0fc7e38

def z244 : W := mkw 0xa45791f0abaed76d 0xeffbffe0ffffffff

def z245 : W := mkw 0x0000000000040208 0x08ca6da0c0fc7e38

def z246 : W := mkw 0x20401020abaed669 0xeffbffe0ffffffff

def z247 : W := mkw 0x84445ff0a8a25124 0x0000000000000000

def z248 : W := mkw 0x01e5800101047f78 0x00e078c000007ff8

def z249 : W := mkw 0x01e1865bc0743a18 0x18ce6dbfc0fc7e38

def z250 : W := mkw 0x6aaaa00f575daedb 0xffffffffffffffff

def z251 : W := mkw 0x001e01843d0005c0 0x062112403f0001c0

def z252 : W := mkw 0x01e0060200f40238 0x0000090000fc0038

def z253 : W := mkw 0xa40411843f0a8545 0xe73192403f0381c7

def z254 : W := mkw 0xc2238ab730c379b6 0xf5fcffff30c3ffff

def z255 : W := mkw 0x01e1800100047a38 0x00c0688000007e38

def z256 : W := mkw 0x400280b730416192 0xf5bcdfff30c3e1ff

def z257 : W := mkw 0x0009004dd5003cc0 0x1eef76ffff007fc0

def z258 : W := mkw 0x688aa0bf775defdb 0xffffffffffffffff

def z259 : W := mkw 0xeaaa800101046fff 0xe0f078c000007fff

def z260 : W := mkw 0xc202088430030186 0xe5309240300381c7

def z261 : W := mkw 0xc21f89fdfd037dc6 0xfffff6ffff03ffc7

def z262 : W := mkw 0x001781f5b90075c0 0x1eef76ffff007fc0

def z263 : W := mkw 0x8666fffefefbd124 0x1f0f873fffff8000

def z264 : W := mkw 0x29e0260202fc8239 0x0000090000fc0038

def z265 : W := mkw 0x00000005110024c0 0x1eef76ffff007fc0

def z266 : W := mkw 0x60000007134da6db 0xffffffffffffffff

def z267 : W := mkw 0xa40479843f0b8545 0xe73192403f0381c7

def z268 : W := mkw 0x000021fefe598000 0x1f0f873fffff8000

def z269 : W := mkw 0x000001fefc500000 0x1e0f073ffffc0000

def z270 : W := mkw 0x0000167aeafa8000 0x1f0f873fffff8000

def z271 : W := mkw 0xa5e5800101047f7d 0xe0f078c000007fff

def z272 : W := mkw 0x201f81fdff0cffc9 0xffffffffffffffff

def z273 : W := mkw 0x0000302efefb8000 0x1f0f873fffff8000

def z274 : W := mkw 0x0000000b40502800 0x18ce65bfc0fc7e00

def z275 : W := mkw 0x2cc83008473c8e49 0x0a432000cf3c1e00

def z276 : W := mkw 0x0080000840140a08 0x08422000c03c1e00

def z277 : W := mkw 0x8222dff0a8a24124 0x0000000000000000

def z278 : W := mkw 0x001d01fcfd001c40 0x1e4f263fff001e00

def z279 : W := mkw 0x6ccc300fdf7dbedb 0xffffffffffffffff

def z280 : W := mkw 0xa5659020abaed76d 0xeffbffe0ffffffff

def z281 : W := mkw 0x84441020a8a6532c 0x08ca6da0c0fc7e38

def z282 : W := mkw 0xc2200007104120b6 0xf5bcdfff30c3e1ff

def z283 : W := mkw 0x00400029c0a47a28 0x18ce6dbfc0fc7e38

def z284 : W := mkw 0x0081807bc0547a18 0x18ce6dbfc0fc7e38

def z285 : W := mkw 0xc000002730c361b6 0xf5bcdfff30c3e1ff

def z286 : W := mkw 0x48886fdf54512892 0x1004001f00000000

def z287 : W := mkw 0xa4445ff0abaed76d 0xeffbffe0ffffffff

def z288 : W := mkw 0x29c82408473c8e49 0x0a432000cf3c1e00

def z289 : W := mkw 0x4000002730416192 0xf5bcdfff30c3e1ff

def z290 : W := mkw 0xc3e18e7be0f77b3e 0xfdfefffff0ffffff

def z291 : W := mkw 0x4080000f50552a9a 0xfdfefffff0ffffff

def z292 : W := mkw 0x8222fffefefbc124 0x1f0f873fffff8000

def z293 : W := mkw 0x0161dff0a8a25020 0x0000000000000000

def z294 : W := mkw 0xa440300202ff822d 0xe110890000ff803f

def z295 : W := mkw 0x0008014ddd002cc0 0x1eef76ffff007fc0

def z296 : W := mkw 0x4000803710416092 0xf5bcdfff30c3e1ff

def z297 : W := mkw 0x6888200f565daa9b 0xf114891f00ff803f

def z298 : W := mkw 0x001f81f8ed005d40 0x0a432000cf001e00

def z299 : W := mkw 0xe4440001010477ff 0xe0f078c000007fff

def z300 : W := mkw 0x001d014cdd001c40 0x1e4f263fff001e00

def z301 : W := mkw 0xc2228007104161b6 0xf5bcdfff30c3e1ff

def z302 : W := mkw 0xc222fffffefbe1b6 0xffbfdfffffffe1ff

def z303 : W := mkw 0x01e1800b40547a38 0x18ce6dbfc0fc7e38

def z304 : W := mkw 0xc222dff7b8e361b6 0xf5bcdfff30c3e1ff

def z305 : W := mkw 0x680820071749a4d3 0xf7bddfff3fc3e1ff

def z306 : W := mkw 0xeaa02a0202df823f 0xe110890000ff803f

def z307 : W := mkw 0xc23f81fdfd007df6 0xfeff7effff007fff

def z308 : W := mkw 0x4008000f55412cd2 0xffffffffffc3ffff

def z309 : W := mkw 0x0000000300402010 0xf5bcdfff30c3e1ff

def z310 : W := mkw 0x401f81fdfd007dd2 0xfeff7effff007fff

def z311 : W := mkw 0x01e0067ac0f45238 0x18ce6dbfc0fc7e38

def z312 : W := mkw 0x8457fffefefbd124 0x1f0f873fffff8000

def z313 : W := mkw 0xc2020ab630c341a6 0xf5bcdfff30c3e1ff

def z314 : W := mkw 0x01ff87f1a9a47ff8 0x00e078c000007ff8

def z315 : W := mkw 0x68887fffffffaedb 0xffffffffffffffff

def z316 : W := mkw 0xc20288b730436196 0xf5bcdfff30c3e1ff

def z317 : W := mkw 0xc2207ffefefb8036 0xff1f8f3fffff803f

def z318 : W := mkw 0xa45f9021abaeffed 0xeffbffe0ffffffff

def z319 : W := mkw 0xc2228ab7b0c371b6 0xfdfefffff0c3ffff

def z320 : W := mkw 0x49bba7df54512892 0x1004001f00000000

def z321 : W := mkw 0x01ff800101047ff8 0x00e078c000007ff8

def z322 : W := mkw 0x83638ef0a0a25124 0x0000000000000000

def z323 : W := mkw 0x0002fffefefbc100 0x1f0f873fffff8000

def z324 : W := mkw 0x0000367efefb8000 0x1f0f873fffff8000

def z325 : W := mkw 0xe8082004370b85c7 0xe73192403f0381c7

def z326 : W := mkw 0xc23b8ab730c369b6 0xf5bcdfff30c3e1ff

def z327 : W := mkw 0x01e1f9853e0ffa38 0x07c1ea803f03fe38

def z328 : W := mkw 0x240479843f0b8441 0x070182003f038000

def z329 : W := mkw 0x0000777aeefa8000 0x1f0f873fffff8000

def z330 : W := mkw 0xa4c4102bebfeff7d 0xffffffffffffffff

def z331 : W := mkw 0xc2227ffefefb81b6 0xff3f9f7fffff81ff

def z332 : W := mkw 0x68802002025d821b 0x00000000003c0000

def z333 : W := mkw 0x00007ffcfeba8000 0x1e0f063fff3c0000

def z334 : W := mkw 0xa440102022aec32d 0xe5b8dfe030ffe1ff

def z335 : W := mkw 0x2000000001040649 0xe0f078c000007fff

def z336 : W := mkw 0xc2a2800b40546bbe 0xf8fe7dffc0fc7fff

def z337 : W := mkw 0x43bb8fdf54512892 0x1004001f00000000

def z338 : W := mkw 0xc6779bf7b8e371b6 0xf5bcdfff30c3e1ff

def z339 : W := mkw 0xa440100003ae866d 0xeffbffe0ffffffff

def z340 : W := mkw 0x2000200417098441 0xe73192403f0381c7

def z341 : W := mkw 0x001f81fdfd003cc0 0x1e4f263fff001e00

def z342 : W := mkw 0xa6641a20abaed76d 0xeffbffe0ffffffff

def z343 : W := mkw 0x0000000300402010 0x108c4dbf00c06038

def z344 : W := mkw 0xc6669ab7b8e371b6 0xf5bcdfff30c3e1ff

def z345 : W := mkw 0x01618679c0a47a28 0x18ce6dbfc0fc7e38

def z346 : W := mkw 0x6880200b425daa1b 0xf9deedbfc0fffe3f

def z347 : W := mkw 0xa5e59672aafed33d 0xe110890000ff803f

def z348 : W := mkw 0xe6669ab2aaefd33f 0xe110890000ff803f

def z349 : W := mkw 0x001f81dddd003cc0 0x1a47201fcf001e00

def z350 : W := mkw 0x81e1867be0f67b3c 0xfdfefffff0ffffff

def z351 : W := mkw 0xa0000000030cc76d 0xeffbffe0ffffffff

def z352 : W := mkw 0xea282a0617cb84f7 0xe7319b403fc381ff

def z353 : W := mkw 0x4000000100002092 0xe0b058c0000061ff

def z354 : W := mkw 0xc3e38efbe0f77b3e 0xf9deedbfc0fffe3f

def z355 : W := mkw 0x42228a9710412092 0x1004001f00000000

def z356 : W := mkw 0xa4440000030cd76d 0xeffbffe0ffffffff

def z357 : W := mkw 0x0000798e7e5b8000 0x1f0f873fffff8000

def z358 : W := mkw 0x20007ffeffff8649 0xffffffffffffffff

def z359 : W := mkw 0x00002bfefedb8000 0x1f0f873fffff8000

def z360 : W := mkw 0xa440102023aec76d 0xeffbffe0ffffffff

def z361 : W := mkw 0x4080000b40552a1a 0xf9deedbfc0fffe3f

def z362 : W := mkw 0x00007fdede798000 0x1a07001fcf3c0000

def z363 : W := mkw 0x0000756efefb8000 0x1f0f873fffff8000

def z364 : W := mkw 0x00167ffefefb8100 0x1f0f873fffff8000

def z365 : W := mkw 0x8222aabe76dbc124 0x1f0f873fffff8000

def z366 : W := mkw 0xe4441027bbeff7ff 0xffffffffffffffff

def z367 : W := mkw 0x0161867ac0f45228 0x18ce6dbfc0fc7e38

def z368 : W := mkw 0x4888000d55002cd2 0x1eef76ffff007fc0

def z369 : W := mkw 0xc2a28abf70d76bbe 0xfdfefffff0ffffff

def z370 : W := mkw 0x0000202ed6f98000 0x1f0f873fffff8000

def z371 : W := mkw 0x000c000ddd003cc0 0x1eef76ffff007fc0

def z372 : W := mkw 0xc3e3867bc0f47bbe 0xf8fe7dffc0fc7fff

def z373 : W := mkw 0x69e1a67282fdd23b 0xe110890000ff803f

def z374 : W := mkw 0x49a9efdf54512892 0x1004001f00000000

def z375 : W := mkw 0x2ccc3008cf3c9e49 0x0a432000cf3c1e00

def z376 : W := mkw 0x01a1867b40d46a38 0x18ce6dbfc0fc7e38

def z377 : W := mkw 0x68082004170d86cb 0xeffbffe0ffffffff

def z378 : W := mkw 0x001f81fdfd007dc0 0x1a47201fcf001e00

def z379 : W := mkw 0x48807ffefefb8012 0x1f0f873fffff8000

def z380 : W := mkw 0xa2228ab0238ec76d 0xeffbffe0ffffffff

def z381 : W := mkw 0x00005ff6baeb8000 0x1f0f873fffff8000

def z382 : W := mkw 0x6889a07fd75dfedb 0xffffffffffffffff

def z383 : W := mkw 0x4888200f55512cd2 0x1eef76ffff007fc0

def z384 : W := mkw 0x0161867ac0f05020 0x180e053fc0fc0000

def z385 : W := mkw 0x68080000010004c3 0xe0301040000001c7

def z386 : W := mkw 0xecc0300202ff823f 0xe110890000ff803f

def z387 : W := mkw 0x2808200417098441 0x070182003f038000

def z388 : W := mkw 0x489a218f54512892 0x1004001f00000000

def z389 : W := mkw 0x80000025308261a4 0xf5bcdfff30c3e1ff

def z390 : W := mkw 0x20000000020c8209 0xe110890000ff803f

def z391 : W := mkw 0xecc43022abffd77f 0xeffbffe0ffffffff

def z392 : W := mkw 0xa45b91dd56aeaaad 0xf114891f00ff803f

def z393 : W := mkw 0xebe02e0202ff823f 0xe110890000ff803f

def z394 : W := mkw 0x25e0160202fc8239 0x0000090000fc0038

def z395 : W := mkw 0xc2228ab220c34136 0xe110890000c3803f

def z396 : W := mkw 0x69a9800101042edb 0xe0f078c000007fff

def z397 : W := mkw 0xc20208a4308341a6 0xe5b8dfe030c3e1ff

def z398 : W := mkw 0x6888000511052edb 0xe5f0fac03003ffff

def z399 : W := mkw 0x20000005130ca6c9 0xffffffffffffffff

def z400 : W := mkw 0x00000ab632cb8000 0x1f0f873fffff8000

def z401 : W := mkw 0x244410008b2c9649 0xeffbffe0ffffffff

def z402 : W := mkw 0x0008000101002cc0 0x00e070c000007fc0

def z403 : W := mkw 0x00007fde7e5b8000 0x1f0f873fffff8000

def z404 : W := mkw 0x00c0067bc0f47a38 0x18ce6dbfc0fc7e38

def z405 : W := mkw 0x01e1d77bc8f47a38 0x18ce6dbfc0fc7e38

def z406 : W := mkw 0x84441ab0a8a25124 0x0000000000000000

def z407 : W := mkw 0x000075fcfeba8000 0x1f0f873fffff8000

def z408 : W := mkw 0xa5e0160202fe823d 0xe110890000ff803f

def z409 : W := mkw 0x28892048c71c9e49 0x0a432000cf3c1e00

def z410 : W := mkw 0x84c4102be8f67b3c 0x18ce6dbfc0fc7e38

def z411 : W := mkw 0x2dcd3448cf3c9e49 0x0a432000cf3c1e00

def z412 : W := mkw 0x800000b430824124 0xf5bcdfff30c3e1ff

def z413 : W := mkw 0x00005ffcfca20000 0x1e0f063fff000000

def z414 : W := mkw 0x688000000004021b 0xe01008000000003f

def z415 : W := mkw 0x00002a9e56598000 0x1f0f873fffff8000

def z416 : W := mkw 0xee0e38843f0b85c7 0xe73192403f0381c7

def z417 : W := mkw 0x000801fdfd002cc0 0x1eef76ffff007fc0

def z418 : W := mkw 0xa4441020aaaed32d 0xe110890000ff803f

def z419 : W := mkw 0x000075fcfe388000 0x1e0f063fff3c0000

def z420 : W := mkw 0xcaaa8ab730c369b6 0xf5bcdfff30c3e1ff

def z421 : W := mkw 0x01c1067ac0f41a08 0x184e253fc0fc1e00

def z422 : W := mkw 0x001f87fffdf07dc0 0x1eef77fffffc7fc0

def z423 : W := mkw 0x82228ab630c34124 0x150c873f30c38000

def z424 : W := mkw 0x01c1044bc0743a18 0x18ce6dbfc0fc7e38

def z425 : W := mkw 0xa5ff800101047ffd 0xe0f078c000007fff

def z426 : W := mkw 0x0008000845000c40 0x0a432000cf001e00

def z427 : W := mkw 0xc2228a9730432196 0xf5bcdfff30c3e1ff

def z428 : W := mkw 0xa4407e0202ff822d 0xe110890000ff803f

def z429 : W := mkw 0x001f81f4bd0055c0 0x062112403f0001c0

def z430 : W := mkw 0x01e1867280f45238 0x0000090000fc0038

def z431 : W := mkw 0x0000000610410000 0x150c873f30c38000

def z432 : W := mkw 0x40007ffefefb8012 0xff1f8f3fffff803f

def z433 : W := mkw 0x4000000710412092 0x1004001f00000000

def z434 : W := mkw 0xa4441020abaed76d 0x0a432000cf3c1e00

def z435 : W := mkw 0x001ffffffffbfdc0 0x1feff7ffffffffc0

def z436 : W := mkw 0x68882003035daedb 0xe1f0f9c000ffffff

def z437 : W := mkw 0x20000020238e8649 0xeffbffe0ffffffff

def z438 : W := mkw 0x4880200200510012 0x0000000000000000

def z439 : W := mkw 0x21e1800101047e79 0xe0f078c000007fff

def z440 : W := mkw 0x000280b530006180 0x14ac56ff300061c0

def z441 : W := mkw 0x80040020a9825564 0xeffbffe0ffc3ffff

def z442 : W := mkw 0x0000698e56598000 0x1f0f873fffff8000

def z443 : W := mkw 0xc2228ab7b8c361b6 0xffbfdfffffc3e1ff

def z444 : W := mkw 0x0000067ac0f00000 0x180e053fc0fc0000

def z445 : W := mkw 0xc3e3fffffefffbbe 0xffffffffffffffff

def z446 : W := mkw 0x4888698f54512892 0x1004001f00000000

def z447 : W := mkw 0x6888200c571d8ecb 0xef73b240ff3f9fc7

def z448 : W := mkw 0x0000000001000440 0x0eeb76e0ff007fc0

def z449 : W := mkw 0x001e01fdfd002dc0 0x1eef76ffff007fc0

def z450 : W := mkw 0x0000000002088000 0x0f0b8720ffff8000

def z451 : W := mkw 0x823fdffdfda27de4 0x1eef76ffff007fc0

def z452 : W := mkw 0x4000000200410012 0xe110890000c3803f

def z453 : W := mkw 0xeaa2aab732dfe3bf 0xf5bcdfff30ffe1ff

def z454 : W := mkw 0x000011fcfeaa8000 0x1f0f873fffff8000

def z455 : W := mkw 0x28c82008c73c9e49 0x0a432000cf3c1e00

def z456 : W := mkw 0xcaa2aab730d361b6 0xf5bcdfff30c3e1ff

def z457 : W := mkw 0x68086984170984c3 0xe73192403f0381c7

def z458 : W := mkw 0xa64618a0abaed76d 0xeffbffe0ffffffff

def z459 : W := mkw 0x69e0260202fd823b 0xe110890000ff803f

def z460 : W := mkw 0x28887548cf3c8e49 0x0a432000cf3c1e00

def z461 : W := mkw 0x0000067ac0f05000 0x18ce65bfc0fc7e00

def z462 : W := mkw 0xc2200a0200c30036 0xe110890000c3803f

def z463 : W := mkw 0x2cdd3148cf3c9e49 0x0a432000cf3c1e00

def z464 : W := mkw 0x00040029e9007d40 0x1eef76ffff007fc0

def z465 : W := mkw 0x001fd5fdfd207dc0 0x1eef76ffff007fc0

def z466 : W := mkw 0x01e1867ac0f45a28 0x184e253fc0fc1e00

def z467 : W := mkw 0x6aaa800101042edb 0xe0f078c000007fff

def z468 : W := mkw 0x688a800101046fdb 0xe0f078c000007fff

def z469 : W := mkw 0x49e9867bc0f47aba 0x18ce6dbfc0fc7e38

def z470 : W := mkw 0xc22280b7304161b6 0xf5bcdfff30c3e1ff

def z471 : W := mkw 0x0008002dd5007cc0 0x1eef76ffff007fc0

def z472 : W := mkw 0x68887e0f57ffaedb 0xffffffffffffffff

def z473 : W := mkw 0x29dd2548cf3c9e49 0x0a432000cf3c1e00

def z474 : W := mkw 0xa4441ab0abaed76d 0xeffbffe0ffffffff

def z475 : W := mkw 0x8565967aeafad124 0x1f0f873fffff8000

def z476 : W := mkw 0x241e11843f0885c1 0x062112403f0001c0

def z477 : W := mkw 0x0001fffffefbf800 0x1fcfe7bffffffe00

def z478 : W := mkw 0x0040002ac0f45228 0x18ce6dbfc0fc7e38

def z479 : W := mkw 0x68802003025da29b 0xe1b0d9c000ffe1ff

def z480 : W := mkw 0x000181fdfc007800 0x1ecf66bfff007e00

def z481 : W := mkw 0x4aaaaa9f54512892 0x1004001f00000000

def z482 : W := mkw 0xc20208a730c361b6 0xf5bcdfff30c3e1ff

def z483 : W := mkw 0x001d7548cf389c40 0x0a432000cf3c1e00

def z484 : W := mkw 0x017787f0a8a05120 0x0000000000000000

def z485 : W := mkw 0x00000ab020820000 0x0000000000000000

def z486 : W := mkw 0x68a8a23f57ddeefb 0xffffffffffffffff

def z487 : W := mkw 0xa46480010104777d 0xe0f078c000007fff

def z488 : W := mkw 0x0000067bc0f02800 0x18ce65bfc0fc7e00

def z489 : W := mkw 0xc2027ffefefb8186 0xff3f977fffff81c7

def z490 : W := mkw 0x0181044b40542a18 0x18ce6dbfc0fc7e38

def z491 : W := mkw 0x01e1865b40f47a38 0x10c4699f00fc7e38

def z492 : W := mkw 0x0000200416098000 0x070182003f038000

def z493 : W := mkw 0x00007eb6bafb8000 0x1f0f873fffff8000

def z494 : W := mkw 0xa40410202b8ac565 0xe7b9dfe03fc3e1ff

def z495 : W := mkw 0x6aa02a02025d821b 0xe110890000ff803f

def z496 : W := mkw 0x01e1de7bc0f67a38 0x18ce6dbfc0fc7e38

def z497 : W := mkw 0x001d0148cd001c40 0x0a432000cf001e00

def z498 : W := mkw 0x6888200f5759acd3 0xf735925f3f0381c7

def z499 : W := mkw 0xc3a38ab730c369b6 0xf5bcdfff30c3e1ff

def z500 : W := mkw 0x0000218e7e598000 0x1f0f873fffff8000

def z501 : W := mkw 0x6888798f7f5faedb 0xffffffffffffffff

def z502 : W := mkw 0x4889a05f54512892 0x1004001f00000000

def z503 : W := mkw 0x000079fefe5b8000 0x1f0f873fffff8000

def z504 : W := mkw 0xc3c30cccf0371b8e 0xed72b240f03f9fc7

def z505 : W := mkw 0x2008200f575daec9 0xffffffffffffffff

def z506 : W := mkw 0xa404000001000545 0xe0301040000001c7

def z507 : W := mkw 0xc7679ef7b8e371b6 0xf5bcdfff30c3e1ff

def z508 : W := mkw 0x28802000021c8209 0x00000000003c0000

def z509 : W := mkw 0xea0a2884370b85c7 0xe73192403f0381c7

def z510 : W := mkw 0x29c92008471c9e49 0x0a432000cf3c1e00

def z511 : W := mkw 0x01f787fbe8f47b38 0x18ce6dbfc0fc7e38

def z512 : W := mkw 0xc2378bf7b8c371b6 0xf5bcdfff30c3e1ff

def z513 : W := mkw 0x6888000d55042edb 0xfeff7effff007fff

def z514 : W := mkw 0x00407ffefeffd228 0x1fcfefbffffffe38

def z515 : W := mkw 0xe7e7800101047fff 0xe0f078c000007fff

def z516 : W := mkw 0x681a2184170984c3 0xe73192403f0381c7

def z517 : W := mkw 0x0000710e5e598000 0x1f0f873fffff8000

def z518 : W := mkw 0xc2228887304361b6 0xf5bcdfff30c3e1ff

def z519 : W := mkw 0x69e02002025d823b 0xe110890000ff803f

def z520 : W := mkw 0x681c21041f0984c3 0xe73192403f0381c7

def z521 : W := mkw 0x28802002025c8219 0x0000090000fc0038

def z522 : W := mkw 0x24441448cb3c9649 0x0a432000cf3c1e00

def z523 : W := mkw 0x000801dd55002cc0 0x1eef76ffff007fc0

def z524 : W := mkw 0xec8c300f7f5fafdf 0xffffffffffffffff

def z525 : W := mkw 0x000680b5b90075c0 0x1eef76ffff007fc0

def z526 : W := mkw 0x0000000c54000000 0x1e0f063fff000000

def z527 : W := mkw 0x8404100028020104 0x0000000000000000

def z528 : W := mkw 0x00c1807bc0f47a38 0x18ce6dbfc0fc7e38

def z529 : W := mkw 0xc3e18e7bc0f77a3e 0xf9deedbfc0fffe3f

def z530 : W := mkw 0x00007f7acefb8000 0x1b0f853fcfff8000

def z531 : W := mkw 0xa41f81fdfd007dc5 0xfeff76ffff007fc7

def z532 : W := mkw 0x0008018d7d002cc0 0x1eef76ffff007fc0

def z533 : W := mkw 0x00005ffefcf20000 0x1e0f073ffffc0000

def z534 : W := mkw 0x00006fde56598000 0x1f0f873fffff8000

def z535 : W := mkw 0xc2007ffefefb8006 0xff1f873fffff8007

def z536 : W := mkw 0xa44411fcffaed76d 0xffffffffffffffff

def z537 : W := mkw 0x000031fefefb8000 0x1f0f873fffff8000

def z538 : W := mkw 0x40007ffefefb8082 0xff3f977fffff81c7

def z539 : W := mkw 0x001f91fdfda27dc0 0x1eef76ffff007fc0

def z540 : W := mkw 0x000681fdfd0075c0 0x1eef76ffff007fc0

def z541 : W := mkw 0x6888000711452edb 0xf5fcffff30c3ffff

def z542 : W := mkw 0x00007f4edefb8000 0x1f0f873fffff8000

def z543 : W := mkw 0x24c41008cb3c9e49 0x0a432000cf3c1e00

def z544 : W := mkw 0x001b81dd55002cc0 0x1eef76ffff007fc0

def z545 : W := mkw 0x845791fcfeaad124 0x1f0f873fffff8000

def z546 : W := mkw 0xc2228885300361b6 0xe5b0dac03003e1ff

def z547 : W := mkw 0x24447ffeffff9649 0x1f4fa73fffff9e00

def z548 : W := mkw 0x4888200f54512892 0xf5bcdfff30c3e1ff

def z549 : W := mkw 0x0008200f5759acc0 0x1feff7ffffffffc0

def z550 : W := mkw 0x01c1067ac0f45a28 0x18ce6dbfc0fc7e38

def z551 : W := mkw 0x0000000000000000 0x0000000000000000

def z552 : W := mkw 0x001781fcfc005100 0x1e0f063fff000000

def z553 : W := mkw 0x001c79843f0b8440 0x070182003f038000

def z554 : W := mkw 0x68886fdf575daedb 0xffffffffffffffff

def z555 : W := mkw 0x001781fcfd005540 0x1eef76ffff007fc0

def z556 : W := mkw 0x01e0000b40542a38 0x18ce6dbfc0fc7e38

def z557 : W := mkw 0x01e07e0202ff8238 0x0100890000ff8038

def z558 : W := mkw 0x001f814ddd007dc0 0x1eef76ffff007fc0

def z559 : W := mkw 0xc3238ef730c361b6 0xf5bcdfff30c3e1ff

def z560 : W := mkw 0x001f81dddd003cc0 0x1eef76ffff007fc0

def z561 : W := mkw 0xeaa2a003025de3bf 0xe1b0d9c000ffe1ff

def z562 : W := mkw 0xc3e07e0202ff823e 0xe110890000ff803f

def z563 : W := mkw 0x01e9800101047ef8 0x00e078c000007ff8

def z564 : W := mkw 0x689f800101047fdb 0xe0f078c000007fff

def z565 : W := mkw 0xc22a8abf75c36df6 0xffffffffffc3ffff

def z566 : W := mkw 0x69a9a65f575daedb 0xffffffffffffffff

def z567 : W := mkw 0x001f81fdfd007dc0 0xffffffffffc3ffff

def z568 : W := mkw 0x0080002bc0f42a18 0x18ce6dbfc0fc7e38

def z569 : W := mkw 0x68880001030caedb 0xeffbffe0ffffffff

def z570 : W := mkw 0xeabf800101047fff 0xe0f078c000007fff

def z571 : W := mkw 0x01e1967beafefa38 0x1fcfefbffffffe38

def z572 : W := mkw 0x82228ab320c26134 0x108c4dbf00c06038

def z573 : W := mkw 0x29c97548cf3c9e49 0x0a432000cf3c1e00

def z574 : W := mkw 0x01c10449c0343a08 0x18ce64bfc03c7e00

def z575 : W := mkw 0x01e0863b40f46a38 0x18ce6dbfc0fc7e38

def z576 : W := mkw 0x001e0000010005c0 0x00201040000001c0

def z577 : W := mkw 0x689fa00f575dffdb 0xffffffffffffffff

def z578 : W := mkw 0x20005ff0abae8649 0xeffbffe0ffffffff

def z579 : W := mkw 0x0000000510002080 0x14ac56ff300061c0

def z580 : W := mkw 0x42228ab730416192 0xf5bcdfff30c3e1ff

def z581 : W := mkw 0x680821843f0984c3 0xe73192403f0381c7

def z582 : W := mkw 0x4808200414010082 0x0000000000000000

def z583 : W := mkw 0x01c1044bc0743a18 0x1846201fc03c1e00

def z584 : W := mkw 0x80401020aaaed32c 0xeffbffe0ffffffff

def z585 : W := mkw 0x84047ffefefb8104 0x1f0f873fffff8000

def z586 : W := mkw 0x0000202e76db8000 0x1f0f873fffff8000

def z587 : W := mkw 0x6888654f575daedb 0xffffffffffffffff

def z588 : W := mkw 0x69e1a67bc2fdfa3b 0xf9deedbfc0fffe3f

def z589 : W := mkw 0x000479843f0b8540 0x072192403f0381c0

def z590 : W := mkw 0x0020823300c46238 0x18ce6dbfc0fc7e38

def z591 : W := mkw 0x001d016dfd007dc0 0x1eef76ffff007fc0

def z592 : W := mkw 0x01c17548ce3c9a08 0x0a432000cf3c1e00

def z593 : W := mkw 0x01e18678c0b45a28 0x08422000c03c1e00

def z594 : W := mkw 0x4000000410010082 0xe5309240300381c7

def z595 : W := mkw 0x681f81fdfd007dc3 0xfeff76ffff007fc7

def z596 : W := mkw 0x01c07e0202ff8208 0x0100810000ff8000

def z597 : W := mkw 0x69c9000101043edb 0xe0f078c000007fff

def z598 : W := mkw 0x01e1867bc0f47a38 0x1846201fc03c1e00

def z599 : W := mkw 0x01a1865b40542a18 0x1846201fc03c1e00

def z600 : W := mkw 0x2008000101042ec9 0xe0f078c000007fff

def z601 : W := mkw 0x4080000b40542a9a 0xf8fe7dffc0fc7fff

def z602 : W := mkw 0xa4551160abaed76d 0xeffbffe0ffffffff

def z603 : W := mkw 0x29e9a678c7bcde69 0x0a432000cf3c1e00

def z604 : W := mkw 0x20002002025d8209 0xe110890000ff803f

def z605 : W := mkw 0xc20288b530036186 0xf5bcd6ff3003e1c7

def z606 : W := mkw 0x01c18479c0b47a28 0x18ce6dbfc0fc7e38

def z607 : W := mkw 0x2888200e575d8e49 0x1f4fa73fffff9e00

def z608 : W := mkw 0x01e9867fd5f47ef8 0x1eef7ffffffc7ff8

def z609 : W := mkw 0x244c1008cf2c9e49 0x0a432000cf3c1e00

def z610 : W := mkw 0xa4007ffefefb8005 0xff1f873fffff8007

def z611 : W := mkw 0xaaaaaab8679ecf6d 0x0a432000cf3c1e00

def z612 : W := mkw 0x4000023710c12092 0xf5bcdfff30c3e1ff

def z613 : W := mkw 0xc020823730c361b6 0xf5bcdfff30c3e1ff

def z614 : W := mkw 0x68885ff1a9a62edb 0xe0f078c000007fff

def z615 : W := mkw 0x0080000200540218 0x0000090000fc0038

def z616 : W := mkw 0xc2228a9710c320b6 0xf5bcdfff30c3e1ff

def z617 : W := mkw 0x005f81fdfda07de0 0x1eef76ffff007fc0

def z618 : W := mkw 0x00007dcefe7b8000 0x1f0f873fffff8000

def z619 : W := mkw 0x0040067ac0f41208 0x184e253fc0fc1e00

def z620 : W := mkw 0xc2207ffefefbc136 0xffbfdfffffffe1ff

def z621 : W := mkw 0x01fd800101047e78 0x00c0688000007e38

def z622 : W := mkw 0x28082004170884c1 0x062112403f0001c0

def z623 : W := mkw 0x00005ffcfeaa8000 0x1f0f873fffff8000

def z624 : W := mkw 0x823f8bfdfd827de4 0xffffffffffc3ffff

def z625 : W := mkw 0x688820051709acd3 0xe73192403f0381c7

def z626 : W := mkw 0x0060867bc0f47238 0x18ce6dbfc0fc7e38

def z627 : W := mkw 0x40000a9710412092 0xf5bcdfff30c3e1ff

def z628 : W := mkw 0x28886548471c8e49 0x0a432000cf3c1e00

def z629 : W := mkw 0x00087ffffffbacc0 0x1feff7ffffffffc0

def z630 : W := mkw 0x001b81fdd5007cc0 0x1eef76ffff007fc0

def z631 : W := mkw 0x6888200a475d8e5b 0xeb53a900cfff9e3f

def z632 : W := mkw 0x001781f9e9007d40 0x1eef76ffff007fc0

def z633 : W := mkw 0xa4447ff4bfabd565 0xe73192403f0381c7

def z634 : W := mkw 0x8237fffefefbd124 0x1f0f873fffff8000

def z635 : W := mkw 0x4020821710412092 0xf5bcdfff30c3e1ff

def z636 : W := mkw 0x6888000b41542edb 0xf8fe7dffc0fc7fff

def z637 : W := mkw 0xc3ff800101047ffe 0xe0f078c000007fff

def z638 : W := mkw 0x24401000022c8209 0x00000000003c0000

def z639 : W := mkw 0xc2228a0710c361b6 0xf5bcdfff30c3e1ff

def z640 : W := mkw 0x017f81fdfd007de0 0x1eef76ffff007fc0

def z641 : W := mkw 0x4888000b40542a9a 0x18ce6dbfc0fc7e38

def z642 : W := mkw 0x41e1867bc0f57a3a 0xf9deedbfc0fffe3f

def z643 : W := mkw 0x867f9bfdfda27de4 0x1eef76ffff007fc0

def z644 : W := mkw 0x013f87fdfd007dc0 0x1eef76ffff007fc0

def z645 : W := mkw 0x01e386fbe0f47b38 0x18ce6dbfc0fc7e38

def z646 : W := mkw 0x6888200a465d8a1b 0xe110890000ff803f

def z647 : W := mkw 0x01e1867be8f47a38 0x1ecf6fbffffc7e38

def z648 : W := mkw 0x0000167acaf88000 0x1a0f053fcffc0000

def z649 : W := mkw 0xc23f800101007df6 0xe0f078c000007fff

def z650 : W := mkw 0x2000002083ac8649 0xeffbffe0ffffffff

def z651 : W := mkw 0x837f8ffdfda27de4 0x1eef76ffff007fc0

def z652 : W := mkw 0x01e5867be8f47b38 0x18ce6dbfc0fc7e38

def z653 : W := mkw 0x00018079c1007c40 0x1eef76ffff007fc0

def z654 : W := mkw 0x01e1fffffefffa38 0x1fcfefbffffffe38

def z655 : W := mkw 0x0008007dd5002cc0 0x1eef76ffff007fc0

def z656 : W := mkw 0x68082884370b84c3 0xe73192403f0381c7

def z657 : W := mkw 0x0008000d54002880 0x1004001f00000000

def z658 : W := mkw 0x6aa82a0f575daedb 0xffffffffffffffff

def z659 : W := mkw 0x29e9a67bc7fcfe79 0x1acf6dbfcffc7e38

def z660 : W := mkw 0x0000754cde388000 0x1e0f063fff3c0000

def z661 : W := mkw 0x25dd1548cf3c9e49 0x0a432000cf3c1e00

def z662 : W := mkw 0x0013fffefefb8000 0x1f0f873fffff8000

def z663 : W := mkw 0x201f800101047fc9 0xe0f078c000007fff

def z664 : W := mkw 0x01e0160202fe8238 0x0100890000ff8038

def z665 : W := mkw 0xc2228a0300c361b6 0xe1b0d9c000c3e1ff

def z666 : W := mkw 0x00807ffffeffaa18 0x1fcfefbffffffe38

def z667 : W := mkw 0xc22280b5300061b6 0xf4bc5eff300061ff

def z668 : W := mkw 0x00401020aaaed228 0x0fcbefa0fffffe38

def z669 : W := mkw 0xa44410008bae966d 0xeffbffe0ffffffff

def z670 : W := mkw 0x68802002025d821b 0xe5b8dfe030ffe1ff

def z671 : W := mkw 0x6808200e575d86cb 0xffffffffffffffff

def z672 : W := mkw 0xc2202a0e56db8036 0xff1f8f3fffff803f

def z673 : W := mkw 0x01618679c0a07820 0x18ce64bfc0007e00

def z674 : W := mkw 0x2888200e575d8e49 0xffffffffffffffff

def z675 : W := mkw 0xc6269ab738c361b6 0xf5bcdfff30c3e1ff

def z676 : W := mkw 0xe888002121866fff 0xe5f8ffe030c3ffff

def z677 : W := mkw 0x00007e2efefb8000 0x1f0f873fffff8000

def z678 : W := mkw 0xec083004170b84c7 0xe73192403f0381c7

def z679 : W := mkw 0xa45611a0abaed76d 0xeffbffe0ffffffff

def z680 : W := mkw 0x00007dfcfe3b8000 0x1f0f863fff3f8000

def z681 : W := mkw 0x83e18e7bc0f67a3c 0x18ce6dbfc0fc7e38

def z682 : W := mkw 0x802282b730c261b4 0xf5bcdfff30c3e1ff

def z683 : W := mkw 0x81e1867be0f67b3c 0x18ce6dbfc0fc7e38

def z684 : W := mkw 0x000780fdf9007dc0 0x1eef76ffff007fc0

def z685 : W := mkw 0x82228ab320c26134 0xf5bcdfff30c3e1ff

def z686 : W := mkw 0x20041020abaed749 0xeffbffe0ffffffff

def z687 : W := mkw 0xa4c4000101047f7d 0xe0f078c000007fff

def z688 : W := mkw 0x69e1867bc0f47a3b 0xf8de6dbfc0fc7e3f

def z689 : W := mkw 0x6880200b435dae5b 0xffffffffffffffff

def z690 : W := mkw 0x489fa1fffc517992 0x1004001f00000000

def z691 : W := mkw 0x421f89fdfd017dc2 0x1eef76ffff007fc0

def z692 : W := mkw 0x00418079c0247a08 0x18ce64bfc03c7e00

def z693 : W := mkw 0xc24208a4b0a753ae 0xedfaffe0f0ffffff

def z694 : W := mkw 0x82228ab020824124 0xe5b8dfe030c3e1ff

def z695 : W := mkw 0x689e218f7f5dafdb 0xffffffffffffffff

def z696 : W := mkw 0x8000002630c34124 0xf5bcdfff30c3e1ff

def z697 : W := mkw 0x69e9867181a47efb 0xe0f078c000007fff

def z698 : W := mkw 0x00007ffefefb8000 0x1a07001fcf3c0000

def z699 : W := mkw 0x00a1827bc0d47a38 0x18ce6dbfc0fc7e38

def z700 : W := mkw 0xc2220ab630c301b6 0xf53c9f7f30c381ff

def z701 : W := mkw 0x6808200d570daecb 0xffffffffffffffff

def z702 : W := mkw 0x2888200b475cae59 0x1acf6dbfcffc7e38

def z703 : W := mkw 0x4008000d55012cc2 0xfffff6ffff03ffc7

def z704 : W := mkw 0x200400002b0c8749 0xeffbffe0ffffffff

def z705 : W := mkw 0x68082007174da6db 0xffffffffffffffff

def z706 : W := mkw 0xec803002025f821f 0xe110890000ff803f

def z707 : W := mkw 0x2c8c30084f1c8e49 0x0a432000cf3c1e00

def z708 : W := mkw 0x00047ffefefbd100 0x1f0f873fffff8000

def z709 : W := mkw 0x6808200e575984c3 0xff3f977fffff81c7

def z710 : W := mkw 0xc20288b5308361a6 0xf5bcdfff30c3e1ff

def z711 : W := mkw 0x001e11843f0a85c0 0x072192403f0381c0

def z712 : W := mkw 0x00007e7aeafb8000 0x1f0f873fffff8000

def z713 : W := mkw 0x01bf81fdfd007dd0 0x1eef76ffff007fc0

def z714 : W := mkw 0x001f81dd55007dc0 0x1eef76ffff007fc0

def z715 : W := mkw 0x0080000100042a18 0x00c0688000007e38

def z716 : W := mkw 0x69e9867bc1f47efb 0xf8fe7dffc0fc7fff

def z717 : W := mkw 0x4888200f5659a892 0x1f0f873fffff8000

def z718 : W := mkw 0x6888200a475d8e5b 0x0a432000cf3c1e00

def z719 : W := mkw 0x681fa1f4bf09d5c3 0xe73192403f0381c7

def z720 : W := mkw 0x00002a0e56db8000 0x1f0f873fffff8000

def z721 : W := mkw 0x84441020a8a25124 0xe5b8dfe030c3e1ff

def z722 : W := mkw 0x001f818d7d007dc0 0x1eef76ffff007fc0

def z723 : W := mkw 0x0040023280e45228 0x18ce6dbfc0fc7e38

def z724 : W := mkw 0x42207ffefefb8012 0x1f0f873fffff8000

def z725 : W := mkw 0xa4441020a9a6576d 0xe0f078c000007fff

def z726 : W := mkw 0x001f8bfdfd827dc0 0x1eef76ffff007fc0

def z727 : W := mkw 0x000017fefefa8000 0x1f0f873fffff8000

def z728 : W := mkw 0x25e5967bcbfcfe79 0x1acf6dbfcffc7e38

def z729 : W := mkw 0x24401000032c8649 0xeffbffe0ffffffff

def z730 : W := mkw 0x20007548cf3c8649 0x0a432000cf3c1e00

def z731 : W := mkw 0x0000077accf00000 0x1a0f053fcffc0000

def z732 : W := mkw 0x244410208bacd669 0xeffbffe0ffffffff

def z733 : W := mkw 0x01c1046bc0f47a38 0x18ce6dbfc0fc7e38

def z734 : W := mkw 0x001d0178cd001c40 0x1a4f243fcf001e00

def z735 : W := mkw 0x001f81dd7d007dc0 0x16e572df3f007fc0

def z736 : W := mkw 0x00005ffaeafa8000 0x1f0f873fffff8000

def z737 : W := mkw 0x2888000101042ec9 0x00e070c000007fc0

def z738 : W := mkw 0xa4445560abaed76d 0xeffbffe0ffffffff

def z739 : W := mkw 0x0000654e56598000 0x1f0f873fffff8000

def z740 : W := mkw 0x8457dff0a8a25124 0x0000000000000000

def z741 : W := mkw 0x01ff867bc1f47ff8 0x18ee7dffc0fc7ff8

def z742 : W := mkw 0x25e5800101047e79 0x00c0688000007e38

def z743 : W := mkw 0x01e1867180a47a38 0x00c0688000007e38

def z744 : W := mkw 0x0008000c55000c40 0x1e4f263fff001e00

def z745 : W := mkw 0x0080803b40546a18 0x18ce6dbfc0fc7e38

def z746 : W := mkw 0x000c000d7d002dc0 0x1eef76ffff007fc0

def z747 : W := mkw 0x001d014ddd003cc0 0x1a47201fcf001e00

def z748 : W := mkw 0x68882005170daedb 0xe7f1fac03f03ffff

def z749 : W := mkw 0xa0000000038e866d 0xeffbffe0ffffffff

def z750 : W := mkw 0x01417ffefefb9000 0x1f0f873fffff8000

def z751 : W := mkw 0x01c1867bc0f47a08 0x18ce65bfc0fc7e00

def z752 : W := mkw 0x6888754fdf7daedb 0xffffffffffffffff

def z753 : W := mkw 0x000077fefef88000 0x1e0f073ffffc0000

def z754 : W := mkw 0x68082004170984c3 0xe7b9dfe03fc3e1ff

def z755 : W := mkw 0xc2229021aaaae1b6 0xefbbdfe0ffffe1ff

def z756 : W := mkw 0xea8a288f775fafdf 0xffffffffffffffff

def z757 : W := mkw 0x001f81f1a9007dc0 0x00e070c000007fc0

def z758 : W := mkw 0xc222802730c361b6 0xf5bcdfff30c3e1ff

def z759 : W := mkw 0x84441020a9a25564 0x0eeb76e0ff007fc0

def z760 : W := mkw 0x8008002d75826de4 0xffffffffffc3ffff

def z761 : W := mkw 0x845f91fdfda27de4 0xffffffffffc3ffff

def z762 : W := mkw 0xc222eeb730d361b6 0xf5bcdfff30c3e1ff

def z763 : W := mkw 0x86669ab6baebd124 0x1f0f873fffff8000

def z764 : W := mkw 0xecc8300f57ffaeff 0xffffffffffffffff

def z765 : W := mkw 0x8444302efefbd124 0x1f0f873fffff8000

def z766 : W := mkw 0xec8c000101042fdf 0xe0f078c000007fff

def z767 : W := mkw 0x000001f0a8000000 0x0000000000000000

def z768 : W := mkw 0x689f81fdfd047fdb 0xfeff7effff007fff

def z769 : W := mkw 0x00007ebe76fb8000 0x1f0f873fffff8000

def z770 : W := mkw 0x0000000941002c40 0x1eef76ffff007fc0

def z771 : W := mkw 0xa45f91f4bfaad5e5 0xe73192403f0381c7

def z772 : W := mkw 0xc000000730432196 0xf5bcdfff30c3e1ff

def z773 : W := mkw 0xc222fffefefbc136 0xff1f8f3fffff803f

def z774 : W := mkw 0x68882001030daedb 0xe1f0f8c00003ffff

def z775 : W := mkw 0x21e0060202fc8239 0xe110890000ff803f

def z776 : W := mkw 0x24441148cf2c9649 0x0a432000cf3c1e00

def z777 : W := mkw 0x01e1fe7bc2fffa38 0x19ceedbfc0fffe38

def z778 : W := mkw 0x01df800101047fc8 0x00e070c000007fc0

def z779 : W := mkw 0xeaa82a0f57dfaeff 0xffffffffffffffff

def z780 : W := mkw 0x0040803180a47228 0x18ce6dbfc0fc7e38

def z781 : W := mkw 0x017f87fdfda07de0 0x1eef76ffff007fc0

def z782 : W := mkw 0x00007ffefefbc020 0x1f8fcfbfffffe038

def z783 : W := mkw 0x84447ffefefbd124 0xffbfdfffffffe1ff

def z784 : W := mkw 0x000a809d55002cc0 0x1eef76ffff007fc0

def z785 : W := mkw 0x01e1865b40547a38 0x18ce6dbfc0fc7e38

def z786 : W := mkw 0x20000006134d8649 0xffffffffffffffff

def z787 : W := mkw 0x2080000101042e59 0xe0f078c000007fff

def z788 : W := mkw 0xec0c2004170985c7 0xe73192403f0381c7

def z789 : W := mkw 0x001a7ffefefb8080 0x1f0f873fffff8000

def z790 : W := mkw 0x01c1044ac0741a08 0x184e253fc0fc1e00

def z791 : W := mkw 0xa4441000ab2e974d 0xeffbffe0ffffffff

def z792 : W := mkw 0x6888200f575daedb 0x1a47201fcf3c1e00

def z793 : W := mkw 0x01e1cffbc0f47a38 0x18ce6dbfc0fc7e38

def z794 : W := mkw 0x48887ffffefba892 0x1f0f873fffff8000

def z795 : W := mkw 0x20000020230cc749 0xeffbffe0ffffffff

def z796 : W := mkw 0x0081867bc0f47a18 0x18ce6dbfc0fc7e38

def z797 : W := mkw 0x01e1844bc0747a38 0x18ce6dbfc0fc7e38

def z798 : W := mkw 0x688c202fff5dffdb 0xffffffffffffffff

def z799 : W := mkw 0x01c18459c0343a08 0x1846201fc03c1e00

def z800 : W := mkw 0xc23ffffffffbfdf6 0xffffffffffffffff

def z801 : W := mkw 0x6888000101042edb 0x0040200000001e00

def z802 : W := mkw 0xa40c10043f0a85c5 0xe73192403f0381c7

def z803 : W := mkw 0x20000009430cae49 0xffffffffffffffff

def z804 : W := mkw 0x0041867bc0f47a28 0x18ce6dbfc0fc7e38

def z805 : W := mkw 0x69e8000101042efb 0xe0f078c000007fff

def z806 : W := mkw 0xc23d0b4acdc31c76 0xeb53a900cfc39e3f

def z807 : W := mkw 0x0000288e765b8000 0x1f0f873fffff8000

def z808 : W := mkw 0x20000003034ca659 0xffffffffffffffff

def z809 : W := mkw 0xa4401a0202ef822d 0xe110890000ff803f

def z810 : W := mkw 0x00003abefefb8000 0x1f0f873fffff8000

def z811 : W := mkw 0xea1e29843f0b85c7 0xe73192403f0381c7

def z812 : W := mkw 0x20007e0202ff8209 0xe110890000ff803f

def z813 : W := mkw 0x288c2008cf1c9e49 0x0a432000cf3c1e00

def z814 : W := mkw 0x0008002d75006dc0 0x1eef76ffff007fc0

def z815 : W := mkw 0xa4447e22abffd76d 0xeffbffe0ffffffff

def z816 : W := mkw 0x01e187fffcf47a38 0x1ecf6fbffffc7e38

def z817 : W := mkw 0x20000020ab0c8649 0xeffbffe0ffffffff

def z818 : W := mkw 0xa4041020ab0ed74d 0xeffbffe0ffffffff

def z819 : W := mkw 0x84445ffcfda25564 0x1eef76ffff007fc0

def z820 : W := mkw 0x6000200f575da6db 0xffffffffffffffff

def z821 : W := mkw 0x0000780e565b8000 0x1f0f873fffff8000

def z822 : W := mkw 0xc2268ab7b9c375f6 0xffffffffffc3ffff

def z823 : W := mkw 0x2080200f575dae59 0xffffffffffffffff

def z824 : W := mkw 0x821f89fdfd027dc4 0x1eef76ffff007fc0

def z825 : W := mkw 0x0161867080a45228 0x08ca6da0c0fc7e38

def z826 : W := mkw 0x0001807dd4007800 0x1ecf66bfff007e00

def z827 : W := mkw 0x80007ffefefbc124 0xffbfdfffffffe1ff

def z828 : W := mkw 0x000079aefefb8000 0x1f0f873fffff8000

def z829 : W := mkw 0x01e1865bc0f43a38 0x1846291fc0fc1e38

def z830 : W := mkw 0x489befdf54512892 0x1004001f00000000

def z831 : W := mkw 0xe60679843f0b85c7 0xe73192403f0381c7

def z832 : W := mkw 0x0161dffdfca27820 0x1ecf66bfff007e00

def z833 : W := mkw 0xc21e09843d0305c6 0xe73192403f0381c7

def z834 : W := mkw 0x49e9a67fd4f57aba 0x18ce6dbfc0fc7e38

def z835 : W := mkw 0x20400000832c9649 0xeffbffe0ffffffff

def z836 : W := mkw 0xcccc302ffcf379b6 0x1004001f00000000

def z837 : W := mkw 0x001d7ffefffb9c40 0x1f4fa73fffff9e00

def z838 : W := mkw 0x40208ab730c360b2 0xf5bcdfff30c3e1ff

def z839 : W := mkw 0xa40410002b0e874d 0xeffbffe0ffffffff

def z840 : W := mkw 0x001f807dd5007dc0 0x1eef76ffff007fc0

def z841 : W := mkw 0x801f81fdfd007de4 0xfeff7effff007fff

def z842 : W := mkw 0x68807402027d821b 0xe110890000ff803f

def z843 : W := mkw 0x68802006125d829b 0xe5309b4030ff81ff

def z844 : W := mkw 0x201e01843f0885c1 0xe73192403f0381c7

def z845 : W := mkw 0x000021fcfe188000 0x1e0f063fff3c0000

def z846 : W := mkw 0xa444100003aed76d 0xeffbffe0ffffffff

def z847 : W := mkw 0xc666dff7b8e371b6 0xf5bcdfff30c3e1ff

def z848 : W := mkw 0x01f387fbc0f47a38 0x18ce6dbfc0fc7e38

def z849 : W := mkw 0x00007ffefefb8000 0xffbfdfffffffe1ff

def z850 : W := mkw 0x001f81f9ed007d40 0x1acf64bfcf007e00

def z851 : W := mkw 0x017fdffdfda27de0 0x1eef76ffff007fc0

def z852 : W := mkw 0x001f802dfd007dc0 0x1eef76ffff007fc0

def z853 : W := mkw 0xa0400020a3aed76d 0xeffbffe0ffffffff

def z854 : W := mkw 0x6888302fffffaedb 0xffffffffffffffff

def z855 : W := mkw 0x01f5877bc8f47a38 0x18ce6dbfc0fc7e38

def z856 : W := mkw 0x6880300202ff821b 0xe110890000ff803f

def z857 : W := mkw 0x689e000101042fdb 0xe0f078c000007fff

def z858 : W := mkw 0xc00280b730c361b6 0xf5bcdfff30c3e1ff

def z859 : W := mkw 0x0000102cfeaa8000 0x1f0f873fffff8000

def z860 : W := mkw 0x0000300e56fb8000 0x1f0f873fffff8000

def z861 : W := mkw 0x29e9800101047e79 0x00c0688000007e38

def z862 : W := mkw 0x4888000710412892 0xf5bcdfff30c3e1ff

def z863 : W := mkw 0x20002008471c8649 0x0a432000cf3c1e00

def z864 : W := mkw 0xc2378ab730c371b6 0xf5bcdfff30c3e1ff

def z865 : W := mkw 0xca2aaab734c361b6 0xf5bcdfff30c3e1ff

def z866 : W := mkw 0xa7679ef0abaed76d 0xeffbffe0ffffffff

def z867 : W := mkw 0xc3a28eb730d361b6 0xf5bcdfff30c3e1ff

def z868 : W := mkw 0xa5e59678ebbedf6d 0x0a432000cf3c1e00

def z869 : W := mkw 0x85e5dffbe8f67b3c 0x18ce6dbfc0fc7e38

def z870 : W := mkw 0xc202288e765b8186 0xff3f977fffff81c7

def z871 : W := mkw 0x01e0760202fc8238 0x0000090000fc0038

def z872 : W := mkw 0x6889800101047edb 0xe0f078c000007fff

def z873 : W := mkw 0x845f81fdfd007de4 0x1eef76ffff007fc0

def z874 : W := mkw 0xc222ebb734c361b6 0xf5bcdfff30c3e1ff

def z875 : W := mkw 0x001fa1ffff59fdc0 0x1feff7ffffffffc0

def z876 : W := mkw 0x000005fcfc300000 0x1e0f063fff3c0000

def z877 : W := mkw 0xa0000000230e874d 0xeffbffe0ffffffff

def z878 : W := mkw 0x01e1867bc0f47a38 0xfdfefffff0ffffff

def z879 : W := mkw 0xc3778ff7b8e371b6 0xf5bcdfff30c3e1ff

def z880 : W := mkw 0x69c02402027d821b 0xe110890000ff803f

def z881 : W := mkw 0x000801fcfd000c40 0x1e4f263fff001e00

def z882 : W := mkw 0xc3e3800100047bbe 0xe0f078c000007fff

def z883 : W := mkw 0x688c000101047fdb 0xe0f078c000007fff

def z884 : W := mkw 0x4880200710512092 0xf5bcdfff30c3e1ff

def z885 : W := mkw 0x68082006174984d3 0xe7319b403fc381ff

def z886 : W := mkw 0x0000000000000000 0xe5b8dfe030c3e1ff

def z887 : W := mkw 0x000001fcfd000440 0x1eef76ffff007fc0

def z888 : W := mkw 0x01e1867be0f67a38 0x1dceefbff0fffe38

def z889 : W := mkw 0x401f81fdfd017dc2 0xfffff6ffff03ffc7

def z890 : W := mkw 0x0000000a40500000 0x180e053fc0fc0000

def z891 : W := mkw 0x01e1a67fd6fdfa38 0x1fcfefbffffffe38

def z892 : W := mkw 0x68882abf77dfaedb 0xffffffffffffffff

def z893 : W := mkw 0x245f91fdff2cffc9 0x1eef76ffff3c7fc0

def z894 : W := mkw 0x0161867380e07030 0x108c4dbf00c06038

def z895 : W := mkw 0x2808200007088441 0x020100000f000000

def z896 : W := mkw 0x0888200b44542a18 0x18ce6dbfc0fc7e38

def z897 : W := mkw 0xc222cff730c361b6 0xf5bcdfff30c3e1ff

def z898 : W := mkw 0x001f81dd7d002dc0 0x1eef76ffff007fc0

def z899 : W := mkw 0x4808200e56598082 0x1f0f873fffff8000

def z900 : W := mkw 0x80400020a0a6532c 0xedfaffe0f0ffffff

def z901 : W := mkw 0x00007ffedef98000 0x1a0f053fcffc0000

def z902 : W := mkw 0xa40430043f0b8545 0xe73192403f0381c7

def z903 : W := mkw 0x00006ffed6f98000 0x1f0f873fffff8000

def z904 : W := mkw 0x2040000003ac8669 0xeffbffe0ffffffff

def z905 : W := mkw 0x00807e0202ff8218 0x0100890000ff8038

def z906 : W := mkw 0xc21f89fdfd837de6 0xffffffffffc3ffff

def z907 : W := mkw 0x09e9a67bc4f47a38 0x18ce6dbfc0fc7e38

def z908 : W := mkw 0x01fd877bcdf47e78 0x1acf6dbfcffc7e38

def z909 : W := mkw 0x01607ffefefb8020 0x1f0f873fffff8000

def z910 : W := mkw 0x000001fcfe088000 0x1f0f873fffff8000

def z911 : W := mkw 0x089fa1fdfd107dc0 0x1eef76ffff007fc0

def z912 : W := mkw 0x69e07e0202ff823b 0xe110890000ff803f

def z913 : W := mkw 0x43e3867bc0f47aba 0x18ce6dbfc0fc7e38

def z914 : W := mkw 0x0040002380e47238 0x18ce6dbfc0fc7e38

def z915 : W := mkw 0x4000002710c160b2 0xf5bcdfff30c3e1ff

def z916 : W := mkw 0x8363fffefefbd124 0x1f0f873fffff8000

def z917 : W := mkw 0xc2228bb73cc361b6 0xf7bddfff3fc3e1ff

def z918 : W := mkw 0x01c10478c0341a08 0x184e243fc03c1e00

def z919 : W := mkw 0x6880200e565d821b 0xff1f8f3fffff803f

def z920 : W := mkw 0xa44479a4bfafd76d 0xeffbffe0ffffffff

def z921 : W := mkw 0x05e5967bc8f47a38 0x18ce6dbfc0fc7e38

def z922 : W := mkw 0x6888267fd7fdaedb 0xffffffffffffffff

def z923 : W := mkw 0xa44410002bae876d 0xeffbffe0ffffffff

def z924 : W := mkw 0x0000754ace788000 0x1a0f053fcffc0000

def z925 : W := mkw 0x01e18479c0347a38 0x18ce6cbfc03c7e38

def z926 : W := mkw 0x0000067ae8f00000 0x1e0f073ffffc0000

def z927 : W := mkw 0xa5e1867bc0f47a3d 0xf8de6dbfc0fc7e3f

def z928 : W := mkw 0xc23f89fdfd037df6 0xfffffeffff03ffff

def z929 : W := mkw 0x4abbabdf54512892 0x1004001f00000000

def z930 : W := mkw 0x01e18e7bc0f77a38 0x19ceedbfc0fffe38

def z931 : W := mkw 0xc2268ab7b8c371b6 0xf5bcdfff30c3e1ff

def z932 : W := mkw 0x80007ffefefb8024 0xff1f8f3fffff803f

def z933 : W := mkw 0x08887ffefefb8800 0x1f0f873fffff8000

def z934 : W := mkw 0x0017dffbe8f27900 0x18ce65bfc0fc7e00

def z935 : W := mkw 0xa4440ab631c7576d 0xf5fcffff30c3ffff

def z936 : W := mkw 0x01a1800b40542a18 0x18ce6dbfc0fc7e38

def z937 : W := mkw 0x0080200f565daa18 0x1fcfefbffffffe38

def z938 : W := mkw 0x00027ffefefb8180 0x1f2f977fffff81c0

def z939 : W := mkw 0xe6269ab73bcbe5f7 0xf7bddfff3fc3e1ff

def z940 : W := mkw 0x4a8a288f54512892 0x1004001f00000000

def z941 : W := mkw 0xe888202f77dfefff 0xffffffffffffffff

def z942 : W := mkw 0x00007ff4beab8000 0x070182003f038000

def z943 : W := mkw 0x0000000c56088000 0x1f0f873fffff8000

def z944 : W := mkw 0x488aa09f54512892 0x1004001f00000000

def z945 : W := mkw 0x00407ffefefbd020 0x1f0f873fffff8000

def z946 : W := mkw 0xeaa80a0301c72eff 0xe1f0f9c000c3ffff

def z947 : W := mkw 0x2444000001041649 0x0040200000001e00

def z948 : W := mkw 0x001e71843f0885c0 0x062112403f0001c0

def z949 : W := mkw 0xc2228ab1208261b6 0xe0b058c0000061ff

def z950 : W := mkw 0xa44411f0abaed76d 0xeffbffe0ffffffff

def z951 : W := mkw 0x8000202e76dbc124 0xffbfdfffffffe1ff

def z952 : W := mkw 0x01e18679c0b47a28 0x18ce64bfc03c7e00

def z953 : W := mkw 0x48087ffefefb8082 0x1f0f873fffff8000

def z954 : W := mkw 0x01a1867bc0f07810 0x18ce65bfc0fc7e00

def z955 : W := mkw 0xa444302effffd76d 0xffffffffffffffff

def z956 : W := mkw 0xa45e11a4bfaed7ed 0xeffbffe0ffffffff

def z957 : W := mkw 0xa40410202b8ec76d 0xeffbffe0ffffffff

def z958 : W := mkw 0x000027fefef98000 0x1f0f873fffff8000

def z959 : W := mkw 0x0020823000804020 0x0000000000000000

def z960 : W := mkw 0x00c0000bc0743a18 0x18ce6dbfc0fc7e38

def z961 : W := mkw 0x85659679e9a27d64 0x1eef76ffff007fc0

def z962 : W := mkw 0x4000200e56598012 0xff1f8f3fffff803f

def z963 : W := mkw 0xe6641a22abefd77f 0xeffbffe0ffffffff

def z964 : W := mkw 0x0000754ede798000 0x1a07001fcf3c0000

def z965 : W := mkw 0x001f81fcfd005d40 0x1e4f263fff001e00

def z966 : W := mkw 0x681fa1fdff09fdc3 0xfffff6ffff03ffc7

def z967 : W := mkw 0xa5e1967bc2fefa3d 0xf9deedbfc0fffe3f

def z968 : W := mkw 0x41e1867bc0f47aba 0xf8fe7dffc0fc7fff

def z969 : W := mkw 0x20800002025c8219 0xe110890000ff803f

def z970 : W := mkw 0x201d0148cf0c9e49 0x0a432000cf3c1e00

def z971 : W := mkw 0xa4407ffefeff822d 0xff1f8f3fffff803f

def z972 : W := mkw 0x84407ffefefb8024 0x1f0f873fffff8000

def z973 : W := mkw 0x0000000300442218 0x18ce6dbfc0fc7e38

def z974 : W := mkw 0xe2228ab733cfe7ff 0xffffffffffffffff

def z975 : W := mkw 0xa44410002b0ed76d 0xeffbffe0ffffffff

def z976 : W := mkw 0x4000088730432092 0xf5bcdfff30c3e1ff

def z977 : W := mkw 0x0000777edef98000 0x1f0f873fffff8000

def z978 : W := mkw 0x681e2004170985c3 0xe73192403f0381c7

def z979 : W := mkw 0x001b81fd75006dc0 0x1eef76ffff007fc0

def z980 : W := mkw 0xa45f81fdfd047fed 0xfeff7effff007fff

def z981 : W := mkw 0x00007578ce388000 0x1a0f043fcf3c0000

def z982 : W := mkw 0xa4001000020a8005 0xe110800000038007

def z983 : W := mkw 0x00018179cc007800 0x1acf64bfcf007e00

def z984 : W := mkw 0x00080004150004c0 0x062112403f0001c0

def z985 : W := mkw 0xc2338bf730c361b6 0xf5bcdfff30c3e1ff

def z986 : W := mkw 0xc222deb730e361b6 0xf5bcdfff30c3e1ff

def z987 : W := mkw 0x28887ff8efbe8e49 0x0a432000cf3c1e00

def z988 : W := mkw 0x01e18efbe0f67a38 0x18ce6dbfc0fc7e38

def z989 : W := mkw 0xa44690b5bbaef7ed 0xffffffffffffffff

def z990 : W := mkw 0xa4447ff8efbed76d 0x0a432000cf3c1e00

def z991 : W := mkw 0xea2aa0051709e5f7 0xe7b1dac03f03e1ff

def z992 : W := mkw 0xc2208a3320c36136 0xf5bcdfff30c3e1ff

def z993 : W := mkw 0x2161867083acd669 0xeffbffe0ffffffff

def z994 : W := mkw 0x845fdffdfda27de4 0x1eef76ffff007fc0

def z995 : W := mkw 0xa5e41622abfed77d 0xeffbffe0ffffffff

def z996 : W := mkw 0xc2628ab7b0e371b6 0xf5bcdfff30c3e1ff

def z997 : W := mkw 0xe888000101046fff 0xe0f078c000007fff

def z998 : W := mkw 0x001f8179cd007dc0 0x1aef74ffcf007fc0

def z999 : W := mkw 0x689d214fdf5dbedb 0xffffffffffffffff

def z1000 : W := mkw 0x00047ffefffbd540 0x1feff7ffffffffc0

def z1001 : W := mkw 0x6880200e575d865b 0xffffffffffffffff

def z1002 : W := mkw 0x4008000d55002cd2 0xfeff7effff007fff

def z1003 : W := mkw 0x01a07ffefefb8010 0x1f0f873fffff8000

def z1004 : W := mkw 0x000280b5310065c0 0x1eef76ffff007fc0

def z1005 : W := mkw 0xa44400202186576d 0xe5f8ffe030c3ffff

def z1006 : W := mkw 0x84445ff6b8e35124 0xf5bcdfff30c3e1ff

def z1007 : W := mkw 0xa4441ab6bbefd76d 0xffffffffffffffff

def z1008 : W := mkw 0xa4441020abaad565 0xe73192403f0381c7

def z1009 : W := mkw 0x0000214ede598000 0x1f0f873fffff8000

def z1010 : W := mkw 0xec4c3024bfafd7ef 0xeffbffe0ffffffff

def z1011 : W := mkw 0x289fa1fdff1cffc9 0x1eef76ffff3c7fc0

def z1012 : W := mkw 0x00805ffbe8f62a18 0x18ce6dbfc0fc7e38

def z1013 : W := mkw 0x0000000c55000440 0x1eef76ffff007fc0

def z1014 : W := mkw 0xc22288b5300361b6 0xf5bcdeff3003e1ff

def z1015 : W := mkw 0x00007ffefe798000 0x1e0f063fff3c0000

def z1016 : W := mkw 0x857f97fdfda27de4 0x1eef76ffff007fc0

def z1017 : W := mkw 0x69a9a00f575daedb 0xffffffffffffffff

def z1018 : W := mkw 0x00007fb63efb8000 0x170d873f3fff8000

def z1019 : W := mkw 0x6989244f575daedb 0xffffffffffffffff

def z1020 : W := mkw 0x001f80bd75007dc0 0x1eef76ffff007fc0

def z1021 : W := mkw 0xc22a800d55006df6 0xfeff7effff007fff

def z1022 : W := mkw 0x8565fffefefbd124 0x1f0f873fffff8000

def z1023 : W := mkw 0x00018079c0047a08 0x18ce6dbfc0fc7e38

def z1024 : W := mkw 0x01817ffefefb8800 0x1f0f873fffff8000

def z1025 : W := mkw 0x0080002b40d46a38 0x18ce6dbfc0fc7e38

def z1026 : W := mkw 0x0017dff0a8a25100 0x0000000000000000

def z1027 : W := mkw 0x001e21843f0985c0 0x072192403f0381c0

def z1028 : W := mkw 0xeaaa8ab731c76fff 0xf5fcffff30c3ffff

def z1029 : W := mkw 0x2888200d571caec9 0xffffffffffffffff

def z1030 : W := mkw 0x01e0260202fd8238 0x0100890000ff8038

def z1031 : W := mkw 0x0000000e54500000 0x1e0f073ffffc0000

def z1032 : W := mkw 0x00005ffae8f20000 0x180e053fc0fc0000

def z1033 : W := mkw 0x24443008cf3c9649 0x0a432000cf3c1e00

def z1034 : W := mkw 0xc2208a3710c360b6 0xf5bcdfff30c3e1ff

def z1035 : W := mkw 0x01e07ffefeff8238 0x1f0f8f3fffff8038

def z1036 : W := mkw 0xa4441670abaed76d 0xeffbffe0ffffffff

def z1037 : W := mkw 0x001e81bd7d006dc0 0x1eef76ffff007fc0

def z1038 : W := mkw 0x6888200945142edb 0xe0f078c000007fff

def z1039 : W := mkw 0xc222823320c261b6 0xf5bcdfff30c3e1ff

def z1040 : W := mkw 0x01c17ffefeff9a08 0x1f4fa73fffff9e00

def z1041 : W := mkw 0x4222800710412092 0xf5bcdfff30c3e1ff

def z1042 : W := mkw 0x4002800710416192 0xf5bcdfff30c3e1ff

def z1043 : W := mkw 0x69e9a00f575dfefb 0xffffffffffffffff

def z1044 : W := mkw 0xc21e79843f0b85c6 0xe73192403f0381c7

def z1045 : W := mkw 0x82228ab5308261a4 0xf5bcdfff30c3e1ff

def z1046 : W := mkw 0xe6607e0202ff823f 0xe110890000ff803f

def z1047 : W := mkw 0x000075fefe798000 0x1f0f873fffff8000

def z1048 : W := mkw 0x68a0220202dd823b 0xe110890000ff803f

def z1049 : W := mkw 0xea8a000101042fdf 0xe0f078c000007fff

def z1050 : W := mkw 0x6899214f575daedb 0xffffffffffffffff

def z1051 : W := mkw 0x29892448471c8e49 0x0a432000cf3c1e00

def z1052 : W := mkw 0xc2368bb738c361b6 0xf5bcdfff30c3e1ff

def z1053 : W := mkw 0x844c102dfda27de4 0x1eef76ffff007fc0

def z1054 : W := mkw 0x01e1865b40f42a38 0x18ce6dbfc0fc7e38

def z1055 : W := mkw 0x000001fdfc002800 0x1ecf66bfff007e00

def z1056 : W := mkw 0x000981fdfd007cc0 0x1eef76ffff007fc0

def z1057 : W := mkw 0xa444002083acd76d 0xeffbffe0ffffffff

def z1058 : W := mkw 0xcaaaaabf74d369b6 0x1004001f00000000

def z1059 : W := mkw 0x280879843f0b8441 0x070182003f038000

def z1060 : W := mkw 0x68882003025daa9b 0xe110890000ff803f

def z1061 : W := mkw 0x68806e02025d821b 0xe110890000ff803f

def z1062 : W := mkw 0x20080004170884c1 0xe73192403f0381c7

def z1063 : W := mkw 0x000280b020004100 0x0000000000000000

def z1064 : W := mkw 0x0000067ac2f88000 0x1f0f873fffff8000

def z1065 : W := mkw 0x00098079c5007c40 0x1acf64bfcf007e00

def z1066 : W := mkw 0x001d01fcfd005d40 0x1eef76ffff007fc0

def z1067 : W := mkw 0x00001efefafb8000 0x1f0f873fffff8000

def z1068 : W := mkw 0xc2207e0202fb8036 0xe110890000ff803f

def z1069 : W := mkw 0xe40410043b0b85c7 0xe73192403f0381c7

def z1070 : W := mkw 0x68802a0202df821b 0xe110890000ff803f

def z1071 : W := mkw 0x000001fcfc005000 0x1ecf66bfff007e00

def z1072 : W := mkw 0x6888200c57198cc3 0xe73192403f0381c7

def z1073 : W := mkw 0x85e5867bc0f47b3c 0x18ce6dbfc0fc7e38

def z1074 : W := mkw 0x01e1ee7bc0f57a38 0x18ce6dbfc0fc7e38

def z1075 : W := mkw 0xc2228a97104161b6 0xf5bcdfff30c3e1ff

def z1076 : W := mkw 0xea0a2004170985c7 0xe73192403f0381c7

def z1077 : W := mkw 0x68882009471caedb 0x0a432000cf3c1e00

def z1078 : W := mkw 0xaccc3028efbedf6d 0xeffbffe0ffffffff

def z1079 : W := mkw 0xc3e1867bc0f47a3e 0xf8de6dbfc0fc7e3f

def z1080 : W := mkw 0x0000200202598000 0x0100810000ff8000

def z1081 : W := mkw 0x0017a1fefe59d100 0x1f0f873fffff8000

def z1082 : W := mkw 0x00005ff6b8e30000 0x150c873f30c38000

def z1083 : W := mkw 0x0080000a40540a08 0x184e253fc0fc1e00

def z1084 : W := mkw 0x00006ffe76db8000 0x1f0f873fffff8000

def z1085 : W := mkw 0x01e1807bc0547a38 0x18ce6dbfc0fc7e38

def z1086 : W := mkw 0x01df85fdfd347fc8 0x1eef76ffff3c7fc0

def z1087 : W := mkw 0xa57797f0abaed76d 0xeffbffe0ffffffff

def z1088 : W := mkw 0x68a8800101046efb 0xe0f078c000007fff

def z1089 : W := mkw 0x68882009471caedb 0xeaf378c0cf3c7fff

def z1090 : W := mkw 0xa440102083aed66d 0xeffbffe0ffffffff

def z1091 : W := mkw 0x00a0800b40546a38 0x18ce6dbfc0fc7e38

def z1092 : W := mkw 0xa40610843b0a85c5 0xe73192403f0381c7

def z1093 : W := mkw 0x6888000101042edb 0xe5f8ffe030c3ffff

def z1094 : W := mkw 0xc23f8bfdfd827df6 0xfeff7effff007fff

def z1095 : W := mkw 0x4880200e56598012 0x1f0f873fffff8000

def z1096 : W := mkw 0xa4040000030c874d 0xeffbffe0ffffffff

def z1097 : W := mkw 0x001f01cdfd003dc0 0x1eef76ffff007fc0

def z1098 : W := mkw 0x68087ffefffb84c3 0xff3f977fffff81c7

def z1099 : W := mkw 0x28992148471c8e49 0x0a432000cf3c1e00

def z1100 : W := mkw 0x489ba00f54512892 0x1004001f00000000

def z1101 : W := mkw 0x00007800020b8000 0x0100800000038000

def z1102 : W := mkw 0x0000200a46588000 0x1a0f053fcffc0000

def z1103 : W := mkw 0x0177fffefefbd120 0x1f0f873fffff8000

def z1104 : W := mkw 0x04447ffefefb9000 0x1f0f873fffff8000

def z1105 : W := mkw 0x401f81fffd417dd2 0xffffffffffc3ffff

def z1106 : W := mkw 0xa44000000004022d 0xe01008000000003f

def z1107 : W := mkw 0x001f85fdfd307dc0 0x1eef76ffff3c7fc0

def z1108 : W := mkw 0xa4001000030e864d 0xeffbffe0ffffffff

def z1109 : W := mkw 0xa457dff0abaed76d 0xeffbffe0ffffffff

def z1110 : W := mkw 0xe67f800101047fff 0xe0f078c000007fff

def z1111 : W := mkw 0x6080000f535daedb 0xffffffffffffffff

def z1112 : W := mkw 0xc2229ab7b8e361b6 0xf5bcdfff30c3e1ff

def z1113 : W := mkw 0xa41f91fdff0afdc5 0xfffff6ffff03ffc7

def z1114 : W := mkw 0x001f91fdffaafdc0 0x1feff7ffffffffc0

def z1115 : W := mkw 0xa44459a0abaed76d 0xeffbffe0ffffffff

def z1116 : W := mkw 0x85f797fbe8f67b3c 0x18ce6dbfc0fc7e38

def z1117 : W := mkw 0x0080065b40542a18 0x18ce6dbfc0fc7e38

def z1118 : W := mkw 0x00007ffefefbc100 0x1fafd7ffffffe1c0

def z1119 : W := mkw 0x0019014d55002cc0 0x1eef76ffff007fc0

def z1120 : W := mkw 0x82378bf0a8825124 0x0000000000000000

def z1121 : W := mkw 0x001d8159cd003c40 0x1a47201fcf001e00

def z1122 : W := mkw 0x281e21843f0885c1 0x062112403f0001c0

def z1123 : W := mkw 0x402282b730c161b2 0xf5bcdfff30c3e1ff

def z1124 : W := mkw 0x801f81fdfd027dc4 0xfffff6ffff03ffc7

def z1125 : W := mkw 0x0000202efe598000 0x1f0f873fffff8000

def z1126 : W := mkw 0xc3e3867be0f67bbe 0xfdfefffff0ffffff

def z1127 : W := mkw 0x0080044bc0742a18 0x18ce6dbfc0fc7e38

def z1128 : W := mkw 0x83e38efbe0f67b3c 0xfdfefffff0ffffff

def z1129 : W := mkw 0xe440100202ef823f 0xe110890000ff803f

def z1130 : W := mkw 0x68882004170d86db 0xe7319a403f0381ff

def z1131 : W := mkw 0x0000000610410000 0xf5bcdfff30c3e1ff

def z1132 : W := mkw 0x68007ffefefb8003 0xff1f873fffff8007

def z1133 : W := mkw 0x69e8260f57fdaefb 0xffffffffffffffff

def z1134 : W := mkw 0x0000223e56d98000 0x1f0f873fffff8000

def z1135 : W := mkw 0x009f800101047fd8 0x00e078c000007ff8

def z1136 : W := mkw 0x84441670a8a25124 0x0000000000000000

def z1137 : W := mkw 0x01e1867bc0f43a18 0x184e253fc0fc1e00

def z1138 : W := mkw 0x84649230a8a25124 0x0000000000000000

def z1139 : W := mkw 0x00000ffefcf30000 0x1f0f873fffff8000

def z1140 : W := mkw 0xe7e01e0202ff823f 0xe110890000ff803f

def z1141 : W := mkw 0xecc07e0202ff823f 0xe110890000ff803f

def z1142 : W := mkw 0x49e9a67fd4f178b2 0x1004001f00000000

def z1143 : W := mkw 0x20800008431c8e49 0x0a432000cf3c1e00

def z1144 : W := mkw 0xa5c51468ebbedf6d 0xeffbffe0ffffffff

def z1145 : W := mkw 0xc222823300c061b6 0xf0bc5dff00c061ff

def z1146 : W := mkw 0x0000102aeafa8000 0x1f0f873fffff8000

def z1147 : W := mkw 0x80208ab730c36134 0xf5bcdfff30c3e1ff

def z1148 : W := mkw 0x689f81f1a9047fdb 0xe0f078c000007fff

def z1149 : W := mkw 0x01e0863380f47238 0x18ce6dbfc0fc7e38

def z1150 : W := mkw 0xc2228ab7b0e361b6 0xfdbedffff0ffe1ff

def z1151 : W := mkw 0x0000200c56188000 0x1e0f063fff3c0000

def z1152 : W := mkw 0x00048031a9007540 0x1eef76ffff007fc0

def z1153 : W := mkw 0xa4440020ab0cd76d 0xeffbffe0ffffffff

def z1154 : W := mkw 0x20040000030cd749 0xeffbffe0ffffffff

def z1155 : W := mkw 0x0000200e54510000 0x1004001f00000000

def z1156 : W := mkw 0xc222aabf76dbe1b6 0xffbfdfffffffe1ff

def z1157 : W := mkw 0x001d000d55003cc0 0x1eef76ffff007fc0

def z1158 : W := mkw 0xeeee800101047fff 0xe0f078c000007fff

def z1159 : W := mkw 0x24451048cb2c9e49 0x0a432000cf3c1e00

def z1160 : W := mkw 0x4888654f54512892 0x1004001f00000000

def z1161 : W := mkw 0x00006ffefcf10000 0x1e0f073ffffc0000

def z1162 : W := mkw 0x4020020710c120b2 0xf5bcdfff30c3e1ff

def z1163 : W := mkw 0xeee03a0202ff823f 0xe110890000ff803f

def z1164 : W := mkw 0x01c1847bc0747a18 0x18ce6dbfc0fc7e38

def z1165 : W := mkw 0x6880000b40542a1b 0xf8de6dbfc0fc7e3f

def z1166 : W := mkw 0x68082004170984c3 0x020100000f000000

def z1167 : W := mkw 0x001c010d5d002cc0 0x1eef76ffff007fc0

def z1168 : W := mkw 0x200400008b0c9649 0xeffbffe0ffffffff

def z1169 : W := mkw 0x20080008470c8e49 0x0a432000cf3c1e00

def z1170 : W := mkw 0xea822886325f839f 0xe5309b4030ff81ff

def z1171 : W := mkw 0x82027ffefefb8104 0x1f0f873fffff8000

def z1172 : W := mkw 0x84441020aaaad124 0x0f0b8720ffff8000

def z1173 : W := mkw 0x41e1867fd0f57aba 0xfdfefffff0ffffff

def z1174 : W := mkw 0x42027ffefefb8082 0x1f0f873fffff8000

def z1175 : W := mkw 0x68807ffefeff821b 0xff1f8f3fffff803f

def z1176 : W := mkw 0x0888200844100800 0x0000000000000000

def z1177 : W := mkw 0x00082004170984c0 0x072192403f0381c0

def z1178 : W := mkw 0xc20279843e0b8186 0xe73192403f0381c7

def z1179 : W := mkw 0x001ffff4bfabd5c0 0x072192403f0381c0

def z1180 : W := mkw 0xa4445e20abaed76d 0xeffbffe0ffffffff

def z1181 : W := mkw 0x00207ffefefb8030 0x1f0f8f3fffff8038

def z1182 : W := mkw 0x857797f0a8a25124 0x0000000000000000

def z1183 : W := mkw 0x4888000100002892 0x0000000000000000

def z1184 : W := mkw 0x045f91fdfd207dc0 0x1eef76ffff007fc0

def z1185 : W := mkw 0xa440160202fe822d 0xe110890000ff803f

def z1186 : W := mkw 0x001e01adfd007dc0 0x1eef76ffff007fc0

def z1187 : W := mkw 0x00007bb6beeb8000 0x1f0f873fffff8000

def z1188 : W := mkw 0x8222fffefefbc124 0xffbfdfffffffe1ff

def z1189 : W := mkw 0x28883008cf3c8e49 0x0a432000cf3c1e00

def z1190 : W := mkw 0x01a0060b40542a18 0x18ce6dbfc0fc7e38

def z1191 : W := mkw 0x00040078e9005540 0x1eef76ffff007fc0

def z1192 : W := mkw 0x0081805b40542a18 0x18ce6dbfc0fc7e38

def z1193 : W := mkw 0x481fa1fdfd017dc2 0x1eef76ffff007fc0

def z1194 : W := mkw 0xa5e59021abaeff7d 0xeffbffe0ffffffff

def z1195 : W := mkw 0x000020be76598000 0x1f0f873fffff8000

def z1196 : W := mkw 0x2000100003ae8649 0xeffbffe0ffffffff

def z1197 : W := mkw 0x00001078eaaa8000 0x1f0f873fffff8000

def z1198 : W := mkw 0x009f81fffd547fd8 0x1eef7ffffffc7ff8

def z1199 : W := mkw 0x01c1000b40543a18 0x18ce6dbfc0fc7e38

def z1200 : W := mkw 0xede0360202ff823f 0xe110890000ff803f

def z1201 : W := mkw 0x48882a9f54512892 0x1004001f00000000

def z1202 : W := mkw 0x4aa82a0f54512892 0x1004001f00000000

def z1203 : W := mkw 0x01e0067bc0f42a38 0x18ce6dbfc0fc7e38

def z1204 : W := mkw 0x4888265f54512892 0x1004001f00000000

def z1205 : W := mkw 0x48a8a21f54512892 0x1004001f00000000

def z1206 : W := mkw 0x8565dff0a8a25124 0x0000000000000000

def z1207 : W := mkw 0x85e5967be8f67b3c 0xfdfefffff0ffffff

def z1208 : W := mkw 0x8000002320c26134 0xf5bcdfff30c3e1ff

def z1209 : W := mkw 0x00002efef6fb8000 0x1f0f873fffff8000

def z1210 : W := mkw 0x01f9877bc4f47a38 0x18ce6dbfc0fc7e38

def z1211 : W := mkw 0x0000067ac0f40208 0x18ce6dbfc0fc7e38

def z1212 : W := mkw 0xeaaa8ab121866fff 0xe0f078c000007fff

def z1213 : W := mkw 0x01e1823380e47a38 0x18ce6dbfc0fc7e38

def z1214 : W := mkw 0x240410000b088441 0x020100000f000000

def z1215 : W := mkw 0x68c8000101047efb 0xe0f078c000007fff

def z1216 : W := mkw 0x4161867790e170b2 0xf5bcdfff30c3e1ff

def z1217 : W := mkw 0x00000ab630c30000 0xf5bcdfff30c3e1ff

def z1218 : W := mkw 0x82a28abb60d66b3c 0x18ce6dbfc0fc7e38

def z1219 : W := mkw 0x68c0200202fd823b 0xe110890000ff803f

def z1220 : W := mkw 0x4088000f55552eda 0xffffffffffffffff

def z1221 : W := mkw 0x0000260e56f98000 0x1f0f873fffff8000

def z1222 : W := mkw 0xc3e00e0200f7023e 0xe110890000ff803f

def z1223 : W := mkw 0x00007e7ed6fb8000 0x1f0f873fffff8000

def z1224 : W := mkw 0x6a8a288f575daedb 0xffffffffffffffff

def z1225 : W := mkw 0xc363dff7b8e371b6 0xf5bcdfff30c3e1ff

def z1226 : W := mkw 0xe6629ab732efe3bf 0xf5bcdfff30ffe1ff

def z1227 : W := mkw 0x0000775ace788000 0x1a07001fcf3c0000

def z1228 : W := mkw 0x68886e0f575daedb 0xffffffffffffffff

def z1229 : W := mkw 0xc0000ab730c361b6 0xf5bcdfff30c3e1ff

def z1230 : W := mkw 0x20000020830cd649 0xeffbffe0ffffffff

def z1231 : W := mkw 0xea2aaab4378bc5e7 0xe73192403f0381c7

def z1232 : W := mkw 0x69ff800101047ffb 0xe0f078c000007fff

def z1233 : W := mkw 0x4808200714412092 0xf5bcdfff30c3e1ff

def z1234 : W := mkw 0x24407e0202ff8209 0x0100810000ff8000

def z1235 : W := mkw 0x20440020abacd769 0xeffbffe0ffffffff

def z1236 : W := mkw 0x68882006175984d3 0xe73192403f0381c7

def z1237 : W := mkw 0x0020823300c06030 0xf5bcdfff30c3e1ff

def z1238 : W := mkw 0x400000b730412092 0xf5bcdfff30c3e1ff

def z1239 : W := mkw 0x00197ffefefb8800 0x1f0f873fffff8000

def z1240 : W := mkw 0xc2228ef7b0e361b6 0xf5bcdfff30c3e1ff

def z1241 : W := mkw 0x001fd9fdfd027dc0 0x1eef76ffff007fc0

def z1242 : W := mkw 0x01f7867bc0f47b38 0x18ce6dbfc0fc7e38

def z1243 : W := mkw 0x8666dff0a8a25124 0x0000000000000000

def z1244 : W := mkw 0x001d01fdfd003cc0 0x1eef76ffff007fc0

def z1245 : W := mkw 0x28807e0202ff8209 0x0100810000ff8000

def z1246 : W := mkw 0xe880200202df823f 0xe110890000ff803f

def z1247 : W := mkw 0xc222823710c161b6 0xf5bcdfff30c3e1ff

def z1248 : W := mkw 0xcaaaaabf74d369b6 0xf5bcdfff30c3e1ff

def z1249 : W := mkw 0xeaa2aab222dfc33f 0xe110890000ff803f

def z1250 : W := mkw 0xecc8000101042eff 0xe0f078c000007fff

def z1251 : W := mkw 0xeded800101047fff 0xe0f078c000007fff

def z1252 : W := mkw 0x000a008d75002dc0 0x1eef76ffff007fc0

def z1253 : W := mkw 0x00018079e8007800 0x1ecf66bfff007e00

def z1254 : W := mkw 0x6888000d570caedb 0xffffffffffffffff

def z1255 : W := mkw 0x0008000d55002cc0 0x1a47201fcf001e00

def z1256 : W := mkw 0x000075dcde388000 0x1a07001fcf3c0000

def z1257 : W := mkw 0x0000000a40540208 0x18ce6dbfc0fc7e38

def z1258 : W := mkw 0xa40418843b0b8545 0xe73192403f0381c7

def z1259 : W := mkw 0x00005ff0aaaa8000 0x0f0b8720ffff8000

def z1260 : W := mkw 0x688821ffff5daedb 0xffffffffffffffff

def z1261 : W := mkw 0x001f8079e9007dc0 0x1eef76ffff007fc0

def z1262 : W := mkw 0x86669ab3a8e6733c 0x18ce6dbfc0fc7e38

def z1263 : W := mkw 0x80028ab730c361a4 0xf5bcdfff30c3e1ff

def z1264 : W := mkw 0xa460120202ee823d 0xe110890000ff803f

def z1265 : W := mkw 0x0001067ac0f01800 0x184e253fc0fc1e00

def z1266 : W := mkw 0xe6668ab731c777ff 0xf5fcffff30c3ffff

def z1267 : W := mkw 0x84459070a8a25124 0x0000000000000000

def z1268 : W := mkw 0x01e1877bccf47a38 0x1acf6dbfcffc7e38

def z1269 : W := mkw 0xc2020ab730c32196 0xf5bcdfff30c3e1ff

def z1270 : W := mkw 0x42200a0710412092 0xf5bcdfff30c3e1ff

def z1271 : W := mkw 0x20000020038cc669 0xeffbffe0ffffffff

def z1272 : W := mkw 0x60000002024d821b 0xe110890000ff803f

def z1273 : W := mkw 0x003f83fdfd807de0 0x1eef76ffff007fc0

def z1274 : W := mkw 0x01a1867bc0547a18 0x18ce6dbfc0fc7e38

def z1275 : W := mkw 0x00007fde56fb8000 0x1f0f873fffff8000

def z1276 : W := mkw 0x43e18e7bc0f57a3a 0x18ce6dbfc0fc7e38

def z1277 : W := mkw 0x0121865000000000 0x0000000000000000

def z1278 : W := mkw 0xa666dff0abaed76d 0xeffbffe0ffffffff

def z1279 : W := mkw 0x001381d000000000 0x0000000000000000

def z1280 : W := mkw 0x0000740e56798000 0x1f0f873fffff8000

def z1281 : W := mkw 0x68882006175d86db 0xe7319b403fff81ff

def z1282 : W := mkw 0x0008002dfd002cc0 0x1eef76ffff007fc0

def z1283 : W := mkw 0xecc02002025d823f 0xe110890000ff803f

def z1284 : W := mkw 0x801f81fdfd827de4 0x1eef76ffff007fc0

def z1285 : W := mkw 0xc2a00a0b40d72a3e 0xf9deedbfc0fffe3f

def z1286 : W := mkw 0x001f89fdfd037dc0 0x1feff6ffff03ffc0

def z1287 : W := mkw 0x001fcffdfd007dc0 0x1eef76ffff007fc0

def z1288 : W := mkw 0x00818079c0147a08 0x18ce64bfc03c7e00

def z1289 : W := mkw 0x001b800d55002cc0 0x1eef76ffff007fc0

def z1290 : W := mkw 0x844411f0a8a25124 0x0000000000000000

def z1291 : W := mkw 0x0222fffefefb8000 0x1f0f873fffff8000

def z1292 : W := mkw 0xa0040020ab8ed76d 0xeffbffe0ffffffff

def z1293 : W := mkw 0x00c0000b40547a38 0x18ce6dbfc0fc7e38

def z1294 : W := mkw 0x001ff5fdff38fdc0 0x1eef76ffff3c7fc0

def z1295 : W := mkw 0x4aaaefdf54512892 0x1004001f00000000

def z1296 : W := mkw 0x01e1863300f47a38 0x10cc6dbf00fc7e38

def z1297 : W := mkw 0x0000000940042a08 0x18ce6dbfc0fc7e38

def z1298 : W := mkw 0x423f81fdfd007dd2 0x1eef76ffff007fc0

def z1299 : W := mkw 0xc0000007104161b6 0xf5bcdfff30c3e1ff

def z1300 : W := mkw 0xc2220a8630c301b6 0xe5309b4030c381ff

def z1301 : W := mkw 0x00802002025d8218 0x0100890000ff8038

def z1302 : W := mkw 0xc21f81fdfd007dc6 0xfeff76ffff007fc7

def z1303 : W := mkw 0x0000300ede798000 0x1f0f873fffff8000

def z1304 : W := mkw 0x200010002b0e8649 0xeffbffe0ffffffff

def z1305 : W := mkw 0x2888200b475cae59 0xffffffffffffffff

def z1306 : W := mkw 0x49a8260f54512892 0x1004001f00000000

def z1307 : W := mkw 0x0080007bc0542a18 0x18ce6dbfc0fc7e38

def z1308 : W := mkw 0x01e1f77bcefcfa38 0x1acf6dbfcffc7e38

def z1309 : W := mkw 0x80007ffefefb8104 0xff3f977fffff81c7

def z1310 : W := mkw 0x023f8bfdfd007dc0 0x1eef76ffff007fc0

def z1311 : W := mkw 0x0169867dd5a07ce0 0x1eef76ffff007fc0

def z1312 : W := mkw 0xea2aaab737cbe5f7 0xf7bddfff3fc3e1ff

def z1313 : W := mkw 0xeaa07e0202ff823f 0xe110890000ff803f

def z1314 : W := mkw 0x689ba00f575daedb 0xffffffffffffffff

def z1315 : W := mkw 0xa44290b532aee3ad 0xf5bcdfff30ffe1ff

def z1316 : W := mkw 0x8000803120826124 0xf5bcdfff30c3e1ff

def z1317 : W := mkw 0xc2200ab630c30036 0xf51c8f3f30c3803f

def z1318 : W := mkw 0x489f81fdfd007dd2 0x1eef76ffff007fc0

def z1319 : W := mkw 0xc222dbb738c361b6 0xf5bcdfff30c3e1ff

def z1320 : W := mkw 0x01e1fff2aaffd238 0x0100890000ff8038

def z1321 : W := mkw 0xea8a088531072fdf 0xe5f0fac03003ffff

def z1322 : W := mkw 0x00018079c0a07800 0x18ce65bfc0fc7e00

def z1323 : W := mkw 0x001f81fdfd827dc0 0x1feff7ffffc3ffc0

def z1324 : W := mkw 0x0000000510002080 0xf5bcdfff30c3e1ff

def z1325 : W := mkw 0x6800200e56598003 0xff1f873fffff8007

def z1326 : W := mkw 0x6888200515052edb 0xe0f078c000007fff

def z1327 : W := mkw 0x01c1065ac0741a08 0x1846201fc03c1e00

def z1328 : W := mkw 0x01e18079c0a47a38 0x18ce6dbfc0fc7e38

def z1329 : W := mkw 0x8440100000a20024 0x0000000000000000

def z1330 : W := mkw 0xa4400000030c866d 0xeffbffe0ffffffff

def z1331 : W := mkw 0x0004002cfd005540 0x1eef76ffff007fc0

def z1332 : W := mkw 0x01e1865bc0747a38 0x18c6689fc03c7e38

def z1333 : W := mkw 0xc202000710412196 0xf5bcdfff30c3e1ff

def z1334 : W := mkw 0x001b81dd55002cc0 0x1a47201fcf001e00

def z1335 : W := mkw 0xc6668ab730c371b6 0xf5bcdfff30c3e1ff

def z1336 : W := mkw 0x289c21084f1c8e49 0x0a432000cf3c1e00

def z1337 : W := mkw 0x0008000945002c40 0x1acf64bfcf007e00

def z1338 : W := mkw 0x0000067ed4f00000 0x1e0f073ffffc0000

def z1339 : W := mkw 0xc2200ab630c34136 0xf5bcdfff30c3e1ff

def z1340 : W := mkw 0x0000200e56598000 0x1a07001fcf3c0000

def z1341 : W := mkw 0xa5e07e0202ff823d 0xe110890000ff803f

def z1342 : W := mkw 0x689a218f575daedb 0xffffffffffffffff

def z1343 : W := mkw 0x488821df54512892 0x1004001f00000000

def z1344 : W := mkw 0xa41e79843f0b85c5 0xe73192403f0381c7

def z1345 : W := mkw 0x0080000b40542a18 0xfdfefffff0ffffff

def z1346 : W := mkw 0x2000000a435c8649 0xffffffffffffffff

def z1347 : W := mkw 0x24441020abae9649 0xeffbffe0ffffffff

def z1348 : W := mkw 0x0080023b40d42a18 0x18ce6dbfc0fc7e38

def z1349 : W := mkw 0x6808000d55002cc3 0xfeff76ffff007fc7

def z1350 : W := mkw 0xc2220a8730c321b6 0xf5bcdfff30c3e1ff

def z1351 : W := mkw 0x000079fcfeab8000 0x1f0f873fffff8000

def z1352 : W := mkw 0xc2228021208261b6 0xe5b8dfe030c3e1ff

def z1353 : W := mkw 0x0121fffefefb8000 0x1f0f873fffff8000

def z1354 : W := mkw 0x001a018d55002cc0 0x1eef76ffff007fc0

def z1355 : W := mkw 0xa4041020abae874d 0xeffbffe0ffffffff

def z1356 : W := mkw 0x000101fcfc001800 0x1e4f263fff001e00

def z1357 : W := mkw 0xc2228eb730f361b6 0xf5bcdfff30ffe1ff

def z1358 : W := mkw 0xe8082024378bc5e7 0xe7b9dfe03fc3e1ff

def z1359 : W := mkw 0x000c000d55007dc0 0x1eef76ffff007fc0

def z1360 : W := mkw 0x00018479c0307800 0x18ce64bfc03c7e00

def z1361 : W := mkw 0x01e3867bc0f47bb8 0x18ee7dffc0fc7ff8

def z1362 : W := mkw 0x0444100088201000 0x0000000000000000

def z1363 : W := mkw 0x001f01fcfd001dc0 0x1e6f367fff001fc0

def z1364 : W := mkw 0xea082804170b84c7 0xe73192403f0381c7

def z1365 : W := mkw 0x6888698f575daedb 0xffffffffffffffff

def z1366 : W := mkw 0x6008000f574daedb 0xffffffffffffffff

def z1367 : W := mkw 0x000011fcfe288000 0x1e0f063fff3c0000

def z1368 : W := mkw 0x001b81fdfd002cc0 0x1eef76ffff007fc0

def z1369 : W := mkw 0x28887ffeffff8e49 0x1f4fa73fffff9e00

def z1370 : W := mkw 0xc20a088d75032dc6 0xfffff6ffff03ffc7

def z1371 : W := mkw 0x019f85fdfd107dc0 0x1eef76ffff007fc0

def z1372 : W := mkw 0xa565dff0abaed76d 0xeffbffe0ffffffff

def z1373 : W := mkw 0x001e7ffefffb85c0 0x1f2f977fffff81c0

def z1374 : W := mkw 0xeaaaa00f575defff 0xffffffffffffffff

def z1375 : W := mkw 0x48887ffffcf32892 0x1004001f00000000

def z1376 : W := mkw 0x0888200d55102cc0 0x1eef76ffff007fc0

def z1377 : W := mkw 0x6a0a2884170984c3 0xe73192403f0381c7

def z1378 : W := mkw 0xc2228a9710c361b6 0xf1b4d9df00c3e1ff

def z1379 : W := mkw 0x0000067080a00000 0x0000000000000000

def z1380 : W := mkw 0x000800bd75002cc0 0x1eef76ffff007fc0

def z1381 : W := mkw 0x43a3efdf54512892 0x1004001f00000000

def z1382 : W := mkw 0xeccc1021a9a67fff 0xe0f078c000007fff

def z1383 : W := mkw 0x84445ffae8f6532c 0x18ce6dbfc0fc7e38

def z1384 : W := mkw 0xa4447568efbed76d 0xeffbffe0ffffffff

def z1385 : W := mkw 0xc2200a2220c34136 0xe5b8dfe030c3e1ff

def z1386 : W := mkw 0x00407e0202ff8228 0x0100890000ff8038

def z1387 : W := mkw 0x0000000612498000 0x1f0f873fffff8000

def z1388 : W := mkw 0x01e1064bc0f43a38 0x18ce6dbfc0fc7e38

def z1389 : W := mkw 0xea802802025f821f 0xe110890000ff803f

def z1390 : W := mkw 0x20400000030cd669 0xeffbffe0ffffffff

def z1391 : W := mkw 0x6897a1f2aa5dd31b 0xe110890000ff803f

def z1392 : W := mkw 0x01e1967be8f67a38 0x18ce6dbfc0fc7e38

def z1393 : W := mkw 0x86669ab5b9a275e4 0x1eef76ffff007fc0

def z1394 : W := mkw 0xe61e19843f0b85c7 0xe73192403f0381c7

def z1395 : W := mkw 0x82228ab5308261a4 0x14ac56ff300061c0

def z1396 : W := mkw 0x0000267ac6f88000 0x1a0f053fcffc0000

def z1397 : W := mkw 0x80041020abaad564 0xeffbffe0ffffffff

def z1398 : W := mkw 0x6888200301552edb 0xe0f078c000007fff

def z1399 : W := mkw 0x00058079c9007c40 0x1acf64bfcf007e00

def z1400 : W := mkw 0x00a0821b40542a18 0x18ce6dbfc0fc7e38

def z1401 : W := mkw 0x001f87fdfda07dc0 0x1eef76ffff007fc0

def z1402 : W := mkw 0xa5e5867bc1f47f7d 0xf8fe7dffc0fc7fff

def z1403 : W := mkw 0xa45f91f1a9a67fed 0xe0f078c000007fff

def z1404 : W := mkw 0x001d8179ed007d40 0x1eef76ffff007fc0

def z1405 : W := mkw 0x001ff9fdff0bfdc0 0x1feff6ffff03ffc0

def z1406 : W := mkw 0x001d01dcdd001c40 0x1a47201fcf001e00

def z1407 : W := mkw 0x015f85fdfd207dc0 0x1eef76ffff007fc0

def z1408 : W := mkw 0x689b800101042edb 0xe0f078c000007fff

def z1409 : W := mkw 0xec4c3024bfabd5e7 0xe73192403f0381c7

def z1410 : W := mkw 0x001e81b5bd0075c0 0x1eef76ffff007fc0

def z1411 : W := mkw 0x288871084f1c8e49 0x0a432000cf3c1e00

def z1412 : W := mkw 0x85659673a8e27134 0xf5bcdfff30c3e1ff

def z1413 : W := mkw 0xa5e59671a9a67f7d 0xe0f078c000007fff

def z1414 : W := mkw 0xc2238af7b0c371b6 0xf5bcdfff30c3e1ff

def z1415 : W := mkw 0x00007bbe7edb8000 0x1f0f873fffff8000

def z1416 : W := mkw 0x01e5867be9f47f78 0x1eef7ffffffc7ff8

def z1417 : W := mkw 0xc23f8bfdfd837de6 0xfffff6ffff03ffc7

def z1418 : W := mkw 0x8000023220c24124 0xf5bcdfff30c3e1ff

def z1419 : W := mkw 0x00007fde7efb8000 0x1705831f3fff8000

def z1420 : W := mkw 0x00e0823bc0f47a38 0x18ce6dbfc0fc7e38

def z1421 : W := mkw 0x00004fd000000000 0x0000000000000000

def z1422 : W := mkw 0x0000300e7e5b8000 0x1f0f873fffff8000

def z1423 : W := mkw 0x4000200e56598082 0xff3f977fffff81c7

def z1424 : W := mkw 0x8237dff0a8a25124 0x0000000000000000

def z1425 : W := mkw 0xeaa8000101042eff 0xe0f078c000007fff

def z1426 : W := mkw 0x01e1860b40f47a38 0x18ce6dbfc0fc7e38

def z1427 : W := mkw 0xc23a8bb734c361b6 0xf5bcdfff30c3e1ff

def z1428 : W := mkw 0x001d81fdfd007c40 0x1ecf66bfff007e00

def z1429 : W := mkw 0x01c0040b40742a18 0x18ce6dbfc0fc7e38

def z1430 : W := mkw 0xecc43022aaffd33f 0xe110890000ff803f

def z1431 : W := mkw 0x00007fdedefb8000 0x1b07811fcfff8000

def z1432 : W := mkw 0xa4468001010477ed 0xe0f078c000007fff

def z1433 : W := mkw 0x0888200e56598800 0x1f0f873fffff8000

def z1434 : W := mkw 0x001fe9fdfd017dc0 0x1eef76ffff007fc0

def z1435 : W := mkw 0x2ccc2008471c9e49 0x0a432000cf3c1e00

def z1436 : W := mkw 0x680820051709a4d3 0xe7b1dac03f03e1ff

def z1437 : W := mkw 0xebeb800101047fff 0xe0f078c000007fff

def z1438 : W := mkw 0x69a02602025d821b 0xe110890000ff803f

def z1439 : W := mkw 0x49a9a00f54512892 0x1004001f00000000

def z1440 : W := mkw 0x200010008b2c8649 0xeffbffe0ffffffff

def z1441 : W := mkw 0x4989244f54512892 0x1004001f00000000

def z1442 : W := mkw 0xa4579020abaed76d 0xeffbffe0ffffffff

def z1443 : W := mkw 0x01e0000000040238 0x0000080000000038

def z1444 : W := mkw 0x681e79843f0b85c3 0xe73192403f0381c7

def z1445 : W := mkw 0x000400b4b9005540 0x1eef76ffff007fc0

def z1446 : W := mkw 0xa445800101047f6d 0xe0f078c000007fff

def z1447 : W := mkw 0xc2228a3300c361b6 0xf1bcddff00c3e1ff

def z1448 : W := mkw 0xa444167aebfed76d 0xffffffffffffffff

def z1449 : W := mkw 0xe64618a4bbafd7ef 0xeffbffe0ffffffff

def z1450 : W := mkw 0x01a1867bc0f42a18 0x18ce6dbfc0fc7e38

def z1451 : W := mkw 0x0088000101042ed8 0x00e078c000007ff8

def z1452 : W := mkw 0x68882002035d86db 0xe130994000ff81ff

def z1453 : W := mkw 0x4880200b40552a1a 0x18ce6dbfc0fc7e38

def z1454 : W := mkw 0x0001807bc0507800 0x18ce65bfc0fc7e00

def z1455 : W := mkw 0xc3628eb730e361b6 0xf5bcdfff30c3e1ff

def z1456 : W := mkw 0x68882006165d829b 0xe110890000ff803f

def z1457 : W := mkw 0x001e01fcfd0055c0 0x1eef76ffff007fc0

def z1458 : W := mkw 0x00006ffefe598000 0x1f0f873fffff8000

def z1459 : W := mkw 0x000581fdfd007d40 0x1eef76ffff007fc0

def z1460 : W := mkw 0x0000200e56598000 0xffbfdfffffffe1ff

def z1461 : W := mkw 0xec1e31843f0b85c7 0xe73192403f0381c7

def z1462 : W := mkw 0x00007ffefefbd000 0x1fcfe7bffffffe00

def z1463 : W := mkw 0x0009800d55007cc0 0x1eef76ffff007fc0

def z1464 : W := mkw 0x40005ff7b8e32092 0xf5bcdfff30c3e1ff

def z1465 : W := mkw 0xec0c79843f0b85c7 0xe73192403f0381c7

def z1466 : W := mkw 0x68807ff2aaff821b 0xe110890000ff803f

def z1467 : W := mkw 0x009781fbe8547b18 0x18ce6dbfc0fc7e38

def z1468 : W := mkw 0x000c01fdfd007dc0 0x1eef76ffff007fc0

def z1469 : W := mkw 0x4899214f54512892 0x1004001f00000000

def z1470 : W := mkw 0x40208007104160b2 0xf5bcdfff30c3e1ff

def z1471 : W := mkw 0x6c0c30041f0984c3 0xe73192403f0381c7

def z1472 : W := mkw 0xeaa02002025d823f 0xe110890000ff803f

def z1473 : W := mkw 0x00400078c0a45228 0x18ce6dbfc0fc7e38

def z1474 : W := mkw 0x02228a9000000000 0x0000000000000000

def z1475 : W := mkw 0x4aaaa00f54512892 0x1004001f00000000

def z1476 : W := mkw 0x0000265e56598000 0x1f0f873fffff8000

def z1477 : W := mkw 0x0061827bc0e47a38 0x18ce6dbfc0fc7e38

def z1478 : W := mkw 0x00c0000b40f42a38 0x18ce6dbfc0fc7e38

def z1479 : W := mkw 0x003f81fdfd007df0 0x1eef7effff007ff8

def z1480 : W := mkw 0x2ccc7548cf3c9e49 0x0a432000cf3c1e00

def z1481 : W := mkw 0xc6629ab730e361b6 0xf5bcdfff30c3e1ff

def z1482 : W := mkw 0x000879843f0b84c0 0x072192403f0381c0

def z1483 : W := mkw 0x4000002730c32092 0xf5bcdfff30c3e1ff

def z1484 : W := mkw 0x00440020a9a45768 0x0eeb7fe0fffc7ff8

def z1485 : W := mkw 0xc000000710c320b6 0xf5bcdfff30c3e1ff

def z1486 : W := mkw 0x28882148cf1c8e49 0x0a432000cf3c1e00

def z1487 : W := mkw 0x005f81fdfda47fe8 0x1eef7ffffffc7ff8

def z1488 : W := mkw 0x0020fffefefbc020 0x1f0f873fffff8000

def z1489 : W := mkw 0x0161a67ed6f9d020 0x1f0f873fffff8000

def z1490 : W := mkw 0x83f78ffbe8f67b3c 0x18ce6dbfc0fc7e38

def z1491 : W := mkw 0xc2208a3300c36036 0xf19ccdbf00c3e03f

def z1492 : W := mkw 0x001f81fdfd807de0 0x1eef7fffffc07ff8

def z1493 : W := mkw 0x83e3867bc0f47b3c 0x18ce6dbfc0fc7e38

def z1494 : W := mkw 0x6ccc000101043edb 0xe0f078c000007fff

def z1495 : W := mkw 0x00007f8e7efb8000 0x1f0f873fffff8000

def z1496 : W := mkw 0x000001fcfca00000 0x1e0f073ffffc0000

def z1497 : W := mkw 0x00085ffdfda22cc0 0x1eef76ffff007fc0

def z1498 : W := mkw 0x00007fdefe7b8000 0x1f07821fff3f8000

def z1499 : W := mkw 0x6888000b435caedb 0xffffffffffffffff

def z1500 : W := mkw 0x81e1867bc0f67a3c 0xf9deedbfc0fffe3f

def z1501 : W := mkw 0xc3e38e7bc0f77bbe 0xf9fefdffc0ffffff

def z1502 : W := mkw 0xa4440020238ed76d 0xeffbffe0ffffffff

def z1503 : W := mkw 0x001f80b5b9007dc0 0x1eef76ffff007fc0

def z1504 : W := mkw 0x245f800101047fc9 0x00e070c000007fc0

def z1505 : W := mkw 0xc2240a22a9c35576 0xeffbffe0ffc3ffff

def z1506 : W := mkw 0x489fa1fffd517dd2 0x1eef76ffff007fc0

def z1507 : W := mkw 0x001d817ddd007cc0 0x1eef76ffff007fc0

def z1508 : W := mkw 0x289f800101047fc9 0x00e070c000007fc0

def z1509 : W := mkw 0xe6669ab4bbabd5e7 0xe73192403f0381c7

def z1510 : W := mkw 0xc2628ab7b0e773be 0xfdfefffff0ffffff

def z1511 : W := mkw 0x001b81fdfc007880 0x1ecf66bfff007e00

def z1512 : W := mkw 0x0081004bc0543a18 0x18ce6dbfc0fc7e38

def z1513 : W := mkw 0x01ff81fdfd047ff8 0x1eef7effff007ff8

def z1514 : W := mkw 0x68807802025f821b 0xe110890000ff803f

def z1515 : W := mkw 0x423befdf54512892 0x1004001f00000000

def z1516 : W := mkw 0x000a800d55006dc0 0x1eef76ffff007fc0

def z1517 : W := mkw 0x823f81fdfd007de4 0x1eef76ffff007fc0

def z1518 : W := mkw 0x0000000d54002800 0x1ecf66bfff007e00

def z1519 : W := mkw 0x001fe5fdfd107dc0 0x1eef76ffff007fc0

def z1520 : W := mkw 0x845791f9e8a67b2c 0x18ce6dbfc0fc7e38

def z1521 : W := mkw 0x87679ef0a8a25124 0x0000000000000000

def z1522 : W := mkw 0x401781f7b8417192 0xf5bcdfff30c3e1ff

def z1523 : W := mkw 0x005f800101047fe8 0x00e078c000007ff8

def z1524 : W := mkw 0xe6669ab1a9a677ff 0xe0f078c000007fff

def z1525 : W := mkw 0x0000207ed6598000 0x1f0f873fffff8000

def z1526 : W := mkw 0xc2027ffefefbc1a6 0xffbfdfffffffe1ff

def z1527 : W := mkw 0x01dd0548cd341e48 0x0a432000cf3c1e00

def z1528 : W := mkw 0x68087ff4bfab84c3 0xe73192403f0381c7

def z1529 : W := mkw 0xa0001020abaec76d 0xeffbffe0ffffffff

def z1530 : W := mkw 0x01e1e77bc4f47a38 0x18ce6dbfc0fc7e38

def z1531 : W := mkw 0x0001807080005000 0x0000000000000000

def z1532 : W := mkw 0xc2228a97304361b6 0xf5b4dadf3003e1ff

def z1533 : W := mkw 0x60000001010426db 0xe0f078c000007fff

def z1534 : W := mkw 0xc3e38efbe0f67bbe 0xf8fe7dffc0fc7fff

def z1535 : W := mkw 0x680871041f0984c3 0xe73192403f0381c7

def z1536 : W := mkw 0x000381fdfc007980 0x1eef76ffff007fc0

def z1537 : W := mkw 0x69a8260f575daedb 0xffffffffffffffff

def z1538 : W := mkw 0xc2228bf7b8c361b6 0xf5bcdfff30c3e1ff

def z1539 : W := mkw 0x4080200f565daa9a 0xffffffffffffffff

def z1540 : W := mkw 0x2888000101042e59 0x00c0688000007e38

def z1541 : W := mkw 0x80440020a9a6576c 0xeffbffe0ffffffff

def z1542 : W := mkw 0x0081800b40547a18 0x18ce6dbfc0fc7e38

def z1543 : W := mkw 0x86779bf0a8a25124 0x0000000000000000

def z1544 : W := mkw 0x21c10448c33c9e49 0x0a432000cf3c1e00

def z1545 : W := mkw 0x0080067ac0f40a08 0x184e253fc0fc1e00

def z1546 : W := mkw 0x00a0867bc0f46a38 0x18ce6dbfc0fc7e38

def z1547 : W := mkw 0x83778ff0a8a25124 0x0000000000000000

def z1548 : W := mkw 0x83e3dffbe8f67b3c 0x18ce6dbfc0fc7e38

def z1549 : W := mkw 0x844690b0a8a25124 0x0000000000000000

def z1550 : W := mkw 0x85e1967bc0f67a3c 0x18ce6dbfc0fc7e38

def z1551 : W := mkw 0x01e1867bc0747a18 0x18ce64bfc03c7e00

def z1552 : W := mkw 0x60000004130984c3 0xe73192403f0381c7

def z1553 : W := mkw 0x01e0062bc0f47a38 0x18ce6dbfc0fc7e38

def z1554 : W := mkw 0xc2228a9730c321b6 0xf5349b5f30c381ff

def z1555 : W := mkw 0x289fa1f8ef1cdf49 0x0a432000cf3c1e00

def z1556 : W := mkw 0x01fb867bc0f47ab8 0x18ce6dbfc0fc7e38

def z1557 : W := mkw 0xc2020ab630c30186 0xf53c977f30c381c7

def z1558 : W := mkw 0x8444000000005124 0x0000000000000000

def z1559 : W := mkw 0x00001bfefeeb8000 0x1f0f873fffff8000

def z1560 : W := mkw 0x0080000940142a08 0x18ce64bfc03c7e00

def z1561 : W := mkw 0xc23f81fdfd827df6 0xffffffffffc3ffff

def z1562 : W := mkw 0x240410000b0c8649 0xeffbffe0ffffffff

def z1563 : W := mkw 0x25c57548cf3c9e49 0x0a432000cf3c1e00

def z1564 : W := mkw 0x017787fefcf05120 0x1e0f073ffffc0000

def z1565 : W := mkw 0x82207ffefefb8024 0x1f0f873fffff8000

def z1566 : W := mkw 0x0009805d55002cc0 0x1eef76ffff007fc0

def z1567 : W := mkw 0x80007ffefefbc124 0x1f0f873fffff8000

def z1568 : W := mkw 0x000021de56598000 0x1f0f873fffff8000

def z1569 : W := mkw 0x6cc03002027d821b 0xe110890000ff803f

def z1570 : W := mkw 0xe880202222dfc33f 0xe5b8dfe030ffe1ff

def z1571 : W := mkw 0x68087804170b84c3 0xe73192403f0381c7

def z1572 : W := mkw 0x001f81dddd007dc0 0x1ae770dfcf007fc0

def z1573 : W := mkw 0x4babaedf54512892 0x1004001f00000000

def z1574 : W := mkw 0x2000000c570c8649 0xffffffffffffffff

def z1575 : W := mkw 0x00a0020b40d42a38 0x18ce6dbfc0fc7e38

def z1576 : W := mkw 0xa42492332bcae575 0xf7bddfff3fc3e1ff

def z1577 : W := mkw 0x00040025b90075c0 0x1eef76ffff007fc0

def z1578 : W := mkw 0x28887408473c8e49 0x0a432000cf3c1e00

def z1579 : W := mkw 0xa45f91f8efaedf6d 0x0a432000cf3c1e00

def z1580 : W := mkw 0x24441020ab2cd749 0xeffbffe0ffffffff

def z1581 : W := mkw 0xc3ff8ffffdf77ffe 0xffffffffffffffff

def z1582 : W := mkw 0x000b80fdf5007dc0 0x1eef76ffff007fc0

def z1583 : W := mkw 0x2088000f575caed9 0xffffffffffffffff

def z1584 : W := mkw 0x01e187fbe8f47a38 0x18ce6dbfc0fc7e38

def z1585 : W := mkw 0x6880260202fd821b 0xe110890000ff803f

def z1586 : W := mkw 0xa6669020abaed76d 0xeffbffe0ffffffff

def z1587 : W := mkw 0x42228ab710c160b2 0xf5bcdfff30c3e1ff

def z1588 : W := mkw 0x0000244ed6798000 0x1f0f873fffff8000

def z1589 : W := mkw 0x000a81fdfd006dc0 0x1eef76ffff007fc0

def z1590 : W := mkw 0xa4649230abaed76d 0xeffbffe0ffffffff

def z1591 : W := mkw 0xa4459070abaed76d 0xeffbffe0ffffffff

def z1592 : W := mkw 0x8363dff0a8a25124 0x0000000000000000

def z1593 : W := mkw 0x48886e0f54512892 0x1004001f00000000

def z1594 : W := mkw 0xa4401020abae866d 0xeffbffe0ffffffff

def z1595 : W := mkw 0x01e1823b40d47a38 0x18ce6dbfc0fc7e38

def z1596 : W := mkw 0xa4047ffefffb8545 0xff3f977fffff81c7

def z1597 : W := mkw 0xc22280b5308261b6 0xf5bcdfff30c3e1ff

def z1598 : W := mkw 0xa45d1168efaedf6d 0xeffbffe0ffffffff

def z1599 : W := mkw 0x03e38efbc0f47a38 0x18ce6dbfc0fc7e38

def z1600 : W := mkw 0xc2229ab7baebe1b6 0xffbfdfffffffe1ff

def z1601 : W := mkw 0x289d2008471c9e49 0x0a432000cf3c1e00

def z1602 : W := mkw 0x01e1067ac0f41a38 0x184e2d3fc0fc1e38

def z1603 : W := mkw 0x01e1802bc0f47a38 0x18ce6dbfc0fc7e38

def z1604 : W := mkw 0x822a8abd75826de4 0x1eef76ffff007fc0

def z1605 : W := mkw 0x42228ab730c32092 0xf5bcdfff30c3e1ff

def z1606 : W := mkw 0x40028ab730c36192 0xf5bcdfff30c3e1ff

def z1607 : W := mkw 0xc2200ab730c320b6 0xf5bcdfff30c3e1ff

def z1608 : W := mkw 0x845791f5b8a271a4 0xf5bcdfff30c3e1ff

def z1609 : W := mkw 0x28802002025d8209 0x0100810000ff8000

def z1610 : W := mkw 0xc237dff7b8e371b6 0xf5bcdfff30c3e1ff

def z1611 : W := mkw 0xa4447ff2aaffd32d 0xe110890000ff803f

def z1612 : W := mkw 0xc3638ab730c371b6 0xf5bcdfff30c3e1ff

def z1613 : W := mkw 0x0001fffefefbd000 0x1f0f873fffff8000

def z1614 : W := mkw 0xa5641620abaed76d 0xeffbffe0ffffffff

def z1615 : W := mkw 0xa5451460abaed76d 0xeffbffe0ffffffff

def z1616 : W := mkw 0x00001232aaea8000 0x1f0f873fffff8000

def z1617 : W := mkw 0xc2200a2730c361b6 0xf5bcdfff30c3e1ff

def z1618 : W := mkw 0x000e80bdfd007dc0 0x1eef76ffff007fc0

def z1619 : W := mkw 0x00007fdede798000 0x1f0f873fffff8000

def z1620 : W := mkw 0x00041020abaad540 0x0febf7e0ffffffc0

def z1621 : W := mkw 0x001f81ddfd003dc0 0x1e67325fff001fc0

def z1622 : W := mkw 0x644410079b6db6db 0x1a47201fcf3c1e00

def z1623 : W := mkw 0x6808000a415004c3 0xf83e157fc0fc01c7

def z1624 : W := mkw 0x201f81f8ef0cdf49 0x0a432000cf3c1e00

def z1625 : W := mkw 0x01e8060615f406f8 0x06211b403ffc01f8

def z1626 : W := mkw 0x201381d0030c8649 0xeffbffe0ffffffff

def z1627 : W := mkw 0xc2a28abc70974bae 0xed72b240f03f9fc7

def z1628 : W := mkw 0x8444200e5659d124 0x1f0f873fffff8000

def z1629 : W := mkw 0x41e1867cd0b55aaa 0xed72b240f03f9fc7

def z1630 : W := mkw 0xaaa2aab5329ee3ad 0x14ac56ff303c61c0

def z1631 : W := mkw 0x008079853e0faa18 0x07c1ea803f03fe38

def z1632 : W := mkw 0x488800010208a892 0x0f0b8720ffff8000

def z1633 : W := mkw 0x8ccc3028ecb25924 0xe5b8dfe030c3e1ff

def z1634 : W := mkw 0xa44001fcfc04022d 0xfe1f0e3fff00003f

def z1635 : W := mkw 0x242492330bc8e471 0x128d4dbf0fc06038

def z1636 : W := mkw 0x0060821380643218 0x1846201fc03c1e00

def z1637 : W := mkw 0xe2228ab733cfe7ff 0x1a47201fcf3c1e00

def z1638 : W := mkw 0xc282088c70170b8e 0xed72b240f03f9fc7

def z1639 : W := mkw 0x21e1867282fcd239 0xe110890000ff803f

def z1640 : W := mkw 0x20007ff4bfab8441 0xe73192403f0381c7

def z1641 : W := mkw 0x2828a23307c8e471 0x128d4dbf0fc06038

def z1642 : W := mkw 0x480820041405028a 0x08ca6da0c0fc7e38

def z1643 : W := mkw 0x60000007134da6db 0x1a47201fcf3c1e00

def z1644 : W := mkw 0x280820030748a451 0x128d4dbf0fc06038

def z1645 : W := mkw 0x6880000c5404021b 0xfe1f0e3fff00003f

def z1646 : W := mkw 0xc222a0094618e1b6 0xeab358c0cf3c61ff

def z1647 : W := mkw 0xe6669ab7bbeff7ff 0x1a47201fcf3c1e00

def z1648 : W := mkw 0xa444302efdf7576d 0xf0f478df00007fff

def z1649 : W := mkw 0x21e18678c3bcde69 0x0a432000cf3c1e00

def z1650 : W := mkw 0xccc43022a9f35576 0x0eeb76e0ff007fc0

def z1651 : W := mkw 0x201f81fdfe0cfb89 0xf114891f00ff803f

def z1652 : W := mkw 0x48885ff1aaaaa892 0x0f0b8720ffff8000

def z1653 : W := mkw 0x2000200e55550649 0xf0f478df00007fff

def z1654 : W := mkw 0x680020094209a803 0xf9dee4bfc003fe07

def z1655 : W := mkw 0x21e1867181a47e79 0xe0f078c000007fff

def z1656 : W := mkw 0x01e001fcfc040238 0x1e0f0e3fff000038

def z1657 : W := mkw 0x41c1044cd0351a8a 0xed72b240f03f9fc7

def z1658 : W := mkw 0x00001a969a698000 0x1a07001fcf3c0000

def z1659 : W := mkw 0xc222fff9eebae1b6 0xeab358c0cf3c61ff

def z1660 : W := mkw 0x00880006155406d8 0x06211b403ffc01f8

def z1661 : W := mkw 0x000820030359acc0 0x01e0f1c000ffffc0

def z1662 : W := mkw 0x20007ffefdf70649 0xf0f478df00007fff

def z1663 : W := mkw 0x00802005160daa18 0x07c1ea803f03fe38

def z1664 : W := mkw 0xaaaa8ab631c74f6d 0x154ca73f30c39e00

def z1665 : W := mkw 0xc2280a0a45c30c76 0xeb53a900cfc39e3f

def z1666 : W := mkw 0xa5e5967bebfafd75 0xf735925f3f0381c7

def z1667 : W := mkw 0xc22a8aba65c34d76 0xeb53a900cfc39e3f

def z1668 : W := mkw 0xe2228ab4338bc5e7 0xe73192403f0381c7

def z1669 : W := mkw 0x01e1fff5beaffa38 0x07c1ea803f03fe38

def z1670 : W := mkw 0x400020094618a092 0xeab358c0cf3c61ff

def z1671 : W := mkw 0x21e1867bc3f8fc71 0xf735925f3f0381c7

def z1672 : W := mkw 0x4080000c50150a8a 0xed72b240f03f9fc7

def z1673 : W := mkw 0x01ff87f6bdf457f8 0x06211b403ffc01f8

def z1674 : W := mkw 0xe4441027bbeff7ff 0x1a47201fcf3c1e00

def z1675 : W := mkw 0x201f81f4bf08d5c1 0xe73192403f0381c7

def z1676 : W := mkw 0x20004fd0030c8649 0xeffbffe0ffffffff

def z1677 : W := mkw 0xe2228ab222cfc33f 0xe110890000ff803f

def z1678 : W := mkw 0xc23f8bfaedc35d76 0xeb53a900cfc39e3f

def z1679 : W := mkw 0x688001fcfc04021b 0xfe1f0e3fff00003f

def z1680 : W := mkw 0x20007ff2aaff8209 0xe110890000ff803f

def z1681 : W := mkw 0x40007ff9eebaa092 0xeab358c0cf3c61ff

def z1682 : W := mkw 0xa44c102dfeaefbad 0xf114891f00ff803f

def z1683 : W := mkw 0x001e067ac1f005c0 0x182e157fc0fc01c0

def z1684 : W := mkw 0xa45f91fdfeaefbad 0xf114891f00ff803f

def z1685 : W := mkw 0x001fa0030359fdc0 0x01e0f1c000ffffc0

def z1686 : W := mkw 0xa404067ac1f00545 0xf83e157fc0fc01c7

def z1687 : W := mkw 0x21218650030c8649 0xeffbffe0ffffffff

def z1688 : W := mkw 0x00087e0303fbacc0 0x01e0f1c000ffffc0

def z1689 : W := mkw 0x4880200201510452 0x0eeb76e0ff007fc0

def z1690 : W := mkw 0x2008000d560caa89 0xf114891f00ff803f

def z1691 : W := mkw 0x24440ab631c71649 0x154ca73f30c39e00

def z1692 : W := mkw 0xc3e3f9853e0ffbbe 0xe7f1fac03f03ffff

def z1693 : W := mkw 0xa444200e5555576d 0xf0f478df00007fff

def z1694 : W := mkw 0x6969867ac1f054e3 0xf83e157fc0fc01c7

def z1695 : W := mkw 0x6817a1f9ea09f903 0xf9dee4bfc003fe07

def z1696 : W := mkw 0x20007ff8efbe8649 0x0a432000cf3c1e00

def z1697 : W := mkw 0xa4447ffefdf7576d 0xf0f478df00007fff

def z1698 : W := mkw 0x8484100b68562b1c 0x18ce6dbfc0fc7e38

def z1699 : W := mkw 0x40007549ce38a092 0xeab358c0cf3c61ff

def z1700 : W := mkw 0xe2228ab1218667ff 0xe0f078c000007fff

def z1701 : W := mkw 0xc23ffe0303fbfdf6 0xe1f0f9c000ffffff

def z1702 : W := mkw 0x4897a1f2a9515552 0x0eeb76e0ff007fc0

def z1703 : W := mkw 0x4008000a45410c52 0xeb53a900cfc39e3f

def z1704 : W := mkw 0x48881021aaaaa892 0x0f0b8720ffff8000

def z1705 : W := mkw 0xc3fe0f863df707fe 0xe7319b403fff81ff

def z1706 : W := mkw 0x009f81f6bd5457d8 0x06211b403ffc01f8

def z1707 : W := mkw 0x68085ffae9f204c3 0xf83e157fc0fc01c7

def z1708 : W := mkw 0x001fa1f3ab59fdc0 0x01e0f1c000ffffc0

def z1709 : W := mkw 0xcc4c3024bca753ae 0x08ca6da0c0fc7e38

def z1710 : W := mkw 0x01e9867695f456f8 0x06211b403ffc01f8

def z1711 : W := mkw 0x2888000611450e49 0x154ca73f30c39e00

def z1712 : W := mkw 0x00087ff3abfbacc0 0x01e0f1c000ffffc0

def z1713 : W := mkw 0x21a1865b4358ac51 0xf735925f3f0381c7

def z1714 : W := mkw 0x0001f879c20bf800 0x19cee4bfc003fe00

def z1715 : W := mkw 0x401f81faed415d52 0xeb53a900cfc39e3f

def z1716 : W := mkw 0x201b81dd560caa89 0xf114891f00ff803f

def z1717 : W := mkw 0x4848202494a552aa 0x08ca6da0c0fc7e38

def z1718 : W := mkw 0x28880ab631c70e49 0x154ca73f30c39e00

def z1719 : W := mkw 0x01e1a67596adfa38 0x07c1ea803f03fe38

def z1720 : W := mkw 0x2080000b4358ac51 0xf735925f3f0381c7

def z1721 : W := mkw 0x8aaaaab864924924 0xe5b8dfe030c3e1ff

def z1722 : W := mkw 0x20006fde55550649 0xf0f478df00007fff

def z1723 : W := mkw 0x2882a0b5321ce389 0x14ac56ff303c61c0

def z1724 : W := mkw 0x68805ffcfca6021b 0xfe1f0e3fff00003f

def z1725 : W := mkw 0x401d014acd411c52 0xeb53a900cfc39e3f

def z1726 : W := mkw 0xaa2aaab327cae575 0x128d4dbf0fc06038

def z1727 : W := mkw 0x62228a97134da6db 0x1a47201fcf3c1e00

def z1728 : W := mkw 0x4444100798613092 0xf5bcdfff30c3e1ff

def z1729 : W := mkw 0x00807ff5beafaa18 0x07c1ea803f03fe38

def z1730 : W := mkw 0x22228a90030c8649 0xeffbffe0ffffffff

def z1731 : W := mkw 0x4969a67494a552aa 0x08ca6da0c0fc7e38

def z1732 : W := mkw 0x660618841b0984c3 0x020100000f000000

def z1733 : W := mkw 0x2969a67387e8f471 0x128d4dbf0fc06038

def z1734 : W := mkw 0x28885ff6b9e70e49 0x154ca73f30c39e00

def z1735 : W := mkw 0x28802005121ca289 0x14ac56ff303c61c0

def z1736 : W := mkw 0x6801a079c209f803 0xf9dee4bfc003fe07

def z1737 : W := mkw 0xa4019079c20af805 0xf9dee4bfc003fe07

def z1738 : W := mkw 0xa448100d56aeaaad 0xf114891f00ff803f

def z1739 : W := mkw 0xa4c4102bebfafd75 0xf735925f3f0381c7

def z1740 : W := mkw 0xc3e38efcf0b75bae 0xed72b240f03f9fc7

def z1741 : W := mkw 0xcccc1021aaaaf9b6 0x0f0b8720ffff8000

def z1742 : W := mkw 0x66668001010436db 0x0040200000001e00

def z1743 : W := mkw 0x48842022a9515552 0x0eeb76e0ff007fc0

def z1744 : W := mkw 0x6808067ac1f004c3 0xf83e157fc0fc01c7

def z1745 : W := mkw 0x201f81f1a9047fc9 0xe0f078c000007fff

def z1746 : W := mkw 0xa484100b6b5aad55 0xf735925f3f0381c7

def z1747 : W := mkw 0x2897a1f5ba1cf389 0x14ac56ff303c61c0

def z1748 : W := mkw 0x01e1a005160dfa38 0x07c1ea803f03fe38

def z1749 : W := mkw 0x6961a679c2a9f823 0xf9dee4bfc003fe07

def z1750 : W := mkw 0x244290b5322ce389 0x14ac56ff303c61c0

def z1751 : W := mkw 0x001ffff3abfbfdc0 0x01e0f1c000ffffc0

def z1752 : W := mkw 0x0888200844100800 0xe5b8dfe030c3e1ff

def z1753 : W := mkw 0x689781fcfc04531b 0xfe1f0e3fff00003f

def z1754 : W := mkw 0x009e01863d5407d8 0x06211b403ffc01f8

def z1755 : W := mkw 0xc222aab9669ae1b6 0xeab358c0cf3c61ff

def z1756 : W := mkw 0x8888202864924924 0xe5b8dfe030c3e1ff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5]),(0,[z6,z0,z3,z7,z4,z8]),(0,[z6,z9,z10,z3,z4,z8]),(0,[z6,z0,z1,z3,z4,z11]),(0,[z6,z0,z1,z12,z13,z8]),(0,[z0,z14,z3,z4,z8,z15])],[(0,[z6,z0,z16,z17,z3,z4]),(0,[z6,z18,z19,z3,z4,z8]),(0,[z6,z0,z1,z20,z21,z8]),(0,[z6,z22,z1,z3,z4,z8])],[(0,[z23,z1,z2,z3,z4,z8]),(0,[z6,z0,z1,z24,z20,z25])],[(0,[z26,z0,z1,z27,z3,z4]),(0,[z6,z0,z14,z28,z4,z8])],[(0,[z29,z18,z0,z1,z25,z4]),(0,[z6,z30,z31,z3,z4,z8]),(0,[z6,z0,z1,z20,z32,z8]),(0,[z6,z33,z1,z34,z35,z8]),(0,[z6,z0,z3,z36,z4,z8]),(0,[z6,z1,z12,z3,z37,z8])],[(0,[z29,z0,z38,z3,z4,z8]),(0,[z6,z0,z14,z20,z8,z39]),(0,[z6,z0,z1,z3,z40,z41]),(0,[z6,z0,z42,z3,z43,z44])],[(0,[z0,z45,z2,z3,z4,z8]),(0,[z6,z46,z1,z3,z47,z4]),(0,[z48,z0,z1,z3,z4,z8])],[(0,[z29,z0,z1,z20,z49,z8]),(0,[z29,z0,z50,z1,z20,z8]),(0,[z6,z0,z1,z20,z51,z8]),(0,[z6,z18,z1,z25,z4,z52]),(0,[z6,z0,z20,z53,z8,z54])],[(0,[z55,z56,z1,z3,z4,z8]),(0,[z29,z0,z57,z3,z4,z8]),(0,[z6,z0,z3,z4,z8,z58]),(0,[z6,z33,z1,z59,z3,z35])],[(1,[z0,z1,z3,z4,z60]),(0,[z61,z0,z1,z62,z3,z4]),(0,[z63,z0,z1,z3,z4,z8]),(0,[z6,z0,z14,z12,z3,z8]),(0,[z6,z0,z1,z62,z64,z4])],[(0,[z65,z66,z14,z3,z4,z8]),(0,[z29,z0,z1,z67,z4,z8]),(0,[z6,z0,z68,z69,z3,z8]),(0,[z70,z0,z14,z3,z4,z8]),(0,[z6,z0,z71,z3,z4,z8]),(0,[z72,z73,z1,z3,z4,z8]),(0,[z6,z1,z74,z3,z4,z8]),(0,[z75,z6,z0,z1,z20,z25])],[(0,[z6,z0,z76,z3,z4,z8]),(0,[z26,z0,z1,z77,z3,z4]),(0,[z78,z0,z1,z3,z4,z79]),(0,[z6,z0,z80,z38,z3,z8]),(0,[z6,z0,z81,z3,z4,z8]),(0,[z6,z1,z3,z82,z4,z8]),(0,[z6,z0,z3,z83,z4,z8]),(0,[z6,z0,z84,z53,z3,z4]),(0,[z6,z0,z1,z85,z3,z86])],[(0,[z6,z14,z3,z87,z4,z8])],[(0,[z6,z0,z88,z3,z4,z8]),(0,[z29,z0,z14,z53,z4,z8]),(0,[z6,z14,z20,z89,z4,z8]),(0,[z1,z89,z3,z4,z8,z90]),(0,[z6,z0,z1,z20,z25,z25]),(0,[z6,z0,z1,z91,z12,z92]),(0,[z6,z0,z64,z93,z4,z8])],[(0,[z29,z0,z14,z94,z4,z8]),(0,[z6,z18,z95,z1,z20,z8]),(0,[z6,z0,z1,z20,z96,z8]),(0,[z0,z97,z73,z1,z20,z8]),(0,[z6,z0,z1,z20,z3,z41]),(0,[z98,z0,z53,z3,z4,z8])],[(0,[z6,z0,z99,z3,z4,z8]),(0,[z65,z66,z1,z12,z3,z8]),(0,[z100,z6,z0,z1,z20,z25]),(0,[z29,z0,z101,z3,z4,z8]),(0,[z6,z0,z101,z102,z3,z4]),(0,[z6,z18,z1,z62,z103,z4]),(0,[z70,z0,z1,z12,z3,z8]),(0,[z6,z89,z3,z4,z8,z104])],[(0,[z6,z0,z105,z3,z4,z8]),(0,[z0,z1,z20,z3,z106,z8]),(0,[z6,z0,z3,z107,z108,z8]),(0,[z6,z0,z64,z4,z8,z109])],[(0,[z6,z0,z110,z3,z4,z8]),(0,[z6,z111,z1,z62,z3,z4]),(0,[z0,z19,z2,z3,z4,z8]),(0,[z0,z101,z2,z3,z4,z8]),(0,[z6,z0,z1,z112,z4,z8]),(0,[z6,z18,z1,z20,z8,z39]),(0,[z0,z1,z113,z3,z4,z8]),(0,[z6,z114,z1,z115,z3,z8]),(0,[z6,z116,z3,z4,z8,z117])],[(0,[z65,z118,z1,z3,z4,z8]),(0,[z6,z0,z1,z119,z3,z4]),(0,[z6,z120,z1,z3,z4,z8]),(0,[z29,z0,z14,z2,z4,z8]),(0,[z6,z0,z121,z14,z20,z8]),(0,[z6,z0,z122,z25,z92,z4])],[(0,[z6,z0,z1,z123,z3,z4]),(0,[z6,z0,z1,z3,z124,z8]),(0,[z6,z125,z1,z3,z4,z8])],[(0,[z126,z0,z1,z3,z4,z8]),(0,[z6,z1,z3,z4,z127,z8]),(0,[z6,z0,z1,z12,z3,z128])],[(0,[z6,z129,z1,z3,z4,z8]),(0,[z6,z0,z1,z20,z25,z130])],[(0,[z65,z66,z53,z3,z4,z8]),(0,[z131,z132,z1,z2,z4,z8]),(0,[z6,z0,z1,z24,z25,z4]),(0,[z6,z0,z133,z12,z3,z8]),(0,[z6,z0,z134,z25,z3,z4])],[(0,[z135,z0,z1,z3,z4,z8]),(0,[z6,z0,z1,z3,z136,z8])],[(0,[z137,z18,z1,z3,z4,z8]),(0,[z0,z1,z3,z4,z8,z138]),(0,[z6,z139,z0,z14,z20,z8]),(0,[z6,z140,z1,z3,z35,z8]),(0,[z6,z0,z14,z141,z4,z8]),(0,[z137,z0,z53,z3,z4,z8]),(0,[z0,z1,z20,z3,z8,z142]),(0,[z6,z143,z1,z20,z3,z8])],[(0,[z6,z0,z1,z144,z3,z4]),(0,[z6,z0,z12,z69,z3,z8]),(0,[z6,z0,z1,z145,z25,z4])],[(0,[z6,z146,z0,z12,z3,z8]),(0,[z6,z18,z147,z1,z20,z8])],[(0,[z148,z66,z1,z3,z4,z8]),(0,[z149,z0,z1,z3,z4,z8]),(0,[z6,z0,z14,z3,z150,z8]),(0,[z151,z0,z1,z152,z4,z8]),(0,[z6,z0,z1,z153,z154,z4]),(0,[z6,z116,z3,z107,z4,z8]),(0,[z155,z0,z1,z3,z156,z8])],[(0,[z29,z0,z157,z1,z20,z8]),(0,[z131,z0,z1,z158,z4,z8]),(1,[z6,z18,z1,z159,z8])],[(0,[z29,z14,z89,z3,z4,z8]),(0,[z0,z1,z3,z160,z161,z8]),(0,[z6,z18,z133,z3,z4,z8]),(0,[z6,z0,z1,z80,z3,z8]),(0,[z162,z6,z0,z14,z20,z8]),(0,[z163,z0,z1,z164,z3,z4]),(0,[z6,z0,z165,z166,z3,z8]),(0,[z167,z0,z1,z25,z3,z4])],[(0,[z29,z18,z1,z2,z4,z8]),(0,[z0,z1,z3,z4,z161,z8]),(0,[z6,z0,z1,z20,z8,z168]),(0,[z6,z0,z1,z20,z25,z35]),(0,[z6,z169,z1,z3,z4,z8])],[(0,[z29,z111,z1,z3,z4,z8]),(0,[z6,z0,z170,z3,z171,z8]),(0,[z1,z89,z3,z172,z4,z8]),(0,[z6,z0,z173,z3,z4,z8]),(0,[z6,z0,z19,z3,z174,z4]),(0,[z6,z0,z1,z25,z92,z4]),(0,[z6,z0,z175,z3,z4,z8])]],
   [[(0,[z65,z6,z18,z1,z20,z8]),(0,[z131,z6,z0,z1,z20,z8]),(0,[z176,z0,z101,z3,z177,z8]),(0,[z6,z0,z1,z178,z4,z8]),(0,[z6,z0,z1,z12,z179,z8])],[(0,[z6,z132,z1,z20,z3,z8]),(0,[z6,z0,z1,z3,z4,z180])],[(0,[z6,z0,z1,z3,z181,z8]),(0,[z6,z0,z182,z3,z4,z8]),(0,[z6,z0,z1,z20,z183,z8]),(0,[z6,z184,z1,z3,z4,z8]),(0,[z0,z73,z1,z3,z4,z41]),(0,[z6,z185,z53,z3,z4,z8]),(0,[z0,z122,z3,z158,z4,z8])],[(0,[z6,z0,z1,z59,z3,z4]),(0,[z6,z0,z134,z3,z4,z8]),(0,[z6,z186,z0,z1,z20,z3]),(0,[z6,z1,z12,z3,z187,z8])],[(0,[z6,z18,z1,z141,z4,z8]),(0,[z6,z1,z89,z64,z4,z8]),(0,[z6,z1,z3,z4,z8,z188]),(0,[z6,z0,z1,z189,z190,z3]),(0,[z6,z0,z20,z191,z3,z8])],[(0,[z0,z1,z3,z160,z8,z192]),(0,[z26,z0,z1,z3,z193,z4]),(0,[z6,z0,z194,z3,z4,z8]),(0,[z6,z0,z1,z174,z67,z4]),(0,[z6,z0,z14,z195,z4,z8]),(0,[z6,z0,z20,z3,z8,z196])],[(0,[z0,z42,z2,z3,z4,z8]),(0,[z0,z1,z3,z4,z197,z8]),(0,[z6,z0,z14,z198,z4,z8]),(0,[z6,z0,z1,z153,z3,z4]),(0,[z6,z0,z1,z3,z4,z199])],[(0,[z29,z0,z1,z195,z20,z8]),(0,[z6,z0,z1,z200,z3,z4]),(0,[z6,z18,z1,z3,z150,z8]),(0,[z6,z0,z201,z3,z4,z8]),(0,[z6,z202,z1,z3,z4,z39]),(0,[z0,z53,z3,z172,z4,z8]),(0,[z6,z203,z204,z3,z4,z8]),(0,[z6,z0,z53,z3,z150,z8])],[(0,[z29,z205,z1,z3,z4,z8]),(0,[z6,z0,z206,z3,z4,z207]),(0,[z6,z0,z1,z208,z3,z4]),(0,[z6,z209,z1,z3,z210,z4]),(0,[z0,z1,z25,z3,z4,z211]),(0,[z212,z0,z1,z3,z4,z8]),(0,[z6,z0,z1,z85,z213,z3])],[(0,[z29,z0,z1,z214,z4,z8]),(0,[z6,z1,z25,z215,z3,z4]),(0,[z6,z0,z216,z12,z3,z8]),(0,[z0,z1,z217,z2,z3,z4]),(0,[z218,z0,z1,z3,z160,z8]),(1,[z6,z18,z1,z20,z25]),(0,[z219,z0,z1,z3,z4,z8])],[(0,[z6,z220,z1,z3,z4,z8]),(0,[z218,z6,z0,z1,z221,z8]),(0,[z6,z0,z1,z222,z3,z8]),(0,[z6,z0,z206,z20,z4,z8]),(0,[z0,z1,z3,z223,z4,z8])],[(0,[z6,z0,z1,z115,z164,z3])],[(0,[z6,z0,z1,z224,z4,z8]),(0,[z6,z0,z1,z20,z3,z207]),(0,[z6,z72,z1,z20,z4,z8]),(0,[z6,z209,z1,z25,z3,z4])],[(0,[z6,z0,z97,z225,z4,z8])],[(0,[z0,z1,z3,z160,z8,z226]),(1,[z6,z18,z1,z20,z62]),(0,[z227,z0,z1,z25,z3,z4]),(0,[z6,z1,z228,z89,z4,z8]),(0,[z6,z0,z14,z3,z174,z4]),(0,[z6,z0,z170,z3,z229,z8]),(0,[z6,z1,z3,z4,z8,z230])],[(0,[z231,z1,z2,z3,z232,z8]),(0,[z0,z1,z3,z4,z8,z15]),(0,[z6,z0,z170,z84,z3,z49])],[(0,[z6,z18,z216,z3,z4,z8]),(0,[z233,z0,z1,z3,z4,z60]),(0,[z6,z0,z14,z95,z20,z8]),(0,[z6,z0,z1,z20,z25,z234])],[(0,[z6,z0,z1,z235,z3,z4]),(0,[z176,z0,z1,z221,z3,z8]),(0,[z6,z33,z3,z236,z35,z8]),(0,[z6,z0,z14,z1,z115,z8]),(0,[z0,z1,z25,z3,z4,z90])],[(0,[z237,z0,z1,z3,z4,z79]),(0,[z6,z0,z14,z238,z4,z8]),(0,[z6,z239,z1,z3,z4,z8])],[(0,[z6,z240,z1,z3,z4,z8]),(1,[z29,z0,z1,z20,z8]),(0,[z6,z1,z20,z215,z3,z8]),(0,[z6,z241,z89,z3,z4,z8]),(0,[z6,z0,z1,z242,z3,z4]),(0,[z0,z3,z158,z243,z4,z8])],[(0,[z6,z46,z1,z20,z3,z8]),(0,[z6,z0,z206,z3,z244,z8]),(0,[z245,z6,z0,z3,z49,z8]),(0,[z6,z0,z1,z20,z12,z8])],[(0,[z6,z0,z1,z246,z3,z8]),(0,[z0,z1,z2,z247,z4,z8]),(0,[z0,z1,z248,z3,z4,z8]),(0,[z6,z0,z249,z3,z4,z8])],[(0,[z6,z0,z1,z250,z4,z8]),(0,[z6,z251,z252,z20,z3,z8])],[(0,[z6,z0,z3,z253,z4,z8]),(0,[z65,z6,z0,z1,z20,z25]),(0,[z6,z0,z1,z3,z4,z254]),(0,[z100,z255,z89,z3,z4,z8]),(0,[z6,z18,z1,z256,z3,z4]),(0,[z6,z257,z1,z3,z4,z8])],[(0,[z176,z6,z18,z1,z20,z8]),(0,[z6,z0,z1,z25,z258,z4]),(0,[z0,z1,z164,z3,z172,z4]),(0,[z0,z1,z3,z156,z8,z259]),(0,[z6,z0,z175,z62,z3,z4])],[(0,[z218,z6,z0,z14,z20,z8]),(0,[z0,z1,z59,z3,z4,z106]),(0,[z6,z0,z25,z53,z3,z4]),(0,[z6,z95,z3,z4,z260,z261]),(0,[z6,z262,z1,z3,z4,z8])],[(0,[z6,z18,z14,z103,z4,z8]),(0,[z6,z97,z53,z89,z4,z8]),(0,[z6,z0,z20,z8,z104,z54]),(0,[z0,z1,z3,z263,z4,z8])],[(0,[z227,z0,z1,z3,z4,z8]),(0,[z6,z1,z3,z87,z4,z8]),(0,[z6,z1,z264,z3,z4,z8])],[(0,[z6,z0,z134,z62,z3,z4]),(0,[z265,z6,z1,z266,z4,z8])],[(0,[z6,z16,z89,z3,z4,z8]),(0,[z0,z2,z3,z267,z4,z8]),(0,[z268,z0,z1,z159,z3,z8]),(0,[z269,z0,z14,z3,z4,z8]),(0,[z270,z0,z14,z3,z4,z8]),(0,[z0,z1,z154,z4,z271,z8]),(0,[z6,z0,z1,z20,z272,z25]),(0,[z273,z0,z1,z20,z4,z8])],[(0,[z274,z6,z0,z3,z4,z8]),(0,[z6,z0,z1,z275,z3,z4]),(0,[z6,z0,z276,z14,z20,z8])],[(0,[z6,z0,z14,z277,z4,z8]),(0,[z6,z278,z14,z3,z4,z8]),(0,[z6,z0,z3,z210,z107,z4]),(0,[z6,z0,z1,z20,z279,z8]),(0,[z6,z57,z3,z4,z8,z188])]],
   [[(0,[z6,z0,z1,z3,z280,z8]),(0,[z6,z0,z14,z281,z4,z8])],[(0,[z6,z0,z1,z3,z4,z282]),(0,[z6,z18,z283,z3,z4,z8]),(0,[z6,z0,z284,z217,z3,z4]),(0,[z6,z0,z276,z3,z4,z21]),(0,[z6,z0,z1,z3,z4,z285]),(0,[z212,z0,z1,z62,z3,z4])],[(0,[z6,z1,z286,z89,z3,z8]),(0,[z6,z0,z1,z20,z287,z8]),(0,[z6,z0,z1,z288,z3,z4]),(0,[z6,z0,z1,z289,z3,z4]),(0,[z6,z0,z3,z4,z8,z290]),(0,[z270,z0,z1,z12,z3,z8]),(0,[z6,z0,z1,z20,z291,z8]),(0,[z0,z1,z62,z3,z292,z4])],[(0,[z6,z0,z293,z1,z20,z8]),(0,[z29,z1,z3,z294,z4,z8]),(0,[z6,z295,z1,z3,z4,z8]),(0,[z6,z0,z1,z296,z3,z4]),(0,[z6,z0,z20,z53,z3,z8]),(0,[z6,z0,z14,z62,z53,z4])],[(0,[z6,z0,z16,z3,z4,z8]),(0,[z29,z0,z1,z80,z3,z8]),(0,[z6,z278,z1,z12,z3,z8]),(0,[z6,z0,z1,z20,z297,z8]),(0,[z6,z298,z0,z1,z20,z25]),(0,[z0,z1,z3,z4,z8,z299])],[(0,[z29,z300,z1,z3,z4,z8]),(0,[z29,z218,z0,z1,z20,z8]),(0,[z6,z111,z1,z3,z4,z301]),(0,[z1,z25,z89,z2,z3,z4]),(0,[z6,z18,z1,z20,z8,z302])],[(0,[z29,z0,z1,z25,z92,z4]),(0,[z6,z0,z303,z3,z4,z304]),(0,[z6,z0,z14,z305,z4,z8]),(0,[z6,z0,z14,z3,z210,z4]),(0,[z6,z1,z12,z3,z8,z306])],[(0,[z6,z0,z1,z3,z47,z4]),(0,[z233,z1,z3,z4,z79,z307]),(0,[z6,z1,z308,z89,z4,z8]),(0,[z309,z6,z0,z1,z3,z4]),(0,[z6,z1,z25,z310,z3,z4])],[(0,[z6,z0,z311,z3,z4,z8]),(0,[z29,z0,z1,z20,z62,z4]),(0,[z0,z1,z67,z312,z4,z8])],[(0,[z6,z0,z1,z3,z4,z313]),(0,[z0,z1,z314,z3,z4,z8]),(0,[z29,z0,z69,z315,z4,z8]),(0,[z0,z122,z2,z3,z4,z8]),(0,[z6,z0,z1,z3,z4,z316]),(0,[z0,z1,z62,z3,z4,z317])],[(0,[z29,z0,z1,z59,z3,z4]),(0,[z29,z0,z134,z3,z4,z8])],[(0,[z0,z1,z3,z160,z318,z8]),(0,[z6,z0,z1,z3,z4,z319]),(0,[z6,z0,z1,z320,z3,z8]),(0,[z6,z0,z14,z164,z3,z4]),(0,[z6,z143,z1,z92,z4,z8])],[(0,[z29,z1,z89,z3,z4,z8]),(0,[z29,z0,z1,z24,z20,z8]),(0,[z0,z14,z321,z3,z4,z8]),(0,[z6,z0,z1,z62,z322,z4]),(0,[z6,z0,z1,z213,z3,z43])],[(0,[z0,z2,z3,z4,z8,z109]),(0,[z323,z0,z1,z3,z4,z8]),(0,[z6,z0,z14,z13,z4,z8]),(0,[z6,z0,z14,z145,z4,z8])],[(0,[z6,z18,z241,z3,z4,z8]),(0,[z324,z0,z1,z3,z4,z8]),(0,[z6,z0,z1,z20,z20,z25]),(0,[z6,z0,z3,z4,z8,z325])],[(0,[z6,z0,z1,z3,z4,z326]),(1,[z0,z327,z3,z4,z8]),(0,[z176,z6,z0,z1,z20,z25]),(0,[z6,z0,z1,z225,z4,z8]),(0,[z6,z0,z328,z3,z4,z8])],[(0,[z329,z0,z1,z3,z4,z8])],[(0,[z6,z0,z14,z20,z330,z8])],[(0,[z0,z1,z3,z4,z331,z8]),(0,[z6,z1,z332,z3,z4,z8]),(0,[z333,z0,z1,z3,z4,z8]),(0,[z6,z231,z1,z3,z334,z8]),(0,[z6,z0,z3,z243,z4,z8]),(0,[z6,z0,z133,z1,z20,z8]),(0,[z6,z1,z12,z3,z87,z8]),(0,[z6,z262,z1,z62,z3,z4])],[(0,[z218,z0,z1,z335,z3,z8]),(0,[z6,z0,z3,z4,z8,z336]),(0,[z6,z0,z1,z337,z3,z8]),(0,[z6,z0,z1,z67,z4,z338]),(0,[z6,z0,z97,z1,z20,z25])],[(0,[z6,z132,z1,z92,z4,z8]),(0,[z0,z1,z2,z3,z339,z8]),(0,[z33,z1,z2,z3,z35,z8]),(0,[z46,z1,z3,z160,z4,z8]),(0,[z6,z0,z340,z3,z4,z8]),(0,[z6,z341,z1,z3,z4,z8]),(0,[z6,z0,z1,z3,z342,z8]),(0,[z227,z0,z1,z62,z3,z4]),(0,[z343,z6,z0,z1,z20,z25])],[(0,[z18,z1,z3,z4,z8,z259]),(0,[z6,z0,z1,z20,z3,z344])],[(0,[z6,z0,z1,z17,z286,z3]),(0,[z6,z18,z1,z25,z3,z4]),(0,[z6,z18,z122,z3,z4,z8]),(0,[z6,z345,z89,z3,z4,z8]),(0,[z0,z14,z3,z292,z4,z8]),(0,[z6,z0,z14,z64,z4,z8])],[(0,[z6,z18,z1,z346,z4,z8]),(0,[z6,z0,z53,z346,z4,z8]),(0,[z6,z18,z1,z164,z3,z4]),(0,[z6,z1,z3,z4,z347,z8]),(0,[z6,z1,z3,z4,z8,z348]),(0,[z6,z14,z3,z37,z4,z8]),(0,[z137,z0,z1,z20,z130,z8]),(0,[z6,z349,z3,z350,z4,z8])],[(0,[z6,z0,z1,z3,z351,z8]),(0,[z6,z18,z1,z217,z103,z4]),(0,[z6,z0,z3,z4,z8,z352]),(0,[z0,z170,z3,z271,z49,z8]),(0,[z6,z0,z152,z4,z8,z117]),(0,[z78,z0,z1,z353,z3,z4])],[(0,[z6,z18,z1,z13,z4,z8]),(0,[z6,z0,z3,z4,z8,z354]),(0,[z6,z14,z62,z89,z3,z4]),(0,[z6,z0,z14,z20,z355,z8]),(0,[z6,z1,z25,z3,z37,z4]),(0,[z6,z0,z134,z3,z156,z8])],[(0,[z29,z0,z1,z3,z356,z8]),(0,[z357,z0,z1,z20,z4,z8]),(0,[z0,z1,z12,z3,z292,z8])],[(0,[z29,z0,z1,z20,z12,z8]),(0,[z6,z18,z1,z20,z358,z8]),(0,[z359,z0,z1,z3,z4,z8]),(0,[z6,z0,z1,z3,z360,z8]),(0,[z6,z0,z361,z3,z4,z8]),(0,[z362,z0,z1,z20,z3,z8]),(0,[z363,z0,z1,z3,z4,z8])],[(0,[z29,z0,z1,z20,z2,z8]),(0,[z364,z0,z1,z3,z4,z8]),(0,[z6,z14,z3,z4,z8,z306])],[(0,[z0,z1,z3,z365,z4,z8]),(0,[z6,z0,z16,z62,z3,z4]),(0,[z6,z114,z14,z94,z4,z8]),(0,[z6,z0,z3,z4,z285,z104]),(0,[z6,z0,z1,z3,z43,z366])],[(0,[z6,z0,z367,z12,z3,z8])],[(0,[z6,z1,z368,z3,z4,z8]),(0,[z343,z6,z0,z3,z4,z369]),(0,[z370,z0,z1,z3,z4,z8]),(0,[z6,z371,z1,z3,z4,z8])]],
   [[(0,[z29,z209,z1,z3,z4,z8]),(0,[z6,z278,z3,z4,z8,z372]),(0,[z6,z1,z3,z373,z4,z8])],[(0,[z6,z0,z1,z374,z3,z8]),(0,[z6,z18,z1,z20,z92,z8]),(0,[z6,z0,z1,z20,z28,z8]),(0,[z6,z0,z1,z375,z12,z3]),(0,[z6,z0,z376,z3,z4,z8])],[(0,[z6,z18,z1,z64,z4,z8]),(0,[z6,z0,z53,z64,z4,z8]),(0,[z6,z0,z170,z3,z49,z8]),(0,[z6,z0,z152,z107,z4,z8]),(0,[z6,z0,z1,z20,z25,z4]),(0,[z6,z1,z62,z3,z4,z188])],[(0,[z6,z18,z1,z377,z4,z8]),(0,[z268,z0,z1,z256,z3,z4]),(0,[z6,z0,z50,z20,z3,z117]),(0,[z6,z378,z1,z20,z3,z8]),(0,[z0,z1,z379,z12,z3,z8])],[(0,[z6,z303,z89,z3,z4,z8]),(0,[z6,z0,z1,z130,z380,z8]),(0,[z381,z0,z1,z12,z3,z8])],[(0,[z6,z18,z1,z382,z4,z8]),(0,[z6,z0,z1,z20,z383,z8])],[(0,[z132,z1,z2,z3,z4,z8]),(0,[z0,z384,z385,z3,z4,z8]),(0,[z0,z1,z85,z355,z2,z3])],[(0,[z29,z1,z3,z4,z8,z386]),(0,[z6,z0,z387,z3,z4,z8]),(0,[z6,z0,z1,z388,z3,z8]),(0,[z6,z0,z1,z3,z389,z4]),(0,[z6,z0,z1,z25,z3,z339]),(0,[z6,z1,z390,z3,z8,z391]),(0,[z6,z1,z3,z232,z392,z8]),(0,[z6,z1,z3,z4,z8,z393]),(0,[z6,z1,z394,z3,z4,z8])],[(0,[z6,z0,z1,z20,z395,z8]),(0,[z0,z1,z3,z396,z4,z8]),(0,[z6,z0,z95,z3,z4,z397]),(0,[z0,z1,z398,z3,z4,z8])],[(0,[z29,z0,z1,z68,z4,z8]),(0,[z0,z1,z3,z47,z160,z4]),(0,[z6,z0,z1,z399,z4,z8]),(0,[z400,z0,z1,z20,z3,z8]),(0,[z0,z133,z3,z4,z8,z90]),(0,[z137,z0,z1,z401,z3,z8])],[(0,[z65,z402,z1,z3,z4,z8]),(0,[z6,z0,z293,z53,z4,z8]),(1,[z6,z1,z3,z392,z8]),(0,[z6,z0,z1,z20,z154,z8])],[(0,[z245,z6,z18,z1,z20,z8]),(0,[z6,z0,z1,z92,z244,z8]),(0,[z403,z0,z1,z3,z4,z8]),(0,[z0,z1,z152,z4,z271,z8])],[(0,[z29,z0,z1,z62,z92,z4]),(0,[z29,z0,z1,z20,z315,z8]),(0,[z6,z0,z404,z3,z4,z8]),(0,[z6,z0,z405,z3,z4,z8]),(0,[z0,z1,z2,z3,z4,z285]),(0,[z0,z1,z3,z193,z177,z8]),(0,[z6,z46,z1,z221,z4,z8]),(0,[z6,z0,z1,z406,z4,z8]),(0,[z407,z0,z1,z3,z4,z8]),(0,[z6,z0,z1,z3,z40,z8]),(0,[z6,z14,z3,z4,z408,z8])],[(0,[z131,z6,z0,z1,z20,z301]),(0,[z167,z0,z95,z3,z4,z8]),(0,[z6,z23,z3,z83,z4,z8])],[(0,[z6,z0,z25,z69,z3,z4]),(0,[z6,z0,z1,z20,z3,z47]),(0,[z233,z0,z3,z4,z79,z372]),(0,[z6,z0,z1,z409,z3,z4]),(0,[z6,z0,z3,z410,z4,z8]),(0,[z6,z0,z1,z411,z3,z4])],[(0,[z6,z0,z1,z3,z412,z4]),(0,[z0,z62,z53,z2,z3,z4]),(0,[z413,z1,z414,z3,z4,z8]),(0,[z6,z0,z1,z25,z190,z3]),(0,[z415,z0,z1,z3,z4,z8])],[(0,[z6,z18,z20,z53,z4,z8]),(0,[z6,z0,z3,z4,z8,z416])],[(0,[z29,z0,z14,z25,z3,z4]),(0,[z417,z1,z2,z3,z4,z8]),(0,[z0,z321,z53,z3,z4,z8]),(0,[z6,z18,z1,z20,z418,z8]),(0,[z419,z0,z241,z3,z4,z8])],[(0,[z0,z1,z2,z3,z47,z4]),(0,[z6,z0,z1,z3,z4,z420]),(0,[z233,z1,z89,z3,z4,z79]),(0,[z6,z0,z421,z20,z3,z8]),(0,[z6,z18,z0,z1,z20,z8])],[(0,[z6,z30,z422,z3,z4,z8]),(0,[z0,z1,z3,z423,z4,z302]),(0,[z6,z0,z424,z62,z130,z4])],[(1,[z0,z14,z20,z2,z8]),(0,[z0,z1,z3,z4,z425,z8])],[(0,[z6,z0,z1,z20,z3,z8]),(0,[z6,z0,z1,z221,z102,z4]),(0,[z6,z426,z1,z3,z4,z395]),(0,[z6,z0,z256,z38,z3,z4]),(0,[z6,z0,z1,z3,z4,z427])],[(0,[z6,z1,z62,z3,z4,z261])],[(0,[z6,z1,z12,z3,z428,z8]),(0,[z0,z1,z3,z4,z8,z60]),(0,[z6,z429,z252,z3,z4,z8]),(0,[z6,z0,z14,z390,z20,z8])],[(0,[z6,z0,z20,z69,z3,z8]),(0,[z6,z209,z1,z152,z4,z8]),(0,[z6,z1,z25,z3,z187,z4])],[(0,[z29,z0,z3,z243,z4,z8]),(0,[z6,z251,z430,z3,z4,z8]),(0,[z419,z0,z1,z25,z3,z4])],[(0,[z431,z6,z0,z1,z20,z8]),(0,[z6,z421,z3,z4,z8,z307]),(0,[z6,z1,z401,z89,z3,z8]),(0,[z0,z1,z25,z432,z3,z4]),(0,[z6,z0,z1,z433,z3,z434])],[(0,[z435,z1,z436,z3,z4,z8]),(0,[z0,z1,z321,z3,z4,z8]),(0,[z6,z0,z1,z437,z3,z8]),(0,[z6,z18,z1,z20,z8,z52]),(0,[z6,z33,z1,z438,z3,z8]),(0,[z6,z0,z14,z84,z3,z4]),(0,[z6,z0,z1,z12,z3,z41]),(0,[z0,z1,z439,z3,z4,z8])],[(0,[z6,z440,z1,z3,z441,z4]),(0,[z6,z209,z95,z3,z4,z8]),(0,[z442,z0,z1,z3,z4,z8])],[(0,[z6,z0,z1,z3,z4,z443]),(0,[z444,z0,z3,z4,z8,z445]),(0,[z6,z0,z1,z446,z3,z8]),(0,[z29,z18,z1,z25,z3,z4]),(0,[z6,z0,z14,z447,z4,z8]),(0,[z448,z6,z0,z14,z20,z8])],[(0,[z6,z449,z1,z3,z4,z8]),(0,[z450,z0,z1,z3,z177,z8]),(0,[z6,z0,z14,z102,z3,z4])],[(0,[z6,z0,z101,z247,z4,z8]),(0,[z6,z1,z3,z451,z4,z8]),(0,[z6,z0,z3,z174,z236,z4]),(0,[z270,z0,z1,z3,z210,z4]),(0,[z6,z0,z1,z62,z25,z12])]],
   [[(0,[z6,z1,z452,z3,z4,z453]),(0,[z6,z53,z3,z187,z4,z8])],[(0,[z131,z6,z0,z14,z25,z4]),(0,[z454,z1,z3,z4,z8,z39]),(0,[z6,z0,z14,z20,z94,z8]),(0,[z6,z0,z1,z455,z3,z4])],[(0,[z268,z0,z1,z25,z3,z4]),(0,[z6,z1,z89,z3,z4,z456]),(0,[z6,z0,z1,z25,z447,z4]),(0,[z6,z0,z1,z20,z238,z8]),(0,[z245,z6,z0,z1,z20,z25]),(0,[z6,z1,z20,z3,z187,z8])],[(0,[z251,z252,z2,z3,z4,z8]),(0,[z6,z0,z457,z3,z4,z8]),(0,[z26,z0,z1,z234,z3,z4]),(0,[z6,z20,z53,z89,z3,z8]),(0,[z6,z0,z1,z20,z25,z232]),(0,[z6,z0,z1,z3,z458,z8])],[(0,[z1,z89,z3,z158,z4,z8])],[(0,[z29,z1,z3,z459,z4,z8]),(0,[z6,z0,z16,z460,z3,z4]),(0,[z0,z1,z3,z292,z4,z8]),(0,[z6,z18,z1,z10,z20,z8]),(0,[z461,z6,z0,z3,z4,z8]),(0,[z6,z143,z1,z12,z3,z8])],[(0,[z131,z6,z1,z20,z89,z8]),(0,[z6,z18,z1,z20,z34,z8]),(0,[z6,z18,z1,z20,z462,z8]),(0,[z6,z1,z3,z37,z4,z8])],[(0,[z29,z0,z1,z20,z272,z8]),(0,[z6,z0,z1,z463,z3,z4]),(0,[z6,z1,z89,z3,z4,z5]),(0,[z6,z464,z14,z3,z4,z8])],[(0,[z6,z465,z1,z3,z4,z8]),(0,[z6,z1,z62,z89,z3,z4]),(0,[z6,z0,z466,z25,z3,z4]),(0,[z0,z1,z3,z467,z4,z8])],[(0,[z0,z73,z1,z3,z4,z8]),(0,[z6,z0,z284,z80,z3,z8]),(0,[z0,z1,z3,z468,z4,z8]),(0,[z6,z0,z12,z469,z3,z8])],[(0,[z6,z0,z1,z3,z4,z470]),(0,[z29,z18,z1,z3,z4,z8]),(0,[z29,z0,z53,z3,z4,z8]),(0,[z0,z1,z164,z2,z3,z4]),(0,[z6,z18,z1,z102,z3,z4]),(0,[z6,z471,z1,z3,z4,z8])],[(0,[z29,z0,z1,z472,z4,z8]),(0,[z26,z6,z18,z1,z20,z8]),(0,[z6,z0,z1,z473,z3,z4]),(0,[z18,z1,z3,z4,z317,z8]),(0,[z167,z116,z1,z3,z4,z8])],[(0,[z6,z0,z1,z3,z474,z8]),(0,[z14,z89,z2,z3,z4,z8]),(0,[z0,z1,z3,z475,z4,z8]),(0,[z0,z53,z3,z158,z4,z8]),(0,[z6,z0,z476,z3,z4,z8])],[(0,[z444,z477,z0,z3,z4,z8]),(0,[z29,z0,z478,z3,z4,z8]),(0,[z6,z3,z267,z428,z4,z8]),(0,[z6,z0,z12,z3,z267,z8]),(0,[z6,z1,z479,z3,z4,z8]),(0,[z6,z18,z1,z20,z94,z8]),(0,[z6,z143,z133,z3,z4,z8])],[(0,[z100,z0,z255,z3,z4,z8]),(0,[z480,z1,z2,z3,z4,z8]),(0,[z29,z0,z97,z1,z25,z4]),(0,[z6,z0,z1,z20,z277,z8])],[(0,[z268,z0,z1,z3,z4,z8]),(0,[z176,z0,z14,z3,z177,z8])],[(0,[z0,z2,z3,z4,z8,z104]),(0,[z6,z0,z14,z481,z3,z8]),(0,[z6,z0,z1,z3,z4,z482])],[(0,[z55,z483,z1,z3,z4,z8]),(0,[z6,z484,z1,z89,z4,z8]),(0,[z362,z1,z89,z3,z4,z8])],[(0,[z485,z6,z0,z1,z20,z8]),(0,[z6,z231,z14,z3,z232,z8]),(0,[z6,z0,z14,z486,z4,z8]),(0,[z0,z53,z3,z4,z8,z211]),(0,[z0,z1,z3,z4,z487,z8]),(0,[z6,z0,z1,z20,z8,z366])],[(0,[z488,z6,z18,z3,z4,z8]),(0,[z6,z0,z14,z20,z260,z8]),(0,[z116,z1,z3,z4,z489,z8])],[(1,[z29,z0,z14,z25,z4]),(0,[z0,z1,z321,z62,z3,z4]),(0,[z6,z0,z14,z3,z4,z207]),(0,[z6,z0,z490,z64,z4,z8])],[(0,[z6,z0,z491,z3,z4,z8]),(0,[z492,z29,z0,z1,z20,z8]),(0,[z6,z69,z89,z3,z4,z8]),(0,[z493,z0,z1,z3,z4,z8]),(0,[z6,z0,z97,z1,z20,z41]),(0,[z6,z0,z165,z3,z494,z8]),(0,[z6,z1,z3,z495,z4,z8])],[(0,[z6,z0,z496,z3,z4,z8]),(0,[z29,z231,z0,z1,z20,z8]),(0,[z419,z497,z1,z3,z4,z8]),(0,[z6,z0,z14,z20,z4,z8]),(0,[z6,z0,z498,z3,z49,z8])],[(0,[z6,z0,z1,z3,z4,z499]),(0,[z0,z1,z2,z3,z40,z8]),(0,[z500,z0,z1,z3,z4,z8])],[(0,[z6,z0,z53,z501,z4,z8]),(0,[z29,z0,z1,z20,z20,z8]),(0,[z6,z101,z89,z3,z4,z8]),(0,[z6,z0,z1,z502,z3,z8]),(0,[z6,z19,z89,z3,z4,z8])],[(0,[z29,z0,z1,z20,z62,z3]),(0,[z503,z0,z1,z3,z4,z8]),(0,[z6,z0,z1,z12,z3,z207]),(0,[z6,z0,z3,z4,z504,z117]),(0,[z6,z0,z95,z3,z4,z504]),(0,[z6,z0,z1,z401,z62,z130])],[(0,[z70,z0,z1,z3,z4,z207])],[(0,[z6,z0,z1,z505,z4,z8]),(0,[z176,z18,z1,z3,z177,z8]),(0,[z176,z0,z53,z3,z177,z8]),(0,[z6,z1,z3,z4,z408,z8]),(0,[z18,z1,z3,z4,z8,z90]),(0,[z6,z1,z3,z4,z462,z453])],[(0,[z444,z0,z3,z506,z4,z8]),(0,[z6,z0,z303,z3,z287,z8]),(0,[z6,z0,z1,z3,z4,z507])],[(0,[z29,z0,z1,z158,z4,z8]),(0,[z0,z1,z2,z3,z4,z420]),(0,[z6,z440,z1,z508,z3,z4]),(0,[z6,z0,z1,z3,z392,z8]),(0,[z6,z0,z3,z4,z8,z509])],[(0,[z6,z0,z1,z510,z3,z4]),(0,[z0,z206,z2,z3,z4,z8]),(0,[z6,z0,z14,z252,z20,z8]),(0,[z6,z0,z511,z25,z3,z4]),(0,[z6,z231,z53,z3,z232,z8])],[(0,[z6,z18,z1,z20,z260,z8]),(0,[z6,z1,z80,z89,z3,z8]),(0,[z6,z0,z1,z32,z3,z8]),(0,[z6,z1,z89,z3,z4,z512]),(0,[z6,z0,z12,z3,z236,z8])]],
   [[(0,[z6,z1,z89,z513,z4,z8]),(0,[z6,z18,z1,z3,z4,z207]),(0,[z6,z18,z1,z80,z103,z8]),(0,[z6,z0,z14,z3,z244,z8]),(0,[z6,z0,z53,z3,z4,z207]),(0,[z6,z497,z1,z20,z3,z462])],[(0,[z444,z0,z514,z3,z4,z8]),(0,[z0,z1,z3,z4,z8,z515]),(0,[z6,z0,z1,z213,z3,z44])],[(0,[z26,z6,z0,z1,z20,z25]),(0,[z6,z18,z1,z20,z4,z8]),(0,[z6,z18,z1,z152,z4,z8]),(0,[z6,z0,z516,z3,z4,z8]),(0,[z6,z1,z12,z3,z459,z8]),(0,[z0,z73,z1,z62,z3,z4]),(0,[z517,z0,z1,z3,z4,z8])],[(0,[z29,z18,z1,z62,z3,z4]),(0,[z6,z1,z102,z89,z3,z4]),(0,[z6,z251,z252,z12,z3,z8]),(0,[z6,z0,z276,z3,z4,z260])],[(0,[z6,z0,z1,z3,z4,z518]),(0,[z6,z1,z3,z519,z4,z8]),(0,[z0,z14,z2,z92,z4,z8])],[(0,[z454,z0,z1,z25,z3,z4]),(0,[z6,z0,z1,z12,z141,z8]),(0,[z6,z0,z520,z3,z4,z8]),(0,[z6,z1,z20,z3,z8,z306])],[(0,[z70,z0,z1,z3,z244,z8]),(0,[z6,z497,z0,z1,z20,z25])],[(0,[z100,z0,z255,z62,z3,z4]),(0,[z0,z1,z20,z2,z130,z8]),(0,[z6,z1,z521,z3,z4,z8]),(0,[z6,z0,z1,z390,z20,z25]),(0,[z6,z1,z25,z3,z87,z4])],[(0,[z6,z0,z1,z522,z3,z4]),(0,[z444,z6,z480,z3,z4,z8]),(0,[z6,z523,z1,z3,z4,z8]),(0,[z6,z14,z3,z4,z8,z307]),(0,[z268,z0,z1,z62,z3,z4]),(0,[z6,z33,z1,z34,z3,z8]),(0,[z6,z0,z377,z3,z107,z8]),(0,[z6,z0,z1,z20,z8,z524]),(0,[z6,z525,z3,z4,z8,z109])],[(0,[z526,z6,z0,z1,z20,z8]),(0,[z6,z132,z216,z3,z4,z8]),(0,[z6,z0,z14,z527,z4,z8]),(0,[z6,z3,z187,z243,z4,z8])],[(0,[z6,z417,z1,z25,z3,z4]),(0,[z6,z0,z528,z3,z4,z8]),(0,[z6,z349,z1,z3,z4,z8]),(0,[z6,z33,z1,z3,z174,z4]),(0,[z6,z0,z170,z62,z3,z49]),(0,[z167,z0,z95,z3,z4,z260])],[(0,[z1,z89,z2,z3,z4,z8]),(0,[z29,z0,z3,z4,z8,z529]),(0,[z530,z0,z1,z3,z4,z8])],[(0,[z6,z1,z3,z531,z4,z8]),(0,[z6,z532,z1,z3,z4,z8]),(0,[z0,z1,z221,z160,z4,z8]),(0,[z6,z18,z1,z34,z4,z8]),(0,[z6,z18,z1,z20,z85,z8]),(0,[z533,z1,z89,z3,z4,z8]),(0,[z273,z0,z3,z4,z8,z104]),(0,[z534,z0,z1,z3,z4,z344])],[(0,[z6,z0,z1,z221,z4,z8]),(0,[z18,z1,z3,z172,z4,z8]),(0,[z6,z0,z14,z335,z20,z8]),(0,[z6,z0,z20,z12,z53,z8])],[(0,[z0,z1,z3,z4,z535,z8])],[(0,[z6,z33,z1,z3,z536,z8]),(0,[z29,z440,z0,z1,z20,z8]),(0,[z29,z0,z1,z92,z4,z344]),(0,[z6,z0,z1,z3,z128,z4]),(0,[z6,z139,z0,z1,z159,z8]),(0,[z537,z0,z1,z3,z4,z8]),(0,[z419,z33,z1,z3,z4,z8]),(0,[z0,z1,z25,z538,z3,z4]),(0,[z0,z1,z25,z3,z292,z4])],[(0,[z6,z539,z1,z3,z4,z8]),(0,[z233,z0,z53,z3,z4,z79]),(0,[z6,z0,z170,z152,z3,z8]),(0,[z6,z0,z170,z1,z20,z25])],[(0,[z6,z540,z1,z3,z4,z8]),(0,[z6,z0,z1,z62,z541,z4]),(0,[z542,z0,z1,z3,z4,z8]),(0,[z6,z0,z1,z34,z62,z4]),(0,[z6,z0,z1,z543,z3,z4]),(0,[z6,z0,z1,z115,z189,z3])],[(0,[z454,z0,z1,z3,z4,z8]),(1,[z55,z56,z3,z4,z8]),(0,[z29,z0,z1,z20,z107,z8]),(0,[z6,z0,z14,z68,z3,z8]),(0,[z6,z0,z1,z62,z286,z3]),(0,[z0,z284,z2,z3,z4,z8]),(0,[z6,z18,z1,z89,z4,z8])],[(0,[z29,z0,z1,z154,z4,z8]),(0,[z0,z367,z2,z3,z4,z8]),(0,[z6,z252,z346,z3,z4,z8]),(0,[z6,z0,z1,z20,z25,z3]),(0,[z6,z544,z1,z25,z3,z4]),(0,[z6,z544,z122,z3,z4,z8])],[(0,[z0,z1,z3,z545,z4,z8]),(0,[z26,z0,z1,z3,z4,z302]),(0,[z270,z0,z1,z84,z3,z4])],[(0,[z6,z56,z0,z25,z3,z4]),(0,[z233,z0,z1,z3,z4,z546]),(0,[z0,z1,z375,z2,z3,z4]),(0,[z233,z0,z1,z547,z3,z4]),(0,[z6,z231,z1,z3,z418,z8]),(0,[z6,z0,z14,z14,z20,z8]),(0,[z6,z1,z20,z3,z408,z8])],[(0,[z0,z216,z2,z3,z4,z8]),(0,[z6,z0,z1,z355,z548,z3])],[(0,[z55,z549,z1,z3,z4,z8]),(0,[z6,z1,z247,z428,z4,z8]),(0,[z6,z0,z550,z3,z4,z8]),(0,[z551,z6,z0,z14,z20,z8]),(0,[z6,z0,z3,z4,z260,z504])],[(0,[z552,z1,z414,z3,z4,z8]),(0,[z0,z424,z2,z3,z4,z8]),(1,[z227,z0,z1,z20,z8]),(0,[z6,z553,z0,z3,z4,z8]),(0,[z0,z1,z12,z3,z8,z259])],[(0,[z29,z0,z1,z554,z4,z8]),(0,[z6,z0,z12,z3,z8,z372]),(0,[z6,z18,z1,z335,z20,z8]),(0,[z0,z1,z20,z3,z292,z8]),(0,[z6,z555,z1,z12,z3,z8])],[(0,[z29,z0,z1,z20,z160,z8])],[(0,[z6,z0,z556,z3,z4,z8])],[(0,[z6,z557,z1,z25,z3,z4]),(0,[z6,z558,z1,z3,z4,z8]),(0,[z0,z14,z2,z94,z4,z8]),(0,[z1,z2,z3,z4,z261,z8]),(0,[z6,z1,z89,z247,z4,z8]),(0,[z6,z18,z62,z53,z3,z4]),(0,[z6,z139,z0,z1,z20,z25]),(0,[z6,z0,z1,z3,z4,z559]),(0,[z6,z147,z0,z1,z20,z25]),(0,[z6,z560,z1,z3,z4,z8])],[(0,[z6,z1,z3,z4,z8,z561]),(0,[z6,z18,z1,z62,z25,z4]),(0,[z6,z0,z14,z3,z4,z344])],[(0,[z6,z0,z14,z20,z198,z8])],[(0,[z6,z1,z3,z4,z8,z562]),(0,[z0,z14,z20,z2,z4,z8]),(0,[z18,z1,z563,z3,z4,z8]),(0,[z0,z14,z3,z564,z4,z8])]],
   [[(0,[z6,z0,z9,z3,z4,z8]),(0,[z18,z1,z92,z158,z4,z8]),(0,[z0,z1,z159,z3,z564,z8]),(0,[z534,z0,z1,z91,z3,z4])],[(0,[z349,z1,z2,z3,z4,z8]),(0,[z6,z440,z1,z3,z4,z565]),(0,[z6,z1,z189,z89,z3,z4]),(0,[z6,z0,z14,z566,z4,z8]),(0,[z6,z567,z1,z25,z3,z4])],[(0,[z6,z0,z1,z20,z3,z301]),(0,[z6,z0,z568,z3,z4,z8]),(0,[z6,z0,z1,z25,z569,z4]),(0,[z0,z1,z3,z4,z8,z570]),(0,[z6,z0,z1,z12,z3,z344])],[(0,[z444,z0,z571,z3,z4,z8]),(0,[z6,z0,z1,z3,z287,z304]),(0,[z6,z1,z20,z89,z8,z54]),(0,[z6,z525,z1,z3,z4,z8]),(0,[z362,z0,z14,z3,z4,z8]),(0,[z6,z0,z1,z20,z25,z92]),(0,[z6,z349,z1,z62,z3,z4])],[(0,[z29,z0,z97,z53,z4,z8]),(0,[z29,z0,z3,z4,z8,z509]),(0,[z6,z116,z53,z3,z4,z8])],[(0,[z55,z29,z0,z1,z20,z8]),(0,[z176,z0,z1,z3,z47,z4]),(0,[z6,z18,z1,z3,z4,z5]),(0,[z6,z0,z12,z3,z8,z529]),(0,[z6,z0,z53,z3,z4,z5]),(0,[z6,z0,z3,z572,z4,z117])],[(0,[z6,z0,z1,z573,z3,z4]),(0,[z6,z0,z574,z3,z4,z8]),(0,[z6,z0,z575,z3,z4,z8]),(0,[z6,z89,z3,z243,z4,z8]),(0,[z6,z0,z1,z190,z3,z8]),(0,[z6,z0,z1,z62,z266,z4]),(0,[z6,z349,z1,z3,z43,z44])],[(0,[z444,z576,z0,z3,z4,z8]),(0,[z0,z1,z2,z577,z4,z8]),(0,[z29,z1,z12,z89,z3,z8]),(0,[z6,z0,z1,z20,z578,z8]),(0,[z1,z379,z89,z3,z4,z8]),(0,[z0,z1,z84,z3,z4,z271])],[(0,[z362,z0,z1,z12,z3,z8])],[(0,[z6,z557,z1,z3,z4,z8]),(0,[z29,z0,z1,z12,z2,z8]),(0,[z579,z6,z18,z1,z20,z8]),(0,[z6,z0,z1,z580,z3,z4]),(0,[z6,z1,z62,z3,z4,z306])],[(0,[z6,z0,z581,z3,z4,z8]),(0,[z29,z0,z1,z20,z177,z8]),(0,[z1,z62,z89,z2,z3,z4]),(0,[z6,z0,z582,z3,z281,z8]),(0,[z6,z0,z583,z12,z3,z8])],[(0,[z6,z18,z14,z25,z4,z8]),(0,[z6,z1,z266,z89,z4,z8]),(0,[z454,z0,z1,z62,z3,z4])],[(0,[z237,z29,z0,z1,z20,z8]),(0,[z6,z0,z303,z3,z356,z8]),(0,[z0,z1,z20,z12,z2,z8]),(0,[z1,z321,z89,z3,z4,z8]),(0,[z6,z0,z225,z94,z4,z8]),(0,[z6,z0,z154,z243,z4,z8]),(0,[z6,z0,z25,z3,z4,z104])],[(0,[z6,z0,z1,z3,z584,z8]),(0,[z0,z1,z3,z585,z4,z8]),(0,[z586,z0,z1,z3,z4,z8])],[(0,[z6,z0,z1,z587,z4,z8]),(0,[z6,z0,z19,z3,z4,z8]),(0,[z6,z18,z1,z12,z92,z8]),(0,[z6,z567,z1,z3,z4,z8]),(0,[z98,z0,z1,z25,z3,z4])],[(0,[z6,z14,z215,z3,z4,z8]),(0,[z6,z132,z1,z25,z3,z4]),(0,[z6,z252,z3,z588,z4,z8]),(0,[z362,z18,z1,z3,z4,z8]),(0,[z6,z589,z0,z3,z4,z8]),(0,[z362,z0,z53,z3,z4,z8]),(0,[z6,z0,z590,z3,z4,z8]),(0,[z6,z591,z1,z3,z4,z8])],[(0,[z29,z0,z1,z308,z4,z8]),(0,[z1,z89,z3,z4,z271,z8]),(0,[z6,z122,z89,z3,z4,z8]),(0,[z6,z0,z50,z12,z3,z117])],[(0,[z444,z0,z592,z3,z4,z8]),(0,[z100,z6,z480,z3,z4,z8]),(0,[z6,z0,z1,z20,z25,z462]),(0,[z6,z0,z14,z91,z3,z4])],[(0,[z29,z0,z511,z3,z4,z8]),(0,[z6,z33,z1,z272,z3,z8]),(0,[z6,z0,z14,z190,z94,z8]),(0,[z6,z0,z593,z594,z3,z4])],[(0,[z270,z0,z95,z3,z4,z8])],[(0,[z29,z0,z1,z221,z4,z8]),(0,[z6,z1,z221,z428,z4,z8]),(0,[z6,z53,z595,z3,z4,z8]),(0,[z6,z596,z1,z3,z4,z8])],[(0,[z440,z1,z2,z3,z4,z39]),(0,[z205,z1,z2,z3,z4,z8]),(0,[z6,z1,z67,z187,z4,z8])],[(0,[z6,z0,z1,z47,z247,z4]),(0,[z6,z0,z50,z14,z20,z8])],[(0,[z6,z1,z3,z4,z8,z307]),(0,[z0,z1,z3,z597,z4,z8]),(0,[z6,z23,z1,z20,z3,z8]),(0,[z6,z0,z598,z25,z3,z4]),(0,[z6,z0,z599,z3,z4,z8])],[(0,[z444,z0,z385,z3,z4,z8]),(0,[z0,z1,z600,z3,z4,z8]),(0,[z6,z18,z1,z20,z89,z8]),(0,[z6,z0,z3,z108,z49,z8]),(0,[z137,z0,z1,z25,z3,z4])],[(0,[z6,z549,z0,z1,z20,z8]),(0,[z29,z18,z1,z89,z4,z8]),(0,[z29,z0,z1,z12,z315,z8]),(0,[z6,z0,z601,z3,z4,z8]),(0,[z6,z18,z42,z3,z4,z8]),(0,[z6,z18,z3,z236,z4,z8]),(0,[z6,z0,z1,z3,z602,z8]),(0,[z0,z3,z236,z4,z106,z8]),(0,[z6,z114,z53,z3,z4,z8]),(0,[z6,z0,z164,z53,z3,z4]),(0,[z6,z0,z1,z603,z3,z4])],[(0,[z6,z0,z1,z460,z286,z3]),(0,[z0,z1,z2,z3,z128,z4]),(0,[z1,z89,z3,z4,z489,z8]),(0,[z98,z0,z1,z64,z4,z8])],[(0,[z29,z0,z1,z401,z3,z8]),(0,[z6,z0,z1,z12,z3,z47]),(0,[z61,z251,z0,z3,z4,z8]),(0,[z6,z1,z89,z3,z339,z8])],[(0,[z29,z440,z1,z3,z4,z39]),(0,[z6,z1,z604,z221,z4,z8]),(0,[z6,z1,z3,z4,z605,z39]),(0,[z6,z0,z606,z3,z4,z8]),(0,[z273,z0,z1,z375,z3,z4]),(0,[z6,z525,z1,z62,z3,z4]),(0,[z6,z1,z64,z4,z8,z188])],[(0,[z6,z0,z17,z69,z3,z4]),(0,[z233,z0,z1,z607,z3,z4]),(0,[z6,z30,z608,z3,z4,z8]),(0,[z6,z0,z31,z1,z20,z8]),(0,[z6,z18,z1,z609,z3,z4]),(0,[z6,z18,z1,z91,z3,z4]),(0,[z6,z18,z1,z3,z4,z512]),(0,[z6,z0,z53,z3,z4,z512])],[(0,[z29,z417,z1,z3,z4,z8])],[(0,[z6,z0,z421,z12,z3,z8]),(0,[z0,z1,z3,z610,z4,z8]),(0,[z6,z0,z1,z62,z4,z611]),(0,[z6,z525,z1,z3,z43,z44])]],
   [[(0,[z6,z0,z1,z612,z3,z4]),(0,[z579,z6,z0,z1,z20,z25])],[(0,[z6,z0,z284,z20,z3,z8]),(0,[z6,z0,z1,z3,z4,z613]),(0,[z6,z3,z87,z83,z4,z8])],[(0,[z6,z0,z1,z12,z3,z8]),(0,[z6,z557,z1,z62,z3,z4]),(0,[z131,z0,z1,z614,z4,z8]),(0,[z6,z46,z1,z25,z3,z4]),(0,[z6,z0,z25,z3,z267,z4]),(0,[z0,z421,z3,z160,z4,z8]),(0,[z139,z70,z0,z1,z20,z8]),(0,[z6,z139,z1,z62,z89,z4]),(0,[z0,z53,z3,z4,z489,z8]),(0,[z6,z143,z0,z1,z20,z8])],[(0,[z65,z66,z1,z3,z4,z8]),(0,[z61,z30,z0,z3,z4,z8]),(0,[z6,z18,z95,z3,z4,z260]),(0,[z6,z429,z615,z3,z4,z8]),(1,[z6,z0,z170,z152,z8]),(0,[z6,z0,z1,z20,z380,z8]),(0,[z6,z0,z1,z24,z355,z3]),(0,[z6,z0,z57,z20,z3,z8])],[(0,[z6,z251,z252,z25,z3,z4]),(0,[z6,z0,z1,z3,z4,z616]),(0,[z6,z617,z1,z3,z4,z8]),(0,[z618,z0,z1,z3,z4,z8]),(0,[z6,z0,z598,z3,z4,z8]),(0,[z6,z0,z619,z3,z4,z8])],[(0,[z137,z0,z1,z3,z4,z8]),(0,[z6,z1,z89,z3,z4,z304]),(0,[z0,z1,z3,z4,z620,z8]),(0,[z0,z1,z621,z3,z4,z8]),(0,[z6,z0,z622,z3,z4,z8]),(0,[z623,z0,z1,z12,z3,z8]),(0,[z6,z1,z12,z3,z624,z8])],[],[(0,[z29,z544,z1,z3,z4,z8]),(0,[z6,z0,z625,z3,z4,z8]),(0,[z6,z0,z626,z3,z4,z8]),(0,[z6,z0,z1,z627,z3,z4]),(0,[z6,z0,z1,z628,z3,z4]),(0,[z6,z18,z629,z1,z20,z8]),(0,[z6,z0,z19,z62,z3,z4]),(0,[z6,z440,z1,z308,z3,z4]),(0,[z6,z630,z1,z3,z4,z8]),(0,[z155,z0,z1,z20,z3,z8])],[(0,[z6,z0,z511,z3,z4,z207]),(0,[z0,z1,z62,z3,z172,z4]),(0,[z6,z0,z97,z1,z115,z8])],[(0,[z29,z56,z0,z3,z4,z8]),(0,[z6,z0,z1,z25,z631,z4]),(0,[z0,z3,z4,z8,z104,z90]),(0,[z6,z632,z1,z12,z3,z8]),(0,[z23,z1,z3,z292,z4,z8])],[(0,[z0,z1,z62,z25,z2,z4]),(0,[z6,z0,z3,z4,z633,z8]),(0,[z6,z0,z101,z20,z3,z8]),(0,[z0,z1,z3,z634,z4,z8]),(0,[z6,z0,z133,z3,z4,z8]),(0,[z533,z0,z53,z3,z4,z8]),(0,[z6,z0,z1,z635,z3,z4])],[(0,[z0,z255,z636,z3,z4,z8]),(0,[z29,z0,z1,z2,z4,z8]),(0,[z6,z132,z0,z1,z20,z8]),(0,[z0,z1,z3,z4,z79,z60]),(0,[z0,z1,z3,z4,z8,z637]),(0,[z6,z440,z1,z638,z3,z4]),(0,[z6,z0,z1,z20,z353,z25])],[(0,[z6,z0,z1,z3,z4,z639]),(0,[z6,z640,z1,z3,z4,z8]),(0,[z29,z0,z1,z291,z4,z8]),(0,[z0,z97,z53,z2,z4,z8]),(0,[z6,z0,z641,z3,z4,z8]),(0,[z6,z0,z20,z3,z267,z8]),(0,[z6,z0,z14,z20,z103,z8]),(0,[z6,z0,z25,z642,z3,z4])],[(0,[z413,z435,z1,z3,z4,z8]),(0,[z6,z1,z3,z643,z4,z8])],[(0,[z6,z146,z0,z3,z4,z8]),(0,[z0,z1,z3,z564,z4,z8]),(0,[z0,z1,z12,z3,z317,z8]),(0,[z6,z0,z14,z12,z94,z8]),(0,[z1,z3,z459,z172,z4,z8]),(0,[z6,z644,z1,z3,z4,z8]),(0,[z6,z0,z20,z25,z53,z4]),(0,[z6,z0,z1,z20,z198,z25])],[(0,[z6,z185,z1,z3,z4,z8]),(0,[z6,z0,z645,z3,z4,z8]),(0,[z6,z1,z646,z3,z4,z8])],[(0,[z6,z0,z647,z3,z4,z8]),(0,[z29,z557,z1,z3,z4,z8]),(0,[z29,z497,z0,z1,z20,z8]),(0,[z6,z0,z1,z20,z25,z103]),(0,[z6,z0,z1,z20,z217,z3]),(0,[z6,z1,z34,z232,z4,z8]),(0,[z648,z0,z1,z3,z4,z8])],[(0,[z65,z1,z3,z4,z8,z649]),(0,[z6,z0,z1,z650,z3,z8]),(0,[z6,z251,z51,z3,z4,z8]),(0,[z268,z0,z1,z217,z3,z4]),(0,[z227,z0,z1,z3,z339,z8]),(0,[z6,z0,z615,z14,z20,z8]),(0,[z6,z1,z3,z651,z4,z8])],[(0,[z450,z29,z0,z1,z20,z8]),(0,[z61,z0,z1,z20,z3,z8]),(0,[z6,z0,z652,z3,z4,z8]),(0,[z6,z653,z1,z20,z3,z8])],[(0,[z6,z0,z1,z654,z20,z25]),(0,[z6,z0,z1,z3,z356,z304]),(0,[z6,z1,z89,z3,z4,z285]),(0,[z6,z0,z1,z20,z25,z260])],[(0,[z6,z655,z1,z3,z4,z8]),(0,[z0,z1,z286,z2,z3,z8]),(0,[z6,z0,z656,z3,z4,z8]),(0,[z6,z0,z25,z3,z236,z4]),(0,[z6,z657,z0,z1,z34,z8]),(0,[z6,z0,z25,z12,z53,z3]),(0,[z6,z0,z1,z3,z150,z8])],[(0,[z6,z0,z1,z92,z4,z301]),(0,[z6,z1,z34,z4,z8,z39]),(0,[z6,z0,z1,z658,z4,z8]),(0,[z6,z0,z14,z20,z8,z117]),(0,[z0,z1,z25,z3,z4,z271])],[(0,[z29,z0,z14,z315,z4,z8]),(0,[z6,z0,z95,z659,z3,z4])],[(0,[z29,z139,z0,z1,z25,z4]),(0,[z660,z18,z1,z3,z4,z8]),(0,[z6,z1,z25,z3,z459,z4]),(0,[z6,z0,z1,z25,z481,z3])],[(0,[z6,z0,z1,z661,z3,z4]),(0,[z6,z89,z3,z4,z8,z529])],[(0,[z662,z0,z1,z3,z4,z8]),(0,[z6,z0,z14,z3,z43,z44])],[(0,[z29,z0,z170,z1,z20,z8]),(0,[z6,z111,z1,z20,z3,z8]),(0,[z6,z18,z1,z247,z4,z8]),(0,[z6,z0,z53,z247,z4,z8]),(0,[z6,z0,z97,z62,z53,z4]),(0,[z0,z1,z663,z3,z4,z8])],[(0,[z29,z0,z1,z25,z4,z52]),(0,[z6,z664,z1,z3,z4,z8]),(0,[z6,z18,z1,z390,z4,z8]),(0,[z6,z18,z3,z83,z4,z8]),(0,[z268,z0,z284,z3,z4,z8]),(0,[z454,z0,z1,z34,z4,z8]),(0,[z6,z0,z95,z3,z350,z4])],[(0,[z6,z497,z1,z3,z4,z665]),(0,[z65,z66,z1,z62,z3,z4]),(0,[z6,z66,z0,z14,z20,z8]),(0,[z6,z18,z303,z3,z4,z8]),(0,[z6,z209,z3,z4,z8,z117]),(0,[z6,z3,z4,z8,z509,z306])],[(0,[z146,z0,z2,z3,z4,z8]),(0,[z444,z0,z666,z3,z4,z8]),(0,[z6,z0,z216,z3,z4,z8]),(0,[z6,z1,z3,z4,z392,z8]),(0,[z6,z0,z12,z3,z243,z8]),(0,[z155,z1,z3,z4,z8,z306])],[(0,[z6,z1,z215,z3,z4,z8]),(0,[z6,z1,z3,z4,z667,z39]),(0,[z444,z0,z668,z3,z4,z8]),(0,[z6,z0,z1,z3,z669,z8]),(0,[z6,z0,z20,z3,z236,z8]),(0,[z0,z1,z12,z3,z8,z90]),(0,[z137,z0,z1,z62,z3,z4])],[(0,[z29,z0,z1,z189,z3,z4]),(0,[z6,z0,z97,z53,z4,z5])]],
   [[(0,[z6,z1,z670,z3,z4,z8])],[(0,[z6,z0,z1,z671,z4,z8]),(0,[z0,z1,z3,z4,z672,z8]),(0,[z6,z673,z10,z3,z4,z8]),(0,[z6,z1,z20,z3,z459,z8]),(0,[z6,z0,z1,z355,z3,z434]),(0,[z6,z0,z1,z62,z3,z150])],[(0,[z6,z0,z1,z674,z4,z8]),(0,[z6,z1,z13,z3,z232,z8]),(0,[z6,z0,z50,z291,z3,z4]),(0,[z6,z1,z3,z4,z285,z386])],[(0,[z29,z132,z1,z3,z4,z8]),(0,[z131,z0,z303,z2,z4,z8]),(0,[z1,z89,z3,z4,z106,z8]),(0,[z6,z0,z1,z3,z4,z675]),(0,[z6,z205,z1,z20,z3,z8]),(0,[z6,z0,z133,z62,z3,z4])],[(0,[z29,z0,z3,z350,z4,z8]),(0,[z0,z1,z3,z4,z8,z676]),(0,[z0,z14,z3,z4,z317,z8])],[(0,[z29,z0,z1,z20,z8,z39]),(0,[z6,z18,z252,z1,z20,z8]),(0,[z677,z0,z1,z3,z4,z8]),(0,[z6,z0,z14,z115,z3,z8])],[(0,[z29,z147,z0,z1,z20,z8]),(0,[z6,z0,z3,z4,z8,z678]),(0,[z6,z0,z14,z62,z12,z3]),(0,[z6,z0,z95,z594,z3,z4]),(0,[z6,z0,z345,z12,z3,z8]),(0,[z544,z1,z3,z158,z4,z8])],[(0,[z6,z146,z0,z62,z3,z4]),(0,[z0,z1,z614,z315,z4,z8]),(0,[z29,z6,z1,z20,z89,z8]),(0,[z131,z6,z0,z20,z53,z8]),(0,[z0,z133,z2,z3,z4,z8]),(0,[z6,z0,z1,z3,z679,z8]),(0,[z680,z0,z1,z3,z4,z8]),(0,[z6,z18,z14,z130,z4,z8]),(0,[z6,z0,z3,z681,z4,z8]),(0,[z6,z0,z1,z3,z174,z4]),(0,[z6,z0,z14,z20,z86,z8])],[(0,[z6,z0,z1,z3,z682,z4]),(0,[z6,z33,z1,z25,z3,z35]),(0,[z6,z497,z14,z3,z4,z462]),(0,[z6,z0,z3,z683,z4,z8])],[(0,[z444,z0,z327,z3,z4,z8]),(0,[z29,z33,z0,z1,z20,z8]),(0,[z6,z1,z256,z89,z3,z4]),(0,[z6,z429,z0,z1,z20,z8]),(0,[z6,z684,z1,z3,z4,z8]),(0,[z6,z0,z1,z12,z3,z685])],[(0,[z6,z0,z1,z686,z3,z8]),(0,[z6,z1,z460,z89,z3,z4]),(0,[z18,z14,z2,z3,z4,z8]),(0,[z448,z6,z18,z1,z20,z8]),(0,[z6,z18,z1,z187,z4,z8]),(0,[z0,z14,z3,z4,z687,z8]),(0,[z6,z0,z1,z92,z4,z5]),(0,[z6,z23,z1,z92,z4,z8]),(0,[z6,z0,z1,z25,z156,z52])],[(0,[z0,z53,z3,z4,z106,z8])],[(0,[z6,z0,z3,z688,z4,z8]),(0,[z6,z0,z1,z689,z4,z8]),(0,[z6,z0,z1,z690,z3,z8]),(0,[z6,z1,z691,z3,z4,z8]),(0,[z6,z0,z1,z20,z25,z266]),(0,[z6,z525,z1,z266,z4,z8])],[(0,[z6,z497,z1,z12,z3,z462]),(0,[z6,z0,z692,z3,z4,z8])],[(0,[z118,z435,z1,z3,z4,z8]),(0,[z29,z0,z1,z636,z4,z8]),(0,[z131,z6,z18,z1,z25,z4]),(0,[z6,z0,z283,z3,z4,z8]),(0,[z6,z657,z1,z3,z232,z8]),(0,[z6,z0,z241,z25,z3,z4]),(0,[z6,z42,z3,z37,z4,z8])],[(0,[z0,z1,z62,z3,z4,z106]),(0,[z6,z0,z1,z64,z4,z344]),(0,[z6,z0,z1,z24,z266,z4])],[(0,[z6,z1,z20,z25,z89,z4]),(0,[z6,z0,z3,z4,z8,z693]),(0,[z6,z0,z1,z3,z694,z44]),(0,[z6,z0,z266,z4,z8,z109])],[(0,[z29,z6,z0,z14,z20,z8]),(0,[z6,z18,z1,z695,z4,z8]),(0,[z6,z0,z53,z695,z4,z8]),(0,[z6,z18,z3,z4,z8,z104]),(0,[z6,z89,z3,z4,z8,z509]),(0,[z6,z0,z165,z195,z3,z8])],[(0,[z29,z0,z1,z3,z696,z4]),(0,[z0,z1,z3,z697,z4,z8]),(0,[z18,z1,z3,z158,z4,z8]),(0,[z698,z0,z1,z3,z4,z8]),(0,[z6,z143,z1,z20,z4,z8])],[(0,[z0,z1,z25,z12,z2,z3]),(0,[z75,z0,z1,z3,z160,z8]),(0,[z6,z18,z1,z20,z86,z8]),(0,[z6,z0,z699,z3,z4,z8]),(0,[z6,z0,z62,z3,z350,z4])],[(0,[z6,z0,z1,z3,z4,z700]),(0,[z29,z0,z1,z17,z3,z4]),(0,[z0,z14,z3,z4,z8,z90]),(0,[z6,z0,z1,z20,z25,z12])],[(0,[z6,z1,z62,z3,z4,z307]),(0,[z148,z6,z18,z1,z20,z8]),(0,[z6,z1,z154,z4,z408,z8])],[(0,[z29,z46,z1,z3,z4,z8]),(0,[z6,z0,z216,z62,z3,z4]),(0,[z6,z46,z1,z102,z3,z4]),(0,[z6,z0,z1,z701,z4,z8]),(0,[z6,z33,z19,z3,z35,z8]),(0,[z269,z0,z1,z3,z4,z8]),(0,[z6,z0,z1,z20,z702,z8]),(0,[z6,z0,z424,z12,z3,z8]),(0,[z6,z0,z122,z25,z3,z4])],[(0,[z29,z1,z215,z315,z4,z8]),(0,[z6,z0,z14,z3,z4,z304]),(0,[z6,z1,z703,z3,z4,z8]),(0,[z0,z1,z20,z3,z8,z259])],[(0,[z29,z251,z252,z3,z4,z8]),(0,[z6,z0,z20,z3,z8,z372]),(0,[z6,z0,z1,z704,z3,z8]),(0,[z6,z0,z1,z25,z154,z4])],[(0,[z6,z18,z1,z3,z339,z8]),(0,[z6,z0,z53,z3,z339,z8]),(0,[z6,z0,z1,z705,z4,z8]),(0,[z6,z1,z3,z4,z8,z706]),(0,[z6,z0,z1,z707,z3,z4]),(0,[z0,z3,z4,z8,z109,z211])],[(0,[z708,z0,z1,z3,z4,z8]),(0,[z6,z0,z121,z1,z152,z8])],[(0,[z6,z480,z1,z25,z3,z4]),(0,[z6,z132,z1,z20,z4,z8]),(0,[z6,z1,z89,z67,z4,z8]),(0,[z6,z0,z14,z20,z232,z8])],[(0,[z444,z18,z654,z3,z4,z8]),(0,[z0,z1,z709,z2,z4,z8]),(0,[z29,z1,z25,z89,z3,z4]),(0,[z6,z139,z0,z1,z20,z207])],[(0,[z131,z6,z0,z1,z68,z8]),(0,[z6,z0,z1,z20,z17,z3]),(0,[z6,z426,z18,z1,z20,z8]),(0,[z6,z18,z424,z3,z4,z8]),(0,[z6,z0,z1,z62,z481,z3])],[(0,[z6,z0,z14,z460,z3,z4]),(0,[z497,z1,z2,z3,z4,z462]),(0,[z6,z0,z157,z195,z3,z8])],[(0,[z0,z1,z2,z3,z150,z8]),(0,[z6,z0,z1,z3,z4,z710]),(0,[z6,z134,z89,z3,z4,z8]),(0,[z6,z0,z1,z3,z210,z4])]],
   [[(0,[z6,z18,z69,z3,z4,z8]),(0,[z6,z711,z0,z3,z4,z8]),(0,[z6,z0,z421,z25,z3,z4]),(0,[z712,z0,z1,z3,z4,z8]),(0,[z6,z231,z1,z62,z3,z232])],[(0,[z6,z713,z1,z3,z4,z8]),(0,[z6,z714,z1,z3,z4,z8]),(0,[z0,z715,z3,z716,z4,z8]),(0,[z0,z1,z717,z2,z4,z8]),(0,[z0,z1,z189,z3,z172,z4]),(0,[z448,z6,z0,z1,z20,z25])],[(0,[z6,z0,z1,z718,z3,z4]),(0,[z6,z0,z3,z281,z49,z8])],[(0,[z6,z0,z1,z25,z3,z4]),(0,[z6,z18,z1,z3,z4,z304]),(0,[z6,z0,z53,z3,z4,z304]),(0,[z6,z0,z719,z3,z4,z8]),(0,[z720,z0,z1,z3,z4,z8]),(0,[z75,z6,z0,z14,z20,z8]),(0,[z6,z0,z122,z3,z4,z8]),(0,[z163,z0,z14,z94,z4,z8])],[(0,[z6,z0,z1,z164,z3,z4]),(0,[z6,z0,z1,z25,z721,z4])],[(0,[z6,z722,z1,z3,z4,z8]),(0,[z6,z18,z1,z569,z4,z8]),(0,[z6,z0,z723,z3,z4,z8]),(0,[z6,z0,z511,z3,z4,z512]),(0,[z6,z206,z89,z3,z4,z8]),(0,[z6,z33,z14,z3,z35,z8]),(0,[z6,z0,z1,z59,z67,z4]),(0,[z0,z1,z724,z3,z4,z8]),(0,[z6,z0,z134,z20,z3,z8])],[(0,[z0,z1,z327,z3,z4,z8]),(0,[z29,z1,z20,z89,z3,z8]),(0,[z218,z0,z1,z3,z725,z8]),(0,[z6,z726,z1,z3,z4,z8]),(1,[z0,z1,z3,z161,z8]),(0,[z727,z0,z1,z3,z4,z8]),(0,[z6,z0,z14,z266,z4,z8]),(0,[z6,z0,z95,z728,z3,z4])],[(0,[z176,z46,z1,z3,z177,z8]),(0,[z233,z0,z101,z3,z4,z8]),(0,[z6,z18,z1,z20,z232,z8]),(0,[z6,z0,z1,z729,z3,z8]),(0,[z6,z0,z1,z20,z730,z3])],[(0,[z100,z6,z0,z14,z20,z8]),(0,[z6,z0,z14,z286,z3,z8]),(0,[z454,z0,z3,z236,z4,z8]),(0,[z731,z0,z1,z3,z4,z8]),(0,[z534,z0,z14,z92,z4,z8]),(0,[z6,z0,z1,z732,z3,z8]),(1,[z6,z0,z133,z20,z8]),(0,[z6,z0,z733,z3,z4,z8])],[(0,[z6,z734,z1,z3,z4,z8]),(0,[z6,z18,z1,z20,z8,z54])],[(0,[z6,z735,z1,z3,z4,z8]),(0,[z131,z0,z1,z2,z4,z304]),(0,[z0,z97,z1,z20,z2,z8]),(0,[z6,z0,z1,z20,z330,z8]),(0,[z6,z0,z1,z3,z380,z8])],[(0,[z551,z29,z0,z1,z20,z8]),(0,[z29,z0,z1,z256,z3,z4]),(0,[z176,z0,z1,z221,z4,z8]),(0,[z6,z497,z241,z3,z4,z8]),(0,[z736,z0,z53,z3,z4,z8]),(0,[z6,z544,z1,z12,z92,z8]),(0,[z6,z0,z12,z3,z350,z8])],[(0,[z0,z1,z737,z3,z4,z8]),(0,[z0,z1,z401,z2,z3,z8]),(0,[z6,z0,z14,z20,z53,z8]),(0,[z6,z0,z1,z20,z166,z8]),(0,[z167,z0,z1,z20,z3,z8]),(0,[z6,z1,z12,z3,z261,z8]),(0,[z0,z1,z91,z3,z158,z4])],[(0,[z6,z0,z1,z3,z738,z8]),(0,[z544,z1,z2,z3,z4,z8]),(0,[z6,z18,z1,z631,z4,z8]),(0,[z6,z97,z1,z20,z89,z8]),(0,[z6,z14,z92,z187,z4,z8]),(0,[z739,z0,z1,z64,z4,z8])],[(0,[z6,z0,z1,z740,z4,z8]),(0,[z6,z18,z255,z1,z20,z8]),(0,[z6,z33,z1,z62,z3,z35]),(0,[z6,z0,z14,z20,z8,z44])],[(0,[z0,z255,z741,z3,z4,z8]),(0,[z6,z0,z1,z12,z3,z301]),(0,[z6,z18,z1,z62,z130,z4]),(0,[z6,z0,z1,z64,z4,z8]),(0,[z0,z1,z742,z3,z4,z8])],[(0,[z55,z435,z14,z3,z4,z8]),(0,[z1,z215,z2,z3,z4,z8]),(0,[z18,z1,z12,z2,z3,z8]),(0,[z6,z0,z1,z3,z244,z207]),(0,[z6,z0,z14,z164,z94,z4]),(0,[z0,z1,z20,z439,z3,z8])],[(0,[z492,z0,z743,z3,z4,z8]),(0,[z6,z0,z303,z1,z20,z8]),(0,[z6,z18,z1,z3,z4,z285]),(0,[z6,z0,z53,z3,z4,z285]),(0,[z6,z1,z62,z130,z87,z4]),(0,[z6,z525,z57,z3,z4,z8])],[(0,[z0,z1,z2,z3,z174,z4]),(0,[z6,z0,z367,z3,z4,z8]),(0,[z6,z744,z1,z3,z4,z8]),(0,[z6,z0,z1,z20,z244,z8]),(0,[z6,z0,z745,z3,z4,z8]),(0,[z6,z746,z1,z3,z4,z8]),(0,[z6,z747,z1,z12,z3,z8])],[(0,[z0,z1,z3,z4,z317,z8])],[(0,[z29,z0,z1,z748,z4,z8]),(0,[z6,z18,z1,z286,z3,z8]),(0,[z6,z0,z1,z3,z4,z60]),(0,[z6,z1,z217,z89,z3,z4]),(0,[z6,z0,z642,z3,z4,z8]),(0,[z6,z0,z1,z3,z749,z8]),(0,[z6,z0,z1,z164,z12,z3]),(0,[z0,z750,z1,z3,z4,z8])],[(0,[z55,z435,z1,z12,z3,z8]),(0,[z6,z0,z751,z3,z4,z8]),(0,[z131,z0,z1,z62,z2,z4]),(0,[z0,z20,z53,z2,z3,z8]),(0,[z6,z0,z1,z62,z752,z4]),(0,[z753,z0,z1,z3,z4,z8]),(0,[z6,z18,z14,z1,z20,z8]),(0,[z6,z0,z14,z375,z3,z4]),(0,[z6,z0,z53,z322,z4,z8]),(0,[z6,z0,z1,z20,z322,z8]),(0,[z6,z0,z754,z3,z4,z8])],[(0,[z552,z435,z1,z3,z4,z8]),(0,[z0,z1,z3,z4,z8,z755]),(0,[z273,z1,z89,z3,z4,z8]),(0,[z6,z0,z1,z25,z4,z756])],[(0,[z65,z757,z1,z3,z4,z8]),(0,[z6,z0,z1,z3,z4,z758]),(0,[z6,z1,z438,z3,z759,z8]),(0,[z0,z1,z379,z3,z4,z8]),(0,[z6,z0,z1,z401,z62,z3])],[(0,[z6,z14,z3,z428,z4,z8]),(0,[z6,z1,z3,z760,z4,z8]),(0,[z381,z0,z1,z3,z4,z8]),(0,[z6,z1,z3,z761,z4,z8])],[(0,[z6,z0,z1,z3,z4,z762]),(0,[z18,z1,z2,z3,z4,z8]),(0,[z29,z0,z1,z20,z8,z302]),(0,[z0,z14,z92,z158,z4,z8]),(0,[z0,z1,z3,z4,z687,z8]),(0,[z6,z53,z3,z4,z8,z188]),(0,[z6,z0,z1,z20,z548,z8]),(0,[z0,z1,z62,z130,z292,z4])],[(0,[z0,z1,z62,z2,z3,z4]),(0,[z0,z1,z3,z763,z4,z8]),(0,[z0,z1,z3,z4,z8,z211]),(0,[z6,z0,z1,z20,z8,z764]),(0,[z6,z544,z1,z91,z3,z4])],[(0,[z29,z0,z1,z765,z4,z8]),(0,[z6,z1,z89,z3,z287,z8]),(0,[z6,z1,z62,z89,z130,z4]),(0,[z6,z0,z14,z20,z35,z8]),(0,[z0,z1,z3,z4,z8,z766])],[(0,[z767,z6,z0,z1,z20,z8]),(0,[z55,z435,z53,z3,z4,z8]),(0,[z66,z1,z3,z768,z4,z8]),(0,[z6,z0,z62,z3,z4,z372]),(0,[z6,z0,z122,z62,z3,z4]),(0,[z0,z1,z481,z3,z8,z259])],[(0,[z29,z0,z1,z654,z20,z8]),(0,[z29,z0,z1,z20,z79,z8]),(0,[z6,z216,z89,z3,z4,z8]),(0,[z176,z0,z3,z267,z177,z8]),(0,[z227,z0,z1,z20,z3,z8]),(0,[z75,z0,z1,z335,z3,z8])],[(0,[z6,z3,z4,z8,z307,z372])],[(0,[z6,z0,z53,z225,z4,z8]),(0,[z6,z0,z20,z25,z53,z3])]],
   [[(0,[z769,z0,z1,z3,z4,z8]),(0,[z6,z0,z1,z20,z25,z43])],[(0,[z6,z18,z1,z375,z3,z4]),(0,[z770,z6,z1,z152,z4,z8]),(0,[z6,z0,z1,z62,z12,z130])],[(0,[z29,z0,z241,z3,z4,z8]),(1,[z6,z18,z14,z20,z8]),(0,[z227,z6,z0,z1,z20,z8]),(0,[z6,z0,z3,z4,z771,z8]),(0,[z6,z14,z3,z4,z261,z8]),(0,[z6,z0,z20,z25,z53,z8])],[(0,[z6,z0,z286,z53,z3,z8]),(0,[z0,z1,z3,z4,z8,z90]),(0,[z0,z1,z2,z277,z4,z8]),(0,[z6,z0,z1,z3,z4,z772]),(0,[z6,z0,z1,z25,z3,z156])],[(0,[z6,z33,z241,z3,z4,z8]),(0,[z6,z23,z1,z12,z3,z8])],[(0,[z6,z18,z1,z12,z89,z8]),(0,[z0,z1,z62,z3,z564,z4]),(0,[z6,z497,z3,z4,z462,z529]),(0,[z6,z0,z1,z20,z25,z49])],[(0,[z55,z56,z435,z3,z4,z8]),(0,[z6,z0,z16,z20,z3,z8]),(0,[z6,z673,z204,z3,z4,z8])],[(0,[z0,z2,z3,z243,z4,z8]),(0,[z0,z1,z3,z4,z8,z773]),(0,[z137,z23,z1,z3,z4,z8])],[(0,[z0,z1,z774,z3,z4,z8]),(0,[z6,z1,z775,z3,z4,z8])],[(0,[z6,z0,z1,z776,z3,z4]),(0,[z6,z252,z777,z3,z4,z8]),(0,[z29,z0,z1,z85,z355,z3]),(0,[z0,z778,z1,z3,z4,z8]),(0,[z362,z0,z3,z350,z4,z8])],[(0,[z29,z0,z1,z25,z3,z4]),(0,[z29,z0,z122,z3,z4,z8]),(0,[z6,z0,z216,z3,z4,z301]),(0,[z0,z1,z2,z3,z210,z4]),(0,[z6,z38,z89,z3,z4,z8]),(0,[z6,z1,z89,z4,z8,z779]),(0,[z6,z0,z780,z3,z4,z8]),(0,[z6,z0,z14,z20,z49,z8]),(0,[z357,z781,z1,z3,z4,z8]),(0,[z782,z0,z1,z3,z4,z8]),(0,[z0,z1,z3,z783,z4,z8]),(0,[z6,z784,z1,z3,z4,z8])],[(0,[z6,z0,z785,z3,z4,z8]),(0,[z6,z0,z1,z786,z4,z8]),(1,[z357,z0,z1,z20,z8])],[(0,[z0,z1,z787,z3,z4,z8]),(0,[z6,z0,z3,z4,z8,z788]),(0,[z789,z0,z1,z3,z4,z8])],[(0,[z29,z0,z1,z13,z4,z8]),(0,[z6,z642,z89,z3,z4,z8]),(0,[z6,z0,z14,z67,z4,z8]),(0,[z0,z1,z20,z3,z317,z8])],[(0,[z6,z0,z284,z12,z3,z8]),(0,[z6,z114,z1,z189,z3,z4])],[(0,[z29,z480,z1,z3,z4,z8]),(0,[z29,z1,z3,z187,z4,z8]),(0,[z6,z0,z790,z3,z4,z8]),(0,[z29,z0,z1,z20,z358,z8]),(0,[z6,z0,z1,z25,z3,z40]),(0,[z6,z0,z1,z3,z791,z8]),(0,[z6,z0,z1,z792,z3,z44])],[(0,[z65,z6,z0,z14,z20,z8]),(0,[z6,z0,z793,z3,z4,z8]),(0,[z6,z53,z3,z87,z4,z8]),(0,[z6,z0,z57,z12,z3,z8])],[(0,[z0,z1,z80,z2,z3,z8]),(0,[z218,z0,z1,z794,z3,z8]),(0,[z6,z89,z3,z350,z4,z8]),(0,[z6,z231,z0,z1,z34,z8]),(0,[z6,z0,z1,z795,z3,z8]),(0,[z273,z1,z3,z4,z8,z386])],[(0,[z6,z0,z796,z3,z4,z8]),(0,[z6,z0,z797,z3,z4,z8]),(0,[z6,z18,z1,z798,z4,z8]),(0,[z6,z0,z799,z3,z4,z8]),(0,[z6,z0,z424,z1,z20,z8]),(0,[z6,z0,z25,z3,z243,z4])],[(0,[z1,z595,z2,z3,z4,z8]),(0,[z30,z321,z10,z3,z4,z8]),(0,[z488,z6,z0,z3,z4,z8]),(0,[z6,z0,z1,z20,z34,z8]),(0,[z357,z1,z89,z3,z4,z8]),(0,[z6,z0,z67,z236,z4,z8]),(0,[z270,z0,z3,z4,z8,z117])],[(0,[z55,z1,z3,z4,z8,z800]),(0,[z29,z0,z421,z3,z4,z8]),(0,[z0,z1,z801,z3,z4,z8]),(0,[z6,z18,z3,z802,z4,z8]),(0,[z6,z1,z297,z3,z35,z8]),(0,[z155,z0,z1,z12,z3,z8])],[(0,[z29,z0,z1,z20,z92,z8]),(0,[z6,z0,z1,z803,z4,z8]),(0,[z6,z0,z1,z20,z25,z89]),(0,[z6,z424,z3,z87,z4,z8])],[(0,[z6,z0,z804,z3,z4,z8]),(0,[z0,z1,z3,z161,z177,z8]),(0,[z0,z1,z3,z805,z4,z8]),(0,[z6,z18,z1,z20,z49,z8]),(0,[z6,z18,z50,z1,z20,z8]),(0,[z6,z440,z1,z3,z4,z806]),(0,[z807,z0,z1,z3,z4,z8]),(0,[z6,z0,z12,z3,z8,z109]),(0,[z6,z0,z1,z92,z4,z180]),(0,[z6,z23,z1,z3,z150,z8])],[(0,[z29,z0,z1,z3,z4,z8]),(0,[z6,z56,z89,z3,z4,z8]),(0,[z29,z0,z1,z377,z4,z8]),(0,[z6,z0,z1,z102,z3,z4]),(0,[z6,z0,z101,z12,z3,z8]),(1,[z6,z0,z424,z20,z8])],[(0,[z6,z0,z1,z20,z221,z8]),(0,[z6,z0,z1,z808,z4,z8]),(0,[z6,z1,z12,z92,z187,z8])],[(0,[z176,z6,z0,z1,z221,z8]),(0,[z6,z1,z3,z809,z4,z8]),(0,[z6,z18,z1,z67,z4,z8]),(0,[z6,z18,z0,z20,z53,z8]),(0,[z6,z0,z53,z67,z4,z8]),(1,[z6,z0,z14,z20,z25]),(0,[z810,z0,z1,z3,z4,z8])],[(0,[z29,z0,z1,z25,z12,z3]),(0,[z0,z1,z2,z64,z4,z8]),(0,[z6,z0,z3,z4,z8,z811])],[(0,[z6,z0,z1,z62,z247,z4]),(0,[z6,z1,z20,z812,z3,z8]),(0,[z78,z6,z0,z1,z20,z25])],[(0,[z6,z18,z14,z53,z4,z8]),(0,[z6,z0,z1,z813,z3,z4]),(0,[z6,z0,z14,z20,z8,z369]),(0,[z6,z0,z1,z20,z25,z117]),(0,[z6,z0,z424,z20,z130,z8]),(0,[z6,z0,z20,z3,z243,z8])],[(0,[z6,z0,z1,z256,z80,z3]),(0,[z270,z0,z3,z107,z4,z8]),(0,[z0,z1,z20,z3,z8,z90]),(0,[z6,z814,z1,z3,z4,z8])],[(0,[z6,z1,z3,z232,z815,z8]),(0,[z444,z480,z0,z3,z4,z8]),(0,[z6,z18,z101,z3,z4,z8]),(0,[z18,z1,z3,z4,z271,z8])],[(0,[z444,z0,z816,z3,z4,z8]),(0,[z6,z0,z1,z817,z3,z8]),(0,[z100,z0,z715,z3,z4,z8]),(0,[z6,z1,z604,z3,z4,z8]),(0,[z6,z0,z1,z3,z818,z8]),(0,[z6,z0,z121,z1,z20,z8])]],
   [[(0,[z6,z251,z0,z1,z20,z25]),(0,[z0,z1,z67,z4,z106,z8]),(0,[z6,z1,z3,z441,z35,z8]),(0,[z6,z464,z1,z3,z4,z8])],[(0,[z29,z53,z89,z3,z4,z8]),(0,[z6,z1,z3,z819,z4,z8]),(0,[z6,z0,z1,z820,z4,z8]),(0,[z821,z0,z1,z3,z4,z8]),(0,[z6,z18,z206,z3,z4,z8]),(0,[z6,z0,z1,z159,z62,z3]),(0,[z6,z0,z511,z3,z339,z8]),(0,[z163,z1,z89,z3,z4,z8]),(0,[z6,z1,z20,z25,z89,z3]),(0,[z6,z440,z1,z3,z4,z822]),(0,[z6,z0,z3,z225,z4,z8]),(0,[z6,z0,z97,z243,z4,z8]),(0,[z6,z0,z20,z130,z83,z8])],[(0,[z6,z0,z1,z823,z4,z8]),(0,[z6,z497,z1,z3,z37,z4]),(0,[z6,z0,z481,z3,z8,z509])],[(0,[z18,z1,z2,z103,z4,z8]),(0,[z6,z139,z0,z206,z20,z8]),(0,[z6,z1,z3,z824,z4,z8]),(0,[z6,z72,z53,z3,z4,z8]),(0,[z6,z0,z825,z582,z3,z8])],[(0,[z6,z1,z20,z25,z89,z8]),(0,[z6,z0,z1,z84,z12,z3]),(0,[z6,z0,z1,z20,z285,z8])],[(0,[z6,z826,z1,z3,z4,z8]),(0,[z6,z18,z1,z20,z3,z8]),(0,[z6,z139,z0,z1,z20,z8])],[(0,[z26,z1,z89,z3,z4,z302]),(0,[z0,z14,z3,z827,z4,z8]),(0,[z828,z0,z1,z3,z4,z8])],[(0,[z6,z1,z3,z428,z4,z8]),(0,[z6,z111,z1,z12,z3,z8]),(0,[z0,z1,z2,z614,z4,z8]),(0,[z0,z1,z563,z3,z4,z8]),(0,[z6,z0,z829,z3,z4,z8]),(0,[z6,z0,z1,z20,z3,z174])],[(0,[z6,z0,z1,z830,z3,z8]),(0,[z176,z0,z1,z3,z177,z8]),(0,[z176,z6,z0,z14,z20,z8]),(0,[z6,z0,z3,z4,z8,z831]),(0,[z18,z1,z3,z4,z489,z8]),(0,[z6,z0,z1,z25,z377,z4])],[(0,[z6,z832,z1,z3,z4,z8]),(0,[z6,z252,z3,z4,z833,z8]),(0,[z73,z781,z1,z3,z4,z8])],[(0,[z162,z6,z0,z1,z20,z8]),(0,[z6,z0,z14,z195,z20,z8]),(0,[z6,z0,z165,z834,z3,z8]),(0,[z6,z0,z1,z835,z3,z8]),(0,[z6,z0,z1,z4,z8,z836])],[(0,[z55,z837,z1,z3,z4,z8]),(0,[z6,z0,z1,z838,z3,z4]),(0,[z29,z0,z1,z3,z839,z8]),(0,[z0,z511,z2,z3,z4,z8]),(0,[z6,z18,z157,z1,z20,z8]),(0,[z6,z231,z1,z3,z232,z8]),(0,[z6,z0,z14,z20,z21,z8]),(0,[z6,z205,z14,z3,z4,z8]),(0,[z1,z3,z827,z37,z4,z8])],[(0,[z6,z1,z190,z89,z3,z8])],[(0,[z6,z840,z1,z3,z4,z8]),(0,[z6,z1,z3,z841,z4,z8]),(0,[z6,z1,z842,z3,z4,z8]),(0,[z6,z0,z1,z3,z4,z207]),(0,[z343,z6,z0,z14,z20,z8]),(0,[z6,z1,z843,z3,z4,z8]),(0,[z6,z0,z844,z3,z4,z8])],[(1,[z6,z0,z1,z20,z5]),(0,[z0,z3,z4,z8,z509,z259]),(0,[z845,z0,z1,z3,z4,z8])],[(0,[z6,z0,z1,z3,z846,z8]),(0,[z29,z0,z1,z20,z8,z52]),(0,[z6,z0,z1,z3,z4,z847]),(0,[z6,z0,z848,z3,z4,z8]),(0,[z6,z0,z1,z152,z4,z8])],[(0,[z29,z0,z1,z62,z3,z4]),(0,[z227,z0,z1,z92,z4,z8]),(0,[z849,z0,z1,z3,z4,z8]),(0,[z6,z205,z1,z12,z3,z8]),(0,[z6,z850,z1,z25,z3,z4])],[(0,[z6,z851,z1,z3,z4,z8]),(0,[z6,z852,z1,z3,z4,z8]),(0,[z6,z0,z1,z3,z853,z8]),(0,[z6,z1,z25,z3,z4,z386]),(0,[z0,z134,z3,z4,z8,z259])],[(0,[z6,z0,z1,z20,z854,z8]),(0,[z6,z0,z855,z3,z4,z8]),(0,[z73,z1,z89,z3,z4,z8])],[(0,[z0,z16,z2,z3,z4,z8]),(0,[z0,z1,z189,z2,z3,z4])],[(0,[z6,z417,z69,z3,z4,z8]),(0,[z6,z1,z856,z3,z4,z8]),(0,[z273,z18,z1,z3,z4,z8]),(0,[z273,z0,z53,z3,z4,z8])],[(0,[z6,z132,z303,z3,z4,z8]),(0,[z0,z1,z3,z857,z4,z8]),(0,[z6,z0,z1,z3,z4,z858])],[(0,[z6,z31,z1,z89,z4,z8]),(0,[z6,z18,z1,z195,z20,z8]),(0,[z6,z18,z92,z243,z4,z8]),(0,[z6,z0,z1,z92,z4,z285])],[(0,[z0,z384,z654,z3,z4,z8]),(0,[z185,z1,z2,z3,z4,z8]),(0,[z859,z18,z1,z3,z4,z8]),(0,[z860,z0,z1,z3,z4,z8]),(0,[z6,z205,z53,z3,z4,z8]),(0,[z0,z1,z62,z861,z3,z4])],[(0,[z6,z0,z286,z69,z3,z8]),(0,[z0,z1,z34,z2,z4,z8]),(0,[z6,z0,z1,z862,z3,z4]),(0,[z6,z1,z152,z89,z4,z8])],[(0,[z55,z422,z1,z3,z4,z8]),(0,[z29,z0,z1,z10,z20,z8]),(0,[z6,z18,z1,z3,z287,z8]),(0,[z6,z0,z53,z3,z287,z8]),(0,[z0,z2,z3,z4,z8,z529]),(0,[z0,z73,z53,z3,z4,z8])],[(0,[z6,z0,z327,z3,z4,z8]),(0,[z29,z0,z1,z20,z462,z8]),(0,[z6,z0,z1,z863,z3,z4]),(0,[z6,z62,z53,z89,z3,z4])],[(0,[z6,z0,z1,z3,z4,z864]),(0,[z6,z0,z1,z25,z3,z287]),(0,[z6,z0,z53,z3,z4,z865]),(0,[z6,z0,z401,z53,z3,z8])],[(0,[z6,z1,z595,z3,z4,z8]),(0,[z6,z0,z1,z3,z866,z8]),(0,[z6,z0,z593,z3,z4,z260]),(0,[z450,z0,z1,z358,z3,z8])],[(0,[z0,z1,z266,z2,z4,z8]),(0,[z6,z0,z1,z3,z4,z867]),(0,[z6,z0,z1,z3,z4,z868]),(0,[z137,z0,z3,z83,z4,z8])],[(0,[z6,z18,z38,z103,z4,z8]),(0,[z534,z1,z89,z3,z4,z8]),(0,[z6,z0,z19,z59,z3,z4])],[(0,[z66,z118,z1,z3,z4,z8]),(0,[z6,z0,z715,z14,z20,z8]),(0,[z6,z0,z1,z213,z3,z8])]],
   [[(0,[z29,z0,z14,z20,z3,z8]),(0,[z131,z0,z1,z2,z287,z8]),(0,[z18,z0,z1,z20,z2,z8]),(0,[z6,z0,z247,z869,z4,z8]),(0,[z6,z0,z25,z3,z350,z4])],[(0,[z29,z1,z89,z92,z4,z8]),(0,[z0,z1,z3,z4,z870,z8]),(0,[z6,z0,z1,z221,z47,z4]),(0,[z6,z871,z1,z3,z4,z8]),(0,[z0,z1,z3,z872,z4,z8]),(0,[z0,z1,z62,z3,z4,z90]),(0,[z6,z143,z3,z4,z8,z104])],[(0,[z444,z557,z654,z3,z4,z8]),(0,[z29,z0,z1,z68,z315,z8]),(0,[z6,z1,z3,z873,z4,z8]),(0,[z6,z111,z216,z3,z4,z8]),(0,[z0,z73,z1,z3,z40,z8]),(0,[z6,z0,z165,z1,z20,z25])],[(0,[z6,z0,z1,z3,z4,z874]),(0,[z6,z0,z1,z17,z12,z3]),(0,[z0,z1,z3,z47,z4,z302])],[(0,[z55,z875,z1,z3,z4,z8]),(0,[z29,z233,z0,z1,z20,z8]),(0,[z876,z0,z1,z3,z4,z8]),(0,[z6,z116,z1,z25,z3,z4])],[(0,[z29,z29,z0,z1,z20,z8]),(0,[z18,z1,z25,z2,z3,z4]),(0,[z6,z0,z1,z20,z256,z3]),(0,[z6,z0,z1,z3,z877,z8]),(0,[z6,z0,z878,z25,z3,z4]),(0,[z6,z23,z1,z25,z3,z4])],[(0,[z6,z46,z1,z247,z4,z8]),(0,[z6,z0,z1,z3,z4,z879]),(0,[z6,z252,z9,z3,z4,z8]),(0,[z6,z0,z1,z3,z108,z8]),(0,[z6,z1,z3,z880,z4,z8]),(0,[z6,z881,z1,z3,z4,z8])],[(0,[z100,z0,z3,z4,z8,z882]),(0,[z6,z18,z1,z256,z103,z4]),(0,[z6,z0,z14,z80,z3,z8]),(0,[z0,z1,z3,z883,z4,z8]),(0,[z6,z0,z1,z884,z3,z4]),(0,[z6,z0,z885,z3,z4,z8]),(0,[z845,z0,z1,z62,z3,z4])],[(0,[z6,z417,z1,z286,z3,z8]),(0,[z6,z0,z1,z68,z62,z3]),(0,[z419,z0,z1,z20,z3,z8])],[(0,[z29,z0,z743,z1,z20,z8]),(0,[z886,z29,z0,z1,z20,z8]),(0,[z6,z497,z1,z34,z4,z8]),(0,[z6,z0,z62,z53,z3,z4]),(0,[z6,z0,z1,z24,z3,z86]),(0,[z887,z6,z1,z3,z4,z8])],[(0,[z6,z0,z888,z3,z4,z8]),(0,[z6,z251,z9,z3,z4,z8]),(0,[z6,z0,z20,z3,z350,z8])],[(0,[z55,z1,z414,z3,z4,z8]),(0,[z6,z0,z1,z20,z577,z8]),(0,[z6,z18,z122,z92,z4,z8]),(0,[z6,z0,z14,z20,z62,z4]),(0,[z6,z889,z53,z3,z4,z8]),(0,[z0,z1,z787,z152,z4,z8]),(0,[z6,z1,z20,z3,z261,z8])],[(0,[z444,z6,z18,z1,z20,z8]),(0,[z29,z0,z1,z501,z4,z8]),(0,[z29,z18,z1,z20,z3,z8])],[(0,[z890,z0,z891,z3,z4,z8]),(0,[z29,z0,z1,z3,z156,z8]),(0,[z6,z0,z1,z25,z892,z4]),(0,[z6,z0,z1,z3,z4,z456]),(0,[z6,z0,z14,z59,z3,z4]),(0,[z6,z497,z1,z893,z3,z4]),(0,[z6,z0,z894,z895,z3,z4])],[(0,[z6,z0,z340,z221,z4,z8]),(0,[z6,z133,z89,z3,z4,z8]),(0,[z6,z0,z122,z12,z92,z8]),(0,[z6,z0,z896,z3,z4,z8])],[(0,[z6,z0,z1,z3,z4,z897]),(0,[z18,z1,z20,z2,z3,z8]),(0,[z6,z0,z284,z25,z3,z4]),(0,[z6,z0,z14,z24,z20,z8]),(0,[z6,z898,z1,z3,z4,z8]),(0,[z0,z1,z899,z3,z4,z8]),(0,[z6,z0,z50,z3,z900,z4]),(0,[z6,z0,z157,z1,z20,z25]),(0,[z6,z0,z1,z266,z3,z43]),(0,[z525,z1,z3,z4,z8,z211])],[(0,[z55,z629,z1,z3,z4,z8]),(0,[z100,z0,z255,z20,z3,z8]),(0,[z1,z20,z89,z2,z3,z8]),(0,[z901,z0,z1,z3,z4,z8])],[(0,[z29,z0,z3,z902,z4,z8]),(0,[z29,z75,z0,z1,z20,z8]),(0,[z6,z116,z1,z3,z4,z8]),(0,[z357,z18,z1,z3,z4,z8]),(0,[z18,z1,z3,z4,z106,z8]),(0,[z268,z0,z1,z20,z3,z8]),(0,[z6,z0,z14,z97,z20,z8]),(0,[z6,z0,z14,z157,z20,z8]),(0,[z903,z0,z1,z3,z4,z8]),(0,[z357,z0,z53,z3,z4,z8]),(0,[z6,z0,z57,z25,z3,z4])],[(0,[z0,z2,z3,z4,z8,z509]),(0,[z6,z0,z1,z904,z3,z8]),(0,[z6,z1,z115,z89,z3,z8]),(0,[z1,z89,z3,z292,z4,z8]),(0,[z6,z781,z53,z3,z4,z8]),(0,[z6,z0,z134,z12,z3,z8])],[(0,[z6,z905,z1,z3,z4,z8]),(0,[z6,z1,z3,z4,z906,z8]),(0,[z6,z186,z0,z1,z3,z4]),(1,[z6,z143,z1,z20,z8]),(0,[z6,z0,z1,z20,z375,z54]),(0,[z6,z0,z907,z12,z3,z8])],[(0,[z6,z30,z908,z3,z4,z8]),(0,[z0,z909,z1,z3,z4,z8]),(0,[z167,z0,z14,z3,z4,z8]),(0,[z910,z0,z1,z20,z3,z8]),(0,[z6,z1,z911,z3,z4,z8])],[(0,[z6,z1,z3,z912,z4,z8]),(0,[z0,z1,z3,z827,z4,z8]),(0,[z6,z0,z913,z3,z4,z8]),(0,[z0,z1,z541,z3,z4,z79]),(0,[z6,z657,z18,z1,z20,z8]),(0,[z70,z1,z89,z3,z4,z8]),(0,[z6,z0,z1,z20,z25,z44])],[(0,[z29,z0,z1,z152,z4,z8]),(0,[z6,z0,z206,z1,z20,z8]),(0,[z6,z0,z1,z3,z4,z344]),(0,[z6,z0,z914,z3,z4,z8])],[(0,[z0,z1,z569,z3,z160,z8]),(0,[z6,z1,z164,z3,z459,z4]),(0,[z6,z0,z1,z915,z3,z4]),(0,[z0,z1,z3,z916,z4,z8])],[(0,[z0,z1,z2,z3,z4,z207])],[(0,[z6,z0,z1,z3,z4,z917]),(0,[z6,z0,z918,z3,z4,z8]),(0,[z6,z18,z1,z919,z4,z8]),(0,[z6,z0,z3,z107,z920,z8]),(0,[z6,z114,z1,z25,z3,z4]),(0,[z167,z0,z1,z12,z3,z8]),(0,[z6,z0,z921,z3,z4,z8]),(0,[z6,z0,z42,z25,z3,z4])],[(0,[z29,z0,z1,z922,z4,z8]),(0,[z163,z1,z3,z459,z4,z8]),(0,[z0,z53,z3,z292,z4,z8]),(0,[z6,z0,z25,z4,z509,z52])],[(0,[z6,z0,z1,z3,z923,z8]),(0,[z6,z18,z1,z24,z20,z8]),(0,[z497,z1,z3,z4,z462,z317]),(0,[z245,z6,z0,z14,z20,z8]),(0,[z924,z0,z1,z3,z4,z8]),(0,[z6,z53,z3,z37,z4,z8]),(0,[z6,z0,z1,z12,z92,z8])],[(0,[z6,z0,z925,z3,z4,z8]),(0,[z6,z0,z14,z255,z20,z8]),(0,[z6,z132,z1,z3,z4,z304]),(0,[z362,z0,z1,z3,z4,z8]),(0,[z26,z0,z1,z3,z827,z4]),(0,[z6,z18,z1,z20,z43,z8]),(0,[z6,z0,z1,z62,z291,z4])],[(0,[z29,z1,z89,z2,z4,z8]),(0,[z6,z0,z14,z3,z356,z8]),(0,[z926,z0,z1,z3,z4,z8]),(0,[z6,z72,z97,z53,z4,z8]),(0,[z6,z0,z57,z64,z4,z8])],[(0,[z29,z6,z0,z1,z68,z8]),(0,[z6,z0,z14,z20,z12,z8]),(0,[z6,z1,z3,z210,z4,z408])],[(0,[z6,z0,z3,z4,z927,z8]),(0,[z6,z1,z3,z4,z8,z928]),(0,[z6,z0,z14,z20,z2,z8]),(0,[z163,z18,z1,z3,z4,z8]),(0,[z6,z0,z1,z929,z3,z8]),(0,[z163,z0,z53,z3,z4,z8]),(0,[z6,z0,z825,z1,z20,z8]),(0,[z6,z881,z1,z62,z3,z4]),(0,[z0,z424,z3,z292,z4,z8])]],
   [[(0,[z6,z0,z930,z3,z4,z8]),(0,[z29,z0,z1,z34,z4,z8]),(0,[z29,z0,z1,z20,z85,z8]),(0,[z218,z0,z1,z3,z161,z8]),(0,[z61,z0,z1,z25,z3,z4]),(0,[z167,z18,z1,z3,z4,z8]),(0,[z6,z0,z80,z53,z3,z8]),(0,[z6,z0,z1,z3,z4,z931]),(0,[z6,z0,z1,z3,z4,z338]),(0,[z0,z1,z3,z932,z4,z8]),(0,[z6,z1,z3,z4,z8,z806]),(0,[z6,z53,z3,z4,z8,z306]),(0,[z167,z0,z53,z3,z4,z8]),(0,[z0,z1,z933,z12,z3,z8]),(0,[z6,z0,z1,z25,z64,z4])],[(0,[z6,z934,z0,z3,z4,z8]),(0,[z0,z1,z3,z935,z4,z8]),(0,[z6,z0,z936,z3,z4,z8]),(0,[z6,z0,z1,z92,z40,z8]),(0,[z6,z23,z0,z1,z20,z8])],[(0,[z6,z0,z937,z1,z20,z8]),(0,[z6,z0,z1,z221,z62,z4]),(0,[z938,z0,z1,z3,z4,z8]),(0,[z6,z0,z1,z62,z80,z3]),(0,[z6,z33,z1,z34,z4,z8]),(0,[z6,z0,z3,z4,z260,z939]),(0,[z6,z0,z1,z940,z3,z8]),(0,[z6,z0,z1,z730,z3,z4]),(0,[z6,z0,z1,z25,z4,z941])],[(0,[z444,z6,z0,z1,z20,z25]),(0,[z942,z0,z255,z3,z4,z8]),(0,[z943,z0,z1,z34,z4,z8]),(0,[z6,z209,z14,z3,z4,z8])],[(0,[z29,z0,z1,z3,z4,z301]),(0,[z0,z1,z2,z3,z244,z8]),(0,[z6,z0,z102,z53,z3,z4]),(0,[z26,z18,z1,z3,z4,z302]),(0,[z26,z0,z53,z3,z4,z302]),(0,[z6,z0,z1,z944,z3,z8]),(0,[z0,z945,z1,z3,z4,z8]),(0,[z6,z0,z50,z3,z4,z117])],[],[(0,[z0,z1,z3,z4,z8,z946]),(0,[z26,z0,z1,z947,z3,z4]),(0,[z6,z948,z0,z3,z4,z8]),(0,[z6,z18,z1,z20,z25,z8]),(0,[z6,z18,z1,z25,z103,z4]),(0,[z6,z1,z89,z3,z150,z8]),(0,[z6,z0,z1,z3,z839,z5]),(0,[z6,z0,z42,z3,z4,z8]),(0,[z6,z0,z276,z659,z3,z4])],[(0,[z29,z0,z1,z20,z949,z8]),(0,[z890,z6,z0,z14,z20,z8])],[(0,[z6,z111,z1,z25,z3,z4]),(0,[z6,z209,z1,z12,z3,z8]),(0,[z6,z1,z20,z130,z87,z8]),(0,[z6,z262,z1,z12,z3,z8]),(0,[z0,z1,z25,z3,z4,z259])],[(0,[z6,z0,z1,z3,z950,z8]),(0,[z0,z1,z3,z951,z4,z8]),(0,[z0,z14,z12,z2,z3,z8]),(0,[z6,z0,z25,z3,z4,z372]),(0,[z6,z133,z3,z4,z8,z386]),(0,[z6,z1,z62,z3,z37,z4])],[(0,[z6,z0,z1,z3,z4,z512]),(0,[z6,z0,z1,z609,z3,z4]),(0,[z227,z0,z1,z12,z3,z8]),(0,[z6,z952,z89,z3,z4,z8]),(0,[z6,z1,z481,z89,z3,z8]),(0,[z0,z953,z53,z3,z4,z8]),(0,[z6,z0,z170,z152,z4,z8]),(0,[z6,z116,z1,z62,z3,z4]),(0,[z6,z0,z1,z20,z8,z756]),(0,[z6,z0,z1,z91,z3,z4]),(0,[z400,z0,z1,z3,z4,z8])],[(0,[z6,z0,z954,z3,z4,z8]),(0,[z450,z0,z1,z3,z955,z8]),(0,[z6,z0,z3,z107,z956,z8]),(0,[z6,z0,z1,z3,z957,z8]),(0,[z534,z0,z3,z243,z4,z8])],[(0,[z218,z0,z1,z62,z3,z160]),(0,[z958,z0,z1,z3,z4,z8]),(0,[z6,z0,z959,z1,z20,z8]),(0,[z6,z349,z1,z20,z3,z8]),(0,[z6,z0,z960,z3,z4,z8])],[(0,[z6,z0,z511,z20,z3,z8]),(0,[z6,z1,z3,z961,z4,z8]),(0,[z6,z0,z53,z4,z8,z756]),(0,[z6,z0,z3,z900,z49,z8]),(0,[z6,z1,z25,z92,z187,z4]),(0,[z6,z1,z911,z62,z3,z4]),(0,[z137,z1,z3,z87,z4,z8])],[],[(0,[z6,z0,z45,z3,z4,z8]),(0,[z6,z0,z14,z20,z315,z8]),(0,[z0,z1,z962,z3,z4,z8]),(0,[z6,z0,z14,z62,z92,z4]),(0,[z6,z209,z53,z3,z4,z8]),(0,[z6,z0,z1,z20,z266,z8])],[(0,[z29,z0,z62,z53,z3,z4]),(0,[z525,z1,z2,z3,z4,z8]),(0,[z265,z6,z1,z3,z4,z8]),(0,[z6,z1,z3,z232,z8,z963]),(0,[z6,z53,z3,z4,z408,z8]),(0,[z6,z0,z95,z3,z4,z260]),(0,[z964,z0,z1,z12,z3,z8])],[(0,[z29,z0,z1,z62,z25,z4]),(0,[z965,z1,z2,z3,z4,z8]),(0,[z6,z251,z966,z3,z4,z8]),(0,[z6,z252,z3,z4,z967,z8]),(0,[z6,z143,z1,z375,z3,z4]),(0,[z137,z0,z1,z62,z130,z4])],[(0,[z29,z30,z0,z1,z20,z8]),(0,[z1,z2,z3,z4,z8,z188]),(0,[z6,z0,z968,z3,z4,z8]),(0,[z0,z1,z25,z3,z564,z4]),(0,[z6,z0,z159,z38,z3,z8]),(0,[z6,z1,z20,z89,z130,z8])],[(0,[z6,z0,z435,z1,z20,z25]),(0,[z6,z0,z16,z12,z3,z8]),(0,[z6,z0,z1,z20,z59,z3])],[(0,[z6,z0,z1,z62,z3,z356]),(0,[z6,z1,z969,z3,z4,z8]),(0,[z454,z0,z1,z20,z3,z8]),(0,[z6,z0,z1,z970,z3,z4])],[(0,[z65,z1,z3,z971,z4,z8]),(0,[z100,z6,z18,z1,z20,z8]),(0,[z6,z0,z1,z221,z12,z8]),(0,[z0,z1,z3,z972,z4,z8]),(0,[z6,z0,z25,z3,z4,z529]),(0,[z973,z6,z0,z3,z4,z8]),(0,[z6,z0,z1,z20,z25,z974]),(0,[z6,z0,z20,z3,z8,z109]),(0,[z362,z0,z1,z62,z3,z4])],[(0,[z6,z0,z1,z3,z975,z8]),(0,[z6,z0,z1,z976,z3,z4]),(1,[z29,z18,z1,z20,z8]),(0,[z579,z6,z1,z3,z4,z39]),(0,[z48,z0,z1,z25,z3,z4])],[(0,[z0,z14,z53,z2,z4,z8]),(0,[z533,z0,z1,z3,z4,z8]),(0,[z977,z0,z1,z3,z4,z8]),(0,[z6,z0,z1,z4,z611,z8])],[(0,[z29,z116,z1,z3,z4,z8]),(0,[z114,z1,z2,z3,z4,z8]),(0,[z6,z0,z133,z3,z4,z285]),(0,[z362,z0,z1,z3,z43,z44])],[(0,[z29,z0,z1,z3,z4,z5]),(0,[z6,z1,z89,z3,z174,z4])],[(0,[z6,z0,z978,z3,z4,z8]),(0,[z131,z6,z0,z1,z20,z25]),(0,[z1,z432,z89,z3,z4,z8]),(0,[z6,z979,z1,z3,z4,z8])],[(0,[z66,z1,z3,z4,z980,z8]),(0,[z0,z1,z256,z2,z3,z4]),(0,[z26,z6,z0,z14,z20,z8]),(0,[z6,z18,z1,z62,z92,z4]),(0,[z0,z1,z3,z4,z8,z142])],[(0,[z0,z1,z460,z2,z3,z4]),(0,[z6,z0,z303,z25,z3,z4]),(0,[z6,z0,z1,z20,z4,z301]),(0,[z534,z18,z1,z3,z4,z8]),(0,[z0,z1,z20,z3,z564,z8]),(0,[z534,z0,z53,z3,z4,z8]),(0,[z6,z1,z3,z87,z150,z8])],[(0,[z6,z0,z216,z3,z356,z8]),(0,[z6,z632,z1,z3,z4,z8]),(0,[z6,z0,z1,z62,z305,z4])],[(0,[z6,z0,z62,z69,z3,z4]),(0,[z981,z0,z1,z3,z4,z8]),(0,[z6,z30,z3,z982,z4,z8]),(0,[z6,z0,z3,z43,z109,z44])],[(0,[z6,z18,z1,z436,z4,z8]),(0,[z29,z18,z1,z92,z4,z8]),(0,[z29,z0,z14,z25,z4,z8]),(0,[z29,z0,z53,z92,z4,z8]),(0,[z131,z6,z0,z1,z20,z62]),(0,[z6,z983,z1,z3,z4,z8]),(0,[z6,z984,z18,z1,z20,z8]),(0,[z6,z497,z0,z14,z20,z8]),(0,[z6,z114,z1,z62,z3,z4]),(0,[z6,z0,z42,z62,z3,z4])]],
   [[(0,[z6,z0,z1,z3,z4,z985]),(0,[z6,z1,z375,z89,z3,z4]),(0,[z6,z0,z1,z20,z498,z8]),(0,[z6,z3,z4,z8,z109,z188])],[(0,[z6,z0,z1,z3,z4,z986]),(0,[z6,z0,z1,z987,z3,z4]),(0,[z6,z0,z988,z3,z4,z8]),(0,[z0,z1,z2,z3,z4,z344]),(0,[z18,z1,z3,z4,z197,z8]),(0,[z6,z33,z1,z3,z989,z8]),(0,[z6,z0,z170,z3,z108,z8]),(0,[z0,z1,z12,z3,z271,z8])],[(0,[z29,z0,z1,z12,z92,z8]),(0,[z6,z0,z1,z3,z4,z990]),(0,[z6,z0,z3,z4,z8,z991]),(0,[z6,z0,z1,z3,z4,z992]),(0,[z6,z0,z189,z53,z3,z4]),(0,[z6,z0,z1,z993,z3,z8]),(0,[z6,z544,z1,z20,z3,z8]),(0,[z6,z0,z1,z20,z25,z434])],[(0,[z29,z0,z284,z3,z4,z8]),(0,[z6,z1,z247,z994,z4,z8]),(0,[z6,z1,z3,z232,z995,z8]),(0,[z6,z0,z1,z3,z4,z996])],[(0,[z6,z56,z0,z20,z3,z8]),(0,[z660,z0,z1,z3,z4,z8]),(0,[z6,z33,z0,z1,z34,z8]),(0,[z0,z1,z3,z4,z8,z997])],[(0,[z131,z6,z132,z1,z20,z8]),(0,[z6,z0,z469,z3,z4,z8])],[(0,[z0,z1,z256,z3,z564,z4])],[(0,[z6,z998,z1,z3,z4,z8]),(0,[z6,z0,z1,z247,z4,z8]),(0,[z6,z0,z1,z62,z999,z4])],[(0,[z55,z1000,z1,z3,z4,z8]),(0,[z6,z0,z1,z1001,z4,z8]),(0,[z29,z0,z12,z53,z3,z8]),(0,[z29,z0,z1,z20,z8,z974]),(0,[z6,z1,z1002,z3,z4,z8]),(0,[z270,z1,z89,z3,z4,z8]),(0,[z6,z0,z3,z4,z8,z196]),(0,[z6,z0,z12,z3,z83,z8]),(0,[z6,z1,z62,z3,z187,z4])],[(0,[z6,z0,z303,z3,z4,z8]),(0,[z444,z0,z937,z3,z4,z8]),(0,[z0,z1,z68,z2,z3,z8]),(0,[z6,z0,z1,z68,z25,z3]),(0,[z0,z1003,z1,z3,z4,z8]),(0,[z6,z0,z170,z14,z20,z8]),(0,[z6,z72,z1,z3,z4,z41]),(0,[z6,z1004,z1,z20,z3,z8]),(0,[z6,z0,z1,z20,z62,z54])],[(0,[z233,z0,z1,z353,z3,z4]),(0,[z218,z0,z1,z3,z1005,z8]),(0,[z6,z33,z1,z3,z171,z8]),(0,[z6,z0,z14,z20,z272,z8])],[(0,[z6,z557,z1,z20,z3,z8]),(0,[z0,z69,z2,z3,z4,z8]),(0,[z6,z0,z1,z3,z1006,z4]),(0,[z6,z0,z1,z3,z43,z1007]),(0,[z6,z139,z1,z20,z89,z8]),(0,[z6,z0,z165,z3,z1008,z8]),(0,[z357,z0,z97,z53,z4,z8]),(0,[z0,z538,z53,z3,z4,z8]),(0,[z0,z1,z12,z3,z489,z8])],[(0,[z29,z0,z1,z20,z89,z8]),(0,[z29,z0,z165,z1,z20,z8]),(0,[z6,z1,z3,z232,z8,z391]),(0,[z0,z1,z190,z3,z172,z8]),(0,[z6,z0,z266,z53,z4,z8]),(0,[z6,z170,z3,z408,z49,z8]),(0,[z6,z116,z170,z3,z4,z8]),(0,[z6,z202,z1,z508,z3,z4])],[(0,[z29,z0,z3,z236,z4,z8]),(0,[z29,z114,z1,z3,z4,z8]),(1,[z29,z0,z1,z20,z25]),(0,[z29,z0,z42,z3,z4,z8]),(0,[z6,z18,z14,z3,z4,z8]),(0,[z1009,z0,z1,z3,z4,z8]),(0,[z6,z0,z3,z107,z8,z1010]),(0,[z6,z426,z1,z1011,z3,z4])],[(1,[z0,z1,z614,z4,z8]),(0,[z6,z0,z1012,z3,z4,z8]),(0,[z1,z2,z3,z4,z8,z386]),(0,[z1013,z6,z1,z221,z4,z8]),(0,[z6,z0,z14,z51,z4,z8])],[(0,[z29,z0,z1,z315,z4,z8]),(0,[z245,z6,z0,z198,z3,z8])],[(0,[z6,z0,z1,z3,z4,z1014]),(0,[z6,z0,z1,z20,z955,z8]),(0,[z6,z0,z1,z20,z717,z8]),(0,[z1015,z0,z1,z3,z4,z8]),(0,[z6,z1,z154,z1016,z4,z8]),(0,[z6,z567,z1,z20,z3,z8]),(0,[z886,z6,z0,z1,z3,z366])],[(0,[z29,z0,z1,z3,z4,z512]),(0,[z29,z0,z1,z91,z3,z4]),(0,[z233,z278,z1,z3,z4,z8]),(0,[z6,z1,z89,z3,z210,z4]),(0,[z6,z0,z590,z20,z3,z8]),(0,[z6,z23,z1,z20,z4,z8])],[(1,[z29,z0,z1,z20,z62]),(0,[z0,z2,z3,z350,z4,z8]),(0,[z6,z18,z1,z12,z3,z8])],[(0,[z6,z0,z1,z1017,z4,z8]),(0,[z1018,z0,z1,z3,z4,z8]),(0,[z6,z18,z139,z1,z20,z8]),(0,[z70,z0,z53,z3,z4,z8]),(0,[z6,z0,z1,z1019,z4,z8]),(0,[z6,z122,z3,z187,z4,z8])],[(0,[z131,z0,z14,z2,z4,z8]),(0,[z176,z0,z1,z25,z3,z177]),(0,[z6,z0,z1,z12,z3,z174])],[(0,[z0,z1,z2,z3,z4,z512]),(0,[z148,z6,z0,z1,z20,z8]),(0,[z6,z147,z0,z14,z20,z8])],[(0,[z6,z1020,z1,z3,z4,z8]),(0,[z6,z1,z3,z4,z8,z1021]),(0,[z6,z18,z1,z20,z272,z8]),(0,[z6,z0,z91,z3,z243,z4])],[(0,[z29,z0,z95,z3,z4,z260]),(0,[z6,z1,z889,z3,z4,z8]),(0,[z0,z1,z3,z1022,z4,z8]),(0,[z6,z1023,z0,z20,z3,z8])],[(0,[z6,z33,z0,z14,z20,z8]),(0,[z6,z209,z1,z154,z4,z8]),(0,[z0,z1024,z1,z3,z4,z8]),(0,[z6,z0,z1025,z3,z4,z8])],[(0,[z6,z18,z53,z3,z4,z8]),(0,[z219,z0,z1,z25,z3,z4]),(0,[z6,z0,z62,z3,z4,z109])],[(0,[z1026,z0,z1,z2,z4,z8]),(0,[z6,z18,z1,z20,z8,z565]),(1,[z6,z1,z3,z4,z806]),(0,[z6,z0,z14,z25,z53,z4]),(1,[z6,z0,z1,z20,z285])],[(0,[z29,z0,z53,z2,z4,z8]),(0,[z6,z147,z1,z3,z232,z8]),(0,[z6,z0,z14,z20,z20,z8]),(0,[z6,z0,z1,z115,z62,z3])],[(0,[z444,z0,z654,z25,z3,z4]),(0,[z6,z1027,z0,z3,z4,z8]),(0,[z176,z29,z0,z1,z20,z8]),(0,[z176,z0,z1,z3,z1007,z8]),(0,[z6,z0,z14,z20,z62,z3]),(0,[z270,z209,z1,z3,z4,z8]),(0,[z6,z0,z1,z62,z238,z4]),(0,[z6,z0,z1,z25,z12,z52]),(0,[z6,z1,z266,z4,z8,z188])],[(0,[z0,z1,z3,z4,z79,z1028]),(0,[z6,z0,z1,z1029,z4,z8]),(0,[z6,z0,z1,z62,z308,z4]),(0,[z98,z0,z1,z20,z3,z8]),(0,[z6,z0,z25,z968,z3,z4])],[(0,[z6,z0,z1,z20,z636,z8]),(0,[z29,z1030,z1,z3,z4,z8]),(0,[z1031,z0,z1,z3,z4,z8]),(0,[z29,z0,z1,z179,z4,z8]),(0,[z6,z0,z3,z4,z8,z104]),(0,[z6,z0,z191,z3,z4,z8])],[(0,[z6,z1,z12,z89,z92,z8]),(0,[z1032,z0,z385,z3,z4,z8]),(0,[z6,z0,z165,z3,z107,z8]),(0,[z6,z0,z1,z62,z12,z3])]],
   [[(0,[z6,z0,z1,z20,z513,z8]),(0,[z29,z0,z1,z1033,z3,z4])],[(0,[z444,z480,z654,z3,z4,z8]),(0,[z6,z0,z1,z3,z4,z1034]),(0,[z6,z0,z14,z20,z1008,z8]),(0,[z6,z0,z97,z1,z993,z8]),(0,[z6,z0,z50,z3,z4,z504])],[(0,[z65,z1035,z1,z3,z4,z8]),(0,[z6,z0,z1,z3,z1036,z8]),(0,[z6,z0,z303,z62,z3,z4]),(0,[z6,z1037,z1,z3,z4,z8])],[(0,[z6,z0,z1,z221,z25,z4]),(0,[z6,z615,z3,z588,z4,z8]),(0,[z6,z0,z97,z20,z53,z8]),(0,[z0,z1,z1038,z3,z4,z8])],[(0,[z6,z0,z14,z1,z20,z62]),(0,[z273,z143,z1,z3,z4,z8]),(0,[z6,z0,z1,z85,z433,z3])],[(0,[z65,z66,z1,z20,z3,z8]),(0,[z6,z0,z1,z3,z4,z1039])],[(0,[z444,z0,z1040,z3,z4,z8]),(0,[z6,z0,z1,z1041,z3,z4]),(0,[z6,z18,z14,z62,z3,z4]),(0,[z6,z0,z1,z3,z339,z8]),(0,[z6,z0,z895,z3,z572,z4]),(0,[z6,z0,z598,z20,z3,z8])],[(0,[z6,z0,z1,z1042,z3,z4]),(0,[z6,z0,z14,z1043,z4,z8]),(1,[z176,z0,z1,z221,z8]),(0,[z6,z18,z1,z20,z20,z8]),(0,[z137,z0,z1,z20,z3,z8])],[(0,[z6,z0,z3,z4,z1044,z8]),(0,[z6,z0,z1,z3,z1045,z4])],[(0,[z444,z0,z654,z3,z4,z8]),(0,[z6,z0,z1,z67,z244,z8]),(0,[z6,z1,z401,z3,z87,z8])],[(0,[z6,z1026,z0,z1,z20,z8]),(0,[z6,z46,z101,z3,z4,z8]),(0,[z6,z1,z3,z4,z8,z1046]),(0,[z6,z0,z1,z20,z346,z8]),(0,[z1047,z0,z1,z3,z4,z8]),(0,[z6,z0,z424,z3,z4,z8]),(0,[z6,z0,z14,z115,z94,z8])],[(0,[z139,z1,z89,z2,z4,z8]),(0,[z6,z0,z1,z217,z80,z3]),(1,[z6,z33,z1,z34,z8]),(0,[z6,z1,z3,z1048,z4,z8]),(0,[z0,z1,z3,z4,z8,z1049])],[(0,[z1,z2,z3,z459,z4,z8]),(0,[z6,z53,z3,z4,z8,z307]),(0,[z6,z18,z97,z1,z20,z8]),(0,[z6,z0,z1,z1050,z4,z8]),(0,[z6,z0,z1,z1051,z3,z4]),(0,[z6,z0,z157,z3,z107,z8]),(0,[z137,z6,z0,z1,z20,z8]),(0,[z6,z0,z133,z20,z3,z8])],[(0,[z6,z0,z69,z3,z4,z8]),(0,[z29,z0,z14,z12,z3,z8]),(0,[z0,z1,z62,z2,z130,z4]),(0,[z6,z0,z1,z3,z4,z1052]),(0,[z6,z1,z3,z1053,z4,z8])],[(0,[z29,z0,z1,z460,z315,z4]),(0,[z29,z0,z1,z247,z4,z8]),(0,[z6,z18,z3,z4,z8,z372]),(0,[z6,z0,z1054,z3,z4,z8]),(0,[z1055,z6,z14,z3,z4,z8]),(1,[z6,z0,z14,z115,z8])],[(0,[z6,z1056,z1,z3,z4,z8]),(0,[z29,z0,z3,z83,z4,z8]),(0,[z6,z0,z1,z62,z12,z92])],[(0,[z6,z146,z0,z20,z3,z8]),(0,[z6,z0,z1,z3,z1057,z8]),(0,[z29,z0,z303,z3,z4,z8]),(0,[z6,z0,z1,z3,z4,z304]),(0,[z419,z0,z14,z3,z4,z8]),(0,[z6,z0,z1,z3,z8,z1058])],[(0,[z6,z0,z293,z1,z25,z4]),(0,[z0,z1,z217,z3,z564,z4]),(0,[z6,z0,z1059,z3,z4,z8]),(0,[z0,z1,z401,z3,z292,z8])],[(0,[z6,z132,z1,z3,z287,z8]),(0,[z6,z1,z1060,z3,z4,z8]),(0,[z6,z1,z1061,z3,z4,z8]),(0,[z6,z0,z14,z77,z4,z8]),(0,[z6,z511,z89,z3,z4,z8]),(0,[z6,z1,z383,z89,z4,z8]),(0,[z6,z0,z1062,z3,z4,z8]),(0,[z6,z0,z14,z92,z4,z344]),(0,[z0,z1,z115,z3,z172,z8]),(0,[z0,z97,z73,z53,z4,z8]),(0,[z0,z1,z64,z4,z8,z211])],[(0,[z6,z1063,z0,z1,z20,z8]),(0,[z1064,z0,z1,z20,z3,z8]),(0,[z6,z1065,z1,z3,z4,z8])],[(0,[z29,z18,z14,z3,z4,z8]),(0,[z6,z0,z16,z25,z3,z4]),(0,[z131,z0,z216,z2,z4,z8]),(0,[z0,z1,z353,z3,z4,z1028]),(0,[z6,z1066,z1,z3,z4,z8]),(0,[z162,z6,z10,z3,z4,z8]),(0,[z0,z1,z12,z3,z106,z8])],[(1,[z444,z480,z3,z4,z8]),(0,[z0,z14,z1,z20,z2,z8]),(0,[z6,z1,z59,z89,z3,z4]),(0,[z419,z0,z1,z12,z3,z8]),(0,[z6,z0,z14,z20,z107,z8]),(0,[z431,z0,z1,z234,z3,z4])],[(0,[z6,z0,z14,z154,z4,z8]),(0,[z1067,z0,z1,z3,z4,z8]),(0,[z6,z0,z1,z20,z8,z54])],[(0,[z66,z1,z3,z4,z1068,z8]),(0,[z29,z0,z1,z20,z955,z8]),(0,[z6,z18,z1,z3,z174,z4]),(0,[z6,z0,z53,z3,z174,z4]),(0,[z357,z0,z1,z3,z4,z41]),(0,[z6,z0,z25,z3,z4,z1069]),(0,[z6,z205,z1,z481,z3,z8]),(0,[z6,z1,z62,z264,z3,z4]),(0,[z6,z1,z62,z3,z87,z4])],[(0,[z29,z0,z1,z286,z315,z8]),(0,[z6,z1,z3,z47,z428,z4]),(0,[z6,z781,z1,z3,z4,z41]),(0,[z736,z0,z1,z3,z4,z8]),(0,[z6,z0,z20,z3,z8,z104])],[(0,[z29,z0,z252,z1,z20,z8]),(0,[z29,z18,z1,z12,z3,z8]),(0,[z6,z1,z1070,z3,z4,z8]),(0,[z268,z0,z14,z3,z4,z8]),(0,[z1071,z6,z1,z3,z4,z8])],[(0,[z0,z1,z3,z614,z4,z8]),(0,[z0,z1,z335,z3,z8,z226]),(0,[z0,z469,z2,z3,z4,z8]),(0,[z176,z0,z1,z62,z3,z177]),(0,[z6,z18,z3,z4,z8,z529]),(1,[z6,z0,z3,z108,z8]),(0,[z6,z0,z1072,z3,z4,z8])],[(0,[z29,z0,z14,z130,z4,z8]),(0,[z6,z1,z460,z215,z3,z4]),(0,[z6,z0,z3,z1073,z4,z8]),(0,[z1,z89,z3,z564,z4,z8]),(0,[z6,z0,z1,z25,z486,z4])],[(0,[z6,z0,z1074,z3,z4,z8]),(0,[z6,z0,z1,z3,z4,z1075]),(0,[z6,z0,z14,z554,z4,z8]),(0,[z6,z0,z3,z4,z8,z1076]),(0,[z6,z0,z1,z62,z130,z4])],[(0,[z29,z0,z435,z1,z20,z8]),(0,[z100,z0,z255,z12,z3,z8]),(0,[z6,z0,z1,z1077,z3,z4]),(0,[z6,z0,z14,z20,z160,z8]),(0,[z6,z0,z170,z198,z3,z8])],[(0,[z268,z0,z1,z12,z3,z8]),(0,[z6,z0,z1,z85,z3,z1078]),(0,[z973,z6,z0,z266,z4,z8])],[(0,[z6,z0,z3,z4,z8,z1079]),(0,[z1080,z66,z1,z3,z4,z8]),(0,[z1081,z0,z1,z3,z4,z8]),(0,[z6,z965,z1,z3,z4,z8]),(0,[z1082,z0,z1,z3,z4,z302]),(0,[z6,z0,z1083,z3,z4,z8]),(0,[z6,z1,z91,z89,z3,z4]),(0,[z6,z0,z14,z115,z4,z8]),(0,[z1084,z0,z1,z3,z4,z8])]],
   [[(0,[z6,z0,z1085,z3,z4,z8]),(0,[z6,z30,z1086,z3,z4,z8]),(0,[z6,z0,z1,z3,z1087,z8]),(0,[z0,z1,z3,z1088,z4,z8])],[(0,[z55,z477,z1,z3,z4,z8]),(0,[z6,z0,z1,z286,z3,z8]),(0,[z6,z0,z1,z25,z1089,z4]),(0,[z6,z0,z1,z3,z1090,z8]),(0,[z6,z1,z89,z3,z4,z41])],[(0,[z444,z0,z654,z62,z3,z4]),(0,[z6,z0,z1091,z3,z4,z8]),(0,[z0,z284,z3,z564,z4,z8]),(0,[z6,z1,z3,z759,z35,z8]),(0,[z6,z0,z3,z1092,z4,z8]),(0,[z6,z0,z14,z1,z20,z8]),(0,[z333,z0,z1,z25,z3,z4]),(0,[z0,z1,z1093,z3,z4,z8]),(0,[z98,z0,z1,z85,z3,z4])],[(0,[z29,z1027,z0,z3,z4,z8]),(0,[z6,z1,z3,z4,z8,z1094]),(0,[z6,z18,z53,z103,z4,z8]),(0,[z0,z53,z3,z564,z4,z8]),(0,[z0,z1,z1095,z3,z4,z8]),(0,[z6,z0,z424,z62,z3,z4])],[(0,[z6,z0,z1,z3,z1096,z8]),(0,[z6,z1097,z1,z3,z4,z8]),(0,[z492,z0,z1098,z3,z4,z8]),(0,[z6,z0,z85,z355,z53,z3])],[(0,[z6,z0,z1,z1099,z3,z4])],[(0,[z6,z0,z1,z1100,z3,z8]),(0,[z0,z1,z92,z765,z4,z8]),(0,[z270,z18,z1,z3,z4,z8]),(0,[z6,z18,z497,z1,z20,z8]),(0,[z270,z0,z53,z3,z4,z8]),(0,[z0,z1,z3,z292,z150,z8])],[(0,[z6,z0,z1,z460,z12,z3]),(0,[z98,z0,z1,z3,z43,z4])],[(0,[z29,z1,z3,z4,z8,z188]),(0,[z6,z1,z68,z215,z3,z8]),(0,[z6,z18,z1,z277,z4,z8]),(0,[z6,z278,z53,z3,z4,z8]),(0,[z6,z30,z10,z25,z3,z4]),(0,[z6,z1,z3,z624,z4,z8])],[(0,[z55,z435,z1,z3,z4,z8]),(0,[z6,z18,z1,z20,z160,z8]),(0,[z6,z231,z0,z1,z20,z25]),(0,[z6,z1,z3,z156,z8,z306])],[(0,[z0,z1,z20,z62,z2,z3]),(0,[z6,z0,z256,z53,z3,z4]),(1,[z6,z72,z1,z20,z8]),(0,[z6,z0,z1,z20,z3,z210]),(0,[z6,z0,z1059,z62,z3,z4])],[(0,[z6,z0,z460,z53,z3,z4]),(0,[z6,z421,z89,z3,z4,z8]),(0,[z6,z440,z18,z1,z20,z8])],[(0,[z1101,z6,z30,z3,z4,z8]),(0,[z6,z0,z14,z20,z130,z8]),(0,[z6,z1065,z1,z62,z3,z4])],[(0,[z29,z0,z1,z3,z339,z8]),(0,[z1102,z0,z1,z3,z4,z8]),(0,[z6,z0,z14,z20,z177,z8]),(0,[z0,z1103,z1,z3,z4,z8]),(0,[z454,z0,z19,z3,z4,z8]),(0,[z6,z0,z1,z3,z4,z806]),(0,[z6,z0,z1,z20,z5,z8]),(0,[z0,z1,z1104,z3,z4,z8])],[(0,[z6,z0,z3,z47,z267,z4]),(0,[z6,z0,z1,z375,z3,z4])],[(0,[z245,z29,z0,z1,z20,z8]),(0,[z6,z18,z1,z3,z210,z4]),(0,[z6,z0,z53,z3,z210,z4]),(0,[z6,z0,z1,z20,z62,z25]),(1,[z6,z0,z1,z4,z611])],[(0,[z0,z1,z12,z3,z158,z8])],[(0,[z6,z18,z0,z1,z20,z62]),(0,[z6,z116,z95,z3,z4,z260])],[(0,[z131,z6,z0,z216,z20,z8]),(0,[z579,z6,z1,z1105,z3,z4])],[(0,[z6,z53,z215,z3,z4,z8]),(0,[z6,z18,z97,z53,z4,z8]),(0,[z6,z0,z14,z308,z4,z8])],[(0,[z557,z1,z2,z3,z4,z8]),(0,[z29,z0,z69,z3,z4,z8]),(0,[z1,z2,z3,z37,z4,z8]),(0,[z163,z0,z1,z189,z3,z4]),(0,[z431,z6,z0,z1,z20,z25])],[(0,[z55,z1,z3,z1106,z4,z8]),(0,[z6,z1107,z1,z3,z4,z8]),(0,[z6,z30,z10,z3,z4,z8]),(0,[z6,z0,z1,z3,z1108,z8]),(0,[z6,z0,z12,z201,z3,z8])],[(0,[z6,z0,z1,z3,z1109,z8]),(0,[z6,z0,z303,z3,z4,z301]),(0,[z18,z1,z321,z3,z4,z8]),(0,[z6,z18,z1,z145,z4,z8]),(0,[z0,z1,z3,z4,z8,z1110]),(0,[z6,z0,z1,z1111,z4,z8]),(0,[z6,z0,z1,z20,z25,z86]),(0,[z6,z0,z1,z20,z8,z941])],[(0,[z29,z0,z1,z3,z4,z304]),(0,[z6,z0,z1,z3,z4,z1112]),(0,[z6,z0,z14,z221,z4,z8]),(0,[z6,z251,z3,z1113,z4,z8]),(0,[z6,z0,z1,z20,z62,z130])],[(0,[z6,z18,z1,z20,z130,z8]),(0,[z6,z97,z781,z1,z20,z8])],[(0,[z55,z1114,z1,z3,z4,z8]),(0,[z29,z0,z1,z569,z4,z8]),(0,[z534,z544,z1,z3,z4,z8]),(0,[z6,z0,z134,z481,z3,z8])],[(0,[z6,z0,z1,z3,z1115,z8]),(0,[z176,z1,z89,z3,z177,z8]),(0,[z6,z18,z1,z608,z20,z8]),(0,[z6,z0,z511,z12,z3,z8]),(0,[z6,z89,z3,z236,z4,z8]),(0,[z6,z0,z3,z1116,z4,z8]),(0,[z6,z209,z1,z84,z3,z4]),(0,[z137,z0,z1,z92,z4,z8])],[(0,[z890,z29,z0,z1,z20,z8]),(0,[z6,z0,z1,z20,z460,z3]),(0,[z0,z1,z2,z3,z4,z304]),(0,[z0,z968,z2,z3,z4,z8]),(0,[z70,z0,z511,z3,z4,z8]),(0,[z6,z0,z3,z156,z8,z509]),(0,[z6,z0,z1,z266,z43,z44])],[(0,[z6,z30,z816,z3,z4,z8]),(0,[z29,z544,z1,z92,z4,z8]),(0,[z6,z1,z62,z3,z428,z4]),(0,[z6,z0,z1117,z3,z4,z8]),(0,[z6,z18,z14,z89,z4,z8]),(0,[z1118,z0,z1,z3,z4,z8]),(0,[z454,z0,z14,z3,z4,z8]),(0,[z6,z0,z1,z25,z566,z4]),(0,[z6,z0,z62,z3,z4,z104]),(0,[z6,z0,z1,z12,z266,z8]),(0,[z6,z1119,z1,z3,z4,z8])],[(0,[z29,z0,z25,z53,z3,z4]),(0,[z29,z0,z1,z20,z8,z54]),(0,[z6,z0,z14,z1120,z4,z8]),(0,[z6,z0,z241,z20,z3,z8]),(0,[z6,z1121,z1,z3,z4,z8]),(0,[z6,z0,z25,z3,z83,z4]),(0,[z6,z0,z1122,z3,z4,z8]),(0,[z0,z42,z3,z827,z4,z8])],[(0,[z131,z0,z1,z20,z2,z8]),(0,[z0,z1,z190,z2,z3,z8]),(0,[z6,z0,z1,z20,z752,z8]),(0,[z6,z0,z14,z401,z3,z8])],[(0,[z151,z0,z1,z3,z4,z8]),(0,[z29,z1,z3,z87,z4,z8]),(0,[z6,z0,z1,z1123,z3,z4]),(0,[z6,z1,z89,z3,z4,z207]),(0,[z6,z440,z14,z3,z4,z39]),(0,[z6,z0,z133,z92,z4,z8])]],
   [[(0,[z29,z1,z20,z89,z4,z8]),(0,[z18,z1,z3,z292,z4,z8]),(0,[z0,z1,z20,z3,z271,z8]),(0,[z6,z1,z3,z1124,z4,z8]),(0,[z6,z1,z20,z3,z37,z8])],[(0,[z6,z417,z14,z3,z4,z8]),(0,[z6,z0,z38,z3,z4,z8]),(0,[z6,z18,z511,z3,z4,z8]),(0,[z6,z0,z3,z802,z4,z8]),(0,[z6,z0,z206,z25,z3,z4]),(0,[z1125,z0,z1,z3,z4,z8]),(0,[z454,z0,z1,z12,z3,z8]),(0,[z6,z1,z390,z34,z4,z8])],[(0,[z55,z435,z1,z62,z3,z4]),(0,[z6,z0,z3,z4,z8,z1126]),(0,[z6,z0,z1,z607,z25,z4]),(0,[z6,z18,z1,z20,z355,z8]),(0,[z6,z440,z0,z1,z20,z25]),(0,[z6,z1,z12,z3,z8,z188])],[(0,[z29,z0,z1,z62,z130,z4]),(0,[z6,z0,z1127,z3,z4,z8]),(0,[z6,z72,z1,z25,z3,z4]),(0,[z6,z0,z3,z1128,z4,z8])],[(0,[z6,z440,z1,z12,z3,z39])],[(0,[z29,z0,z1,z335,z4,z8]),(0,[z29,z0,z1,z3,z4,z285]),(0,[z6,z0,z1,z25,z67,z4]),(0,[z6,z0,z122,z20,z3,z8])],[(0,[z431,z0,z1,z3,z4,z302]),(0,[z6,z417,z1,z12,z3,z8]),(0,[z6,z0,z1,z67,z4,z8]),(0,[z6,z1,z85,z355,z89,z3]),(0,[z0,z19,z3,z4,z106,z8]),(0,[z6,z1,z3,z4,z8,z1129])],[(0,[z6,z0,z1130,z3,z4,z8]),(0,[z29,z0,z20,z53,z3,z8]),(0,[z1131,z6,z0,z1,z3,z4]),(0,[z0,z1132,z53,z3,z4,z8]),(0,[z6,z0,z20,z3,z83,z8]),(0,[z0,z1,z25,z4,z259,z52])],[(0,[z29,z0,z16,z3,z4,z8]),(0,[z6,z0,z14,z1133,z4,z8]),(0,[z6,z0,z1,z217,z12,z3]),(0,[z167,z1,z3,z4,z261,z8])],[(0,[z29,z0,z14,z1,z20,z8]),(0,[z29,z0,z1,z322,z4,z8]),(0,[z6,z0,z14,z53,z4,z8]),(0,[z6,z0,z14,z498,z4,z8]),(0,[z1134,z0,z1,z3,z4,z8]),(0,[z6,z3,z4,z8,z104,z386]),(0,[z6,z0,z1,z92,z150,z8])],[(0,[z6,z480,z1,z20,z3,z8]),(0,[z0,z1,z152,z2,z4,z8]),(0,[z6,z544,z14,z3,z4,z8])],[(0,[z233,z0,z1,z3,z4,z665]),(0,[z6,z0,z101,z3,z4,z8]),(0,[z29,z0,z1,z3,z47,z4]),(0,[z0,z1,z321,z25,z3,z4]),(0,[z6,z18,z1,z183,z4,z8]),(0,[z6,z1,z89,z3,z244,z8]),(0,[z6,z440,z53,z3,z4,z39]),(0,[z0,z14,z1135,z3,z4,z8]),(0,[z98,z525,z1,z3,z4,z8])],[(0,[z6,z0,z1,z1136,z4,z8]),(0,[z6,z0,z1137,z3,z4,z8]),(0,[z6,z0,z1,z1138,z4,z8])],[(0,[z6,z417,z53,z3,z4,z8]),(0,[z227,z139,z0,z1,z20,z8]),(0,[z6,z0,z1,z164,z190,z3])],[(0,[z233,z46,z1,z3,z4,z8]),(0,[z6,z0,z206,z3,z4,z8]),(0,[z6,z30,z10,z62,z3,z4]),(0,[z1139,z0,z1,z3,z4,z8]),(0,[z6,z1,z3,z4,z8,z1140])],[(0,[z26,z29,z0,z1,z20,z8]),(0,[z6,z1,z3,z4,z8,z1141]),(0,[z18,z70,z1,z3,z4,z8]),(0,[z268,z18,z1,z103,z4,z8]),(0,[z6,z0,z1,z1142,z3,z8]),(0,[z270,z0,z1,z154,z4,z8]),(0,[z6,z0,z1,z1143,z3,z4]),(0,[z6,z0,z1,z85,z3,z1144]),(0,[z6,z544,z1,z12,z3,z8])],[(0,[z55,z6,z56,z3,z4,z8]),(0,[z6,z0,z3,z4,z1145,z117]),(0,[z6,z0,z3,z869,z4,z8]),(0,[z6,z72,z1,z3,z4,z8]),(0,[z1146,z0,z14,z3,z4,z8]),(0,[z6,z0,z3,z4,z8,z504])],[(0,[z6,z56,z0,z12,z3,z8])],[(0,[z6,z0,z1,z3,z1147,z4]),(0,[z29,z100,z0,z1,z20,z8]),(0,[z0,z1,z3,z1148,z4,z8]),(0,[z6,z0,z62,z3,z267,z4]),(0,[z6,z0,z1149,z3,z4,z8]),(0,[z6,z0,z12,z92,z243,z8])],[(0,[z131,z6,z0,z1,z578,z8]),(0,[z6,z0,z14,z3,z4,z41])],[(0,[z6,z0,z1,z3,z4,z1150]),(0,[z6,z0,z484,z1,z20,z8]),(0,[z6,z1,z25,z89,z92,z4]),(0,[z6,z0,z1,z20,z91,z3]),(0,[z273,z0,z1,z25,z3,z4])],[(0,[z6,z0,z217,z53,z3,z4]),(0,[z227,z0,z1,z3,z4,z207])],[(0,[z1151,z0,z1,z3,z4,z8]),(0,[z6,z1,z3,z174,z232,z4]),(0,[z6,z1152,z1,z3,z4,z8]),(0,[z6,z0,z1122,z62,z3,z4])],[(0,[z6,z0,z1,z3,z1153,z8]),(0,[z6,z0,z1,z1154,z3,z8]),(0,[z1155,z0,z1,z3,z725,z8]),(0,[z26,z0,z1,z3,z4,z1156]),(0,[z6,z1,z102,z3,z428,z4]),(0,[z227,z0,z1,z20,z4,z8])],[(0,[z6,z557,z1,z12,z3,z8]),(0,[z100,z0,z743,z3,z4,z8]),(0,[z6,z0,z936,z247,z4,z8]),(0,[z6,z1157,z1,z3,z4,z8]),(0,[z6,z1,z812,z3,z4,z8])],[(0,[z6,z0,z1,z25,z554,z4]),(0,[z6,z14,z89,z3,z4,z8]),(0,[z0,z73,z1,z25,z3,z4]),(0,[z0,z1,z3,z4,z8,z1158])],[],[(0,[z46,z1,z3,z4,z8,z302]),(0,[z6,z0,z1062,z34,z4,z8]),(0,[z6,z0,z12,z3,z1128,z8])],[(0,[z29,z30,z10,z3,z4,z8]),(0,[z6,z0,z1,z1159,z3,z4]),(0,[z6,z89,z3,z83,z4,z8]),(0,[z6,z0,z62,z53,z130,z4])],[(1,[z18,z1,z20,z2,z8]),(0,[z6,z0,z1,z1160,z3,z8]),(0,[z1161,z0,z1,z3,z4,z8]),(0,[z6,z143,z14,z3,z4,z8]),(0,[z6,z0,z50,z895,z3,z4])],[(0,[z100,z0,z255,z25,z3,z4]),(0,[z6,z0,z1,z12,z569,z8]),(0,[z0,z1,z1089,z3,z4,z302]),(0,[z6,z0,z1,z1162,z3,z4]),(0,[z6,z0,z14,z25,z4,z52]),(0,[z6,z0,z1,z62,z3,z839]),(0,[z6,z1,z12,z3,z8,z386]),(0,[z6,z1,z3,z4,z8,z1163])],[(0,[z6,z18,z1,z3,z4,z41]),(0,[z6,z0,z1164,z3,z4,z8]),(0,[z6,z97,z781,z53,z4,z8]),(0,[z6,z0,z53,z3,z4,z41])]],
   [[(0,[z6,z0,z460,z69,z3,z4]),(0,[z6,z18,z1,z390,z20,z8])],[(0,[z273,z0,z1,z3,z4,z8]),(0,[z227,z0,z1,z3,z244,z8]),(0,[z6,z231,z1,z390,z3,z8]),(0,[z6,z0,z170,z25,z3,z49]),(0,[z309,z6,z0,z1,z152,z4])],[(0,[z6,z0,z14,z189,z3,z4]),(0,[z6,z0,z952,z25,z3,z4])],[(0,[z6,z0,z1165,z3,z4,z8]),(0,[z6,z0,z50,z3,z350,z4])],[(0,[z0,z1,z115,z2,z3,z8]),(0,[z6,z0,z101,z62,z3,z4]),(0,[z6,z0,z1,z20,z247,z8]),(0,[z6,z18,z1,z84,z3,z4]),(0,[z859,z0,z1,z3,z4,z8]),(0,[z6,z205,z1,z3,z4,z8]),(0,[z6,z0,z62,z3,z236,z4]),(0,[z6,z72,z1,z3,z839,z8]),(0,[z6,z0,z62,z12,z53,z3]),(0,[z6,z0,z1166,z3,z4,z8]),(0,[z6,z1167,z1,z3,z4,z8])],[(0,[z6,z56,z18,z3,z4,z8]),(0,[z6,z0,z1,z1168,z3,z8]),(0,[z98,z0,z14,z3,z4,z8]),(0,[z0,z1,z62,z3,z4,z271]),(0,[z0,z1,z20,z663,z3,z8])],[(0,[z29,z0,z170,z3,z49,z8]),(0,[z29,z0,z1,z20,z25,z4]),(0,[z6,z0,z1,z3,z287,z8]),(0,[z6,z132,z14,z3,z4,z8]),(0,[z6,z1,z159,z89,z3,z8]),(0,[z454,z0,z1,z3,z174,z4]),(0,[z1,z3,z4,z8,z386,z90]),(0,[z6,z0,z25,z3,z4,z109])],[(0,[z6,z0,z206,z62,z3,z4]),(0,[z1,z89,z3,z4,z8,z211]),(0,[z6,z1,z62,z3,z459,z4])],[(0,[z1,z310,z2,z3,z4,z8]),(0,[z6,z0,z14,z159,z3,z8]),(0,[z6,z1,z3,z4,z8,z306]),(0,[z6,z1,z89,z3,z4,z344]),(0,[z0,z53,z3,z4,z317,z8]),(0,[z6,z0,z1,z3,z4,z865])],[(0,[z6,z0,z1,z25,z286,z3]),(0,[z6,z18,z170,z1,z20,z8]),(0,[z6,z0,z1,z1169,z34,z4]),(0,[z6,z72,z1,z62,z3,z4]),(0,[z6,z143,z53,z3,z4,z8])],[(0,[z6,z18,z430,z1,z20,z8]),(0,[z6,z1,z3,z4,z8,z1170]),(0,[z0,z1,z3,z1171,z4,z8]),(0,[z98,z0,z1,z12,z3,z8]),(0,[z0,z1,z3,z43,z211,z44])],[(0,[z6,z132,z1,z12,z3,z8]),(0,[z6,z0,z1,z62,z67,z4])],[(0,[z6,z0,z14,z709,z4,z8]),(0,[z526,z875,z1,z3,z4,z8]),(0,[z6,z139,z0,z20,z53,z8]),(0,[z6,z23,z424,z3,z4,z8])],[(0,[z6,z0,z102,z3,z267,z4])],[(0,[z6,z0,z1,z20,z472,z8]),(0,[z6,z111,z303,z3,z4,z8]),(0,[z18,z53,z2,z3,z4,z8]),(0,[z0,z1,z3,z1172,z177,z8]),(0,[z6,z18,z1,z189,z3,z4]),(0,[z0,z1,z25,z3,z4,z489])],[(0,[z6,z0,z12,z38,z3,z8]),(0,[z6,z0,z952,z3,z4,z8]),(0,[z137,z0,z14,z3,z4,z8]),(0,[z6,z0,z50,z1173,z3,z4]),(0,[z6,z0,z1,z20,z25,z1105])],[(0,[z29,z0,z1,z3,z40,z8]),(0,[z6,z0,z97,z12,z53,z8]),(0,[z0,z1,z1174,z3,z4,z8])],[(0,[z65,z1,z1175,z3,z4,z8]),(0,[z0,z1,z2,z67,z4,z8]),(0,[z6,z0,z1,z3,z161,z8]),(0,[z1013,z6,z1,z3,z4,z8]),(0,[z98,z18,z1,z3,z4,z8]),(0,[z6,z1,z3,z4,z462,z806]),(0,[z357,z0,z1,z25,z3,z4]),(0,[z0,z1,z154,z1022,z4,z8]),(0,[z6,z0,z1,z1176,z3,z694]),(0,[z6,z0,z1,z25,z4,z344])],[(0,[z6,z1177,z0,z3,z4,z8]),(0,[z0,z255,z3,z4,z1178,z8]),(0,[z6,z132,z53,z3,z4,z8]),(0,[z6,z0,z1,z20,z25,z177]),(0,[z6,z781,z1,z25,z3,z4])],[(0,[z6,z0,z1179,z3,z4,z8]),(0,[z6,z0,z1,z3,z1180,z8]),(0,[z1080,z757,z1,z3,z4,z8]),(0,[z0,z1181,z1,z3,z4,z8]),(0,[z6,z18,z3,z350,z4,z8]),(0,[z6,z0,z1,z25,z156,z4])],[(0,[z6,z0,z1,z1182,z4,z8]),(0,[z6,z18,z1,z159,z3,z8]),(0,[z6,z14,z3,z4,z8,z386]),(0,[z137,z0,z1,z12,z3,z8])],[(0,[z29,z0,z206,z3,z4,z8]),(0,[z0,z1,z1183,z3,z1172,z8]),(0,[z0,z134,z2,z3,z4,z8]),(0,[z6,z657,z0,z1,z20,z8]),(0,[z6,z1,z1184,z3,z4,z8])],[(0,[z6,z1,z3,z1185,z4,z8]),(0,[z29,z18,z0,z1,z20,z8])],[(0,[z29,z72,z1,z3,z4,z8]),(0,[z6,z0,z14,z17,z3,z4]),(0,[z6,z1186,z1,z3,z4,z8]),(0,[z6,z0,z1,z20,z8,z836])],[(0,[z0,z1,z3,z765,z4,z8]),(0,[z526,z629,z1,z3,z4,z8]),(0,[z0,z53,z3,z4,z8,z90]),(0,[z1187,z0,z1,z3,z4,z8]),(0,[z0,z1,z3,z1188,z4,z8])],[(0,[z29,z0,z1,z20,z3,z8]),(0,[z29,z0,z1,z20,z62,z8]),(0,[z6,z0,z1,z1189,z3,z4]),(0,[z6,z46,z14,z3,z4,z8]),(0,[z6,z18,z1,z481,z3,z8]),(0,[z6,z0,z1190,z67,z4,z8])],[(0,[z6,z1191,z1,z3,z4,z8]),(0,[z6,z30,z204,z3,z4,z8]),(0,[z6,z0,z1192,z3,z4,z8]),(0,[z0,z73,z1,z3,z839,z8]),(0,[z6,z1193,z53,z3,z4,z8]),(0,[z273,z0,z1,z62,z3,z4]),(0,[z6,z349,z1,z25,z3,z4])],[(0,[z0,z1,z3,z160,z1194,z8]),(0,[z6,z0,z484,z53,z4,z8]),(0,[z6,z1,z62,z3,z761,z4]),(0,[z0,z3,z292,z83,z4,z8])],[(0,[z6,z0,z1,z20,z501,z8]),(0,[z6,z0,z16,z68,z3,z8]),(0,[z0,z1,z481,z2,z3,z8]),(0,[z1195,z0,z1,z3,z4,z8])],[(0,[z6,z0,z53,z636,z4,z8]),(0,[z6,z0,z1,z863,z221,z4]),(0,[z6,z0,z1,z8,z836,z54]),(0,[z6,z0,z1,z25,z266,z4]),(0,[z6,z0,z1,z4,z611,z52]),(0,[z6,z205,z1,z62,z3,z4])],[(0,[z6,z0,z1,z1196,z3,z8]),(0,[z357,z0,z1,z3,z4,z8]),(0,[z29,z6,z0,z1,z20,z8]),(0,[z6,z46,z1,z12,z3,z8]),(0,[z6,z0,z170,z152,z49,z8]),(0,[z6,z23,z1,z62,z130,z4])],[(0,[z6,z1,z3,z294,z4,z8]),(0,[z1197,z0,z1,z3,z4,z8]),(0,[z6,z781,z1,z3,z4,z8]),(0,[z6,z0,z92,z410,z4,z8]),(0,[z163,z0,z1,z25,z3,z4])]],
   [[(0,[z448,z6,z1,z3,z35,z8]),(0,[z6,z0,z1,z3,z339,z512]),(0,[z162,z6,z1198,z3,z4,z8])],[(0,[z6,z300,z1,z3,z4,z8]),(0,[z0,z1,z3,z4,z60,z302]),(0,[z6,z0,z1199,z3,z4,z8]),(0,[z6,z0,z1,z25,z792,z4])],[(0,[z6,z95,z89,z3,z4,z260]),(0,[z6,z1,z3,z4,z8,z1200]),(0,[z1155,z0,z1,z794,z3,z8])],[(0,[z6,z18,z1,z17,z3,z4]),(0,[z0,z1,z62,z12,z2,z3]),(0,[z6,z0,z1,z1201,z3,z8]),(0,[z6,z0,z1,z20,z25,z366])],[(0,[z6,z0,z1,z1202,z3,z8]),(0,[z6,z0,z1,z152,z62,z4]),(0,[z6,z0,z593,z1,z20,z8])],[(0,[z6,z0,z1203,z3,z4,z8]),(0,[z1,z2,z3,z4,z8,z307]),(0,[z6,z46,z53,z3,z4,z8]),(0,[z6,z33,z18,z1,z20,z8]),(0,[z6,z1,z631,z3,z4,z39]),(0,[z0,z1,z25,z3,z158,z4]),(0,[z6,z0,z1,z433,z266,z8])],[(0,[z6,z0,z1,z1204,z3,z8]),(0,[z176,z0,z1,z358,z3,z8]),(0,[z6,z1,z62,z12,z89,z3]),(0,[z6,z0,z1,z1205,z3,z8]),(0,[z137,z0,z1,z3,z150,z8])],[(0,[z139,z0,z1,z20,z2,z8]),(0,[z6,z0,z14,z243,z4,z8]),(0,[z6,z0,z907,z3,z4,z8])],[(0,[z6,z1,z89,z3,z4,z8]),(0,[z6,z0,z1,z20,z40,z8])],[(0,[z6,z18,z1,z3,z244,z8]),(0,[z6,z0,z53,z3,z244,z8])],[(0,[z6,z0,z1,z1206,z4,z8]),(0,[z29,z0,z92,z243,z4,z8]),(0,[z29,z1,z3,z37,z4,z8]),(0,[z0,z1,z62,z3,z783,z4]),(0,[z6,z0,z3,z1207,z4,z8])],[(0,[z0,z1,z3,z47,z827,z4]),(0,[z623,z1,z89,z3,z4,z8]),(0,[z6,z0,z1,z3,z1208,z4]),(0,[z6,z0,z14,z165,z20,z8]),(0,[z1209,z0,z1,z3,z4,z8])],[(0,[z55,z56,z0,z3,z4,z8]),(0,[z163,z0,z1,z3,z4,z8]),(0,[z29,z1,z62,z89,z3,z4]),(0,[z233,z0,z421,z3,z4,z8]),(0,[z6,z170,z89,z3,z49,z8]),(0,[z6,z0,z1210,z3,z4,z8]),(0,[z6,z0,z1,z1143,z152,z4]),(0,[z1211,z6,z0,z20,z3,z8])],[(0,[z55,z444,z30,z3,z4,z8]),(0,[z167,z0,z1,z3,z4,z8]),(0,[z0,z1,z3,z4,z8,z1212]),(0,[z29,z0,z1,z3,z287,z8]),(0,[z29,z0,z1,z854,z4,z8]),(0,[z6,z0,z1213,z3,z4,z8]),(0,[z6,z0,z190,z53,z3,z8]),(0,[z0,z1,z538,z3,z4,z8]),(0,[z6,z0,z50,z1214,z3,z4]),(0,[z6,z0,z57,z266,z4,z8])],[(0,[z18,z1,z2,z92,z4,z8]),(0,[z6,z0,z14,z256,z3,z4]),(0,[z6,z33,z1,z67,z35,z8]),(0,[z6,z1,z20,z3,z87,z8])],[(0,[z29,z1,z3,z4,z8,z306]),(0,[z6,z426,z1,z3,z4,z462]),(0,[z6,z0,z1,z20,z152,z8]),(0,[z0,z1,z3,z1215,z4,z8]),(0,[z0,z1,z20,z3,z158,z8])],[(0,[z29,z66,z0,z1,z20,z8]),(0,[z6,z0,z1,z1216,z3,z4])],[(0,[z0,z1,z2,z3,z287,z8])],[(0,[z227,z0,z1,z3,z4,z512]),(0,[z6,z14,z3,z459,z4,z8]),(0,[z357,z0,z1,z3,z839,z8]),(0,[z849,z0,z1,z20,z3,z8]),(0,[z1217,z6,z0,z1,z3,z4])],[(0,[z6,z1,z3,z994,z4,z8]),(0,[z6,z0,z3,z1218,z4,z8]),(0,[z6,z781,z1,z3,z839,z8]),(0,[z6,z1,z3,z1219,z4,z8]),(0,[z6,z0,z1,z20,z25,z8]),(0,[z6,z525,z1,z25,z3,z4])],[(0,[z6,z0,z1,z1220,z4,z8]),(0,[z1221,z0,z1,z3,z4,z8]),(0,[z6,z0,z1,z159,z256,z3]),(0,[z942,z0,z715,z3,z4,z8]),(0,[z0,z1,z933,z3,z4,z8])],[(0,[z6,z111,z1,z3,z4,z304]),(0,[z6,z251,z3,z4,z8,z1222]),(0,[z6,z0,z95,z1,z20,z25]),(0,[z6,z0,z3,z243,z4,z344])],[(0,[z6,z0,z1,z3,z356,z8]),(0,[z1223,z0,z1,z3,z4,z8]),(0,[z6,z0,z1,z59,z12,z3]),(0,[z6,z0,z1,z1224,z4,z8]),(0,[z6,z0,z1,z25,z4,z611])],[(0,[z56,z0,z2,z3,z4,z8]),(0,[z6,z0,z14,z748,z4,z8]),(0,[z6,z0,z1,z3,z4,z1225]),(0,[z6,z1,z3,z4,z462,z1226]),(0,[z357,z0,z1,z62,z3,z4]),(0,[z6,z1,z84,z3,z4,z408]),(0,[z6,z0,z1,z152,z12,z8]),(0,[z6,z0,z1,z12,z3,z210])],[(0,[z278,z1,z3,z160,z4,z8]),(0,[z6,z781,z1,z62,z3,z4])],[(0,[z6,z251,z0,z14,z20,z8]),(0,[z162,z6,z608,z3,z4,z8]),(0,[z6,z0,z97,z53,z4,z41]),(0,[z6,z0,z152,z53,z4,z8]),(0,[z1227,z0,z1,z3,z4,z8])],[(0,[z29,z0,z14,z20,z4,z8]),(0,[z6,z0,z1,z62,z1120,z4]),(0,[z6,z205,z1,z3,z156,z8])],[(0,[z6,z0,z1,z1228,z4,z8]),(0,[z6,z18,z1,z68,z3,z8]),(0,[z6,z0,z1,z20,z301,z8]),(0,[z6,z18,z3,z267,z4,z8])],[(0,[z555,z1,z2,z3,z4,z8]),(0,[z6,z53,z3,z428,z4,z8]),(0,[z6,z0,z14,z20,z8,z302]),(0,[z6,z209,z1,z3,z4,z8]),(0,[z6,z1,z89,z3,z839,z8]),(0,[z6,z33,z0,z1,z20,z25]),(0,[z534,z0,z1,z25,z3,z4]),(0,[z534,z0,z122,z3,z4,z8])],[(0,[z6,z0,z1,z3,z4,z1229])],[(0,[z6,z0,z1,z1230,z3,z8]),(0,[z6,z0,z19,z25,z3,z4]),(0,[z6,z0,z3,z4,z8,z1231])],[(0,[z29,z1,z3,z4,z408,z8]),(0,[z29,z0,z122,z92,z4,z8]),(0,[z233,z0,z1,z20,z3,z79]),(0,[z61,z30,z1,z3,z4,z8]),(0,[z0,z1,z3,z1232,z4,z8]),(0,[z454,z497,z1,z3,z4,z8]),(0,[z6,z0,z1,z20,z375,z3]),(0,[z6,z525,z1,z64,z4,z8])]],
   [[(0,[z6,z0,z14,z654,z20,z8]),(0,[z0,z38,z2,z3,z4,z8]),(0,[z6,z1,z221,z89,z4,z8]),(0,[z6,z0,z14,z20,z79,z8]),(1,[z6,z0,z225,z4,z8]),(0,[z6,z1,z189,z3,z459,z4]),(0,[z0,z1,z953,z3,z4,z8]),(0,[z6,z0,z1,z1233,z3,z4]),(0,[z6,z0,z907,z62,z3,z4]),(0,[z6,z1,z1234,z3,z4,z8])],[(1,[z118,z1,z3,z4,z8]),(0,[z29,z1,z89,z315,z4,z8]),(0,[z6,z30,z1198,z3,z4,z8]),(0,[z6,z30,z0,z14,z20,z8]),(0,[z6,z0,z1,z1235,z3,z8]),(0,[z6,z0,z1,z34,z12,z8]),(0,[z6,z1,z3,z4,z806,z39]),(0,[z6,z1,z20,z3,z8,z188]),(0,[z534,z1,z3,z187,z4,z8])],[(0,[z111,z1,z2,z3,z4,z8]),(0,[z1,z1132,z89,z3,z4,z8]),(0,[z6,z0,z1236,z3,z4,z8]),(0,[z6,z0,z1237,z1,z20,z3]),(0,[z6,z0,z3,z43,z350,z44])],[(0,[z6,z0,z1,z1238,z3,z4]),(0,[z6,z1,z3,z4,z8,z386]),(0,[z6,z1,z34,z89,z4,z8]),(0,[z6,z57,z89,z3,z4,z8]),(0,[z6,z33,z1,z3,z392,z8]),(0,[z1239,z0,z1,z3,z4,z8]),(0,[z6,z0,z14,z410,z4,z8])],[(0,[z6,z1,z89,z3,z43,z44]),(0,[z6,z0,z1,z25,z13,z4]),(0,[z964,z0,z1,z3,z4,z8])],[(0,[z6,z0,z1,z3,z4,z1240]),(0,[z6,z1241,z1,z3,z4,z8]),(0,[z163,z0,z1,z62,z3,z4])],[(0,[z29,z18,z1,z20,z4,z8]),(0,[z29,z781,z1,z3,z4,z8]),(0,[z6,z18,z1,z3,z4,z344]),(0,[z6,z0,z53,z3,z4,z344]),(0,[z6,z53,z3,z4,z261,z8]),(0,[z6,z0,z1,z210,z154,z4]),(0,[z167,z0,z1,z62,z3,z4])],[(0,[z6,z549,z0,z1,z25,z4]),(0,[z6,z0,z1242,z3,z4,z8]),(0,[z6,z18,z1,z20,z198,z8]),(0,[z6,z18,z1,z258,z4,z8]),(0,[z6,z1,z1193,z3,z4,z8]),(0,[z6,z0,z25,z92,z243,z4])],[(0,[z6,z1,z310,z3,z4,z8]),(0,[z0,z1,z335,z221,z4,z8]),(0,[z6,z0,z62,z25,z53,z4])],[(0,[z534,z0,z1,z3,z4,z8]),(0,[z18,z1,z20,z2,z4,z8]),(0,[z6,z1,z25,z3,z428,z4]),(0,[z18,z1,z3,z564,z4,z8])],[(0,[z29,z0,z1,z91,z92,z4]),(0,[z6,z0,z1,z1243,z4,z8]),(0,[z6,z18,z1,z566,z4,z8]),(0,[z6,z0,z241,z12,z3,z8])],[(0,[z131,z0,z1,z12,z2,z8]),(0,[z6,z0,z31,z1,z25,z4]),(0,[z6,z18,z3,z4,z8,z109]),(0,[z0,z14,z3,z4,z8,z259]),(0,[z6,z0,z1,z3,z40,z5]),(0,[z887,z6,z1,z20,z3,z8]),(0,[z6,z1,z20,z3,z8,z230])],[(0,[z6,z18,z1,z654,z20,z8]),(0,[z29,z0,z1,z92,z4,z8]),(0,[z6,z1244,z1,z3,z4,z8]),(0,[z6,z18,z1,z20,z79,z8]),(0,[z6,z1,z20,z12,z89,z8]),(0,[z6,z0,z14,z85,z355,z3]),(0,[z6,z1,z1245,z3,z4,z8])],[(0,[z6,z0,z14,z25,z3,z4]),(0,[z6,z0,z1,z130,z4,z344]),(0,[z0,z1,z933,z62,z3,z4]),(0,[z6,z1,z3,z4,z8,z1246]),(1,[z6,z0,z1,z213,z3])],[(0,[z29,z349,z1,z3,z4,z8])],[(0,[z6,z0,z1,z3,z4,z1247]),(1,[z6,z18,z1,z20,z8]),(0,[z6,z0,z1,z433,z3,z1248]),(0,[z0,z1,z62,z3,z827,z4])],[(0,[z29,z0,z1,z20,z43,z8]),(0,[z6,z18,z0,z14,z25,z4])],[(0,[z53,z89,z2,z3,z4,z8]),(0,[z0,z1,z12,z2,z92,z8]),(0,[z6,z1,z3,z4,z8,z1249]),(0,[z0,z1,z3,z4,z8,z1250]),(0,[z0,z1,z3,z4,z8,z1251]),(0,[z6,z0,z97,z25,z53,z4])],[(0,[z6,z480,z14,z3,z4,z8]),(0,[z61,z30,z10,z3,z4,z8]),(0,[z6,z0,z14,z20,z358,z8]),(0,[z6,z72,z1,z3,z4,z5]),(0,[z6,z1252,z1,z3,z4,z8]),(0,[z6,z0,z122,z12,z3,z8])],[(0,[z65,z66,z1,z25,z3,z4]),(0,[z6,z0,z1,z3,z287,z301]),(0,[z6,z1253,z1,z3,z4,z8]),(0,[z0,z1,z221,z4,z8,z302]),(0,[z6,z1,z20,z3,z428,z8]),(0,[z70,z0,z1,z25,z3,z4]),(0,[z419,z1,z3,z232,z4,z8]),(0,[z6,z0,z115,z53,z3,z8]),(0,[z6,z0,z165,z3,z108,z8]),(0,[z6,z116,z1,z20,z3,z8]),(0,[z6,z0,z1,z62,z548,z4])],[(0,[z55,z6,z0,z14,z20,z8]),(0,[z6,z0,z1,z1254,z4,z8]),(0,[z6,z18,z50,z3,z4,z117]),(0,[z6,z1255,z1,z3,z4,z8]),(0,[z6,z12,z53,z89,z3,z8]),(0,[z163,z0,z1,z115,z3,z8]),(0,[z6,z0,z1,z20,z3,z5]),(0,[z6,z0,z1,z12,z154,z8]),(0,[z6,z0,z878,z20,z3,z8]),(0,[z6,z0,z1,z20,z25,z1173])],[(0,[z176,z0,z1,z3,z955,z8]),(0,[z1256,z0,z1,z3,z4,z8]),(0,[z6,z209,z1,z62,z3,z4]),(0,[z6,z140,z1,z438,z3,z8])],[(0,[z66,z1,z513,z3,z4,z8]),(0,[z0,z466,z2,z3,z4,z8])],[(0,[z6,z480,z1,z12,z3,z8]),(0,[z29,z0,z1,z20,z25,z3]),(0,[z1155,z6,z0,z1,z20,z8])],[(0,[z1257,z6,z0,z3,z4,z8]),(0,[z6,z0,z247,z267,z4,z8]),(0,[z6,z18,z1,z85,z355,z3]),(0,[z454,z33,z1,z3,z4,z8]),(0,[z419,z1,z3,z4,z8,z39]),(0,[z6,z0,z14,z20,z92,z8]),(0,[z6,z0,z1,z25,z3,z150])],[(1,[z0,z1,z20,z25,z2]),(0,[z6,z0,z3,z1258,z4,z8]),(0,[z6,z1,z12,z3,z408,z8]),(0,[z6,z0,z1,z20,z25,z107]),(0,[z6,z0,z1,z3,z4,z504])],[(0,[z6,z0,z14,z3,z4,z8]),(0,[z29,z0,z1,z20,z25,z8]),(0,[z1259,z0,z1,z3,z177,z8]),(0,[z6,z1,z89,z3,z1045,z4]),(0,[z6,z0,z14,z377,z4,z8]),(0,[z6,z0,z133,z25,z3,z4])],[(0,[z29,z0,z1,z1260,z4,z8]),(0,[z6,z1261,z1,z3,z4,z8]),(0,[z0,z2,z3,z236,z4,z8]),(0,[z6,z657,z1,z3,z418,z8]),(0,[z6,z497,z19,z3,z4,z8]),(0,[z6,z0,z97,z1,z20,z62]),(0,[z6,z0,z3,z1262,z4,z8]),(0,[z6,z0,z12,z3,z8,z509])],[(0,[z6,z0,z1,z3,z1263,z4]),(0,[z0,z1,z17,z2,z3,z4]),(0,[z6,z0,z14,z382,z4,z8]),(0,[z6,z1,z3,z4,z1264,z8])],[(0,[z6,z757,z0,z1,z20,z8]),(0,[z131,z6,z0,z1,z20,z304]),(0,[z448,z6,z1,z3,z96,z8]),(0,[z6,z1265,z0,z3,z4,z8]),(0,[z6,z0,z14,z25,z12,z3]),(0,[z6,z1,z20,z3,z8,z386])],[(0,[z6,z146,z0,z25,z3,z4]),(0,[z6,z480,z53,z3,z4,z8]),(0,[z6,z1,z89,z3,z156,z8]),(0,[z6,z0,z1,z3,z8,z836])],[]],
   [[(0,[z70,z0,z1,z3,z4,z8]),(0,[z29,z0,z16,z315,z4,z8]),(0,[z0,z1,z3,z4,z79,z1266]),(0,[z0,z1,z432,z3,z4,z8])],[(0,[z0,z1,z2,z3,z356,z8]),(0,[z6,z0,z1,z1267,z4,z8]),(0,[z6,z1,z3,z459,z4,z8])],[(0,[z6,z0,z1268,z3,z4,z8]),(0,[z444,z0,z891,z3,z4,z8]),(0,[z176,z0,z1,z221,z177,z8]),(0,[z278,z1,z3,z4,z8,z302]),(0,[z6,z0,z1,z92,z4,z207]),(0,[z1,z89,z3,z827,z4,z8]),(0,[z534,z0,z1,z62,z3,z4]),(0,[z6,z0,z62,z3,z243,z4])],[(0,[z6,z18,z421,z3,z4,z8])],[(0,[z6,z0,z1,z3,z4,z1269]),(0,[z6,z0,z25,z38,z3,z4]),(0,[z6,z0,z1,z25,z179,z4])],[(0,[z6,z0,z1,z1270,z3,z4]),(0,[z6,z1,z25,z3,z4,z408]),(0,[z6,z0,z1,z152,z25,z4]),(0,[z6,z1,z1245,z62,z3,z4]),(0,[z6,z0,z1,z266,z43,z4])],[(0,[z6,z18,z1,z3,z4,z8]),(0,[z6,z0,z53,z3,z4,z8]),(0,[z6,z0,z1,z1271,z3,z8]),(0,[z6,z0,z1,z20,z305,z8]),(1,[z6,z0,z1,z20,z25])],[(0,[z29,z525,z1,z3,z4,z8]),(0,[z0,z1,z59,z2,z3,z4]),(0,[z116,z1,z2,z3,z4,z8]),(0,[z6,z1,z1272,z3,z4,z8]),(0,[z6,z1273,z1,z3,z4,z8]),(0,[z0,z1,z12,z3,z827,z8]),(0,[z6,z0,z1,z25,z156,z8]),(0,[z6,z0,z62,z130,z83,z4])],[(0,[z6,z0,z1,z62,z77,z4]),(0,[z6,z0,z1274,z3,z4,z8]),(0,[z6,z0,z206,z3,z4,z512]),(0,[z6,z114,z1,z20,z3,z8]),(0,[z0,z73,z1,z3,z4,z5]),(0,[z167,z0,z170,z3,z4,z8]),(0,[z6,z0,z42,z20,z3,z8])],[(0,[z6,z0,z478,z3,z4,z8]),(0,[z176,z0,z101,z3,z4,z8]),(0,[z6,z18,z1,z25,z12,z3]),(0,[z1275,z0,z1,z3,z4,z8]),(0,[z6,z33,z1,z3,z174,z35])],[(0,[z29,z0,z1,z190,z3,z8]),(0,[z6,z0,z1,z578,z3,z8]),(0,[z6,z1,z62,z25,z89,z4]),(0,[z0,z53,z3,z827,z4,z8]),(0,[z6,z0,z165,z25,z3,z107]),(0,[z167,z0,z3,z4,z8,z117]),(0,[z6,z298,z0,z1,z20,z8])],[(0,[z6,z0,z481,z53,z3,z8])],[(0,[z6,z984,z430,z3,z4,z8]),(0,[z6,z0,z1,z20,z3,z512]),(0,[z6,z0,z1276,z3,z4,z8]),(0,[z6,z0,z1277,z1,z20,z8])],[(0,[z131,z0,z1,z2,z4,z8]),(0,[z6,z0,z216,z25,z3,z4]),(0,[z6,z632,z53,z3,z4,z8]),(0,[z6,z0,z599,z62,z3,z4])],[(0,[z448,z29,z0,z1,z20,z8]),(0,[z6,z0,z1,z3,z1278,z8]),(0,[z6,z0,z20,z38,z3,z8]),(0,[z6,z50,z89,z3,z4,z117]),(0,[z6,z0,z14,z3,z839,z8])],[(0,[z6,z0,z1,z34,z25,z4]),(0,[z6,z0,z1,z20,z25,z39]),(0,[z6,z0,z1,z20,z64,z8]),(0,[z362,z1,z3,z37,z4,z8]),(0,[z0,z1,z64,z263,z4,z8])],[(0,[z6,z0,z1,z20,z999,z8]),(0,[z6,z0,z1,z64,z150,z8])],[(1,[z6,z132,z1,z20,z8]),(0,[z0,z1,z91,z2,z3,z4]),(0,[z6,z0,z1,z12,z247,z8]),(0,[z6,z0,z511,z3,z244,z8]),(0,[z6,z0,z894,z3,z4,z117]),(0,[z6,z147,z1,z390,z3,z8])],[(0,[z29,z0,z19,z3,z4,z8]),(0,[z6,z1279,z0,z1,z20,z8]),(0,[z1280,z0,z1,z3,z4,z8]),(0,[z6,z0,z14,z20,z8,z52]),(0,[z6,z0,z95,z20,z3,z260]),(0,[z6,z0,z1,z130,z4,z611])],[(0,[z29,z0,z1,z436,z4,z8]),(0,[z46,z1,z2,z3,z4,z8]),(0,[z6,z0,z14,z62,z3,z4]),(0,[z6,z0,z20,z53,z130,z8])],[(0,[z6,z10,z1281,z3,z4,z8]),(0,[z6,z14,z12,z89,z3,z8]),(0,[z6,z33,z19,z3,z4,z8]),(0,[z167,z0,z3,z107,z4,z8])],[(0,[z6,z1,z89,z3,z4,z301]),(0,[z6,z1282,z1,z3,z4,z8]),(0,[z176,z0,z1,z3,z47,z177]),(0,[z6,z0,z221,z267,z4,z8]),(0,[z6,z1,z3,z4,z8,z1283]),(0,[z6,z1,z51,z89,z4,z8]),(0,[z6,z18,z1,z20,z103,z8]),(0,[z6,z139,z0,z1,z32,z8]),(0,[z6,z0,z1,z20,z62,z3])],[(0,[z131,z6,z111,z1,z20,z8]),(0,[z1,z2,z3,z187,z4,z8]),(0,[z233,z6,z18,z1,z20,z8]),(0,[z155,z205,z1,z3,z4,z8])],[(0,[z6,z417,z1,z17,z3,z4]),(0,[z6,z231,z1,z25,z3,z232]),(0,[z6,z209,z170,z3,z4,z8])],[(0,[z6,z0,z1,z20,z285,z54]),(0,[z349,z1,z3,z827,z4,z8])],[(0,[z70,z0,z1,z62,z3,z4]),(0,[z6,z0,z97,z1,z20,z8]),(0,[z0,z1,z375,z3,z4,z90]),(0,[z6,z1,z3,z1284,z4,z8])],[(0,[z0,z1,z3,z4,z8,z259]),(0,[z6,z18,z1,z3,z839,z8]),(0,[z6,z0,z3,z4,z8,z1285]),(0,[z343,z6,z0,z1,z20,z8]),(0,[z6,z0,z53,z3,z839,z8])],[(0,[z6,z0,z3,z4,z8,z372]),(0,[z6,z1286,z1,z3,z4,z8]),(0,[z29,z1,z3,z4,z8,z307]),(0,[z6,z1287,z1,z3,z4,z8]),(0,[z6,z1,z20,z8,z386,z54]),(0,[z6,z0,z1288,z3,z4,z8])],[(0,[z444,z6,z0,z14,z20,z8]),(0,[z29,z0,z1,z20,z8,z1156]),(0,[z6,z0,z14,z10,z20,z8]),(0,[z6,z0,z3,z210,z350,z4])],[(0,[z0,z2,z3,z83,z4,z8]),(0,[z6,z0,z14,z20,z462,z8])],[(0,[z6,z1289,z1,z3,z4,z8]),(0,[z6,z18,z1,z20,z8,z117]),(0,[z6,z0,z1,z20,z970,z3])],[(0,[z6,z0,z1,z1290,z4,z8]),(0,[z29,z0,z95,z1,z20,z8]),(0,[z29,z18,z1,z315,z4,z8]),(0,[z29,z0,z53,z315,z4,z8]),(0,[z29,z6,z0,z14,z25,z4]),(0,[z6,z18,z1,z62,z3,z4]),(0,[z454,z1,z3,z232,z4,z8]),(0,[z0,z1,z1291,z3,z4,z8])]],
   [[(0,[z357,z0,z1,z3,z4,z5])],[(0,[z29,z0,z14,z3,z4,z8]),(0,[z18,z1,z89,z2,z4,z8]),(0,[z6,z0,z31,z53,z4,z8]),(0,[z6,z0,z1,z3,z1292,z8]),(0,[z450,z6,z0,z14,z20,z8]),(0,[z6,z781,z1,z3,z4,z5]),(0,[z6,z0,z375,z53,z3,z4]),(0,[z6,z1,z62,z3,z4,z386])],[(0,[z6,z0,z1293,z3,z4,z8]),(0,[z6,z18,z1,z3,z43,z44]),(0,[z6,z14,z53,z89,z4,z8]),(0,[z6,z0,z1,z20,z164,z3]),(0,[z6,z0,z53,z3,z43,z44]),(0,[z6,z0,z1,z20,z358,z25]),(0,[z698,z0,z1,z25,z3,z4])],[(0,[z6,z0,z1,z3,z356,z301]),(0,[z6,z209,z3,z107,z4,z8]),(0,[z1,z3,z4,z489,z261,z8])],[(0,[z55,z1294,z1,z3,z4,z8]),(0,[z29,z757,z0,z1,z20,z8]),(0,[z6,z0,z1,z1295,z3,z8]),(0,[z6,z0,z1,z3,z43,z989]),(0,[z6,z0,z1,z12,z8,z836])],[(0,[z6,z0,z57,z85,z3,z4])],[(0,[z6,z0,z1296,z3,z4,z8]),(0,[z29,z0,z1,z12,z3,z8]),(0,[z6,z0,z1,z20,z308,z8]),(0,[z270,z0,z1,z25,z3,z4])],[(0,[z0,z165,z2,z3,z107,z8]),(0,[z0,z1,z247,z158,z4,z8]),(0,[z6,z0,z3,z4,z8,z529]),(0,[z1297,z6,z0,z3,z4,z8]),(0,[z1055,z6,z1,z3,z4,z8])],[(0,[z6,z278,z1,z25,z3,z4])],[(0,[z419,z0,z1,z3,z4,z8]),(0,[z0,z421,z3,z4,z8,z302])],[(0,[z6,z1,z1298,z3,z4,z8]),(0,[z6,z0,z1,z3,z4,z1299]),(0,[z6,z497,z1,z3,z4,z1300]),(0,[z6,z0,z57,z3,z43,z4])],[(0,[z6,z1301,z1,z3,z4,z8]),(0,[z6,z1,z3,z4,z1302,z8]),(0,[z6,z111,z1,z3,z287,z8]),(0,[z6,z0,z303,z20,z3,z8]),(0,[z1303,z0,z1,z3,z4,z8])],[(0,[z6,z0,z435,z14,z20,z8]),(0,[z6,z0,z1,z1304,z3,z8]),(0,[z131,z0,z1,z25,z2,z4]),(0,[z6,z0,z1,z1305,z4,z8])],[(0,[z233,z6,z0,z1,z20,z25]),(0,[z6,z0,z1,z1306,z3,z8])],[(0,[z6,z18,z146,z3,z4,z8]),(0,[z29,z0,z133,z3,z4,z8]),(0,[z6,z18,z1,z115,z3,z8]),(0,[z149,z0,z1,z67,z4,z8]),(0,[z6,z0,z1,z25,z4,z779]),(0,[z1259,z0,z1,z1183,z3,z8])],[(0,[z6,z417,z1,z68,z3,z8]),(0,[z176,z0,z1,z3,z161,z8]),(0,[z6,z18,z14,z20,z3,z8]),(0,[z6,z18,z165,z3,z107,z8]),(0,[z6,z18,z1,z62,z12,z3]),(0,[z6,z0,z1,z154,z4,z8])],[(1,[z6,z9,z3,z4,z8]),(0,[z6,z18,z1,z103,z4,z8]),(0,[z6,z0,z1,z62,z3,z339]),(0,[z6,z45,z89,z3,z4,z8]),(0,[z6,z0,z14,z3,z156,z8]),(0,[z6,z0,z165,z62,z3,z107])],[(0,[z526,z435,z1,z3,z4,z8]),(0,[z6,z0,z1307,z3,z4,z8]),(0,[z444,z0,z1308,z3,z4,z8]),(0,[z0,z293,z1,z2,z4,z8]),(0,[z6,z497,z53,z3,z4,z462]),(0,[z6,z0,z170,z1,z152,z8]),(0,[z0,z1,z861,z3,z4,z8])],[(0,[z29,z146,z0,z3,z4,z8]),(0,[z6,z0,z16,z286,z3,z8]),(0,[z6,z278,z421,z3,z4,z8]),(0,[z6,z497,z1,z228,z3,z4]),(0,[z0,z1,z3,z1309,z4,z8])],[(0,[z270,z0,z1,z3,z4,z8]),(0,[z6,z16,z215,z3,z4,z8]),(0,[z131,z6,z0,z14,z20,z8]),(0,[z6,z1,z25,z12,z89,z3]),(0,[z362,z349,z1,z3,z4,z8])],[(0,[z6,z1,z68,z89,z3,z8]),(0,[z6,z497,z1,z3,z174,z4]),(0,[z6,z0,z19,z34,z4,z8]),(0,[z6,z1,z1310,z3,z4,z8]),(0,[z6,z0,z1288,z62,z3,z4]),(1,[z6,z0,z1,z266,z43]),(0,[z6,z0,z1,z43,z64,z44])],[(0,[z6,z278,z1,z3,z4,z8]),(0,[z29,z0,z1,z141,z4,z8]),(0,[z18,z1,z62,z2,z3,z4]),(0,[z6,z1,z12,z3,z8,z307]),(0,[z6,z1311,z1,z3,z4,z8]),(0,[z18,z1,z3,z4,z8,z211]),(0,[z910,z0,z1,z3,z4,z8])],[],[(0,[z6,z0,z594,z3,z4,z1312])],[(0,[z29,z0,z1,z3,z150,z8]),(0,[z6,z0,z466,z3,z4,z8]),(0,[z6,z0,z1,z62,z190,z3]),(0,[z155,z0,z134,z3,z4,z8]),(0,[z6,z0,z490,z3,z4,z8])],[(0,[z6,z1,z3,z4,z8,z1313]),(0,[z6,z0,z1,z20,z214,z8]),(0,[z6,z0,z14,z152,z4,z8])],[(0,[z6,z0,z1,z1314,z4,z8]),(0,[z29,z0,z14,z62,z3,z4]),(0,[z155,z1,z89,z3,z4,z8]),(0,[z6,z1,z3,z1315,z4,z8]),(0,[z6,z0,z170,z582,z3,z8]),(1,[z6,z0,z1,z25,z156])],[(0,[z6,z1,z17,z215,z3,z4]),(0,[z6,z0,z1,z3,z1316,z4])],[(0,[z0,z1,z3,z4,z1317,z302]),(1,[z29,z1,z20,z89,z8]),(0,[z6,z1,z1318,z3,z4,z8]),(0,[z6,z18,z1,z3,z156,z8]),(1,[z6,z14,z20,z89,z8]),(0,[z6,z0,z53,z3,z156,z8])],[(0,[z6,z0,z14,z922,z4,z8]),(0,[z6,z0,z1,z247,z287,z8]),(0,[z6,z349,z42,z3,z4,z8])],[(0,[z6,z0,z1,z3,z4,z1319]),(0,[z0,z1,z600,z34,z4,z8]),(0,[z0,z1,z3,z312,z4,z8]),(0,[z6,z440,z1,z3,z37,z4])],[(0,[z6,z1,z1320,z3,z4,z8])]],
   [[(0,[z1080,z29,z0,z1,z20,z8]),(0,[z29,z0,z97,z1,z20,z8]),(0,[z0,z1,z3,z4,z8,z1321]),(0,[z6,z0,z97,z53,z4,z8]),(0,[z6,z0,z12,z53,z92,z8])],[(0,[z29,z0,z216,z3,z4,z8]),(0,[z6,z0,z20,z3,z8,z529]),(0,[z137,z0,z1,z20,z4,z8]),(0,[z6,z0,z121,z834,z3,z8])],[(0,[z29,z1,z215,z3,z4,z8]),(0,[z29,z0,z3,z4,z8,z372]),(0,[z18,z1,z3,z4,z8,z773]),(0,[z419,z0,z1,z62,z3,z4]),(0,[z163,z114,z1,z3,z4,z8]),(0,[z6,z0,z1,z20,z25,z355])],[(0,[z6,z0,z1,z20,z25,z315]),(0,[z6,z1322,z0,z3,z4,z8]),(0,[z6,z0,z1,z20,z25,z302]),(0,[z6,z1,z12,z89,z3,z8]),(0,[z6,z18,z14,z1,z25,z4]),(0,[z6,z0,z217,z38,z3,z4]),(0,[z6,z0,z14,z34,z4,z8]),(0,[z6,z0,z14,z20,z85,z8]),(0,[z0,z14,z3,z172,z4,z8]),(0,[z6,z544,z1,z3,z4,z344]),(0,[z6,z0,z1,z130,z156,z8])],[(0,[z6,z1323,z1,z3,z4,z8]),(0,[z6,z0,z206,z3,z339,z8]),(0,[z6,z0,z1,z12,z377,z8])],[(0,[z61,z1,z89,z3,z4,z8]),(0,[z1324,z6,z0,z1,z34,z4]),(0,[z6,z0,z1,z20,z130,z8]),(1,[z137,z0,z1,z20,z8])],[(1,[z29,z0,z14,z20,z8]),(0,[z0,z1,z25,z2,z92,z4]),(0,[z0,z1,z1325,z3,z4,z8]),(0,[z6,z0,z133,z20,z4,z8]),(0,[z343,z6,z0,z1173,z3,z4])],[(0,[z6,z18,z1,z460,z3,z4]),(0,[z6,z0,z14,z3,z4,z301]),(0,[z233,z0,z14,z3,z4,z79]),(0,[z6,z0,z1,z25,z3,z244]),(0,[z6,z0,z3,z4,z260,z1312]),(0,[z0,z1,z1326,z3,z4,z8])],[],[(0,[z6,z1,z25,z89,z4,z52]),(0,[z114,z1,z3,z172,z4,z8])],[(0,[z6,z0,z1327,z3,z4,z8])],[(0,[z6,z0,z1328,z3,z4,z8]),(0,[z444,z0,z654,z20,z3,z8]),(0,[z0,z1,z2,z1043,z4,z8]),(0,[z29,z0,z1,z3,z174,z4]),(0,[z6,z0,z17,z53,z3,z4]),(0,[z6,z0,z825,z3,z49,z8])],[(0,[z233,z0,z1,z12,z3,z79]),(0,[z6,z0,z1,z10,z20,z25]),(0,[z6,z18,z1,z1329,z4,z8]),(0,[z270,z0,z1,z62,z3,z4]),(0,[z6,z0,z424,z20,z3,z8]),(0,[z6,z0,z1,z355,z266,z8])],[(0,[z6,z0,z1,z3,z1330,z8]),(0,[z6,z1331,z1,z3,z4,z8]),(0,[z6,z0,z1332,z3,z4,z8]),(0,[z162,z6,z18,z1,z20,z8])],[(0,[z6,z278,z1,z62,z3,z4]),(0,[z6,z0,z511,z3,z4,z8]),(0,[z6,z33,z53,z3,z35,z8]),(0,[z6,z0,z53,z4,z8,z524])],[(0,[z6,z18,z1,z266,z4,z8]),(0,[z6,z18,z1,z999,z4,z8]),(0,[z6,z0,z291,z53,z4,z8])],[(0,[z1032,z0,z654,z3,z4,z8]),(1,[z6,z18,z14,z25,z4]),(0,[z6,z42,z89,z3,z4,z8]),(0,[z6,z0,z1,z20,z150,z8]),(0,[z6,z1,z1272,z266,z4,z8])],[(0,[z6,z0,z1,z3,z4,z1333]),(0,[z534,z18,z1,z92,z4,z8]),(0,[z6,z1334,z1,z3,z4,z8])],[(0,[z6,z0,z1,z3,z4,z1335]),(0,[z6,z0,z1,z20,z3,z304]),(0,[z6,z0,z1,z25,z247,z4]),(0,[z6,z0,z1,z20,z228,z8]),(1,[z6,z0,z1,z8,z836]),(0,[z0,z1,z266,z4,z8,z211])],[(0,[z6,z18,z1,z3,z4,z301]),(0,[z6,z0,z53,z3,z4,z301]),(0,[z233,z18,z1,z3,z4,z79]),(0,[z6,z0,z1,z1336,z3,z4]),(0,[z6,z1337,z1,z3,z4,z8]),(0,[z1338,z0,z1,z3,z4,z8]),(0,[z6,z850,z53,z3,z4,z8])],[(0,[z6,z0,z1,z3,z4,z1339]),(0,[z890,z6,z0,z1,z20,z8]),(0,[z0,z654,z748,z3,z4,z8]),(0,[z419,z497,z1,z3,z4,z462]),(0,[z6,z0,z14,z62,z25,z4]),(0,[z6,z0,z97,z53,z839,z8]),(0,[z534,z0,z1,z12,z92,z8]),(0,[z6,z205,z134,z3,z4,z8])],[(0,[z1,z2,z3,z428,z4,z8]),(0,[z6,z0,z14,z1281,z4,z8]),(0,[z6,z18,z1,z20,z53,z8])],[(0,[z0,z53,z2,z3,z4,z8]),(0,[z1340,z0,z1,z3,z4,z8]),(0,[z227,z0,z206,z3,z4,z8]),(0,[z6,z0,z59,z53,z3,z4])],[(0,[z6,z1,z3,z4,z1341,z8]),(0,[z29,z18,z1,z103,z4,z8]),(0,[z1155,z0,z1,z3,z160,z8]),(0,[z6,z18,z1,z20,z8,z44]),(0,[z6,z0,z447,z3,z4,z117]),(0,[z6,z0,z1,z401,z3,z8])],[(0,[z0,z1,z159,z2,z3,z8]),(0,[z1155,z6,z0,z1,z221,z8]),(0,[z6,z0,z1,z1342,z4,z8]),(0,[z6,z440,z1,z3,z4,z39]),(0,[z0,z1,z62,z3,z4,z259])],[(0,[z6,z0,z1,z1343,z3,z8]),(0,[z6,z0,z1,z614,z4,z8]),(0,[z61,z252,z1,z3,z4,z8]),(0,[z0,z1,z25,z3,z4,z317]),(0,[z6,z114,z1,z190,z3,z8]),(0,[z6,z0,z1,z266,z43,z8])],[(0,[z6,z417,z1,z3,z4,z8]),(0,[z6,z0,z3,z1344,z4,z8]),(0,[z444,z480,z1,z3,z4,z8]),(0,[z131,z0,z1,z2,z4,z301]),(0,[z0,z1,z2,z154,z4,z8]),(0,[z6,z0,z20,z3,z8,z509])],[(0,[z6,z111,z1,z3,z356,z8]),(0,[z6,z116,z14,z3,z4,z8])],[(0,[z29,z278,z1,z3,z4,z8]),(0,[z6,z0,z14,z217,z3,z4]),(0,[z6,z497,z1,z1011,z3,z4]),(0,[z6,z23,z14,z3,z4,z8]),(0,[z6,z0,z14,z3,z4,z5]),(0,[z6,z0,z1,z12,z3,z456]),(0,[z0,z1,z25,z3,z827,z4]),(0,[z6,z0,z1345,z3,z4,z8])],[(0,[z6,z0,z1,z1346,z4,z8]),(0,[z6,z0,z1,z1347,z3,z8]),(0,[z6,z0,z95,z3,z4,z1300])],[(0,[z6,z0,z303,z92,z4,z8]),(0,[z6,z0,z1348,z3,z4,z8]),(0,[z0,z241,z3,z4,z317,z8])],[(0,[z6,z1,z1349,z3,z4,z8]),(0,[z6,z0,z101,z3,z47,z4]),(0,[z6,z0,z1,z3,z4,z1350]),(0,[z6,z1,z9,z3,z4,z8]),(0,[z1351,z0,z1,z3,z4,z8]),(0,[z6,z18,z1,z297,z4,z8]),(0,[z6,z0,z1,z1176,z3,z721])]],
   [[(0,[z233,z0,z1,z3,z4,z1352]),(0,[z0,z1353,z1,z3,z4,z8]),(0,[z6,z0,z91,z53,z3,z4]),(0,[z6,z1,z152,z4,z408,z8]),(0,[z6,z1354,z1,z154,z4,z8]),(0,[z6,z116,z1,z12,z3,z8]),(0,[z6,z0,z1,z20,z3,z285])],[(0,[z6,z0,z1,z3,z1355,z8]),(0,[z6,z18,z1,z1281,z4,z8]),(0,[z6,z0,z1,z12,z3,z5])],[(0,[z29,z0,z1,z1089,z4,z8]),(0,[z6,z18,z14,z92,z4,z8])],[(0,[z29,z0,z1,z3,z210,z4]),(0,[z6,z544,z1,z3,z4,z8]),(0,[z6,z0,z1,z228,z25,z4]),(0,[z6,z1356,z1,z3,z4,z8]),(0,[z6,z1,z911,z12,z3,z8]),(0,[z98,z0,z3,z4,z8,z109])],[(0,[z6,z18,z1,z20,z35,z8]),(0,[z6,z139,z0,z1,z20,z62])],[(0,[z6,z56,z0,z3,z4,z8]),(0,[z0,z3,z4,z317,z8,z529]),(0,[z6,z0,z62,z3,z4,z529]),(0,[z924,z0,z14,z3,z4,z8]),(0,[z6,z0,z14,z12,z92,z8])],[(0,[z6,z0,z1,z3,z4,z1357]),(1,[z6,z0,z1,z20,z207]),(0,[z6,z0,z3,z4,z8,z1358]),(0,[z6,z0,z1,z84,z154,z4]),(0,[z0,z1,z20,z3,z827,z8])],[(0,[z6,z46,z3,z267,z4,z8]),(0,[z6,z1359,z1,z3,z4,z8]),(0,[z6,z0,z511,z62,z3,z4]),(0,[z33,z1,z3,z106,z35,z8]),(0,[z6,z0,z195,z152,z4,z8]),(0,[z273,z0,z1,z20,z8,z54])],[(0,[z29,z0,z1,z164,z3,z4]),(0,[z6,z1360,z0,z3,z4,z8]),(0,[z6,z18,z1,z217,z3,z4]),(0,[z6,z23,z53,z3,z4,z8]),(0,[z6,z0,z1,z20,z433,z25])],[(0,[z6,z0,z1361,z3,z4,z8]),(0,[z29,z0,z1,z358,z4,z8]),(0,[z218,z6,z18,z1,z20,z8]),(0,[z6,z14,z25,z89,z3,z4]),(0,[z1146,z0,z1,z3,z4,z8]),(0,[z6,z143,z1,z25,z3,z4]),(0,[z6,z0,z3,z4,z8,z1069])],[(0,[z29,z0,z1,z145,z4,z8]),(0,[z1131,z6,z0,z1,z221,z4]),(0,[z6,z1,z84,z89,z3,z4]),(0,[z6,z1004,z1,z3,z4,z8]),(0,[z6,z0,z1,z1362,z25,z4]),(0,[z6,z1334,z1,z62,z3,z4])],[(0,[z55,z435,z1,z20,z3,z8]),(0,[z100,z0,z1098,z3,z4,z8]),(0,[z6,z1363,z1,z3,z4,z8]),(0,[z6,z0,z3,z4,z8,z1364]),(0,[z6,z0,z14,z20,z8,z974])],[(0,[z29,z0,z1,z20,z130,z8]),(1,[z6,z0,z303,z20,z8]),(0,[z155,z0,z14,z3,z4,z8]),(0,[z6,z0,z1,z3,z4,z41]),(0,[z143,z1,z3,z4,z8,z90])],[(0,[z6,z0,z1,z62,z3,z244]),(0,[z6,z0,z1,z34,z174,z4]),(1,[z6,z0,z3,z4,z504]),(0,[z6,z1,z481,z3,z8,z306])],[(0,[z6,z0,z1,z1365,z4,z8]),(0,[z6,z30,z18,z1,z20,z8]),(0,[z6,z18,z53,z92,z4,z8]),(0,[z270,z0,z170,z3,z4,z8]),(0,[z381,z0,z1,z62,z3,z4])],[(0,[z6,z139,z14,z89,z4,z8]),(0,[z6,z0,z14,z20,z89,z8]),(0,[z6,z0,z1,z1366,z4,z8]),(0,[z273,z0,z1,z3,z4,z285]),(0,[z0,z1,z12,z3,z1188,z8]),(0,[z1367,z0,z1,z3,z4,z8])],[(0,[z6,z0,z1,z20,z1133,z8]),(0,[z1297,z6,z0,z34,z4,z8]),(0,[z6,z114,z14,z3,z4,z8])],[(0,[z6,z18,z38,z3,z4,z8]),(0,[z6,z0,z1,z84,z3,z4]),(0,[z6,z0,z20,z844,z3,z8])],[(0,[z0,z1,z3,z172,z4,z8]),(0,[z6,z1368,z1,z3,z4,z8]),(0,[z233,z0,z1,z1369,z3,z4]),(0,[z6,z1,z3,z4,z1370,z8]),(0,[z6,z18,z284,z3,z4,z8]),(0,[z270,z0,z1,z152,z4,z8]),(0,[z6,z1371,z1,z3,z4,z8]),(0,[z6,z1,z25,z3,z4,z188])],[(0,[z55,z118,z1,z3,z4,z8]),(0,[z6,z0,z1,z3,z1372,z8]),(0,[z29,z0,z1,z64,z4,z8]),(0,[z29,z417,z1,z315,z4,z8]),(0,[z6,z417,z1,z62,z3,z4]),(0,[z6,z14,z20,z89,z3,z8]),(0,[z6,z0,z1,z20,z85,z25])],[(0,[z29,z1331,z1,z3,z4,z8]),(0,[z6,z18,z57,z3,z4,z8]),(0,[z6,z0,z14,z3,z4,z512])],[(0,[z100,z1373,z0,z3,z4,z8]),(0,[z6,z114,z1,z12,z3,z8]),(0,[z6,z0,z42,z12,z3,z8]),(0,[z6,z0,z62,z3,z1207,z4])],[(0,[z29,z0,z1,z20,z355,z8]),(0,[z0,z1,z2,z4,z8,z1374]),(0,[z6,z143,z1,z3,z4,z8]),(0,[z6,z0,z1,z20,z62,z12]),(0,[z6,z0,z1,z355,z3,z1248])],[(0,[z890,z0,z654,z3,z4,z8]),(0,[z6,z0,z1,z1375,z3,z8]),(0,[z6,z30,z10,z20,z3,z8]),(0,[z61,z0,z14,z3,z4,z8]),(0,[z6,z18,z12,z53,z3,z8]),(0,[z6,z18,z1,z20,z8,z974]),(0,[z6,z0,z430,z1,z20,z8]),(0,[z6,z0,z170,z3,z210,z4]),(0,[z6,z0,z1,z25,z4,z52]),(0,[z6,z1,z1376,z3,z4,z8]),(0,[z6,z0,z3,z1377,z4,z8])],[(0,[z6,z0,z1,z3,z4,z1378]),(0,[z155,z18,z1,z3,z4,z8]),(0,[z155,z0,z53,z3,z4,z8]),(0,[z6,z1023,z0,z3,z4,z8]),(0,[z6,z1,z3,z43,z37,z44])],[(0,[z1379,z6,z0,z1,z20,z8]),(0,[z6,z18,z1,z272,z4,z8]),(0,[z0,z1,z80,z3,z564,z8]),(0,[z6,z0,z1,z12,z3,z512]),(0,[z6,z0,z1,z20,z25,z52])],[(0,[z278,z1,z2,z3,z4,z8]),(0,[z6,z1380,z1,z3,z4,z8]),(0,[z6,z18,z14,z94,z4,z8]),(0,[z70,z0,z1,z3,z4,z512]),(0,[z6,z14,z459,z94,z4,z8])],[(0,[z6,z0,z1,z1381,z3,z8]),(0,[z0,z1,z3,z4,z8,z1382]),(0,[z6,z0,z3,z1383,z4,z8]),(0,[z6,z0,z1,z85,z3,z1384]),(0,[z6,z18,z165,z1,z20,z8]),(0,[z6,z497,z1,z3,z4,z1385]),(0,[z6,z0,z1,z189,z3,z4]),(0,[z6,z0,z97,z1,z20,z5]),(0,[z0,z53,z3,z4,z271,z8]),(0,[z6,z1386,z1,z3,z4,z8]),(0,[z6,z0,z1,z152,z210,z4])],[(0,[z1387,z0,z1,z3,z4,z8]),(0,[z218,z0,z1,z717,z3,z8]),(0,[z61,z0,z1,z12,z3,z8]),(0,[z6,z0,z1,z12,z64,z8]),(0,[z6,z544,z1,z62,z3,z4])],[(0,[z65,z1,z919,z3,z4,z8]),(0,[z29,z0,z1,z1120,z4,z8])],[(0,[z6,z56,z0,z62,z3,z4]),(0,[z98,z0,z1,z3,z4,z8]),(0,[z218,z1,z89,z3,z160,z8]),(0,[z6,z0,z1388,z3,z4,z8]),(0,[z6,z1,z183,z3,z4,z462]),(0,[z6,z0,z195,z3,z8,z1010]),(0,[z6,z1,z3,z4,z8,z1389]),(0,[z6,z0,z62,z3,z4,z509])],[(0,[z6,z132,z1,z3,z4,z8]),(0,[z6,z0,z1,z1390,z3,z8]),(0,[z6,z111,z14,z3,z4,z8]),(0,[z72,z1,z2,z3,z4,z8]),(0,[z6,z18,z1,z1391,z4,z8]),(0,[z167,z1,z89,z3,z4,z8]),(0,[z6,z0,z53,z3,z685,z4]),(0,[z6,z0,z95,z3,z210,z4]),(0,[z6,z0,z95,z12,z3,z260]),(0,[z6,z0,z1,z1176,z3,z43]),(0,[z6,z0,z1,z25,z4,z180]),(0,[z6,z0,z424,z92,z4,z8])]],
   [[(0,[z29,z0,z1,z614,z4,z8]),(0,[z6,z0,z1392,z3,z4,z8]),(0,[z218,z6,z0,z1,z20,z25]),(0,[z6,z0,z1,z3,z839,z41]),(0,[z6,z0,z3,z350,z4,z8]),(0,[z6,z0,z1,z335,z20,z25]),(0,[z849,z0,z1,z25,z3,z4])],[(0,[z55,z6,z18,z1,z20,z8]),(0,[z29,z0,z20,z53,z4,z8]),(0,[z6,z0,z1,z159,z3,z8]),(0,[z6,z1,z3,z1393,z4,z8]),(0,[z6,z0,z3,z4,z8,z1394]),(0,[z6,z0,z14,z179,z4,z8])],[(0,[z233,z278,z1,z3,z4,z79]),(0,[z6,z18,z1,z12,z103,z8]),(0,[z6,z1,z508,z3,z1395,z4]),(0,[z6,z231,z0,z14,z20,z8]),(0,[z1396,z0,z1,z3,z4,z8])],[(0,[z61,z18,z1,z3,z4,z8]),(0,[z61,z0,z53,z3,z4,z8])],[(0,[z1,z3,z292,z87,z4,z8])],[(0,[z6,z0,z1,z3,z1397,z8]),(0,[z6,z30,z0,z1,z20,z25]),(0,[z6,z18,z0,z14,z20,z8]),(0,[z0,z1,z1398,z3,z4,z8])],[(0,[z6,z0,z1,z102,z247,z4]),(0,[z6,z1,z25,z3,z4,z261]),(0,[z6,z0,z1,z481,z3,z8])],[(0,[z29,z0,z1,z17,z315,z4]),(0,[z6,z0,z14,z189,z94,z4]),(0,[z6,z1399,z1,z3,z4,z8])],[(0,[z6,z0,z1,z20,z709,z8]),(0,[z6,z1,z89,z3,z356,z8]),(0,[z6,z0,z1,z1169,z3,z4]),(0,[z6,z0,z1400,z3,z4,z8])],[(0,[z6,z1401,z1,z3,z4,z8]),(0,[z0,z255,z3,z4,z1402,z8]),(0,[z0,z1,z3,z4,z1403,z8]),(0,[z6,z0,z1,z25,z141,z4]),(0,[z6,z72,z1,z3,z40,z8]),(0,[z6,z1404,z1,z3,z4,z8])],[],[(0,[z6,z251,z1405,z3,z4,z8]),(0,[z6,z69,z215,z3,z4,z8]),(0,[z6,z111,z53,z3,z4,z8]),(0,[z6,z1406,z1,z3,z4,z8]),(0,[z6,z1,z190,z3,z459,z8]),(0,[z6,z0,z1,z189,z12,z3]),(0,[z6,z1407,z1,z3,z4,z8]),(0,[z6,z0,z424,z401,z3,z8])],[(0,[z0,z1,z3,z1408,z4,z8]),(0,[z6,z0,z3,z4,z8,z1409])],[(0,[z6,z18,z1,z179,z4,z8]),(0,[z6,z1410,z1,z3,z4,z8])],[(0,[z6,z0,z1,z1411,z3,z4]),(0,[z6,z0,z1,z3,z696,z4]),(0,[z0,z1,z607,z2,z4,z8]),(0,[z6,z1,z3,z4,z261,z8]),(0,[z6,z0,z14,z1198,z20,z8]),(0,[z0,z14,z73,z3,z4,z8]),(0,[z6,z0,z1,z3,z1412,z4])],[(0,[z55,z146,z435,z3,z4,z8]),(0,[z65,z6,z56,z3,z4,z8]),(0,[z0,z1,z3,z4,z1413,z8]),(0,[z6,z89,z3,z4,z8,z372]),(0,[z6,z143,z1,z62,z3,z4]),(0,[z1,z3,z4,z8,z188,z211]),(0,[z6,z0,z1,z355,z213,z3])],[(0,[z444,z29,z0,z1,z20,z8]),(0,[z6,z0,z1,z17,z3,z4]),(0,[z6,z0,z1,z3,z4,z1414]),(0,[z18,z1,z3,z827,z4,z8]),(0,[z227,z1,z89,z3,z4,z8]),(0,[z6,z0,z206,z20,z3,z8]),(0,[z1415,z0,z1,z3,z4,z8])],[(0,[z6,z0,z1,z68,z460,z3]),(0,[z6,z0,z14,z247,z4,z8])],[(0,[z6,z46,z1,z3,z4,z8]),(0,[z131,z111,z1,z2,z4,z8]),(0,[z0,z1,z221,z2,z4,z8]),(0,[z6,z30,z1416,z3,z4,z8]),(0,[z6,z72,z1,z20,z3,z8]),(0,[z0,z1,z25,z3,z4,z299])],[(0,[z29,z0,z790,z3,z4,z8]),(0,[z29,z0,z1,z3,z4,z41]),(0,[z6,z0,z1,z20,z25,z160]),(0,[z6,z0,z14,z666,z20,z8]),(0,[z6,z14,z3,z4,z8,z1417]),(0,[z6,z1,z20,z775,z3,z8])],[(0,[z6,z0,z1,z3,z1418,z4]),(0,[z29,z0,z1,z390,z20,z8]),(0,[z6,z1,z20,z3,z8,z307]),(0,[z6,z251,z252,z3,z4,z8]),(0,[z6,z0,z1,z20,z67,z8]),(0,[z1064,z0,z1,z3,z4,z8])],[(0,[z1419,z0,z1,z3,z4,z8]),(0,[z6,z0,z25,z53,z92,z4]),(0,[z6,z0,z1420,z3,z4,z8]),(0,[z534,z0,z1,z25,z92,z4]),(0,[z6,z0,z1,z401,z25,z3])],[(0,[z1421,z6,z0,z1,z20,z8]),(0,[z6,z0,z1,z3,z244,z8])],[(0,[z0,z1,z2,z3,z4,z41]),(0,[z98,z0,z1,z62,z3,z4])],[(0,[z55,z6,z0,z1,z20,z25]),(0,[z29,z0,z1,z84,z3,z4]),(0,[z6,z132,z1,z62,z3,z4]),(0,[z6,z0,z303,z12,z3,z8]),(0,[z6,z1,z25,z89,z3,z4]),(0,[z6,z25,z53,z89,z3,z4]),(0,[z0,z1,z12,z3,z8,z211])],[(0,[z61,z6,z30,z3,z4,z8]),(0,[z6,z0,z1,z25,z80,z3]),(0,[z6,z0,z1,z62,z183,z4]),(0,[z1422,z0,z1,z3,z4,z8]),(0,[z0,z1,z1423,z3,z4,z8])],[(0,[z6,z0,z1,z1424,z4,z8]),(0,[z0,z1,z321,z20,z3,z8]),(0,[z98,z0,z1,z3,z43,z44])],[(0,[z29,z0,z1,z102,z3,z4]),(0,[z6,z417,z1,z460,z3,z4]),(0,[z6,z440,z0,z14,z20,z8]),(0,[z0,z1,z3,z4,z8,z1425]),(0,[z245,z6,z0,z3,z330,z8]),(1,[z6,z23,z1,z20,z8]),(0,[z1396,z0,z1,z62,z3,z4]),(0,[z6,z1,z3,z43,z188,z44])],[(0,[z6,z0,z1426,z3,z4,z8]),(0,[z29,z0,z1,z20,z221,z8]),(0,[z6,z1,z89,z3,z47,z4]),(0,[z6,z0,z1,z3,z4,z1427]),(0,[z6,z18,z14,z12,z3,z8]),(0,[z6,z18,z284,z103,z4,z8]),(0,[z6,z298,z1,z3,z4,z462]),(0,[z6,z14,z3,z187,z4,z8])],[(0,[z6,z1428,z1,z3,z4,z8]),(0,[z0,z255,z327,z3,z4,z8]),(0,[z29,z143,z1,z3,z4,z8]),(0,[z6,z1,z3,z1391,z4,z8]),(0,[z268,z0,z38,z3,z4,z8]),(0,[z6,z89,z3,z688,z4,z8]),(0,[z454,z33,z1,z3,z35,z8]),(0,[z6,z0,z1429,z3,z4,z8])],[(0,[z29,z0,z1,z20,z94,z8]),(0,[z781,z1,z2,z3,z4,z8])],[(0,[z6,z1,z3,z4,z8,z1430]),(0,[z1431,z0,z1,z3,z4,z8]),(0,[z0,z1,z3,z4,z1432,z8]),(0,[z6,z1,z91,z3,z187,z4])]],
   [[(0,[z6,z146,z89,z3,z4,z8]),(0,[z29,z0,z1,z541,z4,z8]),(0,[z29,z1,z92,z187,z4,z8]),(0,[z0,z1,z1433,z3,z4,z8])],[(0,[z6,z1434,z1,z3,z4,z8]),(0,[z0,z421,z2,z3,z4,z8]),(0,[z6,z0,z1,z1435,z3,z4]),(0,[z6,z0,z1436,z3,z4,z8]),(0,[z6,z18,z1,z20,z96,z8]),(0,[z0,z1,z3,z4,z8,z1437]),(0,[z6,z1,z3,z1438,z4,z8])],[(0,[z6,z0,z1,z1439,z3,z8]),(0,[z6,z0,z1,z1440,z3,z8]),(0,[z6,z1,z20,z89,z3,z8]),(0,[z6,z0,z1,z20,z8,z779]),(0,[z6,z0,z121,z3,z1008,z8]),(0,[z6,z0,z1,z1441,z3,z8]),(0,[z6,z134,z3,z4,z8,z306])],[(0,[z6,z0,z1,z3,z1442,z8]),(0,[z233,z0,z1,z3,z47,z4]),(0,[z218,z0,z1,z25,z3,z160]),(0,[z0,z1,z12,z3,z172,z8]),(0,[z273,z0,z1,z20,z3,z8])],[(0,[z55,z1443,z1,z3,z4,z8]),(0,[z6,z0,z1444,z3,z4,z8]),(0,[z6,z1445,z1,z3,z4,z8]),(1,[z61,z30,z3,z4,z8])],[(0,[z29,z6,z0,z20,z53,z8]),(0,[z6,z0,z1,z20,z102,z3]),(0,[z0,z1,z3,z4,z1446,z8]),(0,[z770,z6,z1,z3,z4,z8]),(0,[z1217,z6,z0,z1,z20,z3]),(0,[z886,z6,z0,z1,z3,z44]),(0,[z0,z1,z12,z92,z158,z8])],[(0,[z6,z0,z1,z3,z4,z1447]),(0,[z6,z0,z170,z3,z1448,z8]),(0,[z0,z12,z53,z2,z3,z8]),(0,[z579,z6,z0,z1,z20,z8]),(0,[z6,z0,z14,z25,z92,z4]),(0,[z6,z0,z122,z3,z4,z344]),(0,[z6,z0,z914,z25,z3,z4])],[(0,[z176,z0,z1,z3,z536,z8]),(0,[z6,z14,z557,z3,z4,z8]),(0,[z6,z0,z1,z256,z3,z4]),(0,[z6,z0,z159,z53,z3,z8]),(0,[z333,z1,z89,z3,z4,z8]),(0,[z6,z0,z3,z107,z8,z1449]),(0,[z6,z23,z1,z20,z130,z8])],[(0,[z6,z0,z3,z267,z4,z8]),(0,[z29,z0,z1,z159,z3,z8]),(0,[z6,z0,z1,z68,z3,z8]),(0,[z0,z14,z3,z158,z4,z8]),(0,[z6,z0,z1,z20,z189,z3]),(0,[z0,z73,z1,z20,z3,z8]),(0,[z273,z6,z0,z1,z20,z8]),(0,[z0,z1,z20,z8,z90,z54])],[(0,[z29,z826,z1,z3,z4,z8]),(0,[z29,z139,z0,z1,z20,z8]),(0,[z6,z184,z14,z3,z4,z8]),(0,[z6,z0,z3,z83,z150,z8])],[(0,[z6,z555,z1,z3,z4,z8]),(0,[z0,z1,z3,z174,z4,z106])],[(0,[z29,z0,z1,z891,z20,z8]),(0,[z29,z1,z3,z428,z4,z8]),(0,[z6,z0,z1450,z3,z4,z8]),(0,[z6,z0,z1,z25,z3,z356]),(0,[z0,z1,z27,z3,z423,z4]),(0,[z6,z46,z1,z62,z3,z4]),(0,[z6,z241,z3,z232,z4,z8]),(0,[z6,z0,z175,z12,z3,z8]),(0,[z6,z1,z3,z187,z4,z344])],[(0,[z6,z18,z435,z1,z20,z8]),(0,[z0,z255,z3,z716,z4,z8]),(0,[z29,z6,z18,z1,z25,z4]),(0,[z0,z1451,z1,z3,z4,z8]),(0,[z362,z0,z1,z25,z3,z4])],[(0,[z6,z1,z1452,z3,z4,z8]),(0,[z29,z0,z1,z25,z2,z4]),(0,[z29,z0,z1,z481,z3,z8]),(0,[z6,z251,z252,z62,z3,z4]),(1,[z6,z0,z206,z20,z8])],[(0,[z0,z14,z62,z2,z3,z4]),(0,[z450,z6,z18,z1,z20,z8]),(0,[z6,z18,z1,z159,z4,z8]),(0,[z6,z165,z89,z3,z107,z8]),(0,[z6,z0,z1453,z3,z4,z8]),(0,[z0,z14,z3,z4,z8,z211]),(0,[z6,z0,z702,z53,z4,z8]),(0,[z6,z3,z37,z350,z4,z8])],[(0,[z29,z231,z1,z3,z232,z8]),(0,[z6,z1454,z0,z3,z4,z8]),(0,[z6,z30,z9,z3,z4,z8]),(0,[z6,z0,z1,z3,z4,z1455]),(0,[z6,z1,z1456,z3,z4,z8])],[(0,[z6,z0,z1,z20,z919,z8]),(0,[z6,z0,z937,z1,z25,z4]),(0,[z29,z0,z1,z20,z260,z8]),(0,[z0,z1,z20,z25,z2,z4]),(0,[z218,z0,z14,z3,z160,z8]),(0,[z6,z18,z1,z80,z3,z8]),(0,[z6,z0,z14,z3,z339,z8]),(0,[z6,z241,z3,z4,z8,z39])],[(0,[z6,z1457,z1,z3,z4,z8]),(0,[z29,z0,z1,z3,z4,z207]),(0,[z6,z1,z115,z3,z459,z8])],[(0,[z6,z18,z1,z25,z92,z4]),(0,[z6,z1,z1391,z103,z4,z8]),(0,[z155,z0,z3,z4,z8,z509])],[(0,[z29,z0,z1,z20,z4,z8]),(0,[z176,z278,z1,z3,z4,z8]),(0,[z6,z402,z18,z1,z20,z8]),(0,[z1458,z0,z1,z3,z4,z8])],[(0,[z6,z1459,z1,z3,z4,z8]),(0,[z30,z10,z2,z3,z4,z8]),(0,[z6,z18,z1,z20,z62,z4]),(0,[z6,z440,z1,z1105,z3,z4]),(0,[z6,z0,z375,z3,z4,z104]),(0,[z6,z378,z1,z25,z3,z4]),(0,[z1460,z0,z1,z3,z4,z8])],[(0,[z29,z1,z3,z4,z261,z8]),(0,[z29,z131,z0,z1,z20,z8]),(0,[z6,z1289,z1,z247,z4,z8]),(0,[z6,z0,z3,z4,z8,z1461]),(0,[z6,z0,z3,z93,z4,z8])],[(0,[z6,z18,z134,z3,z4,z8]),(0,[z6,z18,z1,z59,z3,z4]),(0,[z70,z0,z1,z3,z339,z8]),(0,[z6,z0,z14,z12,z53,z8]),(0,[z6,z0,z121,z3,z107,z8]),(0,[z6,z0,z1,z62,z279,z4])],[(0,[z6,z0,z1,z20,z541,z8]),(0,[z1462,z0,z1,z3,z4,z8]),(0,[z6,z0,z1,z256,z12,z3]),(0,[z6,z114,z1,z164,z3,z4]),(0,[z357,z0,z1,z3,z40,z8]),(0,[z0,z1,z3,z158,z4,z344]),(0,[z6,z1,z25,z3,z4,z1129])],[(0,[z444,z0,z654,z12,z3,z8]),(0,[z6,z1463,z1,z3,z4,z8]),(0,[z6,z0,z1,z1464,z3,z4]),(0,[z6,z0,z3,z4,z8,z1465]),(0,[z886,z6,z0,z14,z20,z8]),(0,[z6,z781,z1,z3,z40,z8]),(0,[z6,z0,z3,z4,z8,z109]),(0,[z6,z298,z1,z452,z3,z4])],[(0,[z6,z1,z89,z472,z4,z8]),(0,[z6,z1,z1466,z3,z4,z8]),(0,[z0,z1,z214,z3,z177,z8]),(0,[z6,z18,z231,z1,z20,z8]),(0,[z6,z0,z34,z236,z4,z8]),(0,[z6,z0,z1,z3,z721,z44]),(0,[z6,z23,z1,z401,z3,z8])],[(0,[z6,z0,z1467,z3,z4,z8]),(0,[z6,z0,z305,z3,z4,z260]),(0,[z6,z0,z122,z91,z3,z4])],[(0,[z6,z1468,z1,z3,z4,z8]),(0,[z6,z0,z1,z1469,z3,z8]),(0,[z6,z0,z583,z3,z4,z8])],[(0,[z0,z118,z1,z3,z4,z8]),(0,[z6,z549,z1,z89,z4,z8]),(0,[z0,z1,z2,z4,z8,z168]),(0,[z176,z1,z3,z428,z177,z8]),(0,[z6,z0,z14,z569,z4,z8]),(0,[z218,z18,z1,z3,z160,z8]),(0,[z218,z0,z53,z3,z160,z8]),(0,[z219,z0,z53,z3,z4,z8]),(0,[z137,z0,z424,z3,z4,z8])],[(0,[z29,z0,z1,z3,z244,z8]),(1,[z29,z0,z20,z53,z8]),(0,[z29,z0,z1,z25,z315,z4]),(0,[z6,z0,z1,z25,z481,z52])],[(0,[z6,z0,z1,z1470,z3,z4]),(0,[z6,z0,z241,z3,z4,z8]),(0,[z357,z72,z1,z3,z4,z8]),(0,[z6,z0,z3,z1471,z4,z8])],[(0,[z6,z0,z1,z12,z3,z304]),(0,[z131,z1,z89,z2,z4,z8]),(0,[z6,z1,z3,z4,z8,z1472]),(0,[z6,z0,z1,z159,z25,z3]),(0,[z6,z544,z14,z92,z4,z8]),(0,[z6,z0,z401,z3,z83,z8])]],
   [[(0,[z6,z0,z1473,z3,z4,z8]),(0,[z131,z6,z18,z1,z20,z8]),(0,[z6,z0,z14,z20,z8,z54]),(0,[z357,z0,z1,z20,z3,z8])],[(0,[z6,z1,z89,z3,z40,z8]),(0,[z6,z781,z1,z20,z3,z8]),(0,[z0,z95,z3,z4,z260,z489]),(0,[z6,z378,z1,z3,z4,z8]),(0,[z6,z0,z1,z1474,z20,z8])],[(0,[z6,z0,z1,z1475,z3,z8]),(0,[z227,z0,z14,z3,z4,z8]),(0,[z6,z1,z3,z4,z8,z1417]),(0,[z6,z1,z64,z643,z4,z8])],[(0,[z6,z0,z206,z92,z4,z8]),(0,[z6,z0,z1,z20,z1120,z8])],[(1,[z29,z18,z1,z25,z4]),(0,[z29,z0,z1,z892,z4,z8]),(0,[z6,z0,z1,z25,z4,z1374]),(0,[z1476,z0,z1,z3,z4,z8])],[(0,[z0,z937,z1,z2,z4,z8]),(0,[z6,z0,z101,z221,z4,z8]),(1,[z6,z1,z20,z25,z89]),(0,[z454,z0,z1,z67,z4,z8]),(0,[z6,z0,z1477,z3,z4,z8]),(0,[z6,z0,z1478,z3,z4,z8]),(0,[z357,z6,z0,z1,z20,z8]),(0,[z6,z72,z1,z92,z4,z8]),(0,[z450,z6,z0,z1,z20,z25]),(0,[z886,z6,z0,z1,z3,z974]),(0,[z6,z0,z1,z85,z355,z3]),(0,[z1387,z0,z1,z266,z4,z8])],[(0,[z6,z18,z1,z3,z356,z8]),(0,[z6,z0,z53,z3,z356,z8]),(0,[z0,z1,z34,z4,z106,z8]),(0,[z6,z0,z14,z62,z130,z4])],[(0,[z29,z0,z875,z1,z20,z8]),(0,[z6,z18,z1,z20,z12,z8]),(0,[z6,z0,z1,z3,z43,z229]),(0,[z736,z0,z1,z12,z3,z8]),(0,[z98,z0,z1,z266,z4,z8])],[(0,[z29,z65,z0,z1,z20,z8]),(0,[z6,z1479,z1,z3,z4,z8]),(0,[z0,z1,z77,z2,z4,z8]),(0,[z6,z18,z1,z20,z2,z8]),(0,[z6,z0,z14,z3,z4,z285])],[(0,[z6,z0,z1,z1480,z3,z4]),(0,[z6,z18,z251,z1,z20,z8]),(0,[z6,z0,z1,z3,z4,z1481]),(0,[z6,z0,z1,z20,z4,z207]),(0,[z6,z14,z905,z3,z4,z8]),(0,[z6,z0,z170,z3,z330,z8])],[(0,[z29,z0,z1,z335,z20,z8]),(0,[z6,z1482,z0,z3,z4,z8])],[(0,[z6,z480,z1,z3,z4,z8]),(0,[z6,z1,z3,z187,z4,z8]),(0,[z6,z209,z170,z3,z49,z8]),(0,[z6,z0,z424,z3,z150,z8])],[(0,[z6,z132,z1,z3,z4,z301]),(0,[z6,z0,z1,z1483,z3,z4]),(0,[z6,z0,z252,z1,z20,z25]),(0,[z6,z18,z25,z53,z3,z4]),(0,[z6,z0,z1,z20,z594,z25]),(0,[z0,z3,z827,z350,z4,z8])],[(0,[z131,z0,z1,z2,z356,z8]),(0,[z6,z30,z1484,z3,z4,z8]),(0,[z1080,z1,z1175,z3,z4,z8]),(0,[z6,z0,z133,z20,z8,z54]),(0,[z6,z0,z1,z12,z3,z285]),(0,[z6,z0,z62,z3,z83,z4])],[(0,[z6,z0,z14,z3,z47,z4]),(0,[z227,z18,z1,z3,z4,z8]),(0,[z227,z0,z53,z3,z4,z8]),(0,[z6,z14,z89,z92,z4,z8]),(0,[z163,z0,z1,z20,z3,z8]),(0,[z6,z205,z3,z4,z8,z509]),(0,[z6,z0,z1,z213,z3,z4])],[(0,[z0,z14,z2,z3,z4,z8]),(0,[z29,z0,z1,z68,z3,z8]),(0,[z29,z0,z3,z267,z4,z8]),(0,[z0,z101,z3,z160,z4,z8]),(0,[z6,z0,z1,z3,z4,z1485]),(0,[z6,z0,z95,z152,z4,z8])],[(0,[z6,z0,z1,z1486,z3,z4]),(0,[z6,z0,z421,z3,z4,z8]),(0,[z6,z30,z1487,z3,z4,z8]),(0,[z0,z1488,z1,z3,z4,z8]),(0,[z6,z0,z1,z20,z792,z8]),(0,[z6,z0,z1,z25,z4,z974])],[(0,[z6,z0,z1,z20,z1043,z8]),(0,[z0,z1489,z1,z3,z4,z8]),(0,[z6,z0,z1,z62,z130,z150]),(0,[z739,z0,z1,z3,z4,z8])],[(0,[z209,z1,z2,z3,z4,z8]),(0,[z6,z0,z3,z1490,z4,z8]),(0,[z6,z0,z14,z25,z94,z4])],[(0,[z6,z0,z1,z3,z4,z8]),(0,[z29,z0,z1,z62,z2,z4]),(0,[z233,z0,z1,z3,z4,z949]),(1,[z29,z0,z1,z68,z8]),(0,[z26,z0,z1,z20,z3,z302])],[(0,[z6,z0,z3,z4,z1491,z117])],[(0,[z100,z0,z327,z3,z4,z8])],[(0,[z29,z1454,z0,z3,z4,z8]),(0,[z6,z1,z286,z215,z3,z8]),(1,[z6,z18,z20,z53,z8]),(0,[z6,z18,z20,z53,z3,z8]),(0,[z623,z0,z1,z3,z4,z8]),(0,[z6,z0,z14,z225,z4,z8]),(0,[z6,z0,z1,z25,z12,z3]),(0,[z273,z0,z1,z92,z4,z8])],[(0,[z6,z18,z16,z3,z4,z8]),(0,[z0,z1,z3,z158,z4,z8]),(0,[z6,z0,z241,z62,z3,z4]),(0,[z6,z1492,z1,z3,z4,z8]),(0,[z448,z6,z1,z272,z3,z8])],[(0,[z6,z18,z1,z20,z315,z8]),(0,[z6,z0,z3,z1493,z4,z8]),(0,[z6,z18,z1,z322,z4,z8]),(0,[z6,z0,z1,z3,z4,z611])],[(0,[z6,z1,z25,z3,z4,z306])],[(0,[z29,z0,z1,z3,z4,z344]),(0,[z6,z0,z216,z3,z4,z304]),(0,[z6,z18,z1,z3,z47,z4]),(0,[z6,z0,z53,z3,z47,z4]),(0,[z0,z1,z3,z1494,z4,z8])],[(0,[z1155,z29,z0,z1,z20,z8]),(0,[z29,z0,z1,z20,z198,z8]),(0,[z6,z0,z1,z92,z287,z8]),(0,[z1495,z0,z1,z3,z4,z8]),(0,[z6,z0,z1,z20,z695,z8]),(0,[z419,z1,z89,z3,z4,z8]),(0,[z6,z14,z781,z3,z4,z8])],[(0,[z268,z0,z1,z80,z3,z8]),(0,[z6,z284,z89,z3,z4,z8]),(0,[z1496,z0,z1,z3,z4,z8]),(0,[z6,z0,z1,z24,z3,z1078])],[(0,[z6,z53,z89,z3,z4,z8]),(0,[z6,z18,z14,z25,z3,z4])],[(0,[z29,z0,z1,z566,z4,z8]),(0,[z6,z209,z1,z20,z3,z8])],[(0,[z29,z0,z3,z4,z8,z109]),(0,[z6,z1497,z1,z3,z4,z8]),(0,[z579,z6,z1,z3,z4,z565]),(0,[z1498,z0,z1,z3,z4,z8]),(0,[z6,z1,z25,z4,z306,z52])]],
   [[(0,[z6,z0,z1,z1499,z4,z8])],[(0,[z6,z0,z221,z53,z4,z8]),(0,[z6,z1,z89,z154,z4,z8]),(0,[z6,z0,z19,z67,z4,z8]),(0,[z6,z0,z3,z1500,z4,z8]),(0,[z6,z0,z1,z20,z25,z53]),(0,[z6,z0,z1,z62,z154,z4])],[(0,[z6,z18,z1,z759,z4,z8]),(0,[z6,z424,z89,z3,z4,z8]),(0,[z6,z140,z0,z1,z20,z8]),(0,[z6,z525,z1,z20,z3,z8])],[(0,[z6,z0,z3,z4,z8,z1501]),(0,[z29,z0,z1,z62,z315,z4]),(0,[z6,z139,z0,z14,z25,z4])],[(0,[z6,z480,z1,z62,z3,z4]),(0,[z6,z0,z1,z3,z1502,z8]),(0,[z6,z30,z10,z12,z3,z8]),(0,[z268,z1,z89,z3,z4,z8]),(0,[z6,z0,z34,z53,z4,z8]),(0,[z6,z0,z67,z1116,z4,z8]),(0,[z237,z0,z1,z1369,z3,z4])],[(0,[z6,z18,z66,z1,z20,z8]),(0,[z6,z1503,z1,z3,z4,z8]),(0,[z6,z18,z3,z243,z4,z8]),(0,[z6,z0,z133,z375,z3,z4]),(0,[z0,z1,z1504,z3,z4,z8])],[(0,[z6,z0,z937,z53,z4,z8]),(0,[z1,z2,z3,z87,z4,z8]),(0,[z6,z14,z89,z94,z4,z8]),(0,[z6,z1,z3,z4,z8,z1505]),(0,[z6,z657,z1,z1506,z3,z8]),(0,[z6,z0,z1,z25,z12,z92])],[(0,[z492,z0,z255,z3,z4,z8]),(0,[z551,z6,z18,z1,z20,z8]),(0,[z6,z0,z1,z3,z839,z8]),(0,[z6,z1507,z1,z3,z4,z8])],[(0,[z29,z18,z1,z25,z4,z8]),(0,[z29,z0,z50,z3,z4,z117]),(0,[z0,z1,z62,z1508,z3,z4])],[(0,[z176,z0,z1,z3,z1448,z8]),(0,[z6,z0,z421,z62,z3,z4]),(0,[z6,z497,z241,z3,z4,z462]),(0,[z6,z0,z14,z20,z25,z4]),(0,[z6,z0,z3,z4,z8,z1509]),(0,[z6,z0,z50,z3,z4,z1510]),(0,[z155,z0,z1,z25,z4,z52])],[(0,[z6,z1511,z1,z3,z4,z8]),(0,[z6,z0,z1512,z3,z4,z8]),(0,[z942,z6,z0,z1,z20,z8])],[(0,[z66,z1,z1513,z3,z4,z8]),(0,[z6,z1,z1514,z3,z4,z8]),(0,[z534,z0,z1,z20,z3,z8]),(0,[z6,z1,z25,z889,z3,z4]),(0,[z6,z0,z25,z3,z4,z509])],[(0,[z6,z0,z1,z62,z3,z4]),(0,[z6,z0,z1,z1515,z3,z8]),(0,[z6,z18,z3,z4,z8,z354]),(0,[z6,z18,z1,z1053,z4,z8]),(0,[z98,z0,z57,z3,z4,z8])],[(0,[z6,z1516,z1,z3,z4,z8]),(0,[z6,z0,z284,z159,z3,z8]),(0,[z6,z0,z19,z20,z3,z8])],[(0,[z6,z1,z3,z1517,z4,z8]),(0,[z6,z0,z1,z20,z4,z5])],[(0,[z29,z0,z1,z513,z4,z8]),(0,[z1518,z6,z1,z3,z4,z8]),(0,[z6,z1519,z1,z3,z4,z8]),(0,[z6,z0,z3,z1520,z4,z8]),(0,[z6,z0,z1,z1521,z4,z8]),(0,[z6,z0,z1,z3,z43,z44])],[(0,[z6,z0,z1,z1522,z3,z4]),(0,[z0,z1523,z1,z3,z4,z8])],[(0,[z0,z1,z3,z4,z8,z1524]),(0,[z6,z0,z1,z20,z77,z8]),(0,[z6,z0,z95,z3,z4,z21]),(0,[z6,z116,z95,z3,z4,z8]),(0,[z1082,z0,z1,z27,z3,z4]),(0,[z0,z1,z1508,z3,z4,z8]),(0,[z6,z0,z1,z85,z266,z4])],[(0,[z1525,z0,z1,z3,z4,z8]),(0,[z0,z1,z3,z4,z1526,z8])],[(0,[z6,z0,z14,z3,z40,z8]),(0,[z357,z0,z1,z92,z4,z8])],[(0,[z6,z30,z1527,z3,z4,z8]),(0,[z0,z14,z3,z4,z271,z8])],[(0,[z6,z0,z255,z1,z20,z25]),(0,[z0,z1,z12,z2,z3,z8]),(0,[z6,z18,z170,z3,z49,z8]),(0,[z6,z18,z1,z20,z25,z4])],[],[(0,[z6,z0,z1528,z3,z4,z8]),(0,[z6,z101,z3,z428,z4,z8]),(0,[z6,z0,z1,z20,z607,z8]),(0,[z6,z0,z345,z3,z4,z8]),(0,[z209,z1,z3,z4,z271,z8]),(0,[z0,z1,z20,z3,z8,z211])],[(0,[z6,z1026,z0,z1,z25,z4]),(0,[z6,z0,z1,z3,z1529,z8]),(0,[z0,z95,z2,z3,z4,z260]),(0,[z1,z1318,z2,z3,z4,z8]),(0,[z0,z1,z102,z2,z3,z4]),(0,[z6,z0,z1530,z3,z4,z8]),(0,[z6,z1531,z0,z1,z20,z8]),(0,[z6,z0,z14,z62,z94,z4]),(0,[z0,z1,z25,z3,z172,z4]),(0,[z6,z53,z3,z4,z8,z386]),(0,[z6,z0,z1,z12,z566,z8]),(0,[z155,z0,z1,z481,z3,z8]),(0,[z0,z57,z3,z4,z8,z211])],[(0,[z0,z101,z3,z4,z8,z302]),(0,[z6,z0,z1,z20,z993,z8]),(0,[z6,z1,z3,z1016,z4,z8])],[(0,[z6,z0,z1,z3,z4,z1532]),(0,[z6,z18,z1,z3,z389,z4]),(0,[z6,z18,z97,z1,z25,z4]),(0,[z6,z72,z14,z3,z4,z8]),(0,[z0,z1,z25,z92,z158,z4]),(0,[z6,z0,z424,z25,z3,z4])],[(0,[z0,z1,z25,z2,z4,z52]),(0,[z0,z1,z1533,z3,z4,z8]),(0,[z6,z18,z1,z20,z395,z8]),(0,[z6,z0,z1,z115,z3,z8])],[(1,[z6,z0,z1,z20,z301]),(0,[z6,z0,z1,z159,z217,z3]),(0,[z6,z139,z0,z1,z20,z512]),(0,[z6,z0,z14,z20,z3,z8]),(0,[z6,z0,z14,z20,z62,z8]),(0,[z6,z0,z14,z1,z20,z25]),(0,[z6,z0,z1,z152,z84,z4])],[(0,[z943,z0,z1,z3,z4,z8]),(0,[z131,z18,z1,z2,z4,z8]),(0,[z131,z0,z53,z2,z4,z8]),(0,[z6,z0,z206,z12,z3,z8])],[(0,[z0,z1,z2,z3,z4,z8]),(0,[z70,z0,z206,z3,z4,z8]),(0,[z6,z497,z1,z3,z4,z462]),(0,[z0,z14,z3,z4,z489,z8]),(0,[z0,z1,z62,z3,z4,z489]),(0,[z551,z6,z0,z1,z20,z25]),(0,[z6,z0,z1,z12,z3,z420])],[(0,[z6,z0,z3,z4,z8,z1534]),(0,[z6,z0,z1535,z3,z4,z8]),(0,[z6,z18,z1,z3,z40,z8]),(0,[z6,z72,z1,z12,z3,z8]),(0,[z6,z0,z53,z3,z40,z8])]],
   [[(0,[z6,z251,z615,z3,z4,z8]),(0,[z0,z1,z12,z3,z564,z8])],[(0,[z6,z1536,z1,z3,z4,z8]),(0,[z431,z29,z0,z1,z20,z8]),(0,[z1,z12,z89,z2,z3,z8]),(0,[z0,z1,z20,z25,z2,z3]),(0,[z6,z0,z1,z1537,z4,z8]),(0,[z6,z0,z1,z12,z67,z8]),(1,[z6,z0,z14,z20,z62])],[(0,[z6,z0,z1,z3,z4,z1538]),(0,[z6,z0,z1,z1539,z4,z8]),(0,[z0,z170,z2,z3,z49,z8]),(0,[z0,z1,z1540,z3,z4,z8]),(0,[z148,z402,z1,z3,z4,z8]),(0,[z70,z0,z1,z20,z3,z8]),(0,[z0,z1,z20,z3,z172,z8])],[(0,[z6,z0,z165,z1,z152,z8])],[(0,[z0,z1,z20,z25,z2,z8]),(0,[z6,z18,z1,z159,z103,z8]),(0,[z6,z1354,z1,z3,z4,z8])],[(0,[z6,z0,z743,z1,z20,z8]),(0,[z6,z0,z1,z62,z277,z4]),(0,[z6,z0,z1,z3,z1541,z8]),(0,[z6,z18,z1,z20,z62,z3]),(0,[z454,z0,z1,z59,z3,z4]),(0,[z6,z205,z1,z25,z4,z52])],[(0,[z6,z0,z1190,z3,z4,z8])],[(0,[z6,z1,z17,z89,z3,z4]),(0,[z0,z1,z321,z12,z3,z8]),(0,[z454,z1,z89,z3,z4,z8]),(0,[z6,z0,z1,z1270,z67,z4]),(0,[z6,z0,z3,z4,z108,z8]),(0,[z6,z0,z1,z702,z25,z4]),(0,[z6,z525,z1,z85,z3,z4])],[(0,[z6,z0,z1542,z3,z4,z8]),(0,[z6,z18,z1,z20,z62,z8]),(0,[z6,z0,z1,z1543,z4,z8]),(0,[z6,z0,z20,z62,z53,z3]),(0,[z6,z0,z1,z20,z1544,z3])],[(0,[z56,z66,z0,z3,z4,z8]),(0,[z431,z0,z1,z3,z4,z1156]),(0,[z29,z0,z1,z20,z103,z8]),(0,[z233,z0,z1,z221,z4,z8]),(0,[z6,z0,z95,z702,z3,z4]),(0,[z6,z0,z1,z3,z156,z8]),(0,[z6,z0,z1545,z3,z4,z8])],[(0,[z143,z1,z2,z3,z4,z8]),(0,[z6,z0,z1,z102,z12,z3]),(0,[z6,z984,z252,z3,z4,z8])],[(0,[z273,z0,z14,z3,z4,z8])],[(0,[z6,z118,z1,z3,z4,z8]),(0,[z6,z0,z1546,z3,z4,z8]),(0,[z0,z241,z2,z3,z4,z8]),(0,[z6,z0,z1,z1547,z4,z8]),(0,[z6,z0,z1,z62,z3,z156]),(0,[z6,z525,z1,z3,z43,z4])],[(0,[z6,z0,z3,z902,z4,z8]),(0,[z6,z0,z3,z1548,z4,z8]),(0,[z6,z1,z3,z392,z35,z8]),(0,[z6,z0,z1,z1549,z4,z8]),(0,[z1211,z6,z0,z3,z4,z8]),(0,[z6,z0,z1,z85,z145,z3])],[],[(0,[z6,z0,z3,z1550,z4,z8]),(0,[z6,z0,z1,z34,z59,z4]),(0,[z6,z0,z1,z3,z43,z974]),(0,[z6,z544,z1,z25,z92,z4]),(0,[z6,z965,z1,z25,z3,z4])],[(0,[z6,z0,z14,z3,z287,z8]),(0,[z0,z2,z3,z4,z8,z372]),(0,[z176,z46,z1,z3,z4,z8]),(0,[z6,z0,z1,z3,z244,z512]),(0,[z6,z19,z3,z232,z4,z8]),(0,[z6,z1,z969,z152,z4,z8]),(0,[z273,z0,z1,z12,z3,z8])],[(0,[z6,z0,z59,z3,z236,z4]),(0,[z6,z0,z1,z20,z433,z8])],[(0,[z29,z0,z1,z20,z8,z117]),(0,[z0,z1,z2,z3,z839,z8]),(0,[z6,z18,z18,z1,z20,z8]),(0,[z6,z0,z1551,z3,z4,z8]),(0,[z6,z0,z1552,z3,z4,z8])],[(0,[z6,z0,z284,z256,z3,z4]),(0,[z6,z0,z1553,z3,z4,z8]),(0,[z6,z1,z3,z1395,z4,z39])],[(0,[z6,z0,z1,z460,z3,z4]),(0,[z6,z0,z1,z3,z4,z1554])],[(0,[z6,z0,z1,z1041,z247,z4]),(0,[z6,z0,z1,z12,z554,z8]),(0,[z6,z14,z1,z20,z89,z8]),(0,[z6,z19,z3,z4,z8,z39]),(0,[z0,z73,z1,z12,z3,z8]),(0,[z0,z1,z62,z3,z158,z4])],[(0,[z29,z0,z1,z3,z43,z44]),(0,[z6,z0,z1,z1555,z3,z4]),(0,[z227,z0,z511,z3,z4,z8]),(0,[z6,z53,z3,z459,z4,z8])],[(0,[z6,z0,z1,z12,z3,z865])],[(0,[z0,z1,z919,z2,z4,z8]),(0,[z0,z1,z20,z2,z8,z54]),(0,[z6,z0,z1,z62,z3,z40]),(0,[z273,z0,z133,z3,z4,z8])],[(0,[z55,z435,z1,z25,z3,z4]),(0,[z6,z0,z1556,z3,z4,z8]),(0,[z6,z0,z95,z3,z4,z546]),(0,[z0,z1,z3,z4,z1557,z302]),(0,[z29,z0,z1,z1558,z4,z8]),(0,[z0,z57,z2,z3,z4,z8]),(0,[z419,z18,z1,z3,z4,z8]),(0,[z1559,z0,z1,z3,z4,z8]),(0,[z6,z231,z1,z383,z3,z8]),(0,[z419,z0,z53,z3,z4,z8]),(0,[z6,z0,z1560,z3,z4,z8]),(0,[z6,z72,z97,z1,z20,z8])],[(0,[z29,z0,z1,z1172,z4,z8]),(0,[z0,z1,z2,z3,z43,z44]),(0,[z6,z18,z1482,z3,z4,z8]),(0,[z6,z497,z1,z452,z3,z4])],[(0,[z0,z14,z25,z2,z3,z4]),(0,[z6,z18,z1,z77,z4,z8]),(0,[z6,z18,z1,z92,z4,z344]),(0,[z6,z33,z1,z3,z35,z8]),(0,[z0,z1,z62,z3,z4,z211])],[(0,[z6,z1,z62,z215,z3,z4]),(0,[z6,z0,z216,z20,z3,z8]),(0,[z0,z1,z84,z2,z3,z4]),(0,[z176,z0,z1,z247,z177,z8]),(0,[z6,z89,z3,z267,z4,z8]),(0,[z6,z1,z3,z4,z8,z1561]),(0,[z6,z0,z1,z34,z4,z8]),(0,[z6,z18,z0,z1,z159,z8]),(0,[z6,z429,z0,z14,z20,z8]),(0,[z6,z0,z1,z266,z4,z8])],[(0,[z29,z18,z53,z3,z4,z8]),(0,[z233,z0,z421,z3,z4,z79]),(0,[z6,z0,z50,z1,z20,z25])],[(0,[z0,z2,z3,z688,z4,z8]),(0,[z6,z18,z1,z20,z107,z8]),(0,[z6,z0,z170,z154,z49,z8]),(0,[z6,z0,z1,z12,z92,z344])],[(0,[z6,z18,z1,z154,z4,z8]),(0,[z6,z0,z1,z20,z798,z8]),(0,[z0,z1,z25,z3,z4,z106]),(1,[z6,z0,z14,z20,z8]),(0,[z163,z0,z1,z190,z3,z8]),(0,[z6,z0,z53,z154,z4,z8]),(0,[z6,z0,z1,z1562,z3,z8])]],
   [[(0,[z6,z0,z1,z1563,z3,z4]),(0,[z6,z0,z1,z3,z4,z301]),(0,[z0,z1564,z1,z3,z4,z8]),(0,[z233,z0,z1,z3,z4,z79]),(0,[z6,z850,z1,z3,z4,z8])],[(0,[z100,z18,z255,z3,z4,z8]),(0,[z0,z1,z3,z1565,z4,z8]),(0,[z78,z6,z0,z1,z20,z8])],[(0,[z29,z0,z1,z115,z3,z8]),(0,[z29,z0,z3,z4,z8,z104]),(0,[z29,z0,z1,z752,z4,z8]),(0,[z26,z0,z1,z3,z4,z60]),(0,[z268,z18,z1,z3,z4,z8]),(0,[z268,z0,z53,z3,z4,z8]),(0,[z270,z0,z170,z3,z49,z8]),(0,[z6,z1566,z1,z3,z4,z8]),(1,[z273,z0,z1,z20,z8]),(0,[z0,z1,z3,z4,z285,z90]),(0,[z0,z1,z3,z1567,z4,z8]),(0,[z6,z0,z1545,z62,z3,z4])],[(0,[z0,z1,z3,z4,z271,z8]),(0,[z29,z0,z165,z3,z107,z8]),(0,[z29,z0,z1,z62,z12,z3]),(0,[z6,z0,z1,z20,z949,z8]),(0,[z6,z0,z1,z247,z4,z847]),(0,[z6,z747,z1,z3,z4,z8])],[(0,[z549,z0,z1,z2,z4,z8]),(0,[z29,z18,z1,z130,z4,z8]),(0,[z29,z0,z1,z20,z86,z8]),(0,[z6,z0,z1,z20,z25,z2]),(0,[z6,z0,z1,z20,z25,z79]),(0,[z1324,z6,z0,z1,z3,z4]),(0,[z6,z0,z166,z53,z4,z8])],[(0,[z29,z497,z1,z3,z4,z462]),(0,[z6,z0,z303,z20,z4,z8]),(0,[z0,z14,z20,z2,z3,z8]),(0,[z176,z0,z1,z102,z3,z177]),(0,[z6,z18,z1,z554,z4,z8]),(0,[z6,z1,z25,z3,z4,z307]),(0,[z1568,z0,z1,z3,z4,z8]),(0,[z0,z1135,z1,z3,z4,z8]),(0,[z6,z1,z3,z1569,z4,z8])],[(0,[z29,z0,z3,z4,z8,z1534]),(0,[z1,z3,z4,z408,z271,z8])],[(0,[z233,z0,z1,z3,z827,z4]),(0,[z1,z89,z3,z4,z8,z259]),(0,[z6,z1,z3,z4,z8,z1570]),(0,[z0,z14,z3,z4,z106,z8]),(0,[z6,z0,z1,z1544,z3,z4]),(0,[z6,z0,z1,z20,z25,z54]),(0,[z6,z0,z134,z25,z4,z52])],[(0,[z18,z1,z564,z103,z4,z8]),(0,[z357,z0,z14,z3,z4,z8]),(0,[z6,z0,z50,z3,z4,z369]),(0,[z6,z0,z1,z154,z40,z8])],[(0,[z6,z0,z1571,z3,z4,z8]),(0,[z6,z1572,z1,z3,z4,z8]),(0,[z6,z18,z1,z25,z89,z4]),(0,[z6,z18,z14,z20,z4,z8]),(0,[z6,z18,z0,z1,z20,z25]),(0,[z6,z0,z1,z1573,z3,z8])],[(0,[z6,z1,z20,z62,z89,z3])],[(0,[z6,z417,z16,z3,z4,z8])],[(0,[z402,z1,z3,z768,z4,z8]),(0,[z6,z89,z3,z4,z8,z109])],[(0,[z0,z1,z3,z4,z489,z8]),(0,[z6,z231,z1,z3,z392,z8]),(0,[z6,z0,z14,z91,z92,z4]),(0,[z357,z0,z1,z12,z3,z8]),(0,[z6,z0,z1,z62,z25,z4])],[(0,[z6,z0,z1,z1574,z4,z8]),(0,[z29,z0,z424,z3,z4,z8]),(0,[z6,z0,z1575,z3,z4,z8]),(0,[z6,z781,z1,z12,z3,z8])],[(0,[z6,z18,z1,z577,z4,z8]),(0,[z6,z0,z14,z92,z4,z8]),(0,[z0,z53,z3,z4,z8,z259]),(0,[z6,z0,z3,z1576,z4,z8]),(0,[z6,z1577,z1,z25,z3,z4]),(0,[z362,z0,z42,z3,z4,z8]),(0,[z98,z1,z3,z4,z8,z188])],[(0,[z6,z0,z1,z1578,z3,z4]),(0,[z526,z29,z0,z1,z20,z8]),(0,[z6,z0,z216,z3,z287,z8]),(0,[z6,z18,z3,z4,z8,z509]),(0,[z0,z38,z3,z564,z4,z8]),(0,[z6,z139,z0,z511,z20,z8]),(0,[z6,z0,z1,z20,z207,z8]),(0,[z98,z1,z89,z3,z4,z8]),(0,[z6,z0,z1,z3,z4,z1579])],[(0,[z6,z349,z14,z3,z4,z8]),(0,[z698,z0,z1,z20,z3,z8])],[(0,[z1257,z6,z0,z221,z4,z8]),(0,[z6,z0,z1,z12,z3,z1045])],[(0,[z0,z327,z654,z3,z4,z8]),(0,[z6,z0,z1,z1580,z3,z8]),(0,[z6,z0,z14,z20,z43,z8]),(0,[z6,z0,z1,z20,z452,z25]),(0,[z6,z0,z1,z92,z8,z836])],[(0,[z6,z1,z12,z215,z3,z8]),(0,[z0,z1,z2,z3,z156,z8])],[(0,[z6,z0,z68,z53,z3,z8]),(0,[z6,z30,z3,z4,z8,z1581]),(0,[z6,z23,z1,z3,z4,z8]),(0,[z6,z0,z1,z217,z3,z4]),(0,[z6,z0,z14,z3,z1208,z4]),(0,[z6,z0,z1,z3,z4,z5]),(0,[z6,z1582,z1,z3,z4,z8]),(0,[z6,z0,z1,z25,z3,z839]),(0,[z270,z0,z1,z20,z3,z8]),(0,[z6,z0,z878,z3,z4,z8])],[(0,[z1,z2,z3,z4,z8,z306]),(0,[z6,z18,z1,z20,z177,z8]),(0,[z6,z0,z1,z1583,z4,z8]),(0,[z163,z0,z14,z3,z4,z8]),(0,[z6,z349,z1,z12,z3,z8])],[(0,[z100,z0,z709,z3,z4,z8]),(0,[z29,z0,z14,z1,z25,z4]),(0,[z6,z278,z1,z20,z3,z8]),(0,[z0,z1,z1132,z3,z4,z8])],[(0,[z29,z0,z1,z20,z232,z8]),(0,[z6,z0,z1,z20,z8,z1374]),(0,[z6,z1,z164,z89,z3,z4]),(0,[z6,z0,z14,z543,z3,z4]),(0,[z442,z0,z1,z154,z4,z8]),(0,[z155,z0,z1,z25,z3,z4]),(0,[z6,z1119,z1,z64,z4,z8])],[(0,[z6,z18,z1,z91,z92,z4]),(0,[z6,z201,z89,z3,z4,z8]),(0,[z6,z0,z14,z20,z152,z8]),(0,[z6,z0,z1,z115,z25,z3]),(0,[z6,z0,z97,z53,z40,z8])],[(0,[z6,z0,z1584,z3,z4,z8]),(0,[z137,z1,z89,z3,z4,z8]),(0,[z6,z497,z1,z3,z4,z806]),(0,[z419,z0,z3,z4,z8,z529]),(0,[z6,z0,z14,z20,z25,z3]),(0,[z6,z0,z3,z210,z4,z117])],[(0,[z6,z1,z1585,z3,z4,z8]),(0,[z29,z0,z1,z460,z3,z4]),(0,[z6,z0,z1,z3,z1586,z8]),(0,[z6,z0,z101,z25,z3,z4]),(0,[z26,z0,z14,z3,z4,z302]),(0,[z6,z18,z1,z92,z4,z8]),(0,[z163,z0,z1,z12,z3,z8]),(0,[z6,z0,z1,z1587,z3,z4])],[(0,[z6,z143,z1,z20,z8,z54]),(0,[z6,z0,z12,z3,z8,z104]),(0,[z6,z1577,z1,z3,z4,z8])],[(0,[z0,z303,z2,z3,z4,z8]),(0,[z131,z6,z0,z303,z20,z8]),(0,[z6,z0,z14,z20,z25,z8]),(0,[z6,z349,z53,z3,z4,z8]),(0,[z1588,z0,z1,z3,z4,z8]),(0,[z6,z0,z1,z195,z20,z25])],[(0,[z6,z1,z92,z1053,z4,z8])],[(0,[z29,z0,z255,z1,z20,z8]),(0,[z6,z132,z1,z3,z356,z8]),(0,[z176,z0,z1,z1183,z3,z8]),(0,[z6,z0,z284,z3,z4,z8])]],
   [[(0,[z6,z18,z1,z221,z4,z8]),(0,[z26,z0,z1,z12,z3,z302]),(0,[z6,z0,z1,z3,z339,z207])],[(0,[z29,z6,z18,z1,z20,z8]),(0,[z6,z1589,z1,z3,z4,z8]),(0,[z18,z73,z1,z3,z4,z8]),(0,[z6,z0,z57,z3,z4,z8])],[(0,[z29,z33,z1,z3,z35,z8]),(0,[z6,z203,z10,z3,z4,z8]),(0,[z6,z0,z484,z1,z25,z4]),(0,[z6,z544,z3,z243,z4,z8])],[(0,[z6,z66,z0,z1,z20,z25]),(0,[z480,z255,z1,z3,z4,z8]),(0,[z29,z0,z1,z266,z4,z8]),(0,[z1338,z18,z1,z3,z4,z8]),(0,[z6,z231,z1,z1506,z3,z8])],[(0,[z6,z0,z1,z62,z3,z287]),(0,[z0,z50,z2,z3,z4,z117]),(0,[z6,z1,z3,z174,z37,z4]),(0,[z6,z0,z12,z53,z3,z8]),(0,[z6,z0,z1,z3,z1590,z8]),(0,[z6,z984,z966,z3,z4,z8]),(0,[z6,z143,z1,z3,z4,z285]),(0,[z0,z1,z1533,z266,z4,z8])],[(0,[z237,z0,z1,z3,z4,z949]),(0,[z155,z0,z1,z3,z4,z8]),(0,[z29,z0,z1,z286,z3,z8]),(0,[z6,z0,z1,z3,z1591,z8]),(0,[z6,z18,z53,z89,z4,z8]),(0,[z886,z6,z18,z1,z20,z8]),(0,[z454,z18,z1,z3,z4,z8]),(0,[z454,z0,z53,z3,z4,z8]),(0,[z6,z14,z3,z4,z127,z8]),(0,[z1,z3,z158,z187,z4,z8])],[(0,[z1,z2,z3,z4,z408,z8]),(0,[z233,z6,z0,z14,z20,z8]),(0,[z6,z18,z1,z20,z25,z3]),(0,[z6,z0,z424,z20,z4,z8])],[(0,[z6,z0,z1,z1592,z4,z8]),(0,[z29,z1,z3,z4,z8,z1094]),(0,[z6,z18,z1,z401,z3,z8]),(0,[z6,z497,z1,z3,z4,z395]),(0,[z6,z0,z14,z94,z4,z8]),(0,[z357,z0,z97,z1,z20,z8]),(0,[z0,z1,z20,z3,z489,z8]),(0,[z1259,z6,z0,z1,z20,z8])],[(0,[z890,z0,z666,z3,z4,z8])],[(0,[z29,z0,z1,z20,z53,z8]),(0,[z6,z114,z1,z3,z4,z8]),(0,[z6,z0,z3,z236,z4,z8]),(0,[z526,z6,z18,z1,z20,z8])],[(0,[z6,z18,z1,z1260,z4,z8]),(0,[z6,z0,z1,z1593,z3,z8]),(0,[z6,z0,z1,z3,z1594,z8]),(0,[z0,z1,z25,z2,z3,z4]),(0,[z6,z0,z1595,z3,z4,z8]),(0,[z0,z25,z53,z2,z3,z4]),(0,[z6,z525,z14,z3,z4,z8]),(0,[z6,z0,z1,z20,z25,z94]),(0,[z6,z0,z25,z53,z4,z52]),(0,[z6,z0,z1,z20,z694,z8])],[(0,[z29,z0,z1,z20,z8,z44]),(0,[z0,z1,z2,z3,z4,z301]),(0,[z0,z14,z172,z94,z4,z8]),(0,[z6,z0,z1,z145,z12,z8])],[(0,[z100,z0,z3,z1596,z4,z8]),(0,[z6,z0,z1,z1391,z4,z8]),(0,[z6,z0,z1,z3,z685,z4]),(0,[z1,z3,z4,z8,z306,z259])],[(0,[z6,z0,z1,z3,z4,z1597]),(0,[z29,z251,z0,z1,z20,z8]),(0,[z6,z0,z14,z190,z3,z8]),(0,[z6,z0,z1,z20,z84,z3])],[(0,[z176,z0,z421,z3,z4,z8]),(0,[z6,z0,z1,z85,z3,z1598]),(0,[z0,z1,z3,z210,z4,z271]),(0,[z6,z23,z1,z62,z3,z4])],[(0,[z6,z18,z1,z62,z89,z4]),(0,[z6,z0,z1599,z3,z4,z8]),(0,[z6,z1,z12,z1318,z3,z8]),(0,[z0,z1,z953,z12,z3,z8]),(0,[z6,z525,z1,z12,z3,z8])],[(0,[z61,z0,z1,z3,z4,z8]),(0,[z444,z654,z89,z3,z4,z8]),(0,[z6,z0,z1,z68,z17,z3]),(0,[z26,z0,z1,z3,z4,z1600]),(0,[z6,z653,z1,z3,z4,z8])],[(0,[z6,z0,z1,z1601,z3,z4]),(0,[z6,z0,z1602,z3,z4,z8]),(0,[z6,z0,z1603,z3,z4,z8]),(0,[z205,z1,z3,z4,z8,z259])],[(0,[z29,z0,z1,z375,z3,z4]),(0,[z6,z1,z3,z1604,z4,z8]),(0,[z6,z0,z1237,z1,z3,z4])],[(0,[z6,z0,z1,z1605,z3,z4]),(0,[z75,z6,z18,z1,z20,z8]),(0,[z534,z0,z14,z3,z4,z8]),(0,[z6,z544,z53,z3,z4,z8]),(0,[z0,z1,z20,z130,z292,z8])],[(0,[z6,z0,z1,z1606,z3,z4]),(0,[z6,z0,z1,z3,z4,z1607]),(0,[z0,z1,z20,z2,z3,z8]),(0,[z6,z0,z62,z38,z3,z4]),(0,[z6,z0,z1,z3,z1608,z4]),(0,[z6,z205,z1,z25,z3,z4])],[(0,[z6,z14,z3,z4,z8,z188]),(1,[z6,z0,z20,z25,z53]),(0,[z6,z1,z62,z3,z4,z408])],[(0,[z0,z1,z3,z4,z106,z8]),(0,[z29,z0,z14,z92,z4,z8]),(0,[z6,z1,z1609,z3,z4,z8]),(0,[z6,z525,z53,z3,z4,z8]),(0,[z6,z1,z1193,z12,z3,z8])],[],[(0,[z6,z111,z1,z3,z4,z8]),(0,[z6,z0,z1,z3,z4,z1610]),(0,[z29,z0,z1,z20,z35,z8]),(0,[z29,z6,z0,z1,z20,z25]),(0,[z6,z18,z1,z291,z4,z8]),(0,[z6,z33,z1,z3,z96,z8]),(0,[z6,z0,z284,z62,z3,z4]),(0,[z343,z6,z0,z3,z4,z117]),(0,[z6,z0,z1,z154,z4,z507]),(0,[z534,z0,z1,z12,z3,z8])],[(0,[z6,z1,z3,z4,z1611,z8]),(0,[z6,z18,z574,z3,z4,z8]),(0,[z6,z18,z1,z190,z3,z8]),(0,[z6,z1,z375,z3,z4,z386])],[(0,[z6,z0,z1,z3,z4,z1612]),(0,[z29,z0,z1,z20,z725,z8]),(0,[z6,z1030,z1,z3,z4,z8]),(0,[z1613,z0,z1,z3,z4,z8]),(0,[z6,z0,z1,z3,z1614,z8]),(0,[z6,z0,z19,z12,z3,z8]),(0,[z6,z440,z1,z20,z3,z39]),(0,[z942,z6,z0,z14,z20,z8]),(0,[z6,z0,z170,z3,z210,z49]),(0,[z6,z0,z1,z20,z4,z285]),(0,[z6,z0,z57,z62,z3,z4])],[(0,[z6,z0,z1,z3,z1615,z8]),(0,[z270,z1,z3,z4,z408,z8]),(0,[z1616,z0,z1,z3,z4,z8]),(0,[z6,z0,z1552,z266,z4,z8])],[(0,[z6,z557,z53,z3,z4,z8]),(0,[z29,z0,z1,z217,z3,z4]),(0,[z29,z23,z1,z3,z4,z8]),(0,[z6,z0,z1,z1033,z3,z4]),(0,[z6,z417,z1,z20,z3,z8]),(0,[z6,z0,z1,z3,z4,z1617]),(0,[z6,z72,z0,z1,z20,z8]),(0,[z886,z6,z0,z1,z20,z25])],[(0,[z29,z6,z0,z1,z20,z62]),(0,[z1,z89,z3,z4,z317,z8]),(0,[z6,z1618,z1,z3,z4,z8]),(0,[z6,z0,z1,z91,z12,z3]),(0,[z1619,z0,z1,z3,z4,z8]),(0,[z6,z0,z57,z3,z43,z44])],[(0,[z6,z1,z3,z174,z4,z39]),(0,[z6,z0,z593,z1,z20,z25]),(0,[z155,z0,z1,z62,z3,z4]),(0,[z0,z1,z3,z43,z827,z44])],[(0,[z55,z1620,z1,z3,z4,z8]),(0,[z6,z1621,z1,z3,z4,z8])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z55,z1130,z3,z4,z8]),(0,[z6,z0,z1,z20,z1485]),(0,[z6,z440,z14,z20,z39]),(0,[z6,z1,z20,z25,z1272])],[(0,[z444,z185,z3,z4,z8]),(0,[z29,z1,z20,z428,z8]),(0,[z552,z45,z3,z4,z8]),(0,[z6,z14,z20,z428,z8])],[(0,[z6,z30,z10,z20,z25]),(0,[z677,z0,z1,z20,z8])],[],[(0,[z6,z0,z303,z20,z8]),(0,[z6,z0,z1,z20,z696]),(0,[z6,z0,z14,z20,z17]),(0,[z6,z18,z1,z20,z304]),(0,[z6,z18,z14,z401,z8]),(0,[z6,z0,z1,z1622,z3])],[(0,[z55,z1,z224,z4,z8]),(0,[z55,z934,z3,z4,z8]),(0,[z29,z18,z1,z20,z25]),(0,[z526,z488,z3,z4,z8]),(0,[z6,z53,z3,z4,z806]),(0,[z0,z14,z1135,z20,z8]),(0,[z155,z0,z14,z20,z8]),(0,[z245,z6,z0,z198,z25])],[(0,[z0,z327,z20,z3,z8]),(0,[z29,z417,z1,z68,z8]),(0,[z943,z18,z1,z20,z8]),(0,[z6,z0,z134,z20,z25])],[],[(0,[z1257,z29,z0,z20,z8]),(0,[z660,z0,z1,z20,z8]),(0,[z6,z1,z25,z3,z392]),(0,[z698,z0,z1,z20,z25])],[(0,[z0,z1623,z3,z4,z8]),(0,[z29,z0,z20,z8,z104]),(0,[z6,z0,z511,z20,z25]),(0,[z270,z0,z3,z108,z8]),(0,[z6,z0,z1,z20,z1624]),(0,[z6,z0,z20,z25,z83])],[(0,[z29,z0,z1,z68,z62]),(0,[z29,z0,z1,z20,z102]),(0,[z6,z132,z14,z25,z4]),(0,[z1161,z30,z3,z4,z8]),(0,[z6,z1625,z3,z4,z8]),(0,[z6,z0,z1,z1626,z8]),(0,[z6,z298,z1,z20,z462]),(0,[z6,z0,z3,z4,z1627]),(0,[z6,z143,z1,z20,z375]),(0,[z6,z1,z187,z8,z836])],[(0,[z29,z1,z20,z8,z386]),(0,[z886,z6,z0,z14,z974]),(0,[z6,z205,z14,z20,z8]),(0,[z6,z14,z20,z8,z386]),(0,[z6,z0,z154,z108,z8])],[(0,[z444,z18,z654,z20,z8]),(0,[z1387,z0,z1,z20,z8]),(0,[z6,z33,z1,z399,z8]),(0,[z6,z0,z20,z305,z260]),(0,[z137,z23,z1,z20,z8])],[(0,[z444,z1253,z3,z4,z8]),(0,[z6,z1282,z1,z20,z8]),(0,[z413,z45,z3,z4,z8])],[(0,[z29,z0,z1,z20,z863]),(0,[z0,z1,z1628,z4,z8]),(0,[z6,z18,z20,z844,z8]),(0,[z6,z0,z1,z20,z868])],[(0,[z6,z14,z20,z812,z8]),(0,[z828,z0,z1,z20,z8]),(0,[z534,z0,z1,z20,z25])]],
   [[(0,[z6,z0,z284,z20,z25])],[(0,[z227,z0,z14,z25,z4]),(0,[z270,z0,z14,z20,z8]),(0,[z273,z0,z1,z20,z25])],[(0,[z29,z0,z20,z53,z8]),(0,[z1,z3,z428,z161,z8]),(0,[z61,z30,z62,z3,z4]),(0,[z6,z18,z1,z20,z285]),(0,[z859,z0,z1,z20,z8]),(0,[z6,z0,z62,z3,z108]),(0,[z155,z0,z1,z4,z611])],[(0,[z29,z0,z20,z902,z8]),(0,[z29,z1,z20,z8,z306]),(0,[z185,z384,z3,z4,z8]),(0,[z6,z0,z1,z795,z25]),(0,[z0,z14,z20,z317,z8]),(0,[z6,z14,z20,z8,z306]),(0,[z6,z0,z20,z225,z8]),(0,[z6,z0,z1629,z3,z4])],[(0,[z6,z89,z3,z4,z504]),(0,[z6,z349,z14,z20,z8]),(0,[z6,z0,z896,z20,z8])],[(0,[z0,z1,z20,z614,z8]),(0,[z6,z1,z67,z392,z8])],[(0,[z29,z0,z101,z20,z8]),(0,[z450,z0,z14,z358,z8]),(0,[z6,z0,z170,z1143,z152]),(0,[z739,z0,z1,z20,z8]),(0,[z6,z0,z1,z401,z611])],[(0,[z70,z0,z1,z20,z25]),(0,[z6,z1,z3,z4,z1630]),(0,[z6,z0,z1478,z20,z8]),(0,[z6,z0,z14,z20,z730]),(0,[z0,z73,z225,z4,z8])],[(0,[z0,z1631,z3,z4,z8]),(0,[z6,z18,z421,z20,z8]),(0,[z0,z1,z20,z25,z106]),(0,[z6,z205,z1,z4,z611])],[(0,[z444,z480,z12,z3,z8]),(0,[z29,z18,z1,z25,z4]),(0,[z0,z1,z1632,z3,z8]),(0,[z454,z1,z3,z441,z8]),(0,[z0,z14,z20,z687,z8]),(0,[z6,z0,z1,z3,z1633])],[(0,[z0,z1,z62,z3,z161]),(0,[z1496,z30,z3,z4,z8]),(0,[z6,z1,z20,z25,z89])],[(0,[z6,z14,z1391,z4,z8]),(0,[z227,z0,z511,z20,z8]),(0,[z6,z0,z583,z20,z8])],[(0,[z1146,z0,z14,z20,z8])],[(0,[z444,z1452,z3,z4,z8]),(0,[z29,z0,z1,z25,z339]),(0,[z29,z0,z1,z20,z174]),(0,[z151,z0,z1,z20,z8]),(0,[z0,z20,z25,z53,z2])],[(0,[z0,z1,z3,z161,z8]),(0,[z6,z984,z430,z20,z8]),(0,[z6,z18,z122,z20,z8]),(0,[z0,z1,z20,z1095,z8]),(0,[z6,z0,z14,z115,z189]),(0,[z6,z0,z14,z115,z164]),(0,[z0,z1,z20,z25,z432])],[(0,[z26,z0,z14,z20,z302]),(0,[z6,z0,z170,z803,z8]),(0,[z18,z1,z962,z4,z8]),(0,[z6,z378,z14,z20,z8]),(0,[z6,z14,z20,z87,z8])]],
   [[(0,[z1,z3,z1634,z4,z8]),(0,[z6,z18,z159,z38,z8]),(0,[z6,z0,z20,z361,z8]),(0,[z6,z0,z14,z401,z62]),(0,[z6,z0,z133,z20,z8]),(0,[z6,z0,z1635,z3,z4])],[(0,[z29,z0,z14,z189,z4])],[(0,[z6,z18,z20,z8,z104])],[(0,[z444,z0,z654,z20,z25]),(0,[z1518,z6,z1,z20,z8]),(0,[z29,z1,z20,z408,z8]),(0,[z6,z18,z1,z20,z102]),(0,[z6,z0,z1,z20,z1555]),(0,[z0,z14,z20,z8,z90]),(0,[z6,z14,z20,z408,z8]),(0,[z6,z114,z1,z20,z25]),(0,[z6,z0,z1636,z213,z3])],[(0,[z6,z133,z20,z89,z8]),(0,[z6,z0,z1,z3,z1637])],[(0,[z163,z0,z14,z189,z4]),(0,[z0,z14,z20,z172,z8]),(0,[z6,z170,z969,z152,z8]),(0,[z6,z0,z20,z844,z25])],[(0,[z0,z1,z20,z8,z1212]),(0,[z6,z132,z1,z20,z304]),(0,[z6,z18,z14,z115,z8]),(0,[z18,z1,z20,z8,z211])],[(0,[z29,z544,z1,z20,z8]),(0,[z0,z1,z221,z214,z8]),(0,[z6,z251,z20,z51,z8]),(0,[z6,z0,z83,z4,z611]),(0,[z362,z0,z1,z213,z3])],[(0,[z29,z0,z1,z68,z8]),(0,[z6,z1004,z1,z20,z25]),(0,[z137,z0,z424,z20,z8])],[(0,[z6,z1,z308,z631,z4]),(0,[z942,z0,z715,z20,z8]),(0,[z6,z0,z3,z4,z1638])],[(0,[z6,z1023,z0,z20,z25]),(0,[z6,z143,z1,z20,z62])],[],[(0,[z6,z1,z20,z1639,z8])],[(0,[z29,z205,z1,z25,z4]),(0,[z6,z46,z1,z20,z25]),(0,[z0,z1,z12,z3,z60]),(0,[z6,z18,z20,z25,z53]),(0,[z6,z0,z1,z20,z289]),(0,[z6,z0,z20,z25,z109])],[(0,[z233,z0,z1,z20,z949]),(0,[z6,z143,z1,z8,z836])],[(0,[z29,z0,z1,z85,z145]),(0,[z6,z852,z1,z20,z8]),(0,[z6,z0,z421,z20,z25]),(0,[z6,z18,z20,z62,z53])]],
   [[(0,[z6,z0,z20,z1640,z8]),(0,[z6,z0,z53,z4,z611]),(0,[z6,z0,z1,z20,z153])],[(0,[z6,z18,z146,z20,z8]),(0,[z18,z1,z20,z172,z8]),(0,[z0,z3,z108,z271,z8])],[(0,[z1031,z30,z3,z4,z8]),(0,[z6,z18,z3,z108,z8]),(0,[z268,z0,z14,z20,z8]),(0,[z924,z0,z14,z20,z8])],[(0,[z18,z1,z20,z8,z773]),(0,[z6,z23,z1,z20,z8]),(0,[z6,z72,z225,z4,z8]),(0,[z6,z0,z1641,z3,z4])],[(0,[z6,z111,z1,z20,z25]),(0,[z1,z2,z1391,z4,z8]),(0,[z6,z257,z1,z20,z8])],[(0,[z33,z1,z34,z2,z8]),(0,[z6,z0,z213,z53,z3]),(0,[z6,z0,z122,z20,z25]),(0,[z0,z1,z25,z156,z259])],[(0,[z549,z1,z436,z4,z8]),(0,[z6,z116,z14,z20,z8])],[(0,[z18,z327,z3,z4,z8])],[(0,[z26,z0,z14,z77,z4])],[(0,[z29,z440,z1,z308,z4]),(0,[z6,z0,z1642,z3,z8]),(0,[z273,z0,z1,z20,z375])],[(0,[z1080,z757,z1,z20,z8]),(0,[z6,z18,z16,z20,z8]),(0,[z176,z0,z340,z221,z8]),(0,[z6,z18,z14,z20,z8]),(0,[z6,z33,z1,z34,z25]),(0,[z6,z0,z134,z25,z156]),(0,[z6,z0,z1,z1643,z3])],[(0,[z6,z0,z20,z719,z8]),(0,[z357,z0,z53,z839,z8]),(0,[z6,z0,z1644,z3,z4])],[(0,[z55,z461,z3,z4,z8]),(0,[z29,z0,z20,z69,z8])],[(0,[z821,z0,z1,z20,z8]),(0,[z6,z0,z12,z225,z8]),(0,[z6,z0,z14,z115,z25]),(0,[z0,z73,z1,z20,z25])],[(0,[z29,z0,z14,z25,z12]),(0,[z6,z591,z1,z20,z8])],[(0,[z1,z20,z25,z89,z2]),(0,[z6,z1337,z1,z20,z8]),(0,[z6,z497,z1,z20,z395]),(0,[z6,z0,z206,z20,z207]),(0,[z6,z33,z1,z34,z62]),(0,[z6,z1,z20,z812,z25])]],
   [[(0,[z1,z1645,z3,z4,z8]),(0,[z444,z1536,z3,z4,z8]),(0,[z444,z0,z3,z584,z8])],[(0,[z0,z1,z3,z4,z1646]),(0,[z6,z18,z50,z20,z117]),(0,[z245,z6,z18,z198,z8])],[(0,[z419,z18,z1,z20,z8]),(0,[z6,z0,z14,z115,z62]),(0,[z6,z0,z291,z447,z4])],[(0,[z357,z0,z1,z20,z8]),(0,[z29,z18,z25,z53,z4]),(0,[z6,z278,z1,z20,z25]),(0,[z6,z33,z1,z803,z8])],[(0,[z0,z1,z20,z25,z259])],[(0,[z6,z0,z206,z20,z8]),(0,[z6,z0,z1,z150,z611])],[(0,[z6,z0,z20,z771,z8])],[(0,[z6,z18,z1,z4,z611]),(0,[z964,z0,z1,z20,z8]),(0,[z886,z6,z0,z1,z266]),(0,[z6,z0,z1,z3,z1647])],[(0,[z6,z0,z556,z20,z8]),(0,[z0,z1,z3,z1648,z8]),(0,[z29,z209,z1,z20,z8]),(0,[z0,z14,z1423,z4,z8]),(0,[z6,z0,z266,z53,z43]),(0,[z6,z0,z1,z20,z1649])],[],[(0,[z55,z549,z1,z25,z4])],[(0,[z6,z1,z3,z8,z1650])],[(0,[z274,z6,z0,z20,z8]),(0,[z480,z384,z3,z4,z8]),(0,[z268,z18,z1,z159,z8]),(0,[z6,z0,z1,z20,z611])],[(0,[z29,z18,z1,z20,z62]),(0,[z417,z1,z614,z4,z8]),(0,[z0,z14,z569,z160,z8]),(0,[z731,z30,z3,z4,z8]),(0,[z6,z1,z1651,z3,z8]),(0,[z6,z0,z1,z266,z213])],[(0,[z6,z0,z1553,z20,z8]),(0,[z0,z1,z1652,z3,z8]),(0,[z98,z525,z1,z3,z43])],[(0,[z0,z1,z20,z2,z301]),(0,[z6,z18,z20,z8,z196]),(0,[z6,z0,z424,z20,z8])]],
   [[(0,[z29,z1,z1002,z4,z8]),(0,[z0,z216,z614,z4,z8]),(0,[z6,z0,z14,z20,z41]),(0,[z6,z0,z95,z20,z21]),(0,[z6,z209,z170,z3,z210])],[(0,[z6,z0,z1,z20,z301]),(0,[z1,z215,z614,z4,z8]),(0,[z6,z0,z16,z20,z25]),(0,[z6,z0,z303,z20,z301]),(0,[z6,z18,z20,z83,z8]),(0,[z6,z0,z14,z20,z25])],[(0,[z0,z1,z1653,z3,z8]),(0,[z6,z33,z1,z34,z59]),(0,[z6,z1,z34,z441,z8])],[(0,[z6,z0,z1,z20,z990]),(0,[z148,z402,z1,z20,z8]),(0,[z6,z18,z1,z20,z91])],[(0,[z30,z1564,z3,z4,z8]),(0,[z6,z1654,z3,z4,z8]),(0,[z1211,z6,z0,z20,z25]),(0,[z155,z205,z1,z25,z4])],[(0,[z1,z2,z3,z4,z806]),(0,[z6,z653,z14,z20,z8])],[(0,[z6,z0,z14,z20,z62]),(0,[z6,z1,z20,z25,z188])],[(0,[z6,z0,z14,z20,z256]),(0,[z6,z464,z14,z20,z8]),(0,[z534,z0,z14,z91,z4])],[(0,[z0,z303,z20,z2,z8]),(0,[z0,z2,z225,z4,z8]),(0,[z6,z33,z19,z34,z8]),(0,[z6,z1,z20,z25,z1129])],[(0,[z55,z488,z3,z4,z8]),(0,[z18,z1,z569,z160,z8]),(0,[z227,z1,z20,z89,z8]),(0,[z419,z0,z1,z20,z25]),(0,[z6,z72,z1,z20,z25]),(0,[z273,z0,z1,z20,z62])],[(0,[z6,z1,z20,z1611,z8]),(0,[z6,z0,z1,z20,z862]),(0,[z910,z18,z1,z20,z8]),(0,[z6,z0,z952,z20,z25])],[(0,[z6,z0,z1,z25,z351]),(0,[z6,z133,z20,z8,z386]),(0,[z534,z0,z1,z8,z836])],[(0,[z29,z0,z225,z4,z8]),(0,[z0,z1,z20,z1655,z8]),(0,[z6,z132,z14,z20,z8]),(0,[z18,z14,z20,z2,z8]),(0,[z6,z18,z1,z1168,z8]),(0,[z6,z140,z1,z34,z8])],[(0,[z1656,z1,z3,z4,z8]),(0,[z0,z14,z20,z8,z211]),(0,[z273,z0,z1,z8,z836]),(0,[z6,z0,z20,z25,z350])],[(0,[z6,z30,z31,z25,z4]),(0,[z6,z0,z53,z839,z5]),(0,[z6,z0,z1657,z3,z4])],[(0,[z29,z1,z20,z8,z307])]],
   [[(0,[z163,z0,z225,z4,z8]),(0,[z6,z1,z20,z25,z230]),(0,[z1658,z0,z1,z213,z3])],[(0,[z6,z18,z157,z195,z8]),(0,[z6,z0,z1,z20,z1579])],[(0,[z55,z435,z14,z20,z8]),(0,[z176,z18,z1,z221,z8]),(0,[z357,z0,z1,z20,z5])],[(0,[z29,z0,z1,z20,z189]),(0,[z29,z0,z1,z20,z164]),(0,[z278,z1,z3,z4,z60]),(0,[z227,z0,z14,z20,z8])],[(0,[z0,z1,z20,z2,z5]),(0,[z23,z1,z20,z2,z8]),(0,[z6,z14,z89,z339,z8]),(0,[z6,z1,z20,z89,z207]),(0,[z6,z0,z190,z225,z8]),(0,[z6,z143,z133,z20,z8])],[(0,[z176,z1,z221,z89,z8])],[(0,[z6,z1023,z18,z20,z8]),(0,[z6,z0,z1,z20,z5]),(0,[z6,z0,z20,z25,z642]),(0,[z6,z1,z20,z25,z37])],[(0,[z29,z0,z1,z1196,z8]),(0,[z162,z1338,z3,z4,z8]),(0,[z6,z0,z593,z20,z260]),(0,[z6,z1,z20,z25,z187])],[(0,[z100,z0,z20,z709,z8]),(0,[z860,z0,z1,z20,z8])],[(0,[z55,z56,z20,z3,z8]),(0,[z29,z0,z1,z213,z3]),(0,[z6,z0,z511,z20,z207]),(0,[z6,z0,z14,z20,z59]),(0,[z6,z0,z1,z285,z836])],[(0,[z6,z0,z1179,z20,z8]),(0,[z6,z1,z20,z1349,z8]),(0,[z61,z0,z14,z20,z8]),(0,[z6,z1,z20,z25,z261]),(0,[z6,z0,z466,z20,z25])],[(0,[z1055,z444,z3,z4,z8]),(0,[z29,z18,z1,z20,z8]),(0,[z6,z18,z1,z159,z25])],[(0,[z0,z1,z221,z193,z8]),(0,[z1259,z0,z1,z221,z8]),(0,[z362,z18,z1,z20,z8]),(0,[z6,z33,z19,z3,z174]),(0,[z6,z1,z383,z13,z8]),(0,[z887,z6,z1,z20,z25])],[(0,[z6,z0,z1,z20,z1470])],[(0,[z6,z18,z20,z53,z8]),(0,[z6,z14,z20,z969,z8])],[(0,[z29,z1,z20,z459,z8]),(0,[z163,z18,z1,z20,z8]),(0,[z6,z33,z1062,z34,z8]),(0,[z6,z14,z20,z459,z8]),(0,[z6,z1,z20,z25,z87])]],
   [[(0,[z6,z18,z1,z159,z62]),(0,[z1460,z0,z14,z4,z8]),(0,[z6,z0,z20,z25,z104]),(0,[z6,z0,z266,z43,z109])],[(0,[z29,z0,z57,z20,z8]),(0,[z0,z1,z3,z4,z1659]),(0,[z6,z18,z1,z159,z256]),(0,[z6,z1,z34,z759,z8]),(0,[z6,z1,z62,z3,z392]),(0,[z6,z0,z225,z40,z8]),(0,[z910,z0,z1,z20,z25])],[(0,[z132,z1,z614,z4,z8]),(0,[z0,z1,z247,z161,z8]),(0,[z6,z18,z101,z20,z8]),(0,[z6,z1,z20,z25,z386])],[(0,[z6,z0,z1542,z20,z8]),(0,[z0,z327,z12,z3,z8]),(0,[z149,z0,z1,z20,z8]),(0,[z6,z0,z14,z20,z970]),(0,[z618,z0,z1,z20,z8]),(0,[z6,z0,z1,z20,z1233]),(0,[z448,z6,z1,z272,z25]),(0,[z0,z133,z20,z8,z90])],[(0,[z6,z0,z14,z650,z8]),(0,[z29,z440,z1,z20,z39])],[(0,[z0,z1,z20,z541,z79])],[(0,[z6,z1660,z3,z4,z8])],[(0,[z0,z14,z20,z62,z2]),(0,[z70,z0,z1,z20,z207])],[(0,[z29,z18,z1,z401,z8]),(0,[z29,z0,z1,z20,z17]),(0,[z6,z0,z157,z195,z25])],[(0,[z0,z424,z20,z2,z8]),(0,[z176,z0,z1,z221,z25]),(0,[z6,z18,z1,z20,z174]),(0,[z6,z0,z14,z20,z375])],[(0,[z6,z1,z20,z8,z1021]),(0,[z6,z1516,z1,z20,z8]),(0,[z6,z1,z20,z25,z306])],[(0,[z1661,z1,z3,z4,z8]),(0,[z118,z1,z20,z3,z8])],[(0,[z56,z118,z3,z4,z8]),(0,[z29,z0,z1,z437,z8]),(0,[z6,z0,z206,z20,z512])],[(0,[z6,z1,z20,z1466,z8]),(0,[z6,z18,z14,z189,z4]),(0,[z6,z525,z14,z20,z8])],[(0,[z1013,z6,z1,z20,z8]),(0,[z176,z0,z1,z221,z62]),(0,[z6,z0,z166,z377,z8]),(0,[z6,z23,z424,z20,z8])],[(0,[z29,z205,z1,z20,z8]),(0,[z6,z0,z14,z266,z43]),(0,[z6,z0,z14,z835,z8]),(0,[z6,z0,z1345,z62,z4])]],
   [[(0,[z6,z0,z1603,z20,z8]),(0,[z0,z170,z152,z2,z8]),(0,[z6,z0,z733,z20,z8]),(0,[z6,z371,z1,z20,z8])],[(0,[z6,z0,z303,z20,z304]),(0,[z18,z1,z20,z25,z2]),(0,[z6,z0,z122,z8,z836])],[(0,[z6,z0,z1,z20,z976]),(0,[z890,z826,z3,z4,z8]),(0,[z0,z1,z12,z614,z8]),(0,[z0,z14,z20,z564,z8])],[(0,[z943,z0,z1,z20,z8]),(0,[z29,z18,z1,z17,z4]),(0,[z18,z1,z20,z62,z2]),(0,[z886,z6,z18,z1,z974]),(0,[z155,z18,z1,z25,z4]),(0,[z6,z0,z81,z20,z8]),(0,[z362,z0,z1,z20,z25])],[(0,[z18,z1,z2,z356,z8])],[(0,[z6,z0,z14,z25,z156]),(0,[z770,z6,z170,z152,z8])],[(0,[z444,z826,z3,z4,z8]),(0,[z6,z0,z216,z20,z301]),(0,[z269,z30,z3,z4,z8]),(0,[z137,z1,z20,z89,z8]),(0,[z163,z0,z1,z20,z25]),(0,[z533,z203,z3,z4,z8])],[(0,[z6,z0,z1,z20,z123]),(0,[z29,z0,z1,z68,z460]),(0,[z6,z9,z20,z3,z8]),(0,[z6,z1186,z1,z20,z8]),(0,[z0,z1,z1662,z3,z8])],[(0,[z0,z255,z20,z636,z8]),(0,[z29,z349,z1,z20,z8]),(0,[z6,z0,z57,z213,z3])],[(0,[z29,z1,z3,z392,z8]),(0,[z6,z0,z101,z20,z25]),(0,[z26,z0,z1,z20,z77]),(0,[z6,z14,z3,z392,z8])],[(0,[z6,z0,z797,z20,z8]),(0,[z0,z1,z20,z25,z90])],[(0,[z29,z0,z1,z20,z730]),(0,[z6,z18,z1,z85,z145]),(0,[z6,z143,z1,z20,z8])],[(0,[z6,z1,z89,z4,z611])],[(0,[z6,z0,z14,z25,z356]),(0,[z6,z0,z14,z20,z217]),(0,[z6,z0,z1,z20,z1617]),(0,[z6,z0,z20,z8,z1509]),(0,[z270,z0,z170,z3,z210])],[(0,[z0,z1663,z3,z4,z8]),(0,[z6,z18,z574,z20,z8]),(0,[z18,z1,z20,z564,z8]),(0,[z849,z0,z14,z20,z8]),(0,[z6,z0,z25,z53,z839]),(0,[z137,z1,z20,z87,z8])],[(0,[z6,z0,z14,z1230,z8]),(0,[z6,z0,z14,z20,z210])]],
   [[(0,[z6,z132,z20,z53,z8]),(0,[z1211,z6,z18,z20,z8]),(0,[z137,z0,z14,z20,z8])],[(0,[z6,z18,z1,z20,z17]),(0,[z0,z1,z3,z4,z1664]),(0,[z1064,z0,z14,z20,z8])],[(0,[z29,z0,z478,z20,z8]),(0,[z0,z14,z115,z2,z8]),(0,[z176,z1,z221,z428,z8]),(0,[z431,z0,z1,z20,z234]),(0,[z0,z1,z20,z25,z1533])],[(0,[z890,z0,z891,z20,z8]),(0,[z29,z378,z1,z20,z8]),(0,[z0,z101,z3,z161,z8]),(0,[z167,z18,z1,z20,z8]),(0,[z273,z0,z133,z20,z8]),(0,[z6,z0,z1,z1643,z266])],[(0,[z29,z0,z1,z401,z62]),(0,[z6,z0,z1,z20,z1041])],[(0,[z6,z1463,z1,z20,z8]),(0,[z6,z417,z14,z20,z8]),(0,[z6,z31,z1281,z4,z8]),(0,[z6,z53,z3,z392,z8])],[(0,[z0,z1,z2,z4,z611])],[(0,[z227,z0,z20,z53,z8])],[(0,[z6,z18,z20,z69,z8])],[(0,[z6,z850,z1,z20,z25])],[(0,[z6,z111,z303,z20,z8]),(0,[z6,z18,z14,z25,z12]),(0,[z6,z544,z1,z20,z25])],[(0,[z6,z220,z1,z20,z8]),(0,[z6,z1,z3,z4,z1665]),(0,[z6,z0,z3,z1666,z8]),(0,[z6,z72,z1,z20,z41])],[(0,[z55,z549,z1,z20,z8]),(0,[z6,z0,z1,z20,z915])],[(0,[z557,z327,z3,z4,z8]),(0,[z444,z480,z25,z3,z4]),(0,[z492,z0,z743,z20,z8]),(0,[z29,z186,z0,z1,z20]),(0,[z6,z18,z20,z8,z354]),(0,[z6,z0,z14,z8,z836]),(0,[z6,z0,z20,z25,z196]),(0,[z137,z0,z1,z4,z611])],[(0,[z1221,z0,z1,z20,z8]),(0,[z0,z14,z20,z787,z8])],[(0,[z0,z1,z20,z1325,z8]),(0,[z533,z673,z3,z4,z8]),(0,[z143,z1,z20,z8,z90]),(0,[z6,z0,z1,z266,z792])]],
   [[(0,[z118,z14,z3,z4,z8]),(0,[z29,z0,z19,z20,z8]),(0,[z14,z20,z89,z2,z8]),(0,[z6,z33,z1,z34,z8]),(0,[z6,z0,z266,z43,z350])],[(0,[z6,z1,z3,z4,z1667]),(0,[z0,z14,z20,z663,z8]),(0,[z6,z72,z1,z20,z62])],[(0,[z0,z2,z3,z4,z504]),(0,[z6,z14,z20,z8,z307]),(0,[z78,z0,z1,z20,z79])],[(0,[z176,z0,z221,z53,z8]),(0,[z6,z0,z14,z115,z8]),(0,[z0,z14,z20,z271,z8])],[(0,[z6,z18,z1,z20,z730]),(0,[z0,z1,z20,z25,z172])],[(0,[z118,z1,z12,z3,z8])],[(0,[z1297,z6,z33,z34,z8]),(0,[z6,z33,z1,z1169,z34])],[(0,[z29,z1,z68,z89,z8]),(0,[z18,z1,z20,z8,z142]),(0,[z0,z1,z20,z25,z489]),(0,[z137,z0,z20,z83,z8])],[(0,[z146,z118,z3,z4,z8])],[(0,[z6,z1,z159,z1391,z8]),(0,[z357,z1,z20,z89,z8])],[(0,[z444,z480,z3,z4,z8]),(0,[z29,z116,z1,z20,z8]),(0,[z6,z0,z20,z25,z53]),(0,[z6,z0,z14,z20,z84]),(0,[z167,z0,z1,z20,z25])],[(0,[z1422,z0,z1,z20,z8]),(0,[z343,z6,z0,z20,z1173]),(0,[z6,z0,z133,z20,z285])],[(0,[z118,z53,z3,z4,z8]),(0,[z29,z9,z3,z4,z8]),(0,[z6,z1255,z1,z20,z8])],[(0,[z18,z1,z20,z663,z8]),(0,[z6,z0,z20,z8,z1668]),(0,[z98,z0,z14,z20,z8]),(0,[z0,z14,z20,z489,z8])],[(0,[z0,z1669,z3,z4,z8]),(0,[z29,z0,z1,z1304,z8]),(0,[z29,z525,z1,z20,z8]),(0,[z6,z1,z25,z156,z306])],[(0,[z18,z1,z20,z271,z8]),(0,[z6,z0,z3,z108,z8])]],
   [[(0,[z6,z30,z31,z20,z8]),(0,[z268,z18,z1,z25,z4]),(0,[z454,z33,z1,z34,z8]),(0,[z6,z440,z1,z20,z308]),(0,[z586,z0,z1,z20,z8])],[(0,[z6,z0,z20,z1165,z8]),(0,[z29,z0,z1345,z4,z8]),(0,[z6,z0,z14,z20,z207]),(0,[z362,z0,z1,z266,z43])],[(0,[z0,z1,z1670,z3,z4]),(0,[z6,z0,z1,z20,z180]),(0,[z1460,z0,z1,z62,z4])],[],[(0,[z6,z0,z88,z20,z8]),(0,[z269,z0,z14,z20,z8])],[(0,[z1131,z29,z0,z1,z20]),(0,[z6,z14,z781,z20,z8]),(0,[z6,z209,z170,z152,z8])],[(0,[z29,z1,z20,z261,z8]),(0,[z29,z0,z1,z25,z156]),(0,[z6,z1157,z1,z20,z8]),(0,[z6,z0,z20,z25,z38]),(0,[z6,z0,z4,z611,z509])],[(0,[z6,z0,z14,z20,z8]),(0,[z66,z1,z20,z513,z8]),(0,[z29,z417,z1,z25,z4])],[(0,[z148,z66,z1,z20,z8]),(0,[z0,z14,z20,z25,z2]),(0,[z6,z18,z225,z4,z8]),(0,[z6,z1,z20,z347,z8]),(0,[z6,z1,z20,z8,z348]),(0,[z6,z0,z276,z20,z21])],[(0,[z18,z1,z20,z489,z8]),(0,[z6,z0,z189,z225,z4])],[(0,[z0,z1,z20,z672,z8]),(0,[z273,z0,z1,z20,z8]),(0,[z29,z0,z20,z267,z8]),(0,[z6,z18,z14,z256,z4]),(0,[z23,z1,z20,z292,z8])],[(0,[z55,z1,z3,z1397,z8]),(0,[z0,z14,z2,z356,z8]),(0,[z0,z421,z3,z4,z60]),(0,[z6,z30,z3,z1541,z8]),(0,[z6,z209,z1,z20,z25])],[(0,[z1,z919,z513,z4,z8]),(0,[z29,z0,z50,z291,z4]),(0,[z6,z18,z284,z256,z4])],[(0,[z0,z206,z20,z2,z8]),(0,[z6,z19,z3,z392,z8]),(0,[z6,z241,z3,z4,z806]),(0,[z6,z0,z1671,z3,z8])],[(0,[z6,z480,z14,z20,z8]),(0,[z29,z251,z252,z20,z8]),(0,[z6,z1331,z1,z20,z8]),(0,[z0,z1,z3,z4,z60]),(0,[z70,z0,z206,z20,z8])],[(0,[z65,z757,z1,z20,z8]),(0,[z29,z781,z1,z20,z8]),(0,[z29,z0,z170,z152,z8]),(0,[z72,z1,z20,z2,z8]),(0,[z6,z72,z1,z20,z8]),(0,[z6,z18,z1,z20,z189]),(0,[z6,z18,z1,z20,z164]),(0,[z6,z0,z50,z20,z291])]],
   [[(0,[z6,z0,z173,z20,z8]),(0,[z6,z1252,z1,z20,z8]),(0,[z973,z6,z0,z20,z25])],[(0,[z6,z0,z25,z225,z4])],[(0,[z6,z0,z164,z225,z4])],[(0,[z444,z480,z62,z3,z4]),(0,[z29,z1,z68,z215,z8]),(0,[z6,z1,z20,z1053,z8]),(0,[z442,z0,z1,z20,z8]),(0,[z6,z746,z1,z20,z8]),(0,[z6,z378,z1,z20,z25]),(0,[z0,z1,z20,z25,z538])],[(0,[z29,z0,z1,z20,z41]),(0,[z6,z18,z1482,z20,z8]),(0,[z454,z33,z1,z3,z174]),(0,[z137,z0,z20,z53,z8]),(0,[z6,z0,z20,z3,z504]),(0,[z0,z1,z20,z25,z211]),(0,[z6,z0,z1,z4,z611])],[(0,[z56,z552,z3,z4,z8]),(0,[z526,z875,z1,z20,z8]),(0,[z29,z0,z1,z20,z25]),(0,[z6,z18,z1,z213,z3])],[(0,[z29,z0,z42,z20,z8]),(0,[z0,z1,z614,z4,z8]),(0,[z6,z0,z1672,z3,z4])],[(0,[z176,z46,z1,z3,z47]),(0,[z454,z0,z14,z20,z8]),(0,[z6,z0,z1,z213,z64])],[(0,[z890,z0,z654,z20,z8]),(0,[z431,z0,z1,z20,z1156]),(0,[z29,z0,z20,z8,z509]),(0,[z6,z0,z1,z20,z1162]),(0,[z1009,z0,z1,z20,z8]),(0,[z6,z22,z14,z4,z8])],[(0,[z29,z653,z1,z20,z8])],[(0,[z29,z0,z1,z20,z62]),(0,[z6,z1673,z3,z4,z8]),(0,[z6,z18,z1345,z4,z8])],[(0,[z29,z826,z1,z20,z8]),(0,[z29,z18,z1,z25,z12]),(0,[z29,z0,z1,z20,z256]),(0,[z6,z0,z14,z904,z8]),(0,[z6,z3,z4,z806,z529])],[(0,[z29,z18,z14,z25,z4]),(0,[z29,z0,z20,z236,z8]),(0,[z6,z1,z20,z89,z5])],[(0,[z6,z18,z1,z1154,z8]),(0,[z1102,z0,z1,z20,z8]),(0,[z6,z18,z57,z20,z8]),(0,[z6,z567,z14,z20,z8])],[(0,[z29,z557,z1,z20,z8]),(0,[z29,z0,z1,z8,z836]),(0,[z162,z61,z3,z4,z8]),(0,[z167,z0,z3,z4,z504])],[(0,[z6,z0,z1345,z20,z8]),(0,[z0,z424,z20,z292,z8])]],
   [[(0,[z29,z132,z1,z20,z8]),(0,[z0,z1,z17,z614,z4]),(0,[z0,z1,z20,z2,z285]),(0,[z0,z1,z25,z2,z156]),(0,[z1,z89,z3,z161,z8]),(0,[z151,z0,z14,z20,z8])],[(0,[z480,z748,z3,z4,z8]),(0,[z6,z18,z361,z4,z8]),(0,[z6,z18,z1,z159,z8]),(0,[z0,z3,z4,z489,z504])],[(0,[z6,z0,z1,z20,z282]),(0,[z6,z1,z3,z4,z806]),(0,[z6,z0,z1,z20,z285]),(0,[z6,z0,z1,z3,z1674])],[(0,[z6,z0,z14,z20,z460]),(0,[z0,z1,z607,z541,z4]),(0,[z9,z321,z3,z4,z8]),(0,[z6,z497,z1,z20,z228])],[(0,[z6,z0,z1,z20,z11]),(0,[z6,z186,z0,z14,z20]),(0,[z6,z0,z1,z25,z877])],[(0,[z0,z1,z3,z47,z161]),(0,[z6,z0,z14,z222,z8]),(0,[z6,z18,z50,z291,z4]),(0,[z155,z18,z1,z20,z8]),(0,[z0,z1,z20,z25,z564]),(0,[z6,z0,z20,z1675,z8])],[(0,[z55,z56,z12,z3,z8]),(0,[z0,z14,z20,z106,z8]),(0,[z534,z0,z14,z25,z4]),(0,[z1032,z185,z3,z4,z8])],[(0,[z6,z0,z1,z1676,z8]),(0,[z6,z1,z20,z25,z428]),(0,[z6,z18,z1,z32,z8])],[(0,[z6,z1,z20,z8,z1677]),(0,[z6,z1,z3,z4,z1678])],[],[(0,[z6,z0,z14,z20,z344])],[(0,[z29,z0,z14,z68,z8]),(0,[z6,z0,z14,z1271,z8])],[(0,[z1217,z29,z0,z1,z20]),(0,[z6,z429,z252,z20,z8]),(0,[z6,z0,z1,z399,z43]),(0,[z6,z1,z266,z43,z188])],[(0,[z29,z0,z1,z20,z59]),(0,[z6,z0,z42,z213,z3])],[(0,[z1,z1679,z3,z4,z8]),(0,[z29,z417,z1,z17,z4]),(0,[z6,z18,z1,z20,z25]),(0,[z720,z0,z1,z20,z8]),(0,[z0,z14,z20,z8,z142])],[(0,[z55,z1322,z3,z4,z8]),(0,[z29,z0,z377,z107,z8]),(0,[z176,z0,z1,z221,z8]),(0,[z6,z1,z20,z1680,z8])]],
   [[(0,[z6,z0,z1,z808,z43])],[(0,[z270,z18,z1,z20,z8]),(0,[z6,z209,z3,z900,z8])],[(0,[z0,z1,z20,z1403,z8]),(0,[z1324,z6,z18,z1,z20]),(0,[z18,z1,z20,z106,z8]),(0,[z6,z544,z14,z91,z4])],[(0,[z6,z205,z1,z25,z156])],[(0,[z6,z0,z57,z20,z25])],[(0,[z1,z2,z3,z392,z8]),(0,[z6,z0,z20,z53,z207]),(0,[z6,z0,z1190,z20,z8])],[(0,[z29,z0,z20,z8,z372]),(0,[z450,z18,z1,z358,z8]),(0,[z400,z0,z14,z20,z8]),(0,[z6,z23,z14,z20,z8]),(0,[z6,z544,z1,z8,z836])],[(0,[z0,z1,z20,z697,z8]),(0,[z29,z0,z1,z20,z970]),(0,[z6,z111,z1,z20,z301]),(0,[z0,z1,z1681,z3,z4])],[(0,[z29,z0,z1,z650,z8]),(0,[z0,z1,z20,z1413,z8]),(0,[z6,z170,z152,z89,z8]),(0,[z1217,z6,z0,z14,z20]),(0,[z6,z0,z1025,z20,z8])],[(0,[z890,z480,z3,z4,z8]),(0,[z29,z0,z3,z4,z504]),(0,[z6,z1,z3,z1682,z8]),(0,[z6,z20,z25,z53,z89]),(0,[z6,z0,z152,z498,z8])],[(0,[z6,z1,z1320,z20,z8]),(0,[z6,z18,z1,z159,z217]),(0,[z6,z114,z14,z25,z4])],[],[(0,[z6,z18,z1,z20,z609]),(0,[z6,z497,z14,z20,z462]),(0,[z155,z0,z1,z20,z25]),(0,[z0,z1,z20,z25,z827]),(0,[z6,z1,z266,z43,z37])],[(0,[z29,z0,z1,z20,z375])],[(0,[z56,z436,z3,z4,z8]),(0,[z1683,z0,z3,z4,z8]),(0,[z6,z0,z14,z20,z512]),(0,[z6,z0,z152,z108,z8]),(0,[z973,z6,z0,z266,z43])],[(0,[z6,z0,z1,z437,z25]),(0,[z26,z18,z1,z20,z302]),(0,[z6,z1,z3,z1684,z8])]],
   [[(0,[z444,z1511,z3,z4,z8]),(0,[z6,z18,z1,z401,z62])],[(0,[z29,z0,z122,z91,z4]),(0,[z46,z1,z3,z193,z8]),(0,[z1338,z18,z1,z20,z8]),(0,[z770,z6,z1,z20,z8])],[(0,[z29,z300,z1,z20,z8]),(0,[z29,z0,z20,z8,z529]),(0,[z6,z18,z303,z25,z4]),(0,[z6,z0,z1091,z20,z8]),(0,[z6,z1,z20,z8,z1249]),(0,[z270,z0,z170,z152,z8]),(0,[z6,z205,z1,z20,z25]),(0,[z48,z0,z1,z20,z25]),(0,[z1303,z0,z1,z20,z8])],[(0,[z29,z0,z1,z266,z43]),(0,[z6,z0,z14,z20,z47]),(0,[z6,z23,z1,z4,z611])],[(0,[z1685,z1,z3,z4,z8]),(0,[z6,z9,z12,z3,z8])],[(0,[z100,z18,z255,z20,z8])],[(0,[z0,z1,z717,z569,z8]),(0,[z357,z0,z14,z20,z8])],[(0,[z0,z327,z25,z3,z4]),(0,[z29,z0,z598,z20,z8]),(0,[z61,z18,z1,z20,z8])],[(0,[z444,z0,z937,z25,z4]),(0,[z0,z1,z20,z765,z8]),(0,[z270,z0,z1,z20,z25])],[(0,[z1257,z6,z0,z20,z8]),(0,[z6,z0,z20,z25,z69]),(0,[z6,z18,z1,z704,z8]),(0,[z6,z0,z1,z20,z1208]),(0,[z6,z14,z20,z261,z8]),(0,[z6,z0,z1,z91,z836])],[(0,[z6,z1,z20,z89,z301]),(0,[z6,z72,z53,z839,z8]),(0,[z6,z0,z1,z156,z611])],[(0,[z1071,z444,z3,z4,z8]),(0,[z29,z14,z20,z89,z8]),(0,[z61,z30,z20,z3,z8]),(0,[z579,z6,z1,z20,z1105]),(0,[z6,z349,z1,z20,z25])],[(0,[z480,z327,z3,z4,z8]),(0,[z6,z18,z19,z20,z8])],[(0,[z0,z3,z1686,z4,z8]),(0,[z132,z1,z2,z356,z8]),(0,[z1460,z18,z1,z4,z8]),(0,[z6,z0,z1,z1687,z8]),(0,[z450,z0,z1,z358,z25]),(0,[z6,z23,z20,z83,z8]),(0,[z534,z0,z122,z25,z4])],[(0,[z6,z0,z20,z1528,z8]),(0,[z18,z1,z20,z158,z8]),(0,[z357,z72,z1,z20,z8]),(0,[z273,z143,z1,z20,z8]),(0,[z6,z0,z1,z266,z694])],[(0,[z309,z6,z0,z14,z20])]],
   [[(0,[z1688,z1,z3,z4,z8]),(0,[z6,z0,z1,z25,z749])],[(0,[z29,z0,z1,z20,z217]),(0,[z6,z89,z3,z108,z8]),(0,[z6,z1,z1689,z3,z8]),(0,[z6,z1,z1690,z34,z8])],[(0,[z1460,z0,z1,z20,z8]),(0,[z6,z18,z1,z20,z389]),(0,[z268,z18,z1,z20,z8])],[(0,[z29,z0,z1,z20,z210]),(0,[z6,z303,z20,z89,z8]),(0,[z18,z20,z53,z2,z8]),(0,[z6,z0,z702,z305,z4])],[(0,[z0,z327,z3,z4,z8]),(0,[z29,z0,z133,z20,z8]),(0,[z6,z0,z14,z20,z301]),(0,[z0,z1,z1691,z3,z4]),(0,[z6,z295,z1,z20,z8]),(0,[z6,z0,z1,z25,z380])],[(0,[z0,z73,z1,z20,z5])],[(0,[z0,z3,z4,z8,z1692]),(0,[z0,z1,z25,z614,z4]),(0,[z6,z18,z1,z20,z375]),(0,[z6,z0,z8,z836,z104])],[(0,[z265,z6,z1,z20,z25]),(0,[z6,z0,z20,z25,z243])],[(0,[z0,z1,z3,z1693,z8]),(0,[z0,z3,z1694,z4,z8]),(0,[z26,z18,z1,z77,z4]),(0,[z6,z18,z20,z1062,z8]),(0,[z6,z1,z8,z836,z386]),(0,[z6,z525,z1,z213,z3])],[(0,[z29,z1,z20,z775,z8]),(0,[z29,z417,z1,z20,z8]),(0,[z6,z1,z20,z25,z307]),(0,[z6,z14,z20,z775,z8])],[(0,[z6,z0,z20,z410,z8]),(0,[z6,z22,z1,z62,z4])],[(0,[z29,z0,z1,z20,z344]),(0,[z533,z30,z3,z4,z8]),(0,[z6,z0,z574,z20,z8]),(0,[z6,z18,z20,z8,z529]),(0,[z0,z1,z20,z899,z8]),(0,[z6,z0,z25,z377,z107])],[(0,[z100,z0,z255,z20,z25]),(0,[z6,z18,z1,z20,z1169]),(0,[z6,z18,z1,z266,z43]),(0,[z18,z70,z1,z20,z8]),(0,[z1324,z6,z0,z1,z20]),(0,[z6,z781,z225,z4,z8]),(0,[z6,z471,z1,z20,z8])],[(0,[z29,z0,z14,z91,z4]),(0,[z176,z0,z1,z786,z8])],[(0,[z18,z1,z3,z161,z8]),(0,[z0,z53,z3,z161,z8]),(0,[z61,z0,z1,z20,z25])],[(0,[z29,z0,z241,z20,z8]),(0,[z162,z6,z608,z20,z8]),(0,[z0,z14,z20,z8,z15]),(0,[z6,z0,z424,z4,z611])]],
   [[],[(0,[z6,z0,z225,z4,z41])],[(0,[z18,z1,z20,z197,z8]),(0,[z6,z18,z1,z25,z156]),(0,[z6,z0,z57,z266,z43])],[(0,[z526,z56,z3,z4,z8]),(0,[z0,z1,z614,z4,z301]),(0,[z6,z0,z19,z20,z25]),(0,[z6,z0,z53,z8,z836])],[(0,[z6,z1,z62,z1391,z4]),(0,[z6,z1695,z3,z4,z8]),(0,[z0,z1,z20,z663,z25])],[(0,[z444,z0,z1539,z4,z8]),(0,[z6,z0,z1,z20,z1483])],[(0,[z6,z18,z20,z267,z8]),(0,[z6,z143,z1,z20,z285])],[(0,[z55,z56,z25,z3,z4]),(0,[z65,z66,z14,z20,z8]),(0,[z6,z0,z1,z20,z1696]),(0,[z6,z0,z490,z20,z8])],[(0,[z29,z0,z20,z38,z8])],[(0,[z268,z0,z1,z20,z25]),(0,[z6,z0,z14,z20,z5])],[(0,[z29,z0,z206,z25,z4]),(0,[z29,z0,z1,z1440,z8]),(0,[z6,z18,z1,z25,z356]),(0,[z6,z18,z159,z53,z8]),(0,[z6,z0,z14,z20,z1544]),(0,[z6,z23,z20,z53,z8])],[(0,[z0,z1,z3,z1697,z8]),(0,[z6,z0,z790,z20,z8]),(0,[z0,z1,z25,z2,z356]),(0,[z176,z0,z1,z221,z47]),(0,[z6,z18,z170,z152,z8])],[(0,[z0,z303,z614,z4,z8]),(0,[z6,z18,z1,z20,z210]),(0,[z6,z0,z1698,z4,z8])],[(0,[z6,z0,z1,z20,z1042]),(0,[z0,z327,z62,z3,z4]),(0,[z29,z497,z1,z20,z462]),(0,[z0,z1,z1699,z3,z4]),(0,[z6,z0,z20,z641,z8]),(0,[z137,z18,z1,z20,z8]),(0,[z6,z284,z1391,z4,z8]),(0,[z6,z0,z1,z20,z603]),(0,[z6,z3,z4,z261,z504]),(0,[z6,z116,z1,z20,z25])],[(0,[z29,z18,z14,z20,z8]),(0,[z29,z0,z1,z20,z84]),(0,[z29,z0,z16,z68,z8]),(0,[z75,z18,z1,z335,z8]),(0,[z270,z0,z3,z900,z8])],[(0,[z65,z1,z20,z919,z8]),(0,[z6,z744,z1,z20,z8]),(0,[z943,z33,z1,z34,z8])]],
   [[(0,[z6,z18,z1,z20,z41]),(0,[z273,z1,z20,z89,z8]),(0,[z0,z1,z8,z836,z90]),(0,[z155,z0,z1,z25,z156])],[(0,[z29,z1,z20,z294,z8]),(0,[z926,z30,z3,z4,z8]),(0,[z698,z0,z14,z20,z8]),(0,[z6,z72,z1,z20,z5]),(0,[z6,z0,z1,z20,z482]),(0,[z6,z525,z1,z20,z25])],[(0,[z6,z18,z42,z20,z8])],[(0,[z29,z0,z53,z839,z8]),(0,[z176,z0,z101,z3,z47]),(0,[z6,z51,z346,z4,z8])],[(0,[z579,z6,z1,z20,z565]),(0,[z6,z18,z20,z8,z509]),(0,[z6,z424,z20,z89,z8])],[(0,[z29,z0,z1,z20,z207])],[(0,[z6,z558,z1,z20,z8]),(0,[z6,z18,z1,z20,z62]),(0,[z6,z18,z14,z91,z4]),(0,[z6,z143,z20,z8,z104])],[(0,[z0,z1,z20,z8,z1700]),(0,[z534,z18,z1,z91,z4]),(0,[z6,z18,z1,z20,z256]),(0,[z6,z0,z1388,z20,z8])],[(0,[z444,z1356,z3,z4,z8]),(0,[z29,z0,z68,z53,z8]),(0,[z6,z1,z20,z1002,z8]),(0,[z6,z18,z20,z236,z8])],[(0,[z118,z1,z25,z3,z4]),(0,[z6,z0,z14,z1390,z8]),(0,[z0,z14,z20,z2,z8]),(0,[z6,z349,z1,z266,z43])],[(0,[z29,z0,z20,z243,z8]),(0,[z6,z18,z1,z8,z836]),(0,[z273,z0,z14,z20,z8]),(0,[z6,z0,z62,z225,z4]),(0,[z357,z0,z20,z53,z8])],[(0,[z29,z0,z1,z20,z8]),(0,[z1,z3,z4,z8,z1701]),(0,[z29,z0,z1,z20,z696]),(0,[z29,z0,z303,z20,z8]),(0,[z0,z1,z68,z614,z8]),(0,[z6,z1289,z1,z20,z8]),(0,[z6,z1,z1702,z3,z8]),(0,[z0,z1,z158,z8,z836])],[(0,[z0,z1,z62,z614,z4]),(0,[z1,z1391,z564,z4,z8]),(0,[z6,z424,z20,z87,z8])],[(0,[z29,z0,z1,z1562,z8]),(0,[z6,z1,z1703,z3,z4]),(0,[z6,z14,z20,z8,z1417])],[(0,[z29,z18,z1,z256,z4]),(0,[z233,z0,z14,z20,z79]),(0,[z6,z184,z1,z20,z8])],[(0,[z29,z0,z1,z817,z8]),(0,[z0,z1,z1704,z3,z8]),(0,[z0,z1,z266,z43,z827])]],
   [[(0,[z6,z0,z1,z20,z200]),(0,[z70,z0,z14,z20,z8]),(0,[z6,z1,z1272,z266,z43])],[(0,[z500,z0,z1,z20,z8]),(0,[z6,z251,z252,z20,z25]),(0,[z357,z18,z1,z25,z4]),(0,[z6,z0,z12,z3,z504])],[(0,[z29,z480,z1,z20,z8]),(0,[z6,z3,z4,z8,z1705]),(0,[z6,z781,z1,z20,z25]),(0,[z6,z0,z170,z152,z25])],[(0,[z6,z0,z568,z20,z8]),(0,[z227,z18,z1,z20,z8])],[(0,[z6,z0,z14,z20,z304]),(0,[z6,z1,z20,z25,z889])],[(0,[z6,z0,z1,z20,z518]),(0,[z18,z1,z20,z2,z8]),(0,[z0,z1,z1653,z221,z8]),(0,[z6,z9,z25,z3,z4]),(0,[z6,z33,z34,z53,z8]),(0,[z0,z14,z20,z158,z8]),(0,[z265,z6,z1,z266,z43])],[(0,[z6,z1706,z3,z4,z8]),(0,[z6,z965,z1,z20,z25])],[],[(0,[z6,z0,z20,z53,z301]),(0,[z61,z9,z3,z4,z8]),(0,[z6,z1,z20,z89,z285])],[(0,[z29,z0,z590,z20,z8]),(0,[z61,z1281,z3,z4,z8]),(0,[z526,z629,z1,z20,z8]),(0,[z6,z18,z1,z20,z59]),(0,[z6,z0,z115,z225,z8]),(0,[z6,z0,z42,z20,z25]),(0,[z6,z0,z213,z3,z109])],[(0,[z0,z1,z20,z870,z8]),(0,[z18,z1,z159,z564,z8]),(0,[z6,z0,z1237,z14,z20]),(0,[z370,z0,z1,z20,z8]),(0,[z6,z1119,z1,z20,z8])],[(0,[z6,z18,z377,z107,z8])],[(0,[z29,z22,z1,z4,z8]),(0,[z6,z0,z20,z25,z236]),(0,[z6,z114,z14,z20,z8]),(0,[z6,z653,z1,z20,z25])],[(0,[z6,z0,z1127,z20,z8]),(0,[z6,z14,z115,z89,z8]),(0,[z0,z1707,z3,z4,z8])],[(0,[z29,z0,z1,z578,z8]),(0,[z6,z18,z1,z20,z207]),(0,[z6,z143,z14,z20,z8])],[]],
   [[(0,[z0,z69,z614,z4,z8]),(0,[z219,z0,z1,z20,z25])],[(0,[z6,z557,z1,z20,z25]),(0,[z29,z1,z20,z25,z89]),(0,[z29,z567,z1,z20,z8]),(0,[z29,z0,z134,z25,z4]),(0,[z1139,z30,z3,z4,z8]),(0,[z6,z1004,z14,z20,z8]),(0,[z6,z116,z3,z4,z504])],[(0,[z29,z56,z0,z20,z8]),(0,[z6,z18,z20,z8,z372]),(0,[z6,z0,z1,z213,z3])],[(0,[z29,z1,z20,z62,z89]),(0,[z29,z0,z878,z20,z8]),(0,[z6,z132,z1,z20,z25]),(0,[z0,z1,z614,z4,z304]),(0,[z6,z18,z1,z20,z970]),(0,[z6,z14,z20,z62,z89])],[(0,[z6,z18,z303,z20,z8]),(0,[z6,z0,z1,z375,z836])],[(0,[z431,z0,z1,z20,z302]),(0,[z0,z14,z3,z161,z8]),(0,[z6,z18,z3,z4,z504]),(0,[z6,z1,z20,z183,z462]),(0,[z0,z1,z20,z25,z142]),(0,[z273,z0,z1,z20,z285])],[(0,[z29,z0,z1237,z1,z20]),(0,[z6,z46,z14,z20,z8]),(0,[z6,z18,z283,z20,z8]),(0,[z137,z0,z1,z401,z62])],[(0,[z29,z0,z1,z20,z460])],[(0,[z1708,z1,z3,z4,z8]),(0,[z6,z132,z1,z20,z62]),(0,[z18,z1,z20,z292,z8]),(0,[z1,z3,z392,z106,z8]),(0,[z6,z0,z3,z8,z1709])],[(0,[z55,z435,z1,z20,z25]),(0,[z6,z0,z170,z1346,z8]),(0,[z6,z0,z225,z839,z8])],[(0,[z444,z0,z937,z20,z8]),(0,[z29,z0,z1,z20,z5]),(0,[z0,z1,z20,z8,z1524]),(0,[z227,z0,z1,z20,z25]),(0,[z0,z1,z266,z43,z211])],[(0,[z111,z1,z614,z4,z8]),(0,[z176,z0,z221,z267,z8])],[(0,[z0,z1,z213,z2,z3]),(0,[z6,z186,z18,z1,z20])],[(0,[z6,z111,z14,z20,z8]),(0,[z18,z14,z25,z2,z4]),(0,[z6,z18,z122,z91,z4]),(0,[z163,z0,z14,z25,z4]),(0,[z6,z0,z20,z53,z5]),(0,[z6,z0,z1,z481,z611])],[(0,[z0,z1,z20,z25,z2]),(0,[z6,z429,z615,z20,z8]),(0,[z0,z1,z20,z25,z271]),(0,[z0,z1,z20,z25,z292])],[(0,[z29,z146,z0,z20,z8]),(0,[z6,z1710,z3,z4,z8]),(0,[z227,z0,z1,z20,z62]),(0,[z6,z0,z152,z281,z8]),(0,[z6,z814,z1,z20,z8]),(0,[z6,z525,z1,z266,z43])]],
   [[],[],[(0,[z0,z1,z20,z1148,z8]),(0,[z29,z0,z68,z69,z8]),(0,[z859,z18,z1,z20,z8]),(0,[z0,z1,z20,z25,z317])],[(0,[z6,z18,z598,z20,z8]),(0,[z6,z33,z14,z34,z8])],[(0,[z0,z1,z1711,z3,z4]),(0,[z1712,z1,z3,z4,z8]),(0,[z18,z1,z20,z600,z8]),(0,[z6,z0,z1713,z3,z8])],[(0,[z6,z0,z14,z24,z86]),(0,[z273,z0,z20,z8,z104])],[(0,[z6,z1714,z3,z4,z8]),(0,[z1151,z0,z1,z20,z8]),(0,[z29,z544,z1,z91,z4]),(0,[z6,z251,z430,z20,z8]),(0,[z0,z1,z292,z4,z611])],[(0,[z6,z0,z20,z8,z336]),(0,[z273,z1,z20,z8,z386]),(0,[z6,z1,z1715,z3,z4])],[(0,[z29,z0,z20,z350,z8]),(0,[z0,z1,z221,z161,z8])],[(0,[z6,z0,z20,z25,z529])],[(0,[z29,z23,z1,z20,z8]),(0,[z6,z0,z936,z20,z8])],[(0,[z526,z435,z1,z20,z8]),(0,[z6,z0,z303,z20,z25]),(0,[z6,z0,z1,z20,z1299]),(0,[z579,z6,z1,z20,z39]),(0,[z162,z269,z3,z4,z8]),(0,[z6,z1577,z1,z20,z25]),(0,[z6,z525,z57,z3,z43])],[],[(0,[z6,z1,z217,z1391,z4]),(0,[z6,z18,z1,z20,z217]),(0,[z0,z1,z20,z962,z8])],[(0,[z849,z18,z1,z20,z8]),(0,[z6,z1,z1716,z3,z8])],[(0,[z0,z1,z266,z2,z43]),(0,[z6,z18,z1,z1230,z8]),(0,[z18,z1,z321,z20,z8]),(0,[z6,z0,z1717,z3,z8])]],
   [[(0,[z0,z709,z636,z4,z8]),(0,[z29,z0,z216,z20,z8]),(0,[z0,z1,z25,z569,z160]),(0,[z6,z18,z133,z20,z8]),(0,[z6,z0,z914,z20,z25])],[(0,[z0,z1,z1718,z3,z4]),(0,[z6,z0,z1293,z20,z8]),(0,[z1064,z18,z1,z20,z8]),(0,[z6,z544,z14,z25,z4]),(0,[z6,z0,z20,z285,z104])],[(0,[z29,z0,z1,z20,z512]),(0,[z6,z18,z1,z222,z8]),(0,[z6,z1,z3,z392,z8]),(0,[z6,z0,z3,z210,z108]),(0,[z363,z0,z1,z20,z8]),(0,[z534,z544,z1,z25,z4])],[(0,[z18,z1,z20,z439,z8]),(0,[z6,z1,z20,z25,z459]),(0,[z6,z1,z20,z285,z386]),(0,[z6,z0,z25,z156,z509])],[(0,[z6,z33,z1,z1574,z8]),(0,[z6,z19,z3,z441,z8])],[(0,[z1297,z6,z18,z20,z8])],[],[(0,[z55,z56,z3,z4,z8]),(0,[z0,z1719,z3,z4,z8]),(0,[z29,z0,z1,z20,z47]),(0,[z6,z18,z1,z20,z344]),(0,[z6,z0,z42,z266,z43])],[(0,[z29,z1030,z1,z20,z8]),(0,[z61,z30,z12,z3,z8]),(0,[z6,z206,z20,z89,z8]),(0,[z0,z1,z1433,z20,z8]),(0,[z155,z0,z134,z25,z4])],[(0,[z6,z0,z14,z729,z8]),(0,[z973,z6,z0,z20,z8]),(0,[z1146,z0,z1,z20,z8]),(0,[z6,z0,z213,z3,z350])],[(0,[z6,z0,z1720,z152,z8]),(0,[z517,z0,z1,z20,z8]),(0,[z6,z0,z598,z20,z25])],[(0,[z6,z0,z1,z25,z1330]),(0,[z6,z0,z478,z20,z8]),(0,[z6,z18,z241,z20,z8]),(0,[z534,z0,z14,z20,z8]),(0,[z6,z114,z14,z115,z8]),(0,[z6,z0,z1,z3,z1721])],[(0,[z29,z0,z206,z20,z8])],[(0,[z0,z1,z314,z20,z8]),(0,[z265,z6,z1,z20,z8]),(0,[z6,z0,z1429,z20,z8]),(0,[z1055,z6,z14,z20,z8])],[(0,[z29,z0,z20,z191,z8]),(0,[z176,z46,z1,z221,z8]),(0,[z6,z1,z20,z74,z8]),(0,[z6,z205,z134,z25,z4])],[(0,[z29,z143,z1,z20,z8]),(0,[z6,z0,z134,z4,z611])]],
   [[(0,[z29,z0,z122,z25,z4]),(0,[z6,z0,z1720,z3,z8]),(0,[z6,z0,z170,z152,z210])],[(0,[z0,z1,z1722,z3,z8])],[(0,[z454,z1,z3,z392,z8]),(0,[z419,z0,z14,z20,z8]),(0,[z6,z72,z14,z20,z8]),(0,[z6,z143,z20,z53,z8]),(0,[z6,z0,z20,z25,z509]),(0,[z6,z1,z213,z3,z37])],[(0,[z6,z1,z20,z1370,z8]),(0,[z6,z1,z1723,z3,z4]),(0,[z6,z0,z1560,z20,z8]),(0,[z343,z6,z0,z20,z117])],[(0,[z61,z203,z3,z4,z8]),(0,[z6,z18,z20,z38,z8]),(0,[z1,z1724,z3,z4,z8]),(0,[z357,z0,z225,z4,z8])],[(0,[z29,z0,z1,z68,z17]),(0,[z849,z0,z1,z20,z25])],[(0,[z942,z0,z255,z20,z8]),(0,[z29,z0,z424,z20,z8]),(0,[z6,z1,z1725,z3,z4]),(0,[z6,z0,z3,z4,z1726])],[(0,[z6,z1,z228,z183,z4]),(0,[z6,z0,z14,z4,z611]),(0,[z137,z0,z1,z20,z25]),(0,[z6,z0,z133,z20,z25])],[(0,[z29,z0,z14,z20,z25]),(0,[z29,z0,z1,z20,z301]),(0,[z6,z0,z225,z4,z8]),(0,[z75,z0,z1,z335,z25]),(0,[z1064,z0,z1,z20,z25]),(0,[z6,z0,z1,z1727,z3]),(0,[z6,z0,z1,z25,z836])],[(0,[z118,z1,z3,z4,z8]),(0,[z6,z18,z216,z20,z8]),(0,[z0,z133,z20,z2,z8])],[(0,[z245,z29,z0,z198,z8]),(0,[z162,z6,z10,z20,z8]),(0,[z6,z18,z1,z20,z84]),(0,[z6,z170,z152,z408,z8]),(0,[z6,z0,z170,z152,z62]),(0,[z6,z0,z1,z62,z836])],[(0,[z176,z0,z1,z863,z221]),(0,[z6,z1,z25,z89,z156]),(0,[z6,z0,z20,z8,z1285]),(0,[z890,z0,z666,z20,z8]),(0,[z0,z1,z20,z285,z90]),(0,[z98,z0,z1,z213,z3])],[(0,[z237,z0,z1,z20,z949]),(0,[z6,z417,z1,z20,z25]),(0,[z1324,z6,z33,z1,z34]),(0,[z6,z1,z20,z775,z25]),(0,[z137,z0,z1,z20,z62]),(0,[z6,z0,z1,z1728,z4])],[(0,[z6,z0,z1,z20,z639]),(0,[z29,z0,z14,z20,z62]),(0,[z98,z18,z1,z20,z8]),(0,[z1125,z0,z1,z20,z8])],[],[(0,[z1013,z176,z1,z221,z8]),(0,[z6,z18,z53,z839,z8]),(0,[z0,z1729,z3,z4,z8]),(0,[z0,z14,z20,z292,z8]),(0,[z924,z0,z1,z20,z8])]],
   [[(0,[z55,z56,z62,z3,z4]),(0,[z6,z18,z1,z20,z47]),(0,[z0,z3,z4,z60,z372])],[(0,[z6,z0,z14,z20,z1143])],[(0,[z6,z0,z1,z20,z1333]),(0,[z268,z18,z1,z256,z4]),(0,[z6,z0,z241,z20,z25]),(0,[z6,z0,z20,z8,z1231])],[(0,[z29,z0,z20,z8,z109]),(0,[z6,z0,z1083,z20,z8]),(0,[z357,z18,z1,z20,z8]),(0,[z33,z1,z600,z34,z8]),(0,[z6,z0,z14,z20,z91]),(0,[z6,z1354,z1,z20,z8])],[(0,[z55,z954,z3,z4,z8]),(0,[z6,z18,z14,z159,z8]),(0,[z6,z14,z20,z25,z89])],[(0,[z6,z9,z3,z4,z8]),(0,[z6,z18,z206,z20,z8]),(0,[z6,z0,z14,z20,z285]),(0,[z6,z0,z1,z1730,z8])],[(0,[z29,z0,z1,z24,z86]),(0,[z0,z1,z614,z356,z8]),(0,[z6,z18,z20,z243,z8]),(0,[z6,z18,z284,z159,z8]),(0,[z245,z6,z0,z152,z8]),(0,[z6,z1167,z1,z20,z8]),(0,[z6,z0,z1731,z3,z8]),(0,[z6,z0,z1732,z213,z3])],[(0,[z6,z18,z1,z20,z8]),(0,[z29,z0,z20,z340,z8])],[(0,[z55,z45,z3,z4,z8]),(0,[z6,z544,z122,z25,z4]),(0,[z0,z1,z4,z611,z259]),(0,[z6,z0,z1733,z3,z4])],[(0,[z448,z6,z1,z34,z8]),(0,[z6,z18,z1,z1562,z8]),(0,[z0,z1,z1734,z3,z4])],[(0,[z6,z30,z1220,z4,z8]),(0,[z910,z0,z14,z20,z8])],[(0,[z6,z18,z1,z817,z8]),(0,[z29,z1,z20,z8,z1094]),(0,[z29,z0,z1,z25,z839]),(0,[z660,z18,z1,z20,z8])],[(0,[z29,z0,z14,z25,z4]),(0,[z29,z0,z16,z25,z4]),(0,[z6,z1,z20,z760,z8]),(0,[z448,z6,z14,z272,z8]),(0,[z0,z1,z1533,z266,z43])],[(0,[z1013,z29,z1,z20,z8]),(0,[z61,z673,z3,z4,z8]),(0,[z419,z1,z3,z4,z806])],[(0,[z29,z0,z1,z20,z1544]),(0,[z29,z1,z20,z37,z8]),(0,[z6,z14,z20,z37,z8]),(0,[z0,z14,z115,z172,z8])],[(0,[z29,z30,z10,z20,z8]),(0,[z0,z2,z3,z108,z8]),(0,[z6,z18,z424,z20,z8]),(0,[z6,z0,z1575,z20,z8])]],
   [[(0,[z55,z1360,z3,z4,z8]),(0,[z6,z0,z20,z25,z372]),(0,[z6,z0,z1,z20,z1350]),(0,[z542,z0,z1,z20,z8])],[(0,[z6,z18,z14,z20,z25])],[(0,[z118,z1,z62,z3,z4]),(0,[z176,z0,z14,z221,z8]),(0,[z6,z1,z20,z373,z8]),(0,[z6,z1,z1735,z3,z4]),(0,[z6,z1,z20,z25,z310])],[(0,[z450,z0,z1,z221,z8]),(0,[z29,z0,z134,z20,z8]),(0,[z6,z426,z1,z20,z395])],[(0,[z29,z72,z1,z25,z4]),(0,[z6,z1,z20,z25,z215]),(0,[z6,z14,z703,z4,z8]),(0,[z0,z1,z20,z25,z158]),(0,[z98,z0,z1,z20,z25]),(0,[z6,z0,z243,z8,z836])],[(0,[z29,z18,z20,z53,z8]),(0,[z1340,z0,z1,z20,z8]),(0,[z6,z18,z590,z20,z8]),(0,[z18,z1,z20,z827,z8])],[(0,[z29,z0,z511,z20,z8]),(0,[z29,z0,z95,z20,z260]),(0,[z6,z0,z14,z20,z102]),(0,[z0,z14,z321,z20,z8])],[(0,[z6,z14,z557,z20,z8]),(0,[z0,z16,z614,z4,z8]),(0,[z0,z1,z460,z614,z4]),(0,[z454,z18,z1,z20,z8]),(0,[z6,z0,z225,z4,z5]),(0,[z6,z0,z84,z3,z108])],[(0,[z6,z0,z170,z152,z8])],[(0,[z0,z1,z614,z287,z8]),(0,[z6,z1736,z3,z4,z8]),(0,[z6,z1,z34,z297,z8]),(0,[z6,z0,z1512,z20,z8])],[(0,[z29,z18,z1,z91,z4]),(0,[z46,z1,z3,z161,z8]),(0,[z0,z14,z20,z8,z259]),(0,[z0,z14,z20,z439,z8]),(0,[z357,z0,z1,z20,z25])],[(0,[z6,z3,z1737,z4,z8]),(0,[z6,z747,z1,z20,z8]),(0,[z6,z0,z20,z25,z1069]),(0,[z48,z0,z1,z20,z8])],[(0,[z1,z3,z4,z60,z307]),(0,[z6,z0,z1,z20,z1270]),(0,[z6,z14,z20,z127,z8]),(0,[z362,z0,z14,z20,z8]),(0,[z6,z0,z14,z993,z8]),(0,[z6,z23,z1,z401,z62])],[(0,[z29,z0,z284,z20,z8]),(0,[z6,z22,z1,z20,z8]),(0,[z6,z18,z134,z25,z4])],[(0,[z6,z0,z1,z20,z25]),(0,[z176,z0,z1,z1574,z8]),(0,[z0,z1,z2,z356,z301]),(0,[z6,z9,z62,z3,z4]),(0,[z1588,z0,z1,z20,z8])],[(0,[z6,z278,z14,z20,z8]),(0,[z6,z18,z878,z20,z8]),(0,[z6,z1,z3,z1738,z8]),(0,[z163,z0,z14,z20,z8]),(0,[z6,z0,z593,z20,z594]),(0,[z6,z0,z133,z20,z375])]],
   [[(0,[z526,z1454,z3,z4,z8]),(0,[z0,z1,z20,z1423,z8])],[(0,[z0,z937,z748,z4,z8]),(0,[z0,z1,z286,z614,z8]),(0,[z273,z0,z20,z53,z8])],[(0,[z29,z20,z53,z89,z8]),(0,[z6,z18,z1237,z1,z20]),(0,[z6,z0,z3,z1739,z8])],[(0,[z6,z18,z1,z20,z460]),(0,[z6,z0,z303,z20,z62]),(0,[z6,z0,z20,z25,z267]),(0,[z6,z0,z1,z786,z43]),(0,[z1217,z6,z18,z1,z20]),(0,[z6,z0,z3,z4,z1740]),(0,[z72,z73,z1,z20,z8])],[(0,[z444,z832,z3,z4,z8]),(0,[z0,z1,z3,z8,z1741]),(0,[z6,z0,z14,z20,z543]),(0,[z770,z6,z14,z20,z8]),(0,[z6,z464,z1,z20,z8])],[(0,[z6,z480,z1,z20,z25]),(0,[z143,z1,z20,z2,z8])],[(0,[z1131,z6,z0,z1,z20]),(0,[z6,z252,z20,z346,z8]),(0,[z6,z18,z1,z20,z5]),(0,[z18,z1,z20,z8,z259]),(0,[z534,z18,z1,z25,z4]),(0,[z1387,z0,z1,z20,z25])],[(0,[z176,z0,z1,z1346,z8]),(0,[z6,z18,z284,z25,z4]),(0,[z1,z3,z4,z317,z806]),(0,[z0,z225,z172,z4,z8]),(0,[z0,z1,z1742,z213,z3])],[(0,[z29,z0,z14,z401,z8]),(0,[z29,z0,z1,z20,z304])],[(0,[z6,z132,z1,z20,z8]),(0,[z29,z0,z601,z4,z8]),(0,[z29,z14,z25,z89,z4]),(0,[z6,z132,z303,z20,z8]),(0,[z6,z0,z14,z25,z339]),(0,[z6,z1,z3,z174,z392]),(0,[z6,z0,z14,z20,z174]),(0,[z6,z0,z25,z3,z108])],[(0,[z274,z55,z3,z4,z8]),(0,[z227,z0,z1,z20,z207]),(0,[z6,z298,z1,z20,z452])],[(0,[z6,z532,z1,z20,z8]),(0,[z29,z18,z1,z68,z8]),(0,[z6,z1,z34,z392,z8])],[(0,[z444,z480,z20,z3,z8]),(0,[z29,z1,z20,z8,z188]),(0,[z6,z0,z14,z20,z1208]),(0,[z6,z0,z590,z20,z25]),(0,[z6,z0,z20,z25,z968]),(0,[z6,z0,z1,z266,z721])],[(0,[z1031,z0,z1,z20,z8]),(0,[z29,z1,z20,z187,z8]),(0,[z29,z1,z20,z215,z8]),(0,[z6,z14,z20,z215,z8]),(0,[z6,z1,z1743,z3,z8]),(0,[z6,z1,z25,z13,z232])],[(0,[z132,z1,z20,z2,z8]),(0,[z454,z0,z1,z20,z25])],[(0,[z6,z1097,z1,z20,z8])]],
   [[(0,[z227,z0,z1,z20,z8]),(0,[z29,z114,z1,z20,z8])],[(0,[z6,z3,z108,z408,z8]),(0,[z151,z0,z170,z152,z8])],[(0,[z29,z0,z20,z844,z8]),(0,[z6,z0,z20,z601,z8]),(0,[z6,z1,z89,z8,z836])],[(0,[z0,z1744,z3,z4,z8]),(0,[z1,z89,z3,z4,z60]),(0,[z6,z544,z14,z20,z8]),(0,[z6,z0,z20,z36,z8]),(0,[z155,z0,z14,z25,z4]),(0,[z6,z0,z95,z20,z702])],[(0,[z0,z1,z20,z1745,z8]),(0,[z6,z18,z20,z350,z8]),(0,[z6,z567,z1,z20,z25]),(0,[z6,z0,z1,z344,z836]),(0,[z6,z1,z87,z4,z611])],[(0,[z6,z56,z0,z20,z25]),(0,[z100,z0,z743,z20,z8]),(0,[z29,z1004,z1,z20,z8]),(0,[z30,z774,z3,z4,z8]),(0,[z6,z0,z20,z1453,z8]),(0,[z0,z1,z213,z3,z827])],[(0,[z29,z1,z20,z8,z230]),(0,[z29,z0,z1,z20,z285]),(0,[z1495,z0,z1,z20,z8]),(0,[z400,z18,z1,z20,z8]),(0,[z6,z0,z3,z1746,z8]),(0,[z6,z0,z878,z20,z25])],[(0,[z29,z1023,z0,z20,z8])],[(0,[z6,z0,z1,z20,z884]),(0,[z6,z0,z424,z401,z62])],[(0,[z6,z205,z14,z25,z4]),(0,[z6,z0,z20,z53,z285])],[(0,[z29,z46,z1,z20,z8])],[(0,[z65,z66,z1,z20,z25]),(0,[z1,z89,z614,z4,z8]),(0,[z233,z18,z1,z20,z79]),(0,[z6,z0,z14,z85,z145]),(0,[z0,z170,z787,z152,z8])],[(0,[z886,z29,z0,z1,z974]),(0,[z29,z0,z421,z20,z8]),(0,[z0,z1,z2,z8,z836]),(0,[z6,z1,z1747,z3,z4])],[(0,[z0,z1748,z3,z4,z8])],[(0,[z6,z0,z1426,z20,z8]),(0,[z176,z0,z1,z221,z102]),(0,[z6,z18,z1,z20,z512]),(0,[z6,z1,z4,z611,z306])],[(0,[z327,z89,z3,z4,z8]),(0,[z444,z983,z3,z4,z8]),(0,[z6,z3,z1749,z4,z8]),(0,[z6,z0,z825,z152,z8]),(0,[z6,z0,z133,z20,z62])]],
   [[(0,[z0,z1,z20,z3,z60]),(0,[z6,z0,z152,z900,z8])],[(0,[z29,z111,z1,z20,z8]),(0,[z6,z1,z1750,z3,z4]),(0,[z807,z0,z1,z20,z8]),(0,[z6,z1577,z1,z20,z8])],[(0,[z6,z146,z0,z20,z25]),(0,[z1032,z480,z3,z4,z8]),(0,[z29,z0,z122,z20,z8]),(0,[z29,z0,z1,z68,z25]),(0,[z6,z1359,z1,z20,z8]),(0,[z6,z0,z1,z20,z389]),(0,[z6,z114,z14,z189,z4]),(0,[z6,z0,z3,z4,z504]),(0,[z6,z0,z1,z1271,z25]),(0,[z98,z0,z1,z266,z43])],[(0,[z6,z0,z283,z20,z8]),(0,[z6,z14,z905,z20,z8]),(0,[z167,z0,z14,z20,z8]),(0,[z6,z0,z133,z8,z836])],[],[(0,[z233,z0,z1,z20,z607]),(0,[z6,z440,z14,z308,z4])],[(0,[z0,z1,z321,z20,z25]),(0,[z6,z0,z914,z20,z8])],[(0,[z29,z33,z1,z34,z8]),(0,[z6,z1,z266,z89,z43])],[(0,[z6,z0,z1,z20,z758]),(0,[z887,z6,z14,z20,z8]),(0,[z6,z0,z1,z145,z548])],[(0,[z1211,z29,z0,z20,z8]),(0,[z6,z0,z1199,z20,z8]),(0,[z333,z0,z1,z20,z25])],[(0,[z29,z0,z20,z8,z1534]),(0,[z29,z0,z14,z115,z8]),(0,[z176,z0,z101,z221,z8]),(0,[z6,z18,z20,z191,z8]),(0,[z6,z89,z225,z4,z8]),(0,[z0,z1,z20,z439,z25])],[(0,[z6,z300,z1,z20,z8])],[(0,[z29,z1,z20,z812,z8]),(0,[z6,z18,z122,z25,z4]),(0,[z0,z14,z20,z827,z8]),(0,[z6,z209,z3,z108,z8]),(0,[z6,z0,z1,z266,z43]),(0,[z6,z0,z1,z12,z611])],[(0,[z1751,z1,z3,z4,z8]),(0,[z6,z722,z1,z20,z8]),(0,[z400,z0,z1,z20,z25]),(0,[z6,z23,z1,z20,z25])],[(0,[z163,z0,z14,z115,z8]),(0,[z6,z0,z170,z152,z84]),(0,[z0,z1,z20,z25,z299]),(0,[z98,z0,z57,z3,z43]),(0,[z6,z0,z1,z1752,z3])],[(0,[z29,z1454,z0,z20,z8]),(0,[z176,z1,z604,z221,z8]),(0,[z6,z0,z1,z25,z1108])]],
   [[(0,[z29,z278,z1,z20,z8]),(0,[z0,z1,z213,z3,z211])],[(0,[z29,z0,z20,z25,z53])],[(0,[z6,z0,z1,z25,z1096]),(0,[z1297,z6,z0,z20,z8]),(0,[z6,z23,z1,z20,z62]),(0,[z6,z0,z1,z25,z156])],[(0,[z29,z0,z20,z62,z53]),(0,[z6,z0,z1,z20,z987]),(0,[z6,z0,z216,z20,z25])],[(0,[z1518,z444,z3,z4,z8]),(0,[z29,z1,z20,z89,z8]),(0,[z6,z18,z1,z20,z301]),(0,[z6,z14,z20,z89,z8]),(0,[z6,z1,z20,z3,z806]),(0,[z6,z209,z14,z20,z8]),(0,[z6,z0,z1,z20,z772]),(0,[z1387,z0,z1,z266,z43])],[(0,[z29,z544,z1,z25,z4]),(0,[z0,z1,z221,z1172,z8]),(0,[z6,z33,z1,z34,z174]),(0,[z6,z0,z20,z25,z1552])],[(0,[z29,z0,z3,z108,z8]),(0,[z18,z73,z1,z20,z8])],[(0,[z6,z18,z20,z802,z8]),(0,[z357,z781,z1,z20,z8])],[(0,[z6,z3,z236,z392,z8]),(0,[z6,z14,z115,z459,z8])],[(0,[z6,z18,z14,z20,z62]),(0,[z6,z1,z20,z703,z8])],[(0,[z29,z1,z13,z232,z8]),(0,[z6,z14,z13,z232,z8]),(0,[z343,z6,z0,z20,z369])],[(0,[z890,z1055,z3,z4,z8]),(0,[z6,z0,z1552,z266,z43])],[(0,[z29,z1,z20,z87,z8]),(0,[z18,z1,z20,z317,z8]),(0,[z357,z0,z1,z20,z41])],[(0,[z29,z0,z1,z729,z8]),(0,[z137,z0,z1,z20,z8])],[(0,[z29,z0,z14,z20,z8]),(0,[z29,z0,z16,z20,z8]),(0,[z6,z132,z216,z20,z8]),(0,[z1131,z176,z0,z1,z221]),(0,[z6,z225,z459,z4,z8])],[(0,[z6,z18,z20,z8,z109]),(0,[z6,z0,z206,z20,z25])]],
   [[(0,[z6,z1,z1690,z3,z8])],[(0,[z887,z29,z1,z20,z8]),(0,[z18,z1,z159,z2,z8]),(0,[z6,z184,z14,z20,z8]),(0,[z6,z0,z20,z191,z25])],[(0,[z33,z1,z34,z106,z8]),(0,[z357,z0,z1,z20,z62]),(0,[z6,z143,z1,z20,z25])],[(0,[z0,z1,z20,z951,z8]),(0,[z488,z6,z18,z20,z8])],[(0,[z6,z0,z206,z20,z62]),(0,[z309,z6,z0,z1,z20])],[(0,[z55,z1265,z3,z4,z8]),(0,[z29,z1331,z1,z20,z8]),(0,[z29,z0,z50,z20,z117]),(0,[z0,z1,z102,z3,z161]),(0,[z0,z1,z77,z1089,z4]),(0,[z0,z14,z3,z4,z60])],[(0,[z29,z72,z1,z20,z8]),(0,[z1,z3,z1753,z4,z8])],[(0,[z6,z18,z1,z25,z839]),(0,[z227,z0,z1,z20,z512]),(0,[z309,z6,z0,z170,z152])],[(0,[z55,z99,z3,z4,z8]),(0,[z448,z29,z1,z272,z8]),(0,[z6,z18,z14,z25,z4])],[(0,[z29,z1027,z0,z20,z8]),(0,[z6,z1,z20,z368,z8]),(0,[z6,z72,z20,z53,z8]),(0,[z6,z1,z20,z25,z408]),(0,[z6,z0,z424,z20,z25])],[(0,[z0,z303,z2,z356,z8]),(0,[z0,z101,z3,z193,z8]),(0,[z6,z18,z1,z20,z1544]),(0,[z6,z0,z1,z8,z836])],[(0,[z29,z0,z1,z4,z611])],[(0,[z413,z56,z3,z4,z8]),(0,[z61,z30,z25,z3,z4]),(0,[z18,z1,z20,z8,z90]),(0,[z162,z6,z1198,z20,z8]),(0,[z6,z0,z170,z808,z8])],[(0,[z0,z14,z614,z4,z8])],[(0,[z29,z0,z1,z20,z1033]),(0,[z6,z0,z20,z633,z8]),(0,[z6,z0,z424,z20,z62])],[(0,[z6,z18,z134,z20,z8]),(0,[z6,z33,z34,z236,z8]),(0,[z6,z14,z20,z8,z188]),(0,[z6,z0,z14,z20,z189]),(0,[z6,z0,z14,z20,z164]),(0,[z78,z0,z1,z20,z353]),(0,[z6,z0,z960,z20,z8])]],
   [[(0,[z6,z14,z20,z187,z8])],[(0,[z6,z56,z18,z20,z8]),(0,[z18,z1,z3,z4,z60]),(0,[z0,z53,z3,z4,z60]),(0,[z6,z1754,z3,z4,z8]),(0,[z698,z18,z1,z20,z8]),(0,[z227,z0,z206,z20,z8])],[(0,[z18,z1,z563,z20,z8]),(0,[z6,z18,z95,z20,z260]),(0,[z6,z18,z511,z20,z8])],[(0,[z29,z1,z20,z604,z8]),(0,[z29,z0,z20,z8,z196]),(0,[z0,z3,z267,z161,z8]),(0,[z1338,z30,z3,z4,z8])],[(0,[z55,z1454,z3,z4,z8]),(0,[z0,z1,z3,z4,z1755]),(0,[z0,z1,z25,z3,z161])],[(0,[z29,z0,z20,z83,z8]),(0,[z6,z0,z14,z213,z3])],[(0,[z29,z0,z16,z17,z4]),(0,[z29,z0,z14,z17,z4]),(0,[z6,z132,z1,z20,z301]),(0,[z9,z2,z3,z4,z8]),(0,[z6,z0,z1,z3,z1756])],[(0,[z29,z0,z1,z20,z91]),(0,[z6,z1,z213,z89,z3]),(0,[z6,z1,z1376,z20,z8])],[(0,[z29,z18,z1,z159,z8]),(0,[z534,z18,z1,z20,z8])],[(0,[z61,z30,z3,z4,z8]),(0,[z29,z1,z3,z4,z806]),(0,[z18,z1,z614,z4,z8]),(0,[z0,z53,z614,z4,z8]),(0,[z6,z18,z284,z20,z8]),(0,[z6,z14,z3,z4,z806]),(0,[z6,z14,z20,z8,z230])],[(0,[z1257,z176,z0,z221,z8]),(0,[z273,z18,z1,z20,z8]),(0,[z6,z781,z1,z20,z5]),(0,[z0,z170,z152,z271,z8])],[],[(0,[z0,z1,z20,z2,z207]),(0,[z876,z30,z3,z4,z8]),(0,[z6,z18,z1,z795,z8]),(0,[z6,z0,z25,z53,z156])],[(0,[z6,z1,z20,z1391,z8]),(0,[z1280,z0,z1,z20,z8]),(0,[z6,z114,z225,z4,z8])],[(0,[z6,z0,z1,z20,z207]),(0,[z6,z1,z12,z3,z806])],[(0,[z29,z0,z790,z20,z8]),(0,[z0,z14,z73,z20,z8])]]]

def SA : ℕ × List W → Bool := fun c => !inB2 32 1024 bkA c

def SB : ℕ × List W → Bool := fun c => !inB2 16 512 bkB c

def parents : List (ℕ × List W) := expandN 1 (level0 8 rows)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem gf : allGoalFree 1 (level0 8 rows) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa0 : chunkB SA 2 ((parents.drop 0).take 8) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa1 : chunkB SA 2 ((parents.drop 8).take 5) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa2 : chunkB SA 2 ((parents.drop 13).take 8) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa3 : chunkB SA 2 ((parents.drop 21).take 7) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa4 : chunkB SA 2 ((parents.drop 28).take 6) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa5 : chunkB SA 2 ((parents.drop 34).take 7) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa6 : chunkB SA 2 ((parents.drop 41).take 6) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa7 : chunkB SA 2 ((parents.drop 47).take 7) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa8 : chunkB SA 2 ((parents.drop 54).take 4) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa9 : chunkB SA 2 ((parents.drop 58).take 5) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa10 : chunkB SA 2 ((parents.drop 63).take 6) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa11 : chunkB SA 2 ((parents.drop 69).take 1) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem paend : ((parents.drop 70)).isEmpty = true := by
  decide +kernel

theorem windowsA : windowsG (chunkB SA 2) parents 0 [8, 5, 8, 7, 6, 7, 6, 7, 4, 5, 6, 1] = true :=
  windowsG_cons pa0 (windowsG_cons pa1 (windowsG_cons pa2 (windowsG_cons pa3 (windowsG_cons pa4 (windowsG_cons pa5 (windowsG_cons pa6 (windowsG_cons pa7 (windowsG_cons pa8 (windowsG_cons pa9 (windowsG_cons pa10 (windowsG_cons pa11 (windowsG_nil paend))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 624) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 624).take 625) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1249).take 625) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1874).take 625) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb4 : chunkB SB 1 ((bkA.flatten.flatten.drop 2499).take 635) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb5 : chunkB SB 1 ((bkA.flatten.flatten.drop 3134).take 623) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb6 : chunkB SB 1 ((bkA.flatten.flatten.drop 3757).take 622) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb7 : chunkB SB 1 ((bkA.flatten.flatten.drop 4379).take 589) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 4968)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [624, 625, 625, 625, 635, 623, 622, 589] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_cons pb4 (windowsG_cons pb5 (windowsG_cons pb6 (windowsG_cons pb7 (windowsG_nil pbend))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 4 ((bkB.flatten.drop 0).take 180).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 4 ((bkB.flatten.drop 180).take 179).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 4 ((bkB.flatten.drop 359).take 153).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 4 bkB.flatten 0 [180, 179, 153] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_nil pcend)))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 1) (J := 4) (d := 2) (g1 := 32) (nb1 := 1024) (g2 := 16) (nb2 := 512) (by norm_num) gf windowsC windowsB windowsA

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

end PEqualNP.Outside.L_meta_83221

theorem PEqualNP.Outside.L_meta_83221 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (2827520128 * 2 ^ 32 + 2290122880) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (2827520128 * 2 ^ 32 + 2290122880) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_83221.solve