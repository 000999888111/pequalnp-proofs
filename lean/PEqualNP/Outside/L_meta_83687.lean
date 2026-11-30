import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83687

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
  Nat.testBit (3941132520 * 2 ^ 32 + 3939027136) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x04018d1a36338e3c#64 ++ 0x37cf9f3e7e7f9e7c#64 : BitVec 128),
   (0x801422448a8834d5#64 ++ 0xfff463c78f88ffff#64 : BitVec 128),
   (0x006854a95170c30a#64 ++ 0xdff87cf9f1f0e38f#64 : BitVec 128),
   (0x21be80fe01dd03e0#64 ++ 0x65bf80fe01ff03f0#64 : BitVec 128),
   (0x12bf7f0001eef800#64 ++ 0x06bfff0001fffc00#64 : BitVec 128),
   (0x0b7ffbf7ec000000#64 ++ 0x077ffffffe000000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [14, 10]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x006854a95170c30a 0xdff87cf9f1f0e38f

def z1 : W := mkw 0x04018d1a36338e3c 0x37cf9f3e7e7f9e7c

def z2 : W := mkw 0x0b7ffbf7ec000000 0x077ffffffe000000

def z3 : W := mkw 0x0f7ffbf7ee030c34 0x277ffffffe0f1c70

def z4 : W := mkw 0x12bf7f0001eef800 0x06bfff0001fffc00

def z5 : W := mkw 0x21be80fe01dd03e0 0x65bf80fe01ff03f0

def z6 : W := mkw 0x801422448a8834d5 0xfff463c78f88ffff

def z7 : W := mkw 0x25bf8dfe37ff8ffc 0x77ff9ffe7fff9ffc

def z8 : W := mkw 0x1aff7f01edeef800 0x06ffff01fffffc00

def z9 : W := mkw 0x0000000001404102 0xc800000001806183

def z10 : W := mkw 0x0b7e72e5c8000000 0x07787cf9f0000000

def z11 : W := mkw 0x0000801a00110220 0x258f803e007f0270

def z12 : W := mkw 0x21fed4ff51fdc3ea 0xfffffcfff1ffe3ff

def z13 : W := mkw 0x0000000002000414 0x37c403060e089e7c

def z14 : W := mkw 0x0001891224000000 0x074f9f3e7e000000

def z15 : W := mkw 0x0b7e72e5c8000000 0x003060c180000000

def z16 : W := mkw 0x0001090000020800 0x00078300000f1c00

def z17 : W := mkw 0x00010d0000228800 0x068f9f00007f9c00

def z18 : W := mkw 0x0400801226010434 0x200000060e000070

def z19 : W := mkw 0x0400801a3611063c 0x3140003e7e00027c

def z20 : W := mkw 0x12017f000022f800 0x02007f000000fc00

def z21 : W := mkw 0x800022008a003415 0x9a4063018e00fc0f

def z22 : W := mkw 0x0b6bd9b364000000 0x000b9c3870000000

def z23 : W := mkw 0x04010d0036228c1c 0x12401f007e009c0c

def z24 : W := mkw 0x8415af5ebebbbefd 0xffffffffffffffff

def z25 : W := mkw 0x0000000000000000 0xdff060c18180e38f

def z26 : W := mkw 0x006850a140000000 0x07787cf9f0000000

def z27 : W := mkw 0x0b57abf7ec000000 0x014783fffe000000

def z28 : W := mkw 0x0000841a10318228 0x37cf9c3e707f827c

def z29 : W := mkw 0x21968056008d00e0 0x20078006000f0070

def z30 : W := mkw 0x0400040812338e3c 0x30800000007f9e7c

def z31 : W := mkw 0x0b7ffbf7ec8800c0 0x67ffffffff8803f0

def z32 : W := mkw 0x12817f0001eef800 0x02807f0001fffc00

def z33 : W := mkw 0x33bffffe01fffbe0 0x67bffffe01fffff0

def z34 : W := mkw 0xa1bea2fe8bdd37f5 0xffffe3ff8fffffff

def z35 : W := mkw 0x1bbfff56adeef800 0x06bfff060ffffc00

def z36 : W := mkw 0x004000a95010030a 0xd94000f9f000038f

def z37 : W := mkw 0x21fe80ff51dd03ea 0xfdff80fff1ff03ff

def z38 : W := mkw 0x0b7ffbffed500300 0x47fffffffff00380

def z39 : W := mkw 0x8b7ffbf7ee8834d5 0xffffffffff88ffff

def z40 : W := mkw 0x023f7b0000000000 0x063fff0000000000

def z41 : W := mkw 0x023f7b4488000000 0x077fffc78e000000

def z42 : W := mkw 0x2196805e01dd03e0 0x6087800601ff03f0

def z43 : W := mkw 0x12be720001cc7000 0x0030600001806000

def z44 : W := mkw 0x0a7f7b01ec000000 0x067fff01fe000000

def z45 : W := mkw 0x0040500140004002 0x8800600180006003

def z46 : W := mkw 0x8000040813f8f7df 0xf880000001f8ffff

def z47 : W := mkw 0x807c76eddbf8f7df 0xfffc7ffffff8ffff

def z48 : W := mkw 0x094080f7ec000000 0x014000fffe000000

def z49 : W := mkw 0x1080040001eef800 0x0080000001fffc00

def z50 : W := mkw 0x1601ff1a3633fe3c 0x37cfff3e7e7ffe7c

def z51 : W := mkw 0x002800a001400100 0x403000c001800180

def z52 : W := mkw 0x0a417b01ec000000 0x02407f01fe000000

def z53 : W := mkw 0x040000081211063c 0x300000000000027c

def z54 : W := mkw 0x0000000800110220 0x20800000007f0270

def z55 : W := mkw 0x12017f000022f800 0x068fff00007ffc00

def z56 : W := mkw 0x80142244888830c1 0xc83060c181806183

def z57 : W := mkw 0x92bf7f4489eef8c1 0xcebfffc181fffd83

def z58 : W := mkw 0x002854081170c30a 0xdeb87c0001f0e38f

def z59 : W := mkw 0x21be84fe11fd83e8 0x77ff9cfe71ff83fc

def z60 : W := mkw 0x000004081170c30a 0xd880000001f0e38f

def z61 : W := mkw 0x002800a801500300 0x45b800f801f00380

def z62 : W := mkw 0x2bfffbffeddd03e0 0x67ffffffffff03f0

def z63 : W := mkw 0x0000040000208000 0x06881c0000708000

def z64 : W := mkw 0x25ab8dba37778f3c 0x37cf9f3e7e7f9e7c

def z65 : W := mkw 0x0014224488000000 0x003060c180000000

def z66 : W := mkw 0x16bfff1a37fffe3c 0x37ffff3e7ffffe7c

def z67 : W := mkw 0x004054095030c20a 0x9fc87c39f070e20f

def z68 : W := mkw 0x21fed0ff41dd03e0 0x67fffcfff1ff03f0

def z69 : W := mkw 0x002804a811708308 0x57f81cf871f0838c

def z70 : W := mkw 0x04018d1a36338e3c 0x33401f3e7e009e7c

def z71 : W := mkw 0x00bf0d0001ee8800 0x06bf9f0001ff9c00

def z72 : W := mkw 0x00152f0000aab800 0x06bfff0001fffc00

def z73 : W := mkw 0x8014a25e8a9936f5 0xffffe3ff8fffffff

def z74 : W := mkw 0x0a697fa9fd70c30a 0xdff87ff9fff0e38f

def z75 : W := mkw 0x0b6bd9b364000000 0x074f9f3e7e000000

def z76 : W := mkw 0x063fff1a36338e3c 0x37ffff3e7e7f9e7c

def z77 : W := mkw 0x094080b364000000 0x0000003870000000

def z78 : W := mkw 0x010080f600000000 0x010000fe00000000

def z79 : W := mkw 0x0001891a24110220 0x27cf9f3e7e7f0270

def z80 : W := mkw 0x2168d4ff5171c3ea 0xfff87cfff1f0e3ff

def z81 : W := mkw 0x800000448a0004d5 0xf94000c78e0003ff

def z82 : W := mkw 0x3bffffffedfffbe0 0x67fffffffffffff0

def z83 : W := mkw 0x10be040001eef800 0x04bf800001fffc00

def z84 : W := mkw 0x805422edda9837df 0xfff463ffff88ffff

def z85 : W := mkw 0x2080000801dd03e0 0x6080000001ff03f0

def z86 : W := mkw 0x0116805600000000 0x0007800600000000

def z87 : W := mkw 0x04bf8d1a37ff8e3c 0x37ff9f3e7fff9e7c

def z88 : W := mkw 0x0b7ffbf7ec883000 0x07ffffffff88fc00

def z89 : W := mkw 0x0401090026020c14 0x000003000e001c00

def z90 : W := mkw 0x807c72e5ca8834d5 0xfffc7fffff88ffff

def z91 : W := mkw 0x12ab7f000166f800 0x020bff000077fc00

def z92 : W := mkw 0x0401891226030c34 0x200783060e0f1c70

def z93 : W := mkw 0x1bfffff7edeef800 0x07fffffffffffc00

def z94 : W := mkw 0x0000000002000414 0x124003000e009c0c

def z95 : W := mkw 0x0000040810308208 0x108000000070820c

def z96 : W := mkw 0x250080fe361107fc 0x714000fe7e0003fc

def z97 : W := mkw 0x12ab5d000166c800 0x068f9f00007f9c00

def z98 : W := mkw 0x004000015000000a 0x98400001f000000f

def z99 : W := mkw 0x801422448a8834d5 0x200403060e081c70

def z100 : W := mkw 0x8415ab56ae8b3cf5 0xfff7e3c78f8fffff

def z101 : W := mkw 0x0000000000000000 0x048f8000007f0000

def z102 : W := mkw 0x12ff7fa951fefb0a 0xdffffff9f1ffff8f

def z103 : W := mkw 0x0001891224000000 0x000b9c3870000000

def z104 : W := mkw 0x0b17ab56ac000000 0x000783060e000000

def z105 : W := mkw 0x80152f448aaabcd5 0xffffffc78fffffff

def z106 : W := mkw 0x00140044008800c0 0x65b400c6018803f0

def z107 : W := mkw 0x00be000001cc0000 0x04bf800001ff0000

def z108 : W := mkw 0x0469ddbb7773cf3e 0xffffffffffffffff

def z109 : W := mkw 0x210080fe001103e0 0x610000fe000003f0

def z110 : W := mkw 0x00be801a01dd0220 0x25bf803e01ff0270

def z111 : W := mkw 0x12bf7f0003eefc14 0x37ffff060ffffe7c

def z112 : W := mkw 0x0014805e009902e0 0x65bf80fe01ff03f0

def z113 : W := mkw 0x0014224488000000 0x077463c78e000000

def z114 : W := mkw 0x0000004488000000 0x014000c78e000000

def z115 : W := mkw 0x294080ffec1103e0 0x614000fffe0003f0

def z116 : W := mkw 0x0d418dfffe338e3c 0x37cf9ffffe7f9e7c

def z117 : W := mkw 0x12972b00008e3800 0x00078300000f1c00

def z118 : W := mkw 0x25be84fe13ff8ffc 0x75bf80fe01ff9ffc

def z119 : W := mkw 0x37bffffe37fffffc 0x77fffffe7ffffffc

def z120 : W := mkw 0x022b590000000000 0x000b9c0000000000

def z121 : W := mkw 0x80142244888830c1 0xdff060c18180e38f

def z122 : W := mkw 0x0b7ffbf7ec000000 0x003bfcf9f0000000

def z123 : W := mkw 0x12ab5d000166c800 0x000b9c0000770000

def z124 : W := mkw 0xa080000803dd37f5 0xf880000001ffffff

def z125 : W := mkw 0x006850a141404102 0xc83060c181806183

def z126 : W := mkw 0x16017f003622fc1c 0x12407f007e00fc0c

def z127 : W := mkw 0x21be00e401cc01c0 0x65b400c6018803f0

def z128 : W := mkw 0x0b7ffbffec110220 0x27fffffffe7f0270

def z129 : W := mkw 0x20be000801dd03e0 0x64bf800001ff03f0

def z130 : W := mkw 0x006850a140000000 0xdff87cf9f180e38f

def z131 : W := mkw 0x80000000028834d5 0xfff060c18188ffff

def z132 : W := mkw 0x8b7ffffffff8f7df 0xfffffffffff8ffff

def z133 : W := mkw 0x0b6bd9b364000000 0x077bfcf9f0000000

def z134 : W := mkw 0x0968d4fffd70c30a 0xdff87cfffff0e38f

def z135 : W := mkw 0x0954a2f7ec000000 0x077463fffe000000

def z136 : W := mkw 0xa1be22e489cc31c1 0xc83060c181806183

def z137 : W := mkw 0x0d4080fffe11063c 0x314000fffe00027c

def z138 : W := mkw 0x023ffb1224000000 0x077fff3e7e000000

def z139 : W := mkw 0x04158d5e36bb8efc 0x77ff9ffe7fff9ffc

def z140 : W := mkw 0x0b7ffffffd70c30a 0xdffffffffff0e38f

def z141 : W := mkw 0x0000040810308208 0x00081c3870700000

def z142 : W := mkw 0x2bfffffffdfdc3ea 0xffffffffffffe3ff

def z143 : W := mkw 0x21aa80ba01550320 0x000b803800770000

def z144 : W := mkw 0x04018d1a34338a28 0x000b9c3870770000

def z145 : W := mkw 0x92157f448aaafcd5 0xfff47fc78f88ffff

def z146 : W := mkw 0x094080fffc10030a 0xd94000fffe00038f

def z147 : W := mkw 0x21bea2fe89dd03e0 0x67ffe3ff8fff03f0

def z148 : W := mkw 0x23bffbfe01dd03e0 0x67bffffe01ff03f0

def z149 : W := mkw 0x004054015020c00a 0x9a407c01f000e00f

def z150 : W := mkw 0x8415af5ebebbbefd 0x37cf9f3e7e7f9e7c

def z151 : W := mkw 0x0015ab56ac000000 0x077ffffffe000000

def z152 : W := mkw 0x92bf7f448beefcd5 0x26bfff060ffffc70

def z153 : W := mkw 0x12697fa95172fb0a 0xdff87ff9f1f0ff8f

def z154 : W := mkw 0x80407601da20f41f 0x9a407f01fe00fc0f

def z155 : W := mkw 0xa1be22e48bcc35d5 0xfff463c78f88ffff

def z156 : W := mkw 0x12bf7f0811fefb0a 0xdebfff0001ffff8f

def z157 : W := mkw 0x12bf7f0001eef800 0x000f9f00007f1c00

def z158 : W := mkw 0x0a407201c8000000 0x0000600180000000

def z159 : W := mkw 0x0014220000883000 0x06b463000188fc00

def z160 : W := mkw 0x04018d1a34338a28 0x068f9f38707f9c00

def z161 : W := mkw 0x0b03891224000000 0x0003800000000000

def z162 : W := mkw 0x80000044880000c1 0xc80000c180000183

def z163 : W := mkw 0x894080f7ee0004d5 0xf94000fffe0003ff

def z164 : W := mkw 0x0000040810308208 0x17c81c387070820c

def z165 : W := mkw 0x013e80f600000000 0x053f80fe00000000

def z166 : W := mkw 0x027f7ba140000000 0x077ffff9f0000000

def z167 : W := mkw 0x003c00ec01d803c0 0x65bc00fe01f803f0

def z168 : W := mkw 0x04695da97772cf1e 0xdff87ff9fff0ff8f

def z169 : W := mkw 0x909426448beefcd5 0xfff463c78fffffff

def z170 : W := mkw 0x02172b0000000000 0x0007830000000000

def z171 : W := mkw 0x8400040812bbbefd 0xf880000001ffffff

def z172 : W := mkw 0x12be720001cc7000 0x04bfe00001ff6000

def z173 : W := mkw 0x800022008a003415 0x000003000e001c00

def z174 : W := mkw 0x004054015020c00a 0x00001c0070000000

def z175 : W := mkw 0x00140044028804d4 0x77f403c60f889ffc

def z176 : W := mkw 0x006854a14160c000 0x07f87cf9f1f0e000

def z177 : W := mkw 0x0000000000000000 0xd94000c18000038f

def z178 : W := mkw 0x800000008a000415 0x984000018e00000f

def z179 : W := mkw 0x04018d1a36338e3c 0x124b9f387e779c0c

def z180 : W := mkw 0x1200720000007000 0x0000600000006000

def z181 : W := mkw 0x0000801a02110634 0x37cf833e0e7f9e7c

def z182 : W := mkw 0x801422448a8834d5 0x37c403060e089e7c

def z183 : W := mkw 0x8414264c9abbbefd 0xfff463c78fffffff

def z184 : W := mkw 0xa1bea2fe89dd33e1 0xedbfe0ff81ff63f3

def z185 : W := mkw 0x04010d0836338e3c 0x32c01f007e7f9e7c

def z186 : W := mkw 0x0401891224030820 0x0003800000070000

def z187 : W := mkw 0x33bef2fe01dd73e0 0x65bfe0fe01ff63f0

def z188 : W := mkw 0x20000008001103e0 0x60000000000003f0

def z189 : W := mkw 0x0b7ffbfffc10030a 0xdf7ffffffe00038f

def z190 : W := mkw 0x04010d0836328e1c 0x17c81f387e709e0c

def z191 : W := mkw 0x0000801a00110220 0x2100003e00000270

def z192 : W := mkw 0x80000000028834d5 0xf88000000188ffff

def z193 : W := mkw 0x12bf7f000166c800 0x063fff0000770000

def z194 : W := mkw 0x0bfffbf7edcc0000 0x07ffffffffff0000

def z195 : W := mkw 0x21bea2fe01dd33e0 0x67bfe3fe01fffff0

def z196 : W := mkw 0x0b7ffbf7ec000000 0x000f9f3e7e000000

def z197 : W := mkw 0x33bf7fe401eef9c0 0x46bfffc001fffd80

def z198 : W := mkw 0x04018d1a34338a28 0x258f9c3e707f0270

def z199 : W := mkw 0x0468d4bb7771c73e 0xfff87cfffff0e3ff

def z200 : W := mkw 0x29fe80ffeddd03e0 0x65ff80ffffff03f0

def z201 : W := mkw 0x92bf7f0003eefcd5 0xfebfff0001ffffff

def z202 : W := mkw 0x00295d000162c800 0x06bfff0001fffc00

def z203 : W := mkw 0x006854a95170c30a 0x00081c3870700000

def z204 : W := mkw 0x006854015160c00a 0x9ef87c01f1f0e00f

def z205 : W := mkw 0x92bf7f448beefcd5 0xffffffc78fffffff

def z206 : W := mkw 0x004000a140000000 0x014000f9f0000000

def z207 : W := mkw 0x0000801a00110220 0x000b803800770000

def z208 : W := mkw 0x80142244888830c1 0xedb460c7818863f3

def z209 : W := mkw 0x3080040801fffbe0 0x6080000001fffff0

def z210 : W := mkw 0x33bfff5601eff8e0 0x26bfff0601fffc70

def z211 : W := mkw 0x023e720000000000 0x0030600000000000

def z212 : W := mkw 0x006850a140000000 0x003060c180000000

def z213 : W := mkw 0x12aa500001444000 0x0000000000000000

def z214 : W := mkw 0x0068d4bb5171c32a 0xfffffcfff1ffe3ff

def z215 : W := mkw 0x84012f00be22bc1d 0x9a407f01fe00fc0f

def z216 : W := mkw 0x044080bb7611073e 0xf94000fffe0003ff

def z217 : W := mkw 0x04018d1a36338e3c 0x200f9f3e7e7f1c70

def z218 : W := mkw 0x0b16224488000000 0x0000000000000000

def z219 : W := mkw 0x25ffddff77ffcffe 0xffffffffffffffff

def z220 : W := mkw 0x12bf2b0001ce3800 0x04bf830001ff1c00

def z221 : W := mkw 0x12bf7f0001eef800 0xdfffffc181ffff8f

def z222 : W := mkw 0x0b17ab56ac000000 0x0777e3c78e000000

def z223 : W := mkw 0x0b7ffffffd70c30a 0x077ffffffe700000

def z224 : W := mkw 0x006854a950308208 0x17f87cf9f070820c

def z225 : W := mkw 0x0000000000000000 0x9a4060018000e00f

def z226 : W := mkw 0x0000040000228800 0x00800000007f9c00

def z227 : W := mkw 0x801422448a8834d5 0x26b463060f88fc70

def z228 : W := mkw 0x2bfffbf7ec8d00e0 0x277ffffffe0f0070

def z229 : W := mkw 0x0001891226000414 0x37cf9f3e7e089e7c

def z230 : W := mkw 0x12bf7f0001eef800 0x02307f000180fc00

def z231 : W := mkw 0x2080801a01dd03e0 0x658f803e01ff03f0

def z232 : W := mkw 0x0000000000000000 0x0000000000000000

def z233 : W := mkw 0x12962200008c3000 0x0000000000000000

def z234 : W := mkw 0x12ff7fa141eef800 0x07fffff9f1fffc00

def z235 : W := mkw 0x0f7ffffffe338e3c 0x37fffffffe7f9e7c

def z236 : W := mkw 0x8415ab56ae8b3cf5 0x200783060e0f1c70

def z237 : W := mkw 0x00be220001cc3000 0x06bfe30001fffc00

def z238 : W := mkw 0xa10080fe8a1107f5 0xf94000ff8e0003ff

def z239 : W := mkw 0x8b7ffbf7ee003415 0x9f7ffffffe00fc0f

def z240 : W := mkw 0x0000801224000000 0x0140003e7e000000

def z241 : W := mkw 0x218080fe01dd03e0 0x618000fe01ff03f0

def z242 : W := mkw 0x0400040812338e3c 0x37c403060e7f9e7c

def z243 : W := mkw 0x21be80fe01dd03e0 0x403b80f801f70180

def z244 : W := mkw 0x1080040811fefb0a 0xd880000001ffff8f

def z245 : W := mkw 0x0000000000000000 0x074403060e000000

def z246 : W := mkw 0x00be000001cc0000 0x0030000001800000

def z247 : W := mkw 0x04018d1a36338e3c 0x308b9c38707f9e7c

def z248 : W := mkw 0x8b7ffbf7ec8830c1 0xcf7fffffff806183

def z249 : W := mkw 0x0000000800100200 0x0588003800700200

def z250 : W := mkw 0x80000000028834d5 0xffc403060f88ffff

def z251 : W := mkw 0x0000000000000000 0x07481c3870000000

def z252 : W := mkw 0x0b7ffbf7ed404102 0xcf7fffffff806183

def z253 : W := mkw 0x12972f0001eef800 0x0087830001fffc00

def z254 : W := mkw 0x80142244888830c1 0xcf7463c78f806183

def z255 : W := mkw 0x006850a95150430a 0xd97060f9f180638f

def z256 : W := mkw 0x21fe50e541cc41c2 0xc83060c181806183

def z257 : W := mkw 0x10810d0001eef800 0x068f9f0001fffc00

def z258 : W := mkw 0x96bfff5ebffffefd 0xffffffffffffffff

def z259 : W := mkw 0x801422448a003415 0x9f7463c78e00fc0f

def z260 : W := mkw 0x12bf7f4401eef8c0 0x67bfffc601fffff0

def z261 : W := mkw 0x0028500000000000 0x06387c0000000000

def z262 : W := mkw 0x801422448a8834d5 0x277463c78e081c70

def z263 : W := mkw 0x12972b00008e3800 0x06b7e300018ffc00

def z264 : W := mkw 0x12ab5d000166c800 0x06bbfc0001f7e000

def z265 : W := mkw 0x04018d1a34338a28 0x074f9f3e7e770000

def z266 : W := mkw 0x33bfffba01fffb20 0x06bfff3801fffc00

def z267 : W := mkw 0x017ed4ff5170c30a 0xdffffcfff1f0e38f

def z268 : W := mkw 0x1094260001eef800 0x06b4630001fffc00

def z269 : W := mkw 0x0b7f7be5c8000000 0x063fffc180000000

def z270 : W := mkw 0x002854000160c000 0xdff87cc181f0e38f

def z271 : W := mkw 0x0b6bddbb7570c30a 0x000b9c3870700000

def z272 : W := mkw 0x023f7b0000883000 0x06bfff000188fc00

def z273 : W := mkw 0x12bf7fa801fefb00 0x47bffff801ffff80

def z274 : W := mkw 0x006854a14160c102 0xceb87cc181f0e183

def z275 : W := mkw 0x33be72e401cc71c0 0x403060c001806180

def z276 : W := mkw 0x0069ddbb7570c30a 0xdffffffffff0e38f

def z277 : W := mkw 0x000054000020c000 0x02007c000000e000

def z278 : W := mkw 0x04018d1a34338a28 0x17cb9c387077820c

def z279 : W := mkw 0x00010d0000228800 0x02001f0000009c00

def z280 : W := mkw 0x12bf7f4489eef800 0x07ffffc78ffffc00

def z281 : W := mkw 0x25978d5e36bf8efc 0x37cf9f3e7e7f9e7c

def z282 : W := mkw 0x92017f008a22fc15 0x9a407f018e00fc0f

def z283 : W := mkw 0x2182801200050020 0x0003800000070000

def z284 : W := mkw 0x0400841a12338e3c 0x358f803e007f9e7c

def z285 : W := mkw 0x00be004401cc00c0 0x65bf80c601ff03f0

def z286 : W := mkw 0x12be760001eef800 0x00b0600001fffc00

def z287 : W := mkw 0x0b7ef2f7ec000000 0x017060fffe000000

def z288 : W := mkw 0x84018d5ebe338efd 0xffcf9ffffe7f9fff

def z289 : W := mkw 0x0e41ff1bfe338e3c 0x37cfff3ffe7f9e7c

def z290 : W := mkw 0x806854a953f8f7df 0xfff87cf9f1f8ffff

def z291 : W := mkw 0x8b7ffbf7ee8834d5 0x277ffffffe081c70

def z292 : W := mkw 0x0000000002000414 0xfff463c78f88ffff

def z293 : W := mkw 0x002854000160c000 0x06b87c0001f0e000

def z294 : W := mkw 0x006850a941504302 0xcdb860f981f06383

def z295 : W := mkw 0x0b7ffffffc308208 0x17fffffffe70820c

def z296 : W := mkw 0x0b7ffbf7ec000000 0xdfffffffff80e38f

def z297 : W := mkw 0x0000801200000000 0x050f803e00000000

def z298 : W := mkw 0x21bf8dfe01ff8be0 0x67bf9ffe01ff9ff0

def z299 : W := mkw 0x1697af1a36bfbe3c 0x37cf9f3e7e7f9e7c

def z300 : W := mkw 0x00010d0002228c14 0x37cf9f060e7f9e7c

def z301 : W := mkw 0x007c54ed51f8c3ca 0xfffc7cfff1f8e3ff

def z302 : W := mkw 0x12bf5d0001eec800 0x04bf9c0001ff0000

def z303 : W := mkw 0x0000040010208008 0x12401c007000800c

def z304 : W := mkw 0x00960000008c0000 0x00078000000f0000

def z305 : W := mkw 0x023f7f0000228800 0x06bfff00007f9c00

def z306 : W := mkw 0x0b41fbf7ec000000 0x03407ffffe000000

def z307 : W := mkw 0x0f7ffff7fe228c1c 0x177ffffffe009c0c

def z308 : W := mkw 0x0400040012228c1c 0x1000000000009c0c

def z309 : W := mkw 0x213e80fe001103e0 0x653f80fe000003f0

def z310 : W := mkw 0x04018d1226238c34 0x268f9f060e7f9c70

def z311 : W := mkw 0x007c72e5c8000000 0x077c7ffffe000000

def z312 : W := mkw 0x0400000002030c34 0x20000000000f1c70

def z313 : W := mkw 0x2bebd9bb65550320 0x000b9c3870770000

def z314 : W := mkw 0x0014004400000000 0x053400c600000000

def z315 : W := mkw 0x04018d1a36338e3c 0x314b9c3e7e77027c

def z316 : W := mkw 0x0e417f01fe228c1c 0x12407f01fe009c0c

def z317 : W := mkw 0x10e854a951fefb0a 0xdff87cf9f1ffff8f

def z318 : W := mkw 0x21be805601cd00e0 0x24bf800601ff0070

def z319 : W := mkw 0x027f7fa95170c30a 0xdffffff9f1f0e38f

def z320 : W := mkw 0x12ab5d0001eef800 0x008b9c0001fffc00

def z321 : W := mkw 0x013e80f6008800c0 0x65bf80fe018803f0

def z322 : W := mkw 0x0014000000880000 0x04b4000001880000

def z323 : W := mkw 0x0001090024000000 0x02401f007e000000

def z324 : W := mkw 0x0000000000000000 0x0684030000089c00

def z325 : W := mkw 0x8b17ab56ae8834d5 0xfff7e3c78f88ffff

def z326 : W := mkw 0x0b3ffb56ac000000 0x063fff060e000000

def z327 : W := mkw 0x21bf89fe25dd03e0 0x67ff9ffe7fff03f0

def z328 : W := mkw 0x006854a95170c30a 0xd9481cf9f070038f

def z329 : W := mkw 0x80142244888830c1 0xceb463c18188fd83

def z330 : W := mkw 0x12fe76a951fcf30a 0xdff87cf9f1f0e38f

def z331 : W := mkw 0xa196a2568a8d34f5 0x200783060e0f1c70

def z332 : W := mkw 0x0000000000000000 0xd88000000180e38f

def z333 : W := mkw 0x33bfabfe01df3be0 0x65bf83fe01ff1ff0

def z334 : W := mkw 0x04018d1a36338e3c 0xffffffffffffffff

def z335 : W := mkw 0x8401af1abe33be3d 0xbfcfff3ffe7ffe7f

def z336 : W := mkw 0x0968d0f7ec000000 0x07787cfffe000000

def z337 : W := mkw 0x0028000001400000 0x04b8000001f00000

def z338 : W := mkw 0x807c76edd9f8f3cb 0xdff87cf9f1f0e38f

def z339 : W := mkw 0x21be80ba01dd0320 0x04bf803801ff0000

def z340 : W := mkw 0x20800000008d00e0 0x20000000000f0070

def z341 : W := mkw 0x004000a95010030a 0xdff060f9f180e38f

def z342 : W := mkw 0x800022008a003415 0xbfc463078e08fe7f

def z343 : W := mkw 0x21be80f601cd01e0 0x603780c6018f01f0

def z344 : W := mkw 0x2480040813ff8ffc 0x7080000001ff9ffc

def z345 : W := mkw 0x0014220000883000 0x0004030000081c00

def z346 : W := mkw 0x2bfef2ffc9dd03e0 0x65bfe0ff81ff03f0

def z347 : W := mkw 0xa1be80fe8bdd07f5 0xfdff80ff8fff03ff

def z348 : W := mkw 0x0401891a36130e3c 0x3147833e7e0f1e7c

def z349 : W := mkw 0x21be80f6008d00e0 0x253f80fe000f0070

def z350 : W := mkw 0x801422008a883415 0x9ef463018f88fc0f

def z351 : W := mkw 0x1bfffbf7ec8e3800 0x077ffffffe0f1c00

def z352 : W := mkw 0x0000000810100208 0x114000387000020c

def z353 : W := mkw 0x000004081170c30a 0xdff060c181f0e38f

def z354 : W := mkw 0x8400805ebe1106fd 0xf94000fffe0003ff

def z355 : W := mkw 0x006854a95170c30a 0x9a487c39f070e00f

def z356 : W := mkw 0x013f89f624000000 0x077f9ffe7e000000

def z357 : W := mkw 0x006850a941500300 0x47f87cf9f1f00380

def z358 : W := mkw 0x000004000160c000 0x0080000001f0e000

def z359 : W := mkw 0x040000003600041c 0x104000007e00000c

def z360 : W := mkw 0x8014264c9bf8f7df 0xfff463c78ff8ffff

def z361 : W := mkw 0x0429dd1a3773ce3c 0x37ffff3e7ffffe7c

def z362 : W := mkw 0x1bff7fe5c9eef800 0x06bfffc181fffc00

def z363 : W := mkw 0x0b6bddbb7570c30a 0xdffbfcf9f1f0e38f

def z364 : W := mkw 0x803c76448be8f4d5 0xfffc7fc78ff8ffff

def z365 : W := mkw 0x006854a95170c30a 0xd8881c3871f0e38f

def z366 : W := mkw 0x0069d9b364000000 0x077ffffffe000000

def z367 : W := mkw 0x00140044008800c0 0x2004000600080070

def z368 : W := mkw 0x0001891224000000 0x000783060e000000

def z369 : W := mkw 0x21aa80ba01550320 0x258f803e007f0270

def z370 : W := mkw 0x1ffffffffffffe3c 0x37fffffffffffe7c

def z371 : W := mkw 0x0b6bfbb3ec000000 0x024bff39fe000000

def z372 : W := mkw 0x12bf7b0001ce7800 0x0037e300018f7c00

def z373 : W := mkw 0x800000448a0004d5 0xfff060c78f80e3ff

def z374 : W := mkw 0x0b6a50a140000000 0x0000000000000000

def z375 : W := mkw 0x097e80f7ec000000 0x057f80fffe000000

def z376 : W := mkw 0x0000220088000000 0x024063018e000000

def z377 : W := mkw 0x0000000000000000 0x17c000000000820c

def z378 : W := mkw 0x84018d1a36bbbefd 0xffcf9f3e7fffffff

def z379 : W := mkw 0x21fed0ff41dd43e2 0xedbfe0ff81ff63f3

def z380 : W := mkw 0x12012b0000023800 0x0000030000001c00

def z381 : W := mkw 0x806876a9db70f71f 0xdff87ff9fff0ff8f

def z382 : W := mkw 0x0014224488000000 0xdff463c78f80e38f

def z383 : W := mkw 0x0b17ab56ac000000 0x074f9f3e7e000000

def z384 : W := mkw 0x0400841a3631863c 0x37c81c3e7e70827c

def z385 : W := mkw 0x0a697ba1ec000000 0x07787ff9fe000000

def z386 : W := mkw 0x12bf7f0001eef800 0x003bfc0001f76000

def z387 : W := mkw 0x25ab8dba35778b28 0x000b9c3870770000

def z388 : W := mkw 0x1480040813fffe3c 0x3080000001fffe7c

def z389 : W := mkw 0x92bf7f008beefc15 0x9effff018ffffc0f

def z390 : W := mkw 0x21be00e401cc01c0 0x403000c001800180

def z391 : W := mkw 0x0000000000000000 0x2584000600080270

def z392 : W := mkw 0x003e000000000000 0x043f800000000000

def z393 : W := mkw 0x21ead4bb5175c32a 0xdffbfcf9f1f7e38f

def z394 : W := mkw 0x04010d0034228808 0x00001c0070000000

def z395 : W := mkw 0x0415af5ebe338e3c 0x37fffffffe7f9e7c

def z396 : W := mkw 0x12015d000022c800 0x00001c0000000000

def z397 : W := mkw 0x0b7e76edd970c30a 0xdff87cf9f1f0e38f

def z398 : W := mkw 0x004054095170c30a 0xdac07c01f1f0e38f

def z399 : W := mkw 0x002804a81170c30a 0xddb800f801f0e38f

def z400 : W := mkw 0x004000a140000102 0xc80000c180000183

def z401 : W := mkw 0x1bfffff7ed66c800 0x077ffffffe770000

def z402 : W := mkw 0x21fed4ff51fdc3ea 0x65bf9cfe71ff03f0

def z403 : W := mkw 0x002880ba01510320 0x65bf80fe01ff03f0

def z404 : W := mkw 0xa5bfaffebfffbffd 0xffffffffffffffff

def z405 : W := mkw 0x16abdd1a3577ca28 0x000b9c3870770000

def z406 : W := mkw 0x04010d0812338e3c 0x368f9f00007f9e7c

def z407 : W := mkw 0x33bfddfe01ffcbe0 0x65bf9cfe01ff03f0

def z408 : W := mkw 0x12ff7fa141eef902 0xcebfffc181fffd83

def z409 : W := mkw 0x004004a95030830a 0xdfc81cf9f070838f

def z410 : W := mkw 0x21bed4fe01fdc3e0 0x67bffcfe01ffe3f0

def z411 : W := mkw 0x21be80fe01dd03e0 0x200f803e007f0070

def z412 : W := mkw 0x003c760001e8f000 0x06bc7f0001f8fc00

def z413 : W := mkw 0x0f7ffbfffe11063c 0x377ffffffe00027c

def z414 : W := mkw 0x16ffffbb77ffff3e 0xffffffffffffffff

def z415 : W := mkw 0x12ff7f0151eef80a 0x9effff01f1fffc0f

def z416 : W := mkw 0x006854a15160c10a 0xda707cc1f180e18f

def z417 : W := mkw 0x0400801a3611063c 0x37c4033e7e089e7c

def z418 : W := mkw 0x21aa80ba01dd03e0 0x608b803801ff03f0

def z419 : W := mkw 0x1bfffbf7edcc7000 0x077fffffff806000

def z420 : W := mkw 0x803c22ec8bd837d5 0xfffc63ff8ff8ffff

def z421 : W := mkw 0x21be80fe01dd03e0 0xffffe0ff81ffe3ff

def z422 : W := mkw 0x13bffff601eef800 0x07bffffe01fffc00

def z423 : W := mkw 0x00fe54a951fcc30a 0xdffffcf9f1ffe38f

def z424 : W := mkw 0x801422448a0004d5 0xff7463c78e0003ff

def z425 : W := mkw 0x00140044008800c0 0x403000c001800180

def z426 : W := mkw 0x21be00ec01dd03e0 0x60b000c001ff03f0

def z427 : W := mkw 0x00018d1a00338a20 0x278f9f3e007f9e70

def z428 : W := mkw 0x0000000801500300 0x4080000001f00380

def z429 : W := mkw 0x801422448a8834d5 0xf8b060c18188ffff

def z430 : W := mkw 0x92ff7feddbfeffdf 0xffffffffffffffff

def z431 : W := mkw 0x2bfffbf7edcc01c0 0x477fffffff800180

def z432 : W := mkw 0x2080000801550320 0x0000000000770000

def z433 : W := mkw 0x0b7ffff7ec228800 0x07fffffffe7f9c00

def z434 : W := mkw 0x0b7fd9f764000000 0x053f9cfe70000000

def z435 : W := mkw 0x3397ab56008f38e0 0x20078306000f1c70

def z436 : W := mkw 0x8b17ab56ae8834d5 0x200783060e081c70

def z437 : W := mkw 0x023f7f000160c000 0x06bfff0001f0e000

def z438 : W := mkw 0x21008056000100e0 0x2000000600000070

def z439 : W := mkw 0x2080040811fdc3ea 0xf880000001ffe3ff

def z440 : W := mkw 0x0b7ffbf7ec000000 0x0037e3c78e000000

def z441 : W := mkw 0x2fffffffffff8ffc 0x77ffffffffff9ffc

def z442 : W := mkw 0x12be720001cc7000 0x06b463000188fc00

def z443 : W := mkw 0x1080000001cc7000 0x0000000001806000

def z444 : W := mkw 0x013e80fe00110220 0x25bf80fe007f0270

def z445 : W := mkw 0x0b7ffbb364000000 0x063fff3870000000

def z446 : W := mkw 0x1bfffffffdfefb0a 0xdfffffffffffff8f

def z447 : W := mkw 0x013e80fe01500300 0x45bf80fe01f00380

def z448 : W := mkw 0x801422448a8834d5 0xba4463078e08fc7f

def z449 : W := mkw 0x2b7ffbffec1103e0 0x677ffffffe0003f0

def z450 : W := mkw 0x2080000001cc01c0 0x4000000001800180

def z451 : W := mkw 0x0000000002000414 0x3080000000089e7c

def z452 : W := mkw 0x00695da95172cb0a 0xdffffff9f1ffff8f

def z453 : W := mkw 0x80142244888830c1 0x0000000000000000

def z454 : W := mkw 0x9080040003eefcd5 0xf880000001ffffff

def z455 : W := mkw 0xabfffbffefdd37f5 0xffffffffffffffff

def z456 : W := mkw 0x0001090000000000 0x060f9f0000000000

def z457 : W := mkw 0x12be760001ecf000 0x06b87c0001f0e000

def z458 : W := mkw 0x00be540001ecc000 0x06bffc0001ffe000

def z459 : W := mkw 0x012a80b200000000 0x000b803800000000

def z460 : W := mkw 0x8000000002003415 0x980000000000fc0f

def z461 : W := mkw 0x210080ba00110320 0x0000003800000000

def z462 : W := mkw 0x8b7e72e5ca8834d5 0xfff463c78f88ffff

def z463 : W := mkw 0xa1be80fe03dd37f5 0xfdbf80fe01ffffff

def z464 : W := mkw 0x002800a801500300 0x0008003800700000

def z465 : W := mkw 0x8954a2f7ee8834d5 0xfff463ffff88ffff

def z466 : W := mkw 0x08400001ec000000 0x00400001fe000000

def z467 : W := mkw 0x800022008a003415 0xdff063c18f80ff8f

def z468 : W := mkw 0x8015ab56ae8834d5 0xffffffffff88ffff

def z469 : W := mkw 0x801422448a8834d5 0xda7063c18f80fd8f

def z470 : W := mkw 0x801422448a8834d5 0xf97060c78f8063ff

def z471 : W := mkw 0x094189f7ec000000 0x074f9ffffe000000

def z472 : W := mkw 0x210080fe001103e0 0x658f80fe007f03f0

def z473 : W := mkw 0x0b7f7be5ec000000 0x02707fc1fe000000

def z474 : W := mkw 0x12bfff1225eef800 0x07ffff3e7ffffc00

def z475 : W := mkw 0x006850a141404102 0x0000000000000000

def z476 : W := mkw 0x25bf89fe27df0ff4 0x65bf83fe0fff1ff0

def z477 : W := mkw 0x0b7e72e5c8000000 0x077463c78e000000

def z478 : W := mkw 0x92972b448a8e3cd5 0xfff7e3c78f8fffff

def z479 : W := mkw 0x801422448a8834d5 0x65b403c60f881ff0

def z480 : W := mkw 0x006854a95170c30a 0x17c81c387070820c

def z481 : W := mkw 0x801400448a8804d5 0xfdf400c78f8803ff

def z482 : W := mkw 0x25be80fe37dd07fc 0x75ff80fe7fff03fc

def z483 : W := mkw 0x006854a15020c00a 0x9f787cf9f000e00f

def z484 : W := mkw 0x04298dba37738f3c 0x77ff9ffe7fff9ffc

def z485 : W := mkw 0x80000000008830c1 0xc800000001806183

def z486 : W := mkw 0x12bf7b0001cc7000 0x063fff0001806000

def z487 : W := mkw 0x10800000008e3800 0x00000000000f1c00

def z488 : W := mkw 0x12bfff1a01fffa20 0x27bfff3e01fffe70

def z489 : W := mkw 0x0000000000883000 0x008000000188fc00

def z490 : W := mkw 0x20a800a801dd03e0 0x65b800f801ff03f0

def z491 : W := mkw 0x21968056008d00e0 0x65b780c6018f03f0

def z492 : W := mkw 0x0b6bd9f7ec000000 0x014b9cfffe000000

def z493 : W := mkw 0x21be80f601cc01c0 0x453f80fe01800180

def z494 : W := mkw 0x013ea2f688000000 0x077fe3ff8e000000

def z495 : W := mkw 0x2196805e009d02e0 0x258f803e007f0270

def z496 : W := mkw 0x0028500001404000 0x0030600001806000

def z497 : W := mkw 0x0401891226030c34 0x37c783060e0f9e7c

def z498 : W := mkw 0x007c76edd970c30a 0xdffc7ffffff0e38f

def z499 : W := mkw 0xa114a2fe8a9937f5 0xfff463ff8f88ffff

def z500 : W := mkw 0x0000000000000000 0xc83060c181806183

def z501 : W := mkw 0xa1bea2fe8bdd37f5 0x65bf83fe0fff1ff0

def z502 : W := mkw 0x16bfff1a35fffa28 0x06bfff3871fffc00

def z503 : W := mkw 0x25018dfe36338ffc 0x77cf9ffe7e7f9ffc

def z504 : W := mkw 0x0f7fffffff73cf3e 0xffffffffffffffff

def z505 : W := mkw 0x807c72e5c9c871c3 0xc83060c181806183

def z506 : W := mkw 0x002854081170c208 0x17f87c3871f0e20c

def z507 : W := mkw 0x0040500140000000 0x02407c01f0000000

def z508 : W := mkw 0x0000040810308208 0xdff87cf9f1f0e38f

def z509 : W := mkw 0x04018d1a3773cf3e 0xffcf9f3e7fffffff

def z510 : W := mkw 0x00010d0000228800 0x000b9c0000770000

def z511 : W := mkw 0x0014220000000000 0x0634630000000000

def z512 : W := mkw 0x00142244008830c0 0x67b463c60188fff0

def z513 : W := mkw 0x2bbfabfeaddd03e0 0x65bf83fe0fff03f0

def z514 : W := mkw 0x0b3fabf6ac000000 0x053f83fe0e000000

def z515 : W := mkw 0x804000edda1007df 0xf94000fffe0003ff

def z516 : W := mkw 0x84152f44beaabcdd 0xfff47fc7ff88ffff

def z517 : W := mkw 0x0400040812338e3c 0x37c81c38707f9e7c

def z518 : W := mkw 0x21be80fe01550320 0x053f80fe00770000

def z519 : W := mkw 0x0469ddbb76338e3c 0x37fffffffe7f9e7c

def z520 : W := mkw 0x0400040810338a28 0x0000000000770000

def z521 : W := mkw 0x0b7ffbf7ee000414 0x37fffffffe089e7c

def z522 : W := mkw 0x807c72e5cbc875d7 0xfff463c78f88ffff

def z523 : W := mkw 0x21aa80ba01550320 0x45bb80f801f70380

def z524 : W := mkw 0x8b7e72e5c88830c1 0xc83060c181806183

def z525 : W := mkw 0x0a41590164000000 0x00001c0070000000

def z526 : W := mkw 0x013e00e400000000 0x003000c000000000

def z527 : W := mkw 0x813ea2f68a8834d5 0xffffe3ff8f88ffff

def z528 : W := mkw 0x004054015020c00a 0xdff07cc1f180e38f

def z529 : W := mkw 0x0a012b00ac000000 0x000003000e000000

def z530 : W := mkw 0x02bf7b0001cc0000 0x06bfff0001ff0000

def z531 : W := mkw 0x21be00e401cc01c0 0x44bf80c001ff0180

def z532 : W := mkw 0x100004000022f800 0x000000000000fc00

def z533 : W := mkw 0x007c76a951f8f30a 0xdffc7ff9f1f8ff8f

def z534 : W := mkw 0x006854a95170c30a 0xc8387cf9f1f06183

def z535 : W := mkw 0x12972f0000aeb800 0x068f9f00007f9c00

def z536 : W := mkw 0x80000000028834d5 0x2000000000081c70

def z537 : W := mkw 0x31be84fe01fffbe0 0x65bf80fe01fffff0

def z538 : W := mkw 0x0014224488883000 0x07f463c78f88fc00

def z539 : W := mkw 0x0401891a3611063c 0x374f9f3e7e00027c

def z540 : W := mkw 0x0441dd1b7633ce3e 0xbfcfff3ffe7ffe7f

def z541 : W := mkw 0x0000000002000414 0x314000060e00027c

def z542 : W := mkw 0x0469ddbb7573cb2a 0x000b9c3870770000

def z543 : W := mkw 0x0b7e72e5c9404102 0xc83060c181806183

def z544 : W := mkw 0x006850a141404102 0xcf787cf9f1806183

def z545 : W := mkw 0x0000000000000000 0x077060c180000000

def z546 : W := mkw 0x2bfe72e5c9cc01c0 0x403060c181800180

def z547 : W := mkw 0x21960044008c00c0 0x0000000000000000

def z548 : W := mkw 0x000004001020c00a 0x980000000000e00f

def z549 : W := mkw 0x0000801200010020 0x20078006000f0070

def z550 : W := mkw 0x001422448a000414 0x37f463c78e089e7c

def z551 : W := mkw 0x053f8dfe36338e3c 0x37ff9ffe7e7f9e7c

def z552 : W := mkw 0x0014220002883414 0x37f463060f88fe7c

def z553 : W := mkw 0x14818d1a37fffe3c 0x37cf9f3e7ffffe7c

def z554 : W := mkw 0x006850a140000000 0x00081c3870000000

def z555 : W := mkw 0x1bebddb36566c800 0x000b9c3870770000

def z556 : W := mkw 0x006854a95170c30a 0xd8b060c181f0e38f

def z557 : W := mkw 0x0400801a34110228 0x0000003870000000

def z558 : W := mkw 0x0a557b45ec000000 0x07747fc7fe000000

def z559 : W := mkw 0x0b57fb57ec000000 0x0247ff07fe000000

def z560 : W := mkw 0x0080000001cc0000 0x0080000001ff0000

def z561 : W := mkw 0x040004081373cf3e 0xf880000001ffffff

def z562 : W := mkw 0x8a557b45ee8834d5 0xfff47fc7ff88ffff

def z563 : W := mkw 0x002854000160c000 0x00081c0000700000

def z564 : W := mkw 0x8000220088003001 0x8800600180006003

def z565 : W := mkw 0x21be84fe11fdc3ea 0xfdbf80fe01ffe3ff

def z566 : W := mkw 0x00aa000001440000 0x000b800000770000

def z567 : W := mkw 0x0400801a3611063c 0x35cf803e7e7f027c

def z568 : W := mkw 0x12bf7f0811fefa08 0x17ffff3871fffe0c

def z569 : W := mkw 0x12bf7b00008e3800 0x063fff00000f1c00

def z570 : W := mkw 0x21fe54ed51fcc3ca 0xdff87cf9f1f0e38f

def z571 : W := mkw 0x21be80fe01dd03e0 0x613000fe018003f0

def z572 : W := mkw 0x219680fe009d03e0 0x610780fe000f03f0

def z573 : W := mkw 0x25978956268f0cf4 0x200783060e0f1c70

def z574 : W := mkw 0x12297f000162f800 0x06b87f0001f0fc00

def z575 : W := mkw 0x800000448a0004d5 0xffc403c78e089fff

def z576 : W := mkw 0x21be80fe03dd07f4 0x77ff83fe0fff9ffc

def z577 : W := mkw 0x02017b0000000000 0x02007f0000000000

def z578 : W := mkw 0x210000e4000001c0 0x400000c000000180

def z579 : W := mkw 0x21aa00a001440100 0x0000000000000000

def z580 : W := mkw 0x32bf7f0801fffbe0 0x66bfff0001fffff0

def z581 : W := mkw 0x0b7ef2f7c8000000 0x053fe0ff80000000

def z582 : W := mkw 0x21aa80fe015503e0 0x610b80fe007703f0

def z583 : W := mkw 0x8b7ffbf7ee0004d5 0xff7ffffffe0003ff

def z584 : W := mkw 0x0b7ffff7ed60c000 0x07fffffffff0e000

def z585 : W := mkw 0x8414a25ebe9936fd 0xfff463ffff88ffff

def z586 : W := mkw 0x04010d0036228c1c 0x37c41f067e089e7c

def z587 : W := mkw 0x002800a000000000 0x053800f800000000

def z588 : W := mkw 0x212880fe015103e0 0x65b800fe01f003f0

def z589 : W := mkw 0x00be00a801dc0300 0x45bf80f801ff0380

def z590 : W := mkw 0x000004081230861c 0x37cc1f3e7e789e7c

def z591 : W := mkw 0x12157f0000aaf800 0x06b47f000188fc00

def z592 : W := mkw 0x0a41fb13ec000000 0x074fff3ffe000000

def z593 : W := mkw 0x16abdd1a3777ce3c 0x37cf9f3e7e7f9e7c

def z594 : W := mkw 0x04018d1a36338e3c 0x308783060e7f9e7c

def z595 : W := mkw 0xa1fef6ffdbfdf7ff 0xffffffffffffffff

def z596 : W := mkw 0x8014264c9ab8b6dd 0xfffc7ffffff8ffff

def z597 : W := mkw 0x0401891a26130e34 0x258f833e0e7f1e70

def z598 : W := mkw 0x0f7ffffffc338a28 0x077ffffffe770000

def z599 : W := mkw 0x80000000020004d5 0xf8000000000003ff

def z600 : W := mkw 0x16bf7f0813fffe3c 0x36bfff0001fffe7c

def z601 : W := mkw 0x2b97ab56ac8d00e0 0x200783060e0f0070

def z602 : W := mkw 0x123f7f000022f800 0x063fff000000fc00

def z603 : W := mkw 0x33ffffff51fffbea 0xfffffffff1ffffff

def z604 : W := mkw 0x006800a95150030a 0xddf800f9f1f0038f

def z605 : W := mkw 0xa094224c8bdd37f5 0xfff463c78fffffff

def z606 : W := mkw 0x046854a95373cf3e 0xfff87cf9f1ffffff

def z607 : W := mkw 0x1a417f01ec22f800 0x02407f01fe00fc00

def z608 : W := mkw 0x16bf7f0037eefc1c 0x16ffff007ffffc0c

def z609 : W := mkw 0x0f17af5ebe338e3c 0x37cf9f3e7e7f9e7c

def z610 : W := mkw 0x006850a95010030a 0xdf787cf9f000038f

def z611 : W := mkw 0x823f7b448a8834d5 0xffffffc78f88ffff

def z612 : W := mkw 0x0000000000000000 0x45b000c001800380

def z613 : W := mkw 0x2094004c01dd03e0 0x65b400c601ff03f0

def z614 : W := mkw 0x12eb5da95176cb0a 0x000b9c3870770000

def z615 : W := mkw 0x806854eddb70c7df 0xfff87cfffff0e3ff

def z616 : W := mkw 0x847dfffffffbffff 0xffffffffffffffff

def z617 : W := mkw 0x09008056ac000000 0x000000060e000000

def z618 : W := mkw 0x004004a95170c30a 0xd9c000f9f1f0e38f

def z619 : W := mkw 0x9bfffff7efeefcd5 0xffffffffffffffff

def z620 : W := mkw 0x80be22448bcc34d5 0xffffe3c78fffffff

def z621 : W := mkw 0x00018d1a34308208 0x17cf9f3e7e70820c

def z622 : W := mkw 0x800022448a0034d5 0xfb4063c78e00ffff

def z623 : W := mkw 0x25bf8dfe35ff8be8 0x65bf9cfe71ff03f0

def z624 : W := mkw 0x004054a95030c30a 0xdb407cf9f000e38f

def z625 : W := mkw 0x04415d017622cc1e 0x9a407f01fe00fc0f

def z626 : W := mkw 0x800022008a8834d5 0xfac063018f88ffff

def z627 : W := mkw 0x006854a95170c30a 0x07787cf9f0700000

def z628 : W := mkw 0x8f7ffffffebbbefd 0xffffffffffffffff

def z629 : W := mkw 0x0415af1a36bbbe3c 0x37ffff3e7ffffe7c

def z630 : W := mkw 0x92be724489cc70c1 0xc83060c181806183

def z631 : W := mkw 0x0014220000883000 0xdff463c18188ff8f

def z632 : W := mkw 0x04018d1236238c3c 0x32479f067e0f9c7c

def z633 : W := mkw 0x8a417b01ee003415 0x9a407f01fe00fc0f

def z634 : W := mkw 0x0000000000000000 0x06b060000180e000

def z635 : W := mkw 0x2bffd9ff65dd03e0 0x65bf9cfe71ff03f0

def z636 : W := mkw 0x33abddba0177cb20 0x000b9c3800770000

def z637 : W := mkw 0x211480fe009903e0 0x65b400fe018803f0

def z638 : W := mkw 0x801422448a8834d5 0xf88403060f88ffff

def z639 : W := mkw 0x1bffffb365eef800 0x06bfff3871fffc00

def z640 : W := mkw 0x1283090000060800 0x0003800000070000

def z641 : W := mkw 0x04018d1236228c1c 0x174f9f3e7e009c0c

def z642 : W := mkw 0x006854a95170c30a 0x45b81cf871f00380

def z643 : W := mkw 0x0401891226030c34 0x274f9f3e7e0f1c70

def z644 : W := mkw 0x20e854a951fdc3ea 0xfff87cf9f1ffe3ff

def z645 : W := mkw 0x1bfe72e5c9cc7000 0x003060c181806000

def z646 : W := mkw 0x0014224488000000 0x000403060e000000

def z647 : W := mkw 0x92be72448bcc74d5 0xfff463c78f88ffff

def z648 : W := mkw 0x108004000166c800 0x0000000000770000

def z649 : W := mkw 0x0000000002000414 0x200403060e081c70

def z650 : W := mkw 0x04418dbb76338f3e 0xffcf9ffffe7f9fff

def z651 : W := mkw 0x000004081170c30a 0xdfc81c3871f0e38f

def z652 : W := mkw 0x0b7ffff7fc20c00a 0x9f7ffffffe00e00f

def z653 : W := mkw 0x00000044000000c0 0x610000c6000003f0

def z654 : W := mkw 0x000000a800100300 0x410000f800000380

def z655 : W := mkw 0x00140044008800c0 0xfff460c78188e3ff

def z656 : W := mkw 0x094000e5c8000000 0x000000c180000000

def z657 : W := mkw 0x00000000008800c0 0x60800000018803f0

def z658 : W := mkw 0x92972b448a8e3cd5 0x200783060e0f1c70

def z659 : W := mkw 0x0014220000883000 0x0030600001806000

def z660 : W := mkw 0x0469ddbb7573cb2a 0xdffbfcf9f1f7e38f

def z661 : W := mkw 0x0000220000003000 0x020063000000fc00

def z662 : W := mkw 0x0a417f01fc20c00a 0x9a407f01fe00e00f

def z663 : W := mkw 0x801422448a8834d5 0xf94403c78e081fff

def z664 : W := mkw 0x0f17ab56ae030c34 0x200783060e0f1c70

def z665 : W := mkw 0x017ed0f740000000 0x077ffcfff0000000

def z666 : W := mkw 0x1697ab12268f3c34 0x200783060e0f1c70

def z667 : W := mkw 0xb3bffffe8bfffff5 0xffffffff8fffffff

def z668 : W := mkw 0x006854a95170c30a 0x06b87c3871f0e000

def z669 : W := mkw 0x000000081010030a 0xd80000000000038f

def z670 : W := mkw 0x002800a801500300 0xdff860f981f0e38f

def z671 : W := mkw 0x0469ddbb7773cf3e 0x37cf9f3e7e7f9e7c

def z672 : W := mkw 0x10a8540001eef800 0x06b87c0001fffc00

def z673 : W := mkw 0x21be00ec01dc03c0 0x45b800f801f00380

def z674 : W := mkw 0x006854a95370c71e 0xfffc7ffffff8ffff

def z675 : W := mkw 0x12977f0000aef800 0x0207ff00000ffc00

def z676 : W := mkw 0x801422448a8834d5 0xe83463c78f887df3

def z677 : W := mkw 0x12fe72a141cc7102 0xc83060c181806183

def z678 : W := mkw 0x004000a95010030a 0x0000003870000000

def z679 : W := mkw 0x12eb5da95176cb0a 0xdffbfcf9f1f7e38f

def z680 : W := mkw 0x16bfff1227effc34 0x26bfff060ffffc70

def z681 : W := mkw 0x006850a141404102 0xdff060c18180e38f

def z682 : W := mkw 0x01be80f601cc0000 0x05bf80fe01ff0000

def z683 : W := mkw 0x1b7ffff7ec22f800 0x077ffffffe00fc00

def z684 : W := mkw 0x80547645daa8f4df 0xfff47fc7ff88ffff

def z685 : W := mkw 0x800000448a8834d5 0xf9c000c78f88ffff

def z686 : W := mkw 0x0400841a36338e3c 0x31c0003e7e7f9e7c

def z687 : W := mkw 0x800000448a0004d5 0x200000060e000070

def z688 : W := mkw 0x24818d1a37ff8ffc 0x77cf9f3e7fff9ffc

def z689 : W := mkw 0x00010d0810328a08 0x17cf9f38707f9e0c

def z690 : W := mkw 0x000004081170c30a 0x0000000000700000

def z691 : W := mkw 0x00018d1224228800 0x07cf9f3e7e7f9c00

def z692 : W := mkw 0x80140044028834d5 0xfdb400c60188ffff

def z693 : W := mkw 0x00142244888800c0 0x67f463c78f8803f0

def z694 : W := mkw 0x0f6bddbb74338a28 0x000b9c3870770000

def z695 : W := mkw 0x1b97ab56ac8e3800 0x000783060e0f1c00

def z696 : W := mkw 0x2bfffbffed550320 0x077ffffffe770000

def z697 : W := mkw 0x04010d0036228c1c 0x16cf9f007e7f9c0c

def z698 : W := mkw 0x033ffbf600000000 0x073ffffe00000000

def z699 : W := mkw 0xa196a2568a8d34f5 0xfff7e3c78f8fffff

def z700 : W := mkw 0x0f6bddbb76338e3c 0x37cf9f3e7e7f9e7c

def z701 : W := mkw 0x21ead4bb5175c32a 0x000b9c3870770000

def z702 : W := mkw 0x002854a80170c300 0x47b87cf801f0e380

def z703 : W := mkw 0x12417f015022f80a 0x9a407f01f000fc0f

def z704 : W := mkw 0x214080ff501103ea 0xf94000fff00003ff

def z705 : W := mkw 0x12ff7fa951fefb0a 0x06bfff3871fffc00

def z706 : W := mkw 0x80142200028834d5 0xfeb463000188ffff

def z707 : W := mkw 0x0000801200010020 0x248f8006007f0070

def z708 : W := mkw 0x12ab5d000166c800 0x020b9f0000779c00

def z709 : W := mkw 0x801422448a8834d5 0xffffe3c78fffffff

def z710 : W := mkw 0x840004081233be3d 0xb8800000007ffe7f

def z711 : W := mkw 0x0a7f7ba1ec000000 0x077ffff9fe000000

def z712 : W := mkw 0x92fe72e5c9cc71c3 0xc83060c181806183

def z713 : W := mkw 0x0400841a3631863c 0x33401c3e7e00827c

def z714 : W := mkw 0x12972f0001eef800 0x068f9f0001fffc00

def z715 : W := mkw 0x004189b364000000 0x074f9ffffe000000

def z716 : W := mkw 0x000004081230861c 0x3080000000789e7c

def z717 : W := mkw 0x0000040000228800 0x048f8000007f9c00

def z718 : W := mkw 0x006959a164000000 0x07787ff9fe000000

def z719 : W := mkw 0x0468d0bb7751473e 0xf97060ffff8063ff

def z720 : W := mkw 0x00295d0000228800 0x06bfff00007f9c00

def z721 : W := mkw 0x21bed0fe01dd03e0 0x67bffcfe01ff03f0

def z722 : W := mkw 0x097f89f7ec000000 0x077f9ffffe000000

def z723 : W := mkw 0x2bfef2ffc9dd43e2 0xedbfe0ff81ff63f3

def z724 : W := mkw 0x92017f008a22fc15 0x02007f000e00fc00

def z725 : W := mkw 0x801422448a8834d5 0xfffc7fffff88ffff

def z726 : W := mkw 0x00be00ec01dc03c0 0x65bf80fe01ff03f0

def z727 : W := mkw 0x21be80fe25dd03e0 0x65ff80fe7fff03f0

def z728 : W := mkw 0x0b7ffbb3ec000000 0x067fff39fe000000

def z729 : W := mkw 0x0469d9b367434d36 0xe837e3c78f8f7df3

def z730 : W := mkw 0x00010d0010228808 0x16cf9f00707f9c0c

def z731 : W := mkw 0x022b5d0000228800 0x068f9f00007f9c00

def z732 : W := mkw 0x04010d0036228c1c 0x17481f387e009c0c

def z733 : W := mkw 0x12817f0001eef800 0x068fff0001fffc00

def z734 : W := mkw 0x0b7fd9f764000000 0x077f9ffe7e000000

def z735 : W := mkw 0x1bff7fe5c9eef800 0x07ffffc78ffffc00

def z736 : W := mkw 0x0400040812338e3c 0xf880000001ffffff

def z737 : W := mkw 0x12bf7f0001eef800 0x07ffff060ffffc00

def z738 : W := mkw 0x1bff7fe5edeef800 0x06ffffc1fffffc00

def z739 : W := mkw 0x80be00448bcc04d5 0xfdff80c78fff03ff

def z740 : W := mkw 0x0000801a01510320 0x658f803e01ff03f0

def z741 : W := mkw 0x92bf7f4489eef8c1 0x06bfff0001fffc00

def z742 : W := mkw 0x12bf7f0000aeb800 0x06bfff00007f9c00

def z743 : W := mkw 0x0000000000000000 0x068f8300007f9c00

def z744 : W := mkw 0x801422448a8834d5 0xfb7063c78f80ffff

def z745 : W := mkw 0x0400040812338e3c 0x35840006007f9e7c

def z746 : W := mkw 0x21be80fe89dd03e0 0x65ff80ff8fff03f0

def z747 : W := mkw 0x0400801a3611063c 0x35c4003e7e08027c

def z748 : W := mkw 0x250080fe121107fc 0x710000fe000003fc

def z749 : W := mkw 0x017fd9f764000000 0x077ffffffe000000

def z750 : W := mkw 0x32bf7f0001eef9c0 0x46bfff0001fffd80

def z751 : W := mkw 0x0b7ffbf7ec000000 0x07fffffffe089c00

def z752 : W := mkw 0x12ff7fa141eef800 0xdffffff9f1ffff8f

def z753 : W := mkw 0x219680fe01dd03e0 0x618780fe01ff03f0

def z754 : W := mkw 0x0400801a3611073e 0xf940003e7e0003ff

def z755 : W := mkw 0x00010d0000228800 0x000f9f00007f1c00

def z756 : W := mkw 0x25be80fe35dd03e8 0x65bf80fe71ff03f0

def z757 : W := mkw 0x094189f7ec000000 0x014b9cfffe000000

def z758 : W := mkw 0x04018d1a36338e3c 0xbfcfff3ffe7ffe7f

def z759 : W := mkw 0x04010d0036228c1c 0x00001f007e001c00

def z760 : W := mkw 0x0b6bd9b364000000 0x024b9f387e000000

def z761 : W := mkw 0x0b7ffbf7ed404102 0x077ffffffe000000

def z762 : W := mkw 0x20be000001cd00e0 0x24bf800001ff0070

def z763 : W := mkw 0x0000801a00110220 0x200f803e007f0070

def z764 : W := mkw 0x21be00ec01dd03e0 0x64bf80c001ff03f0

def z765 : W := mkw 0x80152f4488aab8c1 0xcebfffc181fffd83

def z766 : W := mkw 0x0b55fbf7ec000000 0x07747ffffe000000

def z767 : W := mkw 0x2bfffbf7edcd01e0 0x677fffffff8f01f0

def z768 : W := mkw 0x006854a15160c10a 0xdf787cf9f180e18f

def z769 : W := mkw 0x21be80f601cd01e0 0x64bf80c601ff01f0

def z770 : W := mkw 0x3bfef2ffc9dd73e0 0x65bfe0ff81ff63f0

def z771 : W := mkw 0x04018d1236228c1c 0x13401f3e7e009c0c

def z772 : W := mkw 0x04018d1a36338e3c 0x314f9f3e7e7f1e7c

def z773 : W := mkw 0x2094805e01dd03e0 0x65bf80fe01ff03f0

def z774 : W := mkw 0x2080000801dd03e0 0x648f800001ff03f0

def z775 : W := mkw 0x12ea54a95174c30a 0xdff87cf9f1f0e38f

def z776 : W := mkw 0x8b6bd9b3668834d5 0xf88b9c387188ffff

def z777 : W := mkw 0x21fe80ff41dd03e0 0x65ff80fff1ff03f0

def z778 : W := mkw 0x02172f0000228800 0x068f9f00007f9c00

def z779 : W := mkw 0x3bfffbf7ec8f38e0 0x277ffffffe0f1c70

def z780 : W := mkw 0x0a417ba1ec000000 0x03407ff9fe000000

def z781 : W := mkw 0x19c084f7edeef800 0x01c000fffffffc00

def z782 : W := mkw 0x0e417f01fe22cc1e 0x9a407f01fe00fc0f

def z783 : W := mkw 0x00140044008800c0 0x65bf80c601ff03f0

def z784 : W := mkw 0x21fed0ff41dd43e2 0x65bf80fe01ff03f0

def z785 : W := mkw 0x094080ffec110220 0x25cf80fffe7f0270

def z786 : W := mkw 0x8b7ffbf7ec8830c1 0xefffffffff8863f3

def z787 : W := mkw 0x006854a14160c000 0xdff87cf9f1f0e38f

def z788 : W := mkw 0x0b7ffbf7ec000102 0xcf7ffffffe000183

def z789 : W := mkw 0x21be80fe01dd03e0 0x67ffe0ff81ff03f0

def z790 : W := mkw 0x027f7be5c8000000 0x077ffffffe000000

def z791 : W := mkw 0x8014a25e889932e1 0xedbfe0ff81ff63f3

def z792 : W := mkw 0x13bf7fe401eef800 0x06bfffc001fffc00

def z793 : W := mkw 0x92bf7f4489eef8c1 0xefbfffc781fffff3

def z794 : W := mkw 0x12972f0001eef800 0x00078300007f1c00

def z795 : W := mkw 0x097cf2f7ec000000 0x077c7ffffe000000

def z796 : W := mkw 0x004004a95030830a 0xdff87cf9f1f0e38f

def z797 : W := mkw 0x8415af5ebcbbbae9 0xc83bfcf9f1f76183

def z798 : W := mkw 0x1aff7fa1edeef800 0x07fffff9fffffc00

def z799 : W := mkw 0x027ffbb364000000 0x077ffffffe000000

def z800 : W := mkw 0x04018d1a36338e3c 0x324f9f3e7e7f9c7c

def z801 : W := mkw 0x16bf7f0035eef808 0x06bfff0071fffc00

def z802 : W := mkw 0x1aff7f0165eef800 0x06bfff0071fffc00

def z803 : W := mkw 0x12bf7f0011eef808 0x16ffff0071fffc0c

def z804 : W := mkw 0x12bef21a01dd7220 0x25bfe03e01ff6270

def z805 : W := mkw 0x8b7ffbf7ec003001 0x8f7ffffffe006003

def z806 : W := mkw 0x00290d0001628800 0x06bf9f0001ff9c00

def z807 : W := mkw 0x0b7ef2f7ec000000 0x07787cfffe000000

def z808 : W := mkw 0x002854081170c208 0xdff87cf9f1f0e38f

def z809 : W := mkw 0xa10080fe021107f5 0xf90000fe000003ff

def z810 : W := mkw 0x022bd91224000000 0x074f9f3e7e000000

def z811 : W := mkw 0x20a880ba01dd03e0 0x65bf80fe01ff03f0

def z812 : W := mkw 0x006854a95172cb0a 0xdff87cf9f1ffff8f

def z813 : W := mkw 0x0000000000000000 0x258f8006007f0270

def z814 : W := mkw 0x04152f0036aabc1c 0x16f47f007f88fc0c

def z815 : W := mkw 0x12157f0000aaf800 0x06bfff0001fffc00

def z816 : W := mkw 0x33bf7fe401eef9c0 0x67bfffc601fffff0

def z817 : W := mkw 0x02bf7b0001cc3000 0x06bfff0001fffc00

def z818 : W := mkw 0x3301fffe0033fbe0 0x63007ffe0000fff0

def z819 : W := mkw 0x0000801224000000 0x07481c3e7e000000

def z820 : W := mkw 0x0001090024000000 0x07481f387e000000

def z821 : W := mkw 0x0400801a3611063c 0xf94000fffe0003ff

def z822 : W := mkw 0xa1bea2fe89dd33e1 0xefffe3ff8fff63f3

def z823 : W := mkw 0x0468d0bb7611063c 0x37787cfffe00027c

def z824 : W := mkw 0x29fed0ffeddd03e0 0x67fffcffffff03f0

def z825 : W := mkw 0x0001891224000000 0x000f9f3e7e000000

def z826 : W := mkw 0x12157f4400aaf8c0 0x67b47fc60188fff0

def z827 : W := mkw 0x12bf7f000166f800 0x063fff000077fc00

def z828 : W := mkw 0x04018d1a36338e3c 0x12401f387e009c0c

def z829 : W := mkw 0x00158956248800c0 0x67ff9ffe7f8803f0

def z830 : W := mkw 0x0b7ffbf7ec000000 0x07fffffffe7f0000

def z831 : W := mkw 0x006854a95170c30a 0xd9787cf9f1f0638f

def z832 : W := mkw 0x040004081372cf1e 0xd880000001f0ff8f

def z833 : W := mkw 0x16017f002622fc14 0x02007f000e00fc00

def z834 : W := mkw 0x00010d0002228c14 0x12401f000e009c0c

def z835 : W := mkw 0x006872a1c8000000 0x07787ff9fe000000

def z836 : W := mkw 0x0b7ffbf7ec010020 0x277ffffffe0f0070

def z837 : W := mkw 0x21bea2fe01dd33e0 0xffffe3ff81ffffff

def z838 : W := mkw 0xa1aaa2ba8b553735 0x9a4be3398e77fc0f

def z839 : W := mkw 0x0400040812338f3e 0xf8800000007f9fff

def z840 : W := mkw 0x0b7ffbf7ec020800 0x077ffffffe0f1c00

def z841 : W := mkw 0x0068d0b364000000 0x07787cfffe000000

def z842 : W := mkw 0x086850a1ec000000 0x07787cf9fe000000

def z843 : W := mkw 0x807c76eddbf8f7df 0xf8b060c181f8ffff

def z844 : W := mkw 0x2bfef2ffeddd03e0 0x65ffe0ffffff03f0

def z845 : W := mkw 0x0480040813ff8e3c 0x3080000001ff9e7c

def z846 : W := mkw 0x12ab7f000166f800 0x06bbff0001f7fc00

def z847 : W := mkw 0x0400040812338e3c 0x37c00000007f9e7c

def z848 : W := mkw 0x9480040813fffefd 0xf880000001ffffff

def z849 : W := mkw 0x2ac17b09eddd03e0 0x62c07f01ffff03f0

def z850 : W := mkw 0x148004081377ce3c 0x30800000007f9e7c

def z851 : W := mkw 0x003d7f0001eaf800 0x06bfff0001fffc00

def z852 : W := mkw 0x12ab5d000166c800 0x06bfff0001fffc00

def z853 : W := mkw 0x12830d0001eef800 0x0083800001fffc00

def z854 : W := mkw 0x12ff7fa141eef902 0xdfffffc181ffff8f

def z855 : W := mkw 0x0001891224000000 0x07cf9f3e7e7f0000

def z856 : W := mkw 0x0014264c9970c30a 0xdff463c78ff0e38f

def z857 : W := mkw 0x006854a95171c32a 0xfff87cf9f1ffe3ff

def z858 : W := mkw 0x20be801a01dd03e0 0x65bf803e01ff03f0

def z859 : W := mkw 0x0b7ffbf7ec883000 0x077ffffffe081c00

def z860 : W := mkw 0x2d4080fffe1107fc 0x714000fffe0003fc

def z861 : W := mkw 0x0b7ffbf7ec000000 0x03707ffffe000000

def z862 : W := mkw 0x00010d0000228800 0x00878300007f9c00

def z863 : W := mkw 0x04015d003622cc1c 0x12407f007e00fc0c

def z864 : W := mkw 0x0440801b7611063e 0xb940003ffe00027f

def z865 : W := mkw 0x23bef2fe01dd03e0 0x65bfe0fe01ff03f0

def z866 : W := mkw 0x003f0d0000228800 0x06bf9f00007f9c00

def z867 : W := mkw 0x00010d0000aab800 0x068f9f0001fffc00

def z868 : W := mkw 0x0b17af5ebd70c30a 0xd88783060ff0e38f

def z869 : W := mkw 0x92ab5d448b66ccd5 0xf94b9cc78e7703ff

def z870 : W := mkw 0x017ef2f7c8000000 0x077ffffffe000000

def z871 : W := mkw 0x0b7ffbf7ed404102 0xdfffffffff80e38f

def z872 : W := mkw 0x12017f000022f800 0x020bff000077fc00

def z873 : W := mkw 0x1e417f01fe22fc1c 0x12407f01fe00fc0c

def z874 : W := mkw 0x21fed0ff41dd03e0 0xfffffcfff1ffe3ff

def z875 : W := mkw 0x12bf2b0001ce3800 0x06bfe30001fffc00

def z876 : W := mkw 0x807c76eddbf8f7df 0x200c1f3e7e781c70

def z877 : W := mkw 0x2b7ffbf7ec0001c0 0x477ffffffe000180

def z878 : W := mkw 0x0d418df7fe228c1c 0x13401ffffe009c0c

def z879 : W := mkw 0x12bf7f0001eef800 0x9effff0181fffc0f

def z880 : W := mkw 0x00bf891225cc0000 0x07ff9f3e7fff0000

def z881 : W := mkw 0x1bff7fe5c9eef902 0xcebfffc181fffd83

def z882 : W := mkw 0x12015d000022c800 0x068f9f00007f9c00

def z883 : W := mkw 0x29fe80fffddd03ea 0xfdff80ffffff03ff

def z884 : W := mkw 0x16017f001222fc1c 0x12007f000000fc0c

def z885 : W := mkw 0x2196805601cd00e0 0x2087800601ff0070

def z886 : W := mkw 0x0b7ffbf7ec000000 0x17fffffffe00820c

def z887 : W := mkw 0x0b3ffb56ac000000 0x077fff3e7e000000

def z888 : W := mkw 0x10be260001eef800 0x06bfe30001fffc00

def z889 : W := mkw 0xb3bf7fe489eef9c1 0xcebfffc181fffd83

def z890 : W := mkw 0x0014220000883000 0x06bfe30001fffc00

def z891 : W := mkw 0x21be80fe01dd03e0 0xfdbf80fe01ffe3ff

def z892 : W := mkw 0x1bfffbf7ed444000 0x077ffffffe000000

def z893 : W := mkw 0x04010d0036228c1c 0x10401c007e00000c

def z894 : W := mkw 0x00010d0000228800 0x07cf9f38707f9c00

def z895 : W := mkw 0x21be80fe11dd03ea 0xfdbf80fe01ff03ff

def z896 : W := mkw 0x1297ab12248e3800 0x074f9f3e7e0f1c00

def z897 : W := mkw 0x12bf7f0011eef80a 0x9ebfff0001fffc0f

def z898 : W := mkw 0x2196805e009d02e0 0x20878006007f0270

def z899 : W := mkw 0x0001891224000000 0x07cf9f3e7e089c00

def z900 : W := mkw 0x0b7ffbf7ec000000 0x003ffffffe000000

def z901 : W := mkw 0x00010d0000228800 0x008b9c00007f9c00

def z902 : W := mkw 0x0b7ffbf7ec000000 0x07ffffffff80e000

def z903 : W := mkw 0x006854a95170c30a 0xfffc7cfff1f8e3ff

def z904 : W := mkw 0x12bf7f0089eef800 0x06ffff018ffffc00

def z905 : W := mkw 0x006850a941500300 0xdff87cf9f1f0e38f

def z906 : W := mkw 0x04018d1a36338e3c 0x30838000007f9e7c

def z907 : W := mkw 0xb3bef2fe89dd73e1 0xedbfe0ff81ff63f3

def z908 : W := mkw 0x0400040812338e3c 0x36840300007f9e7c

def z909 : W := mkw 0x12bf2f0001eef800 0x04bf830001fffc00

def z910 : W := mkw 0x12bf7f4401eef8c0 0x26bfff0601fffc70

def z911 : W := mkw 0x0414260812bbbe3c 0x36b4630001fffe7c

def z912 : W := mkw 0x0414a25ebe11063c 0x377463fffe00027c

def z913 : W := mkw 0x12bf7f0001eef8c0 0x66bfff0001fffff0

def z914 : W := mkw 0x0400040812bbbe3c 0x3080000001fffe7c

def z915 : W := mkw 0x12bf7f0001eef800 0x00bbfc0001fffc00

def z916 : W := mkw 0x2182801a01dd03e0 0x6083800001ff03f0

def z917 : W := mkw 0x040004081371c73e 0xf880000001f0e3ff

def z918 : W := mkw 0x21be80fe01dd03e0 0x253f80fe007f0070

def z919 : W := mkw 0x16bef21a37dd763c 0x3170603e7f80627c

def z920 : W := mkw 0x9bfffbf7edcc70c1 0xcf7fffffff806183

def z921 : W := mkw 0x0000805e001102e0 0x658f80fe007f03f0

def z922 : W := mkw 0x25bf0de437ee8ddc 0x52701fc07f809d8c

def z923 : W := mkw 0x04410da976328f1e 0xdb401ff9fe009f8f

def z924 : W := mkw 0x094189f7ec000000 0x03401ffffe000000

def z925 : W := mkw 0x04010d0036228c1c 0x10001c0070009c0c

def z926 : W := mkw 0x0000801a24110220 0x25cf803e7e7f0270

def z927 : W := mkw 0x12297f000162f800 0x06bfff0001fffc00

def z928 : W := mkw 0x002989b224000000 0x077f9ffe7e000000

def z929 : W := mkw 0x0b41fbb3ec000000 0x02407f39fe000000

def z930 : W := mkw 0x929622448a8c34d5 0xfff463c78f88ffff

def z931 : W := mkw 0x0b7ffbf7ec883000 0xdfffffffff88ff8f

def z932 : W := mkw 0x0b7ef2ffc8110220 0x25bfe0ff807f0270

def z933 : W := mkw 0x92bf7f4489eef8c1 0xcfffffc78ffffd83

def z934 : W := mkw 0x0000801a00110220 0x27cf833e0e7f0270

def z935 : W := mkw 0x0001891224000000 0x03401f3e7e000000

def z936 : W := mkw 0x2080801a01550320 0x258f803e007f0270

def z937 : W := mkw 0x12ff7fe5c9eef800 0x07fffffffffffc00

def z938 : W := mkw 0x16972f0812bfbe3c 0x30878300007f9e7c

def z939 : W := mkw 0x0b7ffbf7ec000000 0x053f9ffe7e000000

def z940 : W := mkw 0x006854a95170c30a 0xdb707cf9f180e38f

def z941 : W := mkw 0x1480040812bfbe3c 0x30800000007f9e7c

def z942 : W := mkw 0x84417f01fe22fc1f 0x9a407f01fe00fc0f

def z943 : W := mkw 0x0117895624000000 0x074f9f3e7e000000

def z944 : W := mkw 0x0a7ffb13ec000000 0x077fff3ffe000000

def z945 : W := mkw 0x12972b0001ce3800 0x0087830001ff1c00

def z946 : W := mkw 0x01be80fe01dd0220 0x25bf80fe01ff0270

def z947 : W := mkw 0x00ea54a95174c30a 0xdffbfcf9f1f7e38f

def z948 : W := mkw 0x250080fe261107f4 0x610000fe0e0003f0

def z949 : W := mkw 0x21fef2ffc9dd03e0 0x67ffffffffff03f0

def z950 : W := mkw 0x0b7ffbf7ec000000 0x27fffffffe080270

def z951 : W := mkw 0x21be805e01dd03e0 0x64bf800601ff03f0

def z952 : W := mkw 0x04012f00be228c1c 0x12407f01fe009c0c

def z953 : W := mkw 0x2bfffbf7edcc01c0 0x47ffffffffff0180

def z954 : W := mkw 0x04018d1a36338e3c 0xffcf9f3e7fffffff

def z955 : W := mkw 0x21be80fe01dd03e0 0x67ff9cfe71ff03f0

def z956 : W := mkw 0x00018d1a24338a20 0x27cf9f3e7e7f9e70

def z957 : W := mkw 0x0f6bddbb7573cb2a 0x000b9c3870770000

def z958 : W := mkw 0x0b6bfbb3ec000000 0x000b9f387e000000

def z959 : W := mkw 0x2480040813778f3c 0x30800000007f9e7c

def z960 : W := mkw 0x21be80fe11dd03e8 0x75ff80fe71ff03fc

def z961 : W := mkw 0x12bf7b0001ce3800 0x06bfff0001ff1c00

def z962 : W := mkw 0x0b7ffbf7ec000000 0x063fff3e7e000000

def z963 : W := mkw 0x0000801a00110220 0x210b803e00770270

def z964 : W := mkw 0xa94080ffee1107f5 0xf94000fffe0003ff

def z965 : W := mkw 0x0015895624000000 0x077f9ffe7e000000

def z966 : W := mkw 0x8000040812b8b6dd 0xf880000001f8ffff

def z967 : W := mkw 0x0400040812338e3c 0x3000000000009e7c

def z968 : W := mkw 0x12be760001eef800 0x04bfe00001fffc00

def z969 : W := mkw 0x84010d003622bc1d 0x9a401f007e00fc0f

def z970 : W := mkw 0xa1bea2fe89dd33e1 0xffffe0ff81ffe3ff

def z971 : W := mkw 0x00be040001ee8800 0x04bf800001ff9c00

def z972 : W := mkw 0x00152f4488228800 0x07ffffc78e7f9c00

def z973 : W := mkw 0x21aa80ba015503e0 0x600b8038007703f0

def z974 : W := mkw 0x00152f0000228800 0x06bfff00007f9c00

def z975 : W := mkw 0x0400040813738f3c 0x7080000001ff9ffc

def z976 : W := mkw 0x0b7ffbf7ec8800c0 0x277ffffffe080070

def z977 : W := mkw 0x006854a95170c30a 0xdffffcf9f1ffe38f

def z978 : W := mkw 0x00012f000022b800 0x068fff00007ffc00

def z979 : W := mkw 0x0400040812338e3c 0x20000000007f1c70

def z980 : W := mkw 0x21be80fe01550320 0x25bf80fe007f0270

def z981 : W := mkw 0x0bfffbf7ed440000 0x077ffffffe770000

def z982 : W := mkw 0x0b7ffbf7ec883000 0x077fffffff806000

def z983 : W := mkw 0x2400801a361107fc 0x7140003e7e0003fc

def z984 : W := mkw 0x21fed0ff41dd03e0 0x65bfe0ff81ff03f0

def z985 : W := mkw 0x0217ab1224000000 0x074f9f3e7e000000

def z986 : W := mkw 0x0401891224030820 0x074f9f3e7e070000

def z987 : W := mkw 0x33bf7fa001eef900 0x06bfff0001fffc00

def z988 : W := mkw 0x04018d1a36338e3c 0x31401c3e7e00027c

def z989 : W := mkw 0x0b7ffbf7ec8830c0 0x67ffffffff88fff0

def z990 : W := mkw 0x1bfffbf7ec8c3000 0x077ffffffe000000

def z991 : W := mkw 0x00be760001ecf000 0x06bfff0001fffc00

def z992 : W := mkw 0x000004081370c71e 0xf880000001f8ffff

def z993 : W := mkw 0x2bfffbf7ec050020 0x077ffffffe070000

def z994 : W := mkw 0x12d72ba9509e3b0a 0xd94783f9f00f1f8f

def z995 : W := mkw 0x0400801a3611063c 0x37c0003e7e00827c

def z996 : W := mkw 0x0b17ab56ac000000 0x077ffffffe000000

def z997 : W := mkw 0x04695da176228c1c 0x17787ff9fe009c0c

def z998 : W := mkw 0x12ab5d0001eef800 0x06bbfc0001fffc00

def z999 : W := mkw 0x0c40801bfe11063c 0x3140003ffe00027c

def z1000 : W := mkw 0x04018d1a36338e3c 0x308f9f3e7e7f9e7c

def z1001 : W := mkw 0x04018d1226238c34 0x27cf9f3e7e7f9c70

def z1002 : W := mkw 0x92017f000222fc15 0x9a007f000000fc0f

def z1003 : W := mkw 0x12977f0001eef800 0x0287ff0001fffc00

def z1004 : W := mkw 0x21be80fe01dd03e0 0x603f80fe01ff01f0

def z1005 : W := mkw 0x0b7f7fe5c8228800 0x06bfffc1807f9c00

def z1006 : W := mkw 0x1bfffbf7edcc7000 0x07ffffffffff6000

def z1007 : W := mkw 0x006850a141404102 0xdff87cf9f180e38f

def z1008 : W := mkw 0x1bfffbf7edce7800 0x077fffffff8f7c00

def z1009 : W := mkw 0x12bf7f0001eef800 0x04bf9f0001ff1c00

def z1010 : W := mkw 0x0b6bfbb3ec000000 0x077bfff9fe000000

def z1011 : W := mkw 0x3bfe72e5c9cc71c0 0x403060c181806180

def z1012 : W := mkw 0x0400040812bb8efc 0x7080000001ff9ffc

def z1013 : W := mkw 0x04010d0036228c1c 0xdff07fc1ff80ff8f

def z1014 : W := mkw 0x8e417f01fe22bc1d 0x9a407f01fe00fc0f

def z1015 : W := mkw 0x00018956ac000000 0x074f9ffffe000000

def z1016 : W := mkw 0x21aa80ba01550320 0x200f803e007f0070

def z1017 : W := mkw 0x21aa80fe01dd03e0 0x618b80fe01ff03f0

def z1018 : W := mkw 0x33bf7f4401eef8c0 0x06bfff0001fffc00

def z1019 : W := mkw 0x21aa80fe015503e0 0x658f80fe007f03f0

def z1020 : W := mkw 0x12972b00008e3800 0x048f8300007f1c00

def z1021 : W := mkw 0x12bf7fa001eef800 0x07bffff801fffc00

def z1022 : W := mkw 0x0a55fb57ec000000 0x077ffffffe000000

def z1023 : W := mkw 0x0b41d9f7ec000000 0x01401cfffe000000

def z1024 : W := mkw 0x0069d9b364000000 0x074f9f3e7e000000

def z1025 : W := mkw 0x12bf7f0001eef800 0xcebfffc181fffd83

def z1026 : W := mkw 0x006850e5c8000000 0x07787cfffe000000

def z1027 : W := mkw 0x12bf7f0001eef800 0xdebfff0001ffff8f

def z1028 : W := mkw 0x21be80fe01dd03e0 0x60bb80f801ff03f0

def z1029 : W := mkw 0x12bf7f0025eef800 0x06ffff007ffffc00

def z1030 : W := mkw 0x210080fe021107f4 0x714000fe0e0003fc

def z1031 : W := mkw 0x801422448a8834d5 0xf8b463c78f88ffff

def z1032 : W := mkw 0x0400801a3611063c 0x104000387e00000c

def z1033 : W := mkw 0x210080fe001103e0 0x610b80fe007703f0

def z1034 : W := mkw 0x20be004c01dd03e0 0x65bf80c601ff03f0

def z1035 : W := mkw 0x0b6bd9b364000000 0x077ffffffe000000

def z1036 : W := mkw 0x218080fe01dd03e0 0x658f80fe01ff03f0

def z1037 : W := mkw 0x2bfef2ffc9dd03e0 0x67fffcfff1ff03f0

def z1038 : W := mkw 0x0b7e72e5c8000000 0x077c7ffffe000000

def z1039 : W := mkw 0x0041d91364000000 0x074fff3ffe000000

def z1040 : W := mkw 0x0bfffbf7edcc3000 0x07fffffffffffc00

def z1041 : W := mkw 0x8400801a361106fd 0xf940003e7e0003ff

def z1042 : W := mkw 0x12ab7f000166f800 0x000b9f0000771c00

def z1043 : W := mkw 0x0001891224000000 0x024b9f387e000000

def z1044 : W := mkw 0x0a41fb13ec000000 0x024bff39fe000000

def z1045 : W := mkw 0x04010d003622cc1e 0x9a401f007e00fc0f

def z1046 : W := mkw 0x2196805e009d02e0 0x65bf80fe01ff03f0

def z1047 : W := mkw 0x12ab5d000166c800 0x000f9f00007f1c00

def z1048 : W := mkw 0x12ff7fa141eef800 0x06bfff3871fffc00

def z1049 : W := mkw 0x12017f000222fc14 0x12407f000e00fc0c

def z1050 : W := mkw 0x00152f0000aab800 0x068f9f00007f9c00

def z1051 : W := mkw 0x21be80ba01dd0320 0x25bf803e01ff0270

def z1052 : W := mkw 0x0b7ffbf7ec8800c0 0xffffffffff88e3ff

def z1053 : W := mkw 0xa1fef2ffc9dd73e3 0xedbfe0ff81ff63f3

def z1054 : W := mkw 0x0b6a54a95170c30a 0xdff87cf9f1f0e38f

def z1055 : W := mkw 0x25be80fe37dd07fc 0x717000fe7f8003fc

def z1056 : W := mkw 0x010189f624000000 0x074f9ffe7e000000

def z1057 : W := mkw 0x04018d1a36338f3e 0xffcf9f3e7e7f9fff

def z1058 : W := mkw 0x21be80fe01dd03e0 0x60b780c601ff03f0

def z1059 : W := mkw 0x2080801a009d02e0 0x258f803e007f0270

def z1060 : W := mkw 0x0080801a01dd0220 0x258f803e01ff0270

def z1061 : W := mkw 0x0a417f01ec228800 0x06cfff01fe7f9c00

def z1062 : W := mkw 0x002880ba00110220 0x25bf80fe007f0270

def z1063 : W := mkw 0x0b6bd9f7ec000000 0x074f9ffffe000000

def z1064 : W := mkw 0x0b7fd9f7ec000000 0x057f9cfffe000000

def z1065 : W := mkw 0x0b3fabf6ac000000 0x077f9ffe7e000000

def z1066 : W := mkw 0x2182801a00150220 0x258f803e007f0270

def z1067 : W := mkw 0x16bf7f0037eefc1c 0x12707f007f80fc0c

def z1068 : W := mkw 0x9697ab56ae8f3cf5 0x200783060e0f1c70

def z1069 : W := mkw 0x0b17ab56ac000000 0x000f9f3e7e000000

def z1070 : W := mkw 0x12bf2b0001ce3800 0x000f8300007f1c00

def z1071 : W := mkw 0x0b7ffbf7ec000000 0x024fff3ffe000000

def z1072 : W := mkw 0x02017f0000228800 0x068fff00007f9c00

def z1073 : W := mkw 0x12bf7f0001eef800 0x07ffff3871fffc00

def z1074 : W := mkw 0x21be80fe01dd03e0 0x24bf803e01ff0070

def z1075 : W := mkw 0x0068d0bb40110220 0x27fffcfff07f0270

def z1076 : W := mkw 0x21bea2fe01dd33e0 0x65bf83fe01ff1ff0

def z1077 : W := mkw 0x2196805e01dd03e0 0x20078006007f0070

def z1078 : W := mkw 0x21be80f601cd00e0 0x25bf80fe01ff0070

def z1079 : W := mkw 0x2b7ffbf7ec0100e0 0x277ffffffe000070

def z1080 : W := mkw 0x21bea2fe89dd03e0 0x65bfe0ff81ff03f0

def z1081 : W := mkw 0x0b6bd9b3ec000000 0x004b9c39fe000000

def z1082 : W := mkw 0xa1be80fe01dd33e1 0xedbf80fe01ff63f3

def z1083 : W := mkw 0x013fabf6ac000000 0x077ffffffe000000

def z1084 : W := mkw 0x21be805601cd00e0 0x65bf80c601ff03f0

def z1085 : W := mkw 0x2bfffbf7ec8d00e0 0x67ffffffff8f03f0

def z1086 : W := mkw 0x21be805e01dd02e0 0x25bf803e01ff0270

def z1087 : W := mkw 0xa1be22e489cc31c1 0xcebfe3c181fffd83

def z1088 : W := mkw 0x21bea2fe89dd03e0 0xffffe3ff8fffe3ff

def z1089 : W := mkw 0x21aa80ba01dd03e0 0x658f803e01ff03f0

def z1090 : W := mkw 0x04012f003622bc1c 0x12407f007e00fc0c

def z1091 : W := mkw 0x21be80fe009d02e0 0x25bf80fe007f0270

def z1092 : W := mkw 0x0014805e00110220 0x25bf80fe007f0270

def z1093 : W := mkw 0x006854a95170c30a 0xdffc7ffffff0e38f

def z1094 : W := mkw 0x00be000801dd0220 0x24bf800001ff0270

def z1095 : W := mkw 0x12bf7f4401eef8c0 0x46bfffc001fffd80

def z1096 : W := mkw 0x01be80f601cc00c0 0x65bf80fe01ff03f0

def z1097 : W := mkw 0x800000448a0004d5 0xfff463c78f88ffff

def z1098 : W := mkw 0x0b7ffbf7ed404000 0x077fffffff806000

def z1099 : W := mkw 0x0b7ffbf7ec000000 0xdf7ffffffe00038f

def z1100 : W := mkw 0x12bf7f0001eef800 0x023bff0001f7fc00

def z1101 : W := mkw 0x1080040001eef800 0x048f800001fffc00

def z1102 : W := mkw 0x12ff7fa151eef80a 0x9ffffff9f1fffc0f

def z1103 : W := mkw 0x0b6bd9b364000000 0x000f9f3e7e000000

def z1104 : W := mkw 0x0a41fb13ec000000 0x03407f3ffe000000

def z1105 : W := mkw 0x0414805e369906fc 0x75f400fe7f8803fc

def z1106 : W := mkw 0x0b7ffbf7ec880000 0x07ffffffff880000

def z1107 : W := mkw 0x0400801a3611063c 0x2000003e7e000070

def z1108 : W := mkw 0x12bf7f0001eef800 0x003fff0001ff7c00

def z1109 : W := mkw 0x12bf7f0001eef800 0x020fff00007ffc00

def z1110 : W := mkw 0x0014a25e88110220 0x27ffe3ff8e7f0270

def z1111 : W := mkw 0x0b7ffbf7ec000000 0xcf7fffffff806183

def z1112 : W := mkw 0x00015d000022c800 0x068fff00007ffc00

def z1113 : W := mkw 0xabfef2ffc9dd33e1 0xedbfe0ff81ff63f3

def z1114 : W := mkw 0x0969d9f7ec000000 0x077ffffffe000000

def z1115 : W := mkw 0xa1bea2fe89dd33e1 0xefbfe3ff81fffff3

def z1116 : W := mkw 0x0400801a3611063c 0x300000387000027c

def z1117 : W := mkw 0x12bf7f0001eef800 0x068f9f00007f9c00

def z1118 : W := mkw 0x8b7ffbf7ec8830c1 0xdfffffffff80e38f

def z1119 : W := mkw 0x04010d0026228c14 0x02001f000e009c00

def z1120 : W := mkw 0x00bf5d0001eec800 0x06bfff0001fffc00

def z1121 : W := mkw 0x10e854a95176cb0a 0xdff87cf9f1f7e38f

def z1122 : W := mkw 0x00010d0000228800 0x278f9f06007f9e70

def z1123 : W := mkw 0x003c80fe01d903e0 0x65bf80fe01ff03f0

def z1124 : W := mkw 0x9a417f01ee22fc15 0x9a407f01fe00fc0f

def z1125 : W := mkw 0x10810d0001eef800 0x0087830001fffc00

def z1126 : W := mkw 0x033ffbf624000000 0x077ffffe7e000000

def z1127 : W := mkw 0x29fe80ff65dd03e0 0x65bf80fe71ff03f0

def z1128 : W := mkw 0x8015ab56ac8830c1 0xcf7fffffff806183

def z1129 : W := mkw 0x10bf0d0001eef800 0x06bf9f0001fffc00

def z1130 : W := mkw 0x21aa80ba01550320 0x210b803e00770270

def z1131 : W := mkw 0x8400040812bbbefd 0x30800000007f9e7c

def z1132 : W := mkw 0x0b57fb57ec000000 0x074fff3ffe000000

def z1133 : W := mkw 0x8400040812338efd 0xf8800000007f9fff

def z1134 : W := mkw 0x8400801abe11063d 0xb940003ffe00027f

def z1135 : W := mkw 0x00be004401cc00c0 0x24bf800601ff0070

def z1136 : W := mkw 0x0400040812338e3c 0x1000000000779c0c

def z1137 : W := mkw 0x0b7ffbf7ec0000c0 0x677ffffffe0003f0

def z1138 : W := mkw 0x10a95d0001eef800 0x06bfff0001fffc00

def z1139 : W := mkw 0x21d6d45750adc0ea 0xba47fc07f00fe07f

def z1140 : W := mkw 0x04010d0036228c1c 0x9a407f01fe00fc0f

def z1141 : W := mkw 0x0000801a00110220 0xffffe0ff81ffe3ff

def z1142 : W := mkw 0x002880ba01510320 0x258f803e007f0270

def z1143 : W := mkw 0x0b7ffbf7ec000000 0x014f9ffffe000000

def z1144 : W := mkw 0x002804a811708308 0xdff87cf9f1f0e38f

def z1145 : W := mkw 0x21ea54a95174c30a 0xdff87cf9f1f0e38f

def z1146 : W := mkw 0x21be80fe01dd03e0 0x610f80fe007f03f0

def z1147 : W := mkw 0x8b7ffbf7ec8830c1 0xcfffffffff88fd83

def z1148 : W := mkw 0x0b6bd9b364000000 0x014b9c3e7e000000

def z1149 : W := mkw 0x12bf2f0001eeb800 0x06bf9f0001ff9c00

def z1150 : W := mkw 0x0000801a00110220 0x208b8038007f0270

def z1151 : W := mkw 0x006850a140000000 0x077c7ffffe000000

def z1152 : W := mkw 0x250080ba3611073c 0x3140003e7e00027c

def z1153 : W := mkw 0x0d4080fffe11073e 0xf94000fffe0003ff

def z1154 : W := mkw 0x1bfffbf7ec8e3800 0x07ffffffff8ffc00

def z1155 : W := mkw 0x21be80fe01dd03e0 0x67ff83fe0fff03f0

def z1156 : W := mkw 0x12ab5d000166c800 0x008b9c00007f9c00

def z1157 : W := mkw 0x12bf7f0001eef800 0x27bfff0601fffe70

def z1158 : W := mkw 0x12bf7fa001eef900 0x46bfffc001fffd80

def z1159 : W := mkw 0x00aa801a01550220 0x258f803e007f0270

def z1160 : W := mkw 0x12bf7f4489eef800 0x06bfff060ffffc00

def z1161 : W := mkw 0x84012f00be22bc1d 0x12401f007e009c0c

def z1162 : W := mkw 0x2196805e01dd03e0 0x658f803e01ff03f0

def z1163 : W := mkw 0xa14080ffda1107ff 0xf94000fffe0003ff

def z1164 : W := mkw 0x21be80fe01dd03e0 0x67bf83fe01ff9ff0

def z1165 : W := mkw 0x12ab5d0001eef800 0x000b9c00007f1c00

def z1166 : W := mkw 0x0f7e76edda338e3c 0x30b060c1807f9e7c

def z1167 : W := mkw 0x00be80ba01dd0320 0x65bf80fe01ff03f0

def z1168 : W := mkw 0x844080fffe1107ff 0xf94000fffe0003ff

def z1169 : W := mkw 0x12ff7fa141eef800 0x06bfffc181fffc00

def z1170 : W := mkw 0x219680fe009d03e0 0x658f80fe007f03f0

def z1171 : W := mkw 0x00010d000162c800 0x068f9f0001fffc00

def z1172 : W := mkw 0x12972f0001eef800 0x06b7e30001fffc00

def z1173 : W := mkw 0x00810d0001ee8800 0x068f9f0001ff9c00

def z1174 : W := mkw 0x21be80fe01dd03e0 0xfdff80ff81ff03ff

def z1175 : W := mkw 0x04018d1a36338e3c 0xffcf9ffffe7f9fff

def z1176 : W := mkw 0x2480040812bf8efc 0x30800000007f9e7c

def z1177 : W := mkw 0x12bf7f4489eef800 0x06bfffc181fffc00

def z1178 : W := mkw 0x0b7ffbb364000000 0x077fff3e7e000000

def z1179 : W := mkw 0x12bffb1225cc7000 0x077fff3e7f806000

def z1180 : W := mkw 0x006854a95170c30a 0xda787cf9f1f0e18f

def z1181 : W := mkw 0x2480040813ffcffe 0xf880000001ffffff

def z1182 : W := mkw 0x0b57abf7ec000000 0x074f9ffffe000000

def z1183 : W := mkw 0x0b6bd9f7ec000000 0x077bfcfffe000000

def z1184 : W := mkw 0x0bfffbf7edcc00c0 0x67ffffffffff03f0

def z1185 : W := mkw 0x04018d1a36338e3c 0x37ffff3e7ffffe7c

def z1186 : W := mkw 0x0a7d7be5ec000000 0x077c7ffffe000000

def z1187 : W := mkw 0x14010d003622fc1c 0x12401f007e00fc0c

def z1188 : W := mkw 0x0029d91224000000 0x077fff3e7e000000

def z1189 : W := mkw 0x0400040812338e3c 0x300000000077027c

def z1190 : W := mkw 0x12bf7f0001eef800 0x07ffffc181fffc00

def z1191 : W := mkw 0x806850a1428834d5 0xfff87cf9f188ffff

def z1192 : W := mkw 0x0000000000000000 0x074c1f3e7e000000

def z1193 : W := mkw 0x12bf7f0001eef800 0x17ffff0001fffe0c

def z1194 : W := mkw 0x0c410d01fe228c1c 0x12401f01fe009c0c

def z1195 : W := mkw 0x2500805e361106fc 0x3140003e7e00027c

def z1196 : W := mkw 0x1bfffbf7edce3800 0x07ffffffffff1c00

def z1197 : W := mkw 0x0b7ffbf7ec000000 0x074f9f3e7e000000

def z1198 : W := mkw 0x21be80fe01dd43e2 0xedbf80fe01ff63f3

def z1199 : W := mkw 0x2196805e01dd03e0 0x65b780c601ff03f0

def z1200 : W := mkw 0x12bf7f4401eef8c0 0xffffffc781ffffff

def z1201 : W := mkw 0x00150d4400aa88c0 0x67bf9fc601ff9ff0

def z1202 : W := mkw 0x8b7ffbf7ec0000c1 0xcf7ffffffe000183

def z1203 : W := mkw 0x0000801a10110228 0x35cf803e707f027c

def z1204 : W := mkw 0x8d4080fffe1106fd 0xf94000fffe0003ff

def z1205 : W := mkw 0x0000841a1231863c 0x37cf9f3e7e7f9e7c

def z1206 : W := mkw 0x2bfffbf7edcd00e0 0x27ffffffffff0070

def z1207 : W := mkw 0x0a697ba1ec000000 0x02487f39fe000000

def z1208 : W := mkw 0x2196805e009d02e0 0x200f803e007f0070

def z1209 : W := mkw 0x04415d0176228c1c 0x12407f01fe009c0c

def z1210 : W := mkw 0x21aa80ba01dd03e0 0x65bb80f801ff03f0

def z1211 : W := mkw 0x12ff7fa151eef90a 0xdeffffc1f1fffd8f

def z1212 : W := mkw 0x21be80fe01dd03e0 0x258f803e007f0270

def z1213 : W := mkw 0x12ff7f0141eef800 0x06ffff01f1fffc00

def z1214 : W := mkw 0x21bf0de401ee89c0 0x46bf9fc001ff9d80

def z1215 : W := mkw 0x3480040813fffffc 0x7080000001fffffc

def z1216 : W := mkw 0x1bbf7f4489eef800 0x06bfff0001fffc00

def z1217 : W := mkw 0x0014a21a00993220 0x27bfe33e01fffe70

def z1218 : W := mkw 0x12be720001cc7000 0x06bfe30001fffc00

def z1219 : W := mkw 0x012a80ba00110220 0x258f803e007f0270

def z1220 : W := mkw 0x29be80feaddd03e0 0x65bf80fe0fff03f0

def z1221 : W := mkw 0x040080ba3611073c 0x714000fe7e0003fc

def z1222 : W := mkw 0x21bf89f625cc01c0 0x477f9ffe7f800180

def z1223 : W := mkw 0x1b7ffbf7ec023800 0x077ffffffe001c00

def z1224 : W := mkw 0x00be000001cc0000 0x25bf800601ff0270

def z1225 : W := mkw 0x33bef2fe01dd73e0 0x67bfe3fe01fffff0

def z1226 : W := mkw 0x0201fb1224000000 0x074fff3e7e000000

def z1227 : W := mkw 0x0400805ebe11063c 0x314000fffe00027c

def z1228 : W := mkw 0x0400801a34110228 0x258f803e707f0270

def z1229 : W := mkw 0x0968d0f7ec000000 0x01481cfffe000000

def z1230 : W := mkw 0x12ab7f0001eef800 0x028bff0001fffc00

def z1231 : W := mkw 0x0014220002883414 0xfff463c78f88ffff

def z1232 : W := mkw 0x21aa80fe015503e0 0x65bb80fe01f703f0

def z1233 : W := mkw 0x12830d0000268800 0x068f9f00007f9c00

def z1234 : W := mkw 0x31be80fe01dd73e0 0x65bf80fe01ff63f0

def z1235 : W := mkw 0x12bf7f4489eef8c0 0x67ffffc78ffffff0

def z1236 : W := mkw 0x000004081170c30a 0xdff87cf9f1f0e38f

def z1237 : W := mkw 0xa1fe72e5c9cc71c3 0xc83060c181806183

def z1238 : W := mkw 0x00010d0000228800 0xdfffffc181ffff8f

def z1239 : W := mkw 0x12ff7f0151eef80a 0x06bfff0071fffc00

def z1240 : W := mkw 0x004054a95030c30a 0xdff07cf9f180e38f

def z1241 : W := mkw 0x12ab7f000166f800 0x068fff00007ffc00

def z1242 : W := mkw 0x21be80fe01dd33e0 0x65bf80fe01fffff0

def z1243 : W := mkw 0x0000801a009902e0 0x658f803e01ff03f0

def z1244 : W := mkw 0x21be805601cd00e0 0x200f8006007f0070

def z1245 : W := mkw 0x800004081370c7df 0xf880000001f0e3ff

def z1246 : W := mkw 0x00415d015022c80a 0x9ecfff01f07ffc0f

def z1247 : W := mkw 0x0955abf7ec000000 0x077ffffffe000000

def z1248 : W := mkw 0xa080040813fdf7ff 0xf880000001ffffff

def z1249 : W := mkw 0x12bf7f0001eef800 0x00b7e30001fffc00

def z1250 : W := mkw 0x040004081231863c 0x308000000070827c

def z1251 : W := mkw 0x8414a25ebe9936fd 0xf97060ffff8063ff

def z1252 : W := mkw 0x0b6bd9f7ec000000 0x000b9c3e7e000000

def z1253 : W := mkw 0x80012f008a22bc15 0x9a407f018e00fc0f

def z1254 : W := mkw 0x21be00e401cc01c0 0x65bf80c601ff03f0

def z1255 : W := mkw 0x02bf7f0001ee8800 0x06bfff0001ff9c00

def z1256 : W := mkw 0x1aff7f45edeef800 0x07ffffc7fffffc00

def z1257 : W := mkw 0x12977f0000aef800 0x068fff00007ffc00

def z1258 : W := mkw 0x00295d000162c800 0x068f9f00007f9c00

def z1259 : W := mkw 0x04018d1a36338e3c 0x274f9f3e7e7f1c70

def z1260 : W := mkw 0x21968056008d00e0 0x248f8006007f0070

def z1261 : W := mkw 0x12bf7b0001ce7800 0x04bfe30001ff7c00

def z1262 : W := mkw 0x80be22008bcc3415 0x9effe3018ffffc0f

def z1263 : W := mkw 0x2bfffbf7edcc01c0 0x67ffffffff8803f0

def z1264 : W := mkw 0x094080f7ec000000 0x07481cfffe000000

def z1265 : W := mkw 0x809622448a8c34d5 0xfff7e3c78f8fffff

def z1266 : W := mkw 0x2096000801dd03e0 0x6087800001ff03f0

def z1267 : W := mkw 0x12ab5d0001eef800 0x068f9f0001fffc00

def z1268 : W := mkw 0x10be000001ce3800 0x04bf800001ff1c00

def z1269 : W := mkw 0x0015ab1224000000 0x077fff3e7e000000

def z1270 : W := mkw 0x212880fe015103e0 0x65bf80fe01ff03f0

def z1271 : W := mkw 0x12bf7f0001eef902 0xcebfff0001fffd83

def z1272 : W := mkw 0x0001891224000000 0xdfffffffff80e38f

def z1273 : W := mkw 0x006854a950308208 0xdff87cf9f1f0e38f

def z1274 : W := mkw 0x006854a95170c30a 0xdffc7ff9f1f8ff8f

def z1275 : W := mkw 0x0b7ffbf7ec000000 0x017bfcfffe000000

def z1276 : W := mkw 0x10010d000022f800 0x068f9f00007ffc00

def z1277 : W := mkw 0x0b6bfbf7ec000000 0x034bfffffe000000

def z1278 : W := mkw 0x21fe80ff51dd03ea 0xffffe0fff1ffe3ff

def z1279 : W := mkw 0x0400801a26110634 0x2100003e0e000270

def z1280 : W := mkw 0x003f891224000000 0x077f9f3e7e000000

def z1281 : W := mkw 0x0a417b01ec000000 0x07487f39fe000000

def z1282 : W := mkw 0x00140044028804d4 0xfff463c78f88ffff

def z1283 : W := mkw 0x12ff7f0141eef802 0x8ebfff0181fffc03

def z1284 : W := mkw 0x2bfffbf7ed440100 0x077ffffffe000000

def z1285 : W := mkw 0x8400805ebe1106fd 0x3140003e7e00027c

def z1286 : W := mkw 0x20e854a95175c32a 0xdff87cf9f1f7e38f

def z1287 : W := mkw 0x023f7f000162c800 0x06bfff0001fffc00

def z1288 : W := mkw 0x21be80fe01dd03e0 0x608f803e01ff03f0

def z1289 : W := mkw 0x33ff7fe541eef9c2 0xcebfffc181fffd83

def z1290 : W := mkw 0x0b03891224000000 0x074f9f3e7e000000

def z1291 : W := mkw 0x00be805e01dd02e0 0x65bf80fe01ff03f0

def z1292 : W := mkw 0x00ab0d0001668800 0x068f9f00007f9c00

def z1293 : W := mkw 0x10810d0001eef800 0x008b9c0001fffc00

def z1294 : W := mkw 0x0014801a00990220 0x25bf803e01ff0270

def z1295 : W := mkw 0x0400040812338e3c 0xfff060c181ffffff

def z1296 : W := mkw 0x21fed0ff51dd03ea 0xfffffcfff1ff03ff

def z1297 : W := mkw 0x12972f0000aeb800 0x06bfff0001fffc00

def z1298 : W := mkw 0x9080040813feffdf 0xf880000001ffffff

def z1299 : W := mkw 0x0001891224020800 0x074f9f3e7e0f1c00

def z1300 : W := mkw 0x123f7f000022f800 0x06bfff00007ffc00

def z1301 : W := mkw 0x12012f000022b800 0x068f9f00007f9c00

def z1302 : W := mkw 0xabfe72e5c9cc31c1 0xc83060c181806183

def z1303 : W := mkw 0x0400040812328e1c 0x1080000000709e0c

def z1304 : W := mkw 0x1096040001eef800 0x0087800001fffc00

def z1305 : W := mkw 0x013e80fe01510320 0x65bf80fe01ff03f0

def z1306 : W := mkw 0x8b7ffbf7ec8830c1 0x077ffffffe000000

def z1307 : W := mkw 0x04018d1a36338e3c 0x258f9f3e7e7f1e70

def z1308 : W := mkw 0x08418913ec000000 0x074f9f3ffe000000

def z1309 : W := mkw 0x0400801a3611063c 0xfff060ffff80e3ff

def z1310 : W := mkw 0x21be80fe01dd03e0 0x77ff80fe01ff83fc

def z1311 : W := mkw 0x000080ba00110320 0x658f80fe007f03f0

def z1312 : W := mkw 0x0f7ffbf7ec030820 0x077ffffffe070000

def z1313 : W := mkw 0x2596845e12bf8efc 0x30878006007f9e7c

def z1314 : W := mkw 0x1bff7fa141eef800 0x06bfff0001fffc00

def z1315 : W := mkw 0x006850a95150430a 0xdf787cf9f180638f

def z1316 : W := mkw 0x0a41d91364000000 0x074f9f3e7e000000

def z1317 : W := mkw 0x0001ab12ac000000 0x074fff3ffe000000

def z1318 : W := mkw 0x0e415d0176228c1c 0x12401f007e009c0c

def z1319 : W := mkw 0x92417f01da22fc1f 0x9a407f01fe00fc0f

def z1320 : W := mkw 0x0001891224000000 0x014b9c3e7e000000

def z1321 : W := mkw 0x1bfffbf7ec060800 0x077ffffffe070000

def z1322 : W := mkw 0x10be540001eef800 0x06bffc0001fffc00

def z1323 : W := mkw 0x84010d00be228c1d 0x9a401f01fe009c0f

def z1324 : W := mkw 0x006854a95170c30a 0xd8b87cf9f1f0e38f

def z1325 : W := mkw 0x0401891a3611063c 0x33401f3e7e00027c

def z1326 : W := mkw 0x00bf2f0001eeb800 0x06bfff0001fffc00

def z1327 : W := mkw 0x12bf7f0001eef800 0x47bfffc001ffff80

def z1328 : W := mkw 0x0400805e361106fc 0x714000fe7e0003fc

def z1329 : W := mkw 0x92bf7f4489eef8c1 0xdfffffc181ffff8f

def z1330 : W := mkw 0x16012f003622bc1c 0x12401f007e009c0c

def z1331 : W := mkw 0x8015ab56ae8834d5 0x200783060e081c70

def z1332 : W := mkw 0x0f7ef2fffe11063c 0x317060fffe00027c

def z1333 : W := mkw 0x013e80fe009902e0 0x65bf80fe01ff03f0

def z1334 : W := mkw 0x21fed0ff51dd43ea 0xfdffe0fff1ff63ff

def z1335 : W := mkw 0x21aa80ba01550320 0x208b8038007f0270

def z1336 : W := mkw 0x12bf5d0001eef800 0x04bf9c0001fffc00

def z1337 : W := mkw 0x8414264c9abbbefd 0xf8b060c181ffffff

def z1338 : W := mkw 0x04152f44be228c1c 0x17747fc7fe009c0c

def z1339 : W := mkw 0x0000000000000000 0xdff87cf9f180e38f

def z1340 : W := mkw 0x0000000800110220 0x248f8000007f0270

def z1341 : W := mkw 0xa480040813ffbffd 0xf880000001ffffff

def z1342 : W := mkw 0x04010d0034228808 0x068f9f00707f9c00

def z1343 : W := mkw 0x023ffb56ac000000 0x077ffffffe000000

def z1344 : W := mkw 0x00010d0024228800 0x06cf9f007e7f9c00

def z1345 : W := mkw 0x0440d41b7631c63e 0xbb407c3ffe00e27f

def z1346 : W := mkw 0x00018d1226228c14 0x37cf9f3e7e7f9e7c

def z1347 : W := mkw 0x04010d0036228c1c 0x16c41f007e089c0c

def z1348 : W := mkw 0x001422448a000414 0xfff463c78f88ffff

def z1349 : W := mkw 0x21be80fe01dd03e0 0xedbfe0ff81ff63f3

def z1350 : W := mkw 0x21be80fe01dd03e0 0x613b80fe01f703f0

def z1351 : W := mkw 0x21be80fe015503e0 0x653f80fe007703f0

def z1352 : W := mkw 0x0b7ffbf7ec004002 0x8f7ffffffe006003

def z1353 : W := mkw 0x004054095030c20a 0xdff87cf9f1f0e38f

def z1354 : W := mkw 0x0401891a26130e34 0x27cf9f3e7e7f1e70

def z1355 : W := mkw 0xab97ab56ae8d34f5 0x200783060e0f1c70

def z1356 : W := mkw 0x12bf7f0001eef800 0x063fff00007f1c00

def z1357 : W := mkw 0x0028801a01510220 0x25bf803e01ff0270

def z1358 : W := mkw 0x09018956ac000000 0x074f9f3e7e000000

def z1359 : W := mkw 0x040004081233ce3e 0xb8800000007ffe7f

def z1360 : W := mkw 0xa1bea2fe89dd33e1 0x65bf80fe01ff03f0

def z1361 : W := mkw 0x0400801a3611063c 0x300000060e00027c

def z1362 : W := mkw 0x2080801a01dd03e0 0x608b803801ff03f0

def z1363 : W := mkw 0x21aa80ba01dd03e0 0x200b8038007f0070

def z1364 : W := mkw 0x92bf7f0089eef801 0x8ebfff0181fffc03

def z1365 : W := mkw 0x2000801a001103e0 0x658f803e007f03f0

def z1366 : W := mkw 0x0b7ffbf7ec000000 0x47ffffffff800380

def z1367 : W := mkw 0x046854a95173cb2a 0xdff87cf9f1f7e38f

def z1368 : W := mkw 0x0068d0bb41514322 0xedbfe0ff81ff63f3

def z1369 : W := mkw 0x12ab5d000166f800 0x000b9c000077fc00

def z1370 : W := mkw 0x33bea2fe01dd33e0 0x65bf80fe01ff03f0

def z1371 : W := mkw 0x12ff7fa141eef902 0xcffffff9f1fffd83

def z1372 : W := mkw 0x92bf7f0001eef8c1 0xcebfff0001fffd83

def z1373 : W := mkw 0x0400801a3611063c 0x37481c3e7e00027c

def z1374 : W := mkw 0x04010d0836328e1c 0x13401f387e009e0c

def z1375 : W := mkw 0x04010d0812338e3c 0x30878300007f9e7c

def z1376 : W := mkw 0x00be000001cc0000 0x06bf830001ff9c00

def z1377 : W := mkw 0x00010d0000228800 0x020b9f0000779c00

def z1378 : W := mkw 0x16ebddbb7577cb2a 0x000b9c3870770000

def z1379 : W := mkw 0xa50080febe1107fd 0xf94000fffe0003ff

def z1380 : W := mkw 0x2bfffbf7ec8c00c0 0x077ffffffe000000

def z1381 : W := mkw 0x0b7ffbf7ed400100 0x477fffffff800180

def z1382 : W := mkw 0x2080801a01dd03e0 0x6087800601ff03f0

def z1383 : W := mkw 0x2bfed0ff41dd03e0 0x65bf80fe01ff03f0

def z1384 : W := mkw 0xa19622448a8c34d5 0xfff463c78f88ffff

def z1385 : W := mkw 0x2400040812338ffc 0x70800000007f9ffc

def z1386 : W := mkw 0x2bfffbf7edcc41c2 0xcf7fffffff806183

def z1387 : W := mkw 0x0b7ffbf7ec8800c0 0x477fffffff800180

def z1388 : W := mkw 0x012b89b224000000 0x074f9f3e7e000000

def z1389 : W := mkw 0x21fed0ff41dd43e2 0xeffffcfff1ff63f3

def z1390 : W := mkw 0x003e801a00110220 0x25bf803e007f0270

def z1391 : W := mkw 0x800022008a003415 0xfff463c78f88ffff

def z1392 : W := mkw 0x00be000001cc00c0 0x64bf800001ff03f0

def z1393 : W := mkw 0x21bea2fe89dd03e0 0x65bf83fe0fff03f0

def z1394 : W := mkw 0xa597ab56ae8f3cf5 0x200783060e0f1c70

def z1395 : W := mkw 0x04018d1a36338e3c 0x37fffffffe7f9e7c

def z1396 : W := mkw 0x213e80fe001103e0 0x65bf80fe007f03f0

def z1397 : W := mkw 0x04010d0036228c1c 0x17441f067e009c0c

def z1398 : W := mkw 0x9b97ab56ae8e3cd5 0x200783060e0f1c70

def z1399 : W := mkw 0x0b69fbf7ec000000 0x07787ffffe000000

def z1400 : W := mkw 0x0b7ffbf7ec000000 0x027bfff9fe000000

def z1401 : W := mkw 0xabfffbf7edcc31c1 0xcf7fffffff806183

def z1402 : W := mkw 0x0b7ffbf7ed400000 0x07fffffffff00000

def z1403 : W := mkw 0x29fea2ffeddd03e0 0x67ffe3ffffff03f0

def z1404 : W := mkw 0x12ff7fa141eef902 0x06bfff0001fffc00

def z1405 : W := mkw 0x04010d0012228c1c 0x12001f0000009c0c

def z1406 : W := mkw 0x21bea2fe89dd33e0 0x67ffe3ff8ffffff0

def z1407 : W := mkw 0x12972f0000aeb800 0x00878300007f9c00

def z1408 : W := mkw 0x1480040813ffff3e 0xf880000001ffffff

def z1409 : W := mkw 0x007dfbf7ec000000 0x077ffffffe000000

def z1410 : W := mkw 0xa1bea2fe8bdd37f5 0xf97060ff8f8063ff

def z1411 : W := mkw 0x3bfffbf7edcc71c0 0x477fffffff806180

def z1412 : W := mkw 0x10aa040001eef800 0x008b800001fffc00

def z1413 : W := mkw 0x211480fe009903e0 0x65bf80fe01ff03f0

def z1414 : W := mkw 0x0b7f7be5ec000000 0x07787ff9fe000000

def z1415 : W := mkw 0x21bea2fe01dd03e0 0x67bfe3fe01ff03f0

def z1416 : W := mkw 0x33bed0fe01dd43e0 0x65bf80fe01ff03f0

def z1417 : W := mkw 0x0001891a26110634 0x37cf9f3e7e7f9e7c

def z1418 : W := mkw 0x0a69fbb3ec000000 0x077ffffffe000000

def z1419 : W := mkw 0x9bff7fe5c9eef8c1 0xcebfffc181fffd83

def z1420 : W := mkw 0x12bf7f4401eef800 0x07bfffc601fffc00

def z1421 : W := mkw 0x04018d1a36338e3c 0x268f9f3e7e7f9c70

def z1422 : W := mkw 0x12bf7f4489eef800 0xdfffffc78fffff8f

def z1423 : W := mkw 0x20be00a801dd03e0 0x65bf80f801ff03f0

def z1424 : W := mkw 0x0b6bfbb3ec000000 0x074fff3ffe000000

def z1425 : W := mkw 0x004080bb5011032a 0xfdcf80fff07f03ff

def z1426 : W := mkw 0x140004081233fe3c 0x30800000007ffe7c

def z1427 : W := mkw 0x006854a15020c00a 0xdff87cf9f180e38f

def z1428 : W := mkw 0x0001891224000000 0x077ffffffe000000

def z1429 : W := mkw 0x0000801a00110220 0x65bf80fe01ff03f0

def z1430 : W := mkw 0x21fed0ff41dd43e2 0xffffe0ff81ffe3ff

def z1431 : W := mkw 0x0000801a00110220 0x37cf803e007f827c

def z1432 : W := mkw 0x00be220001cc3000 0x04bf830001ff1c00

def z1433 : W := mkw 0x21fe80ff41dd03e2 0xedbf80ff81ff03f3

def z1434 : W := mkw 0x0015ab1224883000 0x07ffff3e7f88fc00

def z1435 : W := mkw 0x00010d0812328e1c 0x37cf9f3e7e7f9e7c

def z1436 : W := mkw 0x25be04ec13ff8ffc 0x70b000c001ff9ffc

def z1437 : W := mkw 0x00be000001cc3000 0x04bf800001fffc00

def z1438 : W := mkw 0x8400040813fbffff 0xf880000001ffffff

def z1439 : W := mkw 0xa10080fe8a1107f5 0x610000fe0e0003f0

def z1440 : W := mkw 0x1bfffbf7edcc7102 0xcf7fffffff806183

def z1441 : W := mkw 0x0096801a009d0220 0x258f803e007f0270

def z1442 : W := mkw 0x040004081373cf3e 0x30800000007f9e7c

def z1443 : W := mkw 0x0b7ffbf7ec000000 0x9f7ffffffe00e00f

def z1444 : W := mkw 0x0bfffbf7edcc0000 0x077fffffff800000

def z1445 : W := mkw 0x0014224488000000 0x077c7ffffe000000

def z1446 : W := mkw 0x12972f0000aeb800 0x000f9f00007f1c00

def z1447 : W := mkw 0x16417f017622fc1e 0x9a407f01fe00fc0f

def z1448 : W := mkw 0x0d4080bb7611063c 0x3140003e7e00027c

def z1449 : W := mkw 0x21be80ba01dd03e0 0x64bf803801ff03f0

def z1450 : W := mkw 0x00970d0000ae8800 0x068f9f00007f9c00

def z1451 : W := mkw 0x2bbea2fe89dd03e0 0x65bf80fe01ff03f0

def z1452 : W := mkw 0x1abf7f00adeef800 0x06bfff000ffffc00

def z1453 : W := mkw 0x06017f0036228c1c 0x12407f007e009c0c

def z1454 : W := mkw 0x0d00805ebe11063c 0x3140003e7e00027c

def z1455 : W := mkw 0x040004081373ce3c 0x3080000001fffe7c

def z1456 : W := mkw 0x04415d017622cc1e 0x12401f007e009c0c

def z1457 : W := mkw 0x1b7ffbf7ec007000 0x077ffffffe006000

def z1458 : W := mkw 0x044080bb7611063c 0x314000fffe00027c

def z1459 : W := mkw 0x21fe80ff51dd03ea 0x65bf80fe71ff03f0

def z1460 : W := mkw 0x0001090000020800 0x048f8300007f1c00

def z1461 : W := mkw 0x21be80fe01dd03e0 0x67bfe0fe01ffe3f0

def z1462 : W := mkw 0x800022448a0034d5 0xfff063c78f80ffff

def z1463 : W := mkw 0x04695da17762cd1e 0xda707fc1ff80fd8f

def z1464 : W := mkw 0x21fed0ff41dd03e0 0x65bf9cfe71ff03f0

def z1465 : W := mkw 0x0bfffbf7ec8c0000 0x077ffffffe0f0000

def z1466 : W := mkw 0x8000805e8a1106f5 0xf94000ff8e0003ff

def z1467 : W := mkw 0x0000801a00110220 0x278f833e007f9e70

def z1468 : W := mkw 0x16015d003622cc1c 0x12401f007e009c0c

def z1469 : W := mkw 0x00695da14162c902 0xcebfffc181fffd83

def z1470 : W := mkw 0x04010d0036228c1c 0x100003000e009c0c

def z1471 : W := mkw 0x21aa80fe015503e0 0x200b803e00770070

def z1472 : W := mkw 0x046854a95373cf3e 0xf8b060c181ffffff

def z1473 : W := mkw 0x10810d0000aeb800 0x068f9f00007f9c00

def z1474 : W := mkw 0x21bea2fe01dd33e0 0x65bfe0fe01ff63f0

def z1475 : W := mkw 0x0b57fbf7ec000000 0x0347fffffe000000

def z1476 : W := mkw 0x0001891224010020 0x274f9f3e7e0f0070

def z1477 : W := mkw 0x1bff7fe5c9eef800 0x07fffff9f1fffc00

def z1478 : W := mkw 0x92be724489cc70c1 0xedbfe0c781ff63f3

def z1479 : W := mkw 0x0014805e009902e0 0x258f803e007f0270

def z1480 : W := mkw 0x0b7ffbf7ec003000 0x077ffffffe00fc00

def z1481 : W := mkw 0x33fef2ff41dd73e2 0xedbfe0ff81ff63f3

def z1482 : W := mkw 0x92ff7fe5c9eef9c3 0xcebfffc181fffd83

def z1483 : W := mkw 0x0b41fbf7ec000000 0x074ffffffe000000

def z1484 : W := mkw 0x12ff7f0151eef80a 0xdfffffc1f1ffff8f

def z1485 : W := mkw 0x0e41fb1bfe11063c 0x33407f3ffe00027c

def z1486 : W := mkw 0x00be801201cd0020 0x24bf800601ff0070

def z1487 : W := mkw 0x0e012f00be228c1c 0x12401f007e009c0c

def z1488 : W := mkw 0x04010d0036228c1c 0x17c01f007e009e0c

def z1489 : W := mkw 0x3bff7fe5c9eef9c0 0x46bfffc181fffd80

def z1490 : W := mkw 0x8b7ffbf7edc871c3 0xcf7fffffff806183

def z1491 : W := mkw 0x00010d0000228800 0x06bfff0001fffc00

def z1492 : W := mkw 0x92bf7f448beefcd5 0xda707fc18f80fd8f

def z1493 : W := mkw 0x00010d0000228800 0x07cf9f060e7f9c00

def z1494 : W := mkw 0x10810d000166c800 0x068f9f00007f9c00

def z1495 : W := mkw 0x21978956248d00e0 0x274f9f3e7e0f0070

def z1496 : W := mkw 0xa1be80fe89dd03e1 0xedbf80ff81ff03f3

def z1497 : W := mkw 0x807c72e5c9c871c3 0xcf7c7fffff806183

def z1498 : W := mkw 0x9bfe72e5c9cc70c1 0xc83060c181806183

def z1499 : W := mkw 0x0940d0f7ec000000 0x03407cfffe000000

def z1500 : W := mkw 0x2114a2fe009933e0 0x67b463fe0188fff0

def z1501 : W := mkw 0x006850a95010030a 0xdff87cf9f180e38f

def z1502 : W := mkw 0x0f7f7fe5fe228c1c 0x12707fc1fe009c0c

def z1503 : W := mkw 0x094189b364000000 0x074f9f3e7e000000

def z1504 : W := mkw 0x00010d0000228800 0x17cf9f00007f9e0c

def z1505 : W := mkw 0x96017f00be22fc1d 0x9a407f01fe00fc0f

def z1506 : W := mkw 0x04be040813ff8e3c 0x34bf800001ff9e7c

def z1507 : W := mkw 0x097ed0f7ec000000 0x077ffcfffe000000

def z1508 : W := mkw 0x12bf7f000166c800 0x06bfff00007f9c00

def z1509 : W := mkw 0x84152f44beaabcdd 0xda707fc1ff80fd8f

def z1510 : W := mkw 0x050080fe3611063c 0x314000fe7e00027c

def z1511 : W := mkw 0x0400040812338e3c 0x348f8000007f9e7c

def z1512 : W := mkw 0x0000801a00110220 0x20878006007f0270

def z1513 : W := mkw 0x210080ba00110320 0x258f803e007f0270

def z1514 : W := mkw 0x023f7f0000aab800 0x06bfff0001fffc00

def z1515 : W := mkw 0x21bed0fe01dd43e0 0x65bfe0fe01ff63f0

def z1516 : W := mkw 0x0069d9b365404102 0xcf7fffffff806183

def z1517 : W := mkw 0x04018d1a3633ce3e 0xbfcf9f3e7e7ffe7f

def z1518 : W := mkw 0x1aff7f01c9eef800 0x06bfff0181fffc00

def z1519 : W := mkw 0x1aff7f01fdeef80a 0x9effff01fffffc0f

def z1520 : W := mkw 0x044080bb7611073e 0x3140003e7e00027c

def z1521 : W := mkw 0x04018d1a36338e3c 0x77ff9ffe7fff9ffc

def z1522 : W := mkw 0x0000801a02110634 0x3140003e0e00027c

def z1523 : W := mkw 0x80000000028834d5 0xfff463c78f88ffff

def z1524 : W := mkw 0x0400841a12338e3c 0x30878006007f9e7c

def z1525 : W := mkw 0x800004081370f71f 0xd880000001f0ff8f

def z1526 : W := mkw 0x8b1622448a8834d5 0xfff463c78f88ffff

def z1527 : W := mkw 0x254080ff761107fe 0xf94000fffe0003ff

def z1528 : W := mkw 0x1bfffbf7edcc7000 0x07ffffffff88fc00

def z1529 : W := mkw 0x12bf5d0001eec800 0x06bf9f0001ff9c00

def z1530 : W := mkw 0x2bfef2ffc9dd03e0 0x67ffe3ff8fff03f0

def z1531 : W := mkw 0x25ebddbb7577cb2a 0x000b9c3870770000

def z1532 : W := mkw 0x21aa80ba01550320 0x65bf80fe01ff03f0

def z1533 : W := mkw 0x12bf7f0001eef800 0x008f9f0001fffc00

def z1534 : W := mkw 0x0a01ab12ac000000 0x074f9f3e7e000000

def z1535 : W := mkw 0x0015ab56ac000000 0x074f9f3e7e000000

def z1536 : W := mkw 0x8f17ab56ae8b3cf5 0x200783060e0f1c70

def z1537 : W := mkw 0x0000801a00110220 0x27cf9c3e707f0270

def z1538 : W := mkw 0x04410d0176228c1e 0x9a401f01fe009c0f

def z1539 : W := mkw 0x0400801a1211063c 0x3100003e0000027c

def z1540 : W := mkw 0x00bf090001ce0800 0x04bf830001ff1c00

def z1541 : W := mkw 0x2100805e001102e0 0x258f803e007f0270

def z1542 : W := mkw 0x0001891224000000 0x17cf9f3e7e00820c

def z1543 : W := mkw 0x20aa000801dd03e0 0x608b800001ff03f0

def z1544 : W := mkw 0x29fe80ffc9dd03e0 0x65bf80ff81ff03f0

def z1545 : W := mkw 0x010080fe00110220 0x258f80fe007f0270

def z1546 : W := mkw 0x0400801a3611063c 0x3744033e7e00027c

def z1547 : W := mkw 0x00695da140228800 0x07fffff9f07f9c00

def z1548 : W := mkw 0x10952f0001eef800 0x06bfff0001fffc00

def z1549 : W := mkw 0x00150d0000aa8800 0x06bf9f0001ff9c00

def z1550 : W := mkw 0x0116805e00110220 0x258f803e007f0270

def z1551 : W := mkw 0x0001891224000000 0x27cf9f3e7e080270

def z1552 : W := mkw 0x0414044c12bb8efc 0x75b400c601ff9ffc

def z1553 : W := mkw 0x16be760813fffe3c 0x30b0600001fffe7c

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z7,z6]),(1,[z0,z1,z2,z8,z5,z6])],[(0,[z9,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z10,z2,z4,z5,z6]),(0,[z11,z0,z1,z2,z4,z12,z6]),(0,[z13,z14,z0,z1,z4,z5,z6]),(0,[z11,z0,z1,z15,z2,z4,z6]),(0,[z16,z17,z0,z1,z2,z5,z6]),(0,[z0,z18,z19,z1,z2,z5,z6]),(0,[z0,z19,z1,z2,z20,z5,z6]),(0,[z0,z1,z2,z20,z4,z21,z6])],[(0,[z0,z19,z1,z22,z2,z5,z6]),(0,[z0,z23,z1,z2,z4,z6,z24])],[(0,[z25,z26,z1,z2,z4,z5,z6]),(0,[z0,z1,z27,z2,z4,z5,z6]),(0,[z28,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z20,z4,z29,z6]),(0,[z0,z30,z1,z1,z4,z5,z6]),(0,[z0,z1,z2,z31,z4,z5,z6])],[(0,[z0,z1,z2,z32,z4,z5,z6]),(0,[z0,z1,z2,z4,z33,z6,z34])],[(0,[z0,z1,z2,z4,z35,z5,z6]),(0,[z36,z0,z1,z2,z4,z37,z6]),(0,[z0,z1,z2,z38,z4,z5,z6]),(0,[z0,z19,z1,z2,z5,z6,z39]),(0,[z0,z40,z1,z2,z4,z5,z6]),(0,[z0,z41,z1,z2,z4,z5,z6])],[(1,[z0,z1,z2,z4,z42,z6]),(1,[z0,z19,z2,z43,z5,z6]),(0,[z0,z1,z44,z2,z4,z5,z6])],[(0,[z45,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z46,z6,z47]),(1,[z11,z0,z2,z4,z7,z6]),(0,[z0,z1,z48,z2,z49,z5,z6]),(0,[z0,z1,z2,z4,z50,z5,z6])],[(0,[z51,z0,z1,z2,z4,z5,z6]),(0,[z0,z30,z1,z52,z4,z5,z6]),(0,[z0,z53,z19,z1,z2,z5,z6]),(0,[z54,z11,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z55,z4,z5,z6]),(0,[z0,z1,z2,z5,z56,z6,z57]),(0,[z58,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z59,z6]),(0,[z60,z14,z0,z1,z4,z5,z6])],[(0,[z61,z0,z1,z2,z4,z12,z6]),(0,[z0,z30,z1,z4,z5,z62,z6]),(0,[z63,z17,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z64,z6])],[(0,[z65,z0,z1,z2,z4,z5,z6]),(0,[z17,z0,z2,z4,z66,z5,z6]),(0,[z67,z0,z1,z2,z4,z5,z6])],[(0,[z26,z0,z1,z2,z4,z68,z6]),(0,[z69,z0,z1,z2,z4,z5,z6]),(0,[z0,z23,z1,z2,z20,z4,z6]),(0,[z0,z70,z1,z2,z4,z5,z6])],[(0,[z14,z61,z0,z1,z4,z5,z6]),(1,[z0,z71,z1,z2,z5,z6]),(0,[z0,z23,z1,z22,z2,z4,z6]),(0,[z72,z0,z1,z2,z5,z6,z24])],[(0,[z0,z19,z1,z2,z5,z33,z6]),(0,[z11,z0,z1,z2,z4,z6,z73]),(0,[z0,z1,z22,z4,z5,z62,z6]),(0,[z0,z1,z74,z2,z4,z5,z6])],[(0,[z0,z30,z1,z4,z5,z6,z47]),(0,[z17,z0,z1,z2,z5,z21,z6]),(0,[z0,z1,z75,z2,z4,z5,z6]),(0,[z0,z1,z76,z2,z4,z5,z6]),(0,[z0,z1,z77,z2,z4,z5,z6])]],
   [[(0,[z0,z78,z1,z2,z4,z5,z6]),(0,[z79,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z39]),(0,[z0,z1,z2,z4,z80,z5,z6])],[(0,[z0,z30,z1,z4,z5,z81,z6]),(0,[z0,z1,z48,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z82,z6]),(0,[z0,z1,z52,z2,z83,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z84]),(0,[z0,z1,z2,z4,z85,z12,z6])],[(0,[z0,z86,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z85,z5,z62,z6]),(0,[z0,z1,z87,z2,z4,z5,z6]),(1,[z0,z1,z88,z4,z5,z6])],[(0,[z0,z89,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z90]),(0,[z0,z1,z2,z91,z4,z5,z6])],[(0,[z17,z26,z0,z1,z2,z5,z6]),(0,[z0,z1,z52,z2,z4,z62,z6])],[(0,[z14,z0,z92,z1,z4,z5,z6]),(0,[z0,z1,z4,z93,z5,z62,z6])],[(0,[z94,z0,z23,z1,z2,z4,z6])],[(0,[z95,z0,z30,z1,z4,z5,z6]),(0,[z0,z1,z2,z5,z96,z7,z6]),(0,[z0,z1,z2,z97,z4,z5,z6])],[(0,[z98,z0,z1,z2,z4,z5,z6]),(0,[z17,z0,z1,z2,z5,z99,z6]),(0,[z0,z1,z2,z4,z5,z33,z6])],[(0,[z0,z1,z2,z4,z5,z6,z100]),(0,[z101,z0,z1,z2,z4,z5,z6])],[(0,[z14,z0,z1,z4,z102,z5,z6]),(0,[z103,z14,z0,z1,z4,z5,z6])],[(0,[z11,z0,z1,z104,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z6,z105]),(0,[z106,z0,z107,z1,z2,z4,z6])],[(1,[z0,z30,z19,z1,z5,z6]),(0,[z0,z23,z1,z2,z4,z56,z6])],[(0,[z0,z23,z1,z108,z2,z4,z6]),(1,[z17,z14,z0,z1,z5,z6]),(0,[z17,z0,z1,z2,z109,z5,z6]),(0,[z0,z110,z1,z2,z4,z5,z6]),(0,[z0,z19,z1,z2,z5,z62,z6]),(0,[z0,z1,z2,z4,z111,z5,z6]),(0,[z112,z0,z1,z2,z4,z5,z6])],[(0,[z113,z26,z0,z1,z4,z5,z6]),(0,[z114,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z115,z6])]],
   [[(0,[z0,z1,z2,z116,z4,z5,z6])],[(0,[z0,z107,z1,z2,z117,z5,z6]),(0,[z0,z30,z1,z4,z5,z118,z6]),(0,[z11,z0,z107,z1,z2,z4,z6])],[(0,[z0,z30,z1,z4,z5,z6,z34]),(0,[z0,z1,z2,z4,z5,z119,z6]),(0,[z0,z120,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z121,z6]),(0,[z0,z19,z1,z2,z5,z6,z47]),(0,[z0,z23,z1,z2,z4,z5,z6]),(0,[z0,z1,z122,z2,z4,z5,z6]),(0,[z0,z1,z2,z123,z4,z5,z81]),(0,[z0,z1,z2,z4,z5,z6,z124])],[(0,[z125,z0,z19,z1,z2,z5,z6]),(0,[z26,z0,z23,z1,z2,z4,z6]),(1,[z17,z0,z30,z1,z5,z6]),(0,[z0,z1,z2,z43,z4,z5,z6])],[(0,[z0,z1,z2,z4,z126,z66,z6]),(0,[z0,z19,z1,z2,z5,z81,z6]),(0,[z0,z1,z2,z4,z127,z5,z6]),(0,[z113,z0,z1,z22,z4,z5,z6])],[(0,[z14,z0,z19,z1,z2,z5,z6]),(0,[z11,z0,z1,z2,z128,z4,z6])],[],[(0,[z17,z0,z1,z2,z117,z5,z6]),(0,[z11,z11,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z129,z5,z6]),(0,[z130,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z131,z6]),(0,[z0,z1,z2,z4,z5,z62,z6])],[(0,[z26,z1,z2,z4,z5,z99,z6]),(0,[z0,z1,z2,z4,z5,z6,z132]),(0,[z0,z1,z133,z2,z4,z5,z6]),(0,[z0,z1,z75,z4,z5,z56,z6]),(0,[z0,z1,z134,z2,z4,z5,z6]),(0,[z0,z1,z135,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z136])],[(1,[z0,z1,z2,z137,z5,z6]),(1,[z0,z138,z1,z4,z5,z6]),(0,[z0,z1,z139,z2,z4,z5,z6])],[(0,[z60,z0,z1,z140,z4,z5,z6])],[(0,[z14,z0,z1,z4,z93,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z47])],[(0,[z141,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z142,z6]),(0,[z25,z0,z30,z1,z4,z5,z6]),(0,[z14,z0,z1,z4,z143,z5,z6]),(0,[z0,z23,z144,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z6,z145])]],
   [[(0,[z0,z1,z146,z2,z4,z5,z6]),(0,[z113,z0,z1,z2,z4,z147,z6]),(0,[z0,z1,z2,z4,z5,z81,z6])],[(0,[z106,z0,z19,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z148,z6])],[(0,[z149,z0,z1,z2,z4,z12,z6]),(0,[z0,z1,z2,z4,z5,z6,z150]),(1,[z17,z0,z23,z1,z2,z6]),(1,[z151,z0,z1,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z152]),(0,[z0,z1,z2,z153,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z154])],[(0,[z101,z17,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z155]),(0,[z0,z107,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z156,z5,z6]),(0,[z0,z1,z2,z157,z4,z5,z6]),(0,[z0,z1,z158,z2,z4,z5,z6]),(0,[z11,z0,z19,z1,z2,z5,z6]),(0,[z0,z19,z1,z2,z5,z6,z34])],[(0,[z159,z0,z19,z1,z2,z5,z6])],[(0,[z0,z2,z4,z5,z56,z6,z24]),(0,[z0,z1,z2,z109,z5,z81,z6]),(0,[z0,z160,z1,z2,z4,z5,z6])],[(0,[z0,z1,z161,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z162,z6]),(0,[z0,z19,z1,z52,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z163])],[(0,[z25,z164,z1,z2,z4,z5,z6]),(0,[z11,z0,z1,z2,z123,z4,z6]),(0,[z11,z0,z165,z1,z2,z4,z6])],[(0,[z0,z166,z1,z2,z4,z5,z6]),(0,[z167,z0,z1,z2,z4,z5,z6]),(0,[z14,z0,z23,z1,z4,z5,z6]),(0,[z0,z1,z168,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z169])],[(0,[z0,z170,z1,z2,z4,z5,z6]),(0,[z17,z113,z0,z1,z2,z5,z6]),(0,[z17,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z4,z5,z6,z171])],[(0,[z0,z30,z1,z4,z5,z12,z6]),(0,[z0,z1,z2,z172,z4,z5,z6]),(0,[z0,z1,z2,z4,z85,z143,z6])],[(1,[z61,z1,z2,z4,z12,z6]),(0,[z0,z1,z2,z4,z5,z173,z6]),(0,[z174,z0,z1,z2,z4,z5,z6])],[(0,[z61,z0,z19,z1,z2,z5,z6]),(0,[z175,z0,z1,z2,z4,z5,z6]),(0,[z176,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z177,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z118,z6]),(0,[z0,z1,z2,z4,z5,z178,z6]),(0,[z0,z179,z1,z2,z4,z5,z6])],[(0,[z26,z0,z1,z52,z4,z5,z6]),(1,[z0,z30,z1,z4,z5,z6]),(0,[z17,z0,z1,z2,z66,z5,z6]),(0,[z0,z1,z2,z180,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z34])],[(0,[z14,z149,z0,z1,z4,z5,z6])],[(0,[z26,z0,z1,z4,z5,z62,z6])],[(0,[z149,z0,z23,z1,z2,z4,z6]),(0,[z0,z110,z1,z2,z4,z66,z6]),(0,[z181,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z182,z6]),(0,[z125,z0,z30,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z183]),(0,[z0,z1,z2,z4,z56,z6,z184]),(0,[z0,z185,z1,z2,z4,z5,z6])],[(0,[z0,z186,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z43,z4,z187,z6]),(0,[z11,z0,z1,z2,z49,z4,z6])],[(0,[z0,z1,z2,z102,z109,z5,z6]),(0,[z14,z0,z30,z1,z4,z5,z6]),(0,[z0,z1,z49,z4,z93,z5,z6])],[],[(0,[z13,z11,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z188,z5,z6])],[(0,[z0,z1,z2,z189,z4,z5,z6]),(0,[z0,z190,z1,z2,z4,z5,z6]),(0,[z191,z0,z1,z2,z4,z5,z6]),(0,[z113,z0,z1,z2,z4,z5,z192]),(0,[z0,z1,z2,z193,z4,z5,z6]),(0,[z0,z107,z1,z194,z4,z5,z6]),(0,[z159,z0,z1,z2,z4,z195,z6])],[(0,[z0,z1,z196,z2,z4,z5,z6]),(1,[z0,z1,z2,z5,z197,z6]),(0,[z0,z198,z1,z2,z4,z5,z6])],[(0,[z11,z36,z0,z1,z2,z4,z6]),(0,[z0,z165,z19,z1,z2,z5,z6]),(0,[z0,z1,z199,z2,z4,z5,z6]),(0,[z0,z1,z48,z2,z4,z200,z6]),(0,[z0,z1,z2,z4,z5,z6,z201])],[(0,[z202,z0,z1,z108,z2,z5,z6]),(0,[z17,z0,z1,z2,z140,z5,z6]),(1,[z203,z1,z2,z4,z5,z99]),(0,[z204,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z81,z6,z205])],[(0,[z206,z0,z1,z2,z4,z5,z6]),(0,[z207,z11,z0,z1,z2,z4,z6])],[(0,[z0,z1,z2,z4,z5,z208,z6]),(1,[z0,z1,z52,z4,z85,z6]),(0,[z0,z1,z2,z4,z5,z209,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z210,z6]),(0,[z0,z211,z1,z2,z4,z5,z6])],[(0,[z212,z0,z1,z2,z4,z5,z6]),(0,[z60,z11,z0,z1,z2,z4,z6]),(0,[z0,z19,z1,z2,z5,z12,z6]),(0,[z0,z1,z2,z4,z5,z46,z6]),(0,[z17,z0,z1,z2,z5,z7,z6]),(0,[z0,z1,z2,z213,z4,z5,z6]),(0,[z0,z214,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z6,z215]),(1,[z0,z1,z2,z5,z6,z57])],[(0,[z0,z1,z216,z2,z4,z5,z6]),(0,[z0,z217,z1,z2,z4,z5,z6])],[(0,[z0,z1,z218,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z219,z6]),(1,[z0,z1,z2,z220,z5,z6]),(0,[z0,z1,z52,z2,z4,z85,z6])],[(0,[z0,z1,z2,z4,z221,z5,z6]),(0,[z0,z1,z222,z2,z4,z5,z6])],[(0,[z0,z1,z2,z223,z4,z5,z6]),(0,[z224,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z68,z6]),(0,[z13,z0,z2,z4,z5,z6,z24])],[(0,[z225,z0,z1,z2,z4,z5,z6]),(0,[z226,z0,z30,z1,z4,z5,z6]),(0,[z17,z17,z0,z1,z2,z5,z6]),(0,[z13,z0,z19,z1,z2,z5,z6])],[(0,[z36,z0,z30,z1,z4,z5,z6]),(0,[z0,z30,z1,z4,z93,z5,z6])],[(0,[z0,z1,z2,z4,z5,z227,z6]),(0,[z14,z0,z1,z4,z29,z5,z6]),(1,[z0,z1,z4,z5,z228,z6]),(0,[z229,z0,z1,z2,z4,z5,z6])],[(0,[z11,z0,z1,z2,z230,z4,z6])],[(1,[z0,z1,z2,z4,z231,z6]),(0,[z232,z0,z23,z1,z2,z4,z6])],[(0,[z0,z1,z2,z233,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z12,z6]),(0,[z203,z0,z1,z2,z4,z5,z99]),(0,[z0,z1,z22,z4,z93,z5,z6])],[(0,[z0,z1,z2,z4,z234,z5,z6]),(0,[z0,z19,z1,z2,z235,z5,z6]),(0,[z1,z2,z4,z5,z6,z236,z24]),(0,[z0,z1,z2,z4,z143,z5,z34])],[(0,[z17,z0,z1,z22,z2,z5,z6]),(0,[z0,z237,z1,z2,z5,z6,z34]),(0,[z0,z1,z2,z4,z5,z6,z238]),(0,[z0,z1,z2,z4,z5,z6,z239])],[(0,[z164,z0,z23,z1,z2,z4,z6]),(0,[z60,z0,z19,z1,z2,z5,z6]),(0,[z240,z14,z0,z1,z4,z5,z6])]],
   [[(0,[z25,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z241,z5,z6]),(0,[z0,z1,z52,z4,z5,z6,z39]),(0,[z159,z0,z1,z2,z5,z6,z205])],[(1,[z202,z0,z1,z2,z5,z6]),(0,[z0,z30,z1,z140,z4,z5,z6]),(0,[z0,z1,z2,z49,z102,z5,z6]),(0,[z0,z242,z1,z2,z4,z5,z6])],[(0,[z1,z104,z2,z140,z4,z5,z6]),(0,[z0,z1,z104,z4,z5,z6,z39]),(0,[z0,z1,z2,z4,z243,z5,z6])],[(0,[z0,z1,z2,z244,z4,z5,z6]),(0,[z245,z14,z0,z1,z4,z5,z6]),(0,[z14,z0,z2,z235,z4,z5,z6]),(0,[z0,z246,z1,z2,z4,z5,z6]),(0,[z0,z247,z1,z2,z4,z5,z6])],[(1,[z0,z1,z4,z5,z6,z248]),(0,[z0,z1,z2,z109,z5,z33,z6])],[(0,[z249,z0,z1,z2,z4,z5,z6]),(0,[z164,z1,z2,z4,z5,z99,z6]),(0,[z0,z1,z22,z140,z4,z5,z6]),(0,[z0,z1,z2,z93,z5,z6,z205])],[(0,[z60,z0,z1,z4,z93,z5,z6]),(0,[z0,z1,z2,z4,z5,z250,z6])],[(0,[z251,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z252,z4,z5,z6]),(1,[z0,z1,z2,z253,z5,z6]),(0,[z14,z106,z0,z1,z4,z5,z6]),(0,[z0,z30,z1,z4,z5,z254,z6]),(0,[z255,z0,z1,z2,z4,z5,z6]),(0,[z106,z0,z1,z2,z4,z5,z34])],[(0,[z0,z1,z2,z4,z5,z256,z6]),(1,[z0,z1,z2,z257,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z258]),(0,[z0,z1,z2,z4,z5,z259,z6]),(1,[z113,z0,z1,z4,z5,z39])],[(0,[z14,z0,z19,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z260,z5,z6])],[(0,[z261,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z200,z6]),(0,[z0,z1,z2,z20,z4,z109,z6])],[(0,[z0,z1,z2,z4,z5,z262,z6]),(0,[z0,z1,z2,z263,z4,z5,z6]),(0,[z0,z1,z2,z264,z4,z5,z6]),(0,[z0,z265,z1,z2,z4,z5,z6])],[(0,[z11,z26,z0,z1,z2,z4,z6]),(0,[z14,z0,z1,z117,z4,z5,z6]),(0,[z14,z0,z1,z123,z4,z5,z6]),(0,[z14,z0,z1,z15,z4,z5,z6]),(0,[z0,z53,z30,z1,z4,z5,z6]),(0,[z0,z19,z1,z2,z93,z5,z6]),(0,[z0,z1,z2,z4,z5,z266,z6])],[(0,[z0,z165,z30,z1,z4,z5,z6]),(0,[z17,z0,z1,z2,z5,z6,z105]),(0,[z72,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z48,z49,z4,z5,z6]),(0,[z159,z0,z1,z88,z4,z5,z6])],[],[(0,[z164,z14,z0,z1,z4,z5,z6]),(0,[z17,z0,z1,z108,z2,z5,z6]),(1,[z0,z40,z1,z93,z5,z6]),(0,[z0,z267,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z268,z4,z5,z6])]],
   [[],[],[(1,[z0,z1,z2,z4,z5,z6]),(0,[z0,z19,z1,z269,z2,z5,z6])],[],[(0,[z14,z0,z1,z48,z4,z5,z6]),(0,[z270,z0,z1,z2,z4,z5,z6])],[(0,[z36,z0,z1,z2,z117,z5,z6]),(0,[z0,z144,z2,z4,z5,z56,z6])],[(0,[z0,z1,z271,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z6,z238,z34])],[(0,[z0,z19,z1,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z93,z5,z6])],[(0,[z13,z0,z30,z1,z4,z5,z6]),(0,[z0,z23,z1,z2,z4,z21,z6]),(0,[z0,z272,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z273,z5,z6]),(0,[z203,z0,z144,z1,z2,z4,z5])],[(0,[z0,z23,z1,z2,z4,z29,z6]),(0,[z54,z0,z30,z1,z4,z5,z6]),(0,[z274,z0,z19,z1,z2,z5,z6]),(0,[z0,z107,z1,z2,z5,z81,z6]),(0,[z0,z1,z2,z4,z5,z275,z6])],[(0,[z25,z17,z0,z1,z2,z5,z6]),(0,[z14,z0,z276,z1,z4,z5,z6])],[(0,[z277,z0,z1,z2,z4,z5,z6]),(0,[z0,z278,z1,z2,z4,z5,z6]),(0,[z0,z15,z2,z235,z4,z5,z6])],[(0,[z279,z0,z23,z1,z2,z4,z6]),(0,[z113,z0,z1,z2,z280,z5,z6])],[(0,[z0,z1,z2,z4,z5,z281,z6]),(0,[z0,z1,z2,z4,z5,z6,z282])],[(0,[z17,z125,z0,z1,z2,z5,z6]),(0,[z11,z0,z1,z2,z117,z4,z6]),(0,[z0,z1,z2,z4,z283,z5,z6]),(0,[z0,z1,z4,z5,z56,z6,z248]),(0,[z0,z284,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z140,z4,z5,z6]),(0,[z60,z0,z30,z1,z4,z5,z6]),(0,[z17,z0,z144,z1,z2,z5,z6])],[(0,[z17,z0,z1,z2,z5,z81,z6])],[(1,[z60,z1,z104,z4,z5,z6]),(0,[z0,z23,z1,z2,z4,z99,z6]),(0,[z0,z23,z1,z1,z2,z4,z6]),(1,[z0,z285,z1,z2,z4,z6])],[],[(0,[z0,z30,z92,z1,z4,z5,z6]),(0,[z0,z30,z1,z4,z29,z5,z6]),(0,[z0,z1,z2,z286,z4,z5,z6]),(0,[z0,z23,z1,z2,z4,z93,z6])],[(0,[z0,z1,z216,z108,z2,z5,z6]),(0,[z0,z1,z2,z257,z4,z5,z6]),(0,[z0,z1,z287,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z288])],[(0,[z0,z1,z2,z4,z5,z254,z6]),(0,[z0,z1,z2,z289,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z290]),(1,[z0,z1,z2,z91,z5,z6])],[(0,[z14,z0,z1,z104,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z291]),(0,[z0,z23,z1,z52,z2,z4,z6])],[(0,[z292,z0,z1,z2,z4,z5,z6]),(0,[z25,z0,z1,z196,z4,z5,z6]),(0,[z113,z0,z1,z4,z5,z6,z39])],[(0,[z36,z0,z1,z2,z4,z5,z6]),(0,[z0,z30,z1,z4,z102,z5,z6])],[(0,[z26,z0,z19,z1,z2,z5,z6]),(0,[z293,z0,z1,z2,z102,z5,z6]),(0,[z294,z0,z23,z1,z2,z4,z6]),(0,[z0,z107,z1,z2,z4,z21,z6])],[(0,[z0,z1,z2,z295,z4,z5,z6]),(0,[z25,z0,z1,z296,z4,z5,z6]),(0,[z297,z14,z0,z1,z4,z5,z6]),(0,[z17,z0,z1,z2,z5,z298,z6])],[(0,[z95,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z299,z5,z6]),(0,[z0,z107,z1,z2,z4,z29,z6]),(0,[z14,z0,z107,z1,z4,z5,z6]),(0,[z0,z23,z1,z2,z4,z66,z6]),(1,[z0,z1,z2,z97,z5,z6])],[(0,[z0,z1,z2,z117,z5,z6,z205]),(1,[z17,z0,z1,z2,z5,z6]),(0,[z300,z0,z1,z2,z4,z5,z6]),(0,[z0,z301,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z302,z4,z5,z6])],[(0,[z303,z0,z1,z2,z4,z5,z6]),(0,[z0,z304,z1,z2,z4,z5,z6])],[(0,[z293,z0,z23,z1,z2,z4,z6])]],
   [[],[(0,[z26,z0,z1,z4,z93,z5,z6]),(0,[z0,z305,z1,z2,z4,z5,z6]),(0,[z0,z107,z1,z306,z4,z5,z6])],[(0,[z14,z0,z1,z4,z85,z5,z6]),(0,[z17,z0,z1,z287,z2,z5,z6]),(0,[z0,z23,z1,z2,z307,z4,z6])],[(0,[z11,z125,z0,z1,z2,z4,z6]),(0,[z0,z308,z30,z1,z4,z5,z6]),(0,[z11,z113,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z309,z5,z6])],[(0,[z0,z310,z1,z2,z4,z5,z6]),(0,[z0,z311,z1,z2,z4,z5,z6]),(0,[z0,z312,z30,z1,z4,z5,z6]),(0,[z0,z30,z19,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z313,z6])],[(0,[z106,z0,z30,z1,z4,z5,z6])],[(0,[z0,z18,z1,z2,z4,z5,z6]),(0,[z314,z0,z1,z2,z4,z5,z6]),(0,[z0,z315,z1,z2,z4,z5,z6])],[(0,[z60,z26,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z316,z4,z6]),(0,[z0,z1,z2,z317,z4,z5,z6]),(0,[z0,z1,z306,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z318,z5,z6]),(0,[z0,z319,z1,z2,z4,z5,z6])],[(0,[z13,z0,z144,z2,z4,z5,z6]),(0,[z0,z107,z1,z2,z20,z5,z6])],[(0,[z26,z0,z1,z140,z4,z5,z6]),(1,[z0,z1,z196,z4,z5,z6]),(0,[z11,z0,z30,z1,z4,z5,z6]),(0,[z0,z1,z2,z320,z4,z5,z6]),(0,[z0,z321,z1,z2,z4,z5,z6]),(0,[z322,z0,z1,z2,z4,z5,z6])],[(0,[z323,z0,z1,z2,z4,z5,z6]),(0,[z159,z0,z30,z1,z4,z5,z6]),(0,[z324,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z325]),(0,[z0,z1,z326,z2,z4,z5,z6]),(0,[z14,z0,z1,z4,z5,z327,z6]),(0,[z0,z1,z2,z137,z4,z5,z6])],[(0,[z0,z19,z1,z2,z102,z5,z6]),(1,[z0,z1,z296,z4,z5,z6]),(0,[z0,z30,z1,z4,z143,z5,z6]),(0,[z0,z53,z1,z2,z4,z5,z6]),(0,[z0,z1,z22,z2,z4,z5,z39]),(0,[z159,z0,z107,z1,z2,z5,z6]),(0,[z328,z0,z1,z2,z4,z5,z6])],[(0,[z0,z19,z1,z2,z5,z329,z6]),(0,[z0,z1,z2,z4,z330,z5,z6])],[(0,[z0,z30,z1,z48,z4,z5,z6]),(0,[z0,z1,z2,z20,z4,z33,z6])]],
   [[(0,[z164,z0,z108,z2,z4,z5,z6]),(0,[z0,z1,z2,z117,z123,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z6]),(0,[z17,z0,z1,z2,z20,z5,z6]),(0,[z0,z19,z1,z2,z43,z5,z6])],[(0,[z0,z23,z1,z2,z172,z4,z6]),(0,[z0,z1,z2,z4,z5,z6,z331])],[(0,[z332,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z333,z6]),(0,[z0,z19,z23,z1,z2,z4,z6])],[(0,[z61,z0,z30,z1,z4,z5,z6]),(0,[z0,z1,z334,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z335])],[(0,[z11,z0,z1,z2,z140,z4,z6]),(1,[z0,z1,z336,z4,z5,z6]),(0,[z17,z0,z1,z2,z5,z6,z39]),(0,[z0,z71,z1,z2,z4,z5,z6])],[(0,[z14,z0,z165,z1,z4,z5,z6]),(0,[z11,z0,z1,z2,z4,z192,z6]),(0,[z0,z1,z2,z4,z109,z6,z34])],[(0,[z0,z107,z1,z2,z5,z33,z6]),(0,[z0,z1,z2,z88,z4,z5,z6])],[(0,[z337,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z338])],[(0,[z0,z1,z2,z4,z102,z5,z6]),(1,[z14,z0,z235,z4,z5,z6]),(0,[z0,z1,z2,z4,z280,z5,z6]),(0,[z0,z1,z2,z4,z109,z143,z6]),(0,[z0,z1,z2,z4,z339,z5,z6])],[(0,[z0,z1,z2,z4,z340,z5,z6]),(1,[z0,z1,z2,z4,z318,z6]),(0,[z14,z203,z0,z1,z4,z5,z6]),(0,[z0,z30,z23,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z329,z6]),(0,[z341,z0,z1,z2,z4,z5,z6])],[(0,[z149,z0,z19,z1,z2,z5,z6]),(0,[z11,z0,z1,z2,z4,z6,z24]),(0,[z0,z1,z2,z4,z5,z342,z6]),(0,[z0,z1,z2,z20,z4,z85,z6])],[(0,[z0,z1,z2,z4,z343,z5,z6]),(0,[z0,z23,z1,z2,z235,z4,z6]),(0,[z0,z23,z1,z2,z43,z4,z6]),(1,[z0,z1,z4,z5,z344,z6])],[(0,[z345,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z346,z6]),(0,[z0,z1,z2,z4,z5,z6,z73])],[(0,[z60,z0,z1,z48,z4,z5,z6]),(0,[z0,z1,z2,z316,z4,z5,z6]),(0,[z17,z0,z1,z2,z5,z33,z6])],[(0,[z125,z0,z1,z252,z4,z5,z6]),(0,[z232,z14,z0,z1,z4,z5,z6]),(0,[z11,z17,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z6,z347])],[(0,[z0,z348,z1,z2,z4,z5,z6]),(0,[z14,z0,z1,z4,z5,z6,z205]),(0,[z17,z159,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z20,z4,z62,z6]),(0,[z106,z0,z1,z2,z20,z4,z6])]],
   [[(0,[z0,z1,z2,z4,z349,z5,z6]),(0,[z0,z107,z1,z2,z4,z109,z6]),(0,[z0,z1,z2,z4,z5,z350,z6])],[(0,[z0,z1,z2,z4,z351,z5,z6]),(0,[z0,z19,z1,z2,z143,z5,z6])],[(0,[z352,z0,z19,z1,z2,z5,z6]),(0,[z353,z0,z1,z2,z4,z5,z6])],[(0,[z26,z0,z1,z2,z4,z42,z6]),(0,[z232,z11,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z6,z354]),(0,[z0,z1,z2,z93,z109,z5,z6]),(1,[z0,z237,z1,z2,z5,z6])],[(0,[z11,z0,z1,z2,z20,z4,z6]),(0,[z355,z0,z1,z2,z4,z5,z6])],[(0,[z0,z19,z92,z1,z2,z5,z6]),(1,[z25,z1,z2,z4,z5,z47]),(0,[z0,z30,z30,z1,z4,z5,z6]),(0,[z240,z0,z19,z1,z2,z5,z6]),(0,[z11,z0,z1,z22,z2,z4,z6]),(0,[z0,z356,z1,z4,z5,z7,z6])],[(0,[z61,z1,z2,z4,z5,z12,z6]),(0,[z14,z0,z1,z4,z5,z192,z6]),(0,[z324,z17,z0,z1,z2,z5,z6]),(0,[z159,z0,z1,z2,z123,z5,z6])],[(0,[z164,z11,z0,z1,z2,z4,z6]),(0,[z14,z36,z0,z1,z4,z5,z6]),(1,[z0,z1,z2,z5,z96,z6]),(0,[z357,z0,z1,z2,z4,z5,z6])],[(0,[z203,z0,z23,z1,z2,z4,z6])],[(0,[z125,z0,z1,z2,z4,z5,z6]),(0,[z358,z0,z1,z2,z4,z5,z6]),(0,[z0,z71,z1,z2,z5,z7,z6]),(0,[z0,z359,z23,z1,z2,z4,z6]),(0,[z0,z1,z48,z22,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z360]),(0,[z0,z1,z2,z4,z12,z62,z6]),(0,[z0,z23,z1,z2,z4,z7,z6])],[(0,[z0,z1,z361,z2,z4,z5,z6]),(0,[z14,z0,z1,z4,z5,z6,z24]),(0,[z14,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z362,z5,z6]),(1,[z1,z2,z4,z5,z6,z236]),(0,[z0,z1,z363,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z364]),(0,[z365,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z143,z5,z6])],[(0,[z0,z0,z1,z2,z4,z5,z6]),(0,[z0,z366,z1,z2,z4,z5,z6]),(1,[z125,z92,z2,z4,z5,z6]),(0,[z367,z0,z1,z2,z4,z5,z6]),(0,[z17,z0,z1,z2,z5,z62,z6]),(0,[z0,z1,z269,z2,z4,z5,z6]),(0,[z0,z1,z2,z128,z4,z5,z6])],[(0,[z203,z1,z2,z4,z5,z99,z6]),(1,[z0,z1,z2,z4,z126,z6])],[(0,[z368,z14,z0,z1,z4,z5,z6]),(1,[z0,z1,z2,z4,z369,z6])]],
   [[(0,[z60,z0,z1,z104,z4,z5,z6]),(0,[z36,z0,z1,z2,z4,z318,z6]),(0,[z0,z1,z2,z4,z370,z5,z6]),(1,[z0,z1,z371,z4,z5,z6])],[(0,[z0,z1,z2,z372,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z373,z6]),(0,[z0,z1,z374,z2,z4,z5,z6])],[(0,[z17,z0,z1,z2,z5,z6,z47]),(0,[z0,z1,z375,z2,z4,z5,z6])],[(0,[z0,z1,z2,z220,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z236]),(0,[z376,z0,z1,z2,z4,z5,z6])],[(0,[z377,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z192,z6,z39]),(0,[z0,z1,z2,z4,z5,z6,z378])],[(0,[z164,z0,z19,z1,z2,z5,z6]),(1,[z0,z1,z2,z4,z379,z6]),(0,[z36,z1,z2,z117,z4,z5,z6]),(0,[z11,z0,z1,z2,z4,z56,z6]),(0,[z113,z0,z23,z1,z2,z4,z6])],[(0,[z11,z0,z1,z108,z2,z4,z6]),(0,[z106,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z380,z4,z5,z6]),(0,[z0,z1,z52,z4,z93,z5,z6])],[(0,[z0,z1,z2,z4,z143,z5,z21]),(0,[z0,z1,z2,z4,z5,z6,z381])],[(0,[z382,z0,z1,z2,z4,z5,z6])],[(0,[z0,z23,z1,z2,z4,z6,z39]),(1,[z0,z1,z194,z4,z5,z6])],[(1,[z0,z1,z383,z4,z5,z6]),(0,[z149,z0,z30,z1,z4,z5,z6]),(0,[z17,z14,z0,z1,z2,z5,z6]),(0,[z226,z0,z1,z2,z4,z5,z6]),(0,[z11,z0,z1,z2,z4,z5,z6])],[(0,[z0,z384,z1,z2,z4,z5,z6]),(1,[z0,z1,z385,z4,z5,z6]),(0,[z25,z0,z1,z2,z157,z5,z6]),(1,[z0,z1,z2,z55,z5,z6]),(0,[z0,z1,z2,z386,z4,z5,z6]),(0,[z159,z0,z1,z2,z4,z5,z6])],[(0,[z17,z0,z19,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z387,z6])],[(1,[z0,z1,z4,z388,z5,z6]),(1,[z0,z1,z306,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z389])],[(0,[z0,z92,z2,z4,z5,z6,z24]),(0,[z0,z23,z1,z2,z4,z390,z6]),(0,[z0,z1,z2,z4,z5,z6,z171])]],
   [[(0,[z391,z11,z0,z1,z2,z4,z6]),(0,[z392,z0,z1,z2,z4,z5,z6])],[(1,[z0,z1,z2,z4,z6,z184]),(0,[z0,z285,z1,z2,z4,z6,z205]),(0,[z106,z0,z1,z371,z4,z5,z6])],[(0,[z0,z1,z2,z4,z12,z6,z34]),(0,[z0,z1,z2,z4,z5,z393,z6])],[(0,[z17,z0,z1,z1,z2,z5,z6]),(0,[z297,z11,z0,z1,z2,z4,z6]),(0,[z0,z394,z1,z2,z4,z5,z6])],[(0,[z61,z0,z1,z2,z4,z5,z6]),(0,[z14,z0,z1,z4,z390,z5,z6]),(0,[z14,z0,z1,z49,z4,z5,z6]),(0,[z0,z1,z395,z2,z4,z5,z6]),(0,[z0,z1,z2,z396,z4,z5,z6])],[(1,[z0,z30,z15,z4,z5,z6]),(0,[z0,z1,z397,z2,z4,z5,z6]),(0,[z17,z0,z1,z2,z5,z6,z34])],[(0,[z17,z293,z0,z1,z2,z5,z6]),(0,[z13,z203,z0,z1,z2,z4,z5]),(0,[z14,z0,z1,z4,z5,z56,z6]),(0,[z0,z89,z23,z1,z2,z4,z6])],[(0,[z0,z30,z19,z1,z4,z5,z6]),(1,[z0,z1,z2,z4,z187,z6]),(0,[z11,z0,z144,z1,z2,z4,z6]),(0,[z398,z0,z1,z2,z4,z5,z6])],[(0,[z26,z0,z1,z48,z4,z5,z6]),(0,[z0,z1,z385,z4,z29,z5,z6]),(0,[z17,z0,z1,z52,z2,z5,z6])],[],[(0,[z0,z30,z1,z117,z4,z5,z6]),(0,[z0,z30,z1,z123,z4,z5,z6]),(0,[z0,z30,z1,z15,z4,z5,z6]),(0,[z0,z19,z23,z1,z2,z5,z6]),(0,[z399,z0,z1,z2,z4,z5,z6]),(0,[z106,z0,z1,z2,z91,z5,z6])],[(0,[z400,z0,z1,z2,z4,z5,z6]),(0,[z0,z19,z1,z2,z29,z5,z6]),(0,[z0,z1,z2,z4,z401,z5,z6])],[(0,[z0,z1,z2,z4,z5,z402,z6])],[(1,[z403,z0,z1,z2,z4,z6]),(0,[z0,z2,z4,z390,z5,z7,z6]),(0,[z0,z1,z2,z4,z5,z6,z404])],[(1,[z0,z1,z2,z157,z5,z6]),(0,[z0,z1,z2,z4,z405,z5,z6]),(0,[z0,z406,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z407,z6])],[(0,[z0,z1,z2,z4,z408,z5,z6]),(0,[z409,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z410,z6]),(0,[z25,z0,z217,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z411,z5,z6]),(0,[z412,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z108,z2,z4,z5,z6]),(0,[z11,z0,z1,z2,z4,z6,z205]),(0,[z0,z23,z1,z2,z4,z109,z6]),(0,[z13,z0,z1,z2,z4,z5,z56]),(0,[z0,z165,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z20,z4,z12,z6])],[(0,[z0,z1,z2,z413,z4,z5,z6]),(0,[z0,z23,z1,z2,z4,z62,z6]),(0,[z0,z1,z52,z2,z8,z5,z6])],[(0,[z0,z1,z2,z4,z414,z5,z6]),(0,[z0,z1,z140,z4,z5,z6,z39]),(1,[z0,z1,z2,z415,z5,z6])],[(0,[z0,z1,z2,z4,z5,z37,z6]),(0,[z11,z416,z0,z1,z2,z4,z6]),(0,[z0,z144,z1,z2,z4,z5,z56]),(0,[z0,z107,z1,z2,z4,z33,z6]),(0,[z0,z417,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z29,z5,z6]),(0,[z0,z1,z2,z4,z5,z327,z6]),(0,[z0,z30,z1,z4,z5,z6,z24]),(0,[z226,z17,z0,z1,z2,z5,z6]),(0,[z11,z17,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z418,z5,z6])],[(1,[z0,z1,z4,z419,z5,z6]),(0,[z0,z1,z2,z4,z5,z195,z6])],[(0,[z0,z23,z1,z2,z4,z6,z47])],[(0,[z0,z1,z2,z4,z5,z6,z420]),(0,[z0,z1,z2,z4,z5,z421,z6]),(0,[z0,z1,z2,z4,z422,z5,z6])],[(0,[z0,z23,z1,z2,z4,z81,z6]),(0,[z0,z1,z22,z2,z4,z5,z6]),(0,[z0,z423,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z424,z6])],[(0,[z425,z0,z1,z2,z4,z5,z6]),(0,[z13,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z6,z354,z24])],[(0,[z0,z23,z1,z2,z4,z102,z6]),(0,[z14,z0,z1,z4,z426,z5,z6]),(0,[z11,z0,z2,z4,z5,z7,z6]),(0,[z427,z0,z1,z2,z4,z5,z6])],[(0,[z26,z0,z30,z1,z4,z5,z6]),(0,[z428,z0,z1,z2,z4,z5,z6]),(0,[z54,z0,z1,z2,z4,z5,z6])],[(0,[z60,z0,z1,z4,z5,z192,z6])]],
   [[(0,[z17,z0,z1,z2,z5,z12,z6]),(0,[z14,z0,z1,z4,z5,z429,z6]),(0,[z0,z2,z43,z4,z66,z5,z6]),(0,[z0,z144,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z430]),(0,[z207,z0,z1,z2,z4,z5,z6]),(0,[z159,z0,z1,z2,z109,z5,z6])],[(1,[z0,z217,z2,z4,z5,z6]),(0,[z0,z1,z4,z390,z5,z431,z6])],[(1,[z0,z107,z1,z2,z33,z6])],[(0,[z60,z0,z1,z2,z4,z5,z6])],[(0,[z0,z30,z1,z104,z4,z5,z6]),(0,[z293,z0,z19,z1,z2,z5,z6]),(0,[z0,z1,z2,z49,z5,z6,z205]),(0,[z0,z107,z1,z2,z4,z62,z6]),(0,[z0,z1,z2,z4,z432,z5,z6])],[(0,[z17,z0,z1,z2,z433,z5,z6])],[(0,[z0,z107,z23,z1,z2,z4,z6]),(0,[z0,z1,z434,z2,z4,z5,z6])],[],[(0,[z0,z1,z2,z117,z4,z5,z6]),(0,[z14,z0,z1,z235,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z435,z6]),(0,[z0,z1,z2,z123,z4,z5,z6])],[(0,[z0,z1,z15,z2,z4,z346,z6]),(0,[z0,z19,z1,z2,z5,z6,z24]),(1,[z1,z2,z4,z5,z6,z436]),(0,[z0,z1,z2,z4,z21,z6,z34])],[(0,[z0,z23,z1,z2,z4,z6,z34])],[(0,[z0,z437,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z438,z5,z6]),(0,[z17,z0,z1,z2,z235,z5,z6]),(0,[z17,z0,z1,z2,z43,z5,z6])],[(0,[z0,z1,z2,z4,z439,z5,z6])],[(0,[z0,z1,z440,z2,z4,z5,z6]),(1,[z292,z0,z1,z2,z4,z5]),(0,[z14,z113,z0,z1,z4,z5,z6]),(0,[z17,z0,z23,z1,z2,z4,z6]),(0,[z0,z285,z1,z2,z4,z5,z6])],[(0,[z0,z30,z1,z4,z390,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z441,z6]),(0,[z0,z30,z1,z4,z85,z5,z6]),(0,[z0,z1,z2,z442,z4,z5,z6])],[(0,[z0,z1,z2,z443,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z436])],[(0,[z0,z23,z92,z1,z2,z4,z6]),(0,[z0,z444,z1,z2,z4,z5,z6]),(0,[z113,z0,z1,z2,z320,z5,z6]),(0,[z0,z1,z2,z5,z33,z6,z205]),(0,[z0,z1,z445,z2,z4,z5,z6])],[(0,[z232,z0,z19,z1,z2,z5,z6]),(0,[z0,z107,z1,z2,z93,z5,z6])],[(0,[z0,z1,z2,z4,z446,z5,z6]),(0,[z0,z447,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z448,z6]),(0,[z0,z138,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z24]),(0,[z0,z1,z2,z83,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z449,z6])],[(0,[z103,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z450,z5,z6]),(0,[z451,z0,z30,z1,z4,z5,z6]),(0,[z11,z159,z0,z1,z2,z4,z6])],[(0,[z0,z308,z1,z2,z4,z5,z6]),(0,[z17,z0,z452,z1,z2,z5,z6]),(0,[z13,z17,z0,z1,z2,z5,z6])],[(0,[z0,z1,z2,z4,z5,z453,z6]),(0,[z0,z312,z1,z2,z4,z5,z6]),(0,[z25,z0,z1,z2,z4,z411,z6]),(0,[z0,z19,z19,z1,z2,z5,z6]),(1,[z13,z0,z2,z4,z5,z24]),(0,[z0,z1,z2,z49,z123,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z454])],[(0,[z25,z0,z1,z2,z4,z5,z99]),(1,[z17,z0,z19,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z455])],[(0,[z456,z0,z1,z2,z4,z5,z6]),(0,[z0,z40,z23,z1,z2,z4,z6])],[(0,[z0,z1,z2,z457,z4,z5,z6]),(0,[z0,z458,z1,z2,z4,z5,z6]),(0,[z0,z19,z1,z15,z2,z5,z6]),(0,[z17,z0,z1,z2,z93,z5,z6]),(0,[z0,z459,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z460,z6])],[(0,[z125,z0,z1,z2,z4,z379,z6]),(0,[z25,z0,z1,z2,z221,z5,z6]),(1,[z0,z444,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z461,z5,z6])],[(0,[z293,z36,z1,z2,z4,z5,z6]),(0,[z0,z1,z15,z2,z362,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z462]),(0,[z0,z1,z2,z4,z5,z6,z463])],[(0,[z464,z0,z1,z2,z4,z5,z6]),(1,[z11,z17,z0,z1,z2,z6])],[(0,[z60,z17,z0,z1,z2,z5,z6]),(0,[z274,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z465])]],
   [[(0,[z1,z2,z4,z29,z5,z12,z6])],[(0,[z0,z1,z2,z4,z143,z21,z6])],[(0,[z125,z0,z1,z383,z4,z5,z6]),(0,[z0,z92,z144,z2,z4,z5,z6]),(0,[z0,z1,z43,z4,z419,z5,z6]),(0,[z94,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z466,z2,z4,z5,z6])],[(0,[z92,z1,z108,z2,z4,z5,z6]),(0,[z0,z19,z1,z48,z2,z5,z6]),(0,[z0,z1,z2,z4,z62,z6,z34])],[(0,[z26,z0,z1,z2,z253,z5,z6]),(0,[z0,z19,z1,z2,z85,z5,z6])],[(0,[z106,z0,z1,z2,z4,z5,z21])],[(0,[z0,z23,z1,z2,z4,z12,z6]),(0,[z0,z1,z2,z4,z5,z467,z6]),(0,[z14,z0,z1,z4,z5,z6,z468]),(0,[z0,z23,z1,z15,z2,z4,z6]),(0,[z11,z0,z1,z2,z4,z469,z6]),(0,[z0,z23,z1,z2,z4,z33,z6]),(0,[z113,z0,z1,z2,z4,z418,z6])],[(0,[z0,z1,z2,z4,z5,z470,z6]),(0,[z0,z1,z471,z2,z4,z5,z6]),(0,[z0,z40,z1,z2,z93,z5,z6])],[(0,[z0,z1,z2,z43,z4,z472,z6])],[(1,[z14,z0,z23,z1,z4,z6]),(0,[z0,z1,z473,z2,z4,z5,z6])],[(0,[z14,z26,z0,z1,z4,z5,z6]),(1,[z0,z1,z2,z4,z411,z6]),(0,[z14,z0,z1,z4,z474,z5,z6]),(0,[z0,z276,z1,z2,z4,z5,z6])],[],[(0,[z0,z1,z48,z4,z5,z6,z39])],[(0,[z475,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z476,z6]),(0,[z0,z30,z1,z4,z5,z6,z205])],[(0,[z0,z1,z2,z117,z109,z5,z6]),(1,[z0,z1,z2,z221,z5,z6]),(0,[z203,z0,z19,z1,z2,z5,z6]),(0,[z0,z23,z1,z48,z2,z4,z6])],[(0,[z26,z0,z1,z2,z4,z5,z6]),(0,[z0,z359,z19,z1,z2,z5,z6]),(0,[z0,z1,z477,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z85,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z6,z478]),(0,[z149,z0,z1,z2,z220,z5,z6]),(0,[z0,z1,z2,z4,z5,z479,z6]),(0,[z14,z0,z1,z4,z66,z5,z6]),(0,[z14,z0,z1,z22,z4,z5,z6]),(0,[z11,z0,z1,z2,z4,z21,z6])],[(0,[z0,z23,z1,z2,z4,z85,z6]),(0,[z480,z0,z1,z2,z4,z5,z6])],[(0,[z11,z0,z1,z2,z4,z29,z6]),(0,[z11,z14,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z481,z6])],[(0,[z0,z1,z48,z2,z93,z5,z6])],[(0,[z0,z30,z1,z235,z4,z5,z6]),(0,[z0,z30,z1,z4,z5,z192,z6]),(0,[z0,z19,z1,z2,z5,z482,z6])],[(0,[z26,z1,z2,z140,z4,z5,z6]),(0,[z25,z0,z334,z2,z4,z5,z6]),(0,[z232,z0,z30,z1,z4,z5,z6]),(0,[z456,z17,z0,z1,z2,z5,z6]),(0,[z483,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z147,z6])],[(0,[z0,z19,z1,z104,z2,z5,z6]),(0,[z25,z0,z144,z1,z2,z4,z5])],[(1,[z0,z1,z2,z234,z5,z6]),(0,[z17,z0,z40,z1,z2,z5,z6]),(1,[z0,z1,z75,z4,z5,z6])],[(0,[z0,z107,z1,z2,z4,z12,z6]),(0,[z0,z23,z23,z1,z2,z4,z6]),(0,[z0,z1,z22,z4,z5,z192,z6]),(1,[z0,z1,z2,z5,z6,z238])],[(0,[z164,z0,z30,z1,z4,z5,z6]),(0,[z0,z1,z484,z2,z4,z5,z6]),(0,[z0,z30,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z485,z6]),(0,[z0,z30,z1,z486,z4,z5,z6])],[(0,[z11,z0,z1,z2,z4,z99,z6]),(0,[z11,z0,z1,z1,z2,z4,z6])],[(0,[z0,z108,z2,z4,z5,z6,z24]),(0,[z0,z1,z2,z487,z4,z5,z6]),(0,[z61,z0,z1,z2,z4,z29,z6]),(0,[z113,z0,z19,z1,z2,z5,z6]),(0,[z11,z0,z1,z2,z4,z488,z6]),(0,[z489,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z490,z5,z6]),(0,[z0,z1,z2,z4,z491,z5,z6]),(0,[z11,z0,z1,z2,z4,z93,z6])],[(0,[z11,z293,z0,z1,z2,z4,z6]),(1,[z0,z1,z4,z5,z431,z6]),(0,[z151,z0,z1,z2,z4,z5,z6]),(0,[z151,z0,z1,z4,z5,z6,z24]),(1,[z0,z1,z31,z4,z5,z6])],[(0,[z26,z0,z1,z104,z4,z5,z6]),(1,[z0,z1,z2,z83,z5,z6])],[(0,[z0,z1,z2,z253,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z228,z6]),(0,[z0,z1,z2,z4,z5,z482,z6]),(0,[z11,z0,z1,z52,z2,z4,z6]),(0,[z0,z1,z492,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z296,z4,z5,z6]),(0,[z113,z0,z1,z2,z4,z5,z39])],[(0,[z14,z0,z1,z108,z4,z5,z6]),(0,[z14,z0,z1,z4,z5,z21,z6]),(0,[z0,z30,z1,z4,z493,z5,z6]),(0,[z0,z19,z1,z2,z5,z6,z205]),(0,[z0,z494,z1,z2,z4,z5,z6])],[],[(0,[z0,z366,z1,z108,z4,z5,z6]),(1,[z0,z1,z2,z4,z495,z6]),(0,[z0,z19,z1,z199,z2,z5,z6]),(0,[z0,z1,z48,z52,z4,z5,z6]),(0,[z0,z107,z1,z2,z4,z85,z6]),(1,[z0,z1,z2,z260,z5,z6])],[(0,[z496,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z102,z93,z5,z6]),(0,[z0,z497,z1,z2,z4,z5,z6]),(0,[z11,z0,z1,z2,z4,z66,z6]),(0,[z0,z498,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z499])],[(0,[z403,z0,z1,z108,z2,z4,z6]),(0,[z500,z0,z1,z2,z4,z5,z6]),(0,[z0,z107,z1,z2,z102,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z501]),(0,[z0,z1,z2,z316,z235,z4,z6]),(0,[z0,z1,z48,z4,z5,z62,z6]),(0,[z0,z1,z2,z4,z6,z282,z205])],[(0,[z0,z1,z2,z4,z8,z5,z6])],[(0,[z60,z113,z0,z1,z4,z5,z6]),(0,[z17,z0,z1,z2,z29,z5,z6]),(0,[z0,z1,z2,z4,z426,z5,z6]),(0,[z451,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z502,z5,z6]),(0,[z0,z1,z2,z4,z5,z503,z6])],[(0,[z0,z1,z2,z504,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z505]),(1,[z14,z0,z30,z4,z5,z6]),(0,[z506,z0,z1,z2,z4,z5,z6]),(0,[z0,z19,z1,z2,z5,z192,z6])],[(0,[z507,z0,z1,z2,z4,z5,z6]),(0,[z508,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z436,z39])],[(0,[z125,z0,z92,z2,z4,z5,z6]),(0,[z0,z1,z509,z2,z4,z5,z6]),(0,[z0,z1,z385,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z429,z6]),(0,[z510,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z248]),(0,[z511,z0,z1,z2,z4,z5,z6])],[(0,[z14,z0,z1,z4,z5,z99,z6]),(0,[z11,z0,z40,z1,z2,z4,z6]),(0,[z512,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z371,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z513,z6]),(0,[z17,z0,z1,z2,z102,z5,z6]),(0,[z0,z1,z514,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z515]),(0,[z0,z1,z2,z4,z5,z6,z516]),(0,[z0,z1,z2,z4,z5,z6,z205])],[(0,[z292,z0,z1,z108,z2,z4,z5]),(0,[z0,z1,z2,z252,z4,z5,z6]),(0,[z25,z1,z104,z2,z4,z5,z6])],[(0,[z0,z517,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z344,z6])],[(0,[z149,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z171,z24]),(0,[z0,z1,z2,z4,z518,z5,z6])]],
   [[(0,[z14,z0,z1,z4,z109,z5,z6])],[(0,[z14,z125,z0,z1,z4,z5,z6]),(0,[z0,z23,z1,z2,z4,z143,z6])],[(0,[z0,z1,z519,z2,z4,z5,z6]),(0,[z14,z0,z144,z1,z4,z5,z6]),(0,[z0,z520,z30,z1,z4,z5,z6]),(0,[z0,z30,z1,z49,z4,z5,z6]),(0,[z0,z1,z2,z521,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z522]),(0,[z0,z1,z2,z235,z4,z5,z6]),(0,[z0,z1,z2,z49,z109,z5,z6]),(0,[z0,z1,z2,z4,z5,z192,z6]),(1,[z0,z1,z2,z123,z5,z81])],[(0,[z0,z30,z1,z4,z5,z56,z6]),(0,[z0,z19,z1,z2,z123,z5,z6]),(1,[z106,z0,z1,z2,z4,z34])],[(0,[z0,z1,z2,z4,z523,z5,z6]),(0,[z0,z30,z15,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z524])],[],[(0,[z352,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z525,z2,z4,z5,z6])],[(0,[z0,z1,z2,z2,z4,z5,z6]),(0,[z0,z444,z1,z2,z235,z4,z6]),(0,[z0,z1,z2,z486,z4,z5,z6]),(0,[z0,z526,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z215]),(0,[z0,z1,z2,z4,z5,z6,z527]),(0,[z528,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z529,z2,z4,z5,z6])],[(0,[z0,z1,z336,z117,z4,z5,z6]),(0,[z240,z0,z1,z2,z4,z5,z6])],[(0,[z25,z92,z1,z2,z4,z5,z6]),(0,[z17,z61,z0,z1,z2,z5,z6]),(0,[z0,z530,z1,z2,z4,z5,z6])],[(0,[z113,z0,z30,z1,z4,z5,z6]),(0,[z0,z19,z1,z2,z531,z5,z6]),(0,[z0,z23,z1,z2,z4,z208,z6]),(0,[z0,z1,z2,z532,z4,z5,z6]),(0,[z0,z533,z1,z2,z4,z5,z6])],[(1,[z26,z1,z140,z4,z5,z6]),(0,[z0,z1,z2,z49,z117,z5,z6])],[(0,[z245,z0,z1,z2,z4,z5,z6])],[(1,[z164,z108,z2,z4,z5,z6]),(1,[z0,z1,z471,z4,z5,z6]),(0,[z534,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z493,z5,z6]),(0,[z17,z0,z1,z2,z143,z5,z6]),(0,[z0,z19,z1,z2,z49,z5,z6])],[(1,[z0,z1,z2,z535,z5,z6]),(0,[z0,z1,z2,z4,z5,z536,z6]),(0,[z17,z14,z0,z1,z4,z5,z6]),(0,[z0,z305,z1,z2,z235,z5,z6]),(0,[z0,z1,z2,z4,z231,z5,z6]),(0,[z0,z1,z2,z4,z5,z537,z6])],[(0,[z538,z0,z1,z2,z4,z5,z6]),(0,[z0,z539,z1,z2,z4,z5,z6])],[(0,[z0,z1,z540,z2,z4,z5,z6]),(0,[z11,z0,z1,z2,z235,z4,z6]),(0,[z11,z0,z1,z2,z43,z4,z6])],[(0,[z17,z0,z92,z1,z2,z5,z6])],[(0,[z510,z17,z0,z1,z2,z5,z6]),(0,[z541,z0,z19,z1,z2,z5,z6]),(0,[z0,z1,z52,z2,z4,z5,z6])],[(1,[z0,z1,z542,z2,z4,z5]),(0,[z0,z1,z543,z2,z4,z5,z6]),(0,[z0,z1,z336,z2,z4,z5,z6]),(0,[z544,z0,z30,z1,z4,z5,z6]),(0,[z0,z19,z1,z2,z390,z5,z6])],[(0,[z0,z1,z104,z2,z4,z5,z6]),(0,[z545,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z531,z5,z6])],[(0,[z0,z19,z1,z2,z5,z56,z6]),(0,[z0,z1,z2,z4,z5,z546,z6])],[(1,[z0,z1,z216,z2,z5,z6]),(0,[z0,z1,z2,z4,z547,z5,z6]),(0,[z293,z0,z30,z1,z4,z5,z6])],[(0,[z164,z0,z1,z2,z4,z5,z6])],[],[(0,[z0,z1,z2,z4,z42,z5,z6]),(0,[z548,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z137,z235,z5,z6]),(0,[z549,z11,z0,z1,z2,z4,z6])],[(0,[z26,z0,z1,z4,z5,z192,z6]),(0,[z0,z1,z2,z194,z4,z5,z6])],[(0,[z550,z0,z1,z2,z4,z5,z6])],[(1,[z0,z1,z2,z4,z68,z6]),(0,[z0,z1,z551,z2,z4,z5,z6]),(1,[z0,z165,z1,z4,z62,z6])]],
   [[(1,[z11,z14,z0,z1,z4,z6]),(0,[z552,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z553,z5,z6])],[(0,[z0,z1,z2,z4,z495,z5,z6]),(0,[z554,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z390,z5,z6]),(0,[z0,z1,z2,z49,z4,z5,z6]),(0,[z0,z1,z2,z4,z555,z5,z6]),(0,[z0,z1,z2,z4,z5,z200,z6])],[(0,[z14,z556,z0,z1,z4,z5,z6]),(0,[z14,z0,z1,z20,z4,z5,z6]),(0,[z0,z557,z19,z1,z2,z5,z6]),(0,[z11,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z558,z2,z4,z5,z6])],[(0,[z0,z1,z559,z2,z4,z5,z6]),(1,[z14,z0,z19,z1,z5,z6]),(0,[z0,z1,z2,z4,z5,z56,z6])],[(0,[z191,z11,z0,z1,z2,z4,z6]),(0,[z0,z560,z1,z2,z4,z5,z6]),(1,[z0,z1,z492,z4,z5,z6])],[(0,[z0,z561,z1,z2,z4,z5,z6]),(0,[z25,z0,z23,z1,z2,z4,z6])],[(0,[z0,z30,z1,z4,z5,z99,z6]),(1,[z11,z0,z30,z1,z4,z6])],[(0,[z164,z125,z1,z2,z4,z5,z6])],[(0,[z149,z1,z2,z4,z29,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z562])],[(0,[z0,z1,z2,z4,z5,z5,z6])],[(0,[z563,z0,z1,z2,z4,z5,z6]),(0,[z0,z138,z1,z4,z66,z5,z6]),(0,[z0,z1,z2,z123,z5,z33,z6])],[(0,[z0,z30,z1,z4,z109,z5,z6])],[(0,[z0,z1,z2,z4,z143,z33,z6])],[(0,[z14,z0,z30,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z564,z6])],[(0,[z149,z0,z1,z2,z415,z5,z6])],[(0,[z0,z1,z2,z4,z5,z565,z6]),(0,[z17,z0,z1,z48,z2,z5,z6]),(0,[z11,z0,z214,z1,z2,z4,z6]),(0,[z0,z1,z52,z4,z85,z5,z6]),(0,[z0,z566,z1,z2,z4,z5,z6]),(0,[z0,z567,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z40,z19,z1,z2,z5,z6]),(0,[z0,z1,z48,z2,z4,z129,z6])],[(0,[z0,z1,z2,z4,z568,z5,z6]),(0,[z14,z159,z0,z1,z4,z5,z6]),(0,[z11,z0,z23,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z469,z6])],[(0,[z0,z1,z2,z569,z4,z5,z6]),(0,[z11,z0,z1,z2,z4,z6,z39]),(0,[z0,z1,z2,z4,z5,z570,z6]),(1,[z0,z1,z2,z280,z5,z6])],[(0,[z14,z0,z1,z4,z5,z7,z6]),(0,[z0,z1,z2,z4,z571,z5,z6]),(0,[z391,z0,z1,z2,z4,z5,z6])],[(0,[z0,z23,z1,z104,z2,z4,z6]),(0,[z0,z1,z2,z4,z572,z5,z6]),(0,[z0,z1,z2,z4,z5,z573,z6])],[(0,[z25,z14,z0,z1,z4,z5,z6])],[(0,[z293,z0,z1,z2,z117,z5,z6]),(0,[z0,z1,z2,z4,z85,z29,z6]),(0,[z0,z1,z2,z574,z4,z5,z6]),(0,[z297,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z575,z6])],[(1,[z0,z23,z1,z2,z4,z6]),(0,[z101,z11,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z576,z6]),(0,[z0,z577,z1,z2,z4,z5,z6]),(0,[z0,z40,z1,z4,z93,z5,z6]),(1,[z130,z1,z2,z4,z5,z6])],[(1,[z0,z311,z1,z4,z5,z6]),(0,[z279,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z578,z5,z6]),(0,[z0,z1,z2,z4,z579,z5,z6]),(0,[z0,z1,z2,z4,z5,z580,z6])],[(0,[z17,z0,z23,z1,z2,z5,z6])],[(0,[z125,z0,z1,z2,z4,z495,z6]),(1,[z0,z334,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z419,z5,z6]),(0,[z0,z23,z1,z581,z2,z4,z6])],[(0,[z0,z1,z117,z4,z351,z5,z6])],[(0,[z251,z14,z0,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z143,z62,z6])],[(0,[z403,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z5,z6,z354]),(0,[z0,z1,z2,z4,z582,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z583])],[(0,[z164,z1,z108,z2,z4,z5,z6]),(0,[z0,z1,z2,z584,z4,z5,z6]),(0,[z0,z19,z1,z2,z5,z6,z585]),(0,[z0,z1,z2,z55,z390,z5,z6]),(0,[z0,z586,z1,z2,z4,z5,z6])],[(0,[z587,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z588,z5,z6]),(0,[z249,z11,z0,z1,z2,z4,z6])]],
   [[(0,[z0,z589,z1,z2,z4,z5,z6]),(0,[z17,z149,z0,z1,z2,z5,z6]),(1,[z0,z1,z2,z4,z582,z6])],[(0,[z0,z1,z2,z4,z5,z197,z6]),(0,[z508,z1,z2,z4,z5,z6,z24]),(0,[z0,z1,z2,z123,z5,z81,z6]),(0,[z106,z0,z1,z31,z4,z5,z6])],[(0,[z590,z0,z1,z2,z4,z5,z6]),(0,[z203,z0,z30,z1,z4,z5,z6]),(1,[z0,z19,z23,z1,z2,z6])],[(0,[z14,z0,z1,z4,z5,z6,z39]),(0,[z0,z1,z2,z20,z5,z6,z205]),(0,[z0,z1,z2,z591,z4,z5,z6])],[(0,[z203,z0,z1,z2,z4,z5,z47]),(0,[z0,z1,z592,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z593,z5,z6])],[(0,[z17,z0,z30,z1,z2,z5,z6]),(1,[z0,z1,z2,z362,z5,z6]),(0,[z294,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z542,z2,z4,z5,z6]),(0,[z0,z594,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z595]),(0,[z17,z255,z0,z1,z2,z5,z6])],[(1,[z14,z0,z1,z4,z5,z6]),(0,[z544,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z57]),(1,[z0,z1,z2,z4,z6,z282]),(0,[z106,z0,z1,z2,z260,z5,z6])],[],[(0,[z36,z0,z1,z2,z102,z5,z6]),(0,[z0,z19,z1,z2,z117,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z585]),(0,[z11,z0,z1,z2,z4,z109,z6])],[(0,[z293,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z596]),(0,[z0,z1,z2,z4,z5,z187,z6]),(0,[z11,z0,z1,z2,z4,z62,z6])],[(0,[z0,z597,z1,z2,z4,z5,z6]),(0,[z0,z452,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z598,z4,z5,z6])],[(0,[z0,z30,z1,z20,z4,z5,z6])],[(0,[z36,z0,z23,z1,z2,z4,z6]),(0,[z0,z30,z1,z4,z66,z5,z6]),(0,[z0,z30,z1,z22,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z599,z6])],[(0,[z0,z30,z1,z4,z600,z5,z6]),(0,[z0,z1,z2,z230,z4,z5,z6])]],
   [[(0,[z11,z0,z1,z2,z4,z6,z47]),(0,[z0,z1,z2,z97,z5,z56,z6])],[],[(0,[z25,z203,z1,z2,z4,z5,z6]),(0,[z11,z0,z1,z2,z4,z81,z6]),(0,[z0,z23,z1,z2,z123,z4,z6])],[(0,[z303,z0,z23,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z601,z6]),(0,[z0,z1,z2,z602,z4,z5,z6])],[(0,[z0,z23,z1,z2,z117,z4,z6]),(0,[z13,z0,z1,z2,z4,z5,z24]),(1,[z0,z1,z2,z20,z109,z6])],[(0,[z11,z0,z1,z2,z4,z102,z6]),(0,[z0,z1,z2,z4,z5,z603,z6]),(0,[z0,z1,z2,z123,z4,z5,z205])],[(0,[z1,z2,z117,z4,z102,z5,z6]),(0,[z149,z0,z1,z2,z4,z29,z6]),(0,[z0,z1,z2,z20,z123,z5,z6])],[(0,[z14,z0,z1,z43,z4,z5,z6]),(0,[z604,z0,z1,z2,z4,z5,z6])],[(0,[z125,z0,z1,z2,z535,z5,z6]),(0,[z0,z144,z1,z2,z4,z5,z24])],[(0,[z232,z0,z1,z2,z4,z5,z6]),(0,[z17,z0,z1,z2,z5,z6,z24]),(0,[z0,z1,z2,z4,z5,z6,z605])],[(0,[z14,z0,z1,z52,z4,z5,z6]),(0,[z0,z1,z606,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z607,z5,z6])],[(0,[z0,z1,z2,z4,z608,z5,z6])],[(0,[z0,z1,z2,z609,z4,z5,z6]),(0,[z14,z0,z1,z4,z5,z62,z6]),(0,[z0,z165,z1,z2,z4,z85,z6])],[(1,[z0,z561,z1,z4,z5,z6]),(0,[z0,z19,z1,z2,z4,z5,z6]),(0,[z0,z23,z1,z168,z2,z4,z6]),(0,[z0,z1,z592,z4,z390,z5,z6]),(0,[z610,z0,z1,z2,z4,z5,z6])],[(1,[z36,z1,z2,z117,z5,z6]),(0,[z0,z23,z1,z2,z49,z4,z6]),(0,[z106,z0,z1,z2,z4,z6,z34])],[(0,[z0,z30,z1,z108,z4,z5,z6]),(0,[z0,z30,z1,z4,z5,z21,z6])]],
   [[(0,[z0,z107,z19,z1,z2,z5,z6]),(0,[z323,z0,z23,z1,z2,z4,z6])],[(1,[z0,z366,z1,z4,z5,z6]),(0,[z0,z1,z383,z2,z4,z5,z6]),(0,[z14,z0,z1,z4,z5,z6,z47]),(0,[z0,z1,z2,z4,z5,z6,z611]),(0,[z0,z165,z1,z2,z4,z62,z6])],[(0,[z612,z0,z1,z2,z4,z5,z6]),(0,[z11,z61,z0,z1,z2,z4,z6]),(0,[z0,z19,z1,z2,z66,z5,z6]),(0,[z0,z1,z2,z4,z613,z5,z6])],[(0,[z0,z1,z2,z4,z614,z5,z6]),(0,[z14,z0,z1,z4,z5,z81,z6]),(0,[z0,z1,z2,z4,z5,z6,z468]),(0,[z0,z19,z1,z2,z413,z5,z6]),(0,[z11,z0,z1,z2,z4,z6,z34]),(0,[z0,z165,z23,z1,z2,z4,z6])],[(0,[z125,z92,z1,z2,z4,z5,z6]),(0,[z17,z203,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z388,z5,z6]),(1,[z0,z1,z22,z4,z5,z192])],[(0,[z17,z106,z0,z1,z2,z5,z6])],[(0,[z0,z1,z2,z4,z29,z62,z6]),(0,[z0,z23,z2,z4,z390,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z615])],[(0,[z0,z1,z2,z4,z474,z5,z6]),(0,[z17,z0,z19,z1,z2,z5,z6])],[(0,[z0,z92,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z616]),(0,[z0,z1,z617,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z4,z5,z6]),(0,[z0,z1,z2,z433,z4,z5,z6])],[(1,[z0,z1,z2,z408,z5,z6]),(1,[z0,z1,z2,z4,z472,z6]),(0,[z618,z0,z1,z2,z4,z5,z6])],[(0,[z1,z104,z2,z4,z5,z99,z6]),(0,[z25,z13,z0,z1,z2,z4,z5]),(0,[z17,z0,z1,z15,z2,z5,z6])],[(0,[z11,z0,z92,z1,z2,z4,z6]),(0,[z17,z0,z1,z2,z5,z470,z6]),(0,[z0,z1,z4,z5,z344,z7,z6]),(0,[z0,z1,z2,z4,z5,z6,z619]),(0,[z159,z0,z1,z2,z4,z5,z205])],[(0,[z556,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z390,z5,z197,z6])],[(0,[z0,z1,z15,z2,z257,z5,z6]),(0,[z0,z1,z2,z4,z66,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z620])],[(0,[z621,z0,z1,z2,z4,z5,z6]),(0,[z0,z19,z1,z2,z140,z5,z6]),(0,[z0,z1,z2,z4,z5,z622,z6])],[(0,[z0,z1,z2,z4,z143,z12,z6]),(0,[z0,z1,z2,z4,z5,z623,z6]),(0,[z624,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z323,z14,z0,z1,z4,z5,z6]),(0,[z0,z30,z144,z1,z4,z5,z6])],[(0,[z0,z1,z625,z108,z2,z4,z6]),(0,[z0,z23,z1,z2,z4,z608,z6])],[(0,[z17,z0,z1,z2,z390,z5,z6])],[(0,[z203,z0,z1,z2,z4,z5,z6]),(0,[z17,z0,z1,z2,z85,z5,z6]),(0,[z0,z19,z1,z2,z5,z21,z6]),(0,[z0,z1,z2,z4,z5,z626,z6])],[(1,[z0,z1,z625,z2,z4,z6]),(0,[z14,z0,z1,z4,z5,z6,z34]),(0,[z232,z17,z0,z1,z2,z5,z6]),(0,[z17,z0,z1,z2,z5,z56,z6]),(0,[z0,z359,z1,z2,z4,z5,z6]),(0,[z627,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z628]),(1,[z0,z1,z2,z4,z346,z6]),(0,[z191,z0,z19,z1,z2,z5,z6]),(1,[z0,z1,z592,z4,z5,z6]),(1,[z0,z1,z2,z320,z5,z6]),(0,[z0,z1,z629,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z630])],[(0,[z631,z0,z1,z2,z4,z5,z6]),(0,[z0,z520,z1,z2,z4,z5,z6])],[(0,[z0,z632,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z633]),(0,[z0,z1,z22,z2,z4,z5,z192])],[(0,[z164,z17,z0,z1,z2,z5,z6]),(0,[z293,z1,z2,z4,z102,z5,z6])],[(0,[z634,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z635,z6]),(0,[z0,z1,z2,z4,z5,z636,z6]),(0,[z0,z1,z2,z4,z637,z5,z6])],[(0,[z0,z1,z2,z4,z5,z638,z6]),(0,[z0,z1,z2,z4,z488,z5,z6]),(0,[z11,z0,z1,z2,z4,z390,z6]),(0,[z0,z1,z2,z4,z639,z5,z6])],[],[(0,[z125,z0,z108,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z379,z6]),(0,[z0,z1,z2,z640,z4,z5,z6]),(0,[z0,z641,z1,z2,z4,z5,z6]),(0,[z642,z0,z1,z2,z4,z5,z6])],[(0,[z0,z643,z1,z2,z4,z5,z6]),(0,[z25,z11,z0,z1,z2,z4,z6]),(0,[z0,z311,z1,z4,z5,z6,z47]),(0,[z0,z19,z1,z2,z5,z99,z6]),(0,[z0,z1,z2,z4,z369,z56,z6]),(0,[z0,z1,z2,z4,z644,z5,z6])],[(0,[z125,z0,z23,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z29,z6,z34]),(1,[z0,z1,z4,z5,z46,z6]),(1,[z11,z0,z19,z1,z2,z6]),(0,[z11,z0,z1,z2,z4,z33,z6]),(1,[z0,z356,z1,z4,z5,z6]),(0,[z0,z40,z1,z48,z4,z5,z6]),(0,[z0,z1,z2,z4,z645,z5,z6]),(0,[z130,z1,z2,z4,z5,z6,z39]),(0,[z159,z0,z1,z492,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z21,z6])],[(0,[z646,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z29,z5,z228,z6])]],
   [[(0,[z14,z0,z23,z1,z2,z4,z6]),(1,[z0,z110,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z6,z647]),(0,[z0,z1,z2,z4,z5,z431,z6]),(1,[z112,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z648,z4,z5,z6]),(0,[z0,z165,z1,z52,z4,z5,z6]),(0,[z113,z0,z1,z2,z4,z5,z6])],[(0,[z649,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z650,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z29,z143,z6]),(0,[z0,z107,z30,z1,z4,z5,z6])],[(0,[z0,z30,z1,z43,z4,z5,z6]),(0,[z651,z0,z1,z2,z4,z5,z6]),(0,[z0,z19,z1,z2,z109,z5,z6]),(0,[z0,z165,z1,z4,z5,z62,z6])],[(0,[z0,z1,z2,z652,z4,z5,z6]),(0,[z0,z1,z2,z4,z472,z5,z6]),(0,[z0,z1,z2,z4,z369,z5,z6])],[(0,[z17,z0,z1,z2,z571,z5,z6]),(1,[z0,z23,z2,z4,z390,z6]),(1,[z159,z0,z1,z2,z5,z205])],[(0,[z17,z0,z1,z104,z2,z5,z6]),(0,[z0,z1,z4,z388,z66,z5,z6]),(0,[z653,z0,z1,z2,z4,z5,z6]),(0,[z0,z237,z1,z2,z4,z5,z6])],[(0,[z654,z0,z1,z2,z4,z5,z6]),(1,[z0,z305,z1,z2,z5,z6]),(0,[z11,z0,z1,z48,z2,z4,z6])],[(0,[z655,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z117,z93,z5,z6]),(0,[z0,z1,z2,z4,z5,z99,z6]),(0,[z17,z0,z30,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z184]),(0,[z0,z1,z2,z123,z93,z5,z6]),(1,[z0,z1,z2,z4,z418,z6])],[(0,[z0,z1,z656,z2,z4,z5,z6]),(0,[z11,z0,z1,z2,z4,z85,z6]),(0,[z0,z308,z23,z1,z2,z4,z6]),(0,[z657,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z658])],[(0,[z17,z0,z107,z1,z2,z5,z6]),(0,[z659,z0,z1,z2,z4,z5,z6])],[(0,[z25,z0,z19,z1,z2,z5,z6]),(0,[z106,z0,z23,z1,z2,z4,z6]),(0,[z0,z1,z660,z2,z4,z5,z6]),(0,[z661,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z662,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z663,z6]),(0,[z0,z1,z2,z664,z4,z5,z6])],[(0,[z0,z1,z2,z4,z109,z5,z6])],[(0,[z0,z1,z2,z307,z4,z5,z6])],[(0,[z14,z0,z1,z4,z5,z12,z6]),(0,[z0,z665,z1,z2,z4,z5,z6]),(0,[z14,z0,z1,z4,z5,z33,z6]),(1,[z11,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z6,z215,z24])]],
   [[(0,[z0,z19,z1,z108,z2,z5,z6]),(0,[z14,z14,z0,z1,z4,z5,z6]),(0,[z17,z0,z1,z2,z5,z6,z205]),(0,[z0,z1,z2,z4,z666,z5,z6]),(0,[z11,z0,z23,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z6,z667])],[(0,[z60,z1,z104,z2,z4,z5,z6]),(0,[z25,z1,z2,z4,z5,z6,z47]),(0,[z159,z0,z23,z1,z2,z4,z6]),(1,[z508,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z129,z6]),(0,[z0,z1,z2,z20,z109,z5,z6])],[],[(0,[z60,z0,z1,z52,z4,z5,z6]),(1,[z0,z30,z23,z1,z4,z6]),(0,[z668,z0,z1,z2,z4,z5,z6])],[(0,[z26,z0,z1,z2,z234,z5,z6]),(0,[z669,z0,z1,z2,z4,z5,z6]),(0,[z0,z40,z30,z1,z4,z5,z6])],[(0,[z60,z0,z1,z4,z5,z62,z6]),(0,[z670,z0,z1,z2,z4,z5,z6])],[(1,[z293,z1,z2,z102,z5,z6]),(0,[z279,z17,z0,z1,z2,z5,z6])],[(0,[z202,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z415,z5,z6]),(1,[z149,z1,z2,z4,z29,z6]),(0,[z11,z149,z0,z1,z2,z4,z6]),(0,[z17,z0,z1,z2,z5,z192,z6])],[(0,[z14,z0,z1,z1,z4,z5,z6]),(0,[z0,z394,z23,z1,z2,z4,z6])],[(0,[z61,z0,z23,z1,z2,z4,z6]),(0,[z0,z1,z671,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z147,z6])],[(0,[z0,z1,z2,z672,z4,z5,z6]),(0,[z159,z0,z1,z2,z4,z582,z6])],[(0,[z164,z0,z92,z2,z4,z5,z6]),(0,[z0,z561,z1,z108,z4,z5,z6]),(0,[z14,z293,z0,z1,z4,z5,z6]),(1,[z0,z1,z4,z351,z5,z6])],[(0,[z0,z1,z2,z4,z673,z5,z6]),(0,[z456,z14,z0,z1,z4,z5,z6]),(0,[z11,z0,z30,z1,z2,z4,z6]),(0,[z0,z674,z1,z2,z4,z5,z6])],[(0,[z0,z30,z1,z606,z4,z5,z6]),(1,[z0,z19,z1,z2,z5,z6])],[(0,[z0,z1,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z675,z4,z5,z6]),(1,[z72,z0,z1,z2,z5,z6]),(1,[z0,z1,z48,z49,z5,z6])],[(1,[z0,z1,z2,z4,z143,z21])]],
   [[(0,[z0,z1,z2,z4,z5,z676,z6]),(0,[z0,z1,z2,z535,z4,z5,z6]),(0,[z25,z0,z1,z2,z4,z421,z6]),(0,[z11,z14,z0,z1,z4,z5,z6])],[(0,[z0,z30,z1,z4,z5,z7,z6]),(0,[z0,z19,z144,z1,z2,z5,z6])],[(0,[z0,z1,z2,z4,z677,z5,z6]),(0,[z678,z0,z1,z2,z4,z5,z6]),(0,[z61,z149,z1,z2,z4,z5,z6])],[(0,[z0,z30,z1,z4,z5,z6,z183]),(0,[z0,z1,z15,z2,z4,z231,z6]),(0,[z17,z0,z165,z1,z2,z5,z6]),(0,[z17,z0,z1,z2,z123,z5,z6]),(0,[z0,z19,z2,z43,z4,z5,z6]),(0,[z0,z1,z2,z4,z679,z5,z6])],[(0,[z0,z1,z2,z4,z680,z5,z6]),(0,[z681,z0,z1,z2,z4,z5,z6]),(0,[z0,z682,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z683,z5,z6]),(0,[z106,z0,z1,z2,z4,z143,z6])],[(0,[z0,z1,z2,z4,z5,z6,z684]),(0,[z0,z1,z2,z4,z5,z685,z6])],[(0,[z16,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z581,z2,z4,z5,z6]),(0,[z0,z686,z1,z2,z4,z5,z6])],[],[(0,[z0,z107,z1,z2,z49,z5,z6])],[(0,[z0,z1,z2,z4,z5,z687,z6]),(0,[z14,z0,z40,z1,z4,z5,z6]),(0,[z11,z0,z1,z2,z4,z143,z6]),(0,[z0,z1,z2,z4,z5,z688,z6])],[(0,[z689,z0,z1,z2,z4,z5,z6]),(0,[z541,z0,z1,z2,z4,z5,z6])],[(0,[z690,z0,z1,z2,z4,z5,z6]),(0,[z0,z30,z23,z1,z2,z4,z6])],[(0,[z11,z0,z1,z473,z2,z4,z6])],[(0,[z368,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z96,z6]),(0,[z691,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z62,z6,z39]),(0,[z0,z1,z2,z4,z5,z692,z6])],[(1,[z0,z1,z2,z4,z37,z6]),(0,[z25,z0,z1,z2,z4,z5,z47])],[(0,[z63,z0,z1,z2,z4,z5,z6]),(0,[z17,z0,z1,z2,z49,z5,z6]),(0,[z0,z1,z2,z20,z4,z5,z6])]],
   [[(0,[z125,z0,z1,z2,z408,z5,z6]),(0,[z693,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z195,z6])],[(0,[z0,z1,z2,z694,z4,z5,z6]),(0,[z0,z1,z2,z4,z600,z5,z6]),(0,[z0,z30,z1,z4,z5,z6,z39]),(0,[z416,z0,z1,z2,z4,z5,z6]),(0,[z13,z0,z23,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z695,z5,z6]),(0,[z0,z1,z2,z4,z5,z696,z6])],[(1,[z0,z1,z2,z4,z421,z6])],[(0,[z0,z144,z108,z2,z4,z5,z6]),(0,[z14,z0,z1,z140,z4,z5,z6]),(0,[z0,z1,z471,z43,z4,z5,z6])],[(0,[z36,z0,z19,z1,z2,z5,z6])],[(0,[z17,z36,z0,z1,z2,z5,z6]),(0,[z0,z19,z1,z2,z5,z7,z6]),(0,[z0,z697,z1,z2,z4,z5,z6])],[(1,[z11,z0,z23,z2,z4,z6]),(0,[z0,z23,z1,z2,z4,z6,z516]),(0,[z0,z23,z1,z2,z4,z6,z205]),(0,[z159,z0,z1,z2,z4,z5,z81])],[(0,[z14,z0,z1,z286,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z298,z6]),(0,[z0,z557,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z85,z6,z34]),(0,[z0,z698,z1,z2,z4,z5,z6])],[(0,[z0,z1,z542,z108,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z6,z699]),(0,[z0,z1,z2,z700,z4,z5,z6])],[(0,[z0,z1,z625,z2,z4,z5,z6]),(0,[z60,z0,z23,z1,z2,z4,z6]),(0,[z0,z1,z2,z102,z5,z6,z205]),(0,[z0,z1,z2,z123,z102,z5,z6])],[(0,[z92,z1,z2,z4,z5,z99,z6]),(0,[z0,z1,z2,z4,z5,z701,z6]),(0,[z0,z1,z15,z2,z4,z5,z6]),(0,[z0,z30,z1,z4,z5,z33,z6]),(0,[z702,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z703,z4,z5,z6]),(0,[z11,z203,z0,z1,z2,z4,z6]),(1,[z17,z0,z2,z66,z5,z6]),(0,[z0,z40,z1,z2,z49,z5,z6])],[(0,[z0,z23,z1,z2,z140,z4,z6]),(0,[z0,z1,z2,z4,z704,z5,z6]),(0,[z0,z1,z2,z4,z705,z5,z6]),(0,[z11,z106,z0,z1,z2,z4,z6])],[(0,[z1,z2,z4,z5,z99,z6,z47]),(0,[z0,z356,z1,z2,z4,z5,z6]),(0,[z0,z23,z1,z2,z4,z192,z6]),(0,[z112,z0,z1,z2,z4,z6,z24]),(0,[z0,z1,z4,z93,z5,z6,z39]),(0,[z0,z1,z52,z22,z4,z5,z6])],[(0,[z11,z0,z19,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z706,z6])],[(0,[z549,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z104,z22,z4,z5,z6]),(0,[z0,z1,z2,z4,z126,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z292,z0,z1,z625,z2,z4]),(0,[z707,z0,z1,z2,z4,z6]),(0,[z17,z0,z1,z2,z126,z6]),(0,[z0,z1,z2,z708,z5,z6])],[(0,[z0,z217,z296,z4,z5,z6]),(0,[z17,z0,z1,z2,z5,z709]),(0,[z0,z1,z4,z5,z6,z710])],[(0,[z0,z1,z711,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z712]),(0,[z0,z713,z1,z2,z5,z6]),(0,[z106,z0,z30,z1,z4,z34])],[(0,[z11,z0,z311,z1,z4,z6]),(0,[z0,z444,z305,z1,z2,z6]),(0,[z0,z359,z1,z2,z172,z6]),(0,[z113,z130,z1,z4,z5,z39])],[(0,[z0,z1,z2,z714,z5,z6]),(0,[z0,z30,z1,z535,z5,z6]),(0,[z0,z1,z4,z349,z62,z6]),(0,[z293,z23,z1,z2,z102,z6]),(0,[z270,z1,z2,z102,z5,z6]),(0,[z715,z0,z1,z4,z5,z6]),(0,[z716,z0,z1,z4,z5,z6]),(0,[z717,z0,z1,z2,z5,z6]),(0,[z0,z718,z1,z4,z5,z6])],[(0,[z0,z1,z719,z2,z5,z6]),(0,[z720,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z721,z6]),(0,[z0,z23,z1,z2,z234,z6]),(0,[z0,z1,z2,z157,z5,z6]),(0,[z0,z1,z194,z4,z29,z6]),(0,[z25,z1,z2,z157,z5,z47]),(0,[z0,z1,z722,z4,z5,z6]),(0,[z0,z1,z88,z4,z582,z6])],[(0,[z0,z1,z2,z4,z723,z6]),(0,[z624,z1,z2,z4,z29,z6]),(0,[z0,z1,z2,z4,z6,z724]),(0,[z14,z0,z1,z4,z5,z725]),(0,[z11,z0,z1,z22,z4,z192]),(0,[z0,z1,z2,z607,z109,z6]),(0,[z0,z1,z2,z4,z143,z350])],[(0,[z17,z0,z1,z2,z379,z6]),(0,[z0,z726,z1,z2,z4,z6]),(0,[z14,z0,z1,z4,z727,z6]),(0,[z0,z1,z728,z4,z5,z6])],[(0,[z0,z23,z1,z216,z2,z6]),(0,[z92,z729,z2,z4,z5,z6]),(0,[z730,z0,z1,z2,z5,z6]),(0,[z0,z731,z1,z2,z5,z6])],[(0,[z11,z0,z1,z2,z535,z6]),(0,[z0,z732,z1,z2,z4,z6]),(0,[z0,z1,z2,z733,z5,z6]),(0,[z207,z0,z1,z2,z4,z469]),(0,[z0,z1,z734,z4,z5,z6]),(0,[z0,z1,z2,z735,z5,z6]),(0,[z0,z1,z2,z4,z147,z6])],[(0,[z0,z19,z471,z43,z5,z6]),(0,[z159,z0,z23,z1,z2,z205])],[(0,[z0,z1,z2,z234,z5,z6]),(0,[z0,z736,z334,z4,z5,z6]),(0,[z14,z0,z1,z737,z5,z6]),(0,[z0,z1,z75,z4,z5,z6]),(0,[z11,z0,z1,z2,z738,z6]),(0,[z11,z0,z1,z4,z431,z6]),(0,[z0,z1,z2,z5,z6,z739])],[(0,[z0,z1,z252,z4,z495,z6]),(0,[z740,z0,z1,z2,z4,z6]),(0,[z11,z72,z0,z1,z2,z6])],[(0,[z0,z366,z1,z542,z4,z5]),(0,[z0,z1,z2,z5,z6,z741]),(0,[z0,z1,z2,z742,z5,z6]),(0,[z0,z19,z1,z351,z5,z6]),(0,[z743,z0,z1,z2,z5,z6]),(0,[z11,z0,z1,z2,z4,z744]),(0,[z0,z1,z8,z5,z6,z39]),(0,[z0,z107,z1,z2,z209,z6])],[(0,[z0,z745,z1,z4,z5,z6])],[(0,[z0,z285,z1,z2,z117,z6]),(0,[z297,z0,z1,z4,z62,z6]),(0,[z17,z0,z1,z5,z431,z6]),(0,[z11,z1,z2,z4,z6,z236]),(0,[z0,z1,z2,z4,z746,z6]),(0,[z0,z747,z1,z2,z5,z6])]],
   [[],[(0,[z0,z1,z4,z5,z431,z6]),(0,[z0,z30,z1,z5,z748,z6])],[(0,[z0,z749,z1,z4,z5,z6]),(0,[z14,z0,z519,z4,z5,z6]),(0,[z0,z30,z1,z4,z68,z6]),(0,[z0,z1,z2,z5,z750,z6]),(0,[z95,z1,z606,z4,z5,z6]),(0,[z0,z1,z751,z4,z5,z6]),(0,[z0,z1,z2,z83,z5,z6]),(0,[z0,z107,z1,z2,z82,z6]),(0,[z130,z1,z2,z752,z5,z6])],[(0,[z0,z561,z23,z1,z4,z6]),(0,[z0,z1,z2,z4,z753,z6]),(0,[z0,z754,z1,z2,z5,z6]),(0,[z755,z0,z217,z2,z5,z6]),(0,[z323,z0,z1,z4,z85,z6]),(0,[z17,z0,z1,z2,z6,z184]),(0,[z0,z19,z1,z2,z756,z6]),(0,[z0,z557,z1,z2,z5,z329]),(0,[z0,z1,z757,z4,z5,z6]),(0,[z0,z1,z135,z49,z5,z6])],[(0,[z292,z0,z19,z1,z2,z5]),(0,[z0,z758,z2,z4,z5,z6]),(0,[z0,z759,z217,z2,z4,z6]),(0,[z0,z19,z1,z22,z5,z192]),(0,[z0,z1,z760,z4,z5,z6]),(0,[z130,z1,z48,z4,z5,z6])],[(0,[z0,z1,z761,z4,z5,z6]),(0,[z0,z1,z2,z4,z762,z6]),(0,[z763,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z764,z6]),(0,[z0,z1,z2,z5,z6,z765]),(0,[z0,z1,z766,z4,z5,z6])],[(0,[z0,z1,z4,z5,z767,z6]),(0,[z19,z1,z2,z5,z6,z436])],[(0,[z0,z1,z2,z4,z495,z6]),(0,[z0,z366,z23,z1,z4,z6]),(0,[z0,z305,z1,z2,z316,z6]),(0,[z768,z30,z1,z4,z5,z6]),(0,[z0,z19,z1,z2,z769,z6]),(0,[z0,z19,z1,z2,z418,z6]),(0,[z0,z1,z2,z4,z770,z6]),(0,[z0,z771,z1,z2,z4,z6])],[(0,[z0,z772,z2,z4,z5,z6]),(0,[z151,z1,z4,z5,z6,z236])],[(0,[z0,z217,z2,z4,z5,z6]),(0,[z25,z217,z2,z4,z5,z47]),(0,[z0,z1,z2,z4,z773,z6]),(0,[z17,z0,z1,z2,z774,z6]),(0,[z0,z19,z1,z2,z6,z282]),(0,[z1,z2,z4,z775,z5,z6]),(0,[z113,z0,z1,z4,z5,z776])],[(0,[z0,z1,z2,z4,z777,z6]),(0,[z0,z778,z1,z2,z5,z6]),(0,[z0,z19,z23,z2,z390,z6]),(0,[z0,z107,z1,z2,z33,z6]),(0,[z0,z1,z4,z5,z779,z6])],[(0,[z0,z19,z310,z2,z5,z6]),(0,[z0,z1,z780,z4,z5,z6]),(0,[z549,z416,z1,z2,z4,z6]),(0,[z0,z1,z2,z781,z5,z6])],[(0,[z0,z1,z2,z782,z4,z6]),(0,[z11,z0,z1,z252,z4,z6]),(0,[z11,z17,z0,z30,z1,z6]),(0,[z783,z0,z1,z2,z4,z6])],[],[(0,[z14,z0,z1,z625,z4,z6]),(0,[z292,z0,z144,z2,z4,z5]),(0,[z0,z1,z2,z4,z784,z6]),(0,[z1,z2,z4,z5,z99,z100]),(0,[z0,z23,z1,z385,z4,z6]),(0,[z0,z1,z785,z2,z4,z6]),(0,[z0,z1,z2,z230,z109,z6]),(0,[z0,z1,z4,z5,z6,z786])],[(0,[z763,z0,z217,z2,z4,z6]),(0,[z0,z165,z19,z1,z62,z6]),(0,[z787,z1,z2,z4,z5,z6])]],
   [[(0,[z403,z202,z0,z1,z2,z6]),(0,[z0,z1,z788,z4,z5,z6]),(0,[z0,z1,z2,z4,z789,z6]),(0,[z0,z790,z1,z4,z5,z6]),(0,[z508,z19,z1,z2,z5,z6]),(0,[z0,z19,z1,z2,z129,z6]),(0,[z0,z1,z2,z4,z6,z791]),(0,[z0,z23,z1,z2,z6,z354]),(0,[z0,z1,z2,z4,z208,z34]),(0,[z0,z1,z52,z4,z613,z6])],[(0,[z14,z0,z594,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z436]),(0,[z0,z1,z2,z792,z5,z6]),(0,[z0,z1,z2,z5,z6,z793]),(0,[z0,z1,z48,z49,z129,z6])],[(0,[z11,z0,z1,z2,z157,z6]),(0,[z0,z444,z19,z1,z2,z6]),(0,[z11,z0,z2,z4,z503,z6])],[(0,[z11,z0,z1,z2,z6,z238]),(0,[z130,z1,z2,z794,z5,z6])],[(0,[z0,z1,z795,z4,z5,z6]),(0,[z14,z0,z1,z137,z5,z6]),(0,[z17,z0,z1,z2,z147,z6]),(0,[z796,z1,z2,z4,z5,z6]),(0,[z13,z0,z2,z4,z5,z797]),(0,[z0,z285,z1,z2,z20,z6])],[(0,[z292,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z798,z5,z6]),(0,[z0,z30,z1,z280,z5,z6]),(0,[z0,z1,z75,z97,z5,z6]),(0,[z0,z1,z83,z93,z5,z6])],[(0,[z0,z799,z1,z4,z5,z6]),(0,[z26,z1,z140,z253,z5,z6]),(0,[z149,z19,z1,z2,z29,z6]),(0,[z0,z1,z196,z4,z411,z6]),(0,[z159,z0,z1,z2,z195,z205])],[(0,[z0,z800,z2,z4,z5,z6]),(0,[z0,z1,z2,z801,z5,z6]),(0,[z0,z1,z2,z802,z5,z6])],[(0,[z14,z0,z609,z4,z5,z6]),(0,[z11,z0,z19,z2,z43,z6])],[(0,[z0,z1,z2,z803,z5,z6]),(0,[z0,z144,z334,z2,z4,z5]),(0,[z0,z1,z296,z4,z411,z6]),(0,[z0,z1,z2,z804,z4,z6]),(0,[z0,z1,z4,z5,z6,z805])],[(0,[z0,z19,z1,z252,z5,z6]),(0,[z11,z0,z1,z4,z351,z6]),(0,[z806,z0,z1,z2,z5,z6]),(0,[z323,z0,z1,z4,z426,z6]),(0,[z130,z30,z1,z4,z5,z6]),(0,[z17,z0,z1,z807,z5,z6]),(0,[z808,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z6,z809]),(0,[z0,z810,z1,z4,z5,z6])],[(0,[z0,z1,z2,z4,z811,z6]),(0,[z812,z1,z2,z4,z5,z6]),(0,[z813,z0,z1,z2,z4,z6])],[(0,[z0,z1,z814,z2,z4,z6]),(0,[z0,z1,z2,z815,z5,z6]),(0,[z0,z1,z2,z5,z816,z6]),(0,[z0,z817,z1,z2,z5,z6]),(1,[z0,z1,z2,z818,z6])],[(0,[z0,z1,z296,z221,z5,z6])],[(0,[z819,z0,z1,z4,z5,z6]),(0,[z820,z0,z1,z4,z5,z6]),(0,[z0,z821,z334,z2,z5,z6]),(0,[z0,z19,z1,z2,z316,z6]),(0,[z0,z1,z2,z4,z6,z822]),(0,[z0,z19,z1,z2,z143,z21]),(0,[z0,z23,z592,z4,z390,z6]),(0,[z0,z23,z2,z4,z546,z6])],[(0,[z0,z1,z823,z2,z5,z6]),(0,[z0,z1,z336,z4,z824,z6]),(0,[z11,z0,z1,z2,z415,z6]),(0,[z825,z0,z217,z4,z5,z6]),(0,[z14,z427,z0,z4,z5,z6]),(0,[z13,z0,z2,z4,z5,z24]),(0,[z0,z1,z2,z826,z4,z6])]],
   [[(0,[z0,z30,z1,z5,z6,z354]),(0,[z0,z1,z4,z419,z187,z6]),(0,[z11,z0,z2,z4,z6,z524]),(0,[z11,z0,z1,z371,z4,z6]),(0,[z0,z1,z2,z827,z5,z6]),(0,[z0,z828,z1,z2,z4,z6])],[(0,[z0,z311,z23,z1,z4,z6]),(0,[z829,z0,z1,z4,z5,z6]),(0,[z17,z0,z1,z830,z5,z6]),(0,[z831,z1,z2,z4,z5,z6]),(0,[z0,z359,z1,z2,z531,z6]),(0,[z0,z832,z23,z1,z4,z6]),(0,[z0,z2,z4,z5,z797,z24]),(0,[z0,z1,z2,z818,z33,z6])],[(0,[z0,z1,z2,z4,z833,z6]),(0,[z834,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z320,z418,z6]),(0,[z0,z835,z1,z4,z5,z6])],[(0,[z0,z1,z836,z4,z5,z6]),(0,[z0,z1,z2,z4,z837,z6]),(0,[z0,z19,z1,z296,z5,z6]),(0,[z0,z444,z1,z2,z4,z6]),(0,[z0,z30,z1,z4,z582,z6]),(0,[z17,z831,z1,z2,z5,z6]),(0,[z0,z1,z473,z4,z85,z6]),(1,[z0,z1,z2,z4,z838])],[(0,[z17,z403,z0,z1,z2,z6]),(0,[z0,z561,z1,z625,z4,z6]),(0,[z0,z839,z1,z4,z5,z6]),(0,[z245,z0,z1,z4,z5,z468]),(0,[z0,z30,z19,z23,z1,z6]),(0,[z17,z0,z1,z840,z5,z6]),(0,[z0,z841,z1,z4,z5,z6]),(0,[z0,z356,z23,z1,z4,z6]),(0,[z0,z1,z49,z781,z5,z6]),(0,[z0,z1,z842,z4,z5,z6])],[(0,[z0,z1,z4,z5,z6,z843]),(0,[z0,z1,z2,z4,z844,z6]),(0,[z0,z1,z845,z4,z5,z6])],[(0,[z14,z0,z1,z542,z4,z5]),(0,[z0,z1,z2,z846,z5,z6]),(0,[z0,z847,z1,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z848]),(0,[z0,z1,z2,z4,z5,z797]),(0,[z0,z459,z1,z4,z62,z6]),(0,[z0,z1,z52,z4,z849,z6]),(0,[z0,z1,z4,z850,z5,z6])],[(0,[z164,z19,z108,z2,z5,z6]),(0,[z851,z0,z1,z2,z5,z6]),(0,[z125,z92,z2,z4,z379,z6]),(0,[z324,z0,z1,z2,z5,z105])],[(0,[z164,z334,z2,z4,z5,z6]),(0,[z0,z1,z2,z852,z5,z6]),(0,[z0,z1,z2,z253,z68,z6]),(0,[z0,z1,z2,z853,z5,z6]),(0,[z0,z30,z1,z362,z5,z6]),(0,[z101,z0,z1,z2,z33,z6]),(0,[z0,z1,z2,z854,z5,z6]),(0,[z855,z0,z1,z4,z5,z6])],[(0,[z856,z0,z1,z4,z5,z6]),(0,[z0,z1,z2,z137,z316,z6]),(0,[z857,z30,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z858,z6]),(0,[z11,z0,z1,z492,z4,z6]),(0,[z79,z0,z23,z2,z4,z6])],[(0,[z0,z1,z542,z2,z4,z5]),(0,[z0,z1,z859,z4,z5,z6]),(0,[z0,z1,z2,z5,z860,z6]),(0,[z0,z30,z1,z4,z6,z282])],[(0,[z0,z30,z23,z4,z390,z6]),(0,[z17,z0,z1,z861,z5,z6]),(0,[z17,z151,z0,z1,z5,z6]),(0,[z0,z19,z1,z2,z472,z6]),(0,[z0,z1,z22,z4,z5,z776])],[(0,[z862,z0,z1,z2,z5,z6]),(0,[z0,z863,z1,z2,z4,z6]),(0,[z0,z1,z864,z2,z5,z6]),(0,[z11,z14,z0,z23,z4,z6]),(0,[z508,z1,z4,z5,z6,z171])],[(0,[z125,z92,z383,z4,z5,z6]),(0,[z621,z0,z30,z4,z5,z6]),(0,[z508,z14,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z865,z6]),(0,[z866,z0,z1,z2,z5,z6]),(0,[z0,z1,z31,z20,z4,z6])],[(0,[z1,z729,z2,z4,z5,z6]),(0,[z79,z0,z30,z4,z5,z6]),(0,[z867,z0,z1,z2,z5,z6])],[(0,[z11,z0,z561,z1,z4,z6]),(0,[z1,z868,z140,z4,z5,z6]),(0,[z14,z0,z650,z4,z5,z6]),(0,[z159,z0,z30,z1,z5,z205]),(0,[z0,z1,z2,z5,z869,z205])]],
   [[(0,[z26,z1,z868,z4,z5,z6]),(0,[z0,z870,z1,z4,z5,z6]),(0,[z0,z19,z2,z645,z5,z6]),(0,[z112,z72,z0,z1,z2,z6]),(0,[z0,z1,z871,z4,z5,z6]),(0,[z0,z1,z2,z872,z5,z6]),(0,[z0,z641,z1,z52,z4,z6])],[(0,[z292,z202,z0,z1,z2,z5]),(0,[z36,z1,z2,z117,z37,z6]),(0,[z25,z1,z2,z4,z411,z47]),(0,[z103,z0,z1,z4,z5,z429]),(0,[z14,z0,z4,z5,z6,z630]),(0,[z14,z0,z700,z4,z5,z6]),(0,[z0,z1,z2,z4,z873,z6]),(0,[z130,z1,z2,z4,z874,z6])],[(0,[z0,z1,z2,z875,z5,z6]),(0,[z25,z1,z2,z4,z5,z876]),(0,[z11,z0,z30,z23,z4,z6]),(0,[z0,z1,z2,z5,z748,z6]),(0,[z0,z1,z4,z5,z877,z6]),(0,[z0,z1,z2,z878,z4,z6]),(0,[z0,z285,z1,z2,z93,z6])],[(0,[z60,z1,z4,z695,z5,z6]),(0,[z0,z23,z1,z592,z4,z6]),(0,[z112,z1,z2,z4,z6,z236]),(0,[z0,z165,z1,z4,z62,z6])],[(0,[z0,z19,z1,z625,z2,z6]),(0,[z36,z23,z1,z2,z117,z6]),(0,[z0,z23,z1,z4,z46,z6]),(0,[z11,z14,z0,z1,z4,z6]),(0,[z14,z0,z1,z5,z197,z6]),(0,[z17,z0,z23,z2,z66,z6]),(0,[z159,z0,z1,z88,z5,z205])],[(0,[z11,z0,z366,z1,z4,z6]),(0,[z0,z1,z383,z4,z379,z6]),(0,[z60,z19,z1,z104,z5,z6]),(0,[z0,z1,z2,z221,z5,z6]),(0,[z0,z1,z2,z879,z5,z6]),(0,[z25,z1,z2,z221,z5,z47]),(0,[z0,z880,z1,z4,z5,z6]),(0,[z541,z0,z1,z2,z5,z585]),(0,[z13,z11,z0,z2,z4,z24])],[(0,[z0,z1,z2,z881,z5,z6]),(0,[z0,z1,z2,z882,z5,z6])],[(0,[z0,z30,z1,z20,z109,z6]),(0,[z0,z1,z4,z85,z118,z6]),(0,[z0,z19,z1,z2,z346,z6]),(0,[z0,z19,z1,z492,z5,z6]),(0,[z0,z1,z2,z4,z21,z516]),(0,[z427,z0,z107,z1,z2,z6])],[(0,[z14,z0,z1,z216,z5,z6]),(0,[z17,z14,z0,z19,z5,z6]),(0,[z226,z0,z1,z600,z5,z6]),(0,[z0,z30,z4,z5,z6,z524]),(0,[z0,z1,z492,z4,z5,z6])],[(0,[z0,z1,z2,z4,z883,z6]),(0,[z341,z1,z2,z117,z5,z6]),(0,[z0,z1,z2,z4,z884,z6]),(0,[z17,z0,z567,z2,z5,z6])],[(0,[z11,z0,z30,z1,z4,z6]),(0,[z14,z0,z185,z4,z5,z6]),(0,[z14,z0,z1,z5,z6,z57]),(0,[z0,z1,z2,z4,z885,z6])],[(0,[z0,z1,z886,z4,z5,z6]),(0,[z0,z23,z1,z2,z260,z6])],[(0,[z0,z561,z1,z542,z4,z5]),(0,[z0,z1,z887,z4,z5,z6]),(0,[z14,z0,z1,z220,z5,z6]),(0,[z755,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z888,z5,z6]),(0,[z113,z0,z1,z280,z5,z39])],[(0,[z0,z759,z1,z2,z4,z6]),(0,[z0,z1,z2,z5,z6,z889])],[(0,[z0,z23,z1,z542,z2,z4]),(0,[z60,z1,z606,z4,z5,z6]),(0,[z60,z0,z1,z4,z200,z6]),(0,[z17,z0,z30,z19,z5,z6]),(0,[z11,z890,z0,z1,z2,z6])],[(0,[z0,z1,z253,z93,z5,z6]),(0,[z0,z1,z2,z4,z891,z6]),(0,[z0,z665,z1,z4,z62,z6]),(0,[z368,z556,z1,z4,z5,z6]),(0,[z0,z305,z23,z1,z2,z6]),(0,[z0,z1,z4,z892,z5,z6]),(0,[z11,z0,z1,z88,z4,z6]),(0,[z0,z893,z1,z2,z4,z6]),(0,[z0,z1,z2,z5,z6,z238])]],
   [[(0,[z11,z17,z0,z15,z2,z6]),(0,[z17,z0,z1,z2,z844,z6])],[(0,[z0,z1,z807,z4,z5,z6]),(0,[z894,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z895,z6]),(0,[z36,z30,z1,z117,z5,z6]),(0,[z0,z1,z896,z4,z5,z6]),(0,[z0,z107,z1,z2,z210,z6]),(0,[z0,z23,z1,z471,z4,z6]),(0,[z0,z494,z1,z4,z62,z6])],[(0,[z26,z23,z1,z140,z4,z6]),(0,[z0,z1,z2,z362,z231,z6]),(0,[z0,z284,z1,z4,z85,z6]),(0,[z106,z0,z1,z31,z4,z34])],[(0,[z0,z1,z123,z351,z5,z6]),(0,[z0,z841,z19,z1,z5,z6]),(0,[z0,z23,z1,z2,z8,z6])],[(0,[z164,z14,z108,z4,z5,z6]),(0,[z0,z1,z2,z897,z5,z6]),(0,[z14,z0,z1,z4,z231,z6]),(0,[z0,z1,z2,z4,z898,z6]),(0,[z0,z1,z31,z4,z5,z6]),(0,[z899,z0,z1,z4,z5,z6])],[(0,[z0,z1,z900,z4,z5,z6]),(0,[z125,z23,z92,z2,z4,z6]),(0,[z0,z19,z1,z2,z42,z6]),(0,[z901,z0,z1,z2,z5,z6]),(0,[z0,z567,z23,z2,z4,z6]),(0,[z0,z237,z1,z2,z109,z6])],[(0,[z0,z1,z902,z4,z5,z6]),(0,[z255,z1,z2,z117,z5,z6]),(0,[z17,z1,z2,z5,z6,z236]),(0,[z11,z0,z1,z4,z419,z6]),(0,[z903,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z280,z5,z6]),(0,[z0,z1,z2,z904,z5,z6]),(0,[z130,z1,z4,z5,z192,z6])],[(0,[z0,z237,z1,z2,z62,z6]),(0,[z905,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z6,z869])],[(0,[z0,z906,z1,z4,z5,z6]),(0,[z0,z1,z75,z4,z369,z6]),(0,[z0,z1,z2,z4,z6,z907])],[(0,[z510,z0,z1,z2,z5,z470]),(0,[z23,z1,z2,z4,z6,z236]),(0,[z0,z908,z1,z4,z5,z6])],[(0,[z0,z1,z2,z909,z5,z6]),(0,[z0,z1,z2,z910,z5,z6]),(0,[z0,z1,z911,z4,z5,z6]),(0,[z0,z23,z1,z2,z362,z6]),(0,[z0,z1,z912,z2,z5,z6]),(0,[z106,z0,z19,z1,z2,z34]),(0,[z0,z1,z2,z913,z5,z6]),(0,[z0,z1,z2,z260,z5,z6]),(0,[z0,z914,z1,z4,z5,z6])],[(0,[z0,z23,z1,z2,z4,z6]),(0,[z130,z1,z2,z4,z5,z6]),(0,[z14,z0,z1,z915,z5,z6]),(0,[z0,z444,z1,z2,z137,z6]),(0,[z0,z30,z4,z5,z546,z6]),(0,[z106,z0,z1,z2,z260,z34])],[(0,[z0,z30,z1,z408,z5,z6]),(0,[z0,z23,z1,z336,z4,z6]),(0,[z17,z0,z1,z2,z411,z6]),(0,[z0,z1,z2,z4,z916,z6]),(0,[z0,z30,z1,z4,z472,z6]),(0,[z17,z0,z356,z1,z5,z6]),(0,[z0,z917,z19,z1,z5,z6])],[(0,[z164,z216,z108,z2,z5,z6]),(0,[z11,z0,z1,z2,z234,z6]),(0,[z0,z1,z2,z4,z918,z6]),(0,[z0,z19,z1,z2,z727,z6])],[(0,[z0,z334,z2,z4,z5,z6]),(0,[z0,z561,z1,z216,z5,z6]),(0,[z1,z104,z296,z4,z5,z6]),(0,[z14,z0,z247,z4,z5,z6]),(0,[z0,z1,z2,z919,z5,z6]),(0,[z0,z1,z4,z5,z6,z920]),(0,[z921,z0,z1,z2,z4,z6])],[(0,[z14,z0,z30,z4,z5,z6]),(0,[z0,z2,z4,z390,z922,z6])]],
   [[(0,[z11,z0,z1,z216,z2,z6]),(0,[z14,z0,z1,z253,z5,z6]),(0,[z0,z1,z923,z2,z4,z6]),(0,[z0,z107,z1,z2,z333,z6])],[(0,[z14,z0,z285,z1,z4,z6]),(0,[z14,z0,z1,z257,z5,z6]),(0,[z0,z30,z19,z43,z5,z6]),(0,[z0,z1,z4,z493,z62,z6]),(0,[z0,z1,z924,z4,z5,z6])],[(0,[z0,z366,z1,z216,z5,z6]),(0,[z125,z92,z2,z4,z495,z6]),(0,[z17,z14,z0,z235,z5,z6]),(0,[z0,z925,z1,z2,z4,z6]),(0,[z926,z0,z1,z2,z4,z6])],[(0,[z0,z1,z2,z927,z5,z6]),(0,[z928,z0,z1,z4,z5,z6]),(0,[z0,z30,z4,z553,z5,z6]),(0,[z0,z1,z929,z4,z5,z6])],[(0,[z0,z19,z2,z677,z5,z6]),(0,[z0,z821,z1,z2,z5,z6]),(0,[z0,z19,z2,z43,z472,z6]),(0,[z151,z0,z1,z5,z6,z354]),(0,[z0,z1,z2,z4,z582,z6]),(0,[z0,z1,z2,z591,z109,z6]),(0,[z0,z1,z2,z4,z143,z838])],[(0,[z0,z1,z2,z4,z5,z930]),(0,[z17,z125,z92,z2,z5,z6]),(0,[z0,z1,z931,z4,z5,z6]),(0,[z0,z23,z217,z2,z4,z6]),(0,[z0,z1,z932,z2,z4,z6]),(0,[z0,z1,z2,z5,z6,z933]),(0,[z934,z0,z1,z2,z4,z6]),(0,[z0,z1,z371,z260,z5,z6])],[(0,[z11,z0,z2,z4,z6,z505]),(0,[z935,z0,z1,z4,z5,z6]),(0,[z0,z19,z23,z1,z2,z6]),(0,[z0,z1,z2,z4,z936,z6])],[(0,[z17,z61,z1,z2,z12,z6]),(0,[z0,z311,z1,z937,z5,z6]),(0,[z0,z2,z4,z5,z922,z6]),(0,[z72,z0,z23,z1,z2,z6])],[(0,[z26,z0,z1,z4,z147,z6]),(0,[z0,z1,z4,z938,z5,z6]),(0,[z0,z1,z939,z4,z5,z6]),(0,[z0,z23,z334,z2,z4,z6]),(0,[z825,z0,z1,z4,z5,z6]),(0,[z0,z1,z486,z93,z5,z6]),(0,[z0,z30,z1,z4,z346,z6]),(0,[z0,z30,z1,z320,z5,z6]),(0,[z456,z0,z1,z433,z5,z6]),(0,[z17,z0,z1,z52,z85,z6]),(0,[z17,z106,z0,z1,z2,z34]),(0,[z940,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z49,z129,z6]),(0,[z0,z1,z31,z91,z5,z6]),(0,[z106,z0,z237,z1,z2,z34])],[(0,[z0,z23,z1,z2,z253,z6]),(0,[z0,z1,z4,z941,z5,z6]),(0,[z1,z2,z4,z6,z215,z236])],[(0,[z0,z1,z2,z4,z6,z942]),(0,[z382,z26,z1,z4,z5,z6]),(0,[z130,z1,z104,z4,z5,z6]),(0,[z0,z1,z2,z157,z411,z6]),(0,[z17,z0,z2,z5,z6,z505]),(0,[z0,z2,z4,z922,z7,z6]),(0,[z0,z1,z75,z4,z6,z184]),(0,[z0,z1,z2,z123,z5,z81])],[(0,[z0,z943,z1,z4,z5,z6]),(0,[z14,z0,z305,z1,z5,z6]),(0,[z17,z130,z1,z2,z5,z6]),(0,[z0,z2,z4,z919,z5,z6]),(0,[z0,z1,z944,z4,z5,z6]),(0,[z0,z1,z4,z62,z6,z527]),(0,[z0,z1,z2,z945,z5,z6]),(0,[z106,z0,z1,z2,z4,z34])],[(0,[z14,z0,z242,z4,z5,z6]),(0,[z181,z14,z0,z4,z5,z6]),(0,[z0,z23,z2,z289,z4,z6])],[(0,[z0,z1,z252,z535,z5,z6]),(0,[z0,z1,z4,z42,z62,z6]),(0,[z0,z1,z2,z220,z12,z6]),(0,[z0,z1,z196,z221,z5,z6]),(0,[z0,z946,z1,z2,z4,z6]),(0,[z181,z0,z23,z2,z4,z6]),(0,[z947,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z5,z948,z6]),(0,[z0,z19,z1,z5,z6,z171]),(0,[z0,z1,z581,z4,z62,z6]),(0,[z0,z1,z306,z83,z5,z6]),(0,[z159,z0,z285,z1,z2,z205])],[(0,[z36,z1,z199,z2,z5,z6]),(0,[z25,z11,z1,z2,z4,z47]),(0,[z0,z1,z2,z4,z949,z6]),(0,[z0,z1,z950,z4,z5,z6]),(0,[z72,z0,z1,z5,z6,z171])]],
   [[(0,[z0,z1,z2,z4,z951,z6]),(0,[z14,z0,z107,z1,z33,z6]),(0,[z0,z1,z2,z20,z115,z6]),(0,[z0,z952,z1,z2,z4,z6])],[(0,[z17,z0,z643,z2,z5,z6]),(0,[z0,z19,z1,z5,z953,z6]),(0,[z0,z1,z55,z5,z431,z6])],[(0,[z0,z954,z2,z4,z5,z6]),(0,[z14,z0,z1,z4,z955,z6]),(0,[z0,z1,z592,z5,z197,z6]),(0,[z956,z0,z2,z4,z5,z6]),(0,[z159,z0,z1,z2,z282,z205])],[(0,[z0,z1,z2,z957,z4,z5]),(0,[z0,z107,z1,z351,z5,z6]),(0,[z0,z1,z958,z4,z5,z6]),(0,[z0,z1,z4,z5,z959,z6])],[(0,[z26,z1,z140,z4,z5,z6]),(0,[z670,z1,z2,z4,z12,z6]),(0,[z0,z19,z1,z2,z960,z6])],[(0,[z17,z0,z1,z2,z495,z6]),(0,[z11,z0,z190,z2,z4,z6]),(0,[z14,z0,z217,z4,z5,z6]),(0,[z0,z1,z88,z4,z195,z6])],[(0,[z164,z108,z2,z4,z5,z6]),(0,[z11,z26,z1,z140,z4,z6]),(0,[z0,z1,z2,z961,z5,z6]),(0,[z0,z1,z962,z4,z5,z6]),(0,[z11,z0,z1,z385,z4,z6]),(0,[z0,z1,z471,z4,z5,z6]),(0,[z963,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z5,z6,z964])],[(0,[z17,z0,z2,z5,z6,z524]),(0,[z106,z0,z1,z2,z4,z838])],[(0,[z0,z1,z2,z535,z5,z6]),(0,[z14,z0,z334,z4,z5,z6]),(0,[z17,z14,z0,z23,z1,z6]),(0,[z11,z0,z1,z2,z6,z354]),(0,[z0,z1,z2,z20,z109,z6]),(0,[z965,z0,z1,z4,z5,z6])],[(0,[z0,z1,z4,z5,z966,z6]),(0,[z0,z967,z1,z4,z5,z6])],[(0,[z528,z1,z2,z4,z29,z6]),(0,[z0,z19,z2,z5,z6,z630]),(0,[z0,z23,z1,z2,z968,z6]),(0,[z0,z1,z5,z6,z171,z354]),(0,[z0,z1,z2,z4,z6,z969])],[(0,[z292,z164,z108,z2,z4,z5]),(0,[z0,z1,z2,z4,z6,z970]),(0,[z0,z311,z19,z1,z5,z6]),(0,[z14,z159,z0,z1,z5,z205]),(0,[z0,z971,z30,z1,z5,z6]),(0,[z0,z30,z1,z4,z418,z6]),(0,[z972,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z973,z6]),(0,[z974,z0,z1,z2,z5,z6]),(0,[z0,z697,z1,z2,z20,z6])],[(0,[z0,z975,z1,z4,z5,z6]),(0,[z0,z1,z976,z4,z5,z6]),(1,[z1,z2,z4,z5,z876]),(0,[z11,z977,z1,z2,z4,z6]),(0,[z978,z0,z1,z2,z5,z6])],[(0,[z294,z1,z2,z4,z12,z6]),(0,[z0,z979,z217,z4,z5,z6]),(0,[z456,z0,z1,z93,z5,z6]),(0,[z0,z1,z2,z4,z980,z6]),(0,[z0,z1,z981,z4,z5,z6]),(0,[z0,z1,z2,z4,z6,z838])],[(0,[z0,z217,z2,z4,z411,z6]),(0,[z17,z0,z30,z23,z1,z6]),(0,[z0,z110,z30,z1,z4,z6]),(0,[z112,z0,z30,z1,z4,z6]),(0,[z0,z1,z982,z4,z5,z6]),(0,[z0,z1,z2,z5,z983,z6])],[(0,[z0,z1,z2,z4,z984,z6]),(0,[z0,z985,z1,z4,z5,z6]),(0,[z0,z1,z385,z798,z5,z6]),(0,[z0,z986,z1,z4,z5,z6]),(0,[z17,z0,z138,z1,z5,z6]),(0,[z0,z23,z1,z4,z6,z171]),(0,[z0,z1,z2,z5,z987,z6]),(0,[z0,z686,z1,z93,z5,z6]),(0,[z0,z988,z1,z2,z5,z6])]],
   [[(0,[z0,z1,z216,z2,z5,z6]),(0,[z0,z19,z1,z2,z37,z6]),(0,[z0,z1,z351,z5,z6,z205]),(0,[z14,z0,z284,z4,z5,z6]),(0,[z0,z917,z1,z4,z5,z6]),(0,[z0,z285,z1,z2,z49,z6])],[(0,[z0,z19,z1,z371,z5,z6]),(0,[z0,z1,z989,z4,z5,z6])],[(0,[z0,z1,z4,z990,z5,z6]),(0,[z0,z1,z252,z408,z5,z6]),(0,[z17,z0,z1,z383,z5,z6]),(0,[z0,z19,z1,z2,z195,z6])],[(0,[z0,z991,z1,z2,z5,z6]),(0,[z0,z40,z1,z474,z5,z6]),(0,[z992,z0,z1,z4,z5,z6])],[(0,[z0,z1,z4,z5,z993,z6]),(0,[z0,z19,z1,z2,z421,z6]),(0,[z0,z305,z30,z1,z5,z6]),(0,[z508,z30,z1,z4,z5,z6]),(0,[z0,z30,z1,z4,z129,z6]),(1,[z0,z1,z2,z5,z869])],[(0,[z0,z366,z1,z4,z5,z6]),(0,[z0,z1,z2,z994,z5,z6]),(0,[z0,z217,z2,z157,z5,z6]),(0,[z0,z995,z1,z2,z5,z6]),(0,[z14,z0,z1,z97,z5,z6]),(0,[z0,z23,z1,z31,z4,z6])],[(0,[z0,z1,z996,z4,z5,z6]),(0,[z0,z1,z2,z4,z68,z6]),(0,[z0,z1,z997,z2,z4,z6]),(0,[z0,z1,z2,z998,z5,z6]),(0,[z0,z334,z196,z4,z5,z6]),(0,[z130,z1,z296,z4,z5,z6])],[(0,[z0,z1,z2,z999,z5,z6])],[(0,[z0,z1000,z2,z4,z5,z6]),(0,[z11,z14,z0,z30,z4,z6])],[(0,[z17,z14,z0,z92,z5,z6]),(0,[z0,z1001,z2,z4,z5,z6]),(0,[z293,z30,z1,z102,z5,z6]),(0,[z0,z334,z296,z4,z5,z6]),(0,[z0,z1,z2,z4,z6,z1002])],[(0,[z0,z1,z2,z1003,z5,z6]),(0,[z0,z237,z1,z2,z12,z6]),(0,[z149,z30,z1,z4,z29,z6]),(0,[z590,z11,z0,z2,z4,z6]),(0,[z14,z0,z19,z1,z5,z6]),(0,[z0,z1,z4,z5,z254,z39]),(0,[z17,z79,z0,z2,z5,z6]),(0,[z17,z0,z2,z5,z546,z6]),(0,[z17,z0,z1,z194,z5,z6]),(0,[z0,z237,z1,z2,z33,z6])],[(0,[z0,z1,z2,z4,z1004,z6]),(0,[z0,z19,z1,z5,z228,z6]),(0,[z0,z1,z1005,z2,z5,z6]),(0,[z768,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z1006,z5,z6]),(0,[z0,z1,z88,z5,z6,z205])],[(0,[z79,z0,z165,z1,z4,z6])],[(0,[z14,z0,z1,z4,z6,z215]),(0,[z1007,z30,z1,z4,z5,z6]),(0,[z17,z229,z0,z2,z5,z6])],[(0,[z0,z1,z4,z1008,z5,z6]),(0,[z610,z1,z2,z117,z5,z6]),(0,[z0,z1,z2,z1009,z5,z6]),(0,[z0,z1,z1010,z4,z5,z6])],[(0,[z25,z186,z1,z2,z4,z5]),(0,[z0,z1,z2,z257,z346,z6])]],
   [[(0,[z17,z0,z686,z2,z5,z6])],[(0,[z11,z0,z1,z950,z4,z6]),(0,[z11,z1,z2,z4,z6,z436]),(0,[z0,z23,z1,z75,z4,z6]),(0,[z0,z2,z4,z5,z1011,z6]),(0,[z0,z1012,z1,z4,z5,z6])],[(0,[z0,z1013,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z6,z1014]),(0,[z0,z30,z1,z4,z143,z21]),(0,[z13,z17,z0,z2,z5,z24]),(0,[z11,z0,z185,z2,z4,z6]),(0,[z13,z112,z0,z2,z4,z24]),(0,[z1015,z0,z1,z4,z5,z6])],[(0,[z25,z590,z1,z2,z4,z5]),(0,[z106,z0,z1,z2,z4,z73]),(0,[z113,z130,z1,z4,z5,z6])],[(0,[z202,z0,z366,z1,z5,z6]),(0,[z590,z17,z0,z2,z5,z6]),(0,[z508,z1,z2,z4,z6,z215])],[(0,[z0,z30,z1,z625,z4,z6]),(0,[z0,z1,z2,z4,z1016,z6]),(0,[z0,z1,z780,z4,z318,z6]),(0,[z17,z0,z315,z2,z5,z6]),(0,[z17,z1,z2,z5,z6,z436]),(0,[z0,z1,z2,z4,z1017,z6]),(0,[z0,z237,z1,z2,z85,z6]),(0,[z0,z107,z1,z2,z818,z6])],[(0,[z0,z1,z2,z5,z1018,z6]),(0,[z357,z1,z2,z4,z12,z6]),(0,[z0,z19,z1,z5,z6,z248]),(0,[z0,z1,z2,z4,z1019,z6]),(0,[z11,z0,z1,z2,z1020,z6]),(0,[z11,z0,z87,z2,z4,z6]),(0,[z11,z0,z139,z2,z4,z6]),(0,[z0,z71,z23,z1,z2,z6])],[(0,[z0,z1,z2,z1021,z5,z6]),(0,[z0,z1,z1022,z4,z5,z6]),(0,[z691,z0,z40,z1,z5,z6]),(0,[z0,z237,z1,z1023,z5,z6])],[(0,[z14,z0,z237,z1,z5,z6]),(0,[z0,z1,z471,z4,z187,z6])],[(0,[z0,z1,z22,z4,z5,z131]),(0,[z0,z1024,z1,z4,z5,z6]),(0,[z0,z1,z592,z4,z5,z6])],[(0,[z0,z1,z2,z1025,z5,z6]),(0,[z0,z1,z336,z93,z5,z6]),(0,[z11,z0,z19,z23,z2,z6]),(0,[z11,z0,z70,z2,z4,z6]),(0,[z1026,z0,z1,z4,z5,z6])],[(0,[z164,z30,z108,z4,z5,z6]),(0,[z0,z1,z2,z1027,z5,z6]),(0,[z14,z0,z1,z4,z1028,z6]),(0,[z11,z0,z1,z592,z4,z6]),(0,[z13,z2,z4,z5,z236,z24])],[(0,[z11,z14,z0,z108,z4,z6]),(0,[z149,z1,z2,z220,z29,z6]),(0,[z11,z0,z1,z4,z46,z6]),(0,[z203,z19,z1,z2,z5,z99]),(0,[z0,z1,z2,z1029,z5,z6]),(0,[z72,z0,z30,z1,z5,z6]),(0,[z0,z107,z1,z2,z260,z6])],[(0,[z0,z1,z868,z4,z5,z6]),(0,[z0,z1,z2,z1030,z5,z6])],[(0,[z0,z1,z2,z4,z5,z1031]),(0,[z60,z1,z868,z4,z5,z6]),(0,[z25,z23,z1,z2,z4,z47]),(0,[z0,z1032,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z1033,z6]),(0,[z0,z1,z2,z4,z1034,z6])],[(0,[z0,z19,z1,z542,z2,z5]),(0,[z0,z1,z1035,z4,z5,z6]),(0,[z0,z311,z1,z4,z5,z6]),(0,[z25,z311,z1,z4,z5,z47]),(0,[z0,z1,z2,z4,z1036,z6]),(0,[z11,z0,z71,z2,z7,z6]),(0,[z0,z832,z1,z4,z5,z6])]],
   [[(0,[z0,z561,z19,z1,z5,z6]),(0,[z0,z1,z2,z4,z1037,z6]),(0,[z0,z1,z1038,z4,z5,z6]),(0,[z1,z2,z4,z5,z99,z325]),(0,[z14,z36,z1,z117,z5,z6]),(0,[z1039,z0,z1,z4,z5,z6]),(0,[z17,z0,z1,z5,z46,z6]),(0,[z279,z0,z1,z2,z109,z6]),(0,[z0,z19,z1,z88,z5,z6]),(0,[z0,z285,z1,z929,z4,z6]),(0,[z0,z237,z1,z1040,z5,z6])],[(0,[z17,z0,z1,z2,z68,z6]),(0,[z0,z30,z1,z4,z37,z6]),(0,[z0,z1,z194,z4,z12,z6]),(0,[z25,z334,z2,z4,z5,z47]),(0,[z0,z138,z23,z1,z4,z6]),(0,[z0,z1,z2,z5,z6,z1041])],[(0,[z0,z1,z4,z5,z46,z6]),(0,[z0,z1,z2,z1042,z5,z6]),(0,[z0,z23,z1,z2,z221,z6]),(0,[z1043,z0,z1,z4,z5,z6]),(0,[z0,z356,z1,z4,z5,z6]),(0,[z11,z0,z19,z1,z2,z6]),(0,[z391,z0,z1,z2,z4,z73]),(0,[z0,z1,z1044,z4,z5,z6]),(0,[z113,z0,z1,z4,z418,z39])],[(0,[z0,z1045,z1,z2,z4,z6]),(0,[z17,z0,z1,z196,z5,z6]),(0,[z0,z30,z1,z4,z195,z6]),(0,[z11,z0,z1,z2,z260,z6])],[(0,[z0,z366,z19,z1,z5,z6]),(0,[z0,z1,z2,z4,z1046,z6]),(0,[z0,z1,z2,z1047,z5,z6]),(0,[z0,z1,z2,z1048,z5,z6]),(0,[z0,z1,z2,z5,z6,z354]),(0,[z0,z2,z43,z919,z5,z6]),(0,[z0,z1,z2,z1049,z4,z6])],[(0,[z0,z30,z1,z4,z421,z6]),(0,[z13,z508,z1,z2,z4,z5]),(0,[z0,z107,z1,z2,z195,z6])],[(0,[z11,z0,z1,z542,z2,z4]),(0,[z26,z1,z134,z4,z5,z6]),(0,[z1050,z0,z1,z2,z5,z6]),(0,[z14,z0,z1,z4,z200,z6]),(0,[z0,z1,z2,z4,z1051,z6])],[(0,[z202,z0,z23,z1,z2,z6]),(0,[z0,z1,z1052,z4,z5,z6]),(0,[z0,z1,z2,z4,z6,z1053]),(0,[z1,z1054,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z1055,z6]),(0,[z0,z1056,z1,z4,z5,z6])],[(0,[z11,z0,z509,z2,z4,z6]),(0,[z0,z1057,z2,z4,z5,z6]),(0,[z14,z0,z1,z4,z1058,z6]),(0,[z691,z0,z30,z4,z5,z6]),(0,[z11,z0,z30,z15,z4,z6]),(0,[z0,z1,z2,z4,z756,z6]),(0,[z151,z0,z23,z1,z4,z6]),(0,[z538,z0,z1,z2,z5,z205]),(0,[z159,z0,z1,z2,z5,z205]),(0,[z0,z285,z1,z2,z81,z6])],[(0,[z0,z1,z2,z4,z1059,z6]),(0,[z14,z0,z517,z4,z5,z6]),(0,[z11,z0,z1,z471,z4,z6]),(0,[z0,z1060,z1,z2,z4,z6])],[(0,[z0,z1,z2,z221,z411,z6]),(0,[z0,z1,z1061,z2,z5,z6]),(0,[z0,z2,z919,z66,z5,z6]),(0,[z297,z0,z1,z128,z4,z6]),(0,[z0,z1,z2,z6,z57,z184])],[(0,[z1062,z0,z1,z2,z4,z6]),(0,[z0,z285,z1,z2,z102,z6]),(0,[z17,z0,z1,z306,z5,z6]),(0,[z0,z1,z1063,z4,z5,z6]),(0,[z191,z0,z1,z2,z230,z6]),(0,[z11,z0,z1,z2,z8,z6]),(0,[z0,z1,z280,z5,z6,z39]),(0,[z0,z1,z1064,z4,z5,z6])],[(0,[z0,z1,z2,z4,z769,z6]),(0,[z0,z1,z2,z362,z5,z6]),(0,[z240,z0,z1,z49,z5,z6]),(0,[z14,z0,z116,z4,z5,z6]),(0,[z13,z72,z0,z2,z5,z24]),(0,[z112,z0,z1,z2,z6,z354]),(0,[z0,z1,z2,z4,z418,z6])],[(0,[z0,z30,z1,z542,z4,z5]),(0,[z0,z1,z1065,z4,z5,z6]),(0,[z13,z0,z334,z2,z4,z5]),(0,[z857,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z123,z5,z424]),(0,[z0,z107,z1,z194,z33,z6])],[(0,[z14,z0,z1,z4,z5,z6]),(0,[z382,z0,z1,z4,z5,z39]),(0,[z0,z1,z194,z102,z5,z6]),(0,[z0,z1,z2,z4,z1066,z6]),(0,[z0,z1,z2,z4,z1067,z6]),(0,[z1,z2,z4,z5,z6,z1068]),(0,[z0,z1,z1069,z4,z5,z6]),(0,[z0,z1,z2,z4,z6,z282]),(0,[z0,z1,z2,z1070,z5,z6])],[(0,[z0,z1,z1071,z4,z5,z6]),(0,[z0,z23,z4,z390,z431,z6]),(0,[z0,z1072,z1,z2,z5,z6])]],
   [[(0,[z544,z1,z140,z4,z5,z6]),(0,[z0,z1,z306,z4,z85,z6])],[(0,[z0,z1,z2,z1073,z5,z6]),(0,[z0,z1,z2,z4,z1074,z6]),(0,[z0,z1,z22,z4,z147,z6])],[(0,[z0,z1075,z1,z2,z4,z6]),(0,[z11,z0,z1,z2,z362,z6]),(0,[z11,z903,z1,z2,z4,z6])],[(0,[z11,z0,z1,z2,z4,z6]),(0,[z0,z1,z383,z4,z495,z6]),(0,[z0,z1,z2,z4,z1076,z6]),(0,[z0,z1,z385,z4,z62,z6]),(0,[z0,z30,z1,z8,z5,z6]),(0,[z130,z1,z2,z4,z1077,z6])],[(0,[z11,z0,z1,z336,z4,z6])],[(0,[z508,z1,z2,z4,z5,z6]),(0,[z26,z0,z1,z280,z5,z6]),(0,[z13,z0,z23,z2,z4,z24]),(0,[z0,z1,z2,z4,z129,z6]),(0,[z0,z1,z306,z4,z62,z6]),(0,[z0,z1,z2,z5,z81,z499])],[(0,[z0,z1,z2,z4,z1078,z6]),(0,[z0,z1,z4,z5,z1079,z6]),(0,[z0,z979,z1,z4,z5,z6]),(0,[z240,z0,z1,z286,z5,z6]),(0,[z14,z0,z4,z5,z6,z136]),(0,[z0,z1,z2,z4,z1080,z6]),(0,[z0,z1,z1081,z4,z5,z6])],[(0,[z0,z30,z23,z1,z4,z6]),(0,[z14,z0,z1,z4,z126,z6]),(0,[z0,z1,z2,z4,z6,z1082]),(0,[z0,z19,z1,z471,z5,z6]),(0,[z0,z1083,z1,z4,z5,z6]),(0,[z0,z107,z1,z2,z435,z6])],[(0,[z0,z1,z2,z4,z1084,z6]),(0,[z0,z1,z2,z123,z5,z373]),(0,[z14,z0,z1,z4,z369,z6])],[(0,[z0,z30,z1,z4,z42,z6])],[],[(0,[z149,z1,z2,z4,z29,z6]),(0,[z13,z11,z14,z0,z4,z6]),(0,[z693,z0,z1,z2,z4,z34])],[(0,[z25,z17,z1,z2,z5,z47]),(0,[z0,z1,z4,z5,z1085,z6]),(0,[z240,z0,z1,z413,z5,z6])],[(0,[z0,z1,z2,z4,z1086,z6]),(0,[z11,z0,z217,z2,z4,z6]),(0,[z0,z53,z1,z269,z5,z6]),(0,[z0,z394,z1,z2,z4,z208])],[(0,[z1007,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z6,z1087]),(0,[z0,z1,z4,z781,z5,z6]),(0,[z0,z1,z2,z123,z195,z6])],[(0,[z0,z1,z2,z4,z1088,z6]),(0,[z0,z1,z2,z4,z1089,z6]),(0,[z0,z530,z1,z93,z5,z6]),(1,[z0,z1,z4,z849,z6]),(0,[z0,z1090,z1,z2,z4,z6])]],
   [[(0,[z0,z1,z2,z4,z1091,z6]),(0,[z11,z0,z334,z2,z4,z6]),(0,[z11,z0,z2,z96,z7,z6]),(0,[z1092,z0,z1,z2,z4,z6])],[(0,[z11,z0,z1,z2,z253,z6]),(0,[z1,z2,z117,z994,z5,z6]),(0,[z17,z0,z311,z1,z5,z6]),(0,[z0,z30,z4,z645,z5,z6]),(0,[z0,z356,z19,z1,z5,z6])],[(0,[z0,z19,z1,z336,z5,z6]),(0,[z14,z0,z30,z19,z5,z6]),(0,[z14,z1093,z1,z4,z5,z6]),(0,[z14,z0,z110,z1,z4,z6]),(0,[z14,z0,z1,z91,z5,z6]),(0,[z0,z1094,z30,z1,z4,z6]),(0,[z17,z0,z1,z2,z582,z6]),(0,[z0,z1,z2,z4,z143,z259])],[(0,[z125,z92,z2,z535,z5,z6]),(0,[z14,z149,z1,z4,z29,z6]),(0,[z14,z0,z4,z5,z275,z6]),(0,[z0,z1,z2,z1095,z5,z6]),(0,[z0,z1096,z1,z2,z4,z6]),(0,[z0,z107,z1,z88,z5,z6]),(0,[z0,z1,z2,z4,z143,z21])],[(0,[z292,z92,z1,z2,z4,z5]),(0,[z0,z561,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1097]),(0,[z0,z1,z1098,z4,z5,z6]),(0,[z0,z1,z1099,z4,z5,z6]),(0,[z17,z0,z1,z22,z5,z192]),(0,[z11,z0,z1,z2,z1100,z6]),(0,[z11,z113,z0,z1,z4,z39]),(0,[z0,z1,z306,z93,z5,z6])],[(0,[z36,z1,z2,z117,z5,z6]),(0,[z0,z217,z2,z221,z5,z6]),(0,[z13,z17,z14,z0,z5,z6]),(0,[z14,z0,z1,z55,z5,z6]),(0,[z0,z30,z539,z4,z5,z6]),(0,[z0,z1,z2,z1101,z5,z6])],[(0,[z60,z0,z1,z4,z147,z6]),(0,[z11,z0,z305,z1,z2,z6]),(0,[z0,z23,z1,z2,z137,z6]),(0,[z303,z1,z168,z2,z4,z6]),(0,[z0,z1,z2,z1102,z5,z6])],[(0,[z0,z1,z1103,z4,z5,z6]),(0,[z0,z19,z1,z385,z5,z6]),(0,[z17,z0,z1,z2,z418,z6]),(0,[z0,z1,z1104,z4,z5,z6]),(0,[z0,z1,z2,z1020,z5,z6]),(0,[z106,z0,z237,z1,z2,z6])],[(0,[z202,z0,z1,z625,z2,z6]),(0,[z293,z452,z1,z2,z5,z6]),(0,[z0,z1,z4,z6,z171,z215]),(0,[z0,z1,z2,z5,z818,z6])],[(0,[z17,z0,z1,z2,z6,z282]),(0,[z0,z1,z1105,z2,z5,z6])],[(0,[z0,z334,z2,z157,z5,z6]),(0,[z14,z0,z1,z4,z6,z184]),(0,[z17,z0,z23,z2,z390,z6]),(0,[z11,z0,z356,z4,z7,z6]),(0,[z13,z0,z2,z4,z215,z24]),(0,[z0,z1,z22,z4,z5,z692]),(0,[z0,z1,z1106,z4,z5,z6])],[(0,[z0,z1,z2,z535,z379,z6]),(0,[z0,z19,z217,z2,z5,z6]),(0,[z0,z71,z30,z1,z5,z6]),(0,[z0,z1,z22,z4,z5,z192])],[(0,[z0,z1107,z217,z2,z5,z6])],[(0,[z0,z1,z2,z1108,z5,z6]),(0,[z17,z0,z348,z2,z5,z6]),(0,[z0,z1,z2,z1109,z5,z6]),(0,[z1110,z0,z1,z2,z4,z6])],[(0,[z0,z1,z625,z542,z2,z4]),(0,[z26,z1,z74,z4,z5,z6]),(0,[z0,z19,z334,z2,z5,z6]),(0,[z1093,z1,z2,z4,z5,z6]),(0,[z451,z0,z1,z4,z5,z183])],[(0,[z0,z1,z1111,z4,z5,z6]),(0,[z1112,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z968,z5,z6]),(0,[z14,z0,z289,z4,z5,z6]),(0,[z0,z1,z2,z4,z6,z1113])]],
   [[(0,[z0,z1,z2,z408,z5,z6]),(0,[z0,z1,z1114,z4,z5,z6]),(0,[z0,z1,z2,z102,z318,z6]),(0,[z61,z19,z1,z2,z12,z6]),(0,[z14,z0,z1,z4,z187,z6]),(0,[z0,z1,z2,z4,z472,z6]),(0,[z17,z0,z1,z2,z129,z6]),(0,[z0,z19,z1,z2,z6,z1115]),(0,[z0,z1116,z1,z2,z5,z6])],[(0,[z202,z0,z561,z1,z5,z6]),(0,[z0,z1,z383,z535,z5,z6]),(0,[z0,z1,z2,z1117,z5,z6]),(0,[z0,z1,z4,z5,z6,z1118]),(0,[z0,z1119,z1,z2,z4,z6]),(0,[z11,z0,z2,z4,z645,z6])],[(0,[z0,z1120,z1,z2,z5,z6]),(0,[z0,z30,z23,z15,z4,z6]),(0,[z0,z1,z5,z431,z197,z6]),(0,[z1,z2,z1121,z4,z5,z6]),(0,[z113,z0,z1,z320,z5,z39]),(0,[z1122,z0,z1,z2,z5,z6])],[(0,[z61,z214,z1,z2,z4,z6]),(0,[z0,z1,z4,z143,z228,z6]),(0,[z14,z0,z1,z316,z4,z6])],[(0,[z1123,z0,z1,z2,z4,z6]),(0,[z11,z0,z2,z4,z688,z6]),(0,[z0,z285,z1,z2,z33,z6])],[(0,[z0,z1,z569,z93,z5,z6]),(0,[z17,z0,z2,z553,z5,z6]),(0,[z0,z1,z2,z4,z6,z1124])],[(0,[z0,z1,z2,z1125,z5,z6]),(0,[z17,z0,z388,z66,z5,z6]),(0,[z0,z110,z19,z1,z2,z6]),(0,[z112,z0,z19,z1,z2,z6]),(0,[z11,z159,z0,z1,z2,z205]),(0,[z0,z107,z1,z31,z4,z6])],[(0,[z14,z0,z1,z157,z5,z6]),(0,[z17,z0,z76,z2,z5,z6]),(0,[z11,z0,z1,z4,z6,z171])],[(0,[z125,z92,z2,z408,z5,z6]),(0,[z92,z2,z4,z5,z6,z150]),(0,[z0,z19,z650,z2,z5,z6]),(0,[z0,z1126,z1,z4,z5,z6]),(0,[z0,z19,z43,z419,z5,z6]),(0,[z11,z857,z1,z2,z4,z6]),(0,[z0,z23,z1,z924,z4,z6]),(0,[z0,z1,z2,z4,z1127,z6])],[(0,[z0,z1,z2,z6,z354,z215])],[(0,[z17,z0,z1,z252,z5,z6])],[(0,[z0,z1,z625,z2,z4,z6]),(0,[z1,z2,z4,z5,z99,z876]),(0,[z0,z1,z4,z5,z6,z1128]),(0,[z23,z1,z2,z4,z6,z436])],[(0,[z202,z0,z30,z1,z5,z6]),(0,[z0,z1,z2,z4,z346,z6]),(0,[z0,z1,z2,z1129,z5,z6]),(0,[z0,z19,z1,z2,z1130,z6]),(0,[z0,z1,z2,z4,z922,z6]),(0,[z0,z1,z2,z320,z5,z6])],[(0,[z14,z0,z1,z415,z5,z6]),(0,[z0,z1,z4,z5,z6,z1131]),(0,[z0,z19,z1,z5,z344,z6]),(0,[z11,z0,z1,z31,z4,z6])],[(0,[z0,z1,z1132,z4,z5,z6]),(0,[z0,z30,z1,z137,z5,z6]),(0,[z17,z0,z1,z2,z316,z6]),(0,[z0,z520,z1,z4,z5,z254]),(0,[z17,z0,z1,z2,z143,z21]),(0,[z0,z165,z1,z128,z4,z6]),(0,[z113,z0,z23,z1,z4,z39]),(0,[z0,z1,z4,z5,z6,z1133])],[(0,[z0,z1,z2,z253,z42,z6]),(0,[z0,z23,z1,z4,z228,z6]),(0,[z113,z0,z1,z4,z5,z468]),(0,[z17,z0,z2,z66,z5,z6]),(0,[z0,z1,z2,z5,z6,z1134])]],
   [[(0,[z202,z0,z1,z542,z2,z5]),(0,[z0,z1135,z1,z2,z4,z6]),(0,[z0,z1136,z1,z4,z5,z6]),(0,[z0,z19,z2,z116,z5,z6]),(0,[z0,z1,z1137,z4,z5,z6])],[(0,[z0,z1,z2,z1138,z5,z6]),(0,[z17,z0,z138,z66,z5,z6]),(0,[z0,z567,z1,z2,z109,z6]),(0,[z0,z1,z88,z123,z5,z6])],[],[(0,[z14,z293,z1,z102,z5,z6]),(0,[z0,z1,z2,z4,z1139,z6]),(0,[z0,z1140,z334,z2,z4,z6]),(0,[z17,z0,z1,z296,z5,z6]),(0,[z1141,z0,z1,z2,z4,z6]),(0,[z1142,z0,z1,z2,z4,z6]),(0,[z0,z19,z1,z2,z6,z215])],[(0,[z0,z1,z1143,z4,z5,z6]),(0,[z0,z23,z1,z2,z220,z6]),(0,[z0,z971,z1,z2,z5,z6]),(0,[z72,z0,z1,z2,z6,z215])],[(0,[z14,z0,z1,z4,z318,z6]),(0,[z25,z1,z4,z5,z46,z47]),(0,[z1144,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z1145,z6])],[(0,[z26,z1,z140,z234,z5,z6]),(0,[z0,z1,z2,z4,z1146,z6])],[(0,[z125,z729,z2,z4,z5,z6]),(0,[z11,z17,z14,z0,z2,z6]),(0,[z0,z165,z308,z1,z4,z6]),(0,[z0,z110,z1,z2,z4,z6]),(0,[z0,z19,z1,z5,z6,z1147]),(0,[z0,z19,z1,z1148,z5,z6]),(0,[z112,z0,z1,z2,z4,z6]),(0,[z0,z356,z1,z5,z96,z6]),(0,[z0,z1,z52,z307,z4,z6])],[(0,[z0,z1,z2,z1149,z5,z6]),(0,[z106,z0,z1,z2,z238,z34])],[(0,[z293,z1,z2,z994,z5,z6]),(0,[z11,z0,z1,z75,z4,z6]),(0,[z0,z1,z2,z109,z818,z6])],[(0,[z0,z1,z2,z4,z42,z6]),(0,[z0,z1,z52,z234,z5,z6]),(0,[z0,z1,z2,z703,z109,z6]),(0,[z149,z1,z2,z415,z29,z6]),(0,[z0,z1,z2,z123,z5,z470]),(0,[z1150,z0,z1,z2,z4,z6]),(0,[z0,z23,z1,z4,z6,z248]),(0,[z1151,z0,z1,z4,z5,z6])],[(0,[z17,z0,z1,z2,z472,z6]),(0,[z0,z19,z1,z31,z5,z6]),(0,[z11,z0,z2,z4,z7,z6]),(0,[z0,z23,z2,z4,z390,z6]),(0,[z0,z1,z44,z93,z5,z6]),(0,[z0,z1,z2,z5,z1152,z6])],[(0,[z0,z1,z2,z1153,z5,z6]),(0,[z0,z1,z4,z1154,z5,z6]),(0,[z0,z1,z2,z4,z1155,z6]),(0,[z0,z30,z1,z1156,z5,z6]),(0,[z0,z30,z4,z5,z688,z6]),(1,[z0,z2,z919,z5,z6]),(0,[z0,z19,z1,z592,z5,z6])],[(0,[z0,z305,z1,z2,z5,z6]),(0,[z0,z19,z1,z2,z231,z6]),(0,[z691,z0,z19,z2,z5,z6]),(0,[z0,z1,z2,z1157,z5,z6])],[(0,[z0,z1,z2,z1158,z5,z6]),(0,[z0,z1,z840,z4,z5,z6]),(0,[z0,z1,z4,z228,z6,z34]),(0,[z0,z23,z1,z4,z344,z6]),(0,[z0,z23,z1,z2,z197,z6]),(0,[z0,z1159,z1,z2,z4,z6])],[(0,[z0,z1,z2,z1160,z5,z6]),(0,[z0,z30,z334,z4,z5,z6]),(0,[z0,z1,z2,z4,z6,z1161])]],
   [[(0,[z0,z1,z2,z4,z1162,z6]),(0,[z176,z1,z2,z102,z5,z6]),(0,[z0,z1,z2,z5,z6,z1163]),(0,[z0,z1,z2,z4,z1164,z6])],[(0,[z0,z1,z2,z4,z5,z725]),(0,[z61,z30,z1,z4,z12,z6]),(0,[z0,z1,z385,z4,z85,z6]),(0,[z0,z272,z1,z93,z5,z6])],[(0,[z0,z1,z2,z1165,z5,z6]),(0,[z0,z1,z2,z4,z727,z6]),(0,[z0,z2,z1166,z4,z5,z6]),(0,[z54,z0,z1,z4,z118,z6]),(0,[z0,z19,z144,z2,z5,z56]),(0,[z0,z40,z23,z1,z93,z6])],[(0,[z0,z1167,z1,z2,z4,z6]),(0,[z0,z1,z2,z5,z6,z1168]),(0,[z0,z1,z2,z1169,z5,z6]),(0,[z0,z1,z2,z4,z1170,z6]),(0,[z14,z0,z1,z5,z96,z6]),(0,[z17,z112,z0,z1,z2,z6]),(0,[z0,z1,z2,z4,z5,z744]),(0,[z11,z0,z237,z1,z2,z6]),(0,[z0,z1,z592,z55,z5,z6])],[(0,[z1171,z0,z1,z2,z5,z6]),(0,[z0,z23,z1,z2,z6,z57])],[(0,[z0,z1,z2,z1172,z5,z6]),(0,[z11,z17,z0,z19,z2,z6])],[(0,[z25,z1,z2,z4,z5,z596]),(0,[z0,z1,z2,z535,z495,z6]),(0,[z0,z1,z2,z737,z5,z6]),(0,[z0,z1173,z1,z2,z5,z6])],[(0,[z164,z729,z2,z4,z5,z6]),(0,[z36,z1,z336,z117,z5,z6]),(0,[z13,z14,z0,z4,z5,z24]),(0,[z17,z0,z1,z2,z346,z6]),(0,[z17,z0,z1,z492,z5,z6]),(0,[z0,z1,z88,z4,z5,z6])],[(0,[z0,z1,z2,z234,z68,z6]),(0,[z0,z1,z2,z4,z1174,z6]),(0,[z17,z0,z444,z1,z2,z6]),(0,[z0,z2,z4,z5,z6,z797])],[(0,[z0,z1175,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z1176,z6]),(0,[z0,z1,z2,z1177,z5,z6]),(0,[z17,z0,z2,z593,z5,z6]),(0,[z0,z1,z1178,z4,z5,z6]),(0,[z0,z237,z23,z1,z2,z6]),(0,[z0,z1,z2,z109,z195,z6])],[(0,[z14,z202,z0,z1,z5,z6]),(0,[z11,z0,z1,z2,z221,z6])],[(0,[z26,z19,z1,z140,z5,z6]),(0,[z0,z1,z4,z1179,z5,z6]),(0,[z1180,z1,z2,z4,z5,z6])],[(0,[z0,z1,z4,z5,z1181,z6]),(0,[z0,z1,z1182,z4,z5,z6]),(0,[z26,z276,z1,z4,z5,z6]),(0,[z36,z1,z2,z117,z318,z6]),(0,[z0,z19,z1,z2,z200,z6]),(0,[z0,z19,z2,z5,z275,z6])],[(0,[z292,z403,z0,z1,z2,z4]),(0,[z293,z1,z2,z102,z5,z6]),(0,[z0,z1,z1183,z4,z5,z6]),(0,[z11,z14,z0,z19,z1,z6]),(0,[z13,z0,z30,z4,z5,z24]),(0,[z0,z23,z1,z2,z280,z6]),(0,[z0,z1,z48,z49,z200,z6]),(0,[z0,z285,z1,z1184,z4,z6])],[(0,[z125,z19,z92,z2,z5,z6]),(0,[z0,z1185,z2,z4,z5,z6]),(0,[z0,z1,z1186,z4,z5,z6]),(0,[z0,z1,z196,z4,z421,z6]),(0,[z0,z30,z1,z5,z197,z6]),(0,[z0,z1,z2,z4,z1187,z6]),(0,[z0,z1,z22,z280,z5,z6])],[(0,[z1188,z0,z1,z4,z5,z6]),(0,[z0,z1189,z1,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z1190,z5,z6]),(0,[z0,z1,z4,z5,z6,z1191]),(0,[z17,z0,z1,z351,z5,z6]),(0,[z1192,z0,z1,z4,z5,z6]),(0,[z0,z165,z1,z4,z327,z6]),(0,[z0,z23,z1,z2,z257,z6]),(0,[z0,z19,z1,z388,z5,z6]),(0,[z11,z0,z1,z2,z4,z709]),(0,[z0,z284,z23,z2,z4,z6]),(0,[z0,z23,z2,z4,z6,z136])],[(0,[z0,z1,z2,z1193,z5,z6]),(0,[z14,z0,z1,z4,z379,z6]),(0,[z0,z1,z296,z4,z421,z6]),(0,[z0,z1,z2,z1194,z4,z6])],[(0,[z0,z30,z1,z216,z5,z6]),(0,[z26,z1,z4,z5,z536,z6]),(0,[z0,z1,z4,z351,z5,z6]),(0,[z0,z1,z2,z5,z1195,z6]),(0,[z203,z1,z2,z4,z5,z876]),(0,[z0,z1,z4,z419,z472,z6]),(0,[z113,z1,z4,z5,z436,z39])],[(0,[z17,z0,z366,z1,z5,z6]),(0,[z0,z1,z220,z1196,z5,z6]),(0,[z11,z0,z30,z19,z1,z6]),(0,[z0,z1,z2,z109,z6,z347])],[(0,[z0,z19,z1,z2,z5,z6]),(0,[z0,z1,z48,z253,z5,z6]),(0,[z25,z19,z1,z2,z5,z47]),(0,[z0,z30,z1,z4,z6,z215]),(0,[z0,z30,z1,z5,z6,z57]),(0,[z0,z1,z52,z8,z85,z6])],[(0,[z0,z1,z1197,z4,z5,z6]),(0,[z17,z0,z1,z2,z42,z6]),(0,[z0,z1107,z1,z2,z5,z6]),(0,[z72,z0,z1,z2,z5,z6]),(0,[z0,z1,z48,z49,z5,z6]),(0,[z693,z0,z1,z4,z5,z39])],[(0,[z0,z1,z2,z4,z1198,z6]),(0,[z0,z1,z2,z4,z1199,z6]),(0,[z0,z1,z2,z1200,z5,z6]),(0,[z0,z30,z1,z220,z5,z6]),(0,[z0,z334,z2,z4,z411,z6]),(0,[z1201,z0,z1,z2,z5,z6]),(0,[z0,z1,z4,z5,z6,z1202]),(0,[z0,z1,z2,z123,z5,z869])],[(0,[z1,z868,z2,z4,z5,z6]),(0,[z1203,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z5,z6,z1204]),(0,[z0,z19,z2,z5,z6,z288]),(0,[z0,z1,z2,z4,z818,z6]),(0,[z0,z1,z1023,z4,z5,z6])],[(0,[z1205,z0,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z960,z6]),(0,[z0,z1,z4,z318,z1206,z6]),(0,[z0,z1,z1207,z4,z5,z6]),(0,[z17,z0,z110,z2,z66,z6]),(0,[z0,z1,z2,z4,z1208,z6]),(0,[z0,z1,z2,z280,z147,z6])],[(0,[z0,z334,z2,z221,z5,z6]),(0,[z0,z1,z2,z5,z81,z585]),(0,[z11,z691,z0,z2,z4,z6])],[(0,[z0,z1,z1209,z2,z4,z6]),(0,[z0,z1,z2,z4,z1210,z6]),(0,[z204,z1,z2,z102,z5,z6]),(0,[z17,z0,z1,z2,z1164,z6]),(0,[z11,z0,z1,z2,z1211,z6]),(0,[z112,z0,z1,z4,z6,z171])],[(0,[z0,z1,z2,z4,z1212,z6]),(0,[z1,z2,z4,z29,z1139,z6]),(0,[z0,z1,z22,z4,z5,z429]),(0,[z17,z0,z417,z2,z5,z6])],[(0,[z0,z1,z2,z1213,z5,z6]),(0,[z0,z1,z2,z5,z1214,z6]),(0,[z0,z19,z1,z2,z126,z6]),(0,[z0,z1,z4,z5,z1215,z6]),(0,[z0,z71,z1,z5,z344,z6]),(0,[z0,z23,z2,z4,z275,z6])],[(0,[z0,z1,z2,z4,z143,z467]),(0,[z0,z30,z1,z4,z231,z6]),(0,[z17,z0,z1,z2,z5,z744]),(0,[z0,z19,z1,z2,z369,z6]),(0,[z0,z1,z22,z4,z5,z706])],[(0,[z164,z202,z108,z2,z5,z6]),(0,[z0,z1,z2,z1216,z5,z6]),(0,[z297,z0,z1,z4,z327,z6]),(0,[z0,z138,z1,z4,z5,z6]),(0,[z0,z1,z48,z286,z5,z6]),(0,[z0,z1,z2,z137,z5,z6]),(0,[z0,z30,z15,z362,z5,z6]),(0,[z1217,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z1218,z5,z6]),(0,[z0,z107,z1,z2,z537,z6]),(0,[z0,z1219,z1,z2,z4,z6])]],
   [[(0,[z0,z1,z2,z4,z1220,z6]),(0,[z0,z1221,z1,z2,z5,z6]),(0,[z11,z17,z14,z0,z1,z6]),(0,[z0,z23,z1,z4,z1006,z6]),(0,[z0,z1,z2,z83,z85,z6])],[(0,[z0,z1,z351,z109,z5,z6]),(0,[z25,z311,z1,z4,z5,z6]),(0,[z0,z1,z4,z5,z1222,z6]),(0,[z0,z1,z306,z4,z129,z6]),(0,[z0,z107,z1,z306,z33,z6])],[(0,[z11,z202,z0,z1,z2,z6]),(0,[z0,z1,z4,z1223,z5,z6]),(0,[z251,z276,z1,z4,z5,z6]),(0,[z0,z1224,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z1225,z6])],[(0,[z60,z0,z1,z280,z5,z6]),(0,[z14,z0,z1,z4,z411,z6]),(0,[z54,z0,z1,z52,z4,z6])],[(0,[z0,z1226,z1,z4,z5,z6])],[(0,[z353,z1,z104,z4,z5,z6]),(0,[z0,z1,z2,z4,z37,z6]),(0,[z149,z1,z385,z4,z29,z6]),(0,[z274,z18,z1,z2,z5,z6]),(0,[z0,z1,z48,z413,z5,z6]),(0,[z0,z23,z1,z2,z123,z81]),(0,[z0,z1,z2,z83,z62,z6]),(0,[z0,z1227,z1,z2,z5,z6]),(0,[z0,z237,z1,z2,z195,z6]),(0,[z0,z1228,z1,z2,z4,z6]),(0,[z0,z1,z31,z260,z5,z6])],[(0,[z26,z498,z1,z4,z5,z6]),(0,[z0,z1,z1229,z4,z5,z6]),(0,[z11,z14,z0,z4,z56,z6]),(0,[z17,z0,z23,z1,z2,z6]),(0,[z0,z1,z2,z1230,z5,z6]),(0,[z0,z566,z1,z2,z33,z6])],[(0,[z1231,z0,z1,z2,z4,z5]),(0,[z17,z0,z384,z2,z5,z6]),(0,[z0,z1,z2,z4,z1232,z6]),(0,[z0,z23,z540,z2,z4,z6]),(0,[z14,z0,z1,z221,z5,z6]),(0,[z0,z1,z2,z1233,z5,z6]),(0,[z0,z1,z2,z4,z1234,z6]),(0,[z0,z1,z2,z1235,z5,z6]),(0,[z0,z1,z2,z4,z195,z6])],[(0,[z17,z14,z0,z390,z5,z6]),(0,[z1236,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z421,z6]),(0,[z0,z1140,z1,z2,z4,z6]),(0,[z25,z1,z2,z4,z421,z47]),(0,[z0,z19,z1,z419,z5,z6]),(0,[z159,z0,z1,z2,z5,z620])],[(0,[z0,z30,z1,z253,z5,z6]),(0,[z0,z30,z509,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z1237]),(0,[z1238,z0,z1,z2,z5,z6]),(0,[z11,z940,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z838,z34])],[(0,[z14,z403,z0,z1,z4,z6]),(0,[z60,z1,z4,z5,z6,z290]),(0,[z0,z30,z1,z257,z5,z6]),(0,[z0,z1,z93,z5,z6,z611])],[(0,[z14,z125,z92,z4,z5,z6]),(0,[z0,z1,z2,z1239,z5,z6]),(0,[z1240,z1,z2,z4,z5,z6]),(0,[z0,z1,z88,z109,z5,z6])],[(0,[z0,z729,z2,z4,z5,z6]),(0,[z0,z30,z1,z4,z200,z6]),(0,[z11,z0,z23,z2,z4,z6]),(0,[z0,z1,z2,z1241,z5,z6]),(0,[z0,z1,z2,z4,z1242,z6]),(0,[z1243,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z1244,z6])],[(0,[z14,z61,z1,z4,z12,z6]),(0,[z14,z0,z1,z4,z147,z6]),(0,[z11,z0,z1,z2,z137,z6]),(0,[z17,z783,z0,z1,z2,z6]),(0,[z17,z0,z1,z5,z6,z171]),(0,[z0,z107,z359,z1,z2,z6]),(0,[z11,z0,z1,z836,z4,z6]),(0,[z0,z1,z2,z33,z6,z620]),(0,[z0,z1,z4,z5,z1245,z6])],[(0,[z125,z30,z92,z4,z5,z6])]],
   [[(0,[z14,z0,z1,z234,z5,z6]),(0,[z1246,z0,z1,z2,z5,z6]),(0,[z0,z1,z4,z5,z6,z171]),(0,[z17,z0,z19,z23,z2,z6]),(0,[z11,z17,z0,z2,z66,z6]),(0,[z0,z19,z1,z2,z6,z184])],[(0,[z25,z14,z1,z4,z5,z47]),(0,[z14,z0,z1,z5,z6,z238]),(0,[z0,z1,z1247,z4,z5,z6])],[(0,[z292,z164,z1,z2,z4,z5]),(0,[z0,z1,z4,z5,z6,z1248]),(0,[z14,z130,z1,z4,z5,z6])],[(0,[z0,z1,z2,z1249,z5,z6]),(0,[z0,z1,z2,z408,z379,z6])],[(0,[z26,z1,z296,z4,z5,z6]),(0,[z0,z1250,z1,z4,z5,z6]),(0,[z0,z1,z2,z5,z6,z1251]),(0,[z0,z23,z1,z2,z1218,z6])],[(0,[z0,z30,z1,z4,z5,z6]),(0,[z0,z1,z1252,z4,z5,z6]),(0,[z0,z1,z2,z4,z1253,z6]),(0,[z0,z1,z2,z4,z143,z469]),(0,[z0,z1,z5,z344,z96,z6])],[(0,[z0,z19,z1,z2,z1254,z6]),(0,[z0,z19,z1,z2,z187,z6])],[(0,[z14,z0,z540,z4,z5,z6]),(0,[z14,z0,z1,z83,z5,z6]),(0,[z0,z1255,z1,z2,z5,z6]),(0,[z94,z0,z1,z2,z4,z516]),(0,[z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z1256,z5,z6])],[(0,[z0,z23,z1,z48,z49,z6]),(0,[z0,z1,z558,z4,z85,z6])],[(0,[z0,z1,z383,z408,z5,z6]),(0,[z0,z1,z2,z1257,z5,z6]),(0,[z1258,z0,z1,z2,z5,z6])],[(0,[z0,z1259,z2,z4,z5,z6]),(0,[z14,z0,z1,z4,z764,z6]),(0,[z0,z1,z2,z4,z1260,z6])],[(0,[z14,z0,z71,z1,z5,z6]),(0,[z0,z1094,z1,z2,z4,z6]),(0,[z54,z0,z1,z473,z4,z6]),(0,[z0,z23,z1,z2,z1261,z6])],[(0,[z14,z0,z1,z4,z495,z6]),(0,[z28,z0,z23,z2,z4,z6]),(0,[z14,z0,z1,z260,z5,z6]),(0,[z0,z1,z2,z4,z6,z1262]),(0,[z0,z1,z31,z4,z6,z34])],[(0,[z0,z19,z2,z43,z5,z6]),(0,[z0,z1,z4,z5,z1263,z6])],[(0,[z0,z1,z1264,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1265]),(0,[z0,z237,z30,z1,z5,z6]),(0,[z0,z138,z19,z1,z5,z6]),(0,[z0,z1,z4,z85,z849,z6]),(0,[z0,z1,z4,z5,z6,z776])],[(0,[z0,z1,z2,z4,z1266,z6]),(0,[z0,z30,z217,z4,z5,z6]),(0,[z0,z1,z2,z1267,z5,z6])]],
   [[(0,[z164,z403,z108,z2,z4,z6]),(0,[z17,z0,z1,z2,z37,z6]),(0,[z0,z107,z1,z4,z228,z6])],[(1,[z1,z2,z994,z5,z6]),(0,[z203,z1,z2,z4,z5,z99]),(0,[z17,z0,z165,z1,z62,z6]),(0,[z17,z0,z1,z371,z5,z6]),(0,[z0,z23,z1,z194,z4,z6])],[(0,[z0,z1,z2,z1268,z5,z6]),(0,[z17,z0,z1,z2,z195,z6]),(0,[z0,z19,z2,z919,z5,z6]),(0,[z1269,z0,z1,z4,z5,z6]),(0,[z0,z1,z2,z260,z6,z34])],[(0,[z0,z1,z2,z4,z1270,z6]),(0,[z0,z1,z2,z1271,z5,z6]),(0,[z508,z151,z1,z4,z5,z6])],[(0,[z17,z26,z1,z140,z5,z6]),(0,[z17,z0,z1,z2,z421,z6]),(0,[z0,z71,z1,z2,z5,z6]),(0,[z11,z0,z1,z2,z1101,z6])],[(0,[z0,z1,z2,z257,z231,z6]),(0,[z151,z0,z19,z1,z5,z6])],[(0,[z508,z92,z2,z4,z5,z6]),(0,[z1272,z0,z1,z4,z5,z6]),(0,[z1273,z1,z2,z4,z5,z6]),(0,[z1274,z1,z2,z4,z5,z6]),(0,[z0,z1,z1275,z4,z5,z6]),(0,[z0,z1,z2,z5,z329,z205]),(0,[z11,z0,z697,z2,z4,z6]),(0,[z0,z1,z2,z1276,z5,z6]),(0,[z0,z107,z1,z2,z580,z6]),(0,[z0,z1,z1277,z4,z5,z6]),(0,[z0,z1,z2,z4,z1278,z6]),(0,[z106,z0,z1,z2,z91,z34])],[(0,[z17,z0,z1,z625,z2,z6]),(0,[z0,z1,z2,z220,z5,z6]),(0,[z689,z0,z19,z2,z5,z6]),(0,[z0,z1279,z1,z2,z5,z6]),(0,[z11,z0,z1,z4,z228,z6]),(0,[z63,z452,z1,z2,z5,z6]),(0,[z17,z0,z285,z1,z2,z6]),(0,[z1280,z0,z1,z4,z5,z6])],[(0,[z0,z1,z1281,z4,z5,z6]),(0,[z1282,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z1283,z5,z6]),(0,[z11,z0,z2,z4,z64,z6]),(0,[z0,z1,z4,z5,z1284,z6]),(0,[z151,z0,z1,z4,z6,z215]),(0,[z0,z1,z1184,z4,z5,z6])],[(0,[z0,z1,z2,z5,z6,z1285]),(0,[z0,z30,z1,z91,z5,z6]),(0,[z0,z1,z4,z5,z192,z183]),(0,[z17,z0,z2,z50,z5,z6]),(0,[z0,z23,z1,z4,z388,z6]),(0,[z0,z1,z4,z129,z62,z6]),(0,[z1,z2,z4,z1286,z5,z6])],[(0,[z0,z1287,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z1288,z6]),(0,[z17,z977,z1,z2,z5,z6]),(0,[z0,z19,z1,z75,z5,z6]),(0,[z130,z1,z52,z4,z5,z6])],[(0,[z0,z19,z1,z2,z318,z6]),(0,[z0,z1,z2,z5,z1289,z6]),(0,[z17,z0,z1,z5,z228,z6]),(0,[z0,z1,z1290,z4,z5,z6]),(0,[z0,z1291,z1,z2,z4,z6]),(0,[z0,z1292,z1,z2,z5,z6])],[(0,[z11,z0,z1,z2,z220,z6]),(0,[z0,z1,z2,z1293,z5,z6]),(0,[z0,z107,z1,z93,z62,z6]),(0,[z0,z1,z2,z4,z874,z6]),(0,[z1294,z0,z1,z2,z4,z6])],[(0,[z0,z1,z269,z93,z5,z6])],[(0,[z0,z23,z2,z4,z256,z6]),(0,[z0,z1295,z1,z4,z5,z6]),(0,[z0,z311,z1,z853,z5,z6]),(0,[z11,z0,z641,z2,z4,z6]),(0,[z0,z1,z2,z4,z1296,z6]),(1,[z0,z1,z4,z5,z776])],[(0,[z14,z0,z444,z235,z4,z6]),(0,[z0,z30,z1,z97,z5,z6]),(0,[z0,z30,z15,z4,z346,z6])]],
   [[(0,[z17,z0,z561,z1,z5,z6]),(0,[z0,z1,z2,z1297,z5,z6]),(0,[z0,z1,z4,z5,z6,z1298]),(0,[z1299,z0,z1,z4,z5,z6]),(0,[z0,z1,z2,z1300,z5,z6]),(0,[z0,z285,z30,z1,z4,z6]),(0,[z17,z0,z1,z2,z1253,z6])],[(0,[z0,z1,z2,z20,z571,z6]),(0,[z0,z165,z1,z4,z849,z6])],[(0,[z0,z1,z2,z1301,z5,z6]),(0,[z13,z0,z19,z2,z5,z24]),(0,[z11,z0,z1,z4,z6,z248]),(0,[z0,z23,z1,z2,z708,z6]),(0,[z0,z1,z2,z172,z33,z6]),(0,[z0,z2,z4,z5,z6,z1302])],[(0,[z0,z23,z1,z2,z408,z6]),(0,[z26,z0,z1,z8,z5,z6]),(0,[z0,z1303,z1,z4,z5,z6]),(0,[z11,z0,z71,z1,z2,z6]),(0,[z1,z2,z5,z6,z354,z236])],[(0,[z0,z1,z385,z4,z42,z6]),(0,[z0,z30,z19,z1,z5,z6]),(0,[z17,z0,z629,z2,z5,z6])],[(0,[z202,z0,z1,z2,z5,z6]),(0,[z17,z14,z0,z1,z5,z6]),(0,[z0,z1166,z235,z4,z5,z6]),(0,[z0,z1,z1166,z4,z5,z6]),(0,[z17,z0,z1,z2,z1260,z6]),(0,[z0,z23,z2,z55,z390,z6]),(0,[z0,z1,z4,z849,z62,z6])],[(0,[z164,z625,z108,z2,z4,z6]),(0,[z1,z2,z4,z1139,z12,z6]),(0,[z0,z1,z2,z1304,z5,z6]),(0,[z17,z14,z0,z30,z5,z6]),(0,[z0,z1,z2,z915,z5,z6]),(0,[z17,z0,z1,z5,z6,z248]),(0,[z11,z0,z1,z2,z197,z6]),(0,[z11,z0,z1,z4,z344,z6]),(0,[z0,z1,z2,z4,z5,z838])],[(0,[z0,z1305,z1,z2,z4,z6]),(0,[z14,z0,z686,z4,z5,z6]),(0,[z0,z185,z1,z4,z62,z6])],[(0,[z0,z1,z4,z5,z6,z1306]),(0,[z0,z1307,z2,z4,z5,z6]),(0,[z300,z14,z0,z4,z5,z6]),(0,[z0,z1,z1308,z4,z5,z6])],[(0,[z92,z334,z2,z4,z5,z6]),(0,[z0,z40,z1,z781,z5,z6])],[(0,[z14,z0,z1,z535,z5,z6]),(0,[z0,z23,z1,z196,z4,z6]),(0,[z0,z1309,z1,z2,z5,z6]),(0,[z0,z30,z1,z316,z4,z6]),(0,[z17,z1274,z1,z2,z5,z6])],[(0,[z0,z1,z2,z4,z1310,z6]),(0,[z0,z1,z2,z253,z5,z6]),(0,[z1311,z0,z1,z2,z4,z6]),(0,[z17,z0,z30,z1,z5,z6])],[(0,[z0,z1,z1312,z4,z5,z6]),(0,[z0,z1,z4,z5,z1313,z6]),(0,[z0,z1,z2,z257,z5,z6]),(0,[z0,z1,z2,z1314,z5,z6]),(0,[z17,z1315,z1,z2,z5,z6]),(0,[z11,z0,z1,z2,z6,z57]),(0,[z113,z0,z1,z4,z5,z39]),(0,[z0,z1,z2,z320,z147,z6]),(0,[z0,z1,z1316,z4,z5,z6]),(0,[z1317,z0,z1,z4,z5,z6])],[(0,[z403,z0,z561,z1,z4,z6])],[(0,[z0,z1,z2,z408,z495,z6]),(0,[z11,z17,z0,z2,z7,z6]),(0,[z0,z1,z2,z1318,z4,z6])],[(0,[z17,z0,z1,z542,z2,z5]),(0,[z0,z1,z2,z4,z6,z1319]),(0,[z1320,z0,z1,z4,z5,z6]),(0,[z14,z106,z0,z1,z4,z34]),(0,[z0,z19,z2,z43,z187,z6])]],
   [[(0,[z556,z1,z104,z4,z5,z6]),(0,[z0,z1,z4,z1321,z5,z6]),(0,[z17,z0,z1,z88,z5,z6]),(0,[z0,z1,z2,z752,z5,z6])],[(0,[z0,z1,z2,z1322,z5,z6])],[(0,[z0,z1,z2,z4,z6,z1323])],[(0,[z403,z0,z366,z1,z4,z6]),(0,[z0,z107,z1,z2,z603,z6]),(0,[z1324,z1,z2,z4,z5,z6])],[(0,[z17,z0,z539,z2,z5,z6]),(0,[z17,z0,z87,z2,z5,z6]),(0,[z0,z1325,z1,z2,z5,z6])],[(0,[z0,z285,z19,z1,z2,z6]),(0,[z11,z0,z1,z2,z280,z6]),(0,[z0,z1326,z1,z2,z5,z6])],[(0,[z0,z1,z2,z1327,z5,z6]),(0,[z0,z1,z492,z4,z582,z6]),(0,[z0,z285,z1,z2,z260,z6])],[(0,[z0,z19,z1,z2,z379,z6]),(0,[z17,z0,z2,z126,z66,z6]),(0,[z0,z1,z2,z4,z849,z6])],[(0,[z403,z0,z30,z1,z4,z6]),(0,[z11,z0,z1,z2,z257,z6]),(0,[z0,z1,z4,z147,z6,z39]),(0,[z0,z1328,z1,z2,z5,z6])],[(0,[z0,z1,z2,z5,z6,z1329]),(0,[z151,z0,z1,z4,z5,z6])],[(0,[z11,z17,z14,z0,z4,z6]),(0,[z0,z23,z1,z2,z96,z6])],[(0,[z0,z1,z2,z4,z1330,z6]),(0,[z11,z0,z632,z2,z4,z6]),(0,[z14,z1,z4,z5,z6,z1331]),(0,[z0,z138,z1,z4,z126,z6]),(0,[z11,z0,z356,z1,z4,z6])],[(0,[z0,z30,z1,z4,z318,z6]),(0,[z0,z1,z2,z1332,z5,z6]),(0,[z0,z1333,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z1334,z6])],[(0,[z17,z14,z0,z5,z56,z6]),(0,[z14,z0,z23,z235,z4,z6])],[(0,[z890,z0,z1,z2,z5,z6])],[(0,[z0,z30,z1,z4,z1335,z6]),(0,[z0,z30,z19,z15,z5,z6]),(0,[z0,z19,z1,z5,z431,z6]),(0,[z0,z1,z2,z1336,z5,z6]),(0,[z0,z1,z2,z4,z5,z869])]],
   [[(0,[z0,z1,z2,z1156,z5,z6]),(0,[z0,z1,z2,z1211,z5,z6]),(0,[z130,z23,z1,z2,z4,z6])],[(0,[z26,z1,z140,z4,z68,z6]),(0,[z0,z1,z336,z4,z1266,z6]),(0,[z0,z1,z2,z937,z5,z6]),(0,[z0,z1,z4,z5,z6,z1337]),(0,[z17,z0,z1,z1275,z5,z6]),(0,[z0,z1,z1338,z2,z4,z6]),(0,[z13,z0,z2,z5,z354,z24]),(0,[z0,z1,z2,z794,z5,z6])],[(0,[z11,z36,z1,z2,z117,z6]),(0,[z0,z311,z1,z4,z916,z6]),(0,[z1339,z14,z1,z4,z5,z6]),(0,[z1340,z0,z1,z2,z4,z6]),(0,[z0,z1,z4,z5,z6,z1341]),(0,[z0,z1,z2,z20,z6,z389]),(0,[z0,z1342,z1,z2,z5,z6])],[(0,[z0,z1343,z1,z4,z5,z6]),(0,[z1344,z0,z1,z2,z5,z6])],[(0,[z292,z17,z0,z1,z2,z5]),(0,[z11,z125,z92,z2,z4,z6]),(0,[z0,z1,z1345,z2,z5,z6]),(0,[z0,z23,z198,z2,z4,z6]),(0,[z1346,z0,z2,z4,z5,z6])],[(0,[z61,z1,z2,z4,z12,z6]),(0,[z191,z0,z1,z2,z482,z6]),(0,[z0,z1,z2,z4,z6,z1115])],[(0,[z60,z1,z104,z4,z5,z6]),(0,[z17,z0,z30,z15,z5,z6]),(0,[z0,z1,z4,z5,z953,z6]),(0,[z0,z285,z1,z2,z4,z6]),(0,[z0,z1347,z1,z2,z4,z6])],[(0,[z1348,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z1349,z6]),(0,[z17,z0,z1,z471,z5,z6]),(0,[z0,z1,z2,z4,z1350,z6])],[(0,[z25,z30,z1,z4,z5,z47]),(0,[z0,z23,z1,z760,z4,z6]),(0,[z0,z1,z2,z4,z1351,z6])],[(0,[z0,z1,z1352,z4,z5,z6]),(0,[z0,z19,z1,z2,z411,z6]),(0,[z279,z0,z1,z2,z571,z6]),(0,[z0,z23,z1,z2,z91,z6]),(0,[z1353,z1,z2,z4,z5,z6])],[(0,[z0,z1354,z2,z4,z5,z6]),(0,[z456,z0,z1,z474,z5,z6]),(0,[z0,z30,z1,z5,z96,z6]),(0,[z11,z130,z1,z2,z4,z6]),(1,[z0,z2,z4,z922,z6]),(0,[z0,z23,z1,z2,z801,z6])],[(0,[z14,z0,z551,z4,z5,z6]),(0,[z14,z0,z1,z280,z5,z6]),(0,[z113,z0,z19,z1,z5,z39]),(0,[z1,z2,z4,z5,z6,z1355]),(0,[z0,z1,z2,z20,z818,z6])],[(0,[z0,z23,z1,z383,z4,z6]),(0,[z0,z1,z2,z1356,z5,z6]),(0,[z1357,z0,z1,z2,z4,z6]),(0,[z0,z1,z1358,z4,z5,z6]),(0,[z0,z682,z1,z4,z62,z6])],[(0,[z0,z1359,z1,z4,z5,z6]),(0,[z14,z1,z4,z5,z6,z236]),(0,[z11,z0,z1,z2,z123,z81])],[(0,[z403,z0,z1,z216,z2,z6]),(0,[z1315,z30,z1,z4,z5,z6]),(0,[z0,z30,z265,z4,z5,z6]),(0,[z112,z151,z0,z1,z4,z6])],[(0,[z292,z11,z0,z1,z2,z4]),(0,[z0,z1,z2,z4,z6,z1360]),(0,[z0,z1361,z1,z2,z5,z6]),(0,[z203,z1,z660,z2,z4,z5]),(0,[z0,z308,z1,z581,z4,z6]),(0,[z0,z1,z2,z4,z1362,z6])]],
   [[(0,[z681,z92,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1363,z6]),(0,[z11,z0,z643,z2,z4,z6]),(0,[z11,z293,z1,z2,z102,z6]),(0,[z1,z2,z4,z994,z5,z6]),(0,[z0,z1,z2,z97,z5,z6]),(0,[z0,z1,z2,z5,z6,z1364]),(0,[z279,z0,z1,z2,z608,z6]),(0,[z0,z1,z2,z4,z1365,z6])],[(0,[z292,z0,z2,z4,z5,z24]),(0,[z0,z1,z1366,z4,z5,z6]),(0,[z30,z1,z1367,z4,z5,z6]),(0,[z0,z30,z1,z4,z126,z6]),(0,[z0,z1,z2,z4,z1130,z6]),(0,[z512,z0,z1,z2,z5,z205])],[(0,[z0,z1368,z1,z2,z4,z6]),(0,[z1,z104,z4,z5,z6,z291]),(0,[z17,z0,z1,z336,z5,z6]),(0,[z0,z30,z1,z4,z369,z6]),(0,[z0,z1,z2,z5,z197,z6]),(0,[z11,z0,z40,z1,z93,z6]),(0,[z0,z1,z2,z20,z260,z6]),(0,[z0,z1,z31,z4,z143,z6])],[(0,[z0,z19,z1,z1104,z5,z6]),(0,[z11,z0,z1,z830,z4,z6]),(0,[z0,z1,z2,z1369,z5,z6])],[(0,[z292,z0,z366,z1,z4,z5]),(0,[z0,z1,z2,z4,z1370,z6]),(0,[z0,z30,z1,z1371,z5,z6]),(0,[z0,z19,z1,z2,z147,z6]),(0,[z0,z23,z1,z2,z97,z6])],[(0,[z0,z311,z1,z4,z949,z6]),(0,[z0,z1,z2,z5,z6,z1372])],[(0,[z0,z1373,z1,z2,z5,z6]),(0,[z0,z1374,z1,z2,z4,z6]),(0,[z0,z1375,z1,z4,z5,z6]),(0,[z0,z1376,z1,z2,z5,z6]),(0,[z0,z1,z52,z4,z85,z6])],[(0,[z17,z0,z1,z385,z5,z6]),(0,[z17,z0,z1,z2,z1334,z6]),(0,[z1377,z0,z1,z2,z5,z6])],[(0,[z0,z1,z2,z4,z1378,z5]),(0,[z0,z30,z1,z4,z379,z6]),(0,[z0,z40,z53,z1,z5,z6]),(0,[z0,z1,z2,z5,z6,z57]),(0,[z0,z1,z2,z4,z6,z215]),(0,[z0,z1,z4,z5,z849,z6]),(0,[z0,z1,z2,z260,z143,z6])],[(0,[z14,z0,z1,z4,z582,z6]),(0,[z0,z1,z2,z5,z6,z1379]),(0,[z0,z23,z2,z4,z6,z335])],[(0,[z1,z104,z868,z4,z5,z6]),(0,[z655,z0,z1,z2,z4,z34]),(0,[z508,z334,z2,z4,z5,z6]),(0,[z0,z539,z1,z48,z5,z6])],[(0,[z0,z1,z4,z5,z1380,z6]),(0,[z0,z1,z1381,z4,z5,z6]),(0,[z17,z0,z217,z2,z5,z6]),(0,[z508,z144,z1,z2,z4,z5])],[(0,[z0,z1,z2,z4,z1382,z6]),(0,[z17,z0,z361,z2,z5,z6]),(0,[z0,z1,z2,z4,z1383,z6])],[(0,[z0,z1,z2,z4,z5,z1384]),(0,[z0,z1,z336,z253,z5,z6]),(0,[z11,z0,z1,z861,z4,z6]),(0,[z11,z151,z0,z1,z4,z6]),(0,[z0,z23,z1,z4,z6,z786]),(0,[z0,z120,z1,z93,z5,z6]),(0,[z0,z1,z2,z4,z21,z145]),(0,[z0,z1,z4,z5,z1385,z6])],[(0,[z0,z1,z336,z49,z5,z6]),(0,[z0,z1,z4,z5,z1386,z6]),(0,[z17,z0,z334,z2,z5,z6]),(0,[z14,z0,z1,z362,z5,z6]),(0,[z14,z0,z316,z235,z4,z6]),(0,[z0,z1,z1387,z4,z5,z6]),(0,[z0,z1388,z1,z4,z5,z6])],[(0,[z25,z1,z2,z4,z5,z90]),(0,[z14,z0,z30,z23,z4,z6]),(0,[z14,z0,z1,z123,z5,z81]),(0,[z0,z30,z1,z4,z1389,z6]),(0,[z0,z30,z1,z55,z5,z6]),(0,[z1390,z0,z1,z2,z4,z6]),(0,[z0,z1,z48,z268,z5,z6]),(0,[z130,z1,z4,z5,z62,z6]),(0,[z512,z0,z107,z1,z2,z6])]],
   [[(0,[z0,z1,z4,z5,z228,z6]),(0,[z14,z0,z1,z4,z6,z282]),(0,[z14,z0,z1166,z4,z5,z6]),(0,[z30,z1,z4,z5,z6,z236]),(0,[z0,z19,z1,z2,z764,z6]),(0,[z11,z0,z1,z48,z49,z6])],[(0,[z0,z1,z2,z4,z5,z1391]),(0,[z0,z1,z296,z4,z5,z6]),(0,[z14,z0,z23,z4,z390,z6]),(0,[z0,z40,z1,z433,z5,z6]),(0,[z294,z89,z1,z2,z4,z6]),(0,[z0,z1392,z1,z2,z4,z6])],[(0,[z0,z19,z1,z2,z495,z6]),(0,[z0,z1,z2,z4,z1393,z6]),(0,[z0,z1,z2,z4,z231,z6]),(0,[z17,z0,z1,z2,z1350,z6]),(0,[z0,z23,z2,z4,z922,z6])],[(0,[z14,z0,z406,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1394]),(1,[z0,z1,z781,z5,z6])],[(0,[z0,z30,z1,z4,z6,z184]),(0,[z0,z1,z861,z4,z5,z6]),(0,[z0,z1,z2,z109,z482,z6]),(0,[z11,z1180,z1,z2,z4,z6]),(0,[z323,z0,z1,z307,z4,z6]),(0,[z0,z1,z2,z93,z129,z6])],[(0,[z0,z1395,z2,z4,z5,z6]),(0,[z0,z1,z2,z157,z421,z6])],[(0,[z0,z1,z2,z4,z1028,z6])],[(0,[z0,z1,z2,z4,z1396,z6]),(0,[z0,z19,z697,z2,z5,z6]),(0,[z0,z107,z1,z2,z488,z6]),(0,[z0,z1397,z1,z2,z4,z6])],[(0,[z11,z14,z0,z92,z4,z6]),(0,[z159,z0,z1,z2,z5,z105])],[(0,[z483,z1,z2,z4,z29,z6]),(0,[z11,z0,z1,z194,z4,z6]),(0,[z1,z2,z4,z5,z6,z1398])],[(0,[z0,z1,z1399,z4,z5,z6]),(0,[z0,z23,z1,z296,z4,z6]),(0,[z0,z30,z1,z4,z187,z6]),(0,[z11,z0,z1,z1400,z4,z6]),(0,[z0,z1,z4,z5,z6,z1401])],[(0,[z0,z1,z1402,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z248]),(0,[z508,z11,z1,z2,z4,z6]),(0,[z0,z1,z2,z20,z608,z6]),(0,[z0,z1,z2,z4,z1403,z6])],[(0,[z0,z1,z2,z1404,z5,z6]),(1,[z1,z868,z4,z5,z6]),(0,[z427,z0,z23,z2,z4,z6]),(0,[z0,z1405,z1,z2,z4,z6]),(0,[z72,z151,z0,z1,z5,z6]),(0,[z0,z1,z22,z8,z5,z6])],[(0,[z14,z0,z1,z20,z109,z6]),(0,[z0,z1,z52,z4,z426,z6]),(0,[z17,z0,z1,z5,z344,z6]),(0,[z0,z1,z2,z4,z1406,z6])],[(0,[z0,z1,z252,z4,z5,z6]),(0,[z0,z1,z2,z220,z29,z6]),(0,[z14,z0,z76,z4,z5,z6]),(0,[z0,z30,z1,z1407,z5,z6])],[(0,[z0,z1,z4,z1408,z5,z6]),(0,[z0,z1409,z1,z4,z5,z6]),(1,[z1,z2,z4,z1139,z6]),(0,[z1,z2,z4,z5,z1139,z6]),(0,[z0,z1,z4,z5,z344,z6]),(0,[z229,z0,z30,z4,z5,z6]),(0,[z0,z1,z2,z5,z6,z1410]),(0,[z0,z1,z4,z5,z1411,z6]),(0,[z159,z0,z285,z1,z2,z6]),(0,[z0,z1,z2,z1412,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z1413,z6])],[(0,[z0,z30,z1,z157,z5,z6]),(0,[z0,z308,z1,z4,z493,z6]),(0,[z11,z0,z1,z4,z388,z6]),(0,[z11,z0,z1,z1414,z4,z6]),(0,[z0,z1,z2,z4,z200,z6])],[(0,[z1,z2,z994,z102,z5,z6]),(0,[z274,z1,z2,z102,z5,z6]),(0,[z0,z23,z1,z2,z55,z6])],[(0,[z0,z1,z2,z4,z1058,z6]),(0,[z113,z0,z1,z4,z5,z90]),(0,[z130,z1,z140,z4,z5,z6]),(0,[z36,z1,z117,z351,z5,z6]),(0,[z11,z0,z484,z2,z4,z6]),(0,[z17,z0,z1,z2,z6,z215]),(0,[z300,z0,z19,z2,z5,z6]),(0,[z0,z23,z1,z2,z83,z6]),(0,[z13,z0,z4,z5,z171,z24]),(0,[z0,z1,z2,z4,z1415,z6])],[(0,[z19,z1,z2,z5,z6,z236]),(0,[z0,z1,z2,z4,z1416,z6]),(0,[z0,z1,z52,z4,z129,z6]),(0,[z1417,z0,z2,z4,z5,z6])],[(0,[z0,z23,z1,z306,z4,z6])],[(0,[z125,z92,z252,z4,z5,z6]),(0,[z25,z674,z1,z2,z4,z5]),(0,[z0,z718,z23,z1,z4,z6]),(0,[z0,z40,z1,z93,z5,z6])],[(0,[z0,z1,z1418,z4,z5,z6]),(0,[z0,z30,z1,z415,z5,z6]),(0,[z0,z237,z1,z2,z5,z6])],[(0,[z0,z1,z2,z5,z6,z1419])],[(0,[z0,z1,z2,z4,z5,z6]),(0,[z25,z1,z2,z4,z5,z47]),(0,[z0,z217,z2,z4,z421,z6]),(0,[z0,z1,z4,z5,z6,z1147]),(0,[z0,z1,z2,z1420,z5,z6])],[(0,[z0,z1421,z2,z4,z5,z6]),(0,[z0,z1,z194,z117,z5,z6]),(0,[z0,z1,z2,z195,z6,z205])],[(0,[z11,z0,z1,z2,z408,z6]),(0,[z14,z0,z1,z4,z68,z6]),(0,[z0,z1,z2,z1422,z5,z6]),(0,[z0,z1,z2,z4,z1423,z6]),(0,[z17,z0,z70,z2,z5,z6]),(0,[z0,z1,z1424,z4,z5,z6]),(0,[z0,z1,z2,z4,z21,z838])],[(0,[z1425,z0,z1,z2,z4,z6]),(0,[z17,z0,z1,z592,z5,z6]),(0,[z0,z23,z2,z4,z50,z6]),(0,[z0,z1,z4,z1426,z5,z6])],[(0,[z17,z14,z0,z108,z5,z6]),(0,[z14,z1324,z1,z4,z5,z6]),(0,[z17,z0,z1,z2,z231,z6]),(0,[z0,z1,z830,z4,z5,z6]),(0,[z0,z23,z1,z2,z6,z793]),(0,[z1427,z1,z2,z4,z5,z6])],[(0,[z25,z92,z144,z2,z4,z5]),(0,[z1428,z0,z334,z4,z5,z6]),(0,[z1429,z0,z334,z2,z4,z6]),(0,[z0,z1,z2,z4,z1430,z6])],[(0,[z1,z2,z4,z5,z6,z236]),(0,[z0,z1,z2,z234,z42,z6])]],
   [[(0,[z0,z1,z2,z4,z955,z6]),(0,[z0,z1,z385,z1304,z5,z6]),(0,[z0,z23,z1,z2,z320,z6])],[(0,[z1431,z0,z1,z2,z4,z6])],[(0,[z164,z11,z108,z2,z4,z6]),(0,[z14,z0,z1,z408,z5,z6]),(0,[z11,z0,z1,z196,z4,z6]),(0,[z14,z0,z1,z4,z472,z6]),(0,[z0,z1,z2,z4,z126,z6]),(0,[z0,z1,z1400,z4,z5,z6])],[(0,[z0,z1,z2,z4,z369,z6])],[(0,[z0,z1432,z1,z2,z5,z6]),(0,[z11,z14,z0,z43,z4,z6]),(0,[z11,z14,z0,z235,z4,z6]),(0,[z0,z15,z1166,z4,z5,z6]),(0,[z0,z1,z371,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1433,z6]),(0,[z1434,z0,z1,z4,z5,z6]),(0,[z14,z0,z137,z235,z5,z6]),(0,[z101,z0,z1,z2,z488,z6]),(0,[z106,z0,z1,z371,z4,z34])],[(0,[z1435,z0,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z1436,z6]),(0,[z0,z1437,z1,z2,z5,z6])],[(0,[z0,z1,z4,z5,z6,z1438]),(0,[z0,z1,z2,z5,z6,z1439]),(0,[z17,z14,z0,z66,z5,z6]),(0,[z14,z0,z19,z235,z5,z6]),(0,[z72,z1,z2,z5,z6,z236])],[(0,[z0,z1,z4,z1440,z5,z6]),(0,[z0,z1441,z1,z2,z4,z6]),(0,[z0,z1442,z1,z4,z5,z6]),(0,[z0,z1,z306,z49,z5,z6])],[(0,[z17,z0,z509,z2,z5,z6]),(0,[z0,z1,z1443,z4,z5,z6]),(0,[z0,z19,z23,z2,z43,z6])],[(0,[z0,z1,z1444,z4,z5,z6]),(0,[z0,z1,z781,z93,z5,z6])],[(0,[z1445,z0,z1,z4,z5,z6]),(0,[z16,z255,z1,z2,z5,z6])],[(0,[z11,z0,z2,z4,z281,z6]),(0,[z14,z1,z4,z5,z6,z436]),(0,[z0,z1,z2,z362,z346,z6]),(0,[z17,z0,z1,z2,z200,z6]),(0,[z0,z1,z2,z1446,z5,z6]),(0,[z0,z1,z2,z280,z418,z6]),(0,[z0,z1,z4,z5,z776,z39])],[(0,[z729,z108,z2,z4,z5,z6]),(0,[z26,z0,z1,z4,z200,z6]),(0,[z17,z0,z30,z66,z5,z6]),(0,[z0,z1,z471,z4,z472,z6]),(0,[z11,z768,z1,z2,z4,z6]),(0,[z0,z1,z2,z91,z5,z6]),(0,[z0,z1,z2,z123,z5,z481]),(0,[z0,z1,z2,z20,z637,z6])],[(0,[z0,z1,z2,z4,z1447,z6]),(0,[z0,z1,z4,z5,z192,z360]),(0,[z14,z0,z1,z4,z346,z6]),(0,[z0,z23,z1,z22,z4,z192]),(0,[z0,z1,z194,z4,z5,z6]),(0,[z0,z1,z2,z4,z1077,z6])],[(0,[z0,z30,z15,z257,z5,z6]),(0,[z0,z1,z2,z738,z5,z6]),(0,[z0,z1,z2,z1448,z5,z6])]],
   [[(0,[z403,z0,z19,z1,z2,z6]),(0,[z60,z11,z1,z104,z4,z6]),(0,[z0,z30,z641,z4,z5,z6]),(0,[z17,z0,z1,z388,z5,z6]),(0,[z11,z0,z1,z2,z1157,z6]),(0,[z0,z1,z2,z4,z1449,z6])],[(0,[z292,z0,z561,z1,z4,z5]),(0,[z0,z23,z1,z2,z535,z6]),(0,[z14,z0,z1,z1029,z5,z6]),(0,[z0,z107,z30,z1,z33,z6]),(0,[z0,z321,z1,z4,z62,z6])],[(0,[z0,z1450,z1,z2,z5,z6]),(0,[z226,z0,z1,z48,z5,z6]),(0,[z0,z110,z138,z1,z4,z6]),(0,[z11,z0,z1,z2,z96,z6])],[(0,[z0,z1,z2,z4,z1451,z6]),(0,[z0,z1,z2,z1452,z5,z6]),(0,[z1,z2,z4,z5,z6,z876]),(0,[z14,z0,z1,z4,z5,z1031]),(0,[z11,z14,z0,z4,z7,z6]),(0,[z11,z0,z551,z2,z4,z6]),(0,[z0,z23,z1,z4,z431,z6]),(0,[z0,z1,z1453,z2,z4,z6])],[(0,[z17,z0,z1,z2,z5,z6]),(0,[z403,z0,z1,z542,z2,z4])],[(0,[z0,z1,z4,z93,z68,z6]),(0,[z0,z1,z2,z1454,z5,z6]),(0,[z0,z1455,z1,z4,z5,z6]),(0,[z0,z1,z1456,z2,z4,z6]),(0,[z17,z812,z1,z2,z5,z6]),(0,[z0,z107,z1,z2,z298,z6]),(0,[z0,z1,z4,z1457,z5,z6]),(0,[z0,z1,z2,z4,z6,z184])],[(0,[z292,z14,z0,z1,z4,z5]),(0,[z0,z1,z1458,z2,z5,z6]),(0,[z0,z1,z2,z4,z1459,z6]),(0,[z604,z1,z2,z4,z12,z6]),(0,[z1460,z0,z1,z2,z5,z6]),(0,[z0,z1,z375,z4,z62,z6]),(0,[z159,z0,z1,z2,z582,z205])],[(0,[z1,z1367,z2,z4,z5,z6])],[(0,[z508,z108,z2,z4,z5,z6]),(0,[z0,z1,z49,z600,z5,z6]),(0,[z0,z19,z1,z52,z85,z6]),(0,[z0,z1,z97,z5,z6,z248]),(0,[z0,z1,z371,z91,z5,z6])],[(0,[z14,z0,z1,z5,z6,z354]),(0,[z11,z0,z30,z4,z7,z6]),(0,[z0,z19,z2,z5,z503,z6])],[(0,[z0,z1,z2,z4,z1461,z6]),(0,[z0,z1,z2,z4,z5,z1462]),(0,[z0,z30,z1,z4,z6,z822]),(0,[z508,z23,z1,z2,z4,z6])],[(0,[z0,z1,z1463,z2,z4,z6]),(0,[z0,z1,z2,z4,z187,z6]),(0,[z0,z1,z2,z4,z1254,z6])],[(0,[z292,z0,z30,z1,z4,z5]),(0,[z0,z1,z2,z4,z1464,z6]),(0,[z0,z1,z2,z117,z318,z6]),(0,[z0,z1,z1465,z4,z5,z6]),(0,[z61,z1,z2,z4,z1139,z6]),(0,[z226,z0,z1,z287,z5,z6]),(0,[z0,z1,z2,z5,z1466,z6])],[(0,[z14,z0,z19,z23,z1,z6]),(0,[z0,z1,z2,z97,z369,z6])],[(0,[z17,z0,z2,z299,z5,z6]),(0,[z14,z0,z1,z4,z1155,z6]),(0,[z0,z1,z2,z316,z4,z6]),(0,[z17,z0,z1,z2,z369,z6]),(0,[z1467,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z1468,z6])],[(0,[z0,z1469,z1,z2,z5,z6]),(0,[z0,z1470,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z1471,z6]),(0,[z0,z53,z1,z486,z5,z6]),(0,[z0,z1,z2,z1407,z5,z6]),(0,[z30,z1,z4,z5,z6,z436]),(0,[z538,z0,z1,z4,z5,z39])]],
   [[(0,[z0,z1,z1472,z4,z5,z6]),(0,[z0,z1,z216,z625,z2,z6]),(0,[z0,z1,z2,z1473,z5,z6]),(0,[z0,z1,z2,z4,z1474,z6]),(0,[z508,z1,z2,z5,z6,z354])],[(0,[z403,z0,z1,z2,z4,z6]),(0,[z0,z1,z196,z4,z5,z6]),(0,[z0,z1,z1475,z4,z5,z6]),(0,[z25,z1,z196,z4,z5,z47]),(0,[z14,z0,z1,z4,z418,z6]),(0,[z11,z0,z138,z1,z4,z6]),(0,[z11,z0,z1,z2,z91,z6]),(0,[z0,z70,z1,z2,z33,z6])],[(0,[z1476,z0,z1,z4,z5,z6])],[(0,[z0,z1,z20,z4,z228,z6])],[(0,[z0,z23,z1,z252,z4,z6]),(0,[z11,z0,z1,z383,z4,z6]),(0,[z0,z1,z2,z1477,z5,z6]),(0,[z25,z1,z296,z4,z5,z47]),(0,[z0,z1,z2,z4,z6,z1478])],[(0,[z26,z1,z140,z4,z42,z6]),(0,[z14,z0,z310,z4,z5,z6]),(0,[z36,z1,z2,z994,z5,z6]),(0,[z0,z1,z2,z221,z421,z6]),(0,[z17,z113,z0,z1,z5,z39]),(0,[z0,z110,z1,z4,z388,z6]),(0,[z249,z214,z1,z2,z4,z6])],[(0,[z1479,z0,z1,z2,z4,z6]),(0,[z14,z0,z1,z1073,z5,z6]),(0,[z130,z19,z1,z2,z5,z6]),(0,[z0,z1,z1480,z4,z5,z6]),(0,[z0,z1,z492,z4,z195,z6])],[(0,[z0,z1,z2,z4,z1481,z6]),(0,[z0,z1,z2,z5,z6,z1482]),(0,[z0,z30,z4,z5,z6,z378]),(0,[z0,z1,z1483,z4,z5,z6])],[(0,[z0,z1,z2,z415,z5,z6]),(0,[z149,z1,z4,z29,z228,z6]),(0,[z0,z1,z2,z1484,z5,z6])],[(1,[z729,z2,z4,z5,z6]),(0,[z0,z1,z52,z4,z42,z6]),(0,[z17,z149,z1,z2,z29,z6]),(0,[z416,z1,z2,z4,z29,z6]),(0,[z17,z0,z1,z419,z5,z6])],[(0,[z0,z23,z1,z2,z157,z6]),(0,[z14,z0,z1,z4,z129,z6]),(0,[z0,z444,z30,z1,z4,z6]),(0,[z0,z1,z4,z6,z248,z184])],[(0,[z0,z1,z336,z4,z5,z6]),(0,[z14,z0,z305,z235,z5,z6]),(0,[z0,z1,z4,z419,z5,z6]),(0,[z0,z1,z2,z1485,z5,z6]),(0,[z0,z23,z1,z2,z803,z6]),(0,[z0,z23,z1,z2,z6,z238]),(0,[z0,z1,z48,z83,z5,z6])],[(0,[z0,z1486,z1,z2,z4,z6]),(0,[z0,z1,z2,z1487,z4,z6]),(0,[z11,z0,z1,z2,z97,z6])],[(0,[z0,z30,z1,z4,z411,z6]),(0,[z0,z1488,z1,z2,z4,z6]),(0,[z0,z23,z2,z390,z197,z6]),(0,[z130,z1,z4,z93,z5,z6])],[(0,[z0,z1,z2,z5,z1489,z6])],[(0,[z0,z1,z4,z5,z6,z1490]),(0,[z14,z0,z235,z4,z5,z6]),(0,[z544,z312,z1,z4,z5,z6]),(0,[z0,z19,z1,z2,z582,z6]),(0,[z11,z229,z0,z2,z4,z6]),(0,[z0,z1,z2,z97,z6,z184])]],
   [[(0,[z164,z542,z108,z2,z4,z5]),(0,[z0,z1,z2,z4,z318,z6]),(0,[z1491,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z876]),(0,[z1,z2,z4,z5,z6,z1331]),(0,[z0,z1,z2,z4,z6,z1492]),(0,[z0,z1,z5,z6,z248,z57]),(0,[z1493,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z1494,z5,z6])],[(0,[z164,z23,z108,z2,z4,z6]),(0,[z0,z1,z4,z1495,z5,z6]),(0,[z0,z30,z1,z221,z5,z6]),(0,[z0,z1,z4,z5,z192,z776])],[(0,[z292,z0,z1,z216,z2,z5]),(0,[z0,z19,z1,z383,z5,z6]),(0,[z0,z23,z1,z4,z351,z6]),(0,[z0,z1,z2,z4,z6,z1496]),(0,[z0,z1,z2,z369,z6,z57]),(0,[z159,z0,z1,z2,z5,z869])],[(0,[z0,z1,z4,z5,z6,z1497]),(1,[z0,z1166,z4,z5,z6]),(0,[z0,z1,z2,z4,z1335,z6]),(0,[z101,z0,z1,z2,z298,z6]),(0,[z11,z0,z1,z2,z1466,z6]),(0,[z0,z2,z4,z5,z6,z1498])],[(0,[z0,z1,z1499,z220,z5,z6]),(0,[z1428,z0,z1,z4,z5,z6]),(0,[z1429,z0,z1,z2,z4,z6]),(0,[z17,z0,z1,z751,z5,z6]),(0,[z0,z1,z48,z781,z5,z6]),(0,[z0,z1,z2,z1500,z5,z6])],[(0,[z17,z203,z1,z2,z5,z99]),(0,[z11,z17,z14,z0,z5,z6]),(0,[z0,z30,z1,z4,z884,z6]),(0,[z1501,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z1502,z4,z6]),(0,[z17,z0,z1,z2,z187,z6]),(0,[z427,z0,z19,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z776]),(0,[z0,z1,z1503,z4,z5,z6])],[(0,[z0,z23,z1,z2,z415,z6]),(0,[z106,z0,z1,z2,z4,z620])],[(0,[z0,z1,z216,z542,z2,z5]),(0,[z1504,z0,z1,z2,z5,z6]),(0,[z14,z0,z1,z4,z143,z21]),(0,[z0,z30,z1,z4,z147,z6]),(0,[z17,z940,z1,z2,z5,z6]),(0,[z508,z17,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z6,z1505]),(0,[z0,z23,z1,z371,z4,z6]),(0,[z508,z112,z1,z2,z4,z6])],[(0,[z0,z1,z1506,z4,z5,z6]),(0,[z0,z19,z406,z2,z5,z6]),(0,[z0,z19,z160,z2,z5,z6]),(0,[z1,z4,z5,z6,z171,z236])],[(0,[z0,z30,z1,z234,z5,z6]),(0,[z0,z1,z4,z5,z1206,z6]),(0,[z0,z1,z1507,z4,z5,z6]),(0,[z14,z112,z0,z1,z4,z6]),(0,[z1339,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z1508,z5,z6]),(0,[z352,z1,z199,z2,z5,z6]),(0,[z0,z19,z1,z194,z5,z6]),(0,[z0,z1,z2,z4,z6,z1509]),(0,[z11,z0,z2,z4,z922,z6]),(0,[z0,z1,z1510,z2,z5,z6])],[(0,[z0,z30,z1,z5,z6,z238]),(0,[z17,z0,z110,z1,z2,z6]),(0,[z0,z41,z1,z93,z5,z6]),(0,[z0,z1511,z1,z4,z5,z6]),(0,[z0,z1,z1040,z4,z5,z6])],[(0,[z0,z71,z356,z1,z5,z6])],[(0,[z1512,z0,z1,z2,z4,z6]),(0,[z1491,z0,z334,z2,z5,z6]),(0,[z0,z1,z2,z4,z1513,z6])],[(0,[z624,z1,z2,z117,z5,z6]),(0,[z149,z1,z168,z2,z4,z6]),(0,[z0,z334,z2,z4,z421,z6]),(0,[z17,z0,z1,z31,z5,z6]),(0,[z0,z1,z2,z5,z96,z6]),(0,[z0,z406,z1,z49,z5,z6])],[(0,[z292,z0,z23,z1,z2,z4]),(0,[z60,z23,z1,z104,z4,z6]),(0,[z14,z0,z444,z1,z4,z6]),(0,[z0,z1514,z1,z2,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z1515,z6]),(0,[z0,z30,z1,z4,z898,z6])],[(0,[z0,z1516,z1,z4,z5,z6]),(0,[z0,z1,z252,z4,z379,z6]),(0,[z0,z1517,z2,z4,z5,z6]),(0,[z0,z30,z1,z83,z5,z6]),(0,[z0,z1,z2,z1518,z5,z6]),(0,[z0,z23,z1,z492,z4,z6])],[(0,[z0,z1,z2,z1519,z5,z6]),(0,[z0,z30,z643,z4,z5,z6]),(0,[z11,z0,z1,z296,z4,z6]),(0,[z0,z1,z1520,z2,z5,z6]),(1,[z11,z17,z14,z0,z6]),(0,[z1315,z1,z2,z4,z5,z6]),(0,[z17,z0,z2,z919,z5,z6]),(0,[z191,z0,z1,z2,z20,z6])],[(0,[z0,z1521,z2,z4,z5,z6]),(0,[z0,z23,z597,z2,z4,z6])],[(0,[z125,z92,z2,z4,z5,z6]),(0,[z60,z0,z1,z8,z5,z6]),(0,[z14,z0,z1,z968,z5,z6]),(0,[z1522,z0,z1,z2,z5,z6])],[(0,[z60,z1,z4,z5,z601,z6]),(0,[z0,z30,z15,z4,z231,z6]),(0,[z0,z1,z287,z49,z5,z6]),(0,[z0,z1,z4,z369,z6,z248])],[(0,[z0,z30,z1,z4,z495,z6]),(0,[z0,z30,z1,z260,z5,z6]),(0,[z0,z1,z2,z4,z5,z709]),(0,[z11,z0,z179,z2,z4,z6]),(0,[z0,z1,z2,z1100,z5,z6])],[(0,[z14,z0,z1,z4,z37,z6]),(0,[z0,z1,z2,z5,z81,z869])],[(0,[z0,z1,z2,z1261,z5,z6]),(0,[z0,z1,z2,z4,z5,z1523]),(0,[z0,z1,z4,z1196,z5,z6]),(0,[z0,z1,z2,z1371,z5,z6])],[(0,[z0,z1524,z1,z4,z5,z6]),(0,[z14,z0,z1,z4,z195,z6]),(0,[z0,z1,z4,z5,z1525,z6])],[(0,[z0,z1,z2,z4,z5,z1526]),(0,[z0,z1,z2,z5,z1527,z6]),(0,[z0,z1,z196,z157,z5,z6]),(0,[z14,z0,z19,z43,z5,z6]),(0,[z11,z17,z0,z23,z2,z6]),(0,[z17,z0,z1,z75,z5,z6]),(0,[z11,z0,z586,z2,z4,z6]),(0,[z11,z0,z1,z2,z55,z6]),(0,[z0,z1,z75,z5,z6,z57])],[(0,[z17,z0,z1,z2,z318,z6]),(0,[z14,z0,z1,z4,z421,z6]),(0,[z0,z1,z1148,z4,z5,z6]),(0,[z11,z0,z1,z2,z83,z6]),(0,[z0,z1,z4,z1528,z5,z6]),(0,[z159,z0,z1,z492,z5,z205])],[(0,[z0,z1,z2,z4,z379,z6]),(0,[z0,z1,z2,z1529,z5,z6]),(0,[z0,z1,z2,z4,z1530,z6]),(0,[z0,z237,z1,z2,z21,z6])],[(0,[z0,z1,z2,z4,z5,z1531]),(0,[z0,z1,z2,z4,z1532,z6]),(0,[z0,z1,z296,z157,z5,z6]),(0,[z17,z0,z19,z2,z5,z6]),(0,[z11,z0,z1,z306,z4,z6]),(0,[z13,z151,z0,z4,z5,z24])],[(0,[z0,z237,z1,z2,z29,z6])],[(0,[z164,z17,z108,z2,z5,z6]),(0,[z292,z0,z334,z2,z4,z5]),(0,[z0,z1,z2,z1533,z5,z6]),(0,[z11,z0,z4,z344,z7,z6]),(0,[z0,z1,z4,z200,z6,z39]),(0,[z0,z1,z52,z83,z85,z6])]],
   [[(0,[z0,z1,z1534,z4,z5,z6]),(0,[z311,z1,z4,z5,z99,z6]),(0,[z0,z19,z1,z5,z46,z6]),(0,[z1535,z0,z1,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1536])],[(0,[z0,z19,z1,z2,z68,z6]),(0,[z0,z30,z543,z4,z5,z6]),(0,[z149,z1,z2,z4,z1139,z6]),(0,[z14,z0,z1,z320,z5,z6]),(0,[z0,z30,z1,z5,z6,z933]),(0,[z13,z508,z2,z4,z5,z24])],[(0,[z0,z1,z383,z4,z5,z6]),(0,[z0,z1,z234,z5,z62,z6]),(0,[z1537,z0,z1,z2,z4,z6]),(0,[z631,z0,z1,z2,z5,z205]),(0,[z0,z1,z1538,z2,z4,z6]),(0,[z11,z17,z0,z1,z2,z6]),(0,[z0,z1539,z1,z2,z5,z6]),(0,[z508,z72,z1,z2,z5,z6])],[(0,[z0,z1540,z1,z2,z5,z6]),(0,[z0,z1,z385,z4,z5,z6]),(0,[z14,z0,z597,z4,z5,z6]),(0,[z0,z1,z1499,z4,z5,z6]),(0,[z0,z19,z1,z196,z5,z6]),(0,[z0,z1,z2,z4,z1389,z6]),(0,[z0,z1,z2,z55,z5,z6])],[(0,[z0,z1,z2,z4,z1541,z6]),(0,[z0,z1,z2,z20,z704,z6]),(0,[z1542,z0,z1,z4,z5,z6]),(0,[z14,z72,z0,z1,z5,z6]),(0,[z0,z1,z2,z4,z1543,z6])],[(0,[z0,z366,z1,z625,z4,z6]),(0,[z0,z1,z1414,z4,z5,z6]),(0,[z14,z0,z1,z1249,z5,z6]),(0,[z0,z1,z4,z388,z5,z6]),(0,[z0,z1,z2,z4,z1544,z6]),(0,[z0,z1,z306,z4,z5,z6]),(0,[z0,z1545,z1,z2,z4,z6]),(0,[z0,z1546,z1,z2,z5,z6])],[(0,[z1,z2,z4,z5,z876,z47]),(0,[z0,z30,z1,z123,z5,z81]),(0,[z0,z1,z22,z4,z200,z6])],[(0,[z164,z561,z108,z4,z5,z6]),(0,[z0,z30,z1166,z4,z5,z6]),(0,[z977,z1,z2,z4,z5,z6]),(0,[z0,z23,z1,z2,z1029,z6]),(0,[z0,z23,z1,z88,z4,z6])],[(0,[z0,z1547,z1,z2,z5,z6]),(0,[z0,z1,z2,z531,z33,z6]),(0,[z11,z0,z1,z2,z320,z6])],[(0,[z14,z0,z1,z8,z5,z6]),(0,[z14,z0,z395,z4,z5,z6]),(0,[z0,z1,z2,z1548,z5,z6])],[(0,[z812,z30,z1,z4,z5,z6]),(0,[z1549,z0,z1,z2,z5,z6])],[(0,[z164,z366,z108,z4,z5,z6]),(0,[z0,z19,z1,z306,z5,z6]),(0,[z512,z0,z1,z2,z4,z34])],[(0,[z0,z1,z48,z4,z68,z6]),(0,[z0,z1550,z1,z2,z4,z6]),(0,[z0,z30,z15,z4,z5,z6])],[(0,[z60,z17,z1,z104,z5,z6]),(0,[z0,z1,z2,z4,z824,z6]),(0,[z14,z0,z23,z1,z4,z6]),(0,[z1551,z0,z1,z4,z5,z6])],[(0,[z0,z1,z2,z4,z411,z6]),(0,[z0,z736,z1,z4,z5,z6]),(0,[z0,z217,z196,z4,z5,z6]),(0,[z0,z1,z1552,z4,z5,z6]),(0,[z0,z1,z2,z4,z774,z6]),(0,[z0,z1,z4,z388,z126,z6]),(0,[z11,z0,z19,z2,z7,z6]),(0,[z0,z23,z1,z4,z419,z6]),(0,[z0,z107,z1,z2,z178,z6])],[(0,[z14,z0,z1,z4,z42,z6]),(0,[z0,z166,z1,z93,z5,z6]),(0,[z0,z1,z4,z1553,z5,z6]),(0,[z113,z0,z1,z4,z147,z39])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 483) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 483).take 483) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 966).take 481) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1447).take 180) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1627)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [483, 483, 481, 180] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_nil pbend))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 103).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 103).take 107).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 210).take 113).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 323).take 124).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 447).take 65).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [103, 107, 113, 124, 65] = true :=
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

end PEqualNP.Outside.L_meta_83687

theorem PEqualNP.Outside.L_meta_83687 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132520 * 2 ^ 32 + 3939027136) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132520 * 2 ^ 32 + 3939027136) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_83687.solve