import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83513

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
  Nat.testBit (3937069192 * 2 ^ 32 + 3937060992) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x600024875612561b#64 ++ 0xfef1ff8ffe3ffe3f#64 : BitVec 128),
   (0xa8269230aac930ed#64 ++ 0xf5fe9270ffc933ff#64 : BitVec 128),
   (0xc45b1c5b3171c346#64 ++ 0xf97f1c7f31f1c3c7#64 : BitVec 128),
   (0x029de06dc1be03b0#64 ++ 0x01ffe07fc1fe03f8#64 : BitVec 128),
   (0x000fdb0001eda800#64 ++ 0x1e5fff8001fffc00#64 : BitVec 128),
   (0x01effffefc000000#64 ++ 0x006ffffffe000000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [7, 14]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x0009490001248800 0x0a016d800036cc00

def z1 : W := mkw 0x000fdb0001eda800 0x1e5fff8001fffc00

def z2 : W := mkw 0x01effffefc000000 0x006ffffffe000000

def z3 : W := mkw 0x029de06dc1be03b0 0x01ffe07fc1fe03f8

def z4 : W := mkw 0x600024875612561b 0xfef1ff8ffe3ffe3f

def z5 : W := mkw 0xa8269230aac930ed 0xf5fe9270ffc933ff

def z6 : W := mkw 0xc452145b30514346 0xf17e107f31c103c7

def z7 : W := mkw 0xc45b1c5b3171c346 0xf97f1c7f31f1c3c7

def z8 : W := mkw 0xc45b3cdf7571c346 0xf97ffffffff1c3c7

def z9 : W := mkw 0xe45024df7612575f 0xfff1fffffe3fffff

def z10 : W := mkw 0x000fdb0001248800 0x0a4fff800036cc00

def z11 : W := mkw 0x4000040310104202 0xf8711c0f3031c207

def z12 : W := mkw 0xe45b3cdf7773d75f 0xffffffffffffffff

def z13 : W := mkw 0x0299404801240100 0x0000000000000000

def z14 : W := mkw 0x0000000000000000 0x1e51ff80003ffc00

def z15 : W := mkw 0x029de06dc1be03b0 0x1fffffffc1fffff8

def z16 : W := mkw 0x000b180001618000 0x185f1c0001f1c000

def z17 : W := mkw 0x600024875612561b 0xe0a0000ffe00023f

def z18 : W := mkw 0x0004802080000000 0x006e8070c0000000

def z19 : W := mkw 0x008de06cc0000000 0x006fe07fc0000000

def z20 : W := mkw 0xc5fffffffd71c346 0xf97ffffffff1c3c7

def z21 : W := mkw 0x0299604d41360310 0x0001600f00360000

def z22 : W := mkw 0x4000248754124612 0x0a016d8f0036cc00

def z23 : W := mkw 0x01effffefdeda800 0x1e7ffffffffffc00

def z24 : W := mkw 0x0024822088000000 0x00008200ce000000

def z25 : W := mkw 0x000b5b000165a800 0x1e017f800037fc00

def z26 : W := mkw 0x01e23ffefc000000 0x00201ffffe000000

def z27 : W := mkw 0x000fdb0001eda800 0x000e000001c00000

def z28 : W := mkw 0x600000010212561b 0xfe900000003ffe3f

def z29 : W := mkw 0x01c9494800000000 0x0000000000000000

def z30 : W := mkw 0x00048020808800a0 0x01fe8070c1c803f8

def z31 : W := mkw 0xaabff27debff33fd 0xf5fff27fffff33ff

def z32 : W := mkw 0x0000248654000000 0x1e71ff8ffe3ffc00

def z33 : W := mkw 0x0000000001ac0000 0x0010000001fe0000

def z34 : W := mkw 0xc45fdf5b31fdeb46 0xff7fffff31ffffc7

def z35 : W := mkw 0xc5f024fffc104346 0xe120007ffe0003c7

def z36 : W := mkw 0x01c96dce54000000 0x0061ff8ffe000000

def z37 : W := mkw 0x0000248654000000 0x0061ff8ffe000000

def z38 : W := mkw 0xa82fdb30abedb8ed 0xfffffff0ffffffff

def z39 : W := mkw 0x600024865602541b 0xfe80ff80fe0ffc3f

def z40 : W := mkw 0x0000000001eda800 0x1e10000001fffc00

def z41 : W := mkw 0x01e024fefc000000 0x0020007ffe000000

def z42 : W := mkw 0x0004c300008c2800 0x0000000000000000

def z43 : W := mkw 0x01621f923c000000 0x00001f803e000000

def z44 : W := mkw 0xa82212102a41304d 0xf40012003e013007

def z45 : W := mkw 0x0000000100100200 0x0071000f00300200

def z46 : W := mkw 0x01a4e3a4cc000000 0x0000e380ce000000

def z47 : W := mkw 0x8800000000c920e4 0x0100000001c001c0

def z48 : W := mkw 0xec7f9e7bbbf9f3ef 0xfdff9e7ffff9f3ff

def z49 : W := mkw 0xa9effffeffedb8ed 0xffffffffffffffff

def z50 : W := mkw 0x0284e024c08e00b0 0x0080e000c00e0038

def z51 : W := mkw 0x0000000001eda800 0x1e51ff8001fffc00

def z52 : W := mkw 0x01efdb78a8000000 0x000e007000000000

def z53 : W := mkw 0x604b3cdf7612561b 0xfefffffffe3ffe3f

def z54 : W := mkw 0x03bde3edcdbe03b0 0x01ffe3ffcffe03f8

def z55 : W := mkw 0x2000000002001009 0xf40012003e013007

def z56 : W := mkw 0x029ffb6dc1ffabb0 0x1fffffffc1fffff8

def z57 : W := mkw 0x629de4efd7be57bb 0xffffffffffffffff

def z58 : W := mkw 0x8000001020000044 0xe1200070300003c7

def z59 : W := mkw 0xc4dffc7ff171c346 0xf97ffc7ff1f1c3c7

def z60 : W := mkw 0xc41b18010171c346 0xf95f1c0001f1c3c7

def z61 : W := mkw 0x029dc06881ac01a0 0x010e007001c001c0

def z62 : W := mkw 0x008de06cc08800a0 0x01ffe07fc1c803f8

def z63 : W := mkw 0x8002101020410044 0xf17e107031c103c7

def z64 : W := mkw 0x000dc00001ac0000 0x1e5fff8001fffc00

def z65 : W := mkw 0xc45f9c7bb1f9c3e6 0xf9ff9c7ff1f9c3ff

def z66 : W := mkw 0xc4421c123041c046 0xf8001c003001c007

def z67 : W := mkw 0x0006920000c92000 0x000e000001c00000

def z68 : W := mkw 0x0006920000c92000 0x145e920001c93000

def z69 : W := mkw 0x012003800c000000 0x000003800e000000

def z70 : W := mkw 0x006f9e7ab8000000 0x006f9e7ffe000000

def z71 : W := mkw 0x0294a06dc09a03b0 0x01fe807fc1c803f8

def z72 : W := mkw 0x429de4efd5be47b2 0x0bffedffc1fecff8

def z73 : W := mkw 0xa8269230aac930ed 0xe1ae0070ffc003ff

def z74 : W := mkw 0xec10000103f9f3ef 0xfd90000001f9f3ff

def z75 : W := mkw 0x00021b000041a800 0x1e51ff80003ffc00

def z76 : W := mkw 0x00021b0000000000 0x00001f8000000000

def z77 : W := mkw 0x4000248754124612 0xfa717d8f3037ce07

def z78 : W := mkw 0x0000248654000000 0x00016d8f00000000

def z79 : W := mkw 0x2000000002001009 0xf4f09200fe09323f

def z80 : W := mkw 0x004b1c5a30000000 0x006f1c7f30000000

def z81 : W := mkw 0x03fffffefdac01a0 0x016fffffffc001c0

def z82 : W := mkw 0x845b185821618144 0x010e007001c001c0

def z83 : W := mkw 0x00021b000041a800 0x1e001f800001fc00

def z84 : W := mkw 0x029de06dc1be03b0 0x01ae007fc1c003f8

def z85 : W := mkw 0x0000000000000000 0x18511c000031c000

def z86 : W := mkw 0x000fd20001ed2000 0x145ff20001ff3000

def z87 : W := mkw 0x0004c300008c2800 0x0600e380000e3c00

def z88 : W := mkw 0xa8221030aa4110ed 0xf1fe1070ffc103ff

def z89 : W := mkw 0x400fff8755ffee12 0x1e5fff8f01fffc00

def z90 : W := mkw 0xc57b1fdb3d71c346 0xf97f1fff3ff1c3c7

def z91 : W := mkw 0x282482208a8830a9 0x04808200ce083038

def z92 : W := mkw 0x00aff27ce8000000 0x006ff27ffe000000

def z93 : W := mkw 0x2000208446021419 0x0680e380ce0e3c38

def z94 : W := mkw 0x85fffffefd618144 0x016fffffffc001c0

def z95 : W := mkw 0x0290206dc1be03b0 0x01b0007fc1fe03f8

def z96 : W := mkw 0xc44b1c123161c046 0xf85f1c0031f1c007

def z97 : W := mkw 0xa8200030aa0010ed 0xe1a00070fe0003ff

def z98 : W := mkw 0xa9effffefe0010ed 0xe1effffffe0003ff

def z99 : W := mkw 0x0210000101be03b0 0x0190000001fe03f8

def z100 : W := mkw 0xe9effffffedb76ff 0xffffffffffffffff

def z101 : W := mkw 0x000fdb0001eda800 0x005fe00001fe0000

def z102 : W := mkw 0x000dc00000000000 0x004fe00000000000

def z103 : W := mkw 0x00269230a8000000 0x006e9270fe000000

def z104 : W := mkw 0x01c96dce54000000 0x00016d8f00000000

def z105 : W := mkw 0x600fff8757fffe1b 0xfeffff8ffffffe3f

def z106 : W := mkw 0x000b180001618000 0x000e000001c00000

def z107 : W := mkw 0x629de06dc3be57bb 0xffffe07fc1ffffff

def z108 : W := mkw 0x000fdb0000000000 0x004fff8000000000

def z109 : W := mkw 0x0000000000000000 0x0000000000000000

def z110 : W := mkw 0xa8248030aa8810ed 0xe1fe8070ffc803ff

def z111 : W := mkw 0xec7fdf7bbbfdfbef 0xffffffffffffffff

def z112 : W := mkw 0x03fffffffdbe03b0 0x01fffffffffe03f8

def z113 : W := mkw 0x0000208444020410 0x0200618000060c00

def z114 : W := mkw 0x000dc00001ac0000 0x005fe00001fe0000

def z115 : W := mkw 0x01e4e7fefc000000 0x0020e3fffe000000

def z116 : W := mkw 0x01efdf7ab8000000 0x006f1c7f30000000

def z117 : W := mkw 0x008de06cc1ac0000 0x007fe07fc1fe0000

def z118 : W := mkw 0x600004821600540b 0xfe001f803e01fc07

def z119 : W := mkw 0x8450005820000144 0x01000070000001c0

def z120 : W := mkw 0x01669fb2bc000000 0x006e9ff0fe000000

def z121 : W := mkw 0x200fdb0003edb809 0xfeffff80fffffe3f

def z122 : W := mkw 0x4450044b10104302 0x0000000f00000000

def z123 : W := mkw 0x629024efd61257bb 0xe1a0007ffe0003ff

def z124 : W := mkw 0xe82236977e53765f 0xfef1ff8ffe3ffe3f

def z125 : W := mkw 0x229de0edc7be17b9 0x07ffe3ffcffe3ff8

def z126 : W := mkw 0x2284e0a4c68e14b9 0x0680e380ce0e3c38

def z127 : W := mkw 0x282482208a8830a9 0x05fe8270cfc833f8

def z128 : W := mkw 0x0290206dc01203b0 0x01a0007fc00003f8

def z129 : W := mkw 0x89effffefcc920e4 0x016fffffffc001c0

def z130 : W := mkw 0xc5fb3cfffd71c346 0xf97f1c7ffff1c3c7

def z131 : W := mkw 0x61e024fffe12561b 0xfef1fffffe3ffe3f

def z132 : W := mkw 0x004fdf5a30000000 0x006fffff30000000

def z133 : W := mkw 0x86dfd878a1ed81e4 0x010e007001c001c0

def z134 : W := mkw 0x016004923c000000 0x000000003e000000

def z135 : W := mkw 0xc450045b30104346 0xe120007f300003c7

def z136 : W := mkw 0x88269230a8c920e4 0x016e9270ffc001c0

def z137 : W := mkw 0x882fdb30a9eda8e4 0x010e007001c001c0

def z138 : W := mkw 0x01effffefc41a800 0x1e6ffffffe01fc00

def z139 : W := mkw 0x01ede4fefc000000 0x006fe07ffe000000

def z140 : W := mkw 0x01effffffc120210 0x00fffffffe3e0238

def z141 : W := mkw 0x01a4e3a4cc8c2800 0x0600e380ce0e3c00

def z142 : W := mkw 0x021dc00101be03b0 0x01dfe00001fe03f8

def z143 : W := mkw 0x01effffefcc92000 0x147fffffffc93000

def z144 : W := mkw 0x29a4e3a4ce8830a9 0x0480e380ce083038

def z145 : W := mkw 0x0459084801208100 0x0000000000000000

def z146 : W := mkw 0x01effffefc000000 0x1e7ffffffe3ffc00

def z147 : W := mkw 0x0000048214000000 0x00001f803e000000

def z148 : W := mkw 0x000b1b000161a800 0x1e5f1f8001f1fc00

def z149 : W := mkw 0x0004a025c09a02b0 0x01ffe07fc1fe03f8

def z150 : W := mkw 0xe826b6b7fedb76ff 0xffffffffffffffff

def z151 : W := mkw 0x0000200540120210 0x00f1e00fc03e0238

def z152 : W := mkw 0xe41000010373d75f 0xff90000001ffffff

def z153 : W := mkw 0x016fdf923deda800 0x1e5fff803ffffc00

def z154 : W := mkw 0xeabff6ffffff77ff 0xffffffffffffffff

def z155 : W := mkw 0x000dcb0001aca800 0x0e01ef80003efc00

def z156 : W := mkw 0x44590c4b1130c302 0x08010c0f0030c000

def z157 : W := mkw 0x0002100000410000 0x105e100001c10000

def z158 : W := mkw 0xc459045b31304346 0xe17f007f31f003c7

def z159 : W := mkw 0xc45b18592171c346 0xf91e007001f1c3c7

def z160 : W := mkw 0x600fdb0103fffe1b 0xfedfff8001fffe3f

def z161 : W := mkw 0x01a4e7a6dc000000 0x0061ff8ffe000000

def z162 : W := mkw 0xa800000002c930ed 0xf590000001c933ff

def z163 : W := mkw 0x4000000100124612 0x0a0000000036cc00

def z164 : W := mkw 0xc45b1c5b3171c346 0xff7fffff31ffffc7

def z165 : W := mkw 0x0019004901300300 0x017f007f01f003c0

def z166 : W := mkw 0x01eb3cfefc000000 0x006f1c7ffe000000

def z167 : W := mkw 0x008dc06880000000 0x000e007000000000

def z168 : W := mkw 0xa8269230aac930ed 0xf4809200fe09303f

def z169 : W := mkw 0x029de06dc01203b0 0x01efe07fc00003f8

def z170 : W := mkw 0x01cfffce54000000 0x004fff8f00000000

def z171 : W := mkw 0x6210000103be57bb 0xff90000001ffffff

def z172 : W := mkw 0x000fdb0000000000 0x1e5fff80003ffc00

def z173 : W := mkw 0x61effffffe12561b 0xfefffffffe3ffe3f

def z174 : W := mkw 0xa9effffefec930ed 0xf5ffffffffc933ff

def z175 : W := mkw 0x629de4efd7be57bb 0xe1ffe07ffffe03ff

def z176 : W := mkw 0x029de04d41be0310 0x005fe00f01fe0000

def z177 : W := mkw 0xa82212102a41304d 0xf57e12703fc133c7

def z178 : W := mkw 0x01effffefc000000 0x002e007ffe000000

def z179 : W := mkw 0x0290206dc01203b0 0x01f1e07fc03e03f8

def z180 : W := mkw 0xa9efdb78aac930ed 0xf5fe9270ffc933ff

def z181 : W := mkw 0xa9621f923e41304d 0xf4001f803e013007

def z182 : W := mkw 0x004b3cde74000000 0x006ffffffe000000

def z183 : W := mkw 0xa826d330aacd38ed 0xf7fef3f0ffcf3fff

def z184 : W := mkw 0x600024865600540b 0xfe61ff8ffe01fc07

def z185 : W := mkw 0xa8269230aac930ed 0xf59e007001c933ff

def z186 : W := mkw 0x0080206cc0000000 0x0020007fc0000000

def z187 : W := mkw 0x88269230a8c920e4 0x010e007001c001c0

def z188 : W := mkw 0x021fdb0101ffabb0 0x1fdfff8001fffff8

def z189 : W := mkw 0x600000010212561b 0xe08000000000023f

def z190 : W := mkw 0x01e6b6fefc000000 0x006e927ffe000000

def z191 : W := mkw 0xe8269231aadb76ff 0xfffe9270ffffffff

def z192 : W := mkw 0x0009490001eda800 0x1e116d8001fffc00

def z193 : W := mkw 0x00048020808800a0 0x010e007001c001c0

def z194 : W := mkw 0x6000248757fffe1b 0xfef1ff8ffffffe3f

def z195 : W := mkw 0x01effffefdac0000 0x007ffffffffe0000

def z196 : W := mkw 0x0000000000000000 0x0051e000003e0000

def z197 : W := mkw 0x03ddedefd5be03b0 0x01ffedffc1fe03f8

def z198 : W := mkw 0xc6dffc7ff1ffc3f6 0xf9fffc7ff1ffc3ff

def z199 : W := mkw 0xc40000000041c046 0xf80000000001c007

def z200 : W := mkw 0xc45b1c5b31fdeb46 0xff7f1c7f31ffffc7

def z201 : W := mkw 0x0000000000000000 0x00f08000c0080238

def z202 : W := mkw 0x0000030000002800 0x0600038000003c00

def z203 : W := mkw 0x6006b68756db761b 0xfeffff8ffffffe3f

def z204 : W := mkw 0x0000040210000000 0x00611c0f30000000

def z205 : W := mkw 0x029de06dc1be03b0 0x010f607f01f601c0

def z206 : W := mkw 0x44590c4b1130c302 0xf8711c0f3031c207

def z207 : W := mkw 0x0022121028000000 0x000012003e000000

def z208 : W := mkw 0x2000000002001009 0xf49000000009323f

def z209 : W := mkw 0xec76967bbad973ef 0xf5fe927fffc933ff

def z210 : W := mkw 0xc45fdf5b31fdeb46 0xf97f1c7f31f1c3c7

def z211 : W := mkw 0x800b181021618044 0xf97f1c7031f1c3c7

def z212 : W := mkw 0x61e024fffe12561b 0xe0a0007ffe00023f

def z213 : W := mkw 0x28000000028830a9 0x0480000000083038

def z214 : W := mkw 0x03fffffffd360310 0x006ffffffe360000

def z215 : W := mkw 0x0000200540120210 0x00a0000fc0000238

def z216 : W := mkw 0x804b1c5a30410044 0xf17f1c7f31c103c7

def z217 : W := mkw 0x008de4eed4000000 0x006ffffffe000000

def z218 : W := mkw 0x01effffefc8800a0 0x01ffffffffc803f8

def z219 : W := mkw 0xc5fffffffdfdeb46 0xff7fffffffffffc7

def z220 : W := mkw 0x6000000103fffe1b 0xfe90000001fffe3f

def z221 : W := mkw 0x0000248654000000 0x0020000ffe000000

def z222 : W := mkw 0x0000000000000000 0x1e100000003ffc00

def z223 : W := mkw 0xc41000010171c346 0xf910000001f1c3c7

def z224 : W := mkw 0xe82024b7fe1256ff 0xe1a0007ffe0003ff

def z225 : W := mkw 0xa80fdb0003edb8ed 0xffdfff8001ffffff

def z226 : W := mkw 0x600004821600540b 0xfef09f80fe09fe3f

def z227 : W := mkw 0x0000200440000000 0x0061e00fc0000000

def z228 : W := mkw 0xe45b1c5b3373d75f 0xffff1c7f31ffffff

def z229 : W := mkw 0x845b185821618144 0x195f1c7001f1c1c0

def z230 : W := mkw 0x000fdb00008c2800 0x064fff80000e3c00

def z231 : W := mkw 0x01cdedeed4000000 0x006fedffc0000000

def z232 : W := mkw 0x00269230a8c92000 0x147e9270ffc93000

def z233 : W := mkw 0x01effffefd618000 0x187ffffffff1c000

def z234 : W := mkw 0xc5db7ddf7571c346 0xf97f7dff31f1c3c7

def z235 : W := mkw 0x46d96c4f5136c312 0x08016c0f0036c000

def z236 : W := mkw 0x0009080001208000 0x08010c000030c000

def z237 : W := mkw 0x61621f923e00540b 0xfe001f803e01fc07

def z238 : W := mkw 0x21effffefe001009 0xf4fffffffe09323f

def z239 : W := mkw 0x29effffefe8830a9 0x04effffffe083038

def z240 : W := mkw 0x61effffffe12561b 0xe0effffffe00023f

def z241 : W := mkw 0x0284e025c09e02b0 0x00f1e00fc03e0238

def z242 : W := mkw 0xa82482208ac930ed 0xf5908200cfc933ff

def z243 : W := mkw 0x2000248656021419 0x06e1ff8ffe0e3c38

def z244 : W := mkw 0x8442181020418044 0x0000000000000000

def z245 : W := mkw 0xaa10000103ff33fd 0xf590000001ff33ff

def z246 : W := mkw 0x0019004901300300 0x0001000f00300000

def z247 : W := mkw 0x600004821600540b 0xfe51ff803e3ffc07

def z248 : W := mkw 0x4000040310104202 0x08010c0f0030c000

def z249 : W := mkw 0xc6db3c7ff173c3f6 0xf9ff1c7ff1f1c3ff

def z250 : W := mkw 0xa82fdb102bedb84d 0xfe5fff803ffffc07

def z251 : W := mkw 0x00021b000041a800 0x0000000000000000

def z252 : W := mkw 0x029de36dc1be2bb0 0x07ffe3ffc1fe3ff8

def z253 : W := mkw 0x4000040310104202 0xfe71ff8f303ffe07

def z254 : W := mkw 0x0210200541be03b0 0x01f1e00fc1fe03f8

def z255 : W := mkw 0xc45b1c5a3161c146 0xf90e1c7031c1c1c7

def z256 : W := mkw 0x845b185821618144 0xf17e107031c103c7

def z257 : W := mkw 0x01a4c32088000000 0x0000000000000000

def z258 : W := mkw 0xe45024df7612575f 0xe1a0007ffe0003ff

def z259 : W := mkw 0x029dc06981be03b0 0x019e007001fe03f8

def z260 : W := mkw 0xc5effffefc41c046 0xf86ffffffe01c007

def z261 : W := mkw 0x60096d875736de1b 0xfef1ff8ffe3ffe3f

def z262 : W := mkw 0xcc7f9e7bb9f9e3e6 0xf97f1c7f31f1c3c7

def z263 : W := mkw 0x029dc06981bc03a0 0x017f007f01f003c0

def z264 : W := mkw 0x0210000101360310 0x0000000000360000

def z265 : W := mkw 0x01623f967c000000 0x0061ff8ffe000000

def z266 : W := mkw 0xc44fdf1231ede846 0xfe5fff8031fffc07

def z267 : W := mkw 0x600024875612561b 0x0e81ef8fce3efc38

def z268 : W := mkw 0x004b185820000000 0x000e007000000000

def z269 : W := mkw 0x600fff875612561b 0xfeffff8ffe3ffe3f

def z270 : W := mkw 0x029fdb6881eda9a0 0x1f5ffff001fffdc0

def z271 : W := mkw 0x600024875612561b 0xe6a0e38ffe0e3e3f

def z272 : W := mkw 0x63ffffffffbe57bb 0xffffffffffffffff

def z273 : W := mkw 0x600024875612561b 0xe0f1e00ffe3e023f

def z274 : W := mkw 0xc45b1c5b3171c346 0xe12e007f31c003c7

def z275 : W := mkw 0x02000000008e00b0 0x00800000000e0038

def z276 : W := mkw 0xc45b3c5f7173c356 0xf9fffc7ff1ffc3ff

def z277 : W := mkw 0x002fdb30a9eda800 0x1e7ffff0fffffc00

def z278 : W := mkw 0x0000000001248800 0x0a0000000036cc00

def z279 : W := mkw 0x8002101020410044 0x010e007001c001c0

def z280 : W := mkw 0x86dff87de1ff83f4 0x01ffe07fc1fe03f8

def z281 : W := mkw 0xe4423c977653d65f 0xfef1ff8ffe3ffe3f

def z282 : W := mkw 0x0006922080c920a0 0x15fe9270c1c933f8

def z283 : W := mkw 0xa8269230aac930ed 0xfffffff0ffffffff

def z284 : W := mkw 0x882fdb30a9eda8e4 0x1f5ffff001fffdc0

def z285 : W := mkw 0x41effffffc124612 0x0a6ffffffe36cc00

def z286 : W := mkw 0x008ffb6cc0000000 0x006fffffc0000000

def z287 : W := mkw 0x000fdb0001618000 0x185fff8001f1c000

def z288 : W := mkw 0xa82000102a00104d 0xe00000003e000007

def z289 : W := mkw 0x600024875612561b 0xf4f0920ffe09323f

def z290 : W := mkw 0x61effffffffffe1b 0xfefffffffffffe3f

def z291 : W := mkw 0x0009004800000000 0x006f007f00000000

def z292 : W := mkw 0xe800000102db76ff 0xff90000001ffffff

def z293 : W := mkw 0x429de46fd1be43b2 0xf9fffc7ff1ffc3ff

def z294 : W := mkw 0xa8200030aac930ed 0xf5b00070ffc933ff

def z295 : W := mkw 0xc4521c133171c346 0xf9101c0031f1c3c7

def z296 : W := mkw 0x029de4efd5be03b0 0x01fffffffffe03f8

def z297 : W := mkw 0xeefffe7ffbfff3ff 0xfdfffe7ffffff3ff

def z298 : W := mkw 0x60021f821641fc0b 0xfe001f803e01fc07

def z299 : W := mkw 0x4000000100104202 0xf81000000031c207

def z300 : W := mkw 0xe6dffcfff7ffd7ff 0xffffffffffffffff

def z301 : W := mkw 0xa9e024fefe0010ed 0xe1a0007ffe0003ff

def z302 : W := mkw 0x01affba4cdeda800 0x1e5fff80cffffc00

def z303 : W := mkw 0x001d806981b803a0 0x01ff807fc1f803f8

def z304 : W := mkw 0xc6dfff7ff1ffebf6 0xfffffffff1ffffff

def z305 : W := mkw 0x029ffb6dc1ffabb0 0x01ffe07fc1fe03f8

def z306 : W := mkw 0x03fffb7de9be03b0 0x01ffe07fc1fe03f8

def z307 : W := mkw 0x01ade3eccc000000 0x006fe3ffce000000

def z308 : W := mkw 0x445fdf4b11fdeb02 0x1e5fff8f01fffc00

def z309 : W := mkw 0xa8269230aac930ed 0xf50e12703fc131c7

def z310 : W := mkw 0x001fdb4901fdab00 0x1f7fffff01ffffc0

def z311 : W := mkw 0x8006921020c92044 0xf57e927031c933c7

def z312 : W := mkw 0x01400d8214000000 0x00000d8000000000

def z313 : W := mkw 0x000fff8654000000 0x006fff8ffe000000

def z314 : W := mkw 0x0009490001248800 0x1e51ff80003ffc00

def z315 : W := mkw 0xa00210102241104d 0xf5fe9270ffc933ff

def z316 : W := mkw 0x01e024fefc000000 0x0061fffffe000000

def z317 : W := mkw 0xc69de06dc1ffc3f6 0xf9ffe07fc1ffc3ff

def z318 : W := mkw 0x0009400001240000 0x0001600000360000

def z319 : W := mkw 0x61a4e7a7de12561b 0xfef1ff8ffe3ffe3f

def z320 : W := mkw 0xa806920002c930ed 0xf5de920001c933ff

def z321 : W := mkw 0xaaa6f234eacf30fd 0xf5fef270ffcf33ff

def z322 : W := mkw 0x029dc06881ac01a0 0x01fe8070c1c803f8

def z323 : W := mkw 0x2aa4e224ca8e30b9 0x0480e200ce0e3038

def z324 : W := mkw 0x229de06dc3be13b9 0xf5fff27fffff33ff

def z325 : W := mkw 0x0006db0000cda800 0x1e00ff80000ffc00

def z326 : W := mkw 0x00cffc7ef0000000 0x006ffc7ff0000000

def z327 : W := mkw 0x01efdb78a9eda800 0x1e5ffff001fffc00

def z328 : W := mkw 0x282482208a8830a9 0xf4f09200fe09323f

def z329 : W := mkw 0x6824a6a7de9a76bb 0xfef1ff8ffe3ffe3f

def z330 : W := mkw 0x600004821600540b 0xe00000003e000007

def z331 : W := mkw 0xa826b6b6fec930ed 0xf5ffffffffc933ff

def z332 : W := mkw 0x0006920000c92000 0x1e5fff8001fffc00

def z333 : W := mkw 0x0004c30000000000 0x0000e38000000000

def z334 : W := mkw 0x0006920000000000 0x004e920000000000

def z335 : W := mkw 0xc002141330514246 0xf97f1c7f31f1c3c7

def z336 : W := mkw 0x0219004901be03b0 0x01ff007f01fe03f8

def z337 : W := mkw 0x0002120000412000 0x1400120000013000

def z338 : W := mkw 0x4019044b11304302 0xf97f1c7f31f1c3c7

def z339 : W := mkw 0x0004c300008c2800 0x1e51ff80003ffc00

def z340 : W := mkw 0x0280600440060010 0x0000600000060000

def z341 : W := mkw 0xa8000000020010ed 0xe1800000000003ff

def z342 : W := mkw 0x85ffdb78a9618144 0x010e007001c001c0

def z343 : W := mkw 0x801b105921710344 0xf17f107f31f103c7

def z344 : W := mkw 0x4000040310104202 0xe020000f30000207

def z345 : W := mkw 0x845b1c5a31618144 0x016f1c7f31c001c0

def z346 : W := mkw 0x01eb7fde7c000000 0x00017f8f3e000000

def z347 : W := mkw 0x0026b6b6fc000000 0x006ffffffe000000

def z348 : W := mkw 0x000fff8655eda800 0x1e7fff8ffffffc00

def z349 : W := mkw 0xa800000002c930ed 0xf5f09200ffc933ff

def z350 : W := mkw 0xac7f9a78abe9b1ed 0xf5fe9270ffc933ff

def z351 : W := mkw 0x2824a2a4ce8a34b9 0x0680e380ce0e3c38

def z352 : W := mkw 0x03fffffffdffabb0 0x1ffffffffffffff8

def z353 : W := mkw 0x600024875612561b 0xe0e1ff8ffe00023f

def z354 : W := mkw 0x8c7f9a78a9e9a1e4 0x010e007001c001c0

def z355 : W := mkw 0x01efdffabc000000 0x000e1ff03e000000

def z356 : W := mkw 0x01fffffffd300300 0x017ffffffff003c0

def z357 : W := mkw 0x029de06cc1ae01b0 0x018ee070c1ce01f8

def z358 : W := mkw 0x00200030a8000000 0x00200070fe000000

def z359 : W := mkw 0x0000248754120210 0x00f1ff8ffe3e0238

def z360 : W := mkw 0x01621b1028000000 0x0000000000000000

def z361 : W := mkw 0x029de06cc1ac01a0 0x016fe07fc1c001c0

def z362 : W := mkw 0xe8269633bad972ef 0xfdff9e7ffff9f3ff

def z363 : W := mkw 0x029de06dc1ffabb0 0x1fffe07fc1fffff8

def z364 : W := mkw 0x000dc02081ac00a0 0x01ffe070c1fe03f8

def z365 : W := mkw 0x000fdb2081eda8a0 0x1ffffff0c1fffff8

def z366 : W := mkw 0x029fdb6881eda9a0 0x010e007001c001c0

def z367 : W := mkw 0xaabde07debbe13fd 0xe1ffe07ffffe03ff

def z368 : W := mkw 0x429964cf55364712 0x0a016d8f0036cc00

def z369 : W := mkw 0x0000208444000000 0x0000e380ce000000

def z370 : W := mkw 0x01effb7ce8000000 0x006fe07fc0000000

def z371 : W := mkw 0x01edefeedc000000 0x0001ef8fce000000

def z372 : W := mkw 0x0019204d41320310 0x01ffe07fc1fe03f8

def z373 : W := mkw 0x61623f977e12561b 0xfef1ff8ffe3ffe3f

def z374 : W := mkw 0x000fdb0001eda800 0x1e0e1f8001c1fc00

def z375 : W := mkw 0xc45fdf5b3171c346 0xf97fffff31f1c3c7

def z376 : W := mkw 0x0299206dc13203b0 0x01ff007fc1f003f8

def z377 : W := mkw 0x000dc90001ac8800 0x0a5fed8001fecc00

def z378 : W := mkw 0x028ffb24c1efa8b0 0x1edfff80c1fffc38

def z379 : W := mkw 0xaab6b27deadb33fd 0xf5fe927fffc933ff

def z380 : W := mkw 0x029ffb4d41ffab10 0x1e5fff8f01fffc00

def z381 : W := mkw 0x600000010212561b 0xfed1ff80003ffe3f

def z382 : W := mkw 0x000b180001eda800 0x1e5f1c0001fffc00

def z383 : W := mkw 0x80069030a0c900e4 0xf1fe9070f1c903ff

def z384 : W := mkw 0x02100001001203b0 0x01800000000003f8

def z385 : W := mkw 0x01a020a4cc000000 0x00000000ce000000

def z386 : W := mkw 0x0009000001200000 0x005f000001f00000

def z387 : W := mkw 0xa82212102ac930ed 0xf59012003fc933ff

def z388 : W := mkw 0xedfffffffff9f3ef 0xfdfffffffff9f3ff

def z389 : W := mkw 0x01a6f3b4ec000000 0x006ef3f0fe000000

def z390 : W := mkw 0x0010004900100300 0x0120007f000003c0

def z391 : W := mkw 0xc7fffffffdffc3f6 0xf9ffffffffffc3ff

def z392 : W := mkw 0x0089604c40000000 0x0001600f00000000

def z393 : W := mkw 0x2000208446021419 0x00800000ce000038

def z394 : W := mkw 0x01effffefc8c2800 0x066ffffffe0e3c00

def z395 : W := mkw 0x00000000008800a0 0x0190000001c803f8

def z396 : W := mkw 0xa8269230aa0010ed 0xe1ee9270fe0003ff

def z397 : W := mkw 0x00069b0000c9a800 0x1e5e9f8001c9fc00

def z398 : W := mkw 0x2000208446021419 0x1ed1ff80ce3ffc38

def z399 : W := mkw 0x282002000a003009 0x040002000e003000

def z400 : W := mkw 0xe4421c923641d44f 0xfe001f803e01fc07

def z401 : W := mkw 0xc4421c123041c046 0xf97e1c7031c1c3c7

def z402 : W := mkw 0x0210000101ffabb0 0x1f90000001fffff8

def z403 : W := mkw 0x2000208446021419 0xf6f0f380fe0f3e3f

def z404 : W := mkw 0xa8269b30aac9b8ed 0xfffe9ff0ffc9ffff

def z405 : W := mkw 0x01effffefd248800 0x0a6ffffffe36cc00

def z406 : W := mkw 0x01e00078a8000000 0x0000007000000000

def z407 : W := mkw 0x88200030a80000e4 0x01000070000001c0

def z408 : W := mkw 0x00421c1230000000 0x00001c0030000000

def z409 : W := mkw 0x02bff27de9be03b0 0x01fff27ffffe03f8

def z410 : W := mkw 0xc45b1c5b3171c346 0x090f0c7f01f0c1c0

def z411 : W := mkw 0xaabfd278abed31ed 0xf5fe9270ffc933ff

def z412 : W := mkw 0x029ff26dc1ff23b0 0x15fff27fc1ff33f8

def z413 : W := mkw 0x0000000100120210 0x00900000003e0238

def z414 : W := mkw 0x400fdf0311fdea02 0xfe7fff8f31fffe07

def z415 : W := mkw 0xe82216923e41744f 0xfe001f803e01fc07

def z416 : W := mkw 0x00048020808800a0 0x00808000c0080038

def z417 : W := mkw 0x00000000008c2800 0x06000000000e3c00

def z418 : W := mkw 0x2006920002c93009 0xf4fe9200ffc9323f

def z419 : W := mkw 0x282000208a0010a9 0x00800000ce000038

def z420 : W := mkw 0xa9e6b6fefec930ed 0xf5fe927fffc933ff

def z421 : W := mkw 0x600020854612561b 0xfe90e380ce3ffe3f

def z422 : W := mkw 0x000fdb0000c92000 0x145fff8001c93000

def z423 : W := mkw 0x41effffffc104202 0xf87ffffffe31c207

def z424 : W := mkw 0x629fffefd7ffffbb 0xffffffffffffffff

def z425 : W := mkw 0x00269230a8000000 0x000e007000000000

def z426 : W := mkw 0x0000000000000000 0x1e001f800001fc00

def z427 : W := mkw 0x4000248754124612 0x0a61ff8ffe36cc00

def z428 : W := mkw 0xaabffb7debffbbfd 0xffffffffffffffff

def z429 : W := mkw 0x88269230a8c920e4 0x01fe8070c1c803f8

def z430 : W := mkw 0x01cb7dde74000000 0x006f7dff30000000

def z431 : W := mkw 0x0000200540120210 0x0001600f00360000

def z432 : W := mkw 0x600024875612561b 0xf8f11c0ffe31c23f

def z433 : W := mkw 0x000fdb0001eda800 0x060ee38001ce3c00

def z434 : W := mkw 0x03d96dcf55360310 0x00016d8f00360000

def z435 : W := mkw 0xa8248230aa8830ed 0xe5a08270fe0833ff

def z436 : W := mkw 0xc41210112171c346 0xf97e107031f1c3c7

def z437 : W := mkw 0x0000200440020010 0x0080e000c00e0038

def z438 : W := mkw 0xe41024875773d75f 0xfff1ff8fffffffff

def z439 : W := mkw 0xc4590c4b1171c346 0xf9110c0f01f1c3c7

def z440 : W := mkw 0x03ffdb78a9ac01a0 0x010e007001c001c0

def z441 : W := mkw 0x0000000000000000 0x00609200fe000000

def z442 : W := mkw 0x600024875612561b 0xfeb0000ffe3ffe3f

def z443 : W := mkw 0x0004c000008c0000 0x0000e000000e0000

def z444 : W := mkw 0x01effffefdeda800 0x006fffffffc00000

def z445 : W := mkw 0x0299694d41368b10 0x0a016d8f0036cc00

def z446 : W := mkw 0xe5ffffffff73d75f 0xffffffffffffffff

def z447 : W := mkw 0xc410000100104346 0xe1000000000003c7

def z448 : W := mkw 0x64592ccf5732d71b 0xfef1ff8ffe3ffe3f

def z449 : W := mkw 0xa82fdb30aac930ed 0xf5fffff0ffc933ff

def z450 : W := mkw 0x44400c021000c002 0x08000c000000c000

def z451 : W := mkw 0x03effffefc8e00b0 0x00effffffe0e0038

def z452 : W := mkw 0x2000000002001009 0xe0a00000fe00023f

def z453 : W := mkw 0xc450045b3171c346 0xf930007f31f1c3c7

def z454 : W := mkw 0x016fdf923c000000 0x004fff803e000000

def z455 : W := mkw 0x2000248656001009 0xf4f1ff8ffe09323f

def z456 : W := mkw 0xc41fdb0101fdeb46 0xff5fff8001ffffc7

def z457 : W := mkw 0x0006d30000cd2800 0x165ef38001cf3c00

def z458 : W := mkw 0x01efdb78a9eda800 0x000e007001c00000

def z459 : W := mkw 0xc45b1c5b30104346 0xe16f1c7f300003c7

def z460 : W := mkw 0x01cfffce55eda800 0x1e5fff8f01fffc00

def z461 : W := mkw 0x40096d875536ce12 0x0a016d8f0036cc00

def z462 : W := mkw 0x029de96dc1be8bb0 0x0bffedffc1fecff8

def z463 : W := mkw 0x0000000001618000 0x1810000001f1c000

def z464 : W := mkw 0x00000020800000a0 0x01a00070c00003f8

def z465 : W := mkw 0xaa369231abff33fd 0xf5fe9270ffff33ff

def z466 : W := mkw 0x404b1c5b30104202 0xf87f1c7f3031c207

def z467 : W := mkw 0x0299604d41360310 0x00f1e00fc03e0238

def z468 : W := mkw 0x441000010130c302 0x080000000030c000

def z469 : W := mkw 0x000b180001618000 0x1e5fff8001fffc00

def z470 : W := mkw 0xa8269230abedb8ed 0xfffe9270ffffffff

def z471 : W := mkw 0xe45b1c5b3371d34f 0xfdff9e7ffff9f3ff

def z472 : W := mkw 0x282fdb208bedb8a9 0x1edfff80cffffc38

def z473 : W := mkw 0x02900068800001a0 0x01000070000001c0

def z474 : W := mkw 0x8abfd278a9ed21e4 0x010e007001c001c0

def z475 : W := mkw 0xa82692102ac9304d 0xf45e92003fc93007

def z476 : W := mkw 0x029dc06881ac01a0 0x015fe07001fe01c0

def z477 : W := mkw 0x600000010212561b 0xfef09200fe3ffe3f

def z478 : W := mkw 0xec70047bba1053ef 0xe1a0007ffe0003ff

def z479 : W := mkw 0x0000000000000000 0x0600e380000e3c00

def z480 : W := mkw 0xc41900490171c346 0xf97f007f01f1c3c7

def z481 : W := mkw 0x6026b6b7fe12561b 0xfefffffffe3ffe3f

def z482 : W := mkw 0x89efdb78a8c920e4 0x010e007001c001c0

def z483 : W := mkw 0x000fd80001ed8000 0x185ffc0001ffc000

def z484 : W := mkw 0x005b1c5b31300300 0x017f1c7f31f003c0

def z485 : W := mkw 0xc45b1c5b3171c346 0xf8011c0f3031c007

def z486 : W := mkw 0x45fffffffd30c302 0x086ffffffe30c000

def z487 : W := mkw 0x8000000000410044 0xf110000001c103c7

def z488 : W := mkw 0x600024875612561b 0xeaa16d8ffe36ce3f

def z489 : W := mkw 0x41c96dcf54124612 0x0a016d8f0036cc00

def z490 : W := mkw 0x44592ccf5532c712 0x0a016d8f0036cc00

def z491 : W := mkw 0x01e96dfefc000000 0x00216dfffe000000

def z492 : W := mkw 0x0000000000000000 0x0041ff8000000000

def z493 : W := mkw 0x2000000002001009 0x04808200ce083038

def z494 : W := mkw 0x0000000000c92000 0x1410000001c93000

def z495 : W := mkw 0x60023f875653fe1b 0xfef1ff8ffe3ffe3f

def z496 : W := mkw 0xc45b3cdf7573c756 0xfb7f7dff31f7cfc7

def z497 : W := mkw 0x01efdb78a8000000 0x004ffff000000000

def z498 : W := mkw 0xe00234977653565f 0xffffffffffffffff

def z499 : W := mkw 0x01c96dce55248800 0x0a016d8f0036cc00

def z500 : W := mkw 0x0040045a30000000 0x0020007f30000000

def z501 : W := mkw 0x600024875612561b 0xfea01f8ffe01fe3f

def z502 : W := mkw 0x0294e025c1be03b0 0x0190e000c1fe03f8

def z503 : W := mkw 0xec369231abf9f3ef 0xfdfe9270fff9f3ff

def z504 : W := mkw 0x029ffb6dc1be03b0 0x01ffffffc1fe03f8

def z505 : W := mkw 0x001b184901718300 0x197f1c7f01f1c3c0

def z506 : W := mkw 0x8002101020410044 0xf000100030010007

def z507 : W := mkw 0x0084e024c0000000 0x0000e000c0000000

def z508 : W := mkw 0x000fdb0001eda800 0x1e1e000001fffc00

def z509 : W := mkw 0xe82696b2bec974ef 0xfffe9ff0ffc9ffff

def z510 : W := mkw 0x4000248754124612 0x0af1ed8fc03ece38

def z511 : W := mkw 0x001dc04901bc0300 0x017fe07f01fe03c0

def z512 : W := mkw 0x004fdf5a31eda800 0x1e7fffff31fffc00

def z513 : W := mkw 0xa8aff27ceac930ed 0xf5fff27fffc933ff

def z514 : W := mkw 0x03fde4fffdbe03b0 0x01ffe07ffffe03f8

def z515 : W := mkw 0xe45b3cdf7773d75f 0xf9ff1c7ffff1c3ff

def z516 : W := mkw 0xa8221b102a41b84d 0xfe001f803e01fc07

def z517 : W := mkw 0x20048020828810a9 0xf5fe9270ffc933ff

def z518 : W := mkw 0x600024875612561b 0xfe017f8f3e37fc07

def z519 : W := mkw 0x01c024ce54000000 0x0000000f00000000

def z520 : W := mkw 0xa8221230aa4130ed 0xf5a01270fe0133ff

def z521 : W := mkw 0xc45b5d5b3175cb46 0xfb7f7dff31f7cfc7

def z522 : W := mkw 0xa9a6f3b4eec930ed 0xf5fef3f0ffc933ff

def z523 : W := mkw 0x0284c020808c00a0 0x0000000000000000

def z524 : W := mkw 0x200ffb8447efbc19 0x1edfff80cffffc38

def z525 : W := mkw 0xa804802082c930ed 0xf5fe8070c1c933ff

def z526 : W := mkw 0x0180618444000000 0x0000618000000000

def z527 : W := mkw 0xa826b2b4eecb34fd 0xf7fef3f0ffcf3fff

def z528 : W := mkw 0xc440041230004046 0xe000000030000007

def z529 : W := mkw 0x02dffc7ff1be03b0 0x01fffc7ff1fe03f8

def z530 : W := mkw 0x600020054212561b 0xfef1e00fc03ffe3f

def z531 : W := mkw 0x445b1c5b3130c302 0x086f1c7f3030c000

def z532 : W := mkw 0x80269230a8410044 0xf17e9270ffc103c7

def z533 : W := mkw 0x0210000001ac01a0 0x0100000001c001c0

def z534 : W := mkw 0x0284e024c08e00b0 0x01fee070c1ce03f8

def z535 : W := mkw 0x6004e787569e7e1b 0xfef1ff8ffe3ffe3f

def z536 : W := mkw 0x2000208546121619 0x06f1e38fce3e3e38

def z537 : W := mkw 0x02802024c00200b0 0x00800000c0000038

def z538 : W := mkw 0x6210248757be57bb 0xfff1ff8fffffffff

def z539 : W := mkw 0x000fdb0001eda800 0x0a0f6d8001f6cc00

def z540 : W := mkw 0x829ff07de1ff03f4 0xf1fff07ff1ff03ff

def z541 : W := mkw 0x000fdb0001eda800 0x004fff8001c00000

def z542 : W := mkw 0x4000248754124612 0x1e51ff8f003ffc00

def z543 : W := mkw 0x000ffb0541ffaa10 0x1effff8fc1fffe38

def z544 : W := mkw 0x600004031210520b 0xfcf19e0ffe39f23f

def z545 : W := mkw 0xc6dde47ff1be43f6 0xe1ffe07ff1fe03ff

def z546 : W := mkw 0x00021b0001eda800 0x1e101f8001fffc00

def z547 : W := mkw 0xe82fffb7fffffeff 0xffffffffffffffff

def z548 : W := mkw 0x03a4e3a4cc8e00b0 0x0080e380ce0e0038

def z549 : W := mkw 0xc6d0247ff01243f6 0xe1a0007ff00003ff

def z550 : W := mkw 0x01effbfcec000000 0x000ee3f0ce000000

def z551 : W := mkw 0x0000090000008800 0x0a000d800000cc00

def z552 : W := mkw 0x03f024fffc1203b0 0x01a0007ffe0003f8

def z553 : W := mkw 0xec669e32bac9f0ef 0xfdfe9e70ffc9f3ff

def z554 : W := mkw 0x002fdb30a8000000 0x006ffff0fe000000

def z555 : W := mkw 0x0002101020000000 0x006e107030000000

def z556 : W := mkw 0x0214802181be03b0 0x01fe8070c1fe03f8

def z557 : W := mkw 0xaa9de06dc3ff33fd 0xf5ffe07fc1ff33ff

def z558 : W := mkw 0x000dc00001eda800 0x1e5fe00001fffc00

def z559 : W := mkw 0x600004831612561b 0xfe901f803e3ffe3f

def z560 : W := mkw 0x8822121028412044 0x0000000000000000

def z561 : W := mkw 0x601924cf5732571b 0xffffffffffffffff

def z562 : W := mkw 0x000dc00001ac0000 0x000e000001c00000

def z563 : W := mkw 0x4000248754124612 0x0000000f00000000

def z564 : W := mkw 0x88269230a8c920e4 0x155e927001c931c0

def z565 : W := mkw 0xc6dfdc7bb1fdc3e6 0xf97f1c7f31f1c3c7

def z566 : W := mkw 0x800fdb1021eda844 0xff7ffff031ffffc7

def z567 : W := mkw 0xa82fdb30abedb8ed 0xf5fe9270ffc933ff

def z568 : W := mkw 0x600b3c875773d61b 0xfeffff8ffffffe3f

def z569 : W := mkw 0x0299606dc13603b0 0x01a1607fc03603f8

def z570 : W := mkw 0x629964cf5736571b 0xfef1ff8ffe3ffe3f

def z571 : W := mkw 0xc47f9e7bb971c346 0xf97f9e7ffff1c3c7

def z572 : W := mkw 0xc45b1f5b3171eb46 0xff7f1fff31f1ffc7

def z573 : W := mkw 0xc44b1c5a3041c046 0xf86f1c7f3001c007

def z574 : W := mkw 0x029ff86dc1ff83b0 0x19fffc7fc1ffc3f8

def z575 : W := mkw 0x000fdb0001ac0000 0x005fff8001fe0000

def z576 : W := mkw 0x01affba4cc000000 0x004fff80ce000000

def z577 : W := mkw 0x000fdb000041a800 0x1e4fff800001fc00

def z578 : W := mkw 0xa826b235eadb32fd 0xf5fff27fffff33ff

def z579 : W := mkw 0x2abde26dcbbe33b9 0x05ffe27fcffe33f8

def z580 : W := mkw 0x0004800000880000 0x005e800001c80000

def z581 : W := mkw 0x61c96dcf5612561b 0xfef1ff8ffe3ffe3f

def z582 : W := mkw 0xec621e123a41f04f 0xfc001e003e01f007

def z583 : W := mkw 0xc4590c5b3130c346 0xe9210c7f3030c3c7

def z584 : W := mkw 0x01621f923c41a800 0x1e001f803e01fc00

def z585 : W := mkw 0x600000000200540b 0xfe0000000001fc07

def z586 : W := mkw 0x0009490000000000 0x00016d8000000000

def z587 : W := mkw 0x000b180000000000 0x004f1c0000000000

def z588 : W := mkw 0xc45fdc5b31fdc346 0xf97ffc7f31ffc3c7

def z589 : W := mkw 0xe45fffdf77ffff5f 0xffffffffffffffff

def z590 : W := mkw 0x2000008006001409 0x060003800e003c00

def z591 : W := mkw 0x000b590001658800 0x1a5f7d8001f7cc00

def z592 : W := mkw 0x0002180000418000 0x18001c000001c000

def z593 : W := mkw 0x600fdf8217edfc0b 0xfe5fff803ffffc07

def z594 : W := mkw 0x8abff27de9ff23f4 0x01ffe07fc1fe03f8

def z595 : W := mkw 0x0294e06dc09e03b0 0x01a0e07fc00e03f8

def z596 : W := mkw 0x0299604d41be03b0 0x0191600f01fe03f8

def z597 : W := mkw 0x000fdb0001eda800 0x145e920001c93000

def z598 : W := mkw 0xe826b6b7fedb76ff 0xf5fe927fffc933ff

def z599 : W := mkw 0xc4421f123041e846 0xfe001f803001fc07

def z600 : W := mkw 0x0000000000000000 0x0a016d800036cc00

def z601 : W := mkw 0x009de06dc1300300 0x017fe07fc1f003c0

def z602 : W := mkw 0x8410000001618144 0x0100000001c001c0

def z603 : W := mkw 0xc41004031171c346 0xf9711c0f31f1c3c7

def z604 : W := mkw 0x029de06dc1be03b0 0x0081e00fc03e0038

def z605 : W := mkw 0xec7b1e5b3b71f34f 0xfd7f1e7f3ff1f3c7

def z606 : W := mkw 0xa82fd230abed30ed 0xf5fff270ffff33ff

def z607 : W := mkw 0xe45b1cdb3771d74f 0xff7f1fff3ff1ffc7

def z608 : W := mkw 0x81effffefc410044 0xf17fffffffc103c7

def z609 : W := mkw 0x445b1c4b1171c302 0x185f1c0f01f1c000

def z610 : W := mkw 0xa8200030aa0010ed 0xf5f09270fe0933ff

def z611 : W := mkw 0x600024875612561b 0xfe916d8f003ffe3f

def z612 : W := mkw 0xa86f9e7abac930ed 0xf5ff9e7fffc933ff

def z613 : W := mkw 0x44594d4b1134cb02 0x0a016d8f0036cc00

def z614 : W := mkw 0xa9669fb2bec930ed 0xf5fe9ff0ffc933ff

def z615 : W := mkw 0x4000248754104202 0xf871ff8ffe31c207

def z616 : W := mkw 0x845fdb5821eda944 0x1f5ffff001fffdc0

def z617 : W := mkw 0x0000410000040800 0x0200618000060c00

def z618 : W := mkw 0x028de024c1ae00b0 0x00dfe000c1fe0038

def z619 : W := mkw 0xa8269230aa41304d 0xf46e9270fe013007

def z620 : W := mkw 0x004b1c5a31618000 0x187f1c7f31f1c000

def z621 : W := mkw 0x600004831610560b 0xfe711f8f3e31fe07

def z622 : W := mkw 0xc45f9e5b31f9e346 0xfd7f9e7f31f9f3c7

def z623 : W := mkw 0x008de06dc0120210 0x00ffe07fc03e0238

def z624 : W := mkw 0x0000000000000000 0x017e007001c003c0

def z625 : W := mkw 0xec7fbefffffbf7ff 0xffffffffffffffff

def z626 : W := mkw 0xa800000003edb8ed 0xff90000001ffffff

def z627 : W := mkw 0x20269230aa001009 0xf4fe9270fe09323f

def z628 : W := mkw 0x2000000002021419 0x06800000000e3c38

def z629 : W := mkw 0x629024efd61257bb 0xfff1fffffe3fffff

def z630 : W := mkw 0x2000000002001009 0xfef1ff80fe3ffe3f

def z631 : W := mkw 0x28269230aa8830a9 0x04ee9270fe083038

def z632 : W := mkw 0x845fdb5821eda944 0x010e007001c001c0

def z633 : W := mkw 0x008ffb6cc1eda800 0x1e7fffffc1fffc00

def z634 : W := mkw 0x46ddec6fd1bec3b2 0x09ffec7fc1fec3f8

def z635 : W := mkw 0x4000048214004402 0x0a000d800000cc00

def z636 : W := mkw 0xa9effffefe41304d 0xf46ffffffe013007

def z637 : W := mkw 0x000dc30001ac2800 0x065fe38001fe3c00

def z638 : W := mkw 0x0000000000000000 0x1450920000093000

def z639 : W := mkw 0xa802101022c930ed 0xf5fe107031c933ff

def z640 : W := mkw 0x016b1fda3c000000 0x006f1fff3e000000

def z641 : W := mkw 0xc610000101ffc3f6 0xf990000001ffc3ff

def z642 : W := mkw 0x08248220888820a0 0x0000000000000000

def z643 : W := mkw 0xabffffffffff33fd 0xf5ffffffffff33ff

def z644 : W := mkw 0xc5fffffffc104346 0xe16ffffffe0003c7

def z645 : W := mkw 0xc5621f923c41c046 0xf8001f803e01c007

def z646 : W := mkw 0xa83f9279abf933ed 0xf5ff927ffff933ff

def z647 : W := mkw 0x01effffefc000000 0x000f6dff00000000

def z648 : W := mkw 0x21effffefe021419 0x06effffffe0e3c38

def z649 : W := mkw 0x000000000041a800 0x1e0000000001fc00

def z650 : W := mkw 0xa80000000241304d 0xf400000000013007

def z651 : W := mkw 0xa8269230aac930ed 0x058e8270cfc831f8

def z652 : W := mkw 0x21a4e3a4ce021419 0x0680e380ce0e3c38

def z653 : W := mkw 0x01efdb78a8000000 0x006e9270fe000000

def z654 : W := mkw 0x0010000101300300 0x0110000001f003c0

def z655 : W := mkw 0x6004a4a7d69a56bb 0xffffffffffffffff

def z656 : W := mkw 0x00269230a88800a0 0x01fe9270ffc803f8

def z657 : W := mkw 0x01e6ffb6fc000000 0x0000ff80fe000000

def z658 : W := mkw 0x4000240750124212 0xf8f1fc0ff03fc23f

def z659 : W := mkw 0x44590c4b1130c302 0x097f0c7f01f0c3c0

def z660 : W := mkw 0xe800248756db76ff 0xfff1ff8fffffffff

def z661 : W := mkw 0x600004031212561b 0xfef11c0f303ffe3f

def z662 : W := mkw 0xaab0207dea1213fd 0xe1a0007ffe0003ff

def z663 : W := mkw 0x0009490001248800 0x0000000000000000

def z664 : W := mkw 0x600de48757be561b 0xfeffff8ffffffe3f

def z665 : W := mkw 0x0284e324c08e28b0 0x0680e380c00e3c38

def z666 : W := mkw 0x6284e4a7d69e56bb 0xfef1ff8ffe3ffe3f

def z667 : W := mkw 0x88269230a8c920e4 0xf17e107031c103c7

def z668 : W := mkw 0x0019004801200100 0x010e007001c001c0

def z669 : W := mkw 0xc410000101fdeb46 0xff10000001ffffc7

def z670 : W := mkw 0x45d96dcf5530c302 0x08016d8f0030c000

def z671 : W := mkw 0xa82212102a41304d 0xf4f09200fe09323f

def z672 : W := mkw 0x000f9a0001e9a000 0x1c5f9e0001f9f000

def z673 : W := mkw 0xc4421c133051c246 0xf8711c0f3031c207

def z674 : W := mkw 0xe82024b7fe1256ff 0xfff1fffffe3fffff

def z675 : W := mkw 0x2004e384468e3c19 0x0680e380ce0e3c38

def z676 : W := mkw 0xc5ffdf7bb971c346 0xf97f1c7f31f1c3c7

def z677 : W := mkw 0x2000200542121219 0xf4f1f20ffe3f323f

def z678 : W := mkw 0x0299604d41360310 0x017f607f01f603c0

def z679 : W := mkw 0x608de4efd612561b 0xfefffffffe3ffe3f

def z680 : W := mkw 0x00490c4a10000000 0x00010c0f00000000

def z681 : W := mkw 0x400b1c031171c202 0xf87f1c0f31f1c207

def z682 : W := mkw 0xec5b1c5b33f9f3ef 0xfdff1c7f31f9f3ff

def z683 : W := mkw 0x0000000000000000 0xf070100030010207

def z684 : W := mkw 0x029de06dc1360310 0x006fe07fc0360000

def z685 : W := mkw 0xc6db7c5f7177c356 0xf97f7c7f31f7c3c7

def z686 : W := mkw 0x000fdb0001eda800 0x185f1c0001f1c000

def z687 : W := mkw 0x0000000001eda800 0x0000000001c00000

def z688 : W := mkw 0x03fffffffc1203b0 0x01effffffe0003f8

def z689 : W := mkw 0xc65b1c5b31ffc3f6 0xf9ff1c7f31ffc3ff

def z690 : W := mkw 0x282692208ac930a9 0x14de9200cfc93038

def z691 : W := mkw 0x028de06cc08e00b0 0x00efe07fc00e0038

def z692 : W := mkw 0x61effffefe00540b 0xfe6ffffffe01fc07

def z693 : W := mkw 0x845b185921718344 0x017f007f01f003c0

def z694 : W := mkw 0xa82f9a30abe9b0ed 0xfdff9e70fff9f3ff

def z695 : W := mkw 0x0000200540120210 0x1ef1ff8fc03ffe38

def z696 : W := mkw 0xc450045b30104346 0xf9711c7f3031c3c7

def z697 : W := mkw 0x2824c3208a8c38a9 0x0680e380ce0e3c38

def z698 : W := mkw 0x4000040210004002 0xf8001c003001c007

def z699 : W := mkw 0xc4521c5b3051c346 0xf9201c7f3001c3c7

def z700 : W := mkw 0x0290204d40120310 0x0000000f00000000

def z701 : W := mkw 0x000fdb0000000000 0x000e000000000000

def z702 : W := mkw 0xec7b1c7bbb71d3ef 0xf9ff1c7ffff1c3ff

def z703 : W := mkw 0x0004820000882000 0x0400820000083000

def z704 : W := mkw 0x0004c30001eda800 0x1e10e38001fffc00

def z705 : W := mkw 0x000de00541be0210 0x00ffe00fc1fe0238

def z706 : W := mkw 0x0006920001eda800 0x1e5e920001fffc00

def z707 : W := mkw 0x0084a06cc08800a0 0x01fe807fc1c803f8

def z708 : W := mkw 0x01e96deedc000000 0x00016d8fce000000

def z709 : W := mkw 0xaa10000102db33fd 0xf590000001c933ff

def z710 : W := mkw 0xec10000103fdfbef 0xff90000001ffffff

def z711 : W := mkw 0x0166bfb6fc000000 0x006ffffffe000000

def z712 : W := mkw 0x01effffefccda800 0x1e6ffffffe0ffc00

def z713 : W := mkw 0x805b1c5b31710344 0xf17f1c7f31f103c7

def z714 : W := mkw 0x8002101120510244 0xf17f107f31f103c7

def z715 : W := mkw 0x01effffefdac0000 0x1e7ffffffffffc00

def z716 : W := mkw 0x628024a7d61256bb 0xe0a0000ffe00023f

def z717 : W := mkw 0x6c7d8e6b9bb8f3ab 0x0c818e0fce38f038

def z718 : W := mkw 0x01effb7ce8000000 0x006ff27ffe000000

def z719 : W := mkw 0x01eb7fde7d65a800 0x1e017f8f3e37fc00

def z720 : W := mkw 0x01e024fefc000000 0x1e71fffffe3ffc00

def z721 : W := mkw 0x00023f865441a800 0x1e61ff8ffe01fc00

def z722 : W := mkw 0x016fff967c000000 0x006fff8ffe000000

def z723 : W := mkw 0x029de86dc1be83b0 0x09ffec7fc1fec3f8

def z724 : W := mkw 0x0299206dc13203b0 0x01ae007fc1c003f8

def z725 : W := mkw 0x004b3cde74000000 0x006f1c7ffe000000

def z726 : W := mkw 0x0004e786548c2800 0x0661ff8ffe0e3c00

def z727 : W := mkw 0xc45b1c5b3171c346 0xf93e007f31f1c3c7

def z728 : W := mkw 0x01effffefc000000 0x0001ff8ffe000000

def z729 : W := mkw 0x01e96dfefc000000 0x0020007ffe000000

def z730 : W := mkw 0x0000248654000000 0x00216d8ffe000000

def z731 : W := mkw 0x01e024fefdeda800 0x1e30007ffffffc00

def z732 : W := mkw 0xc45b1c5b31304346 0xe17f1c7f31f003c7

def z733 : W := mkw 0x000de025c1be02b0 0x01ffe07fc1fe03f8

def z734 : W := mkw 0x01efffeeddeda800 0x1e5fff8fcffffc00

def z735 : W := mkw 0xc45b5d5b3175cb46 0xff7fffff31ffffc7

def z736 : W := mkw 0x000fdb000165a800 0x1e4fff800037fc00

def z737 : W := mkw 0xc6db5c5b3175c346 0xf97f1c7f31f1c3c7

def z738 : W := mkw 0x89effffefdeda8e4 0x1f7ffffffffffdc0

def z739 : W := mkw 0x01402d8654000000 0x0061ff8ffe000000

def z740 : W := mkw 0x09effffefc8820a0 0x006ffffffe000000

def z741 : W := mkw 0x029de06dc1be03b0 0x01be007fc1fe03f8

def z742 : W := mkw 0x01effffefdeda800 0x002e007fffc00000

def z743 : W := mkw 0xe8269231aadb76ff 0xff9e007001ffffff

def z744 : W := mkw 0x021dc04901be03b0 0x01ffe07f01fe03f8

def z745 : W := mkw 0x62100001021257bb 0xe1800000000003ff

def z746 : W := mkw 0xa88de06cc2c930ed 0xf5ffe07fc1c933ff

def z747 : W := mkw 0x01a4e3a4cc000000 0x0061e38fce000000

def z748 : W := mkw 0xc6c6fc36f0cfc0f6 0xf880fc00f00fc03f

def z749 : W := mkw 0x029de06dc1be03b0 0x15fff27fc1ff33f8

def z750 : W := mkw 0x0004e78654000000 0x0061ff8ffe000000

def z751 : W := mkw 0x000fdb0001aca800 0x0e4fff80003efc00

def z752 : W := mkw 0xa8269030aac910ed 0xf1fe9070ffc903ff

def z753 : W := mkw 0x004b1cda34000000 0x006f1fff3e000000

def z754 : W := mkw 0x0002180000418000 0x1e51ff80003ffc00

def z755 : W := mkw 0xa8221030aac930ed 0xf5fe1070ffc933ff

def z756 : W := mkw 0x600024875612561b 0x0080000fce000038

def z757 : W := mkw 0x01e024fefc000000 0x0060927ffe000000

def z758 : W := mkw 0x2000248656001009 0xfef1ff8ffe3ffe3f

def z759 : W := mkw 0xc5effffefd61c046 0xf87ffffffff1c007

def z760 : W := mkw 0x00affb7ce9eda800 0x1e7ffffffffffc00

def z761 : W := mkw 0x002024b6fc000000 0x0020007ffe000000

def z762 : W := mkw 0x01effffefc000000 0x1e6ffffffe01fc00

def z763 : W := mkw 0x600024875612561b 0xe0e0920ffe00023f

def z764 : W := mkw 0xa0069030a2c910ed 0xf5fe9270ffc933ff

def z765 : W := mkw 0x01e234fefc000000 0x006e107ffe000000

def z766 : W := mkw 0xa8269230aac930ed 0xfffe9ff0ffc9ffff

def z767 : W := mkw 0x01eb3cfefc000000 0x002e007ffe000000

def z768 : W := mkw 0xc419004901304346 0xe17f007f01f003c7

def z769 : W := mkw 0xc5721f933d71c346 0xf9101f803ff1c3c7

def z770 : W := mkw 0x81effffefcc92044 0xf57fffffffc933c7

def z771 : W := mkw 0x01effffefc412000 0x146ffffffe013000

def z772 : W := mkw 0x006fdf7ab8000000 0x006ffffffe000000

def z773 : W := mkw 0xc454c75b309c6b46 0xe720e3ff300e3fc7

def z774 : W := mkw 0x004b1c5a30000000 0x006f9e7ffe000000

def z775 : W := mkw 0xaa10000103ffbbfd 0xff90000001ffffff

def z776 : W := mkw 0x00023f8654000000 0x0061ff8ffe000000

def z777 : W := mkw 0x600024875612561b 0xe000000f3e000007

def z778 : W := mkw 0x0000248654000000 0x0661ff8ffe0e3c00

def z779 : W := mkw 0x01effffefc8800a0 0x00effffffe080038

def z780 : W := mkw 0xa8269230aac930ed 0xf1fe1070ffc103ff

def z781 : W := mkw 0x0006b68654000000 0x006fff8ffe000000

def z782 : W := mkw 0x2824a224ca8a30b9 0x0480e200ce0e3038

def z783 : W := mkw 0xc450045b30104346 0xe17e007f31c003c7

def z784 : W := mkw 0xa8248030aa8810ed 0xe1ae0070ffc003ff

def z785 : W := mkw 0xc45b1f5b3171c346 0xf97f1fff31f1c3c7

def z786 : W := mkw 0x61efdb79aa12561b 0xfe9e0070003ffe3f

def z787 : W := mkw 0x629dc4ea97ac55ab 0xff0e1ff03fc1fdc7

def z788 : W := mkw 0x01e02dfefc000000 0x00200dfffe000000

def z789 : W := mkw 0x002236967c000000 0x0061ff8ffe000000

def z790 : W := mkw 0x01e23ffefc41a800 0x1e201ffffe01fc00

def z791 : W := mkw 0x600000010212561b 0xfe901f80003ffe3f

def z792 : W := mkw 0xec6216123a41704f 0xf40012003e013007

def z793 : W := mkw 0xc45b1c5b3173c756 0xfb7f1c7f31f7cfc7

def z794 : W := mkw 0xaaa6d230aacd30ed 0xf5fe9270ffc933ff

def z795 : W := mkw 0x000dc90001ac8800 0x1e5fff8001fffc00

def z796 : W := mkw 0x01a4e3eccc000000 0x0020e3ffce000000

def z797 : W := mkw 0x85fffffefdeda944 0x1f7ffffffffffdc0

def z798 : W := mkw 0xa8269230aac930ed 0xf5be0070ffc933ff

def z799 : W := mkw 0x01efbefefc000000 0x006f9e7ffe000000

def z800 : W := mkw 0x000dcb0001eda800 0x1e11ef8001fffc00

def z801 : W := mkw 0x029de06dc1be03b0 0x01fe807fc1c803f8

def z802 : W := mkw 0x80269230a8c900e4 0xf1fe9270ffc903ff

def z803 : W := mkw 0xc826b6b7fcdb66f6 0x0b0f6dff01f6cdc0

def z804 : W := mkw 0x006fdf7ab9eda800 0x1e7ffffffffffc00

def z805 : W := mkw 0xc45b1c5b3171c346 0xff7f1c7f31ffffc7

def z806 : W := mkw 0xc45b1c5b3171c346 0xf97f9e7ffff1c3c7

def z807 : W := mkw 0x600000010212561b 0xf49000000009323f

def z808 : W := mkw 0xc45b18592171c346 0xf97f007f01f1c3c7

def z809 : W := mkw 0x01e024fefc000000 0x00611c7ffe000000

def z810 : W := mkw 0xe00000010253565f 0xff90000001ffffff

def z811 : W := mkw 0x00269632b8000000 0x006f9e7ffe000000

def z812 : W := mkw 0x61a024a7de12561b 0xe0a0000ffe00023f

def z813 : W := mkw 0x01efdb78a9eda800 0x1e7ffff0fffffc00

def z814 : W := mkw 0x001de04d41be0310 0x01ffe07fc1fe03f8

def z815 : W := mkw 0x000fdb0001eda800 0x1e01ff80003ffc00

def z816 : W := mkw 0x03e4e4fefc8e00b0 0x00a0e07ffe0e0038

def z817 : W := mkw 0x89e024fefc0000e4 0x0120007ffe0001c0

def z818 : W := mkw 0x2824a2a4ce8830a9 0x0480e380ce083038

def z819 : W := mkw 0x282482208a8830a9 0xf5fe9270ffc933ff

def z820 : W := mkw 0xa8221030aa4110ed 0xe1ae0070ffc003ff

def z821 : W := mkw 0x01effffefc000000 0x007ffffffe3e0000

def z822 : W := mkw 0x682024a7de1256bb 0xe0a0000ffe00023f

def z823 : W := mkw 0x03721f933dbe03b0 0x01901f803ffe03f8

def z824 : W := mkw 0x0009490000000000 0x1e51ff80003ffc00

def z825 : W := mkw 0xe800000103fffeff 0xff90000001ffffff

def z826 : W := mkw 0x000b590001eda800 0x1e5f7d8001fffc00

def z827 : W := mkw 0xac669a30aac9b0ed 0xf5fe9270ffc933ff

def z828 : W := mkw 0x01effffefdeda800 0x066fffffffce3c00

def z829 : W := mkw 0x029de06dc1be03b0 0x0bffedffc1fecff8

def z830 : W := mkw 0x009de06dc1b803a0 0x01ffe07fc1f803f8

def z831 : W := mkw 0x03bde0edcdbe03b0 0x01ffe07fcffe03f8

def z832 : W := mkw 0x00048020808800a0 0x1ffffff0c1fffff8

def z833 : W := mkw 0x01effffefc410000 0x107fffffffc10000

def z834 : W := mkw 0x844fdb1021eda844 0x1e5fff8001fffc00

def z835 : W := mkw 0xc4421c133051c246 0xf97f1c7f31f1c3c7

def z836 : W := mkw 0x01623f967c000000 0x00017f8f3e000000

def z837 : W := mkw 0x600000010212561b 0xfe916d80003ffe3f

def z838 : W := mkw 0x0000000000000000 0x1e71ff80fe3ffc00

def z839 : W := mkw 0x01efffeedc000000 0x004fff8fce000000

def z840 : W := mkw 0xa826d330aacd38ed 0xfffffff0ffffffff

def z841 : W := mkw 0xc45b1c5b3171c346 0xf97ffc7f31ffc3c7

def z842 : W := mkw 0xe5f024fffe12575f 0xe1a0007ffe0003ff

def z843 : W := mkw 0x600020854612561b 0xfe906180003ffe3f

def z844 : W := mkw 0xec100001021053ef 0xe1800000000003ff

def z845 : W := mkw 0x01effffefc000000 0x066ffffffe0e3c00

def z846 : W := mkw 0xa8269230aac930ed 0xf5fffff0ffc933ff

def z847 : W := mkw 0x0026b234e8000000 0x006ff27ffe000000

def z848 : W := mkw 0xe610000103ffd7ff 0xff90000001ffffff

def z849 : W := mkw 0x000dc30001ac2800 0x1e5fff8001fffc00

def z850 : W := mkw 0x01effffefc000000 0x006e927ffe000000

def z851 : W := mkw 0x029de96dc1be8bb0 0x1fffffffc1fffff8

def z852 : W := mkw 0x01effffefd200000 0x007ffffffff00000

def z853 : W := mkw 0x03effffefc8e28b0 0x06effffffe0e3c38

def z854 : W := mkw 0x05fffffefd208100 0x006ffffffe000000

def z855 : W := mkw 0x4019004901304302 0xf97f007f01f1c3c7

def z856 : W := mkw 0x89effffefc412044 0x006ffffffe000000

def z857 : W := mkw 0x47d96dcf5536c312 0x08016d8f0036c000

def z858 : W := mkw 0x000fdb0001eda800 0x1e1f6d8001fffc00

def z859 : W := mkw 0x029dc06981bc03a0 0x01ff807fc1f803f8

def z860 : W := mkw 0x43d96dcf55364712 0x0a016d8f0036cc00

def z861 : W := mkw 0xa45b38dc6763955d 0x078ee3f0cfce3df8

def z862 : W := mkw 0x600000010212561b 0xf89000000031c23f

def z863 : W := mkw 0x029de06dc1be2bb0 0x07ffe07fc1fe3ff8

def z864 : W := mkw 0xc45b1c5b3171c346 0xe17f007f31f003c7

def z865 : W := mkw 0x039de1edc5be03b0 0x01ffe1ffc1fe03f8

def z866 : W := mkw 0x00affb7ce8000000 0x006ffffffe000000

def z867 : W := mkw 0x008de4eed5ac0000 0x1e7ffffffffffc00

def z868 : W := mkw 0x01623f967c000000 0x00201f8ffe000000

def z869 : W := mkw 0x8002141230410044 0xf17f1c7f31c103c7

def z870 : W := mkw 0x0000200440000000 0x0061f20ffe000000

def z871 : W := mkw 0x01effffefdaca800 0x0e6ffffffe3efc00

def z872 : W := mkw 0xc4369231a971c346 0xf97e9270fff1c3c7

def z873 : W := mkw 0x845b185821618144 0x1f5ffff001fffdc0

def z874 : W := mkw 0x01effffefc000000 0x187ffffffe31c000

def z875 : W := mkw 0x601024cf5612571b 0xe1a0007ffe0003ff

def z876 : W := mkw 0x01e4e4fefc000000 0x0020e07ffe000000

def z877 : W := mkw 0x029de06dc1be03b0 0xf1fff07ff1ff03ff

def z878 : W := mkw 0xe45b3cdf7773d75f 0xe1ae007fffc003ff

def z879 : W := mkw 0x01a4e7a6dc8c2800 0x1e71ff8ffe3ffc00

def z880 : W := mkw 0x006fbefefc000000 0x006ffffffe000000

def z881 : W := mkw 0xa8269230aac930ed 0xe1fe8070ffc803ff

def z882 : W := mkw 0x600000010212561b 0x0e800000003efc38

def z883 : W := mkw 0x01cb7dde74000000 0x006ffffffe000000

def z884 : W := mkw 0xa8269230aac930ed 0xf5ae1270ffc133ff

def z885 : W := mkw 0x000fdb0001eda800 0xfe7fff8031fffe07

def z886 : W := mkw 0xc41b10592171c346 0xf97f107f31f1c3c7

def z887 : W := mkw 0x01e924fefc000000 0x006f007ffe000000

def z888 : W := mkw 0x44592ccf5532c712 0x08010c0f0030c000

def z889 : W := mkw 0x000d8068808800a0 0x01ff807fc1c803f8

def z890 : W := mkw 0x0000000000000000 0x1e116d80003ffc00

def z891 : W := mkw 0x01effffefc41a800 0x1e7ffffffe3ffc00

def z892 : W := mkw 0xa8269b30aac9b8ed 0xfffffff0ffffffff

def z893 : W := mkw 0x01effffefc000000 0x006f1c7ffe000000

def z894 : W := mkw 0x0214a025c1be03b0 0x01ffe07fc1fe03f8

def z895 : W := mkw 0xe41000010212575f 0xe1800000000003ff

def z896 : W := mkw 0x600000010212561b 0xfef08000c03ffe3f

def z897 : W := mkw 0x600020054212561b 0xfe90e000c03ffe3f

def z898 : W := mkw 0x2a10000103be33b9 0x0590000001fe33f8

def z899 : W := mkw 0x002fdb1029eda800 0x1e5fff803ffffc00

def z900 : W := mkw 0x6284e025c29e56bb 0xfe90e000c03ffe3f

def z901 : W := mkw 0x016024967c000000 0x0020000ffe000000

def z902 : W := mkw 0x01effffefc418000 0x186ffffffe01c000

def z903 : W := mkw 0x029de06dc1be03b0 0x01efe07fc1c003f8

def z904 : W := mkw 0x0009000001200000 0x1e5fff8001fffc00

def z905 : W := mkw 0x03fffffefdac01a0 0x01ffffffffc803f8

def z906 : W := mkw 0xc5fffffefd61c146 0xf96fffffffc1c1c7

def z907 : W := mkw 0x000fdb2081eda8a0 0x1f5ffff001fffdc0

def z908 : W := mkw 0x00492cce54000000 0x0061ff8ffe000000

def z909 : W := mkw 0x8042145a30410044 0xf17e107f31c103c7

def z910 : W := mkw 0xe82024977e12565f 0xe0a0000ffe00023f

def z911 : W := mkw 0x01e6bffefc000000 0x006e9ffffe000000

def z912 : W := mkw 0x029de06dc1be03b0 0x01af607fc1f603f8

def z913 : W := mkw 0x000b5b000165a800 0x1e51ff80003ffc00

def z914 : W := mkw 0xa8294930ab2498ed 0xeba16df0fe36cfff

def z915 : W := mkw 0x0000248654000000 0x0001ef8fce000000

def z916 : W := mkw 0x0004c30000000000 0x1e51ff80003ffc00

def z917 : W := mkw 0x000fdb0001eda800 0x1effff80c1fffe38

def z918 : W := mkw 0x000fff8655eda800 0x006fff8fffc00000

def z919 : W := mkw 0xc57b1f5b3971c346 0xf97f1c7f31f1c3c7

def z920 : W := mkw 0x20048020828810a9 0xe1fe8070ffc803ff

def z921 : W := mkw 0x81effffefc410044 0x016fffffffc001c0

def z922 : W := mkw 0x016fdfda3deda800 0x1e7fffff3ffffc00

def z923 : W := mkw 0x0000248654000000 0x0061e00ffe000000

def z924 : W := mkw 0x029de06cc1ae01b0 0x01efe07fc1ce01f8

def z925 : W := mkw 0x01e23ffefc000000 0x0020007ffe000000

def z926 : W := mkw 0x63f024fffe1257bb 0xe1a0007ffe0003ff

def z927 : W := mkw 0x01e024de7c000000 0x0000000f3e000000

def z928 : W := mkw 0xa9c96dce56c930ed 0xf5916d8f01c933ff

def z929 : W := mkw 0x01effffefdac8800 0x0a7ffffffffecc00

def z930 : W := mkw 0xa826db30aacdb8ed 0xfffefff0ffcfffff

def z931 : W := mkw 0x2000000002001009 0xf5fe9270ffc933ff

def z932 : W := mkw 0xc4590c4b1171c346 0xf97f0c7f01f1c3c7

def z933 : W := mkw 0x000fdb0000c92000 0x1e5fff8001fffc00

def z934 : W := mkw 0xe45b18592373d75f 0xff9e007001ffffff

def z935 : W := mkw 0x000fdb00008c2800 0x1e5fff80003ffc00

def z936 : W := mkw 0x0290206dc01203b0 0x01fe007fc1c003f8

def z937 : W := mkw 0xa006921022c9304d 0xf5fe9270ffc933ff

def z938 : W := mkw 0x00021b0000000000 0x1e51ff80003ffc00

def z939 : W := mkw 0x01effffefdeda800 0x007ffffffffe0000

def z940 : W := mkw 0x6004a4a7d69a56bb 0xe1fe807fffc803ff

def z941 : W := mkw 0x8826b6b6fcc920e4 0x016fffffffc001c0

def z942 : W := mkw 0xc5b4e3a5cd71c346 0xf910e380cff1c3c7

def z943 : W := mkw 0x016f9ffabc000000 0x006f9ffffe000000

def z944 : W := mkw 0x0006920000000000 0x1e5fff80003ffc00

def z945 : W := mkw 0xec7024fffe1257ff 0xe1a0007ffe0003ff

def z946 : W := mkw 0x0000248654000000 0x0020e38ffe000000

def z947 : W := mkw 0x01ade7eedc000000 0x006ffffffe000000

def z948 : W := mkw 0x600000010212561b 0xfef01000303ffe3f

def z949 : W := mkw 0x01edefeedc000000 0x0061ff8ffe000000

def z950 : W := mkw 0xaa100001021213fd 0xe1800000000003ff

def z951 : W := mkw 0xa8269230aa8810ed 0xe1fe9270ffc803ff

def z952 : W := mkw 0x01a024a6dc000000 0x0020000ffe000000

def z953 : W := mkw 0x600024875612561b 0xf0f0100ffe01023f

def z954 : W := mkw 0x0000248654000000 0x00f1ff8ffe080238

def z955 : W := mkw 0x006b1e5a38000000 0x006f1e7f3e000000

def z956 : W := mkw 0x000dc00000000000 0x1e5fff80003ffc00

def z957 : W := mkw 0xa8269230aac930ed 0xfffe9270ffffffff

def z958 : W := mkw 0x600024a7d61256bb 0xe1a0007ffe0003ff

def z959 : W := mkw 0xa826d330aacd38ed 0xf5fe9270ffc933ff

def z960 : W := mkw 0xc44b1c5a3041c046 0xf97f1c7f31c1c3c7

def z961 : W := mkw 0xec10000103fbf7ff 0xff90000001ffffff

def z962 : W := mkw 0x4019044b11304302 0xe17f007f31f003c7

def z963 : W := mkw 0xc45b1f5b3171eb46 0xff7fffff31ffffc7

def z964 : W := mkw 0x0026b6b6fc000000 0x006e927ffe000000

def z965 : W := mkw 0x0000248655eda800 0x1e71ff8ffffffc00

def z966 : W := mkw 0x01efdb78a8000000 0x1e5ffff0003ffc00

def z967 : W := mkw 0x29a4e3a4ce8a34b9 0x0680e380ce0e3c38

def z968 : W := mkw 0x41effffefc004402 0x0a6ffffffe00cc00

def z969 : W := mkw 0x2824a2a4ce8a34b9 0x04808200ce083038

def z970 : W := mkw 0x01effffefc000000 0x002ee3fffe000000

def z971 : W := mkw 0x880fdb0001eda8e4 0x1f5fff8001fffdc0

def z972 : W := mkw 0x029de16dc1be0bb0 0x03ffe1ffc1fe0ff8

def z973 : W := mkw 0x01effffefc000000 0x000fefffce000000

def z974 : W := mkw 0x01ade0eccc000000 0x006fe07fce000000

def z975 : W := mkw 0x0009490001248800 0x1e116d80003ffc00

def z976 : W := mkw 0x000b180000000000 0x1e5fff80003ffc00

def z977 : W := mkw 0x03fffffefdac01a0 0x017ffffffffe01c0

def z978 : W := mkw 0xa8269b30aac930ed 0xf5fe9ff0ffc933ff

def z979 : W := mkw 0x03fffffefd240100 0x006ffffffe000000

def z980 : W := mkw 0x89effffefdeda8e4 0x016fffffffc001c0

def z981 : W := mkw 0xa826d230aacd30ed 0xf5fef270ffcf33ff

def z982 : W := mkw 0xe41b18010373d75f 0xffdfff8001ffffff

def z983 : W := mkw 0xc57b1cdb3d71c346 0xf97f1c7f3ff1c3c7

def z984 : W := mkw 0xc45b1cdb3571c346 0xf97f1fff3ff1c3c7

def z985 : W := mkw 0x00423c9674000000 0x0061ff8ffe000000

def z986 : W := mkw 0x85fffffefc000144 0x016ffffffe0001c0

def z987 : W := mkw 0xe9621f923e41744f 0xfe001f803e01fc07

def z988 : W := mkw 0x60000001029a56bb 0xff90000001ffffff

def z989 : W := mkw 0x01effffefd618000 0x006fffffffc00000

def z990 : W := mkw 0xa8269230aac930ed 0xfdff9e70fff9f3ff

def z991 : W := mkw 0x882fdb30a9eda8e4 0x1f7ffff0fffffdc0

def z992 : W := mkw 0x87fffffefded81e4 0x016fffffffc001c0

def z993 : W := mkw 0x01effffefc000000 0xf07ffffffe010207

def z994 : W := mkw 0x2210000103be17b9 0x0790000001fe3ff8

def z995 : W := mkw 0x0004820000882000 0x1e51ff80003ffc00

def z996 : W := mkw 0x01e024eedc000000 0x0000000fce000000

def z997 : W := mkw 0x029de06dc1be03b0 0x1fffe07fc1fffff8

def z998 : W := mkw 0x0019004901320310 0x01ff007f01fe03f8

def z999 : W := mkw 0x2284e024c28e14b9 0x0680e000c00e3c38

def z1000 : W := mkw 0xc45b1c5b3171eb46 0xff7f1c7f31f1ffc7

def z1001 : W := mkw 0x600dc00103be561b 0xfedfe00001fffe3f

def z1002 : W := mkw 0x01effffefc000000 0x002f6dfffe000000

def z1003 : W := mkw 0x01effffefd65a800 0x1e6ffffffe37fc00

def z1004 : W := mkw 0x4000040310104202 0xf97f1c7f31f1c3c7

def z1005 : W := mkw 0x604024df7612561b 0xe0a0007ffe00023f

def z1006 : W := mkw 0x0000248654000000 0x1871ff8ffe31c000

def z1007 : W := mkw 0x600004831612561b 0xfe900d80003ffe3f

def z1008 : W := mkw 0x016fdfda3c000000 0x006fffff3e000000

def z1009 : W := mkw 0xe9e024fffe1256ff 0xe1a0007ffe0003ff

def z1010 : W := mkw 0x20269230aa8810a9 0xf5fe9270ffc933ff

def z1011 : W := mkw 0x029de36dc1be2bb0 0x1fffffffc1fffff8

def z1012 : W := mkw 0x029dc06981be03b0 0x01ff007f01fe03f8

def z1013 : W := mkw 0xe4421c123241d44f 0xfe001c003001fc07

def z1014 : W := mkw 0x2210000103be13b9 0xf590000001ff33ff

def z1015 : W := mkw 0x845fdb5821eda944 0xff7ffff031ffffc7

def z1016 : W := mkw 0x01effffefc882000 0x046ffffffe083000

def z1017 : W := mkw 0x029de06dc1be03b0 0x019f607f01fe03f8

def z1018 : W := mkw 0x01cdedeed4000000 0x006ffffffe000000

def z1019 : W := mkw 0x008de06cc1ac00a0 0x01ffe07fc1fe03f8

def z1020 : W := mkw 0x002fdb30a9eda8a0 0x1ffffff0fffffff8

def z1021 : W := mkw 0x81effffefdeda844 0xff7fffffffffffc7

def z1022 : W := mkw 0x00190069813003a0 0x01ff007fc1f003f8

def z1023 : W := mkw 0x03ffdb78a9eda9a0 0x1f5ffff001fffdc0

def z1024 : W := mkw 0x000fdb0001618000 0x1e5fff8001fffc00

def z1025 : W := mkw 0xa8200030aa0010ed 0xe1fe0070ffc003ff

def z1026 : W := mkw 0x000000000041a800 0x1e51ff80003ffc00

def z1027 : W := mkw 0x000fdb0001eda800 0x1e7fff80fffffc00

def z1028 : W := mkw 0x000fdb0001248800 0x1e5fff80003ffc00

def z1029 : W := mkw 0x00a0207ce8000000 0x0020007ffe000000

def z1030 : W := mkw 0xa9a6d330aac930ed 0xf5fe9270ffc933ff

def z1031 : W := mkw 0x021d806981be03b0 0x01ff807fc1fe03f8

def z1032 : W := mkw 0x0000248654000000 0x00611c0ffe000000

def z1033 : W := mkw 0xec1000010371f34f 0xfd10000001f1f3c7

def z1034 : W := mkw 0xc45b1c5b3171c346 0xf9ff9c7ff1f9c3ff

def z1035 : W := mkw 0x0294a06dc1be03b0 0x01fe807fc1fe03f8

def z1036 : W := mkw 0x01a6f7b6fc000000 0x006ffffffe000000

def z1037 : W := mkw 0x03b4e3a5cdbe03b0 0x0190e380cffe03f8

def z1038 : W := mkw 0x01e6ffb6fc000000 0x0061ff8ffe000000

def z1039 : W := mkw 0x029de06dc09a03b0 0x01ffe07fc1c803f8

def z1040 : W := mkw 0x01effffefd208000 0x086ffffffe30c000

def z1041 : W := mkw 0x882fdb30a9eda8e4 0x1ffffff0c1fffff8

def z1042 : W := mkw 0x016b1fda3c000000 0x00011f8f3e000000

def z1043 : W := mkw 0x641000010332d71b 0xfe900000003ffe3f

def z1044 : W := mkw 0x801b185921718344 0xf97f1c7f31f1c3c7

def z1045 : W := mkw 0x03e024fefc0200b0 0x00a0007ffe000038

def z1046 : W := mkw 0x01ede4fefc000000 0x006ffffffe000000

def z1047 : W := mkw 0x429de06dc1be47b2 0x0bffe07fc1fecff8

def z1048 : W := mkw 0x0000000001ac0000 0x1e51ff8001fffc00

def z1049 : W := mkw 0xe41024875612575f 0xe1a0000ffe0003ff

def z1050 : W := mkw 0xe806920102db76ff 0xffdfff8001ffffff

def z1051 : W := mkw 0x0000248654000000 0x00201f8ffe000000

def z1052 : W := mkw 0x01eff6fefc000000 0x006ff27ffe000000

def z1053 : W := mkw 0x002f9278a8000000 0x006f927ffe000000

def z1054 : W := mkw 0x0024a6a6dc000000 0x0061ff8ffe000000

def z1055 : W := mkw 0x85fb3cfefd618144 0x012e007fffc001c0

def z1056 : W := mkw 0x0066967ab8000000 0x006e927ffe000000

def z1057 : W := mkw 0x0180658654000000 0x0061ff8ffe000000

def z1058 : W := mkw 0x600024875612561b 0xfe81ff8ffe3ffc3f

def z1059 : W := mkw 0x01affbeccc000000 0x006fffffce000000

def z1060 : W := mkw 0x00148069809803a0 0x01fe807fc1c803f8

def z1061 : W := mkw 0x008024eed4000000 0x0020007ffe000000

def z1062 : W := mkw 0xc45b5f5b3175eb46 0xff7f7fff31f7ffc7

def z1063 : W := mkw 0x01e964fefc000000 0x0021607ffe000000

def z1064 : W := mkw 0x004b3cde75618000 0x1e7ffffffffffc00

def z1065 : W := mkw 0x001fdb4801eda900 0x1f5ffff001fffdc0

def z1066 : W := mkw 0x0060047ab8000000 0x0020007ffe000000

def z1067 : W := mkw 0xe41000010373d75f 0xf990000001f1c3ff

def z1068 : W := mkw 0x01effffefc020010 0x00effffffe0e0038

def z1069 : W := mkw 0xe8000001021256ff 0xe1800000000003ff

def z1070 : W := mkw 0x008fdb6881eda800 0x1e5ffff001fffc00

def z1071 : W := mkw 0x0004a4a6d48800a0 0x01ffffffffc803f8

def z1072 : W := mkw 0x600000010210520b 0xfc9000000039f23f

def z1073 : W := mkw 0x029deb6dc1beabb0 0x0fffefffc1fefff8

def z1074 : W := mkw 0xa9621f923e41b84d 0xfe001f803e01fc07

def z1075 : W := mkw 0x01ede4fefdac0000 0x007fe07ffffe0000

def z1076 : W := mkw 0x01623f967c41a800 0x1e71ff8ffe3ffc00

def z1077 : W := mkw 0x01edeffefc000000 0x0021effffe000000

def z1078 : W := mkw 0x01effffefc880000 0x007fffffffc80000

def z1079 : W := mkw 0x008de4eed4000000 0x006fe07ffe000000

def z1080 : W := mkw 0x8002349674410044 0xf17fffffffc103c7

def z1081 : W := mkw 0x845b1c5a31618144 0xf17f1c7f31c103c7

def z1082 : W := mkw 0x01e024fefc000000 0x0020e3fffe000000

def z1083 : W := mkw 0x02923b6dc053abb0 0x1fa01fffc001fff8

def z1084 : W := mkw 0x2aa4e024ca8e10b9 0x0080e000ce0e0038

def z1085 : W := mkw 0x81effffefcc900e4 0xf1ffffffffc903ff

def z1086 : W := mkw 0x01e6fffefc000000 0x0020fffffe000000

def z1087 : W := mkw 0x0294a06dc09a03b0 0x01ffe07fc1fe03f8

def z1088 : W := mkw 0x01affbeccdeda800 0x1e7fffffcffffc00

def z1089 : W := mkw 0xe00024977612565f 0xe1a0007ffe0003ff

def z1090 : W := mkw 0xa8269230aac930ed 0xe1ee9270ffc003ff

def z1091 : W := mkw 0xc45b1c5b3171c346 0xf17e107f31c103c7

def z1092 : W := mkw 0x600000010212561b 0xfe0000000037fc07

def z1093 : W := mkw 0x0000000000000000 0x1e017f800037fc00

def z1094 : W := mkw 0x0000040210000000 0x00619e0ffe000000

def z1095 : W := mkw 0x0004a025c09a02b0 0x01fe807fc1c803f8

def z1096 : W := mkw 0x029de36dc1be2bb0 0x01ffe07fc1fe03f8

def z1097 : W := mkw 0x01eb3ffefc000000 0x006f1ffffe000000

def z1098 : W := mkw 0x01cfdb4801eda800 0x1e5fff8001fffc00

def z1099 : W := mkw 0x000dcb0001aca800 0x1e51ff80003ffc00

def z1100 : W := mkw 0x602024b7fe12561b 0xe0a0007ffe00023f

def z1101 : W := mkw 0xc5effffefdede846 0xfe7ffffffffffc07

def z1102 : W := mkw 0x029de06dc1be03b0 0x07ffe3ffc1fe3ff8

def z1103 : W := mkw 0xaa10000103be13fd 0xe190000001fe03ff

def z1104 : W := mkw 0x029de96dc1be03b0 0x01ffedffc1fe03f8

def z1105 : W := mkw 0xa826d330aac930ed 0xf5fef3f0ffc933ff

def z1106 : W := mkw 0x600fff8757fffe1b 0xe0ae000fffc0023f

def z1107 : W := mkw 0xe41000010212575f 0xff900000003fffff

def z1108 : W := mkw 0x01edefeeddaca800 0x0e01ef8fce3efc00

def z1109 : W := mkw 0x81effffefd618044 0xf97ffffffff1c3c7

def z1110 : W := mkw 0x0299604d41be03b0 0x01ff607f01fe03f8

def z1111 : W := mkw 0x41effffefc004002 0xf86ffffffe01c007

def z1112 : W := mkw 0x0004c000008c0000 0x1e51ff80003ffc00

def z1113 : W := mkw 0xc5e23cfefc41c046 0xf8201c7ffe01c007

def z1114 : W := mkw 0x03fffffefdeda9a0 0x1f7ffffffffffdc0

def z1115 : W := mkw 0x01effffefd618000 0x1e7ffffffffffc00

def z1116 : W := mkw 0x01effffefd240000 0x006ffffffe360000

def z1117 : W := mkw 0x2284e3a4c68e3cb9 0x0680e380ce0e3c38

def z1118 : W := mkw 0x882fdb1029eda844 0x1e5fff8001fffc00

def z1119 : W := mkw 0x45effffefc00c002 0x086ffffffe00c000

def z1120 : W := mkw 0x6006920102db761b 0xfede920001fffe3f

def z1121 : W := mkw 0x008de0ecc4000000 0x006fe3ffce000000

def z1122 : W := mkw 0x01effffefd248800 0x006ffffffe000000

def z1123 : W := mkw 0x0284e4a6d48e00b0 0x00e1ff8ffe0e0038

def z1124 : W := mkw 0x009de06dc1320310 0x01ffe07fc1fe03f8

def z1125 : W := mkw 0x000924ce54000000 0x006ffffffe000000

def z1126 : W := mkw 0xc57b1fdb3d71eb46 0xff7f1fff3ff1ffc7

def z1127 : W := mkw 0xa8269230aac930ed 0xf7fef3f0ffcf3fff

def z1128 : W := mkw 0x006f9e7ab9e9a000 0x1c7f9e7ffff9f000

def z1129 : W := mkw 0x0219204d41be03b0 0x01ffe07fc1fe03f8

def z1130 : W := mkw 0x600004031212561b 0xfe901c00303ffe3f

def z1131 : W := mkw 0x01c96dce54000000 0x0001ef8fce000000

def z1132 : W := mkw 0x03f024fefc0001a0 0x0120007ffe0001c0

def z1133 : W := mkw 0x600000010212561b 0xfed09200003ffe3f

def z1134 : W := mkw 0x01e024fefc000000 0x00216dfffe000000

def z1135 : W := mkw 0x00094b000124a800 0x0e016f800036fc00

def z1136 : W := mkw 0x000f9a0001e9a000 0x1e5fff8001fffc00

def z1137 : W := mkw 0x401b1c4b1171c302 0xf97f1c7f31f1c3c7

def z1138 : W := mkw 0x0000248654000000 0x1e61ff8ffe01fc00

def z1139 : W := mkw 0xe5621f923e41d44f 0xfe001f803e01fc07

def z1140 : W := mkw 0x03effffefc8c00a0 0x006ffffffe000000

def z1141 : W := mkw 0x01e23fde7c000000 0x00001f8f3e000000

def z1142 : W := mkw 0x000b3c8655618000 0x187fff8ffff1c000

def z1143 : W := mkw 0xc45b5d5b3175cb46 0xf97f1c7f31f1c3c7

def z1144 : W := mkw 0x01effffefc0000a0 0x01effffffe0003f8

def z1145 : W := mkw 0x004fffde75eda800 0x1e7ffffffffffc00

def z1146 : W := mkw 0xc45b1c5b3171c346 0xe92f0c7f31f0c3c7

def z1147 : W := mkw 0x029dc06881ac01a0 0x1f5ffff001fffdc0

def z1148 : W := mkw 0x0019004901b803a0 0x01ff007f01f803f8

def z1149 : W := mkw 0x03effffefdefa8b0 0x1efffffffffffc38

def z1150 : W := mkw 0x68000001029a76bb 0xfe900000003ffe3f

def z1151 : W := mkw 0x01c96dce54000000 0x00216d8ffe000000

def z1152 : W := mkw 0x001dc06981bc03a0 0x01ffe07fc1fe03f8

def z1153 : W := mkw 0x62102487561257bb 0xe1a0000ffe0003ff

def z1154 : W := mkw 0xc65b1c5b3177c356 0xf97f1c7f31f7c3c7

def z1155 : W := mkw 0x00a6b27ce8000000 0x006e927ffe000000

def z1156 : W := mkw 0x6004c301029e7e1b 0xfe90e380003ffe3f

def z1157 : W := mkw 0x0009080001208000 0x1e51ff80003ffc00

def z1158 : W := mkw 0x89effffefc0000e4 0x016ffffffe0001c0

def z1159 : W := mkw 0x01eb7ffefc000000 0x00217ffffe000000

def z1160 : W := mkw 0x01effffefdeda800 0x0a6ffffffff6cc00

def z1161 : W := mkw 0xe41000010371d34f 0xfd90000001f9f3ff

def z1162 : W := mkw 0x01a4e7a6dc000000 0x0001ef8fce000000

def z1163 : W := mkw 0x03bde3edcdbe2bb0 0x07ffe3ffcffe3ff8

def z1164 : W := mkw 0x89effffefcc920e4 0x157fffffffc931c0

def z1165 : W := mkw 0x0000090000008800 0x1e51ff80003ffc00

def z1166 : W := mkw 0x029de06dc1be03b0 0x01ffffffc1fe03f8

def z1167 : W := mkw 0x01aff3fcec000000 0x006ff3fffe000000

def z1168 : W := mkw 0x0019004901300300 0x01ff807fc1f803f8

def z1169 : W := mkw 0x61effffffe12561b 0xe0ae007ffe00023f

def z1170 : W := mkw 0x01e6f7fefc000000 0x006ef3fffe000000

def z1171 : W := mkw 0x85fffffefd618144 0xf17fffffffc103c7

def z1172 : W := mkw 0xa8269230aacd38ed 0xf7fe9270ffcf3fff

def z1173 : W := mkw 0x0004c300008c2800 0x0e01ef80003efc00

def z1174 : W := mkw 0xc45b5d5b3171c346 0xf97f7dff31f1c3c7

def z1175 : W := mkw 0x01effffefdeda8a0 0x1ffffffffffffff8

def z1176 : W := mkw 0x03effffefc0200b0 0x00effffffe000038

def z1177 : W := mkw 0x01effffefc000000 0x0a6ffffffe36cc00

def z1178 : W := mkw 0x01effffefded2000 0x147fffffffff3000

def z1179 : W := mkw 0x600fdb010212561b 0xfedfff80003ffe3f

def z1180 : W := mkw 0x600000010212561b 0xfed1e000003ffe3f

def z1181 : W := mkw 0x008fffeed4000000 0x006ffffffe000000

def z1182 : W := mkw 0xe44024977612565f 0xe0a0000ffe00023f

def z1183 : W := mkw 0xc45b1d5b3171cb46 0xfb7f1dff31f1cfc7

def z1184 : W := mkw 0xa802101022c930ed 0xf5fe9270ffc933ff

def z1185 : W := mkw 0xc459045b31304346 0xe12e007f31c003c7

def z1186 : W := mkw 0x01e065fefc000000 0x002061fffe000000

def z1187 : W := mkw 0x01effffefdac0000 0x006fffffffc00000

def z1188 : W := mkw 0x429de06dc1be43b2 0xf9ffe07fc1ffc3ff

def z1189 : W := mkw 0x004fdb5821eda800 0x1e5ffff001fffc00

def z1190 : W := mkw 0x01eb7fde7c000000 0x006f7fff3e000000

def z1191 : W := mkw 0x029de4eed5ac01a0 0x016fffffffc001c0

def z1192 : W := mkw 0x0009490001248800 0x1e017f800037fc00

def z1193 : W := mkw 0x01edefeedc000000 0x006fefffce000000

def z1194 : W := mkw 0x016004da3c000000 0x0020007f3e000000

def z1195 : W := mkw 0x029de0edc5be03b0 0x01ffe3ffcffe03f8

def z1196 : W := mkw 0x008fffeed5eda800 0x1e7ffffffffffc00

def z1197 : W := mkw 0x00aff6fefc000000 0x006ffffffe000000

def z1198 : W := mkw 0xc01b145b31714346 0xf97f1c7f31f1c3c7

def z1199 : W := mkw 0xc45b1c5b3171c346 0xf90f1c7f31f1c1c7

def z1200 : W := mkw 0x01e4e7fefc000000 0x0061fffffe000000

def z1201 : W := mkw 0xc45b1c5b3171c346 0xf97fffff31f1c3c7

def z1202 : W := mkw 0x02bde26dc9be03b0 0x01ffe27fcffe03f8

def z1203 : W := mkw 0x0000030000002800 0x1e51ff80003ffc00

def z1204 : W := mkw 0x000fdb1021eda800 0x1e7ffff031fffc00

def z1205 : W := mkw 0x802fdb30a9eda844 0xff7ffff0ffffffc7

def z1206 : W := mkw 0x01e4a4fefc000000 0x006e807ffe000000

def z1207 : W := mkw 0x8bfffffefded21e4 0x016fffffffc001c0

def z1208 : W := mkw 0x008024eed4000000 0x0061fffffe000000

def z1209 : W := mkw 0x2a84e024c28e30b9 0x0480e000c00e3038

def z1210 : W := mkw 0x0019004901300300 0xf17f107f31f103c7

def z1211 : W := mkw 0x6210000103ffffbb 0xff90000001ffffff

def z1212 : W := mkw 0x45d96dcf5532c712 0x0a016d8f0036cc00

def z1213 : W := mkw 0x44590c4b1130c302 0xf97f1c7f31f1c3c7

def z1214 : W := mkw 0x01effffefc8c0000 0x006ffffffe0e0000

def z1215 : W := mkw 0x0000248654000000 0x0a61ff8ffe36cc00

def z1216 : W := mkw 0x008964ce54000000 0x0061ff8ffe000000

def z1217 : W := mkw 0x0000000000000000 0x0e01ef80003efc00

def z1218 : W := mkw 0xec1000010371d3ef 0xf990000001f1c3ff

def z1219 : W := mkw 0xeab024fffe1257ff 0xe1a0007ffe0003ff

def z1220 : W := mkw 0x01cfffce54000000 0x006fff8ffe000000

def z1221 : W := mkw 0x600000010212561b 0xe6800000000e3e3f

def z1222 : W := mkw 0x01effffefde9a000 0x1c7ffffffff9f000

def z1223 : W := mkw 0xa9669b30aac930ed 0xf5fe9270ffc933ff

def z1224 : W := mkw 0x01effffefd248800 0x1e7ffffffe3ffc00

def z1225 : W := mkw 0x0000200540120210 0x01ffe07fc1fe03f8

def z1226 : W := mkw 0x2aa4e2a4ce8e34b9 0x0680e380ce0e3c38

def z1227 : W := mkw 0xaabb725d6b77335d 0xf401720f3e373007

def z1228 : W := mkw 0xe4421c923641d44f 0xf8001c003e01c007

def z1229 : W := mkw 0xe8002487561256ff 0xe1a0000ffe0003ff

def z1230 : W := mkw 0x0000248654020010 0x00e1ff8ffe0e0038

def z1231 : W := mkw 0x001da06dc1ba03b0 0x01ffe07fc1fe03f8

def z1232 : W := mkw 0x600024875612561b 0xe080000f0000023f

def z1233 : W := mkw 0x01afdb2089eda800 0x1e5fff8001fffc00

def z1234 : W := mkw 0xc45b1f5b3171eb46 0xf97f1c7f31f1c3c7

def z1235 : W := mkw 0x01effffefc000000 0x000f7fff3e000000

def z1236 : W := mkw 0x01e6b6fefc000000 0x006ffffffe000000

def z1237 : W := mkw 0x004fffde74000000 0x006ffffffe000000

def z1238 : W := mkw 0x845b3cde75618144 0x016fffffffc001c0

def z1239 : W := mkw 0x01cfffce55eda800 0x1e7fff8ffffffc00

def z1240 : W := mkw 0x804b1c5a31618044 0xf97f1c7f31f1c3c7

def z1241 : W := mkw 0x01c96dce55248800 0x1e71ff8ffe3ffc00

def z1242 : W := mkw 0x01effffefc002800 0x066ffffffe003c00

def z1243 : W := mkw 0x800fdb1021eda844 0x1f5ffff001fffdc0

def z1244 : W := mkw 0xa8621e123a41304d 0xf4001e003e013007

def z1245 : W := mkw 0xcc7b1e5b3971e346 0xf97f1c7f31f1c3c7

def z1246 : W := mkw 0xc4521c5b3051c346 0xf97e1c7f31c1c3c7

def z1247 : W := mkw 0xc45b1c5b30514346 0xf17f1c7f31c103c7

def z1248 : W := mkw 0xc45b1c5b3173c356 0xf9ff1c7f31ffc3ff

def z1249 : W := mkw 0x000dc90001eda800 0x1e5fed8001fffc00

def z1250 : W := mkw 0x029da06dc1ba03b0 0x01ff807fc1f803f8

def z1251 : W := mkw 0x00069b0000c9a800 0x1e5fff8001fffc00

def z1252 : W := mkw 0x01c96dce54000000 0x00017f8f3e000000

def z1253 : W := mkw 0x01c024ce54000000 0x0061ff8ffe000000

def z1254 : W := mkw 0xc55b1ddb3571c346 0xf97f1dff31f1c3c7

def z1255 : W := mkw 0xa82216923e41304d 0xf4001f803e013007

def z1256 : W := mkw 0x401924cf55324712 0x0a016d8f0036cc00

def z1257 : W := mkw 0xa810000103f933ed 0xf590000001f933ff

def z1258 : W := mkw 0x000de48655ac0000 0x007fff8ffffe0000

def z1259 : W := mkw 0xa8248030aa8810ed 0xf5fe9270ffc933ff

def z1260 : W := mkw 0x01effcfefc000000 0x006ffc7ffe000000

def z1261 : W := mkw 0xec621c123a41d04f 0xf8001c003e01c007

def z1262 : W := mkw 0xa96216923e41304d 0xf40012003e013007

def z1263 : W := mkw 0x002fdb2089eda800 0x1e5fff80cffffc00

def z1264 : W := mkw 0x0abde26dc9be23b0 0x01ffe07fc1fe03f8

def z1265 : W := mkw 0x03fffffefdeda9a0 0x016fffffffc001c0

def z1266 : W := mkw 0x008de06cc0000000 0x006ff27ffe000000

def z1267 : W := mkw 0x600000010212561b 0xfed11c00003ffe3f

def z1268 : W := mkw 0x600000010212561b 0xea8000000036ce3f

def z1269 : W := mkw 0x029de06dc1be03b0 0x01ff007fc1f003f8

def z1270 : W := mkw 0x0000048214000000 0x00611f8f3e000000

def z1271 : W := mkw 0x01ede7fefc000000 0x006fe3fffe000000

def z1272 : W := mkw 0xa8269330aac938ed 0xf7fe93f0ffc93fff

def z1273 : W := mkw 0x03effffefdae00b0 0x00fffffffffe0038

def z1274 : W := mkw 0x608024efd612561b 0xe0a0007ffe00023f

def z1275 : W := mkw 0x000fd20001ed2000 0x1e5fff8001fffc00

def z1276 : W := mkw 0x082fdb2089eda8a0 0x1e5fff8001fffc00

def z1277 : W := mkw 0x004024de74000000 0x0061fffffe000000

def z1278 : W := mkw 0xe8000001021256ff 0xff900000003fffff

def z1279 : W := mkw 0xa8269a30aac9b0ed 0xfdfe9e70ffc9f3ff

def z1280 : W := mkw 0x000fdb0001eda800 0x1e0f7f8001f7fc00

def z1281 : W := mkw 0x000fdb0001eda800 0x0e0fef8001fefc00

def z1282 : W := mkw 0x029de06dc1be03b0 0x01fff27ffffe03f8

def z1283 : W := mkw 0x4000248654004402 0x0a61ff8ffe00cc00

def z1284 : W := mkw 0x01e4e7fefc8c2800 0x0620e3fffe0e3c00

def z1285 : W := mkw 0x01e96fce5c000000 0x00016f8f0e000000

def z1286 : W := mkw 0x029de26dc1be23b0 0x05ffe27fc1fe33f8

def z1287 : W := mkw 0x01effffefdeda800 0x147fffffffc93000

def z1288 : W := mkw 0x021fdb0001eda9a0 0x1f5fff8001fffdc0

def z1289 : W := mkw 0x01effffefc000000 0x006fe07ffe000000

def z1290 : W := mkw 0xa8269230aac930ed 0xe5ae8270ffc833ff

def z1291 : W := mkw 0x029de06dc13203b0 0x01ffe07fc1f003f8

def z1292 : W := mkw 0xc45b1c5b3171c346 0xf91f0c7f01f1c3c7

def z1293 : W := mkw 0x01ede4fefc000000 0x002e007ffe000000

def z1294 : W := mkw 0xc459045b31304346 0xf97f1c7f31f1c3c7

def z1295 : W := mkw 0x6026b6b7fe12561b 0xe0ee927ffe00023f

def z1296 : W := mkw 0x0009400001240000 0x1e51ff80003ffc00

def z1297 : W := mkw 0x00ade26cc8000000 0x006fe27fce000000

def z1298 : W := mkw 0x601000010332571b 0xff90000001ffffff

def z1299 : W := mkw 0x01effffefc000000 0x147ffffffe093000

def z1300 : W := mkw 0x00096d8655248800 0x0a61ff8ffe36cc00

def z1301 : W := mkw 0xa0269230aa41104d 0xf5fe9270ffc933ff

def z1302 : W := mkw 0x4000248654004002 0xf861ff8ffe01c007

def z1303 : W := mkw 0x000fdb0001eda8a0 0x1fdfff8001fffff8

def z1304 : W := mkw 0x0009490001248800 0x0e01ef80003efc00

def z1305 : W := mkw 0x0000410000040800 0x1e51ff80003ffc00

def z1306 : W := mkw 0x600000010253fe1b 0xfe900000003ffe3f

def z1307 : W := mkw 0x016b3fde7c000000 0x006ffffffe000000

def z1308 : W := mkw 0xee10000103fff3ff 0xfd90000001fff3ff

def z1309 : W := mkw 0xe8221f923e41fc4f 0xfe001f803e01fc07

def z1310 : W := mkw 0x600000010336de1b 0xfe900000003ffe3f

def z1311 : W := mkw 0x0002349674000000 0x006ffffffe000000

def z1312 : W := mkw 0x01effffefd61a800 0x1e7ffffffff1fc00

def z1313 : W := mkw 0x01effffefc000000 0x002e1ffffe000000

def z1314 : W := mkw 0x81e024fefc000044 0xe120007ffe0003c7

def z1315 : W := mkw 0xa8221230aa4130ed 0xf5fe1270ffc133ff

def z1316 : W := mkw 0x01effffefcc920a0 0x15ffffffffc933f8

def z1317 : W := mkw 0xc45b1c5b3171c346 0xff7f1fff31f1ffc7

def z1318 : W := mkw 0xe82216923e41744f 0xf40012003e013007

def z1319 : W := mkw 0x81e234fefc410044 0xf17e107fffc103c7

def z1320 : W := mkw 0x01effffefcc92000 0x1e7ffffffffffc00

def z1321 : W := mkw 0x29a4a2a4ce8830a9 0x04808200ce083038

def z1322 : W := mkw 0x028de06cc08e00b0 0x01ffe07fc1ce03f8

def z1323 : W := mkw 0x000b5b0001eda800 0x1e117f8001fffc00

def z1324 : W := mkw 0x01effffefc020410 0x026ffffffe060c00

def z1325 : W := mkw 0x0000248654000000 0x00017f8f3e000000

def z1326 : W := mkw 0x0000248654020410 0x0261ff8ffe060c00

def z1327 : W := mkw 0x0000248654000000 0xf071ff8ffe010207

def z1328 : W := mkw 0x2824e3a4ce8e3cb9 0x0680e380ce0e3c38

def z1329 : W := mkw 0xc41b18490171c346 0xf97f1c7f01f1c3c7

def z1330 : W := mkw 0x006b1c7ab8000000 0x006f1c7ffe000000

def z1331 : W := mkw 0x86dfdb78a1eda9e4 0x1f5ffff001fffdc0

def z1332 : W := mkw 0x01fffffefd200100 0x016fffffffc001c0

def z1333 : W := mkw 0x0019204d41320310 0x01ff007fc1f003f8

def z1334 : W := mkw 0x85fffffefd618144 0x197ffffffff1c1c0

def z1335 : W := mkw 0x8019005921300344 0xe17f007f31f003c7

def z1336 : W := mkw 0x0002100000410000 0x1e5fff8001fffc00

def z1337 : W := mkw 0x2aa4a224ca8a30b9 0x04808200ce083038

def z1338 : W := mkw 0x01a4e7a6dc000000 0x0020e38ffe000000

def z1339 : W := mkw 0x016fdb1029eda800 0x1e5fff8001fffc00

def z1340 : W := mkw 0x800fdb0001eda844 0xff5fff8001ffffc7

def z1341 : W := mkw 0x01ade3eccdac2800 0x067fe3ffcffe3c00

def z1342 : W := mkw 0xc5effffefc004046 0xe06ffffffe000007

def z1343 : W := mkw 0xa00210102241104d 0xf1fe1070ffc103ff

def z1344 : W := mkw 0xc45b1c5b3171c346 0xe16f1c7f31c003c7

def z1345 : W := mkw 0xc5db5d5b3171c346 0xf97f1c7f31f1c3c7

def z1346 : W := mkw 0xe41fdb0103ffff5f 0xffdfff8001ffffff

def z1347 : W := mkw 0xa8269230aac930ed 0xf5fff270ffff33ff

def z1348 : W := mkw 0x0004a024c08800a0 0x01ffe07fc1c803f8

def z1349 : W := mkw 0x01621f923c000000 0x00611f8f3e000000

def z1350 : W := mkw 0x01a020eccc000000 0x0020007fce000000

def z1351 : W := mkw 0x600004031210520b 0xfef1ff8ffe3ffe3f

def z1352 : W := mkw 0x000fd80001ed8000 0x1e5fff8001fffc00

def z1353 : W := mkw 0xc00b1c133171c246 0xf97f1c7f31f1c3c7

def z1354 : W := mkw 0x01e4a4fefc8800a0 0x01fe807fffc803f8

def z1355 : W := mkw 0xa804802082c930ed 0xf5fe9270ffc933ff

def z1356 : W := mkw 0x01e6b6fefcc92000 0x147e927fffc93000

def z1357 : W := mkw 0x01ededfefc000000 0x006fedfffe000000

def z1358 : W := mkw 0x03fffffefc0001a0 0x016ffffffe0001c0

def z1359 : W := mkw 0xc452145b30514346 0xe12e007f31c003c7

def z1360 : W := mkw 0x01effffefc008800 0x0a6ffffffe00cc00

def z1361 : W := mkw 0x0000248654000000 0x0060920ffe000000

def z1362 : W := mkw 0x23a4e3a4ce8e14b9 0x0680e380ce0e3c38

def z1363 : W := mkw 0xec421c123241f04f 0xfc001c003001f007

def z1364 : W := mkw 0x000fdb2081eda8a0 0x1edfff80c1fffc38

def z1365 : W := mkw 0x62100001021257bb 0xff900000003fffff

def z1366 : W := mkw 0xec1f9a0103f9f3ef 0xfddf9e0001f9f3ff

def z1367 : W := mkw 0x01effffefc41a800 0x006ffffffe000000

def z1368 : W := mkw 0x616024977e12561b 0xe0a0000ffe00023f

def z1369 : W := mkw 0x000b5b000165a800 0x1e5f7f8001f7fc00

def z1370 : W := mkw 0x621dc00103be57bb 0xffdfff8001ffffff

def z1371 : W := mkw 0x008de06dc09a02b0 0x01ffe07fc1fe03f8

def z1372 : W := mkw 0xc45b1cdb3571c746 0xfb7f1dff31f1cfc7

def z1373 : W := mkw 0x60000001029e7e1b 0xfe900000003ffe3f

def z1374 : W := mkw 0x0294a06dc09a03b0 0x01ae007fc1c003f8

def z1375 : W := mkw 0xa800000102db32fd 0xf590000001ff33ff

def z1376 : W := mkw 0xc5effffefc41c046 0xf97fffffffc1c3c7

def z1377 : W := mkw 0x029de06dc1be03b0 0x01aee07fc1ce03f8

def z1378 : W := mkw 0x81effffefc410044 0xf06ffffffe010007

def z1379 : W := mkw 0x882fdb30a9eda8e4 0xff7ffff031ffffc7

def z1380 : W := mkw 0xec621f123a41f84f 0xfe001f803e01fc07

def z1381 : W := mkw 0x02369231a9be03b0 0x01fe9270fffe03f8

def z1382 : W := mkw 0x600000010210560b 0xfe1000000031fe07

def z1383 : W := mkw 0x01e6b6fefc000000 0x002e007ffe000000

def z1384 : W := mkw 0x89effffefcc920e4 0xf17fffffffc103c7

def z1385 : W := mkw 0x0299206dc13203b0 0x01ffe07fc1fe03f8

def z1386 : W := mkw 0x00048021809802a0 0x01ff807fc1f803f8

def z1387 : W := mkw 0xc002141330514246 0xf17e107f31c103c7

def z1388 : W := mkw 0x000fdb0001eda800 0x1f7ffff001ffffc0

def z1389 : W := mkw 0xa8248030aac930ed 0xf5fe8070ffc933ff

def z1390 : W := mkw 0x01ade3eccc000000 0x0001e38fce000000

def z1391 : W := mkw 0x01621fda3c000000 0x00201fff3e000000

def z1392 : W := mkw 0xe80000010253765f 0xfe900000003ffe3f

def z1393 : W := mkw 0x01e4e7eedc000000 0x0000e38fce000000

def z1394 : W := mkw 0x00cffcfef4000000 0x006ffffffe000000

def z1395 : W := mkw 0x029de36dc1be03b0 0x01ffe3ffc1fe03f8

def z1396 : W := mkw 0x0000000000c92000 0x1e51ff8001fffc00

def z1397 : W := mkw 0x06dde86dc1be83b0 0x01ffe07fc1fe03f8

def z1398 : W := mkw 0x00000000008c2800 0x1e51ff80003ffc00

def z1399 : W := mkw 0x01effffefc8c2800 0x1e7ffffffe3ffc00

def z1400 : W := mkw 0xe82216123a41704f 0xfc001e003e01f007

def z1401 : W := mkw 0x00aff27ce9ed2000 0x147ff27fffff3000

def z1402 : W := mkw 0x01e024fefc000000 0x0061e07ffe000000

def z1403 : W := mkw 0x01effffefded8000 0x187fffffffffc000

def z1404 : W := mkw 0x0006d30000cd2800 0x1e5fff8001fffc00

def z1405 : W := mkw 0xec10000102d973ef 0xf590000001c933ff

def z1406 : W := mkw 0x60048021829a56bb 0xfffe8070c1ffffff

def z1407 : W := mkw 0xa8221030aa4110ed 0xf5fe9270ffc933ff

def z1408 : W := mkw 0x85ffdb78a9eda944 0x1f5ffff001fffdc0

def z1409 : W := mkw 0xec1fdb0103fdfbef 0xffdfff8001ffffff

def z1410 : W := mkw 0xc45b1c5a3161c146 0xf96f1c7f31c1c1c7

def z1411 : W := mkw 0xc459045b3171c346 0xf97f007f31f1c3c7

def z1412 : W := mkw 0x028fdb2081eda8a0 0x1e5fff8001fffc00

def z1413 : W := mkw 0x01e024fefc000000 0x00201ffffe000000

def z1414 : W := mkw 0x01effffefcc92000 0x006fffffffc00000

def z1415 : W := mkw 0x600949010336de1b 0xfe916d80003ffe3f

def z1416 : W := mkw 0x8c7fdb78a9eda9e4 0x1f5ffff001fffdc0

def z1417 : W := mkw 0x01e96dfefc000000 0x0061fffffe000000

def z1418 : W := mkw 0x01effffefc040800 0x026ffffffe060c00

def z1419 : W := mkw 0x01e024fefc0000a0 0x01a0007ffe0003f8

def z1420 : W := mkw 0x029de06dc1be03b0 0x19fffc7fc1ffc3f8

def z1421 : W := mkw 0x629de4efd7be57bb 0xe1ae007fffc003ff

def z1422 : W := mkw 0x01eb7dfefc000000 0x006f7dfffe000000

def z1423 : W := mkw 0x01effffefc000000 0x017fffffffc003c0

def z1424 : W := mkw 0x600024875612561b 0xffffffffffffffff

def z1425 : W := mkw 0xc45b1c5b3171c346 0xf92e1c7f31c1c3c7

def z1426 : W := mkw 0x029fdb6881eda9a0 0x1ffffff0c1fffff8

def z1427 : W := mkw 0x002fdb30a9eda800 0x1e5ffff001fffc00

def z1428 : W := mkw 0xa8269230aa4110ed 0xf1fe9270ffc103ff

def z1429 : W := mkw 0xe800000102db76ff 0xf590000001c933ff

def z1430 : W := mkw 0xc45b1c5b3171c346 0xfd7f9e7f31f9f3c7

def z1431 : W := mkw 0x600fdb0103fffe1b 0xfe9e000001fffe3f

def z1432 : W := mkw 0x000b1b000161a800 0x1e5fff8001fffc00

def z1433 : W := mkw 0x01e4e7fefc000000 0x0020007ffe000000

def z1434 : W := mkw 0x600000010212561b 0xfe8000000001fe3f

def z1435 : W := mkw 0x2284e024c28e10b9 0x0480e200ce0e3038

def z1436 : W := mkw 0x6210000103be57bb 0xe190000001fe03ff

def z1437 : W := mkw 0x2000000102121619 0x06900000003e3e38

def z1438 : W := mkw 0xc45b1c5b3171c346 0xfb7f7dff31f7cfc7

def z1439 : W := mkw 0x01eb3cfefc000000 0x006ffffffe000000

def z1440 : W := mkw 0x46d96ccf5536c712 0x0a016d8f0036cc00

def z1441 : W := mkw 0xed621f923e41f04f 0xfc001f803e01f007

def z1442 : W := mkw 0x629024cf5612571b 0xe0a0000ffe00023f

def z1443 : W := mkw 0x0299606dc13603b0 0x01ff607fc1f603f8

def z1444 : W := mkw 0xc47b1e5b3971c346 0xf97f1e7f3ff1c3c7

def z1445 : W := mkw 0xe00210112253565f 0xfffe107031ffffff

def z1446 : W := mkw 0xe6d024fff61257ff 0xe1a0007ffe0003ff

def z1447 : W := mkw 0x800b105820410044 0xf17f107f31c103c7

def z1448 : W := mkw 0xc41214133171c346 0xf97f1c7f31f1c3c7

def z1449 : W := mkw 0x2000000102121219 0xf4900000003f323f

def z1450 : W := mkw 0x029fdb4801eda900 0x1e5fff8001fffc00

def z1451 : W := mkw 0x01e4a6fefc000000 0x0020827ffe000000

def z1452 : W := mkw 0x28a4e224ca8830a9 0x0480e200ce083038

def z1453 : W := mkw 0x045fdb4801eda900 0x1e5fff8001fffc00

def z1454 : W := mkw 0x8abfdb78a9eda9e4 0x1f5ffff001fffdc0

def z1455 : W := mkw 0x012027865c000000 0x0061ff8ffe000000

def z1456 : W := mkw 0x03dde96dc1be03b0 0x01ffe07fc1fe03f8

def z1457 : W := mkw 0xc04b1c5b30514246 0xf97f1c7f31f1c3c7

def z1458 : W := mkw 0xaa1fdb0103ffbbfd 0xffdfff8001ffffff

def z1459 : W := mkw 0x01effffefd658800 0x1a7ffffffff7cc00

def z1460 : W := mkw 0xc45b5c5b3175c346 0xf97f7c7f31f7c3c7

def z1461 : W := mkw 0x000fdb000041a800 0x1e5fff80003ffc00

def z1462 : W := mkw 0x01c024ce54000000 0x0020000ffe000000

def z1463 : W := mkw 0x600000010373d61b 0xfe90000001fffe3f

def z1464 : W := mkw 0x89effffefcc920e4 0x01ffffffffc803f8

def z1465 : W := mkw 0x42996dcf5536cf12 0x0a016d8f0036cc00

def z1466 : W := mkw 0xc45b1c5b3175cb46 0xfb7f1c7f31f7cfc7

def z1467 : W := mkw 0x8c7f9e7ab9e9a1e4 0x016f9e7fffc001c0

def z1468 : W := mkw 0x0284e025c09e02b0 0x01ffe07fc1fe03f8

def z1469 : W := mkw 0x0006b68654c92000 0x147fff8fffc93000

def z1470 : W := mkw 0x800fdb30a1eda8e4 0xfffffff0f1ffffff

def z1471 : W := mkw 0xe4421c133253d65f 0xfe901c00303ffe3f

def z1472 : W := mkw 0x600b18010373d61b 0xfedf1c0001fffe3f

def z1473 : W := mkw 0x81effffefc000044 0xe16ffffffe0003c7

def z1474 : W := mkw 0x8abff27ce9ed21e4 0x016ff27fffc001c0

def z1475 : W := mkw 0x01effbfcec000000 0x006fe3ffce000000

def z1476 : W := mkw 0xc452145b3171c346 0xf97e107f31f1c3c7

def z1477 : W := mkw 0x429964cf55364712 0x0001600f00360000

def z1478 : W := mkw 0x000fdb0001ac0000 0x1e5fff8001fffc00

def z1479 : W := mkw 0xc45b145b31714346 0xf17f107f31f103c7

def z1480 : W := mkw 0x469de06dc1bec3b2 0x09ffe07fc1fec3f8

def z1481 : W := mkw 0x01eb3cfefd618000 0x187f1c7ffff1c000

def z1482 : W := mkw 0x002fffb6fdeda800 0x1e7ffffffffffc00

def z1483 : W := mkw 0x004024de74000000 0x0020007ffe000000

def z1484 : W := mkw 0x2006922082c930a9 0xf5fe9270ffc933ff

def z1485 : W := mkw 0xe00214923641544f 0xfe001f803e01fc07

def z1486 : W := mkw 0x2000200542121219 0xfef1ff8ffe3ffe3f

def z1487 : W := mkw 0x0000248654000000 0x1471ff8ffe093000

def z1488 : W := mkw 0x600024875612561b 0xe0f0800ffe08023f

def z1489 : W := mkw 0x645024cf5612571b 0xe0a0000ffe00023f

def z1490 : W := mkw 0x621fdb0103ffffbb 0xffdfff8001ffffff

def z1491 : W := mkw 0x845b185921718344 0xf17f107f31f103c7

def z1492 : W := mkw 0x01effffefcc9a800 0x1e7fffffffc9fc00

def z1493 : W := mkw 0x01effffefc8c2800 0x006ffffffe000000

def z1494 : W := mkw 0x62000001029e56bb 0xfe900000003ffe3f

def z1495 : W := mkw 0x002024b6fc000000 0x0061fffffe000000

def z1496 : W := mkw 0x029de06dc1be8bb0 0x0bffe07fc1fecff8

def z1497 : W := mkw 0x8abfdb78a9eda9e4 0x010e007001c001c0

def z1498 : W := mkw 0x8002101020410044 0xff7ffff031ffffc7

def z1499 : W := mkw 0x029de06cc1ac01a0 0x01ffe07fc1c803f8

def z1500 : W := mkw 0x03fffffefdae01b0 0x01efffffffce01f8

def z1501 : W := mkw 0x8012105920510344 0xf17e107f31c103c7

def z1502 : W := mkw 0x61c024cf5612561b 0xe0a0000ffe00023f

def z1503 : W := mkw 0x000b590001658800 0x1e5fff8001fffc00

def z1504 : W := mkw 0x8dfffffefde9a1e4 0x016fffffffc001c0

def z1505 : W := mkw 0x0299206dc1be03b0 0x01ff007fc1fe03f8

def z1506 : W := mkw 0x01e236fefc000000 0x0020127ffe000000

def z1507 : W := mkw 0x0000000001eda800 0x1e116d8001fffc00

def z1508 : W := mkw 0xaa1fd20103ff33fd 0xf5dff20001ff33ff

def z1509 : W := mkw 0x29a4e3a4ce8c38a9 0x0680e380ce0e3c38

def z1510 : W := mkw 0x2284e0a4c68e14b9 0x0080e000ce0e0038

def z1511 : W := mkw 0x2ba4e3a4ce8e30b9 0x0480e380ce0e3038

def z1512 : W := mkw 0x000dcb0001aca800 0x0e5fef8001fefc00

def z1513 : W := mkw 0x000fdb4801eda800 0x1e7fffff01fffc00

def z1514 : W := mkw 0x600000010212561b 0xe0900000003e023f

def z1515 : W := mkw 0xaabfd279abff33fd 0xf59e007001ff33ff

def z1516 : W := mkw 0xc4423c967441c046 0xf861ff8ffe01c007

def z1517 : W := mkw 0xa84b1c5a32c930ed 0xf5ff1c7f31c933ff

def z1518 : W := mkw 0x03effffefc8e00b0 0x01ffffffffce03f8

def z1519 : W := mkw 0x6000000102db761b 0xfe90000001fffe3f

def z1520 : W := mkw 0x89efdb78a9eda8e4 0x1f5ffff001fffdc0

def z1521 : W := mkw 0x6000000103be561b 0xfe90000001fffe3f

def z1522 : W := mkw 0x016b1cda3c000000 0x006f1c7f3e000000

def z1523 : W := mkw 0x000fdb2081eda800 0x1e7ffff0c1fffc00

def z1524 : W := mkw 0x01effffefc000000 0x00fffffffe080238

def z1525 : W := mkw 0xa8269230aac9b8ed 0xfffe9270ffc9ffff

def z1526 : W := mkw 0xa8248230aa8830ed 0xe5fe8270ffc833ff

def z1527 : W := mkw 0xe4421f923641fc4f 0xfe001f803e01fc07

def z1528 : W := mkw 0x44596dcf5536cf12 0x0a016d8f0036cc00

def z1529 : W := mkw 0x0004c30001eda800 0x1e51ff8001fffc00

def z1530 : W := mkw 0xc45b1e5b3171e346 0xfd7f1e7f31f1f3c7

def z1531 : W := mkw 0x0004a4a6d4000000 0x006ffffffe000000

def z1532 : W := mkw 0x0084e4a6d4000000 0x0061ff8ffe000000

def z1533 : W := mkw 0x029de0edc5be07b0 0x03ffe1ffc1fe0ff8

def z1534 : W := mkw 0x2aa4e324ca8e38b9 0x0680e380ce0e3c38

def z1535 : W := mkw 0x016fff967deda800 0x1e7fff8ffffffc00

def z1536 : W := mkw 0x01e96dfefd248800 0x0a216dfffe36cc00

def z1537 : W := mkw 0x0000208444000000 0x0061e38fce000000

def z1538 : W := mkw 0x800fdb1021eda844 0xfe5fff8031fffc07

def z1539 : W := mkw 0x01efffde7c000000 0x004fff8f3e000000

def z1540 : W := mkw 0xec7f9a79abf9f3ef 0xfd9e007001f9f3ff

def z1541 : W := mkw 0xa82212102a41304d 0xf5fe9270ffc933ff

def z1542 : W := mkw 0xc4590c5b3130c346 0xe97f0c7f31f0c3c7

def z1543 : W := mkw 0xec621e923e41f44f 0xfe001f803e01fc07

def z1544 : W := mkw 0x00effe7ef8000000 0x006ffe7ffe000000

def z1545 : W := mkw 0x0299604d41360310 0x01ffe07fc1fe03f8

def z1546 : W := mkw 0x01e96dde7c000000 0x00016d8f3e000000

def z1547 : W := mkw 0x01effffefc8800a0 0x016fffffffc001c0

def z1548 : W := mkw 0xe4421c123241d04f 0xfc001e003e01f007

def z1549 : W := mkw 0x016024967c000000 0x0061ff8ffe000000

def z1550 : W := mkw 0xc5e024fefc004046 0xe020007ffe000007

def z1551 : W := mkw 0xa8269b30aac9b8ed 0xf5fe9270ffc933ff

def z1552 : W := mkw 0xe410000103ffff5f 0xff90000001ffffff

def z1553 : W := mkw 0x8019004901710344 0xf17f007f01f103c7

def z1554 : W := mkw 0x00ade07ce8000000 0x006fe07ffe000000

def z1555 : W := mkw 0x00021b0001eda800 0x1e51ff8001fffc00

def z1556 : W := mkw 0x85effffefc418044 0x006ffffffe000000

def z1557 : W := mkw 0x00269230a8000000 0x1e7ffff0fe3ffc00

def z1558 : W := mkw 0x01afffa6dc000000 0x006fff8ffe000000

def z1559 : W := mkw 0xc419044b1171c346 0xf97f1c7f31f1c3c7

def z1560 : W := mkw 0x0006920001eda800 0x1e5fff8001fffc00

def z1561 : W := mkw 0x01efffde7deda800 0x1e5fff8f3ffffc00

def z1562 : W := mkw 0x03bde36dc9be03b0 0x01ffe07fc1fe03f8

def z1563 : W := mkw 0x01effffefccd2800 0x167fffffffcf3c00

def z1564 : W := mkw 0xe00234977653565f 0xf1fe107fffc103ff

def z1565 : W := mkw 0x405b1c5b31304302 0xf97f1c7f31f1c3c7

def z1566 : W := mkw 0xc5effffefc41e846 0xfe6ffffffe01fc07

def z1567 : W := mkw 0x8c7fdb78a9eda9e4 0x010e007001c001c0

def z1568 : W := mkw 0x01effffefdeda800 0x187ffffffff1c000

def z1569 : W := mkw 0xc452145b30514346 0xf97f1c7f31f1c3c7

def z1570 : W := mkw 0x2004a0a4c68a14b9 0x0680e380ce0e3c38

def z1571 : W := mkw 0x89e6b6fefcc920e4 0x012e007fffc001c0

def z1572 : W := mkw 0x01e23ffefc000000 0x0061fffffe000000

def z1573 : W := mkw 0x0009490001eda800 0x1e51ff8001fffc00

def z1574 : W := mkw 0x85f024fefc000144 0x0120007ffe0001c0

def z1575 : W := mkw 0x0000248654000000 0x0071ff8ffe3e0000

def z1576 : W := mkw 0x00096d8654000000 0x0061ff8ffe000000

def z1577 : W := mkw 0x000dc00001eda800 0x1e5fff8001fffc00

def z1578 : W := mkw 0x01eb7fde7c000000 0x0061ff8ffe000000

def z1579 : W := mkw 0x016b1fda3d61a800 0x1e7f1fff3ff1fc00

def z1580 : W := mkw 0x000de48654000000 0x006fff8ffe000000

def z1581 : W := mkw 0x029de96dc1be8bb0 0x01ffe07fc1fe03f8

def z1582 : W := mkw 0x0000000001618000 0x1e51ff8001fffc00

def z1583 : W := mkw 0x002fffb6fc000000 0x006ffffffe000000

def z1584 : W := mkw 0x0000000001248800 0x1e51ff80003ffc00

def z1585 : W := mkw 0x01efdffabc000000 0x006f1fff3e000000

def z1586 : W := mkw 0x01effffefdac2800 0x067ffffffffe3c00

def z1587 : W := mkw 0x01afffa6ddeda800 0x1e7fff8ffffffc00

def z1588 : W := mkw 0x89efdb78a9eda8e4 0x010e007001c001c0

def z1589 : W := mkw 0x01effffefdeda800 0x1e6fffffffc1fc00

def z1590 : W := mkw 0x01e92cfefc000000 0x00210c7ffe000000

def z1591 : W := mkw 0x02190049013203b0 0x01ff007f01f003f8

def z1592 : W := mkw 0x0002120000412000 0x1e51ff80003ffc00

def z1593 : W := mkw 0x0000000000000000 0xfe71ff80303ffe07

def z1594 : W := mkw 0x600000010212561b 0xfe90e380003ffe3f

def z1595 : W := mkw 0x029de06dc1be03b0 0x018fe07fc1fe01f8

def z1596 : W := mkw 0x0006db0001eda800 0x1e10ff8001fffc00

def z1597 : W := mkw 0x000949000165a800 0x1e016d800037fc00

def z1598 : W := mkw 0x01e23cfefc000000 0x00201c7ffe000000

def z1599 : W := mkw 0x88269230a8c920e4 0x1f5ffff001fffdc0

def z1600 : W := mkw 0x841fdb0001eda944 0x1f5fff8001fffdc0

def z1601 : W := mkw 0xe41000010371d74f 0xff10000001f1ffc7

def z1602 : W := mkw 0x00021b000041a800 0x1e017f800037fc00

def z1603 : W := mkw 0xe826b6b7fedb76ff 0xe1ae007fffc003ff

def z1604 : W := mkw 0x621000010336571b 0xfe900000003ffe3f

def z1605 : W := mkw 0x01a024a6dc000000 0x0061ff8ffe000000

def z1606 : W := mkw 0x01efdf7ab8000000 0x006f9e7ffe000000

def z1607 : W := mkw 0xe80fdb0103fffeff 0xffdfff8001ffffff

def z1608 : W := mkw 0x0294e06dc09e03b0 0x01fee07fc1ce03f8

def z1609 : W := mkw 0x000b180001eda800 0x1e5fff8001fffc00

def z1610 : W := mkw 0xe40000010253d65f 0xfe900000003ffe3f

def z1611 : W := mkw 0x0026b6b6fcc92000 0x1e7ffffffffffc00

def z1612 : W := mkw 0x01effffefdac00a0 0x01fffffffffe03f8

def z1613 : W := mkw 0x0004800000880000 0x1e5fff8001fffc00

def z1614 : W := mkw 0x000b3c8654000000 0x006fff8ffe000000

def z1615 : W := mkw 0x60021b010253fe1b 0xfe901f80003ffe3f

def z1616 : W := mkw 0x0009490001aca800 0x0e016d80003efc00

def z1617 : W := mkw 0x01e027fefc000000 0x002003fffe000000

def z1618 : W := mkw 0xe800000102d972ef 0xfd90000001f9f3ff

def z1619 : W := mkw 0x629dc06983be57bb 0xff9e007001ffffff

def z1620 : W := mkw 0x03effffefc060010 0x006ffffffe060000

def z1621 : W := mkw 0x0006db0000cda800 0x1e51ff80003ffc00

def z1622 : W := mkw 0x85fffffefdeda944 0x016fffffffc001c0

def z1623 : W := mkw 0xea10000103ff77ff 0xff90000001ffffff

def z1624 : W := mkw 0x0000000000000000 0x1ef1ff80c03ffe38

def z1625 : W := mkw 0x03fde4fefdac01a0 0x012e007fffc001c0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z7,z8])],[(0,[z1,z2,z3,z4,z5,z7,z9]),(0,[z10,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z11,z4,z5,z12])],[(0,[z1,z2,z13,z3,z4,z5,z7])],[(0,[z14,z2,z3,z15,z4,z5,z7]),(0,[z16,z2,z3,z17,z4,z5,z7]),(0,[z18,z1,z2,z3,z4,z5,z7]),(0,[z1,z19,z3,z4,z5,z7,z20]),(0,[z1,z2,z21,z3,z22,z4,z7])],[(0,[z1,z23,z3,z17,z4,z5,z7]),(0,[z1,z24,z2,z3,z4,z5,z7]),(0,[z25,z1,z2,z3,z4,z5,z7])],[(1,[z1,z26,z3,z4,z5,z7]),(0,[z27,z1,z3,z28,z4,z5,z7]),(0,[z1,z29,z2,z3,z4,z5,z7]),(1,[z30,z1,z2,z4,z31,z7])],[(0,[z32,z1,z23,z3,z4,z5,z7]),(0,[z33,z1,z2,z3,z4,z5,z7]),(1,[z16,z2,z3,z4,z5,z34]),(0,[z1,z2,z3,z4,z5,z7,z35]),(0,[z1,z36,z2,z3,z4,z5,z7])],[(0,[z14,z2,z23,z3,z4,z5,z7]),(0,[z37,z1,z3,z4,z5,z38,z7]),(0,[z1,z2,z3,z39,z4,z5,z7])],[(0,[z40,z1,z41,z3,z4,z5,z7]),(0,[z42,z1,z2,z3,z4,z5,z7]),(0,[z2,z21,z3,z17,z4,z5,z7]),(0,[z1,z43,z2,z4,z44,z5,z7]),(0,[z45,z1,z2,z3,z4,z5,z7])],[(0,[z1,z46,z23,z3,z4,z5,z7]),(0,[z41,z2,z3,z17,z4,z5,z7]),(0,[z37,z1,z3,z4,z44,z5,z7]),(0,[z1,z2,z3,z4,z47,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z48])],[(0,[z1,z2,z3,z4,z5,z49,z7]),(1,[z25,z2,z3,z4,z5,z7])],[(0,[z1,z2,z50,z3,z4,z5,z34]),(0,[z51,z52,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z53,z5,z7]),(1,[z1,z2,z54,z4,z5,z7]),(0,[z1,z2,z3,z55,z4,z5,z7])],[(0,[z16,z1,z23,z3,z4,z5,z7]),(0,[z1,z2,z56,z4,z57,z5,z7]),(0,[z1,z2,z3,z4,z58,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z59])],[(0,[z1,z41,z3,z4,z5,z60,z7]),(0,[z2,z61,z3,z17,z4,z5,z7]),(0,[z1,z62,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z63,z5,z7])],[(0,[z14,z2,z3,z4,z44,z5,z7]),(1,[z64,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z65]),(0,[z1,z2,z50,z3,z4,z5,z66])]],
   [[(0,[z67,z1,z2,z3,z4,z5,z7]),(0,[z68,z1,z3,z28,z4,z5,z7])],[(0,[z1,z41,z3,z56,z4,z5,z7]),(0,[z1,z69,z2,z3,z4,z5,z7]),(0,[z1,z70,z3,z4,z5,z7,z48])],[(1,[z1,z2,z71,z4,z5,z7]),(0,[z1,z2,z3,z72,z4,z5,z7])],[(1,[z14,z2,z3,z4,z73,z7]),(0,[z1,z3,z4,z5,z7,z74,z48])],[(0,[z75,z1,z2,z3,z4,z5,z7])],[(0,[z14,z1,z41,z3,z4,z5,z7]),(0,[z1,z2,z4,z44,z5,z31,z7])],[(0,[z76,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z77,z4,z5,z7])],[(0,[z78,z37,z1,z3,z4,z5,z7]),(0,[z1,z3,z79,z28,z4,z5,z7]),(0,[z1,z80,z46,z3,z4,z5,z7]),(0,[z1,z61,z3,z81,z4,z5,z7])],[(0,[z1,z23,z3,z4,z82,z5,z7]),(0,[z83,z1,z41,z3,z4,z5,z7]),(0,[z14,z1,z2,z15,z4,z5,z7]),(0,[z1,z2,z84,z3,z4,z5,z7])],[(0,[z85,z14,z2,z3,z4,z5,z7]),(0,[z86,z1,z2,z3,z4,z5,z7])],[(1,[z23,z3,z17,z4,z5,z7]),(0,[z14,z27,z2,z3,z4,z5,z7]),(0,[z87,z1,z2,z3,z4,z88,z7]),(0,[z1,z2,z3,z89,z4,z5,z7])],[(0,[z30,z1,z2,z3,z22,z4,z7])],[(0,[z1,z43,z2,z3,z4,z5,z90]),(0,[z1,z80,z2,z3,z91,z4,z5]),(0,[z1,z92,z3,z4,z5,z31,z7]),(0,[z1,z2,z3,z93,z91,z4,z5]),(0,[z1,z2,z3,z4,z94,z5,z7])],[(0,[z1,z2,z95,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z96,z7]),(0,[z2,z3,z28,z17,z4,z5,z7]),(0,[z2,z3,z17,z4,z97,z5,z7])],[(0,[z1,z2,z3,z4,z5,z98,z7]),(0,[z1,z99,z3,z28,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z100]),(0,[z101,z1,z2,z3,z4,z5,z7])],[(0,[z102,z1,z2,z3,z4,z5,z7]),(0,[z1,z43,z3,z28,z4,z5,z7]),(0,[z1,z103,z104,z3,z4,z5,z7])]],
   [[(0,[z2,z3,z17,z4,z105,z5,z7]),(0,[z106,z1,z2,z3,z4,z5,z7]),(0,[z1,z3,z28,z4,z107,z5,z7])],[(0,[z108,z2,z23,z3,z4,z5,z7]),(0,[z109,z2,z3,z17,z4,z5,z7])],[(0,[z27,z1,z41,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z110,z5,z7]),(0,[z1,z3,z28,z4,z5,z7,z34]),(0,[z1,z104,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z7,z111]),(0,[z1,z99,z3,z112,z4,z5,z7]),(0,[z113,z1,z2,z3,z4,z5,z7])],[(0,[z83,z114,z2,z3,z4,z5,z7]),(0,[z1,z115,z2,z3,z4,z5,z7]),(0,[z1,z52,z3,z28,z4,z5,z7]),(0,[z1,z116,z2,z3,z4,z5,z7])],[(0,[z1,z117,z23,z3,z4,z5,z7]),(0,[z1,z41,z3,z118,z4,z5,z7]),(0,[z1,z103,z19,z3,z4,z5,z7])],[(1,[z108,z23,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z119,z5,z7]),(0,[z1,z120,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z121,z4,z5,z7])],[(0,[z37,z27,z1,z3,z4,z5,z7]),(0,[z1,z2,z3,z122,z4,z5,z7]),(0,[z2,z3,z4,z123,z57,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z124]),(0,[z1,z2,z3,z125,z4,z5,z7])],[(0,[z37,z16,z1,z3,z4,z5,z7]),(1,[z1,z2,z3,z126,z4,z5]),(0,[z1,z2,z3,z127,z4,z5,z7])],[(0,[z1,z23,z128,z3,z4,z5,z7]),(0,[z30,z1,z2,z56,z4,z5,z7]),(1,[z1,z3,z4,z129,z5,z7])],[(0,[z109,z1,z23,z3,z4,z5,z7]),(0,[z1,z41,z3,z4,z5,z7,z130]),(0,[z1,z2,z3,z112,z4,z5,z7])],[(0,[z1,z2,z3,z4,z131,z5,z7]),(0,[z1,z132,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z133,z5,z7])],[(0,[z1,z134,z2,z3,z4,z5,z7])],[(0,[z68,z1,z41,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z82,z5,z135])],[(0,[z1,z26,z2,z3,z4,z5,z7]),(0,[z37,z114,z1,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z136,z5,z7])],[(0,[z108,z1,z41,z3,z4,z5,z7]),(0,[z1,z23,z3,z118,z4,z5,z7]),(0,[z1,z2,z3,z4,z105,z5,z7])]],
   [[(0,[z0,z1,z3,z28,z4,z5,z7])],[(0,[z1,z2,z3,z4,z137,z5,z7])],[(1,[z1,z138,z3,z4,z5,z7]),(0,[z1,z139,z2,z3,z4,z5,z7]),(0,[z1,z2,z140,z3,z4,z5,z7])],[(0,[z1,z141,z2,z3,z4,z5,z7]),(0,[z1,z41,z142,z3,z4,z5,z7]),(0,[z68,z1,z143,z3,z4,z5,z7]),(0,[z87,z1,z2,z3,z4,z5,z135]),(0,[z37,z1,z3,z79,z4,z5,z7]),(0,[z1,z2,z3,z144,z4,z5,z7]),(0,[z1,z2,z3,z145,z4,z5,z7])],[(0,[z14,z2,z146,z3,z4,z5,z7]),(0,[z147,z1,z2,z3,z4,z5,z7]),(0,[z148,z1,z2,z3,z4,z5,z7]),(0,[z149,z1,z2,z4,z5,z7,z150])],[(1,[z32,z1,z3,z4,z5,z7]),(0,[z151,z37,z1,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z152])],[(0,[z1,z153,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z154]),(0,[z155,z2,z3,z4,z63,z5,z7])],[(0,[z14,z43,z2,z3,z4,z5,z7]),(0,[z2,z3,z112,z17,z4,z5,z7]),(0,[z2,z3,z17,z4,z5,z7,z20]),(0,[z37,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z156,z4,z5,z7])],[(0,[z157,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z63,z5,z34])],[(0,[z1,z2,z3,z4,z5,z158,z7]),(1,[z1,z2,z3,z4,z73,z7]),(0,[z1,z2,z3,z4,z5,z159,z7]),(0,[z1,z3,z28,z4,z160,z5,z7]),(0,[z1,z161,z2,z3,z4,z5,z7])],[(0,[z1,z41,z3,z4,z162,z5,z7]),(0,[z1,z2,z3,z4,z63,z38,z7])],[(0,[z14,z1,z3,z28,z4,z5,z7]),(0,[z37,z2,z3,z17,z4,z5,z7]),(0,[z2,z3,z91,z17,z4,z5,z7]),(0,[z1,z2,z3,z163,z4,z5,z7])],[(0,[z1,z43,z41,z3,z4,z5,z7]),(1,[z14,z2,z3,z4,z5,z164]),(0,[z14,z52,z2,z3,z4,z5,z7]),(0,[z14,z165,z2,z3,z4,z5,z7]),(0,[z1,z166,z2,z3,z4,z5,z7]),(0,[z1,z167,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z168,z5,z7])],[(0,[z1,z2,z169,z3,z4,z5,z7]),(0,[z1,z41,z3,z17,z4,z5,z7]),(0,[z1,z170,z2,z3,z4,z5,z7]),(0,[z30,z1,z2,z118,z4,z5,z7])],[(0,[z1,z2,z3,z4,z171,z5,z7]),(0,[z1,z2,z3,z79,z4,z63,z7])],[(1,[z83,z2,z128,z4,z5,z7]),(0,[z172,z2,z3,z4,z173,z5,z7])]],
   [[(1,[z1,z2,z3,z4,z5,z158]),(0,[z14,z2,z3,z4,z5,z174,z7]),(0,[z30,z2,z3,z17,z4,z5,z7]),(0,[z1,z2,z3,z4,z175,z5,z7]),(0,[z1,z2,z176,z3,z4,z5,z7]),(0,[z1,z46,z99,z3,z4,z5,z7]),(0,[z151,z1,z2,z4,z57,z5,z7])],[(0,[z1,z80,z3,z4,z162,z5,z7]),(0,[z1,z2,z3,z4,z177,z5,z7])],[(0,[z14,z1,z178,z3,z4,z5,z7]),(0,[z1,z2,z179,z3,z4,z5,z7]),(0,[z16,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z180,z7]),(0,[z1,z46,z3,z4,z5,z174,z7])],[(0,[z43,z2,z3,z17,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z181,z7]),(0,[z1,z182,z2,z3,z4,z5,z7])],[(0,[z37,z1,z23,z3,z4,z5,z7]),(0,[z1,z23,z3,z4,z162,z5,z7]),(0,[z1,z2,z3,z4,z5,z183,z7]),(0,[z1,z2,z3,z184,z4,z5,z7]),(0,[z37,z1,z3,z4,z185,z5,z7])],[(0,[z1,z186,z41,z3,z4,z5,z7]),(0,[z114,z1,z3,z28,z4,z5,z7]),(0,[z2,z3,z17,z4,z187,z5,z7]),(0,[z1,z2,z188,z3,z4,z5,z7])],[(0,[z0,z1,z2,z71,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z20])],[(0,[z1,z3,z189,z28,z4,z5,z7]),(0,[z1,z3,z28,z4,z5,z174,z7])],[(0,[z0,z1,z190,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z191]),(0,[z64,z2,z3,z4,z57,z5,z7])],[(0,[z30,z1,z23,z3,z4,z5,z7])],[],[(0,[z14,z2,z3,z22,z4,z5,z7]),(0,[z192,z103,z2,z3,z4,z5,z7]),(0,[z193,z1,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z194,z5,z7]),(0,[z1,z3,z4,z162,z5,z174,z7])],[(0,[z0,z1,z41,z3,z4,z5,z7]),(1,[z1,z195,z3,z4,z5,z7]),(0,[z196,z14,z2,z3,z4,z5,z7]),(0,[z103,z2,z3,z17,z4,z5,z7]),(0,[z1,z2,z3,z197,z4,z5,z7])],[(0,[z2,z3,z17,z4,z5,z7,z198])],[(0,[z1,z2,z3,z4,z5,z199,z7])]],
   [[(0,[z1,z41,z52,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z7,z200]),(0,[z1,z41,z3,z4,z82,z5,z7]),(0,[z201,z1,z2,z3,z4,z5,z7])],[(0,[z1,z23,z3,z4,z5,z38,z7]),(0,[z202,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z203,z5,z7])],[(1,[z41,z3,z17,z4,z5,z7]),(0,[z14,z178,z2,z3,z4,z5,z7]),(0,[z0,z2,z3,z4,z5,z7,z34])],[],[(0,[z108,z1,z3,z28,z4,z5,z7]),(1,[z0,z2,z3,z4,z97,z7]),(1,[z1,z2,z3,z4,z88,z7])],[],[(0,[z204,z37,z1,z3,z4,z5,z7]),(0,[z1,z2,z205,z3,z4,z5,z7]),(0,[z1,z2,z3,z206,z4,z5,z7])],[(0,[z2,z3,z17,z4,z5,z7,z150]),(0,[z1,z207,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z208,z4,z5,z7])],[(0,[z14,z1,z2,z84,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z209])],[(0,[z1,z2,z3,z4,z5,z7,z210]),(0,[z1,z2,z3,z4,z211,z5,z7]),(0,[z2,z3,z4,z212,z173,z5,z7]),(0,[z1,z2,z3,z213,z4,z5,z7]),(0,[z151,z1,z2,z4,z5,z66,z7]),(0,[z1,z2,z3,z214,z4,z5,z7])],[(0,[z1,z117,z2,z3,z4,z5,z7]),(0,[z215,z2,z3,z17,z4,z5,z7]),(0,[z1,z2,z3,z4,z216,z5,z174]),(1,[z1,z217,z3,z4,z5,z7])],[(1,[z14,z2,z3,z105,z5,z7])],[(1,[z1,z218,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z198])],[(0,[z1,z23,z3,z4,z5,z7,z219]),(0,[z14,z16,z2,z3,z4,z5,z7]),(0,[z14,z2,z3,z4,z5,z7,z34]),(0,[z1,z3,z220,z4,z105,z5,z7]),(0,[z1,z2,z3,z4,z216,z5,z7]),(0,[z1,z92,z2,z3,z4,z5,z7])],[(0,[z221,z2,z3,z17,z4,z5,z7]),(0,[z222,z1,z3,z28,z4,z5,z7]),(0,[z1,z104,z3,z28,z4,z5,z7]),(1,[z1,z46,z3,z4,z5,z223]),(0,[z2,z3,z4,z5,z7,z224,z150])]],
   [[(0,[z109,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z225,z5,z7])],[(0,[z1,z3,z112,z4,z5,z174,z7])],[(0,[z114,z1,z41,z3,z4,z5,z7]),(0,[z1,z41,z128,z3,z4,z5,z7]),(0,[z2,z3,z17,z4,z5,z223,z7]),(0,[z1,z2,z3,z226,z4,z5,z7])],[(0,[z14,z2,z3,z4,z173,z5,z7]),(0,[z1,z2,z3,z156,z4,z38,z7]),(0,[z227,z1,z2,z3,z4,z5,z7])],[(0,[z14,z114,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z228])],[(0,[z2,z3,z17,z4,z229,z5,z7]),(1,[z1,z166,z3,z4,z5,z7]),(0,[z1,z165,z2,z3,z4,z5,z198]),(0,[z1,z2,z3,z79,z4,z187,z7])],[(0,[z230,z1,z2,z3,z4,z5,z7]),(0,[z1,z231,z2,z3,z4,z5,z7])],[(0,[z1,z232,z2,z3,z4,z5,z7]),(0,[z1,z2,z21,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z150])],[(1,[z23,z3,z4,z5,z38,z7]),(0,[z30,z1,z2,z3,z4,z38,z7]),(0,[z1,z165,z2,z3,z4,z63,z5]),(0,[z1,z2,z3,z187,z5,z7,z150])],[(0,[z2,z3,z17,z4,z5,z66,z7]),(0,[z16,z1,z233,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z234]),(0,[z1,z2,z3,z235,z4,z5,z7])],[(0,[z236,z1,z2,z3,z4,z5,z7]),(0,[z1,z165,z2,z99,z4,z5,z7]),(0,[z1,z3,z28,z4,z173,z5,z7])],[(0,[z165,z2,z3,z17,z4,z5,z7]),(0,[z1,z43,z3,z4,z5,z223,z7]),(0,[z1,z2,z3,z4,z237,z5,z7]),(0,[z1,z2,z3,z238,z4,z5,z7])],[(0,[z16,z1,z2,z3,z4,z5,z34]),(0,[z1,z21,z3,z28,z4,z5,z7]),(0,[z1,z2,z3,z91,z156,z4,z7])],[(0,[z87,z1,z166,z3,z4,z5,z7]),(0,[z1,z2,z3,z239,z4,z5,z7])],[(1,[z1,z2,z4,z5,z181,z7])],[(0,[z2,z3,z17,z4,z240,z5,z7]),(0,[z1,z2,z3,z4,z97,z5,z7]),(0,[z1,z2,z241,z3,z4,z5,z7])]],
   [[(0,[z1,z2,z3,z4,z242,z5,z7]),(0,[z1,z2,z3,z243,z4,z5,z7]),(0,[z1,z2,z3,z4,z244,z5,z7]),(0,[z1,z3,z4,z5,z245,z31,z7]),(0,[z1,z246,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z224])],[(0,[z1,z2,z3,z247,z4,z5,z7]),(0,[z1,z2,z3,z4,z88,z5,z7]),(0,[z1,z61,z3,z28,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z223,z7])],[(0,[z1,z2,z3,z248,z4,z5,z7])],[(0,[z1,z2,z128,z4,z5,z66,z7]),(0,[z14,z2,z3,z4,z73,z5,z7])],[(0,[z1,z232,z23,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z249]),(0,[z1,z2,z3,z4,z229,z5,z7]),(0,[z1,z19,z46,z3,z4,z5,z7])],[(0,[z2,z3,z4,z5,z135,z7,z34]),(0,[z1,z2,z3,z4,z5,z250,z7])],[(0,[z1,z2,z195,z3,z4,z5,z7]),(0,[z251,z1,z2,z3,z4,z5,z7]),(0,[z2,z3,z17,z4,z5,z7,z12]),(1,[z1,z2,z252,z4,z5,z7])],[(0,[z14,z104,z2,z3,z4,z5,z7]),(1,[z1,z2,z3,z4,z183,z7])],[(0,[z1,z2,z3,z253,z4,z5,z7]),(0,[z1,z2,z254,z3,z4,z5,z7])],[(0,[z1,z41,z3,z4,z5,z31,z7]),(0,[z14,z2,z50,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z255,z7])],[(0,[z14,z2,z3,z28,z4,z5,z7]),(0,[z1,z2,z3,z4,z256,z5,z7])],[(0,[z37,z1,z99,z3,z4,z5,z7]),(0,[z1,z257,z2,z3,z4,z5,z7])],[(0,[z1,z104,z41,z3,z4,z5,z7]),(1,[z51,z2,z3,z4,z5,z7]),(0,[z1,z46,z3,z28,z4,z5,z7]),(0,[z2,z3,z4,z5,z7,z258,z12])],[(0,[z1,z165,z2,z112,z4,z5,z7]),(0,[z37,z1,z3,z4,z5,z174,z7])],[(0,[z1,z23,z3,z79,z4,z5,z7]),(0,[z1,z2,z3,z4,z240,z5,z7]),(0,[z87,z1,z2,z252,z4,z5,z7]),(1,[z37,z1,z3,z4,z5,z7])],[(0,[z16,z1,z3,z28,z4,z5,z7]),(0,[z87,z1,z2,z3,z4,z183,z7]),(0,[z1,z2,z259,z3,z4,z5,z7]),(0,[z30,z1,z2,z3,z4,z5,z7]),(1,[z1,z3,z4,z5,z7,z260])]],
   [[(0,[z1,z2,z3,z4,z261,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z262]),(0,[z1,z2,z263,z3,z4,z5,z7])],[(0,[z14,z2,z99,z3,z4,z5,z7]),(0,[z1,z3,z28,z28,z4,z5,z7]),(0,[z1,z2,z21,z3,z4,z31,z7])],[(0,[z83,z1,z2,z3,z4,z5,z158]),(0,[z85,z1,z2,z3,z4,z5,z7]),(0,[z1,z99,z3,z4,z5,z7,z20]),(0,[z1,z2,z264,z3,z4,z5,z7]),(0,[z1,z265,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z266,z7])],[(0,[z1,z23,z3,z4,z5,z31,z7]),(0,[z1,z52,z2,z3,z28,z5,z7]),(0,[z1,z2,z3,z267,z4,z5,z7])],[(0,[z2,z3,z22,z17,z4,z5,z7])],[(0,[z1,z41,z23,z3,z4,z5,z7]),(1,[z221,z3,z17,z4,z5,z7]),(0,[z2,z3,z17,z4,z5,z135,z7]),(0,[z1,z268,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z269,z5,z7]),(0,[z1,z2,z3,z270,z4,z5,z7]),(1,[z2,z3,z4,z5,z7,z224]),(1,[z1,z2,z3,z4,z63,z48])],[(0,[z1,z2,z3,z271,z4,z5,z7]),(0,[z1,z2,z3,z4,z272,z5,z7])],[(0,[z37,z1,z3,z22,z4,z5,z7])],[(0,[z1,z2,z3,z273,z4,z5,z7]),(1,[z14,z2,z3,z4,z5,z274]),(0,[z1,z2,z275,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z276])],[(0,[z14,z2,z61,z3,z4,z5,z7]),(0,[z30,z1,z43,z2,z4,z5,z7]),(0,[z1,z3,z28,z4,z136,z5,z7])],[(0,[z1,z41,z3,z4,z5,z38,z7]),(0,[z1,z3,z28,z4,z105,z5,z7]),(0,[z1,z277,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z93,z4,z82,z5])],[(0,[z278,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z279,z5,z7]),(1,[z1,z2,z3,z93,z82,z5]),(0,[z1,z2,z3,z4,z280,z5,z7])],[(0,[z1,z41,z3,z4,z44,z5,z7]),(1,[z1,z2,z21,z4,z44,z7]),(0,[z1,z2,z21,z4,z44,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z281])],[(0,[z40,z108,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z252,z4,z5,z7]),(0,[z1,z2,z3,z91,z4,z5,z7])],[(0,[z1,z23,z23,z3,z4,z5,z7]),(0,[z14,z2,z3,z4,z5,z274,z7]),(0,[z151,z1,z2,z3,z118,z5,z7])]],
   [[(0,[z282,z1,z2,z3,z4,z5,z7]),(1,[z14,z2,z3,z4,z283,z7]),(0,[z1,z2,z118,z4,z57,z5,z7]),(0,[z1,z2,z3,z4,z284,z5,z7])],[(0,[z114,z1,z26,z3,z4,z5,z7]),(0,[z1,z165,z2,z3,z4,z5,z20]),(0,[z30,z1,z2,z4,z5,z31,z7]),(0,[z1,z2,z3,z285,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z258])],[(0,[z1,z286,z2,z3,z4,z5,z7]),(0,[z2,z3,z17,z4,z57,z5,z7]),(0,[z37,z1,z3,z4,z5,z7,z8]),(0,[z287,z1,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z288,z5,z7]),(0,[z1,z2,z21,z3,z4,z38,z7]),(0,[z1,z2,z3,z289,z4,z5,z7]),(0,[z1,z80,z2,z3,z4,z5,z223]),(0,[z1,z2,z3,z22,z4,z63,z7]),(0,[z1,z2,z3,z91,z156,z4,z5])],[(0,[z1,z23,z3,z4,z290,z5,z7]),(0,[z41,z2,z23,z3,z4,z5,z7]),(1,[z221,z1,z3,z4,z5,z7]),(0,[z14,z46,z2,z3,z4,z5,z7]),(0,[z2,z3,z17,z4,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z135,z7]),(0,[z291,z1,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z129,z5,z7])],[(0,[z1,z165,z2,z3,z4,z5,z135]),(1,[z1,z3,z4,z5,z7,z292]),(0,[z1,z2,z3,z293,z4,z5,z7])],[(0,[z1,z23,z3,z4,z44,z5,z7]),(0,[z1,z2,z3,z4,z187,z5,z7])],[(0,[z1,z2,z3,z4,z294,z5,z7])],[(0,[z1,z46,z41,z3,z4,z5,z7]),(0,[z30,z1,z2,z3,z4,z31,z7])],[(0,[z215,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z295,z7]),(0,[z1,z2,z3,z296,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z297])],[(0,[z14,z108,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z298,z5,z7]),(0,[z37,z1,z3,z4,z5,z7,z34]),(0,[z1,z3,z112,z28,z4,z5,z7]),(0,[z1,z3,z299,z28,z4,z5,z7])],[(0,[z16,z1,z41,z3,z4,z5,z7]),(0,[z1,z2,z128,z4,z57,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z300])],[(1,[z1,z2,z3,z4,z110,z7]),(0,[z109,z1,z3,z28,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z301,z7]),(0,[z1,z302,z2,z3,z4,z5,z7]),(0,[z1,z303,z2,z4,z5,z7,z48])],[(0,[z2,z23,z3,z17,z4,z5,z7]),(0,[z221,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z304]),(0,[z1,z2,z138,z3,z4,z5,z7]),(0,[z1,z2,z3,z305,z4,z5,z7]),(0,[z1,z19,z3,z4,z162,z5,z7]),(0,[z1,z2,z3,z306,z4,z5,z7]),(1,[z1,z307,z3,z4,z5,z7]),(0,[z1,z2,z3,z11,z4,z82,z5]),(0,[z1,z2,z3,z308,z4,z5,z7])],[(0,[z1,z2,z56,z4,z44,z5,z7]),(0,[z1,z3,z91,z28,z4,z5,z7])]],
   [[(0,[z37,z1,z3,z4,z173,z5,z7]),(0,[z1,z2,z3,z4,z309,z5,z7])],[(0,[z14,z2,z3,z4,z5,z7,z48]),(1,[z277,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z57,z5,z7]),(0,[z1,z310,z2,z3,z4,z5,z7])],[],[(0,[z1,z2,z3,z4,z4,z5,z7]),(0,[z1,z2,z3,z4,z311,z5,z7]),(0,[z1,z312,z2,z3,z4,z5,z7]),(1,[z1,z265,z3,z4,z5,z7])],[(0,[z1,z313,z3,z4,z105,z5,z7]),(0,[z314,z2,z3,z4,z187,z5,z7]),(1,[z1,z2,z3,z4,z315,z7])],[(0,[z2,z3,z56,z17,z4,z5,z7]),(1,[z1,z2,z3,z4,z5,z164]),(0,[z1,z316,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z317])],[(0,[z318,z1,z2,z3,z4,z5,z7]),(0,[z14,z2,z3,z4,z63,z5,z7]),(0,[z1,z2,z3,z4,z319,z5,z7]),(1,[z2,z3,z4,z284,z5,z7])],[(0,[z1,z104,z3,z112,z4,z5,z7]),(0,[z1,z62,z2,z4,z5,z174,z7]),(1,[z2,z3,z4,z5,z7,z258])],[(0,[z37,z108,z1,z3,z4,z5,z7]),(0,[z1,z41,z3,z4,z320,z5,z7]),(0,[z1,z43,z2,z99,z4,z5,z7]),(0,[z1,z3,z28,z4,z5,z7,z48]),(0,[z1,z3,z4,z5,z174,z7,z20]),(0,[z1,z2,z3,z4,z5,z321,z7]),(0,[z1,z2,z3,z4,z5,z7,z260])],[(0,[z1,z103,z23,z3,z4,z5,z7]),(1,[z1,z2,z50,z4,z5,z66]),(0,[z1,z2,z322,z3,z4,z5,z7])],[(1,[z1,z115,z3,z4,z5,z7]),(1,[z1,z2,z3,z144,z4,z5]),(0,[z1,z2,z118,z4,z5,z66,z7])],[(0,[z151,z1,z2,z3,z57,z5,z7]),(1,[z1,z2,z3,z323,z4,z5]),(0,[z1,z2,z3,z324,z4,z5,z7])],[],[(0,[z1,z3,z28,z4,z63,z5,z7]),(0,[z325,z1,z2,z3,z4,z5,z7]),(0,[z1,z326,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z6,z7]),(0,[z1,z327,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z328,z4,z5,z7]),(0,[z1,z2,z3,z4,z329,z5,z7])],[(0,[z2,z3,z330,z17,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z331,z7]),(1,[z1,z80,z3,z4,z5,z20]),(0,[z332,z2,z3,z4,z5,z7,z150])]],
   [[(0,[z333,z1,z2,z3,z4,z5,z7]),(0,[z14,z2,z84,z3,z4,z5,z7])],[(0,[z334,z1,z2,z3,z4,z5,z7]),(0,[z151,z2,z3,z17,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z335,z150])],[(0,[z1,z2,z3,z330,z4,z5,z7]),(1,[z37,z3,z17,z4,z5,z7]),(0,[z0,z1,z2,z3,z4,z97,z7]),(0,[z87,z2,z3,z4,z5,z135,z7]),(0,[z1,z46,z2,z336,z4,z5,z7])],[],[(0,[z337,z1,z2,z3,z4,z5,z7]),(1,[z14,z2,z3,z17,z5,z7]),(0,[z1,z2,z3,z338,z4,z5,z7]),(1,[z339,z2,z3,z4,z5,z7]),(1,[z155,z2,z3,z4,z5,z7])],[(0,[z1,z2,z340,z3,z4,z5,z7])],[(0,[z196,z1,z2,z3,z4,z5,z7]),(0,[z37,z1,z50,z3,z4,z5,z7])],[(0,[z1,z41,z3,z79,z4,z5,z7]),(0,[z83,z1,z138,z3,z4,z5,z7]),(0,[z37,z1,z3,z28,z4,z5,z7]),(0,[z1,z2,z3,z11,z5,z7,z12])],[(0,[z1,z2,z3,z4,z341,z5,z7]),(0,[z1,z2,z3,z91,z4,z5,z34]),(0,[z1,z2,z3,z4,z342,z5,z7]),(1,[z1,z2,z3,z4,z343,z5])],[(0,[z1,z2,z3,z344,z4,z5,z7]),(0,[z1,z2,z3,z4,z345,z5,z7]),(0,[z30,z1,z346,z3,z4,z5,z7]),(0,[z1,z347,z2,z3,z4,z5,z7])],[(0,[z151,z1,z23,z3,z4,z5,z7]),(0,[z109,z1,z41,z3,z4,z5,z7]),(0,[z37,z1,z348,z3,z4,z5,z7]),(0,[z1,z2,z3,z22,z4,z187,z7])],[(0,[z1,z41,z2,z3,z4,z5,z7]),(0,[z14,z1,z2,z3,z4,z73,z7]),(0,[z1,z43,z2,z112,z4,z5,z7]),(0,[z1,z2,z3,z4,z349,z5,z7]),(0,[z1,z104,z2,z3,z4,z162,z7]),(0,[z1,z2,z3,z4,z5,z66,z7])],[(0,[z30,z1,z3,z28,z4,z5,z7]),(1,[z1,z103,z3,z4,z174,z7]),(0,[z1,z2,z3,z4,z5,z350,z7])],[(1,[z1,z2,z3,z351,z4,z5]),(0,[z1,z2,z3,z4,z315,z7,z12])],[(0,[z1,z23,z3,z352,z4,z5,z7]),(0,[z1,z2,z3,z353,z4,z5,z7]),(0,[z1,z2,z3,z4,z63,z5,z48])],[(0,[z1,z165,z2,z3,z11,z4,z5]),(0,[z1,z2,z3,z79,z4,z7,z150])]],
   [[(0,[z1,z3,z28,z4,z5,z7,z228]),(0,[z1,z2,z3,z323,z4,z5,z7]),(0,[z1,z2,z3,z4,z354,z5,z7])],[],[(0,[z14,z2,z3,z112,z4,z5,z7]),(0,[z1,z80,z2,z3,z4,z5,z7]),(0,[z1,z355,z2,z3,z4,z5,z7]),(0,[z1,z2,z356,z3,z4,z5,z7]),(0,[z1,z2,z3,z93,z4,z5,z7])],[(0,[z1,z2,z3,z4,z187,z38,z7]),(0,[z1,z3,z28,z4,z5,z7,z150]),(0,[z1,z104,z3,z4,z5,z7,z20]),(0,[z1,z2,z357,z3,z4,z5,z7])],[(0,[z1,z358,z2,z3,z4,z5,z7]),(0,[z359,z1,z2,z3,z4,z5,z7]),(0,[z1,z360,z2,z3,z4,z5,z7]),(1,[z327,z2,z3,z4,z5,z7]),(0,[z1,z2,z361,z3,z4,z5,z7]),(0,[z1,z104,z2,z3,z4,z174,z7]),(0,[z1,z2,z3,z4,z5,z7,z362])],[(0,[z1,z2,z3,z363,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z164]),(0,[z364,z1,z2,z3,z4,z5,z7]),(0,[z30,z365,z2,z3,z4,z5,z7])],[(0,[z1,z23,z99,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z283,z7]),(0,[z1,z2,z3,z4,z343,z5,z7])],[(0,[z1,z2,z3,z366,z4,z5,z7]),(1,[z1,z139,z3,z4,z5,z7]),(0,[z14,z2,z3,z4,z105,z5,z7]),(0,[z1,z2,z3,z4,z5,z367,z7]),(0,[z37,z1,z61,z3,z4,z5,z7])],[(0,[z1,z23,z3,z4,z5,z174,z7]),(0,[z2,z3,z4,z97,z5,z38,z7]),(0,[z1,z46,z3,z4,z5,z223,z7]),(0,[z1,z2,z3,z368,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z12])],[(0,[z1,z134,z41,z3,z4,z5,z7]),(0,[z37,z1,z3,z156,z4,z5,z7]),(0,[z1,z2,z218,z3,z4,z5,z7])],[(0,[z369,z37,z1,z3,z4,z5,z7]),(0,[z64,z1,z2,z3,z4,z5,z7]),(0,[z1,z370,z2,z3,z4,z5,z7]),(0,[z1,z371,z2,z3,z4,z5,z7])],[(0,[z1,z3,z28,z4,z97,z5,z7]),(1,[z1,z372,z2,z4,z5,z7])],[(0,[z1,z2,z3,z4,z373,z5,z7]),(0,[z1,z52,z2,z3,z173,z5,z7])],[(0,[z1,z3,z28,z4,z5,z223,z7]),(0,[z374,z1,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z7,z375]),(0,[z1,z2,z50,z3,z4,z5,z20]),(0,[z1,z46,z2,z54,z4,z5,z7])],[(0,[z1,z80,z23,z3,z4,z5,z7]),(0,[z14,z2,z3,z156,z4,z5,z7]),(0,[z1,z2,z376,z3,z4,z5,z7]),(0,[z377,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z378,z3,z4,z5,z7])]],
   [[(1,[z14,z2,z3,z4,z5,z7])],[(0,[z14,z40,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z379,z7]),(0,[z1,z2,z3,z380,z4,z5,z7])],[(0,[z1,z41,z3,z381,z4,z5,z7]),(0,[z2,z3,z17,z4,z162,z5,z7]),(0,[z78,z1,z2,z3,z4,z5,z7]),(0,[z192,z1,z2,z3,z4,z5,z7]),(0,[z1,z3,z4,z162,z5,z223,z7])],[(0,[z1,z23,z3,z22,z4,z5,z7]),(0,[z382,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z383,z5,z7])],[(0,[z37,z1,z41,z3,z4,z5,z7]),(0,[z1,z2,z3,z93,z82,z5,z7])],[(0,[z1,z2,z384,z3,z4,z5,z7]),(0,[z2,z3,z17,z17,z4,z5,z7]),(0,[z68,z1,z2,z3,z4,z97,z7]),(0,[z1,z2,z3,z11,z4,z5,z7])],[(0,[z1,z385,z2,z3,z4,z5,z7]),(0,[z386,z1,z2,z3,z4,z5,z7]),(0,[z1,z190,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z387,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z388])],[(0,[z1,z389,z2,z3,z4,z5,z7])],[(1,[z1,z2,z3,z4,z216,z5])],[(0,[z30,z1,z41,z3,z4,z5,z7]),(0,[z114,z1,z195,z3,z4,z5,z7])],[(0,[z1,z23,z3,z189,z4,z5,z7]),(0,[z1,z2,z142,z3,z4,z5,z7]),(0,[z1,z390,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z391]),(1,[z1,z43,z99,z4,z5,z7])],[(0,[z1,z392,z2,z3,z4,z5,z7]),(0,[z149,z1,z2,z3,z4,z5,z7])],[(0,[z1,z41,z3,z4,z5,z7,z34]),(0,[z1,z2,z3,z393,z4,z5,z7]),(1,[z1,z394,z3,z4,z5,z7]),(0,[z395,z1,z2,z3,z4,z5,z7]),(1,[z1,z2,z3,z338,z4,z5]),(1,[z1,z2,z3,z91,z156,z4])],[(1,[z14,z23,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z396,z5,z7]),(0,[z397,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z351,z4,z5,z150])],[(1,[z41,z23,z3,z4,z5,z7]),(0,[z14,z2,z3,z4,z5,z7,z20]),(0,[z1,z2,z3,z398,z4,z5,z7]),(0,[z37,z1,z3,z4,z5,z7,z48]),(0,[z1,z2,z3,z399,z4,z5,z7])],[(0,[z1,z43,z104,z3,z4,z5,z7]),(0,[z1,z103,z2,z3,z4,z5,z7]),(1,[z2,z3,z270,z4,z5,z7])]],
   [[(0,[z1,z2,z4,z5,z7,z400,z12])],[(0,[z2,z128,z3,z56,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z401,z7])],[(0,[z1,z2,z402,z3,z4,z5,z7]),(0,[z1,z2,z71,z3,z4,z5,z7]),(0,[z1,z103,z3,z4,z5,z174,z7]),(0,[z1,z2,z3,z403,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z404,z7]),(0,[z37,z1,z3,z4,z63,z5,z7]),(0,[z75,z2,z61,z3,z4,z5,z7])],[(0,[z1,z2,z3,z17,z4,z5,z7]),(0,[z14,z1,z2,z3,z4,z5,z164]),(0,[z87,z1,z394,z3,z4,z5,z7]),(0,[z1,z2,z3,z299,z4,z5,z7])],[(0,[z16,z2,z3,z4,z5,z7,z34]),(0,[z1,z3,z28,z4,z5,z7,z20]),(0,[z1,z2,z50,z3,z4,z5,z198])],[(0,[z1,z23,z3,z4,z5,z7,z34]),(0,[z2,z3,z4,z5,z38,z7,z34]),(1,[z1,z405,z3,z4,z5,z7]),(0,[z1,z165,z2,z50,z4,z5,z7])],[(0,[z1,z23,z3,z4,z5,z49,z7]),(0,[z1,z406,z2,z3,z4,z5,z7]),(0,[z1,z3,z112,z4,z5,z223,z7]),(0,[z1,z3,z28,z4,z5,z7,z191])],[(0,[z1,z2,z3,z4,z407,z5,z7]),(0,[z1,z3,z22,z28,z4,z5,z7]),(0,[z1,z2,z50,z3,z4,z63,z5])],[(0,[z1,z19,z23,z3,z4,z5,z7]),(0,[z2,z3,z393,z17,z4,z5,z7]),(0,[z2,z3,z17,z4,z82,z5,z7]),(0,[z1,z46,z2,z3,z4,z5,z20])],[(0,[z1,z2,z3,z4,z5,z34,z12]),(0,[z1,z408,z2,z3,z4,z5,z7]),(0,[z1,z307,z3,z4,z5,z66,z7])],[(0,[z1,z23,z3,z4,z173,z5,z7]),(0,[z1,z2,z3,z409,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z410,z7])],[(0,[z2,z23,z3,z4,z5,z38,z7]),(1,[z40,z41,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z411,z7])],[(0,[z1,z2,z3,z412,z4,z5,z7]),(0,[z413,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z414,z4,z5,z7])],[(0,[z1,z2,z4,z5,z7,z415,z150])],[(0,[z1,z2,z3,z79,z22,z5,z7])]],
   [[(0,[z151,z1,z2,z3,z4,z5,z7]),(0,[z416,z1,z2,z3,z4,z5,z7])],[(0,[z417,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z418,z4,z5,z7]),(0,[z1,z2,z3,z419,z4,z5,z7])],[(1,[z1,z2,z3,z4,z5,z274])],[(0,[z40,z37,z1,z3,z4,z5,z7]),(0,[z2,z3,z56,z4,z5,z38,z7]),(0,[z1,z3,z28,z4,z187,z5,z7]),(0,[z1,z165,z2,z4,z5,z7,z198])],[(0,[z1,z41,z3,z4,z5,z420,z7])],[(0,[z14,z2,z3,z4,z5,z7,z198]),(0,[z2,z3,z93,z17,z4,z5,z7]),(0,[z1,z2,z3,z421,z4,z5,z7])],[(0,[z1,z2,z3,z156,z4,z97,z7]),(0,[z1,z217,z3,z4,z57,z5,z7])],[(0,[z1,z2,z3,z4,z5,z60,z7]),(0,[z1,z348,z2,z3,z4,z5,z7]),(0,[z422,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z423,z4,z5,z7])],[(0,[z221,z1,z41,z3,z4,z5,z7]),(0,[z1,z36,z3,z4,z187,z5,z7]),(0,[z1,z2,z3,z4,z82,z5,z7])],[(1,[z1,z2,z3,z4,z283,z7])],[(0,[z1,z2,z3,z4,z424,z5,z7]),(1,[z2,z3,z17,z4,z5,z7])],[(0,[z1,z2,z3,z56,z4,z5,z7]),(0,[z1,z425,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z82,z5,z7,z12]),(0,[z1,z2,z3,z156,z4,z63,z5]),(0,[z1,z2,z3,z91,z4,z5,z48])],[(0,[z426,z14,z2,z3,z4,z5,z7]),(0,[z0,z2,z3,z4,z97,z5,z7]),(0,[z1,z3,z28,z4,z5,z7,z198]),(0,[z1,z2,z3,z427,z4,z5,z7]),(0,[z1,z2,z50,z3,z11,z4,z5])],[(0,[z1,z2,z3,z4,z5,z428,z7]),(0,[z1,z3,z28,z4,z57,z5,z7]),(0,[z1,z2,z3,z4,z429,z5,z7]),(0,[z30,z1,z165,z2,z4,z5,z7]),(0,[z1,z430,z2,z3,z4,z5,z7])],[(1,[z1,z165,z2,z4,z5,z198]),(0,[z1,z165,z2,z3,z91,z4,z5])],[(0,[z1,z41,z99,z3,z4,z5,z7]),(0,[z14,z2,z21,z3,z4,z5,z7]),(0,[z14,z2,z3,z4,z5,z7,z150]),(0,[z37,z1,z3,z112,z4,z5,z7]),(0,[z431,z1,z2,z3,z4,z5,z7])]],
   [[(0,[z14,z37,z1,z3,z4,z5,z7]),(0,[z1,z2,z3,z432,z4,z5,z7])],[(0,[z1,z23,z50,z3,z4,z5,z7]),(0,[z1,z41,z3,z4,z5,z174,z7]),(0,[z37,z1,z3,z4,z97,z5,z7]),(1,[z1,z2,z61,z118,z5,z7]),(0,[z433,z1,z2,z3,z4,z5,z7])],[(0,[z1,z23,z3,z28,z4,z5,z7]),(0,[z87,z2,z3,z17,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z292]),(1,[z1,z70,z3,z4,z5,z7])],[(0,[z1,z2,z3,z434,z4,z5,z7]),(0,[z37,z1,z80,z3,z4,z5,z7]),(0,[z37,z1,z3,z4,z5,z223,z7]),(0,[z1,z46,z2,z3,z4,z63,z5]),(0,[z1,z372,z2,z4,z5,z7,z12])],[(0,[z14,z1,z2,z3,z105,z5,z7]),(0,[z37,z1,z3,z4,z105,z5,z7]),(0,[z1,z2,z3,z4,z435,z5,z7]),(0,[z1,z2,z3,z4,z5,z436,z7])],[(0,[z437,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z21,z3,z4,z44,z7])],[(0,[z1,z2,z3,z4,z5,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z438])],[(0,[z14,z2,z3,z4,z97,z5,z7]),(1,[z332,z2,z3,z4,z5,z7])],[],[(0,[z1,z2,z128,z3,z4,z5,z7]),(0,[z14,z2,z3,z4,z5,z223,z7]),(0,[z1,z2,z3,z4,z5,z439,z7])],[(1,[z14,z146,z3,z4,z5,z7]),(0,[z1,z2,z3,z440,z4,z5,z7]),(0,[z441,z37,z1,z3,z4,z5,z7])],[(0,[z87,z1,z23,z3,z4,z5,z7]),(1,[z1,z2,z3,z11,z5,z12])],[(0,[z1,z2,z3,z442,z4,z5,z7]),(0,[z1,z41,z3,z22,z4,z5,z7]),(0,[z443,z1,z2,z3,z4,z5,z7]),(1,[z1,z444,z3,z4,z5,z7])],[(0,[z1,z2,z445,z3,z4,z5,z7]),(0,[z2,z128,z3,z17,z4,z5,z7])],[(0,[z1,z2,z3,z3,z4,z5,z7]),(0,[z37,z1,z3,z4,z5,z159,z7]),(0,[z1,z2,z3,z4,z5,z7,z446])],[(0,[z1,z23,z3,z4,z5,z447,z7]),(0,[z1,z2,z405,z3,z4,z5,z7]),(0,[z1,z2,z3,z118,z4,z5,z7]),(0,[z1,z2,z3,z4,z448,z5,z7])]],
   [[(0,[z14,z2,z3,z4,z5,z66,z7]),(0,[z1,z2,z3,z4,z63,z97,z7])],[(0,[z27,z1,z2,z3,z105,z5,z7]),(0,[z2,z3,z17,z4,z5,z31,z7]),(0,[z1,z2,z3,z4,z63,z7,z48])],[(0,[z1,z23,z61,z3,z4,z5,z7]),(0,[z37,z1,z43,z3,z4,z5,z7]),(0,[z204,z1,z2,z3,z4,z5,z7]),(0,[z1,z265,z61,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z449,z7]),(0,[z1,z2,z3,z450,z4,z5,z7]),(0,[z1,z50,z3,z451,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z7,z130]),(0,[z2,z3,z452,z17,z4,z5,z7]),(0,[z1,z2,z3,z22,z4,z7,z150])],[(0,[z37,z83,z1,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z453,z7]),(1,[z1,z2,z3,z4,z404,z7]),(0,[z1,z454,z2,z3,z4,z5,z7]),(0,[z1,z2,z50,z3,z4,z5,z135]),(0,[z37,z1,z2,z3,z28,z5,z7]),(0,[z151,z1,z2,z4,z44,z5,z7])],[(0,[z14,z2,z3,z93,z4,z5,z7]),(0,[z1,z3,z28,z4,z5,z66,z7])],[(0,[z37,z1,z103,z3,z4,z5,z7])],[(0,[z1,z2,z3,z455,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z456,z7]),(0,[z151,z1,z2,z61,z4,z5,z7]),(0,[z457,z1,z2,z3,z4,z5,z7])],[(0,[z1,z458,z23,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z459,z7]),(0,[z1,z165,z2,z128,z4,z5,z7]),(1,[z37,z1,z3,z28,z5,z7]),(0,[z1,z460,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z461,z4,z5,z7]),(0,[z37,z87,z1,z3,z4,z5,z7]),(0,[z37,z1,z3,z4,z5,z7,z20])],[(0,[z1,z2,z3,z462,z4,z5,z7]),(0,[z1,z103,z3,z28,z4,z5,z7])],[(0,[z463,z1,z2,z3,z4,z5,z7]),(0,[z464,z1,z2,z3,z4,z5,z7]),(0,[z1,z99,z3,z4,z162,z5,z7]),(0,[z1,z2,z3,z4,z5,z465,z7]),(0,[z30,z1,z2,z3,z4,z44,z7])],[(0,[z1,z358,z41,z3,z4,z5,z7]),(0,[z1,z2,z3,z466,z4,z5,z7]),(1,[z192,z2,z3,z4,z5,z7]),(0,[z1,z346,z2,z3,z4,z5,z7]),(0,[z1,z2,z467,z3,z4,z5,z7])],[(0,[z1,z41,z3,z4,z5,z7,z48]),(0,[z1,z19,z2,z3,z4,z5,z7])]],
   [[(0,[z37,z1,z3,z91,z4,z5,z7]),(0,[z1,z2,z3,z468,z4,z5,z7]),(0,[z469,z2,z3,z4,z5,z7,z12])],[(0,[z14,z151,z2,z3,z4,z5,z7])],[(0,[z83,z1,z2,z3,z4,z110,z7]),(0,[z1,z2,z3,z4,z82,z5,z34]),(0,[z1,z2,z3,z79,z5,z7,z150])],[(0,[z1,z1,z2,z3,z4,z5,z7]),(0,[z2,z3,z17,z4,z5,z38,z7]),(0,[z1,z103,z99,z3,z4,z5,z7])],[(0,[z1,z41,z3,z4,z63,z5,z7]),(0,[z1,z41,z3,z4,z173,z5,z7]),(0,[z1,z3,z28,z4,z5,z7,z12]),(0,[z1,z2,z3,z4,z162,z5,z7])],[(0,[z1,z2,z3,z4,z5,z470,z7]),(0,[z2,z3,z17,z4,z44,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z471]),(0,[z1,z2,z3,z472,z4,z5,z7])],[(0,[z1,z2,z473,z3,z4,z5,z7]),(0,[z14,z30,z2,z3,z4,z5,z7]),(0,[z14,z2,z3,z91,z4,z5,z7]),(0,[z1,z2,z4,z5,z181,z174,z7])],[],[],[(0,[z1,z23,z3,z4,z5,z7,z48]),(0,[z37,z1,z3,z4,z187,z5,z7]),(0,[z30,z1,z2,z3,z79,z4,z7]),(0,[z1,z2,z3,z4,z474,z5,z7])],[(0,[z1,z2,z3,z4,z475,z5,z7]),(0,[z14,z2,z3,z11,z4,z5,z7]),(0,[z413,z1,z3,z28,z4,z5,z7]),(0,[z1,z2,z3,z368,z4,z57,z7]),(0,[z1,z2,z4,z44,z5,z66,z7])],[(0,[z1,z2,z476,z3,z4,z5,z7]),(0,[z1,z2,z3,z477,z4,z5,z7]),(0,[z1,z2,z3,z91,z4,z63,z7])],[(0,[z14,z2,z3,z4,z5,z135,z7])],[(1,[z14,z2,z15,z4,z5,z7])],[(0,[z1,z23,z3,z4,z63,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z478])],[(0,[z1,z2,z128,z4,z44,z5,z7]),(0,[z14,z2,z3,z4,z187,z5,z7])]],
   [[(0,[z1,z1,z23,z3,z4,z5,z7]),(0,[z1,z385,z41,z3,z4,z5,z7]),(0,[z479,z14,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z480,z7])],[(0,[z1,z2,z3,z4,z481,z5,z7]),(0,[z1,z2,z3,z4,z482,z5,z7]),(0,[z483,z1,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z38,z7]),(0,[z1,z484,z2,z3,z4,z5,z7]),(0,[z37,z1,z3,z4,z5,z7,z198])],[(0,[z1,z3,z28,z4,z5,z135,z7]),(0,[z37,z30,z1,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z485,z7]),(1,[z1,z3,z451,z4,z5,z7]),(0,[z1,z371,z3,z4,z63,z5,z7]),(0,[z1,z2,z3,z486,z4,z5,z7])],[(0,[z83,z1,z2,z128,z4,z5,z7]),(0,[z16,z1,z2,z3,z4,z5,z135])],[(0,[z1,z2,z444,z3,z4,z5,z7]),(0,[z2,z50,z3,z17,z4,z5,z7]),(0,[z1,z2,z3,z4,z38,z7,z150]),(0,[z1,z2,z3,z4,z487,z5,z7]),(0,[z30,z1,z2,z21,z4,z5,z7])],[],[(0,[z1,z2,z3,z488,z4,z5,z7])],[(0,[z30,z1,z19,z2,z4,z5,z7]),(0,[z339,z2,z3,z4,z82,z5,z7])],[(1,[z1,z2,z3,z4,z5,z7]),(0,[z1,z103,z41,z3,z4,z5,z7]),(0,[z14,z2,z3,z4,z57,z5,z7]),(1,[z1,z2,z3,z79,z7,z150])],[(0,[z1,z41,z50,z3,z4,z5,z7]),(0,[z1,z2,z3,z489,z4,z5,z7]),(0,[z1,z2,z3,z490,z4,z7,z12]),(0,[z1,z2,z3,z156,z4,z7,z48])],[(0,[z1,z41,z3,z28,z4,z5,z7]),(0,[z114,z1,z2,z128,z4,z5,z7]),(0,[z14,z2,z3,z4,z4,z5,z7]),(0,[z1,z2,z50,z3,z91,z4,z5])],[(0,[z37,z1,z21,z3,z4,z5,z7]),(0,[z37,z1,z3,z4,z5,z7,z150]),(0,[z1,z46,z104,z3,z4,z5,z7])],[(0,[z1,z2,z3,z338,z4,z57,z5])],[(0,[z1,z2,z3,z4,z5,z7,z219]),(0,[z2,z476,z3,z17,z4,z5,z7]),(1,[z1,z491,z3,z4,z5,z7]),(0,[z30,z1,z2,z3,z4,z97,z7]),(0,[z492,z37,z1,z3,z4,z5,z7]),(0,[z1,z2,z3,z493,z4,z5,z7]),(0,[z1,z2,z3,z4,z315,z5,z7])],[(0,[z494,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z495,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z496])]],
   [[(0,[z1,z41,z3,z112,z4,z5,z7]),(0,[z497,z2,z3,z17,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z498])],[(0,[z1,z499,z23,z3,z4,z5,z7]),(0,[z1,z41,z3,z4,z131,z5,z7]),(0,[z1,z406,z41,z3,z4,z5,z7]),(0,[z1,z500,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z501,z4,z5,z7]),(1,[z68,z2,z3,z4,z38,z7]),(0,[z87,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z502,z3,z4,z5,z7]),(1,[z1,z2,z3,z490,z4,z7])],[(0,[z2,z3,z11,z17,z4,z5,z7]),(0,[z1,z3,z28,z4,z4,z5,z7]),(0,[z1,z80,z3,z28,z4,z5,z7])],[(0,[z1,z2,z3,z4,z63,z5,z135]),(0,[z1,z2,z3,z4,z5,z7,z503])],[(0,[z1,z2,z3,z504,z4,z5,z7]),(0,[z1,z505,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z506,z5,z7]),(1,[z1,z36,z3,z4,z5,z7])],[(0,[z1,z41,z3,z4,z105,z5,z7]),(0,[z1,z19,z2,z4,z44,z5,z7]),(1,[z314,z2,z3,z4,z5,z7])],[(1,[z1,z23,z3,z4,z5,z7]),(0,[z40,z41,z2,z3,z4,z5,z7])],[(1,[z1,z2,z462,z4,z5,z7]),(0,[z1,z507,z2,z3,z4,z5,z7]),(0,[z1,z80,z3,z112,z4,z5,z7]),(0,[z508,z1,z2,z3,z4,z5,z7]),(0,[z51,z1,z2,z3,z4,z5,z7])],[(0,[z1,z2,z394,z3,z4,z5,z7]),(0,[z1,z3,z163,z28,z4,z5,z7])],[(0,[z1,z3,z189,z17,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z509]),(0,[z1,z2,z3,z510,z4,z5,z7]),(0,[z1,z372,z2,z3,z4,z5,z7])],[(0,[z1,z23,z3,z112,z4,z5,z7]),(0,[z151,z1,z41,z3,z4,z5,z7]),(0,[z1,z511,z2,z3,z4,z5,z7])],[(0,[z1,z41,z61,z3,z4,z5,z7]),(0,[z14,z83,z2,z3,z4,z5,z7]),(0,[z1,z512,z2,z3,z4,z5,z7]),(0,[z1,z2,z50,z4,z5,z66,z7]),(0,[z155,z1,z2,z3,z4,z5,z7])],[(0,[z1,z3,z56,z28,z4,z5,z7]),(0,[z83,z1,z139,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z513,z7]),(0,[z1,z3,z208,z28,z4,z5,z7])],[(0,[z1,z41,z3,z514,z4,z5,z7]),(0,[z1,z41,z3,z156,z4,z5,z7]),(0,[z2,z3,z17,z4,z5,z7,z515]),(0,[z1,z2,z3,z4,z516,z5,z7]),(0,[z37,z1,z3,z4,z5,z66,z7])],[(0,[z1,z165,z2,z56,z4,z5,z7])],[(0,[z1,z23,z3,z4,z105,z5,z7]),(1,[z1,z316,z3,z4,z5,z7]),(1,[z1,z2,z3,z517,z4,z7])]],
   [[(0,[z1,z458,z2,z3,z4,z5,z7]),(1,[z1,z3,z381,z4,z5,z7]),(1,[z14,z3,z28,z4,z5,z7]),(0,[z87,z2,z3,z4,z5,z38,z7]),(0,[z30,z25,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z518,z4,z5,z7])],[(0,[z14,z87,z2,z3,z4,z5,z7])],[(0,[z14,z14,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z123,z5,z7])],[(0,[z14,z41,z2,z3,z4,z5,z7]),(0,[z1,z519,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z520,z5,z7]),(1,[z1,z2,z3,z4,z5,z521]),(0,[z1,z2,z99,z4,z5,z66,z7]),(0,[z1,z2,z3,z4,z5,z522,z7]),(0,[z1,z2,z523,z3,z4,z5,z7]),(0,[z1,z2,z3,z524,z4,z5,z7])],[(0,[z1,z2,z3,z4,z525,z5,z7]),(0,[z37,z1,z259,z3,z4,z5,z7]),(0,[z37,z1,z3,z93,z4,z5,z7]),(0,[z1,z361,z3,z28,z4,z5,z7]),(0,[z1,z526,z2,z3,z4,z5,z7]),(0,[z1,z2,z21,z3,z79,z4,z7])],[(1,[z1,z104,z3,z4,z162,z7]),(0,[z1,z2,z3,z517,z4,z5,z7]),(1,[z469,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z527,z7])],[(0,[z1,z2,z3,z4,z187,z97,z7]),(0,[z1,z46,z2,z3,z91,z4,z5])],[(0,[z1,z23,z3,z156,z4,z5,z7]),(1,[z14,z178,z3,z4,z5,z7])],[(0,[z1,z41,z41,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z528,z7]),(0,[z83,z1,z2,z3,z4,z404,z7]),(0,[z27,z1,z444,z3,z4,z5,z7]),(0,[z1,z3,z28,z4,z345,z5,z7]),(0,[z1,z2,z3,z529,z4,z5,z7])],[(1,[z1,z62,z2,z4,z5,z7]),(0,[z1,z3,z4,z82,z94,z5,z7])],[(0,[z14,z80,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z530,z4,z5,z7]),(0,[z1,z80,z43,z3,z4,z5,z7]),(0,[z37,z1,z3,z4,z5,z7,z12]),(0,[z1,z2,z3,z531,z4,z5,z7]),(0,[z1,z2,z3,z4,z532,z5,z7])],[(0,[z87,z0,z2,z3,z4,z5,z7])],[(1,[z14,z37,z3,z4,z5,z7]),(0,[z19,z2,z3,z17,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z515]),(0,[z1,z2,z533,z3,z4,z5,z7]),(0,[z1,z2,z3,z451,z4,z5,z7]),(0,[z1,z2,z534,z3,z4,z5,z7])],[(0,[z14,z2,z3,z4,z5,z7,z164]),(0,[z0,z1,z405,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z535,z5,z7]),(0,[z1,z3,z4,z187,z129,z5,z7])],[(0,[z14,z2,z3,z4,z5,z283,z7]),(0,[z1,z2,z3,z536,z4,z5,z7])],[(0,[z1,z80,z41,z3,z4,z5,z7]),(0,[z1,z2,z537,z3,z4,z5,z7]),(1,[z3,z189,z17,z4,z5,z7]),(0,[z1,z2,z3,z4,z538,z5,z7]),(0,[z37,z1,z2,z3,z173,z5,z7]),(0,[z151,z30,z1,z2,z4,z5,z7]),(1,[z1,z3,z81,z4,z5,z7])]],
   [[(1,[z0,z23,z3,z4,z5,z7]),(0,[z14,z2,z3,z4,z5,z7,z12]),(0,[z1,z165,z2,z3,z93,z4,z5]),(0,[z539,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z415]),(0,[z1,z2,z3,z4,z540,z5,z7])],[(0,[z541,z1,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z542,z4,z5,z7]),(0,[z1,z543,z2,z3,z4,z5,z7]),(0,[z1,z165,z2,z118,z4,z5,z7]),(0,[z1,z2,z3,z544,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z31,z7]),(0,[z339,z1,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z7,z545]),(0,[z546,z1,z2,z3,z4,z5,z7])],[(0,[z426,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z547]),(0,[z1,z2,z3,z548,z4,z5,z7]),(1,[z1,z182,z3,z4,z5,z7])],[(0,[z1,z23,z3,z4,z5,z7,z20]),(0,[z1,z2,z118,z4,z44,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z549]),(0,[z1,z182,z3,z4,z5,z7,z12])],[(0,[z37,z1,z3,z11,z4,z5,z7])],[(0,[z83,z1,z2,z56,z4,z5,z7]),(0,[z1,z103,z80,z3,z4,z5,z7]),(1,[z2,z3,z4,z123,z5,z7]),(0,[z1,z550,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z93,z11,z5,z7])],[(0,[z1,z2,z21,z3,z4,z97,z7]),(0,[z37,z1,z3,z4,z5,z135,z7]),(0,[z1,z365,z2,z3,z4,z5,z7]),(1,[z1,z303,z2,z4,z5,z7])],[(0,[z551,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z552,z4,z5,z7]),(1,[z1,z52,z3,z28,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z553]),(0,[z1,z70,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z15,z4,z5,z7]),(0,[z1,z554,z2,z3,z4,z5,z7]),(0,[z87,z1,z2,z3,z4,z5,z34]),(0,[z1,z3,z28,z118,z4,z5,z7]),(0,[z555,z1,z2,z3,z4,z5,z7]),(0,[z332,z1,z2,z3,z4,z5,z7])],[(0,[z2,z3,z118,z17,z4,z5,z7]),(0,[z1,z2,z556,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z557,z7])],[(1,[z14,z41,z3,z4,z5,z7]),(0,[z558,z1,z2,z3,z4,z5,z7])],[(0,[z1,z165,z23,z3,z4,z5,z7]),(1,[z14,z2,z84,z4,z5,z7]),(0,[z1,z2,z3,z559,z4,z5,z7]),(0,[z1,z2,z3,z4,z560,z5,z7]),(0,[z1,z2,z3,z4,z561,z5,z7])],[(0,[z1,z2,z23,z3,z4,z5,z7]),(0,[z40,z2,z3,z17,z4,z5,z7]),(0,[z562,z1,z2,z3,z4,z5,z7]),(0,[z114,z1,z2,z56,z4,z5,z7]),(0,[z2,z3,z156,z17,z4,z5,z7]),(0,[z37,z1,z3,z296,z4,z5,z7]),(0,[z1,z2,z3,z4,z185,z5,z7])]],
   [[(0,[z2,z3,z563,z17,z4,z5,z7]),(0,[z2,z3,z17,z4,z564,z5,z7]),(0,[z16,z1,z115,z3,z4,z5,z7]),(0,[z151,z1,z3,z28,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z565])],[(0,[z1,z128,z3,z28,z4,z5,z7]),(0,[z0,z2,z3,z17,z4,z5,z7]),(0,[z52,z327,z2,z3,z4,z5,z7]),(1,[z1,z3,z4,z160,z5,z7]),(0,[z1,z2,z3,z4,z566,z5,z7])],[(0,[z1,z2,z3,z4,z5,z567,z7])],[(1,[z1,z146,z3,z4,z5,z7]),(0,[z314,z1,z2,z3,z4,z5,z7])],[(0,[z1,z23,z3,z4,z187,z5,z7]),(0,[z1,z2,z3,z4,z290,z5,z7]),(0,[z14,z1,z2,z3,z4,z5,z274])],[(0,[z1,z2,z128,z61,z4,z5,z7]),(0,[z1,z2,z3,z4,z568,z5,z7]),(0,[z1,z2,z112,z4,z5,z66,z7]),(0,[z1,z165,z2,z3,z4,z5,z223])],[(0,[z222,z14,z2,z3,z4,z5,z7]),(0,[z37,z1,z3,z4,z57,z5,z7])],[(0,[z1,z499,z2,z3,z4,z5,z7]),(0,[z14,z103,z2,z3,z4,z5,z7]),(0,[z2,z99,z3,z17,z4,z5,z7]),(0,[z37,z1,z104,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z44,z5,z7]),(1,[z1,z347,z3,z4,z5,z7])],[(0,[z40,z1,z23,z3,z4,z5,z7]),(0,[z1,z2,z569,z3,z4,z5,z7]),(0,[z37,z1,z3,z4,z4,z5,z7]),(0,[z1,z2,z3,z4,z570,z5,z7]),(0,[z1,z2,z3,z490,z4,z5,z7])],[(0,[z1,z19,z41,z3,z4,z5,z7]),(0,[z87,z1,z2,z376,z4,z5,z7]),(1,[z1,z348,z3,z4,z5,z7]),(0,[z147,z37,z1,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z571])],[(0,[z0,z1,z23,z3,z4,z5,z7]),(1,[z1,z2,z3,z4,z5,z572]),(0,[z1,z2,z3,z4,z5,z573,z7])],[(0,[z14,z1,z2,z3,z4,z283,z7]),(0,[z1,z2,z3,z574,z4,z5,z7]),(0,[z575,z1,z2,z3,z4,z5,z7]),(0,[z1,z347,z3,z4,z5,z7,z150]),(0,[z469,z1,z2,z3,z4,z5,z7])],[(0,[z14,z2,z3,z17,z4,z5,z7]),(1,[z27,z2,z3,z17,z5,z7]),(0,[z37,z37,z1,z3,z4,z5,z7])],[(0,[z1,z23,z3,z4,z5,z7,z198]),(0,[z1,z41,z21,z3,z4,z5,z7]),(0,[z1,z41,z3,z4,z5,z7,z150]),(0,[z1,z576,z2,z3,z4,z5,z7]),(0,[z37,z1,z19,z3,z4,z5,z7]),(0,[z577,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z578,z7])],[(0,[z1,z2,z3,z579,z4,z5,z7])],[(0,[z580,z1,z2,z3,z4,z5,z7]),(0,[z83,z2,z3,z17,z4,z5,z7]),(1,[z365,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z79,z156,z4,z7])]],
   [[(0,[z1,z2,z3,z91,z4,z5,z135]),(0,[z1,z3,z28,z4,z162,z5,z7]),(0,[z1,z2,z3,z4,z581,z5,z7]),(0,[z1,z3,z4,z5,z223,z7,z20])],[(1,[z1,z2,z3,z4,z5,z480]),(0,[z1,z103,z2,z3,z4,z174,z7]),(0,[z1,z2,z3,z4,z5,z7,z582])],[(0,[z1,z2,z3,z4,z5,z583,z7]),(0,[z1,z2,z4,z5,z66,z7,z198])],[(0,[z1,z584,z2,z3,z4,z5,z7]),(0,[z1,z3,z28,z17,z4,z5,z7]),(0,[z1,z2,z3,z585,z4,z5,z7])],[(0,[z586,z1,z2,z3,z4,z5,z7]),(0,[z37,z1,z3,z4,z5,z331,z7])],[(0,[z587,z1,z2,z3,z4,z5,z7]),(0,[z14,z1,z23,z3,z4,z5,z7]),(0,[z1,z41,z3,z4,z97,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z588]),(0,[z37,z1,z165,z3,z4,z5,z7]),(0,[z369,z1,z2,z3,z4,z5,z7])],[(0,[z114,z2,z3,z17,z4,z5,z7]),(1,[z1,z3,z220,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z589]),(0,[z1,z2,z3,z93,z4,z63,z5])],[(0,[z1,z23,z21,z3,z4,z5,z7]),(0,[z1,z23,z3,z4,z5,z7,z150]),(0,[z1,z41,z3,z4,z5,z223,z7]),(0,[z1,z2,z3,z590,z4,z5,z7]),(1,[z2,z3,z4,z566,z5,z7])],[(0,[z83,z1,z23,z3,z4,z5,z7]),(0,[z0,z2,z3,z56,z4,z5,z7]),(0,[z591,z1,z2,z3,z4,z5,z7])],[(0,[z592,z1,z2,z3,z4,z5,z7]),(0,[z27,z2,z3,z17,z4,z5,z7]),(1,[z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z593,z5,z7]),(0,[z1,z3,z4,z5,z66,z7,z260])],[(0,[z1,z491,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z594,z5,z7])],[(0,[z1,z2,z595,z3,z4,z5,z7]),(0,[z1,z2,z596,z3,z4,z5,z7]),(1,[z1,z2,z4,z5,z7,z415]),(0,[z597,z1,z2,z3,z4,z5,z7])],[(1,[z114,z2,z56,z4,z5,z7]),(0,[z2,z3,z17,z4,z5,z7,z598])],[(0,[z37,z1,z3,z56,z4,z5,z7]),(0,[z1,z2,z3,z4,z97,z7,z150])],[(0,[z1,z497,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z599,z7]),(1,[z1,z2,z3,z22,z187,z7])],[(0,[z114,z1,z23,z3,z4,z5,z7]),(0,[z1,z23,z3,z4,z97,z5,z7]),(0,[z600,z14,z2,z3,z4,z5,z7]),(0,[z1,z601,z2,z3,z4,z5,z7]),(0,[z1,z165,z2,z3,z4,z5,z66])]],
   [[(0,[z1,z584,z23,z3,z4,z5,z7]),(0,[z492,z14,z2,z3,z4,z5,z7]),(0,[z14,z2,z3,z4,z82,z5,z7]),(0,[z1,z2,z3,z4,z602,z5,z7])],[(1,[z1,z3,z189,z4,z5,z7]),(0,[z1,z23,z3,z4,z5,z223,z7]),(0,[z1,z2,z3,z4,z5,z603,z7]),(0,[z1,z2,z61,z3,z118,z5,z7]),(1,[z1,z3,z4,z5,z7,z74])],[(0,[z27,z1,z23,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z320,z5,z7])],[(0,[z14,z2,z3,z56,z4,z5,z7]),(0,[z1,z2,z604,z3,z4,z5,z7])],[(0,[z68,z2,z3,z17,z4,z5,z7])],[(0,[z104,z2,z3,z17,z4,z5,z7]),(0,[z68,z1,z491,z3,z4,z5,z7])],[(0,[z108,z2,z3,z17,z4,z5,z7]),(1,[z1,z2,z15,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z605])],[(0,[z14,z68,z2,z3,z4,z5,z7]),(0,[z172,z1,z2,z3,z4,z5,z7]),(0,[z1,z3,z28,z4,z82,z5,z7])],[(0,[z1,z23,z3,z4,z5,z66,z7]),(0,[z1,z2,z3,z4,z5,z606,z7]),(0,[z1,z2,z3,z4,z5,z7,z607]),(1,[z1,z3,z4,z608,z5,z7])],[(0,[z479,z1,z2,z3,z4,z5,z7]),(1,[z3,z28,z17,z4,z5,z7]),(0,[z2,z3,z17,z4,z5,z174,z7]),(1,[z1,z143,z3,z4,z5,z7]),(0,[z1,z2,z3,z609,z4,z5,z7]),(0,[z1,z50,z3,z28,z4,z5,z7]),(0,[z1,z2,z3,z11,z4,z63,z5]),(1,[z1,z161,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z610,z5,z7]),(0,[z1,z2,z3,z4,z160,z5,z7])],[(0,[z87,z1,z41,z3,z4,z5,z7]),(0,[z27,z1,z316,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z598]),(1,[z1,z19,z112,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z7,z7]),(0,[z1,z3,z93,z28,z4,z5,z7]),(0,[z1,z3,z4,z63,z608,z5,z7])],[(0,[z68,z1,z23,z3,z4,z5,z7]),(0,[z114,z2,z3,z56,z4,z5,z7]),(0,[z1,z2,z3,z611,z4,z5,z7]),(0,[z1,z2,z50,z3,z93,z4,z5])],[(0,[z1,z2,z3,z352,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z612,z7])],[(0,[z108,z1,z23,z3,z4,z5,z7]),(0,[z1,z23,z3,z93,z4,z5,z7]),(0,[z1,z41,z3,z4,z5,z7,z20]),(0,[z14,z1,z2,z3,z17,z5,z7]),(0,[z1,z2,z3,z613,z4,z5,z7]),(0,[z1,z43,z2,z3,z4,z5,z7]),(0,[z1,z19,z3,z28,z4,z5,z7])]],
   [[],[(0,[z14,z2,z128,z3,z4,z5,z7]),(0,[z1,z104,z3,z4,z162,z5,z7]),(1,[z151,z1,z2,z57,z5,z7]),(0,[z1,z2,z3,z79,z4,z5,z7])],[],[(0,[z1,z2,z3,z563,z4,z5,z7]),(1,[z1,z233,z3,z4,z5,z7]),(0,[z30,z1,z218,z3,z4,z5,z7])],[(0,[z1,z41,z3,z91,z4,z5,z7]),(0,[z83,z2,z128,z3,z4,z5,z7]),(0,[z37,z68,z1,z3,z4,z5,z7]),(0,[z1,z19,z3,z112,z4,z5,z7]),(0,[z1,z52,z2,z3,z4,z5,z7]),(0,[z1,z165,z2,z3,z4,z5,z7])],[(0,[z1,z2,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z614,z7]),(0,[z109,z37,z1,z3,z4,z5,z7]),(0,[z1,z2,z3,z615,z4,z5,z7]),(0,[z2,z3,z4,z82,z616,z5,z7])],[(0,[z617,z1,z2,z3,z4,z5,z7]),(1,[z37,z1,z3,z173,z5,z7]),(0,[z1,z3,z11,z28,z4,z5,z7]),(0,[z1,z80,z3,z4,z5,z7,z20])],[(0,[z14,z2,z3,z118,z4,z5,z7]),(0,[z52,z2,z3,z17,z4,z5,z7]),(0,[z1,z2,z618,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z619,z5,z7]),(0,[z1,z2,z3,z22,z187,z5,z7])],[(0,[z1,z186,z2,z3,z4,z5,z7]),(0,[z227,z37,z1,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z174,z7])],[(0,[z1,z2,z3,z91,z11,z4,z5])],[(0,[z1,z41,z3,z4,z5,z135,z7]),(1,[z1,z2,z3,z368,z4,z7])],[(0,[z1,z620,z2,z3,z4,z5,z7]),(0,[z80,z2,z3,z17,z4,z5,z7]),(0,[z1,z103,z3,z4,z5,z223,z7]),(0,[z1,z2,z3,z621,z4,z5,z7])],[(0,[z1,z43,z23,z3,z4,z5,z7]),(0,[z27,z1,z2,z3,z17,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z622]),(0,[z1,z623,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z126,z4,z5,z7]),(0,[z624,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z625]),(1,[z1,z2,z4,z5,z7,z582])],[(0,[z1,z41,z3,z4,z187,z5,z7])],[(0,[z40,z1,z2,z3,z4,z5,z7]),(0,[z1,z23,z3,z91,z4,z5,z7]),(0,[z1,z2,z3,z4,z626,z5,z7]),(0,[z1,z3,z4,z171,z57,z5,z7])],[(1,[z1,z313,z3,z4,z5,z7]),(0,[z1,z2,z3,z220,z4,z5,z7]),(0,[z1,z2,z3,z627,z4,z5,z7]),(0,[z1,z2,z3,z628,z4,z5,z7]),(0,[z1,z80,z2,z3,z4,z5,z20]),(0,[z2,z61,z3,z270,z4,z5,z7])]],
   [[(0,[z0,z1,z2,z3,z4,z5,z7])],[(0,[z1,z52,z23,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z629,z5,z7]),(0,[z1,z2,z3,z630,z4,z5,z7]),(0,[z103,z277,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z631,z4,z5,z7]),(0,[z151,z1,z165,z2,z4,z5,z7])],[(0,[z1,z23,z3,z11,z4,z5,z7]),(0,[z30,z1,z2,z128,z4,z5,z7]),(0,[z14,z37,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z632,z5,z7]),(0,[z1,z633,z2,z3,z4,z5,z7]),(0,[z1,z2,z50,z3,z4,z5,z223])],[(0,[z2,z3,z79,z17,z4,z5,z7]),(0,[z1,z2,z3,z634,z4,z5,z7])],[(0,[z1,z23,z3,z4,z5,z135,z7]),(1,[z1,z2,z376,z4,z5,z7])],[(0,[z1,z2,z3,z635,z4,z5,z7])],[(0,[z1,z41,z3,z4,z5,z7,z198]),(0,[z1,z2,z3,z4,z5,z7,z521]),(1,[z1,z2,z3,z4,z5,z90]),(0,[z37,z1,z3,z4,z162,z5,z7]),(0,[z1,z2,z336,z3,z4,z5,z7]),(1,[z1,z346,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z636,z7])],[(0,[z1,z41,z3,z4,z57,z5,z7]),(0,[z14,z19,z2,z3,z4,z5,z7]),(0,[z2,z3,z17,z4,z5,z7,z34]),(0,[z1,z19,z43,z3,z4,z5,z7]),(0,[z1,z2,z3,z517,z4,z57,z7]),(0,[z637,z1,z2,z3,z4,z5,z7])],[(0,[z1,z620,z23,z3,z4,z5,z7])],[(0,[z37,z1,z3,z17,z4,z5,z7]),(1,[z1,z3,z28,z4,z5,z7]),(1,[z1,z371,z3,z4,z5,z7])],[(0,[z638,z14,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z639,z5,z7]),(0,[z1,z640,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z74])],[(0,[z14,z1,z2,z3,z4,z5,z7]),(0,[z1,z178,z2,z3,z4,z5,z7]),(0,[z1,z103,z2,z3,z4,z162,z7])],[(0,[z1,z2,z3,z381,z4,z5,z7]),(0,[z14,z2,z3,z4,z162,z5,z7]),(0,[z2,z3,z17,z4,z173,z5,z7]),(1,[z1,z92,z3,z4,z5,z7])],[(0,[z40,z2,z3,z4,z5,z38,z7])],[(0,[z83,z1,z2,z3,z4,z5,z7]),(0,[z0,z1,z2,z462,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z641]),(0,[z1,z2,z3,z642,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z643,z7]),(0,[z1,z3,z28,z4,z5,z31,z7])]],
   [[(0,[z1,z1,z41,z3,z4,z5,z7]),(1,[z1,z178,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z644]),(0,[z1,z2,z3,z4,z5,z135,z12])],[(0,[z1,z23,z3,z4,z57,z5,z7]),(1,[z87,z2,z3,z4,z5,z135]),(0,[z87,z1,z3,z28,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z645]),(0,[z1,z2,z3,z4,z5,z646,z7]),(0,[z1,z647,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z608,z5,z7])],[(0,[z1,z2,z3,z4,z564,z5,z7]),(0,[z1,z2,z143,z3,z4,z5,z7]),(0,[z1,z2,z3,z648,z4,z5,z7])],[],[(0,[z1,z2,z3,z4,z107,z5,z7])],[(0,[z649,z1,z2,z3,z4,z5,z7]),(0,[z114,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z650,z5,z7]),(0,[z441,z1,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z7,z34]),(0,[z1,z2,z3,z4,z5,z7,z400])],[(0,[z1,z2,z3,z4,z651,z5,z7])],[(0,[z40,z0,z2,z3,z4,z5,z7]),(0,[z27,z1,z2,z3,z4,z5,z7])],[(0,[z1,z80,z2,z3,z4,z63,z5]),(1,[z1,z3,z4,z5,z7,z152])],[(0,[z14,z2,z3,z4,z5,z38,z7]),(0,[z0,z1,z2,z3,z4,z5,z521]),(0,[z1,z165,z2,z4,z44,z5,z7])],[(0,[z1,z2,z3,z4,z173,z5,z7]),(0,[z1,z2,z3,z652,z4,z5,z7]),(0,[z1,z2,z3,z81,z4,z5,z7]),(0,[z1,z653,z2,z3,z4,z5,z7])],[(0,[z1,z2,z233,z3,z4,z5,z7]),(0,[z1,z654,z2,z3,z4,z5,z7]),(0,[z37,z1,z52,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z212,z5,z7]),(0,[z1,z2,z3,z4,z655,z5,z7])],[(0,[z83,z2,z3,z4,z5,z38,z7]),(0,[z1,z656,z2,z3,z4,z5,z7]),(0,[z37,z1,z3,z4,z82,z5,z7]),(0,[z1,z46,z2,z3,z4,z5,z223]),(0,[z1,z657,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z658,z4,z5,z7])],[(0,[z1,z165,z2,z3,z4,z5,z34]),(0,[z1,z2,z3,z4,z616,z5,z7])],[(0,[z37,z1,z46,z3,z4,z5,z7]),(0,[z1,z2,z3,z351,z4,z5,z7]),(0,[z1,z161,z3,z4,z82,z5,z7])]],
   [[(1,[z172,z2,z3,z4,z5,z7]),(1,[z1,z3,z4,z5,z245,z7])],[(0,[z1,z41,z3,z4,z5,z66,z7]),(0,[z1,z3,z28,z4,z5,z38,z7]),(1,[z1,z190,z3,z4,z5,z7]),(0,[z1,z2,z3,z659,z4,z5,z7])],[(1,[z1,z3,z4,z171,z5,z7])],[(0,[z68,z1,z2,z3,z4,z5,z7]),(0,[z1,z3,z28,z4,z44,z5,z7]),(0,[z1,z3,z156,z28,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z660]),(0,[z1,z2,z3,z661,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z662,z7])],[(0,[z1,z2,z3,z323,z4,z5,z31]),(0,[z1,z307,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z22,z156,z4,z7])],[(0,[z108,z1,z2,z3,z4,z5,z7]),(0,[z14,z0,z2,z3,z4,z5,z7]),(0,[z663,z1,z2,z3,z4,z5,z7])],[(1,[z1,z41,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z664,z5,z7]),(0,[z1,z2,z665,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z90]),(0,[z1,z2,z3,z4,z666,z5,z7]),(0,[z1,z2,z3,z4,z667,z5,z7])],[(1,[z1,z2,z84,z4,z5,z7]),(0,[z1,z313,z2,z3,z4,z5,z7])],[(0,[z1,z23,z3,z56,z4,z5,z7]),(0,[z1,z23,z3,z4,z341,z5,z7]),(0,[z1,z41,z3,z93,z4,z5,z7]),(0,[z83,z0,z2,z3,z4,z5,z7])],[(0,[z1,z668,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z343,z5,z31])],[(0,[z1,z2,z3,z4,z73,z5,z7]),(0,[z1,z2,z3,z4,z5,z669,z7])],[(0,[z0,z1,z2,z3,z4,z38,z7]),(0,[z1,z2,z3,z670,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z7,z572]),(0,[z221,z1,z3,z17,z4,z5,z7]),(0,[z1,z2,z3,z4,z671,z5,z7]),(0,[z672,z1,z2,z3,z4,z5,z7])],[(0,[z1,z500,z41,z3,z4,z5,z7]),(0,[z1,z41,z3,z4,z5,z7,z12]),(0,[z1,z2,z3,z4,z5,z420,z7]),(0,[z37,z1,z128,z3,z4,z5,z7]),(0,[z2,z3,z344,z17,z4,z5,z7]),(0,[z37,z508,z1,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z673,z7])],[(0,[z222,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z61,z56,z4,z5,z7]),(0,[z1,z2,z146,z3,z4,z5,z7])]],
   [[(0,[z638,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z674]),(0,[z1,z2,z3,z54,z4,z5,z7])],[(0,[z1,z2,z3,z675,z4,z5,z7]),(0,[z541,z1,z3,z28,z4,z5,z7]),(0,[z1,z165,z3,z28,z4,z5,z7]),(0,[z1,z2,z50,z3,z4,z5,z7]),(1,[z1,z640,z3,z4,z5,z7])],[(0,[z68,z2,z3,z4,z5,z38,z7]),(0,[z37,z0,z1,z3,z4,z5,z7]),(0,[z1,z2,z3,z28,z4,z5,z7]),(1,[z2,z3,z4,z212,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z676]),(0,[z1,z2,z3,z677,z4,z5,z7]),(0,[z1,z2,z678,z3,z4,z5,z7])],[(0,[z1,z2,z56,z4,z5,z66,z7]),(0,[z2,z3,z189,z17,z4,z5,z7]),(0,[z1,z43,z99,z3,z4,z5,z7]),(0,[z221,z37,z1,z3,z4,z5,z7]),(1,[z149,z1,z2,z4,z5,z7])],[(0,[z87,z16,z2,z3,z4,z5,z7]),(0,[z37,z1,z3,z118,z4,z5,z7]),(1,[z2,z3,z4,z616,z5,z7])],[(0,[z1,z19,z2,z99,z4,z5,z7]),(0,[z1,z2,z3,z4,z679,z5,z7]),(0,[z1,z43,z3,z4,z5,z174,z7]),(0,[z1,z303,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z335,z7]),(0,[z2,z3,z4,z63,z566,z5,z7])],[(0,[z1,z43,z2,z3,z4,z5,z480]),(0,[z1,z680,z2,z3,z4,z5,z7])],[(0,[z1,z23,z3,z4,z5,z7,z12]),(0,[z1,z2,z3,z681,z4,z5,z7])],[(0,[z1,z2,z99,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z682]),(0,[z30,z1,z2,z4,z5,z66,z7]),(0,[z683,z1,z2,z3,z4,z5,z7])],[(0,[z1,z2,z684,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z685]),(0,[z686,z1,z2,z3,z4,z5,z7])],[(0,[z40,z1,z3,z28,z4,z5,z7]),(0,[z1,z41,z3,z11,z4,z5,z7])],[(0,[z1,z104,z23,z3,z4,z5,z7]),(0,[z687,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z688,z4,z5,z7])],[(0,[z68,z0,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z689]),(0,[z1,z2,z3,z144,z4,z5,z174])],[(0,[z2,z3,z17,z4,z175,z5,z7]),(0,[z1,z2,z3,z93,z4,z5,z12])],[(0,[z1,z2,z3,z4,z5,z447,z7]),(1,[z1,z2,z336,z4,z5,z7])]],
   [[(0,[z1,z519,z41,z3,z4,z5,z7]),(0,[z1,z2,z3,z690,z4,z5,z7]),(0,[z1,z2,z61,z3,z57,z5,z7])],[(0,[z1,z2,z691,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z692,z5,z7]),(1,[z1,z2,z4,z5,z7,z400])],[(0,[z1,z2,z3,z452,z4,z5,z7]),(0,[z1,z2,z61,z3,z4,z5,z7]),(0,[z1,z2,z3,z126,z4,z57,z5]),(0,[z1,z2,z3,z4,z693,z5,z7]),(0,[z2,z3,z4,z187,z284,z5,z7])],[(0,[z1,z2,z61,z118,z4,z5,z7]),(1,[z1,z3,z4,z94,z5,z7])],[(0,[z1,z2,z3,z514,z4,z5,z7]),(0,[z46,z2,z3,z17,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z694,z7]),(0,[z1,z3,z585,z28,z4,z5,z7]),(1,[z1,z2,z3,z4,z5,z335])],[(0,[z1,z23,z384,z3,z4,z5,z7]),(0,[z695,z1,z2,z3,z4,z5,z7]),(0,[z14,z1,z146,z3,z4,z5,z7]),(0,[z37,z1,z3,z4,z5,z31,z7]),(0,[z1,z3,z4,z5,z7,z152,z12])],[(0,[z14,z2,z3,z79,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z696,z7]),(0,[z1,z2,z3,z697,z4,z5,z7]),(0,[z1,z2,z3,z698,z4,z5,z7]),(0,[z1,z640,z50,z3,z4,z5,z7]),(0,[z1,z2,z3,z22,z4,z5,z7]),(0,[z1,z2,z4,z5,z7,z582,z48])],[(0,[z1,z2,z3,z4,z5,z699,z7]),(0,[z109,z14,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z274,z7])],[(0,[z1,z2,z700,z3,z4,z5,z7]),(0,[z600,z1,z2,z3,z4,z5,z7]),(0,[z1,z19,z2,z112,z4,z5,z7])],[(0,[z492,z1,z2,z3,z4,z5,z7]),(0,[z701,z1,z2,z3,z4,z5,z7]),(0,[z32,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z702]),(0,[z1,z3,z628,z28,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z245,z7]),(0,[z1,z3,z4,z5,z7,z292,z150])],[(0,[z2,z3,z17,z4,z5,z7,z48]),(0,[z1,z217,z2,z3,z4,z5,z7]),(1,[z75,z2,z3,z4,z5,z7])],[(0,[z83,z1,z3,z28,z4,z5,z7]),(0,[z14,z2,z3,z4,z5,z31,z7]),(0,[z703,z1,z2,z3,z4,z5,z7])],[(0,[z0,z2,z23,z3,z4,z5,z7]),(0,[z1,z46,z2,z3,z4,z5,z7])],[(0,[z1,z141,z23,z3,z4,z5,z7]),(0,[z1,z2,z3,z189,z4,z5,z7])],[(0,[z1,z165,z41,z3,z4,z5,z7]),(0,[z704,z1,z2,z3,z4,z5,z7])],[(0,[z83,z1,z2,z3,z4,z5,z572]),(0,[z705,z1,z2,z3,z4,z5,z7]),(0,[z2,z3,z17,z4,z63,z5,z7]),(0,[z68,z1,z2,z3,z4,z38,z7]),(0,[z706,z1,z2,z3,z4,z5,z7])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z23,z3,z563,z4,z5,z7]),(0,[z1,z232,z3,z4,z174,z7]),(0,[z1,z707,z41,z4,z5,z7]),(0,[z14,z37,z3,z4,z283,z7]),(0,[z37,z1,z84,z4,z5,z7]),(0,[z1,z708,z3,z4,z5,z7])],[(0,[z1,z3,z28,z4,z110,z7]),(0,[z1,z3,z4,z5,z709,z7]),(0,[z14,z3,z220,z4,z5,z7]),(0,[z1,z3,z4,z5,z7,z710]),(0,[z1,z711,z3,z4,z5,z7]),(0,[z1,z712,z3,z4,z5,z7])],[(0,[z14,z36,z3,z4,z5,z7]),(0,[z37,z1,z15,z4,z5,z7]),(0,[z1,z2,z3,z4,z713,z5]),(0,[z37,z1,z3,z661,z5,z7]),(0,[z222,z3,z4,z160,z5,z7]),(0,[z1,z103,z3,z144,z4,z174]),(0,[z1,z62,z4,z5,z7,z20]),(0,[z1,z2,z3,z4,z714,z5]),(0,[z64,z715,z3,z4,z5,z7]),(0,[z2,z3,z4,z716,z5,z7]),(0,[z1,z2,z3,z91,z4,z717])],[(0,[z1,z394,z3,z4,z5,z7]),(0,[z151,z1,z41,z57,z5,z7]),(0,[z87,z2,z3,z4,z5,z6]),(0,[z1,z2,z336,z4,z5,z20]),(0,[z1,z2,z3,z338,z4,z5]),(0,[z1,z718,z3,z4,z5,z7])],[(0,[z1,z719,z3,z4,z5,z7]),(0,[z14,z720,z3,z4,z5,z7]),(0,[z721,z1,z3,z4,z5,z7]),(0,[z1,z722,z3,z4,z5,z7]),(0,[z1,z2,z723,z4,z5,z7]),(0,[z37,z3,z4,z123,z5,z7]),(0,[z1,z2,z724,z4,z5,z7])],[(0,[z41,z720,z3,z4,z5,z7]),(0,[z138,z3,z17,z4,z5,z7]),(0,[z1,z2,z3,z4,z110,z572]),(0,[z14,z2,z462,z4,z5,z7]),(0,[z725,z3,z17,z4,z5,z7]),(0,[z339,z2,z3,z4,z5,z34]),(0,[z155,z2,z3,z4,z5,z34]),(0,[z726,z1,z3,z4,z5,z7]),(0,[z37,z1,z3,z4,z5,z727]),(0,[z277,z3,z28,z4,z5,z7]),(0,[z1,z728,z3,z4,z5,z7]),(0,[z2,z3,z79,z7,z224,z150]),(0,[z1,z729,z3,z4,z5,z7])],[(0,[z14,z2,z4,z5,z7,z415]),(0,[z491,z3,z17,z4,z5,z7]),(0,[z1,z43,z99,z4,z5,z480]),(0,[z1,z3,z4,z216,z5,z20])],[(0,[z1,z23,z3,z4,z404,z7]),(0,[z1,z41,z3,z4,z63,z48]),(0,[z32,z3,z189,z17,z5,z7]),(0,[z2,z3,z338,z17,z4,z5]),(0,[z730,z1,z3,z4,z5,z7]),(0,[z155,z2,z3,z4,z38,z7]),(0,[z1,z3,z4,z5,z335,z292])],[(1,[z731,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z732]),(0,[z733,z1,z2,z4,z5,z7]),(0,[z1,z3,z28,z4,z315,z7]),(0,[z1,z2,z118,z5,z7,z281]),(0,[z1,z2,z3,z91,z4,z321]),(0,[z1,z734,z3,z4,z5,z7])],[(0,[z14,z2,z3,z22,z187,z7]),(0,[z1,z3,z28,z4,z5,z164]),(0,[z37,z0,z3,z4,z97,z7]),(0,[z3,z28,z4,z5,z7,z224]),(0,[z3,z270,z81,z4,z5,z7]),(0,[z1,z2,z4,z5,z66,z607]),(0,[z1,z2,z3,z4,z5,z735])],[(0,[z14,z41,z3,z4,z5,z274]),(0,[z1,z43,z142,z4,z5,z7]),(0,[z3,z81,z17,z4,z5,z7]),(0,[z736,z2,z3,z4,z5,z7]),(0,[z1,z103,z62,z4,z174,z7]),(0,[z1,z2,z50,z4,z5,z645]),(0,[z1,z2,z3,z4,z5,z737]),(0,[z3,z4,z284,z738,z5,z7])],[(0,[z14,z2,z84,z4,z5,z274])],[(0,[z14,z3,z4,z5,z7,z74]),(0,[z2,z3,z4,z311,z38,z7]),(0,[z277,z99,z3,z4,z5,z7]),(0,[z1,z739,z3,z4,z5,z7]),(0,[z1,z3,z740,z4,z5,z7])],[(0,[z1,z41,z3,z93,z82,z5]),(0,[z14,z2,z15,z4,z5,z274]),(0,[z14,z2,z3,z517,z4,z7]),(0,[z1,z62,z218,z4,z5,z7])],[(0,[z1,z2,z741,z4,z5,z7]),(0,[z14,z742,z3,z4,z5,z7]),(0,[z40,z190,z3,z4,z5,z7]),(0,[z14,z3,z381,z4,z5,z7]),(0,[z1,z41,z21,z4,z44,z7]),(0,[z37,z1,z3,z611,z5,z7]),(0,[z1,z3,z4,z5,z7,z743]),(0,[z1,z165,z2,z4,z5,z276])],[(0,[z192,z23,z3,z4,z5,z7]),(0,[z1,z41,z744,z4,z5,z7]),(0,[z1,z112,z4,z5,z295,z7])]],
   [[(0,[z1,z3,z4,z745,z5,z7]),(0,[z1,z146,z3,z4,z5,z274]),(0,[z1,z178,z3,z4,z5,z164]),(0,[z1,z3,z4,z5,z746,z7]),(0,[z37,z339,z3,z4,z5,z7]),(0,[z1,z747,z3,z4,z5,z7]),(0,[z365,z2,z4,z5,z66,z7]),(0,[z1,z165,z2,z4,z5,z748])],[(0,[z14,z41,z3,z4,z283,z7]),(0,[z14,z2,z749,z4,z5,z7]),(0,[z14,z2,z3,z4,z5,z521]),(0,[z750,z1,z3,z4,z5,z7]),(0,[z1,z3,z22,z28,z187,z7])],[(0,[z600,z23,z3,z4,z5,z7]),(0,[z2,z476,z56,z4,z5,z7]),(0,[z14,z2,z84,z4,z283,z7]),(0,[z3,z17,z4,z608,z5,z7]),(0,[z0,z2,z71,z4,z97,z7]),(0,[z751,z2,z3,z4,z5,z7]),(0,[z1,z92,z3,z323,z4,z5])],[(0,[z40,z41,z3,z4,z5,z7]),(0,[z14,z104,z3,z4,z162,z7]),(0,[z14,z3,z4,z608,z5,z7]),(0,[z2,z3,z323,z17,z4,z5]),(0,[z227,z1,z296,z4,z5,z7]),(0,[z1,z2,z50,z125,z4,z5])],[(0,[z14,z2,z15,z4,z283,z7]),(0,[z14,z2,z3,z354,z5,z7]),(0,[z0,z190,z3,z4,z97,z7]),(0,[z87,z166,z3,z4,z5,z135])],[(0,[z1,z2,z3,z4,z752,z7]),(0,[z1,z753,z3,z4,z5,z7]),(0,[z754,z2,z3,z4,z5,z7]),(0,[z314,z2,z3,z4,z5,z735])],[(0,[z1,z2,z3,z4,z755,z7]),(0,[z14,z19,z112,z4,z5,z7]),(0,[z2,z3,z756,z4,z5,z7]),(0,[z2,z17,z4,z5,z7,z582]),(0,[z2,z252,z17,z4,z5,z7]),(0,[z1,z757,z3,z4,z5,z7])],[(0,[z1,z2,z3,z758,z5,z7]),(0,[z1,z3,z4,z5,z7,z759]),(0,[z1,z146,z3,z4,z283,z7]),(0,[z332,z2,z3,z4,z38,z7]),(0,[z1,z3,z451,z4,z5,z7]),(0,[z1,z760,z3,z4,z5,z7]),(0,[z761,z3,z4,z5,z7,z224])],[(0,[z1,z762,z3,z4,z5,z7]),(0,[z14,z3,z28,z17,z5,z7]),(0,[z37,z1,z4,z5,z7,z582]),(0,[z155,z3,z28,z4,z5,z7]),(0,[z2,z3,z763,z4,z5,z7]),(0,[z1,z2,z3,z4,z764,z7]),(0,[z1,z765,z3,z4,z5,z7]),(0,[z155,z371,z3,z4,z5,z7])],[(0,[z14,z2,z3,z4,z766,z7]),(0,[z1,z2,z3,z4,z5,z274]),(0,[z1,z767,z3,z4,z5,z7])],[(0,[z1,z23,z3,z4,z5,z768]),(0,[z1,z405,z3,z4,z5,z6]),(0,[z1,z19,z4,z650,z5,z7]),(0,[z1,z3,z4,z5,z7,z769]),(0,[z37,z1,z4,z5,z7,z400])],[(0,[z1,z3,z4,z770,z5,z7]),(0,[z1,z182,z3,z11,z5,z12])],[(0,[z83,z138,z128,z4,z5,z7]),(0,[z1,z3,z28,z4,z343,z5]),(0,[z1,z3,z4,z216,z162,z5])],[(0,[z1,z138,z3,z4,z5,z158]),(0,[z1,z771,z3,z4,z5,z7]),(0,[z14,z3,z81,z4,z5,z7]),(0,[z1,z772,z3,z4,z5,z7]),(0,[z0,z394,z3,z4,z5,z7]),(0,[z2,z3,z4,z5,z773,z34]),(0,[z37,z1,z3,z4,z5,z335]),(0,[z1,z2,z336,z4,z63,z5]),(0,[z1,z2,z3,z517,z126,z4]),(0,[z1,z2,z3,z79,z7,z150])],[(0,[z14,z23,z15,z4,z5,z7]),(0,[z1,z41,z3,z4,z110,z7]),(0,[z14,z233,z3,z4,z5,z7]),(0,[z1,z774,z3,z4,z5,z7])],[(0,[z1,z232,z3,z4,z49,z7]),(0,[z41,z3,z4,z212,z5,z7]),(0,[z14,z178,z3,z17,z5,z7]),(0,[z16,z2,z3,z4,z5,z773]),(0,[z1,z3,z517,z4,z171,z7]),(0,[z1,z92,z3,z4,z343,z5])]],
   [[(0,[z1,z2,z56,z517,z4,z7]),(0,[z1,z3,z4,z5,z775,z7]),(0,[z776,z1,z3,z4,z5,z7]),(0,[z14,z2,z3,z4,z73,z164]),(0,[z14,z2,z3,z455,z5,z7]),(0,[z1,z2,z3,z4,z283,z7]),(0,[z2,z3,z777,z4,z5,z7]),(0,[z3,z270,z28,z4,z5,z7]),(0,[z1,z2,z3,z4,z717,z5])],[(0,[z2,z3,z17,z4,z5,z7]),(0,[z1,z458,z3,z28,z5,z7]),(0,[z41,z3,z4,z616,z5,z7]),(0,[z778,z1,z3,z4,z5,z7]),(0,[z1,z657,z3,z4,z5,z223]),(0,[z1,z779,z3,z4,z5,z7])],[(0,[z1,z491,z3,z4,z5,z7]),(0,[z277,z41,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z780,z7]),(0,[z781,z1,z3,z4,z5,z7]),(0,[z1,z2,z3,z782,z4,z5]),(0,[z1,z2,z3,z4,z5,z783]),(0,[z1,z347,z3,z351,z4,z5])],[(0,[z1,z165,z2,z4,z5,z304]),(0,[z37,z3,z4,z566,z5,z7]),(0,[z1,z2,z3,z4,z784,z7])],[(0,[z1,z2,z3,z4,z5,z785]),(0,[z14,z37,z3,z17,z5,z7]),(0,[z1,z2,z3,z786,z5,z7]),(0,[z151,z1,z2,z787,z5,z7]),(0,[z1,z788,z3,z4,z5,z7]),(0,[z1,z789,z3,z4,z5,z7])],[(0,[z1,z790,z3,z4,z5,z7]),(0,[z1,z41,z3,z4,z315,z7]),(0,[z1,z3,z791,z4,z5,z7]),(0,[z14,z2,z3,z368,z4,z7]),(0,[z221,z3,z381,z17,z5,z7]),(0,[z87,z2,z252,z4,z5,z135]),(0,[z1,z2,z4,z5,z7,z792]),(0,[z1,z3,z93,z28,z82,z5])],[(0,[z1,z41,z3,z4,z5,z164]),(0,[z2,z3,z17,z4,z5,z480]),(0,[z87,z2,z3,z4,z183,z135]),(0,[z1,z2,z3,z4,z5,z793]),(0,[z1,z2,z3,z4,z794,z7])],[(0,[z196,z2,z15,z4,z5,z7]),(0,[z1,z2,z84,z4,z5,z164]),(0,[z1,z405,z3,z4,z5,z521]),(0,[z37,z277,z3,z4,z5,z7]),(0,[z795,z2,z3,z4,z5,z7])],[(0,[z83,z128,z28,z4,z5,z7]),(0,[z1,z796,z3,z4,z5,z7]),(0,[z14,z52,z3,z28,z5,z7]),(0,[z149,z1,z28,z4,z5,z7]),(0,[z1,z2,z61,z118,z5,z7]),(0,[z3,z4,z616,z797,z5,z7])],[(0,[z23,z3,z4,z212,z5,z7]),(0,[z14,z2,z3,z4,z798,z7]),(0,[z314,z2,z3,z4,z5,z7]),(0,[z1,z799,z3,z4,z5,z7]),(0,[z37,z155,z3,z4,z5,z7]),(0,[z3,z28,z4,z284,z5,z7]),(0,[z800,z2,z3,z4,z5,z7]),(0,[z332,z347,z3,z4,z5,z7])],[(0,[z1,z23,z3,z4,z5,z7]),(0,[z1,z23,z3,z79,z7,z150]),(0,[z1,z41,z50,z4,z5,z66]),(0,[z83,z2,z128,z4,z5,z158]),(0,[z14,z2,z801,z4,z5,z7]),(0,[z68,z491,z3,z4,z38,z7]),(0,[z1,z2,z3,z4,z802,z7]),(0,[z3,z28,z4,z5,z7,z258]),(0,[z1,z165,z2,z4,z5,z317]),(1,[z1,z2,z3,z7,z803]),(0,[z1,z804,z3,z4,z5,z7])],[(0,[z742,z23,z3,z4,z5,z7]),(0,[z23,z3,z4,z616,z5,z7]),(0,[z1,z41,z3,z144,z4,z5]),(0,[z80,z3,z17,z4,z5,z20])],[(0,[z1,z2,z3,z4,z5,z805]),(0,[z1,z41,z3,z323,z4,z5]),(0,[z16,z2,z3,z4,z5,z164]),(0,[z37,z1,z3,z4,z5,z806])],[(0,[z1,z3,z807,z4,z5,z7]),(0,[z37,z1,z3,z4,z5,z808]),(0,[z1,z3,z28,z4,z63,z48]),(0,[z1,z2,z3,z4,z63,z612]),(0,[z1,z809,z3,z4,z5,z7]),(0,[z1,z371,z3,z4,z63,z48])],[(0,[z458,z2,z3,z17,z5,z7]),(0,[z706,z41,z3,z4,z5,z7]),(0,[z1,z217,z3,z126,z4,z5])],[(0,[z1,z139,z3,z4,z5,z572]),(0,[z14,z2,z376,z4,z5,z7]),(0,[z1,z104,z54,z4,z5,z7]),(0,[z1,z2,z3,z93,z666,z5]),(0,[z1,z3,z4,z5,z7,z810])]],
   [[(0,[z1,z103,z3,z4,z216,z174]),(0,[z1,z811,z3,z4,z5,z7])],[(0,[z14,z146,z3,z4,z5,z7]),(0,[z14,z2,z3,z4,z5,z90]),(0,[z14,z346,z3,z4,z5,z7]),(0,[z2,z3,z4,z812,z5,z7]),(0,[z813,z2,z3,z4,z5,z7])],[(0,[z68,z23,z3,z4,z38,z7]),(0,[z1,z23,z3,z490,z4,z7]),(0,[z1,z62,z23,z4,z5,z7]),(0,[z1,z2,z3,z11,z5,z12])],[(0,[z1,z316,z3,z4,z5,z7]),(0,[z1,z2,z15,z4,z5,z274]),(0,[z1,z814,z2,z4,z5,z7]),(0,[z27,z444,z3,z17,z5,z7]),(0,[z25,z2,z3,z4,z97,z7]),(0,[z1,z2,z3,z517,z4,z7]),(0,[z815,z2,z3,z4,z5,z7])],[(0,[z302,z41,z3,z4,z5,z7]),(0,[z1,z3,z816,z4,z5,z7]),(0,[z14,z3,z28,z4,z5,z7]),(0,[z37,z1,z54,z4,z5,z7]),(0,[z314,z36,z3,z4,z5,z7]),(0,[z1,z3,z4,z817,z5,z7])],[(0,[z14,z41,z3,z17,z5,z7]),(0,[z339,z41,z3,z4,z5,z7]),(0,[z155,z41,z3,z4,z5,z7]),(0,[z14,z347,z3,z4,z5,z7]),(0,[z37,z1,z3,z818,z4,z5]),(0,[z1,z2,z3,z819,z4,z7]),(0,[z1,z640,z50,z4,z5,z66]),(0,[z339,z2,z3,z4,z820,z7])],[(0,[z314,z23,z3,z4,z5,z7]),(0,[z14,z821,z3,z4,z5,z7]),(0,[z14,z2,z84,z17,z5,z7]),(0,[z640,z3,z17,z4,z5,z7]),(0,[z2,z3,z4,z822,z5,z7])],[(0,[z221,z23,z3,z4,z5,z7]),(0,[z178,z3,z17,z4,z5,z7]),(0,[z14,z178,z3,z4,z5,z274]),(0,[z14,z92,z3,z4,z5,z7]),(0,[z1,z2,z749,z4,z5,z7]),(0,[z14,z348,z3,z4,z5,z7]),(0,[z2,z3,z368,z17,z4,z7]),(0,[z1,z823,z112,z4,z5,z7]),(0,[z824,z2,z3,z4,z5,z7])],[(0,[z1,z23,z462,z4,z5,z7]),(0,[z14,z2,z3,z4,z5,z572])],[(0,[z1,z41,z3,z4,z343,z5]),(0,[z1,z3,z4,z5,z7,z825]),(0,[z826,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z827,z7]),(0,[z1,z828,z3,z4,z5,z7])],[(0,[z14,z2,z829,z4,z5,z7]),(0,[z14,z2,z3,z474,z5,z7]),(0,[z1,z2,z15,z4,z283,z7]),(0,[z1,z830,z2,z4,z5,z7])],[(0,[z1,z41,z831,z4,z5,z7]),(0,[z1,z2,z3,z4,z404,z572]),(0,[z832,z2,z3,z4,z5,z7]),(0,[z2,z3,z17,z4,z5,z521]),(0,[z1,z833,z3,z4,z5,z7]),(0,[z37,z1,z71,z4,z5,z7]),(0,[z1,z394,z376,z4,z5,z7]),(0,[z1,z43,z99,z4,z5,z90]),(0,[z1,z43,z218,z4,z5,z7]),(0,[z2,z3,z4,z834,z5,z7]),(0,[z1,z2,z3,z4,z5,z835]),(0,[z1,z836,z3,z4,z5,z7]),(0,[z339,z161,z3,z4,z5,z7])],[(0,[z14,z2,z3,z501,z5,z7]),(0,[z1,z3,z28,z4,z216,z5]),(0,[z1,z46,z336,z4,z5,z223]),(0,[z2,z3,z517,z4,z123,z7]),(0,[z1,z3,z11,z5,z152,z12])],[(0,[z1,z3,z837,z4,z5,z7]),(0,[z1,z62,z2,z4,z5,z7]),(0,[z838,z2,z3,z4,z5,z7]),(0,[z332,z2,z4,z5,z7,z415])],[(0,[z1,z41,z3,z351,z4,z5]),(0,[z14,z178,z3,z4,z283,z7]),(0,[z1,z839,z3,z4,z5,z7]),(0,[z1,z80,z3,z4,z532,z5]),(0,[z1,z2,z3,z4,z840,z7])],[(0,[z1,z2,z3,z4,z5,z841]),(0,[z600,z146,z3,z4,z5,z7]),(0,[z37,z1,z3,z581,z5,z7]),(0,[z2,z3,z4,z5,z7,z842]),(0,[z1,z2,z3,z5,z7,z803]),(0,[z1,z3,z843,z4,z5,z7])]],
   [[(0,[z1,z23,z3,z517,z4,z7]),(0,[z1,z3,z4,z5,z7,z844]),(0,[z14,z37,z3,z4,z5,z7]),(0,[z14,z845,z3,z4,z5,z7]),(0,[z14,z2,z3,z105,z73,z7]),(0,[z2,z54,z17,z4,z5,z7])],[(0,[z1,z2,z3,z4,z846,z7]),(0,[z32,z1,z3,z173,z5,z7]),(0,[z1,z3,z112,z4,z216,z5]),(0,[z37,z1,z3,z28,z5,z7]),(0,[z1,z847,z3,z4,z5,z7]),(0,[z1,z3,z4,z5,z7,z848]),(0,[z469,z2,z3,z490,z4,z7])],[(0,[z1,z303,z23,z4,z5,z7]),(0,[z14,z2,z3,z482,z5,z7]),(0,[z1,z2,z823,z4,z5,z7]),(0,[z221,z508,z3,z4,z5,z7]),(0,[z849,z2,z3,z4,z5,z7])],[(0,[z1,z761,z3,z4,z5,z7]),(0,[z426,z2,z3,z4,z283,z7]),(0,[z1,z850,z3,z4,z5,z7]),(0,[z1,z725,z3,z4,z5,z7])],[(0,[z1,z23,z3,z4,z5,z521])],[(0,[z192,z2,z3,z4,z5,z7]),(0,[z1,z519,z3,z4,z320,z7]),(0,[z1,z2,z851,z4,z5,z7])],[(0,[z469,z23,z3,z4,z5,z7]),(0,[z575,z23,z3,z4,z5,z7]),(0,[z1,z3,z28,z194,z5,z7]),(0,[z40,z221,z3,z4,z5,z7]),(0,[z1,z852,z3,z4,z5,z7]),(0,[z1,z3,z853,z4,z5,z7]),(0,[z1,z62,z46,z4,z5,z7]),(0,[z2,z61,z270,z118,z5,z7]),(0,[z1,z3,z854,z4,z5,z7])],[(0,[z14,z2,z3,z4,z5,z6]),(0,[z1,z4,z5,z7,z74,z582])],[(0,[z1,z3,z855,z28,z4,z5]),(0,[z1,z3,z4,z856,z5,z7]),(0,[z75,z265,z3,z4,z5,z7])],[(0,[z1,z19,z514,z4,z5,z7]),(0,[z46,z3,z17,z4,z5,z223]),(0,[z1,z2,z3,z857,z4,z7]),(0,[z37,z858,z3,z4,z5,z7]),(0,[z1,z182,z3,z4,z5,z7]),(0,[z1,z2,z859,z4,z5,z7])],[(0,[z3,z17,z4,z5,z245,z7]),(0,[z1,z2,z3,z860,z4,z7]),(0,[z30,z1,z28,z4,z31,z7]),(0,[z1,z2,z3,z93,z861,z5])],[(0,[z83,z2,z84,z4,z5,z7]),(0,[z14,z3,z4,z5,z245,z7]),(0,[z1,z3,z862,z4,z5,z7]),(0,[z149,z1,z2,z351,z4,z5])],[(0,[z1,z2,z863,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z864]),(0,[z1,z2,z865,z4,z5,z7])],[(0,[z492,z23,z3,z4,z5,z7]),(0,[z1,z866,z3,z4,z5,z7]),(0,[z30,z1,z2,z4,z367,z7]),(0,[z1,z303,z2,z4,z5,z7])],[(0,[z1,z867,z3,z4,z5,z7]),(0,[z14,z2,z3,z677,z5,z7]),(0,[z3,z17,z4,z5,z7,z74]),(0,[z30,z1,z2,z4,z343,z5]),(0,[z469,z2,z3,z11,z5,z12])],[(0,[z14,z3,z189,z4,z5,z7]),(0,[z868,z3,z17,z4,z5,z7]),(0,[z37,z1,z3,z4,z869,z5]),(0,[z870,z1,z3,z4,z5,z7]),(0,[z1,z46,z3,z239,z4,z5]),(0,[z1,z871,z3,z4,z5,z7])]],
   [[(0,[z41,z3,z189,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z768]),(0,[z14,z2,z3,z495,z5,z7]),(0,[z1,z2,z801,z4,z5,z7]),(0,[z3,z220,z17,z4,z5,z7]),(0,[z307,z3,z17,z4,z5,z7]),(0,[z1,z3,z4,z5,z872,z7])],[(0,[z14,z41,z3,z4,z5,z7]),(0,[z2,z3,z4,z873,z5,z7]),(0,[z1,z874,z3,z4,z5,z7]),(0,[z37,z1,z3,z126,z4,z5]),(0,[z277,z80,z3,z4,z5,z7]),(0,[z1,z2,z517,z118,z4,z7]),(0,[z2,z3,z4,z875,z5,z7]),(0,[z1,z876,z3,z4,z5,z7]),(0,[z1,z2,z877,z4,z5,z7]),(0,[z314,z2,z851,z4,z5,z7]),(0,[z1,z182,z3,z490,z4,z7])],[(0,[z0,z23,z462,z4,z5,z7]),(0,[z2,z3,z4,z5,z7,z878]),(0,[z339,z3,z4,z94,z5,z7])],[(0,[z138,z3,z4,z5,z38,z7]),(0,[z1,z2,z50,z579,z4,z5])],[(0,[z23,z3,z4,z63,z38,z7]),(0,[z1,z879,z3,z4,z5,z7]),(0,[z14,z2,z15,z4,z5,z7]),(0,[z1,z43,z3,z4,z216,z5]),(0,[z1,z307,z54,z4,z5,z7]),(0,[z1,z880,z3,z4,z5,z7]),(0,[z1,z2,z3,z11,z4,z315])],[(0,[z1,z3,z4,z160,z5,z7]),(0,[z14,z2,z3,z4,z881,z7]),(0,[z19,z112,z17,z4,z5,z7]),(0,[z314,z2,z3,z4,z38,z7]),(0,[z1,z3,z208,z4,z7,z191]),(0,[z1,z3,z882,z4,z5,z7]),(0,[z25,z218,z3,z4,z5,z7]),(0,[z1,z883,z3,z4,z5,z7])],[(0,[z14,z2,z3,z4,z884,z7]),(0,[z1,z3,z28,z4,z5,z274]),(0,[z885,z2,z3,z4,z5,z7])],[(0,[z1,z146,z3,z4,z5,z7]),(0,[z14,z2,z3,z4,z5,z727]),(0,[z14,z161,z3,z4,z5,z7]),(0,[z14,z143,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z886]),(0,[z1,z887,z3,z4,z5,z7])],[(0,[z2,z3,z888,z17,z4,z7]),(0,[z394,z3,z17,z4,z5,z7]),(0,[z1,z361,z112,z4,z5,z7]),(0,[z1,z165,z112,z4,z5,z223]),(0,[z889,z1,z2,z4,z5,z7]),(0,[z1,z46,z54,z4,z5,z223]),(0,[z64,z217,z3,z4,z5,z7])],[(0,[z1,z41,z3,z4,z216,z5]),(0,[z890,z2,z3,z4,z5,z7]),(0,[z1,z3,z163,z4,z136,z7]),(0,[z1,z3,z79,z28,z7,z150]),(0,[z75,z891,z3,z4,z5,z7]),(0,[z75,z2,z3,z4,z892,z7]),(0,[z1,z70,z4,z5,z7,z582])],[(0,[z519,z23,z3,z4,z5,z7]),(0,[z1,z893,z3,z4,z5,z7]),(0,[z1,z2,z894,z4,z5,z7]),(0,[z1,z103,z3,z4,z216,z5])],[(0,[z1,z3,z4,z5,z7,z895]),(0,[z1,z3,z381,z17,z5,z7]),(0,[z2,z3,z17,z4,z5,z90]),(0,[z2,z17,z4,z5,z7,z400]),(0,[z16,z115,z3,z4,z5,z34]),(0,[z37,z1,z336,z4,z5,z7]),(0,[z339,z3,z28,z4,z5,z7]),(0,[z1,z3,z896,z4,z5,z7])],[(0,[z1,z499,z3,z4,z341,z7]),(0,[z372,z2,z17,z4,z5,z7]),(0,[z1,z3,z897,z4,z5,z7]),(0,[z1,z3,z898,z4,z5,z7])],[(0,[z1,z41,z3,z338,z4,z5]),(0,[z1,z41,z3,z91,z156,z4]),(0,[z2,z3,z4,z5,z274,z164]),(0,[z1,z3,z28,z4,z283,z7]),(0,[z899,z2,z3,z4,z5,z7]),(0,[z1,z3,z4,z900,z5,z7])],[(0,[z1,z901,z3,z4,z5,z7]),(0,[z1,z902,z3,z4,z5,z7]),(0,[z1,z376,z28,z4,z5,z7]),(0,[z1,z903,z28,z4,z5,z7]),(0,[z904,z2,z3,z4,z5,z7]),(0,[z1,z3,z905,z4,z5,z7])],[(0,[z14,z23,z84,z4,z5,z7]),(0,[z41,z731,z3,z4,z5,z7]),(0,[z1,z165,z2,z4,z5,z391]),(0,[z1,z2,z548,z4,z5,z66]),(0,[z1,z3,z4,z5,z7,z906]),(0,[z907,z2,z3,z4,z5,z7]),(0,[z1,z908,z3,z4,z5,z7])]],
   [[(0,[z1,z2,z3,z4,z5,z7]),(0,[z1,z141,z3,z4,z5,z447]),(0,[z1,z2,z3,z4,z909,z5]),(0,[z2,z3,z4,z5,z7,z910])],[(0,[z1,z80,z3,z4,z5,z130]),(0,[z1,z3,z440,z28,z5,z7]),(0,[z1,z3,z4,z345,z5,z20])],[(0,[z32,z1,z3,z105,z5,z7]),(0,[z1,z911,z3,z4,z5,z7]),(0,[z2,z3,z17,z4,z5,z572]),(0,[z14,z2,z912,z4,z5,z7]),(0,[z14,z151,z2,z57,z5,z7]),(0,[z913,z2,z3,z4,z5,z7]),(0,[z1,z640,z3,z91,z4,z5])],[(0,[z23,z3,z4,z5,z7,z35]),(0,[z2,z3,z4,z914,z38,z7]),(0,[z915,z1,z3,z4,z5,z7]),(0,[z1,z3,z28,z4,z5,z793]),(0,[z916,z2,z3,z4,z5,z7])],[(0,[z1,z178,z3,z4,z283,z7]),(0,[z2,z252,z4,z5,z38,z7]),(0,[z457,z2,z3,z4,z38,z7]),(0,[z1,z103,z3,z4,z331,z7]),(0,[z917,z2,z3,z4,z5,z7])],[(0,[z1,z166,z3,z4,z88,z7]),(0,[z1,z2,z3,z4,z5,z480]),(0,[z469,z182,z3,z4,z5,z7]),(0,[z1,z303,z70,z4,z5,z7])],[(0,[z1,z845,z3,z4,z5,z7]),(0,[z1,z918,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z919])],[(0,[z222,z41,z3,z4,z5,z7]),(0,[z30,z1,z41,z4,z31,z7]),(0,[z2,z3,z920,z17,z4,z7]),(0,[z1,z3,z299,z4,z5,z228]),(0,[z1,z3,z22,z187,z129,z7]),(0,[z1,z3,z4,z921,z5,z7])],[(0,[z32,z41,z3,z4,z5,z7]),(0,[z32,z1,z3,z189,z5,z7]),(0,[z2,z3,z15,z4,z283,z7]),(0,[z68,z2,z3,z4,z38,z7]),(0,[z1,z2,z3,z490,z4,z7]),(0,[z1,z2,z3,z4,z63,z362]),(0,[z2,z3,z11,z5,z258,z12])],[(0,[z37,z1,z3,z4,z5,z158]),(0,[z64,z2,z128,z4,z5,z7]),(0,[z291,z1,z3,z4,z5,z20]),(0,[z1,z922,z3,z4,z5,z7])],[(0,[z1,z3,z220,z4,z5,z7]),(0,[z637,z2,z56,z4,z5,z7]),(0,[z923,z1,z3,z4,z5,z7]),(0,[z14,z2,z4,z5,z7,z582]),(0,[z1,z924,z28,z4,z5,z7]),(0,[z1,z925,z3,z4,z5,z7]),(0,[z3,z4,z5,z7,z895,z258])],[(0,[z1,z23,z3,z4,z5,z572]),(0,[z1,z36,z3,z4,z5,z7]),(0,[z327,z3,z28,z4,z5,z7]),(0,[z332,z3,z28,z4,z5,z7])],[(0,[z2,z23,z3,z4,z283,z7]),(0,[z14,z2,z4,z5,z7,z400]),(0,[z2,z3,z4,z926,z5,z7]),(0,[z182,z3,z4,z5,z7,z258])],[(0,[z1,z720,z3,z4,z5,z7]),(0,[z27,z23,z3,z17,z5,z7]),(0,[z1,z927,z3,z4,z5,z7]),(0,[z14,z313,z3,z4,z5,z7]),(0,[z3,z17,z4,z94,z5,z7]),(0,[z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z368,z28,z4,z7]),(1,[z1,z3,z4,z928,z7]),(0,[z151,z1,z2,z338,z4,z5]),(0,[z1,z929,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z930,z7]),(0,[z1,z2,z3,z931,z4,z7])],[(0,[z1,z2,z462,z4,z5,z7]),(0,[z14,z3,z4,z94,z5,z7]),(0,[z14,z2,z3,z535,z5,z7]),(0,[z1,z2,z3,z4,z88,z135]),(0,[z1,z2,z3,z4,z5,z932]),(0,[z933,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z93,z329,z5])],[(0,[z1,z3,z4,z5,z7,z934]),(0,[z935,z2,z3,z4,z5,z7]),(0,[z1,z2,z4,z5,z7,z415]),(0,[z1,z2,z936,z4,z5,z7])]],
   [[(0,[z0,z23,z3,z4,z38,z7]),(0,[z365,z23,z3,z4,z5,z7]),(0,[z1,z3,z455,z28,z5,z7]),(0,[z1,z2,z336,z91,z4,z5]),(0,[z30,z1,z2,z635,z4,z7])],[(0,[z1,z2,z3,z4,z937,z7]),(0,[z2,z3,z17,z4,z5,z6]),(0,[z1,z71,z28,z4,z5,z7])],[(0,[z554,z23,z3,z4,z5,z7]),(0,[z1,z23,z3,z4,z5,z480]),(0,[z938,z2,z3,z4,z5,z7]),(0,[z1,z939,z3,z4,z5,z7]),(0,[z1,z2,z3,z22,z187,z7])],[(0,[z1,z41,z3,z4,z5,z274]),(0,[z2,z3,z4,z940,z5,z7]),(0,[z1,z3,z4,z941,z5,z7]),(0,[z1,z46,z3,z4,z5,z942]),(0,[z1,z943,z3,z4,z5,z7])],[(0,[z1,z2,z84,z4,z5,z274]),(0,[z944,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z22,z4,z335]),(0,[z2,z3,z4,z5,z7,z945])],[(0,[z946,z1,z3,z4,z5,z7]),(0,[z1,z3,z4,z5,z7,z74]),(0,[z1,z947,z3,z4,z5,z7]),(0,[z1,z3,z948,z4,z5,z7])],[(0,[z27,z316,z3,z17,z5,z7]),(0,[z217,z3,z17,z4,z5,z7]),(0,[z1,z2,z252,z4,z88,z7]),(0,[z1,z949,z3,z4,z5,z7])],[(0,[z1,z3,z381,z4,z5,z7]),(0,[z1,z742,z3,z4,z5,z7]),(0,[z1,z3,z4,z5,z950,z7]),(0,[z14,z371,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z820,z7])],[(0,[z37,z3,z28,z17,z5,z7]),(0,[z1,z19,z54,z4,z5,z7])],[(0,[z1,z584,z384,z4,z5,z7]),(0,[z1,z2,z3,z4,z951,z7]),(0,[z1,z952,z3,z4,z5,z7]),(0,[z2,z3,z953,z4,z5,z7])],[(0,[z14,z32,z3,z4,z5,z7]),(0,[z1,z23,z3,z4,z5,z6]),(0,[z23,z3,z4,z225,z5,z7]),(0,[z151,z1,z23,z57,z5,z7]),(0,[z1,z41,z3,z4,z283,z7]),(0,[z1,z3,z28,z4,z404,z7]),(0,[z492,z146,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z521])],[(0,[z539,z23,z3,z4,z5,z7]),(0,[z14,z2,z3,z271,z5,z7]),(0,[z1,z2,z84,z4,z283,z7]),(0,[z1,z2,z462,z4,z5,z6]),(0,[z954,z1,z3,z4,z5,z7]),(0,[z1,z955,z3,z4,z5,z7]),(0,[z1,z2,z3,z79,z7,z803])],[(0,[z1,z23,z4,z5,z7,z415]),(0,[z41,z3,z17,z131,z5,z7]),(0,[z469,z2,z3,z4,z5,z7]),(0,[z956,z2,z3,z4,z5,z7]),(0,[z1,z3,z28,z4,z957,z7]),(0,[z1,z104,z3,z4,z162,z7]),(0,[z1,z103,z3,z4,z928,z7]),(0,[z1,z3,z4,z608,z5,z7])],[(0,[z114,z23,z56,z4,z5,z7]),(0,[z23,z3,z156,z4,z38,z7]),(0,[z1,z143,z3,z4,z5,z7]),(0,[z2,z15,z4,z5,z283,z7]),(0,[z3,z28,z17,z4,z5,z7]),(0,[z2,z3,z4,z958,z5,z7]),(0,[z1,z36,z3,z22,z187,z7])],[(0,[z14,z178,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z959,z7]),(0,[z37,z1,z3,z4,z88,z7]),(0,[z1,z2,z3,z4,z5,z960]),(0,[z37,z3,z4,z212,z5,z7]),(0,[z901,z3,z270,z4,z5,z7]),(0,[z1,z3,z4,z5,z7,z961]),(0,[z314,z2,z3,z22,z187,z7])],[(0,[z1,z23,z3,z22,z187,z7]),(0,[z2,z3,z962,z17,z4,z5]),(0,[z1,z19,z112,z4,z5,z7]),(0,[z1,z3,z323,z4,z5,z245])]],
   [[(0,[z492,z348,z3,z4,z5,z7]),(0,[z37,z3,z4,z616,z5,z7]),(0,[z1,z3,z338,z28,z4,z5]),(0,[z1,z2,z3,z4,z5,z963]),(0,[z30,z1,z4,z245,z31,z7])],[(0,[z2,z3,z517,z17,z4,z7]),(0,[z1,z964,z3,z4,z5,z7]),(0,[z151,z1,z2,z338,z57,z5])],[(0,[z965,z1,z3,z4,z5,z7]),(0,[z1,z41,z61,z118,z5,z7]),(0,[z1,z707,z2,z4,z5,z7]),(0,[z1,z2,z3,z4,z766,z7]),(0,[z966,z2,z3,z4,z5,z7]),(0,[z221,z3,z189,z4,z5,z7]),(0,[z36,z3,z17,z4,z5,z7]),(0,[z1,z2,z3,z967,z4,z5]),(0,[z192,z3,z28,z4,z5,z7]),(0,[z1,z54,z4,z5,z174,z7]),(0,[z1,z3,z968,z4,z5,z7])],[(0,[z23,z3,z121,z4,z5,z7]),(0,[z2,z3,z542,z17,z5,z7]),(0,[z1,z2,z3,z969,z4,z5])],[(0,[z14,z970,z3,z4,z5,z7]),(0,[z37,z1,z165,z4,z5,z198]),(0,[z2,z3,z4,z971,z5,z7])],[(0,[z68,z143,z3,z4,z38,z7]),(0,[z1,z2,z3,z697,z156,z4]),(0,[z151,z1,z2,z57,z5,z7]),(0,[z30,z1,z307,z4,z5,z7]),(0,[z1,z3,z4,z343,z5,z245])],[(0,[z3,z189,z17,z4,z5,z7]),(0,[z83,z2,z71,z4,z5,z7]),(0,[z3,z17,z4,z5,z7,z152]),(0,[z1,z3,z81,z4,z5,z7]),(0,[z1,z99,z823,z4,z5,z7]),(0,[z1,z2,z4,z44,z7,z509]),(0,[z1,z2,z3,z4,z63,z471])],[(0,[z0,z23,z3,z4,z5,z7]),(0,[z1,z23,z15,z4,z5,z7]),(0,[z1,z233,z3,z4,z5,z7]),(0,[z83,z2,z128,z4,z110,z7]),(0,[z14,z3,z4,z5,z7,z152]),(0,[z1,z2,z972,z4,z5,z7]),(0,[z1,z2,z3,z91,z4,z522]),(0,[z1,z973,z3,z4,z5,z7])],[(0,[z332,z41,z3,z4,z5,z7]),(0,[z149,z1,z41,z4,z5,z7]),(0,[z1,z2,z3,z4,z110,z158]),(0,[z1,z2,z462,z4,z5,z521]),(0,[z1,z974,z3,z4,z5,z7]),(0,[z325,z2,z3,z4,z5,z135]),(0,[z204,z1,z3,z4,z5,z8]),(0,[z1,z2,z3,z338,z368,z4])],[(0,[z1,z2,z3,z4,z73,z164]),(0,[z3,z4,z745,z123,z5,z7])],[(0,[z23,z3,z4,z5,z7,z224]),(1,[z2,z3,z4,z283,z164])],[(0,[z87,z394,z3,z4,z5,z135]),(0,[z1,z307,z99,z4,z5,z7]),(0,[z975,z2,z3,z4,z5,z7]),(0,[z976,z2,z3,z4,z5,z7])],[(0,[z1,z41,z3,z11,z5,z12]),(0,[z14,z146,z84,z4,z5,z7]),(0,[z3,z977,z17,z4,z5,z7]),(1,[z2,z3,z4,z914,z7]),(0,[z1,z3,z323,z28,z4,z5]),(0,[z1,z2,z144,z4,z5,z181])],[(0,[z14,z2,z71,z4,z5,z7])],[(0,[z1,z2,z3,z4,z978,z7]),(0,[z348,z41,z3,z4,z5,z7]),(0,[z14,z146,z15,z4,z5,z7]),(0,[z103,z277,z3,z4,z174,z7]),(0,[z1,z2,z3,z368,z4,z7]),(0,[z1,z3,z979,z4,z5,z7])],[(0,[z23,z3,z4,z5,z250,z7]),(0,[z2,z3,z4,z123,z5,z7]),(0,[z14,z30,z2,z4,z31,z7]),(0,[z14,z190,z3,z4,z5,z7]),(0,[z3,z17,z4,z171,z5,z7]),(0,[z2,z3,z630,z17,z5,z7]),(0,[z1,z3,z4,z980,z5,z7]),(0,[z1,z2,z3,z4,z63,z478])]],
   [[(0,[z1,z2,z3,z4,z981,z7]),(0,[z14,z3,z4,z171,z5,z7])],[(0,[z3,z189,z4,z5,z38,z7]),(0,[z1,z52,z3,z28,z5,z7]),(0,[z1,z2,z50,z4,z5,z748]),(0,[z2,z3,z22,z187,z284,z7])],[(0,[z1,z2,z3,z4,z798,z7]),(0,[z1,z3,z4,z5,z7,z982]),(0,[z1,z252,z28,z4,z5,z7])],[(0,[z1,z313,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z983])],[(0,[z0,z23,z3,z4,z5,z6]),(0,[z222,z178,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z984]),(0,[z1,z21,z28,z4,z44,z7]),(0,[z277,z3,z4,z5,z223,z7]),(0,[z1,z985,z3,z4,z5,z7])],[(0,[z25,z2,z3,z4,z110,z7]),(0,[z14,z2,z84,z4,z5,z7]),(0,[z1,z3,z4,z986,z5,z7]),(0,[z1,z2,z4,z5,z7,z987]),(0,[z1,z3,z988,z4,z5,z7])],[(0,[z313,z3,z17,z4,z5,z7]),(0,[z1,z989,z3,z4,z5,z7]),(0,[z37,z75,z3,z4,z5,z7]),(0,[z1,z3,z427,z28,z5,z7])],[(0,[z1,z41,z3,z4,z404,z7]),(0,[z75,z2,z128,z4,z5,z7]),(0,[z14,z2,z3,z4,z990,z7]),(0,[z14,z149,z2,z4,z5,z7]),(0,[z2,z3,z4,z97,z914,z7]),(0,[z37,z1,z4,z5,z181,z7]),(0,[z3,z28,z4,z991,z5,z7]),(0,[z1,z3,z4,z992,z5,z7]),(0,[z1,z993,z3,z4,z5,z7]),(0,[z1,z3,z994,z4,z5,z7]),(0,[z995,z2,z3,z4,z5,z7])],[(0,[z1,z996,z3,z4,z5,z7]),(0,[z1,z2,z376,z4,z5,z7]),(0,[z291,z1,z112,z4,z5,z7]),(0,[z52,z327,z3,z28,z5,z7]),(0,[z1,z997,z28,z4,z5,z7])],[(0,[z2,z146,z3,z4,z283,z7]),(0,[z1,z2,z3,z4,z38,z6]),(0,[z1,z998,z28,z4,z5,z7]),(0,[z1,z2,z3,z999,z4,z5])],[(0,[z1,z2,z3,z4,z5,z1000]),(0,[z2,z3,z381,z17,z5,z7]),(0,[z1,z2,z128,z4,z5,z158]),(0,[z30,z1,z2,z4,z379,z7]),(0,[z155,z2,z3,z4,z97,z7]),(0,[z1,z2,z3,z4,z5,z90]),(0,[z1,z346,z3,z4,z5,z7]),(0,[z1,z2,z4,z343,z44,z5])],[(0,[z1,z23,z3,z368,z4,z7]),(0,[z1,z3,z4,z1001,z5,z7]),(0,[z2,z15,z17,z4,z5,z7]),(0,[z14,z1002,z3,z4,z5,z7]),(0,[z25,z1003,z3,z4,z5,z7]),(0,[z1,z2,z3,z1004,z4,z5])],[(0,[z2,z3,z4,z1005,z5,z7])],[(0,[z1,z3,z28,z4,z5,z7]),(0,[z1,z23,z4,z5,z7,z582]),(0,[z14,z37,z15,z4,z5,z7]),(0,[z1006,z1,z3,z4,z5,z7]),(0,[z1,z371,z3,z4,z5,z7]),(0,[z1,z62,z4,z162,z5,z7]),(0,[z151,z1,z2,z517,z4,z7]),(0,[z1,z3,z126,z4,z171,z5])],[(0,[z1,z307,z112,z4,z5,z7]),(0,[z1,z347,z3,z4,z5,z7]),(0,[z1,z3,z1007,z4,z5,z7]),(0,[z1,z347,z3,z79,z7,z150])],[(0,[z192,z41,z3,z4,z5,z7]),(0,[z1,z821,z3,z4,z5,z7]),(0,[z1,z1008,z3,z4,z5,z7]),(0,[z14,z640,z3,z4,z5,z7]),(0,[z2,z3,z4,z5,z7,z1009])]],
   [[(0,[z1,z348,z3,z4,z5,z7]),(0,[z1,z178,z3,z4,z5,z274]),(0,[z115,z3,z17,z4,z5,z7]),(0,[z1,z92,z3,z4,z5,z7]),(0,[z1,z2,z3,z1010,z4,z7]),(0,[z339,z2,z1011,z4,z5,z7])],[(0,[z0,z23,z3,z4,z5,z521]),(0,[z1,z2,z3,z4,z5,z572]),(0,[z1,z2,z1012,z4,z5,z7]),(0,[z1,z2,z4,z5,z7,z1013]),(0,[z1,z3,z1014,z4,z5,z7]),(0,[z2,z3,z4,z1015,z5,z7])],[(0,[z23,z188,z3,z4,z5,z7]),(0,[z10,z23,z3,z4,z5,z7]),(0,[z1,z1016,z3,z4,z5,z7]),(0,[z1,z2,z1017,z4,z5,z7]),(0,[z1,z1018,z3,z4,z5,z7])],[(0,[z1,z1019,z23,z4,z5,z7]),(0,[z2,z128,z15,z4,z5,z7]),(0,[z14,z2,z3,z126,z4,z5]),(0,[z27,z2,z3,z17,z5,z7]),(0,[z1,z2,z829,z4,z5,z7]),(0,[z1,z405,z71,z4,z5,z7]),(0,[z1020,z2,z3,z4,z5,z7])],[(0,[z2,z3,z563,z4,z564,z7]),(0,[z2,z3,z490,z17,z4,z7]),(0,[z37,z1,z3,z679,z5,z7]),(0,[z1,z3,z28,z786,z5,z7])],[(0,[z1,z23,z376,z4,z5,z7]),(0,[z1,z3,z4,z1021,z5,z7]),(0,[z600,z2,z15,z4,z5,z7]),(0,[z37,z1,z3,z4,z73,z7]),(0,[z68,z3,z28,z4,z38,z7]),(0,[z1,z1022,z2,z4,z5,z7]),(0,[z2,z3,z1023,z4,z5,z7]),(0,[z1024,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z1025,z7])],[(0,[z365,z2,z3,z4,z5,z7]),(0,[z394,z3,z4,z5,z38,z7]),(0,[z469,z2,z3,z4,z5,z34]),(0,[z1026,z2,z3,z4,z5,z7]),(0,[z1027,z2,z3,z4,z5,z7]),(0,[z1028,z2,z3,z4,z5,z7]),(0,[z1,z502,z3,z4,z5,z20]),(0,[z332,z2,z3,z4,z5,z335]),(0,[z149,z1,z2,z22,z4,z7]),(0,[z1,z372,z182,z4,z5,z7])],[(0,[z1,z23,z3,z4,z5,z90]),(0,[z1,z1029,z3,z4,z5,z7]),(0,[z25,z2,z128,z4,z5,z7]),(0,[z1,z2,z3,z4,z1030,z7]),(0,[z1,z2,z1031,z4,z5,z7])],[(0,[z1032,z1,z3,z4,z5,z7]),(0,[z1,z3,z4,z5,z7,z1033])],[(0,[z314,z3,z28,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z1034]),(0,[z1,z2,z3,z4,z717,z48])],[(0,[z1,z2,z1035,z4,z5,z7]),(0,[z499,z23,z3,z4,z38,z7]),(0,[z23,z3,z4,z284,z5,z7]),(0,[z14,z2,z3,z353,z5,z7]),(0,[z26,z3,z17,z4,z5,z7]),(0,[z1,z2,z3,z79,z335,z150]),(0,[z1,z1036,z3,z4,z5,z7])],[(0,[z23,z3,z4,z5,z7,z258]),(0,[z14,z221,z3,z17,z5,z7]),(0,[z1,z3,z1037,z4,z5,z7]),(0,[z1,z1038,z3,z4,z5,z7])],[(0,[z1,z2,z1039,z4,z5,z7]),(0,[z14,z2,z3,z105,z5,z164]),(0,[z1,z1040,z3,z4,z5,z7]),(0,[z1,z3,z28,z4,z5,z805]),(0,[z1,z46,z3,z4,z5,z436])],[(0,[z23,z21,z3,z4,z38,z7]),(0,[z23,z3,z289,z4,z5,z7]),(0,[z221,z348,z3,z4,z5,z7]),(0,[z14,z2,z336,z4,z5,z7]),(0,[z2,z3,z4,z1041,z5,z7]),(0,[z1,z347,z4,z5,z7,z415]),(0,[z1,z2,z3,z156,z4,z717]),(0,[z1,z1042,z3,z4,z5,z7]),(0,[z1,z3,z4,z1043,z5,z7])],[(0,[z1,z1019,z2,z4,z5,z7]),(0,[z14,z41,z15,z4,z5,z7]),(0,[z282,z2,z3,z4,z38,z7]),(0,[z1,z2,z3,z4,z1044,z5]),(0,[z139,z3,z17,z4,z5,z7]),(0,[z2,z3,z4,z566,z5,z7]),(0,[z1,z165,z218,z4,z5,z7])],[(0,[z1,z3,z1045,z4,z5,z7])]],
   [[(0,[z1,z1046,z3,z4,z5,z7]),(0,[z2,z3,z4,z5,z38,z572]),(0,[z14,z2,z3,z4,z73,z274]),(0,[z1,z1047,z28,z4,z5,z7])],[(0,[z114,z56,z28,z4,z5,z7]),(0,[z1048,z2,z3,z4,z5,z7]),(0,[z2,z3,z4,z5,z7,z1049])],[(0,[z87,z23,z3,z4,z5,z135]),(0,[z1,z3,z4,z5,z7,z1050]),(0,[z695,z1,z2,z57,z5,z7]),(0,[z1,z139,z3,z4,z5,z158]),(0,[z14,z2,z3,z4,z5,z335]),(0,[z1,z3,z28,z342,z5,z7])],[(0,[z114,z2,z56,z4,z5,z7]),(0,[z1051,z1,z3,z4,z5,z7]),(0,[z1,z1052,z3,z4,z5,z7]),(1,[z1,z3,z786,z5,z7]),(0,[z365,z927,z3,z4,z5,z7]),(0,[z1,z1053,z3,z4,z5,z7])],[(0,[z172,z2,z3,z4,z5,z7]),(0,[z0,z146,z3,z4,z5,z7]),(0,[z1,z146,z15,z4,z5,z7]),(0,[z155,z2,z3,z4,z88,z7]),(0,[z1,z3,z4,z5,z245,z7]),(0,[z37,z64,z3,z4,z5,z7]),(0,[z1,z3,z4,z5,z942,z20]),(0,[z1,z1054,z3,z4,z5,z7])],[(0,[z1,z3,z4,z1055,z5,z7]),(0,[z161,z3,z17,z4,z5,z7]),(0,[z303,z2,z17,z4,z5,z7]),(0,[z1,z1056,z3,z4,z5,z7]),(0,[z37,z1,z3,z93,z82,z5]),(0,[z1,z1057,z3,z4,z5,z7])],[(0,[z541,z23,z3,z4,z5,z7]),(0,[z37,z365,z3,z4,z5,z7]),(0,[z1,z2,z3,z1058,z5,z7])],[(0,[z1,z584,z99,z4,z5,z7]),(0,[z1,z1059,z3,z4,z5,z7]),(0,[z1,z3,z4,z532,z174,z7])],[(0,[z1,z3,z189,z4,z5,z7]),(0,[z166,z3,z17,z4,z5,z7]),(0,[z1,z1060,z2,z4,z5,z7]),(0,[z369,z1,z3,z4,z5,z159]),(0,[z1061,z3,z4,z123,z5,z7]),(0,[z25,z2,z3,z4,z5,z1062]),(0,[z1,z1063,z3,z4,z5,z7])],[(0,[z1,z1064,z3,z4,z5,z7]),(0,[z469,z3,z28,z4,z5,z7]),(0,[z1065,z2,z3,z4,z5,z7]),(0,[z30,z1,z218,z4,z31,z7]),(0,[z1,z2,z4,z5,z66,z748])],[(0,[z1,z41,z3,z4,z5,z7]),(0,[z1,z41,z3,z4,z909,z5]),(0,[z1,z41,z3,z79,z7,z150]),(0,[z1,z1066,z3,z4,z5,z7]),(0,[z3,z17,z4,z5,z7,z1067]),(0,[z0,z348,z3,z4,z5,z7]),(0,[z1,z1068,z3,z4,z5,z7]),(0,[z2,z3,z126,z4,z123,z5]),(0,[z1,z165,z3,z4,z5,z260])],[(0,[z1,z3,z4,z5,z7,z1069]),(0,[z1,z2,z84,z4,z5,z7]),(0,[z0,z2,z3,z4,z5,z572]),(0,[z14,z2,z3,z4,z5,z158]),(0,[z1070,z2,z3,z4,z5,z7]),(0,[z1071,z1,z3,z4,z5,z7]),(0,[z37,z1,z372,z4,z5,z7]),(0,[z1,z28,z4,z5,z7,z415]),(0,[z1,z3,z1072,z4,z5,z7])],[(0,[z149,z1,z23,z4,z5,z7]),(0,[z2,z3,z126,z17,z4,z5]),(0,[z37,z68,z3,z4,z38,z7]),(0,[z1,z656,z19,z4,z5,z7]),(0,[z1,z54,z28,z4,z5,z7]),(0,[z1,z2,z79,z7,z415,z150]),(0,[z155,z2,z1073,z4,z5,z7])],[(0,[z1,z2,z15,z4,z5,z7]),(0,[z1,z138,z3,z4,z110,z7]),(1,[z2,z3,z4,z5,z773]),(0,[z1,z2,z3,z4,z315,z135])],[(0,[z32,z0,z3,z4,z5,z7]),(0,[z1,z2,z4,z5,z1074,z7]),(0,[z1,z2,z3,z4,z881,z7]),(0,[z37,z3,z17,z173,z5,z7])],[(0,[z1,z1075,z3,z4,z5,z7]),(0,[z1,z1076,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z884,z7]),(0,[z182,z3,z17,z4,z5,z7]),(0,[z1,z1077,z3,z4,z5,z7]),(0,[z1,z99,z4,z5,z557,z7])]],
   [[(0,[z1,z2,z3,z4,z5,z727]),(0,[z1,z1078,z3,z4,z5,z7]),(0,[z1,z1079,z3,z4,z5,z7]),(0,[z1,z3,z4,z1080,z5,z7]),(0,[z1,z161,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z1081,z5]),(0,[z1,z1082,z3,z4,z5,z7])],[(0,[z14,z23,z3,z4,z73,z7]),(0,[z172,z23,z3,z4,z5,z7]),(1,[z2,z1083,z4,z5,z7]),(0,[z347,z3,z4,z5,z7,z224])],[(0,[z178,z23,z3,z4,z5,z7]),(0,[z68,z41,z3,z4,z38,z7]),(0,[z1,z41,z3,z490,z4,z7]),(0,[z1,z2,z3,z1084,z4,z5]),(0,[z1,z2,z376,z4,z5,z34]),(0,[z858,z2,z3,z4,z5,z7]),(0,[z1,z3,z4,z1085,z5,z7])],[(0,[z41,z3,z4,z5,z7,z224]),(0,[z14,z26,z3,z4,z5,z7]),(0,[z1,z1086,z3,z4,z5,z7]),(0,[z14,z2,z3,z289,z5,z7]),(0,[z1,z2,z1087,z4,z5,z7]),(0,[z1,z3,z28,z184,z5,z7])],[(0,[z1,z656,z3,z4,z174,z7]),(0,[z1,z1088,z3,z4,z5,z7]),(0,[z2,z3,z4,z5,z7,z1089])],[(0,[z14,z2,z3,z4,z1090,z7]),(0,[z14,z2,z3,z4,z5,z1091]),(0,[z1,z3,z1092,z4,z5,z7])],[(0,[z314,z41,z3,z4,z5,z7]),(0,[z30,z1,z2,z4,z428,z7]),(0,[z1093,z2,z3,z4,z5,z7]),(0,[z1094,z1,z3,z4,z5,z7]),(0,[z1,z61,z81,z118,z5,z7])],[(0,[z1,z731,z3,z4,z5,z7]),(0,[z14,z221,z3,z4,z5,z7]),(0,[z2,z462,z17,z4,z5,z7]),(0,[z1095,z1,z2,z4,z5,z7]),(0,[z149,z1,z2,z79,z7,z150])],[(0,[z1,z23,z84,z4,z5,z7]),(0,[z1,z41,z462,z4,z5,z7]),(0,[z14,z195,z3,z4,z5,z7]),(0,[z1,z2,z1096,z4,z5,z7]),(0,[z37,z1,z3,z530,z5,z7])],[(0,[z1,z1097,z3,z4,z5,z7]),(0,[z325,z2,z128,z4,z5,z7]),(0,[z14,z2,z54,z4,z5,z7]),(0,[z14,z2,z3,z568,z5,z7]),(0,[z2,z336,z17,z4,z5,z7]),(0,[z1,z166,z252,z4,z5,z7]),(0,[z1098,z2,z3,z4,z5,z7]),(0,[z1099,z2,z3,z4,z5,z7])],[(0,[z32,z1,z3,z187,z5,z7]),(0,[z1,z166,z3,z4,z183,z7]),(0,[z37,z1,z3,z53,z5,z7]),(0,[z2,z3,z4,z1100,z5,z7]),(0,[z1,z372,z2,z11,z4,z5])],[(0,[z1,z23,z4,z5,z1074,z7]),(0,[z75,z2,z56,z4,z5,z7]),(0,[z1,z2,z912,z4,z5,z7])],[(0,[z1,z3,z4,z5,z7,z1101]),(0,[z14,z2,z997,z4,z5,z7]),(0,[z14,z2,z3,z488,z5,z7]),(0,[z14,z2,z1102,z4,z5,z7])],[(0,[z83,z2,z1083,z4,z5,z7]),(0,[z1,z3,z4,z5,z1103,z7]),(0,[z339,z2,z3,z4,z5,z135]),(0,[z155,z2,z3,z4,z5,z135]),(0,[z37,z30,z1,z4,z31,z7]),(0,[z37,z1,z3,z173,z5,z7])],[(0,[z1,z2,z1104,z4,z5,z7]),(0,[z1,z2,z3,z4,z1105,z7]),(0,[z1,z2,z56,z4,z5,z158]),(0,[z37,z1,z3,z4,z5,z164]),(1,[z2,z3,z1106,z5,z7]),(0,[z1,z3,z4,z5,z7,z1107]),(0,[z359,z1,z3,z28,z5,z7]),(0,[z1,z2,z4,z44,z5,z480])],[(0,[z1,z1108,z3,z4,z5,z7]),(0,[z1,z3,z4,z1109,z5,z7]),(0,[z1,z2,z1110,z4,z5,z7]),(0,[z1,z3,z1111,z4,z5,z7]),(0,[z1112,z2,z3,z4,z5,z7])]],
   [[(0,[z41,z327,z3,z4,z5,z7]),(0,[z1,z41,z3,z517,z4,z7]),(0,[z1,z3,z4,z5,z7,z1113]),(0,[z508,z41,z3,z4,z5,z7]),(0,[z14,z2,z3,z4,z88,z7]),(0,[z1,z868,z3,z4,z5,z7]),(0,[z3,z270,z1114,z4,z5,z7]),(0,[z1,z451,z4,z5,z66,z7]),(0,[z1,z1115,z3,z4,z5,z7])],[(0,[z41,z3,z4,z240,z5,z7]),(0,[z1,z1116,z3,z4,z5,z7]),(0,[z1,z2,z3,z1117,z4,z5]),(0,[z2,z61,z118,z17,z5,z7]),(0,[z1,z2,z3,z920,z4,z7]),(1,[z1,z823,z4,z5,z7]),(0,[z2,z3,z4,z1118,z5,z7]),(0,[z1,z3,z1119,z4,z5,z7])],[(0,[z0,z3,z189,z4,z5,z7]),(0,[z1,z3,z4,z1120,z5,z7]),(0,[z1,z2,z3,z253,z5,z12]),(0,[z30,z1,z2,z4,z513,z7]),(0,[z37,z1,z50,z4,z5,z66]),(0,[z1,z3,z4,z5,z7,z942]),(0,[z1,z1121,z3,z4,z5,z7])],[(0,[z37,z83,z128,z4,z5,z7]),(0,[z1,z1122,z3,z4,z5,z7]),(0,[z1,z1123,z3,z4,z5,z7]),(0,[z37,z1,z3,z144,z4,z5]),(0,[z1,z1124,z2,z4,z5,z7]),(0,[z1,z2,z4,z5,z7,z582]),(0,[z1125,z1,z3,z4,z5,z7])],[(0,[z1,z458,z3,z189,z5,z7]),(0,[z1,z2,z3,z4,z5,z1126]),(0,[z1,z41,z3,z4,z5,z521]),(0,[z14,z2,z3,z4,z1127,z7]),(0,[z30,z1,z2,z4,z5,z480]),(0,[z37,z1,z3,z323,z4,z5])],[(0,[z731,z2,z3,z4,z5,z7]),(0,[z1,z1128,z3,z4,z5,z7]),(0,[z422,z23,z3,z4,z5,z7]),(0,[z1,z2,z1129,z4,z5,z7]),(0,[z1,z2,z4,z5,z7,z400]),(0,[z1,z50,z451,z4,z5,z66]),(0,[z1,z3,z1130,z4,z5,z7]),(0,[z1,z1131,z3,z4,z5,z7])],[(0,[z37,z1,z3,z442,z5,z7]),(0,[z469,z41,z3,z4,z5,z7]),(0,[z2,z3,z969,z17,z4,z5]),(0,[z1,z3,z1132,z4,z5,z7]),(0,[z1,z50,z3,z4,z608,z5])],[(0,[z0,z2,z15,z4,z5,z7]),(0,[z1,z3,z1133,z4,z5,z7]),(0,[z1,z3,z4,z94,z5,z7]),(0,[z1,z1134,z3,z4,z5,z7])],[(0,[z497,z23,z3,z4,z5,z7]),(0,[z2,z3,z4,z73,z283,z7]),(0,[z2,z17,z4,z5,z181,z7]),(0,[z1,z2,z3,z4,z5,z335])],[(0,[z41,z3,z270,z4,z5,z7]),(0,[z1,z640,z3,z4,z5,z223]),(0,[z64,z2,z3,z338,z4,z5]),(0,[z1135,z2,z3,z4,z5,z7]),(0,[z1136,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z1137,z4,z5]),(0,[z1138,z1,z3,z4,z5,z7]),(0,[z92,z3,z17,z4,z5,z7]),(0,[z0,z143,z3,z4,z5,z7]),(0,[z1,z43,z823,z4,z5,z7])],[(0,[z25,z2,z56,z4,z5,z7]),(0,[z14,z178,z15,z4,z5,z7]),(0,[z14,z2,z3,z17,z73,z7]),(0,[z1,z2,z252,z4,z183,z7]),(0,[z1,z2,z4,z5,z7,z1139]),(0,[z1,z2,z3,z4,z5,z942])],[(0,[z14,z37,z3,z28,z5,z7]),(0,[z2,z3,z17,z4,z5,z335]),(0,[z1,z394,z3,z4,z88,z7]),(0,[z1,z28,z4,z5,z7,z582])],[(0,[z23,z3,z4,z187,z38,z7]),(0,[z192,z190,z3,z4,z5,z7])],[(0,[z30,z1,z23,z4,z31,z7]),(0,[z1,z3,z28,z4,z5,z572]),(0,[z14,z37,z84,z4,z5,z7]),(0,[z1,z99,z3,z4,z5,z90]),(0,[z1,z3,z1140,z4,z5,z7]),(0,[z1,z165,z2,z4,z383,z5])],[(0,[z14,z37,z3,z79,z5,z7]),(0,[z2,z50,z17,z4,z5,z66]),(0,[z2,z3,z11,z17,z5,z12]),(0,[z1,z1141,z3,z4,z5,z7]),(0,[z1142,z1,z3,z4,z5,z7])]],
   [[(0,[z1,z23,z336,z4,z5,z7]),(0,[z64,z2,z56,z4,z5,z7]),(0,[z14,z2,z3,z4,z283,z164]),(0,[z1,z2,z3,z4,z5,z1143]),(0,[z27,z3,z28,z17,z5,z7]),(0,[z1,z3,z4,z5,z174,z90]),(0,[z1,z80,z3,z4,z608,z5]),(0,[z365,z346,z3,z4,z5,z7])],[(0,[z1,z23,z3,z4,z5,z1126]),(0,[z1,z1144,z3,z4,z5,z7]),(0,[z1,z3,z4,z5,z7,z1067]),(0,[z1,z1145,z3,z4,z5,z7])],[(0,[z731,z23,z3,z4,z5,z7]),(0,[z1,z23,z4,z5,z7,z400]),(0,[z512,z41,z3,z4,z5,z7]),(0,[z14,z2,z3,z4,z5,z1146]),(0,[z2,z1147,z3,z4,z5,z7]),(0,[z37,z1,z252,z4,z5,z7]),(0,[z1,z2,z4,z44,z614,z7]),(0,[z1,z1148,z2,z4,z5,z7])],[(0,[z23,z3,z270,z4,z5,z7]),(0,[z1,z3,z1149,z4,z5,z7]),(0,[z41,z3,z4,z284,z5,z7]),(0,[z37,z1,z3,z4,z183,z7]),(0,[z365,z3,z28,z4,z5,z7]),(0,[z265,z3,z270,z4,z5,z7]),(0,[z1,z3,z4,z1150,z5,z7])],[(0,[z41,z3,z4,z5,z7,z258]),(0,[z1151,z3,z17,z4,z5,z7]),(0,[z1,z1152,z2,z4,z5,z7]),(0,[z148,z2,z3,z4,z5,z34]),(0,[z1,z372,z2,z4,z5,z135]),(0,[z2,z3,z4,z1153,z5,z7]),(0,[z1,z2,z3,z4,z5,z1154]),(0,[z217,z3,z4,z123,z5,z7]),(0,[z75,z2,z3,z4,z784,z7])],[(0,[z1,z23,z3,z4,z5,z335]),(0,[z2,z3,z17,z4,z5,z158]),(0,[z1,z1155,z3,z4,z5,z7]),(0,[z1,z3,z4,z1156,z5,z7]),(0,[z1,z3,z28,z4,z5,z480]),(0,[z1,z2,z787,z57,z5,z7]),(0,[z1,z2,z351,z4,z5,z415]),(0,[z1,z3,z4,z315,z7,z152]),(0,[z1157,z2,z3,z4,z5,z7])],[(0,[z1,z3,z4,z1158,z5,z7]),(0,[z3,z17,z4,z129,z5,z7])],[(0,[z1,z178,z3,z4,z5,z7]),(0,[z14,z2,z3,z664,z5,z7]),(0,[z1,z1159,z3,z4,z5,z7]),(0,[z14,z2,z903,z4,z5,z7]),(0,[z14,z3,z4,z129,z5,z7]),(0,[z1,z2,z3,z4,z5,z806]),(0,[z413,z1,z4,z107,z5,z7]),(0,[z1,z2,z336,z4,z5,z223]),(0,[z1,z1160,z3,z4,z5,z7]),(0,[z1,z3,z4,z5,z7,z1161]),(0,[z1,z1162,z3,z4,z5,z7])],[(0,[z1,z23,z1163,z4,z5,z7]),(0,[z2,z84,z17,z4,z5,z7]),(0,[z3,z17,z4,z1164,z5,z7]),(0,[z2,z3,z4,z564,z38,z7]),(0,[z87,z2,z3,z4,z5,z135]),(0,[z1,z2,z3,z4,z5,z808]),(0,[z1,z3,z4,z928,z174,z7]),(0,[z1165,z2,z3,z4,z5,z7])],[(0,[z14,z2,z4,z5,z181,z7]),(0,[z2,z15,z4,z5,z38,z7]),(0,[z3,z563,z189,z4,z5,z7]),(0,[z964,z3,z17,z4,z5,z7]),(0,[z1,z2,z3,z962,z4,z5]),(0,[z1,z165,z2,z4,z5,z545]),(0,[z1,z19,z218,z4,z5,z7]),(0,[z75,z2,z61,z118,z5,z7]),(0,[z30,z1,z2,z4,z31,z7])],[(0,[z37,z1,z3,z131,z5,z7]),(0,[z16,z2,z3,z4,z5,z34]),(0,[z37,z1,z1166,z4,z5,z7]),(0,[z1,z1167,z3,z4,z5,z7]),(0,[z1,z2,z4,z44,z7,z553])],[(0,[z75,z23,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z1091]),(0,[z2,z3,z91,z156,z17,z4]),(0,[z3,z28,z4,z123,z5,z7]),(0,[z1,z165,z2,z4,z5,z549]),(0,[z1,z1168,z2,z4,z5,z7])],[(0,[z2,z3,z17,z629,z5,z7]),(0,[z2,z3,z4,z1169,z5,z7]),(0,[z1,z1170,z3,z4,z5,z7]),(0,[z1,z3,z4,z1171,z5,z7]),(0,[z469,z1115,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z1172,z7]),(0,[z1,z970,z3,z4,z5,z7]),(0,[z2,z3,z17,z632,z5,z7]),(0,[z1,z3,z28,z4,z5,z6]),(0,[z332,z2,z3,z4,z97,z7]),(0,[z2,z3,z4,z5,z135,z773]),(0,[z1,z28,z4,z5,z7,z1013]),(0,[z151,z1,z171,z57,z5,z7]),(0,[z1173,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z11,z5,z498]),(0,[z1,z70,z3,z4,z63,z5])],[(0,[z1,z2,z3,z4,z5,z1174]),(0,[z1,z23,z3,z4,z5,z158]),(0,[z1,z1175,z3,z4,z5,z7]),(0,[z577,z23,z3,z4,z5,z7]),(0,[z1,z3,z1176,z4,z5,z7]),(0,[z14,z1177,z3,z4,z5,z7]),(0,[z172,z146,z3,z4,z5,z7]),(0,[z1,z218,z4,z5,z66,z7]),(0,[z1,z1178,z3,z4,z5,z7])],[(0,[z586,z23,z3,z4,z5,z7]),(0,[z1,z3,z4,z1179,z5,z7]),(0,[z14,z41,z84,z4,z5,z7]),(0,[z1,z3,z1180,z4,z5,z7]),(0,[z1,z1181,z3,z4,z5,z7]),(0,[z178,z146,z3,z4,z5,z7]),(0,[z1,z19,z296,z4,z5,z7]),(0,[z2,z3,z4,z5,z7,z1182])]],
   [[(0,[z221,z32,z3,z4,z5,z7]),(0,[z0,z2,z3,z4,z396,z7]),(0,[z14,z138,z3,z4,z5,z7]),(0,[z37,z1,z3,z137,z5,z7]),(0,[z1,z2,z3,z818,z4,z5]),(0,[z1,z3,z4,z5,z7,z152])],[(0,[z1,z2,z3,z4,z5,z1183]),(0,[z14,z15,z28,z4,z5,z7]),(0,[z1,z2,z3,z4,z1184,z7]),(0,[z1,z2,z3,z4,z5,z1185]),(0,[z469,z2,z4,z5,z7,z400]),(0,[z1,z1186,z3,z4,z5,z7])],[(0,[z1,z1187,z3,z4,z5,z7]),(0,[z37,z1,z3,z4,z63,z48]),(0,[z1,z1188,z28,z4,z5,z7]),(0,[z1,z307,z50,z4,z5,z66])],[(0,[z1,z138,z3,z4,z404,z7]),(0,[z2,z3,z4,z283,z7,z164]),(0,[z25,z2,z3,z4,z5,z783])],[(0,[z460,z41,z3,z4,z5,z7]),(0,[z83,z139,z128,z4,z5,z7]),(0,[z151,z1,z2,z517,z57,z7])],[(0,[z1,z620,z3,z4,z5,z219]),(0,[z1,z146,z84,z4,z5,z7]),(0,[z1189,z2,z3,z4,z5,z7]),(0,[z151,z1,z217,z57,z5,z7]),(0,[z1,z1190,z3,z4,z5,z7]),(0,[z1,z2,z3,z93,z4,z315])],[(0,[z1,z2,z71,z4,z5,z7]),(0,[z43,z99,z17,z4,z5,z7]),(0,[z1,z3,z1191,z4,z5,z7])],[(0,[z16,z23,z3,z4,z5,z34]),(0,[z1,z385,z3,z4,z5,z60]),(0,[z1,z2,z128,z4,z110,z7]),(0,[z14,z2,z3,z4,z73,z7]),(0,[z1,z80,z3,z213,z4,z5])],[(0,[z1,z190,z3,z4,z5,z7]),(0,[z1192,z2,z3,z4,z5,z7]),(0,[z1,z1193,z3,z4,z5,z7]),(0,[z165,z2,z3,z4,z566,z5]),(0,[z1,z2,z3,z861,z5,z12])],[(0,[z3,z189,z4,z160,z5,z7]),(0,[z1,z1194,z3,z4,z5,z7]),(0,[z364,z2,z56,z4,z5,z7]),(0,[z14,z2,z3,z105,z5,z274]),(0,[z1,z3,z4,z171,z5,z7]),(0,[z37,z1,z1195,z4,z5,z7]),(0,[z37,z1,z21,z4,z44,z7])],[(0,[z23,z3,z4,z5,z301,z7]),(0,[z2,z3,z4,z5,z135,z164]),(0,[z3,z189,z4,z5,z7,z598]),(0,[z2,z3,z17,z4,z88,z7]),(0,[z1,z3,z28,z4,z5,z521]),(0,[z37,z172,z3,z173,z5,z7]),(0,[z1,z3,z517,z28,z4,z7]),(0,[z1,z2,z4,z216,z5,z181]),(0,[z1,z2,z3,z11,z490,z12])],[(0,[z25,z23,z3,z4,z5,z7]),(0,[z1,z41,z3,z4,z5,z572]),(0,[z27,z3,z189,z17,z5,z7]),(0,[z3,z4,z5,z7,z152,z258])],[(0,[z1,z23,z54,z4,z5,z7]),(0,[z1,z3,z615,z28,z5,z7]),(0,[z1,z1196,z3,z4,z5,z7]),(0,[z3,z4,z5,z7,z292,z224]),(0,[z1,z2,z4,z5,z335,z415])],[(0,[z32,z1,z3,z17,z5,z7]),(0,[z27,z41,z3,z17,z5,z7]),(0,[z1,z1197,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z1198])],[(0,[z1,z2,z3,z91,z613,z4])],[(0,[z2,z84,z56,z4,z5,z7]),(0,[z37,z3,z4,z284,z5,z7])]],
   [[(0,[z64,z23,z3,z4,z5,z7]),(0,[z221,z1,z3,z131,z5,z7]),(0,[z365,z41,z3,z4,z5,z7]),(0,[z83,z2,z128,z4,z404,z7]),(0,[z14,z2,z3,z105,z283,z7]),(0,[z1,z2,z3,z4,z990,z7]),(0,[z1,z3,z28,z5,z7,z438]),(0,[z1,z2,z3,z4,z5,z1199])],[(0,[z1,z2,z3,z4,z404,z158]),(0,[z1,z1200,z3,z4,z5,z7]),(0,[z1,z104,z3,z4,z185,z7]),(0,[z37,z1,z3,z4,z216,z5]),(0,[z541,z3,z189,z4,z5,z7]),(0,[z1,z182,z4,z5,z7,z400])],[(0,[z1,z41,z3,z4,z5,z480]),(0,[z52,z3,z28,z17,z5,z7]),(0,[z37,z1,z3,z4,z5,z1201])],[(0,[z1,z23,z71,z4,z5,z7]),(0,[z1,z23,z3,z4,z88,z7]),(0,[z1,z2,z1202,z4,z5,z7]),(0,[z1203,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z861,z5])],[(0,[z14,z2,z3,z17,z5,z164]),(0,[z1,z1002,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z38,z335]),(0,[z1204,z2,z3,z4,z5,z7]),(0,[z2,z3,z4,z1205,z5,z7]),(0,[z25,z1206,z3,z4,z5,z7]),(0,[z1,z3,z4,z1207,z5,z7])],[(0,[z1,z1208,z3,z4,z5,z7]),(0,[z1,z190,z3,z4,z5,z6]),(0,[z37,z1,z3,z91,z156,z4]),(0,[z1,z46,z3,z4,z5,z159]),(0,[z1,z2,z3,z1209,z4,z5]),(0,[z1,z1210,z2,z3,z4,z5])],[(0,[z1,z3,z4,z1211,z5,z7]),(0,[z1,z190,z462,z4,z5,z7]),(0,[z1,z2,z3,z1212,z4,z7])],[(0,[z1,z117,z352,z4,z5,z7]),(0,[z1,z2,z3,z888,z4,z7]),(0,[z1,z2,z3,z1213,z4,z5])],[(0,[z1,z1214,z3,z4,z5,z7]),(0,[z397,z2,z3,z4,z38,z7]),(0,[z1215,z1,z3,z4,z5,z7]),(0,[z1,z640,z3,z4,z5,z7]),(0,[z1,z43,z502,z4,z5,z7]),(0,[z277,z104,z3,z4,z5,z7]),(0,[z1,z1216,z3,z4,z5,z7])],[(0,[z2,z3,z4,z212,z5,z7]),(0,[z37,z1,z3,z4,z110,z7]),(0,[z1217,z2,z3,z4,z5,z7]),(0,[z1,z3,z4,z5,z7,z1218]),(0,[z1,z80,z3,z4,z5,z571]),(0,[z64,z2,z3,z517,z4,z7]),(0,[z2,z3,z4,z5,z7,z1219]),(0,[z1,z92,z4,z44,z5,z7]),(0,[z1,z2,z3,z7,z803,z150]),(0,[z149,z332,z2,z4,z5,z7])],[(0,[z108,z23,z3,z4,z5,z7]),(0,[z1,z41,z3,z4,z5,z6]),(0,[z1,z1220,z3,z4,z5,z7]),(0,[z233,z3,z17,z4,z5,z7]),(0,[z1,z3,z1221,z4,z5,z7]),(0,[z1,z2,z3,z4,z869,z5]),(0,[z3,z28,z4,z566,z5,z7]),(0,[z149,z1,z2,z4,z5,z7])],[(0,[z2,z3,z4,z616,z5,z7]),(0,[z975,z3,z28,z4,z5,z7])],[(0,[z591,z23,z3,z4,z5,z7]),(0,[z1,z41,z4,z5,z7,z415]),(0,[z151,z1,z2,z368,z57,z7]),(0,[z1,z2,z3,z126,z4,z5]),(0,[z469,z3,z4,z5,z7,z152]),(0,[z1,z1222,z3,z4,z5,z7])],[(0,[z1,z2,z903,z4,z5,z7]),(0,[z114,z41,z56,z4,z5,z7]),(0,[z1,z2,z665,z4,z5,z66]),(0,[z2,z3,z4,z1106,z5,z7]),(0,[z1,z2,z3,z4,z1223,z7]),(0,[z1,z1224,z3,z4,z5,z7]),(0,[z1,z2,z4,z315,z7,z400]),(0,[z1225,z1,z2,z4,z5,z7])],[(0,[z277,z19,z3,z4,z5,z7]),(0,[z1,z2,z3,z1226,z4,z5])],[(0,[z1,z41,z3,z22,z187,z7]),(0,[z218,z3,z17,z4,z5,z7]),(0,[z1,z1151,z3,z4,z5,z7]),(0,[z1,z104,z3,z4,z639,z7])]],
   [[(0,[z37,z1,z3,z381,z5,z7]),(0,[z1,z2,z71,z4,z5,z521]),(0,[z37,z1,z741,z4,z5,z7]),(0,[z37,z1,z3,z4,z315,z7]),(0,[z1,z372,z28,z4,z5,z7]),(0,[z30,z25,z2,z4,z31,z7]),(0,[z1,z2,z4,z5,z1227,z7])],[(0,[z41,z3,z353,z4,z5,z7]),(0,[z2,z17,z4,z5,z7,z1228]),(0,[z1,z46,z3,z4,z216,z5]),(0,[z2,z3,z4,z5,z7,z1229]),(0,[z1230,z1,z3,z4,z5,z7]),(0,[z1,z1231,z2,z4,z5,z7])],[(0,[z2,z3,z1232,z4,z5,z7]),(0,[z1,z190,z3,z4,z5,z521]),(0,[z87,z2,z3,z4,z5,z773])],[(0,[z1233,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z1234]),(0,[z37,z1027,z3,z4,z5,z7]),(0,[z1,z1235,z3,z4,z5,z7])],[(0,[z1,z1236,z3,z4,z5,z7])],[(0,[z1,z2,z336,z4,z5,z7]),(0,[z1,z657,z99,z4,z5,z7]),(0,[z1,z2,z21,z72,z4,z7])],[(0,[z1,z41,z15,z4,z5,z7]),(0,[z1,z1237,z3,z4,z5,z7]),(0,[z1,z99,z4,z107,z5,z7]),(0,[z1,z3,z4,z1238,z5,z7]),(0,[z1,z3,z786,z173,z5,z7]),(0,[z1,z1239,z3,z4,z5,z7])],[(0,[z1,z23,z3,z4,z1240,z5]),(0,[z1,z1241,z3,z4,z5,z7]),(0,[z1,z1242,z3,z4,z5,z7]),(0,[z37,z149,z1,z4,z5,z7]),(0,[z1,z2,z3,z4,z1227,z7]),(0,[z2,z3,z4,z1243,z5,z7])],[(0,[z32,z1,z3,z4,z5,z7]),(0,[z1,z23,z3,z126,z4,z5]),(0,[z14,z217,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z73,z274]),(0,[z1,z2,z4,z5,z1244,z7]),(0,[z314,z1224,z3,z4,z5,z7]),(0,[z314,z3,z4,z129,z5,z7])],[(0,[z1,z3,z28,z4,z5,z90]),(0,[z1,z103,z4,z181,z174,z7]),(0,[z1,z2,z3,z4,z5,z1245]),(0,[z1,z372,z2,z4,z315,z7])],[(0,[z3,z189,z381,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z1246]),(0,[z14,z218,z3,z4,z5,z7]),(0,[z37,z1,z3,z4,z5,z274])],[(0,[z1,z2,z3,z4,z5,z1247]),(0,[z14,z178,z84,z4,z5,z7])],[(0,[z0,z23,z71,z4,z5,z7]),(0,[z14,z46,z3,z4,z5,z223]),(0,[z1,z2,z3,z4,z5,z1248]),(0,[z1,z3,z490,z28,z4,z7])],[(0,[z1,z2,z1163,z4,z5,z7]),(0,[z14,z265,z3,z4,z5,z7]),(0,[z37,z1,z3,z559,z5,z7]),(0,[z1249,z2,z3,z4,z5,z7]),(0,[z1,z165,z99,z4,z5,z20]),(0,[z1,z104,z3,z4,z928,z7])],[(0,[z1,z2,z1250,z4,z5,z7]),(0,[z1251,z2,z3,z4,z5,z7]),(0,[z1,z1252,z3,z4,z5,z7])]],
   [[(0,[z14,z2,z3,z4,z5,z164]),(0,[z62,z2,z17,z4,z5,z7]),(0,[z1,z1253,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z1254]),(0,[z37,z1,z4,z1255,z5,z7]),(0,[z1,z61,z28,z118,z5,z7]),(0,[z1,z372,z4,z5,z7,z152]),(0,[z996,z3,z4,z566,z5,z7])],[(0,[z75,z2,z3,z4,z5,z7]),(0,[z426,z2,z84,z4,z5,z7]),(0,[z2,z3,z17,z4,z73,z7]),(0,[z316,z3,z17,z4,z5,z7]),(0,[z1,z28,z4,z5,z7,z400]),(0,[z1,z3,z4,z162,z7,z191]),(0,[z1,z2,z3,z1256,z4,z7])],[(0,[z37,z1,z3,z4,z283,z7]),(0,[z2,z3,z351,z17,z4,z5]),(0,[z1,z2,z71,z4,z38,z7]),(0,[z1,z3,z4,z5,z573,z20]),(0,[z78,z1,z3,z4,z185,z7]),(0,[z37,z3,z4,z5,z7,z224]),(0,[z1,z3,z4,z1257,z5,z7])],[(0,[z23,z3,z4,z5,z283,z7]),(0,[z83,z2,z128,z4,z5,z7]),(0,[z114,z2,z15,z4,z5,z7]),(0,[z1258,z1,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z1259,z7]),(0,[z1,z1260,z3,z4,z5,z7]),(0,[z14,z166,z3,z4,z5,z7]),(0,[z497,z3,z189,z4,z5,z7]),(0,[z1,z2,z4,z5,z7,z1261]),(0,[z1,z80,z3,z4,z5,z90])],[(0,[z1,z2,z4,z5,z1262,z7]),(0,[z1,z2,z3,z4,z5,z158]),(0,[z14,z2,z50,z4,z5,z66]),(0,[z14,z2,z3,z1106,z5,z7]),(0,[z37,z1,z3,z4,z343,z5]),(0,[z1,z3,z91,z156,z28,z4]),(0,[z1263,z2,z3,z4,z5,z7]),(0,[z1,z2,z1264,z4,z5,z7])],[(0,[z1,z3,z1265,z4,z5,z7]),(0,[z14,z115,z3,z4,z5,z7]),(0,[z1,z217,z3,z338,z4,z5]),(0,[z1,z1266,z3,z4,z5,z7]),(0,[z149,z2,z4,z5,z7,z224]),(0,[z1,z2,z1011,z4,z5,z7])],[(0,[z23,z3,z442,z4,z5,z7]),(0,[z221,z1,z3,z381,z5,z7]),(0,[z14,z2,z3,z323,z4,z5]),(0,[z1,z3,z1267,z4,z5,z7])],[(0,[z68,z2,z3,z4,z914,z7])],[(0,[z14,z2,z3,z442,z5,z7]),(0,[z1,z3,z1268,z4,z5,z7]),(0,[z155,z2,z3,z4,z63,z48])],[(0,[z1,z141,z3,z4,z5,z223]),(0,[z14,z2,z1269,z4,z5,z7]),(0,[z2,z3,z4,z97,z283,z7]),(0,[z314,z2,z3,z4,z73,z7]),(0,[z0,z405,z3,z4,z97,z7]),(0,[z591,z2,z3,z4,z5,z34]),(0,[z1270,z1,z3,z4,z5,z7]),(0,[z37,z1,z3,z351,z4,z5])],[(0,[z1,z23,z3,z4,z73,z7]),(0,[z1,z2,z3,z22,z7,z803])],[(1,[z23,z3,z4,z283,z7]),(0,[z1,z41,z3,z368,z4,z7]),(0,[z1,z1271,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z1272,z7]),(0,[z314,z2,z3,z4,z97,z7]),(0,[z1,z3,z28,z482,z5,z7])],[(0,[z1,z26,z3,z4,z5,z7]),(0,[z2,z3,z4,z5,z283,z164]),(0,[z1,z3,z1273,z4,z5,z7]),(0,[z2,z3,z4,z1274,z5,z7]),(0,[z1,z715,z3,z4,z5,z7]),(0,[z1275,z2,z3,z4,z5,z7]),(0,[z2,z3,z1276,z4,z5,z7])],[(0,[z14,z23,z3,z4,z5,z164]),(0,[z1,z372,z41,z4,z5,z7]),(0,[z1,z41,z4,z5,z7,z582]),(0,[z1,z1277,z3,z4,z5,z7]),(0,[z1,z2,z4,z1227,z31,z7])],[(0,[z1,z2,z3,z4,z1090,z7]),(0,[z1,z3,z4,z5,z7,z1278]),(0,[z30,z1,z2,z323,z4,z31]),(0,[z339,z2,z3,z93,z82,z5])],[(0,[z1,z2,z3,z4,z1279,z7]),(0,[z1,z2,z3,z398,z82,z5]),(0,[z37,z327,z3,z4,z5,z7]),(0,[z1280,z2,z3,z4,z5,z7]),(0,[z30,z1,z2,z324,z4,z7]),(0,[z1281,z2,z3,z4,z5,z7])]],
   [[(0,[z83,z23,z128,z4,z5,z7]),(0,[z1,z41,z3,z4,z5,z983]),(0,[z37,z1,z1282,z4,z5,z7]),(0,[z37,z1,z303,z4,z5,z7]),(0,[z1,z3,z1283,z4,z5,z7]),(0,[z1,z3,z4,z63,z74,z48])],[(0,[z1,z1284,z3,z4,z5,z7]),(0,[z1,z195,z3,z4,z5,z7]),(0,[z25,z2,z3,z4,z5,z7]),(0,[z14,z146,z3,z4,z73,z7]),(0,[z441,z1,z3,z4,z331,z7])],[(0,[z1,z2,z54,z4,z5,z7]),(0,[z1,z1285,z3,z4,z5,z7])],[(0,[z1,z406,z3,z381,z5,z7]),(0,[z1,z2,z1286,z4,z5,z7]),(0,[z1,z99,z54,z4,z5,z7]),(0,[z1,z165,z2,z590,z4,z5]),(0,[z1,z1287,z3,z4,z5,z7])],[(0,[z14,z2,z252,z4,z5,z7]),(0,[z2,z1288,z3,z4,z5,z7]),(0,[z172,z3,z28,z4,z5,z7]),(0,[z365,z1175,z3,z4,z5,z7])],[(0,[z1,z2,z997,z4,z5,z7]),(0,[z1,z41,z376,z4,z5,z7]),(0,[z2,z128,z4,z175,z5,z7]),(0,[z14,z1289,z3,z4,z5,z7]),(0,[z14,z2,z3,z4,z1290,z7]),(0,[z1,z2,z1102,z4,z5,z7]),(0,[z14,z2,z3,z4,z183,z7]),(0,[z347,z3,z17,z4,z5,z7]),(0,[z37,z1,z3,z630,z5,z7]),(0,[z1,z3,z126,z28,z4,z5]),(0,[z2,z50,z3,z4,z566,z5])],[(0,[z40,z2,z3,z4,z283,z7]),(0,[z64,z2,z3,z4,z5,z7]),(0,[z149,z1,z2,z4,z38,z7])],[(0,[z41,z3,z17,z4,z5,z7]),(0,[z1,z2,z1291,z4,z5,z7]),(0,[z1,z41,z3,z4,z5,z90]),(0,[z14,z103,z3,z4,z174,z7]),(0,[z37,z1,z3,z4,z5,z1292]),(0,[z1,z1293,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z1294]),(0,[z2,z3,z4,z1295,z5,z7]),(0,[z1,z43,z556,z4,z5,z7]),(0,[z37,z3,z270,z4,z5,z7]),(0,[z1296,z2,z3,z4,z5,z7]),(0,[z1,z1297,z3,z4,z5,z7])],[(0,[z704,z41,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z88,z7]),(0,[z1,z3,z4,z1298,z5,z7]),(0,[z1,z2,z3,z11,z561,z5]),(0,[z1,z2,z3,z79,z7,z498])],[(0,[z14,z1299,z3,z4,z5,z7]),(0,[z1300,z1,z3,z4,z5,z7]),(0,[z37,z469,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z1301,z7]),(0,[z1,z2,z924,z4,z5,z7]),(0,[z1,z3,z1302,z4,z5,z7])],[(0,[z1303,z2,z3,z4,z5,z7]),(0,[z151,z2,z123,z57,z5,z7]),(0,[z30,z1,z2,z4,z343,z31]),(0,[z1,z165,z2,z4,z540,z5]),(0,[z1304,z2,z3,z4,z5,z7]),(0,[z1305,z2,z3,z4,z5,z7])],[(0,[z1,z3,z1306,z4,z5,z7]),(0,[z14,z2,z1166,z4,z5,z7]),(0,[z3,z17,z4,z5,z7,z260]),(0,[z1,z1307,z3,z4,z5,z7]),(0,[z1,z3,z4,z5,z7,z1308])],[(0,[z14,z3,z4,z5,z7,z260]),(0,[z1,z2,z3,z4,z1127,z7]),(0,[z1,z2,z4,z5,z7,z1309])],[(0,[z14,z84,z28,z4,z5,z7]),(0,[z1,z3,z1310,z4,z5,z7]),(0,[z1,z46,z3,z4,z5,z295]),(0,[z1,z2,z4,z44,z1227,z7]),(0,[z1311,z1,z3,z4,z5,z7])],[(0,[z37,z1,z3,z4,z404,z7]),(0,[z1,z3,z4,z5,z928,z7]),(0,[z1,z1312,z3,z4,z5,z7])]],
   [[(0,[z14,z1313,z3,z4,z5,z7]),(0,[z14,z37,z3,z4,z73,z7]),(0,[z14,z2,z3,z105,z5,z7]),(0,[z1,z394,z252,z4,z5,z7]),(0,[z1,z3,z28,z4,z1081,z5]),(0,[z64,z925,z3,z4,z5,z7]),(0,[z1,z3,z4,z1314,z5,z7])],[(0,[z23,z3,z17,z4,z5,z7]),(0,[z230,z23,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z1315,z7]),(0,[z1,z1316,z3,z4,z5,z7]),(0,[z14,z2,z3,z4,z5,z1317]),(0,[z265,z3,z17,z4,z5,z7]),(0,[z2,z17,z4,z5,z7,z1318]),(0,[z1,z394,z3,z4,z183,z7]),(0,[z75,z2,z3,z4,z5,z963]),(0,[z1,z2,z1073,z4,z5,z7])],[(0,[z1,z3,z4,z1319,z5,z7]),(0,[z1,z178,z84,z4,z5,z7]),(0,[z1,z640,z3,z4,z5,z90]),(0,[z332,z1320,z3,z4,z5,z7])],[(0,[z1,z2,z3,z1321,z4,z5]),(0,[z1,z462,z28,z4,z5,z7]),(0,[z37,z3,z4,z5,z7,z258]),(0,[z1,z165,z28,z4,z5,z198]),(0,[z1,z2,z1322,z4,z5,z7]),(0,[z1,z165,z2,z4,z5,z641])],[(0,[z14,z2,z3,z4,z63,z48]),(0,[z1,z178,z15,z4,z5,z7]),(0,[z2,z3,z4,z73,z38,z7]),(0,[z1323,z2,z3,z4,z5,z7]),(0,[z1,z103,z3,z4,z513,z7]),(0,[z1,z1324,z3,z4,z5,z7])],[(0,[z37,z1,z3,z269,z5,z7]),(0,[z221,z327,z3,z4,z5,z7]),(0,[z1,z336,z28,z4,z5,z7])],[(0,[z0,z23,z3,z4,z97,z7]),(0,[z14,z372,z2,z4,z5,z7]),(0,[z221,z3,z4,z240,z5,z7]),(0,[z371,z3,z17,z4,z5,z7]),(0,[z1,z2,z71,z4,z5,z6]),(0,[z1,z62,z43,z4,z5,z7]),(0,[z1325,z1,z3,z4,z5,z7]),(0,[z30,z1,z2,z4,z578,z7]),(0,[z1326,z1,z3,z4,z5,z7])],[(0,[z558,z41,z3,z4,z5,z7]),(0,[z75,z3,z81,z4,z5,z7]),(0,[z30,z1,z2,z4,z646,z7]),(0,[z1,z2,z490,z4,z7,z400]),(0,[z1327,z1,z3,z4,z5,z7])],[(0,[z600,z2,z3,z4,z73,z7]),(0,[z1,z2,z3,z1328,z4,z5]),(0,[z37,z1,z3,z338,z4,z5]),(0,[z332,z3,z4,z5,z7,z292]),(0,[z149,z1,z4,z5,z7,z292])],[(0,[z633,z41,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z1329]),(0,[z1,z2,z3,z4,z283,z164]),(0,[z1,z1330,z3,z4,z5,z7]),(0,[z2,z3,z4,z1331,z5,z7]),(0,[z952,z3,z4,z616,z5,z7]),(0,[z1,z3,z4,z63,z608,z48])],[(0,[z2,z3,z17,z4,z5,z164]),(0,[z14,z2,z3,z93,z82,z5]),(0,[z147,z1,z259,z4,z5,z7]),(0,[z1,z1332,z3,z4,z5,z7])],[(0,[z14,z2,z21,z4,z44,z7]),(0,[z1,z2,z3,z4,z5,z1146]),(0,[z1333,z2,z17,z4,z5,z7]),(0,[z3,z17,z4,z1334,z5,z7]),(0,[z1,z2,z3,z4,z914,z7]),(0,[z1,z2,z3,z4,z1335,z5]),(0,[z1,z54,z4,z5,z223,z7]),(0,[z1336,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z1337,z4,z5])],[(0,[z14,z23,z3,z105,z5,z7]),(0,[z32,z3,z17,z4,z5,z7]),(0,[z1,z3,z1114,z4,z5,z7]),(0,[z1,z1338,z3,z4,z5,z7]),(0,[z1339,z2,z3,z4,z5,z7]),(0,[z1,z80,z3,z4,z5,z8]),(0,[z2,z3,z4,z1340,z5,z7])],[(0,[z1,z1341,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z1240,z5]),(0,[z1,z3,z4,z5,z7,z1342]),(0,[z2,z3,z17,z1106,z5,z7]),(0,[z2,z3,z17,z4,z1343,z7]),(0,[z1,z2,z21,z4,z516,z7])],[(0,[z32,z108,z3,z4,z5,z7]),(0,[z23,z3,z4,z38,z7,z150]),(0,[z2,z3,z247,z17,z5,z7]),(0,[z1,z2,z4,z787,z5,z7]),(0,[z1,z265,z61,z118,z5,z7]),(0,[z1,z2,z3,z4,z5,z748])]],
   [[(0,[z1,z3,z28,z353,z5,z7]),(0,[z14,z2,z3,z4,z5,z1344]),(0,[z1,z3,z4,z129,z5,z7]),(0,[z1,z2,z3,z4,z5,z1345]),(0,[z1,z3,z4,z5,z7,z1346])],[(0,[z172,z41,z3,z4,z5,z7]),(0,[z14,z2,z3,z17,z5,z274]),(0,[z1,z2,z3,z630,z7,z150]),(1,[z1,z2,z4,z5,z748])],[(0,[z1,z139,z3,z4,z110,z7]),(0,[z14,z2,z3,z4,z1347,z7]),(0,[z190,z3,z17,z4,z5,z7]),(0,[z1,z3,z4,z1164,z5,z7]),(0,[z1,z2,z4,z5,z181,z7]),(0,[z151,z1,z2,z561,z5,z7])],[(0,[z377,z2,z56,z4,z5,z7]),(0,[z14,z2,z3,z4,z216,z5]),(0,[z3,z17,z4,z5,z7,z292]),(0,[z0,z2,z3,z4,z88,z7]),(0,[z1348,z1,z2,z4,z5,z7]),(0,[z1,z3,z4,z216,z608,z5]),(0,[z1,z1349,z3,z4,z5,z7])],[(0,[z1,z1350,z3,z4,z5,z7]),(0,[z14,z2,z3,z4,z5,z1201]),(0,[z14,z2,z15,z4,z73,z7]),(0,[z14,z3,z4,z5,z7,z292]),(0,[z1,z2,z3,z1351,z5,z7]),(0,[z16,z233,z3,z4,z5,z34]),(0,[z1352,z2,z3,z4,z5,z7]),(0,[z1,z303,z2,z4,z63,z5])],[(0,[z14,z43,z99,z4,z5,z7]),(0,[z1,z217,z3,z517,z4,z7]),(0,[z1,z50,z4,z5,z66,z260])],[(0,[z1,z2,z3,z4,z5,z1353]),(0,[z2,z3,z253,z17,z5,z7])],[(0,[z1,z1354,z3,z4,z5,z7]),(0,[z14,z2,z3,z432,z5,z7]),(0,[z14,z2,z3,z91,z156,z4]),(0,[z1,z1177,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z1355,z7]),(0,[z1,z99,z4,z5,z7,z645])],[(0,[z1,z1356,z3,z4,z5,z7]),(0,[z1,z41,z84,z4,z5,z7]),(0,[z1,z186,z514,z4,z5,z7]),(0,[z1,z1357,z3,z4,z5,z7]),(0,[z1,z3,z1358,z4,z5,z7]),(1,[z146,z3,z4,z283,z7]),(0,[z14,z2,z3,z17,z283,z7]),(0,[z37,z16,z3,z4,z5,z34]),(0,[z1,z3,z28,z4,z5,z335]),(0,[z1,z3,z11,z28,z5,z12]),(0,[z1,z2,z3,z4,z5,z1359]),(0,[z1,z2,z3,z82,z861,z5])],[(0,[z1,z138,z3,z4,z5,z7]),(1,[z3,z381,z17,z5,z7]),(0,[z1,z1360,z3,z4,z5,z7]),(0,[z1361,z1,z3,z4,z5,z7]),(0,[z1,z2,z3,z1362,z4,z5]),(0,[z1,z3,z28,z538,z5,z7]),(0,[z1,z2,z4,z5,z7,z1363]),(0,[z30,z1,z2,z4,z662,z7]),(0,[z1,z347,z3,z4,z5,z335])],[(0,[z14,z146,z3,z4,z5,z164]),(0,[z1,z15,z28,z4,z5,z7])],[(0,[z2,z1083,z56,z4,z5,z7]),(0,[z14,z2,z3,z4,z110,z7])],[(0,[z14,z307,z3,z4,z5,z7]),(0,[z1,z2,z3,z517,z338,z4]),(0,[z1364,z2,z3,z4,z5,z7])],[(0,[z14,z2,z3,z194,z5,z7]),(0,[z195,z3,z17,z4,z5,z7]),(0,[z1,z3,z4,z1365,z5,z7]),(0,[z25,z2,z3,z4,z38,z7]),(0,[z1,z43,z4,z5,z636,z7]),(0,[z1,z3,z4,z162,z928,z7]),(1,[z1,z2,z4,z1227,z7]),(0,[z1,z2,z3,z91,z4,z527])],[(0,[z1,z3,z4,z5,z7,z1366]),(0,[z1,z1367,z3,z4,z5,z7]),(0,[z2,z3,z4,z5,z274,z34]),(0,[z2,z3,z17,z5,z7,z674]),(0,[z2,z3,z4,z1368,z5,z7]),(0,[z75,z3,z28,z4,z5,z7]),(0,[z1369,z2,z3,z4,z5,z7]),(0,[z1,z165,z2,z293,z4,z5])],[(0,[z1,z23,z4,z5,z181,z7]),(0,[z1,z3,z4,z1370,z5,z7]),(0,[z2,z3,z17,z4,z183,z7]),(0,[z1,z1371,z2,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z1372])]],
   [[(0,[z51,z2,z3,z4,z5,z7]),(0,[z325,z23,z3,z4,z5,z7]),(0,[z1,z165,z41,z4,z5,z198]),(0,[z1,z52,z3,z381,z5,z7]),(0,[z1,z2,z3,z4,z73,z7]),(0,[z1,z3,z1373,z4,z5,z7])],[(0,[z1,z2,z1374,z4,z5,z7])],[(0,[z14,z2,z3,z4,z315,z7]),(0,[z37,z1,z3,z79,z7,z150]),(0,[z1,z3,z4,z1375,z5,z7]),(0,[z1,z3,z4,z5,z7,z1376]),(0,[z1,z3,z490,z4,z7,z152])],[(0,[z14,z2,z1377,z4,z5,z7]),(0,[z14,z2,z3,z203,z5,z7]),(0,[z1,z2,z3,z4,z88,z34]),(0,[z87,z2,z376,z4,z5,z135]),(0,[z1,z3,z4,z5,z7,z260]),(0,[z1,z2,z1047,z4,z5,z7]),(0,[z1,z3,z4,z1378,z5,z7]),(0,[z2,z3,z4,z1379,z5,z7])],[(0,[z83,z2,z128,z4,z5,z572]),(0,[z1,z2,z4,z5,z7,z1380]),(0,[z1,z1381,z3,z4,z5,z7]),(0,[z1,z3,z1382,z4,z5,z7]),(0,[z64,z2,z3,z368,z4,z7]),(0,[z314,z2,z3,z4,z5,z1359])],[(0,[z1,z3,z4,z786,z5,z7]),(0,[z37,z1,z3,z319,z5,z7]),(0,[z3,z28,z4,z212,z5,z7]),(0,[z314,z1383,z3,z4,z5,z7]),(0,[z1,z3,z4,z1384,z5,z7])],[(0,[z2,z3,z17,z131,z5,z7]),(0,[z2,z128,z1083,z4,z5,z7]),(0,[z1,z2,z1385,z4,z5,z7]),(0,[z1,z3,z4,z5,z223,z90]),(0,[z1386,z1,z2,z4,z5,z7]),(0,[z1,z2,z4,z63,z582,z48])],[(0,[z1,z23,z252,z4,z5,z7]),(0,[z2,z3,z17,z4,z5,z1387]),(0,[z37,z192,z3,z4,z5,z7]),(0,[z3,z28,z4,z616,z5,z7]),(0,[z365,z165,z2,z4,z5,z7]),(0,[z1388,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z1389,z7]),(0,[z1,z23,z3,z4,z183,z7]),(0,[z14,z37,z3,z173,z5,z7]),(0,[z14,z2,z3,z144,z4,z5]),(0,[z87,z3,z28,z4,z5,z135]),(0,[z37,z3,z212,z173,z5,z7]),(0,[z1,z103,z62,z4,z5,z7])],[(0,[z37,z1,z3,z786,z5,z7]),(0,[z1,z2,z4,z5,z748,z198])],[(0,[z2,z3,z4,z5,z7,z224]),(0,[z16,z3,z28,z4,z5,z34]),(0,[z1,z1390,z3,z4,z5,z7])],[(0,[z40,z3,z4,z160,z5,z7]),(0,[z1,z1391,z3,z4,z5,z7]),(0,[z1,z3,z28,z4,z1090,z7]),(0,[z1,z303,z28,z4,z5,z7]),(0,[z25,z346,z3,z4,z5,z7]),(0,[z1,z3,z4,z5,z7,z1392]),(0,[z1,z372,z2,z93,z4,z5]),(1,[z1,z2,z3,z4,z717])],[(0,[z87,z2,z3,z4,z5,z274]),(0,[z1,z1393,z3,z4,z5,z7])],[(0,[z51,z23,z3,z4,z5,z7]),(0,[z83,z2,z3,z4,z283,z7]),(0,[z14,z80,z3,z4,z5,z20]),(0,[z37,z1,z61,z118,z5,z7]),(0,[z1,z2,z1188,z4,z5,z7]),(0,[z1,z1394,z3,z4,z5,z7]),(0,[z314,z2,z1374,z4,z5,z7])],[(0,[z1,z2,z1395,z4,z5,z7]),(0,[z2,z1083,z3,z4,z5,z7]),(0,[z1,z2,z56,z4,z110,z7]),(0,[z2,z3,z17,z4,z63,z48]),(0,[z469,z2,z3,z4,z5,z135]),(0,[z1,z2,z99,z4,z5,z480]),(0,[z3,z189,z4,z212,z5,z7]),(0,[z25,z3,z28,z4,z5,z7]),(0,[z1396,z2,z3,z4,z5,z7]),(0,[z1,z2,z1397,z4,z5,z7])],[(0,[z1,z2,z3,z4,z97,z6]),(0,[z1398,z2,z3,z4,z5,z7]),(0,[z30,z1,z346,z4,z31,z7]),(0,[z332,z2,z3,z351,z4,z5]),(0,[z1,z2,z3,z22,z448,z7]),(0,[z339,z1399,z3,z4,z5,z7])]],
   [[(0,[z23,z3,z4,z5,z449,z7]),(0,[z14,z2,z3,z4,z283,z274]),(0,[z37,z1,z462,z4,z5,z7]),(0,[z1,z2,z3,z93,z82,z5]),(0,[z1,z2,z4,z5,z7,z1400]),(0,[z1,z2,z3,z4,z717,z63])],[(0,[z1,z1401,z3,z4,z5,z7]),(0,[z600,z2,z3,z4,z5,z164]),(0,[z2,z3,z4,z5,z914,z7]),(0,[z1,z1402,z3,z4,z5,z7])],[(0,[z0,z1356,z3,z4,z5,z7]),(0,[z1,z41,z4,z5,z7,z400]),(0,[z1,z165,z2,z4,z5,z689]),(0,[z1,z1403,z3,z4,z5,z7]),(0,[z1404,z2,z3,z4,z5,z7])],[(0,[z377,z23,z3,z4,z5,z7]),(0,[z0,z138,z3,z4,z5,z7]),(0,[z87,z2,z3,z4,z283,z7]),(0,[z348,z3,z17,z4,z5,z7]),(0,[z64,z3,z28,z4,z5,z7]),(0,[z1,z165,z2,z399,z4,z5])],[(0,[z1,z3,z4,z5,z7,z1405]),(0,[z30,z1,z2,z677,z4,z7]),(0,[z1,z3,z79,z7,z292,z150]),(0,[z1,z1320,z3,z4,z5,z7])],[(0,[z1,z41,z3,z4,z5,z335]),(0,[z1,z3,z4,z1406,z5,z7])],[(0,[z23,z3,z4,z5,z456,z7]),(0,[z14,z2,z3,z4,z343,z5]),(0,[z405,z3,z17,z4,z5,z7]),(0,[z1,z70,z3,z4,z63,z48])],[(0,[z1,z23,z3,z4,z63,z48]),(0,[z146,z3,z4,z5,z283,z7]),(0,[z14,z3,z28,z4,z73,z7]),(0,[z1,z2,z3,z4,z1407,z7]),(0,[z37,z1,z3,z11,z5,z12])],[(0,[z165,z2,z17,z4,z5,z198]),(0,[z37,z1,z3,z517,z4,z7]),(0,[z2,z3,z4,z1408,z5,z7]),(0,[z1,z2,z118,z787,z5,z7]),(0,[z1,z3,z4,z5,z7,z1409])],[(0,[z32,z23,z3,z17,z5,z7]),(0,[z1,z2,z128,z338,z4,z5]),(0,[z14,z165,z2,z4,z5,z198]),(0,[z1,z3,z4,z5,z223,z682])],[(0,[z108,z146,z3,z4,z5,z7]),(0,[z14,z23,z3,z4,z5,z274]),(0,[z14,z146,z3,z105,z5,z7]),(0,[z0,z2,z3,z4,z73,z7]),(0,[z104,z3,z17,z4,z162,z7]),(0,[z3,z451,z17,z4,z5,z7]),(0,[z1,z2,z11,z5,z400,z12])],[(0,[z75,z41,z3,z4,z5,z7]),(1,[z2,z15,z4,z283,z7]),(0,[z14,z2,z3,z351,z4,z5]),(0,[z1,z2,z3,z4,z5,z1410]),(0,[z1,z998,z2,z4,z5,z7]),(0,[z1,z2,z3,z79,z655,z7])],[(0,[z1,z2,z3,z4,z5,z1411]),(0,[z0,z2,z3,z4,z97,z7]),(0,[z1,z2,z3,z4,z5,z773]),(0,[z2,z1412,z3,z4,z5,z7]),(0,[z1,z1413,z3,z4,z5,z7])],[(0,[z1,z23,z3,z93,z82,z5]),(0,[z14,z2,z15,z4,z5,z164]),(0,[z1,z1414,z3,z4,z5,z7]),(0,[z2,z3,z17,z4,z216,z5]),(0,[z1,z3,z4,z1415,z5,z7]),(0,[z2,z3,z4,z1416,z5,z7])],[(0,[z1,z23,z21,z4,z44,z7]),(0,[z1,z41,z4,z5,z1262,z7]),(0,[z14,z178,z3,z4,z73,z7]),(0,[z1,z1417,z3,z4,z5,z7]),(0,[z1079,z3,z17,z4,z5,z7]),(0,[z2,z3,z4,z211,z5,z34]),(0,[z1,z1418,z3,z4,z5,z7]),(0,[z1,z1419,z3,z4,z5,z7]),(0,[z3,z4,z284,z129,z5,z7])],[(0,[z114,z26,z56,z4,z5,z7]),(0,[z14,z2,z1420,z4,z5,z7]),(0,[z2,z3,z4,z1421,z5,z7]),(0,[z2,z3,z17,z5,z7,z9]),(0,[z339,z2,z724,z4,z5,z7])]],
   [[(0,[z108,z348,z3,z4,z5,z7]),(0,[z1,z2,z1083,z4,z5,z7]),(0,[z1,z1422,z3,z4,z5,z7]),(0,[z1,z43,z259,z4,z5,z7]),(0,[z1,z1423,z3,z4,z5,z7]),(0,[z1,z2,z3,z1424,z5,z7])],[(0,[z14,z23,z3,z4,z283,z7]),(0,[z14,z2,z3,z4,z5,z1425]),(0,[z2,z3,z452,z4,z7,z598]),(0,[z1,z2,z112,z4,z5,z480]),(0,[z2,z3,z1426,z4,z5,z7]),(0,[z1,z372,z2,z11,z5,z12])],[(0,[z23,z3,z472,z4,z5,z7]),(0,[z1,z217,z3,z4,z5,z7]),(0,[z1427,z2,z3,z4,z5,z7]),(0,[z149,z1,z2,z4,z5,z335])],[(0,[z1,z2,z3,z4,z1428,z7]),(0,[z1,z19,z409,z4,z5,z7]),(0,[z1,z70,z3,z91,z4,z5])],[(0,[z23,z3,z552,z4,z5,z7]),(0,[z114,z195,z56,z4,z5,z7]),(0,[z215,z2,z4,z175,z5,z7]),(0,[z1,z218,z3,z4,z5,z7])],[(0,[z87,z41,z3,z4,z5,z135]),(0,[z14,z139,z3,z4,z5,z7]),(0,[z2,z3,z17,z4,z110,z7]),(0,[z3,z17,z4,z5,z7,z1429]),(0,[z1,z691,z112,z4,z5,z7]),(0,[z192,z103,z3,z4,z174,z7])],[(0,[z1,z23,z3,z4,z216,z5]),(0,[z546,z41,z3,z4,z5,z7]),(0,[z14,z2,z3,z4,z5,z1430]),(0,[z1,z3,z4,z1431,z5,z7]),(0,[z2,z3,z144,z17,z4,z5]),(0,[z37,z1,z3,z4,z846,z7]),(0,[z1,z46,z3,z4,z5,z223]),(0,[z1,z303,z4,z5,z7,z74])],[(0,[z16,z41,z3,z4,z5,z34]),(0,[z14,z444,z3,z4,z5,z7]),(0,[z2,z3,z393,z4,z229,z5]),(0,[z1,z265,z3,z4,z5,z7]),(0,[z30,z1,z2,z4,z1227,z7])],[(0,[z1,z139,z3,z4,z404,z7]),(0,[z479,z2,z3,z4,z5,z274]),(0,[z1,z19,z823,z4,z5,z7]),(0,[z1432,z2,z3,z4,z5,z7]),(0,[z1,z1433,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z164]),(0,[z14,z37,z3,z105,z5,z7])],[(0,[z2,z3,z4,z284,z5,z7]),(0,[z444,z3,z17,z4,z5,z7]),(0,[z0,z2,z462,z4,z97,z7])],[(0,[z1,z3,z4,z797,z5,z7]),(0,[z25,z41,z3,z4,z5,z7]),(0,[z2,z3,z4,z110,z38,z7]),(0,[z2,z3,z4,z5,z7,z258]),(0,[z1,z2,z4,z5,z7,z1228]),(0,[z37,z1,z3,z373,z5,z7]),(0,[z1,z3,z4,z136,z174,z7])],[(0,[z1,z166,z3,z4,z5,z7]),(0,[z1,z1061,z3,z4,z5,z7]),(0,[z1,z41,z54,z4,z5,z7]),(0,[z2,z3,z17,z4,z315,z7])],[(0,[z40,z3,z381,z4,z5,z7]),(0,[z1,z3,z1434,z4,z5,z7]),(0,[z14,z3,z220,z105,z5,z7]),(0,[z1,z2,z3,z1106,z5,z7]),(0,[z1,z2,z3,z4,z1343,z7]),(0,[z1,z2,z50,z4,z5,z66]),(0,[z1,z2,z3,z1435,z4,z5]),(0,[z1,z2,z3,z187,z7,z803])],[(0,[z1,z115,z3,z4,z5,z7]),(0,[z1,z23,z3,z4,z110,z7]),(0,[z1,z190,z71,z4,z5,z7]),(0,[z1,z2,z3,z144,z4,z5])],[(0,[z23,z3,z4,z5,z38,z7]),(0,[z479,z2,z3,z4,z283,z7]),(0,[z3,z17,z4,z1436,z5,z7]),(0,[z1,z2,z3,z323,z4,z5])]],
   [[(0,[z64,z41,z3,z4,z5,z7]),(0,[z1,z3,z1437,z4,z5,z7]),(0,[z30,z1,z92,z4,z5,z7])],[(0,[z14,z2,z3,z4,z404,z7]),(0,[z14,z2,z3,z4,z5,z1438]),(0,[z2,z3,z4,z5,z135,z515]),(0,[z51,z52,z3,z28,z5,z7]),(0,[z1,z2,z3,z126,z368,z4])],[(0,[z277,z23,z3,z4,z5,z7]),(0,[z1,z2,z1269,z4,z5,z7]),(0,[z1,z1439,z3,z4,z5,z7]),(0,[z1,z2,z3,z1440,z4,z7])],[(0,[z1,z117,z112,z4,z5,z7]),(0,[z1,z41,z71,z4,z5,z7]),(0,[z1,z103,z3,z4,z420,z7]),(0,[z14,z2,z3,z4,z957,z7]),(0,[z64,z2,z15,z4,z5,z7]),(0,[z37,z27,z3,z17,z5,z7]),(0,[z1,z2,z4,z5,z7,z1441]),(0,[z2,z3,z4,z1442,z5,z7]),(0,[z3,z4,z5,z7,z1069,z224]),(0,[z155,z765,z3,z4,z5,z7])],[(0,[z14,z41,z3,z4,z73,z7]),(0,[z382,z41,z3,z4,z5,z7]),(0,[z339,z2,z3,z4,z5,z274]),(0,[z1,z165,z2,z4,z5,z65]),(1,[z1,z2,z3,z861,z5]),(0,[z339,z767,z3,z4,z5,z7])],[(0,[z1,z23,z3,z4,z315,z7]),(0,[z146,z3,z17,z4,z5,z7]),(0,[z14,z2,z84,z4,z73,z7])],[(0,[z1,z23,z3,z4,z5,z164]),(0,[z14,z2,z3,z273,z5,z7]),(0,[z37,z3,z17,z4,z5,z7]),(0,[z1,z2,z3,z4,z283,z274]),(0,[z1,z3,z977,z4,z5,z7]),(0,[z1,z2,z1443,z4,z5,z7]),(0,[z0,z2,z3,z4,z97,z521]),(0,[z1,z3,z628,z4,z345,z5]),(0,[z1,z103,z3,z4,z612,z7])],[(0,[z1,z2,z3,z4,z5,z1444])],[(0,[z108,z3,z189,z4,z5,z7]),(0,[z1,z134,z142,z4,z5,z7]),(0,[z1,z358,z3,z4,z420,z7]),(0,[z2,z3,z4,z5,z38,z164]),(0,[z1,z3,z4,z5,z7,z1445]),(0,[z2,z3,z4,z5,z7,z1446]),(0,[z1,z891,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z892,z7])],[(0,[z1095,z2,z17,z4,z5,z7]),(0,[z1,z2,z3,z4,z1447,z5]),(0,[z1,z2,z3,z4,z5,z1448]),(0,[z1,z2,z3,z855,z4,z5]),(0,[z1,z3,z93,z82,z94,z5])],[(0,[z232,z23,z3,z4,z38,z7]),(0,[z1,z23,z50,z4,z5,z66]),(0,[z1,z138,z3,z4,z5,z572]),(0,[z14,z2,z3,z338,z4,z5]),(0,[z1,z146,z3,z4,z73,z7]),(0,[z14,z394,z3,z4,z5,z7]),(0,[z346,z3,z17,z4,z5,z7]),(0,[z1,z3,z1449,z4,z5,z7]),(0,[z2,z3,z1450,z4,z5,z7]),(0,[z1,z2,z4,z5,z7,z748]),(0,[z1,z303,z2,z4,z63,z48]),(0,[z1,z1451,z3,z4,z5,z7])],[(0,[z32,z3,z4,z5,z38,z7]),(0,[z1,z23,z3,z144,z4,z5]),(0,[z1,z2,z3,z1452,z4,z5]),(0,[z1,z3,z351,z28,z4,z5]),(0,[z2,z3,z1453,z4,z5,z7])],[(0,[z1,z23,z3,z323,z4,z5]),(0,[z3,z4,z171,z123,z5,z7]),(0,[z2,z3,z4,z1454,z5,z7]),(0,[z1,z1455,z3,z4,z5,z7]),(0,[z1,z1383,z3,z4,z5,z7])],[(0,[z1,z41,z3,z1321,z4,z5]),(0,[z1,z2,z252,z4,z5,z7]),(0,[z14,z2,z15,z105,z5,z7]),(0,[z1,z2,z3,z542,z187,z7]),(0,[z1,z2,z3,z4,z63,z702]),(0,[z1,z3,z28,z4,z5,z1248]),(0,[z1,z2,z3,z11,z315,z12])],[(0,[z1,z1289,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z1290,z7]),(0,[z1,z2,z3,z4,z183,z7]),(0,[z37,z87,z3,z4,z5,z135]),(0,[z1,z2,z1456,z4,z5,z7]),(0,[z1,z50,z28,z4,z5,z66]),(0,[z1,z62,z28,z4,z5,z7]),(0,[z1,z28,z4,z5,z181,z7])],[(0,[z2,z376,z17,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z1457]),(0,[z1,z2,z3,z22,z570,z7]),(0,[z161,z3,z4,z616,z5,z7])]],
   [[(0,[z14,z3,z28,z4,z5,z164]),(0,[z2,z3,z17,z4,z343,z5]),(0,[z277,z519,z3,z4,z5,z7]),(0,[z1,z103,z3,z4,z174,z7])],[(0,[z30,z2,z56,z4,z38,z7]),(0,[z2,z3,z4,z63,z38,z34]),(0,[z37,z1,z3,z421,z5,z7]),(0,[z1,z3,z4,z5,z1458,z7])],[(0,[z1,z2,z118,z5,z7,z124])],[(0,[z37,z1,z3,z4,z5,z572]),(0,[z1,z1299,z3,z4,z5,z7]),(0,[z0,z2,z3,z4,z5,z164]),(0,[z1,z62,z112,z4,z5,z7]),(0,[z1,z165,z2,z658,z4,z5])],[(0,[z1,z372,z23,z4,z5,z7]),(0,[z1,z3,z28,z4,z5,z158]),(0,[z14,z405,z3,z4,z5,z7]),(0,[z37,z332,z3,z4,z5,z7]),(0,[z469,z1433,z3,z4,z5,z7])],[(0,[z37,z1,z3,z4,z5,z7]),(0,[z1,z2,z1166,z4,z5,z7]),(0,[z14,z23,z3,z17,z5,z7]),(0,[z339,z23,z3,z4,z5,z7]),(0,[z155,z23,z3,z4,z5,z7]),(0,[z41,z3,z4,z123,z5,z7]),(0,[z14,z2,z741,z4,z5,z7]),(0,[z469,z2,z3,z4,z5,z164]),(0,[z1,z3,z338,z4,z171,z5]),(0,[z1,z165,z3,z4,z608,z5]),(0,[z1,z1459,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z1460]),(0,[z1,z2,z3,z4,z5,z1387]),(0,[z1461,z2,z3,z4,z5,z7]),(0,[z37,z314,z3,z4,z5,z7])],[(0,[z108,z731,z3,z4,z5,z7]),(0,[z1,z1462,z3,z4,z5,z7]),(0,[z14,z178,z3,z4,z5,z164]),(0,[z85,z2,z3,z4,z5,z164]),(0,[z1,z84,z28,z4,z5,z7]),(0,[z1,z3,z1463,z4,z5,z7]),(0,[z1,z80,z3,z4,z5,z942]),(0,[z1,z3,z4,z1464,z5,z7]),(0,[z1,z303,z2,z91,z4,z5])],[(0,[z1356,z23,z3,z4,z5,z7]),(0,[z310,z23,z3,z4,z5,z7]),(0,[z1,z2,z3,z1465,z4,z7]),(0,[z0,z2,z3,z4,z914,z7]),(0,[z2,z3,z4,z63,z566,z48])],[(0,[z1,z23,z3,z4,z343,z5]),(0,[z1,z2,z3,z4,z5,z1466]),(0,[z1,z41,z3,z126,z4,z5]),(0,[z1,z1313,z3,z4,z5,z7]),(0,[z1,z2,z128,z517,z4,z7]),(0,[z221,z27,z3,z17,z5,z7]),(0,[z143,z3,z17,z4,z5,z7]),(0,[z1,z104,z3,z4,z525,z7]),(0,[z51,z37,z3,z4,z5,z7]),(0,[z1,z3,z4,z1467,z5,z7]),(0,[z1,z2,z1468,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z1317]),(0,[z1469,z1,z3,z4,z5,z7]),(0,[z37,z1,z3,z4,z5,z480]),(0,[z30,z1,z92,z4,z31,z7])],[(0,[z332,z2,z3,z4,z283,z7]),(0,[z1,z3,z823,z4,z5,z7]),(0,[z2,z3,z4,z1470,z5,z7]),(0,[z3,z4,z566,z608,z5,z7])],[(0,[z221,z3,z17,z4,z5,z7]),(0,[z14,z37,z3,z4,z5,z164]),(0,[z2,z3,z93,z17,z82,z5]),(0,[z1,z3,z4,z5,z7,z1429]),(0,[z1,z3,z4,z5,z7,z1471]),(0,[z1,z46,z3,z4,z608,z5])],[(0,[z1,z104,z3,z4,z320,z7]),(0,[z1,z2,z56,z338,z4,z5]),(0,[z1,z3,z4,z1472,z5,z7]),(0,[z37,z1,z3,z490,z4,z7]),(1,[z1,z3,z4,z5,z942]),(0,[z1,z2,z3,z4,z63,z48])],[(0,[z1,z23,z3,z351,z4,z5]),(0,[z14,z3,z451,z4,z5,z7]),(0,[z1,z62,z2,z144,z4,z5]),(0,[z1,z4,z5,z7,z292,z415])],[(0,[z23,z3,z4,z123,z5,z7]),(0,[z32,z2,z3,z17,z5,z7]),(0,[z14,z762,z3,z4,z5,z7]),(0,[z2,z3,z17,z137,z5,z7]),(0,[z1,z3,z4,z1473,z5,z7]),(0,[z1,z372,z2,z4,z5,z7])]],
   [[(0,[z41,z3,z381,z17,z5,z7]),(0,[z14,z2,z3,z4,z5,z274]),(0,[z1,z3,z4,z1474,z5,z7]),(0,[z1,z217,z3,z368,z4,z7]),(0,[z1,z1475,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z1476]),(0,[z2,z3,z1477,z17,z4,z7]),(0,[z1,z1333,z2,z4,z5,z7]),(0,[z1478,z2,z3,z4,z5,z7]),(0,[z1,z361,z585,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z1479]),(0,[z2,z84,z15,z4,z5,z7]),(0,[z2,z71,z17,z4,z5,z7]),(0,[z37,z1,z3,z4,z5,z6]),(0,[z1,z2,z1480,z4,z5,z7]),(0,[z1,z640,z3,z4,z5,z20]),(0,[z75,z2,z3,z4,z5,z1185])],[(0,[z1,z1481,z3,z4,z5,z7]),(0,[z1,z41,z336,z4,z5,z7]),(0,[z1,z1482,z3,z4,z5,z7])],[(0,[z1,z1483,z3,z4,z5,z7]),(0,[z14,z2,z3,z79,z7,z150]),(0,[z1,z2,z376,z4,z88,z7]),(0,[z37,z1,z4,z5,z7,z415]),(0,[z1,z2,z1195,z4,z5,z7]),(0,[z1,z2,z21,z4,z44,z7]),(0,[z149,z1,z2,z79,z4,z7]),(0,[z1,z182,z3,z4,z315,z7])],[(0,[z327,z23,z3,z4,z5,z7]),(0,[z23,z3,z4,z5,z7,z598]),(0,[z32,z1,z3,z28,z5,z7]),(0,[z1,z2,z744,z4,z5,z7]),(0,[z2,z3,z56,z4,z283,z7]),(0,[z1,z2,z3,z1484,z4,z7]),(0,[z1,z3,z4,z1334,z5,z7]),(0,[z1,z2,z4,z5,z7,z1485])],[(0,[z1,z2,z3,z1486,z5,z7]),(0,[z14,z313,z3,z105,z5,z7]),(0,[z2,z3,z344,z4,z5,z515]),(0,[z1487,z1,z3,z4,z5,z7]),(0,[z2,z3,z1488,z4,z5,z7])],[(0,[z14,z2,z3,z4,z283,z7]),(0,[z0,z2,z252,z4,z5,z7]),(0,[z1,z372,z2,z490,z4,z7]),(0,[z3,z4,z616,z94,z5,z7]),(0,[z2,z3,z4,z1489,z5,z7])],[(0,[z32,z1,z3,z79,z5,z7]),(0,[z1,z3,z4,z1490,z5,z7]),(0,[z1,z2,z3,z4,z1491,z5])],[(0,[z1,z2,z3,z4,z5,z1344]),(0,[z14,z2,z3,z4,z780,z7]),(0,[z14,z491,z3,z4,z5,z7]),(0,[z0,z3,z28,z4,z97,z7]),(0,[z1,z3,z28,z4,z88,z7]),(0,[z1,z52,z3,z786,z5,z7]),(0,[z1,z1492,z3,z4,z5,z7]),(0,[z1,z165,z451,z4,z5,z7])],[(0,[z1,z41,z3,z4,z73,z7]),(0,[z1,z1493,z3,z4,z5,z7]),(0,[z1,z2,z3,z787,z5,z7]),(0,[z1,z3,z4,z1494,z5,z7])],[(0,[z221,z1,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z1347,z7]),(0,[z2,z3,z17,z4,z404,z7]),(0,[z30,z2,z17,z4,z31,z7]),(0,[z1,z80,z54,z4,z5,z7])],[(0,[z2,z3,z398,z17,z5,z7]),(0,[z1,z1495,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z216,z5]),(1,[z1,z2,z787,z5,z7])],[(0,[z1,z2,z3,z4,z5,z1201]),(0,[z1,z2,z1496,z4,z5,z7]),(0,[z14,z41,z3,z4,z5,z164]),(0,[z1,z2,z3,z1497,z5,z7]),(0,[z1,z2,z15,z4,z73,z7]),(0,[z1,z3,z4,z5,z7,z292])],[(0,[z14,z2,z84,z4,z5,z164]),(0,[z2,z3,z4,z1498,z5,z7]),(0,[z1,z43,z99,z4,z5,z7]),(0,[z1,z1499,z28,z4,z5,z7])],[(0,[z14,z2,z61,z118,z5,z7]),(0,[z75,z2,z84,z4,z5,z7]),(0,[z37,z1,z3,z4,z5,z521]),(0,[z1,z3,z1500,z4,z5,z7])]],
   [[(0,[z83,z41,z128,z4,z5,z7]),(0,[z1,z3,z381,z105,z5,z7]),(0,[z1,z2,z3,z4,z1501,z5]),(0,[z14,z70,z3,z4,z5,z7]),(0,[z14,z3,z28,z105,z5,z7]),(0,[z2,z3,z4,z1502,z5,z7]),(0,[z1503,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z91,z156,z4]),(0,[z1,z3,z4,z1504,z5,z7])],[(0,[z1,z2,z1505,z4,z5,z7]),(0,[z14,z23,z3,z4,z5,z7]),(0,[z30,z23,z3,z4,z38,z7]),(0,[z1,z41,z3,z4,z5,z158]),(0,[z348,z3,z4,z5,z38,z7]),(0,[z87,z2,z3,z4,z88,z135]),(0,[z1462,z3,z4,z284,z5,z7])],[(0,[z41,z23,z3,z4,z5,z7]),(0,[z1,z2,z445,z4,z44,z7]),(0,[z2,z3,z338,z4,z123,z5]),(0,[z1,z1506,z3,z4,z5,z7]),(0,[z1507,z2,z3,z4,z5,z7])],[(0,[z2,z3,z270,z4,z5,z7]),(0,[z14,z2,z3,z4,z5,z805]),(0,[z1,z146,z3,z4,z5,z164]),(0,[z1,z2,z3,z4,z63,z646]),(0,[z2,z3,z4,z315,z7,z258])],[(0,[z1,z3,z4,z5,z1508,z7]),(0,[z41,z3,z4,z566,z5,z7]),(0,[z1,z2,z3,z4,z110,z7]),(0,[z1,z166,z376,z4,z5,z7]),(0,[z1,z2,z4,z5,z66,z605])],[(1,[z32,z3,z17,z5,z7]),(0,[z1,z2,z3,z1509,z4,z5]),(0,[z638,z2,z3,z4,z283,z7]),(0,[z1,z2,z3,z1510,z4,z5]),(0,[z1,z307,z3,z4,z5,z7]),(0,[z1,z2,z3,z1511,z4,z5]),(0,[z1512,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z79,z4,z335])],[(0,[z149,z1,z347,z4,z5,z7]),(0,[z372,z2,z4,z5,z7,z258])],[(0,[z14,z178,z3,z105,z5,z7]),(0,[z1,z2,z3,z4,z63,z111]),(0,[z25,z2,z71,z4,z5,z7]),(0,[z1513,z2,z3,z4,z5,z7]),(0,[z1,z3,z243,z28,z5,z7])],[(0,[z277,z2,z3,z4,z5,z7]),(0,[z1,z3,z1514,z4,z5,z7]),(0,[z1338,z3,z17,z4,z5,z7]),(0,[z1,z3,z4,z5,z1515,z7]),(0,[z1,z3,z4,z5,z1516,z7]),(0,[z1,z3,z4,z5,z1517,z7]),(0,[z1,z3,z1518,z4,z5,z7])],[(0,[z2,z71,z56,z4,z5,z7]),(0,[z14,z2,z3,z11,z5,z12]),(0,[z2,z476,z330,z4,z5,z7]),(0,[z1,z3,z1519,z4,z5,z7]),(0,[z149,z1,z2,z4,z97,z7]),(0,[z2,z3,z4,z1520,z5,z7])],[(0,[z1,z405,z3,z4,z5,z7]),(0,[z14,z316,z3,z4,z5,z7]),(0,[z365,z218,z3,z4,z5,z7]),(0,[z1,z1003,z3,z4,z5,z7]),(0,[z155,z871,z3,z4,z5,z7])],[(0,[z23,z3,z630,z4,z5,z7]),(0,[z1,z303,z41,z4,z5,z7]),(0,[z1,z46,z3,z4,z5,z60]),(0,[z1,z3,z1521,z4,z5,z7]),(0,[z1,z1522,z3,z4,z5,z7]),(0,[z1523,z2,z3,z4,z5,z7]),(0,[z277,z3,z4,z5,z174,z7]),(0,[z1,z1524,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z315,z7]),(0,[z469,z372,z2,z4,z5,z7])],[(0,[z1,z2,z3,z4,z1525,z7]),(0,[z1,z2,z3,z4,z1526,z7]),(0,[z1,z2,z1377,z4,z5,z7]),(0,[z1,z2,z4,z5,z7,z1527]),(0,[z1,z2,z3,z1528,z4,z7]),(0,[z0,z2,z3,z4,z97,z6]),(0,[z37,z25,z3,z4,z5,z7]),(0,[z37,z1,z62,z4,z5,z7]),(0,[z1529,z2,z3,z4,z5,z7]),(0,[z1,z640,z3,z4,z63,z5]),(0,[z1,z2,z3,z861,z5,z7])],[(0,[z1,z23,z3,z338,z4,z5]),(0,[z1,z23,z3,z91,z156,z4]),(0,[z153,z41,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z1530]),(0,[z222,z2,z3,z4,z283,z7]),(0,[z14,z2,z3,z544,z5,z7]),(0,[z1,z2,z376,z4,z5,z135]),(0,[z1,z3,z28,z5,z7,z660]),(0,[z151,z1,z2,z126,z57,z5]),(0,[z1531,z1,z3,z4,z5,z7]),(0,[z1,z1532,z3,z4,z5,z7]),(0,[z1,z2,z1533,z4,z5,z7])],[(0,[z23,z3,z4,z566,z5,z7]),(0,[z1,z2,z3,z1534,z4,z5]),(0,[z1,z2,z50,z4,z5,z599]),(0,[z1,z1535,z3,z4,z5,z7]),(0,[z1,z2,z21,z4,z1227,z7])],[(0,[z1,z1536,z3,z4,z5,z7]),(0,[z1537,z1,z3,z4,z5,z7]),(0,[z64,z3,z4,z171,z5,z7]),(0,[z2,z3,z4,z1538,z5,z7])]],
   [[(0,[z232,z2,z3,z4,z38,z7]),(0,[z1,z1539,z3,z4,z5,z7]),(0,[z1,z3,z4,z5,z7,z1540]),(0,[z1,z2,z3,z4,z1541,z7]),(0,[z1,z161,z3,z93,z82,z5])],[],[(0,[z1,z23,z3,z1509,z4,z5]),(0,[z1,z500,z3,z4,z5,z130]),(0,[z1,z2,z3,z4,z5,z1542]),(0,[z14,z146,z3,z17,z5,z7]),(0,[z1,z2,z3,z1477,z4,z7]),(0,[z2,z3,z4,z5,z6,z34]),(0,[z37,z172,z3,z4,z5,z7]),(0,[z1,z2,z4,z5,z7,z1543])],[(0,[z37,z1,z3,z368,z4,z7]),(0,[z1,z1544,z3,z4,z5,z7]),(0,[z332,z729,z3,z4,z5,z7]),(0,[z371,z3,z4,z566,z5,z7])],[(0,[z14,z62,z2,z4,z5,z7]),(0,[z14,z2,z3,z261,z5,z7]),(0,[z1,z2,z1545,z4,z5,z7]),(0,[z3,z4,z566,z1021,z5,z7])],[(0,[z1,z1546,z3,z4,z5,z7]),(0,[z2,z21,z17,z4,z44,z7]),(0,[z1,z3,z368,z4,z171,z7])],[(0,[z23,z3,z381,z4,z5,z7]),(0,[z0,z41,z3,z4,z97,z7]),(0,[z1,z41,z3,z4,z88,z7]),(0,[z14,z2,z3,z4,z5,z841]),(0,[z1,z2,z376,z4,z183,z7]),(0,[z1,z80,z3,z4,z5,z20]),(0,[z1,z1547,z3,z4,z5,z7]),(0,[z1,z2,z4,z5,z7,z1548])],[(0,[z1,z165,z23,z4,z5,z198]),(0,[z695,z2,z3,z17,z5,z7]),(0,[z1,z1549,z3,z4,z5,z7]),(0,[z37,z1,z3,z4,z798,z7]),(0,[z151,z64,z2,z57,z5,z7]),(0,[z1,z2,z338,z118,z4,z5]),(0,[z1,z3,z4,z5,z7,z1550])],[(0,[z1,z2,z3,z4,z1551,z7]),(0,[z14,z2,z3,z4,z846,z7]),(0,[z1,z405,z462,z4,z5,z7]),(0,[z37,z1,z3,z477,z5,z7])],[(0,[z1,z3,z4,z5,z7,z1552]),(0,[z1,z372,z2,z4,z5,z34]),(0,[z37,z1,z3,z4,z5,z984]),(0,[z1,z2,z1499,z4,z5,z7]),(0,[z1,z3,z4,z162,z7,z503]),(0,[z1,z2,z3,z4,z1553,z5])],[(0,[z14,z2,z3,z269,z5,z7]),(0,[z2,z3,z17,z4,z5,z274]),(0,[z14,z850,z3,z4,z5,z7]),(0,[z2,z3,z4,z88,z38,z7]),(0,[z1,z2,z3,z4,z97,z335]),(0,[z1,z104,z3,z4,z5,z90])],[(0,[z14,z2,z3,z17,z5,z7]),(0,[z339,z2,z3,z4,z5,z7]),(0,[z2,z3,z4,z229,z5,z34]),(0,[z155,z2,z3,z4,z5,z7]),(0,[z1,z1554,z3,z4,z5,z7]),(0,[z1,z3,z28,z4,z183,z7]),(0,[z1555,z2,z3,z4,z5,z7]),(0,[z1,z2,z4,z1255,z5,z7]),(0,[z1,z3,z4,z1556,z5,z7])],[(0,[z1,z3,z4,z738,z5,z7]),(0,[z1557,z2,z3,z4,z5,z7]),(0,[z1,z1558,z3,z4,z5,z7]),(0,[z149,z2,z17,z4,z5,z7]),(0,[z1,z62,z2,z4,z216,z5]),(0,[z1,z2,z3,z4,z7,z803])],[(0,[z190,z23,z3,z4,z5,z7]),(0,[z40,z731,z3,z4,z5,z7]),(0,[z14,z41,z3,z105,z5,z7]),(0,[z37,z1,z376,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z1559]),(0,[z1560,z2,z3,z4,z5,z7]),(0,[z1,z1561,z3,z4,z5,z7])],[(0,[z0,z2,z3,z4,z110,z7]),(0,[z14,z2,z84,z105,z5,z7]),(0,[z1,z2,z1562,z4,z5,z7]),(0,[z1,z2,z3,z4,z928,z7]),(0,[z1,z1563,z3,z4,z5,z7])],[(0,[z2,z3,z1106,z105,z5,z7]),(0,[z2,z3,z4,z5,z7,z1564]),(0,[z1,z2,z3,z1565,z4,z5]),(0,[z37,z1,z3,z4,z5,z90]),(0,[z1,z2,z3,z4,z343,z5])]],
   [[(0,[z14,z182,z3,z4,z5,z7]),(0,[z1,z3,z28,z4,z73,z7]),(0,[z2,z3,z79,z17,z7,z150]),(0,[z1,z3,z4,z5,z7,z1566]),(0,[z1,z19,z3,z4,z5,z90]),(0,[z51,z3,z28,z4,z5,z7]),(0,[z2,z3,z351,z4,z5,z224])],[(0,[z1,z23,z3,z758,z5,z7]),(0,[z1,z2,z831,z4,z5,z7]),(0,[z2,z3,z17,z4,z283,z7]),(0,[z1,z2,z3,z1567,z5,z7]),(0,[z1,z3,z999,z28,z4,z5]),(0,[z1,z2,z3,z156,z4,z496]),(0,[z1,z1568,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z1569]),(0,[z64,z2,z3,z126,z4,z5]),(0,[z1,z2,z3,z1570,z4,z5]),(0,[z1,z165,z2,z4,z5,z198])],[(0,[z1,z23,z3,z4,z5,z274]),(0,[z1,z3,z4,z1571,z5,z7]),(0,[z1,z1572,z3,z4,z5,z7]),(0,[z1,z2,z61,z247,z5,z7]),(0,[z14,z2,z3,z4,z5,z864]),(0,[z146,z3,z4,z5,z38,z7]),(0,[z1573,z2,z3,z4,z5,z7]),(0,[z1,z2,z61,z787,z5,z7]),(0,[z1,z3,z4,z1574,z5,z7])],[(0,[z1575,z1,z3,z4,z5,z7]),(0,[z37,z114,z56,z4,z5,z7]),(0,[z14,z303,z2,z4,z5,z7]),(0,[z151,z37,z1,z57,z5,z7]),(0,[z1,z2,z3,z351,z4,z5]),(0,[z2,z3,z93,z82,z616,z5])],[(0,[z1576,z1,z3,z4,z5,z7]),(0,[z1577,z2,z3,z4,z5,z7])],[(0,[z1,z499,z3,z4,z162,z7]),(0,[z1,z41,z3,z4,z5,z1329]),(0,[z114,z2,z1083,z4,z5,z7]),(0,[z1,z2,z15,z4,z5,z164]),(0,[z70,z3,z17,z4,z5,z7]),(0,[z37,z1,z1012,z4,z5,z7]),(0,[z151,z1,z28,z57,z5,z7]),(0,[z1,z70,z3,z4,z5,z7]),(0,[z1,z1578,z3,z4,z5,z7]),(0,[z2,z4,z5,z7,z400,z258])],[(0,[z1,z1579,z3,z4,z5,z7]),(0,[z1580,z1,z3,z4,z5,z7]),(0,[z51,z178,z3,z4,z5,z7]),(0,[z1,z178,z3,z4,z73,z7]),(0,[z2,z3,z1510,z17,z4,z5]),(0,[z37,z1,z1017,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z1062]),(0,[z469,z2,z3,z4,z315,z7])],[(0,[z2,z3,z366,z17,z5,z7]),(0,[z14,z874,z3,z4,z5,z7]),(0,[z1,z2,z1420,z4,z5,z7]),(0,[z1,z2,z1581,z4,z5,z7]),(0,[z155,z2,z3,z4,z5,z6]),(0,[z1582,z2,z3,z4,z5,z7])],[(0,[z1,z1583,z3,z4,z5,z7]),(0,[z1584,z2,z3,z4,z5,z7]),(0,[z1,z1585,z3,z4,z5,z7]),(0,[z1,z1586,z3,z4,z5,z7]),(0,[z1,z1587,z3,z4,z5,z7])],[(0,[z1,z23,z3,z4,z283,z7]),(0,[z32,z1,z3,z290,z5,z7]),(0,[z1,z2,z3,z1588,z5,z7]),(0,[z1,z2,z3,z4,z5,z1425]),(0,[z14,z146,z3,z4,z5,z274]),(0,[z1,z3,z4,z5,z223,z942]),(0,[z155,z2,z936,z4,z5,z7])],[(0,[z327,z2,z3,z4,z5,z7]),(0,[z332,z2,z3,z4,z5,z7]),(0,[z3,z17,z4,z160,z5,z7]),(0,[z1,z2,z1282,z4,z5,z7]),(0,[z1,z1589,z3,z4,z5,z7]),(0,[z1,z307,z4,z44,z5,z7]),(0,[z1,z50,z3,z4,z5,z260]),(0,[z332,z2,z3,z79,z7,z150]),(0,[z113,z1,z2,z3,z4,z63]),(0,[z36,z3,z4,z284,z5,z7]),(0,[z1,z1590,z3,z4,z5,z7])],[(0,[z14,z3,z4,z160,z5,z7]),(0,[z27,z2,z3,z1106,z5,z7]),(0,[z1,z2,z3,z11,z861,z5])],[(0,[z1,z2,z1591,z4,z5,z7]),(0,[z14,z3,z28,z4,z5,z274]),(0,[z1592,z2,z3,z4,z5,z7]),(0,[z1593,z2,z3,z4,z5,z7])],[(0,[z1,z139,z3,z4,z5,z7]),(0,[z1,z3,z1594,z4,z5,z7]),(0,[z1,z2,z1595,z4,z5,z7]),(0,[z1483,z3,z4,z5,z7,z258])],[(0,[z41,z146,z3,z4,z5,z7]),(0,[z1,z41,z4,z5,z181,z7]),(0,[z1,z2,z3,z4,z5,z1430]),(0,[z1596,z2,z3,z4,z5,z7]),(0,[z1597,z2,z3,z4,z5,z7]),(0,[z1,z1598,z3,z4,z5,z7])]],
   [[(0,[z1,z444,z3,z4,z5,z7]),(0,[z14,z3,z189,z17,z5,z7]),(0,[z2,z3,z4,z1599,z5,z7]),(0,[z37,z1,z3,z481,z5,z7]),(0,[z2,z3,z4,z1600,z5,z7]),(0,[z1,z3,z4,z5,z7,z1601]),(0,[z1,z1206,z3,z4,z5,z7]),(0,[z1,z3,z351,z4,z5,z292]),(0,[z1602,z2,z3,z4,z5,z7])],[(0,[z14,z146,z3,z4,z283,z7]),(0,[z14,z893,z3,z4,z5,z7]),(0,[z14,z37,z3,z187,z5,z7]),(0,[z2,z3,z4,z5,z7,z1603]),(0,[z1,z3,z548,z4,z5,z223]),(0,[z1,z3,z4,z1604,z5,z7])],[(0,[z1,z23,z61,z118,z5,z7]),(0,[z1,z1605,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z1292]),(0,[z2,z3,z368,z4,z123,z7]),(0,[z1,z1606,z3,z4,z5,z7]),(0,[z1,z4,z5,z7,z152,z400])],[(0,[z287,z23,z3,z4,z5,z7]),(0,[z2,z3,z4,z5,z773,z7]),(0,[z151,z1,z2,z655,z5,z7]),(0,[z1,z3,z4,z5,z7,z1607])],[(0,[z14,z3,z28,z4,z283,z7]),(0,[z2,z3,z4,z283,z7,z34]),(0,[z1,z2,z1608,z4,z5,z7]),(0,[z1609,z2,z3,z4,z5,z7]),(0,[z1,z3,z4,z5,z223,z228]),(0,[z1,z3,z4,z5,z7,z1610]),(0,[z1,z1399,z3,z4,z5,z7])],[(0,[z1,z1611,z3,z4,z5,z7]),(0,[z14,z2,z15,z17,z5,z7]),(0,[z2,z17,z4,z5,z7,z415]),(0,[z1,z1612,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z315,z34]),(0,[z1613,z2,z3,z4,z5,z7])],[(0,[z3,z381,z17,z4,z5,z7]),(0,[z1614,z1,z3,z4,z5,z7]),(0,[z1,z3,z4,z162,z465,z7]),(0,[z37,z1348,z1,z4,z5,z7]),(0,[z1,z3,z28,z4,z5,z1344])],[(0,[z14,z2,z3,z4,z5,z7]),(0,[z23,z3,z4,z160,z5,z7]),(0,[z1,z23,z3,z1588,z5,z7]),(0,[z1,z41,z252,z4,z5,z7]),(0,[z1,z3,z4,z1615,z5,z7]),(0,[z143,z3,z4,z5,z38,z7]),(0,[z1616,z2,z3,z4,z5,z7]),(0,[z1,z1617,z3,z4,z5,z7]),(0,[z2,z3,z4,z5,z335,z224]),(0,[z1,z3,z4,z5,z7,z1618]),(0,[z155,z3,z4,z608,z5,z7])],[(0,[z23,z3,z4,z5,z420,z7]),(0,[z458,z23,z3,z17,z5,z7]),(0,[z332,z23,z3,z4,z5,z7]),(0,[z1,z41,z3,z4,z183,z7]),(0,[z1,z2,z71,z4,z97,z7]),(0,[z1,z3,z4,z1619,z5,z7]),(0,[z2,z3,z4,z991,z5,z7]),(0,[z75,z1293,z3,z4,z5,z7]),(0,[z1,z3,z1620,z4,z5,z7])],[(0,[z1,z165,z2,z4,z5,z249]),(0,[z14,z37,z3,z4,z5,z274]),(0,[z1,z3,z4,z1436,z5,z7]),(0,[z1621,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z717,z7])],[(0,[z1,z23,z1591,z4,z5,z7]),(0,[z1,z2,z3,z4,z404,z7]),(0,[z1,z2,z3,z4,z5,z1438]),(0,[z30,z365,z2,z4,z31,z7])],[(0,[z1,z3,z4,z1622,z5,z7]),(0,[z1,z3,z28,z4,z5,z1410]),(0,[z1,z3,z4,z5,z7,z1623]),(0,[z1624,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z544,z4,z63])],[(0,[z1,z23,z3,z11,z5,z12]),(0,[z1,z2,z3,z4,z957,z7]),(0,[z14,z2,z3,z4,z5,z480]),(0,[z68,z2,z3,z4,z283,z7]),(0,[z1,z2,z3,z79,z351,z150]),(0,[z2,z4,z5,z7,z224,z415]),(0,[z339,z2,z3,z4,z840,z7])],[(0,[z1,z620,z3,z4,z5,z20]),(0,[z40,z178,z3,z4,z5,z7]),(0,[z51,z41,z3,z4,z5,z7]),(0,[z103,z3,z17,z4,z174,z7]),(0,[z1,z2,z3,z4,z63,z209]),(0,[z2,z3,z490,z4,z7,z258])],[(0,[z1,z3,z1625,z4,z5,z7]),(0,[z1,z62,z41,z4,z5,z7]),(0,[z1,z2,z84,z4,z73,z7]),(0,[z2,z3,z4,z97,z7,z598]),(0,[z1,z2,z4,z5,z7,z1318])],[(0,[z14,z2,z3,z490,z4,z7]),(0,[z1,z3,z144,z28,z4,z5])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 466) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 466).take 474) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 940).take 467) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1407).take 269) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1676)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [466, 474, 467, 269] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_nil pbend))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 93).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 93).take 100).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 193).take 95).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 288).take 88).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 376).take 90).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc5 : chunkOK 5 ((bkB.flatten.drop 466).take 46).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [93, 100, 95, 88, 90, 46] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_cons pc5 (windowsF_nil pcend))))))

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

end PEqualNP.Outside.L_meta_83513

theorem PEqualNP.Outside.L_meta_83513 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3937069192 * 2 ^ 32 + 3937060992) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3937069192 * 2 ^ 32 + 3937060992) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_83513.solve