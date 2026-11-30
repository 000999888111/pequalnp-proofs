import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83519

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
  Nat.testBit (3937069224 * 2 ^ 32 + 3934824584) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x400024c14d04d4d5#64 ++ 0xffb1ffc3ff0fffff#64 : BitVec 128),
   (0x8006921ca2722a2a#64 ++ 0xdbfe923ce3f23e3f#64 : BitVec 128),
   (0x107b1c2e34bc334c#64 ++ 0x0dff1c3f3cfc33cc#64 : BitVec 128),
   (0x099de037c0db43b0#64 ++ 0x2effe03fc0ffc3f0#64 : BitVec 128),
   (0x04cfdf4000efbc00#64 ++ 0x30dfffc000fffc00#64 : BitVec 128),
   (0x032ffbbbfb000000#64 ++ 0x00efffffff000000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [12, 14]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x00021b0000000000 0x00001fc000000000

def z1 : W := mkw 0x032ffbbbfb000000 0x00efffffff000000

def z2 : W := mkw 0x04cfdf4000efbc00 0x30dfffc000fffc00

def z3 : W := mkw 0x099de037c0db43b0 0x2effe03fc0ffc3f0

def z4 : W := mkw 0x107b1c2e34bc334c 0x0dff1c3f3cfc33cc

def z5 : W := mkw 0x400024c14d04d4d5 0xffb1ffc3ff0fffff

def z6 : W := mkw 0x8006921ca2722a2a 0xdbfe923ce3f23e3f

def z7 : W := mkw 0x032020bbfb000000 0x00a1ffffff000000

def z8 : W := mkw 0x004b1c4000acb400 0x30dfffc000fffc00

def z9 : W := mkw 0x10790c22148c1144 0x04010c031c0c01c0

def z10 : W := mkw 0x8004821082420822 0xd2008200c3020c33

def z11 : W := mkw 0x0000208149000000 0x00a1ffc3ff000000

def z12 : W := mkw 0x099de0b7c9db43b0 0x2effffffffffc3f0

def z13 : W := mkw 0x0484c34000438c00 0x3000e3c00003cc00

def z14 : W := mkw 0x8000001ca210022a 0xcb20003ce300023f

def z15 : W := mkw 0x0019002600980300 0x0cff003f00fc03c0

def z16 : W := mkw 0x19fffc3ff4ff73fc 0x2ffffc3ffcfff3fc

def z17 : W := mkw 0x400020c14900c491 0xfeb1e3c3c30fcff3

def z18 : W := mkw 0x0999602340894190 0x24016003000dc1c0

def z19 : W := mkw 0x800212082220280a 0xd100120023003c0f

def z20 : W := mkw 0x44c024c14deffcd5 0xffb1ffc3ffffffff

def z21 : W := mkw 0x02221b883b000000 0x00001fc03f000000

def z22 : W := mkw 0x432ffffbff04d4d5 0xffffffffff0fffff

def z23 : W := mkw 0xc00024c54d76feff 0xffb1ffc3ffffffff

def z24 : W := mkw 0x84cfdf5ca2ffbe2a 0xfbfffffce3fffe3f

def z25 : W := mkw 0x032ffba359000000 0x00cfffc31c000000

def z26 : W := mkw 0x907f9a3eb2fa2b2a 0xdbfe923ce3f23e3f

def z27 : W := mkw 0x907f9e3eb6fe3b6e 0xdfff9e3ffffe3fff

def z28 : W := mkw 0x000fdb0000000000 0x00cfffc000000000

def z29 : W := mkw 0x1050040404bc334c 0x0d10000000fc33cc

def z30 : W := mkw 0x400024c14d04d4d5 0xff10e3c0c30fffff

def z31 : W := mkw 0x19dde437c4ff73fc 0x2fffe03fc0fff3fc

def z32 : W := mkw 0x008dc00000cb0000 0x20dfe00000ffc000

def z33 : W := mkw 0x000fdb18a2000000 0x00effffce3000000

def z34 : W := mkw 0x8006b21de2726aba 0xfffff23fe3ffffff

def z35 : W := mkw 0x0000040004041044 0x0db11c033c0c33cc

def z36 : W := mkw 0x507b3cef7dbcf7dd 0xffffffffffffffff

def z37 : W := mkw 0x899de237c2db4bb2 0xfeffe23fc3ffcff3

def z38 : W := mkw 0x800000000020280a 0xd100000000003c0f

def z39 : W := mkw 0x0000000000004090 0x2e100000000fc3f0

def z40 : W := mkw 0x00069218a2000000 0x00ee923ce3000000

def z41 : W := mkw 0x832ffbbffb722a2a 0xdbfffffffff23e3f

def z42 : W := mkw 0x04cfdf4004efbc44 0x3dffffc33cffffcc

def z43 : W := mkw 0x0000044000049400 0x3091ffc0000ffc00

def z44 : W := mkw 0x07effffbfbefbc00 0x30fffffffffffc00

def z45 : W := mkw 0x032fdb3ab2000000 0x004e003c00000000

def z46 : W := mkw 0x8000000400722a2a 0xdb10000000f23e3f

def z47 : W := mkw 0x00cfdc0000ef3000 0x20dffc0000fff000

def z48 : W := mkw 0x400020c14900c491 0xf200e3c0c303cc33

def z49 : W := mkw 0x04cfdf0000ef3800 0x00df1c0000fc3000

def z50 : W := mkw 0x8006921ca2722a2a 0x004e003c00f00000

def z51 : W := mkw 0xc006b6ddef76feff 0xffffffffffffffff

def z52 : W := mkw 0x400024414404d4d5 0xffb1e003c00fffff

def z53 : W := mkw 0x0002120000202800 0x1000120000003c00

def z54 : W := mkw 0x04cfdb4000ebac00 0x304ee3c000f3cc00

def z55 : W := mkw 0x0784e3d1cb438c00 0x3000e3c0c303cc00

def z56 : W := mkw 0x022000883b000000 0x000000003f000000

def z57 : W := mkw 0x4006b6d9ef04d4d5 0xffffffffff0fffff

def z58 : W := mkw 0x0006920000622800 0x10de920000f23c00

def z59 : W := mkw 0x032969bbfb000000 0x00216dffff000000

def z60 : W := mkw 0x030de3b3cb000000 0x00efe3ffc3000000

def z61 : W := mkw 0x0bbffbbffbdb43b0 0x2effffffffffc3f0

def z62 : W := mkw 0x0002100820000000 0x00ee103c20000000

def z63 : W := mkw 0x09102037c01043b0 0x0e20003fc00003f0

def z64 : W := mkw 0x400020814d0040d5 0xcf200003ff0003ff

def z65 : W := mkw 0x002b182a30000000 0x00ef1c3f3c000000

def z66 : W := mkw 0x410de4f3cd04d4d5 0xffffffffff0fffff

def z67 : W := mkw 0x137fdf3eb6bc334c 0x0dff1c3f3cfc33cc

def z68 : W := mkw 0x03affbbbfbcb0000 0x20ffffffffffc000

def z69 : W := mkw 0x0002100c20302208 0xdbfe923ce3f23e3f

def z70 : W := mkw 0x0002100c20302208 0x004e003c00f00000

def z71 : W := mkw 0x03223bbbfb000000 0x00201fffff000000

def z72 : W := mkw 0x0000001480100220 0x0a20003cc0000230

def z73 : W := mkw 0x8486d35ca273ae2a 0xfbfef3fce3f3fe3f

def z74 : W := mkw 0x04c94d40008d9400 0x20016dc0000dc000

def z75 : W := mkw 0x1030002e3410034c 0x0d20003f3c0003cc

def z76 : W := mkw 0x400004c00d049445 0xd1001fc03f003c0f

def z77 : W := mkw 0x04cfdf5480ffbe20 0x3afffffcc0fffe30

def z78 : W := mkw 0x0002100000202000 0x00de100000f03000

def z79 : W := mkw 0x99fffe3ff6ff7bfe 0xfffffe3fffffffff

def z80 : W := mkw 0x103b182e3410034c 0x0def1c3f3c0003cc

def z81 : W := mkw 0x04c0044000efbc00 0x3010000000fffc00

def z82 : W := mkw 0x14ffdf6e34ffbf4c 0x3dffffff3cffffcc

def z83 : W := mkw 0x07efdf7ab2efbc00 0x30dffffc00fffc00

def z84 : W := mkw 0x44cfffc14deffcd5 0xffffffc3ffffffff

def z85 : W := mkw 0x048dc34000cb8c00 0x30dfe3c000ffcc00

def z86 : W := mkw 0x0999602740994390 0x2cff603f00fdc3c0

def z87 : W := mkw 0x009dc02600db0300 0x2cffe03f00ffc3c0

def z88 : W := mkw 0x84cfdf5082efbc22 0xf2dfffc0c3fffc33

def z89 : W := mkw 0x003b182e30980300 0x0cff1c3f3cfc03c0

def z90 : W := mkw 0x022fdb883b000000 0x00cfffc03f000000

def z91 : W := mkw 0x0984e011c04340b0 0x2200e000c003c030

def z92 : W := mkw 0x8000001082000022 0xc2000000c3000033

def z93 : W := mkw 0x8004821482520a22 0xdafe823cc3f20e33

def z94 : W := mkw 0x84cfdf4822efbc0a 0xf1dfffc023fffc0f

def z95 : W := mkw 0x0002100c20302208 0x09fe103c20f0320c

def z96 : W := mkw 0x0bbffbbffbdb0320 0x00effffffff00000

def z97 : W := mkw 0x099de437c4df53f4 0x2ffffc3ffcfff3fc

def z98 : W := mkw 0x8006920400722a2a 0xdbde920000f23e3f

def z99 : W := mkw 0x091de037c01043b0 0x0eefe03fc00003f0

def z100 : W := mkw 0x4484e7c14d47dcd5 0xffb1ffc3ff0fffff

def z101 : W := mkw 0x044b1f4000acbc00 0x10df1fc000fc3c00

def z102 : W := mkw 0x0000200140004090 0x2eb1e003c00fc3f0

def z103 : W := mkw 0x099dc03680db0320 0x004e003c00f00000

def z104 : W := mkw 0x0000200140004090 0x24016003000dc1c0

def z105 : W := mkw 0x0000200140004090 0xffb1f203e30fffff

def z106 : W := mkw 0x04cfdf4c20ffbe08 0x39fffffc20fffe0c

def z107 : W := mkw 0x020003800b000000 0x000003c003000000

def z108 : W := mkw 0x10621c083424304c 0x01001c003c00300c

def z109 : W := mkw 0x8000001ca2722a2a 0xdb30003ce3f23e3f

def z110 : W := mkw 0x011de037c0980300 0x0cffe03fc0fc03c0

def z111 : W := mkw 0x14dfdf4404ffbf4c 0x3ddfffc000ffffcc

def z112 : W := mkw 0x0000000000000000 0x0ab08000c0020230

def z113 : W := mkw 0x044004400024bc00 0x1000000000003c00

def z114 : W := mkw 0x06efdfc83befbc00 0x30dfffc03ffffc00

def z115 : W := mkw 0x099dc03680db43b0 0x2e5e003c00ffc3f0

def z116 : W := mkw 0x099de037c0db43b0 0x0e6e003fc0f003f0

def z117 : W := mkw 0x4484e3c14943cc91 0xf200e3c0c303cc33

def z118 : W := mkw 0x0baffbbbfb4340b0 0x22efffffff03c030

def z119 : W := mkw 0x503020af7d1043dd 0xcf20003fff0003ff

def z120 : W := mkw 0x032020bbfb000000 0x0020003fff000000

def z121 : W := mkw 0x010de033c0000000 0x00efe03fc0000000

def z122 : W := mkw 0x13796da35d8c1144 0x04016dc31c0c01c0

def z123 : W := mkw 0x032ffb3bf2000000 0x00efe03fc0000000

def z124 : W := mkw 0x127b1fae3fbc334c 0x0dff1fff3ffc33cc

def z125 : W := mkw 0x04cfdf58a2efbc00 0x30fffffce3fffc00

def z126 : W := mkw 0x09dffc37c0ff73b0 0x2efffc3fc0fff3f0

def z127 : W := mkw 0x04cfdb0000eb2800 0x004e000000f00000

def z128 : W := mkw 0x0999402200890100 0x0000000000000000

def z129 : W := mkw 0x106b1c2a3424304c 0x01ef1c3f3c00300c

def z130 : W := mkw 0x0000000000000000 0xd100120023003c0f

def z131 : W := mkw 0x8004801480722a2a 0xdbfe803cc0f23e3f

def z132 : W := mkw 0x80069218a2420822 0xd2ee923ce3020c33

def z133 : W := mkw 0x032de9b3d9000000 0x00efedffdc000000

def z134 : W := mkw 0xc000209def1042ff 0xcf20003fff0003ff

def z135 : W := mkw 0x0002140c2434324c 0x0dff1c3f3cfc33cc

def z136 : W := mkw 0x137b7daf7dbc334c 0x0dff7dff3cfc33cc

def z137 : W := mkw 0x04421f400024bc00 0x10001fc000003c00

def z138 : W := mkw 0x147b1f6e34bcbf4c 0x1dff1fff3cfc3fcc

def z139 : W := mkw 0x14ffdf6214efbd44 0x34dfffc31cfffdc0

def z140 : W := mkw 0x0004801480520220 0x0afe803cc0f20230

def z141 : W := mkw 0x432024fbff04d4d5 0xffb1ffffff0fffff

def z142 : W := mkw 0x84c6965ca2ffbe2a 0xfbfe923ce3fffe3f

def z143 : W := mkw 0x400004400404d4d5 0xff100000000fffff

def z144 : W := mkw 0x0000000000000000 0xdbb09200e3023e3f

def z145 : W := mkw 0x1050000400b82308 0x0000000000f00000

def z146 : W := mkw 0x000ffb8149000000 0x00efffc3ff000000

def z147 : W := mkw 0x80069218a220280a 0xd1ee923ce3003c0f

def z148 : W := mkw 0x0010000400980300 0x0c10000000fc03c0

def z149 : W := mkw 0x04cfdf4000efbc00 0x204f6dc000fdc000

def z150 : W := mkw 0x40000000040040d5 0xcf000000000003ff

def z151 : W := mkw 0x0b3020bffb1043b0 0x0e20003fff0003f0

def z152 : W := mkw 0x499de4f7cddfd7f5 0xffffffffffffffff

def z153 : W := mkw 0x04cfdf40008d9400 0x20cfffc0000dc000

def z154 : W := mkw 0x032b7bab7b000000 0x00017fc33f000000

def z155 : W := mkw 0x02221b0832000000 0x0000000000000000

def z156 : W := mkw 0x107b182e34b8234c 0x0d6e003f3cf003cc

def z157 : W := mkw 0x022b1baa3b000000 0x00ef1fff3f000000

def z158 : W := mkw 0x099dc03680db0320 0x0afe803cc0f20230

def z159 : W := mkw 0x0ddde477c0ffffb0 0x3effe03fc0fffff0

def z160 : W := mkw 0x008fdb0000cb0000 0x20dfffc000ffc000

def z161 : W := mkw 0x002b182e30302208 0x09ff1c3f3cf0320c

def z162 : W := mkw 0x44c96dc14d8dd4d5 0x24016dc31c0dc1c0

def z163 : W := mkw 0x04cdcf4000cf9c00 0x3001efc0000fcc00

def z164 : W := mkw 0x44cfdf4004effcd5 0xffdfffc000ffffff

def z165 : W := mkw 0x0984c01080430020 0x0000000000000000

def z166 : W := mkw 0x002b38ab79000000 0x00efffffff000000

def z167 : W := mkw 0x0220098019000000 0x00000dc01c000000

def z168 : W := mkw 0x0019002200880100 0x04010003000c01c0

def z169 : W := mkw 0x099de037c0db43b0 0xfffff23fe3ffffff

def z170 : W := mkw 0x107b1c2e34bc334c 0x044f0c3f1cfc01c0

def z171 : W := mkw 0x048fdb4000438c00 0x30cfffc00003cc00

def z172 : W := mkw 0x8006921ca2722a2a 0xdb5e003c00f23e3f

def z173 : W := mkw 0x000024414004d490 0x3eb1ffc3c00ffff0

def z174 : W := mkw 0x197b3c3ff4bc73fc 0x0fff1c3ffcfc33fc

def z175 : W := mkw 0x0304e391cb000000 0x0000e3c0c3000000

def z176 : W := mkw 0x107b1c2e34bc334c 0xdfff9e3ffffe3fff

def z177 : W := mkw 0x137fdb3eb2b82308 0x004e003c00f00000

def z178 : W := mkw 0x400024c14d04d4d5 0x24016dc31c0dc1c0

def z179 : W := mkw 0x0009490000000000 0x00016dc000000000

def z180 : W := mkw 0x0010002600100300 0x0c20003f000003c0

def z181 : W := mkw 0x0000000000000000 0x0cb10003000c03c0

def z182 : W := mkw 0x10621c083424304c 0x0db11c033c0c33cc

def z183 : W := mkw 0x032b79ab79000000 0x00ef7dff3c000000

def z184 : W := mkw 0x400024c14d049445 0xd1a1ffc3ff003c0f

def z185 : W := mkw 0x44423fc14d24fcd5 0xffb1ffc3ff0fffff

def z186 : W := mkw 0x032ffbbbfb000000 0xdbffffffff023e3f

def z187 : W := mkw 0x0006b299eb000000 0x00efffffff000000

def z188 : W := mkw 0x04cfdf4000efbc00 0x305e000000fffc00

def z189 : W := mkw 0x0484c30000430800 0x0000000000000000

def z190 : W := mkw 0x01002033c0000000 0x0020003fc0000000

def z191 : W := mkw 0x0ddfff77c0ffffb0 0x3effffffc0fffff0

def z192 : W := mkw 0x107b182e30b82308 0x09fe103c20f0320c

def z193 : W := mkw 0x84cfdf5ca2ffbe2a 0x30dffffc00fffc00

def z194 : W := mkw 0x0000000000000000 0x1090920000023c00

def z195 : W := mkw 0x899ff23fe2fb6bba 0xfffff23fe3ffffff

def z196 : W := mkw 0x04cfffc149efbc00 0x30ffffc3fffffc00

def z197 : W := mkw 0x0890000400db43b0 0x2e10000000ffc3f0

def z198 : W := mkw 0x0000000400302208 0x0910000000f0320c

def z199 : W := mkw 0x1930203ff41043fc 0x0f20003ffc0003fc

def z200 : W := mkw 0x400024c14d04d4d5 0xf601efc3df0fcdf3

def z201 : W := mkw 0x09102037c01043b0 0x2eb1e03fc00fc3f0

def z202 : W := mkw 0x106b1c0834ac304c 0x01df1c003cfc300c

def z203 : W := mkw 0x04cb1c4000efbc00 0x30df1c0000fffc00

def z204 : W := mkw 0x0899002600db43b0 0x2eff003f00ffc3f0

def z205 : W := mkw 0x036fffbbfbac3000 0x00fffffffffc3000

def z206 : W := mkw 0x09902037c0db43b0 0x2e30003fc0ffc3f0

def z207 : W := mkw 0x004b1c0000ac3000 0x00df1c0000fc3000

def z208 : W := mkw 0xc006b29def726aff 0xdffe923ffff23fff

def z209 : W := mkw 0x8004821082420822 0x0000000000000000

def z210 : W := mkw 0x0022180830000000 0x00001c003c000000

def z211 : W := mkw 0x107b3caf7dbc334c 0x0dfffffffffc33cc

def z212 : W := mkw 0x008dc00000cb0000 0x004e000000f00000

def z213 : W := mkw 0x07effffbfb8d9400 0x20efffffff0dc000

def z214 : W := mkw 0x84cfdf4400ffbe2a 0xfbdfffc000fffe3f

def z215 : W := mkw 0x0084c00000430000 0x2000e0000003c000

def z216 : W := mkw 0x804f9e1ca2fe3a2a 0xdbff9e3ce3fe3e3f

def z217 : W := mkw 0x107b1c2a34ac314c 0x05011c033c0c31cc

def z218 : W := mkw 0x0400034000008c00 0x100003c000000c00

def z219 : W := mkw 0x801f923ea2fa2b2a 0xdfff923fe3fe3fff

def z220 : W := mkw 0x400004c00d04d4d5 0xff101fc03f0fffff

def z221 : W := mkw 0x002b1c2a34041044 0x0dff1c3f3c0c33cc

def z222 : W := mkw 0x099ff237c0fb6bb0 0x3efff23fc0fffff0

def z223 : W := mkw 0x4006b6c14d66fcd5 0xffffffc3ffffffff

def z224 : W := mkw 0x000696400066bc00 0x30dfffc000fffc00

def z225 : W := mkw 0x032969a359000000 0x00016dc31c000000

def z226 : W := mkw 0x005b1c2600bc3300 0x0cff1c3f00fc33c0

def z227 : W := mkw 0x44c0044004effcd5 0xff10000000ffffff

def z228 : W := mkw 0xc4cfffddeffffeff 0xffffffffffffffff

def z229 : W := mkw 0x87effffffbffbe2a 0xfbfffffffffffe3f

def z230 : W := mkw 0x032020a359000000 0x000000031c000000

def z231 : W := mkw 0x04c4c74000efbc00 0x3010e3c000fffc00

def z232 : W := mkw 0x0b9de3b7cbdb43b0 0x2effe3ffc3ffc3f0

def z233 : W := mkw 0x107b1c6e34bcb74c 0x3dffffff3cffffcc

def z234 : W := mkw 0x032ffbbbfb622800 0x10fffffffff23c00

def z235 : W := mkw 0x0104e011c0000000 0x0000e000c0000000

def z236 : W := mkw 0x099ff23fe2db43b0 0x2efff23fe3ffc3f0

def z237 : W := mkw 0x400004400404d4d5 0xffb11c033c0fffff

def z238 : W := mkw 0x004b1c0c20bc3208 0x09ff1c3c20fc320c

def z239 : W := mkw 0x4004a4d5cd56d6f5 0xffffffffffffffff

def z240 : W := mkw 0x107b182e30b82308 0x004e003c00f00000

def z241 : W := mkw 0x000fdb0000000000 0x004e000000000000

def z242 : W := mkw 0x04cfdb0000eb2800 0x20dfe00000ffc000

def z243 : W := mkw 0x499de0f7c9dbc7b1 0xfeffe3ffc3ffcff3

def z244 : W := mkw 0x04cb5d4000adb400 0x20df7dc000fdf000

def z245 : W := mkw 0x0006901ca0722228 0x0bfe903ce0f2323c

def z246 : W := mkw 0x010de0b3c9000000 0x00efffffff000000

def z247 : W := mkw 0x02223b897b000000 0x00a1ffc3ff000000

def z248 : W := mkw 0xc006b2ddeb72eebb 0xfbfef3fce3f3fe3f

def z249 : W := mkw 0x0109602340000000 0x0001600300000000

def z250 : W := mkw 0x14ffdf6e30ffbf08 0x30dffffc00fffc00

def z251 : W := mkw 0x004f9e0000ee3800 0x10df9e0000fe3c00

def z252 : W := mkw 0xc004a2d1cb42ccb3 0xf200e3c0c303cc33

def z253 : W := mkw 0x076ffffbfb24bc00 0x10efffffff003c00

def z254 : W := mkw 0x002fdb2a30000000 0x00efffff3c000000

def z255 : W := mkw 0x0890200540db43b0 0x2eb1e003c0ffc3f0

def z256 : W := mkw 0x10600c0014041044 0x00000c001c000000

def z257 : W := mkw 0x04469f400066bc00 0x10de9fc000f23c00

def z258 : W := mkw 0xc00236c96f24fcdf 0xffb1ffc3ff0fffff

def z259 : W := mkw 0x002b182a30000000 0x004e003c00000000

def z260 : W := mkw 0x8002120c22302a0a 0xd9fe123c23f03e0f

def z261 : W := mkw 0x507b1cee3dbcb74d 0xddff1fff3ffc3fcf

def z262 : W := mkw 0x1070042e34bc334c 0x0d30003f3cfc33cc

def z263 : W := mkw 0x101000040410034c 0x0d000000000003cc

def z264 : W := mkw 0x04c0044000efbc00 0x3091ffc000fffc00

def z265 : W := mkw 0x499de477c4dfd7f5 0xffffe03fc0ffffff

def z266 : W := mkw 0x1032102e3430234c 0x0dfe103f3cf033cc

def z267 : W := mkw 0x033ffbbffb980300 0x0cfffffffffc03c0

def z268 : W := mkw 0x04cb5f4000adbc00 0x30017fc0000dfc00

def z269 : W := mkw 0x032ffbbbfb000000 0x006e003fff000000

def z270 : W := mkw 0x00190426049c1344 0x0dff1c3f3cfc33cc

def z271 : W := mkw 0x400004c00d049445 0xdbb09fc0ff023e3f

def z272 : W := mkw 0x8002100c20722a2a 0xdbfe103c20f23e3f

def z273 : W := mkw 0x0000044000049400 0x20016dc0000dc000

def z274 : W := mkw 0x006b1c2a30ac3000 0x00ff1c3f3cfc3000

def z275 : W := mkw 0x432ffbfbfb00c491 0xf2efffffff03cc33

def z276 : W := mkw 0x0089400000890000 0x20016000000dc000

def z277 : W := mkw 0x8002120c22722a2a 0xdb10120023f23e3f

def z278 : W := mkw 0x04cfdf4000efbc00 0xfbffffc0e3fffe3f

def z279 : W := mkw 0x4304e7d1cf04d4d5 0xffb1ffc3ff0fffff

def z280 : W := mkw 0x14621f483424bc4c 0x11001fc03c003c0c

def z281 : W := mkw 0x07affbfbfb438c00 0x30efffffff03cc00

def z282 : W := mkw 0x19f96c23548d51d4 0x24016c031c0dc1c0

def z283 : W := mkw 0x0910202340004190 0x04000003000001c0

def z284 : W := mkw 0x9036923eb6722b6e 0xdffe923ffff23fff

def z285 : W := mkw 0x00069218a2622800 0x10fe923ce3f23c00

def z286 : W := mkw 0x0006920000622800 0xdbfe9200e3f23e3f

def z287 : W := mkw 0x0006920000622800 0x004e000000f00000

def z288 : W := mkw 0x4304e3d1cb00c491 0xf200e3c0c303cc33

def z289 : W := mkw 0x400024c14904d491 0xf291ffc0c30ffc33

def z290 : W := mkw 0x8006921ca2722a2a 0xd24e823cc3f20c33

def z291 : W := mkw 0x0019202740984390 0x2effe03fc0ffc3f0

def z292 : W := mkw 0x47effffbffeffcd5 0xffffffffffffffff

def z293 : W := mkw 0x400000800d000045 0xc10000003f00000f

def z294 : W := mkw 0x07effbbbfbeb2800 0x00effffffff00000

def z295 : W := mkw 0x19fb7c2f74bd73dc 0x2dff7c3f3cfdf3cc

def z296 : W := mkw 0x832ffbbbfb420822 0xd2efffffff020c33

def z297 : W := mkw 0x42221fc83f049445 0xd1001fc03f003c0f

def z298 : W := mkw 0x84cfdb1ca2fb2a2a 0x004e003c00f00000

def z299 : W := mkw 0x000b180000000000 0x00cf1c0000000000

def z300 : W := mkw 0x0004c30000000000 0x0000e3c000000000

def z301 : W := mkw 0x04c00440008d9400 0x20000000000dc000

def z302 : W := mkw 0x907b1c2e34fe3b6e 0xdfff1c3f3cfe3fff

def z303 : W := mkw 0x94ffdf7eb6ffbf6e 0xffffffffffffffff

def z304 : W := mkw 0x503024ef7d14d7dd 0xffb1ffffff0fffff

def z305 : W := mkw 0x0000208149000000 0x00200003ff000000

def z306 : W := mkw 0x8004821ca2520a2a 0xdb20823ce3020e3f

def z307 : W := mkw 0x04cdcd4000cf9400 0x20dfedc000ffc000

def z308 : W := mkw 0x032fdb3ab2000000 0x00ee923ce3000000

def z309 : W := mkw 0x1052140c24bc334c 0x0dfe103c20fc33cc

def z310 : W := mkw 0x1039002e3498034c 0x0dff003f3cfc03cc

def z311 : W := mkw 0x0890000400db0320 0x0000000000f00000

def z312 : W := mkw 0x0894801480db43b0 0x2efe803cc0ffc3f0

def z313 : W := mkw 0x00069218a2000000 0xdbfe923ce3023e3f

def z314 : W := mkw 0x1050040404bc334c 0x0db11c033cfc33cc

def z315 : W := mkw 0x00069218a2000000 0x004e003c00000000

def z316 : W := mkw 0xc006965ca676feff 0xfffe923ce3ffffff

def z317 : W := mkw 0x499de0b7cddb43f5 0xefffe03fffffc3ff

def z318 : W := mkw 0x0326fb99fb000000 0x0000ffc0ff000000

def z319 : W := mkw 0x032ffbbbfb000000 0x004f6dff1c000000

def z320 : W := mkw 0x0480004000438c00 0x300000000003cc00

def z321 : W := mkw 0x400000400000c491 0xf20000000003cc33

def z322 : W := mkw 0x832020bffb10022a 0xcb20003fff00023f

def z323 : W := mkw 0x004b1c0004ac3044 0x0dff1c033cfc33cc

def z324 : W := mkw 0x499964e34d8dd5d5 0x24016dc31c0dc1c0

def z325 : W := mkw 0x8002121ca2302a2a 0xdb20123ce3003e3f

def z326 : W := mkw 0x107b182e30b82308 0x0cff003f00fc03c0

def z327 : W := mkw 0x08800000004340b0 0x220000000003c030

def z328 : W := mkw 0x800212082220280a 0x0000000000000000

def z329 : W := mkw 0x07e96de3598d9400 0x20016dc31c0dc000

def z330 : W := mkw 0x04dfdf6600ffbf00 0x3cffffff00ffffc0

def z331 : W := mkw 0x9050040404fe3b6e 0xdf10000000fe3fff

def z332 : W := mkw 0x0ddfdb3680fb2b20 0x004e003c00f00000

def z333 : W := mkw 0x8006921ca2722a2a 0xd14e123c23f03c0f

def z334 : W := mkw 0x491020b7cd1043f5 0xcf20003fff0003ff

def z335 : W := mkw 0x0ddfff6340effd90 0x34dfffc300fffdc0

def z336 : W := mkw 0x8896921ca2fb6bba 0xfffe923ce3ffffff

def z337 : W := mkw 0x400004400404d4d5 0x24000000000dc1c0

def z338 : W := mkw 0x0006921480722a20 0x1afe923cc0f23e30

def z339 : W := mkw 0x002f9a3ab2000000 0x00ef9e3fff000000

def z340 : W := mkw 0x907f9e3eb6fe3b6e 0x0dff1c3f3cfc33cc

def z341 : W := mkw 0x0000200140000000 0x00a1e003c0000000

def z342 : W := mkw 0x137fffbfffbc334c 0x0dfffffffffc33cc

def z343 : W := mkw 0x0000000000000000 0x00a09200e3000000

def z344 : W := mkw 0x8916b23fe2726bba 0xdffe923fe3f23fff

def z345 : W := mkw 0x8000001ca210022a 0x0000003c00000000

def z346 : W := mkw 0x400004c00d049445 0x00000dc01c000000

def z347 : W := mkw 0x0999602740db43b0 0x2e11600300ffc3f0

def z348 : W := mkw 0x0bbde9b7d9db43b0 0x2effedffdcffc3f0

def z349 : W := mkw 0x00421c0000243000 0x00001c0000003000

def z350 : W := mkw 0x032ffbbbfb004090 0x2effffffff0fc3f0

def z351 : W := mkw 0x0004801480520220 0xdbfe923ce3f23e3f

def z352 : W := mkw 0x09bff83ff0db43b0 0x2efffc3ffcffc3f0

def z353 : W := mkw 0x004fdf0000ac3000 0x00dfffc000fc3000

def z354 : W := mkw 0x400234cd6d34f6dd 0xffffffffffffffff

def z355 : W := mkw 0x44cfffc14deffcd5 0x34dfffc31cfffdc0

def z356 : W := mkw 0x8ddfff7fe2ffffba 0xffffffffe3ffffff

def z357 : W := mkw 0x107b1c2a348c1144 0x04ef1c3f3c0c01c0

def z358 : W := mkw 0x004b180000a82000 0x004e000000f00000

def z359 : W := mkw 0x4984e4d1cd47d4f5 0xffb1ffc3ff0fffff

def z360 : W := mkw 0x000024814d041044 0x0db1ffc3ff0c33cc

def z361 : W := mkw 0x8306f39deb722a2a 0xdbfef3fce3f23e3f

def z362 : W := mkw 0x107f9e3eb6bc334c 0x0dff9e3ffffc33cc

def z363 : W := mkw 0x07efffe359efbc00 0x30dfffc31cfffc00

def z364 : W := mkw 0x04421b0000202800 0x0000000000000000

def z365 : W := mkw 0x4890044404dfd7f5 0xff10000000ffffff

def z366 : W := mkw 0x0486d3400063ac00 0x30def3c000f3fc00

def z367 : W := mkw 0x19bde03ff4db43fc 0x2fffe03ffcffc3fc

def z368 : W := mkw 0x832ffbbbfb20280a 0xd1efffffff003c0f

def z369 : W := mkw 0x032ffbbbfb000000 0x004ee3fcc3000000

def z370 : W := mkw 0x8006b29deb722a2a 0xdbfffffffff23e3f

def z371 : W := mkw 0x1dffff7ff4fffffc 0x3ffffffffcfffffc

def z372 : W := mkw 0x07efdb3ab2eb2800 0x004e003c00f00000

def z373 : W := mkw 0x05cfff73c0efbc00 0x30ffffffc0fffc00

def z374 : W := mkw 0x117ffc3ff4bc334c 0x0dfffc3ffcfc33cc

def z375 : W := mkw 0x43296de35d04d4d5 0x24016dc31c0dc1c0

def z376 : W := mkw 0x400024c14d04d4d5 0xdf201fc3ff003fff

def z377 : W := mkw 0x8006921ca2722a2a 0xcb6e003ce3f0023f

def z378 : W := mkw 0x008dc44000cf9400 0x30dfffc000fffc00

def z379 : W := mkw 0x032ffbbffb302208 0x09fffffffff0320c

def z380 : W := mkw 0x0306f399eb000000 0x00eef3fce3000000

def z381 : W := mkw 0x400024c14d04d4d5 0x2db17dc33c0df3cc

def z382 : W := mkw 0x0b3ffbbffb1043b0 0x0eefffffff0003f0

def z383 : W := mkw 0x0000000c20100208 0x0920003c2000020c

def z384 : W := mkw 0x099de037c0db43b0 0x244f603f00fdc1c0

def z385 : W := mkw 0x0000000000000000 0x09b010002000320c

def z386 : W := mkw 0x489024c54ddfd7f5 0xffb1ffc3ffffffff

def z387 : W := mkw 0x0004821082000000 0x00008200c3000000

def z388 : W := mkw 0x1030002e30100308 0x0000003c00000000

def z389 : W := mkw 0x008de00140cb4090 0x2effe003c0ffc3f0

def z390 : W := mkw 0x0004801480520220 0x004e003c00f00000

def z391 : W := mkw 0x0ffffffffbffffb0 0x3efffffffffffff0

def z392 : W := mkw 0x14fb5d6e34bdb74c 0x2dff7dff3cfdf3cc

def z393 : W := mkw 0x8006921ca2722a2a 0x0afe803cc0f20230

def z394 : W := mkw 0x1bffffbfffff73fc 0x2ffffffffffff3fc

def z395 : W := mkw 0x0004820000420800 0x1000820000020c00

def z396 : W := mkw 0x001b102e20b82308 0x0dff103f20fc33cc

def z397 : W := mkw 0x10790c26149c1344 0x0cff0c3f1cfc03c0

def z398 : W := mkw 0x400020c14900c491 0xfbb0f3c0e303fe3f

def z399 : W := mkw 0x0bbffbbbfb894190 0x24efffffff0dc1c0

def z400 : W := mkw 0x9030003eb610036e 0xcf20003fff0003ff

def z401 : W := mkw 0x04cfdb0000eb2800 0x10de920000f23c00

def z402 : W := mkw 0x0000208149000000 0x0000e3c0c3000000

def z403 : W := mkw 0x90621e083624384e 0xd1001e003f003c0f

def z404 : W := mkw 0x50623cc97d24f4dd 0xffb1ffc3ff0fffff

def z405 : W := mkw 0x8326b2bffb722a2a 0xdbfe923ffff23e3f

def z406 : W := mkw 0x505024c54dbcf7dd 0xffb1ffc3ffffffff

def z407 : W := mkw 0x030ffb91cb000000 0x00cfffc0c3000000

def z408 : W := mkw 0x400004c00d049445 0xddb11fc33f0c3fcf

def z409 : W := mkw 0x14efdf4834efbc4c 0x31dfffc03cfffc0c

def z410 : W := mkw 0x50792ce35d8cd5d5 0x24016dc31c0dc1c0

def z411 : W := mkw 0x0004800000420000 0x00de800000f20000

def z412 : W := mkw 0x1079082210880100 0x0000000000000000

def z413 : W := mkw 0xc32fffffff76feff 0xffffffffffffffff

def z414 : W := mkw 0x032ffffbfb049400 0x30ffffffff0ffc00

def z415 : W := mkw 0x099dc03680db0320 0x20dfe03c00ffc000

def z416 : W := mkw 0x400024c14d04d4d5 0xff300003ff0fffff

def z417 : W := mkw 0x04c6df400067bc00 0x3000ffc00003fc00

def z418 : W := mkw 0x02269b98bb000000 0x00ee9ffcff000000

def z419 : W := mkw 0x0020002a30000000 0x0020003f3c000000

def z420 : W := mkw 0x0329492210000000 0x0000000000000000

def z421 : W := mkw 0x0006920000000000 0x00ce920000000000

def z422 : W := mkw 0x000fdb0000622800 0x10dfffc000f23c00

def z423 : W := mkw 0x0006921ca2520220 0x0afe923ce3f20230

def z424 : W := mkw 0x098de033c04340b0 0x22efe03fc003c030

def z425 : W := mkw 0x800000082200000a 0xc10000002300000f

def z426 : W := mkw 0xc99ff6ffefffffff 0xffffffffffffffff

def z427 : W := mkw 0x032fdb3ab2000000 0x00ef1c3f3c000000

def z428 : W := mkw 0x4bbfffffffdfd7f5 0xffffffffffffffff

def z429 : W := mkw 0x8bbffbbffbfb6bba 0xffffffffffffffff

def z430 : W := mkw 0x8006921ca2722a2a 0x09fe103c20f0320c

def z431 : W := mkw 0x04efdf6a30efbc00 0x30ffffff3cfffc00

def z432 : W := mkw 0x107b1c2e34bc334c 0x0d5e003c00fc33cc

def z433 : W := mkw 0x0d84e351c043ccb0 0x3200e3c0c003cc30

def z434 : W := mkw 0x10790c2614bc334c 0x0d110c031cfc33cc

def z435 : W := mkw 0x099de02340cb4190 0x24dfe00300ffc1c0

def z436 : W := mkw 0x44c96dc14d8dd4d5 0xffb1ffc3ff0fffff

def z437 : W := mkw 0x8006961ca6763a6e 0xdfff9e3ffffe3fff

def z438 : W := mkw 0x432ffffbff04d4d5 0x24efffffff0dc1c0

def z439 : W := mkw 0x0910003680100320 0x0000003c00000000

def z440 : W := mkw 0x899de03fe2db43ba 0xefffe03fe3ffc3ff

def z441 : W := mkw 0x8910203fe21043ba 0xcf20003fe30003ff

def z442 : W := mkw 0x50621cc83d24b44d 0xd1001fc03f003c0f

def z443 : W := mkw 0x537fffffffbcf7dd 0xffffffffffffffff

def z444 : W := mkw 0x402b3ceb7d04d4d5 0xffffffffff0fffff

def z445 : W := mkw 0x07cfffd1cbefbc00 0x30dfffc0c3fffc00

def z446 : W := mkw 0x0cd0044400ffffb0 0x3e10000000fffff0

def z447 : W := mkw 0x400004400404d4d5 0xffb09200e30fffff

def z448 : W := mkw 0x0000040000041000 0x00911c00000c3000

def z449 : W := mkw 0x09192037c09843b0 0x0eff003fc0fc03f0

def z450 : W := mkw 0x12621f883f24304c 0x01001fc03f00300c

def z451 : W := mkw 0x0000040004041044 0x0d100000000c33cc

def z452 : W := mkw 0x8304e391cb420822 0xd200e3c0c3020c33

def z453 : W := mkw 0x0000000000000000 0x00a11c033c000000

def z454 : W := mkw 0x54ffffef7dffffdd 0xffffffffffffffff

def z455 : W := mkw 0x0000044000049400 0xfbb1ffc0e30ffe3f

def z456 : W := mkw 0x4984e0d1c943c4b1 0xf200e3c0c303cc33

def z457 : W := mkw 0x19fff83ff0fb63b8 0x2effe03fc0ffc3f0

def z458 : W := mkw 0x400020c14900c491 0x200061c00001c000

def z459 : W := mkw 0x0000000004000044 0x0d2000033c0003cc

def z460 : W := mkw 0x000fdf4000049400 0x30dfffc0000ffc00

def z461 : W := mkw 0x0000200140004090 0x0e200003c00003f0

def z462 : W := mkw 0x400024814d0450d5 0xcfb11c03ff0c33ff

def z463 : W := mkw 0x137b3cbfffbc334c 0x0dff1c3ffffc33cc

def z464 : W := mkw 0x0009000000880000 0x00df000000fc0000

def z465 : W := mkw 0x0019002600980300 0x004e003c00f00000

def z466 : W := mkw 0x0000000000000000 0x2091e000000fc000

def z467 : W := mkw 0x8006965ca276be2a 0xfbfffffce3fffe3f

def z468 : W := mkw 0x90669e1cb6763a6e 0xdbfe9e3cfff23e3f

def z469 : W := mkw 0x0000000000000000 0x0000000000000000

def z470 : W := mkw 0x104004000424304c 0x010000000000300c

def z471 : W := mkw 0x18fb1c2e34ff73fc 0x2fff1c3f3cfff3fc

def z472 : W := mkw 0x408de4c14dcfd4d5 0xffffffc3ffffffff

def z473 : W := mkw 0x808fd21ca2fb2a2a 0xfbfff23ce3fffe3f

def z474 : W := mkw 0x1030002214000144 0x040000031c0001c0

def z475 : W := mkw 0x105b1c0404bc334c 0x0ddf1c0000fc33cc

def z476 : W := mkw 0x810ff23fe2722a2a 0xdbfff23fe3f23e3f

def z477 : W := mkw 0x832fdb3eb2722a2a 0x004e003c00f00000

def z478 : W := mkw 0x0300618149000000 0x000061c000000000

def z479 : W := mkw 0x8004801ca252022a 0xcbfe803ce3f2023f

def z480 : W := mkw 0x400020c14d00c4d5 0xff20e3c3ff03cfff

def z481 : W := mkw 0x19fdec37d4df53f4 0x2effec3fdcffc3f0

def z482 : W := mkw 0x8006921082622822 0xd2de9200c3f23c33

def z483 : W := mkw 0x400020814d0040d5 0x040000031c0001c0

def z484 : W := mkw 0x107f9e2e34fe3b4c 0x1dff9e3f3cfe3fcc

def z485 : W := mkw 0x907b1c3eb6bc336e 0xcfff1c3ffffc33ff

def z486 : W := mkw 0x0000000400100200 0x08fe003c00f00200

def z487 : W := mkw 0x400000c009008401 0xd00003c003000c03

def z488 : W := mkw 0x5050044404bcf7dd 0xff10000000ffffff

def z489 : W := mkw 0x04c94d40008d9400 0x3091ffc0000ffc00

def z490 : W := mkw 0x04cfdb0000eb2800 0x00cfffc000f00000

def z491 : W := mkw 0x10ffdc2e34ff334c 0x2dfffc3f3cfff3cc

def z492 : W := mkw 0xc004a6d1cf46dcf7 0xffb1ffc3ff0fffff

def z493 : W := mkw 0x107b182e30b82308 0x00ef1c3f3cf00000

def z494 : W := mkw 0x899fd23ea2fb2b2a 0x004e003c00f00000

def z495 : W := mkw 0x8004821082420822 0xdbb09200e3023e3f

def z496 : W := mkw 0x133020bfff10034c 0x0d20003fff0003cc

def z497 : W := mkw 0x0914a037c05243b0 0x0efe803fc0f203f0

def z498 : W := mkw 0x4000044004049445 0xd100000000003c0f

def z499 : W := mkw 0x8002101ca230222a 0xcbfe103ce3f0323f

def z500 : W := mkw 0x507b3caf7dbc73dd 0xcfff1c3ffffc33ff

def z501 : W := mkw 0x0002100820202008 0x010010002000300c

def z502 : W := mkw 0x032969a359000000 0x00a1ffc3ff000000

def z503 : W := mkw 0x0040040000ac3000 0x0010000000fc3000

def z504 : W := mkw 0x8984e211c24348b2 0xf200e200c303cc33

def z505 : W := mkw 0x133ffbbfff10034c 0x0defffffff0003cc

def z506 : W := mkw 0x032fdb3ab2000000 0x00cffffc00000000

def z507 : W := mkw 0x84c0044400ffbe2a 0xfb10000000fffe3f

def z508 : W := mkw 0x491024f7cd14d7f5 0xffb1ffffff0fffff

def z509 : W := mkw 0x0324e3bbfb000000 0x0020e3ffff000000

def z510 : W := mkw 0x032b38bbfb000000 0x00ef1c3fff000000

def z511 : W := mkw 0x10500400048c1144 0x04000000000c01c0

def z512 : W := mkw 0x0bbffb3ff2db43b0 0x2effe03fc0ffc3f0

def z513 : W := mkw 0x008fd20000eb2800 0x30dff20000fffc00

def z514 : W := mkw 0x032fdbbabb000000 0x004e1ffc3f000000

def z515 : W := mkw 0x0890000000894190 0x24000000000dc1c0

def z516 : W := mkw 0x400024c14d04d4d5 0xf300ffc0ff03fc3f

def z517 : W := mkw 0x44cfdfc00defbc45 0xf1dfffc03ffffc0f

def z518 : W := mkw 0x400024c14d04d4d5 0xef216dc3ff0dc3ff

def z519 : W := mkw 0x0000040004041044 0x04010c031c0c01c0

def z520 : W := mkw 0x0000040004041044 0xdfb19e03ff0e3fff

def z521 : W := mkw 0x400020814d0040d5 0xcfa1ffc3ff0003ff

def z522 : W := mkw 0x8006921ca2722a2a 0x10de923c00f23c00

def z523 : W := mkw 0x18d0040404ff73fc 0x2f10000000fff3fc

def z524 : W := mkw 0x0ddfdf7680ffbf20 0x30dffffc00fffc00

def z525 : W := mkw 0x84469f5ca276be2a 0xdbfe9ffce3f23e3f

def z526 : W := mkw 0x107fdf2e34bc334c 0x0dffffff3cfc33cc

def z527 : W := mkw 0x507b1c6e34bcf7dd 0xffff1c3f3cffffff

def z528 : W := mkw 0x44421fc00d24bc45 0xd1001fc03f003c0f

def z529 : W := mkw 0x0000040004041044 0x01001c003c00300c

def z530 : W := mkw 0x0000000000000000 0x0081ffc000000000

def z531 : W := mkw 0x4000208149004091 0xc2000000c3000033

def z532 : W := mkw 0x84cfdb1ca2fb2a2a 0xdbfe923ce3f23e3f

def z533 : W := mkw 0x107f9c3eb4fe336c 0x0fff9c3ffcfe33fc

def z534 : W := mkw 0x8006921ca2722a2a 0x00ee923ce3f00000

def z535 : W := mkw 0x0004a015c05242b0 0x2effe03fc0ffc3f0

def z536 : W := mkw 0x04c21f4000efbc00 0x30101fc000fffc00

def z537 : W := mkw 0x400024c14d04d4d5 0xff116dc31c0fffff

def z538 : W := mkw 0x1030042e3414134c 0x0db11c3f3c0c33cc

def z539 : W := mkw 0x832ffbbffb722a2a 0x00effffffff00000

def z540 : W := mkw 0x0304e391cb000000 0x00a1ffc3ff000000

def z541 : W := mkw 0x137ffbbffbb82308 0x00effffffff00000

def z542 : W := mkw 0x03002091cb000000 0x00000000c3000000

def z543 : W := mkw 0x14fb1c6e34ffbf4c 0x3dff1c3f3cffffcc

def z544 : W := mkw 0x10621c0c3434324c 0x09fe1c3c3cf0320c

def z545 : W := mkw 0x099ff03fe0fb63b8 0x2ffff03fe0fff3fc

def z546 : W := mkw 0x0000000000000000 0xd2008200c3020c33

def z547 : W := mkw 0x09002011c00040b0 0x02000000c0000030

def z548 : W := mkw 0x907b1e2e36bc3b4e 0xddff1e3f3ffc3fcf

def z549 : W := mkw 0x04c94d4000efbc00 0x30116dc000fffc00

def z550 : W := mkw 0x10721c2e3434334c 0x0d201c3f3c0033cc

def z551 : W := mkw 0x0994e037c05343b0 0x2e20e03fc003c3f0

def z552 : W := mkw 0x0980600140014090 0x200060000001c000

def z553 : W := mkw 0x010dc03280000000 0x004e003c00000000

def z554 : W := mkw 0x10790c22148c1144 0x0db11c033c0c33cc

def z555 : W := mkw 0xc00004440476feff 0xff10000000ffffff

def z556 : W := mkw 0x0000000000622800 0x1010000000f23c00

def z557 : W := mkw 0x0999602340894190 0x2eb1e003c00fc3f0

def z558 : W := mkw 0x099de037c0db0320 0x00efe03fc0f00000

def z559 : W := mkw 0x432ffbbbff0040d5 0xcfefffffff0003ff

def z560 : W := mkw 0xc00216c82f24bc4f 0xd1001fc03f003c0f

def z561 : W := mkw 0x400fffc14d04d4d5 0xffffffc3ff0fffff

def z562 : W := mkw 0x8986f21de2736aba 0xfbfef23ce3f3fe3f

def z563 : W := mkw 0x400004400404d4d5 0xff91ffc0000fffff

def z564 : W := mkw 0x107b1c2e30bc3308 0x00df1c3c00fc3000

def z565 : W := mkw 0x400020814d0040d5 0xdfb09203ff023fff

def z566 : W := mkw 0x107b1c2e34bc334c 0x014e1c3c3cf0300c

def z567 : W := mkw 0x001d803680da0320 0x0eff803fc0fe03f0

def z568 : W := mkw 0x14ffdf2e34ff3b4c 0x0dff1c3f3cfc33cc

def z569 : W := mkw 0x04421f400024bc00 0x3091ffc0000ffc00

def z570 : W := mkw 0x0984e015c05342b0 0x2afee03cc0f3c230

def z571 : W := mkw 0x1059042604bc334c 0x0dff003f00fc33cc

def z572 : W := mkw 0x0000000000000000 0xdb10000000023e3f

def z573 : W := mkw 0x0006921ca2302208 0x09fe923ce3f0320c

def z574 : W := mkw 0x14f94d62148d9544 0x24016dc31c0dc1c0

def z575 : W := mkw 0x19ffdc3eb4ff336c 0x0dff1c3f3cfc33cc

def z576 : W := mkw 0x800212082220280a 0xdbb09200e3023e3f

def z577 : W := mkw 0xc00696dcaf76be6f 0xdbfe9ffcfff23e3f

def z578 : W := mkw 0x82269b9cbb722a2a 0xdbfe9ffcfff23e3f

def z579 : W := mkw 0x0006920c20722a08 0x19fe923c20f23e0c

def z580 : W := mkw 0x0484c74000479c00 0x3091ffc0000ffc00

def z581 : W := mkw 0x507b3cef7dbcf7dd 0x2dff7dff3cfdf3cc

def z582 : W := mkw 0x800000040010022a 0xcb0000000000023f

def z583 : W := mkw 0x800692082262280a 0xd1de920023f23c0f

def z584 : W := mkw 0x10790c2e349c134c 0x0d210c3f3c0c03cc

def z585 : W := mkw 0x400024c14d04d4d5 0x2eb1edc3dc0fc3f0

def z586 : W := mkw 0x099de033c0894190 0x24efe03fc00dc1c0

def z587 : W := mkw 0x14d0044404ffbf4c 0x3d10000000ffffcc

def z588 : W := mkw 0x8000001ca210022a 0xdbb0923ce3023e3f

def z589 : W := mkw 0x0984e011c04340b0 0x2eb1e003c00fc3f0

def z590 : W := mkw 0x0000044000049400 0x30100000000ffc00

def z591 : W := mkw 0x04cfdf4000efbc00 0x104e1fc000f03c00

def z592 : W := mkw 0x04400d4000049400 0x00000dc000000000

def z593 : W := mkw 0x0029082210000000 0x00010c031c000000

def z594 : W := mkw 0x018de033c0cb0000 0x20ffe03fc0ffc000

def z595 : W := mkw 0x04c6964000efbc00 0x30de920000fffc00

def z596 : W := mkw 0xd07fbefffffeffff 0xffffffffffffffff

def z597 : W := mkw 0x0326b2bbfb000000 0x00ee923fff000000

def z598 : W := mkw 0x401924e74d9cd7d5 0xffffffffffffffff

def z599 : W := mkw 0x04c0000000eb2800 0x0000000000f00000

def z600 : W := mkw 0x42223fc97f04d4d5 0xffb1ffc3ff0fffff

def z601 : W := mkw 0x04cfff4140effc90 0x3effffc3c0fffff0

def z602 : W := mkw 0x0dcfff51c0effcb0 0x32dfffc0c0fffc30

def z603 : W := mkw 0x032ffbbffb520220 0x0afffffffff20230

def z604 : W := mkw 0x43296de35d04d4d5 0xffb1ffc3ff0fffff

def z605 : W := mkw 0x84421f482224bc0a 0xd1001fc023003c0f

def z606 : W := mkw 0x0ddded77c0dfd7b0 0x2effedffc0ffc3f0

def z607 : W := mkw 0x10721c0c34bc334c 0x0d101c003cfc33cc

def z608 : W := mkw 0x0304c31082000000 0x0000000000000000

def z609 : W := mkw 0x8004821482722a2a 0xdb108200c3f23e3f

def z610 : W := mkw 0x9056961ca6fe3b6e 0xdffe923ce3fe3fff

def z611 : W := mkw 0x400024c14d04d4d5 0xf5017fc33f0dfdcf

def z612 : W := mkw 0x010ff23be2000000 0x00eff23fe3000000

def z613 : W := mkw 0x032fffbbff041044 0x0dffffffff0c33cc

def z614 : W := mkw 0x17ffffffffffbf4c 0x3dffffffffffffcc

def z615 : W := mkw 0x432020bbff0040d5 0xcf20003fff0003ff

def z616 : W := mkw 0x0080000000cb0000 0x2010000000ffc000

def z617 : W := mkw 0x8000000400722a2a 0x0000000000f00000

def z618 : W := mkw 0x0dd96d63408dd590 0x24016dc3000dc1c0

def z619 : W := mkw 0x899de037c0fb6bba 0xffffe03fc0ffffff

def z620 : W := mkw 0x0004801080000000 0x00ee803cc0000000

def z621 : W := mkw 0x0bb969a359894190 0x24016dc31c0dc1c0

def z622 : W := mkw 0x0cdfdf4400ffffb0 0x3edfffc000fffff0

def z623 : W := mkw 0x044fdf400024bc00 0x10cfffc000003c00

def z624 : W := mkw 0x099de037c0db43b0 0x224ee03cc0f3c030

def z625 : W := mkw 0x06621fc83b24bc00 0x10001fc03f003c00

def z626 : W := mkw 0x4ddffff7cdfffff5 0xffffffffffffffff

def z627 : W := mkw 0x0320003ab2000000 0x0000003c00000000

def z628 : W := mkw 0x0000208149004090 0x2eb1ffc3ff0fc3f0

def z629 : W := mkw 0x0ddffb37c0fb6bb0 0x2effe03fc0ffc3f0

def z630 : W := mkw 0x089dc00400db43b0 0x2edfe00000ffc3f0

def z631 : W := mkw 0x80069218a262282a 0xd3009200e3023c3f

def z632 : W := mkw 0x0009002200000000 0x00ef003f00000000

def z633 : W := mkw 0x0994e015c0db43b0 0x2e10e000c0ffc3f0

def z634 : W := mkw 0x0000044004049444 0x3db1ffc33c0fffcc

def z635 : W := mkw 0x50792ce35d8cd5d5 0xffb1ffc3ff0fffff

def z636 : W := mkw 0x0bbde0bffbdb43b0 0x2effe03fffffc3f0

def z637 : W := mkw 0x0002120822000000 0x0000120023000000

def z638 : W := mkw 0x010de037c0520220 0x0affe03fc0f20230

def z639 : W := mkw 0x14ffdb2e30fb2b08 0x004e003c00f00000

def z640 : W := mkw 0x44cfffc149effc91 0xf2dfffc0c3fffc33

def z641 : W := mkw 0x8006921ca210022a 0xcbee923ce300023f

def z642 : W := mkw 0x107b1c2214ac3144 0x04df1c031cfc31c0

def z643 : W := mkw 0x099de033c0cb41b0 0x2601e003c00fc1f0

def z644 : W := mkw 0x800fdb1ca2722a2a 0xdbfffffce3f23e3f

def z645 : W := mkw 0x0bbfdb3eb2db0320 0x004e003c00f00000

def z646 : W := mkw 0x136fffbbff24304c 0x01efffffff00300c

def z647 : W := mkw 0x0000008009000000 0x00001fc03f000000

def z648 : W := mkw 0x0000208149000000 0x00016dc31c000000

def z649 : W := mkw 0x0000208149000000 0xdbb1ffc3ff023e3f

def z650 : W := mkw 0x102000083400004c 0x010000003c00000c

def z651 : W := mkw 0x19ffd83eb0fb2328 0x004e003c00f00000

def z652 : W := mkw 0x04cdc44000efbc00 0x30dfe00000fffc00

def z653 : W := mkw 0x59fffcfffdfff7fd 0xffffffffffffffff

def z654 : W := mkw 0x400020c14900c491 0xf2a1ffc3ff03cc33

def z655 : W := mkw 0x0000044000049400 0x10001fc000003c00

def z656 : W := mkw 0x012ff83bf0000000 0x00effc3ffc000000

def z657 : W := mkw 0x907f9a3eb2fa2b2a 0x004e003c00f00000

def z658 : W := mkw 0x00490c00008c1000 0x00010c00000c0000

def z659 : W := mkw 0x8484c35082438c22 0xf200e3c0c303cc33

def z660 : W := mkw 0x000024c149049400 0x30b1ffc3ff0ffc00

def z661 : W := mkw 0x099de477c0dfd7b0 0x3effffffc0fffff0

def z662 : W := mkw 0x09996037c09943b0 0x2e21603fc00dc3f0

def z663 : W := mkw 0x00002401440450d4 0x2fb1fc03fc0ff3fc

def z664 : W := mkw 0x1062180830202008 0x0000000000000000

def z665 : W := mkw 0x8890000400fb6bba 0xff10000000ffffff

def z666 : W := mkw 0x137fffbbff8c1144 0x04efffffff0c01c0

def z667 : W := mkw 0x0004801080420020 0x02008000c0020030

def z668 : W := mkw 0x099ffb37c0db43b0 0x2effffffc0ffc3f0

def z669 : W := mkw 0x08100004001043b0 0x0e000000000003f0

def z670 : W := mkw 0x0000000400520220 0x0a10000000f20230

def z671 : W := mkw 0x098de011c0cb40b0 0x22dfe000c0ffc030

def z672 : W := mkw 0x008dc01480db0220 0x2affe03cc0ffc230

def z673 : W := mkw 0x499de4f7cddfd7f5 0x2effedffdcffc3f0

def z674 : W := mkw 0x400024c14d04d4d5 0x24a1ffc3ff0dc1c0

def z675 : W := mkw 0x0000004000008400 0x3000e3c00003cc00

def z676 : W := mkw 0x000dc00000000000 0x00cfe00000000000

def z677 : W := mkw 0x82221b883b20280a 0xd1001fc03f003c0f

def z678 : W := mkw 0x432ffffbff049445 0xd1efffffff003c0f

def z679 : W := mkw 0x832ffbbffb10022a 0xcbefffffff00023f

def z680 : W := mkw 0x832fdb3eb2722a2a 0xdbfe923ce3f23e3f

def z681 : W := mkw 0x0480414000018400 0x200061c00001c000

def z682 : W := mkw 0xc00024ddef14d6ff 0xffb1ffffff0fffff

def z683 : W := mkw 0x032debb3db000000 0x0001efc3df000000

def z684 : W := mkw 0x802f9a3eb2722a2a 0xdbff9e3ffff23e3f

def z685 : W := mkw 0x010ffb33c0000000 0x00efffffc0000000

def z686 : W := mkw 0x404b3cc14dacf4d5 0xffffffc3ffffffff

def z687 : W := mkw 0x899ff23fe2fb6bba 0x2effe03fc0ffc3f0

def z688 : W := mkw 0x400004c00d049445 0xf191ffc03f0ffc0f

def z689 : W := mkw 0x099dc03680db0320 0x0cff003f00fc03c0

def z690 : W := mkw 0x0b84e391cb4340b0 0x2200e3c0c303c030

def z691 : W := mkw 0x010de033c0004090 0x2effe03fc00fc3f0

def z692 : W := mkw 0x899fd23ea2fb2b2a 0xdbfe923ce3f23e3f

def z693 : W := mkw 0x937fffbffffe3b6e 0xdffffffffffe3fff

def z694 : W := mkw 0x0d9de377c0dbcfb0 0x3effe3ffc0ffcff0

def z695 : W := mkw 0x400024c14d04d4d5 0x3491ffc31c0ffdc0

def z696 : W := mkw 0x0000200140004090 0x2200e000c003c030

def z697 : W := mkw 0x00000018a2000000 0x0020003ce3000000

def z698 : W := mkw 0x0000000000000000 0xcb200000e300023f

def z699 : W := mkw 0x8000020002000802 0xd000020003000c03

def z700 : W := mkw 0x107b3c2f74bc73dc 0x2ffffc3ffcfff3fc

def z701 : W := mkw 0x032de0bbfb000000 0x00efe03fff000000

def z702 : W := mkw 0x400020814d0040d5 0xefb1e003ff0fc3ff

def z703 : W := mkw 0x499964e34d8dd5d5 0xffb1ffc3ff0fffff

def z704 : W := mkw 0x8000000000420822 0xd200000000020c33

def z705 : W := mkw 0x8000000400722a2a 0xdbb09200e3f23e3f

def z706 : W := mkw 0x04c9490000890000 0x0000000000000000

def z707 : W := mkw 0x032ffbbbfb000000 0x00efedffdc000000

def z708 : W := mkw 0x593020bffd1043fd 0xcf20003fff0003ff

def z709 : W := mkw 0x022fdb98bb000000 0x00effffcff000000

def z710 : W := mkw 0x099de037c0db43b0 0x2cff603f00fdc3c0

def z711 : W := mkw 0x005b1c2604bc3344 0x0dff1c3f3cfc33cc

def z712 : W := mkw 0x02221b98bb000000 0x00201ffcff000000

def z713 : W := mkw 0x032b7bab7b000000 0x00ef7fff3f000000

def z714 : W := mkw 0x507b38ef79b8e799 0xf24ee3fcc3f3cc33

def z715 : W := mkw 0x907d8e3296ce1966 0xd6018e03df0e0df3

def z716 : W := mkw 0x0bbde0b7d9db43b0 0x2effe03fdcffc3f0

def z717 : W := mkw 0x507b1c6e34bcb74d 0xddff1c3f3cfc3fcf

def z718 : W := mkw 0x04cfdf4000adb400 0x20dfffc000fdf000

def z719 : W := mkw 0x07cfdf5082efbc00 0x30dfffc000fffc00

def z720 : W := mkw 0x0bbffbbbfb894190 0x2effffffff0fc3f0

def z721 : W := mkw 0x02269b98bb000000 0x004e1ffc3f000000

def z722 : W := mkw 0x58d0044404fff7fd 0xff10000000ffffff

def z723 : W := mkw 0x14fb5f6e34bdbf4c 0x3dff7fff3cfdffcc

def z724 : W := mkw 0x099de037c0db43b0 0x2efffc3ffcffc3f0

def z725 : W := mkw 0x14621d483424b44c 0x01001dc03c00300c

def z726 : W := mkw 0x0000040404141244 0x0dff1c3f3cfc33cc

def z727 : W := mkw 0x099de0b7c9db43b0 0x2effedffdcffc3f0

def z728 : W := mkw 0x000692400062ac00 0x30def3c000f3fc00

def z729 : W := mkw 0x099de037c0db43b0 0xffffe03fc0ffffff

def z730 : W := mkw 0x4cd0044404fffff5 0xff10000000ffffff

def z731 : W := mkw 0x0baffbbbfb014090 0x20efffffff01c000

def z732 : W := mkw 0x832ffbbbfb20280a 0xdbffffffff023e3f

def z733 : W := mkw 0x499dc4f68ddf9765 0xd14e1ffc3ff03c0f

def z734 : W := mkw 0x008de015c0db42b0 0x2effe03fc0ffc3f0

def z735 : W := mkw 0x0b3020b7d91043b0 0x0e20003fdc0003f0

def z736 : W := mkw 0x0d523f77c034ffb0 0x1e201fffc0003ff0

def z737 : W := mkw 0x0226bb99fb000000 0x00efffffff000000

def z738 : W := mkw 0xc006b6ddef76feff 0x244f6dff1cfdc1c0

def z739 : W := mkw 0x06efdf4832efbc00 0x30dfffc000fffc00

def z740 : W := mkw 0x032ffbbbfb000000 0x0affffffff020230

def z741 : W := mkw 0x907b1c2e36bc334e 0xcdff1c3f3ffc33cf

def z742 : W := mkw 0x032ffbbbfb000000 0x004fefffdf000000

def z743 : W := mkw 0x832969a759722a2a 0xdb116dc31cf23e3f

def z744 : W := mkw 0x1450044404bcbf4c 0x1d10000000fc3fcc

def z745 : W := mkw 0x048dc74000cf9c00 0x30dfffc000fffc00

def z746 : W := mkw 0x07affbbbfb430800 0x00efffffff000000

def z747 : W := mkw 0x099de037c0db43b0 0x3efff23fc0fffff0

def z748 : W := mkw 0x0326b2bbfb000000 0x00efffffff000000

def z749 : W := mkw 0x404b3c814dac70d5 0xcfff1c03fffc33ff

def z750 : W := mkw 0x907b1e2e36bc3b4e 0xdfff9e3ffffe3fff

def z751 : W := mkw 0x02221b883b000000 0x00ee1ffc3f000000

def z752 : W := mkw 0x07efdf7ab2efbc00 0x30fffffce3fffc00

def z753 : W := mkw 0x44cfdf4004efbc45 0xf1dfffc000fffc0f

def z754 : W := mkw 0x0040044000acb400 0x3091ffc000fffc00

def z755 : W := mkw 0x107b1c2e34bc334c 0x0dff9e3ffffc33cc

def z756 : W := mkw 0x0484c3400063ac00 0x3010e3c000f3fc00

def z757 : W := mkw 0x14efdf4830efbc08 0x30dfffc000fffc00

def z758 : W := mkw 0x107b1c2e34bc334c 0x054f1c3f3cfc31cc

def z759 : W := mkw 0x832ffbbbfb420822 0x00efffffff000000

def z760 : W := mkw 0x048dc14000cb8400 0x20dfe1c000ffc000

def z761 : W := mkw 0x04efdf6a34efbc44 0x3dffffff3cffffcc

def z762 : W := mkw 0x099de037c0db43b0 0x24dfe03f00ffc1c0

def z763 : W := mkw 0x012ff8bbf9000000 0x00efffffff000000

def z764 : W := mkw 0x80069b1ca2722a2a 0xdbfe9ffce3f23e3f

def z765 : W := mkw 0x04cfdf58a2efbc00 0x30dffffc00fffc00

def z766 : W := mkw 0x0899002600994390 0x2cff003f00fdc3c0

def z767 : W := mkw 0x107b1c2e34bc334c 0x2dfffc3f3cfff3cc

def z768 : W := mkw 0x002b592a30000000 0x00ef7dff3c000000

def z769 : W := mkw 0x04cfdf4000efbc00 0xf2dfffc0c3fffc33

def z770 : W := mkw 0x032de0bbfb000000 0x00efffffff000000

def z771 : W := mkw 0x07effbbbfbeb2800 0x20ffffffffffc000

def z772 : W := mkw 0x04cb5d4000adb400 0x204f6dc000fdc000

def z773 : W := mkw 0x008dc00000cb0000 0x20dfffc000ffc000

def z774 : W := mkw 0x432fdf7ab604d4d5 0xff5e003c000fffff

def z775 : W := mkw 0x14ffdf6a34efbd44 0x34ffffff3cfffdc0

def z776 : W := mkw 0x032020bbfb000000 0x00201fffff000000

def z777 : W := mkw 0x003b182e30b82308 0x0dff1c3f3cfc33cc

def z778 : W := mkw 0x048fdb400063ac00 0x30dfffc000f3fc00

def z779 : W := mkw 0x0f84e3d1cb43ccb0 0x3200e3c0c303cc30

def z780 : W := mkw 0x107b1c6e34bcb74c 0x3dff1c3f3cffffcc

def z781 : W := mkw 0x1059042604bc334c 0x0dff1c3f3cfc33cc

def z782 : W := mkw 0x099de037c0db43b0 0x2e6f603fc0fdc3f0

def z783 : W := mkw 0x44cffb814deb68d5 0xcf6e0003fff003ff

def z784 : W := mkw 0x099de937c0db43b0 0x2effedffc0ffc3f0

def z785 : W := mkw 0x54621fc83d24bc4d 0xd1001fc03f003c0f

def z786 : W := mkw 0x8986d21ca2732a2a 0xdbfe923ce3f23e3f

def z787 : W := mkw 0x107b1c2e34bc334c 0x0dffffff3cfc33cc

def z788 : W := mkw 0x0b1020b7cb1043b0 0x0e20003fc30003f0

def z789 : W := mkw 0x107b1c2e34bc334c 0xcfff1c3ffffc33ff

def z790 : W := mkw 0x0899002600db43b0 0x2e5e003c00ffc3f0

def z791 : W := mkw 0x04c21f4000efbc00 0x3091ffc000fffc00

def z792 : W := mkw 0x54d0044404ffffdd 0xff10000000ffffff

def z793 : W := mkw 0x14b4c36e34538f4c 0x3d20e3ff3c03cfcc

def z794 : W := mkw 0x032de9b3d9000000 0x00efffffff000000

def z795 : W := mkw 0x0484c34000cb8c00 0x3010e3c000ffcc00

def z796 : W := mkw 0x4d84e3d1c943ccb1 0xf200e3c0c303cc33

def z797 : W := mkw 0x107b1c6e34bcb74c 0x1dff1fff3cfc3fcc

def z798 : W := mkw 0x099dc03680db43b0 0x2edfe03c00ffc3f0

def z799 : W := mkw 0x032ffbbbfb202000 0x00fffffffff03000

def z800 : W := mkw 0x009dc03680db0320 0x2effe03fc0ffc3f0

def z801 : W := mkw 0x099de02740db4390 0x2cffe03f00ffc3c0

def z802 : W := mkw 0x107b1c2e34bc334c 0x0fff9c3ffcfe33fc

def z803 : W := mkw 0x481020854d1043f5 0xcf200003ff0003ff

def z804 : W := mkw 0x40069658a604d4d5 0xfffe923ce30fffff

def z805 : W := mkw 0x032fdbbabb000000 0x00ef1fff3f000000

def z806 : W := mkw 0x4004a0d1c942c4b1 0xf200e3c0c303cc33

def z807 : W := mkw 0x07e024fbfbefbc00 0x3030003ffffffc00

def z808 : W := mkw 0x107b182e34b8234c 0x044e003f1cf001c0

def z809 : W := mkw 0x04cdcd4000cf9400 0x204f6dc000fdc000

def z810 : W := mkw 0x0984e015c05342b0 0x2effe03fc0ffc3f0

def z811 : W := mkw 0x048fdb4000cb8c00 0x30dfffc000ffcc00

def z812 : W := mkw 0x012ffb3bf0000000 0x00effffffc000000

def z813 : W := mkw 0x032b38bbfb000000 0x00efffffff000000

def z814 : W := mkw 0x136ffbbbfb202008 0x00efffffff000000

def z815 : W := mkw 0x84cfdf58a2efbc22 0xf2fffffce3fffc33

def z816 : W := mkw 0x00090440008c9400 0x30dfffc000fffc00

def z817 : W := mkw 0x04cfdf4822efbc00 0x30dfffc023fffc00

def z818 : W := mkw 0x0080044000cf9400 0x3091ffc000fffc00

def z819 : W := mkw 0x899de037c2db43b2 0xeeffe03fc3ffc3f3

def z820 : W := mkw 0x008fdf4000cf9400 0x30dfffc000fffc00

def z821 : W := mkw 0x0b84e191c94340b0 0x2200e1c0c003c030

def z822 : W := mkw 0x04dfdf6200efbd00 0x34dfffc300fffdc0

def z823 : W := mkw 0x04c94d40008d9400 0x20df6dc000fdc000

def z824 : W := mkw 0x044b1f4000acbc00 0x30dfffc000fffc00

def z825 : W := mkw 0x400004440456d6f5 0xff10000000ffffff

def z826 : W := mkw 0x8b84e391cb4348b2 0xf200e3c0c303cc33

def z827 : W := mkw 0x048fd34000ebac00 0x30dff3c000fffc00

def z828 : W := mkw 0x032fdbbabb000000 0x00ee9ffcff000000

def z829 : W := mkw 0xc484e3d1cb43ccb3 0xf200e3c0c303cc33

def z830 : W := mkw 0x4890044404dfd7f5 0x2e10000000ffc3f0

def z831 : W := mkw 0x8002100c20722a2a 0xdbfe923ce3f23e3f

def z832 : W := mkw 0x03affbbbfb430000 0x20efffffff03c000

def z833 : W := mkw 0x003b1c2e349c1344 0x0dff1c3f3cfc33cc

def z834 : W := mkw 0x0000044004049444 0xffb1ffc3ff0fffff

def z835 : W := mkw 0x1354e795cfbc334c 0x0d10e3c0c3fc33cc

def z836 : W := mkw 0x091020b7c91043b0 0x0e20003fff0003f0

def z837 : W := mkw 0x400484d48d569665 0xdbfe9ffcfff23e3f

def z838 : W := mkw 0xc00004440476be6f 0xdb10000000f23e3f

def z839 : W := mkw 0x0ab21b8c3bdb43b0 0x2e101fc03fffc3f0

def z840 : W := mkw 0x4984e091c94340b1 0xe200e000c303c033

def z841 : W := mkw 0x099de037c0db43b0 0x264fe03fc0ffc1f0

def z842 : W := mkw 0x53796de35d8cd5d5 0x24016dc31c0dc1c0

def z843 : W := mkw 0x04efdf6210efbc00 0x30dfffc31cfffc00

def z844 : W := mkw 0x0099402600990300 0x2cff603f00fdc3c0

def z845 : W := mkw 0x899b722b62a9699a 0xf5017203230dfdcf

def z846 : W := mkw 0x009de02740db4390 0x2effe03fc0ffc3f0

def z847 : W := mkw 0x40100444049cd7d5 0xff10000000ffffff

def z848 : W := mkw 0x10621c0c3434324c 0x0dff1c3f3cfc33cc

def z849 : W := mkw 0x04cfdf4820efbc00 0x30fffffc20fffc00

def z850 : W := mkw 0x099de037c0db43b0 0x24efe03fc0fdc1c0

def z851 : W := mkw 0x8002120c22302a0a 0xdbfe923ce3f23e3f

def z852 : W := mkw 0x04cfdf4000efbc00 0xf1dfffc023fffc0f

def z853 : W := mkw 0x002b1b2a30000000 0x00ef1fff3c000000

def z854 : W := mkw 0x0d9de337c0db4bb0 0x2effe03fc0ffc3f0

def z855 : W := mkw 0x03affbbbfbeb2800 0x30fffffffffffc00

def z856 : W := mkw 0x0326bbbbfb000000 0x00ee9fffff000000

def z857 : W := mkw 0x107b182e34b8234c 0x0dff003f3cfc03cc

def z858 : W := mkw 0x032debb3db000000 0x00efefffdf000000

def z859 : W := mkw 0x19fb5c2e34bd334c 0x0dff1c3f3cfc33cc

def z860 : W := mkw 0x07effbbbfbeb2800 0x10fffffffff23c00

def z861 : W := mkw 0x14621c483424bc4c 0x11001c003c003c0c

def z862 : W := mkw 0x82221b8c3b722a2a 0xdb101fc03ff23e3f

def z863 : W := mkw 0x501020854d1043dd 0xcf200003ff0003ff

def z864 : W := mkw 0x0326fb99fb000000 0x00eefffcff000000

def z865 : W := mkw 0x04cfdf4000efbc00 0x304f7fc000fdfc00

def z866 : W := mkw 0x400230cd6930e699 0xfbfef3fce3f3fe3f

def z867 : W := mkw 0x14efdf6a34efbc4c 0x31ffffff3cfffc0c

def z868 : W := mkw 0x04c4c74000efbc00 0x3091ffc000fffc00

def z869 : W := mkw 0x84cfdf4000efbc22 0xf2dfffc000fffc33

def z870 : W := mkw 0x032ffbbbfb000000 0x00cfffff1c000000

def z871 : W := mkw 0x832ffbbbfb62280a 0xd1fffffffff23c0f

def z872 : W := mkw 0x0ddfdf6200efbd00 0x30dfffc000fffc00

def z873 : W := mkw 0x0019002600984390 0x2eff003f00ffc3f0

def z874 : W := mkw 0x1050044404bcb74c 0x3d10000000ffffcc

def z875 : W := mkw 0x0bb969a759db43b0 0x2e116dc31cffc3f0

def z876 : W := mkw 0x147b1f2e34bc3b4c 0x0dff1c3f3cfc33cc

def z877 : W := mkw 0x04cb5f4000adbc00 0x30df7fc000fdfc00

def z878 : W := mkw 0x008dc44000cf9400 0x20dfedc000ffc000

def z879 : W := mkw 0x04cfdb4000ebac00 0x30cfffc000f3cc00

def z880 : W := mkw 0x832ffbbbfb000022 0xc2efffffff000033

def z881 : W := mkw 0xc004a291cb4248b3 0xd2008200c3020c33

def z882 : W := mkw 0x0099002600db0300 0x2cff003f00ffc3c0

def z883 : W := mkw 0x04cfdf4000cf9400 0x20dfffc000ffc000

def z884 : W := mkw 0xc2221fc83f24bc4f 0xd1001fc03f003c0f

def z885 : W := mkw 0x107b1c2e34bc334c 0x0d6f0c3f3cfc03cc

def z886 : W := mkw 0x032ffbbbfb000000 0x20ffffffff0fc000

def z887 : W := mkw 0x0bbffbbbfbcb41b0 0x26efffffff0fc1f0

def z888 : W := mkw 0x0b9de337c2db43b0 0x2effe03fc0ffc3f0

def z889 : W := mkw 0x099dc03680db0320 0x2cffe03f00ffc3c0

def z890 : W := mkw 0x0bbffbbbfbcb4190 0x24ffffffffffc1c0

def z891 : W := mkw 0x07efdf7ab2efbc00 0x30ffffff3cfffc00

def z892 : W := mkw 0x107b1e2e36bc334c 0x0dff1e3f3ffc33cc

def z893 : W := mkw 0x84cfdf58a2efbc2a 0xf3dfffc0e3fffc3f

def z894 : W := mkw 0x1079042e34bc334c 0x0dff003f3cfc33cc

def z895 : W := mkw 0x04cfdf4000efbc00 0x304fefc000ffcc00

def z896 : W := mkw 0x0000208149004090 0xffb1ffc3ff0fffff

def z897 : W := mkw 0x04c6964000efbc00 0x30dfffc000fffc00

def z898 : W := mkw 0x8006921ca2722a2a 0xdb7e003ce3f23e3f

def z899 : W := mkw 0x400004440434f6dd 0xff10000000ffffff

def z900 : W := mkw 0x099dc03680db43b0 0x2efe803cc0ffc3f0

def z901 : W := mkw 0x09192037c09843b0 0x2effe03fc0ffc3f0

def z902 : W := mkw 0x503020af7d1043dd 0x0d20003f3c0003cc

def z903 : W := mkw 0x0006920c20722a08 0xdbfe923ce3f23e3f

def z904 : W := mkw 0x001da037c0da43b0 0x2effe03fc0ffc3f0

def z905 : W := mkw 0x0b9de1b7c9db43b0 0x2effe1ffc0ffc3f0

def z906 : W := mkw 0x00002099eb000000 0x00a1ffffff000000

def z907 : W := mkw 0x004f9e4000eebc00 0x30dfffc000fffc00

def z908 : W := mkw 0x032969ab79000000 0x00216dff3c000000

def z909 : W := mkw 0x8002121ca2302a2a 0xdbfe123ce3f03e3f

def z910 : W := mkw 0x8006921ca2722a2a 0xdb6e123ce3f03e3f

def z911 : W := mkw 0x8086d21ca2732a2a 0xfbfef23ce3f3fe3f

def z912 : W := mkw 0x032ffbbbfb000000 0xd2efffffff020c33

def z913 : W := mkw 0x032de9bbfb000000 0x00efedffff000000

def z914 : W := mkw 0x04c6df400067bc00 0x30deffc000f3fc00

def z915 : W := mkw 0x008fd64000efbc00 0x30dfffc000fffc00

def z916 : W := mkw 0x147b1f6e34bcbf4c 0x3dffffff3cffffcc

def z917 : W := mkw 0x048dc34000cb8c00 0x304ee3c000f3cc00

def z918 : W := mkw 0x032029bbfb000000 0x00200dffff000000

def z919 : W := mkw 0x089dc02600db43b0 0x2effe03f00ffc3f0

def z920 : W := mkw 0x04cfdf5082efbc00 0x30dfffc0c3fffc00

def z921 : W := mkw 0x14f94d6e349d974c 0x2d216dff3c0dc3cc

def z922 : W := mkw 0x14dfdf4004efbd44 0x34dfffc000fffdc0

def z923 : W := mkw 0x0994e015c0db43b0 0x2efee03cc0ffc3f0

def z924 : W := mkw 0x032ffbbbfb420000 0x00fffffffff20000

def z925 : W := mkw 0x0b2ffbbbfb0040b0 0x02efffffff000030

def z926 : W := mkw 0x59f96ce35d8dd5d5 0x24016dc31c0dc1c0

def z927 : W := mkw 0x04cfdf4000efbc00 0x20dfedc000ffc000

def z928 : W := mkw 0x4b3020bfff1043f5 0xcf20003fff0003ff

def z929 : W := mkw 0x004fdf4000acb400 0x30dfffc000fffc00

def z930 : W := mkw 0x010020b3c9000000 0x00a1ffffff000000

def z931 : W := mkw 0x04cdcf4000cf9c00 0x30dfefc000ffcc00

def z932 : W := mkw 0x032ffbbbfb000000 0x09ffffffff00320c

def z933 : W := mkw 0x1b3020bfff1043fc 0x0f20003fff0003fc

def z934 : W := mkw 0x0006921480722a20 0xdbfe923ce3f23e3f

def z935 : W := mkw 0x94621f483624bc4e 0xd1001fc03f003c0f

def z936 : W := mkw 0x0486d7400067bc00 0x30dfffc000fffc00

def z937 : W := mkw 0x000004400066bc00 0x3091ffc000fffc00

def z938 : W := mkw 0x94ffdb3eb2fb2b2a 0x004e003c00f00000

def z939 : W := mkw 0x0019002604980344 0x0dff003f3cfc03cc

def z940 : W := mkw 0x14d0044404bdb74c 0x2d10000000fdf3cc

def z941 : W := mkw 0x0bbdebb7dbdb43b0 0x2effefffdfffc3f0

def z942 : W := mkw 0x032ffbbbfb000000 0x006e1fffff000000

def z943 : W := mkw 0x0000000400100200 0xdbfe923ce3f23e3f

def z944 : W := mkw 0x107b1c2e34bc334c 0x0cff0c3f1cfc03c0

def z945 : W := mkw 0x04cdc74000efbc00 0x30dfe3c000fffc00

def z946 : W := mkw 0x0019202740984390 0x2cff603f00fdc3c0

def z947 : W := mkw 0x09996037c09943b0 0x2eff603fc0fdc3f0

def z948 : W := mkw 0x84cfdf4002efbc02 0xf0dfffc003fffc03

def z949 : W := mkw 0x03affbbbfb890000 0x20efffffff0dc000

def z950 : W := mkw 0x002fdb3ab2000000 0x00efffffff000000

def z951 : W := mkw 0x04cfdf5080efbc00 0x30fffffcc0fffc00

def z952 : W := mkw 0x04c6d74000efbc00 0x30def3c000fffc00

def z953 : W := mkw 0x032ffbbbfb202800 0x10efffffff003c00

def z954 : W := mkw 0x10790c2e349c134c 0x0dff0c3f3cfc03cc

def z955 : W := mkw 0x099de037c0db43b0 0xefffe03fe3ffc3ff

def z956 : W := mkw 0x0bbde9b7d9db43b0 0x2effffffffffc3f0

def z957 : W := mkw 0x033ffbbbfb880100 0x04efffffff0c01c0

def z958 : W := mkw 0x099de237c2db43b0 0x2effe23fc3ffc3f0

def z959 : W := mkw 0x50621c483424b44d 0xd1001c003c003c0f

def z960 : W := mkw 0x8004801ca252022a 0xdbfe923ce3f23e3f

def z961 : W := mkw 0xc000209deb1042bb 0xcb20003ce300023f

def z962 : W := mkw 0x099de237c0db4bb0 0x3effe23fc0ffcff0

def z963 : W := mkw 0x004b1c4000acb400 0x20df7dc000fdf000

def z964 : W := mkw 0x14fb5d2e34bd334c 0x0dff1c3f3cfc33cc

def z965 : W := mkw 0x0dcfdf5080efbc20 0x30dfffc000fffc00

def z966 : W := mkw 0x099de037c0db43b0 0x2e7e003fc0ffc3f0

def z967 : W := mkw 0x000920a349000000 0x00efffffff000000

def z968 : W := mkw 0x04cfdf4000efbc00 0x3affffc0c0fffe30

def z969 : W := mkw 0x0984e091c94340b0 0x2200e3c0c303c030

def z970 : W := mkw 0x90669a1cb2722a2a 0xdbfe923ce3f23e3f

def z971 : W := mkw 0x04cb5d4000adb400 0x30dfffc000fffc00

def z972 : W := mkw 0x011de037c0984390 0x2effe03fc0ffc3f0

def z973 : W := mkw 0x04c94d4000efbc00 0x20016dc000fdc000

def z974 : W := mkw 0x04cfdf4004efbc44 0xffffffc3ffffffff

def z975 : W := mkw 0x099de037c0db43b0 0x2efff23fe3ffc3f0

def z976 : W := mkw 0x019de037c0db0300 0x2cffe03fc0ffc3c0

def z977 : W := mkw 0x04cfdf4000efbc00 0xfbdfffc000fffe3f

def z978 : W := mkw 0x099de0b7c9db43b0 0x2effe3ffc3ffc3f0

def z979 : W := mkw 0x032020bbfb000000 0x00216dffff000000

def z980 : W := mkw 0x14ffdf6214efbd44 0x3dffffc33cffffcc

def z981 : W := mkw 0x032ffbbbfb004090 0x22efffffff03c030

def z982 : W := mkw 0x4000208d6d1042dd 0xcf20003fff0003ff

def z983 : W := mkw 0x0006921ca2520220 0xdbfe923ce3f23e3f

def z984 : W := mkw 0x022fdbaa3b000000 0x00efffff3f000000

def z985 : W := mkw 0x899de037c0db43ba 0xefffe03fc0ffc3ff

def z986 : W := mkw 0x533020bfff1043dd 0xcf20003fff0003ff

def z987 : W := mkw 0x002b1c2e3434324c 0x0dff1c3f3cfc33cc

def z988 : W := mkw 0x02221baa3b000000 0x00201fff3f000000

def z989 : W := mkw 0x19e6fc19f46770fc 0x2300fc00fc03f03c

def z990 : W := mkw 0x84c94d5ca29d962a 0xeb216dfce30dc23f

def z991 : W := mkw 0x107b1c6e34bcb74c 0xffffffffffffffff

def z992 : W := mkw 0x80269a1cb2722a2a 0xdbfe9e3cfff23e3f

def z993 : W := mkw 0x107b1c2e34bc334c 0x04df1c3f1cfc31c0

def z994 : W := mkw 0x5050044404bcb74d 0xdd10000000fc3fcf

def z995 : W := mkw 0x04cfdf4000efbc00 0x30ffffc0e3fffc00

def z996 : W := mkw 0x03affbbbfbcb4090 0x2effffffffffc3f0

def z997 : W := mkw 0x00cfdc4000efb400 0x30dfffc000fffc00

def z998 : W := mkw 0x04cfdd4000efb400 0x20dffdc000fff000

def z999 : W := mkw 0x05cfdf7280efbc00 0x30dffffc00fffc00

def z1000 : W := mkw 0x03affbbbfbcb0000 0x00effffffff00000

def z1001 : W := mkw 0xc890044404ffffff 0xff10000000ffffff

def z1002 : W := mkw 0x04cdcd4000cf9400 0x30dfffc000fffc00

def z1003 : W := mkw 0x007b1c2e30bc3300 0x0cff1c3f3cfc33c0

def z1004 : W := mkw 0x022b19aa39000000 0x00ef1dff3c000000

def z1005 : W := mkw 0x4b84e3d1cb43c4b1 0xf200e3c0c303cc33

def z1006 : W := mkw 0x907b1c2e34bc3b4e 0xddff1c3f3cfc3fcf

def z1007 : W := mkw 0x089d803680db43b0 0x2eff803fc0ffc3f0

def z1008 : W := mkw 0x0000200540104290 0x2effe03fc0ffc3f0

def z1009 : W := mkw 0x14cfdf4004efbc4c 0x31dfffc000fffc0c

def z1010 : W := mkw 0x107b1c2e34bc334c 0xddff1e3f3ffc3fcf

def z1011 : W := mkw 0x107b5d2e34bc334c 0x0dff7dff3cfc33cc

def z1012 : W := mkw 0x107b1c2e349c1344 0x0cff1c3f3cfc03c0

def z1013 : W := mkw 0x832ffbbbfb20280a 0x00efffffff000000

def z1014 : W := mkw 0x0890000400db43b0 0x2efe003c00ffc3f0

def z1015 : W := mkw 0x00190426049c1344 0x0cff0c3f1cfc03c0

def z1016 : W := mkw 0x10790c26149c1344 0x044f0c3f1cfc01c0

def z1017 : W := mkw 0x491020b7cd1043f5 0x0e20003fdc0003f0

def z1018 : W := mkw 0x800232096220689a 0xffb1f203e30fffff

def z1019 : W := mkw 0x400214c82d24b44d 0xd1001fc03f003c0f

def z1020 : W := mkw 0x099de0b7c9db43b0 0x2effe03fffffc3f0

def z1021 : W := mkw 0x04cfdf6200efbc00 0x30ffffff00fffc00

def z1022 : W := mkw 0x8b9de3b7cbdb4bb2 0xfeffe3ffc3ffcff3

def z1023 : W := mkw 0x0002100c2430224c 0x0dfe103f3cf033cc

def z1024 : W := mkw 0x401020a74d1043d5 0xcf20003fff0003ff

def z1025 : W := mkw 0x04c4c34000ebac00 0x3000e3c000f3cc00

def z1026 : W := mkw 0x107b1c2e34bc334c 0x1dff9e3f3cfe3fcc

def z1027 : W := mkw 0x0002308969000000 0x00efffffff000000

def z1028 : W := mkw 0x006b1c2a34ac3044 0x0dff1c3f3cfc33cc

def z1029 : W := mkw 0x008dc30000cb0000 0x20dfe3c000ffc000

def z1030 : W := mkw 0x002020ab79000000 0x00a1ffffff000000

def z1031 : W := mkw 0x0999602740994390 0x2effe03fc0ffc3f0

def z1032 : W := mkw 0x0894a015c0db43b0 0x2effe03fc0ffc3f0

def z1033 : W := mkw 0x947b1f6e36bcbf4e 0xddff1fff3ffc3fcf

def z1034 : W := mkw 0xd050044404feffff 0xff10000000ffffff

def z1035 : W := mkw 0x107b1c2e34bc334c 0xdfff1c3f3cfe3fff

def z1036 : W := mkw 0x0039082610980300 0x0cff0c3f1cfc03c0

def z1037 : W := mkw 0x032ffbb3d9000000 0x00efffffdc000000

def z1038 : W := mkw 0x94efdf4836efbc4e 0xf1dfffc03ffffc0f

def z1039 : W := mkw 0x8006921ca2722a2a 0xfbfff23ce3fffe3f

def z1040 : W := mkw 0x032ffbbbfb202008 0x01efffffff00300c

def z1041 : W := mkw 0xc304e3d1cb42ccb3 0xf200e3c0c303cc33

def z1042 : W := mkw 0x032ffbbbfb880000 0x00fffffffffc0000

def z1043 : W := mkw 0x0006901ca0722228 0xdbfe923ce3f23e3f

def z1044 : W := mkw 0x47e96de35d8dd4d5 0x24016dc31c0dc1c0

def z1045 : W := mkw 0x04cdcd4000efbc00 0x30dfedc000fffc00

def z1046 : W := mkw 0x076ffbbbfb202800 0x00efffffff000000

def z1047 : W := mkw 0x8baffbbbfb4348b2 0xf2efffffff03cc33

def z1048 : W := mkw 0x010de0b3c9000000 0x00efedffdc000000

def z1049 : W := mkw 0x0890208549db43b0 0x2eb1ffc3ffffc3f0

def z1050 : W := mkw 0x032b3bbbfb000000 0x00ef1fffff000000

def z1051 : W := mkw 0xc32020bfff1042ff 0xcf20003fff0003ff

def z1052 : W := mkw 0x099dc03680db43b0 0x2eff003f00ffc3f0

def z1053 : W := mkw 0x04cfdf4004efbc44 0x3ddfffc000ffffcc

def z1054 : W := mkw 0x032969bbfb000000 0x00a1ffffff000000

def z1055 : W := mkw 0x40002095cd1042f5 0xcf20003fff0003ff

def z1056 : W := mkw 0x8004861086461866 0xdfb19e03ff0e3fff

def z1057 : W := mkw 0x04cfdf4000efbc00 0x20df7dc000fdf000

def z1058 : W := mkw 0x107b1f2e34bc334c 0x0dff1fff3cfc33cc

def z1059 : W := mkw 0x8b3020bffb1043ba 0xcf20003fff0003ff

def z1060 : W := mkw 0x04c94d4000adb400 0x20116dc000fdf000

def z1061 : W := mkw 0x432ffbbbfb004091 0xc2efffffff000033

def z1062 : W := mkw 0x832ffbbbfb622822 0xd2fffffffff23c33

def z1063 : W := mkw 0x032debbbfb000000 0x0021efffff000000

def z1064 : W := mkw 0x000ffb99eb000000 0x00efffffff000000

def z1065 : W := mkw 0x04cfdf5080efbc20 0x32dfffc0c0fffc30

def z1066 : W := mkw 0x84cfdf58a2efbc0a 0xf1fffffce3fffc0f

def z1067 : W := mkw 0x899de037c0db4bb2 0xfeffe03fc0ffcff3

def z1068 : W := mkw 0x4dd96de34d8dd5d5 0x24016dc31c0dc1c0

def z1069 : W := mkw 0x4784e3d1cb43cc91 0xf200e3c0c303cc33

def z1070 : W := mkw 0xc00020854d1042ff 0xcf200003ff0003ff

def z1071 : W := mkw 0x54f96de35d8dd5d5 0x24016dc31c0dc1c0

def z1072 : W := mkw 0x099de0b7c9db43b0 0xffffffffffffffff

def z1073 : W := mkw 0xc91020bfef1043ff 0xcf20003fff0003ff

def z1074 : W := mkw 0x002b182a30000000 0x00efffff3c000000

def z1075 : W := mkw 0x107b182e34b8234c 0x0dfe103f3cf033cc

def z1076 : W := mkw 0x8006921ca2722a2a 0xd34e923ce3f23c3f

def z1077 : W := mkw 0x010ff2bbeb000000 0x00efffffff000000

def z1078 : W := mkw 0xd03020bfff1043ff 0xcf20003fff0003ff

def z1079 : W := mkw 0x032ffbbbfb420800 0x10efffffff020c00

def z1080 : W := mkw 0x1039002e3498034c 0x0d6e003f3cf003cc

def z1081 : W := mkw 0xc00216482624bc4f 0xd100120023003c0f

def z1082 : W := mkw 0x099dc03680db43b0 0x244e003c00fdc1c0

def z1083 : W := mkw 0x032969bbfb000000 0x00016dff1c000000

def z1084 : W := mkw 0x04efdf7ab2efbc00 0x30fffffffffffc00

def z1085 : W := mkw 0x0326fbbbfb000000 0x0020ffffff000000

def z1086 : W := mkw 0x147b1d6e34bcb74c 0x0dff1dff3cfc33cc

def z1087 : W := mkw 0x0004a091c9000000 0x00efffffff000000

def z1088 : W := mkw 0x00cfdf0000ef3000 0x20dfffc000fff000

def z1089 : W := mkw 0x8486d31ca2732a2a 0xdbfe923ce3f23e3f

def z1090 : W := mkw 0x032ffbbbfb004090 0xffffffffff0fffff

def z1091 : W := mkw 0x19fde837d0db43b0 0x2effe03fc0ffc3f0

def z1092 : W := mkw 0x010ffbb3c9000000 0x00efffffff000000

def z1093 : W := mkw 0xc00004440414d6ff 0xff100000000fffff

def z1094 : W := mkw 0x0486d3400063ac00 0x304ee3c000f3cc00

def z1095 : W := mkw 0x010de037c05242b0 0x2effe03fc0ffc3f0

def z1096 : W := mkw 0x000fdf400066bc00 0x30dfffc000fffc00

def z1097 : W := mkw 0x032ffbbbfb004090 0x0eefffffff0003f0

def z1098 : W := mkw 0x8484c35ca2538e2a 0xfb20e3fce303ce3f

def z1099 : W := mkw 0x030de3b3cb000000 0x00efffffff000000

def z1100 : W := mkw 0x107b1c2e34bc334c 0x0d6e1c3f3cf033cc

def z1101 : W := mkw 0x8006921ca2722a2a 0xdfff923fe3fe3fff

def z1102 : W := mkw 0x032ff9bbf9000000 0x00effdfffc000000

def z1103 : W := mkw 0x07effbbbfb890000 0x00efffffff000000

def z1104 : W := mkw 0x832ffbbbfb420822 0xdbffffffff023e3f

def z1105 : W := mkw 0x8004801ca2722a2a 0xdbfe803ce3f23e3f

def z1106 : W := mkw 0x84469b1ca2722a2a 0xdbfe923ce3f23e3f

def z1107 : W := mkw 0x036ffbbbfba82000 0x00effffffff00000

def z1108 : W := mkw 0x099de037c0db43b0 0xfeffe23fc3ffcff3

def z1109 : W := mkw 0x14fb1c6e34bdb74c 0x2dff1c3f3cfdf3cc

def z1110 : W := mkw 0x410de473c404d4d5 0xffffe03fc00fffff

def z1111 : W := mkw 0x1032102e3430234c 0x0d6e003f3cf003cc

def z1112 : W := mkw 0x04cfdf4000efbc00 0x30ffffc33cfffc00

def z1113 : W := mkw 0x8bbfdb3eb2fb2b2a 0x004e003c00f00000

def z1114 : W := mkw 0x00069298ab000000 0x00ee9ffcff000000

def z1115 : W := mkw 0x002b38ab79000000 0x00ef7dff3c000000

def z1116 : W := mkw 0x107b182e30b82308 0x0cff1c3f3cfc03c0

def z1117 : W := mkw 0x14efdf4834efbc4c 0x3dffffc33cffffcc

def z1118 : W := mkw 0x8006d31ca2722a2a 0xdbfef3fce3f23e3f

def z1119 : W := mkw 0x832ffbbbfb00000a 0xc1efffffff00000f

def z1120 : W := mkw 0x103b182e3430234c 0x0dff1c3f3cf033cc

def z1121 : W := mkw 0x832ffbbbfb62282a 0xd3efffffff023c3f

def z1122 : W := mkw 0x07efdf6210efbc00 0x30dfffc000fffc00

def z1123 : W := mkw 0x00048014805242b0 0x2efe803cc0ffc3f0

def z1124 : W := mkw 0x1030046e3414974c 0x3db1ffff3c0fffcc

def z1125 : W := mkw 0x032b79bbfb000000 0x00ef7dffff000000

def z1126 : W := mkw 0x0484c34000438c00 0x30dee3c000f3cc00

def z1127 : W := mkw 0x04cfdf4004efbc44 0x34dfffc31cfffdc0

def z1128 : W := mkw 0x032ffbbbfb622800 0xdbfffffffff23e3f

def z1129 : W := mkw 0x032ffbbbfb000000 0x006f6dffff000000

def z1130 : W := mkw 0x04cfdf4000efbc00 0x304effc000f3fc00

def z1131 : W := mkw 0xc4421fc82f24bc4f 0xd1001fc03f003c0f

def z1132 : W := mkw 0x04cb5d4000efbc00 0x30df7dc000fffc00

def z1133 : W := mkw 0x499de0b7c9db43b1 0xeeffe03fc3ffc3f3

def z1134 : W := mkw 0x8002101ca230222a 0xdbfe923ce3f23e3f

def z1135 : W := mkw 0x032969a359000000 0x00ef6dff1c000000

def z1136 : W := mkw 0x137b5d2e34bc334c 0x0dff1c3f3cfc33cc

def z1137 : W := mkw 0x04cfdf4000efbc00 0x3cffffc300ffffc0

def z1138 : W := mkw 0x5050044404bcf7dd 0x2d10000000fdf3cc

def z1139 : W := mkw 0x52621fc83f24b44d 0xd1001fc03f003c0f

def z1140 : W := mkw 0x0baffbbbfb430020 0x00efffffff000000

def z1141 : W := mkw 0x401924e34d8cd5d5 0x24016dc31c0dc1c0

def z1142 : W := mkw 0x099de037c0db43b0 0x2e5ee03cc0ffc3f0

def z1143 : W := mkw 0x8006921ca2722a2a 0xdb5e823cc3f23e3f

def z1144 : W := mkw 0x032ffbbbfb000000 0x0cffffffff0c03c0

def z1145 : W := mkw 0x0306f399eb000000 0x00efffffff000000

def z1146 : W := mkw 0x04cfdb4000ebac00 0x30dfe3c000ffcc00

def z1147 : W := mkw 0x04c94d4000efbc00 0x3091ffc000fffc00

def z1148 : W := mkw 0x107b1c6e34bcb74c 0x2dff7dff3cfdf3cc

def z1149 : W := mkw 0x4984e0d1c943c4b1 0x2200e1c0c003c030

def z1150 : W := mkw 0x46621fc83f24bc45 0xd1001fc03f003c0f

def z1151 : W := mkw 0x099de033c0cb4190 0x24ffe03fc0ffc1c0

def z1152 : W := mkw 0x0899202740db43b0 0x2effe03fc0ffc3f0

def z1153 : W := mkw 0xd0621ec83f24bc4f 0xd1001fc03f003c0f

def z1154 : W := mkw 0x008dc90000cb0000 0x20dfedc000ffc000

def z1155 : W := mkw 0x103b102e34b8234c 0x0dff103f3cfc33cc

def z1156 : W := mkw 0x0324e3bbfb000000 0x00a1ffffff000000

def z1157 : W := mkw 0x14fb5d6e34bdb74c 0x3dffffff3cffffcc

def z1158 : W := mkw 0x099de337c0db43b0 0x2effe3ffc0ffc3f0

def z1159 : W := mkw 0x000214400024b400 0x30dfffc000fffc00

def z1160 : W := mkw 0x0004844000469400 0x30dfffc000fffc00

def z1161 : W := mkw 0x0006921ca2302208 0xdbfe923ce3f23e3f

def z1162 : W := mkw 0x04cdcf4000efbc00 0x3011efc000fffc00

def z1163 : W := mkw 0x032fdbbabb000000 0x00cffffc3f000000

def z1164 : W := mkw 0x501004440414d7dd 0xff100000000fffff

def z1165 : W := mkw 0x03221bbabb000000 0x00001ffc3f000000

def z1166 : W := mkw 0x04c0044000efbc00 0x3010e3c000fffc00

def z1167 : W := mkw 0x0019002600980300 0x2cffe03f00ffc3c0

def z1168 : W := mkw 0x032b79ab79000000 0x00efffffff000000

def z1169 : W := mkw 0x16621fc83f24bc4c 0x11001fc03f003c0c

def z1170 : W := mkw 0x04c6df4000efbc00 0x3010ffc000fffc00

def z1171 : W := mkw 0x04efdf6a30efbc00 0x30dffffc00fffc00

def z1172 : W := mkw 0x0914a037c05243b0 0x2effe03fc0ffc3f0

def z1173 : W := mkw 0x04cfdf4004efbc44 0x31dfffc03cfffc0c

def z1174 : W := mkw 0x04cb1c4000efbc00 0x30dfffc000fffc00

def z1175 : W := mkw 0x0b3ffbbbfb004190 0x04efffffff0001c0

def z1176 : W := mkw 0x004b1c0c24bc324c 0x0dff1c3f3cfc33cc

def z1177 : W := mkw 0x04469f400066bc00 0x30dfffc000fffc00

def z1178 : W := mkw 0x1030002e3410034c 0x0dfe003f3cf003cc

def z1179 : W := mkw 0x107b1e2e34bc3b4c 0x1dff1e3f3cfc3fcc

def z1180 : W := mkw 0x002ffbab79000000 0x00efffffff000000

def z1181 : W := mkw 0x907b1e2e36bc3b4e 0x0dff1c3f3cfc33cc

def z1182 : W := mkw 0x10fb5c2e34bd334c 0x2dff7c3f3cfdf3cc

def z1183 : W := mkw 0x04cfdf4000efbc00 0x39ffffc020fffe0c

def z1184 : W := mkw 0x899de237c2db4bb2 0xfffff23fe3ffffff

def z1185 : W := mkw 0x03223bbbfb000000 0x00a1ffffff000000

def z1186 : W := mkw 0x10621c483424b44c 0x11001fc03c003c0c

def z1187 : W := mkw 0x001b142e24bc334c 0x0dff1c3f3cfc33cc

def z1188 : W := mkw 0x032b79ab79000000 0x004f6dff1c000000

def z1189 : W := mkw 0x4006b2814d6268d5 0xdffe9203fff23fff

def z1190 : W := mkw 0x0019002600980300 0x0cff1c3f3cfc03c0

def z1191 : W := mkw 0x832ffbbbfb000802 0xd0efffffff000c03

def z1192 : W := mkw 0x84cfdf5082efbc22 0xfbffffc0e3fffe3f

def z1193 : W := mkw 0x10721c2e3434334c 0x0dfe1c3f3cf033cc

def z1194 : W := mkw 0x032fdb3ab2000000 0x00efffff3c000000

def z1195 : W := mkw 0x8004821482520a22 0xdbfe923ce3f23e3f

def z1196 : W := mkw 0x099de037c0db43b0 0x2ffff03fe0fff3fc

def z1197 : W := mkw 0x022b1baa3b000000 0x004e1ffc3f000000

def z1198 : W := mkw 0x018de033c0cb4090 0x2effe03fc0ffc3f0

def z1199 : W := mkw 0x10790c2614bc334c 0x0dff0c3f1cfc33cc

def z1200 : W := mkw 0x032ffbbbfb000000 0x10ffffffff023c00

def z1201 : W := mkw 0x008dc04000cb8400 0x30dfe3c000ffcc00

def z1202 : W := mkw 0x09bde837d0db43b0 0x2effec3fdcffc3f0

def z1203 : W := mkw 0x0039002e30980300 0x0cff003f3cfc03c0

def z1204 : W := mkw 0x147b1c6e34bcbf4c 0x1dff1c3f3cfc3fcc

def z1205 : W := mkw 0x04c94d4000cf9400 0x20116dc000ffc000

def z1206 : W := mkw 0x0999602740db43b0 0x2eff603f00ffc3f0

def z1207 : W := mkw 0x04cfdf58a2efbc00 0xfbfffffce3fffe3f

def z1208 : W := mkw 0x0999602740994390 0x244f603f00fdc1c0

def z1209 : W := mkw 0x00069218a2622800 0xdbfe923ce3f23e3f

def z1210 : W := mkw 0x0b9de3b7cbdb43b0 0x2effffffffffc3f0

def z1211 : W := mkw 0x04cfdb4000ebac00 0x204e61c000f1c000

def z1212 : W := mkw 0x107b1c2e34bc334c 0x04ef1c3f3cfc01c0

def z1213 : W := mkw 0x1cd0044404fffffc 0x3f10000000fffffc

def z1214 : W := mkw 0x0bbde937d0db43b0 0x2effe03fc0ffc3f0

def z1215 : W := mkw 0x008fdb0000eb2800 0x30dfffc000fffc00

def z1216 : W := mkw 0x032ffbbbfb004090 0x24efffffff0dc1c0

def z1217 : W := mkw 0x103b182e3498034c 0x0dff1c3f3cfc03cc

def z1218 : W := mkw 0x1052140c24bc334c 0x0dff1c3f3cfc33cc

def z1219 : W := mkw 0x8006921ca2722a2a 0xdbfffffce3f23e3f

def z1220 : W := mkw 0x0baffbbbfbcb40b0 0x22ffffffffffc030

def z1221 : W := mkw 0x04c0044000efbc00 0x30116dc000fffc00

def z1222 : W := mkw 0x022b3bab7b000000 0x00efffffff000000

def z1223 : W := mkw 0x84cfdf5082efbc22 0x30dfffc000fffc00

def z1224 : W := mkw 0x0baffbbbfb4340b0 0x2effffffff0fc3f0

def z1225 : W := mkw 0x04cfdf4000efbc00 0x20cfffc000fdc000

def z1226 : W := mkw 0x032ffbbbfb000000 0xcbefffffff00023f

def z1227 : W := mkw 0x04cfdf4820efbc08 0x31dfffc020fffc0c

def z1228 : W := mkw 0x14ffdf6210efbd00 0x30dfffc000fffc00

def z1229 : W := mkw 0x137ffbbbfb880100 0x00efffffff000000

def z1230 : W := mkw 0x0994a037c0db43b0 0x2efe803fc0ffc3f0

def z1231 : W := mkw 0x1072142e34bc334c 0x0dfe103f3cfc33cc

def z1232 : W := mkw 0x94d0044404ffbf6e 0xff10000000ffffff

def z1233 : W := mkw 0x0bbffbbbfb890100 0x00efffffff000000

def z1234 : W := mkw 0xc4c0044404fffeff 0xff10000000ffffff

def z1235 : W := mkw 0x1039002614980344 0x0cff003f1cfc03c0

def z1236 : W := mkw 0x4bb96de35d8dd5d5 0x24016dc31c0dc1c0

def z1237 : W := mkw 0x032ffbbbfb000000 0xd1efffffff003c0f

def z1238 : W := mkw 0x04cfdb4000ebac00 0x30def3c000f3fc00

def z1239 : W := mkw 0x032ffbbbfb000000 0x00ef7dff3c000000

def z1240 : W := mkw 0x0b84e091cb4340b0 0x2200e000c303c030

def z1241 : W := mkw 0x107b182e34b8234c 0x0def1c3f3cf003cc

def z1242 : W := mkw 0x107b1c2e34bc334c 0x0d5f0c3f1cfc33cc

def z1243 : W := mkw 0x899de237c2db4bb2 0x2effe03fc0ffc3f0

def z1244 : W := mkw 0x04cdc44000efbc00 0x30dfffc000fffc00

def z1245 : W := mkw 0x04cfdf4000efbc00 0x305ee3c000fffc00

def z1246 : W := mkw 0x1039042e349c134c 0x0dff1c3f3cfc33cc

def z1247 : W := mkw 0x032969b3d9000000 0x00216dffdc000000

def z1248 : W := mkw 0x032de9b3d9000000 0x004f6dff1c000000

def z1249 : W := mkw 0x84cfdf4822efbc0a 0xfbffffc0e3fffe3f

def z1250 : W := mkw 0x04cb5f4000efbc00 0x30117fc000fffc00

def z1251 : W := mkw 0x107b1c2614bc3344 0x0cff1c3f1cfc33c0

def z1252 : W := mkw 0x0894801480db43b0 0x2e5e003c00ffc3f0

def z1253 : W := mkw 0x8004801480722a2a 0xdbfe923ce3f23e3f

def z1254 : W := mkw 0x491020b7c91043b1 0xce20003fc30003f3

def z1255 : W := mkw 0x84cfdf4000efbc0a 0xf1dfffc000fffc0f

def z1256 : W := mkw 0x032ffbbbfb622800 0x00effffffff00000

def z1257 : W := mkw 0x002fbabbfb000000 0x00efffffff000000

def z1258 : W := mkw 0x907b1c2e34bc336e 0xcfff1c3f3cfc33ff

def z1259 : W := mkw 0x04efdf4830efbc00 0x30dfffc03cfffc00

def z1260 : W := mkw 0x481004440414d7f5 0xff100000000fffff

def z1261 : W := mkw 0x10790c26149c1344 0x0dff1c3f3cfc33cc

def z1262 : W := mkw 0x002b18aa39000000 0x00ef1fff3f000000

def z1263 : W := mkw 0x032ffbbbfb420020 0x02efffffff020030

def z1264 : W := mkw 0x8002101ca2722a2a 0xdbfe103ce3f23e3f

def z1265 : W := mkw 0x032b7bbbfb000000 0x00217fffff000000

def z1266 : W := mkw 0x82269b1cb2722a2a 0xdbfe923ce3f23e3f

def z1267 : W := mkw 0x032ffbbbfb000000 0x004f7fff3f000000

def z1268 : W := mkw 0x04cfdb0000eb2800 0x20dfffc000ffc000

def z1269 : W := mkw 0x032ffbab79000000 0x00efffff3c000000

def z1270 : W := mkw 0xc984e2d1cb43ccb3 0xf200e3c0c303cc33

def z1271 : W := mkw 0x84cfdf4822efbc0a 0x30dfffc000fffc00

def z1272 : W := mkw 0x04c0454000efbc00 0x301061c000fffc00

def z1273 : W := mkw 0x089dc01480db43b0 0x2effe03cc0ffc3f0

def z1274 : W := mkw 0x127b1f2e36bc334c 0x0dff1c3f3cfc33cc

def z1275 : W := mkw 0x099de037c0db43b0 0x2effffffc0ffc3f0

def z1276 : W := mkw 0x1032142e3434334c 0x0dff1c3f3cfc33cc

def z1277 : W := mkw 0x032fdbbabb000000 0x004e0dfc1c000000

def z1278 : W := mkw 0x09992037c0db43b0 0x2eff003fc0ffc3f0

def z1279 : W := mkw 0x099de037c0994390 0x2cffe03fc0fdc3c0

def z1280 : W := mkw 0x14efdf4014efbc44 0x30dfffc01cfffc00

def z1281 : W := mkw 0x107b1c2a34ac3144 0x04ff1c3f3cfc31c0

def z1282 : W := mkw 0x0b9de0b7cbdb43b0 0x2effe03fc3ffc3f0

def z1283 : W := mkw 0x50621cc83d24b44d 0x01001dc03c00300c

def z1284 : W := mkw 0x107b1c2e34bc334c 0x0d7e003f3cfc33cc

def z1285 : W := mkw 0x8306d31ca2722a2a 0xdbfe923ce3f23e3f

def z1286 : W := mkw 0x8000208549722a2a 0xdbb1ffc3fff23e3f

def z1287 : W := mkw 0x032ffbbbfb000000 0x004efffcff000000

def z1288 : W := mkw 0x8004821482722a2a 0xdbfe823cc3f23e3f

def z1289 : W := mkw 0x0ddde937c0db43b0 0x2effe03fc0ffc3f0

def z1290 : W := mkw 0x14ffdf6a34efbd4c 0x35dfffc33cfffdcc

def z1291 : W := mkw 0x8006921ca2722a2a 0xdbff9e3ffff23e3f

def z1292 : W := mkw 0x099de037c0db43b0 0x2e5f603f00ffc3f0

def z1293 : W := mkw 0x8000045ca214962a 0xfbb1fffce30ffe3f

def z1294 : W := mkw 0x04cfdf4000efbc00 0x305f6dc000fffc00

def z1295 : W := mkw 0x022f9bbabb000000 0x00ef9fffff000000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z4,z5,z6]),(0,[z8,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z9,z4,z5,z10])],[(0,[z11,z1,z2,z12,z4,z5,z6]),(0,[z1,z13,z3,z4,z5,z14,z6]),(0,[z15,z1,z2,z4,z16,z5,z6]),(0,[z1,z2,z3,z4,z17,z5,z6]),(0,[z1,z2,z18,z4,z5,z19,z6])],[(0,[z1,z2,z3,z4,z5,z20,z6]),(0,[z21,z2,z3,z4,z5,z22,z6]),(0,[z1,z2,z3,z4,z5,z6,z23]),(0,[z1,z3,z4,z5,z14,z6,z24]),(0,[z25,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z26]),(0,[z1,z2,z3,z5,z10,z6,z27])],[(0,[z28,z2,z3,z29,z4,z5,z6]),(0,[z1,z2,z3,z4,z30,z5,z6]),(0,[z1,z2,z3,z4,z31,z5,z6]),(0,[z11,z2,z3,z4,z5,z22,z6]),(0,[z15,z32,z1,z2,z4,z5,z6]),(0,[z33,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z34]),(1,[z35,z1,z2,z3,z36,z6]),(0,[z1,z2,z3,z4,z5,z6,z37])],[(0,[z28,z32,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z38,z6]),(0,[z39,z1,z2,z3,z4,z5,z6])],[(0,[z40,z2,z3,z4,z5,z6,z41]),(0,[z1,z2,z42,z3,z4,z5,z6])],[(0,[z43,z1,z44,z3,z4,z5,z6]),(0,[z21,z45,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z46,z6]),(0,[z47,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z48,z5,z6]),(0,[z1,z49,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z50,z6,z51])],[(0,[z1,z2,z3,z4,z52,z5,z6]),(0,[z11,z45,z2,z3,z4,z5,z6]),(0,[z53,z1,z2,z3,z4,z5,z6]),(0,[z1,z54,z2,z3,z4,z5,z6]),(0,[z35,z1,z2,z3,z4,z36,z6])]],
   [[(0,[z1,z2,z55,z3,z4,z5,z6]),(0,[z56,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z57,z6]),(0,[z58,z59,z2,z3,z4,z5,z6]),(0,[z60,z1,z2,z3,z4,z5,z6])],[(0,[z21,z1,z2,z61,z4,z5,z6]),(0,[z62,z1,z2,z3,z4,z5,z6]),(0,[z1,z63,z3,z4,z64,z5,z6])],[(0,[z28,z65,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z66,z6]),(0,[z1,z2,z3,z4,z67,z5,z6]),(0,[z32,z68,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z19,z6]),(1,[z69,z1,z2,z3,z4,z5]),(0,[z69,z1,z2,z3,z4,z5,z6]),(0,[z70,z1,z2,z3,z4,z5,z6])],[(0,[z71,z1,z2,z3,z4,z5,z6]),(0,[z72,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z73]),(0,[z1,z74,z3,z75,z4,z5,z6]),(0,[z15,z1,z2,z4,z76,z5,z6]),(0,[z1,z2,z77,z3,z4,z5,z6]),(1,[z8,z1,z3,z4,z5,z6])],[(0,[z78,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z79])],[(0,[z1,z2,z3,z80,z4,z5,z6]),(0,[z1,z81,z3,z4,z82,z5,z6]),(1,[z1,z83,z3,z4,z5,z6]),(0,[z1,z3,z4,z82,z5,z84,z6]),(0,[z1,z85,z2,z3,z4,z5,z6]),(1,[z1,z2,z86,z4,z5,z6])],[(0,[z1,z2,z3,z29,z4,z5,z6]),(0,[z87,z1,z2,z3,z4,z5,z6]),(0,[z15,z1,z2,z3,z16,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z88])]],
   [[(0,[z65,z2,z3,z61,z4,z5,z6]),(0,[z89,z1,z2,z3,z61,z5,z6]),(0,[z90,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z91,z3,z82,z5,z6]),(0,[z1,z2,z3,z4,z5,z92,z6]),(1,[z1,z85,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z93,z6]),(0,[z1,z3,z4,z5,z19,z6,z94]),(0,[z35,z95,z1,z2,z3,z5,z6])],[(0,[z21,z2,z3,z4,z5,z46,z6]),(0,[z1,z2,z3,z96,z4,z5,z6]),(0,[z1,z2,z3,z97,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z98,z6]),(0,[z1,z2,z99,z3,z4,z5,z6]),(0,[z11,z2,z3,z4,z5,z46,z6]),(0,[z58,z1,z3,z4,z82,z5,z6]),(0,[z1,z2,z3,z4,z5,z100,z6]),(0,[z1,z101,z2,z3,z4,z5,z6]),(0,[z102,z1,z2,z103,z4,z5,z6]),(0,[z104,z1,z2,z3,z4,z5,z6]),(0,[z105,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z106,z3,z4,z5,z6])],[(0,[z107,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z22,z6,z41]),(0,[z1,z2,z18,z108,z4,z5,z6]),(0,[z102,z1,z2,z3,z4,z76,z6])],[(0,[z1,z2,z3,z4,z5,z109,z6]),(0,[z110,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z111,z5,z6]),(0,[z58,z1,z2,z3,z4,z5,z14]),(0,[z112,z1,z2,z3,z4,z5,z6])],[(0,[z1,z113,z2,z3,z4,z5,z6]),(0,[z45,z2,z3,z61,z4,z5,z6]),(0,[z1,z2,z114,z3,z4,z5,z6]),(0,[z1,z2,z115,z3,z4,z5,z6]),(0,[z1,z2,z116,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z117,z6]),(0,[z2,z91,z3,z118,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z119,z6])],[(0,[z120,z1,z81,z3,z4,z5,z6]),(0,[z121,z2,z3,z61,z4,z5,z6]),(0,[z1,z2,z3,z4,z122,z5,z6]),(0,[z1,z2,z18,z103,z4,z5,z6]),(0,[z123,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z124,z5,z6]),(1,[z1,z125,z3,z4,z5,z6]),(0,[z1,z2,z3,z126,z4,z5,z6]),(0,[z1,z2,z3,z75,z5,z36,z6]),(0,[z1,z127,z2,z3,z4,z5,z6]),(0,[z1,z2,z128,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z129,z4,z5,z6]),(0,[z1,z2,z125,z3,z4,z5,z6]),(0,[z130,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z131,z6]),(0,[z1,z2,z3,z4,z5,z132,z6]),(1,[z43,z1,z3,z4,z84,z6]),(0,[z133,z1,z2,z3,z4,z5,z6]),(1,[z1,z3,z4,z5,z6,z134]),(0,[z135,z1,z2,z3,z5,z6,z51])],[(1,[z120,z81,z3,z4,z5,z6]),(0,[z21,z2,z3,z29,z4,z5,z6]),(0,[z1,z2,z3,z4,z136,z5,z6]),(0,[z1,z137,z2,z3,z138,z5,z6]),(0,[z1,z3,z9,z4,z139,z5,z6])],[(0,[z11,z2,z3,z29,z4,z5,z6]),(0,[z140,z1,z2,z3,z4,z5,z19]),(0,[z35,z1,z2,z3,z5,z36,z6])],[(0,[z1,z2,z3,z4,z5,z141,z6]),(0,[z1,z2,z3,z4,z5,z6,z142]),(0,[z65,z2,z3,z4,z5,z6,z41]),(0,[z2,z3,z4,z143,z5,z22,z6]),(0,[z144,z140,z1,z2,z3,z4,z5]),(0,[z95,z1,z2,z3,z48,z5,z6])],[(0,[z1,z2,z3,z145,z4,z5,z6]),(0,[z146,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z147,z6])],[(0,[z148,z1,z2,z3,z4,z5,z6]),(0,[z40,z2,z3,z4,z143,z5,z6]),(0,[z1,z2,z3,z9,z5,z10,z6]),(1,[z1,z149,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z150,z5,z6]),(1,[z1,z3,z151,z4,z5,z6]),(0,[z1,z2,z61,z4,z5,z152,z6]),(0,[z1,z2,z3,z4,z5,z6,z6]),(0,[z1,z153,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z84,z6]),(0,[z154,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z9,z4,z5,z6])],[(0,[z155,z1,z2,z3,z4,z5,z6]),(0,[z45,z2,z3,z4,z5,z6,z41]),(1,[z1,z2,z3,z156,z5,z6]),(0,[z43,z1,z2,z3,z4,z84,z6]),(0,[z157,z2,z91,z3,z4,z5,z6]),(0,[z144,z1,z2,z3,z4,z5,z51]),(0,[z1,z2,z158,z3,z4,z5,z6])],[(0,[z1,z2,z3,z159,z4,z5,z6]),(0,[z160,z1,z3,z61,z4,z5,z6]),(0,[z161,z1,z2,z3,z4,z5,z6]),(0,[z1,z13,z2,z3,z82,z5,z6]),(0,[z1,z2,z3,z4,z5,z162,z6]),(0,[z1,z163,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z164,z6]),(0,[z1,z2,z165,z3,z4,z5,z6]),(0,[z166,z2,z3,z4,z5,z36,z6])],[(0,[z167,z1,z2,z3,z4,z5,z6]),(0,[z15,z1,z137,z2,z4,z5,z6]),(1,[z87,z1,z2,z4,z5,z6]),(0,[z168,z1,z2,z3,z4,z5,z6])],[(0,[z120,z81,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z24]),(0,[z144,z1,z2,z169,z4,z5,z6]),(0,[z144,z1,z2,z3,z170,z5,z6])],[(1,[z15,z1,z2,z16,z5,z6])],[(0,[z2,z3,z61,z4,z5,z22,z6]),(0,[z1,z171,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z172,z6]),(0,[z173,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z174,z5,z6])]],
   [[(0,[z65,z175,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z176,z5,z6])],[(0,[z45,z1,z83,z3,z4,z5,z6]),(1,[z1,z3,z4,z139,z5,z6])],[(0,[z1,z2,z3,z4,z177,z5,z6]),(0,[z1,z2,z3,z9,z4,z178,z5])],[(0,[z179,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z143,z5,z46,z6]),(0,[z40,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z12,z4,z5,z6]),(0,[z32,z1,z74,z3,z4,z5,z6]),(0,[z180,z1,z2,z3,z4,z5,z6]),(0,[z181,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z182,z4,z5,z6]),(1,[z183,z2,z3,z4,z5,z6])],[(0,[z120,z2,z3,z61,z4,z5,z6]),(0,[z1,z2,z3,z4,z184,z5,z6]),(0,[z1,z2,z3,z4,z5,z185,z6]),(0,[z1,z186,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z169,z4,z5,z6]),(1,[z187,z2,z3,z4,z5,z6])],[(1,[z28,z44,z3,z4,z5,z6]),(0,[z1,z188,z2,z3,z4,z5,z6]),(0,[z1,z189,z2,z3,z4,z5,z6])],[(0,[z144,z1,z2,z3,z4,z178,z6])]],
   [[(0,[z190,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z191,z4,z5,z6]),(0,[z95,z1,z2,z3,z82,z5,z6]),(0,[z1,z2,z3,z192,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z193])],[(0,[z194,z1,z2,z3,z4,z5,z6]),(0,[z140,z1,z2,z4,z5,z6,z195])],[(0,[z2,z3,z29,z4,z5,z6,z41]),(0,[z1,z2,z196,z3,z4,z5,z6]),(0,[z1,z74,z63,z3,z4,z5,z6])],[(0,[z1,z2,z197,z4,z5,z152,z6]),(0,[z198,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z199,z5,z6]),(0,[z1,z2,z3,z4,z16,z5,z6]),(0,[z1,z2,z103,z4,z5,z6,z195]),(0,[z1,z2,z3,z4,z200,z5,z6])],[(0,[z1,z2,z201,z3,z4,z5,z6]),(0,[z95,z1,z2,z3,z4,z5,z27])],[(0,[z1,z2,z3,z61,z4,z5,z6]),(0,[z1,z2,z3,z202,z4,z5,z6]),(0,[z15,z1,z2,z3,z75,z5,z6]),(1,[z186,z2,z3,z4,z5,z6])],[(0,[z2,z44,z3,z4,z5,z6,z41]),(0,[z65,z2,z3,z4,z143,z5,z6]),(0,[z1,z203,z2,z3,z4,z5,z6]),(0,[z1,z2,z204,z3,z4,z5,z6]),(0,[z32,z1,z2,z3,z4,z5,z6]),(0,[z1,z205,z2,z3,z4,z5,z6]),(0,[z140,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z206,z3,z4,z5,z6]),(0,[z32,z71,z2,z3,z4,z5,z6]),(0,[z207,z1,z3,z4,z64,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z208]),(1,[z166,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z209,z6])]],
   [[(0,[z210,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z211,z5,z6]),(0,[z212,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z213,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z214]),(0,[z215,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z216]),(0,[z1,z3,z75,z4,z82,z5,z6]),(0,[z1,z2,z3,z217,z4,z5,z6])],[(0,[z1,z218,z2,z3,z4,z5,z6]),(0,[z1,z74,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z219]),(1,[z144,z1,z2,z3,z4,z51])],[(0,[z1,z2,z3,z4,z220,z5,z6]),(0,[z221,z1,z2,z3,z4,z5,z6]),(0,[z45,z2,z3,z4,z143,z5,z6]),(0,[z1,z127,z3,z4,z82,z5,z6]),(0,[z1,z13,z127,z3,z4,z5,z6]),(0,[z1,z2,z3,z222,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z223,z6]),(0,[z140,z1,z2,z18,z4,z5,z6]),(1,[z224,z1,z3,z4,z5,z6])],[(0,[z225,z2,z44,z3,z4,z5,z6]),(0,[z121,z2,z3,z4,z143,z5,z6]),(0,[z1,z68,z2,z3,z4,z5,z6]),(0,[z226,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z227,z6]),(0,[z1,z2,z3,z4,z5,z6,z228]),(0,[z1,z2,z3,z48,z5,z36,z6])],[(0,[z1,z2,z3,z4,z5,z6,z229]),(0,[z230,z1,z2,z3,z4,z5,z6]),(0,[z65,z1,z231,z3,z4,z5,z6]),(1,[z1,z2,z232,z4,z5,z6]),(1,[z45,z2,z3,z4,z143,z6]),(0,[z43,z1,z2,z3,z233,z5,z6]),(0,[z1,z234,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z36,z6,z27])],[(0,[z235,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z236,z4,z5,z6]),(0,[z1,z2,z3,z4,z76,z5,z6])],[(0,[z2,z3,z61,z29,z4,z5,z6]),(0,[z1,z2,z3,z4,z237,z5,z6]),(0,[z2,z3,z4,z5,z46,z6,z41]),(0,[z1,z74,z2,z3,z4,z5,z24]),(0,[z238,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z91,z3,z48,z5,z6]),(0,[z1,z2,z3,z4,z5,z239,z6]),(0,[z1,z2,z3,z9,z240,z5,z6])]],
   [[(0,[z241,z1,z2,z3,z4,z5,z6]),(0,[z1,z242,z2,z3,z4,z5,z6]),(0,[z140,z1,z2,z3,z4,z178,z5]),(0,[z1,z2,z3,z4,z5,z243,z6]),(1,[z1,z244,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z41]),(0,[z245,z1,z2,z3,z4,z5,z6]),(1,[z246,z2,z3,z4,z5,z6]),(0,[z247,z1,z2,z3,z4,z5,z6])],[(0,[z65,z1,z2,z3,z4,z5,z6]),(0,[z102,z1,z2,z3,z4,z152,z6]),(0,[z1,z2,z3,z4,z5,z6,z248])],[(0,[z32,z1,z137,z3,z4,z5,z6])],[(0,[z249,z1,z2,z3,z4,z5,z6]),(1,[z68,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z64,z5,z6]),(0,[z1,z2,z3,z4,z250,z5,z6]),(0,[z251,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z5,z6,z252])],[(0,[z1,z2,z253,z3,z4,z5,z6]),(1,[z234,z2,z3,z4,z5,z6]),(1,[z157,z2,z3,z4,z5,z6])],[(0,[z2,z197,z3,z61,z4,z5,z6]),(0,[z175,z1,z2,z232,z4,z5,z6]),(0,[z254,z1,z2,z3,z4,z5,z6]),(0,[z144,z1,z149,z3,z4,z5,z6])],[(0,[z1,z2,z255,z3,z4,z5,z6]),(0,[z15,z1,z2,z3,z5,z6,z27]),(0,[z1,z2,z3,z256,z4,z5,z6]),(0,[z1,z257,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z258])]],
   [[(0,[z259,z1,z2,z3,z4,z5,z6]),(0,[z87,z1,z2,z4,z82,z5,z6]),(0,[z1,z13,z3,z4,z5,z84,z6]),(0,[z43,z1,z127,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z178,z5,z51])],[(0,[z1,z2,z103,z61,z4,z5,z6]),(0,[z1,z3,z4,z64,z5,z14,z6]),(0,[z1,z2,z3,z4,z5,z260,z6]),(0,[z1,z2,z3,z4,z5,z261,z6]),(0,[z1,z2,z3,z4,z176,z5,z6])],[(0,[z1,z2,z3,z262,z4,z5,z6]),(0,[z1,z2,z3,z263,z4,z5,z6]),(1,[z1,z264,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z265,z6]),(0,[z1,z2,z3,z266,z4,z5,z6]),(0,[z1,z267,z2,z3,z4,z5,z6])],[(0,[z1,z268,z2,z3,z4,z5,z6])],[(0,[z2,z3,z29,z4,z143,z5,z6]),(0,[z40,z1,z2,z3,z4,z5,z41]),(0,[z269,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z18,z4,z5,z152,z6]),(0,[z270,z1,z2,z3,z5,z152,z6]),(0,[z1,z2,z3,z4,z271,z5,z6])],[(0,[z1,z2,z3,z4,z5,z272,z6]),(0,[z273,z1,z2,z3,z4,z5,z6])],[(0,[z274,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z275,z6])],[(0,[z1,z13,z81,z3,z4,z5,z6]),(0,[z276,z1,z2,z3,z4,z5,z6]),(0,[z144,z1,z2,z3,z176,z5,z6])]],
   [[(0,[z2,z44,z3,z4,z143,z5,z6]),(0,[z1,z2,z3,z4,z5,z277,z6]),(0,[z1,z127,z2,z3,z4,z84,z6]),(0,[z1,z2,z18,z3,z4,z5,z195]),(0,[z144,z1,z278,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z279,z6]),(0,[z1,z2,z4,z280,z82,z5,z6]),(0,[z1,z2,z281,z3,z4,z5,z6]),(0,[z43,z1,z3,z4,z5,z14,z6]),(0,[z1,z2,z3,z4,z282,z5,z6])],[(0,[z1,z2,z83,z3,z4,z5,z6]),(0,[z1,z2,z283,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z284]),(0,[z102,z1,z2,z108,z4,z5,z6]),(0,[z1,z149,z2,z3,z4,z5,z6])],[(0,[z28,z1,z63,z3,z4,z5,z6]),(0,[z285,z1,z2,z3,z4,z5,z6]),(0,[z286,z1,z2,z3,z4,z5,z6]),(0,[z287,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z288,z6]),(0,[z1,z2,z3,z4,z289,z5,z6]),(0,[z1,z2,z3,z4,z5,z290,z6]),(0,[z291,z1,z2,z4,z5,z36,z6])],[(0,[z1,z2,z3,z4,z5,z292,z6]),(0,[z1,z2,z3,z4,z293,z5,z6]),(0,[z43,z1,z3,z4,z5,z84,z6]),(0,[z1,z2,z294,z3,z4,z5,z6]),(0,[z1,z2,z108,z4,z5,z6,z195]),(0,[z1,z2,z3,z4,z295,z5,z6]),(0,[z2,z3,z4,z5,z10,z6,z296])],[(0,[z1,z2,z3,z4,z5,z297,z6]),(0,[z127,z2,z294,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z298])],[(0,[z299,z1,z2,z3,z4,z5,z6]),(0,[z300,z1,z2,z3,z4,z5,z6]),(0,[z1,z301,z2,z3,z4,z5,z6]),(0,[z65,z1,z2,z3,z29,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z302]),(1,[z1,z2,z4,z280,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z303]),(0,[z1,z2,z3,z4,z5,z304,z6]),(0,[z1,z74,z127,z3,z4,z5,z6])]],
   [[(0,[z1,z74,z44,z3,z4,z5,z6]),(0,[z305,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z306,z6])],[(0,[z207,z1,z74,z3,z4,z5,z6]),(1,[z1,z307,z3,z4,z5,z6]),(0,[z308,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z309,z4,z5,z6]),(0,[z32,z1,z3,z4,z82,z5,z6]),(0,[z1,z2,z3,z310,z4,z5,z6]),(1,[z270,z1,z2,z3,z5,z6])],[(0,[z28,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z311,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z143,z5,z6]),(1,[z1,z2,z312,z4,z5,z6]),(0,[z225,z1,z2,z3,z4,z5,z46])],[(0,[z43,z1,z81,z3,z4,z5,z6]),(0,[z1,z81,z3,z4,z5,z6,z24]),(0,[z313,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z314,z4,z5,z6]),(0,[z315,z1,z2,z3,z4,z5,z6]),(0,[z144,z186,z2,z3,z4,z5,z6])],[(0,[z65,z1,z2,z91,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z316]),(1,[z2,z294,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z317,z6]),(0,[z318,z1,z2,z3,z4,z5,z6]),(0,[z144,z319,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z134])],[(0,[z1,z320,z2,z3,z4,z5,z6]),(0,[z140,z1,z2,z197,z4,z5,z6]),(0,[z1,z2,z3,z4,z321,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z322]),(0,[z1,z137,z2,z108,z4,z5,z6]),(0,[z323,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z324])],[(0,[z81,z2,z44,z3,z4,z5,z6]),(0,[z1,z137,z2,z63,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z325,z6]),(0,[z58,z1,z3,z4,z5,z6,z24]),(0,[z1,z74,z2,z3,z4,z5,z14]),(0,[z1,z74,z3,z4,z5,z14,z6]),(0,[z1,z2,z3,z108,z4,z5,z6]),(0,[z1,z2,z3,z326,z4,z5,z6])],[(0,[z1,z2,z327,z3,z4,z5,z6]),(0,[z1,z2,z3,z156,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z328,z6])],[(0,[z1,z2,z329,z3,z4,z5,z6]),(0,[z225,z2,z3,z4,z5,z22,z6]),(0,[z1,z2,z330,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z331]),(0,[z1,z2,z3,z4,z178,z5,z50])],[(0,[z175,z2,z3,z29,z4,z5,z6]),(0,[z1,z2,z3,z332,z4,z5,z6]),(0,[z207,z1,z2,z3,z4,z5,z6]),(1,[z207,z1,z3,z82,z5,z6]),(0,[z1,z2,z3,z4,z5,z333,z6]),(1,[z1,z3,z4,z5,z334,z6]),(0,[z1,z2,z3,z335,z4,z5,z6])],[(0,[z1,z2,z3,z151,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z336]),(0,[z1,z2,z3,z4,z337,z5,z6]),(0,[z338,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z334,z6]),(0,[z339,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z340])],[(0,[z341,z1,z2,z3,z4,z5,z6]),(0,[z121,z2,z3,z4,z5,z6,z41]),(0,[z65,z1,z2,z3,z342,z5,z6]),(0,[z11,z65,z2,z3,z4,z5,z6]),(0,[z343,z1,z2,z3,z4,z5,z6]),(0,[z45,z1,z264,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z344]),(0,[z1,z2,z3,z4,z5,z345,z6]),(0,[z1,z2,z3,z4,z346,z5,z6]),(1,[z133,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z36,z6]),(0,[z1,z2,z3,z4,z5,z6,z252])],[(0,[z225,z45,z2,z3,z4,z5,z6]),(0,[z1,z2,z347,z3,z4,z5,z6]),(1,[z1,z2,z348,z4,z5,z6]),(0,[z349,z1,z2,z3,z4,z5,z6]),(0,[z1,z350,z2,z3,z4,z5,z6]),(0,[z351,z1,z2,z3,z4,z5,z152])],[(0,[z1,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z352,z4,z5,z6]),(0,[z353,z1,z2,z3,z4,z5,z6]),(0,[z15,z1,z2,z4,z5,z6,z195])]],
   [[(0,[z15,z1,z2,z3,z9,z5,z6]),(0,[z166,z1,z2,z3,z4,z5,z6])],[(0,[z58,z1,z13,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z354,z6]),(0,[z1,z2,z3,z4,z5,z355,z6])],[(1,[z175,z2,z3,z29,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z356]),(0,[z102,z140,z1,z2,z4,z5,z6])],[(0,[z1,z2,z3,z357,z4,z5,z6]),(0,[z358,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z359,z6]),(0,[z1,z2,z3,z9,z4,z5,z27]),(0,[z1,z2,z3,z4,z5,z6,z27])],[(0,[z360,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z232,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z361]),(0,[z1,z2,z3,z4,z362,z5,z6]),(0,[z1,z2,z363,z3,z4,z5,z6]),(0,[z1,z364,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z82,z5,z36,z6]),(0,[z15,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z91,z3,z16,z5,z6]),(0,[z1,z2,z3,z4,z5,z365,z6]),(0,[z1,z366,z2,z3,z4,z5,z6]),(1,[z1,z278,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z367,z5,z6]),(0,[z7,z127,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z19,z6,z368]),(0,[z369,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z139,z5,z6]),(0,[z1,z2,z278,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z370]),(0,[z1,z2,z3,z4,z371,z5,z6]),(1,[z7,z2,z3,z4,z5,z6]),(1,[z350,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z372,z3,z4,z5,z6]),(0,[z1,z2,z373,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z374,z5,z6]),(0,[z1,z2,z3,z4,z5,z375,z6]),(0,[z1,z264,z2,z3,z4,z5,z6]),(0,[z207,z1,z2,z3,z75,z5,z6]),(0,[z1,z2,z3,z240,z5,z6,z27])]],
   [[(1,[z71,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z376,z5,z6]),(0,[z15,z1,z2,z3,z82,z5,z6]),(0,[z1,z2,z3,z4,z5,z377,z6]),(0,[z378,z1,z3,z4,z5,z152,z6]),(0,[z1,z379,z2,z3,z4,z5,z6]),(1,[z135,z1,z2,z3,z5,z6])],[(0,[z225,z2,z3,z4,z5,z46,z6]),(0,[z1,z137,z2,z191,z4,z5,z6]),(0,[z15,z1,z2,z18,z4,z5,z6]),(0,[z380,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z381,z5,z6])],[(0,[z21,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z382,z4,z5,z6]),(0,[z383,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z384,z3,z4,z5,z6])],[],[(1,[z2,z3,z4,z5,z365,z6]),(1,[z1,z2,z103,z4,z76,z6]),(0,[z385,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z386,z6]),(0,[z387,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z388,z4,z5,z6]),(0,[z389,z1,z2,z3,z4,z5,z6]),(0,[z390,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z391,z4,z5,z6]),(0,[z1,z74,z2,z3,z392,z5,z6]),(0,[z1,z2,z3,z4,z5,z393,z6])],[(0,[z1,z2,z3,z4,z394,z5,z6]),(0,[z395,z1,z2,z3,z4,z5,z6]),(0,[z396,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z397,z4,z5,z6]),(0,[z1,z2,z3,z4,z398,z5,z6])]],
   [[(0,[z40,z225,z2,z3,z4,z5,z6]),(0,[z1,z85,z3,z108,z4,z5,z6]),(0,[z1,z2,z103,z3,z4,z76,z6]),(0,[z1,z2,z3,z399,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z400]),(0,[z1,z401,z2,z3,z4,z5,z6])],[(0,[z28,z1,z44,z3,z4,z5,z6]),(0,[z1,z44,z3,z4,z82,z5,z6]),(0,[z2,z3,z61,z4,z5,z46,z6]),(0,[z402,z1,z2,z3,z4,z5,z6]),(0,[z43,z58,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z403]),(1,[z319,z2,z3,z4,z5,z6])],[(0,[z225,z2,z3,z29,z4,z5,z6]),(0,[z59,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z118,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z404,z6])],[(0,[z1,z2,z3,z4,z5,z6,z405]),(0,[z1,z2,z197,z3,z4,z5,z6]),(0,[z225,z1,z2,z312,z4,z5,z6])],[(0,[z120,z2,z3,z4,z5,z6,z41]),(0,[z1,z2,z3,z4,z5,z406,z6]),(0,[z407,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z408,z5,z6]),(1,[z1,z3,z4,z409,z5,z6]),(0,[z1,z2,z3,z4,z5,z410,z6]),(0,[z187,z1,z2,z3,z4,z5,z6])],[(0,[z411,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z19,z6,z195]),(0,[z1,z2,z3,z412,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z413]),(0,[z1,z414,z2,z3,z4,z5,z6]),(0,[z1,z2,z415,z3,z4,z5,z6]),(0,[z144,z95,z1,z2,z3,z4,z5]),(0,[z144,z1,z2,z3,z4,z5,z50])],[(0,[z1,z2,z3,z4,z416,z5,z6]),(0,[z58,z1,z3,z4,z64,z5,z6]),(0,[z1,z2,z4,z76,z5,z152,z6])]],
   [[(0,[z1,z417,z2,z3,z4,z5,z6]),(1,[z2,z3,z399,z4,z5,z6]),(1,[z418,z2,z3,z4,z5,z6])],[(0,[z419,z1,z2,z3,z4,z5,z6]),(0,[z420,z1,z2,z3,z4,z5,z6]),(0,[z45,z1,z2,z3,z4,z143,z6]),(0,[z58,z234,z2,z3,z4,z5,z6]),(0,[z1,z2,z86,z4,z5,z10,z6])],[(1,[z2,z3,z118,z4,z5,z6])],[(0,[z421,z1,z2,z3,z4,z5,z6]),(0,[z422,z1,z2,z3,z4,z5,z6])],[(0,[z423,z1,z2,z3,z4,z5,z6]),(1,[z65,z2,z3,z342,z5,z6]),(0,[z1,z2,z424,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z425,z6]),(0,[z1,z2,z3,z75,z5,z10,z6]),(0,[z1,z2,z91,z3,z108,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z426]),(0,[z427,z1,z2,z3,z4,z5,z6]),(1,[z95,z1,z2,z3,z5,z27]),(0,[z1,z2,z3,z4,z5,z6,z296])],[(0,[z1,z2,z3,z4,z5,z428,z6]),(0,[z1,z2,z3,z4,z5,z6,z429]),(1,[z21,z2,z197,z4,z5,z6]),(0,[z1,z2,z3,z75,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z430,z6])],[(0,[z21,z2,z197,z3,z4,z5,z6]),(0,[z65,z1,z431,z3,z4,z5,z6]),(0,[z1,z2,z3,z432,z4,z5,z6]),(0,[z1,z2,z3,z4,z280,z5,z6]),(0,[z270,z1,z2,z3,z4,z5,z6])],[(0,[z11,z2,z197,z3,z4,z5,z6]),(0,[z1,z2,z3,z433,z4,z5,z6]),(0,[z1,z3,z75,z4,z5,z6,z24])]],
   [[(0,[z1,z2,z3,z434,z4,z5,z6]),(1,[z225,z2,z3,z4,z5,z46]),(0,[z1,z2,z435,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z324,z152]),(0,[z183,z1,z2,z3,z4,z5,z6])],[(0,[z1,z127,z3,z4,z5,z6,z24]),(0,[z1,z2,z3,z4,z5,z436,z6]),(0,[z35,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z437]),(0,[z1,z2,z3,z4,z5,z438,z6])],[(0,[z140,z1,z2,z61,z4,z5,z6]),(0,[z45,z1,z2,z3,z4,z5,z6]),(0,[z144,z1,z2,z18,z3,z4,z5])],[(0,[z121,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z439,z3,z4,z5,z6]),(1,[z1,z74,z3,z4,z5,z14]),(0,[z1,z2,z3,z4,z5,z6,z440]),(0,[z1,z2,z91,z108,z4,z5,z6]),(0,[z102,z1,z2,z4,z5,z152,z6]),(0,[z1,z2,z3,z4,z5,z6,z441]),(1,[z1,z2,z4,z5,z442,z6])],[(0,[z1,z2,z3,z4,z5,z443,z6]),(1,[z2,z3,z4,z5,z6,z296])],[(0,[z1,z2,z3,z4,z5,z444,z6]),(0,[z1,z2,z445,z3,z4,z5,z6]),(0,[z1,z2,z3,z446,z4,z5,z6]),(1,[z1,z127,z3,z4,z64,z6]),(0,[z1,z3,z4,z5,z10,z6,z88])],[(0,[z65,z2,z3,z4,z342,z5,z6]),(0,[z1,z2,z3,z4,z447,z5,z6]),(0,[z448,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z449,z3,z4,z5,z6]),(1,[z1,z2,z3,z9,z5,z10])],[(0,[z65,z225,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z450,z5,z6]),(0,[z451,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z452]),(0,[z102,z350,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z4,z5,z6]),(0,[z453,z1,z2,z3,z4,z5,z6]),(0,[z40,z1,z125,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z454,z6]),(0,[z1,z3,z4,z64,z5,z84,z6]),(0,[z455,z1,z2,z3,z4,z5,z6]),(0,[z102,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z5,z456,z6]),(0,[z2,z18,z3,z399,z4,z5,z6]),(0,[z1,z2,z3,z4,z457,z5,z6]),(0,[z1,z2,z3,z4,z458,z5,z6]),(0,[z1,z2,z86,z3,z4,z5,z6])],[(0,[z459,z1,z2,z3,z4,z5,z6])],[(0,[z28,z120,z2,z3,z4,z5,z6]),(0,[z1,z2,z61,z4,z5,z19,z6]),(0,[z460,z1,z2,z3,z4,z5,z6]),(0,[z461,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z462,z5,z6]),(0,[z1,z3,z4,z5,z119,z36,z6])],[(0,[z1,z2,z3,z4,z463,z5,z6]),(0,[z464,z1,z2,z3,z4,z5,z6]),(0,[z465,z1,z2,z3,z4,z5,z6])],[(0,[z15,z1,z2,z197,z4,z5,z6]),(0,[z466,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z467]),(0,[z1,z2,z3,z4,z5,z6,z468]),(0,[z1,z2,z18,z3,z4,z5,z6]),(0,[z1,z2,z3,z240,z4,z5,z6])],[(0,[z2,z197,z3,z4,z5,z6,z41]),(0,[z1,z2,z3,z348,z4,z5,z6]),(0,[z43,z207,z1,z3,z4,z5,z6]),(0,[z1,z2,z103,z4,z76,z5,z6])],[(0,[z469,z1,z2,z3,z4,z5,z6]),(0,[z120,z2,z3,z4,z143,z5,z6]),(0,[z144,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z470,z4,z5,z6]),(0,[z1,z2,z3,z4,z471,z5,z6]),(0,[z1,z2,z3,z4,z5,z472,z6]),(0,[z1,z2,z3,z4,z5,z6,z473]),(0,[z1,z2,z3,z474,z4,z5,z6]),(0,[z1,z2,z3,z240,z4,z48,z6])]],
   [[(0,[z1,z2,z3,z475,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z476]),(0,[z1,z2,z3,z4,z5,z6,z477]),(0,[z1,z2,z3,z240,z82,z5,z6]),(0,[z319,z1,z2,z3,z4,z5,z6])],[(0,[z478,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z479,z6]),(0,[z1,z2,z3,z4,z480,z5,z6]),(0,[z1,z2,z3,z4,z5,z152,z6]),(0,[z1,z2,z3,z4,z481,z5,z6])],[(0,[z120,z1,z63,z3,z4,z5,z6]),(0,[z45,z1,z2,z3,z4,z22,z6]),(0,[z1,z2,z3,z4,z5,z482,z6]),(0,[z43,z1,z2,z3,z156,z5,z6]),(0,[z1,z2,z3,z4,z483,z5,z6])],[(0,[z1,z2,z3,z4,z484,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z485]),(0,[z486,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z487,z5,z6]),(0,[z2,z3,z4,z5,z488,z36,z6]),(0,[z1,z489,z2,z3,z4,z5,z6])],[(0,[z1,z490,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z491,z5,z6]),(0,[z1,z63,z3,z4,z82,z5,z6]),(1,[z1,z2,z18,z4,z5,z19]),(0,[z1,z2,z3,z4,z5,z6,z492])],[(0,[z81,z2,z3,z29,z4,z5,z6]),(0,[z1,z74,z2,z3,z266,z5,z6]),(0,[z144,z1,z2,z3,z4,z6,z51])],[(0,[z1,z2,z3,z3,z4,z5,z6]),(0,[z1,z2,z3,z493,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z494]),(0,[z1,z2,z18,z3,z4,z178,z5]),(0,[z1,z2,z3,z4,z5,z495,z6])],[(0,[z1,z2,z3,z4,z496,z5,z6]),(0,[z1,z2,z497,z3,z4,z5,z6]),(0,[z15,z1,z2,z3,z48,z5,z6])]],
   [[(0,[z11,z121,z2,z3,z4,z5,z6]),(0,[z160,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z498,z5,z6]),(0,[z1,z2,z3,z4,z5,z499,z6]),(0,[z1,z2,z3,z4,z5,z500,z6]),(0,[z501,z1,z2,z3,z4,z5,z6]),(0,[z502,z1,z2,z3,z4,z5,z6])],[(0,[z120,z1,z2,z3,z4,z5,z6]),(0,[z503,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z504]),(0,[z1,z307,z2,z3,z4,z5,z6])],[],[(0,[z2,z3,z29,z4,z342,z5,z6]),(0,[z1,z2,z3,z4,z505,z5,z6]),(0,[z1,z2,z3,z75,z240,z5,z6]),(0,[z102,z15,z1,z2,z4,z5,z6]),(0,[z35,z1,z2,z91,z3,z5,z6]),(0,[z1,z2,z91,z3,z5,z6,z27])],[(0,[z506,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z507]),(0,[z224,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z508,z6]),(0,[z509,z1,z2,z3,z4,z5,z6]),(0,[z510,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z511,z4,z5,z6]),(0,[z1,z2,z3,z512,z4,z5,z6]),(0,[z1,z63,z3,z4,z5,z6,z24]),(0,[z1,z74,z3,z4,z5,z84,z6]),(0,[z1,z2,z103,z3,z4,z152,z6]),(0,[z513,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z32,z1,z3,z4,z5,z6,z24]),(1,[z514,z2,z3,z4,z5,z6]),(0,[z35,z1,z2,z3,z240,z5,z6])],[(0,[z1,z2,z515,z3,z4,z5,z6]),(1,[z1,z2,z3,z310,z5,z6]),(0,[z1,z2,z3,z4,z516,z5,z6]),(0,[z1,z2,z3,z4,z5,z517,z6]),(0,[z1,z2,z3,z48,z5,z10,z6])],[(0,[z1,z231,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z138,z5,z6]),(0,[z207,z1,z2,z3,z82,z5,z6]),(0,[z1,z2,z3,z4,z518,z5,z6]),(1,[z102,z1,z2,z4,z152,z6]),(1,[z1,z2,z3,z4,z5,z410])],[(0,[z1,z2,z63,z3,z4,z5,z6]),(1,[z1,z2,z3,z392,z5,z6]),(0,[z519,z1,z2,z3,z4,z5,z6]),(0,[z520,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z51])],[(0,[z1,z2,z3,z4,z521,z5,z6]),(0,[z1,z2,z3,z4,z5,z522,z6]),(0,[z1,z2,z3,z4,z523,z5,z6])],[(0,[z32,z120,z1,z3,z4,z5,z6]),(1,[z1,z231,z3,z4,z5,z6]),(0,[z11,z1,z2,z3,z4,z143,z6]),(0,[z1,z13,z3,z75,z4,z5,z6]),(0,[z1,z2,z3,z524,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z525])],[(0,[z2,z197,z3,z4,z143,z5,z6]),(0,[z140,z1,z2,z3,z4,z5,z195])]],
   [[(0,[z1,z2,z3,z4,z526,z5,z6]),(0,[z1,z2,z3,z4,z5,z527,z6]),(0,[z1,z2,z3,z4,z5,z528,z6]),(0,[z58,z1,z2,z3,z4,z5,z24]),(0,[z529,z1,z2,z3,z4,z5,z6]),(0,[z69,z1,z2,z3,z4,z5,z36]),(0,[z183,z2,z3,z4,z5,z10,z6])],[(0,[z530,z1,z2,z3,z4,z5,z6]),(0,[z32,z1,z13,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z531,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z532]),(0,[z1,z2,z3,z4,z5,z456,z6]),(0,[z1,z2,z3,z4,z533,z5,z6])],[(0,[z1,z2,z3,z4,z5,z534,z6]),(0,[z95,z1,z2,z3,z75,z5,z6]),(0,[z1,z3,z4,z5,z334,z152,z6]),(1,[z1,z54,z3,z4,z5,z6]),(0,[z8,z1,z3,z4,z5,z36,z6]),(0,[z1,z2,z3,z9,z5,z36,z6]),(0,[z535,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z342,z5,z6]),(0,[z1,z2,z312,z3,z4,z5,z6])],[(0,[z1,z536,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z537,z5,z6]),(0,[z40,z1,z2,z3,z4,z5,z46]),(0,[z1,z2,z3,z538,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z539])],[(0,[z32,z1,z2,z108,z4,z5,z6]),(0,[z540,z1,z2,z3,z4,z5,z6])],[(0,[z40,z2,z3,z61,z4,z5,z6]),(0,[z11,z1,z2,z3,z4,z5,z6]),(0,[z32,z1,z2,z63,z4,z5,z6]),(0,[z254,z2,z3,z4,z82,z5,z6]),(0,[z1,z2,z3,z4,z5,z488,z6]),(0,[z1,z2,z3,z4,z541,z5,z6])],[(0,[z542,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z543,z5,z6]),(0,[z1,z3,z151,z61,z4,z5,z6]),(1,[z1,z2,z91,z108,z5,z6]),(0,[z1,z2,z3,z544,z4,z5,z6]),(0,[z1,z2,z3,z545,z4,z5,z6])]],
   [[(0,[z351,z1,z2,z3,z4,z5,z6]),(0,[z546,z1,z2,z3,z4,z5,z6])],[(1,[z1,z137,z63,z4,z5,z6]),(0,[z1,z2,z547,z3,z4,z5,z6]),(0,[z418,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z5,z6,z548]),(0,[z1,z2,z3,z4,z5,z50,z6])],[(0,[z40,z1,z549,z3,z4,z5,z6]),(0,[z43,z1,z3,z75,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z442,z6])],[(0,[z175,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z550,z4,z5,z6]),(0,[z1,z2,z551,z3,z4,z5,z6]),(0,[z1,z2,z552,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z134,z51])],[(0,[z553,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z18,z3,z4,z5,z19]),(0,[z1,z2,z3,z554,z4,z5,z6])],[(1,[z89,z1,z2,z3,z5,z6]),(0,[z133,z2,z3,z4,z5,z19,z6]),(1,[z1,z2,z384,z4,z5,z6]),(0,[z1,z2,z3,z4,z178,z5,z6]),(0,[z2,z3,z4,z5,z6,z555,z51])],[(0,[z556,z1,z2,z3,z4,z5,z6]),(0,[z1,z81,z3,z4,z64,z5,z6]),(1,[z2,z3,z4,z5,z488,z6])],[(0,[z157,z1,z2,z3,z4,z5,z6]),(0,[z535,z1,z2,z4,z5,z6,z51])]],
   [[(0,[z120,z1,z44,z3,z4,z5,z6]),(0,[z15,z1,z2,z61,z4,z5,z6]),(0,[z1,z2,z3,z4,z409,z5,z6]),(0,[z187,z2,z3,z4,z5,z6,z51]),(0,[z1,z2,z557,z3,z4,z5,z6])],[(0,[z1,z2,z558,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z559,z6]),(1,[z1,z42,z3,z4,z5,z6]),(1,[z1,z2,z4,z5,z6,z560])],[(0,[z1,z2,z3,z4,z5,z561,z6]),(1,[z58,z1,z3,z4,z5,z24]),(0,[z1,z2,z3,z4,z5,z6,z562]),(0,[z1,z2,z4,z5,z152,z6,z195]),(1,[z140,z1,z2,z4,z5,z195])],[(0,[z1,z2,z3,z4,z563,z5,z6]),(1,[z11,z2,z3,z4,z22,z6]),(0,[z1,z2,z3,z564,z4,z5,z6]),(0,[z1,z2,z3,z5,z456,z152,z6])],[(1,[z1,z2,z3,z233,z5,z6]),(0,[z1,z2,z3,z4,z565,z5,z6]),(0,[z1,z2,z3,z566,z4,z5,z6]),(0,[z95,z1,z2,z3,z5,z6,z27]),(0,[z567,z1,z2,z3,z4,z5,z6])],[(0,[z28,z2,z44,z3,z4,z5,z6]),(0,[z65,z81,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z568,z5,z6]),(0,[z1,z2,z91,z3,z9,z5,z6]),(0,[z1,z569,z2,z3,z4,z5,z6]),(1,[z1,z366,z3,z4,z5,z6]),(0,[z1,z2,z570,z3,z4,z5,z6])],[(0,[z11,z1,z2,z3,z4,z22,z6])],[(0,[z1,z44,z3,z4,z5,z6,z24]),(0,[z1,z2,z3,z571,z4,z5,z6]),(0,[z572,z1,z2,z3,z4,z5,z6]),(0,[z32,z1,z3,z4,z64,z5,z6]),(0,[z1,z3,z4,z82,z5,z14,z6]),(0,[z1,z2,z3,z240,z48,z5,z6])]],
   [[(0,[z573,z1,z2,z3,z4,z5,z6]),(0,[z32,z1,z2,z191,z4,z5,z6]),(0,[z1,z2,z3,z4,z574,z5,z6]),(0,[z1,z2,z3,z4,z575,z5,z6]),(0,[z1,z2,z3,z4,z5,z576,z6]),(0,[z1,z2,z3,z4,z5,z6,z577])],[(0,[z1,z2,z3,z4,z5,z6,z578]),(0,[z225,z1,z2,z348,z4,z5,z6]),(0,[z1,z2,z91,z3,z4,z5,z6]),(0,[z102,z514,z2,z3,z4,z5,z6]),(0,[z95,z1,z2,z3,z4,z5,z10])],[(0,[z207,z1,z3,z4,z82,z5,z6]),(0,[z579,z1,z2,z3,z4,z5,z6]),(0,[z1,z580,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z581,z6])],[(0,[z1,z2,z3,z4,z5,z582,z6]),(0,[z89,z1,z2,z3,z4,z5,z6]),(0,[z15,z175,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z138,z5,z6]),(0,[z1,z2,z3,z4,z5,z583,z6]),(0,[z1,z2,z3,z584,z4,z5,z6]),(0,[z246,z2,z3,z4,z5,z152,z6]),(0,[z1,z2,z3,z4,z585,z5,z6]),(0,[z35,z1,z2,z3,z5,z10,z6]),(1,[z1,z3,z4,z5,z6,z88]),(0,[z1,z244,z2,z3,z4,z5,z6])],[(0,[z1,z2,z586,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z587,z5,z6]),(0,[z1,z2,z3,z4,z5,z588,z6]),(1,[z59,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z392,z5,z6]),(0,[z35,z1,z54,z3,z4,z5,z6]),(0,[z1,z2,z589,z3,z4,z5,z6])],[(0,[z590,z1,z2,z3,z4,z5,z6]),(0,[z1,z549,z2,z3,z4,z5,z6]),(0,[z1,z591,z2,z3,z4,z5,z6]),(0,[z378,z1,z2,z3,z4,z5,z6]),(1,[z291,z1,z2,z4,z5,z6])],[(0,[z1,z592,z2,z3,z4,z5,z6]),(1,[z378,z1,z3,z4,z5,z6])],[(0,[z28,z1,z81,z3,z4,z5,z6]),(0,[z593,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z587,z82,z5,z6]),(0,[z35,z1,z2,z3,z4,z48,z6]),(0,[z1,z2,z3,z240,z4,z36,z6])]],
   [[(0,[z594,z1,z2,z3,z4,z5,z6]),(0,[z175,z1,z2,z3,z29,z5,z6]),(0,[z1,z595,z2,z3,z4,z5,z6]),(0,[z291,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z596])],[(0,[z1,z2,z44,z3,z4,z5,z6]),(1,[z1,z3,z4,z5,z119,z6])],[(1,[z1,z2,z115,z4,z5,z6]),(0,[z225,z1,z2,z3,z4,z5,z6]),(0,[z597,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z266,z5,z6]),(0,[z1,z2,z3,z4,z5,z598,z6]),(0,[z1,z3,z108,z4,z409,z5,z6]),(0,[z1,z2,z3,z4,z5,z10,z6]),(0,[z1,z2,z3,z4,z178,z50,z6])],[(0,[z1,z599,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z600,z6]),(0,[z1,z13,z63,z3,z4,z5,z6]),(0,[z1,z2,z601,z3,z4,z5,z6])],[(0,[z43,z32,z1,z3,z4,z5,z6]),(1,[z2,z3,z4,z587,z5,z6]),(1,[z1,z2,z3,z240,z48,z6]),(1,[z1,z2,z4,z5,z6,z37])],[(1,[z1,z2,z204,z4,z5,z6]),(0,[z207,z1,z3,z4,z5,z6,z24]),(0,[z1,z2,z91,z3,z75,z5,z6]),(0,[z1,z127,z2,z3,z4,z64,z6]),(0,[z1,z2,z3,z602,z4,z5,z6]),(0,[z1,z603,z2,z3,z4,z5,z6]),(1,[z1,z3,z4,z5,z6,z94]),(1,[z1,z2,z3,z397,z5,z6]),(0,[z1,z2,z4,z5,z442,z36,z6])],[(0,[z40,z21,z2,z3,z4,z5,z6]),(0,[z175,z1,z2,z91,z3,z5,z6]),(0,[z11,z1,z2,z115,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z604,z6]),(0,[z1,z137,z2,z3,z310,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z605]),(0,[z1,z2,z3,z606,z4,z5,z6]),(0,[z140,z1,z2,z4,z76,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z94])],[(0,[z15,z65,z1,z2,z3,z5,z6]),(0,[z1,z137,z63,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z82,z5,z6]),(1,[z351,z1,z2,z3,z4,z5])]],
   [[(0,[z1,z2,z3,z607,z4,z5,z6]),(0,[z121,z225,z2,z3,z4,z5,z6]),(0,[z608,z1,z2,z3,z4,z5,z6]),(1,[z40,z2,z3,z4,z5,z41])],[(0,[z1,z2,z3,z4,z5,z609,z6]),(0,[z1,z2,z3,z4,z5,z6,z610]),(0,[z1,z2,z3,z82,z5,z10,z6]),(0,[z1,z2,z3,z4,z5,z14,z6]),(0,[z1,z2,z3,z4,z611,z5,z6]),(0,[z612,z1,z2,z3,z4,z5,z6]),(0,[z1,z613,z2,z3,z4,z5,z6]),(0,[z1,z366,z3,z9,z4,z5,z6])],[(0,[z1,z2,z3,z4,z614,z5,z6]),(0,[z1,z2,z3,z4,z5,z615,z6]),(0,[z1,z2,z3,z4,z5,z324,z6]),(0,[z1,z2,z3,z4,z5,z6,z548])],[(0,[z616,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z617,z6]),(0,[z1,z2,z3,z618,z4,z5,z6]),(0,[z1,z13,z2,z3,z4,z5,z6]),(0,[z514,z1,z2,z3,z4,z5,z6]),(0,[z35,z1,z42,z3,z4,z5,z6])],[(0,[z21,z2,z44,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z619]),(0,[z246,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z195])],[(0,[z11,z2,z44,z3,z4,z5,z6]),(0,[z620,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z621,z4,z5,z6]),(0,[z21,z1,z2,z197,z4,z5,z6])],[(0,[z1,z2,z3,z622,z4,z5,z6]),(0,[z1,z623,z2,z3,z4,z5,z6]),(0,[z175,z1,z2,z3,z342,z5,z6]),(0,[z175,z1,z2,z204,z4,z5,z6]),(0,[z207,z1,z13,z3,z4,z5,z6]),(1,[z254,z2,z3,z4,z5,z6]),(0,[z1,z2,z624,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z410,z36])],[(0,[z1,z2,z625,z3,z4,z5,z6]),(0,[z121,z1,z2,z61,z4,z5,z6]),(0,[z1,z137,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z626,z6])]],
   [[(0,[z627,z1,z2,z3,z4,z5,z6]),(0,[z1,z81,z74,z3,z4,z5,z6]),(0,[z43,z1,z63,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z368]),(0,[z224,z1,z3,z4,z5,z6,z51])],[(0,[z628,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z629,z4,z5,z6])],[(0,[z1,z2,z630,z3,z4,z5,z6]),(1,[z160,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z631,z6])],[(0,[z632,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z633,z3,z4,z5,z6]),(0,[z634,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z635,z6]),(0,[z1,z2,z4,z5,z6,z560,z51])],[(0,[z1,z2,z3,z636,z4,z5,z6]),(0,[z637,z1,z2,z3,z4,z5,z6]),(0,[z638,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z639,z5,z6]),(0,[z58,z1,z74,z3,z4,z5,z6]),(0,[z15,z1,z2,z3,z108,z5,z6]),(0,[z1,z2,z3,z4,z5,z640,z6]),(0,[z144,z1,z2,z384,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z641,z6]),(0,[z1,z2,z3,z4,z233,z5,z6]),(0,[z1,z2,z3,z642,z4,z5,z6]),(0,[z1,z2,z643,z3,z4,z5,z6]),(0,[z95,z1,z2,z3,z9,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z644]),(0,[z1,z44,z3,z4,z64,z5,z6]),(0,[z1,z2,z3,z645,z4,z5,z6]),(0,[z225,z2,z197,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z646,z5,z6]),(0,[z418,z2,z18,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z555])],[(0,[z2,z44,z3,z61,z4,z5,z6]),(0,[z1,z2,z61,z108,z4,z5,z6]),(0,[z647,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z5,z6]),(0,[z648,z1,z2,z3,z4,z5,z6]),(0,[z649,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z650,z4,z5,z6]),(0,[z1,z13,z2,z3,z75,z5,z6]),(0,[z1,z2,z3,z4,z651,z5,z6])]],
   [[(0,[z1,z2,z197,z4,z5,z19,z6]),(0,[z43,z1,z2,z3,z4,z5,z6]),(0,[z35,z15,z1,z2,z3,z5,z6]),(1,[z2,z3,z4,z5,z6,z368]),(0,[z1,z2,z4,z5,z10,z6,z37])],[(0,[z1,z652,z2,z3,z4,z5,z6]),(0,[z1,z3,z75,z4,z64,z5,z6]),(0,[z43,z1,z2,z3,z4,z64,z6]),(0,[z1,z2,z3,z4,z5,z653,z6]),(0,[z95,z1,z2,z3,z4,z5,z6])],[(0,[z1,z81,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z654,z5,z6]),(0,[z655,z1,z2,z3,z4,z5,z6]),(0,[z656,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z19,z6,z548]),(0,[z1,z2,z3,z4,z5,z6,z657]),(0,[z1,z244,z3,z4,z5,z10,z6])],[(0,[z1,z127,z3,z4,z64,z5,z6]),(0,[z1,z2,z3,z5,z6,z252,z51])],[(0,[z21,z120,z2,z3,z4,z5,z6]),(0,[z658,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z659])],[(0,[z660,z1,z2,z3,z4,z5,z6]),(0,[z11,z120,z2,z3,z4,z5,z6]),(0,[z65,z21,z2,z3,z4,z5,z6]),(1,[z32,z1,z191,z4,z5,z6]),(0,[z1,z2,z3,z661,z4,z5,z6]),(0,[z1,z2,z662,z3,z4,z5,z6]),(0,[z663,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z664,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z665]),(0,[z1,z2,z3,z4,z666,z5,z6])],[(0,[z58,z1,z2,z3,z4,z5,z6]),(0,[z667,z1,z2,z3,z4,z5,z6]),(1,[z2,z3,z4,z5,z6,z555])],[(0,[z1,z2,z3,z668,z4,z5,z6]),(0,[z1,z2,z669,z3,z4,z5,z6]),(0,[z120,z225,z2,z3,z4,z5,z6]),(0,[z670,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z671,z3,z4,z5,z6]),(0,[z672,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z108,z4,z16,z5,z6]),(0,[z1,z2,z3,z4,z5,z673,z6])]],
   [[(1,[z121,z2,z61,z4,z5,z6]),(0,[z1,z2,z3,z4,z674,z5,z6]),(0,[z675,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z560]),(1,[z1,z2,z3,z4,z178,z50])],[(0,[z676,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z677]),(0,[z2,z3,z4,z5,z365,z152,z6]),(0,[z1,z2,z3,z4,z5,z678,z6]),(0,[z1,z2,z4,z76,z5,z19,z6])],[(0,[z1,z2,z3,z4,z5,z6,z679]),(0,[z1,z2,z3,z397,z5,z19,z6]),(1,[z535,z1,z2,z4,z5,z6])],[(0,[z121,z21,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z680]),(0,[z225,z1,z2,z3,z4,z5,z41]),(0,[z1,z681,z2,z3,z4,z5,z6]),(0,[z95,z1,z2,z3,z4,z178,z5]),(0,[z144,z1,z2,z3,z9,z4,z5])],[(0,[z1,z2,z3,z4,z5,z6,z682]),(0,[z683,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z170,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z684]),(0,[z685,z1,z2,z3,z4,z5,z6]),(0,[z1,z63,z3,z191,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z686,z6]),(0,[z1,z2,z103,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z687])],[(0,[z121,z1,z2,z197,z4,z5,z6]),(1,[z1,z431,z3,z4,z5,z6]),(0,[z32,z1,z3,z191,z4,z5,z6]),(1,[z1,z13,z3,z75,z5,z6])],[(0,[z1,z2,z431,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z22,z6])]],
   [[(0,[z1,z2,z3,z4,z688,z5,z6]),(0,[z1,z2,z689,z3,z4,z5,z6])],[(0,[z1,z13,z44,z3,z4,z5,z6]),(0,[z1,z2,z3,z690,z4,z5,z6]),(0,[z691,z1,z2,z3,z4,z5,z6]),(0,[z15,z1,z2,z91,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z692])],[(0,[z1,z2,z197,z108,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z693]),(0,[z1,z2,z3,z694,z4,z5,z6]),(0,[z1,z2,z3,z4,z695,z5,z6]),(0,[z696,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z108,z4,z76,z5,z6]),(0,[z1,z307,z3,z4,z5,z19,z6])],[(0,[z697,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z690,z61,z5,z6]),(0,[z698,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z699,z6]),(0,[z1,z2,z3,z4,z700,z5,z6])],[(1,[z1,z2,z3,z690,z5,z6])],[(0,[z1,z2,z197,z103,z4,z5,z6]),(1,[z1,z2,z12,z4,z5,z6]),(0,[z701,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z84,z6,z24]),(0,[z102,z1,z2,z4,z5,z19,z6])],[(0,[z11,z40,z2,z3,z4,z5,z6]),(1,[z1,z549,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z702,z5,z6]),(0,[z1,z2,z3,z4,z5,z703,z6]),(1,[z1,z2,z169,z4,z5,z6]),(1,[z1,z2,z3,z170,z5,z6]),(0,[z135,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z704,z6]),(0,[z1,z2,z3,z4,z5,z705,z6]),(0,[z1,z706,z2,z3,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z1,z3,z392,z5,z14,z6]),(0,[z707,z2,z3,z4,z5,z6])],[(0,[z1,z3,z4,z5,z708,z6]),(0,[z2,z399,z108,z4,z5,z6]),(0,[z1,z2,z18,z397,z5,z6])],[(0,[z1,z13,z3,z80,z5,z6]),(0,[z83,z3,z4,z143,z5,z6]),(0,[z709,z2,z3,z4,z5,z6]),(0,[z1,z2,z710,z4,z5,z6])],[(0,[z711,z1,z2,z3,z5,z6]),(0,[z712,z2,z3,z4,z5,z6]),(0,[z713,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z714,z36,z6]),(0,[z1,z2,z3,z5,z10,z715])],[(0,[z1,z3,z151,z4,z5,z6]),(0,[z1,z2,z716,z4,z5,z6]),(0,[z1,z2,z3,z5,z717,z6]),(0,[z1,z718,z3,z4,z5,z6]),(0,[z1,z719,z3,z4,z5,z6]),(0,[z1,z3,z392,z5,z84,z6]),(0,[z2,z3,z720,z4,z5,z6]),(0,[z721,z2,z3,z4,z5,z6])],[(0,[z254,z2,z3,z4,z5,z6]),(0,[z15,z1,z42,z3,z5,z6]),(0,[z2,z3,z4,z5,z722,z6]),(0,[z102,z514,z2,z4,z152,z6])],[(0,[z21,z2,z255,z4,z5,z6]),(0,[z1,z2,z3,z723,z5,z6]),(0,[z1,z244,z86,z4,z5,z6])],[(0,[z2,z424,z61,z4,z5,z6]),(0,[z1,z2,z724,z4,z5,z6]),(0,[z1,z2,z4,z725,z5,z6]),(0,[z1,z42,z3,z240,z5,z6])]],
   [[(0,[z1,z127,z3,z233,z5,z6]),(0,[z726,z1,z2,z3,z5,z6]),(0,[z3,z4,z5,z6,z555,z134])],[(0,[z160,z1,z3,z4,z5,z6]),(0,[z1,z2,z727,z4,z5,z6]),(0,[z728,z1,z3,z4,z5,z6])],[(0,[z11,z2,z115,z4,z22,z6]),(0,[z1,z2,z729,z4,z5,z6]),(0,[z2,z3,z4,z5,z730,z6]),(0,[z1,z63,z4,z5,z317,z6]),(0,[z15,z1,z2,z16,z5,z6]),(0,[z102,z1,z2,z4,z598,z6]),(0,[z2,z3,z731,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z732]),(0,[z1,z2,z103,z4,z733,z6])],[(0,[z734,z1,z2,z4,z5,z6]),(0,[z74,z294,z3,z4,z5,z6])],[(0,[z1,z2,z91,z5,z6,z403]),(0,[z8,z1,z4,z5,z442,z6]),(0,[z1,z2,z3,z176,z5,z6]),(0,[z186,z149,z3,z4,z5,z6])],[(0,[z44,z3,z4,z416,z5,z6]),(0,[z553,z2,z61,z4,z5,z6]),(0,[z1,z2,z3,z5,z715,z27]),(0,[z319,z149,z3,z4,z5,z6])],[(0,[z121,z2,z12,z4,z5,z6]),(0,[z1,z735,z348,z4,z5,z6]),(0,[z32,z1,z736,z4,z5,z6]),(0,[z102,z270,z1,z2,z5,z6]),(0,[z737,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z5,z6,z368]),(0,[z2,z348,z4,z5,z22,z6]),(0,[z1,z3,z642,z82,z5,z6]),(1,[z1,z2,z3,z4,z738])]],
   [[(0,[z1,z372,z3,z4,z64,z6]),(0,[z1,z739,z3,z4,z5,z6]),(0,[z183,z2,z3,z4,z5,z6]),(0,[z740,z2,z3,z4,z5,z6]),(0,[z140,z1,z2,z4,z5,z34]),(0,[z1,z2,z86,z5,z6,z27]),(0,[z144,z1,z2,z384,z4,z51])],[(0,[z187,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z741]),(0,[z742,z2,z3,z4,z5,z6]),(0,[z1,z3,z240,z139,z5,z6]),(0,[z1,z2,z86,z9,z5,z10])],[(0,[z28,z44,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z743,z41]),(0,[z2,z3,z4,z744,z5,z6]),(0,[z1,z745,z3,z4,z5,z6]),(0,[z3,z4,z5,z119,z488,z6]),(0,[z224,z3,z4,z5,z6,z555])],[(0,[z2,z197,z4,z5,z265,z6]),(0,[z65,z2,z232,z4,z5,z6]),(0,[z2,z746,z3,z4,z5,z6]),(0,[z1,z2,z747,z4,z5,z6]),(0,[z748,z2,z3,z4,z5,z6]),(0,[z144,z1,z2,z3,z4,z354])],[(0,[z89,z121,z2,z61,z5,z6]),(0,[z1,z3,z4,z5,z749,z6]),(0,[z350,z2,z108,z4,z5,z6]),(0,[z270,z246,z2,z3,z5,z6]),(0,[z246,z2,z3,z4,z5,z324]),(0,[z1,z2,z3,z5,z6,z750]),(0,[z751,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z5,z6,z555]),(0,[z43,z1,z3,z4,z686,z6]),(0,[z1,z2,z103,z4,z271,z6])],[(0,[z186,z278,z3,z4,z5,z6]),(0,[z1,z752,z3,z4,z5,z6])],[(0,[z121,z2,z61,z4,z5,z6]),(0,[z1,z3,z4,z5,z753,z6]),(0,[z1,z2,z3,z4,z714,z6]),(0,[z319,z278,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z738,z51])]],
   [[(0,[z754,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z755,z5,z6]),(0,[z1,z756,z3,z4,z5,z6]),(0,[z1,z3,z4,z757,z5,z6]),(0,[z1,z2,z3,z758,z5,z6]),(0,[z2,z3,z4,z5,z6,z759]),(0,[z1,z760,z3,z4,z5,z6])],[(0,[z1,z761,z3,z4,z5,z6]),(0,[z1,z2,z91,z280,z5,z6]),(0,[z1,z2,z762,z4,z5,z6]),(0,[z763,z2,z3,z4,z5,z6]),(0,[z535,z1,z2,z4,z5,z6]),(0,[z246,z3,z4,z5,z334,z6]),(0,[z95,z1,z2,z3,z176,z5])],[(0,[z1,z2,z3,z4,z5,z764]),(0,[z1,z765,z3,z4,z5,z6]),(0,[z1,z2,z766,z4,z5,z6]),(0,[z1,z2,z3,z767,z5,z6]),(0,[z768,z2,z3,z392,z5,z6]),(0,[z351,z1,z2,z169,z4,z5]),(0,[z1,z769,z3,z4,z5,z6]),(1,[z1,z2,z3,z5,z715])],[(0,[z65,z267,z2,z3,z5,z6]),(0,[z2,z3,z29,z5,z527,z6]),(0,[z1,z137,z63,z138,z5,z6]),(0,[z770,z2,z3,z4,z5,z6]),(0,[z15,z254,z2,z3,z5,z6]),(0,[z2,z771,z3,z4,z5,z6]),(0,[z2,z3,z5,z6,z368,z548]),(0,[z1,z772,z3,z4,z5,z6])],[(0,[z1,z81,z3,z233,z5,z6]),(0,[z175,z2,z232,z29,z5,z6]),(0,[z773,z1,z12,z4,z5,z6]),(0,[z2,z3,z4,z774,z22,z6]),(0,[z1,z3,z4,z775,z5,z6]),(0,[z776,z2,z3,z4,z5,z6]),(0,[z69,z1,z2,z3,z5,z27])],[(0,[z777,z1,z2,z3,z5,z6]),(0,[z1,z778,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z774,z6]),(0,[z1,z4,z280,z409,z5,z6]),(0,[z1,z2,z397,z76,z5,z6])],[(0,[z1,z2,z3,z779,z5,z6]),(0,[z1,z2,z3,z780,z5,z6]),(0,[z1,z2,z3,z781,z5,z6]),(0,[z11,z431,z3,z4,z5,z6]),(0,[z2,z348,z4,z5,z46,z6]),(0,[z1,z3,z233,z5,z84,z6]),(0,[z1,z2,z782,z4,z5,z6]),(0,[z1,z3,z4,z64,z783,z6]),(0,[z144,z1,z2,z3,z4,z51]),(0,[z135,z224,z1,z3,z5,z6])],[(0,[z1,z2,z784,z4,z5,z6]),(0,[z2,z3,z4,z143,z406,z6]),(0,[z1,z2,z4,z5,z785,z6]),(0,[z224,z1,z3,z4,z5,z6]),(0,[z234,z74,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z786])]],
   [[(0,[z1,z2,z3,z787,z5,z6]),(0,[z121,z2,z690,z61,z5,z6]),(0,[z1,z3,z788,z4,z5,z6]),(1,[z2,z3,z4,z5,z743]),(0,[z1,z2,z3,z789,z5,z6]),(0,[z58,z1,z3,z392,z5,z6]),(0,[z1,z2,z790,z4,z5,z6])],[(0,[z1,z791,z3,z4,z5,z6]),(0,[z1,z2,z232,z4,z5,z6]),(0,[z45,z2,z348,z4,z5,z6]),(0,[z2,z3,z4,z5,z792,z6]),(0,[z1,z13,z3,z793,z5,z6])],[(0,[z2,z3,z29,z543,z5,z6]),(0,[z43,z1,z3,z4,z20,z6]),(0,[z1,z788,z232,z4,z5,z6]),(0,[z794,z2,z3,z4,z5,z6])],[(0,[z254,z44,z3,z4,z5,z6]),(0,[z535,z1,z2,z4,z178,z5])],[(0,[z1,z2,z12,z4,z5,z6]),(0,[z1,z795,z3,z4,z5,z6]),(0,[z1,z2,z197,z397,z5,z6]),(0,[z1,z2,z3,z5,z796,z6]),(0,[z1,z2,z3,z797,z5,z6]),(0,[z254,z207,z3,z82,z5,z6])],[(0,[z1,z549,z3,z4,z5,z6]),(0,[z1,z2,z798,z4,z5,z6]),(0,[z246,z2,z3,z4,z5,z6]),(0,[z160,z3,z29,z4,z5,z6]),(0,[z799,z2,z3,z4,z5,z6]),(0,[z800,z1,z2,z4,z5,z6]),(0,[z35,z291,z1,z2,z36,z6])],[(0,[z2,z3,z4,z5,z132,z41]),(0,[z1,z2,z801,z4,z5,z6]),(0,[z1,z2,z3,z802,z5,z6])],[(0,[z1,z3,z4,z5,z803,z6]),(0,[z225,z431,z3,z4,z5,z6]),(0,[z2,z348,z29,z4,z5,z6]),(0,[z2,z3,z4,z5,z804,z6]),(0,[z32,z1,z4,z280,z5,z6]),(0,[z805,z2,z3,z4,z5,z6]),(0,[z1,z2,z108,z5,z6,z504]),(0,[z1,z2,z3,z5,z806,z6]),(0,[z291,z1,z2,z48,z5,z6])]],
   [[(0,[z1,z807,z3,z4,z5,z6]),(0,[z620,z2,z61,z4,z5,z6]),(0,[z1,z13,z3,z538,z5,z6]),(0,[z1,z2,z3,z808,z5,z6]),(0,[z15,z1,z2,z282,z5,z6]),(0,[z1,z809,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z252]),(0,[z1,z2,z810,z4,z5,z6])],[(0,[z234,z2,z3,z4,z5,z6]),(0,[z89,z160,z1,z3,z5,z6]),(0,[z1,z811,z3,z4,z5,z6]),(0,[z812,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z64,z508,z6]),(0,[z144,z1,z149,z3,z4,z51]),(0,[z2,z3,z5,z6,z555,z252])],[(0,[z89,z1,z3,z151,z5,z6]),(0,[z813,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z814,z5,z6]),(0,[z35,z1,z2,z3,z36,z6])],[(0,[z2,z3,z4,z5,z147,z41]),(0,[z1,z3,z4,z5,z6,z815]),(0,[z254,z87,z2,z4,z5,z6]),(0,[z816,z1,z3,z4,z5,z6]),(0,[z8,z1,z3,z4,z5,z410]),(0,[z144,z2,z3,z4,z555,z51])],[(0,[z179,z44,z3,z4,z5,z6]),(0,[z1,z817,z3,z4,z5,z6]),(0,[z818,z1,z3,z4,z5,z6]),(0,[z40,z2,z3,z4,z5,z370]),(0,[z1,z2,z4,z5,z6,z819]),(0,[z15,z1,z2,z295,z5,z6])],[(0,[z820,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z821,z5,z6]),(0,[z1,z822,z3,z4,z5,z6]),(0,[z1,z823,z3,z4,z5,z6]),(0,[z1,z824,z3,z4,z5,z6]),(0,[z270,z1,z2,z3,z5,z324]),(0,[z2,z3,z4,z825,z5,z6]),(0,[z69,z291,z1,z2,z4,z5])],[(0,[z1,z2,z3,z5,z6,z826]),(0,[z140,z1,z2,z4,z5,z336]),(0,[z1,z827,z3,z4,z5,z6]),(0,[z35,z1,z2,z3,z354,z6]),(0,[z1,z3,z5,z6,z134,z252])],[(0,[z828,z2,z3,z4,z5,z6])]],
   [[(0,[z15,z1,z431,z3,z5,z6]),(0,[z1,z244,z3,z75,z5,z6]),(0,[z1,z2,z3,z5,z6,z829]),(0,[z1,z2,z384,z170,z5,z6]),(0,[z2,z3,z4,z5,z830,z6])],[(0,[z2,z807,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z831]),(0,[z832,z2,z3,z4,z5,z6]),(0,[z1,z2,z86,z9,z5,z6]),(0,[z135,z187,z2,z3,z5,z6]),(0,[z135,z2,z3,z5,z6,z555])],[(0,[z431,z3,z61,z4,z5,z6]),(0,[z833,z1,z2,z3,z5,z6]),(0,[z834,z1,z2,z3,z4,z6]),(0,[z1,z127,z3,z4,z462,z6]),(0,[z3,z4,z5,z6,z296,z88]),(0,[z183,z2,z4,z5,z6,z37])],[(0,[z2,z3,z29,z835,z5,z6]),(0,[z1,z836,z3,z4,z5,z6]),(0,[z1,z63,z4,z280,z5,z6]),(0,[z133,z307,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z119,z410]),(0,[z535,z2,z4,z5,z6,z555])],[(0,[z1,z2,z4,z5,z837,z6]),(0,[z2,z3,z4,z5,z6,z838])],[(0,[z1,z83,z3,z4,z5,z6]),(1,[z2,z839,z4,z5,z6]),(0,[z11,z2,z12,z4,z22,z6]),(0,[z1,z2,z3,z5,z840,z6]),(0,[z1,z2,z86,z4,z5,z6]),(0,[z351,z378,z1,z3,z4,z5]),(0,[z1,z2,z841,z4,z5,z6]),(0,[z35,z1,z3,z119,z36,z6])],[(0,[z254,z81,z3,z4,z5,z6]),(0,[z65,z160,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z842]),(0,[z11,z83,z3,z4,z5,z6]),(0,[z15,z68,z2,z4,z5,z6]),(0,[z1,z3,z4,z5,z334,z324]),(0,[z1,z2,z3,z240,z714,z6])],[(0,[z1,z843,z3,z4,z5,z6]),(0,[z8,z1,z3,z82,z5,z6]),(0,[z844,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z845])]],
   [[(0,[z28,z431,z3,z4,z5,z6]),(0,[z846,z1,z2,z4,z5,z6]),(0,[z2,z3,z4,z5,z847,z6]),(0,[z1,z2,z3,z848,z5,z6])],[(0,[z1,z849,z3,z4,z5,z6]),(0,[z15,z1,z2,z232,z5,z6]),(0,[z1,z2,z850,z4,z5,z6]),(0,[z1,z2,z86,z82,z5,z6]),(0,[z1,z2,z3,z4,z5,z851]),(0,[z1,z852,z3,z4,z5,z6]),(0,[z95,z1,z2,z3,z458,z5])],[(0,[z225,z2,z3,z4,z5,z705]),(0,[z853,z2,z3,z138,z5,z6]),(0,[z1,z2,z854,z4,z5,z6]),(0,[z2,z399,z4,z5,z152,z6]),(0,[z855,z2,z3,z4,z5,z6]),(0,[z35,z1,z42,z3,z36,z6]),(0,[z291,z1,z4,z5,z119,z6]),(0,[z69,z1,z2,z4,z5,z442]),(0,[z1,z4,z5,z6,z88,z37]),(0,[z144,z1,z2,z169,z4,z51])],[(0,[z856,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z857,z5,z6]),(0,[z1,z3,z4,z783,z84,z6])],[(0,[z65,z2,z348,z4,z5,z6]),(0,[z1,z85,z91,z108,z5,z6]),(0,[z858,z2,z3,z4,z5,z6]),(0,[z102,z1,z2,z456,z152,z6]),(0,[z1,z2,z18,z4,z5,z845])],[(0,[z125,z3,z4,z5,z6,z41]),(0,[z1,z307,z3,z4,z5,z6]),(0,[z1,z2,z3,z859,z5,z6]),(0,[z2,z860,z3,z4,z5,z6])],[(0,[z1,z2,z4,z861,z5,z6]),(0,[z2,z3,z4,z5,z6,z862]),(0,[z431,z3,z4,z5,z6,z41]),(0,[z1,z3,z4,z5,z863,z6]),(0,[z270,z1,z2,z3,z5,z6]),(0,[z864,z2,z3,z4,z5,z6]),(0,[z1,z865,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z866,z6])],[(0,[z1,z2,z312,z4,z5,z6]),(0,[z1,z3,z4,z867,z5,z6]),(0,[z1,z868,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z869]),(0,[z11,z125,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z482,z24]),(0,[z870,z2,z3,z4,z5,z6])]],
   [[(0,[z2,z12,z4,z5,z22,z6]),(0,[z1,z2,z3,z4,z5,z743]),(0,[z2,z3,z4,z5,z6,z871]),(0,[z43,z1,z3,z4,z84,z6]),(0,[z1,z3,z4,z5,z6,z134]),(0,[z1,z3,z872,z4,z5,z6])],[(0,[z120,z81,z3,z4,z5,z6]),(0,[z3,z4,z5,z6,z368,z94])],[(0,[z873,z1,z2,z4,z5,z6]),(0,[z1,z3,z82,z5,z306,z6]),(0,[z2,z3,z874,z233,z5,z6]),(0,[z351,z2,z3,z4,z5,z365]),(0,[z1,z2,z3,z4,z6,z738])],[(0,[z2,z3,z875,z4,z5,z6]),(0,[z1,z2,z3,z876,z5,z6]),(0,[z78,z1,z3,z82,z5,z6]),(0,[z1,z877,z3,z4,z5,z6]),(0,[z1,z244,z3,z9,z5,z10]),(0,[z878,z1,z3,z4,z5,z6])],[(0,[z1,z879,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z880]),(0,[z15,z1,z2,z367,z5,z6]),(0,[z1,z2,z3,z5,z6,z881])],[(0,[z882,z1,z2,z4,z5,z6]),(0,[z1,z883,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z884]),(0,[z8,z1,z3,z233,z5,z6]),(0,[z1,z2,z3,z885,z5,z6]),(1,[z1,z2,z4,z5,z845]),(0,[z69,z1,z2,z3,z48,z5]),(0,[z2,z4,z5,z6,z555,z560])],[(0,[z1,z81,z3,z392,z5,z6]),(0,[z21,z2,z633,z4,z5,z6]),(0,[z886,z2,z3,z4,z5,z6]),(0,[z1,z149,z3,z4,z5,z6]),(0,[z246,z2,z3,z5,z456,z6]),(0,[z351,z1,z2,z4,z76,z5]),(0,[z291,z8,z1,z4,z5,z6]),(0,[z2,z3,z887,z4,z5,z6])],[(0,[z1,z2,z888,z4,z5,z6]),(0,[z1,z3,z4,z5,z334,z6]),(0,[z207,z87,z1,z82,z5,z6]),(0,[z1,z2,z889,z4,z5,z6])]],
   [[(0,[z225,z125,z3,z4,z5,z6]),(0,[z1,z2,z3,z156,z5,z6]),(0,[z2,z3,z890,z4,z5,z6]),(0,[z102,z1,z4,z334,z152,z6]),(0,[z1,z891,z3,z4,z5,z6]),(0,[z95,z1,z2,z3,z5,z715])],[(0,[z1,z2,z3,z892,z5,z6]),(0,[z254,z431,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z893])],[(0,[z1,z2,z3,z894,z5,z6]),(0,[z510,z81,z3,z4,z5,z6]),(0,[z1,z895,z3,z4,z5,z6]),(0,[z1,z4,z5,z6,z134,z560])],[(0,[z2,z44,z12,z4,z5,z6]),(0,[z2,z61,z607,z4,z5,z6]),(0,[z15,z65,z2,z61,z5,z6]),(0,[z896,z1,z2,z3,z4,z6]),(0,[z1,z897,z3,z4,z5,z6]),(0,[z87,z1,z2,z4,z5,z6]),(0,[z87,z2,z4,z587,z5,z6]),(0,[z1,z2,z3,z9,z5,z631]),(0,[z663,z15,z1,z2,z5,z6]),(0,[z102,z378,z1,z4,z152,z6])],[],[(0,[z1,z2,z3,z4,z5,z898]),(0,[z234,z3,z4,z82,z5,z6]),(0,[z350,z2,z4,z5,z152,z6]),(0,[z140,z350,z2,z4,z5,z6]),(0,[z2,z3,z4,z899,z5,z6])],[(0,[z1,z2,z900,z4,z5,z6]),(0,[z1,z2,z901,z4,z5,z6]),(0,[z144,z535,z1,z2,z4,z5]),(0,[z1,z3,z4,z5,z902,z6])],[(0,[z2,z586,z61,z4,z5,z6]),(0,[z2,z12,z4,z5,z46,z6]),(0,[z903,z1,z2,z3,z4,z5]),(0,[z95,z1,z2,z3,z5,z284]),(0,[z904,z1,z2,z4,z5,z6]),(0,[z144,z1,z2,z3,z252,z51])]],
   [[(0,[z1,z2,z61,z397,z5,z6]),(0,[z1,z2,z905,z4,z5,z6]),(0,[z1,z2,z108,z138,z5,z6]),(0,[z1,z3,z4,z139,z5,z6]),(0,[z1,z278,z3,z4,z5,z6]),(0,[z906,z2,z3,z4,z5,z6]),(0,[z907,z1,z3,z4,z5,z6])],[(0,[z32,z1,z3,z233,z5,z6]),(0,[z908,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z715])],[(0,[z7,z2,z3,z4,z5,z6]),(0,[z350,z2,z3,z4,z5,z6]),(0,[z2,z3,z621,z4,z5,z46]),(0,[z1,z2,z3,z4,z5,z909]),(0,[z1,z2,z3,z4,z5,z910]),(0,[z43,z1,z3,z233,z84,z6]),(0,[z144,z1,z2,z3,z170,z51])],[(0,[z160,z1,z3,z690,z5,z6]),(0,[z1,z2,z3,z4,z5,z911]),(0,[z207,z1,z3,z793,z5,z6]),(0,[z912,z2,z3,z4,z5,z6])],[(0,[z913,z2,z3,z4,z5,z6]),(0,[z1,z914,z3,z4,z5,z6]),(0,[z1,z2,z18,z4,z5,z631]),(0,[z102,z1,z2,z4,z733,z6]),(0,[z915,z1,z3,z4,z5,z6])],[(0,[z1,z2,z839,z4,z5,z6]),(0,[z207,z1,z3,z233,z5,z6]),(0,[z1,z2,z3,z916,z5,z6]),(0,[z1,z917,z3,z4,z5,z6]),(0,[z918,z2,z3,z4,z5,z6])],[(0,[z15,z2,z399,z4,z5,z6]),(0,[z15,z1,z3,z139,z5,z6]),(0,[z351,z270,z1,z2,z3,z5])],[(0,[z125,z3,z4,z143,z5,z6])]],
   [[(0,[z274,z1,z3,z82,z5,z6]),(0,[z1,z2,z919,z4,z5,z6]),(0,[z154,z2,z197,z4,z5,z6]),(0,[z431,z3,z4,z143,z5,z6]),(0,[z1,z920,z3,z4,z5,z6]),(0,[z2,z12,z29,z4,z5,z6]),(0,[z225,z2,z312,z4,z5,z46]),(0,[z1,z3,z4,z921,z5,z6]),(0,[z58,z1,z3,z4,z5,z467]),(0,[z15,z2,z118,z4,z5,z6]),(0,[z1,z2,z103,z4,z76,z6])],[(0,[z1,z3,z4,z922,z5,z6]),(0,[z634,z1,z3,z4,z84,z6])],[(0,[z1,z2,z923,z4,z5,z6]),(0,[z924,z2,z3,z4,z5,z6]),(0,[z2,z3,z925,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z926]),(0,[z1,z2,z384,z176,z5,z6])],[(0,[z120,z2,z12,z4,z5,z6]),(0,[z1,z91,z108,z409,z5,z6]),(0,[z1,z927,z3,z4,z5,z6])],[(0,[z1,z3,z4,z5,z928,z6]),(0,[z929,z1,z3,z4,z5,z6]),(0,[z186,z2,z3,z4,z5,z6]),(0,[z930,z2,z3,z4,z5,z6]),(0,[z1,z931,z3,z4,z5,z6]),(0,[z932,z2,z3,z4,z5,z6]),(0,[z166,z8,z3,z4,z5,z6])],[(0,[z81,z431,z3,z4,z5,z6]),(0,[z1,z3,z4,z933,z5,z6]),(0,[z2,z3,z690,z118,z5,z6]),(0,[z319,z2,z3,z4,z5,z6]),(0,[z45,z2,z3,z4,z447,z6]),(0,[z32,z68,z191,z4,z5,z6]),(0,[z934,z1,z2,z3,z4,z5]),(0,[z1,z63,z736,z4,z5,z6]),(0,[z15,z1,z2,z280,z5,z6]),(0,[z1,z2,z4,z5,z6,z935]),(0,[z1,z936,z3,z4,z5,z6])],[(0,[z166,z2,z3,z4,z5,z6]),(0,[z937,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z6,z938]),(0,[z939,z1,z2,z3,z5,z6]),(0,[z2,z3,z940,z392,z5,z6]),(0,[z1,z2,z941,z4,z5,z6])],[(0,[z120,z807,z3,z4,z5,z6]),(0,[z1,z3,z202,z82,z5,z6]),(0,[z1,z2,z3,z4,z178,z738])]],
   [[(0,[z942,z2,z3,z4,z5,z6]),(0,[z323,z1,z3,z82,z5,z6]),(0,[z943,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z944,z5,z6])],[(0,[z1,z945,z3,z4,z5,z6]),(0,[z68,z74,z3,z4,z5,z6]),(0,[z32,z1,z4,z409,z5,z6]),(0,[z1,z3,z139,z5,z36,z6]),(0,[z946,z1,z2,z4,z5,z6])],[(0,[z2,z3,z4,z143,z6,z23]),(0,[z1,z2,z947,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z948]),(0,[z2,z86,z4,z5,z6,z296])],[(0,[z65,z231,z3,z342,z5,z6]),(0,[z225,z2,z348,z4,z5,z46]),(0,[z69,z1,z2,z3,z75,z5]),(0,[z1,z2,z18,z169,z4,z5]),(0,[z187,z2,z4,z5,z6,z560])],[(0,[z45,z2,z3,z4,z143,z6]),(0,[z40,z125,z3,z4,z5,z41]),(0,[z949,z2,z3,z4,z5,z6]),(0,[z950,z2,z3,z4,z5,z6]),(0,[z1,z127,z3,z4,z565,z6])],[(0,[z65,z2,z3,z526,z5,z6]),(0,[z1,z951,z3,z4,z5,z6]),(0,[z1,z952,z3,z4,z5,z6]),(0,[z1,z2,z736,z4,z5,z6]),(0,[z953,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z954,z5,z6]),(0,[z207,z1,z280,z82,z5,z6]),(0,[z1,z2,z955,z4,z5,z6]),(0,[z1,z2,z956,z4,z5,z6])],[(0,[z120,z188,z3,z4,z5,z6]),(0,[z957,z2,z3,z4,z5,z6])],[(0,[z1,z2,z958,z4,z5,z6]),(0,[z1,z2,z4,z5,z959,z6]),(0,[z1,z2,z3,z4,z5,z960]),(0,[z1,z244,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z961]),(0,[z186,z2,z384,z4,z5,z6])]],
   [[(0,[z81,z807,z3,z4,z5,z6]),(0,[z65,z2,z3,z342,z5,z6]),(0,[z15,z1,z2,z352,z5,z6]),(0,[z1,z2,z962,z4,z5,z6]),(0,[z1,z2,z86,z48,z5,z6]),(0,[z95,z1,z2,z3,z5,z27]),(0,[z144,z535,z1,z2,z4,z51]),(0,[z963,z1,z3,z4,z5,z6])],[(0,[z21,z2,z197,z4,z5,z6]),(0,[z1,z2,z690,z108,z5,z6]),(0,[z2,z197,z839,z4,z5,z6]),(0,[z2,z3,z744,z138,z5,z6]),(0,[z1,z2,z3,z964,z5,z6]),(0,[z1,z3,z965,z4,z5,z6]),(0,[z135,z1,z2,z5,z6,z560])],[(0,[z1,z2,z966,z4,z5,z6]),(0,[z32,z71,z191,z4,z5,z6]),(0,[z967,z2,z3,z4,z5,z6]),(0,[z1,z968,z3,z4,z5,z6]),(0,[z1,z2,z4,z733,z152,z6]),(0,[z1,z307,z18,z4,z5,z19]),(0,[z144,z1,z278,z3,z4,z51])],[(0,[z68,z2,z3,z4,z5,z6]),(1,[z2,z3,z835,z5,z6]),(0,[z1,z2,z969,z12,z5,z6]),(0,[z1,z2,z3,z4,z5,z970]),(0,[z1,z2,z4,z76,z733,z6]),(0,[z1,z971,z3,z4,z5,z6]),(0,[z144,z1,z2,z4,z560,z51])],[(0,[z157,z2,z3,z4,z5,z6]),(0,[z225,z2,z3,z4,z5,z277]),(0,[z972,z1,z2,z4,z5,z6]),(0,[z40,z2,z12,z4,z5,z6]),(0,[z1,z973,z3,z4,z5,z6]),(0,[z225,z2,z3,z4,z5,z46]),(0,[z1,z974,z3,z4,z5,z6]),(0,[z183,z3,z4,z5,z6,z88])],[(0,[z649,z2,z3,z4,z22,z6])],[(0,[z15,z1,z2,z471,z5,z6]),(0,[z1,z2,z975,z4,z5,z6]),(0,[z378,z3,z4,z5,z365,z6]),(0,[z1,z2,z3,z5,z714,z6])],[(0,[z976,z1,z2,z4,z5,z6]),(0,[z1,z977,z3,z4,z5,z6]),(0,[z1,z3,z735,z4,z5,z6]),(0,[z1,z74,z3,z4,z5,z14])]],
   [[(0,[z2,z3,z4,z5,z6,z296]),(0,[z1,z2,z978,z4,z5,z6]),(0,[z7,z127,z3,z4,z64,z6]),(0,[z15,z1,z2,z481,z5,z6]),(0,[z35,z1,z2,z3,z714,z6]),(0,[z979,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z980,z5,z6])],[(0,[z1,z264,z3,z4,z5,z6]),(0,[z121,z151,z61,z4,z5,z6]),(0,[z175,z2,z3,z835,z5,z6]),(0,[z1,z127,z3,z4,z64,z6]),(0,[z981,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z982,z5,z6]),(0,[z1,z2,z169,z170,z5,z6]),(0,[z224,z1,z4,z5,z6,z560])],[(0,[z983,z1,z2,z3,z4,z5]),(0,[z2,z3,z4,z5,z46,z316]),(0,[z1,z137,z736,z4,z5,z6]),(0,[z984,z2,z3,z4,z5,z6]),(0,[z15,z1,z2,z487,z5,z6]),(0,[z351,z1,z3,z4,z5,z334]),(0,[z1,z2,z3,z9,z5,z10]),(0,[z520,z95,z1,z2,z3,z5])],[(0,[z1,z2,z4,z5,z6,z985]),(0,[z247,z2,z197,z4,z5,z6]),(0,[z1,z3,z4,z5,z986,z6]),(0,[z987,z1,z2,z3,z5,z6]),(0,[z15,z1,z2,z491,z5,z6]),(0,[z988,z2,z3,z4,z5,z6]),(0,[z844,z1,z2,z392,z5,z6]),(0,[z1,z2,z108,z989,z5,z6])],[(0,[z45,z2,z3,z4,z774,z6]),(0,[z1,z74,z3,z4,z5,z990]),(0,[z1,z4,z5,z119,z442,z6])],[(0,[z45,z2,z12,z4,z5,z6]),(0,[z2,z4,z280,z587,z5,z6]),(0,[z1,z2,z3,z991,z5,z6]),(0,[z291,z166,z2,z4,z5,z6])],[(0,[z628,z1,z2,z4,z152,z6]),(0,[z1,z2,z3,z4,z5,z992]),(0,[z1,z2,z3,z993,z5,z6]),(0,[z102,z351,z1,z2,z4,z5]),(0,[z2,z3,z4,z5,z994,z6]),(0,[z133,z2,z18,z4,z5,z19]),(0,[z2,z4,z5,z488,z442,z6])],[(0,[z1,z995,z3,z4,z5,z6]),(0,[z32,z1,z606,z4,z5,z6]),(0,[z1,z13,z3,z584,z5,z6]),(0,[z996,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z64,z6,z682]),(0,[z997,z1,z3,z4,z5,z6]),(0,[z1,z998,z3,z4,z5,z6]),(0,[z102,z1,z2,z4,z239,z6]),(0,[z140,z1,z2,z4,z346,z5])]],
   [[(0,[z1,z999,z3,z4,z5,z6]),(0,[z1000,z2,z3,z4,z5,z6]),(0,[z1,z3,z75,z793,z5,z6]),(0,[z58,z59,z3,z4,z5,z24]),(0,[z2,z3,z4,z5,z6,z1001]),(0,[z1,z1002,z3,z4,z5,z6]),(0,[z1,z2,z397,z5,z6,z195])],[(0,[z1003,z1,z2,z3,z5,z6]),(0,[z246,z2,z61,z4,z5,z6]),(0,[z1,z3,z75,z5,z500,z6]),(0,[z1,z2,z3,z240,z289,z6]),(0,[z1004,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z178,z703])],[(0,[z81,z3,z4,z111,z5,z6]),(0,[z1,z2,z3,z5,z1005,z6]),(0,[z1,z2,z3,z5,z6,z1006]),(0,[z32,z1,z3,z138,z5,z6]),(0,[z1,z3,z75,z233,z5,z6]),(0,[z105,z140,z1,z2,z4,z5]),(0,[z1,z42,z3,z5,z36,z6]),(0,[z35,z69,z1,z2,z3,z36]),(0,[z166,z2,z4,z5,z442,z6])],[(0,[z1,z2,z1007,z4,z5,z6]),(0,[z32,z1,z3,z392,z5,z6]),(0,[z1008,z1,z2,z4,z5,z6])],[(0,[z1,z3,z4,z1009,z5,z6]),(0,[z1,z417,z3,z75,z5,z6]),(0,[z1,z2,z3,z1010,z5,z6])],[(0,[z1,z2,z3,z1011,z5,z6]),(0,[z160,z120,z3,z4,z5,z6]),(0,[z1,z2,z3,z1012,z5,z6]),(0,[z65,z2,z3,z835,z5,z6]),(0,[z2,z3,z4,z5,z6,z1013]),(0,[z1,z2,z1014,z4,z5,z6]),(0,[z1015,z1,z2,z3,z5,z6])],[(0,[z2,z61,z4,z5,z66,z6]),(0,[z1,z2,z4,z280,z5,z6]),(0,[z1,z2,z3,z4,z5,z990]),(0,[z1,z2,z3,z1016,z5,z6]),(0,[z95,z1,z3,z139,z5,z6])],[(0,[z207,z1,z3,z392,z5,z6]),(0,[z1,z3,z4,z5,z1017,z6])]],
   [[(0,[z1,z2,z690,z232,z5,z6]),(0,[z11,z2,z3,z4,z444,z6]),(0,[z1,z2,z4,z5,z1018,z6]),(0,[z1,z2,z4,z5,z1019,z6])],[(0,[z1,z2,z1020,z4,z5,z6]),(0,[z1,z1021,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1022]),(0,[z1,z3,z75,z5,z6,z659]),(0,[z1023,z1,z2,z3,z5,z6]),(0,[z1,z3,z4,z5,z1024,z6]),(0,[z1,z2,z91,z989,z5,z6]),(0,[z1,z2,z4,z5,z93,z195])],[(0,[z121,z2,z839,z4,z5,z6]),(0,[z1,z1025,z3,z4,z5,z6]),(0,[z225,z83,z3,z4,z5,z6]),(0,[z1,z137,z4,z409,z5,z6]),(0,[z1,z74,z3,z4,z5,z306]),(0,[z1,z2,z3,z1026,z5,z6]),(0,[z58,z234,z3,z4,z5,z24]),(0,[z2,z18,z399,z4,z5,z19]),(0,[z1027,z2,z3,z4,z5,z6])],[(0,[z133,z2,z348,z4,z5,z6]),(0,[z1,z63,z4,z5,z6,z605]),(0,[z1,z3,z4,z793,z5,z6]),(0,[z1,z2,z3,z9,z5,z495])],[(0,[z2,z294,z3,z4,z5,z6]),(0,[z1028,z1,z2,z3,z5,z6]),(0,[z1029,z1,z232,z4,z5,z6]),(0,[z1,z163,z3,z75,z5,z6]),(0,[z69,z8,z1,z3,z4,z5])],[(0,[z269,z81,z3,z4,z5,z6]),(0,[z2,z839,z61,z4,z5,z6]),(0,[z21,z431,z3,z4,z5,z6]),(1,[z1,z736,z4,z5,z6]),(0,[z102,z1,z2,z397,z5,z6]),(0,[z1,z2,z3,z4,z5,z324]),(0,[z144,z135,z1,z2,z3,z5])],[(0,[z28,z807,z3,z4,z5,z6]),(0,[z2,z3,z835,z342,z5,z6]),(0,[z1030,z2,z3,z4,z5,z6]),(0,[z95,z1,z2,z3,z5,z437]),(0,[z1,z2,z1031,z4,z5,z6])],[(0,[z40,z2,z3,z4,z5,z578]),(0,[z1,z2,z1032,z4,z5,z6]),(0,[z286,z1,z3,z4,z5,z24]),(0,[z15,z350,z2,z4,z5,z6]),(0,[z1,z307,z3,z5,z6,z548])]],
   [[(0,[z160,z1,z108,z4,z5,z6]),(0,[z40,z2,z3,z4,z5,z743]),(0,[z32,z1,z330,z4,z5,z6]),(0,[z378,z246,z3,z4,z5,z6]),(0,[z244,z3,z4,z5,z6,z296])],[(0,[z65,z2,z3,z124,z5,z6]),(0,[z1,z2,z3,z5,z6,z1033]),(0,[z1,z91,z3,z139,z5,z6]),(0,[z35,z69,z1,z2,z3,z5]),(0,[z2,z3,z4,z5,z6,z1034]),(0,[z1,z244,z4,z5,z6,z37])],[(0,[z1,z2,z3,z1035,z5,z6]),(0,[z1036,z1,z2,z3,z5,z6]),(0,[z207,z1,z3,z82,z5,z6]),(0,[z2,z3,z4,z5,z365,z324]),(0,[z69,z1,z2,z3,z176,z5])],[(0,[z1,z2,z3,z835,z5,z6]),(0,[z1,z2,z969,z3,z5,z6]),(0,[z1037,z2,z3,z4,z5,z6]),(0,[z35,z1,z2,z86,z5,z6]),(0,[z1,z3,z4,z5,z6,z1038])],[(0,[z514,z2,z3,z4,z5,z6]),(0,[z133,z2,z3,z4,z5,z6]),(0,[z2,z3,z839,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1039]),(0,[z1040,z2,z3,z4,z5,z6]),(0,[z291,z1,z2,z5,z6,z27])],[(0,[z1,z2,z348,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z1041]),(0,[z225,z2,z3,z4,z5,z743]),(0,[z1,z2,z3,z310,z5,z6]),(0,[z1042,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z783,z6]),(0,[z1043,z1,z2,z3,z4,z5]),(0,[z1,z2,z18,z5,z19,z548]),(0,[z1,z2,z3,z48,z714,z6])],[(0,[z1,z2,z3,z4,z5,z1044]),(0,[z1,z1045,z3,z4,z5,z6]),(0,[z773,z1,z3,z4,z5,z6]),(0,[z40,z549,z3,z4,z5,z41]),(0,[z254,z32,z3,z4,z5,z6]),(0,[z32,z1,z661,z4,z5,z6]),(0,[z1,z2,z3,z9,z176,z5])],[(0,[z68,z3,z4,z82,z5,z6]),(0,[z2,z1046,z3,z4,z5,z6]),(0,[z2,z91,z118,z108,z5,z6]),(0,[z2,z3,z4,z5,z6,z1047]),(0,[z1048,z2,z3,z4,z5,z6])]],
   [[(0,[z32,z1,z668,z4,z5,z6]),(0,[z2,z1049,z3,z4,z5,z6]),(0,[z246,z2,z197,z4,z5,z6]),(0,[z1050,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z48,z359,z6])],[(0,[z1,z231,z3,z4,z5,z6]),(0,[z1,z3,z151,z690,z5,z6]),(0,[z175,z2,z3,z29,z5,z6]),(0,[z1,z3,z4,z5,z6,z1051]),(0,[z2,z3,z4,z143,z774,z6]),(0,[z294,z3,z4,z82,z5,z6])],[(0,[z285,z2,z3,z4,z5,z41]),(0,[z1,z2,z1052,z4,z5,z6]),(0,[z1,z1053,z3,z4,z5,z6]),(0,[z1054,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z1055,z5,z6]),(0,[z1,z2,z3,z5,z1056,z6]),(0,[z1,z1057,z3,z4,z5,z6]),(0,[z1,z149,z169,z4,z5,z6])],[(0,[z1,z2,z3,z1058,z5,z6]),(0,[z1,z3,z4,z5,z6,z1059]),(0,[z318,z2,z197,z4,z5,z6]),(0,[z1,z1060,z3,z4,z5,z6]),(0,[z43,z68,z3,z4,z5,z6]),(0,[z1,z3,z736,z4,z5,z6]),(0,[z2,z3,z4,z5,z1061,z6]),(0,[z2,z3,z4,z5,z6,z1062]),(0,[z133,z2,z3,z5,z6,z548])],[(0,[z1063,z2,z3,z4,z5,z6]),(0,[z1064,z2,z3,z4,z5,z6]),(0,[z1,z1065,z3,z4,z5,z6]),(0,[z1,z149,z384,z4,z5,z6])],[(0,[z160,z68,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1066]),(0,[z1,z2,z4,z5,z6,z1067]),(0,[z1,z2,z3,z4,z5,z1068])],[(0,[z1,z2,z3,z4,z5,z6]),(0,[z807,z44,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z1069,z6]),(0,[z1,z3,z4,z5,z6,z1070]),(0,[z1,z2,z3,z4,z5,z1071]),(1,[z1,z2,z4,z733,z6]),(0,[z1,z2,z4,z76,z6,z258]),(0,[z1,z2,z4,z5,z845,z195])],[(0,[z71,z2,z3,z4,z5,z6]),(0,[z1,z736,z191,z4,z5,z6]),(0,[z1,z3,z4,z64,z304,z6]),(0,[z1,z580,z3,z75,z5,z6]),(0,[z35,z1,z2,z3,z598,z6]),(0,[z135,z1,z2,z3,z5,z6])]],
   [[(0,[z1,z2,z1072,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1073])],[(0,[z120,z68,z3,z4,z5,z6]),(0,[z1074,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z1075,z5,z6]),(0,[z1,z2,z3,z4,z5,z1076]),(0,[z1077,z2,z3,z4,z5,z6]),(0,[z166,z2,z3,z4,z5,z410]),(0,[z1,z3,z4,z5,z6,z1078])],[(0,[z68,z3,z4,z5,z6,z24]),(0,[z1079,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z260,z27]),(0,[z1,z2,z3,z1080,z5,z6]),(0,[z1,z18,z4,z5,z19,z94])],[(0,[z2,z3,z4,z5,z365,z6]),(0,[z32,z1,z694,z4,z5,z6]),(0,[z358,z1,z3,z82,z5,z6]),(0,[z234,z3,z4,z5,z6,z24]),(0,[z291,z2,z4,z5,z488,z6]),(0,[z520,z1,z2,z3,z36,z6]),(0,[z1,z2,z169,z176,z5,z6])],[(0,[z1,z2,z4,z5,z6,z1081]),(0,[z1,z2,z1082,z4,z5,z6]),(0,[z1083,z2,z3,z4,z5,z6]),(0,[z294,z3,z4,z5,z6,z24]),(0,[z1,z1084,z3,z4,z5,z6])],[(0,[z21,z83,z3,z4,z5,z6]),(0,[z1085,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z1086,z5,z6]),(0,[z1,z2,z3,z5,z6,z548]),(0,[z1087,z2,z3,z4,z5,z6])],[(0,[z1088,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1089]),(0,[z43,z1,z3,z4,z223,z6]),(1,[z1,z3,z4,z5,z990]),(0,[z1090,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z1091,z5,z6]),(0,[z1,z278,z384,z4,z5,z6]),(0,[z135,z535,z1,z2,z5,z6])],[(0,[z144,z135,z1,z2,z3,z51])]],
   [[(0,[z1092,z2,z3,z4,z5,z6]),(0,[z1,z63,z3,z233,z5,z6]),(0,[z43,z234,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1093]),(0,[z1,z3,z397,z5,z6,z94]),(0,[z535,z224,z1,z4,z5,z6]),(0,[z1,z1094,z3,z4,z5,z6])],[(0,[z2,z197,z348,z4,z5,z6]),(0,[z1095,z1,z2,z4,z5,z6]),(0,[z1,z2,z384,z4,z5,z6]),(0,[z270,z2,z3,z5,z365,z6]),(0,[z378,z1,z3,z4,z5,z324]),(0,[z270,z1,z2,z76,z5,z6]),(0,[z69,z1,z2,z3,z9,z5]),(0,[z1,z86,z4,z5,z6,z88]),(0,[z135,z1,z2,z3,z178,z5])],[(0,[z1096,z1,z3,z4,z5,z6]),(0,[z464,z1,z3,z82,z5,z6]),(0,[z15,z1,z2,z138,z5,z6]),(0,[z1097,z2,z3,z4,z5,z6]),(0,[z1,z551,z3,z82,z5,z6]),(0,[z1,z3,z4,z5,z6,z1098]),(0,[z1099,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z1100,z5,z6]),(0,[z1,z3,z4,z409,z5,z6]),(0,[z1,z244,z3,z392,z5,z6]),(0,[z1,z2,z3,z4,z5,z1101]),(0,[z1102,z2,z3,z4,z5,z6]),(0,[z1,z307,z3,z397,z5,z6]),(0,[z35,z1,z2,z3,z410,z36])],[(0,[z234,z13,z3,z4,z5,z6]),(0,[z1,z3,z75,z392,z5,z6]),(0,[z2,z1103,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z14,z990]),(0,[z1,z2,z4,z5,z19,z845])],[(0,[z422,z44,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z560]),(0,[z1,z2,z18,z4,z5,z673]),(0,[z2,z3,z4,z5,z6,z1104])],[(0,[z1,z2,z3,z4,z5,z1105]),(0,[z628,z2,z3,z4,z22,z6]),(0,[z21,z125,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1106]),(0,[z1,z2,z3,z793,z5,z6]),(0,[z127,z294,z3,z4,z64,z6]),(0,[z58,z1,z3,z4,z5,z24]),(0,[z1,z2,z3,z5,z456,z324]),(0,[z144,z319,z2,z3,z4,z51])],[(0,[z418,z2,z3,z4,z5,z6]),(0,[z2,z3,z399,z4,z5,z6]),(0,[z351,z1,z2,z197,z4,z5]),(0,[z1107,z2,z3,z4,z5,z6]),(0,[z102,z246,z2,z4,z152,z6]),(0,[z1,z2,z1108,z4,z5,z6]),(0,[z535,z1,z4,z5,z6,z134])]],
   [[(0,[z120,z652,z3,z4,z5,z6]),(0,[z1,z2,z3,z1109,z5,z6]),(0,[z2,z3,z4,z5,z1110,z6]),(0,[z1,z2,z3,z233,z5,z6]),(0,[z186,z2,z169,z4,z5,z6]),(0,[z186,z2,z3,z170,z5,z6]),(0,[z1,z2,z3,z1111,z5,z6])],[(0,[z2,z3,z118,z4,z5,z6]),(0,[z1,z1112,z3,z4,z5,z6]),(0,[z15,z1,z3,z409,z5,z6]),(0,[z69,z2,z3,z4,z5,z488])],[(0,[z1,z2,z3,z4,z6,z1113]),(0,[z254,z2,z4,z280,z5,z6]),(0,[z1,z127,z3,z4,z783,z6]),(0,[z1114,z2,z3,z4,z5,z6]),(0,[z1115,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z1116,z5,z6]),(0,[z1,z2,z821,z348,z5,z6]),(0,[z1074,z2,z3,z233,z5,z6]),(0,[z1,z74,z3,z392,z5,z14]),(0,[z1,z3,z4,z1117,z5,z6]),(0,[z1,z2,z4,z5,z19,z577]),(0,[z144,z1,z2,z3,z4,z239]),(0,[z35,z2,z3,z488,z36,z6]),(0,[z319,z2,z384,z4,z5,z6]),(0,[z535,z1,z2,z5,z6,z252])],[(0,[z21,z2,z630,z4,z5,z6]),(0,[z65,z431,z3,z342,z5,z6]),(0,[z1,z2,z280,z138,z5,z6]),(0,[z13,z294,z3,z4,z5,z6]),(0,[z43,z294,z3,z4,z5,z6]),(0,[z1,z2,z989,z16,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1118]),(1,[z1,z3,z4,z783,z6]),(0,[z2,z18,z4,z5,z19,z368]),(0,[z291,z1,z2,z9,z5,z6])],[(0,[z2,z3,z4,z5,z6,z1119]),(0,[z1,z244,z3,z82,z5,z6]),(0,[z1,z2,z3,z574,z5,z10])],[(0,[z1,z2,z3,z1120,z5,z6]),(0,[z2,z3,z4,z5,z6,z1121]),(0,[z133,z3,z4,z5,z6,z94]),(0,[z133,z2,z3,z397,z5,z6]),(0,[z183,z2,z86,z4,z5,z6])]],
   [[(0,[z59,z2,z3,z4,z5,z6]),(0,[z144,z186,z2,z3,z4,z51])],[(0,[z175,z2,z3,z118,z5,z6]),(0,[z1,z1122,z3,z4,z5,z6]),(0,[z291,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z989,z5,z6]),(0,[z224,z1,z3,z5,z6,z252])],[(0,[z120,z595,z3,z4,z5,z6]),(0,[z1123,z1,z2,z4,z5,z6]),(0,[z378,z1,z3,z4,z5,z6]),(0,[z1,z3,z1124,z4,z5,z6]),(0,[z1125,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z990,z24]),(0,[z1,z2,z4,z5,z442,z6]),(0,[z1,z1126,z3,z4,z5,z6]),(0,[z1,z1127,z3,z4,z5,z6]),(0,[z2,z3,z9,z5,z10,z296])],[(0,[z246,z2,z12,z4,z5,z6]),(0,[z1,z3,z4,z5,z583,z24]),(0,[z1128,z2,z3,z4,z5,z6]),(0,[z102,z351,z1,z2,z4,z152]),(0,[z105,z1,z2,z4,z152,z6]),(1,[z1,z2,z3,z714,z6]),(0,[z69,z166,z2,z3,z4,z5]),(0,[z8,z3,z4,z5,z488,z6]),(0,[z535,z187,z2,z4,z5,z6])],[(0,[z2,z44,z348,z4,z5,z6]),(0,[z133,z2,z197,z4,z5,z6]),(0,[z2,z3,z4,z835,z5,z6]),(0,[z175,z2,z204,z29,z5,z6]),(0,[z1129,z2,z3,z4,z5,z6]),(0,[z1,z1130,z3,z4,z5,z6]),(0,[z157,z2,z91,z108,z5,z6])],[(0,[z351,z1,z2,z61,z4,z5]),(0,[z1,z2,z4,z5,z6,z1131])],[(0,[z285,z1,z3,z4,z5,z24]),(0,[z1029,z1,z3,z4,z5,z6]),(0,[z1,z1132,z3,z4,z5,z6]),(0,[z1,z3,z793,z82,z5,z6]),(0,[z1,z2,z4,z5,z1133,z6]),(0,[z1,z2,z3,z4,z5,z1134]),(0,[z1135,z2,z3,z4,z5,z6]),(0,[z351,z1,z2,z18,z4,z5])],[(0,[z44,z3,z4,z5,z6,z644]),(0,[z1,z2,z3,z1136,z5,z6]),(0,[z43,z1,z3,z4,z472,z6]),(0,[z1,z1137,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z456,z6]),(0,[z1,z2,z9,z5,z10,z37]),(0,[z2,z3,z4,z5,z1138,z6])]],
   [[(0,[z1,z2,z4,z5,z1139,z6]),(0,[z11,z2,z3,z4,z57,z6]),(0,[z1,z2,z4,z5,z6,z37]),(0,[z2,z3,z1140,z4,z5,z6]),(0,[z270,z378,z1,z3,z5,z6]),(0,[z144,z187,z2,z3,z4,z51])],[(0,[z1,z2,z204,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z94]),(0,[z1,z2,z3,z4,z5,z1141]),(0,[z1,z2,z3,z397,z5,z6]),(0,[z2,z118,z108,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z845]),(0,[z144,z1,z2,z3,z176,z51]),(0,[z224,z187,z3,z4,z5,z6])],[(0,[z121,z2,z348,z4,z5,z6]),(0,[z1,z2,z621,z4,z5,z19]),(0,[z2,z197,z4,z5,z6,z677]),(0,[z1,z2,z1142,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1143]),(0,[z234,z3,z4,z64,z5,z6]),(0,[z1144,z2,z3,z4,z5,z6]),(0,[z1145,z2,z3,z4,z5,z6])],[(0,[z11,z2,z3,z4,z66,z6]),(0,[z1,z1146,z3,z4,z5,z6]),(0,[z187,z3,z4,z5,z6,z134])],[(0,[z1,z1147,z3,z4,z5,z6]),(0,[z1,z2,z3,z1148,z5,z6]),(0,[z35,z1,z2,z442,z36,z6]),(0,[z1,z149,z3,z176,z5,z6]),(0,[z144,z1,z3,z4,z134,z51]),(0,[z1,z2,z3,z5,z1149,z6])],[(0,[z1,z2,z4,z5,z1150,z6]),(0,[z1,z2,z1151,z4,z5,z6]),(0,[z21,z2,z839,z4,z5,z6]),(0,[z65,z2,z3,z118,z5,z6]),(0,[z1,z2,z1152,z4,z5,z6]),(0,[z291,z1,z2,z75,z5,z6]),(0,[z351,z1,z2,z3,z5,z456]),(0,[z1,z2,z4,z5,z6,z1153]),(0,[z1,z2,z3,z9,z5,z715])],[(0,[z1154,z1,z348,z4,z5,z6]),(0,[z1,z2,z3,z1155,z5,z6]),(0,[z1156,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z1157,z5,z6])],[(0,[z1,z2,z1158,z4,z5,z6]),(1,[z1,z2,z989,z5,z6]),(0,[z350,z2,z4,z5,z19,z6]),(0,[z35,z8,z1,z3,z36,z6]),(0,[z1159,z1,z3,z4,z5,z6])]],
   [[(0,[z28,z68,z3,z4,z5,z6]),(0,[z21,z2,z347,z4,z5,z6]),(1,[z2,z3,z4,z774,z6]),(0,[z45,z83,z3,z4,z143,z6]),(0,[z1,z74,z3,z4,z5,z325]),(0,[z1,z42,z91,z3,z5,z6]),(0,[z102,z270,z1,z2,z152,z6]),(0,[z102,z1,z2,z4,z324,z152]),(0,[z1160,z1,z3,z4,z5,z6]),(0,[z166,z3,z4,z5,z119,z6]),(0,[z69,z1,z3,z4,z5,z119]),(0,[z1,z3,z9,z139,z5,z10])],[(0,[z1161,z1,z2,z3,z4,z5]),(0,[z1,z836,z12,z4,z5,z6]),(0,[z1,z3,z4,z5,z783,z6]),(0,[z1,z2,z3,z48,z6,z492]),(0,[z1,z2,z3,z4,z5,z715]),(0,[z1,z2,z5,z6,z560,z252])],[(0,[z1,z1162,z3,z4,z5,z6]),(0,[z1163,z2,z3,z4,z5,z6])],[(0,[z2,z61,z4,z5,z277,z6]),(0,[z225,z2,z3,z4,z5,z609]),(0,[z2,z3,z4,z5,z1164,z6]),(0,[z1165,z2,z3,z4,z5,z6]),(0,[z1,z2,z18,z4,z5,z19]),(0,[z1,z1166,z3,z4,z5,z6]),(0,[z144,z1,z2,z3,z4,z738])],[(0,[z120,z2,z348,z4,z5,z6]),(0,[z1167,z1,z2,z4,z5,z6]),(0,[z1168,z2,z3,z4,z5,z6])],[(1,[z807,z3,z4,z5,z6]),(0,[z1,z2,z4,z1169,z5,z6]),(0,[z313,z2,z3,z4,z5,z41]),(0,[z15,z1,z2,z989,z5,z6]),(0,[z1,z2,z3,z4,z178,z635])],[(0,[z1,z44,z3,z233,z5,z6]),(0,[z1,z1170,z3,z4,z5,z6]),(1,[z1,z3,z793,z5,z6]),(0,[z1,z3,z5,z334,z456,z6]),(0,[z1,z278,z3,z176,z5,z6]),(0,[z1,z2,z3,z4,z5,z738])],[(0,[z1,z1171,z3,z4,z5,z6]),(0,[z1154,z1,z3,z4,z5,z6]),(0,[z1,z2,z1172,z4,z5,z6]),(0,[z1,z1173,z3,z4,z5,z6]),(0,[z1,z2,z3,z240,z398,z6])]],
   [[(0,[z1,z1174,z3,z4,z5,z6]),(0,[z2,z3,z1175,z4,z5,z6]),(0,[z1176,z1,z2,z3,z5,z6]),(0,[z1,z1177,z3,z4,z5,z6]),(0,[z1,z2,z3,z1178,z5,z6]),(0,[z1,z366,z3,z9,z5,z10])],[(0,[z1,z63,z3,z138,z5,z6]),(0,[z1,z2,z4,z76,z404,z6])],[(0,[z1036,z1,z2,z348,z5,z6]),(0,[z1,z2,z3,z1179,z5,z6]),(0,[z1,z63,z3,z392,z5,z6]),(0,[z1180,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z1181])],[(0,[z1,z2,z3,z1182,z5,z6]),(0,[z1,z2,z3,z4,z733,z6]),(0,[z351,z1,z2,z4,z5,z195])],[(0,[z11,z2,z3,z4,z141,z6]),(0,[z58,z1,z3,z4,z5,z990]),(0,[z1,z1183,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1184])],[(0,[z506,z44,z3,z4,z5,z6]),(0,[z1185,z2,z3,z4,z5,z6]),(0,[z1,z101,z3,z82,z5,z6]),(0,[z1,z2,z1186,z4,z5,z6]),(0,[z1187,z1,z2,z3,z5,z6])],[(0,[z530,z44,z3,z4,z5,z6]),(0,[z15,z32,z1,z82,z5,z6]),(0,[z1,z2,z108,z5,z261,z6]),(0,[z140,z1,z2,z4,z5,z845]),(0,[z1188,z2,z3,z4,z5,z6]),(0,[z1,z3,z139,z5,z10,z6])],[(0,[z120,z3,z382,z4,z5,z6]),(0,[z1,z2,z103,z4,z184,z6]),(0,[z65,z2,z3,z136,z5,z6]),(0,[z1,z3,z4,z5,z1189,z6])]],
   [[(0,[z1190,z1,z2,z12,z5,z6]),(0,[z58,z1,z3,z4,z5,z73]),(0,[z2,z3,z4,z5,z6,z1191]),(0,[z1,z3,z4,z5,z6,z1192]),(0,[z2,z4,z5,z6,z296,z37])],[(0,[z32,z1,z191,z4,z5,z6]),(0,[z1,z2,z3,z138,z5,z6]),(0,[z1,z2,z3,z1193,z5,z6]),(0,[z1,z3,z4,z574,z5,z14]),(0,[z1194,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1195]),(0,[z102,z1,z2,z4,z152,z6]),(0,[z1,z2,z4,z5,z733,z6]),(0,[z1,z2,z1196,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z410]),(0,[z1197,z2,z3,z4,z5,z6])],[(0,[z1198,z1,z2,z4,z5,z6]),(0,[z65,z2,z3,z690,z5,z6]),(0,[z1,z2,z3,z1199,z5,z6]),(0,[z1,z2,z3,z392,z5,z6]),(0,[z1200,z2,z3,z4,z5,z6]),(0,[z1,z74,z3,z266,z5,z14]),(0,[z15,z1,z2,z700,z5,z6]),(0,[z1201,z1,z3,z4,z5,z6]),(0,[z186,z2,z3,z176,z5,z6])],[(0,[z691,z2,z61,z4,z5,z6]),(0,[z1,z2,z1202,z4,z5,z6]),(0,[z65,z2,z12,z4,z5,z6]),(0,[z1,z3,z4,z5,z14,z208]),(0,[z1,z2,z91,z5,z243,z6]),(0,[z378,z1,z3,z5,z456,z6]),(0,[z319,z2,z3,z176,z5,z6])],[(0,[z1,z63,z636,z4,z5,z6]),(0,[z1203,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z1204,z5,z6]),(0,[z1,z1205,z3,z4,z5,z6]),(0,[z1,z2,z1206,z4,z5,z6]),(0,[z1,z1207,z3,z4,z5,z6]),(0,[z350,z2,z103,z4,z5,z6]),(0,[z351,z246,z2,z3,z4,z5]),(0,[z418,z2,z18,z4,z5,z19]),(0,[z1,z2,z1208,z4,z5,z6]),(0,[z1,z2,z3,z4,z178,z50])],[(0,[z1209,z1,z2,z3,z4,z5]),(0,[z2,z3,z4,z143,z386,z6]),(0,[z40,z2,z348,z4,z5,z6]),(0,[z1,z74,z3,z4,z5,z588]),(0,[z1,z2,z1210,z4,z5,z6]),(0,[z1,z1211,z3,z4,z5,z6]),(0,[z1,z149,z3,z170,z5,z6])],[(0,[z160,z121,z61,z4,z5,z6]),(0,[z1,z2,z3,z1212,z5,z6]),(0,[z2,z3,z4,z1213,z5,z6]),(0,[z1167,z1,z2,z233,z5,z6])],[(0,[z1,z2,z1214,z4,z5,z6]),(0,[z1,z137,z63,z310,z5,z6]),(0,[z634,z1,z2,z3,z36,z6]),(0,[z1,z3,z233,z5,z14,z6])]],
   [[(0,[z2,z372,z3,z4,z143,z6]),(0,[z1215,z1,z3,z4,z5,z6]),(0,[z1216,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z1217,z5,z6]),(0,[z1,z2,z3,z1218,z5,z6]),(0,[z1,z54,z3,z4,z5,z6]),(0,[z270,z1,z3,z5,z334,z6]),(0,[z140,z2,z399,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1219]),(0,[z1,z431,z3,z4,z5,z6]),(0,[z1,z13,z3,z75,z5,z6]),(0,[z2,z3,z1220,z4,z5,z6]),(0,[z1,z1221,z3,z4,z5,z6])],[(0,[z45,z2,z3,z4,z52,z6]),(0,[z1,z2,z725,z392,z5,z6]),(0,[z15,z1,z2,z97,z5,z6]),(0,[z1222,z2,z3,z4,z5,z6]),(0,[z3,z4,z5,z365,z334,z6]),(0,[z1,z3,z4,z5,z6,z1223]),(0,[z1,z2,z3,z4,z50,z738])],[(0,[z83,z3,z61,z4,z5,z6]),(0,[z1,z91,z3,z409,z5,z6]),(0,[z2,z3,z1224,z4,z5,z6])],[(0,[z1,z1225,z3,z4,z5,z6]),(0,[z254,z2,z91,z3,z5,z6]),(0,[z1226,z2,z3,z4,z5,z6]),(0,[z1,z1227,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z488,z410]),(0,[z1,z3,z4,z1228,z5,z6])],[(0,[z69,z1,z2,z3,z82,z5]),(0,[z455,z1,z3,z4,z84,z6]),(0,[z768,z2,z3,z4,z5,z6]),(0,[z1,z2,z91,z108,z5,z6])],[(0,[z33,z44,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z46,z743]),(0,[z1,z3,z82,z5,z686,z6]),(0,[z1,z2,z1186,z233,z5,z6]),(0,[z2,z3,z4,z1229,z5,z6]),(0,[z1,z278,z169,z4,z5,z6]),(0,[z1,z278,z3,z170,z5,z6])]],
   [[(0,[z1,z2,z1230,z4,z5,z6]),(0,[z1,z2,z3,z1231,z5,z6]),(0,[z1,z2,z3,z690,z5,z6]),(0,[z133,z2,z61,z4,z5,z6]),(0,[z1,z2,z3,z4,z774,z6]),(0,[z1,z137,z63,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1232]),(0,[z2,z3,z1233,z4,z5,z6])],[(0,[z11,z2,z3,z4,z774,z6]),(0,[z2,z3,z4,z5,z6,z1234]),(0,[z1,z2,z3,z1235,z5,z6]),(0,[z183,z244,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1236]),(0,[z1,z2,z169,z4,z5,z6]),(0,[z1237,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z170,z5,z6]),(0,[z1,z1238,z3,z4,z5,z6]),(0,[z1239,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z1240,z5,z6]),(0,[z1,z2,z3,z1241,z5,z6]),(0,[z1,z13,z3,z550,z5,z6])],[(0,[z597,z81,z3,z4,z5,z6]),(0,[z89,z1,z2,z3,z5,z6]),(0,[z15,z1,z2,z5,z6,z79])],[(0,[z2,z3,z4,z5,z488,z6]),(0,[z1,z2,z3,z1242,z5,z6]),(0,[z207,z3,z587,z82,z5,z6]),(0,[z1,z2,z4,z5,z6,z1243])],[(0,[z1,z1244,z3,z4,z5,z6]),(0,[z68,z13,z3,z4,z5,z6]),(0,[z2,z3,z4,z940,z5,z6]),(0,[z1,z2,z4,z989,z5,z6]),(0,[z1,z2,z18,z397,z5,z19]),(0,[z187,z2,z3,z5,z6,z252])],[(0,[z160,z44,z3,z4,z5,z6]),(0,[z270,z1,z2,z197,z5,z6]),(0,[z1,z42,z3,z5,z10,z6])]],
   [[(0,[z1,z1245,z3,z4,z5,z6]),(0,[z83,z3,z4,z5,z6,z41]),(0,[z1,z2,z3,z1246,z5,z6]),(0,[z1247,z2,z3,z4,z5,z6]),(0,[z1,z42,z3,z4,z5,z6]),(0,[z144,z224,z1,z3,z4,z51]),(0,[z135,z1,z3,z5,z6,z134])],[(0,[z490,z44,z3,z4,z5,z6]),(0,[z1248,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1249]),(0,[z140,z1,z2,z4,z5,z195])],[(0,[z1,z1250,z3,z4,z5,z6]),(0,[z11,z2,z3,z4,z22,z6]),(0,[z68,z2,z108,z4,z5,z6]),(0,[z1,z2,z3,z1251,z5,z6]),(0,[z95,z1,z42,z3,z5,z6]),(0,[z35,z291,z1,z2,z5,z6]),(0,[z1,z2,z1252,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1253]),(0,[z1,z3,z4,z5,z6,z990]),(0,[z1,z3,z4,z5,z1254,z6])],[(0,[z594,z2,z61,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1255]),(0,[z1,z366,z3,z4,z5,z6]),(0,[z291,z1,z2,z4,z5,z410]),(0,[z183,z2,z3,z9,z5,z10]),(0,[z319,z2,z169,z4,z5,z6]),(0,[z319,z2,z3,z170,z5,z6])],[(0,[z632,z2,z61,z4,z5,z6]),(0,[z65,z2,z3,z211,z5,z6]),(0,[z2,z3,z874,z4,z5,z6]),(0,[z1256,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z442,z410]),(0,[z1257,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z9,z5,z581])],[(0,[z1,z2,z3,z5,z6,z1258]),(0,[z125,z3,z61,z4,z5,z6]),(0,[z35,z166,z2,z3,z36,z6])],[(0,[z15,z160,z1,z4,z5,z6]),(0,[z1,z1259,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z1260,z6]),(0,[z1,z127,z3,z392,z5,z6]),(0,[z1,z2,z3,z1261,z5,z6]),(0,[z1262,z2,z3,z4,z5,z6]),(0,[z2,z399,z4,z5,z19,z6]),(0,[z69,z1,z2,z3,z4,z5])]],
   [[(0,[z1,z44,z3,z392,z5,z6]),(0,[z1190,z1,z2,z3,z5,z6]),(0,[z8,z1,z3,z4,z5,z6])],[(0,[z1263,z2,z3,z4,z5,z6]),(0,[z102,z350,z2,z4,z152,z6]),(0,[z1,z3,z9,z5,z10,z88])],[(0,[z1,z2,z3,z4,z5,z1264]),(0,[z1265,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z88]),(0,[z43,z1,z3,z156,z84,z6])],[(0,[z1,z2,z3,z4,z5,z1266]),(0,[z1267,z2,z3,z4,z5,z6])],[(0,[z15,z1,z2,z690,z5,z6]),(0,[z1,z1268,z3,z4,z5,z6]),(0,[z2,z232,z29,z4,z5,z6]),(0,[z1,z85,z3,z4,z5,z6]),(0,[z1269,z2,z3,z4,z5,z6]),(0,[z102,z2,z4,z365,z152,z6]),(0,[z1,z2,z3,z5,z6,z1270]),(0,[z1,z3,z4,z5,z6,z1271]),(0,[z1,z2,z18,z4,z5,z576]),(0,[z1,z3,z5,z6,z94,z548]),(0,[z1,z1272,z3,z4,z5,z6])],[(0,[z1,z2,z1273,z4,z5,z6]),(0,[z270,z1,z2,z61,z5,z6]),(0,[z1,z2,z3,z1274,z5,z6]),(0,[z2,z197,z12,z4,z5,z6]),(0,[z1,z431,z91,z3,z5,z6]),(0,[z1,z2,z91,z232,z5,z6]),(0,[z140,z1,z2,z169,z4,z5])],[(0,[z1,z2,z1275,z4,z5,z6]),(0,[z58,z1,z3,z233,z5,z6]),(0,[z1,z2,z3,z1276,z5,z6]),(0,[z270,z1,z2,z18,z5,z6]),(0,[z1277,z2,z3,z4,z5,z6]),(0,[z2,z3,z397,z5,z6,z368])],[(0,[z1,z2,z1278,z4,z5,z6]),(0,[z225,z2,z3,z4,z5,z98]),(0,[z1,z2,z1279,z4,z5,z6]),(0,[z1,z3,z4,z1280,z5,z6])]],
   [[(0,[z1,z2,z3,z1281,z5,z6]),(0,[z1,z2,z1282,z4,z5,z6]),(0,[z291,z1,z2,z82,z5,z6]),(0,[z1,z3,z4,z5,z119,z6])],[(0,[z1,z2,z115,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z743]),(0,[z1,z2,z3,z266,z5,z6])],[(0,[z1,z74,z3,z4,z5,z641]),(0,[z2,z3,z690,z29,z5,z6]),(0,[z2,z3,z29,z5,z6,z452]),(0,[z1,z2,z3,z5,z10,z248]),(0,[z1,z2,z4,z5,z1283,z6])],[(0,[z1,z2,z3,z1284,z5,z6]),(0,[z1,z125,z3,z4,z5,z6]),(0,[z2,z3,z4,z587,z5,z6]),(0,[z60,z2,z61,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1285]),(0,[z2,z3,z4,z5,z1286,z6]),(0,[z1287,z2,z3,z4,z5,z6]),(0,[z35,z1,z54,z3,z36,z6]),(0,[z1,z2,z3,z240,z48,z6])],[(0,[z1,z2,z3,z4,z5,z1288]),(0,[z45,z264,z3,z4,z143,z6]),(0,[z68,z3,z4,z64,z5,z6]),(0,[z8,z1,z3,z75,z5,z6]),(0,[z1,z2,z1289,z4,z5,z6]),(0,[z270,z1,z2,z5,z6,z195]),(0,[z1,z3,z4,z1290,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1291]),(0,[z254,z63,z3,z4,z5,z6])],[(0,[z1,z2,z1292,z4,z5,z6]),(0,[z1,z2,z86,z75,z5,z6]),(0,[z43,z1,z3,z4,z783,z6]),(0,[z1,z3,z4,z5,z1293,z6]),(0,[z294,z3,z4,z64,z5,z6]),(0,[z2,z3,z5,z365,z456,z6]),(0,[z351,z1,z2,z3,z4,z5]),(0,[z2,z103,z399,z4,z5,z6]),(0,[z307,z3,z4,z5,z6,z368])],[(0,[z1,z1294,z3,z4,z5,z6]),(0,[z40,z2,z3,z4,z5,z41]),(0,[z853,z2,z3,z4,z5,z6]),(0,[z1295,z2,z3,z4,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 529) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 529).take 525) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1054).take 156) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1210)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [529, 525, 156] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 104).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 104).take 87).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 191).take 65).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [104, 87, 65] = true :=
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

end PEqualNP.Outside.L_meta_83519

theorem PEqualNP.Outside.L_meta_83519 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3937069224 * 2 ^ 32 + 3934824584) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3937069224 * 2 ^ 32 + 3934824584) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_83519.solve