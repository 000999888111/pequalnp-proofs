import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93623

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
  Nat.testBit (4008241888 * 2 ^ 32 + 4004031104) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x0002160b0c026cab#64 ++ 0xbd463e3f1c47ffff#64 : BitVec 128),
   (0x0118cad961991665#64 ++ 0xffb9cfd9e3b91e67#64 : BitVec 128),
   (0x06c16160b7c1a386#64 ++ 0xdec1f1e1ffc1e387#64 : BitVec 128),
   (0x10ec01f402ec0350#64 ++ 0xf7fe01fe03fe03f8#64 : BitVec 128),
   (0x28f7fc000377d800#64 ++ 0xfbfffe0003fffc00#64 : BitVec 128),
   (0x4cffbfbfd8000000#64 ++ 0xecfffffffc000000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [12, 3]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [14, 10]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x0000020900000421 0xbd000e1900011e67

def z1 : W := mkw 0x0118cad961991665 0xffb9cfd9e3b91e67

def z2 : W := mkw 0x011adedb6d9b7eef 0xffffffffffffffff

def z3 : W := mkw 0x06c16160b7c1a386 0xdec1f1e1ffc1e387

def z4 : W := mkw 0x10ec01f402ec0350 0xf7fe01fe03fe03f8

def z5 : W := mkw 0x28f7fc000377d800 0xfbfffe0003fffc00

def z6 : W := mkw 0x4cffbfbfd8000000 0xecfffffffc000000

def z7 : W := mkw 0x0002160b0c026cab 0xbd463e3f1c47ffff

def z8 : W := mkw 0x010800d060880244 0x000001c0e0000000

def z9 : W := mkw 0x0118cad961991665 0x33380e1803b91e67

def z10 : W := mkw 0x0002160b0c026cab 0x08003e011c01fc07

def z11 : W := mkw 0x04c1212090000000 0xccc1f1e1fc000000

def z12 : W := mkw 0x4cffbfbfdc026cab 0xfdfffffffc47ffff

def z13 : W := mkw 0x10e4012402640110 0x0046002600460198

def z14 : W := mkw 0x05d9ebf9f1991665 0xfff9fff9ffb91e67

def z15 : W := mkw 0x2813fc000113d800 0x0801fe000001fc00

def z16 : W := mkw 0x38fffdf403ffdb50 0xfffffffe03fffff8

def z17 : W := mkw 0x0002140208000000 0x004630261c000000

def z18 : W := mkw 0x28f5e80003759000 0x42b9c00003b80000

def z19 : W := mkw 0x28f7fe0b0f77fcab 0xfffffe3f1fffffff

def z20 : W := mkw 0x0110ca0961111425 0x0801ce01e0011c07

def z21 : W := mkw 0x11fccbfd63fd1775 0xffffcfffe3ff1fff

def z22 : W := mkw 0x16ec01f4b6ec23d6 0xf7fe01fffffe03ff

def z23 : W := mkw 0x0200404027c1a386 0x1200000003c1e387

def z24 : W := mkw 0x000214020c02688a 0x004630261c46e198

def z25 : W := mkw 0x14ed21f492ec0350 0xfffff1fffffe03f8

def z26 : W := mkw 0x4c13be0bd8000000 0x0801fe01fc000000

def z27 : W := mkw 0x1000004002ec0350 0x1300000003fe03f8

def z28 : W := mkw 0x4d1bfedbf9991665 0xffb9ffd9ffb91e67

def z29 : W := mkw 0x06c16369b7c1a7a7 0xffc1fff9ffc1ffe7

def z30 : W := mkw 0x000800d000880240 0xf7b801d803b80260

def z31 : W := mkw 0x0010c80001111000 0xfbb9ce0003b91c00

def z32 : W := mkw 0x010802d960880665 0x040001d9e0000267

def z33 : W := mkw 0x200040000377d800 0x1300000003fffc00

def z34 : W := mkw 0x0000020b0c0024ab 0x9c40303f1c41e3ff

def z35 : W := mkw 0x483e9e9f48000000 0x203e0e1e00000000

def z36 : W := mkw 0x2118cad963ffde65 0xffb9cfd9e3fffe67

def z37 : W := mkw 0x100803ff0c8827fb 0x040001ff1c0003ff

def z38 : W := mkw 0x01188a9940181461 0x21380e1800381c60

def z39 : W := mkw 0x28e734000266c800 0x004630000046e000

def z40 : W := mkw 0x38fe9df402fe5b50 0xf7fe0ffe03fe1ff8

def z41 : W := mkw 0x12ec41f427eda3d6 0xf7fe01fe03ffe3ff

def z42 : W := mkw 0x06016160b581a386 0x0c01f1e1fc01e387

def z43 : W := mkw 0x2813fc000377d800 0x1b01fe0003fffc00

def z44 : W := mkw 0x01188ad940981661 0xf7b80fd803b81e60

def z45 : W := mkw 0x00e4000002640000 0xf3fe000003fe0000

def z46 : W := mkw 0x4c1bbfbfd8000000 0x0c01fffffc000000

def z47 : W := mkw 0x291bfed9619bde65 0xffb9ffd9e3b9fe67

def z48 : W := mkw 0x0200404027c1a386 0x9e4030211fc1e387

def z49 : W := mkw 0x06000160b4802386 0x040001e1fc000387

def z50 : W := mkw 0x0000000004002082 0x100000000041e387

def z51 : W := mkw 0x0002140000024800 0xb9463e000047fc00

def z52 : W := mkw 0x28369c0000365800 0x213e0e00003e1c00

def z53 : W := mkw 0x4cffbdb6d8000000 0x40fff1e6fc000000

def z54 : W := mkw 0x0002160b08024c29 0x21060e1e00061c78

def z55 : W := mkw 0x06c16160b3c18304 0x4281c1c0e3800000

def z56 : W := mkw 0x06c121209640a182 0xccc1f1e1fc40e180

def z57 : W := mkw 0x00c1600003418000 0xdac1f00003c1e000

def z58 : W := mkw 0x2ef7fd60b7f7fb86 0xffffffe1ffffff87

def z59 : W := mkw 0x6cfde9b4d3759000 0x42b9c1c0e3b80000

def z60 : W := mkw 0x06c16160b7c3efaf 0xdfc1f1e1ffc7ffff

def z61 : W := mkw 0x08f7bc0000000000 0xe8fffe0000000000

def z62 : W := mkw 0x0002160b0c026cab 0x19003e011c47ffff

def z63 : W := mkw 0x0118cad961991665 0xffffcfffe3ff1fff

def z64 : W := mkw 0x00d1e80003519000 0xfbf9fe0003f9fc00

def z65 : W := mkw 0x0300404027d9b7e7 0x1300000003f9ffe7

def z66 : W := mkw 0x07d9ebf9f7d9b7e7 0xfff9fff9fff9ffe7

def z67 : W := mkw 0x4dffbfbfd8181461 0xedfffffffc381c60

def z68 : W := mkw 0x293e9e99403e5c61 0x213e0e18003e1c60

def z69 : W := mkw 0x0024000000240000 0x213e0000003e0000

def z70 : W := mkw 0x683e9e9f48365800 0x213e0e1e003e1c00

def z71 : W := mkw 0x06c3776bbfc3efaf 0xffc7ffffffc7ffff

def z72 : W := mkw 0x16ed61f4b7eda3d6 0xfffff1ffffffe3ff

def z73 : W := mkw 0x10ec01f402ec0350 0xf3fe01c003fe0000

def z74 : W := mkw 0x0002160b08000000 0xac463e3f1c000000

def z75 : W := mkw 0x28f7bc000276d800 0x217e3e00007efc00

def z76 : W := mkw 0x00c1200002408000 0x004030000040e000

def z77 : W := mkw 0x28f7bc000266c800 0xe8fffe000046e000

def z78 : W := mkw 0x4ce7352698000000 0x004630261c000000

def z79 : W := mkw 0x0400012090000000 0x040001e1fc000000

def z80 : W := mkw 0x0012dc0001135800 0xfbfffe0003fffc00

def z81 : W := mkw 0x28e734000266c800 0xb9463e000047fc00

def z82 : W := mkw 0x4c1bbe9bd8000000 0xecb9ffd9fc000000

def z83 : W := mkw 0x06c161209741a182 0xdac1f0201fc1e180

def z84 : W := mkw 0x0000000000000000 0xcc81c1c1e0000000

def z85 : W := mkw 0x18ffbdf402ec0350 0xfffffffe03fe03f8

def z86 : W := mkw 0x0118c8d061991244 0x42b9c1c0e3b80000

def z87 : W := mkw 0x0000404021810204 0xde81c1c1e3810207

def z88 : W := mkw 0x00c0016002c00300 0xd6c001e003c00380

def z89 : W := mkw 0x06016000b501a086 0x0801f001fc01e007

def z90 : W := mkw 0x000801b400000000 0x040001fe00000000

def z91 : W := mkw 0x01004040259b7eef 0x1300000003ffffff

def z92 : W := mkw 0x4c13be0bd8000000 0xac47fe3ffc000000

def z93 : W := mkw 0x2813fc000113d800 0xfbb9fe0003b9fc00

def z94 : W := mkw 0x4cf7be0bd8000000 0xe8fffe01fc000000

def z95 : W := mkw 0x440803bfd8000000 0x040001fffc000000

def z96 : W := mkw 0x0000000004002082 0x004030201c40e180

def z97 : W := mkw 0x00c0016002c00300 0x428001c003800000

def z98 : W := mkw 0x06c16160b3c18304 0xd6c1c1e0e3c00380

def z99 : W := mkw 0x0002140000000000 0xa8463e0000000000

def z100 : W := mkw 0x4cfda9b4d0000000 0x40b9c1c0e0000000

def z101 : W := mkw 0x000800d000880240 0x040001d800000260

def z102 : W := mkw 0x5cef35f69aec0350 0xf7fe31fe1ffe03f8

def z103 : W := mkw 0x0000004002c00300 0x1200000003c00380

def z104 : W := mkw 0x00e4016002e40300 0xf7fe01e003fe0380

def z105 : W := mkw 0x6cffffbfdb77d800 0xfffffffffffffc00

def z106 : W := mkw 0x0018ca9941111000 0xffb9cfd9e3b91c00

def z107 : W := mkw 0x4ce7372f98000000 0xac463e3f1c000000

def z108 : W := mkw 0x2000400003759000 0x0200000003b80000

def z109 : W := mkw 0x00ec01b400000000 0xe4fe01fe00000000

def z110 : W := mkw 0x5cffbfffdaec0350 0xfffffffffffe03f8

def z111 : W := mkw 0x583e9e9f482c0050 0x213e0e1e003e0078

def z112 : W := mkw 0x4dfffffff9991244 0xeeffffffffb80000

def z113 : W := mkw 0x10000000002c0050 0x01000000003e0078

def z114 : W := mkw 0x000800d000880240 0x42b801c003b80000

def z115 : W := mkw 0x28f7fc000377d800 0x4ab9fe0003b9fc00

def z116 : W := mkw 0x020000000640a182 0x000000000040e180

def z117 : W := mkw 0x011a9e9b481a5c69 0x213e0e1e003e1c78

def z118 : W := mkw 0x44188bbfd8000000 0xecb9cffffc000000

def z119 : W := mkw 0x000214020c026cab 0x114630261c47ffff

def z120 : W := mkw 0x4cffbfffdac00300 0xfeffffffffc00380

def z121 : W := mkw 0x4cffbfbfda640000 0xfffffffffffe0000

def z122 : W := mkw 0x540803ffd8880350 0x040001fffc0003f8

def z123 : W := mkw 0x0118cad961991244 0xeeb9cfd9e3b80000

def z124 : W := mkw 0x28f5e8000377d800 0x53b9c00003fffc00

def z125 : W := mkw 0x07c16160b7d9b7e7 0xdfc1f1e1fff9ffe7

def z126 : W := mkw 0x28f5e80003759000 0xf3ffc00003fe0000

def z127 : W := mkw 0x0000000004026cab 0x110000000047ffff

def z128 : W := mkw 0x4cd3bf2bd8000000 0xccc1ffe1fc000000

def z129 : W := mkw 0x4ee735269e40a182 0x004630261c40e180

def z130 : W := mkw 0x30ec41f403ffdb50 0xf7fe01fe03fffff8

def z131 : W := mkw 0x0000000004002082 0x9c4030211c41e387

def z132 : W := mkw 0x0118c8d061991665 0x53b9c1c0e3b91e67

def z133 : W := mkw 0x4ce7352698000000 0xccc7f1e7fc000000

def z134 : W := mkw 0x06000160b0800304 0x000001c0e0000000

def z135 : W := mkw 0x100801f400880350 0xf7b801fe03b803f8

def z136 : W := mkw 0x0002160b08024c29 0x00000e0000001c00

def z137 : W := mkw 0x0000020b0c0024ab 0x0400003f1c0003ff

def z138 : W := mkw 0x0000000000000000 0x0000000000000000

def z139 : W := mkw 0x0200404027c1a386 0xde81c1c1e3c1e387

def z140 : W := mkw 0x2af7fc4027f7fb86 0xfbfffe0003ffff87

def z141 : W := mkw 0x011adedb699b5e6d 0xffbfcfdfe3bf1e7f

def z142 : W := mkw 0x4cfda9b4d0000000 0xccf9f1e1fc000000

def z143 : W := mkw 0x4c3fbe9fd8000000 0x283ffe1ffc000000

def z144 : W := mkw 0x102e169f0c2e6cfb 0xbd7e3e3f1c7fffff

def z145 : W := mkw 0x2cf7fd209377d800 0xffffffe1fffffc00

def z146 : W := mkw 0x28f7fc000377d800 0xfffffe3e03fffff8

def z147 : W := mkw 0x58fe9fff4aec0350 0xf7fe0ffe03fe03f8

def z148 : W := mkw 0x4cf7bd2698000000 0xe8fffe261c000000

def z149 : W := mkw 0x0000020b08000000 0x0400003f1c000000

def z150 : W := mkw 0x010a16db6c8a6eef 0xbd463ffffc47ffff

def z151 : W := mkw 0x0118ca9961191465 0x2939ce19e0391c67

def z152 : W := mkw 0x113ccadd61bd1675 0xffbfcfdfe3bf1e7f

def z153 : W := mkw 0x01fccbfd61991665 0xffffcfffe3b91e67

def z154 : W := mkw 0x4cfda9b4d0000000 0xe4ffc1fee0000000

def z155 : W := mkw 0x4dfffffff9991665 0xffffffffffb91e67

def z156 : W := mkw 0x102c0094002c0050 0x213e001e003e0078

def z157 : W := mkw 0x0002140000024800 0xbd463e3e0047fff8

def z158 : W := mkw 0x06c121209640a182 0x004030201c40e180

def z159 : W := mkw 0x483e9e9f48000000 0xecbfcfdfe0000000

def z160 : W := mkw 0x00c1616003c18300 0xdec1f1e003c1e380

def z161 : W := mkw 0x0000404025812286 0xdec1f1e1ffc1e387

def z162 : W := mkw 0x10ee17ff0aec0350 0xfffe3fff1ffe03f8

def z163 : W := mkw 0x1000000002640110 0x0000000000460198

def z164 : W := mkw 0x10e4016402ec0350 0x1346002603fe03f8

def z165 : W := mkw 0x44c923bfd8000000 0xccc1f1fffc000000

def z166 : W := mkw 0x00e6160b0e666cab 0xfffe3e3f1fffffff

def z167 : W := mkw 0x2010c8000377d800 0xfbb9ce0003fffc00

def z168 : W := mkw 0x0002140004026cab 0xb9463e000047ffff

def z169 : W := mkw 0x46c963ffffc1a386 0xdec1f1ffffc1e387

def z170 : W := mkw 0x29fffedb6ffffeef 0xffffffffffffffff

def z171 : W := mkw 0x4cffbfbfd8024800 0xfdfffffffc47fc00

def z172 : W := mkw 0x4cffbfbfd8000000 0x48b9ffc1fc000000

def z173 : W := mkw 0x440803bfdc0024ab 0x040001fffc0003ff

def z174 : W := mkw 0x1100404023fd1775 0x1300000003ff1fff

def z175 : W := mkw 0x2834880000341000 0x0038000000380000

def z176 : W := mkw 0x4efffffffbc18304 0xeeffffffff800000

def z177 : W := mkw 0x450803fff8880665 0x040001fffc000267

def z178 : W := mkw 0x0100404021991665 0x1300000003b91e67

def z179 : W := mkw 0x01188a9940181461 0xedb9cfd9e0381c60

def z180 : W := mkw 0x02c0416027c1a386 0xd6c001e003c1e387

def z181 : W := mkw 0x4cffbfbfd8000421 0xfdfffffffc011e67

def z182 : W := mkw 0x0118889040181040 0x0038000000380000

def z183 : W := mkw 0x06c16160b7c1a386 0x4a81f1c1ff81e007

def z184 : W := mkw 0x28f7fc000377d800 0x63bfce0003be1c00

def z185 : W := mkw 0x16c961f4b7c9a3d6 0xdec1f1ffffc1e3ff

def z186 : W := mkw 0x2002560b0f77fcab 0xbf463e3f1fffffff

def z187 : W := mkw 0x10ec01f402ec0350 0x46b801fe03b803f8

def z188 : W := mkw 0x2ef5e960b7f5b386 0xdef9f1e1fff9e387

def z189 : W := mkw 0x200254000377d800 0xbb463e0003fffc00

def z190 : W := mkw 0x0000000000000000 0xb546003e004603f8

def z191 : W := mkw 0x06c16160b7c1a386 0xffc7f1ffffc7e3ff

def z192 : W := mkw 0x4cffbfbfd8000000 0xfdfffffffc4603f8

def z193 : W := mkw 0x4efde9f4f7c1a386 0xdef9f1e1ffc1e387

def z194 : W := mkw 0x4400020bd8000000 0x00000001fc000000

def z195 : W := mkw 0x10e4012402640110 0x0000000000000000

def z196 : W := mkw 0x00e6140002664800 0xfbfe3e0003fffc00

def z197 : W := mkw 0x10ee17ff0eee6ffb 0xfffe3fff1fffffff

def z198 : W := mkw 0x0000020b0c0024ab 0xbd000e3f1c011fff

def z199 : W := mkw 0x0110ca4961991665 0x1b01ce01e3b91e67

def z200 : W := mkw 0x6cf7fe0bdb77d800 0xfbfffe01fffffc00

def z201 : W := mkw 0x0000020900000000 0xac000e1900000000

def z202 : W := mkw 0x0000000000000000 0x2106001e00060078

def z203 : W := mkw 0x29fffe99437fdc61 0xfbfffe1803fffc60

def z204 : W := mkw 0x06016040b581a286 0xde81f1c1ff81e207

def z205 : W := mkw 0x16ed61f4b7eda3d6 0xdef9f1e1fff9e387

def z206 : W := mkw 0x4cfffffff9810204 0xfeffffffff810207

def z207 : W := mkw 0x00188a9940000000 0xecb9cfd9e0000000

def z208 : W := mkw 0x00e4000000000000 0xe0fe000000000000

def z209 : W := mkw 0x010802db6c8826ef 0x040001fffc0003ff

def z210 : W := mkw 0x10ec01f402ec0350 0x42b801c003b80000

def z211 : W := mkw 0x0108029940080461 0x0000001800000060

def z212 : W := mkw 0x000214020c02688a 0xb9463e261c47fd98

def z213 : W := mkw 0x1200404027eda3d6 0x1300000003ffe3ff

def z214 : W := mkw 0x102c00d402ec0350 0x333e001e03fe03f8

def z215 : W := mkw 0x0112de0b6d137caf 0x0801fe01fc01fc07

def z216 : W := mkw 0x10ee15f402ee4b50 0xfffe3ffe03fffff8

def z217 : W := mkw 0x00e4000002640000 0xf7fe003e03fe03f8

def z218 : W := mkw 0x29fdead963fd9665 0xffb9cfd9e3b91e67

def z219 : W := mkw 0x2e13fc00b513f886 0x0801fe01fc01fc07

def z220 : W := mkw 0x04c3372b98000000 0xecc7fffffc000000

def z221 : W := mkw 0x0200004024802386 0x0000000000000387

def z222 : W := mkw 0x28369e0b08365c29 0x213e0e1e003e1c78

def z223 : W := mkw 0x0000400001010000 0xda81c00003810000

def z224 : W := mkw 0x06c16120b741a186 0x0841f021fc41e187

def z225 : W := mkw 0x5cffbfbfda640110 0xecfffffffc460198

def z226 : W := mkw 0x6cffbfbfd8365800 0xedfffffffc3e1c00

def z227 : W := mkw 0x0000020b0c026cab 0x1500003f1c47ffff

def z228 : W := mkw 0x000a16db0c8a6eeb 0xfffe3fff1fffffff

def z229 : W := mkw 0x29fffed963ffde65 0xffffffd9e3fffe67

def z230 : W := mkw 0x01d8cbf963d91765 0xfff9cff9e3f91fe7

def z231 : W := mkw 0x16ed21f496eca3d2 0xf7fe31fe1ffee3f8

def z232 : W := mkw 0x2ef7fc00b777f886 0xfbfffe01fffffc07

def z233 : W := mkw 0x2200404027f7fb86 0x1300000003ffff87

def z234 : W := mkw 0x10ee15f60eee6bda 0xf7fe31fe1ffee3f8

def z235 : W := mkw 0x2ef7ff6bbff7ffaf 0xffffffffffffffff

def z236 : W := mkw 0x00e5600003658000 0xfbfff00003ffe000

def z237 : W := mkw 0x0602176bbc826faf 0xbd463ffffc47ffff

def z238 : W := mkw 0x00188a9940000000 0x20380e1800000000

def z239 : W := mkw 0x6cffbfbfda66c800 0xecfffffffc46e000

def z240 : W := mkw 0x08e7340000000000 0x0046300000000000

def z241 : W := mkw 0x2836dc000377d800 0x333e0e0003fffc00

def z242 : W := mkw 0x68fffe9f4b77d800 0xfbfffe1e03fffc00

def z243 : W := mkw 0x0000000000000000 0xa446003e00000000

def z244 : W := mkw 0x0002160b0c026cab 0xbd003e191c01fe67

def z245 : W := mkw 0x0cf7bd2090000000 0xecffffe1fc000000

def z246 : W := mkw 0x2000000000365800 0x01000000003e1c00

def z247 : W := mkw 0x4e13fe0bfd01a086 0x0801fe01fc01e007

def z248 : W := mkw 0x01188a9940181461 0xbd380e1900391e67

def z249 : W := mkw 0x28fffe994377d800 0xffffffd9e3fffc00

def z250 : W := mkw 0x4dfde9f4f1991244 0x42b9c1c0e3b80000

def z251 : W := mkw 0x5cffbfbfd82c0050 0xedfffffffc3e0078

def z252 : W := mkw 0x0002160b08024c29 0xad463e3f1c061c78

def z253 : W := mkw 0x10ec01f400880350 0xe4fe01fe000003f8

def z254 : W := mkw 0x10ec03fd02ec0771 0xfffe0fff03ff1fff

def z255 : W := mkw 0x16ef77ffbfefefff 0xffffffffffffffff

def z256 : W := mkw 0x4400012698000000 0x000000261c000000

def z257 : W := mkw 0x100801f400880350 0x040001fe000003f8

def z258 : W := mkw 0x0000400003418000 0x1200000003c1e000

def z259 : W := mkw 0x20e440000377d800 0xf3fe000003fffc00

def z260 : W := mkw 0x4cfdabbdd0000000 0xecb9cfd9e0000000

def z261 : W := mkw 0x483e9e9f48024c29 0x213e0e1e00061c78

def z262 : W := mkw 0x4cffbfbfd8000000 0x207e3e3e1c000000

def z263 : W := mkw 0x011a9e9b4c1a7ceb 0xbd7e3e3f1c7fffff

def z264 : W := mkw 0x29fde8d063fd9244 0x42b9c1c0e3b80000

def z265 : W := mkw 0x3efffdf4b7fffbd6 0xffffffffffffffff

def z266 : W := mkw 0x28369e0b0c367cab 0xbd7e3e3f1c7fffff

def z267 : W := mkw 0x0002140000024800 0x21060e0000061c00

def z268 : W := mkw 0x28369c0000365800 0xb97e3e00007ffc00

def z269 : W := mkw 0x2ee77560b7e7eb86 0xdec7f1e1ffc7e387

def z270 : W := mkw 0x06d9ebf9f7c1a386 0xfef9fff9ffc1e387

def z271 : W := mkw 0x0318cad967d9b7e7 0xffb9cfd9e3f9ffe7

def z272 : W := mkw 0x10ec03ff0eec27fb 0xf7fe01ff1ffe03ff

def z273 : W := mkw 0x28f7fc000777fcab 0xfbfffe0003ffffff

def z274 : W := mkw 0x28fffcd003ffda40 0xffffffd803fffe60

def z275 : W := mkw 0x0603760bbd03ecaf 0x0801fe01fc01fc07

def z276 : W := mkw 0x06000160b4802386 0x9c4031e1fc41e387

def z277 : W := mkw 0x0000020904026cab 0xbd000e190047ffff

def z278 : W := mkw 0x48fe9fbf48000000 0xe4fe0ffe00000000

def z279 : W := mkw 0x11fccbfd63fd1775 0xffb9cfd9e3b91e67

def z280 : W := mkw 0x070803f9f48827e7 0x040001f9fc0003e7

def z281 : W := mkw 0x01fccad963fd1665 0xffffcfd9e3ff1e67

def z282 : W := mkw 0x0118ca9961111425 0xecb9cfd9e0011c07

def z283 : W := mkw 0x4cffbfbfdc02688a 0xecfffffffc46e198

def z284 : W := mkw 0x00e4000002640000 0x42b8000003b80000

def z285 : W := mkw 0x280334000002c800 0x000030000000e000

def z286 : W := mkw 0x0100404021991244 0x0200000003b80000

def z287 : W := mkw 0x0200404027c3efaf 0x1300000003c7ffff

def z288 : W := mkw 0x28f7fc000377d800 0x0847fe000047fc00

def z289 : W := mkw 0x38f7fd240377d910 0xfbfffe2603fffd98

def z290 : W := mkw 0x0002160b0c026cab 0x31060e1e0047ffff

def z291 : W := mkw 0x2813fe0b0d13fcab 0x0801fe011c01fc07

def z292 : W := mkw 0x0002160b08024c29 0xb9463e1e0047fc78

def z293 : W := mkw 0x102c0094002c0050 0xb57e003e007e03f8

def z294 : W := mkw 0x4cffbfbfdc0024ab 0xecfffffffc0003ff

def z295 : W := mkw 0x10ec01f402ec0350 0x044601fe004603f8

def z296 : W := mkw 0x28f7bc0000365800 0xe9fffe00003e1c00

def z297 : W := mkw 0x04c3372b9c026cab 0xfdc7fffffc47ffff

def z298 : W := mkw 0x4d13fe0bf9111425 0x0801fe01fc011c07

def z299 : W := mkw 0x1000004006ee6ffb 0x1300000003ffffff

def z300 : W := mkw 0x28fffdb40377d800 0xfffffffe03fffc00

def z301 : W := mkw 0x08f7be0b0c026cab 0xfdfffe3f1c47ffff

def z302 : W := mkw 0x4cfdabbfd8000000 0x44b9c1fffc000000

def z303 : W := mkw 0x04ed21b490000000 0xecfff1fffc000000

def z304 : W := mkw 0x0000000000000000 0x0046002600460198

def z305 : W := mkw 0x0002160b08000000 0xbd463e3f1c4603f8

def z306 : W := mkw 0x11ec41f423fd1775 0xf7fe01fe03ff1fff

def z307 : W := mkw 0x0000000004026cab 0xb546003e0047ffff

def z308 : W := mkw 0x11fc8bfd42fc1771 0xf7fe0ffe03fe1ff8

def z309 : W := mkw 0x28e7360b0e66ecab 0xbd463e3f1c47ffff

def z310 : W := mkw 0x4effffffffc1a386 0xfeffffffffc1e387

def z311 : W := mkw 0x4efde9f4f3c18304 0x42b9c1c0e3800000

def z312 : W := mkw 0x0000020900000421 0x21000e1800001c60

def z313 : W := mkw 0x002c009400000000 0x203e001e00000000

def z314 : W := mkw 0x2ef5e960b3f59304 0x42b9c1c0e3b80000

def z315 : W := mkw 0x28f5e80003759000 0xdaf9f00003f9e000

def z316 : W := mkw 0x1000004002ec0350 0x0200000003b80000

def z317 : W := mkw 0x08f7be0b08000000 0xecfffe3f1c000000

def z318 : W := mkw 0x0018889040000000 0x40b9c1c0e0000000

def z319 : W := mkw 0x2ee735209666e982 0x004630201c46e180

def z320 : W := mkw 0x0010c84021911204 0xffb9cfc1e3b91e07

def z321 : W := mkw 0x0000004020800204 0x040001c1e0000207

def z322 : W := mkw 0x07d9e9f0f3d99344 0x42b9c1c0e3b80000

def z323 : W := mkw 0x06016040b7c1a386 0x1a01f001ffc1e387

def z324 : W := mkw 0x0118cad9659936e7 0xfff9fff9fff9ffe7

def z325 : W := mkw 0x010802d960880665 0xbd000fd9e0011e67

def z326 : W := mkw 0x04c1212094002082 0xdcc1f1e1fc41e387

def z327 : W := mkw 0x2ef7fd209777f982 0xfbfffe201ffffd80

def z328 : W := mkw 0x0000020900000421 0x0400001900000267

def z329 : W := mkw 0x4c13be0bdc026cab 0x0801fe01fc01fc07

def z330 : W := mkw 0x6efffffffff7fb86 0xffffffffffffff87

def z331 : W := mkw 0x0000000000000000 0x8c4030211c000000

def z332 : W := mkw 0x2826140000264800 0x0006000000060000

def z333 : W := mkw 0x0100000000181461 0x0100000000381c60

def z334 : W := mkw 0x0002160b0c026cab 0x9c403e211c41ff87

def z335 : W := mkw 0x38e735240266c910 0x004630260046e198

def z336 : W := mkw 0x5ce735269a640110 0x004630261c460198

def z337 : W := mkw 0x0002140000024800 0x004630000046e000

def z338 : W := mkw 0x0008009000080040 0x2138001800380060

def z339 : W := mkw 0x102c00d400ac0250 0xf7be01de03be0278

def z340 : W := mkw 0x0000016000800300 0x040001e000000380

def z341 : W := mkw 0x16e521249664a192 0x004630261c46e198

def z342 : W := mkw 0x010842d961991665 0x170001d9e3b91e67

def z343 : W := mkw 0x00e4000002640000 0x0046000000460000

def z344 : W := mkw 0x06c12160b6c0a386 0x044031e1fc40e387

def z345 : W := mkw 0x0110c84021991665 0xfbb9ce0003b91e67

def z346 : W := mkw 0x0600012094002182 0x000000201c000180

def z347 : W := mkw 0x00c3760b0f43ecab 0xffc7fe3f1fc7ffff

def z348 : W := mkw 0x5effffffffeda3d6 0xffffffffffffe3ff

def z349 : W := mkw 0x0000000000000000 0x0400003e000003f8

def z350 : W := mkw 0x0010880000101000 0x21380e0000381c00

def z351 : W := mkw 0x2836dc0001375800 0xfbbfce0003bf1c00

def z352 : W := mkw 0x5cffbfffdeee6ffb 0xffffffffffffffff

def z353 : W := mkw 0x06c16160b7c1a386 0x124030201fc1e387

def z354 : W := mkw 0x09fffed961991665 0xffffffd9e3b91e67

def z355 : W := mkw 0x0002160b0c0024ab 0xac463e3f1c0003ff

def z356 : W := mkw 0x4826140608000000 0x0006000600000000

def z357 : W := mkw 0x0100020960000425 0x00000001e0000007

def z358 : W := mkw 0x100800d002ec0350 0xf7b801d803fe03f8

def z359 : W := mkw 0x4c13be0bdc026cab 0xbd47fe3ffc47ffff

def z360 : W := mkw 0x4cef35b698000000 0xe4fe31fe1c000000

def z361 : W := mkw 0x04c1216092c00300 0xdec1f1e1ffc00380

def z362 : W := mkw 0x10ec41f423ed0354 0xffffc1ffe3ff03ff

def z363 : W := mkw 0x04d9abb9d0000000 0xecf9fff9fc000000

def z364 : W := mkw 0x0000424921810625 0xff81cfd9e3811e67

def z365 : W := mkw 0x10fc8bfd42ec0350 0xffffcfffe3fe03f8

def z366 : W := mkw 0x4ce7372f9c026cab 0xbd463e3f1c47ffff

def z367 : W := mkw 0x10ec0094026c0050 0xf3fe001e03fe0078

def z368 : W := mkw 0x00c0016002c00300 0xf7c601fe03c603f8

def z369 : W := mkw 0x0002160b0c026cab 0x0446303f1c46e3ff

def z370 : W := mkw 0x6cf7fd269b77d800 0xfbfffe261ffffc00

def z371 : W := mkw 0x06000000b4002086 0x00000001fc000007

def z372 : W := mkw 0x00c1200000000000 0xc8c1f00000000000

def z373 : W := mkw 0x0000020b0c0024ab 0x000000011c000007

def z374 : W := mkw 0x00108a0940000000 0x0801ce01e0000000

def z375 : W := mkw 0x0102564b2d9b7eef 0xbf463e3f1fffffff

def z376 : W := mkw 0x5cfda9f4d2ec0350 0xf7ffc1fee3fe03f8

def z377 : W := mkw 0x000800d000880240 0xf7fe01fe03fe03f8

def z378 : W := mkw 0x000802d900880661 0xffb80fd903b91e67

def z379 : W := mkw 0x38fffdf403ffdb50 0xfbffffc003fffc00

def z380 : W := mkw 0x0000404021810204 0x1200000003810207

def z381 : W := mkw 0x08ffbdb400000000 0xecfffffe00000000

def z382 : W := mkw 0x00c1604023c18204 0xdec1f1c1e3c1e207

def z383 : W := mkw 0x06c12160b4802386 0xccc1f1e1fc000387

def z384 : W := mkw 0x0000000004002082 0xbd46303f1c47e3ff

def z385 : W := mkw 0x00ec01b402640000 0xf7fe01fe03fe0000

def z386 : W := mkw 0x5dfffffffbfd1775 0xffffffffffff1fff

def z387 : W := mkw 0x4dffbffff8880665 0xecfffffffc000267

def z388 : W := mkw 0x4518cbfff9991665 0xffb9cfffffb91e67

def z389 : W := mkw 0x000000020c00208a 0x000000261c000198

def z390 : W := mkw 0x0000000000000000 0xb146000000460000

def z391 : W := mkw 0x100801f400880350 0x000001c000000000

def z392 : W := mkw 0x440a17bfd8000000 0xac463ffffc000000

def z393 : W := mkw 0x00ec00d002ec0240 0xf7fe01d803fe0260

def z394 : W := mkw 0x4ce735269c02688a 0x004630261c46e198

def z395 : W := mkw 0x06c3372b9e42edab 0xbd463e3f1c47ffff

def z396 : W := mkw 0x28129c0000125800 0x00000e0000001c00

def z397 : W := mkw 0x2ed3fd60b7d3fb86 0xdec1ffe1ffc1ff87

def z398 : W := mkw 0x6cffffbfdf77fcab 0xffffffffffffffff

def z399 : W := mkw 0x0002160b08024c29 0xb5460e3e00461ff8

def z400 : W := mkw 0x0000020900000421 0x08000e0100011c07

def z401 : W := mkw 0x001a9e9b48000000 0xecfffffffc000000

def z402 : W := mkw 0x001a9e9b4c026cab 0xfdfffffffc47ffff

def z403 : W := mkw 0x010802d960880665 0xf7b801d9e3b80267

def z404 : W := mkw 0x11fcc9f463fd1354 0xf7ffc1fee3fe03f8

def z405 : W := mkw 0x06c16160b7c1a386 0x5281c1c0e3c1e387

def z406 : W := mkw 0x4dffffbff9111425 0xecfffffffc011c07

def z407 : W := mkw 0x0100400021111425 0x0000000000011c07

def z408 : W := mkw 0x38ffffff0ffffffb 0xffffffff1fffffff

def z409 : W := mkw 0x01d9ead963d99665 0xfff9ffd9e3f9fe67

def z410 : W := mkw 0x0401200090000000 0x0801f001fc000000

def z411 : W := mkw 0x0118cad961991665 0x4ab9cfc1e3b91c07

def z412 : W := mkw 0x00ec01b400000000 0x40b801c000000000

def z413 : W := mkw 0x0002160b08024c29 0xbd060e1f00071e7f

def z414 : W := mkw 0x06c1216096c0a382 0xd6c031e01fc0e380

def z415 : W := mkw 0x200000000266c800 0x000000000046e000

def z416 : W := mkw 0x01188ad960981665 0x25380fd9e0381e67

def z417 : W := mkw 0x06016000b1018004 0x0001c000e0000000

def z418 : W := mkw 0x0719ead9f599b6e7 0xffb9ffd9ffb9fe67

def z419 : W := mkw 0x483e9e9f48000000 0xac7e3e3f1c000000

def z420 : W := mkw 0x000214020c02688a 0x000030001c00e000

def z421 : W := mkw 0x00c0016006c02382 0xdec031e11fc1e387

def z422 : W := mkw 0x00188ad940880240 0xffb9cfd9e3b80260

def z423 : W := mkw 0x0010c80001111000 0x0801ce0000011c00

def z424 : W := mkw 0x2913fe096113dc25 0x0801fe01e001fc07

def z425 : W := mkw 0x10e4012402640110 0xf3fe002603fe0198

def z426 : W := mkw 0x06c1212092408100 0x0000000000000000

def z427 : W := mkw 0x4ce5212490000000 0x0000000000000000

def z428 : W := mkw 0x06c16160b7c1a386 0x4681c1e1ff800387

def z429 : W := mkw 0x0118c8d061991244 0xfbb9cfc0e3b91c00

def z430 : W := mkw 0x0002140004026882 0xbd463e211c47ff87

def z431 : W := mkw 0x00c1600003418000 0x4281c00003800000

def z432 : W := mkw 0x0002160b08000421 0xbd463e3f1c011e67

def z433 : W := mkw 0x5cffbfffd8880350 0xecfffffffc0003f8

def z434 : W := mkw 0x29f7fe096377dc25 0xfbfffe01e3fffc07

def z435 : W := mkw 0x06c16160b7c1a386 0x42c1f1e0ffc0e180

def z436 : W := mkw 0x28f7fc000377d800 0x42fff00003fee000

def z437 : W := mkw 0x08f7fc0001111000 0xfbfffe0003b91c00

def z438 : W := mkw 0x04c1212090000000 0x004030201c000000

def z439 : W := mkw 0x1118cad963fd1775 0xffb9cfd9e3ff1fff

def z440 : W := mkw 0x0000000000024c29 0x0100000000061c78

def z441 : W := mkw 0x28e774000377d800 0x1346300003fffc00

def z442 : W := mkw 0x0002160b0c02688a 0xac463e3f1c46e198

def z443 : W := mkw 0x6ce735269a66c800 0x004630261c46e000

def z444 : W := mkw 0x2ffffff9f7ffffe7 0xfffffff9ffffffe7

def z445 : W := mkw 0x4ee77566bfc1a386 0xdec7f1e7ffc1e387

def z446 : W := mkw 0x0110c80061111004 0x0001c000e0000000

def z447 : W := mkw 0x4cffbfffd8880240 0xffffffffffb80260

def z448 : W := mkw 0x26c16160b7f7fb86 0xdfc1f1e1ffffff87

def z449 : W := mkw 0x0002160b08000000 0x20060e1e00000000

def z450 : W := mkw 0x29f7fc4023ffde65 0xfbfffe0003fffe67

def z451 : W := mkw 0x0118c8d061991244 0xdeb9c1c1e3b90207

def z452 : W := mkw 0x10ec01f402ec0350 0xd6f801e003f80380

def z453 : W := mkw 0x0002140000024800 0x08003e000001fc00

def z454 : W := mkw 0x010840d021991665 0xf7b801d803b91e67

def z455 : W := mkw 0x39fffffd63ffdf75 0xffffffffe3ffffff

def z456 : W := mkw 0x06c335229e42e98a 0x004630261c46e198

def z457 : W := mkw 0x4ed3ff6bffc1a386 0xdec1ffe1ffc1e387

def z458 : W := mkw 0x28e734000266c800 0xf3fe300003fee000

def z459 : W := mkw 0x07c963f9f7c9a7e7 0xdec1f1f9ffc1e3e7

def z460 : W := mkw 0x10c801f402c80350 0xd6c001fe03c003f8

def z461 : W := mkw 0x0718cbf9f59937e7 0xffb9cff9ffb91fe7

def z462 : W := mkw 0x08f7bc0002640000 0xfbfffe0003fe0000

def z463 : W := mkw 0x4effbfbfde40a182 0xecfffffffc40e180

def z464 : W := mkw 0x0001600001018000 0x0801f0000001e000

def z465 : W := mkw 0x00000209040024a3 0xbd403e391c41ffe7

def z466 : W := mkw 0x11fcc9f463fd1354 0x42b9c1c0e3b80000

def z467 : W := mkw 0x08ffbe9940000000 0xecffffd9e0000000

def z468 : W := mkw 0x28f7fc000113d800 0xe8fffe000001fc00

def z469 : W := mkw 0x0018c8d001991240 0xffb9cfd803b91e60

def z470 : W := mkw 0x00c0012002400100 0x0040002000400180

def z471 : W := mkw 0x020040002501a086 0x000000000001e007

def z472 : W := mkw 0x0002160b0c026cab 0x25060e3f1c061fff

def z473 : W := mkw 0x48ffbe9f48000000 0xe8fffe1e00000000

def z474 : W := mkw 0x010842d961890665 0xde81c1d9e3810267

def z475 : W := mkw 0x10ec01b4002c0050 0xe5fe01fe003e0078

def z476 : W := mkw 0x493ededf69991665 0xffbfcfdfe3b91e67

def z477 : W := mkw 0x0002564b2d836eaf 0xffc7ffffffc7ffff

def z478 : W := mkw 0x00fc8bbd40000000 0xecffcfffe0000000

def z479 : W := mkw 0x00ec01f400880240 0xf7fe01fe03b80260

def z480 : W := mkw 0x0000000000000000 0x11000000004603f8

def z481 : W := mkw 0x200040000777fcab 0x1300000003ffffff

def z482 : W := mkw 0x28f7fc4023f7da04 0xffffffc1e3fffe07

def z483 : W := mkw 0x0000000002640000 0x1300000003fe0000

def z484 : W := mkw 0x44ec03bfd8000000 0xe4fe01fffc000000

def z485 : W := mkw 0x0008029940000000 0x040001d9e0000000

def z486 : W := mkw 0x0ef7fd60b7c1a386 0xfeffffe1ffc1e387

def z487 : W := mkw 0x10ec01f406ee6ffb 0xf7fe01fe03ffffff

def z488 : W := mkw 0x0010880000000000 0xe8b9ce0000000000

def z489 : W := mkw 0x0118cad961991665 0x0c01cfd9e0011e67

def z490 : W := mkw 0x4cffbfbfdc002082 0xfcfffffffc41e387

def z491 : W := mkw 0x0603760bbd03ecaf 0xbd47fe3ffc47ffff

def z492 : W := mkw 0x0110ca4961911625 0xde81cfc1e3811e07

def z493 : W := mkw 0x04c1212090000000 0x4081c1c0e0000000

def z494 : W := mkw 0x38f7fc4003ffdb50 0xfbfffe0003fffff8

def z495 : W := mkw 0x07d9e9f0f7d9b3c6 0xdef9f1e1fff9e387

def z496 : W := mkw 0x6dfffffffbffde65 0xfffffffffffffe67

def z497 : W := mkw 0x10ed61f403ed8350 0xfffff1fe03ffe3f8

def z498 : W := mkw 0x0118c8d061991244 0xf7b9c1d8e3b80260

def z499 : W := mkw 0x0018cad961810204 0xfeb9cfd9e3810207

def z500 : W := mkw 0x00ee17bf0c026cab 0xfdfe3fff1c47ffff

def z501 : W := mkw 0x06004160b7c1a386 0x160001e1ffc1e387

def z502 : W := mkw 0x28e734020e66e88a 0x004630261c46e198

def z503 : W := mkw 0x0010c80001111000 0x42b9c00003b80000

def z504 : W := mkw 0x00ec01f402c00300 0xf6fe01fe03c00380

def z505 : W := mkw 0x06c961f0b7c9a3c6 0xfff9f1f9fff9e3e7

def z506 : W := mkw 0x1000012400000110 0x0000002600000198

def z507 : W := mkw 0x00c0012000000000 0xc4c001e000000000

def z508 : W := mkw 0x0200404023c18304 0x0200000003800000

def z509 : W := mkw 0x48129e0b48000000 0x00000e0000000000

def z510 : W := mkw 0x0100424921991665 0xbf000e1903b91e67

def z511 : W := mkw 0x060120009400a082 0x000030001c00e000

def z512 : W := mkw 0x113c8a9d403c1471 0x213e0e1e003e1c78

def z513 : W := mkw 0x08369c0000000000 0x203e0e0000000000

def z514 : W := mkw 0x10e4016402e40310 0xd6c601e603c60398

def z515 : W := mkw 0x28f7fe0b0b77d800 0xfffffe3f1ffffc00

def z516 : W := mkw 0x10ec01b402640110 0xe4fe01fe00460198

def z517 : W := mkw 0x0002160b08024800 0xbd463e3f1c47fc00

def z518 : W := mkw 0x10e4004002ec0350 0xf3fe000003fe03f8

def z519 : W := mkw 0x06016000b501a086 0x9c41f021fc41e387

def z520 : W := mkw 0x0000000000000000 0x9c00000100010207

def z521 : W := mkw 0x0002160b0c026cab 0x21463e3e1c46fdf8

def z522 : W := mkw 0x00c801f002c80340 0xf7f801f803f803e0

def z523 : W := mkw 0x4dfffffffd9b7eef 0xffffffffffffffff

def z524 : W := mkw 0x06ed61f4b7c1a386 0xfefff1ffffc1e387

def z525 : W := mkw 0x00000000040024ab 0x00000000000003ff

def z526 : W := mkw 0x10ee17ff0aee4f79 0xf7fe0ffe03fe1ff8

def z527 : W := mkw 0x0112de0b6d137caf 0xbd47fe3ffc47ffff

def z528 : W := mkw 0x28f7fc0003759000 0xeafffe0003b80000

def z529 : W := mkw 0x06004160b5812386 0xde81c1e1ff810387

def z530 : W := mkw 0x0002160b0c026cab 0x29063e1f1c07fc7f

def z531 : W := mkw 0x4effffbffd01a086 0xecfffffffc01e007

def z532 : W := mkw 0x20c160000377d800 0xdbc1f00003fffc00

def z533 : W := mkw 0x7cffffffdbffdb50 0xfffffffffffffff8

def z534 : W := mkw 0x00188a9940000421 0xfdb9cfd9e0011e67

def z535 : W := mkw 0x4cffbfbfdc026cab 0xecfffffffc01fc07

def z536 : W := mkw 0x2100404023ffde65 0x1300000003fffe67

def z537 : W := mkw 0x00c0000002400000 0xd2c0000003c00000

def z538 : W := mkw 0x06e56160b7e5a386 0xfffff1e1ffffe387

def z539 : W := mkw 0x10ec01f402ec0350 0x53b801c003fe03f8

def z540 : W := mkw 0x110803fd60880775 0x040001ffe00003ff

def z541 : W := mkw 0x1002164b0eee6ffb 0xbf463e3f1fffffff

def z542 : W := mkw 0x0118cadb6d9936ef 0xffb9cfffffb91fff

def z543 : W := mkw 0x08f5a80000000000 0x40b9c00000000000

def z544 : W := mkw 0x4008029f48000000 0x0000001e00000000

def z545 : W := mkw 0x01188ad960880665 0xecb9cfd9e0000267

def z546 : W := mkw 0x10ec01f402ec0350 0xf7b801d803b80260

def z547 : W := mkw 0x6cfffdb4d377d800 0xfbffffc0e3fffc00

def z548 : W := mkw 0x07dbfffbffdbffef 0xffffffffffffffff

def z549 : W := mkw 0x28f7fe0b0f77fcab 0xfbfffe011ffffc07

def z550 : W := mkw 0x0118ca9941191461 0xfbb9ce1803b91c60

def z551 : W := mkw 0x28f7fd6003f7db00 0xffffffe003ffff80

def z552 : W := mkw 0x0600036bbc8027af 0x040001fffc0003ff

def z553 : W := mkw 0x0002160b0c026cab 0xac463e3f1c01fc07

def z554 : W := mkw 0x3000404003ffdb50 0x1300000003fffff8

def z555 : W := mkw 0x1118cbfd61991775 0xffb9cfffe3b91fff

def z556 : W := mkw 0x08f7bc0000024800 0xf9fffe000047fc00

def z557 : W := mkw 0x28f69c0002765800 0xf3fe0e0003fe1c00

def z558 : W := mkw 0x0000000000000000 0x984030000041e000

def z559 : W := mkw 0x4cffbfbfd8024c29 0xedfffffffc061c78

def z560 : W := mkw 0x2837fc000137d800 0x293ffe00003ffc00

def z561 : W := mkw 0x293eded961bf5e65 0xffbfcfd9e3bf1e67

def z562 : W := mkw 0x0100404021991665 0xdf81c1c1e3b91e67

def z563 : W := mkw 0x0002140208024808 0x0006000600060018

def z564 : W := mkw 0x4effffffffc3efaf 0xffffffffffc7ffff

def z565 : W := mkw 0x0118cad9659b7eef 0xffb9cfd9e3ffffff

def z566 : W := mkw 0x0202564b2fc3efaf 0xbf463e3f1fc7ffff

def z567 : W := mkw 0x4cffbdb4d0000000 0xe8ffffc0e0000000

def z568 : W := mkw 0x4cf7bf2fd8000000 0x0847fe27fc000000

def z569 : W := mkw 0x0012de0b0d137cab 0xfffffe3f1fffffff

def z570 : W := mkw 0x4c11a800d0000000 0x0001c000e0000000

def z571 : W := mkw 0x0000004000800200 0xd68001c003800200

def z572 : W := mkw 0x07d1eb69f7d1b7a7 0xdec1ffe1ffc1ff87

def z573 : W := mkw 0x160801f4b48823d6 0x040001fffc0003ff

def z574 : W := mkw 0x460803fffc802386 0x040001fffc000387

def z575 : W := mkw 0x0000020b0c0024ab 0xb546003f1c4603ff

def z576 : W := mkw 0x16c16160b7eda3d6 0xdfc1f1e1ffffe3ff

def z577 : W := mkw 0x04c1612093418000 0xdec1f1e1ffc1e000

def z578 : W := mkw 0x0000000004026cab 0x9d4030211c47ffff

def z579 : W := mkw 0x1000004000880350 0x00000000000003f8

def z580 : W := mkw 0x440a17bfdc026cab 0xbd463ffffc47ffff

def z581 : W := mkw 0x54ec03ffdaec0350 0xf7fe01fffffe03f8

def z582 : W := mkw 0x0008009000000000 0xe4b801d800000000

def z583 : W := mkw 0x10fcc9f403fd1350 0xffffcffe03ff1ff8

def z584 : W := mkw 0x00e4012400000000 0x0046002600000000

def z585 : W := mkw 0x0000000000000000 0xb500001800000260

def z586 : W := mkw 0x102c0094002c0050 0x0038000000380000

def z587 : W := mkw 0x06c3776bbfc1a386 0xfec7ffffffc1e387

def z588 : W := mkw 0x0000000000000421 0x1100000000011e67

def z589 : W := mkw 0x0002160b0c002082 0xbc463e3f1c41e387

def z590 : W := mkw 0x28e774000367c800 0xdac7f00003c7e000

def z591 : W := mkw 0x011aded9619b5e65 0xffffffd9e3fffe67

def z592 : W := mkw 0x0002160b0c026cab 0x08463e271c47fd9f

def z593 : W := mkw 0x1008009400080050 0x0000001e00000078

def z594 : W := mkw 0x06c16120b501a086 0xccc1f1e1fc01e007

def z595 : W := mkw 0x000000000402688a 0x000000000046e198

def z596 : W := mkw 0x06c16160b3c18304 0xde81c1c1e3810207

def z597 : W := mkw 0x0000020b08000429 0x0000001e00000078

def z598 : W := mkw 0x6c13fe0bd913d800 0x0801fe01fc01fc00

def z599 : W := mkw 0x06c37562bfc3eb8e 0xdec7f1e7ffc7e39f

def z600 : W := mkw 0x4dfdebfdf1991665 0xffb9cfd9e3b91e67

def z601 : W := mkw 0x383e9c94003e5850 0x213e0e1e003e1c78

def z602 : W := mkw 0x16ed61f4b3ed8354 0xf7ffc1fee3fe03f8

def z603 : W := mkw 0x100a17ff0c8a6ffb 0xbd463fff1c47ffff

def z604 : W := mkw 0x0000020900000421 0xbd460e3f00471fff

def z605 : W := mkw 0x483e9e9f4c026cab 0xbd7e3e3f1c47ffff

def z606 : W := mkw 0x06c16160b3c18304 0xdac1f1c0e3c1e000

def z607 : W := mkw 0x00ec01b400000000 0xf5fe01fe004603f8

def z608 : W := mkw 0x0000400021010004 0x0801c001e0010007

def z609 : W := mkw 0x10ec01f402ec0350 0x42fe01e603fe0198

def z610 : W := mkw 0x10e6172f0e666dbb 0xbd463e3f1c47ffff

def z611 : W := mkw 0x16e56164b7e5a396 0xdec7f1e7ffc7e39f

def z612 : W := mkw 0x06d1e960b7d1b386 0xfff9ffe1fff9ff87

def z613 : W := mkw 0x00ee17bf08000000 0xecfe3fff1c000000

def z614 : W := mkw 0x10ec01f402ec0350 0xe6fe01fe03b80000

def z615 : W := mkw 0x4cffffbfd9111000 0xffffffffffb91c00

def z616 : W := mkw 0x10ec01f406ec23d2 0xfffe31ff1fffe3ff

def z617 : W := mkw 0x5cffbfffdaec0350 0xeeffffffffb80000

def z618 : W := mkw 0x0000004000880240 0x1300000003b80260

def z619 : W := mkw 0x0000000000000000 0xf3b8000003b80000

def z620 : W := mkw 0x000214020c02688a 0xb546303e1c46e3f8

def z621 : W := mkw 0x4c3e9fbfd8000000 0x243e0ffffc000000

def z622 : W := mkw 0x38fde9f403fd9350 0x42b9c1c003b80000

def z623 : W := mkw 0x0000000004002082 0x080030011c01e007

def z624 : W := mkw 0x4cffffbfdb418000 0xfeffffffffc1e000

def z625 : W := mkw 0x2811e80001119000 0x0001c00000000000

def z626 : W := mkw 0x06c16160b3c18304 0xcec1f1e1ff800000

def z627 : W := mkw 0x06c16000b741a086 0xdac1f001ffc1e007

def z628 : W := mkw 0x0002160900024c21 0xbd463e190047fe67

def z629 : W := mkw 0x0002160b0c026cab 0x0c003e3f1c01ffff

def z630 : W := mkw 0x29fffcd063ffda44 0xfbffffc0e3fffc00

def z631 : W := mkw 0x1000004002ec0350 0xb746003e03fe03f8

def z632 : W := mkw 0x06c3776bbfc3efaf 0xdec1ffe1ffc1ff87

def z633 : W := mkw 0x440801b4d0000000 0x000001c0e0000000

def z634 : W := mkw 0x102c01f400ac0350 0x253e01fe003e03f8

def z635 : W := mkw 0x10c0016002ec0350 0xd7c001e003fe03f8

def z636 : W := mkw 0x1024000400240010 0x0006000600060018

def z637 : W := mkw 0x00f4c80003751000 0xfbffce0003ff1c00

def z638 : W := mkw 0x0110ca0961111425 0xbd01ce19e0011e67

def z639 : W := mkw 0x102e169f082e4c79 0x213e0e1e003e1c78

def z640 : W := mkw 0x06c1636bbfc1a7af 0xdec1f1ffffc1e3ff

def z641 : W := mkw 0x38fde9f403fd9350 0xf7ffc1fe03fe03f8

def z642 : W := mkw 0x04c16160b1810204 0xdec1f1e1ff810207

def z643 : W := mkw 0x28d3fc000353d800 0xdac1fe0003c1fc00

def z644 : W := mkw 0x0100004020880665 0x0000000000000267

def z645 : W := mkw 0x0110ca0961111425 0xfbb9ce01e3b91c07

def z646 : W := mkw 0x0000000000000000 0xb9000e0000011c00

def z647 : W := mkw 0x0000000000000000 0x9440002000400380

def z648 : W := mkw 0x6cffffbfdb759000 0xeeffffffffb80000

def z649 : W := mkw 0x0000400001111000 0x1300000003b91c00

def z650 : W := mkw 0x10ec01b4026c0150 0x217e003e007e01f8

def z651 : W := mkw 0x16ed61f4b3ed8354 0x42b9c1c0e3b80000

def z652 : W := mkw 0x483c889440000000 0x0038000000000000

def z653 : W := mkw 0x38ef35f402eecb50 0xf7fe31fe03fee3f8

def z654 : W := mkw 0x08f7fc0003418000 0xfafffe0003c1e000

def z655 : W := mkw 0x100801f402ec0350 0x170001fe03fe03f8

def z656 : W := mkw 0x28f7fe0b0b77dc29 0xfbfffe1e03fffc78

def z657 : W := mkw 0x02c1604027c1a386 0xdac1f00003c1e387

def z658 : W := mkw 0x0000000000024800 0x110000000047fc00

def z659 : W := mkw 0x493e9e9f48181461 0x213e0e1e00381c60

def z660 : W := mkw 0x0000404021810204 0x4281c1c0e3800000

def z661 : W := mkw 0x10e615260e66699a 0x004630261c46e198

def z662 : W := mkw 0x0002160b0c026cab 0xb9463e011c47fc07

def z663 : W := mkw 0x4cffbfbfd8000000 0x60bfcfdee0000000

def z664 : W := mkw 0x17fdebfdf7fdb7f7 0xffffffffffffffff

def z665 : W := mkw 0x11fedfff6fff7fff 0xffffffffffffffff

def z666 : W := mkw 0x06c121209640a182 0x9c4030211c41e387

def z667 : W := mkw 0x00c374000343c800 0xfbc7fe0003c7fc00

def z668 : W := mkw 0x00c160000741a082 0xdec1f0211fc1e387

def z669 : W := mkw 0x2ef7fd60b3f7db04 0xfbffffc0e3fffc00

def z670 : W := mkw 0x28f7fe090377dc21 0xfffffe1903fffe67

def z671 : W := mkw 0x4fffffffffd9b7e7 0xfffffffffff9ffe7

def z672 : W := mkw 0x4effbffffc802386 0xecfffffffc000387

def z673 : W := mkw 0x0118cad961991665 0x63b9cfd8e3b81c60

def z674 : W := mkw 0x2813fe0b0d13fcab 0xbd47fe3f1c47ffff

def z675 : W := mkw 0x2813fc000113d800 0xb947fe000047fc00

def z676 : W := mkw 0x38fffc94037fd850 0xfbfffe1e03fffc78

def z677 : W := mkw 0x0813bc0000000000 0x0801fe0000000000

def z678 : W := mkw 0x00c0416023c10304 0xdec1c1e1e3c10387

def z679 : W := mkw 0x00c2176b0ec26fab 0xffc63fff1fc7ffff

def z680 : W := mkw 0x0010ca0901111421 0xffb9ce1903b91e67

def z681 : W := mkw 0x06c37560b7c3eb86 0xffc7ffe1ffc7ff87

def z682 : W := mkw 0x11ec03fd62ec0775 0xf7fe01ffe3fe03ff

def z683 : W := mkw 0x6cffffbfd913d800 0xecfffffffc01fc00

def z684 : W := mkw 0x10ec01f402ec0350 0x63be01de03be0078

def z685 : W := mkw 0x01108a0940101421 0x00000e0000001c00

def z686 : W := mkw 0x28e5200002648000 0x0000000000000000

def z687 : W := mkw 0x100801f400880350 0xb54601fe004603f8

def z688 : W := mkw 0x000214020c02688a 0x9c4630271c47e39f

def z689 : W := mkw 0x0118cad961991665 0x46b9c1d9e3b80267

def z690 : W := mkw 0x0002160b08000000 0x08003e011c000000

def z691 : W := mkw 0x10e4012402640110 0xb546003e004603f8

def z692 : W := mkw 0x07d9ebf9f3d99765 0xffb9cfd9e3b91e67

def z693 : W := mkw 0x0000000004026cab 0x000000000001fc07

def z694 : W := mkw 0x5cfda9f4d2ec0350 0x42b9c1c0e3b80000

def z695 : W := mkw 0x28f7fc020f77f88a 0xfbfffe261ffffd98

def z696 : W := mkw 0x0711ea09f511b4a7 0x0801fe01fc01fc07

def z697 : W := mkw 0x200040000113d800 0x000000000001fc00

def z698 : W := mkw 0x28f5e80003759000 0xfbb9ce0003b91c00

def z699 : W := mkw 0x011adedb6d9b7eef 0xffb9ffd9ffb9fe67

def z700 : W := mkw 0x000840d021890244 0xffb9c1d9e3b90267

def z701 : W := mkw 0x4c03340298000000 0x000030001c000000

def z702 : W := mkw 0x4cef37bfd8000000 0x044631fffc000000

def z703 : W := mkw 0x0000000004002082 0x040000211c000387

def z704 : W := mkw 0x06c00160b6c02386 0xd6c001e1ffc00387

def z705 : W := mkw 0x28f7fc000777f882 0xfffffe211fffff87

def z706 : W := mkw 0x011adedb69991665 0xffffffffffb91e67

def z707 : W := mkw 0x4c13be0bd8000000 0xcc81ffc1fc000000

def z708 : W := mkw 0x4dffbfbfd8101421 0xecfffffffc001c00

def z709 : W := mkw 0x0200404025812386 0x1200000003810387

def z710 : W := mkw 0x10ec01f402ec0350 0x73be01de03fe03f8

def z711 : W := mkw 0x4cffbfbfd8000421 0xfdfffffffc471fff

def z712 : W := mkw 0x4cffbdb6d8000000 0xccfff1e7fc000000

def z713 : W := mkw 0x28f7fc000377d800 0xeafffe0003b9fc00

def z714 : W := mkw 0x0419aa99d0000000 0xecb9ffd9fc000000

def z715 : W := mkw 0x4cffbfbfd8024c29 0xfdfffffffc47fc78

def z716 : W := mkw 0x0200404027c1a386 0x9e00000103c1e387

def z717 : W := mkw 0x0000404025812286 0xde81f1c1ff81e207

def z718 : W := mkw 0x0318cad967d9b7e7 0x33380e1803f9ffe7

def z719 : W := mkw 0x44fc8bbfd8000000 0xecffcffffc000000

def z720 : W := mkw 0x06c3776bbbc3cf2d 0x6387cfdee3861c78

def z721 : W := mkw 0x06e56160b7e5a386 0xdef9f1e1fff9e387

def z722 : W := mkw 0x06c16120b741a186 0xccc1f1e1fc41e187

def z723 : W := mkw 0x00f6dc0003775800 0xfbfffe0003fffc00

def z724 : W := mkw 0x28f7fd200377d900 0xfbfffe2003fffd80

def z725 : W := mkw 0x06c16160b7c1a386 0xdec1f1ffffc1e3ff

def z726 : W := mkw 0x00188a9b48000000 0xecb9cffffc000000

def z727 : W := mkw 0x28e734000266c800 0xfbfe3e0003fffc00

def z728 : W := mkw 0x0200404027c1a386 0xdec1f1e1ffc1e387

def z729 : W := mkw 0x122c40d427eda3d6 0x333e001e03ffe3ff

def z730 : W := mkw 0x4cffbdb6d8000000 0xe8ffffe6fc000000

def z731 : W := mkw 0x01004040259b7eef 0x1300000003b9fe67

def z732 : W := mkw 0x14ed21f492ec0350 0xf7fe31fe1ffe03f8

def z733 : W := mkw 0x0110c84021991665 0xffb9cfc1e3b91e67

def z734 : W := mkw 0x04e5212090000000 0xecfff1e1fc000000

def z735 : W := mkw 0x2ef7fd209377d900 0xfbfffe0003fffc00

def z736 : W := mkw 0x4cffbfbfd8024c29 0xecfffffffc001c00

def z737 : W := mkw 0x4cfdabbfd8000000 0xccf9f1fffc000000

def z738 : W := mkw 0x28f69c0002765800 0xfbfe3e0003fffc00

def z739 : W := mkw 0x04c1212094002082 0xccc1f1e1fc01e007

def z740 : W := mkw 0x0018cad961911204 0xffb9cfd9e3b91e07

def z741 : W := mkw 0x0200424927c1a7a7 0xbf000e1903c1ffe7

def z742 : W := mkw 0x2200404027e7eb86 0x1200000003c7e387

def z743 : W := mkw 0x0200404027c3efaf 0x1200000003c1ff87

def z744 : W := mkw 0x4cfda9b4d0000000 0xecfff1fffc000000

def z745 : W := mkw 0x162d6094b52da0d6 0x293ff01ffc3fe07f

def z746 : W := mkw 0x0000000000000000 0xccc1f1e1fc000000

def z747 : W := mkw 0x0200404027c1a386 0x020000000381e007

def z748 : W := mkw 0x04c3352090000000 0xecc7ffe1fc000000

def z749 : W := mkw 0x010802d9648826ef 0x040001d9e00003ff

def z750 : W := mkw 0x0cf7bf2b98000000 0xecfffffffc000000

def z751 : W := mkw 0x6cffbfbfd8365c29 0xedfffffffc3e1c78

def z752 : W := mkw 0x01004040259936ef 0x1300000003b91fff

def z753 : W := mkw 0x4dffbfbfd8080461 0xecfffffffc000060

def z754 : W := mkw 0x01004040259936e7 0x1300000003f9ffe7

def z755 : W := mkw 0x4cffbfbfd8000000 0x0c47fffffc000000

def z756 : W := mkw 0x16e56164b7e5a396 0xfffff1e7ffffe39f

def z757 : W := mkw 0x102c01f402ec0350 0x373e01fe03fe03f8

def z758 : W := mkw 0x4d13fe0bfd137caf 0x0801fe01fc01fc07

def z759 : W := mkw 0x0118cad961991665 0x4eb9cfd9e3b91e67

def z760 : W := mkw 0x4de77566b9991665 0x134630261fb91e67

def z761 : W := mkw 0x04c3352298000000 0xccc7f1e7fc000000

def z762 : W := mkw 0x4cffbfbfd8000000 0x68bfffdffc000000

def z763 : W := mkw 0x4c3e9fbfd8000000 0xecbfcffffc000000

def z764 : W := mkw 0x02c1604027c1a386 0x1240300003c1e387

def z765 : W := mkw 0x4cfda9b4d0000000 0x48b9f1c1fc000000

def z766 : W := mkw 0x7cffbfbfda66c910 0xecfffffffc46e198

def z767 : W := mkw 0x10ee17ff0eee6ffb 0x4ab83fc11fb9fc07

def z768 : W := mkw 0x4cffbfbfd8024c29 0xfdfffffffc071e7f

def z769 : W := mkw 0x28f7fc000377d800 0xfbfffe1e03fffc78

def z770 : W := mkw 0x4cffbfbfd8000000 0xfdfffffffc460000

def z771 : W := mkw 0x04188bb9d0000000 0xecb9cff9fc000000

def z772 : W := mkw 0x04e5212490000000 0xccc7f1e7fc000000

def z773 : W := mkw 0x20e654000377d800 0xfbfe3e0003fffc00

def z774 : W := mkw 0x010802db6c8826ef 0x040001d9fc000267

def z775 : W := mkw 0x28f7fd240377d800 0xfbfffe2603fffc00

def z776 : W := mkw 0x2913fe0b6d13fcaf 0x0801fe01fc01fc07

def z777 : W := mkw 0x4cffbfbfd8000000 0x4cb9fffffc000000

def z778 : W := mkw 0x2cf7fd209377d800 0xfbfffe201ffffc00

def z779 : W := mkw 0x04c921b090000000 0xecf9f1f9fc000000

def z780 : W := mkw 0x030040402599b6e7 0x1300000003b9fe67

def z781 : W := mkw 0x640843bfdb77d800 0x170001fffffffc00

def z782 : W := mkw 0x06c16160b7c1a386 0xffc1f1f9ffc1e3e7

def z783 : W := mkw 0x04c1212090000000 0xecc7f1fffc000000

def z784 : W := mkw 0x44188bbfd8000000 0x0c01cffffc000000

def z785 : W := mkw 0x693e9e9f483e5c61 0x213e0e1e003e1c60

def z786 : W := mkw 0x2837fc000377d800 0x3b3ffe0003fffc00

def z787 : W := mkw 0x28f7fd200377d800 0xffffffe003fffc00

def z788 : W := mkw 0x00ec01f400880240 0xf7fe01fe03fe03f8

def z789 : W := mkw 0x0118cad961991665 0x6bb9cfd9e3b91c67

def z790 : W := mkw 0x44c923bfd8000000 0x4481c1fffc000000

def z791 : W := mkw 0x04fdabbdd0000000 0xecfffffffc000000

def z792 : W := mkw 0x16e56160b7eda3d6 0xfffff1e1ffffe3ff

def z793 : W := mkw 0x0118c8d061991244 0xffb9cfc1e3b91e07

def z794 : W := mkw 0x29ef36d962eece65 0x044631d9e046e267

def z795 : W := mkw 0x28f7fc000377d800 0x4afffe0003fffc00

def z796 : W := mkw 0x00e4020b0e6424ab 0xf7fe003f1ffe03ff

def z797 : W := mkw 0x4cffbfbfd8101000 0xedfffffffc381c00

def z798 : W := mkw 0x1118cad961991775 0xffb9cfd9e3b91fff

def z799 : W := mkw 0x010802d9648826e7 0x040001f9fc0003e7

def z800 : W := mkw 0x0118cad961991665 0xfbb9cfc1e3b91c07

def z801 : W := mkw 0x28f5ea0b0f75b4ab 0x46b9c03f1fb803ff

def z802 : W := mkw 0x0202544027c3eb86 0xbb463e0003c7ff87

def z803 : W := mkw 0x3efde9f4b3fd9354 0x42b9c1c0e3b80000

def z804 : W := mkw 0x4cffbfbfd8000000 0xecfffffffc460198

def z805 : W := mkw 0x4cffbfbfd8000000 0xccf9ffe1fc000000

def z806 : W := mkw 0x0012dc0001135800 0xfbb9fe0003b9fc00

def z807 : W := mkw 0x1200404027eda3d6 0x1200000003f9e387

def z808 : W := mkw 0x2010c8000377d800 0x33380e0003fffc00

def z809 : W := mkw 0x381bfdf4019bdb50 0x0c01fffe0001fff8

def z810 : W := mkw 0x00ec00d002ec0240 0xf7fe01fe03fe03f8

def z811 : W := mkw 0x4cd3bf2bd8000000 0xecc7fffffc000000

def z812 : W := mkw 0x5cffbfbfd82c0050 0xfdfffffffc7e03f8

def z813 : W := mkw 0x4cd1a920d0000000 0xccc1f1e1fc000000

def z814 : W := mkw 0x4cffbfbfda408000 0xecfffffffc40e000

def z815 : W := mkw 0x06c16160b7c1a386 0xfff9f1e1fff9e387

def z816 : W := mkw 0x06c16160b7c9a3c6 0xdfc1f1e1fff9e3e7

def z817 : W := mkw 0x100800d002ec0350 0xf7fe01fe03fe03f8

def z818 : W := mkw 0x4c3fbe9fd8000000 0xecbfffdffc000000

def z819 : W := mkw 0x0002160b0c026cab 0x0c463e3f1c47ffff

def z820 : W := mkw 0x2e13fe0bbd13fcaf 0x0801fe01fc01fc07

def z821 : W := mkw 0x0118cad961991665 0xffbfcfdfe3bf1e7f

def z822 : W := mkw 0x4cffbfbfd8000429 0xecfffffffc000078

def z823 : W := mkw 0x2ae7744027e7eb86 0x1246300003c7e387

def z824 : W := mkw 0x07c16160b7d9b3c6 0xdec1f1e1fff9e387

def z825 : W := mkw 0x2cf7fd209377d800 0xfbffffc0e3fffc00

def z826 : W := mkw 0x10ec01f402ec0350 0xfffe01ff03ff03ff

def z827 : W := mkw 0x05d9abb9d0181461 0xedf9fff9fc381c60

def z828 : W := mkw 0x4cf7bf2bd8000000 0xecffffe1fc000000

def z829 : W := mkw 0x4cd3bf2bd8000000 0x4881ffc1fc000000

def z830 : W := mkw 0x2cf7fc009377d800 0xfbfffe01fffffc00

def z831 : W := mkw 0x4c3fbfbfd8000000 0x2c3ffffffc000000

def z832 : W := mkw 0x28f7fc000377d800 0xffffffc1e3fffc00

def z833 : W := mkw 0x28f7fc000377d800 0x6bbffe0003bffc00

def z834 : W := mkw 0x10ec01f422ec0354 0xf7fe01ffe3fe03ff

def z835 : W := mkw 0x4a3ededf6fc1a386 0x323e0e1e03c1e387

def z836 : W := mkw 0x2813fc000113d800 0x4ab9fe0003b9fc00

def z837 : W := mkw 0x3ee735249666e992 0x004630261c46e198

def z838 : W := mkw 0x0000404025836eaf 0x1300000003c7ffff

def z839 : W := mkw 0x16c16160b7c9a3d6 0xdec1f1e1ffc1e3ff

def z840 : W := mkw 0x0202564b2fc3efaf 0x33060e1e03c7ffff

def z841 : W := mkw 0x0118cad961991665 0x73b9cfd8e3b91e67

def z842 : W := mkw 0x4c1bbe9bd8000000 0xecfffffffc000000

def z843 : W := mkw 0x29f7fc006377d804 0xfbfffe00e3fffc00

def z844 : W := mkw 0x0118cad961991665 0xfff9fff9ffb91e67

def z845 : W := mkw 0x5c13be4bdaec0350 0x1b01fe01fffe03f8

def z846 : W := mkw 0x113e9e9f483e5c79 0x213e0e1e003e1c78

def z847 : W := mkw 0x4cffbfbfd8024808 0xecfffffffc060018

def z848 : W := mkw 0x4cffbfbfd8000000 0xfcfffffffc400380

def z849 : W := mkw 0x0118cad961991665 0x67b9cfd9e3b81e67

def z850 : W := mkw 0x04c3352090024800 0xfdc7ffe1fc47fc00

def z851 : W := mkw 0x4cfda9b4d4026cab 0x51b9c1c0e047ffff

def z852 : W := mkw 0x6cffbfbfd8264800 0xecfffffffc060000

def z853 : W := mkw 0x4c1bbfbfd8000000 0x0801ffc1fc000000

def z854 : W := mkw 0x28f7fc000113d800 0xfbfffe0003b9fc00

def z855 : W := mkw 0x2e369d60b4b67b86 0x253e0fe1fc3e1f87

def z856 : W := mkw 0x020040402581a386 0x000000000001e387

def z857 : W := mkw 0x04c1212090000000 0xdcc1f1e1fc010207

def z858 : W := mkw 0x4c1bbe9bd8000000 0x48b9ffc1fc000000

def z859 : W := mkw 0x0012de0b0d137cab 0x0801fe011c01fc07

def z860 : W := mkw 0x4c19abbfd8000000 0x0401c1fffc000000

def z861 : W := mkw 0x5ce735269e66699a 0x004630261c46e198

def z862 : W := mkw 0x483e9e9f48024c29 0x203e0e1e00001c00

def z863 : W := mkw 0x28f7fc000377d800 0xfffffe3e03fffc00

def z864 : W := mkw 0x06c16160b7c1a386 0xdfc1f1e1ffc7e3ff

def z865 : W := mkw 0x04c1216096c02382 0xdec1f1e1ffc1e387

def z866 : W := mkw 0x11f4cb2d63751535 0x0847ce27e0471d9f

def z867 : W := mkw 0x0cffbdb490000000 0xecfffffffc000000

def z868 : W := mkw 0x4ee56164b7c1a386 0xdec1f1e1ffc1e387

def z869 : W := mkw 0x2200404027f7ffaf 0x1300000003ffffff

def z870 : W := mkw 0x0cf5a92090000000 0xccf9f1e1fc000000

def z871 : W := mkw 0x14ec01f492ec0350 0xf7fe01fffffe03f8

def z872 : W := mkw 0x07d9abb9d658b5e3 0x21783e381c78fde0

def z873 : W := mkw 0x2836dc000377d800 0xfbbfce0003fffc00

def z874 : W := mkw 0x011adcd26d9b7ace 0x42fff1e6fffee198

def z875 : W := mkw 0x04c1212090000000 0xdcc1f1e1fc41e000

def z876 : W := mkw 0x04c1232990000421 0xfdc1fff9fc011e67

def z877 : W := mkw 0x10e4004002ec0350 0xf7fe003e03fe03f8

def z878 : W := mkw 0x38f7fc040377d810 0xfbfffe0603fffc18

def z879 : W := mkw 0x4cef37bfd8000000 0xccc7f1fffc000000

def z880 : W := mkw 0x06e56160b7e5a386 0xdec7f1e1ffc7e387

def z881 : W := mkw 0x06016040b581a286 0x4a81f1c1ff81e007

def z882 : W := mkw 0x4cf7bd2698000000 0xecffffe7fc000000

def z883 : W := mkw 0x4ce5212490000000 0xccc1f1e1fc000000

def z884 : W := mkw 0x5cffbfbfda640110 0xfdfffffffc4603f8

def z885 : W := mkw 0x4dffbfbfd8181461 0xfdfffffffc391e67

def z886 : W := mkw 0x2cf7bd2090365800 0xedffffe1fc3e1c00

def z887 : W := mkw 0x28f6dc000377d800 0xf3fe0e0003fffc00

def z888 : W := mkw 0x10ed21f402ec0350 0xfffff1fe03fe03f8

def z889 : W := mkw 0x2813fc000377d800 0xfbb9fe0003fffc00

def z890 : W := mkw 0x4c13bf2bd8000000 0x0c01ffe1fc000000

def z891 : W := mkw 0x28f7fc000377d800 0x73bfce0003fffc00

def z892 : W := mkw 0x100801f400880350 0xf7fe01fe03fe03f8

def z893 : W := mkw 0x4cffbe9bd8000000 0xecffffd9fc000000

def z894 : W := mkw 0x04c1212090000000 0x4881f1c1fc000000

def z895 : W := mkw 0x4cffbfbfda664800 0xfffffffffffffc00

def z896 : W := mkw 0x06c16160b7c1a386 0xdec7f1e7ffc7e39f

def z897 : W := mkw 0x16c16160b7eda3d6 0xffc7f1ffffffe3ff

def z898 : W := mkw 0x4cfdabbfd8000000 0x40b9c1c1fc000000

def z899 : W := mkw 0x16ed21f492ec8350 0xf7fe01fe03fe03f8

def z900 : W := mkw 0x0200404027c1a386 0xb746003e03c7e3ff

def z901 : W := mkw 0x0002160b0c026cab 0x31463e3e1c47ffff

def z902 : W := mkw 0x00c1604027c1a286 0xdec1f1e1ffc1e387

def z903 : W := mkw 0x6cffbfbfda66c800 0xfdfffffffc47fc00

def z904 : W := mkw 0x100a15f4008a4b50 0xbd463ffe0047fff8

def z905 : W := mkw 0x6cf7fd249377d800 0xfbfffe0003fffc00

def z906 : W := mkw 0x26c16160b7f5b386 0xdec1f1e1fff9e387

def z907 : W := mkw 0x102c00d400ac0250 0xf7fe01fe03fe03f8

def z908 : W := mkw 0x10ec0094026c0050 0xf7fe003e03fe03f8

def z909 : W := mkw 0x06c16160b7c1a386 0x4e81f1e1ff81e387

def z910 : W := mkw 0x00e4016002e40300 0xf7fe01fe03fe03f8

def z911 : W := mkw 0x0200404027c1a386 0x9640002003c1e387

def z912 : W := mkw 0x0118cad961991665 0xdeb9cfc1e3b91e07

def z913 : W := mkw 0x08f7fc0003519000 0xfbfffe0003f9fc00

def z914 : W := mkw 0x4cffbfbfda640000 0xfffffffffffe03f8

def z915 : W := mkw 0x00fe9fbf48000000 0xecfffffffc000000

def z916 : W := mkw 0x44188a9bd8000000 0xecb9cfd9fc000000

def z917 : W := mkw 0x001a9e9b48000000 0xecb9ffd9fc000000

def z918 : W := mkw 0x4cfda9b4d0000000 0x44b9c1e1fc000000

def z919 : W := mkw 0x6cffbfbfda66c800 0xfffffffffffee000

def z920 : W := mkw 0x06c12160b6c0a386 0xccc1f1e1fc40e387

def z921 : W := mkw 0x28f7fc000377d800 0xfffffe1803fffe60

def z922 : W := mkw 0x2836dc0001375800 0xfbfffe0003fffc00

def z923 : W := mkw 0x6cffbfbfd8365800 0xfdfffffffc7ffc00

def z924 : W := mkw 0x04c1212090000000 0x40c1f1e0fc000000

def z925 : W := mkw 0x04c16160b5812286 0xdec1f1e1ffc1e387

def z926 : W := mkw 0x4cffbfbfd8000000 0xe8ffffc1fc000000

def z927 : W := mkw 0x03004040259937e7 0x1300000003b91fe7

def z928 : W := mkw 0x04ef37bf98000000 0xecfffffffc000000

def z929 : W := mkw 0x04e5212092640000 0xfffff1e1fffe0000

def z930 : W := mkw 0x0200404027c1a386 0x0200000003800387

def z931 : W := mkw 0x0000404025812286 0x1200000003c1e387

def z932 : W := mkw 0x2ee56160b7e5a386 0xdec1f1e1ffc1e387

def z933 : W := mkw 0x38ed21f402ec8350 0xf7fe01fe03fe03f8

def z934 : W := mkw 0x10ec01f402ec0350 0x337e003e03fe03f8

def z935 : W := mkw 0x4cdbbfbfd8000000 0xccc1fffffc000000

def z936 : W := mkw 0x0200404027c1a386 0x1300000003c7e3ff

def z937 : W := mkw 0x583e9e9f482e4c79 0x213e0e1e003e1c78

def z938 : W := mkw 0x10ed21f402ec8350 0xf7fe31fe03fee3f8

def z939 : W := mkw 0x10ec01f402ec0350 0xfffe31ff1ffe03f8

def z940 : W := mkw 0x28f7fc000377d800 0x337e3e0003fffc00

def z941 : W := mkw 0x16c16160b7eda3d6 0xdec1f1e1fff9e387

def z942 : W := mkw 0x0200404027c9a3c6 0x1300000003f9e3e7

def z943 : W := mkw 0x4cffbfbfd8000000 0xfdfffffffc011c00

def z944 : W := mkw 0x0200404027c1a386 0x0200000003c0e180

def z945 : W := mkw 0x06c16160b7c1a386 0xffc7f1e1ffc7e387

def z946 : W := mkw 0x0401200090000000 0xcc81f1c1fc000000

def z947 : W := mkw 0x04c3372b98024c29 0xedc7fffffc061c78

def z948 : W := mkw 0x4c1bbe9bd8000000 0x0c01ffd9fc000000

def z949 : W := mkw 0x04c1212092400000 0xdec1f1e1ffc00000

def z950 : W := mkw 0x4cffbfbfd8024800 0xfdfffffffc47fff8

def z951 : W := mkw 0x0300404027d9b3c6 0x1200000003f9e387

def z952 : W := mkw 0x0401212090000000 0x0c01f1e1fc000000

def z953 : W := mkw 0x4cffbdb4d0000000 0xecffffe1fc000000

def z954 : W := mkw 0x5cffbfbfd8000110 0xecfffffffc000198

def z955 : W := mkw 0x06c16160b7c1a386 0x4ac1f1e1ffc1e187

def z956 : W := mkw 0x00c801f002c80340 0xf7fe01fe03fe03f8

def z957 : W := mkw 0x020040402581a286 0x120000000381e207

def z958 : W := mkw 0x0200404027e5a386 0x1300000003ffe387

def z959 : W := mkw 0x2100404027fffeef 0x1300000003ffffff

def z960 : W := mkw 0x06004160b5812386 0xdec1f1e1ffc1e387

def z961 : W := mkw 0x06c16120b501a086 0x4881f1c1fc01e007

def z962 : W := mkw 0x06016160b581a386 0x0801f1c1fc01e007

def z963 : W := mkw 0x06e56160b7c1a386 0xfefff1e1ffc1e387

def z964 : W := mkw 0x28f7fc000377d800 0xfffffe0103fffe07

def z965 : W := mkw 0x5cffbfbfda6c0150 0xedfffffffc7e01f8

def z966 : W := mkw 0x06c16040b7c1a286 0xdec1f1c1ffc1e207

def z967 : W := mkw 0x28f5e8000377d800 0xfbb9ce0003fffc00

def z968 : W := mkw 0x4cffbfbfd8000000 0xffffffffffb80000

def z969 : W := mkw 0x5cffbfbfd8240010 0xecfffffffc060018

def z970 : W := mkw 0x0002160b0c026cab 0xfdc7fffffc47ffff

def z971 : W := mkw 0x2012dc000377d800 0xfbfffe0003fffc00

def z972 : W := mkw 0x0000000004002082 0xdcc1f1e1fc41e387

def z973 : W := mkw 0x08ffbe9b48000000 0xecfffffffc000000

def z974 : W := mkw 0x4cfdabbdd0000000 0xecf9fff9fc000000

def z975 : W := mkw 0x06c16160b7c1a386 0xfec7f1ffffc1e387

def z976 : W := mkw 0x110803ff6c8827ff 0x040001fffc0003ff

def z977 : W := mkw 0x0118cad961991665 0xfff9ffd9e3f9fe67

def z978 : W := mkw 0x04c1212090000000 0x4481c1e1fc000000

def z979 : W := mkw 0x17fde9f4f3fd9354 0x42b9c1c0e3b80000

def z980 : W := mkw 0x4c1bbfbfd8000000 0xac47fffffc000000

def z981 : W := mkw 0x6cffbfbfda765800 0xfffffffffffe1c00

def z982 : W := mkw 0x10ec01f402ec0350 0xffffc1ffe3fe03f8

def z983 : W := mkw 0x0010c80001111000 0xfbf9fe0003f9fc00

def z984 : W := mkw 0x06016160b581a386 0x9c41f1e1fc41e387

def z985 : W := mkw 0x1118cadd61991675 0xffb9cfdfe3b91e7f

def z986 : W := mkw 0x04d1ab29d0000000 0xccc1ffe1fc000000

def z987 : W := mkw 0x102c00d402ec0350 0xf7be01de03fe03f8

def z988 : W := mkw 0x6cffbfbfda648000 0xecfffffffc000000

def z989 : W := mkw 0x030802d9648827e7 0x040001d9e00003e7

def z990 : W := mkw 0x683e9e9f48365c29 0x213e0e1e003e1c78

def z991 : W := mkw 0x5cffbfbfda6c0050 0xfffffffffffe0078

def z992 : W := mkw 0x0300404027c9a7e7 0x1200000003c1e3e7

def z993 : W := mkw 0x4cfda9b4d0000000 0x40f9f1e0fc000000

def z994 : W := mkw 0x450803fffc8826ef 0x040001fffc0003ff

def z995 : W := mkw 0x28f7fc020b77d800 0xfbfffe261ffffc00

def z996 : W := mkw 0x0110ca4961911625 0xffb9cfc1e3b91e07

def z997 : W := mkw 0x28f7fc000377d800 0xfbfffe2603fffd98

def z998 : W := mkw 0x160803ffbc8827ff 0x040001fffc0003ff

def z999 : W := mkw 0x0118c8d061991665 0xfbb9cfc0e3b91e67

def z1000 : W := mkw 0x1300404027fdb7f7 0x1300000003ffffff

def z1001 : W := mkw 0x6cf7fd269b77d800 0xffffffe7fffffc00

def z1002 : W := mkw 0x12e4416427e5a396 0x1246002603c7e39f

def z1003 : W := mkw 0x06c16160b581a286 0xdec1f1e1ff81e207

def z1004 : W := mkw 0x4cffbfbfd8024c29 0xfdfffffffc461ff8

def z1005 : W := mkw 0x4cffbfbfda400100 0xecfffffffc400180

def z1006 : W := mkw 0x4c1bbfbfd8000000 0xecb9fffffc000000

def z1007 : W := mkw 0x4cffbfbfd8000421 0xedfffffffc001c60

def z1008 : W := mkw 0x0002140000024800 0xfbfe3e0003fffc00

def z1009 : W := mkw 0x38f7fd240377d910 0xfbfffe0003fffc00

def z1010 : W := mkw 0x6cffbfbfd8341000 0xecfffffffc380000

def z1011 : W := mkw 0x04c16160b3c18204 0xdec1f1e1ffc1e207

def z1012 : W := mkw 0x2836dc000377d800 0xbb7e3e0003fffc00

def z1013 : W := mkw 0x4cffbfbfd8000421 0xecfffffffc011c07

def z1014 : W := mkw 0x10e4012402640110 0xf7fe003e03fe03f8

def z1015 : W := mkw 0x16e735269e66e99a 0x004630261c46e198

def z1016 : W := mkw 0x00e774000367c800 0xfbfffe0003fffc00

def z1017 : W := mkw 0x0200404027c3eb86 0x1300000003c7ff87

def z1018 : W := mkw 0x0000000000000000 0xf7fe003e03fe03f8

def z1019 : W := mkw 0x06c16120b741a086 0xdec1f1e1ffc1e007

def z1020 : W := mkw 0x5ced21f492ec0350 0xf7fe01fe03fe03f8

def z1021 : W := mkw 0x06c16160b7c1a386 0xcec1f1e1ff81e007

def z1022 : W := mkw 0x4cfdabbfd8000000 0xe4ffc1fffc000000

def z1023 : W := mkw 0x0118cad961991665 0x5bb9cfc1e3b91e67

def z1024 : W := mkw 0x54ec01f4d2ec0350 0xf7fe01fee3fe03f8

def z1025 : W := mkw 0x06016040b581a286 0xdec1f1e1ffc1e387

def z1026 : W := mkw 0x4cffbfbfda400000 0xfeffffffffc00000

def z1027 : W := mkw 0x0400012090000000 0xcc81c1e1fc000000

def z1028 : W := mkw 0x04d9a9b0d0000000 0xccf9f1e1fc000000

def z1029 : W := mkw 0x170803fdf48827f7 0x040001fffc0003ff

def z1030 : W := mkw 0x06c16160b7c1a386 0xdac1f1c1ffc1e007

def z1031 : W := mkw 0x0018c8d021991244 0xffb9cfd9e3b91e67

def z1032 : W := mkw 0x011adedb6d9b7eef 0x333e0e1e03ffffff

def z1033 : W := mkw 0x4cffbfbfd8024800 0xedfffffffc061c00

def z1034 : W := mkw 0x2837fc000137d800 0xfbbffe0003bffc00

def z1035 : W := mkw 0x6cffbfbfd802c800 0xecfffffffc00e000

def z1036 : W := mkw 0x10ec00d402ec0350 0xf3fe001e03fe03f8

def z1037 : W := mkw 0x10ec01f402ec0350 0xfffe31fe03ffe3f8

def z1038 : W := mkw 0x06c16160b7d1b386 0xdfc1f1e1fff9ff87

def z1039 : W := mkw 0x44ed23bfd8000000 0xecfff1fffc000000

def z1040 : W := mkw 0x441a9fbfd8000000 0xecfffffffc000000

def z1041 : W := mkw 0x440803bfd8000000 0xcc81c1fffc000000

def z1042 : W := mkw 0x08f7fc0001135800 0xfbfffe0003fffc00

def z1043 : W := mkw 0x102c00d402ec0350 0xb77e003e03fe03f8

def z1044 : W := mkw 0x0118ca9961111425 0xffb9cfd9e3b91c07

def z1045 : W := mkw 0x4cffbfbfd8000000 0xecb9ffd9fc000000

def z1046 : W := mkw 0x04ed21b490000000 0xccf9f1e1fc000000

def z1047 : W := mkw 0x20f4c8000377d800 0xfbffce0003fffc00

def z1048 : W := mkw 0x04dbbfbbd8000000 0xecfffffffc000000

def z1049 : W := mkw 0x2ee735229e66e98a 0x004630261c46e198

def z1050 : W := mkw 0x1200404027e5a396 0x1200000003c7e39f

def z1051 : W := mkw 0x3200404027fffbd6 0x1300000003ffffff

def z1052 : W := mkw 0x7cffbfbfd83e5850 0xedfffffffc3e1c78

def z1053 : W := mkw 0x04c921b490000000 0xccc1f1fffc000000

def z1054 : W := mkw 0x4cffbfbfd8000000 0x64bfcffffc000000

def z1055 : W := mkw 0x0200404027c3eb8e 0x1200000003c7e39f

def z1056 : W := mkw 0x06c16160b7c1a386 0x5a81f1c1ffc1e387

def z1057 : W := mkw 0x04d1a92090000000 0xecf9ffe1fc000000

def z1058 : W := mkw 0x0118cad961991665 0xfff9cff9e3f91fe7

def z1059 : W := mkw 0x20d1e8000377d800 0xfbf9fe0003fffc00

def z1060 : W := mkw 0x11ec01f462ec0354 0xf7fe01fee3fe03f8

def z1061 : W := mkw 0x28f7fc000377d800 0xdaf9fe0003f9fc00

def z1062 : W := mkw 0x28f7fc002377d804 0xfbfffe01e3fffc07

def z1063 : W := mkw 0x4cffbdb6d8000000 0x40b9f1c0fc000000

def z1064 : W := mkw 0x6ce735269e66e88a 0x004630261c46e198

def z1065 : W := mkw 0x00000209040024a3 0xbd463e3f1c47ffff

def z1066 : W := mkw 0x04c1212092408000 0xccc1f1e1fc40e000

def z1067 : W := mkw 0x10ec01f402ec0350 0x46fe01fe03fe03f8

def z1068 : W := mkw 0x2200404027f5b386 0x1200000003f9e387

def z1069 : W := mkw 0x00ec01b402640000 0xf7fe01fe03fe03f8

def z1070 : W := mkw 0x4cf7bf2fd8000000 0xccc7ffe7fc000000

def z1071 : W := mkw 0x16c16160b7e5a396 0xdec1f1e1ffc7e39f

def z1072 : W := mkw 0x2010c8000113d800 0xfbb9ce0003b9fc00

def z1073 : W := mkw 0x10ec01f402ec0350 0x63fe01fe03fe01f8

def z1074 : W := mkw 0x0713fe0bfd13fcaf 0x0801fe01fc01fc07

def z1075 : W := mkw 0x011a9e9b481a5c69 0xedfffffffc3e1c78

def z1076 : W := mkw 0x0010c80001135800 0xfbb9ce0003fffc00

def z1077 : W := mkw 0x28f7fc020b77d808 0xfbfffe0603fffc18

def z1078 : W := mkw 0x00188a9940000000 0xecf9fff9fc000000

def z1079 : W := mkw 0x470803fffc8827e7 0x040001fffc0003e7

def z1080 : W := mkw 0x001a9e9b48024c29 0x213e0e1e00061c78

def z1081 : W := mkw 0x6cffbfbfd8125800 0xecfffffffc001c00

def z1082 : W := mkw 0x4cffbfbfd8240000 0xedfffffffc3e0000

def z1083 : W := mkw 0x4dffbfbfd8181040 0xecfffffffc380000

def z1084 : W := mkw 0x10ec01b4026c0150 0xf3fe003e03fe01f8

def z1085 : W := mkw 0x44c1232bd8000000 0xccc1f1e1fc000000

def z1086 : W := mkw 0x5cffbfbfd82c0050 0xecfffffffc380000

def z1087 : W := mkw 0x0118cad961991665 0xffb9cfd9e3ff1fff

def z1088 : W := mkw 0x0002160b08000000 0xecc7fffffc000000

def z1089 : W := mkw 0x0010c80003519000 0xfbb9ce0003f9fc00

def z1090 : W := mkw 0x28f7fc000377d800 0xfbb9fe0003b9fc00

def z1091 : W := mkw 0x06c16160b7c1a386 0x46c1f1e1ffc0e387

def z1092 : W := mkw 0x4cffbfbfd8000000 0xedfffffffc060078

def z1093 : W := mkw 0x6cf7fc00d377d800 0xfbfffe00e3fffc00

def z1094 : W := mkw 0x2ce735209266c800 0xccc7f1e1fc46e000

def z1095 : W := mkw 0x440923bfd8000000 0x0c01f1fffc000000

def z1096 : W := mkw 0x44d9abbfd8000000 0xecf9fffffc000000

def z1097 : W := mkw 0x68f7fc060b77d800 0xfbfffe0603fffc00

def z1098 : W := mkw 0x6dffbfbfd83e5c61 0xedfffffffc3e1c60

def z1099 : W := mkw 0x04c923b9d0000000 0xccc1f1f9fc000000

def z1100 : W := mkw 0x4dffbfbfd81a5c69 0xedfffffffc3e1c78

def z1101 : W := mkw 0x0002160b0c026cab 0xfffe3e3f1fffffff

def z1102 : W := mkw 0x5cffbfbfd8080050 0xecfffffffc000078

def z1103 : W := mkw 0x14ed21f492ec0350 0xf7ffc1fee3fe03f8

def z1104 : W := mkw 0x0ce7352090000000 0xccc7f1e1fc000000

def z1105 : W := mkw 0x00d3fc000353d800 0xfbfffe0003fffc00

def z1106 : W := mkw 0x04c3372b98000000 0xccc1ffe1fc000000

def z1107 : W := mkw 0x00f5e80003759000 0xfbfffe0003fffc00

def z1108 : W := mkw 0x6cf7fc029b77d800 0xfbfffe001ffffc00

def z1109 : W := mkw 0x070803fbfc8827ef 0x040001fffc0003ff

def z1110 : W := mkw 0x4cffbfbfd8000000 0xfcfffffffc41e000

def z1111 : W := mkw 0x0cffbfb9d0000000 0xecfffff9fc000000

def z1112 : W := mkw 0x1200404027c9a3d6 0x1200000003c1e3ff

def z1113 : W := mkw 0x4cffbfbfd8000000 0x44fff1fffc000000

def z1114 : W := mkw 0x0300404027dbffef 0x1300000003ffffff

def z1115 : W := mkw 0x2200404027d3fb86 0x1200000003c1ff87

def z1116 : W := mkw 0x293e9e9b483e5c69 0x213e0e1e003e1c78

def z1117 : W := mkw 0x1200404027efefff 0x1300000003ffffff

def z1118 : W := mkw 0x06c16160b7c1a386 0xde81f1c1ff81e207

def z1119 : W := mkw 0x4cffbfbfd8024c21 0xfdfffffffc47fe67

def z1120 : W := mkw 0x4cffbfbfd8000000 0x60fffffefc000000

def z1121 : W := mkw 0x4effbfbfda408100 0xecfffffffc000000

def z1122 : W := mkw 0x06c1212092408100 0xccc1f1e1fc000000

def z1123 : W := mkw 0x04c1232990000000 0xecc1fff9fc000000

def z1124 : W := mkw 0x28f7bc000276d800 0xf3fe3e0003fefc00

def z1125 : W := mkw 0x28f7fc000377d800 0xfffffe2003ffff80

def z1126 : W := mkw 0x4cffbfbfd8000000 0xfdfffffffc000260

def z1127 : W := mkw 0x16ec01f4b2ec0354 0xf7fe01fee3fe03f8

def z1128 : W := mkw 0x04c1232b98000000 0xccc1f1fffc000000

def z1129 : W := mkw 0x44c1212698000000 0xccc1f1e7fc000000

def z1130 : W := mkw 0x06016040b581a286 0x0c01f1c1fc01e207

def z1131 : W := mkw 0x44188bbfd8000000 0x44b9c1fffc000000

def z1132 : W := mkw 0x16e56164b7e5a396 0xffc7f1ffffc7e3ff

def z1133 : W := mkw 0x0018ca9941111421 0xffb9cfd9e3b91e67

def z1134 : W := mkw 0x4ce7372f98000000 0xecc7fffffc000000

def z1135 : W := mkw 0x6cffbfbfda76d800 0xedfffffffc7efc00

def z1136 : W := mkw 0x4cffbfbfd8000000 0xfcfffffffc010207

def z1137 : W := mkw 0x4cffbfbfda640000 0xecfffffffc460000

def z1138 : W := mkw 0x0118cadb6999166d 0xffb9cfdfe3b91e7f

def z1139 : W := mkw 0x06016040b7c1a386 0xde81f1c1ffc1e387

def z1140 : W := mkw 0x4118cadf69991665 0xffb9cfdfe3b91e67

def z1141 : W := mkw 0x5cffbfbfda640110 0xecfffffffc000000

def z1142 : W := mkw 0x0002140004026882 0xbd463e3f1c47ffff

def z1143 : W := mkw 0x14e5212492640110 0xccc7f1e7fc460198

def z1144 : W := mkw 0x04c1212090000000 0xfdc7f1fffc4603f8

def z1145 : W := mkw 0x06016160b7c1a386 0x1e01f1e1ffc1e387

def z1146 : W := mkw 0x2813fc000113d800 0xfbfffe0003fffc00

def z1147 : W := mkw 0x28f7fc000377d800 0x5bb9fe0003fffc00

def z1148 : W := mkw 0x00188a9944026cab 0xfdb9cfd9e047ffff

def z1149 : W := mkw 0x4cffbfbfd8000000 0xecfffffffc0003f8

def z1150 : W := mkw 0x0102564b29991665 0xbf463e3f1fb91e67

def z1151 : W := mkw 0x0200404027d1b386 0x1300000003f9ff87

def z1152 : W := mkw 0x0118cad961991665 0xffb9cfffe3b91fff

def z1153 : W := mkw 0x4ce7352698000000 0x40c7f1e6fc000000

def z1154 : W := mkw 0x493e9e9f481a5c69 0x213e0e1e003e1c78

def z1155 : W := mkw 0x0011e80001119000 0xfbb9fe0003b9fc00

def z1156 : W := mkw 0x28f7fc000377d800 0xfffffe211ffffc00

def z1157 : W := mkw 0x0118cad961991665 0xffffcfffe3b91e67

def z1158 : W := mkw 0x02e4404027e5a386 0xf3fe000003ffe387

def z1159 : W := mkw 0x7cf7fd269b77d910 0xfbfffe261ffffd98

def z1160 : W := mkw 0x28f5e80003759000 0xfbf9fe0003f9fc00

def z1161 : W := mkw 0x06c121209640a182 0xdcc1f1e1fc41e387

def z1162 : W := mkw 0x000842d921890665 0xffb9cfd9e3b91e67

def z1163 : W := mkw 0x04c1212090000000 0xdcc1f1e1fc400380

def z1164 : W := mkw 0x00188ad940880661 0xffb9cfd9e3b91e67

def z1165 : W := mkw 0x2300404027ffffe7 0x1300000003ffffe7

def z1166 : W := mkw 0x06016000b501a086 0xcc81f1c1fc01e007

def z1167 : W := mkw 0x06016160b581a386 0xde81f1e1ff81e387

def z1168 : W := mkw 0x4cffbdb6d8000000 0xe4fff1fefc000000

def z1169 : W := mkw 0x06c16160b7c1a386 0xffc1ffe1ffc1ff87

def z1170 : W := mkw 0x16c16164b7c1a396 0xdec1f1e7ffc1e39f

def z1171 : W := mkw 0x070802d9f48826e7 0x040001d9fc000267

def z1172 : W := mkw 0x16e56164b7e5a396 0xdec1f1e1ffc1e387

def z1173 : W := mkw 0x4cffbfbfda640000 0xeeffffffffb80000

def z1174 : W := mkw 0x0118cadb69991665 0xffb9cfffffb91e67

def z1175 : W := mkw 0x4cef35b698000000 0xecfff1fffc000000

def z1176 : W := mkw 0x02c0404027c1a386 0xd2c0000003c1e387

def z1177 : W := mkw 0x06016120b501a086 0x0c01f1e1fc01e007

def z1178 : W := mkw 0x4cffbfbfd8000000 0x48ffffe7fc000000

def z1179 : W := mkw 0x6c13fe0bdd13fcab 0x0801fe01fc01fc07

def z1180 : W := mkw 0x04c1212092400100 0xccc1f1e1fc400180

def z1181 : W := mkw 0x00c0416027c12386 0xdec1f1e1ffc1e387

def z1182 : W := mkw 0x28f7fc000377d800 0xfbfffe0003fffff8

def z1183 : W := mkw 0x000802db0c8826eb 0x040001ff1c0003ff

def z1184 : W := mkw 0x011a9e9b481a5c69 0x21380e1800381c60

def z1185 : W := mkw 0x0cd3bd2090000000 0xccc1ffe1fc000000

def z1186 : W := mkw 0x4cffbfbfd8024800 0xecfffffffc46e000

def z1187 : W := mkw 0x540803ffdc8827fb 0x040001fffc0003ff

def z1188 : W := mkw 0x02c0416027c1a386 0x1240002003c1e387

def z1189 : W := mkw 0x0200404027c1a7a7 0x1300000003c1ffe7

def z1190 : W := mkw 0x1100404027ff7fff 0x1300000003ffffff

def z1191 : W := mkw 0x4cdbbfbbd8000000 0xecf9fff9fc000000

def z1192 : W := mkw 0x4cffbfbfd8000421 0xecfffffffc000267

def z1193 : W := mkw 0x38f7fc000377d910 0xfbfffe0003fffd98

def z1194 : W := mkw 0x0118cad961991665 0xeeb9cfd9e3b91c07

def z1195 : W := mkw 0x0200404027c1a386 0x9a40300003c1e387

def z1196 : W := mkw 0x14ed21b4902c0050 0xedfff1fffc3e0078

def z1197 : W := mkw 0x0300404027d1b7a7 0x1200000003c1ff87

def z1198 : W := mkw 0x5dffbfbfd83c1471 0xedfffffffc3e1c78

def z1199 : W := mkw 0x06e56164b7c1a386 0xdec7f1e7ffc1e387

def z1200 : W := mkw 0x6ee735269e66e982 0x004630261c46e180

def z1201 : W := mkw 0x4cfdabbfd8000000 0xecb9cffffc000000

def z1202 : W := mkw 0x38f7fd240377d910 0xfffffe3e03fffff8

def z1203 : W := mkw 0x44cb37bfd8000000 0xecc7fffffc000000

def z1204 : W := mkw 0x44c921b4d0000000 0xccc1f1e1fc000000

def z1205 : W := mkw 0x10ec01f402ec0350 0xfffe0ffe03ff1ff8

def z1206 : W := mkw 0x06c16160b7c1a386 0x1200000003c1e387

def z1207 : W := mkw 0x06c16160b7c1a386 0x0c41f1e1fc41e387

def z1208 : W := mkw 0x06e56160b7e5a386 0xfffff1ffffffe3ff

def z1209 : W := mkw 0x28d3fc000353d800 0xfbf9fe0003f9fc00

def z1210 : W := mkw 0x5cffbfbfda640110 0xfffffffffffe0198

def z1211 : W := mkw 0x0010ca4921911625 0xffb9cfd9e3b91e67

def z1212 : W := mkw 0x4cffbfbfd8080040 0xedfffffffc380060

def z1213 : W := mkw 0x08f7bc0002664800 0xfbfffe0003fffc00

def z1214 : W := mkw 0x4cffbfbfd8024800 0xecfffffffc01fc00

def z1215 : W := mkw 0x10ec01f402ec0350 0x67be01fe03be03f8

def z1216 : W := mkw 0x0118cad961991665 0xffffcfd9e3ff1e67

def z1217 : W := mkw 0x28f7fc000377d800 0x63fffe0003fefc00

def z1218 : W := mkw 0x5cffbfbfd82e4c79 0xedfffffffc3e1c78

def z1219 : W := mkw 0x483e9e9f48000000 0xecfffffffc000000

def z1220 : W := mkw 0x04c161209741a082 0xdec1f1e1ffc1e387

def z1221 : W := mkw 0x102c01f400ac0350 0xf7be01fe03be03f8

def z1222 : W := mkw 0x4cfda9b6d8000000 0x40b9c1e6fc000000

def z1223 : W := mkw 0x06c16120b501a086 0xdcc1f1e1fc41e387

def z1224 : W := mkw 0x06c12160b4802386 0xdcc1f1e1fc41e387

def z1225 : W := mkw 0x16e56164b7eda3d6 0xdfc7f1e7ffffe3ff

def z1226 : W := mkw 0x06c16160b581a386 0xccc1f1e1fc01e387

def z1227 : W := mkw 0x4cc3352298000000 0xccc1f1e1fc000000

def z1228 : W := mkw 0x06c16160b7e5a386 0xdfc1f1e1ffffe387

def z1229 : W := mkw 0x2a36dc4027f7fb86 0x333e0e0003ffff87

def z1230 : W := mkw 0x2ef7fc00b377d804 0xfbfffe00e3fffc00

def z1231 : W := mkw 0x0200404027c1a7af 0x1200000003c1e3ff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z8,z1,z3,z4,z5,z6]),(0,[z7,z9,z1,z3,z4,z5,z6])],[(0,[z10,z7,z1,z11,z3,z4,z5]),(0,[z7,z1,z11,z3,z4,z5,z12]),(0,[z7,z1,z3,z13,z4,z5,z6]),(0,[z7,z1,z14,z3,z4,z5,z6]),(0,[z7,z1,z3,z15,z5,z16,z6])],[(0,[z17,z7,z1,z3,z4,z5,z6])],[(0,[z1,z3,z4,z18,z5,z19,z6]),(0,[z7,z20,z1,z3,z21,z5,z6]),(0,[z7,z3,z13,z4,z21,z5,z6]),(0,[z7,z1,z3,z4,z22,z5,z6]),(0,[z7,z1,z23,z23,z3,z4,z5])],[(0,[z0,z24,z1,z3,z4,z5,z6]),(1,[z7,z1,z3,z25,z5,z6]),(0,[z7,z1,z11,z3,z4,z5,z26]),(0,[z7,z1,z3,z27,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z28])],[(0,[z7,z1,z3,z29,z4,z5,z6]),(0,[z7,z30,z1,z3,z13,z5,z6]),(0,[z7,z31,z1,z3,z4,z15,z6]),(0,[z7,z32,z1,z3,z4,z33,z6]),(0,[z34,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z11,z3,z4,z5,z35]),(0,[z7,z1,z3,z4,z36,z5,z6])],[(0,[z0,z7,z1,z11,z3,z4,z5]),(0,[z7,z1,z3,z37,z4,z5,z6]),(0,[z7,z38,z1,z3,z4,z5,z6]),(0,[z7,z31,z1,z3,z4,z39,z6]),(0,[z7,z1,z3,z4,z5,z40,z6]),(0,[z7,z1,z23,z3,z4,z41,z5]),(0,[z7,z1,z42,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z43,z5,z6])],[(0,[z7,z44,z1,z3,z4,z5,z6]),(0,[z7,z45,z1,z3,z4,z5,z46]),(0,[z7,z1,z3,z4,z5,z47,z6])]],
   [[(0,[z7,z1,z48,z3,z4,z5,z6]),(0,[z7,z1,z49,z3,z4,z5,z6])],[(0,[z50,z7,z1,z3,z4,z5,z6]),(0,[z51,z7,z1,z11,z3,z4,z5]),(0,[z7,z31,z1,z3,z4,z5,z6]),(1,[z7,z1,z49,z4,z52,z6])],[(0,[z7,z1,z3,z4,z5,z53,z6]),(1,[z54,z1,z55,z4,z5,z6]),(0,[z7,z1,z56,z3,z4,z5,z6]),(0,[z7,z57,z1,z3,z4,z58,z6]),(0,[z7,z1,z3,z4,z5,z6,z59])],[(0,[z7,z1,z3,z60,z4,z5,z6]),(0,[z7,z1,z11,z3,z61,z4,z5]),(0,[z62,z7,z1,z3,z4,z5,z6])],[(1,[z7,z63,z3,z4,z5,z6]),(0,[z51,z7,z45,z1,z3,z4,z6]),(1,[z7,z64,z1,z3,z4,z6]),(0,[z7,z1,z65,z3,z66,z4,z5]),(0,[z7,z1,z3,z4,z5,z6,z67]),(0,[z7,z1,z3,z4,z5,z68,z6]),(0,[z7,z69,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z70])],[(0,[z7,z1,z71,z4,z72,z5,z6]),(0,[z7,z1,z3,z73,z4,z5,z6]),(0,[z74,z1,z3,z4,z5,z6,z12]),(0,[z7,z1,z3,z4,z75,z5,z6]),(0,[z7,z76,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z77,z5,z6]),(0,[z7,z1,z23,z3,z4,z5,z78]),(0,[z7,z1,z79,z3,z4,z5,z6])],[(0,[z7,z80,z1,z2,z3,z4,z6]),(0,[z7,z1,z3,z4,z81,z5,z6]),(1,[z7,z1,z3,z4,z5,z82]),(0,[z7,z1,z83,z3,z4,z5,z6]),(0,[z84,z7,z1,z11,z3,z4,z5]),(1,[z7,z1,z42,z4,z5,z6]),(0,[z7,z1,z3,z4,z85,z5,z6])],[(0,[z7,z86,z1,z3,z4,z5,z6]),(1,[z87,z7,z66,z4,z5,z6]),(0,[z7,z88,z1,z89,z4,z5,z6]),(0,[z7,z90,z1,z3,z4,z5,z6])]],
   [[(0,[z7,z91,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z92,z6]),(0,[z7,z1,z3,z13,z4,z93,z6]),(0,[z7,z1,z23,z49,z3,z4,z5]),(0,[z7,z1,z3,z4,z5,z94,z6]),(0,[z7,z1,z3,z4,z33,z5,z95])],[(0,[z96,z7,z1,z3,z4,z5,z6]),(0,[z7,z97,z1,z3,z4,z5,z6]),(0,[z7,z1,z98,z3,z4,z5,z6]),(0,[z99,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z26,z100]),(0,[z7,z101,z1,z3,z4,z5,z6])],[(0,[z10,z7,z1,z3,z4,z5,z6]),(0,[z7,z31,z1,z3,z4,z16,z6]),(0,[z7,z1,z3,z4,z5,z6,z102]),(0,[z103,z7,z1,z3,z4,z5,z6]),(0,[z7,z104,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z26,z105]),(0,[z7,z106,z1,z3,z4,z5,z6])],[(0,[z7,z1,z3,z4,z5,z107,z6]),(0,[z7,z1,z3,z4,z108,z5,z6]),(0,[z7,z88,z1,z23,z3,z4,z5]),(1,[z7,z109,z1,z3,z5,z110]),(0,[z7,z1,z3,z4,z5,z6,z111])],[(0,[z7,z1,z3,z4,z5,z6,z112]),(0,[z7,z1,z23,z55,z3,z4,z5]),(0,[z7,z1,z3,z113,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z35,z6])],[(0,[z7,z114,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z71,z4,z5,z6]),(1,[z7,z1,z3,z4,z115,z6]),(0,[z7,z1,z116,z3,z4,z5,z6])],[(0,[z7,z1,z117,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z19,z16,z6]),(0,[z7,z1,z3,z4,z39,z5,z118]),(0,[z119,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z120]),(0,[z7,z1,z3,z4,z5,z6,z121]),(0,[z7,z1,z3,z4,z5,z6,z122])],[(0,[z7,z123,z1,z3,z4,z5,z6]),(0,[z7,z1,z11,z3,z4,z5,z16])]],
   [[(0,[z7,z1,z3,z4,z124,z5,z6]),(0,[z7,z1,z3,z125,z4,z5,z6])],[(0,[z7,z1,z3,z4,z126,z5,z6]),(0,[z7,z1,z3,z4,z5,z19,z6]),(0,[z127,z7,z1,z3,z4,z5,z100]),(0,[z7,z1,z3,z4,z72,z5,z6]),(0,[z7,z1,z3,z4,z5,z128,z6]),(0,[z7,z1,z3,z4,z5,z6,z129]),(0,[z7,z1,z3,z4,z5,z130,z6])],[(0,[z131,z7,z1,z3,z4,z5,z6]),(0,[z7,z132,z1,z3,z4,z5,z6]),(0,[z7,z38,z1,z3,z4,z5,z133])],[(0,[z54,z7,z1,z11,z3,z4,z5]),(0,[z7,z1,z134,z3,z4,z5,z6]),(0,[z7,z1,z3,z135,z4,z5,z6])],[(0,[z24,z7,z2,z3,z4,z5,z6]),(0,[z136,z7,z1,z3,z4,z5,z6]),(0,[z137,z7,z32,z1,z3,z4,z6]),(0,[z7,z57,z1,z4,z5,z58,z6]),(0,[z138,z7,z1,z23,z3,z4,z5])],[(0,[z7,z1,z23,z3,z66,z4,z5]),(0,[z7,z1,z139,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z140,z6])],[(0,[z7,z1,z141,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z142,z6]),(0,[z7,z1,z3,z4,z5,z143,z6]),(0,[z7,z1,z3,z144,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z58,z6]),(0,[z7,z1,z11,z3,z4,z5,z145])],[(1,[z7,z1,z3,z4,z146,z6]),(0,[z7,z1,z3,z4,z5,z6,z147]),(0,[z7,z1,z3,z4,z5,z110,z105])]],
   [[(0,[z7,z1,z3,z4,z5,z148,z6])],[(0,[z149,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z12]),(0,[z7,z150,z1,z3,z4,z5,z6]),(0,[z7,z151,z1,z3,z4,z5,z6]),(0,[z7,z1,z89,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z152,z5,z6]),(0,[z7,z1,z153,z3,z4,z5,z6])],[(0,[z7,z20,z86,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z154,z6]),(0,[z7,z1,z23,z3,z4,z5,z155]),(0,[z7,z88,z1,z3,z156,z5,z6]),(0,[z157,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z61,z4,z5,z95])],[(0,[z7,z158,z3,z66,z4,z5,z6]),(0,[z7,z38,z1,z4,z72,z5,z6]),(0,[z7,z1,z3,z4,z5,z159,z6]),(0,[z7,z160,z1,z3,z4,z5,z6])],[(0,[z161,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z162,z5,z6]),(0,[z7,z1,z3,z4,z5,z100,z105]),(0,[z7,z1,z3,z163,z4,z5,z6]),(0,[z7,z1,z3,z164,z4,z5,z6]),(0,[z7,z1,z89,z156,z4,z5,z6]),(0,[z7,z1,z3,z4,z52,z5,z165]),(0,[z7,z166,z1,z3,z4,z5,z6])],[(1,[z7,z1,z3,z4,z167,z6]),(0,[z168,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z169,z6])],[(0,[z7,z1,z3,z4,z5,z170,z6]),(0,[z7,z1,z3,z4,z5,z6,z171]),(0,[z7,z32,z1,z23,z3,z4,z5])],[(0,[z7,z1,z3,z4,z5,z172,z6]),(0,[z7,z1,z3,z4,z5,z173,z6]),(0,[z7,z1,z3,z4,z174,z5,z6]),(0,[z7,z1,z11,z3,z4,z5,z110]),(0,[z7,z1,z3,z4,z5,z46,z6])]],
   [[(0,[z7,z1,z3,z4,z175,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z176]),(0,[z127,z74,z1,z3,z4,z5,z6]),(0,[z74,z7,z1,z3,z4,z5,z12]),(0,[z7,z1,z3,z4,z5,z177,z6]),(0,[z7,z178,z1,z3,z4,z5,z26]),(0,[z7,z45,z1,z23,z3,z4,z5]),(0,[z7,z179,z1,z3,z4,z5,z6]),(0,[z7,z1,z180,z3,z4,z5,z6])],[(0,[z7,z1,z3,z4,z5,z6,z181]),(0,[z7,z182,z1,z3,z4,z5,z6]),(1,[z7,z1,z183,z4,z5,z6])],[(0,[z0,z7,z86,z3,z4,z5,z6])],[(0,[z7,z1,z3,z4,z184,z5,z6]),(0,[z1,z55,z3,z71,z4,z5,z6]),(0,[z87,z7,z3,z66,z4,z5,z6]),(0,[z87,z7,z1,z89,z4,z5,z6]),(0,[z7,z1,z3,z4,z185,z5,z6]),(0,[z7,z1,z3,z4,z186,z5,z6])],[(0,[z54,z7,z1,z3,z4,z5,z142]),(0,[z7,z1,z3,z187,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z188,z6]),(0,[z7,z1,z3,z4,z189,z5,z6]),(1,[z7,z38,z158,z4,z5,z6]),(0,[z7,z178,z1,z3,z4,z5,z95])],[(0,[z54,z7,z1,z55,z4,z5,z6]),(0,[z190,z7,z1,z191,z4,z5,z6]),(1,[z7,z1,z3,z4,z5,z192]),(0,[z190,z7,z20,z1,z3,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z193]),(0,[z7,z31,z32,z3,z4,z5,z6])],[(0,[z7,z1,z11,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z194,z6])],[(0,[z7,z1,z3,z195,z4,z5,z6]),(0,[z7,z196,z1,z3,z4,z197,z6]),(0,[z87,z7,z1,z23,z3,z4,z5]),(0,[z198,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z11,z3,z4,z145,z6]),(0,[z7,z199,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z200])]],
   [[(0,[z201,z7,z1,z3,z4,z5,z6]),(1,[z24,z86,z3,z4,z5,z6]),(0,[z202,z7,z1,z3,z4,z5,z6]),(0,[z127,z7,z1,z23,z3,z4,z5]),(0,[z7,z1,z3,z4,z5,z203,z6]),(0,[z7,z1,z204,z13,z4,z5,z6]),(0,[z7,z1,z23,z3,z4,z15,z5])],[(0,[z7,z1,z3,z4,z205,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z206]),(0,[z7,z1,z23,z3,z4,z39,z5]),(0,[z7,z207,z1,z3,z4,z5,z26]),(0,[z7,z208,z1,z3,z4,z5,z6])],[(1,[z7,z209,z1,z3,z4,z6]),(0,[z131,z7,z1,z4,z5,z35,z6]),(0,[z7,z1,z23,z3,z210,z4,z5]),(0,[z137,z1,z3,z4,z18,z5,z6]),(0,[z7,z211,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z21,z5,z6]),(0,[z212,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z213,z72,z5]),(1,[z7,z1,z11,z3,z214,z5])],[(0,[z7,z215,z1,z2,z3,z5,z6]),(0,[z131,z7,z1,z71,z4,z5,z6]),(0,[z7,z1,z3,z4,z216,z5,z6]),(0,[z7,z217,z1,z3,z5,z19,z6]),(0,[z7,z1,z3,z4,z5,z218,z6]),(0,[z7,z1,z3,z4,z5,z219,z6])],[(0,[z131,z7,z1,z11,z4,z5,z6]),(0,[z7,z1,z220,z3,z4,z5,z6]),(0,[z190,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z146,z6]),(0,[z7,z88,z1,z4,z72,z5,z6]),(0,[z7,z1,z221,z3,z4,z5,z6])],[(0,[z0,z7,z1,z3,z4,z5,z181]),(0,[z51,z7,z1,z3,z4,z5,z171]),(0,[z7,z1,z3,z4,z222,z5,z6]),(0,[z223,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z224,z3,z4,z5,z6]),(1,[z7,z1,z3,z4,z5,z225]),(0,[z7,z207,z1,z3,z4,z5,z95]),(0,[z7,z1,z3,z4,z5,z6,z226]),(0,[z227,z7,z1,z3,z4,z5,z6])],[(0,[z7,z228,z1,z3,z4,z5,z6]),(0,[z7,z31,z1,z3,z4,z229,z6]),(0,[z7,z1,z230,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z33,z5,z6])],[(0,[z137,z7,z1,z3,z4,z19,z6]),(0,[z7,z1,z3,z4,z231,z5,z6]),(0,[z7,z1,z3,z4,z5,z232,z6]),(0,[z7,z1,z3,z4,z233,z5,z58]),(0,[z7,z1,z3,z61,z4,z6,z105])]],
   [[(0,[z7,z1,z3,z4,z234,z5,z6]),(0,[z7,z1,z3,z4,z5,z235,z6]),(0,[z7,z1,z183,z3,z4,z5,z6]),(0,[z7,z236,z1,z3,z4,z5,z6]),(0,[z7,z1,z237,z3,z4,z5,z6]),(0,[z7,z109,z1,z3,z5,z6,z110])],[(0,[z190,z7,z1,z3,z15,z5,z6]),(0,[z7,z238,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z239]),(0,[z7,z57,z1,z23,z3,z4,z5]),(1,[z7,z1,z3,z4,z5,z165]),(0,[z7,z1,z3,z4,z95,z6,z105])],[(0,[z7,z1,z89,z71,z4,z5,z6]),(0,[z190,z7,z1,z3,z4,z5,z172]),(0,[z7,z1,z3,z240,z4,z5,z6]),(1,[z7,z1,z3,z4,z241,z6]),(1,[z7,z1,z23,z4,z5,z35]),(0,[z7,z1,z3,z4,z5,z6,z242])],[(0,[z7,z209,z1,z2,z3,z4,z6]),(0,[z243,z7,z1,z3,z4,z5,z6]),(0,[z244,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z245,z4,z5,z58]),(0,[z7,z1,z3,z4,z246,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z247])],[(0,[z7,z248,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z249,z6]),(0,[z7,z1,z3,z4,z5,z6,z250]),(0,[z7,z1,z3,z4,z5,z6,z251]),(0,[z7,z45,z1,z3,z5,z16,z6])],[(0,[z7,z1,z23,z3,z13,z4,z5]),(0,[z252,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z253,z4,z5,z6])],[(0,[z7,z1,z3,z4,z254,z5,z6]),(0,[z7,z1,z3,z4,z255,z5,z6]),(0,[z7,z1,z3,z4,z5,z256,z6]),(0,[z7,z1,z11,z3,z257,z4,z5]),(0,[z258,z7,z1,z23,z3,z4,z5]),(0,[z7,z1,z3,z4,z259,z5,z6])],[(0,[z7,z20,z2,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z260,z6]),(0,[z7,z1,z4,z5,z261,z6,z12]),(0,[z7,z1,z3,z4,z5,z95,z12]),(0,[z7,z1,z3,z4,z5,z262,z6]),(0,[z7,z1,z263,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z264,z6]),(1,[z7,z1,z89,z156,z5,z6]),(1,[z7,z1,z3,z245,z4,z5])]],
   [[(0,[z7,z1,z3,z4,z5,z265,z6]),(0,[z7,z1,z3,z4,z266,z5,z6])],[(0,[z267,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z268,z5,z6]),(0,[z190,z7,z45,z1,z3,z5,z6]),(0,[z7,z38,z1,z89,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z269,z6]),(0,[z7,z1,z3,z270,z4,z5,z6]),(0,[z7,z178,z1,z11,z3,z4,z5]),(0,[z7,z1,z271,z3,z4,z5,z6]),(0,[z7,z45,z1,z42,z4,z5,z6]),(0,[z7,z1,z3,z5,z26,z6,z110])],[(0,[z7,z1,z3,z4,z5,z95,z26])],[(0,[z7,z1,z3,z4,z272,z5,z6]),(0,[z7,z1,z3,z4,z5,z273,z6]),(0,[z7,z1,z3,z4,z5,z274,z6]),(0,[z7,z1,z89,z4,z5,z58,z6]),(0,[z7,z1,z49,z89,z4,z5,z6])],[(0,[z7,z1,z275,z3,z4,z5,z6]),(0,[z7,z1,z276,z3,z4,z5,z6]),(0,[z74,z7,z1,z11,z3,z4,z5]),(0,[z277,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z278,z6])],[(0,[z7,z1,z3,z4,z279,z5,z6]),(0,[z7,z1,z3,z280,z4,z5,z6]),(0,[z7,z38,z1,z23,z3,z4,z5]),(0,[z7,z1,z3,z4,z52,z5,z226]),(0,[z7,z1,z281,z3,z4,z5,z6]),(0,[z7,z282,z1,z3,z4,z5,z6])],[(0,[z7,z1,z3,z4,z5,z6,z283]),(0,[z7,z284,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z285,z5,z6]),(0,[z7,z32,z3,z4,z39,z5,z6])],[(0,[z0,z7,z2,z3,z4,z5,z6]),(0,[z7,z80,z1,z3,z4,z5,z6]),(0,[z7,z91,z1,z2,z3,z4,z5]),(0,[z7,z286,z1,z3,z4,z5,z6]),(1,[z7,z1,z287,z3,z4,z5]),(0,[z7,z158,z3,z4,z39,z5,z6]),(0,[z7,z1,z3,z4,z288,z5,z6]),(1,[z7,z1,z3,z4,z289,z6]),(0,[z290,z7,z1,z11,z3,z4,z5]),(0,[z7,z1,z3,z4,z5,z6,z110])]],
   [[(0,[z7,z1,z3,z4,z291,z5,z6]),(0,[z7,z1,z11,z3,z4,z18,z5]),(0,[z292,z7,z1,z3,z4,z5,z6]),(0,[z50,z7,z1,z23,z3,z4,z5]),(0,[z7,z1,z3,z61,z4,z5,z6])],[(1,[z161,z7,z1,z4,z5,z6]),(0,[z7,z1,z3,z293,z4,z5,z6]),(1,[z7,z196,z1,z3,z4,z6]),(0,[z7,z1,z3,z4,z5,z6,z294]),(0,[z7,z1,z3,z295,z4,z5,z6]),(0,[z7,z1,z23,z3,z4,z296,z5])],[(0,[z7,z30,z1,z11,z3,z4,z5]),(0,[z7,z207,z1,z11,z3,z4,z5]),(0,[z7,z1,z297,z3,z4,z5,z6])],[(0,[z1,z3,z4,z5,z100,z6,z12]),(0,[z7,z1,z3,z4,z5,z6,z298]),(0,[z7,z178,z1,z3,z4,z5,z110])],[(0,[z7,z1,z3,z299,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z300,z6]),(0,[z7,z1,z3,z301,z4,z5,z6]),(1,[z7,z1,z3,z61,z4,z105])],[(0,[z190,z7,z1,z3,z210,z5,z6]),(0,[z51,z7,z1,z3,z4,z5,z302]),(0,[z51,z7,z32,z1,z3,z4,z6]),(0,[z7,z1,z3,z4,z93,z5,z6]),(1,[z7,z1,z303,z3,z4,z5]),(0,[z7,z1,z3,z4,z52,z6,z105])],[(0,[z304,z7,z1,z3,z4,z5,z6]),(0,[z7,z86,z1,z23,z3,z4,z5]),(0,[z10,z7,z20,z1,z3,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z6]),(0,[z305,z7,z1,z3,z4,z5,z6])],[(0,[z87,z7,z3,z4,z39,z5,z6]),(0,[z7,z30,z1,z3,z21,z5,z6]),(0,[z7,z1,z3,z4,z306,z5,z6]),(0,[z307,z7,z1,z3,z4,z5,z6])]],
   [[(0,[z137,z7,z1,z3,z4,z18,z6]),(0,[z87,z7,z1,z4,z72,z5,z6]),(0,[z7,z1,z3,z4,z308,z5,z6]),(0,[z7,z1,z23,z3,z4,z5,z229]),(0,[z7,z1,z3,z4,z309,z5,z6]),(0,[z7,z1,z11,z3,z4,z5,z310]),(0,[z7,z1,z3,z4,z5,z6,z311])],[(0,[z312,z7,z1,z3,z4,z5,z6]),(0,[z7,z215,z1,z3,z4,z5,z6]),(0,[z7,z1,z287,z3,z71,z4,z5]),(0,[z7,z313,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z314,z6]),(0,[z7,z1,z23,z3,z4,z5,z58]),(0,[z103,z7,z1,z23,z3,z4,z5])],[(0,[z7,z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z315,z5,z6]),(0,[z7,z1,z3,z316,z4,z5,z6]),(0,[z7,z1,z3,z317,z4,z5,z6]),(0,[z7,z38,z158,z3,z4,z5,z6]),(0,[z7,z20,z1,z3,z4,z5,z6]),(0,[z7,z178,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z27,z156,z5,z6]),(0,[z7,z1,z23,z3,z4,z33,z5])],[(0,[z7,z318,z1,z3,z4,z5,z6]),(0,[z54,z1,z55,z3,z4,z5,z6]),(0,[z7,z1,z23,z3,z4,z72,z5]),(0,[z7,z1,z3,z4,z5,z319,z6])],[(0,[z54,z7,z38,z1,z4,z5,z6]),(0,[z7,z1,z23,z3,z4,z5,z12]),(1,[z7,z1,z65,z3,z4,z5]),(0,[z7,z207,z1,z3,z4,z5,z110]),(1,[z7,z320,z3,z4,z5,z6]),(0,[z7,z1,z116,z23,z3,z4,z5])],[(0,[z7,z1,z3,z4,z5,z12,z110]),(0,[z321,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z322,z4,z5,z6]),(0,[z7,z1,z323,z3,z4,z5,z6])],[(0,[z7,z1,z324,z3,z4,z5,z6]),(0,[z7,z325,z1,z3,z4,z5,z6]),(0,[z7,z1,z326,z3,z4,z5,z6]),(0,[z7,z1,z11,z3,z4,z5,z100]),(0,[z7,z1,z3,z4,z5,z327,z6]),(0,[z7,z1,z23,z3,z3,z4,z5])],[(0,[z328,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z329,z6]),(0,[z7,z1,z3,z4,z5,z6,z330]),(0,[z331,z7,z1,z11,z3,z4,z5]),(0,[z7,z1,z11,z3,z4,z5,z105])]],
   [[(0,[z7,z1,z3,z4,z332,z5,z6]),(0,[z7,z333,z1,z3,z4,z5,z6])],[(0,[z131,z7,z1,z23,z3,z4,z5]),(0,[z7,z1,z3,z4,z5,z100,z155]),(0,[z7,z1,z3,z13,z4,z5,z82]),(0,[z334,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z335,z6]),(0,[z7,z1,z3,z4,z5,z6,z336])],[(0,[z0,z7,z1,z3,z4,z5,z6]),(0,[z337,z7,z1,z3,z4,z5,z6]),(0,[z10,z7,z1,z3,z15,z5,z6]),(0,[z7,z338,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z339,z4,z5,z6]),(0,[z340,z7,z1,z3,z4,z5,z6])],[(1,[z131,z1,z71,z4,z5,z6]),(0,[z7,z1,z3,z4,z341,z5,z6]),(0,[z7,z1,z49,z3,z4,z58,z6]),(0,[z7,z1,z11,z3,z27,z4,z5]),(0,[z7,z1,z23,z3,z4,z5,z95]),(0,[z7,z342,z1,z3,z4,z5,z6])],[(1,[z7,z80,z1,z3,z4,z6]),(0,[z7,z343,z1,z3,z4,z5,z6]),(0,[z7,z1,z344,z3,z4,z5,z6]),(0,[z7,z345,z1,z3,z4,z5,z6])],[(0,[z51,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z346,z3,z4,z5,z6]),(0,[z7,z347,z1,z3,z4,z5,z6])],[(0,[z7,z1,z3,z4,z5,z6,z348])],[(0,[z349,z7,z1,z3,z4,z5,z6]),(0,[z51,z7,z31,z1,z3,z4,z6]),(0,[z7,z1,z3,z4,z5,z78,z12]),(0,[z7,z350,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z351,z5,z6]),(1,[z7,z1,z11,z4,z72,z5])]],
   [[(0,[z7,z1,z11,z3,z4,z197,z5]),(0,[z7,z1,z3,z4,z5,z6,z352]),(0,[z7,z1,z353,z3,z4,z5,z6]),(0,[z7,z1,z3,z354,z4,z5,z6]),(0,[z355,z7,z1,z3,z4,z5,z6])],[(0,[z10,z1,z3,z210,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z356,z6]),(0,[z7,z357,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z358,z4,z5,z6]),(0,[z7,z109,z1,z11,z3,z4,z5]),(0,[z7,z1,z3,z4,z5,z359,z6])],[(0,[z10,z7,z45,z1,z3,z5,z6]),(0,[z84,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z360,z6]),(1,[z7,z1,z11,z3,z4,z5]),(0,[z7,z1,z361,z3,z4,z5,z6])],[(0,[z7,z1,z23,z3,z71,z4,z5]),(0,[z7,z1,z3,z4,z362,z5,z6]),(0,[z7,z1,z363,z3,z4,z5,z6])],[(0,[z364,z7,z1,z3,z4,z5,z6]),(0,[z87,z54,z7,z1,z4,z5,z6]),(0,[z7,z1,z3,z4,z365,z5,z6]),(0,[z7,z1,z3,z4,z5,z366,z6]),(0,[z7,z1,z3,z367,z4,z5,z6]),(1,[z7,z1,z3,z27,z5,z26])],[(0,[z7,z1,z1,z3,z4,z5,z6]),(0,[z0,z7,z1,z3,z4,z5,z53]),(0,[z7,z1,z11,z3,z4,z241,z5]),(0,[z7,z1,z3,z4,z5,z95,z110])],[(0,[z7,z368,z1,z3,z4,z5,z6]),(0,[z369,z7,z1,z3,z4,z5,z6]),(1,[z7,z1,z3,z4,z6,z370]),(0,[z7,z1,z371,z3,z4,z5,z6]),(0,[z7,z372,z1,z11,z3,z4,z5])],[(0,[z373,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z23,z3,z156,z4,z5]),(0,[z7,z179,z1,z23,z3,z4,z5])]],
   [[(0,[z51,z7,z1,z3,z4,z19,z6]),(0,[z7,z374,z1,z3,z4,z5,z6]),(0,[z7,z375,z1,z3,z4,z5,z6]),(0,[z7,z1,z49,z4,z72,z5,z6])],[(0,[z7,z1,z3,z291,z5,z19,z6]),(0,[z7,z1,z3,z4,z5,z6,z376]),(0,[z7,z1,z11,z89,z4,z5,z6])],[(0,[z7,z377,z1,z3,z4,z5,z6]),(0,[z7,z31,z1,z3,z4,z33,z6])],[(0,[z7,z378,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z379,z6]),(0,[z137,z7,z1,z23,z3,z4,z5]),(0,[z380,z7,z1,z3,z4,z5,z6]),(0,[z7,z30,z3,z4,z21,z5,z6]),(0,[z7,z1,z11,z3,z4,z21,z5]),(0,[z7,z1,z3,z381,z4,z5,z6]),(0,[z7,z109,z1,z3,z4,z5,z110]),(1,[z7,z1,z3,z4,z33,z95])],[(1,[z7,z1,z220,z3,z4,z5]),(1,[z7,z30,z3,z21,z5,z6]),(0,[z7,z382,z1,z3,z4,z5,z6]),(0,[z7,z88,z1,z3,z72,z5,z6]),(1,[z7,z1,z11,z3,z25,z5]),(0,[z7,z1,z3,z27,z5,z26,z6]),(0,[z7,z1,z3,z4,z5,z95,z6]),(0,[z7,z1,z383,z3,z4,z5,z6])],[(0,[z131,z54,z1,z3,z4,z5,z6]),(0,[z7,z30,z20,z3,z4,z5,z6]),(0,[z384,z7,z1,z3,z4,z5,z6]),(1,[z7,z1,z3,z257,z15,z6]),(0,[z7,z385,z1,z3,z4,z5,z6])],[(0,[z24,z7,z1,z23,z3,z4,z5]),(0,[z10,z7,z1,z3,z210,z5,z6]),(0,[z87,z7,z1,z158,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z386]),(0,[z7,z1,z3,z4,z5,z6,z387]),(0,[z7,z1,z3,z4,z5,z388,z6])],[(0,[z389,z7,z1,z3,z4,z5,z6]),(0,[z54,z7,z1,z3,z4,z5,z6]),(0,[z390,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z391,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z392,z6]),(1,[z7,z1,z3,z280,z4,z6]),(0,[z7,z393,z1,z3,z4,z5,z6]),(0,[z7,z1,z89,z3,z156,z5,z6])]],
   [[(1,[z137,z1,z3,z4,z18,z6]),(0,[z7,z1,z3,z4,z5,z394,z6]),(0,[z7,z1,z65,z3,z4,z5,z6]),(0,[z7,z1,z3,z395,z4,z5,z6]),(0,[z7,z1,z3,z4,z396,z5,z6]),(0,[z7,z1,z23,z11,z3,z4,z5]),(0,[z7,z1,z3,z4,z5,z6,z310]),(0,[z7,z1,z3,z4,z5,z397,z6])],[(0,[z7,z1,z3,z280,z66,z4,z6]),(1,[z7,z178,z3,z4,z5,z78])],[(0,[z7,z1,z3,z4,z5,z6,z398])],[(0,[z190,z7,z1,z23,z3,z4,z5]),(0,[z399,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z23,z271,z3,z4,z5]),(0,[z7,z1,z221,z23,z3,z4,z5])],[(0,[z400,z7,z1,z3,z4,z5,z6]),(1,[z7,z1,z117,z4,z5,z6]),(0,[z7,z209,z1,z3,z4,z5,z6]),(1,[z7,z401,z1,z3,z4,z5]),(1,[z7,z217,z1,z3,z5,z6]),(0,[z7,z64,z1,z3,z66,z4,z6]),(1,[z7,z1,z3,z4,z5,z67]),(0,[z7,z402,z1,z3,z4,z5,z6]),(0,[z7,z403,z1,z3,z4,z5,z6])],[(0,[z7,z1,z3,z4,z404,z5,z6]),(0,[z137,z51,z1,z3,z4,z5,z6]),(0,[z7,z1,z405,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z406]),(0,[z7,z407,z1,z3,z4,z5,z6])],[(0,[z7,z1,z3,z4,z5,z408,z6]),(0,[z7,z20,z1,z3,z13,z5,z6]),(1,[z7,z207,z3,z4,z5,z155]),(0,[z7,z1,z409,z3,z4,z5,z6]),(0,[z7,z1,z410,z11,z3,z4,z5]),(1,[z7,z1,z11,z3,z4,z241])],[(1,[z7,z411,z3,z4,z5,z6]),(0,[z7,z412,z1,z3,z4,z5,z6]),(0,[z7,z320,z3,z4,z5,z58,z6]),(0,[z7,z1,z11,z14,z3,z4,z5]),(0,[z7,z1,z3,z4,z5,z6,z105])]],
   [[(0,[z7,z1,z63,z3,z4,z5,z6]),(1,[z7,z1,z326,z4,z5,z6]),(0,[z413,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z414,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z415,z5,z6]),(0,[z7,z1,z3,z4,z78,z6,z370]),(0,[z7,z1,z3,z72,z5,z6,z110]),(0,[z7,z416,z1,z3,z4,z5,z6])],[(0,[z131,z87,z7,z1,z4,z5,z6]),(0,[z7,z1,z417,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z26,z12]),(0,[z7,z1,z3,z418,z4,z5,z6])],[(0,[z7,z1,z3,z4,z5,z419,z6]),(1,[z10,z1,z3,z210,z5,z6]),(0,[z7,z1,z11,z49,z3,z4,z5]),(0,[z7,z1,z11,z3,z4,z52,z5]),(0,[z7,z1,z23,z3,z4,z5,z110])],[(0,[z420,z7,z1,z3,z4,z5,z6]),(0,[z7,z421,z1,z3,z4,z5,z6]),(0,[z7,z1,z326,z4,z5,z6,z12]),(0,[z7,z1,z3,z4,z5,z6,z370]),(1,[z7,z57,z1,z4,z58,z6]),(0,[z7,z422,z1,z3,z4,z5,z6])],[(0,[z7,z423,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z82,z6]),(0,[z7,z1,z3,z4,z5,z424,z6]),(0,[z7,z1,z3,z425,z4,z5,z6]),(0,[z7,z1,z303,z3,z4,z72,z5]),(0,[z7,z1,z89,z4,z5,z35,z6]),(0,[z7,z1,z11,z3,z25,z5,z6])],[(0,[z7,z1,z426,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z427,z6]),(0,[z190,z1,z3,z4,z197,z5,z6]),(0,[z7,z1,z428,z3,z4,z5,z6]),(1,[z7,z1,z3,z291,z5,z6]),(1,[z74,z1,z3,z4,z5,z12])],[(1,[z7,z377,z1,z3,z5,z6]),(0,[z7,z1,z11,z55,z3,z4,z5]),(0,[z7,z429,z1,z3,z4,z5,z6]),(0,[z7,z3,z4,z39,z5,z229,z6]),(0,[z430,z7,z1,z3,z4,z5,z6]),(1,[z7,z1,z3,z4,z5,z121])],[(0,[z7,z431,z1,z3,z4,z5,z6]),(0,[z432,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z167,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z433])]],
   [[(0,[z7,z1,z3,z4,z5,z434,z6]),(0,[z7,z1,z3,z13,z4,z5,z225]),(0,[z7,z32,z1,z49,z3,z4,z6]),(0,[z7,z88,z1,z11,z3,z4,z5])],[(0,[z7,z1,z435,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z436,z5,z6]),(0,[z7,z1,z3,z4,z4,z5,z6]),(0,[z127,z7,z1,z3,z4,z5,z12]),(0,[z7,z38,z1,z3,z4,z5,z67]),(0,[z7,z1,z11,z158,z3,z4,z5]),(0,[z7,z1,z3,z437,z4,z5,z6]),(0,[z7,z1,z438,z11,z3,z4,z5]),(0,[z7,z1,z3,z4,z439,z5,z6])],[(0,[z440,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z441,z5,z6]),(0,[z442,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z156,z5,z6,z110]),(0,[z7,z3,z4,z5,z319,z58,z6]),(0,[z7,z1,z3,z4,z5,z6,z443])],[(0,[z131,z1,z3,z71,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z444,z6]),(0,[z7,z1,z3,z4,z167,z78,z6])],[(0,[z7,z38,z1,z158,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z445])],[(0,[z7,z446,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z37,z4,z197,z6]),(0,[z7,z1,z3,z4,z5,z6,z447]),(0,[z7,z1,z3,z4,z448,z5,z6])],[(0,[z1,z3,z210,z4,z197,z5,z6]),(0,[z7,z1,z3,z4,z15,z5,z6])],[(0,[z449,z7,z1,z3,z4,z5,z6]),(0,[z54,z7,z1,z4,z5,z35,z6]),(0,[z7,z1,z3,z4,z5,z450,z6])]],
   [[(0,[z54,z7,z1,z71,z4,z5,z6]),(0,[z7,z451,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z452,z4,z5,z6]),(0,[z453,z7,z1,z3,z4,z5,z6]),(0,[z7,z454,z1,z3,z4,z5,z6])],[(1,[z7,z215,z1,z3,z5,z6]),(0,[z54,z7,z1,z11,z4,z5,z6]),(0,[z137,z7,z1,z3,z257,z4,z6]),(0,[z74,z7,z178,z1,z3,z4,z5]),(0,[z7,z1,z3,z4,z5,z455,z6]),(0,[z7,z1,z3,z4,z33,z58,z6]),(0,[z138,z7,z1,z11,z3,z4,z5])],[(0,[z7,z1,z3,z456,z4,z5,z6]),(0,[z190,z7,z63,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z457])],[(0,[z7,z64,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z458,z5,z6]),(0,[z7,z31,z1,z23,z3,z4,z5]),(0,[z7,z1,z3,z459,z4,z5,z6]),(0,[z7,z1,z3,z460,z4,z5,z6]),(0,[z7,z109,z1,z3,z4,z5,z26])],[(0,[z7,z1,z11,z3,z4,z5,z155]),(0,[z7,z1,z3,z461,z4,z5,z6]),(0,[z7,z1,z3,z462,z4,z5,z6])],[(0,[z7,z1,z3,z4,z5,z6,z463]),(0,[z464,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z11,z3,z4,z25,z5]),(0,[z7,z109,z1,z3,z27,z5,z6])],[(1,[z7,z1,z3,z4,z5,z171]),(0,[z7,z1,z3,z4,z5,z302,z6]),(0,[z465,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z466,z5,z6]),(0,[z7,z1,z3,z467,z4,z5,z6]),(0,[z7,z1,z11,z4,z72,z5,z6]),(0,[z7,z1,z3,z4,z468,z5,z6])],[(0,[z7,z377,z1,z2,z3,z5,z6]),(1,[z7,z1,z204,z4,z5,z6]),(0,[z7,z469,z1,z3,z4,z5,z6])]],
   [[(0,[z7,z1,z55,z3,z4,z5,z6]),(1,[z54,z7,z1,z11,z4,z5]),(1,[z51,z1,z3,z4,z19,z6]),(0,[z7,z470,z1,z3,z4,z5,z6]),(0,[z7,z1,z471,z3,z4,z5,z6]),(0,[z472,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z473,z6])],[(1,[z7,z1,z3,z4,z5,z181]),(0,[z7,z1,z2,z23,z3,z4,z5]),(0,[z7,z20,z1,z23,z3,z4,z5]),(0,[z7,z1,z23,z89,z3,z4,z5]),(0,[z7,z474,z1,z3,z4,z5,z6]),(0,[z7,z1,z23,z3,z257,z4,z5]),(0,[z7,z1,z3,z475,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z476,z6])],[(0,[z24,z86,z1,z3,z4,z5,z6]),(0,[z7,z477,z1,z3,z4,z5,z6]),(0,[z7,z478,z1,z3,z4,z5,z6]),(0,[z7,z479,z1,z3,z4,z5,z6])],[(0,[z190,z7,z1,z3,z4,z115,z6]),(0,[z480,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z481,z5,z6]),(0,[z7,z1,z3,z4,z5,z482,z6]),(0,[z7,z32,z1,z11,z3,z4,z5]),(0,[z7,z32,z1,z3,z4,z6,z105]),(1,[z7,z1,z3,z4,z213,z5]),(0,[z7,z57,z1,z3,z4,z52,z6]),(0,[z483,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z484,z6])],[(0,[z10,z7,z1,z23,z3,z4,z5]),(0,[z87,z7,z1,z66,z4,z5,z6]),(0,[z7,z485,z1,z3,z4,z5,z6]),(1,[z7,z32,z3,z4,z39,z6]),(0,[z7,z1,z4,z5,z35,z6,z310]),(0,[z7,z1,z3,z486,z4,z5,z6])],[(0,[z7,z1,z3,z4,z487,z5,z6]),(0,[z7,z488,z1,z3,z4,z5,z6]),(0,[z7,z45,z1,z11,z3,z4,z5]),(0,[z7,z489,z1,z3,z4,z5,z6])],[(0,[z7,z1,z3,z4,z5,z6,z490]),(0,[z7,z1,z491,z3,z4,z5,z6]),(0,[z7,z492,z1,z3,z4,z5,z6]),(0,[z7,z1,z493,z11,z3,z4,z5]),(0,[z7,z1,z3,z4,z5,z494,z6])],[(0,[z7,z1,z3,z495,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z496]),(0,[z7,z1,z3,z4,z497,z5,z6]),(0,[z7,z1,z3,z4,z58,z6,z105])]],
   [[(0,[z24,z7,z1,z11,z3,z4,z5]),(0,[z7,z498,z1,z3,z4,z5,z6]),(0,[z74,z7,z1,z3,z4,z5,z6]),(0,[z7,z31,z158,z3,z4,z5,z6]),(0,[z7,z499,z1,z3,z4,z5,z6]),(0,[z7,z500,z1,z3,z4,z5,z6]),(0,[z7,z1,z501,z3,z4,z5,z6])],[(0,[z0,z7,z1,z23,z3,z4,z5]),(0,[z7,z1,z3,z4,z502,z5,z6])],[(0,[z7,z503,z1,z3,z4,z5,z6]),(0,[z7,z504,z1,z3,z4,z5,z6]),(0,[z7,z1,z23,z3,z4,z5,z26])],[(0,[z7,z217,z1,z3,z4,z5,z6]),(0,[z7,z1,z23,z3,z4,z18,z5]),(0,[z7,z1,z3,z505,z4,z5,z6]),(0,[z7,z1,z3,z506,z4,z5,z6]),(0,[z7,z1,z11,z3,z4,z39,z5]),(0,[z7,z1,z11,z297,z3,z4,z5]),(0,[z7,z507,z1,z11,z3,z4,z5]),(0,[z290,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z23,z3,z4,z5,z35])],[(0,[z7,z1,z508,z3,z4,z5,z6]),(0,[z51,z7,z1,z23,z3,z4,z5]),(0,[z87,z7,z1,z11,z3,z4,z5]),(0,[z7,z1,z3,z27,z72,z5,z6]),(0,[z7,z1,z3,z4,z5,z509,z6]),(0,[z7,z1,z3,z4,z241,z5,z6]),(0,[z7,z1,z3,z257,z4,z15,z6])],[(0,[z190,z7,z1,z3,z4,z146,z6]),(0,[z127,z7,z1,z11,z3,z4,z5]),(0,[z7,z510,z1,z3,z4,z5,z6]),(0,[z7,z1,z511,z3,z4,z5,z6]),(0,[z7,z31,z57,z1,z3,z4,z6]),(1,[z7,z1,z3,z4,z5,z226])],[(0,[z7,z30,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z512,z5,z6]),(0,[z7,z207,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z513,z4,z5,z6])],[(0,[z7,z1,z3,z514,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z289,z6])]],
   [[(0,[z7,z1,z3,z66,z4,z5,z6]),(0,[z7,z32,z1,z3,z4,z15,z6])],[(1,[z190,z1,z3,z197,z5,z6]),(0,[z7,z1,z3,z4,z5,z515,z6]),(0,[z7,z32,z1,z3,z4,z39,z6]),(1,[z7,z1,z3,z4,z5,z239]),(0,[z7,z1,z3,z516,z4,z5,z6]),(0,[z7,z1,z156,z4,z72,z5,z6]),(0,[z7,z1,z3,z4,z52,z5,z6]),(0,[z7,z1,z49,z3,z4,z52,z6]),(0,[z7,z1,z11,z3,z214,z5,z6]),(0,[z7,z1,z23,z3,z61,z4,z5]),(0,[z517,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z518,z4,z5,z6])],[(0,[z7,z1,z519,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z33,z5,z105])],[(0,[z520,z7,z1,z3,z4,z5,z6]),(0,[z521,z7,z1,z3,z4,z5,z6]),(0,[z7,z522,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z213,z5,z6]),(0,[z7,z1,z23,z3,z4,z5,z310])],[(0,[z7,z1,z3,z4,z5,z6,z523]),(0,[z7,z1,z11,z3,z4,z5,z19]),(1,[z7,z1,z3,z4,z5,z251]),(1,[z7,z3,z4,z5,z319,z6]),(0,[z7,z45,z1,z3,z257,z5,z6]),(0,[z7,z1,z3,z524,z4,z5,z6])],[(0,[z525,z7,z1,z3,z4,z5,z6]),(0,[z87,z7,z38,z3,z4,z5,z6])],[(0,[z7,z1,z3,z4,z526,z5,z6]),(0,[z190,z7,z30,z1,z3,z5,z6]),(0,[z7,z527,z1,z3,z4,z5,z6]),(0,[z7,z57,z1,z11,z3,z4,z5])],[(0,[z190,z7,z1,z183,z4,z5,z6]),(0,[z7,z1,z3,z4,z115,z5,z6]),(0,[z7,z1,z11,z3,z13,z4,z5])]],
   [[(0,[z190,z7,z1,z3,z197,z5,z6]),(0,[z7,z1,z3,z4,z528,z5,z6]),(0,[z7,z1,z529,z3,z4,z5,z6]),(0,[z530,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z4,z72,z5,z35,z6]),(0,[z7,z1,z3,z4,z5,z6,z531]),(0,[z7,z1,z3,z4,z532,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z533])],[(0,[z7,z534,z1,z3,z4,z5,z6]),(1,[z7,z20,z3,z13,z5,z6]),(0,[z7,z1,z3,z257,z4,z16,z6]),(0,[z7,z1,z3,z61,z4,z33,z6])],[(0,[z7,z1,z3,z4,z5,z6,z535]),(1,[z7,z1,z4,z5,z261,z6]),(0,[z7,z38,z1,z66,z4,z5,z6]),(0,[z7,z1,z3,z156,z4,z5,z251]),(0,[z7,z1,z3,z4,z233,z5,z6]),(0,[z380,z7,z1,z23,z3,z4,z5])],[(0,[z7,z401,z1,z3,z4,z5,z6]),(0,[z331,z7,z1,z3,z4,z5,z6]),(0,[z190,z7,z1,z3,z4,z5,z192]),(0,[z7,z1,z3,z4,z536,z5,z6]),(0,[z7,z537,z1,z3,z4,z5,z6])],[(0,[z7,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z155]),(0,[z7,z9,z1,z11,z3,z4,z5]),(0,[z7,z1,z3,z214,z4,z5,z6]),(1,[z7,z1,z538,z4,z5,z6])],[(0,[z7,z1,z3,z539,z4,z5,z6]),(0,[z7,z1,z3,z4,z540,z5,z6]),(0,[z7,z32,z1,z3,z4,z16,z6]),(0,[z7,z1,z23,z3,z4,z5,z16]),(0,[z7,z1,z3,z541,z4,z5,z6])],[(0,[z54,z7,z1,z23,z3,z4,z5]),(0,[z7,z1,z542,z3,z4,z5,z6]),(0,[z7,z1,z3,z543,z4,z5,z6]),(0,[z7,z1,z3,z245,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z544,z6]),(0,[z7,z545,z1,z3,z4,z5,z6])],[(0,[z7,z1,z3,z546,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z547]),(0,[z7,z1,z3,z4,z39,z5,z239]),(0,[z7,z1,z3,z538,z4,z5,z6])]],
   [[(0,[z7,z1,z3,z548,z4,z5,z6]),(0,[z7,z196,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z549,z6]),(1,[z7,z1,z11,z89,z4,z5]),(0,[z7,z550,z1,z3,z4,z5,z6])],[(0,[z7,z1,z3,z4,z5,z100,z110]),(0,[z7,z1,z158,z3,z4,z5,z6]),(0,[z7,z45,z1,z3,z4,z5,z121])],[(0,[z7,z1,z287,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z18,z5,z6]),(0,[z7,z38,z1,z11,z3,z4,z5]),(0,[z7,z1,z3,z4,z5,z551,z6]),(0,[z7,z1,z4,z72,z5,z58,z6]),(0,[z7,z1,z11,z3,z4,z241,z6])],[(0,[z7,z1,z552,z3,z4,z5,z6]),(0,[z7,z1,z23,z3,z4,z197,z5]),(0,[z7,z1,z11,z3,z214,z4,z5]),(0,[z553,z7,z1,z3,z4,z5,z6])],[(0,[z7,z57,z1,z49,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z554,z6]),(0,[z7,z1,z3,z4,z555,z5,z6]),(0,[z7,z1,z3,z61,z4,z5,z105])],[(0,[z7,z1,z3,z556,z4,z5,z6]),(0,[z7,z1,z3,z4,z557,z5,z6]),(0,[z7,z109,z1,z3,z4,z5,z6])],[(1,[z7,z1,z3,z4,z5,z6]),(0,[z86,z1,z2,z3,z4,z5,z6]),(0,[z558,z7,z1,z3,z4,z5,z6]),(1,[z7,z1,z3,z4,z5,z142])],[(0,[z54,z7,z1,z3,z4,z5,z559]),(0,[z7,z1,z3,z4,z560,z5,z6]),(0,[z7,z57,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z561,z6]),(1,[z7,z1,z3,z4,z145,z6]),(0,[z7,z562,z1,z3,z4,z5,z6])]],
   [[(0,[z563,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z564]),(0,[z7,z1,z3,z4,z5,z100,z6]),(0,[z7,z1,z565,z3,z4,z5,z6])],[(0,[z7,z1,z3,z3,z4,z5,z6]),(0,[z7,z3,z4,z5,z78,z6,z155]),(0,[z7,z1,z89,z3,z72,z5,z6]),(0,[z7,z1,z79,z11,z3,z4,z5]),(0,[z7,z1,z566,z3,z4,z5,z6])],[(0,[z51,z7,z1,z3,z257,z4,z6]),(0,[z7,z1,z11,z3,z4,z5,z78]),(0,[z7,z372,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z27,z4,z5,z110])],[(0,[z7,z1,z117,z2,z4,z5,z6]),(0,[z7,z86,z1,z11,z3,z4,z5]),(0,[z7,z1,z3,z4,z5,z567,z6]),(0,[z7,z1,z3,z4,z18,z16,z6]),(0,[z7,z1,z3,z4,z5,z568,z6]),(0,[z7,z569,z1,z3,z4,z5,z6]),(0,[z7,z1,z11,z3,z4,z5,z58])],[(0,[z24,z7,z86,z3,z4,z5,z6]),(1,[z7,z1,z3,z4,z5,z172]),(0,[z74,z7,z207,z1,z3,z4,z5]),(0,[z7,z178,z3,z4,z5,z78,z6]),(0,[z7,z1,z3,z156,z4,z5,z6]),(0,[z258,z7,z1,z3,z4,z5,z6])],[(0,[z7,z1,z3,z4,z5,z570,z6]),(0,[z7,z1,z3,z4,z5,z118,z6]),(0,[z7,z1,z11,z3,z4,z72,z5])],[(0,[z571,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z23,z3,z4,z21,z5]),(0,[z7,z1,z3,z572,z4,z5,z6]),(0,[z7,z178,z1,z3,z4,z5,z105]),(0,[z7,z1,z3,z4,z573,z5,z6]),(0,[z7,z320,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z574,z6]),(0,[z575,z7,z1,z3,z4,z5,z6]),(1,[z7,z1,z4,z576,z5,z6]),(0,[z7,z1,z27,z4,z576,z5,z6]),(0,[z7,z1,z577,z3,z4,z5,z6])],[(0,[z252,z7,z1,z23,z3,z4,z5]),(0,[z578,z7,z1,z3,z4,z5,z6])]],
   [[(0,[z74,z7,z1,z3,z4,z5,z100]),(0,[z7,z1,z11,z3,z3,z4,z5]),(0,[z7,z1,z3,z579,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z580,z6]),(0,[z7,z1,z3,z4,z5,z6,z581])],[(1,[z7,z1,z3,z4,z5,z53]),(0,[z7,z582,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z583,z5,z6]),(0,[z7,z1,z3,z4,z576,z5,z6])],[(0,[z7,z584,z1,z3,z4,z5,z6])],[(0,[z585,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z586,z4,z5,z6]),(0,[z7,z1,z3,z587,z4,z5,z6]),(0,[z7,z1,z4,z52,z5,z58,z6])],[(0,[z588,z7,z1,z3,z4,z5,z6]),(0,[z51,z7,z1,z3,z4,z18,z6]),(0,[z7,z1,z3,z4,z39,z5,z6]),(0,[z7,z1,z23,z3,z4,z5,z6]),(0,[z589,z7,z1,z3,z4,z5,z6])],[(0,[z7,z1,z3,z4,z5,z6,z192]),(0,[z7,z1,z3,z4,z590,z5,z6]),(1,[z7,z1,z3,z4,z93,z6]),(1,[z7,z1,z3,z4,z5,z118]),(0,[z7,z1,z11,z3,z4,z5,z95])],[(0,[z131,z7,z1,z11,z3,z4,z5]),(0,[z7,z1,z591,z3,z4,z5,z6]),(0,[z592,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z593,z4,z5,z6]),(1,[z7,z1,z594,z4,z5,z6])],[(0,[z595,z7,z1,z3,z4,z5,z6]),(0,[z10,z7,z30,z1,z3,z5,z6]),(0,[z7,z207,z1,z3,z4,z5,z105])]],
   [[(0,[z7,z1,z596,z3,z4,z5,z6]),(0,[z597,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z12,z105]),(0,[z7,z1,z594,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z598])],[(0,[z161,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z3,z599,z4,z5,z6]),(1,[z131,z7,z1,z11,z4,z5]),(0,[z10,z7,z1,z3,z197,z5,z6]),(1,[z127,z1,z3,z4,z5,z100]),(0,[z7,z1,z3,z4,z5,z6,z600]),(1,[z7,z1,z23,z11,z4,z5]),(0,[z7,z1,z3,z4,z5,z601,z6])],[(0,[z7,z1,z3,z4,z602,z5,z6]),(0,[z51,z1,z3,z4,z5,z19,z6]),(0,[z7,z1,z11,z3,z66,z4,z5]),(1,[z7,z1,z3,z4,z5,z133]),(0,[z7,z1,z410,z3,z4,z5,z6]),(0,[z7,z1,z3,z603,z4,z5,z6])],[(0,[z7,z1,z3,z4,z5,z5,z6]),(0,[z604,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z41,z5,z6]),(0,[z7,z1,z3,z4,z5,z605,z6])],[(0,[z7,z1,z606,z3,z4,z5,z6]),(0,[z7,z607,z1,z3,z4,z5,z6]),(0,[z608,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z145,z6]),(1,[z7,z45,z1,z3,z16,z6])],[(0,[z7,z1,z3,z609,z4,z5,z6]),(0,[z7,z1,z11,z3,z71,z4,z5]),(0,[z7,z1,z3,z610,z4,z5,z6]),(0,[z7,z1,z13,z4,z611,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z225]),(0,[z7,z207,z178,z3,z4,z5,z6]),(0,[z7,z1,z23,z3,z4,z52,z5])],[(0,[z7,z1,z3,z612,z4,z5,z6])],[(0,[z7,z613,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z614,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z615]),(0,[z7,z1,z3,z4,z5,z78,z6]),(0,[z7,z1,z3,z4,z33,z52,z6]),(0,[z7,z1,z3,z4,z25,z5,z6]),(0,[z7,z1,z471,z23,z3,z4,z5])]],
   [[(0,[z7,z1,z3,z4,z616,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z617]),(0,[z618,z7,z1,z3,z4,z5,z6]),(1,[z7,z1,z3,z4,z5,z128]),(0,[z7,z1,z3,z4,z296,z5,z6]),(0,[z7,z1,z594,z27,z4,z5,z6])],[(0,[z619,z7,z1,z3,z4,z5,z6]),(0,[z7,z32,z1,z3,z4,z229,z6]),(0,[z7,z1,z11,z3,z156,z4,z5]),(0,[z7,z1,z23,z3,z4,z5,z140])],[(0,[z127,z7,z207,z1,z3,z4,z5]),(0,[z620,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z621,z6]),(0,[z7,z1,z3,z4,z5,z622,z6])],[(0,[z623,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z220,z3,z71,z4,z5]),(0,[z7,z1,z3,z4,z5,z6,z624])],[(0,[z7,z1,z3,z4,z625,z5,z6]),(0,[z7,z1,z3,z4,z15,z19,z6]),(0,[z7,z1,z626,z3,z4,z5,z6]),(0,[z7,z1,z23,z158,z3,z4,z5]),(0,[z7,z178,z1,z23,z3,z4,z5]),(0,[z7,z88,z1,z3,z4,z5,z6]),(1,[z7,z1,z3,z4,z5,z46]),(0,[z7,z1,z3,z4,z5,z16,z6]),(0,[z7,z1,z627,z3,z4,z5,z6])],[(1,[z7,z1,z3,z37,z4,z6]),(0,[z7,z1,z438,z3,z4,z5,z6]),(0,[z7,z1,z3,z13,z4,z289,z6])],[(1,[z7,z31,z3,z4,z229,z6]),(0,[z7,z1,z3,z156,z4,z5,z128])],[(0,[z74,z7,z1,z23,z3,z4,z5]),(0,[z7,z1,z3,z4,z5,z95,z100]),(0,[z628,z7,z1,z3,z4,z5,z6]),(0,[z629,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z33,z95,z6])]],
   [[(1,[z0,z2,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z630,z6]),(0,[z131,z7,z1,z55,z4,z5,z6]),(0,[z137,z7,z1,z11,z3,z4,z5]),(0,[z7,z1,z3,z631,z4,z5,z6])],[(0,[z7,z1,z3,z4,z5,z6,z559]),(0,[z7,z1,z3,z632,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z633,z6]),(0,[z7,z1,z3,z634,z4,z5,z6]),(1,[z7,z1,z3,z4,z233,z5]),(0,[z7,z1,z3,z635,z4,z5,z6])],[(0,[z7,z1,z3,z636,z4,z5,z6]),(0,[z7,z637,z1,z3,z4,z5,z6]),(0,[z7,z1,z11,z11,z3,z4,z5]),(0,[z7,z1,z3,z27,z4,z5,z26])],[(0,[z7,z638,z1,z3,z4,z5,z6]),(0,[z137,z7,z45,z1,z3,z4,z6]),(1,[z7,z1,z4,z611,z5,z6]),(0,[z7,z1,z508,z23,z3,z4,z5])],[(0,[z7,z86,z3,z4,z21,z5,z6]),(0,[z7,z411,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z639,z4,z5,z6]),(0,[z7,z1,z3,z640,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z641,z6]),(0,[z7,z1,z23,z4,z5,z35,z6])],[(0,[z138,z7,z1,z3,z4,z5,z6]),(0,[z7,z30,z1,z23,z3,z4,z5]),(0,[z7,z207,z1,z23,z3,z4,z5]),(0,[z7,z1,z642,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z643,z5,z6]),(0,[z7,z1,z11,z3,z4,z15,z5])],[(0,[z7,z1,z3,z4,z5,z133,z6]),(0,[z7,z1,z3,z4,z611,z5,z6]),(0,[z7,z644,z1,z3,z4,z5,z6]),(0,[z7,z178,z1,z3,z4,z5,z78]),(0,[z7,z1,z23,z11,z4,z5,z6])],[(0,[z7,z1,z89,z55,z4,z5,z6]),(0,[z190,z10,z1,z3,z4,z5,z6]),(0,[z7,z1,z11,z3,z210,z4,z5]),(0,[z7,z31,z3,z4,z5,z229,z6]),(0,[z7,z45,z1,z538,z4,z5,z6]),(0,[z7,z645,z1,z3,z4,z5,z6])]],
   [[(0,[z646,z7,z1,z3,z4,z5,z6]),(0,[z190,z7,z1,z11,z3,z4,z5])],[(0,[z647,z7,z1,z3,z4,z5,z6])],[(0,[z7,z401,z1,z2,z3,z4,z5]),(0,[z7,z1,z3,z4,z5,z6,z648]),(0,[z127,z7,z178,z1,z3,z4,z5]),(0,[z649,z7,z1,z3,z4,z5,z6]),(1,[z7,z1,z11,z3,z4,z145])],[(0,[z7,z1,z3,z650,z4,z5,z6]),(0,[z87,z7,z31,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z651,z5,z6]),(0,[z7,z1,z3,z257,z4,z5,z6])],[(0,[z7,z1,z3,z4,z5,z652,z6]),(0,[z7,z1,z3,z4,z5,z653,z6]),(0,[z7,z1,z3,z654,z4,z5,z6]),(0,[z7,z1,z3,z655,z4,z5,z6])],[(0,[z7,z1,z3,z4,z5,z656,z6]),(0,[z7,z31,z1,z49,z3,z4,z6]),(0,[z7,z207,z3,z4,z5,z6,z155]),(0,[z7,z1,z11,z4,z5,z6,z310]),(0,[z7,z45,z1,z3,z4,z15,z6]),(0,[z7,z1,z657,z3,z4,z5,z6])],[(0,[z658,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z659,z6]),(1,[z7,z1,z3,z214,z5,z6])],[(0,[z660,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z661,z4,z5,z6]),(0,[z7,z32,z1,z3,z4,z5,z6]),(0,[z7,z207,z1,z3,z4,z5,z78]),(0,[z662,z7,z1,z3,z4,z5,z6])]],
   [[(0,[z7,z1,z3,z4,z5,z663,z6]),(0,[z7,z1,z3,z4,z664,z5,z6]),(0,[z7,z1,z204,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z165,z6]),(0,[z7,z1,z3,z257,z15,z5,z6])],[(0,[z7,z1,z3,z4,z665,z5,z6]),(0,[z7,z1,z666,z3,z4,z5,z6]),(0,[z7,z667,z1,z3,z4,z5,z6]),(0,[z137,z7,z1,z3,z4,z5,z6]),(1,[z7,z1,z3,z4,z5,z302]),(0,[z7,z668,z1,z3,z4,z5,z6]),(0,[z7,z45,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z26,z6])],[(0,[z7,z1,z3,z4,z5,z669,z6]),(0,[z7,z1,z493,z3,z4,z5,z6]),(1,[z7,z1,z363,z3,z4,z5]),(0,[z7,z57,z32,z1,z3,z4,z6]),(1,[z7,z88,z1,z72,z5,z6])],[(0,[z7,z1,z3,z4,z5,z670,z6]),(0,[z137,z7,z31,z1,z3,z4,z6]),(0,[z7,z1,z3,z4,z5,z6,z671]),(0,[z7,z1,z3,z4,z5,z6,z672])],[(0,[z24,z7,z1,z3,z4,z5,z6]),(0,[z7,z673,z1,z3,z4,z5,z6]),(0,[z7,z1,z23,z3,z4,z5,z100]),(0,[z7,z1,z3,z4,z674,z5,z6])],[(0,[z7,z1,z3,z4,z675,z5,z6]),(0,[z7,z1,z3,z4,z15,z18,z6]),(0,[z7,z1,z303,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z676,z6]),(0,[z7,z1,z23,z3,z4,z5,z105])],[(0,[z7,z20,z3,z13,z4,z5,z6]),(0,[z7,z1,z3,z677,z4,z5,z6])],[(0,[z7,z678,z1,z3,z4,z5,z6]),(0,[z7,z679,z1,z3,z4,z5,z6]),(0,[z7,z507,z1,z3,z4,z5,z6])]],
   [[(0,[z7,z1,z55,z4,z72,z5,z6]),(0,[z7,z680,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z261,z6]),(0,[z87,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z49,z4,z52,z5,z6])],[(0,[z127,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z23,z3,z27,z4,z5])],[(1,[z7,z1,z191,z4,z5,z6]),(0,[z7,z1,z3,z681,z4,z5,z6]),(0,[z7,z1,z3,z4,z682,z5,z6]),(1,[z7,z1,z11,z4,z5,z310]),(0,[z7,z45,z1,z3,z4,z16,z6]),(0,[z7,z1,z3,z4,z5,z6,z683])],[(0,[z7,z178,z1,z3,z4,z5,z155])],[(0,[z7,z1,z3,z684,z4,z5,z6]),(0,[z7,z685,z1,z3,z4,z5,z6]),(0,[z7,z1,z23,z3,z475,z4,z5]),(0,[z7,z109,z1,z23,z3,z4,z5])],[(0,[z7,z1,z3,z4,z686,z5,z6]),(0,[z190,z7,z411,z3,z4,z5,z6]),(0,[z7,z1,z3,z191,z4,z5,z6]),(0,[z7,z1,z3,z4,z197,z5,z6]),(0,[z7,z1,z3,z687,z4,z5,z6]),(0,[z688,z7,z1,z3,z4,z5,z6]),(1,[z7,z1,z23,z3,z4,z5])],[(0,[z7,z689,z1,z3,z4,z5,z6])],[(0,[z690,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z23,z3,z4,z5,z19]),(0,[z7,z1,z3,z4,z5,z78,z100])]],
   [[(0,[z7,z1,z3,z691,z4,z5,z6]),(0,[z7,z1,z3,z692,z4,z5,z6]),(0,[z693,z7,z1,z3,z4,z5,z6]),(0,[z7,z31,z1,z11,z3,z4,z5]),(0,[z7,z31,z1,z3,z4,z6,z105]),(0,[z7,z1,z3,z4,z5,z229,z6]),(0,[z7,z1,z3,z4,z5,z6,z694])],[(0,[z7,z1,z3,z4,z5,z695,z6]),(0,[z7,z1,z3,z696,z4,z5,z6]),(0,[z7,z1,z23,z566,z3,z4,z5]),(0,[z7,z1,z3,z4,z697,z5,z6])],[(1,[z7,z91,z1,z3,z4,z5])],[(0,[z7,z1,z3,z210,z4,z5,z6]),(0,[z7,z1,z11,z89,z3,z4,z5])],[(0,[z7,z1,z3,z4,z698,z5,z6]),(0,[z7,z1,z699,z3,z4,z5,z6]),(0,[z7,z207,z1,z3,z4,z5,z155]),(0,[z7,z700,z1,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z21,z5,z6]),(0,[z7,z1,z3,z4,z5,z12,z155]),(0,[z127,z1,z3,z4,z5,z100,z6]),(0,[z7,z1,z3,z4,z5,z701,z6]),(0,[z7,z1,z3,z4,z5,z702,z6]),(0,[z7,z1,z11,z3,z4,z5,z229])],[(0,[z7,z1,z2,z11,z3,z4,z5]),(0,[z703,z7,z1,z3,z4,z5,z6]),(1,[z7,z1,z3,z4,z5,z559]),(0,[z7,z20,z1,z11,z3,z4,z5]),(0,[z7,z1,z704,z3,z4,z5,z6])],[(0,[z7,z1,z3,z4,z5,z705,z6]),(0,[z131,z7,z38,z1,z4,z5,z6]),(0,[z7,z1,z706,z3,z4,z5,z6]),(0,[z7,z1,z363,z3,z66,z4,z5]),(0,[z7,z1,z11,z3,z4,z33,z5])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z7,z1,z3,z4,z5,z707]),(0,[z7,z1,z3,z4,z5,z708]),(0,[z7,z1,z709,z3,z4,z5]),(0,[z7,z1,z11,z3,z710,z5])],[(0,[z7,z1,z117,z11,z4,z5]),(0,[z7,z1,z3,z4,z5,z711]),(0,[z7,z1,z3,z4,z93,z82]),(1,[z7,z1,z3,z25,z145])],[(0,[z7,z1,z3,z4,z5,z712]),(0,[z7,z1,z3,z4,z713,z6]),(0,[z51,z7,z217,z1,z3,z6]),(0,[z7,z1,z714,z3,z4,z5]),(0,[z7,z1,z3,z4,z5,z715])],[(0,[z7,z1,z716,z3,z4,z5]),(0,[z0,z209,z2,z3,z4,z6]),(0,[z24,z86,z11,z3,z4,z5]),(0,[z717,z7,z1,z4,z5,z6]),(0,[z7,z1,z718,z3,z4,z5]),(0,[z7,z1,z3,z4,z5,z719]),(0,[z7,z1,z11,z3,z4,z370])],[(0,[z7,z215,z1,z117,z5,z6]),(0,[z1,z3,z720,z4,z5,z6]),(0,[z7,z1,z23,z191,z4,z5]),(0,[z7,z217,z1,z3,z146,z6]),(0,[z7,z1,z721,z4,z5,z6]),(0,[z7,z32,z23,z3,z4,z39]),(0,[z7,z320,z3,z245,z4,z5]),(0,[z7,z1,z23,z11,z4,z241]),(0,[z7,z45,z1,z23,z3,z16])],[(0,[z7,z178,z565,z3,z4,z5]),(0,[z7,z510,z3,z4,z5,z78]),(0,[z87,z7,z11,z66,z4,z5]),(0,[z7,z1,z722,z4,z5,z6]),(0,[z7,z1,z23,z4,z5,z70])],[(0,[z7,z723,z1,z3,z4,z6]),(0,[z7,z1,z3,z4,z724,z6])],[(0,[z131,z1,z287,z71,z4,z5]),(0,[z7,z411,z3,z4,z146,z6]),(0,[z7,z1,z725,z4,z5,z6]),(0,[z7,z726,z1,z3,z4,z5]),(0,[z7,z178,z3,z4,z167,z78]),(0,[z7,z1,z471,z594,z4,z5])]],
   [[(0,[z7,z1,z3,z4,z727,z6]),(0,[z7,z1,z3,z4,z33,z140])],[(0,[z7,z1,z728,z4,z5,z6]),(0,[z7,z1,z3,z4,z146,z172]),(0,[z7,z30,z23,z3,z21,z5]),(0,[z7,z1,z11,z4,z729,z5])],[(0,[z7,z1,z3,z4,z5,z730]),(0,[z0,z2,z3,z4,z5,z53]),(0,[z7,z731,z1,z3,z4,z5]),(0,[z7,z1,z363,z3,z280,z4]),(0,[z7,z1,z3,z732,z5,z6]),(0,[z7,z1,z11,z4,z611,z5]),(0,[z7,z733,z3,z4,z5,z6]),(0,[z7,z1,z23,z538,z4,z5]),(0,[z7,z1,z734,z538,z4,z5])],[(0,[z7,z1,z3,z4,z735,z6]),(0,[z7,z1,z3,z4,z5,z736]),(0,[z7,z1,z3,z4,z5,z737]),(0,[z7,z1,z3,z4,z738,z6]),(0,[z7,z1,z739,z4,z5,z6]),(0,[z7,z1,z23,z204,z4,z5]),(0,[z7,z207,z1,z3,z25,z5]),(0,[z7,z178,z1,z3,z4,z145]),(0,[z7,z740,z3,z4,z5,z6])],[(0,[z7,z1,z741,z3,z4,z5]),(0,[z7,z31,z382,z3,z4,z6]),(0,[z7,z1,z3,z4,z742,z5])],[(0,[z190,z1,z3,z37,z197,z6]),(0,[z7,z1,z743,z3,z4,z5]),(0,[z7,z1,z3,z214,z5,z6]),(0,[z7,z9,z1,z3,z25,z5])],[(0,[z7,z1,z3,z4,z5,z744]),(0,[z7,z20,z13,z611,z5,z6]),(1,[z7,z1,z745,z5,z6]),(0,[z7,z1,z11,z4,z5,z531]),(0,[z7,z1,z11,z4,z576,z5])],[(0,[z746,z7,z1,z3,z4,z5]),(0,[z7,z1,z117,z23,z4,z5]),(0,[z7,z1,z3,z710,z5,z6]),(0,[z7,z1,z747,z183,z4,z5])]],
   [[(0,[z7,z1,z748,z3,z4,z5]),(0,[z7,z749,z1,z3,z4,z6]),(0,[z7,z1,z42,z4,z5,z46])],[(0,[z7,z1,z3,z750,z4,z5]),(0,[z7,z1,z3,z4,z5,z192]),(0,[z7,z411,z183,z4,z5,z6]),(0,[z7,z1,z11,z4,z205,z5]),(0,[z7,z1,z3,z4,z5,z751]),(0,[z7,z752,z1,z3,z4,z5]),(0,[z7,z1,z363,z3,z4,z5]),(0,[z7,z1,z3,z4,z5,z753]),(0,[z7,z1,z3,z4,z77,z105]),(0,[z7,z88,z1,z72,z5,z6]),(0,[z7,z1,z11,z89,z72,z5]),(0,[z84,z7,z1,z3,z4,z145]),(0,[z7,z45,z1,z3,z16,z46])],[(0,[z7,z754,z1,z3,z4,z5]),(0,[z7,z1,z3,z4,z5,z755]),(0,[z7,z1,z3,z295,z15,z6]),(0,[z7,z1,z4,z756,z5,z6]),(0,[z7,z1,z3,z757,z5,z6])],[(0,[z7,z1,z3,z5,z6,z758]),(0,[z7,z1,z183,z4,z5,z172]),(0,[z7,z759,z3,z4,z5,z6]),(0,[z127,z375,z1,z3,z4,z5]),(0,[z7,z3,z4,z5,z760,z155])],[(0,[z7,z80,z91,z1,z3,z4]),(0,[z7,z1,z761,z3,z4,z5]),(0,[z7,z1,z3,z4,z5,z762]),(0,[z384,z1,z71,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z763]),(0,[z7,z1,z764,z3,z4,z5]),(0,[z7,z1,z4,z72,z5,z128]),(0,[z7,z1,z3,z4,z5,z765]),(0,[z7,z1,z11,z89,z4,z145]),(0,[z7,z320,z49,z3,z4,z6]),(0,[z7,z1,z3,z27,z25,z5]),(0,[z7,z1,z3,z4,z5,z766])],[(0,[z440,z7,z1,z11,z4,z5]),(0,[z7,z411,z3,z4,z5,z192]),(0,[z10,z1,z3,z767,z5,z6]),(0,[z7,z1,z23,z3,z280,z4]),(0,[z7,z1,z3,z4,z5,z768]),(0,[z7,z1,z23,z3,z4,z93])],[(0,[z7,z209,z1,z3,z4,z6]),(0,[z7,z1,z11,z4,z5,z261]),(0,[z7,z1,z23,z60,z4,z5])],[(0,[z7,z178,z3,z4,z5,z336]),(0,[z7,z1,z49,z4,z52,z226]),(0,[z7,z1,z11,z501,z4,z5])]],
   [[(0,[z7,z1,z23,z3,z291,z5]),(0,[z7,z1,z514,z72,z5,z6]),(0,[z7,z1,z3,z4,z148,z105]),(0,[z84,z7,z14,z3,z4,z5])],[(0,[z7,z1,z3,z4,z769,z6]),(0,[z7,z1,z4,z5,z261,z559]),(0,[z7,z1,z3,z4,z5,z770]),(0,[z7,z1,z771,z3,z4,z5])],[(0,[z7,z1,z11,z495,z4,z5]),(0,[z7,z1,z11,z4,z222,z5])],[(0,[z7,z1,z772,z4,z611,z5]),(0,[z7,z57,z4,z319,z58,z6]),(0,[z7,z1,z3,z4,z296,z105])],[(0,[z7,z1,z23,z3,z4,z5]),(0,[z7,z1,z3,z4,z773,z6]),(0,[z7,z1,z734,z3,z4,z5])],[(0,[z7,z774,z1,z3,z4,z6]),(0,[z7,z1,z3,z4,z775,z6]),(0,[z7,z1,z383,z4,z52,z6]),(0,[z7,z1,z594,z214,z5,z6])],[(0,[z7,z1,z3,z5,z776,z6]),(0,[z7,z1,z3,z4,z5,z777]),(0,[z7,z1,z11,z3,z4,z778])],[]],
   [[(0,[z7,z1,z779,z3,z4,z5]),(0,[z7,z1,z780,z3,z4,z5]),(0,[z7,z1,z3,z4,z6,z781])],[(0,[z7,z1,z782,z4,z5,z6]),(0,[z7,z91,z1,z3,z4,z5]),(0,[z7,z1,z783,z3,z4,z5]),(0,[z87,z7,z612,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z784]),(0,[z7,z1,z4,z5,z6,z785]),(0,[z7,z1,z3,z4,z786,z6]),(0,[z7,z1,z11,z3,z4,z787]),(0,[z7,z1,z23,z383,z4,z5])],[(0,[z7,z788,z1,z3,z5,z6]),(0,[z7,z789,z3,z4,z5,z6]),(0,[z131,z1,z11,z71,z4,z5]),(0,[z7,z1,z89,z293,z5,z6]),(0,[z7,z1,z3,z4,z5,z790]),(0,[z7,z1,z791,z3,z4,z5]),(0,[z7,z3,z4,z233,z5,z319]),(0,[z7,z1,z4,z792,z5,z6])],[(0,[z7,z793,z3,z4,z5,z6]),(0,[z7,z3,z4,z39,z794,z6]),(0,[z7,z1,z3,z4,z441,z95]),(0,[z7,z1,z23,z125,z4,z5]),(0,[z7,z1,z3,z4,z165,z105])],[(0,[z7,z1,z3,z4,z795,z6]),(0,[z7,z796,z1,z3,z4,z6]),(0,[z7,z1,z3,z4,z5,z797]),(0,[z7,z3,z4,z798,z5,z6])],[(0,[z7,z377,z20,z3,z5,z6]),(0,[z7,z1,z3,z4,z5,z559]),(0,[z7,z799,z1,z3,z4,z6]),(0,[z136,z7,z1,z11,z4,z5]),(0,[z7,z800,z3,z4,z5,z6]),(0,[z1,z3,z4,z801,z5,z6]),(0,[z7,z1,z802,z3,z4,z5]),(0,[z1,z3,z4,z5,z803,z6])],[(0,[z7,z1,z3,z4,z5,z804]),(0,[z7,z1,z3,z4,z5,z805]),(0,[z7,z806,z1,z3,z4,z6]),(0,[z7,z1,z3,z4,z807,z5]),(0,[z157,z1,z3,z4,z19,z6]),(0,[z7,z1,z23,z3,z25,z5])],[(0,[z190,z1,z3,z197,z115,z6]),(0,[z168,z1,z3,z4,z5,z100]),(0,[z7,z1,z3,z4,z808,z6]),(0,[z7,z88,z1,z23,z72,z5]),(0,[z7,z1,z3,z214,z5,z128]),(0,[z7,z320,z11,z3,z4,z5]),(0,[z7,z320,z3,z4,z6,z105]),(1,[z7,z1,z3,z809,z6]),(0,[z7,z385,z1,z3,z5,z110])]],
   [[(0,[z161,z7,z91,z1,z4,z5]),(0,[z7,z810,z1,z3,z5,z6]),(0,[z7,z1,z3,z4,z5,z811]),(0,[z7,z1,z3,z4,z5,z812]),(0,[z7,z1,z3,z4,z5,z813]),(0,[z7,z1,z3,z4,z5,z814]),(0,[z7,z1,z815,z4,z5,z6]),(0,[z7,z1,z816,z4,z5,z6]),(0,[z7,z20,z3,z13,z5,z82])],[(0,[z161,z7,z209,z1,z4,z6]),(0,[z7,z209,z215,z1,z3,z6]),(0,[z7,z1,z3,z817,z5,z6]),(0,[z7,z1,z3,z4,z5,z818]),(0,[z819,z1,z3,z4,z5,z6]),(0,[z7,z31,z3,z4,z36,z6])],[(0,[z7,z1,z3,z5,z820,z6]),(0,[z7,z821,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z822]),(0,[z10,z1,z11,z3,z210,z5]),(0,[z7,z3,z4,z5,z794,z6]),(0,[z7,z88,z1,z213,z72,z5]),(0,[z252,z7,z1,z11,z4,z5])],[(0,[z7,z1,z3,z4,z145,z12]),(0,[z7,z31,z23,z3,z4,z229]),(0,[z7,z1,z3,z4,z5,z823]),(0,[z7,z1,z23,z3,z4,z167]),(0,[z7,z1,z3,z25,z5,z6]),(0,[z7,z1,z3,z5,z128,z110])],[(0,[z7,z1,z824,z4,z5,z6]),(0,[z7,z63,z191,z4,z5,z6]),(0,[z7,z1,z89,z4,z5,z133]),(0,[z7,z1,z11,z3,z4,z825]),(0,[z7,z1,z493,z3,z4,z145]),(0,[z7,z1,z3,z5,z809,z6])],[(0,[z7,z1,z3,z826,z5,z6]),(0,[z0,z80,z2,z3,z4,z6]),(0,[z190,z1,z23,z3,z197,z5]),(0,[z7,z1,z827,z3,z4,z5]),(0,[z7,z1,z11,z4,z5,z445]),(0,[z7,z1,z23,z89,z156,z5]),(0,[z7,z1,z3,z4,z5,z828]),(0,[z7,z1,z23,z11,z4,z145])],[(0,[z7,z1,z3,z4,z5,z829]),(0,[z7,z217,z1,z11,z3,z5]),(0,[z7,z1,z3,z516,z5,z110]),(0,[z7,z88,z1,z303,z72,z5]),(0,[z7,z1,z11,z3,z4,z830])],[(0,[z7,z63,z23,z3,z4,z5]),(0,[z7,z64,z1,z11,z3,z4])]],
   [[(0,[z54,z1,z263,z4,z5,z6]),(0,[z1,z3,z4,z801,z19,z6]),(0,[z7,z1,z49,z4,z52,z6]),(0,[z7,z1,z23,z3,z4,z241]),(0,[z7,z1,z3,z61,z4,z105]),(0,[z7,z1,z3,z4,z781,z105])],[(0,[z137,z150,z1,z3,z4,z6]),(0,[z7,z1,z3,z4,z5,z831]),(0,[z7,z1,z303,z3,z4,z5]),(0,[z7,z1,z11,z3,z4,z832])],[(0,[z7,z1,z3,z4,z833,z6]),(0,[z51,z217,z1,z3,z19,z6]),(0,[z7,z1,z326,z4,z5,z26]),(0,[z7,z1,z3,z834,z5,z6]),(0,[z7,z64,z1,z363,z3,z4]),(0,[z7,z1,z11,z353,z4,z5]),(0,[z7,z1,z11,z42,z4,z5]),(0,[z7,z1,z4,z5,z835,z6])],[(0,[z7,z1,z3,z4,z836,z6]),(0,[z7,z1,z23,z326,z4,z5]),(0,[z7,z3,z4,z5,z837,z6])],[(0,[z7,z377,z63,z3,z5,z6]),(0,[z7,z91,z215,z1,z3,z5]),(0,[z838,z7,z1,z3,z4,z5]),(0,[z7,z38,z4,z341,z5,z6]),(0,[z7,z1,z4,z839,z5,z6])],[(0,[z7,z1,z840,z3,z4,z5]),(0,[z7,z1,z191,z4,z115,z6]),(0,[z7,z1,z3,z4,z5,z82]),(0,[z7,z1,z11,z204,z4,z5]),(0,[z7,z841,z11,z3,z4,z5])],[(0,[z7,z1,z3,z4,z5,z842]),(0,[z7,z1,z3,z4,z843,z6]),(0,[z7,z844,z11,z3,z4,z5]),(0,[z7,z1,z3,z5,z6,z845])],[(0,[z7,z1,z4,z846,z5,z6]),(0,[z137,z1,z11,z3,z4,z18])]],
   [[(0,[z7,z320,z3,z4,z5,z6])],[(0,[z131,z1,z11,z297,z4,z5]),(0,[z290,z1,z493,z3,z4,z5]),(0,[z7,z1,z11,z4,z41,z5])],[(0,[z7,z1,z3,z4,z5,z847]),(0,[z7,z1,z3,z4,z5,z848]),(0,[z7,z849,z3,z4,z5,z6]),(0,[z50,z7,z1,z11,z4,z5]),(0,[z7,z1,z850,z3,z4,z5]),(0,[z575,z1,z3,z4,z18,z6]),(0,[z1,z3,z4,z5,z851,z6]),(0,[z7,z1,z3,z4,z5,z852]),(0,[z7,z1,z23,z594,z4,z5]),(0,[z7,z1,z3,z27,z41,z5])],[(0,[z51,z1,z3,z291,z19,z6]),(0,[z7,z217,z1,z3,z5,z853]),(0,[z7,z1,z3,z4,z808,z133]),(0,[z7,z1,z3,z4,z854,z6]),(0,[z7,z32,z3,z461,z4,z6]),(0,[z7,z1,z303,z3,z25,z5]),(0,[z7,z57,z1,z4,z855,z6]),(0,[z7,z1,z856,z3,z4,z5])],[(0,[z7,z1,z857,z3,z4,z5]),(0,[z7,z1,z3,z4,z5,z858]),(0,[z7,z1,z3,z4,z115,z6]),(0,[z7,z217,z1,z23,z3,z5]),(0,[z7,z1,z23,z3,z4,z289]),(0,[z7,z859,z1,z3,z5,z6]),(0,[z7,z1,z3,z164,z5,z26]),(0,[z7,z23,z3,z4,z5,z319])],[(0,[z7,z196,z1,z3,z4,z860]),(0,[z7,z3,z4,z5,z6,z861]),(0,[z7,z1,z4,z5,z862,z6]),(0,[z7,z1,z89,z156,z5,z128])],[(0,[z0,z2,z23,z3,z4,z5]),(0,[z7,z1,z3,z4,z863,z6]),(0,[z7,z1,z864,z4,z5,z6]),(0,[z7,z1,z865,z4,z5,z6]),(0,[z7,z20,z3,z866,z5,z6]),(0,[z7,z207,z1,z3,z4,z145]),(0,[z7,z1,z3,z867,z4,z5]),(0,[z7,z1,z221,z3,z4,z296]),(0,[z7,z1,z3,z4,z95,z781])],[(0,[z7,z1,z11,z4,z5,z490]),(0,[z7,z1,z11,z4,z5,z559]),(0,[z7,z1,z191,z4,z146,z6]),(0,[z1,z3,z4,z767,z5,z6]),(0,[z7,z207,z706,z3,z4,z5]),(0,[z7,z1,z11,z3,z4,z93]),(0,[z384,z7,z1,z11,z4,z5])]],
   [[(0,[z7,z80,z1,z3,z4,z6]),(0,[z7,z1,z4,z5,z6,z868]),(0,[z131,z1,z720,z4,z5,z6]),(0,[z7,z1,z3,z4,z869,z5]),(0,[z7,z178,z3,z4,z5,z443]),(0,[z7,z1,z49,z4,z855,z6]),(0,[z7,z9,z1,z3,z4,z145]),(0,[z7,z1,z23,z4,z5,z835]),(0,[z157,z7,z45,z1,z3,z6])],[(0,[z7,z1,z3,z870,z4,z5]),(0,[z7,z1,z3,z871,z5,z6]),(0,[z7,z1,z3,z27,z5,z845])],[(0,[z7,z1,z872,z4,z5,z6]),(0,[z7,z1,z594,z72,z5,z6])],[(0,[z7,z215,z1,z11,z3,z5]),(0,[z7,z1,z3,z4,z873,z6])],[(0,[z24,z874,z3,z4,z5,z6]),(0,[z7,z1,z11,z666,z4,z5]),(0,[z131,z1,z297,z4,z5,z6]),(0,[z7,z421,z1,z11,z4,z5]),(0,[z7,z1,z875,z3,z4,z5])],[(0,[z7,z1,z876,z3,z4,z5]),(0,[z7,z1,z3,z877,z5,z6]),(0,[z7,z1,z3,z4,z878,z6]),(0,[z7,z1,z3,z4,z5,z879]),(0,[z7,z1,z880,z4,z5,z6]),(0,[z7,z207,z14,z3,z4,z5]),(0,[z7,z1,z11,z72,z5,z110])],[(0,[z7,z377,z1,z23,z3,z5]),(0,[z7,z1,z881,z4,z5,z6]),(0,[z7,z841,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z146,z6]),(0,[z7,z1,z3,z4,z5,z882])],[(0,[z7,z1,z117,z4,z5,z883]),(0,[z7,z1,z3,z4,z5,z884]),(0,[z7,z1,z204,z4,z289,z6])]],
   [[(0,[z7,z1,z3,z4,z5,z885]),(0,[z7,z178,z1,z3,z4,z370]),(0,[z7,z1,z89,z214,z5,z6]),(0,[z7,z1,z3,z4,z5,z886])],[(0,[z7,z1,z11,z270,z4,z5]),(0,[z7,z1,z11,z3,z4,z887]),(0,[z7,z1,z11,z3,z888,z5]),(0,[z7,z1,z11,z214,z5,z310])],[(0,[z161,z7,z80,z1,z4,z6]),(0,[z54,z1,z720,z4,z5,z6]),(0,[z7,z411,z11,z3,z4,z5]),(0,[z87,z7,z363,z66,z4,z5]),(0,[z7,z1,z3,z4,z6,z370])],[(0,[z7,z1,z3,z15,z146,z6]),(0,[z7,z1,z11,z3,z4,z115]),(0,[z7,z1,z23,z3,z37,z4]),(0,[z7,z1,z3,z4,z889,z6]),(0,[z7,z1,z3,z4,z5,z890]),(0,[z7,z1,z11,z3,z4,z891])],[(0,[z7,z1,z3,z892,z5,z6]),(0,[z7,z1,z783,z191,z4,z5]),(0,[z51,z1,z3,z4,z19,z171]),(0,[z7,z1,z3,z4,z5,z893]),(0,[z7,z1,z3,z4,z167,z6]),(0,[z7,z32,z3,z4,z335,z6]),(0,[z7,z57,z1,z4,z233,z58]),(0,[z258,z7,z1,z3,z4,z140])],[(0,[z7,z1,z220,z4,z72,z5]),(0,[z7,z1,z191,z4,z5,z192]),(0,[z7,z1,z894,z3,z4,z5])],[(0,[z7,z196,z1,z3,z4,z895]),(0,[z7,z3,z13,z866,z5,z6])],[(0,[z0,z377,z2,z3,z5,z6]),(0,[z7,z1,z896,z4,z5,z6]),(0,[z7,z1,z23,z3,z4,z146]),(0,[z7,z1,z3,z4,z801,z6]),(0,[z127,z7,z1,z326,z4,z5]),(0,[z290,z1,z3,z4,z5,z100]),(0,[z7,z1,z4,z897,z5,z6]),(0,[z7,z20,z3,z13,z5,z225]),(0,[z589,z7,z1,z11,z4,z5]),(0,[z7,z1,z23,z4,z5,z111]),(0,[z7,z1,z3,z4,z5,z898])]],
   [[(0,[z7,z1,z183,z4,z5,z6]),(0,[z7,z1,z220,z3,z4,z5]),(0,[z87,z7,z64,z3,z4,z6]),(0,[z7,z1,z3,z518,z5,z26])],[(0,[z7,z1,z3,z899,z5,z6]),(0,[z7,z215,z1,z23,z3,z5]),(0,[z7,z1,z900,z3,z4,z5]),(0,[z7,z1,z4,z72,z5,z133]),(0,[z7,z1,z3,z4,z787,z6]),(0,[z901,z1,z11,z3,z4,z5]),(0,[z7,z1,z3,z4,z241,z145]),(0,[z7,z1,z3,z4,z145,z110]),(0,[z7,z1,z3,z257,z15,z6])],[(0,[z7,z902,z1,z4,z5,z6]),(0,[z7,z1,z3,z4,z189,z95]),(0,[z7,z1,z635,z72,z5,z6])],[(0,[z1,z874,z3,z4,z5,z6]),(0,[z7,z80,z215,z1,z3,z6]),(0,[z7,z1,z3,z4,z5,z903]),(0,[z7,z45,z1,z3,z146,z6]),(0,[z7,z1,z3,z904,z4,z6]),(0,[z7,z1,z3,z25,z5,z100]),(0,[z7,z38,z158,z4,z5,z6]),(0,[z7,z1,z3,z280,z4,z6])],[(0,[z7,z1,z89,z156,z5,z251]),(0,[z7,z1,z297,z3,z25,z5]),(0,[z7,z1,z3,z25,z5,z105]),(0,[z7,z1,z4,z5,z835,z310])],[(0,[z7,z1,z3,z4,z6,z905]),(0,[z1,z3,z4,z18,z801,z6]),(0,[z7,z1,z4,z906,z5,z6]),(0,[z7,z1,z326,z4,z5,z110]),(0,[z7,z31,z3,z4,z482,z6])],[(0,[z161,z7,z215,z1,z5,z6])],[(0,[z24,z86,z3,z4,z5,z6]),(0,[z7,z1,z3,z907,z5,z6]),(0,[z7,z1,z3,z908,z5,z6]),(0,[z7,z1,z909,z4,z5,z6])]],
   [[(0,[z7,z910,z1,z3,z5,z6]),(0,[z7,z1,z911,z3,z4,z5]),(0,[z7,z1,z3,z4,z5,z67]),(0,[z7,z1,z538,z4,z5,z121]),(0,[z7,z1,z594,z27,z5,z26])],[(0,[z7,z912,z3,z4,z5,z6]),(0,[z7,z63,z3,z4,z146,z6]),(0,[z7,z1,z3,z913,z4,z6]),(0,[z7,z1,z11,z3,z214,z5]),(0,[z7,z1,z23,z3,z4,z145]),(0,[z7,z1,z11,z4,z5,z169])],[(0,[z0,z215,z2,z3,z5,z6]),(0,[z7,z80,z401,z1,z3,z4]),(0,[z131,z477,z1,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z914]),(0,[z87,z7,z64,z66,z4,z6]),(0,[z7,z1,z4,z611,z5,z82]),(0,[z7,z1,z3,z257,z809,z6])],[(0,[z7,z915,z1,z3,z4,z5]),(0,[z7,z217,z1,z3,z5,z914]),(0,[z7,z320,z3,z4,z233,z5]),(0,[z7,z1,z3,z4,z5,z916])],[(0,[z7,z1,z326,z4,z5,z6]),(0,[z7,z1,z3,z4,z825,z6]),(0,[z7,z917,z1,z3,z4,z5]),(0,[z7,z31,z346,z3,z4,z6]),(0,[z7,z1,z3,z4,z5,z225]),(0,[z7,z1,z3,z4,z5,z918])],[(1,[z7,z872,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z919]),(0,[z7,z1,z920,z4,z5,z6])],[(0,[z7,z1,z3,z4,z921,z6]),(0,[z7,z1,z3,z4,z922,z6]),(0,[z7,z1,z3,z4,z5,z923]),(0,[z7,z1,z11,z27,z72,z5])],[(0,[z7,z1,z924,z3,z4,z5]),(0,[z7,z1,z925,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z926]),(0,[z10,z7,z196,z1,z3,z6]),(0,[z7,z88,z1,z745,z5,z6]),(0,[z7,z1,z927,z3,z4,z5])]],
   [[(0,[z7,z1,z928,z3,z4,z5]),(0,[z7,z1,z23,z183,z4,z5]),(0,[z7,z534,z3,z4,z5,z155]),(0,[z7,z20,z23,z3,z13,z5]),(0,[z7,z382,z1,z11,z4,z5]),(0,[z7,z1,z3,z4,z5,z165]),(0,[z7,z1,z577,z4,z58,z6]),(0,[z7,z1,z929,z3,z4,z5]),(0,[z7,z1,z3,z5,z845,z110])],[(0,[z7,z411,z3,z4,z5,z172]),(0,[z7,z1,z3,z291,z5,z6]),(0,[z7,z1,z930,z3,z4,z5]),(0,[z7,z20,z3,z13,z289,z6]),(0,[z7,z1,z245,z4,z72,z5]),(0,[z7,z1,z3,z4,z241,z6]),(0,[z7,z1,z23,z4,z5,z35])],[(0,[z7,z377,z1,z3,z5,z6]),(0,[z931,z7,z1,z3,z4,z5]),(0,[z7,z1,z4,z5,z932,z6]),(0,[z7,z1,z3,z4,z5,z121])],[(0,[z746,z161,z7,z1,z4,z5]),(0,[z7,z1,z3,z5,z933,z6]),(0,[z7,z63,z183,z4,z5,z6]),(0,[z7,z32,z3,z4,z39,z239])],[(0,[z54,z1,z23,z55,z4,z5]),(0,[z51,z569,z1,z3,z4,z6]),(0,[z7,z1,z3,z934,z5,z6]),(0,[z7,z1,z11,z594,z4,z5]),(0,[z7,z1,z3,z4,z5,z935]),(0,[z7,z9,z438,z3,z4,z5])],[(0,[z54,z7,z1,z4,z5,z133]),(0,[z7,z1,z936,z191,z4,z5]),(0,[z7,z1,z4,z5,z6,z937])],[(0,[z74,z1,z326,z4,z5,z12]),(0,[z7,z1,z3,z938,z5,z6]),(0,[z7,z20,z204,z13,z5,z6]),(0,[z7,z1,z89,z156,z5,z6]),(0,[z7,z1,z3,z245,z4,z5]),(0,[z7,z1,z11,z3,z939,z5]),(0,[z7,z1,z11,z3,z4,z940])],[(0,[z7,z63,z3,z4,z5,z192]),(0,[z7,z1,z4,z941,z5,z6]),(0,[z7,z38,z158,z4,z5,z133]),(0,[z7,z1,z942,z3,z4,z5]),(0,[z7,z320,z57,z3,z4,z6]),(0,[z7,z1,z11,z25,z5,z310])]],
   [[(0,[z7,z1,z3,z4,z5,z943]),(0,[z0,z117,z2,z4,z5,z6]),(0,[z137,z1,z3,z603,z4,z6]),(0,[z7,z1,z214,z72,z5,z6]),(0,[z7,z1,z11,z3,z934,z5])],[(0,[z7,z1,z944,z3,z4,z5]),(0,[z131,z290,z1,z11,z4,z5]),(0,[z7,z1,z945,z4,z5,z6]),(0,[z7,z1,z946,z204,z4,z5]),(0,[z7,z3,z245,z4,z5,z319]),(0,[z7,z1,z3,z4,z5,z845])],[(0,[z7,z209,z1,z117,z4,z6]),(0,[z7,z1,z11,z947,z4,z5]),(0,[z7,z1,z3,z767,z5,z6]),(0,[z7,z1,z3,z4,z5,z948]),(0,[z7,z1,z949,z3,z4,z5]),(0,[z7,z1,z3,z4,z5,z950])],[(0,[z7,z1,z951,z3,z4,z5]),(0,[z51,z1,z23,z3,z4,z19]),(0,[z7,z1,z3,z4,z93,z225]),(0,[z7,z1,z952,z42,z4,z5])],[(0,[z7,z1,z3,z4,z5,z953]),(0,[z7,z1,z3,z4,z5,z954]),(0,[z7,z1,z3,z214,z25,z5])],[(0,[z7,z1,z955,z4,z5,z6]),(0,[z7,z956,z1,z3,z5,z6]),(0,[z7,z1,z957,z204,z4,z5]),(0,[z7,z1,z11,z3,z214,z241]),(0,[z7,z1,z958,z538,z4,z5])],[(0,[z161,z7,z401,z1,z4,z5]),(0,[z7,z1,z3,z4,z959,z5]),(0,[z7,z1,z960,z4,z5,z6]),(0,[z7,z1,z287,z3,z4,z5]),(0,[z7,z1,z961,z4,z5,z6]),(0,[z7,z158,z4,z5,z269,z6]),(0,[z7,z1,z3,z4,z289,z6]),(0,[z7,z1,z4,z52,z855,z6]),(0,[z7,z1,z23,z3,z257,z15])],[(0,[z7,z217,z1,z962,z5,z6])]],
   [[(0,[z161,z7,z1,z4,z5,z6]),(0,[z7,z401,z209,z1,z3,z4]),(0,[z7,z196,z1,z3,z4,z6]),(0,[z7,z488,z1,z3,z4,z105]),(0,[z7,z1,z963,z4,z5,z6]),(0,[z7,z1,z3,z809,z16,z6])],[(0,[z7,z1,z3,z4,z964,z6]),(0,[z7,z1,z11,z191,z4,z5]),(0,[z7,z1,z3,z4,z5,z965]),(0,[z7,z1,z966,z4,z5,z6]),(0,[z7,z32,z11,z3,z4,z39]),(0,[z7,z1,z3,z4,z145,z26])],[(0,[z7,z1,z3,z4,z967,z6]),(0,[z7,z1,z3,z4,z5,z171]),(0,[z7,z1,z3,z4,z5,z968])],[(0,[z7,z1,z3,z4,z891,z6]),(0,[z7,z1,z204,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z969]),(0,[z970,z1,z11,z3,z4,z5])],[(0,[z7,z1,z3,z4,z971,z6]),(0,[z51,z1,z3,z4,z19,z6]),(0,[z7,z31,z1,z3,z4,z171]),(0,[z7,z1,z65,z3,z280,z4]),(0,[z972,z7,z1,z4,z5,z6])],[(0,[z7,z1,z3,z4,z5,z181]),(0,[z7,z91,z1,z117,z4,z5]),(0,[z7,z1,z3,z973,z4,z5]),(0,[z7,z1,z3,z4,z5,z974]),(0,[z7,z1,z975,z4,z5,z6]),(0,[z1,z3,z767,z197,z5,z6]),(0,[z7,z32,z1,z3,z4,z239]),(0,[z7,z32,z3,z4,z6,z443])],[(0,[z7,z1,z3,z4,z976,z6]),(0,[z7,z977,z3,z4,z5,z6]),(0,[z7,z31,z591,z3,z4,z6]),(0,[z7,z1,z978,z3,z4,z5]),(0,[z252,z1,z3,z4,z5,z12]),(0,[z1,z3,z4,z979,z5,z6]),(0,[z7,z30,z11,z3,z21,z5])],[(0,[z7,z1,z3,z4,z5,z980]),(0,[z7,z1,z89,z650,z5,z6]),(0,[z7,z57,z1,z612,z4,z6]),(0,[z7,z1,z3,z4,z5,z981]),(0,[z7,z1,z11,z3,z982,z5]),(0,[z7,z1,z11,z594,z214,z5]),(0,[z7,z1,z11,z538,z4,z5])]],
   [[(0,[z7,z983,z1,z3,z4,z6]),(0,[z7,z1,z984,z4,z5,z6]),(0,[z7,z32,z3,z4,z39,z6]),(0,[z7,z3,z4,z985,z5,z6]),(0,[z7,z45,z1,z3,z16,z121])],[(0,[z54,z1,z55,z4,z5,z559]),(1,[z1,z3,z4,z801,z6]),(0,[z7,z1,z139,z11,z4,z5]),(0,[z7,z1,z3,z4,z25,z145])],[(0,[z7,z1,z986,z3,z4,z5]),(0,[z7,z1,z946,z3,z4,z5]),(0,[z7,z1,z49,z459,z4,z6]),(0,[z399,z7,z1,z11,z4,z5]),(0,[z7,z1,z89,z367,z5,z6]),(0,[z7,z1,z11,z3,z987,z5])],[(0,[z7,z1,z3,z4,z5,z988]),(0,[z7,z1,z65,z3,z4,z5]),(0,[z7,z207,z1,z3,z4,z370])],[(0,[z7,z1,z11,z639,z4,z5]),(0,[z7,z1,z23,z989,z3,z4])],[(0,[z131,z7,z1,z11,z214,z5]),(0,[z7,z1,z936,z3,z4,z5]),(0,[z7,z1,z3,z4,z5,z853]),(0,[z7,z1,z4,z5,z6,z990]),(0,[z252,z1,z508,z3,z4,z5])],[(0,[z7,z1,z3,z4,z5,z991]),(0,[z7,z1,z3,z4,z33,z165])],[(0,[z7,z80,z1,z11,z3,z4]),(0,[z7,z1,z992,z3,z4,z5]),(0,[z7,z1,z361,z72,z5,z6]),(0,[z7,z1,z952,z3,z4,z5]),(0,[z7,z1,z958,z3,z4,z5])]],
   [[(0,[z7,z1,z4,z5,z35,z559]),(0,[z127,z1,z3,z4,z5,z851]),(0,[z7,z64,z1,z23,z3,z4]),(0,[z7,z1,z3,z4,z5,z993]),(0,[z7,z1,z594,z4,z5,z26])],[(0,[z7,z1,z3,z4,z994,z6]),(0,[z7,z1,z3,z4,z995,z6]),(0,[z190,z196,z1,z3,z197,z6]),(0,[z74,z1,z297,z3,z4,z5]),(0,[z7,z64,z158,z3,z4,z6]),(0,[z7,z1,z4,z611,z5,z225]),(0,[z7,z996,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z226]),(0,[z7,z1,z23,z49,z4,z52])],[(0,[z7,z1,z3,z4,z997,z6]),(0,[z131,z1,z71,z4,z5,z6]),(0,[z7,z1,z3,z4,z998,z6]),(0,[z7,z999,z3,z4,z5,z6]),(0,[z7,z1,z11,z3,z280,z4]),(0,[z7,z1,z3,z4,z1000,z5]),(0,[z7,z1,z3,z4,z133,z1001]),(0,[z7,z1,z204,z4,z93,z6]),(0,[z7,z1,z3,z4,z1002,z5]),(0,[z7,z1,z1003,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z1004]),(0,[z7,z1,z180,z11,z4,z5])],[(0,[z7,z1,z3,z4,z5,z1005]),(0,[z7,z1,z3,z4,z5,z1006]),(0,[z7,z1,z3,z4,z33,z702])],[(0,[z131,z54,z1,z11,z4,z5]),(0,[z7,z1,z3,z15,z549,z6]),(0,[z7,z1,z3,z4,z5,z760]),(0,[z7,z1,z3,z888,z5,z6]),(0,[z7,z1,z410,z3,z214,z5]),(0,[z103,z7,z1,z3,z41,z5])],[(0,[z7,z1,z3,z4,z5,z1007]),(0,[z190,z1,z3,z197,z5,z6]),(0,[z7,z1,z11,z3,z291,z5]),(0,[z7,z1,z326,z4,z5,z105]),(0,[z1008,z7,z1,z3,z4,z6]),(0,[z7,z1,z3,z4,z5,z239])],[(0,[z7,z1,z3,z4,z1009,z6]),(0,[z7,z1,z3,z4,z5,z1010]),(0,[z7,z1,z3,z987,z5,z6]),(0,[z7,z1,z1011,z4,z5,z6]),(0,[z7,z1,z11,z4,z72,z5]),(0,[z7,z1,z49,z4,z557,z6]),(0,[z7,z1,z3,z4,z855,z6])],[(0,[z7,z20,z3,z691,z5,z6]),(0,[z54,z7,z1,z11,z214,z5]),(0,[z7,z64,z1,z65,z3,z4]),(0,[z7,z31,z1,z3,z4,z239]),(0,[z7,z32,z3,z4,z39,z118]),(0,[z7,z1,z297,z3,z4,z145])]],
   [[(0,[z0,z401,z2,z3,z4,z5]),(0,[z7,z1,z3,z4,z1012,z6]),(0,[z7,z1,z11,z344,z4,z5])],[(0,[z7,z1,z11,z3,z4,z5]),(0,[z7,z1,z3,z4,z5,z883]),(0,[z190,z411,z3,z197,z5,z6])],[(0,[z7,z1,z3,z4,z5,z1013]),(0,[z7,z377,z91,z1,z3,z5]),(0,[z7,z844,z3,z4,z5,z6]),(0,[z7,z1,z48,z11,z4,z5]),(0,[z7,z1,z3,z4,z241,z105])],[(0,[z7,z377,z209,z1,z3,z6]),(0,[z7,z1,z3,z1014,z5,z6]),(0,[z7,z3,z4,z1015,z5,z6]),(0,[z7,z1016,z1,z3,z4,z6]),(0,[z190,z1,z3,z197,z5,z172]),(0,[z7,z1,z1017,z3,z4,z5]),(0,[z1018,z7,z1,z3,z5,z6]),(0,[z7,z1,z4,z745,z5,z6]),(0,[z7,z1,z1019,z4,z5,z6]),(0,[z7,z1,z3,z27,z5,z26])],[(0,[z7,z1,z3,z5,z6,z1020]),(0,[z7,z1,z1021,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z1022]),(0,[z7,z179,z3,z4,z5,z155])],[],[(0,[z7,z158,z872,z4,z5,z6]),(0,[z7,z1,z3,z425,z16,z6]),(0,[z7,z1,z3,z5,z26,z845]),(0,[z7,z342,z1,z3,z4,z105])],[(0,[z7,z1023,z3,z4,z5,z6]),(0,[z7,z1,z3,z5,z6,z1024]),(0,[z7,z1,z11,z612,z4,z5]),(0,[z7,z57,z1,z11,z4,z58])]],
   [[(0,[z7,z1,z1025,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z1026])],[(0,[z7,z1,z894,z183,z4,z5]),(0,[z7,z38,z23,z158,z4,z5]),(0,[z7,z1,z1027,z3,z4,z5]),(0,[z7,z1,z3,z214,z241,z6])],[(0,[z7,z1,z1028,z3,z4,z5]),(0,[z7,z1,z11,z4,z616,z5]),(0,[z7,z63,z3,z4,z115,z6]),(0,[z7,z1,z3,z4,z1029,z6]),(0,[z7,z1,z3,z4,z33,z95])],[(0,[z7,z1,z1030,z4,z5,z6]),(0,[z7,z1,z11,z519,z4,z5]),(0,[z7,z30,z3,z21,z5,z6]),(0,[z7,z1,z4,z611,z289,z6]),(0,[z7,z1,z11,z3,z25,z5]),(0,[z7,z1,z3,z4,z5,z835])],[(0,[z7,z80,z1,z117,z4,z6]),(1,[z1,z3,z767,z5,z6]),(0,[z51,z166,z1,z3,z4,z6]),(0,[z7,z1031,z3,z4,z5,z6])],[(0,[z7,z1,z1032,z3,z4,z5]),(0,[z7,z1,z3,z4,z5,z1033]),(0,[z51,z1,z11,z3,z4,z19]),(0,[z7,z1,z3,z4,z5,z851]),(0,[z7,z1,z3,z4,z1034,z6]),(0,[z7,z1,z3,z4,z5,z1035]),(0,[z7,z1,z3,z1036,z5,z6])],[(0,[z24,z86,z23,z3,z4,z5]),(0,[z7,z1,z3,z1037,z5,z6]),(0,[z7,z1,z3,z556,z4,z105]),(0,[z7,z1,z23,z626,z4,z5]),(0,[z7,z3,z872,z4,z5,z6]),(0,[z7,z1,z1038,z4,z5,z6]),(0,[z7,z1,z23,z3,z4,z370]),(0,[z7,z1,z3,z4,z5,z1039]),(0,[z7,z1,z11,z3,z214,z145])],[(0,[z7,z1,z3,z4,z5,z1040]),(0,[z7,z411,z191,z4,z5,z6]),(0,[z137,z1,z3,z4,z18,z6]),(0,[z7,z217,z1,z3,z15,z6]),(0,[z7,z1,z3,z4,z5,z1041])]],
   [[(0,[z7,z209,z1,z11,z3,z4]),(0,[z7,z1,z3,z1042,z4,z6]),(0,[z1,z55,z720,z4,z5,z6]),(0,[z7,z1,z3,z1043,z5,z6]),(0,[z74,z1,z4,z5,z261,z12]),(0,[z87,z7,z23,z66,z4,z5]),(0,[z7,z31,z11,z3,z4,z229]),(0,[z7,z178,z3,z4,z5,z78]),(0,[z7,z1,z11,z3,z4,z167]),(0,[z7,z320,z4,z72,z5,z6]),(0,[z7,z320,z57,z4,z58,z6]),(0,[z7,z1,z4,z5,z855,z6]),(0,[z7,z1044,z3,z4,z5,z6])],[(0,[z7,z1,z3,z4,z5,z1045]),(0,[z7,z1,z1046,z3,z4,z5]),(0,[z7,z320,z3,z4,z33,z6])],[(0,[z7,z874,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z142]),(0,[z190,z1,z11,z3,z197,z5]),(0,[z190,z166,z1,z3,z5,z6]),(0,[z7,z1,z772,z3,z4,z5]),(0,[z7,z1,z11,z4,z72,z241]),(0,[z7,z1,z11,z89,z156,z5]),(0,[z7,z1,z657,z11,z4,z5])],[(0,[z7,z1,z117,z4,z5,z6]),(0,[z7,z401,z1,z3,z4,z5]),(0,[z7,z217,z1,z3,z5,z6]),(0,[z7,z1,z3,z4,z12,z370]),(0,[z7,z1,z3,z4,z1047,z6]),(0,[z7,z1,z3,z4,z145,z6])],[(0,[z7,z1,z1048,z3,z4,z5]),(0,[z7,z3,z4,z5,z1049,z6]),(0,[z7,z63,z11,z3,z4,z5]),(0,[z7,z1,z11,z587,z4,z5]),(0,[z7,z20,z3,z13,z93,z6]),(0,[z7,z45,z1,z42,z16,z6])],[(0,[z7,z1,z4,z1050,z611,z5]),(0,[z7,z1,z23,z4,z611,z5]),(0,[z7,z207,z3,z4,z5,z155]),(0,[z7,z1,z3,z4,z5,z1051]),(0,[z7,z1,z11,z3,z4,z241]),(0,[z7,z1,z11,z4,z241,z310]),(0,[z7,z1,z3,z4,z5,z1052]),(0,[z7,z1,z3,z4,z5,z781])],[(0,[z7,z411,z3,z4,z5,z6]),(0,[z131,z7,z1,z4,z5,z133]),(0,[z7,z1,z220,z89,z4,z5]),(0,[z7,z1,z4,z213,z5,z35]),(0,[z7,z1,z1053,z3,z4,z5])],[(0,[z7,z1,z3,z4,z5,z1054]),(1,[z7,z3,z4,z5,z760]),(0,[z7,z1,z3,z4,z809,z6])]],
   [[(0,[z7,z1,z11,z326,z4,z5]),(0,[z7,z1,z11,z4,z526,z5]),(0,[z7,z1,z3,z4,z5,z172]),(0,[z7,z109,z1,z3,z25,z5])],[(0,[z7,z1,z1055,z3,z4,z5]),(0,[z10,z1,z3,z210,z5,z6]),(0,[z7,z1,z1056,z4,z5,z6]),(0,[z7,z1,z89,z245,z4,z5]),(0,[z7,z1,z23,z4,z576,z5])],[(0,[z7,z1,z947,z3,z4,z5]),(0,[z137,z1,z3,z4,z801,z6]),(0,[z7,z1,z1057,z3,z4,z5]),(0,[z7,z1,z4,z576,z5,z6]),(0,[z7,z57,z1,z4,z58,z6])],[(0,[z7,z1058,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z1059,z6]),(0,[z7,z1,z3,z245,z4,z145]),(0,[z7,z1,z594,z4,z5,z110])],[(0,[z7,z1,z3,z1060,z5,z6]),(0,[z7,z1,z3,z4,z1061,z6]),(0,[z190,z228,z1,z3,z5,z6]),(0,[z7,z217,z1,z3,z16,z6]),(0,[z74,z1,z3,z4,z5,z12]),(0,[z7,z1,z3,z4,z1062,z6]),(0,[z7,z1,z3,z4,z5,z1063]),(0,[z7,z1,z3,z15,z809,z6])],[(0,[z7,z32,z1,z3,z4,z171]),(0,[z7,z3,z4,z5,z6,z1064]),(0,[z901,z1,z3,z4,z5,z6]),(0,[z1065,z1,z3,z4,z5,z6]),(0,[z7,z32,z3,z4,z794,z6]),(0,[z7,z1,z1066,z3,z4,z5]),(0,[z7,z1,z11,z3,z732,z5])],[(0,[z7,z1,z3,z1067,z5,z6]),(0,[z7,z209,z1,z23,z3,z4]),(0,[z7,z1,z79,z3,z25,z5])],[(0,[z51,z1,z3,z4,z19,z302]),(0,[z7,z1,z3,z4,z1068,z5]),(0,[z7,z1,z11,z89,z214,z5]),(0,[z7,z1,z11,z3,z25,z241])]],
   [[(0,[z7,z20,z63,z3,z5,z6]),(0,[z7,z1069,z1,z3,z5,z6]),(0,[z7,z1,z3,z4,z5,z1070]),(0,[z7,z1,z4,z1071,z5,z6]),(0,[z7,z1,z3,z4,z33,z145]),(0,[z7,z1,z23,z577,z4,z5])],[(0,[z7,z1,z23,z4,z5,z261]),(0,[z7,z1,z3,z4,z93,z6]),(0,[z7,z1,z11,z3,z4,z289]),(0,[z7,z1,z745,z72,z5,z6])],[(0,[z7,z1,z3,z4,z5,z860]),(0,[z7,z1,z594,z4,z5,z6]),(0,[z7,z1,z3,z4,z1072,z6])],[(0,[z0,z2,z11,z3,z4,z5]),(0,[z7,z32,z542,z3,z4,z6])],[(0,[z7,z1,z3,z1073,z5,z6]),(0,[z7,z1,z3,z1074,z5,z6]),(0,[z7,z377,z80,z1,z3,z6]),(0,[z7,z1,z1075,z3,z4,z5]),(0,[z7,z1076,z1,z3,z4,z6]),(0,[z7,z207,z3,z4,z5,z388]),(0,[z7,z1,z11,z486,z4,z5])],[(0,[z131,z7,z1,z11,z4,z5]),(0,[z10,z527,z1,z3,z5,z6]),(0,[z127,z1,z3,z4,z5,z100]),(0,[z7,z1,z11,z4,z5,z835])],[(0,[z7,z401,z215,z1,z3,z5]),(0,[z7,z1,z3,z4,z1077,z6]),(0,[z7,z1078,z1,z3,z4,z5]),(0,[z7,z1,z3,z4,z1079,z6]),(0,[z7,z1080,z1,z4,z5,z6]),(0,[z7,z1,z4,z729,z72,z5])],[(0,[z7,z1,z183,z4,z115,z6]),(0,[z7,z196,z1,z11,z3,z4]),(0,[z432,z1,z3,z4,z5,z12]),(0,[z7,z1,z3,z4,z5,z1081]),(0,[z7,z1,z3,z4,z5,z1082]),(0,[z7,z1,z3,z25,z241,z6])]],
   [[(0,[z7,z215,z1,z3,z5,z6]),(0,[z7,z1,z3,z4,z5,z1083]),(0,[z7,z1,z3,z1084,z5,z6]),(0,[z7,z1,z3,z4,z1050,z5]),(0,[z7,z31,z409,z3,z4,z6]),(0,[z7,z3,z4,z5,z6,z760]),(0,[z7,z1,z79,z3,z4,z241]),(0,[z7,z1,z3,z4,z5,z1085]),(0,[z7,z1,z3,z462,z4,z105])],[(0,[z7,z1,z3,z4,z5,z1086]),(0,[z7,z1087,z3,z4,z5,z6]),(0,[z1088,z7,z1,z3,z4,z5]),(0,[z7,z1,z3,z4,z778,z6]),(0,[z7,z1089,z1,z3,z4,z6]),(0,[z7,z1,z3,z475,z5,z110])],[(0,[z7,z1,z3,z4,z1090,z6]),(0,[z7,z1,z3,z866,z5,z6]),(0,[z7,z1,z4,z855,z58,z6])],[(0,[z7,z91,z209,z1,z3,z4]),(0,[z7,z1,z3,z4,z115,z192]),(0,[z7,z1,z49,z4,z52,z165]),(0,[z7,z45,z1,z11,z3,z16])],[(0,[z7,z1,z1091,z4,z5,z6]),(0,[z7,z1,z720,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z1092]),(0,[z7,z1,z3,z4,z6,z1093]),(0,[z7,z1,z3,z4,z100,z370]),(0,[z87,z7,z872,z4,z5,z6]),(0,[z87,z7,z65,z66,z4,z5]),(0,[z7,z1,z3,z4,z5,z1094]),(0,[z7,z1,z3,z4,z5,z128]),(0,[z7,z1,z3,z4,z5,z1095])],[(0,[z131,z1,z23,z71,z4,z5]),(0,[z7,z1,z3,z4,z5,z1096]),(0,[z7,z1,z3,z4,z6,z1097]),(0,[z7,z1,z3,z4,z5,z1098]),(0,[z7,z1,z1099,z3,z4,z5])],[(0,[z931,z161,z7,z1,z4,z5]),(0,[z7,z1,z117,z4,z5,z1100]),(0,[z1101,z1,z3,z4,z5,z6]),(0,[z7,z1,z11,z214,z72,z5]),(0,[z7,z320,z89,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z1102]),(0,[z7,z1,z11,z3,z1103,z5])],[(0,[z54,z7,z1,z11,z4,z5]),(0,[z131,z7,z1,z11,z25,z5]),(0,[z7,z1,z11,z4,z5,z188]),(0,[z7,z30,z3,z866,z5,z6]),(0,[z7,z31,z3,z4,z794,z6]),(0,[z7,z1,z3,z1104,z4,z5]),(0,[z7,z179,z116,z3,z4,z5])]],
   [[(0,[z7,z1105,z1,z3,z4,z6]),(0,[z7,z1,z11,z3,z37,z4]),(0,[z7,z1,z1106,z3,z4,z5]),(0,[z7,z1,z3,z687,z15,z6]),(0,[z7,z1,z3,z4,z940,z6]),(0,[z7,z1107,z1,z3,z4,z6]),(0,[z7,z1,z3,z4,z5,z46])],[(0,[z7,z1,z183,z4,z146,z6]),(0,[z7,z1,z3,z37,z4,z6]),(0,[z1,z3,z210,z767,z5,z6]),(0,[z7,z1,z3,z4,z6,z1108]),(0,[z7,z1,z11,z323,z4,z5]),(0,[z7,z1,z989,z3,z4,z6]),(0,[z7,z1,z3,z4,z259,z95])],[(0,[z7,z1,z3,z1109,z4,z6]),(0,[z7,z1,z3,z4,z5,z1110]),(0,[z7,z1,z326,z4,z5,z155]),(0,[z127,z1,z566,z3,z4,z5]),(0,[z7,z1,z3,z1111,z4,z5]),(0,[z7,z31,z3,z4,z229,z6]),(0,[z7,z1,z3,z4,z213,z5]),(0,[z7,z320,z23,z3,z4,z5]),(0,[z7,z1,z42,z4,z5,z121]),(0,[z7,z1,z3,z4,z1112,z5])],[(0,[z7,z1,z3,z4,z5,z1113]),(0,[z7,z1,z3,z4,z5,z895]),(0,[z7,z1,z3,z25,z5,z12]),(0,[z305,z1,z3,z4,z5,z12]),(0,[z7,z1,z3,z982,z5,z6]),(0,[z7,z236,z1,z4,z58,z6]),(0,[z7,z1,z3,z4,z33,z781])],[(0,[z7,z1,z11,z3,z4,z146]),(0,[z7,z20,z699,z3,z5,z6]),(0,[z7,z1,z11,z276,z4,z5])],[(0,[z7,z1,z1114,z3,z4,z5]),(0,[z7,z1,z3,z4,z146,z192]),(0,[z7,z196,z1,z23,z3,z4]),(0,[z10,z1,z23,z3,z210,z5]),(0,[z7,z1,z471,z11,z4,z5]),(0,[z7,z1,z3,z4,z233,z5]),(0,[z7,z1,z3,z4,z1115,z5])],[(0,[z7,z1,z4,z5,z1116,z6])],[(0,[z7,z1,z3,z4,z1117,z5]),(1,[z1,z3,z4,z5,z851]),(0,[z7,z1,z4,z611,z5,z6])]],
   [[(0,[z7,z1,z1118,z4,z5,z6]),(0,[z131,z7,z1,z220,z4,z5]),(0,[z50,z7,z1,z326,z4,z5]),(0,[z7,z1,z11,z3,z4,z873]),(0,[z7,z1,z23,z11,z214,z5])],[(0,[z131,z7,z1,z11,z4,z241]),(0,[z54,z7,z1,z11,z25,z5]),(0,[z190,z1,z191,z197,z5,z6]),(0,[z7,z1,z11,z405,z4,z5]),(0,[z7,z1,z957,z3,z4,z5]),(0,[z7,z1,z11,z4,z5,z68])],[(0,[z7,z1,z3,z4,z5,z1119]),(0,[z7,z1,z3,z25,z5,z95])],[(0,[z7,z1,z3,z4,z5,z1120]),(0,[z7,z1,z3,z4,z145,z100]),(0,[z7,z1,z3,z631,z5,z26]),(0,[z7,z1,z3,z745,z5,z6]),(0,[z7,z1,z11,z4,z72,z145]),(0,[z7,z1,z3,z214,z5,z110])],[(1,[z874,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z1121]),(0,[z7,z1,z1122,z3,z4,z5]),(0,[z54,z7,z1,z947,z4,z5]),(0,[z87,z7,z280,z66,z4,z6]),(0,[z7,z1,z11,z505,z4,z5]),(0,[z7,z1,z3,z4,z794,z6]),(0,[z7,z1,z11,z4,z5,z348])],[(0,[z7,z1,z1123,z3,z4,z5]),(0,[z7,z1,z3,z4,z1124,z6]),(0,[z7,z1,z23,z42,z4,z5])],[(0,[z7,z1,z3,z4,z289,z82]),(0,[z7,z1,z156,z745,z5,z6]),(0,[z7,z1,z11,z3,z4,z145])],[(0,[z0,z161,z2,z4,z5,z6]),(0,[z7,z1,z3,z4,z1125,z6]),(0,[z7,z1,z183,z4,z5,z192]),(0,[z7,z45,z1,z3,z216,z6]),(0,[z970,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z832,z6]),(0,[z7,z3,z4,z39,z327,z6]),(0,[z7,z1,z471,z11,z25,z5]),(1,[z7,z1,z3,z4,z781]),(0,[z7,z1,z3,z61,z4,z781])]],
   [[(0,[z7,z1,z3,z4,z5,z1126])],[(0,[z7,z1,z3,z1127,z5,z6]),(0,[z137,z7,z217,z1,z3,z6]),(0,[z7,z1,z1128,z3,z4,z5]),(0,[z7,z31,z3,z4,z47,z6]),(0,[z7,z1,z3,z4,z5,z1129]),(0,[z7,z1,z1130,z4,z5,z6])],[(0,[z7,z1,z3,z4,z5,z1131]),(0,[z54,z7,z1,z220,z4,z5]),(0,[z137,z1,z23,z3,z4,z18]),(0,[z1,z3,z4,z5,z851,z12])],[(0,[z0,z91,z2,z3,z4,z5]),(0,[z604,z2,z3,z4,z5,z6]),(0,[z7,z1,z4,z1132,z5,z6]),(0,[z54,z7,z1,z11,z4,z241]),(0,[z7,z1,z747,z3,z4,z5]),(0,[z7,z1133,z3,z4,z5,z6]),(0,[z7,z3,z4,z5,z319,z6]),(0,[z7,z1,z204,z4,z5,z82]),(0,[z7,z1,z3,z4,z5,z251]),(0,[z7,z1,z3,z214,z145,z6])],[(0,[z7,z1,z3,z4,z5,z1134]),(0,[z74,z1,z3,z4,z5,z851]),(0,[z7,z1,z3,z4,z5,z1135]),(0,[z87,z7,z418,z4,z5,z6]),(0,[z7,z1,z303,z3,z27,z5])],[(0,[z7,z1,z3,z4,z5,z1136]),(0,[z7,z1,z11,z183,z4,z5]),(0,[z7,z1,z3,z4,z5,z302]),(1,[z7,z3,z866,z5,z6]),(0,[z7,z20,z11,z3,z13,z5]),(0,[z7,z1,z3,z4,z5,z1137]),(0,[z7,z9,z3,z4,z5,z78]),(0,[z7,z1,z11,z3,z757,z5]),(0,[z7,z109,z1,z3,z5,z845])],[(0,[z1,z720,z71,z4,z5,z6]),(0,[z7,z1138,z3,z4,z5,z6]),(0,[z7,z38,z158,z4,z5,z67]),(0,[z7,z3,z4,z866,z5,z6]),(0,[z7,z1,z4,z611,z93,z6]),(0,[z7,z1,z1139,z4,z5,z6])],[(0,[z0,z874,z3,z4,z5,z6]),(0,[z7,z1,z3,z27,z5,z128]),(0,[z7,z3,z4,z5,z1140,z6])]],
   [[(0,[z7,z377,z401,z1,z3,z5]),(0,[z7,z1,z3,z4,z5,z1141]),(0,[z7,z80,z1,z23,z3,z4]),(0,[z7,z20,z3,z13,z5,z6]),(0,[z7,z3,z866,z21,z5,z6]),(0,[z1142,z1,z3,z4,z5,z6]),(0,[z7,z1,z11,z3,z25,z145])],[(0,[z7,z1,z4,z5,z261,z6]),(0,[z54,z1,z11,z55,z4,z5]),(1,[z7,z1,z4,z855,z6]),(0,[z7,z372,z1,z3,z4,z145])],[(0,[z7,z38,z141,z4,z5,z6]),(0,[z7,z1,z3,z4,z1143,z5]),(0,[z7,z1,z11,z3,z1036,z5]),(0,[z7,z1,z23,z361,z4,z5])],[(0,[z7,z1,z1144,z3,z4,z5]),(0,[z7,z1,z538,z4,z5,z6]),(0,[z7,z1,z11,z3,z871,z5]),(0,[z7,z1,z1145,z4,z5,z6])],[(0,[z7,z1,z3,z4,z1146,z6]),(0,[z7,z1,z3,z4,z1147,z6]),(0,[z7,z1148,z1,z3,z4,z5]),(0,[z7,z1,z11,z25,z72,z5]),(0,[z7,z1,z11,z4,z213,z5])],[(0,[z7,z1,z3,z4,z5,z1149]),(0,[z7,z1150,z1,z3,z4,z5]),(0,[z7,z1,z1151,z3,z4,z5]),(0,[z7,z1,z303,z3,z5,z110])],[(0,[z161,z7,z1,z11,z4,z5]),(0,[z7,z1,z191,z4,z5,z6]),(0,[z7,z1152,z3,z4,z5,z6]),(0,[z7,z1,z11,z4,z5,z193]),(0,[z7,z88,z1,z11,z72,z5]),(0,[z7,z1,z89,z4,z145,z6]),(0,[z7,z1,z11,z4,z5,z310])],[(0,[z7,z1,z3,z939,z5,z6]),(0,[z7,z1,z3,z4,z5,z1153]),(0,[z517,z1,z3,z4,z5,z12]),(0,[z7,z1,z11,z89,z4,z5]),(0,[z7,z1,z11,z4,z145,z310])]],
   [[(0,[z7,z1,z4,z5,z1154,z6]),(0,[z7,z178,z1,z3,z25,z5]),(0,[z7,z1155,z1,z3,z4,z6]),(0,[z7,z1,z3,z25,z5,z145]),(0,[z7,z1,z11,z4,z185,z5])],[(0,[z161,z7,z377,z1,z5,z6]),(0,[z7,z1,z3,z4,z1156,z6]),(0,[z7,z1157,z3,z4,z5,z6]),(0,[z7,z1,z23,z642,z4,z5]),(0,[z7,z1,z1158,z3,z4,z5]),(0,[z7,z1,z3,z4,z6,z1159])],[(0,[z0,z2,z3,z4,z5,z181]),(0,[z7,z1,z3,z4,z1160,z6]),(0,[z7,z1,z1161,z4,z5,z6]),(0,[z7,z1162,z3,z4,z5,z6]),(0,[z7,z1,z1163,z3,z4,z5]),(0,[z7,z1,z3,z4,z887,z6])],[(0,[z190,z63,z3,z197,z5,z6]),(0,[z7,z1164,z3,z4,z5,z6]),(0,[z51,z1,z3,z4,z801,z6]),(0,[z7,z1,z11,z3,z4,z1012]),(0,[z7,z1,z11,z3,z257,z15])],[(0,[z7,z1,z191,z4,z5,z172]),(0,[z7,z1,z3,z257,z272,z6]),(0,[z7,z1,z23,z4,z5,z659]),(0,[z7,z1,z3,z245,z4,z105]),(0,[z380,z7,z271,z3,z4,z5]),(0,[z7,z1,z471,z3,z475,z5])],[(0,[z7,z1,z3,z4,z5,z6]),(0,[z7,z411,z23,z3,z4,z5]),(0,[z7,z1,z11,z3,z4,z786])],[(1,[z1,z720,z4,z5,z6]),(0,[z7,z30,z63,z3,z5,z6]),(0,[z7,z1,z23,z3,z4,z115]),(0,[z74,z7,z1,z326,z4,z5]),(0,[z7,z1,z3,z4,z1165,z5]),(0,[z7,z1,z1166,z4,z5,z6]),(0,[z7,z1,z4,z213,z576,z5]),(0,[z84,z7,z1,z3,z25,z5]),(1,[z7,z1,z4,z5,z835])],[(0,[z7,z1,z1167,z4,z5,z6]),(1,[z7,z3,z4,z794,z6]),(0,[z331,z1,z297,z3,z4,z5])]],
   [[(0,[z620,z86,z3,z4,z5,z6]),(0,[z7,z57,z1,z23,z4,z58]),(0,[z7,z1,z11,z3,z4,z1156])],[(0,[z7,z1,z3,z4,z5,z1168]),(0,[z7,z1,z1169,z4,z5,z6]),(0,[z190,z1,z3,z767,z5,z6]),(0,[z7,z1,z4,z1170,z5,z6]),(0,[z7,z1,z11,z89,z25,z5]),(0,[z7,z507,z1,z3,z25,z5]),(0,[z7,z1,z11,z524,z4,z5]),(0,[z7,z45,z1,z538,z16,z6])],[(0,[z7,z368,z1,z72,z5,z6]),(0,[z7,z1,z3,z1171,z4,z6]),(0,[z7,z1,z11,z3,z1043,z5])],[(0,[z7,z1,z4,z1172,z5,z6]),(0,[z7,z1,z3,z4,z5,z1173]),(0,[z7,z1174,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z1175]),(0,[z7,z1,z3,z214,z5,z26]),(0,[z7,z1,z1176,z3,z4,z5]),(0,[z7,z1,z1177,z4,z5,z6])],[(0,[z7,z1,z3,z4,z5,z1178]),(0,[z161,z7,z1,z23,z4,z5]),(0,[z87,z7,z324,z4,z5,z6]),(0,[z7,z1,z3,z5,z6,z1179]),(0,[z1,z3,z4,z5,z100,z851]),(0,[z7,z1,z1180,z3,z4,z5]),(0,[z7,z1,z3,z4,z830,z6]),(0,[z7,z1,z3,z4,z241,z165]),(0,[z7,z1,z11,z4,z5,z247]),(0,[z7,z1,z856,z42,z4,z5])],[(0,[z7,z1181,z1,z4,z5,z6]),(0,[z7,z1,z3,z4,z1182,z6]),(0,[z7,z668,z1,z11,z4,z5]),(0,[z7,z1183,z1,z3,z4,z6])],[(0,[z7,z1,z1184,z4,z5,z6]),(0,[z373,z7,z45,z1,z3,z6]),(0,[z7,z207,z3,z4,z5,z760]),(0,[z7,z1,z3,z1185,z4,z5])],[(0,[z7,z1,z3,z4,z5,z1186]),(0,[z7,z104,z1,z72,z5,z6]),(0,[z7,z1,z23,z4,z448,z5])]],
   [[(0,[z7,z1,z3,z4,z5,z53]),(0,[z190,z7,z196,z1,z3,z6]),(0,[z7,z1,z3,z4,z6,z1187]),(0,[z74,z402,z1,z3,z4,z5]),(0,[z7,z1,z326,z4,z5,z78]),(0,[z7,z1,z11,z224,z4,z5]),(0,[z7,z1,z1188,z3,z4,z5]),(0,[z50,z1,z566,z3,z4,z5])],[(0,[z7,z1,z1189,z3,z4,z5]),(0,[z7,z377,z3,z21,z5,z6]),(0,[z7,z1,z3,z4,z1190,z5]),(0,[z131,z1,z220,z71,z4,z5]),(0,[z7,z1,z3,z4,z5,z1191]),(0,[z7,z11,z3,z4,z5,z319]),(0,[z7,z1,z3,z25,z145,z6])],[(0,[z7,z1,z3,z4,z5,z1192]),(0,[z623,z7,z1,z11,z4,z5]),(0,[z131,z7,z1,z11,z4,z145])],[(0,[z7,z1,z962,z4,z5,z6]),(0,[z307,z1,z3,z4,z5,z100]),(0,[z7,z1,z3,z4,z1193,z6]),(0,[z7,z1,z11,z89,z4,z241]),(0,[z7,z1,z11,z627,z4,z5])],[(0,[z7,z1194,z3,z4,z5,z6]),(0,[z7,z1,z1195,z3,z4,z5]),(0,[z7,z1,z3,z4,z5,z118]),(0,[z7,z1,z3,z4,z1196,z5]),(0,[z7,z1,z23,z3,z214,z5])],[(0,[z7,z1,z1197,z3,z4,z5]),(0,[z7,z1,z3,z4,z289,z225])],[(0,[z54,z1,z55,z4,z5,z6]),(0,[z54,z1,z55,z4,z5,z142]),(0,[z7,z1,z3,z1103,z5,z6]),(0,[z190,z1,z3,z197,z146,z6]),(0,[z7,z1,z3,z4,z5,z1198]),(0,[z7,z1,z1199,z4,z5,z6]),(0,[z7,z3,z4,z5,z78,z760]),(0,[z7,z3,z4,z5,z6,z1200]),(0,[z7,z1,z11,z49,z4,z52]),(0,[z7,z1,z4,z5,z35,z835])],[(0,[z7,z401,z1,z117,z4,z5]),(0,[z7,z1,z3,z4,z5,z1201]),(0,[z7,z1,z3,z4,z1202,z6]),(0,[z7,z1,z3,z4,z5,z1203]),(0,[z7,z1,z3,z4,z5,z1204]),(0,[z7,z3,z4,z794,z229,z6]),(0,[z7,z1,z3,z4,z729,z5]),(0,[z7,z1,z89,z4,z5,z128]),(0,[z7,z45,z1,z3,z809,z6])]],
   [[(0,[z7,z1,z3,z1205,z5,z6]),(0,[z7,z63,z3,z4,z5,z6]),(0,[z7,z1,z1206,z3,z4,z5]),(0,[z7,z64,z1,z3,z4,z6]),(0,[z7,z1,z1207,z4,z5,z6]),(0,[z7,z1,z23,z56,z4,z5]),(0,[z7,z1,z23,z11,z4,z5]),(0,[z7,z1,z11,z4,z5,z457])],[(0,[z7,z217,z1,z1208,z5,z6]),(0,[z7,z1,z3,z4,z5,z133]),(0,[z7,z872,z66,z4,z5,z6]),(0,[z7,z1,z3,z4,z1209,z6]),(0,[z7,z1,z3,z4,z5,z1210]),(0,[z7,z1,z410,z3,z4,z145]),(0,[z7,z1,z538,z4,z5,z46]),(1,[z7,z1,z3,z5,z845])],[(0,[z7,z1211,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z1212]),(0,[z7,z1,z3,z4,z6,z1001]),(0,[z7,z1,z204,z4,z5,z225]),(0,[z7,z1,z42,z4,z5,z6])],[(0,[z7,z1,z3,z1213,z4,z6]),(0,[z7,z1,z3,z4,z5,z1214]),(0,[z10,z1,z3,z674,z5,z6]),(0,[z7,z1,z326,z4,z5,z95]),(0,[z87,z7,z66,z4,z5,z6]),(0,[z7,z45,z1,z3,z16,z6])],[(0,[z54,z7,z1,z11,z4,z145]),(0,[z399,z1,z55,z4,z5,z6])],[(0,[z7,z377,z1,z11,z3,z5]),(0,[z7,z207,z3,z4,z5,z28]),(0,[z7,z57,z1,z245,z4,z58])],[(0,[z7,z1,z3,z1215,z5,z6]),(0,[z7,z63,z3,z4,z5,z172]),(0,[z7,z178,z3,z4,z5,z760])],[(0,[z7,z1216,z3,z4,z5,z6]),(0,[z7,z38,z872,z4,z5,z6]),(0,[z7,z1,z3,z61,z4,z145]),(0,[z7,z109,z1,z3,z5,z110])]],
   [[(0,[z7,z1,z3,z4,z1217,z6]),(0,[z874,z2,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z1100]),(0,[z190,z1,z183,z197,z5,z6]),(0,[z277,z1,z3,z4,z5,z100]),(0,[z7,z1,z594,z156,z5,z6]),(0,[z7,z1,z3,z4,z241,z95])],[(0,[z7,z377,z1,z117,z5,z6]),(0,[z7,z1,z3,z4,z5,z1218]),(0,[z7,z1,z493,z3,z25,z5])],[(0,[z7,z1,z3,z4,z5,z1219]),(0,[z7,z1,z1220,z4,z5,z6]),(0,[z7,z1,z3,z1221,z5,z6]),(0,[z7,z1,z3,z4,z5,z1222]),(0,[z7,z178,z3,z4,z78,z370]),(0,[z7,z1,z23,z11,z25,z5])],[(0,[z7,z1,z1223,z4,z5,z6]),(0,[z7,z1,z4,z72,z145,z6]),(0,[z7,z1,z27,z576,z5,z26])],[(0,[z190,z1,z3,z197,z5,z192]),(0,[z7,z1,z1224,z4,z5,z6]),(0,[z7,z1,z4,z1225,z5,z6]),(0,[z7,z1,z1226,z4,z5,z6])],[(0,[z86,z874,z3,z4,z5,z6]),(0,[z7,z411,z3,z4,z115,z6]),(0,[z7,z1,z1208,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z1227]),(0,[z7,z1,z3,z245,z4,z33]),(0,[z7,z1,z1228,z4,z5,z6])],[(0,[z7,z38,z11,z158,z4,z5]),(0,[z7,z178,z271,z3,z4,z5]),(0,[z7,z1,z89,z745,z5,z6]),(0,[z7,z1,z3,z4,z5,z1229]),(0,[z7,z1089,z1,z23,z3,z4])],[(0,[z0,z2,z3,z4,z5,z6]),(0,[z54,z1,z4,z5,z605,z6]),(0,[z7,z1,z3,z4,z1230,z6]),(0,[z7,z1,z3,z4,z115,z172]),(0,[z7,z1,z1231,z3,z4,z5]),(0,[z7,z607,z1,z3,z5,z110])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 525) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 525).take 514) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1039).take 213) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1252)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [525, 514, 213] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 104).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 104).take 100).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 204).take 52).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [104, 100, 52] = true :=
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

end PEqualNP.Outside.L_meta_93623

theorem PEqualNP.Outside.L_meta_93623 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241888 * 2 ^ 32 + 4004031104) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241888 * 2 ^ 32 + 4004031104) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_93623.solve