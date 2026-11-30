import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83301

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
  Nat.testBit (3903367304 * 2 ^ 32 + 3901261960) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x4000053a7541d555#64 ++ 0xffbf0fffffc3ffff#64 : BitVec 128),
   (0x800272850a9c2aaa#64 ++ 0xdbfff3870ffc3fff#64 : BitVec 128),
   (0x1521b8d9b32ecccc#64 ++ 0x34dbfcf9f33fcccc#64 : BitVec 128),
   (0x0c97df01dc3770f0#64 ++ 0x26ebff01fc3ff0f0#64 : BitVec 128),
   (0x038defee003bbf00#64 ++ 0x38f3fffe003fff00#64 : BitVec 128),
   (0x007efff7efc00000#64 ++ 0x3f02ffffffc00000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [12, 11]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [6, 14]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x028cefe600113300 0x3822fffe00003300

def z1 : W := mkw 0x03ffffffeffbbf00 0x3ff3ffffffffff00

def z2 : W := mkw 0x0c97df01dc3770f0 0x26ebff01fc3ff0f0

def z3 : W := mkw 0x1521b8d9b32ecccc 0x34dbfcf9f33fcccc

def z4 : W := mkw 0x4000053a7541d555 0xffbf0fffffc3ffff

def z5 : W := mkw 0x800272850a9c2aaa 0xdbfff3870ffc3fff

def z6 : W := mkw 0x0020b8d1a3000000 0x3402fcf9f3000000

def z7 : W := mkw 0x838fefee08bbbf22 0xfbf7fffe0cffff33

def z8 : W := mkw 0x0000053265400000 0x3f020fffffc00000

def z9 : W := mkw 0x038dadea002b9d00 0x30d3fcf8003fcc00

def z10 : W := mkw 0x038defee003bbf00 0x38f3fffe003fff00

def z11 : W := mkw 0x807efff7efdc2aaa 0xfffffffffffc3fff

def z12 : W := mkw 0xc002728d1a9dffff 0xdbfff3870fffffff

def z13 : W := mkw 0x15010008102ecccc 0x00d90000003fcccc

def z14 : W := mkw 0x8c97df01deb770fa 0xe7efff01fffff0ff

def z15 : W := mkw 0x0c95cf00d4337050 0x24e3ff00f03ff000

def z16 : W := mkw 0x00003099330ccccc 0x34dbfcf9f33fcccc

def z17 : W := mkw 0x400000081001d555 0xc0bd00000003ffff

def z18 : W := mkw 0x000067ae0019bf00 0x38f3fffe003fff00

def z19 : W := mkw 0x007efff7efc00000 0x3f02ffffffc00000

def z20 : W := mkw 0x000cefe600182a00 0x38f3fffe003c3f00

def z21 : W := mkw 0x047ffff7ffe640c0 0x3fcbffffffffc0c0

def z22 : W := mkw 0x0c819801902750d0 0x24cbfc01f03fc0c0

def z23 : W := mkw 0x410020fa21488d05 0xd91400fe03c00f0f

def z24 : W := mkw 0x000ceff665400000 0x3f02ffffffc00000

def z25 : W := mkw 0x14201011b30440cc 0x04080001f30000cc

def z26 : W := mkw 0x0cfffff7efe20000 0x3f02ffffffc00000

def z27 : W := mkw 0x0101a8ea002a8d00 0x38d3fcfe003fcf00

def z28 : W := mkw 0x0c121001dc0440f0 0x06080001fc0000f0

def z29 : W := mkw 0x14219811b32640cc 0x24cbfc01f33fc0cc

def z30 : W := mkw 0x0101a8c8002a8c00 0x30d3fcf8003fcc00

def z31 : W := mkw 0x04019801902640c0 0x24cbfc01f03fc0c0

def z32 : W := mkw 0x8103facd0abeaeaa 0xfbffffff0fffffff

def z33 : W := mkw 0x028c472600113300 0x0820030600003300

def z34 : W := mkw 0x0101eacc003aae00 0x38f3fffe003fff00

def z35 : W := mkw 0x9523faddbbbeeeee 0x34dbfcf9f33fcccc

def z36 : W := mkw 0x038dcf6a0033b500 0x20e3ff78003ff000

def z37 : W := mkw 0x0c958d00d4235050 0x24000c00f003c000

def z38 : W := mkw 0x8000208402880a0a 0xd914008603c00f0f

def z39 : W := mkw 0x0000628c0018ae00 0x38f3fffe003fff00

def z40 : W := mkw 0x0c97df01dc3770f0 0xffffff87ffffffff

def z41 : W := mkw 0x1521b8d9b32ecccc 0x2440fc78f03fc000

def z42 : W := mkw 0x4000003a3141d555 0xd9bd00fe03c3ffff

def z43 : W := mkw 0x0c959d01d43770f0 0x24ebfc01f03ff0f0

def z44 : W := mkw 0x005eefe64cc00000 0x3b02fffe0cc00000

def z45 : W := mkw 0x000025b667c00000 0x3f020fffffc00000

def z46 : W := mkw 0x116020d823c88c0c 0x111000f803c00c0c

def z47 : W := mkw 0x0085cf0000333000 0x20e3ff00003ff000

def z48 : W := mkw 0x007c8d72e5400000 0x24000c78f0000000

def z49 : W := mkw 0x08de47224c513030 0x022003000c003030

def z50 : W := mkw 0x001effe7cc000000 0x3e02fffffc000000

def z51 : W := mkw 0x8101a8cc02aa8e0a 0xf9d7fcfe03ffcf0f

def z52 : W := mkw 0x007eeff6efc00000 0x3f000ffeffc00000

def z53 : W := mkw 0x0121b8d9a32a8c00 0x34d3fcf9f33fcc00

def z54 : W := mkw 0x0000208000080800 0x10d3f080003c0c00

def z55 : W := mkw 0x8c97df01dcb770f2 0xe7efff01fcfff0f3

def z56 : W := mkw 0x04019d01902750c0 0x24ebff01f03ff0c0

def z57 : W := mkw 0x0101a8cc002a8e00 0x38d3fcfe003fcf00

def z58 : W := mkw 0x438defee447bbf11 0xfbf7fffe0cffff33

def z59 : W := mkw 0x4c97df23dc7771f1 0xefefff07fcfff3f3

def z60 : W := mkw 0x000000081000c444 0xc0bd00000003ffff

def z61 : W := mkw 0x000000183100c444 0xffbf0fffffc3ffff

def z62 : W := mkw 0x0068b8f7a3c00000 0x3d02fcfff3c00000

def z63 : W := mkw 0x089647004c113030 0x022003000c003030

def z64 : W := mkw 0x00003081020c0888 0xdbfff3870ffc3fff

def z65 : W := mkw 0x512020fa23488d0d 0xd91400fe03c00f0f

def z66 : W := mkw 0x132820fe21088f04 0x181000fe00000f00

def z67 : W := mkw 0x000cefe600000000 0x3802fffe00000000

def z68 : W := mkw 0x9523fac58abe2aaa 0x0040f000003c0000

def z69 : W := mkw 0x005e47264cc00000 0x0b0003060cc00000

def z70 : W := mkw 0x045fdf27dce640c0 0x2fcbff07fcffc0c0

def z71 : W := mkw 0x4085cf081033f555 0xe0ffff00003fffff

def z72 : W := mkw 0x007cadf2e7400000 0x34000cf8f3000000

def z73 : W := mkw 0x800272850a8400aa 0xdb0ef3870fc000ff

def z74 : W := mkw 0x04019d01d42750d0 0x26ebff01fc3ff0f0

def z75 : W := mkw 0x1521faddb33eeecc 0x3cfbfffff33fffcc

def z76 : W := mkw 0x489647224c513131 0x022003000c003030

def z77 : W := mkw 0x00721011efc00000 0x07000001ffc00000

def z78 : W := mkw 0x00fffff7eff33000 0x3fe3fffffffff000

def z79 : W := mkw 0x038c67ee0019bf00 0x183003fe00003f00

def z80 : W := mkw 0x0000000800008400 0x30930cf80003cc00

def z81 : W := mkw 0x4101adfa756bdd55 0xffffffffffffffff

def z82 : W := mkw 0x4000052244411111 0xcb2403060cc03333

def z83 : W := mkw 0x428c473e7551f755 0xffbf0fffffc3ffff

def z84 : W := mkw 0x007e9d73efc00000 0x27000c79ffc00000

def z85 : W := mkw 0x0000053265400000 0x24000c78f0000000

def z86 : W := mkw 0x112020d823088c0c 0x101000f803000c0c

def z87 : W := mkw 0x00fefff7efd13000 0x3f22ffffffc03000

def z88 : W := mkw 0x0897df01cc333030 0x26e3ff01fc3ff030

def z89 : W := mkw 0x9523b8d9bbaeccee 0xf7dffcf9ffffccff

def z90 : W := mkw 0x00003081020c0888 0x10dbf081033c0ccc

def z91 : W := mkw 0x9503728d1abeeeee 0xdbfff3870fffffff

def z92 : W := mkw 0x0000000000000000 0xdbbf03870fc03fff

def z93 : W := mkw 0xc00277bf7fddffff 0xffffffffffffffff

def z94 : W := mkw 0x0c97da01983660e0 0x24cbfc01f03fc0c0

def z95 : W := mkw 0x010020c800088c00 0x101000f800000c00

def z96 : W := mkw 0x04010000102640c0 0x00c90000003fc0c0

def z97 : W := mkw 0x0000052a00019500 0x38b30ffe0003ff00

def z98 : W := mkw 0x428c472644513311 0xcb2403060cc03333

def z99 : W := mkw 0x4e9fdf27dc7773f1 0xefefff07fcfff3f3

def z100 : W := mkw 0x007efad5ab800000 0x2400fc78f0000000

def z101 : W := mkw 0x1c97df01dc3770fc 0x26ebff01fc3ff0fc

def z102 : W := mkw 0x17adbdfbb32fddcc 0x34dbfcf9f33fcccc

def z103 : W := mkw 0x15218858b122c444 0x24000c78f003c000

def z104 : W := mkw 0x8002420408902222 0xcb2403060cc03333

def z105 : W := mkw 0x006820f623c00000 0x190000fe03c00000

def z106 : W := mkw 0x0c810000103770f0 0x00e90000003ff0f0

def z107 : W := mkw 0x0e9fdf23dc3771f0 0x26ebff01fc3ff0f0

def z108 : W := mkw 0x0022fad5ab800000 0x3f02ffffffc00000

def z109 : W := mkw 0x028c67a600193b00 0x18f3f386003c3f00

def z110 : W := mkw 0x008defe600333000 0x38e3fffe003ff000

def z111 : W := mkw 0x428ceff665513311 0xff26ffffffc03333

def z112 : W := mkw 0x000000183100c444 0x349b0cf9f303cccc

def z113 : W := mkw 0x5521bde3c66f1999 0xcb64f3060cfc3333

def z114 : W := mkw 0x4000001075404055 0xc70c0001ffc000ff

def z115 : W := mkw 0x4c12153bfd45d5f5 0xffbf0fffffc3ffff

def z116 : W := mkw 0x1db7ffd9ff3ffcfc 0x36fbfff9ff3ffcfc

def z117 : W := mkw 0x0101a8d8312acc44 0x34dbfcf9f33fcccc

def z118 : W := mkw 0x1521b8c9922eccc8 0x34dbfcf9f03fccc0

def z119 : W := mkw 0x807efff7efdc2aaa 0x3ff3fffffffc3f00

def z120 : W := mkw 0x0036fad1ab000000 0x3402fcf9f3000000

def z121 : W := mkw 0x4000003a21408505 0xd91400fe03c00f0f

def z122 : W := mkw 0x4c97da3ba976a5a5 0xd954f0fe03fc0f0f

def z123 : W := mkw 0x400000183141d555 0xc1bd000003c3ffff

def z124 : W := mkw 0x1523b8d9bb2eccec 0x36dbfcf9ff3fccfc

def z125 : W := mkw 0x107efff7efc0000c 0x3f02ffffffc0000c

def z126 : W := mkw 0x0000001021000000 0x34020cf9f3000000

def z127 : W := mkw 0x002cfff7a3000000 0x3c02fffff3000000

def z128 : W := mkw 0x0072b8d1efc00000 0x3702fcf9ffc00000

def z129 : W := mkw 0x0020b8d5a3800000 0x3d02fcfff3c00000

def z130 : W := mkw 0x03adffffa33bbf00 0x3cf3fffff33fff00

def z131 : W := mkw 0x150100081022c444 0x000000000003c000

def z132 : W := mkw 0x000272850a800000 0x1b02f3870fc00000

def z133 : W := mkw 0x1521a8d8b12acc44 0x34dbfcf9f33fcccc

def z134 : W := mkw 0x0421b8d1b32640c0 0x34cbfcf9f33fc0c0

def z135 : W := mkw 0x00025201081420a0 0xdbfff3870ffc3fff

def z136 : W := mkw 0x157ffff7efee0888 0x3f42fffffffc0000

def z137 : W := mkw 0x04019819b126c4c4 0x34dbfcf9f33fcccc

def z138 : W := mkw 0x15219859b126c4c4 0x24cbfc79f03fc0c0

def z139 : W := mkw 0x038deac4003a2a00 0x0040f000003c0000

def z140 : W := mkw 0x15218850a1220000 0x24000c78f0000000

def z141 : W := mkw 0x038deacc003aae00 0x30d3fcf8003fcc00

def z142 : W := mkw 0x1523faddbbaecccc 0x3fdbffffffffcccc

def z143 : W := mkw 0x0000053265400000 0xffbf0fffffc03fff

def z144 : W := mkw 0x1521a8d8b12acc44 0x34d3fcf8f03fcc00

def z145 : W := mkw 0x489647224c513131 0xcb2403060cc03333

def z146 : W := mkw 0x4c8100081037f5f5 0xc0fd0000003fffff

def z147 : W := mkw 0x807efff7efd02222 0xff26ffffffc03333

def z148 : W := mkw 0x0c85cf00103770f0 0x20ebff00003ff0f0

def z149 : W := mkw 0x80000000001c2aaa 0xc0fd0000003c3fff

def z150 : W := mkw 0x1cb7df01de3770f8 0x26ebff01fc3ff0f0

def z151 : W := mkw 0x807efff7efd02222 0x3f02ffffffc00000

def z152 : W := mkw 0x000257015c1570f0 0x26ebff01fc3ff0f0

def z153 : W := mkw 0x0000a8c000000000 0x3002fcf800000000

def z154 : W := mkw 0x0181a8c8003bbc00 0x30f3fcf8003ffc00

def z155 : W := mkw 0x438d8d7a7563d555 0x24000c78f003c000

def z156 : W := mkw 0x000c472600000000 0x0800030600000000

def z157 : W := mkw 0x430820fe21488f05 0xd91400fe03c00f0f

def z158 : W := mkw 0x1d810008103ffcfc 0x00f90000003ffcfc

def z159 : W := mkw 0x838defee02bbbf0a 0xf9f7fffe03ffff0f

def z160 : W := mkw 0x000ceff621000000 0x3c02fffff3000000

def z161 : W := mkw 0x0cfe5737ffd570f0 0x0f280307ffc030f0

def z162 : W := mkw 0x0403da01983660e0 0x26ebff01fc3ff0f0

def z163 : W := mkw 0x9521b8ddb3aecece 0xfddffcfff3ffcfcf

def z164 : W := mkw 0x007efff7efcc0888 0xfffffffffffc3fff

def z165 : W := mkw 0xc0000008101dffff 0xc0fd0000003fffff

def z166 : W := mkw 0x006825f667c00000 0x3f020fffffc00000

def z167 : W := mkw 0x4072153bffc1d555 0xffbf0fffffc3ffff

def z168 : W := mkw 0x8c721011ffc440fa 0xc70c0001ffc000ff

def z169 : W := mkw 0x438deffe757bff55 0xffffffffffffffff

def z170 : W := mkw 0x000000081000c444 0x009900000003cccc

def z171 : W := mkw 0x0000050054015050 0x26ab0f01fc03f0f0

def z172 : W := mkw 0x4c97df3bfd77f5f5 0xffffffffffffffff

def z173 : W := mkw 0x8cdfdf27dcf772f2 0xefefff07fcfff3f3

def z174 : W := mkw 0x1521b8ddb32ececc 0x3cdbfcfff33fcfcc

def z175 : W := mkw 0x4000052a5441d555 0xcbbd03060cc3ffff

def z176 : W := mkw 0x4000053275415155 0xcf2c0307ffc033ff

def z177 : W := mkw 0x1521b8d1a32e0888 0x3442fcf9f33c0000

def z178 : W := mkw 0x0501b8c9902eccc0 0x34dbfcf9f03fccc0

def z179 : W := mkw 0x55218d7af563d555 0x24000c78f003c000

def z180 : W := mkw 0x00009811a1000000 0x3402fcf9f3000000

def z181 : W := mkw 0x116820fe23c88c0c 0x191000fe03c00c0c

def z182 : W := mkw 0x157fffffffeecccc 0x3fdbffffffffcccc

def z183 : W := mkw 0x1523b8d9bbaecccc 0x37dbfcf9ffffcccc

def z184 : W := mkw 0x400067be7559ff55 0xffffffffffffffff

def z185 : W := mkw 0x15019809902ecccc 0x24dbfc01f03fcccc

def z186 : W := mkw 0x0e9fdf27dc3773f0 0x2eebff07fc3ff3f0

def z187 : W := mkw 0x038defee003bbf00 0x2040fc78003fc000

def z188 : W := mkw 0x0185efc8003bbc00 0x30f3fff8003ffc00

def z189 : W := mkw 0x0020bdf3e7400000 0x3f02ffffffc00000

def z190 : W := mkw 0x0000050044011010 0x022003000c003030

def z191 : W := mkw 0x15010008102fdcdc 0x00f90000003ffcfc

def z192 : W := mkw 0x8c97ff85debf7afa 0xffffff87ffffffff

def z193 : W := mkw 0x1521b8c1822e0888 0x0040f000003c0000

def z194 : W := mkw 0x1521b8d9b32ecccc 0xffffffffffffffff

def z195 : W := mkw 0x038dcf6a003bbf00 0x20f3ff78003fff00

def z196 : W := mkw 0x4020bdf3e7411111 0xff26ffffffc03333

def z197 : W := mkw 0x038167ae003bbf00 0x38f3fffe003fff00

def z198 : W := mkw 0x9523faddbbbeeeee 0xffffffffffffffff

def z199 : W := mkw 0x03810008103bff44 0x00f90000003fffcc

def z200 : W := mkw 0x4000053265411111 0x24000c78f0000000

def z201 : W := mkw 0x00fffff7efe31000 0x3f02ffffffc3c000

def z202 : W := mkw 0x8f9ffac58abe2aaa 0x0040f000003c0000

def z203 : W := mkw 0x800262840a982a2a 0xdb3403860fc03f3f

def z204 : W := mkw 0x0036df51ed000000 0x2602ff79fc000000

def z205 : W := mkw 0x0101a8c8002a8c00 0x2040fc78003fc000

def z206 : W := mkw 0x007edf77efc00000 0x2f000f7fffc00000

def z207 : W := mkw 0x038d8d6a00239500 0x20000c780003c000

def z208 : W := mkw 0x800210010a8400aa 0xc30c00010fc000ff

def z209 : W := mkw 0x0c7efff7ffc440f0 0x3f0affffffc000f0

def z210 : W := mkw 0x4381053a757bff55 0xffff0fffffffffff

def z211 : W := mkw 0x0101adea002b9d00 0x38f3fffe003fff00

def z212 : W := mkw 0x0381628c003bbf00 0x18f3f386003fff00

def z213 : W := mkw 0x03dfefee4cfbbf00 0x3bf3fffe0cffff00

def z214 : W := mkw 0x400000081000c455 0xc09d00000003ccff

def z215 : W := mkw 0x007a30f7efc00000 0x1f0000ffffc00000

def z216 : W := mkw 0x038dcf6e0033b700 0x28e3ff7e003ff300

def z217 : W := mkw 0x0000a8d021000000 0x3402fcf9f3000000

def z218 : W := mkw 0x0381a8c8003bbf00 0x30f3fcf8003fff00

def z219 : W := mkw 0x0016ffc1cc000000 0x3602fff9fc000000

def z220 : W := mkw 0x16ac5737b31573cc 0x0c280307f30033cc

def z221 : W := mkw 0x007cadf6e7c00000 0x3f020fffffc00000

def z222 : W := mkw 0x0e9fdf05dc3772f0 0x26ebff01fc3ff0f0

def z223 : W := mkw 0x0f9fdf41dc3770f0 0x26ebff01fc3ff0f0

def z224 : W := mkw 0x8002420408902222 0x0000000000000000

def z225 : W := mkw 0x03edefee02bbbf00 0x38f3fffe003fff00

def z226 : W := mkw 0x0000001821008404 0x101000f803000c0c

def z227 : W := mkw 0x512025fa7749dd5d 0xffbf0fffffc3ffff

def z228 : W := mkw 0x8000208402880a0a 0xdbbf03870fc03fff

def z229 : W := mkw 0x03f31019effbbf00 0x07f10001ffffff00

def z230 : W := mkw 0x0309a8ee002a8f00 0x38d3fcfe003fcf00

def z231 : W := mkw 0x01010008102acc44 0x00d90000003fcccc

def z232 : W := mkw 0x0000052200011100 0x0820030600003300

def z233 : W := mkw 0x19b667d86f19bc3c 0x123003f80f003c3c

def z234 : W := mkw 0x00721533efc00000 0x3f020fffffc00000

def z235 : W := mkw 0x0f9fffefdc3ffff0 0x3efbfffffc3ffff0

def z236 : W := mkw 0x400000081001d555 0xdbbf03870fc3ffff

def z237 : W := mkw 0x007c9d73e5400000 0x2402fc79f0000000

def z238 : W := mkw 0x13adefee023bbf08 0x38f3fffe003fff00

def z239 : W := mkw 0x54201011b30440dd 0xc40c0001f30000ff

def z240 : W := mkw 0x1521b8d1b32e48cc 0x0448f001f33c00cc

def z241 : W := mkw 0x00000000000c0888 0x00d90000003c0ccc

def z242 : W := mkw 0x4c97da099837f5f5 0xc0fdf000003fffff

def z243 : W := mkw 0x0001980180220000 0x24c3fc01f03fc000

def z244 : W := mkw 0x007efac58a800000 0x0000f00000000000

def z245 : W := mkw 0x00025201081420a0 0x02ebf3010c3c30f0

def z246 : W := mkw 0x4000003a21408505 0x0000007800000000

def z247 : W := mkw 0x030820ee00088f00 0x181000fe00000f00

def z248 : W := mkw 0x838fffef0abfbfaa 0xfbffffff0fffffff

def z249 : W := mkw 0x400000081001d555 0x000000000003c000

def z250 : W := mkw 0x408100081033f555 0xc0fd0000003fffff

def z251 : W := mkw 0x17adffffb33fffcc 0x3cfbfffff33fffcc

def z252 : W := mkw 0x0c97df01983770e0 0x24ebff01f03ff0c0

def z253 : W := mkw 0x007cbdf3e7400000 0x3402fcf9f3000000

def z254 : W := mkw 0x0c95cf00d4337050 0x2440fc00f03fc000

def z255 : W := mkw 0x807efff7efd422a2 0xffeffffffffc33f3

def z256 : W := mkw 0x54201011f74440dd 0x04080001f30000cc

def z257 : W := mkw 0x8016ff85ce9c2aaa 0xffffff87fffc3fff

def z258 : W := mkw 0x04001001900440c0 0x04080001f00000c0

def z259 : W := mkw 0x007a1073efc00000 0x07000079ffc00000

def z260 : W := mkw 0x01010008002a8c00 0x00d10000003fcc00

def z261 : W := mkw 0x0000628400182a00 0x18f3f386003c3f00

def z262 : W := mkw 0x15013089122ecccc 0x10dbf081033fcccc

def z263 : W := mkw 0x4002573b7d55f5f5 0xffffffffffffffff

def z264 : W := mkw 0x00729851efc00000 0x27000c79ffc00000

def z265 : W := mkw 0xc00210117fc440ff 0xc70c0001ffc000ff

def z266 : W := mkw 0x807c8d72e55c2aaa 0xe4fd0c78f03c3fff

def z267 : W := mkw 0x010defee002a8c00 0x38d3fffe003fcc00

def z268 : W := mkw 0x0485df01903770c0 0x24ebff01f03ff0c0

def z269 : W := mkw 0x1521b8d9b32ecccc 0x3cfbfffff33fffcc

def z270 : W := mkw 0x550100081023d555 0x000000000003c000

def z271 : W := mkw 0x43810008103bff55 0xc0fd0000003fffff

def z272 : W := mkw 0x14721011ffc440cc 0x07080001ffc000cc

def z273 : W := mkw 0x0000053a7540c444 0xffbf0fffffc3ffff

def z274 : W := mkw 0x0401880090224040 0x24000c00f003c000

def z275 : W := mkw 0x0c139801dc2640f0 0x26cbfc01fc3fc0f0

def z276 : W := mkw 0x038defee003bbf00 0x3afbffff0c3ffff0

def z277 : W := mkw 0x0cd7df01dcf770f0 0x27ebff01fcfff0f0

def z278 : W := mkw 0x178100081023d544 0x000000000003c000

def z279 : W := mkw 0x807efff7efcc0a8a 0xffdffffffffc0fcf

def z280 : W := mkw 0x1521884080220000 0x0000000000000000

def z281 : W := mkw 0x00001501540550d0 0x26ebff01fc3ff0f0

def z282 : W := mkw 0x002030d1a3000000 0x140000f9f3000000

def z283 : W := mkw 0x1521b8c9922ecccc 0x00d9f000003fcccc

def z284 : W := mkw 0x912020dc23888e0e 0xd91400fe03c00f0f

def z285 : W := mkw 0x0000628400182a00 0xdbfff3870ffc3fff

def z286 : W := mkw 0x0085cf2a0033b500 0x38f3fffe003fff00

def z287 : W := mkw 0x0381eacc003bbf00 0x38f3fffe003fff00

def z288 : W := mkw 0x007efff7efc00000 0x2400fc78f0000000

def z289 : W := mkw 0x0c959801902640c0 0x24cbfc01f03fc0c0

def z290 : W := mkw 0xc00247264cd13333 0xcb2403060cc03333

def z291 : W := mkw 0x03fffff7effa2a00 0x3f42fffffffc0000

def z292 : W := mkw 0x08de47264cd13030 0x0b2003060cc03030

def z293 : W := mkw 0x0bdfefee4cfbbf30 0x3bf3fffe0cffff30

def z294 : W := mkw 0x0417df01dc2640c0 0x26cbff01fc3fc0c0

def z295 : W := mkw 0x8cfffac58abe2aaa 0x0040f000003c0000

def z296 : W := mkw 0x54201011f74440dd 0xc70c0001ffc000ff

def z297 : W := mkw 0x007efff7efc80808 0x3f12ffffffc00c0c

def z298 : W := mkw 0x80025201081c2aaa 0xc2fff3010c3c3fff

def z299 : W := mkw 0x95010008103eeeee 0xc0fd0000003fffff

def z300 : W := mkw 0x0c819801903770f0 0x24ebfc01f03ff0f0

def z301 : W := mkw 0x9783728d1abfffee 0xdbfff3870fffffff

def z302 : W := mkw 0x0016df01cc000000 0x2602ff01fc000000

def z303 : W := mkw 0x8c97df01dc3772f2 0xe6efff01fc3ff3f3

def z304 : W := mkw 0x002c8d72a1000000 0x24000c78f0000000

def z305 : W := mkw 0x0101884800228400 0x20000c780003c000

def z306 : W := mkw 0x800252050a9422aa 0xcb2c03070fc033ff

def z307 : W := mkw 0x0896df01cc113030 0x2622ff01fc003030

def z308 : W := mkw 0x0cfffff7fff770f0 0x3febfffffffff0f0

def z309 : W := mkw 0x005c052244400000 0x0000000000000000

def z310 : W := mkw 0x0101b8c9022e8c88 0x30dbfcf9033fcccc

def z311 : W := mkw 0x08fefff7efd13030 0x3f22ffffffc03030

def z312 : W := mkw 0x002020d023000000 0x34020cf9f3000000

def z313 : W := mkw 0x0c97da01883620a0 0x0040f000003c0000

def z314 : W := mkw 0x0097df01cc333000 0x26e3ff01fc3ff000

def z315 : W := mkw 0x00208850a1000000 0x24000c78f0000000

def z316 : W := mkw 0x800272850a9c2aaa 0xc0fdf000003c3fff

def z317 : W := mkw 0x15010018312ecccc 0x34db0cf9f33fcccc

def z318 : W := mkw 0x15012088102ecccc 0x10dbf080003fcccc

def z319 : W := mkw 0x4000053265411111 0xff260fffffc03333

def z320 : W := mkw 0x407effffffc1d555 0xffbfffffffc3ffff

def z321 : W := mkw 0x800272850a902222 0xdb26f3870fc03333

def z322 : W := mkw 0x0101a8c8002a8c00 0x30dbfcf9033fcccc

def z323 : W := mkw 0x0ce920f633f770f0 0x19e900fe03fff0f0

def z324 : W := mkw 0x0000309123000000 0x3402fcf9f3000000

def z325 : W := mkw 0x0cffdf41dc3770f0 0x26ebff01fc3ff0f0

def z326 : W := mkw 0x0000052244400000 0x0b0003060cc00000

def z327 : W := mkw 0x800230810a8c08aa 0xdbfff3870ffc3fff

def z328 : W := mkw 0x007efff7efc00000 0xffbfffffffc03fff

def z329 : W := mkw 0x17adfacd923fffcc 0x00f9f000003fffcc

def z330 : W := mkw 0x5521bdfbf76fdddd 0xffffffffffffffff

def z331 : W := mkw 0x0085efc000333000 0x30e3fff8003ff000

def z332 : W := mkw 0x0c959d01d42750d0 0x24cbfc01f03fc0c0

def z333 : W := mkw 0x007cbdf3e7400000 0x2400fc78f0000000

def z334 : W := mkw 0x036820fe23c88f00 0x191000fe03c00f00

def z335 : W := mkw 0x078dffef903fffc0 0x3cfbfffff03fffc0

def z336 : W := mkw 0x4c958d3af563d555 0x24000c78f003c000

def z337 : W := mkw 0x038defe6003b3a00 0x38e3fffe003ff000

def z338 : W := mkw 0x0020b8d1a30c0888 0x34dbfcf9f33c0ccc

def z339 : W := mkw 0x116820fa23488c0c 0x101000f803000c0c

def z340 : W := mkw 0x007ffff7efe20000 0x3fc3ffffffffc000

def z341 : W := mkw 0x4000053265400101 0xff060fffffc00303

def z342 : W := mkw 0x838defee02bbbf0a 0x38f3fffe003fff00

def z343 : W := mkw 0x0c97df33ed7620a0 0x3f42fffffffc0000

def z344 : W := mkw 0x0028b8f7a3000000 0x3c02fcfff3000000

def z345 : W := mkw 0x0076df33efc00000 0x3f02ffffffc00000

def z346 : W := mkw 0x007e67f66fc00000 0x1b0003fe0fc00000

def z347 : W := mkw 0x4000053a7541d555 0x24000c78f003c000

def z348 : W := mkw 0x0021b8d1a3220000 0x34c3fcf9f33fc000

def z349 : W := mkw 0x04019801902640c0 0xffffff87ffffffff

def z350 : W := mkw 0x0000053265411010 0x3f220fffffc03030

def z351 : W := mkw 0x806a72c50a9c2aaa 0xdbfff3870ffc3fff

def z352 : W := mkw 0x95010008102ecece 0xc0dd0000003fcfcf

def z353 : W := mkw 0x038defee003bbf00 0xfbffffff0fffffff

def z354 : W := mkw 0x155f472e5ceecccc 0x0bd903060cffcccc

def z355 : W := mkw 0x028c472644513300 0x0b2003060cc03300

def z356 : W := mkw 0x9db7ffddffbffefe 0xffffffffffffffff

def z357 : W := mkw 0x15010008103eecec 0x00f90000003ffcfc

def z358 : W := mkw 0x8c97df01dc3770fa 0xe6efff01fc3ff0ff

def z359 : W := mkw 0x94221011bb8440ee 0xc70c0001ffc000ff

def z360 : W := mkw 0x005edf27ccc00000 0x2f02ff07fcc00000

def z361 : W := mkw 0x4c97472a5c77f5f5 0xcbfd03060cffffff

def z362 : W := mkw 0x8403fa859abe6aea 0xffffff87ffffffff

def z363 : W := mkw 0x007820f6e7c00000 0x1d0000fef3c00000

def z364 : W := mkw 0x8022fad5ab9c2aaa 0xfffffffffffc3fff

def z365 : W := mkw 0x1db58d58f523d454 0x24000c78f003c000

def z366 : W := mkw 0x1573b8d9bbaecccc 0x34dbfcf9f33fcccc

def z367 : W := mkw 0x1569b8ddb3aecccc 0x34dbfcf9f33fcccc

def z368 : W := mkw 0x800272850a880a0a 0xdb16f3870fc00f0f

def z369 : W := mkw 0x000000081000c444 0x109b00810303cccc

def z370 : W := mkw 0x017fffffefea8c00 0x3fd3ffffffffcc00

def z371 : W := mkw 0x02de47264cd13300 0x0b2003060cc03300

def z372 : W := mkw 0x0000308102000000 0x1002f08103000000

def z373 : W := mkw 0x038defee003bbf00 0x20e3ff78003ff000

def z374 : W := mkw 0x038d472e003bbf00 0x08f10306003fff00

def z375 : W := mkw 0x116820dc23888c0c 0x101000f803000c0c

def z376 : W := mkw 0x007cbdf3e74c0888 0x34dbfcf9f33c0ccc

def z377 : W := mkw 0x007c8d72e5400000 0x27000c79ffc00000

def z378 : W := mkw 0x157d8d72e5620000 0x24000c78f0000000

def z379 : W := mkw 0x8c95ad84d6ab5a5a 0xfd140c86f3c3cf0f

def z380 : W := mkw 0x17adefee803bbf00 0x38f3fffe003fff00

def z381 : W := mkw 0x400020ba23488d0d 0xd91400fe03c00f0f

def z382 : W := mkw 0x1569b8ffb3eecccc 0x3ddbfcfff3ffcccc

def z383 : W := mkw 0x0c97df01dc3770f0 0x3febff87fffff0f0

def z384 : W := mkw 0x15218858b122c444 0x24c3fc78f03fc000

def z385 : W := mkw 0x0f9fdf6bdc37f5f0 0x26ebff79fc3ff0f0

def z386 : W := mkw 0x0000053265400000 0xff260fffffc03333

def z387 : W := mkw 0x0301a8c8002a8f00 0x30d3fcf8003fcf00

def z388 : W := mkw 0x405e472e5cc1d555 0xcbbd03060cc3ffff

def z389 : W := mkw 0x14201011b10440c4 0x04080001f00000c0

def z390 : W := mkw 0x407efff7efc11111 0xff26ffffffc03333

def z391 : W := mkw 0x80fffff7efff3aaa 0xffffffffffffffff

def z392 : W := mkw 0x438dead4757a6a55 0xc74cf001fffc00ff

def z393 : W := mkw 0x038defee003bbf00 0xfbf7fffe0cffff33

def z394 : W := mkw 0x000277b76fc00000 0x3f02ffffffc00000

def z395 : W := mkw 0x102000102300000c 0x000000000300000c

def z396 : W := mkw 0x000272952b800000 0x3f02ffffffc00000

def z397 : W := mkw 0x5521b8d9b32fdddd 0xf4fffcf9f33fffff

def z398 : W := mkw 0x0897cf005c337070 0x26ebff01fc3ff0f0

def z399 : W := mkw 0x02fffff7eff33300 0x3fe3fffffffff300

def z400 : W := mkw 0x80025205089422a2 0xcbeff3070cfc33f3

def z401 : W := mkw 0x007ecf76edc00000 0x2f000f7efcc00000

def z402 : W := mkw 0x800272850a9c2aaa 0x0040f000003c0000

def z403 : W := mkw 0x0485df01d43770d0 0x26ebff01fc3ff0f0

def z404 : W := mkw 0x5521b8d9b32ecdcd 0xf4dffcf9f33fcfcf

def z405 : W := mkw 0x008defe6003b3a00 0x38f3fffe003fff00

def z406 : W := mkw 0x002025f267400000 0x3f020fffffc00000

def z407 : W := mkw 0x007efff7efc00000 0x2f00ff7efcc00000

def z408 : W := mkw 0x15219851b32640cc 0x04080001f30000cc

def z409 : W := mkw 0x800277b76fdc2aaa 0xfffffffffffc3fff

def z410 : W := mkw 0x0c97da01dc3660f0 0x26cbfc01fc3fc0f0

def z411 : W := mkw 0x8403da0598b662e2 0xefefff07fcfff3f3

def z412 : W := mkw 0x00121533ed400000 0x3f020fffffc00000

def z413 : W := mkw 0x1120b8d9a3088c0c 0x3412fcf9f3000c0c

def z414 : W := mkw 0x0403da01982640c0 0x26cbff01fc3fc0c0

def z415 : W := mkw 0x8000628402982a0a 0xdbfff3870ffc3fff

def z416 : W := mkw 0x00201011a3000000 0x04000001f3000000

def z417 : W := mkw 0x147efff7ffc440cc 0x3f0affffffc000cc

def z418 : W := mkw 0x0036fff3ef400000 0x3f02ffffffc00000

def z419 : W := mkw 0x1521b8d9b12eccc4 0x34dbfcf9f03fccc0

def z420 : W := mkw 0x807efff7efc400aa 0x3f02ffffffc00000

def z421 : W := mkw 0x0c119801d42640d0 0x24cbfc01f03fc0c0

def z422 : W := mkw 0x512025fa67499d1d 0xdb3403fe0fc03f3f

def z423 : W := mkw 0x0b9fefee4c3bbf30 0x3af3fffe0c3fff30

def z424 : W := mkw 0x005edf37edc00000 0x3f02ffffffc00000

def z425 : W := mkw 0x1585cf08103ffccc 0x20fbff00003ffccc

def z426 : W := mkw 0x0f810008103ffff0 0x00f90000003ffff0

def z427 : W := mkw 0x15019809902ecccc 0x00d9f000003fcccc

def z428 : W := mkw 0x007cb8d1a3000000 0x3402fcf9f3000000

def z429 : W := mkw 0x152030d9a30c8c8c 0x101000f803000c0c

def z430 : W := mkw 0x4c97df01dc3771f1 0xe6efff01fc3ff3f3

def z431 : W := mkw 0x57ad8d7af563d555 0x24000c78f003c000

def z432 : W := mkw 0x0401b881922e48c8 0x34dbfc81f33fcccc

def z433 : W := mkw 0x007c8d72e5400000 0xffbf0fffffc03fff

def z434 : W := mkw 0x838f9d6b0aa795aa 0xe30c0c790fc3c0ff

def z435 : W := mkw 0x807efff7efc80a0a 0xff16ffffffc00f0f

def z436 : W := mkw 0x1521b8d9b32acc44 0x34d3fcf9f33fcc00

def z437 : W := mkw 0x08b6ffd1ef113030 0x3622fff9ff003030

def z438 : W := mkw 0x03fdeff6e57a2a00 0x2440fc78f03c0000

def z439 : W := mkw 0x000272810a1c28a8 0xdbfff3870ffc3fff

def z440 : W := mkw 0x0020b8d1a3000000 0x349bfcf9f3000ccc

def z441 : W := mkw 0x1573b8d9ffeecccc 0x37dbfcf9ffffcccc

def z442 : W := mkw 0x1521b8d1b32e48c8 0x34cbfcf9f33fc0c0

def z443 : W := mkw 0x83fffff7effe2aaa 0xfffffffffffc3fff

def z444 : W := mkw 0x007efff7efcc0888 0x3fdbfffffffc0ccc

def z445 : W := mkw 0x838defee003bbf22 0xf8f7fffe003fff33

def z446 : W := mkw 0x0085cf0054337050 0x26ebff01fc3ff0f0

def z447 : W := mkw 0x027efff7efc00300 0x3f02ffffffc00300

def z448 : W := mkw 0x1da1b8d9b33ffcfc 0x34fbfcf9f33ffcfc

def z449 : W := mkw 0x9501208c12aecece 0xd9dd008603ffcfcf

def z450 : W := mkw 0x15218858b12ecccc 0x24d90c78f03fcccc

def z451 : W := mkw 0x028defe600333300 0x38e3fffe003ff300

def z452 : W := mkw 0x807efff7efc400aa 0xff0effffffc000ff

def z453 : W := mkw 0x0a9e47264c113330 0x0a2003060c003330

def z454 : W := mkw 0x0016df23cc000000 0x3e02fffffc000000

def z455 : W := mkw 0x0c000000100440f0 0x00080000000000f0

def z456 : W := mkw 0xc05e47264cd13333 0xcb2403060cc03333

def z457 : W := mkw 0x400000081001d555 0x00a900000003f0f0

def z458 : W := mkw 0xc00020be23c88f0f 0xd91400fe03c00f0f

def z459 : W := mkw 0x17a1b8d9b33fffcc 0x34fbfcf9f33fffcc

def z460 : W := mkw 0x007effe7cec00000 0x0b00f3060cc00000

def z461 : W := mkw 0xc3810008103fffff 0xc0fd0000003fffff

def z462 : W := mkw 0x001effe7ce800000 0x3f02ffffffc00000

def z463 : W := mkw 0x8c97df05deb772fa 0xefefff07fffff3ff

def z464 : W := mkw 0x00148d32e5400000 0x24000c78f0000000

def z465 : W := mkw 0x43dfefee4cfbbf11 0xfbf7fffe0cffff33

def z466 : W := mkw 0x1c201011b30440fc 0x04080001f30000fc

def z467 : W := mkw 0x000257336d5420a0 0x3febfffffffc30f0

def z468 : W := mkw 0x0000adf265400000 0x3f02ffffffc00000

def z469 : W := mkw 0x9521b8d9b33eeeee 0xf4fffcf9f33fffff

def z470 : W := mkw 0x0000208000080800 0xdbfff3870ffc3fff

def z471 : W := mkw 0x0020bdf3e7400000 0x3402fcf9f3000000

def z472 : W := mkw 0x007efff7efc40080 0x3fcbfffffffc00c0

def z473 : W := mkw 0x0101eacc003aae00 0x30d3fcf8003fcc00

def z474 : W := mkw 0x1c321011bb0440ec 0x04080001f30000cc

def z475 : W := mkw 0x80727295efdc2aaa 0xdffff387fffc3fff

def z476 : W := mkw 0x00201533e7400000 0x3f020fffffc00000

def z477 : W := mkw 0x000c8d7265400000 0x3f020fffffc00000

def z478 : W := mkw 0x089647224c513030 0x0b2003060cc03030

def z479 : W := mkw 0x15011009102ecccc 0x00dbf001003fcccc

def z480 : W := mkw 0x0016df33ed400000 0x3f02ffffffc00000

def z481 : W := mkw 0x1521b8d9b32ecccc 0x3442fcf9f33fc000

def z482 : W := mkw 0x912020d823888c0e 0xd11400f803c00c0f

def z483 : W := mkw 0x0c97df01dc3770f0 0x2642ff01fc3fc000

def z484 : W := mkw 0x957ffff7effe2aaa 0x3f42fffffffc0000

def z485 : W := mkw 0x801effe7ce9c2aaa 0xfffffffffffc3fff

def z486 : W := mkw 0x1521a8d8a32a8c0c 0x101000f803000c0c

def z487 : W := mkw 0x1521a8d8b12ecccc 0x34dbfcf8f03fcccc

def z488 : W := mkw 0x00688872a1400000 0x24000c78f0000000

def z489 : W := mkw 0x007efff7efc00000 0x3c02fffef0000000

def z490 : W := mkw 0xc00272bf2bdcafaf 0xdbfff3ff0ffc3fff

def z491 : W := mkw 0x0101eacc002a8c00 0x38d3fffe003fcc00

def z492 : W := mkw 0x008defee0033b500 0x38f3fffe003fff00

def z493 : W := mkw 0x807efff7efd82a2a 0xff36ffffffc03f3f

def z494 : W := mkw 0x03adfad5a33a2a00 0x3442fcf9f33c0000

def z495 : W := mkw 0x112020d83308cc4c 0x349b0cf9f303cccc

def z496 : W := mkw 0x006a77f76fc00000 0x3f02ffffffc00000

def z497 : W := mkw 0x805e47264cd02222 0xcb2403060cc03333

def z498 : W := mkw 0x0000052a00019500 0xfbbf0fff0fc3ffff

def z499 : W := mkw 0x94201011b38440ce 0xc50c0001f3c000cf

def z500 : W := mkw 0x0c97df01dc3770f0 0xe6ffff01fc3fffff

def z501 : W := mkw 0x1729b8ffb32ecfcc 0x3cdbfcfff33fcfcc

def z502 : W := mkw 0x0000100100040080 0x00cbf001003c00c0

def z503 : W := mkw 0x82de47264cd13322 0xcb2403060cc03333

def z504 : W := mkw 0x0309a8cc002a8e00 0x30d3fcf8003fcc00

def z505 : W := mkw 0x15011009122ecccc 0x00d90001033fcccc

def z506 : W := mkw 0x807efff7efd02222 0xffbfffffffc03fff

def z507 : W := mkw 0x04019801902640c0 0x26ebff01fc3ff0f0

def z508 : W := mkw 0x1521a8d8b32acc4c 0x34d3fcf8f33fcc0c

def z509 : W := mkw 0x157dbdfbf76ecccc 0x34dbfcf9f33fcccc

def z510 : W := mkw 0x089647224c113130 0x0a2003060c003330

def z511 : W := mkw 0x00700532e5400000 0x24000c78f0000000

def z512 : W := mkw 0x806a72f72bdc2aaa 0xdbfff3ff0ffc3fff

def z513 : W := mkw 0x0c9747005c3770f0 0x02e903000c3ff0f0

def z514 : W := mkw 0x8e9fdf27dcb773f2 0xefefff07fcfff3f3

def z515 : W := mkw 0x14203099b30ccccc 0x34dbfcf9f33fcccc

def z516 : W := mkw 0xc00000081011f777 0xc0bd00000003ffff

def z517 : W := mkw 0x112030d9230c8c8c 0x10dbf0f9033c0ccc

def z518 : W := mkw 0x8022fff7efdc2aaa 0xfffffffffffc3fff

def z519 : W := mkw 0x0022fff7efc00000 0x3f02ffffffc00000

def z520 : W := mkw 0x0001880000220000 0x20c3fc00003fc000

def z521 : W := mkw 0x007efff7efc00000 0x2602ff79fc000000

def z522 : W := mkw 0x007ecf76edc00000 0x3f020fffffc00000

def z523 : W := mkw 0x1523fad9bb3eecec 0x36fbfff9ff3ffcfc

def z524 : W := mkw 0x916820fe23c88e0e 0xd91400fe03c00f0f

def z525 : W := mkw 0x028dcf2600333300 0x28e3ff06003ff300

def z526 : W := mkw 0x0000001031004044 0x04080001f30000cc

def z527 : W := mkw 0xc00277a74edd3bbb 0xdbfff3870ffc3fff

def z528 : W := mkw 0x0497df01dc3770c0 0x26ebff01fc3ff0c0

def z529 : W := mkw 0x028c67ae0019bf00 0x38f3fffe003fff00

def z530 : W := mkw 0x000035b367400000 0x3f02ffffffc00000

def z531 : W := mkw 0x5521b8fbb36ecdcd 0xfddffcfff3ffcfcf

def z532 : W := mkw 0x0000053a65419500 0xffbf0fffffc3ffff

def z533 : W := mkw 0x0f97df09dc3ffff0 0x26fbff01fc3ffff0

def z534 : W := mkw 0x007e77f7efc00000 0x1f0003ffffc00000

def z535 : W := mkw 0x0c13da01dc3660f0 0x26ebff01fc3ff0f0

def z536 : W := mkw 0x112020c002080808 0x0000000000000000

def z537 : W := mkw 0x4000052254415151 0xefaf0f07fcc3f3f3

def z538 : W := mkw 0x8002628408982a22 0xdbf7f3860cfc3f33

def z539 : W := mkw 0x0401980180260080 0x0040f000003c0000

def z540 : W := mkw 0x117e67fe6fc88c0c 0x1b1003fe0fc00c0c

def z541 : W := mkw 0x4c97df23dc7771f1 0x26ebff01fc3ff0f0

def z542 : W := mkw 0x00209851a3000000 0x24000c79f3000000

def z543 : W := mkw 0x807efac58a9c2aaa 0xdbfff3870ffc3fff

def z544 : W := mkw 0x4c121011fd4440f5 0xc70c0001ffc000ff

def z545 : W := mkw 0x0cfffff7eff620a0 0x3f42fffffffc0000

def z546 : W := mkw 0x0000980180000000 0x2402fc01f0000000

def z547 : W := mkw 0xc07efff7efd13333 0xff26ffffffc03333

def z548 : W := mkw 0x038defee447bbf00 0x3bf3fffe0cffff00

def z549 : W := mkw 0x0403da01983660e0 0x24cbfc01f03fc0c0

def z550 : W := mkw 0x0000052244000000 0x3e020ffffc000000

def z551 : W := mkw 0x007edf77edc00000 0x2f02ff7ffcc00000

def z552 : W := mkw 0x0036ffd1ef000000 0x3602fff9ff000000

def z553 : W := mkw 0x55010008102fdddd 0xc0fd0000003fffff

def z554 : W := mkw 0x0000053275415050 0x3fab0fffffc3f0f0

def z555 : W := mkw 0x4000053a65419515 0xdb3403fe0fc03f3f

def z556 : W := mkw 0x0085efae003bbf00 0x38f3fffe003fff00

def z557 : W := mkw 0x038fefee083bbf20 0x3af3fffe0c3fff30

def z558 : W := mkw 0x0c97df01dc3770f0 0x36fbff81ff3ffcfc

def z559 : W := mkw 0x152120d8332ecccc 0x10d900f8033fcccc

def z560 : W := mkw 0x0c97df01dc3770f0 0x2440fc00f03fc000

def z561 : W := mkw 0x4c121011fd4440f5 0x06080001fc0000f0

def z562 : W := mkw 0x1521b8d9b32ecccc 0x24d9fc78f03fcccc

def z563 : W := mkw 0x94221011bb8440ee 0x04080001f30000cc

def z564 : W := mkw 0x0101adea002a8c00 0x38d3fffe003fcc00

def z565 : W := mkw 0x1521a8d8b32acc4c 0x34100cf8f303cc0c

def z566 : W := mkw 0x0c97df01cc3730b0 0x0260f3000c3c3030

def z567 : W := mkw 0x0401da01903660c0 0x24ebff01f03ff0c0

def z568 : W := mkw 0x0894050044011010 0x0000000000000000

def z569 : W := mkw 0x02fefff7efc11100 0x3f02ffffffc00000

def z570 : W := mkw 0x0c721011ffc440f0 0x07080001ffc000f0

def z571 : W := mkw 0x157db8d9b32ecccc 0x34dbfcf9f33fcccc

def z572 : W := mkw 0x007efff7efc80800 0x3fd3fffffffc0c00

def z573 : W := mkw 0x0016df01dc1570f0 0x26ebff01fc3ff0f0

def z574 : W := mkw 0x02fefff7efd13300 0x3f22ffffffc03300

def z575 : W := mkw 0x007ceff6e5400000 0x3c02fffef0000000

def z576 : W := mkw 0x007277b7efc00000 0x3f02ffffffc00000

def z577 : W := mkw 0x957ffac58abe2aaa 0x0040f000003c0000

def z578 : W := mkw 0xc00277b76fdd3bbb 0xfffffffffffc3fff

def z579 : W := mkw 0x0020bdd1e7000000 0x3602fff9ff000000

def z580 : W := mkw 0x007edf73ed400000 0x2602ff79fc000000

def z581 : W := mkw 0x007cadf6e7c00000 0x3d000cfef3c00000

def z582 : W := mkw 0x17810008103bff44 0x00f10000003fff00

def z583 : W := mkw 0x44019d23d46751d1 0xefefff07fcfff3f3

def z584 : W := mkw 0x007e5737efc00000 0x3f020fffffc00000

def z585 : W := mkw 0x001efff7ed400000 0x3f02ffffffc00000

def z586 : W := mkw 0x17810008103fffcc 0x00f90000003fffcc

def z587 : W := mkw 0x0c83da01983770f0 0x26ebff01fc3ff0f0

def z588 : W := mkw 0x15010008102acc44 0x00d10000003fcc00

def z589 : W := mkw 0x1521b8d9a32e8c8c 0x1050f0f8033c0c0c

def z590 : W := mkw 0x0880000000113030 0x0020000000003030

def z591 : W := mkw 0x00003089120ccccc 0x10dbf081033fcccc

def z592 : W := mkw 0x0001880800228400 0x30d3fcf8003fcc00

def z593 : W := mkw 0x1521b8c9922ecccc 0x10dbf081033fcccc

def z594 : W := mkw 0x1120005821008404 0x0000007800000000

def z595 : W := mkw 0x9523ca5cb9b2e666 0xef240f7efcc3f333

def z596 : W := mkw 0xc00025be77c9df5f 0xffbf0fffffc3ffff

def z597 : W := mkw 0x03810008003bbf00 0x00f10000003fff00

def z598 : W := mkw 0x1501a8c8102ecccc 0x30dbfcf8003fcccc

def z599 : W := mkw 0x0c965701dc1570f0 0x06280301fc0030f0

def z600 : W := mkw 0x007cadf2e5400000 0x3402fcf8f0000000

def z601 : W := mkw 0x007c8d72e5400000 0x3f020fffffc00000

def z602 : W := mkw 0xd503728d1abfffff 0xdbfff3870fffffff

def z603 : W := mkw 0x807efad5ab9c2aaa 0xfffffffffffc3fff

def z604 : W := mkw 0x0000053265400000 0x3c020ffef0000000

def z605 : W := mkw 0x038defee003bbf00 0x3842fffe003fc000

def z606 : W := mkw 0x0101a8c0002a0800 0x0040f000003c0000

def z607 : W := mkw 0x5501052a546fdddd 0xcbfd03060cffffff

def z608 : W := mkw 0x400000183101d555 0xf4bf0cf9f303ffff

def z609 : W := mkw 0x007efff7efc00000 0xff0effffffc000ff

def z610 : W := mkw 0x0020b8d1a3040088 0x340afcf9f30000cc

def z611 : W := mkw 0x007cbdf3e7400000 0x3f02ffffffc00000

def z612 : W := mkw 0x1521a8d8b12acc44 0x2440fc78f03fc000

def z613 : W := mkw 0x040198099026c4c0 0x34dbfcf9f03fccc0

def z614 : W := mkw 0x1db5bdd9f72fdcdc 0x34dbfcf9f33fcccc

def z615 : W := mkw 0x005e47366dc00000 0x3f020fffffc00000

def z616 : W := mkw 0x17adeffeb13bff44 0x3cf3fffef03fff00

def z617 : W := mkw 0x007efad5ab800000 0x3402fcf9f3000000

def z618 : W := mkw 0x000000081000c444 0x000000000003c000

def z619 : W := mkw 0x0085cf3265733000 0x3fe3fffffffff000

def z620 : W := mkw 0x0101b8c9802a8c00 0x34d3fcf9f03fcc00

def z621 : W := mkw 0x4000053265400005 0xff060fffffc0000f

def z622 : W := mkw 0x0f1a30efdc0ccff0 0x1e1800fffc000ff0

def z623 : W := mkw 0x0c939801dc3770f0 0x26ebfc01fc3ff0f0

def z624 : W := mkw 0x0385cf08003bbf00 0x20f3ff00003fff00

def z625 : W := mkw 0x068ddf27903773c0 0x2cebff07f03ff3c0

def z626 : W := mkw 0x00721011efc00000 0x37020cf9ffc00000

def z627 : W := mkw 0x15000008100ccccc 0x0018000000000ccc

def z628 : W := mkw 0xcc121011ffc440ff 0xc70c0001ffc000ff

def z629 : W := mkw 0x112020fa23488c0c 0x191000fe03c00c0c

def z630 : W := mkw 0x1501b8c9902ecccc 0x34dbfcf9f03fcccc

def z631 : W := mkw 0x0c97df23dc3770f0 0x3eebfffffc3ff0f0

def z632 : W := mkw 0x807efff7efd420aa 0xffeffffffffc30ff

def z633 : W := mkw 0x5420153bf745d5dd 0xffbf0fffffc3ffff

def z634 : W := mkw 0x8c97df01deb770fa 0x26ebff01fc3ff0f0

def z635 : W := mkw 0x0000000010004040 0x248b0c01f003c0c0

def z636 : W := mkw 0x08fc8d72e5411010 0x24000c78f0000000

def z637 : W := mkw 0x80025205089422a2 0xdbfff3870ffc3fff

def z638 : W := mkw 0x0101a8d8312acc44 0x34d3fcf8f03fcc00

def z639 : W := mkw 0x012020d823088c00 0x101000f803000c00

def z640 : W := mkw 0x0048053665c00000 0x3f020fffffc00000

def z641 : W := mkw 0x438defee003bbf05 0xf8f7fffe003fff0f

def z642 : W := mkw 0x007efff7efd420a0 0x3febfffffffc30f0

def z643 : W := mkw 0x0cdfdf27dcf770f0 0x2febff07fcfff0f0

def z644 : W := mkw 0x8c97df05dcb772f2 0xefefff07fcfff3f3

def z645 : W := mkw 0x0072b8d1ab800000 0x3402fcf9f3000000

def z646 : W := mkw 0x0101884800228400 0x20c3fc78003fc000

def z647 : W := mkw 0x038defee443bbf00 0x3ef3fffffc3fff00

def z648 : W := mkw 0x80002084029c2aaa 0xd9fd008603fc3fff

def z649 : W := mkw 0x4000472644513311 0xcb2403060cc03333

def z650 : W := mkw 0x17810008103eeecc 0x00d90000003fcccc

def z651 : W := mkw 0x0101adc8002b9c00 0x30f3fff8003ffc00

def z652 : W := mkw 0x1521b8c9822e8c88 0x30d3fcf8003fcc00

def z653 : W := mkw 0x4894053a7541d555 0xffbf0fffffc3ffff

def z654 : W := mkw 0x04819801903770c0 0x24ebfc01f03ff0c0

def z655 : W := mkw 0x0185efea003bbd00 0x38f3fffe003fff00

def z656 : W := mkw 0x400000081015f5f5 0xc0fd0000003fffff

def z657 : W := mkw 0x0000209823088c0c 0x101000f803000c0c

def z658 : W := mkw 0x00fdcf72e5733000 0x24e3ff78f03ff000

def z659 : W := mkw 0x1121a8d8232a8c0c 0x30d3fcf8033fcc0c

def z660 : W := mkw 0x806afaf7abdc2aaa 0xfffffffffffc3fff

def z661 : W := mkw 0x0004cf3265400000 0x3f02ffffffc00000

def z662 : W := mkw 0x007eeff6edc00000 0x3f02fffefcc00000

def z663 : W := mkw 0x94721011ffc440ee 0xc70c0001ffc000ff

def z664 : W := mkw 0x152030d9b30ccccc 0x141800f9f3000ccc

def z665 : W := mkw 0x428000081011f755 0xc0bd00000003ffff

def z666 : W := mkw 0x1d8100081037f4f4 0x00e90000003ff0f0

def z667 : W := mkw 0x04019d01d42750d0 0x24cbfc01f03fc0c0

def z668 : W := mkw 0x0c9fdf63dc3770f0 0x26ebff79fc3ff0f0

def z669 : W := mkw 0x038dadea003bbf00 0x30f3fcf8003fff00

def z670 : W := mkw 0x438deffe757bff55 0x3cf3fffef03fff00

def z671 : W := mkw 0x40003089120ddddd 0xd0fff081033fffff

def z672 : W := mkw 0x0000472a0011b500 0x38f3fffe003fff00

def z673 : W := mkw 0x4c97df01dc3770f5 0xe6efff01fc3ff0ff

def z674 : W := mkw 0x0d810008103ffcf0 0x00f90000003ffcf0

def z675 : W := mkw 0x0c97da01983770f0 0x00e9f000003ff0f0

def z676 : W := mkw 0x0020b8d1a3000000 0x2400fc78f0000000

def z677 : W := mkw 0x007c8850a1000000 0x24000c78f0000000

def z678 : W := mkw 0x0000001021000000 0x3f020fffffc00000

def z679 : W := mkw 0x132820fe23088f0c 0x181000fe03000f0c

def z680 : W := mkw 0x805e47366dd02222 0xffbf0fffffc03fff

def z681 : W := mkw 0x807efff7efc400aa 0xffbfffffffc03fff

def z682 : W := mkw 0x8cfffff7effe2aaa 0x3f42fffffffc0000

def z683 : W := mkw 0x97affac58abe2aaa 0x0040f000003c0000

def z684 : W := mkw 0x04201011b30440c0 0x04080001f30000c0

def z685 : W := mkw 0x1521b8d9b32ecccc 0xf4fffcf9f33fffff

def z686 : W := mkw 0x038dadea002b9d00 0x38f3fffe003fff00

def z687 : W := mkw 0x03fe67fe6fd9bf00 0x1b3003fe0fc03f00

def z688 : W := mkw 0x0417da01982640c0 0x24cbfc01f03fc0c0

def z689 : W := mkw 0x807efff7efd82a0a 0xfff7fffffffc3f0f

def z690 : W := mkw 0x0997efc84c3bbc30 0x32f3fff80c3ffc30

def z691 : W := mkw 0x800efff76fdc2aaa 0xfffffffffffc3fff

def z692 : W := mkw 0x0c97df01cc3620a0 0x2642ff01fc3c0000

def z693 : W := mkw 0x007ccf72e5400000 0x2402ff78f0000000

def z694 : W := mkw 0x15210018332ecccc 0x00d90000033fcccc

def z695 : W := mkw 0x000825f665400000 0x3f020fffffc00000

def z696 : W := mkw 0xc00000081005d5ff 0xc0bd00000003ffff

def z697 : W := mkw 0x0c935201dc3770f0 0x06ebf301fc3ff0f0

def z698 : W := mkw 0x1420b8d1a3040088 0x3402fcf9f3000000

def z699 : W := mkw 0x007ceff6e5400000 0x2400fc78f0000000

def z700 : W := mkw 0x82fefff7efd13322 0xff26ffffffc03333

def z701 : W := mkw 0x038dcf6a0033b500 0x2040fc78003fc000

def z702 : W := mkw 0x0020b8d1a3000000 0xffbfffffffc03fff

def z703 : W := mkw 0x00001001100440c0 0x24cbfc01f03fc0c0

def z704 : W := mkw 0x0020b8d1a3000000 0x3f02ffffffc00000

def z705 : W := mkw 0x0085cf0054337050 0x24e3ff00f03ff000

def z706 : W := mkw 0x038defe6003a2a00 0x3842fffe003c0000

def z707 : W := mkw 0x438defee003bbf11 0xf8f7fffe003fff33

def z708 : W := mkw 0x038d8d6a00239500 0x20c3fc78003fc000

def z709 : W := mkw 0x04019819b126c4c4 0x24cbfc79f03fc0c0

def z710 : W := mkw 0x0020b8c182000000 0x0000f00000000000

def z711 : W := mkw 0x0000050054015050 0xffbf0f87ffc3ffff

def z712 : W := mkw 0x0020b8d1a3080808 0x3412fcf9f3000c0c

def z713 : W := mkw 0x889677854e9d3aba 0xdbfff3870ffc3fff

def z714 : W := mkw 0x0036ffd5ef800000 0x3f02ffffffc00000

def z715 : W := mkw 0x44019d3bf567d5d5 0xffffffffffffffff

def z716 : W := mkw 0x0c97df01dc3660e0 0x26cbff01fc3fc0c0

def z717 : W := mkw 0x405e473e7dc1d555 0xffbf0fffffc3ffff

def z718 : W := mkw 0x0c97df05dcb770f0 0x2febff07fcfff0f0

def z719 : W := mkw 0x04019811b12640c0 0x34cbfcf9f33fc0c0

def z720 : W := mkw 0x178defee103fffcc 0x38fbfffe003fffcc

def z721 : W := mkw 0x030820fe21488f00 0x191000fe03c00f00

def z722 : W := mkw 0xc07efff7efdd3bbb 0xfffffffffffc3fff

def z723 : W := mkw 0x400000183101d555 0xffbf0fffffc3ffff

def z724 : W := mkw 0x0085cf2200333000 0x38e3fffe003ff000

def z725 : W := mkw 0x430825fe7549df55 0xffbf0fffffc3ffff

def z726 : W := mkw 0x02dfdf27ccf33300 0x2fe3ff07fcfff300

def z727 : W := mkw 0x112020dc23088e0c 0x181000fe03000f0c

def z728 : W := mkw 0x039fffefcc3bbf00 0x3ef3fffffc3fff00

def z729 : W := mkw 0x04019801902640c0 0x2440fc00f03fc000

def z730 : W := mkw 0x0000053a65419500 0x3fb30fffffc3ff00

def z731 : W := mkw 0x440100081027d5d5 0xc0fd0000003fffff

def z732 : W := mkw 0x4b9fefee4c7bbf31 0xfbf7fffe0cffff33

def z733 : W := mkw 0x007efff7efd420a0 0xfffffffffffc3fff

def z734 : W := mkw 0x00721033efc00000 0x1f0000ffffc00000

def z735 : W := mkw 0x04019d01d42640c0 0x26cbff01fc3fc0c0

def z736 : W := mkw 0x0c97df01de3770f8 0x26ebff01ff3ff0fc

def z737 : W := mkw 0x038defee003bbf00 0x30d3fcf8003fcc00

def z738 : W := mkw 0x0000003221400000 0x3d020cfff3c00000

def z739 : W := mkw 0x0020b8d1a3040080 0x34cbfcf9f33c00c0

def z740 : W := mkw 0x8002420408902222 0xdbbf03870fc03fff

def z741 : W := mkw 0x48fefff7efd13131 0xff26ffffffc03333

def z742 : W := mkw 0x14701011f74440cc 0x04080001f30000cc

def z743 : W := mkw 0x8c8372851abf7afa 0xdbfff3870fffffff

def z744 : W := mkw 0x957ffff7effe2aaa 0xfffffffffffc3fff

def z745 : W := mkw 0x007efff7efd82a00 0xfffffffffffc3fff

def z746 : W := mkw 0x028dcf2e0033b700 0x38f3fffe003fff00

def z747 : W := mkw 0x0000053265400000 0x3fab0fffffc030f0

def z748 : W := mkw 0x0897cf004c333030 0x22e3ff000c3ff030

def z749 : W := mkw 0x007e9d73efc00000 0x24000c78f0000000

def z750 : W := mkw 0x0401880090224040 0x24c3fc00f03fc000

def z751 : W := mkw 0x836820fe23c88f0a 0xd91400fe03c00f0f

def z752 : W := mkw 0x0c97df01dc3770f0 0x24cbfc01f03fc0c0

def z753 : W := mkw 0x5521b8d9b32eccdd 0xf4dffcf9f33fccff

def z754 : W := mkw 0x889647044c913232 0xcb2403060cc03333

def z755 : W := mkw 0x038defee003aae00 0x38d3fffe003fcc00

def z756 : W := mkw 0x02fccf76e5513300 0x2c200f7ef0003300

def z757 : W := mkw 0x112020d823088c0c 0xd91400fe03c00f0f

def z758 : W := mkw 0x02dc472644513300 0x0820030600003300

def z759 : W := mkw 0x04219851b12640c0 0x24cbfc79f03fc0c0

def z760 : W := mkw 0x0101a8c8022a8c08 0x30d3fcf8033fcc0c

def z761 : W := mkw 0x007efff7efd82a00 0x3ff3fffffffc3f00

def z762 : W := mkw 0x1c321011fd0440f4 0x06080001fc0000f0

def z763 : W := mkw 0x807cadf6e7c80a0a 0xfd140cfef3c00f0f

def z764 : W := mkw 0x42fefff7efd13311 0xff26ffffffc03333

def z765 : W := mkw 0x1521bdfbf76ecccc 0x3fdbffffffffcccc

def z766 : W := mkw 0x83ffffffefffbfaa 0xffffffffffffffff

def z767 : W := mkw 0x889672850a9c2aaa 0xdbfff3870ffc3fff

def z768 : W := mkw 0x007cadf6e7c00000 0x24000c78f0000000

def z769 : W := mkw 0x112020d823088c0c 0xdbbf03ff0fc03fff

def z770 : W := mkw 0x0c97df23dc3771f0 0x2eebff07fc3ff3f0

def z771 : W := mkw 0x1100000800088c0c 0x0010000000000c0c

def z772 : W := mkw 0x15218848902ecccc 0x00d90000003fcccc

def z773 : W := mkw 0x15810008103ffccc 0x00f90000003ffccc

def z774 : W := mkw 0x942272858a9c2aaa 0xdbfff3870ffc3fff

def z775 : W := mkw 0x007cfff7e7400000 0x3c02fffff3000000

def z776 : W := mkw 0x000ceff665400000 0x3c02fffef0000000

def z777 : W := mkw 0x4000052a5441d555 0x000000000003c000

def z778 : W := mkw 0x178d472e103fffcc 0x08f90306003fffcc

def z779 : W := mkw 0x007cbdf7e7c00000 0x3d02fcfff3c00000

def z780 : W := mkw 0x028c472644113310 0x0a2003060c003330

def z781 : W := mkw 0x1120b8d1a3080808 0x3402fcf9f3000000

def z782 : W := mkw 0x4896473a7d51f575 0xffbf0fffffc3ffff

def z783 : W := mkw 0x0300000800088f00 0x0010000000000f00

def z784 : W := mkw 0x932820fe23888f0e 0xd91400fe03c00f0f

def z785 : W := mkw 0x030867ee0019bf00 0x38f3fffe003fff00

def z786 : W := mkw 0x42de47264cd13311 0xcb2403060cc03333

def z787 : W := mkw 0x00208850a1000000 0x34020cf9f3000000

def z788 : W := mkw 0x15013099332ecccc 0x34dbfcf9f33fcccc

def z789 : W := mkw 0x0c97da01dc3770f0 0x06e9f001fc3ff0f0

def z790 : W := mkw 0x0c819d01d43770f0 0x26ebff01fc3ff0f0

def z791 : W := mkw 0x0121a8d8a12a8c00 0x34d3fcf8f03fcc00

def z792 : W := mkw 0x007efad5efc00000 0x3702fcf9ffc00000

def z793 : W := mkw 0x838defee00bbbf02 0xf9f7fffe00ffff03

def z794 : W := mkw 0x15a5ffd9b33ffccc 0x34fbfff9f33ffccc

def z795 : W := mkw 0x007efff7efc11100 0x3f22ffffffc03300

def z796 : W := mkw 0x407efff7efc11111 0x3f02ffffffc00000

def z797 : W := mkw 0x112820fe23088c0c 0x181000fe03000c0c

def z798 : W := mkw 0x1501a8d8312ecccc 0x34dbfcf9f33fcccc

def z799 : W := mkw 0xc06820fe23c88f0f 0xd91400fe03c00f0f

def z800 : W := mkw 0x1521b8d9b32ecccc 0xfddffcfff3ffcfcf

def z801 : W := mkw 0x036820fe21488f00 0x181000fe00000f00

def z802 : W := mkw 0x1c321011ff0440fc 0x06080001ff0000fc

def z803 : W := mkw 0x0070b8d1e7400000 0x3402fcf9f3000000

def z804 : W := mkw 0x0c97da01983660e0 0x2440fc00f03fc000

def z805 : W := mkw 0x1d9747085c3ffcfc 0x02f903000c3ffcfc

def z806 : W := mkw 0x41010008102bdd55 0xc0fd0000003fffff

def z807 : W := mkw 0x41018d7a7563d555 0x24000c78f003c000

def z808 : W := mkw 0x5521bdfbf76fdddd 0x34dbfcf9f33fcccc

def z809 : W := mkw 0x038da8c8002a8c00 0x30d3fcf8003fcc00

def z810 : W := mkw 0x0c97cf00dc337070 0x26e3ff00fc3ff030

def z811 : W := mkw 0x007efff7ab800000 0x3c02fffff3000000

def z812 : W := mkw 0x007efff7efd82a00 0x3f42fffffffc0000

def z813 : W := mkw 0x00fffff7eff22000 0x3f42fffffffc0000

def z814 : W := mkw 0x94225215bb9462ee 0xcf2c0307ffc033ff

def z815 : W := mkw 0xcc97df27dcf773f3 0xefefff07fcfff3f3

def z816 : W := mkw 0x13ac67fe2319bf0c 0x183003fe03003f0c

def z817 : W := mkw 0x0c8357015c3770f0 0x26ebff01fc3ff0f0

def z818 : W := mkw 0xc00210091a85d5ff 0xc3bd00010fc3ffff

def z819 : W := mkw 0x010dadea002a8c00 0x30d3fcf8003fcc00

def z820 : W := mkw 0x80003085028c0a8a 0xd9dff08703fc0fcf

def z821 : W := mkw 0x8068b8f7a3cc0a8a 0xfddffcfff3fc0fcf

def z822 : W := mkw 0x00de47264cd13000 0x0b2003060cc03000

def z823 : W := mkw 0x1d21b8d9b32eccfc 0x34dbfcf9f33fccfc

def z824 : W := mkw 0x0020b8d9b300c444 0x349bfcf9f303cccc

def z825 : W := mkw 0x9d83728d1abffefe 0xdbfff3870fffffff

def z826 : W := mkw 0x0c17df01dc2640f0 0x26cbff01fc3fc0f0

def z827 : W := mkw 0x15219859b12ecccc 0x24dbfc79f03fcccc

def z828 : W := mkw 0x032820fe23088f00 0x181000fe03000f00

def z829 : W := mkw 0x0020b8d1a3080800 0x34d3fcf9f33c0c00

def z830 : W := mkw 0x1503728d1aaecccc 0x1bdbf3870fffcccc

def z831 : W := mkw 0x9521b8d9b32eccee 0xf4dffcf9f33fccff

def z832 : W := mkw 0x8002728d1a9ceeee 0xdbfff3870fffffff

def z833 : W := mkw 0x1d33b8d9bb2eccec 0x34dbfcf9f33fcccc

def z834 : W := mkw 0x0c97df01dc337050 0x26e3ff01fc3ff000

def z835 : W := mkw 0x002020d023000000 0x100000f803000000

def z836 : W := mkw 0x0017df01cc220000 0x26c3ff01fc3fc000

def z837 : W := mkw 0x007edf73ed400000 0x3f02ffffffc00000

def z838 : W := mkw 0x800210113b8440ee 0xc70c0001ffc000ff

def z839 : W := mkw 0x8000628402982a0a 0xd9f7f38603fc3f0f

def z840 : W := mkw 0x4000000044400011 0xc30400000cc00033

def z841 : W := mkw 0x17810008102fddcc 0x00d90000003fcccc

def z842 : W := mkw 0x95010008102eccee 0xc0dd0000003fccff

def z843 : W := mkw 0x4c97df3bfd77f5f5 0x26ebff79fc3ff0f0

def z844 : W := mkw 0x80024204089c2aaa 0xcbfd03060cfc3fff

def z845 : W := mkw 0x0485cf0090337040 0x24e3ff00f03ff000

def z846 : W := mkw 0x1521b8d9b326c4c4 0x34cbfcf9f33fc0c0

def z847 : W := mkw 0x912272c50a9c2aaa 0xdbfff3870ffc3fff

def z848 : W := mkw 0x00201011a3000000 0x34020cf9f3000000

def z849 : W := mkw 0x0421b8d1b32e48c8 0x34dbfcf9f33fcccc

def z850 : W := mkw 0x0c97df23dc7770f0 0x2febff07fcfff0f0

def z851 : W := mkw 0x016820fe23c88c00 0x191000fe03c00c00

def z852 : W := mkw 0x117effffefc88c0c 0x3f12ffffffc00c0c

def z853 : W := mkw 0x000067b665582a00 0x3ff3fffffffc3f00

def z854 : W := mkw 0x17ad8d7ab123d544 0x24000c78f003c000

def z855 : W := mkw 0x17fffff7effe2a88 0x3f42fffffffc0000

def z856 : W := mkw 0x807efff7efdc2aaa 0x3fdbfffffffc0ccc

def z857 : W := mkw 0x0edfdf27dcf773f0 0x2febff07fcfff3f0

def z858 : W := mkw 0x1420b8d1b30440cc 0x340afcf9f30000cc

def z859 : W := mkw 0x007a72f7efc00000 0x1f02f3ffffc00000

def z860 : W := mkw 0x0032b8d1ef000000 0x3602fcf9ff000000

def z861 : W := mkw 0x0405df01902640c0 0x24cbff01f03fc0c0

def z862 : W := mkw 0x80025201081c2aaa 0xdbfff3870ffc3fff

def z863 : W := mkw 0x028c473665513300 0x3f220fffffc03300

def z864 : W := mkw 0x1521b8d1a32e0888 0x2440fc78f03c0000

def z865 : W := mkw 0x0072fad5efc00000 0x3f02ffffffc00000

def z866 : W := mkw 0x807efff7efdc2aaa 0x3f42fffffffc0000

def z867 : W := mkw 0x0097df01dc337050 0x26ebff01fc3ff0f0

def z868 : W := mkw 0x0c139801982640e0 0x24cbfc01f03fc0c0

def z869 : W := mkw 0x838fefee08bbbf22 0x38f3fffe003fff00

def z870 : W := mkw 0x000067b665400000 0x3f02ffffffc00000

def z871 : W := mkw 0x1db7df59fd37f4f4 0x26ebff79fc3ff0f0

def z872 : W := mkw 0x0036ffd1ef1c28a8 0x36fbfff9ff3c3cfc

def z873 : W := mkw 0x112030d9230c8c8c 0x101800f903000ccc

def z874 : W := mkw 0x807efff7efc0000a 0xff06ffffffc0000f

def z875 : W := mkw 0x005c053265400000 0x3f020fffffc00000

def z876 : W := mkw 0xc00277bf7fddffff 0x2440fc78f03fc000

def z877 : W := mkw 0x000272850a800000 0xdbbff3870fc03fff

def z878 : W := mkw 0x007e67f66fc00000 0x3f020fffffc00000

def z879 : W := mkw 0x0521b8d9b32eccc0 0x34dbfcf9f33fccc0

def z880 : W := mkw 0x0085cf0044333000 0x26e3ff01fc3ff000

def z881 : W := mkw 0x147efff7efc40088 0x3f02ffffffc00000

def z882 : W := mkw 0x807a30f7efcc0aaa 0xdf1c00ffffc00fff

def z883 : W := mkw 0x000c473665400000 0x3f020fffffc00000

def z884 : W := mkw 0x407efff7efc00101 0xff06ffffffc00303

def z885 : W := mkw 0x00721533efc00000 0x27000c79ffc00000

def z886 : W := mkw 0x000ceff665582a00 0xfffffffffffc3fff

def z887 : W := mkw 0x007e5737efc00000 0x0f000307ffc00000

def z888 : W := mkw 0x002ceff6a1000000 0x3c02fffef0000000

def z889 : W := mkw 0x800230850a8c0aaa 0xdb1c00870fc00fff

def z890 : W := mkw 0x4c8100081023d555 0xc0bd00000003ffff

def z891 : W := mkw 0x039defeec43bbf00 0x3cf3fffef03fff00

def z892 : W := mkw 0x04159d01d42640c0 0x24cbfc01f03fc0c0

def z893 : W := mkw 0x0121b8d9a32e8c88 0x34dbfcf9f33fcccc

def z894 : W := mkw 0x1521bdd9f72fdcdc 0x36fbfff9ff3ffcfc

def z895 : W := mkw 0x157ffaddbbaecccc 0x34dbfcf9f33fcccc

def z896 : W := mkw 0x405e47264cc11111 0xcb2403060cc03333

def z897 : W := mkw 0x4000628c1019ff55 0xd8fff386003fffff

def z898 : W := mkw 0x00018d0054235050 0x26ebff01fc3ff0f0

def z899 : W := mkw 0x038deffe313bff44 0x3cfbfffff33fffcc

def z900 : W := mkw 0x0385cf2a003bbf00 0x38f3fffe003fff00

def z901 : W := mkw 0x400000081001d555 0x009900000003cccc

def z902 : W := mkw 0x95010008103eeeee 0x00d90000003fcccc

def z903 : W := mkw 0x405c053a7541d555 0xffbf0fffffc3ffff

def z904 : W := mkw 0x0f9ffacd983ffff0 0x00f9f000003ffff0

def z905 : W := mkw 0x1121b8d9a32a8c0c 0x34d3fcf9f33fcc0c

def z906 : W := mkw 0x4000003a3140c545 0xffbf0fffffc3ffff

def z907 : W := mkw 0x807efff7efdc2aaa 0xff56fffffffc0f0f

def z908 : W := mkw 0x1d97da09983eecec 0x00d9f000003fcccc

def z909 : W := mkw 0x15211019b32ecccc 0x04d90001f33fcccc

def z910 : W := mkw 0x03cdefee00fbbf00 0x39f3fffe00ffff00

def z911 : W := mkw 0x0016df33ed5420a0 0xfffffffffffc3fff

def z912 : W := mkw 0x4000053265411111 0xef240f7efcc03333

def z913 : W := mkw 0x400000081000c545 0xc09d00000003cfcf

def z914 : W := mkw 0x07810008103fffc0 0x00f90000003fffc0

def z915 : W := mkw 0x807efff7efd422aa 0xff2effffffc033ff

def z916 : W := mkw 0x0020a8d0a1000000 0x3402fcf8f0000000

def z917 : W := mkw 0x0000053265411100 0x3f220fffffc03300

def z918 : W := mkw 0x13adeffe233bbf0c 0x38f3fffe033fff0c

def z919 : W := mkw 0x407efff7efc11111 0xffbfffffffc03fff

def z920 : W := mkw 0x8002628408982a22 0xdbfff3870ffc3fff

def z921 : W := mkw 0x0068a8f6a3c00000 0x3d000cfef3c00000

def z922 : W := mkw 0x512020d823088d0d 0xd01400f803000f0f

def z923 : W := mkw 0x0c959d01d42750d0 0x2440fc00f03fc000

def z924 : W := mkw 0x4020bdfbf741d555 0xffbfffffffc3ffff

def z925 : W := mkw 0x4084472244513111 0xcb2403060cc03333

def z926 : W := mkw 0x44001011f54440d5 0xc70c0001ffc000ff

def z927 : W := mkw 0x8c1272858a9c2aaa 0xdbfff3870ffc3fff

def z928 : W := mkw 0x000defe600220000 0x38c3fffe003fc000

def z929 : W := mkw 0x0000000000000000 0xc0bd000000003fff

def z930 : W := mkw 0x038defee02bbbf00 0x39f3fffe03ffff00

def z931 : W := mkw 0x489647085c11f575 0xc2bd03000c03ffff

def z932 : W := mkw 0x8072b8d1efcc08aa 0xf7dffcf9fffc0cff

def z933 : W := mkw 0x8cfffff7effe2aaa 0xfffffffffffc3fff

def z934 : W := mkw 0x007efff7efc11000 0x3fa3ffffffc3f000

def z935 : W := mkw 0x14201011f70440dc 0x06080001ff0000fc

def z936 : W := mkw 0x0101eac8003aac00 0x30f3fff8003ffc00

def z937 : W := mkw 0x00025201181460e0 0x26ebff01fc3ff0f0

def z938 : W := mkw 0x15018808102ecccc 0x20dbfc00003fcccc

def z939 : W := mkw 0x1d810008103eecec 0x00d90000003fcccc

def z940 : W := mkw 0x117efff7efc80808 0x3f02ffffffc00000

def z941 : W := mkw 0x007efff7efc00000 0xff16ffffffc00f0f

def z942 : W := mkw 0x1781728d123fffcc 0x18fbf387033fffcc

def z943 : W := mkw 0x8f810008103ffffa 0xc0fd0000003fffff

def z944 : W := mkw 0x038defcc003bbe00 0x30f3fff8003ffc00

def z945 : W := mkw 0x007ceff6e5582a00 0x3cf3fffef03c3f00

def z946 : W := mkw 0xcc810008103fffff 0xc0fd0000003fffff

def z947 : W := mkw 0x0c019801902640f0 0x24cbfc01f03fc0f0

def z948 : W := mkw 0x0016df01cc1420a0 0x26ebff01fc3c30f0

def z949 : W := mkw 0x8cfffff7ffff7afa 0xffffffffffffffff

def z950 : W := mkw 0x112020d821088c04 0x101000f800000c00

def z951 : W := mkw 0x83dfefee4cfbbf22 0xfbf7fffe0cffff33

def z952 : W := mkw 0x007ecf72ed400000 0x26000f78fc000000

def z953 : W := mkw 0x0000100102040088 0x00080001030000cc

def z954 : W := mkw 0x94227295bb9c6aee 0xdffff387fffc3fff

def z955 : W := mkw 0x14200010b1004044 0x04000000f0000000

def z956 : W := mkw 0x540000081005d5dd 0xc0bd00000003ffff

def z957 : W := mkw 0x0001a8c000220000 0x30c3fcf8003fc000

def z958 : W := mkw 0x000215336fc00000 0x3f020fffffc00000

def z959 : W := mkw 0x1121a8c8022a8c08 0x30d3fcf8003fcc00

def z960 : W := mkw 0x00208d72e5400000 0x3f020fffffc00000

def z961 : W := mkw 0x0f810008103bff50 0x00f10000003fff00

def z962 : W := mkw 0x1101a8c8002a8c0c 0x30d3fcf8003fcc0c

def z963 : W := mkw 0x150100081026c4cc 0x000800000003c0cc

def z964 : W := mkw 0x0022fad1ab1420a0 0x36ebfff9ff3c30f0

def z965 : W := mkw 0x0c121011fd4440f0 0x07080001ffc000f0

def z966 : W := mkw 0x00009d33e5400000 0x3f02ffffffc00000

def z967 : W := mkw 0x4000052a5441d555 0xc0bd00000003ffff

def z968 : W := mkw 0x157dbdf3e76e0888 0x2440fc78f03c0000

def z969 : W := mkw 0x57810008103fffdd 0xc0fd0000003fffff

def z970 : W := mkw 0x8022fad5ab9c2aaa 0x3442fcf9f33c0000

def z971 : W := mkw 0x428c472e1011f755 0xc8bd03060003ffff

def z972 : W := mkw 0x4c721011ffc440f5 0xc70c0001ffc000ff

def z973 : W := mkw 0x0020b8d1a30c0888 0x3442fcf9f33c0000

def z974 : W := mkw 0x0417df01dc3660e0 0x26ebff01fc3ff0f0

def z975 : W := mkw 0x88de47264cd13232 0xcb2403060cc03333

def z976 : W := mkw 0x04721011ffc440c0 0x07080001ffc000c0

def z977 : W := mkw 0x0b8defee003bbf30 0x38f3fffe003fff30

def z978 : W := mkw 0x4000001021400005 0xc104000003c0000f

def z979 : W := mkw 0x0c97df01dc3770f0 0x24e3ff00f03ff000

def z980 : W := mkw 0x0cb7ffd1ff3770f0 0x36ebfff9ff3ff0f0

def z981 : W := mkw 0x038fefee08bbbf00 0x3bf3fffe0cffff00

def z982 : W := mkw 0x0087df015c3770f0 0x26ebff01fc3ff0f0

def z983 : W := mkw 0x0000052a5401d550 0xffbf0fffffc3ffff

def z984 : W := mkw 0x400210117d4440f5 0xc70c0001ffc000ff

def z985 : W := mkw 0x4a9e47264c513331 0xcb2403060cc03333

def z986 : W := mkw 0x8c97df05dcb772f2 0x26ebff01fc3ff0f0

def z987 : W := mkw 0x0101a8d8212a8c00 0x34d3fcf9f33fcc00

def z988 : W := mkw 0x407efacd9a81d555 0xc0bdf0000003ffff

def z989 : W := mkw 0x400000081000c555 0xc01c000000000fff

def z990 : W := mkw 0x400000081001d555 0xd0bf00810303ffff

def z991 : W := mkw 0x4002523b2954a5a5 0xdbfff3ff0ffc3fff

def z992 : W := mkw 0x04001011b10440c4 0x04080001f30000cc

def z993 : W := mkw 0x0000052200000000 0x38020ffe00000000

def z994 : W := mkw 0x038deffe657bbf00 0x3ff3ffffffffff00

def z995 : W := mkw 0x0000003265400000 0x1f0000ffffc00000

def z996 : W := mkw 0x4000052a1001d555 0xf8bf0ffe0003ffff

def z997 : W := mkw 0x40858d3a7563d555 0x24000c78f003c000

def z998 : W := mkw 0x007efff7efd02020 0x3f22ffffffc03030

def z999 : W := mkw 0x80721011efc400aa 0xc70c0001ffc000ff

def z1000 : W := mkw 0x0000053275415050 0xffbf0fffffc3ffff

def z1001 : W := mkw 0x03fffff7efe20000 0x3f02ffffffc00000

def z1002 : W := mkw 0xd4221011ffc440ff 0xc70c0001ffc000ff

def z1003 : W := mkw 0x9523fad5abbe2aaa 0x3f42fffffffc0000

def z1004 : W := mkw 0x807efff7efd82a22 0xfff7fffffffc3f33

def z1005 : W := mkw 0x002cfad5a3000000 0x3402fcf9f3000000

def z1006 : W := mkw 0x0072bdf3efc00000 0x3f02ffffffc00000

def z1007 : W := mkw 0x007c8d76e5c00000 0x2d000c7ef0c00000

def z1008 : W := mkw 0x512020fa23488d0d 0x101000f803000c0c

def z1009 : W := mkw 0x0381000800239500 0x000000000003c000

def z1010 : W := mkw 0x03fd8d7ae5639500 0x24000c78f003c000

def z1011 : W := mkw 0x007e9d73efc00000 0x3f020fffffc00000

def z1012 : W := mkw 0x400252091815f5f5 0xc2fff3010c3fffff

def z1013 : W := mkw 0x8000258456895a5a 0xffbf0f87ffc3ffff

def z1014 : W := mkw 0x010defee003aae00 0x38f3fffe003fff00

def z1015 : W := mkw 0x03ddefee447bbf00 0x38f3fffe003fff00

def z1016 : W := mkw 0xc00257275cd573f3 0xefefff07fcfff3f3

def z1017 : W := mkw 0x03fffff7effa2a00 0x3ff3fffffffc3f00

def z1018 : W := mkw 0x000272850a9420a0 0x1bebf3870ffc30f0

def z1019 : W := mkw 0x4000000800008505 0xc014000000000f0f

def z1020 : W := mkw 0x005effe7ccc00000 0x3f02fffffcc00000

def z1021 : W := mkw 0x0000053265400000 0xff160fffffc00f0f

def z1022 : W := mkw 0x14201011b30440cc 0xc70c0001ffc000ff

def z1023 : W := mkw 0x14321011ff0440cc 0x06080001ff0000cc

def z1024 : W := mkw 0x0487df01983770e0 0x26ebff01fc3ff0f0

def z1025 : W := mkw 0x007efff7efc00000 0x2700fc79ffc00000

def z1026 : W := mkw 0x0381a8c8003aae00 0x30d3fcf8003fcc00

def z1027 : W := mkw 0x0d97ffc9dc3ffcf0 0x36fbfff9fc3ffcf0

def z1028 : W := mkw 0x0c8100081037f4f4 0x00f90000003ffcfc

def z1029 : W := mkw 0x1521b8c9922ecccc 0x0040f000003fc000

def z1030 : W := mkw 0x0c97df19fd37f4f4 0x36fbfff9ff3ffcfc

def z1031 : W := mkw 0xc002472e5cddffff 0xcbfd03060cffffff

def z1032 : W := mkw 0x038deacc003bbf00 0x30f3fcf8003fff00

def z1033 : W := mkw 0x8c121001de8440fa 0xc70c0001ffc000ff

def z1034 : W := mkw 0x0c721011fd4440f0 0x06080001fc0000f0

def z1035 : W := mkw 0x038defee443bbf10 0x3af3fffe0c3fff30

def z1036 : W := mkw 0x0000208800088c00 0x30d3fcf8003fcc00

def z1037 : W := mkw 0x0afefff7efd13330 0x3f22ffffffc03330

def z1038 : W := mkw 0x4cdfdf27dcf771f1 0xefefff07fcfff3f3

def z1039 : W := mkw 0x0000053265400000 0x3fb30fffffc03f00

def z1040 : W := mkw 0x0020fad5a3182a00 0x3cf3fffff33c3f00

def z1041 : W := mkw 0x000025aa00099d00 0x38f3fffe003fff00

def z1042 : W := mkw 0x400000187540c455 0xf79f0cf9ffc3ccff

def z1043 : W := mkw 0x007c9d73e7400000 0x24000c79f3000000

def z1044 : W := mkw 0x15010000002e0888 0x00400000003c0000

def z1045 : W := mkw 0x000c8d7265400000 0x24000c78f0000000

def z1046 : W := mkw 0x0a9e47224c113130 0x022003000c003030

def z1047 : W := mkw 0x80003085028c0a8a 0xdbfff3870ffc3fff

def z1048 : W := mkw 0x000272850a982a00 0x1bf3f3870ffc3f00

def z1049 : W := mkw 0xd12020fe23c88f0f 0xd91400fe03c00f0f

def z1050 : W := mkw 0x0f9d8d6ad423d550 0x24000c78f003c000

def z1051 : W := mkw 0x00fffff7eff730a0 0x3febfffffffff0f0

def z1052 : W := mkw 0x805e72850a9c2aaa 0xdbfff3870ffc3fff

def z1053 : W := mkw 0x0020fad5a3000000 0x3c02fffff3000000

def z1054 : W := mkw 0x1d97df09dc3ffcfc 0x26fbff01fc3ffcfc

def z1055 : W := mkw 0x0084470000113000 0x0020030000003000

def z1056 : W := mkw 0x0085cf2a0033b500 0x20e3ff78003ff000

def z1057 : W := mkw 0x0c321011ff0440f0 0x06080001ff0000f0

def z1058 : W := mkw 0x4002728d1a81d555 0xdbbff3870fc3ffff

def z1059 : W := mkw 0x4381628c103bff55 0xdbfff3870fffffff

def z1060 : W := mkw 0x00001011330440cc 0x04080001f30000cc

def z1061 : W := mkw 0x047ffff7efe60080 0x3f42fffffffc0000

def z1062 : W := mkw 0x007efff7efc11010 0x3f22ffffffc03030

def z1063 : W := mkw 0x5521b8d9f76eccdd 0xf7dffcf9ffffccff

def z1064 : W := mkw 0x94203095b38c4ace 0xdd1c0087f3c00fcf

def z1065 : W := mkw 0x0c8defe6103770f0 0x38ebfffe003ff0f0

def z1066 : W := mkw 0xc30820fe23c88f0f 0xd91400fe03c00f0f

def z1067 : W := mkw 0x5db58d7af563d555 0x24000c78f003c000

def z1068 : W := mkw 0x8c97df01deb770fa 0xffffff87ffffffff

def z1069 : W := mkw 0x152030d1b30c48cc 0x04080001f30000cc

def z1070 : W := mkw 0x4000053a65408505 0xff160fffffc00f0f

def z1071 : W := mkw 0xc000208c1289df5f 0xd9bd008603c3ffff

def z1072 : W := mkw 0x0095cf00c4333000 0x24e3ff00f03ff000

def z1073 : W := mkw 0x00fffff7effb3a00 0x3ff3ffffffffff00

def z1074 : W := mkw 0x050198499026c4c0 0x24cbfc79f03fc0c0

def z1075 : W := mkw 0x1521b8c1922e48c8 0x24cbfc01f03fc0c0

def z1076 : W := mkw 0x112020d823088c0c 0x0000007800000000

def z1077 : W := mkw 0x0101a8c8002a8c00 0xfbffffff0fffffff

def z1078 : W := mkw 0x0000000000000000 0x0000000000000000

def z1079 : W := mkw 0x007efff7efc400a0 0x3f0affffffc000f0

def z1080 : W := mkw 0x1521b8d9b32ecccc 0x24cbfc79f03fc0c0

def z1081 : W := mkw 0x0185adc8002b9c00 0x30d3fcf8003fcc00

def z1082 : W := mkw 0x007ecf76edc00000 0x24000c78f0000000

def z1083 : W := mkw 0x00018d2a00239500 0x38f3fffe003fff00

def z1084 : W := mkw 0x0c97df33fd7770f0 0x3febfffffffff0f0

def z1085 : W := mkw 0x089647326d513030 0x3f220fffffc03030

def z1086 : W := mkw 0x40001011774440dd 0xc70c0001ffc000ff

def z1087 : W := mkw 0x0000053265400000 0x3d000cfef3c00000

def z1088 : W := mkw 0x007efff7efc00000 0xff26ffffffc03333

def z1089 : W := mkw 0x43fd8d7af563d555 0x24000c78f003c000

def z1090 : W := mkw 0x005c053265400000 0x24000c78f0000000

def z1091 : W := mkw 0x4f9d8d7af563d555 0x24000c78f003c000

def z1092 : W := mkw 0x0f83728d183ffff0 0x1afbf3870c3ffff0

def z1093 : W := mkw 0x000020983108cc44 0x34dbfcf9f33fcccc

def z1094 : W := mkw 0x5c321011ff4440fd 0xc70c0001ffc000ff

def z1095 : W := mkw 0x132020d823088f0c 0x101000f803000f0c

def z1096 : W := mkw 0x828e472608913322 0xcb2403060cc03333

def z1097 : W := mkw 0x14221011bb8440cc 0x07080001ffc000cc

def z1098 : W := mkw 0x1420100182040088 0x0000000000000000

def z1099 : W := mkw 0x4000052a44419511 0xfbb70ffe0cc3ff33

def z1100 : W := mkw 0x0381adea003bbf00 0x38f3fffe003fff00

def z1101 : W := mkw 0x0cffdf73ed7620a0 0x2440fc78f03c0000

def z1102 : W := mkw 0x400000187540c455 0xffbf0fffffc3ffff

def z1103 : W := mkw 0x000efff76fc00000 0x3f02ffffffc00000

def z1104 : W := mkw 0x008dcf6200333000 0x20e3ff78003ff000

def z1105 : W := mkw 0x0022b8d1ab800000 0x3702fcf9ffc00000

def z1106 : W := mkw 0x1dfffff7effe28a8 0x3f42fffffffc0000

def z1107 : W := mkw 0x0c9fffe7dc3770f0 0x3eebfffffc3ff0f0

def z1108 : W := mkw 0x430000081009df55 0xc0bd00000003ffff

def z1109 : W := mkw 0x007efff7efc80a00 0x3f12ffffffc00f00

def z1110 : W := mkw 0x800230810a8c08aa 0xd3dff0810ffc0cff

def z1111 : W := mkw 0x000c8d6200000000 0x20000c7800000000

def z1112 : W := mkw 0x03fdeffee57bbf00 0x3cf3fffef03fff00

def z1113 : W := mkw 0x407efff7efc00005 0xff06ffffffc0000f

def z1114 : W := mkw 0x1721b8d9b32ecfcc 0x34dbfcf9f33fcfcc

def z1115 : W := mkw 0x038defee003bbf00 0x20f1fc78003fff00

def z1116 : W := mkw 0x806a77f76fdc2aaa 0xfffffffffffc3fff

def z1117 : W := mkw 0x0000420000102000 0xdbfff3870ffc3fff

def z1118 : W := mkw 0x0c97df01dc3770f0 0x3efbff87fc3ffff0

def z1119 : W := mkw 0x97afffffbbbfffee 0xffffffffffffffff

def z1120 : W := mkw 0x0000053265400000 0x27000c79ffc00000

def z1121 : W := mkw 0x0c958d00d4235050 0x24c3fc00f03fc000

def z1122 : W := mkw 0x04019801d42640d0 0x26cbfc01fc3fc0f0

def z1123 : W := mkw 0x4085cf3a7573f555 0xffffffffffffffff

def z1124 : W := mkw 0x912272dd2b9caeae 0xdbfff3ff0ffc3fff

def z1125 : W := mkw 0x44018d3af563d555 0x24000c78f003c000

def z1126 : W := mkw 0x007efff7efdc2a88 0x3ffbfffffffc3fcc

def z1127 : W := mkw 0x400035a3464d1999 0xdbfff3870ffc3fff

def z1128 : W := mkw 0x4c8100081023d555 0x000000000003c000

def z1129 : W := mkw 0x88fefff7efd13232 0xff26ffffffc03333

def z1130 : W := mkw 0x005e47366dc00000 0x2f000f7efcc00000

def z1131 : W := mkw 0x000188183122c444 0x34dbfcf9f33fcccc

def z1132 : W := mkw 0x9521b8d9b3aeccce 0xf5dffcf9f3ffcccf

def z1133 : W := mkw 0x007efff7efc40088 0x3f0affffffc000cc

def z1134 : W := mkw 0x838fefee0abbbf2a 0xfbf7fffe0fffff3f

def z1135 : W := mkw 0x089657015c1570f0 0x26ebff01fc3ff0f0

def z1136 : W := mkw 0x0185cf480033b400 0x20e3ff78003ff000

def z1137 : W := mkw 0x957ffffffffeeeee 0xffffffffffffffff

def z1138 : W := mkw 0x006cfff7a3c00000 0x3d02fffff3c00000

def z1139 : W := mkw 0x001647326d400000 0x3f020fffffc00000

def z1140 : W := mkw 0x15218858b122c444 0x349b0cf9f303cccc

def z1141 : W := mkw 0x010defee002b9d00 0x38f3fffe003fff00

def z1142 : W := mkw 0x800effe70a9c2aaa 0xfbffffff0ffc3fff

def z1143 : W := mkw 0x138defee003bbf0c 0x38f3fffe003fff0c

def z1144 : W := mkw 0x039fefee4c3bbf00 0x3af3fffe0c3fff00

def z1145 : W := mkw 0x002cfff7e7400000 0x3f02ffffffc00000

def z1146 : W := mkw 0x438deffe217bbf05 0xf9f7fffe03ffff0f

def z1147 : W := mkw 0x807efff7efc00022 0xff06ffffffc00033

def z1148 : W := mkw 0x000000081001d454 0x00b900000003fcfc

def z1149 : W := mkw 0x007c8d72e5400000 0x3d000cfef3c00000

def z1150 : W := mkw 0x8020b8d5a3880a0a 0xfd16fcfff3c00f0f

def z1151 : W := mkw 0x0501b8c9922eccc8 0x34dbfcf9f33fcccc

def z1152 : W := mkw 0x800252010a9420aa 0xdbfff3870ffc3fff

def z1153 : W := mkw 0x0000001021000000 0x349b0cf9f3000ccc

def z1154 : W := mkw 0x0101a8c8102acc40 0x34dbfcf9f03fccc0

def z1155 : W := mkw 0x407efff7efc00011 0xff06ffffffc00033

def z1156 : W := mkw 0x0060b8d1a3c00000 0x3502fcf9f3c00000

def z1157 : W := mkw 0x0c97da01983770f0 0x24ebfc01f03ff0f0

def z1158 : W := mkw 0x132820fa23088d0c 0x101000f803000c0c

def z1159 : W := mkw 0x0000050044000000 0x26020f01fc000000

def z1160 : W := mkw 0x0000052a5401d550 0x3ebb0ffffc03fff0

def z1161 : W := mkw 0x087efff7efc00030 0x3f02ffffffc00030

def z1162 : W := mkw 0x0020b8d1e7400000 0x3702fcf9ffc00000

def z1163 : W := mkw 0x400000081001d555 0xc00c00000003c0ff

def z1164 : W := mkw 0x03fdefee803bbf00 0x38f3fffe003fff00

def z1165 : W := mkw 0x15010008102ecccc 0x00400000003fc000

def z1166 : W := mkw 0x430820fe21488f05 0x181000fe00000f00

def z1167 : W := mkw 0x002efff7ab800000 0x3f02ffffffc00000

def z1168 : W := mkw 0x8016ffb7efdc2aaa 0xfffffffffffc3fff

def z1169 : W := mkw 0x0000053265400000 0x34020cf9f3000000

def z1170 : W := mkw 0x0e97df01dc3773f0 0x26ebff01fc3ff3f0

def z1171 : W := mkw 0x007a35f7efc00000 0x3f020fffffc00000

def z1172 : W := mkw 0x8002729d3b9ceeee 0xffffffffffffffff

def z1173 : W := mkw 0x9523b8d9bbaeccee 0x34dbfcf9f33fcccc

def z1174 : W := mkw 0x15219859b326c4cc 0x24cbfc79f33fc0cc

def z1175 : W := mkw 0x14000000100440cc 0x00080000000000cc

def z1176 : W := mkw 0x0020bdf3a3000000 0x3c02fffff3000000

def z1177 : W := mkw 0x0016df11ed000000 0x3602fff9ff000000

def z1178 : W := mkw 0x1537ffd9ff2ecccc 0x36dbfff9ff3fcccc

def z1179 : W := mkw 0xc002728d1a9dffff 0xc0fdf000003fffff

def z1180 : W := mkw 0x005200004cc00000 0x030000000cc00000

def z1181 : W := mkw 0x1521b8ddb3aecccc 0x3ddbfcfff3ffcccc

def z1182 : W := mkw 0x05010008102eccc0 0x00d90000003fccc0

def z1183 : W := mkw 0x000cefee0019bf00 0x38f3fffe003fff00

def z1184 : W := mkw 0x1521b8d9b322c444 0x3402fcf9f303c000

def z1185 : W := mkw 0x0c97df2bdc37f5f0 0x3efbfffffc3ffff0

def z1186 : W := mkw 0x150100081026c4c4 0x00c90000003fc0c0

def z1187 : W := mkw 0x912020dc23888e0e 0x101000f803000c0c

def z1188 : W := mkw 0x14219801922640c8 0x24cbfc01f03fc0c0

def z1189 : W := mkw 0x9523fad5abbe2aaa 0xfffffffffffc3fff

def z1190 : W := mkw 0x000cffe780000000 0x3c02fffff0000000

def z1191 : W := mkw 0x0cfffff7eff730b0 0x3f62fffffffc3030

def z1192 : W := mkw 0x0101adea002b9d00 0x30d3fcf8003fcc00

def z1193 : W := mkw 0x14019801902640cc 0x24cbfc01f03fc0cc

def z1194 : W := mkw 0x038defee023bbf08 0x38f3fffe033fff0c

def z1195 : W := mkw 0x0000001065400000 0x07000001ffc00000

def z1196 : W := mkw 0x038deacc003bbf00 0x00f1f000003fff00

def z1197 : W := mkw 0x007effe7ce800000 0x3e02fffffc000000

def z1198 : W := mkw 0x0cfffff7eff730a0 0x3fe3fffffffff000

def z1199 : W := mkw 0x0ade47264cd13330 0x0b2003060cc03330

def z1200 : W := mkw 0x04139801dc2640c0 0x26cbfc01fc3fc0c0

def z1201 : W := mkw 0x0485da01903660c0 0x24cbfc01f03fc0c0

def z1202 : W := mkw 0x80003081021c2aaa 0xd0fff081033c3fff

def z1203 : W := mkw 0x82fefff7efdd3baa 0xfffffffffffc3fff

def z1204 : W := mkw 0x017ffff7efea0800 0x3f42fffffffc0000

def z1205 : W := mkw 0x15013089122ecccc 0x00d9f000003fcccc

def z1206 : W := mkw 0x4896df33ed513131 0xff26ffffffc03333

def z1207 : W := mkw 0x000247366dc00000 0x3f020fffffc00000

def z1208 : W := mkw 0x0389a8ee003bbf00 0x38f3fcfe003fff00

def z1209 : W := mkw 0x140000081004c4cc 0x009900000003cccc

def z1210 : W := mkw 0x14201011b30440cc 0x04000000f0000000

def z1211 : W := mkw 0x152188489022c444 0x000000000003c000

def z1212 : W := mkw 0x038deff6657a2a00 0x3f42fffffffc0000

def z1213 : W := mkw 0x038defee543bff50 0x3efbfffffc3ffff0

def z1214 : W := mkw 0x805e77a74edc2aaa 0xdbfff3870ffc3fff

def z1215 : W := mkw 0x14203091b30c48cc 0x14dbf081f33c0ccc

def z1216 : W := mkw 0x9521b8d9b32ecece 0xf4dffcf9f33fcfcf

def z1217 : W := mkw 0x0000b8c180000000 0x3402fcf9f0000000

def z1218 : W := mkw 0x0060053267c00000 0x3f020fffffc00000

def z1219 : W := mkw 0x15219859b326c4cc 0x24080c79f303c0cc

def z1220 : W := mkw 0xc38fefee4cfbbf33 0xfbf7fffe0cffff33

def z1221 : W := mkw 0x0cdfdf23dc7770f0 0x26ebff01fc3ff0f0

def z1222 : W := mkw 0x007c8d72e5400000 0x34020cf9f3000000

def z1223 : W := mkw 0x000272850a8c0888 0x1bdbf3870ffc0ccc

def z1224 : W := mkw 0x00fd8d72e5631000 0x24000c78f003c000

def z1225 : W := mkw 0x038dadee002b9f00 0x38d3fcfe003fcf00

def z1226 : W := mkw 0x14201011f74440cc 0x07080001ffc000cc

def z1227 : W := mkw 0x428dcf2654737351 0xefefff07fcfff3f3

def z1228 : W := mkw 0x1db5b8d9b32ecccc 0x34dbfcf9f33fcccc

def z1229 : W := mkw 0x8022fad5ab902222 0xff26ffffffc03333

def z1230 : W := mkw 0x97810008103fffee 0xc0fd0000003fffff

def z1231 : W := mkw 0x0000208002080808 0x1010008003000c0c

def z1232 : W := mkw 0x0068b8f3a3400000 0x3402fcf9f3000000

def z1233 : W := mkw 0x800247366dd02222 0xff260fffffc03333

def z1234 : W := mkw 0x1db7fad9bb3eecec 0x34dbfcf9f33fcccc

def z1235 : W := mkw 0x0cdfdf05dcb770f0 0x26ebff01fc3ff0f0

def z1236 : W := mkw 0x04019801902640c0 0x34dbfc81f33fcccc

def z1237 : W := mkw 0x00000008100ccccc 0x00d90000003fcccc

def z1238 : W := mkw 0x0000051065000000 0x36020ff9ff000000

def z1239 : W := mkw 0x0000053a7540c444 0x3f9b0fffffc3cccc

def z1240 : W := mkw 0x9db7fac58abe2aaa 0x0040f000003c0000

def z1241 : W := mkw 0x000000081001d550 0x00b900000003fff0

def z1242 : W := mkw 0x4c965733fd5571f5 0xcf2c0307ffc033ff

def z1243 : W := mkw 0x400000081001d555 0xc02400000003f333

def z1244 : W := mkw 0x400020be21488f05 0xd91400fe03c00f0f

def z1245 : W := mkw 0x4c97df11fd7770f5 0xe7efff01fffff0ff

def z1246 : W := mkw 0x9523b8d9bbaeccee 0xffffffffffffffff

def z1247 : W := mkw 0x807efff7efdc2aaa 0x3febfffffffc30f0

def z1248 : W := mkw 0x80006284001c2aaa 0xd8fff386003c3fff

def z1249 : W := mkw 0x83fffac58abe2aaa 0x0040f000003c0000

def z1250 : W := mkw 0x038deaee003bbf00 0x18f1f0fe003fff00

def z1251 : W := mkw 0x110000081008cc4c 0x009900000003cccc

def z1252 : W := mkw 0x4000052244411111 0xdbbf03870fc03fff

def z1253 : W := mkw 0x038dadea002b9d00 0x2040fc78003fc000

def z1254 : W := mkw 0x8022b8d1ab8400aa 0xf70efcf9ffc000ff

def z1255 : W := mkw 0x00027285081c2aa0 0xdbfff3870ffc3fff

def z1256 : W := mkw 0x0f9defee803bbf00 0x38f3fffe003fff00

def z1257 : W := mkw 0x400035bb774ddddd 0xffffffffffffffff

def z1258 : W := mkw 0x838fefee08bbbf22 0xfbffffff0fffffff

def z1259 : W := mkw 0x1729b8ddb32ececc 0x34dbfcf9f33fcccc

def z1260 : W := mkw 0x0000053265400000 0x3f9b0fffffc00ccc

def z1261 : W := mkw 0x1521b8d9a32e8c88 0x34d3fcf9f33fcc00

def z1262 : W := mkw 0x806825f667c80a0a 0xffbf0fffffc03fff

def z1263 : W := mkw 0x006afaf7abc00000 0x3f02ffffffc00000

def z1264 : W := mkw 0x0000000800019500 0x00b100000003ff00

def z1265 : W := mkw 0x438defee103bff55 0xf8fffffe003fffff

def z1266 : W := mkw 0x08fffff7eff33030 0x3fe3fffffffff030

def z1267 : W := mkw 0x15219859b126c4c4 0x34dbfcf9f33fcccc

def z1268 : W := mkw 0xc28e47264cd13333 0xcb2403060cc03333

def z1269 : W := mkw 0x9c321011ff8440fe 0xc70c0001ffc000ff

def z1270 : W := mkw 0x00148d32e5400000 0x3f020fffffc00000

def z1271 : W := mkw 0x9503420c18beeeee 0xcbfd03060cffffff

def z1272 : W := mkw 0x0c97df01dc3770f0 0x24e9fc00f03ff0f0

def z1273 : W := mkw 0x0000000000000000 0x1b0203870fc00000

def z1274 : W := mkw 0x4000052a5441d555 0xcb2403060cc3f333

def z1275 : W := mkw 0x02fefff7efd93b00 0x3ff3fffffffc3f00

def z1276 : W := mkw 0x80000000001c2aaa 0xdbff03870ffc3fff

def z1277 : W := mkw 0xc383728d1abfffff 0xdbfff3870fffffff

def z1278 : W := mkw 0x08fefff7efd02020 0x3f02ffffffc00000

def z1279 : W := mkw 0x002cfff7a31c2a88 0x3cfbfffff33c3fcc

def z1280 : W := mkw 0x015fefee4cea8c00 0x3bd3fffe0cffcc00

def z1281 : W := mkw 0x0185eac8003aac00 0x30d3fcf8003fcc00

def z1282 : W := mkw 0x007efff7ed400000 0x3e02fffffc000000

def z1283 : W := mkw 0x54201533f74551dd 0xcf2c0307ffc033ff

def z1284 : W := mkw 0x0c81000010235050 0x000000000003c000

def z1285 : W := mkw 0x806820f623c80a0a 0xd91400fe03c00f0f

def z1286 : W := mkw 0x007c8d72e7c00000 0x25000c78f3c00000

def z1287 : W := mkw 0x15010008102ecccc 0xc0fd0000003fffff

def z1288 : W := mkw 0x02acfff7a3113300 0x3c22fffff3003300

def z1289 : W := mkw 0x4000002200400101 0xc904000600c00303

def z1290 : W := mkw 0x00003091230c0888 0x34dbfcf9f33c0ccc

def z1291 : W := mkw 0x0c97df01cc3730a0 0x26e3ff01fc3ff000

def z1292 : W := mkw 0x0c95cf00d4337050 0x26ebff01fc3ff0f0

def z1293 : W := mkw 0x807efff7efdc2aaa 0xff66fffffffc3333

def z1294 : W := mkw 0x005eeff66dc00000 0x3f02ffffffc00000

def z1295 : W := mkw 0x1d33b8d9ff2eccfc 0x36dbfcf9ff3fccfc

def z1296 : W := mkw 0x557d8d7af563d555 0x24000c78f003c000

def z1297 : W := mkw 0x136820fe23c88f0c 0x191000fe03c00f0c

def z1298 : W := mkw 0x4c97df09dc37f5f5 0xe6ffff01fc3fffff

def z1299 : W := mkw 0x15010008102fddcc 0x00f90000003fffcc

def z1300 : W := mkw 0x55010008102eccdd 0xc0dd0000003fccff

def z1301 : W := mkw 0x15035209183eecec 0x02fbf3010c3ffcfc

def z1302 : W := mkw 0x407c8d7af541d555 0xffbf0fffffc3ffff

def z1303 : W := mkw 0x081200004c000030 0x020000000c000030

def z1304 : W := mkw 0x007edf73ed400000 0x2400fc78f0000000

def z1305 : W := mkw 0x0000001021000000 0x24000c78f0000000

def z1306 : W := mkw 0x0000100100040080 0xdbfff3870ffc3fff

def z1307 : W := mkw 0x8000209c23888e0e 0xd91400fe03c00f0f

def z1308 : W := mkw 0x0022fad5ab800000 0x3402fcf9f3000000

def z1309 : W := mkw 0x912020d823088e0e 0xd01400f803000f0f

def z1310 : W := mkw 0x037efff7efc80a00 0x3f02ffffffc00000

def z1311 : W := mkw 0x00148d00c4000000 0x24000c00f0000000

def z1312 : W := mkw 0x0cffdf73fd7770f0 0x26ebff79fc3ff0f0

def z1313 : W := mkw 0x4000053265411111 0x3f020fffffc00000

def z1314 : W := mkw 0x1d010008102eccfc 0x00d90000003fccfc

def z1315 : W := mkw 0x14203091b30c48cc 0x14180081f3000ccc

def z1316 : W := mkw 0x0000000010015050 0x00a900000003f0f0

def z1317 : W := mkw 0x438100081023d555 0x000000000003c000

def z1318 : W := mkw 0x0097df01cc3730a0 0x26ebff01fc3ff0f0

def z1319 : W := mkw 0x0109a8ee002a8c00 0x38d3fcfe003fcc00

def z1320 : W := mkw 0x0c97df01dc2750d0 0x26cbff01fc3fc0c0

def z1321 : W := mkw 0x1501a8c8102ecccc 0x00d9f000003fcccc

def z1322 : W := mkw 0x912262dc2b98ae2e 0xdb3403fe0fc03f3f

def z1323 : W := mkw 0x1521b8d9b32ecccc 0x2448fc79f33fc0cc

def z1324 : W := mkw 0x00007285021c2a88 0xdbfff3870ffc3fff

def z1325 : W := mkw 0x0000001021000000 0xffbf0fffffc03fff

def z1326 : W := mkw 0x007efff7efd02000 0x3fe3fffffffc3000

def z1327 : W := mkw 0x007efaf7abc00000 0x3d02fcfff3c00000

def z1328 : W := mkw 0x14201019b304c4cc 0x349b0cf9f303cccc

def z1329 : W := mkw 0x0c125701dc1570f0 0x26ebff01fc3ff0f0

def z1330 : W := mkw 0x038defe6003b3b00 0x0860f306003c3300

def z1331 : W := mkw 0x0c85cf00543770f0 0x26ebff01fc3ff0f0

def z1332 : W := mkw 0x0020b8d9b30ccccc 0x34dbfcf9f33fcccc

def z1333 : W := mkw 0x488000081011f575 0xc0bd00000003ffff

def z1334 : W := mkw 0x08fefff7efc11010 0x3f02ffffffc00000

def z1335 : W := mkw 0x000272850a8c0888 0xdbfff3870ffc3fff

def z1336 : W := mkw 0x1db7ffd1ef3e28a8 0x3642fff9ff3c0000

def z1337 : W := mkw 0x400000085441d555 0xc3bd00000cc3ffff

def z1338 : W := mkw 0x000000183100c444 0x24000c78f003c000

def z1339 : W := mkw 0x007efff7efc00000 0x3fabffffffc030f0

def z1340 : W := mkw 0x15012088122ecccc 0x10d90080033fcccc

def z1341 : W := mkw 0x000000081000c444 0xdbbf03870fc3ffff

def z1342 : W := mkw 0x1d810008102fdcdc 0x00d90000003fcccc

def z1343 : W := mkw 0x006ceff667c00000 0x3f02ffffffc00000

def z1344 : W := mkw 0x438defee447bbf11 0xfbffffff0fffffff

def z1345 : W := mkw 0x8c97df05dcb772f2 0xffffff87ffffffff

def z1346 : W := mkw 0x038defee003bbf00 0xf8fffffe003fffff

def z1347 : W := mkw 0x400247224c513131 0xcb2403060cc03333

def z1348 : W := mkw 0x1521b8d1a32e0888 0x34dbfcf9f33c0ccc

def z1349 : W := mkw 0x010020d821088c04 0x101000f803000c0c

def z1350 : W := mkw 0x400000081019ff55 0xc0fd0000003fffff

def z1351 : W := mkw 0x0034bdd1e7000000 0x3402fcf9f3000000

def z1352 : W := mkw 0x0101a8c8002b9d00 0x30f3fcf8003fff00

def z1353 : W := mkw 0x001c8d62c4000000 0x24000c78f0000000

def z1354 : W := mkw 0x438defee007bbf01 0xf9f7fffe00ffff03

def z1355 : W := mkw 0x0185efcc003bbe00 0x38f3fffe003fff00

def z1356 : W := mkw 0x089e47264c113030 0x0a2003060c003030

def z1357 : W := mkw 0x0101a8c8003aae00 0x30f3fcf8003fff00

def z1358 : W := mkw 0x0cfffff7eff620a0 0x3febfffffffc30f0

def z1359 : W := mkw 0x0cf7df01deb770f0 0x26ebff01fc3ff0f0

def z1360 : W := mkw 0x15010008102ecccc 0x10db0081033fcccc

def z1361 : W := mkw 0x0048002600c00000 0x0900000600c00000

def z1362 : W := mkw 0x400000081001d555 0xcbbd03060cc3ffff

def z1363 : W := mkw 0x04019801922640c8 0x24cbfc01f33fc0cc

def z1364 : W := mkw 0x0101a8c8002a8c00 0x38f3fffe003fff00

def z1365 : W := mkw 0x43810008103bff55 0x00f10000003fff00

def z1366 : W := mkw 0x150100081022c444 0x009900000003cccc

def z1367 : W := mkw 0x4000052244411111 0x0000000000000000

def z1368 : W := mkw 0x1521b8d9b32ecccc 0x34d3fcf8f03fcc00

def z1369 : W := mkw 0x0f9fffe7cc3e2aa0 0x3e42fffffc3c0000

def z1370 : W := mkw 0x040100081026c4c4 0x00d90000003fcccc

def z1371 : W := mkw 0x0381a8c8002b9d00 0x30d3fcf8003fcc00

def z1372 : W := mkw 0x0401b8c1902640c0 0x34cbfcf9f03fc0c0

def z1373 : W := mkw 0x400ceffe7541d555 0xffbfffffffc3ffff

def z1374 : W := mkw 0x0068057265400000 0x24000c78f0000000

def z1375 : W := mkw 0x800210010a9c2aaa 0xc3fd00010ffc3fff

def z1376 : W := mkw 0x15019819b12ecccc 0x34dbfcf9f33fcccc

def z1377 : W := mkw 0x400000081001d555 0xc2bf03010c03ffff

def z1378 : W := mkw 0x0121b8d1a32a0800 0x3442fcf9f33c0000

def z1379 : W := mkw 0x000272850a982a00 0xdbfff3870ffc3fff

def z1380 : W := mkw 0x5521b8d9b36ecccd 0xf5dffcf9f3ffcccf

def z1381 : W := mkw 0x006830f7a3c00000 0x1d0000fff3c00000

def z1382 : W := mkw 0x03dfefee08bbbf00 0x38f3fffe003fff00

def z1383 : W := mkw 0x0085df0180333000 0x24e3ff01f03ff000

def z1384 : W := mkw 0x516820fe23c88d0d 0xd91400fe03c00f0f

def z1385 : W := mkw 0x0ffffff7effe2aa0 0x3f42fffffffc0000

def z1386 : W := mkw 0x1d8372891a3ffcfc 0x12fbf3810f3ffcfc

def z1387 : W := mkw 0x00208d72e5400000 0x24000c78f0000000

def z1388 : W := mkw 0x0a9effe7cc113330 0x3e22fffffc003330

def z1389 : W := mkw 0x438100081023d555 0xc0bd00000003ffff

def z1390 : W := mkw 0x006820f623c00000 0x3d020cfff3c00000

def z1391 : W := mkw 0x800272952b9c2aaa 0xfffffffffffc3fff

def z1392 : W := mkw 0x0f8defee103ffff0 0x38fbfffe003ffff0

def z1393 : W := mkw 0x000cefe644000000 0x3e02fffffc000000

def z1394 : W := mkw 0x14201011b30440cc 0x149b0081f3000ccc

def z1395 : W := mkw 0x4c97df01dc7770f1 0xe7efff01fcfff0f3

def z1396 : W := mkw 0x0000053a3101d544 0xffbf0fffffc3ffff

def z1397 : W := mkw 0x8036ffd5ef9c2aaa 0xfffffffffffc3fff

def z1398 : W := mkw 0x0cfffac58ab620a0 0x0040f000003c0000

def z1399 : W := mkw 0x807efad5ab9c2aaa 0x34dbfcf9f33c0ccc

def z1400 : W := mkw 0x14221011bb0440ec 0x06080001ff0000fc

def z1401 : W := mkw 0x007efad5ab800000 0x3f02ffffffc00000

def z1402 : W := mkw 0x17adfaddb33eeecc 0x34dbfcf9f33fcccc

def z1403 : W := mkw 0x007efff7efcc0888 0x3f42fffffffc0000

def z1404 : W := mkw 0x400000081001d555 0xc3bd00010fc3ffff

def z1405 : W := mkw 0x0c95cf00d43770f0 0x24ebff00f03ff0f0

def z1406 : W := mkw 0xc002420c1891f777 0xcbbd03060cc3ffff

def z1407 : W := mkw 0x4000003a21408505 0xdbbf03ff0fc03fff

def z1408 : W := mkw 0x8103eacc08baae22 0xfbf7fffe0cffff33

def z1409 : W := mkw 0x0280000000113300 0x0020000000003300

def z1410 : W := mkw 0x1c721011ffc440fc 0x07080001ffc000fc

def z1411 : W := mkw 0x038defee002b9d00 0x38d3fffe003fcc00

def z1412 : W := mkw 0x438d472e547bff55 0xcbfd03060cffffff

def z1413 : W := mkw 0x840398019aa640ea 0xe7cffc01ffffc0ff

def z1414 : W := mkw 0x0309a8ea002a8d00 0x30d3fcf8003fcc00

def z1415 : W := mkw 0xd5010008103fffff 0xc0fd0000003fffff

def z1416 : W := mkw 0x04019801902750d0 0x24ebfc01f03ff0f0

def z1417 : W := mkw 0x48de47264cd13131 0xcb2403060cc03333

def z1418 : W := mkw 0x800215336fc400aa 0xff0e0fffffc000ff

def z1419 : W := mkw 0x000035b3674c0888 0x3fdbfffffffc0ccc

def z1420 : W := mkw 0x807e9d73efc400aa 0xe70c0c79ffc000ff

def z1421 : W := mkw 0x0000053a3101d544 0x3cbb0ffff303ffcc

def z1422 : W := mkw 0x1521b8d9b32ecccc 0x36fbfff9ff3ffcfc

def z1423 : W := mkw 0x02fc8d72e5411100 0x24000c78f0000000

def z1424 : W := mkw 0x038deaee003aaf00 0x38d3fcfe003fcf00

def z1425 : W := mkw 0x14219819b326c4cc 0x34dbfcf9f33fcccc

def z1426 : W := mkw 0x0c95df01d43770d0 0x24ebff01f03ff0c0

def z1427 : W := mkw 0x000257336d400000 0x3f02ffffffc00000

def z1428 : W := mkw 0x0403df01dc3770f0 0x26ebff01fc3ff0f0

def z1429 : W := mkw 0x8002152b0a8595aa 0xfbbf0fff0fc3ffff

def z1430 : W := mkw 0x807efff7efc80a0a 0x3f02ffffffc00000

def z1431 : W := mkw 0x15219841902640c0 0x24cbfc01f03fc0c0

def z1432 : W := mkw 0x1cb7df11ff3770fc 0x26ebff01ff3ff0fc

def z1433 : W := mkw 0x4cfd8d7af563d555 0x24000c78f003c000

def z1434 : W := mkw 0x0c97df01dc3770f0 0x2648fc01fc3fc0f0

def z1435 : W := mkw 0x157ffff7efe20000 0x3f02ffffffc00000

def z1436 : W := mkw 0x0000053265400000 0x2f000f7efcc00000

def z1437 : W := mkw 0x4000001075404055 0x04000000f0000000

def z1438 : W := mkw 0x15010008102ecccc 0xdbff03870fffffff

def z1439 : W := mkw 0x0068b8d5a3800000 0x3402fcf9f3000000

def z1440 : W := mkw 0x038defee003bbf00 0x3bf3ffff0fffff00

def z1441 : W := mkw 0xc002473e7dd1f777 0xffbf0fffffc3ffff

def z1442 : W := mkw 0x4000629475586a55 0xdffff387fffc3fff

def z1443 : W := mkw 0x0020a8d0a3000000 0x34000cf8f3000000

def z1444 : W := mkw 0x152120c8122ecccc 0x00d90000003fcccc

def z1445 : W := mkw 0x400005085401d555 0xc2bd03000c03ffff

def z1446 : W := mkw 0x0016df33ed400000 0x2602ff79fc000000

def z1447 : W := mkw 0x800025b667c80a0a 0xff160fffffc00f0f

def z1448 : W := mkw 0x0401b899b32ecccc 0x34dbfcf9f33fcccc

def z1449 : W := mkw 0x0385efc8003bbf00 0x30f3fff8003fff00

def z1450 : W := mkw 0x0b9defee443bbf10 0x38f3fffe003fff00

def z1451 : W := mkw 0x8f9fffefdebffffa 0xffffffffffffffff

def z1452 : W := mkw 0x0085cf080033b400 0x30f3fff8003ffc00

def z1453 : W := mkw 0x9523facd9abeeeee 0xdbfff3870fffffff

def z1454 : W := mkw 0x037effffefc88f00 0x3f12ffffffc00f00

def z1455 : W := mkw 0x4000053265411111 0xffbf0fffffc03fff

def z1456 : W := mkw 0x80000532655c2aaa 0xffff0ffffffc3fff

def z1457 : W := mkw 0x830820ee02888f0a 0xd91400fe03c00f0f

def z1458 : W := mkw 0x9523facd9abeeeee 0xc0fdf000003fffff

def z1459 : W := mkw 0x8383728d0abfbfaa 0xdbfff3870fffffff

def z1460 : W := mkw 0x00209851a1000000 0x2402fc79f0000000

def z1461 : W := mkw 0x0101efee003bbf00 0x38f3fffe003fff00

def z1462 : W := mkw 0x4897cf2a4c73b531 0xfbf7fffe0cffff33

def z1463 : W := mkw 0x80006284001c2aaa 0xdbfff3870ffc3fff

def z1464 : W := mkw 0x9523b8ddbbaeceee 0xffdffcffffffcfff

def z1465 : W := mkw 0x80000008101ceeee 0xc0fd0000003fffff

def z1466 : W := mkw 0x17adfff7a33e2a88 0x3c42fffff33c0000

def z1467 : W := mkw 0x1521bdfbb32fddcc 0x3cfbfffff33fffcc

def z1468 : W := mkw 0x003efff7ef000000 0x3e02ffffff000000

def z1469 : W := mkw 0x0c97df05dc3772f0 0x2eebff07fc3ff3f0

def z1470 : W := mkw 0x436820fe23c88f05 0xd91400fe03c00f0f

def z1471 : W := mkw 0x0c819801903660e0 0x24cbfc01f03fc0c0

def z1472 : W := mkw 0x807efff7efc00202 0xff06ffffffc00303

def z1473 : W := mkw 0x08fefff7efd530b0 0x3febfffffffc30f0

def z1474 : W := mkw 0x17adb8d9b32ecccc 0x34dbfcf9f33fcccc

def z1475 : W := mkw 0x04039801982640e0 0x26cbfc01fc3fc0f0

def z1476 : W := mkw 0x038deacc003aae00 0x2040fc78003fc000

def z1477 : W := mkw 0x0076ffd1efc00000 0x3702fff9ffc00000

def z1478 : W := mkw 0x4000053265400011 0xff060fffffc00033

def z1479 : W := mkw 0x0309adee002b9f00 0x38f3fffe003fff00

def z1480 : W := mkw 0x14201011b30440cc 0xdfbf0387ffc03fff

def z1481 : W := mkw 0xc00272957fdc6aff 0xdffff387fffc3fff

def z1482 : W := mkw 0x030820fe21088f04 0x181000fe03000f0c

def z1483 : W := mkw 0x03fffff7effb3a00 0x3fe3fffffffff000

def z1484 : W := mkw 0x007edf73ed5420a0 0x26ebff79fc3c30f0

def z1485 : W := mkw 0x8b9fefee4cbbbf32 0xfbf7fffe0cffff33

def z1486 : W := mkw 0x007c8d72e5400000 0x2f000f7efcc00000

def z1487 : W := mkw 0x112020dc23888c0c 0x191000fe03c00c0c

def z1488 : W := mkw 0x15211009922ecccc 0x00d90000003fcccc

def z1489 : W := mkw 0x8020b8d1a31c2aaa 0xf4fffcf9f33c3fff

def z1490 : W := mkw 0x0c97df01dc3770f0 0xefefff07fcfff3f3

def z1491 : W := mkw 0x807277b7efdc2aaa 0xfffffffffffc3fff

def z1492 : W := mkw 0x007e9d73ed400000 0x26000c79fc000000

def z1493 : W := mkw 0x0001880010224040 0x24cbfc01f03fc0c0

def z1494 : W := mkw 0x0208002600000300 0x0800000600000300

def z1495 : W := mkw 0xc0721011ffc440ff 0xc70c0001ffc000ff

def z1496 : W := mkw 0x14601011b3c440cc 0x05080001f3c000cc

def z1497 : W := mkw 0x0068007221400000 0x0000007800000000

def z1498 : W := mkw 0x0c835201183770f0 0x02ebf3010c3ff0f0

def z1499 : W := mkw 0x005e77a74ec00000 0x1b02f3870fc00000

def z1500 : W := mkw 0x0a9c472644113310 0x0820030600003300

def z1501 : W := mkw 0x1521b8d9b32ecccc 0x3fdbffffffffcccc

def z1502 : W := mkw 0x0000053265400000 0x26020f79fc000000

def z1503 : W := mkw 0x838defee02bbbf0a 0xfbffffff0fffffff

def z1504 : W := mkw 0x1121a8d8332acc4c 0x34dbfcf9f33fcccc

def z1505 : W := mkw 0x152dffffb32ecccc 0x3cdbfffff33fcccc

def z1506 : W := mkw 0xc00267ae4cd9bf33 0xfbf7fffe0cffff33

def z1507 : W := mkw 0x0397df09cc3bbf00 0x26f3ff01fc3fff00

def z1508 : W := mkw 0x00348d50e5000000 0x24000c78f0000000

def z1509 : W := mkw 0x007efaf7efc00000 0x1f00f0ffffc00000

def z1510 : W := mkw 0x0417df01dc2750d0 0x26ebff01fc3ff0f0

def z1511 : W := mkw 0x000000081001d544 0x00b900000003ffcc

def z1512 : W := mkw 0x800272850a9c2aaa 0x1b42f3870ffc0000

def z1513 : W := mkw 0x112020d823088c0c 0x109b00f903000ccc

def z1514 : W := mkw 0x807a72f7efdc2aaa 0xdffff3fffffc3fff

def z1515 : W := mkw 0x029e47264c113300 0x0a2003060c003300

def z1516 : W := mkw 0x15219859b126c4c4 0x2440fc78f03fc000

def z1517 : W := mkw 0x0c9fdf27dc3770f0 0x2eebff07fc3ff0f0

def z1518 : W := mkw 0x807ecf76edd02222 0xef240f7efcc03333

def z1519 : W := mkw 0xc00257377fd573ff 0xcf2c0307ffc033ff

def z1520 : W := mkw 0x112020fa23088d0c 0x181000fe03000f0c

def z1521 : W := mkw 0x038defee003bbf00 0x2860ff7e003ff300

def z1522 : W := mkw 0x438c67fe6559bf15 0xdb3403fe0fc03f3f

def z1523 : W := mkw 0x0f9f472e5c3ffff0 0x0af903060c3ffff0

def z1524 : W := mkw 0x0101b8d9332ecccc 0x34dbfcf9f33fcccc

def z1525 : W := mkw 0x1cb65711ff1570fc 0x06280301ff0030fc

def z1526 : W := mkw 0x407c8d72e5411111 0xef240f7efcc03333

def z1527 : W := mkw 0x007c8d72e5400000 0x3c020ffef0000000

def z1528 : W := mkw 0x80003081021c2aaa 0xdbfff3870ffc3fff

def z1529 : W := mkw 0x007cadf6e5400000 0x3c000cfef0000000

def z1530 : W := mkw 0x4016df3bfd41d555 0xffbfffffffc3ffff

def z1531 : W := mkw 0x55013089122fdddd 0xdbfff3870fffffff

def z1532 : W := mkw 0x8a9e47264c913332 0xcb2403060cc03333

def z1533 : W := mkw 0x0000003221400000 0x190000fe03c00000

def z1534 : W := mkw 0x88fefff7efdd3aba 0xfffffffffffc3fff

def z1535 : W := mkw 0x17010008102ecfcc 0x00d90000003fcfcc

def z1536 : W := mkw 0x028c052200011100 0x0000000000000000

def z1537 : W := mkw 0x428c053a7541d555 0xffbf0fffffc3ffff

def z1538 : W := mkw 0x4c8100081037f5f5 0x00e90000003ff0f0

def z1539 : W := mkw 0x0068057265400000 0x3f020fffffc00000

def z1540 : W := mkw 0x03edeffe23fbbf00 0x39f3fffe03ffff00

def z1541 : W := mkw 0x1521a8c8802a8c00 0x30d3fcf8003fcc00

def z1542 : W := mkw 0xc00277af5eddffff 0xdbfff3870fffffff

def z1543 : W := mkw 0x0020bdf3e74c0888 0xfffffffffffc3fff

def z1544 : W := mkw 0x005205326dc00000 0x3f020fffffc00000

def z1545 : W := mkw 0x0105efc8002a8c00 0x30d3fff8003fcc00

def z1546 : W := mkw 0x807efff7efcc08aa 0xffdffffffffc0cff

def z1547 : W := mkw 0x5d810008103ffdfd 0xc0fd0000003fffff

def z1548 : W := mkw 0x112030d9330ccccc 0x34dbfcf9f33fcccc

def z1549 : W := mkw 0x4101adea446b9d11 0xfbf7fffe0cffff33

def z1550 : W := mkw 0x007efff3ef400000 0x3602fff9ff000000

def z1551 : W := mkw 0x400000081001d555 0xc01400000003cf0f

def z1552 : W := mkw 0x007ebdf3efc00000 0x3702fcf9ffc00000

def z1553 : W := mkw 0x007efff7efc00000 0x3fb3ffffffc03f00

def z1554 : W := mkw 0x0068bdf7e7c00000 0x3f02ffffffc00000

def z1555 : W := mkw 0x438defee447bbf11 0x38f3fffe003fff00

def z1556 : W := mkw 0x4000053275404055 0xff0e0fffffc000ff

def z1557 : W := mkw 0x532820fe23488f0d 0xd91400fe03c00f0f

def z1558 : W := mkw 0x007c8d72e5400000 0x26020f79fc000000

def z1559 : W := mkw 0x1d8100081023d454 0x000000000003c000

def z1560 : W := mkw 0x1020b8d1a300000c 0x3402fcf9f300000c

def z1561 : W := mkw 0x08fecf72ed513030 0x26200f78fc003030

def z1562 : W := mkw 0x0000053265400000 0xff0e0fffffc000ff

def z1563 : W := mkw 0x178deacc103eeecc 0x00d9f000003fcccc

def z1564 : W := mkw 0x02fefff7efd02200 0x3f02ffffffc00000

def z1565 : W := mkw 0x14721011bb8440cc 0x04080001f30000cc

def z1566 : W := mkw 0x038deacc003aae00 0x38f3fffe003fff00

def z1567 : W := mkw 0x9d810008103ffefe 0xc0fd0000003fffff

def z1568 : W := mkw 0x830a72c50a9c2aaa 0xdbfff3870ffc3fff

def z1569 : W := mkw 0x089657014c1530b0 0x02ebf3010c3c30f0

def z1570 : W := mkw 0x038defee003bbf00 0x38fbffff033fffcc

def z1571 : W := mkw 0x4000001075404055 0xdfbf0387ffc03fff

def z1572 : W := mkw 0x03810008103bff50 0x00f90000003ffff0

def z1573 : W := mkw 0x038962ee003bbf00 0x18f3f3fe003fff00

def z1574 : W := mkw 0x0cfd8d72e5620000 0x24000c78f0000000

def z1575 : W := mkw 0x400005085401d555 0xe6bf0f01fc03ffff

def z1576 : W := mkw 0x157ffacd9aaecccc 0x00d9f000003fcccc

def z1577 : W := mkw 0x9503728d1abeeeee 0x00d9f000003fcccc

def z1578 : W := mkw 0x006820f667c00000 0x1f0000ffffc00000

def z1579 : W := mkw 0x800277b76fdc2aaa 0x3f42fffffffc0000

def z1580 : W := mkw 0x000272850a9420a0 0xdbfff3870ffc3fff

def z1581 : W := mkw 0x4000003a3140c545 0xfd9f0cfff3c3cfcf

def z1582 : W := mkw 0x0cb7fad1ab3620a0 0x3442fcf9f33c0000

def z1583 : W := mkw 0x00700532e5400000 0x3f020fffffc00000

def z1584 : W := mkw 0x510000081009dd5d 0xc0bd00000003ffff

def z1585 : W := mkw 0x007efff7efc00000 0x3d00fcfef3c00000

def z1586 : W := mkw 0x4000000000011111 0xc024000000003333

def z1587 : W := mkw 0x007ccf76e5400000 0x2c000f7ef0000000

def z1588 : W := mkw 0x55010008102fdddd 0x00d90000003fcccc

def z1589 : W := mkw 0x1521b8d9b32ecccc 0x3450fcf8f33fcc0c

def z1590 : W := mkw 0x807efff7efc80a0a 0xffbfffffffc03fff

def z1591 : W := mkw 0x00a5ffd1a3333000 0x34e3fff9f33ff000

def z1592 : W := mkw 0xc000053a755dffff 0xffff0fffffffffff

def z1593 : W := mkw 0x00700010e5400000 0x04000000f0000000

def z1594 : W := mkw 0x0c97df01dc3770f0 0x2660ff00fc3ff030

def z1595 : W := mkw 0x805e77b76fdc2aaa 0xfffffffffffc3fff

def z1596 : W := mkw 0x1c301011f70440dc 0x04080001f30000cc

def z1597 : W := mkw 0x400000187541d555 0xc7bd0001ffc3ffff

def z1598 : W := mkw 0x0121b8d9b32acc44 0x34dbfcf9f33fcccc

def z1599 : W := mkw 0xc00000081009df5f 0xc0bd00000003ffff

def z1600 : W := mkw 0x40000008100ddddd 0xc0fd0000003fffff

def z1601 : W := mkw 0x4c0000081005d5f5 0xc0bd00000003ffff

def z1602 : W := mkw 0x838ffac50abe2aaa 0x0040f000003c0000

def z1603 : W := mkw 0x0f8100081023d550 0x000000000003c000

def z1604 : W := mkw 0x800252010a9420aa 0xc3eff3010ffc30ff

def z1605 : W := mkw 0x8f83728d1abffffa 0xdbfff3870fffffff

def z1606 : W := mkw 0xcc83728d1abfffff 0xdbfff3870fffffff

def z1607 : W := mkw 0xc002153b7fc5d5ff 0xffbf0fffffc3ffff

def z1608 : W := mkw 0x018defee003bbc00 0x38f3fffe003ffc00

def z1609 : W := mkw 0x007edf73efc00000 0x2702ff79ffc00000

def z1610 : W := mkw 0x80721533efc400aa 0xffbf0fffffc03fff

def z1611 : W := mkw 0x00780072e5400000 0x04000078f0000000

def z1612 : W := mkw 0x0085cf0010337040 0x24ebff01f03ff0c0

def z1613 : W := mkw 0x00708850e5400000 0x24000c78f0000000

def z1614 : W := mkw 0x0c8100081037f5f0 0x00f90000003ffff0

def z1615 : W := mkw 0x0020b8f3a3400000 0x3d02fcfff3c00000

def z1616 : W := mkw 0x038defee003bbf00 0xf9f7fffe03ffff0f

def z1617 : W := mkw 0x0421b8d9b326c4c4 0x34dbfcf9f33fcccc

def z1618 : W := mkw 0x0024ffd1a3000000 0x3402fff9f3000000

def z1619 : W := mkw 0x4f810008103ffff5 0xc0fd0000003fffff

def z1620 : W := mkw 0x0c97da01983660e0 0x26ebff01fc3ff0f0

def z1621 : W := mkw 0x400005081001d555 0xe0bf0f000003ffff

def z1622 : W := mkw 0xc00277b76fd13333 0xff26ffffffc03333

def z1623 : W := mkw 0x912230d92b8c8cae 0xd31c00f90fc00cff

def z1624 : W := mkw 0x038dcf6a0033b500 0x38f3fffe003fff00

def z1625 : W := mkw 0x407c8d7af541d555 0x24000c78f003c000

def z1626 : W := mkw 0x007230d1efc00000 0x170000f9ffc00000

def z1627 : W := mkw 0x157ffac58aae0888 0x0040f000003c0000

def z1628 : W := mkw 0x55010008102ecdcd 0xc0dd0000003fcfcf

def z1629 : W := mkw 0x0c97df01deb770f0 0x27ebff01fffff0f0

def z1630 : W := mkw 0x800210010a8400aa 0xdbbf03870fc03fff

def z1631 : W := mkw 0x001647004c000000 0x020003000c000000

def z1632 : W := mkw 0x4c8352091837f5f5 0xdbfff3870fffffff

def z1633 : W := mkw 0x54201011b34440cd 0xc50c0001f3c000cf

def z1634 : W := mkw 0x407c8d72e5411111 0x24000c78f0000000

def z1635 : W := mkw 0x0c121011fd0440f4 0x06080001ff0000fc

def z1636 : W := mkw 0x1501628c103eeecc 0x18fbf386003fffcc

def z1637 : W := mkw 0x0c97df01dc3770f0 0xe7efff01fffff0ff

def z1638 : W := mkw 0x007efff7efdc2aa0 0x3ffbfffffffc3ff0

def z1639 : W := mkw 0x4000002a1041d555 0xc9bd000600c3ffff

def z1640 : W := mkw 0x007ceff6e7c00000 0x3d02fffef3c00000

def z1641 : W := mkw 0x010deacc002a8c00 0x30d3fcf8003fcc00

def z1642 : W := mkw 0xc07effffffddffff 0xffffffffffffffff

def z1643 : W := mkw 0x04019801903660e0 0x24ebfc01f03ff0f0

def z1644 : W := mkw 0x007efff7efd420a0 0x3f42fffffffc0000

def z1645 : W := mkw 0x006825f667c00000 0x3d000cfef3c00000

def z1646 : W := mkw 0x1db7fac99a3ffcfc 0x00f9f000003ffcfc

def z1647 : W := mkw 0x406825fe77c1d555 0xffbf0fffffc3ffff

def z1648 : W := mkw 0x0309eaee003aaf00 0x38f3fffe003fff00

def z1649 : W := mkw 0x950310091aaeccee 0xc3dd00010fffccff

def z1650 : W := mkw 0x0501b8d9b12eccc4 0x34dbfcf9f33fcccc

def z1651 : W := mkw 0x000005187501d454 0x36bb0ff9ff03fcfc

def z1652 : W := mkw 0x0b9fefee083bbf20 0x38f3fffe003fff00

def z1653 : W := mkw 0x9521b8ddb3aecece 0x34dbfcf9f33fcccc

def z1654 : W := mkw 0x007efff7efc00000 0x3402fcf9f3000000

def z1655 : W := mkw 0x4000000010004055 0xc00c0000000000ff

def z1656 : W := mkw 0x08dfefe64cf33030 0x3be3fffe0cfff030

def z1657 : W := mkw 0x001edf63cc000000 0x2602ff79fc000000

def z1658 : W := mkw 0x5521b8c9922fdddd 0xc0fdf000003fffff

def z1659 : W := mkw 0x1db7df41dc3770f0 0x26ebff01fc3ff0f0

def z1660 : W := mkw 0x1521bdf3e76e0888 0x3f42fffffffc0000

def z1661 : W := mkw 0x807efff7efdc2aaa 0x2440fc78f03c0000

def z1662 : W := mkw 0x0000470054117050 0x26ebff01fc3ff0f0

def z1663 : W := mkw 0x152020d8330ccccc 0x101800f803000ccc

def z1664 : W := mkw 0x15010008103eeecc 0x00f90000003fffcc

def z1665 : W := mkw 0x8002421c3990e666 0xffbf0fffffc3ffff

def z1666 : W := mkw 0x03fffff7effb3b00 0x3f62fffffffc3300

def z1667 : W := mkw 0x1421b8d1b32640cc 0x34cbfcf9f33fc0cc

def z1668 : W := mkw 0x030defee002a8f00 0x38d3fffe003fcf00

def z1669 : W := mkw 0x0000001065400000 0x37020cf9ffc00000

def z1670 : W := mkw 0x0c979d01dc2750f0 0x26cbfc01fc3fc0f0

def z1671 : W := mkw 0x54721011ffc440dd 0xc70c0001ffc000ff

def z1672 : W := mkw 0x1521b8d1a3220000 0x3402fcf9f3000000

def z1673 : W := mkw 0x807272858a9c2aaa 0xdbfff3870ffc3fff

def z1674 : W := mkw 0x0000053221000000 0x3c020ffff3000000

def z1675 : W := mkw 0x0c959d01d42750d0 0x26ebff01fc3ff0f0

def z1676 : W := mkw 0x828e72850a9c2aaa 0xdbfff3870ffc3fff

def z1677 : W := mkw 0x800277af0a9dbfaa 0xfbffffff0fffffff

def z1678 : W := mkw 0x807efff7efdc2aaa 0xff4efffffffc00ff

def z1679 : W := mkw 0x002cbdf3a3000000 0x3402fcf9f3000000

def z1680 : W := mkw 0x038defea003bbd00 0x30f3fff8003ffc00

def z1681 : W := mkw 0x550100081023d555 0xc0bd00000003ffff

def z1682 : W := mkw 0x007ceff6e5400000 0x3f02ffffffc00000

def z1683 : W := mkw 0x005e77b76fc00000 0x3f02ffffffc00000

def z1684 : W := mkw 0x400000081001d555 0xd8bf03860003ffff

def z1685 : W := mkw 0x04859d01902750c0 0x24cbfc01f03fc0c0

def z1686 : W := mkw 0x038defee0033b500 0x38e3fffe003ff000

def z1687 : W := mkw 0x001effe7cc1c2aa0 0x3efbfffffc3c3ff0

def z1688 : W := mkw 0x001cefe6c4000000 0x3c02fffef0000000

def z1689 : W := mkw 0x0cf7df11fff770f0 0x27ebff01fffff0f0

def z1690 : W := mkw 0x147e5737ffc440cc 0x0f080307ffc000cc

def z1691 : W := mkw 0x007efff7efd02200 0x3f22ffffffc03300

def z1692 : W := mkw 0x0060001023c00000 0x0100000003c00000

def z1693 : W := mkw 0x838defee003bbf0a 0xf8f7fffe003fff0f

def z1694 : W := mkw 0x157d8d7af562c444 0x24000c78f003c000

def z1695 : W := mkw 0x007e8d72edc00000 0x27000c78fcc00000

def z1696 : W := mkw 0x512020d823488c0d 0xd11400f803c00c0f

def z1697 : W := mkw 0x0016ffb7efc00000 0x3f02ffffffc00000

def z1698 : W := mkw 0x400277bf7fc1d555 0xffbfffffffc3ffff

def z1699 : W := mkw 0x0f9defeed43bff50 0x3cf3fffef03fff00

def z1700 : W := mkw 0x0cfd8d72f5635050 0x24000c78f003c000

def z1701 : W := mkw 0x1f810008103ffffc 0x00f90000003ffffc

def z1702 : W := mkw 0x0f8100081037f5f0 0x00e90000003ff0f0

def z1703 : W := mkw 0xc89647264cd13333 0xcb2403060cc03333

def z1704 : W := mkw 0x4c97df23dc7771f1 0xffffff87ffffffff

def z1705 : W := mkw 0x802efff7ab9c2aaa 0xfffffffffffc3fff

def z1706 : W := mkw 0x007ab8f7efc00000 0x3f02fcffffc00000

def z1707 : W := mkw 0x807efff7efcc0aaa 0xff1effffffc00fff

def z1708 : W := mkw 0x400000081001d555 0xd9bd008603c3ffff

def z1709 : W := mkw 0x8c97fa858abe2aaa 0x0040f000003c0000

def z1710 : W := mkw 0x8072fad5efdc2aaa 0xfffffffffffc3fff

def z1711 : W := mkw 0x007effd5ef800000 0x3602fff9ff000000

def z1712 : W := mkw 0x1521b8d9b32ecccc 0xf7dffcf9ffffccff

def z1713 : W := mkw 0x007efff7efdc28a8 0x3ffbfffffffc3cfc

def z1714 : W := mkw 0x4000053a7541d555 0x3f020fffffc3c000

def z1715 : W := mkw 0x94201011b30440ee 0xc40c0001f30000ff

def z1716 : W := mkw 0x0c7efff7efc400a0 0x3f02ffffffc00000

def z1717 : W := mkw 0x800277855e9d7afa 0xffffff87ffffffff

def z1718 : W := mkw 0x1561b8d9b3eecccc 0x35dbfcf9f3ffcccc

def z1719 : W := mkw 0x038defee003bbf00 0x3850fcfe003fcf00

def z1720 : W := mkw 0x9521b8ddb3aecece 0xffffffffffffffff

def z1721 : W := mkw 0xc00267be6fd9bf3f 0xdb3403fe0fc03f3f

def z1722 : W := mkw 0x000010193104c4c4 0x34dbfcf9f33fcccc

def z1723 : W := mkw 0x4000053a7541d555 0xe4bd0c78f003ffff

def z1724 : W := mkw 0x0022fad1ab000000 0x3602fff9ff000000

def z1725 : W := mkw 0x4000052a1001d555 0xc8bd03060003ffff

def z1726 : W := mkw 0x15010008102acc4c 0x001000000003cc0c

def z1727 : W := mkw 0x400000081001d555 0x00b100000003ff00

def z1728 : W := mkw 0x15201019b30ccccc 0x04180001f3000ccc

def z1729 : W := mkw 0x438deacc103bff55 0xc0fdf000003fffff

def z1730 : W := mkw 0x03fd8d72e5620000 0x24000c78f0000000

def z1731 : W := mkw 0x132820dc23088e0c 0x101000f803000c0c

def z1732 : W := mkw 0x007efff7efc00000 0x3f9bffffffc00ccc

def z1733 : W := mkw 0x000005187501d454 0xffbf0fffffc3ffff

def z1734 : W := mkw 0x428c472644513311 0x0820030600003300

def z1735 : W := mkw 0x0c85df01903770f0 0x24ebff01f03ff0f0

def z1736 : W := mkw 0x0c139d01dc2750f0 0x26ebff01fc3ff0f0

def z1737 : W := mkw 0x83fffff7effe2aaa 0x3f42fffffffc0000

def z1738 : W := mkw 0x0421b8d1a3260080 0x3442fcf9f33c0000

def z1739 : W := mkw 0x157ffff7efee0888 0x3fdbfffffffc0ccc

def z1740 : W := mkw 0x007ebdf7efc00000 0x3f000cffffc00000

def z1741 : W := mkw 0x0501a8c8902acc40 0x34d3fcf8f03fcc00

def z1742 : W := mkw 0x4000052a5441d555 0xdbbf03870fc3ffff

def z1743 : W := mkw 0x0000053265411000 0x3fa30fffffc3f000

def z1744 : W := mkw 0x828e77a70a9d3baa 0xdbfff3870ffc3fff

def z1745 : W := mkw 0x00e5cf1023f33000 0x21e3ff0003fff000

def z1746 : W := mkw 0x5521b8d1a32f1999 0xf466fcf9f33c3333

def z1747 : W := mkw 0x950100081032e666 0xc02400000003f333

def z1748 : W := mkw 0x050030c9900cccc0 0x141800f9f0000cc0

def z1749 : W := mkw 0x001a30e7cc000000 0x1e0000fffc000000

def z1750 : W := mkw 0x115edf2fccc88c0c 0x2f12ff07fcc00c0c

def z1751 : W := mkw 0x102188102322000c 0x20c3fc00033fc00c

def z1752 : W := mkw 0x8403da059ab662ea 0xefefff07fffff3ff

def z1753 : W := mkw 0x0316df09cc088f00 0x2612ff01fc000f00

def z1754 : W := mkw 0x8103da4d0ab6a6aa 0xeb2c0f7f0fc3f3ff

def z1755 : W := mkw 0x155d35ab566ecccc 0x10dbf081033fcccc

def z1756 : W := mkw 0x4085cf1021733005 0xe1e7ff0003fff00f

def z1757 : W := mkw 0x0c97da33b97770f0 0x19e9f0fe03fff0f0

def z1758 : W := mkw 0x18b7cf106f33303c 0x22e3ff000f3ff03c

def z1759 : W := mkw 0x0d1230c9dc0cccf0 0x161800f9fc000cf0

def z1760 : W := mkw 0x1521bdebd66ecccc 0x0bd9f3060cffcccc

def z1761 : W := mkw 0x00003099330ccccc 0xffffffffffffffff

def z1762 : W := mkw 0x0001881021220000 0x34c3fcf9f33fc000

def z1763 : W := mkw 0x4401052a5467d5d5 0xcbfd03060cffffff

def z1764 : W := mkw 0x0d9747085c3ffcf0 0x02f903000c3ffcf0

def z1765 : W := mkw 0x03a11019a33bbf00 0x04f10001f33fff00

def z1766 : W := mkw 0x410025fa65499d15 0xdb3403fe0fc03f3f

def z1767 : W := mkw 0x08a0b8d1a3113030 0x3422fcf9f3003030

def z1768 : W := mkw 0x03ac67fe2319bf00 0x183003fe03003f00

def z1769 : W := mkw 0x03ff573feffbbf00 0x0ff10307ffffff00

def z1770 : W := mkw 0x0d9677c9dc1dfcf0 0x163803f9fc003cf0

def z1771 : W := mkw 0x5521bdebd66fdddd 0xcbfdf3060cffffff

def z1772 : W := mkw 0x042120d0332640c0 0x10c900f8033fc0c0

def z1773 : W := mkw 0x9503420c18b2e666 0xcb2403060cc3f333

def z1774 : W := mkw 0x01211019a32a8c00 0x04d10001f33fcc00

def z1775 : W := mkw 0x047e5737ffc440c0 0x0f080307ffc000c0

def z1776 : W := mkw 0x400035a3464d1999 0x10dbf081033c0ccc

def z1777 : W := mkw 0x94226294b9986a66 0xdff7f386fcfc3f33

def z1778 : W := mkw 0x10a5cf102333300c 0x20e3ff00033ff00c

def z1779 : W := mkw 0x0021b8d1a32a0800 0x34d3fcf9f33fcc00

def z1780 : W := mkw 0x83f31019efe795aa 0xc70c0001ffc3c0ff

def z1781 : W := mkw 0x0f000008100ccff0 0x0018000000000ff0

def z1782 : W := mkw 0x168cefe6101573cc 0x382afffe000033cc

def z1783 : W := mkw 0x9503728d1ab2e666 0xdb26f3870fc3f333

def z1784 : W := mkw 0x1400a8c0100440cc 0x300afcf8000000cc

def z1785 : W := mkw 0x8403ea849aba6a6a 0xff340f86ffc3ff3f

def z1786 : W := mkw 0x078d472e103fffc0 0x08f90306003fffc0

def z1787 : W := mkw 0x8022fad5ab982a2a 0xff36ffffffc03f3f

def z1788 : W := mkw 0x0913a8c84c2a8c30 0x32d3fcf80c3fcc30

def z1789 : W := mkw 0x017f573fefea8c00 0x0fd10307ffffcc00

def z1790 : W := mkw 0x1996df09cc19bc3c 0x2632ff01fc003c3c

def z1791 : W := mkw 0x140cefe6100440cc 0x380afffe000000cc

def z1792 : W := mkw 0x4000629475586a55 0x1cf3f386f03c3f00

def z1793 : W := mkw 0x0101a8c8002a8c00 0x34d3fcf9f03fcc00

def z1794 : W := mkw 0x070830ef900ccfc0 0x1c1800fff0000fc0

def z1795 : W := mkw 0x017e67fe6fc88c00 0x1b1003fe0fc00c00

def z1796 : W := mkw 0x00218850a1220000 0x24c3fc78f03fc000

def z1797 : W := mkw 0x047f67f67fe640c0 0x1bc903fe0fffc0c0

def z1798 : W := mkw 0x438defe6103a6a55 0xf84efffe003c00ff

def z1799 : W := mkw 0x0153a8c84cea8c00 0x33d3fcf80cffcc00

def z1800 : W := mkw 0x0cb767d07f3770f0 0x12e903f80f3ff0f0

def z1801 : W := mkw 0x512025e256495959 0xefaf0f07fcc3f3f3

def z1802 : W := mkw 0x03f1629ce57bbf00 0x1cf3f386f03fff00

def z1803 : W := mkw 0x8022fad5ab9422aa 0xff2effffffc033ff

def z1804 : W := mkw 0x0f9e77efdc1dfff0 0x1e3803fffc003ff0

def z1805 : W := mkw 0x005e421429800000 0x34020cf9f3000000

def z1806 : W := mkw 0x8f1a30efde8ccffa 0xdf1c00ffffc00fff

def z1807 : W := mkw 0x04019801902640c0 0x34cbfcf9f03fc0c0

def z1808 : W := mkw 0x00003099330ccccc 0x2440fc78f03fc000

def z1809 : W := mkw 0x009fffe7cc333000 0x3ee3fffffc3ff000

def z1810 : W := mkw 0x078c77ef901dffc0 0x1c3803fff0003fc0

def z1811 : W := mkw 0x0121b8d1a32a0800 0x34c3fcf9f33fc000

def z1812 : W := mkw 0x038deadc657bbf00 0x07f1f001ffffff00

def z1813 : W := mkw 0x5420152bc6459599 0xfbb70ffe0cc3ff33

def z1814 : W := mkw 0x12adcf362333330c 0x28e3ff06033ff30c

def z1815 : W := mkw 0x0000053265411000 0xffbf0fffffc3ffff

def z1816 : W := mkw 0x0022ca54a9800000 0x2f000f7efcc00000

def z1817 : W := mkw 0x046920f633e640c0 0x19c900fe03ffc0c0

def z1818 : W := mkw 0x0ca120d0333770f0 0x10e900f8033ff0f0

def z1819 : W := mkw 0x145eefe65cc440cc 0x3b0afffe0cc000cc

def z1820 : W := mkw 0x99b667dc6f99be3e 0xdb3403fe0fc03f3f

def z1821 : W := mkw 0x44001533f54551d5 0xcf2c0307ffc033ff

def z1822 : W := mkw 0x02a0b8d1a3113300 0x3422fcf9f3003300

def z1823 : W := mkw 0x557ffff7efef1999 0xff66fffffffc3333

def z1824 : W := mkw 0x0ceb5273397770f0 0x02ebf3790c3ff0f0

def z1825 : W := mkw 0x8103eacc0abaae2a 0xfbf7fffe0fffff3f

def z1826 : W := mkw 0x96ae5737bb9573ee 0xcf2c0307ffc033ff

def z1827 : W := mkw 0x04019841902640c0 0x24cbfc79f03fc0c0

def z1828 : W := mkw 0x0101a8c8802a8c00 0x34d3fcf8f03fcc00

def z1829 : W := mkw 0x955f472e5cf2e666 0xcb2403060cc3f333

def z1830 : W := mkw 0x0021b8d1a32e0888 0x34dbfcf9f33fcccc

def z1831 : W := mkw 0x44019d3be5679595 0xdb74f3fe0ffc3f3f

def z1832 : W := mkw 0xc002728d1a9dffff 0x1b42f3870fffc000

def z1833 : W := mkw 0x4101a8c8446a8c11 0xf3d7fcf80cffcc33

def z1834 : W := mkw 0x4002523b2954a5a5 0x02ebf3790c3c30f0

def z1835 : W := mkw 0x9122525d2994a6a6 0xcbeff37f0cfc33f3

def z1836 : W := mkw 0x01731019efea8c00 0x07d10001ffffcc00

def z1837 : W := mkw 0x0449982790e640c0 0x2dcbfc07f0ffc0c0

def z1838 : W := mkw 0x44019823906641c1 0xedcffc07f0ffc3c3

def z1839 : W := mkw 0x0cff67f67ff770f0 0x1be903fe0ffff0f0

def z1840 : W := mkw 0x06099827902643c0 0x2ccbfc07f03fc3c0

def z1841 : W := mkw 0x1116df09cc088c0c 0x2612ff01fc000c0c

def z1842 : W := mkw 0x1521b8d1a32e0888 0x34c3fcf9f33fc000

def z1843 : W := mkw 0x0421b8d1a3260080 0x34c3fcf9f33fc000

def z1844 : W := mkw 0x8ce920f633eb5a5a 0xd91400fe03c3cf0f

def z1845 : W := mkw 0x4101052a546bdd55 0xcbfd03060cffffff

def z1846 : W := mkw 0x8002421c3990e666 0x349b0cf9f303cccc

def z1847 : W := mkw 0x5521bdf3e76f1999 0xff66fffffffc3333

def z1848 : W := mkw 0x1100980980088c0c 0x2412fc01f0000c0c

def z1849 : W := mkw 0x0021b8d1a3260080 0x34cbfcf9f33fc0c0

def z1850 : W := mkw 0x4101adf2756b5955 0xcf6cf307fffc33ff

def z1851 : W := mkw 0x8022ca54a99c2aaa 0xeffd0f7efcfc3fff

def z1852 : W := mkw 0x03ad573fa33bbf00 0x0cf10307f33fff00

def z1853 : W := mkw 0x8022ca54a9902222 0xef240f7efcc03333

def z1854 : W := mkw 0x4c97df09cc36a5a5 0xe656ff01fc3c0f0f

def z1855 : W := mkw 0x0cb65711ff1570f0 0x06280301ff0030f0

def z1856 : W := mkw 0x0c0cefe6100440f0 0x380afffe000000f0

def z1857 : W := mkw 0x800277b76fdc2aaa 0xe4fdfc78f03c3fff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5]),(0,[z6,z2,z3,z4,z5,z7]),(0,[z8,z9,z2,z3,z4,z5]),(0,[z10,z2,z3,z4,z11,z12])],[(0,[z10,z13,z3,z4,z5,z14]),(0,[z10,z15,z13,z3,z4,z5]),(0,[z16,z10,z2,z17,z4,z5]),(0,[z16,z18,z19,z2,z4,z5])],[(0,[z20,z1,z2,z3,z4,z5]),(0,[z6,z10,z21,z2,z4,z5]),(0,[z10,z22,z3,z4,z5,z11]),(0,[z19,z10,z3,z4,z23,z5]),(0,[z24,z2,z25,z3,z4,z5]),(0,[z10,z2,z26,z3,z4,z5]),(0,[z19,z27,z2,z3,z4,z5])],[(0,[z19,z28,z29,z3,z4,z5]),(0,[z19,z30,z31,z4,z5,z32]),(0,[z19,z33,z10,z31,z4,z5]),(0,[z19,z34,z2,z3,z4,z5]),(0,[z19,z10,z31,z4,z5,z35]),(0,[z19,z36,z37,z3,z4,z38]),(0,[z39,z19,z2,z3,z4,z5]),(0,[z19,z10,z40,z41,z4,z5])],[(0,[z8,z10,z2,z3,z42,z5]),(0,[z19,z10,z43,z3,z4,z5]),(0,[z44,z19,z30,z2,z4,z5]),(0,[z45,z10,z2,z3,z4,z5])],[(0,[z19,z10,z46,z3,z4,z5]),(0,[z6,z47,z30,z2,z4,z5]),(0,[z48,z10,z49,z2,z4,z5]),(1,[z50,z47,z3,z4,z5]),(0,[z19,z2,z3,z4,z5,z51]),(0,[z52,z10,z31,z3,z4,z5])],[(0,[z53,z10,z2,z4,z5,z11]),(0,[z54,z19,z2,z3,z4,z32]),(0,[z19,z10,z3,z4,z5,z55]),(0,[z19,z10,z56,z3,z4,z5]),(0,[z19,z57,z2,z3,z4,z5]),(0,[z19,z3,z4,z58,z59,z5]),(0,[z60,z61,z10,z2,z3,z5])],[(0,[z62,z30,z63,z2,z4,z5]),(0,[z64,z19,z10,z3,z4,z65]),(0,[z19,z10,z66,z3,z4,z5])],[(0,[z67,z1,z2,z3,z4,z5]),(0,[z6,z10,z2,z3,z5,z68]),(0,[z69,z19,z10,z70,z4,z5]),(0,[z10,z2,z3,z4,z71,z5]),(0,[z72,z10,z2,z3,z4,z5])],[(0,[z10,z2,z3,z4,z73,z11]),(0,[z10,z74,z13,z3,z4,z5]),(0,[z19,z30,z2,z75,z4,z5]),(0,[z19,z10,z2,z4,z76,z5])],[(0,[z77,z78,z2,z3,z4,z5]),(0,[z6,z79,z10,z2,z4,z5]),(0,[z80,z19,z2,z3,z81,z5]),(0,[z19,z10,z2,z82,z83,z5]),(0,[z84,z2,z25,z3,z4,z5])],[(0,[z85,z10,z86,z3,z4,z5]),(0,[z87,z10,z2,z3,z4,z5]),(0,[z19,z88,z25,z3,z4,z5]),(0,[z19,z10,z86,z4,z5,z89]),(0,[z61,z90,z19,z10,z2,z3])],[(0,[z2,z25,z3,z4,z5,z91]),(0,[z92,z19,z2,z25,z3,z93]),(0,[z19,z94,z3,z4,z58,z5])],[(0,[z6,z95,z30,z2,z4,z5]),(0,[z10,z86,z3,z17,z4,z5]),(0,[z48,z10,z3,z4,z59,z5]),(0,[z19,z30,z96,z31,z4,z5]),(0,[z97,z19,z2,z3,z81,z5]),(0,[z19,z10,z4,z98,z99,z5]),(0,[z100,z10,z2,z3,z4,z5])],[(0,[z10,z13,z3,z101,z4,z5]),(0,[z19,z30,z2,z102,z4,z5]),(0,[z19,z9,z2,z103,z4,z104])],[(0,[z105,z10,z106,z3,z4,z5]),(0,[z10,z2,z3,z4,z11,z91]),(0,[z19,z10,z107,z3,z4,z5]),(0,[z108,z2,z25,z3,z4,z5]),(0,[z19,z109,z10,z31,z4,z5])],[(0,[z77,z110,z2,z3,z4,z5]),(0,[z10,z2,z3,z4,z111,z5]),(0,[z112,z19,z10,z2,z113,z5])],[(0,[z19,z2,z3,z114,z115,z5])],[(0,[z8,z10,z31,z116,z4,z5]),(0,[z48,z117,z10,z2,z4,z5]),(0,[z19,z10,z2,z118,z4,z5]),(0,[z10,z2,z3,z4,z5,z119]),(0,[z120,z10,z2,z3,z4,z5]),(0,[z19,z10,z3,z121,z122,z5])],[(0,[z6,z30,z33,z2,z4,z5]),(0,[z48,z30,z10,z31,z4,z5]),(0,[z10,z2,z3,z123,z4,z5]),(0,[z19,z10,z2,z124,z4,z5]),(0,[z10,z125,z86,z3,z4,z5])],[(0,[z6,z105,z10,z31,z4,z5]),(0,[z126,z6,z10,z31,z4,z5]),(0,[z92,z6,z10,z2,z3,z93]),(0,[z16,z10,z2,z4,z5,z11]),(0,[z50,z10,z31,z3,z4,z5]),(0,[z127,z30,z10,z2,z4,z5]),(0,[z128,z33,z10,z31,z4,z5]),(0,[z129,z10,z2,z3,z4,z5])],[(0,[z6,z10,z130,z31,z4,z5]),(0,[z30,z2,z131,z3,z4,z5]),(0,[z10,z3,z17,z4,z59,z5]),(0,[z132,z10,z2,z3,z4,z11]),(0,[z128,z10,z63,z2,z4,z5]),(0,[z19,z10,z2,z133,z4,z5])],[(0,[z19,z10,z31,z134,z4,z5]),(0,[z6,z30,z2,z25,z4,z5]),(0,[z8,z16,z10,z2,z4,z5]),(0,[z135,z19,z2,z25,z3,z4]),(0,[z2,z25,z3,z136,z4,z5]),(0,[z19,z10,z31,z137,z4,z5]),(0,[z19,z10,z86,z138,z4,z5])],[(0,[z8,z139,z2,z3,z114,z5]),(0,[z10,z2,z140,z3,z4,z5]),(0,[z141,z2,z3,z17,z4,z5]),(0,[z19,z30,z2,z142,z4,z5]),(0,[z143,z10,z86,z3,z4,z5]),(0,[z19,z10,z15,z144,z4,z5]),(0,[z19,z10,z94,z3,z4,z5]),(0,[z10,z2,z4,z145,z146,z5]),(0,[z2,z3,z4,z5,z147,z7])],[(0,[z105,z10,z148,z3,z4,z5]),(0,[z48,z10,z31,z3,z4,z149]),(0,[z19,z10,z3,z150,z4,z5]),(0,[z10,z2,z3,z4,z5,z151]),(0,[z16,z152,z19,z10,z4,z5])],[(0,[z153,z1,z2,z3,z4,z5]),(0,[z19,z154,z2,z3,z4,z5]),(0,[z19,z117,z10,z2,z4,z155])],[(0,[z10,z2,z3,z17,z4,z5]),(0,[z156,z19,z10,z31,z4,z5]),(0,[z30,z2,z3,z4,z146,z5]),(0,[z19,z25,z3,z4,z157,z5]),(0,[z10,z86,z3,z158,z4,z5]),(0,[z19,z2,z138,z4,z5,z159]),(0,[z160,z10,z2,z3,z4,z5])],[(0,[z19,z2,z161,z3,z4,z5]),(0,[z126,z19,z10,z31,z4,z5]),(0,[z19,z63,z86,z25,z4,z5]),(0,[z19,z162,z25,z3,z4,z5]),(0,[z19,z36,z2,z4,z5,z163]),(0,[z164,z10,z2,z3,z4,z5]),(0,[z16,z10,z2,z4,z5,z165])],[(0,[z10,z37,z3,z4,z38,z11]),(0,[z166,z10,z31,z3,z4,z5])],[],[(0,[z8,z10,z2,z3,z167,z5]),(0,[z19,z2,z3,z4,z5,z168]),(0,[z6,z10,z31,z4,z169,z5]),(0,[z135,z6,z10,z2,z3,z4]),(0,[z170,z10,z31,z3,z4,z5]),(0,[z171,z10,z13,z3,z172,z5]),(0,[z19,z10,z3,z4,z5,z173]),(0,[z19,z10,z2,z174,z4,z5])],[(0,[z10,z86,z3,z175,z4,z5]),(0,[z6,z30,z2,z176,z4,z5]),(0,[z171,z6,z10,z31,z4,z5]),(0,[z8,z33,z2,z25,z4,z5]),(0,[z10,z63,z2,z177,z4,z5]),(0,[z152,z48,z10,z3,z4,z5]),(0,[z19,z47,z10,z178,z4,z5]),(0,[z19,z2,z25,z3,z4,z179]),(0,[z180,z10,z137,z2,z4,z5])]],
   [[(0,[z6,z10,z181,z182,z4,z5]),(0,[z61,z48,z10,z2,z3,z5])],[(0,[z19,z10,z2,z183,z4,z5]),(1,[z62,z30,z2,z4,z5]),(0,[z97,z19,z2,z3,z184,z5])],[(0,[z19,z10,z86,z185,z4,z5]),(0,[z8,z36,z2,z3,z4,z5]),(0,[z19,z33,z186,z25,z4,z5]),(0,[z19,z2,z25,z4,z145,z5]),(0,[z19,z10,z162,z3,z4,z5])],[(0,[z10,z31,z86,z13,z4,z5]),(0,[z48,z187,z2,z3,z4,z5]),(0,[z19,z188,z2,z3,z4,z5]),(0,[z108,z10,z2,z3,z5,z68])],[(0,[z189,z30,z2,z3,z4,z5])],[(0,[z6,z30,z10,z2,z4,z5]),(0,[z171,z6,z10,z3,z172,z5]),(0,[z190,z19,z30,z2,z4,z5]),(0,[z10,z2,z191,z3,z4,z5]),(0,[z19,z10,z3,z122,z172,z5]),(0,[z135,z19,z10,z2,z3,z4]),(0,[z19,z10,z138,z4,z5,z192]),(0,[z19,z10,z2,z193,z194,z5])],[(0,[z19,z195,z2,z3,z4,z5]),(1,[z6,z31,z25,z4,z5]),(0,[z10,z2,z3,z4,z196,z5]),(0,[z48,z197,z2,z3,z4,z5]),(0,[z48,z10,z2,z4,z5,z89]),(0,[z48,z10,z31,z4,z5,z198]),(0,[z199,z10,z2,z3,z4,z5])],[(0,[z10,z2,z3,z158,z4,z5]),(0,[z10,z2,z3,z200,z4,z5]),(0,[z201,z10,z2,z3,z4,z5]),(0,[z19,z95,z10,z178,z4,z5]),(0,[z19,z10,z2,z3,z5,z202]),(0,[z19,z10,z2,z103,z4,z203]),(0,[z204,z10,z2,z3,z4,z5])],[(0,[z19,z205,z2,z3,z4,z5]),(0,[z206,z10,z2,z3,z4,z5]),(0,[z19,z207,z2,z3,z4,z208])],[(0,[z77,z209,z2,z3,z4,z5]),(0,[z10,z2,z3,z17,z210,z5]),(0,[z112,z8,z10,z31,z4,z5]),(0,[z8,z211,z2,z3,z4,z5])],[(0,[z77,z212,z2,z3,z4,z5]),(0,[z19,z134,z2,z25,z4,z5]),(0,[z213,z2,z13,z3,z4,z5]),(0,[z8,z31,z25,z3,z4,z5]),(0,[z10,z2,z3,z214,z4,z5]),(0,[z141,z2,z3,z4,z5,z11]),(0,[z215,z2,z25,z3,z4,z5]),(0,[z19,z216,z2,z3,z4,z5])],[(0,[z217,z10,z2,z3,z4,z5]),(0,[z218,z2,z3,z17,z4,z5]),(0,[z219,z30,z2,z3,z4,z5]),(1,[z19,z2,z220,z4,z5]),(0,[z221,z10,z2,z3,z4,z5])],[(0,[z10,z2,z3,z175,z4,z5]),(0,[z48,z2,z3,z4,z5,z159]),(0,[z112,z19,z10,z2,z81,z5]),(0,[z19,z10,z222,z3,z4,z5]),(0,[z19,z10,z223,z3,z4,z5]),(0,[z112,z19,z10,z2,z224,z5])],[(0,[z10,z2,z3,z4,z5,z11]),(0,[z19,z225,z2,z3,z4,z5]),(0,[z61,z19,z10,z31,z3,z5]),(0,[z226,z19,z10,z3,z227,z5]),(0,[z19,z10,z37,z3,z4,z228])],[(1,[z229,z2,z3,z4,z5]),(0,[z6,z230,z2,z3,z4,z5]),(0,[z231,z10,z2,z3,z4,z5]),(0,[z19,z30,z31,z4,z203,z5]),(0,[z232,z19,z10,z31,z4,z5]),(0,[z19,z10,z3,z233,z4,z5])],[(0,[z234,z10,z2,z3,z4,z5]),(0,[z16,z19,z2,z25,z4,z5])],[(0,[z6,z30,z2,z235,z4,z5]),(0,[z10,z86,z3,z236,z4,z5]),(0,[z237,z10,z31,z3,z4,z5]),(0,[z19,z86,z238,z3,z4,z5])],[(0,[z19,z2,z3,z4,z239,z5]),(0,[z48,z10,z2,z138,z4,z5]),(0,[z19,z33,z10,z94,z4,z5])],[(0,[z19,z30,z2,z240,z4,z5])],[(0,[z19,z30,z2,z193,z82,z5]),(0,[z19,z10,z74,z4,z5,z198])],[(0,[z241,z10,z2,z3,z4,z91]),(0,[z10,z2,z3,z4,z242,z5]),(0,[z10,z2,z3,z4,z5,z165]),(0,[z19,z10,z137,z37,z4,z5])],[(0,[z243,z19,z53,z10,z4,z5]),(0,[z6,z244,z30,z2,z4,z5]),(0,[z10,z2,z13,z4,z98,z5]),(0,[z47,z235,z3,z17,z4,z5]),(0,[z30,z2,z82,z4,z5,z11]),(0,[z245,z19,z10,z3,z246,z4]),(0,[z61,z19,z34,z2,z3,z5])],[(0,[z6,z247,z28,z3,z4,z5]),(0,[z6,z10,z31,z4,z5,z248]),(0,[z10,z31,z3,z249,z4,z5]),(0,[z48,z10,z86,z3,z4,z11]),(0,[z10,z2,z3,z4,z250,z5]),(0,[z19,z30,z31,z251,z4,z5]),(0,[z19,z10,z252,z3,z4,z5]),(0,[z253,z10,z86,z3,z4,z5])],[(0,[z112,z10,z2,z3,z175,z5]),(0,[z16,z6,z10,z2,z4,z5]),(0,[z90,z10,z2,z17,z4,z198]),(0,[z19,z10,z254,z3,z4,z5]),(0,[z10,z86,z3,z4,z5,z255]),(0,[z19,z2,z3,z4,z256,z5])],[(0,[z48,z10,z2,z3,z4,z257]),(0,[z8,z69,z30,z2,z4,z5]),(0,[z19,z30,z258,z31,z4,z5]),(0,[z259,z10,z2,z3,z4,z5])],[(0,[z6,z260,z10,z2,z4,z5]),(0,[z261,z2,z3,z17,z4,z248]),(0,[z30,z86,z3,z4,z5,z11]),(0,[z10,z86,z262,z3,z4,z5]),(0,[z50,z19,z47,z3,z4,z5]),(0,[z92,z19,z10,z2,z3,z263]),(0,[z264,z10,z2,z3,z4,z5])],[(0,[z2,z3,z17,z4,z5,z265]),(0,[z48,z10,z2,z3,z4,z266])],[(0,[z19,z30,z40,z3,z4,z5]),(1,[z19,z10,z3,z122,z5])],[(0,[z19,z267,z31,z3,z4,z5]),(0,[z48,z10,z74,z3,z4,z5]),(0,[z78,z10,z86,z3,z4,z5]),(0,[z50,z47,z2,z3,z4,z5]),(1,[z19,z30,z268,z4,z5]),(0,[z19,z10,z2,z269,z4,z5]),(0,[z10,z2,z3,z4,z270,z179])],[(0,[z10,z2,z3,z4,z271,z5]),(0,[z6,z2,z272,z3,z4,z5]),(0,[z273,z10,z2,z3,z5,z11]),(0,[z19,z30,z274,z31,z4,z5])],[(0,[z6,z33,z10,z275,z4,z5]),(0,[z218,z2,z3,z4,z5,z11]),(0,[z19,z276,z2,z3,z4,z5]),(0,[z16,z19,z10,z2,z4,z5])],[(0,[z19,z10,z277,z3,z4,z5]),(0,[z10,z2,z3,z278,z4,z5]),(0,[z108,z30,z2,z4,z5,z198]),(0,[z10,z2,z3,z4,z5,z279]),(0,[z92,z19,z10,z2,z280,z3]),(0,[z281,z19,z10,z3,z4,z5])]],
   [[(0,[z282,z10,z2,z3,z4,z5]),(0,[z112,z10,z2,z283,z4,z5]),(0,[z19,z30,z3,z4,z5,z284]),(0,[z19,z10,z31,z176,z4,z5]),(0,[z108,z30,z10,z2,z4,z5]),(0,[z285,z19,z10,z2,z3,z4])],[(0,[z6,z286,z2,z3,z4,z5]),(0,[z19,z287,z2,z3,z4,z5]),(0,[z10,z37,z3,z17,z4,z38]),(0,[z19,z47,z235,z3,z4,z5]),(0,[z19,z117,z10,z31,z4,z5]),(0,[z288,z10,z2,z41,z4,z5]),(0,[z19,z10,z289,z4,z5,z290])],[(0,[z10,z291,z2,z3,z4,z5]),(0,[z19,z292,z293,z2,z4,z5]),(1,[z6,z10,z294,z4,z5]),(0,[z10,z2,z3,z5,z11,z295]),(0,[z48,z2,z3,z4,z296,z5]),(0,[z297,z10,z86,z3,z4,z5]),(0,[z19,z10,z4,z145,z59,z5])],[(0,[z48,z10,z2,z3,z4,z298]),(0,[z10,z2,z3,z4,z5,z299]),(0,[z19,z30,z10,z300,z4,z5]),(0,[z30,z2,z13,z103,z4,z5]),(0,[z10,z2,z3,z4,z5,z301]),(0,[z61,z108,z10,z2,z3,z5])],[(0,[z302,z6,z30,z2,z4,z5]),(0,[z19,z10,z3,z4,z5,z303]),(0,[z304,z10,z2,z3,z4,z5]),(0,[z19,z305,z2,z3,z4,z306])],[(0,[z10,z307,z308,z3,z4,z5]),(0,[z2,z25,z3,z175,z4,z5]),(0,[z85,z10,z2,z3,z4,z5]),(0,[z309,z48,z30,z2,z4,z5]),(0,[z19,z40,z25,z3,z4,z5]),(0,[z19,z310,z10,z31,z4,z5]),(0,[z10,z2,z131,z103,z4,z104])],[(0,[z10,z2,z262,z3,z4,z5]),(0,[z19,z10,z70,z3,z4,z5]),(0,[z10,z2,z144,z17,z4,z5]),(0,[z30,z63,z311,z2,z4,z5])],[(0,[z312,z10,z2,z3,z4,z5]),(0,[z10,z181,z3,z17,z4,z5]),(0,[z10,z313,z13,z3,z121,z5]),(0,[z64,z189,z10,z2,z3,z4])],[(0,[z6,z314,z10,z3,z4,z5]),(0,[z315,z30,z2,z3,z4,z5]),(0,[z85,z10,z2,z3,z4,z316]),(1,[z8,z30,z31,z4,z5]),(0,[z19,z30,z2,z317,z4,z5])],[(0,[z139,z2,z13,z3,z114,z5]),(0,[z171,z19,z36,z3,z4,z5])],[(0,[z48,z10,z31,z86,z4,z5]),(0,[z10,z2,z318,z3,z4,z5]),(0,[z90,z19,z10,z2,z68,z198])],[(0,[z10,z1,z134,z2,z4,z5]),(0,[z10,z2,z3,z319,z320,z5]),(0,[z10,z2,z3,z4,z321,z11]),(0,[z19,z10,z37,z3,z4,z203]),(0,[z19,z322,z2,z3,z4,z5])],[(0,[z10,z2,z323,z3,z4,z5]),(0,[z324,z10,z2,z3,z4,z5]),(0,[z19,z10,z325,z3,z4,z5])],[(0,[z326,z8,z10,z31,z4,z5]),(0,[z19,z10,z2,z3,z4,z327]),(0,[z328,z10,z2,z41,z4,z5])],[(0,[z69,z10,z86,z13,z4,z5]),(0,[z10,z2,z3,z329,z4,z5]),(0,[z19,z10,z2,z113,z330,z5])],[(0,[z16,z19,z2,z4,z5,z265])],[(0,[z19,z331,z2,z3,z4,z5]),(0,[z19,z10,z332,z3,z4,z5]),(0,[z333,z10,z2,z3,z4,z5])],[(0,[z19,z10,z86,z3,z4,z5]),(0,[z48,z334,z10,z3,z4,z5]),(0,[z19,z47,z335,z3,z4,z5]),(0,[z261,z19,z30,z31,z4,z5]),(0,[z10,z2,z3,z4,z146,z336])],[(0,[z337,z2,z3,z17,z4,z5]),(0,[z338,z10,z31,z2,z4,z5]),(0,[z48,z10,z339,z3,z4,z5]),(0,[z189,z2,z25,z3,z4,z5]),(0,[z340,z10,z31,z3,z4,z5]),(0,[z10,z2,z3,z341,z4,z5]),(0,[z19,z2,z3,z4,z5,z342])],[(0,[z10,z2,z343,z3,z4,z5]),(0,[z344,z10,z2,z3,z4,z5]),(0,[z345,z10,z2,z3,z4,z5]),(0,[z346,z19,z30,z31,z4,z5]),(0,[z152,z19,z10,z3,z347,z4])],[(0,[z33,z10,z31,z13,z4,z5]),(1,[z348,z10,z2,z4,z5]),(0,[z92,z19,z10,z2,z3,z184]),(0,[z19,z10,z349,z3,z4,z5]),(0,[z350,z10,z2,z3,z4,z5]),(0,[z61,z19,z10,z2,z104,z5])],[(0,[z19,z10,z2,z3,z4,z351]),(0,[z19,z10,z31,z3,z4,z155]),(0,[z10,z2,z3,z4,z5,z352]),(0,[z92,z19,z353,z2,z3,z93])],[(0,[z67,z53,z2,z3,z4,z5]),(0,[z6,z10,z2,z354,z4,z5]),(0,[z8,z355,z10,z2,z4,z5]),(0,[z8,z10,z2,z3,z17,z5]),(0,[z353,z2,z3,z17,z4,z5]),(0,[z2,z25,z3,z236,z4,z5]),(0,[z30,z2,z3,z4,z271,z5]),(0,[z19,z10,z31,z4,z5,z356]),(0,[z10,z2,z357,z3,z4,z5])],[],[(0,[z19,z10,z3,z4,z5,z358]),(0,[z8,z10,z15,z3,z4,z5]),(0,[z10,z2,z194,z17,z4,z5]),(0,[z19,z30,z2,z4,z5,z359]),(0,[z360,z19,z10,z31,z4,z5])],[(0,[z10,z2,z3,z4,z361,z5]),(0,[z8,z10,z2,z4,z98,z5]),(0,[z19,z30,z31,z4,z5,z362]),(0,[z363,z10,z2,z3,z4,z5])],[(0,[z6,z30,z2,z4,z5,z364]),(0,[z10,z181,z3,z4,z5,z11])],[(0,[z6,z30,z2,z114,z4,z5]),(0,[z170,z112,z30,z2,z4,z5]),(0,[z19,z10,z31,z365,z4,z5])],[(0,[z19,z10,z2,z366,z4,z5]),(0,[z19,z10,z2,z367,z4,z5]),(0,[z10,z2,z3,z4,z368,z11]),(0,[z315,z10,z31,z2,z4,z5]),(0,[z6,z10,z31,z63,z4,z5]),(0,[z10,z2,z13,z4,z5,z89]),(0,[z369,z10,z2,z3,z4,z5]),(0,[z30,z2,z3,z4,z5,z299]),(0,[z171,z19,z286,z3,z172,z5])],[(0,[z67,z370,z2,z3,z4,z5]),(0,[z19,z371,z213,z2,z4,z5]),(0,[z372,z6,z30,z2,z4,z5]),(0,[z64,z10,z2,z13,z3,z4])],[(0,[z19,z10,z2,z82,z113,z5])],[(0,[z127,z10,z31,z3,z4,z5]),(0,[z19,z10,z233,z116,z4,z5])]],
   [[(0,[z229,z1,z2,z3,z4,z5]),(0,[z10,z300,z3,z4,z5,z11]),(0,[z245,z19,z25,z3,z4,z192])],[(0,[z19,z2,z3,z4,z296,z5]),(0,[z19,z373,z2,z3,z4,z5])],[(0,[z6,z30,z374,z2,z4,z5]),(0,[z19,z10,z375,z3,z4,z5]),(0,[z33,z2,z25,z17,z4,z5]),(0,[z90,z10,z2,z4,z11,z198]),(0,[z376,z10,z2,z3,z4,z5]),(0,[z128,z10,z86,z3,z4,z5]),(0,[z377,z10,z2,z3,z4,z5]),(0,[z10,z2,z3,z378,z4,z5])],[(0,[z245,z19,z10,z3,z4,z379]),(0,[z19,z2,z3,z380,z4,z5]),(0,[z19,z10,z3,z4,z381,z5])],[(0,[z6,z10,z2,z382,z4,z5]),(0,[z326,z10,z2,z283,z4,z5]),(0,[z19,z10,z383,z3,z4,z5]),(0,[z19,z10,z2,z384,z4,z5]),(0,[z19,z47,z385,z3,z4,z5]),(0,[z19,z117,z10,z4,z157,z5]),(0,[z386,z10,z2,z3,z4,z5])],[(0,[z19,z387,z292,z2,z4,z5]),(0,[z10,z2,z3,z4,z388,z5]),(0,[z19,z10,z3,z4,z157,z5]),(0,[z19,z30,z31,z4,z208,z5]),(0,[z291,z2,z25,z3,z4,z5]),(0,[z19,z2,z389,z138,z4,z5]),(0,[z141,z2,z3,z4,z390,z5])],[(0,[z10,z2,z3,z4,z5,z391]),(1,[z19,z2,z3,z392,z5]),(0,[z19,z393,z2,z3,z4,z5]),(0,[z92,z394,z10,z2,z3,z93])],[(0,[z10,z292,z311,z2,z4,z5]),(0,[z10,z2,z13,z138,z4,z5]),(0,[z8,z10,z3,z4,z59,z5]),(0,[z19,z47,z395,z3,z4,z5]),(0,[z396,z10,z2,z3,z4,z5])],[(0,[z126,z10,z2,z3,z4,z5]),(0,[z10,z2,z3,z4,z390,z5]),(0,[z10,z31,z3,z4,z5,z12]),(0,[z19,z30,z2,z4,z397,z5]),(0,[z19,z10,z398,z3,z4,z5]),(0,[z399,z10,z2,z3,z4,z5]),(0,[z19,z10,z3,z4,z400,z192])],[(0,[z10,z31,z17,z4,z397,z5]),(0,[z353,z2,z3,z4,z5,z11]),(0,[z401,z10,z31,z3,z4,z5])],[(0,[z6,z30,z2,z4,z402,z5]),(0,[z19,z10,z403,z3,z4,z5])],[(0,[z19,z10,z2,z4,z404,z5]),(0,[z19,z405,z2,z3,z4,z5]),(0,[z2,z3,z4,z58,z5,z11]),(0,[z406,z10,z86,z3,z4,z5]),(0,[z407,z10,z2,z3,z4,z5]),(0,[z19,z2,z408,z3,z4,z5])],[(0,[z48,z10,z2,z3,z4,z5]),(0,[z10,z31,z3,z4,z5,z409]),(0,[z8,z117,z10,z2,z4,z5]),(0,[z19,z10,z410,z3,z4,z5]),(0,[z19,z10,z3,z4,z5,z411]),(0,[z19,z10,z37,z138,z4,z38])],[(0,[z33,z10,z2,z4,z5,z364]),(0,[z8,z30,z10,z31,z4,z5]),(0,[z412,z10,z2,z3,z4,z5]),(0,[z19,z30,z10,z162,z4,z5])],[(0,[z10,z2,z413,z13,z4,z5]),(0,[z19,z10,z414,z3,z4,z5]),(0,[z338,z33,z10,z2,z4,z5]),(0,[z50,z47,z235,z3,z4,z5]),(0,[z19,z10,z2,z3,z4,z415]),(0,[z153,z370,z2,z3,z4,z5]),(1,[z61,z19,z10,z31,z5])],[(0,[z48,z10,z2,z3,z4,z316]),(0,[z2,z3,z4,z5,z11,z265]),(0,[z416,z2,z417,z3,z4,z5])],[(0,[z10,z134,z106,z2,z4,z5]),(0,[z6,z10,z31,z31,z4,z5]),(0,[z30,z2,z82,z4,z390,z5]),(0,[z418,z10,z2,z3,z4,z5])],[(0,[z64,z10,z2,z3,z4,z11]),(0,[z19,z10,z2,z419,z4,z5]),(0,[z10,z2,z3,z4,z5,z420])],[(0,[z6,z30,z2,z4,z5,z93]),(0,[z19,z30,z2,z175,z4,z5]),(0,[z8,z6,z10,z31,z4,z5]),(0,[z230,z2,z13,z3,z4,z5]),(0,[z19,z10,z421,z3,z4,z5]),(0,[z19,z10,z3,z4,z422,z5]),(0,[z62,z423,z2,z3,z4,z5]),(0,[z424,z10,z86,z3,z4,z5]),(0,[z171,z19,z10,z145,z172,z5])],[(0,[z10,z134,z2,z13,z4,z5]),(0,[z69,z19,z267,z2,z4,z5]),(0,[z10,z2,z3,z425,z4,z5]),(0,[z2,z426,z25,z3,z4,z5]),(0,[z10,z2,z427,z3,z4,z5]),(0,[z428,z10,z2,z3,z4,z5])],[(0,[z6,z30,z130,z2,z4,z5]),(0,[z19,z10,z429,z3,z4,z5])],[(0,[z67,z6,z30,z2,z4,z5]),(0,[z19,z10,z3,z4,z430,z5]),(0,[z10,z178,z2,z17,z4,z5]),(0,[z19,z10,z2,z3,z4,z431]),(0,[z19,z10,z4,z5,z284,z163])],[(0,[z6,z2,z3,z4,z5,z265]),(0,[z30,z31,z2,z13,z4,z5]),(0,[z19,z30,z117,z2,z4,z5])],[(0,[z10,z31,z3,z4,z5,z91]),(0,[z10,z313,z3,z121,z5,z11]),(0,[z19,z30,z432,z2,z4,z5])],[(0,[z19,z110,z134,z2,z4,z5]),(0,[z315,z33,z10,z2,z4,z5]),(0,[z6,z31,z25,z3,z4,z5]),(0,[z132,z6,z30,z2,z4,z5]),(0,[z433,z10,z2,z3,z4,z5])],[(1,[z6,z30,z86,z4,z5]),(0,[z19,z207,z2,z3,z4,z434]),(0,[z10,z2,z138,z4,z5,z435]),(0,[z19,z187,z2,z41,z4,z5])],[(0,[z6,z30,z2,z4,z320,z5]),(0,[z19,z286,z3,z121,z4,z5])],[(0,[z48,z371,z10,z2,z4,z5]),(0,[z19,z10,z2,z436,z4,z5]),(0,[z10,z437,z2,z3,z4,z5]),(0,[z19,z10,z31,z4,z5,z364]),(0,[z10,z63,z86,z4,z5,z11]),(0,[z10,z438,z2,z3,z4,z5]),(0,[z439,z19,z10,z2,z3,z4]),(0,[z440,z10,z2,z3,z4,z5])],[(0,[z19,z10,z31,z441,z4,z5]),(0,[z19,z10,z2,z442,z4,z5]),(0,[z10,z2,z3,z4,z5,z443]),(0,[z48,z10,z268,z3,z4,z5])],[(0,[z444,z10,z2,z3,z4,z5]),(0,[z19,z2,z3,z4,z5,z445]),(0,[z8,z187,z2,z3,z4,z5]),(0,[z446,z10,z3,z4,z5,z11]),(0,[z447,z10,z2,z3,z4,z5])],[(0,[z19,z10,z31,z448,z4,z5]),(0,[z10,z2,z3,z4,z5,z449]),(0,[z10,z2,z131,z3,z4,z321]),(0,[z2,z3,z17,z4,z239,z5]),(0,[z19,z10,z31,z450,z4,z5]),(0,[z50,z10,z86,z3,z4,z5]),(0,[z19,z451,z86,z3,z4,z5])],[(0,[z10,z86,z3,z4,z5,z452])]],
   [[(0,[z10,z453,z2,z13,z4,z5]),(0,[z8,z10,z2,z4,z5,z89]),(0,[z8,z10,z31,z4,z5,z198]),(0,[z454,z10,z2,z3,z4,z5])],[(0,[z69,z10,z31,z4,z5,z11]),(0,[z19,z30,z162,z2,z4,z5]),(0,[z261,z19,z31,z3,z4,z248]),(0,[z10,z31,z3,z136,z4,z5])],[(0,[z67,z455,z2,z3,z4,z5]),(0,[z105,z19,z10,z134,z4,z5]),(0,[z48,z10,z292,z2,z4,z5]),(0,[z19,z10,z2,z4,z5,z456]),(0,[z10,z186,z3,z17,z4,z5]),(0,[z10,z2,z3,z457,z4,z5]),(0,[z48,z10,z86,z3,z4,z149]),(0,[z19,z30,z2,z103,z4,z5]),(0,[z19,z25,z3,z4,z5,z458]),(0,[z112,z19,z9,z2,z4,z5])],[(0,[z19,z30,z2,z459,z4,z5]),(0,[z460,z19,z30,z2,z4,z5]),(0,[z10,z2,z3,z4,z5,z461]),(0,[z10,z332,z3,z4,z5,z147])],[(0,[z6,z10,z31,z4,z5,z192])],[(0,[z360,z10,z308,z3,z4,z5]),(0,[z462,z10,z2,z3,z4,z5]),(0,[z328,z30,z2,z3,z4,z5]),(0,[z19,z30,z2,z194,z4,z5]),(0,[z19,z10,z2,z144,z4,z5])],[(0,[z153,z6,z30,z2,z4,z5]),(0,[z8,z2,z3,z4,z5,z159]),(0,[z19,z30,z3,z4,z5,z463]),(0,[z261,z19,z2,z3,z4,z32]),(0,[z166,z10,z86,z3,z4,z5]),(0,[z464,z10,z2,z3,z4,z336])],[(0,[z19,z218,z31,z3,z4,z5]),(0,[z19,z2,z3,z4,z465,z5]),(0,[z112,z30,z2,z17,z4,z5]),(0,[z19,z10,z31,z177,z4,z5]),(1,[z338,z10,z31,z4,z5]),(0,[z126,z112,z30,z2,z4,z5])],[(0,[z19,z2,z3,z466,z4,z5]),(1,[z126,z30,z2,z4,z5]),(0,[z6,z10,z31,z82,z4,z5]),(0,[z69,z10,z2,z13,z4,z5]),(0,[z10,z2,z3,z17,z4,z155]),(0,[z10,z178,z2,z4,z5,z11])],[(0,[z326,z19,z10,z31,z4,z5]),(0,[z467,z10,z2,z3,z4,z5]),(0,[z468,z10,z2,z3,z4,z5])],[],[(0,[z67,z334,z1,z3,z4,z5]),(0,[z10,z2,z13,z4,z5,z469]),(0,[z8,z10,z2,z138,z4,z5]),(0,[z470,z19,z10,z2,z3,z4]),(0,[z471,z10,z2,z3,z4,z5])],[(0,[z10,z2,z3,z4,z5,z452]),(0,[z6,z33,z10,z31,z4,z5]),(0,[z6,z34,z2,z3,z4,z5]),(0,[z19,z25,z3,z4,z5,z14]),(0,[z472,z10,z2,z3,z4,z5]),(0,[z19,z473,z2,z3,z4,z5])],[(0,[z6,z10,z63,z2,z4,z5]),(0,[z6,z2,z25,z13,z4,z5]),(0,[z97,z285,z19,z2,z3,z169]),(0,[z446,z10,z3,z4,z271,z5]),(0,[z19,z2,z3,z474,z4,z5])],[(0,[z19,z213,z31,z3,z4,z5]),(0,[z338,z10,z2,z103,z4,z5])],[(0,[z48,z10,z2,z3,z4,z475]),(0,[z19,z292,z2,z25,z4,z5]),(0,[z19,z247,z10,z178,z4,z5]),(0,[z476,z2,z25,z3,z4,z5]),(0,[z477,z10,z2,z3,z4,z5])],[(0,[z10,z31,z13,z116,z4,z5]),(0,[z19,z10,z478,z2,z4,z5]),(0,[z10,z2,z17,z4,z98,z5]),(0,[z19,z10,z137,z121,z4,z5]),(0,[z10,z2,z479,z3,z4,z5])],[(0,[z480,z10,z2,z3,z4,z5]),(0,[z19,z10,z2,z481,z4,z5]),(0,[z19,z137,z2,z25,z4,z5]),(0,[z19,z10,z3,z4,z5,z482])],[(0,[z19,z10,z483,z3,z4,z5]),(0,[z19,z188,z10,z31,z4,z5]),(0,[z10,z2,z3,z4,z5,z484])],[(0,[z416,z6,z10,z31,z4,z5])],[(0,[z245,z10,z3,z17,z4,z192]),(0,[z10,z2,z3,z4,z5,z485]),(0,[z19,z10,z486,z3,z4,z5])],[(0,[z19,z10,z2,z487,z4,z5]),(0,[z10,z86,z13,z3,z4,z5]),(0,[z10,z186,z3,z4,z5,z11]),(0,[z488,z10,z2,z3,z4,z5]),(0,[z489,z10,z2,z3,z4,z5]),(0,[z19,z10,z3,z4,z38,z490])],[(0,[z2,z25,z283,z3,z4,z5]),(0,[z8,z10,z74,z3,z4,z5]),(0,[z19,z491,z2,z3,z4,z5]),(0,[z10,z2,z3,z4,z149,z266]),(0,[z19,z10,z63,z86,z4,z5])],[(0,[z19,z492,z2,z3,z4,z5])],[(0,[z260,z53,z10,z2,z4,z5]),(0,[z19,z2,z3,z4,z5,z359]),(0,[z10,z2,z3,z4,z5,z493])],[(0,[z10,z494,z2,z3,z4,z5]),(0,[z30,z10,z31,z13,z4,z5]),(0,[z19,z30,z2,z495,z4,z5]),(0,[z112,z19,z30,z2,z330,z5]),(0,[z10,z37,z3,z4,z38,z435])],[(0,[z112,z30,z2,z4,z5,z11]),(0,[z496,z10,z2,z3,z4,z5])],[(1,[z6,z10,z275,z4,z5]),(0,[z69,z19,z230,z2,z4,z5]),(0,[z19,z30,z2,z4,z5,z497]),(0,[z498,z261,z19,z2,z3,z4]),(0,[z19,z10,z31,z3,z4,z179]),(0,[z19,z2,z3,z4,z5,z499])],[(0,[z69,z19,z31,z25,z4,z5]),(0,[z8,z2,z3,z4,z296,z5]),(0,[z10,z500,z3,z17,z4,z5]),(0,[z348,z19,z10,z2,z4,z5]),(0,[z19,z30,z2,z501,z4,z5]),(0,[z30,z2,z3,z136,z4,z5]),(0,[z502,z19,z10,z3,z4,z362])],[(0,[z19,z53,z2,z25,z4,z5]),(0,[z6,z31,z2,z25,z4,z5]),(0,[z10,z483,z3,z17,z4,z5]),(0,[z10,z2,z4,z5,z11,z503]),(0,[z19,z30,z31,z4,z81,z5]),(0,[z10,z86,z3,z4,z5,z435]),(0,[z19,z504,z2,z3,z4,z5])],[(0,[z19,z30,z294,z3,z4,z5]),(0,[z10,z31,z3,z17,z4,z5]),(0,[z10,z2,z505,z3,z4,z5]),(0,[z10,z2,z3,z4,z5,z506]),(0,[z19,z10,z507,z194,z4,z5])],[(0,[z6,z10,z31,z134,z4,z5]),(0,[z141,z2,z13,z3,z4,z5]),(0,[z19,z10,z2,z508,z4,z5])]],
   [[(0,[z6,z10,z2,z509,z4,z5]),(0,[z19,z10,z2,z103,z4,z306]),(0,[z19,z30,z86,z251,z4,z5]),(0,[z19,z2,z389,z3,z4,z5])],[(0,[z19,z10,z292,z2,z4,z5]),(0,[z6,z30,z28,z2,z4,z5]),(0,[z19,z10,z510,z2,z4,z5])],[(0,[z10,z2,z13,z3,z4,z5]),(0,[z6,z10,z2,z283,z4,z5]),(0,[z19,z30,z31,z4,z5,z248]),(0,[z10,z86,z3,z4,z5,z147])],[(0,[z6,z10,z31,z4,z38,z5]),(0,[z6,z2,z272,z182,z4,z5]),(0,[z511,z10,z2,z3,z4,z5])],[(0,[z48,z10,z2,z3,z4,z512]),(0,[z6,z30,z513,z2,z4,z5]),(0,[z8,z10,z31,z86,z4,z5]),(0,[z92,z48,z10,z2,z3,z93]),(0,[z19,z10,z3,z4,z5,z514]),(0,[z19,z10,z31,z41,z4,z5])],[(0,[z19,z10,z2,z515,z4,z5]),(0,[z406,z10,z2,z3,z4,z5]),(0,[z10,z2,z3,z4,z5,z516])],[(0,[z19,z267,z86,z3,z4,z5]),(0,[z215,z10,z31,z3,z4,z5]),(0,[z19,z10,z31,z517,z4,z5]),(0,[z10,z2,z3,z4,z5,z518]),(0,[z519,z10,z2,z3,z4,z5]),(0,[z394,z10,z3,z4,z5,z458])],[(0,[z520,z19,z235,z3,z4,z5]),(0,[z288,z2,z25,z3,z4,z5]),(0,[z112,z19,z10,z31,z82,z5]),(0,[z521,z10,z2,z3,z4,z5]),(0,[z19,z10,z37,z3,z4,z38]),(0,[z522,z10,z2,z3,z4,z5])],[(0,[z19,z10,z31,z523,z4,z5]),(0,[z108,z10,z63,z2,z4,z5])],[(0,[z19,z10,z3,z4,z5,z524]),(0,[z48,z10,z453,z2,z4,z5]),(0,[z19,z525,z235,z3,z4,z5]),(0,[z526,z19,z30,z2,z4,z5]),(0,[z19,z30,z2,z4,z5,z527]),(0,[z19,z31,z423,z3,z4,z5]),(0,[z92,z112,z90,z19,z10,z2])],[(0,[z19,z10,z528,z3,z4,z5]),(0,[z19,z371,z10,z31,z4,z5]),(0,[z10,z2,z3,z4,z5,z435]),(0,[z105,z78,z10,z3,z4,z5]),(0,[z48,z10,z300,z3,z4,z5]),(0,[z19,z529,z2,z3,z4,z5]),(0,[z530,z10,z2,z3,z4,z5])],[(0,[z8,z334,z10,z3,z4,z5]),(0,[z6,z10,z2,z4,z531,z5]),(0,[z6,z10,z162,z3,z4,z5])],[(0,[z19,z53,z10,z2,z4,z5]),(0,[z532,z19,z10,z2,z3,z5]),(0,[z10,z106,z533,z3,z4,z5]),(0,[z6,z188,z2,z3,z4,z5]),(0,[z534,z30,z2,z3,z4,z5]),(0,[z424,z10,z2,z3,z4,z5])],[(0,[z48,z30,z31,z2,z4,z5]),(0,[z19,z10,z535,z3,z4,z5]),(0,[z19,z10,z536,z3,z537,z5])],[(0,[z2,z3,z17,z4,z296,z5]),(0,[z19,z2,z3,z4,z538,z248]),(0,[z19,z10,z3,z4,z122,z5])],[(0,[z302,z10,z134,z2,z4,z5]),(0,[z85,z10,z2,z3,z236,z5]),(0,[z19,z30,z539,z31,z4,z5])],[(0,[z10,z31,z3,z175,z4,z5]),(0,[z19,z10,z540,z3,z4,z5]),(0,[z19,z2,z4,z98,z58,z5]),(0,[z19,z10,z3,z4,z541,z5])],[(0,[z542,z10,z2,z3,z4,z5]),(0,[z6,z207,z2,z3,z4,z208]),(0,[z6,z207,z10,z31,z4,z5]),(0,[z48,z10,z2,z3,z4,z543]),(0,[z92,z19,z10,z31,z3,z93]),(0,[z19,z86,z3,z4,z544,z5])],[(0,[z30,z10,z2,z4,z5,z364]),(0,[z2,z545,z25,z3,z4,z5]),(0,[z546,z10,z21,z3,z4,z5]),(1,[z19,z188,z31,z4,z5]),(0,[z10,z2,z4,z5,z290,z547])],[(0,[z10,z229,z2,z3,z4,z5]),(0,[z218,z2,z13,z3,z4,z5]),(0,[z19,z548,z2,z3,z4,z5]),(0,[z86,z25,z3,z17,z4,z5]),(0,[z328,z2,z25,z3,z4,z5]),(0,[z19,z2,z25,z194,z4,z5]),(0,[z19,z10,z31,z75,z4,z5]),(0,[z19,z10,z549,z3,z4,z5])],[(0,[z10,z63,z2,z175,z4,z5]),(0,[z112,z10,z2,z262,z4,z5])],[(0,[z67,z371,z1,z2,z4,z5]),(0,[z6,z10,z3,z4,z59,z5]),(0,[z550,z10,z2,z3,z4,z5]),(0,[z171,z48,z10,z3,z172,z5]),(0,[z24,z10,z2,z4,z98,z5]),(0,[z551,z10,z86,z3,z4,z5])],[(1,[z552,z10,z31,z4,z5]),(0,[z10,z3,z4,z65,z553,z5])],[(0,[z554,z10,z2,z3,z17,z5]),(0,[z6,z30,z10,z86,z4,z5]),(0,[z6,z10,z31,z555,z4,z5]),(0,[z30,z31,z3,z17,z4,z5]),(0,[z10,z2,z17,z4,z5,z89]),(0,[z423,z2,z3,z4,z5,z11]),(0,[z520,z19,z335,z3,z4,z5]),(0,[z135,z19,z10,z86,z3,z4])],[(0,[z19,z451,z2,z3,z4,z5]),(0,[z69,z19,z10,z294,z4,z5]),(0,[z552,z30,z2,z3,z4,z5]),(0,[z10,z2,z144,z4,z5,z452]),(0,[z19,z556,z2,z3,z4,z5])],[(0,[z253,z10,z2,z103,z4,z104])],[(0,[z19,z557,z2,z3,z4,z5]),(0,[z19,z10,z558,z3,z4,z5]),(0,[z112,z19,z10,z65,z330,z5])],[(0,[z10,z308,z559,z3,z4,z5]),(0,[z244,z19,z30,z31,z4,z5]),(0,[z48,z30,z2,z251,z4,z5]),(0,[z19,z10,z560,z41,z4,z5]),(0,[z19,z2,z3,z4,z561,z5])],[(0,[z19,z10,z2,z562,z4,z5]),(0,[z135,z19,z10,z2,z4,z145]),(0,[z19,z2,z3,z4,z5,z563])],[(0,[z6,z30,z1,z2,z4,z5]),(0,[z47,z235,z13,z3,z4,z5]),(0,[z8,z564,z2,z3,z4,z5]),(0,[z19,z30,z2,z565,z4,z5]),(0,[z19,z30,z566,z2,z4,z5]),(0,[z19,z10,z567,z3,z4,z5])],[(0,[z30,z10,z2,z177,z4,z5]),(0,[z19,z2,z3,z4,z544,z5]),(0,[z19,z30,z568,z2,z4,z5]),(0,[z569,z10,z2,z3,z4,z5]),(0,[z62,z33,z10,z2,z4,z5])],[(0,[z19,z570,z86,z3,z4,z5]),(0,[z245,z10,z3,z4,z11,z192]),(0,[z19,z10,z86,z3,z4,z155]),(0,[z19,z10,z2,z4,z5,z163])]],
   [[(0,[z6,z10,z31,z25,z4,z5]),(0,[z48,z10,z2,z571,z4,z5]),(0,[z572,z10,z2,z3,z4,z5])],[(0,[z48,z267,z2,z3,z4,z5]),(0,[z261,z2,z13,z3,z4,z248]),(0,[z573,z10,z3,z4,z5,z11]),(0,[z10,z31,z3,z236,z4,z5]),(0,[z574,z10,z186,z3,z4,z5])],[(0,[z575,z30,z2,z3,z4,z5]),(0,[z576,z10,z2,z3,z4,z5])],[(0,[z19,z10,z2,z3,z5,z577]),(0,[z64,z164,z10,z2,z3,z4])],[(0,[z110,z106,z2,z3,z4,z5]),(0,[z10,z2,z3,z4,z5,z578])],[(0,[z579,z10,z2,z3,z4,z5]),(0,[z10,z137,z2,z4,z146,z5]),(0,[z580,z36,z2,z3,z4,z5])],[(0,[z8,z10,z2,z3,z4,z5]),(0,[z69,z10,z300,z13,z4,z5]),(0,[z10,z2,z3,z17,z347,z402]),(0,[z86,z25,z3,z4,z5,z11]),(0,[z34,z2,z3,z4,z5,z11]),(0,[z245,z581,z10,z3,z4,z192]),(0,[z108,z10,z162,z3,z4,z5]),(0,[z10,z2,z3,z582,z4,z5])],[(0,[z6,z19,z10,z31,z4,z5]),(0,[z19,z10,z82,z4,z583,z5]),(0,[z64,z19,z10,z2,z194,z4])],[(0,[z584,z10,z2,z3,z4,z5]),(0,[z2,z25,z3,z4,z5,z147]),(0,[z10,z2,z4,z5,z452,z89]),(1,[z19,z10,z3,z4,z379])],[(0,[z10,z37,z13,z3,z4,z38]),(0,[z19,z10,z186,z3,z4,z5]),(0,[z585,z10,z2,z3,z4,z5]),(0,[z127,z10,z86,z3,z4,z5]),(0,[z10,z86,z3,z586,z4,z5])],[(0,[z6,z47,z235,z3,z4,z5]),(0,[z19,z10,z587,z3,z4,z5]),(0,[z10,z2,z588,z3,z4,z5]),(0,[z30,z31,z3,z4,z5,z11]),(0,[z19,z10,z31,z589,z4,z5])],[(0,[z6,z10,z590,z2,z4,z5]),(0,[z97,z2,z3,z17,z169,z5]),(0,[z591,z10,z2,z3,z4,z5]),(0,[z592,z19,z137,z2,z4,z5])],[(0,[z10,z2,z593,z3,z4,z5]),(0,[z19,z30,z275,z3,z4,z5])],[(0,[z19,z10,z594,z3,z4,z400]),(0,[z19,z10,z3,z4,z5,z458]),(1,[z19,z10,z2,z4,z595])],[(0,[z6,z10,z2,z4,z5,z89]),(0,[z6,z10,z31,z4,z5,z198]),(0,[z10,z2,z3,z17,z4,z179]),(0,[z30,z63,z2,z4,z5,z11]),(0,[z189,z10,z31,z3,z4,z5]),(0,[z19,z10,z3,z121,z5,z596])],[(0,[z597,z2,z598,z3,z4,z5]),(1,[z302,z10,z134,z4,z5]),(0,[z6,z105,z30,z2,z4,z5]),(0,[z126,z6,z30,z2,z4,z5]),(0,[z6,z30,z599,z2,z4,z5]),(0,[z10,z181,z13,z3,z4,z5]),(0,[z10,z31,z116,z4,z5,z11]),(0,[z600,z10,z2,z3,z4,z5]),(0,[z601,z10,z31,z3,z4,z5]),(0,[z19,z525,z395,z3,z4,z5]),(0,[z10,z2,z3,z4,z5,z602]),(0,[z10,z2,z3,z4,z5,z603])],[(0,[z19,z30,z2,z382,z4,z5]),(0,[z604,z10,z2,z3,z4,z5]),(0,[z19,z605,z2,z3,z4,z5]),(0,[z19,z560,z25,z3,z4,z5]),(0,[z16,z19,z10,z86,z4,z5]),(0,[z19,z141,z2,z193,z82,z5])],[(0,[z6,z606,z30,z2,z4,z5]),(0,[z6,z30,z2,z121,z4,z5]),(0,[z10,z2,z3,z4,z607,z5]),(0,[z8,z10,z2,z3,z608,z5]),(0,[z609,z10,z2,z3,z4,z5]),(0,[z610,z10,z2,z3,z4,z5]),(0,[z611,z10,z2,z3,z4,z5])],[(0,[z19,z2,z25,z220,z4,z5]),(0,[z285,z19,z10,z86,z3,z4]),(0,[z19,z10,z2,z612,z4,z5])],[(0,[z97,z6,z30,z2,z4,z5]),(0,[z30,z2,z13,z82,z4,z5]),(0,[z19,z10,z613,z2,z4,z5]),(0,[z19,z10,z31,z614,z4,z5])],[(0,[z615,z30,z2,z3,z4,z5]),(0,[z19,z30,z2,z616,z4,z5]),(0,[z617,z2,z3,z4,z58,z5]),(0,[z19,z10,z2,z103,z4,z104]),(0,[z394,z10,z2,z4,z5,z290])],[(0,[z8,z371,z10,z2,z4,z5]),(0,[z618,z10,z2,z3,z4,z5]),(0,[z619,z10,z2,z3,z4,z5]),(0,[z615,z10,z2,z193,z82,z5])],[(0,[z10,z2,z3,z586,z4,z5]),(0,[z126,z19,z30,z2,z4,z5]),(0,[z8,z10,z268,z3,z4,z5])],[(0,[z19,z620,z10,z2,z4,z5]),(0,[z19,z10,z134,z2,z4,z5]),(0,[z10,z2,z3,z17,z319,z5]),(0,[z10,z2,z3,z621,z4,z5]),(0,[z19,z10,z3,z4,z5,z14]),(0,[z19,z28,z622,z3,z4,z5]),(0,[z92,z19,z2,z3,z265,z93])],[(0,[z19,z10,z623,z3,z4,z5]),(0,[z77,z624,z2,z3,z4,z5]),(0,[z328,z10,z2,z194,z4,z5])],[(0,[z6,z10,z332,z3,z4,z5]),(0,[z19,z10,z625,z3,z4,z5]),(0,[z171,z135,z19,z10,z3,z4]),(0,[z626,z10,z2,z3,z4,z5]),(0,[z19,z2,z103,z4,z104,z7])],[(0,[z48,z570,z2,z3,z4,z5]),(0,[z546,z6,z10,z31,z4,z5]),(0,[z6,z10,z86,z3,z4,z5]),(0,[z6,z10,z31,z235,z4,z5]),(0,[z171,z6,z30,z2,z4,z5]),(0,[z2,z272,z3,z17,z4,z5]),(0,[z10,z2,z627,z3,z4,z5]),(0,[z48,z30,z63,z2,z4,z5]),(0,[z48,z10,z2,z3,z4,z155]),(0,[z128,z10,z186,z3,z4,z5]),(0,[z18,z19,z31,z3,z4,z5])],[(0,[z10,z2,z283,z4,z5,z198]),(0,[z19,z10,z2,z3,z4,z336]),(0,[z19,z2,z3,z4,z5,z628])],[(0,[z8,z10,z292,z2,z4,z5]),(0,[z19,z30,z31,z3,z4,z5]),(0,[z19,z30,z31,z31,z4,z5]),(0,[z34,z2,z3,z4,z5,z299])],[(0,[z520,z6,z10,z31,z4,z5]),(0,[z19,z10,z629,z3,z4,z5]),(0,[z10,z162,z3,z4,z5,z11]),(0,[z19,z10,z31,z193,z82,z5])],[(0,[z19,z10,z2,z630,z4,z5]),(0,[z353,z2,z13,z3,z4,z5]),(0,[z8,z10,z631,z3,z4,z5]),(0,[z33,z10,z31,z17,z4,z5]),(0,[z10,z2,z3,z4,z5,z632]),(0,[z526,z19,z2,z3,z633,z5]),(0,[z19,z10,z3,z4,z5,z634])],[]],
   [[(0,[z635,z6,z10,z31,z4,z5]),(0,[z10,z636,z2,z3,z4,z5]),(0,[z19,z10,z86,z3,z4,z637]),(0,[z19,z638,z10,z2,z4,z5])],[(0,[z19,z639,z10,z3,z4,z5]),(0,[z302,z19,z30,z31,z4,z5]),(0,[z19,z25,z3,z4,z65,z5]),(0,[z640,z10,z2,z3,z4,z5])],[(0,[z6,z30,z106,z2,z4,z5]),(0,[z108,z19,z10,z31,z4,z5])],[(0,[z19,z2,z3,z4,z641,z5]),(0,[z19,z2,z622,z3,z4,z5]),(0,[z642,z30,z2,z3,z4,z5])],[(0,[z6,z305,z30,z2,z4,z5]),(0,[z19,z10,z31,z643,z4,z5]),(0,[z112,z8,z30,z2,z4,z5]),(0,[z8,z245,z10,z3,z4,z192]),(0,[z139,z2,z3,z114,z5,z11]),(0,[z48,z10,z3,z4,z5,z644]),(0,[z19,z2,z3,z220,z4,z5]),(0,[z645,z10,z2,z4,z98,z5]),(0,[z19,z646,z2,z138,z4,z5])],[(0,[z19,z647,z2,z3,z4,z5]),(0,[z48,z10,z2,z3,z4,z648]),(0,[z2,z3,z17,z4,z5,z359]),(0,[z19,z10,z2,z4,z649,z5]),(0,[z19,z205,z2,z41,z4,z5])],[(0,[z6,z30,z2,z4,z330,z5]),(0,[z207,z2,z3,z4,z208,z11]),(0,[z552,z2,z25,z3,z4,z5]),(0,[z10,z2,z3,z650,z4,z5]),(0,[z19,z63,z423,z86,z4,z5]),(0,[z19,z651,z2,z3,z4,z5])],[(0,[z30,z2,z426,z3,z4,z5]),(0,[z152,z19,z30,z3,z4,z5]),(0,[z19,z2,z25,z652,z4,z5]),(0,[z19,z10,z2,z3,z653,z5])],[(0,[z19,z10,z654,z3,z4,z5]),(0,[z338,z10,z31,z3,z4,z5]),(0,[z24,z10,z86,z3,z4,z5]),(0,[z19,z655,z2,z3,z4,z5]),(0,[z10,z2,z3,z656,z4,z5]),(0,[z657,z16,z19,z10,z4,z5])],[(0,[z6,z30,z2,z17,z4,z5]),(0,[z658,z10,z2,z3,z4,z5]),(0,[z19,z247,z659,z3,z4,z5]),(0,[z97,z19,z117,z2,z4,z5]),(0,[z108,z10,z31,z4,z5,z198]),(0,[z10,z2,z3,z4,z5,z660])],[(0,[z6,z2,z3,z4,z296,z5]),(0,[z285,z10,z2,z3,z17,z4]),(0,[z661,z10,z2,z3,z4,z5]),(0,[z662,z10,z2,z3,z4,z5]),(0,[z19,z230,z2,z103,z4,z5])],[(0,[z19,z2,z3,z4,z5,z663]),(0,[z19,z30,z2,z664,z4,z5]),(0,[z10,z2,z3,z4,z665,z5]),(0,[z261,z19,z86,z3,z4,z248])],[(0,[z10,z3,z17,z4,z5,z644]),(0,[z10,z2,z4,z5,z11,z89]),(0,[z19,z10,z313,z3,z121,z5]),(0,[z10,z2,z3,z666,z4,z5]),(0,[z19,z10,z667,z3,z4,z5])],[(0,[z19,z10,z668,z3,z4,z5])],[(0,[z19,z10,z181,z3,z4,z5]),(0,[z6,z10,z3,z4,z157,z5]),(0,[z64,z19,z211,z2,z3,z4])],[(0,[z10,z292,z2,z4,z5,z11]),(0,[z19,z669,z2,z3,z4,z5]),(0,[z69,z19,z30,z86,z4,z5]),(0,[z19,z207,z2,z3,z4,z670])],[(0,[z285,z19,z10,z2,z4,z98]),(0,[z84,z10,z86,z3,z4,z5])],[(0,[z19,z218,z86,z3,z4,z5]),(0,[z10,z2,z3,z4,z671,z5]),(0,[z33,z10,z31,z4,z5,z11]),(0,[z19,z446,z207,z3,z4,z5]),(0,[z672,z19,z2,z3,z4,z5])],[(0,[z315,z10,z31,z3,z4,z5]),(0,[z19,z10,z31,z317,z4,z5]),(0,[z10,z3,z17,z4,z673,z5]),(0,[z19,z30,z2,z4,z58,z5]),(0,[z10,z31,z545,z3,z4,z5]),(0,[z19,z10,z313,z3,z122,z5]),(0,[z126,z112,z10,z2,z330,z5])],[(0,[z348,z78,z10,z2,z4,z5]),(0,[z19,z30,z560,z3,z4,z5]),(0,[z10,z2,z674,z3,z4,z5]),(0,[z10,z162,z3,z4,z5,z299]),(0,[z288,z353,z2,z3,z4,z5])],[(0,[z105,z10,z675,z3,z4,z5]),(0,[z10,z2,z193,z3,z175,z5]),(0,[z676,z10,z2,z3,z4,z5])],[(0,[z677,z10,z2,z3,z4,z5]),(0,[z10,z426,z86,z3,z4,z5]),(0,[z30,z2,z3,z4,z553,z5]),(0,[z108,z10,z86,z3,z4,z5]),(0,[z678,z61,z10,z2,z3,z5])],[(0,[z8,z2,z25,z3,z320,z5]),(0,[z48,z10,z679,z3,z4,z5])],[(0,[z10,z2,z3,z4,z5,z680]),(0,[z19,z30,z3,z4,z23,z5]),(0,[z10,z2,z3,z4,z5,z681]),(0,[z10,z2,z3,z4,z5,z682])],[(0,[z19,z213,z86,z3,z4,z5]),(0,[z19,z10,z2,z3,z5,z683]),(0,[z211,z2,z3,z4,z553,z5])],[(0,[z19,z684,z2,z3,z4,z5]),(0,[z19,z10,z2,z685,z4,z5]),(0,[z19,z686,z2,z3,z4,z5])],[(0,[z19,z30,z268,z2,z4,z5]),(0,[z10,z2,z193,z136,z82,z5]),(0,[z19,z10,z2,z193,z113,z5])],[(0,[z19,z10,z687,z3,z4,z5]),(0,[z19,z10,z688,z3,z4,z5]),(0,[z19,z33,z2,z220,z4,z5]),(0,[z19,z10,z2,z4,z5,z290])],[(0,[z6,z30,z2,z4,z5,z11]),(0,[z10,z2,z3,z4,z5,z689]),(0,[z19,z690,z2,z3,z4,z5]),(0,[z19,z332,z25,z3,z4,z5]),(0,[z10,z2,z3,z4,z5,z691]),(0,[z24,z10,z3,z4,z157,z5])],[(0,[z19,z30,z30,z31,z4,z5])],[(0,[z10,z692,z308,z3,z4,z5]),(0,[z693,z10,z2,z3,z4,z5]),(0,[z10,z2,z694,z3,z4,z5]),(0,[z695,z10,z2,z3,z4,z5]),(0,[z10,z2,z3,z4,z5,z696])],[(0,[z19,z10,z697,z3,z4,z5]),(0,[z10,z2,z698,z3,z4,z5]),(0,[z699,z10,z2,z3,z4,z5]),(0,[z10,z2,z3,z4,z5,z700]),(0,[z19,z701,z2,z3,z4,z5])]],
   [[(0,[z702,z10,z2,z3,z4,z5]),(0,[z30,z31,z2,z17,z4,z5]),(0,[z215,z47,z235,z3,z4,z5]),(0,[z47,z426,z235,z3,z4,z5]),(0,[z703,z19,z10,z3,z4,z5]),(0,[z704,z10,z2,z194,z4,z5])],[(0,[z394,z2,z25,z3,z4,z5]),(0,[z19,z705,z10,z3,z4,z5])],[(0,[z706,z1,z2,z3,z4,z5]),(0,[z19,z2,z3,z4,z707,z5]),(0,[z19,z10,z178,z2,z4,z5]),(0,[z92,z19,z30,z31,z4,z5]),(0,[z615,z2,z25,z3,z4,z5])],[(0,[z8,z10,z453,z2,z4,z5]),(0,[z19,z10,z144,z4,z5,z14]),(0,[z19,z708,z31,z3,z4,z5]),(0,[z19,z10,z709,z2,z4,z5])],[(0,[z105,z30,z106,z3,z4,z5]),(0,[z6,z10,z31,z4,z5,z364]),(0,[z8,z10,z300,z3,z4,z5]),(0,[z69,z19,z30,z300,z4,z5])],[(0,[z77,z597,z31,z3,z4,z5]),(0,[z710,z6,z30,z2,z4,z5]),(0,[z6,z10,z31,z114,z4,z5]),(0,[z19,z10,z86,z3,z4,z179]),(0,[z711,z19,z10,z3,z172,z5]),(0,[z712,z10,z2,z3,z4,z5])],[(0,[z19,z30,z2,z4,z5,z713]),(0,[z714,z10,z2,z3,z4,z5]),(0,[z90,z19,z10,z86,z4,z198]),(0,[z19,z34,z3,z4,z5,z284])],[(0,[z8,z30,z31,z2,z4,z5]),(0,[z10,z40,z3,z4,z5,z11]),(0,[z112,z19,z10,z2,z715,z5])],[(0,[z19,z10,z716,z3,z4,z5]),(0,[z8,z10,z2,z3,z717,z5]),(0,[z19,z10,z718,z3,z4,z5]),(0,[z8,z10,z719,z2,z4,z5]),(0,[z326,z8,z30,z2,z4,z5]),(0,[z19,z207,z15,z3,z4,z5]),(0,[z19,z10,z86,z4,z145,z5])],[(0,[z48,z10,z643,z3,z4,z5]),(0,[z260,z2,z3,z720,z4,z5]),(0,[z8,z721,z10,z3,z4,z5]),(0,[z10,z2,z3,z4,z5,z722]),(0,[z285,z19,z117,z10,z2,z4])],[(0,[z19,z10,z2,z3,z723,z5]),(0,[z10,z186,z13,z3,z4,z5]),(0,[z19,z724,z2,z3,z4,z5]),(0,[z10,z453,z2,z17,z4,z5]),(0,[z10,z31,z177,z17,z4,z5]),(0,[z10,z2,z103,z177,z4,z5]),(0,[z132,z30,z2,z3,z4,z11]),(0,[z19,z10,z3,z121,z725,z5])],[(0,[z19,z726,z10,z3,z4,z5]),(0,[z19,z30,z690,z2,z4,z5]),(0,[z19,z10,z727,z3,z4,z5])],[(0,[z67,z728,z2,z3,z4,z5]),(0,[z6,z10,z31,z4,z715,z5]),(0,[z48,z218,z2,z3,z4,z5]),(0,[z19,z47,z178,z2,z4,z5]),(0,[z19,z30,z94,z3,z4,z5]),(0,[z19,z10,z729,z3,z4,z5])],[(0,[z30,z2,z545,z3,z4,z5]),(0,[z19,z10,z94,z193,z82,z5]),(0,[z92,z19,z187,z2,z3,z93])],[(0,[z19,z374,z10,z31,z4,z5]),(0,[z451,z2,z13,z3,z4,z5]),(0,[z19,z30,z4,z5,z284,z198])],[(0,[z19,z30,z31,z4,z38,z5])],[(0,[z730,z10,z2,z3,z17,z5]),(0,[z105,z106,z25,z3,z4,z5]),(0,[z6,z30,z247,z2,z4,z5]),(0,[z10,z2,z13,z3,z4,z155]),(0,[z10,z2,z41,z17,z4,z5]),(0,[z215,z10,z86,z3,z4,z5]),(0,[z10,z31,z3,z4,z5,z452]),(0,[z10,z2,z3,z4,z731,z5])],[(0,[z69,z19,z10,z275,z4,z5]),(0,[z19,z260,z30,z31,z4,z5]),(0,[z642,z2,z25,z3,z4,z5])],[(0,[z19,z10,z31,z4,z397,z5]),(0,[z19,z235,z664,z3,z4,z5]),(0,[z19,z30,z2,z82,z4,z5]),(0,[z19,z31,z4,z5,z359,z198]),(0,[z19,z2,z4,z145,z732,z5]),(0,[z135,z733,z10,z2,z3,z4]),(0,[z734,z10,z2,z3,z4,z5])],[(0,[z48,z213,z2,z3,z4,z5]),(0,[z10,z13,z3,z4,z59,z5]),(0,[z61,z10,z2,z13,z3,z5]),(0,[z8,z10,z735,z3,z4,z5]),(0,[z19,z10,z736,z3,z4,z5]),(0,[z64,z19,z10,z2,z103,z4])],[(0,[z6,z10,z2,z3,z4,z5]),(0,[z6,z10,z31,z4,z402,z5]),(0,[z19,z737,z2,z3,z4,z5])],[(0,[z372,z10,z2,z3,z4,z364]),(0,[z8,z30,z2,z251,z4,z5]),(0,[z738,z10,z2,z3,z4,z5]),(1,[z30,z2,z177,z4,z5]),(0,[z132,z19,z30,z31,z4,z5]),(0,[z739,z10,z2,z3,z4,z5]),(0,[z19,z10,z2,z103,z4,z740])],[(0,[z6,z10,z2,z262,z4,z5]),(0,[z19,z30,z2,z4,z5,z35]),(0,[z10,z2,z3,z4,z741,z5])],[(0,[z6,z10,z2,z598,z4,z5]),(0,[z117,z10,z2,z4,z5,z11]),(0,[z48,z2,z742,z3,z4,z5]),(0,[z19,z30,z162,z3,z4,z5])],[(0,[z10,z2,z3,z4,z11,z743]),(0,[z10,z2,z3,z4,z5,z744]),(0,[z112,z19,z30,z2,z176,z5]),(0,[z285,z745,z10,z2,z3,z4]),(0,[z19,z746,z2,z3,z4,z5])],[(0,[z30,z2,z13,z4,z5,z198]),(0,[z245,z19,z10,z3,z4,z362]),(0,[z747,z10,z2,z3,z4,z5]),(0,[z253,z2,z3,z4,z5,z7])],[(0,[z18,z2,z13,z3,z4,z5]),(0,[z2,z3,z4,z5,z11,z359]),(0,[z19,z748,z235,z3,z4,z5]),(0,[z285,z749,z10,z2,z3,z4])],[(0,[z8,z267,z2,z3,z4,z5]),(0,[z48,z446,z10,z3,z4,z5]),(0,[z19,z86,z25,z3,z4,z5]),(0,[z19,z10,z750,z144,z4,z5]),(0,[z112,z64,z19,z10,z2,z3])],[(0,[z19,z10,z3,z4,z5,z751]),(0,[z6,z10,z31,z4,z5,z93]),(0,[z245,z10,z13,z3,z4,z192]),(0,[z30,z2,z283,z3,z4,z5]),(0,[z112,z10,z2,z3,z236,z5]),(0,[z19,z10,z138,z121,z4,z5]),(0,[z19,z10,z752,z3,z4,z5])],[],[(0,[z19,z10,z2,z4,z753,z5]),(0,[z338,z10,z2,z82,z4,z5]),(0,[z19,z10,z31,z3,z5,z68]),(0,[z19,z10,z86,z4,z5,z754])],[(0,[z6,z10,z31,z37,z4,z5]),(0,[z6,z10,z63,z86,z4,z5]),(0,[z19,z755,z2,z3,z4,z5]),(0,[z756,z10,z2,z3,z4,z5]),(0,[z19,z646,z2,z3,z4,z5]),(0,[z112,z19,z10,z31,z402,z5])]],
   [[(0,[z48,z10,z2,z3,z4,z179]),(0,[z574,z2,z25,z3,z4,z5]),(0,[z19,z10,z757,z3,z4,z5])],[(0,[z6,z2,z3,z4,z5,z359]),(0,[z10,z3,z4,z5,z11,z644]),(0,[z48,z758,z10,z2,z4,z5]),(0,[z19,z10,z759,z2,z4,z5]),(0,[z19,z286,z37,z3,z4,z5]),(0,[z166,z10,z313,z3,z121,z5]),(0,[z19,z760,z2,z3,z4,z5])],[(0,[z24,z10,z2,z3,z4,z5]),(0,[z761,z2,z25,z3,z4,z5]),(0,[z19,z10,z3,z5,z284,z68]),(0,[z19,z2,z3,z762,z4,z5])],[(0,[z245,z6,z10,z3,z4,z192]),(0,[z10,z2,z3,z4,z5,z763]),(0,[z112,z338,z10,z2,z4,z5]),(0,[z153,z19,z30,z31,z4,z5]),(0,[z19,z30,z31,z555,z4,z5])],[(0,[z6,z10,z31,z193,z4,z5]),(0,[z6,z10,z31,z4,z320,z5]),(0,[z19,z30,z94,z82,z4,z5])],[(0,[z69,z10,z643,z13,z4,z5]),(0,[z10,z2,z3,z4,z764,z5]),(0,[z19,z86,z3,z4,z58,z5])],[(0,[z10,z31,z13,z3,z4,z5]),(0,[z6,z10,z2,z765,z4,z5]),(0,[z20,z2,z3,z4,z5,z766]),(0,[z19,z10,z2,z3,z4,z767]),(0,[z135,z768,z10,z2,z3,z4])],[(0,[z117,z10,z2,z4,z271,z5]),(0,[z19,z86,z3,z4,z5,z7]),(0,[z19,z10,z769,z3,z4,z5])],[(0,[z314,z10,z3,z17,z4,z5]),(0,[z6,z10,z31,z513,z4,z5]),(0,[z69,z218,z2,z13,z4,z5]),(0,[z19,z10,z770,z3,z4,z5]),(0,[z360,z10,z771,z3,z4,z5]),(0,[z10,z2,z772,z3,z4,z5])],[(0,[z48,z10,z2,z41,z4,z5]),(0,[z10,z2,z3,z773,z4,z5]),(0,[z580,z2,z3,z4,z5,z159])],[(0,[z84,z10,z2,z3,z4,z5]),(0,[z6,z10,z292,z2,z4,z5]),(0,[z19,z292,z570,z2,z4,z5]),(0,[z19,z2,z25,z3,z4,z774]),(0,[z19,z423,z86,z3,z4,z5])],[(0,[z775,z10,z2,z3,z4,z5])],[(0,[z19,z2,z144,z4,z5,z248]),(0,[z19,z188,z31,z116,z4,z5]),(0,[z19,z188,z31,z2,z4,z5]),(0,[z19,z10,z3,z4,z65,z5]),(0,[z311,z423,z2,z3,z4,z5]),(0,[z10,z2,z4,z145,z741,z5]),(0,[z776,z10,z2,z3,z4,z5])],[(0,[z19,z30,z334,z3,z4,z5]),(0,[z19,z10,z31,z459,z4,z5]),(0,[z10,z2,z3,z777,z4,z5]),(0,[z10,z2,z3,z778,z4,z5]),(0,[z8,z6,z30,z2,z4,z5]),(0,[z779,z10,z2,z3,z4,z5]),(0,[z19,z780,z10,z2,z4,z5]),(0,[z10,z2,z781,z3,z4,z5])],[(0,[z30,z2,z17,z82,z4,z5]),(0,[z47,z78,z235,z3,z4,z5]),(0,[z19,z10,z2,z82,z782,z5]),(0,[z171,z19,z10,z3,z122,z5]),(0,[z580,z10,z2,z138,z4,z5])],[(0,[z302,z783,z10,z3,z4,z5]),(0,[z108,z10,z2,z3,z4,z5]),(0,[z69,z213,z2,z13,z4,z5]),(0,[z2,z3,z4,z296,z5,z11]),(0,[z19,z10,z3,z4,z5,z784]),(0,[z328,z10,z31,z3,z4,z5]),(0,[z19,z10,z31,z194,z4,z5]),(0,[z19,z785,z2,z3,z4,z5])],[(0,[z19,z10,z2,z4,z786,z5]),(0,[z6,z30,z2,z4,z5,z32]),(0,[z6,z10,z37,z3,z4,z38]),(0,[z787,z10,z2,z3,z4,z5]),(0,[z132,z10,z2,z3,z4,z364]),(0,[z8,z10,z2,z3,z236,z5]),(0,[z19,z10,z2,z788,z4,z5]),(0,[z2,z3,z17,z4,z641,z5]),(0,[z112,z19,z30,z31,z4,z5])],[(0,[z6,z30,z2,z4,z169,z5]),(0,[z112,z10,z31,z17,z4,z5])],[(0,[z19,z10,z789,z3,z4,z5]),(0,[z19,z10,z31,z453,z4,z5]),(0,[z19,z2,z3,z4,z58,z5]),(0,[z19,z10,z137,z2,z4,z5])],[(0,[z19,z10,z292,z86,z4,z5]),(0,[z261,z761,z2,z3,z4,z248]),(0,[z10,z31,z3,z4,z5,z147])],[(0,[z8,z570,z2,z3,z4,z5]),(0,[z19,z10,z790,z3,z4,z5]),(0,[z8,z30,z63,z2,z4,z5]),(0,[z8,z10,z2,z3,z4,z155]),(0,[z48,z791,z10,z2,z4,z5]),(0,[z19,z2,z3,z4,z5,z7]),(0,[z19,z31,z25,z103,z4,z5]),(0,[z749,z10,z2,z3,z4,z5])],[(0,[z6,z53,z10,z2,z4,z5]),(0,[z180,z10,z2,z3,z4,z5]),(0,[z19,z30,z31,z176,z4,z5]),(0,[z792,z10,z2,z3,z4,z5])],[(0,[z31,z25,z3,z17,z4,z5]),(0,[z617,z10,z31,z2,z4,z5])],[(0,[z19,z2,z3,z4,z5,z793])],[(0,[z2,z13,z3,z4,z5,z265]),(0,[z19,z30,z2,z794,z4,z5]),(0,[z795,z10,z2,z3,z4,z5]),(0,[z62,z10,z31,z3,z4,z5]),(0,[z189,z10,z86,z3,z4,z5])],[(0,[z10,z2,z13,z448,z4,z5]),(0,[z10,z2,z3,z4,z796,z5])],[(0,[z19,z10,z797,z3,z4,z5]),(0,[z19,z10,z2,z798,z4,z5]),(0,[z85,z30,z2,z3,z4,z5]),(0,[z92,z19,z10,z31,z103,z4]),(0,[z19,z34,z2,z3,z5,z68])],[(0,[z10,z86,z3,z4,z5,z364]),(0,[z86,z25,z13,z3,z4,z5]),(0,[z10,z3,z4,z5,z11,z799]),(0,[z19,z10,z2,z800,z4,z5]),(0,[z61,z90,z19,z10,z2,z198])],[(0,[z261,z6,z10,z31,z4,z5]),(0,[z19,z801,z10,z3,z4,z5]),(0,[z19,z2,z3,z802,z4,z5]),(0,[z803,z10,z2,z3,z4,z5]),(0,[z108,z2,z3,z4,z5,z359]),(0,[z19,z10,z804,z3,z4,z5])],[(0,[z10,z2,z3,z805,z4,z5]),(0,[z10,z2,z3,z4,z806,z5]),(0,[z19,z10,z2,z3,z4,z807]),(0,[z234,z139,z2,z3,z114,z5]),(0,[z19,z10,z2,z103,z4,z808])],[(0,[z8,z10,z3,z4,z5,z644]),(0,[z19,z809,z2,z4,z5,z290])],[(0,[z19,z314,z371,z10,z4,z5]),(0,[z30,z31,z13,z3,z4,z5]),(0,[z90,z19,z30,z2,z4,z198]),(0,[z19,z30,z2,z103,z347,z4]),(0,[z19,z10,z810,z3,z4,z5]),(0,[z10,z31,z131,z103,z4,z5]),(0,[z64,z10,z2,z3,z4,z553]),(0,[z10,z3,z4,z5,z147,z644])]],
   [[(0,[z811,z10,z2,z3,z4,z5]),(0,[z19,z748,z395,z3,z4,z5]),(0,[z812,z10,z2,z3,z4,z5])],[(0,[z77,z10,z134,z2,z4,z5]),(0,[z813,z10,z2,z3,z4,z5]),(0,[z19,z2,z4,z5,z814,z198]),(0,[z19,z10,z3,z4,z5,z815])],[(0,[z10,z88,z13,z3,z4,z5]),(0,[z10,z2,z13,z177,z4,z5]),(1,[z338,z30,z2,z4,z5]),(0,[z19,z31,z3,z4,z544,z5]),(0,[z19,z10,z2,z4,z145,z5])],[(0,[z19,z267,z181,z3,z4,z5]),(0,[z19,z10,z816,z3,z4,z5]),(0,[z18,z394,z2,z3,z4,z5])],[(0,[z309,z19,z10,z31,z4,z5]),(0,[z19,z10,z817,z3,z4,z5]),(0,[z10,z2,z3,z4,z5,z818]),(0,[z112,z10,z31,z4,z5,z11]),(0,[z19,z819,z2,z3,z4,z5]),(0,[z19,z207,z2,z4,z208,z89]),(0,[z19,z230,z31,z3,z4,z5]),(0,[z19,z10,z2,z4,z820,z198]),(0,[z18,z19,z86,z3,z4,z5])],[(0,[z302,z10,z134,z3,z4,z5]),(0,[z19,z110,z31,z3,z4,z5]),(0,[z10,z2,z3,z4,z5,z821]),(0,[z19,z10,z31,z4,z5,z497]),(0,[z48,z423,z2,z3,z4,z5]),(0,[z19,z822,z10,z2,z4,z5]),(0,[z19,z10,z31,z178,z4,z5]),(0,[z19,z30,z332,z3,z4,z5]),(0,[z207,z2,z3,z4,z208,z452]),(0,[z90,z19,z10,z162,z4,z198])],[(0,[z19,z10,z2,z823,z4,z5]),(0,[z824,z19,z30,z2,z4,z5]),(0,[z19,z30,z31,z235,z4,z5]),(0,[z19,z30,z86,z3,z4,z5]),(0,[z10,z2,z3,z4,z5,z825])],[(0,[z19,z10,z826,z3,z4,z5])],[(0,[z19,z10,z2,z827,z4,z5]),(0,[z189,z2,z3,z4,z296,z5]),(0,[z19,z162,z3,z4,z5,z359])],[(0,[z19,z828,z10,z3,z4,z5]),(0,[z69,z19,z218,z31,z4,z5]),(0,[z31,z25,z3,z4,z5,z11]),(0,[z10,z453,z2,z426,z4,z5]),(0,[z829,z10,z2,z3,z4,z5])],[(0,[z10,z2,z830,z3,z4,z5]),(0,[z19,z30,z2,z25,z4,z5]),(0,[z480,z2,z3,z4,z544,z5])],[(0,[z19,z10,z2,z4,z5,z831]),(0,[z581,z10,z2,z3,z4,z5]),(0,[z10,z2,z3,z4,z5,z832]),(0,[z8,z30,z2,z3,z17,z5]),(0,[z19,z10,z2,z833,z4,z5]),(0,[z19,z30,z79,z31,z4,z5]),(0,[z19,z10,z2,z3,z4,z434])],[(0,[z243,z19,z10,z3,z4,z5]),(0,[z19,z10,z834,z3,z4,z5]),(0,[z835,z10,z513,z3,z4,z5]),(0,[z315,z48,z10,z31,z4,z5]),(0,[z836,z19,z30,z3,z4,z5])],[(0,[z67,z53,z1,z2,z4,z5]),(0,[z10,z63,z437,z2,z4,z5]),(0,[z837,z10,z2,z3,z4,z5]),(0,[z19,z2,z3,z4,z838,z5])],[(0,[z6,z10,z96,z2,z4,z5]),(0,[z416,z6,z30,z2,z4,z5]),(0,[z112,z10,z2,z17,z330,z5]),(0,[z19,z2,z3,z4,z839,z248]),(0,[z30,z2,z3,z4,z5,z147]),(0,[z19,z30,z2,z840,z4,z5]),(0,[z2,z125,z25,z3,z4,z5]),(0,[z10,z2,z3,z841,z4,z5]),(0,[z10,z2,z4,z5,z842,z89]),(0,[z19,z10,z37,z3,z4,z843]),(0,[z92,z19,z10,z2,z103,z193])],[(0,[z6,z30,z2,z4,z844,z5]),(0,[z678,z10,z2,z3,z4,z5]),(0,[z2,z3,z17,z4,z707,z5]),(0,[z19,z736,z25,z3,z4,z5]),(0,[z19,z10,z845,z3,z4,z5])],[(0,[z19,z10,z2,z846,z4,z5]),(0,[z8,z10,z679,z3,z4,z5]),(0,[z19,z10,z86,z3,z4,z847])],[(0,[z110,z78,z2,z3,z4,z5]),(0,[z848,z10,z2,z3,z4,z5]),(0,[z273,z19,z10,z2,z3,z5]),(0,[z10,z2,z3,z17,z5,z68]),(0,[z645,z10,z2,z3,z4,z5]),(0,[z112,z19,z10,z332,z4,z5])],[(0,[z19,z10,z849,z2,z4,z5]),(0,[z8,z10,z850,z3,z4,z5]),(0,[z112,z10,z2,z177,z4,z5]),(0,[z19,z30,z851,z3,z4,z5]),(0,[z617,z33,z10,z2,z4,z5]),(0,[z835,z10,z852,z3,z4,z5])],[(0,[z30,z10,z2,z175,z4,z5]),(0,[z97,z2,z13,z3,z169,z5]),(0,[z853,z10,z2,z3,z4,z5]),(0,[z19,z30,z2,z854,z4,z5]),(0,[z10,z2,z3,z855,z4,z5]),(0,[z10,z2,z3,z4,z5,z856])],[(0,[z19,z371,z10,z857,z4,z5]),(0,[z30,z311,z2,z3,z4,z5])],[(0,[z77,z2,z858,z3,z4,z5]),(0,[z97,z2,z3,z169,z5,z11]),(0,[z19,z117,z2,z4,z5,z248])],[(0,[z10,z2,z13,z3,z4,z179]),(0,[z859,z10,z2,z3,z4,z5]),(0,[z860,z10,z2,z3,z4,z5]),(0,[z534,z10,z31,z3,z4,z5])],[(0,[z19,z10,z861,z3,z4,z5]),(0,[z19,z10,z2,z3,z4,z862]),(0,[z30,z2,z3,z319,z4,z5]),(0,[z863,z10,z2,z3,z4,z5]),(0,[z10,z2,z864,z3,z4,z5]),(0,[z865,z10,z2,z3,z4,z5]),(0,[z19,z286,z31,z3,z4,z5]),(0,[z10,z86,z3,z4,z5,z866]),(0,[z2,z3,z4,z544,z146,z5])],[(0,[z19,z867,z10,z3,z4,z5]),(0,[z6,z30,z313,z2,z4,z5]),(0,[z97,z143,z10,z2,z3,z5]),(0,[z19,z30,z2,z4,z5,z198]),(0,[z19,z10,z868,z4,z98,z5]),(0,[z19,z2,z3,z4,z5,z869])],[(0,[z10,z31,z17,z4,z5,z198]),(0,[z870,z10,z2,z3,z4,z5]),(0,[z19,z10,z31,z871,z4,z5])],[(0,[z872,z10,z2,z3,z4,z5]),(0,[z30,z2,z131,z103,z4,z5]),(0,[z19,z30,z3,z4,z157,z5]),(0,[z10,z31,z3,z586,z4,z5]),(0,[z19,z10,z873,z3,z4,z5])],[(0,[z10,z2,z3,z4,z5,z874])],[(0,[z6,z10,z307,z2,z4,z5]),(0,[z875,z10,z2,z3,z5,z68]),(0,[z19,z10,z2,z3,z876,z93])],[(0,[z126,z30,z2,z3,z4,z5]),(0,[z6,z10,z2,z103,z4,z104]),(0,[z877,z10,z2,z3,z4,z11]),(0,[z878,z10,z31,z3,z4,z5]),(0,[z112,z19,z10,z74,z330,z5])],[(0,[z19,z10,z879,z2,z4,z5]),(0,[z19,z880,z10,z3,z4,z5]),(0,[z10,z2,z881,z3,z4,z5]),(0,[z61,z19,z10,z31,z5,z198]),(0,[z171,z19,z10,z3,z715,z5]),(0,[z112,z19,z230,z2,z4,z5])],[(0,[z69,z19,z10,z31,z4,z5]),(0,[z170,z2,z25,z3,z4,z5]),(0,[z10,z2,z13,z41,z4,z5]),(0,[z10,z2,z3,z4,z5,z882]),(0,[z171,z143,z10,z2,z3,z5]),(0,[z502,z19,z30,z31,z4,z5]),(0,[z883,z10,z2,z3,z4,z5]),(0,[z112,z19,z31,z25,z4,z5]),(0,[z2,z3,z4,z390,z58,z5]),(0,[z16,z19,z10,z4,z5,z458])]],
   [[(0,[z6,z10,z3,z4,z5,z14]),(0,[z10,z2,z3,z4,z884,z5]),(0,[z19,z10,z63,z4,z5,z284])],[(0,[z2,z25,z3,z4,z5,z364]),(0,[z48,z30,z2,z3,z4,z5]),(0,[z885,z10,z2,z3,z4,z5])],[(0,[z2,z272,z13,z3,z4,z5]),(0,[z886,z10,z2,z3,z4,z5]),(0,[z92,z10,z2,z3,z11,z93]),(0,[z48,z10,z2,z193,z82,z5]),(0,[z348,z47,z10,z2,z4,z5]),(0,[z887,z19,z30,z31,z4,z5]),(0,[z112,z19,z30,z2,z82,z5]),(0,[z552,z10,z31,z3,z4,z5]),(0,[z888,z10,z2,z3,z4,z5])],[(0,[z19,z334,z25,z3,z4,z5]),(0,[z8,z10,z643,z3,z4,z5]),(0,[z19,z10,z63,z186,z4,z5])],[(0,[z19,z86,z272,z3,z4,z5]),(0,[z338,z10,z2,z4,z5,z198]),(0,[z19,z207,z2,z3,z4,z889]),(0,[z10,z2,z3,z4,z890,z5])],[(0,[z6,z30,z31,z3,z4,z5]),(0,[z48,z891,z2,z3,z4,z5]),(0,[z19,z10,z892,z3,z4,z5])],[(0,[z67,z78,z2,z3,z4,z5]),(0,[z19,z893,z10,z2,z4,z5]),(0,[z8,z218,z2,z3,z4,z5]),(0,[z226,z19,z10,z31,z4,z5]),(0,[z19,z10,z31,z894,z4,z5])],[(0,[z170,z10,z2,z4,z397,z5]),(0,[z19,z33,z86,z25,z4,z5]),(0,[z253,z9,z2,z3,z4,z5])],[(0,[z6,z10,z2,z895,z4,z5]),(0,[z19,z30,z2,z4,z896,z5]),(0,[z10,z2,z3,z4,z897,z5]),(0,[z898,z19,z30,z3,z4,z5]),(0,[z19,z30,z899,z2,z4,z5])],[(0,[z580,z10,z2,z3,z4,z5]),(0,[z19,z900,z2,z3,z4,z5]),(0,[z6,z267,z2,z3,z4,z5]),(0,[z10,z2,z3,z901,z4,z5]),(0,[z19,z36,z2,z138,z4,z5]),(0,[z10,z2,z3,z4,z5,z902])],[(0,[z6,z30,z139,z2,z4,z5]),(0,[z48,z10,z2,z3,z903,z5]),(0,[z48,z10,z40,z3,z4,z5]),(1,[z92,z16,z19,z10,z2])],[(0,[z10,z2,z904,z3,z4,z5]),(1,[z61,z19,z30,z2,z5]),(0,[z19,z30,z2,z103,z4,z198]),(0,[z92,z19,z10,z2,z290,z93])],[(0,[z19,z10,z2,z905,z4,z5]),(0,[z10,z2,z3,z236,z347,z5]),(0,[z92,z19,z30,z2,z3,z93]),(0,[z285,z19,z446,z10,z3,z4]),(0,[z575,z10,z31,z3,z4,z5]),(0,[z19,z10,z2,z3,z906,z5]),(0,[z10,z2,z3,z4,z5,z907])],[(0,[z6,z30,z2,z4,z104,z5]),(0,[z8,z213,z2,z3,z4,z5]),(0,[z10,z2,z3,z908,z4,z5]),(0,[z2,z3,z4,z5,z11,z663]),(0,[z80,z19,z30,z31,z4,z5])],[(0,[z1,z2,z909,z3,z4,z5])],[(0,[z77,z597,z86,z3,z4,z5]),(0,[z302,z10,z323,z3,z4,z5]),(0,[z19,z910,z2,z3,z4,z5]),(0,[z911,z10,z2,z3,z4,z5]),(0,[z10,z2,z3,z912,z4,z5]),(0,[z48,z10,z3,z4,z5,z284]),(0,[z19,z36,z3,z4,z5,z192]),(0,[z10,z2,z4,z5,z165,z290])],[(0,[z105,z10,z96,z3,z4,z5]),(0,[z97,z19,z30,z31,z4,z5])],[(0,[z314,z597,z10,z3,z4,z5]),(0,[z19,z2,z272,z3,z4,z5]),(0,[z10,z2,z3,z913,z4,z5]),(0,[z19,z30,z31,z114,z4,z5]),(0,[z19,z2,z3,z114,z633,z5]),(0,[z10,z31,z914,z3,z4,z5])],[(0,[z444,z30,z2,z3,z4,z5]),(0,[z10,z2,z3,z4,z5,z915]),(0,[z19,z2,z4,z5,z499,z163])],[(0,[z77,z19,z30,z31,z4,z5]),(0,[z6,z10,z2,z29,z4,z5]),(0,[z6,z30,z2,z4,z172,z5]),(0,[z6,z30,z2,z116,z4,z5]),(0,[z916,z10,z2,z3,z4,z5]),(0,[z917,z10,z2,z3,z4,z5]),(0,[z19,z95,z918,z3,z4,z5]),(0,[z10,z2,z3,z4,z919,z5])],[(0,[z30,z2,z17,z4,z5,z198]),(0,[z338,z19,z30,z2,z4,z5]),(0,[z19,z10,z2,z3,z4,z920]),(0,[z19,z353,z2,z3,z4,z5]),(0,[z921,z10,z2,z3,z4,z5])],[(0,[z6,z10,z313,z3,z121,z5]),(0,[z19,z30,z31,z13,z4,z5]),(0,[z8,z446,z10,z3,z4,z5]),(0,[z19,z10,z3,z4,z922,z5]),(0,[z19,z10,z923,z3,z4,z5])],[(0,[z126,z10,z2,z3,z924,z5]),(0,[z311,z2,z25,z3,z4,z5]),(0,[z19,z3,z4,z5,z7,z644])],[(0,[z315,z6,z30,z2,z4,z5]),(0,[z54,z6,z30,z2,z4,z5]),(0,[z6,z10,z181,z3,z4,z5]),(0,[z10,z275,z3,z17,z4,z5]),(0,[z10,z3,z17,z4,z5,z284])],[(0,[z19,z10,z2,z4,z925,z5]),(0,[z19,z30,z31,z4,z715,z5]),(0,[z19,z31,z3,z4,z926,z5])],[(0,[z19,z294,z25,z3,z4,z5]),(0,[z8,z2,z25,z3,z17,z5]),(0,[z19,z10,z2,z3,z4,z927]),(0,[z19,z141,z31,z3,z4,z5])],[(0,[z6,z10,z2,z182,z4,z5]),(0,[z8,z10,z2,z3,z4,z179]),(0,[z19,z30,z2,z144,z4,z5]),(0,[z33,z574,z10,z31,z4,z5]),(0,[z928,z19,z2,z3,z4,z5]),(0,[z19,z230,z2,z82,z4,z5])],[(0,[z6,z77,z10,z31,z4,z5]),(0,[z6,z10,z31,z121,z4,z5]),(0,[z929,z10,z2,z3,z4,z12]),(0,[z19,z211,z74,z3,z4,z5])],[(0,[z19,z930,z2,z3,z4,z5]),(0,[z401,z30,z2,z3,z4,z5]),(0,[z112,z19,z2,z25,z330,z5])],[(0,[z69,z30,z2,z13,z4,z5]),(0,[z10,z2,z3,z4,z931,z5]),(0,[z10,z2,z3,z4,z5,z932]),(0,[z10,z2,z3,z4,z5,z933]),(0,[z934,z10,z2,z3,z4,z5]),(0,[z171,z19,z30,z3,z172,z5]),(0,[z2,z25,z3,z4,z5,z866]),(0,[z19,z2,z935,z3,z4,z5]),(0,[z171,z19,z10,z3,z263,z5]),(0,[z19,z936,z2,z3,z4,z5]),(0,[z937,z19,z10,z3,z4,z5]),(0,[z61,z19,z10,z2,z194,z5])],[(0,[z10,z2,z177,z4,z5,z198]),(0,[z10,z2,z938,z3,z4,z5]),(0,[z615,z10,z31,z3,z4,z5]),(0,[z10,z2,z3,z939,z4,z5])],[(0,[z2,z3,z17,z4,z58,z5]),(0,[z10,z560,z3,z17,z4,z5]),(0,[z552,z10,z63,z2,z4,z5]),(0,[z10,z86,z940,z3,z4,z5])]],
   [[(0,[z941,z10,z2,z3,z4,z5])],[(0,[z6,z10,z31,z313,z4,z5]),(0,[z10,z31,z4,z5,z497,z11])],[(0,[z6,z30,z63,z2,z4,z5]),(0,[z48,z33,z2,z25,z4,z5]),(0,[z19,z9,z2,z3,z4,z5])],[(0,[z8,z10,z2,z41,z4,z5]),(0,[z10,z2,z3,z942,z4,z5]),(0,[z10,z2,z3,z4,z5,z943]),(0,[z19,z679,z25,z3,z4,z5]),(0,[z19,z944,z2,z3,z4,z5]),(0,[z394,z2,z3,z4,z5,z265])],[(0,[z10,z2,z858,z13,z4,z5]),(0,[z112,z6,z10,z2,z330,z5]),(0,[z6,z10,z2,z4,z5,z290]),(0,[z945,z10,z2,z3,z4,z5]),(0,[z10,z2,z3,z4,z5,z946])],[(0,[z67,z314,z10,z3,z4,z5]),(0,[z19,z10,z947,z3,z4,z5]),(0,[z10,z2,z3,z236,z5,z93])],[(0,[z334,z10,z3,z17,z4,z5]),(0,[z948,z10,z3,z4,z5,z949]),(0,[z480,z30,z2,z3,z4,z5]),(0,[z19,z10,z950,z3,z4,z5]),(0,[z112,z19,z10,z2,z179,z330])],[(0,[z19,z2,z3,z4,z5,z951]),(0,[z952,z10,z2,z3,z4,z5])],[(0,[z6,z69,z10,z31,z4,z5]),(0,[z2,z25,z3,z249,z4,z5]),(0,[z19,z30,z31,z4,z5,z93]),(0,[z953,z19,z2,z3,z4,z954]),(0,[z19,z2,z955,z3,z4,z538])],[(0,[z19,z10,z40,z3,z4,z5])],[(0,[z835,z10,z106,z3,z4,z5]),(0,[z19,z10,z2,z354,z4,z5]),(0,[z10,z2,z3,z4,z956,z5])],[(0,[z957,z19,z2,z3,z4,z5]),(0,[z126,z2,z25,z3,z4,z5]),(0,[z48,z10,z2,z3,z4,z364]),(0,[z10,z2,z3,z347,z4,z12]),(0,[z10,z2,z262,z103,z4,z5]),(0,[z19,z30,z63,z86,z4,z5]),(0,[z112,z19,z10,z2,z330,z5])],[],[(0,[z315,z30,z2,z103,z4,z5]),(0,[z642,z10,z31,z3,z4,z5]),(0,[z288,z10,z86,z3,z4,z5])],[(0,[z10,z31,z4,z5,z11,z198]),(0,[z217,z117,z10,z2,z4,z5]),(0,[z958,z10,z2,z3,z4,z5]),(0,[z19,z2,z959,z3,z4,z5]),(0,[z960,z10,z2,z3,z4,z5]),(0,[z19,z10,z289,z3,z4,z5])],[(0,[z48,z2,z25,z3,z4,z5]),(0,[z10,z2,z961,z3,z4,z5])],[(0,[z19,z30,z371,z2,z4,z5]),(0,[z19,z30,z31,z4,z320,z5]),(0,[z19,z186,z25,z3,z4,z5]),(0,[z24,z10,z2,z3,z4,z155])],[(0,[z19,z2,z962,z3,z4,z5]),(0,[z10,z2,z963,z3,z4,z5]),(0,[z19,z141,z31,z82,z4,z5])],[(0,[z964,z10,z2,z3,z4,z5]),(0,[z8,z965,z2,z3,z4,z5]),(0,[z10,z560,z3,z4,z5,z11])],[(0,[z966,z10,z2,z3,z4,z5])],[(0,[z19,z30,z31,z335,z4,z5]),(0,[z261,z19,z2,z3,z4,z434]),(0,[z19,z10,z15,z4,z5,z89]),(0,[z10,z31,z3,z4,z731,z5]),(0,[z19,z10,z31,z116,z4,z5])],[(0,[z546,z6,z30,z2,z4,z5]),(0,[z498,z8,z10,z2,z3,z5]),(0,[z19,z10,z31,z664,z4,z5]),(0,[z19,z30,z2,z103,z4,z306]),(0,[z245,z642,z10,z3,z4,z192]),(0,[z10,z2,z3,z967,z4,z5]),(0,[z19,z10,z332,z103,z4,z5])],[(0,[z6,z887,z30,z2,z4,z5]),(0,[z19,z141,z63,z2,z4,z5])],[(0,[z19,z10,z323,z3,z4,z5]),(0,[z6,z30,z2,z4,z149,z5]),(0,[z92,z10,z2,z13,z3,z93]),(0,[z10,z2,z3,z968,z4,z5]),(0,[z19,z2,z3,z5,z359,z68])],[(0,[z315,z10,z2,z262,z4,z5]),(0,[z520,z6,z30,z2,z4,z5]),(0,[z6,z19,z267,z2,z4,z5]),(0,[z10,z2,z13,z193,z82,z5])],[(0,[z334,z10,z3,z4,z5,z11]),(0,[z10,z2,z3,z4,z969,z5]),(0,[z19,z139,z2,z3,z114,z5]),(0,[z328,z10,z86,z3,z4,z5]),(0,[z19,z10,z86,z194,z4,z5])],[(0,[z19,z218,z10,z31,z4,z5]),(0,[z10,z2,z3,z5,z11,z577]),(0,[z92,z112,z19,z10,z31,z5]),(0,[z19,z10,z2,z3,z4,z379]),(0,[z19,z9,z2,z82,z4,z5])],[(0,[z19,z258,z178,z2,z4,z5])],[(0,[z546,z19,z30,z2,z4,z5]),(0,[z19,z30,z37,z3,z4,z38])],[(0,[z10,z2,z3,z4,z5,z970]),(0,[z10,z2,z3,z4,z971,z5]),(0,[z108,z19,z30,z2,z4,z5]),(0,[z19,z86,z3,z4,z5,z265])],[(0,[z61,z8,z10,z2,z3,z5]),(0,[z143,z10,z2,z3,z17,z5]),(0,[z19,z25,z3,z4,z59,z5]),(0,[z552,z188,z2,z3,z4,z5])],[(0,[z19,z2,z3,z4,z972,z5]),(0,[z8,z423,z2,z3,z4,z5]),(0,[z973,z10,z2,z3,z4,z5])]],
   [[(0,[z19,z10,z974,z3,z4,z5]),(0,[z36,z2,z3,z17,z4,z5]),(0,[z10,z2,z4,z5,z11,z975]),(0,[z19,z33,z423,z2,z4,z5]),(0,[z444,z2,z25,z3,z4,z5]),(0,[z19,z976,z2,z3,z4,z5])],[(0,[z302,z110,z308,z3,z4,z5]),(0,[z19,z977,z2,z3,z4,z5]),(0,[z19,z47,z3,z978,z4,z5]),(0,[z19,z33,z2,z25,z4,z5]),(0,[z19,z10,z979,z3,z4,z5])],[(0,[z6,z30,z2,z980,z4,z5]),(0,[z19,z30,z213,z2,z4,z5]),(0,[z19,z981,z2,z3,z4,z5]),(0,[z635,z19,z30,z2,z4,z5]),(0,[z19,z982,z10,z3,z4,z5]),(0,[z19,z34,z31,z3,z4,z5])],[(0,[z48,z10,z2,z3,z5,z68])],[(0,[z302,z10,z21,z3,z4,z5]),(0,[z19,z36,z2,z3,z4,z5]),(0,[z983,z19,z10,z2,z3,z5]),(0,[z19,z2,z3,z4,z984,z5])],[(0,[z6,z10,z2,z659,z4,z5]),(0,[z19,z10,z2,z4,z985,z5]),(0,[z128,z10,z31,z2,z4,z5]),(0,[z19,z117,z207,z2,z4,z5]),(0,[z19,z10,z3,z4,z5,z986])],[(0,[z6,z10,z31,z4,z5,z11]),(0,[z8,z987,z10,z2,z4,z5]),(0,[z8,z10,z2,z3,z988,z5]),(0,[z10,z2,z3,z989,z4,z5]),(0,[z19,z30,z2,z4,z5,z954]),(0,[z19,z30,z207,z31,z4,z5]),(0,[z10,z2,z3,z990,z4,z5])],[(0,[z67,z1,z31,z3,z4,z5]),(0,[z19,z10,z3,z4,z991,z5]),(0,[z19,z992,z137,z2,z4,z5])],[(0,[z69,z19,z213,z31,z4,z5]),(0,[z19,z10,z622,z3,z4,z5]),(0,[z19,z2,z25,z144,z4,z5])],[(0,[z993,z994,z2,z3,z4,z5]),(0,[z995,z10,z2,z3,z4,z5]),(0,[z30,z2,z4,z5,z11,z198])],[(0,[z8,z10,z2,z3,z996,z5]),(1,[z30,z2,z175,z4,z5]),(0,[z19,z10,z2,z3,z4,z997]),(0,[z401,z2,z25,z3,z4,z5]),(0,[z998,z10,z2,z3,z4,z5]),(0,[z19,z10,z2,z4,z5,z595])],[(0,[z597,z2,z3,z4,z5,z999]),(0,[z10,z332,z3,z17,z4,z5]),(0,[z1000,z10,z2,z3,z5,z11]),(0,[z19,z211,z2,z3,z4,z5])],[(0,[z53,z10,z2,z13,z4,z5]),(0,[z2,z13,z3,z4,z296,z5]),(0,[z10,z3,z4,z5,z11,z284]),(0,[z19,z31,z25,z3,z4,z5]),(0,[z10,z1001,z2,z3,z4,z5]),(0,[z19,z2,z3,z4,z5,z1002]),(0,[z61,z19,z2,z3,z5,z359])],[(0,[z6,z10,z2,z13,z4,z5]),(0,[z10,z2,z3,z4,z5,z1003]),(0,[z10,z2,z3,z4,z5,z1004]),(0,[z1005,z10,z2,z3,z4,z5])],[],[(0,[z19,z110,z86,z3,z4,z5]),(0,[z1006,z10,z2,z3,z4,z5]),(0,[z476,z10,z2,z3,z4,z5]),(0,[z1007,z10,z2,z3,z4,z5])],[(0,[z314,z10,z13,z3,z4,z5]),(0,[z97,z6,z2,z3,z169,z5]),(0,[z19,z10,z86,z501,z4,z5]),(0,[z19,z10,z3,z4,z1008,z5])],[(0,[z19,z2,z25,z598,z4,z5]),(0,[z1009,z2,z3,z4,z5,z999]),(0,[z10,z86,z3,z4,z146,z5]),(0,[z676,z10,z2,z41,z4,z5])],[(0,[z112,z19,z30,z86,z4,z5]),(0,[z128,z33,z2,z25,z4,z5])],[(0,[z19,z10,z2,z4,z5,z503]),(1,[z10,z31,z4,z5,z364]),(0,[z36,z2,z3,z4,z5,z11]),(0,[z245,z48,z10,z3,z4,z192])],[(0,[z77,z2,z417,z3,z4,z5]),(0,[z207,z2,z3,z17,z4,z208]),(0,[z10,z2,z17,z4,z145,z5]),(0,[z132,z10,z31,z3,z4,z11]),(0,[z48,z10,z2,z194,z4,z5]),(0,[z19,z30,z2,z4,z5,z163]),(0,[z480,z2,z25,z3,z4,z5]),(0,[z285,z19,z10,z3,z4,z157])],[(0,[z10,z1010,z2,z3,z4,z11]),(0,[z6,z10,z3,z4,z65,z5]),(0,[z572,z30,z2,z3,z4,z5]),(0,[z1011,z10,z2,z3,z4,z5]),(0,[z18,z19,z2,z3,z347,z4])],[(0,[z10,z2,z3,z4,z1012,z5]),(0,[z2,z3,z4,z5,z11,z7]),(0,[z19,z95,z599,z3,z4,z5]),(0,[z64,z19,z10,z86,z3,z4]),(0,[z19,z10,z3,z4,z1013,z5])],[(0,[z1014,z2,z3,z4,z5,z11]),(0,[z97,z19,z2,z3,z169,z5]),(0,[z92,z19,z10,z40,z3,z93])],[(0,[z10,z3,z4,z59,z5,z11]),(0,[z19,z31,z3,z4,z5,z7])],[(0,[z10,z2,z131,z3,z4,z5]),(0,[z48,z1015,z2,z3,z4,z5]),(0,[z19,z10,z3,z4,z5,z1016])],[(0,[z16,z10,z2,z13,z4,z5]),(0,[z10,z1017,z2,z3,z4,z5])],[(0,[z1018,z10,z2,z3,z4,z11]),(0,[z6,z10,z137,z2,z4,z5]),(0,[z6,z2,z3,z4,z58,z5]),(0,[z6,z213,z2,z3,z4,z5]),(0,[z8,z30,z2,z3,z4,z5]),(0,[z10,z692,z3,z1019,z4,z5]),(0,[z1020,z10,z2,z3,z4,z5]),(0,[z1021,z10,z2,z3,z4,z5]),(0,[z19,z2,z1022,z3,z4,z5])],[(0,[z126,z30,z10,z2,z4,z5]),(0,[z8,z10,z2,z193,z82,z5])],[(0,[z19,z2,z25,z441,z4,z5]),(0,[z19,z2,z1023,z3,z4,z5]),(0,[z584,z30,z2,z3,z4,z5]),(0,[z19,z10,z1024,z3,z4,z5]),(0,[z1025,z10,z2,z3,z4,z5])],[(0,[z10,z2,z3,z4,z146,z5]),(0,[z31,z25,z13,z3,z4,z5]),(0,[z2,z25,z3,z4,z5,z409]),(0,[z10,z332,z3,z4,z5,z11]),(0,[z19,z30,z186,z3,z4,z5]),(0,[z19,z141,z3,z4,z59,z5])],[(0,[z6,z30,z2,z4,z306,z5]),(0,[z10,z94,z13,z3,z4,z5]),(0,[z19,z1026,z2,z3,z4,z5]),(0,[z30,z2,z177,z3,z4,z5]),(1,[z10,z31,z177,z4,z5]),(0,[z617,z141,z2,z3,z4,z5])]],
   [[(0,[z6,z19,z230,z2,z4,z5]),(0,[z19,z47,z1027,z3,z4,z5]),(0,[z19,z230,z2,z4,z5,z198]),(0,[z18,z19,z3,z4,z5,z458])],[(0,[z6,z19,z31,z25,z4,z5]),(0,[z85,z10,z2,z3,z4,z409]),(0,[z19,z286,z86,z3,z4,z5]),(0,[z10,z1028,z2,z3,z4,z5])],[(0,[z10,z2,z1029,z3,z4,z5]),(0,[z19,z30,z3,z4,z5,z458]),(0,[z19,z188,z31,z3,z4,z5])],[(0,[z19,z10,z31,z980,z4,z5]),(0,[z19,z10,z31,z1030,z4,z5])],[(0,[z10,z2,z3,z4,z5,z1031]),(0,[z8,z1032,z2,z3,z4,z5]),(0,[z8,z10,z40,z3,z4,z5]),(0,[z19,z247,z3,z4,z5,z1033]),(0,[z600,z30,z2,z3,z4,z5]),(0,[z62,z19,z30,z2,z4,z5]),(0,[z19,z31,z25,z82,z4,z5]),(0,[z19,z10,z137,z86,z4,z5])],[(0,[z6,z30,z53,z2,z4,z5]),(0,[z6,z2,z3,z802,z4,z5]),(0,[z19,z1034,z2,z3,z4,z5]),(0,[z19,z10,z868,z3,z4,z5]),(0,[z19,z1035,z2,z3,z4,z5]),(0,[z19,z187,z86,z3,z4,z5])],[(0,[z1036,z19,z2,z3,z4,z5]),(0,[z19,z10,z31,z103,z4,z203]),(1,[z617,z10,z31,z4,z5])],[(0,[z835,z6,z10,z31,z4,z5]),(0,[z288,z10,z2,z3,z4,z5]),(0,[z10,z1037,z2,z3,z4,z5]),(0,[z19,z207,z31,z3,z4,z208])],[(0,[z19,z10,z3,z4,z1038,z5]),(0,[z1039,z10,z2,z3,z4,z5])],[(0,[z19,z53,z334,z10,z4,z5]),(0,[z1040,z10,z2,z3,z4,z5]),(0,[z8,z10,z3,z4,z5,z284]),(0,[z48,z230,z2,z3,z4,z5]),(0,[z19,z30,z2,z103,z4,z104]),(0,[z1041,z19,z2,z3,z4,z5]),(0,[z19,z10,z729,z41,z4,z5])],[(0,[z48,z110,z2,z3,z4,z5]),(0,[z19,z10,z31,z1042,z4,z5]),(0,[z1043,z10,z2,z3,z4,z5])],[(0,[z6,z10,z2,z4,z145,z5]),(0,[z10,z2,z1044,z3,z319,z5]),(0,[z1045,z10,z2,z3,z4,z5]),(0,[z19,z10,z1046,z2,z4,z5]),(0,[z19,z10,z2,z3,z4,z1047])],[(0,[z1048,z10,z2,z3,z4,z11]),(0,[z302,z6,z10,z31,z4,z5]),(0,[z19,z30,z134,z2,z4,z5]),(0,[z10,z31,z3,z4,z5,z364]),(0,[z19,z30,z3,z4,z5,z14]),(0,[z552,z10,z86,z3,z4,z5]),(0,[z19,z10,z3,z4,z5,z1049])],[(0,[z48,z10,z294,z3,z4,z5]),(0,[z10,z2,z13,z4,z397,z5]),(0,[z309,z48,z10,z31,z4,z5]),(0,[z19,z47,z1050,z3,z4,z5]),(0,[z1051,z10,z2,z3,z4,z5])],[(0,[z835,z19,z10,z31,z4,z5]),(0,[z64,z10,z2,z3,z17,z4]),(0,[z234,z10,z31,z3,z4,z5])],[(0,[z6,z10,z31,z106,z4,z5]),(0,[z6,z30,z86,z3,z4,z5]),(0,[z6,z267,z2,z182,z4,z5]),(0,[z19,z10,z2,z3,z4,z1052]),(0,[z19,z47,z30,z31,z4,z5]),(0,[z1053,z10,z2,z3,z4,z5]),(0,[z90,z444,z10,z2,z4,z198])],[(0,[z10,z63,z2,z4,z5,z364]),(0,[z10,z96,z3,z1054,z4,z5]),(0,[z19,z30,z2,z3,z4,z336])],[(0,[z6,z1055,z10,z2,z4,z5]),(0,[z48,z247,z28,z3,z4,z5]),(0,[z24,z446,z10,z3,z4,z5]),(0,[z19,z10,z3,z121,z227,z5]),(0,[z19,z1056,z2,z3,z4,z5])],[(1,[z67,z314,z3,z4,z5]),(0,[z6,z828,z10,z3,z4,z5]),(0,[z19,z1057,z2,z3,z4,z5]),(0,[z10,z2,z3,z4,z1058,z5])],[(0,[z10,z2,z3,z4,z1059,z5])],[(0,[z8,z10,z2,z3,z924,z5]),(0,[z19,z30,z2,z895,z4,z5]),(0,[z112,z19,z10,z275,z4,z5])],[(0,[z1060,z19,z2,z3,z4,z5])],[(0,[z302,z308,z25,z3,z4,z5]),(0,[z19,z207,z3,z4,z208,z14]),(0,[z10,z31,z1061,z3,z4,z5]),(0,[z10,z914,z2,z3,z4,z5]),(0,[z1062,z10,z2,z3,z4,z5])],[(0,[z6,z10,z2,z4,z1063,z5]),(0,[z90,z6,z10,z31,z4,z5]),(0,[z19,z95,z30,z31,z4,z5]),(0,[z19,z2,z3,z4,z5,z1064])],[(0,[z19,z30,z513,z2,z4,z5]),(0,[z19,z1015,z2,z3,z4,z5]),(0,[z19,z355,z10,z2,z4,z5]),(0,[z135,z10,z2,z3,z4,z146])],[(0,[z10,z1065,z2,z3,z4,z5]),(0,[z10,z2,z13,z3,z5,z68]),(0,[z10,z2,z193,z3,z236,z5]),(0,[z19,z10,z3,z4,z5,z1066]),(0,[z152,z19,z10,z3,z4,z5])],[(0,[z30,z2,z25,z13,z4,z5]),(0,[z19,z10,z15,z3,z4,z5]),(0,[z112,z19,z30,z2,z402,z5]),(0,[z19,z10,z2,z3,z4,z1067])],[(0,[z10,z716,z3,z17,z4,z5]),(0,[z19,z247,z918,z3,z4,z5]),(0,[z19,z10,z2,z4,z98,z5]),(0,[z19,z10,z3,z4,z5,z1068]),(0,[z92,z19,z10,z2,z3,z876])],[(0,[z6,z10,z2,z559,z4,z5]),(0,[z10,z106,z323,z3,z4,z5]),(0,[z8,z10,z86,z3,z320,z5]),(0,[z48,z286,z2,z3,z4,z5]),(0,[z245,z19,z30,z31,z4,z5]),(0,[z112,z19,z211,z2,z4,z5])],[(0,[z6,z19,z10,z294,z4,z5]),(0,[z9,z2,z3,z17,z4,z5]),(0,[z10,z86,z3,z4,z5,z11]),(0,[z19,z30,z33,z31,z4,z5]),(0,[z19,z2,z1069,z3,z4,z5]),(0,[z19,z34,z162,z3,z4,z5])],[(0,[z10,z2,z3,z17,z1070,z5]),(0,[z10,z2,z3,z4,z5,z1071]),(0,[z48,z1072,z10,z3,z4,z5]),(0,[z1073,z10,z2,z3,z4,z5]),(0,[z2,z3,z4,z296,z553,z5])],[(0,[z6,z10,z294,z2,z4,z5]),(0,[z19,z30,z2,z29,z4,z5]),(0,[z19,z117,z2,z25,z4,z5]),(0,[z19,z10,z1074,z2,z4,z5]),(0,[z19,z10,z86,z1075,z4,z5]),(0,[z19,z10,z1076,z3,z4,z5]),(0,[z315,z10,z2,z103,z4,z104])]],
   [[(0,[z19,z1077,z2,z3,z4,z5])],[(0,[z1078,z6,z10,z31,z4,z5]),(0,[z6,z30,z2,z4,z5,z198]),(0,[z6,z10,z2,z4,z5,z754]),(0,[z286,z2,z3,z17,z4,z5]),(0,[z19,z10,z49,z2,z4,z5]),(0,[z592,z19,z2,z3,z4,z5]),(0,[z19,z30,z313,z3,z121,z5]),(0,[z10,z291,z31,z3,z4,z5])],[(0,[z19,z10,z31,z794,z4,z5]),(0,[z19,z10,z37,z3,z4,z889]),(0,[z1079,z10,z2,z3,z4,z5]),(0,[z601,z30,z2,z3,z4,z5]),(0,[z19,z2,z25,z4,z5,z163]),(0,[z19,z10,z2,z1080,z4,z5])],[(0,[z48,z314,z10,z3,z4,z5]),(0,[z19,z30,z181,z3,z4,z5]),(0,[z2,z13,z3,z4,z5,z359]),(0,[z19,z141,z86,z3,z4,z5]),(0,[z19,z1081,z2,z3,z4,z5]),(0,[z1082,z10,z2,z3,z4,z5])],[(0,[z85,z10,z31,z3,z4,z5]),(0,[z1083,z19,z2,z3,z4,z5]),(0,[z10,z86,z3,z4,z5,z165])],[(0,[z302,z10,z1084,z3,z4,z5]),(0,[z10,z1085,z2,z3,z4,z5]),(0,[z19,z178,z2,z25,z4,z5]),(0,[z19,z30,z258,z2,z4,z5]),(0,[z19,z2,z25,z41,z4,z5]),(0,[z19,z2,z3,z4,z1086,z5])],[(0,[z1087,z10,z2,z3,z4,z5]),(0,[z19,z10,z2,z4,z104,z527]),(0,[z1088,z10,z2,z3,z4,z5])],[(0,[z19,z10,z2,z3,z4,z1089]),(0,[z8,z261,z2,z3,z4,z248]),(0,[z1090,z10,z2,z3,z4,z5]),(0,[z19,z10,z2,z3,z4,z1091]),(0,[z394,z10,z86,z3,z4,z5])],[(0,[z10,z2,z13,z459,z4,z5]),(0,[z19,z643,z25,z3,z4,z5]),(0,[z69,z48,z10,z31,z4,z5]),(0,[z48,z10,z2,z3,z4,z409]),(0,[z10,z2,z1092,z3,z4,z5]),(0,[z1093,z19,z10,z2,z4,z5]),(0,[z10,z31,z3,z4,z5,z866]),(0,[z19,z2,z3,z4,z1094,z5]),(0,[z615,z10,z86,z3,z4,z5])],[(0,[z19,z10,z1095,z3,z4,z5]),(0,[z6,z10,z2,z4,z5,z1096]),(0,[z8,z2,z25,z3,z4,z5]),(0,[z19,z2,z1097,z3,z4,z5]),(0,[z19,z2,z1098,z3,z1099,z5]),(0,[z19,z10,z31,z103,z347,z4]),(0,[z19,z10,z3,z4,z59,z5]),(0,[z703,z16,z19,z10,z4,z5])],[(0,[z617,z10,z2,z3,z4,z5]),(0,[z19,z1100,z2,z3,z4,z5]),(0,[z10,z13,z3,z4,z5,z644]),(0,[z10,z2,z13,z194,z4,z5]),(0,[z10,z2,z1101,z3,z4,z5]),(0,[z19,z30,z274,z2,z4,z5]),(0,[z19,z10,z2,z3,z1102,z5]),(0,[z1103,z10,z2,z3,z4,z5])],[(0,[z314,z10,z308,z3,z4,z5]),(0,[z48,z1104,z2,z3,z4,z5]),(0,[z1105,z10,z2,z4,z5,z89]),(0,[z19,z10,z31,z594,z4,z5]),(0,[z10,z2,z3,z1106,z4,z5])],[],[(0,[z92,z6,z10,z31,z4,z5]),(0,[z6,z423,z2,z3,z4,z5]),(0,[z19,z30,z31,z313,z4,z5]),(0,[z97,z19,z2,z144,z4,z5]),(0,[z10,z86,z3,z4,z271,z5]),(0,[z19,z10,z2,z4,z113,z5])],[(0,[z6,z10,z2,z142,z4,z5]),(0,[z19,z117,z10,z2,z4,z5]),(0,[z285,z19,z2,z25,z3,z4]),(0,[z18,z19,z2,z4,z5,z290])],[(0,[z64,z19,z30,z2,z3,z4]),(0,[z19,z30,z10,z31,z4,z5])],[(0,[z302,z10,z1107,z3,z4,z5]),(0,[z2,z25,z3,z17,z4,z5]),(0,[z19,z30,z2,z4,z5,z290])],[(0,[z10,z2,z103,z3,z4,z91])],[(0,[z10,z2,z3,z4,z1108,z5]),(0,[z19,z10,z2,z220,z4,z5]),(0,[z19,z10,z275,z4,z5,z198]),(0,[z253,z10,z332,z3,z4,z5])],[(0,[z464,z10,z2,z3,z4,z5]),(0,[z1109,z10,z2,z3,z4,z5]),(0,[z19,z10,z2,z4,z1110,z198]),(0,[z498,z19,z2,z3,z169,z5]),(0,[z916,z10,z2,z144,z4,z5]),(0,[z10,z86,z3,z4,z5,z299])],[(0,[z286,z2,z3,z4,z5,z11]),(0,[z1111,z1112,z2,z3,z4,z5]),(0,[z10,z2,z3,z4,z1113,z5]),(0,[z19,z30,z31,z599,z4,z5]),(0,[z135,z19,z10,z3,z121,z4])],[(0,[z19,z10,z2,z1114,z4,z5]),(0,[z19,z31,z272,z3,z4,z5]),(0,[z90,z10,z2,z3,z4,z91]),(0,[z8,z10,z31,z3,z17,z5]),(0,[z8,z1115,z2,z3,z4,z5]),(0,[z92,z19,z30,z2,z103,z4]),(0,[z19,z2,z3,z4,z5,z434]),(0,[z10,z2,z3,z4,z5,z1116])],[(0,[z285,z6,z10,z2,z3,z4]),(0,[z1117,z19,z10,z2,z3,z4]),(0,[z19,z10,z1118,z3,z4,z5])],[(0,[z261,z6,z30,z2,z4,z5]),(0,[z19,z30,z178,z2,z4,z5]),(0,[z19,z30,z2,z4,z5,z1119]),(0,[z19,z2,z25,z103,z4,z104]),(0,[z642,z10,z86,z3,z4,z5]),(0,[z19,z37,z3,z4,z38,z159])],[(0,[z1120,z10,z2,z3,z4,z5])],[(0,[z6,z10,z31,z4,z844,z5]),(0,[z19,z30,z1121,z3,z4,z5]),(0,[z19,z10,z1122,z3,z4,z5]),(0,[z2,z3,z4,z5,z165,z265])],[(0,[z97,z19,z2,z3,z1123,z5]),(0,[z19,z10,z31,z4,z5,z1124]),(0,[z19,z10,z86,z233,z4,z5]),(0,[z19,z9,z3,z4,z5,z644])],[(0,[z338,z30,z2,z3,z4,z5]),(0,[z48,z10,z275,z3,z4,z5]),(0,[z19,z2,z144,z114,z4,z5]),(0,[z19,z86,z3,z4,z5,z159])],[(0,[z92,z10,z2,z3,z4,z12]),(0,[z19,z30,z31,z4,z330,z5]),(0,[z617,z10,z94,z3,z4,z5])],[(0,[z835,z19,z10,z134,z4,z5]),(0,[z6,z353,z2,z3,z4,z5]),(0,[z8,z10,z2,z3,z5,z68]),(0,[z2,z25,z3,z158,z4,z5]),(0,[z19,z10,z2,z3,z4,z1125])],[(0,[z48,z141,z2,z3,z4,z5]),(0,[z19,z33,z10,z268,z4,z5]),(0,[z19,z2,z25,z3,z4,z336])],[(0,[z19,z110,z292,z2,z4,z5]),(0,[z309,z19,z30,z2,z4,z5]),(0,[z10,z275,z13,z3,z4,z5]),(0,[z19,z30,z31,z17,z4,z5]),(0,[z1126,z10,z2,z3,z4,z5]),(0,[z19,z187,z2,z3,z4,z5]),(0,[z19,z10,z2,z4,z1127,z5])]],
   [[(0,[z302,z10,z308,z3,z4,z5]),(0,[z132,z6,z10,z31,z4,z5]),(0,[z10,z2,z13,z4,z5,z497]),(0,[z346,z19,z30,z2,z4,z5]),(0,[z10,z2,z3,z4,z1128,z336]),(0,[z10,z74,z3,z4,z553,z5])],[(0,[z480,z286,z2,z3,z4,z5]),(0,[z92,z19,z10,z2,z194,z93]),(0,[z92,z16,z19,z10,z2,z4])],[(0,[z302,z19,z10,z134,z4,z5]),(0,[z19,z197,z2,z3,z4,z5]),(0,[z19,z10,z2,z4,z5,z89]),(0,[z19,z10,z31,z4,z5,z198]),(0,[z10,z2,z3,z4,z5,z1129]),(0,[z1130,z10,z2,z3,z4,z5])],[(0,[z2,z25,z3,z4,z5,z11]),(0,[z1131,z19,z10,z2,z4,z5]),(0,[z30,z2,z3,z4,z5,z866]),(0,[z135,z19,z10,z3,z4,z192])],[],[(0,[z67,z994,z2,z3,z4,z5]),(0,[z6,z30,z2,z86,z4,z5]),(0,[z47,z235,z3,z4,z5,z11]),(0,[z143,z10,z2,z193,z3,z5]),(0,[z19,z10,z2,z4,z5,z1132]),(0,[z19,z446,z30,z3,z4,z5]),(0,[z1133,z10,z2,z3,z4,z5]),(0,[z19,z2,z3,z4,z5,z1134]),(0,[z19,z10,z1135,z3,z4,z5]),(0,[z19,z1136,z2,z3,z4,z5])],[(0,[z10,z3,z4,z157,z5,z11]),(0,[z338,z10,z2,z4,z5,z1137]),(0,[z1138,z10,z2,z3,z4,z5]),(0,[z574,z10,z86,z3,z4,z5]),(0,[z97,z19,z3,z157,z169,z5]),(0,[z2,z3,z4,z5,z359,z299])],[(0,[z126,z10,z31,z3,z4,z5]),(0,[z10,z560,z13,z3,z4,z5]),(0,[z315,z48,z30,z2,z4,z5]),(0,[z1139,z10,z2,z3,z4,z5])],[(0,[z19,z30,z31,z308,z4,z5]),(0,[z19,z2,z3,z4,z5,z159]),(0,[z19,z30,z2,z1140,z4,z5]),(0,[z761,z10,z86,z3,z4,z5])],[(0,[z6,z30,z597,z2,z4,z5]),(0,[z19,z1141,z2,z3,z4,z5]),(0,[z2,z13,z3,z4,z544,z5]),(0,[z2,z3,z4,z5,z11,z951])],[(0,[z48,z10,z2,z3,z4,z1142]),(0,[z19,z1014,z2,z3,z4,z5]),(0,[z2,z1143,z13,z3,z4,z5]),(0,[z2,z25,z3,z4,z5,z165]),(0,[z575,z10,z2,z144,z4,z5])],[(0,[z19,z1144,z2,z3,z4,z5]),(0,[z6,z9,z2,z3,z4,z5]),(0,[z48,z10,z31,z3,z4,z5]),(0,[z1145,z10,z2,z3,z4,z5]),(0,[z460,z19,z10,z31,z4,z5])],[(0,[z19,z387,z2,z3,z4,z5]),(0,[z10,z2,z177,z182,z4,z5]),(0,[z19,z247,z3,z4,z1146,z5]),(0,[z10,z2,z3,z4,z5,z1147]),(0,[z128,z19,z10,z31,z4,z5]),(0,[z19,z34,z86,z3,z4,z5])],[(0,[z6,z10,z31,z251,z4,z5]),(0,[z6,z10,z275,z2,z4,z5]),(0,[z1148,z10,z2,z3,z4,z5]),(0,[z662,z2,z25,z3,z4,z5]),(0,[z19,z10,z2,z138,z4,z5]),(0,[z1149,z10,z2,z3,z4,z5])],[(0,[z334,z10,z13,z3,z4,z5]),(0,[z143,z10,z2,z3,z4,z5]),(0,[z8,z10,z2,z194,z4,z5]),(0,[z30,z2,z3,z249,z4,z5])],[(0,[z6,z10,z258,z31,z4,z5]),(0,[z10,z2,z3,z4,z5,z1150]),(0,[z405,z2,z3,z4,z5,z11])],[(0,[z19,z10,z1151,z2,z4,z5]),(0,[z19,z10,z2,z3,z4,z1152]),(0,[z601,z2,z25,z3,z4,z5]),(0,[z61,z19,z10,z2,z330,z5])],[(0,[z67,z1,z86,z3,z4,z5]),(0,[z48,z2,z3,z4,z5,z265]),(0,[z72,z10,z86,z3,z4,z5]),(0,[z19,z86,z3,z4,z296,z5])],[(0,[z6,z10,z40,z3,z4,z5]),(0,[z19,z10,z31,z4,z896,z5]),(0,[z1153,z10,z2,z3,z4,z5]),(0,[z19,z30,z31,z4,z5,z11]),(0,[z19,z1154,z10,z2,z4,z5]),(0,[z135,z19,z286,z2,z3,z4])],[(0,[z10,z13,z3,z4,z65,z5]),(0,[z10,z2,z3,z5,z11,z68]),(0,[z10,z2,z3,z4,z1155,z5]),(0,[z2,z25,z3,z4,z271,z5]),(0,[z171,z19,z286,z3,z4,z5]),(0,[z189,z10,z3,z4,z65,z5])],[(0,[z6,z10,z274,z31,z4,z5]),(0,[z6,z19,z30,z86,z4,z5]),(0,[z112,z48,z10,z2,z330,z5])],[(0,[z153,z19,z10,z31,z4,z5]),(0,[z314,z78,z10,z3,z4,z5]),(0,[z19,z10,z31,z103,z4,z198])],[(0,[z8,z10,z2,z3,z320,z5]),(0,[z19,z10,z2,z3,z4,z266]),(0,[z10,z2,z144,z4,z5,z11]),(0,[z10,z3,z4,z157,z271,z5])],[(0,[z105,z314,z10,z3,z4,z5]),(0,[z6,z10,z31,z4,z104,z5]),(0,[z1156,z10,z2,z3,z4,z5]),(0,[z24,z30,z2,z3,z4,z5])],[(0,[z8,z10,z1157,z3,z4,z5]),(0,[z19,z10,z1158,z3,z4,z5]),(0,[z19,z10,z74,z3,z4,z5]),(0,[z10,z86,z3,z4,z390,z5])],[(0,[z61,z19,z30,z2,z5,z198]),(0,[z2,z25,z3,z4,z5,z299])],[(0,[z69,z19,z30,z2,z4,z5]),(0,[z1159,z10,z1084,z3,z4,z5]),(0,[z112,z10,z2,z330,z5,z11])],[(0,[z6,z10,z1,z31,z4,z5]),(0,[z112,z6,z10,z31,z4,z5]),(0,[z10,z2,z262,z82,z4,z5])],[(0,[z2,z25,z262,z3,z4,z5]),(0,[z1160,z19,z47,z3,z4,z5]),(0,[z10,z1161,z2,z3,z4,z5]),(0,[z1162,z10,z2,z3,z4,z5]),(0,[z444,z10,z31,z3,z4,z5]),(0,[z61,z19,z10,z2,z193,z5])],[(0,[z67,z314,z1,z3,z4,z5]),(0,[z570,z2,z3,z17,z4,z5]),(0,[z6,z10,z31,z2,z4,z5]),(0,[z6,z10,z599,z2,z4,z5]),(0,[z6,z10,z31,z4,z172,z5]),(0,[z6,z10,z31,z116,z4,z5]),(0,[z60,z10,z2,z3,z4,z5]),(0,[z19,z30,z10,z94,z4,z5]),(0,[z112,z19,z10,z86,z330,z5])],[(0,[z10,z2,z3,z1163,z4,z5]),(0,[z48,z1164,z2,z3,z4,z5]),(0,[z19,z247,z599,z3,z4,z5]),(0,[z19,z2,z25,z4,z5,z290]),(0,[z261,z84,z2,z3,z4,z248]),(0,[z90,z19,z2,z4,z359,z198]),(0,[z10,z2,z1165,z41,z4,z5])],[(0,[z6,z30,z207,z2,z4,z5]),(0,[z10,z2,z3,z4,z266,z11]),(0,[z635,z19,z10,z3,z715,z5]),(0,[z19,z10,z3,z4,z1166,z5])]],
   [[(0,[z1167,z10,z2,z3,z4,z5]),(0,[z10,z31,z4,z5,z299,z198]),(0,[z10,z2,z3,z4,z5,z1168])],[(0,[z10,z63,z86,z13,z4,z5]),(0,[z394,z10,z2,z3,z4,z5]),(0,[z10,z31,z2,z177,z4,z5]),(0,[z261,z2,z3,z4,z11,z248]),(0,[z19,z30,z31,z103,z4,z5])],[(0,[z19,z47,z1107,z3,z4,z5]),(0,[z6,z139,z2,z3,z114,z5]),(0,[z126,z8,z10,z31,z4,z5]),(0,[z1169,z10,z2,z3,z4,z5]),(0,[z92,z8,z10,z2,z3,z93]),(0,[z132,z10,z2,z3,z4,z266]),(0,[z48,z10,z560,z3,z4,z5]),(0,[z90,z19,z2,z25,z4,z198]),(0,[z112,z19,z10,z31,z4,z5])],[(0,[z19,z10,z1170,z3,z4,z5]),(0,[z8,z230,z2,z3,z4,z5]),(0,[z48,z10,z31,z82,z4,z5]),(0,[z580,z10,z2,z4,z5,z163]),(0,[z61,z90,z19,z10,z2,z4])],[(0,[z8,z110,z2,z3,z4,z5]),(0,[z126,z10,z63,z2,z4,z5]),(0,[z6,z30,z370,z2,z4,z5]),(0,[z10,z2,z3,z4,z179,z11]),(0,[z1171,z10,z2,z3,z4,z5]),(0,[z108,z30,z2,z3,z4,z5]),(0,[z19,z117,z2,z114,z4,z5]),(0,[z19,z10,z31,z144,z4,z5]),(0,[z92,z19,z10,z2,z3,z1172])],[(0,[z6,z0,z10,z2,z4,z5]),(1,[z315,z10,z31,z4,z5]),(0,[z19,z622,z235,z3,z4,z5]),(0,[z19,z10,z274,z3,z4,z203]),(0,[z19,z10,z332,z82,z4,z5]),(0,[z19,z10,z4,z5,z290,z815])],[(0,[z520,z19,z1027,z3,z4,z5]),(0,[z19,z10,z2,z4,z5,z1173]),(0,[z19,z10,z31,z86,z4,z5]),(1,[z112,z64,z19,z10,z2])],[(0,[z8,z10,z294,z3,z4,z5]),(0,[z69,z10,z31,z13,z4,z5]),(0,[z10,z2,z3,z4,z5,z12]),(0,[z48,z33,z10,z31,z4,z5]),(0,[z48,z34,z2,z3,z4,z5]),(0,[z19,z10,z2,z1174,z4,z5]),(0,[z19,z30,z137,z2,z4,z5]),(0,[z44,z2,z1175,z3,z4,z5]),(0,[z1176,z10,z2,z3,z4,z5]),(0,[z1177,z10,z2,z3,z4,z5])],[(0,[z10,z294,z3,z17,z4,z5]),(0,[z36,z2,z13,z3,z4,z5]),(0,[z10,z2,z194,z4,z5,z11]),(0,[z127,z33,z10,z2,z4,z5]),(0,[z171,z135,z19,z10,z3,z172])],[(0,[z338,z2,z25,z3,z4,z5])],[(0,[z6,z10,z2,z1178,z4,z5]),(0,[z302,z78,z10,z3,z4,z5]),(0,[z6,z33,z2,z25,z4,z5]),(0,[z90,z6,z10,z2,z4,z198]),(0,[z10,z2,z3,z4,z5,z1179])],[(0,[z1180,z19,z30,z2,z4,z5]),(0,[z19,z10,z2,z1181,z4,z5]),(0,[z10,z1182,z2,z3,z4,z5]),(0,[z8,z247,z28,z3,z4,z5]),(0,[z8,z90,z10,z2,z4,z198]),(0,[z1183,z2,z3,z4,z5,z11]),(0,[z128,z10,z275,z3,z4,z5]),(0,[z472,z10,z31,z3,z4,z5])],[(0,[z10,z2,z138,z17,z4,z5])],[(0,[z19,z334,z10,z3,z4,z5]),(0,[z19,z10,z31,z598,z4,z5]),(0,[z6,z36,z2,z3,z4,z5]),(0,[z253,z10,z2,z3,z4,z5]),(0,[z48,z10,z2,z3,z4,z11]),(0,[z19,z446,z25,z3,z4,z5]),(0,[z19,z10,z2,z3,z392,z5]),(0,[z19,z2,z4,z5,z359,z89]),(0,[z171,z19,z3,z544,z172,z5])],[(0,[z19,z10,z339,z3,z4,z5]),(0,[z19,z30,z2,z1184,z4,z5]),(0,[z19,z47,z1185,z3,z4,z5]),(0,[z19,z31,z3,z4,z5,z265])],[(0,[z315,z10,z2,z3,z4,z364]),(0,[z10,z2,z1186,z138,z4,z5])],[(0,[z302,z110,z10,z3,z4,z5]),(0,[z570,z2,z3,z4,z5,z11]),(0,[z126,z10,z2,z3,z175,z5]),(0,[z6,z10,z31,z4,z5,z362]),(0,[z480,z10,z31,z3,z4,z5]),(0,[z36,z2,z3,z4,z5,z435]),(0,[z19,z10,z74,z82,z4,z5]),(0,[z19,z10,z3,z4,z5,z1187])],[(0,[z19,z30,z2,z3,z5,z68]),(0,[z1105,z10,z2,z3,z4,z5]),(0,[z90,z19,z10,z2,z4,z198]),(0,[z19,z353,z2,z41,z4,z5])],[(0,[z10,z679,z3,z17,z4,z5]),(0,[z33,z2,z25,z4,z5,z11]),(0,[z19,z30,z2,z3,z4,z807]),(0,[z19,z10,z1188,z3,z4,z5])],[(0,[z78,z10,z2,z3,z4,z5]),(0,[z315,z2,z25,z3,z4,z5]),(0,[z10,z332,z13,z3,z4,z5]),(0,[z171,z8,z10,z3,z172,z5]),(0,[z10,z2,z3,z4,z5,z1189]),(0,[z1190,z10,z2,z3,z4,z5]),(0,[z19,z216,z86,z3,z4,z5])],[(0,[z105,z19,z110,z3,z4,z5]),(0,[z6,z211,z2,z3,z4,z5]),(0,[z19,z218,z31,z2,z4,z5]),(0,[z19,z10,z2,z233,z4,z5]),(0,[z10,z2,z1191,z3,z4,z5]),(0,[z19,z1192,z2,z3,z4,z5])],[(0,[z19,z10,z1193,z3,z4,z5]),(0,[z520,z19,z30,z31,z4,z5]),(0,[z19,z1194,z86,z3,z4,z5]),(0,[z19,z10,z2,z3,z4,z595]),(0,[z92,z18,z19,z2,z3,z4])],[(0,[z6,z77,z30,z2,z4,z5]),(0,[z10,z2,z3,z4,z5,z91]),(0,[z6,z19,z10,z275,z4,z5]),(0,[z1195,z1196,z2,z3,z4,z5]),(0,[z8,z286,z2,z3,z4,z5])],[(0,[z6,z597,z10,z31,z4,z5]),(0,[z6,z30,z2,z193,z4,z5]),(0,[z1197,z10,z2,z3,z4,z5]),(0,[z19,z30,z2,z4,z145,z5]),(0,[z285,z19,z353,z2,z3,z4]),(0,[z10,z2,z1198,z3,z4,z5]),(0,[z315,z10,z31,z103,z4,z5])],[(0,[z108,z10,z31,z2,z4,z5])],[(0,[z19,z10,z1199,z2,z4,z5]),(0,[z19,z10,z1200,z3,z4,z5]),(0,[z6,z33,z10,z2,z4,z5]),(0,[z126,z10,z2,z283,z4,z5]),(0,[z10,z2,z3,z354,z4,z5]),(0,[z1045,z10,z2,z3,z4,z155]),(0,[z19,z10,z1201,z3,z4,z5]),(0,[z297,z10,z2,z3,z4,z5])],[(1,[z6,z30,z31,z4,z5]),(0,[z48,z10,z2,z3,z4,z1202]),(0,[z10,z2,z3,z4,z5,z266]),(0,[z10,z2,z3,z4,z5,z1203]),(0,[z19,z30,z31,z178,z4,z5]),(0,[z1204,z10,z2,z3,z4,z5]),(0,[z10,z2,z1205,z3,z4,z5])],[(0,[z19,z30,z31,z106,z4,z5]),(0,[z10,z294,z3,z4,z5,z11]),(0,[z10,z2,z103,z283,z4,z5]),(0,[z48,z10,z94,z3,z4,z5])],[(0,[z207,z2,z13,z3,z4,z208]),(0,[z10,z2,z3,z4,z1206,z5])],[(0,[z371,z10,z2,z13,z4,z5]),(0,[z8,z314,z10,z3,z4,z5]),(0,[z61,z19,z10,z31,z2,z5]),(0,[z1207,z10,z2,z3,z4,z5])],[(0,[z19,z1208,z2,z3,z4,z5]),(0,[z10,z2,z1209,z3,z4,z5]),(0,[z836,z19,z10,z3,z4,z5]),(0,[z2,z25,z3,z4,z390,z5]),(0,[z19,z2,z1210,z41,z4,z5])],[(0,[z10,z2,z1211,z3,z4,z5]),(0,[z10,z1212,z2,z3,z4,z5]),(0,[z19,z564,z2,z3,z4,z5]),(0,[z10,z31,z311,z3,z4,z5])]],
   [[(0,[z574,z10,z2,z3,z4,z5]),(0,[z10,z2,z3,z136,z4,z5]),(0,[z112,z30,z2,z13,z4,z5]),(0,[z30,z2,z3,z4,z5,z12]),(0,[z10,z2,z3,z4,z149,z12]),(0,[z19,z47,z1213,z3,z4,z5]),(0,[z581,z30,z2,z3,z4,z5])],[(0,[z6,z10,z31,z4,z149,z5]),(0,[z19,z10,z31,z4,z5,z1214]),(0,[z30,z2,z17,z4,z397,z5]),(1,[z19,z30,z31,z4,z5]),(0,[z19,z10,z560,z3,z4,z5])],[(0,[z761,z10,z2,z3,z4,z5]),(0,[z19,z30,z2,z1215,z4,z5])],[(0,[z19,z10,z2,z4,z5,z1216]),(0,[z6,z69,z30,z2,z4,z5]),(0,[z19,z10,z63,z233,z4,z5])],[(0,[z1217,z10,z2,z3,z4,z5]),(0,[z30,z2,z3,z4,z5,z409])],[(0,[z170,z10,z86,z3,z4,z5]),(0,[z10,z679,z3,z4,z5,z11]),(0,[z1218,z10,z2,z3,z4,z5]),(0,[z19,z30,z2,z1219,z4,z5]),(0,[z19,z94,z25,z3,z4,z5]),(0,[z19,z10,z539,z3,z555,z5])],[(0,[z48,z10,z162,z3,z4,z5]),(0,[z16,z394,z10,z2,z4,z5])],[(0,[z48,z188,z2,z3,z4,z5]),(0,[z19,z30,z31,z4,z169,z5])],[(0,[z19,z10,z2,z3,z4,z5]),(0,[z19,z371,z2,z25,z4,z5]),(0,[z19,z293,z2,z3,z4,z5]),(0,[z19,z86,z3,z4,z5,z359]),(0,[z19,z2,z3,z4,z5,z1220])],[(0,[z48,z10,z1221,z3,z4,z5]),(0,[z19,z10,z2,z4,z98,z155]),(0,[z1222,z10,z2,z3,z4,z5]),(0,[z152,z19,z10,z4,z5,z290])],[(0,[z502,z6,z10,z31,z4,z5]),(0,[z6,z230,z10,z2,z4,z5]),(0,[z1223,z10,z2,z3,z4,z11]),(0,[z10,z3,z4,z65,z5,z11]),(0,[z19,z10,z2,z3,z4,z774])],[(0,[z1224,z10,z2,z3,z4,z5]),(0,[z62,z30,z2,z3,z4,z5]),(0,[z19,z30,z2,z5,z68,z198]),(0,[z10,z291,z86,z3,z4,z5]),(0,[z19,z1225,z2,z3,z4,z5]),(0,[z19,z286,z2,z3,z4,z336])],[(0,[z6,z10,z31,z980,z4,z5]),(0,[z8,z2,z1226,z3,z4,z5]),(0,[z48,z207,z2,z3,z4,z208]),(0,[z19,z10,z3,z4,z99,z5]),(0,[z19,z211,z3,z4,z65,z5]),(0,[z61,z19,z10,z3,z5,z284]),(0,[z92,z152,z19,z10,z3,z4])],[(0,[z19,z30,z2,z4,z5,z754]),(0,[z19,z10,z3,z4,z1227,z5]),(0,[z19,z10,z2,z1228,z4,z5])],[(0,[z6,z10,z432,z2,z4,z5])],[(0,[z30,z2,z3,z4,z5,z91]),(0,[z10,z2,z3,z4,z149,z91]),(0,[z18,z2,z3,z17,z4,z5])],[(0,[z10,z2,z3,z4,z5,z1229]),(0,[z19,z79,z28,z3,z4,z5]),(0,[z10,z2,z3,z4,z5,z1230])],[(0,[z110,z2,z3,z17,z4,z5])],[],[],[(1,[z10,z31,z175,z4,z5]),(0,[z1156,z10,z453,z2,z4,z5]),(0,[z887,z19,z10,z31,z4,z5]),(0,[z108,z33,z10,z2,z4,z5]),(0,[z19,z2,z3,z392,z169,z5])],[(0,[z8,z10,z275,z3,z4,z5]),(0,[z2,z3,z17,z4,z5,z159])],[(0,[z1231,z19,z10,z3,z4,z1124]),(0,[z10,z313,z545,z3,z121,z5]),(0,[z1232,z10,z2,z3,z4,z5])],[(0,[z19,z371,z10,z2,z4,z5]),(0,[z19,z33,z10,z300,z4,z5]),(0,[z10,z2,z3,z4,z1233,z5]),(1,[z108,z30,z2,z4,z5]),(0,[z19,z10,z432,z86,z4,z5])],[(0,[z30,z2,z13,z251,z4,z5]),(0,[z8,z141,z2,z3,z4,z5]),(0,[z19,z10,z268,z3,z4,z5]),(0,[z617,z19,z30,z2,z4,z5]),(0,[z19,z10,z31,z1234,z4,z5])],[(0,[z128,z10,z2,z3,z4,z5]),(0,[z19,z10,z1235,z3,z4,z5]),(0,[z19,z10,z1236,z3,z4,z5])],[(0,[z67,z19,z314,z3,z4,z5]),(0,[z69,z10,z311,z2,z4,z5]),(0,[z338,z30,z10,z2,z4,z5]),(0,[z898,z19,z10,z3,z4,z5]),(0,[z1237,z16,z10,z2,z4,z5])],[(0,[z6,z1057,z2,z3,z4,z5]),(0,[z97,z6,z10,z31,z4,z5]),(0,[z19,z2,z4,z5,z159,z163])],[(0,[z6,z10,z2,z194,z4,z5]),(0,[z1238,z10,z2,z3,z4,z5]),(0,[z575,z10,z3,z4,z5,z14])],[(0,[z957,z19,z134,z2,z4,z5]),(0,[z6,z79,z10,z31,z4,z5]),(0,[z1239,z10,z2,z3,z17,z5]),(0,[z10,z31,z82,z4,z5,z11]),(0,[z19,z10,z2,z3,z5,z1240]),(0,[z92,z328,z10,z2,z3,z93])],[(0,[z1241,z10,z2,z3,z4,z5]),(0,[z10,z849,z2,z4,z5,z11]),(0,[z580,z30,z2,z3,z4,z5]),(0,[z19,z10,z31,z4,z5,z163]),(0,[z92,z19,z10,z2,z3,z93])],[(0,[z8,z10,z86,z3,z17,z5]),(0,[z30,z1204,z2,z3,z4,z5]),(0,[z80,z19,z10,z31,z4,z5]),(0,[z19,z2,z25,z3,z5,z68]),(0,[z19,z211,z2,z3,z4,z179])]],
   [[(0,[z19,z10,z631,z3,z4,z5]),(0,[z19,z30,z2,z1099,z4,z5]),(0,[z19,z79,z258,z3,z4,z5])],[(0,[z19,z218,z63,z2,z4,z5]),(0,[z10,z2,z262,z4,z5,z198])],[(0,[z18,z2,z3,z4,z5,z11]),(0,[z19,z2,z3,z4,z1242,z5]),(0,[z2,z25,z3,z4,z5,z452]),(0,[z346,z10,z96,z3,z4,z5])],[(0,[z6,z10,z15,z3,z4,z5]),(0,[z10,z2,z3,z1243,z4,z5])],[(0,[z110,z2,z3,z4,z5,z11]),(0,[z315,z30,z10,z2,z4,z5]),(0,[z6,z10,z2,z4,z98,z5]),(0,[z30,z2,z25,z17,z4,z5]),(0,[z19,z2,z3,z1099,z169,z5]),(0,[z19,z10,z3,z4,z1244,z5])],[(0,[z267,z2,z3,z17,z4,z5]),(0,[z9,z2,z13,z3,z4,z5]),(0,[z8,z10,z31,z3,z4,z5]),(0,[z48,z287,z2,z3,z4,z5]),(0,[z48,z47,z235,z3,z4,z5]),(0,[z19,z28,z3,z4,z1245,z5]),(0,[z19,z207,z2,z144,z4,z208]),(0,[z19,z10,z103,z4,z104,z644])],[(0,[z52,z10,z2,z3,z4,z5]),(0,[z19,z36,z3,z121,z4,z5])],[],[(1,[z6,z230,z2,z4,z5]),(0,[z19,z10,z1221,z3,z4,z5]),(0,[z10,z2,z3,z4,z271,z155]),(0,[z19,z10,z2,z4,z5,z1246]),(0,[z10,z31,z3,z158,z4,z5]),(0,[z10,z2,z3,z4,z5,z1247]),(0,[z875,z10,z2,z3,z4,z5]),(0,[z19,z10,z757,z194,z4,z5])],[(0,[z48,z10,z2,z3,z4,z1248]),(0,[z286,z2,z13,z3,z4,z5]),(0,[z30,z86,z3,z17,z4,z5]),(0,[z18,z2,z3,z4,z5,z165])],[(0,[z19,z10,z2,z3,z5,z1249]),(0,[z10,z2,z1186,z3,z4,z5]),(0,[z10,z31,z86,z17,z4,z5]),(0,[z112,z19,z10,z31,z555,z5])],[(0,[z10,z31,z13,z103,z4,z5]),(0,[z8,z1250,z2,z3,z4,z5]),(0,[z8,z2,z3,z4,z5,z265]),(0,[z135,z48,z10,z2,z3,z4]),(0,[z19,z10,z332,z4,z5,z198])],[(0,[z10,z2,z1251,z3,z4,z5]),(0,[z19,z33,z2,z4,z5,z359]),(0,[z61,z19,z10,z86,z3,z5]),(0,[z19,z10,z2,z193,z1252,z5])],[(0,[z19,z1253,z2,z3,z4,z5])],[(0,[z302,z570,z308,z3,z4,z5]),(0,[z10,z31,z3,z4,z5,z11]),(0,[z581,z2,z25,z3,z4,z5])],[(0,[z10,z2,z3,z4,z5,z1254]),(0,[z6,z30,z2,z182,z4,z5]),(0,[z1255,z19,z10,z2,z3,z4]),(1,[z19,z30,z94,z4,z5]),(0,[z19,z1194,z2,z3,z4,z5]),(0,[z171,z19,z10,z3,z172,z5]),(0,[z19,z2,z1256,z3,z4,z5]),(0,[z112,z19,z10,z2,z1257,z5]),(0,[z19,z2,z3,z4,z5,z1258])],[(0,[z48,z10,z325,z3,z4,z5]),(0,[z171,z19,z10,z3,z1123,z5]),(0,[z19,z178,z28,z2,z4,z5]),(0,[z19,z10,z2,z1259,z4,z5]),(0,[z1260,z10,z2,z3,z4,z5])],[(0,[z302,z10,z134,z308,z4,z5]),(0,[z19,z30,z2,z413,z4,z5]),(0,[z126,z10,z86,z3,z4,z5]),(0,[z10,z2,z1261,z17,z4,z5]),(0,[z10,z2,z3,z4,z5,z1262]),(0,[z19,z2,z25,z4,z1063,z5]),(0,[z1263,z10,z2,z3,z4,z5]),(0,[z399,z10,z86,z3,z4,z5])],[(0,[z67,z53,z10,z2,z4,z5]),(0,[z6,z110,z2,z3,z4,z5]),(0,[z9,z2,z3,z4,z5,z147]),(0,[z19,z353,z40,z3,z4,z5])],[(0,[z6,z10,z2,z501,z4,z5]),(0,[z1264,z2,z3,z4,z1265,z5]),(0,[z10,z1266,z2,z3,z4,z5]),(0,[z19,z10,z31,z103,z4,z104]),(0,[z19,z10,z2,z1267,z4,z5]),(0,[z92,z16,z19,z10,z2,z5])],[(0,[z30,z63,z2,z13,z4,z5]),(0,[z48,z10,z332,z3,z4,z5]),(0,[z19,z10,z2,z4,z5,z1268]),(0,[z19,z2,z3,z4,z5,z1269]),(0,[z1270,z10,z2,z3,z4,z5])],[(0,[z50,z10,z2,z3,z4,z5]),(0,[z10,z2,z3,z4,z5,z1271]),(0,[z6,z10,z294,z3,z4,z5]),(0,[z10,z13,z3,z4,z5,z284]),(0,[z8,z10,z1272,z3,z4,z5]),(0,[z1273,z10,z2,z3,z4,z409]),(0,[z48,z10,z86,z3,z4,z5]),(0,[z171,z10,z3,z172,z5,z11]),(0,[z10,z2,z3,z1274,z4,z5]),(0,[z19,z25,z3,z4,z5,z644]),(0,[z526,z19,z117,z2,z4,z5]),(0,[z10,z31,z3,z4,z5,z165]),(0,[z19,z10,z313,z3,z555,z5]),(0,[z1275,z10,z2,z3,z4,z5])],[(0,[z30,z2,z3,z17,z4,z5]),(0,[z48,z10,z2,z3,z4,z1276]),(0,[z10,z2,z3,z4,z5,z1277]),(0,[z10,z1278,z2,z3,z4,z5]),(0,[z19,z86,z1143,z3,z4,z5])],[(0,[z6,z117,z10,z2,z4,z5]),(0,[z30,z2,z25,z4,z5,z11]),(0,[z1279,z10,z2,z3,z4,z5]),(0,[z19,z30,z2,z103,z4,z32]),(1,[z19,z141,z31,z4,z5])],[(0,[z2,z25,z13,z3,z4,z5]),(0,[z6,z30,z10,z31,z4,z5]),(0,[z267,z2,z3,z4,z5,z11]),(0,[z135,z19,z10,z31,z3,z4])],[(0,[z69,z19,z1280,z2,z4,z5]),(0,[z211,z2,z3,z17,z4,z5]),(0,[z48,z10,z2,z3,z4,z149]),(0,[z19,z453,z423,z2,z4,z5]),(0,[z62,z2,z25,z3,z4,z5]),(0,[z171,z10,z3,z146,z172,z5])],[(0,[z19,z453,z2,z25,z4,z5]),(0,[z19,z10,z31,z3,z4,z336]),(0,[z19,z1281,z2,z3,z4,z5])],[(0,[z6,z30,z2,z4,z924,z5]),(0,[z6,z310,z10,z2,z4,z5]),(0,[z1282,z10,z2,z3,z4,z5]),(0,[z245,z19,z30,z3,z4,z192]),(0,[z19,z2,z3,z4,z1283,z5])],[(0,[z8,z10,z560,z3,z4,z5]),(0,[z10,z1284,z3,z4,z5,z1285]),(0,[z1286,z10,z2,z3,z4,z5]),(0,[z285,z19,z2,z3,z114,z4]),(0,[z10,z63,z311,z86,z4,z5])],[(0,[z166,z10,z2,z3,z4,z5]),(0,[z6,z6,z10,z31,z4,z5]),(0,[z2,z13,z3,z4,z58,z5]),(0,[z8,z10,z31,z82,z4,z5]),(0,[z10,z31,z86,z4,z5,z11]),(0,[z19,z57,z2,z4,z5,z163])],[(0,[z19,z10,z31,z895,z4,z5]),(0,[z10,z31,z3,z4,z271,z5]),(0,[z19,z3,z4,z65,z296,z5])],[(0,[z170,z10,z2,z3,z4,z5]),(0,[z2,z13,z3,z4,z5,z7]),(0,[z10,z3,z4,z5,z11,z173]),(0,[z10,z2,z1287,z3,z4,z5])]],
   [[(0,[z33,z1288,z10,z2,z4,z5]),(0,[z10,z2,z3,z236,z4,z5]),(0,[z2,z25,z3,z4,z5,z435]),(0,[z19,z117,z10,z86,z4,z5]),(0,[z19,z10,z31,z1289,z4,z5]),(0,[z19,z2,z238,z3,z4,z5])],[(1,[z302,z110,z3,z4,z5]),(0,[z1290,z10,z2,z3,z4,z5]),(0,[z8,z33,z10,z31,z4,z5]),(0,[z8,z34,z2,z3,z4,z5]),(0,[z10,z1291,z3,z17,z4,z5]),(1,[z617,z30,z2,z4,z5]),(0,[z19,z33,z10,z162,z4,z5]),(0,[z19,z10,z1292,z3,z4,z5]),(0,[z10,z2,z3,z4,z5,z1293])],[(0,[z835,z6,z30,z2,z4,z5]),(0,[z1294,z2,z25,z3,z4,z5])],[(0,[z19,z2,z1143,z3,z4,z5]),(0,[z6,z10,z2,z1295,z4,z5]),(0,[z19,z10,z2,z3,z4,z1296]),(0,[z61,z10,z2,z3,z5,z11]),(0,[z19,z30,z31,z4,z104,z5]),(0,[z30,z2,z3,z158,z4,z5]),(0,[z19,z2,z25,z4,z5,z1096])],[(0,[z61,z10,z2,z3,z17,z5]),(0,[z16,z48,z10,z2,z4,z5]),(0,[z10,z31,z3,z4,z5,z299])],[(0,[z19,z10,z453,z2,z4,z5]),(0,[z19,z30,z31,z63,z4,z5]),(0,[z19,z275,z25,z3,z4,z5]),(0,[z24,z117,z10,z2,z4,z5]),(0,[z90,z19,z10,z2,z194,z4])],[(1,[z67,z53,z2,z4,z5]),(0,[z19,z10,z1297,z3,z4,z5]),(0,[z19,z10,z300,z3,z4,z5]),(0,[z10,z106,z3,z4,z1298,z5]),(0,[z6,z10,z539,z31,z4,z5]),(0,[z10,z2,z4,z145,z5,z11]),(0,[z285,z48,z10,z2,z3,z4]),(0,[z444,z10,z86,z3,z4,z5])],[(0,[z19,z30,z1,z31,z4,z5]),(0,[z2,z13,z3,z802,z4,z5]),(0,[z10,z31,z262,z3,z4,z5]),(0,[z10,z2,z1299,z3,z4,z5]),(0,[z10,z2,z3,z4,z1300,z5]),(0,[z10,z2,z3,z4,z5,z255]),(0,[z19,z10,z2,z103,z194,z4])],[(0,[z30,z2,z3,z175,z4,z5]),(0,[z6,z187,z2,z3,z4,z5]),(0,[z10,z2,z1301,z3,z4,z5]),(0,[z85,z10,z2,z3,z1302,z5]),(0,[z19,z30,z1303,z2,z4,z5]),(0,[z745,z10,z2,z3,z4,z5])],[(0,[z30,z2,z3,z4,z5,z11]),(0,[z48,z10,z3,z4,z157,z5]),(0,[z19,z30,z31,z2,z4,z5]),(0,[z19,z30,z31,z4,z172,z5]),(0,[z19,z30,z31,z116,z4,z5]),(0,[z19,z207,z2,z3,z4,z306]),(0,[z19,z31,z3,z4,z5,z1134]),(0,[z1304,z10,z2,z3,z4,z5]),(0,[z19,z10,z2,z3,z113,z5]),(0,[z64,z1082,z10,z2,z3,z4])],[(0,[z520,z6,z10,z2,z4,z5]),(0,[z19,z10,z719,z2,z4,z5]),(0,[z2,z3,z4,z5,z11,z159]),(0,[z19,z446,z10,z4,z98,z5])],[(0,[z10,z2,z426,z3,z4,z5]),(0,[z1305,z10,z2,z3,z4,z5]),(0,[z19,z721,z10,z3,z4,z5]),(0,[z19,z30,z86,z103,z4,z5]),(0,[z1306,z19,z10,z2,z3,z4]),(0,[z129,z10,z2,z4,z5,z163]),(0,[z19,z10,z3,z4,z1307,z5]),(0,[z112,z10,z2,z553,z330,z5]),(0,[z19,z809,z2,z3,z4,z5]),(0,[z1308,z10,z2,z3,z4,z5])],[(0,[z211,z2,z3,z4,z5,z11]),(0,[z19,z10,z3,z4,z5,z1309]),(0,[z1310,z10,z2,z3,z4,z5]),(0,[z580,z2,z25,z3,z4,z5]),(0,[z19,z141,z10,z31,z4,z5]),(0,[z19,z31,z3,z4,z5,z159]),(0,[z10,z86,z3,z4,z553,z5])],[(0,[z710,z6,z10,z31,z4,z5]),(0,[z187,z2,z3,z17,z4,z5]),(0,[z1311,z10,z1312,z3,z4,z5]),(0,[z10,z2,z3,z1313,z4,z5])],[(0,[z8,z10,z2,z3,z175,z5]),(0,[z10,z2,z3,z347,z402,z11]),(0,[z10,z2,z3,z1314,z4,z5]),(0,[z19,z10,z86,z144,z4,z5]),(0,[z19,z2,z1315,z3,z4,z5])],[(0,[z19,z30,z2,z608,z4,z5]),(0,[z1316,z10,z3,z4,z1298,z5])],[(0,[z6,z10,z2,z652,z4,z5]),(0,[z10,z300,z3,z17,z4,z5]),(0,[z19,z10,z31,z70,z4,z5]),(0,[z30,z2,z3,z4,z5,z165]),(0,[z19,z10,z3,z4,z157,z155]),(0,[z401,z10,z86,z3,z4,z5])],[(0,[z6,z2,z3,z4,z5,z159]),(0,[z10,z3,z17,z4,z157,z5]),(0,[z10,z2,z3,z4,z1317,z5]),(0,[z16,z19,z10,z31,z4,z5]),(0,[z237,z10,z2,z3,z4,z5])],[(0,[z90,z6,z30,z2,z4,z5]),(0,[z1318,z10,z3,z4,z5,z11]),(0,[z19,z268,z25,z3,z4,z5]),(0,[z189,z211,z2,z3,z4,z5])],[(0,[z19,z1319,z2,z3,z4,z5]),(0,[z285,z19,z10,z31,z3,z4])],[(0,[z19,z10,z1320,z3,z4,z5]),(0,[z61,z19,z30,z10,z2,z5]),(0,[z10,z2,z1321,z3,z4,z5]),(0,[z19,z10,z31,z4,z5,z1322])],[(0,[z10,z292,z2,z13,z4,z5]),(0,[z8,z10,z94,z3,z4,z5]),(0,[z19,z10,z735,z3,z4,z5]),(0,[z19,z10,z2,z1323,z4,z5]),(0,[z711,z245,z19,z10,z3,z4]),(0,[z61,z90,z19,z10,z2,z5])],[(0,[z6,z10,z2,z138,z4,z5]),(0,[z1324,z19,z10,z2,z3,z4])],[(0,[z1325,z10,z2,z3,z4,z5]),(0,[z10,z643,z3,z17,z4,z5]),(0,[z0,z2,z1175,z3,z4,z5]),(0,[z10,z137,z2,z13,z4,z5]),(0,[z1326,z10,z2,z3,z4,z5]),(0,[z92,z112,z19,z30,z2,z5]),(0,[z19,z30,z2,z251,z4,z5]),(0,[z19,z2,z25,z3,z4,z920]),(0,[z1327,z10,z2,z3,z4,z5]),(0,[z10,z2,z103,z4,z104,z147])],[(0,[z19,z30,z2,z1328,z4,z5]),(0,[z19,z30,z2,z1252,z4,z5]),(0,[z19,z10,z1329,z3,z4,z5]),(0,[z19,z1330,z10,z31,z4,z5]),(0,[z10,z31,z82,z4,z390,z5]),(0,[z171,z19,z10,z137,z4,z5])],[(0,[z19,z10,z1331,z3,z4,z5]),(0,[z10,z2,z3,z4,z553,z5]),(0,[z10,z974,z3,z4,z5,z11]),(0,[z1332,z10,z2,z4,z5,z11]),(0,[z30,z2,z3,z236,z4,z5]),(0,[z10,z2,z3,z4,z1333,z5]),(0,[z61,z10,z2,z3,z5,z299])],[(0,[z6,z63,z423,z2,z4,z5]),(0,[z19,z10,z31,z4,z5,z290]),(0,[z10,z1334,z2,z3,z4,z5]),(0,[z480,z10,z86,z3,z4,z5])],[(0,[z6,z63,z2,z25,z4,z5]),(0,[z1335,z19,z10,z2,z3,z4]),(0,[z10,z2,z3,z1336,z4,z5]),(0,[z19,z606,z30,z31,z4,z5]),(0,[z10,z2,z3,z1337,z4,z5]),(0,[z1338,z19,z10,z31,z4,z5]),(0,[z1339,z10,z2,z3,z4,z5]),(0,[z10,z2,z1340,z3,z4,z5])],[(0,[z1078,z6,z30,z2,z4,z5]),(0,[z19,z10,z2,z571,z4,z5]),(0,[z97,z2,z3,z271,z169,z5]),(0,[z19,z10,z31,z4,z5,z1172]),(0,[z19,z10,z1076,z41,z4,z5])],[(0,[z19,z267,z2,z3,z4,z5]),(0,[z6,z2,z25,z182,z4,z5]),(0,[z19,z207,z353,z2,z3,z4])],[(0,[z19,z1318,z10,z3,z4,z5]),(0,[z1341,z10,z2,z3,z4,z5]),(0,[z30,z291,z2,z3,z4,z5]),(0,[z171,z19,z10,z137,z172,z5]),(0,[z171,z19,z10,z3,z336,z172])],[(0,[z67,z2,z1175,z3,z4,z5]),(0,[z6,z30,z2,z347,z4,z5])]],
   [[(0,[z8,z10,z162,z3,z4,z5]),(0,[z187,z2,z3,z4,z5,z11]),(0,[z10,z2,z3,z1342,z4,z5])],[(0,[z6,z10,z74,z3,z4,z5]),(0,[z8,z188,z2,z3,z4,z5]),(0,[z10,z3,z17,z4,z430,z5]),(0,[z1343,z10,z2,z3,z4,z5]),(0,[z19,z2,z3,z4,z1344,z5])],[(0,[z6,z10,z2,z185,z4,z5]),(0,[z6,z30,z2,z13,z4,z5]),(0,[z6,z10,z2,z1075,z4,z5]),(0,[z30,z2,z262,z3,z4,z5]),(1,[z19,z47,z178,z4,z5]),(0,[z19,z15,z3,z4,z5,z248]),(0,[z19,z31,z3,z4,z296,z5]),(0,[z19,z286,z137,z2,z4,z5]),(0,[z19,z10,z3,z4,z5,z1345])],[(0,[z302,z10,z771,z3,z4,z5]),(0,[z6,z10,z275,z3,z4,z5]),(0,[z69,z48,z30,z2,z4,z5]),(0,[z1346,z2,z3,z17,z4,z5]),(0,[z19,z10,z2,z4,z1347,z5])],[(0,[z10,z2,z1348,z3,z4,z5])],[(0,[z570,z2,z13,z3,z4,z5]),(0,[z10,z307,z771,z3,z4,z5]),(0,[z61,z19,z30,z2,z3,z5]),(0,[z19,z1349,z10,z3,z4,z5]),(0,[z10,z2,z3,z1350,z4,z5]),(0,[z245,z19,z10,z40,z3,z4]),(0,[z10,z2,z3,z5,z299,z68]),(0,[z253,z10,z3,z4,z5,z644])],[(0,[z6,z141,z2,z3,z4,z5]),(0,[z8,z207,z2,z3,z4,z208]),(0,[z188,z2,z3,z17,z4,z5]),(0,[z48,z30,z2,z103,z4,z5])],[(0,[z19,z30,z268,z251,z4,z5]),(0,[z61,z19,z10,z31,z4,z5])],[(0,[z19,z314,z53,z10,z4,z5]),(0,[z92,z6,z30,z2,z4,z5]),(0,[z1351,z10,z2,z3,z4,z5])],[(0,[z19,z1352,z2,z3,z4,z5]),(0,[z1353,z10,z2,z3,z4,z5]),(0,[z48,z10,z2,z144,z4,z5]),(0,[z10,z31,z3,z4,z390,z5]),(0,[z19,z2,z3,z4,z1354,z5]),(0,[z19,z1355,z2,z3,z4,z5])],[(0,[z19,z10,z1356,z2,z4,z5]),(0,[z2,z272,z3,z4,z5,z11]),(0,[z10,z643,z3,z4,z5,z11]),(0,[z19,z1357,z2,z3,z4,z5]),(0,[z62,z30,z10,z2,z4,z5]),(0,[z10,z2,z1358,z3,z4,z5])],[(0,[z19,z10,z1359,z3,z4,z5]),(0,[z10,z63,z86,z17,z4,z5]),(0,[z112,z48,z10,z31,z4,z5]),(0,[z61,z19,z10,z162,z3,z5])],[(0,[z2,z25,z3,z586,z4,z5]),(0,[z551,z10,z2,z3,z4,z5])],[(1,[z30,z31,z13,z4,z5]),(0,[z446,z10,z3,z17,z4,z5]),(0,[z10,z2,z3,z17,z4,z336]),(0,[z19,z30,z31,z4,z149,z5]),(0,[z19,z30,z31,z4,z5,z192]),(0,[z575,z2,z25,z3,z4,z5])],[(0,[z19,z305,z30,z31,z4,z5]),(0,[z10,z2,z1360,z3,z4,z5])],[(0,[z371,z574,z10,z2,z4,z5]),(0,[z6,z10,z31,z86,z4,z5])],[(0,[z1361,z19,z10,z31,z4,z5]),(0,[z10,z294,z13,z3,z4,z5]),(0,[z69,z19,z30,z31,z4,z5])],[(0,[z10,z2,z545,z3,z4,z5]),(0,[z69,z10,z31,z17,z4,z5]),(0,[z19,z30,z31,z82,z4,z5]),(0,[z90,z10,z2,z4,z299,z198]),(0,[z10,z2,z3,z1362,z4,z5])],[(0,[z50,z10,z453,z2,z4,z5]),(0,[z2,z25,z3,z4,z553,z5]),(0,[z19,z10,z1363,z3,z4,z5]),(0,[z19,z10,z31,z1140,z4,z5]),(0,[z19,z286,z2,z4,z145,z5])],[(0,[z19,z10,z2,z1261,z4,z5]),(0,[z6,z10,z31,z3,z4,z5]),(0,[z10,z86,z283,z3,z4,z5]),(0,[z340,z10,z2,z3,z4,z5]),(0,[z188,z2,z3,z158,z4,z5]),(0,[z62,z230,z2,z3,z4,z5]),(0,[z64,z19,z10,z74,z3,z4])],[(0,[z546,z10,z980,z3,z4,z5]),(0,[z19,z1364,z2,z3,z4,z5])],[(0,[z19,z34,z10,z31,z4,z5]),(0,[z10,z2,z3,z4,z1365,z5])],[(0,[z6,z334,z10,z3,z4,z5]),(0,[z19,z570,z2,z3,z4,z5]),(0,[z19,z10,z2,z4,z5,z975]),(0,[z10,z31,z2,z175,z4,z5]),(0,[z19,z30,z63,z2,z4,z5]),(0,[z19,z10,z2,z3,z4,z155]),(0,[z64,z19,z10,z2,z4,z198])],[(0,[z69,z574,z10,z2,z4,z5]),(0,[z10,z2,z1366,z3,z4,z5]),(0,[z19,z10,z31,z1367,z4,z5]),(0,[z552,z2,z3,z802,z4,z5])],[(0,[z1288,z10,z2,z3,z4,z5]),(0,[z19,z10,z2,z1368,z4,z5]),(0,[z16,z19,z10,z2,z347,z4])],[(0,[z10,z2,z1369,z3,z4,z5]),(0,[z188,z2,z3,z4,z5,z11]),(0,[z19,z30,z94,z2,z4,z5]),(0,[z19,z30,z2,z4,z5,z814]),(0,[z10,z1370,z137,z2,z4,z5]),(0,[z19,z2,z3,z4,z732,z5]),(0,[z2,z3,z4,z5,z435,z159])],[(0,[z10,z134,z2,z17,z4,z5]),(0,[z10,z679,z13,z3,z4,z5]),(0,[z48,z10,z63,z86,z4,z5]),(0,[z90,z48,z10,z2,z4,z198]),(0,[z19,z30,z2,z4,z5,z362])],[(0,[z77,z19,z314,z3,z4,z5]),(0,[z19,z10,z31,z659,z4,z5])],[(0,[z33,z10,z2,z177,z4,z5]),(0,[z1371,z2,z3,z4,z5,z11]),(0,[z48,z2,z3,z4,z5,z359]),(0,[z288,z30,z2,z3,z4,z5]),(0,[z328,z353,z2,z3,z4,z5]),(0,[z19,z353,z2,z194,z4,z5])],[(0,[z117,z10,z2,z13,z4,z5]),(0,[z126,z10,z2,z765,z4,z5]),(0,[z19,z992,z2,z3,z4,z5])],[(0,[z19,z10,z1372,z2,z4,z5]),(0,[z8,z10,z2,z3,z1373,z5]),(0,[z597,z2,z3,z720,z4,z5]),(0,[z346,z10,z106,z3,z4,z5]),(0,[z1374,z10,z2,z3,z4,z5]),(0,[z10,z311,z86,z3,z4,z5])],[(0,[z48,z10,z2,z3,z4,z1375]),(0,[z1000,z19,z10,z2,z3,z5]),(0,[z19,z10,z2,z1376,z4,z5]),(0,[z8,z47,z235,z3,z4,z5]),(0,[z10,z2,z3,z1377,z4,z5])]],
   [[(0,[z127,z10,z2,z3,z4,z5]),(0,[z19,z10,z857,z3,z4,z5]),(0,[z10,z2,z283,z3,z4,z5]),(0,[z19,z10,z31,z4,z583,z5]),(0,[z19,z10,z3,z4,z5,z644])],[(0,[z24,z10,z31,z3,z4,z5])],[(1,[z10,z2,z354,z4,z5]),(0,[z338,z10,z63,z2,z4,z5])],[(0,[z1332,z19,z10,z2,z4,z5]),(0,[z1378,z10,z2,z3,z4,z5])],[(0,[z30,z2,z3,z4,z390,z5])],[(0,[z1379,z19,z10,z2,z3,z4]),(0,[z2,z3,z802,z17,z4,z5]),(0,[z19,z10,z2,z4,z1380,z5]),(0,[z1381,z10,z2,z3,z4,z5]),(0,[z19,z332,z3,z4,z5,z7]),(0,[z288,z10,z40,z3,z4,z5])],[(0,[z19,z10,z3,z4,z673,z5]),(0,[z77,z374,z2,z3,z4,z5]),(1,[z30,z2,z4,z5,z364]),(0,[z19,z2,z3,z4,z392,z5])],[(0,[z371,z10,z2,z17,z4,z5]),(0,[z245,z6,z10,z31,z4,z5]),(0,[z19,z1382,z2,z3,z4,z5]),(0,[z90,z19,z10,z31,z4,z198]),(0,[z19,z9,z2,z103,z4,z5])],[(0,[z6,z1383,z10,z3,z4,z5]),(0,[z19,z10,z3,z4,z1384,z5]),(0,[z230,z311,z2,z3,z4,z5]),(0,[z19,z10,z86,z4,z5,z163])],[(0,[z10,z2,z1385,z3,z4,z5]),(0,[z19,z95,z10,z31,z4,z5]),(0,[z84,z10,z31,z3,z4,z5])],[(0,[z6,z10,z560,z3,z4,z5]),(0,[z401,z10,z2,z3,z4,z5]),(1,[z48,z30,z31,z4,z5]),(0,[z10,z2,z3,z1386,z4,z5]),(0,[z1387,z10,z2,z3,z4,z5]),(0,[z19,z15,z25,z3,z4,z5])],[(0,[z6,z33,z10,z86,z4,z5]),(0,[z10,z1388,z2,z3,z4,z5]),(0,[z48,z10,z37,z3,z4,z38]),(0,[z10,z2,z3,z4,z1389,z5]),(0,[z19,z10,z86,z41,z4,z5]),(0,[z90,z19,z10,z2,z4,z1172])],[(0,[z315,z10,z63,z2,z4,z5]),(0,[z152,z19,z25,z3,z4,z5]),(0,[z1390,z10,z2,z3,z4,z5]),(0,[z19,z10,z74,z3,z4,z179])],[(0,[z19,z314,z30,z3,z4,z5]),(0,[z10,z134,z2,z4,z5,z11]),(0,[z10,z2,z3,z4,z5,z1391]),(0,[z10,z2,z13,z4,z896,z5]),(0,[z19,z30,z82,z4,z59,z5])],[(0,[z597,z2,z1392,z3,z4,z5]),(0,[z8,z10,z332,z3,z4,z5]),(0,[z824,z19,z10,z31,z4,z5]),(0,[z108,z10,z31,z3,z4,z5]),(0,[z1393,z10,z2,z3,z4,z5]),(0,[z19,z2,z1394,z3,z4,z5])],[(0,[z67,z19,z30,z31,z4,z5]),(1,[z10,z323,z3,z4,z5]),(0,[z8,z10,z86,z3,z4,z5]),(0,[z19,z30,z15,z3,z4,z5]),(0,[z19,z10,z3,z4,z1395,z5]),(0,[z1396,z19,z10,z2,z3,z5]),(0,[z10,z2,z3,z4,z5,z1397]),(0,[z90,z19,z34,z2,z4,z198])],[(0,[z48,z53,z10,z2,z4,z5]),(0,[z10,z2,z1398,z3,z17,z5]),(0,[z30,z31,z2,z4,z5,z11]),(0,[z10,z2,z3,z4,z5,z1399]),(0,[z19,z30,z2,z4,z98,z5]),(0,[z127,z10,z268,z3,z4,z5]),(0,[z19,z2,z1400,z3,z4,z5])],[(0,[z6,z30,z2,z1027,z4,z5]),(0,[z1401,z10,z2,z3,z4,z5]),(0,[z328,z10,z40,z3,z4,z5]),(0,[z19,z10,z40,z194,z4,z5])],[(0,[z19,z10,z22,z3,z4,z5]),(0,[z19,z10,z679,z3,z4,z5]),(0,[z19,z74,z25,z3,z4,z5]),(0,[z64,z19,z2,z25,z3,z4]),(0,[z2,z3,z802,z158,z4,z5]),(0,[z19,z2,z3,z4,z296,z179]),(0,[z19,z10,z193,z82,z59,z5])],[(0,[z67,z314,z2,z3,z4,z5]),(0,[z338,z10,z2,z131,z4,z5]),(0,[z10,z2,z193,z82,z5,z11]),(0,[z19,z30,z2,z1402,z4,z5]),(0,[z1403,z10,z2,z3,z4,z5])],[(0,[z19,z10,z850,z3,z4,z5]),(0,[z10,z2,z193,z17,z82,z5]),(0,[z10,z2,z103,z17,z4,z104]),(0,[z19,z30,z2,z4,z531,z5]),(0,[z19,z446,z3,z114,z4,z5])],[(0,[z19,z30,z31,z4,z306,z5]),(0,[z10,z2,z3,z1404,z4,z5])],[(0,[z19,z10,z1405,z3,z4,z5]),(0,[z112,z6,z30,z2,z4,z5])],[(0,[z10,z2,z3,z4,z5,z1406]),(0,[z19,z10,z2,z3,z4,z637]),(0,[z19,z10,z313,z3,z1407,z5])],[(1,[z19,z30,z300,z4,z5]),(0,[z10,z2,z283,z82,z4,z5]),(0,[z2,z3,z802,z4,z5,z11]),(0,[z19,z10,z31,z1184,z4,z5]),(0,[z19,z2,z3,z4,z5,z1408])],[(0,[z6,z1409,z10,z2,z4,z5]),(0,[z110,z2,z13,z3,z4,z5]),(0,[z10,z31,z3,z4,z5,z493]),(0,[z19,z31,z3,z4,z5,z359])],[(0,[z371,z10,z2,z4,z5,z11]),(0,[z597,z229,z2,z3,z4,z5]),(0,[z19,z2,z3,z1410,z4,z5]),(0,[z64,z6,z10,z2,z3,z4]),(0,[z19,z10,z3,z4,z5,z799]),(0,[z10,z453,z2,z4,z5,z11]),(0,[z19,z30,z247,z31,z4,z5]),(0,[z206,z30,z2,z3,z4,z5])],[(0,[z261,z6,z2,z3,z4,z248]),(0,[z6,z10,z294,z182,z4,z5]),(0,[z19,z1411,z2,z3,z4,z5])],[(0,[z6,z30,z37,z2,z4,z5]),(0,[z10,z2,z3,z4,z1412,z5]),(0,[z19,z25,z3,z101,z4,z5]),(0,[z19,z10,z3,z4,z5,z1413]),(0,[z19,z1414,z2,z3,z4,z5]),(0,[z10,z2,z3,z4,z5,z1415]),(0,[z19,z10,z332,z103,z4,z104])],[(0,[z126,z8,z30,z2,z4,z5]),(0,[z10,z1416,z3,z17,z4,z5]),(0,[z112,z19,z30,z2,z4,z5]),(0,[z19,z10,z86,z103,z4,z104]),(0,[z90,z108,z10,z2,z4,z198])],[(0,[z19,z10,z2,z4,z1417,z5]),(0,[z19,z30,z3,z4,z59,z5]),(0,[z1020,z2,z25,z3,z4,z5]),(0,[z19,z10,z750,z3,z4,z5]),(1,[z19,z10,z2,z113,z5])],[(0,[z10,z2,z13,z144,z4,z5]),(0,[z10,z2,z3,z4,z1418,z5]),(0,[z1419,z10,z2,z3,z4,z5]),(0,[z10,z2,z3,z4,z5,z1420]),(0,[z315,z10,z2,z509,z4,z5]),(0,[z617,z30,z2,z3,z4,z5]),(0,[z19,z2,z4,z5,z265,z290])]],
   [[(0,[z6,z371,z10,z2,z4,z5]),(1,[z315,z30,z2,z4,z5]),(0,[z30,z10,z31,z17,z4,z5]),(0,[z10,z2,z41,z4,z5,z11]),(0,[z1421,z19,z30,z2,z4,z5]),(0,[z19,z10,z2,z1422,z4,z5]),(0,[z617,z10,z2,z193,z82,z5])],[(0,[z6,z10,z268,z3,z4,z5]),(0,[z10,z2,z3,z4,z155,z11]),(0,[z234,z30,z2,z3,z4,z5]),(0,[z19,z10,z31,z4,z145,z5]),(0,[z64,z19,z10,z2,z3,z4])],[(0,[z6,z10,z437,z2,z4,z5]),(0,[z8,z10,z383,z3,z4,z5]),(0,[z30,z2,z177,z17,z4,z5]),(0,[z48,z2,z3,z4,z544,z5]),(0,[z1423,z10,z2,z3,z4,z5]),(0,[z261,z19,z2,z3,z4,z248]),(0,[z19,z1424,z2,z3,z4,z5])],[(0,[z6,z10,z94,z3,z4,z5]),(0,[z8,z10,z3,z4,z157,z5]),(0,[z143,z10,z313,z2,z3,z5]),(0,[z2,z3,z4,z5,z11,z168]),(0,[z48,z10,z2,z4,z5,z163]),(0,[z822,z78,z10,z2,z4,z5]),(0,[z19,z10,z2,z1425,z4,z5]),(0,[z19,z10,z1426,z3,z4,z5]),(0,[z1427,z10,z2,z3,z4,z5])],[(0,[z19,z10,z86,z3,z4,z336]),(0,[z19,z10,z1428,z3,z4,z5])],[(0,[z19,z10,z643,z3,z4,z5]),(0,[z19,z30,z300,z2,z4,z5]),(0,[z19,z2,z3,z4,z1429,z5]),(0,[z10,z2,z3,z4,z5,z1430]),(0,[z19,z10,z1431,z3,z4,z5])],[(0,[z10,z2,z4,z98,z764,z5]),(0,[z19,z10,z37,z4,z38,z163])],[(0,[z10,z106,z3,z4,z5,z1285]),(0,[z423,z2,z3,z17,z4,z5]),(0,[z19,z30,z2,z220,z4,z5]),(0,[z19,z258,z3,z1432,z4,z5])],[(0,[z19,z218,z2,z3,z4,z5]),(0,[z19,z10,z2,z3,z4,z1433]),(0,[z30,z2,z3,z4,z5,z452]),(0,[z19,z10,z1434,z3,z4,z5]),(0,[z10,z2,z3,z1435,z4,z5]),(0,[z92,z288,z10,z2,z3,z93])],[(0,[z19,z371,z10,z86,z4,z5]),(0,[z1436,z10,z2,z3,z4,z5]),(0,[z19,z30,z31,z25,z4,z5]),(0,[z19,z30,z335,z2,z4,z5]),(0,[z92,z19,z10,z560,z3,z93])],[(0,[z112,z10,z31,z13,z4,z5]),(0,[z261,z19,z2,z3,z1437,z4]),(0,[z581,z10,z31,z3,z4,z5]),(0,[z108,z34,z2,z3,z4,z5])],[(0,[z10,z31,z3,z4,z5,z435])],[(0,[z10,z2,z1438,z3,z4,z5]),(0,[z19,z86,z3,z802,z4,z5]),(0,[z1439,z10,z2,z3,z4,z5]),(0,[z92,z10,z2,z3,z165,z93])],[(0,[z267,z2,z13,z3,z4,z5]),(0,[z19,z1440,z2,z3,z4,z5]),(0,[z48,z10,z186,z3,z4,z5]),(0,[z1043,z2,z25,z3,z4,z5]),(0,[z19,z10,z31,z4,z1063,z5]),(0,[z19,z10,z2,z82,z5,z1441])],[(0,[z19,z10,z88,z3,z4,z5]),(0,[z48,z10,z2,z3,z4,z844]),(0,[z10,z86,z3,z319,z4,z5]),(0,[z48,z10,z587,z3,z4,z5]),(0,[z50,z47,z10,z3,z4,z5]),(0,[z10,z679,z3,z586,z4,z5]),(0,[z19,z2,z3,z4,z1442,z5])],[(0,[z19,z213,z2,z3,z4,z5]),(0,[z1443,z10,z2,z3,z4,z5]),(0,[z19,z10,z31,z1219,z4,z5]),(0,[z19,z10,z4,z5,z482,z89]),(0,[z19,z10,z3,z4,z5,z1322]),(0,[z10,z2,z1444,z3,z4,z5])],[(0,[z97,z19,z117,z2,z169,z5]),(0,[z19,z10,z31,z4,z5,z284]),(0,[z10,z2,z3,z1445,z4,z5]),(0,[z92,z19,z10,z86,z3,z93]),(0,[z19,z211,z2,z103,z4,z5]),(0,[z1446,z10,z2,z3,z4,z5])],[(0,[z30,z86,z13,z3,z4,z5]),(0,[z10,z2,z3,z4,z1447,z5]),(0,[z48,z10,z3,z4,z5,z458]),(0,[z19,z10,z1448,z2,z4,z5]),(0,[z112,z189,z10,z2,z330,z5])],[(0,[z19,z10,z31,z559,z4,z5]),(0,[z19,z1449,z2,z3,z4,z5]),(0,[z10,z2,z3,z4,z5,z147]),(0,[z19,z10,z31,z1027,z4,z5]),(0,[z19,z1450,z2,z3,z4,z5])],[(0,[z30,z10,z31,z4,z5,z11]),(0,[z19,z2,z742,z3,z4,z5]),(0,[z19,z47,z3,z4,z5,z1451]),(0,[z19,z10,z86,z29,z4,z5]),(0,[z19,z10,z31,z186,z4,z5]),(0,[z19,z1452,z2,z3,z4,z5])],[(0,[z10,z2,z3,z4,z5,z1453]),(0,[z10,z94,z3,z17,z4,z5])],[(0,[z19,z314,z25,z3,z4,z5]),(0,[z302,z30,z308,z3,z4,z5]),(0,[z105,z1454,z10,z3,z4,z5]),(0,[z10,z2,z3,z1455,z4,z5]),(0,[z10,z2,z3,z4,z1456,z5]),(0,[z132,z2,z25,z3,z4,z11]),(0,[z19,z28,z3,z4,z5,z1457]),(0,[z19,z10,z31,z5,z68,z198])],[(0,[z19,z229,z2,z3,z4,z5]),(0,[z6,z139,z10,z31,z4,z5]),(0,[z10,z2,z3,z988,z320,z5]),(0,[z34,z2,z3,z17,z4,z5]),(0,[z601,z10,z86,z3,z4,z5])],[(0,[z19,z30,z2,z858,z4,z5]),(0,[z10,z2,z3,z4,z5,z1458]),(0,[z19,z446,z10,z3,z4,z5]),(0,[z10,z178,z2,z426,z4,z5]),(0,[z19,z30,z31,z4,z5,z198]),(0,[z617,z30,z2,z82,z4,z5]),(0,[z19,z30,z2,z4,z5,z89])],[(0,[z314,z10,z3,z4,z5,z11]),(0,[z10,z2,z3,z4,z11,z1459]),(0,[z10,z311,z2,z3,z4,z5]),(0,[z48,z10,z2,z103,z4,z104])],[(0,[z19,z30,z53,z2,z4,z5]),(0,[z10,z3,z17,z4,z5,z458]),(0,[z19,z2,z3,z4,z5,z814]),(0,[z19,z810,z25,z3,z4,z5])],[(0,[z135,z19,z10,z137,z2,z4]),(0,[z1460,z10,z2,z138,z4,z5]),(0,[z19,z1461,z2,z3,z4,z5])],[(0,[z48,z10,z134,z2,z4,z5]),(0,[z10,z2,z3,z319,z4,z5]),(0,[z10,z31,z13,z82,z4,z5]),(0,[z48,z10,z3,z4,z5,z14]),(0,[z10,z3,z4,z5,z165,z458])],[(0,[z338,z19,z10,z31,z4,z5]),(0,[z19,z2,z3,z4,z1462,z5]),(0,[z19,z10,z2,z3,z4,z179]),(0,[z19,z10,z2,z3,z4,z876])],[(0,[z19,z758,z10,z2,z4,z5]),(0,[z19,z187,z40,z3,z4,z5])],[(0,[z19,z10,z2,z3,z4,z1463]),(0,[z30,z2,z13,z3,z4,z5]),(0,[z30,z63,z2,z17,z4,z5]),(0,[z19,z2,z25,z4,z98,z5])],[(0,[z67,z229,z2,z3,z4,z5]),(0,[z19,z53,z10,z31,z4,z5]),(0,[z315,z6,z10,z31,z4,z5]),(0,[z10,z31,z116,z17,z4,z5]),(0,[z48,z10,z2,z3,z4,z336]),(0,[z19,z10,z2,z4,z5,z1464]),(0,[z10,z2,z3,z4,z1317,z155]),(0,[z19,z10,z31,z4,z5,z1096]),(0,[z189,z10,z74,z3,z4,z5])]],
   [[(0,[z8,z30,z2,z103,z4,z5]),(0,[z152,z10,z3,z17,z4,z5]),(0,[z48,z30,z31,z3,z4,z5]),(0,[z19,z25,z3,z4,z5,z284]),(0,[z10,z2,z3,z4,z1465,z5])],[(0,[z10,z106,z185,z3,z4,z5]),(0,[z326,z19,z30,z2,z4,z5]),(0,[z211,z2,z13,z3,z4,z5]),(0,[z10,z2,z3,z1466,z4,z5]),(0,[z19,z30,z2,z1467,z4,z5])],[(0,[z19,z31,z570,z3,z4,z5]),(0,[z1468,z10,z2,z3,z4,z5]),(0,[z19,z30,z2,z138,z4,z5]),(1,[z19,z30,z162,z4,z5]),(0,[z19,z10,z1469,z3,z4,z5])],[(0,[z19,z10,z3,z4,z1470,z5]),(0,[z8,z10,z2,z144,z4,z5]),(0,[z19,z10,z1471,z3,z4,z5]),(0,[z10,z3,z17,z4,z5,z14]),(0,[z143,z30,z2,z3,z4,z5]),(0,[z19,z10,z37,z3,z4,z379]),(0,[z19,z2,z1022,z194,z4,z5])],[(0,[z105,z53,z10,z2,z4,z5]),(0,[z1183,z19,z2,z3,z4,z5]),(0,[z19,z10,z31,z142,z4,z5]),(0,[z10,z2,z3,z4,z5,z1472]),(0,[z19,z10,z86,z193,z82,z5]),(0,[z19,z10,z86,z4,z5,z290])],[(0,[z97,z19,z2,z3,z155,z169]),(0,[z19,z10,z2,z41,z4,z5]),(0,[z10,z1473,z2,z3,z4,z5])],[(0,[z315,z19,z10,z31,z4,z5]),(0,[z30,z2,z3,z4,z5,z435]),(0,[z19,z33,z2,z4,z58,z5]),(0,[z19,z10,z2,z1474,z4,z5]),(0,[z19,z10,z1475,z4,z5,z89])],[(0,[z215,z10,z2,z3,z4,z5]),(0,[z112,z10,z2,z13,z330,z5]),(0,[z8,z152,z10,z3,z4,z5]),(0,[z10,z94,z3,z4,z5,z11]),(0,[z10,z2,z588,z144,z4,z5])],[(0,[z19,z134,z570,z2,z4,z5]),(0,[z92,z10,z2,z3,z17,z93]),(0,[z580,z10,z31,z3,z4,z5]),(0,[z19,z1476,z2,z3,z4,z5])],[(0,[z19,z30,z1280,z2,z4,z5]),(0,[z8,z10,z2,z3,z1302,z5]),(0,[z19,z47,z453,z235,z4,z5]),(0,[z1477,z10,z2,z3,z4,z5]),(0,[z19,z10,z3,z4,z5,z379]),(0,[z170,z112,z10,z2,z330,z5])],[(0,[z1237,z10,z2,z3,z4,z5]),(0,[z10,z3,z4,z5,z11,z524])],[(0,[z8,z30,z2,z3,z320,z5]),(0,[z10,z2,z3,z1478,z4,z5]),(0,[z19,z1349,z117,z10,z4,z5]),(0,[z19,z1479,z2,z3,z4,z5])],[(0,[z19,z2,z1480,z3,z4,z5]),(0,[z19,z2,z3,z4,z208,z1481])],[(0,[z6,z48,z10,z31,z4,z5]),(0,[z10,z162,z3,z17,z4,z5]),(0,[z19,z30,z74,z3,z4,z5]),(0,[z30,z574,z2,z3,z4,z5]),(0,[z617,z2,z25,z3,z4,z5]),(0,[z19,z36,z37,z3,z4,z5]),(0,[z19,z1482,z10,z3,z4,z5]),(0,[z19,z10,z2,z3,z5,z876])],[(0,[z67,z19,z53,z2,z4,z5]),(0,[z19,z30,z2,z185,z4,z5]),(0,[z6,z10,z453,z2,z4,z5]),(0,[z8,z10,z478,z2,z4,z5]),(0,[z19,z30,z2,z1075,z4,z5]),(0,[z19,z10,z31,z4,z5,z32]),(0,[z19,z2,z3,z4,z434,z248]),(0,[z10,z1483,z2,z3,z4,z5]),(0,[z10,z2,z193,z82,z390,z5])],[(0,[z6,z10,z300,z3,z4,z5]),(0,[z338,z10,z86,z3,z4,z5]),(0,[z1484,z10,z2,z3,z4,z5]),(0,[z10,z31,z426,z3,z4,z5]),(0,[z127,z30,z2,z251,z4,z5]),(0,[z234,z2,z25,z3,z4,z5]),(0,[z552,z10,z31,z116,z4,z5]),(0,[z552,z10,z31,z2,z4,z5]),(0,[z288,z10,z2,z194,z4,z5])],[(0,[z48,z10,z313,z3,z121,z5]),(0,[z19,z791,z10,z2,z4,z5]),(0,[z19,z313,z25,z3,z121,z5]),(0,[z19,z2,z3,z4,z5,z1485]),(0,[z1486,z10,z2,z3,z4,z5])],[(0,[z19,z10,z1487,z3,z4,z5]),(0,[z48,z10,z668,z3,z4,z5]),(0,[z10,z2,z1488,z3,z4,z5])],[(0,[z67,z1112,z2,z3,z4,z5]),(0,[z6,z30,z31,z2,z4,z5]),(0,[z48,z10,z181,z3,z4,z5]),(0,[z135,z10,z2,z3,z17,z4]),(0,[z19,z1346,z2,z3,z4,z5])],[(0,[z80,z6,z30,z2,z4,z5]),(0,[z152,z10,z3,z4,z5,z11]),(0,[z19,z353,z31,z3,z4,z5]),(0,[z19,z10,z3,z4,z38,z1124])],[(0,[z2,z25,z3,z319,z4,z5]),(0,[z8,z10,z63,z86,z4,z5]),(0,[z19,z965,z2,z3,z4,z5]),(0,[z10,z3,z4,z5,z452,z14])],[(0,[z187,z2,z13,z3,z4,z5])],[(0,[z10,z2,z3,z4,z5,z1489]),(0,[z8,z2,z3,z4,z5,z359]),(0,[z19,z606,z2,z3,z176,z5]),(0,[z394,z30,z2,z3,z4,z5]),(0,[z19,z10,z162,z3,z5,z68])],[(0,[z10,z2,z131,z4,z5,z497]),(0,[z19,z10,z453,z86,z4,z5]),(0,[z19,z2,z4,z145,z544,z5]),(0,[z19,z10,z1490,z3,z4,z5])],[(0,[z105,z77,z47,z3,z4,z5]),(0,[z10,z300,z13,z3,z4,z5]),(0,[z605,z2,z3,z17,z4,z5]),(0,[z33,z574,z2,z25,z4,z5])],[(0,[z315,z10,z86,z3,z4,z5]),(0,[z6,z10,z31,z182,z4,z5]),(0,[z10,z2,z13,z4,z5,z163]),(0,[z10,z2,z3,z4,z5,z1491]),(0,[z928,z19,z31,z3,z4,z5]),(0,[z19,z10,z3,z4,z379,z192])],[(0,[z1492,z10,z2,z3,z4,z5]),(0,[z152,z10,z3,z4,z5,z165])],[(0,[z19,z10,z31,z413,z4,z5]),(0,[z19,z30,z31,z86,z4,z5]),(0,[z19,z30,z86,z82,z4,z5]),(0,[z1493,z19,z10,z3,z4,z5]),(0,[z19,z10,z3,z4,z583,z5])],[(0,[z6,z331,z2,z3,z4,z5]),(0,[z10,z2,z481,z17,z4,z5]),(0,[z19,z10,z31,z537,z4,z5])],[(1,[z19,z218,z31,z4,z5]),(0,[z19,z1494,z10,z31,z4,z5]),(0,[z19,z2,z25,z1295,z4,z5]),(0,[z10,z31,z3,z4,z553,z5])],[(0,[z19,z2,z3,z4,z5,z1495]),(0,[z285,z19,z2,z3,z4,z248])],[(0,[z10,z292,z2,z17,z4,z5]),(0,[z19,z2,z1496,z3,z4,z5]),(0,[z10,z643,z13,z3,z4,z5]),(0,[z170,z10,z2,z177,z4,z5]),(0,[z1497,z10,z1498,z3,z4,z5]),(0,[z48,z10,z2,z4,z5,z290]),(1,[z19,z10,z233,z4,z5])]],
   [[(0,[z6,z30,z2,z251,z4,z5]),(0,[z10,z2,z17,z4,z404,z5]),(0,[z1499,z19,z10,z31,z4,z5]),(0,[z19,z10,z1500,z2,z4,z5])],[(0,[z10,z137,z2,z17,z4,z5]),(0,[z19,z423,z2,z3,z4,z5]),(0,[z19,z30,z679,z251,z4,z5]),(0,[z1306,z19,z10,z31,z3,z4]),(0,[z19,z9,z31,z3,z4,z5]),(0,[z19,z746,z86,z3,z4,z5])],[(0,[z19,z10,z2,z1501,z4,z5]),(0,[z48,z30,z2,z3,z4,z11]),(0,[z253,z30,z2,z3,z4,z5]),(0,[z97,z19,z2,z98,z169,z5])],[(0,[z19,z10,z31,z292,z4,z5]),(0,[z1352,z2,z3,z17,z4,z5]),(0,[z143,z139,z10,z2,z3,z5]),(0,[z48,z10,z697,z3,z4,z5])],[(0,[z480,z10,z2,z3,z4,z336])],[(0,[z6,z10,z31,z4,z924,z5]),(0,[z85,z2,z25,z3,z4,z5]),(0,[z8,z10,z37,z3,z4,z38]),(0,[z1502,z10,z2,z3,z4,z5]),(0,[z247,z28,z3,z17,z4,z5]),(0,[z19,z2,z25,z4,z5,z89])],[(0,[z19,z218,z300,z3,z4,z5]),(0,[z48,z10,z178,z2,z4,z5]),(0,[z19,z30,z2,z4,z5,z469]),(0,[z19,z141,z31,z2,z4,z5]),(0,[z733,z10,z2,z3,z4,z5]),(0,[z19,z2,z3,z4,z5,z1503]),(0,[z428,z10,z2,z4,z5,z290])],[(0,[z19,z10,z3,z101,z4,z5]),(0,[z19,z10,z2,z1504,z4,z5]),(0,[z135,z19,z10,z37,z3,z4])],[(0,[z6,z10,z2,z1505,z4,z5]),(0,[z8,z1440,z2,z3,z4,z5]),(0,[z19,z987,z10,z2,z4,z5]),(0,[z19,z10,z2,z3,z988,z5]),(0,[z78,z30,z2,z3,z4,z5]),(0,[z10,z1182,z178,z2,z4,z5]),(0,[z1133,z2,z25,z3,z4,z5]),(0,[z19,z2,z3,z4,z5,z1506])],[(0,[z10,z1507,z2,z3,z4,z5]),(0,[z19,z525,z10,z31,z4,z5])],[(0,[z8,z53,z10,z2,z4,z5]),(0,[z10,z96,z134,z2,z4,z5]),(0,[z1508,z10,z2,z3,z4,z5]),(0,[z19,z353,z560,z3,z4,z5])],[(0,[z1509,z10,z2,z3,z4,z5])],[(1,[z6,z10,z31,z4,z5]),(0,[z19,z10,z1510,z3,z4,z5]),(0,[z112,z10,z2,z3,z319,z5]),(0,[z1511,z10,z2,z3,z4,z5]),(0,[z10,z2,z3,z249,z4,z1512]),(0,[z19,z10,z1513,z3,z4,z5]),(0,[z19,z2,z4,z5,z290,z1220])],[(0,[z19,z213,z300,z3,z4,z5]),(0,[z48,z19,z30,z31,z4,z5]),(0,[z92,z19,z10,z2,z3,z1257])],[(0,[z188,z2,z13,z3,z4,z5]),(0,[z10,z2,z13,z103,z4,z104]),(0,[z10,z3,z4,z5,z11,z458]),(0,[z48,z10,z2,z3,z723,z5]),(0,[z10,z2,z3,z4,z5,z1514]),(0,[z127,z19,z30,z2,z4,z5]),(0,[z19,z10,z2,z193,z5,z35])],[(0,[z189,z10,z2,z3,z4,z5]),(0,[z90,z19,z30,z31,z4,z5]),(0,[z10,z31,z158,z116,z4,z5])],[(0,[z19,z1515,z10,z2,z4,z5]),(0,[z601,z10,z2,z3,z4,z5]),(0,[z19,z33,z275,z25,z4,z5]),(0,[z19,z2,z25,z138,z4,z5]),(0,[z19,z10,z2,z1516,z4,z5]),(0,[z92,z19,z10,z2,z41,z93])],[(0,[z19,z10,z1517,z3,z4,z5]),(0,[z69,z10,z2,z354,z4,z5]),(0,[z8,z548,z2,z3,z4,z5]),(0,[z338,z30,z2,z4,z5,z11]),(0,[z143,z2,z25,z3,z4,z5]),(0,[z10,z2,z3,z4,z5,z1518]),(0,[z19,z2,z3,z4,z5,z1519]),(0,[z19,z10,z1520,z3,z4,z5])],[(0,[z19,z30,z162,z4,z5,z198]),(0,[z30,z2,z3,z586,z4,z5]),(0,[z966,z10,z31,z3,z4,z5])],[(0,[z6,z30,z30,z2,z4,z5]),(0,[z135,z19,z30,z2,z3,z4]),(0,[z19,z1521,z2,z3,z4,z5]),(0,[z112,z64,z19,z10,z2,z4])],[(0,[z18,z6,z2,z3,z4,z5]),(0,[z10,z137,z2,z4,z5,z11]),(0,[z171,z19,z30,z31,z4,z5]),(0,[z30,z2,z586,z251,z4,z5]),(0,[z19,z30,z139,z31,z4,z5]),(0,[z2,z25,z881,z3,z4,z5]),(0,[z135,z19,z2,z3,z4,z544])],[(0,[z6,z30,z2,z308,z4,z5]),(0,[z6,z1288,z10,z2,z4,z5]),(0,[z1460,z10,z2,z3,z4,z5]),(0,[z446,z10,z13,z3,z4,z5]),(0,[z10,z2,z13,z3,z4,z336]),(0,[z19,z10,z3,z4,z1522,z5])],[(0,[z10,z2,z1523,z3,z4,z5]),(0,[z48,z30,z2,z82,z4,z5]),(0,[z219,z10,z2,z3,z4,z5]),(0,[z19,z1524,z10,z2,z4,z5])],[(1,[z30,z31,z17,z4,z5]),(0,[z10,z40,z3,z17,z4,z5]),(0,[z19,z2,z3,z1525,z4,z5]),(0,[z761,z30,z2,z3,z4,z5]),(0,[z19,z2,z3,z4,z926,z5])],[(0,[z6,z6,z30,z2,z4,z5]),(0,[z247,z28,z3,z4,z5,z11]),(0,[z10,z3,z4,z5,z11,z14]),(0,[z10,z2,z3,z4,z1526,z5]),(0,[z19,z139,z31,z3,z114,z5]),(0,[z19,z10,z4,z5,z1322,z198])],[(0,[z19,z10,z31,z608,z4,z5]),(0,[z1078,z19,z30,z31,z4,z5])],[(0,[z8,z10,z2,z562,z4,z5]),(0,[z112,z19,z30,z2,z81,z5]),(0,[z1527,z10,z2,z3,z4,z5])],[(0,[z19,z10,z2,z3,z4,z1528]),(0,[z10,z2,z3,z4,z988,z5]),(0,[z1529,z10,z2,z3,z4,z5]),(0,[z468,z30,z2,z3,z4,z5]),(0,[z18,z19,z2,z3,z4,z5]),(0,[z112,z19,z10,z2,z194,z5]),(0,[z288,z187,z2,z3,z4,z5]),(0,[z16,z19,z10,z2,z402,z5])],[(0,[z8,z10,z2,z3,z1530,z5]),(0,[z170,z10,z2,z3,z319,z5]),(0,[z8,z2,z3,z4,z544,z5]),(0,[z10,z2,z3,z4,z1531,z5]),(0,[z348,z10,z2,z3,z4,z5]),(0,[z19,z10,z2,z4,z5,z1532])],[(0,[z19,z30,z2,z3,z4,z5]),(0,[z1533,z10,z675,z3,z4,z5]),(0,[z8,z10,z2,z4,z5,z163]),(0,[z10,z2,z3,z4,z5,z1534]),(0,[z143,z10,z2,z3,z347,z5]),(0,[z10,z2,z3,z1535,z4,z5]),(0,[z19,z30,z31,z4,z402,z5]),(0,[z19,z1536,z10,z31,z4,z5])],[(0,[z416,z374,z2,z3,z4,z5]),(0,[z6,z30,z2,z175,z4,z5]),(0,[z617,z30,z10,z2,z4,z5]),(0,[z19,z10,z2,z3,z1537,z5]),(0,[z19,z10,z2,z193,z82,z5]),(0,[z10,z2,z3,z4,z1538,z5])],[(0,[z67,z302,z47,z3,z4,z5]),(0,[z6,z570,z2,z3,z4,z5]),(0,[z6,z10,z2,z3,z4,z155]),(0,[z6,z19,z30,z2,z4,z5]),(0,[z48,z86,z25,z3,z4,z5]),(0,[z1539,z10,z2,z3,z4,z5]),(0,[z61,z19,z10,z2,z103,z3])]],
   [[(0,[z19,z10,z31,z1178,z4,z5]),(0,[z10,z2,z131,z3,z4,z91]),(0,[z19,z33,z31,z25,z4,z5])],[(0,[z19,z891,z2,z3,z4,z5]),(0,[z19,z247,z1540,z3,z4,z5]),(0,[z10,z31,z13,z4,z5,z198]),(0,[z10,z268,z3,z17,z4,z5]),(0,[z10,z2,z3,z5,z11,z1249]),(0,[z1217,z10,z178,z2,z4,z5]),(0,[z19,z10,z31,z625,z4,z5]),(0,[z19,z2,z1541,z3,z4,z5])],[(0,[z10,z2,z3,z4,z5,z1542]),(0,[z97,z19,z15,z3,z4,z5]),(0,[z19,z10,z31,z1328,z4,z5]),(0,[z19,z10,z31,z1252,z4,z5]),(0,[z10,z94,z3,z4,z390,z5]),(0,[z10,z2,z3,z5,z68,z484])],[(0,[z10,z323,z308,z3,z4,z5]),(0,[z19,z36,z31,z3,z4,z5])],[(0,[z19,z1280,z2,z3,z4,z5]),(0,[z10,z31,z283,z3,z4,z5])],[(0,[z1543,z10,z2,z3,z4,z5]),(0,[z48,z10,z759,z2,z4,z5]),(0,[z19,z95,z28,z3,z4,z5]),(0,[z19,z10,z86,z3,z5,z68])],[(0,[z10,z2,z103,z3,z4,z364]),(0,[z19,z1032,z2,z3,z4,z5]),(0,[z19,z10,z2,z3,z903,z5]),(0,[z1544,z10,z2,z3,z4,z5])],[(0,[z19,z1545,z2,z3,z4,z5]),(0,[z6,z260,z30,z2,z4,z5]),(0,[z8,z10,z186,z3,z4,z5]),(0,[z117,z10,z2,z17,z4,z5]),(0,[z10,z275,z3,z4,z5,z11]),(0,[z19,z10,z1121,z3,z4,z5]),(1,[z127,z30,z2,z4,z5]),(0,[z10,z2,z3,z4,z5,z1546]),(0,[z10,z2,z3,z4,z1547,z5]),(0,[z19,z10,z2,z3,z4,z847]),(0,[z19,z10,z2,z1548,z4,z5]),(0,[z328,z187,z2,z3,z4,z5]),(0,[z19,z187,z2,z194,z4,z5])],[(0,[z6,z10,z31,z21,z4,z5]),(0,[z19,z30,z31,z37,z4,z5]),(0,[z19,z30,z2,z4,z1549,z5]),(0,[z1550,z10,z2,z3,z4,z5])],[(0,[z19,z47,z728,z3,z4,z5]),(0,[z338,z10,z2,z3,z4,z5]),(0,[z6,z10,z31,z347,z4,z5]),(0,[z6,z10,z3,z4,z5,z644]),(0,[z19,z31,z802,z116,z4,z5])],[(0,[z90,z10,z2,z3,z4,z364]),(0,[z6,z47,z10,z31,z4,z5]),(0,[z10,z2,z3,z1551,z4,z5]),(1,[z30,z31,z4,z5,z11]),(0,[z127,z10,z679,z3,z4,z5]),(0,[z1552,z10,z2,z3,z4,z5]),(0,[z1553,z10,z2,z3,z4,z5]),(0,[z19,z211,z31,z3,z4,z5]),(0,[z1554,z10,z2,z3,z4,z5])],[(0,[z8,z10,z3,z4,z5,z458]),(0,[z19,z10,z3,z4,z5,z284]),(0,[z19,z2,z3,z4,z1555,z5])],[(0,[z10,z2,z3,z17,z1556,z5]),(0,[z6,z10,z31,z13,z4,z5]),(0,[z10,z2,z3,z347,z4,z409]),(0,[z16,z19,z30,z2,z4,z5]),(0,[z19,z10,z3,z4,z1557,z5]),(0,[z19,z10,z1475,z3,z4,z5]),(0,[z1558,z10,z2,z3,z4,z5])],[(0,[z19,z30,z31,z193,z4,z5]),(0,[z19,z30,z268,z3,z4,z5]),(0,[z10,z2,z3,z4,z553,z179])],[(0,[z6,z30,z2,z103,z4,z5]),(0,[z2,z3,z17,z4,z544,z5]),(1,[z10,z2,z3,z4,z266]),(0,[z10,z2,z3,z1559,z4,z5]),(0,[z10,z2,z1560,z3,z4,z5]),(0,[z128,z30,z2,z3,z4,z5]),(0,[z285,z19,z30,z2,z3,z4]),(0,[z64,z19,z10,z2,z193,z3]),(0,[z152,z19,z3,z4,z5,z265])],[(0,[z6,z30,z2,z4,z208,z5]),(0,[z10,z1561,z2,z3,z4,z5]),(0,[z30,z2,z674,z3,z4,z5]),(0,[z1562,z10,z2,z3,z4,z5]),(0,[z19,z34,z31,z2,z4,z5])],[(0,[z10,z2,z3,z1563,z4,z5]),(0,[z48,z2,z25,z3,z4,z11]),(0,[z48,z10,z31,z103,z4,z5]),(0,[z48,z10,z3,z4,z65,z5]),(0,[z1564,z10,z2,z3,z4,z5]),(0,[z253,z2,z25,z3,z4,z5]),(0,[z19,z10,z2,z3,z122,z5])],[(0,[z546,z10,z308,z3,z4,z5]),(0,[z33,z10,z2,z175,z4,z5]),(0,[z6,z10,z2,z144,z4,z5]),(0,[z48,z10,z2,z3,z4,z1214]),(0,[z19,z2,z1565,z3,z4,z5]),(0,[z19,z2,z3,z4,z544,z336]),(0,[z19,z1566,z2,z3,z4,z5])],[(0,[z8,z10,z2,z103,z4,z104])],[(0,[z19,z30,z292,z2,z4,z5]),(0,[z315,z10,z2,z3,z4,z5]),(0,[z2,z13,z3,z4,z5,z159]),(0,[z19,z30,z86,z25,z4,z5]),(0,[z10,z2,z3,z4,z5,z1567])],[(0,[z19,z10,z63,z643,z4,z5]),(0,[z19,z30,z2,z4,z5,z1214]),(0,[z10,z268,z3,z4,z5,z11]),(0,[z48,z10,z2,z788,z4,z5]),(0,[z19,z10,z2,z3,z4,z1568]),(0,[z581,z10,z86,z3,z4,z5]),(0,[z112,z64,z19,z10,z2,z330])],[(0,[z887,z597,z2,z3,z4,z5]),(0,[z8,z10,z134,z2,z4,z5]),(0,[z10,z2,z13,z4,z5,z290]),(0,[z8,z10,z3,z4,z5,z14]),(0,[z19,z30,z1569,z2,z4,z5])],[(0,[z10,z31,z17,z82,z4,z5]),(0,[z10,z86,z177,z3,z4,z5]),(0,[z143,z10,z2,z3,z5,z93]),(0,[z48,z10,z137,z2,z4,z5]),(0,[z48,z2,z3,z4,z58,z5]),(0,[z78,z2,z25,z3,z4,z5]),(0,[z1338,z19,z30,z2,z4,z5]),(0,[z97,z19,z31,z3,z169,z5]),(0,[z19,z1570,z2,z3,z4,z5]),(0,[z19,z10,z507,z3,z4,z5])],[(0,[z19,z139,z2,z3,z1571,z5])],[(0,[z10,z3,z17,z4,z65,z5]),(0,[z48,z2,z3,z4,z5,z7]),(0,[z1572,z10,z2,z3,z4,z5])],[(0,[z8,z10,z2,z3,z4,z336]),(0,[z30,z2,z4,z5,z497,z11]),(0,[z48,z1573,z2,z3,z4,z5]),(0,[z19,z31,z25,z116,z4,z5])],[(0,[z8,z30,z31,z3,z4,z5]),(0,[z19,z30,z748,z2,z4,z5]),(0,[z112,z19,z10,z31,z715,z5]),(0,[z10,z2,z1574,z3,z4,z5])],[(0,[z8,z10,z2,z3,z1575,z5]),(0,[z6,z10,z679,z3,z4,z5]),(0,[z8,z10,z629,z3,z4,z5]),(0,[z112,z143,z10,z2,z3,z5])],[(0,[z77,z1196,z2,z3,z4,z5])],[(0,[z8,z10,z2,z1501,z4,z5]),(0,[z19,z33,z10,z625,z4,z5]),(0,[z19,z446,z117,z10,z4,z5]),(0,[z10,z2,z3,z4,z5,z842]),(0,[z19,z10,z74,z103,z4,z5])],[(0,[z135,z10,z2,z13,z3,z4]),(0,[z143,z10,z2,z3,z320,z5]),(0,[z50,z247,z10,z3,z4,z5]),(0,[z19,z851,z10,z3,z4,z5])],[(0,[z19,z10,z31,z175,z4,z5]),(0,[z10,z2,z3,z1576,z4,z5]),(0,[z10,z2,z3,z4,z5,z1577]),(0,[z19,z47,z178,z3,z4,z5]),(0,[z19,z10,z275,z103,z4,z5]),(0,[z575,z10,z15,z3,z4,z5]),(0,[z62,z10,z86,z3,z4,z5])]],
   [[(0,[z77,z229,z2,z3,z4,z5]),(0,[z48,z801,z10,z3,z4,z5]),(0,[z48,z2,z3,z802,z4,z5]),(0,[z2,z25,z3,z4,z956,z5]),(0,[z1578,z10,z2,z3,z4,z5])],[(0,[z67,z130,z2,z3,z4,z5]),(0,[z105,z19,z30,z31,z4,z5]),(0,[z19,z30,z86,z4,z5,z198])],[(0,[z10,z2,z3,z4,z5,z1579]),(0,[z61,z19,z30,z2,z4,z5]),(0,[z171,z19,z25,z3,z172,z5]),(0,[z19,z31,z82,z4,z58,z5])],[(0,[z1580,z19,z10,z2,z3,z4]),(0,[z10,z2,z177,z3,z4,z5]),(0,[z8,z647,z2,z3,z4,z5])],[(0,[z19,z708,z2,z3,z4,z5])],[(0,[z19,z30,z2,z1581,z4,z5]),(0,[z19,z446,z10,z3,z4,z155])],[(0,[z77,z597,z2,z3,z4,z5]),(0,[z6,z10,z2,z441,z4,z5]),(0,[z10,z2,z1582,z3,z4,z5]),(0,[z112,z48,z30,z2,z4,z5]),(0,[z48,z10,z2,z4,z145,z5]),(0,[z285,z10,z2,z3,z4,z271]),(0,[z288,z10,z31,z3,z4,z5])],[(0,[z6,z10,z2,z909,z4,z5]),(0,[z1583,z10,z2,z3,z4,z5]),(0,[z10,z86,z3,z4,z1584,z5])],[(0,[z6,z10,z2,z450,z4,z5]),(0,[z69,z2,z25,z13,z4,z5]),(0,[z30,z2,z251,z17,z4,z5]),(0,[z48,z819,z2,z3,z4,z5]),(0,[z48,z10,z817,z3,z4,z5]),(0,[z1585,z10,z2,z3,z4,z5])],[(0,[z10,z86,z131,z3,z4,z5]),(0,[z10,z2,z177,z1586,z4,z5])],[(0,[z8,z10,z313,z3,z121,z5]),(0,[z19,z10,z1416,z3,z4,z5]),(0,[z48,z30,z86,z3,z4,z5]),(0,[z64,z48,z10,z2,z3,z4]),(0,[z50,z30,z2,z3,z4,z5]),(0,[z1587,z10,z2,z3,z4,z5]),(0,[z575,z207,z2,z3,z4,z208]),(0,[z10,z2,z3,z4,z1588,z5])],[(0,[z19,z2,z25,z3,z4,z5]),(0,[z19,z10,z2,z3,z5,z295]),(0,[z6,z10,z31,z335,z4,z5]),(0,[z261,z48,z2,z3,z4,z248]),(0,[z19,z30,z2,z1234,z4,z5]),(0,[z19,z230,z86,z3,z4,z5]),(0,[z19,z10,z2,z1589,z4,z5]),(0,[z10,z2,z3,z4,z5,z1590])],[(0,[z1591,z10,z2,z3,z4,z5]),(0,[z8,z10,z181,z3,z4,z5]),(0,[z10,z2,z3,z17,z5,z1592]),(0,[z10,z2,z4,z5,z11,z456]),(0,[z1593,z212,z2,z3,z4,z5])],[(0,[z597,z2,z3,z4,z1265,z5]),(0,[z755,z2,z3,z17,z4,z5]),(0,[z10,z2,z3,z249,z4,z12]),(0,[z19,z10,z500,z3,z4,z5]),(0,[z10,z2,z3,z4,z1128,z5]),(0,[z245,z19,z10,z3,z4,z192]),(0,[z19,z10,z1594,z3,z4,z5]),(0,[z90,z401,z10,z2,z4,z198])],[(0,[z6,z10,z643,z3,z4,z5]),(0,[z48,z30,z2,z25,z4,z5]),(0,[z48,z30,z2,z3,z4,z149])],[(0,[z77,z19,z53,z2,z4,z5]),(0,[z423,z2,z13,z3,z4,z5]),(0,[z19,z47,z622,z3,z4,z5]),(0,[z19,z10,z31,z103,z4,z5]),(0,[z10,z2,z3,z4,z5,z1595])],[(0,[z10,z3,z4,z5,z284,z299])],[(0,[z6,z218,z2,z3,z4,z5]),(0,[z19,z15,z3,z114,z4,z5]),(0,[z19,z2,z3,z1596,z4,z5])],[(0,[z8,z10,z2,z3,z1597,z5]),(0,[z19,z1598,z10,z2,z4,z5]),(0,[z153,z130,z2,z3,z4,z5]),(0,[z135,z10,z2,z3,z4,z11]),(0,[z50,z10,z178,z2,z4,z5]),(0,[z166,z30,z2,z3,z4,z5]),(0,[z580,z10,z86,z3,z4,z5]),(0,[z10,z2,z3,z4,z5,z1599]),(0,[z10,z2,z3,z1600,z4,z5])],[(0,[z10,z2,z3,z4,z1601,z5]),(0,[z19,z31,z3,z4,z58,z5])],[(0,[z19,z371,z334,z10,z4,z5]),(0,[z170,z30,z2,z3,z4,z5]),(0,[z8,z10,z2,z3,z5,z1602]),(0,[z10,z2,z17,z4,z5,z163]),(0,[z10,z2,z1603,z3,z4,z5]),(0,[z19,z10,z3,z4,z1604,z192]),(0,[z61,z19,z33,z10,z2,z5]),(0,[z10,z2,z3,z4,z1584,z5])],[(0,[z10,z2,z4,z5,z352,z163])],[(0,[z10,z2,z3,z4,z5,z1605]),(0,[z552,z19,z10,z31,z4,z5]),(0,[z19,z10,z37,z138,z4,z5])],[(0,[z19,z1115,z2,z3,z4,z5]),(0,[z19,z2,z82,z4,z1549,z5]),(0,[z19,z10,z31,z103,z4,z362]),(0,[z64,z19,z10,z31,z3,z4]),(0,[z10,z545,z86,z3,z4,z5]),(0,[z10,z2,z3,z4,z5,z1606])],[(0,[z19,z1573,z2,z3,z4,z5]),(0,[z105,z10,z413,z3,z4,z5]),(0,[z19,z2,z3,z114,z5,z1607]),(0,[z64,z19,z2,z3,z4,z296]),(0,[z90,z19,z10,z2,z4,z595])],[(0,[z19,z1608,z2,z3,z4,z5]),(0,[z285,z10,z2,z13,z3,z4]),(0,[z8,z10,z2,z4,z5,z290]),(0,[z10,z15,z3,z17,z4,z5]),(0,[z1609,z10,z2,z3,z4,z5])],[(0,[z6,z244,z10,z31,z4,z5]),(0,[z10,z2,z3,z4,z5,z1610]),(0,[z1611,z10,z2,z3,z4,z5]),(0,[z19,z30,z453,z2,z4,z5]),(0,[z19,z10,z31,z4,z98,z5]),(0,[z19,z1612,z10,z3,z4,z5]),(0,[z19,z10,z2,z103,z4,z595])],[(0,[z19,z30,z300,z3,z4,z5]),(0,[z10,z2,z177,z82,z4,z5]),(0,[z30,z2,z251,z4,z5,z11]),(0,[z19,z1371,z2,z3,z4,z5]),(0,[z1613,z10,z2,z3,z4,z5]),(0,[z480,z10,z137,z2,z4,z5])],[(0,[z2,z25,z177,z3,z4,z5]),(0,[z48,z30,z2,z4,z5,z198]),(0,[z128,z2,z25,z3,z4,z5]),(0,[z19,z34,z63,z2,z4,z5])],[(0,[z69,z10,z2,z283,z4,z5]),(0,[z8,z69,z10,z31,z4,z5]),(0,[z10,z3,z4,z5,z11,z751]),(0,[z19,z10,z31,z1402,z4,z5]),(0,[z19,z31,z3,z802,z4,z5]),(0,[z19,z353,z86,z3,z4,z5]),(0,[z19,z10,z3,z537,z172,z5]),(1,[z61,z90,z19,z10,z2]),(0,[z288,z10,z560,z3,z4,z5])],[(0,[z302,z110,z2,z3,z4,z5]),(0,[z34,z2,z13,z3,z4,z5]),(0,[z10,z1614,z2,z3,z4,z5]),(0,[z135,z19,z10,z40,z3,z4]),(0,[z1615,z10,z2,z3,z4,z5]),(0,[z19,z1616,z2,z3,z4,z5]),(0,[z1387,z10,z2,z3,z4,z179])],[(0,[z19,z10,z1617,z2,z4,z5]),(0,[z6,z370,z10,z2,z4,z5]),(0,[z6,z10,z311,z2,z4,z5]),(0,[z19,z294,z272,z3,z4,z5]),(0,[z10,z31,z3,z319,z4,z5]),(0,[z19,z10,z2,z3,z5,z68])]],
   [[(0,[z6,z446,z10,z3,z4,z5]),(0,[z8,z10,z178,z2,z4,z5]),(0,[z19,z211,z2,z82,z4,z5])],[(0,[z19,z53,z10,z86,z4,z5]),(0,[z10,z74,z3,z17,z4,z5]),(0,[z1618,z10,z2,z3,z4,z5]),(0,[z1493,z19,z117,z10,z4,z5])],[(0,[z245,z6,z30,z2,z4,z5]),(0,[z10,z2,z3,z4,z1619,z5]),(0,[z1036,z16,z19,z2,z4,z5])],[(0,[z6,z10,z86,z182,z4,z5]),(0,[z2,z25,z3,z4,z5,z1004]),(0,[z1083,z19,z31,z3,z4,z5]),(0,[z19,z286,z3,z4,z5,z192])],[(0,[z19,z30,z2,z555,z4,z5]),(1,[z19,z2,z3,z4,z434]),(0,[z92,z19,z10,z3,z458,z93])],[(0,[z6,z10,z2,z3,z4,z179]),(0,[z6,z267,z10,z2,z4,z5]),(0,[z19,z30,z31,z182,z4,z5]),(0,[z19,z218,z643,z3,z4,z5]),(0,[z286,z2,z3,z4,z146,z5])],[(0,[z19,z10,z31,z495,z4,z5]),(0,[z19,z10,z1620,z3,z4,z5])],[(0,[z6,z30,z2,z4,z81,z5]),(0,[z8,z19,z30,z31,z4,z5]),(0,[z573,z19,z10,z3,z4,z5]),(0,[z19,z30,z2,z955,z4,z5]),(0,[z575,z10,z2,z4,z5,z89])],[(0,[z19,z684,z134,z2,z4,z5]),(0,[z152,z10,z13,z3,z4,z5]),(0,[z8,z724,z2,z3,z4,z5]),(0,[z10,z2,z3,z4,z270,z5]),(0,[z10,z2,z3,z1621,z4,z5]),(0,[z19,z2,z3,z4,z1549,z5]),(0,[z61,z19,z2,z25,z3,z5]),(0,[z19,z10,z37,z40,z3,z4])],[(0,[z10,z2,z3,z4,z5,z1622]),(0,[z48,z10,z892,z3,z4,z5]),(0,[z19,z398,z25,z3,z4,z5]),(0,[z19,z10,z3,z4,z5,z1623]),(0,[z617,z10,z31,z3,z4,z5]),(0,[z328,z10,z560,z3,z4,z5]),(0,[z19,z10,z560,z194,z4,z5])],[(0,[z302,z10,z1312,z3,z4,z5]),(0,[z6,z2,z3,z4,z544,z5]),(0,[z19,z9,z332,z3,z4,z5])],[(0,[z10,z2,z3,z4,z5,z364]),(0,[z6,z10,z2,z4,z5,z163]),(0,[z97,z285,z19,z2,z3,z4]),(0,[z19,z9,z86,z3,z4,z5]),(0,[z480,z10,z2,z4,z145,z5]),(0,[z19,z1624,z2,z3,z4,z5])],[(0,[z6,z30,z2,z4,z5,z248]),(0,[z19,z213,z643,z3,z4,z5]),(0,[z10,z15,z3,z4,z5,z11]),(0,[z19,z30,z423,z2,z4,z5])],[(0,[z6,z10,z31,z28,z4,z5]),(0,[z285,z10,z2,z3,z4,z11])],[(0,[z6,z10,z2,z41,z4,z5]),(0,[z10,z2,z3,z4,z1625,z11]),(0,[z1626,z10,z86,z3,z4,z5])],[(0,[z152,z6,z10,z3,z4,z5]),(0,[z10,z2,z3,z1627,z17,z5]),(0,[z2,z25,z131,z3,z4,z5]),(0,[z10,z13,z3,z4,z157,z5])],[(0,[z44,z1,z2,z3,z4,z5]),(0,[z61,z6,z10,z2,z3,z5]),(0,[z8,z30,z2,z82,z4,z5]),(0,[z328,z10,z2,z3,z4,z5]),(0,[z19,z63,z690,z2,z4,z5]),(0,[z19,z10,z2,z194,z4,z5])],[(0,[z19,z10,z3,z4,z5,z463]),(0,[z19,z2,z955,z144,z4,z5]),(0,[z10,z2,z3,z4,z1628,z5]),(0,[z112,z19,z2,z296,z330,z5]),(0,[z1060,z16,z19,z2,z4,z5])],[(0,[z315,z10,z2,z3,z4,z844]),(0,[z112,z8,z10,z2,z330,z5]),(0,[z19,z37,z25,z3,z4,z38])],[(0,[z19,z10,z1629,z3,z4,z5]),(0,[z10,z2,z13,z1184,z4,z5]),(0,[z575,z10,z86,z3,z4,z5])],[(0,[z19,z30,z2,z1505,z4,z5]),(0,[z10,z74,z3,z4,z5,z11]),(0,[z2,z25,z3,z4,z146,z5]),(0,[z19,z207,z2,z3,z4,z1630])],[(0,[z1631,z19,z30,z2,z4,z5]),(0,[z6,z10,z186,z3,z4,z5]),(0,[z48,z2,z272,z3,z4,z5]),(0,[z10,z162,z13,z3,z4,z5]),(0,[z10,z2,z3,z4,z1632,z5]),(0,[z97,z19,z2,z3,z392,z5]),(0,[z19,z2,z3,z4,z1633,z5]),(0,[z10,z2,z3,z4,z1634,z5])],[(0,[z171,z10,z3,z17,z172,z5]),(0,[z19,z10,z31,z4,z5,z527]),(0,[z19,z1635,z2,z3,z4,z5]),(0,[z90,z19,z10,z4,z284,z198])],[(0,[z10,z2,z1636,z3,z4,z5]),(0,[z19,z504,z2,z4,z145,z5]),(0,[z61,z19,z10,z2,z3,z5])],[(0,[z416,z19,z30,z2,z4,z5]),(0,[z6,z33,z10,z186,z4,z5]),(0,[z19,z181,z25,z3,z4,z5]),(0,[z532,z10,z2,z3,z5,z11]),(0,[z48,z353,z2,z3,z4,z5]),(0,[z50,z2,z25,z3,z4,z5]),(0,[z19,z10,z1637,z3,z4,z5]),(0,[z112,z19,z211,z2,z330,z5])],[(0,[z62,z10,z2,z3,z4,z5]),(0,[z6,z10,z3,z4,z5,z458]),(0,[z8,z86,z25,z3,z4,z5]),(0,[z1638,z10,z2,z3,z4,z5]),(0,[z19,z10,z31,z1295,z4,z5]),(0,[z30,z2,z3,z4,z806,z5]),(0,[z470,z19,z30,z2,z3,z4]),(0,[z10,z2,z3,z1639,z4,z5]),(0,[z19,z10,z137,z4,z5,z192])],[(0,[z19,z337,z2,z3,z4,z5]),(0,[z19,z10,z1157,z3,z4,z5]),(0,[z1640,z10,z2,z3,z4,z5])],[(0,[z19,z1641,z2,z3,z4,z5]),(0,[z143,z10,z2,z3,z5,z1642]),(0,[z19,z10,z1643,z3,z4,z5]),(0,[z1644,z10,z2,z3,z4,z5])],[(0,[z10,z2,z13,z4,z145,z5]),(0,[z48,z2,z25,z3,z4,z149]),(0,[z19,z10,z31,z3,z4,z1125]),(0,[z19,z188,z63,z2,z4,z5]),(0,[z324,z16,z10,z2,z4,z5])],[(0,[z19,z10,z3,z4,z65,z179]),(0,[z19,z9,z2,z4,z5,z198]),(0,[z1645,z10,z2,z3,z4,z5])],[(0,[z19,z300,z25,z3,z4,z5]),(0,[z1266,z2,z25,z3,z4,z5]),(0,[z19,z187,z31,z3,z4,z5])],[(0,[z10,z2,z3,z1646,z4,z5]),(0,[z19,z10,z4,z5,z458,z290])]],
   [[(0,[z8,z10,z2,z3,z1647,z5]),(0,[z2,z3,z4,z5,z11,z1495]),(0,[z19,z305,z10,z31,z4,z5]),(0,[z166,z2,z25,z3,z4,z5]),(0,[z19,z310,z2,z25,z4,z5]),(0,[z19,z139,z2,z3,z392,z5]),(0,[z170,z112,z10,z31,z4,z5])],[(0,[z19,z10,z31,z858,z4,z5]),(0,[z19,z10,z86,z382,z4,z5]),(0,[z6,z10,z96,z31,z4,z5]),(0,[z10,z3,z17,z4,z922,z5]),(0,[z19,z10,z31,z4,z5,z89]),(0,[z617,z10,z31,z82,z4,z5]),(0,[z112,z19,z10,z74,z4,z5])],[(0,[z19,z10,z1291,z3,z4,z5]),(0,[z372,z6,z10,z31,z4,z5]),(0,[z213,z2,z3,z17,z4,z5]),(0,[z1294,z10,z2,z3,z4,z5]),(0,[z19,z139,z86,z3,z114,z5]),(0,[z19,z1648,z2,z3,z4,z5])],[(0,[z6,z10,z134,z2,z4,z5]),(0,[z10,z2,z3,z4,z5,z1649]),(0,[z1439,z10,z2,z4,z145,z5])],[(0,[z30,z2,z3,z4,z5,z364]),(0,[z10,z2,z1165,z3,z4,z5]),(0,[z19,z10,z1650,z2,z4,z5]),(0,[z19,z30,z31,z121,z4,z5]),(0,[z1651,z19,z10,z31,z4,z5]),(0,[z62,z10,z63,z86,z4,z5]),(0,[z19,z1652,z2,z3,z4,z5]),(0,[z135,z480,z10,z2,z3,z4]),(0,[z19,z10,z2,z4,z5,z1653]),(0,[z1654,z10,z2,z3,z4,z5])],[(0,[z706,z2,z3,z1655,z4,z5]),(0,[z10,z86,z3,z249,z4,z5]),(0,[z19,z230,z2,z3,z4,z5]),(0,[z112,z64,z19,z10,z2,z5])],[(0,[z19,z110,z2,z3,z4,z5]),(0,[z302,z10,z980,z3,z4,z5]),(0,[z948,z10,z308,z3,z4,z5]),(0,[z19,z1656,z2,z3,z4,z5]),(0,[z48,z9,z2,z3,z4,z5]),(0,[z19,z10,z31,z652,z4,z5]),(0,[z1657,z10,z2,z3,z4,z5]),(0,[z617,z10,z63,z2,z4,z5])],[(0,[z6,z230,z63,z2,z4,z5]),(0,[z6,z10,z2,z3,z4,z336]),(0,[z10,z2,z3,z4,z1658,z5]),(0,[z10,z2,z3,z4,z5,z866]),(0,[z143,z10,z2,z3,z249,z5]),(0,[z19,z31,z976,z3,z4,z5])],[(0,[z19,z371,z10,z947,z4,z5]),(0,[z340,z30,z2,z3,z4,z5]),(0,[z19,z10,z3,z1659,z4,z5])],[(0,[z19,z10,z294,z3,z4,z5]),(0,[z10,z2,z3,z1660,z4,z5]),(0,[z10,z2,z4,z5,z11,z163])],[(0,[z10,z2,z354,z182,z4,z5]),(0,[z8,z10,z31,z103,z4,z5]),(0,[z8,z10,z3,z4,z65,z5]),(0,[z10,z2,z3,z4,z5,z1661]),(0,[z887,z260,z2,z3,z4,z5]),(0,[z1662,z19,z10,z3,z4,z5]),(0,[z19,z10,z31,z565,z4,z5]),(0,[z768,z10,z2,z3,z4,z5]),(0,[z92,z16,z19,z10,z2,z93])],[(0,[z19,z10,z1663,z3,z4,z5]),(0,[z10,z2,z4,z98,z5,z11]),(0,[z19,z30,z2,z3,z4,z155]),(0,[z171,z480,z10,z3,z172,z5])],[(0,[z19,z10,z134,z86,z4,z5]),(0,[z10,z2,z1664,z3,z4,z5]),(0,[z19,z10,z31,z138,z4,z5])],[(0,[z69,z19,z30,z643,z4,z5]),(0,[z247,z28,z13,z3,z4,z5]),(0,[z90,z10,z2,z13,z4,z198]),(0,[z143,z10,z31,z3,z4,z5]),(0,[z9,z2,z3,z4,z5,z11]),(0,[z19,z247,z28,z3,z4,z5]),(0,[z10,z2,z125,z3,z4,z5]),(0,[z19,z36,z86,z3,z4,z5]),(0,[z19,z10,z2,z4,z1665,z5])],[(0,[z10,z1666,z2,z3,z4,z5])],[(0,[z19,z10,z2,z1667,z4,z5]),(0,[z19,z1668,z2,z3,z4,z5]),(0,[z338,z10,z2,z182,z4,z5]),(0,[z19,z30,z2,z4,z5,z1172])],[(0,[z8,z10,z789,z3,z4,z5]),(0,[z8,z10,z137,z2,z4,z5]),(0,[z8,z2,z3,z4,z58,z5]),(0,[z10,z2,z17,z4,z5,z290]),(0,[z19,z230,z63,z86,z4,z5])],[],[(0,[z10,z2,z3,z249,z4,z5]),(0,[z8,z2,z3,z4,z5,z7])],[(0,[z1669,z10,z2,z3,z4,z5]),(0,[z19,z139,z2,z3,z176,z5]),(0,[z19,z207,z2,z144,z4,z5])],[(0,[z302,z19,z110,z3,z4,z5]),(0,[z126,z10,z31,z2,z4,z5]),(0,[z824,z10,z2,z13,z4,z5]),(0,[z10,z2,z685,z17,z4,z5]),(0,[z19,z30,z31,z21,z4,z5]),(0,[z97,z24,z2,z3,z169,z5]),(0,[z19,z211,z86,z3,z4,z5])],[(0,[z213,z2,z3,z4,z5,z11]),(0,[z8,z10,z31,z3,z320,z5]),(0,[z10,z2,z442,z17,z4,z5]),(0,[z19,z30,z31,z347,z4,z5]),(0,[z19,z30,z3,z4,z5,z644]),(0,[z127,z30,z2,z3,z4,z5]),(0,[z19,z10,z1670,z3,z4,z5]),(0,[z19,z187,z560,z3,z4,z5])],[(0,[z6,z10,z86,z13,z4,z5]),(0,[z19,z2,z3,z4,z1671,z5]),(0,[z19,z33,z213,z2,z4,z5]),(0,[z97,z19,z446,z3,z169,z5])],[(0,[z534,z10,z2,z3,z4,z5]),(0,[z19,z2,z220,z251,z4,z5]),(0,[z19,z2,z3,z4,z208,z954])],[(0,[z48,z10,z31,z116,z4,z5]),(0,[z19,z286,z2,z3,z4,z5]),(0,[z261,z19,z353,z2,z3,z4]),(0,[z90,z19,z10,z2,z1367,z4]),(0,[z704,z10,z2,z3,z4,z5])],[],[(0,[z67,z6,z10,z31,z4,z5]),(0,[z6,z247,z10,z31,z4,z5]),(0,[z8,z2,z3,z802,z4,z5]),(0,[z19,z1072,z10,z3,z4,z5]),(0,[z19,z207,z15,z3,z4,z208])],[(0,[z77,z260,z2,z3,z4,z5]),(0,[z10,z2,z4,z98,z271,z5]),(0,[z10,z2,z1672,z3,z4,z5])],[(0,[z19,z10,z2,z3,z4,z1673])],[(0,[z92,z10,z2,z3,z4,z409]),(0,[z48,z139,z2,z3,z114,z5]),(0,[z19,z247,z258,z3,z4,z5]),(0,[z19,z34,z31,z4,z5,z198])],[(0,[z1674,z10,z2,z3,z4,z5]),(0,[z97,z8,z2,z3,z169,z5]),(0,[z878,z10,z2,z3,z4,z5])],[(0,[z19,z314,z10,z3,z4,z5]),(0,[z10,z40,z13,z3,z4,z5]),(0,[z10,z313,z3,z17,z121,z5]),(0,[z19,z10,z1675,z3,z4,z5])]],
   [[(0,[z8,z10,z2,z4,z145,z5]),(0,[z19,z28,z3,z1432,z4,z5]),(0,[z97,z19,z86,z3,z169,z5]),(0,[z394,z10,z31,z3,z4,z5])],[(0,[z315,z19,z30,z2,z4,z5]),(0,[z139,z2,z3,z17,z114,z5]),(0,[z19,z10,z2,z3,z4,z1676])],[(0,[z10,z106,z3,z1054,z4,z5]),(0,[z6,z10,z31,z4,z203,z5]),(0,[z261,z19,z2,z3,z4,z1677]),(0,[z10,z2,z3,z4,z5,z1678]),(0,[z19,z446,z3,z4,z5,z248]),(0,[z1679,z10,z2,z3,z4,z5]),(0,[z19,z1680,z2,z3,z4,z5]),(0,[z10,z2,z3,z4,z1681,z5])],[(0,[z552,z10,z2,z3,z4,z5]),(0,[z893,z10,z2,z4,z5,z11]),(0,[z1682,z10,z2,z3,z4,z5]),(0,[z19,z10,z950,z144,z4,z5]),(0,[z1683,z10,z2,z3,z4,z5])],[(0,[z69,z30,z2,z17,z4,z5]),(0,[z8,z30,z86,z3,z4,z5]),(0,[z2,z3,z17,z4,z5,z7]),(0,[z18,z48,z2,z3,z4,z5]),(0,[z19,z2,z1210,z3,z4,z5]),(0,[z19,z10,z4,z5,z14,z89]),(0,[z1020,z10,z86,z3,z4,z5])],[(0,[z10,z2,z3,z1684,z4,z5]),(0,[z19,z10,z1685,z3,z4,z5]),(0,[z19,z137,z2,z4,z544,z5]),(0,[z19,z10,z137,z2,z4,z336]),(0,[z19,z3,z4,z5,z284,z359]),(0,[z19,z3,z4,z5,z458,z265])],[(0,[z19,z1686,z2,z3,z4,z5]),(0,[z6,z30,z2,z3,z4,z5]),(0,[z1687,z10,z2,z3,z4,z5]),(0,[z2,z3,z4,z544,z5,z11]),(0,[z19,z2,z3,z4,z208,z434]),(0,[z19,z211,z2,z4,z5,z198])],[(0,[z6,z10,z2,z193,z82,z5]),(0,[z19,z1104,z2,z3,z4,z5]),(0,[z19,z30,z679,z3,z4,z5]),(0,[z19,z31,z25,z4,z5,z198]),(0,[z1688,z10,z2,z3,z4,z5]),(0,[z19,z10,z3,z4,z38,z379]),(0,[z10,z2,z1287,z194,z4,z5])],[(0,[z6,z48,z30,z2,z4,z5]),(0,[z8,z30,z2,z25,z4,z5]),(0,[z48,z36,z2,z3,z4,z5]),(0,[z1626,z10,z2,z3,z4,z5]),(0,[z580,z10,z37,z3,z4,z38]),(0,[z19,z74,z3,z4,z296,z5])],[(0,[z10,z268,z13,z3,z4,z5]),(0,[z19,z47,z178,z235,z4,z5])],[(0,[z19,z639,z53,z10,z4,z5]),(0,[z19,z28,z1689,z3,z4,z5]),(0,[z19,z2,z1690,z3,z4,z5]),(0,[z19,z30,z2,z1367,z4,z5]),(0,[z1691,z10,z2,z3,z4,z5])],[(0,[z153,z6,z10,z31,z4,z5])],[(0,[z1692,z19,z47,z3,z4,z5]),(0,[z19,z2,z3,z4,z5,z1693]),(0,[z10,z2,z3,z1694,z4,z11]),(0,[z48,z10,z31,z3,z4,z11]),(0,[z1695,z10,z2,z3,z4,z5]),(0,[z126,z112,z10,z31,z4,z5]),(0,[z253,z10,z31,z3,z4,z5])],[(0,[z575,z10,z2,z3,z4,z5]),(1,[z126,z10,z31,z4,z5]),(0,[z19,z25,z3,z150,z4,z5])],[(0,[z6,z10,z178,z2,z4,z5]),(0,[z19,z2,z1226,z3,z4,z5]),(0,[z10,z31,z103,z17,z4,z5]),(0,[z30,z2,z3,z4,z5,z915]),(0,[z617,z10,z3,z4,z59,z5]),(0,[z10,z2,z3,z4,z5,z547])],[(0,[z10,z1370,z2,z3,z4,z5]),(0,[z48,z211,z2,z3,z4,z5]),(0,[z574,z10,z275,z3,z4,z5]),(0,[z19,z10,z3,z4,z1696,z5]),(0,[z10,z2,z940,z3,z4,z5]),(0,[z1697,z10,z2,z3,z4,z5])],[(0,[z126,z33,z10,z2,z4,z5]),(0,[z132,z10,z2,z3,z4,z409]),(0,[z48,z31,z25,z3,z4,z5]),(0,[z19,z10,z31,z4,z5,z469])],[(0,[z105,z10,z513,z3,z4,z5]),(0,[z19,z30,z2,z4,z5,z364]),(0,[z54,z19,z30,z31,z4,z5]),(1,[z19,z34,z31,z4,z5]),(0,[z19,z10,z31,z4,z59,z5])],[(0,[z10,z31,z2,z4,z5,z364]),(0,[z10,z2,z103,z4,z104,z11]),(0,[z78,z10,z31,z3,z4,z5]),(0,[z1190,z10,z31,z3,z4,z5])],[(0,[z19,z30,z2,z909,z4,z5]),(0,[z19,z30,z597,z31,z4,z5]),(0,[z6,z10,z31,z4,z330,z5]),(0,[z8,z10,z2,z3,z1698,z5]),(0,[z10,z2,z17,z4,z753,z5]),(0,[z19,z47,z1699,z3,z4,z5]),(1,[z128,z10,z31,z4,z5]),(0,[z19,z10,z31,z233,z4,z5])],[(0,[z10,z2,z1700,z3,z4,z11]),(0,[z19,z30,z2,z448,z4,z5]),(0,[z6,z10,z3,z4,z5,z284]),(0,[z19,z30,z2,z450,z4,z5]),(0,[z10,z2,z3,z1701,z4,z5]),(0,[z231,z117,z10,z2,z4,z5])],[(0,[z6,z19,z30,z31,z4,z5]),(0,[z19,z10,z2,z4,z145,z336])],[(0,[z6,z10,z31,z17,z4,z5]),(0,[z8,z30,z2,z4,z5,z198]),(0,[z309,z10,z2,z262,z4,z5])],[(0,[z105,z10,z852,z3,z4,z5]),(0,[z69,z30,z2,z4,z5,z11]),(0,[z10,z86,z3,z4,z5,z12]),(0,[z19,z10,z275,z3,z4,z5]),(0,[z19,z10,z178,z86,z4,z5])],[(0,[z33,z2,z25,z13,z4,z5]),(0,[z226,z19,z10,z137,z4,z5]),(0,[z10,z2,z4,z5,z435,z163]),(0,[z19,z2,z193,z82,z58,z5])],[(0,[z19,z2,z25,z3,z4,z155]),(0,[z10,z2,z1702,z3,z4,z5]),(0,[z19,z10,z2,z4,z5,z1703]),(0,[z19,z10,z3,z4,z1704,z5])],[(0,[z6,z374,z10,z31,z4,z5]),(0,[z6,z30,z2,z4,z5,z192]),(0,[z19,z30,z643,z3,z4,z5]),(0,[z8,z18,z2,z3,z4,z5]),(0,[z19,z141,z2,z3,z4,z5]),(0,[z10,z2,z3,z4,z5,z1705]),(0,[z19,z31,z86,z25,z4,z5])],[(0,[z10,z86,z3,z4,z5,z409]),(0,[z132,z10,z86,z3,z4,z11]),(0,[z338,z10,z31,z4,z5,z11]),(0,[z1706,z10,z2,z3,z4,z5]),(0,[z10,z2,z3,z4,z5,z1707]),(0,[z1499,z19,z30,z2,z4,z5]),(0,[z10,z2,z3,z1708,z4,z5])],[(0,[z6,z10,z2,z317,z4,z5]),(0,[z6,z574,z10,z2,z4,z5]),(0,[z8,z880,z10,z3,z4,z5]),(0,[z8,z10,z2,z3,z5,z1709]),(0,[z84,z30,z2,z3,z4,z5]),(0,[z19,z10,z2,z4,z104,z595])],[(0,[z19,z30,z2,z177,z4,z5])],[(0,[z416,z597,z2,z3,z4,z5]),(0,[z6,z30,z2,z82,z4,z5]),(0,[z19,z30,z3,z4,z65,z5]),(0,[z10,z2,z3,z4,z5,z1710]),(0,[z112,z19,z10,z31,z330,z5]),(0,[z1711,z10,z2,z3,z4,z5]),(0,[z92,z18,z19,z2,z3,z93])],[(0,[z6,z10,z31,z308,z4,z5]),(0,[z615,z10,z2,z3,z4,z5]),(0,[z19,z247,z622,z3,z4,z5]),(0,[z574,z10,z31,z3,z4,z5]),(0,[z19,z10,z2,z1712,z4,z5]),(1,[z108,z10,z31,z4,z5]),(0,[z1713,z10,z2,z3,z4,z5])]],
   [[(0,[z8,z135,z10,z2,z3,z4]),(0,[z10,z2,z3,z17,z1714,z5]),(0,[z617,z19,z10,z31,z4,z5]),(0,[z64,z19,z10,z2,z82,z4])],[(0,[z6,z346,z10,z31,z4,z5]),(0,[z19,z181,z272,z3,z4,z5]),(0,[z10,z31,z103,z4,z5,z11]),(0,[z19,z2,z3,z4,z5,z1715]),(1,[z19,z622,z3,z4,z5]),(0,[z761,z10,z31,z3,z4,z5]),(0,[z152,z394,z10,z3,z4,z5])],[(0,[z338,z10,z2,z13,z4,z5])],[(0,[z53,z597,z10,z2,z4,z5]),(0,[z10,z1716,z2,z3,z4,z5]),(0,[z127,z2,z25,z3,z4,z5]),(0,[z19,z10,z4,z98,z157,z5]),(0,[z189,z10,z2,z3,z4,z179])],[(0,[z10,z2,z13,z354,z4,z5]),(0,[z19,z10,z453,z186,z4,z5]),(0,[z19,z10,z86,z4,z98,z5])],[(0,[z10,z2,z4,z5,z11,z290]),(0,[z245,z19,z10,z3,z4,z1717]),(0,[z19,z10,z594,z138,z4,z5])],[(0,[z19,z10,z2,z1718,z4,z5]),(0,[z10,z86,z3,z4,z5,z91]),(0,[z61,z19,z10,z63,z2,z5]),(0,[z19,z1719,z2,z3,z4,z5]),(0,[z19,z10,z2,z4,z5,z1720])],[(0,[z19,z10,z31,z3,z4,z5]),(0,[z416,z19,z53,z2,z4,z5]),(1,[z6,z30,z2,z4,z5]),(0,[z6,z86,z25,z3,z4,z5]),(0,[z10,z31,z177,z3,z4,z5]),(0,[z50,z28,z2,z3,z4,z5]),(0,[z19,z30,z31,z1027,z4,z5]),(0,[z19,z10,z3,z4,z5,z1721])],[(0,[z6,z10,z31,z175,z4,z5]),(0,[z10,z2,z3,z4,z5,z409]),(0,[z1381,z2,z25,z3,z4,z5]),(0,[z19,z10,z86,z4,z531,z5]),(0,[z1722,z19,z10,z2,z4,z5]),(0,[z18,z152,z19,z3,z4,z5])],[(0,[z10,z2,z193,z3,z319,z5]),(0,[z30,z2,z103,z17,z4,z5]),(0,[z48,z1034,z2,z3,z4,z5]),(0,[z139,z291,z2,z3,z114,z5]),(0,[z19,z188,z86,z3,z4,z5]),(0,[z92,z16,z19,z10,z2,z3])],[(0,[z230,z2,z3,z17,z4,z5]),(0,[z10,z453,z1037,z2,z4,z5]),(0,[z19,z30,z10,z268,z4,z5])],[(0,[z19,z30,z130,z2,z4,z5]),(0,[z10,z178,z2,z13,z4,z5]),(0,[z8,z64,z10,z2,z3,z4]),(0,[z10,z15,z3,z4,z5,z452]),(0,[z171,z19,z10,z138,z4,z5])],[(0,[z8,z10,z2,z3,z1723,z5]),(0,[z1724,z10,z2,z3,z4,z5]),(0,[z19,z141,z94,z3,z4,z5])],[(0,[z19,z1250,z2,z3,z4,z5]),(0,[z19,z2,z3,z4,z5,z265])],[(0,[z642,z10,z2,z3,z4,z5]),(0,[z19,z30,z370,z31,z4,z5]),(0,[z10,z2,z3,z1725,z4,z5]),(0,[z19,z207,z86,z3,z4,z208])],[(0,[z105,z10,z323,z3,z4,z5]),(0,[z8,z2,z272,z3,z4,z5]),(0,[z546,z19,z30,z31,z4,z5]),(0,[z19,z10,z275,z82,z4,z5]),(0,[z108,z10,z3,z4,z5,z284])],[(0,[z10,z86,z3,z136,z4,z5])],[(0,[z19,z10,z292,z643,z4,z5]),(0,[z69,z10,z2,z262,z4,z5]),(0,[z10,z2,z1726,z3,z4,z5]),(0,[z10,z2,z3,z1727,z4,z5]),(0,[z19,z30,z2,z3,z4,z179])],[(0,[z19,z2,z1728,z3,z4,z5]),(0,[z10,z2,z3,z4,z1729,z5]),(0,[z8,z285,z10,z2,z3,z4]),(0,[z8,z353,z2,z3,z4,z5]),(0,[z97,z19,z446,z3,z4,z5]),(0,[z10,z1730,z2,z3,z4,z5]),(0,[z19,z10,z1731,z3,z4,z5]),(0,[z1732,z10,z2,z3,z4,z5])],[(0,[z110,z1,z2,z3,z4,z5]),(0,[z53,z10,z2,z17,z4,z5]),(0,[z10,z2,z3,z4,z1512,z11]),(0,[z1733,z19,z10,z2,z3,z5]),(0,[z617,z10,z86,z3,z4,z5])],[(0,[z6,z2,z25,z3,z4,z5]),(0,[z19,z10,z2,z4,z1734,z5])],[(0,[z635,z19,z30,z31,z4,z5]),(0,[z234,z10,z86,z3,z4,z5]),(0,[z10,z3,z4,z390,z59,z5]),(0,[z92,z152,z19,z10,z3,z93])],[(0,[z19,z10,z1735,z3,z4,z5]),(0,[z711,z8,z10,z2,z3,z5]),(0,[z19,z10,z1736,z3,z4,z5]),(0,[z10,z2,z3,z4,z5,z1737])],[(0,[z10,z13,z3,z4,z5,z458]),(0,[z19,z10,z1272,z3,z4,z5]),(0,[z285,z19,z207,z2,z3,z4]),(0,[z19,z2,z3,z114,z392,z5]),(0,[z10,z1738,z2,z3,z4,z5]),(0,[z10,z2,z3,z1739,z4,z5])],[(0,[z302,z10,z292,z308,z4,z5]),(0,[z6,z10,z31,z103,z4,z5]),(0,[z30,z2,z4,z5,z299,z198]),(0,[z128,z10,z31,z3,z4,z5])],[(0,[z6,z30,z2,z4,z38,z5]),(0,[z6,z10,z31,z4,z208,z5]),(0,[z1740,z10,z2,z3,z4,z5]),(0,[z19,z30,z31,z28,z4,z5]),(0,[z19,z10,z1741,z2,z4,z5])],[(0,[z10,z31,z131,z3,z4,z5]),(0,[z19,z1164,z2,z3,z4,z5]),(0,[z10,z2,z3,z4,z336,z11]),(0,[z19,z2,z659,z25,z4,z5]),(0,[z19,z30,z2,z41,z4,z5]),(0,[z285,z24,z10,z2,z3,z4])],[(0,[z10,z2,z3,z1742,z4,z5]),(0,[z1743,z10,z2,z3,z4,z5]),(0,[z19,z10,z31,z4,z5,z1744])],[(0,[z53,z10,z2,z308,z4,z5]),(0,[z19,z1383,z10,z3,z4,z5]),(0,[z30,z2,z103,z4,z5,z11]),(0,[z10,z2,z138,z4,z5,z11]),(0,[z215,z30,z2,z3,z4,z5]),(0,[z19,z1364,z2,z194,z4,z5])],[(1,[z6,z267,z2,z4,z5]),(0,[z2,z25,z3,z4,z5,z12]),(0,[z230,z2,z3,z4,z5,z11]),(0,[z97,z48,z2,z3,z169,z5]),(0,[z10,z268,z3,z586,z4,z5])],[(0,[z105,z10,z1498,z3,z4,z5]),(0,[z19,z267,z294,z3,z4,z5]),(0,[z48,z10,z15,z3,z4,z5]),(0,[z19,z30,z2,z523,z4,z5]),(0,[z10,z1061,z2,z3,z4,z5]),(0,[z19,z10,z63,z4,z59,z5]),(0,[z19,z10,z2,z4,z595,z198])],[(0,[z48,z10,z2,z4,z98,z5]),(0,[z19,z10,z31,z82,z4,z5]),(0,[z10,z31,z3,z4,z146,z5]),(0,[z657,z19,z10,z3,z4,z5])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z6,z10,z892,z4,z5]),(0,[z112,z64,z10,z2,z11]),(0,[z470,z19,z30,z31,z4])],[(0,[z360,z10,z134,z4,z5]),(0,[z126,z230,z2,z4,z5])],[(0,[z10,z292,z323,z4,z5]),(0,[z617,z141,z31,z4,z5]),(0,[z10,z2,z4,z299,z595])],[(0,[z112,z10,z31,z236,z5])],[(0,[z61,z6,z30,z2,z5]),(0,[z6,z36,z31,z4,z5]),(0,[z61,z8,z90,z10,z2]),(0,[z19,z760,z31,z4,z5])],[(0,[z546,z30,z308,z4,z5]),(0,[z50,z47,z453,z4,z5])],[(0,[z738,z30,z2,z4,z5]),(0,[z19,z30,z22,z4,z5]),(0,[z48,z10,z3,z4,z379]),(0,[z30,z31,z4,z5,z165])],[(0,[z243,z67,z53,z4,z5]),(0,[z348,z105,z10,z4,z5]),(0,[z112,z19,z10,z583,z5]),(0,[z19,z423,z233,z4,z5])],[(0,[z957,z302,z134,z4,z5]),(0,[z30,z31,z4,z5,z91]),(0,[z30,z2,z1560,z4,z5])],[(0,[z19,z1745,z3,z4,z5])],[(0,[z10,z31,z778,z4,z5]),(0,[z19,z30,z2,z906,z5])],[(0,[z302,z1104,z3,z4,z5]),(0,[z6,z10,z421,z4,z5]),(0,[z48,z10,z2,z4,z595]),(0,[z617,z30,z86,z4,z5]),(0,[z30,z2,z967,z4,z5])],[(0,[z6,z1545,z2,z4,z5]),(0,[z1217,z10,z31,z4,z5]),(0,[z6,z31,z423,z4,z5]),(0,[z10,z86,z3,z4,z266]),(0,[z2,z3,z392,z5,z11]),(0,[z61,z19,z30,z31,z5])],[(0,[z30,z2,z177,z4,z5]),(0,[z10,z31,z193,z175,z5]),(0,[z30,z31,z1061,z4,z5]),(0,[z30,z2,z4,z5,z1705])],[(0,[z19,z15,z3,z4,z434]),(0,[z711,z19,z286,z3,z5])],[(0,[z267,z2,z354,z4,z5]),(0,[z30,z31,z4,z271,z5]),(0,[z1401,z10,z31,z4,z5])]],
   [[(0,[z67,z53,z86,z4,z5]),(0,[z19,z30,z1157,z4,z5])],[(0,[z328,z10,z2,z3,z876])],[(0,[z126,z30,z86,z4,z5]),(0,[z30,z31,z136,z4,z5])],[],[(0,[z520,z6,z335,z4,z5]),(0,[z1020,z748,z3,z4,z5])],[(0,[z1325,z10,z31,z4,z5]),(0,[z706,z1291,z3,z4,z5]),(0,[z30,z31,z4,z5,z299])],[(0,[z48,z30,z300,z4,z5]),(0,[z30,z268,z13,z4,z5]),(0,[z678,z10,z31,z4,z5]),(0,[z19,z31,z4,z1283,z5])],[(0,[z6,z1383,z30,z4,z5]),(0,[z315,z31,z25,z4,z5]),(0,[z315,z30,z2,z4,z844]),(0,[z348,z30,z2,z4,z5]),(0,[z8,z30,z1157,z4,z5]),(0,[z428,z30,z2,z4,z5]),(0,[z19,z10,z233,z4,z5])],[(0,[z302,z134,z25,z4,z5]),(0,[z2,z13,z3,z4,z434])],[(0,[z61,z19,z10,z2,z820])],[(0,[z171,z135,z19,z10,z137])],[(0,[z97,z285,z19,z117,z2]),(0,[z19,z31,z3,z4,z434])],[(0,[z48,z10,z2,z113,z5])],[(0,[z10,z181,z354,z4,z5]),(0,[z10,z2,z4,z1746,z5])],[(0,[z6,z30,z332,z4,z5]),(0,[z19,z1383,z30,z4,z5]),(0,[z454,z47,z3,z4,z5])],[(0,[z314,z706,z3,z4,z5])]],
   [[(0,[z1311,z10,z759,z4,z5]),(0,[z10,z2,z4,z1747,z595]),(0,[z19,z34,z2,z4,z595])],[(0,[z19,z30,z540,z4,z5]),(0,[z1112,z668,z3,z4,z5]),(0,[z19,z30,z539,z555,z5]),(0,[z61,z90,z19,z10,z162])],[],[(0,[z887,z597,z31,z4,z5]),(0,[z61,z8,z10,z31,z5]),(0,[z30,z2,z4,z5,z1003])],[(0,[z1020,z47,z3,z4,z5])],[(0,[z67,z88,z3,z4,z5]),(0,[z44,z53,z2,z4,z5]),(0,[z19,z1748,z3,z4,z5]),(0,[z30,z574,z31,z4,z5])],[(0,[z230,z2,z4,z5,z364]),(0,[z153,z836,z3,z4,z5]),(0,[z580,z30,z31,z4,z5]),(0,[z19,z25,z3,z122,z5])],[(0,[z6,z247,z599,z4,z5]),(0,[z30,z162,z17,z4,z5]),(0,[z112,z10,z2,z1531,z5]),(0,[z1190,z30,z2,z4,z5]),(0,[z92,z16,z19,z10,z31]),(0,[z61,z19,z211,z2,z5])],[(0,[z47,z178,z13,z4,z5]),(0,[z1749,z622,z3,z4,z5])],[(0,[z6,z10,z289,z4,z5]),(0,[z2,z220,z586,z4,z5]),(0,[z19,z10,z31,z113,z5]),(0,[z10,z1750,z3,z4,z5])],[(0,[z502,z6,z10,z4,z362]),(0,[z6,z213,z31,z4,z5])],[(0,[z315,z30,z31,z4,z5]),(0,[z1460,z30,z2,z4,z5])],[(0,[z6,z31,z4,z5,z359]),(0,[z19,z30,z4,z1522,z5]),(0,[z62,z230,z86,z4,z5])],[(0,[z31,z25,z4,z5,z364]),(0,[z338,z141,z2,z4,z5]),(0,[z19,z30,z31,z5,z68]),(0,[z712,z30,z2,z4,z5])],[(0,[z30,z2,z1742,z4,z5]),(0,[z108,z10,z2,z4,z595])],[(0,[z702,z30,z2,z4,z5]),(0,[z6,z30,z643,z4,z5]),(0,[z30,z31,z17,z4,z5]),(0,[z30,z94,z4,z5,z11]),(0,[z19,z30,z567,z4,z5])]],
   [[(0,[z302,z134,z570,z4,z5]),(0,[z19,z30,z414,z4,z5]),(0,[z704,z30,z2,z4,z5]),(0,[z127,z30,z679,z4,z5]),(0,[z19,z10,z59,z113,z5])],[(0,[z19,z2,z3,z155,z392]),(0,[z170,z112,z64,z10,z2])],[(0,[z19,z30,z1735,z4,z5]),(0,[z948,z10,z134,z4,z5]),(0,[z6,z30,z1121,z4,z5]),(0,[z230,z2,z177,z4,z5]),(0,[z16,z10,z2,z236,z5]),(0,[z19,z1751,z3,z4,z5]),(0,[z401,z30,z31,z4,z5])],[],[(0,[z126,z10,z275,z4,z5]),(0,[z19,z178,z664,z4,z5]),(0,[z19,z30,z4,z5,z1752]),(0,[z1439,z504,z2,z4,z5])],[(0,[z67,z1383,z3,z4,z5]),(0,[z570,z323,z3,z4,z5]),(0,[z344,z30,z2,z4,z5]),(0,[z1724,z10,z31,z4,z5]),(0,[z19,z9,z2,z4,z595])],[(0,[z30,z2,z1582,z4,z5]),(0,[z132,z30,z2,z4,z364]),(0,[z10,z31,z4,z5,z1489]),(0,[z19,z47,z1154,z4,z5])],[],[(0,[z6,z10,z750,z4,z5]),(0,[z135,z6,z10,z31,z4]),(0,[z6,z31,z976,z4,z5])],[(0,[z30,z2,z103,z4,z91]),(0,[z127,z2,z220,z4,z5])],[(0,[z1753,z10,z3,z4,z5]),(0,[z19,z154,z31,z4,z5]),(0,[z338,z30,z2,z4,z5]),(0,[z30,z162,z4,z5,z11]),(0,[z30,z31,z4,z390,z5])],[(0,[z10,z134,z307,z4,z5])],[(0,[z973,z30,z2,z4,z5])],[(0,[z10,z692,z442,z4,z5]),(0,[z1371,z31,z4,z5,z11]),(0,[z50,z30,z31,z4,z5])],[(0,[z6,z10,z274,z4,z203]),(0,[z30,z2,z864,z4,z5]),(0,[z19,z2,z3,z4,z1754]),(0,[z19,z30,z1685,z4,z5])],[(0,[z19,z31,z962,z4,z5]),(0,[z1005,z10,z31,z4,z5]),(0,[z19,z3,z4,z159,z379])]],
   [[(0,[z338,z10,z162,z4,z5]),(0,[z48,z30,z162,z4,z5]),(0,[z47,z694,z3,z4,z5])],[(0,[z30,z31,z175,z4,z5])],[(0,[z1591,z10,z31,z4,z5]),(0,[z141,z31,z13,z4,z5])],[(0,[z64,z6,z10,z31,z4]),(0,[z6,z322,z2,z4,z5]),(0,[z19,z1357,z31,z4,z5]),(0,[z108,z30,z2,z5,z68]),(0,[z575,z30,z31,z4,z5]),(0,[z2,z3,z271,z392,z5])],[(0,[z30,z300,z13,z4,z5]),(0,[z994,z631,z3,z4,z5]),(0,[z60,z61,z30,z2,z5]),(0,[z19,z1136,z31,z4,z5])],[],[(0,[z1040,z30,z2,z4,z5]),(0,[z10,z2,z3,z4,z266]),(0,[z108,z10,z275,z4,z5])],[(0,[z61,z338,z10,z2,z5]),(0,[z92,z16,z152,z19,z10])],[(0,[z6,z30,z294,z4,z5])],[(0,[z1443,z30,z2,z4,z5]),(0,[z848,z10,z31,z4,z5]),(0,[z10,z2,z1755,z4,z5]),(0,[z19,z10,z3,z336,z122]),(0,[z10,z2,z390,z113,z5])],[(0,[z126,z10,z31,z175,z5]),(0,[z285,z6,z10,z31,z4]),(0,[z62,z10,z233,z4,z5])],[(0,[z48,z30,z2,z4,z364])],[(0,[z1162,z10,z31,z4,z5]),(0,[z92,z152,z394,z10,z3])],[(0,[z10,z31,z777,z4,z5]),(0,[z312,z30,z2,z4,z5]),(0,[z6,z10,z1188,z4,z5]),(0,[z8,z30,z31,z320,z5]),(0,[z19,z3,z4,z1756,z5])],[(0,[z10,z1757,z3,z4,z5])],[(0,[z6,z10,z31,z4,z155]),(0,[z19,z30,z313,z555,z5])]],
   [[(0,[z338,z267,z2,z4,z5]),(0,[z1439,z30,z2,z4,z5]),(0,[z30,z162,z4,z5,z299]),(0,[z714,z10,z31,z4,z5])],[(0,[z10,z2,z113,z5,z11])],[(0,[z6,z31,z4,z544,z5]),(0,[z30,z31,z236,z4,z5]),(0,[z61,z19,z31,z5,z359])],[(0,[z836,z6,z30,z4,z5]),(0,[z948,z405,z3,z4,z5]),(0,[z703,z19,z30,z4,z5]),(0,[z19,z3,z1758,z4,z5])],[(0,[z112,z64,z10,z2,z17])],[],[(0,[z112,z10,z31,z319,z5]),(0,[z532,z20,z2,z3,z5])],[(0,[z6,z2,z4,z1242,z5]),(0,[z10,z643,z354,z4,z5]),(0,[z126,z564,z2,z4,z5]),(0,[z498,z19,z117,z2,z5]),(0,[z19,z10,z86,z4,z595]),(0,[z19,z10,z94,z113,z5]),(0,[z61,z19,z1364,z2,z5])],[(0,[z10,z275,z4,z5,z364]),(0,[z19,z287,z31,z4,z5]),(0,[z19,z1759,z3,z4,z5])],[(0,[z315,z230,z2,z4,z5])],[(0,[z218,z2,z354,z4,z5]),(0,[z10,z3,z17,z122,z5]),(0,[z10,z31,z4,z5,z932]),(0,[z396,z10,z31,z4,z5]),(0,[z552,z31,z802,z4,z5])],[(0,[z48,z218,z31,z4,z5]),(0,[z10,z2,z1760,z4,z5]),(0,[z50,z47,z178,z4,z5]),(0,[z92,z16,z19,z30,z2])],[(0,[z92,z16,z10,z2,z13]),(0,[z592,z19,z31,z4,z5]),(0,[z19,z30,z729,z4,z5]),(0,[z189,z30,z31,z4,z5])],[(0,[z302,z10,z1372,z4,z5]),(0,[z217,z10,z31,z4,z5]),(0,[z964,z10,z31,z4,z5]),(0,[z48,z10,z233,z4,z5]),(0,[z678,z61,z30,z2,z5]),(0,[z92,z1761,z19,z10,z2])],[(0,[z243,z67,z3,z4,z5]),(0,[z6,z267,z294,z4,z5]),(0,[z10,z2,z3,z236,z409]),(0,[z1306,z19,z30,z31,z4])],[(0,[z80,z6,z2,z81,z5]),(0,[z30,z94,z17,z4,z5]),(0,[z338,z10,z974,z4,z5])]],
   [[(0,[z61,z19,z2,z5,z814]),(0,[z888,z30,z2,z4,z5]),(0,[z645,z10,z31,z4,z5]),(0,[z92,z1722,z19,z10,z2])],[(0,[z213,z2,z354,z4,z5]),(0,[z97,z285,z24,z2,z3])],[(0,[z10,z31,z4,z5,z1542]),(0,[z324,z30,z2,z4,z5]),(0,[z92,z16,z19,z10,z2])],[(0,[z6,z1414,z2,z4,z5]),(0,[z1762,z10,z2,z4,z5]),(0,[z273,z338,z10,z2,z5]),(0,[z61,z19,z30,z2,z5]),(0,[z1493,z19,z30,z4,z5]),(0,[z108,z30,z162,z4,z5])],[(0,[z6,z10,z688,z4,z5]),(0,[z19,z1355,z31,z4,z5])],[(0,[z10,z134,z559,z4,z5])],[(0,[z90,z10,z31,z4,z364]),(0,[z112,z143,z30,z2,z5])],[(0,[z520,z6,z1027,z4,z5]),(0,[z92,z6,z30,z2,z93])],[(0,[z10,z31,z4,z5,z364]),(0,[z30,z86,z175,z4,z5]),(0,[z10,z31,z4,z1763,z5]),(0,[z19,z10,z86,z113,z5])],[(0,[z6,z314,z30,z4,z5]),(0,[z617,z10,z2,z113,z5])],[(0,[z30,z106,z185,z4,z5]),(0,[z315,z30,z86,z4,z5]),(0,[z1613,z10,z31,z4,z5]),(0,[z30,z31,z4,z5,z493]),(0,[z580,z10,z3,z4,z379])],[(0,[z314,z229,z3,z4,z5]),(0,[z1083,z6,z31,z4,z5]),(0,[z34,z31,z13,z4,z5])],[(0,[z302,z684,z134,z4,z5]),(0,[z92,z18,z152,z19,z3])],[(0,[z30,z31,z1182,z4,z5])],[(0,[z6,z30,z74,z4,z5]),(0,[z10,z31,z1348,z4,z5]),(0,[z30,z31,z426,z4,z5]),(0,[z61,z90,z19,z30,z2])],[(0,[z6,z819,z2,z4,z5]),(0,[z61,z90,z10,z2,z13]),(0,[z92,z19,z30,z31,z93]),(0,[z480,z10,z3,z122,z5])]],
   [[(0,[z30,z268,z4,z5,z11]),(0,[z143,z1183,z2,z3,z5]),(0,[z617,z10,z275,z4,z5]),(0,[z126,z10,z2,z113,z5]),(0,[z61,z64,z19,z10,z2])],[(0,[z19,z30,z1193,z4,z5]),(0,[z711,z8,z245,z10,z3])],[(0,[z67,z314,z371,z4,z5]),(0,[z302,z110,z292,z4,z5]),(0,[z8,z30,z2,z175,z5]),(0,[z2,z3,z17,z392,z5]),(0,[z61,z19,z30,z5,z284]),(0,[z92,z18,z394,z2,z3])],[(0,[z67,z314,z53,z4,z5]),(0,[z19,z31,z4,z5,z1408])],[(0,[z6,z10,z31,z4,z336]),(0,[z315,z10,z2,z4,z595])],[(0,[z416,z374,z31,z4,z5]),(0,[z6,z2,z3,z4,z434]),(0,[z112,z64,z6,z10,z2]),(0,[z84,z30,z31,z4,z5]),(0,[z61,z90,z19,z10,z2])],[],[(0,[z6,z387,z2,z4,z5]),(0,[z1353,z47,z3,z4,z5]),(0,[z1232,z30,z2,z4,z5]),(0,[z615,z10,z2,z113,z5])],[(0,[z19,z1641,z31,z4,z5]),(0,[z160,z30,z2,z4,z5])],[(0,[z282,z10,z31,z4,z5]),(0,[z6,z10,z507,z4,z5]),(0,[z10,z294,z177,z4,z5])],[(0,[z1190,z30,z31,z4,z5])],[(0,[z19,z47,z620,z4,z5]),(0,[z10,z134,z323,z4,z5]),(0,[z10,z31,z103,z4,z364]),(0,[z30,z2,z1764,z4,z5]),(0,[z1111,z791,z2,z4,z5]),(0,[z811,z30,z2,z4,z5])],[(0,[z31,z25,z177,z4,z5]),(0,[z19,z2,z3,z4,z434])],[(0,[z61,z90,z19,z10,z31])],[(0,[z19,z187,z2,z3,z876])],[(0,[z1765,z2,z3,z4,z5]),(0,[z6,z34,z31,z4,z5])]],
   [[(0,[z6,z504,z2,z4,z5]),(0,[z1153,z10,z31,z4,z5])],[(0,[z6,z30,z4,z5,z463]),(0,[z6,z1077,z2,z4,z5])],[(0,[z1674,z30,z2,z4,z5]),(0,[z47,z178,z4,z5,z11]),(0,[z19,z30,z4,z1766,z5])],[(0,[z30,z2,z4,z5,z1229]),(0,[z1159,z10,z719,z4,z5]),(0,[z8,z2,z3,z4,z434]),(0,[z129,z10,z31,z4,z5]),(0,[z19,z2,z4,z7,z595])],[(0,[z302,z10,z759,z4,z5]),(0,[z10,z1767,z2,z4,z5]),(0,[z10,z31,z1523,z4,z5])],[(0,[z6,z10,z1768,z4,z5]),(0,[z30,z2,z4,z5,z1150]),(0,[z47,z78,z178,z4,z5]),(0,[z19,z659,z29,z4,z5]),(0,[z19,z86,z3,z4,z434])],[(0,[z1769,z2,z3,z4,z5]),(0,[z6,z10,z861,z4,z5]),(0,[z243,z6,z30,z4,z5]),(0,[z19,z1770,z3,z4,z5]),(0,[z253,z30,z31,z4,z5]),(0,[z19,z34,z31,z4,z5]),(0,[z112,z64,z19,z2,z296])],[(0,[z67,z314,z3,z4,z5]),(0,[z1390,z30,z2,z4,z5]),(0,[z112,z10,z2,z1771,z5]),(0,[z112,z64,z189,z10,z2])],[(0,[z916,z10,z31,z4,z5])],[],[(0,[z6,z10,z1236,z4,z5]),(0,[z6,z1364,z2,z4,z5]),(0,[z6,z10,z70,z4,z5]),(0,[z19,z30,z804,z4,z5]),(0,[z171,z135,z19,z286,z3])],[(0,[z10,z1772,z3,z4,z5]),(0,[z30,z300,z17,z4,z5]),(0,[z188,z31,z13,z4,z5]),(0,[z19,z30,z3,z4,z379]),(0,[z112,z64,z10,z2,z553]),(0,[z10,z2,z103,z4,z1773]),(0,[z703,z1036,z19,z4,z5])],[(0,[z315,z10,z275,z4,z5]),(0,[z30,z2,z4,z361,z5]),(0,[z61,z90,z19,z10,z284])],[(0,[z53,z0,z2,z4,z5]),(0,[z6,z1668,z2,z4,z5]),(0,[z6,z207,z31,z4,z208]),(0,[z8,z34,z31,z4,z5]),(0,[z338,z30,z31,z4,z5]),(0,[z127,z30,z268,z4,z5])],[(0,[z126,z30,z2,z924,z5]),(0,[z19,z10,z138,z4,z1124])],[(0,[z19,z47,z630,z4,z5]),(0,[z6,z622,z3,z4,z5])]],
   [[(0,[z1774,z53,z2,z4,z5]),(0,[z302,z331,z3,z4,z5]),(0,[z6,z187,z31,z4,z5]),(0,[z19,z30,z2,z4,z595])],[],[(0,[z581,z30,z31,z4,z5]),(0,[z127,z30,z31,z4,z5])],[(0,[z19,z30,z625,z4,z5])],[(0,[z6,z30,z37,z4,z38]),(0,[z6,z9,z31,z4,z5]),(0,[z108,z10,z31,z4,z5]),(0,[z1111,z1072,z3,z4,z5]),(0,[z444,z30,z31,z4,z5])],[(0,[z6,z10,z31,z4,z179]),(0,[z338,z10,z294,z4,z5]),(0,[z61,z19,z34,z31,z5])],[(0,[z30,z31,z131,z4,z5]),(0,[z1508,z10,z31,z4,z5]),(0,[z54,z19,z31,z4,z32]),(0,[z19,z31,z1775,z4,z5]),(0,[z19,z10,z162,z4,z595])],[(0,[z19,z117,z2,z392,z5]),(0,[z19,z10,z137,z537,z5])],[(0,[z30,z2,z4,z388,z5]),(0,[z677,z10,z31,z4,z5]),(0,[z112,z64,z48,z10,z2])],[(0,[z6,z2,z962,z4,z5]),(0,[z100,z10,z31,z4,z5])],[(0,[z2,z25,z354,z4,z5]),(0,[z30,z31,z283,z4,z5]),(0,[z440,z30,z2,z4,z5])],[(0,[z610,z10,z31,z4,z5]),(0,[z112,z64,z164,z10,z2])],[(0,[z6,z30,z2,z4,z5]),(0,[z1393,z47,z3,z4,z5]),(0,[z916,z10,z750,z4,z5]),(0,[z108,z31,z4,z5,z359])],[(0,[z348,z77,z2,z4,z5]),(0,[z6,z79,z28,z4,z5]),(0,[z8,z622,z3,z4,z5]),(0,[z19,z10,z560,z3,z876])],[(0,[z30,z300,z4,z5,z11]),(0,[z48,z287,z31,z4,z5]),(0,[z61,z19,z10,z332,z5])],[(0,[z1197,z47,z3,z4,z5]),(0,[z19,z10,z2,z4,z1776])]],
   [[(0,[z1305,z10,z31,z4,z5]),(0,[z30,z268,z17,z4,z5]),(0,[z983,z19,z47,z3,z5]),(0,[z10,z2,z3,z165,z876])],[(0,[z6,z30,z275,z4,z5]),(0,[z30,z31,z4,z5,z452]),(0,[z19,z2,z3,z4,z1777])],[(0,[z30,z2,z175,z4,z5]),(0,[z30,z2,z4,z5,z1254])],[(0,[z67,z2,z905,z4,z5]),(0,[z19,z178,z622,z4,z5]),(0,[z19,z1778,z3,z4,z5])],[(0,[z219,z30,z31,z4,z5]),(0,[z19,z31,z1541,z4,z5]),(0,[z1779,z10,z2,z4,z5]),(0,[z92,z16,z19,z187,z2])],[(0,[z1020,z525,z3,z4,z5])],[(0,[z550,z47,z3,z4,z5]),(0,[z1618,z30,z2,z4,z5]),(0,[z61,z90,z108,z10,z2])],[(0,[z10,z275,z177,z4,z5]),(0,[z143,z152,z10,z3,z5]),(0,[z878,z30,z31,z4,z5]),(0,[z19,z30,z1201,z4,z5])],[(0,[z19,z10,z103,z4,z1322])],[(0,[z19,z1545,z31,z4,z5]),(0,[z30,z2,z4,z5,z1189]),(0,[z739,z30,z2,z4,z5])],[(0,[z928,z6,z2,z4,z5]),(0,[z19,z10,z31,z723,z5]),(0,[z141,z2,z177,z4,z5]),(0,[z2,z3,z4,z5,z1780]),(0,[z19,z2,z144,z4,z954]),(0,[z92,z16,z19,z10,z86]),(0,[z171,z135,z480,z10,z3])],[(0,[z1781,z622,z3,z4,z5]),(0,[z108,z30,z4,z5,z284]),(0,[z546,z928,z3,z4,z5]),(0,[z428,z809,z2,z4,z5])],[(0,[z61,z19,z10,z74,z5])],[(0,[z171,z8,z135,z10,z3]),(0,[z1724,z30,z2,z4,z5]),(0,[z30,z94,z4,z390,z5])],[(0,[z30,z31,z4,z553,z5]),(0,[z112,z470,z19,z10,z2])],[(0,[z30,z2,z354,z4,z5]),(0,[z10,z162,z177,z4,z5])]],
   [[],[(0,[z47,z1182,z178,z4,z5])],[(0,[z10,z31,z1738,z4,z5]),(0,[z47,z178,z17,z4,z5]),(0,[z10,z31,z1560,z4,z5]),(0,[z19,z275,z220,z4,z5])],[(0,[z338,z10,z2,z4,z91]),(0,[z19,z25,z3,z4,z379]),(0,[z217,z1493,z10,z4,z5])],[(0,[z110,z307,z3,z4,z5]),(0,[z315,z30,z2,z4,z364]),(0,[z340,z30,z31,z4,z5]),(0,[z19,z31,z690,z4,z5]),(0,[z39,z19,z31,z4,z5]),(0,[z92,z1036,z16,z19,z2])],[(0,[z546,z30,z980,z4,z5]),(0,[z8,z30,z2,z608,z5]),(0,[z30,z2,z1672,z4,z5]),(0,[z10,z31,z967,z4,z5])],[(0,[z19,z205,z729,z4,z5]),(0,[z1036,z324,z2,z4,z5])],[(0,[z10,z31,z177,z4,z5]),(0,[z6,z10,z735,z4,z5])],[(0,[z480,z30,z31,z4,z5])],[(0,[z542,z10,z31,z4,z5]),(0,[z19,z2,z144,z4,z434]),(0,[z10,z31,z1639,z4,z5]),(0,[z1733,z19,z10,z31,z5])],[(0,[z10,z1772,z134,z4,z5]),(0,[z676,z30,z2,z4,z5])],[(0,[z6,z2,z1541,z4,z5]),(0,[z338,z230,z2,z4,z5]),(0,[z10,z31,z4,z5,z1710])],[(0,[z30,z323,z3,z4,z5]),(0,[z10,z2,z3,z17,z876]),(0,[z338,z31,z25,z4,z5]),(0,[z552,z30,z31,z4,z5]),(0,[z19,z30,z1024,z4,z5])],[(0,[z10,z31,z4,z5,z970]),(0,[z10,z31,z4,z971,z5]),(0,[z61,z10,z31,z5,z11])],[(0,[z19,z47,z1372,z4,z5]),(0,[z110,z559,z3,z4,z5]),(0,[z6,z10,z4,z5,z1413]),(0,[z617,z10,z31,z4,z5]),(0,[z61,z10,z31,z17,z5]),(0,[z112,z30,z2,z236,z5]),(0,[z61,z48,z10,z31,z5]),(0,[z401,z10,z2,z4,z595])],[(0,[z6,z30,z313,z121,z5]),(0,[z2,z13,z220,z4,z5]),(0,[z30,z31,z4,z5,z435])]],
   [[(0,[z19,z30,z1643,z4,z5])],[(0,[z835,z30,z513,z4,z5]),(0,[z6,z30,z181,z4,z5]),(0,[z30,z31,z674,z4,z5]),(0,[z19,z30,z1475,z4,z5])],[(0,[z48,z2,z3,z4,z434]),(0,[z520,z219,z3,z4,z5]),(0,[z937,z19,z30,z4,z5]),(0,[z19,z31,z220,z4,z5])],[(0,[z546,z331,z3,z4,z5])],[(0,[z2,z3,z1782,z4,z5]),(0,[z10,z2,z3,z4,z1783]),(0,[z61,z10,z2,z262,z5]),(0,[z30,z31,z4,z5,z147])],[(0,[z229,z31,z3,z4,z5]),(0,[z126,z10,z31,z4,z5]),(0,[z34,z31,z4,z5,z11]),(0,[z19,z2,z103,z4,z814]),(0,[z829,z10,z31,z4,z5]),(0,[z1460,z646,z2,z4,z5])],[(0,[z6,z31,z4,z58,z5]),(0,[z921,z30,z2,z4,z5])],[(0,[z230,z2,z175,z4,z5]),(0,[z1217,z30,z2,z4,z5]),(0,[z19,z30,z587,z4,z5])],[(0,[z6,z31,z4,z5,z7]),(0,[z47,z1388,z3,z4,z5]),(0,[z19,z1371,z31,z4,z5]),(0,[z579,z10,z31,z4,z5]),(0,[z703,z324,z10,z4,z5])],[(0,[z61,z90,z401,z10,z2])],[(0,[z10,z134,z692,z4,z5]),(0,[z97,z6,z31,z169,z5]),(0,[z1401,z30,z2,z4,z5]),(0,[z92,z16,z328,z10,z2])],[(0,[z128,z10,z31,z4,z5]),(0,[z6,z31,z4,z926,z5])],[(0,[z2,z1784,z3,z4,z5]),(0,[z141,z31,z17,z4,z5]),(0,[z338,z30,z86,z4,z5]),(0,[z19,z31,z4,z5,z1519]),(0,[z44,z88,z3,z4,z5])],[(0,[z10,z31,z4,z5,z1003]),(0,[z761,z2,z3,z4,z434]),(0,[z19,z10,z3,z4,z1785])],[(0,[z30,z2,z1337,z4,z5]),(0,[z574,z2,z220,z4,z5])],[(0,[z957,z348,z2,z4,z5]),(0,[z92,z19,z30,z2,z1172]),(0,[z253,z10,z2,z4,z595])]],
   [[(0,[z1325,z30,z2,z4,z5]),(0,[z6,z30,z679,z4,z5]),(0,[z6,z31,z802,z4,z5]),(0,[z8,z30,z31,z17,z5]),(0,[z153,z370,z31,z4,z5])],[(0,[z19,z387,z31,z4,z5]),(0,[z678,z30,z2,z4,z5]),(0,[z127,z30,z86,z4,z5])],[(0,[z19,z30,z654,z4,z5]),(0,[z10,z494,z31,z4,z5]),(0,[z10,z31,z1786,z4,z5]),(0,[z188,z31,z17,z4,z5]),(0,[z396,z30,z2,z4,z5])],[(0,[z6,z10,z1122,z4,z5]),(0,[z10,z31,z4,z5,z1787]),(0,[z34,z2,z177,z4,z5]),(0,[z10,z2,z3,z11,z876]),(0,[z61,z10,z31,z5,z299])],[(0,[z1774,z2,z3,z4,z5]),(0,[z6,z10,z4,z1522,z5]),(0,[z19,z1081,z31,z4,z5])],[(0,[z302,z30,z134,z4,z5]),(0,[z153,z1383,z3,z4,z5]),(0,[z1477,z10,z31,z4,z5]),(0,[z30,z2,z781,z4,z5]),(0,[z92,z16,z18,z19,z2])],[(0,[z19,z1788,z2,z4,z5]),(0,[z10,z2,z553,z113,z5])],[(0,[z6,z10,z687,z4,z5]),(0,[z19,z141,z2,z113,z5])],[(0,[z67,z880,z3,z4,z5]),(0,[z20,z314,z3,z4,z5]),(0,[z6,z10,z1200,z4,z5]),(0,[z10,z31,z1742,z4,z5]),(0,[z6,z606,z2,z176,z5]),(0,[z468,z30,z31,z4,z5])],[(0,[z334,z229,z3,z4,z5]),(0,[z6,z331,z31,z4,z5]),(0,[z6,z30,z4,z59,z5]),(0,[z6,z2,z220,z4,z5]),(0,[z19,z622,z3,z4,z5])],[(0,[z647,z1084,z3,z4,z5]),(0,[z92,z16,z19,z2,z25]),(0,[z19,z504,z31,z4,z5])],[(0,[z61,z10,z2,z177,z5]),(0,[z891,z1312,z3,z4,z5]),(0,[z1657,z47,z3,z4,z5]),(0,[z1789,z2,z3,z4,z5]),(0,[z34,z31,z4,z5,z299]),(0,[z19,z473,z31,z4,z5]),(0,[z112,z64,z19,z10,z2]),(0,[z112,z64,z1082,z10,z2])],[(0,[z143,z10,z2,z3,z12]),(0,[z92,z16,z19,z10,z560])],[(0,[z61,z19,z30,z2,z103]),(0,[z291,z2,z3,z392,z5]),(0,[z19,z286,z3,z122,z5])],[(0,[z110,z314,z3,z4,z5]),(0,[z10,z413,z185,z4,z5])],[(0,[z6,z10,z947,z4,z5]),(0,[z141,z31,z4,z5,z11]),(0,[z188,z31,z158,z4,z5]),(0,[z676,z10,z729,z4,z5])]],
   [[(0,[z10,z31,z1582,z4,z5]),(0,[z6,z294,z25,z4,z5]),(0,[z19,z322,z31,z4,z5])],[(0,[z10,z3,z1790,z4,z5]),(0,[z1177,z10,z31,z4,z5])],[(0,[z67,z1663,z3,z4,z5]),(0,[z2,z1791,z3,z4,z5]),(0,[z10,z13,z3,z122,z5]),(0,[z993,z880,z3,z4,z5])],[(0,[z67,z639,z53,z4,z5]),(0,[z2,z272,z354,z4,z5]),(0,[z112,z64,z19,z10,z31])],[(0,[z6,z10,z868,z4,z5]),(0,[z10,z31,z4,z5,z1031]),(0,[z19,z30,z1471,z4,z5]),(0,[z19,z30,z2,z113,z5]),(0,[z19,z2,z3,z4,z1792]),(0,[z19,z1364,z31,z4,z5])],[(0,[z243,z19,z30,z4,z5]),(0,[z188,z31,z4,z5,z11])],[(0,[z52,z30,z31,z4,z5]),(0,[z1679,z30,z2,z4,z5])],[(0,[z898,z6,z30,z4,z5]),(0,[z8,z2,z220,z4,z5]),(0,[z10,z3,z17,z4,z379]),(0,[z10,z94,z177,z4,z5]),(0,[z19,z30,z349,z4,z5]),(0,[z30,z291,z31,z4,z5]),(0,[z19,z10,z4,z284,z595])],[(0,[z19,z1793,z2,z4,z5]),(0,[z61,z19,z30,z162,z5])],[(0,[z6,z10,z3,z122,z5]),(0,[z19,z1794,z3,z4,z5]),(0,[z19,z30,z1795,z4,z5]),(0,[z19,z86,z220,z4,z5])],[(0,[z348,z110,z2,z4,z5]),(0,[z30,z22,z4,z5,z11]),(0,[z1796,z10,z2,z4,z5]),(0,[z658,z235,z3,z4,z5]),(0,[z112,z470,z19,z30,z2]),(0,[z600,z30,z31,z4,z5]),(0,[z10,z1797,z3,z4,z5])],[(0,[z6,z79,z258,z4,z5]),(0,[z2,z3,z4,z1798,z5]),(0,[z30,z2,z1274,z4,z5]),(0,[z30,z31,z586,z4,z5]),(0,[z552,z31,z25,z4,z5])],[(0,[z229,z86,z3,z4,z5]),(0,[z19,z1799,z2,z4,z5]),(0,[z10,z1800,z3,z4,z5]),(0,[z19,z10,z3,z1801,z5])],[(0,[z1669,z10,z31,z4,z5]),(0,[z78,z622,z3,z4,z5]),(0,[z50,z748,z3,z4,z5]),(0,[z61,z90,z19,z2,z25])],[(0,[z635,z6,z10,z715,z5]),(0,[z19,z30,z31,z4,z1125]),(0,[z19,z30,z162,z5,z68])],[(0,[z6,z30,z31,z4,z5]),(0,[z8,z1793,z2,z4,z5])]],
   [[(0,[z19,z268,z220,z4,z5]),(0,[z626,z10,z31,z4,z5]),(0,[z19,z10,z3,z122,z5])],[(0,[z47,z178,z426,z4,z5]),(0,[z19,z3,z544,z122,z5]),(0,[z10,z545,z3,z122,z5]),(0,[z61,z19,z9,z2,z5])],[(0,[z6,z30,z4,z23,z5])],[],[(0,[z1802,z2,z3,z4,z5])],[(0,[z6,z267,z2,z4,z5]),(0,[z34,z31,z17,z4,z5]),(0,[z601,z30,z31,z4,z5])],[(0,[z6,z305,z2,z4,z306]),(0,[z92,z16,z394,z10,z2])],[(0,[z67,z348,z2,z4,z5]),(0,[z8,z10,z3,z122,z5])],[],[(0,[z189,z10,z2,z113,z5])],[(0,[z2,z13,z3,z392,z5]),(0,[z348,z2,z25,z4,z5]),(0,[z1005,z30,z2,z4,z5]),(0,[z126,z112,z64,z10,z2])],[(0,[z6,z1280,z2,z4,z5])],[(0,[z19,z117,z2,z1099,z5])],[(0,[z50,z47,z3,z4,z5]),(0,[z1591,z30,z2,z4,z5]),(0,[z928,z6,z31,z4,z5]),(0,[z8,z30,z31,z4,z5]),(0,[z622,z3,z17,z4,z5]),(0,[z19,z31,z3,z392,z5])],[(0,[z10,z2,z13,z4,z595]),(0,[z92,z8,z18,z2,z3]),(0,[z416,z348,z2,z4,z5]),(0,[z10,z3,z4,z435,z379]),(0,[z92,z16,z19,z2,z265])],[(0,[z67,z726,z3,z4,z5]),(0,[z302,z10,z1667,z4,z5]),(0,[z6,z28,z29,z4,z5]),(0,[z787,z10,z31,z4,z5])]],
   [[(0,[z30,z2,z4,z5,z1391]),(0,[z916,z30,z2,z4,z5]),(0,[z61,z90,z19,z10,z86])],[],[(0,[z1290,z10,z31,z4,z5]),(0,[z112,z64,z19,z10,z65])],[(0,[z371,z229,z2,z4,z5]),(0,[z30,z2,z4,z5,z1803]),(0,[z30,z2,z4,z5,z1399])],[(0,[z848,z30,z2,z4,z5]),(0,[z30,z2,z4,z607,z5]),(0,[z6,z10,z729,z4,z5]),(0,[z19,z10,z332,z4,z595])],[(0,[z126,z30,z2,z175,z5]),(0,[z19,z10,z65,z113,z5])],[(0,[z1105,z10,z1475,z4,z5])],[(0,[z957,z6,z2,z4,z5]),(0,[z61,z6,z10,z31,z5]),(0,[z1279,z30,z2,z4,z5]),(0,[z19,z1804,z3,z4,z5]),(0,[z19,z178,z748,z4,z5])],[(0,[z1156,z10,z31,z4,z5]),(0,[z61,z108,z30,z2,z5])],[(0,[z348,z10,z2,z4,z5]),(0,[z30,z2,z140,z4,z5])],[(0,[z6,z30,z2,z4,z155]),(0,[z170,z30,z31,z4,z5]),(0,[z19,z25,z233,z4,z5]),(0,[z120,z10,z31,z4,z5]),(0,[z1805,z10,z2,z113,z5])],[(0,[z372,z10,z31,z4,z364])],[(0,[z53,z706,z2,z4,z5]),(0,[z6,z10,z539,z555,z5])],[(0,[z48,z30,z587,z4,z5])],[(0,[z6,z275,z25,z4,z5]),(0,[z30,z31,z262,z4,z5]),(0,[z10,z31,z1725,z4,z5])],[(0,[z67,z987,z2,z4,z5]),(0,[z10,z2,z13,z113,z5]),(0,[z48,z34,z31,z4,z5]),(0,[z30,z31,z4,z806,z5])]],
   [[(0,[z30,z31,z319,z4,z5]),(0,[z622,z3,z4,z5,z11]),(0,[z19,z30,z1363,z4,z5]),(0,[z30,z1738,z2,z4,z5])],[(0,[z597,z31,z598,z4,z5]),(0,[z302,z451,z3,z4,z5]),(0,[z31,z25,z175,z4,z5]),(0,[z19,z1032,z31,z4,z5]),(0,[z112,z30,z2,z319,z5]),(0,[z80,z19,z31,z81,z5])],[(0,[z302,z1728,z3,z4,z5]),(0,[z10,z3,z4,z11,z379])],[(0,[z53,z2,z909,z4,z5]),(0,[z19,z3,z4,z5,z1806])],[(0,[z19,z10,z1807,z4,z5]),(0,[z180,z10,z31,z4,z5]),(0,[z676,z205,z2,z4,z5])],[(0,[z92,z1808,z19,z10,z2])],[],[(0,[z143,z16,z10,z2,z5]),(0,[z47,z1809,z3,z4,z5]),(0,[z112,z64,z19,z30,z2]),(0,[z19,z1810,z3,z4,z5]),(0,[z711,z19,z10,z137,z5]),(0,[z1811,z10,z2,z4,z5])],[(0,[z217,z30,z2,z4,z5]),(0,[z964,z30,z2,z4,z5]),(0,[z6,z10,z31,z5,z68]),(0,[z112,z64,z10,z2,z13]),(0,[z8,z1032,z31,z4,z5]),(0,[z337,z692,z3,z4,z5]),(0,[z19,z2,z58,z113,z5])],[(0,[z62,z30,z2,z4,z5]),(0,[z1812,z2,z3,z4,z5]),(0,[z993,z987,z2,z4,z5]),(0,[z92,z8,z152,z10,z3]),(0,[z520,z19,z178,z4,z5]),(0,[z30,z268,z586,z4,z5]),(0,[z581,z10,z3,z4,z379])],[(0,[z6,z267,z181,z4,z5]),(0,[z1217,z30,z31,z4,z5]),(0,[z141,z31,z4,z390,z5]),(0,[z19,z1566,z31,z4,z5])],[(0,[z10,z294,z354,z4,z5]),(0,[z6,z10,z414,z4,z5]),(0,[z8,z10,z1807,z4,z5]),(0,[z645,z30,z2,z4,z5])],[(0,[z77,z374,z31,z4,z5]),(0,[z30,z2,z4,z5,z660]),(0,[z112,z1306,z19,z10,z2])],[(0,[z302,z1656,z3,z4,z5]),(0,[z6,z230,z2,z4,z5]),(0,[z315,z10,z31,z4,z5])],[(0,[z6,z31,z25,z4,z5]),(0,[z19,z1352,z31,z4,z5]),(0,[z19,z1077,z31,z4,z5])],[(0,[z48,z622,z3,z4,z5]),(0,[z19,z10,z349,z103,z4])]],
   [[(0,[z153,z130,z31,z4,z5]),(0,[z619,z235,z3,z4,z5]),(0,[z61,z8,z30,z2,z5]),(0,[z645,z10,z868,z4,z5]),(0,[z1626,z10,z31,z4,z5]),(0,[z444,z10,z2,z4,z595])],[(0,[z90,z30,z2,z4,z364]),(0,[z19,z30,z4,z5,z1721]),(0,[z1378,z10,z31,z4,z5]),(0,[z61,z90,z19,z34,z2])],[(0,[z67,z620,z2,z4,z5]),(0,[z6,z491,z2,z4,z5]),(0,[z19,z2,z3,z1813,z5]),(0,[z10,z311,z233,z4,z5])],[(0,[z19,z331,z31,z4,z5]),(0,[z1138,z30,z2,z4,z5]),(0,[z30,z2,z1445,z4,z5]),(0,[z19,z2,z220,z4,z5])],[(0,[z215,z622,z3,z4,z5]),(0,[z112,z1306,z19,z10,z31]),(0,[z19,z1814,z3,z4,z5])],[(0,[z110,z323,z3,z4,z5]),(0,[z6,z141,z31,z4,z5]),(0,[z1815,z10,z2,z3,z5]),(0,[z30,z31,z4,z731,z5]),(0,[z19,z30,z233,z4,z5])],[(0,[z229,z2,z3,z4,z5]),(0,[z6,z2,z4,z5,z1519]),(0,[z10,z31,z103,z4,z91]),(0,[z2,z25,z3,z4,z266])],[(0,[z153,z314,z3,z4,z5]),(0,[z10,z31,z437,z4,z5]),(0,[z1816,z10,z2,z4,z595])],[(0,[z10,z1817,z3,z4,z5]),(0,[z60,z61,z90,z10,z2])],[(0,[z792,z10,z31,z4,z5])],[(0,[z10,z1818,z3,z4,z5]),(0,[z948,z10,z849,z4,z5]),(0,[z1263,z30,z2,z4,z5])],[(0,[z61,z10,z31,z13,z5]),(0,[z10,z31,z864,z4,z5]),(0,[z2,z1819,z3,z4,z5])],[(0,[z6,z2,z1525,z4,z5]),(0,[z19,z141,z31,z4,z5]),(0,[z19,z10,z4,z5,z1820])],[(0,[z19,z31,z161,z4,z5]),(0,[z6,z30,z268,z4,z5]),(0,[z10,z31,z4,z5,z1229]),(0,[z552,z188,z31,z4,z5])],[],[(0,[z6,z30,z2,z4,z336]),(0,[z10,z31,z4,z5,z1150]),(0,[z19,z31,z4,z1821,z5]),(0,[z502,z19,z30,z4,z362])]],
   [[(0,[z6,z809,z2,z4,z5])],[(0,[z314,z909,z3,z4,z5]),(0,[z542,z30,z2,z4,z5]),(0,[z338,z10,z275,z4,z5]),(0,[z112,z64,z19,z211,z2])],[(0,[z108,z34,z31,z4,z5])],[(0,[z8,z141,z31,z4,z5]),(0,[z48,z10,z31,z723,z5])],[(0,[z282,z30,z2,z4,z5]),(0,[z19,z30,z268,z4,z5])],[(0,[z135,z6,z30,z2,z4]),(0,[z19,z30,z1431,z4,z5])],[(0,[z302,z110,z3,z4,z5]),(0,[z6,z30,z334,z4,z5]),(0,[z6,z31,z570,z4,z5]),(0,[z10,z31,z4,z361,z5]),(0,[z19,z47,z1074,z4,z5]),(0,[z24,z30,z31,z4,z5]),(0,[z19,z10,z145,z122,z5])],[],[(0,[z1217,z47,z178,z4,z5]),(0,[z328,z30,z31,z4,z5]),(0,[z19,z1452,z31,z4,z5]),(0,[z92,z657,z16,z19,z10])],[(0,[z19,z30,z31,z4,z5]),(0,[z1822,z10,z2,z4,z5]),(0,[z6,z205,z2,z4,z5])],[(0,[z6,z10,z294,z4,z5]),(0,[z1190,z47,z3,z4,z5]),(0,[z1053,z10,z31,z4,z5]),(0,[z10,z2,z113,z1823,z5])],[(0,[z67,z53,z2,z4,z5]),(0,[z302,z724,z3,z4,z5]),(0,[z8,z30,z268,z4,z5]),(0,[z30,z2,z3,z4,z266]),(0,[z1153,z30,z2,z4,z5]),(0,[z1688,z47,z3,z4,z5]),(0,[z1105,z10,z31,z4,z5])],[(0,[z10,z275,z175,z4,z5]),(0,[z1036,z6,z2,z4,z5]),(0,[z315,z10,z892,z4,z5]),(0,[z10,z2,z262,z723,z5])],[(0,[z135,z19,z30,z31,z4]),(0,[z204,z10,z31,z4,z5]),(0,[z10,z3,z146,z122,z5])],[(0,[z348,z314,z10,z4,z5]),(0,[z105,z30,z513,z4,z5]),(0,[z30,z1378,z2,z4,z5]),(0,[z6,z31,z4,z5,z265]),(0,[z129,z30,z2,z4,z5]),(0,[z19,z30,z289,z4,z5])],[(0,[z67,z791,z2,z4,z5]),(0,[z143,z30,z31,z4,z5])]],
   [[(0,[z64,z6,z30,z2,z4]),(0,[z48,z30,z31,z4,z11]),(0,[z10,z1824,z3,z4,z5])],[(0,[z394,z30,z31,z4,z5]),(0,[z19,z2,z4,z434,z89]),(0,[z678,z61,z90,z10,z2])],[(0,[z19,z1449,z31,z4,z5]),(0,[z10,z31,z4,z388,z5]),(0,[z19,z10,z138,z4,z379])],[(0,[z234,z30,z31,z4,z5]),(0,[z1308,z10,z31,z4,z5])],[(0,[z6,z2,z161,z4,z5]),(0,[z92,z16,z10,z2,z11]),(0,[z30,z31,z4,z5,z915]),(0,[z19,z31,z4,z5,z1825])],[(0,[z30,z2,z4,z5,z603])],[(0,[z472,z30,z31,z4,z5]),(0,[z92,z703,z16,z19,z10])],[(0,[z285,z6,z30,z2,z4]),(0,[z6,z139,z31,z114,z5]),(0,[z60,z61,z10,z31,z5])],[(0,[z6,z267,z31,z4,z5]),(0,[z64,z19,z30,z31,z4])],[],[],[(0,[z19,z944,z31,z4,z5]),(0,[z360,z451,z3,z4,z5]),(0,[z92,z16,z10,z2,z165])],[(0,[z10,z31,z175,z4,z5]),(0,[z10,z31,z4,z5,z1254]),(0,[z18,z6,z31,z4,z5])],[(0,[z78,z30,z31,z4,z5])],[(0,[z703,z6,z10,z4,z5])],[(0,[z108,z30,z2,z4,z5]),(0,[z30,z2,z698,z4,z5]),(0,[z285,z19,z30,z31,z4])]],
   [[(0,[z6,z47,z178,z4,z5]),(0,[z6,z30,z2,z4,z179]),(0,[z218,z31,z13,z4,z5])],[(0,[z19,z2,z4,z5,z1826])],[(0,[z30,z2,z4,z1412,z5])],[(0,[z10,z31,z4,z5,z1189]),(0,[z677,z30,z2,z4,z5]),(0,[z19,z30,z274,z4,z203])],[(0,[z100,z30,z2,z4,z5])],[(0,[z6,z30,z828,z4,z5]),(0,[z6,z30,z4,z157,z5]),(0,[z47,z3,z123,z4,z5])],[(0,[z6,z57,z2,z4,z5]),(0,[z48,z10,z31,z4,z1214]),(0,[z610,z30,z2,z4,z5]),(0,[z1167,z30,z2,z4,z5])],[(0,[z6,z2,z3,z392,z5]),(0,[z61,z90,z10,z2,z11]),(0,[z19,z47,z178,z4,z5])],[(0,[z53,z229,z2,z4,z5]),(0,[z67,z1072,z3,z4,z5]),(0,[z126,z10,z735,z4,z5]),(0,[z1352,z31,z17,z4,z5]),(0,[z19,z651,z31,z4,z5])],[(0,[z261,z6,z31,z4,z248]),(0,[z1306,z6,z10,z31,z4]),(0,[z10,z31,z354,z4,z5]),(0,[z520,z1190,z3,z4,z5])],[(0,[z338,z1014,z2,z4,z5]),(0,[z112,z19,z2,z1549,z5]),(0,[z1396,z19,z30,z2,z5])],[(0,[z19,z10,z1827,z4,z5]),(0,[z1305,z30,z2,z4,z5]),(0,[z24,z2,z3,z392,z5])],[(0,[z6,z10,z1193,z4,z5]),(0,[z315,z10,z31,z4,z844]),(0,[z348,z10,z31,z4,z5]),(0,[z261,z19,z31,z4,z32]),(0,[z61,z19,z10,z2,z1110]),(0,[z428,z10,z31,z4,z5])],[(0,[z314,z0,z3,z4,z5]),(0,[z19,z1828,z2,z4,z5]),(0,[z30,z31,z4,z5,z364]),(0,[z10,z2,z4,z5,z1829]),(0,[z19,z446,z3,z392,z5]),(0,[z498,z19,z446,z3,z5]),(0,[z180,z592,z2,z4,z5])],[(0,[z1493,z6,z10,z4,z5]),(0,[z8,z47,z178,z4,z5]),(0,[z1830,z10,z2,z4,z5]),(0,[z346,z30,z96,z4,z5]),(0,[z19,z2,z3,z392,z5]),(0,[z16,z19,z10,z2,z876])],[(0,[z10,z31,z1672,z4,z5]),(0,[z92,z16,z19,z10,z40])]],
   [[(0,[z30,z2,z777,z4,z5]),(0,[z6,z446,z30,z4,z5]),(0,[z6,z30,z94,z4,z5]),(0,[z6,z188,z31,z4,z5]),(0,[z617,z31,z4,z58,z5]),(0,[z678,z61,z10,z31,z5]),(0,[z264,z10,z31,z4,z5])],[(0,[z2,z858,z598,z4,z5]),(0,[z112,z10,z31,z175,z5])],[(0,[z19,z30,z549,z4,z5]),(0,[z1711,z10,z31,z4,z5]),(0,[z19,z10,z137,z122,z5])],[(0,[z30,z2,z193,z175,z5]),(0,[z19,z30,z4,z5,z411]),(0,[z61,z19,z30,z86,z5])],[(0,[z20,z893,z2,z4,z5]),(0,[z19,z30,z31,z4,z155]),(0,[z112,z19,z10,z349,z5])],[(0,[z302,z110,z134,z4,z5]),(0,[z19,z30,z2,z723,z5]),(0,[z8,z2,z3,z392,z5]),(0,[z1615,z30,z2,z4,z5]),(0,[z19,z10,z4,z379,z163])],[(0,[z61,z19,z10,z31,z5]),(0,[z112,z64,z19,z10,z86])],[(0,[z110,z692,z3,z4,z5]),(0,[z6,z760,z2,z4,z5]),(0,[z19,z30,z94,z4,z5]),(0,[z19,z86,z3,z392,z5])],[(0,[z315,z819,z2,z4,z5]),(0,[z19,z139,z31,z176,z5]),(0,[z234,z2,z3,z392,z5]),(0,[z19,z10,z3,z1831,z5])],[(0,[z153,z1,z31,z4,z5]),(0,[z1238,z10,z31,z4,z5]),(0,[z706,z2,z1261,z4,z5]),(0,[z112,z143,z10,z31,z5]),(0,[z48,z2,z220,z4,z5]),(0,[z19,z30,z4,z422,z5])],[(0,[z6,z30,z560,z4,z5]),(0,[z92,z6,z10,z31,z93]),(0,[z10,z2,z3,z4,z1832]),(0,[z19,z679,z220,z4,z5]),(0,[z19,z2,z4,z1833,z5])],[(0,[z6,z30,z15,z4,z5])],[(0,[z30,z31,z311,z4,z5]),(0,[z62,z30,z31,z4,z5]),(0,[z19,z10,z3,z4,z1834])],[(0,[z267,z2,z177,z4,z5]),(0,[z2,z220,z17,z4,z5]),(0,[z61,z90,z10,z2,z299])],[(0,[z8,z30,z94,z4,z5]),(0,[z8,z188,z31,z4,z5]),(0,[z132,z30,z31,z4,z11]),(0,[z622,z426,z3,z4,z5]),(0,[z1381,z30,z2,z4,z5])],[(0,[z10,z13,z3,z4,z379]),(0,[z30,z1416,z17,z4,z5]),(0,[z19,z2,z4,z359,z595])]],
   [[(0,[z1460,z10,z31,z4,z5]),(0,[z6,z31,z272,z4,z5]),(0,[z10,z2,z4,z11,z595]),(0,[z61,z19,z10,z5,z1322])],[(0,[z44,z314,z3,z4,z5]),(0,[z6,z30,z86,z4,z5]),(0,[z6,z708,z31,z4,z5]),(0,[z19,z47,z1151,z4,z5]),(0,[z803,z10,z31,z4,z5])],[(0,[z712,z10,z31,z4,z5])],[(0,[z19,z2,z25,z4,z595]),(0,[z19,z31,z959,z4,z5])],[(0,[z30,z494,z2,z4,z5]),(0,[z702,z10,z31,z4,z5])],[(0,[z6,z294,z272,z4,z5]),(0,[z19,z606,z31,z176,z5]),(0,[z704,z10,z31,z4,z5])],[(0,[z6,z10,z3,z4,z379]),(0,[z61,z19,z10,z275,z5]),(0,[z19,z10,z3,z4,z1835])],[(0,[z30,z2,z1466,z4,z5])],[(0,[z30,z2,z4,z5,z821]),(0,[z61,z30,z2,z5,z11]),(0,[z166,z10,z3,z122,z5])],[(0,[z6,z646,z2,z4,z5]),(0,[z617,z30,z2,z4,z5]),(0,[z61,z30,z2,z17,z5]),(0,[z48,z10,z3,z122,z5]),(0,[z30,z31,z4,z5,z866])],[(0,[z48,z30,z268,z4,z5])],[(0,[z1836,z2,z3,z4,z5]),(0,[z323,z25,z3,z4,z5]),(0,[z19,z10,z1837,z4,z5]),(0,[z6,z10,z2,z4,z595]),(0,[z132,z10,z31,z4,z364]),(0,[z19,z10,z4,z1838,z5])],[(0,[z928,z302,z3,z4,z5]),(0,[z6,z27,z2,z4,z5]),(0,[z92,z8,z16,z10,z2]),(0,[z19,z491,z31,z4,z5]),(0,[z19,z1364,z507,z4,z5])],[(0,[z19,z10,z3,z4,z379])],[(0,[z50,z525,z3,z4,z5])],[(0,[z338,z10,z31,z4,z5]),(0,[z48,z30,z31,z4,z5]),(0,[z10,z31,z781,z4,z5])]],
   [[(0,[z126,z30,z2,z4,z5]),(0,[z829,z30,z2,z4,z5]),(0,[z10,z86,z354,z4,z5]),(0,[z2,z220,z4,z5,z11]),(0,[z128,z2,z220,z4,z5]),(0,[z112,z64,z19,z10,z74])],[(0,[z973,z10,z31,z4,z5])],[(0,[z19,z10,z2,z4,z595])],[(0,[z372,z30,z2,z4,z364]),(0,[z451,z307,z3,z4,z5]),(0,[z19,z1748,z178,z4,z5])],[(0,[z8,z10,z3,z4,z379]),(0,[z215,z30,z31,z4,z5]),(0,[z97,z285,z19,z446,z3]),(0,[z61,z90,z444,z10,z2])],[(0,[z6,z1319,z2,z4,z5]),(0,[z622,z13,z3,z4,z5])],[(0,[z67,z836,z3,z4,z5]),(0,[z77,z31,z858,z4,z5]),(0,[z6,z30,z300,z4,z5]),(0,[z575,z2,z3,z4,z434])],[(0,[z6,z267,z86,z4,z5]),(0,[z338,z34,z2,z4,z5])],[(0,[z171,z6,z30,z172,z5]),(0,[z10,z2,z17,z4,z595])],[(0,[z10,z1839,z3,z4,z5]),(0,[z6,z30,z851,z4,z5]),(0,[z8,z10,z2,z4,z595])],[(0,[z19,z10,z1840,z4,z5]),(0,[z887,z260,z31,z4,z5]),(0,[z761,z30,z31,z4,z5]),(0,[z19,z809,z31,z4,z5]),(0,[z92,z1237,z16,z10,z2])],[(0,[z1040,z10,z31,z4,z5]),(0,[z1749,z47,z3,z4,z5]),(0,[z19,z30,z845,z4,z5]),(0,[z19,z1281,z31,z4,z5])],[(0,[z20,z53,z2,z4,z5]),(0,[z10,z1841,z3,z4,z5]),(0,[z30,z2,z4,z5,z1489]),(0,[z48,z30,z31,z4,z149])],[(0,[z19,z30,z300,z4,z5]),(0,[z143,z18,z2,z3,z5])],[(0,[z30,z2,z103,z4,z364]),(0,[z1443,z10,z31,z4,z5]),(0,[z534,z30,z31,z4,z5]),(0,[z61,z30,z2,z5,z299]),(0,[z19,z30,z507,z4,z5])],[(0,[z966,z30,z31,z4,z5])]],
   [[(0,[z48,z10,z31,z4,z364]),(0,[z10,z2,z1842,z4,z5]),(0,[z2,z3,z17,z4,z434]),(0,[z19,z30,z750,z4,z5]),(0,[z135,z19,z10,z3,z122])],[(0,[z6,z30,z2,z4,z807])],[(0,[z110,z53,z2,z4,z5]),(0,[z312,z10,z31,z4,z5]),(0,[z18,z19,z2,z3,z876])],[(0,[z6,z10,z275,z4,z5]),(0,[z245,z6,z30,z4,z192]),(0,[z19,z305,z31,z4,z306])],[(0,[z8,z30,z300,z4,z5])],[(0,[z10,z716,z177,z4,z5]),(0,[z10,z31,z1274,z4,z5])],[(0,[z6,z10,z31,z4,z1125]),(0,[z219,z10,z31,z4,z5]),(0,[z112,z64,z19,z2,z25]),(0,[z19,z188,z233,z4,z5])],[(0,[z2,z3,z4,z452,z434])],[(0,[z6,z31,z1057,z4,z5]),(0,[z92,z16,z10,z2,z17]),(0,[z19,z1612,z30,z4,z5])],[(0,[z10,z2,z262,z4,z364]),(0,[z6,z31,z4,z5,z1134]),(0,[z10,z2,z17,z113,z5])],[(0,[z50,z622,z3,z4,z5]),(0,[z552,z10,z233,z4,z5])],[(0,[z19,z30,z861,z4,z5])],[(0,[z6,z31,z4,z5,z159]),(0,[z10,z1843,z2,z4,z5])],[(0,[z957,z6,z31,z4,z5]),(0,[z30,z162,z13,z4,z5]),(0,[z143,z1332,z10,z2,z5]),(0,[z1351,z10,z31,z4,z5])],[(0,[z245,z19,z30,z4,z362])],[(0,[z19,z30,z1236,z4,z5])]],
   [[(0,[z835,z348,z10,z4,z5]),(0,[z19,z31,z4,z5,z51]),(0,[z19,z36,z3,z4,z379]),(0,[z19,z211,z2,z113,z5])],[(0,[z948,z110,z3,z4,z5]),(0,[z54,z6,z2,z4,z32]),(0,[z584,z30,z31,z4,z5])],[(0,[z108,z30,z31,z4,z5]),(0,[z19,z233,z802,z4,z5])],[(0,[z48,z1828,z2,z4,z5])],[(0,[z48,z2,z3,z392,z5]),(0,[z860,z10,z31,z4,z5]),(0,[z642,z30,z31,z4,z5]),(0,[z19,z186,z220,z4,z5]),(0,[z428,z10,z289,z4,z5])],[(0,[z30,z31,z13,z4,z5]),(0,[z10,z3,z4,z5,z1844]),(0,[z19,z30,z1188,z4,z5])],[(0,[z6,z95,z599,z4,z5]),(0,[z112,z19,z1077,z2,z5]),(0,[z19,z230,z233,z4,z5])],[(0,[z324,z10,z31,z4,z5]),(0,[z1311,z1104,z3,z4,z5]),(0,[z219,z47,z3,z4,z5]),(0,[z170,z10,z2,z113,z5])],[(0,[z30,z2,z4,z1845,z5]),(0,[z243,z348,z10,z4,z5]),(0,[z19,z10,z74,z113,z5])],[(0,[z152,z19,z10,z3,z876])],[(0,[z10,z31,z4,z5,z1391]),(0,[z592,z6,z2,z4,z5]),(0,[z218,z31,z4,z5,z11]),(0,[z872,z10,z31,z4,z5]),(0,[z19,z188,z31,z4,z5]),(0,[z61,z19,z10,z2,z595])],[(0,[z61,z90,z10,z2,z17]),(0,[z143,z573,z10,z3,z5]),(0,[z48,z30,z2,z723,z5]),(0,[z520,z50,z3,z4,z5]),(0,[z62,z30,z86,z4,z5])],[(0,[z546,z110,z3,z4,z5]),(0,[z6,z10,z1475,z4,z5]),(0,[z30,z31,z177,z4,z5]),(0,[z755,z2,z177,z4,z5]),(0,[z10,z31,z4,z5,z1397])],[(0,[z836,z6,z10,z4,z5]),(0,[z10,z31,z4,z5,z1399]),(0,[z338,z10,z94,z4,z5]),(0,[z19,z3,z157,z392,z5])],[(0,[z552,z10,z31,z4,z5]),(0,[z10,z31,z4,z607,z5]),(0,[z19,z47,z1741,z4,z5])],[]],
   [[(0,[z6,z30,z162,z4,z5]),(0,[z6,z30,z4,z5,z644]),(0,[z19,z10,z2,z1846,z5])],[(0,[z546,z30,z21,z4,z5])],[(0,[z346,z30,z106,z4,z5]),(0,[z6,z31,z4,z296,z5])],[(0,[z360,z110,z3,z4,z5]),(0,[z30,z2,z805,z4,z5]),(0,[z6,z230,z31,z4,z5]),(0,[z10,z31,z140,z4,z5]),(0,[z488,z30,z2,z4,z5]),(0,[z30,z31,z914,z4,z5])],[],[(0,[z48,z141,z31,z4,z5]),(0,[z128,z275,z25,z4,z5])],[(0,[z152,z6,z30,z4,z5]),(0,[z6,z564,z2,z4,z5]),(0,[z617,z30,z4,z59,z5])],[(0,[z8,z10,z31,z175,z5]),(0,[z112,z8,z64,z10,z2]),(0,[z19,z30,z162,z4,z5])],[(0,[z30,z2,z4,z5,z1542]),(0,[z47,z1369,z3,z4,z5]),(0,[z84,z2,z3,z4,z434]),(0,[z92,z16,z19,z353,z2])],[(0,[z92,z16,z6,z10,z2]),(0,[z285,z19,z2,z3,z392])],[(0,[z787,z30,z2,z4,z5]),(0,[z10,z2,z354,z4,z5])],[(0,[z10,z31,z1336,z4,z5]),(0,[z2,z3,z4,z11,z434]),(0,[z61,z48,z30,z2,z5])],[(0,[z19,z30,z688,z4,z5]),(0,[z19,z30,z1620,z4,z5])],[(0,[z6,z30,z4,z5,z458]),(0,[z6,z10,z816,z4,z5]),(0,[z1290,z30,z2,z4,z5]),(0,[z19,z34,z31,z5,z68])],[(0,[z30,z2,z4,z5,z364]),(0,[z8,z30,z162,z4,z5])],[(0,[z126,z31,z25,z4,z5]),(0,[z112,z10,z2,z1847,z5]),(0,[z10,z2,z136,z113,z5])]],
   [[],[(0,[z166,z30,z31,z4,z5])],[(0,[z6,z110,z31,z4,z5]),(0,[z10,z233,z17,z4,z5]),(0,[z61,z19,z230,z2,z5])],[(0,[z1159,z724,z3,z4,z5]),(0,[z19,z47,z118,z4,z5]),(0,[z1156,z30,z2,z4,z5]),(0,[z288,z30,z31,z4,z5])],[(0,[z30,z2,z1348,z4,z5])],[(0,[z120,z30,z2,z4,z5]),(0,[z128,z31,z25,z4,z5])],[(0,[z520,z6,z235,z4,z5]),(0,[z10,z13,z233,z4,z5]),(0,[z19,z30,z56,z4,z5])],[(0,[z10,z323,z3,z4,z5]),(0,[z302,z10,z134,z4,z5]),(0,[z30,z86,z4,z5,z364]),(0,[z6,z30,z4,z5,z14]),(0,[z30,z31,z249,z4,z5])],[(0,[z97,z886,z2,z3,z5]),(0,[z61,z108,z10,z31,z5])],[(0,[z6,z10,z4,z5,z1721]),(0,[z112,z1543,z10,z2,z5]),(0,[z19,z1476,z31,z4,z5])],[(0,[z10,z1848,z3,z4,z5]),(0,[z85,z30,z31,z4,z5]),(0,[z704,z10,z507,z4,z5])],[(0,[z6,z218,z31,z4,z5]),(0,[z108,z10,z31,z5,z68])],[(0,[z30,z1288,z2,z4,z5]),(0,[z61,z90,z6,z10,z2]),(0,[z19,z30,z31,z4,z336]),(0,[z617,z30,z31,z4,z5]),(0,[z19,z936,z31,z4,z5])],[(0,[z6,z10,z233,z4,z5]),(0,[z6,z2,z959,z4,z5]),(0,[z19,z10,z31,z1102,z5]),(0,[z1849,z10,z2,z4,z5])],[(0,[z10,z2,z283,z175,z5]),(0,[z6,z286,z31,z4,z5]),(0,[z19,z31,z1690,z4,z5]),(0,[z48,z30,z2,z4,z1214]),(0,[z19,z2,z3,z1850,z5]),(0,[z206,z30,z31,z4,z5]),(0,[z19,z1077,z2,z103,z4])],[(0,[z180,z30,z2,z4,z5]),(0,[z6,z10,z2,z113,z5]),(0,[z10,z233,z158,z4,z5])]],
   [[(0,[z30,z2,z4,z5,z970]),(0,[z0,z88,z3,z4,z5]),(0,[z108,z230,z2,z4,z5]),(0,[z61,z19,z10,z507,z5])],[(0,[z67,z53,z31,z4,z5]),(0,[z108,z31,z25,z4,z5]),(0,[z10,z2,z4,z147,z595])],[(0,[z19,z218,z31,z4,z5]),(0,[z6,z10,z349,z4,z5]),(0,[z97,z8,z285,z2,z3]),(0,[z237,z30,z31,z4,z5]),(0,[z92,z19,z10,z31,z1172]),(0,[z19,z809,z289,z4,z5])],[(0,[z126,z30,z31,z4,z5]),(0,[z126,z10,z31,z924,z5]),(0,[z6,z30,z2,z5,z68]),(0,[z30,z86,z177,z4,z5]),(0,[z50,z664,z3,z4,z5]),(0,[z19,z646,z31,z4,z5]),(0,[z30,z31,z4,z146,z5]),(0,[z19,z30,z4,z5,z1413]),(0,[z19,z3,z4,z434,z14])],[(0,[z20,z1318,z3,z4,z5])],[(0,[z67,z53,z334,z4,z5]),(0,[z30,z94,z13,z4,z5]),(0,[z10,z2,z177,z319,z5]),(0,[z10,z233,z4,z5,z11]),(0,[z19,z10,z31,z4,z595])],[(0,[z10,z2,z3,z4,z1851]),(0,[z47,z3,z4,z5,z485]),(0,[z19,z205,z31,z4,z5]),(0,[z19,z10,z2,z113,z5])],[(0,[z498,z8,z261,z2,z3]),(0,[z348,z47,z235,z4,z5])],[(0,[z315,z30,z2,z4,z5]),(0,[z6,z353,z31,z4,z5]),(0,[z19,z525,z178,z4,z5]),(0,[z1439,z10,z31,z4,z5])],[(0,[z957,z302,z3,z4,z5]),(0,[z112,z30,z2,z175,z5]),(0,[z6,z30,z4,z65,z5]),(0,[z8,z218,z31,z4,z5]),(0,[z128,z30,z31,z4,z5])],[(0,[z1217,z47,z3,z4,z5]),(0,[z30,z2,z1523,z4,z5]),(0,[z218,z31,z17,z4,z5]),(0,[z1000,z948,z10,z3,z5]),(0,[z572,z30,z31,z4,z5]),(0,[z615,z30,z31,z4,z5]),(0,[z92,z324,z16,z10,z2])],[(0,[z153,z53,z2,z4,z5]),(0,[z314,z10,z134,z4,z5]),(0,[z6,z1641,z2,z4,z5]),(0,[z8,z10,z233,z4,z5]),(0,[z704,z1364,z2,z4,z5])],[(0,[z92,z16,z48,z10,z2]),(0,[z64,z19,z10,z2,z113])],[(0,[z6,z10,z1431,z4,z5]),(0,[z8,z10,z2,z113,z5])],[(0,[z10,z3,z122,z5,z11]),(0,[z348,z10,z86,z4,z5]),(0,[z92,z1060,z16,z19,z2])],[(0,[z1852,z2,z3,z4,z5]),(0,[z304,z30,z2,z4,z5]),(0,[z440,z10,z31,z4,z5])]],
   [[(0,[z243,z6,z10,z4,z5]),(0,[z48,z47,z178,z4,z5]),(0,[z61,z19,z10,z31,z103]),(0,[z10,z2,z103,z4,z1853])],[(0,[z6,z10,z31,z4,z5]),(0,[z108,z30,z86,z4,z5]),(0,[z1176,z30,z2,z4,z5]),(0,[z865,z10,z31,z4,z5])],[(0,[z19,z30,z1416,z4,z5])],[(0,[z6,z247,z659,z4,z5]),(0,[z19,z453,z622,z4,z5])],[(0,[z48,z10,z1827,z4,z5])],[(0,[z10,z31,z3,z4,z266]),(0,[z215,z47,z178,z4,z5])],[(0,[z6,z31,z684,z4,z5]),(0,[z61,z30,z2,z13,z5]),(0,[z61,z10,z2,z283,z5])],[(0,[z19,z10,z4,z644,z595])],[(0,[z642,z10,z3,z4,z379])],[],[(0,[z1687,z47,z3,z4,z5])],[(0,[z1618,z10,z31,z4,z5]),(0,[z19,z30,z31,z4,z807])],[(0,[z19,z30,z687,z4,z5])],[(0,[z19,z1026,z31,z4,z5]),(0,[z171,z911,z10,z3,z5]),(0,[z19,z30,z31,z4,z179])],[(0,[z739,z10,z31,z4,z5]),(0,[z6,z211,z31,z4,z5]),(0,[z462,z47,z3,z4,z5]),(0,[z1036,z19,z31,z4,z5])],[(0,[z218,z300,z13,z4,z5]),(0,[z61,z90,z48,z10,z2]),(0,[z10,z31,z4,z5,z603]),(0,[z10,z2,z131,z4,z595])]],
   [[(0,[z48,z30,z94,z4,z5]),(0,[z48,z188,z31,z4,z5]),(0,[z30,z1204,z31,z4,z5])],[],[(0,[z6,z230,z86,z4,z5]),(0,[z10,z3,z4,z1854,z5]),(0,[z19,z47,z613,z4,z5]),(0,[z92,z1093,z19,z10,z2])],[(0,[z30,z2,z4,z931,z5]),(0,[z635,z19,z30,z715,z5]),(0,[z19,z57,z31,z4,z5])],[(0,[z19,z30,z947,z4,z5]),(0,[z6,z2,z1855,z4,z5]),(0,[z19,z30,z252,z4,z5])],[(0,[z1856,z2,z3,z4,z5]),(0,[z6,z10,z826,z4,z5]),(0,[z6,z30,z40,z4,z5]),(0,[z1053,z30,z2,z4,z5])],[(0,[z6,z30,z639,z4,z5]),(0,[z1105,z30,z2,z4,z5])],[(0,[z30,z2,z4,z5,z1031]),(0,[z10,z2,z3,z4,z1857])],[(0,[z470,z6,z30,z2,z4]),(0,[z6,z30,z4,z5,z284]),(0,[z10,z300,z354,z4,z5]),(0,[z129,z57,z2,z4,z5])],[(0,[z315,z10,z31,z4,z364]),(0,[z30,z31,z4,z5,z12]),(0,[z30,z31,z158,z4,z5]),(0,[z19,z30,z868,z4,z5]),(0,[z10,z31,z698,z4,z5])],[(0,[z546,z10,z134,z4,z5]),(0,[z302,z348,z10,z4,z5]),(0,[z6,z2,z4,z5,z51]),(0,[z8,z10,z31,z608,z5]),(0,[z617,z30,z94,z4,z5]),(0,[z617,z230,z2,z4,z5])],[(0,[z302,z10,z719,z4,z5]),(0,[z6,z30,z186,z4,z5]),(0,[z6,z10,z1363,z4,z5]),(0,[z30,z31,z545,z4,z5]),(0,[z617,z31,z25,z4,z5]),(0,[z92,z16,z19,z10,z458])],[(0,[z127,z30,z2,z4,z5]),(0,[z957,z19,z31,z4,z5]),(0,[z10,z31,z4,z1412,z5]),(0,[z92,z16,z288,z10,z2])],[(0,[z105,z30,z413,z4,z5]),(0,[z30,z31,z4,z5,z409]),(0,[z19,z31,z4,z1242,z5])],[(0,[z19,z30,z3,z122,z5]),(0,[z1308,z30,z2,z4,z5])],[(0,[z676,z10,z31,z4,z5]),(0,[z30,z31,z4,z5,z11]),(0,[z1327,z30,z2,z4,z5]),(0,[z61,z19,z31,z25,z5]),(0,[z61,z90,z19,z2,z359])]]]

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
theorem pa2 : chunkB SA 2 ((parents.drop 13).take 7) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa3 : chunkB SA 2 ((parents.drop 20).take 7) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa4 : chunkB SA 2 ((parents.drop 27).take 6) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa5 : chunkB SA 2 ((parents.drop 33).take 7) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa6 : chunkB SA 2 ((parents.drop 40).take 6) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa7 : chunkB SA 2 ((parents.drop 46).take 6) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa8 : chunkB SA 2 ((parents.drop 52).take 7) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa9 : chunkB SA 2 ((parents.drop 59).take 6) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa10 : chunkB SA 2 ((parents.drop 65).take 5) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem paend : ((parents.drop 70)).isEmpty = true := by
  decide +kernel

theorem windowsA : windowsG (chunkB SA 2) parents 0 [8, 5, 7, 7, 6, 7, 6, 6, 7, 6, 5] = true :=
  windowsG_cons pa0 (windowsG_cons pa1 (windowsG_cons pa2 (windowsG_cons pa3 (windowsG_cons pa4 (windowsG_cons pa5 (windowsG_cons pa6 (windowsG_cons pa7 (windowsG_cons pa8 (windowsG_cons pa9 (windowsG_cons pa10 (windowsG_nil paend)))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 629) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 629).take 631) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1260).take 630) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1890).take 632) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb4 : chunkB SB 1 ((bkA.flatten.flatten.drop 2522).take 630) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb5 : chunkB SB 1 ((bkA.flatten.flatten.drop 3152).take 638) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb6 : chunkB SB 1 ((bkA.flatten.flatten.drop 3790).take 634) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb7 : chunkB SB 1 ((bkA.flatten.flatten.drop 4424).take 297) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 4721)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [629, 631, 630, 632, 630, 638, 634, 297] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_cons pb4 (windowsG_cons pb5 (windowsG_cons pb6 (windowsG_cons pb7 (windowsG_nil pbend))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 4 ((bkB.flatten.drop 0).take 208).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 4 ((bkB.flatten.drop 208).take 192).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 4 ((bkB.flatten.drop 400).take 112).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 4 bkB.flatten 0 [208, 192, 112] = true :=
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

end PEqualNP.Outside.L_meta_83301

theorem PEqualNP.Outside.L_meta_83301 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3903367304 * 2 ^ 32 + 3901261960) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3903367304 * 2 ^ 32 + 3901261960) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_83301.solve