import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88533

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
  Nat.testBit (4008372936 * 2 ^ 32 + 4006142144) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x0100662b8cc38e3c#64 ++ 0x3f44fe7f9dc79e7c#64 : BitVec 128),
   (0x4019109834583685#64 ++ 0xffbb1198fe78ff8f#64 : BitVec 128),
   (0x80c2e160c380c15a#64 ++ 0xeec3e1e0e380e3ff#64 : BitVec 128),
   (0x02ec01dd036d03e0#64 ++ 0x37fc01ff03ff03f0#64 : BitVec 128),
   (0x08f7ba0003b6f800#64 ++ 0x3bfffe0003fffc00#64 : BitVec 128),
   (0x04ffddf6f8000000#64 ++ 0x3cfffffffc000000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [7, 11]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [13, 4]⟩, ⟨.or, [12, 14]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x00f7dc2288000000 0x3cfffe7f9c000000

def z1 : W := mkw 0x0100662b8cc38e3c 0x3f44fe7f9dc79e7c

def z2 : W := mkw 0x02ec01dd036d03e0 0x37fc01ff03ff03f0

def z3 : W := mkw 0x08f7ba0003b6f800 0x3bfffe0003fffc00

def z4 : W := mkw 0x4019109834583685 0xffbb1198fe78ff8f

def z5 : W := mkw 0x80c2e160c380c15a 0xeec3e1e0e380e3ff

def z6 : W := mkw 0x0100442b8c41063c 0x0400007f9c00027c

def z7 : W := mkw 0x04ffddf6f8000000 0x3cfffffffc000000

def z8 : W := mkw 0x08351a0000363800 0x113c1e00007f1c00

def z9 : W := mkw 0x0000000804400604 0x3f0010189c409e0c

def z10 : W := mkw 0x02ec01dd076d07e4 0x3ffc11ff9fff9ffc

def z11 : W := mkw 0x0100220904c38e3c 0x0300000001c79e7c

def z12 : W := mkw 0x03ec67ff8fef8ffc 0x3ffcffff9fff9ffc

def z13 : W := mkw 0x00e4220003a68800 0x3bfcfe0003ff9c00

def z14 : W := mkw 0x032c069f0c6f0ea4 0x113c1e1f1c7f1c00

def z15 : W := mkw 0x0000442288000000 0x3c44fe7f9c000000

def z16 : W := mkw 0x80c2e562cb80c15a 0xfec7ffffff80e3ff

def z17 : W := mkw 0x02ec01dd036d03e0 0x03b8018003ff03f0

def z18 : W := mkw 0x04ff99d470000000 0x38ffff8060000000

def z19 : W := mkw 0x4019109834583685 0xd1bb11987e787d83

def z20 : W := mkw 0x02e4014503250160 0x0044006701870070

def z21 : W := mkw 0x04f7dd66c8000000 0x38fffe6700000000

def z22 : W := mkw 0x4011100034103405 0xc8031000fc00fc0f

def z23 : W := mkw 0x4019109030183081 0xc0bb018062386183

def z24 : W := mkw 0x84ffddf6fb004142 0xfcfffffffe006183

def z25 : W := mkw 0x84ffddf6f800015a 0xfcfffffffc0003ff

def z26 : W := mkw 0x0000040208000000 0x10041e1f1c000000

def z27 : W := mkw 0x84fff9f4f380c15a 0xeefbe1e0e380e3ff

def z28 : W := mkw 0x00c2a0000380c000 0x2ac3e0000380e000

def z29 : W := mkw 0x0100662388838838 0x0044ee6701870070

def z30 : W := mkw 0x82c2e169c3edc3fa 0xefc3e1e0e3ffe3ff

def z31 : W := mkw 0x022c009d006d02a0 0x113c001f007f0000

def z32 : W := mkw 0x82eee1fdc3edc3fa 0xffffe1ffe3ffe3ff

def z33 : W := mkw 0x8002e020c080c01a 0xc803e000e000e00f

def z34 : W := mkw 0x04ffddf6f8000000 0x107cfe7f1c000000

def z35 : W := mkw 0x043d1c9638000000 0x103c1e1f1c000000

def z36 : W := mkw 0x0100442388010038 0x0000006700000070

def z37 : W := mkw 0x00e4000003240000 0x33fc000003ff0000

def z38 : W := mkw 0x42fd11dd377d37e5 0xffff11ffffffffff

def z39 : W := mkw 0x0019109030000000 0x3cbb1198fc000000

def z40 : W := mkw 0x44ffddfefc583685 0xfffffffffe78ff8f

def z41 : W := mkw 0x00ec45f688000000 0x3cfcffff9c000000

def z42 : W := mkw 0x0bffffff8ffffffc 0x3fffffff9ffffffc

def z43 : W := mkw 0x0cffddf6fb347000 0x3cfffffffe386000

def z44 : W := mkw 0xc0c2e168c7d8f7df 0xefc3e1e0e3f8ffff

def z45 : W := mkw 0x0011100000103000 0x1138100000781c00

def z46 : W := mkw 0x42ec01dd376d07e5 0xf7fc01ffffff03ff

def z47 : W := mkw 0x84fffdf6fb80c15a 0x3cfffffffd800070

def z48 : W := mkw 0x0000000000000000 0x2640006001800270

def z49 : W := mkw 0x42fd11dc377c37c5 0xffbb1198fe78ff8f

def z50 : W := mkw 0x04ff99d470000000 0x00bb018060000000

def z51 : W := mkw 0x4119169b3c5b3ea5 0x113c1e1f1c7f1c00

def z52 : W := mkw 0x411976bbbcdbbebd 0xffffffffffffffff

def z53 : W := mkw 0x42ec01dd077d37e5 0xf7fc01ff03ffffff

def z54 : W := mkw 0x0000000000000000 0x2e0000008000820c

def z55 : W := mkw 0x0100060308030820 0x00040e0700070000

def z56 : W := mkw 0x00ec01d400000000 0x34fc01ff00000000

def z57 : W := mkw 0x020801dd004903e0 0x040001ff000003f0

def z58 : W := mkw 0x0813ba000092f800 0x0803fe000000fc00

def z59 : W := mkw 0x0800220003a6c800 0x0000000001870000

def z60 : W := mkw 0x00f7b8000380c000 0x3afffe000380e000

def z61 : W := mkw 0x0affbbdd03fffbe0 0x3fffffff03fffff0

def z62 : W := mkw 0x00c0014003000140 0x26c001e0038003f0

def z63 : W := mkw 0x020801dd004903e0 0x37b801ff027803f0

def z64 : W := mkw 0x88f7fb60c3b6f95a 0xffffffe0e3ffffff

def z65 : W := mkw 0x0000602080808018 0x2e40e0608180827c

def z66 : W := mkw 0x0000200000808018 0x020000000180827c

def z67 : W := mkw 0x08f7980003347000 0x3bbb10000278fc00

def z68 : W := mkw 0x4019109034103405 0xfcbb1198fc00fc0f

def z69 : W := mkw 0x0cf7ff66cbb6f800 0x3bfffe6703fffc00

def z70 : W := mkw 0x84d3fd62fb80c15a 0xeec3ffe0ff80e3ff

def z71 : W := mkw 0x0c3d1e9638363800 0x113c1e1f1c7f1c00

def z72 : W := mkw 0x80c2e160c380c15a 0xc240e0600380e3ff

def z73 : W := mkw 0x48ffba9837fefe85 0x3bfffe181ffffc00

def z74 : W := mkw 0x00f7980000000000 0x38fffe0000000000

def z75 : W := mkw 0x0900220907f7fe3c 0x0300000003fffe7c

def z76 : W := mkw 0x03e4676f8fe78f7c 0x3f44fe7f9dc79e7c

def z77 : W := mkw 0x08e6aa0003a6c800 0x33fcee0003ff0000

def z78 : W := mkw 0x00c2c160c0000000 0x2cc3e1e0e0000000

def z79 : W := mkw 0x84fffdf6fb80c15a 0xfeffffffff80e3ff

def z80 : W := mkw 0x08f79a0000363800 0x39fffe00007f1c00

def z81 : W := mkw 0x08e6aa0003a6c800 0x0044ee0001870000

def z82 : W := mkw 0x01c2e62b8fc3ce3c 0x3fc7fe7f9fc7fe7c

def z83 : W := mkw 0x0800000003347000 0x0000000002386000

def z84 : W := mkw 0x00c2e160c0808018 0x2ec3e1e0e180827c

def z85 : W := mkw 0x04d3dd62f8000000 0x2cc3ffe0fc000000

def z86 : W := mkw 0x80004160c000015a 0xc40001e0e00003ff

def z87 : W := mkw 0x0100662b8cc38e3c 0xffc7ffffffc7ffff

def z88 : W := mkw 0x02ec01d4032c01c0 0x26f801e003b803f0

def z89 : W := mkw 0x06ffddfffb6d03e0 0x3fffffffffff03f0

def z90 : W := mkw 0x8100662b8fc3cf7e 0xff44fe7f9fc7ffff

def z91 : W := mkw 0x02c801dd034903e0 0x26c001ff038003f0

def z92 : W := mkw 0x85ffffffffc3cf7e 0xffffffffffc7ffff

def z93 : W := mkw 0x04e6cd66c8000000 0x3c44fe7f9c000000

def z94 : W := mkw 0x0100662b8cc38e3c 0x1144fe7f1dc71c70

def z95 : W := mkw 0x08e6aa0003a6c800 0x2ac7ee000387e000

def z96 : W := mkw 0x44ffddf6f8183081 0xfcfffffffe386183

def z97 : W := mkw 0x80c2814043004142 0xc083018062006183

def z98 : W := mkw 0x0000000000103000 0x030000000278fc00

def z99 : W := mkw 0x0100662b8cc38e3c 0x0c00fe7f9c009e7c

def z100 : W := mkw 0x0000000000000000 0xee830180e200e38f

def z101 : W := mkw 0x02ec01d4032c01c0 0x00b8018002380180

def z102 : W := mkw 0x4019109030183081 0xeebb0180e238e38f

def z103 : W := mkw 0x0200000103250160 0x0000000001870070

def z104 : W := mkw 0x0cfffff6f892f800 0x3cfffffffc00fc00

def z105 : W := mkw 0x04e6cd66c8000000 0x0044ee6700000000

def z106 : W := mkw 0x84e6ed66cb80c15a 0xeec7efe7e380e3ff

def z107 : W := mkw 0x800020000380c15a 0xc20000000380e3ff

def z108 : W := mkw 0x88f7ba0003b6f95a 0xfbfffe0003ffffff

def z109 : W := mkw 0x04ffddfff8410220 0x3ffffffffdc70270

def z110 : W := mkw 0x010066228c828c1c 0x0800fe009c009c0c

def z111 : W := mkw 0x00e6a00003a4c000 0x3bffe00003ffe000

def z112 : W := mkw 0x0c13fe22f892f800 0x0803fe00fc00fc00

def z113 : W := mkw 0x48ffba9837fefe85 0xffffff98ffffff8f

def z114 : W := mkw 0x06eecdffcb6d03e0 0x37fcefff03ff03f0

def z115 : W := mkw 0x800020000380c15a 0xee830180e380e3ff

def z116 : W := mkw 0x04ffddf6f8103000 0x3ffffffffe78fc00

def z117 : W := mkw 0x0000000900410220 0x3744007f01c70270

def z118 : W := mkw 0x05fffff6fc828c1c 0x3cfffffffc009c0c

def z119 : W := mkw 0x08f7ba0003b6f800 0x00ffee0003bf6000

def z120 : W := mkw 0x80c2e160c380c15a 0x2e40e0608180827c

def z121 : W := mkw 0x82ee81dd436d43e2 0xf7ff01ff63ff63f3

def z122 : W := mkw 0x040845f6f8000000 0x040001fffc000000

def z123 : W := mkw 0x0413dc22f8000000 0x0803fe00fc000000

def z124 : W := mkw 0x0100462b8c430e3c 0x15041e7f9c471e7c

def z125 : W := mkw 0x030845ff8c4907fc 0x040001ff9c0003fc

def z126 : W := mkw 0x80c2a1404380c15a 0xc28301806380e3ff

def z127 : W := mkw 0x06ff99d4732c01c0 0x00bb018062380180

def z128 : W := mkw 0x0cfffff6fbb6f800 0x3ffffffffffffc00

def z129 : W := mkw 0x4019109834583685 0x113810181c781c00

def z130 : W := mkw 0x02ec01dd036d03e0 0x04b801ff023803f0

def z131 : W := mkw 0x0011100000103000 0x3bbb10000278fc00

def z132 : W := mkw 0x0011100000103000 0x080310000000fc00

def z133 : W := mkw 0x800020000380c15a 0x0000000001800070

def z134 : W := mkw 0x00c0014003000140 0xeec301e0e380e3ff

def z135 : W := mkw 0x0000662288828800 0x3f44fe7f9dc79c00

def z136 : W := mkw 0x0000442a8c400604 0x3f44fe7f9c409e0c

def z137 : W := mkw 0x08f7ba000092f800 0x38fffe000000fc00

def z138 : W := mkw 0x4019109834583685 0xd33810181e78ff8f

def z139 : W := mkw 0x0100662b8cc38e3c 0x0444ee7f9d87027c

def z140 : W := mkw 0x0100662b88c38a38 0x3744ee7f01c70270

def z141 : W := mkw 0x0000000000000000 0x3c0010189c000000

def z142 : W := mkw 0x0000220000828800 0x3b44fe0001c79c00

def z143 : W := mkw 0x80c2c160c300415a 0xc48301e0e20063ff

def z144 : W := mkw 0x022c0094002c0080 0x0038000000380000

def z145 : W := mkw 0x0011100804503604 0x3fbb10189e78fe0c

def z146 : W := mkw 0x423d109d347d36a5 0xffbf119ffe7fff8f

def z147 : W := mkw 0x4100662b8cdbbebd 0xff44fe7f9fffffff

def z148 : W := mkw 0x4019109034183485 0xc8bb1180fe38fd8f

def z149 : W := mkw 0x010066228c828c1c 0x3b44fe009dc79c0c

def z150 : W := mkw 0x88f7fa20c3b6f81a 0xfbfffe00e3fffc0f

def z151 : W := mkw 0x02000009036d03e0 0x3744007f03ff03f0

def z152 : W := mkw 0x08f7980003347000 0x00bb000002386000

def z153 : W := mkw 0x08ffba9803fefa80 0x3fffff9803ffff80

def z154 : W := mkw 0x8cfffff6fbb6f95a 0xffffffffffffffff

def z155 : W := mkw 0x0100662b8cc38e3c 0x0344ee6701c79e7c

def z156 : W := mkw 0x00e4000000000000 0x30fc000000000000

def z157 : W := mkw 0x0100220904c38e3c 0x3f0010189dc79e7c

def z158 : W := mkw 0x48f7ba0807fefe85 0xfbfffe0003ffff8f

def z159 : W := mkw 0x0aff99d4033c71c0 0x00bb018002386180

def z160 : W := mkw 0x4000000804583685 0xc30000000278ff8f

def z161 : W := mkw 0x05fffffffcc38e3c 0x3ffffffffdc79e7c

def z162 : W := mkw 0x060845fff84903e0 0x040001fffc0003f0

def z163 : W := mkw 0x02ec01dd006d02a0 0x35fc01ff007f0000

def z164 : W := mkw 0x0111762b8cd3be3c 0x3ffffe7f9ffffe7c

def z165 : W := mkw 0x02ec01dd036d03e0 0xffff01ffe3ffe3ff

def z166 : W := mkw 0x80d3f160c390f15a 0xfffbf1e0e3f8ffff

def z167 : W := mkw 0x00f7980000000000 0x00bb000000000000

def z168 : W := mkw 0x80004020c000001a 0xc0000000e000000f

def z169 : W := mkw 0x420801dd344907e5 0xc40001fffc0003ff

def z170 : W := mkw 0x0cffdff6f8363800 0x3dfffffffc7f1c00

def z171 : W := mkw 0x09f7fe2b8ff7fe3c 0x3ffffe7f9ffffe7c

def z172 : W := mkw 0x80c2e160c380c15a 0x0040e06001800070

def z173 : W := mkw 0x040845f6f8000000 0x3c44fffffc000000

def z174 : W := mkw 0x04eecdf6c8000000 0x34fcefff00000000

def z175 : W := mkw 0x050867fffcc38e3c 0x3f44fffffdc79e7c

def z176 : W := mkw 0x0000000000000000 0x3344000001c70000

def z177 : W := mkw 0x0800220003b6f800 0x0300000003fffc00

def z178 : W := mkw 0x00ec01d403240000 0x37fc01ff03ff0000

def z179 : W := mkw 0x022c009d006d02a0 0x37bc019f027f0380

def z180 : W := mkw 0x0dfffffffff7fe3c 0x3ffffffffffffe7c

def z181 : W := mkw 0x04e6894440000000 0x0000000000000000

def z182 : W := mkw 0x09e6ee238ba7c838 0x0044ee6701870070

def z183 : W := mkw 0x4008009834480685 0xc4000198fc00038f

def z184 : W := mkw 0x00f5100003343000 0x3bff100003fffc00

def z185 : W := mkw 0x08f7bb4003b6f940 0x3fffffe003fffff0

def z186 : W := mkw 0x01c2e76bccc38e3c 0x3fc7fffffdc79e7c

def z187 : W := mkw 0x08f7ba0003b6f800 0x117cfe0001ff1c00

def z188 : W := mkw 0x00d3b0000390f000 0x3bfbf00003f8fc00

def z189 : W := mkw 0x0000442288000000 0x0400007f9c000000

def z190 : W := mkw 0x00ff99d400000000 0x3cffffff00000000

def z191 : W := mkw 0xc0db91d0731871c3 0xc0bb018062386183

def z192 : W := mkw 0x0000442288000000 0x0800fe009c000000

def z193 : W := mkw 0x04111c0238000000 0x00001e001c000000

def z194 : W := mkw 0x09e6ee2b8fe7ce3c 0x3f44fe7f9dc79e7c

def z195 : W := mkw 0x0011100000103000 0xffbb1180e278ff8f

def z196 : W := mkw 0x0000000000000000 0x0000000000000000

def z197 : W := mkw 0x0019109030000000 0x103810181c000000

def z198 : W := mkw 0x80c2e360c382c95a 0xffc7ffe0e3c7ffff

def z199 : W := mkw 0x0913fe228c92fc1c 0x0803fe009c00fc0c

def z200 : W := mkw 0x88e6eb60c3a6c95a 0xeec7efe0e387e3ff

def z201 : W := mkw 0x4008009834480685 0x000000181c000000

def z202 : W := mkw 0x411976babcdabe9d 0xffbbff98fe78ff8f

def z203 : W := mkw 0x0100662288828818 0x0000ee0000000000

def z204 : W := mkw 0x00c0014003000140 0x0080018002000180

def z205 : W := mkw 0x00e4000903650220 0x37fc007f03ff0270

def z206 : W := mkw 0x88d3fb60c392f95a 0xeec3ffe0e380ffff

def z207 : W := mkw 0x0100462b8c430e24 0x3d44fe7f9c471c00

def z208 : W := mkw 0x82ec21dd03edc3fa 0xf7fc01ff03ffe3ff

def z209 : W := mkw 0x00dbd1f0f0000000 0x3cfbf1f8fc000000

def z210 : W := mkw 0x030867ff8ccb8ffc 0x3f44ffff9dc79ffc

def z211 : W := mkw 0x022c009d036d03e0 0x133c001f03ff03f0

def z212 : W := mkw 0x043d1c9638000000 0x3cbf1f9ffc000000

def z213 : W := mkw 0x40191099345936a5 0xffff11ffffffffff

def z214 : W := mkw 0x08f7fa2083b6f818 0x3ffffe6083fffe7c

def z215 : W := mkw 0x4019329834dabe85 0xffffff98ffffff8f

def z216 : W := mkw 0x04ff9dd678000000 0x10bf1f9f7c000000

def z217 : W := mkw 0x84fffdf6f880c01a 0xfcfffffffc00e00f

def z218 : W := mkw 0x01f7fe2b8cc38e3c 0x3ffffe7f9dc79e7c

def z219 : W := mkw 0x04ffddf6fb240000 0x3fffffffffff0000

def z220 : W := mkw 0x0000220804c28e04 0x3f44fe189dc79e0c

def z221 : W := mkw 0x8002e020c080c01a 0xee43e060e180e27f

def z222 : W := mkw 0x443d1c9e3c583685 0xffbf1f9ffe78ff8f

def z223 : W := mkw 0x81c2e76bcfc3cf7e 0xffc7ffffffc7ffff

def z224 : W := mkw 0x04fd1dd638000000 0x34fc1fff1c000000

def z225 : W := mkw 0x48ff9890333c7081 0xc0bb018062386183

def z226 : W := mkw 0x04ff9c9638000000 0x38fffe1f1c000000

def z227 : W := mkw 0x0100060b0c430e24 0x11041e1f1c471c00

def z228 : W := mkw 0x0837ba0000b6f800 0x193ffe00007ffc00

def z229 : W := mkw 0x88f7994043347142 0xc0bb018062386183

def z230 : W := mkw 0x02000009036d03e0 0x0300000003ff03f0

def z231 : W := mkw 0x4413dc22fc103405 0xc803fe00fc00fc0f

def z232 : W := mkw 0xc8fffbf8f7feffdf 0xfffffff8ffffffff

def z233 : W := mkw 0x02e4014d03650360 0x3744007f01c70270

def z234 : W := mkw 0x010066228c828c1c 0x2e40fe609d809e7c

def z235 : W := mkw 0x4008009834583685 0xc7000198fe78ff8f

def z236 : W := mkw 0x401954babc583685 0xfffffffffe78ff8f

def z237 : W := mkw 0x4000000000183081 0xc000000002386183

def z238 : W := mkw 0x0000000000000000 0xc083018062006183

def z239 : W := mkw 0x80006160c380c15a 0xc60001e0e380e3ff

def z240 : W := mkw 0x03ec23dd07ef8ffc 0x37fc01ff03ff9ffc

def z241 : W := mkw 0x800000000000015a 0xc0000000000003ff

def z242 : W := mkw 0x80c2e160c380c15a 0xc440e1e0e18003ff

def z243 : W := mkw 0x4019109834583685 0xc3bb01806278ff8f

def z244 : W := mkw 0x05ffdffffc430e24 0x3dfffffffc471c00

def z245 : W := mkw 0x01c0676b8fc38f7c 0x3fc4ffff9fc79ffc

def z246 : W := mkw 0x44ff99d470183081 0xc0bb018062386183

def z247 : W := mkw 0x4008009834480685 0xee830198fe00e38f

def z248 : W := mkw 0x4000000804583685 0xff0010189e78ff8f

def z249 : W := mkw 0x4119169b3c5b3ea5 0xffbf1f9ffe7fff8f

def z250 : W := mkw 0x041955f6f8000000 0x3cbb11fffc000000

def z251 : W := mkw 0x0000220000828800 0x0300000001c79c00

def z252 : W := mkw 0x0000000804400604 0x0300000000409e0c

def z253 : W := mkw 0x0008009800480280 0x0400019800000380

def z254 : W := mkw 0x421911dd345937e5 0xffbb11fffe78ffff

def z255 : W := mkw 0x0224000500250020 0x0004000700070000

def z256 : W := mkw 0x80c2e160c380c15a 0x26c0e1e0038003f0

def z257 : W := mkw 0x81c2e56bcfc1c77e 0xeec3e1ffff80e3ff

def z258 : W := mkw 0x4019109030183081 0x0038000000380000

def z259 : W := mkw 0x0100442b8c41063c 0x3f00107f9c409e7c

def z260 : W := mkw 0x410844bbbc4906bd 0xc40001fffc0003ff

def z261 : W := mkw 0x42fd11dd337d33e1 0xf7ff01ff63ff63f3

def z262 : W := mkw 0x0100060b0c430e24 0x37441e7f1dc71e70

def z263 : W := mkw 0x06fd1ddf3b6d03e0 0x37fc1fff1fff03f0

def z264 : W := mkw 0x08f7ba0003b6f800 0xffffff80e3ffff8f

def z265 : W := mkw 0x00e4000003240000 0x00b8000002380000

def z266 : W := mkw 0x00c2c562c8000000 0x3cc7fffffc000000

def z267 : W := mkw 0x4019109834583685 0x3f3810189c789e0c

def z268 : W := mkw 0x0cff99d473347000 0x00bb018062386000

def z269 : W := mkw 0x4000000804480685 0xc00000000000038f

def z270 : W := mkw 0x0000622080828818 0x3f44fe6081c79e7c

def z271 : W := mkw 0x02ec01dd036d03e0 0x117c007f01ff0070

def z272 : W := mkw 0x0100060b0c430e24 0x3f041e1f9c479e0c

def z273 : W := mkw 0x80c2e169c3c1c37a 0xffc7e1ffe3c7e3ff

def z274 : W := mkw 0x0300220907ef8ffc 0x0300000003ff9ffc

def z275 : W := mkw 0x4019109834583685 0xcc031198fc00ff8f

def z276 : W := mkw 0x4111762bbcd3be3d 0xff47fe7ffdc7fe7f

def z277 : W := mkw 0x0cfffff6fba6c800 0x3cfffffffd870000

def z278 : W := mkw 0x80c2e160c380c15a 0x2ac3e0600380e070

def z279 : W := mkw 0x0000442b88410220 0x3f44fe7f9dc70270

def z280 : W := mkw 0x80f7f960c380c15a 0xfeffffe0e380e3ff

def z281 : W := mkw 0x0100260b0cc38e3c 0x13041e1f1dc79e7c

def z282 : W := mkw 0x0100642b8cc1863c 0x2e40e07f9d80827c

def z283 : W := mkw 0x82eee1fdc3edc3fa 0x37fce1ff03ff03f0

def z284 : W := mkw 0x00ec01dd00410220 0x37fc01ff01c70270

def z285 : W := mkw 0x80006160c080815a 0xee40e1e0e18083ff

def z286 : W := mkw 0x08f79a0003367800 0x11bf1e00027f7c00

def z287 : W := mkw 0x02ec45ff8b6d03e0 0x3ffcffff9fff03f0

def z288 : W := mkw 0x08353a0000b6b800 0x3b7cfe0001ff9c00

def z289 : W := mkw 0x04ffd9f4f0000000 0x2cfbe1e0e0000000

def z290 : W := mkw 0x0100442b8c41063c 0x3744007f9dc7027c

def z291 : W := mkw 0x4819329837fefe85 0xffbb1198ffffff8f

def z292 : W := mkw 0x0011100030000000 0x08031000fc000000

def z293 : W := mkw 0x80c021400380c15a 0xe6c001e00380e3ff

def z294 : W := mkw 0x0ae6ab4503a7c960 0x0044ee6701870070

def z295 : W := mkw 0x043fdcb6f8000000 0x183ffe1ffc000000

def z296 : W := mkw 0x08f7fb60c3b6f800 0x3fffffe0e3fffc00

def z297 : W := mkw 0x043d5df6f8000000 0x143c1ffffc000000

def z298 : W := mkw 0x4affbbdd37ffffe5 0xffffffffffffffff

def z299 : W := mkw 0x8000000003004142 0xc000000002006183

def z300 : W := mkw 0x04fffff6f8828800 0x3ffffffffdc79c00

def z301 : W := mkw 0x08f7ba0807f6fe04 0x3ffffe189ffffe0c

def z302 : W := mkw 0x09357e2b8cf7be3c 0x3f7cfe7f9dff9e7c

def z303 : W := mkw 0x0513fe22fc828c1c 0x0803fe00fc009c0c

def z304 : W := mkw 0x0000000003240000 0x0300000003ff0000

def z305 : W := mkw 0x88e6eb60c3a6c95a 0x0044ee6001870070

def z306 : W := mkw 0x09f7fe238bb7f838 0x3bfffe6703fffc70

def z307 : W := mkw 0x8100220907c3cf7e 0xc300000003c7ffff

def z308 : W := mkw 0x043d5cb6b8000000 0x3c7cfe7f9c000000

def z309 : W := mkw 0x08f7fe228bb6f800 0x3ffffe7f9ffffc00

def z310 : W := mkw 0x0013980000000000 0x0803fe0000000000

def z311 : W := mkw 0x08f51a0003363800 0x33fc1e0003ff1c00

def z312 : W := mkw 0x001132000092b800 0x3bfffe0003fffc00

def z313 : W := mkw 0x80e6e160c3a4c15a 0xffffe1e0e3ffe3ff

def z314 : W := mkw 0x443d1c9e3c583685 0x113c1e1f1c781c00

def z315 : W := mkw 0x0cffbbd473b6f800 0x3bffff8063fffc00

def z316 : W := mkw 0x4008009030080081 0xc000018060000183

def z317 : W := mkw 0x48f7ba0037b6fc05 0xfbfffe00fffffc0f

def z318 : W := mkw 0x0019109030000000 0xfebb1198fe00e38f

def z319 : W := mkw 0x00ff989030000000 0x3cffff98fc000000

def z320 : W := mkw 0x0008009000000000 0x34b8019800000000

def z321 : W := mkw 0x06ffddfff86d02a0 0x3dfffffffc7f0000

def z322 : W := mkw 0x0100020904430e24 0x0100000000471c00

def z323 : W := mkw 0x86fffdfffbedc3fa 0xffffffffffffe3ff

def z324 : W := mkw 0x0a3d1a9d007f3aa0 0x113c1e1f007f1c00

def z325 : W := mkw 0x84ff99d473004142 0xc0bb018062006183

def z326 : W := mkw 0x4008009834480685 0xff001198fc409f8f

def z327 : W := mkw 0x0019109830480280 0x3fbb1198fe780380

def z328 : W := mkw 0x041bddf6f8000000 0x0c03fffffc000000

def z329 : W := mkw 0xc4fffdfeffd8f7df 0xfffffffffff8ffff

def z330 : W := mkw 0xc01951f8f45837df 0xffbb11f8fe78ffff

def z331 : W := mkw 0x0000000000000000 0x3444007f00000000

def z332 : W := mkw 0x022c009d006d02a0 0x377c007f01ff0270

def z333 : W := mkw 0x0cffbe963bb6f800 0x3bfffe1f1ffffc00

def z334 : W := mkw 0xc019309837d8f7df 0xffbb1198fff8ffff

def z335 : W := mkw 0x0000000000000000 0x3844fe0000000000

def z336 : W := mkw 0x09351e0b0c773e24 0x113c1e1f1c7f1c00

def z337 : W := mkw 0x00c2800003004000 0x0083000002006000

def z338 : W := mkw 0x04004422f8000000 0x00000000fc000000

def z339 : W := mkw 0x80c2814043004142 0xe6c301e0638063f3

def z340 : W := mkw 0x88f7bb4043b6f942 0xfbffff8063fffd83

def z341 : W := mkw 0x80c2e160c080c01a 0xecc3e1e0e000e00f

def z342 : W := mkw 0x0008009800480280 0x37b8019802780380

def z343 : W := mkw 0x44ffddfefc480685 0xfcfffffffc00038f

def z344 : W := mkw 0x010000090441063c 0x000000000000027c

def z345 : W := mkw 0x0100220100838838 0x0000000001870070

def z346 : W := mkw 0x08ffba9033b6f800 0x3fffff98fffffc00

def z347 : W := mkw 0x0413dc22f8000000 0x3c47fe7ffc000000

def z348 : W := mkw 0xc01bf0b8f4d8f69f 0xffbbf198fe78ff8f

def z349 : W := mkw 0xc0dbf1f8f7d8f7df 0xfffbf1f8fff8ffff

def z350 : W := mkw 0x80c2a1404380c142 0xeac3e1806380e183

def z351 : W := mkw 0x001954b2b8000000 0x3cfffffffc000000

def z352 : W := mkw 0x4100220904dbbebd 0xc300000003ffffff

def z353 : W := mkw 0x0200014500010160 0x0000006700000070

def z354 : W := mkw 0x0008009800480280 0x1138001800780000

def z355 : W := mkw 0x483d1a98347e3e85 0xffbf1f98fe7fff8f

def z356 : W := mkw 0x0aff99dd037d73e0 0x37ff01ff03ff63f0

def z357 : W := mkw 0x0100662b8cc38e3c 0x0b00fe009dc79e7c

def z358 : W := mkw 0x42191099377d37e5 0xffbb1198ffffffff

def z359 : W := mkw 0x8002e160c080c15a 0xcc03e1e0e000e3ff

def z360 : W := mkw 0x08f7ba0003a6c800 0x38fffe0001870000

def z361 : W := mkw 0x40dbd1f8f4583685 0xfffbf1f8fe78ff8f

def z362 : W := mkw 0x0100260b0cc38e24 0x3b44fe1f1dc79c00

def z363 : W := mkw 0x02ec01d5032d01e0 0x00fc01e703bf01f0

def z364 : W := mkw 0x0aeeabdd03efcbe0 0x37fcefff03ff03f0

def z365 : W := mkw 0x0000602080808018 0xeec3e1e0e380e3ff

def z366 : W := mkw 0x00f7980003240000 0x3bfffe0003ff0000

def z367 : W := mkw 0x02e4014d036d03e0 0x0344006703ff03f0

def z368 : W := mkw 0x00f7980000103000 0x3bfffe000278fc00

def z369 : W := mkw 0x00fd11d430000000 0x3cff11fffc000000

def z370 : W := mkw 0x423d109d347d36a5 0x113c101f1c7f1c00

def z371 : W := mkw 0x0813ba000092f800 0x3bbbfe000278fc00

def z372 : W := mkw 0x02e40009036d03e0 0x33fc000003ff03f0

def z373 : W := mkw 0x0aec23dd03fffbe0 0x37fc01ff03fffff0

def z374 : W := mkw 0x02ec01dd004903e0 0x34fc01ff000003f0

def z375 : W := mkw 0x08f7980003347000 0x38fffe0002386000

def z376 : W := mkw 0x0a00220903fffbe0 0x0300000003fffff0

def z377 : W := mkw 0x4119329934dbbebd 0xffbb1198ffffffff

def z378 : W := mkw 0x06ffddf7fb250160 0x3cfffffffd870070

def z379 : W := mkw 0x02ff99dd036d03e0 0x3fffffff03ff03f0

def z380 : W := mkw 0x02fd11dd037d33e0 0x3fff11ff03fffff0

def z381 : W := mkw 0x08f7ba0003b6f800 0x08bbfe000238fc00

def z382 : W := mkw 0x81c2e762cf82cd5e 0xeec3ffe0ff80ffff

def z383 : W := mkw 0x0513fe2bfcc38e3c 0x3f47fe7ffdc79e7c

def z384 : W := mkw 0x80dbf1f0f380c15a 0xfefbf1f8ff80e3ff

def z385 : W := mkw 0x82eee1f4c3acc1da 0xeefbe1e0e3b8e3ff

def z386 : W := mkw 0x043d189430000000 0x0038000000000000

def z387 : W := mkw 0x4011100804583685 0xfbbb10000278ff8f

def z388 : W := mkw 0x4800220807fefe85 0xc300000003ffff8f

def z389 : W := mkw 0x020801d4000801c0 0x0000018000000180

def z390 : W := mkw 0x00c2814040000000 0x0083018060000000

def z391 : W := mkw 0x8002e020c380c15a 0xca03e000e380e3ff

def z392 : W := mkw 0x0100220004828c1c 0x0000000000009c0c

def z393 : W := mkw 0x0100662a8cc28e1c 0x3f00fe189c409e0c

def z394 : W := mkw 0x0000000900410220 0x0300000001c70270

def z395 : W := mkw 0x02ec23dd03ef8be0 0x3ffcffff03ff9ff0

def z396 : W := mkw 0x80c2e160c380c15a 0xc0c3e1e0638061f3

def z397 : W := mkw 0x010866bb8ccb8ebc 0x3ffcffff9fff9ffc

def z398 : W := mkw 0x84e6ed66cb80c15a 0x0044ee6701800070

def z399 : W := mkw 0x04ffddfefc400604 0x3ffffffffc409e0c

def z400 : W := mkw 0x00c0014003000140 0x0040006001800070

def z401 : W := mkw 0x04e6cd66c8000000 0x2cc7efe7e0000000

def z402 : W := mkw 0x050845fffc41063c 0x040001fffc00027c

def z403 : W := mkw 0x481bba9834dafe85 0xffbbff98fe78ff8f

def z404 : W := mkw 0x84cae5f6fb80c15a 0xeec3e1ffff80e3ff

def z405 : W := mkw 0x04ffddfef8480280 0x3ffffffffe780380

def z406 : W := mkw 0x0af7bb4503b7f960 0x3bfffe6703fffc70

def z407 : W := mkw 0x04cac5f6f8000000 0x2cc3e1fffc000000

def z408 : W := mkw 0x02e4014503250160 0x26c401e7038703f0

def z409 : W := mkw 0x041bdcb2f8000000 0x3cbbff98fc000000

def z410 : W := mkw 0x0000000000000000 0x2c830180e0000000

def z411 : W := mkw 0x0100662388838838 0x3b44fe6701c79c70

def z412 : W := mkw 0xc0d3f160f790f55f 0xeec3f1e0ff80ffff

def z413 : W := mkw 0x011976bbbcc38e3c 0x3ffffffffdc79e7c

def z414 : W := mkw 0x08e6aa0003b6f800 0x0344ee0003fffc00

def z415 : W := mkw 0x40dbb09837d8f685 0xfffbf198fff8ff8f

def z416 : W := mkw 0x0802aa000082c800 0x0000ee0000000000

def z417 : W := mkw 0x80c04160c300015a 0xe6c001e0e38003ff

def z418 : W := mkw 0x00c0014000000000 0x24c001e000000000

def z419 : W := mkw 0x4011100034103405 0xee831180fe00ff8f

def z420 : W := mkw 0x800060208380c15a 0xee40e0608380e3ff

def z421 : W := mkw 0x0000000804400604 0x040000189c00020c

def z422 : W := mkw 0x0000000804400604 0xff831198fe40ff8f

def z423 : W := mkw 0x02ec01d503250160 0x34fc01ff01870070

def z424 : W := mkw 0x0000000800400200 0x3700001800400200

def z425 : W := mkw 0x0413980070000000 0x0003000060000000

def z426 : W := mkw 0x4019109834583685 0xd93b1018fc78fc0f

def z427 : W := mkw 0x053d1e9f3c430e24 0x113c1e1f1c471c00

def z428 : W := mkw 0x4019109030183081 0xfbbb11806278fd83

def z429 : W := mkw 0x00c801d8034803c0 0x37f801f803f803f0

def z430 : W := mkw 0x8afffbfdc3fffbfa 0xffffffffe3ffffff

def z431 : W := mkw 0x0000000000000000 0xc8030000e000e00f

def z432 : W := mkw 0x08111a0000123800 0x00001e0000001c00

def z433 : W := mkw 0x483d1a98347e3e85 0x113c1e181c7f1c00

def z434 : W := mkw 0x04ffddf6f8000000 0x04bb01fffc000000

def z435 : W := mkw 0x06ffddfff84903e0 0x3cfffffffc0003f0

def z436 : W := mkw 0x80c2a0000380c15a 0xeac3e0000380e3ff

def z437 : W := mkw 0x80004160c000015a 0xee8301e0e200e3ff

def z438 : W := mkw 0x08f7ba0003b6f800 0x03bb000003fffc00

def z439 : W := mkw 0x48ffba9033bef881 0xfbffff8063fffd83

def z440 : W := mkw 0x4000000804583685 0x0100000000781c00

def z441 : W := mkw 0x0000000100010020 0x0044006701870070

def z442 : W := mkw 0x80c2814043004142 0xee830180e200e38f

def z443 : W := mkw 0x04eecdf6f8000000 0x0444effffc000000

def z444 : W := mkw 0x02ec61fd83ed83f8 0x3ffce1ff83ff83fc

def z445 : W := mkw 0x00c0000003000000 0x22c0000003800000

def z446 : W := mkw 0x80c2e160c380c15a 0xc843e060e180e07f

def z447 : W := mkw 0x8200200903edc3fa 0xc300000003ffe3ff

def z448 : W := mkw 0x032c66bf8cef8ebc 0x3f7cfe7f9dff9e7c

def z449 : W := mkw 0x0800020000363800 0x01000000007f1c00

def z450 : W := mkw 0x42000009077d37e5 0xc300000003ffffff

def z451 : W := mkw 0x00c0616083808158 0x2ec0e1e0838083fc

def z452 : W := mkw 0x40fd11dc34583685 0xffff11fffe78ff8f

def z453 : W := mkw 0x441955fefc583685 0xffbb11fffe78ff8f

def z454 : W := mkw 0x00004160c0000000 0x040001e0e0000000

def z455 : W := mkw 0x02ec009d036d02a0 0x33fc001f03ff0000

def z456 : W := mkw 0xc000200807d8f7df 0xc300000003f8ffff

def z457 : W := mkw 0x04ff99d470000000 0x34ff01ff60000000

def z458 : W := mkw 0x08e6aa0003a6c800 0x3b44fe0001c79c00

def z459 : W := mkw 0x4000000034000405 0xc0000000fc00000f

def z460 : W := mkw 0x8413fc22f880c01a 0xc803fe00fc00e00f

def z461 : W := mkw 0x02ec01dc036c03c0 0x37b8019802780380

def z462 : W := mkw 0x08e4220003b6f800 0x33fc000003fffc00

def z463 : W := mkw 0x0019109030000000 0x00bb018060000000

def z464 : W := mkw 0x00e4000003240000 0x0044000001870000

def z465 : W := mkw 0x8002e020c080c01a 0xee83e180e200e38f

def z466 : W := mkw 0x0008009800480280 0xffbb0198e278e38f

def z467 : W := mkw 0x00c2a0000380c000 0x0040e00001800000

def z468 : W := mkw 0x0813ba000092f800 0x3b47fe0001c7fc00

def z469 : W := mkw 0x02e4014503250160 0x33fc006703ff0070

def z470 : W := mkw 0x8800220003b6f95a 0xc300000003ffffff

def z471 : W := mkw 0xc0db91d8775877c7 0xffbb1198fe78ff8f

def z472 : W := mkw 0x0000000000000000 0xc4000180e000038f

def z473 : W := mkw 0x4019109834583685 0xc4bb0198fe38638f

def z474 : W := mkw 0x00080099004902a0 0x37fc01ff03ff03f0

def z475 : W := mkw 0x03ec07df0f6f0fe4 0x37fc1fff1fff1ff0

def z476 : W := mkw 0x01ec67ff8cc38e3c 0x3ffcffff9dc79e7c

def z477 : W := mkw 0x07ffffffffef8ffc 0x3fffffffffff9ffc

def z478 : W := mkw 0x09f7ba0907f7fe3c 0x3bfffe0003fffe7c

def z479 : W := mkw 0x06e6cd67cb250160 0x0044ee6701870070

def z480 : W := mkw 0x0000220900c38a20 0x3f44fe7f01c79e70

def z481 : W := mkw 0xc0cae1f8f7c8c7df 0xeec3e1f8ff80e3ff

def z482 : W := mkw 0x08f7ba0003b6f800 0x0847fe000187fc00

def z483 : W := mkw 0x08353a0003b6f800 0x133c1e0003fffc00

def z484 : W := mkw 0x00ec01d403000140 0x36fc01ff038003f0

def z485 : W := mkw 0x4000000804583685 0xef830180e278ff8f

def z486 : W := mkw 0x04fffdf6fb80c000 0x3effffffff80e000

def z487 : W := mkw 0x05e6ef67c8838838 0x0044ee6701870070

def z488 : W := mkw 0x00c2a1400380c140 0x2ec3e1e00380e3f0

def z489 : W := mkw 0x00c2800000000000 0x28c3e00000000000

def z490 : W := mkw 0x42fd11d4333c31c1 0xc0bb018062386183

def z491 : W := mkw 0x4cfffffefffefe85 0xffffffffffffff8f

def z492 : W := mkw 0x04240c0608000000 0x00040e0700000000

def z493 : W := mkw 0x401970b8b4d8b69d 0xfffbf1f8fff8ffff

def z494 : W := mkw 0x0100220904c38e3c 0x3b44fe0001c79e7c

def z495 : W := mkw 0x0000000804400604 0x110010181c401c00

def z496 : W := mkw 0x41117622bc92bc1d 0xc803fe00fc00fc0f

def z497 : W := mkw 0x0000602980c18238 0x3f44e07f81c7827c

def z498 : W := mkw 0x00ec0098036c0280 0x37fc019803ff0380

def z499 : W := mkw 0x063d1c9f386d02a0 0x113c1e1f1c7f0000

def z500 : W := mkw 0x00f7ba0000828800 0x3bfffe0001c79c00

def z501 : W := mkw 0x4019109834583685 0x3bbb10181e78fc00

def z502 : W := mkw 0x0019109030103000 0x3fbb1198fe78fc00

def z503 : W := mkw 0x82ec41fdc36d03fa 0xf7fc01ffe3ff03ff

def z504 : W := mkw 0x8100456bcc41077e 0xc40001fffc0003ff

def z505 : W := mkw 0x0000642288808018 0x3e44fe7f9d80827c

def z506 : W := mkw 0x8102e62bccc3ce3e 0xff47fe7ffdc7fe7f

def z507 : W := mkw 0x02eec1fdc36d03e0 0x3fffe1ffe3ff03f0

def z508 : W := mkw 0x81c2e76bcfc3cf7e 0x3f44fe7f9dc79e7c

def z509 : W := mkw 0x80c2e168c7c0c75e 0xffc3f1f8ffc0ffff

def z510 : W := mkw 0x04f7dd66f8000000 0x0847fe67fc000000

def z511 : W := mkw 0x010006020c020c04 0x00001e001c001c00

def z512 : W := mkw 0x4000000004103405 0xc00000000000fc0f

def z513 : W := mkw 0x411954bbbc5936bd 0xffbb11fffe78ffff

def z514 : W := mkw 0x03ec67ff8bef8bf8 0x37fcefff03ff03f0

def z515 : W := mkw 0x05e6ef6fccc38e3c 0x3f44fe7f9dc79e7c

def z516 : W := mkw 0x0100662388838838 0x2e44ee678187827c

def z517 : W := mkw 0x040801d470000000 0x0000018060000000

def z518 : W := mkw 0x0300662b8fef8ffc 0x3f44fe7f9fff9ffc

def z519 : W := mkw 0x4008009834480685 0xf7b80198fe78038f

def z520 : W := mkw 0x04ffddf6fb000140 0x3effffffff8003f0

def z521 : W := mkw 0x04004566c8000000 0x0000006700000000

def z522 : W := mkw 0x0000442288000000 0x0044ee6700000000

def z523 : W := mkw 0x0efffffffbfffbe0 0x3ffffffffffffff0

def z524 : W := mkw 0x00ec01d400000000 0x00b8018000000000

def z525 : W := mkw 0x4019109030183081 0xfcbb1198fe386183

def z526 : W := mkw 0x03ec45ff8f6d07fc 0x37fc01ff9fff03fc

def z527 : W := mkw 0x00c2c160c0000000 0x0040e06000000000

def z528 : W := mkw 0x08f7ba0903f7fa20 0x3ffffe7f03fffe70

def z529 : W := mkw 0x06ffddf6fb2c01c0 0x3cfffffffe380180

def z530 : W := mkw 0xc00841f8f44807df 0xc40001f8fc0003ff

def z531 : W := mkw 0x010044228c00041c 0x000000009c00000c

def z532 : W := mkw 0x0008009000080080 0x00b8018002380180

def z533 : W := mkw 0x0100662b8cc38e3c 0x0700007f9dc79e7c

def z534 : W := mkw 0x0000220000828800 0x0800fe0000009c00

def z535 : W := mkw 0x0011100000000000 0x38bb100000000000

def z536 : W := mkw 0x8002e020c080c01a 0x0000e00000000000

def z537 : W := mkw 0x8102e622cc82cc1e 0xc803fe00fc00fc0f

def z538 : W := mkw 0x40fd1098377c3685 0xffff1198ffffff8f

def z539 : W := mkw 0x04ec45f6f8000000 0x34fc01fffc000000

def z540 : W := mkw 0x000020000380c000 0x020000000380e000

def z541 : W := mkw 0x4019109834583685 0xd5381198fc781f8f

def z542 : W := mkw 0x08f7980003347000 0x33ff000003ff6000

def z543 : W := mkw 0x46ffddffff7d37e5 0xffffffffffffffff

def z544 : W := mkw 0x80c2e020c380c01a 0xeac3e000e380e00f

def z545 : W := mkw 0x0affba9d03fffaa0 0x3bfffe1f03fffc00

def z546 : W := mkw 0x02fd11dd336d03e0 0x3fff11ffffff03f0

def z547 : W := mkw 0x49fffebbbffffebd 0xffffffffffffffff

def z548 : W := mkw 0x0100040b0c410624 0x0000001f1c000000

def z549 : W := mkw 0x0000602080808018 0x0040e06001800070

def z550 : W := mkw 0x440845fefc480685 0xc40001fffc00038f

def z551 : W := mkw 0x0000602080808018 0x0800e0008000800c

def z552 : W := mkw 0x0000014000000140 0x040001e0000003f0

def z553 : W := mkw 0x4011100034103405 0x000010001c001c00

def z554 : W := mkw 0x00c2e160c380c000 0x2ec3e1e0e380e000

def z555 : W := mkw 0x4019109834480685 0xfcbb1198fc00038f

def z556 : W := mkw 0x8813fa20c092f81a 0xc803fe00e000fc0f

def z557 : W := mkw 0x05fffff7f8838838 0x3cfffffffd870070

def z558 : W := mkw 0x4011100034103405 0xfbbb1000fe78fc0f

def z559 : W := mkw 0x09f7be0b0ff7fe24 0x3bfffe1f1ffffc00

def z560 : W := mkw 0x020801dd036d03e0 0x070001ff03ff03f0

def z561 : W := mkw 0x0000000000000000 0x2a8300000200e000

def z562 : W := mkw 0x45fffffffcdbbebd 0xffffffffffffffff

def z563 : W := mkw 0x02080099036d03e0 0x37b8019803ff03f0

def z564 : W := mkw 0x80eee1f4c380c15a 0xfeffe1ffe380e3ff

def z565 : W := mkw 0x0100442b8c41063c 0x3c44fe7f9c00027c

def z566 : W := mkw 0x0100662388838838 0x3c44fe7f9d870070

def z567 : W := mkw 0x81c2e369c7c3cf7e 0xefc3e1e0e3c7ffff

def z568 : W := mkw 0x80c2c160c3004142 0xecc3e1e0e2006183

def z569 : W := mkw 0x00c2e0208380c018 0x2ec3e0608380e27c

def z570 : W := mkw 0x02000009006d02a0 0x01000000007f0000

def z571 : W := mkw 0x0913fe2b8cd3fe3c 0x3f47fe7f9dc7fe7c

def z572 : W := mkw 0x00c2a0000380c000 0xeec3e180e380e38f

def z573 : W := mkw 0x08240a0000260800 0x00040e0000070000

def z574 : W := mkw 0x080022000092f800 0x000000000000fc00

def z575 : W := mkw 0x44ffddf6fc103405 0xfcfffffffc00fc0f

def z576 : W := mkw 0x002c009400000000 0x103c001f00000000

def z577 : W := mkw 0x4008009804583685 0xf7b801980278ff8f

def z578 : W := mkw 0x04ffddf6f8000000 0x00ffefe760000000

def z579 : W := mkw 0x0000000003000140 0x02000000038003f0

def z580 : W := mkw 0x0002a0000080c000 0x0803e0000000e000

def z581 : W := mkw 0x010066238c838c3c 0x0844fe679d879c7c

def z582 : W := mkw 0x053d7ebfbcc38e3c 0x3f7cfe7f9dc79e7c

def z583 : W := mkw 0x04f7dc22f8000000 0x38fffe00fc000000

def z584 : W := mkw 0x44ffddfefc583685 0x3dfffffffc781c00

def z585 : W := mkw 0x0000402080000000 0x2c40e06080000000

def z586 : W := mkw 0x0835180000343000 0x0038000000380000

def z587 : W := mkw 0x00eec1f4c0000000 0x3cffe1ffe0000000

def z588 : W := mkw 0x00c2c160c3000140 0x2ec3e1e0e38003f0

def z589 : W := mkw 0x83eee7ffcfefcffe 0xffffffffffffffff

def z590 : W := mkw 0x82e6e165c3a5c17a 0xeec7e1e7e387e3ff

def z591 : W := mkw 0x0800220003b6f800 0x3b44fe0003fffc00

def z592 : W := mkw 0x80c2e160c380c15a 0x2cc3e1e0e1800070

def z593 : W := mkw 0x80004160c000015a 0x0000006000000070

def z594 : W := mkw 0x0000000000000000 0x2680018002000380

def z595 : W := mkw 0x8100676bccc38f7e 0xff44fffffdc79fff

def z596 : W := mkw 0x04ffddf6f8000000 0xfefffffffe00e38f

def z597 : W := mkw 0x00e4014003240140 0x37fc01e003ff03f0

def z598 : W := mkw 0x88f7fb60c3b6f95a 0x3bfffe6003fffc70

def z599 : W := mkw 0x020801dd004903e0 0x374401ff01c703f0

def z600 : W := mkw 0x0000000904410624 0x3f44107f9dc79e7c

def z601 : W := mkw 0x03e467678ba78978 0x0044ee6701870070

def z602 : W := mkw 0x010066228c828c1c 0x3c44fe7f9c009c0c

def z603 : W := mkw 0x8002800040004002 0xc003000060006003

def z604 : W := mkw 0x04ff99d470000000 0x3cbb1198fc000000

def z605 : W := mkw 0x0af7ba0903fffbe0 0x3bfffe0003fffff0

def z606 : W := mkw 0x82ee81d4432c41c2 0xc0bb018062386183

def z607 : W := mkw 0x88c2e360c3b6f95a 0xefc3e1e0e3ffffff

def z608 : W := mkw 0x43fd77ffbfffbffd 0xffffffffffffffff

def z609 : W := mkw 0x4019109834583685 0x37b811981e781f80

def z610 : W := mkw 0x0afd1bdd037f3be0 0x37fc1fff03ff1ff0

def z611 : W := mkw 0x02000000032c01c0 0x0000000002380180

def z612 : W := mkw 0xc2fff1fdf7fdf7ff 0xfffff1ffffffffff

def z613 : W := mkw 0x00e6880000000000 0x0044ee0000000000

def z614 : W := mkw 0x0000000000000000 0xc20000000200e38f

def z615 : W := mkw 0x0019109834400604 0x3fbb1198fc409e0c

def z616 : W := mkw 0x08ffbbd403b6f800 0x3fffffff03fffc00

def z617 : W := mkw 0x0000000800480280 0x0300000002780380

def z618 : W := mkw 0x00c2c160c0000000 0xeec3e1e0e200e38f

def z619 : W := mkw 0x840845f6f800015a 0xc40001fffc0003ff

def z620 : W := mkw 0x022c01dd006d03e0 0x153c01ff007f03f0

def z621 : W := mkw 0x411976bbbcdbbebd 0x3f7cfe7f9dff9e7c

def z622 : W := mkw 0x410866bbbccb8ebd 0xff44fffffdc79fff

def z623 : W := mkw 0x08f7b80003b4f000 0x2afbe00003b8e000

def z624 : W := mkw 0x42fd11dd377d37e5 0x37fc11ff1fff1ff0

def z625 : W := mkw 0x0000402080000018 0x040000608000027c

def z626 : W := mkw 0x000801d400000000 0x040001ff00000000

def z627 : W := mkw 0x441bdcbafc583685 0xffbbff98fe78ff8f

def z628 : W := mkw 0x40d911d8375837c5 0xfffb11f8fff8ffff

def z629 : W := mkw 0x40ff989834583685 0xffffff98fe78ff8f

def z630 : W := mkw 0x02ec01dd036d03e0 0x044401ff018703f0

def z631 : W := mkw 0x02eea1dd03edc3e0 0x3fffe1ff03ffe3f0

def z632 : W := mkw 0x00c2a2000382c800 0x3bc7fe0003c7fc00

def z633 : W := mkw 0x05ffddfffc41063c 0x3cfffffffc00027c

def z634 : W := mkw 0xc0dbf1f0f398f1db 0xeefbe1e0e3b8e3ff

def z635 : W := mkw 0x08e6880003244000 0x0000000000000000

def z636 : W := mkw 0x81c2e763cb83c97a 0xeec7efe7e387e3ff

def z637 : W := mkw 0x00c0014903410360 0x37c401ff03c703f0

def z638 : W := mkw 0x82cae1fdc3c9c3fa 0xeec3e1ffe380e3ff

def z639 : W := mkw 0x0100220904c38e3c 0x3744007f01c79e7c

def z640 : W := mkw 0x0208009d004902a0 0x0000001f00000000

def z641 : W := mkw 0x08d3ba000392f800 0x2ac3fe000380fc00

def z642 : W := mkw 0x0000000900410220 0x0400007f00000270

def z643 : W := mkw 0x0813980000107000 0x0003000000006000

def z644 : W := mkw 0x4011100030103001 0xc003000060006003

def z645 : W := mkw 0x0011100000103000 0x00bb000002386000

def z646 : W := mkw 0x0402cc22c8000000 0x0000ee0000000000

def z647 : W := mkw 0x0900662b8ff7fe3c 0x3f44fe7f9ffffe7c

def z648 : W := mkw 0x80c2e160c380c15a 0xc883e180e200e18f

def z649 : W := mkw 0x8000014040000142 0xc000018060000183

def z650 : W := mkw 0x0408049638000000 0x0000001f1c000000

def z651 : W := mkw 0x0000000004000404 0x080010009c009c0c

def z652 : W := mkw 0x00e4014400000000 0x0044006700000000

def z653 : W := mkw 0x4813ba003492fc05 0xc803fe00fc00fc0f

def z654 : W := mkw 0x4011100834503605 0xff031018fc40fe0f

def z655 : W := mkw 0x0000000000000000 0x3b00100000409c00

def z656 : W := mkw 0x02ec01d4032c01c0 0x33fc018003ff0180

def z657 : W := mkw 0x08c2a20003b6f800 0x2bc3e00003fffc00

def z658 : W := mkw 0x0cf7fe22fbb6f800 0x3bfffe00fffffc00

def z659 : W := mkw 0x0019109800583280 0x3fbb11980278ff80

def z660 : W := mkw 0x0035180000000000 0x103c1e0000000000

def z661 : W := mkw 0xc1dbf7fbffdbffff 0xffffffffffffffff

def z662 : W := mkw 0x82e6e165c3a5c17a 0x0044e06701870070

def z663 : W := mkw 0x0ce6ef66cba6c800 0x0044ee6701870000

def z664 : W := mkw 0x88f7f960c3b4f15a 0xeefbe1e0e3b8e3ff

def z665 : W := mkw 0x0000200000808000 0x2a40e00001808000

def z666 : W := mkw 0x00f7d960c0000000 0x3cffffe0e0000000

def z667 : W := mkw 0x0813ba0003b6f800 0x0b03fe0003fffc00

def z668 : W := mkw 0x0002c020c0000000 0x0803e000e0000000

def z669 : W := mkw 0x0000000000000000 0x33b8000002780000

def z670 : W := mkw 0x80c2814043004142 0x0000000000000000

def z671 : W := mkw 0x02ec01dd036d03e0 0x11bc019f027f0180

def z672 : W := mkw 0x04fffdf6f8808018 0x3efffffffd80827c

def z673 : W := mkw 0x80c2c160c000015a 0xecc3e1e0e00003ff

def z674 : W := mkw 0x02e4014403240140 0x0000000000000000

def z675 : W := mkw 0x0008009804480684 0x3fb811989e789f8c

def z676 : W := mkw 0x00ec01dc00480280 0x37fc01ff02780380

def z677 : W := mkw 0x01e4662b8fe78e3c 0x3ffcfe7f9fff9e7c

def z678 : W := mkw 0x08351a0000363800 0x3bbf1e00027ffc00

def z679 : W := mkw 0x0024000000240000 0x113c0000007f0000

def z680 : W := mkw 0x02c00149036d03e0 0x27c001e003ff03f0

def z681 : W := mkw 0x48ff9898377c7685 0xffbb1198fe78ff8f

def z682 : W := mkw 0x4019109834583685 0x3dbb1198fc781c00

def z683 : W := mkw 0x820841fdc04903fa 0xc40001ffe00003ff

def z684 : W := mkw 0x89f7ff6bcff7ff7e 0xffffffffffffffff

def z685 : W := mkw 0x0affbbd403bef9c0 0x3bffff8003fffd80

def z686 : W := mkw 0x06ff99dd736d03e0 0x37ff01ff63ff03f0

def z687 : W := mkw 0x0000020000020800 0x11041e0000471c00

def z688 : W := mkw 0x0000602884c0861c 0x3f40f0789dc09e7c

def z689 : W := mkw 0x0100662b8cc38e3c 0x1904fe1f9c479c0c

def z690 : W := mkw 0x44ff99dc74583685 0xffbb1198fe78ff8f

def z691 : W := mkw 0x4011100834583685 0xcb031000fe78ff8f

def z692 : W := mkw 0x4019109830583281 0xf7bb019862786383

def z693 : W := mkw 0x02ec01d4032c01c0 0x34fc01ff02380180

def z694 : W := mkw 0x0000220000828800 0x0044ee0001870000

def z695 : W := mkw 0x0100622984c38e3c 0x2f40e06081c79e7c

def z696 : W := mkw 0x06ec45fffb6d03e0 0x37fc01ffffff03f0

def z697 : W := mkw 0x0811320003b6f800 0x3bbb100003fffc00

def z698 : W := mkw 0x81c2e763cb83c97a 0x0044ee6701870070

def z699 : W := mkw 0x04ffddf6f8000000 0x08bbff80fc000000

def z700 : W := mkw 0x800020000080c01a 0xc00000000000e00f

def z701 : W := mkw 0x80cae1f8c3c8c3da 0xfffbe1f8e3f8e3ff

def z702 : W := mkw 0xc013f020f490f41f 0xc803f000fc00fc0f

def z703 : W := mkw 0x09f7fe228fb6fc1c 0x3bfffe009ffffc0c

def z704 : W := mkw 0x0000000900410220 0x1104001f00470000

def z705 : W := mkw 0x02000009004903e0 0x00000000000003f0

def z706 : W := mkw 0x0008009030000000 0x04000198fc000000

def z707 : W := mkw 0x411976b3b89bb8b9 0xc0ffefe763bf61f3

def z708 : W := mkw 0x0402cc22c8000000 0x3c44fe7f9c000000

def z709 : W := mkw 0x04ffddf6f8000000 0x04ffeffffc000000

def z710 : W := mkw 0x09f7dc2b8f75763c 0x04bb007f9e38627c

def z711 : W := mkw 0x04ffddf6fb000140 0xfeffffffff80e3ff

def z712 : W := mkw 0x00c2c562c8000000 0x3c44fe7f9c000000

def z713 : W := mkw 0x08f7ba0003b6f800 0x3ffffe7f03fffc00

def z714 : W := mkw 0x4900220907fffebd 0xc300000003ffffff

def z715 : W := mkw 0x08353a0000b6b800 0x3bfffe0003fffc00

def z716 : W := mkw 0x04eecdf6f8000000 0x0044ee7f1c000000

def z717 : W := mkw 0x08f79a0003367800 0x39fffe00027f7c00

def z718 : W := mkw 0xc100220907dbffff 0xc300000003ffffff

def z719 : W := mkw 0x81c2874b4f434f66 0xd1871f9f7e477d83

def z720 : W := mkw 0x4a3d1a9d347f3ea5 0x113c1e1f1c7f1c00

def z721 : W := mkw 0x80c04160c300015a 0xeec301e0e380e3ff

def z722 : W := mkw 0x843d3c963b80c15a 0xd23c1e1f1f80e3ff

def z723 : W := mkw 0x04ffddf6f8000000 0x147cfffffc000000

def z724 : W := mkw 0x000844b2b8000000 0x3c44fffffc000000

def z725 : W := mkw 0xc0dbf1f8f7d8f7df 0x1178f0781df81c70

def z726 : W := mkw 0x42ec01dd376d07e5 0xfffc11ffffff9fff

def z727 : W := mkw 0x80e6e164c380c15a 0xeec7e1e7e380e3ff

def z728 : W := mkw 0x0100220904c38e3c 0x0100000001c71c70

def z729 : W := mkw 0x4100220904dbbebd 0x0300000001ff9e7c

def z730 : W := mkw 0x08351a0000363800 0x397cfe00007f1c00

def z731 : W := mkw 0x04eecdf6f8000000 0x2cc7effffc000000

def z732 : W := mkw 0x02ec01dd036d03e0 0x33fc007f03ff0070

def z733 : W := mkw 0x0100662b8cc38e3c 0x3fc7fffffdc79e7c

def z734 : W := mkw 0x800060208380c15a 0xeec3e1e0e380e3ff

def z735 : W := mkw 0x08f7bb4003b6f940 0xffffffe0e3ffffff

def z736 : W := mkw 0x08e4220003b6f800 0x3bfcfe0003fffc00

def z737 : W := mkw 0x08f7ba0003b6f818 0x3bfffe0003fffe7c

def z738 : W := mkw 0x022c009d036d03e0 0x377c007f03ff03f0

def z739 : W := mkw 0x04ffdcb6b8000000 0x3cfffe7f9c000000

def z740 : W := mkw 0x04eecdf6f8000000 0x3c44fffffc000000

def z741 : W := mkw 0x88f7ba0003b6f95a 0x3bfffe0003fffc70

def z742 : W := mkw 0x04ffddf6f8000000 0x3ffffffffdc70000

def z743 : W := mkw 0x8002e020c080c01a 0xeec3e1e0e380e3ff

def z744 : W := mkw 0x81c2a34947c3cf7e 0xc383018063c7ffff

def z745 : W := mkw 0x02ec01dd036d03e0 0x3ffc11ff03ff9ff0

def z746 : W := mkw 0x00ec0099036d02a0 0x37fc01ff03ff03f0

def z747 : W := mkw 0x0c0867f6fbb6f800 0x070001fffffffc00

def z748 : W := mkw 0x08f7ba0003b6f800 0x3b7cfe0001ff9c00

def z749 : W := mkw 0x08f79a0003363800 0x3bfffe0003ff1c00

def z750 : W := mkw 0x88f7bb4043b6f95a 0xfbffff8063ffffff

def z751 : W := mkw 0x08f7ba0003b6f800 0x39fffe0001ff1c00

def z752 : W := mkw 0x0000442288000000 0x1044fe7f1c000000

def z753 : W := mkw 0x02080099036d03e0 0x37fc01ff03ff03f0

def z754 : W := mkw 0x00004562c8000000 0x3c44fffffc000000

def z755 : W := mkw 0x0000000000000000 0xeec301e0e380e3ff

def z756 : W := mkw 0x043d1c9638000000 0x387cfe1f1c000000

def z757 : W := mkw 0x80c021400380c15a 0xeec301e0e380e3ff

def z758 : W := mkw 0x4011100034103405 0xffbb1180fe78ff8f

def z759 : W := mkw 0x08f79a0000363800 0x3bfffe00027ffc00

def z760 : W := mkw 0x8cffddf6fb347142 0xfcfffffffe386183

def z761 : W := mkw 0x06ee89dd436d03e0 0x37fc01ff03ff03f0

def z762 : W := mkw 0x0613dc2bfb6d03e0 0x0b03fe00ffff03f0

def z763 : W := mkw 0x04f7dc22f8000000 0x3cfffe7ffc000000

def z764 : W := mkw 0x42f5114537353565 0xc8471067fd87fc7f

def z765 : W := mkw 0x0100662b8cc38e3c 0xff44fffffdc79fff

def z766 : W := mkw 0x04ffddf6f8000000 0x38fffe7f1c000000

def z767 : W := mkw 0x02e4014503250160 0x00fc006703bf0070

def z768 : W := mkw 0x08f7ba0003b6f940 0x3bfffe0003fffff0

def z769 : W := mkw 0x4019109834583685 0xffff11fffe78ff8f

def z770 : W := mkw 0x4100662b8ccb8ebd 0xff44fe7f9dc79fff

def z771 : W := mkw 0x043d5cb6b8000000 0x183cfe1f9c000000

def z772 : W := mkw 0x88355b60c036395a 0xd53c1fe0e07f1fff

def z773 : W := mkw 0x80c2e160c380c15a 0xcc83e1e0e200e3ff

def z774 : W := mkw 0x06ec01dd736d03e0 0x37fc01ff63ff03f0

def z775 : W := mkw 0x80e6e160c3a4c15a 0xeec7e1e0e387e3ff

def z776 : W := mkw 0x0100662b8cc38e3c 0xff44fe7f9fc7ffff

def z777 : W := mkw 0x0d13fe22fc92fc1c 0x0803fe00fc00fc0c

def z778 : W := mkw 0x493d1e9b3c7f3ea5 0x113c1e1f1c7f1c00

def z779 : W := mkw 0x0cffddf6f8343000 0x3cfffffffc380000

def z780 : W := mkw 0x00ff99d430000000 0x3cfffffffc000000

def z781 : W := mkw 0x4019109834583685 0xc7bb0198fe78ff8f

def z782 : W := mkw 0x80c2a1404380c15a 0xeac3e1806380e3ff

def z783 : W := mkw 0x80c2e360c382c95a 0xeec7efe0e387e3ff

def z784 : W := mkw 0x00355c2288000000 0x3c7cfe7f9c000000

def z785 : W := mkw 0x8002c160c000415a 0xc40301e0e00063ff

def z786 : W := mkw 0x00ec01d403240140 0x37fc01ff03ff03f0

def z787 : W := mkw 0x04ffddf6f8080080 0x3cfffffffe380180

def z788 : W := mkw 0x08f7ba0000b6b800 0x3bfffe0001ff9c00

def z789 : W := mkw 0x02ec01d5032d01e0 0x26fc01e703bf03f0

def z790 : W := mkw 0x460845fffc4907e5 0xc40001fffc0003ff

def z791 : W := mkw 0x04ffddf6f8000000 0xfcfffffffc00038f

def z792 : W := mkw 0x4019109834583685 0xfffb11f8fff8ffff

def z793 : W := mkw 0x02ee81dd036d43e0 0x37ff01ff03ff63f0

def z794 : W := mkw 0x04ffddf6f8000000 0x187ffe7ffc000000

def z795 : W := mkw 0x830845ffcc4907fe 0xc40001fffc0003ff

def z796 : W := mkw 0x0837ba0000b6f800 0x113cfe00007f1c00

def z797 : W := mkw 0x4019109034183485 0xfbbb1180fe78fd8f

def z798 : W := mkw 0x0900220904f7be3c 0x0300000001ff9e7c

def z799 : W := mkw 0x04d3dd62f8000000 0x3cc7fffffc000000

def z800 : W := mkw 0x80c2e160c380c15a 0xfec3f1f8ff80e3ff

def z801 : W := mkw 0x02ec01dd036d03e0 0x3ffcffff03ff03f0

def z802 : W := mkw 0x48eeaa9837eece85 0xc444ef98fd87038f

def z803 : W := mkw 0x40191099345936a5 0x113c101f1c7f1c00

def z804 : W := mkw 0x4300220907ffbffd 0xc300000003ffffff

def z805 : W := mkw 0x80c2e762cb82c95a 0xffc7ffffffc7ffff

def z806 : W := mkw 0x0100220904d3be3c 0x0300000003fffe7c

def z807 : W := mkw 0x041bdcb6f8000000 0x0803fe1ffc000000

def z808 : W := mkw 0x00080099004902a0 0x377c007f01ff0270

def z809 : W := mkw 0x4019109834583685 0xd9bb1198fe78fd8f

def z810 : W := mkw 0x4019109834583685 0xcbbb1180fe78ff8f

def z811 : W := mkw 0x0000662288828818 0x3f44fe7f9dc79e7c

def z812 : W := mkw 0x4913fe22bc92fc1d 0xc803fe00fc00fc0f

def z813 : W := mkw 0x0000442288000000 0x0444ee7f9c000000

def z814 : W := mkw 0x010866ba8cca8e9c 0x3fb8ff989e789f8c

def z815 : W := mkw 0x0b00220907fffffc 0x0300000003fffffc

def z816 : W := mkw 0x00e6a20003a6c800 0x3bfffe0003fffc00

def z817 : W := mkw 0x82e6e164c3a4c15a 0xeec3e1e0e380e3ff

def z818 : W := mkw 0x0300220904cb8ffc 0x0300000001c79ffc

def z819 : W := mkw 0x0024220000a68800 0x3b7cfe0001ff9c00

def z820 : W := mkw 0x040845f6f8000000 0x0c00fffffc000000

def z821 : W := mkw 0x04ffddf6f8240000 0x3dfffffffc7f0000

def z822 : W := mkw 0x0a1bbbdd00dbfbe0 0x0c03ffff0000fff0

def z823 : W := mkw 0x80c2e160c380c15a 0xc68301e0e380e3ff

def z824 : W := mkw 0x02ec01dd076d07e4 0x37fc01ff03ff9ffc

def z825 : W := mkw 0x80c2e160c380c15a 0xcc43e1e0e180e3ff

def z826 : W := mkw 0x04ffddf6f8000000 0x3efffffffd800270

def z827 : W := mkw 0x0000000003000140 0xee830180e380e3ff

def z828 : W := mkw 0x0100220904c38e3c 0xc300000003c7ffff

def z829 : W := mkw 0x04244c2688000000 0x3c44fe7f9c000000

def z830 : W := mkw 0x0008009804480684 0xffbb1198fe78ff8f

def z831 : W := mkw 0x08f7bb4003b6f940 0x3bffff8003fffd80

def z832 : W := mkw 0x02ec01dd036d03e0 0x07b801ff03ff03f0

def z833 : W := mkw 0x82ec01dd436d03e2 0xf7fc01ff63ff03f3

def z834 : W := mkw 0x06ffddf6f82c0080 0x3cfffffffc380000

def z835 : W := mkw 0x450845fffc4906bd 0xc40001fffc0003ff

def z836 : W := mkw 0x08f7ba0003b6f800 0x33fcfe0003ff1c00

def z837 : W := mkw 0x8100220904c38f7e 0xc300000001c79fff

def z838 : W := mkw 0x0100220904c38e3c 0x000000000187027c

def z839 : W := mkw 0x00ffdcb2b8000000 0x3cfffffffc000000

def z840 : W := mkw 0x08f7ba0003b6f800 0x137cfe0003fffc00

def z841 : W := mkw 0x4019109834583685 0xffff1198ffffff8f

def z842 : W := mkw 0x80e6e160c3a4c15a 0xeefbe1e0e3b8e3ff

def z843 : W := mkw 0x84ffddf6fb00415a 0xfcfffffffe0063ff

def z844 : W := mkw 0x08f7ba0003b6f800 0x11fffe0003ff7c00

def z845 : W := mkw 0x40191099345936a5 0xffbb1198ffffffff

def z846 : W := mkw 0x80004562c800015a 0xfc44fffffc0003ff

def z847 : W := mkw 0x05ffbbdd74c38e3c 0x03bb018061c79e7c

def z848 : W := mkw 0x02e40009036d03e0 0x37fc007f03ff03f0

def z849 : W := mkw 0x88f7ba0003b6f81a 0xfbfffe0003fffc0f

def z850 : W := mkw 0x0100662b8cc38e3c 0x3d44fe7f9dc71c70

def z851 : W := mkw 0x80c2e562cb80c15a 0xeec3ffe0ff80e3ff

def z852 : W := mkw 0x04ffddf6f8000000 0x3ffffffffc409c00

def z853 : W := mkw 0x08f79a0000363800 0x117cfe00007f1c00

def z854 : W := mkw 0x0100622984c38e3c 0x0700006081c79e7c

def z855 : W := mkw 0x043d5cb6b8000000 0x107cfe7f1c000000

def z856 : W := mkw 0x0913fe228892f818 0x0803fe000000fc00

def z857 : W := mkw 0x040845f6f8000000 0x0444effffc000000

def z858 : W := mkw 0x44e6cd6ecc583685 0xc344ee670278ff8f

def z859 : W := mkw 0x80c2c160c300415a 0xecc3e1e0e20063ff

def z860 : W := mkw 0x08353a0003b6f800 0x3b7cfe0003fffc00

def z861 : W := mkw 0x80c2e160c380c15a 0xffc7e1e0e3c7e3ff

def z862 : W := mkw 0x03ec67f68fae8ddc 0x08b8ff809e389d8c

def z863 : W := mkw 0x043f9c9638000000 0x183ffe1f1c000000

def z864 : W := mkw 0x011176228c92bc1c 0x0803fe009c00fc0c

def z865 : W := mkw 0x04004566c8000000 0x3c44fe7f9c000000

def z866 : W := mkw 0x80c2814043004142 0xeec301e0e380e3ff

def z867 : W := mkw 0x80c2e360c382c95a 0xefc3e1e0e3c7ffff

def z868 : W := mkw 0x00f7dd62c8000000 0x3cfffffffc000000

def z869 : W := mkw 0x043d5cb6b8000000 0x3cfffffffc000000

def z870 : W := mkw 0x00e4000103250020 0x33fc006703ff0070

def z871 : W := mkw 0x06ffddf6f80801c0 0x3cfffffffc000180

def z872 : W := mkw 0x0100662b8cc38e3c 0x1944fe7f9dc79c7c

def z873 : W := mkw 0x0000442288000000 0x3f44fe7f9c409c00

def z874 : W := mkw 0x02ec01dd036d03e0 0x3ffc01ff83ff83fc

def z875 : W := mkw 0x04ff9c9638000000 0x107cfe1f1c000000

def z876 : W := mkw 0x80e6e360c3a6c95a 0xffffffe0e3ffffff

def z877 : W := mkw 0x80c2e360c382c95a 0xeec3ffe0e380ffff

def z878 : W := mkw 0x81c2e762cb82c95a 0xeec3efe0e380e3ff

def z879 : W := mkw 0x0000442288000000 0x3e44fe7f9d800270

def z880 : W := mkw 0x04ffddf6f8103000 0xfffffffffe78ff8f

def z881 : W := mkw 0x0011100804503604 0xffbb1198fe78ff8f

def z882 : W := mkw 0x4011100934513625 0xff47107ffdc7fe7f

def z883 : W := mkw 0x00f5320003b6b800 0x3bfffe0003fffc00

def z884 : W := mkw 0x0af7bb4403b6f940 0x3bfffe0003fffc00

def z885 : W := mkw 0x80c2e160c380c15a 0xc4c3e1e0e38063ff

def z886 : W := mkw 0x00c0616083808158 0xeec3e1e0e380e3ff

def z887 : W := mkw 0x8913fe22cc92fc1e 0xc803fe00fc00fc0f

def z888 : W := mkw 0x8c13fe22f892f81a 0xc803fe00fc00fc0f

def z889 : W := mkw 0x04ff9c9638000000 0x3cffff9ffc000000

def z890 : W := mkw 0x040844b6b8000000 0x3c44fe7f9c000000

def z891 : W := mkw 0x02e4014d03650360 0x37fc007f03ff0270

def z892 : W := mkw 0x043fddf6f8000000 0x1c3ffffffc000000

def z893 : W := mkw 0x80006160c080815a 0xeec3e1e0e380e3ff

def z894 : W := mkw 0x04ffddf6f8000018 0x3cfffffffc00027c

def z895 : W := mkw 0x04ffddf6fb000140 0x3cfffffffd800070

def z896 : W := mkw 0x88f7ba0003b6f942 0xfbfffe0003fffd83

def z897 : W := mkw 0x041955f6f8000000 0x3cfffffffc000000

def z898 : W := mkw 0x04f7dd66f8000000 0x3c47fe7ffc000000

def z899 : W := mkw 0x04ff9dd678000000 0x38ffff9f7c000000

def z900 : W := mkw 0x04004422f8000000 0x3c44fe7ffc000000

def z901 : W := mkw 0x0300220907e78f7c 0x0300000001c79e7c

def z902 : W := mkw 0x40191099345936a5 0xffbb11fffe78ffff

def z903 : W := mkw 0x00ec01dd03650220 0x37fc01ff03ff0270

def z904 : W := mkw 0x80c2e160c380c15a 0xfec7ffe0e380e3ff

def z905 : W := mkw 0x0100220904c38e3c 0x3344000001c79e7c

def z906 : W := mkw 0x8ce6ef66cba6c95a 0xeec7efe7e387e3ff

def z907 : W := mkw 0x800000000000015a 0xee830180e200e3ff

def z908 : W := mkw 0x88f7ba0043b6f802 0xfbfffe0063fffc03

def z909 : W := mkw 0x02ec01dd036d03e0 0x03fc01e703ff03f0

def z910 : W := mkw 0x0813ba0003b6f800 0x3bbbfe0003fffc00

def z911 : W := mkw 0x02ec01dd036d03e0 0x3fff01ff03ffe3f0

def z912 : W := mkw 0x04ffddf6f8000000 0x18bfff9ffc000000

def z913 : W := mkw 0x02ec01dd036d03e0 0xf7fc01ffe3ff03ff

def z914 : W := mkw 0x08f7ba0003b6f800 0xfbffff8063fffd83

def z915 : W := mkw 0x041bdcb2f8000000 0x3cfffffffc000000

def z916 : W := mkw 0x84ffddf6fb004142 0x3cfffffffc000000

def z917 : W := mkw 0x86ffddf6fb2c41c2 0xfcfffffffe386183

def z918 : W := mkw 0x0019109030103000 0xffbb1198fe78ff8f

def z919 : W := mkw 0x0100662b8cc38e3c 0x3fc7fe7f9fc7fe7c

def z920 : W := mkw 0x84ffddf6fb004142 0xfeffffffff8063f3

def z921 : W := mkw 0x04ffddf6f8000140 0x3cfffffffc0003f0

def z922 : W := mkw 0x80c2c160c300415a 0xee8301e0e200e3ff

def z923 : W := mkw 0x44ffddf6f8183081 0xfffffffffe78fd83

def z924 : W := mkw 0x80c2e160c380c15a 0xfffbe1e0e3f8e3ff

def z925 : W := mkw 0x42ec01dd376d07e5 0xffff01ffffffe3ff

def z926 : W := mkw 0x08f7ba0003b6f800 0x197ffe0001fffc00

def z927 : W := mkw 0x0011542288103000 0x3ffffe7f9e78fc00

def z928 : W := mkw 0x800020000380c15a 0xc28301806380e3ff

def z929 : W := mkw 0x08f7ba0000b6f800 0x39fffe00007ffc00

def z930 : W := mkw 0x02ec01dd036d03e0 0x157c01ff01ff03f0

def z931 : W := mkw 0x0100260b0cc38e24 0x3f44fe7f1dc79e70

def z932 : W := mkw 0x08f7ba0003b6f800 0x19bffe00027ffc00

def z933 : W := mkw 0x00ffddf688000000 0x3cffffff9c000000

def z934 : W := mkw 0x822ee0bdc0edc2ba 0xd93fe01fe07fe00f

def z935 : W := mkw 0x08e6aa0003a6c800 0x3bfcfe0003ff9c00

def z936 : W := mkw 0x84ffddf6f8004002 0xfcfffffffc006003

def z937 : W := mkw 0x02ec01d5032d01e0 0x34fc01ff03bf01f0

def z938 : W := mkw 0x04ffddf6f8000000 0x3efffffffc00820c

def z939 : W := mkw 0x08f53a0003b6b800 0x3bfcfe0003ff9c00

def z940 : W := mkw 0x02ec01d5032d01e0 0x007c006701bf0070

def z941 : W := mkw 0x80c2a1404380c15a 0xee830180e380e3ff

def z942 : W := mkw 0x88e6e960c3a4c15a 0xeec3e1e0e380e3ff

def z943 : W := mkw 0x40191099345936a5 0xffbf119ffe7fff8f

def z944 : W := mkw 0x08f7dc228b347000 0x3cfffe7f9e386000

def z945 : W := mkw 0x453d1e9f3c5b3ea5 0x113c1e1f1c7f1c00

def z946 : W := mkw 0x04e6cd66c8000000 0x1044fe7f1c000000

def z947 : W := mkw 0x88c2eb60c382c95a 0xeec3efe0e380e3ff

def z948 : W := mkw 0x08f7ba0003b6f800 0x3fffff8003ffff80

def z949 : W := mkw 0x46ffddf6fb3c31c1 0xfcfffffffe386183

def z950 : W := mkw 0x02ec01dd036d03e0 0xf7ff01ff63ff63f3

def z951 : W := mkw 0x04eecdf6f8000000 0x34fceffffc000000

def z952 : W := mkw 0x401954b2b8183081 0xfcfffffffe386183

def z953 : W := mkw 0x4100220904cb8ebd 0xc300000001c79fff

def z954 : W := mkw 0x0000442288000000 0x0c00fe7f9c000000

def z955 : W := mkw 0x8900220907f7ff7e 0xc300000003ffffff

def z956 : W := mkw 0x0011542288000000 0x3cfffe7f9c000000

def z957 : W := mkw 0x4513fe22fc92bc1d 0xc803fe00fc00fc0f

def z958 : W := mkw 0x04e6cd66c8000000 0x3cc7fffffc000000

def z959 : W := mkw 0x0effddf6fb3c71c0 0x3cfffffffe386180

def z960 : W := mkw 0x41191299345b3ea5 0x113810181c7f1c00

def z961 : W := mkw 0x04ffddf6fb000000 0x3effffffff800000

def z962 : W := mkw 0x02ec01dd006d02a0 0x37fc01ff01ff0270

def z963 : W := mkw 0x01c0234907c38f7c 0x27c001e003c79ffc

def z964 : W := mkw 0x8002e160c380c15a 0xce03e1e0e380e3ff

def z965 : W := mkw 0x00c2a1400380c140 0xeec3e1e0e380e3ff

def z966 : W := mkw 0x8cff99d473347142 0xc0bb018062386183

def z967 : W := mkw 0x0100662b8cc38e3c 0x3b44fe7f1dc79c70

def z968 : W := mkw 0x0000442288000000 0x3cc7fffffc000000

def z969 : W := mkw 0x80c2a1404380c15a 0xe6c301e06380e3ff

def z970 : W := mkw 0x02ec01d5032d01e0 0x33fc01e703ff01f0

def z971 : W := mkw 0x08353a0000b6b800 0x117cfe0001ff1c00

def z972 : W := mkw 0x44ffddf6f8103001 0xfcfffffffc006003

def z973 : W := mkw 0x00eec5f6c8000000 0x3cfffffffc000000

def z974 : W := mkw 0x80c2e160c380c15a 0xfec7e1ffe380e3ff

def z975 : W := mkw 0x08f7ba0003b6f800 0x03ffee0003fffc00

def z976 : W := mkw 0x020801dd004903e0 0x37fc01ff03ff03f0

def z977 : W := mkw 0x04fd5df6b8000000 0x3cfcffff9c000000

def z978 : W := mkw 0x88f7bb4043b6f942 0xffffffe063fffff3

def z979 : W := mkw 0x0111320904d3be3c 0x3bbb100003fffe7c

def z980 : W := mkw 0x04ffddf6f8000000 0x10ffffff7c000000

def z981 : W := mkw 0x0413dc22f8000000 0x0c03fe7ffc000000

def z982 : W := mkw 0xc4ffddf6fb1871c3 0xfcfffffffe386183

def z983 : W := mkw 0x00c2e0208380c018 0xeec3e1e0e380e3ff

def z984 : W := mkw 0x00dbd5f2f8000000 0x3cfffffffc000000

def z985 : W := mkw 0x0100220904c38e3c 0x0100000000479c0c

def z986 : W := mkw 0x09f7ba0907f7fe3c 0x03bb000003fffe7c

def z987 : W := mkw 0x00c045628b000140 0x3ec4ffff9f8003f0

def z988 : W := mkw 0x04ffddf6f8000000 0x3efffffffe000380

def z989 : W := mkw 0x00f7ba0003a68800 0x3bfffe0003ff9c00

def z990 : W := mkw 0x80e6e160c380c15a 0xfeffe1e0e380e3ff

def z991 : W := mkw 0x4019109034183485 0xfcbb1198fe38fd8f

def z992 : W := mkw 0x04dbddf6f8000000 0x2cc3fffffc000000

def z993 : W := mkw 0x410844bbbc4906bd 0x0400007f9c00027c

def z994 : W := mkw 0x42191099347d36a5 0x113810181c7f1c00

def z995 : W := mkw 0x043fdcb6f8000000 0x3c7ffe7ffc000000

def z996 : W := mkw 0x82ee81dd436d43e2 0xffff01ffe3ffe3ff

def z997 : W := mkw 0x84ffddf6fb004142 0xfefffffffe00e38f

def z998 : W := mkw 0x04cac5f6f8000000 0x3cc7fffffc000000

def z999 : W := mkw 0x0000220000828800 0x3bfcfe0003ff9c00

def z1000 : W := mkw 0x0000040208000000 0x3844fe1f1c000000

def z1001 : W := mkw 0x80c2c160c300415a 0xe6c301e0e38063ff

def z1002 : W := mkw 0x0100220904c38e3c 0x0000000000009e7c

def z1003 : W := mkw 0x0100220904cb8ebc 0x0300000003ff9ffc

def z1004 : W := mkw 0x04ffddf6fb240000 0x3cfffffffe380000

def z1005 : W := mkw 0x0000442288000000 0x1804fe1f9c000000

def z1006 : W := mkw 0x4cffddf6fb3c7081 0xfcfffffffe386183

def z1007 : W := mkw 0x04ffddf6f8103000 0x3dfffffffc781c00

def z1008 : W := mkw 0x02ec01dd036d03e0 0x04fc01ff03bf03f0

def z1009 : W := mkw 0x041bddf6f8000000 0x3c47fffffc000000

def z1010 : W := mkw 0x44ffddf6f8183081 0x3cfffffffc380000

def z1011 : W := mkw 0x08f7ba0003b6f800 0x3ffffe189ffffc00

def z1012 : W := mkw 0x8002e020c380c15a 0xee83e180e380e3ff

def z1013 : W := mkw 0x0100220904c38e3c 0x3b00100001c79e7c

def z1014 : W := mkw 0x0100462b8c430e24 0x3f44fe7f9dc71e70

def z1015 : W := mkw 0x08f7ba0033b6f800 0x3bfffe00fffffc00

def z1016 : W := mkw 0x0000220904c38e24 0x3f44fe7f9dc79e7c

def z1017 : W := mkw 0x0cf7ba0073b6f800 0x3bfffe0063fffc00

def z1018 : W := mkw 0x08353a0000b6b800 0x193cfe00007f9c00

def z1019 : W := mkw 0x04ffddf6fb000140 0x3cfffffffe000180

def z1020 : W := mkw 0x04ff9dd638000000 0x3cffffff1c000000

def z1021 : W := mkw 0x0013dc2288000000 0x3c47fe7f9c000000

def z1022 : W := mkw 0x002c44b688000000 0x3c7cfe7f9c000000

def z1023 : W := mkw 0x02ec01dd036d03e0 0x11fc01ff03ff01f0

def z1024 : W := mkw 0x08f7ba0003b6f800 0x3ffffe6003fffe70

def z1025 : W := mkw 0x84c2ed62cb80c15a 0xeec3efe0e380e3ff

def z1026 : W := mkw 0x80c281404300415a 0xc0830180620063ff

def z1027 : W := mkw 0x02ee89dd036d03e0 0x37fcefff03ff03f0

def z1028 : W := mkw 0x8002e160c080c15a 0xee83e1e0e200e3ff

def z1029 : W := mkw 0x001954b2b8000000 0x3c7cfe7f9c000000

def z1030 : W := mkw 0xc113f622fc92fc1f 0xc803fe00fc00fc0f

def z1031 : W := mkw 0x83e6e767cba7c97a 0x0044ee6701870070

def z1032 : W := mkw 0x80c2e562cb80c15a 0xeec3e1ffff80e3ff

def z1033 : W := mkw 0x00c2e160c0808018 0xeec3e1e0e380e3ff

def z1034 : W := mkw 0x010066238c838c3c 0x3c44fe7f9d879c7c

def z1035 : W := mkw 0x88f7bb4003b6f95a 0xffffffe003ffffff

def z1036 : W := mkw 0x00e4442288000000 0x3cfcfe7f9c000000

def z1037 : W := mkw 0x0900220907f7fe24 0x0300000003fffc00

def z1038 : W := mkw 0x000844b288000000 0x3cfcffff9c000000

def z1039 : W := mkw 0x84ffddf6f800015a 0xfefffffffe00e3ff

def z1040 : W := mkw 0x00c2c160c3000140 0xeec3e1e0e380e3ff

def z1041 : W := mkw 0x80c2e160c080c15a 0xecc3e1e0e000e3ff

def z1042 : W := mkw 0x00c801d9034903e0 0x37fc01ff03ff03f0

def z1043 : W := mkw 0x00fd55f6b8000000 0x3cfffffffc000000

def z1044 : W := mkw 0x04ffddf6f8103000 0x3cfffffffc00fc00

def z1045 : W := mkw 0x00f7ba000092b800 0x3bfffe0003fffc00

def z1046 : W := mkw 0x44ffddf6f8183081 0xfefffffffe38e38f

def z1047 : W := mkw 0x4019109834583685 0xffffff98fe78ff8f

def z1048 : W := mkw 0x08f7ba0003b6f800 0x0bbbfe0003fffc00

def z1049 : W := mkw 0x020801dd036d03e0 0x37b801ff03ff03f0

def z1050 : W := mkw 0x433d169f3c7f3ea5 0x113c1e1f1c7f1c00

def z1051 : W := mkw 0x06ffddf6fb240140 0x3cfffffffc000000

def z1052 : W := mkw 0x80c2e160c380c15a 0xffc3f1e0e3c0ffff

def z1053 : W := mkw 0x08f7bb4003b6f940 0x3bfffe6003fffc70

def z1054 : W := mkw 0x08f7ba0003b6f800 0x3fffff80e3fffc00

def z1055 : W := mkw 0x84ffddf6f800015a 0x3cfffffffc000070

def z1056 : W := mkw 0x8300220907efcffe 0xc300000003ffffff

def z1057 : W := mkw 0x8002e160c080c15a 0xee43e1e0e180e3ff

def z1058 : W := mkw 0x08f7bb4043b6f800 0x3bffff8063fffc00

def z1059 : W := mkw 0x0eff99d4733c71c0 0x00bb018062386180

def z1060 : W := mkw 0x04ffddf6f8000000 0x3ffffffffe780000

def z1061 : W := mkw 0x80004160c000015a 0xcc0301e0e000e3ff

def z1062 : W := mkw 0x42ec01dd076d07e5 0xf7fc01ff03ff03ff

def z1063 : W := mkw 0x02e4014503250160 0x37fc01e703ff03f0

def z1064 : W := mkw 0x0024000900650220 0x377c007f01ff0270

def z1065 : W := mkw 0x022c009d006d02a0 0x37fc01ff03ff03f0

def z1066 : W := mkw 0x00f79c0208000000 0x38fffe1f1c000000

def z1067 : W := mkw 0x0000014000000140 0xee8301e0e200e3ff

def z1068 : W := mkw 0x04115c22b8000000 0x3c44fe7f9c000000

def z1069 : W := mkw 0x80e6e960c380c15a 0xeec7efe0e380e3ff

def z1070 : W := mkw 0x41117622bc92bc1d 0x0800fe009c009c0c

def z1071 : W := mkw 0xc10845fbfc4907ff 0xc40001fffc0003ff

def z1072 : W := mkw 0x8100662b8cc3ce3e 0xff44fe7f9dc7fe7f

def z1073 : W := mkw 0x043fdcb6f8000000 0x103cfe1f1c000000

def z1074 : W := mkw 0x80c2e160c380c15a 0xca83e180e380e3ff

def z1075 : W := mkw 0x0100662b8cc38e3c 0x3ffcfe7f9fff9e7c

def z1076 : W := mkw 0x0900220904d3fe3c 0x0300000001c7fe7c

def z1077 : W := mkw 0x0100662388838838 0x3f44fe7f9dc79c70

def z1078 : W := mkw 0x4019109034183485 0xeebb1180fe38ff8f

def z1079 : W := mkw 0x04ffddf6f8000000 0xfcfffffffc00e00f

def z1080 : W := mkw 0x4219109d345936a5 0x1138101f1c781c00

def z1081 : W := mkw 0x04ffddf6f8000000 0x3c7cfe7f9c000000

def z1082 : W := mkw 0x043fdcb6f8000000 0x3cbfff9ffc000000

def z1083 : W := mkw 0x06ffddf6fb2c01c0 0x3fffffffffff0180

def z1084 : W := mkw 0x8100220904c3ce3e 0xc300000001c7fe7f

def z1085 : W := mkw 0x4019109834583685 0xccbb1198fe38ff8f

def z1086 : W := mkw 0x0811320003b6f800 0x3bfffe0003fffc00

def z1087 : W := mkw 0x88e6eb60c3a6c95a 0xffffefe0e3ffe3ff

def z1088 : W := mkw 0x08f7ba0003b6f800 0xfbfffe0003ffff8f

def z1089 : W := mkw 0x0000402080000018 0xee8301e0e200e3ff

def z1090 : W := mkw 0x0000442b8c410624 0x3f44fe7f9dc79e7c

def z1091 : W := mkw 0x0100220904c38e3c 0x2f00000081c79e7c

def z1092 : W := mkw 0x88f7bb4043b6f942 0xffffff80e3ffff8f

def z1093 : W := mkw 0x0100662b8cc38e3c 0xff47fe7ffdc7fe7f

def z1094 : W := mkw 0x02ec01dd076d07e4 0x37fc11ff1fff1ff0

def z1095 : W := mkw 0x80c2e160c380c15a 0xc2c3e1e06380e3ff

def z1096 : W := mkw 0x0100220904c38e3c 0xef830180e3c7ffff

def z1097 : W := mkw 0x0cf7bb4443b6f800 0x3bfffe0003fffc00

def z1098 : W := mkw 0x02ec009d036d02a0 0x37fc007f03ff0270

def z1099 : W := mkw 0x0100662b8cc38e3c 0x3fc4ffff9fc79ffc

def z1100 : W := mkw 0x0000000900410220 0x37fc007f03ff0270

def z1101 : W := mkw 0x0000442288000018 0x3c44fe7f9c00027c

def z1102 : W := mkw 0x08f7bb4403b6f800 0x3bfffe6703fffc00

def z1103 : W := mkw 0x0000442288000000 0x3e44fe7f9c00820c

def z1104 : W := mkw 0x00d3b2000392f800 0x3bfffe0003fffc00

def z1105 : W := mkw 0x02ec01dd036d03e0 0x35fc01ff01ff0070

def z1106 : W := mkw 0x001132000092b800 0x3b7cfe0001ff9c00

def z1107 : W := mkw 0x48f7ba0033b6f801 0xfbfffe0063fffc03

def z1108 : W := mkw 0x030844bf8c4906bc 0x0400007f9c00027c

def z1109 : W := mkw 0x01e4220907e78e3c 0x33fc000003ff9e7c

def z1110 : W := mkw 0x08e6aa0003b6f800 0x33fcee0003fffc00

def z1111 : W := mkw 0x040acdf6f8000000 0x0400effffc000000

def z1112 : W := mkw 0x8ce6ef66cba6c95a 0x0044ee6701870070

def z1113 : W := mkw 0x08f7ba0003b6f800 0x3ffffe0083fffe0c

def z1114 : W := mkw 0x80004160c000015a 0xc48301e0e20063ff

def z1115 : W := mkw 0x0100662b8cc38e3c 0x1544fe7f9dc71e7c

def z1116 : W := mkw 0x04ffddf6f8000000 0x3efffffffe00e000

def z1117 : W := mkw 0x4119329934dbbebd 0xc3bb018063ffffff

def z1118 : W := mkw 0x4119149b3c5936a5 0x1138101f1c781c00

def z1119 : W := mkw 0x070845fffc4907fc 0x040001fffc0003fc

def z1120 : W := mkw 0x04f7dd66c8000000 0x3cfffe7f9c000000

def z1121 : W := mkw 0x022c01dd006d03e0 0x377c01ff01ff03f0

def z1122 : W := mkw 0x84e6ed66cb80c15a 0xfec7ffffff80e3ff

def z1123 : W := mkw 0x0900220907e7ce3c 0x0300000001c79e7c

def z1124 : W := mkw 0x42ec01dd376d07e5 0x37fc01ff1fff03f0

def z1125 : W := mkw 0x81006369c4c38f7e 0xc70001e0e1c79fff

def z1126 : W := mkw 0x04ffddf6f8000000 0xfcfffffffe006183

def z1127 : W := mkw 0x84ffddf6fb00015a 0xfeffffffff8003ff

def z1128 : W := mkw 0x00e6cc2288000000 0x3c44fe7f9c000000

def z1129 : W := mkw 0x80c2e562cb80c15a 0xeec7efe7e380e3ff

def z1130 : W := mkw 0x02ee81dd036d03e0 0x3fffe1ff03ff03f0

def z1131 : W := mkw 0x04ffddf6fb240140 0x3fffffffffff03f0

def z1132 : W := mkw 0x02ec01dd036d03e0 0x3ffc11ff9fff03f0

def z1133 : W := mkw 0x02ec01dd036d03e0 0x3fff01ffe3ff03f0

def z1134 : W := mkw 0x04eecdf6c8000000 0x3cfcffff9c000000

def z1135 : W := mkw 0x04ffdcb6f8000000 0x38fffe1ffc000000

def z1136 : W := mkw 0x88f7ba0003b6f95a 0xffffff80e3ffffff

def z1137 : W := mkw 0x00c2c42288000000 0x3cc7fe7f9c000000

def z1138 : W := mkw 0x80006160c380c15a 0xee8301e0e380e3ff

def z1139 : W := mkw 0x04ffddf6f8103000 0x3cfffffffe386000

def z1140 : W := mkw 0x06ffddf6fb2c01c0 0x3effffffffb803f0

def z1141 : W := mkw 0x84ffddf6f800001a 0xfcfffffffc00000f

def z1142 : W := mkw 0x02ec01d503250160 0x37fc01ff03ff0070

def z1143 : W := mkw 0x430845ffbc4907fd 0xc40001fffc0003ff

def z1144 : W := mkw 0x04ffddf6fb343000 0x3ffffffffffffc00

def z1145 : W := mkw 0x89e6ef63cba7c97a 0x0044ee6701870070

def z1146 : W := mkw 0x0413dc22f8000000 0x1807fe1ffc000000

def z1147 : W := mkw 0x041bddf6f8000000 0x3cbbfffffc000000

def z1148 : W := mkw 0x04ec45f6f8000000 0x3cfcfffffc000000

def z1149 : W := mkw 0x02ec01dd036d03e0 0x377c007f01ff0270

def z1150 : W := mkw 0x00e444228b240000 0x3ffcfe7f9fff0000

def z1151 : W := mkw 0x80c2c160c000015a 0xeec3e1e0e200e3ff

def z1152 : W := mkw 0x00115422b8000000 0x3c47fe7ffc000000

def z1153 : W := mkw 0x80c2a0000380c15a 0xeec3e180e380e3ff

def z1154 : W := mkw 0x88c2e360c3a6c95a 0xeec3e1e0e387e3ff

def z1155 : W := mkw 0x02ec01dd336d03e0 0x37fc01ffffff03f0

def z1156 : W := mkw 0x00ec01dd004902a0 0x37fc01ff03ff03f0

def z1157 : W := mkw 0x0100662b8cc38e3c 0x0c44fe7f9d879e7c

def z1158 : W := mkw 0x0cffddf6fb347000 0x3ffffffffe78fc00

def z1159 : W := mkw 0x0300220904ef8ebc 0x0300000001ff9e7c

def z1160 : W := mkw 0x02ec01dd036d03e0 0xf7fc01ff03ffe3ff

def z1161 : W := mkw 0x00e4014903650360 0x37fc01ff03ff03f0

def z1162 : W := mkw 0x0aee89dd036d43e0 0x37fc01ff03ff03f0

def z1163 : W := mkw 0x043d5df6f8000000 0x3c7cfffffc000000

def z1164 : W := mkw 0x0000200000808018 0xee830180e380e3ff

def z1165 : W := mkw 0x84ffddf6f8000142 0xfcfffffffc000183

def z1166 : W := mkw 0x022c01dd036d03e0 0x173c01ff03ff03f0

def z1167 : W := mkw 0x82ee81dd436d43e2 0x37fc01ff03ff03f0

def z1168 : W := mkw 0x44ffddf6f8080081 0xfcfffffffc000183

def z1169 : W := mkw 0x4219109d345936a5 0xffbb119ffe78ff8f

def z1170 : W := mkw 0x0813ba000092f800 0x3bfffe0003fffc00

def z1171 : W := mkw 0x02ec01dd076d07e4 0x37fc01ff9fff03fc

def z1172 : W := mkw 0x00f7980003343000 0x3bfffe0003fffc00

def z1173 : W := mkw 0x02e4014d036d03e0 0x33fc006703ff03f0

def z1174 : W := mkw 0x0cffddf6f8107000 0x3cfffffffc006000

def z1175 : W := mkw 0x02e4014503250160 0x117c006701ff0070

def z1176 : W := mkw 0x022c009d006d02a0 0x117c007f01ff0070

def z1177 : W := mkw 0x010844bb8c4906bc 0x040001ff9c0003fc

def z1178 : W := mkw 0x0002c422c8000000 0x3c47fe7ffc000000

def z1179 : W := mkw 0x82ec01dd036d43e2 0xf7fc01ff03ff63f3

def z1180 : W := mkw 0x84e6e964c380c15a 0xeec3e1e0e380e3ff

def z1181 : W := mkw 0x0000662b88c38a20 0x3f44fe7f9dc79e70

def z1182 : W := mkw 0x8100220907c3cf7e 0x0300000001c79e7c

def z1183 : W := mkw 0x0100662b8cc38e3c 0x3744fe7f1dc71e70

def z1184 : W := mkw 0x42ec01dd336d03e1 0xf7fc01ff63ff03f3

def z1185 : W := mkw 0x02ec01dd036d03e0 0x137c007f03ff03f0

def z1186 : W := mkw 0x0100220907c3ce3c 0x0300000003c7fe7c

def z1187 : W := mkw 0x09117e228c92bc1c 0x0800fe009c009c0c

def z1188 : W := mkw 0x00e4456688000000 0x3c44fe7f9c000000

def z1189 : W := mkw 0x04ffddf6fb240000 0x3cfffffffd870000

def z1190 : W := mkw 0x000845f688000000 0x3c44ffff9c000000

def z1191 : W := mkw 0x4100220904d3be3d 0xc300000001c7fe7f

def z1192 : W := mkw 0x0100220904c38e3c 0x2740006001c79e7c

def z1193 : W := mkw 0x02ee81dd436d03e0 0x37ff01ff63ff03f0

def z1194 : W := mkw 0x08f7bb4003b6f800 0x3fffffe003fffc00

def z1195 : W := mkw 0x8100662bccc38e3e 0xff44fe7ffdc79e7f

def z1196 : W := mkw 0x02ec01dd076d07e4 0xffff11ffffffffff

def z1197 : W := mkw 0x80c2c562cb004142 0xfcc7fffffe006183

def z1198 : W := mkw 0x0000442288000000 0x3f44fe7f9dc70000

def z1199 : W := mkw 0x04ffddf6f8000000 0x0c47fffffc000000

def z1200 : W := mkw 0x08f7ba0003b6f800 0xfbfffe00e3fffc0f

def z1201 : W := mkw 0x0100662b8cc38e3c 0x1344fe7f1dc79e7c

def z1202 : W := mkw 0x4a00220907ffffe5 0xc300000003ffffff

def z1203 : W := mkw 0x0100220907c38f7c 0x0300000003c79ffc

def z1204 : W := mkw 0x04ffddf6f8000000 0x0cbbfffffc000000

def z1205 : W := mkw 0x04ffddf6fb004000 0x3cfffffffe006000

def z1206 : W := mkw 0x00c0456288000000 0x3cc4ffff9c000000

def z1207 : W := mkw 0x04e6cd66c8000000 0x0444ee7f9c000000

def z1208 : W := mkw 0x463d1c9f3c7d36a5 0x113c1e1f1c7f1c00

def z1209 : W := mkw 0x84c2e566cb80c15a 0xeec3e1e7e380e3ff

def z1210 : W := mkw 0x0cffddf6fb347000 0x3fffffffffff6000

def z1211 : W := mkw 0x88f7bb4043b6f942 0x3bfffe0003fffc00

def z1212 : W := mkw 0x80c2e160c3a4c15a 0xefc3e1e0e3ffe3ff

def z1213 : W := mkw 0x0837ba0000b6f800 0x3b7ffe0001fffc00

def z1214 : W := mkw 0x0100220907e78e3c 0x0300000003ff9e7c

def z1215 : W := mkw 0x02ec45f68b2c01c0 0x3cfcffff9e380180

def z1216 : W := mkw 0x88e6eb60c3a6c95a 0xffc7ffe0e3c7ffff

def z1217 : W := mkw 0x0837ba0003b6f800 0x1b3ffe0003fffc00

def z1218 : W := mkw 0x46ff99d4733c31c1 0xc0bb018062386183

def z1219 : W := mkw 0x0100220904c38e24 0x0300000001c79c00

def z1220 : W := mkw 0x0837ba0000b6f800 0x3bbffe00027ffc00

def z1221 : W := mkw 0x04ffddf6f8000000 0x34fcffff1c000000

def z1222 : W := mkw 0x03ec23dd07ef8ffc 0x03b8018003ff9ffc

def z1223 : W := mkw 0x0cffddf6fb244000 0x3cfffffffc000000

def z1224 : W := mkw 0x08379a0000363800 0x193ffe00007f1c00

def z1225 : W := mkw 0x4aff99d4333c71c1 0xc0bb018062386183

def z1226 : W := mkw 0x0000442288000000 0xfec7fffffe00e38f

def z1227 : W := mkw 0x0100662b8ccb8ebc 0x3f44fe7f9fff9ffc

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(1,[z0,z1,z2,z3,z4,z5]),(0,[z6,z1,z2,z7,z8,z4,z5]),(0,[z9,z1,z10,z7,z3,z4,z5])],[(0,[z11,z1,z2,z12,z3,z4,z5]),(0,[z13,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z14,z7,z3,z4,z5]),(1,[z15,z1,z2,z3,z4,z16]),(0,[z1,z17,z2,z7,z3,z4,z5]),(0,[z1,z2,z18,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z19,z4,z5]),(0,[z1,z20,z2,z7,z3,z4,z5]),(0,[z1,z2,z21,z7,z3,z4,z5])],[(0,[z1,z2,z7,z3,z22,z23,z5]),(1,[z1,z2,z3,z4,z5,z24]),(1,[z1,z2,z3,z4,z5,z25])],[(0,[z26,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z27]),(0,[z28,z1,z2,z7,z8,z4,z5])],[(0,[z11,z29,z1,z2,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z30]),(0,[z1,z31,z2,z7,z3,z4,z32]),(0,[z1,z7,z3,z4,z33,z5,z32]),(1,[z1,z2,z34,z3,z4,z5])],[(0,[z15,z1,z2,z35,z3,z4,z5]),(0,[z36,z1,z2,z7,z3,z4,z5]),(0,[z37,z1,z7,z3,z4,z38,z5]),(0,[z39,z1,z2,z7,z3,z40,z5])],[(0,[z41,z1,z2,z12,z3,z4,z5]),(0,[z1,z2,z7,z3,z42,z4,z5]),(1,[z1,z2,z3,z43,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z44]),(0,[z45,z1,z2,z7,z3,z4,z5]),(1,[z1,z7,z3,z4,z46,z5]),(0,[z1,z2,z7,z3,z4,z5,z47])],[(0,[z48,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z49,z5]),(0,[z15,z1,z2,z8,z3,z4,z5]),(0,[z15,z1,z2,z50,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z51,z52]),(0,[z1,z2,z7,z3,z4,z53,z5])]],
   [[(0,[z54,z1,z2,z7,z3,z4,z5]),(0,[z55,z1,z2,z7,z3,z4,z5]),(0,[z56,z1,z2,z7,z3,z4,z5]),(0,[z1,z57,z7,z58,z3,z4,z5]),(0,[z1,z2,z7,z59,z3,z4,z5]),(0,[z60,z1,z2,z7,z3,z4,z5])],[(1,[z1,z2,z7,z3,z4,z5]),(0,[z37,z1,z2,z7,z61,z4,z5]),(0,[z62,z1,z2,z7,z3,z4,z5]),(0,[z1,z63,z2,z7,z3,z4,z5]),(0,[z28,z1,z2,z7,z4,z5,z64])],[(0,[z65,z11,z1,z2,z3,z4,z5]),(0,[z66,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z67,z3,z4,z5]),(0,[z1,z2,z7,z3,z68,z4,z5]),(0,[z1,z2,z7,z3,z69,z4,z5])],[(0,[z1,z2,z7,z3,z4,z5,z70]),(0,[z1,z2,z7,z3,z71,z4,z5]),(0,[z1,z2,z7,z3,z4,z72,z5]),(0,[z1,z2,z7,z3,z4,z73,z5])],[(0,[z1,z1,z2,z7,z3,z4,z5]),(0,[z74,z11,z1,z2,z3,z4,z5]),(1,[z1,z2,z3,z75,z4,z5]),(0,[z1,z2,z76,z7,z3,z4,z5]),(0,[z1,z2,z7,z77,z3,z4,z5]),(1,[z78,z1,z2,z3,z4,z79]),(1,[z1,z2,z7,z80,z4,z5]),(0,[z1,z2,z7,z8,z81,z4,z5]),(0,[z1,z82,z2,z7,z3,z4,z5])],[(0,[z1,z2,z7,z83,z3,z4,z5]),(0,[z84,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z85,z7,z3,z4,z5]),(1,[z1,z2,z7,z8,z4,z86]),(1,[z87,z2,z7,z3,z4,z5])],[(0,[z1,z88,z2,z7,z3,z4,z5]),(0,[z1,z2,z89,z3,z4,z5,z79]),(0,[z1,z2,z7,z3,z4,z5,z90]),(0,[z1,z91,z2,z7,z3,z4,z5])],[(0,[z1,z2,z7,z3,z4,z5,z92]),(0,[z1,z2,z93,z7,z3,z4,z5]),(1,[z94,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z95,z3,z4,z5])]],
   [[(0,[z15,z1,z2,z3,z4,z5,z64]),(0,[z1,z2,z7,z3,z4,z96,z5]),(0,[z1,z2,z7,z3,z4,z97,z64]),(0,[z98,z1,z2,z7,z3,z4,z5]),(0,[z1,z87,z2,z7,z3,z4,z5])],[(0,[z99,z1,z2,z7,z3,z4,z5]),(0,[z100,z1,z2,z34,z3,z4,z5])],[(0,[z1,z101,z7,z3,z4,z38,z5]),(0,[z15,z1,z2,z3,z4,z33,z5]),(0,[z1,z2,z7,z3,z102,z4,z5]),(0,[z1,z103,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z104,z4,z5]),(0,[z1,z2,z105,z7,z3,z4,z106]),(0,[z1,z2,z7,z4,z107,z5,z108])],[(0,[z1,z2,z7,z109,z3,z4,z5]),(1,[z110,z101,z7,z3,z4,z5]),(0,[z15,z56,z1,z2,z3,z4,z5]),(0,[z111,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z112,z4,z5]),(0,[z1,z2,z7,z4,z113,z5,z64])],[(0,[z1,z2,z7,z114,z3,z4,z5]),(0,[z1,z2,z105,z7,z3,z4,z115]),(0,[z1,z2,z7,z116,z3,z4,z5]),(0,[z28,z1,z2,z7,z3,z4,z5])],[(0,[z117,z1,z7,z3,z4,z5,z32]),(0,[z1,z2,z7,z118,z3,z4,z5]),(0,[z1,z2,z7,z119,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z120,z5]),(0,[z1,z7,z3,z4,z97,z5,z121]),(0,[z56,z1,z7,z89,z3,z4,z5]),(0,[z1,z2,z122,z123,z3,z4,z5]),(0,[z124,z1,z2,z7,z3,z4,z5])],[(1,[z1,z2,z125,z7,z4,z5]),(0,[z15,z1,z2,z3,z4,z126,z5]),(0,[z1,z2,z7,z127,z3,z4,z5]),(1,[z74,z1,z2,z128,z4,z5]),(0,[z1,z2,z7,z3,z129,z4,z79]),(0,[z100,z1,z2,z7,z3,z4,z5])],[(0,[z11,z1,z2,z3,z4,z40,z5]),(0,[z1,z130,z2,z7,z3,z4,z5]),(0,[z1,z2,z35,z89,z3,z4,z5]),(0,[z100,z62,z1,z2,z7,z3,z4]),(1,[z131,z1,z2,z7,z113,z5])]],
   [[(0,[z15,z131,z1,z2,z3,z4,z5]),(0,[z29,z1,z2,z7,z3,z23,z5]),(0,[z132,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z133,z5])],[(0,[z1,z2,z123,z3,z128,z4,z5]),(0,[z134,z1,z2,z7,z3,z4,z38]),(0,[z135,z1,z2,z7,z3,z4,z5]),(0,[z136,z1,z2,z7,z3,z4,z5])],[(0,[z1,z2,z7,z137,z3,z4,z5]),(0,[z1,z2,z7,z3,z138,z4,z5]),(0,[z139,z1,z2,z7,z3,z4,z5])],[(0,[z140,z1,z2,z7,z3,z4,z5])],[(0,[z1,z20,z101,z7,z3,z4,z5]),(0,[z15,z11,z2,z7,z3,z4,z5]),(0,[z141,z1,z2,z7,z3,z4,z5]),(0,[z142,z1,z2,z7,z3,z4,z143]),(0,[z100,z94,z2,z7,z3,z4,z5])],[(0,[z1,z144,z2,z7,z3,z4,z5]),(0,[z15,z1,z2,z7,z3,z4,z126]),(0,[z145,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z146,z5]),(0,[z1,z2,z7,z3,z4,z147,z5])],[(0,[z1,z2,z7,z3,z148,z4,z5]),(0,[z149,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z150])],[(0,[z1,z151,z2,z7,z3,z4,z5]),(0,[z6,z2,z7,z152,z3,z4,z5]),(1,[z1,z7,z3,z4,z5,z121]),(0,[z1,z7,z3,z4,z38,z5,z32])]],
   [[(0,[z1,z2,z7,z3,z153,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z154]),(0,[z155,z1,z2,z7,z3,z4,z5])],[(0,[z15,z1,z2,z3,z4,z52,z5]),(0,[z156,z1,z2,z7,z3,z4,z5]),(0,[z157,z1,z2,z7,z3,z4,z5])],[(0,[z15,z1,z2,z3,z4,z86,z5]),(0,[z1,z2,z7,z3,z4,z158,z5])],[(0,[z110,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z159,z4,z5]),(0,[z74,z1,z2,z7,z128,z4,z5]),(0,[z1,z2,z7,z3,z160,z4,z5])],[(0,[z2,z50,z7,z161,z3,z4,z5]),(0,[z11,z1,z2,z3,z160,z4,z5]),(0,[z1,z2,z7,z162,z3,z4,z5]),(0,[z1,z2,z7,z3,z128,z4,z5])],[(0,[z11,z1,z2,z3,z128,z4,z5]),(0,[z1,z163,z2,z7,z3,z4,z5]),(0,[z1,z164,z2,z7,z3,z4,z5]),(0,[z1,z2,z165,z7,z3,z4,z5])],[(0,[z1,z2,z7,z3,z4,z5,z166])],[(0,[z142,z11,z1,z2,z3,z4,z5]),(0,[z167,z1,z2,z7,z3,z4,z5]),(0,[z142,z37,z1,z2,z7,z4,z5]),(0,[z1,z2,z7,z3,z4,z168,z5]),(0,[z1,z2,z7,z3,z4,z169,z5]),(0,[z1,z2,z7,z3,z170,z4,z5])]],
   [[(0,[z15,z1,z2,z3,z4,z113,z5]),(0,[z11,z1,z2,z3,z4,z5,z32]),(0,[z0,z1,z2,z3,z171,z4,z5])],[(0,[z15,z1,z57,z2,z3,z4,z5]),(0,[z1,z2,z123,z7,z3,z4,z5]),(0,[z1,z31,z2,z7,z3,z129,z4]),(0,[z1,z2,z7,z3,z129,z172,z5])],[(0,[z1,z2,z173,z152,z3,z4,z5]),(0,[z1,z2,z174,z7,z3,z4,z5]),(0,[z74,z1,z2,z122,z3,z4,z5]),(0,[z1,z2,z7,z175,z3,z4,z5])],[(0,[z176,z1,z2,z7,z3,z4,z5]),(0,[z15,z1,z2,z81,z3,z4,z5]),(0,[z1,z2,z7,z177,z3,z4,z5]),(0,[z178,z1,z2,z7,z3,z4,z5]),(0,[z1,z179,z2,z7,z3,z4,z5])],[(0,[z1,z2,z7,z3,z180,z4,z5]),(0,[z11,z1,z2,z177,z3,z4,z5]),(0,[z1,z2,z181,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z182,z4,z5]),(0,[z6,z1,z2,z7,z183,z4,z5]),(0,[z184,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z185,z4,z5]),(0,[z1,z2,z177,z3,z128,z4,z5]),(0,[z1,z186,z2,z7,z3,z4,z5]),(1,[z1,z2,z116,z3,z4,z5]),(1,[z1,z2,z7,z187,z4,z5])],[(0,[z1,z2,z7,z3,z4,z5,z24]),(0,[z1,z2,z7,z3,z4,z5,z25]),(0,[z188,z1,z2,z7,z3,z4,z5])],[(0,[z189,z15,z1,z2,z3,z4,z5]),(0,[z190,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z107,z5]),(0,[z1,z2,z7,z3,z4,z5,z79]),(0,[z1,z2,z7,z3,z4,z5,z191])],[(0,[z192,z15,z1,z2,z3,z4,z5]),(1,[z15,z1,z2,z3,z4,z126]),(0,[z11,z1,z2,z3,z4,z5,z79]),(0,[z11,z1,z2,z3,z4,z107,z5]),(0,[z1,z123,z7,z89,z3,z4,z5]),(0,[z1,z2,z193,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z194,z4,z5]),(0,[z195,z1,z2,z7,z3,z4,z5])]],
   [[(0,[z196,z1,z2,z7,z3,z4,z5]),(0,[z197,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z81,z183,z4,z5])],[(0,[z15,z1,z1,z2,z3,z4,z5]),(0,[z15,z1,z2,z3,z171,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z198]),(0,[z1,z2,z7,z3,z199,z4,z5]),(0,[z1,z2,z7,z3,z43,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z200]),(0,[z1,z7,z3,z183,z4,z46,z5]),(0,[z1,z2,z7,z3,z201,z4,z5])],[(0,[z1,z2,z7,z3,z4,z202,z5]),(0,[z203,z1,z2,z7,z3,z4,z5]),(0,[z204,z1,z2,z7,z3,z4,z5]),(0,[z205,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z206]),(0,[z1,z31,z7,z3,z4,z38,z5]),(0,[z207,z1,z2,z7,z3,z4,z5])],[(0,[z2,z7,z3,z23,z4,z52,z5]),(0,[z78,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z208]),(0,[z209,z1,z2,z7,z3,z4,z5])],[(0,[z117,z1,z101,z7,z3,z4,z5]),(0,[z37,z110,z1,z7,z3,z4,z5]),(0,[z1,z2,z7,z7,z3,z4,z5]),(1,[z1,z2,z7,z3,z4,z16]),(0,[z9,z1,z2,z7,z3,z52,z5]),(0,[z1,z2,z210,z7,z3,z4,z5]),(0,[z1,z31,z2,z7,z3,z4,z33]),(0,[z1,z211,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z8,z3,z4,z5]),(0,[z94,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z212,z7,z3,z4,z5])],[(0,[z117,z1,z2,z7,z3,z213,z5]),(0,[z11,z1,z2,z7,z3,z4,z5]),(0,[z11,z1,z2,z8,z3,z4,z5]),(0,[z1,z2,z7,z3,z22,z52,z5]),(0,[z1,z2,z7,z3,z214,z4,z5])],[(0,[z110,z1,z7,z58,z3,z4,z5]),(0,[z15,z65,z1,z2,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z215,z5]),(0,[z1,z2,z216,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z217]),(0,[z1,z218,z2,z7,z3,z4,z5]),(0,[z74,z1,z2,z7,z8,z4,z5]),(0,[z1,z2,z177,z3,z4,z5,z79])],[(1,[z1,z2,z219,z3,z4,z5]),(1,[z37,z1,z7,z61,z4,z5]),(0,[z220,z1,z2,z7,z3,z4,z5])]],
   [[(0,[z15,z74,z1,z2,z3,z4,z5]),(1,[z205,z1,z7,z3,z4,z5]),(0,[z1,z57,z2,z7,z3,z4,z5]),(0,[z1,z2,z122,z7,z177,z4,z5]),(0,[z1,z2,z35,z3,z4,z40,z5]),(0,[z100,z1,z2,z7,z3,z4,z172])],[(0,[z1,z2,z7,z3,z4,z221,z5]),(0,[z1,z2,z7,z3,z4,z222,z5])],[(0,[z41,z1,z2,z7,z3,z4,z5]),(0,[z142,z2,z7,z3,z171,z4,z5]),(0,[z1,z2,z7,z3,z4,z107,z223]),(0,[z1,z2,z224,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z225,z5]),(0,[z1,z2,z226,z7,z3,z4,z5])],[(1,[z6,z2,z7,z152,z4,z5]),(0,[z65,z227,z2,z7,z3,z4,z5]),(1,[z1,z2,z7,z228,z4,z5]),(0,[z62,z1,z2,z7,z228,z4,z5]),(0,[z1,z2,z7,z81,z3,z183,z5]),(0,[z1,z2,z7,z3,z4,z5,z229]),(0,[z1,z2,z7,z8,z4,z86,z5])],[(1,[z1,z230,z123,z3,z4,z5]),(0,[z74,z1,z2,z7,z4,z5,z64]),(0,[z1,z2,z7,z3,z4,z231,z5]),(0,[z1,z2,z7,z3,z4,z5,z232])],[(0,[z1,z233,z2,z7,z3,z4,z5]),(0,[z234,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z235,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z64])],[(0,[z15,z1,z2,z3,z4,z236,z5]),(0,[z9,z15,z1,z2,z3,z4,z5]),(0,[z1,z2,z7,z3,z237,z4,z5]),(0,[z238,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z239,z5])],[(0,[z117,z2,z12,z7,z3,z4,z5]),(0,[z117,z37,z1,z7,z3,z4,z5]),(0,[z11,z1,z2,z240,z3,z4,z5]),(0,[z39,z11,z1,z2,z3,z4,z5]),(1,[z1,z2,z173,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z33,z5]),(0,[z1,z2,z7,z3,z4,z241,z5]),(0,[z1,z2,z7,z3,z4,z242,z5])]],
   [[(0,[z15,z1,z2,z3,z243,z4,z5]),(0,[z15,z28,z1,z2,z3,z4,z5]),(0,[z11,z1,z2,z3,z4,z33,z5]),(0,[z1,z2,z7,z244,z3,z4,z5]),(0,[z1,z20,z7,z3,z4,z5,z32]),(0,[z1,z245,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z246,z5]),(0,[z1,z2,z7,z3,z247,z4,z5])],[(0,[z1,z2,z7,z3,z248,z4,z5]),(0,[z1,z2,z7,z3,z4,z249,z5]),(0,[z74,z1,z2,z3,z4,z5,z79]),(0,[z1,z2,z7,z8,z4,z113,z5]),(0,[z1,z2,z250,z7,z3,z4,z5])],[(0,[z251,z1,z2,z7,z3,z4,z5]),(0,[z252,z1,z2,z7,z3,z4,z5]),(0,[z142,z1,z2,z7,z3,z4,z198])],[(0,[z1,z2,z7,z3,z4,z126,z5]),(0,[z1,z2,z7,z3,z4,z223,z64]),(0,[z253,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z129,z4,z107])],[(0,[z37,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z254,z5]),(0,[z1,z255,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z256,z5])],[(0,[z15,z1,z2,z3,z22,z4,z5]),(0,[z15,z1,z2,z123,z3,z4,z5])],[(0,[z15,z11,z1,z2,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z257]),(0,[z1,z2,z7,z3,z52,z38,z5]),(0,[z1,z2,z7,z3,z258,z4,z5]),(1,[z62,z1,z7,z3,z4,z32]),(0,[z259,z1,z2,z7,z3,z4,z5])],[(1,[z1,z2,z7,z4,z260,z5]),(0,[z29,z2,z7,z3,z23,z4,z5]),(0,[z1,z2,z7,z3,z4,z261,z5]),(0,[z1,z2,z89,z3,z128,z4,z5])]],
   [[(0,[z15,z1,z2,z58,z3,z4,z5]),(0,[z1,z2,z7,z3,z3,z4,z5]),(0,[z1,z2,z3,z75,z171,z4,z5]),(0,[z62,z1,z7,z3,z4,z5,z32]),(0,[z262,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z263,z3,z4,z5]),(0,[z100,z1,z2,z7,z264,z4,z5])],[(0,[z265,z1,z2,z7,z3,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z64]),(0,[z266,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z267,z4,z5]),(0,[z1,z2,z7,z3,z268,z4,z5]),(0,[z1,z2,z7,z3,z269,z4,z5]),(0,[z270,z1,z2,z7,z3,z4,z5]),(1,[z1,z271,z7,z3,z4,z5]),(1,[z1,z2,z7,z3,z129,z172]),(0,[z272,z1,z2,z7,z3,z4,z5])],[(0,[z1,z2,z7,z3,z4,z5,z273]),(0,[z1,z2,z274,z12,z3,z4,z5]),(0,[z1,z2,z7,z3,z275,z4,z5]),(0,[z1,z2,z7,z3,z4,z276,z5]),(0,[z1,z2,z7,z3,z277,z4,z5]),(0,[z1,z2,z7,z3,z4,z278,z5])],[(0,[z15,z1,z101,z2,z3,z4,z5]),(0,[z279,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z280]),(0,[z281,z1,z2,z7,z3,z4,z5]),(0,[z282,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z283])],[(0,[z284,z1,z2,z7,z3,z4,z5])],[(0,[z1,z2,z7,z3,z4,z285,z5]),(0,[z1,z2,z7,z286,z3,z4,z5]),(1,[z1,z2,z122,z177,z4,z5]),(0,[z1,z2,z35,z177,z3,z4,z5]),(0,[z1,z2,z7,z81,z4,z5,z64])],[(0,[z11,z110,z1,z2,z3,z4,z5]),(0,[z1,z2,z287,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z52,z5]),(0,[z1,z2,z7,z288,z4,z97,z5]),(0,[z1,z31,z7,z3,z4,z33,z5])],[(0,[z15,z1,z2,z3,z129,z4,z5]),(0,[z11,z1,z2,z3,z4,z52,z5]),(0,[z1,z2,z289,z7,z3,z4,z5]),(0,[z290,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z291,z5]),(0,[z1,z2,z7,z3,z4,z86,z5])]],
   [[(0,[z131,z11,z1,z2,z3,z4,z5]),(0,[z11,z1,z2,z3,z4,z86,z5]),(0,[z292,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z293,z5]),(0,[z1,z2,z7,z3,z61,z4,z5]),(0,[z1,z2,z7,z3,z294,z4,z5]),(0,[z1,z2,z295,z7,z3,z4,z5]),(1,[z1,z2,z105,z3,z160,z5]),(0,[z1,z2,z7,z3,z296,z4,z5]),(0,[z1,z2,z35,z3,z4,z107,z5]),(0,[z1,z2,z297,z7,z3,z4,z5])],[(0,[z1,z101,z2,z7,z3,z4,z5]),(1,[z1,z2,z274,z3,z4,z5]),(0,[z1,z2,z50,z7,z3,z4,z5]),(0,[z11,z1,z2,z3,z61,z4,z5]),(0,[z1,z2,z7,z3,z4,z298,z5])],[(0,[z1,z2,z7,z3,z4,z299,z5]),(0,[z1,z2,z7,z300,z3,z4,z5]),(0,[z1,z2,z7,z3,z301,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z106]),(0,[z1,z2,z7,z3,z302,z4,z5])],[(0,[z1,z2,z7,z303,z3,z4,z5]),(0,[z11,z1,z230,z2,z3,z4,z5]),(0,[z304,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z305])],[(0,[z6,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z306,z4,z5]),(1,[z1,z2,z3,z4,z5,z307]),(0,[z1,z2,z308,z7,z3,z4,z5])],[(0,[z15,z1,z20,z2,z3,z4,z5]),(0,[z1,z2,z122,z89,z3,z4,z5]),(0,[z1,z2,z226,z3,z4,z86,z5])],[(0,[z15,z37,z1,z2,z3,z4,z5]),(0,[z1,z2,z7,z3,z309,z4,z5]),(0,[z310,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z311,z3,z4,z5]),(0,[z1,z2,z35,z7,z3,z4,z5]),(0,[z1,z2,z34,z7,z3,z4,z5])],[(0,[z312,z1,z2,z7,z4,z52,z5]),(1,[z1,z2,z7,z3,z4,z313]),(0,[z1,z2,z7,z3,z4,z314,z5])]],
   [[(0,[z117,z11,z1,z2,z3,z4,z5]),(0,[z1,z2,z7,z81,z3,z4,z5])],[(0,[z11,z1,z2,z81,z3,z4,z5]),(0,[z1,z2,z7,z3,z315,z4,z5]),(0,[z1,z2,z7,z3,z316,z4,z5]),(0,[z1,z2,z7,z3,z4,z317,z5]),(0,[z62,z1,z2,z7,z3,z4,z32]),(0,[z318,z1,z2,z7,z3,z4,z5]),(0,[z319,z1,z2,z7,z3,z4,z5])],[(0,[z1,z12,z7,z3,z4,z38,z5]),(0,[z11,z1,z2,z105,z3,z4,z5]),(0,[z320,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z321,z3,z4,z5])],[(0,[z1,z2,z125,z12,z7,z4,z5]),(0,[z15,z1,z2,z3,z23,z4,z5]),(0,[z322,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z86,z223]),(0,[z1,z2,z7,z3,z4,z5,z323]),(0,[z1,z2,z7,z3,z324,z4,z5]),(0,[z1,z2,z7,z3,z4,z32,z64]),(0,[z1,z2,z7,z3,z4,z5,z325])],[(0,[z1,z2,z7,z3,z326,z4,z5]),(0,[z327,z1,z2,z7,z3,z4,z5]),(0,[z39,z1,z2,z3,z4,z40,z5])],[(1,[z65,z2,z7,z3,z4,z223]),(0,[z1,z2,z328,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z329]),(0,[z1,z2,z7,z3,z4,z5,z330]),(0,[z100,z87,z2,z7,z3,z4,z5])],[(0,[z1,z2,z7,z3,z171,z4,z5])],[(0,[z331,z15,z1,z2,z3,z4,z5]),(0,[z11,z1,z2,z3,z171,z4,z5]),(0,[z1,z2,z7,z3,z4,z51,z5]),(0,[z65,z2,z7,z3,z4,z5,z223]),(1,[z1,z332,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z333,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z334])]],
   [[(0,[z335,z15,z1,z2,z3,z4,z5]),(0,[z1,z2,z7,z3,z336,z4,z5]),(0,[z337,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z338,z7,z3,z4,z5])],[(0,[z1,z2,z7,z3,z4,z339,z5]),(0,[z189,z1,z2,z7,z3,z4,z5]),(1,[z11,z2,z50,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z340]),(0,[z1,z2,z7,z3,z4,z341,z5]),(0,[z342,z1,z20,z7,z3,z4,z5]),(0,[z342,z1,z2,z7,z3,z22,z5]),(0,[z1,z2,z7,z3,z4,z343,z5])],[(0,[z192,z1,z2,z7,z3,z4,z5]),(0,[z110,z1,z7,z3,z4,z5,z32]),(1,[z1,z2,z7,z3,z4,z126]),(0,[z344,z11,z1,z2,z3,z4,z5]),(0,[z345,z11,z1,z2,z3,z4,z5]),(0,[z1,z2,z7,z219,z3,z4,z5]),(0,[z1,z2,z7,z3,z346,z4,z5])],[(0,[z1,z2,z347,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z23,z38,z5]),(0,[z1,z2,z93,z3,z23,z4,z5]),(0,[z131,z1,z2,z7,z81,z4,z5]),(0,[z1,z2,z7,z3,z183,z4,z5]),(1,[z1,z2,z7,z3,z4,z200])],[(0,[z15,z1,z2,z122,z3,z4,z5]),(0,[z11,z1,z2,z3,z183,z4,z5]),(0,[z1,z2,z7,z58,z8,z4,z5]),(0,[z1,z7,z3,z22,z4,z38,z5]),(0,[z1,z2,z7,z3,z4,z5,z348]),(0,[z100,z1,z2,z7,z3,z4,z349])],[(0,[z1,z2,z7,z3,z4,z350,z5]),(0,[z351,z1,z2,z7,z3,z4,z5]),(1,[z1,z2,z3,z4,z352,z5]),(0,[z1,z353,z2,z7,z3,z4,z5]),(0,[z354,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z81,z3,z113,z5]),(0,[z1,z2,z7,z3,z4,z355,z5])],[(0,[z1,z2,z7,z3,z4,z38,z5])],[(0,[z15,z1,z2,z152,z3,z4,z5]),(0,[z11,z1,z2,z3,z4,z38,z5]),(0,[z1,z2,z7,z3,z356,z4,z5]),(0,[z1,z2,z7,z3,z4,z97,z5]),(0,[z357,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z358,z5]),(0,[z1,z2,z7,z3,z4,z359,z5])]],
   [[(1,[z1,z2,z7,z3,z213,z5]),(0,[z11,z1,z2,z3,z4,z97,z5]),(0,[z1,z2,z7,z360,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z361,z5]),(0,[z1,z2,z7,z3,z129,z4,z64]),(0,[z362,z1,z2,z7,z3,z4,z5])],[(0,[z1,z363,z2,z7,z3,z4,z5]),(0,[z1,z20,z2,z7,z3,z22,z5]),(0,[z1,z2,z7,z228,z3,z4,z5]),(0,[z1,z2,z7,z3,z364,z4,z5])],[(0,[z6,z1,z2,z7,z171,z4,z5]),(1,[z365,z1,z2,z7,z3,z4]),(0,[z366,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z123,z35,z3,z4,z5]),(0,[z1,z2,z7,z58,z4,z5,z64]),(0,[z1,z367,z2,z7,z3,z4,z5]),(0,[z368,z1,z2,z7,z3,z4,z5])],[(0,[z1,z2,z7,z3,z4,z236,z5]),(0,[z1,z57,z2,z7,z58,z4,z5]),(0,[z369,z1,z2,z7,z3,z4,z5]),(1,[z1,z2,z7,z3,z4,z370])],[(1,[z15,z2,z161,z3,z4,z5]),(0,[z1,z2,z7,z371,z3,z4,z5]),(0,[z1,z372,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z373,z4,z5]),(0,[z1,z374,z2,z7,z3,z4,z5]),(1,[z1,z2,z7,z4,z5,z108]),(0,[z28,z1,z2,z7,z3,z4,z86]),(0,[z1,z2,z7,z4,z86,z5,z64])],[(0,[z1,z2,z7,z3,z243,z4,z5]),(0,[z1,z2,z7,z375,z3,z4,z5]),(0,[z1,z2,z7,z3,z376,z4,z5]),(0,[z100,z1,z2,z7,z3,z4,z79]),(0,[z100,z1,z2,z7,z3,z5,z349])],[(0,[z11,z1,z2,z375,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z377,z5]),(0,[z1,z2,z7,z378,z3,z4,z5]),(0,[z1,z2,z379,z7,z3,z4,z5]),(0,[z100,z1,z2,z7,z3,z4,z86])],[(0,[z11,z1,z2,z3,z4,z377,z5]),(0,[z1,z2,z380,z7,z3,z4,z5])]],
   [[(0,[z1,z2,z7,z381,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z382]),(0,[z15,z78,z1,z2,z3,z4,z5]),(0,[z1,z2,z7,z383,z3,z4,z5]),(0,[z1,z2,z122,z7,z128,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z384])],[(0,[z1,z2,z7,z3,z4,z5,z385]),(0,[z1,z2,z386,z7,z3,z4,z5]),(0,[z9,z1,z2,z7,z3,z4,z5]),(0,[z227,z1,z2,z7,z3,z4,z5]),(0,[z1,z332,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z387,z4,z5]),(0,[z1,z2,z7,z3,z4,z388,z5]),(0,[z1,z271,z2,z7,z3,z4,z5])],[(0,[z1,z389,z2,z7,z3,z4,z5]),(0,[z142,z15,z1,z2,z3,z4,z5]),(0,[z15,z1,z2,z3,z4,z5,z349]),(0,[z390,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z288,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z391,z5]),(0,[z1,z2,z7,z3,z22,z4,z5])],[(0,[z15,z6,z1,z2,z3,z4,z5]),(0,[z15,z1,z2,z3,z4,z5,z223]),(0,[z392,z11,z1,z2,z3,z4,z5]),(0,[z11,z1,z2,z3,z22,z4,z5]),(0,[z100,z65,z1,z2,z7,z3,z4]),(0,[z393,z1,z2,z7,z3,z4,z5])],[(0,[z394,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z395,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z396,z5]),(0,[z1,z397,z2,z7,z3,z4,z5]),(0,[z78,z1,z2,z35,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z398])],[(0,[z1,z2,z12,z7,z3,z4,z5]),(0,[z1,z2,z7,z399,z3,z4,z5]),(0,[z400,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z401,z7,z3,z4,z5])],[(0,[z117,z342,z1,z7,z3,z4,z5]),(0,[z1,z2,z7,z402,z3,z4,z5]),(0,[z11,z1,z2,z35,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z403,z5]),(0,[z1,z2,z122,z3,z4,z40,z5])],[(0,[z1,z2,z10,z7,z3,z4,z5]),(0,[z37,z1,z2,z7,z58,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z404]),(0,[z100,z1,z2,z7,z3,z129,z5])]],
   [[(0,[z11,z1,z2,z50,z3,z4,z5]),(1,[z1,z57,z7,z58,z4,z5]),(0,[z1,z2,z7,z405,z3,z4,z5]),(0,[z1,z2,z7,z3,z406,z4,z5]),(0,[z62,z1,z31,z7,z3,z4,z5]),(0,[z1,z2,z407,z7,z3,z4,z5]),(0,[z1,z408,z2,z7,z3,z4,z5])],[(0,[z1,z2,z409,z7,z3,z4,z5]),(1,[z39,z1,z2,z3,z40,z5])],[(0,[z13,z1,z2,z12,z7,z4,z5]),(0,[z11,z2,z50,z7,z3,z4,z5]),(0,[z74,z1,z2,z3,z128,z4,z5]),(0,[z39,z1,z2,z7,z3,z4,z5]),(0,[z410,z1,z2,z7,z3,z4,z5]),(0,[z411,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z264,z4,z5])],[(0,[z342,z11,z1,z2,z3,z4,z5]),(0,[z1,z230,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z412]),(0,[z1,z413,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z414,z3,z4,z5]),(0,[z1,z2,z35,z105,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z415,z5])],[(0,[z1,z2,z7,z416,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z417,z5]),(0,[z100,z1,z2,z7,z187,z4,z5])],[(0,[z227,z1,z2,z7,z3,z4,z223]),(0,[z418,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z419,z4,z5])],[(0,[z1,z2,z7,z3,z4,z370,z5]),(0,[z62,z1,z2,z7,z3,z129,z4])],[(0,[z1,z2,z7,z3,z4,z420,z5]),(0,[z421,z1,z2,z7,z3,z4,z5]),(0,[z351,z1,z2,z3,z4,z52,z5]),(0,[z1,z2,z7,z3,z4,z5,z307]),(0,[z422,z1,z2,z7,z3,z4,z5]),(0,[z1,z423,z2,z7,z3,z4,z5])]],
   [[(0,[z424,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z425,z7,z3,z4,z5]),(1,[z1,z2,z7,z3,z4,z143]),(0,[z37,z1,z57,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z426,z4,z5])],[(0,[z110,z1,z101,z7,z3,z4,z5]),(0,[z1,z2,z7,z427,z3,z4,z5]),(0,[z11,z1,z2,z3,z4,z5,z64]),(0,[z1,z2,z7,z3,z428,z4,z5]),(0,[z365,z1,z2,z7,z3,z4,z52]),(0,[z429,z1,z2,z7,z3,z4,z5])],[(0,[z117,z110,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z430]),(0,[z431,z1,z2,z7,z3,z4,z5])],[(0,[z11,z1,z20,z2,z3,z4,z5]),(0,[z1,z2,z7,z432,z3,z4,z5]),(0,[z1,z2,z122,z7,z8,z4,z5]),(0,[z1,z2,z7,z3,z4,z433,z5])],[(0,[z1,z2,z434,z7,z3,z4,z5]),(0,[z1,z2,z7,z435,z3,z4,z5]),(1,[z342,z1,z7,z3,z38,z5]),(0,[z1,z2,z7,z3,z4,z436,z5]),(1,[z1,z2,z7,z3,z4,z106]),(1,[z1,z2,z7,z3,z4,z437])],[(0,[z117,z1,z2,z7,z3,z148,z5]),(1,[z1,z2,z347,z3,z4,z5]),(0,[z15,z1,z2,z438,z3,z4,z5]),(0,[z15,z1,z2,z3,z4,z172,z5]),(0,[z15,z1,z2,z89,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z439,z5]),(0,[z1,z2,z7,z3,z440,z4,z5])],[(0,[z441,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z107,z97]),(0,[z56,z1,z2,z89,z3,z4,z5]),(1,[z1,z2,z7,z3,z4,z115]),(0,[z1,z2,z105,z3,z160,z4,z5])],[(0,[z6,z1,z2,z7,z152,z4,z5]),(0,[z1,z2,z152,z3,z43,z4,z5]),(0,[z1,z2,z173,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z442,z5]),(0,[z1,z2,z308,z3,z4,z97,z5]),(0,[z1,z2,z105,z3,z128,z4,z5]),(0,[z1,z2,z443,z7,z3,z4,z5])]],
   [[(0,[z117,z1,z31,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z23,z4,z5]),(1,[z351,z1,z2,z3,z4,z5]),(0,[z65,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z444,z7,z3,z4,z5]),(0,[z445,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z446,z5]),(0,[z1,z2,z7,z3,z4,z5,z447]),(0,[z1,z2,z448,z7,z3,z4,z5]),(0,[z1,z2,z7,z449,z3,z4,z5])],[(0,[z11,z1,z2,z3,z23,z4,z5]),(0,[z56,z1,z2,z123,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z450,z5]),(0,[z62,z1,z2,z7,z3,z4,z33]),(1,[z1,z165,z7,z3,z4,z5])],[(0,[z451,z1,z2,z7,z3,z4,z5]),(0,[z56,z11,z1,z2,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z452,z5]),(0,[z74,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z453,z5]),(0,[z454,z1,z2,z7,z3,z4,z5]),(0,[z78,z1,z2,z7,z3,z4,z79]),(0,[z1,z455,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z456])],[(0,[z1,z2,z457,z7,z3,z4,z5]),(1,[z11,z1,z2,z3,z4,z5]),(0,[z62,z11,z1,z2,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z4,z5]),(0,[z1,z2,z7,z458,z3,z4,z5]),(0,[z1,z2,z7,z3,z459,z4,z5]),(0,[z1,z2,z122,z177,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z460])],[(0,[z66,z11,z1,z2,z3,z4,z5]),(0,[z1,z2,z7,z8,z3,z4,z86])],[(0,[z15,z342,z1,z2,z3,z4,z5]),(0,[z1,z461,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z462,z3,z4,z5])],[(0,[z1,z20,z12,z7,z3,z4,z5]),(0,[z463,z1,z2,z7,z3,z4,z5]),(0,[z29,z1,z2,z7,z3,z52,z5]),(0,[z464,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z465,z5]),(0,[z466,z1,z2,z7,z3,z4,z5])],[(0,[z467,z1,z2,z7,z3,z4,z5])]],
   [[(0,[z15,z1,z2,z12,z3,z4,z5]),(0,[z1,z2,z7,z468,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z352,z5]),(0,[z1,z469,z7,z3,z183,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z470])],[(0,[z15,z15,z1,z2,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z471]),(1,[z134,z1,z2,z7,z3,z4]),(0,[z1,z2,z105,z3,z4,z5,z79]),(0,[z472,z1,z2,z7,z3,z4,z5])],[(0,[z331,z1,z2,z7,z3,z4,z5]),(0,[z15,z1,z2,z3,z4,z5,z16]),(0,[z1,z2,z7,z3,z473,z4,z5]),(0,[z474,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z475,z7,z3,z4,z5]),(0,[z1,z476,z2,z7,z3,z4,z5]),(0,[z37,z1,z2,z7,z3,z4,z313])],[(0,[z1,z2,z7,z477,z3,z4,z5]),(0,[z15,z29,z1,z2,z3,z4,z5]),(0,[z335,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z478,z4,z5]),(0,[z1,z2,z7,z479,z3,z4,z5]),(0,[z480,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z481])],[(0,[z11,z1,z2,z3,z478,z4,z5]),(0,[z1,z2,z7,z152,z3,z4,z5]),(0,[z142,z1,z2,z7,z8,z4,z5]),(0,[z312,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z482,z3,z4,z5]),(0,[z1,z2,z7,z483,z3,z4,z5]),(0,[z484,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z485,z4,z5]),(0,[z1,z2,z7,z486,z3,z4,z5])],[(0,[z1,z2,z7,z487,z3,z4,z5]),(1,[z142,z2,z7,z171,z4,z5]),(1,[z1,z7,z3,z199,z4,z5]),(0,[z488,z1,z2,z7,z3,z4,z5])],[(0,[z28,z11,z1,z2,z3,z4,z5]),(0,[z489,z1,z2,z7,z3,z4,z5]),(0,[z100,z1,z165,z7,z3,z4,z5])],[(1,[z1,z363,z7,z3,z4,z5]),(0,[z1,z2,z3,z23,z4,z96,z5]),(0,[z1,z2,z7,z3,z4,z490,z5]),(0,[z1,z2,z7,z3,z4,z491,z5]),(0,[z1,z2,z105,z7,z3,z4,z5]),(0,[z1,z2,z492,z7,z3,z4,z5])]],
   [[(0,[z100,z11,z1,z2,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z493,z5]),(0,[z1,z7,z58,z3,z61,z4,z5]),(0,[z494,z1,z2,z7,z3,z4,z5]),(0,[z131,z1,z2,z7,z3,z113,z5]),(0,[z1,z2,z7,z3,z4,z113,z5]),(1,[z1,z469,z7,z3,z4,z5])],[(0,[z11,z1,z2,z3,z4,z113,z5]),(0,[z495,z1,z2,z7,z3,z4,z5]),(0,[z100,z1,z31,z2,z7,z3,z4]),(0,[z100,z1,z271,z7,z3,z4,z5])],[(0,[z11,z1,z57,z2,z3,z4,z5]),(0,[z142,z1,z2,z7,z4,z5,z64]),(0,[z1,z2,z7,z3,z4,z496,z5]),(0,[z497,z1,z2,z7,z3,z4,z5]),(0,[z498,z1,z2,z7,z3,z4,z5])],[(0,[z1,z2,z7,z499,z3,z4,z5])],[(0,[z500,z1,z2,z7,z3,z4,z5]),(0,[z39,z1,z2,z7,z3,z160,z5]),(0,[z1,z2,z7,z3,z501,z4,z5])],[(0,[z502,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z503])],[(0,[z1,z2,z7,z3,z4,z5,z504]),(0,[z134,z1,z2,z7,z3,z4,z5]),(0,[z505,z1,z2,z7,z3,z4,z5])],[(1,[z41,z1,z2,z3,z4,z5]),(0,[z15,z1,z31,z2,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z86,z32]),(0,[z1,z2,z7,z3,z4,z5,z506]),(0,[z39,z1,z2,z105,z3,z4,z5]),(0,[z1,z2,z507,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z508])]],
   [[(0,[z37,z6,z1,z2,z7,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z509])],[(0,[z15,z227,z1,z2,z3,z4,z5]),(0,[z11,z6,z1,z2,z3,z4,z5]),(0,[z1,z7,z3,z199,z171,z4,z5]),(0,[z1,z2,z510,z7,z3,z4,z5])],[(1,[z117,z12,z7,z3,z4,z5]),(0,[z511,z1,z2,z7,z3,z4,z5]),(0,[z11,z1,z1,z2,z3,z4,z5]),(0,[z29,z2,z7,z3,z4,z5,z223]),(0,[z1,z2,z7,z3,z512,z4,z5]),(0,[z1,z2,z7,z3,z4,z46,z5])],[(0,[z117,z15,z1,z2,z3,z4,z5]),(0,[z117,z1,z7,z3,z22,z4,z5]),(0,[z1,z2,z7,z3,z4,z513,z5]),(0,[z1,z2,z514,z7,z3,z4,z5]),(0,[z1,z2,z7,z515,z3,z4,z5]),(0,[z516,z1,z2,z7,z3,z4,z5])],[(0,[z1,z2,z517,z7,z3,z4,z5]),(0,[z1,z2,z518,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z519,z4,z5]),(1,[z1,z2,z520,z3,z4,z5]),(0,[z62,z1,z2,z520,z3,z4,z5]),(0,[z1,z2,z521,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z437,z5])],[(0,[z1,z2,z2,z7,z3,z4,z5]),(0,[z522,z15,z1,z2,z3,z4,z5]),(0,[z142,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z4,z260,z52,z5]),(0,[z1,z2,z7,z3,z523,z4,z5])],[(0,[z117,z1,z12,z7,z3,z4,z5]),(0,[z524,z1,z2,z7,z3,z4,z5]),(0,[z15,z1,z2,z3,z4,z40,z5]),(0,[z1,z2,z7,z3,z525,z4,z5]),(1,[z1,z2,z7,z3,z4,z198]),(0,[z1,z2,z526,z7,z3,z4,z5]),(0,[z527,z1,z2,z7,z3,z4,z5])],[(0,[z11,z1,z2,z3,z525,z4,z5]),(0,[z1,z2,z7,z3,z4,z86,z97]),(1,[z1,z2,z328,z3,z4,z5])]],
   [[(0,[z1,z2,z7,z3,z528,z4,z5]),(1,[z1,z2,z529,z3,z4,z5]),(1,[z1,z2,z7,z3,z4,z359]),(0,[z1,z2,z7,z3,z4,z5,z530])],[(0,[z531,z1,z2,z7,z3,z4,z5]),(0,[z532,z1,z2,z7,z3,z4,z5]),(0,[z6,z1,z57,z2,z7,z4,z5]),(0,[z533,z1,z2,z7,z3,z4,z5])],[(0,[z534,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z61,z4,z5,z64]),(1,[z1,z2,z7,z185,z4,z5]),(0,[z62,z1,z2,z7,z185,z4,z5])],[(0,[z110,z101,z2,z7,z3,z4,z5]),(0,[z535,z1,z2,z7,z3,z4,z5])],[(0,[z37,z1,z20,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z536,z5])],[(0,[z1,z2,z7,z3,z4,z5,z537]),(0,[z1,z2,z7,z3,z4,z538,z5]),(0,[z1,z2,z35,z7,z3,z4,z79])],[(0,[z1,z2,z539,z7,z3,z4,z5]),(0,[z540,z1,z2,z7,z3,z4,z5]),(0,[z131,z1,z2,z116,z3,z4,z5]),(0,[z1,z2,z7,z3,z541,z4,z5])],[(0,[z1,z2,z7,z542,z3,z4,z5]),(0,[z15,z1,z2,z287,z3,z4,z5]),(0,[z1,z2,z7,z4,z97,z5,z340]),(0,[z1,z2,z7,z3,z4,z543,z5]),(0,[z1,z2,z7,z3,z4,z544,z5]),(0,[z1,z2,z7,z3,z545,z4,z5]),(0,[z1,z2,z546,z7,z3,z4,z5])]],
   [[(0,[z1,z2,z7,z3,z4,z547,z5]),(0,[z548,z1,z2,z7,z3,z4,z5]),(0,[z549,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z550,z5])],[(0,[z551,z1,z2,z7,z3,z4,z5]),(0,[z2,z7,z3,z4,z97,z5,z223]),(0,[z552,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z553,z4,z5]),(0,[z554,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z555,z4,z5]),(0,[z131,z1,z2,z7,z3,z183,z5])],[(0,[z1,z2,z7,z438,z3,z4,z5]),(0,[z196,z11,z1,z2,z3,z4,z5]),(1,[z312,z1,z2,z7,z4,z5]),(0,[z1,z2,z7,z89,z3,z4,z5]),(0,[z1,z2,z7,z81,z3,z4,z200]),(0,[z1,z2,z7,z3,z4,z5,z556])],[(0,[z15,z1,z17,z2,z3,z4,z5]),(0,[z15,z1,z2,z3,z160,z4,z5]),(0,[z11,z1,z2,z89,z3,z4,z5]),(0,[z9,z2,z7,z3,z4,z52,z5]),(0,[z227,z2,z7,z3,z4,z52,z5]),(0,[z1,z2,z7,z557,z3,z4,z5]),(0,[z1,z2,z7,z3,z558,z4,z5])],[(0,[z15,z1,z2,z3,z128,z4,z5]),(0,[z1,z2,z7,z3,z559,z4,z5]),(0,[z1,z31,z2,z7,z3,z4,z5]),(0,[z62,z1,z2,z295,z3,z4,z5]),(0,[z1,z560,z2,z7,z3,z4,z5])],[(0,[z78,z11,z1,z2,z3,z4,z5]),(0,[z37,z1,z2,z219,z3,z4,z5]),(0,[z561,z1,z2,z7,z3,z4,z5])],[(0,[z1,z2,z7,z3,z4,z562,z5]),(0,[z11,z1,z2,z123,z3,z4,z5]),(0,[z2,z7,z3,z4,z52,z5,z223]),(0,[z1,z563,z2,z7,z3,z4,z5])],[(0,[z15,z1,z2,z3,z4,z5,z32]),(0,[z11,z11,z1,z2,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z564]),(0,[z565,z1,z2,z7,z3,z4,z5]),(0,[z566,z1,z2,z7,z3,z4,z5]),(0,[z78,z1,z2,z7,z3,z4,z107]),(0,[z1,z2,z3,z4,z107,z5,z79])]],
   [[(1,[z1,z2,z7,z3,z148,z5]),(0,[z1,z2,z7,z3,z4,z5,z567]),(0,[z1,z2,z7,z3,z4,z568,z5]),(0,[z569,z1,z2,z7,z3,z4,z5]),(0,[z1,z570,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z58,z3,z4,z5]),(0,[z1,z2,z7,z3,z571,z4,z5]),(0,[z572,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z573,z3,z4,z5])],[(0,[z11,z1,z2,z58,z3,z4,z5]),(0,[z1,z230,z2,z123,z3,z4,z5]),(0,[z1,z2,z122,z105,z3,z4,z5]),(0,[z1,z2,z105,z7,z3,z160,z5])],[(0,[z1,z2,z7,z574,z3,z4,z5]),(0,[z342,z1,z7,z3,z4,z38,z5]),(0,[z1,z2,z7,z3,z4,z575,z5])],[(1,[z13,z1,z2,z7,z4,z5]),(0,[z15,z1,z2,z177,z3,z4,z5]),(0,[z142,z1,z2,z7,z171,z4,z5]),(0,[z0,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z121]),(0,[z576,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z577,z4,z5])],[(0,[z11,z1,z101,z2,z3,z4,z5]),(0,[z1,z2,z578,z7,z3,z4,z5]),(0,[z579,z1,z2,z7,z3,z4,z5]),(0,[z1,z230,z123,z7,z3,z4,z5]),(0,[z580,z1,z2,z7,z3,z4,z5]),(0,[z581,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z582,z3,z4,z5])],[(0,[z101,z2,z12,z7,z3,z4,z5]),(0,[z1,z7,z3,z4,z496,z52,z5]),(0,[z1,z2,z583,z7,z3,z4,z5]),(0,[z28,z1,z2,z7,z3,z4,z64]),(0,[z1,z2,z7,z3,z4,z584,z5])],[(0,[z585,z15,z1,z2,z3,z4,z5]),(0,[z15,z1,z2,z3,z4,z5,z79]),(0,[z15,z1,z2,z3,z4,z107,z5]),(0,[z1,z2,z7,z586,z3,z4,z5]),(0,[z9,z1,z2,z7,z3,z23,z5]),(0,[z1,z2,z7,z3,z4,z97,z79]),(0,[z587,z1,z2,z7,z3,z4,z5]),(0,[z131,z1,z2,z443,z3,z4,z5])],[(0,[z1,z2,z7,z3,z4,z5,z16]),(0,[z588,z1,z2,z7,z3,z4,z5]),(0,[z100,z1,z2,z7,z3,z4,z64]),(0,[z1,z2,z7,z3,z129,z4,z5])]],
   [[(0,[z1,z2,z7,z3,z4,z5,z589]),(0,[z11,z1,z2,z3,z129,z4,z5]),(0,[z142,z1,z2,z7,z183,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z590])],[(0,[z1,z2,z274,z7,z3,z4,z5]),(0,[z1,z2,z7,z591,z3,z4,z5]),(1,[z474,z1,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z592,z5]),(0,[z1,z2,z3,z4,z86,z5,z25])],[(0,[z1,z2,z7,z3,z4,z593,z5])],[],[(0,[z15,z1,z2,z7,z3,z4,z5]),(0,[z251,z11,z1,z2,z3,z4,z5]),(0,[z252,z11,z1,z2,z3,z4,z5]),(0,[z594,z1,z2,z7,z3,z4,z5]),(1,[z1,z2,z7,z81,z183,z5]),(0,[z1,z2,z7,z3,z4,z5,z595]),(1,[z1,z2,z596,z3,z4,z5])],[(1,[z1,z2,z7,z3,z4,z51]),(0,[z597,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z598])],[(0,[z37,z11,z1,z2,z3,z4,z5]),(0,[z1,z599,z2,z7,z3,z4,z5])],[(0,[z15,z1,z2,z161,z3,z4,z5]),(0,[z600,z1,z2,z7,z3,z4,z5])]],
   [[(0,[z1,z2,z601,z7,z3,z4,z5]),(0,[z602,z1,z2,z7,z3,z4,z5])],[(0,[z1,z2,z7,z3,z4,z603,z5]),(0,[z1,z2,z7,z3,z4,z260,z5]),(0,[z1,z2,z604,z7,z3,z4,z5]),(0,[z227,z1,z2,z7,z3,z4,z97]),(0,[z1,z2,z7,z3,z605,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z606]),(0,[z1,z2,z7,z3,z4,z5,z607])],[(0,[z1,z2,z7,z3,z4,z608,z5]),(0,[z1,z2,z7,z3,z609,z4,z5]),(0,[z1,z2,z7,z3,z610,z4,z5]),(0,[z1,z2,z7,z3,z129,z4,z349])],[(0,[z1,z611,z2,z7,z3,z4,z5]),(0,[z29,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z612]),(0,[z74,z1,z2,z35,z3,z4,z5]),(1,[z100,z1,z2,z7,z3,z349])],[(0,[z1,z2,z240,z7,z3,z4,z5]),(0,[z227,z2,z7,z3,z4,z97,z5]),(0,[z613,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z122,z7,z4,z5,z64]),(0,[z614,z1,z2,z7,z3,z4,z5])],[(0,[z1,z101,z2,z347,z3,z4,z5]),(0,[z11,z1,z31,z2,z3,z4,z5])],[(0,[z1,z20,z7,z3,z22,z4,z5]),(1,[z1,z2,z35,z3,z4,z107]),(0,[z1,z2,z7,z80,z4,z107,z5]),(0,[z131,z1,z2,z7,z3,z4,z5])],[(0,[z615,z1,z2,z7,z3,z4,z5]),(0,[z2,z7,z152,z3,z171,z4,z5]),(0,[z1,z2,z7,z3,z616,z4,z5]),(0,[z617,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z520,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z86,z33]),(0,[z618,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z619]),(0,[z1,z620,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z621,z5])]],
   [[(0,[z26,z15,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z160,z4,z40,z5])],[(1,[z227,z2,z7,z3,z4,z97]),(1,[z1,z2,z308,z3,z4,z5]),(0,[z1,z20,z7,z58,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z622,z5]),(0,[z100,z1,z2,z596,z3,z4,z5])],[(0,[z1,z2,z7,z623,z3,z4,z5]),(0,[z1,z469,z2,z7,z3,z4,z5])],[(0,[z1,z2,z7,z529,z3,z4,z5]),(0,[z9,z29,z2,z7,z3,z4,z5]),(0,[z227,z29,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z40,z5]),(0,[z1,z2,z7,z81,z3,z4,z437]),(0,[z1,z2,z7,z3,z4,z624,z5])],[(0,[z625,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z3,z4,z352,z52,z5]),(0,[z626,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z627,z5]),(0,[z342,z1,z2,z7,z3,z38,z5]),(0,[z1,z2,z7,z3,z4,z628,z5]),(0,[z1,z2,z7,z3,z4,z629,z5]),(0,[z1,z630,z2,z7,z3,z4,z5]),(0,[z1,z2,z631,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z129,z4,z86]),(0,[z1,z2,z7,z187,z3,z4,z5])],[(0,[z110,z1,z31,z7,z3,z4,z5]),(0,[z11,z1,z2,z122,z3,z4,z5]),(0,[z632,z1,z2,z7,z3,z4,z5])],[(0,[z117,z1,z2,z7,z3,z4,z5]),(1,[z15,z1,z2,z3,z4,z5]),(0,[z1,z2,z7,z633,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z634]),(0,[z1,z2,z3,z4,z40,z5,z79])],[(0,[z1,z2,z7,z635,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z636]),(0,[z1,z2,z7,z3,z4,z5,z5]),(0,[z65,z1,z2,z7,z3,z4,z223]),(0,[z1,z2,z122,z7,z3,z4,z5])]],
   [[(0,[z522,z1,z2,z7,z3,z4,z5]),(0,[z11,z1,z2,z152,z3,z4,z5]),(0,[z142,z1,z2,z7,z152,z4,z5]),(0,[z637,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z183,z4,z113,z5])],[(0,[z1,z2,z7,z3,z4,z143,z5]),(0,[z365,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z638]),(1,[z1,z20,z7,z3,z22,z5]),(0,[z1,z31,z20,z7,z3,z4,z5])],[(0,[z15,z62,z1,z2,z3,z4,z5]),(0,[z639,z1,z2,z7,z3,z4,z5]),(0,[z1,z640,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z641,z3,z4,z5]),(0,[z1,z2,z35,z7,z3,z4,z107])],[(0,[z642,z1,z2,z7,z3,z4,z5]),(1,[z1,z10,z7,z3,z4,z5]),(0,[z131,z1,z2,z7,z4,z113,z5]),(1,[z28,z1,z2,z7,z4,z64])],[(0,[z1,z2,z7,z643,z3,z4,z5]),(0,[z1,z2,z7,z3,z644,z4,z5]),(0,[z645,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z646,z7,z3,z4,z5]),(0,[z1,z20,z2,z7,z3,z38,z5]),(0,[z1,z2,z7,z3,z647,z4,z5])],[(0,[z1,z2,z7,z3,z4,z648,z5]),(0,[z15,z110,z1,z2,z3,z4,z5]),(0,[z322,z11,z1,z2,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z649,z5]),(0,[z1,z2,z650,z7,z3,z4,z5]),(0,[z100,z1,z2,z7,z3,z4,z107]),(0,[z1,z2,z7,z8,z3,z4,z64])],[(0,[z651,z1,z2,z7,z3,z4,z5]),(0,[z100,z227,z1,z2,z7,z3,z4]),(0,[z652,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z653,z5])],[(0,[z1,z2,z7,z3,z654,z4,z5]),(0,[z655,z1,z2,z7,z3,z4,z5]),(0,[z1,z656,z2,z7,z3,z4,z5]),(1,[z9,z2,z7,z3,z52,z5]),(1,[z1,z2,z7,z4,z5,z340]),(0,[z1,z2,z105,z7,z3,z40,z5]),(0,[z1,z2,z7,z657,z3,z4,z5])]],
   [[(0,[z15,z1,z2,z3,z61,z4,z5]),(0,[z344,z1,z2,z7,z3,z4,z5]),(0,[z345,z1,z2,z7,z3,z4,z5]),(0,[z65,z1,z2,z7,z3,z4,z97]),(0,[z1,z2,z3,z4,z97,z5,z24]),(0,[z1,z2,z7,z3,z658,z4,z5]),(0,[z1,z2,z123,z3,z4,z5,z79])],[(0,[z659,z1,z2,z7,z3,z4,z5]),(0,[z660,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z129,z4,z172])],[(0,[z1,z2,z125,z7,z3,z4,z5]),(0,[z15,z1,z230,z2,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z661]),(0,[z37,z1,z2,z328,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z313]),(0,[z1,z2,z7,z3,z4,z5,z662]),(0,[z1,z2,z7,z3,z663,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z349])],[(0,[z100,z15,z1,z2,z3,z4,z5]),(0,[z11,z1,z2,z3,z4,z5,z349]),(0,[z1,z2,z7,z3,z4,z5,z664]),(0,[z1,z2,z7,z3,z4,z5,z223]),(0,[z37,z1,z2,z7,z3,z4,z359]),(0,[z1,z2,z7,z3,z172,z5,z349])],[(0,[z11,z1,z2,z3,z4,z5,z223]),(0,[z665,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z32]),(0,[z666,z1,z2,z7,z3,z4,z5])],[(1,[z1,z2,z3,z4,z96,z5])],[(0,[z15,z1,z2,z3,z309,z4,z5]),(0,[z227,z1,z2,z7,z3,z129,z4]),(0,[z1,z2,z7,z667,z3,z4,z5]),(0,[z668,z1,z2,z7,z3,z4,z5]),(0,[z669,z1,z2,z7,z3,z4,z5])],[(0,[z142,z6,z2,z7,z3,z4,z5]),(0,[z131,z6,z1,z2,z7,z4,z5])]],
   [[(0,[z1,z2,z7,z3,z4,z670,z5]),(0,[z1,z671,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z672,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z33,z64]),(0,[z1,z2,z7,z3,z4,z673,z5]),(0,[z1,z2,z7,z80,z3,z4,z5])],[(0,[z117,z1,z7,z58,z3,z4,z5]),(0,[z342,z110,z1,z7,z3,z4,z5]),(0,[z1,z674,z2,z7,z3,z4,z5]),(0,[z141,z15,z1,z2,z3,z4,z5]),(0,[z15,z1,z2,z105,z3,z4,z5]),(0,[z142,z131,z1,z2,z7,z4,z5])],[(0,[z1,z2,z7,z3,z4,z213,z5]),(0,[z675,z1,z2,z7,z3,z4,z5]),(0,[z676,z1,z2,z7,z3,z4,z5]),(0,[z78,z1,z2,z3,z4,z5,z79])],[(0,[z205,z1,z7,z3,z171,z4,z5]),(0,[z1,z677,z2,z7,z3,z4,z5]),(0,[z74,z1,z2,z7,z177,z4,z5]),(0,[z1,z2,z7,z678,z3,z4,z5])],[(0,[z15,z39,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z307,z223]),(0,[z679,z1,z2,z7,z3,z4,z5]),(0,[z1,z680,z2,z7,z3,z4,z5])],[(0,[z1,z2,z7,z3,z4,z681,z5]),(0,[z1,z2,z7,z3,z682,z4,z5])],[(0,[z1,z2,z7,z3,z4,z5,z683]),(0,[z1,z2,z7,z3,z4,z5,z108])],[(0,[z15,z1,z2,z7,z3,z4,z16]),(0,[z15,z2,z7,z161,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z5,z684]),(0,[z37,z1,z7,z3,z61,z4,z5]),(0,[z1,z2,z3,z128,z4,z40,z5]),(0,[z1,z2,z7,z596,z3,z4,z5])]],
   [[(0,[z110,z1,z7,z3,z22,z4,z5]),(0,[z1,z101,z2,z529,z3,z4,z5]),(0,[z1,z2,z7,z3,z685,z4,z5]),(0,[z1,z2,z7,z686,z3,z4,z5]),(0,[z1,z332,z7,z3,z4,z97,z5]),(1,[z56,z1,z89,z3,z4,z5])],[(0,[z392,z1,z2,z7,z3,z4,z5]),(0,[z585,z1,z2,z7,z3,z4,z5]),(0,[z687,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z223,z79]),(0,[z1,z7,z58,z3,z4,z38,z5]),(0,[z688,z1,z2,z7,z3,z4,z5])],[(0,[z689,z1,z2,z7,z3,z4,z5])],[(0,[z110,z1,z12,z7,z3,z4,z5]),(1,[z15,z11,z2,z3,z4,z5]),(0,[z15,z1,z2,z3,z183,z4,z5]),(0,[z9,z11,z1,z2,z3,z4,z5]),(0,[z227,z11,z1,z2,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z690,z5]),(0,[z1,z2,z7,z3,z691,z4,z5])],[(0,[z1,z2,z7,z161,z3,z4,z5]),(0,[z1,z2,z7,z3,z75,z4,z5])],[(0,[z1,z2,z7,z3,z692,z4,z5]),(0,[z11,z1,z2,z161,z3,z4,z5]),(0,[z1,z693,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z172,z5])],[(0,[z15,z1,z2,z3,z4,z38,z5]),(0,[z394,z11,z1,z2,z3,z4,z5]),(0,[z11,z1,z693,z2,z3,z4,z5]),(0,[z11,z1,z2,z3,z4,z172,z5]),(0,[z694,z1,z2,z7,z3,z4,z5]),(1,[z266,z1,z2,z3,z4,z5]),(0,[z695,z1,z2,z7,z3,z4,z5])],[(0,[z15,z1,z2,z3,z4,z97,z5]),(1,[z1,z2,z295,z3,z4,z5]),(0,[z1,z2,z7,z696,z3,z4,z5])]],
   [[(0,[z474,z1,z7,z3,z4,z52,z5]),(0,[z266,z1,z2,z3,z4,z5,z223]),(1,[z1,z31,z7,z3,z4,z33]),(0,[z1,z2,z7,z697,z3,z4,z5]),(1,[z1,z2,z7,z264,z4,z5])],[(0,[z1,z2,z7,z3,z4,z5,z698]),(0,[z1,z230,z2,z89,z3,z4,z5]),(0,[z1,z2,z7,z8,z61,z4,z5]),(0,[z342,z1,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z370,z38]),(1,[z1,z2,z443,z3,z4,z5])],[(0,[z1,z2,z699,z7,z3,z4,z5]),(0,[z142,z1,z57,z2,z7,z4,z5]),(0,[z1,z2,z7,z3,z4,z115,z5])],[(1,[z29,z2,z7,z3,z23,z5]),(1,[z1,z2,z93,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z700,z5]),(0,[z1,z2,z7,z3,z4,z5,z701]),(0,[z1,z2,z7,z3,z4,z5,z702])],[(0,[z11,z1,z2,z3,z4,z5,z567]),(0,[z11,z1,z2,z3,z4,z568,z5])],[(0,[z196,z15,z1,z2,z3,z4,z5]),(0,[z65,z1,z2,z7,z3,z129,z4]),(1,[z1,z2,z7,z288,z4,z5]),(0,[z56,z1,z230,z7,z3,z4,z5]),(0,[z1,z57,z2,z7,z61,z4,z5])],[(0,[z1,z2,z7,z3,z703,z4,z5]),(1,[z1,z7,z3,z4,z496,z5]),(1,[z1,z2,z226,z3,z4,z5])],[(0,[z704,z1,z2,z7,z3,z4,z5]),(0,[z9,z1,z363,z7,z3,z4,z5]),(0,[z1,z705,z2,z7,z3,z4,z5]),(0,[z706,z1,z2,z7,z3,z4,z5])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z15,z1,z2,z80,z4,z5]),(0,[z505,z11,z2,z3,z4,z5]),(1,[z2,z7,z3,z707,z5]),(0,[z1,z2,z7,z61,z4,z313]),(0,[z1,z2,z708,z3,z4,z5]),(0,[z1,z2,z105,z3,z485,z5])],[(0,[z11,z87,z2,z3,z4,z5]),(0,[z1,z2,z709,z3,z4,z5]),(0,[z142,z677,z2,z7,z4,z5]),(0,[z2,z7,z152,z710,z4,z5]),(0,[z474,z1,z3,z4,z352,z5]),(0,[z474,z312,z1,z7,z4,z5]),(0,[z1,z2,z711,z3,z4,z5]),(0,[z712,z1,z2,z3,z4,z5])],[(0,[z1,z10,z7,z3,z4,z5]),(0,[z15,z11,z2,z3,z4,z16]),(0,[z335,z1,z2,z309,z4,z5]),(0,[z1,z2,z375,z128,z4,z5]),(0,[z1,z2,z7,z311,z4,z86]),(0,[z28,z1,z2,z7,z4,z64])],[(0,[z1,z2,z7,z713,z4,z5]),(0,[z1,z7,z3,z4,z5,z121]),(0,[z1,z2,z287,z3,z4,z16]),(0,[z142,z11,z2,z171,z4,z5]),(0,[z1,z2,z3,z4,z714,z5]),(0,[z1,z2,z7,z715,z4,z5]),(0,[z1,z2,z716,z3,z4,z5])],[(0,[z474,z1,z7,z3,z213,z5]),(0,[z11,z94,z2,z3,z4,z5]),(0,[z1,z2,z7,z717,z4,z5]),(0,[z142,z0,z2,z171,z4,z5]),(0,[z1,z2,z3,z4,z5,z718]),(0,[z227,z2,z7,z3,z4,z719]),(0,[z227,z2,z7,z3,z4,z621]),(0,[z1,z2,z7,z3,z4,z720]),(0,[z597,z1,z7,z3,z4,z32])],[(0,[z266,z1,z2,z3,z4,z16]),(0,[z1,z2,z3,z4,z352,z51]),(0,[z65,z2,z3,z4,z307,z223]),(0,[z1,z2,z7,z3,z4,z721]),(0,[z1,z2,z3,z4,z107,z722]),(0,[z1,z2,z723,z3,z4,z5])],[(0,[z15,z29,z2,z3,z23,z5]),(0,[z1,z2,z7,z4,z5,z340]),(0,[z9,z2,z7,z3,z52,z5]),(0,[z312,z351,z1,z2,z4,z5]),(0,[z227,z2,z7,z4,z97,z340]),(0,[z724,z1,z2,z3,z4,z5]),(0,[z1,z2,z7,z3,z725,z349])],[(0,[z480,z15,z2,z3,z4,z5]),(0,[z11,z602,z2,z3,z4,z5]),(0,[z1,z7,z3,z4,z726,z5]),(0,[z1,z2,z7,z3,z4,z727]),(0,[z728,z94,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z729,z5])]],
   [[(0,[z117,z41,z12,z3,z4,z5]),(0,[z15,z1,z2,z730,z4,z5]),(0,[z15,z1,z2,z3,z4,z313]),(0,[z1,z2,z731,z3,z4,z5]),(0,[z1,z732,z7,z3,z4,z5])],[(0,[z1,z57,z526,z7,z4,z5]),(0,[z100,z1,z2,z7,z3,z493]),(0,[z733,z2,z7,z3,z4,z5])],[(0,[z15,z533,z2,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z734]),(0,[z422,z2,z7,z3,z52,z5]),(0,[z365,z227,z2,z7,z3,z4]),(0,[z134,z1,z2,z7,z735,z4])],[(0,[z1,z2,z7,z736,z4,z5]),(0,[z11,z1,z2,z737,z4,z5]),(0,[z1,z2,z3,z4,z568,z79]),(0,[z9,z2,z3,z352,z52,z5]),(0,[z227,z332,z7,z3,z4,z97]),(0,[z1,z332,z308,z3,z4,z5]),(0,[z134,z1,z31,z7,z3,z4]),(0,[z1,z2,z7,z3,z4,z722])],[(0,[z11,z1,z2,z3,z4,z198]),(0,[z11,z1,z2,z3,z4,z200]),(0,[z1,z738,z7,z3,z4,z5]),(0,[z1,z2,z739,z3,z4,z5]),(0,[z1,z2,z740,z3,z4,z5]),(0,[z1,z2,z308,z3,z4,z79]),(0,[z362,z2,z7,z3,z4,z97]),(0,[z1,z20,z7,z3,z419,z5]),(0,[z1,z2,z7,z4,z5,z741])],[(0,[z1,z2,z742,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z743]),(0,[z15,z1,z363,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z744]),(0,[z1,z745,z7,z3,z4,z5]),(0,[z746,z1,z7,z3,z4,z5]),(0,[z1,z2,z295,z228,z4,z5]),(0,[z1,z2,z122,z747,z4,z5])],[(0,[z1,z20,z7,z3,z654,z5]),(0,[z1,z2,z308,z3,z4,z126]),(0,[z142,z1,z2,z7,z4,z313]),(0,[z1,z2,z7,z748,z4,z5]),(0,[z1,z2,z7,z749,z4,z5]),(0,[z1,z2,z596,z187,z4,z5])],[(0,[z1,z2,z177,z3,z4,z16]),(0,[z1,z2,z7,z4,z5,z750]),(0,[z1,z2,z7,z751,z4,z5]),(0,[z752,z94,z2,z3,z4,z5])]],
   [[(0,[z11,z565,z2,z3,z4,z5]),(0,[z11,z1,z3,z4,z5,z121]),(0,[z1,z753,z7,z3,z4,z5]),(0,[z1,z2,z7,z8,z4,z143]),(0,[z142,z7,z199,z171,z4,z5]),(0,[z1,z2,z288,z4,z5,z24]),(0,[z1,z2,z116,z3,z4,z5]),(0,[z754,z1,z2,z3,z4,z5])],[(0,[z755,z1,z2,z7,z3,z213]),(0,[z1,z2,z756,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z757]),(0,[z1,z2,z7,z3,z758,z5]),(0,[z1,z2,z7,z759,z4,z5]),(0,[z1,z2,z3,z4,z5,z760]),(0,[z1,z2,z3,z129,z4,z25])],[(0,[z1,z2,z3,z4,z107,z16]),(0,[z11,z1,z57,z58,z4,z5]),(0,[z1,z7,z761,z3,z4,z5]),(0,[z142,z2,z75,z171,z4,z5]),(0,[z312,z1,z7,z4,z496,z5]),(0,[z1,z762,z89,z3,z4,z5])],[(0,[z1,z2,z763,z3,z4,z5]),(0,[z15,z1,z2,z3,z4,z126]),(0,[z342,z1,z7,z3,z764,z5]),(0,[z765,z2,z7,z3,z4,z5]),(0,[z1,z2,z766,z3,z4,z5])],[(0,[z11,z1,z2,z3,z4,z370]),(0,[z1,z767,z7,z3,z4,z5]),(0,[z365,z1,z2,z3,z4,z352]),(0,[z1,z2,z7,z768,z4,z5])],[(0,[z11,z1,z2,z4,z5,z108]),(0,[z480,z37,z1,z7,z4,z5])],[(0,[z15,z1,z2,z3,z769,z5]),(0,[z142,z2,z7,z171,z4,z198]),(0,[z1,z7,z3,z4,z764,z5]),(0,[z2,z7,z3,z4,z770,z5]),(0,[z1,z165,z7,z3,z4,z64])],[(0,[z1,z2,z771,z3,z4,z5]),(0,[z100,z1,z2,z7,z4,z108]),(0,[z28,z1,z2,z7,z4,z772])]],
   [[(0,[z1,z2,z7,z3,z4,z773]),(0,[z15,z695,z2,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z16]),(0,[z15,z2,z582,z3,z4,z5]),(0,[z1,z7,z774,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z775]),(0,[z62,z1,z295,z3,z4,z32]),(0,[z618,z1,z2,z3,z4,z79]),(0,[z776,z2,z7,z3,z4,z5])],[(0,[z15,z1,z2,z3,z213,z5]),(0,[z1,z7,z3,z22,z213,z5]),(0,[z1,z7,z3,z777,z4,z5]),(0,[z1,z2,z7,z3,z4,z778]),(0,[z1,z2,z3,z779,z4,z5]),(0,[z1,z332,z7,z4,z5,z340]),(0,[z780,z1,z2,z3,z4,z5])],[(0,[z15,z11,z2,z3,z4,z5]),(0,[z15,z262,z2,z3,z4,z5]),(0,[z1,z2,z7,z3,z781,z5]),(0,[z1,z2,z7,z3,z4,z782]),(0,[z1,z2,z7,z3,z4,z783]),(0,[z1,z2,z226,z4,z5,z64]),(0,[z784,z1,z2,z3,z4,z5]),(0,[z1,z2,z34,z264,z4,z5])],[(0,[z1,z2,z7,z3,z4,z785]),(0,[z192,z1,z17,z3,z4,z5]),(0,[z15,z1,z10,z3,z4,z5]),(0,[z786,z1,z7,z3,z4,z5])],[(0,[z205,z1,z7,z3,z4,z5]),(0,[z1,z12,z7,z3,z213,z5]),(0,[z1,z7,z58,z3,z213,z5]),(0,[z1,z2,z787,z3,z4,z5]),(0,[z1,z2,z7,z788,z4,z5]),(0,[z66,z1,z2,z3,z4,z567]),(0,[z1,z789,z7,z3,z4,z5]),(0,[z2,z7,z3,z4,z5,z719]),(0,[z1,z2,z7,z4,z790,z5]),(0,[z1,z2,z791,z3,z4,z5])],[(0,[z1,z2,z7,z3,z792,z5]),(0,[z11,z1,z165,z3,z4,z5]),(0,[z1,z793,z7,z3,z4,z5]),(0,[z488,z1,z2,z7,z4,z64]),(0,[z1,z2,z794,z3,z4,z5])],[(0,[z11,z1,z2,z3,z148,z5]),(0,[z13,z1,z20,z7,z4,z5]),(0,[z1,z2,z7,z4,z5,z795]),(0,[z15,z1,z2,z730,z4,z126]),(0,[z15,z65,z2,z3,z4,z223]),(0,[z600,z2,z7,z3,z52,z5]),(0,[z1,z2,z7,z796,z4,z5]),(0,[z1,z31,z165,z7,z3,z4])],[(0,[z1,z2,z7,z3,z797,z5]),(0,[z335,z1,z2,z3,z4,z16]),(0,[z205,z1,z3,z75,z4,z5]),(0,[z1,z2,z7,z228,z4,z5]),(0,[z1,z31,z7,z3,z4,z33]),(0,[z1,z2,z7,z264,z4,z5]),(0,[z1,z2,z3,z798,z4,z5])]],
   [[(0,[z1,z31,z7,z3,z4,z648]),(0,[z1,z2,z799,z3,z4,z5]),(0,[z15,z1,z2,z3,z4,z800]),(0,[z15,z1,z2,z187,z4,z5]),(0,[z1,z801,z7,z3,z4,z5]),(0,[z1,z2,z7,z183,z513,z5]),(0,[z1,z2,z443,z3,z4,z5]),(0,[z1,z2,z7,z4,z802,z5])],[(0,[z1,z2,z7,z3,z803,z213]),(0,[z1,z2,z7,z185,z4,z32]),(0,[z1,z2,z177,z747,z4,z5]),(0,[z131,z1,z2,z7,z802,z5])],[(0,[z1,z2,z3,z4,z804,z5]),(0,[z15,z413,z2,z3,z4,z5]),(0,[z134,z1,z2,z7,z796,z4]),(0,[z1,z2,z7,z3,z4,z805]),(0,[z806,z1,z2,z3,z4,z5]),(0,[z1,z2,z807,z3,z4,z5]),(0,[z808,z1,z7,z3,z4,z5])],[(0,[z1,z2,z7,z3,z809,z5]),(0,[z15,z1,z2,z3,z810,z5]),(0,[z15,z397,z2,z3,z4,z5]),(0,[z1,z308,z3,z4,z5,z121]),(0,[z1,z2,z7,z4,z97,z108]),(0,[z100,z1,z2,z7,z185,z4]),(0,[z811,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z81,z183,z437]),(0,[z87,z2,z7,z264,z4,z5])],[(0,[z1,z2,z7,z288,z4,z5]),(0,[z1,z7,z3,z4,z812,z5])],[(0,[z1,z2,z226,z3,z4,z5]),(0,[z94,z2,z7,z264,z4,z5])],[(0,[z117,z11,z12,z3,z4,z5]),(0,[z813,z1,z2,z3,z4,z5]),(0,[z9,z312,z2,z7,z52,z5]),(0,[z474,z1,z7,z4,z260,z5])],[(0,[z1,z814,z7,z3,z4,z5]),(0,[z1,z2,z3,z815,z4,z5]),(0,[z816,z1,z2,z7,z4,z5]),(0,[z1,z2,z7,z3,z4,z817]),(0,[z1,z2,z3,z4,z126,z16]),(0,[z0,z1,z2,z3,z4,z5]),(0,[z11,z2,z127,z3,z4,z5]),(0,[z1,z2,z818,z3,z4,z5]),(0,[z819,z1,z2,z7,z4,z5])]],
   [[(0,[z1,z2,z820,z3,z4,z5]),(0,[z351,z1,z2,z3,z4,z51]),(0,[z1,z2,z821,z3,z4,z5]),(0,[z1,z2,z7,z822,z4,z5]),(0,[z1,z165,z596,z3,z4,z5])],[(0,[z15,z1,z2,z3,z4,z823]),(0,[z11,z207,z2,z3,z4,z5]),(0,[z1,z824,z7,z3,z4,z5]),(0,[z142,z164,z2,z7,z4,z5]),(0,[z227,z2,z3,z4,z97,z24]),(0,[z1,z2,z7,z3,z4,z825]),(0,[z1,z2,z3,z4,z5,z25]),(0,[z1,z2,z226,z8,z4,z86])],[(0,[z1,z2,z826,z3,z4,z5]),(0,[z827,z1,z2,z7,z3,z4]),(0,[z1,z2,z328,z3,z4,z359]),(0,[z62,z1,z7,z3,z4,z32]),(0,[z100,z1,z2,z7,z3,z330])],[(0,[z110,z1,z7,z3,z4,z313]),(0,[z11,z1,z2,z3,z4,z51]),(0,[z1,z2,z34,z3,z4,z5]),(0,[z1,z2,z35,z4,z107,z108]),(0,[z1,z271,z596,z3,z4,z5])],[(0,[z532,z1,z7,z3,z38,z5]),(0,[z74,z1,z2,z309,z4,z5]),(0,[z365,z1,z7,z3,z4,z496]),(1,[z1,z7,z822,z4,z5]),(0,[z580,z1,z2,z7,z4,z64]),(0,[z100,z1,z2,z7,z3,z334]),(0,[z828,z87,z2,z3,z4,z5]),(0,[z1,z2,z829,z3,z4,z5])],[(0,[z830,z1,z2,z7,z3,z5]),(0,[z1,z2,z7,z831,z4,z5]),(0,[z15,z2,z3,z4,z622,z5]),(0,[z1,z832,z7,z3,z4,z5]),(0,[z1,z2,z3,z43,z4,z5]),(0,[z11,z1,z2,z3,z4,z106]),(0,[z1,z7,z3,z4,z5,z833]),(0,[z1,z7,z3,z4,z121,z64]),(0,[z1,z7,z288,z4,z5,z121])],[(0,[z1,z2,z834,z3,z4,z5]),(0,[z1,z2,z7,z4,z835,z5]),(0,[z342,z11,z1,z3,z38,z5]),(0,[z11,z2,z3,z4,z147,z5])],[(0,[z1,z2,z177,z478,z4,z5]),(0,[z11,z1,z2,z3,z4,z115]),(0,[z1,z233,z7,z3,z22,z5]),(0,[z1,z2,z3,z4,z223,z25]),(0,[z1,z2,z762,z3,z4,z5]),(0,[z1,z2,z7,z836,z4,z5]),(0,[z368,z1,z2,z128,z4,z5]),(0,[z1,z2,z3,z4,z5,z837]),(0,[z87,z2,z34,z3,z4,z5])]],
   [[(0,[z1,z2,z7,z3,z4,z5]),(0,[z838,z1,z2,z3,z4,z5]),(0,[z839,z1,z2,z3,z4,z5])],[(0,[z15,z1,z2,z3,z4,z143]),(0,[z266,z1,z2,z3,z4,z79]),(0,[z1,z2,z122,z177,z4,z5]),(0,[z1,z2,z7,z840,z4,z5])],[(0,[z1,z2,z7,z3,z841,z5]),(0,[z1,z2,z7,z3,z4,z842]),(0,[z1,z2,z3,z4,z5,z843]),(0,[z1,z2,z7,z844,z4,z5]),(0,[z1,z7,z822,z61,z4,z5]),(0,[z466,z1,z7,z3,z38,z5])],[(0,[z1,z2,z7,z3,z845,z5]),(0,[z393,z101,z7,z3,z4,z5]),(0,[z1,z2,z3,z4,z846,z5]),(0,[z1,z2,z847,z3,z4,z5]),(0,[z1,z848,z7,z3,z4,z5]),(0,[z1,z2,z7,z4,z5,z849]),(0,[z1,z2,z7,z80,z4,z5]),(0,[z850,z2,z7,z3,z4,z5])],[(0,[z15,z1,z2,z3,z4,z851]),(0,[z1,z17,z123,z3,z4,z5]),(0,[z1,z2,z852,z3,z4,z5]),(0,[z1,z2,z3,z4,z143,z843]),(0,[z87,z2,z7,z3,z4,z5]),(1,[z1,z7,z3,z764,z5]),(0,[z1,z2,z105,z3,z160,z5]),(0,[z1,z2,z7,z853,z4,z5]),(0,[z854,z1,z2,z3,z4,z5])],[(0,[z117,z12,z7,z3,z148,z5]),(0,[z15,z1,z2,z3,z4,z437]),(0,[z6,z2,z7,z710,z4,z5]),(0,[z1,z2,z855,z3,z4,z5]),(0,[z74,z1,z2,z333,z4,z5]),(0,[z1,z2,z7,z802,z113,z5])],[(0,[z1,z2,z7,z710,z4,z5]),(0,[z1,z7,z3,z856,z4,z5])],[(0,[z117,z15,z12,z3,z4,z5]),(0,[z1,z2,z857,z3,z4,z5]),(0,[z1,z91,z7,z58,z4,z5]),(0,[z1,z2,z3,z858,z40,z5]),(0,[z1,z469,z7,z81,z183,z5])]],
   [[(0,[z39,z1,z2,z3,z236,z5]),(0,[z15,z2,z161,z3,z4,z16]),(0,[z1,z2,z7,z3,z4,z859]),(0,[z1,z2,z7,z860,z4,z5]),(1,[z1,z2,z3,z4,z722])],[(0,[z1,z2,z7,z3,z4,z861]),(0,[z862,z12,z7,z3,z4,z5]),(0,[z1,z7,z4,z260,z496,z5]),(0,[z1,z2,z7,z288,z4,z86]),(0,[z1,z2,z863,z3,z4,z5]),(0,[z74,z1,z2,z4,z5,z154]),(0,[z1,z864,z7,z3,z4,z5]),(0,[z1,z2,z865,z3,z4,z5])],[(0,[z13,z110,z1,z7,z4,z5]),(0,[z1,z2,z7,z3,z4,z866]),(0,[z1,z2,z7,z3,z4,z867]),(0,[z868,z1,z2,z3,z4,z5]),(0,[z1,z2,z869,z3,z4,z5]),(0,[z870,z1,z7,z3,z4,z5]),(0,[z1,z372,z123,z3,z4,z5]),(0,[z1,z2,z7,z4,z5,z772])],[(0,[z37,z531,z1,z7,z4,z5]),(0,[z1,z2,z871,z3,z4,z5]),(0,[z15,z1,z2,z4,z260,z5]),(0,[z1,z2,z7,z730,z4,z5]),(0,[z1,z2,z7,z3,z4,z313])],[(0,[z1,z332,z3,z4,z5,z24]),(0,[z872,z2,z7,z3,z4,z5]),(0,[z873,z1,z2,z3,z4,z5]),(0,[z100,z1,z2,z7,z264,z349])],[(0,[z15,z1,z2,z3,z129,z172]),(0,[z1,z2,z105,z3,z4,z16]),(0,[z1,z874,z7,z3,z4,z5]),(0,[z74,z1,z2,z128,z4,z5]),(0,[z1,z2,z875,z3,z4,z5])],[(0,[z13,z1,z2,z7,z4,z876]),(0,[z1,z2,z7,z3,z4,z877]),(0,[z1,z2,z7,z3,z4,z878]),(0,[z110,z7,z3,z4,z276,z5]),(0,[z0,z1,z3,z199,z4,z5]),(0,[z1,z2,z4,z5,z24,z340]),(0,[z342,z1,z7,z3,z370,z38]),(0,[z879,z1,z2,z3,z4,z5]),(0,[z131,z1,z2,z7,z113,z5])],[(0,[z15,z28,z1,z2,z4,z64]),(0,[z1,z2,z7,z4,z772,z64]),(0,[z1,z2,z880,z3,z4,z5])]],
   [[(0,[z881,z1,z2,z7,z3,z5]),(0,[z1,z2,z7,z3,z707,z5]),(0,[z74,z1,z2,z170,z4,z5]),(0,[z1,z2,z7,z81,z247,z5])],[(0,[z1,z7,z3,z882,z4,z5]),(0,[z883,z1,z2,z7,z4,z5]),(0,[z1,z2,z7,z884,z4,z5]),(0,[z192,z1,z2,z3,z4,z16]),(0,[z15,z411,z2,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z885]),(0,[z65,z2,z7,z3,z4,z223]),(0,[z100,z87,z2,z7,z3,z349])],[(0,[z886,z1,z2,z7,z3,z4]),(0,[z15,z1,z3,z4,z46,z5]),(0,[z15,z2,z515,z3,z4,z5]),(0,[z11,z1,z31,z3,z4,z33]),(0,[z1,z7,z3,z4,z5,z887]),(0,[z29,z2,z7,z3,z102,z5]),(0,[z1,z7,z3,z4,z5,z888]),(0,[z1,z2,z889,z3,z4,z5]),(0,[z1,z2,z890,z3,z4,z5])],[(0,[z1,z332,z7,z3,z4,z5]),(0,[z1,z891,z7,z3,z4,z5])],[(0,[z1,z2,z892,z3,z4,z5]),(0,[z100,z94,z2,z7,z3,z349])],[(0,[z365,z11,z1,z2,z3,z4]),(0,[z1,z2,z756,z3,z4,z143]),(0,[z1,z2,z7,z3,z4,z893]),(0,[z365,z2,z7,z3,z4,z223]),(0,[z1,z2,z7,z81,z183,z200])],[(0,[z1,z7,z3,z213,z5,z32]),(0,[z1,z2,z7,z3,z4,z126]),(0,[z1,z693,z89,z3,z4,z5]),(0,[z1,z2,z894,z3,z4,z5]),(0,[z227,z7,z3,z4,z97,z121]),(0,[z1,z2,z895,z3,z4,z5]),(0,[z1,z2,z7,z185,z129,z4])],[(0,[z1,z2,z7,z4,z5,z896]),(0,[z1,z2,z897,z3,z4,z5]),(0,[z227,z87,z2,z7,z3,z4]),(0,[z1,z680,z123,z3,z4,z5])]],
   [[(0,[z1,z2,z898,z3,z4,z5]),(0,[z11,z2,z847,z3,z4,z5])],[(0,[z1,z2,z7,z3,z769,z5]),(0,[z74,z1,z2,z3,z4,z16]),(0,[z1,z2,z3,z4,z352,z5]),(0,[z1,z2,z899,z3,z4,z5]),(0,[z1,z2,z900,z3,z4,z5]),(0,[z1,z2,z901,z3,z4,z5]),(0,[z87,z2,z7,z3,z4,z86])],[(0,[z1,z2,z7,z3,z902,z5]),(0,[z11,z2,z518,z3,z4,z5])],[(0,[z37,z1,z395,z7,z4,z5]),(0,[z1,z2,z7,z95,z4,z64])],[(0,[z1,z2,z7,z3,z213,z5]),(0,[z15,z87,z2,z3,z4,z5]),(0,[z903,z1,z7,z3,z4,z5]),(0,[z1,z2,z35,z3,z4,z722])],[(0,[z15,z1,z2,z3,z4,z904]),(0,[z905,z1,z2,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z906]),(0,[z1,z2,z7,z3,z4,z907]),(0,[z1,z2,z3,z4,z115,z79]),(0,[z100,z1,z2,z596,z3,z349])],[(0,[z1,z2,z7,z4,z5,z908]),(0,[z1,z909,z7,z3,z4,z5]),(0,[z1,z2,z3,z4,z107,z567]),(0,[z1,z2,z7,z910,z4,z5]),(0,[z1,z911,z7,z3,z4,z5]),(0,[z1,z2,z34,z187,z4,z5])],[(0,[z1,z2,z912,z3,z4,z5]),(0,[z15,z94,z2,z3,z4,z5]),(0,[z1,z10,z7,z3,z23,z5]),(0,[z2,z7,z3,z707,z52,z5]),(0,[z1,z913,z7,z3,z4,z5])]],
   [[(0,[z15,z2,z161,z3,z4,z5]),(0,[z9,z365,z2,z7,z3,z52]),(0,[z474,z1,z7,z3,z22,z5]),(0,[z1,z2,z7,z914,z4,z5]),(0,[z178,z1,z89,z3,z4,z5])],[(0,[z1,z2,z915,z3,z4,z5]),(0,[z522,z1,z2,z3,z4,z16]),(0,[z15,z37,z1,z61,z4,z5]),(0,[z1,z2,z7,z730,z4,z126]),(0,[z11,z1,z2,z3,z4,z359]),(0,[z11,z2,z3,z4,z246,z5]),(0,[z1,z2,z3,z4,z5,z916]),(0,[z1,z7,z3,z764,z38,z5]),(0,[z1,z2,z7,z185,z4,z33]),(0,[z1,z2,z3,z4,z5,z917]),(0,[z918,z1,z2,z7,z3,z5]),(0,[z919,z2,z7,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z920]),(0,[z312,z1,z2,z7,z4,z51]),(0,[z1,z2,z921,z3,z4,z5]),(0,[z1,z2,z7,z8,z4,z417]),(0,[z134,z1,z2,z711,z3,z4])],[(0,[z1,z2,z7,z3,z4,z800]),(0,[z11,z1,z2,z185,z4,z5]),(0,[z1,z2,z7,z3,z4,z922]),(0,[z1,z2,z3,z4,z923,z5]),(0,[z9,z2,z7,z3,z707,z5]),(0,[z1,z2,z7,z3,z4,z924]),(0,[z1,z2,z7,z187,z4,z5]),(0,[z1,z7,z3,z4,z925,z5])],[(0,[z15,z639,z2,z3,z4,z5]),(1,[z2,z7,z3,z4,z719]),(0,[z484,z1,z89,z3,z4,z5]),(0,[z1,z2,z7,z926,z4,z5])],[(0,[z15,z1,z801,z3,z4,z5]),(0,[z927,z1,z2,z3,z4,z5]),(0,[z1,z2,z93,z3,z4,z928]),(0,[z56,z1,z762,z3,z4,z5]),(0,[z1,z2,z7,z929,z4,z5]),(0,[z1,z930,z7,z3,z4,z5])],[(0,[z1,z2,z7,z3,z810,z5]),(0,[z11,z1,z20,z3,z22,z5]),(0,[z931,z2,z7,z3,z4,z5])],[(0,[z1,z2,z7,z932,z4,z5]),(0,[z933,z1,z2,z3,z4,z5]),(0,[z15,z1,z2,z3,z4,z198]),(0,[z142,z15,z2,z171,z4,z5]),(0,[z15,z1,z2,z3,z4,z200]),(0,[z1,z7,z3,z4,z33,z934]),(1,[z1,z2,z747,z4,z5]),(0,[z1,z2,z7,z8,z4,z437]),(0,[z87,z2,z7,z187,z4,z5])]],
   [[],[(0,[z1,z2,z7,z935,z4,z5]),(0,[z94,z2,z7,z187,z4,z5])],[(0,[z1,z2,z3,z4,z5,z936]),(0,[z11,z1,z937,z3,z4,z5]),(0,[z1,z2,z938,z3,z4,z5]),(0,[z100,z1,z2,z7,z187,z349])],[(0,[z15,z1,z3,z4,z5,z121]),(0,[z2,z7,z847,z3,z4,z5]),(0,[z1,z7,z3,z4,z496,z51])],[(0,[z1,z2,z7,z939,z4,z5]),(0,[z1,z2,z7,z3,z4,z823]),(0,[z1,z940,z7,z3,z4,z5]),(0,[z62,z1,z7,z228,z4,z32]),(0,[z1,z165,z7,z264,z4,z5])],[(0,[z15,z1,z2,z3,z4,z941]),(0,[z15,z1,z57,z58,z4,z5]),(0,[z1,z2,z7,z3,z4,z942]),(0,[z100,z1,z165,z7,z3,z349]),(0,[z1,z2,z7,z3,z4,z725])],[(0,[z140,z2,z7,z3,z23,z5]),(0,[z1,z2,z219,z3,z4,z5]),(0,[z37,z1,z7,z61,z4,z5])],[(0,[z1,z2,z7,z3,z943,z5]),(0,[z1,z2,z3,z944,z4,z5]),(0,[z15,z1,z2,z3,z4,z370]),(0,[z1,z2,z7,z3,z4,z945]),(0,[z1,z2,z946,z3,z4,z5]),(0,[z207,z2,z7,z3,z4,z97]),(0,[z1,z2,z7,z3,z4,z947]),(0,[z1,z2,z7,z948,z4,z5]),(0,[z1,z2,z3,z4,z949,z5]),(0,[z1,z271,z7,z264,z4,z5])]],
   [[(0,[z101,z862,z7,z3,z4,z5]),(0,[z15,z1,z2,z4,z5,z108]),(0,[z1,z950,z7,z3,z4,z5]),(0,[z1,z2,z951,z3,z4,z5])],[(0,[z1,z7,z3,z22,z202,z5]),(0,[z1,z2,z3,z4,z952,z5]),(0,[z474,z1,z7,z3,z4,z51]),(0,[z1,z2,z3,z4,z953,z5])],[(0,[z15,z13,z1,z2,z4,z5]),(0,[z954,z1,z2,z3,z4,z5]),(0,[z11,z2,z3,z4,z5,z90]),(0,[z6,z2,z7,z152,z4,z5])],[(0,[z205,z6,z1,z7,z4,z5]),(0,[z1,z3,z75,z199,z4,z5]),(0,[z1,z2,z3,z4,z5,z955]),(0,[z1,z2,z7,z3,z4,z928]),(0,[z1,z230,z123,z3,z4,z5]),(0,[z956,z1,z2,z3,z4,z5])],[(0,[z1,z7,z3,z4,z957,z5]),(0,[z1,z2,z7,z3,z4,z143]),(0,[z1,z2,z958,z3,z4,z5]),(0,[z1,z2,z3,z959,z4,z5]),(0,[z1,z57,z7,z822,z4,z5]),(0,[z1,z31,z7,z3,z4,z465])],[(0,[z15,z1,z909,z3,z4,z5])],[(0,[z1,z2,z173,z3,z4,z5]),(0,[z11,z1,z2,z3,z4,z960]),(0,[z1,z2,z961,z3,z4,z5]),(0,[z134,z1,z165,z7,z3,z4]),(0,[z1,z2,z7,z3,z5,z725])],[(0,[z1,z2,z7,z3,z4,z851]),(0,[z1,z962,z7,z3,z4,z5]),(0,[z1,z963,z2,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z964]),(0,[z965,z1,z2,z7,z3,z4]),(0,[z2,z7,z3,z4,z5,z966]),(0,[z967,z2,z7,z3,z4,z5])]],
   [[(0,[z1,z2,z274,z125,z4,z5]),(0,[z15,z1,z165,z3,z4,z5]),(0,[z1,z3,z4,z352,z496,z5]),(0,[z342,z1,z7,z3,z38,z5]),(0,[z1,z2,z7,z3,z4,z437]),(0,[z1,z2,z7,z187,z4,z86]),(0,[z968,z87,z2,z3,z4,z5]),(0,[z1,z165,z34,z3,z4,z5])],[(0,[z1,z2,z347,z3,z4,z5]),(0,[z15,z1,z2,z3,z148,z5]),(0,[z15,z1,z2,z3,z4,z969]),(0,[z1,z970,z7,z3,z4,z5]),(0,[z1,z2,z7,z971,z4,z5]),(0,[z632,z1,z2,z7,z4,z64]),(0,[z37,z1,z7,z61,z4,z313])],[(0,[z1,z2,z3,z4,z972,z5])],[(0,[z973,z1,z2,z3,z4,z5]),(0,[z15,z1,z2,z3,z4,z974]),(0,[z15,z1,z2,z975,z4,z5]),(0,[z474,z11,z1,z3,z4,z5]),(0,[z1,z976,z7,z3,z4,z5]),(0,[z29,z2,z3,z23,z96,z5]),(0,[z1,z2,z177,z4,z5,z619]),(0,[z572,z1,z2,z7,z4,z64]),(0,[z1,z271,z34,z3,z4,z5])],[(0,[z1,z2,z977,z3,z4,z5]),(0,[z351,z1,z2,z3,z4,z5]),(0,[z134,z11,z1,z2,z3,z4]),(0,[z11,z2,z3,z4,z5,z325]),(0,[z1,z2,z520,z185,z4,z5])],[(0,[z1,z2,z7,z4,z5,z978]),(0,[z1,z979,z2,z3,z4,z5]),(0,[z11,z1,z2,z81,z183,z5]),(0,[z1,z2,z980,z3,z4,z5]),(0,[z365,z312,z1,z2,z7,z4]),(0,[z1,z165,z7,z3,z4,z5]),(0,[z1,z2,z7,z747,z4,z5])],[(0,[z1,z2,z7,z4,z260,z5]),(0,[z1,z2,z981,z3,z4,z5]),(0,[z1,z2,z7,z58,z4,z313]),(0,[z1,z2,z401,z3,z4,z79])],[(0,[z1,z31,z7,z3,z4,z934]),(0,[z1,z2,z3,z4,z5,z982])]],
   [[(0,[z983,z1,z2,z7,z3,z4]),(0,[z984,z1,z2,z3,z4,z5]),(0,[z588,z1,z2,z3,z4,z79]),(0,[z1,z123,z762,z3,z4,z5]),(0,[z1,z271,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z129,z172])],[(0,[z117,z13,z1,z7,z4,z5]),(0,[z985,z1,z2,z3,z4,z5]),(0,[z142,z205,z7,z171,z4,z5]),(0,[z87,z165,z7,z3,z4,z5])],[(0,[z1,z2,z3,z986,z4,z5]),(0,[z987,z1,z2,z3,z4,z5]),(0,[z1,z2,z988,z3,z4,z5])],[(0,[z989,z1,z2,z7,z4,z5]),(0,[z110,z101,z347,z3,z4,z5]),(0,[z15,z11,z2,z3,z4,z126]),(0,[z11,z1,z2,z8,z4,z86]),(0,[z1,z2,z7,z3,z764,z5]),(0,[z94,z165,z7,z3,z4,z5])],[(0,[z1,z2,z35,z80,z4,z5]),(0,[z87,z271,z7,z3,z4,z5])],[(0,[z1,z2,z7,z3,z4,z990]),(0,[z1,z397,z7,z3,z38,z5])],[(0,[z1,z2,z7,z3,z991,z5]),(0,[z15,z1,z2,z3,z4,z51]),(0,[z366,z1,z2,z128,z4,z5]),(0,[z94,z271,z7,z3,z4,z5])],[(0,[z1,z2,z992,z3,z4,z5]),(0,[z1,z2,z747,z128,z4,z5]),(0,[z1,z2,z7,z4,z993,z5])]],
   [[(0,[z1,z2,z274,z3,z4,z5]),(0,[z331,z1,z287,z3,z4,z5]),(0,[z15,z1,z2,z3,z4,z106]),(0,[z2,z50,z847,z3,z4,z5]),(0,[z6,z2,z152,z43,z4,z5]),(0,[z1,z2,z7,z3,z4,z994])],[(0,[z1,z2,z995,z3,z4,z5]),(0,[z142,z2,z7,z171,z4,z5]),(0,[z1,z7,z3,z4,z5,z996]),(0,[z1,z2,z3,z4,z5,z997]),(0,[z597,z1,z7,z61,z4,z5]),(0,[z100,z1,z2,z7,z3,z628])],[(0,[z15,z1,z2,z3,z4,z115]),(0,[z1,z2,z998,z3,z4,z5]),(0,[z1,z332,z7,z288,z4,z5]),(0,[z999,z1,z2,z7,z4,z5])],[(0,[z1000,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z307]),(0,[z1,z7,z3,z4,z86,z121]),(0,[z1,z7,z762,z3,z4,z5]),(0,[z1,z2,z7,z129,z4,z108]),(0,[z1,z2,z7,z3,z129,z725])],[(0,[z1,z2,z7,z3,z4,z1001]),(0,[z1002,z1,z2,z3,z4,z5]),(0,[z6,z1,z469,z7,z4,z5]),(0,[z1,z2,z308,z3,z4,z107]),(0,[z1,z469,z7,z3,z4,z5]),(0,[z1,z2,z295,z185,z4,z5])],[(0,[z227,z2,z308,z3,z4,z97]),(0,[z1,z2,z35,z3,z4,z293])],[(0,[z117,z677,z7,z3,z4,z5]),(0,[z15,z342,z1,z3,z38,z5])],[(0,[z15,z2,z3,z159,z4,z5]),(0,[z1,z2,z122,z697,z4,z5])]],
   [[(0,[z15,z357,z2,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z904]),(0,[z474,z1,z7,z3,z38,z5]),(0,[z1003,z1,z2,z3,z4,z5])],[(0,[z1,z2,z1004,z3,z4,z5]),(0,[z1005,z1,z2,z3,z4,z5]),(0,[z1,z31,z7,z3,z4,z624]),(0,[z1,z2,z3,z747,z4,z5]),(0,[z100,z1,z2,z34,z3,z349])],[(0,[z227,z11,z2,z3,z4,z97]),(0,[z505,z2,z7,z3,z4,z223]),(0,[z1,z2,z34,z3,z4,z79])],[(0,[z41,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z1006,z5])],[(0,[z110,z862,z7,z3,z4,z5]),(0,[z1,z2,z1007,z3,z4,z5])],[(0,[z15,z155,z2,z3,z4,z5]),(0,[z1,z1008,z7,z3,z4,z5]),(0,[z318,z1,z2,z3,z40,z5])],[(0,[z1,z2,z1009,z3,z4,z5]),(0,[z141,z1,z2,z3,z236,z5]),(0,[z15,z2,z175,z3,z4,z5]),(0,[z11,z1,z2,z717,z4,z5]),(0,[z11,z1,z3,z199,z4,z5]),(0,[z37,z1,z7,z406,z4,z5])],[(0,[z1,z2,z35,z3,z4,z126]),(0,[z1,z2,z3,z4,z1010,z5]),(0,[z1,z2,z35,z3,z4,z239]),(0,[z1,z2,z80,z4,z5,z79])]],
   [[(0,[z11,z2,z50,z3,z4,z5]),(0,[z11,z1,z2,z4,z5,z340]),(0,[z1,z2,z520,z3,z4,z5])],[(0,[z15,z1,z2,z1011,z4,z5]),(0,[z1,z2,z7,z737,z4,z5]),(0,[z1,z2,z7,z3,z4,z1012]),(0,[z1,z2,z3,z160,z858,z5]),(0,[z1013,z1,z2,z3,z4,z5])],[(0,[z15,z312,z1,z2,z4,z5]),(0,[z1,z2,z7,z3,z4,z198]),(0,[z1,z2,z7,z3,z4,z200])],[(0,[z117,z1,z7,z3,z4,z313]),(0,[z15,z1,z2,z4,z126,z750]),(0,[z15,z227,z2,z3,z4,z97]),(0,[z15,z581,z2,z3,z4,z5]),(0,[z1,z2,z308,z4,z5,z340]),(0,[z1,z2,z328,z3,z4,z5]),(0,[z1014,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z1015,z4,z5]),(0,[z87,z2,z7,z3,z4,z79])],[(0,[z1,z2,z7,z3,z4,z876]),(0,[z37,z1,z219,z61,z4,z5]),(0,[z1016,z2,z7,z3,z4,z5])],[(0,[z1,z2,z7,z1017,z4,z5]),(0,[z15,z1,z31,z3,z4,z33]),(0,[z312,z11,z1,z2,z4,z5]),(0,[z1,z2,z8,z4,z86,z25])],[(0,[z1,z2,z7,z1018,z4,z5]),(0,[z1,z2,z1019,z3,z4,z5]),(0,[z1,z2,z1020,z3,z4,z5]),(0,[z1021,z1,z2,z3,z4,z5]),(0,[z1022,z1,z2,z3,z4,z5]),(0,[z1,z2,z7,z3,z129,z146])],[(0,[z1,z1023,z7,z3,z4,z5])]],
   [[(0,[z1,z2,z7,z3,z4,z941]),(0,[z9,z11,z2,z3,z52,z5]),(0,[z1,z165,z7,z187,z4,z5])],[(0,[z1,z2,z7,z1024,z4,z5]),(0,[z365,z1,z2,z7,z3,z4]),(0,[z1,z7,z4,z5,z121,z340]),(0,[z1,z2,z7,z3,z4,z1025]),(0,[z37,z1,z7,z822,z4,z5]),(0,[z1,z2,z7,z735,z4,z5]),(0,[z1,z2,z7,z3,z4,z1026])],[(0,[z1,z2,z3,z4,z236,z16]),(0,[z15,z157,z2,z3,z4,z5]),(0,[z227,z2,z7,z3,z4,z442]),(0,[z1,z2,z7,z3,z4,z370]),(0,[z1,z1027,z7,z3,z4,z5]),(0,[z502,z1,z2,z3,z40,z5])],[(0,[z15,z2,z847,z3,z4,z5]),(0,[z11,z6,z2,z152,z4,z5]),(0,[z1,z2,z7,z3,z4,z1028]),(0,[z1,z2,z7,z4,z5,z108]),(0,[z1,z271,z7,z187,z4,z5]),(0,[z1029,z1,z2,z3,z4,z5])],[(0,[z9,z363,z7,z3,z52,z5]),(0,[z1,z7,z3,z4,z5,z1030]),(0,[z1,z2,z7,z3,z4,z719])],[(0,[z1,z2,z7,z3,z5,z1031]),(0,[z15,z1,z2,z3,z4,z1032]),(0,[z1033,z1,z2,z7,z3,z4]),(0,[z1034,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z4,z5,z1035])],[(0,[z13,z11,z1,z2,z4,z5]),(0,[z110,z101,z529,z3,z4,z5]),(0,[z1,z2,z89,z3,z4,z16]),(0,[z1,z2,z3,z4,z126,z79]),(0,[z1036,z1,z2,z3,z4,z5])],[(0,[z15,z2,z3,z4,z5,z229]),(0,[z2,z7,z710,z171,z4,z5]),(0,[z6,z1,z2,z7,z4,z313]),(0,[z1,z2,z3,z1037,z4,z5]),(0,[z1038,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z437,z1039])]],
   [[(1,[z862,z7,z3,z4,z5]),(0,[z6,z2,z173,z152,z4,z5]),(0,[z1040,z1,z2,z7,z3,z4]),(0,[z1,z2,z7,z3,z4,z1041]),(0,[z1,z20,z7,z3,z764,z5])],[(0,[z1,z2,z123,z3,z4,z16]),(0,[z9,z7,z3,z496,z52,z5]),(0,[z1042,z1,z7,z3,z4,z5]),(0,[z65,z2,z7,z3,z4,z719]),(0,[z1,z2,z7,z4,z223,z108]),(0,[z111,z1,z2,z7,z4,z64])],[(0,[z11,z1,z2,z3,z4,z16]),(0,[z1,z2,z7,z3,z858,z5]),(0,[z1,z2,z7,z8,z4,z772]),(0,[z828,z1,z2,z3,z4,z5])],[(0,[z1,z2,z7,z3,z4,z803]),(0,[z1043,z1,z2,z3,z4,z5]),(0,[z11,z1,z824,z3,z4,z5]),(0,[z1,z2,z7,z288,z4,z143])],[(0,[z1,z2,z7,z3,z148,z5]),(0,[z1,z2,z7,z3,z4,z969]),(0,[z15,z1,z2,z3,z4,z359]),(0,[z1,z2,z1044,z3,z4,z5]),(0,[z62,z1,z165,z7,z3,z4])],[(0,[z1045,z1,z2,z7,z4,z5]),(0,[z11,z1,z332,z3,z4,z5]),(0,[z11,z2,z3,z268,z4,z5]),(0,[z2,z7,z3,z4,z719,z223]),(0,[z1,z2,z3,z4,z1046,z5]),(0,[z100,z1,z271,z7,z3,z349])],[(0,[z1,z2,z7,z3,z4,z974]),(0,[z117,z274,z12,z3,z4,z5]),(0,[z15,z1,z2,z3,z1047,z5]),(0,[z15,z1,z2,z185,z4,z5]),(0,[z1,z2,z7,z975,z4,z5]),(0,[z74,z1,z2,z747,z4,z5])],[(0,[z13,z1,z2,z7,z4,z5]),(0,[z15,z1,z2,z1048,z4,z5]),(0,[z1,z57,z7,z58,z4,z5]),(0,[z1,z1049,z7,z3,z4,z5])]],
   [[(0,[z1,z2,z7,z3,z4,z1050]),(0,[z1,z2,z1051,z3,z4,z5]),(0,[z11,z1,z271,z3,z4,z5]),(0,[z1,z937,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z1052]),(0,[z205,z0,z1,z3,z4,z5]),(0,[z39,z1,z2,z3,z40,z5])],[(0,[z9,z15,z2,z3,z52,z5]),(0,[z15,z1,z20,z3,z22,z5]),(0,[z11,z1,z2,z228,z4,z5]),(0,[z11,z1,z2,z264,z4,z5]),(0,[z474,z351,z1,z3,z4,z5]),(0,[z266,z1,z2,z3,z4,z107]),(0,[z342,z134,z1,z7,z3,z38]),(0,[z1,z2,z631,z7,z4,z64])],[(0,[z11,z1,z2,z125,z4,z5]),(0,[z345,z1,z2,z3,z525,z5]),(0,[z11,z1,z469,z3,z4,z5]),(0,[z1,z2,z7,z1053,z4,z5]),(0,[z1,z2,z7,z1054,z4,z5]),(0,[z1,z2,z3,z4,z5,z1055])],[(0,[z1,z2,z3,z4,z5,z1056]),(0,[z394,z1,z240,z3,z4,z5]),(0,[z1,z20,z7,z3,z4,z313])],[(0,[z13,z1,z7,z4,z38,z5]),(0,[z1,z2,z7,z3,z4,z1057]),(0,[z585,z1,z2,z3,z4,z16]),(0,[z1,z2,z7,z1058,z4,z5]),(0,[z2,z7,z3,z1059,z4,z5]),(0,[z1,z2,z1060,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z1061]),(0,[z1,z7,z3,z4,z1062,z5]),(0,[z1,z1063,z7,z3,z4,z5]),(0,[z1064,z1,z7,z3,z4,z5])],[(0,[z474,z1,z7,z3,z4,z5]),(0,[z1,z1065,z7,z3,z4,z5]),(0,[z1066,z1,z2,z3,z4,z5]),(0,[z1,z2,z7,z3,z129,z249]),(0,[z1067,z1,z2,z7,z3,z4]),(0,[z1,z2,z1068,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z1069]),(0,[z1,z7,z3,z4,z1070,z5])],[(0,[z117,z397,z7,z3,z4,z5]),(0,[z11,z1,z2,z288,z4,z5]),(0,[z100,z11,z1,z2,z3,z349]),(0,[z1,z2,z7,z4,z5,z1071]),(0,[z2,z7,z3,z4,z5,z1072]),(0,[z1,z2,z1073,z3,z4,z5])],[(0,[z15,z1,z2,z3,z4,z1074]),(0,[z1075,z2,z7,z3,z4,z5]),(0,[z1,z2,z3,z1076,z4,z5]),(0,[z195,z1,z2,z7,z113,z5])]],
   [[(0,[z15,z1,z271,z3,z4,z5]),(0,[z1,z2,z105,z3,z243,z5]),(0,[z1077,z2,z7,z3,z4,z5]),(0,[z1,z2,z34,z3,z4,z115])],[(0,[z1,z2,z7,z3,z1078,z5]),(0,[z15,z62,z1,z3,z4,z32]),(0,[z15,z2,z161,z3,z4,z126]),(0,[z1,z2,z7,z3,z4,z51]),(0,[z351,z1,z3,z4,z496,z5]),(0,[z1,z2,z1079,z3,z4,z5]),(0,[z100,z1,z2,z3,z4,z25])],[(0,[z1,z101,z7,z3,z213,z5]),(0,[z15,z218,z2,z3,z4,z5]),(0,[z365,z474,z1,z7,z3,z4]),(0,[z351,z1,z2,z4,z260,z5]),(0,[z1,z2,z7,z3,z4,z1080]),(0,[z62,z1,z7,z3,z4,z934])],[(0,[z1,z2,z1081,z3,z4,z5]),(0,[z1,z2,z1082,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z106])],[(0,[z110,z7,z3,z571,z4,z5]),(0,[z26,z1,z2,z3,z4,z126]),(0,[z142,z2,z7,z710,z4,z5]),(0,[z1,z2,z1083,z3,z4,z5]),(0,[z1,z2,z219,z3,z4,z313]),(0,[z1,z2,z3,z4,z5,z1084])],[(0,[z1,z2,z7,z3,z1085,z5]),(0,[z1,z2,z7,z1086,z4,z5]),(0,[z1,z2,z7,z3,z4,z1087]),(0,[z1,z2,z7,z3,z4,z115]),(0,[z1,z2,z7,z1088,z4,z5]),(0,[z131,z1,z2,z443,z113,z5])],[(0,[z1089,z1,z2,z7,z3,z4]),(0,[z1,z2,z3,z4,z5,z722]),(0,[z94,z2,z596,z3,z4,z5])],[(0,[z117,z125,z12,z7,z4,z5]),(0,[z1090,z2,z7,z3,z4,z5]),(0,[z1,z2,z105,z3,z160,z106]),(0,[z1,z2,z34,z3,z4,z107]),(0,[z1091,z1,z2,z3,z4,z5]),(0,[z100,z1,z2,z7,z3,z349])]],
   [[(0,[z11,z110,z101,z3,z4,z5]),(0,[z142,z2,z7,z302,z4,z5])],[(0,[z142,z205,z1,z7,z4,z5]),(0,[z1,z2,z7,z4,z5,z1092]),(0,[z1093,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z853,z4,z115]),(0,[z1,z2,z105,z3,z160,z115])],[(0,[z11,z1,z2,z3,z4,z5]),(0,[z1,z1094,z7,z3,z4,z5]),(0,[z1,z2,z7,z4,z86,z772])],[(0,[z15,z1,z2,z3,z4,z1095]),(0,[z1,z2,z122,z438,z4,z5]),(0,[z1096,z1,z2,z3,z4,z5]),(0,[z1,z2,z7,z1097,z4,z5]),(0,[z1,z1098,z7,z3,z4,z5]),(0,[z1,z2,z7,z4,z350,z64]),(0,[z1099,z2,z7,z3,z4,z5])],[(0,[z2,z862,z7,z3,z4,z5]),(0,[z1100,z1,z7,z3,z4,z5]),(0,[z1101,z1,z2,z3,z4,z5])],[(0,[z37,z1,z7,z3,z213,z5]),(0,[z1,z2,z308,z3,z4,z5]),(0,[z11,z1,z2,z3,z845,z5]),(0,[z728,z1,z2,z3,z4,z5]),(0,[z11,z1,z2,z80,z4,z5]),(0,[z2,z7,z3,z710,z4,z5]),(0,[z1,z2,z7,z1102,z4,z5]),(0,[z1,z2,z7,z81,z802,z5])],[(0,[z37,z1,z7,z528,z4,z5]),(0,[z41,z1,z2,z125,z4,z5]),(0,[z1,z7,z58,z703,z4,z5]),(0,[z28,z11,z1,z2,z4,z64])],[(0,[z1,z2,z3,z4,z40,z16]),(0,[z1,z455,z7,z3,z4,z33]),(0,[z78,z1,z2,z3,z4,z722]),(0,[z1103,z1,z2,z3,z4,z5])]],
   [[(0,[z15,z1,z2,z81,z183,z5]),(0,[z6,z2,z7,z4,z622,z5]),(0,[z1104,z1,z2,z7,z4,z5]),(0,[z134,z1,z2,z7,z3,z4]),(0,[z1,z1105,z7,z3,z4,z5]),(0,[z87,z2,z7,z3,z4,z107]),(0,[z1,z2,z875,z3,z4,z437]),(0,[z1106,z1,z2,z7,z4,z5])],[(0,[z1,z2,z7,z4,z1107,z5]),(0,[z1,z2,z3,z4,z97,z25]),(0,[z37,z1,z328,z61,z4,z5]),(0,[z1,z2,z1108,z7,z4,z5])],[(0,[z11,z1,z2,z3,z4,z859]),(0,[z100,z1,z2,z520,z3,z4]),(0,[z1,z2,z520,z228,z4,z5])],[(0,[z13,z41,z1,z2,z4,z5]),(0,[z189,z1,z2,z438,z4,z5]),(0,[z11,z29,z2,z3,z23,z5]),(0,[z1,z1109,z2,z3,z4,z5]),(0,[z1,z2,z7,z1110,z4,z5]),(0,[z1,z2,z1111,z3,z4,z5]),(0,[z1,z2,z7,z3,z5,z1112])],[(0,[z1,z7,z3,z199,z4,z5]),(0,[z522,z1,z2,z3,z243,z5]),(0,[z1,z2,z7,z1011,z4,z5]),(0,[z11,z1,z2,z3,z4,z867]),(0,[z252,z1,z2,z3,z377,z5]),(0,[z1,z2,z7,z1113,z4,z5]),(0,[z2,z7,z3,z23,z707,z5]),(0,[z1,z2,z7,z3,z4,z1114]),(0,[z1115,z2,z7,z3,z4,z5]),(0,[z1,z2,z1116,z3,z4,z5])],[(0,[z110,z7,z3,z4,z5,z606]),(0,[z1,z2,z3,z4,z1117,z5]),(0,[z752,z1,z2,z3,z4,z5]),(0,[z11,z1,z2,z3,z4,z313]),(0,[z1,z20,z7,z3,z22,z5]),(0,[z1,z2,z7,z3,z4,z934])],[(0,[z1,z363,z7,z3,z4,z5]),(0,[z15,z1,z2,z8,z4,z86]),(0,[z1,z2,z7,z4,z126,z750]),(0,[z365,z351,z1,z2,z3,z4])],[(0,[z15,z1,z832,z3,z4,z5]),(0,[z1,z2,z3,z160,z377,z5]),(0,[z1,z2,z7,z3,z4,z1118]),(0,[z9,z2,z7,z3,z51,z52]),(0,[z2,z7,z3,z4,z707,z5]),(0,[z1,z2,z105,z3,z858,z5])]],
   [[(0,[z1,z2,z7,z1119,z4,z5]),(0,[z1,z2,z1120,z3,z4,z5]),(0,[z1,z1121,z7,z3,z4,z5]),(0,[z1,z2,z93,z3,z4,z1122]),(0,[z1,z2,z3,z1123,z4,z5]),(0,[z1,z7,z3,z4,z1124,z5])],[(0,[z1,z2,z3,z4,z5,z1125]),(0,[z1,z2,z1126,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1127]),(1,[z1,z7,z3,z4,z934]),(0,[z1128,z1,z2,z3,z4,z5])],[(0,[z15,z1,z2,z3,z4,z1129]),(0,[z11,z1,z363,z3,z4,z5]),(0,[z365,z1,z2,z7,z4,z260]),(0,[z1,z3,z4,z5,z121,z24]),(0,[z39,z1,z2,z3,z858,z5])],[(0,[z1,z1130,z7,z3,z4,z5]),(0,[z1,z2,z1131,z3,z4,z5])],[(0,[z755,z1,z2,z7,z3,z4]),(0,[z78,z1,z2,z3,z4,z16]),(0,[z2,z847,z161,z3,z4,z5])],[(0,[z1,z10,z7,z3,z52,z5]),(0,[z62,z1,z520,z3,z4,z32]),(0,[z1,z165,z7,z3,z4,z86])],[(0,[z1,z1132,z7,z3,z4,z5]),(0,[z9,z351,z2,z3,z52,z5]),(0,[z1,z1133,z7,z3,z4,z5])],[(0,[z1,z2,z1134,z3,z4,z5]),(0,[z1,z2,z1135,z3,z4,z5]),(0,[z1,z7,z3,z519,z38,z5]),(1,[z1,z2,z3,z858,z5]),(0,[z1,z2,z7,z4,z5,z1136]),(0,[z1137,z1,z2,z3,z4,z5]),(0,[z1,z2,z7,z3,z172,z725])]],
   [[(0,[z11,z1,z2,z3,z4,z126]),(0,[z1,z2,z7,z3,z4,z1032]),(0,[z1,z2,z7,z3,z4,z1138]),(1,[z1,z2,z7,z4,z772])],[(0,[z117,z12,z7,z3,z4,z5]),(0,[z1,z2,z3,z4,z96,z5]),(0,[z1,z2,z1139,z3,z4,z5]),(0,[z1,z2,z1140,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1141]),(0,[z1,z1142,z7,z3,z4,z5])],[(0,[z675,z1,z7,z3,z38,z5]),(0,[z1,z2,z7,z4,z1143,z5]),(0,[z15,z494,z2,z3,z4,z5]),(0,[z279,z11,z2,z3,z4,z5]),(0,[z1,z2,z1144,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1039]),(0,[z1,z2,z7,z3,z129,z305])],[(0,[z322,z1,z2,z3,z4,z568]),(0,[z65,z11,z2,z3,z4,z223]),(0,[z1,z2,z7,z3,z5,z1145]),(0,[z1,z2,z1146,z3,z4,z5]),(0,[z1,z2,z1147,z3,z4,z5]),(0,[z1,z7,z3,z822,z4,z5]),(0,[z62,z1,z7,z185,z4,z32])],[(0,[z15,z2,z383,z3,z4,z5])],[(0,[z13,z1,z2,z7,z4,z785]),(0,[z1,z2,z1148,z3,z4,z5]),(0,[z15,z131,z1,z2,z113,z5]),(0,[z1,z2,z7,z288,z4,z64])],[(0,[z11,z1,z2,z3,z213,z5]),(0,[z15,z476,z2,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z1122]),(0,[z1,z1149,z7,z3,z4,z5]),(0,[z1,z2,z7,z187,z4,z437])],[(0,[z1,z2,z529,z3,z4,z5]),(0,[z1150,z1,z2,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z359])]],
   [[(0,[z15,z1,z2,z713,z4,z5]),(0,[z11,z1,z10,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z1151])],[(0,[z15,z1,z3,z199,z4,z5]),(0,[z1,z2,z7,z3,z1047,z5]),(0,[z29,z2,z93,z3,z23,z5]),(0,[z1,z2,z7,z185,z4,z5]),(0,[z1,z2,z226,z8,z4,z5]),(0,[z100,z1,z2,z7,z3,z725])],[(0,[z1,z2,z7,z1048,z4,z5]),(0,[z1152,z1,z2,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z1153]),(0,[z1,z2,z7,z4,z436,z64]),(0,[z1,z2,z7,z3,z4,z1154]),(0,[z1,z7,z81,z183,z46,z5])],[(0,[z15,z474,z1,z3,z4,z5]),(0,[z15,z1,z2,z4,z5,z340]),(0,[z1,z1155,z7,z3,z4,z5])],[(0,[z1156,z1,z7,z3,z4,z5]),(0,[z56,z1,z89,z3,z4,z5])],[(0,[z11,z1,z2,z187,z4,z5]),(0,[z1,z2,z122,z4,z5,z470]),(0,[z131,z1,z2,z116,z113,z5])],[(0,[z1157,z2,z7,z3,z4,z5]),(0,[z968,z1,z2,z3,z4,z5])],[(0,[z117,z13,z12,z7,z4,z5]),(0,[z1,z2,z3,z1158,z4,z5]),(0,[z1,z2,z1159,z3,z4,z5]),(0,[z1,z1160,z7,z3,z4,z5])]],
   [[(0,[z1,z862,z7,z3,z4,z5]),(0,[z1161,z1,z7,z3,z4,z5]),(0,[z1,z7,z3,z1162,z4,z5]),(0,[z9,z10,z7,z3,z52,z5])],[(0,[z1,z2,z438,z3,z4,z16]),(0,[z312,z1,z2,z7,z4,z5]),(0,[z1,z2,z1163,z3,z4,z5]),(0,[z1,z2,z328,z3,z4,z313])],[(0,[z1,z2,z7,z3,z4,z1074]),(0,[z266,z1,z2,z3,z4,z5]),(0,[z1,z2,z596,z264,z4,z5])],[(0,[z15,z134,z1,z2,z3,z4]),(0,[z1164,z11,z1,z2,z3,z4]),(0,[z1,z2,z295,z3,z4,z5]),(1,[z1,z2,z7,z3,z725])],[(0,[z117,z448,z7,z3,z4,z5]),(0,[z15,z1,z2,z4,z5,z750]),(0,[z131,z1,z2,z7,z215,z5]),(0,[z65,z87,z2,z7,z3,z4])],[(0,[z15,z186,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1165]),(0,[z1,z2,z7,z3,z802,z5]),(0,[z87,z2,z7,z3,z4,z64])],[(0,[z15,z6,z2,z152,z4,z5])],[(0,[z1,z2,z93,z3,z4,z5]),(0,[z6,z2,z7,z4,z5,z229]),(0,[z29,z2,z7,z3,z23,z5]),(0,[z1,z7,z58,z4,z169,z5]),(0,[z134,z1,z2,z1073,z3,z4]),(0,[z1,z1166,z7,z3,z4,z5]),(0,[z1,z2,z105,z3,z387,z5])]],
   [[(0,[z392,z1,z693,z3,z4,z5]),(0,[z365,z87,z2,z7,z3,z4]),(0,[z1,z7,z3,z4,z5,z1167])],[(0,[z136,z11,z2,z3,z4,z5]),(0,[z37,z11,z1,z61,z4,z5]),(0,[z1,z2,z3,z4,z1168,z5]),(0,[z1,z230,z762,z3,z4,z5]),(0,[z1,z2,z7,z3,z1169,z5]),(0,[z74,z1,z2,z71,z4,z5])],[(0,[z13,z1,z2,z274,z4,z5]),(0,[z1,z7,z3,z4,z496,z5]),(0,[z1,z2,z7,z1170,z4,z5]),(0,[z205,z11,z1,z3,z4,z5]),(0,[z1,z1171,z7,z3,z4,z5]),(0,[z1172,z1,z2,z7,z4,z5])],[(0,[z15,z365,z1,z2,z3,z4]),(0,[z344,z1,z2,z375,z4,z5]),(0,[z9,z474,z7,z3,z52,z5]),(0,[z1,z1173,z7,z3,z4,z5])],[(0,[z117,z862,z7,z3,z4,z5]),(0,[z1,z2,z3,z1174,z4,z5]),(0,[z1164,z1,z2,z7,z3,z4]),(0,[z1,z2,z7,z3,z4,z960]),(0,[z1,z2,z7,z4,z143,z64]),(0,[z1,z1175,z7,z3,z4,z5])],[(0,[z117,z12,z7,z3,z213,z5]),(0,[z15,z1,z2,z3,z4,z16]),(0,[z1,z1176,z7,z3,z4,z5]),(0,[z29,z2,z7,z3,z707,z5]),(0,[z1,z1177,z2,z7,z4,z5]),(0,[z1178,z1,z2,z3,z4,z5])],[(0,[z1,z2,z7,z3,z4,z1095]),(0,[z1,z7,z3,z4,z5,z1179]),(0,[z1,z2,z3,z4,z5,z24]),(0,[z11,z566,z2,z3,z4,z5]),(0,[z11,z1,z2,z3,z4,z143]),(0,[z1,z2,z7,z3,z4,z1180]),(0,[z1,z2,z4,z352,z260,z5]),(0,[z1181,z2,z7,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1182])],[(0,[z15,z1,z2,z3,z781,z5]),(0,[z15,z1,z2,z3,z4,z782]),(0,[z1,z2,z7,z4,z260,z51]),(0,[z1183,z2,z7,z3,z4,z5])]],
   [[(0,[z600,z12,z7,z3,z4,z5]),(0,[z15,z1,z332,z3,z4,z5]),(0,[z1,z7,z3,z4,z1184,z5]),(0,[z1,z1185,z7,z3,z4,z5]),(0,[z1186,z1,z2,z3,z4,z5]),(0,[z1,z7,z3,z1187,z4,z5])],[(0,[z1188,z1,z2,z3,z4,z5])],[(0,[z11,z1,z2,z3,z4,z437]),(0,[z1,z2,z3,z525,z40,z5]),(0,[z9,z2,z7,z260,z52,z5]),(0,[z1,z2,z1189,z3,z4,z5]),(0,[z1,z7,z3,z4,z46,z5]),(0,[z1190,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z1191,z5]),(0,[z1,z2,z7,z4,z115,z1136])],[(0,[z270,z2,z7,z3,z4,z223]),(0,[z1192,z1,z2,z3,z4,z5]),(0,[z1,z2,z596,z3,z4,z5]),(0,[z1,z2,z7,z3,z129,z398]),(0,[z1,z2,z7,z81,z183,z5])],[(0,[z342,z1,z7,z3,z213,z5]),(0,[z15,z1,z2,z228,z4,z5]),(0,[z15,z1,z2,z264,z4,z5]),(0,[z1,z230,z240,z3,z4,z5]),(0,[z1,z1193,z7,z3,z4,z5]),(0,[z227,z2,z7,z288,z4,z97]),(0,[z1,z2,z308,z288,z4,z5]),(0,[z1,z2,z122,z462,z4,z5])],[(0,[z15,z1,z2,z125,z4,z5]),(0,[z15,z1,z469,z3,z4,z5]),(0,[z11,z2,z3,z647,z4,z5]),(0,[z1,z2,z7,z1194,z4,z5]),(0,[z2,z7,z3,z4,z5,z1195])],[(0,[z15,z205,z1,z3,z4,z5]),(0,[z312,z1,z2,z4,z352,z5]),(0,[z1,z2,z35,z3,z4,z115]),(0,[z1,z2,z7,z3,z4,z772]),(0,[z94,z2,z34,z3,z4,z5])],[(0,[z15,z1,z1132,z3,z4,z5]),(0,[z11,z1,z3,z4,z496,z5]),(0,[z1,z1196,z7,z3,z4,z5]),(0,[z2,z7,z3,z4,z97,z719]),(0,[z1,z7,z3,z4,z5,z934]),(0,[z87,z2,z596,z3,z4,z5])]],
   [[(0,[z1,z2,z3,z4,z1197,z5]),(0,[z1,z2,z3,z75,z4,z5]),(0,[z11,z1,z2,z4,z260,z5]),(0,[z62,z11,z1,z3,z4,z32]),(0,[z142,z2,z7,z171,z4,z143]),(0,[z6,z2,z210,z7,z4,z5]),(1,[z1,z762,z3,z4,z5]),(0,[z1198,z1,z2,z3,z4,z5]),(0,[z1,z2,z1199,z3,z4,z5]),(0,[z1,z2,z7,z1200,z4,z5]),(0,[z1201,z2,z7,z3,z4,z5]),(0,[z78,z1,z2,z3,z4,z79])],[(0,[z15,z1,z2,z288,z4,z5]),(0,[z1,z2,z3,z4,z1202,z5]),(0,[z1203,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z858,z5]),(0,[z1,z2,z7,z8,z4,z86])],[(0,[z1,z2,z1204,z3,z4,z5]),(0,[z131,z11,z1,z2,z113,z5]),(0,[z11,z1,z2,z3,z129,z172]),(0,[z1,z2,z1205,z3,z4,z5]),(0,[z1206,z1,z2,z3,z4,z5]),(0,[z1,z2,z7,z8,z4,z239]),(0,[z1,z2,z7,z4,z437,z64])],[(0,[z15,z2,z3,z4,z490,z5]),(1,[z2,z847,z3,z4,z5]),(0,[z142,z1,z469,z7,z4,z5]),(0,[z1,z2,z1207,z3,z4,z5]),(0,[z94,z2,z7,z3,z4,z5]),(0,[z1,z2,z7,z3,z4,z1208]),(0,[z1,z2,z7,z3,z4,z1209])],[(0,[z134,z1,z7,z3,z4,z32])],[(0,[z1,z2,z7,z3,z4,z1129]),(0,[z1,z7,z3,z4,z934,z32]),(0,[z1,z2,z35,z3,z4,z107])],[(0,[z1,z2,z3,z1210,z4,z5]),(0,[z600,z15,z2,z3,z4,z5]),(0,[z251,z1,z2,z478,z4,z5]),(0,[z135,z11,z2,z3,z4,z5]),(1,[z2,z7,z710,z4,z5]),(0,[z1,z2,z7,z4,z5,z1211]),(0,[z1,z2,z7,z3,z4,z1212])],[(0,[z110,z101,z7,z3,z4,z5]),(0,[z15,z1,z3,z4,z496,z5]),(0,[z11,z1,z3,z4,z46,z5])]],
   [[(0,[z1,z2,z7,z1213,z4,z5]),(0,[z11,z1,z2,z3,z991,z5]),(0,[z227,z2,z7,z3,z4,z97]),(0,[z1214,z1,z2,z3,z4,z5]),(0,[z1,z7,z58,z822,z4,z5]),(0,[z1,z2,z3,z4,z673,z79]),(0,[z1,z2,z35,z80,z4,z107]),(0,[z1,z2,z7,z183,z802,z5])],[(0,[z1,z2,z1215,z3,z4,z5]),(0,[z1,z7,z3,z4,z339,z32])],[(0,[z1,z2,z125,z7,z4,z5]),(0,[z15,z270,z2,z3,z4,z5]),(0,[z100,z15,z1,z2,z3,z349]),(0,[z1,z2,z7,z3,z4,z1216]),(0,[z1,z2,z7,z1217,z4,z5]),(0,[z2,z7,z3,z4,z1218,z5]),(1,[z1,z2,z7,z802,z5])],[(0,[z15,z110,z101,z3,z4,z5]),(0,[z15,z2,z3,z4,z5,z506]),(0,[z1219,z1,z2,z3,z4,z5]),(0,[z1,z2,z7,z1220,z4,z5]),(0,[z1,z2,z1221,z3,z4,z5])],[(0,[z1,z2,z1222,z3,z4,z5]),(0,[z1,z20,z7,z3,z275,z5]),(0,[z1,z7,z3,z4,z38,z313]),(0,[z1,z2,z7,z187,z4,z64])],[(0,[z15,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z1223,z4,z5]),(0,[z1,z2,z7,z1224,z4,z5]),(0,[z1,z2,z219,z3,z4,z359]),(0,[z37,z1,z7,z61,z4,z359]),(0,[z2,z7,z3,z4,z1225,z5]),(0,[z1,z7,z3,z22,z764,z5]),(0,[z1,z2,z520,z3,z129,z4])],[(0,[z1,z31,z7,z3,z213,z5]),(0,[z1226,z1,z2,z3,z4,z5]),(0,[z56,z1,z287,z3,z4,z5]),(0,[z1227,z2,z7,z3,z4,z5]),(0,[z1,z2,z3,z4,z722,z79])],[(0,[z15,z281,z2,z3,z4,z5]),(0,[z65,z266,z2,z3,z4,z223])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 526) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 526).take 527) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1053).take 201) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1254)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [526, 527, 201] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 95).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 95).take 110).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 205).take 51).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [95, 110, 51] = true :=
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

end PEqualNP.Outside.L_meta_88533

theorem PEqualNP.Outside.L_meta_88533 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008372936 * 2 ^ 32 + 4006142144) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008372936 * 2 ^ 32 + 4006142144) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_88533.solve