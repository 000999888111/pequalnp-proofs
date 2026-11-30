import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88547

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
  Nat.testBit (4008372970 * 2 ^ 32 + 3974162432) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x8002141854e30e1b#64 ++ 0xfd467cf8fde31e3f#64 : BitVec 128),
   (0x8118b14b302f62c5#64 ++ 0xffb9b34f327fe3c7#64 : BitVec 128),
   (0x02c1428dc301b768#64 ++ 0x5fc1c38fc383fff8#64 : BitVec 128),
   (0x04ee03f003d401b6#64 ++ 0xeefe03f003fc03ff#64 : BitVec 128),
   (0x10f7fc0003fad800#64 ++ 0x74fffc0003fffc00#64 : BitVec 128),
   (0x08fdebe6a8000000#64 ++ 0x7bfffffffc000000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [7, 11]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [6, 14]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x02c1428dc301b768 0x5fc1c38fc383fff8

def z1 : W := mkw 0x04ee03f003d401b6 0xeefe03f003fc03ff

def z2 : W := mkw 0x08fdebe6a8000000 0x7bfffffffc000000

def z3 : W := mkw 0x1037fc0000fad800 0x303ffc00007ffc00

def z4 : W := mkw 0x10f7fc0003fad800 0x74fffc0003fffc00

def z5 : W := mkw 0x8002141854e30e1b 0xfd467cf8fde31e3f

def z6 : W := mkw 0x8118b14b302f62c5 0xffb9b34f327fe3c7

def z7 : W := mkw 0x0000000840010608 0x5d404088c1831e38

def z8 : W := mkw 0x8118b143302e60c5 0xa2b9b347327ce1c7

def z9 : W := mkw 0x02c14284c3009528 0x00404080c1801c38

def z10 : W := mkw 0x8118b142302e4085 0xa0383040307c0007

def z11 : W := mkw 0x040803f0000401b6 0x8a0003f0000003ff

def z12 : W := mkw 0x8110b00b302b6241 0x1101b00f3003e000

def z13 : W := mkw 0x00c0028003000120 0x4ec00380038003f8

def z14 : W := mkw 0x0201400dc001b648 0x1101c00fc003fc00

def z15 : W := mkw 0x0001400000009000 0x1001c0000003fc00

def z16 : W := mkw 0x12f7fe8dc3fbff68 0x7fffff8fc3fffff8

def z17 : W := mkw 0x18ffffe6abfad800 0x7ffffffffffffc00

def z18 : W := mkw 0x083ca96228000000 0x797e7cf8fc000000

def z19 : W := mkw 0x0811e806a8000000 0x7947fcfffc000000

def z20 : W := mkw 0x0000000000000000 0x79467cf8fc000000

def z21 : W := mkw 0x81001009102f62c5 0x84000000027fe3c7

def z22 : W := mkw 0x020000094301b768 0x5f81830f0383fff8

def z23 : W := mkw 0x08e54aa488000000 0x00464cb0cc000000

def z24 : W := mkw 0x1202140943fbff68 0x0400000003fffff8

def z25 : W := mkw 0x0cffebf6abd401b6 0xfffffffffffc03ff

def z26 : W := mkw 0x84ee17f857f70fbf 0xfffe7ff8ffff1fff

def z27 : W := mkw 0x08e74eb4ccc00c1a 0x00464cb0cd801c38

def z28 : W := mkw 0x89fdfbefb82f62c5 0xfffffffffe7fe3c7

def z29 : W := mkw 0x08e54aa488000000 0x79467cf8fc000000

def z30 : W := mkw 0x11fffd4323fef8c4 0x76ffff0703fffdc0

def z31 : W := mkw 0x00c1428003009120 0x5ec1c3800383fff8

def z32 : W := mkw 0x0ae54aadcb01b768 0x5fc7cfbfcf83fff8

def z33 : W := mkw 0x87fff3fff3fff7ff 0xfffff3fff3ffffff

def z34 : W := mkw 0x042e03f000d401b6 0xaa3e03f0007c03ff

def z35 : W := mkw 0x02c142858300b160 0x028183070200e1c0

def z36 : W := mkw 0x14fffff003fed9b6 0xfefffff003ffffff

def z37 : W := mkw 0x1036bc0000fa4800 0x203e3c00007c0000

def z38 : W := mkw 0x10f7e80003d8d000 0x64ff800003fce000

def z39 : W := mkw 0x00c1428cc0010608 0x5fc1c38fc1831e38

def z40 : W := mkw 0x0000000900012240 0x5f81830f0203e3c0

def z41 : W := mkw 0x0afdebefeb01b768 0x7fffffffff83fff8

def z42 : W := mkw 0x0000000000000000 0xec00004000600207

def z43 : W := mkw 0x0118a143200c60c4 0xeeb98347027ce3c7

def z44 : W := mkw 0x040a03f003d401b6 0x8e0003f003fc03ff

def z45 : W := mkw 0x0034a80000000000 0x203e3c0000000000

def z46 : W := mkw 0x00d9e3c6a0000000 0x7bf9f3cff0000000

def z47 : W := mkw 0x00ec03e000040084 0xeefe03f0027c03c7

def z48 : W := mkw 0x83d9f3cff32ff7ed 0xfff9f3cff3ffffff

def z49 : W := mkw 0x801ab55a74e30e1b 0xfffffffffde31e3f

def z50 : W := mkw 0x02c3568dc3e3bf68 0x7fc7ff8fc3e3fff8

def z51 : W := mkw 0x8000100810230201 0xfd00304830630207

def z52 : W := mkw 0x00c1428480000000 0x7bc7fffffc000000

def z53 : W := mkw 0x82c3569dd7e3bf7b 0xffc7ffffffe3ffff

def z54 : W := mkw 0x811ab55a74ef4e9f 0xfd7e7cf8fdff1e3f

def z55 : W := mkw 0x00c1428483009000 0x5fc1c38fc383fc00

def z56 : W := mkw 0x02c1428dc301b768 0x04404080c383fff8

def z57 : W := mkw 0x91fdf94b333ff2c5 0xffb9b34f327fe3c7

def z58 : W := mkw 0x02c14285c300b568 0x02c1c387c380fdf8

def z59 : W := mkw 0x8000140854230e09 0x5d407c88fd831e38

def z60 : W := mkw 0x0002140840e30e08 0x7d467c88c1e31e38

def z61 : W := mkw 0x0001400480000000 0x1101c00fc0000000

def z62 : W := mkw 0x00e6000003d00000 0x0046000001800000

def z63 : W := mkw 0x88fdffeefc230e09 0x7bfffffffc031c00

def z64 : W := mkw 0x00c1400003009000 0x54c1c0000383fc00

def z65 : W := mkw 0x0002001000c00012 0x004600b001800038

def z66 : W := mkw 0x02d1f28dc32bf768 0x7ff9f38fc3fffff8

def z67 : W := mkw 0x88fdfbeeb8230201 0xfffffffffc630207

def z68 : W := mkw 0x00080149000522c4 0xffb9834f027fe3c7

def z69 : W := mkw 0x06ef43fdc3d5b7fe 0xffffc3ffc3ffffff

def z70 : W := mkw 0x00c1428480000000 0x00404080c0000000

def z71 : W := mkw 0x020000094301b768 0x040000000383fff8

def z72 : W := mkw 0x811ab55b74ef6edf 0xffffffffffffffff

def z73 : W := mkw 0x00c1428483000120 0x5fc1c38fc38003f8

def z74 : W := mkw 0x04e602b003d00132 0x004600b001800038

def z75 : W := mkw 0x08fdebe6ab000120 0x7fffffffff8003f8

def z76 : W := mkw 0x0200028dc0012768 0x0b00038fc00003f8

def z77 : W := mkw 0x8002141814e30a13 0xfd063c783c630207

def z78 : W := mkw 0x0012b40000ea4800 0x74fffc0003fffc00

def z79 : W := mkw 0x042e017000d40096 0xa03e0070007c0007

def z80 : W := mkw 0x0c3ea97228d40096 0xa03e3c703c7c0007

def z81 : W := mkw 0x00f5e80000000000 0x70fffc0000000000

def z82 : W := mkw 0x1002140003fad800 0x0400000003fffc00

def z83 : W := mkw 0x8110b00b302b6241 0x5f81b30f3203e3c0

def z84 : W := mkw 0x06ef43f4c3d495be 0xeefe43f0c3fc1fff

def z85 : W := mkw 0x0008014000040084 0x02b80300021c01c0

def z86 : W := mkw 0x0002140000e20800 0x74467c0001e31c00

def z87 : W := mkw 0x0010b000002a4000 0x74b9b000027fe000

def z88 : W := mkw 0x10f5e8000318d000 0x00b98000021ce000

def z89 : W := mkw 0x800000185401061b 0x890000f8fc00023f

def z90 : W := mkw 0x04ee03f000d40096 0xeafe03f0007c0007

def z91 : W := mkw 0x8000100810230201 0x1100300830030000

def z92 : W := mkw 0x04ee03f003d401b6 0x86b8030003fc03ff

def z93 : W := mkw 0x91fffd5b77fffedf 0xffffffffffffffff

def z94 : W := mkw 0x0118a143200c60c4 0x02b98307021ce1c0

def z95 : W := mkw 0x0402001000d40096 0x80000000007c0007

def z96 : W := mkw 0x00ec03e000000000 0x6afe03f000000000

def z97 : W := mkw 0x880a17fefce30e1b 0xff467ffffde31e3f

def z98 : W := mkw 0x00e7400003d09000 0x74ffc00003fffc00

def z99 : W := mkw 0x90f7fc1857fbde1b 0xfdfffcf8fffffe3f

def z100 : W := mkw 0x0008014000040084 0xeeb80340027c03c7

def z101 : W := mkw 0x08fdebe6a8040084 0xfffffffffe7c03c7

def z102 : W := mkw 0x080803e6a8000000 0x0b0003fffc000000

def z103 : W := mkw 0x02c14284c3009528 0x5bc1c38fc1801c38

def z104 : W := mkw 0x02c1428cc3019728 0x5d404088c1831e38

def z105 : W := mkw 0x0811e806a8000000 0x1101fc0ffc000000

def z106 : W := mkw 0x10e74c1047d09c1a 0x00464cb0cd801c38

def z107 : W := mkw 0x91fffd4b33fffac5 0xffffff4f33ffffc7

def z108 : W := mkw 0x0000000840010608 0x0400000001831e38

def z109 : W := mkw 0x00ec03e000000000 0x7bfe7ff8fc000000

def z110 : W := mkw 0x04e602b003d401b6 0x844600b003fc03ff

def z111 : W := mkw 0x8102141954ef6edf 0x8400000003ffffff

def z112 : W := mkw 0x02ed43edc301b768 0x7fffc3ffc383fff8

def z113 : W := mkw 0x00f5e80000000000 0x00b9800000000000

def z114 : W := mkw 0x0000000000000000 0x7900304830000000

def z115 : W := mkw 0x0118a143200c60c4 0x7bb9b34f321ce1c0

def z116 : W := mkw 0x080803e6a8000000 0x7b467ffffc000000

def z117 : W := mkw 0x8118b14b302f62c5 0xb139b04f307fe007

def z118 : W := mkw 0x0018a14220000000 0x2038304030000000

def z119 : W := mkw 0x042e017000d40096 0xeebe0370027c03c7

def z120 : W := mkw 0x8108014b300522c5 0x8b00034f300003c7

def z121 : W := mkw 0x08fdebeee8010608 0x7ffffffffd831e38

def z122 : W := mkw 0x1011fc00002ad800 0x1001fc000003fc00

def z123 : W := mkw 0x8000000810010201 0x8900004830000207

def z124 : W := mkw 0x0000000003009000 0x040000000383fc00

def z125 : W := mkw 0x84ee17f017f609b7 0xeefe3ff03ffc03ff

def z126 : W := mkw 0x0000000000000000 0x70467c0000000000

def z127 : W := mkw 0x81fdf94b302f62c5 0xffffff4f327fe3c7

def z128 : W := mkw 0x04ee03f003d401b6 0xa07e00f001fc003f

def z129 : W := mkw 0x8002141054e20c1b 0xa0467cf0fde01c3f

def z130 : W := mkw 0x00d1f000032ad000 0x74f9f00003fffc00

def z131 : W := mkw 0x10f7fc0003fad800 0x04b9800003fffc00

def z132 : W := mkw 0x0200028dc0012768 0x5f40438fc1831ff8

def z133 : W := mkw 0x0018a14220000000 0x7bfffffffc000000

def z134 : W := mkw 0x02c34694c7c09d3a 0x00464cb0cd801c38

def z135 : W := mkw 0x82c3569cd7e39f3b 0xfd467cf8fde31e3f

def z136 : W := mkw 0x8000000854010609 0x01000008fc000000

def z137 : W := mkw 0x04ec03e0031401a4 0x02b80300021c01c0

def z138 : W := mkw 0x0cfdebe6ab1401a4 0x7bfffffffe1c01c0

def z139 : W := mkw 0x040803f0000401b6 0xeeb803f0027c03ff

def z140 : W := mkw 0x060803fdc00527fe 0x8b0003ffc00003ff

def z141 : W := mkw 0x883ebd7a7ce30e1b 0xfd7e7cf8fde31e3f

def z142 : W := mkw 0x083cabe6a8000000 0x2b3e3ffffc000000

def z143 : W := mkw 0x0cee03f6abd401b6 0xeffe03fffffc03ff

def z144 : W := mkw 0x01000001000c60c4 0x00000000021ce1c0

def z145 : W := mkw 0x0000000003000120 0x04000000038003f8

def z146 : W := mkw 0x8202141957e3bf7b 0xfd467cf8ffe3ffff

def z147 : W := mkw 0x18f7fea48bfad800 0x74fffcb0cffffc00

def z148 : W := mkw 0x0002001000c00012 0xec4600f001e0023f

def z149 : W := mkw 0x8000140854230e09 0x11007c08fc031c00

def z150 : W := mkw 0x08fdfbe6a82a4000 0x7ffffffffe7fe000

def z151 : W := mkw 0x0018a14220040084 0xffb9b34f327c03c7

def z152 : W := mkw 0x08fdebe6a8000000 0x02b9830700000000

def z153 : W := mkw 0x8002141854e30e1b 0x8400000001e31e3f

def z154 : W := mkw 0x8002141014e20813 0xa0063c703c600007

def z155 : W := mkw 0x08000006a8000000 0x0100000ffc000000

def z156 : W := mkw 0x040a03f000c401b6 0xee4603f001e003ff

def z157 : W := mkw 0x18fdebe6ab18d000 0x7bfffffffe1ce000

def z158 : W := mkw 0x0a0803efe8012768 0x0b0003fffc0003f8

def z159 : W := mkw 0x0200000043009528 0x0000000001801c38

def z160 : W := mkw 0x0824082008000000 0x00060c300c000000

def z161 : W := mkw 0x90f7fc1017fad813 0xf4fffc703ffffc07

def z162 : W := mkw 0x08f5e806a8000000 0x71fffc0ffc000000

def z163 : W := mkw 0x840803f8540507bf 0x8b0003f8fc0003ff

def z164 : W := mkw 0x040a015003d401b6 0xeeb8034003fc03ff

def z165 : W := mkw 0x8000140014220801 0x00003c003c000000

def z166 : W := mkw 0x02c3429dc3c1b77a 0xffc7c3ffc3e3ffff

def z167 : W := mkw 0x08f5eaa6a8000000 0x1147fcbffc000000

def z168 : W := mkw 0x8002141014e20813 0xf9467cf8fc600007

def z169 : W := mkw 0x10f7fe8483fad800 0x7fffff8fc3fffc00

def z170 : W := mkw 0x08c943e6a8000000 0x5bc1c3fffc000000

def z171 : W := mkw 0x10f5e8000318d000 0x54f9c000039ffc00

def z172 : W := mkw 0x06ed43edc315b7ec 0x5ff9c38fc39ffff8

def z173 : W := mkw 0x04e402a003100120 0x0000000000000000

def z174 : W := mkw 0x1011fc00002ad800 0x74b9fc00027ffc00

def z175 : W := mkw 0x00c140090301b240 0x5fc1c30f0383ffc0

def z176 : W := mkw 0x0000000000000000 0x20063c703c000000

def z177 : W := mkw 0x0afdebefe8012768 0x7bfffffffc0003f8

def z178 : W := mkw 0x0118a142200c4084 0x00380000001c0000

def z179 : W := mkw 0x83001009532ff7ed 0x8400000003ffffff

def z180 : W := mkw 0x0200028dc0012768 0x5f81838fc203e3f8

def z181 : W := mkw 0x0402001003d401b6 0x8400000003fc03ff

def z182 : W := mkw 0x18fdffe6a82ad800 0x7bfffffffc03fc00

def z183 : W := mkw 0x10f7fc1003fad812 0xfcfffcf003fffe3f

def z184 : W := mkw 0x911ab54b33fffac5 0xffb9b34f33ffffc7

def z185 : W := mkw 0x10fffd4223fad800 0x7fffff4f33fffc00

def z186 : W := mkw 0x020000094301b768 0x5d404088c383fff8

def z187 : W := mkw 0x1012b40003fad800 0x74b9b00003fffc00

def z188 : W := mkw 0x0000000940012648 0x5fc1c38fc383fff8

def z189 : W := mkw 0x8110b40b742b6e49 0x1101fc0ffc03fc00

def z190 : W := mkw 0x1013fc0000ead800 0x7447fc0001e3fc00

def z191 : W := mkw 0x0008014000040084 0xa0380040007c0007

def z192 : W := mkw 0x0000000000000000 0x59404088c0000000

def z193 : W := mkw 0x08fdebe6a8000000 0x22bfbf773c000000

def z194 : W := mkw 0x8919f94fb82f62c5 0xffb9ff4ffe7fe3c7

def z195 : W := mkw 0x0018a14220000000 0x7bb9b34f30000000

def z196 : W := mkw 0x85ee03fb33d523f7 0xeffe03ff33fc03ff

def z197 : W := mkw 0x04ee03f843d507be 0xfffe43f8c3ff1fff

def z198 : W := mkw 0x8202141957e3bf7b 0x8400000003e3ffff

def z199 : W := mkw 0x8118b14b302f62c5 0xfffffffffe7fe3c7

def z200 : W := mkw 0x0010b009002b6240 0x7fb9b30f027fe3c0

def z201 : W := mkw 0x00c803c0030401a4 0xeef803c003fc03ff

def z202 : W := mkw 0x89fdfbe6b82e4085 0xfbfffffffc7c0007

def z203 : W := mkw 0x040002b000000132 0x000000b000000038

def z204 : W := mkw 0x8002141854e30e1b 0xf4467c0001e31e3f

def z205 : W := mkw 0x811ab55234ee4897 0xa03e3c703c7c0007

def z206 : W := mkw 0x02c1428d8301b360 0x5f81830f0203e3c0

def z207 : W := mkw 0x0002041004c00812 0x00060c300c000000

def z208 : W := mkw 0x04e602b003d00132 0x4ec603b0038003f8

def z209 : W := mkw 0x0002001000c00012 0x8400000001e0023f

def z210 : W := mkw 0x0000140000220800 0x10007c0000031c00

def z211 : W := mkw 0x90f7fc0857fbde09 0x75fffc08fffffc00

def z212 : W := mkw 0x10fffd4003fed884 0xfeffff4003ffffc7

def z213 : W := mkw 0x8108015b740526df 0x8b0003fffc0003ff

def z214 : W := mkw 0x08fdebefa8012240 0x7ffffffffe03e3c0

def z215 : W := mkw 0x03d9e3c7a30cf1e4 0x02b98307021ce1c0

def z216 : W := mkw 0x800a155854e70e9f 0xfffe7ff8ffff1fff

def z217 : W := mkw 0x85feb3fb33ff63f7 0xffffb3ff33ffe3ff

def z218 : W := mkw 0x8002141854e30e1b 0xfd00304831e31e3f

def z219 : W := mkw 0x1affffefebfbff68 0x7ffffffffffffff8

def z220 : W := mkw 0x08fdebe6ab009000 0x7fffffffff83fc00

def z221 : W := mkw 0x14f7feb003fad932 0x74fffcb003fffc38

def z222 : W := mkw 0x01080143200420c4 0x02000307000001c0

def z223 : W := mkw 0x0002041044c00c1a 0x00464cb0cd801c38

def z224 : W := mkw 0x00e6000003d00000 0x64fe000003fc0000

def z225 : W := mkw 0x89fdfbefb82f62c5 0xffb9b34f327fe3c7

def z226 : W := mkw 0x8118b142302e4085 0xfbb9b34f307c0007

def z227 : W := mkw 0x04ee07f047d40dbe 0xeefe4ff0cffc1fff

def z228 : W := mkw 0x05fea3f323dc61f6 0xeeff83f703fce3ff

def z229 : W := mkw 0x00c1428480000000 0x5bc1c38fc0000000

def z230 : W := mkw 0x06ee03fdc3d527fe 0xeffe03ffc3fc03ff

def z231 : W := mkw 0x04ee03f003d401b6 0xa2be0370027c01c7

def z232 : W := mkw 0x1036bc0000fa4800 0x747e7c0001ff1c00

def z233 : W := mkw 0x00e5480000000000 0x00464c0000000000

def z234 : W := mkw 0x04ee03f003d00132 0x6afe03f001800038

def z235 : W := mkw 0x88fffff6bce20813 0xfbfffffffc600007

def z236 : W := mkw 0x0402001003d00132 0x0000000001800038

def z237 : W := mkw 0x8118b14b302b6241 0x7bb9b34f3003e000

def z238 : W := mkw 0x11fde943231cf0c4 0x02b98307021ce1c0

def z239 : W := mkw 0x00c0028903012360 0x5fc1838f0383e3f8

def z240 : W := mkw 0x0010a00000000000 0x70b9b00000000000

def z241 : W := mkw 0x04ec03f0000401b6 0xeafe03f0000003ff

def z242 : W := mkw 0x8118b14b702f66cd 0xfff9f3cff3ffffff

def z243 : W := mkw 0x04000010000401b6 0x80000000000003ff

def z244 : W := mkw 0x0018b140002e4084 0xfeb9b340027fe3c7

def z245 : W := mkw 0x0201428dc001b768 0x1b01c38fc003fff8

def z246 : W := mkw 0x0008014000040084 0x8a000340000003c7

def z247 : W := mkw 0x10f5fc00033ad800 0x10b9fc00021ffc00

def z248 : W := mkw 0x8112b41b74eb6e5b 0xfd47fcfffde3fe3f

def z249 : W := mkw 0x0000000000000000 0x090000f8fc000000

def z250 : W := mkw 0x0002041044c00c1a 0x0000000001801c38

def z251 : W := mkw 0x0011e80000000000 0x1001fc0000000000

def z252 : W := mkw 0x14ffffe003fed9a4 0x76ffff0003fffdc0

def z253 : W := mkw 0x8118b54b742f6ecd 0xffb9ff4ffe7fffc7

def z254 : W := mkw 0x02c943cdc305b7ec 0xfff9c3cfc3ffffff

def z255 : W := mkw 0x8502101913ff63f7 0x8400000003ffe3ff

def z256 : W := mkw 0x14ee17f003fed9b6 0xeefe03f003ffffff

def z257 : W := mkw 0x89fffffffcef6edf 0xffffffffffffffff

def z258 : W := mkw 0x99ffffefbbfffac5 0xffffffffffffffc7

def z259 : W := mkw 0x000a015000c40096 0xeefe03f003fc03ff

def z260 : W := mkw 0x0810a80228000000 0x00003c003c000000

def z261 : W := mkw 0x10f7fc0003fad800 0x207e7c0001fc1c00

def z262 : W := mkw 0x0000000000000000 0x00464cb0cc000000

def z263 : W := mkw 0x8911f80fb82b6241 0x1101fc0ffc03e000

def z264 : W := mkw 0x1036bc0003fad800 0x243e3c0003fffc00

def z265 : W := mkw 0x83d1f28ff32bf769 0x5fc1f38ff383fff8

def z266 : W := mkw 0x12f5ea8dc319f768 0x5ff9c38fc39ffff8

def z267 : W := mkw 0x8000100910232241 0xff81b34f3263e3c7

def z268 : W := mkw 0x95fffffb33fffbf7 0xffffffff33ffffff

def z269 : W := mkw 0x02c1428dc301b768 0x068183070383fff8

def z270 : W := mkw 0x8311f00ff02bf649 0x1101f00ff003fc00

def z271 : W := mkw 0x913ebd4230fe4885 0xa03e3c40307c0007

def z272 : W := mkw 0x02c14284c3009528 0x4ec04380c3801ff8

def z273 : W := mkw 0x10f7fc0003fad800 0x7dfffcf8fffffc00

def z274 : W := mkw 0x91f7fc0913fffac5 0xf4fffc0003ffffc7

def z275 : W := mkw 0x8002141954e32e5b 0xffc7ffffffe3ffff

def z276 : W := mkw 0x0002000000c00000 0x6446000001e00000

def z277 : W := mkw 0x00e6140003f20800 0x74fe7c0003ff1c00

def z278 : W := mkw 0x083de966a8000000 0x313ffc7ffc000000

def z279 : W := mkw 0x84ee13f813f703b7 0xfffe33f833ff03ff

def z280 : W := mkw 0x042c016000140084 0x00380000001c0000

def z281 : W := mkw 0x083ca96228000000 0x203e3c703c000000

def z282 : W := mkw 0x8002141854e30e1b 0xdd404088c1e31e3f

def z283 : W := mkw 0x88fffffefce30e1b 0xfffffffffde31e3f

def z284 : W := mkw 0x09fdebe7a80c60c4 0x02b98307021ce1c0

def z285 : W := mkw 0x8002141854e30e1b 0xa4063c703de31e3f

def z286 : W := mkw 0x1002140000fa4800 0x00000000007c0000

def z287 : W := mkw 0x06ed43e58314b1e4 0x02b98307021ce1c0

def z288 : W := mkw 0x00c3540003e29800 0x74c7fc0003e3fc00

def z289 : W := mkw 0x0201400dc301b768 0x1501c00fc383fff8

def z290 : W := mkw 0x81081149102f62c5 0xeeb80340027fe3c7

def z291 : W := mkw 0x14e74eb003d09932 0x00464cb001801c38

def z292 : W := mkw 0x02c14284c3009528 0x54c1c080c383fc38

def z293 : W := mkw 0x93ffffcff3ffffed 0xffffffcff3ffffff

def z294 : W := mkw 0x04e6001003d401b6 0xe4fe000003fc03ff

def z295 : W := mkw 0x84ee17f857f70fbf 0xeefe03f003ff1fff

def z296 : W := mkw 0x10f7fc0000fa4800 0x70fffc00007c0000

def z297 : W := mkw 0x8200029dd401277b 0x8b0003fffc0003ff

def z298 : W := mkw 0x04ec03e0031401a4 0x4ef80380039c03f8

def z299 : W := mkw 0x0c0803f6a80401b6 0x8b0003fffc0003ff

def z300 : W := mkw 0x0000000840010608 0x11004008c0031c00

def z301 : W := mkw 0x1036bc0000fa4800 0x74bfbc00027fe000

def z302 : W := mkw 0x00ee014003d40084 0xeefe034003fc03c7

def z303 : W := mkw 0x800000185401061b 0xdd4040f8fd831e3f

def z304 : W := mkw 0x84e616b857f30f3b 0xfd467cf8fde31e3f

def z305 : W := mkw 0x100000000318d000 0x00000000021ce000

def z306 : W := mkw 0x80ee17f854e30e1b 0xfffe7ff8fde31e3f

def z307 : W := mkw 0x00f7e80003d00000 0x74fffc0003fc0000

def z308 : W := mkw 0x0801480488000000 0x00004c00cc000000

def z309 : W := mkw 0x00c0028843010728 0x5fc04388c3831ff8

def z310 : W := mkw 0x0cfdebf6a80401b6 0xfbfffffffc0003ff

def z311 : W := mkw 0x0000028000000120 0x0a000380000003f8

def z312 : W := mkw 0x81001000102e4085 0x80000000007c0007

def z313 : W := mkw 0x04ef43f003d491b6 0xfeffc3f003ffffff

def z314 : W := mkw 0x10f7fc1047fadc1a 0x74fffcb0cffffc38

def z315 : W := mkw 0x10f5e8000318d000 0x70fffc00021ce000

def z316 : W := mkw 0x04ec03e0031401a4 0xeeb80340027c03c7

def z317 : W := mkw 0x81001009102b6241 0x000000000003e000

def z318 : W := mkw 0x0200028dc301b768 0x0f00038fc383fff8

def z319 : W := mkw 0x08fdebe6a8000000 0x0bb983fffc000000

def z320 : W := mkw 0x10f7fc0003fad800 0x20bfbc00027ce000

def z321 : W := mkw 0x0ce74ab48bd00132 0x00464cb0cd800038

def z322 : W := mkw 0x18f7fc06abfad800 0x75fffc0ffffffc00

def z323 : W := mkw 0x0000028480000000 0x0b00038fc0000000

def z324 : W := mkw 0x0ad1ea8feb01b768 0x5fc1ff8fff83fff8

def z325 : W := mkw 0x10e6140003fad800 0x64fe000003fffc00

def z326 : W := mkw 0x14f7fc1003fed9b6 0xf4fffc0003ffffff

def z327 : W := mkw 0x02c142858300b160 0x56c1c3070383fdc0

def z328 : W := mkw 0x04c2029003d401b6 0xcec0038003fc03ff

def z329 : W := mkw 0x81d9f14b332ff2c5 0xfff9f34f33ffffc7

def z330 : W := mkw 0x8008114810270285 0xffb83348327f03c7

def z331 : W := mkw 0x98fffffefffbde1b 0xfffffffffffffe3f

def z332 : W := mkw 0x1011e8000008d000 0x000180000000e000

def z333 : W := mkw 0x04ee03f003d401b6 0xfffe7ff8fffc03ff

def z334 : W := mkw 0x8002141854e30e1b 0x84464cb0cde31e3f

def z335 : W := mkw 0x0002001000c00012 0xa006007000600007

def z336 : W := mkw 0x083ca96228000000 0x0038000000000000

def z337 : W := mkw 0x14febff003fe49b6 0xeefe3ff003fc03ff

def z338 : W := mkw 0x0811e806a8000000 0x0001800700000000

def z339 : W := mkw 0x08e54aa488000000 0x5bc7cfbfcc000000

def z340 : W := mkw 0x0002041844c10e1a 0x5d464cb8cd831e38

def z341 : W := mkw 0x8002141854e30e1b 0x8d0000f8fde31e3f

def z342 : W := mkw 0x08e54aa488000000 0x0000000000000000

def z343 : W := mkw 0x90f7fc1857fbde1b 0xf4fffc0003fffe3f

def z344 : W := mkw 0x00c2029003c00132 0xeec603f003e003ff

def z345 : W := mkw 0x811ab55b34ef6ad7 0xffbfbf7f3e7fe3c7

def z346 : W := mkw 0x8000100850230609 0xfd4070c8f1e31e3f

def z347 : W := mkw 0x8110b00b302b6241 0x75b9b00f327fe000

def z348 : W := mkw 0x83c943cff305b7ed 0xdfc1c3cff383ffff

def z349 : W := mkw 0x10f7ec0003d8d800 0x00ffcc00039cfc00

def z350 : W := mkw 0x0026000000d00000 0x203e0000007c0000

def z351 : W := mkw 0x10260c0000d00800 0x00060c0000000000

def z352 : W := mkw 0x8110b00b302b6241 0xfd01b04f3063e207

def z353 : W := mkw 0x02c1428dc0012768 0x5bc1c38fc00003f8

def z354 : W := mkw 0x00e6028003d00120 0x6efe038003fc03f8

def z355 : W := mkw 0x18fffd622bfad800 0x74fffc703ffffc00

def z356 : W := mkw 0x0000000840010608 0x09000088c0000238

def z357 : W := mkw 0x12c3568dc3fbff68 0x5fc1c38fc3fffff8

def z358 : W := mkw 0x1034a80000184000 0x00380000001c0000

def z359 : W := mkw 0x12f7fe8583faf960 0x76ffff0703fffdc0

def z360 : W := mkw 0x02c140094301b768 0x54c1c0000383fff8

def z361 : W := mkw 0x12e74e8dc3d1bf68 0x5fc7cf8fc383fff8

def z362 : W := mkw 0x8202169dd4e32f7b 0xff467ffffde31fff

def z363 : W := mkw 0x8813fc1efce30e1b 0xfd47fcfffde31e3f

def z364 : W := mkw 0x800000185401061b 0x800000000000023f

def z365 : W := mkw 0x90e75c1857f39e1b 0xfd467cf8fde31e3f

def z366 : W := mkw 0x042e017003d401b6 0xa43e007003fc03ff

def z367 : W := mkw 0x0000000000040084 0x84000000027c03c7

def z368 : W := mkw 0x12f7fc0dc3fbfe48 0x75fffc0fc3fffc00

def z369 : W := mkw 0x10d1fc00032ad800 0x54c1fc000383fc00

def z370 : W := mkw 0x0818a3e6a8000000 0x7bb9b3fffc000000

def z371 : W := mkw 0x00c1400000000000 0x50c1c00000000000

def z372 : W := mkw 0x183ebd6228fa4800 0x203e3c703c7c0000

def z373 : W := mkw 0x04e602b003d00132 0x64fe00b003fc0038

def z374 : W := mkw 0x893cb96b382f62c5 0xffbfbf7f3e7fe3c7

def z375 : W := mkw 0x0cffebf6abd401b6 0xeeff83f703fc03ff

def z376 : W := mkw 0x811ab55b74ef6edf 0xffb9b34f33ffffff

def z377 : W := mkw 0x8118b14b302f62c5 0xab38334f307c03c7

def z378 : W := mkw 0x02c1400dc301b648 0x55c1c00fc383fc00

def z379 : W := mkw 0x020140058000b040 0x000180070000e000

def z380 : W := mkw 0x040803e0000401a4 0x02000300000001c0

def z381 : W := mkw 0x8002141854e30e1b 0x11467cb8fd831c38

def z382 : W := mkw 0x02c002894301b768 0x4ec003800383fff8

def z383 : W := mkw 0x02c142858300b160 0x4ec183870380e3f8

def z384 : W := mkw 0x0000040044000c08 0x00004c00cc001c00

def z385 : W := mkw 0x8cfffffefff70fbf 0xffffffffffff1fff

def z386 : W := mkw 0x080803e6a8000000 0x0200030700000000

def z387 : W := mkw 0x18ffefe6abd09800 0x7bfffffffd801c00

def z388 : W := mkw 0x00c0028000000000 0x4ac0038000000000

def z389 : W := mkw 0x8002141014e20813 0xf4467c703de31c07

def z390 : W := mkw 0x0000000900012240 0x0b00030f000003c0

def z391 : W := mkw 0x10f7fc0903fbfa40 0x7fffff0f03ffffc0

def z392 : W := mkw 0x14fdebe0031cd1a4 0x02b98300021ce1c0

def z393 : W := mkw 0x10e74c0003d09800 0x64fe4c0003fc1c00

def z394 : W := mkw 0x04ee03f003d401b6 0x02fe03b0039c01f8

def z395 : W := mkw 0x8203541dd4e3be5b 0xfd47fcfffde3fe3f

def z396 : W := mkw 0x18e74ea48bd09800 0x00464cb0cd801c00

def z397 : W := mkw 0x08fdebe6a8000000 0x72ffff0700000000

def z398 : W := mkw 0x0000000000000000 0x11007c08fc000000

def z399 : W := mkw 0x8002041854c10e1b 0x89464cf8fd801e3f

def z400 : W := mkw 0x0602001943d5b7fe 0x8400000003ffffff

def z401 : W := mkw 0x83d9f3cfb32ff3e5 0xffb9b34f327fe3c7

def z402 : W := mkw 0x91fffd4233fed885 0xf4fffc4033fffc07

def z403 : W := mkw 0x842e157014f60897 0xa03e3c703c7c0007

def z404 : W := mkw 0x10e74c0003d09800 0x00464c0001801c00

def z405 : W := mkw 0x0000000900012240 0x1101800f0003e000

def z406 : W := mkw 0x04ee03f903d523f6 0xffff83ff03ffe3ff

def z407 : W := mkw 0x08fdebe6a8000000 0x207e7cf0fc000000

def z408 : W := mkw 0x8000140854230e09 0x79467cf8fc031c00

def z409 : W := mkw 0x9013fc1854ebde1b 0xfd47fcf8fde3fe3f

def z410 : W := mkw 0x00fca3e220000000 0x7bffb3ff30000000

def z411 : W := mkw 0x1002040003d09800 0x0000000001801c00

def z412 : W := mkw 0x10f7fe8003fad920 0x7effff8003fffff8

def z413 : W := mkw 0x82c1568dd723bf69 0x5fc1ff8fff83fff8

def z414 : W := mkw 0x89fdfbefb82b6241 0x7bfffffffc03e000

def z415 : W := mkw 0x08d1ea86a8000000 0x5bc1ff8ffc000000

def z416 : W := mkw 0x81001009102f62c5 0xdf81830f027fe3c7

def z417 : W := mkw 0x811ab54b30ef6ac5 0xffffff4f33ffffc7

def z418 : W := mkw 0x8000100810230201 0xfd467cf8fc630207

def z419 : W := mkw 0x10f7ec0003d09800 0x70fffc0001801c00

def z420 : W := mkw 0x000803e000000000 0x0a0003f000000000

def z421 : W := mkw 0x83dbf7dff7efffff 0xffffffffffffffff

def z422 : W := mkw 0x00e402a000000000 0x004600b000000000

def z423 : W := mkw 0x840a17f854e70fbf 0xff467ff8fde31fff

def z424 : W := mkw 0x04e606b047d00d3a 0x00464cb0cd801c38

def z425 : W := mkw 0x86ef57fdd7f7bfff 0xffffffffffffffff

def z426 : W := mkw 0x0402001003d401b6 0xec4600f003fc03ff

def z427 : W := mkw 0x14ef4ff003d499b6 0xeefe4ff003fc1fff

def z428 : W := mkw 0x00c0000003000000 0x44c0000003800000

def z429 : W := mkw 0x81d9f3cfb02f62c5 0xfff9f3cff27fe3c7

def z430 : W := mkw 0x02014004c0009408 0x00004000c0001c00

def z431 : W := mkw 0x8118b142302e4085 0xf4b9b040327fe007

def z432 : W := mkw 0x8118b14b302f62c5 0x86b98307027fe3c7

def z433 : W := mkw 0x0afdebe6eb009528 0x7bfffffffd801c38

def z434 : W := mkw 0x94fffff857ffdfbf 0xfffffff8ffffffff

def z435 : W := mkw 0x0002040000c00800 0x00464c0001801c00

def z436 : W := mkw 0x89fdebefb80522c5 0xfbfffffffc0003c7

def z437 : W := mkw 0x08ec03e6a8000000 0x6bfe03fffc000000

def z438 : W := mkw 0x8002141854e30e1b 0xb1067c78fc631c07

def z439 : W := mkw 0x80c3541857e39e1b 0xfdc7fcf8ffe3fe3f

def z440 : W := mkw 0x0000000000000000 0x0000000000000000

def z441 : W := mkw 0x9119fd4b302ffac5 0xffb9ff4f327fffc7

def z442 : W := mkw 0x10f6bc0003fa4800 0x64fe3c0003fc0000

def z443 : W := mkw 0x0000000040000408 0x00404080c1801c38

def z444 : W := mkw 0x08ffffe6a8e20800 0x7ffffffffde31c00

def z445 : W := mkw 0x8002101810e30213 0xfd4630f831e3023f

def z446 : W := mkw 0x81001009102f62c5 0xfd003048327fe3c7

def z447 : W := mkw 0x8319f14ff02ff6cd 0xffb9f34ff27fffc7

def z448 : W := mkw 0x00ec03e000000000 0x02b8030000000000

def z449 : W := mkw 0x00ee03e003d00000 0x6efe03f003fc0000

def z450 : W := mkw 0x0018b142202a4000 0x7fb9b34f327fe000

def z451 : W := mkw 0x83c1528dd32ff7ed 0xdfc1c38fc3ffffff

def z452 : W := mkw 0x0008014220000000 0x0b00034f30000000

def z453 : W := mkw 0x00c1428480000000 0x0281830700000000

def z454 : W := mkw 0x8110b009102f62c5 0xf4b9b000027fe3c7

def z455 : W := mkw 0x06e742b4c3d0953a 0x004640b0c1801c38

def z456 : W := mkw 0x88e75ebcdce30e1b 0xfd467cf8fde31e3f

def z457 : W := mkw 0x02c3469dc7c1bf7a 0x5fc7cfbfcf83fff8

def z458 : W := mkw 0x08ffebf6a8c00012 0xfffffffffde0023f

def z459 : W := mkw 0x02c1428dc301b768 0x7fc7ffffff83fff8

def z460 : W := mkw 0x08fdebe6a8000000 0x02ffcfb7cc000000

def z461 : W := mkw 0x00c1400003009000 0x0040400001801c00

def z462 : W := mkw 0x8108014b300522c5 0xefb8034f327c03c7

def z463 : W := mkw 0x0000000840010608 0x7d467cf8fd831e38

def z464 : W := mkw 0x00001000002a4000 0x04000000027fe000

def z465 : W := mkw 0x9102140913fffac5 0x8400000003ffffc7

def z466 : W := mkw 0x02000284c0000528 0x00000080c0000038

def z467 : W := mkw 0x0002140000e20800 0x20063c0000600000

def z468 : W := mkw 0x8002001854c1061b 0xed4600f8fde0023f

def z469 : W := mkw 0x00f5e80000000000 0x79fffcf8fc000000

def z470 : W := mkw 0x0cfeabf22bd401b6 0xeefe3ff03ffc03ff

def z471 : W := mkw 0x82c3569dd7e3bf7b 0xdfc1c38fc3e3ffff

def z472 : W := mkw 0x04fea3f223d401b6 0xffffb3ff33fc03ff

def z473 : W := mkw 0x08fdebe6a8000000 0x5bf9c38fc0000000

def z474 : W := mkw 0x00c1428d80012240 0x5fc1c38fc203e3c0

def z475 : W := mkw 0x9111fc0b302bfa41 0x1101fc0f3003fc00

def z476 : W := mkw 0x1211fc0dc02bfe48 0x1101fc0fc003fc00

def z477 : W := mkw 0x12f5ea858318f160 0x02b98307021ce1c0

def z478 : W := mkw 0x06ef43f583d4b1f6 0xeeff83f703fce3ff

def z479 : W := mkw 0x0010a00000084000 0x00b98000021ce000

def z480 : W := mkw 0x12e74e84c3d09d28 0x00464c80c1801c38

def z481 : W := mkw 0x0819ebe6a8000000 0x1b01fffffc000000

def z482 : W := mkw 0x00e4000003100000 0x00b80000021c0000

def z483 : W := mkw 0x8100000b30012241 0x0100000f30000000

def z484 : W := mkw 0x16fffffdc3fffffe 0xffffffffc3ffffff

def z485 : W := mkw 0x02c1428dc001b648 0x5bc1c38fc003fc00

def z486 : W := mkw 0x80f7fc1854e30e1b 0xfdfffcf8fde31e3f

def z487 : W := mkw 0x0002140000e20800 0x0400000001e31c00

def z488 : W := mkw 0x9002141857fbde1b 0xfd467cf8fffffe3f

def z489 : W := mkw 0x0afdebe7ab00b160 0x7bfffffffe00e1c0

def z490 : W := mkw 0x88fdebfefc01061b 0xfbfffffffc00023f

def z491 : W := mkw 0x8108114b302f62c5 0x8f00034f327fe3c7

def z492 : W := mkw 0x0cffebf6a8d40096 0xfbfffffffc7c0007

def z493 : W := mkw 0x8002141014e20813 0x8000000000600007

def z494 : W := mkw 0x00c1400003009000 0x008180000200e000

def z495 : W := mkw 0x0018a14b20012240 0x7fb9b34f3203e3c0

def z496 : W := mkw 0x0808016228000000 0x000000703c000000

def z497 : W := mkw 0x08fcabe228000000 0x6afe3ff03c000000

def z498 : W := mkw 0x0ac943efeb01b768 0x5fc1c3ffff83fff8

def z499 : W := mkw 0x04ee17f003f609b6 0xfefe7ff003ff1fff

def z500 : W := mkw 0x08fde96228000000 0x70fffc703c000000

def z501 : W := mkw 0x10e75c0003fad800 0x04464c0003fffc00

def z502 : W := mkw 0x8118b15b742f66df 0xffb9b3fffe7fe3ff

def z503 : W := mkw 0x0200028580002160 0x02000307000001c0

def z504 : W := mkw 0x9036bc1014fa4813 0xa03e3c703c7c0007

def z505 : W := mkw 0x02e7428dc3d1b768 0x7fffc38fc3fffff8

def z506 : W := mkw 0x02c142858300b160 0x5bc1c38fc200e1c0

def z507 : W := mkw 0x04ef43f483d401b6 0xffffc3ffc3fc03ff

def z508 : W := mkw 0x8102141954ef6edf 0xfd467cf8ffffffff

def z509 : W := mkw 0x81d8b3cb332f63e5 0xfff9b3cf33ffe3ff

def z510 : W := mkw 0x0000000900012240 0x040000000203e3c0

def z511 : W := mkw 0x8000001014000013 0x800000703c000007

def z512 : W := mkw 0x0000000100002040 0x028183070200e1c0

def z513 : W := mkw 0x06e742bdc3d1b77a 0x5fc7c3bfc383fff8

def z514 : W := mkw 0x18ffffe6abfad800 0x76ffff0703fffc00

def z515 : W := mkw 0x80c3569cd4e30e1b 0xffc7fffffde31e3f

def z516 : W := mkw 0x8000141854230e1b 0x99007cf8fc031e3f

def z517 : W := mkw 0x12f7fe84c3fadd28 0x74fffc80c3fffc38

def z518 : W := mkw 0x10001400002ad800 0x000000000003fc00

def z519 : W := mkw 0x1811fc06a82ad800 0x1101fc0ffc03fc00

def z520 : W := mkw 0x92f7fe9dd7fbff7b 0xffffffffffffffff

def z521 : W := mkw 0x06c943fdc305b7fe 0xdfc1c3ffc383ffff

def z522 : W := mkw 0x020000094001b648 0x000000000003fc00

def z523 : W := mkw 0x10f7fc0003fad800 0x1047fc000183fc00

def z524 : W := mkw 0x00f5ea8480000000 0x7bffff8fc0000000

def z525 : W := mkw 0x1cfffff6abfed9b6 0xffffffffffffffff

def z526 : W := mkw 0x10f5fc00002ad800 0x70fffc000003fc00

def z527 : W := mkw 0x9002141857fbde1b 0x8400000003fffe3f

def z528 : W := mkw 0x0afdebe7ab00b160 0x02b983070200e1c0

def z529 : W := mkw 0x083ca96228000000 0x7bbfbf7f3c000000

def z530 : W := mkw 0x0002141000e20812 0xfc467cf001e31e3f

def z531 : W := mkw 0x0010b000002a4000 0x1001b0000003e000

def z532 : W := mkw 0x04feb3f003fe41b6 0xfeffb3f003ffe3ff

def z533 : W := mkw 0x810a155b74e72edf 0xff467ffffde31fff

def z534 : W := mkw 0x0000000000000000 0x5b81830f00000000

def z535 : W := mkw 0x0200000940012768 0x00000000000003f8

def z536 : W := mkw 0x0000000800010200 0x5d00000800030200

def z537 : W := mkw 0x042e017000d40096 0xec7e00f001fc023f

def z538 : W := mkw 0x0118a14b200d62c4 0x5fb9830f021fe3c0

def z539 : W := mkw 0x1013fc0003fad800 0x1401fc0003fffc00

def z540 : W := mkw 0x0002001000c00012 0xfd467cf8fde0023f

def z541 : W := mkw 0x81feb14b33ff62c5 0xffffb34f33ffe3c7

def z542 : W := mkw 0x08ed4be488000000 0x6afe4ff0cc000000

def z543 : W := mkw 0x0018a14220000000 0x02b9830700000000

def z544 : W := mkw 0x0cef4bf48bd401b6 0xeefe4ff0cffc03ff

def z545 : W := mkw 0x84ee03f857d507bf 0xeffe03f8fffc03ff

def z546 : W := mkw 0x00f5e80003009000 0x74fffc000383fc00

def z547 : W := mkw 0x8118a14b300522c5 0xfbb9b34f300003c7

def z548 : W := mkw 0x020000010300b160 0x000000000200e1c0

def z549 : W := mkw 0x8318b14b732ff7ed 0xffb9b34f33ffffff

def z550 : W := mkw 0x8118b14b302f62c5 0xa4383040327fe3c7

def z551 : W := mkw 0x8402141857f70fbf 0xfd467cf8ffff1fff

def z552 : W := mkw 0x8012b41854eb4e1b 0xfdfffcf8fffffe3f

def z553 : W := mkw 0x0200000dc0012648 0x0100000fc0000000

def z554 : W := mkw 0x8002141854e30e1b 0xec4600f001e31e3f

def z555 : W := mkw 0x85ee13f913ff63f7 0xeefe03f003ffe3ff

def z556 : W := mkw 0x10f7fc0843fbde08 0x7dfffc88c3fffe38

def z557 : W := mkw 0x8000100010220001 0xa000304030600007

def z558 : W := mkw 0x02c0028dc3012768 0x4fc0038fc38003f8

def z559 : W := mkw 0x08ed4be6a8000000 0x0b464ffffc000000

def z560 : W := mkw 0x81fcb3eb302f62c5 0xffffb3ff327fe3c7

def z561 : W := mkw 0x0002041044c00c1a 0x79467cf8fd801c38

def z562 : W := mkw 0x0408017000040096 0x8000007000000007

def z563 : W := mkw 0x8118b14a302f4285 0xfd383048307f0207

def z564 : W := mkw 0x830803cff00527ed 0x8b0003cff00003ff

def z565 : W := mkw 0x08fdebe6a8000000 0x13b9ff0ffc000000

def z566 : W := mkw 0x0110a00320086040 0x000180070000e000

def z567 : W := mkw 0x1402141003fed9b6 0x8400000003ffffff

def z568 : W := mkw 0x8118b14b302f62c5 0x13b9b30f321fe1c0

def z569 : W := mkw 0x8118a14b300d62c5 0x8bb9834f321ce3c7

def z570 : W := mkw 0x8108014230040085 0x8000004030000007

def z571 : W := mkw 0x8118b14b302f62c5 0x9b01b34f3003e3c7

def z572 : W := mkw 0x08fdebe6a8000000 0x6aff83f700000000

def z573 : W := mkw 0x10e75c0003f29800 0x74467c0001e31c00

def z574 : W := mkw 0x842e157854f70e9f 0xfd7e7cf8fdff1e3f

def z575 : W := mkw 0x04c803f0030401b6 0xcec003f0038003ff

def z576 : W := mkw 0x00f6b00003fa4000 0x74ffb00003ffe000

def z577 : W := mkw 0x893cb962382e4085 0xa03e3c703c7c0007

def z578 : W := mkw 0x82c1429dd701b77b 0xdfc1c3ffff83ffff

def z579 : W := mkw 0x02c1428dc301b768 0x1381c30fc203fdc0

def z580 : W := mkw 0x02d9e3cfe301b768 0x7ff9f3cff383fff8

def z581 : W := mkw 0x04ffebf003d401b6 0xfefffff003fc03ff

def z582 : W := mkw 0x08ffeff6ecc00c1a 0x7bfffffffd801c38

def z583 : W := mkw 0x0a11e80fe801b648 0x1101fc0ffc03fc00

def z584 : W := mkw 0x10c3540003fad800 0x54c1c00003fffc00

def z585 : W := mkw 0x0000001000000012 0x880000f00000023f

def z586 : W := mkw 0x10014c0000009800 0x00004c0000001c00

def z587 : W := mkw 0x8402141857f70fbf 0x8400000003ff1fff

def z588 : W := mkw 0x0afdebefeb01b768 0x5ff9c38fc383fff8

def z589 : W := mkw 0x18ffffe6a8fa4800 0x7bfffffffc7c0000

def z590 : W := mkw 0x8bfdfbeffb2ff7ed 0xffffffffffffffff

def z591 : W := mkw 0x883ebd723ce20813 0xa03e3c703c600007

def z592 : W := mkw 0x8811fc0efc230e09 0x1101fc0ffc031c00

def z593 : W := mkw 0x04ec03e0031401a4 0x6afe03f0021c01c0

def z594 : W := mkw 0x0002001840c1061a 0xfd4640f8c1e31e3f

def z595 : W := mkw 0x04000000031401a4 0x00000000021c01c0

def z596 : W := mkw 0x851ab15b33ff63f7 0xffb9b34f33ffe3ff

def z597 : W := mkw 0x0201400dc001b648 0x5f81c30fc203ffc0

def z598 : W := mkw 0x00ee03f000c00012 0xeefe03f001e0023f

def z599 : W := mkw 0x800010185423061b 0xfd0030f8fc63023f

def z600 : W := mkw 0x14fffd7003fed896 0xf4fffc7003fffc07

def z601 : W := mkw 0x02c1428dc301b768 0x0b40438fc1801ff8

def z602 : W := mkw 0x00c1400843019608 0x5dc1c088c383fe38

def z603 : W := mkw 0x81000009100522c5 0x80000000000003c7

def z604 : W := mkw 0x8002141854e30e1b 0x95007c08fde31e3f

def z605 : W := mkw 0x8918b3efb82f62c5 0xffb9b3fffe7fe3c7

def z606 : W := mkw 0x82c1528dd323b769 0xffc1f3cff3e3ffff

def z607 : W := mkw 0x8affffffffe3bf7b 0xffffffffffe3ffff

def z608 : W := mkw 0x143ebd7000fe4896 0xa03e3c70007c0007

def z609 : W := mkw 0x02c1428dc301b768 0x1141c08fc183fc38

def z610 : W := mkw 0x080002a488000000 0x000000b0cc000000

def z611 : W := mkw 0x04e602b003d00132 0xec4600f001e0023f

def z612 : W := mkw 0x8518b3fb302f63f7 0xffb9b3ff327fe3ff

def z613 : W := mkw 0x12f7fc0943fbff68 0x74fffc0003fffff8

def z614 : W := mkw 0x0000000000000000 0x64b80000027c0000

def z615 : W := mkw 0x08f5eaa488000000 0x70fffcb0cc000000

def z616 : W := mkw 0x90f7fc0813fbda01 0xfdfffc4833fffe07

def z617 : W := mkw 0x8118b142302e4085 0xeeb83340327c03c7

def z618 : W := mkw 0x02f5ea8dc301b768 0x7fffff8fc383fff8

def z619 : W := mkw 0x890803efb80522c5 0x8b0003fffc0003c7

def z620 : W := mkw 0x04ec03f0031401b6 0x8ab803f0021c03ff

def z621 : W := mkw 0x00fdebe000000000 0x7afffff000000000

def z622 : W := mkw 0x8108114b302722c5 0xff00334f306303c7

def z623 : W := mkw 0x8201540dd423be49 0x1101fc0ffc03fc00

def z624 : W := mkw 0x0010a00220000000 0x1101b00f30000000

def z625 : W := mkw 0x1002140003fad800 0x74467c0003fffc00

def z626 : W := mkw 0x85feb3f233fe41b7 0xeefe33f033fc03ff

def z627 : W := mkw 0x850803fb300523f7 0x8b0003ff300003ff

def z628 : W := mkw 0x0002141044e20c1a 0x74467cb0cde31c38

def z629 : W := mkw 0x00c0028003000120 0x02800300020001c0

def z630 : W := mkw 0x0000000000000000 0x5440400001831c00

def z631 : W := mkw 0x0000000000000000 0x684600f000000000

def z632 : W := mkw 0x00e6001003d00012 0xecfe00f003fc023f

def z633 : W := mkw 0x06ee03f943d5b7fe 0xeefe03f003ffffff

def z634 : W := mkw 0x0201400dc001b648 0x5d41c08fc183fe38

def z635 : W := mkw 0x8000140854230e09 0xfd007c48fc631e07

def z636 : W := mkw 0x02c1428dc301b768 0x0b81838fc200e3f8

def z637 : W := mkw 0x10f5f800033ad000 0x74b9b000027fe000

def z638 : W := mkw 0x0cffebf6abd00132 0x7bfffffffd800038

def z639 : W := mkw 0x8002140810e30a01 0xfd467c4831e31e07

def z640 : W := mkw 0x0afdebefe801b648 0x7bfffffffc03fc00

def z641 : W := mkw 0x8318b3cff02f67ed 0xffb9b3cff27fe3ff

def z642 : W := mkw 0x12d1fe8dc32bff68 0x5fc1ff8fc383fff8

def z643 : W := mkw 0x0819e946a8000000 0x7bb9ff4ffc000000

def z644 : W := mkw 0x0002140000e20800 0x7d467cf8fde31c00

def z645 : W := mkw 0x9011fc08542bde09 0x1101fc08fc03fc00

def z646 : W := mkw 0x8010b008102b4201 0xfdb9b048327fe207

def z647 : W := mkw 0x04ee03f003d401b6 0x8a4603f0018003ff

def z648 : W := mkw 0x811ab15b30ef62d7 0xffffb3ff33ffe3ff

def z649 : W := mkw 0x05fca3e3231c61e4 0x02b98307021ce1c0

def z650 : W := mkw 0x853eb17b30ff62d7 0xffbfb37f327fe3c7

def z651 : W := mkw 0x8002140854e30e09 0x75467c08fde31c00

def z652 : W := mkw 0x8110b002302a4001 0x0000300030000000

def z653 : W := mkw 0x8002141014e20813 0xec463cf03de0023f

def z654 : W := mkw 0x0010b000002a4000 0x20383000007c0000

def z655 : W := mkw 0x02c1428483009120 0x0000000000000000

def z656 : W := mkw 0x8dfffbffbbff63f7 0xffffffffffffe3ff

def z657 : W := mkw 0x18fdebe6ab18d000 0x02b98307021ce000

def z658 : W := mkw 0x1010bc00002a4800 0x00003c0000000000

def z659 : W := mkw 0x0000000000000000 0x4e800300020003c0

def z660 : W := mkw 0x10e74c0003d09800 0x54c7cc000383fc00

def z661 : W := mkw 0x913ebd4b30ff6ac5 0xffbfbf4f327fe3c7

def z662 : W := mkw 0x80e6141857f30e1b 0xfdfe7cf8ffff1e3f

def z663 : W := mkw 0x800000185401061b 0xf9467cf8fc00023f

def z664 : W := mkw 0x03d9e3cfe30df7ec 0x5ff9c38fc39ffff8

def z665 : W := mkw 0x0426003000d00012 0x0006003000000000

def z666 : W := mkw 0x08ffebe6abd00000 0x7ffffffffffc0000

def z667 : W := mkw 0x00ed43e480000000 0x7bffc3ffc0000000

def z668 : W := mkw 0x8018b14a30230201 0xffb9b34f30630207

def z669 : W := mkw 0x0000000000000000 0x548180000203e000

def z670 : W := mkw 0x04ee03e003d401a4 0x66fe030003fc01c0

def z671 : W := mkw 0x00c0028003000120 0x0040008001800038

def z672 : W := mkw 0x8110b00b302f62c5 0x9501b00f327fe3c7

def z673 : W := mkw 0x91f7fc0b33fbfa41 0x75fffc0f33fffc00

def z674 : W := mkw 0x00fde94220000000 0x7bffff4f30000000

def z675 : W := mkw 0x8108014b300522c5 0xdf81834f3203e3c7

def z676 : W := mkw 0x0008014000000000 0x6ab8034000000000

def z677 : W := mkw 0x85fcb3eb333f63e5 0xffb9b34f327fe3c7

def z678 : W := mkw 0x00e4000000000000 0x60fe000000000000

def z679 : W := mkw 0x10ffffe003fad800 0x7efffff003fffc00

def z680 : W := mkw 0x0000100000220000 0x7400300000630000

def z681 : W := mkw 0x0118b143202e60c4 0x76b9b307027fe1c0

def z682 : W := mkw 0x08fdebe6a8000000 0x7bb9b34f30000000

def z683 : W := mkw 0x0effebffebd5b7fe 0xffffffffffffffff

def z684 : W := mkw 0x0002041044c00c1a 0xec464cf0cde01e3f

def z685 : W := mkw 0x14ffebf003dcd1b6 0xeeff83f003fce3ff

def z686 : W := mkw 0x09fdebe7a80c60c4 0x7bfffffffe1ce1c0

def z687 : W := mkw 0x0002000003d00000 0x0400000003fc0000

def z688 : W := mkw 0x00f5f800002a4000 0x74fffc00027fe000

def z689 : W := mkw 0x10e5480003109000 0x0000000000000000

def z690 : W := mkw 0x0000000000000000 0x4c40008001800238

def z691 : W := mkw 0x9036bc1854fb4e1b 0xfd7e7cf8fdff1e3f

def z692 : W := mkw 0x000000104400041a 0x000000b0cc000038

def z693 : W := mkw 0x880803fefc01061b 0x8b0003fffc00023f

def z694 : W := mkw 0x85feb7fb77ff6fff 0xffffffffffffffff

def z695 : W := mkw 0x8002141854e30e1b 0xa9063cf8fc60023f

def z696 : W := mkw 0x06c3429dc3d5b7fe 0xdfc1c38fc3ffffff

def z697 : W := mkw 0x0cfdebe6ab1401a4 0x02b98307021c01c0

def z698 : W := mkw 0x80c2169857e30f3b 0xffc67ff8ffe31fff

def z699 : W := mkw 0x04ee017003d40096 0xe4fe007003fc0007

def z700 : W := mkw 0x8000140854230e09 0x0000000000031c00

def z701 : W := mkw 0x002c016000000000 0x203e007000000000

def z702 : W := mkw 0x0ae54aa4cb009528 0x00464cb0cd801c38

def z703 : W := mkw 0x853eb17230fe4097 0xa03e3070307c0007

def z704 : W := mkw 0x00ec03e003000120 0x6efe03f0038003f8

def z705 : W := mkw 0x00f7fc0000e20800 0x74fffc0001e31c00

def z706 : W := mkw 0x8000100810230201 0x8400000000630207

def z707 : W := mkw 0x1236be8dc0fb6f68 0x2b3e3f8fc07c03f8

def z708 : W := mkw 0x1002140003fad800 0x64b8000003fffc00

def z709 : W := mkw 0x08fdebe6a8000000 0x33bfff7ffc000000

def z710 : W := mkw 0x18f7fe86abfad800 0x7fffff8ffffffc00

def z711 : W := mkw 0x90f7fc0013fad801 0xf4fffc4033fffc07

def z712 : W := mkw 0x10f7fc0003fad800 0x10fffc00039ffc00

def z713 : W := mkw 0x060803edc00527ec 0x0b00038fc00003f8

def z714 : W := mkw 0x062f417dc0d5b6de 0xb13fc07fc07ffc07

def z715 : W := mkw 0x0cee03f22bd401b6 0xeefe03f03ffc03ff

def z716 : W := mkw 0x10f5fc00033ad800 0x70fffc00021ffc00

def z717 : W := mkw 0x030803cfe00527ec 0x0b00038fc00003f8

def z718 : W := mkw 0x14f7fea003fad920 0x74fffc0003fffc00

def z719 : W := mkw 0x00ee03f000c40096 0xeefe03f003fc03ff

def z720 : W := mkw 0x0012b40000ea4800 0x74b9b00003fffc00

def z721 : W := mkw 0x90f5e8185719d61b 0x89b980f8fe1ce23f

def z722 : W := mkw 0x1012b40003fad800 0x04b9800003fffc00

def z723 : W := mkw 0x09fdebe6a80c4084 0x7bfffffffc1c0000

def z724 : W := mkw 0x06e742b483d09132 0x004600b001800038

def z725 : W := mkw 0x8108014b300522c5 0xffb9834f327fe3c7

def z726 : W := mkw 0x1419fff0002ed9b6 0x9a01fff00003ffff

def z727 : W := mkw 0x0cfdebe6ab100120 0x7bfffffffc000000

def z728 : W := mkw 0x04ef43f483d491b6 0xffffc3ffc3ffffff

def z729 : W := mkw 0x8308014b700527ed 0x8b00034f300003ff

def z730 : W := mkw 0x04080150000401b6 0xeeb80340027c03ff

def z731 : W := mkw 0x12f7fe8483fad920 0x74fffc0003fffc00

def z732 : W := mkw 0x8002141854e30e1b 0xfdfe7cf8ffff1e3f

def z733 : W := mkw 0x88fffffefce30e1b 0x86b9830701e31e3f

def z734 : W := mkw 0x10f7fc1003fad812 0xf4fffc7003fffc07

def z735 : W := mkw 0x042e017003d401b6 0x8438000003fc03ff

def z736 : W := mkw 0x180a17e6abfad800 0x0f0003fffffffc00

def z737 : W := mkw 0x083de966a8000000 0x797ffcfffc000000

def z738 : W := mkw 0x00e7540003f29800 0x74fffc0003fffc00

def z739 : W := mkw 0x8118b14b302f62c5 0xdfb9830f027fe3c7

def z740 : W := mkw 0x85f6b2bb33fb6373 0x1147b0bf3183e038

def z741 : W := mkw 0x18fdebe6ab109000 0x7bfffffffc000000

def z742 : W := mkw 0x04ee03f003d401b6 0xcef8038003fc03ff

def z743 : W := mkw 0x84ec17e857370fad 0x13b87f08fe1f1dc0

def z744 : W := mkw 0x18f7fea48bfad800 0x74fffc0003fffc00

def z745 : W := mkw 0x10f7fe8003fad800 0x7effff8003fffc00

def z746 : W := mkw 0x0118a14b200d62c4 0xffb9834f027fe3c7

def z747 : W := mkw 0x0cef4bf6abd401b6 0xeffe4ffffffc03ff

def z748 : W := mkw 0x0201400dc301b768 0x5f81c30fc383fff8

def z749 : W := mkw 0x1037fc0000fad800 0x747ffc0001fffc00

def z750 : W := mkw 0x0008014000040084 0xeef803c003fc03ff

def z751 : W := mkw 0x10e6140003fad800 0x04b8000003fffc00

def z752 : W := mkw 0x82c3569597e2b973 0xa287bf773e60e1c7

def z753 : W := mkw 0x08f5e806a8000000 0x79fffcfffc000000

def z754 : W := mkw 0x020000094301b768 0x5fc1c38fc383fff8

def z755 : W := mkw 0x040a03f003d401b6 0xeeb803f003fc03ff

def z756 : W := mkw 0x10f7fe8483fad800 0x74fffc80c3fffc00

def z757 : W := mkw 0x08f5eaa6a8000000 0x7947fcfffc000000

def z758 : W := mkw 0x0e0803ffe80527fe 0x8b0003fffc0003ff

def z759 : W := mkw 0x9118bd4b302f6ac5 0xffb9bf4f327fe3c7

def z760 : W := mkw 0x8108014b700526cd 0x8b0003cff00003ff

def z761 : W := mkw 0x82c1428dd701b769 0x5fc1c38fff83fff8

def z762 : W := mkw 0x9202141957fbff7b 0x8400000003ffffff

def z763 : W := mkw 0x10f7ec0003d8d800 0x54ffcc00039ffc00

def z764 : W := mkw 0x18fdebe6a8184000 0x7bfffffffc1c0000

def z765 : W := mkw 0x10f7fc0003fad800 0x54f9c00003fffc00

def z766 : W := mkw 0x8002141054e20c1b 0xf4467cf0fde31c3f

def z767 : W := mkw 0x08fdebe6a8000000 0x7ffffffffe0003c0

def z768 : W := mkw 0x0018a14b200522c4 0xffb9b34f327fe3c7

def z769 : W := mkw 0x8118b143302e60c5 0xeeb9b347327ce3c7

def z770 : W := mkw 0x10f5fc00033ad800 0x74b9fc00027ffc00

def z771 : W := mkw 0x0010a00220000000 0x7947fcfffc000000

def z772 : W := mkw 0x91ef4d4b33d5bac5 0x8b464f4f31801fc7

def z773 : W := mkw 0x042e03f000d401b6 0xee7e03f001fc03ff

def z774 : W := mkw 0x1036bc0000fa4800 0x74fffc0003fffc00

def z775 : W := mkw 0x0118a143200c60c4 0xffb9b34f327ce3c7

def z776 : W := mkw 0x8108014b740526cd 0x8b00034ffc0003c7

def z777 : W := mkw 0x90f7fc0017fad801 0x74fffc003ffffc00

def z778 : W := mkw 0x0010b000002a4000 0x74f9f00003fffc00

def z779 : W := mkw 0x0201428dc301b768 0x1f01c38fc383fff8

def z780 : W := mkw 0x18f7fc048bfad800 0x74fffc00cffffc00

def z781 : W := mkw 0x893ebd723cee4897 0xa03e3c703c7c0007

def z782 : W := mkw 0x04ee03f003d401b6 0xa47e00f003fc03ff

def z783 : W := mkw 0x83d9f3c6f32ed5ad 0xa07870c0f1fc1c3f

def z784 : W := mkw 0x8002041854c10e1b 0xf9467cf8fd801e3f

def z785 : W := mkw 0x0811e806a8000000 0x3107fc7ffc000000

def z786 : W := mkw 0x0c13e816abd401b6 0x9501fc0ffffc03ff

def z787 : W := mkw 0x04ee03f003d401b6 0xfeff83f003ffe3ff

def z788 : W := mkw 0x8118b14b302f62c5 0xf6b9b307027fe3c7

def z789 : W := mkw 0x0402001003d401b6 0xe4b8000003fc03ff

def z790 : W := mkw 0x8118b14b702f66cd 0xffb9b3cff27fe3ff

def z791 : W := mkw 0x042e017000d401b6 0xa03e0070007c03ff

def z792 : W := mkw 0x0a3ca96b6b01b768 0x243e3c703f83fff8

def z793 : W := mkw 0x9002141854fb4e1b 0xfd467cf8fdff1e3f

def z794 : W := mkw 0x18fdebe6a808d000 0x7bfffffffc00e000

def z795 : W := mkw 0x08fdebe6a8084000 0x7bfffffffe1ce000

def z796 : W := mkw 0x080803e6a8000000 0x2b063ffffc000000

def z797 : W := mkw 0x18f7fc06abfad800 0x74fffc0703fffc00

def z798 : W := mkw 0x02c1428dc301b768 0xffc1c3cfc3e3ffff

def z799 : W := mkw 0x8118b14b302f62c5 0xfff9f3cff27fe3c7

def z800 : W := mkw 0x00080140030401a4 0xeeb8034003fc03ff

def z801 : W := mkw 0x8110b009102f62c5 0xffb9b30f027fe3c7

def z802 : W := mkw 0x1036bc0000fad800 0x203e3c00007ffc00

def z803 : W := mkw 0x0cfdebe6a80401a4 0x7bfffffffc0001c0

def z804 : W := mkw 0x04ee03f003d401b6 0xfffe33f833fc03ff

def z805 : W := mkw 0x0cfdebe6ab1401a4 0x7fffffffff9c03f8

def z806 : W := mkw 0x02e542adc301b768 0x5fc7c3bfc383fff8

def z807 : W := mkw 0x00f6b40003fa4800 0x74fffc0003fffc00

def z808 : W := mkw 0x02c1428dc301b768 0x5fc1c3ffff83fff8

def z809 : W := mkw 0x04ec03f0031401b6 0xeeb803f0027c03ff

def z810 : W := mkw 0x08fdebe6a8000000 0x2bbfbffffc000000

def z811 : W := mkw 0x02c1428dc301b768 0x7fc1f3cff383fff8

def z812 : W := mkw 0x000a015000c40096 0xeeb8034003fc03ff

def z813 : W := mkw 0x10f7fe8483fad800 0x7ffffffffffffc00

def z814 : W := mkw 0x8002141954e32e5b 0x8400000003e3ffff

def z815 : W := mkw 0x1011fc00002ad800 0x3039fc00007ffc00

def z816 : W := mkw 0x18fdebe6ab18d000 0x7fffffffff9ffc00

def z817 : W := mkw 0x02c1428dc301b768 0x1781c30fc383fff8

def z818 : W := mkw 0x14f7fc3003fad812 0x74fffc3003fffc00

def z819 : W := mkw 0x0cee03f6abd401b6 0xfffe7ffffffc03ff

def z820 : W := mkw 0x10f7fc1003fad812 0xf4fffc0003fffe3f

def z821 : W := mkw 0x02c1428dc301b768 0x7fc7ff8fc383fff8

def z822 : W := mkw 0x8110b00b742b6649 0x1101b00ffc03e000

def z823 : W := mkw 0x1036bc0003fad800 0x74bfbc0003fffc00

def z824 : W := mkw 0x02c1428dc301b768 0x56c1c3070383fff8

def z825 : W := mkw 0x8311f40ff42bfe49 0x1101fc0ffc03fc00

def z826 : W := mkw 0x0118a143200c60c4 0x86b98307027ce3c7

def z827 : W := mkw 0x0000000940012648 0x5f81830f0383fff8

def z828 : W := mkw 0x14f7fc1003fad932 0x74fffc0003fffc38

def z829 : W := mkw 0x00c140094301b648 0x5fc1c38fc383fff8

def z830 : W := mkw 0x8310b00b702bf649 0x1101b00f3003fc00

def z831 : W := mkw 0x04ef43f483d401b6 0xfffffffffffc03ff

def z832 : W := mkw 0x083ca966a8000000 0x213e3c7ffc000000

def z833 : W := mkw 0x00e5400003109000 0x54f9c000039ffc00

def z834 : W := mkw 0x10f7fc0003fad800 0x74fffc703ffffc00

def z835 : W := mkw 0x9311fc0ff02bfe49 0x1101fc0ff003fc00

def z836 : W := mkw 0x02c14285c300b568 0x56c1c387c383fdf8

def z837 : W := mkw 0x0008015000040096 0xeeb803f0027c03ff

def z838 : W := mkw 0x08fdebe6ab000120 0x7bfffffffd800038

def z839 : W := mkw 0x18f7fea48bfad800 0x7fffffbfcffffc00

def z840 : W := mkw 0x08fdebe6a8009000 0x7bfffffffc03fc00

def z841 : W := mkw 0x10f7fe9003fad932 0xfefffff003ffffff

def z842 : W := mkw 0x00080141000420c4 0xeeb98347027ce3c7

def z843 : W := mkw 0x08fdebe6ab100000 0x7bfffffffe1c0000

def z844 : W := mkw 0x8102141954e72edf 0x8400000001e31fff

def z845 : W := mkw 0x00c1400003009000 0x74f9c00003fffc00

def z846 : W := mkw 0x18f7fc022bfad800 0x74fffc003ffffc00

def z847 : W := mkw 0x80081149102722c5 0xffb9b34f327fe3c7

def z848 : W := mkw 0x10d1fc00032ad800 0x74f9fc0003fffc00

def z849 : W := mkw 0x08fcabe6a8000000 0x6bfe3ffffc000000

def z850 : W := mkw 0x89e55aad982f62c5 0x84464cb0ce7fe3c7

def z851 : W := mkw 0x08fdebe6a8000000 0x2b7e7ffffc000000

def z852 : W := mkw 0x14ee07f003d499b6 0xeefe03f003fc1fff

def z853 : W := mkw 0x8118b14b302f62c5 0xb3b9b34f327fe1c7

def z854 : W := mkw 0x18f7fea48bfad800 0x7dfffcf8fffffc00

def z855 : W := mkw 0x0000000000000000 0x7bc7fffffc000000

def z856 : W := mkw 0x04ec03e0031401a4 0xeef803c003fc03ff

def z857 : W := mkw 0x02c1428dc301b768 0x06c1c387c383fff8

def z858 : W := mkw 0x08ec03e6a8000000 0x7bfe7ffffc000000

def z859 : W := mkw 0x18f7fea6abfad800 0x75fffcbffffffc00

def z860 : W := mkw 0x08fdebe6a8000000 0x7ffffffffe03e000

def z861 : W := mkw 0x8202141954e32f7b 0x8400000001e31fff

def z862 : W := mkw 0x08fdebe6a8000000 0x317ffcfffc000000

def z863 : W := mkw 0x8118b14b302f62c5 0xffffff4f327fe3c7

def z864 : W := mkw 0x083cabe6a8000000 0x7bbfbffffc000000

def z865 : W := mkw 0x083debe6a8000000 0x3b3ffffffc000000

def z866 : W := mkw 0x0010b400002a4800 0x74b9fc00027ffc00

def z867 : W := mkw 0x04e6001003d401b6 0xecfe00f003fc03ff

def z868 : W := mkw 0x0cfdebe6ab1401a4 0xfffffffffe7c03c7

def z869 : W := mkw 0x000803c0000401a4 0xeeb803c0027c03ff

def z870 : W := mkw 0x04e6001003d401b6 0x84b8000003fc03ff

def z871 : W := mkw 0x02e6028dc3d12768 0x6ffe038fc3fc03f8

def z872 : W := mkw 0x10f7fc0003fad800 0x74b9b00003fffc00

def z873 : W := mkw 0x1012b40003fad800 0x74fffc0003fffc00

def z874 : W := mkw 0x8118b14b702f66cd 0xffffffffffffffff

def z875 : W := mkw 0x90f7fc1017fad813 0xf4fffc0003fffc07

def z876 : W := mkw 0x8118b14b302f62c5 0xfff9b3cf33ffe3ff

def z877 : W := mkw 0x10f7e80003d8d000 0x74ffc00003fffc00

def z878 : W := mkw 0x04ef43f003d401b6 0xfeffc3f003fc03ff

def z879 : W := mkw 0x0118a143200c60c4 0xa2b98347027ce1c7

def z880 : W := mkw 0x8002141854eb4e1b 0xfd467cf8fffffe3f

def z881 : W := mkw 0x10e75c0003fad800 0x64fe4c0003fffc00

def z882 : W := mkw 0x04e602b003d401b6 0xe4fe00b003fc03ff

def z883 : W := mkw 0x02e5428dc301b768 0x7fffc38fc383fff8

def z884 : W := mkw 0x8118b54b742f6ecd 0xffb9b34f327fffc7

def z885 : W := mkw 0x08fdebe6a8000000 0x7ffffffffd800238

def z886 : W := mkw 0x1037fc0000fad800 0x74bffc00027ffc00

def z887 : W := mkw 0x8918b94b382f62c5 0xffb9bf4f3e7fe3c7

def z888 : W := mkw 0x10f5e8000318d000 0x10b9c000021ffc00

def z889 : W := mkw 0x8118b14b302f62c5 0xffb9b3fffe7fe3c7

def z890 : W := mkw 0x0ae54aadcb01b768 0x7fc7ffffff83fff8

def z891 : W := mkw 0x10f5e8000318d000 0x04b98000039ffc00

def z892 : W := mkw 0x04ee03f003d401b6 0xaabe03f0027c03ff

def z893 : W := mkw 0x1035fc00003ad800 0x1039fc00001ffc00

def z894 : W := mkw 0x8911fc0ffc2b6e49 0x1101fc0ffc03fc00

def z895 : W := mkw 0x8118b14b702f66cd 0xffb9f34ff27fffc7

def z896 : W := mkw 0x0011f000002ad000 0x74b9f000027ffc00

def z897 : W := mkw 0x00d3f40003ead800 0x74fffc0003fffc00

def z898 : W := mkw 0x10e6140003fad800 0x74fe7c0003fffc00

def z899 : W := mkw 0x18f7fc06abfad800 0x7dfffcfffffffc00

def z900 : W := mkw 0x00ee015003d40096 0xeefe03f003fc03ff

def z901 : W := mkw 0x02c1428dc301b768 0x13c1c38fc383fdf8

def z902 : W := mkw 0x08fdebe6a8040084 0x7bfffffffe1c01c0

def z903 : W := mkw 0x04e6029003d401b6 0xeefe038003fc03ff

def z904 : W := mkw 0x0cef4bf48bd401b6 0xfffe7ff8fffc03ff

def z905 : W := mkw 0x08fdebe6a8000000 0x7ffffffffd831c00

def z906 : W := mkw 0x083cabe6a8000000 0x7b7e7ffffc000000

def z907 : W := mkw 0x0002041044c00c1a 0xfd467cf8fde01e3f

def z908 : W := mkw 0x10f5f800033ad000 0x74f9f00003fffc00

def z909 : W := mkw 0x08ed4be6a8000000 0x7b467ffffc000000

def z910 : W := mkw 0x8002141054e20c1b 0xec467cf0fde01e3f

def z911 : W := mkw 0x14f7feb003fad932 0x7effffb003fffff8

def z912 : W := mkw 0x040803f0000401b6 0xaa3803f0007c03ff

def z913 : W := mkw 0x1cef4ff48bd499b6 0xeefe4ff0cffc1fff

def z914 : W := mkw 0x8118b54b742f6ecd 0xfffffffffe7fffc7

def z915 : W := mkw 0x0cfdebe6a8140084 0x7bfffffffc1c0000

def z916 : W := mkw 0x08000006a8000000 0x79467cfffc000000

def z917 : W := mkw 0x0200028dc0012768 0x5fc1c38fc383fff8

def z918 : W := mkw 0x040a03f000c401b6 0xeefe03f003fc03ff

def z919 : W := mkw 0x0bfdebe7ab0cf1e4 0x02b98307021ce1c0

def z920 : W := mkw 0x10f7fc1003fad812 0xfdfffcf8fffffe3f

def z921 : W := mkw 0x10d3f40003fad800 0x74f9f00003fffc00

def z922 : W := mkw 0x10f7fc0003fad800 0x7cfffcf003fffc00

def z923 : W := mkw 0x14ef4bf003d491b6 0xeefe03f003fc03ff

def z924 : W := mkw 0x020803cdc00527ec 0x8b0003cfc00003ff

def z925 : W := mkw 0x10f5fc00033ad800 0x54f9fc00039ffc00

def z926 : W := mkw 0x08e54aa488000000 0x7bc7fffffc000000

def z927 : W := mkw 0x02e54a8dc301b768 0x5fc7cf8fc383fff8

def z928 : W := mkw 0x10f7fc0003fad800 0x307ffc0001fffc00

def z929 : W := mkw 0x8002141854e30e1b 0xa4467cf0fde31e3f

def z930 : W := mkw 0x02c1428dc301b768 0x5f81830f0383fff8

def z931 : W := mkw 0x8118b143302e60c5 0xf6b9b347327fe1c7

def z932 : W := mkw 0x0ac14a8dcb01b768 0x5fc1cf8fcf83fff8

def z933 : W := mkw 0x00c142890301b360 0x5fc1c38f0383fff8

def z934 : W := mkw 0x10f7fc0003fad800 0x30bffc00027ffc00

def z935 : W := mkw 0x00ee03c003d401a4 0xeefe03c003fc03ff

def z936 : W := mkw 0x02c002894301b768 0x5fc1838f0383fff8

def z937 : W := mkw 0x011aa55364cc6cde 0x02ffcfb7cf9cfdf8

def z938 : W := mkw 0x00d9e3c6a0000000 0x7bfffffffc000000

def z939 : W := mkw 0x10f7fea003fad800 0x74fffcb003fffc00

def z940 : W := mkw 0x870803fff00527ff 0x8b0003fff00003ff

def z941 : W := mkw 0x8118b14b302f62c5 0x97b9b30f327fe3c7

def z942 : W := mkw 0x0afdebe6ab009120 0x7bfffffffc000000

def z943 : W := mkw 0x02c1428dc301b768 0x7fc7c3ffc383fff8

def z944 : W := mkw 0x02c1428dc301b768 0x5fc7cfbfcf83fff8

def z945 : W := mkw 0x04ee03f003d401b6 0xa6be037003fc03ff

def z946 : W := mkw 0x10f7fe8003fad920 0x74fffc8003fffc38

def z947 : W := mkw 0x8002141954e32e5b 0xfd47fcfffde3fe3f

def z948 : W := mkw 0x08fdebe6a8040084 0xfbfffffffc0003c7

def z949 : W := mkw 0x8118b143302e60c5 0xfbb9b34f327ce1c7

def z950 : W := mkw 0x8110b00b702b6649 0x1101f00ff003fc00

def z951 : W := mkw 0x083ca96228000000 0x7bfffffffc000000

def z952 : W := mkw 0x0cef4bf48bd401b6 0xffffcfffcffc03ff

def z953 : W := mkw 0x040a015003d401b6 0x86b8030003fc03ff

def z954 : W := mkw 0x10f7fe8003fad920 0x76ffff0003fffdc0

def z955 : W := mkw 0x00ed43e480000000 0x7bfffffffc000000

def z956 : W := mkw 0x10f7fe8483fad920 0x7fffff8fc3fffff8

def z957 : W := mkw 0x8b11f80ff82bf649 0x1101fc0ffc03fc00

def z958 : W := mkw 0x18f7fc200bfad800 0x74fffc300ffffc00

def z959 : W := mkw 0x1036bc0003fad800 0x0438000003fffc00

def z960 : W := mkw 0x04ee03f003d401b6 0xeffe03f8fffc03ff

def z961 : W := mkw 0x00fde94220000000 0x7bfffffffc000000

def z962 : W := mkw 0x06e542adc311b768 0x5fc1c38fc383fff8

def z963 : W := mkw 0x00f7f00003fad000 0x74fff00003fffc00

def z964 : W := mkw 0x1010b400002ad800 0x74b9b000027ffc00

def z965 : W := mkw 0x1013fc0000ead800 0x74fffc0003fffc00

def z966 : W := mkw 0x913ebd5234fe4897 0xa03e3c703c7c0007

def z967 : W := mkw 0x10f6bc0003fad800 0x64fe3c0003fffc00

def z968 : W := mkw 0x00f5ea8480000000 0x7bfffffffc000000

def z969 : W := mkw 0x8002141854e30e1b 0xfdc7fcf8ffe3fe3f

def z970 : W := mkw 0x04ec03f0000401b6 0xeefe03f0027c03ff

def z971 : W := mkw 0x8110b40b742b6e49 0x1101b00f3003fc00

def z972 : W := mkw 0x08fde966a8000000 0x71fffc7ffc000000

def z973 : W := mkw 0x8502141957ff6fff 0x8400000003ffffff

def z974 : W := mkw 0x02c1428dc301b768 0x0f81838fc383fff8

def z975 : W := mkw 0x1036bc0003fad800 0x747e7c0003fffc00

def z976 : W := mkw 0x08fdebe6ab0401a4 0xfffffffffffc03ff

def z977 : W := mkw 0x10f7fc0003fad800 0x04ffcc0003fffc00

def z978 : W := mkw 0x08fdebe6a8000120 0x7bfffffffc0003f8

def z979 : W := mkw 0x10f7fc0003fad800 0x7fffff0f03fffc00

def z980 : W := mkw 0x1011fc00002ad800 0x10b9fc00021ffc00

def z981 : W := mkw 0x042e03f003d401b6 0xae3e03f003fc03ff

def z982 : W := mkw 0x10f7fe8483fad800 0x76ffff0703fffc00

def z983 : W := mkw 0x0ee74ab4cbd0953a 0x00464cb0cd801c38

def z984 : W := mkw 0x04ee017003d401b6 0xe4fe007003fc03ff

def z985 : W := mkw 0x02c1428dc301b768 0x4ec183870383fff8

def z986 : W := mkw 0x8308014ff00526cd 0x8b00034ff00003c7

def z987 : W := mkw 0x8118b14b702f66cd 0xffb9b34f33ffffff

def z988 : W := mkw 0x8118b14b302f62c5 0xeeb98347027fe3c7

def z989 : W := mkw 0x90f7fc1017fad813 0xfdfffcf8fffffc07

def z990 : W := mkw 0x08fdebe6ab009000 0x7bfffffffd801c00

def z991 : W := mkw 0x04ee03f003d401b6 0xeefe3ff03ffc03ff

def z992 : W := mkw 0x00d1e0000308d000 0x54f9c000039ffc00

def z993 : W := mkw 0x10f7fc0483fad800 0x75fffc0fc3fffc00

def z994 : W := mkw 0x04ef43f483d401b6 0xeefe43f0c3fc03ff

def z995 : W := mkw 0x060803f9400527fe 0x8a0003f0000003ff

def z996 : W := mkw 0x8118b14b302f62c5 0xfff9f34f33ffffc7

def z997 : W := mkw 0x10f7fc0003fad800 0x7dfffc4833fffc00

def z998 : W := mkw 0x00c1428dc0012648 0x5fc1c38fc383fff8

def z999 : W := mkw 0x890803fffc0526df 0x8b0003fffc0003ff

def z1000 : W := mkw 0x042e03f000d401b6 0xeebe03f0027c03ff

def z1001 : W := mkw 0x14ef4ff003d499b6 0xfeffcff003ffffff

def z1002 : W := mkw 0x04c943f0030491b6 0xdec1c3f00383ffff

def z1003 : W := mkw 0x04ee015003d401b6 0xeefe034003fc03ff

def z1004 : W := mkw 0x00f5f800032ad000 0x74fffc0003fffc00

def z1005 : W := mkw 0x0cef43f6abd401b6 0xffffc3fffffc03ff

def z1006 : W := mkw 0x10f7fc0003fad800 0x7cfffc8003fffe38

def z1007 : W := mkw 0x0426001003d401b6 0xa43e000003fc03ff

def z1008 : W := mkw 0x04ee03f223d401b6 0xeffe03ff33fc03ff

def z1009 : W := mkw 0x10f7fc0003fad800 0x7effff0003ffffc0

def z1010 : W := mkw 0x042e017003d401b6 0xec7e00f003fc03ff

def z1011 : W := mkw 0x8918b16b382f62c5 0xffb9b37f3e7fe3c7

def z1012 : W := mkw 0x8118b54b302f6ac5 0xffb9ff4f327fffc7

def z1013 : W := mkw 0x12e54a8dc311b768 0x5fc1c38fc383fff8

def z1014 : W := mkw 0x8118b14b742f66cd 0xffb9b34ffe7fe3c7

def z1015 : W := mkw 0x8108015b740526df 0x8b00034f300003ff

def z1016 : W := mkw 0x8202141954e3be5b 0x8400000001e3fe3f

def z1017 : W := mkw 0x8118b143302e60c5 0x82b98307027ce1c7

def z1018 : W := mkw 0x04ee03f003d401b6 0xe6fe030003fc03ff

def z1019 : W := mkw 0x02c1428dc301b768 0x1b41c38fc183fff8

def z1020 : W := mkw 0x853eb57234fe4897 0xa03e3c703c7c0007

def z1021 : W := mkw 0x04ee03f003d491b6 0xeefe03f003ffffff

def z1022 : W := mkw 0x8310b00ff02b6649 0x1101b00ff003e000

def z1023 : W := mkw 0x1ce74eb48bd09932 0x00464cb0cd801c38

def z1024 : W := mkw 0x0118b143202e60c4 0xfeb9b347027fe3c7

def z1025 : W := mkw 0x04ee03f003d401b6 0xfffe43f8c3fc03ff

def z1026 : W := mkw 0x00e6000003d09000 0x64fe000003fffc00

def z1027 : W := mkw 0x8002141854e30e1b 0xffc7fffffde31e3f

def z1028 : W := mkw 0x8302141957efffff 0x8400000003ffffff

def z1029 : W := mkw 0x1013fc0003fad800 0x74b9fc0003fffc00

def z1030 : W := mkw 0x811ab55234ee4897 0xa0383040307c0007

def z1031 : W := mkw 0x0002141000e20812 0xfd467cf8fde31e3f

def z1032 : W := mkw 0x10f7fc0003fad800 0x75fffc08fffffc00

def z1033 : W := mkw 0x10f7fc1003fad812 0x74fffcb003fffc38

def z1034 : W := mkw 0x10f5e8000318d000 0x74fffc00039ffc00

def z1035 : W := mkw 0x00c0028943012768 0x5fc1c38fc383fff8

def z1036 : W := mkw 0x8002141954e32e5b 0xfd467cf8ffe3ffff

def z1037 : W := mkw 0x042e017000d40096 0xeefe03f003fc03ff

def z1038 : W := mkw 0x08fdebe6a8000000 0x7ffffffffe7c0000

def z1039 : W := mkw 0x0cef4bf48bd401b6 0xeefe03f003fc03ff

def z1040 : W := mkw 0x04ef43f483d401b6 0xeeff83f703fc03ff

def z1041 : W := mkw 0x00e6029003d00132 0xeefe03f003fc03ff

def z1042 : W := mkw 0x0002001840c1061a 0xfd467cf8fde31e3f

def z1043 : W := mkw 0x8118b54b742f6ecd 0xfff9ffcfffffffff

def z1044 : W := mkw 0x0018b142202e4084 0xffb9b34f327fe3c7

def z1045 : W := mkw 0x0835e826a8000000 0x1107fc3ffc000000

def z1046 : W := mkw 0x10f7fc0223fad800 0x75fffc0f33fffc00

def z1047 : W := mkw 0x02e5428dc311b768 0x5ff9c38fc39ffff8

def z1048 : W := mkw 0x04ee03f003d401b6 0x86fe03b003fc03ff

def z1049 : W := mkw 0x8002141054e20c1b 0xf9467cf8fde01c3f

def z1050 : W := mkw 0x10f7fc1007fad812 0x74fffc300ffffc00

def z1051 : W := mkw 0x04ee03f003d401b6 0xfefe7ff003fc03ff

def z1052 : W := mkw 0x0008014220000000 0x7b467ffffc000000

def z1053 : W := mkw 0x020000094301b768 0x068183070383fff8

def z1054 : W := mkw 0x04ee07f003d409b6 0xeefe4ff003fc1fff

def z1055 : W := mkw 0x8118a14b300d62c5 0xefb9834f327ce3c7

def z1056 : W := mkw 0x08fdebe6ab009000 0x7bfffffffe00e000

def z1057 : W := mkw 0x08f5eaa6a8000000 0x5bc7ffbffc000000

def z1058 : W := mkw 0x10f7fc0003fad800 0x24bfbc0003fffc00

def z1059 : W := mkw 0x10f7fc0003fad800 0x64ff800003fffc00

def z1060 : W := mkw 0x8002141854e30e1b 0xb1467cf8fde31c3f

def z1061 : W := mkw 0x00ca03d003c401b6 0xeefe03f003fc03ff

def z1062 : W := mkw 0x0200028dc301b768 0x5f81838fc383fff8

def z1063 : W := mkw 0x1037fc0003fad800 0x343ffc0003fffc00

def z1064 : W := mkw 0x860803fdd40527ff 0x8b0003fffc0003ff

def z1065 : W := mkw 0x1cfdebe6ab1cd1a4 0x02b98307021ce1c0

def z1066 : W := mkw 0x82c1428dd301b769 0xdfc1c3cff383ffff

def z1067 : W := mkw 0x10f5fc00033ad800 0x00b98000021ffc00

def z1068 : W := mkw 0x0cee03f6abd401b6 0xeefe03f703fc03ff

def z1069 : W := mkw 0x00f7fc0000ea4800 0x74fffc0003fffc00

def z1070 : W := mkw 0x0001400480000000 0x7947fcfffc000000

def z1071 : W := mkw 0x04ca03d003d401b6 0xeef803c003fc03ff

def z1072 : W := mkw 0x08fdebe6a8000000 0xfffffffffc600207

def z1073 : W := mkw 0x9102141957fffedf 0x8400000003ffffff

def z1074 : W := mkw 0x8118b14b302f62c5 0xffbfbf7f3e7fe3c7

def z1075 : W := mkw 0x08fdebe6ab009120 0x7fffffffff83fff8

def z1076 : W := mkw 0x0ac142adcb01b768 0x5fc1c3bfcf83fff8

def z1077 : W := mkw 0x04ef4bf003d401b6 0xeefe4ff003fc03ff

def z1078 : W := mkw 0x0ae54aadcb01b768 0x5fc1c38fc383fff8

def z1079 : W := mkw 0x9211fc0dd42bfe49 0x1101fc0ffc03fc00

def z1080 : W := mkw 0x12e74e94c7d09d3a 0x00464cb0cd801c38

def z1081 : W := mkw 0x0811e806a8000000 0x1147fcbffc000000

def z1082 : W := mkw 0x8602141957f7bfff 0x8400000003ffffff

def z1083 : W := mkw 0x90f7fc1017fad813 0xfcfffcf03ffffe3f

def z1084 : W := mkw 0x04c803f0030401b6 0xeef803f003fc03ff

def z1085 : W := mkw 0x1cfdebe6ab1cd1a4 0x7bfffffffe1ce1c0

def z1086 : W := mkw 0x083de966a8000000 0x7bbfff7ffc000000

def z1087 : W := mkw 0x10f7fc0003fad800 0x74fffcb0cffffc00

def z1088 : W := mkw 0x10e74c0003d09800 0x74ffcc0003fffc00

def z1089 : W := mkw 0x8002141954e32e5b 0xff467ffffde31fff

def z1090 : W := mkw 0x800000185401061b 0xfd467cf8fd831e3f

def z1091 : W := mkw 0x0818a3e6a8000000 0x7bfffffffc000000

def z1092 : W := mkw 0x1012b40003fad800 0x2438300003fffc00

def z1093 : W := mkw 0x10f7fc0000fad800 0x70fffc00007ffc00

def z1094 : W := mkw 0x04ef43f003d491b6 0xeefe43f003fc1fff

def z1095 : W := mkw 0x08c943e6a8000000 0x7bc7fffffc000000

def z1096 : W := mkw 0x02c140094301b768 0x5fc1c30f0383fff8

def z1097 : W := mkw 0x040a015003d401b6 0xeefe03f003fc03ff

def z1098 : W := mkw 0x14f7feb003fad932 0xfcfffcf003fffe3f

def z1099 : W := mkw 0x830803dff40527ff 0x8b0003fffc0003ff

def z1100 : W := mkw 0x06e746b4c7d09d3a 0x00464cb0cd801c38

def z1101 : W := mkw 0x8118b14b302f62c5 0xffffb3ff327fe3c7

def z1102 : W := mkw 0x8002141854e30e1b 0xffc67ff8ffe31fff

def z1103 : W := mkw 0x8010b009102b6241 0xffb9b34f327fe3c7

def z1104 : W := mkw 0x08fdebe6a8000000 0x1b47fffffc000000

def z1105 : W := mkw 0x8118b54b342f6ac5 0xffb9bf4f3e7fe3c7

def z1106 : W := mkw 0x0201428dc001b768 0x5f41c38fc183fff8

def z1107 : W := mkw 0x10f7fc0003fad800 0x7dfffc88c3fffc00

def z1108 : W := mkw 0x8118b14b302f62c5 0xffb9ff4ffe7fe3c7

def z1109 : W := mkw 0x8118b14b302f62c5 0x8fb9834f327fe3c7

def z1110 : W := mkw 0x08fdebe6ab000000 0x7fffffffff800000

def z1111 : W := mkw 0x10e7540003fad800 0x74ffc00003fffc00

def z1112 : W := mkw 0x02c142858300b160 0x5ec1c3870383fff8

def z1113 : W := mkw 0x8000100850230609 0xfd467cf8fde31e3f

def z1114 : W := mkw 0x00fca3e220000000 0x7bfffffffc000000

def z1115 : W := mkw 0x10f7fc0003fad800 0x14b9fc0003fffc00

def z1116 : W := mkw 0x91f7fc0233fad801 0x74fffc0033fffc00

def z1117 : W := mkw 0x04ee03f003d401b6 0xeeb8034003fc03ff

def z1118 : W := mkw 0x0010b000032ad000 0x74b9b00003fffc00

def z1119 : W := mkw 0x04ee07f007d409b6 0xeefe0ff00ffc03ff

def z1120 : W := mkw 0x00c1428483009120 0x5fc1c38fc383fff8

def z1121 : W := mkw 0x0819e946a8000000 0x7bfffffffc000000

def z1122 : W := mkw 0x953ebd7230fe4897 0xa03e3c70307c0007

def z1123 : W := mkw 0x0819ebe6a8000000 0x7b47fffffc000000

def z1124 : W := mkw 0x8002141854e30e1b 0x99467cf8fd831e3f

def z1125 : W := mkw 0x1c3ebd7228fe4896 0xa03e3c703c7c0007

def z1126 : W := mkw 0x042e017003d401b6 0xeebe037003fc03ff

def z1127 : W := mkw 0x08fdebe6a8000000 0x13ffffbffc000000

def z1128 : W := mkw 0x14ee0ff003d409b6 0xeefe0ff003fc03ff

def z1129 : W := mkw 0x00f7e80003d09000 0x74fffc0003fffc00

def z1130 : W := mkw 0x08d1ea86a8000000 0x7bc7fffffc000000

def z1131 : W := mkw 0x8118b14b302f62c5 0xa6b9b347327fe3c7

def z1132 : W := mkw 0x04ee03f003d401b6 0xaa7e03f001fc03ff

def z1133 : W := mkw 0x0cee0bf00bd401b6 0xeefe0ff00ffc03ff

def z1134 : W := mkw 0x02c1428dc301b768 0x5fc1ff8fff83fff8

def z1135 : W := mkw 0x04ef43f003d491b6 0xeeff83f003fce3ff

def z1136 : W := mkw 0x08f5eaa6a8000000 0x71fffcbffc000000

def z1137 : W := mkw 0x850803fb740527ff 0x8b0003fffc0003ff

def z1138 : W := mkw 0x04ee03f003d401b6 0x8eb803f003fc03ff

def z1139 : W := mkw 0x040a015003d401b6 0xa438004003fc03ff

def z1140 : W := mkw 0x16e74eb4c3d09d3a 0x00464cb0c1801c38

def z1141 : W := mkw 0x1cf7feb48bfad932 0x74fffcb0cffffc38

def z1142 : W := mkw 0x0efdebe7ab14b1e4 0x02b98307021ce1c0

def z1143 : W := mkw 0x1026140003fad800 0x243e000003fffc00

def z1144 : W := mkw 0x04ee03f483d401b6 0xeffe03ffc3fc03ff

def z1145 : W := mkw 0x8b0803eff80527ed 0x8b0003fffc0003ff

def z1146 : W := mkw 0x8118b14b302f62c5 0xabb9b34f327ce3c7

def z1147 : W := mkw 0x0000028480000000 0x7b467ffffc000000

def z1148 : W := mkw 0x04ee03f000d401b6 0xeafe03f0007c03ff

def z1149 : W := mkw 0x02c1428dc301b768 0x7ff9c38fc3fffff8

def z1150 : W := mkw 0x9111fc0b742bfe49 0x1101fc0ffc03fc00

def z1151 : W := mkw 0x10f5fc00002ad800 0x74fffc00027ffc00

def z1152 : W := mkw 0x10f7fc0003fad920 0x74fffc0003fffff8

def z1153 : W := mkw 0x0018b149002f62c4 0xffb9b34f027fe3c7

def z1154 : W := mkw 0x06ef43f483d491b6 0xeefe03f003fc03ff

def z1155 : W := mkw 0x8102141954eb6e5b 0x8400000001e3fe3f

def z1156 : W := mkw 0x0cee03f48bd401b6 0xeefe03f0cffc03ff

def z1157 : W := mkw 0x8102141954eb6e5b 0xfd467cf8fde3fe3f

def z1158 : W := mkw 0x10f7fc0003fad800 0xfcfffc4003fffe07

def z1159 : W := mkw 0x0201400dc001b648 0x5fc1c38fc383fff8

def z1160 : W := mkw 0x81081149102f62c5 0xffb9834f027fe3c7

def z1161 : W := mkw 0x04ee03f003d401b6 0xeefe4ff0cffc03ff

def z1162 : W := mkw 0x04ee03f003d401b6 0xffff83ff03fc03ff

def z1163 : W := mkw 0x10f6b40003fad800 0x74ffb00003fffc00

def z1164 : W := mkw 0x00ec03e0030401a4 0xeefe03f003fc03ff

def z1165 : W := mkw 0x8002141854e30e1b 0xa9467cf8fde01e3f

def z1166 : W := mkw 0x08fdebe6ab000120 0x7bfffffffe0001c0

def z1167 : W := mkw 0x08fdebe6a8040084 0xfbfffffffc7c0007

def z1168 : W := mkw 0x10f7fc0003fad800 0x247e7c0003fffc00

def z1169 : W := mkw 0x04ee03f003d401b6 0xfefe43f003ff1fff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z0,z1,z2,z4,z5,z8]),(0,[z9,z0,z1,z2,z4,z5,z10]),(0,[z0,z11,z2,z4,z5,z12,z6])],[(0,[z13,z14,z1,z2,z4,z5,z6]),(0,[z15,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z16,z17,z5,z6]),(0,[z0,z1,z18,z2,z4,z5,z6]),(0,[z0,z1,z19,z2,z4,z5,z6]),(0,[z20,z0,z1,z4,z5,z21,z6]),(0,[z22,z1,z23,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z24,z5,z6]),(1,[z9,z1,z2,z4,z5,z10]),(0,[z0,z2,z25,z4,z5,z6,z26]),(0,[z0,z1,z27,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z28]),(0,[z0,z1,z29,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z30,z5,z6])],[(0,[z0,z11,z1,z2,z4,z5,z6]),(0,[z31,z0,z1,z2,z4,z5,z6]),(0,[z1,z23,z2,z32,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z33]),(1,[z0,z34,z2,z4,z5,z6]),(0,[z7,z35,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z36,z5,z6])],[(0,[z0,z1,z2,z37,z4,z5,z6]),(0,[z0,z1,z2,z38,z4,z5,z6]),(0,[z39,z0,z1,z2,z4,z5,z6])],[(0,[z40,z1,z2,z41,z4,z5,z6]),(0,[z35,z0,z1,z2,z4,z5,z6]),(0,[z42,z0,z1,z2,z4,z5,z6]),(0,[z43,z0,z1,z2,z4,z5,z6]),(0,[z0,z44,z1,z2,z4,z5,z6])],[(0,[z0,z1,z41,z4,z17,z5,z6]),(0,[z45,z0,z1,z2,z4,z5,z6]),(0,[z46,z0,z1,z2,z4,z5,z6]),(0,[z47,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z9,z0,z1,z2,z4,z5,z48]),(0,[z0,z1,z2,z4,z5,z49,z6]),(0,[z0,z1,z2,z4,z5,z21,z6]),(0,[z0,z50,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z51,z5,z6])],[(0,[z52,z0,z1,z4,z5,z6,z53]),(0,[z0,z1,z2,z4,z5,z6,z54]),(0,[z55,z0,z1,z2,z4,z5,z6]),(0,[z56,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z57]),(0,[z58,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z59,z5,z6]),(0,[z60,z0,z1,z2,z4,z5,z6])],[(0,[z61,z0,z1,z2,z4,z5,z6]),(0,[z62,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z63])],[(0,[z64,z0,z1,z2,z16,z5,z6]),(0,[z65,z0,z1,z2,z4,z5,z6]),(0,[z0,z66,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z67])],[(0,[z68,z0,z1,z69,z2,z4,z5]),(0,[z70,z0,z1,z2,z4,z5,z6]),(0,[z40,z71,z1,z2,z4,z5,z6]),(1,[z7,z1,z2,z4,z6,z53]),(0,[z0,z1,z2,z4,z5,z10,z72]),(0,[z73,z0,z1,z2,z4,z5,z6]),(0,[z0,z74,z2,z4,z5,z12,z6])],[(0,[z13,z0,z1,z75,z4,z5,z6]),(0,[z76,z0,z11,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z77,z5,z6]),(1,[z22,z1,z2,z4,z5,z6]),(1,[z78,z0,z1,z2,z5,z6])],[(1,[z14,z79,z2,z4,z5,z6]),(0,[z0,z1,z2,z80,z4,z5,z6]),(0,[z81,z0,z1,z2,z82,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z83,z6]),(0,[z0,z1,z84,z2,z4,z5,z6]),(0,[z85,z0,z1,z2,z4,z5,z6]),(0,[z0,z74,z1,z2,z4,z5,z6]),(0,[z86,z87,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z88,z89,z5,z6])],[(0,[z0,z90,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z91,z5,z6]),(1,[z0,z92,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z93]),(0,[z94,z0,z1,z2,z4,z51,z5])],[(0,[z0,z95,z1,z2,z4,z5,z6]),(0,[z96,z0,z2,z25,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z97])],[(0,[z98,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z36,z5,z6,z99]),(0,[z100,z0,z1,z101,z4,z5,z6]),(0,[z0,z1,z102,z2,z4,z5,z6]),(0,[z0,z1,z2,z88,z17,z5,z6]),(0,[z103,z0,z1,z2,z4,z5,z6]),(0,[z104,z0,z1,z2,z4,z5,z6])],[(0,[z96,z0,z1,z105,z4,z5,z6]),(0,[z0,z1,z2,z106,z4,z5,z6]),(0,[z87,z0,z1,z2,z5,z6,z107])],[(0,[z0,z1,z2,z2,z4,z5,z6]),(0,[z108,z0,z1,z2,z4,z5,z6]),(0,[z71,z1,z2,z4,z5,z10,z6]),(0,[z109,z0,z1,z2,z4,z5,z6]),(0,[z0,z110,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z111,z6])],[(0,[z0,z112,z1,z2,z4,z5,z6]),(0,[z113,z0,z1,z2,z4,z5,z6]),(0,[z114,z0,z1,z2,z4,z5,z6]),(0,[z115,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z116,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z117,z6]),(0,[z118,z0,z1,z2,z4,z5,z6]),(0,[z52,z0,z1,z2,z4,z5,z6]),(0,[z0,z119,z1,z2,z4,z5,z6]),(0,[z86,z0,z1,z2,z5,z120,z6])]],
   [[(0,[z0,z1,z2,z121,z4,z5,z6]),(0,[z0,z1,z2,z122,z88,z5,z6]),(0,[z0,z1,z2,z4,z123,z5,z6])],[(0,[z124,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z125]),(0,[z126,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z127]),(0,[z94,z0,z1,z2,z4,z6,z72])],[(0,[z0,z1,z2,z4,z6,z72,z53]),(0,[z0,z128,z1,z2,z4,z5,z6]),(0,[z40,z0,z1,z2,z4,z129,z6]),(0,[z130,z0,z1,z2,z5,z6,z48]),(1,[z0,z1,z2,z131,z5,z6]),(0,[z132,z0,z1,z2,z4,z5,z6]),(0,[z133,z0,z1,z4,z5,z6,z72])],[(0,[z0,z134,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z135]),(0,[z0,z1,z2,z4,z136,z5,z6]),(0,[z0,z137,z1,z138,z4,z5,z6]),(0,[z0,z139,z1,z2,z4,z5,z6])],[(0,[z0,z1,z140,z69,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z141]),(1,[z0,z1,z142,z4,z5,z6]),(1,[z0,z2,z143,z4,z5,z6]),(0,[z144,z0,z1,z2,z4,z5,z6])],[(0,[z145,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z129,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z146]),(1,[z0,z1,z2,z147,z5,z6])],[(0,[z148,z0,z1,z2,z4,z149,z6]),(0,[z0,z1,z2,z150,z4,z5,z6])]],
   [[(0,[z0,z79,z2,z25,z4,z5,z6]),(0,[z151,z0,z1,z2,z4,z5,z6]),(0,[z20,z0,z1,z152,z4,z5,z6]),(0,[z0,z1,z152,z2,z4,z153,z6])],[(0,[z0,z1,z2,z16,z36,z5,z6]),(0,[z35,z0,z1,z2,z4,z154,z6]),(0,[z0,z1,z155,z2,z4,z5,z6]),(0,[z0,z74,z1,z2,z4,z5,z12]),(1,[z81,z0,z1,z17,z5,z6])],[(0,[z0,z156,z1,z2,z4,z5,z6]),(0,[z0,z1,z88,z4,z157,z5,z6])],[(0,[z0,z1,z2,z158,z4,z5,z6]),(0,[z159,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z160,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z161]),(0,[z0,z1,z105,z23,z4,z5,z6]),(0,[z0,z1,z162,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z163]),(1,[z0,z1,z152,z4,z153,z6]),(0,[z0,z164,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z165,z5,z6]),(0,[z1,z2,z41,z4,z5,z10,z6]),(0,[z0,z166,z1,z2,z4,z5,z6]),(0,[z0,z1,z167,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z168,z5,z6])],[(1,[z98,z0,z1,z2,z5,z6]),(1,[z0,z1,z2,z169,z5,z6]),(0,[z0,z1,z170,z2,z4,z5,z6]),(0,[z1,z2,z4,z154,z5,z10,z6]),(0,[z0,z1,z2,z171,z154,z5,z6]),(0,[z40,z0,z74,z1,z2,z4,z5]),(0,[z0,z1,z2,z25,z4,z5,z6]),(0,[z0,z1,z172,z2,z4,z5,z6]),(0,[z0,z173,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z174,z5,z6]),(0,[z175,z0,z1,z2,z4,z5,z6])],[(0,[z176,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z177,z4,z5,z6]),(0,[z178,z0,z1,z2,z4,z5,z6]),(0,[z100,z0,z74,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z6,z179]),(0,[z148,z0,z2,z4,z5,z6,z26]),(0,[z0,z1,z102,z4,z153,z5,z6]),(0,[z180,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z72,z48]),(0,[z96,z0,z1,z2,z4,z5,z6]),(0,[z0,z181,z1,z105,z4,z5,z6])],[(0,[z0,z1,z2,z122,z37,z5,z6]),(0,[z0,z1,z2,z4,z182,z5,z6]),(1,[z0,z1,z2,z183,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z184]),(0,[z0,z1,z2,z4,z153,z5,z6]),(0,[z0,z1,z2,z4,z185,z5,z6])],[(0,[z0,z11,z1,z2,z82,z5,z6]),(0,[z186,z0,z1,z2,z4,z5,z6])],[(1,[z0,z1,z2,z187,z5,z6]),(1,[z188,z1,z2,z4,z5,z6])],[(0,[z0,z2,z4,z5,z189,z6,z72])],[(0,[z0,z1,z2,z190,z4,z5,z6])],[(0,[z191,z0,z1,z2,z4,z5,z6]),(0,[z192,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z193,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z194]),(0,[z195,z0,z1,z4,z5,z6,z28]),(0,[z0,z1,z2,z4,z5,z6,z196])]],
   [[(0,[z0,z1,z197,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z8,z6]),(0,[z0,z1,z2,z4,z5,z6,z198]),(0,[z0,z1,z2,z122,z5,z6,z99]),(1,[z0,z1,z2,z4,z5,z199]),(0,[z86,z0,z1,z2,z4,z5,z6])],[(0,[z200,z0,z1,z2,z4,z5,z6]),(0,[z201,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z202]),(0,[z0,z203,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z204,z5,z6]),(0,[z0,z1,z2,z131,z4,z5,z6]),(1,[z0,z164,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z205,z72]),(0,[z206,z0,z1,z2,z4,z5,z6])],[(0,[z0,z181,z79,z2,z4,z5,z6]),(0,[z207,z0,z1,z2,z4,z5,z6]),(0,[z40,z0,z1,z2,z4,z5,z10])],[(0,[z0,z208,z1,z2,z4,z5,z6]),(0,[z209,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z88,z36,z5,z6]),(0,[z210,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z211]),(0,[z0,z1,z2,z4,z212,z5,z6]),(1,[z0,z1,z2,z5,z213,z6])],[(0,[z0,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z214,z4,z5,z6]),(0,[z0,z215,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z216,z6]),(0,[z100,z0,z2,z4,z5,z6,z217]),(0,[z0,z1,z2,z4,z218,z5,z6])],[(0,[z35,z1,z2,z41,z4,z5,z6]),(0,[z0,z1,z2,z4,z219,z5,z6]),(0,[z64,z0,z1,z220,z4,z5,z6]),(1,[z0,z1,z2,z221,z5,z6]),(0,[z222,z0,z1,z2,z4,z5,z6]),(0,[z223,z0,z1,z2,z4,z5,z6])],[(0,[z0,z34,z1,z2,z4,z5,z6]),(0,[z224,z0,z181,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z225])],[(0,[z0,z1,z2,z4,z5,z226,z6]),(0,[z9,z0,z74,z1,z2,z4,z5]),(0,[z0,z11,z1,z2,z122,z5,z6]),(0,[z0,z137,z2,z4,z149,z5,z6]),(0,[z0,z1,z227,z2,z4,z5,z6]),(0,[z0,z1,z228,z2,z4,z5,z6])]],
   [[(0,[z13,z0,z1,z2,z3,z5,z6]),(0,[z100,z14,z0,z2,z4,z5,z6]),(0,[z229,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z230,z2,z4,z5,z6]),(0,[z0,z231,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z232,z4,z5,z6]),(1,[z96,z0,z25,z4,z5,z6]),(0,[z233,z0,z1,z2,z4,z5,z6]),(0,[z0,z234,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z72])],[(0,[z0,z1,z2,z4,z5,z6,z235]),(0,[z0,z236,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z237,z6]),(0,[z0,z1,z2,z4,z238,z5,z6])],[(0,[z40,z0,z1,z2,z4,z5,z48]),(0,[z96,z0,z1,z25,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z12,z6]),(0,[z239,z0,z1,z2,z4,z5,z6]),(0,[z240,z0,z1,z2,z4,z5,z6]),(0,[z0,z241,z1,z2,z4,z5,z6]),(1,[z86,z0,z1,z2,z6,z99]),(0,[z133,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z140,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z5,z242]),(0,[z0,z243,z1,z2,z4,z5,z6]),(0,[z0,z181,z2,z4,z5,z12,z6]),(0,[z0,z11,z1,z2,z36,z5,z6]),(0,[z244,z0,z1,z2,z4,z5,z6])],[(0,[z64,z0,z1,z2,z4,z5,z6]),(0,[z64,z76,z1,z2,z4,z5,z6]),(0,[z245,z0,z1,z2,z4,z5,z6]),(0,[z246,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z247,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z248,z6]),(0,[z86,z0,z1,z2,z5,z6,z99])],[(0,[z0,z1,z1,z2,z4,z5,z6]),(0,[z249,z0,z1,z2,z4,z5,z6]),(0,[z250,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z23,z2,z147,z5,z6]),(0,[z223,z0,z1,z2,z4,z5,z72])],[(0,[z13,z0,z79,z2,z4,z5,z6]),(0,[z0,z181,z1,z2,z4,z5,z6]),(0,[z251,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z252,z5,z6]),(0,[z0,z1,z2,z4,z149,z5,z253]),(0,[z0,z254,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z255]),(0,[z0,z1,z2,z4,z256,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z257]),(1,[z0,z1,z2,z88,z89,z6])],[(0,[z0,z1,z2,z4,z5,z6,z258]),(1,[z259,z0,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z260,z2,z4,z5,z6]),(0,[z0,z1,z2,z261,z4,z5,z6]),(0,[z262,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z263])],[(0,[z0,z1,z2,z264,z4,z5,z6]),(0,[z100,z0,z1,z2,z4,z5,z217]),(0,[z0,z1,z2,z4,z5,z6,z265]),(0,[z0,z1,z2,z4,z266,z5,z6])],[(0,[z64,z0,z1,z2,z37,z5,z6]),(0,[z0,z1,z2,z4,z267,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z268]),(0,[z81,z0,z1,z2,z17,z5,z6]),(1,[z269,z1,z2,z4,z5,z6]),(0,[z195,z0,z1,z2,z4,z5,z6])],[(0,[z0,z2,z4,z5,z6,z270,z48]),(0,[z0,z1,z2,z4,z147,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z271])],[(0,[z201,z0,z2,z4,z5,z6,z48]),(0,[z0,z2,z4,z149,z5,z6,z26]),(0,[z272,z0,z1,z2,z4,z5,z6]),(0,[z20,z0,z1,z2,z273,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z274])],[(0,[z0,z1,z142,z2,z4,z5,z6]),(0,[z40,z0,z1,z2,z4,z275,z6]),(0,[z276,z0,z1,z2,z4,z5,z6]),(0,[z277,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z278,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z279])],[(0,[z13,z0,z2,z4,z5,z12,z6]),(0,[z0,z280,z1,z2,z4,z5,z6]),(1,[z71,z1,z281,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z10,z6]),(0,[z0,z2,z4,z36,z5,z12,z6]),(1,[z0,z1,z23,z4,z5,z21]),(0,[z87,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z282,z5,z6]),(0,[z64,z0,z1,z2,z5,z6,z99]),(0,[z0,z105,z2,z25,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z283]),(0,[z0,z1,z2,z284,z4,z5,z6])],[(0,[z0,z1,z2,z4,z285,z5,z6]),(0,[z0,z1,z41,z25,z4,z5,z6]),(0,[z0,z1,z2,z286,z4,z5,z6])],[(0,[z13,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z287,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z53]),(0,[z288,z0,z1,z2,z4,z5,z6]),(0,[z289,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z290,z6]),(0,[z0,z1,z2,z4,z291,z5,z6]),(0,[z292,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z169,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z293]),(0,[z0,z294,z102,z2,z4,z5,z6]),(0,[z0,z1,z23,z2,z187,z5,z6])],[(1,[z0,z1,z2,z171,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z295]),(0,[z87,z0,z1,z2,z4,z5,z120])],[(0,[z229,z0,z1,z4,z153,z5,z6]),(0,[z0,z1,z2,z296,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z297]),(0,[z0,z298,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z299,z4,z5,z6])],[(0,[z300,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z301,z4,z5,z6]),(0,[z302,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z303,z5,z6]),(0,[z0,z181,z1,z25,z4,z5,z6]),(0,[z0,z1,z2,z4,z183,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z304]),(0,[z0,z1,z2,z305,z4,z5,z6])]],
   [[(0,[z223,z0,z1,z2,z4,z154,z6]),(0,[z0,z1,z2,z4,z5,z6,z48]),(0,[z0,z1,z2,z4,z5,z306,z6]),(0,[z307,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z308,z2,z4,z5,z6]),(0,[z309,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z220,z4,z5,z6]),(0,[z0,z1,z2,z310,z4,z5,z6])],[(0,[z311,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z4,z5,z312,z6]),(0,[z64,z0,z313,z2,z4,z5,z6]),(1,[z40,z1,z2,z4,z5,z48]),(0,[z0,z1,z2,z4,z314,z5,z6])],[(0,[z0,z1,z313,z2,z4,z5,z6]),(0,[z0,z2,z122,z4,z36,z5,z6]),(0,[z0,z1,z2,z315,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z21,z72]),(0,[z0,z1,z2,z4,z51,z5,z72]),(0,[z0,z316,z1,z2,z4,z5,z6])],[(0,[z76,z1,z2,z37,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z317,z6]),(0,[z318,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z152,z2,z4,z6,z283])],[(1,[z13,z69,z2,z4,z5,z6]),(0,[z0,z1,z2,z82,z16,z5,z6]),(0,[z0,z1,z319,z2,z4,z5,z6])],[(0,[z0,z1,z2,z320,z4,z5,z6]),(0,[z0,z1,z2,z321,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z107])],[(0,[z0,z11,z69,z2,z4,z5,z6]),(1,[z0,z1,z2,z322,z5,z6]),(0,[z195,z0,z1,z4,z153,z5,z6]),(0,[z195,z0,z1,z2,z4,z5,z28]),(0,[z0,z1,z4,z5,z111,z6,z72])]],
   [[(0,[z323,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z198,z53]),(0,[z0,z1,z2,z324,z4,z5,z6]),(0,[z0,z1,z2,z325,z4,z5,z6]),(1,[z0,z11,z2,z122,z5,z6]),(0,[z0,z1,z2,z4,z5,z213,z6])],[(0,[z71,z0,z1,z4,z153,z5,z6]),(0,[z7,z0,z1,z2,z4,z6,z53]),(0,[z0,z1,z2,z4,z326,z5,z6])],[(1,[z0,z1,z278,z4,z5,z6]),(0,[z71,z1,z2,z4,z5,z6,z53]),(1,[z43,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z221,z5,z6]),(0,[z327,z0,z1,z2,z4,z5,z6])],[(0,[z0,z328,z1,z2,z4,z5,z6]),(0,[z0,z1,z105,z281,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z329]),(0,[z0,z1,z2,z4,z5,z330,z6]),(0,[z0,z74,z1,z2,z4,z5,z72]),(0,[z0,z1,z2,z4,z5,z6,z331]),(0,[z0,z1,z2,z88,z4,z89,z6])],[(0,[z223,z0,z1,z2,z4,z51,z6])],[(0,[z40,z9,z1,z2,z4,z5,z6]),(0,[z224,z0,z11,z2,z4,z5,z6]),(0,[z0,z1,z2,z332,z4,z5,z6]),(0,[z20,z0,z333,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z334,z5,z6]),(0,[z94,z0,z1,z2,z4,z5,z28])],[(0,[z0,z11,z1,z2,z17,z5,z6]),(0,[z86,z0,z1,z2,z4,z6,z99])],[(0,[z335,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z336,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z337,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z270]),(0,[z0,z1,z338,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z37,z17,z5,z6]),(0,[z0,z1,z339,z2,z4,z5,z6]),(0,[z340,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z341,z5,z6]),(0,[z0,z1,z342,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z343])],[(0,[z0,z1,z102,z41,z4,z5,z6]),(0,[z64,z1,z2,z4,z16,z5,z6]),(0,[z344,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z345]),(0,[z0,z1,z2,z4,z346,z5,z6]),(0,[z0,z1,z2,z4,z5,z347,z6]),(0,[z0,z1,z2,z4,z5,z6,z348]),(0,[z0,z1,z2,z349,z4,z5,z6])],[(0,[z350,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z41,z4,z5,z6]),(0,[z0,z1,z2,z351,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z352,z6]),(0,[z353,z0,z1,z2,z4,z5,z6]),(0,[z223,z94,z0,z1,z2,z4,z5])],[(1,[z0,z1,z2,z4,z5,z6]),(0,[z13,z1,z69,z2,z4,z5,z6]),(0,[z354,z0,z1,z2,z4,z5,z6]),(0,[z224,z0,z2,z4,z36,z5,z6]),(1,[z0,z1,z4,z5,z111,z6])],[(0,[z0,z1,z2,z4,z355,z5,z6]),(0,[z356,z0,z1,z2,z4,z5,z6]),(1,[z0,z137,z2,z4,z149,z6]),(0,[z0,z1,z2,z4,z357,z5,z6]),(0,[z0,z1,z2,z4,z157,z5,z6])],[(0,[z0,z1,z2,z187,z4,z5,z6])],[(0,[z0,z69,z2,z4,z36,z5,z6]),(0,[z229,z1,z2,z41,z4,z5,z6]),(0,[z0,z1,z2,z358,z4,z5,z6]),(0,[z0,z1,z2,z4,z359,z5,z6]),(0,[z40,z1,z2,z4,z154,z5,z6]),(0,[z100,z0,z181,z2,z4,z5,z6]),(0,[z360,z0,z1,z2,z4,z5,z6]),(0,[z86,z0,z1,z2,z88,z5,z6]),(0,[z0,z1,z2,z4,z361,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z6,z362]),(0,[z0,z1,z2,z4,z5,z6,z363]),(0,[z0,z1,z2,z4,z364,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z365])],[(0,[z14,z0,z79,z2,z4,z5,z6]),(0,[z229,z0,z366,z2,z4,z5,z6]),(0,[z1,z2,z41,z4,z5,z6,z53]),(0,[z367,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z247,z5,z6])],[(0,[z0,z1,z2,z4,z368,z5,z6]),(0,[z0,z1,z2,z369,z4,z5,z6]),(0,[z76,z0,z1,z2,z5,z120,z6]),(0,[z0,z1,z370,z2,z4,z5,z6])],[(0,[z371,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z154,z5,z6,z53]),(0,[z0,z1,z2,z4,z372,z5,z6]),(0,[z0,z373,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z374]),(0,[z0,z1,z2,z82,z5,z120,z6]),(0,[z0,z1,z2,z375,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z376])],[(0,[z0,z1,z2,z4,z5,z377,z6]),(0,[z378,z0,z1,z2,z4,z5,z6]),(0,[z87,z0,z1,z2,z4,z5,z107])],[(0,[z229,z71,z1,z2,z4,z5,z6]),(0,[z0,z1,z102,z2,z17,z5,z6]),(0,[z0,z1,z2,z89,z5,z120,z6])],[(0,[z379,z0,z1,z2,z4,z5,z6]),(0,[z87,z0,z1,z2,z82,z5,z6])]],
   [[(0,[z0,z1,z25,z4,z153,z5,z6]),(0,[z0,z380,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z381,z5,z6]),(0,[z0,z1,z2,z4,z5,z120,z6])],[(0,[z382,z0,z1,z2,z4,z5,z6]),(0,[z383,z0,z1,z2,z4,z5,z6]),(0,[z384,z0,z1,z2,z4,z5,z6])],[(0,[z14,z0,z2,z4,z5,z12,z6]),(1,[z0,z294,z2,z4,z5,z6]),(0,[z20,z195,z0,z1,z4,z5,z6])],[(0,[z64,z0,z1,z2,z88,z5,z6]),(0,[z0,z1,z152,z2,z4,z5,z6])],[(0,[z0,z137,z2,z25,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z385]),(0,[z0,z1,z386,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z387,z5,z6]),(0,[z0,z1,z2,z5,z213,z6,z72])],[(0,[z14,z0,z1,z2,z4,z5,z6]),(0,[z388,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z389,z5,z6]),(0,[z390,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z391,z5,z6]),(0,[z0,z1,z2,z4,z392,z5,z6]),(0,[z0,z1,z2,z393,z4,z5,z6]),(0,[z0,z1,z2,z17,z5,z120,z6]),(0,[z0,z294,z1,z2,z4,z5,z6]),(0,[z0,z394,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z395]),(0,[z20,z229,z0,z1,z4,z5,z6]),(0,[z9,z1,z2,z4,z5,z10,z6]),(0,[z148,z0,z137,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z396,z5,z6]),(0,[z0,z1,z23,z4,z5,z21,z6]),(0,[z0,z1,z397,z2,z4,z5,z6])],[(0,[z398,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z399,z5,z6])]],
   [[(0,[z20,z0,z1,z2,z4,z153,z6])],[(0,[z0,z1,z400,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z401])],[(1,[z0,z313,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z402]),(0,[z0,z1,z2,z4,z5,z6,z403]),(0,[z100,z0,z2,z4,z149,z5,z6]),(0,[z87,z0,z1,z2,z404,z5,z6])],[(0,[z405,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z406,z2,z4,z5,z6]),(0,[z0,z1,z407,z2,z4,z5,z6]),(1,[z201,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z408,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z409]),(0,[z87,z0,z1,z2,z122,z5,z6]),(0,[z410,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z411,z4,z5,z6])],[(0,[z13,z0,z1,z2,z412,z5,z6]),(0,[z0,z1,z2,z4,z322,z5,z6]),(0,[z0,z137,z1,z2,z4,z6,z26]),(0,[z0,z1,z2,z4,z5,z6,z413]),(0,[z0,z1,z2,z4,z5,z6,z414]),(0,[z0,z139,z2,z404,z4,z5,z6])],[(0,[z0,z1,z415,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z416,z6]),(0,[z0,z2,z4,z5,z12,z6,z217]),(0,[z0,z1,z2,z4,z5,z6,z417])],[(0,[z0,z1,z102,z2,z82,z5,z6]),(0,[z0,z1,z2,z4,z418,z5,z6])],[(1,[z0,z1,z4,z5,z6,z198]),(0,[z0,z1,z2,z419,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z37,z36,z5,z6]),(0,[z420,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z421]),(0,[z422,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z423]),(0,[z0,z424,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z425]),(0,[z87,z76,z0,z1,z2,z5,z6]),(0,[z0,z426,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z427,z5,z6])],[(0,[z13,z0,z1,z278,z4,z5,z6]),(0,[z428,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z429]),(0,[z76,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z19,z4,z5,z6]),(0,[z0,z1,z102,z82,z4,z5,z6]),(0,[z0,z1,z23,z2,z4,z5,z6])],[(0,[z64,z0,z11,z1,z2,z5,z6])],[(0,[z430,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z431,z6]),(0,[z0,z1,z2,z4,z5,z6,z253]),(0,[z0,z1,z2,z82,z4,z5,z6]),(1,[z0,z1,z2,z4,z5,z432]),(0,[z0,z1,z2,z404,z5,z120,z6])],[(0,[z229,z0,z1,z41,z4,z5,z6]),(1,[z0,z2,z4,z5,z6,z270]),(0,[z224,z0,z2,z25,z4,z5,z6]),(0,[z78,z0,z1,z2,z4,z5,z6])],[(0,[z71,z0,z1,z2,z4,z5,z6]),(0,[z7,z40,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z433,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z434]),(0,[z435,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z436])]],
   [[(1,[z64,z1,z2,z16,z5,z6]),(1,[z130,z0,z1,z2,z5,z6]),(0,[z0,z1,z437,z2,z4,z5,z6]),(1,[z0,z1,z102,z82,z5,z6]),(0,[z0,z1,z152,z4,z153,z5,z6])],[(0,[z0,z1,z2,z4,z438,z5,z6]),(0,[z0,z1,z2,z4,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z439,z6])],[(0,[z0,z1,z2,z32,z4,z5,z6])],[(0,[z440,z0,z1,z2,z4,z5,z6]),(0,[z0,z2,z25,z122,z4,z5,z6]),(0,[z0,z1,z25,z4,z5,z6,z28]),(0,[z0,z137,z1,z2,z4,z5,z6]),(1,[z0,z1,z167,z4,z5,z6]),(1,[z0,z74,z2,z4,z5,z12]),(0,[z94,z0,z1,z2,z4,z5,z6])],[(0,[z7,z1,z2,z4,z5,z6,z53]),(0,[z0,z1,z2,z4,z5,z6,z441]),(0,[z0,z1,z333,z2,z4,z5,z6])],[(0,[z259,z0,z2,z4,z5,z6,z72])],[(0,[z0,z1,z2,z442,z4,z5,z6]),(0,[z443,z0,z1,z2,z4,z5,z6]),(0,[z100,z0,z11,z2,z4,z5,z6]),(0,[z0,z1,z2,z444,z4,z5,z6])],[(0,[z0,z1,z2,z4,z445,z5,z6]),(0,[z0,z1,z2,z4,z5,z446,z6])]],
   [[(0,[z1,z2,z37,z4,z16,z5,z6]),(0,[z7,z0,z1,z2,z4,z5,z242]),(0,[z148,z0,z1,z2,z183,z5,z6]),(0,[z269,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z69,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z447]),(0,[z0,z1,z2,z82,z5,z6,z99]),(0,[z0,z1,z2,z4,z5,z189,z6])],[(0,[z0,z181,z69,z2,z4,z5,z6]),(0,[z71,z0,z1,z41,z4,z5,z6]),(0,[z448,z0,z1,z2,z4,z5,z6]),(0,[z449,z0,z1,z2,z4,z5,z6]),(0,[z450,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z451]),(0,[z259,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z82,z4,z17,z5,z6]),(0,[z452,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z89,z5,z6,z99]),(1,[z0,z1,z2,z4,z51,z72])],[(0,[z453,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z23,z25,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z454,z6])],[(1,[z0,z1,z455,z2,z4,z5]),(1,[z0,z366,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z154,z6,z72]),(0,[z100,z0,z2,z4,z36,z5,z6]),(0,[z0,z102,z2,z143,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z456]),(0,[z0,z1,z2,z4,z5,z6,z99]),(0,[z0,z457,z1,z2,z4,z5,z6])],[(1,[z0,z1,z2,z412,z5,z6]),(0,[z76,z0,z1,z2,z16,z5,z6]),(0,[z35,z1,z2,z4,z154,z5,z6]),(0,[z130,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z458,z4,z5,z6]),(0,[z20,z459,z1,z2,z4,z5,z6]),(0,[z0,z1,z460,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z51,z6,z72])],[(0,[z229,z0,z1,z2,z264,z5,z6]),(0,[z461,z0,z1,z2,z4,z5,z6]),(1,[z52,z0,z1,z4,z5,z6]),(0,[z0,z1,z2,z154,z5,z6,z161]),(0,[z0,z1,z2,z4,z5,z462,z6]),(0,[z0,z1,z4,z153,z5,z6,z283])]],
   [[(0,[z463,z0,z1,z2,z4,z5,z6]),(0,[z464,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z23,z2,z4,z5,z28]),(0,[z0,z1,z2,z4,z5,z6,z465])],[(0,[z64,z0,z34,z2,z4,z5,z6]),(0,[z466,z0,z1,z2,z4,z5,z6]),(0,[z467,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z468,z5,z6]),(0,[z469,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z470,z4,z5,z6]),(0,[z20,z0,z1,z4,z17,z5,z6]),(0,[z0,z1,z2,z17,z5,z6,z99]),(1,[z0,z1,z2,z273,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z471]),(0,[z0,z1,z4,z153,z5,z21,z6])],[(0,[z0,z1,z105,z4,z5,z6,z28]),(0,[z0,z1,z2,z4,z5,z6,z26]),(0,[z0,z1,z472,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z16,z5,z6]),(0,[z0,z1,z473,z2,z4,z5,z6]),(0,[z0,z181,z2,z4,z5,z6,z26]),(0,[z100,z0,z1,z2,z4,z5,z12]),(0,[z474,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z404,z5,z120])],[(0,[z224,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z101,z4,z5,z6]),(0,[z0,z1,z4,z17,z153,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z475])],[(0,[z13,z0,z69,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z476,z5,z6]),(0,[z0,z1,z2,z4,z477,z5,z6]),(0,[z0,z1,z478,z2,z4,z5,z6]),(1,[z0,z1,z2,z325,z5,z6]),(0,[z479,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z404,z4,z5,z6])],[(0,[z87,z0,z1,z2,z89,z5,z6])]],
   [[(1,[z0,z1,z220,z4,z5,z6]),(0,[z0,z1,z2,z4,z480,z5,z6]),(0,[z0,z1,z481,z2,z4,z5,z6]),(0,[z482,z0,z1,z2,z4,z5,z6])],[(0,[z0,z2,z25,z4,z5,z12,z6]),(0,[z0,z1,z105,z2,z322,z5,z6]),(0,[z0,z1,z2,z4,z5,z483,z6])],[(0,[z0,z1,z2,z4,z484,z5,z6]),(1,[z68,z0,z1,z2,z4,z5]),(0,[z485,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z486,z6]),(0,[z87,z0,z1,z2,z17,z5,z6]),(0,[z487,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z488])],[(0,[z0,z1,z2,z489,z4,z5,z6]),(0,[z94,z0,z1,z2,z4,z5,z10]),(0,[z0,z1,z2,z4,z5,z6,z217]),(0,[z0,z1,z2,z4,z5,z6,z490]),(0,[z0,z1,z2,z404,z4,z5,z120])],[(0,[z0,z1,z2,z4,z5,z491,z6])],[(0,[z0,z1,z2,z492,z4,z5,z6]),(0,[z0,z1,z2,z4,z493,z5,z6]),(0,[z494,z0,z1,z2,z4,z5,z6])],[(0,[z495,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z496,z2,z4,z5,z6]),(0,[z35,z0,z1,z2,z4,z6,z53])],[(0,[z0,z1,z497,z2,z4,z5,z6]),(0,[z0,z1,z281,z4,z17,z5,z6]),(1,[z0,z1,z2,z4,z129,z6]),(0,[z0,z11,z2,z122,z4,z5,z6]),(0,[z0,z1,z2,z498,z4,z5,z6]),(0,[z0,z1,z499,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z500,z2,z4,z5,z6]),(0,[z0,z1,z2,z501,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z502])],[(0,[z503,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z101,z4,z5,z6]),(0,[z20,z269,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z432,z6]),(0,[z0,z1,z2,z4,z5,z6,z504]),(1,[z0,z2,z4,z427,z5,z6]),(1,[z1,z2,z4,z5,z6,z205])],[(0,[z0,z1,z2,z4,z5,z5,z6]),(0,[z0,z505,z1,z2,z4,z5,z6]),(0,[z0,z137,z1,z19,z4,z5,z6]),(0,[z506,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z507,z2,z4,z5,z6]),(0,[z94,z0,z1,z2,z4,z5,z48]),(0,[z0,z1,z2,z4,z5,z508,z6])],[(0,[z0,z1,z2,z4,z5,z6,z509]),(0,[z0,z1,z455,z2,z4,z5,z6]),(0,[z510,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z511,z5,z6]),(0,[z512,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z513,z2,z4,z5,z6]),(0,[z20,z0,z1,z2,z4,z6,z283]),(0,[z0,z164,z23,z2,z4,z5,z6])],[(0,[z79,z1,z69,z2,z4,z5,z6]),(1,[z76,z1,z2,z37,z5,z6]),(1,[z87,z0,z1,z2,z5,z107])],[(0,[z0,z1,z105,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z514,z5,z6])],[(0,[z0,z1,z2,z4,z5,z515,z6]),(0,[z0,z181,z105,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z516,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z517,z5,z6]),(0,[z0,z1,z2,z518,z4,z5,z6]),(0,[z0,z1,z2,z4,z519,z5,z6]),(0,[z195,z0,z1,z2,z4,z5,z21])],[(0,[z64,z0,z1,z142,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z520]),(0,[z0,z1,z521,z2,z4,z5,z6])],[(0,[z522,z0,z1,z2,z4,z5,z6]),(0,[z100,z0,z1,z167,z4,z5,z6]),(0,[z0,z1,z2,z523,z4,z5,z6]),(0,[z22,z0,z1,z2,z4,z5,z6])],[(1,[z0,z333,z2,z4,z5,z6])],[(0,[z0,z11,z79,z2,z4,z5,z6]),(0,[z524,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z525,z5,z6]),(0,[z0,z1,z2,z526,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z527]),(1,[z0,z1,z4,z157,z5,z6])],[(0,[z0,z1,z2,z528,z4,z5,z6]),(0,[z0,z1,z529,z2,z4,z5,z6]),(0,[z530,z0,z1,z2,z4,z5,z6]),(0,[z531,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z532,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z533,z6])],[(0,[z534,z0,z1,z2,z4,z5,z6]),(0,[z535,z0,z1,z2,z4,z5,z6]),(0,[z536,z0,z1,z2,z4,z5,z6]),(0,[z0,z537,z1,z2,z4,z5,z6]),(0,[z538,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z539,z4,z5,z6]),(0,[z540,z0,z1,z2,z4,z5,z6]),(0,[z81,z0,z1,z4,z17,z5,z6]),(0,[z0,z92,z1,z2,z4,z5,z6])],[(0,[z100,z0,z2,z25,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z541]),(0,[z0,z1,z542,z2,z4,z5,z6]),(0,[z543,z0,z1,z2,z4,z5,z6]),(0,[z195,z0,z1,z23,z4,z5,z6]),(0,[z0,z1,z2,z544,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z545])]],
   [[(0,[z0,z1,z455,z69,z2,z4,z5]),(0,[z546,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z174,z4,z5,z6]),(0,[z0,z1,z2,z88,z4,z5,z6]),(1,[z0,z1,z116,z4,z5,z6]),(1,[z0,z2,z4,z5,z189,z6])],[(0,[z7,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z5,z253]),(0,[z0,z1,z2,z4,z5,z547,z6]),(0,[z0,z1,z116,z88,z4,z5,z6])],[(0,[z548,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z549]),(0,[z100,z9,z0,z1,z2,z4,z5]),(1,[z1,z2,z32,z4,z5,z6])],[(0,[z0,z1,z2,z4,z412,z5,z6]),(0,[z0,z79,z2,z4,z36,z5,z6]),(0,[z0,z1,z2,z4,z5,z550,z6]),(0,[z0,z1,z2,z4,z5,z6,z551]),(0,[z148,z0,z1,z2,z4,z6,z26]),(0,[z148,z100,z0,z2,z4,z5,z6]),(0,[z20,z0,z92,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z552,z6])],[(0,[z553,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z554,z5,z6]),(0,[z0,z1,z2,z82,z88,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z205])],[(0,[z0,z1,z2,z4,z5,z6,z555])],[(0,[z68,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z556,z5,z6]),(0,[z0,z1,z2,z4,z557,z5,z6]),(0,[z40,z100,z0,z1,z2,z4,z5]),(0,[z558,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z559,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z273,z5,z6])]],
   [[(0,[z0,z1,z102,z281,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z560]),(0,[z561,z0,z1,z2,z4,z5,z6])],[(0,[z0,z562,z1,z2,z4,z5,z6]),(0,[z223,z94,z0,z1,z2,z4,z6])],[(0,[z64,z224,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z563,z6]),(0,[z0,z1,z2,z4,z5,z10,z6]),(1,[z0,z1,z2,z5,z6,z564]),(0,[z96,z0,z181,z2,z4,z5,z6]),(0,[z87,z0,z1,z2,z36,z5,z6]),(0,[z0,z1,z565,z2,z4,z5,z6])],[(1,[z0,z1,z2,z264,z5,z6]),(0,[z0,z1,z105,z4,z153,z5,z6]),(0,[z566,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z154,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z242]),(0,[z0,z1,z2,z4,z567,z5,z6]),(0,[z0,z1,z2,z4,z5,z568,z6]),(0,[z20,z0,z1,z2,z131,z5,z6]),(0,[z0,z1,z2,z4,z5,z569,z6]),(0,[z0,z1,z2,z404,z4,z5,z107])],[(0,[z0,z1,z2,z4,z5,z570,z6]),(0,[z224,z0,z1,z2,z82,z5,z6])],[(0,[z0,z1,z2,z4,z5,z571,z6]),(0,[z0,z1,z572,z2,z4,z5,z6]),(0,[z0,z74,z1,z2,z4,z5,z217]),(0,[z0,z1,z2,z573,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z574]),(0,[z0,z575,z1,z2,z4,z5,z6]),(0,[z148,z0,z2,z4,z5,z12,z6]),(0,[z576,z0,z1,z2,z4,z5,z6]),(0,[z20,z0,z1,z102,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z577]),(0,[z0,z1,z2,z4,z5,z6,z578])]],
   [[(0,[z0,z1,z2,z122,z5,z120,z6]),(1,[z100,z0,z2,z4,z5,z217])],[(0,[z14,z0,z69,z2,z4,z5,z6]),(0,[z579,z0,z1,z2,z4,z5,z6]),(0,[z0,z580,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z120,z6,z107])],[(1,[z35,z1,z2,z4,z154,z6]),(0,[z148,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z581,z2,z4,z5,z6])],[(1,[z148,z0,z2,z4,z6,z26]),(0,[z20,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z582,z4,z5,z6])],[(0,[z0,z69,z2,z25,z4,z5,z6]),(0,[z76,z0,z1,z2,z37,z5,z6])],[(0,[z0,z1,z2,z583,z4,z5,z6]),(0,[z0,z1,z2,z584,z4,z5,z6]),(0,[z585,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z586,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z587]),(0,[z0,z1,z2,z588,z4,z5,z6])],[(0,[z0,z1,z2,z4,z589,z5,z6]),(0,[z0,z1,z2,z82,z37,z5,z6]),(0,[z100,z0,z1,z2,z4,z5,z6]),(1,[z133,z0,z1,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z590]),(0,[z148,z0,z1,z2,z247,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z591]),(0,[z0,z1,z2,z4,z5,z6,z592]),(0,[z0,z593,z1,z2,z4,z5,z6]),(0,[z0,z23,z2,z544,z4,z5,z6])]],
   [[(0,[z594,z0,z1,z2,z4,z5,z6]),(1,[z229,z1,z41,z4,z5,z6]),(0,[z0,z595,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z596]),(1,[z20,z0,z1,z4,z6,z283])],[(0,[z20,z71,z0,z1,z4,z5,z6]),(0,[z224,z0,z1,z2,z122,z5,z6]),(0,[z597,z0,z1,z2,z4,z5,z6]),(0,[z598,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z599,z5,z6])],[(0,[z0,z1,z2,z4,z600,z5,z6]),(1,[z0,z507,z2,z4,z5,z6]),(0,[z71,z35,z1,z2,z4,z5,z6]),(0,[z76,z0,z1,z2,z5,z6,z99]),(1,[z0,z1,z2,z4,z275,z6]),(0,[z0,z74,z1,z2,z174,z5,z6]),(0,[z601,z0,z1,z2,z4,z5,z6])],[(0,[z86,z0,z1,z2,z4,z89,z6]),(0,[z602,z0,z1,z2,z4,z5,z6])],[(0,[z7,z0,z1,z2,z4,z154,z6]),(0,[z0,z1,z2,z4,z5,z603,z6])],[(0,[z223,z0,z1,z2,z4,z6,z53]),(0,[z0,z1,z2,z4,z5,z275,z6]),(0,[z0,z1,z2,z4,z604,z5,z6]),(0,[z224,z0,z1,z2,z36,z5,z6])],[(0,[z87,z64,z0,z1,z2,z5,z6]),(0,[z100,z0,z1,z2,z4,z5,z72]),(0,[z0,z1,z2,z4,z5,z6,z605]),(0,[z0,z1,z2,z4,z5,z6,z606])],[(0,[z0,z1,z2,z4,z5,z6,z607]),(0,[z40,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z281,z2,z4,z5,z6]),(0,[z1,z281,z2,z41,z4,z5,z6]),(0,[z224,z76,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z608,z5,z6]),(0,[z609,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z610,z2,z4,z5,z6]),(0,[z0,z611,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z75,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z612])],[(0,[z0,z1,z2,z4,z613,z5,z6]),(0,[z614,z0,z1,z2,z4,z5,z6]),(0,[z94,z0,z74,z1,z2,z4,z5]),(0,[z20,z0,z1,z2,z4,z5,z199]),(0,[z0,z1,z615,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z616]),(0,[z188,z0,z1,z2,z4,z5,z6])],[(0,[z100,z13,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z617,z6]),(0,[z0,z618,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z619]),(0,[z0,z1,z2,z4,z5,z72,z28]),(0,[z0,z620,z1,z2,z4,z5,z6])],[(0,[z20,z0,z1,z25,z4,z5,z6]),(0,[z621,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z622,z6])],[(0,[z0,z366,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z623]),(0,[z0,z1,z2,z5,z6,z564,z48]),(0,[z624,z0,z1,z2,z4,z5,z6]),(1,[z224,z0,z2,z36,z5,z6]),(0,[z0,z1,z2,z625,z4,z5,z6]),(1,[z195,z0,z1,z4,z5,z28])],[(0,[z0,z1,z2,z4,z5,z6,z626]),(0,[z0,z1,z2,z4,z5,z6,z627]),(1,[z0,z2,z544,z4,z5,z6]),(1,[z0,z139,z2,z4,z5,z6]),(0,[z628,z0,z1,z2,z4,z5,z6]),(0,[z188,z1,z2,z4,z5,z6,z72])],[(0,[z629,z0,z1,z2,z4,z5,z6]),(0,[z630,z0,z1,z2,z4,z5,z6]),(0,[z631,z0,z1,z2,z4,z5,z6]),(0,[z632,z0,z1,z2,z4,z5,z6]),(0,[z0,z2,z404,z4,z427,z5,z6])]],
   [[(0,[z0,z1,z633,z2,z4,z5,z6]),(0,[z64,z0,z1,z2,z5,z120,z6]),(0,[z634,z0,z1,z2,z4,z5,z6]),(0,[z0,z137,z1,z2,z4,z149,z6]),(0,[z0,z1,z2,z4,z635,z5,z6]),(0,[z636,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z637,z4,z5,z6])],[(0,[z0,z1,z2,z122,z4,z5,z6]),(0,[z0,z1,z2,z638,z4,z5,z6]),(0,[z0,z74,z1,z2,z221,z5,z6]),(0,[z0,z1,z2,z4,z89,z5,z6]),(0,[z0,z1,z2,z4,z639,z5,z6])],[(0,[z0,z1,z2,z640,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z641]),(0,[z0,z181,z2,z122,z4,z5,z6]),(0,[z0,z1,z2,z4,z642,z5,z6]),(0,[z0,z1,z643,z2,z4,z5,z6]),(0,[z644,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z645]),(0,[z0,z1,z2,z4,z5,z646,z6]),(0,[z0,z647,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z648]),(0,[z0,z2,z4,z149,z5,z12,z6]),(0,[z0,z1,z649,z2,z4,z5,z6]),(0,[z81,z0,z1,z102,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z650]),(0,[z0,z1,z2,z4,z651,z5,z6]),(0,[z0,z1,z2,z4,z17,z5,z6])],[(1,[z0,z1,z75,z4,z5,z6]),(1,[z0,z1,z140,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z652,z6]),(0,[z0,z1,z2,z4,z653,z5,z6]),(0,[z229,z0,z1,z281,z4,z5,z6]),(0,[z654,z0,z1,z2,z4,z5,z6]),(0,[z655,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z656]),(0,[z0,z1,z2,z4,z657,z5,z6])],[(0,[z0,z1,z2,z658,z4,z5,z6]),(0,[z0,z1,z2,z88,z4,z6,z99])],[(0,[z659,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z564]),(0,[z0,z1,z2,z660,z4,z5,z6]),(0,[z81,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z71,z1,z281,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z661]),(0,[z9,z0,z1,z2,z4,z5,z6]),(1,[z0,z181,z105,z4,z5,z6]),(0,[z0,z1,z105,z2,z325,z5,z6]),(0,[z0,z1,z2,z4,z5,z662,z6]),(0,[z0,z1,z2,z138,z4,z5,z6]),(0,[z0,z1,z2,z4,z663,z5,z6])],[(0,[z229,z0,z507,z2,z4,z5,z6]),(0,[z0,z1,z281,z25,z4,z5,z6]),(0,[z0,z1,z2,z4,z149,z5,z6]),(0,[z0,z664,z1,z2,z4,z5,z6])],[(0,[z0,z665,z1,z2,z4,z5,z6]),(0,[z0,z181,z137,z2,z4,z5,z6]),(0,[z0,z1,z2,z666,z4,z5,z6])],[(0,[z0,z1,z2,z171,z4,z5,z6])],[(0,[z667,z0,z1,z2,z4,z5,z6]),(1,[z459,z1,z2,z4,z5,z6]),(0,[z20,z0,z1,z2,z4,z5,z432]),(0,[z0,z1,z2,z4,z5,z668,z6])],[(0,[z669,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z6]),(0,[z0,z670,z1,z2,z4,z5,z6])],[(0,[z671,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z672,z6]),(0,[z0,z1,z2,z36,z5,z120,z6]),(0,[z0,z1,z2,z4,z5,z6,z673])],[(0,[z674,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z675,z6]),(0,[z676,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z677])],[(0,[z71,z0,z1,z281,z4,z5,z6]),(0,[z678,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z679,z5,z6]),(0,[z0,z1,z23,z2,z4,z5,z21]),(0,[z680,z0,z1,z2,z4,z5,z6]),(0,[z681,z0,z1,z2,z4,z5,z6])],[(0,[z14,z79,z1,z2,z4,z5,z6]),(0,[z78,z0,z1,z2,z5,z6,z72]),(0,[z0,z1,z682,z2,z4,z5,z6])],[(0,[z0,z1,z2,z683,z4,z5,z6]),(0,[z40,z1,z2,z4,z5,z6,z48]),(0,[z684,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z685,z5,z6]),(0,[z0,z1,z2,z686,z4,z5,z6])],[(0,[z0,z79,z1,z2,z4,z5,z6]),(0,[z98,z0,z1,z69,z2,z5,z6]),(0,[z0,z1,z2,z122,z16,z5,z6]),(0,[z687,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z138,z4,z5,z6]),(0,[z688,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z143,z4,z5,z6]),(0,[z0,z1,z4,z5,z21,z6,z28]),(0,[z0,z1,z2,z689,z4,z5,z6])],[(0,[z690,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z691]),(0,[z692,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z693])]],
   [[(0,[z224,z0,z1,z2,z17,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z694]),(1,[z223,z94,z0,z1,z2,z4])],[(0,[z0,z1,z2,z4,z695,z5,z6]),(0,[z0,z1,z696,z2,z4,z5,z6]),(0,[z20,z0,z1,z105,z4,z5,z6]),(0,[z94,z0,z1,z2,z4,z5,z21])],[(0,[z229,z0,z1,z2,z169,z5,z6]),(0,[z0,z1,z2,z697,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z698,z6]),(0,[z0,z699,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z700,z5,z6])],[(0,[z701,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z105,z41,z4,z5,z6]),(0,[z0,z1,z2,z702,z4,z5,z6]),(0,[z1,z2,z4,z5,z10,z6,z48]),(0,[z100,z94,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z6,z703]),(0,[z0,z1,z2,z4,z5,z6,z199])],[(0,[z76,z0,z1,z2,z88,z5,z6]),(0,[z43,z0,z1,z2,z4,z149,z5])],[(0,[z704,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z5,z6,z161]),(0,[z20,z0,z1,z4,z5,z6,z283]),(0,[z705,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z706,z5,z6])],[(0,[z0,z459,z1,z2,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z79,z75,z4,z5,z6]),(0,[z0,z1,z142,z4,z5,z6]),(1,[z1,z2,z707,z5,z6]),(0,[z0,z181,z19,z4,z5,z6]),(0,[z0,z164,z105,z4,z5,z6]),(0,[z0,z1,z167,z708,z5,z6]),(0,[z188,z100,z1,z2,z4,z5])],[(0,[z0,z1,z709,z4,z5,z6]),(0,[z0,z1,z2,z710,z5,z6]),(0,[z0,z1,z2,z5,z6,z711]),(0,[z0,z1,z2,z712,z5,z6]),(0,[z0,z1,z713,z2,z5,z6]),(0,[z259,z78,z0,z2,z5,z6])],[(0,[z714,z69,z2,z4,z5,z6]),(0,[z0,z2,z715,z4,z5,z6]),(0,[z0,z1,z2,z716,z5,z6]),(0,[z0,z717,z1,z2,z5,z6])],[(0,[z71,z1,z4,z5,z6,z471]),(0,[z0,z1,z2,z718,z5,z6]),(0,[z719,z0,z2,z4,z5,z6]),(0,[z720,z0,z1,z2,z5,z6]),(0,[z86,z0,z1,z2,z6,z721])],[(0,[z94,z0,z1,z101,z4,z5]),(0,[z0,z92,z2,z4,z5,z199]),(0,[z195,z0,z1,z4,z5,z28]),(0,[z0,z1,z2,z722,z5,z6])],[(0,[z360,z1,z281,z4,z5,z6]),(0,[z0,z1,z723,z4,z5,z6]),(0,[z0,z1,z724,z2,z4,z5]),(0,[z0,z2,z544,z4,z5,z6]),(0,[z0,z139,z2,z4,z5,z6]),(0,[z0,z647,z2,z122,z5,z6]),(0,[z81,z0,z1,z17,z5,z6])],[(0,[z0,z1,z2,z4,z5,z725]),(1,[z0,z2,z726,z5,z6]),(0,[z0,z1,z727,z4,z5,z6]),(0,[z0,z728,z2,z4,z5,z6]),(0,[z561,z94,z0,z1,z2,z4])],[(0,[z0,z1,z2,z5,z6,z729]),(0,[z0,z74,z2,z4,z5,z189]),(0,[z0,z730,z2,z4,z5,z6]),(0,[z0,z1,z116,z82,z5,z6])]],
   [[(0,[z0,z1,z2,z731,z5,z6]),(0,[z0,z181,z167,z4,z5,z6])],[(0,[z0,z74,z1,z2,z4,z275]),(0,[z151,z0,z1,z4,z5,z28]),(0,[z0,z1,z2,z4,z732,z6]),(0,[z20,z0,z1,z4,z6,z733])],[(0,[z0,z1,z2,z734,z5,z6]),(0,[z0,z1,z2,z169,z5,z6]),(0,[z52,z0,z735,z4,z5,z6]),(0,[z40,z2,z4,z5,z270,z48]),(0,[z0,z1,z2,z174,z5,z6]),(0,[z87,z0,z1,z2,z5,z441]),(0,[z100,z0,z2,z221,z5,z6]),(0,[z0,z1,z102,z736,z5,z6])],[(0,[z0,z1,z737,z4,z5,z6]),(0,[z738,z0,z1,z2,z5,z6])],[(0,[z0,z1,z75,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z739]),(0,[z224,z0,z313,z2,z5,z6]),(0,[z64,z34,z2,z16,z5,z6]),(0,[z0,z2,z4,z5,z740,z217]),(0,[z0,z1,z4,z741,z5,z6]),(0,[z1,z2,z5,z213,z6,z205])],[(0,[z0,z742,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z743]),(0,[z0,z1,z2,z131,z5,z199]),(0,[z0,z1,z2,z744,z5,z6])],[(0,[z0,z1,z2,z745,z5,z6]),(0,[z746,z0,z1,z2,z4,z5]),(0,[z40,z201,z0,z2,z4,z5]),(0,[z0,z1,z2,z183,z5,z6]),(0,[z0,z1,z2,z736,z5,z6]),(0,[z0,z2,z747,z4,z5,z6])],[(0,[z71,z1,z407,z4,z5,z6]),(0,[z0,z181,z105,z4,z5,z6]),(0,[z748,z1,z2,z4,z5,z6]),(0,[z459,z1,z102,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z749,z5,z6]),(0,[z0,z1,z2,z4,z242,z53]),(0,[z188,z1,z2,z4,z5,z6]),(0,[z750,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z751,z5,z6]),(0,[z0,z1,z2,z187,z5,z6]),(0,[z0,z333,z2,z273,z5,z6]),(0,[z188,z1,z4,z5,z111,z6])],[(0,[z1,z2,z4,z5,z6,z752]),(0,[z0,z1,z2,z4,z275,z10]),(0,[z0,z1,z753,z4,z5,z6]),(0,[z0,z1,z2,z4,z635,z72]),(0,[z754,z1,z2,z4,z5,z6])],[],[(0,[z229,z1,z41,z264,z5,z6]),(0,[z459,z1,z2,z4,z5,z6]),(0,[z201,z9,z0,z2,z4,z5]),(0,[z0,z505,z2,z36,z5,z6]),(0,[z0,z755,z2,z4,z5,z6]),(0,[z78,z0,z1,z5,z111,z6])],[(0,[z0,z92,z19,z4,z5,z6])],[(0,[z0,z1,z2,z756,z5,z6]),(0,[z0,z164,z2,z4,z5,z6]),(0,[z0,z1,z757,z4,z5,z6])],[(0,[z0,z1,z2,z758,z5,z6]),(0,[z0,z1,z2,z4,z5,z759]),(0,[z0,z313,z142,z4,z5,z6]),(0,[z0,z1,z2,z5,z760,z6]),(0,[z1,z2,z4,z5,z6,z761]),(0,[z269,z92,z2,z4,z5,z6])],[(0,[z0,z1,z4,z5,z6,z762]),(0,[z7,z52,z1,z4,z6,z53]),(0,[z0,z1,z2,z763,z5,z6]),(0,[z2,z32,z544,z4,z5,z6]),(0,[z0,z1,z2,z5,z213,z6])]],
   [[(0,[z0,z1,z4,z764,z5,z6]),(0,[z0,z1,z736,z17,z5,z6])],[(0,[z0,z1,z2,z765,z5,z6]),(0,[z0,z1,z2,z4,z766,z6]),(0,[z7,z1,z2,z4,z242,z53]),(0,[z0,z1,z2,z4,z275,z48]),(0,[z0,z373,z2,z36,z5,z6]),(0,[z0,z1,z2,z221,z5,z6])],[(0,[z0,z1,z767,z4,z5,z6]),(0,[z768,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z769]),(0,[z0,z1,z2,z770,z5,z6]),(0,[z771,z0,z1,z4,z5,z6]),(0,[z0,z1,z2,z5,z6,z772])],[(0,[z20,z0,z1,z4,z515,z6]),(0,[z0,z773,z2,z4,z5,z6]),(0,[z0,z1,z2,z774,z5,z6]),(0,[z0,z1,z138,z4,z5,z6]),(0,[z775,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z5,z776,z6]),(0,[z0,z2,z5,z213,z189,z6])],[(0,[z100,z0,z2,z4,z5,z596]),(0,[z0,z137,z138,z4,z149,z6])],[(0,[z0,z1,z2,z5,z6,z777])],[(0,[z778,z0,z1,z2,z5,z242]),(0,[z779,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z780,z5,z6]),(0,[z1,z2,z4,z5,z6,z781])],[(0,[z0,z782,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z242]),(1,[z1,z2,z4,z5,z783]),(0,[z0,z1,z2,z4,z784,z6]),(0,[z269,z1,z2,z131,z5,z6])]],
   [[(0,[z76,z1,z2,z5,z6,z348]),(0,[z0,z1,z785,z4,z5,z6]),(0,[z0,z181,z786,z4,z5,z6]),(0,[z0,z1,z322,z153,z5,z6])],[(0,[z68,z0,z11,z2,z4,z5]),(0,[z0,z787,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z788]),(0,[z0,z789,z2,z4,z5,z6])],[(0,[z229,z507,z41,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z790])],[(0,[z0,z92,z105,z4,z5,z6]),(0,[z259,z0,z2,z4,z5,z6]),(0,[z0,z791,z2,z4,z5,z6]),(0,[z259,z0,z4,z5,z111,z6])],[(0,[z1,z2,z792,z4,z5,z6]),(0,[z0,z1,z2,z4,z6,z793]),(0,[z0,z34,z220,z4,z5,z6]),(0,[z64,z1,z142,z16,z5,z6]),(0,[z0,z1,z2,z5,z120,z641]),(0,[z459,z1,z25,z4,z5,z6]),(0,[z0,z1,z4,z794,z5,z6]),(0,[z0,z1,z795,z4,z5,z6]),(0,[z133,z0,z1,z4,z51,z72])],[(0,[z0,z1,z796,z171,z5,z6]),(0,[z0,z1,z2,z797,z5,z6]),(0,[z100,z0,z2,z4,z5,z612]),(0,[z798,z1,z2,z4,z5,z6]),(0,[z0,z74,z2,z4,z5,z740])],[(0,[z0,z1,z2,z4,z5,z799]),(0,[z800,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z801]),(0,[z0,z164,z25,z4,z5,z6])],[(0,[z13,z69,z2,z3,z5,z6]),(0,[z0,z1,z2,z802,z5,z6]),(0,[z0,z1,z803,z4,z5,z6]),(0,[z0,z804,z2,z4,z5,z6])]],
   [[(0,[z1,z2,z702,z4,z5,z10]),(0,[z1,z2,z4,z6,z752,z53]),(0,[z0,z2,z726,z36,z5,z6]),(0,[z0,z1,z23,z147,z5,z21]),(0,[z0,z2,z427,z5,z120,z6])],[(0,[z0,z1,z805,z4,z5,z6]),(0,[z9,z1,z2,z4,z5,z10]),(0,[z806,z1,z2,z4,z5,z6])],[(0,[z807,z0,z1,z2,z5,z6]),(0,[z808,z1,z2,z4,z5,z6]),(0,[z0,z809,z2,z4,z5,z6])],[(0,[z71,z1,z281,z4,z5,z6]),(0,[z546,z0,z1,z17,z5,z6]),(0,[z45,z0,z1,z17,z5,z6]),(0,[z1,z2,z4,z154,z6,z752])],[(0,[z0,z1,z810,z4,z5,z6]),(0,[z811,z1,z2,z4,z5,z6]),(0,[z812,z0,z2,z4,z5,z6])],[(0,[z13,z714,z2,z4,z5,z6]),(0,[z52,z0,z1,z813,z5,z6]),(0,[z0,z1,z4,z814,z275,z6]),(0,[z0,z1,z2,z815,z5,z6]),(0,[z20,z0,z1,z273,z6,z283]),(0,[z0,z1,z2,z5,z120,z502]),(0,[z78,z1,z2,z5,z6,z205])],[(0,[z0,z1,z4,z816,z5,z6]),(0,[z817,z1,z2,z4,z5,z6])],[(0,[z13,z69,z278,z4,z5,z6]),(0,[z100,z0,z406,z2,z4,z5]),(0,[z0,z11,z2,z519,z5,z6]),(0,[z0,z1,z19,z751,z5,z6])]],
   [[(0,[z0,z1,z2,z818,z5,z6]),(0,[z0,z1,z2,z171,z5,z6]),(0,[z0,z116,z819,z4,z5,z6])],[(0,[z0,z11,z230,z2,z5,z6]),(0,[z0,z1,z2,z820,z5,z6]),(0,[z821,z1,z2,z4,z5,z6]),(0,[z0,z143,z4,z153,z5,z6]),(0,[z0,z2,z4,z5,z822,z6])],[(0,[z31,z69,z2,z4,z5,z6]),(0,[z259,z2,z4,z5,z6,z205])],[(0,[z68,z13,z0,z2,z4,z5]),(0,[z0,z1,z2,z823,z5,z6]),(0,[z0,z74,z84,z2,z4,z5]),(0,[z43,z0,z137,z2,z4,z149]),(0,[z824,z1,z2,z4,z5,z6])],[(0,[z7,z1,z2,z4,z6,z53]),(0,[z7,z1,z2,z4,z8,z53]),(0,[z0,z2,z4,z5,z6,z825]),(0,[z826,z0,z1,z2,z4,z5]),(0,[z0,z2,z4,z5,z189,z253]),(0,[z100,z0,z101,z4,z5,z217]),(0,[z459,z1,z2,z4,z5,z432]),(0,[z827,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z828,z5,z6]),(0,[z269,z1,z2,z4,z5,z199]),(0,[z78,z0,z1,z2,z5,z6]),(1,[z0,z1,z2,z6,z721]),(0,[z829,z1,z2,z4,z5,z6]),(0,[z188,z133,z1,z4,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6]),(0,[z14,z79,z2,z4,z5,z6]),(0,[z68,z0,z2,z25,z4,z5]),(0,[z0,z2,z4,z5,z6,z830]),(0,[z0,z1,z2,z88,z695,z6]),(0,[z52,z0,z831,z4,z5,z6]),(0,[z0,z1,z832,z4,z5,z6])],[(0,[z52,z459,z1,z4,z5,z6]),(0,[z833,z0,z1,z2,z5,z6])]],
   [[(0,[z68,z14,z0,z2,z4,z5]),(0,[z98,z0,z181,z2,z5,z6]),(0,[z0,z1,z2,z834,z5,z6]),(0,[z0,z2,z4,z5,z6,z835]),(0,[z0,z92,z2,z4,z5,z6]),(0,[z224,z0,z2,z726,z5,z6])],[(0,[z13,z69,z2,z4,z5,z6]),(0,[z0,z2,z221,z5,z12,z6]),(0,[z836,z1,z2,z4,z5,z6]),(0,[z837,z0,z2,z4,z5,z6])],[(0,[z0,z1,z838,z4,z5,z6]),(0,[z0,z1,z2,z4,z154,z242]),(1,[z1,z2,z4,z6,z752]),(0,[z0,z2,z5,z6,z564,z270]),(0,[z0,z1,z2,z839,z5,z6]),(0,[z0,z1,z116,z17,z5,z6]),(0,[z0,z1,z2,z396,z5,z120])],[(0,[z0,z1,z840,z4,z5,z6]),(0,[z0,z366,z2,z169,z5,z6]),(0,[z0,z1,z2,z322,z5,z6])],[(0,[z52,z1,z41,z4,z5,z6]),(0,[z0,z1,z2,z841,z5,z6]),(0,[z842,z0,z1,z2,z4,z5]),(0,[z0,z1,z843,z4,z5,z6]),(0,[z0,z164,z167,z4,z5,z6]),(0,[z0,z1,z615,z17,z5,z6])],[(0,[z0,z1,z102,z131,z5,z6]),(0,[z0,z1,z4,z5,z844,z6])],[(0,[z0,z1,z75,z412,z5,z6]),(0,[z98,z0,z1,z455,z2,z5]),(0,[z52,z71,z1,z4,z5,z6]),(0,[z0,z735,z2,z4,z5,z6]),(0,[z224,z0,z2,z256,z5,z6]),(0,[z845,z0,z1,z2,z5,z6])],[(0,[z0,z1,z2,z846,z5,z6]),(0,[z0,z1,z2,z4,z5,z847]),(0,[z0,z1,z2,z848,z5,z6]),(0,[z469,z0,z1,z17,z5,z6]),(0,[z188,z1,z2,z4,z51,z72])]],
   [[(0,[z0,z1,z849,z4,z5,z6]),(0,[z71,z1,z18,z4,z5,z6]),(0,[z0,z1,z23,z4,z5,z850])],[(0,[z0,z1,z851,z4,z5,z6]),(0,[z0,z1,z2,z131,z5,z6]),(0,[z0,z2,z4,z852,z5,z6])],[(0,[z0,z1,z105,z4,z5,z199])],[(0,[z0,z1,z2,z4,z5,z853]),(0,[z0,z1,z792,z4,z5,z6]),(0,[z0,z2,z143,z4,z5,z6]),(0,[z0,z1,z2,z854,z5,z6])],[(0,[z855,z0,z1,z4,z5,z6])],[(0,[z0,z856,z2,z4,z5,z6]),(0,[z0,z1,z2,z147,z5,z6]),(0,[z857,z1,z2,z4,z5,z6])],[(0,[z14,z2,z4,z5,z6,z265]),(0,[z354,z0,z2,z36,z5,z6]),(0,[z1,z2,z4,z154,z275,z6]),(0,[z0,z1,z858,z4,z5,z6]),(0,[z0,z1,z167,z859,z5,z6])],[(0,[z0,z2,z412,z5,z12,z6]),(0,[z0,z507,z41,z4,z5,z6]),(0,[z0,z1,z860,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z861]),(0,[z778,z0,z1,z2,z5,z6]),(0,[z269,z1,z2,z4,z5,z432])]],
   [[(0,[z98,z0,z313,z2,z5,z6]),(0,[z704,z0,z25,z4,z5,z6]),(0,[z0,z1,z4,z5,z111,z6])],[(0,[z0,z1,z862,z4,z5,z6]),(0,[z1,z2,z707,z16,z5,z6]),(0,[z9,z1,z2,z4,z5,z783]),(0,[z0,z92,z25,z4,z5,z6]),(0,[z0,z181,z105,z325,z5,z6]),(0,[z0,z137,z2,z4,z149,z6]),(0,[z0,z1,z2,z4,z5,z863]),(0,[z459,z1,z2,z273,z5,z6])],[(0,[z0,z1,z864,z4,z5,z6]),(0,[z1,z2,z4,z5,z10,z345]),(0,[z96,z0,z786,z4,z5,z6]),(0,[z0,z1,z152,z4,z153,z6]),(0,[z0,z1,z4,z5,z21,z199])],[(0,[z0,z1,z865,z4,z5,z6]),(0,[z866,z0,z1,z2,z5,z6]),(0,[z0,z867,z2,z4,z5,z6]),(0,[z0,z1,z868,z4,z5,z6])],[(0,[z869,z0,z2,z4,z5,z6]),(0,[z0,z137,z2,z4,z6,z743]),(0,[z0,z870,z116,z4,z5,z6])],[(0,[z98,z0,z1,z2,z5,z6]),(0,[z0,z871,z1,z2,z5,z6]),(0,[z76,z1,z521,z2,z5,z6]),(0,[z0,z1,z2,z872,z5,z6]),(1,[z0,z1,z2,z5,z772])],[(0,[z0,z1,z2,z873,z5,z6])],[]],
   [[(0,[z79,z714,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z874]),(0,[z0,z1,z2,z5,z6,z875]),(0,[z0,z1,z102,z584,z5,z6]),(0,[z0,z1,z4,z153,z6,z733])],[(0,[z0,z1,z2,z4,z5,z876]),(0,[z0,z1,z2,z877,z5,z6]),(0,[z0,z878,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z10,z783]),(0,[z0,z181,z481,z4,z5,z6]),(0,[z0,z1,z2,z291,z5,z120]),(0,[z0,z1,z2,z88,z468,z6]),(0,[z100,z0,z228,z2,z4,z5])],[(0,[z259,z0,z2,z4,z51,z72])],[(0,[z68,z98,z0,z1,z2,z5]),(0,[z879,z0,z1,z2,z4,z5]),(0,[z485,z79,z2,z4,z5,z6]),(1,[z0,z786,z4,z5,z6]),(0,[z0,z1,z2,z4,z880,z6]),(0,[z259,z133,z0,z4,z5,z6])],[(0,[z64,z1,z2,z266,z5,z6]),(0,[z0,z1,z2,z881,z5,z6]),(0,[z632,z0,z2,z36,z5,z6]),(0,[z0,z882,z2,z4,z5,z6]),(0,[z133,z0,z4,z5,z189,z6])],[(0,[z883,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z884])],[(0,[z0,z1,z885,z4,z5,z6]),(0,[z0,z1,z2,z886,z5,z6]),(0,[z0,z1,z2,z4,z5,z887]),(0,[z0,z1,z2,z888,z5,z6]),(0,[z0,z1,z2,z4,z5,z889]),(0,[z1,z2,z890,z4,z5,z6])],[(0,[z7,z1,z4,z6,z198,z53]),(0,[z0,z1,z2,z4,z5,z199])]],
   [[(0,[z0,z507,z2,z264,z5,z6]),(0,[z0,z1,z41,z169,z5,z6]),(0,[z0,z1,z2,z891,z5,z6]),(0,[z0,z892,z2,z4,z5,z6]),(0,[z0,z1,z2,z893,z5,z6]),(0,[z540,z0,z2,z4,z6,z26]),(0,[z0,z593,z25,z4,z5,z6]),(0,[z644,z0,z1,z2,z6,z99]),(0,[z0,z2,z4,z5,z6,z894])],[(0,[z0,z1,z2,z4,z5,z895]),(0,[z896,z0,z1,z2,z5,z6]),(0,[z224,z0,z2,z326,z5,z6]),(0,[z148,z0,z2,z4,z6,z743]),(0,[z0,z92,z2,z4,z5,z432])],[(0,[z897,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z898,z5,z6])],[(0,[z0,z1,z2,z899,z5,z6]),(0,[z0,z1,z2,z4,z6,z721]),(0,[z900,z0,z2,z4,z5,z6])],[(0,[z78,z133,z0,z1,z5,z6])],[(0,[z1,z792,z41,z4,z5,z6]),(0,[z901,z1,z2,z4,z5,z6]),(0,[z0,z1,z902,z4,z5,z6])],[(0,[z0,z903,z2,z4,z5,z6]),(0,[z100,z0,z1,z2,z4,z275]),(0,[z0,z181,z2,z325,z5,z6]),(0,[z0,z1,z4,z153,z508,z6]),(0,[z0,z2,z904,z4,z5,z6])],[(0,[z201,z0,z2,z4,z5,z6]),(0,[z0,z1,z905,z4,z5,z6]),(0,[z0,z1,z906,z4,z5,z6]),(0,[z0,z1,z4,z5,z814,z6]),(0,[z96,z0,z25,z4,z5,z6]),(0,[z0,z2,z786,z4,z5,z6])]],
   [[(0,[z0,z69,z75,z4,z5,z6]),(0,[z13,z455,z69,z2,z4,z5]),(0,[z0,z19,z25,z4,z5,z6]),(0,[z907,z0,z1,z2,z4,z6])],[(0,[z229,z1,z792,z4,z5,z6]),(0,[z0,z1,z2,z908,z5,z6]),(0,[z86,z0,z1,z2,z6,z99]),(0,[z0,z1,z909,z4,z5,z6])],[(0,[z0,z1,z2,z4,z910,z6]),(0,[z0,z1,z2,z389,z6,z99]),(0,[z0,z1,z2,z911,z5,z6]),(0,[z0,z912,z2,z4,z5,z6]),(0,[z0,z1,z2,z859,z5,z6]),(0,[z0,z618,z1,z17,z5,z6]),(0,[z459,z333,z2,z4,z5,z6]),(0,[z0,z1,z2,z131,z5,z432])],[(0,[z0,z507,z281,z4,z5,z6]),(0,[z0,z2,z4,z913,z5,z6]),(0,[z133,z0,z1,z4,z5,z21])],[(0,[z47,z0,z25,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z914]),(0,[z78,z0,z1,z2,z51,z72]),(0,[z188,z2,z4,z5,z189,z6])],[(0,[z0,z1,z915,z4,z5,z6]),(0,[z0,z1,z916,z4,z5,z6]),(0,[z0,z1,z2,z88,z89,z6])],[(0,[z0,z41,z143,z4,z5,z6]),(0,[z87,z0,z313,z2,z5,z6]),(0,[z1,z2,z32,z187,z5,z6]),(0,[z917,z1,z2,z4,z5,z6]),(0,[z0,z918,z2,z4,z5,z6])],[(0,[z0,z1,z2,z919,z4,z6]),(0,[z0,z1,z19,z4,z5,z6]),(0,[z0,z1,z2,z920,z5,z6]),(1,[z0,z1,z4,z6,z733])]],
   [[(0,[z0,z1,z169,z153,z5,z6]),(0,[z0,z1,z2,z921,z5,z6]),(0,[z0,z1,z2,z922,z5,z6]),(0,[z0,z1,z25,z4,z5,z199]),(0,[z0,z137,z19,z4,z149,z6]),(0,[z0,z2,z4,z923,z5,z6])],[(0,[z269,z1,z2,z4,z5,z6]),(0,[z924,z0,z1,z2,z5,z6]),(0,[z0,z102,z143,z82,z5,z6])],[(0,[z0,z1,z2,z925,z5,z6]),(0,[z224,z0,z1,z220,z5,z6]),(0,[z0,z1,z926,z4,z5,z6]),(0,[z927,z1,z2,z4,z5,z6]),(0,[z0,z1,z88,z157,z89,z6])],[(0,[z100,z0,z2,z412,z5,z6]),(0,[z13,z69,z2,z412,z5,z6]),(0,[z0,z1,z2,z928,z5,z6]),(0,[z0,z1,z220,z5,z120,z6]),(0,[z353,z1,z2,z37,z5,z6]),(0,[z188,z1,z2,z4,z5,z10])],[(0,[z0,z1,z2,z4,z929,z6]),(0,[z130,z0,z1,z2,z5,z6]),(0,[z930,z1,z2,z4,z5,z6]),(0,[z22,z2,z544,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z931]),(0,[z1,z2,z932,z4,z5,z6]),(0,[z933,z1,z2,z4,z5,z6]),(0,[z0,z1,z29,z4,z5,z21])],[(0,[z0,z79,z2,z412,z5,z6]),(0,[z0,z1,z2,z934,z5,z6]),(0,[z935,z0,z2,z4,z5,z6]),(0,[z188,z1,z2,z4,z154,z6]),(0,[z936,z1,z2,z4,z5,z6]),(0,[z0,z92,z2,z273,z5,z6]),(0,[z0,z1,z23,z4,z5,z21]),(1,[z937,z0,z1,z2,z4])],[(0,[z0,z1,z278,z3,z5,z6]),(0,[z13,z98,z69,z2,z5,z6]),(0,[z938,z0,z1,z4,z5,z6]),(0,[z0,z1,z167,z4,z5,z6]),(0,[z0,z1,z2,z939,z5,z6])]],
   [[(0,[z0,z1,z2,z5,z6,z940]),(0,[z0,z1,z2,z4,z5,z941]),(0,[z0,z1,z2,z5,z776,z253]),(0,[z81,z0,z1,z736,z5,z6]),(0,[z20,z459,z1,z4,z6,z283]),(0,[z20,z0,z1,z4,z432,z283])],[(0,[z0,z313,z2,z16,z5,z6])],[(0,[z0,z1,z942,z4,z5,z6]),(0,[z943,z1,z2,z4,z5,z6]),(0,[z0,z2,z321,z4,z5,z12]),(0,[z944,z1,z2,z4,z5,z6]),(0,[z195,z0,z1,z4,z5,z850]),(0,[z0,z2,z819,z4,z5,z6]),(0,[z937,z0,z1,z2,z4,z6]),(0,[z78,z0,z2,z5,z189,z6])],[(0,[z0,z945,z2,z4,z5,z6]),(0,[z188,z1,z2,z4,z5,z48]),(0,[z1,z2,z4,z51,z205,z72])],[(0,[z0,z1,z2,z946,z5,z6]),(0,[z0,z1,z2,z4,z947,z6]),(0,[z0,z1,z948,z4,z5,z6]),(0,[z0,z74,z2,z174,z5,z12]),(0,[z20,z0,z1,z4,z49,z6])],[(0,[z0,z1,z2,z4,z5,z949]),(0,[z1,z2,z37,z707,z5,z6]),(0,[z0,z2,z4,z5,z950,z242]),(0,[z0,z1,z951,z4,z5,z6]),(0,[z0,z2,z952,z4,z5,z6]),(0,[z0,z953,z2,z4,z5,z6])],[(0,[z0,z1,z2,z954,z5,z6]),(0,[z955,z0,z1,z4,z5,z6]),(0,[z229,z1,z41,z169,z5,z6]),(0,[z0,z1,z2,z956,z5,z6])],[]],
   [[(0,[z0,z507,z2,z169,z5,z6]),(0,[z0,z2,z4,z5,z6,z957]),(0,[z0,z1,z2,z958,z5,z6]),(0,[z0,z1,z2,z959,z5,z6]),(0,[z0,z960,z2,z4,z5,z6]),(0,[z961,z0,z1,z4,z5,z6])],[(0,[z0,z366,z2,z4,z5,z6]),(0,[z0,z1,z455,z2,z4,z5]),(0,[z71,z1,z792,z4,z5,z6]),(0,[z40,z1,z2,z4,z5,z48]),(0,[z40,z1,z2,z4,z129,z48])],[(0,[z0,z1,z2,z412,z5,z6]),(0,[z1,z2,z4,z154,z6,z54]),(0,[z40,z201,z2,z4,z5,z48]),(0,[z1,z105,z32,z4,z5,z6]),(0,[z0,z1,z19,z899,z5,z6]),(0,[z1,z962,z2,z4,z5,z6]),(0,[z1,z23,z32,z4,z5,z21]),(0,[z937,z0,z1,z2,z4,z72])],[(0,[z963,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z964,z5,z6]),(0,[z0,z1,z2,z965,z5,z6]),(0,[z1,z2,z4,z5,z6,z966])],[(0,[z0,z1,z2,z967,z5,z6]),(0,[z968,z0,z1,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z783]),(0,[z0,z1,z2,z5,z6,z721])],[(0,[z13,z254,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z969,z6]),(0,[z0,z970,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z971,z6])],[(0,[z0,z1,z972,z4,z5,z6]),(0,[z1,z2,z4,z154,z10,z72]),(0,[z188,z1,z2,z4,z275,z6]),(0,[z0,z1,z4,z5,z6,z973]),(0,[z974,z1,z2,z4,z5,z6]),(0,[z0,z1,z82,z736,z5,z6]),(0,[z0,z1,z2,z4,z6,z733]),(0,[z223,z937,z0,z1,z2,z4])],[(0,[z0,z1,z2,z975,z5,z6]),(0,[z0,z1,z976,z4,z5,z6]),(0,[z0,z11,z2,z122,z5,z6]),(0,[z0,z1,z2,z977,z5,z6])]],
   [[(0,[z0,z1,z978,z4,z5,z6]),(0,[z0,z1,z2,z979,z5,z6]),(0,[z0,z1,z796,z4,z5,z6]),(0,[z0,z1,z2,z404,z5,z120]),(0,[z0,z1,z2,z980,z5,z6])],[(0,[z0,z1,z278,z4,z5,z6]),(0,[z0,z981,z2,z4,z5,z6]),(0,[z0,z1,z2,z982,z5,z6]),(0,[z87,z0,z1,z220,z5,z6]),(0,[z224,z0,z2,z567,z5,z6]),(0,[z43,z0,z1,z2,z4,z5])],[(0,[z0,z1,z2,z983,z4,z5]),(0,[z0,z1,z4,z736,z5,z6])],[(0,[z0,z984,z2,z4,z5,z6]),(0,[z0,z167,z25,z4,z5,z6]),(0,[z985,z1,z2,z4,z5,z6]),(0,[z0,z74,z2,z221,z5,z12])],[(0,[z0,z1,z2,z5,z6,z986]),(0,[z0,z1,z220,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z987]),(0,[z0,z1,z2,z4,z5,z988])],[(0,[z0,z1,z2,z5,z6,z989]),(0,[z0,z1,z990,z4,z5,z6])],[(0,[z0,z991,z2,z4,z5,z6]),(0,[z0,z2,z4,z726,z5,z6]),(0,[z0,z1,z4,z6,z733,z283]),(0,[z0,z1,z2,z4,z418,z72]),(0,[z992,z0,z1,z2,z5,z6])],[(0,[z0,z1,z2,z993,z5,z6]),(0,[z0,z1,z786,z4,z5,z6]),(0,[z86,z0,z1,z2,z552,z6])]],
   [[(0,[z0,z994,z2,z4,z5,z6]),(0,[z0,z1,z995,z2,z5,z6]),(0,[z0,z313,z2,z5,z120,z6]),(0,[z0,z1,z2,z4,z5,z996]),(0,[z0,z2,z4,z51,z189,z72])],[(0,[z0,z1,z41,z322,z5,z6]),(0,[z0,z1,z2,z997,z5,z6])],[(0,[z14,z714,z2,z4,z5,z6]),(0,[z35,z1,z2,z154,z6,z161]),(0,[z998,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z6,z999]),(0,[z0,z2,z544,z187,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6]),(0,[z68,z13,z69,z2,z4,z5]),(0,[z382,z1,z281,z4,z5,z6]),(0,[z0,z1000,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z129,z6]),(0,[z0,z2,z4,z1001,z5,z6]),(0,[z148,z0,z2,z4,z216,z6])],[(0,[z0,z1002,z1,z2,z5,z6])],[(0,[z0,z1003,z2,z4,z5,z6]),(0,[z0,z1,z2,z273,z5,z199])],[(0,[z1004,z0,z1,z2,z5,z6]),(0,[z0,z2,z1005,z4,z5,z6]),(0,[z100,z0,z2,z4,z5,z253])],[(0,[z0,z1,z2,z1006,z5,z6]),(0,[z0,z1007,z2,z4,z5,z6]),(0,[z0,z2,z4,z149,z6,z743]),(0,[z0,z1008,z2,z4,z5,z6])]],
   [[(0,[z0,z714,z2,z4,z5,z6]),(0,[z0,z1,z2,z247,z5,z6]),(0,[z0,z333,z2,z131,z5,z6]),(0,[z0,z1,z152,z4,z6,z733]),(0,[z0,z1,z2,z4,z72,z606])],[(0,[z0,z1,z2,z1009,z5,z6]),(0,[z0,z11,z2,z369,z5,z6]),(0,[z0,z1010,z2,z4,z5,z6]),(0,[z76,z1,z2,z37,z5,z6]),(0,[z40,z1,z2,z4,z5,z783]),(0,[z87,z0,z1,z2,z5,z107])],[(0,[z0,z1,z2,z4,z5,z1011]),(0,[z0,z2,z36,z5,z571,z6]),(0,[z0,z1,z2,z88,z6,z721])],[(0,[z0,z1,z2,z4,z5,z1012])],[(0,[z1,z2,z4,z1013,z5,z6])],[(0,[z20,z0,z1,z169,z5,z6]),(0,[z0,z1,z2,z4,z5,z1014]),(0,[z0,z1,z116,z131,z5,z6]),(0,[z0,z1,z2,z5,z1015,z6])],[(0,[z0,z1,z4,z5,z6,z1016]),(0,[z0,z1,z2,z4,z5,z1017]),(0,[z35,z1,z2,z171,z154,z6]),(0,[z201,z0,z976,z4,z5,z6]),(0,[z0,z786,z25,z4,z5,z6]),(0,[z0,z1018,z2,z4,z5,z6]),(0,[z87,z0,z1,z2,z5,z772])],[(0,[z0,z1,z220,z16,z5,z6]),(0,[z340,z94,z0,z1,z2,z4]),(0,[z1019,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1020]),(0,[z94,z937,z0,z1,z2,z4])]],
   [[(0,[z68,z0,z2,z4,z36,z5]),(0,[z0,z1021,z2,z4,z5,z6]),(0,[z558,z1,z2,z37,z5,z6]),(0,[z0,z1,z4,z157,z5,z6])],[(0,[z1,z714,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z1022]),(0,[z0,z294,z2,z4,z5,z6]),(0,[z87,z0,z2,z427,z5,z6]),(0,[z0,z1,z2,z5,z772,z107])],[(0,[z0,z313,z220,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1023,z5]),(0,[z1024,z0,z1,z2,z4,z5]),(0,[z1,z2,z32,z147,z5,z6])],[(0,[z0,z1025,z2,z4,z5,z6])],[(0,[z73,z1,z41,z4,z5,z6]),(0,[z1026,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z5,z120,z772])],[(0,[z0,z1,z2,z4,z1027,z6]),(0,[z35,z1,z2,z4,z168,z6]),(0,[z0,z2,z4,z5,z950,z6]),(0,[z0,z1,z4,z5,z6,z1028]),(0,[z0,z23,z544,z4,z5,z21])],[(1,[z1,z792,z4,z5,z6]),(0,[z55,z1,z2,z16,z5,z6]),(0,[z0,z1,z2,z4,z346,z72]),(0,[z0,z1,z2,z1029,z5,z6]),(0,[z100,z0,z2,z4,z5,z189]),(0,[z269,z1,z2,z273,z5,z6]),(0,[z1,z2,z4,z5,z6,z1030])]],
   [[(0,[z0,z34,z142,z4,z5,z6]),(0,[z1031,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z6,z743]),(0,[z866,z0,z1,z2,z5,z253])],[(0,[z0,z313,z2,z4,z5,z6]),(0,[z0,z1,z2,z1032,z5,z6]),(0,[z0,z1,z2,z1033,z5,z6])],[(0,[z20,z0,z507,z4,z5,z6]),(0,[z0,z1,z2,z1034,z5,z6]),(0,[z1035,z1,z2,z4,z5,z6]),(0,[z188,z74,z1,z2,z4,z5])],[(0,[z73,z69,z2,z4,z5,z6]),(0,[z100,z430,z0,z2,z4,z5]),(0,[z0,z1,z2,z4,z1036,z6]),(0,[z0,z1037,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z850])],[(0,[z1,z281,z792,z4,z5,z6]),(0,[z0,z1,z2,z707,z5,z6]),(0,[z76,z1,z2,z707,z5,z6]),(0,[z750,z0,z2,z4,z5,z242]),(0,[z7,z1,z2,z4,z6,z752]),(0,[z40,z1,z2,z4,z275,z48]),(0,[z40,z254,z1,z2,z4,z5]),(0,[z0,z112,z25,z4,z5,z6]),(0,[z0,z1,z1038,z4,z5,z6]),(0,[z0,z1,z162,z17,z5,z6]),(0,[z0,z2,z1039,z4,z5,z6])],[(0,[z98,z0,z11,z2,z5,z6]),(0,[z0,z1040,z2,z4,z5,z6]),(0,[z1041,z0,z2,z4,z5,z6])],[(0,[z1042,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z1043]),(0,[z0,z1,z4,z5,z6,z198]),(0,[z0,z1,z2,z5,z6,z564]),(0,[z1044,z0,z1,z2,z4,z5]),(0,[z0,z333,z2,z4,z5,z199]),(0,[z0,z1,z2,z404,z5,z772])],[(0,[z0,z1,z2,z264,z5,z6]),(0,[z0,z313,z2,z37,z5,z6]),(0,[z0,z1,z1045,z4,z5,z6])]],
   [[(0,[z64,z1,z220,z16,z5,z6]),(0,[z201,z94,z0,z2,z4,z5]),(0,[z1,z32,z25,z4,z5,z6]),(0,[z0,z1,z2,z1046,z5,z6]),(0,[z1047,z1,z2,z4,z5,z6]),(0,[z87,z0,z1,z2,z5,z184]),(0,[z0,z1048,z2,z4,z5,z6])],[(0,[z0,z2,z4,z291,z5,z12])],[(0,[z0,z1,z2,z4,z1049,z6]),(0,[z0,z1,z2,z1050,z5,z6]),(0,[z201,z0,z2,z4,z5,z72]),(0,[z0,z1051,z2,z4,z5,z6]),(0,[z1052,z0,z1,z4,z5,z6])],[(0,[z76,z1,z2,z5,z6,z504]),(0,[z52,z0,z1,z959,z5,z6])],[(0,[z206,z1,z2,z4,z154,z6]),(0,[z0,z1,z2,z4,z5,z432]),(0,[z1053,z1,z2,z4,z5,z6])],[(0,[z0,z2,z4,z5,z6,z270]),(0,[z0,z313,z2,z5,z6,z99]),(0,[z1,z2,z4,z5,z10,z242]),(0,[z0,z2,z183,z5,z12,z6]),(0,[z20,z0,z1,z131,z6,z283]),(0,[z0,z1054,z2,z4,z5,z6])],[(0,[z0,z2,z25,z325,z5,z6])],[(0,[z229,z459,z1,z4,z5,z6]),(0,[z64,z1,z2,z16,z5,z6]),(0,[z0,z1,z2,z4,z5,z1055]),(1,[z0,z2,z4,z6,z743]),(0,[z0,z1,z102,z82,z5,z6]),(0,[z0,z1,z2,z88,z663,z6])]],
   [[(0,[z0,z1,z1056,z4,z5,z6])],[(0,[z0,z1,z1057,z4,z5,z6]),(0,[z530,z0,z1,z2,z6,z99]),(0,[z20,z0,z333,z4,z6,z283])],[(0,[z855,z0,z1,z4,z275,z6]),(0,[z0,z74,z2,z4,z5,z12]),(0,[z188,z259,z2,z4,z5,z6])],[(0,[z0,z1,z278,z412,z5,z6]),(0,[z0,z1,z2,z1058,z5,z6]),(0,[z0,z1,z2,z1059,z5,z6]),(0,[z0,z1,z2,z89,z6,z721])],[(0,[z0,z1,z2,z4,z1060,z6]),(0,[z68,z0,z181,z2,z4,z5]),(0,[z68,z0,z1,z140,z2,z5]),(0,[z229,z1,z41,z4,z5,z6]),(0,[z224,z0,z2,z525,z5,z6]),(1,[z0,z1,z4,z5,z850])],[(0,[z64,z1,z2,z707,z5,z6]),(0,[z1061,z0,z2,z4,z5,z6]),(0,[z1062,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z1063,z5,z6]),(0,[z0,z1,z2,z5,z6,z1064]),(0,[z1,z2,z4,z707,z5,z6]),(0,[z0,z1,z2,z4,z275,z6]),(0,[z0,z1,z2,z4,z5,z772])],[(0,[z0,z1,z281,z169,z5,z6]),(0,[z64,z505,z1,z2,z5,z6]),(0,[z0,z1,z2,z813,z5,z6]),(0,[z0,z1,z2,z4,z1065,z6]),(0,[z0,z11,z2,z726,z5,z6]),(0,[z1,z2,z4,z5,z6,z1066])]],
   [[(0,[z0,z1,z2,z1067,z5,z6]),(0,[z148,z0,z2,z183,z6,z26]),(0,[z0,z2,z1068,z4,z5,z6]),(0,[z269,z333,z2,z4,z5,z6]),(0,[z1069,z0,z1,z2,z5,z6]),(0,[z87,z0,z1,z2,z5,z417])],[(0,[z0,z1,z116,z88,z89,z6])],[(0,[z13,z69,z75,z4,z5,z6]),(0,[z98,z0,z2,z25,z5,z6]),(0,[z0,z1,z2,z4,z557,z72]),(0,[z130,z0,z2,z5,z6,z270]),(0,[z0,z1,z4,z5,z21,z376]),(0,[z22,z1,z2,z187,z5,z6]),(0,[z0,z1,z2,z4,z51,z72])],[(0,[z1070,z0,z1,z4,z5,z6]),(0,[z0,z1071,z2,z4,z5,z6]),(0,[z0,z1,z220,z88,z5,z6]),(0,[z0,z1,z1072,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z1073])],[(0,[z463,z1,z2,z4,z6,z53]),(0,[z0,z1,z2,z4,z5,z1074]),(0,[z0,z137,z2,z4,z408,z6]),(0,[z0,z1,z1075,z4,z5,z6]),(0,[z1,z2,z1076,z4,z5,z6])],[(0,[z201,z0,z2,z5,z6,z564]),(0,[z0,z11,z2,z523,z5,z6]),(0,[z100,z0,z2,z4,z5,z740]),(0,[z0,z294,z102,z82,z5,z6])],[(0,[z52,z0,z1,z4,z5,z6]),(0,[z201,z0,z1045,z4,z5,z6]),(0,[z0,z1077,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z21,z850])],[(0,[z7,z1,z2,z4,z275,z6]),(0,[z0,z181,z105,z322,z5,z6]),(0,[z0,z2,z4,z5,z6,z740]),(0,[z0,z1,z131,z17,z5,z6]),(0,[z22,z164,z2,z4,z5,z6]),(0,[z0,z2,z544,z147,z5,z6])]],
   [[(0,[z459,z92,z2,z4,z5,z6]),(0,[z1,z2,z1078,z4,z5,z6]),(0,[z0,z1,z2,z51,z213,z72])],[(0,[z0,z2,z4,z5,z6,z1079]),(0,[z0,z1,z2,z4,z1080,z5]),(0,[z224,z0,z2,z36,z5,z6]),(0,[z0,z1,z2,z273,z5,z6]),(0,[z0,z294,z2,z82,z5,z6]),(0,[z20,z0,z1,z4,z6,z97]),(0,[z133,z0,z1,z4,z5,z199]),(0,[z0,z1,z1081,z4,z5,z6])],[(0,[z0,z1,z4,z5,z6,z1082]),(0,[z0,z1,z2,z5,z6,z1083]),(0,[z1,z339,z41,z4,z5,z6]),(0,[z0,z1084,z2,z4,z5,z6]),(0,[z0,z1,z4,z1085,z5,z6])],[(0,[z0,z1,z1086,z4,z5,z6]),(0,[z0,z281,z143,z4,z5,z6]),(0,[z40,z130,z1,z2,z5,z48]),(0,[z0,z1,z2,z4,z5,z783]),(0,[z20,z0,z92,z4,z6,z283]),(0,[z20,z0,z1,z4,z199,z283]),(0,[z0,z1,z2,z1087,z5,z6])],[(0,[z13,z140,z69,z2,z5,z6]),(0,[z0,z1,z2,z1088,z5,z6]),(0,[z0,z1,z2,z4,z1089,z6]),(0,[z133,z0,z1,z5,z213,z6])],[(0,[z0,z75,z4,z5,z12,z6]),(0,[z0,z1,z2,z4,z1090,z6]),(0,[z64,z313,z2,z16,z5,z6]),(0,[z0,z1,z2,z325,z5,z6]),(0,[z109,z0,z25,z4,z5,z6]),(0,[z0,z1,z4,z657,z153,z6]),(0,[z2,z4,z5,z189,z6,z205])],[(0,[z20,z0,z1,z322,z5,z6]),(0,[z0,z156,z2,z122,z5,z6]),(0,[z0,z1,z1091,z4,z5,z6])],[(0,[z71,z459,z1,z4,z5,z6]),(0,[z0,z1,z2,z1092,z5,z6]),(0,[z133,z0,z1,z4,z5,z28]),(0,[z164,z2,z32,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z1093,z5,z6]),(0,[z0,z1094,z2,z4,z5,z6]),(0,[z0,z1,z1095,z4,z5,z6]),(0,[z0,z2,z4,z6,z743,z26]),(0,[z1096,z1,z2,z4,z5,z6]),(0,[z0,z1097,z2,z4,z5,z6])],[(0,[z0,z1,z140,z2,z5,z6]),(0,[z68,z0,z1,z2,z4,z5]),(0,[z667,z0,z25,z4,z5,z6]),(0,[z0,z2,z4,z149,z248,z6]),(0,[z0,z2,z4,z5,z12,z740]),(0,[z459,z1,z2,z131,z5,z6]),(0,[z937,z0,z1,z2,z4,z51]),(0,[z0,z1,z2,z1098,z5,z6])],[(0,[z0,z1,z2,z5,z6,z1099])],[(0,[z0,z1,z1100,z2,z4,z5]),(0,[z0,z507,z4,z153,z5,z6]),(0,[z0,z1,z2,z4,z5,z850])],[(0,[z0,z1,z2,z4,z5,z1101]),(0,[z0,z1,z2,z4,z5,z740]),(0,[z0,z1,z2,z6,z721,z99]),(0,[z133,z1,z4,z5,z6,z205])],[(0,[z0,z1,z2,z4,z1102,z6]),(0,[z0,z1,z220,z37,z5,z6]),(0,[z0,z1,z2,z4,z5,z1103]),(0,[z0,z1,z1104,z4,z5,z6])],[(0,[z0,z69,z2,z412,z5,z6]),(0,[z0,z11,z313,z2,z5,z6]),(0,[z20,z269,z1,z4,z6,z283])],[(0,[z0,z1,z2,z4,z5,z1105]),(0,[z0,z2,z299,z122,z5,z6]),(0,[z0,z164,z2,z147,z5,z6])]],
   [[(0,[z64,z66,z1,z2,z5,z6]),(0,[z1,z2,z4,z5,z6,z205]),(0,[z9,z1,z513,z2,z4,z5]),(0,[z0,z1,z101,z4,z5,z6]),(0,[z1106,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z427,z5,z6]),(0,[z0,z1,z4,z5,z6,z733])],[(0,[z0,z1,z2,z1107,z5,z6]),(0,[z0,z1,z4,z153,z6,z146]),(0,[z937,z0,z1,z2,z4,z5])],[(0,[z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z559,z82,z5,z6])],[(0,[z0,z1,z220,z5,z6,z99]),(0,[z0,z1,z171,z816,z5,z6]),(0,[z0,z542,z25,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1108]),(0,[z100,z0,z167,z4,z5,z217]),(0,[z94,z0,z1,z2,z4,z381]),(0,[z0,z1,z2,z4,z5,z1109])],[(0,[z0,z1,z1110,z4,z5,z6]),(0,[z0,z1,z2,z1111,z5,z6]),(0,[z20,z0,z1,z4,z6,z363]),(0,[z1112,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1113,z6]),(0,[z1114,z0,z1,z4,z5,z6]),(0,[z22,z1,z23,z4,z5,z21])],[(0,[z0,z181,z415,z4,z5,z6]),(0,[z0,z1,z2,z1115,z5,z6])],[(0,[z0,z1,z2,z5,z6,z1116]),(0,[z0,z1,z23,z4,z5,z290]),(0,[z100,z239,z0,z2,z4,z5])]],
   [[(0,[z0,z366,z2,z264,z5,z6]),(0,[z0,z313,z2,z88,z5,z6]),(0,[z0,z1,z101,z4,z5,z72]),(0,[z0,z1117,z2,z4,z5,z6])],[(0,[z1118,z0,z1,z2,z5,z6]),(0,[z87,z0,z1,z2,z5,z329]),(0,[z0,z1,z2,z708,z5,z6]),(0,[z20,z0,z143,z4,z5,z6])],[(0,[z55,z1,z41,z4,z5,z6]),(0,[z0,z333,z2,z4,z5,z6]),(0,[z0,z1,z697,z4,z153,z6])],[(0,[z0,z1119,z2,z4,z5,z6]),(0,[z1120,z1,z2,z4,z5,z6]),(1,[z0,z2,z4,z5,z740])],[(0,[z223,z94,z0,z1,z2,z4])],[(0,[z0,z1,z1121,z4,z5,z6]),(0,[z0,z2,z4,z5,z12,z253]),(0,[z0,z164,z2,z187,z5,z6])],[(0,[z0,z328,z105,z4,z5,z6]),(0,[z0,z1,z2,z4,z6,z752]),(0,[z1,z2,z4,z5,z6,z1122]),(0,[z0,z2,z122,z726,z5,z6])],[(0,[z0,z575,z2,z122,z5,z6]),(0,[z0,z2,z4,z5,z189,z6]),(0,[z0,z1,z116,z4,z5,z6]),(0,[z459,z1,z2,z4,z5,z199]),(0,[z188,z1,z2,z5,z213,z6])]],
   [[(0,[z0,z1,z481,z82,z5,z6]),(0,[z0,z1,z2,z4,z5,z253])],[(0,[z1,z2,z32,z4,z5,z6]),(0,[z0,z1,z1123,z4,z5,z6]),(0,[z0,z137,z2,z4,z149,z253]),(0,[z0,z1,z315,z17,z5,z6])],[(0,[z0,z1,z2,z5,z6,z161]),(0,[z0,z1,z2,z4,z1124,z6]),(0,[z614,z0,z2,z36,z5,z6]),(0,[z459,z1,z4,z17,z5,z6]),(0,[z0,z1,z2,z273,z5,z432])],[(0,[z40,z1,z2,z4,z5,z549]),(0,[z1,z2,z4,z1125,z5,z6]),(0,[z188,z78,z1,z2,z5,z6])],[(0,[z104,z1,z2,z4,z5,z10])],[(0,[z229,z366,z41,z4,z5,z6]),(0,[z0,z1126,z2,z4,z5,z6]),(0,[z1,z2,z41,z4,z275,z6]),(0,[z0,z1,z2,z4,z267,z72]),(0,[z0,z1,z1127,z4,z5,z6])],[(0,[z0,z2,z4,z1128,z5,z6]),(0,[z35,z1,z2,z4,z6,z752])],[(0,[z1129,z0,z1,z2,z5,z6]),(0,[z0,z1,z1130,z4,z5,z6]),(0,[z188,z1,z2,z4,z5,z242]),(0,[z40,z1,z2,z5,z564,z48]),(0,[z0,z437,z25,z4,z5,z6])]],
   [[(0,[z0,z34,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1131]),(0,[z0,z1,z281,z322,z5,z6]),(0,[z0,z1132,z2,z4,z5,z6])],[(0,[z0,z2,z4,z5,z12,z447]),(0,[z0,z2,z1133,z4,z5,z6]),(0,[z0,z11,z1,z220,z5,z6]),(0,[z1134,z1,z2,z4,z5,z6])],[(0,[z0,z1135,z2,z4,z5,z6]),(0,[z0,z1,z1136,z4,z5,z6]),(0,[z0,z1,z2,z5,z6,z1137]),(0,[z0,z1138,z2,z4,z5,z6]),(0,[z0,z2,z404,z427,z5,z120])],[],[(1,[z714,z2,z4,z5,z6]),(0,[z71,z1,z2,z4,z275,z6]),(0,[z0,z1139,z2,z4,z5,z6]),(0,[z100,z0,z2,z4,z5,z648])],[(0,[z0,z1,z2,z5,z760,z242]),(0,[z40,z1,z2,z4,z5,z242])],[(0,[z0,z1,z2,z4,z1140,z5]),(0,[z1,z2,z4,z5,z783,z48]),(0,[z0,z92,z2,z131,z5,z6]),(0,[z0,z1,z4,z5,z850,z28]),(0,[z0,z1,z2,z89,z533,z6])],[(0,[z223,z538,z0,z1,z2,z4]),(0,[z0,z1,z2,z1141,z5,z6]),(0,[z100,z0,z2,z4,z5,z217]),(0,[z22,z1,z2,z147,z5,z6]),(0,[z1,z4,z5,z111,z6,z205])]],
   [[(0,[z0,z1,z2,z1142,z4,z6]),(0,[z0,z1,z2,z1143,z5,z6]),(0,[z0,z1144,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z6,z1145]),(0,[z0,z1,z2,z4,z5,z1146])],[(0,[z31,z1,z2,z16,z5,z6]),(0,[z1147,z0,z1,z4,z5,z6]),(0,[z35,z1,z2,z4,z154,z6]),(0,[z0,z1,z4,z51,z111,z72])],[(0,[z22,z1,z2,z4,z5,z6]),(0,[z0,z1148,z2,z4,z5,z6]),(0,[z1149,z1,z2,z4,z5,z6]),(0,[z148,z0,z2,z4,z6,z26]),(0,[z259,z0,z2,z5,z213,z6])],[(0,[z188,z1,z2,z4,z6,z53]),(0,[z0,z1,z23,z187,z5,z21])],[(0,[z0,z831,z2,z4,z5,z6]),(0,[z0,z294,z2,z17,z5,z6])],[(0,[z524,z0,z1,z17,z5,z6]),(0,[z133,z0,z1,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z1150])],[(0,[z0,z1,z2,z1151,z5,z6])],[(0,[z0,z1,z2,z1152,z5,z6]),(0,[z1153,z0,z1,z2,z4,z5]),(0,[z0,z1,z170,z82,z5,z6]),(0,[z0,z1154,z2,z4,z5,z6]),(0,[z201,z130,z0,z2,z5,z6]),(0,[z0,z1,z2,z726,z5,z6]),(0,[z148,z0,z2,z247,z6,z26]),(0,[z0,z1,z4,z5,z1155,z6]),(1,[z0,z1,z736,z5,z6]),(0,[z0,z2,z1156,z4,z5,z6]),(0,[z20,z0,z1,z4,z6,z283])]],
   [[(0,[z100,z0,z2,z4,z5,z509]),(0,[z0,z1,z2,z4,z1157,z6]),(0,[z0,z105,z786,z4,z5,z6]),(0,[z0,z1,z2,z1158,z5,z6]),(0,[z0,z164,z23,z4,z5,z21]),(0,[z0,z870,z2,z4,z5,z6])],[(0,[z0,z507,z2,z4,z5,z6]),(0,[z1159,z1,z2,z4,z5,z6]),(0,[z0,z1,z5,z111,z213,z6])],[(0,[z0,z1,z75,z3,z5,z6]),(0,[z378,z79,z2,z4,z5,z6]),(0,[z0,z139,z2,z404,z5,z120])],[(0,[z0,z1,z2,z4,z5,z1160]),(0,[z0,z2,z393,z36,z5,z6]),(0,[z0,z333,z2,z4,z5,z432]),(0,[z0,z1161,z2,z4,z5,z6])],[(0,[z0,z1162,z2,z4,z5,z6]),(0,[z0,z1,z2,z1163,z5,z6])],[(0,[z100,z0,z75,z4,z5,z6]),(0,[z98,z0,z2,z36,z5,z6]),(0,[z0,z1,z140,z455,z2,z5]),(0,[z350,z0,z2,z36,z5,z6]),(0,[z1164,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1165,z6])],[(0,[z0,z1,z1166,z4,z5,z6]),(0,[z0,z1,z1167,z4,z5,z6]),(0,[z459,z1,z105,z4,z5,z6]),(0,[z195,z0,z1,z4,z5,z199]),(0,[z0,z4,z5,z111,z189,z6])],[(0,[z701,z0,z25,z4,z5,z6]),(0,[z0,z1,z2,z1168,z5,z6]),(0,[z0,z1169,z2,z4,z5,z6]),(0,[z100,z0,z2,z183,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 539) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 539).take 542) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1081).take 49) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1130)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [539, 542, 49] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 124).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 124).take 132).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [124, 132] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_nil pcend))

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

end PEqualNP.Outside.L_meta_88547

theorem PEqualNP.Outside.L_meta_88547 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008372970 * 2 ^ 32 + 3974162432) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008372970 * 2 ^ 32 + 3974162432) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_88547.solve