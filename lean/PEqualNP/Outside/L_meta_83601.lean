import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83601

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
  Nat.testBit (3939035328 * 2 ^ 32 + 3938500800) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x225138e3be0dbccc#64 ++ 0x74f3f9e7fe1ffccc#64 : BitVec 128),
   (0x800483685aa38555#64 ++ 0xfffc8ff87fe38fff#64 : BitVec 128),
   (0x003b0c15855c0aaa#64 ++ 0xbfff0e1f87fc0fff#64 : BitVec 128),
   (0x112ed01ee876d0f0#64 ++ 0x597ff01ff87ff0f0#64 : BitVec 128),
   (0x08cfefa0007b6f00#64 ++ 0x1e5fffe0007fff00#64 : BitVec 128),
   (0x07cfffdf77800000#64 ++ 0x606fffffff800000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [14, 12]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x003b0c15855c0aaa 0xbfff0e1f87fc0fff

def z1 : W := mkw 0x07cfffdf77800000 0x606fffffff800000

def z2 : W := mkw 0x08cfefa0007b6f00 0x1e5fffe0007fff00

def z3 : W := mkw 0x22512ce116092e0c 0x26800fe006000f0c

def z4 : W := mkw 0x225138e3be0dbccc 0x74f3f9e7fe1ffccc

def z5 : W := mkw 0x800483685aa38555 0xfffc8ff87fe38fff

def z6 : W := mkw 0x010ed01e60724000 0x587ff01ff87ff000

def z7 : W := mkw 0x8000002008238555 0x9f90000000638fff

def z8 : W := mkw 0x024138c336000000 0x6063f9e7fe000000

def z9 : W := mkw 0x112ec01c40724030 0x090c001800600030

def z10 : W := mkw 0x112ed01ee876d0f0 0x597ff01ff87ff0f0

def z11 : W := mkw 0x19efefbc407b6f30 0x1f5ffff8007fff30

def z12 : W := mkw 0x00001002a80490c0 0x5073f007f81ff0c0

def z13 : W := mkw 0x07cfff9f65800000 0x000f761f81800000

def z14 : W := mkw 0x225128e116092c0c 0x248009e006000c0c

def z15 : W := mkw 0x88cfefa840fb6f11 0x9f5ffff801ffff33

def z16 : W := mkw 0x200000208805b4c4 0x10100000001ff0c0

def z17 : W := mkw 0x0004800848228050 0x597c8018786380f0

def z18 : W := mkw 0x004128a000092c00 0x1453f9e0001ffc00

def z19 : W := mkw 0x08cfef8000724300 0x0a4fffe000600300

def z20 : W := mkw 0x20100000880490cc 0x00800000000000cc

def z21 : W := mkw 0x07cef3de72800000 0x406ff1fff8000000

def z22 : W := mkw 0x00110801840c0888 0x34f30807861c0ccc

def z23 : W := mkw 0x225138e3be0dbccc 0xffffffffffffffff

def z24 : W := mkw 0x20100020880dbccc 0x14900000001ffccc

def z25 : W := mkw 0x00000000880490c0 0x10100000001ff0c0

def z26 : W := mkw 0x06c12fc117800000 0x20000fe007800000

def z27 : W := mkw 0x004138a2a80dbcc0 0x5473f9e7f81ffcc0

def z28 : W := mkw 0x22101043be0490cc 0x60a00007fe0000cc

def z29 : W := mkw 0x0004832000230500 0x1e5c8fe000638f00

def z30 : W := mkw 0x88cfefe85afbef55 0xfffffff87fffffff

def z31 : W := mkw 0x004128e01a09ac44 0x74f3f9e07e1ffccc

def z32 : W := mkw 0x07c4f3ca72800000 0x4063f1e7f8000000

def z33 : W := mkw 0x08c12ca000092e00 0x1453f9e0001ffc00

def z34 : W := mkw 0x07cfffdf77800000 0x4003f1e7f8000000

def z35 : W := mkw 0x08cfefa0007b6f00 0xbffffff807ffffff

def z36 : W := mkw 0x17efffdf77f24030 0x696fffffffe00030

def z37 : W := mkw 0xa0100020882fbddd 0x9f900000007fffff

def z38 : W := mkw 0xa244b3ea7aa3b555 0x4000f1e07803f000

def z39 : W := mkw 0x012ed01ee85490e0 0x597ff01ff87ff0f0

def z40 : W := mkw 0x07c4f3ca72800000 0x4000f1e078000000

def z41 : W := mkw 0x07cfffdf77800000 0xffffffffffe00fff

def z42 : W := mkw 0x0000000000000000 0xbffc0e1807e00fff

def z43 : W := mkw 0x000f8f5d57800000 0x606f8fffff800000

def z44 : W := mkw 0x112a501ee876d0f0 0x5933701ff87ff0f0

def z45 : W := mkw 0x19aec71c40724330 0x0b0c061800600330

def z46 : W := mkw 0x0000002000010400 0x145089e000038c00

def z47 : W := mkw 0x10200020887ffcf0 0x1d100000007ffcf0

def z48 : W := mkw 0x000000601a018444 0x74f089e07e038ccc

def z49 : W := mkw 0x0045aba0002b2d00 0x1e5fffe0007fff00

def z50 : W := mkw 0xa255bbebfeafbddd 0xffffffffffffffff

def z51 : W := mkw 0x00000020880dbcc0 0x14100000001ffcc0

def z52 : W := mkw 0x800000485a808055 0xe1a000187f8000ff

def z53 : W := mkw 0x9124937efaa795f5 0xfffc8fffffe38fff

def z54 : W := mkw 0x003b0c759f5d8eee 0xffff8fffffff8fff

def z55 : W := mkw 0x06c13fc337800000 0x6063ffe7ff800000

def z56 : W := mkw 0x074138cb76800000 0x6063f9e7fe000000

def z57 : W := mkw 0x802f8f5d57f20333 0xeb6f8fffffe00333

def z58 : W := mkw 0x074138df77800000 0x6063f9ffff800000

def z59 : W := mkw 0x30300020887ffcfc 0x1d900000007ffcfc

def z60 : W := mkw 0x112a5016a05450a0 0x00037007801c7000

def z61 : W := mkw 0x0fcfffdf77f24300 0x6a6fffffffe00300

def z62 : W := mkw 0x27dfffdf77882808 0x606fffffff800000

def z63 : W := mkw 0x08fb6c95855c6aaa 0xbfff7e1f87fc7fff

def z64 : W := mkw 0x08cfffa2a87fffc0 0x5e7fffe7f87fffc0

def z65 : W := mkw 0x07cb7c9725000000 0x0003700780000000

def z66 : W := mkw 0x07cfffdf77800000 0x707fffffff9ff000

def z67 : W := mkw 0x07efffdf77d00222 0xeb6fffffffe00333

def z68 : W := mkw 0x004b2ca000592e00 0x1e5fffe0007fff00

def z69 : W := mkw 0x00058b4956800000 0x606f8fffff800000

def z70 : W := mkw 0x15aec71c41f24030 0x090c061801e00030

def z71 : W := mkw 0x0041288000000000 0x1053f9e0001ff000

def z72 : W := mkw 0x024138c3be0490c0 0x7073f9e7fe1ff0c0

def z73 : W := mkw 0x0000000008008040 0x50708000780380c0

def z74 : W := mkw 0x8004836852a30515 0xaf8c0ff807e00f3f

def z75 : W := mkw 0x00001062ba0594c4 0x74f3f9e7fe1ffccc

def z76 : W := mkw 0x010ed35e72800000 0x606fffffff800000

def z77 : W := mkw 0x22513ce3bf0dbccc 0x74f3ffe7ff9ffccc

def z78 : W := mkw 0x005128a1840d2c88 0x34f3f9e7861ffccc

def z79 : W := mkw 0x225030a2a80dbccc 0x14907000001ffccc

def z80 : W := mkw 0x010ed01e60000000 0x406ff01ff8000000

def z81 : W := mkw 0x11efff9ee876d0f0 0x597ffffff87ff0f0

def z82 : W := mkw 0x11aec71c40724030 0x090c061800600030

def z83 : W := mkw 0x0700105f77800000 0x6020001fff800000

def z84 : W := mkw 0x07cfffdf77f24000 0x787ffffffffff000

def z85 : W := mkw 0x024030c232000000 0x4000f1e078000000

def z86 : W := mkw 0x0000100228009040 0x4000f0007803f000

def z87 : W := mkw 0x912a5376b2d555a5 0xa6837fe7879c7f0f

def z88 : W := mkw 0x112ec01cc876d0f0 0x191c0018007ff0f0

def z89 : W := mkw 0x8045abe85aabad55 0xfffffff87fffffff

def z90 : W := mkw 0x088ec70000724300 0x0a0c060000600300

def z91 : W := mkw 0x058ec71c41800000 0x000c061801800000

def z92 : W := mkw 0x10201002a876d0f0 0x5973f007f87ff0f0

def z93 : W := mkw 0x0204934b76800000 0x606c8fffff800000

def z94 : W := mkw 0x00110c0105080a0a 0xa6800e0007800f0f

def z95 : W := mkw 0x1104d00a6822d050 0x4000f0007803f000

def z96 : W := mkw 0x22101043be0490cc 0xe1a0001fff8000ff

def z97 : W := mkw 0x225138c3be0cb8c8 0x7073f9e7fe1ff0c0

def z98 : W := mkw 0x024138c336000000 0x602009e7fe000000

def z99 : W := mkw 0x27db7cf7bf0dbccc 0x74f3f9e7fe1ffccc

def z100 : W := mkw 0x06c12fe117892c00 0x24000fe007800c00

def z101 : W := mkw 0x0dcfefa840fb6f00 0x1e5fffe0007fff00

def z102 : W := mkw 0x00001002a80490c0 0x597ff01ff87ff0f0

def z103 : W := mkw 0x225138c3be0490cc 0x60e3f9e7fe0000cc

def z104 : W := mkw 0x0245b8cb76000000 0x606ff9fffe000000

def z105 : W := mkw 0x22513ce3bf0dbece 0xffffffffffffffff

def z106 : W := mkw 0x001b0c1505080a0a 0xbfff0e1f87e00fff

def z107 : W := mkw 0x00100000800c0888 0x14900000001c0ccc

def z108 : W := mkw 0x203b0c358d5dbeee 0xbfff0e1f87ffffff

def z109 : W := mkw 0x02c13fc336000000 0x6063ffe7fe000000

def z110 : W := mkw 0x22101003a4041088 0x0000000780000000

def z111 : W := mkw 0x8004832840a30511 0x9f5c8ff801e38f33

def z112 : W := mkw 0x000ec32000734500 0x1e5fffe0007fff00

def z113 : W := mkw 0x08cee3a000736500 0x0003f1e0001ff000

def z114 : W := mkw 0x112a5016a854d0e0 0x5073f007f81ff0c0

def z115 : W := mkw 0x87cfffdf77a20111 0xeb6fffffffe00333

def z116 : W := mkw 0x87efffdf77f20333 0xeb6fffffffe00333

def z117 : W := mkw 0x0d8ec71c41f24300 0x0a0c061801e00300

def z118 : W := mkw 0x10201002a80490f0 0x5173f007f81ff0f0

def z119 : W := mkw 0x19efffbee87ffff0 0x5f7ffffff87ffff0

def z120 : W := mkw 0x05bfcf1dc5dc0aaa 0xbfff0e1f87fc0fff

def z121 : W := mkw 0x084128a0007b6f00 0x1e53f9e0007fff00

def z122 : W := mkw 0x08cfef8000724300 0x1a5fffe0007ff300

def z123 : W := mkw 0x227b2c95855c2aaa 0xbfff0e1f87fc0fff

def z124 : W := mkw 0x224030e2ba05b4c4 0x5073f1e7f81ff0c0

def z125 : W := mkw 0x88cfefa840fb6f11 0xbffffff807ffffff

def z126 : W := mkw 0xa255bb8be4ae3999 0x8b0f761f81fc7333

def z127 : W := mkw 0x08c4e3a000236500 0x0000f1e00003f000

def z128 : W := mkw 0x08dfefa1057b6f0a 0xbedfffe007ffff0f

def z129 : W := mkw 0x08cee3a000736500 0x185ff1e0007ff000

def z130 : W := mkw 0x0004834852800000 0x606c8ff87f800000

def z131 : W := mkw 0x1120105efa8490f0 0x6120001fff8000f0

def z132 : W := mkw 0x002a0014805400a0 0xbfff0e1f87fc0fff

def z133 : W := mkw 0x803f8f1dc5fe0bbb 0xbfff0e1f87fc0fff

def z134 : W := mkw 0x0004834852800000 0xfffc8ff87fe00fff

def z135 : W := mkw 0x0000000000000000 0x1053f000001ff000

def z136 : W := mkw 0x07dfffdf77880a0a 0x606fffffff800000

def z137 : W := mkw 0x02513cc337080a0a 0xe6e3ffe7ff800f0f

def z138 : W := mkw 0x07cb7cd737000000 0x606fffffff800000

def z139 : W := mkw 0x28dfefa0007b6f0c 0x1edfffe0007fff0c

def z140 : W := mkw 0x024138e33e018444 0x74f3f9e7fe038ccc

def z141 : W := mkw 0xa8100020887fffdd 0x9f900000007fffff

def z142 : W := mkw 0x002b0c1401580a22 0x9f5f0e1801fc0f33

def z143 : W := mkw 0x220010423a009044 0x4000000078000000

def z144 : W := mkw 0x88300020887fefff 0x9f900000007fffff

def z145 : W := mkw 0x08cee7a000736700 0x1a5ff7e0007ff300

def z146 : W := mkw 0x3310104bfe0490dc 0x60a00007fe0000cc

def z147 : W := mkw 0x112ed01ee80490f0 0x517ff01ff81ff0f0

def z148 : W := mkw 0x27dfffffff8dbccc 0x74ffffffff9ffccc

def z149 : W := mkw 0x08000020887fffc0 0x1e100000007fffc0

def z150 : W := mkw 0x06c13cc337000000 0x6063f9e7fe000000

def z151 : W := mkw 0x912ec31c40f24131 0x8b0c061801e00333

def z152 : W := mkw 0x08cb6c8000586a00 0x00037000001c7000

def z153 : W := mkw 0x0dcfefbc41fb6f00 0x1e5ffff801ffff00

def z154 : W := mkw 0x99c4f3ea7aa3f555 0x4000f1e07803f000

def z155 : W := mkw 0x000b0c1505000000 0x206f0e1f87800000

def z156 : W := mkw 0x07ffffdff7dc0aaa 0xfffffffffffc0fff

def z157 : W := mkw 0x00300015850400aa 0xbffc0e1f87e00fff

def z158 : W := mkw 0x17efffdf77800030 0x616fffffff800030

def z159 : W := mkw 0x07cb7cd737000000 0x6063f9e7fe000000

def z160 : W := mkw 0x8004830840a20111 0x8b0c061801e00333

def z161 : W := mkw 0x0700105fff8490c0 0x6020001fff8000c0

def z162 : W := mkw 0x912ed37efaf7d5f5 0xffffffffffffffff

def z163 : W := mkw 0x08ffefb5857f6faa 0xbfffffff87ffffff

def z164 : W := mkw 0x226a34f63b51b666 0xcb0cf7f879e3f333

def z165 : W := mkw 0x22301057bf0490ee 0x60a00007fe0000cc

def z166 : W := mkw 0x05aec71c41d00222 0x8b0c061801e00333

def z167 : W := mkw 0x110ed01e6872d050 0x587ff01ff87ff000

def z168 : W := mkw 0x002a0014805400a0 0x197f001f807c00f0

def z169 : W := mkw 0x113fdc1fed7edafa 0xfffffe1fffffffff

def z170 : W := mkw 0x00111803ac0c98c8 0x74f3f807fe1ffccc

def z171 : W := mkw 0x800483685aa38555 0x400081e078038000

def z172 : W := mkw 0x8ec12fe117892f05 0xa6800fe007800f0f

def z173 : W := mkw 0xa6d12fe117892d0d 0xa6800fe007800f0f

def z174 : W := mkw 0x87c4f3ea7aa38555 0x4000f1e078038000

def z175 : W := mkw 0x221000619e0dbccc 0x34900000061ffccc

def z176 : W := mkw 0x00cfef8000000000 0x004fffe000000000

def z177 : W := mkw 0x0fcfffff77fb6f00 0x7e7fffffffffff00

def z178 : W := mkw 0x8104d36a7aa38555 0x4000f1e078038000

def z179 : W := mkw 0x0001080000080800 0x14530800001c0c00

def z180 : W := mkw 0x1120101ee80490f0 0x5173f01ff81ff0f0

def z181 : W := mkw 0x2a9ed743be76d3cc 0x6aac0607fe6003cc

def z182 : W := mkw 0x00300015850400aa 0xa1a0001f878000ff

def z183 : W := mkw 0x22101043bf0490ce 0xe0a00007ff8000cf

def z184 : W := mkw 0x22513ce3bf0dbece 0xf6f3ffe7ff9fffcf

def z185 : W := mkw 0x08cfefa0007b6f00 0x0003f1e0001ff000

def z186 : W := mkw 0x00001002a876d0c0 0x5873f007f87ff0c0

def z187 : W := mkw 0x000ec00000724000 0x185ff000007ff000

def z188 : W := mkw 0x00cfefa000092c00 0x145fffe0001ffc00

def z189 : W := mkw 0x19aed71ee876d3f0 0x5b7ff61ff87ff3f0

def z190 : W := mkw 0x08efefb4017b6f22 0xbffffff807ffffff

def z191 : W := mkw 0x113ed01ee876d0fa 0xd9fff01ff87ff0ff

def z192 : W := mkw 0x000a1002a85490c0 0x587ff007f87ff0c0

def z193 : W := mkw 0x225138e3be0dbccc 0x7dfff9fffe7ffcfc

def z194 : W := mkw 0x0004900ae82690d0 0x597ff01ff87ff0f0

def z195 : W := mkw 0x224030e23a01b444 0x4000f1e07803f000

def z196 : W := mkw 0x024ff8c336000000 0x606ff9e7fe000000

def z197 : W := mkw 0x11201016a80490e0 0x5073f007f81ff0c0

def z198 : W := mkw 0x30300020887ffefe 0x9f900000007fffff

def z199 : W := mkw 0x22001042ba0490c4 0x40200007f80000c0

def z200 : W := mkw 0x28100020887fffcc 0x1e900000007fffcc

def z201 : W := mkw 0x08cfefa0007b6f00 0x004fffe0001ff000

def z202 : W := mkw 0x08efefb4017b6f22 0x9f5ffff801ffff33

def z203 : W := mkw 0x1104d00ae826d0d0 0x5073f007f81ff0c0

def z204 : W := mkw 0x259ec73cc98dbccc 0x149c0618019ffccc

def z205 : W := mkw 0x08cb6ca000596e00 0x1453f9e0001ffc00

def z206 : W := mkw 0x20300020885dbeee 0x9f900000007fffff

def z207 : W := mkw 0x002a041401500222 0x8b0c061801e00333

def z208 : W := mkw 0x07c5fbcb76800000 0x6063f9e7fe000000

def z209 : W := mkw 0x004128a000092c00 0x0003f1e0001ff000

def z210 : W := mkw 0x07c13fdf77800000 0x60200fffff800000

def z211 : W := mkw 0x912ed01ee876d0f5 0xd9fff01ff87ff0ff

def z212 : W := mkw 0x0001080104000000 0x2063080786000000

def z213 : W := mkw 0x027b3cd7b75c0aaa 0xfffffffffffc0fff

def z214 : W := mkw 0xa210104bfe8490dd 0xe1a0001fff8000ff

def z215 : W := mkw 0xaad12fe116892f0d 0xa6800fe007800f0f

def z216 : W := mkw 0x07fb7c97a55c0aaa 0x00037007801c0000

def z217 : W := mkw 0x08cb6ca000596e00 0x1e5fffe0007fff00

def z218 : W := mkw 0x225128e116092c0c 0x34d3f9e0061ffc0c

def z219 : W := mkw 0x112ed01e60724030 0x597ff01ff87ff030

def z220 : W := mkw 0x070ed35f77800000 0x606fffffff800000

def z221 : W := mkw 0x08c4e3a0007b6f00 0x1e10f1e0007fff00

def z222 : W := mkw 0x112ed01ee876d0f0 0x4003f007f81ff000

def z223 : W := mkw 0x0041288000000000 0x0043f9e000000000

def z224 : W := mkw 0x0000100220000000 0x4063f007f8000000

def z225 : W := mkw 0x003b0c15855c0aaa 0x00030007801c0000

def z226 : W := mkw 0x22101063be0dbccc 0x74b00007fe1ffccc

def z227 : W := mkw 0x9120105efa8490f5 0xe1a0001fff8000ff

def z228 : W := mkw 0x227b3c97a55c3aaa 0x00037007801c7000

def z229 : W := mkw 0x235ff8fffe0dbccc 0x74fff9fffe1ffccc

def z230 : W := mkw 0x22101043be0490cc 0x70f3f007fe1ff0cc

def z231 : W := mkw 0x2255bbe3be2fbdcc 0x7effffe7fe7fffcc

def z232 : W := mkw 0x088ec72000734700 0x1e5fffe0007fff00

def z233 : W := mkw 0x0884c30000224100 0x0000000000000000

def z234 : W := mkw 0x225138e3be0dbccc 0x4003f1e7f81ff000

def z235 : W := mkw 0x08000020007b6f00 0x1e100000007fff00

def z236 : W := mkw 0x16e12fc19ff6d0f0 0x39100fe007fff0f0

def z237 : W := mkw 0x05cfff9e61800000 0x406ffffff9800000

def z238 : W := mkw 0x337fe8fd567b6c3c 0x2d8c09f806600c3c

def z239 : W := mkw 0x337ff8fffe7ffcfc 0x7dfff9fffe7ffcfc

def z240 : W := mkw 0x00001002a80490c0 0x40200007f80000c0

def z241 : W := mkw 0x058ed71e61800000 0x406ff61ff9800000

def z242 : W := mkw 0x000000601a018444 0xfffc8ff87fe38fff

def z243 : W := mkw 0x004128a000092c00 0xbffffff807ffffff

def z244 : W := mkw 0x0200104336000000 0x60200007fe000000

def z245 : W := mkw 0x0000004012000000 0x606089e07e000000

def z246 : W := mkw 0x07cfffff77892c00 0x747fffffff9ffc00

def z247 : W := mkw 0x2a5128e116092f0c 0x268009e006000f0c

def z248 : W := mkw 0x26d12fe117892c0c 0x24800fe007800c0c

def z249 : W := mkw 0x1120101ee80490f0 0x4120001ff80000f0

def z250 : W := mkw 0x333ed05ffe76d0fc 0x79fff01ffe7ff0fc

def z251 : W := mkw 0x000ed002a876d0c0 0x587ff007f87ff0c0

def z252 : W := mkw 0x227138e3be0dbcee 0xf5f3f9e7fe1ffcff

def z253 : W := mkw 0x112ed41ee976d2f2 0xdb7ff61ff9fff3f3

def z254 : W := mkw 0x227b2cf5975d2eae 0xbfff0fff87fc0fff

def z255 : W := mkw 0x224138e23a09bc44 0x5453f9e0781ffc00

def z256 : W := mkw 0x26d13fe3bf8dbccc 0x74f3ffe7ff9ffccc

def z257 : W := mkw 0x87cb7cb72d238555 0x9f93700780638fff

def z258 : W := mkw 0x1fefffdf77f24330 0x6b6fffffffe00330

def z259 : W := mkw 0x88cb6cc85ad8ea55 0xe1a370187f9c70ff

def z260 : W := mkw 0x0000100ae80490d0 0x5173f01ff81ff0f0

def z261 : W := mkw 0x012ed01ee07640a0 0x597ff01ff87ff0f0

def z262 : W := mkw 0x004128a000092c00 0x1e5fffe0007fff00

def z263 : W := mkw 0x2adfffe3be7fffcc 0x7effffe7fe7fffcc

def z264 : W := mkw 0x0ed12fe117892f0a 0xa6800fe007800f0f

def z265 : W := mkw 0x20100000800c3888 0x00000000001c7000

def z266 : W := mkw 0x8004834852a20111 0xeb6c8ff87fe00333

def z267 : W := mkw 0x08efefa0007b6f22 0x9f5fffe0007fff33

def z268 : W := mkw 0x224138e33e01b444 0x6063f9e7fe03f000

def z269 : W := mkw 0x07cfffde72800000 0x406ffffff8000000

def z270 : W := mkw 0x08cfefa0007b6f00 0x0a0ff7e0007ff300

def z271 : W := mkw 0x1defefbc41fb6f30 0x1f5ffff801ffff30

def z272 : W := mkw 0xa204936a7aa39555 0x400081e078038000

def z273 : W := mkw 0x002a1016a85490e0 0x597ff01ff87ff0f0

def z274 : W := mkw 0x18200020887ffff0 0x1f100000007ffff0

def z275 : W := mkw 0xa0100020882795dd 0x9f90000000638fff

def z276 : W := mkw 0x0ffb7c97a55c6aaa 0x00037007801c7000

def z277 : W := mkw 0x07cfffcb76800000 0x606fffe7fe000000

def z278 : W := mkw 0x07efffdf77d00222 0xffffffffffe00fff

def z279 : W := mkw 0x07cfffdf77800000 0xe1efffffff8000ff

def z280 : W := mkw 0x004fe88000724000 0x185ff9e0007ff000

def z281 : W := mkw 0x08c12fa000092f00 0x06000fe000000f00

def z282 : W := mkw 0xa25138ebfe8dbcdd 0xf5f3f9ffff9ffcff

def z283 : W := mkw 0x003b0c15855c0aaa 0xafac0e1f87e00fff

def z284 : W := mkw 0x28100020882ffdcc 0x14900000001ffccc

def z285 : W := mkw 0x00001002a80490c0 0x4003f007f81ff000

def z286 : W := mkw 0x024138e336092c00 0x7473f9e7fe1ffc00

def z287 : W := mkw 0xa2513be3be8dbdcd 0xf6f3ffe7ff9fffcf

def z288 : W := mkw 0x102000208877d5f0 0x1f100000007ffff0

def z289 : W := mkw 0x0fcfffdf77d86a00 0x606fffffff9c7000

def z290 : W := mkw 0x10001002a826d0d0 0x5073f007f81ff0c0

def z291 : W := mkw 0x112ed01ee876d0f0 0xfffffe1fffffffff

def z292 : W := mkw 0x004128a0007b6c00 0x1c53f9e0007ffc00

def z293 : W := mkw 0x8000036012810505 0xa6800fe007800f0f

def z294 : W := mkw 0x07cfffdf77800000 0x404fffe7f8000000

def z295 : W := mkw 0x000b0c1505580a00 0xbfff0e1f87fc0fff

def z296 : W := mkw 0x024138e3be0594c4 0x74f3f9e7fe1ffccc

def z297 : W := mkw 0x000480685a238454 0x7dfc89f87e638cfc

def z298 : W := mkw 0x9104d36a7aa3d555 0x4000f1e07803f000

def z299 : W := mkw 0x07dfffdf77880808 0x64efffffff800c0c

def z300 : W := mkw 0x02001043be0490c0 0x60200007fe0000c0

def z301 : W := mkw 0x87cfffff7fa38555 0xffffffffffe38fff

def z302 : W := mkw 0x034ff8df76000000 0x606ff9fffe000000

def z303 : W := mkw 0x3330105ffe0490fc 0x61a0001ffe0000fc

def z304 : W := mkw 0x22512ce117092e0e 0xa6800fe007800f0f

def z305 : W := mkw 0x07c5fbcb76800000 0x606fffffff800000

def z306 : W := mkw 0x80300020887f8fff 0x9f900000007f8fff

def z307 : W := mkw 0x902000208877d5f5 0x9f900000007fffff

def z308 : W := mkw 0x004fe8a0007b6c00 0x1c5ff9e0007ffc00

def z309 : W := mkw 0x803f8f7ddfff8fff 0xffff8fffffff8fff

def z310 : W := mkw 0x17efffdffff6d0f0 0x797ffffffffff0f0

def z311 : W := mkw 0x2710105fff8490cc 0x60a0001fff8000cc

def z312 : W := mkw 0x00300020885d8eee 0x9f900000007f8fff

def z313 : W := mkw 0xa00483685aa3b555 0xfffc8ff87fe3ffff

def z314 : W := mkw 0x201000609a0dbccc 0x74f089e07e1ffccc

def z315 : W := mkw 0x112a5016a876d0f0 0x5973f007f87ff0f0

def z316 : W := mkw 0x003b0c15855c0aaa 0xbffffe1f87ffffff

def z317 : W := mkw 0x025138c3b60c0888 0x74f3f9e7fe1c0ccc

def z318 : W := mkw 0x112ed01ee876d0f0 0xdb7ff61ff9fff3f3

def z319 : W := mkw 0x112ed01ee876d0f0 0x5073f007f81ff0c0

def z320 : W := mkw 0x225128e19e0dbccc 0x349009e0061ffccc

def z321 : W := mkw 0x102000008876d0f0 0x19100000007ff0f0

def z322 : W := mkw 0x07c4f3df77800000 0x6020f1ffff800000

def z323 : W := mkw 0x1320105ffe0490f0 0x6120001ffe0000f0

def z324 : W := mkw 0x004128a000092c00 0x040009e000000c00

def z325 : W := mkw 0x20100020885dbecc 0x1e900000007fffcc

def z326 : W := mkw 0x003b1c17ad5c9aea 0xfffffe1fffffffff

def z327 : W := mkw 0x000ed002a80490c0 0x507ff007f81ff0c0

def z328 : W := mkw 0x275138ffff8dbccc 0x74f3f9ffff9ffccc

def z329 : W := mkw 0x084fe8a0007b6f00 0x1e5ff9e0007fff00

def z330 : W := mkw 0x02cfffc336000000 0x606fffe7fe000000

def z331 : W := mkw 0x112ed01ee876d0f0 0xf9fff01ffffff0ff

def z332 : W := mkw 0x136ff8df76724030 0x696ff9fffe600030

def z333 : W := mkw 0x912ec33cc8f7d5f5 0x9f9c061801ffffff

def z334 : W := mkw 0xa255abe956ab2d1d 0xaf8c0ff807e00f3f

def z335 : W := mkw 0x22301057be0490ec 0x61a0001ffe0000fc

def z336 : W := mkw 0x010ed01ee80490c0 0x507ff01ff81ff0c0

def z337 : W := mkw 0x225030e2ba0dbccc 0x5490f1e0781ffccc

def z338 : W := mkw 0x26d12fe117892e0e 0xa6800fe007800f0f

def z339 : W := mkw 0x225030e3be05b4cc 0x60a0f1e7fe03f0cc

def z340 : W := mkw 0x17cfffdf77805000 0x606fffffff807000

def z341 : W := mkw 0x002a1416a95492e2 0xdb7ff61ff9fff3f3

def z342 : W := mkw 0x027b3c97a55c0aaa 0x00037007801c0000

def z343 : W := mkw 0x30300020880dbcfc 0x15900000001ffcfc

def z344 : W := mkw 0x024b3cd737000000 0x606fffffff800000

def z345 : W := mkw 0x225138e3be0dbccc 0x5493f1e7f81ffccc

def z346 : W := mkw 0x19efff9e60724330 0x4b6ffffff8600330

def z347 : W := mkw 0x000b0c1505000000 0xbfff0e1f87e00fff

def z348 : W := mkw 0x07cfffdf77d04000 0x606fffffff9c7000

def z349 : W := mkw 0x80000020882795d5 0x9f900000007fffff

def z350 : W := mkw 0x19e13fbee80dbff0 0x47200ffff8000ff0

def z351 : W := mkw 0x00300000805c0aaa 0x9f900000007c0fff

def z352 : W := mkw 0x07cb3fdf77800000 0x606f0fffff800000

def z353 : W := mkw 0x06cfafdd57800000 0x606f8fffff800000

def z354 : W := mkw 0x112ed31ee876d1f0 0x5b7ff61ff87ff3f0

def z355 : W := mkw 0x225128e1960d2c8c 0x34f309e7861c0ccc

def z356 : W := mkw 0x0ccfefa001fb6f00 0x1e5fffe001ffff00

def z357 : W := mkw 0x08c4e3a0002b6d00 0x1410f1e0001ffc00

def z358 : W := mkw 0x9120105efa8490f5 0x4120001ff80000f0

def z359 : W := mkw 0x90248368daf7d5f5 0xfffc8ff87fffffff

def z360 : W := mkw 0x002b0c1505500222 0xbfff0e1f87e00fff

def z361 : W := mkw 0x00001002a0041080 0x00037007801c7000

def z362 : W := mkw 0x08bb4c15855c4aaa 0xbfff0e1f87fc0fff

def z363 : W := mkw 0x225138e3be0dbece 0xf6f3f9e7fe1fffcf

def z364 : W := mkw 0xa0148368daafbddd 0xfffc8ff87fffffff

def z365 : W := mkw 0x003a0415855402aa 0xbffc0e1f87e00fff

def z366 : W := mkw 0x0000006012010404 0x248009e006000c0c

def z367 : W := mkw 0xa255abe95eabad5d 0xfffc8ff87fe38fff

def z368 : W := mkw 0x22111843be0490cc 0x60e30807fe0000cc

def z369 : W := mkw 0x07dfffdf77880a0a 0xe6efffffff800f0f

def z370 : W := mkw 0x024138c336000000 0x606fffffff800000

def z371 : W := mkw 0x22dfffe3be0dbccc 0x74ffffe7fe1ffccc

def z372 : W := mkw 0x225138e336092c0c 0x64e3f9e7fe000c0c

def z373 : W := mkw 0x8244b3ea7aa38555 0x4000f1e078038000

def z374 : W := mkw 0x87cfffdf77800101 0xe26fffffff800303

def z375 : W := mkw 0x08dfefa1057b6f0a 0xbffffff807ffffff

def z376 : W := mkw 0xa0148328c8afbddd 0x9f9c061801ffffff

def z377 : W := mkw 0x00110801840c0888 0xbfff0e1f87fc0fff

def z378 : W := mkw 0xa230105fff8490ff 0xe1a0001fff8000ff

def z379 : W := mkw 0x0f00107f77fb6f00 0x7e30001fffffff00

def z380 : W := mkw 0xa25138e3be2fbddd 0xfff3f9e7fe7fffff

def z381 : W := mkw 0x003b4c15855c4aaa 0xbfff7e1f87fc7fff

def z382 : W := mkw 0xa25138e3be8dbccd 0xf4f3f9e7ff9ffccf

def z383 : W := mkw 0x0ecfefe117fb6f00 0x3e5fffe007ffff00

def z384 : W := mkw 0x08cb6fa000596f00 0x1653ffe0001fff00

def z385 : W := mkw 0x1124d00ae876d0f0 0x5973f007f87ff0f0

def z386 : W := mkw 0x2afb7c97a55c7aaa 0x00037007801c7000

def z387 : W := mkw 0x26d12be116892c0c 0x248009e006000c0c

def z388 : W := mkw 0x00cfefdd57800000 0x606fffffff800000

def z389 : W := mkw 0x0045e8a0002b6c00 0x1453f9e0001ffc00

def z390 : W := mkw 0x024138c336000000 0x7073f9e7fe1ff000

def z391 : W := mkw 0x17efffdf77f24030 0x797ffffffffff030

def z392 : W := mkw 0x0000000080040080 0xbfff0e1f87fc0fff

def z393 : W := mkw 0x07cef7de73800000 0x406ff7fff9800000

def z394 : W := mkw 0x225138c336082808 0x6063f9e7fe000000

def z395 : W := mkw 0x8004830840a20111 0x0000000000000000

def z396 : W := mkw 0x112ed01e60724030 0x496ff01ff8600030

def z397 : W := mkw 0x28100020885dfecc 0x14900000001ffccc

def z398 : W := mkw 0x19eef3bee877f5f0 0x597ff1fff87ff0f0

def z399 : W := mkw 0x8004834852a20111 0xfffc8ff87fe00fff

def z400 : W := mkw 0x07c4f3de72800000 0x4020f1fff8000000

def z401 : W := mkw 0x0ec12fe117892f00 0x26000fe007800f00

def z402 : W := mkw 0x05cfef9c41800000 0x004ffff801800000

def z403 : W := mkw 0x1124901ee82690f0 0x597ff01ff87ff0f0

def z404 : W := mkw 0x0fcfffdf77f24300 0x7a7ffffffffff300

def z405 : W := mkw 0x098ec71c40724300 0x0a0c061800600300

def z406 : W := mkw 0x1720105fff8490f0 0x6120001fff8000f0

def z407 : W := mkw 0x08c4e3a0007b6f00 0x0000f1e0001ff000

def z408 : W := mkw 0x116fe8bc407b6c30 0x1d5ff9f8007ffc30

def z409 : W := mkw 0x07c4f3cb76800000 0x6020f1e7fe000000

def z410 : W := mkw 0x005138a3ac0dbcc8 0x74f3f9e7fe1ffccc

def z411 : W := mkw 0x912ed31ee8f6d1f1 0xdb7ff61ff9fff3f3

def z412 : W := mkw 0x313ed03ee87ffcfc 0x5dfff01ff87ffcfc

def z413 : W := mkw 0x07ffffdf77d80a2a 0xefefffffffe00f3f

def z414 : W := mkw 0x112ed01ee876d2f2 0xdb7ff01ff87ff3f3

def z415 : W := mkw 0x205128a0880dbccc 0x14d3f9e0001ffccc

def z416 : W := mkw 0x225138c3b60c3888 0x6063f9e7fe1c7000

def z417 : W := mkw 0x0700135f77800000 0x60200fffff800000

def z418 : W := mkw 0x0245bbcb76800000 0x606fffffff800000

def z419 : W := mkw 0x000b0c0000580a00 0x1e5f0e00007c0f00

def z420 : W := mkw 0x19cfefa8407b6f10 0x1e5fffe0007fff00

def z421 : W := mkw 0x17efffdf77f24232 0xeb6fffffffe00333

def z422 : W := mkw 0x07cfffdf77800000 0x74ffffffff800ccc

def z423 : W := mkw 0x225128e116092c0c 0xa6800fe007800f0f

def z424 : W := mkw 0x15aed71ee9f6d0f0 0x597ff61ff9fff0f0

def z425 : W := mkw 0x01cfff9e60000000 0x406ffffff8000000

def z426 : W := mkw 0x08c12fa000092f00 0x1653ffe0001fff00

def z427 : W := mkw 0x227b3cf7bf5dbeee 0xffffffffffffffff

def z428 : W := mkw 0x802e871c41f20333 0x8b0c061801e00333

def z429 : W := mkw 0x08ffefb5057b6f2a 0xbfdffff807ffff3f

def z430 : W := mkw 0x1115dc0b6d2ada5a 0xe680fe007f83ff0f

def z431 : W := mkw 0x327138e3be7ffcfc 0x7df3f9e7fe7ffcfc

def z432 : W := mkw 0x08cfef80007a6b00 0x0a0f7600007c7300

def z433 : W := mkw 0x09cfefbc407b6f00 0x1e5ffff8007fff00

def z434 : W := mkw 0x99efefbc40fb6f31 0x9f5ffff801ffff33

def z435 : W := mkw 0x28300020887fffee 0x9f900000007fffff

def z436 : W := mkw 0x112ed01ee07650a0 0x587ff01ff87ff000

def z437 : W := mkw 0x225ff8e3be7ffccc 0x7cfff9e7fe7ffccc

def z438 : W := mkw 0x2ad13fe3be0dbfcc 0x76f3ffe7fe1fffcc

def z439 : W := mkw 0x024fbfdf77800000 0x606fffffff800000

def z440 : W := mkw 0x010ec01c40000000 0x000c001800000000

def z441 : W := mkw 0x00cfefa0007b6c00 0x1c5fffe0007ffc00

def z442 : W := mkw 0x026b3cd737500222 0xeb6fffffffe00333

def z443 : W := mkw 0x8004830848a28151 0xdb7c861879e383f3

def z444 : W := mkw 0x22513883a40c3888 0x00037007801c7000

def z445 : W := mkw 0x8004830840a20111 0xbffc0e1807e00fff

def z446 : W := mkw 0x000483485aa28050 0xfffc8ff87fe38fff

def z447 : W := mkw 0x08c5eba0002b6d00 0x1453f9e0001ffc00

def z448 : W := mkw 0x912ec71c41f24333 0x8b0c061801e00333

def z449 : W := mkw 0x87cfffdf77a20111 0xffffffffffe00fff

def z450 : W := mkw 0x313ec03cc87ffcfc 0x1d9c0018007ffcfc

def z451 : W := mkw 0x880483685aa3e555 0xfffc8ff87fe3ffff

def z452 : W := mkw 0x024138c336080800 0x7473f9e7fe1c0c00

def z453 : W := mkw 0x225128e116092c0c 0x000001e000000000

def z454 : W := mkw 0x000a001400000000 0xbfff0e1f87e00fff

def z455 : W := mkw 0x15efef9c41f24030 0x195ffff801fff030

def z456 : W := mkw 0x0ac12fe116092f00 0x26000fe006000f00

def z457 : W := mkw 0x112ed016a876d0e0 0x587ff007f87ff0c0

def z458 : W := mkw 0xb344f3ea7aa3f555 0x4000f1e07803f000

def z459 : W := mkw 0x0011080104080808 0x2480080006000c0c

def z460 : W := mkw 0x00413882a80490c0 0x5073f9e7f81ff0c0

def z461 : W := mkw 0xa25138e3be0dbdcd 0xf6f3f9e7fe1fffcf

def z462 : W := mkw 0x225138e3be0dbccc 0x64a009e7fe000ccc

def z463 : W := mkw 0x912ec33c40f34531 0x9f5ffff801ffff33

def z464 : W := mkw 0x20100020882fbdcc 0x1e900000007fffcc

def z465 : W := mkw 0x07cfffdf77880a00 0x666fffffff800f00

def z466 : W := mkw 0x08cb6c8000586a00 0x1e5f7e00007c7f00

def z467 : W := mkw 0x0dcfefbd45fb6f00 0x3e7fffff87ffff00

def z468 : W := mkw 0x1120001c40000030 0x0100001800000030

def z469 : W := mkw 0xa2512be116892d0d 0xa6800fe007800f0f

def z470 : W := mkw 0x014ff89e60000000 0x406ff9fff8000000

def z471 : W := mkw 0x22513ce3be0dbecc 0x76f3ffe7fe1fffcc

def z472 : W := mkw 0x002ec01cc876c0f0 0x597ff01ff87ff0f0

def z473 : W := mkw 0x058ec71c41f24000 0x080c061801e00000

def z474 : W := mkw 0x00c5eba000092c00 0x1453f9e0001ffc00

def z475 : W := mkw 0x07cfffdf77d00000 0x787ffffffffc0000

def z476 : W := mkw 0x225128e117092c0e 0xa48009e007800c0f

def z477 : W := mkw 0x88efefbc41fb6f33 0x9f5ffff801ffff33

def z478 : W := mkw 0x08cb6ca0007b6f00 0x1e137000007fff00

def z479 : W := mkw 0x22101063be0594cc 0x74f3f9e7fe1ffccc

def z480 : W := mkw 0x0200104336000000 0x606089e7fe000000

def z481 : W := mkw 0x8004936afaa795d5 0xffffffffffffffff

def z482 : W := mkw 0x0004830840800000 0x000c061801800000

def z483 : W := mkw 0x078ed75f77800000 0x602c061fff800000

def z484 : W := mkw 0x08cfefb5057b6f00 0x3e7fffff87ffff00

def z485 : W := mkw 0x900483685aa3d555 0xfffc8ff87fe3ffff

def z486 : W := mkw 0x1100100ae80490d0 0x5073f007f81ff0c0

def z487 : W := mkw 0x08cfefa000092f00 0x165fffe0001fff00

def z488 : W := mkw 0x912ed01ee8f6d0f1 0xd97ff01ff9fff0f3

def z489 : W := mkw 0x00200014800400a0 0xbffc0e1f87e00fff

def z490 : W := mkw 0x28dfefa0887fffcc 0x1edfffe0007fffcc

def z491 : W := mkw 0x0241388324000000 0x0003700780000000

def z492 : W := mkw 0x058ed71ee98490c0 0x507ff61ff99ff0c0

def z493 : W := mkw 0x004128a104092c00 0x3473f9e7861ffc00

def z494 : W := mkw 0x000000601a018444 0x400081e078038000

def z495 : W := mkw 0x088ec720007b6f00 0x1e1c0600007fff00

def z496 : W := mkw 0x00cfef8000724000 0x185fffe0007ff000

def z497 : W := mkw 0x2ad12fe116092f0c 0x26800fe006000f0c

def z498 : W := mkw 0x116ff8bee87ffcf0 0x5d7ff9fff87ffcf0

def z499 : W := mkw 0x024128c116000000 0x200009e006000000

def z500 : W := mkw 0x2a5138e3be7fffcc 0x7ef3f9e7fe7fffcc

def z501 : W := mkw 0x0000002008018444 0x1490000000038ccc

def z502 : W := mkw 0x0000002000092c00 0x14100000001ffc00

def z503 : W := mkw 0x313ed01ee876d0fc 0x59fff01ff87ff0fc

def z504 : W := mkw 0x112ed41ee876d2f0 0x5b7ff61ff87ff3f0

def z505 : W := mkw 0x803f8f7ddfff8fff 0x400381e7f81f8000

def z506 : W := mkw 0x810ed37e7aa38555 0xffffffffffe38fff

def z507 : W := mkw 0x024138cb76800000 0x6063f9ffff800000

def z508 : W := mkw 0x00300000805c0aaa 0x00000000001c0000

def z509 : W := mkw 0x22d12fe116092c0c 0x24800fe006000c0c

def z510 : W := mkw 0x0704935f77800000 0x606c8fffff800000

def z511 : W := mkw 0x3344f0ea7a23f454 0x4000f1e07803f000

def z512 : W := mkw 0x025138c3be0c98c8 0x74f3f9e7fe1ffccc

def z513 : W := mkw 0x22301057bf0490ee 0xe1a0001fff8000ff

def z514 : W := mkw 0x30300020885dfcec 0x14900000001ffccc

def z515 : W := mkw 0x07cef3df77800000 0x606ff1ffff800000

def z516 : W := mkw 0x0fefffdf77f24322 0xeb6fffffffe00333

def z517 : W := mkw 0x20100020880dbccc 0x34f00800061ffccc

def z518 : W := mkw 0x07cfffdfff8490c0 0x707fffffff9ff0c0

def z519 : W := mkw 0x0004830000220100 0x0a0c060000600300

def z520 : W := mkw 0x0004900ae82690d0 0x5073f007f81ff0c0

def z521 : W := mkw 0x11aed71ee876d0f0 0x597ff61ff87ff0f0

def z522 : W := mkw 0x06c13bc336800000 0x6063f9e7fe000000

def z523 : W := mkw 0x2adfefe1167b6f0c 0x2e8c0fe006600f0c

def z524 : W := mkw 0x07f4f3caf2dc0aaa 0xdf90f1e0787c0fff

def z525 : W := mkw 0x1124d01ee826d0f0 0x5173f01ff81ff0f0

def z526 : W := mkw 0x8fcfffdf77f24311 0xeb6fffffffe00333

def z527 : W := mkw 0x07efffdf77d00222 0x606fffffff800000

def z528 : W := mkw 0x0fcfffdf77d04200 0x606fffffff800000

def z529 : W := mkw 0x07efffdf77d80a22 0xff7ffffffffc0f33

def z530 : W := mkw 0x112ed01ee876d0f0 0x4123f01ff81ff0f0

def z531 : W := mkw 0x07cfffdf77800000 0x6003ffe7ff800000

def z532 : W := mkw 0x19efefbc417b6f32 0x9f5ffff801ffff33

def z533 : W := mkw 0x0004d002a826d0c0 0x5073f007f81ff0c0

def z534 : W := mkw 0x004b28a000592c00 0x1c5ff9e0007ffc00

def z535 : W := mkw 0x8034837ddfa785ff 0xfffc8fffffe38fff

def z536 : W := mkw 0x0045aba0002b2d00 0x1453f9e0001ffc00

def z537 : W := mkw 0x20101022a80dbccc 0x54f3f007f81ffccc

def z538 : W := mkw 0x225138a3a40d3c88 0x1453f9e7801ffc00

def z539 : W := mkw 0x27dfeffd57892c0c 0x248c0ff807800c0c

def z540 : W := mkw 0x00201002a85490e0 0x5973f007f87ff0f0

def z541 : W := mkw 0x27d5fbebfe8dbccc 0x74f3f9e7fe1ffccc

def z542 : W := mkw 0x102ec0008876d0f0 0x195ff000007ff0f0

def z543 : W := mkw 0x205128a0880dbccc 0x14937000001ffccc

def z544 : W := mkw 0x22512ce117092c0c 0x24800fe007800c0c

def z545 : W := mkw 0x002b0c1505500222 0xab6f0e1f87e00333

def z546 : W := mkw 0x024b3cc336000000 0x606fffe7fe000000

def z547 : W := mkw 0x1daed71ee9f6d3f0 0x5b7ff61ff9fff3f0

def z548 : W := mkw 0x912ed01ee876d1f1 0xdb7ff01ff87ff3f3

def z549 : W := mkw 0x00348348d2dc0aaa 0xfffc8ff87ffc0fff

def z550 : W := mkw 0x22111843be0c98cc 0x74f30807fe1c0ccc

def z551 : W := mkw 0x08efefb5057b6f22 0xbf7fffff87ffff33

def z552 : W := mkw 0x004138e2ba0dbcc4 0x74f3f9e7fe1ffccc

def z553 : W := mkw 0x0004835d57800000 0x606c8fffff800000

def z554 : W := mkw 0x004020a000012400 0x0000f1e00003f000

def z555 : W := mkw 0x07fb7c97a55c0aaa 0xbfff7e1f87fc0fff

def z556 : W := mkw 0x003b0c1505580a2a 0xaf8c0e1807e00f3f

def z557 : W := mkw 0x112ed01ee876d0f0 0x492c001ff86000f0

def z558 : W := mkw 0x08c4e3a000236500 0x1053f1e0001ff000

def z559 : W := mkw 0x003a0415855c0aaa 0xbfbc061f87fc0fff

def z560 : W := mkw 0x004128a000592e00 0x1e53f9e0007fff00

def z561 : W := mkw 0x800483485aa28155 0xebac06187fe003ff

def z562 : W := mkw 0x225138e3be0dbccc 0xf6f3ffe7ff9fffcf

def z563 : W := mkw 0x803e873cc9ff8fff 0x9f9c061801ff8fff

def z564 : W := mkw 0x87c4f3ea7aa38555 0xfffcfff87fe38fff

def z565 : W := mkw 0x201000208805b4cc 0x008000000003f0cc

def z566 : W := mkw 0x000b0c1505580a00 0x3e7f0e1f87fc0f00

def z567 : W := mkw 0x20100020880dbccc 0x14d3f000001ffccc

def z568 : W := mkw 0x010ed01e60000000 0x507ff01ff81ff000

def z569 : W := mkw 0x00001002a80490c0 0xfffffe1fffffffff

def z570 : W := mkw 0x2adb7ce3be5dfecc 0x74f3f9e7fe1ffccc

def z571 : W := mkw 0x07c178c336000000 0x6063f9e7fe000000

def z572 : W := mkw 0x08c168a000096c00 0x1453f9e0001ffc00

def z573 : W := mkw 0x0fcfffdf77806000 0x606fffffff807000

def z574 : W := mkw 0x07cfefdd57800000 0x200c0ff807800000

def z575 : W := mkw 0x058fcf5d57800000 0x606f8fffff800000

def z576 : W := mkw 0x010ed01ee82690d0 0x597ff01ff87ff0f0

def z577 : W := mkw 0xa2101043be0490dd 0xe1a00007fe0000ff

def z578 : W := mkw 0x024138c336082800 0x6063f9e7fe1c7000

def z579 : W := mkw 0x08c12fa0007b6f00 0x1e53ffe0007fff00

def z580 : W := mkw 0x007b2cb5855d2eaa 0xbfffffff87ffffff

def z581 : W := mkw 0x912ec37c5af3c575 0xfffc8ff87fe38fff

def z582 : W := mkw 0x004fe8a000092c00 0x145ff9e0001ffc00

def z583 : W := mkw 0x28100020880dbfcc 0x16900000001fffcc

def z584 : W := mkw 0x8000002008238555 0xbffc0e1807e38fff

def z585 : W := mkw 0x200000200801b444 0x000000000003f000

def z586 : W := mkw 0x02cfffcb76800000 0x606fffffff800000

def z587 : W := mkw 0x074138d737000000 0x6063f9e7fe000000

def z588 : W := mkw 0x27dfffdf7780000c 0x60efffffff80000c

def z589 : W := mkw 0x800483685aa38555 0xefac0ff87fe00fff

def z590 : W := mkw 0x07c4f3df77800000 0x4000f1e7f8000000

def z591 : W := mkw 0x07cfffdf77d80a00 0x7e7ffffffffc0f00

def z592 : W := mkw 0x225030e3be05b4cc 0x70f3f1e7fe1ff0cc

def z593 : W := mkw 0x08cfeba0007b6d00 0x1c5ff9e0007ffc00

def z594 : W := mkw 0x008ec70000000000 0x000c060000000000

def z595 : W := mkw 0x888ec70840f24311 0x8b0c061801e00333

def z596 : W := mkw 0x112ec41c41724232 0x8b0c061801e00333

def z597 : W := mkw 0x07cfffdf77d80a00 0xfffffffffffc0fff

def z598 : W := mkw 0x22512ce117092e0e 0x248009e006000c0c

def z599 : W := mkw 0x080ec020007b6f00 0x1e5ff000007fff00

def z600 : W := mkw 0x336ef0fefa77f4f4 0x597ff1fff87ff0f0

def z601 : W := mkw 0x0000100220000000 0x5073f007f81ff000

def z602 : W := mkw 0x0acfffe3367b6f00 0x7e7fffe7fe7fff00

def z603 : W := mkw 0x0000002000010400 0x1453f9e0001ffc00

def z604 : W := mkw 0x08c5eba0002b6d00 0x0003f1e0001ff000

def z605 : W := mkw 0x9720105fff8490f5 0xe1a0001fff8000ff

def z606 : W := mkw 0x00cfff8220000000 0x406fffe7f8000000

def z607 : W := mkw 0x8004c3685aa3c555 0xfffcfff87fe3ffff

def z608 : W := mkw 0x070f9f5f77800000 0x606f8fffff800000

def z609 : W := mkw 0x07cfffdf77f24000 0x686fffffffe00000

def z610 : W := mkw 0x024030c336000000 0x6020f1e7fe000000

def z611 : W := mkw 0x18efefa0887ffff0 0x1f5fffe0007ffff0

def z612 : W := mkw 0x074138df77800000 0x602009ffff800000

def z613 : W := mkw 0x2adfefa1047b6f08 0x1e5fffe0007fff00

def z614 : W := mkw 0x002e901ee87690f0 0x597ff01ff87ff0f0

def z615 : W := mkw 0x912ed31ee8f6d1f1 0xfffffe1fffffffff

def z616 : W := mkw 0x20100020880dbccc 0x00000000001ff000

def z617 : W := mkw 0x001108619e0d8ccc 0x74f389e7fe1f8ccc

def z618 : W := mkw 0x07c033df77800000 0x602001ffff800000

def z619 : W := mkw 0x112ec31c40f24030 0x090c061801e00030

def z620 : W := mkw 0x07cfffdf77800000 0x6063f9e7fe000000

def z621 : W := mkw 0xa210104bfe8490dd 0x60a00007fe0000cc

def z622 : W := mkw 0x136ff8dffe76d0f0 0x797ff9fffe7ff0f0

def z623 : W := mkw 0x2010002000092c0c 0x0480000000000c0c

def z624 : W := mkw 0xb330105ffe8490fd 0xe1a0001fff8000ff

def z625 : W := mkw 0x803b0c358d7f8fff 0xbfff0e1f87ff8fff

def z626 : W := mkw 0x182000208877f5f0 0x19100000007ff0f0

def z627 : W := mkw 0x302000208877f4f4 0x19100000007ff0f0

def z628 : W := mkw 0x0000104232000000 0x6063f9e7fe000000

def z629 : W := mkw 0x05cfefbc41892c00 0x145ffff8019ffc00

def z630 : W := mkw 0x002ed016a876d0e0 0x597ff01ff87ff0f0

def z631 : W := mkw 0x000483601a238544 0xfffc8ff87fe38fff

def z632 : W := mkw 0x22111c43bf0c9ace 0xe6a00e07ff800fcf

def z633 : W := mkw 0x024138e33e09ac44 0x74f3f9e7fe1ffccc

def z634 : W := mkw 0x007b2c95855c2aaa 0xbfff7e1f87fc7fff

def z635 : W := mkw 0x337ffcffff7ffefe 0xffffffffffffffff

def z636 : W := mkw 0x20101062ba0dbccc 0x74f3f9e7fe1ffccc

def z637 : W := mkw 0x000b0c5517000000 0x606f8fffff800000

def z638 : W := mkw 0x0defefbc41fb6f22 0x9f5ffff801ffff33

def z639 : W := mkw 0x00c4e38000000000 0x0000f1e000000000

def z640 : W := mkw 0x07c5fbdf77800000 0x6063f9ffff800000

def z641 : W := mkw 0x010fdf5f77800000 0x606fffffff800000

def z642 : W := mkw 0x07cfffdf77800202 0xe26fffffff800303

def z643 : W := mkw 0x26d13ce3bf0dbccc 0x74f3f9e7fe1ffccc

def z644 : W := mkw 0x0fcfffdf77800300 0x626fffffff800300

def z645 : W := mkw 0x00cfefa000592e00 0x1e5fffe0007fff00

def z646 : W := mkw 0x87cfffff7fa38555 0x606fffffff838000

def z647 : W := mkw 0x0fcfffdf77d86a00 0x7e7ffffffffc7f00

def z648 : W := mkw 0x08cee3a000736500 0x1e5fffe0007fff00

def z649 : W := mkw 0x08cfef8000586a00 0x004fffe0001c7000

def z650 : W := mkw 0x22101063be0dbccc 0x64a00007fe000ccc

def z651 : W := mkw 0x88cfefa0007b6f11 0x9f5fffe0007fff33

def z652 : W := mkw 0x32301043be0490fc 0x61a00007fe0000fc

def z653 : W := mkw 0x00cfef8000580a00 0x1e5fffe0007c0f00

def z654 : W := mkw 0x08f4e3b5852765aa 0xa1a0f1ff8783f0ff

def z655 : W := mkw 0xa2512be116892d0d 0x248009e006000c0c

def z656 : W := mkw 0x08cfefa1047b6f00 0x3e7fffe7867fff00

def z657 : W := mkw 0x08c5afa0002b2f00 0x1e5fffe0007fff00

def z658 : W := mkw 0x0004836852a30500 0xfffc8ff87fe38fff

def z659 : W := mkw 0x858ec71c41a20111 0x8b0c061801e00333

def z660 : W := mkw 0x902000208877d5f5 0x19100000007ff0f0

def z661 : W := mkw 0x265128e117892c0c 0x248009e007800c0c

def z662 : W := mkw 0x088ec70000724300 0x1a5ff600007ff300

def z663 : W := mkw 0x20100020880dbccc 0xbffc0e1807ffffff

def z664 : W := mkw 0x225138e3be0dbccc 0x6063f9e7fe1ff000

def z665 : W := mkw 0x003a0414815c0aaa 0x9f9c061801fc0fff

def z666 : W := mkw 0x034ffcdf77000000 0x606fffffff800000

def z667 : W := mkw 0x0004832000230500 0xbffc8ff807e38fff

def z668 : W := mkw 0x27101057bf0490cc 0x60a00007fe0000cc

def z669 : W := mkw 0x064138c337800000 0x6063f9e7ff800000

def z670 : W := mkw 0x088ed702a876d3c0 0x5a7ff607f87ff3c0

def z671 : W := mkw 0x800f8f7d5fa38555 0xffff8fffffe38fff

def z672 : W := mkw 0x15aed71ee9f6d2f2 0xdb7ff61ff9fff3f3

def z673 : W := mkw 0x19aed71ee976d3f2 0xdb7ff61ff9fff3f3

def z674 : W := mkw 0x07cef7df77800000 0x602cf7ffff800000

def z675 : W := mkw 0x000ec32000734500 0x185ff1e0007ff000

def z676 : W := mkw 0x800000601a238555 0xfff089e07e638fff

def z677 : W := mkw 0x0004832848238550 0xfffc8ff87fe38fff

def z678 : W := mkw 0x024128e116092c00 0x240009e006000c00

def z679 : W := mkw 0x07cfffd737000000 0x606fffe7fe000000

def z680 : W := mkw 0x20100020887ffccc 0x1c900000007ffccc

def z681 : W := mkw 0x88aec71c41f24333 0x8b0c061801e00333

def z682 : W := mkw 0x07dfffdf7780000a 0xe0efffffff80000f

def z683 : W := mkw 0x034ffbdf76800000 0x606fffffff800000

def z684 : W := mkw 0x203a0434895dbeee 0x9f9c061801ffffff

def z685 : W := mkw 0x0704935f77800000 0x602081ffff800000

def z686 : W := mkw 0x10201002a854d0e0 0x5073f007f81ff0c0

def z687 : W := mkw 0x88cfefa840fb6f11 0x1e5fffe0007fff00

def z688 : W := mkw 0x95aed71ee9f6d1f1 0xdb7ff61ff9fff3f3

def z689 : W := mkw 0x0fcfffdf77882a00 0x606fffffff800000

def z690 : W := mkw 0x3355f8ebfe2ffcdc 0x74f3f9e7fe1ffccc

def z691 : W := mkw 0x15aed41ee976d0f0 0x597ff01ff87ff0f0

def z692 : W := mkw 0x113b4c15855c4aaa 0xbfff0e1f87fc0fff

def z693 : W := mkw 0x800003601a818545 0xfffc8ff87fe38fff

def z694 : W := mkw 0x083b0c15855c6aaa 0xbfff0e1f87fc7fff

def z695 : W := mkw 0x08cfefb4007b6f00 0x1e7fffff807fff00

def z696 : W := mkw 0x004fafa0007b2f00 0x1e5fffe0007fff00

def z697 : W := mkw 0x08cfefa0007b6f00 0x9f5ffff801ffff33

def z698 : W := mkw 0x003f8f5dd7dc0aaa 0xffff8ffffffc0fff

def z699 : W := mkw 0x000a5002a854d0c0 0x5073f007f81ff0c0

def z700 : W := mkw 0x001b0c0105580a0a 0xbedf0e0007fc0f0f

def z701 : W := mkw 0x225128e11e09ac4c 0x74f089e07e038ccc

def z702 : W := mkw 0x002a0414815402a2 0x9b7f061f81fc03f3

def z703 : W := mkw 0x00c12fa000092c00 0x1453ffe0001ffc00

def z704 : W := mkw 0x0001080104000000 0xbfff0e1f87e00fff

def z705 : W := mkw 0x99aed71ee8f6d3f1 0xdb7ff61ff9fff3f3

def z706 : W := mkw 0x8004930ae8a691d1 0xdb7ff61ff9fff3f3

def z707 : W := mkw 0x88d12fe117892f0f 0xa6800fe007800f0f

def z708 : W := mkw 0x2210104bfe0490dc 0x61a0001ffe0000fc

def z709 : W := mkw 0x112ed01ee876d0f0 0x797ffe1ffffff0f0

def z710 : W := mkw 0x20300020880dbcee 0x95900000001ffcff

def z711 : W := mkw 0x06fb2c95855c0aaa 0xbfff0e1f87fc0fff

def z712 : W := mkw 0x225138e3be0dbccc 0x7effffe7fe7fffcc

def z713 : W := mkw 0x024138c336000000 0x4003f1e7f8000000

def z714 : W := mkw 0x227138e3be5dbeee 0xfff3f9e7fe7fffff

def z715 : W := mkw 0x112ed01ee876d0f0 0x406ff01ff81ff000

def z716 : W := mkw 0x07cfffdf77800000 0xe6efffffff800f0f

def z717 : W := mkw 0x004feba0007b6d00 0x1e5fffe0007fff00

def z718 : W := mkw 0x058ed75e73800000 0x606fffffff800000

def z719 : W := mkw 0x224138e3be05b4c4 0x7073f9e7fe1ff0c0

def z720 : W := mkw 0x800000685a818455 0xf5f089f87f838cff

def z721 : W := mkw 0x08cfefb4017b6f00 0x1e5ffff801ffff00

def z722 : W := mkw 0x08cfefa0007b6f00 0xbedfffe007ffff0f

def z723 : W := mkw 0x20110c218d0dbece 0xb6900e00079fffcf

def z724 : W := mkw 0x8584c3685aa38555 0xfffc8ff87fe38fff

def z725 : W := mkw 0x112ed01ee976d0f2 0xd97ff01ff9fff0f3

def z726 : W := mkw 0x333ed05ffe76d0fc 0x69ac001ffe6000fc

def z727 : W := mkw 0x0fcfffdf77fa6a00 0x787ffffffffff000

def z728 : W := mkw 0x005128a104092c08 0x34d3f9e0061ffc0c

def z729 : W := mkw 0x88cfefa0007b6f05 0x9edfffe0007fff0f

def z730 : W := mkw 0x000ec30000724000 0x185fffe0007ff000

def z731 : W := mkw 0x2730105fff8490ee 0xe1a0001fff8000ff

def z732 : W := mkw 0x006b2cb401592e22 0x9f5ffff801ffff33

def z733 : W := mkw 0x2251288104082808 0x0000000000000000

def z734 : W := mkw 0x07ffffdff7dc0aaa 0x606fffffff9c0000

def z735 : W := mkw 0x203b0c15855c3aaa 0xbfff0e1f87fc7fff

def z736 : W := mkw 0x08cfefa8407b6f10 0x1f5ffff8007fff30

def z737 : W := mkw 0x004feca0007b6e00 0x1e5fffe0007fff00

def z738 : W := mkw 0x0245bbcb76800000 0x6063f9e7fe000000

def z739 : W := mkw 0x912ed37efaf7d5f5 0x597ff1fff87ff0f0

def z740 : W := mkw 0x224030e23a01b444 0x74f0f9e07e03fccc

def z741 : W := mkw 0x0ecfefa1057b6f00 0x1e5fffe0007fff00

def z742 : W := mkw 0x22513883ac0cb8c8 0x5073f007f81ff0c0

def z743 : W := mkw 0x07cfffdf77880800 0x747fffffff9c0c00

def z744 : W := mkw 0x00001042ba0490c4 0x60a00007fe0000cc

def z745 : W := mkw 0x0fcfffdf77fa6b00 0x6a6ffffffffc7300

def z746 : W := mkw 0x227138f7bf0dbcee 0xf5f3f9ffff9ffcff

def z747 : W := mkw 0x225138e3be0dbccc 0x5073f1e7f81ff0c0

def z748 : W := mkw 0x003a0014805c0aaa 0xbfff0e1f87fc0fff

def z749 : W := mkw 0x074ff8df77800000 0x606ff9ffff800000

def z750 : W := mkw 0x06c13fc337800000 0x60200fe7ff800000

def z751 : W := mkw 0x0004800848228050 0xfffc8e187fe38fff

def z752 : W := mkw 0x08cfef80007a6a00 0x185fffe0007ff000

def z753 : W := mkw 0x07cb7fdf77800000 0x60237fffff800000

def z754 : W := mkw 0x08cfefa0007b6f00 0x9fdfffe0007fffff

def z755 : W := mkw 0x08fb6c95855c6aaa 0x00037007801c7000

def z756 : W := mkw 0x22301043be0490ee 0xe1a00007fe0000ff

def z757 : W := mkw 0x09cfffbe607b6f00 0x5e7ffffff87fff00

def z758 : W := mkw 0x007b2c95855c0aaa 0xbfffffff87fc0fff

def z759 : W := mkw 0x08bfcf15857e4baa 0xbfff0e1f87fc0fff

def z760 : W := mkw 0x2310105ffe0490cc 0x60a0001ffe0000cc

def z761 : W := mkw 0x102a1016a876d0f0 0x597ff01ff87ff0f0

def z762 : W := mkw 0x07cfffdf77d80a00 0x606fffffff9c0000

def z763 : W := mkw 0x227b2cf517592e2e 0xaf8c0ff807e00f3f

def z764 : W := mkw 0x289ec720887fffcc 0x1e9c0600007fffcc

def z765 : W := mkw 0x0dcfefb4017b6f00 0x1e5fffe0007fff00

def z766 : W := mkw 0x27dfffdfff8490cc 0x60efffffff8000cc

def z767 : W := mkw 0x084128a000596e00 0x1453f9e0001ffc00

def z768 : W := mkw 0x2255b8ebfe2fbcdc 0x7dfff9fffe7ffcfc

def z769 : W := mkw 0x004ee0a000736400 0x185ff1e0007ff000

def z770 : W := mkw 0x221b1c57bf0490cc 0x60ef0e1fff8000cc

def z771 : W := mkw 0x003b0815845c08a8 0xbfff0e1f87fc0fff

def z772 : W := mkw 0x07c4f3df77800000 0x606cffffff800000

def z773 : W := mkw 0x024b3cc336580a00 0x7e7fffe7fe7c0f00

def z774 : W := mkw 0x2ad13ce3be0dbecc 0x74f3f9e7fe1ffccc

def z775 : W := mkw 0x08c5efa0007b6f00 0x1e10ffe0007fff00

def z776 : W := mkw 0x19aec71c41724332 0x8b0c061801e00333

def z777 : W := mkw 0x2ad5fbe3be2ffdcc 0x74f3f9e7fe1ffccc

def z778 : W := mkw 0x112ed41ee976d0f0 0x597ff61ff9fff0f0

def z779 : W := mkw 0x110ed00ae876d0d0 0x587ff007f87ff0c0

def z780 : W := mkw 0x010ed35e72800000 0x406ff1fff8000000

def z781 : W := mkw 0x0004900ae80490c0 0x507ff01ff81ff0c0

def z782 : W := mkw 0x003a0415855402aa 0xabac061f87e003ff

def z783 : W := mkw 0x1730105fff8490fa 0xe1a0001fff8000ff

def z784 : W := mkw 0x225138c3be0490cc 0x70f3f9e7fe1ff0cc

def z785 : W := mkw 0x201108218c0dbccc 0x34f30807861ffccc

def z786 : W := mkw 0x8704937f7fa38555 0xfffc8fffffe38fff

def z787 : W := mkw 0x084128a000092f00 0x1653f9e0001fff00

def z788 : W := mkw 0x0245bbc336000000 0x606fffe7fe000000

def z789 : W := mkw 0x080b0c20007b6f00 0x1e5f0e00007fff00

def z790 : W := mkw 0x800003685a818555 0xfffc0ff87fe00fff

def z791 : W := mkw 0x8245bbeb7ea38555 0xffffffffffe38fff

def z792 : W := mkw 0x0041388220000000 0x4063f9e7f8000000

def z793 : W := mkw 0x07cfffdf77d00200 0x6a6fffffffe00300

def z794 : W := mkw 0x07c5ffcb77800000 0x6063ffe7ff800000

def z795 : W := mkw 0x225138a3ac0dbccc 0x14937007801ffccc

def z796 : W := mkw 0x1024900ae876d0f0 0x597ff01ff87ff0f0

def z797 : W := mkw 0x0010000184040088 0x20a00007860000cc

def z798 : W := mkw 0x223b1c57bf5c9aee 0xffff0e1ffffc0fff

def z799 : W := mkw 0x004128a0002b2d00 0x1e53f9e0007fff00

def z800 : W := mkw 0x024b3cd737000000 0x6063f9e7fe000000

def z801 : W := mkw 0x0800002000092f00 0x0600000000000f00

def z802 : W := mkw 0x08cfefb5057b6f00 0xbfffffff87ffffff

def z803 : W := mkw 0x00100020880d8ccc 0x14900000001f8ccc

def z804 : W := mkw 0x11005002a804d0c0 0x5073f007f81ff0c0

def z805 : W := mkw 0x07cfffdf77a20000 0x787fffffffe38000

def z806 : W := mkw 0x004b2ca000092c00 0x145fffe0001ffc00

def z807 : W := mkw 0x07efffdf77800022 0xe16fffffff800033

def z808 : W := mkw 0x19aec31c40724130 0x090c001800600030

def z809 : W := mkw 0x1020000000724030 0x0900000000600030

def z810 : W := mkw 0x225138e3be0dbccc 0xfff3f9e7fe7fffff

def z811 : W := mkw 0x070b1c5f77800000 0x606f0e1fff800000

def z812 : W := mkw 0x327138e3be0dbcfc 0x75f3f9e7fe1ffcfc

def z813 : W := mkw 0x08cfefa8407b6f00 0x5e7ffff8787fff00

def z814 : W := mkw 0x8004936a7aa39555 0x4000f1e07803f000

def z815 : W := mkw 0x07cfffdf77800000 0x797fffffffe000f0

def z816 : W := mkw 0x07cef3de72800000 0x4003f1e7f8000000

def z817 : W := mkw 0x000a1016a80490c0 0x507ff01ff81ff0c0

def z818 : W := mkw 0x024138d737000000 0x6063f9ffff800000

def z819 : W := mkw 0xa2101043be8490cd 0xe0a00007ff8000cf

def z820 : W := mkw 0x225b3cf7bf0dbccc 0x74ffffffff9ffccc

def z821 : W := mkw 0x0fcfeffd57fb6f00 0x2e0c0ff807e00f00

def z822 : W := mkw 0x2adfefe1167b6f0c 0x3edfffe0067fff0c

def z823 : W := mkw 0x800000485a808055 0xfffc0e187fe00fff

def z824 : W := mkw 0x08dfefa1047b6f08 0x3edfffe0067fff0c

def z825 : W := mkw 0x08dfefa0007b6f0a 0x9edfffe0007fff0f

def z826 : W := mkw 0x8004832848a38555 0x9f9c061801e38fff

def z827 : W := mkw 0x00310801845c0aaa 0xbfff0e1f87fc0fff

def z828 : W := mkw 0xaac4f3ea7aa3f555 0x4000f1e07803f000

def z829 : W := mkw 0x08aec71401724322 0x8b0c061801e00333

def z830 : W := mkw 0xa0100020882fbddd 0x14900000001ffccc

def z831 : W := mkw 0x00001002a82690d0 0x5973f007f87ff0f0

def z832 : W := mkw 0x07cfffdf77800000 0x406ff1fff8000000

def z833 : W := mkw 0x112ed41ee976d2f2 0x597ff01ff87ff0f0

def z834 : W := mkw 0x112ed33ee877d5f0 0x5f7ffffff87ffff0

def z835 : W := mkw 0x221000411600000c 0x208000000600000c

def z836 : W := mkw 0x08cb2fa000592f00 0x1e5fffe0007fff00

def z837 : W := mkw 0x225138e3b60d3c8c 0x248379e7861c7c0c

def z838 : W := mkw 0x00cfef8000000000 0x105fffe0001ff000

def z839 : W := mkw 0x27dfffff77892c0c 0x64efffffff800c0c

def z840 : W := mkw 0x22512be116892c0c 0x24800fe007800c0c

def z841 : W := mkw 0x172ed05ffff6d0f0 0x797ff01ffffff0f0

def z842 : W := mkw 0x112ed41ee976d2f2 0xfffffe1fffffffff

def z843 : W := mkw 0x08cfefb5057b6f00 0x1e5fffe7807fff00

def z844 : W := mkw 0x27cfffdf77803000 0x606fffffff807000

def z845 : W := mkw 0x078ed75f77800000 0x606c8fffff800000

def z846 : W := mkw 0x004128a000092c00 0x34f3f9e0061ffccc

def z847 : W := mkw 0x227b3cf7bf5dbeee 0x74f3f9e7fe1ffccc

def z848 : W := mkw 0x0010000184040088 0xbffc0e1f87e00fff

def z849 : W := mkw 0x002b0c14805c0aa0 0xbfff0e1f87fc0fff

def z850 : W := mkw 0x08cfefa000736500 0x185fffe0007ff000

def z851 : W := mkw 0x800483685aa38555 0xfffffff87fffffff

def z852 : W := mkw 0x18efefa0007b6f30 0x1f5fffe0007fff30

def z853 : W := mkw 0x337138fffe0dbcfc 0x75f3f9fffe1ffcfc

def z854 : W := mkw 0x201ec020887ffccc 0x1cdff000007ffccc

def z855 : W := mkw 0x07c13fdf77800000 0x6063ffffff800000

def z856 : W := mkw 0x002a0414815402a2 0xbfff0e1f87fc0fff

def z857 : W := mkw 0x19fb7c97a55c7aaa 0x00037007801c7000

def z858 : W := mkw 0xa0100020880dbcdd 0x95900000001ffcff

def z859 : W := mkw 0x07cfffdf77a24000 0x606fffffff83f000

def z860 : W := mkw 0xa2512fe117892f0f 0xa6800fe007800f0f

def z861 : W := mkw 0x8000104afa8490d5 0xe1a0001fff8000ff

def z862 : W := mkw 0x004030a2a805b4c0 0x5073f1e7f81ff0c0

def z863 : W := mkw 0x112a101ee85490f0 0x597ff01ff87ff0f0

def z864 : W := mkw 0x223a1457bf5492ee 0xebac061fffe003ff

def z865 : W := mkw 0x95aec71c41f24131 0x8b0c061801e00333

def z866 : W := mkw 0x224030e2ba05b4c4 0x74f3f9e7fe1ffccc

def z867 : W := mkw 0x00ffef95855c0aaa 0xbfffffff87fc0fff

def z868 : W := mkw 0x110ed01ee826d0d0 0x507ff01ff81ff0c0

def z869 : W := mkw 0x00fb6c95855c0aaa 0xbfff7e1f87fc0fff

def z870 : W := mkw 0x010ed01ee876d0c0 0x587ff01ff87ff0c0

def z871 : W := mkw 0x8245bbcb76a20111 0xeb6fffffffe00333

def z872 : W := mkw 0x88cfefa000fb6f01 0x9e5fffe001ffff03

def z873 : W := mkw 0x17cfffdf77a24010 0x606fffffff800000

def z874 : W := mkw 0x08cfeca0007b6e00 0x1c5ff9e0007ffc00

def z875 : W := mkw 0x07cfffdf77800000 0x400ff7fff9800000

def z876 : W := mkw 0x004138a220092c00 0x5473f9e7f81ffc00

def z877 : W := mkw 0x00cfefa0002b2d00 0x1e5fffe0007fff00

def z878 : W := mkw 0x1104d00ae826d0d0 0x4003f007f81ff000

def z879 : W := mkw 0x07cb7fd737800000 0x6063ffe7ff800000

def z880 : W := mkw 0x000483685a818444 0xfffc8ff87fe38fff

def z881 : W := mkw 0x8004836852810505 0xfffc8ff87fe00fff

def z882 : W := mkw 0x20100020880dbccc 0x9f900000007fffff

def z883 : W := mkw 0x0045a8a0002b2c00 0x1c5ff9e0007ffc00

def z884 : W := mkw 0x024138c336000000 0x74f3f9e7fe000ccc

def z885 : W := mkw 0x0000000000000000 0x0000000000000000

def z886 : W := mkw 0x1720105efa8490f0 0x4120001ff80000f0

def z887 : W := mkw 0x02cfffd737000000 0x606fffffff800000

def z888 : W := mkw 0x000ed00ae876d0d0 0x597ff01ff87ff0f0

def z889 : W := mkw 0x08cee7a0007b6f00 0x1e1cf7e0007fff00

def z890 : W := mkw 0x1daec71c41f24330 0x0b0c061801e00330

def z891 : W := mkw 0x07dfffdf77d80a0a 0xfefffffffffc0f0f

def z892 : W := mkw 0x00310815850c08aa 0xbfff0e1f87fc0fff

def z893 : W := mkw 0x08cfefa0002b6d00 0x145fffe0001ffc00

def z894 : W := mkw 0x1104d00ae826d0d0 0x597ff01ff87ff0f0

def z895 : W := mkw 0x38300020887ffffc 0x1f900000007ffffc

def z896 : W := mkw 0x08c4e3a0007b6f00 0x1e5cffe0007fff00

def z897 : W := mkw 0x05bb4c15855c0aaa 0xbfff0e1f87fc0fff

def z898 : W := mkw 0x102000208877d4f4 0x1d900000007ffcfc

def z899 : W := mkw 0x9104d36a7aa3d555 0xfffcfff87fe3ffff

def z900 : W := mkw 0x0345f8cb76000000 0x6063f9e7fe000000

def z901 : W := mkw 0x02cb7cc336000000 0x6063f9e7fe000000

def z902 : W := mkw 0x27fb7c97a55c3aaa 0x00037007801c7000

def z903 : W := mkw 0x2710104bfe8490cc 0x60a00007fe0000cc

def z904 : W := mkw 0x00cfef9505000000 0x206fffff87800000

def z905 : W := mkw 0x06d12fc117880a0a 0xa6800fe007800f0f

def z906 : W := mkw 0x800483485a808055 0xfffc8ff87fe00fff

def z907 : W := mkw 0x07cfffdf77800000 0x602c0fffff800000

def z908 : W := mkw 0x024030c2ba0490c0 0x5073f1e7f81ff0c0

def z909 : W := mkw 0x08cfefa0017b6f02 0x9e5fffe001ffff03

def z910 : W := mkw 0x00412ca000092e00 0x1653ffe0001fff00

def z911 : W := mkw 0x024ff8c336724000 0x787ff9e7fe7ff000

def z912 : W := mkw 0x112ed01ee876d0f0 0x5913f007f87ff0f0

def z913 : W := mkw 0x034ef0de72000000 0x406ff1fff8000000

def z914 : W := mkw 0x10200000880490f0 0x01000000000000f0

def z915 : W := mkw 0x20100020880dbccc 0x0480000000000ccc

def z916 : W := mkw 0x19aec73cc87ffff0 0x1f1c0618007ffff0

def z917 : W := mkw 0x0d8ed71e61f24300 0x5a7ff61ff9fff300

def z918 : W := mkw 0x205128a000092c0c 0x14d3f9e0001ffc0c

def z919 : W := mkw 0x0fcb7c9725586a00 0x00037007801c7000

def z920 : W := mkw 0x22101057bf0490cc 0x60a0001fff8000cc

def z921 : W := mkw 0x0004832000230500 0x1e5fffe0007fff00

def z922 : W := mkw 0x20100020880dbece 0x96900000001fffcf

def z923 : W := mkw 0x2210104bfe8490cc 0x60a0001fff8000cc

def z924 : W := mkw 0x17fb7c97a55c5aaa 0x00037007801c7000

def z925 : W := mkw 0x08c5eba0002b6d00 0x1e5fffe0007fff00

def z926 : W := mkw 0x225128e19e0dbccc 0x248009e006000ccc

def z927 : W := mkw 0x074b3cdf77800000 0x606fffffff800000

def z928 : W := mkw 0x07efffdf77d00020 0x696fffffffe00030

def z929 : W := mkw 0x024138e3be0dbcc0 0x7473f9e7fe1ffcc0

def z930 : W := mkw 0x003b0c15850400aa 0xa1ef0e1f878000ff

def z931 : W := mkw 0x0000001505000000 0xbffc0e1f87e00fff

def z932 : W := mkw 0x08cb6fa0007b6f00 0x1e137fe0007fff00

def z933 : W := mkw 0x025138c336080808 0x64e3f9e7fe000c0c

def z934 : W := mkw 0x08cfefa0007b6f00 0x1453f9e0001ffc00

def z935 : W := mkw 0x192ed01ee876d3f0 0x5b7ff01ff87ff3f0

def z936 : W := mkw 0x02413cc337000000 0x6063ffe7ff800000

def z937 : W := mkw 0x205138a2a80dbccc 0x54f3f9e7f81ffccc

def z938 : W := mkw 0x225128a18c0dbccc 0x14900000001ffccc

def z939 : W := mkw 0x225138e3be0dbccc 0x60a3f1e7fe1ff0cc

def z940 : W := mkw 0x0041288000082800 0x00037000001c7000

def z941 : W := mkw 0x000fcf20007b4f00 0x1e5fffe0007fff00

def z942 : W := mkw 0x0acfffc336724300 0x6a6fffe7fe600300

def z943 : W := mkw 0x07cfffdf77800000 0x6023f1ffff800000

def z944 : W := mkw 0x00001002a80490c0 0x74f3f807fe1ffccc

def z945 : W := mkw 0x97efffdf77f24131 0xeb6fffffffe00333

def z946 : W := mkw 0x0600004117800000 0x2000000007800000

def z947 : W := mkw 0x08cfefa0007b6f00 0x0e0c0fe000600f00

def z948 : W := mkw 0x034138df76000000 0x6063f9fffe000000

def z949 : W := mkw 0x0104935e72800000 0x606c8fffff800000

def z950 : W := mkw 0x800000601a238555 0xfffc8ff87fe38fff

def z951 : W := mkw 0x9130105fff8490ff 0xe1a0001fff8000ff

def z952 : W := mkw 0x000000401a008044 0x60a000007e0000cc

def z953 : W := mkw 0xa214936bfea795dd 0xfffc8fffffe38fff

def z954 : W := mkw 0x2ad12fe117092f0e 0xa6800fe007800f0f

def z955 : W := mkw 0x02413bc336800000 0x6063ffe7ff800000

def z956 : W := mkw 0x0480070001800000 0x0000060001800000

def z957 : W := mkw 0x2a5138e3be0dbfcc 0x76f3f9e7fe1fffcc

def z958 : W := mkw 0xb0300020887ffdfd 0x9f900000007fffff

def z959 : W := mkw 0x08cfefa0007b6f00 0x1e13f1e0007fff00

def z960 : W := mkw 0x002a041401500222 0xbffc0e1807e00fff

def z961 : W := mkw 0x004b2ca000592e00 0x1453f9e0001ffc00

def z962 : W := mkw 0x00001062ba0594c4 0x5073f1e7f81ff0c0

def z963 : W := mkw 0x0500001c41800000 0x0000001801800000

def z964 : W := mkw 0xa710105fff8490dd 0xe1a0001fff8000ff

def z965 : W := mkw 0x08dfefb5057b6f0a 0xbeffffff87ffff0f

def z966 : W := mkw 0x225138c33600000c 0x60e3f9e7fe00000c

def z967 : W := mkw 0x08c5eba0007b6f00 0x1e53f9e0007fff00

def z968 : W := mkw 0x800ec3685af3c555 0xfffffff87fffffff

def z969 : W := mkw 0x08fb2c95855c2aaa 0xbfff0e1f87fc0fff

def z970 : W := mkw 0x225138c3be0cb8cc 0x60a37007fe1c70cc

def z971 : W := mkw 0x0800000000724300 0x0a00000000600300

def z972 : W := mkw 0x33301057be0490ec 0x60a00007fe0000cc

def z973 : W := mkw 0x08d12fa105092f0a 0xa6800fe007800f0f

def z974 : W := mkw 0x912ed31ee8f6d1f1 0x597ff01ff87ff0f0

def z975 : W := mkw 0x010ed31e60000000 0x406ffffff8000000

def z976 : W := mkw 0x004020a000092c00 0x1410f1e0001ffc00

def z977 : W := mkw 0x08cfefa0007b6f00 0x3e7ffff807ffff00

def z978 : W := mkw 0x22101043be0490cc 0x40000007f8000000

def z979 : W := mkw 0x00000020880594c4 0x14900000001ffccc

def z980 : W := mkw 0x034b78d736000000 0x6063f9e7fe000000

def z981 : W := mkw 0x279ed75fff8490cc 0x60ac061fff8000cc

def z982 : W := mkw 0x2ad12be116092d0c 0x248009e006000c0c

def z983 : W := mkw 0x99aec71c40f24331 0x8b0c061801e00333

def z984 : W := mkw 0x00001042ba0490c0 0x7073f9e7fe1ff0c0

def z985 : W := mkw 0x224138e33e09bc44 0x7473f9e7fe1ffc00

def z986 : W := mkw 0x0004934a72800000 0x606fffffff800000

def z987 : W := mkw 0x0acb7cc336586a00 0x6063f9e7fe1c7000

def z988 : W := mkw 0x07cfffdf77a20100 0x6a6fffffffe00300

def z989 : W := mkw 0x912ed35e72f24131 0xeb6fffffffe00333

def z990 : W := mkw 0x20100020882fbcdc 0x1d900000007ffcfc

def z991 : W := mkw 0x112ed31ee876d0f0 0x597ffffff87ff0f0

def z992 : W := mkw 0x0000000080040080 0x10730007801c00c0

def z993 : W := mkw 0x3320105efa0490f4 0x4120001ff80000f0

def z994 : W := mkw 0x112ec31c40724130 0x0b0c061800600330

def z995 : W := mkw 0x0700105f77800000 0x606089ffff800000

def z996 : W := mkw 0x225030e2ba0dbccc 0x54f3f1e7f81ffccc

def z997 : W := mkw 0x07c5bfdf77800000 0x606c8fffff800000

def z998 : W := mkw 0x87cfffdf77a20111 0x606fffffff800000

def z999 : W := mkw 0x07c0708220000000 0x0000700000000000

def z1000 : W := mkw 0x01cfff9f65000000 0x606fffffff800000

def z1001 : W := mkw 0x005128e19e0daccc 0x74f3f9e7fe1ffccc

def z1002 : W := mkw 0x90200020882795f5 0x9f90000000638fff

def z1003 : W := mkw 0x22101043be0490cc 0x74f00807fe000ccc

def z1004 : W := mkw 0x22101043be0490cc 0xfffc0e1fffe00fff

def z1005 : W := mkw 0x2255bbebfe8dbccc 0x74ffffffff9ffccc

def z1006 : W := mkw 0x8000030000800101 0x8200060001800303

def z1007 : W := mkw 0x08cb6ca0007b6f00 0x1e53f9e0007fff00

def z1008 : W := mkw 0x8dcfefbc41fb6f11 0x9f5ffff801ffff33

def z1009 : W := mkw 0x08cfefa0007b6f00 0x3effffe0067fffcc

def z1010 : W := mkw 0x08cfefa0007b6f00 0x0603ffe0001fff00

def z1011 : W := mkw 0x07cfffdf77800000 0xeb6fffffffe00333

def z1012 : W := mkw 0x112ed31ee8f6d0f0 0x597ff61ff9fff0f0

def z1013 : W := mkw 0x03cfffdf76000000 0x606ffffffe000000

def z1014 : W := mkw 0x08cb6ca000596e00 0x0003f1e0001ff000

def z1015 : W := mkw 0x00310c01855c0aaa 0xbf900e0007fc0fff

def z1016 : W := mkw 0x08c12ba000092d00 0x1453f9e0001ffc00

def z1017 : W := mkw 0x088fcf00007a4b00 0x1e5f0e00007c0f00

def z1018 : W := mkw 0x010ed05e72000000 0x606ff9fffe000000

def z1019 : W := mkw 0x227b38f7be5dbcec 0x7dfff9fffe7ffcfc

def z1020 : W := mkw 0x26d12ce117092c0c 0x248009e006000c0c

def z1021 : W := mkw 0x004020a000012400 0x1053f1e0001ff000

def z1022 : W := mkw 0x19aed41ee876d2f0 0x597ff01ff87ff0f0

def z1023 : W := mkw 0x20101002a80490cc 0x50f3f007f81ff0cc

def z1024 : W := mkw 0xa214934bfea691dd 0xebac061fffe003ff

def z1025 : W := mkw 0x08c4e3a000736500 0x1810f1e0007ff000

def z1026 : W := mkw 0x07cfffdf77fa4a00 0x7e7fffffffffff00

def z1027 : W := mkw 0x22111843be0c98cc 0x64a00807fe000ccc

def z1028 : W := mkw 0x9104c3685aa3c555 0xfffc8ff87fe38fff

def z1029 : W := mkw 0x00412ba000092d00 0x1653ffe0001fff00

def z1030 : W := mkw 0x112a501ee854d0f0 0x5173f01ff81ff0f0

def z1031 : W := mkw 0x010ed01e6872c050 0x597ff01ff87ff0f0

def z1032 : W := mkw 0x00111863be0d9ccc 0x74f3f9e7fe1ffccc

def z1033 : W := mkw 0x0100101ee80490c0 0x5073f01ff81ff0c0

def z1034 : W := mkw 0x000480685a238454 0xfffc8ff87fe38fff

def z1035 : W := mkw 0x112ec01c40724030 0x195ff018007ff030

def z1036 : W := mkw 0x112ed01ee876d0f0 0x585ff007f87ff000

def z1037 : W := mkw 0x0880070000000300 0x0200060000000300

def z1038 : W := mkw 0x112ed01ee876d0f0 0xdffff01ff87fffff

def z1039 : W := mkw 0x2ed12fe117892f0c 0x26800fe007800f0c

def z1040 : W := mkw 0x17eef3defaf6d0f0 0x597ff1fff87ff0f0

def z1041 : W := mkw 0x15aed31ee8f6d0f0 0x597ff01ff87ff0f0

def z1042 : W := mkw 0x19aed31ee876d1f0 0x597ff01ff87ff0f0

def z1043 : W := mkw 0x225138e33e09bc4c 0x6480f9e07e03fc0c

def z1044 : W := mkw 0x07cef3de72800000 0x606fffffff800000

def z1045 : W := mkw 0x07cffcdf77000000 0x606ff9fffe000000

def z1046 : W := mkw 0x000b0c0000580a00 0xbfff0e1807fc0fff

def z1047 : W := mkw 0x802e837cdaf785f5 0xffff8fffffff8fff

def z1048 : W := mkw 0x26101043bf8490cc 0x60a00007ff8000cc

def z1049 : W := mkw 0x0845aba0007b6f00 0x1e5fffe0007fff00

def z1050 : W := mkw 0x912ed05efaf6d0f5 0xf9fff01ffffff0ff

def z1051 : W := mkw 0x08cee3a0007b6f00 0x1e5ff1e0007fff00

def z1052 : W := mkw 0x001b0c15850c0888 0xbfff0e1f87fc0fff

def z1053 : W := mkw 0x98200020887ffff5 0x9f900000007fffff

def z1054 : W := mkw 0x000e835c52800000 0x606f8fffff800000

def z1055 : W := mkw 0x00cfefa000734500 0x1e5fffe0007fff00

def z1056 : W := mkw 0x0000004012000000 0xfffc8ff87fe00fff

def z1057 : W := mkw 0x010a5016a80490c0 0x5073f007f81ff0c0

def z1058 : W := mkw 0x003a0015855400aa 0xbfff0e1f87fc0fff

def z1059 : W := mkw 0x337b78f7be5dfcec 0x74f3f9e7fe1ffccc

def z1060 : W := mkw 0x07cfffdf77800000 0x7e7fffffffe00f00

def z1061 : W := mkw 0x112a5016a854d0e0 0x4003f007f81ff000

def z1062 : W := mkw 0x000ed00220724000 0x587ff007f87ff000

def z1063 : W := mkw 0x07c5fbcb76800000 0x4003f1e7f8000000

def z1064 : W := mkw 0x00310c15850c0aaa 0xa7a00e1f87800fff

def z1065 : W := mkw 0x000ec02000734400 0x1c5ff9e0007ffc00

def z1066 : W := mkw 0x15aec31c40f24030 0x090c001800600030

def z1067 : W := mkw 0x103b0c15855c5aaa 0xbfff0e1f87fc7fff

def z1068 : W := mkw 0x004b68a000596c00 0x1453f9e0001ffc00

def z1069 : W := mkw 0x224138e2ba0dbcc4 0x5473f9e7f81ffcc0

def z1070 : W := mkw 0x225138e3be0dbccc 0x74ffffffff9ffccc

def z1071 : W := mkw 0x22101063be0594cc 0x74f089e7fe038ccc

def z1072 : W := mkw 0x08cfefa1057b6f00 0x3e5fffe007ffff00

def z1073 : W := mkw 0x02c5fbc336000000 0x6063f9e7fe000000

def z1074 : W := mkw 0x090ed03e607b6f00 0x5e7ff01ff87fff00

def z1075 : W := mkw 0x00201016a80490e0 0x5173f01ff81ff0f0

def z1076 : W := mkw 0x225138e3be0dbccc 0x5453f9e7f81ffc00

def z1077 : W := mkw 0xa0300020887fbfff 0x9f900000007fffff

def z1078 : W := mkw 0x074030df77800000 0x6020f1ffff800000

def z1079 : W := mkw 0x201108218c0dbccc 0x34900800061ffccc

def z1080 : W := mkw 0x003b0c15850400aa 0xbfff0e1f87e00fff

def z1081 : W := mkw 0x80348368daff8fff 0xfffc8ff87fff8fff

def z1082 : W := mkw 0x0fcfffff77892f00 0x666fffffff800f00

def z1083 : W := mkw 0x112ed01ee854d0e0 0x507ff01ff81ff0c0

def z1084 : W := mkw 0x00001022a80594c0 0x5473f9e7f81ffcc0

def z1085 : W := mkw 0x102ed002a876d0f0 0x597ff007f87ff0f0

def z1086 : W := mkw 0x024030c232000000 0x4063f1e7f8000000

def z1087 : W := mkw 0xa7c4f3ea7aa3b555 0x4000f1e07803f000

def z1088 : W := mkw 0x0045aba000092c00 0x145fffe0001ffc00

def z1089 : W := mkw 0x17efffdf77d04020 0x606fffffff800000

def z1090 : W := mkw 0x3330105fff0490fe 0xe1a0001fff8000ff

def z1091 : W := mkw 0x192ed03ee87ffff0 0x5f7ff01ff87ffff0

def z1092 : W := mkw 0x00cb6ca000092c00 0x1453f9e0001ffc00

def z1093 : W := mkw 0x08cfefa0007b6f00 0x1f7ffff8007ffff0

def z1094 : W := mkw 0x00cfef80007a4a00 0x1e5fffe0007fff00

def z1095 : W := mkw 0x01cef39e60000000 0x406ff1fff8000000

def z1096 : W := mkw 0x18300020887ffffa 0x9f900000007fffff

def z1097 : W := mkw 0x00110c0105080a0a 0xbffc0e1807e00fff

def z1098 : W := mkw 0x0104d00ae80490c0 0x5073f007f81ff0c0

def z1099 : W := mkw 0x084b2ca0007b6f00 0x1e5fffe0007fff00

def z1100 : W := mkw 0x06cb3fd737800000 0x606fffffff800000

def z1101 : W := mkw 0x80158b69deaf8ddd 0xffff8fffffff8fff

def z1102 : W := mkw 0x912ec31c40f24131 0x090c001800600030

def z1103 : W := mkw 0x225138c3be0cb8cc 0x60a00007fe0000cc

def z1104 : W := mkw 0x20300020885dbcec 0x1d900000007ffcfc

def z1105 : W := mkw 0x0001084116000000 0x606389e7fe000000

def z1106 : W := mkw 0x001b0c01845c0a88 0xbfff0e1f87fc0fff

def z1107 : W := mkw 0x00110c01850c0a8a 0xbfff0e1f87fc0fff

def z1108 : W := mkw 0x0fcfffdf77a24100 0x606fffffff800000

def z1109 : W := mkw 0x800000685a818455 0xfffc8ff87fe38fff

def z1110 : W := mkw 0x80200020887785f5 0x9f900000007f8fff

def z1111 : W := mkw 0xa25128e116892c0d 0xa48009e007800c0f

def z1112 : W := mkw 0x07cfff9f65000000 0x406ffffff8000000

def z1113 : W := mkw 0x2ad12ce116092e0c 0x248009e006000c0c

def z1114 : W := mkw 0x07cb7cd737000000 0x4003f1e7f8000000

def z1115 : W := mkw 0x87cfffdf77800011 0xe16fffffff800033

def z1116 : W := mkw 0x912ed35efaf6d1f5 0xebac061fffe003ff

def z1117 : W := mkw 0x001b0c1505080a0a 0xa6ef0e1f87800f0f

def z1118 : W := mkw 0x080ec320007b6f00 0x1e5fffe0007fff00

def z1119 : W := mkw 0x07cfffdf77882800 0x606fffffff9c7000

def z1120 : W := mkw 0x1120101ee876d0f0 0x5973f01ff87ff0f0

def z1121 : W := mkw 0x800b0c350d238555 0xbfff0e1f87e38fff

def z1122 : W := mkw 0x00cee38000724000 0x185ff1e0007ff000

def z1123 : W := mkw 0x08efefb4007b6f20 0x1f5ffff8007fff30

def z1124 : W := mkw 0x19efefb4007b6f20 0x1e5fffe0007fff00

def z1125 : W := mkw 0x225b3ce3be5dbecc 0x7effffe7fe7fffcc

def z1126 : W := mkw 0x912ed71ee9f6d3f3 0xdb7ff61ff9fff3f3

def z1127 : W := mkw 0x22513ce3bf0dbece 0x74f3f9e7fe1ffccc

def z1128 : W := mkw 0x00300015855c0aaa 0xbffc0e1f87fc0fff

def z1129 : W := mkw 0x07dfffdf77880a0a 0xffffffffffe00fff

def z1130 : W := mkw 0x07c5ffdf77800000 0x6020ffffff800000

def z1131 : W := mkw 0x152ed01ee9f6d0f0 0x597ff01ff9fff0f0

def z1132 : W := mkw 0x06c5bfcb77800000 0x606fffffff800000

def z1133 : W := mkw 0x00049002a82690c0 0x587ff007f87ff0c0

def z1134 : W := mkw 0x058fcf1d45800000 0x206f0e1f87800000

def z1135 : W := mkw 0x0daec71c41f24322 0x8b0c061801e00333

def z1136 : W := mkw 0x002b0c15855400a0 0xbfff0e1f87fc0fff

def z1137 : W := mkw 0x17aed75ffff6d0f0 0x692c061fffe000f0

def z1138 : W := mkw 0x22512be116092d0c 0x26800fe006000f0c

def z1139 : W := mkw 0x112ed01ee876d0f0 0x490ff01ff87ff030

def z1140 : W := mkw 0x112ed07efa77d4f4 0x7dfff9fffe7ffcfc

def z1141 : W := mkw 0x8000002008238555 0x0000000000038000

def z1142 : W := mkw 0x225138e3be0dbccc 0x6483f9e7fe1ffc0c

def z1143 : W := mkw 0xa25128e116092d0d 0xa68009e006000f0f

def z1144 : W := mkw 0x00310c15850c0aaa 0xbffc0e1f87e00fff

def z1145 : W := mkw 0x225138e3be0dbccc 0xf5f3f9ffff9ffcff

def z1146 : W := mkw 0xa255bbebfeafbddd 0x74f3f9e7fe1ffccc

def z1147 : W := mkw 0x8d8ec71c41f24311 0x8b0c061801e00333

def z1148 : W := mkw 0x07cfffdf77a20010 0x696fffffffe00030

def z1149 : W := mkw 0x025138e3b60d2c88 0x74f3f9e7fe1ffccc

def z1150 : W := mkw 0x15aec71c41f24232 0x8b0c061801e00333

def z1151 : W := mkw 0x0fcfffdf77fa4b00 0x7e7ffffffffc0f00

def z1152 : W := mkw 0x10efef808876d0f0 0x195fffe0007ff0f0

def z1153 : W := mkw 0x225128e116092c0c 0x34f009e006000ccc

def z1154 : W := mkw 0x225128e116092c0c 0xbffc0ff807e00fff

def z1155 : W := mkw 0x8fc4f3ea7aa3e555 0x4000f1e07803f000

def z1156 : W := mkw 0x112ed35efaf6d0f0 0x797ffffffffff0f0

def z1157 : W := mkw 0x90300020887fdfff 0x9f900000007fffff

def z1158 : W := mkw 0x225128a104092c08 0x1453f9e0001ffc00

def z1159 : W := mkw 0x08dfefa1057b6f0a 0x1e5fffe0007fff00

def z1160 : W := mkw 0xa25138e3be0dbcdd 0xf5f3f9e7fe1ffcff

def z1161 : W := mkw 0x8045aba840ab2d11 0x9f5ffff801ffff33

def z1162 : W := mkw 0x06cfffc337800000 0x606fffe7ff800000

def z1163 : W := mkw 0x225138a3ac0dbcc8 0x5473f9e7f81ffcc0

def z1164 : W := mkw 0x2240308220003000 0x0000700000007000

def z1165 : W := mkw 0x22101042ba0490cc 0x40800000780000cc

def z1166 : W := mkw 0x17efffdfff8490f0 0x616fffffff8000f0

def z1167 : W := mkw 0x28db6ca0885dfecc 0x14937000001ffccc

def z1168 : W := mkw 0xa0100020880dbdcd 0x96900000001fffcf

def z1169 : W := mkw 0x00512ca105092e0a 0xb6d3ffe0079fff0f

def z1170 : W := mkw 0x01cfffde72800000 0x606fffffff800000

def z1171 : W := mkw 0x9104936a7aa39555 0x400081e078038000

def z1172 : W := mkw 0x084020a0007b6f00 0x1e10f1e0007fff00

def z1173 : W := mkw 0x97c4f3ea7aa3d555 0x4000f1e07803f000

def z1174 : W := mkw 0x112ed01ee876d0f0 0x5f7ffe1ff87ffff0

def z1175 : W := mkw 0x20300020885dbeee 0x14900000001ffccc

def z1176 : W := mkw 0x87cfffdf77800005 0xe0efffffff80000f

def z1177 : W := mkw 0x225138e336092c0c 0x74f3f9e7fe1ffc0c

def z1178 : W := mkw 0x224020e012012404 0x000001e000000000

def z1179 : W := mkw 0x084128a0002b6d00 0x1453f9e0001ffc00

def z1180 : W := mkw 0x225128e116092e0e 0xa68009e006000f0f

def z1181 : W := mkw 0x201b0c20885dbecc 0x1edf0e00007fffcc

def z1182 : W := mkw 0x07cffbdf76800000 0x606ff9fffe000000

def z1183 : W := mkw 0x112ed01ee876d0f0 0x7dfff81ffe7ffcfc

def z1184 : W := mkw 0x265138e3bf8dbccc 0x74f3f9e7ff9ffccc

def z1185 : W := mkw 0x337b7c97a55c7aaa 0x00037007801c7000

def z1186 : W := mkw 0x00110c01850c0a8a 0xb6f30e07879c0fcf

def z1187 : W := mkw 0x00300000805c0aaa 0xbffc0e1807fc0fff

def z1188 : W := mkw 0x8884c3685aa3c555 0xfffc8ff87fe38fff

def z1189 : W := mkw 0x8704936a7aa38555 0x400081e078038000

def z1190 : W := mkw 0x0584c30840800000 0x0000000000000000

def z1191 : W := mkw 0x224138c336003000 0x6063f9e7fe007000

def z1192 : W := mkw 0x227b3c97a55c3aaa 0xbfff7e1f87fc7fff

def z1193 : W := mkw 0x225138e3bf0dbcce 0xf4f3f9e7ff9ffccf

def z1194 : W := mkw 0x80100020882f8ddd 0x9f900000007f8fff

def z1195 : W := mkw 0x80300020882785ff 0x9f90000000638fff

def z1196 : W := mkw 0x004b2cb505092c00 0x347fffff879ffc00

def z1197 : W := mkw 0x20110820880dbccc 0x14d30800001ffccc

def z1198 : W := mkw 0xa244b3ea7aa3b555 0xfffcfff87fe3ffff

def z1199 : W := mkw 0x3730105fff8490fc 0x61a0001fff8000fc

def z1200 : W := mkw 0x8000036012810505 0xbffc0ff807e00fff

def z1201 : W := mkw 0x112a5016a854d0e0 0x597ff01ff87ff0f0

def z1202 : W := mkw 0x08cfefa000596e00 0x145fffe0001ffc00

def z1203 : W := mkw 0x08c5efa0002b6f00 0x1653ffe0001fff00

def z1204 : W := mkw 0x08efefb4017b6f22 0x1e5fffe0007fff00

def z1205 : W := mkw 0x30100020882ffcdc 0x14900000001ffccc

def z1206 : W := mkw 0x024b38d736000000 0x606ff9fffe000000

def z1207 : W := mkw 0x912ed03ee877d5f5 0xdffff01ff87fffff

def z1208 : W := mkw 0x08cfefa840fb6f00 0x1e5ffff801ffff00

def z1209 : W := mkw 0x0745bbdf77800000 0x606fffffff800000

def z1210 : W := mkw 0x224030e2ba05b4c4 0x4003f1e7f81ff000

def z1211 : W := mkw 0x07cb7cdf77800000 0x6063f9ffff800000

def z1212 : W := mkw 0x003b0c00805c0aaa 0x9fdf0e00007c0fff

def z1213 : W := mkw 0x024138c336000000 0xffffffffffe00fff

def z1214 : W := mkw 0x08cfefa0007b6f00 0x185ff1e0007ff000

def z1215 : W := mkw 0x225138e3b60d3c88 0x7473f9e7fe1ffc00

def z1216 : W := mkw 0x000ec00000724000 0x080c000000600000

def z1217 : W := mkw 0x1120105efa0490f4 0x61a0001ffe0000fc

def z1218 : W := mkw 0x002a1016a85490e0 0x5073f007f81ff0c0

def z1219 : W := mkw 0x20100020880594cc 0x1490000000038ccc

def z1220 : W := mkw 0x024138c336080800 0x7473f9e7fe1ffc00

def z1221 : W := mkw 0x337fecfd577b6e3e 0xaf8c0ff807e00f3f

def z1222 : W := mkw 0x17efefdddff6d0f0 0x391c0ff807fff0f0

def z1223 : W := mkw 0x126138c336724030 0x6963f9e7fe600030

def z1224 : W := mkw 0x80001302a88491c1 0xd273f607f99ff3c3

def z1225 : W := mkw 0x333ec05d5672403c 0x39dff018067ff03c

def z1226 : W := mkw 0x80048328c8a795d5 0x9f9c061801ffffff

def z1227 : W := mkw 0x222b1c563b589a66 0xdf5f0e1879fc0f33

def z1228 : W := mkw 0x116128bc40092c30 0x1553f9f8001ffc30

def z1229 : W := mkw 0x8004934afaa691d5 0xebac061fffe003ff

def z1230 : W := mkw 0x221000411600000c 0x30d3f000061ff00c

def z1231 : W := mkw 0x0a4138c336724300 0x6a63f9e7fe600300

def z1232 : W := mkw 0x132ed05ffe76d0f0 0x692c001ffe6000f0

def z1233 : W := mkw 0x112ec03cc87ffcf0 0x1d1c0018007ffcf0

def z1234 : W := mkw 0x19efffbee87ffff0 0x4f2c0ffff8600ff0

def z1235 : W := mkw 0xa214932be4a71599 0x9f5c8fff81e38f33

def z1236 : W := mkw 0x8245bbab6ca38555 0x9f9f761f81e38fff

def z1237 : W := mkw 0x313ed03e607b6c3c 0x4deff01ff8600c3c

def z1238 : W := mkw 0x090ed03e60092f00 0x466ff01ff8000f00

def z1239 : W := mkw 0x8004936af2a71595 0xaf8f7fff87fc7f3f

def z1240 : W := mkw 0x060ec04117f24000 0x385ff00007fff000

def z1241 : W := mkw 0x003b1c172d589a6a 0xef8cfe187fe3ff3f

def z1242 : W := mkw 0x00348348d2dc0aaa 0x606c8ff87f9c0000

def z1243 : W := mkw 0x0f8ed77f77fb6f00 0x7e3c061fffffff00

def z1244 : W := mkw 0x04801702a98490c0 0x5073f607f99ff0c0

def z1245 : W := mkw 0x024138c336082800 0x7073f9e7fe1ff000

def z1246 : W := mkw 0x226a24f4935526a6 0x9b7f07ff81fc03f3

def z1247 : W := mkw 0x004138a2a80dbcc0 0x442009e7f8000cc0

def z1248 : W := mkw 0x01cfff9e60724000 0x587ffffff87ff000

def z1249 : W := mkw 0x221ec0411672400c 0x38dff000067ff00c

def z1250 : W := mkw 0x08801702a80493c0 0x5273f607f81ff3c0

def z1251 : W := mkw 0x8045abc85aaaa955 0xebaf76187ffc73ff

def z1252 : W := mkw 0x027a34d6b35c0aaa 0xdf9cf7f879fc0fff

def z1253 : W := mkw 0x28dfef808876d3cc 0x0acfffe0006003cc

def z1254 : W := mkw 0x25dfef9cc98490cc 0x00cffff8018000cc

def z1255 : W := mkw 0x0700107f77892c00 0x7430001fff9ffc00

def z1256 : W := mkw 0x07c0708220000000 0xbffc7e1807e00fff

def z1257 : W := mkw 0x01c13f9e60000000 0x40200ffff8000000

def z1258 : W := mkw 0x024128c19e0490c0 0x301009e0061ff0c0

def z1259 : W := mkw 0x116ff8bee87ffcf0 0x4d2c09fff8600cf0

def z1260 : W := mkw 0x007b2cb505592e2a 0xbfdffff807ffff3f

def z1261 : W := mkw 0x20dfef80880490cc 0x00cfffe0000000cc

def z1262 : W := mkw 0x2a9ec7411672430c 0x3adff600067ff30c

def z1263 : W := mkw 0x2240308220003000 0xbffc7e1807e07fff

def z1264 : W := mkw 0x078ed75fff8490c0 0x602c061fff8000c0

def z1265 : W := mkw 0x07cfefdddf8490c0 0x301c0ff8079ff0c0

def z1266 : W := mkw 0x000f8f5d57800000 0x400381e7f8000000

def z1267 : W := mkw 0x08c13fa2a80dbfc0 0x46200fe7f8000fc0

def z1268 : W := mkw 0x054128bc41892c00 0x1453f9f8019ffc00

def z1269 : W := mkw 0x0a001063367b6f00 0x7e300007fe7fff00

def z1270 : W := mkw 0x000f8f5d57800000 0xffff8fffffe00fff

def z1271 : W := mkw 0x07cfeffd57892c00 0x240c0ff807800c00

def z1272 : W := mkw 0x007a24b5855526aa 0xabacf7ff87e3f3ff

def z1273 : W := mkw 0x0a8ed763367b6f00 0x7e3c0607fe7fff00

def z1274 : W := mkw 0x259ed73e61892c0c 0x44eff61ff9800c0c

def z1275 : W := mkw 0x078ed77f77892c00 0x743c061fff9ffc00

def z1276 : W := mkw 0x0f0b1c7f77fb6f00 0x7e7f0e1fffffff00

def z1277 : W := mkw 0xa255ab894caaa959 0xdb7c861879e383f3

def z1278 : W := mkw 0x10efef80880490f0 0x014fffe0000000f0

def z1279 : W := mkw 0x20512880880490cc 0x00c3f9e0000000cc

def z1280 : W := mkw 0x136fe8ddde76d0f0 0x391c09f8067ff0f0

def z1281 : W := mkw 0xa0148348d2ae3999 0xeb6c8ff87ffc7333

def z1282 : W := mkw 0x18200020880dbff0 0x0700000000000ff0

def z1283 : W := mkw 0x088ec720887fffc0 0x1e1c0600007fffc0

def z1284 : W := mkw 0x800b0c350d238555 0x206f0e1f87838000

def z1285 : W := mkw 0x211ed03e60092c0c 0x44eff01ff8000c0c

def z1286 : W := mkw 0x06c12fc19f8490c0 0x30100fe0079ff0c0

def z1287 : W := mkw 0x0200106336092c00 0x74300007fe1ffc00

def z1288 : W := mkw 0x027b3cd737580a2a 0xefefffffffe00f3f

def z1289 : W := mkw 0x00001002a80490c0 0x5073f9e7f81ff0c0

def z1290 : W := mkw 0x126128c19e76d0f0 0x391009e0067ff0f0

def z1291 : W := mkw 0x2010102220092c0c 0x44e3f007f8000c0c

def z1292 : W := mkw 0x08cfffa2a87fffc0 0x4e2c0fe7f8600fc0

def z1293 : W := mkw 0x116138bee80dbcf0 0x452009fff8000cf0

def z1294 : W := mkw 0x202b0c350d51b666 0xab6f0e1f87e3f333

def z1295 : W := mkw 0x0acfefe1167b6f00 0x2e0c0fe006600f00

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5]),(0,[z0,z6,z2,z4,z7,z5]),(0,[z0,z8,z9,z10,z11,z5]),(0,[z12,z0,z13,z1,z2,z5]),(0,[z0,z1,z14,z4,z5,z15])],[(0,[z0,z2,z10,z16,z4,z5]),(0,[z17,z0,z18,z8,z10,z5]),(0,[z0,z19,z10,z20,z4,z5])],[(0,[z0,z21,z2,z14,z4,z5]),(0,[z22,z1,z2,z10,z23,z5]),(0,[z0,z6,z2,z24,z4,z5]),(0,[z25,z0,z26,z2,z4,z5]),(0,[z0,z27,z1,z10,z28,z5]),(0,[z29,z0,z1,z10,z4,z30]),(0,[z12,z0,z31,z1,z2,z5]),(0,[z12,z0,z32,z2,z4,z5]),(0,[z0,z1,z33,z10,z4,z5])],[(0,[z0,z34,z35,z10,z4,z5]),(0,[z0,z10,z36,z28,z4,z5]),(0,[z2,z10,z4,z5,z37,z38])],[(0,[z0,z39,z1,z2,z4,z5]),(0,[z40,z41,z2,z10,z4,z5]),(0,[z42,z43,z0,z2,z10,z4]),(0,[z0,z1,z2,z44,z4,z5]),(0,[z0,z8,z2,z10,z45,z5]),(0,[z46,z0,z18,z8,z10,z5]),(0,[z0,z2,z47,z10,z4,z5]),(0,[z48,z0,z49,z1,z10,z50])],[(0,[z0,z18,z1,z10,z23,z5]),(0,[z51,z0,z27,z2,z10,z5]),(0,[z0,z1,z10,z4,z52,z53]),(0,[z12,z0,z54,z1,z2,z5]),(0,[z0,z55,z2,z9,z14,z5])],[(0,[z0,z56,z2,z10,z4,z5]),(1,[z42,z43,z2,z10,z4]),(0,[z0,z2,z10,z4,z5,z57]),(0,[z0,z58,z2,z10,z4,z5]),(0,[z0,z2,z10,z4,z59,z5]),(0,[z12,z0,z8,z2,z60,z5]),(0,[z0,z2,z61,z14,z4,z5]),(0,[z12,z0,z55,z2,z4,z5]),(0,[z0,z2,z14,z4,z62,z5])],[(0,[z0,z1,z2,z14,z23,z5]),(0,[z8,z2,z63,z10,z4,z5]),(0,[z12,z0,z8,z2,z64,z5]),(0,[z0,z65,z10,z28,z4,z7]),(0,[z0,z18,z66,z10,z4,z5])],[(0,[z0,z67,z2,z10,z4,z5]),(0,[z0,z68,z1,z10,z4,z5]),(0,[z69,z0,z2,z10,z4,z5]),(0,[z0,z2,z10,z70,z24,z5]),(0,[z0,z71,z72,z1,z10,z5]),(0,[z73,z12,z0,z18,z1,z5]),(0,[z48,z12,z0,z1,z2,z74]),(0,[z75,z0,z76,z2,z10,z5])],[(0,[z0,z1,z2,z10,z77,z5]),(0,[z0,z78,z8,z2,z10,z5]),(0,[z0,z2,z10,z79,z4,z5]),(0,[z0,z80,z2,z81,z4,z5]),(0,[z0,z1,z2,z10,z82,z5]),(0,[z0,z83,z84,z10,z4,z5]),(0,[z0,z18,z85,z8,z10,z5]),(0,[z86,z12,z0,z8,z2,z5]),(0,[z17,z0,z1,z2,z4,z87])],[(0,[z48,z0,z1,z2,z10,z23]),(0,[z0,z18,z8,z88,z10,z5]),(0,[z0,z18,z8,z10,z5,z89]),(0,[z12,z0,z8,z90,z2,z5]),(0,[z0,z18,z91,z1,z92,z5]),(0,[z0,z93,z2,z10,z4,z5])],[(0,[z94,z21,z2,z95,z4,z5]),(0,[z0,z41,z35,z10,z4,z5]),(0,[z0,z1,z10,z96,z4,z5]),(0,[z0,z1,z2,z10,z97,z5]),(0,[z0,z98,z2,z10,z4,z5]),(0,[z0,z8,z2,z10,z99,z5]),(0,[z2,z10,z24,z4,z5,z38]),(0,[z0,z18,z100,z1,z4,z5]),(0,[z12,z0,z1,z2,z14,z5]),(0,[z0,z1,z2,z60,z4,z74])],[(0,[z0,z1,z101,z10,z4,z5]),(0,[z102,z0,z1,z2,z23,z5]),(0,[z0,z2,z10,z24,z103,z5]),(0,[z0,z104,z2,z10,z4,z5]),(0,[z0,z1,z2,z10,z105,z5])],[(0,[z106,z1,z2,z10,z4,z5]),(0,[z107,z2,z10,z108,z4,z5]),(0,[z0,z109,z2,z10,z4,z5]),(0,[z0,z1,z10,z110,z4,z111]),(0,[z112,z0,z1,z14,z4,z5]),(0,[z0,z1,z113,z10,z4,z5]),(0,[z0,z2,z114,z4,z5,z115])],[(0,[z0,z2,z10,z4,z5,z116]),(0,[z0,z1,z2,z117,z118,z5]),(0,[z0,z18,z8,z10,z119,z5]),(0,[z12,z0,z18,z8,z10,z5]),(0,[z12,z0,z120,z1,z2,z5]),(0,[z0,z1,z121,z9,z10,z5]),(0,[z0,z122,z10,z24,z4,z5]),(0,[z1,z2,z10,z4,z123,z5])],[(0,[z0,z1,z2,z10,z124,z5]),(0,[z0,z1,z10,z4,z5,z125]),(0,[z0,z1,z2,z10,z126,z50])]],
   [[(0,[z12,z0,z8,z127,z2,z5]),(0,[z0,z1,z128,z14,z4,z5]),(0,[z0,z1,z129,z14,z4,z5]),(0,[z130,z0,z41,z2,z10,z4]),(0,[z0,z1,z131,z10,z4,z5]),(0,[z132,z18,z1,z10,z4,z5]),(0,[z12,z0,z1,z2,z5,z133])],[(0,[z134,z0,z8,z2,z10,z4]),(0,[z12,z0,z1,z2,z23,z5]),(0,[z135,z0,z1,z119,z4,z5])],[(0,[z0,z136,z2,z10,z4,z5]),(0,[z0,z137,z2,z10,z4,z5]),(0,[z0,z138,z2,z10,z4,z5]),(0,[z0,z1,z10,z4,z139,z5]),(0,[z0,z8,z10,z28,z4,z5]),(0,[z12,z0,z140,z1,z2,z5]),(0,[z0,z2,z10,z4,z5,z141]),(0,[z142,z1,z10,z143,z4,z5]),(0,[z132,z1,z2,z14,z4,z5])],[(0,[z0,z2,z10,z4,z5,z144]),(0,[z0,z1,z145,z10,z4,z5]),(0,[z0,z1,z10,z4,z146,z5]),(0,[z0,z1,z2,z147,z4,z5]),(0,[z0,z8,z2,z14,z148,z5]),(0,[z12,z0,z27,z1,z2,z5]),(0,[z12,z0,z66,z2,z4,z5]),(0,[z0,z149,z2,z10,z4,z5]),(0,[z0,z150,z2,z10,z5,z151])],[(0,[z0,z76,z2,z10,z4,z5]),(0,[z0,z18,z8,z60,z10,z5]),(0,[z12,z0,z8,z152,z2,z5]),(0,[z0,z8,z2,z61,z10,z5]),(0,[z12,z0,z91,z1,z153,z5]),(0,[z1,z2,z10,z4,z5,z154])],[(0,[z155,z156,z10,z28,z4,z5]),(0,[z157,z8,z2,z10,z4,z5]),(0,[z0,z8,z2,z92,z4,z5]),(0,[z0,z2,z10,z158,z4,z5]),(0,[z12,z0,z159,z2,z160,z5]),(0,[z0,z161,z1,z10,z4,z5]),(0,[z17,z0,z1,z2,z4,z162])],[(0,[z12,z134,z0,z1,z2,z4]),(0,[z0,z18,z8,z163,z10,z5]),(0,[z1,z2,z10,z4,z164,z5]),(0,[z0,z1,z10,z165,z4,z5])],[(0,[z12,z0,z166,z1,z2,z5]),(0,[z0,z1,z2,z167,z4,z5]),(0,[z168,z18,z1,z169,z4,z5]),(0,[z170,z0,z8,z2,z10,z5]),(0,[z43,z2,z10,z4,z171,z5]),(0,[z0,z1,z2,z4,z5,z172]),(1,[z0,z80,z72,z2,z5]),(0,[z0,z1,z2,z4,z5,z173]),(0,[z18,z1,z10,z4,z5,z174]),(0,[z0,z2,z10,z175,z4,z5]),(0,[z12,z0,z18,z1,z5,z50])],[(0,[z0,z176,z117,z177,z10,z5]),(0,[z1,z2,z10,z4,z5,z178]),(0,[z12,z179,z0,z18,z1,z5]),(0,[z0,z1,z90,z180,z28,z5]),(0,[z0,z1,z90,z10,z181,z5])],[(0,[z12,z182,z0,z8,z2,z5]),(0,[z94,z1,z128,z95,z4,z5]),(0,[z94,z1,z129,z95,z4,z5]),(0,[z0,z1,z10,z183,z184,z5]),(0,[z0,z8,z185,z10,z4,z5]),(0,[z186,z0,z1,z2,z4,z5]),(0,[z12,z130,z0,z8,z2,z5])],[(0,[z182,z1,z185,z10,z4,z5]),(0,[z187,z0,z26,z83,z4,z5]),(0,[z12,z0,z8,z2,z119,z5]),(0,[z0,z188,z8,z10,z4,z5]),(0,[z0,z2,z61,z189,z4,z5]),(0,[z0,z1,z190,z10,z4,z5])],[(0,[z0,z1,z2,z191,z4,z5]),(0,[z192,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z10,z193,z5]),(1,[z1,z2,z10,z164,z5]),(0,[z194,z0,z1,z2,z195,z5]),(0,[z12,z1,z2,z4,z5,z174]),(0,[z0,z18,z65,z10,z4,z7]),(0,[z0,z196,z2,z10,z4,z5]),(0,[z0,z1,z2,z197,z4,z5])],[(0,[z0,z2,z10,z4,z198,z5]),(0,[z0,z1,z10,z199,z4,z5]),(0,[z0,z2,z10,z4,z200,z5]),(0,[z0,z159,z2,z14,z4,z5])],[(0,[z0,z1,z201,z10,z4,z5]),(0,[z0,z1,z202,z203,z4,z5]),(1,[z0,z2,z10,z204,z5]),(0,[z12,z0,z1,z205,z160,z5])],[(0,[z0,z2,z10,z206,z4,z5]),(0,[z207,z208,z2,z10,z195,z5]),(0,[z12,z207,z1,z2,z195,z5]),(0,[z0,z209,z1,z10,z4,z5]),(0,[z42,z0,z18,z8,z10,z5]),(0,[z0,z210,z2,z10,z4,z5]),(0,[z0,z1,z2,z4,z5,z211]),(0,[z212,z213,z2,z10,z4,z5]),(0,[z0,z8,z10,z4,z5,z214]),(0,[z0,z1,z2,z4,z5,z215])],[(0,[z134,z155,z2,z10,z4,z5]),(0,[z12,z0,z1,z216,z2,z4]),(0,[z0,z1,z2,z10,z184,z5]),(0,[z12,z168,z0,z8,z2,z5]),(0,[z0,z1,z217,z10,z4,z5]),(0,[z42,z12,z0,z8,z2,z5]),(0,[z0,z8,z2,z10,z218,z5]),(0,[z0,z2,z219,z24,z4,z5]),(0,[z0,z220,z2,z10,z4,z5])]],
   [[(0,[z12,z0,z1,z221,z4,z5]),(0,[z0,z1,z2,z222,z4,z5]),(0,[z0,z223,z177,z10,z4,z5]),(0,[z224,z0,z18,z8,z10,z5]),(0,[z0,z49,z10,z24,z4,z5])],[(0,[z43,z225,z0,z2,z10,z4]),(0,[z0,z18,z1,z10,z226,z5]),(0,[z132,z1,z10,z4,z5,z227])],[(0,[z0,z18,z1,z10,z4,z228]),(0,[z0,z34,z2,z10,z23,z5]),(0,[z12,z0,z1,z2,z229,z5]),(0,[z0,z18,z1,z10,z230,z5]),(0,[z0,z18,z1,z10,z231,z5]),(0,[z0,z1,z232,z14,z4,z5]),(0,[z0,z1,z14,z4,z5,z227])],[(0,[z12,z0,z1,z233,z2,z5]),(0,[z0,z1,z185,z10,z234,z5]),(0,[z12,z0,z83,z235,z4,z5]),(1,[z0,z2,z236,z4,z5]),(0,[z0,z237,z2,z10,z4,z5]),(0,[z12,z0,z18,z1,z52,z5]),(0,[z0,z1,z2,z238,z239,z5])],[(0,[z0,z18,z8,z177,z10,z5]),(0,[z240,z12,z0,z18,z1,z5]),(0,[z12,z0,z241,z1,z2,z5])],[(0,[z48,z12,z0,z1,z2,z5]),(0,[z0,z55,z10,z11,z4,z5]),(0,[z194,z1,z2,z4,z5,z38])],[(0,[z242,z0,z68,z1,z10,z4]),(0,[z0,z243,z1,z10,z4,z5]),(0,[z0,z18,z244,z1,z10,z5]),(0,[z245,z12,z0,z8,z2,z5]),(0,[z12,z0,z18,z1,z7,z5]),(0,[z12,z0,z18,z1,z246,z5])],[(0,[z0,z1,z2,z4,z247,z5]),(0,[z0,z1,z2,z4,z248,z5]),(0,[z12,z0,z65,z2,z4,z7]),(0,[z0,z1,z249,z4,z250,z5]),(0,[z135,z12,z0,z18,z1,z5]),(1,[z251,z0,z18,z1,z5]),(0,[z0,z18,z10,z4,z200,z5])],[(0,[z0,z1,z2,z10,z252,z5]),(0,[z12,z182,z1,z127,z4,z5]),(0,[z0,z8,z2,z253,z4,z5]),(0,[z0,z55,z90,z2,z10,z5]),(0,[z12,z0,z1,z2,z254,z5])],[(0,[z0,z1,z10,z28,z255,z5]),(0,[z0,z8,z2,z10,z256,z5]),(0,[z12,z0,z18,z8,z4,z5]),(0,[z0,z2,z10,z4,z5,z257]),(0,[z0,z2,z10,z45,z258,z5]),(0,[z12,z0,z18,z1,z74,z5]),(0,[z0,z1,z10,z4,z259,z30]),(0,[z260,z0,z1,z2,z4,z5]),(0,[z0,z150,z2,z10,z4,z5])],[(0,[z0,z261,z1,z2,z4,z5]),(0,[z0,z18,z8,z10,z169,z5]),(0,[z0,z41,z2,z10,z23,z5]),(0,[z0,z262,z1,z10,z4,z5]),(0,[z0,z18,z10,z24,z263,z5])],[(0,[z0,z1,z2,z264,z4,z5]),(0,[z242,z12,z0,z1,z2,z10]),(0,[z0,z176,z84,z10,z4,z5]),(0,[z0,z8,z2,z9,z10,z5]),(0,[z0,z2,z10,z265,z4,z266])],[(0,[z0,z1,z267,z10,z4,z5]),(0,[z0,z18,z1,z10,z268,z5]),(0,[z0,z269,z2,z10,z4,z5]),(0,[z0,z8,z2,z10,z255,z5]),(0,[z0,z1,z270,z10,z4,z5]),(0,[z0,z1,z10,z70,z271,z5]),(0,[z0,z18,z8,z1,z14,z5]),(0,[z12,z0,z18,z1,z239,z5]),(0,[z12,z0,z18,z1,z90,z5]),(0,[z1,z10,z28,z4,z5,z272])],[(0,[z273,z0,z8,z2,z4,z5]),(0,[z0,z10,z274,z28,z4,z5]),(0,[z75,z0,z1,z10,z28,z5]),(0,[z0,z2,z10,z4,z5,z275]),(0,[z194,z0,z1,z2,z4,z5])],[(0,[z0,z1,z2,z10,z4,z5]),(0,[z0,z1,z2,z276,z10,z4]),(0,[z0,z277,z2,z10,z4,z5]),(0,[z12,z0,z1,z2,z4,z228]),(0,[z0,z8,z2,z10,z24,z5]),(1,[z0,z18,z8,z10,z5]),(0,[z0,z278,z2,z10,z4,z5])],[(0,[z0,z279,z2,z10,z4,z5]),(1,[z12,z0,z8,z2,z5]),(0,[z0,z280,z1,z10,z4,z5]),(0,[z0,z281,z249,z24,z4,z5]),(0,[z12,z0,z1,z2,z5,z282]),(0,[z12,z283,z1,z2,z4,z5])]],
   [[(0,[z0,z2,z10,z4,z284,z5]),(0,[z285,z0,z1,z2,z234,z5]),(0,[z0,z176,z286,z177,z10,z5]),(0,[z0,z8,z2,z10,z5,z287]),(0,[z0,z2,z61,z180,z4,z5])],[(0,[z48,z12,z225,z0,z1,z2]),(0,[z0,z31,z1,z10,z28,z5]),(0,[z0,z2,z288,z10,z4,z5]),(0,[z0,z2,z289,z14,z4,z5])],[(0,[z0,z1,z2,z290,z4,z5]),(0,[z0,z1,z2,z291,z4,z5]),(0,[z12,z0,z2,z24,z195,z5]),(0,[z0,z292,z1,z10,z4,z5]),(0,[z0,z18,z1,z60,z4,z293])],[(0,[z0,z294,z2,z10,z4,z5]),(0,[z295,z1,z2,z10,z4,z5]),(0,[z0,z296,z1,z2,z10,z5]),(0,[z0,z18,z8,z10,z14,z5]),(0,[z12,z297,z0,z1,z2,z5]),(0,[z112,z1,z10,z4,z5,z298])],[(0,[z0,z299,z2,z10,z4,z5]),(0,[z12,z0,z68,z1,z2,z5]),(0,[z0,z300,z72,z1,z10,z5]),(0,[z12,z130,z0,z2,z4,z301]),(0,[z12,z0,z1,z90,z28,z5]),(0,[z0,z302,z10,z4,z303,z5])],[(0,[z0,z18,z1,z304,z4,z5]),(0,[z0,z305,z2,z10,z4,z5]),(0,[z0,z2,z14,z4,z5,z306]),(0,[z0,z286,z1,z10,z28,z5]),(0,[z0,z2,z10,z4,z5,z307]),(0,[z0,z308,z1,z9,z10,z5])],[(0,[z12,z0,z8,z2,z169,z5]),(0,[z12,z94,z0,z8,z2,z5]),(0,[z42,z1,z2,z222,z4,z309]),(0,[z0,z6,z2,z310,z4,z5]),(0,[z29,z0,z8,z10,z4,z30]),(0,[z0,z10,z24,z4,z311,z5]),(0,[z0,z2,z10,z4,z5,z37]),(1,[z0,z1,z2,z4,z87]),(0,[z312,z0,z2,z10,z4,z5])],[(0,[z0,z1,z2,z10,z4,z313]),(0,[z0,z8,z2,z10,z314,z5]),(0,[z0,z1,z2,z315,z4,z5]),(0,[z316,z1,z2,z10,z4,z5]),(0,[z194,z0,z2,z4,z5,z37])],[(0,[z134,z155,z156,z2,z10,z4]),(0,[z0,z317,z2,z10,z24,z5]),(0,[z12,z0,z1,z2,z268,z5]),(0,[z0,z1,z2,z318,z4,z5]),(0,[z0,z1,z2,z319,z4,z5]),(0,[z12,z0,z1,z2,z320,z5]),(0,[z0,z18,z26,z321,z4,z5]),(0,[z12,z0,z18,z1,z5,z301]),(0,[z12,z0,z1,z205,z2,z5])],[(0,[z134,z0,z1,z2,z14,z4]),(0,[z12,z0,z322,z2,z4,z5]),(0,[z12,z0,z78,z1,z2,z5]),(0,[z0,z8,z10,z323,z4,z5]),(0,[z240,z0,z27,z1,z10,z5]),(0,[z12,z0,z324,z1,z2,z5])],[(0,[z0,z2,z10,z325,z4,z5]),(0,[z12,z326,z1,z2,z195,z5]),(0,[z327,z0,z1,z2,z4,z5]),(0,[z0,z1,z10,z28,z328,z5]),(0,[z0,z1,z329,z10,z4,z5]),(0,[z0,z8,z2,z248,z148,z5]),(0,[z0,z330,z10,z28,z4,z5]),(0,[z12,z0,z2,z61,z4,z5]),(0,[z12,z0,z2,z4,z5,z115])],[(0,[z12,z0,z8,z156,z2,z5]),(0,[z0,z1,z2,z331,z4,z5]),(0,[z0,z8,z2,z10,z332,z5]),(0,[z0,z2,z10,z4,z5,z333]),(0,[z0,z1,z2,z4,z5,z334])],[(0,[z0,z1,z10,z335,z4,z5]),(0,[z0,z68,z8,z10,z4,z5]),(0,[z12,z0,z8,z2,z321,z5]),(0,[z0,z8,z10,z4,z5,z15]),(0,[z0,z336,z91,z1,z2,z5]),(0,[z0,z18,z61,z10,z4,z5])],[(0,[z0,z8,z2,z10,z337,z5]),(0,[z0,z1,z2,z4,z338,z5]),(0,[z0,z18,z1,z10,z339,z5]),(0,[z0,z2,z10,z340,z4,z5]),(0,[z341,z0,z1,z2,z4,z5]),(0,[z0,z342,z1,z2,z10,z4]),(0,[z1,z2,z14,z4,z5,z174]),(0,[z0,z2,z10,z4,z343,z5]),(0,[z251,z0,z18,z1,z4,z5]),(0,[z240,z0,z1,z4,z250,z5])],[(0,[z0,z344,z2,z10,z4,z5]),(0,[z0,z1,z2,z10,z345,z5]),(0,[z12,z0,z1,z121,z2,z5]),(0,[z0,z2,z10,z346,z4,z5]),(1,[z12,z0,z18,z24,z5]),(0,[z130,z347,z0,z2,z10,z4]),(0,[z0,z348,z2,z10,z4,z5]),(0,[z12,z0,z2,z4,z349,z5])],[(0,[z170,z0,z1,z2,z14,z5]),(0,[z12,z0,z1,z2,z304,z5]),(0,[z0,z208,z2,z14,z4,z5]),(0,[z12,z0,z8,z2,z14,z5]),(0,[z0,z1,z281,z350,z4,z5]),(0,[z0,z1,z10,z28,z181,z5]),(0,[z48,z0,z1,z2,z10,z126])]],
   [[(0,[z12,z351,z0,z18,z1,z5]),(0,[z0,z352,z2,z10,z4,z5]),(0,[z0,z353,z2,z10,z4,z5]),(0,[z207,z1,z202,z10,z195,z5]),(0,[z0,z176,z6,z177,z4,z5]),(0,[z0,z308,z10,z24,z4,z5]),(0,[z0,z1,z2,z354,z4,z5])],[(0,[z12,z0,z1,z2,z355,z5]),(0,[z0,z1,z153,z14,z4,z5]),(0,[z157,z2,z10,z24,z4,z5]),(1,[z12,z0,z159,z2,z5])],[(0,[z0,z1,z356,z10,z4,z5]),(0,[z12,z0,z1,z4,z311,z5]),(0,[z0,z357,z10,z24,z4,z5])],[(0,[z0,z1,z10,z4,z5,z358]),(0,[z0,z2,z10,z4,z7,z359]),(0,[z0,z18,z8,z249,z10,z5]),(0,[z360,z1,z2,z10,z4,z5]),(0,[z0,z18,z210,z10,z4,z5]),(0,[z361,z12,z0,z18,z1,z5]),(0,[z1,z362,z2,z10,z4,z5])],[(0,[z0,z1,z2,z10,z363,z5]),(0,[z42,z1,z2,z10,z4,z309]),(0,[z187,z0,z1,z81,z4,z5]),(0,[z0,z8,z2,z9,z14,z5]),(0,[z0,z2,z10,z4,z7,z364]),(0,[z365,z1,z2,z10,z4,z5]),(0,[z366,z0,z1,z2,z4,z367])],[(0,[z0,z1,z10,z368,z4,z5]),(0,[z0,z369,z2,z14,z4,z5]),(0,[z0,z370,z2,z10,z4,z5]),(0,[z0,z18,z1,z10,z371,z5]),(0,[z0,z26,z2,z372,z4,z5]),(0,[z8,z2,z10,z4,z5,z373]),(0,[z0,z65,z2,z10,z4,z257]),(0,[z0,z1,z90,z189,z28,z5]),(0,[z0,z2,z10,z4,z5,z374]),(0,[z0,z1,z375,z10,z4,z5])],[(0,[z0,z2,z10,z4,z5,z376]),(0,[z0,z324,z1,z249,z4,z5]),(0,[z377,z18,z1,z10,z4,z5])],[(0,[z0,z1,z10,z4,z5,z378]),(1,[z0,z379,z10,z4,z5]),(0,[z0,z18,z1,z10,z5,z380]),(0,[z381,z1,z2,z10,z4,z5]),(0,[z0,z1,z2,z10,z5,z382])],[(0,[z0,z1,z35,z222,z4,z5]),(0,[z42,z1,z2,z291,z4,z309]),(0,[z0,z176,z177,z10,z4,z5]),(0,[z0,z1,z2,z117,z14,z5]),(0,[z0,z1,z281,z383,z4,z5]),(0,[z12,z0,z18,z1,z160,z5]),(0,[z377,z1,z2,z14,z4,z5])],[(0,[z12,z0,z1,z2,z339,z5]),(0,[z0,z18,z208,z10,z4,z5]),(0,[z17,z0,z8,z2,z4,z162]),(0,[z0,z1,z384,z10,z4,z5])],[(0,[z0,z1,z2,z385,z4,z5]),(0,[z48,z194,z0,z1,z2,z50])],[(0,[z0,z1,z2,z10,z4,z386]),(0,[z94,z2,z95,z24,z4,z5]),(0,[z0,z8,z9,z10,z28,z5]),(0,[z251,z0,z330,z2,z4,z5])],[(0,[z0,z1,z2,z4,z387,z5]),(0,[z0,z388,z2,z10,z4,z5]),(0,[z0,z389,z1,z10,z4,z5]),(1,[z0,z390,z2,z10,z5]),(0,[z0,z10,z391,z28,z4,z5]),(0,[z392,z1,z2,z10,z4,z5]),(0,[z12,z0,z302,z1,z2,z5]),(0,[z0,z393,z2,z14,z4,z5]),(0,[z0,z2,z10,z394,z4,z5])],[(0,[z12,z0,z1,z2,z395,z5]),(0,[z0,z2,z396,z310,z4,z5]),(0,[z0,z2,z10,z4,z397,z5])],[(0,[z187,z0,z1,z398,z4,z5]),(0,[z94,z369,z2,z95,z4,z5]),(0,[z0,z8,z2,z203,z4,z5]),(0,[z12,z0,z18,z26,z1,z5]),(0,[z0,z2,z10,z24,z4,z399]),(0,[z0,z2,z10,z4,z257,z301]),(0,[z0,z400,z2,z10,z4,z5]),(0,[z12,z29,z0,z1,z4,z30])],[(0,[z0,z1,z2,z117,z401,z5]),(0,[z0,z8,z205,z10,z4,z5]),(0,[z0,z18,z336,z1,z4,z5]),(0,[z12,z0,z210,z2,z4,z5]),(0,[z12,z0,z223,z18,z1,z5]),(0,[z0,z18,z402,z1,z10,z5]),(0,[z0,z1,z2,z403,z4,z5]),(0,[z0,z2,z404,z14,z4,z5])]],
   [[(0,[z0,z322,z2,z10,z4,z5]),(0,[z0,z1,z2,z405,z10,z5]),(0,[z0,z1,z406,z14,z4,z5]),(0,[z347,z1,z407,z10,z4,z5]),(0,[z0,z390,z1,z2,z10,z5]),(0,[z0,z1,z9,z10,z408,z5]),(0,[z0,z409,z2,z10,z4,z5])],[(0,[z0,z410,z1,z2,z10,z5]),(0,[z12,z0,z1,z28,z195,z5]),(0,[z0,z8,z2,z4,z5,z411]),(0,[z25,z0,z2,z4,z412,z5]),(0,[z0,z413,z2,z10,z4,z5])],[(0,[z0,z1,z2,z414,z4,z5]),(0,[z1,z2,z10,z4,z5,z298]),(0,[z12,z0,z1,z2,z415,z5]),(0,[z0,z18,z80,z8,z10,z5]),(0,[z12,z12,z0,z8,z2,z5]),(0,[z0,z2,z10,z24,z416,z5]),(1,[z0,z1,z10,z181,z5]),(0,[z0,z417,z2,z10,z4,z5]),(0,[z48,z0,z418,z2,z10,z50])],[(0,[z419,z0,z18,z8,z10,z5]),(0,[z0,z1,z10,z420,z4,z5]),(0,[z12,z0,z1,z2,z5,z380]),(0,[z0,z55,z2,z14,z4,z5])],[(0,[z0,z2,z10,z421,z4,z5]),(0,[z0,z422,z2,z10,z4,z5]),(0,[z0,z1,z2,z423,z23,z5]),(0,[z12,z0,z18,z83,z1,z5]),(0,[z0,z8,z19,z2,z10,z5]),(0,[z0,z1,z90,z10,z11,z5]),(0,[z0,z1,z60,z28,z4,z293]),(0,[z0,z2,z9,z36,z14,z5])],[(0,[z242,z0,z18,z1,z10,z4]),(0,[z12,z0,z208,z2,z4,z5]),(0,[z0,z1,z2,z424,z4,z5]),(0,[z130,z0,z2,z14,z4,z301]),(0,[z187,z0,z425,z119,z4,z5]),(1,[z0,z18,z55,z10,z5]),(0,[z157,z1,z10,z28,z4,z5]),(0,[z0,z10,z36,z11,z4,z5]),(0,[z0,z1,z426,z9,z14,z5])],[(0,[z0,z1,z35,z10,z4,z5]),(0,[z12,z22,z1,z2,z427,z5]),(0,[z0,z18,z1,z10,z5,z428]),(0,[z0,z1,z429,z10,z4,z5]),(0,[z0,z159,z2,z114,z4,z5])],[(0,[z168,z1,z2,z430,z4,z5]),(0,[z94,z1,z2,z430,z4,z5]),(0,[z194,z0,z1,z2,z427,z5]),(0,[z0,z18,z1,z10,z234,z5]),(0,[z0,z18,z1,z10,z431,z5]),(0,[z0,z10,z24,z28,z4,z5]),(0,[z12,z0,z1,z432,z2,z5])],[(0,[z0,z19,z177,z10,z4,z5]),(0,[z0,z1,z433,z10,z4,z5]),(0,[z12,z0,z308,z1,z4,z5]),(0,[z0,z1,z10,z5,z151,z434])],[(0,[z0,z2,z10,z4,z435,z5]),(0,[z0,z1,z2,z14,z234,z5]),(0,[z0,z1,z2,z436,z4,z5]),(0,[z0,z18,z1,z10,z437,z5]),(0,[z0,z18,z1,z10,z438,z5])],[(0,[z0,z1,z221,z10,z4,z5]),(0,[z0,z439,z2,z10,z4,z5]),(0,[z207,z2,z10,z24,z195,z5]),(0,[z0,z1,z35,z291,z4,z5]),(0,[z12,z225,z0,z8,z2,z5]),(0,[z0,z18,z440,z1,z10,z5]),(0,[z0,z441,z1,z10,z4,z5]),(0,[z0,z2,z114,z24,z4,z5])],[(0,[z0,z442,z2,z10,z4,z5]),(0,[z0,z1,z2,z14,z438,z5]),(0,[z0,z1,z122,z14,z4,z5]),(0,[z0,z1,z2,z4,z443,z162]),(0,[z0,z10,z4,z5,z37,z214])],[(0,[z22,z1,z2,z304,z427,z5]),(0,[z0,z1,z2,z10,z444,z445])],[(0,[z446,z0,z1,z2,z10,z4]),(0,[z0,z1,z447,z10,z4,z5]),(0,[z1,z2,z430,z169,z4,z5]),(0,[z0,z1,z2,z10,z5,z448]),(0,[z22,z2,z10,z24,z427,z5]),(0,[z273,z0,z1,z2,z4,z228]),(0,[z0,z286,z26,z2,z10,z5]),(0,[z0,z244,z235,z10,z4,z5])],[(0,[z0,z2,z10,z4,z5,z449]),(0,[z0,z80,z2,z236,z4,z5]),(0,[z0,z2,z10,z4,z450,z5]),(0,[z0,z8,z10,z4,z5,z227]),(0,[z0,z18,z1,z10,z408,z5])],[(0,[z0,z1,z2,z10,z4,z451]),(0,[z0,z452,z2,z10,z4,z5]),(0,[z94,z1,z95,z28,z4,z5]),(0,[z0,z1,z2,z453,z234,z5]),(0,[z454,z1,z2,z10,z4,z5]),(0,[z0,z1,z10,z455,z4,z5]),(0,[z0,z1,z2,z456,z4,z5]),(0,[z0,z390,z84,z2,z10,z5]),(0,[z187,z0,z274,z119,z4,z5]),(0,[z0,z1,z10,z28,z218,z5]),(0,[z0,z1,z2,z457,z4,z5]),(0,[z1,z2,z10,z4,z5,z458]),(0,[z459,z1,z2,z4,z254,z5])]],
   [[(0,[z0,z460,z1,z2,z10,z5]),(0,[z0,z1,z2,z10,z5,z461]),(0,[z0,z84,z10,z28,z4,z5]),(0,[z0,z1,z119,z462,z4,z5]),(0,[z0,z18,z76,z10,z4,z5]),(0,[z0,z1,z426,z14,z4,z5])],[(0,[z0,z1,z202,z14,z4,z5]),(0,[z225,z1,z2,z10,z4,z171]),(0,[z194,z0,z8,z2,z4,z5]),(0,[z0,z418,z2,z10,z4,z5]),(0,[z0,z1,z10,z4,z5,z463]),(0,[z0,z2,z10,z464,z4,z5])],[(0,[z0,z465,z2,z10,z4,z5]),(0,[z12,z419,z0,z18,z1,z5]),(0,[z1,z466,z163,z10,z4,z5]),(0,[z0,z1,z467,z10,z4,z5]),(0,[z0,z65,z41,z2,z10,z4]),(0,[z12,z0,z1,z185,z4,z5]),(0,[z12,z0,z1,z2,z5,z428]),(0,[z0,z18,z91,z1,z10,z5]),(0,[z0,z2,z10,z4,z266,z301]),(0,[z0,z18,z1,z468,z10,z5]),(0,[z0,z18,z1,z4,z5,z469]),(0,[z0,z470,z2,z10,z4,z5])],[(0,[z0,z1,z2,z10,z471,z5]),(0,[z472,z0,z1,z2,z4,z5]),(0,[z12,z0,z1,z2,z234,z5]),(0,[z12,z0,z1,z2,z431,z5]),(0,[z0,z280,z8,z10,z4,z5]),(0,[z12,z0,z8,z72,z2,z5]),(0,[z0,z10,z24,z4,z5,z214]),(0,[z12,z0,z1,z28,z4,z5]),(0,[z0,z1,z2,z9,z238,z5]),(0,[z75,z132,z1,z2,z10,z5]),(0,[z76,z2,z10,z4,z5,z298])],[(0,[z224,z12,z0,z8,z2,z5]),(0,[z0,z8,z10,z11,z4,z5]),(0,[z0,z473,z1,z2,z10,z5]),(0,[z0,z18,z10,z4,z5,z115]),(0,[z1,z10,z28,z4,z5,z38])],[(0,[z0,z474,z1,z10,z4,z5]),(0,[z0,z475,z2,z10,z4,z5]),(0,[z0,z1,z2,z476,z4,z5]),(0,[z0,z1,z10,z4,z5,z477]),(0,[z0,z83,z478,z10,z4,z5]),(0,[z0,z2,z10,z236,z4,z5]),(0,[z130,z2,z10,z4,z174,z301]),(0,[z12,z0,z1,z2,z437,z5]),(0,[z0,z1,z2,z10,z479,z5]),(0,[z251,z0,z18,z1,z10,z5]),(0,[z0,z1,z205,z9,z10,z5]),(0,[z112,z0,z1,z10,z5,z151])],[(0,[z0,z480,z2,z10,z4,z5]),(0,[z12,z0,z8,z2,z5,z481]),(0,[z12,z482,z0,z1,z2,z5]),(0,[z132,z76,z2,z10,z4,z5])],[(0,[z0,z1,z2,z222,z23,z5]),(0,[z0,z2,z310,z320,z4,z5]),(0,[z0,z8,z90,z2,z10,z5]),(0,[z12,z0,z8,z2,z9,z5]),(0,[z12,z0,z483,z1,z2,z5]),(0,[z0,z2,z36,z14,z4,z5])],[(0,[z0,z156,z484,z10,z4,z5]),(0,[z0,z1,z2,z10,z4,z485]),(0,[z0,z1,z2,z486,z4,z5]),(0,[z0,z1,z2,z219,z4,z5]),(0,[z0,z1,z487,z10,z4,z5]),(0,[z0,z1,z2,z4,z5,z488])],[(0,[z12,z0,z1,z406,z4,z5]),(0,[z12,z0,z18,z1,z24,z5]),(0,[z489,z1,z2,z10,z4,z5])],[(0,[z0,z235,z10,z4,z490,z5]),(0,[z0,z18,z491,z8,z10,z5]),(0,[z12,z0,z8,z2,z249,z5]),(0,[z12,z29,z0,z8,z2,z5]),(0,[z0,z492,z1,z2,z4,z5]),(0,[z132,z1,z2,z10,z5,z151])],[(0,[z0,z493,z1,z10,z4,z5]),(0,[z494,z12,z0,z1,z2,z5]),(0,[z0,z6,z235,z2,z4,z5]),(0,[z0,z83,z495,z10,z4,z5]),(0,[z0,z496,z321,z10,z4,z5]),(0,[z0,z72,z1,z2,z10,z5]),(0,[z0,z8,z2,z4,z497,z5]),(0,[z135,z0,z1,z498,z4,z5])],[(0,[z0,z68,z1,z10,z4,z228]),(0,[z42,z1,z35,z10,z4,z309]),(0,[z12,z0,z499,z8,z2,z5]),(0,[z48,z0,z2,z10,z24,z50]),(0,[z12,z0,z76,z2,z4,z5])],[(0,[z134,z40,z1,z2,z10,z4]),(0,[z0,z18,z1,z10,z500,z5]),(0,[z0,z302,z2,z10,z4,z5]),(0,[z501,z0,z2,z10,z4,z364]),(0,[z502,z0,z483,z10,z4,z5]),(0,[z0,z1,z28,z4,z503,z5])],[(0,[z0,z1,z216,z2,z10,z4]),(0,[z0,z1,z2,z504,z4,z5]),(0,[z12,z0,z2,z24,z427,z5]),(0,[z207,z1,z10,z28,z195,z5]),(0,[z187,z0,z119,z24,z4,z5]),(0,[z0,z2,z24,z4,z503,z5])],[(0,[z225,z1,z2,z10,z4,z505]),(0,[z130,z0,z2,z10,z4,z506]),(0,[z0,z18,z1,z497,z263,z5]),(0,[z0,z507,z2,z10,z4,z5]),(0,[z12,z0,z1,z4,z5,z214])]],
   [[(0,[z0,z21,z2,z10,z4,z5]),(0,[z130,z508,z0,z2,z10,z4]),(0,[z1,z2,z95,z430,z4,z5]),(0,[z0,z1,z2,z4,z509,z5]),(0,[z0,z510,z10,z28,z4,z5]),(0,[z12,z0,z1,z2,z511,z5])],[(0,[z0,z512,z1,z2,z10,z5]),(0,[z168,z2,z169,z24,z4,z5]),(0,[z12,z0,z1,z513,z427,z5]),(0,[z207,z8,z2,z10,z195,z5]),(0,[z42,z2,z10,z4,z306,z309]),(0,[z0,z26,z2,z321,z4,z5]),(0,[z0,z18,z418,z10,z4,z5]),(0,[z0,z2,z10,z4,z514,z5])],[(0,[z0,z515,z2,z10,z4,z5]),(0,[z0,z2,z516,z10,z4,z5]),(0,[z0,z496,z10,z24,z4,z5]),(0,[z86,z12,z0,z18,z1,z5]),(0,[z48,z0,z1,z2,z469,z50])],[(0,[z0,z68,z10,z206,z4,z5]),(0,[z0,z2,z10,z517,z4,z5]),(0,[z0,z473,z84,z2,z10,z5]),(0,[z0,z425,z2,z10,z45,z5]),(0,[z0,z18,z58,z10,z4,z5]),(0,[z0,z18,z330,z10,z263,z5])],[(0,[z419,z1,z163,z14,z4,z5]),(0,[z22,z8,z2,z10,z427,z5]),(0,[z0,z34,z2,z10,z234,z5]),(0,[z12,z0,z1,z35,z4,z5]),(0,[z0,z2,z61,z10,z4,z5]),(0,[z0,z1,z117,z153,z10,z5]),(0,[z12,z0,z8,z235,z2,z5]),(0,[z0,z8,z518,z2,z10,z5]),(0,[z12,z519,z0,z1,z2,z5])],[(0,[z0,z1,z2,z10,z23,z5]),(0,[z520,z0,z1,z2,z4,z5]),(0,[z0,z1,z121,z14,z4,z5])],[(0,[z0,z1,z2,z521,z4,z5]),(0,[z130,z0,z18,z8,z10,z5]),(0,[z0,z1,z219,z28,z4,z5])],[(0,[z0,z522,z2,z10,z4,z5]),(0,[z0,z6,z26,z2,z4,z5]),(0,[z0,z188,z336,z1,z4,z5]),(0,[z0,z1,z2,z4,z523,z5]),(0,[z0,z58,z90,z10,z28,z5])],[(0,[z155,z524,z2,z10,z4,z5]),(0,[z0,z1,z2,z525,z4,z5]),(0,[z0,z2,z10,z4,z5,z526]),(0,[z17,z0,z1,z2,z4,z481])],[(0,[z0,z527,z2,z10,z4,z5]),(0,[z0,z1,z2,z291,z23,z5]),(0,[z0,z18,z176,z8,z10,z5]),(0,[z12,z0,z1,z2,z500,z5]),(0,[z0,z18,z510,z10,z4,z5]),(0,[z0,z2,z528,z10,z4,z5]),(0,[z0,z529,z10,z28,z4,z5]),(0,[z0,z1,z28,z4,z5,z411])],[(0,[z0,z1,z2,z530,z4,z5]),(0,[z0,z531,z2,z10,z4,z5]),(0,[z0,z1,z10,z532,z4,z5]),(0,[z0,z67,z447,z10,z4,z5]),(0,[z0,z176,z286,z2,z10,z5]),(0,[z0,z8,z2,z24,z14,z5]),(0,[z0,z18,z8,z91,z10,z5]),(0,[z0,z18,z10,z24,z28,z5]),(0,[z0,z2,z24,z4,z5,z411]),(0,[z0,z1,z2,z10,z4,z87])],[(0,[z533,z0,z1,z2,z4,z5]),(0,[z242,z22,z1,z2,z10,z427])],[(0,[z0,z534,z1,z10,z4,z5]),(0,[z0,z41,z2,z10,z234,z5]),(0,[z0,z8,z342,z2,z10,z4]),(0,[z0,z425,z281,z2,z4,z5]),(0,[z0,z49,z1,z14,z4,z5]),(0,[z0,z10,z4,z5,z307,z227])],[(0,[z0,z1,z10,z70,z28,z5]),(0,[z0,z27,z425,z2,z10,z5]),(0,[z12,z0,z418,z2,z4,z5])],[(0,[z12,z155,z0,z8,z2,z5]),(0,[z12,z0,z18,z1,z156,z5]),(0,[z1,z185,z163,z10,z4,z5]),(0,[z42,z1,z2,z10,z4,z535]),(0,[z0,z10,z24,z513,z4,z5]),(0,[z43,z0,z2,z14,z4,z5]),(0,[z0,z536,z1,z10,z4,z5]),(0,[z0,z2,z401,z24,z4,z5]),(0,[z0,z18,z1,z10,z537,z5]),(0,[z0,z8,z2,z10,z538,z5])],[(0,[z0,z1,z2,z4,z539,z5]),(0,[z12,z0,z58,z2,z4,z5])]],
   [[(0,[z540,z0,z1,z2,z4,z5]),(0,[z0,z8,z2,z10,z541,z5]),(0,[z132,z1,z2,z10,z4,z5]),(0,[z0,z26,z2,z542,z4,z5]),(0,[z0,z100,z1,z2,z4,z5]),(0,[z0,z2,z10,z543,z4,z5]),(0,[z12,z0,z308,z1,z10,z5])],[(0,[z0,z1,z2,z544,z4,z5]),(0,[z545,z156,z2,z10,z4,z5]),(0,[z0,z546,z2,z10,z4,z5]),(0,[z1,z2,z63,z10,z4,z5]),(0,[z0,z18,z41,z10,z4,z5]),(0,[z0,z1,z2,z117,z547,z5]),(0,[z0,z8,z2,z10,z148,z5]),(0,[z0,z1,z2,z4,z5,z548]),(0,[z0,z91,z2,z10,z204,z5]),(0,[z0,z10,z24,z4,z5,z15]),(0,[z0,z425,z10,z28,z4,z5])],[(0,[z549,z0,z2,z10,z4,z5]),(0,[z0,z18,z1,z10,z550,z5]),(0,[z0,z2,z10,z206,z4,z228]),(0,[z12,z0,z18,z1,z235,z5]),(0,[z0,z1,z2,z9,z424,z5]),(0,[z0,z1,z551,z10,z4,z5]),(0,[z12,z130,z0,z18,z1,z5]),(0,[z0,z1,z10,z4,z5,z259]),(0,[z12,z0,z1,z303,z239,z5])],[(0,[z0,z1,z513,z304,z4,z5]),(0,[z0,z18,z8,z10,z310,z5]),(0,[z0,z18,z24,z14,z4,z5]),(0,[z0,z552,z1,z2,z10,z5]),(0,[z48,z12,z0,z1,z28,z5])],[(0,[z0,z1,z484,z10,z4,z5]),(0,[z0,z72,z1,z2,z14,z5]),(0,[z0,z2,z10,z444,z160,z115])],[(0,[z553,z0,z2,z10,z4,z5]),(0,[z12,z0,z554,z1,z2,z5]),(0,[z225,z1,z555,z2,z10,z4]),(0,[z12,z556,z0,z8,z2,z5]),(0,[z12,z0,z18,z1,z557,z5]),(0,[z0,z1,z558,z10,z4,z5]),(0,[z0,z2,z10,z5,z307,z151])],[(0,[z559,z8,z2,z10,z4,z5]),(0,[z12,z0,z188,z1,z4,z5]),(0,[z0,z18,z1,z14,z263,z5])],[(0,[z0,z560,z1,z10,z4,z5]),(0,[z168,z1,z2,z169,z4,z5]),(0,[z12,z0,z2,z24,z4,z5]),(0,[z0,z18,z8,z557,z10,z5]),(0,[z0,z65,z2,z14,z4,z7]),(0,[z12,z0,z18,z1,z561,z5]),(0,[z132,z2,z10,z4,z5,z307])],[(0,[z12,z168,z0,z18,z1,z5]),(0,[z0,z1,z2,z10,z562,z5]),(0,[z42,z12,z0,z18,z1,z5]),(0,[z0,z2,z10,z4,z5,z563]),(0,[z12,z0,z8,z1,z2,z5])],[(0,[z240,z0,z18,z1,z10,z5]),(0,[z1,z152,z63,z10,z4,z52])],[(0,[z12,z0,z1,z513,z4,z5]),(0,[z0,z176,z6,z2,z4,z5]),(0,[z0,z1,z10,z415,z28,z5]),(0,[z0,z496,z83,z10,z4,z5]),(1,[z0,z18,z8,z14,z5]),(0,[z0,z159,z2,z10,z4,z5]),(0,[z0,z188,z91,z1,z10,z5]),(0,[z0,z324,z1,z557,z4,z5]),(0,[z0,z1,z90,z28,z14,z5]),(0,[z0,z159,z2,z10,z444,z160])],[(0,[z1,z2,z10,z4,z171,z564]),(0,[z0,z2,z10,z565,z4,z5]),(0,[z566,z1,z163,z10,z4,z5]),(0,[z42,z1,z2,z10,z23,z309]),(0,[z0,z18,z8,z10,z5,z50]),(0,[z0,z10,z11,z24,z4,z5])],[(0,[z42,z1,z484,z10,z4,z5]),(0,[z0,z1,z407,z10,z4,z5]),(0,[z0,z2,z10,z567,z4,z5]),(0,[z12,z0,z1,z2,z5,z411])],[(0,[z242,z0,z344,z2,z10,z4]),(0,[z12,z0,z1,z28,z427,z5]),(0,[z12,z0,z41,z2,z4,z5]),(1,[z12,z0,z8,z28,z5]),(1,[z12,z0,z58,z2,z5]),(0,[z12,z0,z1,z2,z189,z5]),(0,[z12,z0,z1,z4,z5,z15])],[(1,[z12,z0,z68,z1,z5]),(0,[z0,z568,z1,z2,z4,z5])],[(0,[z569,z0,z1,z2,z4,z5]),(0,[z12,z0,z8,z2,z310,z5]),(0,[z0,z8,z152,z10,z4,z52]),(0,[z0,z330,z90,z2,z10,z5]),(0,[z0,z1,z4,z5,z214,z469])]],
   [[(0,[z0,z18,z1,z92,z4,z5]),(0,[z0,z2,z10,z24,z5,z151]),(0,[z0,z18,z1,z10,z570,z5]),(0,[z0,z1,z232,z10,z4,z5])],[(0,[z351,z40,z10,z28,z4,z5]),(0,[z0,z571,z2,z10,z4,z5]),(0,[z0,z1,z572,z10,z4,z5]),(0,[z0,z2,z117,z61,z10,z5]),(0,[z8,z2,z10,z4,z5,z38]),(0,[z0,z2,z274,z14,z4,z5])],[(0,[z0,z2,z573,z10,z4,z5]),(0,[z0,z1,z2,z10,z4,z228]),(0,[z273,z0,z1,z28,z4,z5]),(0,[z0,z1,z401,z28,z4,z5]),(0,[z0,z8,z2,z10,z70,z5]),(0,[z0,z8,z2,z14,z4,z5]),(0,[z0,z18,z574,z1,z10,z5]),(0,[z194,z0,z49,z1,z4,z5])],[(0,[z132,z1,z2,z95,z4,z5]),(0,[z0,z575,z2,z10,z4,z5]),(0,[z0,z576,z1,z2,z4,z5]),(0,[z12,z0,z91,z1,z121,z5]),(0,[z0,z1,z10,z4,z5,z577]),(0,[z12,z0,z326,z18,z1,z5]),(0,[z0,z330,z2,z4,z497,z5]),(0,[z0,z578,z2,z10,z4,z5])],[(0,[z0,z21,z2,z10,z124,z5]),(0,[z0,z286,z235,z2,z10,z5]),(0,[z0,z1,z579,z10,z4,z5]),(0,[z12,z0,z8,z2,z88,z5]),(0,[z130,z347,z2,z10,z4,z301]),(0,[z179,z580,z1,z10,z4,z5]),(0,[z75,z0,z18,z1,z10,z5]),(0,[z12,z0,z1,z2,z160,z5])],[(0,[z155,z156,z2,z14,z4,z5]),(0,[z0,z1,z10,z96,z23,z5]),(0,[z0,z1,z2,z10,z160,z581])],[(0,[z0,z582,z1,z10,z4,z5]),(0,[z0,z2,z10,z4,z583,z5])],[(0,[z0,z166,z2,z10,z24,z5]),(0,[z0,z65,z2,z10,z4,z584]),(0,[z12,z0,z8,z28,z4,z5]),(0,[z12,z0,z8,z2,z5,z50]),(0,[z545,z2,z10,z585,z4,z5]),(0,[z0,z586,z2,z10,z4,z5]),(0,[z0,z587,z2,z10,z4,z5])],[(0,[z22,z1,z10,z513,z427,z5]),(0,[z0,z18,z1,z153,z10,z5]),(0,[z0,z2,z10,z4,z588,z5]),(0,[z0,z18,z1,z10,z4,z589]),(0,[z0,z590,z2,z10,z4,z5])],[(0,[z0,z591,z2,z10,z4,z5]),(0,[z0,z1,z2,z10,z592,z5]),(0,[z0,z127,z289,z10,z4,z5]),(0,[z0,z1,z593,z10,z4,z5]),(0,[z242,z12,z0,z1,z2,z4]),(0,[z12,z0,z594,z1,z2,z5]),(0,[z0,z8,z2,z10,z5,z595])],[(0,[z0,z1,z2,z596,z14,z5]),(0,[z0,z185,z10,z24,z4,z5]),(0,[z0,z597,z2,z10,z4,z5])],[(0,[z0,z216,z2,z10,z24,z4]),(0,[z94,z8,z2,z95,z4,z5]),(0,[z0,z1,z2,z598,z4,z5]),(0,[z0,z83,z599,z10,z4,z5]),(0,[z12,z0,z18,z1,z444,z5])],[(0,[z12,z0,z1,z2,z600,z5]),(0,[z0,z2,z10,z4,z5,z115]),(0,[z12,z0,z1,z2,z570,z5]),(0,[z0,z2,z14,z4,z59,z5]),(0,[z0,z308,z1,z14,z4,z5])],[(0,[z377,z1,z2,z10,z427,z5]),(0,[z0,z1,z35,z10,z23,z5]),(0,[z601,z0,z1,z2,z4,z5]),(0,[z49,z1,z10,z4,z5,z38])],[(0,[z0,z18,z1,z10,z103,z5]),(0,[z12,z0,z8,z2,z602,z5]),(0,[z603,z0,z1,z10,z4,z5]),(0,[z0,z1,z604,z10,z4,z5])],[(0,[z12,z94,z0,z18,z1,z5]),(0,[z0,z447,z10,z24,z4,z5]),(0,[z157,z1,z185,z10,z4,z5]),(0,[z0,z1,z10,z4,z5,z605]),(0,[z0,z1,z90,z10,z28,z5]),(0,[z12,z0,z606,z2,z4,z5])]],
   [[(0,[z134,z0,z41,z2,z10,z4]),(0,[z0,z1,z2,z10,z4,z607]),(0,[z22,z1,z2,z10,z228,z427]),(0,[z0,z2,z10,z4,z349,z5])],[(0,[z182,z1,z127,z14,z4,z5]),(0,[z0,z608,z2,z10,z4,z5]),(0,[z0,z8,z2,z180,z10,z5]),(0,[z0,z336,z8,z2,z148,z5]),(0,[z0,z426,z10,z36,z4,z5])],[(0,[z0,z1,z128,z10,z124,z5]),(0,[z0,z1,z129,z10,z124,z5]),(0,[z0,z344,z2,z10,z4,z228]),(0,[z0,z35,z10,z24,z4,z5]),(0,[z0,z8,z426,z2,z10,z5]),(0,[z0,z609,z2,z10,z4,z5]),(0,[z0,z1,z2,z60,z4,z293])],[(0,[z0,z610,z2,z10,z4,z5]),(0,[z94,z1,z2,z4,z254,z5]),(0,[z0,z235,z10,z611,z4,z5]),(0,[z0,z91,z2,z61,z10,z5]),(1,[z130,z347,z2,z10,z4]),(0,[z0,z1,z10,z181,z263,z5]),(0,[z0,z612,z2,z14,z4,z5]),(0,[z0,z1,z10,z4,z613,z5])],[(0,[z0,z21,z2,z10,z184,z5]),(0,[z614,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z615]),(0,[z377,z1,z2,z10,z195,z5]),(0,[z0,z2,z10,z616,z4,z5]),(0,[z617,z0,z18,z1,z10,z5]),(0,[z0,z496,z72,z1,z10,z5]),(0,[z502,z0,z10,z4,z490,z5]),(0,[z12,z0,z1,z2,z4,z589]),(0,[z1,z2,z14,z4,z123,z5])],[(0,[z0,z618,z2,z10,z4,z5]),(0,[z0,z1,z2,z304,z4,z5]),(0,[z0,z1,z2,z619,z10,z5])],[(0,[z182,z0,z18,z8,z10,z5]),(0,[z0,z620,z2,z10,z4,z5]),(0,[z0,z1,z10,z4,z5,z621]),(0,[z224,z0,z2,z622,z4,z5]),(0,[z0,z8,z2,z189,z4,z5]),(0,[z0,z2,z396,z623,z4,z5]),(0,[z0,z18,z1,z9,z10,z5]),(0,[z12,z0,z18,z1,z2,z5]),(0,[z0,z1,z10,z4,z5,z624])],[(0,[z0,z591,z127,z10,z4,z5]),(0,[z0,z8,z2,z10,z5,z151]),(0,[z0,z551,z10,z24,z4,z5]),(0,[z2,z10,z24,z4,z5,z174]),(0,[z0,z27,z1,z281,z2,z5]),(0,[z12,z0,z58,z2,z10,z5]),(0,[z0,z1,z2,z10,z4,z259])],[(0,[z351,z2,z10,z4,z5,z625]),(0,[z0,z2,z10,z626,z4,z5]),(0,[z0,z2,z10,z4,z627,z5]),(0,[z0,z8,z72,z2,z10,z5]),(0,[z628,z75,z0,z2,z10,z5])],[(0,[z134,z0,z2,z321,z10,z4]),(0,[z0,z67,z202,z10,z4,z5]),(0,[z0,z336,z1,z2,z4,z5]),(0,[z0,z1,z2,z70,z424,z5]),(0,[z0,z629,z1,z10,z4,z5]),(0,[z187,z0,z1,z45,z119,z5]),(0,[z48,z0,z1,z10,z28,z50])],[(0,[z134,z0,z2,z10,z24,z4]),(0,[z0,z6,z1,z163,z4,z5]),(0,[z630,z0,z1,z2,z4,z5]),(0,[z631,z0,z1,z2,z10,z4]),(0,[z0,z1,z10,z632,z4,z5]),(0,[z207,z1,z2,z203,z195,z5]),(0,[z0,z34,z10,z28,z4,z5]),(0,[z0,z633,z1,z2,z10,z5]),(0,[z12,z0,z1,z2,z103,z5]),(0,[z0,z496,z26,z1,z4,z5]),(0,[z0,z18,z289,z10,z4,z5])],[(0,[z0,z2,z117,z10,z24,z5]),(0,[z347,z2,z10,z4,z7,z5]),(0,[z12,z0,z580,z1,z2,z5]),(0,[z634,z1,z2,z10,z4,z5])],[(0,[z12,z0,z1,z2,z635,z5]),(0,[z0,z1,z2,z10,z636,z5]),(0,[z12,z0,z18,z65,z1,z5]),(0,[z637,z0,z2,z10,z4,z5])],[(0,[z0,z208,z2,z10,z4,z5]),(0,[z0,z1,z638,z10,z4,z5]),(0,[z0,z639,z177,z10,z4,z5]),(0,[z0,z640,z2,z10,z4,z5]),(0,[z0,z641,z2,z10,z4,z5]),(0,[z0,z642,z2,z10,z4,z5]),(0,[z0,z1,z2,z10,z643,z5]),(0,[z347,z2,z10,z24,z4,z5])],[(0,[z0,z1,z2,z10,z4,z257]),(0,[z0,z2,z644,z10,z4,z5]),(0,[z17,z0,z1,z28,z4,z162]),(0,[z2,z63,z289,z10,z4,z5])],[(0,[z0,z645,z1,z10,z4,z5]),(0,[z12,z0,z1,z2,z228,z427]),(0,[z0,z1,z153,z10,z4,z5])]],
   [[(0,[z40,z2,z10,z4,z5,z646]),(0,[z0,z2,z647,z10,z4,z5]),(0,[z0,z80,z310,z28,z4,z5]),(0,[z0,z499,z2,z321,z4,z5])],[(0,[z0,z1,z648,z10,z4,z5]),(0,[z0,z2,z222,z24,z4,z5]),(0,[z0,z649,z177,z10,z4,z5]),(0,[z0,z1,z10,z650,z4,z5]),(0,[z0,z72,z1,z10,z406,z5]),(0,[z0,z18,z8,z2,z10,z5]),(0,[z0,z18,z10,z24,z4,z5]),(0,[z0,z1,z10,z4,z5,z651]),(0,[z46,z12,z0,z18,z1,z5]),(0,[z0,z1,z114,z28,z4,z5])],[(0,[z42,z40,z65,z2,z10,z4]),(0,[z0,z1,z128,z10,z184,z5]),(0,[z0,z1,z129,z10,z184,z5]),(0,[z0,z41,z10,z28,z4,z5]),(0,[z0,z83,z235,z14,z4,z5]),(0,[z0,z1,z10,z4,z652,z5]),(0,[z17,z0,z1,z2,z151,z162])],[(0,[z0,z653,z177,z10,z4,z5]),(0,[z0,z1,z654,z10,z4,z5]),(0,[z12,z0,z1,z2,z255,z5]),(0,[z12,z0,z18,z1,z5,z309]),(0,[z0,z1,z2,z4,z5,z655]),(0,[z0,z8,z656,z10,z4,z5]),(0,[z0,z18,z8,z495,z10,z5]),(0,[z12,z0,z18,z10,z24,z5]),(0,[z12,z0,z302,z2,z239,z5]),(0,[z0,z1,z657,z10,z4,z5])],[(0,[z658,z0,z1,z2,z10,z4]),(0,[z22,z1,z10,z28,z427,z5]),(0,[z0,z262,z1,z10,z23,z5]),(0,[z0,z244,z286,z1,z10,z5]),(0,[z0,z496,z80,z310,z4,z5]),(0,[z0,z2,z10,z24,z5,z659]),(0,[z12,z0,z18,z1,z263,z5])],[(0,[z134,z351,z0,z2,z10,z4]),(0,[z0,z2,z10,z4,z5,z660]),(0,[z0,z1,z2,z4,z661,z5]),(0,[z2,z63,z10,z24,z4,z5]),(0,[z0,z1,z662,z119,z4,z5])],[(0,[z377,z1,z2,z10,z4,z5]),(0,[z273,z0,z2,z24,z4,z5]),(0,[z0,z2,z10,z663,z4,z5]),(0,[z29,z0,z1,z10,z4,z89]),(0,[z157,z510,z2,z10,z4,z5]),(0,[z0,z1,z2,z4,z5,z87]),(0,[z1,z2,z4,z5,z38,z469])],[(0,[z0,z1,z2,z10,z664,z5]),(0,[z665,z40,z2,z10,z4,z5]),(0,[z0,z666,z2,z10,z4,z5]),(0,[z242,z0,z1,z2,z9,z10]),(0,[z0,z209,z1,z10,z234,z5]),(0,[z17,z0,z76,z2,z4,z162]),(0,[z0,z1,z2,z60,z4,z87])],[(0,[z667,z0,z1,z10,z4,z30]),(0,[z502,z0,z286,z2,z10,z5]),(0,[z0,z18,z1,z92,z10,z5]),(0,[z0,z1,z10,z4,z668,z5]),(0,[z0,z669,z2,z10,z45,z5]),(0,[z75,z0,z2,z10,z5,z307])],[(0,[z273,z0,z1,z513,z4,z5]),(0,[z0,z1,z2,z222,z234,z5]),(0,[z0,z1,z4,z248,z311,z5]),(0,[z0,z18,z55,z2,z10,z5]),(0,[z0,z1,z90,z670,z2,z5])],[(0,[z0,z393,z2,z10,z4,z5]),(1,[z12,z0,z1,z121,z5]),(0,[z0,z1,z28,z14,z4,z5]),(0,[z0,z330,z2,z14,z4,z5])],[(0,[z130,z0,z2,z10,z4,z671]),(0,[z0,z18,z67,z10,z4,z5]),(0,[z0,z2,z24,z14,z4,z5]),(0,[z12,z0,z8,z574,z2,z5]),(0,[z12,z12,z0,z18,z1,z5]),(0,[z12,z1,z2,z63,z4,z5]),(0,[z12,z0,z1,z2,z239,z5])],[(0,[z0,z1,z2,z672,z4,z5]),(0,[z0,z1,z2,z673,z4,z5]),(0,[z0,z2,z10,z24,z372,z5]),(0,[z0,z18,z8,z10,z160,z5]),(0,[z0,z8,z2,z180,z4,z5]),(0,[z0,z18,z674,z10,z4,z5]),(0,[z12,z0,z18,z1,z498,z5])],[(1,[z242,z12,z0,z1,z2]),(0,[z0,z91,z2,z10,z24,z5]),(0,[z0,z18,z1,z10,z181,z5])],[(0,[z675,z0,z1,z10,z4,z5]),(0,[z0,z18,z8,z8,z10,z5]),(0,[z12,z0,z1,z2,z676,z5]),(0,[z0,z18,z91,z1,z14,z5]),(0,[z12,z0,z18,z24,z4,z5]),(0,[z112,z0,z1,z10,z4,z5]),(0,[z0,z1,z10,z28,z538,z5]),(0,[z12,z0,z161,z1,z4,z5]),(0,[z0,z1,z2,z4,z293,z367]),(0,[z377,z2,z10,z4,z5,z37])],[(0,[z677,z0,z1,z2,z10,z4]),(0,[z0,z678,z1,z2,z4,z5]),(0,[z187,z0,z18,z8,z10,z5]),(0,[z0,z679,z2,z10,z4,z5])]],
   [[],[(0,[z0,z1,z129,z10,z4,z5]),(0,[z0,z1,z128,z10,z4,z5]),(0,[z0,z55,z2,z10,z4,z5]),(0,[z12,z0,z85,z8,z2,z5]),(0,[z0,z121,z10,z24,z4,z5]),(0,[z347,z1,z10,z28,z4,z5]),(0,[z0,z2,z10,z680,z4,z5]),(0,[z75,z112,z0,z1,z10,z5])],[(0,[z0,z1,z2,z10,z5,z681]),(0,[z0,z682,z2,z10,z4,z5]),(0,[z0,z68,z1,z304,z4,z5]),(0,[z0,z18,z1,z10,z45,z5]),(0,[z0,z683,z2,z10,z4,z5])],[(0,[z0,z2,z10,z684,z4,z5]),(0,[z12,z225,z0,z18,z1,z5]),(0,[z0,z685,z2,z10,z4,z5]),(0,[z0,z8,z90,z2,z14,z5]),(0,[z130,z0,z2,z10,z4,z301]),(0,[z0,z1,z2,z686,z4,z5]),(0,[z0,z1,z249,z230,z4,z5])],[(0,[z0,z1,z10,z4,z5,z687]),(0,[z12,z0,z1,z2,z328,z5]),(0,[z347,z8,z2,z10,z4,z5]),(0,[z0,z1,z2,z4,z5,z688]),(0,[z187,z0,z27,z1,z2,z5]),(0,[z0,z2,z689,z10,z4,z5]),(0,[z29,z0,z1,z10,z4,z259]),(0,[z0,z1,z10,z4,z5,z434])],[(0,[z0,z18,z8,z40,z10,z5]),(0,[z12,z182,z0,z18,z1,z5]),(0,[z12,z0,z1,z2,z690,z5]),(0,[z0,z1,z222,z28,z4,z5]),(0,[z0,z90,z61,z10,z28,z5]),(0,[z48,z12,z0,z1,z2,z160])],[(0,[z12,z419,z1,z163,z4,z5]),(0,[z601,z0,z286,z1,z2,z5]),(0,[z0,z8,z1,z2,z180,z5]),(0,[z0,z1,z2,z691,z4,z5]),(0,[z1,z2,z10,z692,z4,z5])],[(0,[z0,z1,z2,z10,z4,z693]),(0,[z0,z1,z2,z10,z234,z5]),(0,[z12,z0,z67,z2,z4,z5]),(0,[z207,z1,z2,z253,z195,z5]),(0,[z132,z1,z2,z291,z4,z5]),(0,[z1,z694,z2,z10,z4,z5]),(0,[z12,z0,z80,z8,z2,z5]),(0,[z0,z8,z10,z4,z303,z5]),(0,[z0,z1,z2,z10,z160,z126])],[(0,[z0,z1,z695,z10,z4,z5]),(0,[z168,z1,z169,z28,z4,z5]),(0,[z0,z696,z1,z10,z4,z5]),(0,[z0,z1,z697,z10,z4,z5]),(0,[z42,z698,z1,z2,z10,z4]),(0,[z12,z0,z8,z2,z160,z5]),(0,[z12,z0,z2,z24,z14,z5]),(0,[z12,z0,z510,z2,z4,z5]),(0,[z699,z0,z1,z2,z4,z5])],[(0,[z700,z1,z163,z10,z4,z5]),(0,[z12,z0,z68,z1,z4,z5])],[(0,[z0,z1,z216,z2,z14,z4]),(0,[z0,z2,z10,z24,z124,z5]),(0,[z0,z2,z236,z310,z4,z5]),(0,[z0,z18,z8,z2,z14,z5]),(0,[z12,z0,z1,z2,z701,z5])],[(0,[z702,z1,z2,z169,z4,z5]),(0,[z0,z1,z2,z291,z234,z5]),(0,[z0,z703,z1,z10,z4,z5]),(0,[z0,z8,z426,z9,z10,z5]),(0,[z704,z1,z2,z10,z4,z5]),(0,[z0,z2,z10,z274,z45,z5]),(0,[z0,z1,z2,z4,z5,z705]),(0,[z0,z1,z2,z160,z5,z706]),(0,[z0,z2,z14,z4,z5,z307]),(0,[z75,z0,z1,z2,z293,z5])],[(0,[z0,z1,z2,z4,z5,z707]),(0,[z0,z8,z2,z114,z4,z5]),(0,[z0,z18,z9,z10,z24,z5]),(0,[z251,z0,z1,z2,z4,z5]),(0,[z0,z2,z14,z4,z5,z37]),(0,[z0,z1,z205,z14,z4,z5]),(0,[z0,z1,z10,z708,z4,z5])],[(0,[z0,z1,z2,z709,z4,z5]),(0,[z0,z2,z10,z710,z4,z5]),(1,[z0,z176,z6,z4,z5]),(0,[z224,z0,z2,z310,z4,z5]),(0,[z711,z1,z2,z10,z4,z5]),(0,[z0,z1,z281,z249,z4,z5]),(0,[z0,z27,z1,z249,z10,z5]),(0,[z224,z12,z0,z18,z1,z5])],[(0,[z0,z1,z2,z10,z712,z5]),(0,[z0,z713,z2,z10,z234,z5]),(0,[z0,z235,z10,z415,z4,z5]),(0,[z0,z496,z1,z14,z4,z5]),(0,[z0,z2,z9,z10,z332,z5]),(0,[z0,z1,z426,z10,z4,z5]),(0,[z12,z0,z1,z2,z45,z5]),(0,[z12,z0,z58,z90,z2,z5]),(0,[z0,z1,z14,z4,z303,z5]),(0,[z0,z1,z205,z4,z5,z411])],[(0,[z0,z2,z10,z24,z714,z5]),(0,[z0,z1,z2,z715,z4,z5]),(0,[z0,z1,z202,z10,z4,z5]),(0,[z0,z1,z2,z430,z4,z5]),(0,[z0,z716,z2,z10,z4,z5]),(0,[z0,z370,z2,z10,z23,z5]),(0,[z48,z0,z18,z8,z10,z5]),(0,[z0,z717,z1,z10,z4,z5]),(0,[z0,z718,z2,z14,z4,z5])]],
   [[(0,[z0,z1,z2,z10,z719,z5]),(0,[z12,z0,z1,z2,z720,z5]),(0,[z0,z1,z2,z5,z151,z411])],[(0,[z0,z1,z721,z10,z4,z5]),(0,[z0,z18,z244,z8,z10,z5])],[(0,[z0,z1,z722,z10,z4,z5]),(0,[z0,z2,z10,z723,z4,z5]),(0,[z17,z0,z2,z24,z4,z162]),(0,[z12,z0,z1,z429,z4,z5]),(0,[z0,z1,z2,z4,z5,z469])],[(0,[z0,z1,z2,z10,z4,z724]),(0,[z0,z286,z1,z163,z10,z5]),(0,[z0,z1,z2,z725,z4,z5]),(0,[z12,z0,z1,z121,z4,z5]),(0,[z0,z1,z10,z4,z726,z5]),(0,[z12,z29,z0,z18,z1,z5]),(0,[z157,z18,z1,z10,z4,z5]),(0,[z12,z0,z1,z670,z2,z5]),(0,[z1,z2,z10,z4,z5,z272]),(0,[z0,z2,z727,z10,z4,z5])],[(0,[z155,z41,z2,z10,z4,z5]),(0,[z0,z728,z1,z10,z4,z5]),(1,[z12,z0,z344,z2,z5]),(0,[z0,z1,z10,z4,z5,z729]),(0,[z730,z0,z1,z10,z4,z5])],[(0,[z1,z127,z654,z10,z4,z5]),(0,[z12,z0,z18,z1,z177,z5]),(0,[z12,z0,z1,z2,z99,z5]),(0,[z0,z58,z10,z28,z4,z5]),(0,[z157,z1,z2,z14,z4,z5])],[(0,[z0,z1,z10,z4,z731,z5]),(0,[z0,z732,z1,z10,z4,z5]),(0,[z0,z1,z153,z424,z4,z5]),(0,[z0,z1,z28,z4,z497,z5])],[(0,[z0,z369,z2,z10,z124,z5]),(0,[z0,z241,z2,z310,z4,z5]),(0,[z0,z2,z24,z4,z497,z5]),(0,[z0,z1,z2,z733,z4,z443])],[(0,[z0,z65,z734,z2,z10,z4]),(0,[z2,z10,z24,z735,z4,z5]),(0,[z0,z18,z330,z1,z10,z5]),(0,[z0,z1,z736,z10,z4,z5])],[(0,[z0,z737,z1,z10,z4,z5]),(0,[z0,z1,z2,z304,z184,z5]),(0,[z0,z1,z185,z14,z4,z5]),(0,[z12,z43,z0,z2,z4,z5]),(0,[z0,z738,z2,z10,z4,z5]),(0,[z0,z188,z8,z2,z10,z5]),(0,[z0,z188,z10,z24,z4,z5]),(0,[z0,z93,z10,z28,z4,z5]),(0,[z0,z1,z10,z28,z5,z595]),(0,[z0,z1,z2,z4,z293,z87])],[(0,[z0,z18,z8,z281,z10,z5]),(0,[z0,z18,z8,z10,z52,z5]),(0,[z0,z18,z8,z9,z10,z5]),(0,[z0,z66,z2,z10,z4,z5])],[(0,[z1,z2,z654,z10,z4,z5]),(0,[z225,z0,z18,z8,z10,z5]),(0,[z130,z347,z1,z2,z10,z4]),(1,[z12,z0,z18,z1,z5]),(0,[z0,z1,z114,z4,z5,z15])],[(0,[z1,z2,z95,z4,z5,z739]),(0,[z1,z2,z10,z4,z505,z309]),(0,[z12,z0,z1,z2,z740,z5]),(0,[z0,z1,z10,z4,z311,z5]),(0,[z0,z1,z741,z10,z4,z5]),(0,[z0,z18,z18,z8,z10,z5]),(0,[z0,z8,z2,z10,z742,z5]),(0,[z187,z0,z425,z1,z4,z5])],[(0,[z242,z0,z1,z2,z10,z50]),(0,[z42,z1,z2,z10,z234,z309]),(0,[z0,z554,z18,z8,z10,z5]),(0,[z0,z1,z2,z10,z204,z5]),(0,[z0,z336,z8,z2,z4,z5]),(0,[z0,z18,z8,z10,z7,z5]),(0,[z187,z0,z390,z2,z10,z5]),(0,[z0,z18,z743,z10,z4,z5]),(1,[z12,z0,z1,z205,z5]),(0,[z744,z75,z0,z1,z10,z5]),(0,[z0,z2,z745,z10,z4,z5])],[(0,[z0,z1,z10,z28,z746,z5]),(0,[z0,z1,z2,z10,z747,z5]),(0,[z748,z1,z2,z10,z4,z5]),(0,[z0,z749,z2,z10,z4,z5]),(0,[z0,z750,z10,z28,z4,z5]),(0,[z0,z1,z4,z5,z15,z411])],[(0,[z0,z78,z1,z10,z28,z5]),(0,[z751,z0,z1,z2,z4,z162]),(0,[z0,z1,z752,z10,z4,z5]),(0,[z0,z753,z2,z10,z4,z5]),(0,[z17,z0,z1,z4,z227,z162])]],
   [[(0,[z0,z1,z754,z10,z4,z5]),(0,[z1,z2,z755,z10,z4,z171]),(0,[z0,z1,z2,z169,z124,z5]),(0,[z0,z2,z206,z304,z4,z5]),(0,[z0,z84,z2,z14,z4,z5]),(0,[z0,z18,z1,z10,z462,z5]),(0,[z194,z0,z418,z2,z4,z5])],[(0,[z0,z1,z10,z756,z4,z5]),(0,[z0,z8,z2,z10,z746,z5]),(0,[z0,z8,z2,z10,z124,z5]),(0,[z42,z617,z1,z2,z10,z4]),(0,[z187,z0,z1,z757,z4,z5]),(0,[z0,z18,z580,z8,z10,z5]),(0,[z18,z758,z1,z10,z4,z5]),(0,[z12,z0,z1,z759,z2,z5])],[(0,[z419,z1,z163,z10,z4,z5]),(0,[z0,z2,z289,z10,z4,z5]),(0,[z0,z1,z10,z4,z760,z5]),(0,[z0,z18,z55,z9,z10,z5]),(0,[z12,z0,z18,z1,z5,z30]),(0,[z418,z2,z10,z4,z5,z38])],[(0,[z0,z1,z121,z10,z4,z5]),(0,[z0,z1,z2,z236,z4,z5]),(0,[z0,z71,z1,z10,z4,z5]),(0,[z0,z18,z72,z1,z10,z5]),(0,[z0,z18,z8,z10,z239,z5]),(0,[z187,z0,z425,z10,z4,z5]),(0,[z0,z76,z10,z28,z4,z5]),(0,[z135,z0,z1,z64,z4,z5])],[(0,[z0,z1,z2,z761,z4,z5]),(0,[z242,z0,z1,z2,z10,z4]),(0,[z42,z43,z1,z2,z10,z4]),(0,[z0,z91,z2,z424,z24,z5]),(0,[z0,z18,z1,z10,z416,z5]),(0,[z1,z10,z4,z5,z214,z38])],[(0,[z0,z762,z2,z10,z4,z5]),(0,[z0,z1,z2,z4,z763,z5]),(0,[z0,z1,z2,z10,z444,z23])],[(0,[z0,z18,z1,z253,z4,z5]),(0,[z12,z0,z18,z1,z195,z5]),(0,[z0,z2,z10,z4,z764,z5]),(0,[z12,z0,z8,z2,z52,z5]),(0,[z12,z0,z8,z1,z28,z5]),(0,[z0,z1,z765,z10,z4,z5]),(0,[z0,z10,z24,z4,z5,z227])],[(0,[z12,z155,z0,z18,z1,z5]),(0,[z134,z0,z1,z10,z28,z4]),(0,[z0,z369,z2,z10,z184,z5]),(0,[z0,z83,z10,z4,z766,z5]),(0,[z0,z18,z1,z10,z256,z5]),(0,[z12,z0,z1,z28,z14,z5]),(0,[z0,z1,z10,z28,z5,z151])],[(0,[z134,z0,z83,z2,z10,z4]),(0,[z242,z273,z0,z1,z2,z4]),(0,[z0,z678,z286,z1,z2,z5]),(1,[z0,z18,z1,z92,z5]),(0,[z0,z1,z767,z10,z4,z5]),(0,[z510,z2,z63,z10,z4,z5]),(0,[z12,z0,z1,z2,z768,z5])],[(0,[z0,z2,z10,z24,z4,z5]),(0,[z0,z769,z1,z10,z4,z5]),(1,[z0,z176,z286,z10,z5]),(0,[z0,z1,z2,z14,z256,z5]),(0,[z25,z0,z8,z2,z10,z5]),(0,[z12,z0,z8,z2,z7,z5]),(0,[z12,z0,z1,z2,z218,z5])],[(0,[z0,z1,z10,z770,z4,z5]),(0,[z758,z1,z2,z10,z4,z5]),(0,[z12,z0,z18,z1,z281,z5]),(0,[z0,z49,z1,z10,z4,z5]),(0,[z0,z152,z289,z10,z4,z52]),(0,[z771,z1,z2,z10,z4,z5])],[(0,[z0,z772,z2,z10,z4,z5]),(0,[z0,z1,z14,z4,z139,z5])],[(0,[z43,z0,z2,z10,z4,z5]),(0,[z0,z773,z2,z10,z4,z5]),(0,[z207,z18,z1,z10,z195,z5]),(0,[z12,z0,z8,z2,z74,z5]),(0,[z12,z0,z1,z2,z462,z5])],[(0,[z1,z654,z163,z10,z4,z5]),(0,[z12,z0,z8,z10,z28,z5]),(0,[z0,z1,z2,z10,z774,z5])],[(0,[z0,z1,z775,z10,z4,z5]),(0,[z155,z18,z156,z10,z4,z5]),(0,[z0,z1,z2,z10,z776,z5]),(0,[z0,z18,z1,z10,z777,z5]),(0,[z0,z2,z10,z4,z204,z5]),(0,[z0,z18,z8,z246,z10,z5]),(1,[z0,z1,z350,z4,z5]),(0,[z12,z556,z0,z18,z1,z5]),(0,[z0,z18,z1,z10,z5,z287]),(0,[z0,z58,z2,z9,z10,z5])],[(0,[z0,z1,z2,z778,z4,z5]),(0,[z0,z1,z2,z779,z4,z5]),(0,[z0,z1,z35,z10,z234,z5]),(0,[z0,z780,z2,z10,z4,z5]),(0,[z0,z80,z2,z622,z4,z5]),(0,[z12,z0,z8,z2,z239,z5]),(0,[z12,z0,z1,z2,z622,z5]),(0,[z0,z18,z8,z10,z5,z301]),(0,[z781,z0,z1,z2,z4,z5]),(0,[z782,z554,z1,z10,z4,z5]),(0,[z224,z0,z518,z2,z4,z5]),(0,[z12,z0,z1,z2,z5,z706])]],
   [[(0,[z0,z1,z10,z783,z4,z5]),(0,[z0,z1,z2,z10,z784,z5]),(0,[z0,z510,z2,z14,z4,z5]),(0,[z0,z1,z2,z14,z5,z287])],[(0,[z0,z8,z2,z10,z785,z5]),(0,[z419,z580,z1,z10,z4,z5]),(0,[z0,z8,z2,z10,z184,z5]),(0,[z12,z0,z68,z1,z10,z5]),(0,[z130,z0,z2,z10,z4,z786]),(0,[z0,z2,z424,z24,z4,z5]),(0,[z0,z152,z10,z24,z4,z52]),(0,[z18,z1,z63,z10,z4,z5])],[(0,[z0,z8,z2,z222,z4,z5]),(0,[z0,z1,z787,z10,z70,z5]),(0,[z112,z0,z8,z10,z4,z5]),(0,[z0,z2,z10,z24,z4,z313]),(0,[z0,z237,z10,z28,z4,z5]),(0,[z0,z788,z2,z10,z4,z5]),(0,[z361,z0,z1,z2,z4,z74]),(0,[z12,z0,z1,z4,z5,z227]),(0,[z0,z1,z2,z14,z238,z5])],[(0,[z12,z0,z68,z1,z427,z5]),(0,[z0,z18,z80,z310,z4,z5])],[(0,[z0,z83,z789,z10,z4,z5]),(0,[z0,z1,z2,z10,z4,z790]),(0,[z0,z34,z185,z10,z4,z5]),(0,[z245,z0,z2,z10,z4,z791])],[(0,[z0,z80,z518,z2,z4,z5]),(0,[z0,z72,z2,z10,z24,z5]),(0,[z0,z792,z2,z10,z4,z5]),(0,[z0,z65,z2,z10,z4,z7]),(0,[z0,z2,z14,z4,z200,z5])],[(0,[z0,z369,z2,z10,z4,z5])],[(0,[z0,z793,z2,z10,z4,z5]),(0,[z0,z794,z2,z10,z4,z5]),(0,[z75,z0,z1,z2,z95,z5]),(0,[z0,z8,z2,z10,z795,z5]),(0,[z0,z1,z2,z796,z4,z5]),(0,[z0,z90,z10,z24,z28,z5]),(0,[z797,z1,z10,z798,z4,z5]),(0,[z0,z402,z10,z20,z4,z5])],[(0,[z142,z1,z163,z10,z4,z5]),(0,[z0,z344,z2,z304,z4,z5]),(0,[z273,z0,z68,z1,z4,z5]),(0,[z0,z10,z28,z4,z5,z306]),(0,[z12,z0,z223,z1,z2,z5]),(0,[z0,z324,z18,z8,z10,z5]),(0,[z0,z24,z28,z14,z4,z5]),(0,[z0,z799,z1,z10,z4,z5]),(0,[z12,z0,z1,z11,z4,z5])],[(0,[z0,z800,z2,z10,z4,z5]),(0,[z0,z80,z801,z2,z4,z5]),(0,[z0,z8,z2,z4,z248,z5])],[(0,[z130,z0,z18,z10,z4,z301]),(0,[z347,z1,z802,z10,z4,z5]),(0,[z0,z18,z330,z10,z4,z5])],[(0,[z803,z0,z2,z10,z4,z5]),(0,[z0,z1,z2,z804,z4,z5]),(0,[z12,z0,z8,z2,z5,z301]),(0,[z12,z0,z1,z121,z10,z5]),(0,[z0,z805,z2,z10,z4,z5])],[(0,[z0,z806,z1,z10,z4,z5]),(0,[z0,z807,z2,z10,z4,z5]),(0,[z0,z41,z185,z10,z4,z5]),(0,[z12,z0,z1,z2,z238,z5])],[(0,[z0,z1,z10,z28,z4,z5]),(0,[z0,z1,z2,z10,z808,z5]),(0,[z0,z496,z80,z1,z4,z5]),(0,[z0,z8,z2,z809,z10,z5]),(0,[z12,z212,z0,z8,z2,z5]),(0,[z0,z324,z27,z1,z2,z5]),(0,[z0,z1,z10,z28,z444,z160]),(0,[z112,z0,z10,z4,z5,z307])],[(0,[z0,z1,z2,z10,z810,z5]),(0,[z0,z811,z235,z10,z4,z5]),(0,[z0,z1,z2,z10,z812,z5]),(0,[z0,z1,z813,z10,z4,z5]),(0,[z360,z2,z10,z24,z4,z5]),(0,[z1,z2,z10,z4,z5,z814])],[(0,[z0,z815,z2,z10,z4,z5]),(0,[z42,z2,z10,z24,z4,z309]),(0,[z12,z0,z18,z1,z148,z5]),(0,[z251,z0,z2,z4,z200,z5]),(0,[z0,z816,z2,z10,z4,z5])]],
   [[(0,[z0,z8,z2,z10,z4,z5]),(0,[z817,z0,z1,z2,z4,z5]),(0,[z0,z818,z2,z10,z4,z5]),(0,[z0,z1,z2,z92,z4,z5]),(0,[z251,z0,z8,z2,z4,z5]),(0,[z12,z17,z0,z8,z2,z5]),(0,[z0,z8,z2,z10,z444,z160]),(0,[z1,z10,z28,z4,z5,z174]),(0,[z0,z18,z425,z10,z4,z5]),(0,[z0,z2,z404,z10,z4,z5]),(0,[z0,z1,z10,z4,z5,z819])],[(0,[z0,z8,z2,z10,z820,z5]),(0,[z0,z8,z2,z117,z10,z5]),(0,[z0,z1,z2,z821,z4,z5]),(0,[z130,z347,z2,z10,z4,z5]),(0,[z12,z0,z1,z2,z314,z5]),(0,[z0,z425,z2,z14,z4,z5]),(0,[z0,z324,z1,z4,z822,z5])],[(0,[z0,z6,z1,z2,z4,z5]),(0,[z1,z2,z10,z4,z5,z373]),(0,[z0,z18,z1,z9,z14,z5]),(0,[z0,z308,z302,z10,z4,z5])],[(0,[z155,z156,z2,z10,z4,z5]),(0,[z0,z21,z128,z10,z4,z5]),(0,[z0,z21,z129,z10,z4,z5]),(0,[z0,z1,z10,z406,z4,z5]),(0,[z782,z0,z18,z8,z10,z5]),(0,[z0,z1,z11,z14,z4,z5])],[(0,[z0,z1,z152,z10,z4,z823]),(0,[z0,z8,z2,z291,z4,z5]),(0,[z12,z0,z18,z1,z28,z5]),(0,[z0,z1,z824,z14,z4,z5])],[(0,[z0,z1,z825,z10,z4,z5]),(0,[z12,z0,z1,z129,z4,z5]),(0,[z0,z65,z2,z10,z4,z826]),(0,[z0,z336,z8,z2,z10,z5]),(0,[z0,z1,z424,z28,z4,z5]),(0,[z18,z1,z10,z4,z5,z298]),(0,[z0,z418,z2,z4,z5,z469])],[(0,[z12,z0,z330,z2,z4,z5])],[(0,[z12,z0,z1,z2,z337,z5]),(0,[z155,z0,z18,z8,z10,z5]),(0,[z12,z22,z0,z8,z2,z5]),(0,[z827,z1,z2,z10,z4,z5]),(0,[z1,z2,z10,z4,z5,z828])],[(0,[z0,z8,z829,z2,z10,z5]),(0,[z0,z2,z10,z4,z5,z830]),(0,[z831,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z10,z4,z589])],[(0,[z0,z832,z2,z10,z4,z5]),(0,[z0,z1,z2,z304,z4,z228]),(0,[z0,z1,z2,z833,z4,z5]),(0,[z0,z91,z2,z24,z14,z5]),(0,[z187,z0,z1,z834,z4,z5]),(0,[z12,z0,z58,z1,z2,z5]),(0,[z194,z0,z1,z28,z4,z5]),(0,[z12,z1,z2,z4,z5,z298]),(0,[z0,z1,z662,z835,z4,z5])],[(0,[z0,z1,z836,z10,z4,z5]),(0,[z42,z43,z2,z10,z4,z5]),(0,[z502,z0,z8,z2,z10,z5]),(0,[z665,z85,z2,z10,z4,z5]),(0,[z0,z1,z121,z424,z4,z5]),(0,[z0,z308,z1,z10,z4,z5]),(0,[z12,z132,z1,z2,z4,z5])],[(0,[z0,z221,z10,z24,z4,z5]),(0,[z1,z2,z10,z4,z5,z38]),(0,[z12,z207,z0,z8,z2,z5]),(0,[z12,z0,z18,z1,z293,z5]),(0,[z12,z0,z1,z2,z837,z5]),(0,[z0,z838,z1,z10,z4,z5])],[(0,[z0,z18,z1,z203,z4,z5]),(0,[z0,z1,z122,z10,z4,z5]),(0,[z0,z26,z2,z4,z839,z5]),(0,[z48,z12,z0,z2,z24,z5]),(0,[z0,z1,z2,z840,z4,z5]),(0,[z12,z0,z425,z2,z4,z5]),(0,[z0,z18,z470,z10,z4,z5])],[(0,[z0,z1,z249,z841,z4,z5]),(0,[z0,z18,z1,z14,z4,z5]),(0,[z0,z61,z10,z28,z4,z5]),(0,[z0,z1,z2,z842,z4,z5])],[(0,[z0,z1,z843,z10,z4,z5]),(1,[z1,z654,z10,z4,z5]),(0,[z0,z2,z10,z4,z844,z5]),(0,[z0,z18,z845,z10,z4,z5])],[(0,[z182,z1,z127,z10,z4,z5]),(0,[z0,z846,z1,z10,z4,z5]),(0,[z0,z1,z2,z10,z444,z847]),(0,[z0,z300,z1,z10,z4,z5]),(0,[z0,z18,z8,z10,z444,z5]),(0,[z0,z8,z246,z2,z10,z5]),(0,[z12,z782,z0,z18,z1,z5]),(0,[z0,z18,z1,z4,z5,z411]),(0,[z848,z1,z2,z10,z4,z5]),(0,[z48,z1,z2,z10,z38,z50]),(0,[z0,z2,z4,z5,z115,z411])]],
   [[(0,[z0,z591,z163,z10,z4,z5]),(0,[z0,z8,z2,z401,z4,z5]),(0,[z12,z0,z1,z205,z4,z5])],[(0,[z351,z40,z2,z14,z4,z5]),(0,[z0,z496,z1,z10,z70,z5]),(0,[z849,z1,z2,z10,z4,z5]),(0,[z0,z612,z2,z10,z4,z5])],[(0,[z0,z18,z317,z1,z10,z5]),(0,[z0,z1,z850,z10,z4,z5]),(0,[z0,z223,z18,z8,z10,z5]),(0,[z0,z18,z1,z10,z4,z851])],[(0,[z0,z1,z10,z852,z4,z5]),(0,[z0,z8,z2,z10,z853,z5]),(0,[z48,z12,z0,z8,z2,z5]),(0,[z0,z2,z10,z854,z4,z5]),(0,[z187,z0,z1,z119,z4,z5]),(0,[z0,z855,z2,z10,z4,z5]),(0,[z856,z1,z2,z14,z4,z5])],[(0,[z0,z1,z2,z10,z857,z4]),(0,[z0,z235,z379,z10,z4,z5])],[(0,[z12,z351,z40,z2,z4,z5]),(0,[z25,z12,z0,z8,z2,z5]),(0,[z12,z0,z18,z580,z1,z5]),(0,[z157,z1,z152,z10,z4,z52]),(0,[z194,z0,z1,z4,z5,z214])],[(0,[z94,z18,z1,z95,z4,z5]),(0,[z42,z8,z2,z10,z4,z309]),(0,[z0,z80,z2,z310,z4,z5]),(0,[z0,z18,z8,z213,z10,z5]),(0,[z628,z0,z2,z10,z4,z5]),(1,[z187,z0,z27,z1,z5]),(0,[z12,z0,z1,z2,z561,z5]),(0,[z0,z2,z10,z4,z5,z858]),(0,[z0,z10,z4,z5,z115,z15])],[(0,[z0,z859,z2,z10,z4,z5]),(0,[z0,z1,z2,z4,z5,z860]),(0,[z0,z18,z8,z10,z622,z5]),(1,[z12,z0,z18,z8,z5]),(0,[z12,z0,z1,z4,z861,z5])],[(0,[z242,z0,z8,z2,z10,z4]),(0,[z0,z2,z203,z24,z4,z5]),(0,[z42,z43,z2,z10,z4,z309]),(0,[z0,z18,z8,z26,z10,z5]),(0,[z0,z1,z2,z45,z14,z5])],[(0,[z134,z155,z0,z2,z10,z4])],[(0,[z0,z862,z1,z2,z10,z5]),(0,[z0,z1,z2,z863,z4,z5]),(0,[z0,z1,z10,z864,z4,z5]),(0,[z0,z67,z10,z28,z4,z5]),(0,[z0,z1,z2,z10,z5,z865]),(0,[z12,z0,z91,z1,z2,z5]),(0,[z0,z1,z2,z10,z444,z126])],[(0,[z0,z6,z40,z2,z4,z5]),(0,[z12,z0,z1,z2,z424,z5]),(0,[z251,z0,z1,z90,z2,z5]),(0,[z48,z194,z0,z1,z2,z5])],[(0,[z0,z1,z2,z10,z866,z5]),(0,[z0,z867,z177,z10,z4,z5]),(1,[z0,z1,z2,z238,z5])],[(0,[z0,z1,z2,z868,z4,z5]),(0,[z0,z2,z10,z24,z184,z5]),(0,[z869,z1,z2,z10,z4,z5]),(0,[z0,z870,z1,z2,z4,z5]),(0,[z0,z1,z787,z10,z4,z5]),(0,[z0,z8,z1,z426,z10,z5]),(0,[z0,z606,z2,z10,z4,z5])],[(0,[z1,z2,z10,z164,z427,z5]),(0,[z0,z18,z8,z83,z10,z5]),(0,[z0,z2,z10,z4,z5,z871]),(0,[z12,z0,z1,z2,z4,z851]),(0,[z0,z1,z10,z4,z5,z872])],[(0,[z12,z0,z18,z1,z127,z5]),(0,[z0,z2,z10,z873,z4,z5]),(0,[z0,z208,z447,z10,z4,z5]),(0,[z0,z18,z8,z321,z10,z5]),(1,[z12,z0,z308,z1,z5]),(0,[z0,z1,z874,z10,z4,z5])]],
   [[(0,[z0,z875,z2,z10,z4,z5]),(0,[z0,z83,z235,z10,z4,z5]),(0,[z0,z1,z117,z10,z28,z5]),(0,[z0,z876,z1,z2,z10,z5]),(0,[z0,z18,z8,z10,z24,z5]),(0,[z0,z877,z1,z10,z4,z5]),(0,[z347,z65,z1,z2,z10,z4])],[(0,[z0,z1,z10,z28,z124,z5]),(0,[z0,z80,z2,z70,z310,z5]),(0,[z0,z336,z1,z4,z311,z5]),(0,[z0,z1,z2,z878,z4,z5])],[(0,[z12,z0,z18,z1,z427,z5]),(0,[z0,z2,z321,z4,z412,z5]),(0,[z12,z0,z491,z8,z2,z5]),(0,[z0,z879,z2,z10,z4,z5])],[(0,[z43,z0,z18,z10,z4,z5]),(0,[z12,z0,z8,z2,z622,z5]),(0,[z12,z187,z0,z8,z2,z5]),(0,[z1,z63,z10,z28,z4,z5]),(0,[z48,z12,z0,z1,z2,z481]),(0,[z12,z0,z2,z160,z5,z115]),(0,[z75,z0,z1,z2,z10,z5])],[(0,[z880,z0,z1,z2,z10,z4]),(0,[z347,z40,z2,z10,z4,z5]),(0,[z0,z1,z10,z513,z4,z5]),(0,[z0,z18,z344,z10,z4,z5]),(0,[z0,z1,z10,z323,z4,z5])],[(0,[z0,z1,z2,z10,z4,z881]),(0,[z0,z2,z10,z882,z4,z5]),(0,[z0,z83,z10,z103,z4,z5]),(1,[z0,z8,z2,z180,z5]),(0,[z0,z2,z92,z24,z4,z5]),(1,[z0,z18,z330,z10,z5]),(0,[z0,z883,z1,z10,z4,z5])],[(0,[z0,z884,z2,z10,z4,z5]),(0,[z885,z0,z18,z8,z10,z5]),(0,[z29,z0,z18,z8,z10,z5]),(0,[z12,z0,z1,z662,z2,z5])],[(0,[z0,z1,z10,z886,z4,z5]),(0,[z0,z1,z2,z203,z195,z5]),(0,[z885,z12,z0,z8,z2,z5]),(0,[z0,z8,z2,z424,z4,z5])],[(0,[z0,z887,z2,z10,z4,z5]),(0,[z0,z8,z35,z10,z4,z5]),(0,[z0,z330,z2,z10,z4,z5]),(0,[z0,z1,z2,z118,z4,z5])],[(0,[z0,z80,z72,z2,z4,z5]),(0,[z0,z18,z1,z4,z497,z5])],[(1,[z1,z2,z430,z4,z5]),(0,[z0,z34,z2,z14,z4,z5]),(0,[z12,z0,z496,z1,z4,z5]),(0,[z665,z0,z18,z8,z10,z5])],[(0,[z0,z286,z1,z2,z10,z5]),(0,[z12,z0,z1,z2,z826,z5]),(0,[z888,z0,z1,z2,z4,z5]),(0,[z1,z2,z14,z4,z5,z298]),(0,[z2,z10,z4,z5,z307,z298])],[(0,[z0,z1,z889,z10,z4,z5]),(0,[z0,z1,z203,z28,z4,z5]),(0,[z12,z0,z176,z177,z4,z5]),(0,[z0,z1,z2,z10,z890,z5]),(0,[z12,z0,z8,z2,z24,z5]),(0,[z377,z418,z2,z10,z4,z5])],[(0,[z0,z2,z379,z10,z4,z5]),(0,[z8,z2,z10,z4,z5,z174]),(0,[z194,z0,z2,z24,z4,z5]),(0,[z0,z891,z2,z10,z4,z5]),(0,[z0,z1,z2,z10,z181,z5]),(0,[z892,z1,z2,z10,z4,z5]),(0,[z0,z205,z10,z4,z5,z115])],[(0,[z0,z1,z10,z271,z4,z5]),(0,[z0,z2,z14,z4,z588,z5])],[(0,[z0,z1,z893,z10,z4,z5]),(0,[z0,z1,z2,z894,z4,z5]),(0,[z0,z2,z10,z4,z895,z5])]],
   [[(0,[z1,z484,z10,z4,z171,z5]),(0,[z0,z1,z896,z10,z4,z5]),(0,[z12,z0,z344,z2,z4,z5]),(0,[z0,z67,z2,z253,z4,z5]),(0,[z0,z2,z10,z24,z23,z5]),(0,[z0,z6,z1,z2,z117,z5]),(0,[z0,z1,z2,z4,z503,z5]),(0,[z897,z1,z2,z10,z4,z5]),(0,[z0,z210,z10,z28,z4,z5]),(0,[z283,z18,z1,z10,z4,z5]),(0,[z0,z510,z152,z10,z4,z52]),(0,[z12,z0,z159,z2,z10,z5]),(0,[z0,z241,z2,z623,z4,z5]),(0,[z0,z2,z898,z10,z4,z5])],[(0,[z0,z1,z10,z28,z184,z5]),(0,[z242,z0,z1,z2,z304,z4]),(0,[z12,z0,z176,z8,z2,z5]),(0,[z0,z83,z379,z10,z4,z5]),(0,[z0,z8,z2,z456,z4,z5])],[(0,[z22,z18,z1,z10,z427,z5]),(0,[z1,z2,z10,z195,z164,z5]),(0,[z42,z12,z1,z2,z195,z5]),(0,[z0,z41,z2,z14,z4,z5]),(0,[z0,z72,z1,z10,z28,z5]),(0,[z12,z0,z8,z91,z2,z5]),(0,[z0,z1,z2,z10,z45,z5]),(0,[z0,z1,z2,z230,z14,z5]),(0,[z0,z2,z14,z4,z5,z115])],[(0,[z419,z1,z654,z10,z4,z5]),(0,[z75,z0,z1,z2,z169,z5]),(0,[z0,z68,z1,z9,z10,z5]),(0,[z12,z0,z8,z8,z2,z5]),(0,[z0,z18,z8,z65,z10,z5]),(0,[z12,z0,z1,z2,z416,z5]),(0,[z12,z0,z18,z1,z518,z5])],[(0,[z22,z1,z2,z14,z427,z5])],[(0,[z502,z0,z18,z8,z10,z5]),(0,[z0,z188,z1,z14,z4,z5])],[(0,[z1,z2,z10,z4,z171,z899]),(0,[z0,z900,z2,z10,z4,z5]),(1,[z0,z188,z8,z10,z5]),(0,[z0,z1,z802,z10,z4,z5]),(0,[z0,z901,z2,z10,z4,z5])],[(0,[z0,z1,z2,z10,z4,z902]),(0,[z12,z0,z18,z1,z95,z5]),(0,[z0,z72,z2,z321,z10,z5]),(0,[z12,z0,z1,z495,z2,z5]),(0,[z12,z0,z492,z1,z2,z5]),(0,[z0,z18,z1,z10,z263,z5]),(0,[z0,z18,z1,z180,z4,z5]),(0,[z12,z0,z1,z152,z4,z52])],[(0,[z0,z1,z10,z4,z903,z5]),(0,[z0,z904,z177,z10,z4,z5]),(0,[z0,z491,z2,z10,z4,z826]),(0,[z245,z12,z0,z1,z2,z5]),(0,[z29,z0,z10,z24,z4,z30]),(0,[z12,z0,z1,z205,z10,z5])],[(0,[z0,z905,z2,z321,z4,z5]),(0,[z0,z1,z2,z10,z4,z906]),(0,[z0,z1,z185,z222,z4,z5]),(0,[z0,z907,z2,z10,z4,z5]),(0,[z12,z0,z18,z574,z1,z5])],[(0,[z0,z908,z1,z2,z10,z5]),(0,[z0,z1,z909,z10,z4,z5]),(0,[z12,z0,z18,z1,z171,z5]),(0,[z194,z0,z1,z2,z160,z5]),(0,[z0,z1,z205,z10,z444,z160])],[(0,[z0,z910,z1,z10,z184,z5]),(0,[z0,z18,z286,z1,z10,z5]),(0,[z0,z911,z2,z10,z4,z5]),(0,[z0,z27,z1,z2,z10,z5]),(0,[z12,z0,z18,z1,z4,z5])],[(0,[z0,z1,z2,z912,z4,z5]),(0,[z0,z129,z10,z24,z4,z5]),(0,[z0,z913,z2,z10,z4,z5]),(0,[z0,z176,z914,z10,z4,z5]),(0,[z0,z2,z10,z915,z4,z5]),(0,[z0,z27,z2,z10,z274,z5]),(0,[z0,z18,z1,z10,z11,z5]),(0,[z0,z302,z10,z28,z4,z5])],[(0,[z0,z2,z10,z616,z234,z5]),(0,[z12,z0,z2,z4,z5,z306]),(0,[z0,z2,z10,z916,z4,z5]),(0,[z0,z1,z90,z2,z92,z5]),(0,[z0,z718,z2,z10,z4,z5])],[(0,[z0,z68,z10,z24,z4,z5]),(0,[z0,z1,z2,z917,z4,z5]),(0,[z0,z1,z10,z918,z4,z5]),(0,[z0,z2,z10,z70,z36,z5]),(0,[z0,z18,z8,z10,z561,z5]),(0,[z0,z91,z153,z10,z24,z5]),(0,[z0,z1,z10,z4,z111,z30])],[(0,[z0,z2,z919,z10,z4,z7]),(0,[z347,z18,z1,z10,z4,z5]),(0,[z0,z18,z159,z10,z4,z5])]],
   [[(0,[z0,z1,z10,z920,z4,z5]),(0,[z0,z1,z829,z10,z28,z5]),(0,[z242,z0,z1,z2,z14,z4]),(0,[z377,z1,z2,z10,z23,z5]),(0,[z12,z0,z18,z1,z5,z162]),(0,[z12,z921,z0,z1,z4,z5])],[(0,[z155,z216,z156,z2,z10,z4]),(0,[z0,z2,z10,z922,z184,z5]),(0,[z0,z18,z8,z14,z4,z5]),(0,[z0,z1,z10,z923,z4,z5]),(0,[z347,z1,z2,z14,z4,z5])],[(0,[z0,z1,z2,z10,z924,z4]),(0,[z22,z273,z1,z2,z427,z5]),(0,[z0,z1,z925,z10,z4,z5]),(0,[z12,z75,z0,z1,z2,z5])],[(0,[z157,z1,z2,z10,z4,z5]),(0,[z0,z8,z286,z2,z10,z5]),(0,[z0,z1,z2,z926,z4,z5]),(0,[z0,z1,z281,z218,z4,z5]),(0,[z12,z377,z1,z2,z4,z5]),(0,[z12,z0,z1,z426,z4,z5])],[(0,[z0,z286,z40,z2,z10,z5]),(0,[z0,z927,z2,z10,z4,z5]),(0,[z559,z18,z1,z10,z4,z5]),(0,[z0,z18,z1,z10,z28,z5]),(0,[z12,z0,z18,z1,z64,z5])],[(0,[z0,z8,z90,z2,z189,z5]),(0,[z130,z0,z2,z10,z4,z791])],[(0,[z0,z928,z2,z10,z4,z5]),(0,[z0,z929,z1,z2,z10,z5])],[(0,[z419,z322,z163,z10,z4,z5]),(0,[z0,z1,z185,z10,z4,z5]),(0,[z930,z1,z127,z10,z4,z5]),(0,[z0,z2,z253,z24,z4,z5]),(0,[z0,z8,z2,z10,z23,z5]),(0,[z0,z496,z80,z10,z4,z5]),(0,[z187,z0,z8,z119,z4,z5])],[(0,[z351,z2,z10,z108,z4,z5]),(0,[z242,z12,z0,z1,z2,z427]),(0,[z242,z0,z1,z2,z10,z23]),(0,[z931,z1,z2,z10,z4,z5]),(0,[z0,z483,z235,z10,z4,z5]),(0,[z0,z1,z932,z10,z4,z5]),(0,[z12,z0,z1,z2,z538,z5]),(0,[z48,z0,z2,z10,z37,z50])],[(0,[z0,z933,z2,z10,z4,z5]),(0,[z242,z1,z2,z10,z195,z4]),(0,[z0,z1,z934,z10,z4,z5]),(0,[z0,z1,z2,z935,z4,z5]),(0,[z12,z0,z308,z1,z239,z5]),(0,[z0,z1,z205,z114,z4,z5])],[(0,[z0,z936,z2,z10,z4,z5]),(0,[z0,z910,z1,z10,z4,z5]),(0,[z0,z1,z379,z10,z4,z5]),(0,[z12,z0,z18,z2,z24,z5])],[(0,[z0,z163,z289,z10,z4,z5]),(0,[z0,z1,z185,z291,z4,z5]),(0,[z0,z18,z6,z1,z4,z5]),(0,[z0,z2,z10,z258,z4,z5]),(0,[z12,z0,z18,z483,z1,z5]),(0,[z12,z0,z1,z2,z498,z5]),(0,[z0,z10,z28,z4,z5,z307]),(0,[z12,z0,z159,z2,z4,z5]),(0,[z0,z499,z2,z4,z839,z5])],[(0,[z0,z1,z2,z10,z937,z5]),(0,[z0,z1,z350,z119,z4,z5]),(0,[z0,z1,z10,z4,z5,z214]),(0,[z0,z2,z10,z938,z4,z5]),(0,[z377,z1,z2,z10,z444,z4])],[(0,[z134,z0,z65,z2,z10,z4]),(0,[z419,z591,z163,z10,z4,z5]),(0,[z0,z1,z2,z10,z939,z5]),(0,[z22,z1,z2,z10,z164,z5]),(0,[z0,z2,z10,z24,z4,z228])],[(0,[z134,z0,z18,z1,z10,z4]),(0,[z0,z208,z202,z10,z4,z5]),(0,[z0,z84,z2,z10,z4,z5]),(0,[z0,z402,z177,z10,z4,z5]),(0,[z0,z940,z18,z8,z10,z5])],[(0,[z941,z0,z1,z10,z4,z5]),(0,[z0,z90,z2,z942,z10,z5]),(0,[z0,z10,z24,z4,z303,z5]),(0,[z0,z1,z152,z14,z4,z52]),(0,[z12,z0,z1,z558,z4,z5])]],
   [[(0,[z0,z1,z2,z10,z4,z399]),(0,[z0,z943,z2,z10,z4,z5]),(0,[z182,z1,z10,z798,z4,z5]),(0,[z0,z2,z10,z922,z4,z5]),(0,[z0,z344,z10,z28,z4,z5]),(0,[z0,z18,z1,z10,z70,z5]),(0,[z0,z2,z9,z24,z14,z5])],[(0,[z132,z1,z2,z169,z4,z5]),(0,[z944,z0,z1,z2,z4,z5]),(0,[z0,z80,z72,z2,z10,z5]),(0,[z12,z0,z18,z8,z2,z5]),(0,[z0,z2,z10,z5,z151,z945])],[(1,[z134,z155,z2,z10,z4]),(0,[z187,z0,z946,z1,z4,z5]),(0,[z0,z8,z947,z2,z10,z5]),(0,[z0,z948,z2,z10,z4,z5]),(0,[z0,z1,z10,z444,z160,z15])],[(0,[z0,z8,z2,z596,z10,z5]),(0,[z0,z176,z379,z10,z4,z5]),(0,[z0,z18,z8,z10,z826,z5]),(0,[z0,z1,z10,z28,z853,z5]),(0,[z0,z949,z2,z10,z4,z5]),(0,[z12,z0,z18,z1,z5,z89]),(0,[z48,z0,z18,z1,z10,z50]),(0,[z12,z0,z1,z2,z443,z5])],[(0,[z0,z1,z2,z10,z4,z950]),(0,[z170,z0,z18,z1,z10,z5]),(0,[z0,z1,z10,z4,z5,z951]),(0,[z0,z10,z206,z28,z4,z5]),(0,[z0,z6,z84,z2,z4,z5]),(0,[z0,z27,z1,z2,z14,z5]),(0,[z0,z1,z281,z557,z4,z5]),(0,[z12,z0,z1,z28,z239,z5]),(0,[z952,z0,z1,z10,z4,z953]),(0,[z48,z12,z0,z1,z2,z50])],[(0,[z0,z1,z2,z4,z954,z5]),(0,[z0,z1,z2,z124,z14,z5]),(0,[z0,z91,z1,z2,z180,z5]),(0,[z0,z58,z2,z14,z4,z5]),(0,[z0,z302,z2,z9,z10,z5]),(0,[z17,z132,z1,z2,z4,z162]),(0,[z0,z955,z2,z10,z4,z5])],[(0,[z0,z8,z484,z10,z4,z5]),(0,[z155,z213,z2,z10,z4,z5]),(0,[z0,z1,z2,z253,z4,z5]),(0,[z0,z67,z2,z203,z4,z5]),(0,[z42,z1,z10,z28,z4,z309]),(0,[z12,z0,z956,z1,z2,z5]),(0,[z0,z18,z8,z10,z5,z30])],[(0,[z0,z2,z10,z24,z268,z5]),(0,[z0,z1,z2,z10,z957,z5]),(1,[z0,z496,z80,z4,z5]),(0,[z75,z0,z8,z2,z10,z5]),(0,[z0,z2,z10,z4,z5,z958])],[(0,[z0,z1,z959,z10,z4,z5]),(0,[z0,z18,z8,z127,z10,z5]),(0,[z12,z0,z344,z2,z10,z5]),(0,[z0,z8,z2,z10,z229,z5]),(0,[z12,z665,z0,z8,z2,z5]),(0,[z12,z347,z1,z2,z4,z5]),(0,[z0,z792,z27,z2,z10,z5])],[(0,[z168,z8,z2,z169,z4,z5]),(0,[z960,z1,z2,z10,z195,z5]),(0,[z0,z961,z1,z10,z4,z5]),(0,[z962,z0,z1,z2,z10,z5])],[(0,[z12,z0,z344,z2,z427,z5]),(0,[z0,z18,z963,z1,z10,z5]),(0,[z0,z1,z10,z4,z5,z964]),(0,[z0,z426,z10,z24,z4,z5]),(0,[z0,z18,z140,z1,z10,z5]),(0,[z46,z12,z0,z1,z2,z5]),(0,[z377,z1,z2,z4,z5,z469])],[(0,[z12,z0,z18,z1,z163,z5]),(0,[z168,z0,z18,z8,z10,z5]),(0,[z94,z0,z18,z8,z10,z5]),(0,[z0,z1,z513,z14,z4,z5]),(0,[z0,z286,z2,z10,z310,z5]),(0,[z0,z1,z965,z10,z4,z5]),(0,[z0,z2,z10,z966,z4,z5]),(0,[z0,z1,z10,z4,z181,z5]),(0,[z12,z0,z1,z4,z303,z5]),(0,[z48,z377,z1,z2,z10,z50])],[(0,[z0,z1,z967,z10,z4,z5]),(0,[z207,z1,z2,z10,z195,z5]),(0,[z12,z0,z1,z2,z70,z5]),(0,[z0,z26,z2,z88,z4,z5]),(0,[z0,z18,z8,z152,z10,z5]),(0,[z29,z0,z1,z10,z4,z968]),(0,[z1,z2,z969,z10,z4,z5]),(0,[z240,z0,z1,z281,z4,z5])],[(0,[z42,z1,z185,z10,z4,z309]),(0,[z0,z18,z1,z10,z970,z5]),(1,[z12,z0,z302,z2,z5]),(0,[z0,z308,z10,z4,z59,z5])],[(0,[z0,z8,z10,z24,z28,z5]),(0,[z12,z0,z8,z2,z444,z5]),(0,[z18,z634,z1,z10,z4,z5])],[(0,[z0,z18,z166,z1,z10,z5]),(0,[z273,z0,z344,z2,z4,z5]),(0,[z0,z8,z971,z2,z10,z5]),(0,[z0,z223,z246,z10,z4,z5]),(0,[z0,z10,z28,z4,z59,z5]),(0,[z0,z1,z10,z4,z972,z5])]],
   [[(0,[z0,z1,z973,z249,z4,z5]),(0,[z22,z0,z18,z8,z10,z5]),(0,[z0,z1,z2,z4,z5,z974]),(0,[z12,z617,z0,z1,z2,z5]),(0,[z0,z18,z10,z200,z263,z5]),(0,[z0,z975,z2,z10,z4,z5]),(0,[z0,z1,z2,z10,z238,z5]),(0,[z112,z0,z76,z10,z4,z5])],[(0,[z0,z976,z1,z10,z4,z5]),(0,[z0,z1,z977,z10,z4,z5]),(0,[z0,z1,z10,z28,z4,z228]),(0,[z0,z1,z10,z978,z4,z5]),(0,[z0,z49,z8,z10,z4,z5]),(0,[z979,z75,z0,z2,z10,z5]),(0,[z0,z980,z2,z10,z4,z5])],[(0,[z0,z322,z10,z28,z4,z5]),(0,[z12,z0,z8,z2,z5,z30]),(0,[z0,z409,z10,z28,z4,z5]),(0,[z48,z377,z1,z2,z10,z4])],[(0,[z0,z1,z2,z203,z427,z5]),(0,[z242,z12,z0,z1,z2,z5]),(0,[z0,z1,z10,z4,z981,z5]),(0,[z12,z0,z18,z1,z10,z5]),(0,[z12,z0,z1,z2,z5,z595]),(0,[z0,z76,z2,z14,z4,z5])],[(0,[z0,z1,z2,z4,z982,z5]),(0,[z0,z8,z2,z10,z4,z228]),(0,[z347,z41,z2,z10,z4,z5]),(0,[z0,z8,z2,z10,z230,z5]),(0,[z0,z8,z2,z10,z36,z5]),(0,[z0,z1,z28,z4,z248,z5]),(0,[z0,z1,z2,z10,z5,z983]),(0,[z0,z18,z1,z189,z4,z5]),(0,[z0,z1,z9,z28,z14,z5]),(0,[z12,z0,z838,z1,z4,z5])],[(0,[z502,z0,z83,z10,z4,z5]),(0,[z0,z244,z495,z10,z4,z5]),(0,[z0,z8,z2,z10,z5,z282]),(0,[z0,z2,z24,z4,z248,z5]),(0,[z984,z0,z1,z2,z10,z5]),(0,[z187,z0,z84,z119,z4,z5]),(0,[z12,z0,z2,z274,z4,z5]),(0,[z0,z18,z1,z10,z5,z151])],[(0,[z0,z1,z2,z10,z985,z5]),(0,[z0,z336,z2,z24,z4,z5]),(0,[z0,z289,z10,z28,z4,z5])],[(0,[z0,z18,z1,z216,z10,z4]),(0,[z0,z1,z2,z10,z4,z505]),(0,[z0,z18,z10,z4,z5,z306]),(0,[z0,z336,z8,z1,z2,z5]),(0,[z187,z0,z1,z835,z4,z5]),(0,[z12,z0,z18,z27,z1,z5]),(0,[z0,z529,z2,z10,z4,z5]),(0,[z986,z0,z2,z10,z4,z5]),(0,[z0,z1,z2,z14,z5,z151]),(0,[z0,z1,z2,z10,z5,z126]),(0,[z0,z1,z2,z444,z160,z411])],[(0,[z0,z591,z10,z28,z4,z5]),(0,[z12,z0,z1,z2,z746,z5]),(0,[z0,z2,z987,z10,z4,z5]),(0,[z0,z1,z10,z350,z4,z5]),(0,[z0,z988,z2,z10,z4,z5]),(0,[z12,z112,z0,z1,z4,z5])],[(0,[z0,z344,z2,z9,z10,z5]),(0,[z0,z2,z10,z4,z5,z989]),(0,[z0,z940,z1,z10,z4,z561]),(0,[z12,z17,z0,z18,z1,z5]),(0,[z12,z0,z2,z289,z4,z5]),(0,[z0,z2,z10,z990,z4,z5])],[(0,[z0,z286,z156,z2,z10,z5]),(0,[z273,z0,z18,z1,z4,z5]),(0,[z1,z2,z10,z4,z5,z505]),(0,[z0,z18,z8,z10,z5,z309]),(0,[z12,z0,z1,z2,z847,z5]),(0,[z0,z1,z2,z991,z4,z5]),(0,[z0,z1,z10,z4,z5,z15]),(0,[z992,z326,z1,z2,z4,z5]),(0,[z603,z75,z0,z1,z10,z5])],[(0,[z0,z1,z10,z4,z993,z5]),(0,[z12,z0,z8,z495,z2,z5]),(0,[z0,z18,z8,z10,z263,z5]),(0,[z0,z1,z2,z994,z10,z5])],[(0,[z782,z1,z127,z10,z4,z5]),(0,[z0,z10,z24,z4,z139,z5]),(0,[z0,z995,z2,z10,z4,z5])],[(0,[z0,z1,z2,z10,z996,z5]),(0,[z0,z26,z321,z28,z4,z5]),(0,[z0,z997,z2,z10,z4,z5]),(0,[z187,z0,z1,z498,z4,z5]),(0,[z0,z49,z10,z4,z5,z37])],[(0,[z12,z0,z1,z484,z4,z5]),(0,[z0,z2,z10,z4,z5,z998]),(0,[z0,z6,z286,z1,z2,z5]),(0,[z0,z8,z2,z10,z320,z5]),(0,[z48,z0,z1,z2,z10,z481])],[(0,[z0,z8,z221,z10,z4,z5]),(0,[z42,z999,z1,z2,z10,z4]),(0,[z0,z425,z2,z10,z4,z5]),(0,[z0,z6,z83,z1,z4,z5]),(0,[z0,z80,z2,z623,z4,z5]),(0,[z0,z27,z8,z2,z10,z5])]],
   [[(0,[z12,z22,z0,z18,z1,z5]),(0,[z0,z1,z2,z547,z4,z5]),(0,[z992,z12,z0,z8,z2,z5]),(0,[z0,z91,z629,z1,z10,z5]),(0,[z12,z0,z1,z28,z160,z5]),(0,[z0,z2,z10,z4,z62,z5]),(0,[z17,z112,z0,z1,z4,z162])],[(0,[z0,z1000,z2,z10,z4,z5]),(0,[z0,z1001,z1,z2,z10,z5]),(0,[z0,z18,z8,z10,z5,z791]),(0,[z0,z8,z90,z10,z28,z5]),(0,[z377,z2,z10,z24,z4,z5]),(0,[z12,z0,z1,z2,z5,z151])],[(0,[z155,z156,z221,z10,z4,z5]),(0,[z0,z8,z447,z10,z4,z5]),(0,[z0,z18,z34,z10,z4,z5]),(0,[z0,z1,z14,z4,z311,z5]),(0,[z0,z91,z121,z10,z24,z5]),(0,[z0,z2,z10,z4,z5,z1002]),(0,[z0,z18,z1,z28,z14,z5]),(0,[z12,z1,z2,z4,z5,z814]),(0,[z0,z1,z2,z9,z14,z5]),(0,[z0,z237,z2,z14,z4,z5]),(0,[z0,z76,z10,z4,z5,z227])],[(0,[z182,z127,z10,z24,z4,z5]),(0,[z12,z0,z18,z1,z169,z5]),(0,[z0,z1,z10,z1003,z4,z5]),(0,[z0,z1,z10,z1004,z4,z5]),(0,[z225,z1,z10,z28,z4,z171]),(0,[z0,z18,z8,z10,z498,z5]),(0,[z0,z18,z8,z10,z148,z5]),(0,[z0,z418,z10,z28,z4,z5])],[(0,[z12,z207,z0,z18,z1,z5]),(0,[z0,z8,z2,z60,z4,z293])],[(0,[z12,z0,z1,z2,z195,z5]),(0,[z224,z0,z18,z1,z10,z5]),(0,[z0,z1,z2,z537,z14,z5]),(0,[z0,z10,z28,z4,z200,z5]),(0,[z0,z1,z2,z4,z87,z162])],[(0,[z12,z0,z8,z2,z5,z309]),(0,[z0,z72,z83,z2,z10,z5]),(0,[z0,z8,z2,z10,z1005,z5]),(0,[z12,z0,z1,z2,z1006,z5])],[(0,[z0,z344,z10,z513,z4,z5]),(0,[z12,z0,z8,z2,z263,z5])],[(0,[z0,z1,z216,z10,z28,z4]),(0,[z0,z18,z8,z10,z28,z5]),(0,[z0,z1,z1007,z10,z4,z5]),(0,[z12,z0,z91,z1,z28,z5]),(0,[z0,z91,z492,z1,z2,z5]),(0,[z12,z0,z2,z24,z239,z5]),(0,[z0,z1,z10,z4,z5,z1008])],[(0,[z0,z1,z1009,z10,z4,z5]),(0,[z207,z67,z2,z10,z195,z5]),(0,[z0,z6,z8,z2,z4,z5]),(0,[z12,z0,z18,z1,z321,z5])],[(0,[z0,z1,z1010,z10,z4,z5]),(0,[z0,z1011,z2,z10,z4,z5]),(0,[z0,z1,z2,z1012,z4,z5]),(0,[z0,z205,z10,z24,z4,z5]),(0,[z0,z1013,z2,z10,z4,z5])],[(0,[z0,z10,z206,z513,z4,z5]),(0,[z0,z1,z1014,z10,z4,z5]),(0,[z12,z0,z940,z18,z1,z5]),(0,[z18,z1,z10,z4,z5,z38]),(0,[z0,z18,z1,z10,z444,z160])],[(0,[z1015,z40,z2,z10,z4,z5]),(0,[z0,z1,z2,z203,z4,z5]),(0,[z0,z1,z1016,z10,z4,z5]),(0,[z22,z68,z1,z10,z427,z5]),(0,[z12,z0,z1,z1017,z2,z5]),(0,[z0,z18,z1,z117,z10,z5]),(0,[z0,z1,z92,z28,z4,z5]),(0,[z12,z0,z18,z1,z14,z5]),(0,[z48,z12,z0,z18,z1,z5]),(0,[z0,z32,z2,z10,z4,z5]),(0,[z0,z1,z14,z4,z613,z5]),(0,[z0,z1018,z2,z10,z4,z5])],[(0,[z0,z1,z2,z14,z4,z5]),(0,[z12,z0,z8,z40,z2,z5]),(0,[z12,z0,z1,z2,z1019,z5]),(0,[z12,z0,z8,z2,z5,z791]),(0,[z0,z1,z2,z4,z1020,z5]),(0,[z0,z1,z205,z10,z4,z5]),(0,[z921,z0,z1,z10,z4,z5]),(0,[z0,z1,z2,z14,z444,z160])],[(0,[z42,z1,z2,z10,z4,z671]),(0,[z0,z936,z2,z10,z184,z5]),(0,[z0,z1021,z1,z10,z124,z5]),(0,[z12,z0,z34,z2,z4,z5]),(0,[z12,z0,z499,z1,z2,z5]),(0,[z132,z2,z10,z24,z4,z5]),(0,[z25,z12,z0,z18,z1,z5])],[(0,[z0,z128,z10,z24,z4,z5]),(0,[z0,z496,z1,z10,z4,z5]),(0,[z0,z18,z8,z10,z293,z5]),(0,[z12,z0,z8,z2,z148,z5]),(0,[z187,z0,z1,z350,z4,z5]),(0,[z0,z58,z2,z180,z4,z5]),(0,[z0,z1,z2,z1022,z4,z5]),(0,[z12,z1,z2,z4,z5,z38]),(0,[z0,z1,z2,z4,z5,z411]),(0,[z75,z0,z1,z2,z14,z5]),(0,[z0,z418,z10,z4,z5,z214])]],
   [[(0,[z0,z1,z2,z1023,z4,z5]),(0,[z0,z1,z10,z4,z5,z1024]),(0,[z1,z10,z4,z5,z298,z227])],[(0,[z0,z1,z2,z763,z427,z5]),(0,[z0,z1,z1025,z10,z4,z5]),(0,[z0,z308,z8,z10,z4,z5]),(0,[z0,z8,z153,z10,z4,z5]),(0,[z187,z0,z27,z1,z10,z5]),(0,[z856,z1,z2,z10,z4,z5])],[(0,[z0,z1026,z2,z10,z4,z5]),(0,[z0,z21,z10,z28,z4,z5]),(0,[z0,z1,z10,z1027,z4,z5]),(0,[z0,z1,z2,z10,z4,z1028]),(0,[z102,z0,z1,z2,z4,z5]),(0,[z0,z2,z10,z24,z234,z5]),(0,[z0,z2,z10,z24,z431,z5]),(0,[z0,z1,z2,z10,z4,z851])],[(0,[z0,z8,z216,z2,z10,z4]),(0,[z0,z18,z8,z156,z10,z5]),(0,[z25,z0,z574,z2,z4,z5]),(0,[z0,z1029,z1,z10,z4,z5])],[(0,[z0,z6,z156,z2,z4,z5]),(0,[z242,z0,z1,z2,z10,z444]),(0,[z12,z0,z8,z2,z28,z5]),(0,[z0,z425,z249,z10,z4,z5])],[(0,[z524,z156,z2,z10,z4,z5]),(0,[z0,z1,z447,z253,z4,z5]),(0,[z0,z336,z1,z28,z4,z5])],[(0,[z182,z1,z654,z10,z4,z5]),(0,[z94,z1,z2,z95,z4,z5]),(0,[z207,z1,z2,z10,z164,z5]),(0,[z12,z0,z18,z1,z60,z5]),(0,[z17,z0,z18,z1,z4,z162]),(0,[z0,z1,z2,z1030,z4,z5]),(0,[z0,z10,z28,z4,z5,z275]),(0,[z75,z17,z0,z1,z2,z5])],[(0,[z0,z524,z2,z10,z4,z5]),(0,[z0,z1,z10,z28,z23,z5]),(0,[z0,z8,z2,z10,z371,z5]),(0,[z0,z176,z246,z10,z4,z5]),(0,[z0,z286,z1,z2,z14,z5]),(0,[z0,z1031,z1,z2,z4,z5]),(0,[z0,z2,z10,z45,z24,z5]),(0,[z12,z0,z1,z2,z444,z160])],[(0,[z0,z1,z10,z513,z4,z228]),(0,[z0,z8,z2,z10,z415,z5]),(0,[z377,z8,z2,z10,z4,z5])],[(0,[z0,z369,z128,z10,z4,z5]),(0,[z0,z369,z129,z10,z4,z5]),(0,[z242,z22,z1,z2,z10,z4]),(0,[z12,z0,z244,z8,z2,z5]),(0,[z251,z0,z2,z24,z4,z5]),(0,[z0,z18,z1,z10,z5,z659]),(0,[z1,z2,z10,z5,z298,z151])],[(0,[z0,z34,z2,z222,z4,z5]),(0,[z0,z176,z757,z10,z4,z5]),(0,[z0,z18,z1,z114,z4,z5]),(0,[z0,z1,z670,z2,z4,z5]),(0,[z12,z986,z0,z2,z4,z5])],[(0,[z0,z18,z1,z401,z4,z5]),(0,[z12,z0,z8,z213,z2,z5]),(0,[z12,z0,z2,z36,z4,z5]),(0,[z366,z75,z0,z1,z2,z5])],[(0,[z1,z2,z430,z10,z4,z5]),(0,[z242,z0,z1,z10,z513,z4]),(0,[z0,z8,z28,z14,z4,z5]),(0,[z12,z187,z0,z18,z1,z5]),(0,[z0,z1,z10,z4,z5,z227])],[(0,[z42,z130,z155,z2,z10,z4]),(0,[z0,z743,z2,z10,z4,z5]),(0,[z1032,z0,z1,z2,z10,z5]),(0,[z12,z0,z90,z2,z61,z5])],[(0,[z0,z286,z1,z2,z401,z5]),(0,[z0,z1033,z1,z2,z4,z5]),(0,[z0,z496,z84,z10,z4,z5]),(0,[z0,z49,z1,z4,z5,z469])],[(0,[z1034,z0,z1,z2,z10,z4]),(0,[z0,z18,z10,z274,z4,z5]),(0,[z0,z1,z1035,z119,z4,z5]),(0,[z0,z10,z28,z4,z5,z37])]],
   [[(0,[z556,z1,z2,z10,z195,z5]),(0,[z12,z0,z324,z18,z1,z5]),(0,[z885,z12,z0,z18,z1,z5])],[(0,[z0,z1,z2,z1036,z4,z5]),(0,[z0,z18,z1,z10,z372,z5])],[(0,[z22,z2,z10,z206,z427,z5]),(0,[z0,z41,z2,z222,z4,z5]),(0,[z135,z0,z8,z2,z10,z5]),(0,[z12,z0,z8,z281,z2,z5]),(0,[z0,z18,z1,z602,z10,z5]),(0,[z0,z1,z10,z11,z4,z5]),(0,[z12,z0,z1,z1037,z2,z5]),(0,[z132,z1,z10,z28,z4,z5])],[(0,[z0,z1,z2,z1038,z4,z5]),(0,[z0,z8,z128,z10,z4,z5]),(0,[z12,z0,z1,z128,z4,z5]),(0,[z0,z8,z129,z10,z4,z5]),(0,[z12,z0,z18,z176,z1,z5]),(0,[z0,z1,z2,z4,z1039,z5]),(0,[z12,z0,z8,z83,z2,z5]),(0,[z0,z8,z10,z28,z148,z5])],[(0,[z0,z80,z2,z1040,z4,z5]),(0,[z0,z1,z2,z1041,z4,z5]),(0,[z0,z1,z2,z1042,z4,z5]),(0,[z157,z1,z127,z10,z4,z5]),(0,[z12,z0,z1,z2,z1043,z5]),(0,[z12,z0,z2,z24,z160,z5]),(0,[z46,z0,z1,z10,z4,z89]),(0,[z0,z845,z2,z10,z4,z5]),(0,[z29,z0,z1,z14,z4,z30])],[(0,[z0,z1044,z2,z10,z4,z5]),(0,[z42,z12,z1,z2,z4,z309]),(0,[z0,z18,z8,z90,z10,z5]),(0,[z132,z8,z2,z10,z4,z5]),(0,[z0,z2,z189,z24,z4,z5]),(0,[z2,z10,z24,z4,z5,z298]),(0,[z12,z0,z1,z2,z5,z659])],[(0,[z0,z484,z10,z24,z4,z5]),(0,[z134,z0,z2,z10,z4,z301]),(0,[z0,z1045,z2,z10,z4,z5])],[(0,[z242,z0,z2,z10,z206,z4]),(0,[z285,z0,z1,z2,z4,z5]),(0,[z48,z0,z1,z10,z214,z50])],[(0,[z0,z34,z2,z10,z4,z5]),(0,[z1046,z1,z163,z10,z4,z5]),(0,[z42,z1,z2,z10,z4,z1047]),(0,[z12,z556,z1,z2,z195,z5]),(0,[z0,z286,z83,z1,z10,z5]),(0,[z12,z0,z8,z2,z177,z5])],[(0,[z168,z326,z1,z2,z4,z5]),(0,[z207,z0,z18,z8,z10,z5]),(0,[z0,z8,z2,z10,z234,z5]),(0,[z12,z0,z18,z80,z1,z5]),(0,[z0,z1,z2,z70,z14,z5]),(0,[z0,z1,z10,z4,z1048,z5]),(0,[z0,z1,z1049,z10,z4,z5]),(0,[z0,z1,z2,z4,z497,z5]),(0,[z0,z1,z249,z4,z5,z1050]),(0,[z12,z0,z554,z18,z1,z5])],[(0,[z0,z1,z1051,z10,z4,z5]),(0,[z0,z68,z1,z14,z4,z5]),(0,[z0,z67,z2,z14,z4,z5]),(0,[z1052,z1,z2,z10,z4,z5]),(0,[z12,z0,z18,z1,z119,z5]),(0,[z0,z1,z2,z45,z189,z5]),(0,[z0,z2,z10,z4,z5,z1053]),(0,[z0,z18,z907,z10,z4,z5]),(0,[z0,z18,z1,z10,z742,z5]),(0,[z0,z2,z10,z391,z4,z5])],[(0,[z12,z0,z72,z1,z2,z5]),(0,[z0,z574,z2,z321,z4,z5]),(0,[z0,z499,z2,z88,z4,z5]),(0,[z0,z8,z2,z10,z438,z5]),(0,[z0,z188,z8,z10,z148,z5])],[(0,[z155,z156,z484,z10,z4,z5]),(0,[z1054,z0,z2,z10,z4,z5]),(0,[z187,z0,z27,z1,z4,z5]),(0,[z0,z159,z10,z28,z4,z5]),(0,[z0,z1,z2,z14,z742,z5])],[(0,[z0,z1021,z1,z10,z4,z5]),(0,[z207,z1,z2,z195,z14,z5]),(0,[z0,z18,z8,z10,z195,z5]),(0,[z0,z1055,z1,z10,z4,z5]),(0,[z12,z0,z1,z2,z372,z5]),(0,[z704,z8,z2,z10,z4,z5]),(0,[z1056,z0,z1,z2,z10,z4]),(0,[z0,z1057,z1,z2,z4,z5]),(0,[z1058,z1,z2,z10,z4,z5]),(0,[z392,z12,z1,z2,z4,z5]),(0,[z12,z0,z1,z2,z1059,z5])],[(0,[z0,z1,z253,z28,z4,z5]),(0,[z0,z31,z8,z2,z10,z5]),(0,[z0,z1,z357,z10,z4,z5]),(0,[z0,z18,z27,z1,z10,z5]),(1,[z0,z1,z2,z10,z126])],[(0,[z0,z2,z10,z4,z5,z306]),(0,[z0,z1060,z2,z10,z4,z5]),(0,[z0,z84,z127,z10,z4,z5]),(0,[z0,z18,z1,z10,z124,z5]),(0,[z0,z1,z2,z1061,z4,z5]),(0,[z0,z223,z602,z10,z4,z5]),(0,[z73,z12,z0,z8,z2,z5]),(0,[z1062,z0,z1,z2,z4,z5]),(0,[z48,z0,z1,z2,z10,z50]),(0,[z0,z1063,z2,z10,z4,z5])]],
   [[(0,[z0,z41,z2,z10,z4,z5]),(0,[z1064,z1,z127,z10,z4,z5]),(0,[z283,z1,z2,z10,z4,z5]),(0,[z240,z0,z1,z947,z4,z5]),(0,[z1065,z0,z1,z10,z4,z5])],[(0,[z0,z8,z202,z10,z4,z5]),(0,[z0,z510,z2,z10,z4,z5]),(0,[z0,z140,z2,z10,z24,z5])],[(0,[z0,z1,z2,z10,z1066,z5]),(0,[z22,z1,z2,z10,z427,z5]),(0,[z1,z2,z1067,z10,z4,z5]),(0,[z12,z0,z8,z2,z826,z5]),(0,[z51,z0,z2,z10,z4,z5])],[(0,[z12,z0,z18,z1,z5,z481]),(0,[z0,z1068,z1,z10,z4,z5])],[(0,[z0,z18,z1,z10,z714,z5]),(0,[z0,z1,z2,z10,z1069,z5]),(0,[z1,z2,z10,z195,z23,z5]),(0,[z0,z8,z2,z4,z5,z469]),(0,[z12,z0,z18,z1,z9,z5]),(0,[z86,z556,z1,z2,z4,z5]),(0,[z12,z0,z2,z4,z59,z5]),(0,[z0,z55,z426,z10,z4,z5])],[(0,[z0,z1,z2,z10,z1070,z5]),(0,[z134,z0,z80,z2,z10,z4]),(0,[z0,z18,z1,z10,z1071,z5]),(0,[z0,z1,z10,z28,z5,z282]),(0,[z0,z1,z145,z14,z4,z5])],[(0,[z351,z524,z2,z10,z4,z5]),(0,[z0,z1,z2,z9,z304,z5]),(0,[z0,z8,z2,z10,z226,z5]),(0,[z12,z0,z907,z2,z4,z5])],[(0,[z0,z1,z1072,z10,z4,z5]),(0,[z1,z2,z10,z4,z5,z174]),(0,[z0,z1073,z2,z10,z4,z5]),(0,[z0,z2,z1074,z10,z4,z5]),(0,[z0,z1,z2,z180,z4,z5]),(0,[z12,z0,z18,z1,z249,z5]),(0,[z12,z0,z302,z2,z10,z5])],[(0,[z1075,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z10,z1076,z5]),(0,[z0,z2,z10,z4,z5,z1077]),(0,[z251,z0,z18,z1,z2,z5]),(0,[z251,z0,z1,z28,z4,z5])],[(0,[z12,z0,z8,z2,z195,z5]),(0,[z0,z1078,z2,z10,z4,z5]),(0,[z0,z1,z10,z408,z4,z5]),(0,[z0,z1,z33,z10,z5,z151])],[(0,[z0,z2,z10,z1079,z4,z5]),(0,[z94,z1,z2,z95,z124,z5]),(0,[z1080,z1,z2,z10,z4,z5]),(0,[z0,z2,z10,z4,z7,z257]),(0,[z17,z1,z2,z4,z298,z162])],[(0,[z12,z0,z1,z2,z124,z5]),(0,[z0,z1,z447,z203,z4,z5]),(0,[z0,z496,z177,z10,z4,z5]),(0,[z1,z10,z28,z4,z5,z298])],[(0,[z0,z91,z1,z426,z10,z5]),(0,[z0,z390,z2,z10,z4,z5]),(0,[z0,z58,z2,z189,z4,z5])],[(0,[z0,z2,z10,z4,z7,z1081]),(0,[z366,z12,z0,z1,z2,z5])],[(0,[z134,z0,z2,z177,z10,z4]),(0,[z12,z0,z1,z202,z4,z5]),(0,[z0,z18,z8,z10,z171,z5]),(0,[z0,z26,z2,z1082,z4,z5]),(0,[z0,z8,z10,z4,z311,z5]),(0,[z0,z1,z2,z1083,z4,z5]),(0,[z1084,z0,z1,z2,z10,z5])],[(0,[z347,z1,z2,z10,z4,z5]),(0,[z0,z18,z1,z10,z184,z5]),(0,[z0,z2,z10,z882,z23,z5]),(0,[z0,z1,z2,z1085,z4,z5])]],
   [[(0,[z12,z0,z1,z2,z714,z5]),(0,[z0,z1086,z2,z10,z124,z5]),(0,[z0,z18,z1,z222,z4,z5]),(0,[z1,z2,z10,z4,z5,z1087]),(0,[z0,z1088,z1,z10,z4,z5]),(0,[z0,z210,z2,z14,z4,z5]),(0,[z0,z2,z10,z1089,z4,z5])],[(0,[z0,z1,z10,z4,z1090,z5]),(0,[z0,z18,z369,z10,z4,z5]),(0,[z0,z18,z21,z10,z4,z5]),(0,[z0,z1,z2,z14,z184,z5]),(0,[z12,z0,z1,z2,z427,z5]),(0,[z242,z0,z2,z10,z24,z4]),(0,[z0,z68,z344,z10,z4,z5]),(0,[z0,z2,z321,z1091,z4,z5]),(0,[z112,z0,z10,z24,z4,z5]),(0,[z0,z1092,z1,z10,z4,z5]),(0,[z12,z0,z1,z2,z1071,z5]),(0,[z0,z1,z10,z4,z861,z5])],[(0,[z0,z1,z1093,z10,z4,z5]),(0,[z42,z1,z2,z10,z4,z505]),(0,[z0,z18,z91,z10,z24,z5])],[(0,[z0,z1094,z1,z10,z4,z5]),(0,[z351,z18,z40,z10,z4,z5]),(0,[z0,z1095,z2,z10,z4,z5]),(0,[z0,z80,z72,z1,z2,z5]),(0,[z0,z496,z8,z10,z4,z5])],[(0,[z0,z2,z10,z1096,z4,z5]),(0,[z1097,z1,z2,z95,z4,z5]),(0,[z559,z1,z2,z10,z4,z5]),(0,[z0,z26,z84,z2,z4,z5]),(0,[z0,z18,z499,z8,z10,z5]),(0,[z0,z18,z8,z10,z5,z162]),(0,[z0,z669,z2,z10,z4,z5])],[(0,[z0,z1098,z1,z2,z4,z5]),(0,[z0,z1,z1099,z10,z4,z5]),(0,[z0,z1,z824,z10,z4,z5]),(0,[z0,z1100,z2,z10,z4,z5]),(0,[z556,z1,z2,z95,z4,z5]),(0,[z0,z286,z2,z10,z7,z5]),(0,[z12,z0,z1,z2,z117,z5]),(0,[z0,z499,z72,z1,z2,z5]),(0,[z0,z8,z2,z396,z10,z5]),(0,[z0,z8,z121,z10,z4,z5]),(0,[z0,z2,z10,z24,z5,z380]),(0,[z0,z159,z2,z9,z10,z5]),(0,[z377,z49,z1,z10,z4,z5])],[(0,[z42,z1,z2,z10,z4,z1101]),(0,[z0,z1,z2,z10,z5,z1102]),(0,[z130,z0,z286,z2,z10,z5]),(0,[z0,z8,z2,z942,z10,z5]),(0,[z0,z18,z302,z10,z4,z5]),(0,[z251,z0,z18,z1,z263,z5]),(0,[z0,z1,z9,z11,z14,z5]),(0,[z0,z1,z10,z1103,z4,z5])],[(0,[z0,z2,z10,z1104,z4,z5]),(0,[z0,z202,z10,z24,z4,z5]),(0,[z1105,z0,z2,z10,z4,z5]),(0,[z0,z18,z1,z4,z248,z5]),(0,[z1106,z1,z2,z10,z4,z5]),(0,[z0,z1,z152,z10,z4,z259]),(0,[z1107,z1,z2,z10,z4,z5]),(0,[z0,z1,z2,z114,z444,z160])],[(0,[z0,z2,z1108,z10,z4,z5]),(0,[z0,z1,z2,z10,z4,z1109]),(0,[z0,z2,z10,z4,z5,z1110]),(0,[z0,z2,z206,z14,z4,z5]),(0,[z0,z176,z401,z177,z4,z5]),(0,[z12,z0,z8,z518,z2,z5]),(0,[z187,z0,z27,z1,z119,z5])],[(0,[z0,z18,z330,z2,z10,z5]),(0,[z12,z0,z1,z160,z5,z15])],[(0,[z157,z1,z163,z10,z4,z5]),(0,[z168,z1,z2,z291,z4,z5]),(0,[z94,z1,z2,z95,z184,z5]),(0,[z0,z8,z2,z304,z4,z5]),(0,[z12,z0,z344,z1,z2,z5]),(0,[z0,z80,z72,z2,z310,z5]),(0,[z0,z18,z629,z1,z10,z5]),(0,[z12,z0,z18,z18,z1,z5]),(0,[z12,z0,z2,z4,z200,z5]),(0,[z12,z0,z149,z2,z4,z5]),(0,[z0,z10,z4,z59,z303,z5])],[(0,[z12,z0,z1,z2,z184,z5]),(0,[z0,z176,z286,z10,z4,z5]),(0,[z240,z12,z0,z8,z2,z5]),(0,[z0,z1,z2,z4,z5,z1111]),(0,[z0,z76,z2,z10,z5,z151])],[(0,[z12,z0,z2,z206,z4,z5]),(0,[z1,z2,z10,z4,z171,z505]),(0,[z0,z18,z8,z235,z10,z5]),(0,[z758,z8,z2,z10,z4,z5]),(0,[z0,z302,z2,z14,z4,z5])],[(0,[z12,z0,z369,z2,z4,z5]),(0,[z12,z0,z21,z2,z4,z5]),(0,[z0,z379,z177,z10,z4,z5]),(0,[z135,z0,z18,z8,z10,z5]),(0,[z187,z0,z425,z2,z4,z5]),(0,[z0,z1112,z2,z10,z4,z5]),(0,[z0,z1,z152,z10,z4,z52]),(0,[z0,z1,z2,z4,z1113,z5]),(0,[z0,z1,z10,z4,z52,z259]),(0,[z0,z2,z10,z4,z5,z945])],[(0,[z0,z18,z1,z10,z4,z5]),(0,[z135,z12,z0,z8,z2,z5]),(0,[z12,z0,z91,z2,z24,z5])],[(0,[z0,z208,z10,z28,z4,z5]),(0,[z0,z1114,z2,z10,z4,z5]),(1,[z0,z8,z426,z10,z5]),(0,[z0,z2,z10,z204,z148,z5]),(0,[z0,z18,z9,z10,z36,z5]),(0,[z0,z2,z10,z4,z5,z1115])]],
   [[(0,[z0,z1,z2,z10,z164,z5]),(0,[z0,z2,z291,z24,z4,z5]),(0,[z0,z1,z2,z10,z70,z5]),(0,[z0,z8,z2,z10,z537,z5]),(0,[z12,z0,z8,z2,z5,z162]),(0,[z0,z1,z10,z4,z5,z1116])],[(0,[z1117,z156,z2,z10,z4,z5]),(0,[z0,z1,z1118,z10,z4,z5]),(0,[z0,z1119,z2,z10,z4,z5])],[(0,[z351,z40,z2,z10,z4,z5]),(0,[z0,z18,z1,z291,z4,z5]),(1,[z1,z2,z10,z4,z505]),(0,[z0,z1,z2,z1120,z4,z5]),(0,[z12,z0,z302,z2,z4,z5])],[(0,[z0,z2,z10,z4,z5,z1121]),(0,[z0,z1122,z1,z10,z4,z5]),(0,[z0,z1,z1123,z10,z4,z5]),(0,[z12,z0,z308,z1,z2,z5]),(0,[z0,z1,z10,z1124,z4,z5])],[(0,[z0,z18,z1,z10,z1125,z5]),(0,[z0,z1,z2,z4,z5,z1126]),(0,[z0,z1,z153,z92,z4,z5])],[(0,[z0,z84,z163,z10,z4,z5]),(0,[z0,z369,z10,z28,z4,z5]),(0,[z0,z1,z2,z10,z1127,z5]),(0,[z0,z27,z2,z10,z24,z5]),(0,[z0,z1,z10,z4,z52,z953]),(0,[z0,z2,z4,z5,z37,z469])],[(0,[z0,z1,z2,z453,z4,z5]),(0,[z130,z0,z6,z2,z4,z5]),(0,[z0,z18,z8,z602,z10,z5]),(0,[z0,z2,z10,z332,z4,z5]),(0,[z0,z299,z2,z14,z4,z5]),(0,[z0,z159,z10,z4,z5,z15])],[(0,[z1128,z1,z2,z10,z4,z5]),(0,[z0,z176,z602,z10,z4,z5]),(0,[z0,z2,z10,z274,z4,z5]),(0,[z316,z18,z1,z10,z4,z5]),(0,[z0,z1129,z2,z10,z4,z5])],[(0,[z0,z18,z568,z1,z4,z5]),(0,[z12,z0,z18,z1,z947,z5]),(0,[z377,z1,z10,z28,z4,z5])],[(0,[z130,z0,z484,z10,z4,z5]),(0,[z0,z1130,z2,z10,z4,z5]),(0,[z0,z1,z2,z350,z4,z5])],[(0,[z12,z0,z1,z2,z4,z5]),(0,[z12,z0,z317,z1,z2,z5]),(0,[z0,z1,z2,z423,z4,z5]),(0,[z0,z1,z2,z1131,z4,z5])],[(0,[z12,z0,z1,z2,z820,z5]),(0,[z0,z1,z281,z4,z822,z5])],[(0,[z1,z524,z2,z10,z4,z5]),(0,[z12,z0,z18,z1,z310,z5]),(0,[z0,z8,z90,z2,z180,z5]),(0,[z0,z2,z180,z24,z4,z5]),(0,[z0,z18,z47,z10,z4,z5]),(0,[z0,z1,z28,z4,z5,z469]),(0,[z0,z750,z2,z10,z4,z5]),(1,[z0,z1,z10,z4,z259]),(0,[z0,z1,z10,z5,z227,z151])],[(0,[z0,z2,z24,z4,z5,z469]),(0,[z0,z18,z84,z10,z4,z5]),(0,[z0,z1132,z2,z10,z4,z5])],[(0,[z0,z18,z1,z596,z10,z5]),(0,[z207,z1,z447,z10,z195,z5]),(0,[z12,z0,z8,z2,z293,z5]),(0,[z0,z18,z91,z1,z424,z5]),(0,[z0,z18,z10,z4,z59,z5]),(0,[z744,z0,z1,z10,z4,z5]),(0,[z1133,z0,z1,z2,z4,z5])],[(0,[z0,z1086,z2,z10,z4,z5]),(0,[z12,z0,z1134,z1,z2,z5]),(0,[z212,z0,z18,z8,z10,z5]),(0,[z979,z0,z2,z10,z4,z5])]],
   [[(0,[z0,z1,z2,z1135,z10,z5]),(0,[z12,z0,z1,z2,z1125,z5]),(0,[z0,z344,z2,z14,z4,z5]),(0,[z12,z1,z2,z195,z171,z5]),(0,[z1136,z1,z2,z10,z4,z5]),(0,[z12,z0,z8,z26,z2,z5]),(0,[z0,z18,z8,z1,z10,z5]),(0,[z1,z2,z63,z14,z4,z5]),(0,[z12,z157,z1,z2,z4,z5]),(0,[z12,z316,z1,z2,z4,z5]),(0,[z17,z0,z2,z4,z307,z162])],[(0,[z0,z674,z2,z10,z4,z5]),(0,[z0,z1,z185,z10,z23,z5]),(0,[z1056,z0,z8,z2,z10,z4])],[(0,[z419,z163,z10,z24,z4,z5]),(0,[z0,z286,z1,z127,z10,z5]),(0,[z0,z1,z10,z1137,z4,z5]),(0,[z0,z18,z8,z483,z10,z5]),(0,[z0,z91,z2,z92,z24,z5]),(0,[z0,z1,z2,z1138,z4,z5]),(0,[z73,z0,z1,z2,z4,z481])],[(0,[z0,z1,z484,z14,z4,z5]),(0,[z12,z0,z85,z1,z2,z5]),(0,[z1,z2,z95,z291,z4,z5]),(0,[z0,z1,z2,z1139,z4,z5]),(0,[z1062,z0,z8,z2,z4,z5]),(0,[z48,z0,z8,z2,z10,z50]),(0,[z0,z55,z10,z28,z4,z5]),(0,[z12,z0,z413,z2,z4,z5]),(0,[z12,z0,z2,z4,z5,z307]),(0,[z12,z0,z1,z2,z1140,z5])],[(0,[z155,z2,z10,z4,z1141,z5]),(0,[z0,z1,z2,z10,z1142,z5]),(0,[z12,z0,z1,z447,z4,z5]),(0,[z0,z1,z291,z28,z4,z5]),(0,[z42,z18,z1,z10,z4,z309]),(0,[z0,z1,z2,z4,z5,z1143]),(0,[z1144,z1,z2,z10,z4,z5]),(0,[z0,z1,z2,z189,z4,z5]),(0,[z365,z18,z1,z10,z4,z5]),(0,[z12,z0,z2,z4,z5,z37]),(0,[z377,z1,z10,z4,z5,z214])],[(0,[z0,z1,z2,z10,z1145,z5]),(0,[z0,z208,z2,z253,z4,z5]),(0,[z1,z2,z10,z195,z5,z1146]),(0,[z0,z1,z2,z10,z5,z1147]),(0,[z0,z8,z10,z406,z4,z5]),(0,[z130,z0,z10,z28,z4,z301]),(0,[z12,z0,z159,z1,z2,z5]),(0,[z0,z1,z2,z10,z5,z151]),(0,[z0,z1148,z2,z10,z4,z5])],[(0,[z347,z156,z2,z10,z4,z5]),(0,[z0,z1149,z1,z2,z10,z5]),(0,[z0,z1,z2,z10,z1150,z5]),(0,[z0,z2,z1151,z10,z4,z5]),(0,[z42,z1,z2,z14,z4,z309]),(0,[z12,z0,z8,z947,z2,z5]),(0,[z0,z18,z1,z88,z10,z5]),(0,[z12,z0,z1,z90,z2,z5])],[(0,[z0,z484,z10,z4,z7,z5]),(0,[z155,z698,z2,z10,z4,z5]),(0,[z12,z351,z0,z8,z2,z5]),(0,[z0,z2,z1152,z10,z4,z5]),(0,[z75,z0,z1,z10,z5,z227])],[(0,[z0,z1,z2,z1153,z4,z5]),(0,[z0,z1,z2,z1154,z4,z5]),(0,[z1,z2,z10,z4,z5,z1155]),(0,[z0,z80,z2,z1156,z4,z5]),(0,[z0,z10,z406,z24,z4,z5]),(0,[z0,z8,z2,z557,z10,z5]),(0,[z8,z2,z10,z4,z5,z298]),(0,[z1,z2,z10,z735,z4,z5]),(0,[z0,z18,z55,z1,z10,z5])],[(0,[z0,z2,z10,z4,z5,z1157]),(0,[z0,z18,z8,z10,z427,z5]),(0,[z0,z1,z10,z28,z234,z5]),(0,[z42,z48,z12,z0,z1,z2]),(0,[z187,z0,z176,z80,z4,z5]),(0,[z12,z0,z24,z28,z4,z5]),(0,[z12,z0,z84,z2,z4,z5]),(0,[z992,z12,z0,z18,z1,z5]),(0,[z0,z1,z10,z1158,z4,z5]),(0,[z0,z159,z205,z10,z4,z5])],[(0,[z0,z1,z1159,z10,z4,z5]),(0,[z0,z176,z177,z14,z4,z5]),(0,[z0,z1,z2,z10,z5,z1160]),(0,[z0,z2,z321,z236,z4,z5]),(0,[z361,z12,z0,z8,z2,z5])],[(0,[z12,z0,z8,z2,z163,z5]),(0,[z0,z2,z10,z24,z500,z5]),(0,[z0,z2,z10,z24,z204,z5]),(0,[z187,z0,z210,z119,z4,z5]),(0,[z0,z1,z10,z4,z5,z1161]),(0,[z0,z159,z2,z4,z5,z411])],[(0,[z0,z18,z591,z10,z4,z5]),(0,[z0,z176,z286,z1,z10,z5]),(0,[z0,z18,z8,z286,z10,z5]),(0,[z0,z1162,z2,z10,z4,z5])],[(0,[z134,z0,z1,z2,z10,z4]),(1,[z187,z0,z425,z4,z5]),(0,[z0,z1,z2,z10,z1163,z5]),(0,[z12,z0,z1,z2,z853,z5])],[(0,[z42,z1,z2,z10,z1164,z4]),(0,[z0,z6,z1,z28,z4,z5]),(0,[z0,z496,z80,z2,z4,z5]),(0,[z0,z26,z2,z236,z4,z5]),(0,[z0,z1,z249,z350,z4,z5]),(0,[z848,z1,z10,z28,z4,z5]),(0,[z75,z17,z0,z1,z2,z162])],[(0,[z0,z1,z10,z1165,z4,z5]),(0,[z0,z1,z2,z95,z124,z5]),(0,[z0,z34,z2,z291,z4,z5]),(0,[z0,z83,z10,z1166,z4,z5]),(0,[z0,z188,z1,z4,z248,z5]),(0,[z0,z2,z10,z4,z1167,z5]),(0,[z0,z2,z10,z4,z5,z1168])]],
   [[(0,[z0,z1169,z1,z10,z4,z5]),(0,[z0,z1170,z2,z10,z4,z5]),(0,[z1,z2,z10,z4,z5,z1171]),(0,[z0,z1,z180,z28,z4,z5]),(0,[z0,z49,z418,z10,z4,z5])],[(0,[z0,z1,z656,z10,z4,z5]),(0,[z182,z8,z127,z10,z4,z5]),(0,[z0,z1,z2,z14,z4,z228]),(0,[z0,z1,z1172,z10,z4,z5]),(0,[z1,z2,z10,z4,z5,z1173]),(0,[z194,z0,z18,z1,z4,z5]),(0,[z12,z0,z18,z1,z152,z5]),(0,[z0,z244,z10,z4,z766,z5])],[(1,[z524,z2,z10,z4,z5]),(0,[z12,z155,z156,z2,z4,z5]),(0,[z0,z322,z2,z14,z4,z5]),(0,[z0,z1,z2,z1174,z4,z5]),(0,[z0,z2,z10,z16,z124,z5]),(0,[z0,z1,z28,z304,z4,z5]),(0,[z0,z2,z10,z1175,z4,z5]),(0,[z245,z0,z18,z8,z10,z5]),(0,[z0,z8,z281,z249,z4,z5]),(0,[z0,z18,z1,z2,z92,z5]),(0,[z0,z2,z10,z4,z5,z1176]),(0,[z502,z12,z0,z18,z1,z5]),(0,[z0,z1,z2,z4,z5,z706]),(0,[z0,z1,z14,z4,z5,z214])],[(0,[z0,z2,z24,z304,z4,z5]),(0,[z0,z1,z2,z10,z1177,z5]),(0,[z12,z0,z8,z2,z10,z5]),(0,[z0,z8,z426,z10,z4,z5]),(0,[z0,z1,z1035,z835,z4,z5]),(0,[z702,z1,z2,z1178,z4,z5])],[(0,[z0,z1,z1179,z10,z4,z5]),(0,[z0,z1,z2,z1180,z4,z5]),(0,[z0,z2,z10,z1181,z4,z5]),(0,[z0,z1182,z2,z10,z4,z5]),(0,[z0,z18,z1119,z10,z4,z5]),(0,[z1,z2,z14,z4,z5,z38])],[(0,[z0,z1,z10,z183,z4,z5]),(0,[z0,z1,z2,z1183,z4,z5]),(0,[z12,z0,z8,z2,z427,z5]),(0,[z0,z1,z2,z10,z1184,z5]),(0,[z12,z0,z1,z153,z4,z5]),(0,[z0,z18,z1,z424,z4,z5]),(0,[z187,z0,z1,z64,z4,z5])],[(0,[z0,z1,z2,z10,z4,z1185]),(0,[z0,z18,z10,z206,z4,z5]),(0,[z12,z0,z2,z206,z427,z5]),(0,[z1186,z1,z2,z10,z427,z5]),(0,[z0,z188,z1,z10,z4,z5]),(0,[z12,z0,z223,z8,z2,z5])],[(0,[z1187,z40,z2,z10,z4,z5]),(0,[z0,z1,z2,z10,z4,z1188]),(0,[z0,z41,z2,z291,z4,z5]),(0,[z1,z2,z10,z4,z5,z1189]),(0,[z12,z0,z326,z8,z2,z5]),(0,[z0,z18,z1,z64,z10,z5])],[(0,[z12,z0,z1190,z1,z2,z5]),(0,[z12,z0,z591,z2,z4,z5]),(0,[z0,z591,z2,z14,z4,z5]),(0,[z0,z1,z35,z14,z4,z5]),(0,[z0,z2,z10,z1191,z4,z5]),(0,[z0,z2,z321,z537,z4,z5])],[(0,[z225,z1,z2,z10,z4,z1192]),(0,[z0,z80,z406,z310,z4,z5]),(0,[z194,z377,z1,z2,z4,z5])],[(0,[z0,z18,z322,z10,z4,z5]),(0,[z0,z1,z2,z10,z1193,z5]),(0,[z0,z18,z8,z95,z10,z5]),(0,[z0,z2,z10,z4,z5,z1194]),(0,[z0,z1,z947,z249,z4,z5])],[(0,[z40,z524,z2,z10,z4,z5]),(0,[z0,z2,z10,z4,z5,z1195]),(0,[z273,z0,z2,z206,z4,z5]),(0,[z12,z0,z8,z65,z2,z5]),(0,[z0,z1,z2,z10,z444,z160])],[(0,[z0,z1,z221,z14,z4,z5]),(0,[z0,z1196,z1,z10,z4,z5]),(0,[z0,z6,z1,z127,z4,z5]),(0,[z12,z0,z1,z2,z1178,z5]),(0,[z0,z176,z6,z1,z4,z5]),(0,[z0,z1,z2,z117,z10,z5]),(0,[z0,z1,z189,z28,z4,z5]),(0,[z12,z0,z49,z1,z4,z5])],[(0,[z0,z2,z10,z36,z4,z5]),(0,[z0,z91,z10,z24,z28,z5])],[(0,[z0,z2,z10,z1197,z4,z5]),(0,[z242,z0,z1,z10,z28,z4]),(1,[z0,z2,z10,z4,z257]),(0,[z75,z1,z2,z10,z5,z298])],[(0,[z0,z1,z447,z14,z4,z5]),(0,[z1,z2,z10,z4,z171,z1198]),(0,[z0,z1,z10,z4,z1199,z5]),(0,[z0,z153,z10,z24,z4,z5]),(0,[z0,z1,z2,z4,z238,z5])]],
   [[(0,[z0,z1,z2,z60,z4,z1200]),(0,[z0,z1,z2,z1201,z4,z5]),(0,[z0,z1,z1202,z10,z4,z5]),(0,[z75,z0,z2,z10,z24,z5])],[(0,[z42,z34,z2,z10,z4,z309]),(0,[z225,z18,z1,z10,z4,z171]),(0,[z0,z176,z10,z20,z4,z5]),(0,[z0,z80,z84,z2,z4,z5]),(0,[z0,z8,z10,z311,z148,z5]),(0,[z0,z1,z152,z10,z4,z561]),(0,[z0,z2,z4,z200,z497,z5]),(0,[z0,z10,z28,z4,z588,z5])],[(0,[z351,z0,z18,z8,z10,z5]),(0,[z0,z1,z1203,z10,z4,z5]),(0,[z12,z0,z1,z2,z763,z5]),(0,[z0,z1,z1204,z10,z4,z5]),(0,[z0,z713,z2,z10,z4,z5]),(0,[z0,z18,z8,z10,z4,z5]),(0,[z0,z8,z2,z10,z204,z5])],[(0,[z0,z2,z10,z4,z1205,z5]),(0,[z0,z176,z6,z10,z4,z5]),(0,[z12,z0,z286,z1,z2,z5]),(0,[z0,z2,z942,z10,z4,z5]),(0,[z0,z1,z90,z153,z10,z5]),(0,[z12,z0,z18,z91,z1,z5]),(0,[z0,z91,z2,z10,z36,z5]),(0,[z130,z0,z2,z10,z4,z257]),(0,[z0,z1,z2,z9,z5,z411]),(0,[z0,z418,z2,z14,z4,z5])],[(0,[z0,z1206,z2,z10,z4,z5]),(0,[z12,z0,z18,z8,z1,z5]),(0,[z0,z1,z10,z45,z11,z5]),(0,[z0,z1,z2,z9,z189,z5])],[(0,[z22,z344,z2,z10,z427,z5]),(0,[z0,z177,z10,z226,z4,z5]),(0,[z0,z1,z10,z4,z303,z5]),(0,[z0,z10,z28,z4,z5,z115])],[(0,[z0,z8,z10,z513,z4,z5]),(0,[z0,z2,z321,z4,z5,z1207]),(0,[z179,z0,z18,z8,z10,z5]),(0,[z0,z18,z1,z1035,z10,z5])],[(0,[z419,z8,z163,z10,z4,z5]),(0,[z0,z1,z202,z253,z4,z5]),(0,[z0,z1,z1208,z10,z4,z5]),(0,[z157,z2,z289,z10,z4,z5])],[(0,[z566,z156,z2,z10,z4,z5]),(0,[z0,z1,z2,z1178,z124,z5]),(0,[z0,z286,z2,z10,z24,z5]),(0,[z0,z188,z8,z1,z10,z5]),(0,[z0,z1,z121,z92,z4,z5]),(0,[z0,z18,z10,z36,z4,z5]),(0,[z0,z1209,z2,z10,z4,z5]),(0,[z0,z1,z2,z10,z1210,z5])],[(0,[z0,z40,z484,z10,z4,z5]),(0,[z134,z155,z1,z2,z10,z4]),(0,[z12,z419,z0,z8,z2,z5]),(0,[z273,z0,z1,z2,z4,z5]),(0,[z42,z41,z2,z10,z4,z309]),(0,[z42,z54,z1,z2,z10,z4]),(0,[z0,z72,z2,z177,z10,z5]),(0,[z12,z0,z213,z1,z2,z5]),(0,[z0,z1211,z2,z10,z4,z5])],[(0,[z1212,z40,z2,z10,z4,z5]),(0,[z12,z0,z8,z2,z95,z5]),(0,[z42,z1,z2,z10,z195,z444]),(0,[z0,z1,z10,z978,z234,z5]),(0,[z0,z1213,z2,z10,z4,z5]),(0,[z0,z8,z2,z10,z328,z5]),(1,[z0,z336,z8,z2,z5]),(0,[z0,z18,z55,z10,z4,z5]),(0,[z0,z1,z2,z114,z4,z5])],[(0,[z12,z0,z18,z40,z1,z5]),(0,[z0,z1,z1214,z10,z4,z5]),(0,[z12,z1,z2,z195,z427,z5]),(0,[z0,z208,z2,z203,z4,z5]),(0,[z12,z0,z1,z2,z445,z5]),(0,[z0,z1,z2,z401,z4,z5]),(0,[z0,z1,z2,z10,z1215,z5]),(0,[z48,z0,z1,z2,z14,z50])],[(0,[z0,z1,z10,z70,z406,z5]),(0,[z25,z0,z72,z2,z10,z5]),(0,[z0,z1,z10,z45,z28,z5])],[(0,[z12,z0,z1,z829,z2,z5]),(0,[z0,z1,z10,z199,z124,z5]),(0,[z12,z0,z8,z2,z171,z5]),(0,[z1216,z0,z8,z2,z10,z5]),(0,[z0,z2,z60,z24,z4,z293]),(0,[z0,z18,z10,z4,z5,z307]),(0,[z0,z1,z1217,z10,z4,z5]),(0,[z0,z1,z2,z10,z4,z126])],[(0,[z43,z0,z10,z28,z4,z5]),(0,[z1218,z0,z1,z2,z4,z5]),(0,[z0,z8,z889,z10,z4,z5]),(0,[z12,z0,z8,z2,z4,z5]),(0,[z12,z0,z90,z2,z24,z5]),(0,[z0,z18,z10,z4,z5,z37]),(0,[z112,z132,z1,z10,z4,z5])],[(0,[z0,z72,z26,z1,z2,z5]),(0,[z0,z2,z10,z1219,z4,z5]),(0,[z12,z0,z2,z59,z239,z5])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z12,z134,z0,z8,z2]),(0,[z42,z553,z2,z10,z4]),(0,[z187,z0,z1,z937,z5]),(0,[z0,z18,z8,z10,z589])],[(0,[z12,z0,z442,z2,z5]),(0,[z1,z2,z10,z23,z505]),(0,[z0,z176,z286,z401,z5]),(0,[z245,z12,z0,z2,z791]),(0,[z12,z0,z8,z2,z589]),(0,[z603,z12,z0,z1,z5])],[(0,[z0,z1220,z2,z10,z5]),(0,[z12,z0,z150,z2,z5])],[(0,[z12,z0,z534,z1,z5]),(0,[z1,z2,z430,z124,z5]),(0,[z2,z10,z206,z164,z5])],[(0,[z12,z0,z18,z369,z5]),(0,[z186,z0,z18,z1,z5]),(0,[z0,z71,z8,z10,z5]),(0,[z12,z0,z8,z406,z5]),(0,[z758,z602,z10,z4,z5]),(0,[z0,z8,z492,z2,z5]),(0,[z1062,z0,z18,z1,z5])],[(0,[z0,z1,z2,z1221,z5]),(0,[z0,z8,z2,z238,z5])],[(0,[z524,z221,z10,z4,z5]),(0,[z1,z654,z10,z4,z5]),(0,[z0,z2,z1222,z4,z5]),(0,[z0,z2,z10,z1223,z5]),(0,[z782,z554,z8,z10,z5]),(0,[z12,z0,z669,z2,z5])],[(0,[z0,z176,z917,z4,z5]),(0,[z0,z27,z1,z1035,z5]),(0,[z0,z18,z1,z10,z126]),(0,[z0,z1,z10,z181,z5])]],
   [[(0,[z12,z0,z8,z202,z5]),(0,[z0,z350,z24,z4,z5]),(0,[z12,z0,z1,z2,z126])],[(0,[z1,z10,z513,z164,z5]),(0,[z0,z18,z10,z204,z5]),(0,[z12,z0,z18,z1119,z5]),(0,[z12,z0,z18,z58,z5])],[(0,[z12,z0,z8,z323,z5]),(0,[z365,z18,z8,z10,z5]),(0,[z0,z18,z10,z394,z5]),(0,[z0,z1,z2,z1224,z5])],[(0,[z0,z1196,z8,z10,z5]),(0,[z12,z0,z1206,z2,z5]),(0,[z0,z1021,z8,z10,z5]),(0,[z12,z0,z1021,z1,z5]),(0,[z0,z1169,z8,z10,z5]),(0,[z12,z0,z344,z513,z5]),(0,[z0,z390,z10,z28,z5]),(0,[z0,z1,z4,z1225,z5])],[(0,[z0,z176,z926,z4,z5]),(0,[z601,z0,z8,z2,z5]),(0,[z12,z665,z85,z2,z5]),(0,[z0,z8,z249,z230,z5]),(0,[z12,z0,z2,z1226,z5]),(0,[z0,z838,z8,z10,z5]),(0,[z12,z782,z554,z1,z5]),(0,[z1,z10,z1227,z4,z5])],[(0,[z134,z347,z2,z10,z4]),(0,[z242,z12,z0,z68,z1]),(0,[z12,z0,z491,z2,z826]),(0,[z12,z0,z8,z5,z15]),(0,[z0,z336,z8,z28,z5]),(0,[z0,z1,z10,z1228,z5])],[(0,[z12,z212,z213,z2,z5]),(0,[z187,z0,z27,z1,z5])],[(0,[z12,z0,z1,z1099,z5]),(0,[z12,z0,z933,z2,z5]),(0,[z0,z117,z379,z10,z5]),(0,[z0,z80,z72,z2,z5]),(0,[z0,z18,z236,z4,z5]),(0,[z12,z0,z18,z8,z5]),(0,[z377,z1,z2,z10,z126])]],
   [[(0,[z134,z0,z18,z8,z10]),(0,[z0,z18,z1,z290,z5]),(0,[z12,z0,z18,z344,z5]),(0,[z0,z18,z942,z10,z5]),(0,[z12,z0,z1,z181,z5])],[(0,[z1,z2,z195,z763,z5]),(0,[z0,z18,z1,z804,z5]),(0,[z347,z2,z10,z4,z266]),(0,[z12,z18,z1,z5,z298]),(0,[z12,z0,z578,z2,z5])],[(0,[z12,z1105,z0,z2,z5]),(0,[z1062,z0,z176,z4,z5]),(0,[z12,z0,z302,z2,z5]),(0,[z12,z758,z8,z2,z5])],[(0,[z1,z2,z430,z184,z5]),(0,[z1,z2,z10,z164,z5]),(0,[z18,z8,z10,z5,z298]),(0,[z0,z18,z8,z5,z469]),(0,[z0,z1,z14,z4,z259]),(0,[z12,z0,z308,z59,z5])],[(0,[z12,z347,z18,z1,z5])],[(0,[z931,z130,z2,z10,z4]),(0,[z17,z0,z18,z8,z162]),(0,[z0,z2,z10,z204,z5]),(0,[z0,z18,z1,z539,z5]),(0,[z0,z425,z662,z4,z5])],[],[(0,[z0,z18,z8,z253,z5]),(0,[z42,z43,z2,z14,z4]),(0,[z75,z0,z1,z2,z443])]],
   [[(0,[z12,z0,z8,z216,z2]),(0,[z12,z0,z911,z2,z5])],[(0,[z224,z0,z496,z4,z5]),(0,[z212,z18,z213,z10,z5])],[(0,[z12,z0,z8,z484,z5]),(0,[z0,z8,z350,z4,z5]),(0,[z12,z18,z758,z1,z5]),(0,[z12,z0,z18,z159,z5])],[(0,[z0,z904,z6,z4,z5]),(0,[z0,z2,z236,z4,z5]),(0,[z1062,z0,z223,z4,z5]),(0,[z0,z2,z204,z248,z5]),(0,[z12,z0,z1,z5,z1229])],[(0,[z0,z10,z415,z103,z5]),(0,[z12,z157,z8,z2,z5]),(0,[z12,z0,z18,z674,z5])],[(0,[z134,z155,z18,z10,z4]),(0,[z0,z8,z2,z180,z5]),(0,[z0,z18,z8,z497,z5]),(0,[z0,z18,z8,z100,z5])],[(0,[z0,z6,z72,z2,z5]),(0,[z12,z0,z2,z916,z5]),(0,[z0,z1,z1230,z4,z5])],[(0,[z42,z43,z2,z10,z23]),(0,[z12,z0,z71,z1,z5]),(0,[z12,z0,z65,z2,z826]),(0,[z130,z347,z802,z10,z4]),(0,[z251,z0,z18,z1,z5]),(0,[z12,z0,z901,z2,z5])]],
   [[],[(0,[z12,z1,z2,z164,z5]),(0,[z12,z283,z8,z2,z5]),(0,[z12,z0,z8,z153,z5])],[(0,[z12,z0,z610,z2,z5]),(0,[z12,z0,z18,z5,z115]),(0,[z12,z0,z1,z1158,z5])],[(0,[z224,z0,z18,z622,z5])],[(0,[z0,z976,z8,z10,z5]),(0,[z12,z0,z560,z1,z5]),(0,[z0,z209,z8,z10,z5]),(0,[z12,z758,z1,z2,z5]),(0,[z0,z496,z80,z70,z5]),(0,[z12,z0,z8,z152,z52])],[(0,[z1,z10,z28,z164,z5]),(0,[z12,z0,z18,z5,z306]),(0,[z0,z2,z1231,z10,z5]),(0,[z12,z559,z8,z2,z5]),(0,[z0,z8,z10,z1232,z5]),(0,[z245,z0,z18,z10,z791]),(0,[z0,z188,z336,z8,z5]),(0,[z251,z0,z18,z330,z5]),(0,[z0,z18,z788,z10,z5]),(0,[z1,z63,z10,z4,z259])],[(0,[z0,z18,z8,z10,z5]),(0,[z18,z524,z10,z4,z5]),(0,[z0,z18,z1233,z10,z5]),(0,[z0,z1,z2,z469,z126])],[(0,[z12,z0,z8,z2,z5]),(0,[z0,z286,z379,z10,z5]),(0,[z0,z10,z28,z204,z5]),(0,[z12,z0,z18,z274,z5]),(0,[z12,z0,z18,z1,z851])]],
   [[(0,[z322,z654,z10,z4,z5]),(0,[z42,z637,z2,z10,z4]),(0,[z213,z656,z10,z4,z5]),(0,[z0,z568,z8,z2,z5])],[(0,[z524,z2,z14,z4,z5]),(0,[z12,z0,z18,z34,z5]),(0,[z12,z0,z121,z24,z5]),(0,[z12,z0,z18,z36,z5])],[(0,[z1,z430,z28,z4,z5]),(0,[z12,z0,z344,z28,z5]),(0,[z12,z0,z496,z8,z5]),(0,[z992,z326,z8,z2,z5]),(0,[z0,z2,z92,z204,z5]),(0,[z0,z1,z1234,z4,z5])],[(0,[z0,z18,z26,z372,z5])],[(0,[z730,z0,z80,z4,z5]),(0,[z0,z8,z787,z10,z5]),(0,[z12,z0,z1,z787,z5]),(0,[z316,z18,z8,z10,z5]),(0,[z157,z18,z8,z10,z5])],[(0,[z134,z0,z484,z10,z4]),(0,[z0,z176,z390,z10,z5]),(0,[z0,z286,z402,z10,z5]),(0,[z12,z0,z83,z495,z5]),(0,[z12,z0,z18,z792,z5]),(0,[z392,z12,z18,z1,z5])],[(0,[z1056,z155,z2,z10,z4]),(0,[z12,z0,z370,z2,z5]),(0,[z0,z188,z8,z10,z5]),(0,[z0,z1,z2,z4,z87])],[(0,[z187,z0,z1095,z4,z5]),(0,[z0,z18,z6,z8,z5]),(0,[z12,z0,z8,z5,z227])]],
   [[(0,[z12,z0,z344,z2,z228]),(0,[z0,z18,z8,z203,z5])],[(0,[z0,z176,z219,z4,z5]),(0,[z347,z2,z10,z4,z257])],[(0,[z0,z8,z2,z147,z5]),(0,[z0,z18,z10,z966,z5])],[(0,[z0,z243,z8,z10,z5]),(0,[z781,z0,z8,z2,z5]),(0,[z0,z1,z10,z4,z1235])],[(0,[z0,z639,z6,z4,z5]),(0,[z0,z8,z1016,z10,z5]),(0,[z242,z12,z0,z8,z2])],[(0,[z242,z12,z0,z344,z2]),(0,[z102,z0,z18,z1,z5]),(0,[z0,z2,z10,z4,z1236]),(0,[z179,z580,z8,z10,z5]),(0,[z0,z2,z14,z4,z257]),(0,[z12,z0,z1,z5,z1024]),(0,[z0,z1,z2,z114,z126])],[(0,[z0,z18,z137,z10,z5]),(0,[z0,z2,z4,z1237,z5]),(0,[z0,z18,z330,z14,z5])],[(0,[z0,z18,z773,z10,z5]),(0,[z0,z904,z286,z10,z5]),(0,[z12,z0,z137,z2,z5]),(0,[z0,z6,z379,z4,z5]),(0,[z0,z2,z70,z236,z5]),(0,[z1056,z0,z18,z8,z10])]],
   [[(0,[z12,z0,z773,z2,z5]),(0,[z242,z12,z0,z1,z513]),(0,[z12,z0,z18,z55,z5]),(0,[z12,z0,z883,z1,z5])],[(0,[z0,z910,z936,z10,z5]),(0,[z12,z0,z159,z2,z5])],[(0,[z12,z0,z8,z11,z5]),(0,[z1133,z0,z18,z1,z5]),(0,[z12,z0,z1211,z2,z5])],[(0,[z1196,z156,z10,z4,z5]),(0,[z0,z8,z2,z486,z5]),(0,[z1,z2,z253,z164,z5]),(0,[z12,z0,z2,z5,z563]),(0,[z0,z2,z1238,z4,z5]),(0,[z46,z0,z8,z10,z89]),(0,[z0,z8,z10,z181,z5]),(0,[z545,z2,z10,z4,z399]),(0,[z12,z0,z18,z84,z5]),(0,[z48,z377,z49,z1,z10])],[(0,[z0,z2,z424,z204,z5]),(0,[z0,z1,z2,z87,z151])],[(0,[z134,z1117,z2,z10,z4]),(0,[z12,z0,z1078,z2,z5]),(0,[z0,z176,z286,z14,z5]),(0,[z0,z10,z24,z181,z5]),(0,[z0,z1,z2,z4,z1239])],[],[(0,[z0,z379,z10,z4,z5]),(0,[z12,z0,z83,z103,z5]),(0,[z0,z18,z8,z14,z5])]],
   [[(0,[z12,z155,z213,z2,z5]),(0,[z0,z18,z98,z10,z5]),(0,[z0,z18,z987,z10,z5])],[(0,[z12,z0,z223,z177,z5]),(0,[z12,z8,z2,z5,z373]),(0,[z12,z0,z587,z2,z5]),(0,[z224,z0,z838,z4,z5])],[(0,[z12,z0,z56,z2,z5]),(0,[z327,z0,z8,z2,z5])],[(0,[z0,z18,z8,z216,z10]),(0,[z12,z0,z68,z1,z5]),(0,[z0,z1240,z1,z4,z5])],[(0,[z242,z194,z0,z1,z2]),(0,[z0,z390,z2,z10,z5]),(0,[z1241,z1,z2,z4,z5])],[(0,[z0,z18,z546,z10,z5])],[(0,[z1242,z0,z2,z10,z4]),(0,[z12,z0,z18,z591,z5]),(0,[z0,z18,z8,z401,z5]),(0,[z0,z8,z281,z557,z5]),(0,[z135,z0,z425,z4,z5]),(0,[z0,z425,z462,z4,z5]),(0,[z73,z0,z18,z1,z481])],[(0,[z134,z545,z2,z10,z4]),(0,[z0,z18,z8,z10,z228]),(0,[z0,z1243,z10,z4,z5]),(0,[z12,z0,z223,z602,z5]),(0,[z603,z628,z0,z10,z5])]],
   [[(0,[z0,z286,z19,z10,z5]),(0,[z187,z0,z876,z1,z5]),(0,[z0,z1244,z1,z2,z5]),(0,[z283,z18,z8,z10,z5]),(0,[z0,z18,z8,z180,z5])],[(0,[z0,z18,z522,z10,z5]),(0,[z0,z80,z390,z2,z5]),(0,[z12,z0,z8,z558,z5]),(0,[z12,z0,z8,z426,z5]),(0,[z0,z150,z33,z10,z5]),(0,[z0,z418,z2,z10,z126])],[(0,[z134,z155,z2,z10,z4]),(0,[z0,z1021,z1086,z10,z5]),(0,[z18,z1,z10,z4,z505]),(0,[z187,z0,z27,z8,z5]),(0,[z135,z0,z8,z64,z5]),(0,[z0,z336,z8,z311,z5]),(0,[z187,z0,z470,z4,z5]),(0,[z48,z12,z377,z1,z2])],[(0,[z12,z0,z799,z1,z5]),(0,[z0,z1,z10,z214,z126])],[(0,[z0,z18,z480,z10,z5]),(0,[z17,z112,z132,z1,z4])],[(0,[z0,z286,z10,z226,z5]),(0,[z0,z18,z55,z10,z5]),(0,[z0,z8,z10,z1158,z5]),(0,[z0,z1245,z2,z10,z5])],[(0,[z0,z80,z908,z2,z5]),(0,[z192,z0,z18,z1,z5])],[(0,[z1105,z0,z18,z10,z5]),(0,[z0,z496,z80,z4,z5]),(0,[z0,z18,z8,z424,z5]),(0,[z12,z0,z223,z246,z5]),(0,[z1,z2,z4,z1246,z5])]],
   [[(0,[z0,z639,z286,z10,z5]),(0,[z130,z347,z407,z10,z4]),(0,[z187,z0,z175,z4,z5]),(0,[z51,z12,z0,z18,z5]),(0,[z0,z55,z2,z238,z5])],[(0,[z12,z0,z913,z2,z5]),(0,[z12,z0,z961,z1,z5]),(0,[z0,z1057,z8,z2,z5])],[(0,[z12,z0,z838,z8,z5])],[(0,[z42,z43,z185,z10,z4]),(0,[z1,z2,z10,z234,z505]),(0,[z12,z0,z308,z8,z5]),(0,[z0,z1247,z1,z4,z5]),(0,[z0,z1,z2,z10,z126])],[(0,[z134,z155,z10,z28,z4]),(0,[z12,z0,z8,z35,z5]),(0,[z0,z72,z2,z320,z5]),(0,[z12,z0,z8,z861,z5]),(0,[z0,z188,z10,z204,z5]),(0,[z0,z1,z45,z350,z5])],[],[(0,[z12,z0,z8,z221,z5]),(0,[z12,z130,z0,z18,z301]),(0,[z187,z0,z390,z119,z5]),(0,[z187,z0,z606,z4,z5])],[(0,[z12,z0,z737,z1,z5]),(0,[z0,z209,z713,z10,z5]),(0,[z0,z18,z571,z10,z5]),(0,[z0,z18,z568,z8,z5]),(0,[z12,z0,z18,z149,z5])]],
   [[(0,[z130,z347,z2,z10,z4]),(0,[z12,z0,z571,z2,z5]),(0,[z0,z6,z19,z4,z5]),(0,[z0,z6,z390,z2,z5]),(0,[z0,z1033,z8,z2,z5]),(0,[z0,z2,z59,z238,z5])],[(0,[z0,z18,z713,z10,z5]),(0,[z0,z460,z80,z2,z5])],[(0,[z0,z867,z6,z4,z5]),(0,[z187,z0,z460,z1,z5]),(0,[z0,z18,z1,z118,z5]),(0,[z12,z0,z483,z235,z5]),(0,[z187,z0,z1248,z4,z5]),(0,[z12,z0,z18,z743,z5])],[(0,[z251,z0,z18,z8,z5]),(0,[z12,z0,z71,z8,z5]),(0,[z12,z0,z1,z981,z5])],[(0,[z654,z10,z24,z4,z5]),(0,[z12,z8,z2,z63,z5])],[(0,[z12,z0,z8,z129,z5]),(0,[z12,z0,z209,z1,z5]),(0,[z135,z0,z8,z119,z5]),(0,[z0,z1,z10,z28,z126])],[(0,[z817,z0,z8,z2,z5]),(0,[z273,z0,z18,z8,z5]),(0,[z0,z8,z281,z218,z5]),(0,[z0,z121,z92,z24,z5]),(0,[z86,z556,z18,z1,z5]),(0,[z12,z0,z980,z2,z5])],[(0,[z187,z0,z792,z4,z5]),(0,[z704,z130,z2,z10,z4]),(0,[z12,z0,z2,z394,z5])]],
   [[],[(0,[z533,z0,z18,z1,z5]),(0,[z12,z0,z389,z1,z5]),(0,[z1,z2,z203,z164,z5])],[(0,[z0,z80,z455,z4,z5]),(0,[z0,z18,z321,z537,z5]),(0,[z0,z8,z2,z4,z87]),(0,[z0,z8,z33,z10,z5]),(0,[z130,z347,z10,z28,z4]),(0,[z0,z1,z1249,z4,z5]),(0,[z75,z17,z132,z1,z2])],[(0,[z12,z0,z280,z1,z5]),(0,[z0,z27,z1,z350,z5])],[(0,[z21,z2,z430,z4,z5]),(0,[z0,z1,z1250,z2,z5])],[(0,[z12,z419,z8,z163,z5]),(0,[z0,z18,z1086,z10,z5]),(0,[z242,z12,z1,z2,z195]),(0,[z42,z43,z2,z291,z4]),(0,[z12,z704,z8,z2,z5])],[(0,[z12,z0,z1086,z2,z5]),(0,[z344,z2,z10,z164,z5]),(0,[z12,z0,z8,z513,z5]),(0,[z12,z0,z1,z1137,z5]),(0,[z132,z18,z8,z10,z5]),(0,[z12,z0,z205,z24,z5]),(0,[z12,z18,z1,z5,z174]),(0,[z25,z0,z18,z574,z5])],[(0,[z0,z18,z750,z10,z5]),(0,[z12,z132,z18,z1,z5]),(0,[z12,z0,z18,z302,z5])]],
   [[(0,[z134,z566,z2,z10,z4]),(0,[z12,z0,z292,z1,z5]),(0,[z1056,z12,z0,z1,z2]),(0,[z18,z8,z10,z5,z174])],[(0,[z0,z1,z10,z4,z1251]),(0,[z12,z0,z18,z349,z5])],[(0,[z12,z0,z818,z2,z5]),(0,[z12,z0,z732,z1,z5]),(0,[z102,z0,z262,z1,z5]),(0,[z12,z0,z18,z1,z589])],[(0,[z0,z18,z884,z10,z5]),(0,[z0,z18,z1213,z10,z5]),(0,[z1252,z2,z10,z4,z5]),(0,[z0,z210,z350,z4,z5]),(0,[z12,z0,z507,z2,z5])],[(0,[z12,z0,z1114,z2,z5]),(0,[z12,z0,z884,z2,z5]),(0,[z0,z80,z2,z784,z5]),(0,[z0,z336,z2,z204,z5]),(0,[z0,z237,z662,z4,z5])],[(0,[z12,z0,z8,z128,z5]),(0,[z130,z454,z2,z10,z4]),(0,[z0,z80,z72,z28,z5]),(0,[z361,z0,z8,z2,z74])],[(0,[z130,z347,z18,z10,z4]),(0,[z0,z71,z390,z10,z5]),(0,[z187,z0,z975,z4,z5]),(0,[z0,z18,z109,z10,z5]),(0,[z132,z1,z2,z4,z87])],[(0,[z18,z1,z430,z4,z5]),(0,[z12,z0,z846,z1,z5]),(0,[z12,z0,z243,z1,z5]),(0,[z12,z0,z1,z572,z5]),(0,[z1084,z187,z0,z1,z5]),(0,[z12,z0,z1068,z1,z5])]],
   [[(0,[z0,z6,z226,z4,z5]),(0,[z12,z0,z379,z4,z5]),(0,[z0,z80,z300,z72,z5]),(0,[z12,z0,z8,z889,z5]),(0,[z12,z0,z302,z28,z5])],[(0,[z591,z654,z10,z4,z5]),(0,[z12,z0,z900,z2,z5]),(0,[z0,z846,z8,z10,z5]),(0,[z18,z634,z8,z10,z5]),(0,[z12,z112,z0,z8,z5]),(0,[z187,z0,z27,z24,z5]),(0,[z187,z0,z237,z4,z5]),(0,[z12,z365,z18,z1,z5])],[(0,[z1,z128,z430,z4,z5]),(0,[z1,z129,z430,z4,z5]),(0,[z12,z0,z2,z4,z257]),(0,[z12,z0,z18,z66,z5]),(0,[z0,z18,z955,z10,z5])],[(0,[z773,z163,z10,z4,z5]),(0,[z0,z18,z8,z304,z5]),(0,[z665,z18,z85,z10,z5]),(0,[z260,z0,z8,z2,z5]),(0,[z0,z10,z200,z181,z5])],[(0,[z12,z419,z580,z1,z5]),(0,[z0,z8,z426,z10,z5]),(0,[z251,z0,z18,z200,z5])],[(0,[z42,z69,z2,z10,z4]),(0,[z12,z0,z1,z217,z5]),(0,[z601,z0,z18,z1,z5]),(0,[z12,z29,z0,z8,z30]),(0,[z0,z10,z4,z1253,z5]),(0,[z187,z0,z27,z425,z5]),(0,[z12,z0,z1,z5,z1116]),(0,[z699,z0,z18,z1,z5])],[(0,[z12,z0,z18,z67,z5]),(0,[z0,z867,z286,z10,z5]),(0,[z0,z496,z241,z4,z5]),(0,[z12,z0,z8,z656,z5]),(0,[z187,z0,z27,z84,z5])],[(0,[z1,z2,z10,z164,z228]),(0,[z242,z12,z0,z2,z206]),(0,[z0,z286,z649,z10,z5]),(0,[z12,z377,z8,z2,z5]),(0,[z187,z0,z346,z4,z5])]],
   [[(0,[z0,z18,z1073,z10,z5]),(0,[z0,z910,z8,z10,z5]),(0,[z0,z1092,z8,z10,z5])],[(0,[z0,z18,z1,z821,z5]),(0,[z0,z8,z10,z918,z5]),(0,[z0,z18,z10,z450,z5])],[(0,[z0,z223,z6,z4,z5]),(0,[z0,z18,z8,z10,z851]),(0,[z12,z0,z308,z24,z5]),(0,[z831,z0,z18,z1,z5])],[(0,[z944,z0,z8,z2,z5]),(0,[z42,z12,z43,z2,z4]),(0,[z12,z0,z8,z2,z851])],[(0,[z18,z8,z63,z10,z5])],[(0,[z285,z0,z209,z1,z5]),(0,[z0,z582,z8,z10,z5]),(0,[z0,z10,z4,z1254,z5])],[(0,[z134,z524,z2,z10,z4]),(0,[z0,z1255,z10,z4,z5]),(0,[z0,z8,z180,z28,z5])],[(0,[z1256,z1,z2,z10,z4]),(0,[z0,z496,z390,z10,z5]),(0,[z0,z18,z8,z342,z10]),(0,[z12,z0,z8,z311,z5]),(0,[z12,z0,z18,z210,z5]),(0,[z135,z0,z27,z1,z5]),(0,[z0,z510,z10,z4,z259])]],
   [[(0,[z242,z22,z273,z1,z2]),(0,[z0,z6,z402,z4,z5]),(0,[z18,z8,z10,z5,z373]),(0,[z0,z18,z8,z60,z293]),(0,[z12,z8,z2,z5,z814]),(0,[z46,z12,z0,z1,z89])],[(0,[z0,z71,z80,z4,z5]),(0,[z0,z18,z574,z321,z5]),(0,[z48,z377,z18,z1,z10]),(0,[z0,z1,z10,z4,z259])],[(0,[z12,z134,z155,z2,z4]),(0,[z12,z0,z176,z286,z5]),(0,[z251,z0,z18,z24,z5]),(0,[z12,z0,z18,z61,z5])],[(0,[z601,z0,z176,z4,z5]),(0,[z1062,z0,z18,z8,z5]),(0,[z12,z130,z347,z2,z4]),(0,[z187,z0,z1257,z4,z5]),(0,[z12,z0,z302,z303,z5])],[(0,[z0,z18,z452,z10,z5]),(0,[z242,z0,z18,z8,z10]),(0,[z0,z1258,z72,z2,z5]),(0,[z12,z0,z98,z2,z5]),(0,[z0,z1,z1259,z4,z5]),(0,[z0,z1,z181,z497,z5])],[(0,[z12,z0,z452,z2,z5]),(0,[z1,z447,z10,z164,z5]),(0,[z758,z177,z10,z4,z5]),(0,[z12,z0,z58,z2,z5]),(0,[z12,z0,z8,z28,z5]),(0,[z12,z0,z18,z470,z5]),(0,[z12,z0,z18,z418,z5]),(0,[z0,z18,z1,z238,z5]),(0,[z12,z157,z18,z1,z5])],[(0,[z0,z18,z10,z916,z5]),(0,[z12,z0,z49,z8,z5]),(0,[z0,z330,z10,z181,z5])],[(0,[z0,z6,z649,z4,z5]),(0,[z0,z8,z2,z197,z5]),(0,[z12,z0,z2,z987,z5]),(0,[z0,z8,z2,z10,z126]),(0,[z12,z0,z2,z966,z5]),(0,[z12,z637,z0,z2,z5])]],
   [[(0,[z12,z0,z1092,z1,z5])],[(0,[z134,z0,z286,z2,z10]),(0,[z12,z0,z546,z2,z5]),(0,[z187,z0,z862,z1,z5]),(0,[z242,z22,z68,z1,z10]),(0,[z1,z10,z28,z4,z505]),(0,[z0,z838,z80,z4,z5]),(0,[z112,z0,z1,z4,z87])],[(0,[z285,z0,z8,z2,z5]),(0,[z42,z18,z8,z10,z309]),(0,[z0,z188,z8,z14,z5]),(0,[z12,z283,z18,z1,z5])],[(0,[z12,z0,z976,z1,z5]),(0,[z12,z0,z8,z2,z228])],[(0,[z12,z0,z18,z59,z5])],[(0,[z0,z18,z8,z291,z5]),(0,[z42,z43,z2,z10,z234]),(0,[z0,z72,z2,z236,z5]),(0,[z0,z8,z2,z523,z5]),(0,[z12,z8,z2,z5,z38]),(0,[z0,z1,z426,z238,z5])],[(0,[z224,z0,z280,z4,z5]),(0,[z12,z316,z8,z2,z5]),(0,[z0,z18,z1,z686,z5]),(0,[z12,z559,z18,z1,z5]),(0,[z12,z0,z1260,z1,z5])],[(0,[z12,z0,z18,z208,z5]),(0,[z0,z10,z1261,z4,z5]),(0,[z224,z0,z18,z310,z5]),(0,[z0,z18,z8,z456,z5]),(0,[z0,z27,z1,z662,z5]),(0,[z12,z0,z18,z76,z5])]],
   [[(0,[z12,z0,z18,z1,z5]),(0,[z12,z134,z0,z18,z1]),(0,[z12,z0,z18,z1,z216]),(0,[z224,z0,z72,z2,z5]),(0,[z0,z18,z390,z10,z5]),(0,[z12,z0,z480,z2,z5])],[(0,[z0,z8,z10,z1137,z5]),(0,[z12,z0,z1,z918,z5])],[(0,[z208,z2,z10,z164,z5]),(0,[z12,z0,z769,z1,z5]),(0,[z42,z12,z8,z2,z309]),(0,[z569,z0,z8,z2,z5]),(0,[z12,z0,z8,z429,z5]),(0,[z0,z18,z196,z10,z5]),(0,[z12,z0,z159,z205,z5])],[(0,[z12,z0,z196,z2,z5]),(0,[z992,z326,z18,z1,z5]),(0,[z0,z1,z4,z1262,z5])],[(0,[z1,z2,z10,z1263,z4]),(0,[z12,z0,z18,z907,z5])],[(0,[z12,z0,z205,z5,z115])],[(0,[z12,z0,z1196,z1,z5]),(0,[z0,z223,z286,z10,z5]),(0,[z0,z153,z10,z204,z5]),(0,[z12,z0,z18,z330,z5]),(0,[z48,z194,z377,z1,z2])],[(0,[z524,z2,z10,z4,z5]),(0,[z242,z12,z0,z1,z28]),(0,[z12,z0,z8,z342,z2]),(0,[z12,z0,z159,z28,z5])]],
   [[(0,[z1,z654,z14,z4,z5]),(0,[z0,z8,z2,z1023,z5]),(0,[z12,z0,z8,z303,z5])],[(0,[z0,z18,z10,z5,z333]),(0,[z12,z0,z2,z764,z5]),(0,[z0,z1088,z8,z10,z5]),(0,[z0,z1,z14,z181,z5]),(0,[z0,z2,z10,z115,z126])],[(0,[z0,z940,z8,z10,z561])],[(0,[z242,z1,z2,z10,z164])],[],[(0,[z12,z0,z713,z2,z5]),(0,[z0,z18,z92,z24,z5]),(0,[z0,z425,z1035,z4,z5])],[(0,[z0,z280,z80,z4,z5]),(0,[z51,z187,z0,z27,z5])],[(0,[z0,z474,z8,z10,z5]),(0,[z0,z236,z28,z4,z5]),(0,[z12,z0,z280,z8,z5]),(0,[z377,z18,z8,z10,z5]),(0,[z360,z2,z10,z4,z266]),(0,[z0,z18,z1,z4,z87]),(0,[z251,z0,z1,z181,z5]),(0,[z12,z0,z612,z2,z5])]],
   [[(0,[z0,z8,z10,z5,z1116]),(0,[z12,z0,z8,z121,z5]),(0,[z0,z390,z2,z14,z5]),(0,[z12,z0,z1,z874,z5])],[(0,[z12,z43,z0,z18,z5]),(0,[z12,z0,z2,z204,z5])],[(0,[z12,z0,z1,z2,z950]),(0,[z0,z223,z568,z4,z5]),(0,[z0,z308,z1,z238,z5])],[(0,[z18,z1,z10,z164,z5]),(0,[z0,z18,z10,z5,z563]),(0,[z0,z2,z10,z4,z257]),(0,[z0,z1,z350,z4,z5])],[(0,[z12,z0,z1264,z1,z5])],[(0,[z1,z2,z14,z164,z5]),(0,[z569,z1,z2,z195,z5]),(0,[z0,z236,z406,z4,z5]),(0,[z18,z758,z8,z10,z5]),(0,[z187,z0,z27,z274,z5])],[(0,[z134,z155,z2,z14,z4]),(0,[z12,z0,z8,z185,z5]),(0,[z12,z0,z948,z2,z5]),(0,[z75,z0,z1,z2,z87])],[(0,[z369,z2,z430,z4,z5]),(0,[z12,z0,z68,z1,z228]),(0,[z0,z2,z14,z204,z5])]],
   [[(0,[z42,z43,z35,z10,z4]),(0,[z0,z18,z10,z1191,z5]),(0,[z240,z0,z8,z947,z5]),(0,[z0,z1265,z2,z4,z5])],[(0,[z524,z10,z28,z4,z5]),(0,[z0,z390,z163,z10,z5]),(0,[z0,z176,z678,z286,z5]),(0,[z0,z80,z72,z406,z5]),(0,[z0,z18,z55,z14,z5])],[(0,[z601,z0,z176,z286,z5]),(0,[z0,z176,z568,z4,z5])],[(0,[z327,z0,z18,z1,z5]),(0,[z0,z876,z176,z10,z5]),(0,[z0,z18,z8,z248,z5]),(0,[z12,z347,z8,z2,z5]),(0,[z0,z499,z390,z2,z5]),(0,[z12,z0,z995,z2,z5]),(0,[z12,z0,z308,z302,z5])],[(0,[z0,z176,z10,z1177,z5]),(0,[z0,z18,z606,z10,z5])],[(0,[z0,z728,z8,z10,z5]),(0,[z0,z1257,z350,z4,z5]),(0,[z12,z0,z1,z152,z561]),(0,[z0,z1,z189,z181,z5]),(0,[z0,z1,z28,z238,z5])],[(0,[z392,z48,z12,z1,z2])],[(0,[z12,z0,z1213,z2,z5]),(0,[z0,z401,z379,z4,z5]),(0,[z0,z336,z8,z2,z5]),(0,[z12,z0,z1018,z2,z5]),(0,[z0,z1,z2,z14,z126])]],
   [[(0,[z0,z176,z6,z117,z5]),(0,[z0,z289,z10,z4,z259])],[(0,[z0,z390,z83,z10,z5]),(0,[z245,z704,z2,z10,z4]),(0,[z12,z0,z1,z408,z5])],[(0,[z42,z1266,z2,z10,z4]),(0,[z12,z0,z1,z121,z5]),(0,[z12,z628,z0,z2,z5])],[(0,[z273,z1,z2,z164,z5]),(0,[z0,z80,z122,z4,z5]),(0,[z0,z8,z10,z726,z5]),(0,[z0,z188,z8,z248,z5])],[(0,[z12,z0,z728,z1,z5]),(0,[z1,z202,z10,z164,z5]),(0,[z0,z80,z650,z4,z5]),(0,[z347,z18,z8,z10,z5]),(0,[z130,z347,z2,z14,z4]),(0,[z12,z0,z18,z606,z5])],[(0,[z0,z806,z8,z10,z5]),(0,[z242,z12,z0,z1,z2]),(0,[z0,z71,z80,z72,z5]),(0,[z0,z18,z792,z10,z5]),(0,[z0,z8,z10,z4,z259]),(0,[z0,z10,z28,z4,z257]),(0,[z12,z18,z634,z1,z5])],[(0,[z242,z102,z0,z1,z2])],[(0,[z42,z43,z2,z222,z4]),(0,[z0,z10,z24,z4,z259])]],
   [[(0,[z1075,z0,z8,z2,z5]),(0,[z0,z1,z1267,z4,z5]),(0,[z12,z986,z0,z18,z5]),(0,[z0,z49,z1,z10,z126])],[(0,[z48,z569,z0,z1,z2]),(0,[z0,z1268,z1,z10,z5]),(0,[z601,z0,z390,z2,z5]),(0,[z0,z18,z1162,z10,z5])],[(0,[z1,z2,z10,z4,z505])],[(0,[z704,z18,z8,z10,z5]),(0,[z135,z0,z470,z4,z5]),(0,[z12,z0,z18,z5,z307])],[(0,[z603,z0,z8,z10,z5]),(0,[z12,z0,z18,z5,z37])],[(0,[z285,z0,z713,z2,z5]),(0,[z12,z18,z1,z5,z814])],[(0,[z1,z2,z291,z4,z505]),(0,[z0,z1269,z10,z4,z5]),(0,[z0,z18,z150,z10,z5])],[(0,[z12,z0,z18,z322,z5])]],
   [[(0,[z134,z0,z6,z2,z4]),(0,[z0,z18,z8,z5,z411]),(0,[z0,z18,z1,z670,z5])],[(0,[z42,z1270,z2,z10,z4]),(0,[z0,z18,z8,z189,z5])],[(0,[z12,z0,z68,z8,z5]),(0,[z42,z575,z2,z10,z4]),(0,[z135,z0,z8,z498,z5]),(0,[z194,z0,z18,z8,z5]),(0,[z0,z1247,z27,z1,z5]),(0,[z0,z18,z669,z10,z5]),(0,[z0,z18,z1271,z1,z5]),(0,[z12,z0,z1,z33,z5])],[(0,[z12,z0,z1,z2,z1109]),(0,[z75,z751,z0,z1,z2]),(0,[z12,z0,z68,z344,z5]),(0,[z12,z0,z8,z205,z5]),(0,[z12,z0,z188,z8,z5]),(0,[z0,z1,z180,z181,z5]),(0,[z1,z2,z10,z38,z126])],[(0,[z42,z130,z484,z10,z4]),(0,[z242,z12,z0,z18,z1]),(0,[z392,z12,z8,z2,z5]),(0,[z758,z246,z10,z4,z5])],[(0,[z1,z2,z124,z254,z5]),(0,[z12,z0,z262,z1,z5]),(0,[z42,z43,z10,z28,z4]),(0,[z12,z0,z800,z2,z5]),(0,[z0,z176,z6,z4,z5]),(0,[z0,z18,z8,z114,z5]),(0,[z1272,z1,z10,z4,z5])],[(0,[z12,z0,z1,z1179,z5]),(0,[z0,z496,z80,z72,z5]),(0,[z0,z1273,z10,z4,z5]),(0,[z0,z2,z4,z1274,z5])],[(0,[z12,z0,z1,z329,z5]),(0,[z0,z18,z499,z88,z5]),(0,[z0,z1,z28,z4,z87]),(0,[z135,z0,z606,z4,z5])]],
   [[(0,[z0,z262,z8,z10,z5]),(0,[z12,z0,z235,z415,z5]),(0,[z0,z496,z320,z4,z5]),(0,[z0,z244,z390,z10,z5]),(0,[z0,z61,z10,z181,z5])],[(0,[z12,z155,z18,z156,z5]),(0,[z559,z18,z8,z10,z5]),(0,[z0,z1275,z10,z4,z5]),(0,[z0,z302,z2,z238,z5])],[(0,[z0,z121,z10,z204,z5]),(0,[z12,z18,z1,z5,z38]),(0,[z157,z1,z10,z4,z259]),(0,[z0,z1,z2,z411,z126])],[(0,[z213,z484,z10,z4,z5]),(0,[z0,z18,z933,z10,z5])],[(0,[z12,z0,z344,z2,z5]),(0,[z102,z0,z8,z2,z5]),(0,[z18,z8,z10,z5,z38])],[(0,[z1,z2,z304,z164,z5]),(0,[z0,z18,z578,z10,z5]),(0,[z12,z0,z1,z4,z259]),(0,[z48,z0,z1,z2,z706])],[(0,[z94,z18,z8,z95,z5]),(0,[z2,z10,z24,z164,z5]),(0,[z12,z0,z300,z8,z5]),(0,[z0,z18,z8,z92,z5]),(0,[z12,z0,z18,z32,z5])],[(0,[z12,z0,z68,z206,z5]),(0,[z0,z262,z370,z10,z5]),(0,[z12,z0,z244,z495,z5])]],
   [[(0,[z0,z1276,z10,z4,z5]),(0,[z42,z1054,z2,z10,z4]),(0,[z12,z0,z910,z1,z5]),(0,[z0,z8,z426,z14,z5]),(0,[z0,z10,z204,z311,z5]),(0,[z0,z1,z2,z4,z1277]),(0,[z0,z76,z2,z4,z87])],[(0,[z42,z43,z18,z10,z4]),(0,[z0,z379,z14,z4,z5]),(0,[z0,z122,z396,z4,z5]),(0,[z0,z2,z24,z238,z5]),(0,[z0,z18,z330,z497,z5]),(0,[z0,z1,z2,z238,z5])],[],[(0,[z2,z430,z24,z4,z5]),(0,[z12,z0,z666,z2,z5]),(0,[z1,z185,z10,z4,z505]),(0,[z102,z0,z370,z2,z5]),(0,[z42,z2,z10,z79,z4])],[(0,[z42,z12,z54,z1,z2]),(0,[z0,z496,z6,z4,z5]),(0,[z0,z18,z911,z10,z5]),(0,[z12,z0,z390,z2,z5]),(0,[z12,z8,z2,z5,z298]),(0,[z12,z0,z308,z1,z5]),(0,[z12,z0,z18,z413,z5]),(0,[z0,z159,z2,z10,z126])],[(0,[z187,z0,z425,z4,z5]),(0,[z0,z18,z1,z1023,z5]),(0,[z12,z0,z1,z205,z5]),(0,[z0,z2,z36,z238,z5])],[(0,[z12,z1034,z0,z1,z2]),(0,[z242,z22,z18,z1,z10]),(0,[z42,z2,z10,z4,z57]),(0,[z0,z496,z396,z4,z5]),(0,[z361,z0,z18,z1,z74])],[(0,[z242,z12,z0,z2,z24]),(0,[z12,z0,z18,z41,z5]),(0,[z0,z18,z80,z72,z5]),(0,[z0,z703,z8,z10,z5])]],
   [[(0,[z8,z654,z10,z4,z5]),(0,[z0,z55,z426,z14,z5])],[(0,[z0,z493,z8,z10,z5]),(0,[z12,z0,z18,z206,z5]),(0,[z187,z0,z425,z45,z5])],[(0,[z0,z18,z330,z10,z5]),(0,[z0,z1278,z10,z4,z5]),(0,[z0,z8,z2,z118,z5]),(0,[z0,z18,z336,z8,z5]),(0,[z0,z18,z10,z4,z257])],[(0,[z242,z12,z22,z1,z2]),(0,[z0,z10,z1279,z4,z5]),(0,[z0,z324,z8,z557,z5]),(0,[z0,z18,z901,z10,z5]),(0,[z0,z1,z303,z238,z5]),(0,[z12,z0,z104,z2,z5])],[(0,[z12,z0,z1169,z1,z5]),(0,[z0,z1258,z2,z4,z5]),(0,[z12,z18,z1,z63,z5]),(0,[z12,z0,z159,z5,z15]),(0,[z0,z1,z205,z10,z126])],[(0,[z42,z617,z18,z1,z10]),(0,[z73,z0,z8,z2,z481])],[(0,[z0,z18,z610,z10,z5]),(0,[z12,z1,z654,z4,z5]),(0,[z12,z0,z8,z447,z5])],[(0,[z1,z2,z430,z4,z5]),(0,[z0,z18,z8,z222,z5]),(0,[z0,z2,z1280,z4,z5])]],
   [[(0,[z0,z18,z1,z92,z5]),(0,[z0,z8,z487,z10,z5]),(0,[z0,z8,z629,z10,z5]),(0,[z0,z2,z10,z4,z1281]),(0,[z0,z1282,z350,z4,z5]),(0,[z12,z377,z18,z1,z5])],[(0,[z0,z176,z286,z10,z5]),(0,[z0,z72,z2,z396,z5])],[(0,[z580,z591,z10,z4,z5]),(0,[z1,z35,z10,z4,z505]),(0,[z984,z0,z80,z2,z5]),(0,[z12,z0,z1283,z2,z5]),(0,[z0,z27,z1,z462,z5])],[(0,[z134,z155,z221,z10,z4]),(0,[z2,z10,z4,z5,z1284]),(0,[z0,z653,z6,z4,z5]),(0,[z12,z0,z1,z767,z5]),(0,[z580,z743,z10,z4,z5]),(0,[z12,z0,z58,z28,z5]),(0,[z12,z1065,z0,z1,z5])],[(0,[z944,z0,z18,z1,z5]),(0,[z0,z2,z1285,z4,z5]),(0,[z0,z1286,z2,z4,z5]),(0,[z12,z0,z470,z2,z5])],[(0,[z12,z351,z18,z40,z5]),(0,[z8,z2,z10,z164,z5]),(0,[z0,z425,z350,z4,z5]),(0,[z12,z0,z18,z200,z5])],[(0,[z12,z8,z2,z5,z174]),(0,[z12,z179,z580,z1,z5])],[(0,[z12,z524,z2,z4,z5]),(0,[z12,z0,z927,z2,z5]),(0,[z0,z18,z936,z10,z5]),(0,[z0,z1287,z286,z10,z5]),(0,[z0,z72,z241,z2,z5]),(0,[z1056,z12,z0,z8,z2]),(0,[z12,z0,z1,z1007,z5])]],
   [[(0,[z12,z0,z936,z2,z5])],[(0,[z12,z0,z68,z24,z5]),(0,[z12,z0,z1288,z2,z5]),(0,[z12,z0,z18,z289,z5]),(0,[z0,z2,z4,z307,z87])],[(0,[z0,z18,z370,z10,z5]),(0,[z12,z0,z2,z332,z5]),(0,[z0,z1,z230,z218,z5])],[(0,[z540,z0,z18,z1,z5]),(0,[z0,z390,z127,z10,z5]),(0,[z0,z2,z24,z4,z87]),(0,[z12,z0,z940,z1,z561])],[(0,[z1289,z0,z1,z2,z5]),(0,[z0,z176,z6,z286,z5]),(0,[z0,z18,z678,z8,z5])],[(0,[z524,z484,z10,z4,z5]),(0,[z68,z1,z10,z164,z5]),(0,[z67,z2,z10,z164,z5]),(0,[z12,z0,z1045,z2,z5]),(0,[z0,z1,z10,z15,z126])],[(0,[z134,z155,z484,z10,z4]),(0,[z0,z18,z26,z88,z5]),(0,[z0,z390,z26,z2,z5]),(0,[z12,z0,z2,z5,z333])],[(0,[z0,z8,z947,z249,z5]),(0,[z12,z0,z8,z5,z214]),(0,[z0,z274,z350,z4,z5]),(0,[z187,z0,z792,z27,z5])]],
   [[(0,[z0,z496,z286,z10,z5]),(0,[z12,z0,z18,z845,z5])],[(0,[z12,z0,z493,z1,z5]),(0,[z12,z182,z8,z127,z5]),(0,[z12,z0,z8,z161,z5]),(0,[z12,z0,z749,z2,z5])],[(0,[z12,z0,z806,z1,z5]),(0,[z0,z1029,z8,z10,z5]),(0,[z0,z19,z219,z4,z5])],[(0,[z168,z18,z8,z169,z5]),(0,[z285,z0,z18,z1,z5]),(0,[z12,z0,z18,z24,z5])],[(0,[z0,z1098,z8,z2,z5]),(0,[z8,z2,z430,z4,z5]),(0,[z12,z0,z18,z21,z5]),(0,[z12,z0,z18,z1,z228]),(0,[z12,z0,z1,z1014,z5]),(0,[z0,z2,z1290,z4,z5]),(0,[z601,z0,z18,z8,z5]),(0,[z0,z237,z1035,z4,z5])],[(0,[z0,z18,z1,z1085,z5]),(0,[z86,z556,z8,z2,z5]),(0,[z0,z84,z350,z4,z5]),(0,[z0,z402,z219,z4,z5])],[(0,[z42,z1105,z2,z10,z4]),(0,[z12,z921,z0,z8,z5]),(0,[z224,z0,z18,z518,z5])],[(0,[z12,z0,z18,z425,z5]),(0,[z502,z12,z0,z483,z5]),(0,[z12,z316,z18,z1,z5])]],
   [[],[(0,[z0,z8,z2,z821,z5]),(0,[z0,z2,z1291,z4,z5]),(0,[z12,z0,z792,z2,z5]),(0,[z628,z0,z18,z10,z5]),(0,[z12,z0,z2,z5,z376])],[(0,[z42,z12,z617,z1,z2])],[(0,[z12,z0,z1,z1172,z5]),(0,[z42,z12,z18,z1,z309]),(0,[z569,z0,z18,z1,z5])],[(0,[z12,z0,z582,z1,z5]),(0,[z0,z2,z537,z372,z5]),(0,[z1056,z212,z2,z10,z4]),(0,[z0,z1,z1292,z4,z5])],[(0,[z12,z0,z138,z2,z5]),(0,[z12,z0,z2,z1191,z5]),(0,[z0,z1287,z10,z4,z5]),(0,[z187,z0,z27,z210,z5]),(0,[z0,z1,z1293,z4,z5])],[(0,[z42,z43,z2,z10,z4]),(0,[z0,z1122,z80,z4,z5]),(0,[z0,z496,z236,z4,z5]),(0,[z12,z132,z8,z2,z5]),(0,[z2,z10,z1294,z4,z5]),(0,[z12,z0,z18,z65,z7]),(0,[z12,z0,z18,z47,z5]),(0,[z12,z0,z18,z510,z5]),(0,[z0,z241,z122,z4,z5]),(0,[z194,z0,z1,z2,z126])],[(0,[z0,z653,z286,z10,z5]),(0,[z0,z8,z2,z1295,z5]),(0,[z0,z58,z180,z28,z5]),(0,[z0,z58,z10,z181,z5]),(0,[z0,z1,z11,z238,z5])]]]

def SA : ℕ × List W → Bool := fun c => !inB2 16 512 bkA c

def SB : ℕ × List W → Bool := fun c => !inB2 8 256 bkB c

def parents : List (ℕ × List W) := expandN 1 (level0 8 rows)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem gf : allGoalFree 1 (level0 8 rows) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa0 : chunkB SA 2 ((parents.drop 0).take 10) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa1 : chunkB SA 2 ((parents.drop 10).take 8) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa2 : chunkB SA 2 ((parents.drop 18).take 9) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa3 : chunkB SA 2 ((parents.drop 27).take 6) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa4 : chunkB SA 2 ((parents.drop 33).take 9) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa5 : chunkB SA 2 ((parents.drop 42).take 6) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa6 : chunkB SA 2 ((parents.drop 48).take 7) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa7 : chunkB SA 2 ((parents.drop 55).take 8) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa8 : chunkB SA 2 ((parents.drop 63).take 3) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem paend : ((parents.drop 66)).isEmpty = true := by
  decide +kernel

theorem windowsA : windowsG (chunkB SA 2) parents 0 [10, 8, 9, 6, 9, 6, 7, 8, 3] = true :=
  windowsG_cons pa0 (windowsG_cons pa1 (windowsG_cons pa2 (windowsG_cons pa3 (windowsG_cons pa4 (windowsG_cons pa5 (windowsG_cons pa6 (windowsG_cons pa7 (windowsG_cons pa8 (windowsG_nil paend)))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 629) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 629).take 634) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1263).take 631) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1894).take 622) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb4 : chunkB SB 1 ((bkA.flatten.flatten.drop 2516).take 547) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 3063)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [629, 634, 631, 622, 547] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_cons pb4 (windowsG_nil pbend)))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 4 ((bkB.flatten.drop 0).take 130).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 4 ((bkB.flatten.drop 130).take 126).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 4 bkB.flatten 0 [130, 126] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_nil pcend))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 1) (J := 4) (d := 2) (g1 := 16) (nb1 := 512) (g2 := 8) (nb2 := 256) (by norm_num) gf windowsC windowsB windowsA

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

end PEqualNP.Outside.L_meta_83601

theorem PEqualNP.Outside.L_meta_83601 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3939035328 * 2 ^ 32 + 3938500800) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3939035328 * 2 ^ 32 + 3938500800) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_83601.solve