import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83405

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

abbrev W := BitVec 256

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 128 := ((x >>> 128) ^^^ x).setWidth 128
def cuts (ws : List W) : BitVec 128 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 128) ++ (0 : BitVec 128)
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

def differs (i : Fin 128) (w : W) : Prop :=
  w.getLsbD (128+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 128) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 128+i.val < 256 := by omega
  have hi' : i.val < 256 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 128) :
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
  change (cuts ws)[j] = (BitVec.allOnes 128)[j]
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
  · change reachable av (BitVec.allOnes 256 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 256)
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

private def bit (k : Fin 256) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 256) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 256) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#256)[k.val] = false; simp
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
  Nat.testBit (3936927872 * 2 ^ 32 + 3903373312) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

theorem bound_from_search (inputs : List W) (width : inputs.length = 6)
    (nd : inputs.Nodup) (reject : search 8 inputs = false)
    (sample : ∀ k : Fin 256,
      target (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x) :
    8 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 256) :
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
  [(0x4420ae6f0e1b5be1#64 ++ 0x11082b9bc386d6f8#64 ++ 0xb6f1ffff1e3fffe3#64 ++ 0xadbc7fffc78ffff8#64 : BitVec 256),
   (0x0206611576c5c56c#64 ++ 0x808198455db1715b#64 ++ 0xdf3e611fffc7c7fd#64 ++ 0xf7cf9847fff1f1ff#64 : BitVec 256),
   (0x011b81a2bb68e8b4#64 ++ 0x4046e068aeda3a2d#64 ++ 0xdfff81e3fff8f8fe#64 ++ 0xf7ffe078fffe3e3f#64 : BitVec 256),
   (0xd0bdf603c1bf00d8#64 ++ 0x342f7d80f06fc036#64 ++ 0xfbbffe03e1ff00fc#64 ++ 0xfeefff80f87fc03f#64 : BitVec 256),
   (0x305f5bd801f6b600#64 ++ 0x0c17d6f6007dad80#64 ++ 0xe3fffffc01ffff03#64 ++ 0x38ffffff007fffc0#64 : BitVec 256),
   (0x0feffdfffc000000#64 ++ 0x03fbff7fff000000#64 ++ 0xfc2ffffffe000000#64 ++ 0x3f0bffffff800000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [14, 11]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x00000a4800121200 0x0000029200048480 0xa2f1fffc003fff03 0x28bc7fff000fffc0

def z1 : W := mkw 0x001000000368e8b4 0x4004000000da3a2d 0x03d0000001f8f8fe 0xc0f40000007e3e3f

def z2 : W := mkw 0x011b81a2bb68e8b4 0x4046e068aeda3a2d 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z3 : W := mkw 0x0206611576c5c56c 0x808198455db1715b 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z4 : W := mkw 0x0feffdfffc000000 0x03fbff7fff000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z5 : W := mkw 0x4420ae6f0e1b5be1 0x11082b9bc386d6f8 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z6 : W := mkw 0xd0bdf603c1bf00d8 0x342f7d80f06fc036 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z7 : W := mkw 0x0006411000c48400 0x0001904400312100 0x410e000001c00000 0x1043800000700000

def z8 : W := mkw 0x305f5bd801f6b600 0x0c17d6f6007dad80 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z9 : W := mkw 0x0000200506014160 0x0000080141805058 0x9630611f1e07c7e1 0xa58c1847c781f1f8

def z10 : W := mkw 0x4626ef7f7edfdfed 0x9189bbdfdfb7f7fb 0xffffffffffffffff 0xffffffffffffffff

def z11 : W := mkw 0x0bcf5190f0000000 0x02f3d4643c000000 0x480e0000e0000000 0x1203800038000000

def z12 : W := mkw 0x40000200021b5be1 0x100000800086d6f8 0x02d00000003fffe3 0x80b40000000ffff8

def z13 : W := mkw 0x0204601544850548 0x8081180551214152 0x0000601c00070701 0x000018070001c1c0

def z14 : W := mkw 0x001b01800160a000 0x0006c06000582800 0xc3ff81e001f8f802 0x30ffe078007e3e00

def z15 : W := mkw 0x30445a5800961600 0x0c11169600258580 0x20007e1c00070701 0x08001f870001c1c0

def z16 : W := mkw 0x0019800281280090 0x00066000a04a0024 0xdbbf8003e1f800fc 0xf6efe000f87e003f

def z17 : W := mkw 0x00adf403c0000000 0x002b7d00f0000000 0xf82ffe03e0000000 0x3e0bff80f8000000

def z18 : W := mkw 0x101d520001b60000 0x04075480006d8000 0xe3bffe0001ff0000 0x38efff80007fc000

def z19 : W := mkw 0x3010020001323200 0x0c040080004c8c80 0x00c0000000383802 0x00300000000e0e00

def z20 : W := mkw 0x04208c6a08000000 0x0108231a82000000 0x20019ee000000000 0x080067b800000000

def z21 : W := mkw 0x4420a4270e0949e1 0x11082909c3825278 0x140000031e0000e0 0x85000000c7800038

def z22 : W := mkw 0x204209d80040b600 0x0810827600102d80 0x004001fc0000ff03 0x0010007f00003fc0

def z23 : W := mkw 0x0ffffdffff68e8b4 0x43ffff7fffda3a2d 0xfffffffffff8f8fe 0xfffffffffffe3e3f

def z24 : W := mkw 0x214209f83a40fe24 0x4850827e0e903f89 0x044001fc1e00ff03 0x0110007f07803fc0

def z25 : W := mkw 0x0400086c0e005b21 0x0100021b038016c8 0x044001fc1e00ff03 0x0110007f07803fc0

def z26 : W := mkw 0x0000000000000000 0x0000000000000000 0x8230611c0007c701 0x208c18470001f1c0

def z27 : W := mkw 0x305f539001f6b600 0x0c17d4e4007dad80 0x43de000001ffff03 0x10f78000007fffc0

def z28 : W := mkw 0x011b0180b160a014 0x4046c0602c582805 0xcbff81e0e1f8f81e 0x72ffe078387e3e07

def z29 : W := mkw 0x0420ac6f0c000000 0x01082b1bc3000000 0xb421ffff1e000000 0x2d087fffc7800000

def z30 : W := mkw 0xd0a4760140970048 0x34291d805025c012 0x20007e0000070000 0x08001f800001c000

def z31 : W := mkw 0x0420ac6f0e014160 0x01082b1bc3805058 0xb631ffff1e07c7e1 0xad8c7fffc781f1f8

def z32 : W := mkw 0x011b81a2b960a014 0x4046e068ae582805 0xdd2f81e3ffc0001c 0x774be078fff00007

def z33 : W := mkw 0x4feffffffedfdfed 0x93fbffffffb7f7fb 0xffffffffffffffff 0xffffffffffffffff

def z34 : W := mkw 0xd4bdfe6fcfbf5bf9 0x352f7f9bf3efd6fe 0xffffffffffffffff 0xffffffffffffffff

def z35 : W := mkw 0x325f7bdd45f7b748 0x8c97def7517dedd2 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z36 : W := mkw 0x011b0180b160a014 0x4046c0602c582805 0x490e0000e1c0001c 0x5243800038700007

def z37 : W := mkw 0x04adfc6fcc000000 0x012b7f1bf3000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z38 : W := mkw 0x4422af6f3e5bdbe5 0x1108abdbcf96f6f9 0xffffffffffffffff 0xffffffffffffffff

def z39 : W := mkw 0x010b81a2b8000000 0x0042e068ae000000 0xdc2f81e3fe000000 0x370be078ff800000

def z40 : W := mkw 0x0de99cea88000000 0x037a673aa2000000 0x20019ee000000000 0x080067b800000000

def z41 : W := mkw 0x01008022ba0848b4 0x40402008ae82122d 0x1c000003fe0000fc 0xc7000000ff80003f

def z42 : W := mkw 0xd4bdfe6bc9bf1ad9 0x352f7f9af26fc6b6 0xfbfffee3e1ff38fe 0xfeffffb8f87fce3f

def z43 : W := mkw 0x446fffff0e1b5be1 0x111bffffc386d6f8 0xf6ffffff1e3fffe3 0xbdbfffffc78ffff8

def z44 : W := mkw 0x4feffffffe1b5be1 0x13fbffffff86d6f8 0xfefffffffe3fffe3 0xbfbfffffff8ffff8

def z45 : W := mkw 0x0feffffffc121200 0x03fbffffff048480 0xfefffffffe3fff03 0x3fbfffffff8fffc0

def z46 : W := mkw 0x2feffdfffc40b600 0x0bfbff7fff102d80 0xfc6ffffffe00ff03 0x3f1bffffff803fc0

def z47 : W := mkw 0x0f62adff3c000000 0x03d8ab7fcf000000 0xb421ffff1e000000 0x2d087fffc7800000

def z48 : W := mkw 0x0faba5a7fc000000 0x03eae969ff000000 0xdc2f81e3fe000000 0x370be078ff800000

def z49 : W := mkw 0x004f59d800c48400 0x0013d67600312100 0xe33ffffc01c7c701 0x38cfffff0071f1c0

def z50 : W := mkw 0xd010020003ffc5fc 0xb404008000fff17f 0x0390000001ffc7fd 0xc0e40000007ff1ff

def z51 : W := mkw 0x004f59d800000000 0x0013d67600000000 0xe02ffffc00000000 0x380bffff00000000

def z52 : W := mkw 0x0206611576014160 0x008198455d805058 0xde3e611ffe07c7e1 0xb78f9847ff81f1f8

def z53 : W := mkw 0x20420bd80052b600 0x081082f60014ad80 0xa2f1fffc003fff03 0x28bc7fff000fffc0

def z54 : W := mkw 0x46246e5d44971749 0x91891b975125c5d2 0x20007e1c00070701 0x08001f870001c1c0

def z55 : W := mkw 0x031fc1b2fbececbc 0xc0c7f06cbefb3b2f 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z56 : W := mkw 0x004f5bd800121200 0x0013d6f600048480 0xe2fffffc003fff03 0x38bfffff000fffc0

def z57 : W := mkw 0x30100a4801f6b600 0x0c040292007dad80 0xa3f1fffc01ffff03 0x28fc7fff007fffc0

def z58 : W := mkw 0x0f4f59fc3c000000 0x03d3d67f0f000000 0xe42ffffc1e000000 0x390bffff07800000

def z59 : W := mkw 0xc0a0a403c00900d8 0x30282900f0024036 0x18000003e00000fc 0xc6000000f800003f

def z60 : W := mkw 0x3000020000961600 0x0c00008000258580 0x0000000000070701 0x000000000001c1c0

def z61 : W := mkw 0x0bdf5190f160a014 0x42f7d4643c582805 0x490e0000e1c0001c 0x5243800038700007

def z62 : W := mkw 0x315f5190b1e4a414 0x4c57d4642c792905 0x490e0000e1c0001c 0x5243800038700007

def z63 : W := mkw 0x315fdbfabbfefeb4 0x4c57f6feaeffbfad 0xffffffffffffffff 0xffffffffffffffff

def z64 : W := mkw 0x101dd20281be0090 0x04077480a06f8024 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z65 : W := mkw 0x4420ae6f0e1b5be1 0x11082b9bc386d6f8 0x34c19ee31e3838e2 0x8d3067b8c78e0e38

def z66 : W := mkw 0x4024e603409f00c8 0x10093980d027c032 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z67 : W := mkw 0x011b8182b168a094 0x4046e060ac5a2825 0xdbbf8003e1f800fc 0xf6efe000f87e003f

def z68 : W := mkw 0x0006411032c4c424 0x000190440cb13109 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z69 : W := mkw 0x0004600140850048 0x0001180050214012 0xdb3e6003e1c700fc 0xf6cf9800f871c03f

def z70 : W := mkw 0xd1bff7a3fbffe8fc 0x746ffde8fefffa3f 0xffffffe3fffff8fe 0xfffffff8fffffe3f

def z71 : W := mkw 0x0fe9bceffc000000 0x03fa6f3bff000000 0x3c019ee3fe000000 0x0f0067b8ff800000

def z72 : W := mkw 0x00002a4d06135360 0x00000a934184d4d8 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z73 : W := mkw 0x7479beef0f3b7be1 0x1d1e6fbbc3cedef8 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z74 : W := mkw 0x347fffff0df6b600 0x0d1fffffc37dad80 0xf7ffffff1fffff03 0x3dffffffc7ffffc0

def z75 : W := mkw 0x0ffffdfffd280090 0x03ffff7fff4a0024 0xffbffffffff800fc 0xffeffffffffe003f

def z76 : W := mkw 0x0ffffdfffd282890 0x43ffff7fff4a0a24 0xfceffffffe383802 0x3f3bffffff8e0e00

def z77 : W := mkw 0x0200001404000500 0x8080000501000140 0x0000001c00000701 0x00000007000001c0

def z78 : W := mkw 0x0ee47c5d44000000 0x03b91f1751000000 0x20007e1c00000000 0x08001f8700000000

def z79 : W := mkw 0x020221057641c16c 0x808088415d90705b 0xdf3e0103ffc0c0fc 0xf7cf8040fff0303f

def z80 : W := mkw 0x44202e4d04131341 0x11080b934104c4d0 0x20007e1c00070701 0x08001f870001c1c0

def z81 : W := mkw 0x325f7bdd77f7f76c 0x8c97def75dfdfddb 0xffffffffffffffff 0xffffffffffffffff

def z82 : W := mkw 0x0f4209fc3c000000 0x03d0827f0f000000 0x040001fc1e000000 0x0100007f07800000

def z83 : W := mkw 0x325f719577e5e56c 0x8c97dc655df9795b 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z84 : W := mkw 0x4624ee7f4e9f5fe9 0x91893b9fd3a7d7fa 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z85 : W := mkw 0x315f5bd8b1f6b614 0x4c57d6f62c7dad85 0xebfffffce1ffff1f 0x7affffff387fffc7

def z86 : W := mkw 0x315f5bf83bf6fe24 0x4c57d6fe0efdbf89 0xe7fffffc1fffff03 0x39ffffff07ffffc0

def z87 : W := mkw 0x0000000002c5c56c 0x8000000000b1715b 0x0310000001c7c7fd 0xc0c400000071f1ff

def z88 : W := mkw 0x02aff517f4000000 0x00abfd45fd000000 0xfc2fff1ffe000000 0x3f0bffc7ff800000

def z89 : W := mkw 0xd2bff717f7ffc5fc 0xb4affdc5fdfff17f 0xffbfff1fffffc7fd 0xffefffc7fffff1ff

def z90 : W := mkw 0x7fffffffffffffe1 0x1ffffffffffffff8 0xffffffffffffffe3 0xbffffffffffffff8

def z91 : W := mkw 0xc1a0a423fa0948fc 0x70682908fe82523f 0x1c000003fe0000fc 0xc7000000ff80003f

def z92 : W := mkw 0x0fa0a427fc000000 0x03e82909ff000000 0x1c000003fe000000 0x07000000ff800000

def z93 : W := mkw 0x3010020001f6b600 0x0c040080007dad80 0x03d0000001ffff03 0x00f40000007fffc0

def z94 : W := mkw 0x0206611170c5844c 0x808198445c316113 0xdb3e6003e1c700fc 0xf6cf9800f871c03f

def z95 : W := mkw 0x909d5000c1a40018 0x2427540030690006 0x490e0000e1c0001c 0x5243800038700007

def z96 : W := mkw 0x0006411000c48400 0x0001904400312100 0xc33e611c01c7c701 0x30cf98470071f1c0

def z97 : W := mkw 0x4000020002dfdfed 0x9000008000b7f7fb 0x03d0000001ffffff 0xc0f40000007fffff

def z98 : W := mkw 0x204649d800c4b600 0x0811927600312d80 0xc37e61fc01c7ff03 0x30df987f0071ffc0

def z99 : W := mkw 0x305f519001e4a400 0x0c17d46400792900 0x410e000001c00000 0x1043800000700000

def z100 : W := mkw 0x204f59d80040b600 0x0813d67600102d80 0xe06ffffc0000ff03 0x381bffff00003fc0

def z101 : W := mkw 0x747fffff0fffffe1 0x1d1fffffc3fffff8 0xf7ffffff1fffffe3 0xbdffffffc7fffff8

def z102 : W := mkw 0x4020a603001b00c0 0x10082980c006c030 0xb2b1fe03003f00e0 0xacac7f80c00fc038

def z103 : W := mkw 0x052badefbc000000 0x014aeb7bef000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z104 : W := mkw 0x4520a427be0949f5 0x51482909ef82527d 0x1c000003fe0000fc 0xc7000000ff80003f

def z105 : W := mkw 0x335ffbfffffffffc 0xccd7feffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z106 : W := mkw 0x010b81a2ba40c024 0x0042e068ae903009 0xdf3f81e3ffc0c0fc 0xf7cfe078fff0303f

def z107 : W := mkw 0x0feffdfffec5c56c 0x83fbff7fffb1715b 0xff3fffffffc7c7fd 0xffcffffffff1f1ff

def z108 : W := mkw 0x3ffffffffdf6b600 0x0fffffffff7dad80 0xffffffffffffff03 0x3fffffffffffffc0

def z109 : W := mkw 0x0420ac6f0e005b21 0x01082b1bc38016c8 0xb461ffff1e00ff03 0x2d187fffc7803fc0

def z110 : W := mkw 0x0000000032004024 0x000000000c801009 0x1c000003fe0000fc 0xc7000000ff80003f

def z111 : W := mkw 0xd2bdf607f7bf41fc 0xb4af7d81fdefd07f 0xffbffe03ffff00fc 0xffefff80ffffc03f

def z112 : W := mkw 0x305f59d801e4a400 0x0c17d67600792900 0xe12ffffc01c00000 0x384bffff00700000

def z113 : W := mkw 0x4020ae4b001b12c0 0x10082b92c006c4b0 0xb2f1ffff003fffe3 0xacbc7fffc00ffff8

def z114 : W := mkw 0x000201003240c024 0x000080400c903009 0xdf3e0103ffc0c0fc 0xf7cf8040fff0303f

def z115 : W := mkw 0x45398eea893a3a91 0x514e63baa24e8ea4 0x20c19ee000383802 0x083067b8000e0e00

def z116 : W := mkw 0xd0b99602813a0090 0x342e6580a04e8024 0x20819e0000380000 0x08206780000e0000

def z117 : W := mkw 0xd4a47e4d44971349 0x35291f935125c4d2 0x20007e1c00070701 0x08001f870001c1c0

def z118 : W := mkw 0x031f6195f7e5e57c 0xc0c7d8657df9795f 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z119 : W := mkw 0x0006611140c58448 0x0001984450316112 0xdb3e611fe1c7c7fd 0xf6cf9847f871f1ff

def z120 : W := mkw 0x0100802288080890 0x40402008a2020224 0x0000000000000000 0x0000000000000000

def z121 : W := mkw 0x04202c4d04000000 0x01080b1341000000 0x20007e1c00000000 0x08001f8700000000

def z122 : W := mkw 0x0ffffdfffd60a000 0x03ffff7fff582800 0xfffffffffff8f802 0x3ffffffffffe3e00

def z123 : W := mkw 0x0fa6e537fc000000 0x03e9b94dff000000 0xdc2e611ffe000000 0x370b9847ff800000

def z124 : W := mkw 0xd0bdf607c7bf41f8 0x342f7d81f1efd07e 0xffbfff1fffffc7fd 0xffefffc7fffff1ff

def z125 : W := mkw 0x30591ac801323200 0x0c1646b2004c8c80 0xa2f1fffc003fff03 0x28bc7fff000fffc0

def z126 : W := mkw 0xdffffffffd3a0090 0x37ffffffff4e8024 0xfcaffffffe380000 0x3f2bffffff8e0000

def z127 : W := mkw 0xd0ffffdbc1bf00d8 0x343ffff6f06fc036 0xfbbfffffe1ff00fc 0xfeeffffff87fc03f

def z128 : W := mkw 0x0eef7ddd44000000 0x03bbdf7751000000 0xe02ffffc00000000 0x380bffff00000000

def z129 : W := mkw 0x0006610172c5c06c 0x000198405cb1701b 0xdf3e6103ffc7c0fc 0xf7cf9840fff1f03f

def z130 : W := mkw 0x00064b5800d69600 0x000192d60035a580 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z131 : W := mkw 0x0000020000120000 0x0000008000048000 0xa2b1fe00003f0000 0x28ac7f80000fc000

def z132 : W := mkw 0x000221053641c164 0x000088414d907059 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z133 : W := mkw 0x453bafefbf7bfbf5 0x514eebfbefdefefd 0xffffffffffffffff 0xffffffffffffffff

def z134 : W := mkw 0x4039a603813b00d0 0x100e6980e04ec034 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z135 : W := mkw 0x00000a4800121200 0x0000029200048480 0x20c19ee000383802 0x083067b8000e0e00

def z136 : W := mkw 0x30520bd801f6b600 0x0c1482f6007dad80 0x03d001fc01ffff03 0x00f4007f007fffc0

def z137 : W := mkw 0x224669dd76c5f76c 0x88919a775db17ddb 0xdf7e61ffffc7ffff 0xf7df987ffff1ffff

def z138 : W := mkw 0x0206411476c4c52c 0x808190451db1314b 0x4d0e011cffc0c71d 0x534380473ff031c7

def z139 : W := mkw 0x0ee67d5d74000000 0x03b99f575d000000 0xfc2e7f1ffe000000 0x3f0b9fc7ff800000

def z140 : W := mkw 0x0fe4fc7ffc000000 0x03f93f1fff000000 0x3c007e1ffe000000 0x0f001f87ff800000

def z141 : W := mkw 0x020201143640c524 0x808080450d903149 0x0400011c1e00c701 0x01000047078031c0

def z142 : W := mkw 0x0004400000840000 0x0001100000210000 0xc33e600001c70000 0x30cf98000071c000

def z143 : W := mkw 0x0206411070c4840c 0x808190441c312103 0x490e0000e1c0001c 0x5243800038700007

def z144 : W := mkw 0x3eff7fdd45f6b600 0x0fbfdff7517dad80 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z145 : W := mkw 0x0206e1377ecdcdec 0x8081b84ddfb3737b 0xdfffe1ffffffffff 0xf7fff87fffffffff

def z146 : W := mkw 0x4feffdfffe0949e1 0x13fbff7fff825278 0xfc2ffffffe0000e0 0xbf0bffffff800038

def z147 : W := mkw 0x011980a289282890 0x40466028a24a0a24 0x00c180e000383802 0x00306038000e0e00

def z148 : W := mkw 0x44208e6a081a1a81 0x1108239a820686a0 0x20c19ee000383802 0x083067b8000e0e00

def z149 : W := mkw 0x0f4209fc3e40e824 0x43d0827f0f903a09 0x044001fc1e00f802 0x0110007f07803e00

def z150 : W := mkw 0xd0b9960281bf00d8 0x342e6580a06fc036 0x23919e0001ff00fc 0xc8e46780007fc03f

def z151 : W := mkw 0xd0bdf603c3bf5bf9 0x342f7d80f0efd6fe 0xfbfffe03e1ffffff 0xfeffff80f87fffff

def z152 : W := mkw 0x3ffffdfffde4a400 0x0fffff7fff792900 0xfd2fffffffc00000 0x3f4bfffffff00000

def z153 : W := mkw 0xd0bd760141b70048 0x342f5d80506dc012 0xe3bffe0001ff0000 0x38efff80007fc000

def z154 : W := mkw 0x40000000020949e1 0x1000000000825278 0x00000000000000e0 0x8000000000000038

def z155 : W := mkw 0x0fa6e537fec5c56c 0x83e9b94dffb1715b 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z156 : W := mkw 0x4fa0a427fe0949e1 0x13e82909ff825278 0x1c000003fe0000e0 0x87000000ff800038

def z157 : W := mkw 0x00008a6a0a1a5aa0 0x0000229a828696a8 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z158 : W := mkw 0x0fe67dfd7c000000 0x03f99f7f5f000000 0x24007ffc1e000000 0x09001fff07800000

def z159 : W := mkw 0x0400086c0c000000 0x0100021b03000000 0x040001fc1e000000 0x0100007f07800000

def z160 : W := mkw 0x0feffdfffcc48400 0x03fbff7fff312100 0xff3fffffffc7c701 0x3fcffffffff1f1c0

def z161 : W := mkw 0x0de9bcef8c000000 0x037a6f3be3000000 0xb421ffff1e000000 0x2d087fffc7800000

def z162 : W := mkw 0x0000802208000000 0x0000200882000000 0x942181e31e000000 0x25086078c7800000

def z163 : W := mkw 0x000000000240e824 0x4000000000903a09 0x004000000000f802 0x0010000000003e00

def z164 : W := mkw 0x001b0bc80172b200 0x0006c2f2005cac80 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z165 : W := mkw 0x020221157641c56c 0x808088455d90715b 0x1c00011ffe00c7fd 0xc7000047ff8031ff

def z166 : W := mkw 0x305f59d801e4b600 0x0c17d67600792d80 0x414e01fc01c0ff03 0x1053807f00703fc0

def z167 : W := mkw 0x0004600140850048 0x0001180050214012 0x0000600000070000 0x000018000001c000

def z168 : W := mkw 0x00bdf403c1280090 0x002f7d00f04a0024 0xfbbffe03e1f800fc 0xfeefff80f87e003f

def z169 : W := mkw 0x000080220a0848a0 0x0000200882821228 0x96f181e31e38f8e2 0xa5bc6078c78e3e38

def z170 : W := mkw 0x0f4209fc3e40c524 0x83d0827f0f903149 0x040001fc1e00c701 0x0100007f078031c0

def z171 : W := mkw 0x011b81a2bbededfc 0xc046e068aefb7b7f 0xdfff81e3ffffffff 0xf7ffe078ffffffff

def z172 : W := mkw 0xd010020001bf00d8 0x34040080006fc036 0x0390000001ff00fc 0xc0e40000007fc03f

def z173 : W := mkw 0xd0bdf403c1ad00d8 0x342f7d00f06b4036 0x590e0003e1c000fc 0xd6438000f870003f

def z174 : W := mkw 0xdfffffffffffe8fc 0x77fffffffffffa3f 0xfffffffffffff8fe 0xfffffffffffffe3f

def z175 : W := mkw 0x0000200506c5c56c 0x8000080141b1715b 0x9730611f1fc7c7fd 0xe5cc1847c7f1f1ff

def z176 : W := mkw 0x050209ec3e40fb25 0x4140827b0f903ec9 0x044001fc1e00ff03 0x0110007f07803fc0

def z177 : W := mkw 0x3ffffffffd323200 0x0fffffffff4c8c80 0xfceffffffe383802 0x3f3bffffff8e0e00

def z178 : W := mkw 0x0000000000850548 0x8000000000214152 0x0000000000070701 0x000000000001c1c0

def z179 : W := mkw 0xf0fdfe5bc1bf16d8 0x3c3f7f96f06fc5b6 0xfbbffe1fe1ff07fd 0xfeefff87f87fc1ff

def z180 : W := mkw 0x0feffdfffc850048 0x03fbff7fff214012 0xff3fffffffc700fc 0xffcffffffff1c03f

def z181 : W := mkw 0x0feff5b7fc000000 0x03fbfd6dff000000 0x5c0e0003fe000000 0x17038000ff800000

def z182 : W := mkw 0x0206611574000000 0x008198455d000000 0xdc2e611ffe000000 0x370b9847ff800000

def z183 : W := mkw 0x3010020003f7f76c 0x8c04008000fdfddb 0x03d0000001ffffff 0xc0f40000007fffff

def z184 : W := mkw 0x020661157601416c 0x808198455d80505b 0xdc2e611ffe0000fc 0xf70b9847ff80003f

def z185 : W := mkw 0xd216631577ffc5fc 0xb48598c55dfff17f 0xdfbe611fffffc7fd 0xf7ef9847fffff1ff

def z186 : W := mkw 0xdffffffffdbf00d8 0x37ffffffff6fc036 0xffbfffffffff00fc 0xffefffffffffc03f

def z187 : W := mkw 0x0200200574000000 0x008008015d000000 0x1c000003fe000000 0x07000000ff800000

def z188 : W := mkw 0x4de99eea881a1a81 0x137a67baa20686a0 0x20c19ee000383802 0x083067b8000e0e00

def z189 : W := mkw 0xc0a0240140010048 0x3028090050004012 0x0000000000000000 0x0000000000000000

def z190 : W := mkw 0xd010020003ffe8fc 0x7404008000fffa3f 0x03d0000001fff8fe 0xc0f40000007ffe3f

def z191 : W := mkw 0x020201143640c524 0x808080450d903149 0xdf3e011fffc0c7fd 0xf7cf8047fff031ff

def z192 : W := mkw 0x0000020000121200 0x0000008000048480 0x02d00000003fff03 0x00b40000000fffc0

def z193 : W := mkw 0xd2bff717f5bf00d8 0x34affdc5fd6fc036 0xffbfff1fffff00fc 0xffefffc7ffffc03f

def z194 : W := mkw 0x40000200001b00c0 0x100000800006c030 0x02900000003f00e0 0x80a40000000fc038

def z195 : W := mkw 0x0004600142c5c56c 0x8001180050b1715b 0xdb3e6003e1c7c7fd 0xf6cf9800f871f1ff

def z196 : W := mkw 0x011b0180b368e8b4 0x4046c0602cda3a2d 0x4bde0000e1f8f8fe 0xd2f78000387e3e3f

def z197 : W := mkw 0x011b81a2b9280090 0x0046e068ae4a0024 0xdfbf81e3fff800fc 0xf7efe078fffe003f

def z198 : W := mkw 0xf010020001ffb6d8 0x3c040080007fedb6 0x03d0000001ffffff 0xc0f40000007fffff

def z199 : W := mkw 0xd2bdf617c5bf05d8 0xb4af7d85f16fc176 0xfbbffe1fe1ff07fd 0xfeefff87f87fc1ff

def z200 : W := mkw 0x0400084c04001301 0x01000213010004c0 0x0000001c00000701 0x00000007000001c0

def z201 : W := mkw 0x929f5110f1e4841c 0xa4a7d4443c792107 0x490e0000e1c0001c 0x5243800038700007

def z202 : W := mkw 0x305f5bd801f6b600 0x0c17d6f6007dad80 0x610e7e1c01c70701 0x18439f870071c1c0

def z203 : W := mkw 0xd0bdf623cbbf48f8 0x342f7d88f2efd23e 0xffffffe3fffff8fe 0xfffffff8fffffe3f

def z204 : W := mkw 0x0000000002014160 0x0000000000805058 0x021000000007c7e1 0x808400000001f1f8

def z205 : W := mkw 0x0202011436c5c56c 0x808080450db1715b 0x0710011c1fc7c7fd 0xc1c4004707f1f1ff

def z206 : W := mkw 0xcfa0a427fc0900d8 0x33e82909ff024036 0x1c000003fe0000fc 0xc7000000ff80003f

def z207 : W := mkw 0xf05f5bd801ffb6d8 0x3c17d6f6007fedb6 0xe3fffffc01ffffff 0xf8ffffff007fffff

def z208 : W := mkw 0x0206411070c4840c 0x808190441c312103 0xcb3e611ce1c7c71d 0x72cf98473871f1c7

def z209 : W := mkw 0x0204401040840408 0x8081100410210102 0x0000000000000000 0x0000000000000000

def z210 : W := mkw 0x305f5bd803fefeb4 0x4c17d6f600ffbfad 0xe3fffffc01ffffff 0xf8ffffff007fffff

def z211 : W := mkw 0x305f519001e4a400 0x0c17d46400792900 0xc3ff81e001f8f802 0x30ffe078007e3e00

def z212 : W := mkw 0x00a0a403c0000000 0x00282900f0000000 0x18000003e0000000 0x06000000f8000000

def z213 : W := mkw 0xd3bff7b7ffffedfc 0xf4effdedfffffb7f 0xffffffffffffffff 0xffffffffffffffff

def z214 : W := mkw 0x30465b5800d69600 0x0c1196d60035a580 0xe33e7f1c01c7c701 0x38cf9fc70071f1c0

def z215 : W := mkw 0xd1bdf623fbbf48fc 0x746f7d88feefd23f 0xffbffe03ffff00fc 0xffefff80ffffc03f

def z216 : W := mkw 0x0006611506c5c560 0x0001984541b17158 0xd73e611f1fc7c7e1 0xb5cf9847c7f1f1f8

def z217 : W := mkw 0xc4a0ae6fce1b5bf9 0x31282b9bf386d6fe 0xbef1fffffe3fffff 0xefbc7fffff8fffff

def z218 : W := mkw 0xd0a4760140970048 0x34291d805025c012 0xfb3e7e03e1c700fc 0xfecf9f80f871c03f

def z219 : W := mkw 0x0626ed7f7c000000 0x0189bb5fdf000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z220 : W := mkw 0x40208602001a0080 0x1008218080068020 0x20819e0000380000 0x08206780000e0000

def z221 : W := mkw 0x0deb9deab8000000 0x037ae77aae000000 0xfc2f9fe3fe000000 0x3f0be7f8ff800000

def z222 : W := mkw 0x00adf403c0850048 0x002b7d00f0214012 0xfb3ffe03e1c700fc 0xfecfff80f871c03f

def z223 : W := mkw 0xd0bdf603c13a0090 0x342f7d80f04e8024 0xf8affe03e0380000 0x3e2bff80f80e0000

def z224 : W := mkw 0xd0b9b603c13b00d8 0x342e6d80f04ec036 0x38819e03e03800fc 0xce206780f80e003f

def z225 : W := mkw 0xcfeffdfffc0900d8 0x33fbff7fff024036 0xfc2ffffffe0000fc 0xff0bffffff80003f

def z226 : W := mkw 0xd0bff703f3ffc0fc 0x342ffdc0fcfff03f 0xffbfff03ffffc0fc 0xffefffc0fffff03f

def z227 : W := mkw 0x453ba5a7bf69e9f5 0x514ee969efda7a7d 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z228 : W := mkw 0x001b01803360e024 0x0006c0600cd83809 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z229 : W := mkw 0x046ffdff0c000000 0x011bff7fc3000000 0xf42fffff1e000000 0x3d0bffffc7800000

def z230 : W := mkw 0xd0b4760141bf00d8 0x342d1d80506fc036 0x23907e0001ff00fc 0xc8e41f80007fc03f

def z231 : W := mkw 0x4430ae6f0f7bfbf5 0x510c2b9bc3defefd 0xb7f1ffff1fffffff 0xedfc7fffc7ffffff

def z232 : W := mkw 0xd4bdfe4fc5bf13d9 0x352f7f93f16fc4f6 0xfbbffe1fe1ff07fd 0xfeefff87f87fc1ff

def z233 : W := mkw 0x0d4008e808000000 0x0350023a02000000 0x000000e000000000 0x0000003800000000

def z234 : W := mkw 0x010b81a2ba40e824 0x4042e068ae903a09 0xdc6f81e3fe00f802 0x371be078ff803e00

def z235 : W := mkw 0xf0ffffdbc1ffb6d8 0x3c3ffff6f07fedb6 0xfbffffffe1ffffff 0xfefffffff87fffff

def z236 : W := mkw 0x011b81a28968a890 0x4046e068a25a2a24 0xc3ff81e001f8f802 0x30ffe078007e3e00

def z237 : W := mkw 0x020020057601416c 0x808008015d80505b 0x1c000003fe0000fc 0xc7000000ff80003f

def z238 : W := mkw 0xc0adf403c00900d8 0x302b7d00f0024036 0xf82ffe03e00000fc 0xfe0bff80f800003f

def z239 : W := mkw 0x0b42019030000000 0x02d080640c000000 0x0000000000000000 0x0000000000000000

def z240 : W := mkw 0x4feffffffc1b00c0 0x13fbffffff06c030 0xfebffffffe3f00e0 0xbfafffffff8fc038

def z241 : W := mkw 0x000080220a0848a0 0x0000200882821228 0x140000031e0000e0 0x85000000c7800038

def z242 : W := mkw 0xd4bdf627cfbf49f9 0x352f7d89f3efd27e 0xffbffe03ffff00fc 0xffefff80ffffc03f

def z243 : W := mkw 0xd0b99602813a0090 0x342e6580a04e8024 0xfbbf9e03e1f800fc 0xfeefe780f87e003f

def z244 : W := mkw 0x40100200037bfbf5 0x5004008000defefd 0x03d0000001ffffff 0xc0f40000007fffff

def z245 : W := mkw 0x010201a03a40e824 0x404080680e903a09 0x044001e01e00f802 0x0110007807803e00

def z246 : W := mkw 0x111fd3a2bbfee8b4 0x4447f4e8aeffba2d 0xffffffe3fffff8fe 0xfffffff8fffffe3f

def z247 : W := mkw 0x40adf603c01b00c0 0x102b7d80f006c030 0xfabffe03e03f00e0 0xbeafff80f80fc038

def z248 : W := mkw 0x325f519071e4a40c 0x8c97d4641c792903 0x490e0000e1c0001c 0x5243800038700007

def z249 : W := mkw 0x3bdf5190f1e4a400 0x0ef7d4643c792900 0x490e0000e1c00000 0x1243800038700000

def z250 : W := mkw 0x0019008001202000 0x0006402000480800 0x00c180e000383802 0x00306038000e0e00

def z251 : W := mkw 0x90bdf403c1a40018 0x242f7d00f0690006 0xf92ffe03e1c0001c 0x7e4bff80f8700007

def z252 : W := mkw 0x31599aea893a3a90 0x4c5666baa24e8ea4 0x20c19ee000383802 0x083067b8000e0e00

def z253 : W := mkw 0x0f0000243c000000 0x03c000090f000000 0x040000001e000000 0x0100000007800000

def z254 : W := mkw 0x0feffdfffe40e824 0x43fbff7fff903a09 0xfc6ffffffe00f802 0x3f1bffffff803e00

def z255 : W := mkw 0x4620ae6f7e1b5bed 0x91882b9bdf86d6fb 0xbef1fffffe3fffff 0xefbc7fffff8fffff

def z256 : W := mkw 0x4622af7f3e5bdfe5 0x9188abdfcf96f7f9 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z257 : W := mkw 0x4ee4fe7f4e1b5be1 0x13b93f9fd386d6f8 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z258 : W := mkw 0x30591ac801323200 0x0c1646b2004c8c80 0x20c19ee000383802 0x083067b8000e0e00

def z259 : W := mkw 0x4420a4270e0949e1 0x11082909c3825278 0x9630611f1e07c7e1 0xa58c1847c781f1f8

def z260 : W := mkw 0x705f5bd803ffffe1 0x1c17d6f600fffff8 0xe3fffffc01ffffe3 0xb8ffffff007ffff8

def z261 : W := mkw 0x0fa0ac6ffc000000 0x03e82b1bff000000 0xbc21fffffe000000 0x2f087fffff800000

def z262 : W := mkw 0xd0a0160000120000 0x3428058000048000 0x20001e0000000000 0x0800078000000000

def z263 : W := mkw 0x0000200504010140 0x0000080141004050 0x0000601c00070701 0x000018070001c1c0

def z264 : W := mkw 0x0feffdfffc850548 0x83fbff7fff214152 0xfc2ffffffe070701 0x3f0bffffff81c1c0

def z265 : W := mkw 0x7010020003ffffe1 0x1c04008000fffff8 0x03d0000001ffffe3 0x80f40000007ffff8

def z266 : W := mkw 0xd0a4f603c09f00d8 0x34293d80f027c036 0x38007e03e00700fc 0xce001f80f801c03f

def z267 : W := mkw 0x3ffffffffff7f76c 0x8ffffffffffdfddb 0xffffffffffffffff 0xffffffffffffffff

def z268 : W := mkw 0x0300a027fe0949fc 0xc0c02809ff82527f 0x1c000003fe0000fc 0xc7000000ff80003f

def z269 : W := mkw 0xc0b9a403c12900d8 0x302e6900f04a4036 0xdbbf8003e1f800fc 0xf6efe000f87e003f

def z270 : W := mkw 0x4626ef7f7e1b5be1 0x1189bbdfdf86d6f8 0xfefffffffe3fffe3 0xbfbfffffff8ffff8

def z271 : W := mkw 0x4020a607061b41e0 0x10082981c186d078 0xb6b1ff1f1e3fc7e1 0xadac7fc7c78ff1f8

def z272 : W := mkw 0x0feffdfffe40c524 0x83fbff7fff903149 0xfc2ffffffe00c701 0x3f0bffffff8031c0

def z273 : W := mkw 0xd4bdfe6fcdbf00d8 0x352f7f9bf36fc036 0xffbfffffffff00fc 0xffefffffffffc03f

def z274 : W := mkw 0x345f5bfc0ff6ff21 0x0d17d6ff03fdbfc8 0xe7fffffc1fffff03 0x39ffffff07ffffc0

def z275 : W := mkw 0x00a4740140000000 0x00291d0050000000 0x20007e0000000000 0x08001f8000000000

def z276 : W := mkw 0xd014620141bf00d8 0x34051880506fc036 0xdbbe6003e1ff00fc 0xf6ef9800f87fc03f

def z277 : W := mkw 0xd1bdf6a3c9bf28d8 0x746f7da8f26fca36 0xfbfffee3e1ff38fe 0xfeffffb8f87fce3f

def z278 : W := mkw 0x0206411072c4c42c 0x808190441cb1310b 0xdf3e0103ffc0c0fc 0xf7cf8040fff0303f

def z279 : W := mkw 0xdfeffffffc970048 0x37fbffffff25c012 0xfc2ffffffe070000 0x3f0bffffff81c000

def z280 : W := mkw 0x0000084800001200 0x0000021200000480 0x004001fc0000ff03 0x0010007f00003fc0

def z281 : W := mkw 0x543dfe6f0fbf5be1 0x150f7f9bc3efd6f8 0xf7ffffff1fffffe3 0xbdffffffc7fffff8

def z282 : W := mkw 0x9ffffdfffda40018 0x27ffff7fff690006 0xfd2fffffffc0001c 0x7f4bfffffff00007

def z283 : W := mkw 0x2040085800001600 0x0810021600000580 0x0000001c00000701 0x00000007000001c0

def z284 : W := mkw 0xd030a60301bf00d8 0x340c2980c06fc036 0xb3b1fe0301ff00fc 0xecec7f80c07fc03f

def z285 : W := mkw 0x0206411070000000 0x008190441c000000 0x480e0000e0000000 0x1203800038000000

def z286 : W := mkw 0x305f5bd803f7f76c 0x8c17d6f600fdfddb 0xe3fffffc01ffffff 0xf8ffffff007fffff

def z287 : W := mkw 0x011b81a2b9282890 0x4046e068ae4a0a24 0xdcef81e3fe383802 0x373be078ff8e0e00

def z288 : W := mkw 0x311b83a2bbfefeb4 0x4c46e0e8aeffbfad 0xdfff81e3ffffffff 0xf7ffe078ffffffff

def z289 : W := mkw 0x053badefbf68e8b4 0x414eeb7befda3a2d 0xfffffffffff8f8fe 0xfffffffffffe3e3f

def z290 : W := mkw 0x3010020003fefeb4 0x4c04008000ffbfad 0x03d0000001ffffff 0xc0f40000007fffff

def z291 : W := mkw 0x4206631576dfdfed 0x908198c55db7f7fb 0xdffe611fffffffff 0xf7ff9847ffffffff

def z292 : W := mkw 0xd11b83a2bbffe8fc 0x7446e0e8aefffa3f 0xdfff81e3fffff8fe 0xf7ffe078fffffe3f

def z293 : W := mkw 0x3010000001e4a400 0x0c04000000792900 0x0100000001c00000 0x0040000000700000

def z294 : W := mkw 0x001080220b68e8b4 0x4004200882da3a2d 0x97f181e31ff8f8fe 0xe5fc6078c7fe3e3f

def z295 : W := mkw 0x010281a2ba48e8b4 0x4040a068ae923a2d 0x1c4001e3fe00f8fe 0xc7100078ff803e3f

def z296 : W := mkw 0x01aff5a3f8000000 0x006bfd68fe000000 0xfc2fffe3fe000000 0x3f0bfff8ff800000

def z297 : W := mkw 0x024f79dd74000000 0x0093de775d000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z298 : W := mkw 0xd0b0a603c1bf00d8 0x342c2980f06fc036 0x1b900003e1ff00fc 0xc6e40000f87fc03f

def z299 : W := mkw 0x0fadf427fc000000 0x03eb7d09ff000000 0xfc2ffe03fe000000 0x3f0bff80ff800000

def z300 : W := mkw 0x0010000003ededfc 0xc004000000fb7b7f 0x03d0000001ffffff 0xc0f40000007fffff

def z301 : W := mkw 0x0feffdfffe0848a0 0x03fbff7fff821228 0xfefffffffe38f8e2 0xbfbfffffff8e3e38

def z302 : W := mkw 0xd000020000970048 0x340000800025c012 0x0000000000070000 0x000000000001c000

def z303 : W := mkw 0xd01d520001bf00d8 0x34075480006fc036 0xe3bffe0001ff00fc 0xf8efff80007fc03f

def z304 : W := mkw 0x020661157640c524 0x808198455d903149 0xdc2e611ffe00c701 0x370b9847ff8031c0

def z305 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z306 : W := mkw 0x224209dc3640f724 0x889082770d903dc9 0x044001fc1e00ff03 0x0110007f07803fc0

def z307 : W := mkw 0x0fbba5a7ff68e8b4 0x43eee969ffda3a2d 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z308 : W := mkw 0xc4a0a427ce0949f9 0x31282909f382527e 0x1c000003fe0000fc 0xc7000000ff80003f

def z309 : W := mkw 0x4020a6230a1b48e0 0x10082988c286d238 0xb6f1ffe31e3ff8e2 0xadbc7ff8c78ffe38

def z310 : W := mkw 0x4feffffffc1a1a81 0x13fbffffff0686a0 0xfceffffffe383802 0x3f3bffffff8e0e00

def z311 : W := mkw 0x0feb9dfebc000000 0x03fae77faf000000 0x24019ffc1e000000 0x090067ff07800000

def z312 : W := mkw 0x031f4190f1e4a41c 0xc0c7d0643c792907 0x490e0000e1c0001c 0x5243800038700007

def z313 : W := mkw 0x305f7bdd07f7f760 0x0c17def741fdfdd8 0xf7ffffff1fffffe3 0xbdffffffc7fffff8

def z314 : W := mkw 0x0004600546854168 0x0001180151a1505a 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z315 : W := mkw 0xc0a4e403c08d00d8 0x30293900f0234036 0xdb3e6003e1c700fc 0xf6cf9800f871c03f

def z316 : W := mkw 0x011b81a2b968a894 0x4046e068ae5a2a25 0x49cf80e0e1f8381e 0x5273e038387e0e07

def z317 : W := mkw 0x325f5bd871f6b60c 0x8c97d6f61c7dad83 0xebfffffce1ffff1f 0x7affffff387fffc7

def z318 : W := mkw 0x000d500000000000 0x0003540000000000 0xe02ffe0000000000 0x380bff8000000000

def z319 : W := mkw 0x0000084800000000 0x0000021200000000 0xa021fffc00000000 0x28087fff00000000

def z320 : W := mkw 0xd1bff7a3f9bf00d8 0x346ffde8fe6fc036 0xffbfffe3ffff00fc 0xffeffff8ffffc03f

def z321 : W := mkw 0x0000800280080090 0x00002000a0020024 0x18000003e00000fc 0xc6000000f800003f

def z322 : W := mkw 0x0206611576c5c56c 0x808198455db1715b 0x0400611c1e07c701 0x010018470781f1c0

def z323 : W := mkw 0xd0100200013a0090 0x34040080004e8024 0x0080000000380000 0x00200000000e0000

def z324 : W := mkw 0x0206611576c5c56c 0x808198455db1715b 0x5d0e0003ffc000fc 0xd7438000fff0003f

def z325 : W := mkw 0x02aff517f6c5c56c 0x80abfd45fdb1715b 0xff3fff1fffc7c7fd 0xffcfffc7fff1f1ff

def z326 : W := mkw 0x014fd9fab8000000 0x0053f67eae000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z327 : W := mkw 0x0206611544c58548 0x8081984551316152 0xc33e611c01c7c701 0x30cf98470071f1c0

def z328 : W := mkw 0x0200200576c5c56c 0x808008015db1715b 0x1f100003ffc7c7fd 0xc7c40000fff1f1ff

def z329 : W := mkw 0xfffffffffdffb6d8 0x3fffffffff7fedb6 0xffffffffffffffff 0xffffffffffffffff

def z330 : W := mkw 0x01008022b8000000 0x00402008ae000000 0x1c000003fe000000 0x07000000ff800000

def z331 : W := mkw 0x0ac4501040000000 0x02b1140410000000 0x0000000000000000 0x0000000000000000

def z332 : W := mkw 0x305b1bd80172b600 0x0c16c6f6005cad80 0x20c19ffc0038ff03 0x083067ff000e3fc0

def z333 : W := mkw 0x011980a289282890 0x40466028a24a0a24 0xdbff80e3e1f838fe 0xf6ffe038f87e0e3f

def z334 : W := mkw 0x010281a23a48e8a4 0x4040a0688e923a29 0x96f181e31e38f8e2 0xa5bc6078c78e3e38

def z335 : W := mkw 0x0000200504000000 0x0000080141000000 0x9420611f1e000000 0x25081847c7800000

def z336 : W := mkw 0xd09d5200c1bf00d8 0x34275480306fc036 0x4b9e0000e1ff00fc 0xd2e78000387fc03f

def z337 : W := mkw 0x4420ae6f0c1b1bc1 0x11082b9bc306c6f0 0x20c1fefc003f3f03 0x08307fbf000fcfc0

def z338 : W := mkw 0x4520ae6fbe1b5bf5 0x51482b9bef86d6fd 0xbef1fffffe3fffff 0xefbc7fffff8fffff

def z339 : W := mkw 0x0000000000000000 0x0000000000000000 0x82f181e00038f802 0x20bc6078000e3e00

def z340 : W := mkw 0xd0bdd60281be0090 0x342f7580a06f8024 0xe3bffe0001ff0000 0x38efff80007fc000

def z341 : W := mkw 0x2f4209fc3c40b600 0x0bd0827f0f102d80 0x044001fc1e00ff03 0x0110007f07803fc0

def z342 : W := mkw 0xc0000000000900d8 0x3000000000024036 0x00000000000000fc 0xc00000000000003f

def z343 : W := mkw 0x010980a288000000 0x00426028a2000000 0x000180e000000000 0x0000603800000000

def z344 : W := mkw 0x325f5bdc37f6f724 0x8c97d6f70dfdbdc9 0xe7fffffc1fffff03 0x39ffffff07ffffc0

def z345 : W := mkw 0x0206611574850048 0x008198455d214012 0xdf3e611fffc700fc 0xf7cf9847fff1c03f

def z346 : W := mkw 0x040000240e004921 0x0100000903801248 0x040000001e000000 0x0100000007800000

def z347 : W := mkw 0x215b89fabb68feb4 0x4856e27eaeda3fad 0xdfff81fffff8ffff 0xf7ffe07ffffe3fff

def z348 : W := mkw 0x020460057685416c 0x808118015da1505b 0xdf3e6003ffc700fc 0xf7cf9800fff1c03f

def z349 : W := mkw 0x0206411436c4c524 0x808190450db13149 0xc73e611c1fc7c701 0x31cf984707f1f1c0

def z350 : W := mkw 0x30401a4800121200 0x0c10069200048480 0x20001e0000000000 0x0800078000000000

def z351 : W := mkw 0x01198022bb2848b4 0x40466008aeca122d 0xdfbf8003fff800fc 0xf7efe000fffe003f

def z352 : W := mkw 0x0002010000408000 0x0000804000102000 0xc33e010001c0c000 0x30cf804000703000

def z353 : W := mkw 0x3feffffffc961600 0x0ffbffffff258580 0xfc2ffffffe070701 0x3f0bffffff81c1c0

def z354 : W := mkw 0x030661b57ec5ed6c 0xc0c1986d5fb17b5b 0xdf7e61ffffc7ffff 0xf7df987ffff1ffff

def z355 : W := mkw 0xd430ae6f0fbf5bf9 0x350c2b9bc3efd6fe 0xb7f1ffff1fffffff 0xedfc7fffc7ffffff

def z356 : W := mkw 0x74799eea093a3a81 0x1d1e67ba824e8ea0 0x20c19ee000383802 0x083067b8000e0e00

def z357 : W := mkw 0x1004520000960000 0x0401148000258000 0x20007e0000070000 0x08001f800001c000

def z358 : W := mkw 0x9010000001a40018 0x2404000000690006 0x0100000001c0001c 0x4040000000700007

def z359 : W := mkw 0x001b81a20b68e8a0 0x0006e06882da3a28 0xd7ff81e31ff8f8e2 0xb5ffe078c7fe3e38

def z360 : W := mkw 0x0df99cea89282890 0x437e673aa24a0a24 0x20c19ee000383802 0x083067b8000e0e00

def z361 : W := mkw 0x001000000160a000 0x0004000000582800 0x03d0000001f8f802 0x00f40000007e3e00

def z362 : W := mkw 0x0000800200080080 0x0000200080020020 0x92b18003003800e0 0xa4ac6000c00e0038

def z363 : W := mkw 0x101d720141b70048 0x04075c80506dc012 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z364 : W := mkw 0x44adfe6fce1b5be1 0x112b7f9bf386d6f8 0xfefffffffe3fffe3 0xbfbfffffff8ffff8

def z365 : W := mkw 0x443bafef0f7bfbe1 0x110eebfbc3defef8 0xf7ffffff1fffffe3 0xbdffffffc7fffff8

def z366 : W := mkw 0x30445a5800961600 0x0c11169600258580 0xa2f1fffc003fff03 0x28bc7fff000fffc0

def z367 : W := mkw 0xc0a0a603c01b00d8 0x30282980f006c036 0xbab1fe03e03f00fc 0xeeac7f80f80fc03f

def z368 : W := mkw 0x747fdffa09febe81 0x1d1ff7fe827fafa0 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z369 : W := mkw 0x020221153641c564 0x808088454d907159 0x9630611f1e07c7e1 0xa58c1847c781f1f8

def z370 : W := mkw 0x4fffffffff7bfbf5 0x53ffffffffdefefd 0xffffffffffffffff 0xffffffffffffffff

def z371 : W := mkw 0x0ee67d5d76c5c56c 0x83b99f575db1715b 0xff3e7f1fffc7c7fd 0xffcf9fc7fff1f1ff

def z372 : W := mkw 0x0dedfcebc8000000 0x037b7f3af2000000 0xf82ffee3e0000000 0x3e0bffb8f8000000

def z373 : W := mkw 0x10bdf603c1b60000 0x042f7d80f06d8000 0xfbbffe03e1ff0000 0x3eefff80f87fc000

def z374 : W := mkw 0x04000a6c0e125b21 0x0100029b038496c8 0xa6f1fffc1e3fff03 0x29bc7fff078fffc0

def z375 : W := mkw 0xc0a0840280080090 0x30282100a0020024 0x0000000000000000 0x0000000000000000

def z376 : W := mkw 0xf0fdfecbc1bf32d8 0x3c3f7fb2f06fccb6 0xfbfffee3e1ff38fe 0xfeffffb8f87fce3f

def z377 : W := mkw 0xd6bfff7fffffdffd 0xb5afffdffffff7ff 0xffffffffffffffff 0xffffffffffffffff

def z378 : W := mkw 0x0beff593f0000000 0x02fbfd64fc000000 0xf82ffe03e0000000 0x3e0bff80f8000000

def z379 : W := mkw 0x44208e6a0a1a5aa1 0x1108239a828696a8 0xb6f19fe31e38f8e2 0xadbc67f8c78e3e38

def z380 : W := mkw 0x44000a6c0e1b5be1 0x1100029b0386d6f8 0x06d001fc1e3fffe3 0x81b4007f078ffff8

def z381 : W := mkw 0x305fdbfa0bfefea0 0x0c17f6fe82ffbfa8 0xf7ffffff1fffffe3 0xbdffffffc7fffff8

def z382 : W := mkw 0x004f519000000000 0x0013d46400000000 0x400e000000000000 0x1003800000000000

def z383 : W := mkw 0xd4b99e6a893a1a91 0x352e679aa24e86a4 0x20c19ee000383802 0x083067b8000e0e00

def z384 : W := mkw 0x0606697d7ec5df6d 0x81819a5f5fb177db 0xdf7e61ffffc7ffff 0xf7df987ffff1ffff

def z385 : W := mkw 0x0006411000000000 0x0001904400000000 0xc02e611c00000000 0x300b984700000000

def z386 : W := mkw 0x4420842208080881 0x1108210882020220 0x0000000000000000 0x0000000000000000

def z387 : W := mkw 0xf0fff793c1ffa4d8 0x3c3ffde4f07fe936 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z388 : W := mkw 0x301b038001f6b600 0x0c06c0e0007dad80 0xc3ff81e001ffff03 0x30ffe078007fffc0

def z389 : W := mkw 0xd019820281bf00d8 0x34066080a06fc036 0xdbbf8003e1ff00fc 0xf6efe000f87fc03f

def z390 : W := mkw 0x031fe1b7ffededfc 0xc0c7f86dfffb7b7f 0xdfffe1ffffffffff 0xf7fff87fffffffff

def z391 : W := mkw 0x0bcfd1b2f8000000 0x02f3f46cbe000000 0xdc2f81e3fe000000 0x370be078ff800000

def z392 : W := mkw 0x020460157685456c 0x808118055da1515b 0x1c00601ffe0707fd 0xc7001807ff81c1ff

def z393 : W := mkw 0x4020260100130040 0x100809804004c010 0x20007e0000070000 0x08001f800001c000

def z394 : W := mkw 0x0fa0a427fe0848b4 0x43e82909ff82122d 0x1c000003fe0000fc 0xc7000000ff80003f

def z395 : W := mkw 0x0204601544850548 0x8081180551214152 0xdb3e601fe1c707fd 0xf6cf9807f871c1ff

def z396 : W := mkw 0xd0bdf603c3ffc5fc 0xb42f7d80f0fff17f 0xfbbffe03e1ffc7fd 0xfeefff80f87ff1ff

def z397 : W := mkw 0x0420ae6f0c121200 0x01082b9bc3048480 0xb6f1ffff1e3fff03 0x2dbc7fffc78fffc0

def z398 : W := mkw 0x909d5200c1b60018 0x24275480306d8006 0xebbffe00e1ff001c 0x7aefff80387fc007

def z399 : W := mkw 0x001b81828168a090 0x0006e060a05a2824 0xdbff81e3e1f8f8fe 0xf6ffe078f87e3e3f

def z400 : W := mkw 0x0feffdfffe0848b4 0x43fbff7fff82122d 0xfc2ffffffe0000fc 0xff0bffffff80003f

def z401 : W := mkw 0x3bdf5bd8f1f6b600 0x0ef7d6f63c7dad80 0xebfffffce1ffff03 0x3affffff387fffc0

def z402 : W := mkw 0x0fa0a427fe01416c 0x83e82909ff80505b 0x1c000003fe0000fc 0xc7000000ff80003f

def z403 : W := mkw 0x0420a4270c000000 0x01082909c3000000 0x140000031e000000 0x05000000c7800000

def z404 : W := mkw 0x010201803040a004 0x404080600c102801 0x0000000000000000 0x0000000000000000

def z405 : W := mkw 0x011b81a2b960a000 0x0046e068ae582800 0xdfff81e3fff8f802 0x37ffe078fffe3e00

def z406 : W := mkw 0x0020a40300000000 0x00082900c0000000 0xb021fe0300000000 0x2c087f80c0000000

def z407 : W := mkw 0x4000020000131341 0x100000800004c4d0 0x0000000000070701 0x000000000001c1c0

def z408 : W := mkw 0x7464fe7f0e9f5fe1 0x1d193f9fc3a7d7f8 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z409 : W := mkw 0xf0ffdfda81feb690 0x3c3ff7f6a07fada4 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z410 : W := mkw 0x0f4209fc3e005b21 0x03d0827f0f8016c8 0x044001fc1e00ff03 0x0110007f07803fc0

def z411 : W := mkw 0x707fffdb01ffb6c0 0x1c1ffff6c07fedb0 0xf3ffffff01ffffe3 0xbcffffffc07ffff8

def z412 : W := mkw 0x919fd1a2fbece8bc 0x6467f468befb3a2f 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z413 : W := mkw 0x000b018000000000 0x0002c06000000000 0xc02f81e000000000 0x300be07800000000

def z414 : W := mkw 0x4420a4270e0949e1 0x11082909c3825278 0x96f181e31e38f8e2 0xa5bc6078c78e3e38

def z415 : W := mkw 0x4420ae6f0c1a1a81 0x11082b9bc30686a0 0xb4e1ffff1e383802 0x2d387fffc78e0e00

def z416 : W := mkw 0x1ffffffffdb60000 0x07ffffffff6d8000 0xffbfffffffff0000 0x3fefffffffffc000

def z417 : W := mkw 0xb0df5bd8c1f6b618 0x2c37d6f6307dad86 0xebfffffce1ffff1f 0x7affffff387fffc7

def z418 : W := mkw 0x0ee4fc7f4c000000 0x03b93f1fd3000000 0xb421ffff1e000000 0x2d087fffc7800000

def z419 : W := mkw 0x44208e6e0e1a5ba1 0x1108239b838696e8 0x24c19ffc1e38ff03 0x093067ff078e3fc0

def z420 : W := mkw 0x001b8102b368c0b4 0x0006e040acda302d 0xdfbf8103fff8c0fc 0xf7efe040fffe303f

def z421 : W := mkw 0x0206411072c5c56c 0x808190441cb1715b 0x4b1e0000e1c7c7fd 0xd2c780003871f1ff

def z422 : W := mkw 0x4420a6270e1b49e1 0x11082989c386d278 0xb6b1fe031e3f00e0 0xadac7f80c78fc038

def z423 : W := mkw 0x44202e6d0e135b61 0x11080b9b4384d6d8 0x24407ffc1e07ff03 0x09101fff0781ffc0

def z424 : W := mkw 0x4420ae4f041b13c1 0x11082b93c106c4f0 0xb2b1fe1f003f07e1 0xacac7f87c00fc1f8

def z425 : W := mkw 0x0dfb9deabb68e8b4 0x437ee77aaeda3a2d 0xffff9fe3fff8f8fe 0xffffe7f8fffe3e3f

def z426 : W := mkw 0x010201a03a40e824 0x404080680e903a09 0xdf7e01e3ffc0f8fe 0xf7df8078fff03e3f

def z427 : W := mkw 0x30591ac801f6b600 0x0c1646b2007dad80 0x23d19ee001ffff03 0x08f467b8007fffc0

def z428 : W := mkw 0x0feffdfffe40c024 0x03fbff7fff903009 0xff3fffffffc0c0fc 0xffcffffffff0303f

def z429 : W := mkw 0x305d5ad801b63600 0x0c1756b6006d8d80 0x20c1fefc003f3f03 0x08307fbf000fcfc0

def z430 : W := mkw 0x0009800280000000 0x00026000a0000000 0xd82f8003e0000000 0x360be000f8000000

def z431 : W := mkw 0x011980a28b2868b0 0x40466028a2ca1a2c 0x96f181e31e38f8e2 0xa5bc6078c78e3e38

def z432 : W := mkw 0x80800000c0000018 0x2020000030000006 0x08000000e000001c 0x4200000038000007

def z433 : W := mkw 0x001b01800160a000 0x0006c06000582800 0x410e000001c00000 0x1043800000700000

def z434 : W := mkw 0x305f7bd941f7b648 0x0c17def6507ded92 0xfbffffffe1ffffff 0xfefffffff87fffff

def z435 : W := mkw 0xd0bdfe4bc1bf12d8 0x342f7f92f06fc4b6 0xfbffffffe1ffffff 0xfefffffff87fffff

def z436 : W := mkw 0x101d5a4801b61200 0x04075692006d8480 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z437 : W := mkw 0x00000000020848a0 0x0000000000821228 0x02d000000038f8e2 0x80b40000000e3e38

def z438 : W := mkw 0x0feffdfffcc4840c 0x83fbff7fff312103 0xfd2fffffffc0001c 0x7f4bfffffff00007

def z439 : W := mkw 0x767fffff7fffffed 0x9d9fffffdffffffb 0xffffffffffffffff 0xffffffffffffffff

def z440 : W := mkw 0x0bcf7195f4000000 0x02f3dc657d000000 0xdc2e611ffe000000 0x370b9847ff800000

def z441 : W := mkw 0x105f5bd801b60000 0x0417d6f6006d8000 0xe3bffffc01ff0000 0x38efffff007fc000

def z442 : W := mkw 0xb0df5190c1e4a418 0x2c37d46430792906 0x490e0000e1c0001c 0x5243800038700007

def z443 : W := mkw 0xd0a4f603409f00c8 0x34293d80d027c032 0xb2b1fe03003f00e0 0xacac7f80c00fc038

def z444 : W := mkw 0x204008c800003200 0x0810023200000c80 0x004000e000003802 0x0010003800000e00

def z445 : W := mkw 0xd2bff713f1ff84dc 0xb4affdc4fc7fe137 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z446 : W := mkw 0xc2a0a407f60941fc 0xb0a82901fd82507f 0x1c000003fe0000fc 0xc7000000ff80003f

def z447 : W := mkw 0x411b83a2bb7bfbf5 0x5046e0e8aedefefd 0xdfff81e3ffffffff 0xf7ffe078ffffffff

def z448 : W := mkw 0x0000000000000000 0x0000000000000000 0xdb3e0003e1c000fc 0xf6cf8000f870003f

def z449 : W := mkw 0x010000a008002800 0x4040002802000a00 0x004000e000003802 0x0010003800000e00

def z450 : W := mkw 0x32467b5d76d7d76c 0x8c919ed75db5f5db 0xff3e7f1fffc7c7fd 0xffcf9fc7fff1f1ff

def z451 : W := mkw 0x32447a5d44971748 0x8c911e975125c5d2 0x20007e1c00070701 0x08001f870001c1c0

def z452 : W := mkw 0x453b8feabb7afab5 0x514ee3faaedebead 0xffff9fe3fff8f8fe 0xffffe7f8fffe3e3f

def z453 : W := mkw 0x0bcf5190f0c4840c 0x82f3d4643c312103 0x490e0000e1c0001c 0x5243800038700007

def z454 : W := mkw 0xd0bff713c1ff84d8 0x342ffdc4f07fe136 0xfbbfff1fe1ffc7fd 0xfeefffc7f87ff1ff

def z455 : W := mkw 0x001980228b2848b0 0x00066008a2ca122c 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z456 : W := mkw 0x44200e4800121201 0x1108039200048480 0x20001e0000000000 0x0800078000000000

def z457 : W := mkw 0x00000000020848b4 0x400000000082122d 0x00000000000000fc 0xc00000000000003f

def z458 : W := mkw 0x021f619577e5e56c 0x8087d8655df9795b 0xdfffe1ffffffffff 0xf7fff87fffffffff

def z459 : W := mkw 0x000000000201416c 0x800000000080505b 0x00000000000000fc 0xc00000000000003f

def z460 : W := mkw 0x0bcf7195f6c5c56c 0x82f3dc657db1715b 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z461 : W := mkw 0xc2a6e517f6cdc5fc 0xb0a9b945fdb3717f 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z462 : W := mkw 0x4226e71776dfc5ec 0x9089b9c5ddb7f17b 0xffbfff1fffffc7fd 0xffefffc7fffff1ff

def z463 : W := mkw 0x101f531001f68400 0x0407d4c4007da100 0xe3bfff1c01ffc701 0x38efffc7007ff1c0

def z464 : W := mkw 0xf0f99eca813a3290 0x3c3e67b2a04e8ca4 0x20c19ee000383802 0x083067b8000e0e00

def z465 : W := mkw 0x305fdbda81feb690 0x0c17f6f6a07fada4 0xfbffffffe1ffffff 0xfefffffff87fffff

def z466 : W := mkw 0x011980a28b68e8b4 0x40466028a2da3a2d 0x03d180e001f8f8fe 0xc0f46038007e3e3f

def z467 : W := mkw 0x0da0842288000000 0x03682108a2000000 0x0000000000000000 0x0000000000000000

def z468 : W := mkw 0x0206611574c48400 0x008198455d312100 0xdf3e611fffc7c701 0x37cf9847fff1f1c0

def z469 : W := mkw 0x200000000040b600 0x0800000000102d80 0x004000000000ff03 0x0010000000003fc0

def z470 : W := mkw 0x46266f5d76d7d76d 0x91899bd75db5f5db 0xff3e7f1fffc7c7fd 0xffcf9fc7fff1f1ff

def z471 : W := mkw 0x452bafefbe1b5be1 0x114aebfbef86d6f8 0xfefffffffe3fffe3 0xbfbfffffff8ffff8

def z472 : W := mkw 0xddfdfeebc9bf00d8 0x377f7fbaf26fc036 0xfbbffee3e1ff00fc 0xfeefffb8f87fc03f

def z473 : W := mkw 0x4420ae6b081b1ac1 0x11082b9ac206c6b0 0xb2f1fee3003f38e2 0xacbc7fb8c00fce38

def z474 : W := mkw 0x4ee47e5d44131341 0x13b91f975104c4d0 0x20007e1c00070701 0x08001f870001c1c0

def z475 : W := mkw 0x204201900040a400 0x0810806400102900 0x0000000000000000 0x0000000000000000

def z476 : W := mkw 0x44208e6a0a1b5be1 0x1108239a8286d6f8 0x22d19ee0003fffe3 0x88b467b8000ffff8

def z477 : W := mkw 0x020000007000000c 0x808000001c000003 0x08000000e000001c 0x4200000038000007

def z478 : W := mkw 0x00000a4800121200 0x0000029200048480 0x20007e1c00070701 0x08001f870001c1c0

def z479 : W := mkw 0x0e40085c04000000 0x0390021701000000 0x0000001c00000000 0x0000000700000000

def z480 : W := mkw 0x0626ed7f7ec5c56c 0x8189bb5fdfb1715b 0xff3fffffffc7c7fd 0xffcffffffff1f1ff

def z481 : W := mkw 0x0ee47c5d44850548 0x83b91f1751214152 0x20007e1c00070701 0x08001f870001c1c0

def z482 : W := mkw 0x020020057601416c 0x808008015d80505b 0x9e30611ffe07c7fd 0xe78c1847ff81f1ff

def z483 : W := mkw 0x011ba1a7bf69e9f4 0x4046e869efda7a7d 0xdfffe1ffffffffff 0xf7fff87fffffffff

def z484 : W := mkw 0x4feffffffc131341 0x13fbffffff04c4d0 0xfc2ffffffe070701 0x3f0bffffff81c1c0

def z485 : W := mkw 0xd0b9b603813b00d0 0x342e6d80e04ec034 0xb2b1fe03003f00e0 0xacac7f80c00fc038

def z486 : W := mkw 0x121f731577f7c56c 0x8487dcc55dfdf15b 0xffbfff1fffffc7fd 0xffefffc7fffff1ff

def z487 : W := mkw 0xd0bd7601c1b70058 0x342f5d80706dc016 0x690e7e00e1c7001c 0x5a439f803871c007

def z488 : W := mkw 0x0000000000c48400 0x0000000000312100 0x0310000001c7c701 0x00c400000071f1c0

def z489 : W := mkw 0x011b0180b360e034 0x4046c0602cd8380d 0xdf3e0103ffc0c0fc 0xf7cf8040fff0303f

def z490 : W := mkw 0xf4ffffffcffffff9 0x3d3ffffff3fffffe 0xffffffffffffffff 0xffffffffffffffff

def z491 : W := mkw 0x325f7bdd75f6b600 0x0c97def75d7dad80 0xffffffffffffff03 0x3fffffffffffffc0

def z492 : W := mkw 0x9bdf5190f1a40018 0x26f7d4643c690006 0x490e0000e1c0001c 0x5243800038700007

def z493 : W := mkw 0x010201a038000000 0x004080680e000000 0x040001e01e000000 0x0100007807800000

def z494 : W := mkw 0x400082220a1b5be1 0x100020888286d6f8 0x96f181e31e3fffe3 0xa5bc6078c78ffff8

def z495 : W := mkw 0x010b81a2ba0848a0 0x0042e068ae821228 0xdeff81e3fe38f8e2 0xb7bfe078ff8e3e38

def z496 : W := mkw 0xdfffffffffbf5bf9 0x37ffffffffefd6fe 0xffffffffffffffff 0xffffffffffffffff

def z497 : W := mkw 0x4420240504010141 0x1108090141004050 0x0000000000000000 0x0000000000000000

def z498 : W := mkw 0x6462afff0e5bffe1 0x1918abffc396fff8 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z499 : W := mkw 0x30545a5801f6b600 0x0c151696007dad80 0x23d07e1c01ffff03 0x08f41f87007fffc0

def z500 : W := mkw 0x031b81b6bf68edb4 0xc0c6e06dafda3b6d 0xdfff81fffff8ffff 0xf7ffe07ffffe3fff

def z501 : W := mkw 0x3ee47e5d44961600 0x0fb91f9751258580 0x20007e1c00070701 0x08001f870001c1c0

def z502 : W := mkw 0xd1bb97a2bb7ae8b4 0x746ee5e8aedeba2d 0xffff9fe3fff8f8fe 0xffffe7f8fffe3e3f

def z503 : W := mkw 0x909d7001c1a50058 0x24275c0070694016 0xdb3e6003e1c700fc 0xf6cf9800f871c03f

def z504 : W := mkw 0x44202e4d06135361 0x11080b934184d4d8 0xb6307f1f1e07c7e1 0xad8c1fc7c781f1f8

def z505 : W := mkw 0x0204601544000000 0x0081180551000000 0x0000601c00000000 0x0000180700000000

def z506 : W := mkw 0x0fefddfaf8000000 0x03fbf77ebe000000 0x680f9ee0e0000000 0x1a03e7b838000000

def z507 : W := mkw 0x0119008081202010 0x4046402020480804 0x0000000000000000 0x0000000000000000

def z508 : W := mkw 0x0004401000840400 0x0001100400210100 0x0000601c00070701 0x000018070001c1c0

def z509 : W := mkw 0xdefdfe5fc5bf00d8 0x37bf7f97f16fc036 0xfbbffe1fe1ff00fc 0xfeefff87f87fc03f

def z510 : W := mkw 0x9084500040840008 0x2421140010210002 0x0000000000000000 0x0000000000000000

def z511 : W := mkw 0x305f5bd801f6b600 0x0c17d6f6007dad80 0x61cf9ee001f83802 0x1873e7b8007e0e00

def z512 : W := mkw 0x4420a6270e1b5be1 0x11082989c386d6f8 0x16d000031e3fffe3 0x85b40000c78ffff8

def z513 : W := mkw 0x757fffffbffffff5 0x5d5fffffeffffffd 0xffffffffffffffff 0xffffffffffffffff

def z514 : W := mkw 0x011980a2bb2868b4 0x40466028aeca1a2d 0x1cc180e3fe3838fe 0xc7306038ff8e0e3f

def z515 : W := mkw 0xd0bdf603c3ffe8fc 0x742f7d80f0fffa3f 0xfbfffe03e1fff8fe 0xfeffff80f87ffe3f

def z516 : W := mkw 0x0feffdfffe005b21 0x03fbff7fff8016c8 0xfc6ffffffe00ff03 0x3f1bffffff803fc0

def z517 : W := mkw 0x0feffdfffe01416c 0x83fbff7fff80505b 0xfc2ffffffe0000fc 0xff0bffffff80003f

def z518 : W := mkw 0xd2a6771576d7c56c 0xb4a99dc55db5f15b 0xff3e7f1fffc7c7fd 0xffcf9fc7fff1f1ff

def z519 : W := mkw 0x0f4b89febc000000 0x03d2e27faf000000 0xdc2f81fffe000000 0x370be07fff800000

def z520 : W := mkw 0x000281223a48c8a4 0x0000a0488e923229 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z521 : W := mkw 0x0202011030408404 0x808080440c102101 0x0000000000000000 0x0000000000000000

def z522 : W := mkw 0x4420ac6f0e0949e1 0x11082b1bc3825278 0xb421ffff1e0000e0 0xad087fffc7800038

def z523 : W := mkw 0x01bff5a3fb68e8b4 0x406ffd68feda3a2d 0xffffffe3fff8f8fe 0xfffffff8fffe3e3f

def z524 : W := mkw 0x001b01800368e8b4 0x4006c06000da3a2d 0xc3ff81e001f8f8fe 0xf0ffe078007e3e3f

def z525 : W := mkw 0x0206611574c4840c 0x808198455d312103 0xdd2e611fffc0001c 0x774b9847fff00007

def z526 : W := mkw 0x0004400040840008 0x0001100010210002 0x490e0000e1c0001c 0x5243800038700007

def z527 : W := mkw 0x4f62afff3e1b5be1 0x13d8abffcf86d6f8 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z528 : W := mkw 0x0000000002004020 0x0000000000801008 0x963001031e00c0e0 0xa58c0040c7803038

def z529 : W := mkw 0x030fe1b7fc000000 0x00c3f86dff000000 0xdc2fe1fffe000000 0x370bf87fff800000

def z530 : W := mkw 0x205b09d80160b600 0x0816c27600582d80 0xc3ff81fc01f8ff03 0x30ffe07f007e3fc0

def z531 : W := mkw 0x001000000160a014 0x4004000000582805 0x0100000001c0001c 0x4040000000700007

def z532 : W := mkw 0x305d5a5801b61600 0x0c175696006d8580 0xe3bffe1c01ff0701 0x38efff87007fc1c0

def z533 : W := mkw 0x001980028368e8b4 0x40066000a0da3a2d 0xdbff8003e1f8f8fe 0xf6ffe000f87e3e3f

def z534 : W := mkw 0x0fe2adfffc000000 0x03f8ab7fff000000 0x1c0001fffe000000 0x0700007fff800000

def z535 : W := mkw 0x40000a48021b5be1 0x100002920086d6f8 0xa2f1fffc003fffe3 0xa8bc7fff000ffff8

def z536 : W := mkw 0x001de003c1ad00d8 0x00077800f06b4036 0xdbbfe003e1ff00fc 0xf6eff800f87fc03f

def z537 : W := mkw 0x315fdbfab9f6b600 0x0c57f6feae7dad80 0xffffffffffffff03 0x3fffffffffffffc0

def z538 : W := mkw 0x02066b5d76d7d76c 0x80819ad75db5f5db 0xffffffffffffffff 0xffffffffffffffff

def z539 : W := mkw 0xf0e47e5940971648 0x3c391f965025c592 0x20007e1c00070701 0x08001f870001c1c0

def z540 : W := mkw 0x0000802208080880 0x0000200882020220 0x00c180e000383802 0x00306038000e0e00

def z541 : W := mkw 0x0000000000c4840c 0x8000000000312103 0x0100000001c0001c 0x4040000000700007

def z542 : W := mkw 0x0defddfa88000000 0x037bf77ea2000000 0xe02ffffc00000000 0x380bffff00000000

def z543 : W := mkw 0xddf99eea893a0090 0x377e67baa24e8024 0x20819ee000380000 0x082067b8000e0000

def z544 : W := mkw 0x0fef7dddf4000000 0x03fbdf777d000000 0x680e7e1ce0000000 0x1a039f8738000000

def z545 : W := mkw 0x011fe1a3fbede8fc 0x4047f868fefb7a3f 0xdfffe1e3fffff8fe 0xf7fff878fffffe3f

def z546 : W := mkw 0x030fe1b7fec5c56c 0x80c3f86dffb1715b 0xdf3fe1ffffc7c7fd 0xf7cff87ffff1f1ff

def z547 : W := mkw 0xdbfff793f1bf00d8 0x36fffde4fc6fc036 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z548 : W := mkw 0x315b9beabb7afab4 0x4c56e6faaedebead 0xffff9fe3fff8f8fe 0xffffe7f8fffe3e3f

def z549 : W := mkw 0x0000000002005b21 0x00000000008016c8 0x004000000000ff03 0x0010000000003fc0

def z550 : W := mkw 0xd0bdd602c1be0098 0x342f7580b06f8026 0x698f9e00e1f8001c 0x5a63e780387e0007

def z551 : W := mkw 0x305f519001e4a400 0x0c17d46400792900 0xc33e611c01c7c701 0x30cf98470071f1c0

def z552 : W := mkw 0x0044585800000000 0x0011161600000000 0x20007e1c00000000 0x08001f8700000000

def z553 : W := mkw 0xf0ff7fd941f7b648 0x3c3fdff6507ded92 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z554 : W := mkw 0x44202e4d061b5be1 0x11080b934186d6f8 0x22d07e1c003fffe3 0x88b41f87000ffff8

def z555 : W := mkw 0x020661157640c024 0x008198455d903009 0xdf3e611fffc0c0fc 0xf7cf9847fff0303f

def z556 : W := mkw 0x413ba7a3bb7be8f4 0x504ee9e8eedefa3d 0xffffffe3fffff8fe 0xfffffff8fffffe3f

def z557 : W := mkw 0x0fcf59fcfc000000 0x03f3d67f3f000000 0x4c0e01fcfe000000 0x1303807f3f800000

def z558 : W := mkw 0x0002010030000000 0x000080400c000000 0xdc2e0103fe000000 0x370b8040ff800000

def z559 : W := mkw 0x747f7fdd05f7b741 0x1d1fdff7417dedd0 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z560 : W := mkw 0x00a9940280000000 0x002a6500a0000000 0x20019e0000000000 0x0800678000000000

def z561 : W := mkw 0xd010020003bf5bf9 0x3404008000efd6fe 0x03d0000001ffffff 0xc0f40000007fffff

def z562 : W := mkw 0x4539aeef8f3b7bf1 0x514e6bbbe3cedefc 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z563 : W := mkw 0x3f5f5bfc3df6b600 0x0fd7d6ff0f7dad80 0xe7fffffc1fffff03 0x39ffffff07ffffc0

def z564 : W := mkw 0x30465bd800d6b600 0x0c1196f60035ad80 0x20407ffc0007ff03 0x08101fff0001ffc0

def z565 : W := mkw 0x0f4669fd7c000000 0x03d19a7f5f000000 0xdc2e61fffe000000 0x370b987fff800000

def z566 : W := mkw 0x0bdfd1b2fb68e8b4 0x42f7f46cbeda3a2d 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z567 : W := mkw 0x0216611577ededfc 0xc08598455dfb7b7f 0xdffe611fffffffff 0xf7ff9847ffffffff

def z568 : W := mkw 0x315fdbfa89febe90 0x4c57f6fea27fafa4 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z569 : W := mkw 0x909dd002c1ac0098 0x24277400b06b0026 0xdbbf8003e1f800fc 0xf6efe000f87e003f

def z570 : W := mkw 0x44208e6a081a1a81 0x1108239a820686a0 0xa2f1fffc003fff03 0x28bc7fff000fffc0

def z571 : W := mkw 0x1019120001320000 0x04064480004c8000 0x20819e0000380000 0x08206780000e0000

def z572 : W := mkw 0x1010020001b60000 0x04040080006d8000 0x0390000001ff0000 0x00e40000007fc000

def z573 : W := mkw 0x315fd1b2bbececb4 0x4c57f46caefb3b2d 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z574 : W := mkw 0x011b81a2bb68e8b4 0x4046e068aeda3a2d 0x04c181e01e38f802 0x01306078078e3e00

def z575 : W := mkw 0x001f419001e4a400 0x0007d06400792900 0xc3ffe1fc01ffff03 0x30fff87f007fffc0

def z576 : W := mkw 0x0602097c3e40df25 0x8180825f0f9037c9 0x044001fc1e00ff03 0x0110007f07803fc0

def z577 : W := mkw 0xd4a4fe6f4e9f5be9 0x35293f9bd3a7d6fa 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z578 : W := mkw 0x40002205061b5be1 0x100008814186d6f8 0x96f0611f1e3fffe3 0xa5bc1847c78ffff8

def z579 : W := mkw 0x4020a403000900c0 0x10082900c0024030 0x10000003000000e0 0x84000000c0000038

def z580 : W := mkw 0x0f4669fd7ec5c56c 0x83d19a7f5fb1715b 0xdf3e61ffffc7c7fd 0xf7cf987ffff1f1ff

def z581 : W := mkw 0x0ffffdfffd60a014 0x43ffff7fff582805 0xfd2fffffffc0001c 0x7f4bfffffff00007

def z582 : W := mkw 0x0eedfc5fc4000000 0x03bb7f17f1000000 0xf82ffe1fe0000000 0x3e0bff87f8000000

def z583 : W := mkw 0x01008022ba0848b4 0x40402008ae82122d 0x9ef181e3fe38f8fe 0xe7bc6078ff8e3e3f

def z584 : W := mkw 0x004918c800000000 0x0012463200000000 0x20019ee000000000 0x080067b800000000

def z585 : W := mkw 0xd4b9be6f8f3b5bf1 0x352e6f9be3ced6fc 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z586 : W := mkw 0x0002010030408004 0x000080400c102001 0x490e0000e1c0001c 0x5243800038700007

def z587 : W := mkw 0x305b1bc80172b200 0x0c16c6f2005cac80 0xe3ff9fe001f8f802 0x38ffe7f8007e3e00

def z588 : W := mkw 0x3044501000840400 0x0c11140400210100 0x0000000000000000 0x0000000000000000

def z589 : W := mkw 0x011201a03b68e8b4 0x404480680eda3a2d 0x07d001e01ff8f8fe 0xc1f4007807fe3e3f

def z590 : W := mkw 0x101d500001a40000 0x0407540000690000 0x410e000001c00000 0x1043800000700000

def z591 : W := mkw 0x305f5bd801323200 0x0c17d6f6004c8c80 0xe0effffc00383802 0x383bffff000e0e00

def z592 : W := mkw 0x4fa0ae6ffe1b5be1 0x13e82b9bff86d6f8 0xbef1fffffe3fffe3 0xafbc7fffff8ffff8

def z593 : W := mkw 0x0420ac6f0e0848a0 0x01082b1bc3821228 0xb6f1ffff1e38f8e2 0xadbc7fffc78e3e38

def z594 : W := mkw 0x0004600140000000 0x0001180050000000 0xd82e6003e0000000 0x360b9800f8000000

def z595 : W := mkw 0x01028122ba48c8b4 0x4040a048ae92322d 0xdf3e0103ffc0c0fc 0xf7cf8040fff0303f

def z596 : W := mkw 0x0019800281280090 0x00066000a04a0024 0x0081800000380000 0x00206000000e0000

def z597 : W := mkw 0x101f538001f6a000 0x0407d4e0007da800 0xe3ffffe001fff802 0x38fffff8007ffe00

def z598 : W := mkw 0x919f5180f1e4a01c 0x6467d4603c792807 0x490e0000e1c0001c 0x5243800038700007

def z599 : W := mkw 0x74647e5d04971741 0x1d191f974125c5d0 0x20007e1c00070701 0x08001f870001c1c0

def z600 : W := mkw 0x503df60301bf00c0 0x140f7d80c06fc030 0xf3bffe0301ff00e0 0xbcefff80c07fc038

def z601 : W := mkw 0x4620a4277e0949ed 0x91882909df82527b 0x1c000003fe0000fc 0xc7000000ff80003f

def z602 : W := mkw 0x021fe117f7edc5fc 0x8087f845fdfb717f 0xdfbfe11fffffc7fd 0xf7eff847fffff1ff

def z603 : W := mkw 0xf2ffffdff7fff7fc 0xbcbffff7fdfffdff 0xffffffffffffffff 0xffffffffffffffff

def z604 : W := mkw 0x01108022bb68e8b4 0x40442008aeda3a2d 0x1fd00003fff8f8fe 0xc7f40000fffe3e3f

def z605 : W := mkw 0x30ffffdbc1f6b600 0x0c3ffff6f07dad80 0xfbffffffe1ffff03 0x3efffffff87fffc0

def z606 : W := mkw 0x011fc1b2bbececb4 0x4047f06caefb3b2d 0xdfffe1ffffffffff 0xf7fff87fffffffff

def z607 : W := mkw 0x0006411002c5c56c 0x8001904400b1715b 0xc33e611c01c7c7fd 0xf0cf98470071f1ff

def z608 : W := mkw 0x4420ac6f0e095be1 0x11082b1bc38256f8 0x144001ff1e00ffe3 0x8510007fc7803ff8

def z609 : W := mkw 0x0fedfcffcc000000 0x03fb7f3ff3000000 0x2001fefc00000000 0x08007fbf00000000

def z610 : W := mkw 0x4420ae6f0e1b5be1 0x11082b9bc386d6f8 0x34007e1f1e0707e1 0x8d001f87c781c1f8

def z611 : W := mkw 0xd0bff783c1ffa0d8 0x342ffde0f07fe836 0xfbffffe3e1fff8fe 0xfefffff8f87ffe3f

def z612 : W := mkw 0x4de9beef8e1b5be1 0x137a6fbbe386d6f8 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z613 : W := mkw 0x3016431001f6b600 0x0c0590c4007dad80 0xc3fe611c01ffff03 0x30ff9847007fffc0

def z614 : W := mkw 0x051b89eebf68fbb5 0x4146e27bafda3eed 0xdfff81fffff8ffff 0xf7ffe07ffffe3fff

def z615 : W := mkw 0x304f5bd800961600 0x0c13d6f600258580 0xe02ffffc00070701 0x380bffff0001c1c0

def z616 : W := mkw 0xd1bff783f1ffa0dc 0x746ffde0fc7fe837 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z617 : W := mkw 0x0010000001280090 0x00040000004a0024 0x0390000001f800fc 0xc0e40000007e003f

def z618 : W := mkw 0x010000203a004824 0x404000080e801209 0x040000001e000000 0x0100000007800000

def z619 : W := mkw 0x4420ae6f0edfdfed 0x91082b9bc3b7f7fb 0xb7f1ffff1fffffff 0xedfc7fffc7ffffff

def z620 : W := mkw 0x929f7115f7e5c57c 0xa4a7dc457df9715f 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z621 : W := mkw 0x0204601546c5c56c 0x8081180551b1715b 0x0310601c01c7c7fd 0xc0c418070071f1ff

def z622 : W := mkw 0x0000200140010048 0x0000080050004012 0x18000003e00000fc 0xc6000000f800003f

def z623 : W := mkw 0x0ffffdffffededfc 0xc3ffff7ffffb7b7f 0xffffffffffffffff 0xffffffffffffffff

def z624 : W := mkw 0x4426ef7f0edfdfe1 0x1109bbdfc3b7f7f8 0xf7ffffff1fffffe3 0xbdffffffc7fffff8

def z625 : W := mkw 0x4424ee6f4e9f5be9 0x11093b9bd3a7d6fa 0xffffffffffffffff 0xffffffffffffffff

def z626 : W := mkw 0x005f59d80160a000 0x0017d67600582800 0xe3fffffc01f8f802 0x38ffffff007e3e00

def z627 : W := mkw 0x0002010032c5c56c 0x800080400cb1715b 0xdf3e0103ffc7c7fd 0xf7cf8040fff1f1ff

def z628 : W := mkw 0x0ce01c4800000000 0x0338071200000000 0x20001e0000000000 0x0800078000000000

def z629 : W := mkw 0x7430ae6f0fffffe1 0x1d0c2b9bc3fffff8 0xb7f1ffff1fffffe3 0xadfc7fffc7fffff8

def z630 : W := mkw 0x0b800000f0000000 0x02e000003c000000 0x08000000e0000000 0x0200000038000000

def z631 : W := mkw 0x305f5bd833f6f624 0x0c17d6f60cfdbd89 0xffffffffffffffff 0xffffffffffffffff

def z632 : W := mkw 0xf0bdf603c1ffb6d8 0x3c2f7d80f07fedb6 0xfbfffe03e1ffffff 0xfeffff80f87fffff

def z633 : W := mkw 0x011b8beabb7afab4 0x4046e2faaedebead 0xffffffffffffffff 0xffffffffffffffff

def z634 : W := mkw 0x0400886e0e085ba1 0x0100221b838216e8 0x96f181ff1e38ffe3 0xa5bc607fc78e3ff8

def z635 : W := mkw 0x004209d800000000 0x0010827600000000 0x000001fc00000000 0x0000007f00000000

def z636 : W := mkw 0x0400086808001a01 0x0100021a02000680 0x004000e000003802 0x0010003800000e00

def z637 : W := mkw 0x3216631577f7f76c 0x8c8598c55dfdfddb 0xdffe611fffffffff 0xf7ff9847ffffffff

def z638 : W := mkw 0x0000200506014160 0x0000080141805058 0x140000031e0000e0 0x85000000c7800038

def z639 : W := mkw 0x0000a0270e0949e0 0x00002809c3825278 0x96f1e1ff1e3fffe3 0xa5bc787fc78ffff8

def z640 : W := mkw 0x4522afef3e5bfbe5 0x5148abfbcf96fef9 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z641 : W := mkw 0x0206611574c5854c 0x808198455d316153 0x490e601ce1c7071d 0x524398073871c1c7

def z642 : W := mkw 0x0000000000850048 0x0000000000214012 0x0310000001c700fc 0xc0c400000071c03f

def z643 : W := mkw 0x0400286d0e015b61 0x01000a1b438056d8 0x967061ff1e07ffe3 0xa59c187fc781fff8

def z644 : W := mkw 0x031ba1a7ff69e9fc 0xc0c6e869ffda7a7f 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z645 : W := mkw 0x00effddbc0000000 0x003bff76f0000000 0xf82fffffe0000000 0x3e0bfffff8000000

def z646 : W := mkw 0x3ffffffffffefeb4 0x4fffffffffffbfad 0xffffffffffffffff 0xffffffffffffffff

def z647 : W := mkw 0x010b81a2ba0848b4 0x4042e068ae82122d 0xdc2f81e3fe0000fc 0xf70be078ff80003f

def z648 : W := mkw 0x4626e5377ecdcded 0x9189b94ddfb3737b 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z649 : W := mkw 0x011b01a0bb60e834 0x4046c0682ed83a0d 0x4d4e01e0ffc0f81e 0x535380783ff03e07

def z650 : W := mkw 0x01000000b0000014 0x404000002c000005 0x08000000e000001c 0x4200000038000007

def z651 : W := mkw 0x4439ae6f8f3b5bf1 0x110e6b9be3ced6fc 0xffffffffffffffff 0xffffffffffffffff

def z652 : W := mkw 0xdfbdf627fdbf00d8 0x37ef7d89ff6fc036 0xffbffe03ffff00fc 0xffefff80ffffc03f

def z653 : W := mkw 0x0feffdfffe014160 0x03fbff7fff805058 0xfe3ffffffe07c7e1 0xbf8fffffff81f1f8

def z654 : W := mkw 0x008d5000c0000000 0x0023540030000000 0x480e0000e0000000 0x1203800038000000

def z655 : W := mkw 0x4020a603021b5be1 0x10082980c086d6f8 0xb2f1fe03003fffe3 0xacbc7f80c00ffff8

def z656 : W := mkw 0x000201800040a000 0x0000806000102800 0x004001e00000f802 0x0010007800003e00

def z657 : W := mkw 0xf1fffffbfbfffefc 0x7c7ffffefeffffbf 0xffffffffffffffff 0xffffffffffffffff

def z658 : W := mkw 0x0306e137fecdcdfc 0xc0c1b84dffb3737f 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z659 : W := mkw 0x3df99eea89323200 0x0f7e67baa24c8c80 0x20c19ee000383802 0x083067b8000e0e00

def z660 : W := mkw 0x40000200001a1a81 0x10000080000686a0 0x00c0000000383802 0x00300000000e0e00

def z661 : W := mkw 0xd0adf603c0970048 0x342b7d80f025c012 0xf82ffe03e0070000 0x3e0bff80f801c000

def z662 : W := mkw 0x001201003368e8b4 0x400480400cda3a2d 0xdffe0103fff8f8fe 0xf7ff8040fffe3e3f

def z663 : W := mkw 0x3059108001202000 0x0c16442000480800 0x0000000000000000 0x0000000000000000

def z664 : W := mkw 0x011b81a2bb68e8b4 0x4046e068aeda3a2d 0x5d0e0003ffc000fc 0xd7438000fff0003f

def z665 : W := mkw 0x44202e4d04131341 0x11080b934104c4d0 0xa2f1fffc003fff03 0x28bc7fff000fffc0

def z666 : W := mkw 0x0002011000408400 0x0000804400102100 0x0000011c0000c701 0x00000047000031c0

def z667 : W := mkw 0x0204601546854568 0x8081180551a1515a 0x9630611f1e07c7e1 0xa58c1847c781f1f8

def z668 : W := mkw 0xdee47e5d44970048 0x37b91f975125c012 0x20007e1c00070000 0x08001f870001c000

def z669 : W := mkw 0x000201003240c024 0x000080400c903009 0x040001001e00c000 0x0100004007803000

def z670 : W := mkw 0xd0bdf603c1bf00d8 0x342f7d80f06fc036 0x2081fe00003f0000 0x08207f80000fc000

def z671 : W := mkw 0x0019000081200010 0x0006400020480004 0x490e0000e1c0001c 0x5243800038700007

def z672 : W := mkw 0x305d5ac801b63200 0x0c1756b2006d8c80 0xe3fffee001ff3802 0x38ffffb8007fce00

def z673 : W := mkw 0x4420ae6f0c1b00c0 0x11082b9bc306c030 0xb6b1ffff1e3f00e0 0xadac7fffc78fc038

def z674 : W := mkw 0xd1b996a2893a2890 0x746e65a8a24e8a24 0x20c19ee000383802 0x083067b8000e0e00

def z675 : W := mkw 0x030201b43e40ed24 0xc0c0806d0f903b49 0x044001fc1e00ff03 0x0110007f07803fc0

def z676 : W := mkw 0x3dffdffa89f6b600 0x0f7ff7fea27dad80 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z677 : W := mkw 0x244209fc0e40ff21 0x0910827f03903fc8 0x044001fc1e00ff03 0x0110007f07803fc0

def z678 : W := mkw 0x011b01a03b60e824 0x4046c0680ed83a09 0xc7ff81e01ff8f802 0x31ffe07807fe3e00

def z679 : W := mkw 0x0000000406004120 0x0000000101801048 0x0400011c1e00c701 0x01000047078031c0

def z680 : W := mkw 0x0ea0240544000000 0x03a8090151000000 0x0000000000000000 0x0000000000000000

def z681 : W := mkw 0xdfffffffffffc5fc 0xb7fffffffffff17f 0xffbfffffffffc7fd 0xffeffffffffff1ff

def z682 : W := mkw 0x0bcf59d8f0000000 0x02f3d6763c000000 0xe82ffffce0000000 0x3a0bffff38000000

def z683 : W := mkw 0x473feffffffffffd 0xd1cffbffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z684 : W := mkw 0x0010000001282890 0x40040000004a0a24 0x00c0000000383802 0x00300000000e0e00

def z685 : W := mkw 0x0200200544010148 0x8080080151004052 0x0000000000000000 0x0000000000000000

def z686 : W := mkw 0x9099100081200010 0x2426440020480004 0x0000000000000000 0x0000000000000000

def z687 : W := mkw 0x0f5b89febf68e8b4 0x43d6e27fafda3a2d 0xdfff81fffff8f8fe 0xf7ffe07ffffe3e3f

def z688 : W := mkw 0x301d520001f6b600 0x0c075480007dad80 0xe3fffe0001ffff03 0x38ffff80007fffc0

def z689 : W := mkw 0x015fd9fabb68e8b4 0x4057f67eaeda3a2d 0xfffffffffff8f8fe 0xfffffffffffe3e3f

def z690 : W := mkw 0x305f539001f6a400 0x0c17d4e4007da900 0xe3bffe0001ff0000 0x38efff80007fc000

def z691 : W := mkw 0xd5bfffeffffffbfd 0x756ffffbfffffeff 0xffffffffffffffff 0xffffffffffffffff

def z692 : W := mkw 0x0202011434000000 0x008080450d000000 0x0400011c1e000000 0x0100004707800000

def z693 : W := mkw 0xd2a4761544970548 0xb4a91d855125c152 0x20007e1c00070701 0x08001f870001c1c0

def z694 : W := mkw 0x0206611574850548 0x808198455d214152 0xdc2e611ffe070701 0x370b9847ff81c1c0

def z695 : W := mkw 0x0200000436004124 0x808000010d801049 0x040000001e000000 0x0100000007800000

def z696 : W := mkw 0x0019000001200000 0x0006400000480000 0xc3bf800001f80000 0x30efe000007e0000

def z697 : W := mkw 0x031fe1b7ff68e8b4 0x40c7f86dffda3a2d 0xdfffe1fffff8f8fe 0xf7fff87ffffe3e3f

def z698 : W := mkw 0x010b0180b0000000 0x0042c0602c000000 0x480e0000e0000000 0x1203800038000000

def z699 : W := mkw 0x000000200a004820 0x0000000802801208 0x044001e01e00f802 0x0110007807803e00

def z700 : W := mkw 0x09c9108080000000 0x0272442020000000 0x0000000000000000 0x0000000000000000

def z701 : W := mkw 0x000000000240c024 0x0000000000903009 0x0310000001c0c0fc 0xc0c400000070303f

def z702 : W := mkw 0x000000000240c524 0x8000000000903149 0x000000000000c701 0x00000000000031c0

def z703 : W := mkw 0x0000200100010040 0x0000080040004010 0x92306003000700e0 0xa48c1800c001c038

def z704 : W := mkw 0x4420ae6f0c131341 0x11082b9bc304c4d0 0xb421ffff1e070701 0x2d087fffc781c1c0

def z705 : W := mkw 0x024f79dd76c5c56c 0x8093de775db1715b 0xff3fffffffc7c7fd 0xffcffffffff1f1ff

def z706 : W := mkw 0xc1bba5a3fb69e8fc 0x706ee968feda7a3f 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z707 : W := mkw 0x40000a48021b5be1 0x100002920086d6f8 0x02d001fc003fffe3 0x80b4007f000ffff8

def z708 : W := mkw 0x30164b5801f6b600 0x0c0592d6007dad80 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z709 : W := mkw 0x315f5bd881f6b610 0x4c57d6f6207dad84 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z710 : W := mkw 0x0feffdfffc001200 0x03fbff7fff000480 0xfc6ffffffe00ff03 0x3f1bffffff803fc0

def z711 : W := mkw 0x3bdf5bd8f1f6b614 0x4ef7d6f63c7dad85 0xebfffffce1ffff1f 0x7affffff387fffc7

def z712 : W := mkw 0xd010020003fffbfd 0x7404008000fffeff 0x03d0000001ffffff 0xc0f40000007fffff

def z713 : W := mkw 0xb05f5bd801f6b618 0x2c17d6f6007dad86 0xe3fffffc01ffff1f 0x78ffffff007fffc7

def z714 : W := mkw 0x0f4209fc3c000000 0x03d0827f0f000000 0xa421fffc1e000000 0x29087fff07800000

def z715 : W := mkw 0xc0000200021b5bf9 0x300000800086d6fe 0x02d00000003fffff 0xc0b40000000fffff

def z716 : W := mkw 0x04adf427cc000000 0x012b7d09f3000000 0xfc2ffe03fe000000 0x3f0bff80ff800000

def z717 : W := mkw 0xd000020002d7c56c 0xb400008000b5f15b 0x0310000001c7c7fd 0xc0c400000071f1ff

def z718 : W := mkw 0x254209fc3e40ff25 0x4950827f0f903fc9 0x044001fc1e00ff03 0x0110007f07803fc0

def z719 : W := mkw 0x9ffffdfffdac0098 0x27ffff7fff6b0026 0xffbffffffff800fc 0xffeffffffffe003f

def z720 : W := mkw 0x3b5f5bd831f6b600 0x0ed7d6f60c7dad80 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z721 : W := mkw 0x0f4209fc3e40fb25 0x43d0827f0f903ec9 0x044001fc1e00ff03 0x0110007f07803fc0

def z722 : W := mkw 0xd2a6771576d7c56c 0xb4a99dc55db5f15b 0x24007f1c1e07c701 0x09001fc70781f1c0

def z723 : W := mkw 0x305f5bd841f6b608 0x0c17d6f6107dad82 0xebfffffce1ffff1f 0x7affffff387fffc7

def z724 : W := mkw 0x0de99cea8ac5c56c 0x837a673aa2b1715b 0x23119ee001c7c7fd 0xc8c467b80071f1ff

def z725 : W := mkw 0x01198022bb2848b4 0x40466008aeca122d 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z726 : W := mkw 0x4626651576c5c56d 0x918999455db1715b 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z727 : W := mkw 0x014b99eab8000000 0x0052e67aae000000 0xfc2f9fe3fe000000 0x3f0be7f8ff800000

def z728 : W := mkw 0x0bcf5bd8f0121200 0x02f3d6f63c048480 0xeafffffce03fff03 0x3abfffff380fffc0

def z729 : W := mkw 0x04a0ac6fcc000000 0x01282b1bf3000000 0xbc21fffffe000000 0x2f087fffff800000

def z730 : W := mkw 0x0fadfc6ffc000000 0x03eb7f1bff000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z731 : W := mkw 0xe0e2addbc049b6d8 0x3838ab76f0126db6 0x184001ffe000ffff 0xc610007ff8003fff

def z732 : W := mkw 0xd010020003ffc0fc 0x3404008000fff03f 0x0390000001ffc0fc 0xc0e40000007ff03f

def z733 : W := mkw 0xd4bdf427cfad49f9 0x352f7d09f3eb527e 0x5d0e0003ffc000fc 0xd7438000fff0003f

def z734 : W := mkw 0x0feffdfffc000000 0x03fbff7fff000000 0xff3fffffffc000fc 0xffcffffffff0003f

def z735 : W := mkw 0x325f79dd75e4a40c 0x8c97de775d792903 0xfd2fffffffc0001c 0x7f4bfffffff00007

def z736 : W := mkw 0xd0bdf603c1bf12d8 0x342f7d80f06fc4b6 0xfbfffe03e1ffffff 0xfeffff80f87fffff

def z737 : W := mkw 0xd039a60381bf00d8 0x340e6980e06fc036 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z738 : W := mkw 0x0feffdfffc010048 0x03fbff7fff004012 0xfc2ffffffe0000fc 0xff0bffffff80003f

def z739 : W := mkw 0x305d5ad801b63600 0x0c1756b6006d8d80 0xa2f1fffc003fff03 0x28bc7fff000fffc0

def z740 : W := mkw 0x4000020002135361 0x100000800084d4d8 0x021000000007c7e1 0x808400000001f1f8

def z741 : W := mkw 0x40000200029f5fe9 0x9000008000a7d7fa 0x02d00000003fffe3 0x80b40000000ffff8

def z742 : W := mkw 0xf0bdf603c1bf16d8 0x3c2f7d80f06fc5b6 0xfbbffe03e1ff07fd 0xfeefff80f87fc1ff

def z743 : W := mkw 0x3000020002d7d76c 0x8c00008000b5f5db 0x0310000001c7c7fd 0xc0c400000071f1ff

def z744 : W := mkw 0x0402096c3e40db25 0x0100825b0f9036c9 0x044001fc1e00ff03 0x0110007f07803fc0

def z745 : W := mkw 0xcfeffdfffc010048 0x33fbff7fff004012 0xfc2ffffffe000000 0x3f0bffffff800000

def z746 : W := mkw 0xd034e60341bf00d8 0x340d3980d06fc036 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z747 : W := mkw 0x315b91a2bb68e8b4 0x4c56e468aeda3a2d 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z748 : W := mkw 0x0fcf59fcfc000000 0x03f3d67f3f000000 0xec2ffffcfe000000 0x3b0bffff3f800000

def z749 : W := mkw 0x325f5bd841f6b608 0x8c97d6f6107dad82 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z750 : W := mkw 0x02adf407f4000000 0x00ab7d01fd000000 0xfc2ffe03fe000000 0x3f0bff80ff800000

def z751 : W := mkw 0x949d586ccfa45b39 0x2527561b33e916ce 0x4d4e01fcffc0ff1f 0x5353807f3ff03fc7

def z752 : W := mkw 0x0e60ac7f0c000000 0x03982b1fc3000000 0xb421ffff1e000000 0x2d087fffc7800000

def z753 : W := mkw 0x034ff9fffc000000 0x00d3fe7fff000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z754 : W := mkw 0xd0bdd602c1be0098 0x342f7580b06f8026 0xfbbf9e03e1f800fc 0xfeefe780f87e003f

def z755 : W := mkw 0x40000200021b41e0 0x100000800086d078 0x02900000003fc7e1 0x80a40000000ff1f8

def z756 : W := mkw 0xbbdf5bd8f1f6b618 0x2ef7d6f63c7dad86 0xebfffffce1ffff1f 0x7affffff387fffc7

def z757 : W := mkw 0x30591ac801f6b600 0x0c1646b2007dad80 0xa3f1fffc01ffff03 0x28fc7fff007fffc0

def z758 : W := mkw 0x40002201021b5be1 0x100008804086d6f8 0x92f06003003fffe3 0xa4bc1800c00ffff8

def z759 : W := mkw 0xc2a6651576c5c56c 0xb0a999455db1715b 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z760 : W := mkw 0x0d60acef0c000000 0x03582b3bc3000000 0xb421ffff1e000000 0x2d087fffc7800000

def z761 : W := mkw 0xc4a0ac6fcc0900d8 0x31282b1bf3024036 0xbc21fffffe0000fc 0xef087fffff80003f

def z762 : W := mkw 0x02046a5d44971748 0x80811a975125c5d2 0x20007e1c00070701 0x08001f870001c1c0

def z763 : W := mkw 0x40100200037afab5 0x5004008000debead 0x03d0000001f8f8fe 0xc0f40000007e3e3f

def z764 : W := mkw 0x044f59fc0c000000 0x0113d67f03000000 0xe42ffffc1e000000 0x390bffff07800000

def z765 : W := mkw 0x0feffdfffc840408 0x83fbff7fff210102 0xfc2ffffffe000000 0x3f0bffffff800000

def z766 : W := mkw 0x335f5bd8f1f6b61c 0xccd7d6f63c7dad87 0xebfffffce1ffff1f 0x7affffff387fffc7

def z767 : W := mkw 0x005f5bd80172b200 0x0017d6f6005cac80 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z768 : W := mkw 0x40000200021b5bed 0x900000800086d6fb 0x02d00000003fffff 0xc0b40000000fffff

def z769 : W := mkw 0x0ffffdfffd60a000 0x03ffff7fff582800 0xfd2fffffffc00000 0x3f4bfffffff00000

def z770 : W := mkw 0x305d5ac801b63200 0x0c1756b2006d8c80 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z771 : W := mkw 0x02064b5870d6960c 0x808192d61c35a583 0xebfffffce1ffff1f 0x7affffff387fffc7

def z772 : W := mkw 0x00000200021a5aa0 0x00000080008696a8 0x02d00000003fffe3 0x80b40000000ffff8

def z773 : W := mkw 0x30465bd800d6b600 0x0c1196f60035ad80 0xa2f1fffc003fff03 0x28bc7fff000fffc0

def z774 : W := mkw 0x0429ac6f8c000000 0x010a6b1be3000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z775 : W := mkw 0x20000a480052b600 0x080002920014ad80 0xa2f1fffc003fff03 0x28bc7fff000fffc0

def z776 : W := mkw 0xd4bdf627cdbf00d8 0x352f7d89f36fc036 0xffbffe03ffff00fc 0xffefff80ffffc03f

def z777 : W := mkw 0xdf520bfc3dbf00d8 0x37d482ff0f6fc036 0x079001fc1fff00fc 0xc1e4007f07ffc03f

def z778 : W := mkw 0x4420a4278e0949f1 0x11082909e382527c 0x1c000003fe0000fc 0xc7000000ff80003f

def z779 : W := mkw 0x2462adff0c40b600 0x0918ab7fc3102d80 0xb461ffff1e00ff03 0x2d187fffc7803fc0

def z780 : W := mkw 0x01198aea893a3a90 0x404662baa24e8ea4 0x20c19ee000383802 0x083067b8000e0e00

def z781 : W := mkw 0x4420ae6f0e1b5be1 0x11082b9bc386d6f8 0xffffffffffffffff 0xffffffffffffffff

def z782 : W := mkw 0x0fe6fd7ffc000000 0x03f9bf5fff000000 0xfc2e7f1ffe000000 0x3f0b9fc7ff800000

def z783 : W := mkw 0x3144da7aba9e5eb4 0x4c51369eaea797ad 0x3c007e1ffe0707fd 0xcf001f87ff81c1ff

def z784 : W := mkw 0xd010020003bf48f8 0x3404008000efd23e 0x03d0000001fff8fe 0xc0f40000007ffe3f

def z785 : W := mkw 0x30df5bd8c1f6b600 0x0c37d6f6307dad80 0xebfffffce1ffff03 0x3affffff387fffc0

def z786 : W := mkw 0x1004720140970048 0x04011c805025c012 0xfb3e7e03e1c700fc 0xfecf9f80f871c03f

def z787 : W := mkw 0x0020a42308000000 0x00082908c2000000 0xb421ffe31e000000 0x2d087ff8c7800000

def z788 : W := mkw 0x3ffffdfffd202000 0x0fffff7fff480800 0xfc2ffffffe000000 0x3f0bffffff800000

def z789 : W := mkw 0x02a6751574000000 0x00a99d455d000000 0xfc2e7f1ffe000000 0x3f0b9fc7ff800000

def z790 : W := mkw 0x3fb0a627fdf6b600 0x0fec2989ff7dad80 0x1fd00003ffffff03 0x07f40000ffffffc0

def z791 : W := mkw 0x0feffdfffc000000 0x03fbff7fff000000 0xfefffffffe38f802 0x3fbfffffff8e3e00

def z792 : W := mkw 0x9feffdfffc840008 0x27fbff7fff210002 0xfc2ffffffe000000 0x3f0bffffff800000

def z793 : W := mkw 0x305b1bd80172b600 0x0c16c6f6005cad80 0xa2f1fffc003fff03 0x28bc7fff000fffc0

def z794 : W := mkw 0x020460057685416c 0x808118015da1505b 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z795 : W := mkw 0x0ea0ac6f4c000000 0x03a82b1bd3000000 0xb421ffff1e000000 0x2d087fffc7800000

def z796 : W := mkw 0x0004620140970048 0x000118805025c012 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z797 : W := mkw 0x024209dc3640c524 0x809082770d903149 0x040001fc1e00c701 0x0100007f078031c0

def z798 : W := mkw 0x4020a603021b5be1 0x10082980c086d6f8 0x12d00003003fffe3 0x84b40000c00ffff8

def z799 : W := mkw 0x0ef47c5d4768e8b4 0x43bd1f1751da3a2d 0x23d07e1c01f8f8fe 0xc8f41f87007e3e3f

def z800 : W := mkw 0xd5b99eea893a3a91 0x756e67baa24e8ea4 0x20c19ee000383802 0x083067b8000e0e00

def z801 : W := mkw 0x305f5bd801323200 0x0c17d6f6004c8c80 0xe2fffffc003fff03 0x38bfffff000fffc0

def z802 : W := mkw 0x0fedfceffc000000 0x03fb7f3bff000000 0xfc2ffee3fe000000 0x3f0bffb8ff800000

def z803 : W := mkw 0x305f5bd881f6b610 0x0c17d6f6207dad84 0xebfffffce1ffff1f 0x7affffff387fffc7

def z804 : W := mkw 0xd1a677a17ad7e86c 0x74699de85eb5fa1b 0x24407fe01e07f802 0x09101ff80781fe00

def z805 : W := mkw 0x3216631575f6b600 0x0c8598c55d7dad80 0xdffe611fffffff03 0x37ff9847ffffffc0

def z806 : W := mkw 0xd0bdf607c5bf01d8 0x342f7d81f16fc076 0xfbbffe1fe1ff07fd 0xfeefff87f87fc1ff

def z807 : W := mkw 0x315f5bd8b1f6b600 0x0c57d6f62c7dad80 0xebfffffce1ffff03 0x3affffff387fffc0

def z808 : W := mkw 0x3010020003fefea0 0x0c04008000ffbfa8 0x03d0000001ffffe3 0x80f40000007ffff8

def z809 : W := mkw 0x0000020002125b21 0x00000080008496c8 0x02d00000003fff03 0x00b40000000fffc0

def z810 : W := mkw 0x0206611576c5c56c 0x808198455db1715b 0x5d0e601fffc707fd 0xd7439807fff1c1ff

def z811 : W := mkw 0xd0bdd602c1bf00d8 0x342f7580b06fc036 0x6b9f9e00e1ff00fc 0xdae7e780387fc03f

def z812 : W := mkw 0x01effdfbf8000000 0x007bff7efe000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z813 : W := mkw 0x011980a2bb2868b4 0x40466028aeca1a2d 0xdfff80e3fff838fe 0xf7ffe038fffe0e3f

def z814 : W := mkw 0x0ffffdfffd68a890 0x43ffff7fff5a2a24 0xfffffffffff8f802 0x3ffffffffffe3e00

def z815 : W := mkw 0x939f5190f1e4a41c 0xe4e7d4643c792907 0x490e0000e1c0001c 0x5243800038700007

def z816 : W := mkw 0x02a6751576c5c56c 0x80a99d455db1715b 0xff3e7f1fffc7c7fd 0xffcf9fc7fff1f1ff

def z817 : W := mkw 0x3ffffdfffde4a414 0x4fffff7fff792905 0xfd2fffffffc0001c 0x7f4bfffffff00007

def z818 : W := mkw 0x10bdf603c1b70048 0x042f7d80f06dc012 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z819 : W := mkw 0x0f4209fc3e40df25 0x83d0827f0f9037c9 0x044001fc1e00ff03 0x0110007f07803fc0

def z820 : W := mkw 0x4420ae6f4e1b5be9 0x11082b9bd386d6fa 0xbef1fffffe3fffff 0xefbc7fffff8fffff

def z821 : W := mkw 0x10045a4800961200 0x0401169200258480 0xa2f1fffc003fff03 0x28bc7fff000fffc0

def z822 : W := mkw 0x0feffdfffc000000 0x03fbff7fff000000 0x7c0f9ee3fe000000 0x1f03e7b8ff800000

def z823 : W := mkw 0x011b81a2bb68e8b4 0x4046e068aeda3a2d 0x5dcf80e3fff838fe 0xd773e038fffe0e3f

def z824 : W := mkw 0x0fe0bc6ffc000000 0x03f82f1bff000000 0x3c001e03fe000000 0x0f000780ff800000

def z825 : W := mkw 0x305b1bc80172b200 0x0c16c6f2005cac80 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z826 : W := mkw 0x411b0380b37bfbf5 0x5046c0e02cdefefd 0x4bde0000e1ffffff 0xd2f78000387fffff

def z827 : W := mkw 0x909dd202c1be0098 0x24277480b06f8026 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z828 : W := mkw 0xf2e47e5d44971748 0xbcb91f975125c5d2 0x20007e1c00070701 0x08001f870001c1c0

def z829 : W := mkw 0x0469bcef0c000000 0x011a6f3bc3000000 0xb421ffff1e000000 0x2d087fffc7800000

def z830 : W := mkw 0x0424ec6f4c000000 0x01093b1bd3000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z831 : W := mkw 0x0feffdfffc000000 0x03fbff7fff000000 0xfe3ffffffe07c701 0x3f8fffffff81f1c0

def z832 : W := mkw 0xd0bd7601c1b70058 0x342f5d80706dc016 0xfb3e7e03e1c700fc 0xfecf9f80f871c03f

def z833 : W := mkw 0x315f5bd831f6b604 0x4c57d6f60c7dad81 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z834 : W := mkw 0xb1df5bd8f1f6b61c 0x6c77d6f63c7dad87 0xebfffffce1ffff1f 0x7affffff387fffc7

def z835 : W := mkw 0x2f4209fc3e40f724 0x8bd0827f0f903dc9 0x044001fc1e00ff03 0x0110007f07803fc0

def z836 : W := mkw 0x001b8122bb68c8b4 0x0006e048aeda322d 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z837 : W := mkw 0x0424ec6f4c850048 0x01093b1bd3214012 0xff3fffffffc700fc 0xffcffffffff1c03f

def z838 : W := mkw 0x031de0b7cdad2dd8 0xc0c7782df36b4b76 0x00c1e0fc003f3f03 0x0030783f000fcfc0

def z839 : W := mkw 0x0ffffdfffde4a400 0x03ffff7fff792900 0xffffffffffffff03 0x3fffffffffffffc0

def z840 : W := mkw 0x0420ac6f0c000000 0x01082b1bc3000000 0x34007e1f1e000000 0x0d001f87c7800000

def z841 : W := mkw 0x4feffdfffc080881 0x13fbff7fff020220 0xfc2ffffffe000000 0x3f0bffffff800000

def z842 : W := mkw 0x44000a4c061b5be1 0x110002930186d6f8 0x02d0001c003fffe3 0x80b40007000ffff8

def z843 : W := mkw 0x010209e83a40fa24 0x4040827a0e903e89 0x044001fc1e00ff03 0x0110007f07803fc0

def z844 : W := mkw 0x2246619576c5e56c 0x889198655db1795b 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z845 : W := mkw 0x0eedfc7fcc000000 0x03bb7f1ff3000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z846 : W := mkw 0x0fa0ac6ffc000000 0x03e82b1bff000000 0x3c007e1ffe000000 0x0f001f87ff800000

def z847 : W := mkw 0xd010020003ffedfc 0xf404008000fffb7f 0x03d0000001ffffff 0xc0f40000007fffff

def z848 : W := mkw 0x10bdf603c1be0090 0x042f7d80f06f8024 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z849 : W := mkw 0x04202c6d0c000000 0x01080b1b43000000 0x24007ffc1e000000 0x09001fff07800000

def z850 : W := mkw 0x0dedfcefcc000000 0x037b7f3bf3000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z851 : W := mkw 0xc4a0a4278e0949f1 0x31282909e382527c 0x140000031e0000e0 0x85000000c7800038

def z852 : W := mkw 0xd4bdf607c5bf01d9 0x352f7d81f16fc076 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z853 : W := mkw 0xd0bdf603c1bf00d8 0x342f7d80f06fc036 0x790e7e03e1c700fc 0xde439f80f871c03f

def z854 : W := mkw 0x06266d5d74000000 0x01899b575d000000 0xfc2e7f1ffe000000 0x3f0b9fc7ff800000

def z855 : W := mkw 0x453b2fcdb573b355 0x514ecbf36d5cecd5 0x690e7e1ce1c7071d 0x5a439f873871c1c7

def z856 : W := mkw 0x0feffdfffcc48400 0x03fbff7fff312100 0xfd2fffffffc00000 0x3f4bfffffff00000

def z857 : W := mkw 0x403de603c1bf00d8 0x100f7980f06fc036 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z858 : W := mkw 0x0206611576854168 0x008198455da1505a 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z859 : W := mkw 0x0ee47c5d46c5c56c 0x83b91f1751b1715b 0x23107e1c01c7c7fd 0xc8c41f870071f1ff

def z860 : W := mkw 0xd9fdf683c1bf00d8 0x367f7da0f06fc036 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z861 : W := mkw 0xf010020003fff7fc 0xbc04008000fffdff 0x03d0000001ffffff 0xc0f40000007fffff

def z862 : W := mkw 0x305f5bd801f6b600 0x0c17d6f6007dad80 0x20c1fffc003fff03 0x08307fff000fffc0

def z863 : W := mkw 0x0febbdfffc000000 0x03faef7fff000000 0x3c019ffffe000000 0x0f0067ffff800000

def z864 : W := mkw 0x32593acd7733736c 0x8c964eb35dccdcdb 0x3cc19ee3fe3838fe 0xcf3067b8ff8e0e3f

def z865 : W := mkw 0x1010020003fee8b4 0x4404008000ffba2d 0x03d0000001fff8fe 0xc0f40000007ffe3f

def z866 : W := mkw 0x0feffdfffc000000 0x03fbff7fff000000 0x2401fffc1e000000 0x09007fff07800000

def z867 : W := mkw 0x0529acef8c000000 0x014a6b3be3000000 0xb421ffff1e000000 0x2d087fffc7800000

def z868 : W := mkw 0xfee47e5d44971648 0x3fb91f975125c592 0x20007e1c00070701 0x08001f870001c1c0

def z869 : W := mkw 0x0fef7dddf4000000 0x03fbdf777d000000 0xfc2e7f1ffe000000 0x3f0b9fc7ff800000

def z870 : W := mkw 0x01028122ba48c8b4 0x4040a048ae92322d 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z871 : W := mkw 0x0ee47c5d74000000 0x03b91f175d000000 0x3c007e1ffe000000 0x0f001f87ff800000

def z872 : W := mkw 0x011b81a2bb68edb4 0xc046e068aeda3b6d 0xdfff81e3fff8ffff 0xf7ffe078fffe3fff

def z873 : W := mkw 0x04000a6c0c121200 0x0100029b03048480 0xa6f1fffc1e3fff03 0x29bc7fff078fffc0

def z874 : W := mkw 0x010b89eab8000000 0x0042e27aae000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z875 : W := mkw 0x400082220a1b5be1 0x100020888286d6f8 0x02d180e0003fffe3 0x80b46038000ffff8

def z876 : W := mkw 0x0306619576c5e56c 0xc0c198655db1795b 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z877 : W := mkw 0x011b81a2bb60e024 0x0046e068aed83809 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z878 : W := mkw 0x0fa0a427fe0949fc 0xc3e82909ff82527f 0x1c000003fe0000fc 0xc7000000ff80003f

def z879 : W := mkw 0x0420ac6f0c080880 0x01082b1bc3020220 0xb4e1ffff1e383802 0x2d387fffc78e0e00

def z880 : W := mkw 0xd0bdf607c5bf00d8 0x342f7d81f16fc036 0xffbfff1fffff00fc 0xffefffc7ffffc03f

def z881 : W := mkw 0xf4f99eea893a3a91 0x3d3e67baa24e8ea4 0x20c19ee000383802 0x083067b8000e0e00

def z882 : W := mkw 0x0ee4fc7f4c000000 0x03b93f1fd3000000 0x34007e1f1e000000 0x0d001f87c7800000

def z883 : W := mkw 0x0206411436c4c524 0x808190450db13149 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z884 : W := mkw 0x30545a5801f6b600 0x0c151696007dad80 0xa3f1fffc01ffff03 0x28fc7fff007fffc0

def z885 : W := mkw 0x00002a4d04121200 0x00000a9341048480 0xb6f1ffff1e3fff03 0x2dbc7fffc78fffc0

def z886 : W := mkw 0x40000200021b5be1 0x100000800086d6f8 0x82f181e0003fffe3 0xa0bc6078000ffff8

def z887 : W := mkw 0xd0bd760141b70048 0x342f5d80506dc012 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z888 : W := mkw 0x0feffdfffc40a000 0x03fbff7fff102800 0xfc6ffffffe00f802 0x3f1bffffff803e00

def z889 : W := mkw 0x3ffffdfffde4a400 0x0fffff7fff792900 0xfffffffffff8f802 0x3ffffffffffe3e00

def z890 : W := mkw 0x0deffdebf8000000 0x037bff7afe000000 0xfc2fffe3fe000000 0x3f0bfff8ff800000

def z891 : W := mkw 0x012ba5a3b8000000 0x004ae968ee000000 0xfc2fffe3fe000000 0x3f0bfff8ff800000

def z892 : W := mkw 0x40000200021b5be1 0x100000800086d6f8 0x82f0611c003fffe3 0xa0bc1847000ffff8

def z893 : W := mkw 0xd0100200037ae8b4 0x7404008000deba2d 0x03d0000001f8f8fe 0xc0f40000007e3e3f

def z894 : W := mkw 0xd0bdf603c1bf00d8 0x342f7d80f06fc036 0xfbffffe3e1fff8fe 0xfefffff8f87ffe3f

def z895 : W := mkw 0x00198202813a0090 0x00066080a04e8024 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z896 : W := mkw 0x001980228b68e8b4 0x40066008a2da3a2d 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z897 : W := mkw 0x0420ac6f0c080080 0x01082b1bc3020020 0xb6b1ffff1e3800e0 0xadac7fffc78e0038

def z898 : W := mkw 0xc4a0ae6f8e1b5bf1 0x31282b9be386d6fc 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z899 : W := mkw 0x0006611536c5c564 0x000198454db17159 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z900 : W := mkw 0x011b01a03b60e824 0x4046c0680ed83a09 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z901 : W := mkw 0x305f519031e4a404 0x0c17d4640c792901 0x490e0000e1c0001c 0x5243800038700007

def z902 : W := mkw 0x7010020003fffff5 0x5c04008000fffffd 0x03d0000001ffffff 0xc0f40000007fffff

def z903 : W := mkw 0x0206611576c5c56c 0x808198455db1715b 0xdfffe1ffffffffff 0xf7fff87fffffffff

def z904 : W := mkw 0x0624ec7f4c000000 0x01893b1fd3000000 0xb421ffff1e000000 0x2d087fffc7800000

def z905 : W := mkw 0x050209ec3e40e824 0x4140827b0f903a09 0x044001fc1e00f802 0x0110007f07803e00

def z906 : W := mkw 0x3ee47e5d44971748 0x8fb91f975125c5d2 0x20007e1c00070701 0x08001f870001c1c0

def z907 : W := mkw 0x00bdf403c1ad00d8 0x002f7d00f06b4036 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z908 : W := mkw 0x4420a4270e0949f5 0x51082909c382527d 0x140000031e0000fc 0xc5000000c780003f

def z909 : W := mkw 0x014f59f838000000 0x0053d67e0e000000 0xe42ffffc1e000000 0x390bffff07800000

def z910 : W := mkw 0x0ee47c7d4c000000 0x03b91f1f53000000 0x24007ffc1e000000 0x09001fff07800000

def z911 : W := mkw 0x503df60381bf00d0 0x140f7d80e06fc034 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z912 : W := mkw 0x011b0bc8b172b214 0x4046c2f22c5cac85 0xebfffffce1ffff1f 0x7affffff387fffc7

def z913 : W := mkw 0x0ffffdfffd202010 0x43ffff7fff480804 0xfc2ffffffe000000 0x3f0bffffff800000

def z914 : W := mkw 0x0000aa6f0e1b5be0 0x00002a9bc386d6f8 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z915 : W := mkw 0x011b81a2bb68e8b4 0x4046e068aeda3a2d 0xdfffe1ffffffffff 0xf7fff87fffffffff

def z916 : W := mkw 0x0fedfcffcc000000 0x03fb7f3ff3000000 0xb421ffff1e000000 0x2d087fffc7800000

def z917 : W := mkw 0x0420ac6f0c000000 0x01082b1bc3000000 0xb6f1ffff1e38f802 0x2dbc7fffc78e3e00

def z918 : W := mkw 0x0620ac6f7c000000 0x01882b1bdf000000 0xbc21fffffe000000 0x2f087fffff800000

def z919 : W := mkw 0x9ffffdfffda50058 0x27ffff7fff694016 0xff3fffffffc700fc 0xffcffffffff1c03f

def z920 : W := mkw 0x011b81a2bb2848b0 0x0046e068aeca122c 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z921 : W := mkw 0x747ff5b70fedede1 0x1d1ffd6dc3fb7b78 0x550e00031fc000e0 0x95438000c7f00038

def z922 : W := mkw 0xd01d720141bf00d8 0x34075c80506fc036 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z923 : W := mkw 0x00100200037afab4 0x4004008000debead 0x03d0000001ffffff 0xc0f40000007fffff

def z924 : W := mkw 0x40100200037be8f4 0x5004008000defa3d 0x03d0000001fff8fe 0xc0f40000007ffe3f

def z925 : W := mkw 0x7010020003ffffed 0x9c04008000fffffb 0x03d0000001ffffff 0xc0f40000007fffff

def z926 : W := mkw 0xd0adf603c0970048 0x342b7d80f025c012 0xfb3ffe03e1c700fc 0xfecfff80f871c03f

def z927 : W := mkw 0x305f5bd801f6b614 0x4c17d6f6007dad85 0xe3fffffc01ffff1f 0x78ffffff007fffc7

def z928 : W := mkw 0x40000200021b5be1 0x100000800086d6f8 0x00000000000707e1 0x800000000001c1f8

def z929 : W := mkw 0x0f4209fc3e40c024 0x03d0827f0f903009 0x040001fc1e00c000 0x0100007f07803000

def z930 : W := mkw 0x01adf423f8000000 0x006b7d08fe000000 0xfc2ffe03fe000000 0x3f0bff80ff800000

def z931 : W := mkw 0x0ffffdfffd68a894 0x43ffff7fff5a2a25 0xfdeffffffff8381e 0x7f7bfffffffe0e07

def z932 : W := mkw 0x44246e4d44971349 0x11091b935125c4d2 0x20007e1c00070701 0x08001f870001c1c0

def z933 : W := mkw 0x0fe67dfd7c000000 0x03f99f7f5f000000 0xfc2e7ffffe000000 0x3f0b9fffff800000

def z934 : W := mkw 0x75799eea893a3a91 0x5d5e67baa24e8ea4 0x20c19ee000383802 0x083067b8000e0e00

def z935 : W := mkw 0x4bcf5390f21b5be1 0x12f3d4e43c86d6f8 0x4ade0000e03fffe3 0x92b78000380ffff8

def z936 : W := mkw 0xd09d5200c1bf00d8 0x34275480306fc036 0xebbffe00e1ff00fc 0xfaefff80387fc03f

def z937 : W := mkw 0x10191a4801321200 0x04064692004c8480 0xa2f1fffc003fff03 0x28bc7fff000fffc0

def z938 : W := mkw 0xd0bd7601c1bf00d8 0x342f5d80706fc036 0x6b9e7e00e1ff00fc 0xdae79f80387fc03f

def z939 : W := mkw 0x4006431002dfdfe1 0x100190c400b7f7f8 0xc3fe611c01ffffe3 0xb0ff9847007ffff8

def z940 : W := mkw 0x0020a40704000000 0x00082901c1000000 0xb421ff1f1e000000 0x2d087fc7c7800000

def z941 : W := mkw 0xddf99eea893a1a91 0x377e67baa24e86a4 0x20c19ee000383802 0x083067b8000e0e00

def z942 : W := mkw 0x264209fc3e40ff25 0x8990827f0f903fc9 0x044001fc1e00ff03 0x0110007f07803fc0

def z943 : W := mkw 0x4feffdfffc010141 0x13fbff7fff004050 0xfc2ffffffe000000 0x3f0bffffff800000

def z944 : W := mkw 0x0fe9bceffc000000 0x03fa6f3bff000000 0xbc21fffffe000000 0x2f087fffff800000

def z945 : W := mkw 0x0206611576c5ed6c 0xc08198455db17b5b 0xdf7e611fffc7ffff 0xf7df9847fff1ffff

def z946 : W := mkw 0x020221057641c16c 0x808088415d90705b 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z947 : W := mkw 0x0ffffdfffd68a094 0x43ffff7fff5a2825 0xffbffffffff800fc 0xffeffffffffe003f

def z948 : W := mkw 0x0420ac6f0c000000 0x01082b1bc3000000 0x34019ee31e000000 0x0d0067b8c7800000

def z949 : W := mkw 0x60420bd8025bffe1 0x181082f60096fff8 0x02d001fc003fffe3 0x80b4007f000ffff8

def z950 : W := mkw 0x04008a6e0e1a5ba1 0x0100229b838696e8 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z951 : W := mkw 0x0faff5a7fc000000 0x03ebfd69ff000000 0xfc2fffe3fe000000 0x3f0bfff8ff800000

def z952 : W := mkw 0x0400086c0c000000 0x0100021b03000000 0xa421fffc1e000000 0x29087fff07800000

def z953 : W := mkw 0x4420ae6f0e1b5be1 0x11082b9bc386d6f8 0x24c1fffc1e3fff03 0x09307fff078fffc0

def z954 : W := mkw 0x411982a28b3b7bf1 0x504660a8a2cedefc 0x02d180e0003fffe3 0x80b46038000ffff8

def z955 : W := mkw 0x005f59d801e4a400 0x0017d67600792900 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z956 : W := mkw 0x76647e5d44971749 0x9d991f975125c5d2 0x20007e1c00070701 0x08001f870001c1c0

def z957 : W := mkw 0xd11b83a2b9bf00d8 0x3446e0e8ae6fc036 0xdfbf81e3ffff00fc 0xf7efe078ffffc03f

def z958 : W := mkw 0x0de9bcef8c000000 0x037a6f3be3000000 0x34019ee31e000000 0x0d0067b8c7800000

def z959 : W := mkw 0x0feffdfffc080890 0x43fbff7fff020224 0xfc2ffffffe000000 0x3f0bffffff800000

def z960 : W := mkw 0x4010020003fffffd 0xd004008000ffffff 0x03d0000001ffffff 0xc0f40000007fffff

def z961 : W := mkw 0xb2df5190f1e4a41c 0xacb7d4643c792907 0x490e0000e1c0001c 0x5243800038700007

def z962 : W := mkw 0x0002210536c5c56c 0x800088414db1715b 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z963 : W := mkw 0x70100200033b7be1 0x1c04008000cedef8 0x02d00000003fffe3 0x80b40000000ffff8

def z964 : W := mkw 0xd0bdf403c1ad00d8 0x342f7d00f06b4036 0xf92ffe03e1c000fc 0xfe4bff80f870003f

def z965 : W := mkw 0x42046215469f5fe9 0x9081188551a7d7fa 0x02d0601c003fffe3 0x80b41807000ffff8

def z966 : W := mkw 0x0feffdfffc840000 0x03fbff7fff210000 0xff3fffffffc70000 0x3fcffffffff1c000

def z967 : W := mkw 0x010281a23a48e8a4 0x4040a0688e923a29 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z968 : W := mkw 0x0feffdfffc408000 0x03fbff7fff102000 0xff3fffffffc0c000 0x3fcffffffff03000

def z969 : W := mkw 0x0feffdfffc850048 0x03fbff7fff214012 0xfc2ffffffe070000 0x3f0bffffff81c000

def z970 : W := mkw 0x0024e40340850048 0x00093900d0214012 0xfb3ffe03e1c700fc 0xfecfff80f871c03f

def z971 : W := mkw 0x011980a28b2868b0 0x40466028a2ca1a2c 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z972 : W := mkw 0x40000200021a5ba1 0x10000080008696e8 0x00c000000038ff03 0x00300000000e3fc0

def z973 : W := mkw 0x0206411072c4c42c 0x808190441cb1310b 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z974 : W := mkw 0x00044a5800961600 0x0001129600258580 0xa2f1fffc003fff03 0x28bc7fff000fffc0

def z975 : W := mkw 0x1ffffdfffda40000 0x07ffff7fff690000 0xfd2fffffffc00000 0x3f4bfffffff00000

def z976 : W := mkw 0x0fedfc7ffc000000 0x03fb7f1fff000000 0xfc2ffe1ffe000000 0x3f0bff87ff800000

def z977 : W := mkw 0xd2bb9716b77ac5b4 0xb4aee5c5addeb16d 0x24819f1c1e38c701 0x092067c7078e31c0

def z978 : W := mkw 0x043badef0d60a000 0x010eeb7bc3582800 0xf7ffffff1ff8f802 0x3dffffffc7fe3e00

def z979 : W := mkw 0x4420ac6f0c0900c0 0x11082b1bc3024030 0xb421ffff1e0000e0 0xad087fffc7800038

def z980 : W := mkw 0x0feffdfffc840400 0x03fbff7fff210100 0xfc2ffffffe070701 0x3f0bffffff81c1c0

def z981 : W := mkw 0x325f519031e4a404 0x8c97d4640c792901 0x410e000001c00000 0x1043800000700000

def z982 : W := mkw 0x0feffdfffc408400 0x03fbff7fff102100 0xfc2ffffffe00c701 0x3f0bffffff8031c0

def z983 : W := mkw 0x101f5b5801f69600 0x0407d6d6007da580 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z984 : W := mkw 0x0feffdfffcc58448 0x03fbff7fff316112 0xff3fffffffc7c7fd 0xffcffffffff1f1ff

def z985 : W := mkw 0xc0adf403c08d00d8 0x302b7d00f0234036 0xfb3ffe03e1c700fc 0xfecfff80f871c03f

def z986 : W := mkw 0x4420a4273e0949e5 0x11082909cf825279 0x1c000003fe0000fc 0xc7000000ff80003f

def z987 : W := mkw 0x4feff5b7fe0949e1 0x13fbfd6dff825278 0x5c0e0003fe0000e0 0x97038000ff800038

def z988 : W := mkw 0x0246795d74000000 0x00919e575d000000 0xfc2e7f1ffe000000 0x3f0b9fc7ff800000

def z989 : W := mkw 0x4feffdfffc0900c0 0x13fbff7fff024030 0xfc2ffffffe0000e0 0xbf0bffffff800038

def z990 : W := mkw 0xf0bdf603c1bf32d8 0x3c2f7d80f06fccb6 0xfbfffe03e1ff38fe 0xfeffff80f87fce3f

def z991 : W := mkw 0x4626e5377ecdcded 0x9189b94ddfb3737b 0x5d0e0003ffc000fc 0xd7438000fff0003f

def z992 : W := mkw 0x4620ae6f4e1b5be9 0x91882b9bd386d6fa 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z993 : W := mkw 0x0602097c3e40c524 0x8180825f0f903149 0x040001fc1e00c701 0x0100007f078031c0

def z994 : W := mkw 0xd0000200029f5be9 0x3400008000a7d6fa 0x02d00000003fffe3 0x80b40000000ffff8

def z995 : W := mkw 0xfdf99eea893a3290 0x3f7e67baa24e8ca4 0x20c19ee000383802 0x083067b8000e0e00

def z996 : W := mkw 0x005f59d80368e8b4 0x4017d67600da3a2d 0xe3fffffc01f8f8fe 0xf8ffffff007e3e3f

def z997 : W := mkw 0x0622ad7f3c000000 0x0188ab5fcf000000 0xb421ffff1e000000 0x2d087fffc7800000

def z998 : W := mkw 0xc0a0a603c21b5bf9 0x30282980f086d6fe 0x1ad00003e03fffff 0xc6b40000f80fffff

def z999 : W := mkw 0xd0b9960281bf00d8 0x342e6580a06fc036 0xfbbf9e03e1ff00fc 0xfeefe780f87fc03f

def z1000 : W := mkw 0x0202011436c5c56c 0x808080450db1715b 0xdf3e011fffc7c7fd 0xf7cf8047fff1f1ff

def z1001 : W := mkw 0x0522adef3c000000 0x0148ab7bcf000000 0xb421ffff1e000000 0x2d087fffc7800000

def z1002 : W := mkw 0x90bdf403c1a50058 0x242f7d00f0694016 0xfb3ffe03e1c700fc 0xfecfff80f871c03f

def z1003 : W := mkw 0x00adf423c8000000 0x002b7d08f2000000 0xfc2fffe3fe000000 0x3f0bfff8ff800000

def z1004 : W := mkw 0x0426ed7f0c000000 0x0109bb5fc3000000 0xf42fffff1e000000 0x3d0bffffc7800000

def z1005 : W := mkw 0x0f628dfe3c000000 0x03d8a37f8f000000 0x24019ffc1e000000 0x090067ff07800000

def z1006 : W := mkw 0x4420ae6f0c1b12c0 0x11082b9bc306c4b0 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z1007 : W := mkw 0x305f5bd831f6b604 0x0c17d6f60c7dad81 0xebfffffce1ffff1f 0x7affffff387fffc7

def z1008 : W := mkw 0x3f520bfc3df6b600 0x0fd482ff0f7dad80 0x07d001fc1fffff03 0x01f4007f07ffffc0

def z1009 : W := mkw 0x204f5bd80052b600 0x0813d6f60014ad80 0xe2fffffc003fff03 0x38bfffff000fffc0

def z1010 : W := mkw 0x0beff5b3f8000000 0x02fbfd6cfe000000 0xfc2fffe3fe000000 0x3f0bfff8ff800000

def z1011 : W := mkw 0x4000020002dfdfe1 0x1000008000b7f7f8 0x03d0000001ffffe3 0x80f40000007ffff8

def z1012 : W := mkw 0x011b0180b360e034 0x4046c0602cd8380d 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z1013 : W := mkw 0x4024660140970048 0x100919805025c012 0xfb3e7e03e1c700fc 0xfecf9f80f871c03f

def z1014 : W := mkw 0x0feffdfffc00000c 0x83fbff7fff000003 0xfc2ffffffe00001c 0x7f0bffffff800007

def z1015 : W := mkw 0x44208e6a0a1a5aa1 0x1108239a828696a8 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z1016 : W := mkw 0x00008a6a08121200 0x0000229a82048480 0xb6f1ffff1e3fff03 0x2dbc7fffc78fffc0

def z1017 : W := mkw 0x44000a680a1b5be1 0x1100029a0286d6f8 0x02d000e0003fffe3 0x80b40038000ffff8

def z1018 : W := mkw 0x40000200021b5bf5 0x500000800086d6fd 0x02d00000003fffff 0xc0b40000000fffff

def z1019 : W := mkw 0x0fa6ed7ffc000000 0x03e9bb5fff000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z1020 : W := mkw 0x0febbdffbc000000 0x03faef7fef000000 0xb421ffff1e000000 0x2d087fffc7800000

def z1021 : W := mkw 0x0eeffd5ff4000000 0x03bbff57fd000000 0xfc2fff1ffe000000 0x3f0bffc7ff800000

def z1022 : W := mkw 0x44000a6c0e1b5be1 0x1100029b0386d6f8 0xa6f1fffc1e3fffe3 0xa9bc7fff078ffff8

def z1023 : W := mkw 0x011b81a2b9282890 0x4046e068ae4a0a24 0xdfff81e3fff838fe 0xf7ffe078fffe0e3f

def z1024 : W := mkw 0x0deffdff8c000000 0x037bff7fe3000000 0xf42fffff1e000000 0x3d0bffffc7800000

def z1025 : W := mkw 0x0faff537fc000000 0x03ebfd4dff000000 0xfc2fff1ffe000000 0x3f0bffc7ff800000

def z1026 : W := mkw 0x0feffdfffc002800 0x43fbff7fff000a00 0xfc6ffffffe003802 0x3f1bffffff800e00

def z1027 : W := mkw 0x40002205061b5be1 0x100008814186d6f8 0x02d0601c003fffe3 0x80b41807000ffff8

def z1028 : W := mkw 0x0422ad6f3c000000 0x0108ab5bcf000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z1029 : W := mkw 0x0feffdfffc010148 0x83fbff7fff004052 0xfc2ffffffe000000 0x3f0bffffff800000

def z1030 : W := mkw 0x2ffffdfffd60b600 0x0bffff7fff582d80 0xfffffffffff8ff03 0x3ffffffffffe3fc0

def z1031 : W := mkw 0x1010020003f7c56c 0x8404008000fdf15b 0x0390000001ffc7fd 0xc0e40000007ff1ff

def z1032 : W := mkw 0xd0bdf603c1bf1ad9 0x342f7d80f06fc6b6 0xfbfffe03e1ff38fe 0xfeffff80f87fce3f

def z1033 : W := mkw 0xd010020003bf49f9 0x3404008000efd27e 0x0390000001ff00fc 0xc0e40000007fc03f

def z1034 : W := mkw 0x20400a5800121600 0x0810029600048580 0xa2f1fffc003fff03 0x28bc7fff000fffc0

def z1035 : W := mkw 0x40000200025bfbe5 0x500000800096fef9 0x02d00000003fffe3 0x80b40000000ffff8

def z1036 : W := mkw 0x325f5bd831f6b604 0x8c97d6f60c7dad81 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z1037 : W := mkw 0x0feffdfffc000500 0x83fbff7fff000140 0xfc2ffffffe000701 0x3f0bffffff8001c0

def z1038 : W := mkw 0x30520bd801f6b600 0x0c1482f6007dad80 0xa3f1fffc01ffff03 0x28fc7fff007fffc0

def z1039 : W := mkw 0x40000200025bdbe5 0x100000800096f6f9 0x03d0000001ffffff 0xc0f40000007fffff

def z1040 : W := mkw 0x0feffdfffc850548 0x83fbff7fff214152 0xff3fffffffc707fd 0xffcffffffff1c1ff

def z1041 : W := mkw 0x0de99ceab8000000 0x037a673aae000000 0x3c019ee3fe000000 0x0f0067b8ff800000

def z1042 : W := mkw 0x001b81a23b68e8a4 0x0006e0688eda3a29 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z1043 : W := mkw 0x000d5a4800121200 0x0003569200048480 0xe2fffffc003fff03 0x38bfffff000fffc0

def z1044 : W := mkw 0x4ea0ae6f4e1b5be1 0x13a82b9bd386d6f8 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z1045 : W := mkw 0x214209e83a40fa24 0x4850827a0e903e89 0x044001e01e00f802 0x0110007807803e00

def z1046 : W := mkw 0x4520ae6f8e1b5bf1 0x51482b9be386d6fc 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z1047 : W := mkw 0x0debbdefbc000000 0x037aef7bef000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z1048 : W := mkw 0x9ffffdfffde4841c 0xa7ffff7fff792107 0xfd2fffffffc0001c 0x7f4bfffffff00007

def z1049 : W := mkw 0x0fe47c7d7c000000 0x03f91f1f5f000000 0x24007e1c1e000000 0x09001f8707800000

def z1050 : W := mkw 0x004f59d830000000 0x0013d6760c000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z1051 : W := mkw 0xd1bdf623c9bf08d8 0x746f7d88f26fc236 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z1052 : W := mkw 0x01ab95a2b8000000 0x006ae568ae000000 0xfc2f9fe3fe000000 0x3f0be7f8ff800000

def z1053 : W := mkw 0x503df60341bf00c8 0x140f7d80d06fc032 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z1054 : W := mkw 0x30100200037afab4 0x4c04008000debead 0x03d0000001f8f8fe 0xc0f40000007e3e3f

def z1055 : W := mkw 0x0ffffdfffde4a41c 0xc3ffff7fff792907 0xfd2fffffffc0001c 0x7f4bfffffff00007

def z1056 : W := mkw 0x101f5bc801f6b200 0x0407d6f2007dac80 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z1057 : W := mkw 0x0fa0ac6ffc000000 0x03e82b1bff000000 0x3c019ee3fe000000 0x0f0067b8ff800000

def z1058 : W := mkw 0x4620a4274e0949e9 0x91882909d382527a 0x140000031e0000e0 0x85000000c7800038

def z1059 : W := mkw 0x2242095c3640d724 0x889082570d9035c9 0x0400011c1e00c701 0x01000047078031c0

def z1060 : W := mkw 0x0ffffdfffd60a014 0x43ffff7fff582805 0xfffffffffff8f81e 0x7ffffffffffe3e07

def z1061 : W := mkw 0x000080220a0848a0 0x0000200882821228 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z1062 : W := mkw 0x0fa9b427fc000000 0x03ea6d09ff000000 0x3c019e03fe000000 0x0f006780ff800000

def z1063 : W := mkw 0x204209d83240f624 0x081082760c903d89 0x044001fc1e00ff03 0x0110007f07803fc0

def z1064 : W := mkw 0x91bff5a3f9e4a01c 0x646ffd68fe792807 0xfd2fffe3ffc0001c 0x7f4bfff8fff00007

def z1065 : W := mkw 0xc6a0a427fe0949fd 0xb1a82909ff82527f 0x1c000003fe0000fc 0xc7000000ff80003f

def z1066 : W := mkw 0x0006610576c5c16c 0x000198415db1705b 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z1067 : W := mkw 0x0204601546854568 0x8081180551a1515a 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z1068 : W := mkw 0xd010020003bf41f8 0x3404008000efd07e 0x0390000001ffc7fd 0xc0e40000007ff1ff

def z1069 : W := mkw 0x001b81a28b68e8b0 0x0006e068a2da3a2c 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z1070 : W := mkw 0x0fe6fdff7c000000 0x03f9bf7fdf000000 0xb421ffff1e000000 0x2d087fffc7800000

def z1071 : W := mkw 0x4626cf7a78de9e8d 0x9189b3de9e37a7a3 0x69cf9ee0e1f8381e 0x5a73e7b8387e0e07

def z1072 : W := mkw 0x3010020003f6f624 0x0c04008000fdbd89 0x03d0000001ffffff 0xc0f40000007fffff

def z1073 : W := mkw 0x0000020002135360 0x000000800084d4d8 0x02d00000003fffe3 0x80b40000000ffff8

def z1074 : W := mkw 0x2feffdfffc003200 0x0bfbff7fff000c80 0xfc6ffffffe003802 0x3f1bffffff800e00

def z1075 : W := mkw 0xd0b9b603c13b00d8 0x342e6d80f04ec036 0xfbbf9e03e1f800fc 0xfeefe780f87e003f

def z1076 : W := mkw 0x00044a4800961200 0x0001129200258480 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z1077 : W := mkw 0x10100a4801b61200 0x04040292006d8480 0xa3f1fffc01ffff03 0x28fc7fff007fffc0

def z1078 : W := mkw 0x4620a4273e0949e5 0x91882909cf825279 0x140000031e0000e0 0x85000000c7800038

def z1079 : W := mkw 0x5010020003bf5be1 0x1404008000efd6f8 0x03d0000001ffffe3 0x80f40000007ffff8

def z1080 : W := mkw 0x305d5ad801f6b600 0x0c1756b6007dad80 0x23d1fefc01ffff03 0x08f47fbf007fffc0

def z1081 : W := mkw 0x0420ae6f0e1a5aa0 0x01082b9bc38696a8 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z1082 : W := mkw 0x2feffdfffc40a400 0x0bfbff7fff102900 0xfc2ffffffe000000 0x3f0bffffff800000

def z1083 : W := mkw 0x3010020003f7f760 0x0c04008000fdfdd8 0x03d0000001ffffe3 0x80f40000007ffff8

def z1084 : W := mkw 0x0fefddfefc000000 0x03fbf77fbf000000 0x6c0f9ffcfe000000 0x1b03e7ff3f800000

def z1085 : W := mkw 0x0ee67d5d74000000 0x03b99f575d000000 0x24007f1c1e000000 0x09001fc707800000

def z1086 : W := mkw 0x04202c4d04000000 0x01080b1341000000 0xb4207f1f1e000000 0x2d081fc7c7800000

def z1087 : W := mkw 0xb0df5bd881f6b610 0x2c37d6f6207dad84 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z1088 : W := mkw 0x0ee6fd7f7c000000 0x03b9bf5fdf000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z1089 : W := mkw 0x0439ac6f8d280090 0x010e6b1be34a0024 0xffbffffffff800fc 0xffeffffffffe003f

def z1090 : W := mkw 0xc0a4e603c09f00d8 0x30293980f027c036 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z1091 : W := mkw 0x9ffffdfffd200010 0x27ffff7fff480004 0xfc2ffffffe000000 0x3f0bffffff800000

def z1092 : W := mkw 0x0f6ffdff3c000000 0x03dbff7fcf000000 0xf42fffff1e000000 0x3d0bffffc7800000

def z1093 : W := mkw 0x000b0bc800121200 0x0002c2f200048480 0xe2fffffc003fff03 0x38bfffff000fffc0

def z1094 : W := mkw 0x0000284d04000000 0x00000a1341000000 0xb421ffff1e000000 0x2d087fffc7800000

def z1095 : W := mkw 0x0feffdfffc408004 0x03fbff7fff102001 0xfd2fffffffc0001c 0x7f4bfffffff00007

def z1096 : W := mkw 0x325f5bd871f6b600 0x0c97d6f61c7dad80 0xebfffffce1ffff03 0x3affffff387fffc0

def z1097 : W := mkw 0x000d700140850048 0x00035c0050214012 0xfb3ffe03e1c700fc 0xfecfff80f871c03f

def z1098 : W := mkw 0x4ea0a4274e0949e1 0x13a82909d3825278 0x140000031e0000e0 0x85000000c7800038

def z1099 : W := mkw 0x4520a4278e0949f1 0x51482909e382527c 0x140000031e0000e0 0x85000000c7800038

def z1100 : W := mkw 0x0000200506014160 0x0000080141805058 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z1101 : W := mkw 0x0f4b19fc3c000000 0x03d2c67f0f000000 0x24019ffc1e000000 0x090067ff07800000

def z1102 : W := mkw 0x20400ac800123200 0x081002b200048c80 0xa2f1fffc003fff03 0x28bc7fff000fffc0

def z1103 : W := mkw 0x40adf603c09f00c8 0x102b7d80f027c032 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z1104 : W := mkw 0x0defddfab8000000 0x037bf77eae000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z1105 : W := mkw 0xdffffdfffdad00d8 0x37ffff7fff6b4036 0xfd2fffffffc000fc 0xff4bfffffff0003f

def z1106 : W := mkw 0x311b83a2b9f6b600 0x0c46e0e8ae7dad80 0xdfff81e3ffffff03 0x37ffe078ffffffc0

def z1107 : W := mkw 0x00a4740140850048 0x00291d0050214012 0xfb3e7e03e1c700fc 0xfecf9f80f871c03f

def z1108 : W := mkw 0xd0bdf603c1bf00d8 0x342f7d80f06fc036 0xfbbfff1fe1ffc7fd 0xfeefffc7f87ff1ff

def z1109 : W := mkw 0xd19f5380f3ffe8fc 0x7467d4e03cfffa3f 0x4bde0000e1fff8fe 0xd2f78000387ffe3f

def z1110 : W := mkw 0xd0bdf603c1bf00d8 0x342f7d80f06fc036 0x798f9e03e1f800fc 0xde63e780f87e003f

def z1111 : W := mkw 0x401b0380037bfbe1 0x1006c0e000defef8 0xc3ff81e001ffffe3 0xb0ffe078007ffff8

def z1112 : W := mkw 0x09db91a2bb68e8b4 0x4276e468aeda3a2d 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z1113 : W := mkw 0x0206695d74000000 0x00819a575d000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z1114 : W := mkw 0x4000020002135b61 0x100000800084d6d8 0x004000000007ff03 0x001000000001ffc0

def z1115 : W := mkw 0xd6a47e5d44971749 0xb5a91f975125c5d2 0x20007e1c00070701 0x08001f870001c1c0

def z1116 : W := mkw 0x011b81a2b968a090 0x0046e068ae5a2824 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z1117 : W := mkw 0x00000a680a125a20 0x0000029a02849688 0xa6f1fffc1e3fff03 0x29bc7fff078fffc0

def z1118 : W := mkw 0x0004600546c5c56c 0x8001180151b1715b 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z1119 : W := mkw 0x0202095c3640d724 0x808082570d9035c9 0x044001fc1e00ff03 0x0110007f07803fc0

def z1120 : W := mkw 0xd0bdf623c9bf08d8 0x342f7d88f26fc236 0xfbfffee3e1ff38fe 0xfeffffb8f87fce3f

def z1121 : W := mkw 0x0febbdeffc000000 0x03faef7bff000000 0xfc2f9fe3fe000000 0x3f0be7f8ff800000

def z1122 : W := mkw 0x052b8deab8000000 0x014ae37aae000000 0xfc2f9fe3fe000000 0x3f0be7f8ff800000

def z1123 : W := mkw 0xc4a0ae6f4e1b5be9 0x31282b9bd386d6fa 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z1124 : W := mkw 0x3010020003f6ff21 0x0c04008000fdbfc8 0x03d0000001ffff03 0x00f40000007fffc0

def z1125 : W := mkw 0x0feffdfffc000014 0x43fbff7fff000005 0xfc2ffffffe00001c 0x7f0bffffff800007

def z1126 : W := mkw 0x30000a4800961600 0x0c00029200258580 0xa2f1fffc003fff03 0x28bc7fff000fffc0

def z1127 : W := mkw 0x042badef0c000000 0x010aeb7bc3000000 0xf42fffff1e000000 0x3d0bffffc7800000

def z1128 : W := mkw 0x2f4209fc3e40fe24 0x4bd0827f0f903f89 0x044001fc1e00ff03 0x0110007f07803fc0

def z1129 : W := mkw 0xc0b9a603c13b00d8 0x302e6980f04ec036 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z1130 : W := mkw 0x031b81b2bb68ecb4 0xc0c6e06caeda3b2d 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z1131 : W := mkw 0x44a0a427ce0949e1 0x11282909f3825278 0x1c000003fe0000e0 0x87000000ff800038

def z1132 : W := mkw 0x44202e4d06135361 0x11080b934184d4d8 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z1133 : W := mkw 0x0fabadeffc000000 0x03eaeb7bff000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z1134 : W := mkw 0x0226e51774000000 0x0089b945dd000000 0xfc2fff1ffe000000 0x3f0bffc7ff800000

def z1135 : W := mkw 0x0ee47c5d44000000 0x03b91f1751000000 0xb4207f1f1e000000 0x2d081fc7c7800000

def z1136 : W := mkw 0x3246711576c5c56c 0x8c919c455db1715b 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z1137 : W := mkw 0x0feffdfffc840008 0x03fbff7fff210002 0xfd2fffffffc0001c 0x7f4bfffffff00007

def z1138 : W := mkw 0x0feffdfffc000000 0x03fbff7fff000000 0x7c0e7e1ffe000000 0x1f039f87ff800000

def z1139 : W := mkw 0x00adf407c4000000 0x002b7d01f1000000 0xfc2fff1ffe000000 0x3f0bffc7ff800000

def z1140 : W := mkw 0x3ffffdfffde4b600 0x0fffff7fff792d80 0xfd6fffffffc0ff03 0x3f5bfffffff03fc0

def z1141 : W := mkw 0xf010020003fffefc 0x7c04008000ffffbf 0x03d0000001ffffff 0xc0f40000007fffff

def z1142 : W := mkw 0x20464bd800d6b600 0x081192f60035ad80 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z1143 : W := mkw 0x0000886a08000000 0x0000221a82000000 0xb421ffff1e000000 0x2d087fffc7800000

def z1144 : W := mkw 0xd0bdf603c1bf28d8 0x742f7d80f06fca36 0xfbfffe03e1ff38fe 0xfeffff80f87fce3f

def z1145 : W := mkw 0x0ac6711576c5c56c 0x82b19c455db1715b 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z1146 : W := mkw 0x0feffdfffc001301 0x03fbff7fff0004c0 0xfc2ffffffe000701 0x3f0bffffff8001c0

def z1147 : W := mkw 0x0beff597f4000000 0x02fbfd65fd000000 0xfc2fff1ffe000000 0x3f0bffc7ff800000

def z1148 : W := mkw 0x305f5bd801f6b600 0x0c17d6f6007dad80 0xfbffffffe1ffffff 0xfefffffff87fffff

def z1149 : W := mkw 0x453b85a2bb68e8b5 0x514ee168aeda3a2d 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z1150 : W := mkw 0xf4e47e5d44971749 0x3d391f975125c5d2 0x20007e1c00070701 0x08001f870001c1c0

def z1151 : W := mkw 0xd0bdd60281be0090 0x342f7580a06f8024 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z1152 : W := mkw 0x001b8182b368e0b4 0x0006e060acda382d 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z1153 : W := mkw 0x000201003240c024 0x000080400c903009 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z1154 : W := mkw 0x0eef7ddd74000000 0x03bbdf775d000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z1155 : W := mkw 0x325f519071e4a400 0x0c97d4641c792900 0x490e0000e1c00000 0x1243800038700000

def z1156 : W := mkw 0x40000200025bdfe5 0x900000800096f7f9 0x02d00000003fffe3 0x80b40000000ffff8

def z1157 : W := mkw 0x0420ac6f0e0949e0 0x01082b1bc3825278 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z1158 : W := mkw 0xd2bdf613c1bf04d8 0xb4af7d84f06fc136 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z1159 : W := mkw 0x00190ac801323200 0x000642b2004c8c80 0xa2f1fffc003fff03 0x28bc7fff000fffc0

def z1160 : W := mkw 0x4da0a4278e0949e1 0x13682909e3825278 0x140000031e0000e0 0x85000000c7800038

def z1161 : W := mkw 0x70000200029f5fe1 0x1c00008000a7d7f8 0x02d00000003fffe3 0x80b40000000ffff8

def z1162 : W := mkw 0x056ffdffbc000000 0x015bff7fef000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z1163 : W := mkw 0x06affd7ffc000000 0x01abff5fff000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z1164 : W := mkw 0xc4a0a4274e0949e9 0x31282909d382527a 0x140000031e0000e0 0x85000000c7800038

def z1165 : W := mkw 0x050209e83a40fa25 0x4140827a0e903e89 0x044001e01e00f802 0x0110007807803e00

def z1166 : W := mkw 0x44a0ae6fce1b5be1 0x11282b9bf386d6f8 0xbef1fffffe3fffe3 0xafbc7fffff8ffff8

def z1167 : W := mkw 0x2feffdfffc001600 0x0bfbff7fff000580 0xfc2ffffffe000701 0x3f0bffffff8001c0

def z1168 : W := mkw 0x39df5bd881f6b600 0x0e77d6f6207dad80 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z1169 : W := mkw 0x0fefddfaf8000000 0x03fbf77ebe000000 0xfc2f9fe3fe000000 0x3f0be7f8ff800000

def z1170 : W := mkw 0xd010020003bf48fc 0x7404008000efd23f 0x0390000001ff00fc 0xc0e40000007fc03f

def z1171 : W := mkw 0x05affdeffc000000 0x016bff7bff000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z1172 : W := mkw 0x00491ac800121200 0x001246b200048480 0xa2f1fffc003fff03 0x28bc7fff000fffc0

def z1173 : W := mkw 0xbbdf5190f1e4a418 0x2ef7d4643c792906 0x490e0000e1c0001c 0x5243800038700007

def z1174 : W := mkw 0x0feff5b7fc000000 0x03fbfd6dff000000 0xfc2ffe03fe000000 0x3f0bff80ff800000

def z1175 : W := mkw 0x101d520001b60000 0x04075480006d8000 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z1176 : W := mkw 0x40100200033b7bf1 0x5004008000cedefc 0x02d00000003fffe3 0x80b40000000ffff8

def z1177 : W := mkw 0x00000a4800d69600 0x000002920035a580 0xa3f1fffc01ffff03 0x28fc7fff007fffc0

def z1178 : W := mkw 0x0ffffdfffd68a090 0x03ffff7fff5a2824 0xfffffffffff8f8fe 0xfffffffffffe3e3f

def z1179 : W := mkw 0x40100200033b5bf1 0x1004008000ced6fc 0x03d0000001ffffff 0xc0f40000007fffff

def z1180 : W := mkw 0x0624ec7f4c850548 0x81893b1fd3214152 0xb421ffff1e070701 0x2d087fffc781c1c0

def z1181 : W := mkw 0x0fe6fdfffc000000 0x03f9bf7fff000000 0x3c007ffffe000000 0x0f001fffff800000

def z1182 : W := mkw 0x0eeffdff4c000000 0x03bbff7fd3000000 0xf42fffff1e000000 0x3d0bffffc7800000

def z1183 : W := mkw 0x00020bc80052b200 0x000082f20014ac80 0xa2f1fffc003fff03 0x28bc7fff000fffc0

def z1184 : W := mkw 0x000201003240c024 0x000080400c903009 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z1185 : W := mkw 0x90bdf403c1ac0098 0x242f7d00f06b0026 0xfbbffe03e1f800fc 0xfeefff80f87e003f

def z1186 : W := mkw 0x0006611172c5c46c 0x000198445cb1711b 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z1187 : W := mkw 0xd1bb97a2bb7ae8b4 0x746ee5e8aedeba2d 0x24c19fe01e38f802 0x093067f8078e3e00

def z1188 : W := mkw 0x3b5f519031e4a400 0x0ed7d4640c792900 0x410e000001c00000 0x1043800000700000

def z1189 : W := mkw 0x0420ac6f0c001200 0x01082b1bc3000480 0xb461ffff1e00ff03 0x2d187fffc7803fc0

def z1190 : W := mkw 0x00064b5800121200 0x000192d600048480 0xe2fffffc003fff03 0x38bfffff000fffc0

def z1191 : W := mkw 0xd010020003bf41fc 0xb404008000efd07f 0x0390000001ff00fc 0xc0e40000007fc03f

def z1192 : W := mkw 0x0462adff0c000000 0x0118ab7fc3000000 0xb421ffff1e000000 0x2d087fffc7800000

def z1193 : W := mkw 0x020661157641c164 0x008198455d907059 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z1194 : W := mkw 0x40100200037bfbe1 0x1004008000defef8 0x03d0000001ffffe3 0x80f40000007ffff8

def z1195 : W := mkw 0xb2df5bd8f1f6b61c 0xacb7d6f63c7dad87 0xebfffffce1ffff1f 0x7affffff387fffc7

def z1196 : W := mkw 0x3ffffdfffde4a40c 0x8fffff7fff792903 0xfd2fffffffc0001c 0x7f4bfffffff00007

def z1197 : W := mkw 0x4420ac6f0c010141 0x11082b1bc3004050 0xb421ffff1e000000 0x2d087fffc7800000

def z1198 : W := mkw 0x105f5bd801b61200 0x0417d6f6006d8480 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z1199 : W := mkw 0x40000200021a5aa1 0x10000080008696a8 0x02d000000038f8e2 0x80b40000000e3e38

def z1200 : W := mkw 0x0d4209e83a40e824 0x4350827a0e903a09 0x044001e01e00f802 0x0110007807803e00

def z1201 : W := mkw 0x442086220a1b5be1 0x110821888286d6f8 0x02d00000003fffe3 0x80b40000000ffff8

def z1202 : W := mkw 0x4da0ae6f8e1b5be1 0x13682b9be386d6f8 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z1203 : W := mkw 0x0fe2adfffc000000 0x03f8ab7fff000000 0xbc21fffffe000000 0x2f087fffff800000

def z1204 : W := mkw 0x4720a427fe0949fd 0xd1c82909ff82527f 0x1c000003fe0000fc 0xc7000000ff80003f

def z1205 : W := mkw 0xf0fdf613c1bf04d8 0x3c3f7d84f06fc136 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z1206 : W := mkw 0xf010020003fffff9 0x3c04008000fffffe 0x03d0000001ffffff 0xc0f40000007fffff

def z1207 : W := mkw 0x335f5190f1e4a41c 0xccd7d4643c792907 0x490e0000e1c0001c 0x5243800038700007

def z1208 : W := mkw 0x011201a03b68e8b4 0x404480680eda3a2d 0xdffe01e3fff8f8fe 0xf7ff8078fffe3e3f

def z1209 : W := mkw 0x0bcf79ddf4000000 0x02f3de777d000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z1210 : W := mkw 0x004f59d802c5c56c 0x8013d67600b1715b 0xe33ffffc01c7c7fd 0xf8cfffff0071f1ff

def z1211 : W := mkw 0x004f79dd04000000 0x0013de7741000000 0xf42fffff1e000000 0x3d0bffffc7800000

def z1212 : W := mkw 0x0feffdfffc001a01 0x03fbff7fff000680 0xfc6ffffffe003802 0x3f1bffffff800e00

def z1213 : W := mkw 0xd0bdf603c13a0090 0x342f7d80f04e8024 0xfbbffe03e1f800fc 0xfeefff80f87e003f

def z1214 : W := mkw 0x00bdf403c368e8b4 0x402f7d00f0da3a2d 0xfbfffe03e1f8f8fe 0xfeffff80f87e3e3f

def z1215 : W := mkw 0x0ce0bc6f0c000000 0x03382f1bc3000000 0xb421ffff1e000000 0x2d087fffc7800000

def z1216 : W := mkw 0x3bdf5bd8f1f6b60c 0x8ef7d6f63c7dad83 0xebfffffce1ffff1f 0x7affffff387fffc7

def z1217 : W := mkw 0x0f6badffbc000000 0x03daeb7fef000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z1218 : W := mkw 0xcfeffdfffc8d00d8 0x33fbff7fff234036 0xff3fffffffc700fc 0xffcffffffff1c03f

def z1219 : W := mkw 0x0feffdfffcc4840c 0x83fbff7fff312103 0xff3fffffffc7c71d 0x7fcffffffff1f1c7

def z1220 : W := mkw 0xd0bdf623c9bf00d8 0x342f7d88f26fc036 0xffbfffe3ffff00fc 0xffeffff8ffffc03f

def z1221 : W := mkw 0x4420ae6f8e1b5bf1 0x11082b9be386d6fc 0xbef1fffffe3fffff 0xefbc7fffff8fffff

def z1222 : W := mkw 0x020f711574000000 0x0083dc455d000000 0xfc2fff1ffe000000 0x3f0bffc7ff800000

def z1223 : W := mkw 0x0feffdfffc010140 0x03fbff7fff004050 0xfc2ffffffe070701 0x3f0bffffff81c1c0

def z1224 : W := mkw 0x001281223b68e8b4 0x4004a0488eda3a2d 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z1225 : W := mkw 0xb1df5190f1e4a41c 0x6c77d4643c792907 0x490e0000e1c0001c 0x5243800038700007

def z1226 : W := mkw 0x001dd00281280090 0x00077400a04a0024 0xfbbffe03e1f800fc 0xfeefff80f87e003f

def z1227 : W := mkw 0x0426ed7f0cc48400 0x0109bb5fc3312100 0xf73fffff1fc7c701 0x3dcfffffc7f1f1c0

def z1228 : W := mkw 0x10199202813a0090 0x04066480a04e8024 0xfbbf9e03e1f800fc 0xfeefe780f87e003f

def z1229 : W := mkw 0x0fefddfebc000000 0x03fbf77faf000000 0xe42ffffc1e000000 0x390bffff07800000

def z1230 : W := mkw 0xd216631575bf00d8 0x348598c55d6fc036 0xdfbe611fffff00fc 0xf7ef9847ffffc03f

def z1231 : W := mkw 0xd010020003ffdffd 0xb404008000fff7ff 0x03d0000001ffffff 0xc0f40000007fffff

def z1232 : W := mkw 0x909d7201c1b70058 0x24275c80706dc016 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z1233 : W := mkw 0x453ba5a7bf69e9f5 0x514ee969efda7a7d 0x5d0e0003ffc000fc 0xd7438000fff0003f

def z1234 : W := mkw 0x0b5b81b2bb68e8b4 0x42d6e06caeda3a2d 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z1235 : W := mkw 0x3feffdfffc840400 0x0ffbff7fff210100 0xfc2ffffffe000000 0x3f0bffffff800000

def z1236 : W := mkw 0x4420ae6f0c1a1a81 0x11082b9bc30686a0 0xb6f1ffff1e3fff03 0x2dbc7fffc78fffc0

def z1237 : W := mkw 0x0206611576c4c424 0x008198455db13109 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z1238 : W := mkw 0x4df99eea893a3a91 0x537e67baa24e8ea4 0x20c19ee000383802 0x083067b8000e0e00

def z1239 : W := mkw 0x0420ae6f0e135360 0x01082b9bc384d4d8 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z1240 : W := mkw 0x00b9940281280090 0x002e6500a04a0024 0xfbbf9e03e1f800fc 0xfeefe780f87e003f

def z1241 : W := mkw 0x3ffffdfffde4a400 0x0fffff7fff792900 0xff3fffffffc7c701 0x3fcffffffff1f1c0

def z1242 : W := mkw 0x4420ae6f0e1b5bf5 0x51082b9bc386d6fd 0xb6f1ffff1e3fffff 0xedbc7fffc78fffff

def z1243 : W := mkw 0x4620a4277e0949e1 0x11882909df825278 0x1c000003fe0000e0 0x87000000ff800038

def z1244 : W := mkw 0x0da0ac6f8c000000 0x03682b1be3000000 0xb421ffff1e000000 0x2d087fffc7800000

def z1245 : W := mkw 0x04002a6d0e135b61 0x01000a9b4384d6d8 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z1246 : W := mkw 0x3bdf5190f1e4a414 0x4ef7d4643c792905 0x490e0000e1c0001c 0x5243800038700007

def z1247 : W := mkw 0xd2bdf617c5bf00d8 0x34af7d85f16fc036 0xfbbffe1fe1ff00fc 0xfeefff87f87fc03f

def z1248 : W := mkw 0x0006411032c5c56c 0x800190440cb1715b 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z1249 : W := mkw 0x44202605061b5be1 0x110809814186d6f8 0x02d00000003fffe3 0x80b40000000ffff8

def z1250 : W := mkw 0x0feffdfffcc58548 0x83fbff7fff316152 0xff3fffffffc7c701 0x3fcffffffff1f1c0

def z1251 : W := mkw 0x205b0bd80172b600 0x0816c2f6005cad80 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z1252 : W := mkw 0xdfb0a627fdbf00d8 0x37ec2989ff6fc036 0x1f900003ffff00fc 0xc7e40000ffffc03f

def z1253 : W := mkw 0xf1f99eea893a3a90 0x7c7e67baa24e8ea4 0x20c19ee000383802 0x083067b8000e0e00

def z1254 : W := mkw 0x234209fc3e40ff24 0xc8d0827f0f903fc9 0x044001fc1e00ff03 0x0110007f07803fc0

def z1255 : W := mkw 0x9ffffdfffde4a01c 0x67ffff7fff792807 0xfd2fffffffc0001c 0x7f4bfffffff00007

def z1256 : W := mkw 0xcfa0a427fe0949f9 0x33e82909ff82527e 0x1c000003fe0000fc 0xc7000000ff80003f

def z1257 : W := mkw 0x04effdffcc000000 0x013bff7ff3000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z1258 : W := mkw 0x40008a6a0a1b5be1 0x1000229a8286d6f8 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z1259 : W := mkw 0x40008202021b5be1 0x100020808086d6f8 0x92f18003003fffe3 0xa4bc6000c00ffff8

def z1260 : W := mkw 0xd29f5310f3ffc5fc 0xb4a7d4c43cfff17f 0x4b9e0000e1ffc7fd 0xd2e78000387ff1ff

def z1261 : W := mkw 0xc420ae6f0e1b5bf9 0x31082b9bc386d6fe 0xb6f1ffff1e3fffff 0xedbc7fffc78fffff

def z1262 : W := mkw 0x4020ae6b0a1b5ae0 0x10082b9ac286d6b8 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z1263 : W := mkw 0x0f66edff7c000000 0x03d9bb7fdf000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z1264 : W := mkw 0x347ffdff0de4a400 0x0d1fff7fc3792900 0xf52fffff1fc00000 0x3d4bffffc7f00000

def z1265 : W := mkw 0x0ffffdfffd280090 0x03ffff7fff4a0024 0xfcaffffffe380000 0x3f2bffffff8e0000

def z1266 : W := mkw 0x0fe99ceebc000000 0x03fa673baf000000 0x24019ee01e000000 0x090067b807800000

def z1267 : W := mkw 0x0ffffdfffdad00d8 0x03ffff7fff6b4036 0xffbfffffffff00fc 0xffefffffffffc03f

def z1268 : W := mkw 0x001b01803368e8b4 0x4006c0600cda3a2d 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z1269 : W := mkw 0x705f539003ffffe1 0x1c17d4e400fffff8 0x43de000001ffffe3 0x90f78000007ffff8

def z1270 : W := mkw 0x00190a4801321200 0x00064292004c8480 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z1271 : W := mkw 0x0fedfcfffc000000 0x03fb7f3fff000000 0x3c01fefffe000000 0x0f007fbfff800000

def z1272 : W := mkw 0x3bdf5190f1e4a40c 0x8ef7d4643c792903 0x490e0000e1c0001c 0x5243800038700007

def z1273 : W := mkw 0x00445a5800121200 0x0011169600048480 0xa2f1fffc003fff03 0x28bc7fff000fffc0

def z1274 : W := mkw 0xd09d5200c3bf5bf9 0x3427548030efd6fe 0x4bde0000e1ffffff 0xd2f78000387fffff

def z1275 : W := mkw 0xd0100200033b5bf1 0x3404008000ced6fc 0x02d00000003fffe3 0x80b40000000ffff8

def z1276 : W := mkw 0x4f20a4273e0949e1 0x13c82909cf825278 0x140000031e0000e0 0x85000000c7800038

def z1277 : W := mkw 0x40002a4d061b5be1 0x10000a934186d6f8 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z1278 : W := mkw 0x215b81b2bb68ecb4 0x4856e06caeda3b2d 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z1279 : W := mkw 0x0f622dfd3c000000 0x03d88b7f4f000000 0x24007ffc1e000000 0x09001fff07800000

def z1280 : W := mkw 0x40000200021b5be1 0x100000800086d6f8 0x00c00000003838e2 0x80300000000e0e38

def z1281 : W := mkw 0x4420ac6f0c080881 0x11082b1bc3020220 0xb421ffff1e000000 0x2d087fffc7800000

def z1282 : W := mkw 0x01bb95a2bb68e8b4 0x406ee568aeda3a2d 0xffff9fe3fff8f8fe 0xffffe7f8fffe3e3f

def z1283 : W := mkw 0x40198202833b5bf1 0x10066080a0ced6fc 0xdbff8003e1ffffff 0xf6ffe000f87fffff

def z1284 : W := mkw 0x0039a40381280090 0x000e6900e04a0024 0xfbbffe03e1f800fc 0xfeefff80f87e003f

def z1285 : W := mkw 0x301d5a4801f6b600 0x0c075692007dad80 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z1286 : W := mkw 0x40000200021b49e1 0x100000800086d278 0x02900000003f00e0 0x80a40000000fc038

def z1287 : W := mkw 0x315fd9fab9e4a414 0x4c57f67eae792905 0xfd2fffffffc0001c 0x7f4bfffffff00007

def z1288 : W := mkw 0xd0bdf603c1bf13d9 0x342f7d80f06fc4f6 0xfbbffe03e1ff07fd 0xfeefff80f87fc1ff

def z1289 : W := mkw 0x04208c6e0c000000 0x0108231b83000000 0x24019ffc1e000000 0x090067ff07800000

def z1290 : W := mkw 0x2feffdfffcc4b600 0x0bfbff7fff312d80 0xff7fffffffc7ff03 0x3fdffffffff1ffc0

def z1291 : W := mkw 0x02effddff4000000 0x00bbff77fd000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z1292 : W := mkw 0x001f4bd801f6b600 0x0007d2f6007dad80 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z1293 : W := mkw 0x00020b5800529600 0x000082d60014a580 0xa2f1fffc003fff03 0x28bc7fff000fffc0

def z1294 : W := mkw 0x03aff5b7fc000000 0x00ebfd6dff000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z1295 : W := mkw 0xdebdf607c5bf00d8 0x37af7d81f16fc036 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z1296 : W := mkw 0x020460157685456c 0x808118055da1515b 0xdf3e601fffc707fd 0xf7cf9807fff1c1ff

def z1297 : W := mkw 0x010b81a2ba48c8a4 0x0042e068ae923229 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z1298 : W := mkw 0xdee47e5d44971349 0x37b91f975125c4d2 0x20007e1c00070701 0x08001f870001c1c0

def z1299 : W := mkw 0x00adf403c0000000 0x002b7d00f0000000 0xfb3ffe03e1c000fc 0xfecfff80f870003f

def z1300 : W := mkw 0x04a9bc6f8c000000 0x012a6f1be3000000 0xb421ffff1e000000 0x2d087fffc7800000

def z1301 : W := mkw 0xb0df5bd841f6b608 0x2c37d6f6107dad82 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z1302 : W := mkw 0x004f5bd800d69600 0x0013d6f60035a580 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z1303 : W := mkw 0x0feffdfffc010040 0x03fbff7fff004010 0xfe3ffffffe0700e0 0xbf8fffffff81c038

def z1304 : W := mkw 0x0f20ac6f3c000000 0x03c82b1bcf000000 0xb421ffff1e000000 0x2d087fffc7800000

def z1305 : W := mkw 0x0de99cee8c000000 0x037a673ba3000000 0x24019ffc1e000000 0x090067ff07800000

def z1306 : W := mkw 0x305f5bd831f6b600 0x0c17d6f60c7dad80 0xffffffffffffff03 0x3fffffffffffffc0

def z1307 : W := mkw 0x0602095c3640d725 0x818082570d9035c9 0x0400011c1e00c701 0x01000047078031c0

def z1308 : W := mkw 0x3df99eea893a3a90 0x4f7e67baa24e8ea4 0x20c19ee000383802 0x083067b8000e0e00

def z1309 : W := mkw 0x92bff517f5e4841c 0xa4affd45fd792107 0xfd2fff1fffc0001c 0x7f4bffc7fff00007

def z1310 : W := mkw 0x070209fc3e40ff25 0xc1c0827f0f903fc9 0x044001fc1e00ff03 0x0110007f07803fc0

def z1311 : W := mkw 0xd1bdf6a3c9bf00d8 0x346f7da8f26fc036 0xfbbffee3e1ff00fc 0xfeefffb8f87fc03f

def z1312 : W := mkw 0xc420a4270e0949f9 0x31082909c382527e 0x140000031e0000fc 0xc5000000c780003f

def z1313 : W := mkw 0x315f5190b1e4a400 0x0c57d4642c792900 0x490e0000e1c00000 0x1243800038700000

def z1314 : W := mkw 0x0420ac6f0c000000 0x01082b1bc3000000 0xb631ffff1e07c701 0x2d8c7fffc781f1c0

def z1315 : W := mkw 0x0ffffdfffd282890 0x43ffff7fff4a0a24 0xfffffffffff838fe 0xfffffffffffe0e3f

def z1316 : W := mkw 0x30401a4800121200 0x0c10069200048480 0xa2f1fffc003fff03 0x28bc7fff000fffc0

def z1317 : W := mkw 0x0feffdfffc080090 0x03fbff7fff020024 0xfc2ffffffe0000fc 0xff0bffffff80003f

def z1318 : W := mkw 0x0dbb85a2bb68e8b4 0x436ee168aeda3a2d 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z1319 : W := mkw 0xc5a0a427fe0949fd 0x71682909ff82527f 0x1c000003fe0000fc 0xc7000000ff80003f

def z1320 : W := mkw 0x0b46619576c5c56c 0x82d198655db1715b 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z1321 : W := mkw 0x3010020003fffffc 0xcc04008000ffffff 0x03d0000001ffffff 0xc0f40000007fffff

def z1322 : W := mkw 0x00420bd800121200 0x001082f600048480 0xa2f1fffc003fff03 0x28bc7fff000fffc0

def z1323 : W := mkw 0xc3a0a427fe0949fc 0xf0e82909ff82527f 0x1c000003fe0000fc 0xc7000000ff80003f

def z1324 : W := mkw 0xd0bdf613c1bf04d8 0x342f7d84f06fc136 0xfbbffe1fe1ff07fd 0xfeefff87f87fc1ff

def z1325 : W := mkw 0x0feb9dfebc000000 0x03fae77faf000000 0xfc2f9ffffe000000 0x3f0be7ffff800000

def z1326 : W := mkw 0x0fef7dfd7c000000 0x03fbdf7f5f000000 0xe42ffffc1e000000 0x390bffff07800000

def z1327 : W := mkw 0x00000a4802125220 0x0000029200849488 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z1328 : W := mkw 0x0ffffdfffd202000 0x03ffff7fff480800 0xfceffffffe383802 0x3f3bffffff8e0e00

def z1329 : W := mkw 0x3010020003f6f724 0x8c04008000fdbdc9 0x03d0000001ffff03 0x00f40000007fffc0

def z1330 : W := mkw 0x60000200025bffe1 0x180000800096fff8 0x02d00000003fffe3 0x80b40000000ffff8

def z1331 : W := mkw 0xcffffdfffd2900d8 0x33ffff7fff4a4036 0xffbffffffff800fc 0xffeffffffffe003f

def z1332 : W := mkw 0x4fa0a427fe0949f5 0x53e82909ff82527d 0x1c000003fe0000fc 0xc7000000ff80003f

def z1333 : W := mkw 0x0e42095c3640c524 0x839082570d903149 0x0400011c1e00c701 0x01000047078031c0

def z1334 : W := mkw 0x0deb9deab8000000 0x037ae77aae000000 0x24019fe01e000000 0x090067f807800000

def z1335 : W := mkw 0x315f519031e4a404 0x4c57d4640c792901 0x410e000001c00000 0x1043800000700000

def z1336 : W := mkw 0x40000200021b48e0 0x100000800086d238 0x02d00000003ff8e2 0x80b40000000ffe38

def z1337 : W := mkw 0xbffffdfffde4a418 0x2fffff7fff792906 0xfd2fffffffc0001c 0x7f4bfffffff00007

def z1338 : W := mkw 0x0626ed7f7cc4840c 0x8189bb5fdf312103 0xfd2fffffffc0001c 0x7f4bfffffff00007

def z1339 : W := mkw 0x304f5bd800961600 0x0c13d6f600258580 0xe2fffffc003fff03 0x38bfffff000fffc0

def z1340 : W := mkw 0x0f4209fc3e40ed24 0xc3d0827f0f903b49 0x044001fc1e00ff03 0x0110007f07803fc0

def z1341 : W := mkw 0xd0a4f603409f00c8 0x34293d80d027c032 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z1342 : W := mkw 0x101f539001f6a400 0x0407d4e4007da900 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z1343 : W := mkw 0x301b0bc801f6b600 0x0c06c2f2007dad80 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z1344 : W := mkw 0x0ffffdfffd200010 0x03ffff7fff480004 0xfd2fffffffc0001c 0x7f4bfffffff00007

def z1345 : W := mkw 0x04a4fc6f4c000000 0x01293f1bd3000000 0xb421ffff1e000000 0x2d087fffc7800000

def z1346 : W := mkw 0x072fedfffc000000 0x01cbfb7fff000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z1347 : W := mkw 0xd0b4760141bf00d8 0x342d1d80506fc036 0xfbbe7e03e1ff00fc 0xfeef9f80f87fc03f

def z1348 : W := mkw 0x0000020002d7d76c 0x8000008000b5f5db 0x03d0000001ffffff 0xc0f40000007fffff

def z1349 : W := mkw 0xd01dd20281bf00d8 0x34077480a06fc036 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z1350 : W := mkw 0xdafdf613c1bf00d8 0x36bf7d84f06fc036 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z1351 : W := mkw 0x0fef7dfdfc000000 0x03fbdf7f7f000000 0x6c0e7ffcfe000000 0x1b039fff3f800000

def z1352 : W := mkw 0x44202e6d0e135b61 0x11080b9b4384d6d8 0xa6f1fffc1e3fff03 0x29bc7fff078fffc0

def z1353 : W := mkw 0x0f4f79fd7c000000 0x03d3de7f5f000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z1354 : W := mkw 0x40000200029f5be9 0x1000008000a7d6fa 0x03d0000001ffffff 0xc0f40000007fffff

def z1355 : W := mkw 0xd1bdf683c1bf20d8 0x746f7da0f06fc836 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z1356 : W := mkw 0x0f4fd9febc000000 0x03d3f67faf000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z1357 : W := mkw 0xd4bdf623c9bf08d9 0x352f7d88f26fc236 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z1358 : W := mkw 0x0feffdfffcc5854c 0x83fbff7fff316153 0xfd2fffffffc7071d 0x7f4bfffffff1c1c7

def z1359 : W := mkw 0x4000020002d7d76d 0x9000008000b5f5db 0x0310000001c7c7fd 0xc0c400000071f1ff

def z1360 : W := mkw 0xd2bdf607c5bf01d8 0xb4af7d81f16fc076 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z1361 : W := mkw 0x0420ac6f0c001301 0x01082b1bc30004c0 0xb421ffff1e000701 0x2d087fffc78001c0

def z1362 : W := mkw 0x4ee47e5d44971749 0x93b91f975125c5d2 0x20007e1c00070701 0x08001f870001c1c0

def z1363 : W := mkw 0x0ea6651576c5c56c 0x83a999455db1715b 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z1364 : W := mkw 0x4fa0a427fe0949ed 0x93e82909ff82527b 0x1c000003fe0000fc 0xc7000000ff80003f

def z1365 : W := mkw 0x0feffdfffc40a004 0x43fbff7fff102801 0xfc2ffffffe000000 0x3f0bffffff800000

def z1366 : W := mkw 0x4420ae6f0e1b5bed 0x91082b9bc386d6fb 0xb6f1ffff1e3fffff 0xedbc7fffc78fffff

def z1367 : W := mkw 0x94bdfc6fcda40018 0x252f7f1bf3690006 0xfd2fffffffc0001c 0x7f4bfffffff00007

def z1368 : W := mkw 0x00100a480172b200 0x00040292005cac80 0xa3f1fffc01ffff03 0x28fc7fff007fffc0

def z1369 : W := mkw 0x042dfc6f0c000000 0x010b7f1bc3000000 0xf42fffff1e000000 0x3d0bffffc7800000

def z1370 : W := mkw 0x30465b5800d69600 0x0c1196d60035a580 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z1371 : W := mkw 0x8feffdfffc000018 0x23fbff7fff000006 0xfc2ffffffe00001c 0x7f0bffffff800007

def z1372 : W := mkw 0x0206619576c5e56c 0x808198655db1795b 0xdf7e61ffffc7ffff 0xf7df987ffff1ffff

def z1373 : W := mkw 0x40bdf603c13b00d0 0x102f7d80f04ec034 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z1374 : W := mkw 0x0fa4f427fc000000 0x03e93d09ff000000 0x3c007e03fe000000 0x0f001f80ff800000

def z1375 : W := mkw 0x4000020002dfc5ec 0x9000008000b7f17b 0x0390000001ffc7fd 0xc0e40000007ff1ff

def z1376 : W := mkw 0x0feffdfffc080880 0x03fbff7fff020220 0xfceffffffe383802 0x3f3bffffff8e0e00

def z1377 : W := mkw 0x0420ae6f0e125b21 0x01082b9bc38496c8 0xb6f1ffff1e3fff03 0x2dbc7fffc78fffc0

def z1378 : W := mkw 0xcfeffdfffc080090 0x33fbff7fff020024 0xfc2ffffffe000000 0x3f0bffffff800000

def z1379 : W := mkw 0x014209f83a40e824 0x4050827e0e903a09 0x044001fc1e00f802 0x0110007f07803e00

def z1380 : W := mkw 0x011b81b2bb68ecb4 0x4046e06caeda3b2d 0xdfff81fffff8ffff 0xf7ffe07ffffe3fff

def z1381 : W := mkw 0x010fd1a2b8000000 0x0043f468ae000000 0xfc2fffe3fe000000 0x3f0bfff8ff800000

def z1382 : W := mkw 0x4020a603001b00c0 0x10082980c006c030 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z1383 : W := mkw 0x04208c6a08000000 0x0108231a82000000 0xb4219fe31e000000 0x2d0867f8c7800000

def z1384 : W := mkw 0x0420a4270c000000 0x01082909c3000000 0xb421fe031e000000 0x2d087f80c7800000

def z1385 : W := mkw 0x00020b4800529200 0x000082d20014a480 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z1386 : W := mkw 0x0520ac6fbc000000 0x01482b1bef000000 0xbc21fffffe000000 0x2f087fffff800000

def z1387 : W := mkw 0x9286711576c5c56c 0xa4a19c455db1715b 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z1388 : W := mkw 0x0206611574c58448 0x008198455d316112 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z1389 : W := mkw 0x0fe21dfc3c000000 0x03f8877f0f000000 0x24001ffc1e000000 0x090007ff07800000

def z1390 : W := mkw 0x4420a4270e0949ed 0x91082909c382527b 0x140000031e0000fc 0xc5000000c780003f

def z1391 : W := mkw 0x0bdf5190f1e4a41c 0xc2f7d4643c792907 0x490e0000e1c0001c 0x5243800038700007

def z1392 : W := mkw 0x325f539073f7f76c 0x8c97d4e41cfdfddb 0x4bde0000e1ffffff 0xd2f78000387fffff

def z1393 : W := mkw 0x0feffdfffc080080 0x03fbff7fff020020 0xfebffffffe3800e0 0xbfafffffff8e0038

def z1394 : W := mkw 0x919b91a2bb68e8b4 0x6466e468aeda3a2d 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z1395 : W := mkw 0x0fa0a427fc000000 0x03e82909ff000000 0xbc21fe03fe000000 0x2f087f80ff800000

def z1396 : W := mkw 0xd0a4f603c09f00d8 0x34293d80f027c036 0xfb3e7e03e1c700fc 0xfecf9f80f871c03f

def z1397 : W := mkw 0x44398e6a893a1a91 0x110e639aa24e86a4 0x20c19ee000383802 0x083067b8000e0e00

def z1398 : W := mkw 0x0006611546c5c568 0x0001984551b1715a 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z1399 : W := mkw 0x30100a4801323200 0x0c040292004c8c80 0xa2f1fffc003fff03 0x28bc7fff000fffc0

def z1400 : W := mkw 0x0de99cea88000000 0x037a673aa2000000 0xb4219fe31e000000 0x2d0867f8c7800000

def z1401 : W := mkw 0x0df99cea8b68e8b4 0x437e673aa2da3a2d 0x23d19ee001f8f8fe 0xc8f467b8007e3e3f

def z1402 : W := mkw 0x44208e6e0e1a5ba1 0x1108239b838696e8 0xa6f1fffc1e3fff03 0x29bc7fff078fffc0

def z1403 : W := mkw 0x101df203c1bf00d8 0x04077c80f06fc036 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z1404 : W := mkw 0xddbdf623c9bf00d8 0x376f7d88f26fc036 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z1405 : W := mkw 0x4520a427be0949e1 0x11482909ef825278 0x1c000003fe0000e0 0x87000000ff800038

def z1406 : W := mkw 0x0bcfd9faf8000000 0x02f3f67ebe000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z1407 : W := mkw 0x305f5bd801f6b60c 0x8c17d6f6007dad83 0xe3fffffc01ffff1f 0x78ffffff007fffc7

def z1408 : W := mkw 0xc1bb85a2bb68e8b4 0x706ee168aeda3a2d 0xdfff81e3fff8f8fe 0xf7ffe078fffe3e3f

def z1409 : W := mkw 0x00000a4c06125320 0x00000293018494c8 0xa6f1fffc1e3fff03 0x29bc7fff078fffc0

def z1410 : W := mkw 0x4206431072dfdfed 0x908190c41cb7f7fb 0x4bde0000e1ffffff 0xd2f78000387fffff

def z1411 : W := mkw 0x066ffdff7c000000 0x019bff7fdf000000 0xfc2ffffffe000000 0x3f0bffffff800000

def z1412 : W := mkw 0x0f4659fc3c000000 0x03d1967f0f000000 0x24007ffc1e000000 0x09001fff07800000

def z1413 : W := mkw 0xf0fdf683c1bf20d8 0x3c3f7da0f06fc836 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z1414 : W := mkw 0x0539acef8d282890 0x414e6b3be34a0a24 0xb4e1ffff1e383802 0x2d387fffc78e0e00

def z1415 : W := mkw 0x0ffffdfffd200000 0x03ffff7fff480000 0xffbffffffff80000 0x3feffffffffe0000

def z1416 : W := mkw 0x909d5a48c1b61218 0x24275692306d8486 0xebfffffce1ffff1f 0x7affffff387fffc7

def z1417 : W := mkw 0xd0bdf683c1bf20d8 0x342f7da0f06fc836 0xfbfffee3e1ff38fe 0xfeffffb8f87fce3f

def z1418 : W := mkw 0x00aff503f0000000 0x002bfd40fc000000 0xfc2fff03fe000000 0x3f0bffc0ff800000

def z1419 : W := mkw 0x3010020003f6fe24 0x4c04008000fdbf89 0x03d0000001ffff03 0x00f40000007fffc0

def z1420 : W := mkw 0x0420ac6f0c010040 0x01082b1bc3004010 0xb631ffff1e0700e0 0xad8c7fffc781c038

def z1421 : W := mkw 0x0420ac6f0c001a01 0x01082b1bc3000680 0xb461ffff1e003802 0x2d187fffc7800e00

def z1422 : W := mkw 0xc0bdf403c12900d8 0x302f7d00f04a4036 0xfbbffe03e1f800fc 0xfeefff80f87e003f

def z1423 : W := mkw 0x00adf403c2c5c56c 0x802b7d00f0b1715b 0xfb3ffe03e1c7c7fd 0xfecfff80f871f1ff

def z1424 : W := mkw 0x4520a4273e0949e5 0x51482909cf825279 0x140000031e0000e0 0x85000000c7800038

def z1425 : W := mkw 0x0464fc7f0c000000 0x01193f1fc3000000 0xb421ffff1e000000 0x2d087fffc7800000

def z1426 : W := mkw 0x053badefbd60a014 0x414eeb7bef582805 0xfd2fffffffc0001c 0x7f4bfffffff00007

def z1427 : W := mkw 0x4020ae4f061b53e0 0x10082b93c186d4f8 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z1428 : W := mkw 0x4420ae6f0c131341 0x11082b9bc304c4d0 0xb6f1ffff1e3fff03 0x2dbc7fffc78fffc0

def z1429 : W := mkw 0x024f59dc34000000 0x0093d6770d000000 0xe42ffffc1e000000 0x390bffff07800000

def z1430 : W := mkw 0x4020a6270e1b49e0 0x10082989c386d278 0xb6f1ffff1e3fffe3 0xadbc7fffc78ffff8

def z1431 : W := mkw 0x305d5a5801b61600 0x0c175696006d8580 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z1432 : W := mkw 0x40398602813a0090 0x100e6180a04e8024 0xfbbf9e03e1f800fc 0xfeefe780f87e003f

def z1433 : W := mkw 0x315f5390b3fefeb4 0x4c57d4e42cffbfad 0x4bde0000e1ffffff 0xd2f78000387fffff

def z1434 : W := mkw 0x020221153641c564 0x808088454d907159 0xdf3e611fffc7c7fd 0xf7cf9847fff1f1ff

def z1435 : W := mkw 0x0420ac6f0c010140 0x01082b1bc3004050 0xb421ffff1e070701 0x2d087fffc781c1c0

def z1436 : W := mkw 0x0206611574850548 0x808198455d214152 0xdf3e611fffc707fd 0xf7cf9847fff1c1ff

def z1437 : W := mkw 0xd0bdf603c1bf05d8 0xb42f7d80f06fc176 0xfbbffe03e1ff07fd 0xfeefff80f87fc1ff

def z1438 : W := mkw 0x3adf5bd841f6b600 0x0eb7d6f6107dad80 0xe3fffffc01ffff03 0x38ffffff007fffc0

def z1439 : W := mkw 0x0feffdfffc408404 0x83fbff7fff102101 0xfc2ffffffe000000 0x3f0bffffff800000

def z1440 : W := mkw 0x40046201429f5be9 0x1001188050a7d6fa 0xdbfe6003e1ffffff 0xf6ff9800f87fffff

def z1441 : W := mkw 0x0feffdfffcc5844c 0x83fbff7fff316113 0xff3fffffffc700fc 0xffcffffffff1c03f

def z1442 : W := mkw 0x0fe4fc7ffc000000 0x03f93f1fff000000 0xbc21fffffe000000 0x2f087fffff800000

def z1443 : W := mkw 0xd0b9b603813b00d0 0x342e6d80e04ec034 0xfbbffe03e1ff00fc 0xfeefff80f87fc03f

def z1444 : W := mkw 0x004fd9fa08000000 0x0013f67e82000000 0xf42fffff1e000000 0x3d0bffffc7800000

def z1445 : W := mkw 0x4420a4274e0949e9 0x11082909d382527a 0x1c000003fe0000fc 0xc7000000ff80003f

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z8,z5,z6]),(1,[z9,z2,z4,z8,z10,z6]),(0,[z2,z3,z11,z4,z8,z5,z6]),(1,[z0,z2,z3,z12,z5,z6])],[(0,[z0,z2,z13,z3,z4,z5,z6]),(0,[z14,z2,z3,z4,z15,z5,z6]),(0,[z16,z17,z2,z3,z4,z8,z5]),(0,[z16,z2,z3,z4,z18,z8,z5]),(0,[z2,z3,z4,z19,z8,z5,z6]),(0,[z2,z3,z20,z4,z8,z5,z6]),(0,[z2,z3,z4,z18,z21,z5,z6]),(0,[z2,z3,z4,z22,z8,z5,z6])],[(0,[z2,z3,z4,z23,z21,z5,z6]),(0,[z2,z3,z4,z15,z8,z5,z6]),(1,[z2,z3,z4,z24,z8,z5]),(0,[z16,z2,z3,z25,z4,z8,z5]),(0,[z26,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z27,z8,z5,z6]),(0,[z28,z2,z3,z4,z8,z5,z6])],[(0,[z2,z3,z29,z8,z5,z30,z6]),(0,[z2,z3,z31,z4,z8,z5,z6]),(0,[z32,z2,z3,z8,z12,z5,z6])],[(0,[z2,z3,z4,z8,z5,z33,z6]),(0,[z2,z3,z29,z8,z5,z6,z34])],[(0,[z2,z3,z4,z8,z35,z5,z6]),(0,[z36,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z21,z5,z5,z6]),(1,[z2,z3,z37,z8,z5,z6])],[(0,[z2,z3,z4,z8,z5,z38,z6]),(0,[z13,z3,z4,z15,z8,z5,z6]),(0,[z39,z2,z3,z40,z8,z5,z6]),(0,[z41,z2,z3,z4,z15,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z42]),(0,[z2,z3,z4,z8,z5,z43,z6]),(1,[z2,z3,z29,z8,z44,z6]),(0,[z0,z2,z3,z4,z45,z5,z6]),(0,[z2,z3,z4,z46,z8,z5,z6]),(1,[z2,z3,z47,z8,z5,z6])],[(0,[z41,z2,z3,z8,z12,z5,z6]),(0,[z2,z3,z48,z4,z8,z5,z6]),(0,[z49,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z50,z6]),(0,[z51,z2,z3,z4,z21,z5,z6]),(0,[z2,z52,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z53,z8,z5,z6])]],
   [[(0,[z2,z3,z15,z8,z12,z5,z6]),(0,[z3,z4,z8,z5,z54,z10,z6]),(0,[z2,z3,z55,z4,z8,z5,z6]),(0,[z56,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z57,z8,z5,z6]),(0,[z2,z3,z58,z8,z5,z59,z6])],[(0,[z2,z3,z4,z60,z8,z5,z6]),(0,[z2,z3,z61,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z62,z63,z6]),(0,[z2,z3,z4,z64,z8,z5,z6]),(0,[z2,z3,z4,z8,z65,z5,z6]),(1,[z2,z3,z4,z8,z66,z5]),(0,[z67,z2,z3,z4,z8,z5,z6])],[(1,[z68,z2,z4,z8,z5,z6]),(0,[z69,z2,z3,z4,z8,z5,z70]),(0,[z2,z3,z71,z4,z8,z5,z6]),(1,[z72,z2,z3,z4,z8,z6]),(0,[z2,z3,z4,z8,z5,z73,z6]),(0,[z2,z3,z29,z8,z74,z5,z6])],[(1,[z2,z3,z75,z8,z5,z6])],[(1,[z2,z3,z76,z8,z5,z6]),(0,[z2,z77,z3,z4,z8,z5,z6]),(0,[z2,z3,z78,z4,z8,z5,z6]),(0,[z2,z3,z4,z63,z21,z5,z6]),(0,[z2,z79,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z80,z5,z6]),(0,[z0,z2,z3,z4,z81,z5,z6]),(0,[z69,z2,z3,z82,z4,z8,z5]),(1,[z0,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z8,z83,z5,z6])],[(0,[z2,z3,z4,z8,z5,z84,z6]),(0,[z2,z13,z3,z4,z21,z5,z6]),(0,[z36,z2,z3,z4,z85,z5,z6]),(0,[z2,z3,z4,z8,z86,z5,z6]),(0,[z87,z2,z3,z40,z8,z5,z6]),(0,[z2,z3,z88,z8,z5,z6,z89]),(0,[z2,z3,z4,z8,z5,z90,z6])],[(0,[z39,z2,z3,z29,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z91,z6]),(1,[z2,z3,z92,z93,z5,z6]),(0,[z2,z3,z11,z4,z8,z12,z6]),(0,[z2,z3,z8,z12,z5,z59,z6]),(0,[z2,z94,z3,z4,z8,z5,z6]),(0,[z2,z3,z47,z8,z5,z95,z6])],[(0,[z0,z96,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z8,z97,z5,z6]),(0,[z0,z69,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z98,z8,z5,z6]),(0,[z2,z3,z29,z99,z8,z5,z6]),(0,[z2,z3,z4,z100,z8,z5,z6]),(1,[z0,z2,z3,z4,z101,z6]),(0,[z2,z3,z4,z102,z21,z5,z6]),(0,[z2,z3,z4,z18,z8,z5,z6])]],
   [[(0,[z13,z3,z4,z8,z80,z5,z6]),(0,[z2,z3,z4,z23,z8,z5,z6]),(1,[z2,z3,z103,z8,z5,z6]),(1,[z2,z3,z4,z5,z104,z6])],[(0,[z2,z3,z4,z8,z105,z5,z6]),(0,[z106,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z82,z107,z8,z5,z6]),(0,[z51,z2,z3,z8,z108,z5,z6]),(0,[z2,z3,z109,z4,z8,z5,z6])],[(0,[z110,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z111]),(0,[z2,z3,z4,z112,z8,z5,z6]),(0,[z2,z3,z4,z8,z113,z5,z6])],[(0,[z114,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z115,z6]),(0,[z16,z2,z3,z4,z8,z5,z116]),(1,[z3,z4,z8,z5,z6,z117])],[(0,[z2,z3,z118,z4,z8,z5,z6]),(0,[z16,z2,z3,z4,z22,z8,z5]),(0,[z119,z2,z3,z4,z8,z5,z6])],[(0,[z120,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z121,z4,z8,z5,z6]),(1,[z2,z3,z122,z8,z5,z6]),(0,[z87,z2,z3,z29,z8,z5,z6]),(0,[z2,z3,z123,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z124]),(1,[z2,z3,z4,z125,z5,z6]),(0,[z2,z3,z8,z12,z5,z116,z6]),(0,[z2,z3,z4,z8,z5,z6,z126]),(0,[z2,z3,z4,z8,z5,z6,z127])],[(0,[z2,z3,z4,z64,z8,z63,z5]),(0,[z2,z3,z128,z4,z8,z5,z6]),(0,[z16,z3,z4,z8,z80,z5,z6]),(0,[z129,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z29,z40,z8,z5,z6]),(0,[z130,z2,z3,z4,z5,z10,z6]),(0,[z0,z2,z3,z82,z4,z5,z6]),(0,[z131,z2,z3,z4,z8,z5,z6]),(1,[z2,z3,z25,z4,z8,z95])],[(0,[z132,z2,z4,z8,z5,z133,z6]),(1,[z2,z3,z4,z8,z134,z5]),(0,[z135,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z136,z8,z5,z6]),(0,[z2,z3,z4,z137,z8,z5,z6]),(0,[z2,z138,z3,z4,z8,z5,z6]),(1,[z2,z3,z4,z53,z5,z6])]],
   [[(1,[z2,z3,z139,z8,z5,z6]),(0,[z14,z2,z3,z122,z8,z5,z6]),(0,[z2,z3,z140,z4,z8,z5,z6]),(0,[z14,z2,z3,z29,z8,z5,z6]),(0,[z2,z141,z3,z4,z8,z5,z30]),(0,[z142,z2,z3,z4,z8,z5,z6]),(0,[z0,z2,z143,z3,z4,z5,z6])],[(0,[z2,z3,z4,z8,z144,z5,z6]),(0,[z2,z3,z145,z4,z8,z5,z6]),(0,[z2,z3,z8,z12,z5,z133,z6]),(0,[z2,z3,z4,z8,z5,z54,z6]),(0,[z0,z2,z3,z4,z5,z59,z6]),(0,[z2,z3,z4,z21,z5,z146,z6])],[(0,[z147,z2,z13,z4,z8,z5,z6]),(0,[z147,z2,z4,z8,z148,z5,z6]),(1,[z2,z3,z149,z4,z8,z5]),(0,[z2,z3,z4,z8,z5,z150,z6]),(0,[z2,z143,z4,z8,z148,z5,z6]),(0,[z0,z2,z143,z3,z4,z8,z6]),(0,[z2,z4,z8,z5,z116,z6,z89]),(0,[z2,z3,z4,z8,z5,z6,z151]),(0,[z2,z3,z4,z8,z152,z5,z6])],[(0,[z2,z3,z4,z8,z5,z153,z6]),(0,[z2,z3,z4,z8,z154,z5,z6]),(0,[z2,z3,z155,z4,z8,z5,z6]),(0,[z2,z3,z4,z5,z156,z44,z6])],[(1,[z157,z2,z3,z4,z8,z6]),(0,[z0,z41,z2,z3,z4,z5,z6]),(1,[z0,z36,z2,z3,z4,z6]),(0,[z16,z2,z3,z158,z8,z5,z6]),(0,[z2,z3,z159,z4,z8,z5,z6])],[(0,[z41,z2,z3,z29,z8,z5,z6]),(1,[z2,z3,z160,z8,z5,z6]),(0,[z2,z3,z161,z4,z8,z5,z6])],[(0,[z162,z2,z3,z4,z8,z5,z6]),(0,[z163,z2,z3,z4,z8,z5,z6]),(0,[z164,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z29,z8,z81,z5,z6]),(1,[z2,z3,z88,z8,z5,z6]),(1,[z2,z3,z8,z5,z50,z6]),(0,[z2,z3,z29,z29,z8,z5,z6]),(0,[z2,z165,z3,z4,z8,z5,z6])],[(0,[z1,z2,z3,z40,z8,z5,z6]),(0,[z87,z17,z2,z3,z8,z5,z6]),(0,[z2,z3,z8,z12,z5,z95,z6]),(0,[z2,z3,z4,z166,z8,z5,z6])]],
   [[(0,[z167,z2,z3,z4,z8,z5,z6]),(1,[z168,z2,z3,z4,z8,z5]),(1,[z0,z169,z2,z3,z4,z6]),(0,[z2,z3,z92,z107,z8,z5,z6]),(1,[z2,z3,z170,z4,z8,z5]),(0,[z2,z171,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z89]),(0,[z0,z2,z3,z4,z5,z116,z6]),(1,[z2,z3,z82,z8,z5,z172]),(0,[z2,z3,z4,z8,z5,z173,z6])],[(0,[z2,z3,z4,z8,z5,z6,z174]),(0,[z175,z2,z3,z4,z8,z5,z6])],[(0,[z2,z3,z4,z4,z8,z5,z6]),(0,[z2,z3,z176,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z177,z5,z6]),(0,[z2,z3,z4,z8,z5,z44,z6]),(0,[z2,z3,z4,z21,z5,z59,z6])],[(0,[z178,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z179]),(0,[z87,z2,z40,z4,z8,z5,z6]),(0,[z2,z3,z4,z180,z8,z5,z6]),(1,[z2,z3,z29,z8,z12,z6]),(0,[z2,z3,z181,z4,z8,z5,z6])],[(0,[z0,z2,z3,z4,z5,z133,z6]),(0,[z2,z182,z3,z107,z8,z5,z6]),(0,[z2,z3,z4,z183,z8,z5,z6]),(0,[z2,z141,z3,z29,z8,z5,z6]),(0,[z2,z184,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z185])],[(0,[z147,z13,z3,z4,z8,z5,z6]),(0,[z2,z3,z78,z8,z5,z6,z186]),(0,[z2,z187,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z10,z6]),(0,[z2,z143,z3,z4,z21,z5,z6]),(0,[z2,z3,z4,z8,z5,z188,z6])],[(0,[z2,z3,z4,z8,z5,z189,z6]),(0,[z169,z2,z3,z4,z8,z133,z6]),(0,[z2,z3,z4,z8,z5,z190,z6]),(0,[z2,z191,z3,z4,z8,z5,z6]),(0,[z9,z2,z3,z29,z8,z5,z6]),(1,[z2,z3,z8,z97,z5,z6]),(0,[z192,z0,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z29,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z193]),(0,[z2,z3,z8,z194,z12,z5,z6]),(0,[z195,z2,z3,z4,z8,z5,z6])]],
   [[(0,[z196,z2,z3,z4,z8,z5,z6]),(0,[z197,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z198])],[(1,[z2,z3,z4,z8,z5,z199]),(0,[z2,z3,z200,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z201,z6]),(0,[z2,z3,z8,z12,z102,z5,z6])],[(0,[z0,z2,z3,z4,z5,z95,z6])],[(0,[z2,z3,z4,z202,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z203]),(0,[z2,z3,z103,z4,z8,z5,z6]),(0,[z36,z3,z4,z8,z80,z5,z6]),(0,[z204,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z29,z8,z5,z59,z6]),(0,[z2,z3,z8,z12,z5,z172,z6]),(0,[z2,z205,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z206,z6]),(0,[z2,z3,z4,z8,z5,z6,z207]),(1,[z2,z3,z4,z21,z5,z6]),(0,[z2,z208,z3,z4,z21,z5,z6])],[(0,[z2,z209,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z210,z5,z6]),(0,[z2,z3,z4,z211,z8,z5,z6]),(1,[z0,z9,z2,z3,z4,z6]),(0,[z212,z2,z3,z4,z8,z5,z6])],[(0,[z2,z3,z4,z8,z5,z6,z213]),(0,[z2,z3,z4,z214,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z215]),(0,[z36,z2,z3,z4,z8,z133,z6]),(0,[z2,z3,z4,z21,z5,z133,z6]),(0,[z216,z2,z3,z4,z8,z5,z6]),(1,[z2,z3,z4,z8,z217,z6])],[(0,[z2,z3,z4,z8,z5,z218,z6]),(0,[z169,z3,z4,z8,z5,z133,z6]),(1,[z2,z3,z219,z8,z5,z6]),(0,[z2,z3,z4,z8,z220,z5,z6]),(0,[z2,z3,z82,z8,z12,z5,z6])],[(0,[z2,z13,z3,z221,z8,z5,z6]),(0,[z222,z2,z3,z4,z107,z8,z5]),(0,[z2,z3,z4,z8,z5,z223,z6]),(0,[z2,z3,z4,z8,z5,z224,z6]),(0,[z2,z3,z8,z5,z59,z225,z6])]],
   [[(0,[z2,z3,z4,z8,z5,z6,z226]),(0,[z147,z2,z3,z8,z12,z5,z6]),(0,[z16,z2,z3,z8,z12,z5,z6]),(0,[z2,z3,z4,z8,z5,z227,z6])],[(0,[z1,z17,z2,z3,z8,z5,z6]),(0,[z2,z3,z4,z8,z63,z5,z6]),(0,[z228,z2,z3,z4,z8,z5,z6]),(0,[z2,z141,z3,z4,z8,z102,z5]),(1,[z2,z3,z8,z152,z5,z6])],[(0,[z2,z3,z29,z8,z5,z116,z6]),(1,[z2,z3,z229,z8,z5,z6])],[(0,[z169,z13,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z230,z6]),(0,[z2,z3,z4,z8,z5,z231,z6]),(0,[z169,z2,z3,z4,z21,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z232]),(0,[z2,z3,z233,z4,z8,z5,z6]),(0,[z2,z143,z3,z4,z8,z5,z6]),(0,[z234,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z235])],[(0,[z0,z36,z2,z3,z4,z5,z6]),(0,[z236,z2,z3,z4,z8,z5,z6]),(0,[z0,z2,z237,z3,z4,z5,z6]),(0,[z2,z3,z11,z4,z8,z44,z6]),(0,[z2,z3,z8,z12,z5,z5,z6]),(0,[z0,z2,z3,z4,z102,z5,z6])],[(0,[z9,z114,z2,z4,z8,z5,z6]),(0,[z17,z2,z141,z3,z4,z8,z5]),(0,[z2,z3,z4,z8,z5,z238,z6]),(0,[z2,z3,z239,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z240,z6])],[(0,[z1,z39,z3,z4,z8,z5,z6]),(0,[z0,z14,z2,z3,z4,z5,z6]),(0,[z2,z3,z29,z8,z5,z133,z6]),(0,[z0,z36,z2,z3,z4,z8,z6]),(0,[z2,z3,z29,z4,z99,z8,z6]),(0,[z0,z2,z3,z4,z5,z172,z6]),(0,[z241,z2,z3,z4,z21,z5,z6]),(0,[z2,z3,z4,z21,z5,z6,z242])],[(0,[z2,z13,z3,z4,z8,z5,z243]),(0,[z2,z3,z4,z8,z244,z5,z6]),(0,[z245,z2,z3,z4,z22,z8,z5]),(0,[z2,z3,z4,z107,z21,z5,z6]),(0,[z2,z3,z4,z21,z5,z6,z89]),(0,[z2,z3,z8,z12,z5,z101,z6])]],
   [[(0,[z39,z2,z3,z93,z8,z5,z6]),(0,[z39,z2,z3,z8,z5,z172,z6]),(0,[z2,z3,z4,z246,z8,z5,z6])],[(1,[z2,z3,z4,z8,z5,z6]),(0,[z114,z3,z4,z8,z80,z5,z6]),(0,[z69,z2,z3,z4,z21,z5,z6]),(0,[z2,z3,z4,z21,z5,z44,z6]),(0,[z2,z3,z4,z8,z247,z5,z6]),(0,[z2,z208,z3,z4,z8,z5,z6])],[(0,[z2,z3,z4,z8,z248,z5,z6]),(1,[z2,z3,z180,z8,z5,z6]),(1,[z2,z3,z4,z8,z249,z6])],[(0,[z250,z2,z3,z4,z8,z5,z6]),(0,[z0,z2,z3,z4,z15,z5,z6]),(0,[z96,z2,z3,z29,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z251,z6]),(0,[z2,z3,z4,z8,z5,z6,z186]),(0,[z2,z3,z82,z4,z8,z5,z172]),(1,[z0,z2,z3,z25,z4,z6])],[(0,[z114,z147,z3,z4,z8,z5,z6]),(0,[z2,z4,z8,z252,z63,z5,z6]),(0,[z2,z3,z29,z8,z148,z5,z6]),(0,[z0,z2,z3,z92,z4,z5,z6]),(1,[z0,z2,z3,z29,z8,z6]),(0,[z2,z3,z29,z8,z5,z95,z6])],[(0,[z114,z2,z13,z4,z8,z5,z6]),(0,[z114,z2,z4,z8,z148,z5,z6]),(0,[z3,z4,z8,z5,z30,z6,z70]),(0,[z2,z3,z4,z8,z5,z6,z70]),(1,[z2,z3,z8,z5,z190,z6]),(0,[z2,z3,z253,z4,z8,z5,z6]),(0,[z2,z3,z92,z8,z12,z5,z6])],[(0,[z2,z3,z4,z254,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z255,z6]),(0,[z9,z2,z3,z4,z99,z8,z6]),(0,[z2,z3,z4,z8,z5,z256,z6])],[(0,[z2,z3,z4,z8,z5,z257,z6]),(0,[z87,z2,z3,z93,z8,z5,z6]),(0,[z87,z2,z3,z8,z5,z172,z6]),(0,[z2,z237,z3,z4,z258,z5,z6]),(0,[z2,z3,z4,z8,z259,z5,z6]),(0,[z2,z3,z4,z8,z5,z260,z6]),(0,[z2,z3,z4,z21,z5,z172,z6]),(0,[z0,z2,z3,z4,z5,z5,z6]),(0,[z2,z3,z261,z4,z8,z5,z6])]],
   [[(0,[z2,z3,z4,z8,z5,z262,z6]),(0,[z263,z2,z3,z4,z8,z5,z6]),(0,[z0,z2,z3,z4,z23,z5,z6]),(0,[z2,z3,z11,z8,z12,z5,z6]),(0,[z2,z3,z18,z8,z12,z5,z6])],[(1,[z2,z3,z264,z8,z5,z6]),(1,[z2,z3,z4,z85,z5,z6]),(0,[z2,z3,z107,z8,z5,z6,z186]),(0,[z2,z3,z29,z258,z8,z5,z6]),(0,[z2,z3,z25,z29,z8,z5,z6]),(1,[z2,z3,z8,z5,z265,z6])],[(0,[z2,z3,z4,z8,z5,z266,z6]),(0,[z2,z3,z4,z8,z267,z5,z6]),(0,[z2,z4,z8,z148,z5,z10,z6]),(0,[z0,z2,z3,z4,z5,z101,z6])],[(0,[z2,z3,z268,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z269,z6]),(0,[z2,z3,z4,z8,z5,z270,z6]),(0,[z96,z2,z3,z160,z8,z5,z6]),(0,[z2,z3,z4,z8,z271,z5,z6])],[(0,[z241,z2,z3,z4,z8,z5,z6]),(0,[z72,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z272,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z273]),(0,[z2,z3,z4,z8,z274,z5,z6])],[(0,[z275,z2,z3,z4,z8,z5,z6]),(0,[z36,z2,z3,z8,z12,z5,z6]),(0,[z2,z3,z4,z107,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z276,z6]),(0,[z2,z3,z258,z8,z12,z5,z6]),(1,[z0,z2,z3,z11,z4,z6])],[(1,[z2,z3,z4,z8,z5,z277]),(0,[z2,z3,z78,z92,z8,z5,z6]),(0,[z2,z278,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z279]),(0,[z2,z3,z29,z8,z102,z5,z6]),(0,[z280,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z281,z6]),(0,[z2,z3,z4,z8,z5,z282,z6])],[(0,[z2,z3,z4,z283,z8,z5,z6]),(0,[z69,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z284,z6]),(0,[z2,z3,z4,z21,z5,z227,z6])]],
   [[(0,[z114,z2,z3,z4,z21,z5,z6]),(0,[z14,z2,z3,z4,z63,z5,z6]),(0,[z245,z2,z3,z4,z21,z5,z6]),(0,[z2,z285,z3,z4,z8,z5,z6]),(0,[z69,z2,z3,z180,z8,z5,z6]),(0,[z2,z3,z29,z93,z8,z5,z6]),(0,[z2,z3,z29,z8,z5,z172,z6])],[(0,[z2,z3,z4,z8,z286,z5,z6]),(0,[z2,z3,z8,z5,z50,z6,z89])],[(0,[z287,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z288,z5,z6]),(0,[z2,z3,z29,z289,z8,z5,z6])],[(0,[z114,z96,z2,z4,z8,z5,z6]),(0,[z39,z2,z3,z78,z8,z5,z6]),(0,[z2,z3,z78,z8,z108,z5,z6]),(0,[z2,z3,z290,z8,z63,z5,z6]),(0,[z2,z3,z22,z8,z12,z5,z6]),(0,[z2,z3,z4,z8,z291,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z292]),(0,[z2,z3,z4,z21,z5,z101,z6])],[(0,[z2,z3,z78,z8,z12,z5,z6]),(0,[z2,z3,z4,z293,z8,z5,z6]),(0,[z294,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z99,z8,z21,z6])],[(0,[z169,z2,z3,z4,z8,z80,z6]),(0,[z2,z3,z4,z8,z134,z5,z133]),(0,[z295,z2,z3,z4,z8,z5,z6])],[(1,[z2,z3,z8,z244,z5,z6]),(0,[z2,z141,z3,z4,z8,z5,z70])],[(0,[z2,z296,z3,z4,z8,z5,z6]),(0,[z2,z182,z3,z40,z8,z5,z6]),(0,[z2,z3,z170,z4,z8,z5,z6]),(0,[z87,z0,z2,z3,z4,z5,z6]),(0,[z2,z3,z297,z8,z81,z5,z6]),(0,[z51,z2,z3,z92,z8,z5,z6])]],
   [[(0,[z0,z2,z3,z40,z4,z5,z6]),(1,[z2,z3,z71,z8,z5,z6]),(0,[z2,z141,z3,z82,z4,z8,z5]),(0,[z2,z3,z4,z8,z5,z298,z6]),(0,[z2,z3,z299,z22,z8,z5,z6]),(0,[z2,z3,z4,z22,z8,z5,z59]),(0,[z2,z3,z37,z4,z8,z5,z6])],[(0,[z300,z2,z3,z4,z8,z5,z6]),(0,[z1,z2,z3,z93,z8,z5,z6]),(0,[z1,z2,z3,z8,z5,z172,z6]),(1,[z2,z3,z290,z8,z5,z6]),(0,[z2,z3,z4,z301,z8,z5,z6]),(0,[z2,z3,z4,z108,z21,z5,z6]),(0,[z2,z3,z29,z8,z5,z5,z6])],[(0,[z0,z39,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z8,z5,z302,z6]),(0,[z87,z2,z3,z78,z8,z5,z6]),(0,[z2,z3,z8,z12,z80,z5,z6]),(0,[z2,z3,z88,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z303,z6]),(0,[z0,z2,z3,z29,z8,z5,z6]),(0,[z2,z3,z8,z154,z12,z5,z6]),(0,[z2,z3,z8,z5,z172,z6,z186]),(0,[z2,z3,z4,z21,z5,z6,z186]),(0,[z2,z304,z3,z4,z8,z5,z6]),(0,[z305,z2,z3,z4,z21,z5,z6])],[(0,[z114,z2,z3,z8,z12,z5,z6]),(0,[z16,z2,z3,z4,z8,z5,z89]),(1,[z2,z3,z4,z306,z8,z5]),(0,[z2,z3,z307,z4,z8,z5,z6]),(0,[z192,z2,z3,z4,z8,z5,z6]),(1,[z2,z3,z4,z5,z308,z6])],[(0,[z68,z2,z3,z4,z8,z5,z6]),(0,[z36,z2,z3,z4,z8,z80,z6]),(1,[z2,z296,z3,z8,z5,z6]),(0,[z2,z3,z4,z8,z309,z5,z6]),(0,[z2,z182,z4,z107,z8,z5,z6]),(0,[z2,z3,z183,z8,z81,z5,z6]),(0,[z2,z3,z4,z8,z5,z310,z6]),(0,[z2,z3,z311,z4,z8,z5,z6]),(0,[z0,z2,z3,z4,z93,z5,z6]),(0,[z2,z3,z29,z8,z5,z101,z6])],[(0,[z2,z3,z312,z4,z8,z5,z6]),(0,[z2,z3,z4,z80,z21,z5,z6]),(0,[z2,z3,z4,z8,z313,z5,z6]),(0,[z51,z2,z3,z8,z12,z5,z6]),(0,[z2,z3,z92,z4,z93,z5,z6]),(1,[z314,z2,z4,z8,z5,z6])],[(0,[z245,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z315,z6]),(0,[z316,z2,z3,z4,z8,z5,z6]),(0,[z2,z143,z3,z4,z317,z5,z6]),(0,[z318,z2,z3,z4,z8,z5,z6]),(0,[z319,z0,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z8,z5,z6,z320]),(0,[z321,z2,z3,z4,z8,z5,z6]),(0,[z2,z322,z3,z4,z8,z5,z6]),(0,[z2,z182,z3,z29,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z323,z6]),(0,[z17,z2,z3,z4,z21,z5,z6]),(0,[z0,z2,z324,z3,z4,z5,z6]),(0,[z2,z3,z47,z4,z8,z5,z6])]],
   [[(0,[z69,z17,z2,z3,z4,z8,z5]),(0,[z69,z2,z3,z4,z18,z8,z5]),(0,[z0,z2,z3,z29,z4,z5,z6]),(0,[z2,z3,z325,z4,z8,z5,z6])],[(0,[z2,z326,z3,z4,z8,z5,z6]),(0,[z2,z327,z3,z4,z8,z5,z6]),(0,[z130,z2,z3,z4,z8,z5,z6]),(0,[z69,z2,z3,z25,z4,z8,z5]),(0,[z2,z328,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z329]),(0,[z0,z2,z3,z4,z8,z21,z6]),(0,[z2,z3,z4,z5,z59,z6,z235])],[(0,[z330,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z331,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z248,z81,z6]),(0,[z2,z3,z4,z332,z8,z5,z6]),(0,[z333,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z21,z5,z6]),(0,[z334,z2,z3,z4,z8,z5,z6])],[(0,[z2,z13,z3,z8,z12,z5,z6]),(0,[z2,z3,z29,z78,z8,z5,z6]),(0,[z335,z2,z3,z29,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z336,z6])],[(0,[z2,z3,z4,z8,z337,z5,z6]),(0,[z2,z3,z4,z8,z5,z338,z6]),(1,[z2,z3,z4,z317,z5,z6])],[(0,[z2,z3,z4,z8,z5,z243,z6]),(0,[z339,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z5,z104,z133,z6]),(0,[z0,z2,z3,z4,z80,z5,z6]),(0,[z2,z3,z4,z306,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z340,z6]),(0,[z2,z3,z4,z341,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z342,z6]),(0,[z2,z3,z4,z12,z21,z5,z6]),(1,[z2,z3,z8,z5,z282,z6])],[(0,[z343,z2,z3,z4,z8,z5,z6]),(1,[z228,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z344,z5,z6]),(0,[z2,z3,z4,z8,z249,z108,z6]),(0,[z2,z345,z3,z4,z8,z5,z6]),(0,[z2,z3,z346,z4,z21,z5,z6]),(0,[z2,z3,z4,z18,z8,z5,z59])],[(0,[z319,z2,z3,z29,z8,z5,z6]),(0,[z2,z3,z4,z347,z8,z5,z6]),(0,[z2,z348,z3,z4,z8,z5,z6]),(0,[z2,z349,z3,z4,z8,z5,z6])]],
   [[(0,[z305,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z350,z8,z5,z6]),(0,[z2,z3,z8,z12,z5,z6,z151]),(0,[z2,z3,z4,z8,z194,z5,z6]),(0,[z351,z2,z3,z4,z8,z5,z6]),(1,[z2,z3,z46,z8,z5,z6]),(0,[z2,z3,z4,z5,z308,z6,z34])],[(0,[z352,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z139,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z353,z5,z6]),(0,[z0,z169,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z8,z108,z5,z6]),(0,[z17,z2,z3,z8,z108,z5,z6]),(0,[z2,z3,z4,z22,z5,z59,z6])],[(0,[z2,z3,z354,z4,z8,z5,z6]),(0,[z2,z3,z4,z81,z21,z5,z6]),(0,[z2,z3,z8,z12,z148,z5,z6]),(0,[z2,z3,z8,z108,z5,z172,z6]),(0,[z2,z3,z4,z8,z12,z5,z6]),(0,[z2,z3,z11,z4,z57,z5,z6]),(0,[z0,z17,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z355]),(0,[z2,z3,z4,z8,z5,z356,z6]),(0,[z2,z3,z99,z8,z152,z5,z6]),(0,[z2,z3,z58,z4,z8,z5,z6])],[(0,[z39,z2,z3,z23,z8,z5,z6]),(0,[z2,z3,z78,z82,z8,z5,z6]),(0,[z2,z3,z4,z357,z8,z5,z6]),(0,[z0,z169,z2,z3,z4,z8,z6]),(0,[z2,z3,z4,z8,z5,z358,z6]),(0,[z359,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z8,z5,z95,z282,z6])],[(0,[z2,z3,z360,z4,z8,z5,z6]),(0,[z361,z2,z3,z4,z8,z5,z6]),(0,[z1,z2,z3,z78,z8,z5,z6]),(0,[z362,z2,z3,z4,z8,z5,z6]),(1,[z2,z3,z4,z363,z8,z5]),(0,[z0,z2,z141,z3,z4,z5,z6]),(0,[z2,z3,z29,z22,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z364,z6])],[(1,[z1,z3,z78,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z365,z6]),(0,[z2,z3,z29,z15,z8,z5,z6]),(0,[z36,z2,z3,z4,z366,z5,z6]),(1,[z2,z3,z158,z8,z5,z6]),(0,[z17,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z367,z6]),(0,[z2,z3,z4,z8,z95,z6,z34])],[(0,[z2,z3,z4,z8,z5,z368,z6]),(0,[z2,z3,z8,z12,z5,z6,z89]),(0,[z2,z369,z3,z4,z8,z5,z6])],[(0,[z2,z3,z4,z8,z5,z370,z6]),(0,[z2,z3,z371,z4,z8,z5,z6]),(0,[z245,z2,z3,z4,z18,z8,z5]),(0,[z2,z3,z107,z8,z108,z5,z6]),(0,[z0,z9,z2,z3,z4,z5,z6]),(0,[z2,z3,z372,z4,z8,z5,z6]),(0,[z2,z3,z4,z373,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z156,z6]),(0,[z2,z3,z374,z4,z8,z5,z6])]],
   [[(0,[z2,z3,z4,z8,z8,z5,z6]),(0,[z245,z2,z3,z25,z4,z8,z5]),(0,[z2,z3,z107,z8,z12,z5,z6]),(0,[z2,z3,z4,z8,z5,z375,z6]),(0,[z2,z3,z4,z8,z5,z6,z376]),(0,[z2,z141,z4,z8,z5,z116,z6]),(0,[z2,z3,z8,z12,z5,z44,z6]),(0,[z0,z2,z3,z4,z99,z5,z6])],[(0,[z2,z3,z4,z8,z5,z6,z377]),(0,[z2,z3,z378,z4,z8,z5,z6])],[(0,[z2,z3,z4,z8,z5,z6,z199]),(0,[z87,z2,z3,z23,z8,z5,z6]),(0,[z3,z4,z15,z8,z63,z5,z6]),(0,[z2,z3,z158,z4,z8,z5,z6]),(0,[z2,z296,z3,z8,z5,z6,z70]),(0,[z9,z2,z4,z8,z5,z116,z6]),(0,[z2,z143,z3,z4,z8,z10,z6]),(1,[z56,z2,z3,z4,z5,z6]),(0,[z2,z3,z8,z5,z265,z101,z6])],[(0,[z2,z3,z4,z8,z379,z5,z6]),(0,[z96,z2,z4,z8,z81,z5,z6]),(0,[z2,z3,z8,z12,z5,z10,z6]),(0,[z69,z2,z3,z4,z22,z8,z5]),(0,[z51,z2,z3,z29,z8,z5,z6]),(0,[z204,z2,z3,z8,z12,z5,z6]),(0,[z2,z3,z4,z8,z380,z5,z6])],[(1,[z2,z3,z140,z8,z5,z6]),(0,[z2,z3,z4,z8,z381,z5,z6]),(0,[z382,z2,z3,z4,z8,z5,z6]),(0,[z51,z2,z3,z82,z8,z5,z6]),(0,[z2,z3,z82,z4,z8,z5,z186]),(0,[z2,z3,z346,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z383]),(0,[z2,z3,z384,z4,z8,z5,z6])],[(0,[z385,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z386,z5,z6]),(1,[z130,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z148,z5,z6]),(0,[z51,z2,z3,z4,z93,z5,z6])],[(0,[z87,z2,z3,z4,z21,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z387]),(0,[z2,z3,z25,z4,z8,z102,z6])],[(0,[z2,z3,z4,z388,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z389,z6]),(0,[z2,z3,z29,z8,z80,z5,z6])]],
   [[(0,[z2,z3,z390,z4,z21,z5,z6]),(0,[z2,z3,z4,z8,z85,z5,z6]),(0,[z2,z3,z391,z4,z8,z5,z6])],[(0,[z2,z13,z3,z29,z8,z5,z6]),(0,[z2,z392,z3,z4,z8,z5,z6]),(0,[z14,z2,z3,z4,z21,z5,z6]),(0,[z3,z4,z8,z80,z5,z30,z6]),(0,[z69,z2,z4,z8,z148,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z89]),(0,[z0,z2,z3,z4,z5,z173,z6]),(0,[z2,z3,z299,z4,z8,z5,z6]),(1,[z2,z3,z374,z4,z8,z6])],[(0,[z114,z3,z4,z15,z8,z5,z6]),(0,[z2,z3,z4,z8,z393,z5,z6]),(0,[z2,z3,z29,z18,z8,z5,z6]),(0,[z2,z3,z29,z11,z8,z5,z6])],[(0,[z2,z3,z29,z23,z8,z5,z6]),(0,[z2,z3,z394,z4,z8,z5,z6]),(0,[z2,z395,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z396]),(0,[z2,z143,z3,z8,z12,z5,z6]),(1,[z2,z3,z397,z4,z8,z6]),(0,[z0,z2,z3,z4,z5,z44,z6])],[(0,[z162,z2,z3,z29,z8,z5,z6]),(1,[z2,z3,z12,z21,z5,z6])],[(0,[z39,z2,z3,z4,z8,z5,z6]),(0,[z69,z2,z4,z8,z5,z6,z89]),(0,[z3,z4,z8,z5,z6,z117,z34])],[(0,[z147,z2,z3,z4,z8,z5,z218]),(0,[z245,z2,z3,z4,z8,z5,z89]),(0,[z87,z2,z182,z4,z8,z5,z6]),(0,[z0,z2,z3,z4,z5,z10,z6]),(0,[z2,z3,z4,z8,z5,z398,z6]),(0,[z399,z2,z3,z4,z8,z5,z6])],[(0,[z2,z3,z4,z400,z8,z5,z6]),(0,[z0,z16,z2,z3,z4,z5,z6]),(0,[z17,z2,z182,z3,z8,z5,z6]),(0,[z2,z237,z4,z258,z8,z5,z6]),(0,[z2,z3,z289,z4,z8,z5,z6]),(0,[z2,z3,z29,z4,z21,z5,z6]),(0,[z2,z3,z11,z4,z401,z5,z6]),(1,[z2,z3,z11,z8,z12,z6]),(0,[z2,z3,z4,z22,z8,z5,z235])]],
   [[(0,[z2,z3,z149,z4,z23,z8,z5]),(0,[z2,z3,z402,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z81,z5,z6]),(0,[z2,z3,z4,z45,z8,z5,z6]),(0,[z2,z3,z403,z4,z21,z5,z6]),(0,[z2,z3,z4,z53,z5,z95,z6])],[(0,[z404,z2,z3,z4,z8,z5,z6]),(0,[z245,z2,z3,z4,z8,z5,z116]),(0,[z405,z2,z3,z4,z8,z5,z6]),(1,[z2,z3,z8,z12,z5,z6]),(0,[z406,z2,z3,z29,z8,z5,z6]),(0,[z2,z3,z8,z407,z12,z5,z6]),(0,[z2,z3,z8,z12,z5,z6,z235])],[(0,[z2,z3,z4,z8,z5,z408,z6]),(0,[z2,z3,z176,z4,z8,z5,z133]),(0,[z2,z3,z4,z8,z66,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z409]),(0,[z2,z3,z410,z4,z8,z5,z6]),(0,[z2,z3,z229,z8,z5,z101,z6]),(0,[z2,z3,z4,z8,z5,z411,z6]),(0,[z2,z3,z4,z8,z5,z412,z6])],[(0,[z413,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z414,z5,z6]),(0,[z2,z3,z4,z8,z415,z5,z6]),(1,[z2,z3,z4,z5,z156,z6]),(0,[z2,z3,z4,z416,z8,z5,z6]),(0,[z2,z3,z4,z5,z95,z417,z6])],[(0,[z147,z2,z390,z4,z8,z5,z6]),(0,[z1,z2,z3,z23,z8,z5,z6]),(0,[z2,z3,z418,z4,z8,z5,z6]),(0,[z87,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z419,z5,z6]),(0,[z420,z2,z3,z4,z8,z5,z6]),(0,[z2,z421,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z422,z5,z6])],[(0,[z2,z3,z4,z8,z423,z5,z6]),(0,[z16,z2,z3,z4,z8,z5,z30]),(0,[z2,z3,z4,z8,z424,z5,z6]),(0,[z2,z3,z425,z4,z8,z5,z6]),(0,[z2,z237,z3,z4,z21,z5,z6]),(0,[z2,z141,z3,z4,z21,z5,z6]),(0,[z426,z2,z3,z4,z8,z5,z6])],[(0,[z2,z3,z390,z4,z8,z5,z6]),(0,[z2,z40,z4,z107,z8,z5,z6]),(1,[z2,z3,z183,z8,z5,z6]),(0,[z17,z2,z3,z8,z5,z6,z186])],[(0,[z0,z114,z2,z3,z4,z5,z6]),(0,[z14,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z427,z8,z5,z6]),(0,[z9,z2,z3,z4,z21,z5,z6]),(0,[z2,z3,z4,z21,z5,z10,z6])]],
   [[(0,[z2,z3,z4,z428,z8,z5,z6]),(0,[z2,z3,z4,z429,z8,z5,z6]),(0,[z430,z2,z3,z4,z8,z5,z6]),(0,[z1,z2,z3,z4,z21,z5,z6]),(0,[z431,z2,z3,z4,z8,z5,z6]),(1,[z2,z3,z311,z8,z5,z6])],[(0,[z169,z2,z3,z8,z12,z5,z6]),(0,[z2,z182,z3,z93,z8,z5,z6]),(0,[z2,z182,z3,z8,z5,z172,z6]),(1,[z96,z2,z4,z81,z5,z6]),(0,[z2,z3,z8,z12,z5,z251,z6]),(0,[z2,z3,z8,z12,z5,z6,z186]),(0,[z2,z3,z4,z8,z5,z432,z6])],[(0,[z13,z3,z390,z4,z8,z5,z6]),(0,[z433,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z366,z8,z5,z6]),(0,[z2,z3,z4,z8,z434,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z435]),(0,[z2,z3,z4,z436,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z308,z6])],[(0,[z437,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z438,z8,z5,z6]),(0,[z2,z3,z29,z8,z5,z6,z89]),(1,[z2,z3,z29,z99,z8,z6]),(0,[z2,z3,z4,z8,z5,z225,z6])],[(0,[z2,z3,z4,z8,z5,z439,z6]),(0,[z2,z3,z4,z8,z66,z5,z10]),(0,[z2,z3,z440,z4,z8,z5,z6]),(0,[z2,z3,z4,z441,z8,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z235]),(0,[z2,z3,z4,z8,z5,z442,z6]),(0,[z2,z3,z374,z4,z8,z59,z6])],[(0,[z2,z3,z4,z8,z5,z443,z6]),(0,[z87,z51,z2,z3,z8,z5,z6]),(0,[z2,z3,z4,z444,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z445]),(0,[z2,z3,z29,z4,z8,z5,z6]),(0,[z2,z3,z29,z8,z5,z44,z6]),(0,[z2,z3,z4,z18,z8,z5,z235])],[(0,[z2,z3,z4,z8,z5,z446,z6]),(0,[z2,z3,z403,z4,z8,z5,z6]),(0,[z2,z3,z8,z12,z447,z5,z6])],[(0,[z448,z2,z3,z4,z8,z5,z6]),(0,[z449,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z23,z8,z5,z6,z186]),(0,[z2,z3,z4,z8,z450,z5,z6]),(0,[z2,z3,z4,z8,z451,z5,z6]),(0,[z2,z3,z4,z8,z5,z452,z6]),(0,[z69,z2,z3,z8,z12,z5,z6]),(1,[z2,z3,z4,z22,z5,z59])]],
   [[(0,[z169,z36,z3,z4,z8,z5,z6]),(0,[z2,z3,z453,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z454]),(0,[z2,z3,z29,z8,z5,z10,z6]),(1,[z2,z3,z4,z99,z21,z6]),(0,[z455,z3,z4,z8,z5,z6,z34])],[(0,[z2,z3,z4,z8,z456,z5,z6]),(0,[z9,z147,z2,z4,z8,z5,z6]),(0,[z147,z2,z3,z29,z8,z5,z6]),(0,[z2,z3,z149,z4,z8,z5,z6]),(0,[z164,z2,z3,z4,z5,z133,z6]),(0,[z16,z2,z3,z29,z8,z5,z6]),(0,[z2,z143,z3,z29,z8,z5,z6])],[(0,[z457,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z458,z4,z8,z5,z6]),(0,[z16,z3,z4,z8,z5,z6,z70]),(0,[z459,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z219,z4,z8,z5,z6]),(0,[z2,z3,z460,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z461,z6]),(0,[z2,z3,z4,z8,z462,z5,z6])],[(0,[z2,z3,z40,z4,z21,z5,z6]),(0,[z2,z237,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z317,z5,z6]),(0,[z2,z143,z3,z4,z8,z148,z6]),(0,[z2,z141,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z463,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z464])],[(0,[z2,z3,z4,z8,z465,z5,z6]),(0,[z466,z2,z3,z4,z8,z5,z6]),(1,[z87,z2,z40,z8,z5,z6]),(0,[z2,z3,z467,z4,z8,z5,z6]),(0,[z2,z468,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z469,z8,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z186]),(0,[z0,z0,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z8,z5,z470,z6]),(0,[z9,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z219,z8,z5,z10,z6]),(0,[z2,z3,z4,z21,z5,z398,z6]),(0,[z2,z3,z4,z21,z5,z6,z235])],[(0,[z1,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z471,z6]),(1,[z14,z3,z4,z63,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z472]),(0,[z69,z2,z3,z311,z8,z5,z6]),(0,[z2,z3,z4,z8,z473,z5,z6]),(0,[z2,z3,z4,z8,z249,z5,z6]),(0,[z2,z3,z4,z8,z5,z474,z6]),(0,[z2,z3,z4,z475,z8,z5,z6]),(0,[z2,z3,z4,z8,z102,z5,z95])],[(0,[z2,z3,z4,z8,z476,z5,z6]),(0,[z2,z477,z3,z4,z8,z5,z6]),(0,[z478,z0,z2,z3,z4,z5,z6])]],
   [[(1,[z2,z3,z221,z8,z5,z6]),(0,[z2,z3,z479,z4,z8,z5,z6]),(0,[z41,z2,z3,z4,z63,z5,z6]),(0,[z2,z3,z480,z4,z8,z5,z6])],[(0,[z2,z3,z481,z4,z8,z5,z6]),(0,[z2,z3,z8,z12,z291,z5,z6]),(0,[z2,z482,z3,z4,z8,z5,z6])],[(0,[z2,z483,z3,z4,z8,z5,z6]),(0,[z26,z0,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z8,z5,z484,z6]),(0,[z2,z3,z4,z8,z5,z485,z6]),(0,[z192,z2,z3,z8,z12,z5,z6]),(0,[z2,z3,z4,z486,z8,z5,z6])],[(0,[z2,z182,z3,z78,z8,z5,z6]),(0,[z96,z2,z3,z4,z21,z5,z6]),(0,[z2,z143,z3,z438,z8,z5,z6]),(0,[z2,z143,z3,z161,z8,z5,z6]),(0,[z2,z3,z397,z4,z8,z108,z6]),(0,[z2,z3,z4,z93,z21,z5,z6])],[(0,[z0,z2,z3,z78,z4,z5,z6]),(0,[z2,z3,z4,z8,z5,z487,z6]),(0,[z488,z2,z3,z4,z8,z5,z6]),(0,[z489,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z490])],[(0,[z16,z2,z3,z4,z8,z102,z5]),(0,[z245,z2,z3,z8,z12,z5,z6]),(0,[z2,z3,z29,z8,z5,z6,z235]),(0,[z2,z3,z4,z8,z102,z6,z34]),(0,[z2,z3,z25,z4,z8,z5,z95])],[(0,[z1,z51,z2,z3,z8,z5,z6]),(0,[z169,z2,z3,z29,z8,z5,z6]),(0,[z2,z3,z4,z21,z5,z6,z70]),(0,[z2,z3,z4,z8,z491,z5,z6]),(0,[z2,z3,z4,z8,z5,z492,z6]),(1,[z2,z3,z4,z436,z5,z6])]],
   [[(1,[z2,z3,z4,z8,z5,z243]),(0,[z493,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z494,z5,z6]),(0,[z495,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z496])],[(0,[z2,z3,z4,z8,z497,z5,z6]),(1,[z2,z3,z4,z366,z5,z6]),(0,[z2,z3,z40,z4,z8,z5,z6]),(1,[z2,z182,z107,z8,z5,z6]),(0,[z96,z2,z3,z4,z258,z5,z6]),(0,[z2,z3,z4,z8,z5,z498,z6])],[(1,[z114,z390,z4,z8,z5,z6]),(0,[z2,z3,z8,z63,z12,z5,z6]),(1,[z2,z3,z438,z8,z5,z6]),(0,[z2,z3,z20,z29,z8,z5,z6]),(0,[z2,z3,z25,z4,z21,z5,z6]),(1,[z2,z3,z8,z5,z225,z6])],[(0,[z2,z3,z4,z499,z8,z5,z6]),(0,[z2,z237,z3,z4,z81,z5,z6]),(0,[z2,z3,z4,z148,z21,z5,z6]),(0,[z2,z3,z500,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z501,z5,z6]),(1,[z2,z3,z4,z18,z5,z235])],[(0,[z2,z141,z3,z4,z18,z8,z5]),(0,[z2,z3,z4,z8,z5,z6,z502]),(0,[z2,z3,z93,z8,z5,z6,z186]),(0,[z0,z2,z3,z181,z4,z5,z6]),(0,[z2,z3,z25,z4,z99,z8,z6])],[(0,[z157,z2,z3,z4,z8,z5,z6]),(1,[z2,z4,z8,z5,z115,z6]),(0,[z2,z3,z4,z8,z5,z503,z6]),(0,[z2,z141,z3,z25,z4,z8,z5]),(0,[z2,z3,z29,z480,z8,z5,z6]),(0,[z0,z2,z3,z29,z4,z8,z6]),(1,[z17,z2,z3,z8,z5,z186])],[(0,[z2,z3,z4,z8,z504,z5,z6]),(0,[z96,z147,z2,z4,z8,z5,z6]),(0,[z2,z505,z3,z4,z8,z5,z6]),(0,[z36,z2,z3,z29,z8,z5,z6]),(0,[z2,z3,z506,z4,z8,z5,z6]),(0,[z2,z3,z29,z8,z5,z6,z186]),(0,[z2,z3,z4,z99,z21,z5,z6])],[(0,[z114,z2,z390,z4,z8,z5,z6]),(0,[z114,z14,z3,z4,z8,z5,z6]),(0,[z507,z2,z3,z4,z8,z5,z6]),(0,[z87,z2,z3,z107,z8,z5,z6]),(0,[z17,z2,z3,z92,z8,z5,z6])]],
   [[(0,[z2,z3,z4,z8,z5,z30,z6]),(0,[z245,z2,z3,z4,z8,z5,z30]),(0,[z2,z3,z4,z306,z8,z81,z5]),(0,[z2,z3,z8,z12,z21,z5,z6]),(0,[z305,z2,z3,z8,z12,z5,z6])],[(0,[z508,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z509]),(0,[z2,z3,z4,z8,z5,z510,z6]),(0,[z2,z3,z4,z511,z8,z5,z6]),(0,[z2,z3,z4,z8,z512,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z34])],[(0,[z2,z3,z4,z8,z5,z513,z6]),(0,[z514,z2,z3,z4,z8,z5,z6]),(0,[z96,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z93,z8,z5,z6]),(0,[z2,z3,z4,z99,z8,z6,z34])],[(0,[z2,z3,z4,z8,z5,z6,z515]),(0,[z2,z3,z4,z516,z8,z5,z6])],[(0,[z3,z4,z8,z80,z5,z133,z6]),(0,[z2,z3,z4,z517,z8,z5,z6])],[(0,[z2,z3,z4,z125,z8,z5,z6]),(0,[z17,z2,z3,z8,z12,z5,z6]),(0,[z0,z2,z3,z4,z18,z5,z6])],[(0,[z2,z3,z4,z8,z5,z6,z518]),(0,[z2,z3,z519,z4,z8,z5,z6]),(0,[z131,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z25,z4,z5,z6]),(0,[z2,z3,z4,z386,z21,z5,z6])],[(0,[z72,z2,z3,z4,z8,z81,z6]),(0,[z520,z2,z3,z4,z8,z5,z6]),(0,[z2,z521,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z522,z5,z6]),(0,[z2,z3,z29,z8,z5,z6,z273]),(0,[z2,z3,z4,z8,z74,z5,z6]),(0,[z2,z523,z3,z4,z8,z5,z6]),(0,[z135,z0,z2,z3,z4,z5,z6])]],
   [[(0,[z51,z39,z2,z3,z8,z5,z6]),(0,[z2,z3,z29,z107,z8,z5,z6]),(0,[z2,z3,z29,z27,z8,z5,z6]),(0,[z2,z3,z8,z12,z12,z5,z6]),(0,[z0,z2,z3,z25,z4,z8,z6]),(0,[z2,z3,z25,z4,z8,z5,z6])],[(0,[z524,z2,z3,z4,z8,z5,z6]),(0,[z2,z525,z3,z4,z8,z5,z6])],[(0,[z39,z2,z3,z4,z21,z5,z6]),(0,[z526,z2,z3,z4,z8,z5,z6]),(0,[z69,z2,z3,z4,z8,z5,z89]),(0,[z2,z3,z99,z8,z12,z5,z6])],[(0,[z114,z3,z390,z4,z8,z5,z6]),(0,[z2,z326,z3,z8,z63,z5,z6]),(0,[z0,z2,z3,z4,z21,z5,z6]),(0,[z2,z3,z229,z4,z8,z5,z6])],[(0,[z114,z2,z3,z29,z8,z5,z6]),(0,[z2,z182,z3,z23,z8,z5,z6]),(1,[z164,z2,z3,z4,z5,z6]),(0,[z245,z2,z3,z29,z8,z5,z6]),(0,[z17,z245,z2,z3,z4,z8,z5]),(0,[z0,z9,z2,z3,z4,z8,z6]),(0,[z0,z2,z3,z11,z4,z5,z6]),(0,[z2,z3,z4,z8,z5,z527,z6]),(1,[z0,z2,z3,z4,z21,z6]),(0,[z2,z3,z4,z99,z8,z5,z6])],[(0,[z528,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z529,z4,z8,z5,z6]),(0,[z2,z3,z23,z8,z108,z5,z6]),(0,[z2,z3,z4,z530,z8,z5,z6]),(0,[z69,z2,z3,z4,z8,z5,z116])],[(0,[z2,z3,z23,z8,z12,z5,z6]),(0,[z531,z2,z3,z4,z8,z5,z6]),(0,[z14,z41,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z532,z8,z5,z6]),(0,[z2,z141,z3,z4,z8,z5,z116]),(0,[z2,z3,z121,z29,z8,z5,z6]),(0,[z533,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z534,z4,z8,z5,z6])],[(1,[z3,z4,z8,z5,z54,z6]),(0,[z2,z141,z3,z4,z22,z8,z5]),(0,[z2,z3,z4,z8,z535,z5,z6]),(0,[z0,z2,z3,z4,z8,z6,z34])]],
   [[(0,[z536,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z537,z5,z6]),(0,[z0,z2,z3,z4,z258,z5,z6]),(0,[z2,z3,z538,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z539])],[(0,[z540,z2,z3,z4,z8,z5,z6]),(0,[z1,z2,z3,z107,z8,z5,z6]),(1,[z2,z3,z4,z64,z8,z5]),(0,[z541,z2,z3,z4,z8,z5,z6]),(1,[z2,z3,z4,z8,z248,z6]),(0,[z2,z3,z542,z4,z8,z5,z6]),(0,[z2,z3,z82,z93,z8,z5,z6]),(0,[z2,z3,z11,z4,z99,z8,z6]),(0,[z2,z3,z4,z8,z5,z6,z543]),(0,[z2,z3,z82,z8,z5,z172,z6])],[(0,[z2,z3,z4,z76,z8,z5,z6]),(0,[z14,z2,z3,z140,z8,z5,z6]),(0,[z2,z3,z544,z4,z8,z5,z6]),(0,[z2,z3,z40,z8,z5,z6,z186]),(0,[z96,z2,z3,z4,z81,z5,z6]),(0,[z2,z545,z3,z4,z8,z5,z6]),(0,[z0,z2,z3,z4,z108,z5,z6]),(0,[z17,z2,z3,z4,z8,z5,z172])],[(0,[z2,z3,z546,z4,z8,z5,z6]),(0,[z16,z2,z3,z4,z8,z5,z70]),(0,[z0,z2,z3,z4,z12,z5,z6]),(1,[z2,z4,z8,z5,z6,z383])],[(0,[z14,z13,z3,z4,z8,z5,z6]),(0,[z1,z3,z78,z4,z8,z5,z6]),(1,[z245,z3,z4,z8,z5,z30]),(1,[z520,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z547]),(0,[z2,z3,z4,z21,z21,z5,z6])],[(0,[z2,z3,z4,z8,z252,z5,z6]),(0,[z16,z2,z3,z82,z4,z8,z5]),(0,[z2,z3,z4,z8,z548,z5,z6]),(0,[z2,z3,z159,z29,z8,z5,z6]),(0,[z549,z2,z3,z4,z8,z5,z6]),(1,[z2,z3,z4,z5,z417,z6])],[(0,[z3,z78,z4,z23,z8,z5,z6]),(0,[z2,z3,z4,z8,z407,z5,z6]),(0,[z36,z2,z3,z4,z99,z8,z6]),(0,[z2,z3,z4,z8,z5,z550,z6]),(0,[z2,z3,z4,z551,z8,z5,z6]),(0,[z305,z2,z3,z29,z8,z5,z6]),(1,[z455,z3,z4,z8,z5,z6])],[(0,[z552,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z21,z5,z30,z6]),(0,[z2,z3,z4,z8,z5,z6,z553]),(1,[z0,z2,z143,z3,z4,z6])]],
   [[(0,[z2,z3,z4,z8,z554,z5,z6]),(0,[z2,z555,z3,z4,z8,z5,z6]),(0,[z169,z3,z4,z8,z5,z30,z6]),(0,[z0,z2,z3,z4,z22,z5,z6])],[(0,[z2,z3,z4,z24,z8,z5,z6]),(0,[z41,z2,z3,z4,z21,z5,z6]),(0,[z96,z2,z3,z71,z8,z5,z6]),(0,[z2,z3,z29,z4,z8,z44,z6]),(0,[z0,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z556,z5,z6]),(0,[z2,z3,z557,z4,z8,z5,z6])],[(0,[z558,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z559,z6]),(0,[z560,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z8,z5,z561,z6,z34])],[(0,[z2,z3,z4,z8,z5,z562,z6]),(0,[z2,z3,z4,z122,z8,z5,z6]),(0,[z2,z3,z4,z363,z8,z5,z6]),(0,[z17,z2,z3,z29,z8,z5,z6]),(0,[z2,z3,z4,z8,z563,z5,z6]),(0,[z2,z3,z4,z436,z5,z6,z34])],[(0,[z478,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z564,z8,z5,z6]),(0,[z87,z2,z3,z8,z12,z5,z6]),(0,[z2,z3,z565,z4,z8,z5,z6]),(1,[z0,z2,z3,z29,z4,z6]),(0,[z2,z3,z566,z4,z8,z5,z6]),(0,[z17,z2,z3,z82,z8,z5,z6])],[(0,[z2,z3,z567,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z6]),(0,[z2,z3,z29,z8,z21,z5,z6])],[(0,[z2,z3,z390,z8,z12,z5,z6]),(0,[z2,z3,z4,z8,z568,z5,z6]),(0,[z2,z3,z4,z8,z5,z569,z6]),(0,[z2,z182,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z570,z5,z6]),(0,[z2,z3,z4,z571,z8,z5,z6]),(0,[z2,z3,z4,z572,z8,z5,z6]),(0,[z2,z3,z29,z8,z5,z336,z6]),(0,[z2,z3,z4,z8,z573,z5,z6])],[(1,[z2,z3,z4,z8,z5,z218]),(0,[z14,z2,z3,z8,z12,z5,z6]),(1,[z2,z3,z176,z4,z8,z5]),(0,[z574,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z29,z92,z8,z5,z6]),(1,[z0,z2,z3,z4,z6,z34]),(0,[z2,z3,z4,z8,z5,z146,z6])]],
   [[(0,[z575,z2,z3,z4,z8,z5,z6]),(0,[z9,z2,z4,z8,z5,z10,z6]),(0,[z2,z3,z576,z4,z8,z5,z10]),(0,[z2,z3,z92,z93,z8,z5,z6]),(0,[z2,z3,z92,z8,z5,z172,z6]),(0,[z2,z3,z4,z8,z5,z6,z117])],[(0,[z2,z3,z4,z8,z5,z6,z577]),(0,[z2,z3,z4,z8,z578,z5,z6]),(0,[z196,z2,z3,z29,z8,z5,z6]),(0,[z2,z3,z4,z8,z579,z5,z6])],[(0,[z16,z2,z3,z75,z8,z5,z6]),(0,[z335,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z93,z8,z108,z5,z6]),(0,[z56,z2,z3,z4,z5,z44,z6]),(0,[z2,z3,z580,z4,z8,z5,z6])],[(0,[z147,z2,z3,z76,z8,z5,z6]),(0,[z2,z3,z4,z160,z8,z5,z6]),(0,[z228,z3,z4,z8,z81,z5,z6]),(0,[z2,z3,z93,z8,z12,z5,z6]),(0,[z437,z2,z3,z8,z12,z5,z6]),(0,[z32,z2,z3,z4,z8,z5,z6])],[(0,[z168,z2,z3,z4,z23,z8,z5]),(0,[z36,z2,z3,z581,z8,z5,z6]),(0,[z2,z3,z582,z4,z8,z5,z6]),(0,[z9,z2,z3,z4,z8,z10,z6]),(0,[z2,z3,z29,z8,z108,z5,z6]),(0,[z2,z3,z397,z4,z8,z5,z6]),(1,[z2,z3,z29,z21,z5,z6]),(0,[z583,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z154,z21,z5,z6]),(1,[z2,z3,z299,z8,z5,z6])],[(0,[z0,z2,z3,z4,z63,z5,z6]),(0,[z584,z2,z3,z4,z8,z5,z6]),(0,[z9,z69,z2,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z585]),(0,[z2,z3,z29,z8,z12,z5,z6])],[(0,[z586,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z587,z8,z5,z6]),(0,[z2,z3,z4,z24,z8,z63,z5]),(0,[z2,z3,z4,z588,z8,z5,z6]),(0,[z2,z3,z8,z12,z5,z6,z70]),(0,[z319,z2,z3,z4,z8,z5,z6]),(0,[z589,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z590,z8,z5,z6]),(0,[z2,z3,z4,z579,z21,z5,z6])],[(0,[z41,z2,z3,z4,z8,z5,z6]),(0,[z36,z2,z3,z418,z8,z5,z6]),(0,[z2,z3,z4,z591,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z592,z6]),(0,[z2,z3,z4,z8,z102,z5,z34])]],
   [[(0,[z2,z13,z3,z4,z8,z5,z199]),(0,[z2,z3,z593,z4,z8,z5,z6]),(0,[z594,z2,z3,z4,z8,z5,z6]),(1,[z2,z3,z297,z8,z5,z6]),(0,[z595,z2,z3,z4,z8,z5,z6]),(0,[z0,z51,z2,z3,z4,z5,z6]),(0,[z2,z3,z8,z12,z5,z260,z6]),(0,[z2,z3,z4,z8,z5,z59,z6])],[(0,[z596,z2,z3,z4,z8,z5,z6]),(1,[z16,z3,z4,z8,z5,z70]),(0,[z2,z3,z4,z597,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z598,z6]),(0,[z2,z3,z4,z8,z5,z599,z6]),(0,[z2,z3,z4,z8,z5,z600,z6]),(0,[z2,z3,z261,z99,z8,z5,z6]),(0,[z314,z2,z4,z8,z5,z6,z34])],[(0,[z2,z3,z4,z8,z5,z6,z277]),(0,[z14,z3,z4,z8,z63,z5,z6]),(0,[z157,z2,z3,z4,z8,z63,z6]),(0,[z2,z3,z4,z5,z601,z10,z6]),(2,[z0,z2,z3,z29,z6])],[(0,[z0,z2,z3,z390,z4,z5,z6]),(0,[z169,z16,z3,z4,z8,z5,z6]),(0,[z2,z3,z602,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z603]),(0,[z2,z237,z3,z8,z12,z5,z6]),(0,[z2,z141,z3,z8,z12,z5,z6]),(0,[z604,z2,z3,z4,z8,z5,z6]),(0,[z51,z2,z3,z4,z108,z5,z6]),(0,[z2,z3,z4,z8,z605,z5,z6]),(0,[z2,z3,z4,z18,z22,z5,z6])],[(0,[z2,z606,z3,z4,z8,z5,z6]),(0,[z2,z3,z8,z97,z5,z10,z6]),(0,[z2,z143,z3,z4,z125,z5,z6]),(0,[z607,z2,z3,z4,z8,z5,z6]),(0,[z0,z2,z3,z538,z4,z5,z6]),(0,[z2,z3,z4,z8,z608,z5,z6])],[(0,[z2,z3,z609,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z610,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z611]),(0,[z245,z3,z4,z8,z5,z30,z6]),(0,[z2,z3,z4,z8,z5,z612,z6]),(0,[z9,z2,z3,z8,z12,z5,z6]),(0,[z455,z2,z3,z4,z8,z5,z6])],[(0,[z1,z2,z3,z8,z12,z5,z6]),(0,[z2,z3,z4,z613,z8,z5,z6]),(0,[z9,z2,z143,z4,z8,z5,z6]),(0,[z2,z3,z614,z4,z8,z5,z6])],[(0,[z147,z2,z3,z139,z8,z5,z6]),(1,[z39,z3,z23,z8,z5,z6]),(0,[z2,z3,z4,z615,z8,z5,z6]),(1,[z2,z3,z4,z8,z62,z6]),(0,[z2,z3,z4,z8,z5,z6,z616]),(1,[z36,z3,z4,z8,z80,z6]),(0,[z2,z3,z4,z8,z5,z116,z6]),(0,[z2,z3,z37,z8,z5,z6,z34]),(0,[z2,z3,z25,z4,z8,z5,z34])]],
   [[(0,[z617,z2,z3,z4,z8,z5,z6]),(0,[z618,z2,z3,z4,z8,z5,z6]),(1,[z132,z2,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z619,z6]),(0,[z2,z3,z4,z258,z21,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z70]),(0,[z0,z2,z182,z3,z4,z5,z6]),(0,[z2,z3,z4,z8,z5,z620,z6])],[(0,[z2,z621,z3,z4,z8,z5,z6]),(0,[z622,z2,z3,z4,z8,z5,z6]),(0,[z51,z2,z3,z4,z8,z5,z6]),(0,[z2,z421,z3,z29,z8,z5,z6]),(1,[z2,z3,z29,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z561,z6])],[(0,[z169,z114,z3,z4,z8,z5,z6]),(0,[z0,z147,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z8,z5,z133,z6]),(0,[z2,z3,z40,z92,z8,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z435])],[(0,[z2,z3,z390,z29,z8,z5,z6]),(0,[z69,z2,z3,z4,z8,z5,z30]),(0,[z69,z2,z141,z4,z8,z5,z6]),(1,[z69,z2,z4,z8,z5,z89])],[(0,[z2,z3,z4,z623,z8,z5,z6]),(0,[z168,z2,z3,z4,z8,z5,z6]),(1,[z169,z3,z4,z8,z133,z6]),(0,[z2,z3,z4,z8,z5,z624,z6]),(0,[z2,z3,z4,z8,z5,z625,z6]),(0,[z2,z4,z8,z5,z6,z383,z34])],[(0,[z626,z2,z3,z4,z8,z5,z6]),(0,[z627,z2,z3,z4,z8,z5,z6]),(0,[z68,z2,z4,z8,z63,z5,z6]),(0,[z245,z2,z3,z4,z8,z5,z70]),(0,[z2,z3,z29,z4,z8,z12,z6]),(0,[z280,z0,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z497,z21,z5,z6]),(0,[z2,z3,z25,z4,z8,z95,z6])],[(0,[z2,z3,z29,z8,z63,z5,z6]),(0,[z314,z2,z3,z4,z8,z5,z6])]],
   [[(0,[z2,z13,z3,z4,z8,z5,z6]),(0,[z2,z3,z628,z4,z8,z5,z6]),(0,[z2,z3,z8,z244,z5,z133,z6]),(0,[z245,z2,z3,z82,z4,z8,z5]),(0,[z2,z3,z40,z8,z108,z5,z6])],[(0,[z2,z3,z40,z8,z12,z5,z6]),(0,[z2,z3,z4,z8,z148,z5,z6]),(0,[z2,z3,z4,z8,z5,z629,z6]),(1,[z2,z3,z261,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z95,z6])],[(1,[z3,z4,z8,z451,z5,z6]),(0,[z2,z3,z630,z4,z8,z5,z6]),(0,[z2,z3,z4,z18,z5,z6,z235])],[(0,[z2,z3,z4,z8,z631,z5,z6]),(0,[z39,z2,z3,z107,z8,z5,z6]),(0,[z0,z245,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z632]),(0,[z0,z2,z633,z3,z4,z5,z6])],[(0,[z147,z2,z4,z258,z8,z5,z6]),(0,[z2,z3,z82,z23,z8,z5,z6]),(0,[z2,z3,z4,z8,z62,z5,z6]),(0,[z2,z3,z103,z8,z5,z133,z6]),(0,[z2,z3,z634,z4,z8,z5,z6]),(0,[z635,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z403,z29,z8,z5,z6]),(0,[z2,z3,z29,z82,z8,z5,z6]),(0,[z2,z633,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z242])],[(0,[z2,z3,z170,z4,z107,z8,z5]),(1,[z2,z3,z161,z8,z5,z6]),(0,[z2,z3,z636,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z637,z5,z6]),(0,[z638,z2,z3,z4,z21,z5,z6])],[(0,[z639,z2,z3,z4,z8,z5,z6]),(0,[z16,z245,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z640,z6]),(0,[z2,z3,z4,z258,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z601,z6]),(1,[z2,z3,z4,z57,z5,z6])],[(0,[z2,z641,z3,z4,z8,z5,z6]),(0,[z0,z2,z3,z4,z107,z5,z6]),(0,[z642,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z643,z4,z8,z5,z6]),(0,[z2,z3,z8,z108,z12,z5,z6]),(0,[z2,z3,z4,z8,z401,z5,z6])]],
   [[(0,[z2,z13,z3,z264,z8,z5,z6]),(0,[z2,z3,z644,z4,z8,z5,z6]),(0,[z69,z2,z3,z29,z8,z5,z6]),(0,[z406,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z82,z4,z21,z5,z6])],[(0,[z2,z3,z4,z581,z8,z5,z6]),(0,[z2,z237,z3,z29,z8,z5,z6]),(0,[z645,z2,z3,z4,z8,z5,z6]),(1,[z2,z3,z58,z8,z5,z6])],[(0,[z147,z2,z3,z4,z21,z5,z6]),(0,[z39,z3,z4,z23,z8,z5,z6]),(0,[z2,z3,z4,z8,z646,z5,z6]),(0,[z16,z2,z3,z4,z21,z5,z6]),(0,[z96,z2,z3,z8,z12,z5,z6]),(0,[z647,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z648,z6]),(0,[z2,z3,z4,z8,z5,z217,z6]),(0,[z649,z2,z3,z4,z8,z5,z6])],[(0,[z650,z2,z3,z4,z8,z5,z6]),(0,[z41,z3,z4,z15,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z651,z6]),(0,[z2,z3,z29,z8,z5,z6,z70]),(0,[z2,z3,z4,z8,z5,z6,z652]),(0,[z17,z2,z3,z4,z8,z5,z186]),(0,[z2,z3,z4,z8,z102,z5,z6]),(1,[z2,z3,z4,z8,z102,z34])],[(0,[z2,z3,z8,z5,z190,z6,z70]),(0,[z51,z2,z182,z3,z8,z5,z6]),(0,[z222,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z653,z8,z5,z6]),(0,[z2,z143,z3,z4,z99,z8,z6]),(0,[z2,z3,z4,z8,z5,z417,z6])],[(0,[z9,z2,z3,z4,z8,z148,z6]),(0,[z654,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z172,z6]),(0,[z2,z3,z4,z8,z655,z5,z6])],[(0,[z2,z2,z3,z4,z8,z5,z6]),(0,[z656,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z657]),(0,[z2,z3,z658,z4,z8,z5,z6]),(0,[z2,z3,z8,z12,z5,z30,z6]),(0,[z520,z3,z4,z8,z5,z10,z6]),(0,[z2,z3,z4,z21,z5,z116,z6]),(0,[z2,z3,z4,z8,z659,z5,z6]),(0,[z2,z3,z8,z660,z12,z5,z6])],[(0,[z2,z3,z4,z264,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z661,z6]),(0,[z2,z3,z8,z12,z5,z6,z34]),(0,[z2,z3,z4,z8,z5,z265,z6])]],
   [[(0,[z662,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z25,z8,z12,z5,z6])],[(0,[z2,z3,z4,z663,z8,z5,z6]),(0,[z2,z525,z3,z8,z12,z5,z6]),(0,[z664,z2,z3,z4,z8,z5,z6]),(1,[z2,z3,z8,z5,z561,z6])],[(0,[z2,z3,z4,z8,z665,z5,z6]),(1,[z41,z3,z4,z15,z5,z6]),(0,[z2,z4,z8,z5,z115,z133,z6]),(1,[z222,z2,z3,z4,z8,z5]),(0,[z666,z2,z3,z4,z8,z5,z6])],[(0,[z2,z3,z92,z23,z8,z5,z6]),(0,[z2,z667,z3,z4,z8,z5,z6]),(0,[z638,z2,z3,z4,z8,z5,z6]),(0,[z51,z2,z3,z8,z5,z6,z186]),(0,[z2,z3,z4,z8,z5,z6,z668])],[(0,[z669,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z670,z6]),(0,[z671,z2,z3,z4,z8,z5,z6]),(0,[z2,z4,z8,z148,z5,z116,z6]),(0,[z2,z3,z4,z672,z8,z5,z6]),(0,[z2,z3,z112,z8,z12,z5,z6]),(0,[z2,z3,z4,z8,z673,z5,z6]),(0,[z2,z324,z3,z4,z8,z5,z6])],[(0,[z2,z3,z4,z8,z5,z6,z674]),(0,[z69,z2,z3,z4,z8,z102,z5]),(0,[z339,z0,z2,z3,z4,z5,z6])],[(0,[z2,z3,z221,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z5,z6]),(0,[z2,z141,z3,z4,z8,z5,z89]),(0,[z2,z3,z82,z4,z8,z5,z6])],[(0,[z2,z3,z675,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z660,z5,z6]),(0,[z2,z3,z4,z8,z676,z5,z6]),(0,[z2,z3,z92,z4,z21,z5,z6]),(0,[z2,z3,z4,z677,z8,z5,z6]),(0,[z2,z3,z22,z46,z8,z5,z6]),(0,[z678,z2,z3,z4,z8,z5,z6])]],
   [[(0,[z147,z2,z3,z4,z8,z5,z6]),(0,[z16,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z40,z82,z8,z5,z6]),(0,[z2,z3,z8,z81,z12,z5,z6]),(0,[z679,z2,z3,z4,z8,z5,z6]),(0,[z305,z0,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z21,z5,z95,z6])],[(0,[z2,z3,z680,z4,z8,z5,z6]),(0,[z0,z2,z3,z4,z5,z30,z6]),(0,[z2,z3,z4,z8,z5,z6,z681]),(1,[z2,z3,z576,z4,z8,z5]),(0,[z0,z2,z3,z11,z4,z8,z6]),(0,[z2,z3,z4,z8,z5,z101,z6]),(0,[z2,z3,z682,z4,z21,z5,z6])],[(0,[z2,z3,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z683,z6]),(0,[z684,z2,z3,z4,z8,z5,z6]),(0,[z2,z685,z3,z4,z8,z5,z6]),(0,[z169,z2,z3,z4,z99,z8,z6]),(1,[z2,z3,z4,z5,z601,z6]),(0,[z2,z3,z4,z8,z5,z686,z6]),(0,[z2,z3,z11,z4,z21,z5,z6]),(0,[z2,z3,z687,z4,z8,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z34]),(0,[z2,z3,z4,z99,z8,z101,z6]),(0,[z2,z3,z4,z8,z59,z217,z6])],[(1,[z2,z326,z3,z8,z5,z6]),(0,[z132,z2,z3,z4,z8,z5,z6]),(0,[z2,z182,z3,z4,z21,z5,z6]),(1,[z2,z3,z4,z401,z5,z6]),(0,[z2,z3,z4,z688,z8,z5,z6]),(0,[z2,z3,z4,z22,z21,z5,z6])],[(0,[z2,z3,z4,z15,z21,z5,z6]),(0,[z2,z3,z4,z75,z8,z5,z6]),(0,[z2,z4,z258,z8,z81,z5,z6]),(0,[z2,z689,z3,z4,z8,z5,z6]),(0,[z28,z2,z3,z4,z21,z5,z6])],[(0,[z2,z3,z4,z8,z134,z5,z6]),(0,[z549,z2,z3,z8,z12,z5,z6]),(0,[z2,z3,z4,z690,z8,z5,z6])],[(0,[z2,z3,z4,z8,z5,z6,z691]),(0,[z2,z3,z92,z4,z108,z5,z6])],[(0,[z2,z3,z4,z290,z8,z5,z6]),(0,[z36,z2,z3,z4,z21,z5,z6]),(0,[z2,z692,z3,z4,z8,z5,z6]),(0,[z3,z4,z8,z451,z81,z5,z6]),(0,[z2,z3,z4,z8,z5,z6,z693]),(1,[z0,z2,z3,z29,z5,z6])]],
   [[(0,[z39,z2,z3,z8,z12,z5,z6]),(0,[z17,z39,z2,z3,z8,z5,z6]),(0,[z2,z694,z3,z4,z8,z5,z6]),(1,[z2,z3,z581,z8,z5,z6]),(0,[z2,z695,z3,z4,z8,z5,z6]),(1,[z51,z2,z3,z108,z5,z6])],[(0,[z696,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z697,z4,z8,z5,z6]),(0,[z2,z3,z297,z4,z8,z5,z6]),(0,[z2,z3,z576,z4,z8,z5,z6]),(0,[z0,z2,z3,z8,z12,z5,z6]),(0,[z2,z3,z4,z21,z5,z648,z6])],[(0,[z698,z2,z3,z4,z8,z5,z6]),(0,[z699,z2,z3,z4,z8,z5,z6])],[(1,[z2,z3,z418,z8,z5,z6]),(0,[z2,z3,z700,z4,z8,z5,z6]),(0,[z2,z3,z4,z21,z5,z6,z34])],[(0,[z701,z2,z3,z4,z8,z5,z6]),(1,[z2,z4,z8,z252,z5,z6]),(0,[z2,z3,z4,z8,z5,z104,z6]),(0,[z245,z2,z3,z4,z8,z102,z5])],[(0,[z147,z2,z3,z4,z8,z5,z277]),(0,[z702,z2,z3,z4,z8,z5,z6]),(0,[z703,z2,z3,z4,z8,z5,z6]),(0,[z2,z3,z92,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z447,z5,z6])],[(0,[z2,z3,z78,z4,z21,z5,z6]),(0,[z169,z2,z3,z4,z8,z5,z6]),(0,[z2,z182,z3,z8,z12,z5,z6]),(0,[z2,z3,z4,z363,z8,z81,z5])],[(0,[z114,z2,z4,z258,z8,z5,z6]),(0,[z2,z3,z4,z8,z704,z5,z6]),(0,[z96,z2,z237,z4,z8,z5,z6]),(0,[z2,z3,z705,z4,z8,z5,z6]),(0,[z0,z664,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z8,z101,z6]),(0,[z2,z3,z682,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z706,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z157,z2,z3,z4,z8,z6]),(0,[z2,z3,z261,z8,z5,z6]),(0,[z2,z3,z8,z707,z5,z6])],[(0,[z114,z390,z8,z12,z5,z6]),(0,[z2,z3,z160,z8,z5,z6]),(0,[z2,z3,z4,z708,z5,z6])],[(0,[z2,z3,z4,z709,z5,z6]),(0,[z2,z694,z107,z8,z5,z6]),(0,[z0,z2,z3,z710,z5,z6])],[(0,[z2,z3,z4,z711,z5,z6]),(0,[z2,z3,z4,z21,z338,z6]),(0,[z0,z2,z3,z29,z133,z6]),(0,[z69,z2,z296,z3,z8,z5]),(0,[z0,z2,z3,z4,z673,z6]),(0,[z2,z3,z37,z5,z308,z6])],[(0,[z0,z162,z2,z3,z4,z6]),(0,[z2,z3,z8,z5,z712,z6]),(0,[z2,z3,z161,z8,z5,z6]),(0,[z2,z3,z170,z4,z8,z5]),(0,[z9,z4,z8,z54,z10,z6]),(0,[z2,z3,z4,z535,z21,z6]),(0,[z2,z3,z29,z22,z5,z59]),(0,[z2,z3,z4,z5,z713,z6]),(0,[z2,z3,z82,z8,z5,z172]),(0,[z0,z2,z3,z714,z5,z6]),(0,[z2,z3,z8,z715,z217,z6])],[(0,[z0,z2,z641,z3,z4,z6]),(0,[z9,z2,z538,z4,z8,z6])],[(0,[z2,z3,z29,z8,z5,z277]),(0,[z0,z2,z3,z290,z5,z6]),(0,[z2,z3,z716,z8,z5,z6])],[(0,[z2,z3,z8,z5,z717,z6]),(0,[z2,z3,z29,z8,z12,z6])],[(0,[z2,z3,z4,z718,z8,z5]),(0,[z2,z3,z58,z8,z5,z6]),(0,[z2,z37,z8,z5,z6,z383])],[(0,[z2,z3,z139,z8,z5,z277]),(0,[z2,z3,z8,z5,z719,z6]),(0,[z0,z2,z3,z29,z95,z6])],[(0,[z639,z114,z4,z8,z5,z6]),(0,[z0,z2,z3,z4,z6,z585]),(0,[z2,z3,z4,z720,z5,z6]),(0,[z17,z2,z345,z3,z8,z5])],[(0,[z14,z3,z29,z63,z5,z6]),(0,[z2,z4,z5,z104,z115,z6]),(0,[z2,z3,z47,z53,z5,z6])],[(0,[z2,z3,z721,z4,z8,z5])],[(0,[z2,z3,z4,z8,z5,z199]),(0,[z2,z3,z4,z8,z5,z722]),(0,[z2,z3,z4,z723,z5,z6]),(0,[z0,z2,z3,z20,z29,z6]),(0,[z0,z2,z3,z25,z4,z95])],[(0,[z2,z182,z724,z8,z5,z6]),(0,[z725,z3,z4,z8,z5,z6])],[(0,[z0,z2,z3,z4,z84,z6]),(0,[z2,z4,z8,z5,z726,z6]),(0,[z2,z727,z3,z8,z5,z6]),(0,[z2,z3,z159,z8,z5,z336]),(0,[z2,z3,z728,z4,z5,z6]),(0,[z2,z3,z729,z8,z217,z6])]],
   [[(0,[z2,z3,z8,z244,z134,z5])],[(0,[z2,z3,z581,z21,z5,z6]),(0,[z69,z2,z3,z88,z8,z5]),(0,[z2,z3,z730,z8,z5,z6]),(0,[z2,z3,z4,z18,z5,z731])],[(0,[z2,z3,z8,z5,z732,z6]),(0,[z2,z3,z4,z5,z6,z733])],[(0,[z2,z3,z734,z8,z5,z6]),(0,[z0,z169,z2,z3,z29,z6]),(0,[z36,z3,z4,z366,z80,z6]),(0,[z2,z3,z8,z735,z5,z6]),(0,[z2,z3,z4,z8,z5,z736]),(0,[z2,z3,z58,z22,z5,z59])],[(0,[z0,z1,z3,z78,z5,z6]),(0,[z2,z3,z4,z8,z5,z737]),(0,[z2,z3,z418,z21,z5,z6]),(0,[z0,z2,z3,z4,z6,z616]),(0,[z2,z3,z738,z8,z5,z6]),(0,[z2,z3,z29,z436,z5,z6]),(0,[z2,z3,z8,z12,z6,z355]),(0,[z455,z4,z8,z5,z6,z383])],[(0,[z2,z3,z4,z739,z5,z6]),(0,[z2,z3,z8,z740,z5,z6]),(0,[z2,z3,z8,z741,z5,z6]),(0,[z2,z3,z8,z12,z415,z6]),(0,[z319,z2,z3,z45,z5,z6])],[(0,[z2,z3,z221,z8,z5,z243]),(0,[z157,z2,z3,z290,z8,z6]),(0,[z169,z164,z3,z4,z133,z6]),(0,[z2,z3,z82,z75,z8,z5]),(0,[z0,z2,z3,z4,z65,z6]),(0,[z69,z2,z4,z8,z462,z5])],[(0,[z114,z390,z29,z8,z5,z6]),(0,[z2,z3,z264,z21,z5,z6]),(0,[z2,z3,z4,z8,z5,z742]),(0,[z14,z4,z252,z63,z5,z6]),(0,[z2,z3,z743,z8,z5,z6])],[(0,[z0,z2,z13,z3,z29,z6]),(0,[z0,z335,z2,z3,z4,z6]),(0,[z2,z3,z576,z4,z8,z5]),(0,[z2,z3,z29,z18,z5,z235])],[(0,[z2,z3,z744,z4,z8,z5])],[(0,[z2,z3,z61,z8,z12,z6]),(0,[z2,z3,z4,z306,z8,z248]),(0,[z0,z2,z3,z4,z625,z6])],[(0,[z245,z3,z8,z12,z5,z30]),(0,[z0,z2,z477,z3,z4,z6]),(0,[z520,z3,z8,z12,z5,z6]),(0,[z2,z3,z729,z8,z5,z6])],[(0,[z241,z157,z2,z3,z4,z6]),(0,[z2,z3,z8,z5,z745,z6]),(0,[z2,z3,z4,z8,z5,z746]),(0,[z72,z2,z3,z29,z8,z6]),(0,[z3,z4,z8,z747,z5,z6]),(0,[z3,z8,z12,z5,z54,z6]),(0,[z2,z3,z748,z21,z5,z6])],[(0,[z2,z3,z4,z749,z5,z6]),(0,[z0,z2,z3,z418,z5,z6]),(0,[z87,z222,z2,z3,z8,z5]),(0,[z2,z3,z750,z8,z5,z6]),(0,[z2,z3,z4,z8,z95,z751])],[(0,[z0,z2,z3,z29,z5,z6]),(0,[z2,z3,z37,z21,z5,z6])],[(0,[z2,z3,z581,z8,z5,z6]),(0,[z0,z2,z4,z252,z5,z6]),(0,[z2,z3,z752,z8,z5,z6]),(0,[z2,z182,z325,z8,z5,z6])]],
   [[(0,[z2,z3,z753,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z754]),(0,[z2,z3,z8,z755,z5,z6]),(0,[z2,z8,z12,z5,z6,z383]),(0,[z2,z3,z4,z5,z756,z6])],[(0,[z0,z586,z2,z3,z4,z6]),(0,[z2,z3,z4,z757,z5,z6]),(0,[z130,z2,z3,z4,z66,z5]),(0,[z2,z3,z8,z758,z5,z6]),(0,[z2,z3,z25,z4,z8,z751])],[(0,[z2,z4,z8,z5,z759,z6]),(0,[z2,z3,z760,z8,z5,z6]),(0,[z2,z3,z8,z5,z761,z6]),(0,[z762,z3,z4,z8,z5,z6])],[(0,[z2,z4,z8,z252,z5,z6]),(0,[z157,z14,z3,z4,z63,z6]),(0,[z87,z0,z2,z40,z5,z6]),(0,[z0,z9,z69,z2,z4,z6]),(0,[z2,z3,z8,z763,z5,z6]),(0,[z2,z3,z682,z154,z5,z6]),(0,[z2,z3,z764,z8,z5,z6])],[(0,[z2,z3,z765,z8,z5,z6]),(0,[z2,z3,z29,z176,z8,z5]),(0,[z0,z2,z3,z75,z5,z6]),(0,[z2,z3,z75,z21,z5,z6]),(0,[z87,z2,z8,z5,z6,z185]),(0,[z2,z3,z29,z8,z578,z6]),(0,[z2,z3,z297,z8,z248,z6]),(0,[z192,z2,z3,z181,z5,z6])],[(0,[z2,z3,z264,z8,z5,z6]),(0,[z2,z3,z4,z766,z5,z6]),(0,[z0,z39,z3,z23,z5,z6]),(0,[z767,z2,z3,z4,z5,z6]),(0,[z2,z3,z8,z768,z5,z6]),(0,[z2,z3,z8,z5,z265,z6]),(0,[z2,z3,z4,z8,z5,z731]),(0,[z2,z3,z4,z436,z102,z34])],[(0,[z2,z3,z769,z8,z5,z6]),(0,[z0,z2,z3,z71,z5,z6]),(0,[z2,z3,z4,z770,z5,z6]),(0,[z2,z143,z771,z3,z4,z6]),(0,[z2,z3,z4,z249,z21,z6])],[(0,[z39,z3,z149,z23,z8,z5]),(0,[z2,z3,z290,z21,z5,z6]),(0,[z0,z2,z3,z25,z4,z435])],[(0,[z772,z157,z2,z3,z8,z6]),(0,[z2,z3,z4,z773,z5,z6]),(0,[z0,z2,z3,z4,z651,z6]),(0,[z0,z2,z141,z3,z25,z4]),(0,[z2,z3,z25,z29,z8,z95])],[(0,[z2,z3,z29,z8,z494,z6]),(0,[z2,z3,z4,z24,z8,z5]),(0,[z2,z3,z774,z8,z5,z6]),(0,[z0,z2,z421,z3,z29,z6]),(0,[z2,z3,z4,z775,z5,z6])],[(0,[z2,z3,z363,z8,z12,z5]),(0,[z0,z2,z3,z12,z101,z6]),(0,[z2,z3,z748,z8,z5,z6]),(0,[z2,z3,z436,z5,z561,z6])],[(0,[z2,z3,z4,z363,z8,z248]),(0,[z2,z3,z29,z8,z570,z6]),(0,[z2,z3,z29,z8,z5,z776]),(0,[z2,z3,z4,z8,z5,z777]),(0,[z314,z2,z4,z21,z5,z6]),(1,[z2,z3,z4,z8,z751])],[(0,[z2,z3,z4,z778,z5,z6]),(0,[z0,z2,z3,z4,z419,z6]),(0,[z0,z2,z3,z29,z12,z6]),(0,[z2,z3,z779,z8,z5,z6]),(0,[z2,z3,z37,z8,z5,z6]),(0,[z780,z2,z4,z8,z5,z6])],[(0,[z2,z3,z4,z8,z781,z6]),(0,[z2,z3,z782,z8,z5,z6]),(0,[z3,z4,z8,z783,z5,z6]),(0,[z2,z3,z8,z5,z784,z6]),(0,[z2,z3,z4,z785,z5,z6]),(0,[z0,z2,z3,z4,z422,z6])],[(0,[z68,z2,z8,z12,z5,z6]),(0,[z2,z3,z29,z8,z248,z6]),(0,[z0,z2,z3,z25,z29,z6])],[(0,[z0,z2,z3,z140,z5,z6]),(0,[z0,z2,z3,z29,z15,z6])]],
   [[(0,[z2,z3,z4,z786,z8,z5]),(0,[z787,z2,z3,z8,z5,z6]),(0,[z2,z3,z8,z788,z5,z6])],[(0,[z2,z3,z176,z8,z244,z5]),(0,[z245,z3,z29,z8,z5,z30]),(0,[z2,z3,z789,z8,z5,z6]),(0,[z2,z208,z4,z81,z5,z6]),(0,[z520,z3,z29,z8,z5,z6]),(0,[z2,z3,z93,z790,z5,z6])],[(0,[z2,z3,z75,z8,z5,z6]),(0,[z245,z2,z3,z299,z8,z5]),(0,[z2,z3,z4,z8,z5,z751])],[(0,[z2,z3,z791,z8,z5,z6]),(0,[z2,z3,z4,z64,z21,z5]),(0,[z2,z3,z8,z5,z792,z6]),(0,[z2,z3,z4,z793,z5,z6]),(0,[z455,z3,z29,z8,z5,z6])],[(0,[z228,z3,z4,z21,z5,z6]),(0,[z2,z794,z4,z8,z5,z6]),(0,[z314,z4,z8,z5,z6,z117])],[(0,[z2,z3,z290,z8,z5,z6]),(0,[z68,z14,z4,z63,z5,z6]),(0,[z0,z157,z2,z3,z4,z6]),(0,[z2,z3,z795,z8,z62,z6]),(0,[z2,z3,z4,z66,z21,z5]),(0,[z69,z2,z636,z4,z8,z5]),(0,[z0,z796,z2,z3,z4,z5])],[(0,[z2,z3,z593,z8,z12,z6]),(0,[z2,z3,z797,z4,z8,z5]),(0,[z2,z3,z46,z21,z5,z6]),(0,[z2,z3,z8,z798,z5,z6])],[(0,[z1,z3,z799,z8,z5,z6]),(0,[z169,z164,z2,z3,z4,z6]),(0,[z96,z2,z297,z81,z5,z6])],[(0,[z2,z3,z24,z290,z8,z5]),(0,[z2,z4,z8,z5,z6,z800]),(0,[z2,z3,z4,z801,z5,z6]),(0,[z2,z3,z802,z8,z5,z6]),(0,[z3,z4,z5,z601,z54,z6])],[(0,[z314,z2,z4,z8,z5,z6]),(0,[z2,z3,z8,z249,z152,z6]),(0,[z319,z0,z2,z3,z29,z6]),(0,[z2,z3,z152,z21,z5,z6])],[(0,[z0,z241,z2,z3,z4,z6]),(0,[z132,z2,z176,z4,z8,z5]),(0,[z2,z3,z4,z803,z5,z6]),(0,[z16,z3,z4,z8,z5,z804]),(0,[z2,z395,z4,z8,z5,z89]),(0,[z2,z3,z8,z805,z5,z6]),(0,[z2,z3,z25,z4,z8,z256])],[],[(0,[z2,z3,z4,z8,z5,z806]),(0,[z2,z3,z4,z807,z5,z6]),(0,[z0,z2,z326,z3,z5,z6]),(0,[z2,z3,z808,z8,z5,z6]),(0,[z169,z3,z8,z12,z133,z6]),(0,[z809,z2,z3,z8,z5,z6]),(0,[z0,z2,z810,z4,z5,z6])],[(0,[z2,z3,z29,z8,z5,z811])],[(0,[z2,z812,z3,z8,z5,z6]),(0,[z813,z3,z4,z8,z5,z6]),(0,[z2,z3,z814,z8,z5,z6]),(0,[z3,z219,z8,z5,z54,z6]),(0,[z2,z3,z29,z576,z8,z5]),(0,[z2,z3,z4,z53,z5,z6]),(0,[z0,z2,z3,z229,z4,z6])],[(0,[z0,z2,z3,z4,z309,z6]),(0,[z130,z2,z143,z3,z4,z6]),(0,[z2,z3,z29,z8,z113,z6]),(0,[z2,z3,z53,z12,z5,z6])]],
   [[(0,[z2,z3,z4,z8,z815,z6]),(0,[z2,z816,z4,z8,z5,z6]),(0,[z2,z3,z57,z12,z5,z6])],[(0,[z2,z3,z8,z817,z5,z6]),(0,[z2,z3,z4,z818,z8,z5]),(0,[z2,z3,z819,z4,z8,z5]),(0,[z56,z2,z3,z29,z4,z6])],[(0,[z228,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z820,z6]),(0,[z192,z2,z3,z5,z260,z6])],[(0,[z87,z2,z360,z8,z5,z6]),(0,[z0,z36,z2,z3,z4,z6]),(0,[z2,z3,z4,z821,z5,z6]),(0,[z2,z3,z822,z8,z5,z6]),(0,[z0,z823,z3,z4,z5,z6])],[(0,[z2,z3,z824,z8,z5,z6]),(0,[z2,z3,z4,z825,z5,z6]),(0,[z3,z4,z8,z5,z6,z804]),(0,[z2,z3,z46,z8,z5,z6]),(0,[z455,z3,z4,z8,z102,z34])],[(0,[z0,z68,z2,z4,z5,z6]),(0,[z157,z2,z3,z4,z64,z8])],[(0,[z16,z3,z29,z8,z5,z70]),(0,[z0,z2,z143,z3,z161,z6]),(0,[z2,z3,z403,z27,z5,z6]),(0,[z0,z2,z3,z4,z6,z273])],[(0,[z2,z3,z4,z66,z5,z601]),(0,[z2,z3,z29,z8,z535,z6]),(0,[z2,z3,z37,z436,z5,z6])],[(0,[z132,z2,z4,z5,z104,z6]),(0,[z2,z3,z8,z826,z5,z6]),(0,[z0,z2,z3,z29,z92,z6]),(0,[z2,z3,z4,z21,z5,z827])],[(0,[z0,z2,z3,z4,z64,z5]),(0,[z96,z2,z160,z81,z5,z6]),(0,[z2,z3,z29,z8,z255,z6]),(0,[z2,z3,z8,z12,z492,z6])],[(0,[z2,z3,z29,z8,z257,z6]),(0,[z3,z4,z8,z5,z6,z828]),(0,[z2,z3,z829,z8,z5,z6]),(0,[z2,z3,z830,z8,z5,z6]),(0,[z2,z3,z8,z12,z102,z34]),(0,[z0,z2,z3,z831,z5,z6])],[(0,[z2,z3,z4,z8,z5,z832]),(0,[z2,z3,z4,z833,z5,z6]),(0,[z2,z3,z4,z5,z834,z6]),(0,[z2,z3,z4,z835,z8,z5]),(0,[z87,z2,z8,z291,z5,z6]),(0,[z836,z3,z4,z8,z5,z6]),(0,[z2,z3,z837,z8,z5,z6])],[(0,[z838,z390,z4,z8,z5,z6]),(0,[z2,z3,z839,z8,z5,z6]),(0,[z147,z4,z8,z548,z5,z6]),(0,[z0,z2,z3,z149,z4,z5]),(0,[z2,z3,z840,z8,z5,z6]),(0,[z157,z2,z326,z3,z8,z6]),(0,[z2,z3,z29,z8,z62,z6]),(0,[z607,z2,z40,z8,z5,z6]),(0,[z2,z3,z8,z5,z841,z6]),(0,[z9,z2,z576,z4,z8,z10])],[(0,[z2,z3,z8,z12,z5,z199]),(0,[z168,z2,z3,z8,z12,z5]),(0,[z0,z2,z3,z4,z414,z6]),(0,[z132,z2,z29,z8,z5,z6]),(0,[z0,z222,z2,z3,z4,z5]),(0,[z0,z2,z4,z6,z383,z34])],[],[(0,[z2,z326,z3,z64,z8,z5]),(0,[z2,z3,z8,z842,z5,z6]),(0,[z0,z2,z3,z4,z73,z6]),(0,[z0,z843,z2,z3,z4,z5])]],
   [[(0,[z520,z3,z576,z4,z8,z5]),(0,[z0,z2,z3,z29,z6,z89]),(0,[z0,z2,z3,z29,z173,z6]),(0,[z0,z294,z2,z3,z4,z6])],[(0,[z1,z3,z481,z8,z5,z6]),(0,[z520,z3,z4,z5,z601,z6]),(0,[z69,z2,z29,z8,z5,z89]),(0,[z2,z4,z844,z8,z5,z6]),(0,[z3,z4,z21,z5,z6,z117])],[(0,[z169,z3,z29,z8,z133,z6]),(0,[z2,z3,z845,z8,z5,z6]),(0,[z0,z196,z2,z3,z29,z6])],[(0,[z0,z169,z114,z3,z4,z6]),(0,[z2,z3,z846,z8,z5,z6]),(0,[z222,z2,z3,z8,z108,z5]),(0,[z0,z9,z2,z3,z4,z6]),(0,[z2,z3,z8,z12,z5,z736]),(0,[z3,z8,z5,z561,z6,z117]),(0,[z314,z2,z4,z5,z308,z6])],[(0,[z2,z3,z8,z5,z847,z6]),(0,[z2,z3,z183,z21,z5,z6]),(0,[z130,z3,z4,z5,z54,z6]),(0,[z0,z2,z3,z5,z561,z6]),(0,[z0,z314,z2,z4,z8,z6]),(0,[z3,z4,z436,z5,z6,z117]),(0,[z314,z2,z4,z436,z5,z6])],[(0,[z2,z3,z4,z848,z8,z5]),(0,[z157,z68,z2,z4,z8,z6]),(0,[z2,z3,z849,z8,z5,z6]),(0,[z2,z3,z850,z8,z5,z6]),(0,[z2,z3,z4,z5,z851,z6]),(0,[z2,z3,z4,z21,z5,z852])],[(0,[z2,z3,z4,z8,z5,z853]),(0,[z2,z3,z4,z8,z5,z827]),(0,[z2,z3,z854,z8,z5,z6]),(0,[z3,z4,z8,z5,z804,z70]),(0,[z0,z2,z3,z31,z4,z6]),(0,[z2,z3,z8,z5,z715,z6]),(0,[z809,z2,z3,z374,z8,z6])],[(1,[z3,z4,z8,z855,z6]),(0,[z2,z3,z856,z8,z5,z6]),(0,[z2,z3,z363,z183,z8,z5]),(0,[z0,z2,z3,z4,z271,z6])],[(0,[z2,z3,z4,z8,z857,z5]),(0,[z0,z2,z3,z161,z8,z6]),(0,[z2,z3,z12,z21,z5,z6]),(0,[z2,z858,z4,z8,z5,z6])],[(0,[z2,z3,z859,z8,z5,z6]),(0,[z3,z4,z8,z80,z6,z577])],[(0,[z14,z3,z4,z24,z63,z5]),(0,[z0,z2,z3,z4,z6,z124])],[(0,[z699,z0,z2,z3,z4,z6]),(0,[z2,z3,z4,z8,z5,z860]),(0,[z2,z3,z8,z5,z6,z861]),(0,[z0,z0,z2,z3,z29,z6])],[(0,[z2,z3,z4,z862,z5,z6]),(0,[z2,z3,z863,z8,z5,z6]),(0,[z96,z2,z4,z864,z5,z6]),(0,[z2,z3,z21,z5,z50,z6]),(0,[z2,z3,z865,z8,z5,z6])],[(0,[z2,z3,z866,z8,z5,z6]),(0,[z0,z9,z147,z2,z4,z6]),(0,[z772,z2,z3,z8,z5,z6]),(0,[z2,z3,z29,z170,z8,z5]),(0,[z2,z3,z397,z8,z12,z6])],[(0,[z2,z3,z867,z8,z5,z6]),(0,[z28,z3,z4,z63,z5,z6]),(0,[z0,z2,z3,z4,z578,z6]),(0,[z2,z3,z397,z40,z8,z6])],[(0,[z0,z2,z3,z29,z258,z6]),(0,[z2,z141,z384,z4,z8,z5]),(0,[z3,z4,z8,z5,z6,z868])]],
   [[(0,[z2,z3,z312,z29,z8,z6]),(0,[z0,z132,z2,z4,z5,z6]),(0,[z164,z2,z4,z5,z115,z6]),(0,[z2,z3,z29,z8,z102,z34]),(0,[z0,z2,z3,z159,z4,z6]),(0,[z2,z3,z4,z99,z308,z6])],[(0,[z2,z3,z869,z8,z5,z6]),(0,[z96,z228,z4,z8,z5,z6]),(0,[z870,z3,z4,z8,z5,z6])],[(0,[z2,z3,z183,z8,z5,z6]),(0,[z2,z3,z871,z8,z5,z6]),(0,[z2,z421,z20,z8,z5,z6]),(0,[z0,z762,z3,z4,z5,z6])],[(0,[z114,z606,z4,z8,z5,z6]),(0,[z0,z2,z3,z4,z494,z6]),(0,[z2,z3,z4,z8,z5,z852]),(0,[z872,z3,z4,z8,z5,z6]),(0,[z0,z2,z3,z29,z6,z235])],[(0,[z2,z3,z311,z8,z5,z6]),(0,[z2,z4,z864,z81,z5,z6]),(0,[z3,z29,z8,z451,z5,z6]),(0,[z2,z3,z873,z4,z8,z6]),(0,[z0,z2,z3,z4,z6,z355]),(0,[z0,z874,z2,z3,z5,z6])],[(0,[z2,z3,z8,z875,z5,z6]),(0,[z2,z876,z4,z8,z5,z6]),(0,[z877,z3,z4,z8,z5,z6]),(0,[z0,z2,z3,z4,z415,z6]),(0,[z339,z0,z2,z3,z29,z6])],[(0,[z69,z2,z3,z299,z8,z5]),(0,[z51,z2,z3,z397,z4,z6]),(0,[z0,z2,z3,z4,z364,z6]),(0,[z455,z3,z37,z8,z5,z6])],[(0,[z2,z3,z878,z4,z5,z6]),(0,[z2,z3,z879,z8,z5,z6]),(0,[z2,z3,z29,z8,z338,z6]),(0,[z2,z3,z4,z864,z5,z6]),(0,[z72,z2,z3,z297,z8,z6]),(0,[z2,z3,z92,z136,z5,z6]),(0,[z2,z3,z29,z8,z5,z880]),(0,[z2,z4,z8,z5,z6,z881]),(0,[z2,z3,z882,z21,z5,z6])],[(0,[z2,z883,z4,z8,z5,z6]),(0,[z96,z2,z538,z4,z5,z6]),(0,[z0,z2,z3,z4,z248,z6])],[(0,[z2,z3,z4,z884,z5,z6]),(0,[z885,z2,z3,z4,z8,z6]),(0,[z0,z2,z3,z297,z5,z6]),(0,[z2,z3,z682,z108,z5,z6]),(0,[z2,z3,z29,z8,z655,z6])],[(0,[z2,z3,z8,z886,z5,z6]),(0,[z0,z2,z143,z3,z12,z6]),(0,[z2,z3,z21,z5,z561,z6])],[(0,[z2,z3,z4,z8,z5,z887]),(0,[z2,z3,z888,z8,z5,z6]),(0,[z16,z2,z296,z3,z8,z5]),(0,[z0,z2,z3,z29,z6,z186])],[(0,[z68,z14,z4,z8,z5,z6]),(0,[z0,z2,z3,z4,z381,z6]),(0,[z2,z3,z8,z889,z5,z6]),(0,[z222,z2,z3,z4,z21,z5]),(0,[z0,z2,z3,z29,z29,z6]),(0,[z0,z455,z3,z4,z6,z34])],[(0,[z2,z3,z890,z8,z5,z6]),(0,[z2,z421,z40,z8,z5,z6]),(0,[z2,z891,z3,z8,z5,z6])],[(0,[z51,z2,z3,z537,z5,z6]),(0,[z168,z2,z3,z82,z8,z5]),(1,[z3,z4,z783,z5,z6]),(0,[z164,z2,z3,z4,z134,z5]),(0,[z2,z3,z8,z892,z5,z6]),(0,[z2,z3,z8,z5,z893,z6]),(0,[z0,z2,z3,z29,z22,z6])],[(0,[z2,z3,z4,z8,z5,z894]),(0,[z2,z182,z107,z21,z5,z6]),(0,[z2,z3,z29,z5,z601,z6]),(0,[z0,z2,z3,z29,z6,z435]),(0,[z2,z3,z29,z8,z364,z6]),(0,[z0,z895,z2,z3,z4,z5])]],
   [[(0,[z0,z650,z2,z3,z4,z6])],[(0,[z0,z2,z3,z29,z40,z6]),(0,[z896,z3,z4,z8,z5,z6])],[(0,[z2,z3,z897,z8,z5,z6]),(0,[z2,z3,z82,z254,z8,z5]),(0,[z2,z182,z480,z8,z5,z6]),(0,[z2,z3,z4,z8,z898,z6]),(0,[z2,z3,z397,z92,z4,z6])],[(0,[z51,z2,z3,z45,z5,z6])],[(0,[z0,z2,z3,z264,z5,z6]),(0,[z2,z3,z4,z62,z21,z6]),(0,[z899,z2,z4,z8,z5,z6]),(0,[z900,z3,z4,z8,z5,z6]),(0,[z0,z2,z3,z29,z6,z273]),(0,[z2,z3,z29,z8,z527,z6])],[(0,[z2,z3,z8,z244,z5,z6]),(0,[z0,z2,z324,z3,z29,z6]),(0,[z2,z3,z29,z5,z417,z6]),(0,[z2,z3,z882,z8,z5,z6])],[(0,[z2,z3,z76,z8,z5,z218]),(0,[z0,z39,z2,z3,z29,z6]),(0,[z0,z2,z3,z4,z610,z6]),(0,[z2,z4,z8,z252,z62,z6]),(0,[z0,z2,z3,z29,z148,z6]),(0,[z0,z2,z3,z682,z4,z6]),(0,[z0,z455,z3,z4,z5,z6]),(0,[z0,z2,z3,z37,z8,z6]),(0,[z2,z3,z22,z46,z5,z59])],[(0,[z2,z3,z4,z901,z8,z6]),(0,[z0,z67,z2,z3,z4,z6])],[(0,[z2,z3,z8,z5,z902,z6])],[(0,[z0,z69,z2,z3,z25,z4]),(0,[z0,z2,z3,z121,z29,z6]),(0,[z314,z2,z8,z12,z5,z6]),(0,[z0,z2,z903,z4,z5,z6]),(0,[z0,z2,z3,z229,z5,z6])],[(0,[z245,z3,z614,z4,z8,z5]),(0,[z195,z2,z40,z8,z5,z6]),(0,[z2,z3,z4,z306,z8,z5])],[(0,[z2,z3,z21,z5,z190,z6])],[(0,[z2,z3,z904,z8,z5,z6]),(0,[z2,z3,z29,z905,z8,z5]),(0,[z56,z2,z3,z29,z5,z6]),(0,[z0,z455,z2,z3,z4,z6])],[(0,[z2,z182,z107,z8,z5,z6]),(0,[z3,z4,z8,z906,z5,z6]),(0,[z3,z4,z451,z21,z5,z6]),(0,[z3,z8,z97,z5,z54,z6]),(0,[z26,z0,z2,z3,z29,z6])],[(0,[z114,z483,z4,z8,z5,z6]),(0,[z907,z2,z3,z4,z8,z5]),(0,[z2,z3,z4,z908,z5,z6]),(0,[z2,z909,z3,z8,z5,z6]),(0,[z319,z2,z3,z108,z5,z6]),(0,[z2,z3,z910,z8,z5,z6])],[(0,[z2,z3,z29,z24,z8,z5]),(0,[z2,z3,z29,z8,z665,z6]),(0,[z16,z3,z75,z8,z5,z70]),(0,[z130,z2,z3,z29,z5,z6]),(0,[z17,z2,z3,z180,z8,z5])]],
   [[(0,[z17,z2,z3,z397,z8,z6]),(0,[z2,z3,z8,z12,z522,z6]),(0,[z2,z3,z12,z5,z308,z6]),(0,[z2,z3,z8,z5,z172,z151])],[(0,[z2,z3,z4,z8,z5,z911]),(0,[z0,z912,z2,z3,z4,z6]),(0,[z0,z2,z94,z3,z4,z6])],[(0,[z2,z3,z913,z8,z5,z6]),(0,[z228,z3,z8,z12,z5,z6]),(0,[z0,z2,z141,z3,z29,z6]),(0,[z2,z3,z82,z8,z5,z777]),(1,[z0,z455,z3,z4,z6])],[(0,[z2,z3,z374,z29,z8,z6]),(0,[z28,z3,z4,z497,z5,z6]),(0,[z2,z3,z4,z308,z217,z6])],[(0,[z0,z2,z3,z4,z257,z6]),(0,[z68,z2,z4,z8,z62,z6]),(0,[z2,z3,z8,z5,z282,z6]),(0,[z0,z2,z3,z374,z4,z6]),(0,[z0,z2,z3,z4,z308,z6])],[(0,[z2,z3,z140,z21,z5,z6]),(0,[z2,z3,z4,z5,z59,z731])],[(0,[z914,z2,z3,z4,z8,z6]),(0,[z0,z2,z3,z4,z62,z6]),(0,[z2,z8,z244,z5,z115,z6]),(0,[z915,z3,z4,z8,z5,z6]),(0,[z0,z406,z2,z3,z29,z6])],[(0,[z2,z3,z916,z8,z5,z6]),(0,[z68,z2,z29,z8,z5,z6]),(0,[z9,z130,z2,z4,z10,z6])],[(0,[z2,z3,z290,z8,z62,z6]),(0,[z2,z3,z64,z290,z8,z5]),(0,[z245,z3,z4,z8,z5,z693])],[(0,[z2,z3,z917,z8,z5,z6]),(0,[z2,z3,z918,z8,z5,z6]),(0,[z2,z3,z8,z5,z919,z6]),(0,[z0,z2,z3,z5,z50,z6]),(0,[z920,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z5,z921,z6])],[(0,[z114,z458,z4,z8,z5,z6]),(0,[z14,z3,z290,z63,z5,z6]),(0,[z2,z103,z8,z5,z115,z6]),(0,[z2,z3,z4,z8,z5,z922]),(0,[z0,z923,z2,z3,z5,z6]),(0,[z2,z3,z8,z924,z5,z6])],[(0,[z2,z3,z4,z363,z8,z5]),(0,[z2,z3,z8,z5,z925,z6])],[(0,[z2,z3,z4,z8,z5,z926]),(0,[z2,z3,z4,z927,z5,z6]),(0,[z2,z3,z8,z928,z5,z6]),(0,[z131,z0,z2,z3,z29,z6])],[(0,[z2,z3,z929,z4,z8,z5]),(0,[z0,z9,z114,z2,z4,z6]),(0,[z2,z930,z3,z8,z5,z6]),(0,[z2,z3,z29,z5,z104,z6]),(0,[z96,z2,z4,z306,z81,z5]),(0,[z2,z3,z931,z8,z5,z6]),(0,[z0,z2,z3,z58,z5,z6])],[(0,[z0,z2,z3,z139,z5,z6]),(0,[z3,z4,z8,z5,z932,z6]),(0,[z2,z141,z580,z4,z8,z5])],[(0,[z2,z3,z933,z8,z5,z6]),(0,[z2,z4,z8,z5,z934,z6]),(0,[z169,z3,z176,z4,z8,z133]),(0,[z2,z3,z11,z8,z935,z6])]],
   [[(0,[z1,z168,z2,z3,z8,z5]),(0,[z69,z2,z4,z486,z8,z5]),(0,[z2,z3,z92,z27,z5,z6]),(0,[z2,z3,z29,z8,z5,z936]),(0,[z0,z2,z3,z4,z21,z6])],[(0,[z169,z132,z4,z8,z5,z6]),(0,[z164,z2,z3,z103,z5,z6]),(0,[z0,z2,z3,z97,z5,z6]),(0,[z2,z3,z4,z937,z5,z6]),(0,[z56,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z8,z5,z938]),(0,[z2,z3,z8,z939,z5,z6]),(0,[z940,z2,z3,z8,z5,z6]),(0,[z2,z4,z8,z5,z6,z941])],[(0,[z2,z3,z140,z8,z5,z6]),(0,[z2,z3,z4,z942,z8,z5]),(0,[z0,z2,z3,z265,z101,z6]),(0,[z2,z3,z37,z8,z102,z34])],[(0,[z2,z3,z8,z5,z943,z6]),(0,[z2,z3,z4,z8,z855,z6]),(0,[z130,z2,z3,z4,z5,z6]),(0,[z2,z3,z944,z8,z5,z6]),(0,[z2,z3,z29,z53,z5,z6])],[(0,[z2,z945,z4,z8,z5,z6]),(0,[z2,z3,z4,z64,z8,z5]),(0,[z2,z326,z8,z252,z5,z6]),(0,[z2,z946,z4,z8,z5,z6])],[(0,[z0,z2,z3,z403,z4,z6]),(0,[z2,z3,z29,z156,z44,z6]),(0,[z0,z2,z3,z4,z608,z6])],[(0,[z68,z2,z326,z8,z5,z6])],[(0,[z2,z3,z374,z4,z8,z6]),(0,[z2,z3,z947,z8,z5,z6])],[(0,[z2,z3,z29,z8,z471,z6]),(0,[z2,z3,z948,z8,z5,z6]),(0,[z2,z3,z311,z21,z5,z6]),(0,[z2,z3,z8,z5,z949,z6]),(0,[z0,z2,z3,z4,z492,z6])],[(0,[z2,z3,z950,z4,z8,z6]),(0,[z2,z3,z951,z8,z5,z6]),(0,[z245,z3,z4,z347,z8,z5]),(0,[z3,z183,z8,z451,z5,z6]),(0,[z0,z2,z771,z3,z4,z6]),(0,[z0,z2,z3,z4,z102,z34]),(0,[z0,z2,z3,z47,z5,z6]),(0,[z2,z3,z952,z374,z8,z6])],[(0,[z626,z2,z3,z108,z5,z6])],[(0,[z164,z2,z3,z244,z5,z6]),(0,[z0,z2,z3,z152,z5,z6])],[(0,[z0,z169,z13,z3,z4,z6]),(0,[z17,z2,z3,z8,z5,z320]),(0,[z3,z29,z8,z5,z6,z117])],[(0,[z3,z4,z8,z134,z80,z5])],[(0,[z2,z3,z4,z8,z953,z6]),(0,[z2,z3,z8,z954,z5,z6]),(0,[z3,z4,z363,z8,z451,z5]),(0,[z72,z2,z237,z3,z4,z6])]],
   [[(0,[z955,z2,z3,z4,z5,z6])],[(0,[z3,z4,z8,z5,z956,z6]),(1,[z0,z2,z3,z161,z6]),(0,[z51,z2,z3,z397,z5,z6]),(0,[z192,z2,z3,z29,z8,z6]),(0,[z0,z2,z3,z29,z102,z6])],[(0,[z2,z4,z258,z568,z5,z6]),(0,[z168,z2,z3,z4,z21,z5]),(0,[z0,z2,z3,z109,z4,z6]),(0,[z2,z3,z25,z4,z53,z95])],[(0,[z2,z3,z8,z5,z6,z957]),(0,[z2,z3,z93,z5,z206,z6]),(0,[z0,z2,z3,z4,z5,z736])],[(0,[z0,z2,z3,z4,z379,z6]),(0,[z2,z3,z93,z210,z5,z6]),(0,[z2,z3,z176,z4,z5,z104]),(0,[z2,z3,z4,z249,z401,z6]),(0,[z2,z3,z958,z8,z5,z6]),(0,[z3,z4,z8,z102,z117,z34]),(0,[z2,z3,z25,z47,z8,z95])],[(0,[z2,z3,z959,z8,z5,z6]),(0,[z3,z4,z8,z80,z84,z6]),(0,[z87,z2,z40,z21,z5,z6]),(0,[z192,z2,z3,z397,z8,z6]),(0,[z0,z2,z208,z3,z4,z6])],[(0,[z2,z3,z29,z8,z5,z199])],[(0,[z2,z3,z8,z960,z5,z6]),(0,[z2,z3,z4,z8,z961,z6])],[(0,[z114,z838,z4,z8,z5,z6]),(0,[z962,z2,z4,z8,z5,z6]),(0,[z0,z2,z3,z5,z190,z6]),(0,[z2,z3,z12,z5,z156,z6])],[(0,[z2,z3,z221,z21,z5,z6]),(0,[z2,z3,z8,z5,z963,z6]),(0,[z2,z3,z4,z8,z5,z964])],[(0,[z2,z3,z8,z965,z5,z6]),(0,[z96,z2,z183,z81,z5,z6]),(0,[z0,z2,z143,z3,z29,z6])],[(0,[z2,z3,z4,z783,z5,z6]),(0,[z87,z0,z2,z3,z29,z6])],[(0,[z0,z1,z2,z3,z29,z6]),(0,[z0,z2,z3,z378,z4,z6]),(0,[z0,z2,z3,z4,z274,z6]),(0,[z2,z3,z4,z8,z751,z34]),(0,[z455,z3,z25,z4,z8,z5])],[(0,[z2,z3,z966,z8,z5,z6]),(0,[z0,z2,z3,z4,z259,z6]),(0,[z967,z3,z4,z8,z5,z6]),(0,[z2,z3,z710,z8,z5,z6])],[(0,[z2,z3,z968,z8,z5,z6]),(0,[z2,z3,z969,z8,z5,z6]),(0,[z970,z2,z3,z4,z8,z5]),(0,[z241,z3,z4,z5,z227,z6])],[(0,[z971,z3,z4,z8,z5,z6]),(0,[z2,z3,z8,z972,z5,z6]),(0,[z2,z525,z8,z660,z5,z6]),(0,[z2,z3,z4,z99,z21,z6]),(0,[z2,z973,z4,z21,z5,z6])]],
   [[(0,[z974,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z134,z21,z5]),(0,[z17,z2,z3,z8,z5,z193]),(0,[z2,z3,z975,z8,z5,z6])],[(0,[z2,z3,z4,z21,z5,z243]),(0,[z2,z3,z976,z8,z5,z6]),(0,[z96,z4,z451,z81,z5,z6]),(0,[z2,z4,z8,z5,z6,z977]),(0,[z2,z3,z4,z790,z5,z6])],[(0,[z2,z3,z978,z8,z5,z6]),(0,[z0,z2,z237,z3,z29,z6]),(0,[z2,z3,z8,z979,z5,z6])],[(0,[z2,z3,z980,z8,z5,z6]),(0,[z36,z3,z4,z8,z80,z6]),(0,[z87,z2,z40,z8,z5,z6]),(0,[z2,z3,z4,z8,z981,z6])],[(0,[z2,z3,z982,z8,z5,z6]),(0,[z96,z228,z4,z81,z5,z6]),(0,[z2,z3,z29,z112,z8,z6])],[(0,[z2,z3,z4,z983,z5,z6]),(0,[z2,z3,z984,z8,z5,z6]),(0,[z2,z3,z4,z8,z102,z751])],[(0,[z2,z3,z4,z8,z5,z985])],[(0,[z2,z3,z221,z8,z5,z6]),(0,[z68,z2,z4,z24,z8,z5])],[(0,[z2,z3,z4,z986,z5,z6]),(0,[z0,z2,z3,z219,z5,z6])],[(0,[z169,z132,z4,z8,z133,z6]),(0,[z222,z2,z3,z29,z8,z5]),(0,[z2,z3,z97,z21,z5,z6])],[(0,[z0,z16,z3,z4,z5,z70]),(0,[z228,z3,z4,z8,z248,z6]),(0,[z2,z3,z4,z5,z987,z6]),(0,[z2,z3,z11,z8,z152,z6]),(0,[z2,z3,z436,z12,z5,z6])],[(0,[z36,z3,z4,z85,z80,z6])],[(0,[z2,z3,z988,z8,z5,z6]),(0,[z16,z2,z3,z88,z8,z5]),(0,[z2,z3,z21,z5,z989,z6])],[(0,[z2,z973,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z990]),(0,[z2,z3,z4,z5,z991,z6]),(0,[z0,z2,z3,z728,z4,z6])],[(0,[z528,z0,z2,z3,z4,z6]),(0,[z2,z3,z4,z8,z992,z6]),(0,[z164,z2,z3,z29,z5,z6]),(0,[z2,z3,z29,z993,z8,z5]),(0,[z0,z2,z3,z29,z21,z6])],[(0,[z2,z3,z4,z8,z5,z243]),(0,[z16,z523,z3,z4,z8,z5]),(0,[z2,z3,z8,z5,z994,z6]),(0,[z0,z9,z2,z538,z4,z6]),(0,[z2,z4,z8,z5,z6,z995]),(0,[z314,z455,z4,z8,z5,z6])]],
   [[(0,[z3,z799,z23,z8,z5,z6]),(0,[z2,z903,z4,z8,z5,z6]),(0,[z2,z3,z4,z366,z5,z6]),(0,[z0,z2,z3,z4,z313,z6])],[(0,[z996,z2,z3,z8,z5,z6]),(0,[z2,z3,z997,z8,z5,z6]),(0,[z2,z3,z8,z5,z998,z6]),(0,[z2,z3,z5,z282,z417,z6])],[(1,[z0,z2,z3,z29,z6])],[(0,[z222,z39,z2,z3,z8,z5]),(0,[z2,z3,z952,z8,z5,z6])],[(0,[z2,z3,z4,z8,z5,z999]),(0,[z2,z1000,z4,z8,z5,z6]),(0,[z2,z3,z1001,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z1002])],[(0,[z2,z3,z82,z8,z5,z389]),(0,[z1003,z2,z3,z8,z5,z6]),(0,[z0,z2,z3,z581,z5,z6]),(0,[z2,z3,z1004,z8,z5,z6]),(0,[z2,z3,z1005,z8,z5,z6]),(0,[z2,z3,z4,z8,z1006,z6])],[(0,[z2,z3,z4,z1007,z5,z6]),(0,[z163,z17,z2,z3,z8,z5]),(0,[z2,z3,z8,z1008,z5,z6]),(0,[z2,z3,z8,z5,z6,z777])],[(0,[z0,z169,z664,z3,z4,z6]),(0,[z2,z3,z25,z4,z8,z640]),(0,[z2,z3,z4,z1009,z5,z6])],[(0,[z2,z3,z1010,z8,z5,z6]),(0,[z2,z3,z8,z1011,z5,z6]),(0,[z1012,z3,z4,z8,z5,z6]),(0,[z0,z2,z3,z29,z82,z6]),(0,[z2,z3,z4,z8,z751,z6])],[(0,[z132,z2,z8,z244,z5,z6]),(0,[z2,z3,z4,z8,z1013,z5]),(1,[z51,z2,z3,z397,z6])],[(0,[z2,z3,z1014,z8,z5,z6])],[(0,[z2,z3,z4,z8,z1015,z6]),(0,[z1016,z2,z3,z4,z8,z6]),(0,[z222,z2,z182,z107,z8,z5]),(0,[z2,z3,z8,z1017,z5,z6])],[(0,[z39,z3,z799,z8,z5,z6]),(0,[z168,z2,z3,z8,z108,z5]),(0,[z2,z3,z8,z1018,z5,z6]),(0,[z2,z3,z306,z8,z12,z5]),(0,[z2,z3,z1019,z8,z5,z6]),(0,[z2,z3,z1020,z8,z5,z6])],[(0,[z2,z3,z1021,z8,z5,z6]),(0,[z2,z4,z8,z148,z5,z218]),(0,[z2,z3,z4,z8,z1022,z6])],[(0,[z169,z3,z8,z244,z133,z6]),(0,[z222,z2,z3,z4,z8,z5]),(0,[z0,z2,z3,z630,z4,z6])],[(0,[z0,z36,z2,z3,z12,z6]),(0,[z1023,z3,z4,z8,z5,z6]),(0,[z2,z3,z5,z308,z561,z6])]],
   [[(0,[z0,z2,z3,z29,z30,z6]),(0,[z2,z3,z29,z306,z8,z5]),(0,[z2,z3,z1024,z8,z5,z6]),(0,[z2,z3,z1025,z8,z5,z6]),(0,[z0,z2,z3,z4,z522,z6]),(0,[z0,z162,z2,z3,z29,z6])],[(0,[z2,z3,z1026,z8,z5,z6]),(0,[z2,z3,z8,z1027,z5,z6]),(0,[z0,z245,z3,z4,z5,z30]),(0,[z228,z3,z297,z8,z5,z6])],[(0,[z2,z3,z1028,z8,z5,z6]),(0,[z2,z3,z1029,z8,z5,z6]),(0,[z2,z3,z103,z8,z134,z5]),(0,[z2,z3,z1030,z8,z5,z6]),(0,[z2,z3,z4,z248,z21,z6]),(0,[z0,z2,z3,z29,z74,z6]),(0,[z314,z2,z29,z8,z5,z6]),(0,[z2,z3,z1031,z8,z5,z6])],[(0,[z164,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z8,z5,z1032]),(0,[z0,z638,z2,z3,z4,z6]),(0,[z0,z69,z2,z3,z29,z6])],[(0,[z0,z2,z3,z643,z4,z6])],[(0,[z0,z2,z3,z76,z5,z6]),(0,[z245,z3,z687,z4,z8,z5]),(0,[z2,z3,z21,z5,z1033,z6])],[(0,[z2,z3,z4,z1034,z5,z6]),(0,[z2,z3,z8,z1035,z5,z6]),(0,[z0,z2,z3,z453,z4,z6]),(0,[z87,z2,z724,z8,z5,z6]),(0,[z2,z3,z4,z1036,z5,z6]),(0,[z2,z3,z108,z512,z5,z6])],[(0,[z2,z3,z1037,z8,z5,z6]),(0,[z0,z2,z3,z4,z624,z6]),(0,[z2,z3,z4,z401,z5,z6]),(0,[z2,z3,z4,z1038,z5,z6]),(0,[z0,z359,z2,z3,z4,z6])],[(0,[z2,z3,z8,z1039,z5,z6]),(0,[z2,z3,z4,z21,z5,z218]),(0,[z0,z2,z3,z176,z4,z5]),(0,[z2,z3,z1040,z8,z5,z6]),(0,[z3,z297,z8,z451,z5,z6]),(0,[z0,z2,z3,z161,z4,z6]),(0,[z2,z3,z4,z579,z5,z242]),(0,[z2,z3,z21,z5,z225,z6])],[(0,[z51,z2,z3,z154,z5,z6]),(0,[z2,z3,z92,z522,z5,z6]),(0,[z2,z3,z958,z21,z5,z6])],[(0,[z2,z3,z8,z62,z817,z6]),(0,[z2,z3,z1041,z8,z5,z6]),(0,[z41,z3,z4,z783,z5,z6]),(0,[z2,z3,z183,z8,z248,z6]),(0,[z1042,z3,z4,z8,z5,z6]),(0,[z2,z3,z8,z97,z66,z5]),(0,[z0,z2,z3,z12,z6,z34]),(0,[z1043,z2,z3,z4,z5,z6]),(0,[z796,z2,z3,z4,z8,z5])],[(0,[z2,z3,z4,z8,z1044,z6]),(0,[z2,z4,z21,z5,z115,z6]),(0,[z36,z3,z4,z8,z855,z6]),(0,[z228,z3,z29,z8,z5,z6]),(0,[z2,z3,z4,z1045,z8,z5])],[(0,[z2,z3,z4,z8,z1046,z6]),(0,[z970,z2,z3,z29,z8,z5])],[(0,[z2,z3,z1047,z8,z5,z6]),(0,[z87,z2,z8,z637,z5,z6]),(0,[z2,z3,z8,z5,z1048,z6]),(0,[z2,z3,z1049,z8,z5,z6])],[(0,[z1050,z2,z3,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z1051]),(0,[z0,z2,z3,z29,z78,z6])],[(0,[z0,z9,z2,z3,z12,z6]),(0,[z69,z2,z4,z8,z271,z5]),(0,[z2,z1052,z3,z8,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z199]),(0,[z2,z3,z4,z8,z5,z1053]),(0,[z2,z3,z576,z219,z8,z5])],[(0,[z114,z575,z4,z8,z5,z6]),(0,[z96,z2,z4,z363,z81,z5]),(0,[z843,z2,z3,z4,z8,z5])],[(0,[z2,z3,z76,z21,z5,z6]),(0,[z2,z3,z1054,z8,z5,z6]),(0,[z2,z3,z219,z8,z66,z5]),(0,[z2,z3,z4,z8,z102,z625]),(0,[z2,z3,z12,z5,z417,z6]),(0,[z2,z3,z374,z8,z225,z6])],[(0,[z2,z3,z1055,z8,z5,z6]),(0,[z2,z3,z4,z1056,z5,z6]),(0,[z2,z3,z1057,z8,z5,z6]),(0,[z314,z2,z4,z8,z102,z34])],[(0,[z2,z3,z4,z5,z1058,z6]),(0,[z2,z3,z4,z1059,z8,z5]),(0,[z2,z29,z8,z5,z115,z6]),(0,[z0,z335,z2,z3,z29,z6]),(0,[z0,z2,z3,z12,z5,z6]),(0,[z2,z3,z1060,z21,z5,z6]),(0,[z2,z3,z4,z5,z398,z235])],[(0,[z2,z3,z8,z12,z231,z6]),(0,[z2,z3,z4,z8,z935,z6])],[(0,[z2,z3,z4,z8,z5,z218]),(0,[z36,z912,z2,z3,z4,z6]),(0,[z2,z3,z4,z8,z102,z651]),(0,[z638,z72,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z853]),(0,[z131,z2,z3,z4,z5,z435])],[(1,[z3,z799,z8,z5,z6]),(0,[z1061,z3,z4,z8,z5,z6]),(0,[z2,z3,z1062,z8,z5,z6]),(0,[z0,z2,z3,z4,z74,z6]),(0,[z2,z3,z11,z12,z21,z6])],[(0,[z2,z3,z4,z1063,z8,z5]),(0,[z14,z3,z140,z63,z5,z6]),(0,[z2,z3,z8,z5,z1064,z6]),(0,[z2,z3,z4,z5,z1065,z6]),(0,[z2,z3,z341,z8,z5,z172]),(0,[z339,z633,z3,z4,z5,z6]),(0,[z2,z3,z346,z374,z4,z6])],[(0,[z2,z3,z8,z935,z44,z6]),(0,[z2,z3,z8,z12,z5,z964]),(0,[z2,z3,z8,z102,z561,z34])],[(0,[z1066,z2,z4,z8,z5,z6]),(0,[z2,z3,z403,z5,z146,z6])],[(0,[z2,z3,z122,z21,z5,z6]),(0,[z2,z1067,z4,z8,z5,z6]),(0,[z2,z3,z92,z790,z5,z6])],[(0,[z169,z3,z4,z8,z38,z6]),(0,[z2,z3,z176,z8,z12,z5]),(0,[z2,z3,z8,z5,z1068,z6]),(0,[z1069,z3,z4,z8,z5,z6])],[(0,[z2,z3,z1070,z8,z5,z6]),(1,[z2,z724,z8,z5,z6]),(0,[z49,z2,z3,z108,z5,z6]),(0,[z3,z4,z21,z5,z54,z6]),(0,[z2,z3,z4,z8,z66,z5])],[(0,[z36,z3,z4,z8,z573,z6]),(0,[z0,z2,z3,z29,z108,z6])],[(0,[z2,z3,z4,z8,z1071,z6])]],
   [[(0,[z2,z3,z76,z8,z5,z6]),(0,[z2,z3,z1072,z8,z5,z6]),(0,[z0,z2,z3,z122,z5,z6]),(0,[z2,z4,z8,z134,z5,z115]),(0,[z1073,z2,z3,z8,z5,z6]),(0,[z2,z3,z1074,z8,z5,z6]),(0,[z0,z2,z3,z346,z4,z6])],[(0,[z2,z3,z4,z8,z5,z1075]),(0,[z72,z2,z3,z4,z363,z8]),(0,[z1076,z2,z3,z4,z5,z6]),(0,[z2,z3,z92,z5,z146,z6]),(0,[z2,z4,z21,z5,z6,z383])],[(0,[z130,z2,z3,z97,z5,z6]),(0,[z0,z2,z3,z576,z4,z5]),(0,[z2,z3,z4,z1077,z5,z6]),(0,[z2,z3,z1060,z8,z5,z6]),(0,[z2,z3,z374,z58,z8,z6])],[(0,[z36,z3,z8,z12,z80,z6]),(0,[z2,z8,z5,z561,z6,z383])],[(0,[z14,z3,z4,z783,z5,z6]),(0,[z72,z2,z3,z8,z12,z6]),(0,[z2,z3,z88,z21,z5,z6]),(0,[z2,z3,z82,z272,z8,z5]),(0,[z2,z3,z4,z5,z1078,z6]),(0,[z2,z3,z8,z5,z1079,z6]),(0,[z2,z4,z436,z5,z6,z383])],[(0,[z2,z3,z397,z4,z21,z6]),(0,[z406,z2,z3,z8,z5,z273])],[(0,[z2,z3,z4,z1080,z5,z6]),(0,[z2,z3,z1081,z4,z8,z6]),(0,[z0,z2,z3,z37,z4,z6])],[(0,[z2,z3,z8,z5,z251,z186]),(0,[z2,z3,z1082,z8,z5,z6])],[(0,[z169,z633,z3,z4,z8,z6]),(0,[z2,z3,z1083,z8,z5,z6]),(0,[z2,z3,z1084,z8,z5,z6]),(0,[z0,z2,z3,z29,z59,z6])],[(0,[z168,z39,z2,z3,z8,z5]),(0,[z2,z3,z122,z8,z5,z6]),(0,[z2,z3,z4,z125,z5,z6]),(0,[z2,z3,z306,z183,z8,z5]),(0,[z2,z3,z1085,z8,z5,z6]),(0,[z3,z4,z5,z308,z6,z117])],[(0,[z2,z3,z1086,z8,z5,z6]),(0,[z2,z290,z8,z252,z5,z6]),(0,[z72,z228,z3,z4,z8,z6]),(0,[z2,z3,z4,z5,z1087,z6])],[(0,[z2,z3,z1088,z8,z5,z6]),(0,[z132,z4,z8,z80,z5,z6]),(0,[z2,z3,z4,z8,z134,z5]),(0,[z2,z3,z1089,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z1090]),(0,[z2,z3,z8,z5,z1091,z6]),(0,[z2,z3,z1092,z8,z5,z6])],[(0,[z1093,z2,z3,z4,z5,z6]),(0,[z0,z228,z3,z4,z5,z6]),(0,[z1094,z2,z3,z8,z5,z6])],[(0,[z2,z3,z1095,z8,z5,z6]),(0,[z2,z3,z76,z8,z5,z277]),(0,[z0,z14,z2,z3,z29,z6]),(0,[z1012,z3,z4,z21,z5,z6])],[(0,[z2,z3,z4,z1096,z5,z6]),(0,[z0,z2,z3,z180,z5,z6]),(0,[z1097,z2,z3,z4,z8,z5]),(0,[z0,z2,z633,z3,z29,z6]),(0,[z2,z3,z8,z217,z225,z6])],[(0,[z2,z3,z8,z12,z5,z243]),(0,[z0,z245,z2,z3,z25,z4]),(0,[z69,z2,z311,z8,z5,z89]),(0,[z2,z3,z4,z22,z344,z5]),(0,[z895,z2,z3,z4,z8,z5])]],
   [[(0,[z0,z2,z3,z4,z562,z6]),(0,[z2,z3,z576,z8,z97,z5]),(0,[z2,z3,z11,z57,z12,z6])],[(0,[z3,z4,z8,z451,z5,z6]),(0,[z2,z3,z4,z5,z1098,z6])],[(0,[z2,z3,z4,z5,z1099,z6]),(0,[z2,z3,z88,z8,z5,z6])],[(0,[z1100,z2,z4,z8,z5,z6]),(0,[z0,z96,z2,z3,z29,z6]),(0,[z0,z2,z3,z29,z45,z6]),(0,[z2,z3,z112,z154,z5,z6]),(0,[z2,z3,z4,z8,z921,z6])],[(0,[z2,z3,z149,z8,z12,z5]),(0,[z2,z3,z1101,z8,z5,z6]),(0,[z2,z3,z4,z1102,z5,z6]),(0,[z2,z3,z8,z12,z5,z1002]),(0,[z2,z3,z346,z4,z5,z398])],[(0,[z2,z3,z4,z8,z1103,z5]),(0,[z9,z520,z4,z8,z10,z6]),(0,[z2,z3,z4,z57,z5,z6]),(0,[z2,z3,z29,z99,z21,z6]),(0,[z0,z314,z2,z4,z6,z34]),(0,[z0,z2,z3,z5,z225,z6]),(0,[z314,z2,z37,z8,z5,z6])],[(0,[z2,z3,z1104,z8,z5,z6]),(0,[z68,z2,z290,z8,z5,z6]),(0,[z157,z2,z3,z8,z12,z6]),(0,[z2,z3,z112,z108,z5,z6]),(0,[z0,z2,z3,z5,z6,z1105])],[(0,[z2,z3,z8,z1106,z5,z6]),(0,[z1107,z2,z3,z4,z8,z5]),(0,[z2,z3,z4,z8,z5,z1108]),(0,[z0,z2,z3,z4,z363,z5]),(0,[z319,z2,z3,z74,z5,z6])],[(0,[z9,z2,z4,z8,z38,z6]),(0,[z0,z2,z3,z29,z63,z6]),(0,[z169,z3,z4,z8,z855,z6]),(0,[z2,z3,z8,z5,z6,z1109]),(0,[z2,z4,z8,z1071,z10,z6])],[(0,[z2,z3,z8,z5,z172,z515]),(0,[z14,z3,z4,z64,z63,z5]),(0,[z2,z3,z4,z8,z5,z1110]),(0,[z2,z3,z297,z306,z8,z5])],[(0,[z2,z3,z8,z1111,z5,z6]),(0,[z3,z1112,z4,z8,z5,z6]),(0,[z2,z3,z831,z8,z5,z6]),(0,[z0,z9,z2,z4,z10,z6]),(0,[z3,z576,z4,z8,z5,z54]),(0,[z0,z2,z3,z1113,z5,z6]),(0,[z2,z3,z4,z6,z733,z34]),(0,[z2,z3,z229,z99,z8,z6])],[(0,[z96,z2,z4,z631,z5,z6]),(0,[z2,z3,z8,z1114,z5,z6]),(0,[z0,z2,z3,z4,z423,z6]),(0,[z72,z2,z3,z4,z306,z8]),(0,[z3,z4,z8,z5,z6,z1115]),(0,[z1116,z3,z4,z8,z5,z6])],[(0,[z2,z326,z3,z21,z5,z6]),(0,[z16,z3,z4,z8,z5,z502]),(0,[z2,z182,z705,z8,z5,z6]),(0,[z2,z3,z29,z293,z8,z6]),(0,[z2,z3,z261,z99,z21,z6])],[(0,[z1117,z2,z3,z4,z8,z6]),(0,[z2,z724,z4,z8,z5,z6]),(0,[z1118,z2,z4,z8,z5,z6]),(0,[z0,z2,z1119,z3,z4,z5])],[(0,[z39,z689,z3,z8,z5,z6]),(0,[z0,z404,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z401,z6])],[(0,[z2,z3,z4,z8,z5,z1120]),(0,[z0,z36,z2,z3,z29,z6]),(0,[z0,z314,z2,z4,z5,z6])]],
   [[(0,[z2,z3,z8,z5,z561,z6])],[(0,[z2,z3,z1121,z8,z5,z6]),(0,[z2,z3,z8,z12,z704,z6]),(0,[z41,z3,z4,z15,z5,z6]),(0,[z16,z2,z3,z299,z8,z5]),(0,[z0,z2,z3,z170,z4,z5]),(0,[z0,z72,z2,z3,z4,z6]),(0,[z2,z3,z1122,z8,z5,z6]),(0,[z2,z3,z29,z8,z43,z6])],[(0,[z2,z3,z4,z8,z1123,z6])],[(0,[z3,z4,z8,z855,z133,z6]),(1,[z0,z2,z3,z418,z6]),(0,[z2,z3,z4,z18,z465,z5]),(0,[z2,z3,z8,z12,z5,z1032])],[(0,[z2,z3,z724,z8,z5,z6]),(0,[z9,z2,z8,z97,z10,z6]),(0,[z2,z3,z1124,z8,z5,z6])],[(0,[z2,z3,z264,z8,z5,z199]),(0,[z2,z3,z29,z8,z5,z243]),(0,[z2,z3,z8,z152,z5,z6]),(0,[z0,z2,z3,z29,z172,z6]),(0,[z2,z3,z11,z401,z12,z6])],[(0,[z466,z3,z78,z8,z5,z6]),(0,[z2,z3,z1125,z8,z5,z6]),(0,[z2,z3,z29,z366,z5,z6])],[(0,[z2,z3,z244,z21,z5,z6]),(0,[z17,z197,z2,z3,z8,z5])],[(0,[z0,z2,z296,z3,z5,z6])],[(0,[z3,z4,z15,z35,z5,z6]),(0,[z2,z3,z4,z1126,z5,z6]),(0,[z2,z182,z371,z8,z5,z6]),(0,[z2,z3,z1127,z8,z5,z6]),(0,[z0,z2,z182,z3,z29,z6]),(0,[z9,z2,z4,z21,z10,z6]),(0,[z549,z2,z3,z8,z5,z251])],[(0,[z2,z326,z3,z8,z5,z6]),(0,[z2,z3,z4,z1128,z8,z5]),(0,[z2,z3,z4,z24,z8,z62]),(0,[z2,z3,z297,z363,z8,z5]),(0,[z32,z3,z8,z407,z5,z6])],[(0,[z2,z3,z4,z8,z5,z1129]),(0,[z3,z1130,z4,z8,z5,z6]),(0,[z2,z3,z4,z5,z1131,z6]),(0,[z2,z3,z25,z4,z95,z417])],[(0,[z9,z2,z219,z8,z10,z6]),(0,[z51,z2,z3,z249,z108,z6]),(1,[z2,z3,z8,z5,z777]),(1,[z2,z3,z4,z5,z731])],[(0,[z2,z176,z4,z8,z5,z115]),(0,[z2,z141,z4,z8,z5,z674]),(0,[z2,z3,z8,z249,z12,z6])],[(0,[z0,z3,z4,z451,z5,z6]),(0,[z2,z3,z576,z8,z12,z5]),(0,[z2,z3,z4,z8,z249,z6]),(0,[z0,z175,z2,z3,z4,z6])],[(0,[z2,z3,z4,z8,z1132,z6]),(0,[z0,z9,z2,z3,z29,z6]),(0,[z2,z3,z12,z5,z601,z6]),(0,[z51,z2,z3,z108,z5,z6]),(0,[z2,z3,z29,z21,z44,z6]),(0,[z2,z3,z47,z21,z5,z6])]],
   [[(0,[z2,z3,z1133,z8,z5,z6]),(0,[z0,z2,z3,z29,z8,z6]),(0,[z0,z3,z4,z6,z117,z34]),(0,[z2,z3,z1134,z8,z5,z6])],[(0,[z222,z2,z3,z8,z5,z186]),(0,[z0,z2,z3,z4,z306,z5]),(0,[z9,z2,z4,z8,z66,z10]),(0,[z0,z2,z3,z29,z101,z6]),(0,[z0,z2,z3,z4,z6,z242])],[(0,[z2,z345,z107,z8,z5,z6]),(0,[z0,z2,z3,z822,z5,z6]),(0,[z2,z3,z4,z5,z59,z242])],[(0,[z0,z2,z3,z183,z5,z6]),(0,[z2,z3,z1135,z8,z5,z6]),(0,[z0,z2,z3,z29,z289,z6]),(0,[z0,z2,z3,z29,z27,z6]),(0,[z2,z3,z53,z5,z282,z6])],[(0,[z2,z3,z799,z8,z5,z6]),(0,[z2,z3,z29,z363,z8,z5])],[(0,[z2,z3,z4,z85,z5,z6]),(0,[z2,z4,z8,z1136,z5,z6]),(0,[z2,z3,z8,z12,z935,z6])],[(0,[z2,z3,z8,z12,z5,z218]),(0,[z0,z169,z3,z4,z133,z6]),(0,[z164,z36,z2,z3,z4,z6]),(0,[z222,z2,z3,z92,z8,z5]),(0,[z2,z3,z1137,z8,z5,z6]),(0,[z0,z2,z3,z88,z5,z6]),(0,[z0,z2,z3,z1138,z5,z6]),(0,[z2,z4,z21,z5,z726,z6])],[(0,[z3,z4,z8,z5,z30,z804]),(0,[z9,z2,z4,z8,z10,z6]),(0,[z1139,z2,z3,z8,z5,z6]),(0,[z2,z3,z93,z535,z5,z6]),(0,[z0,z2,z3,z37,z6,z34]),(0,[z2,z3,z8,z1140,z5,z6])],[(0,[z2,z3,z24,z8,z12,z5]),(0,[z2,z3,z8,z5,z6,z1141]),(0,[z2,z3,z4,z1142,z5,z6])],[(0,[z87,z168,z2,z3,z8,z5]),(0,[z1143,z157,z2,z3,z8,z6]),(0,[z2,z3,z103,z21,z5,z6]),(0,[z17,z2,z3,z8,z5,z652]),(0,[z0,z2,z3,z11,z4,z6])],[(0,[z13,z4,z8,z450,z5,z6]),(0,[z0,z2,z3,z29,z80,z6])],[(0,[z2,z3,z4,z8,z5,z1144]),(0,[z2,z1145,z4,z8,z5,z6]),(0,[z68,z4,z15,z8,z5,z6]),(0,[z2,z3,z1146,z8,z5,z6]),(0,[z2,z3,z1147,z8,z5,z6]),(0,[z0,z2,z3,z4,z201,z6]),(0,[z2,z3,z29,z8,z5,z938]),(0,[z2,z3,z4,z21,z442,z6])],[(0,[z2,z3,z4,z1148,z5,z6]),(0,[z0,z169,z36,z3,z4,z6]),(0,[z0,z2,z3,z159,z29,z6]),(0,[z3,z4,z21,z5,z1149,z6])],[(0,[z0,z2,z3,z4,z6,z203]),(0,[z2,z3,z8,z12,z66,z5]),(0,[z2,z3,z29,z8,z44,z6]),(0,[z2,z3,z47,z8,z5,z6]),(0,[z2,z3,z4,z99,z401,z6]),(0,[z3,z4,z8,z5,z6,z1150])],[(0,[z2,z3,z4,z8,z5,z1151]),(0,[z2,z3,z29,z64,z8,z5]),(0,[z228,z4,z258,z8,z5,z6]),(0,[z1152,z3,z4,z8,z5,z6]),(0,[z196,z3,z121,z8,z5,z6]),(0,[z1153,z2,z4,z8,z5,z6])],[(0,[z2,z3,z1154,z8,z5,z6]),(0,[z2,z3,z4,z8,z1155,z6]),(0,[z0,z2,z3,z160,z5,z6])]],
   [[(0,[z2,z724,z107,z8,z5,z6]),(0,[z2,z3,z8,z1156,z5,z6])],[(0,[z2,z3,z1157,z4,z8,z6]),(0,[z2,z3,z4,z8,z5,z1158])],[(0,[z1159,z2,z3,z4,z5,z6]),(0,[z168,z2,z3,z29,z8,z5]),(0,[z2,z3,z4,z5,z1160,z6])],[(0,[z169,z3,z4,z8,z5,z243]),(0,[z2,z3,z8,z5,z1161,z6]),(0,[z72,z96,z2,z3,z4,z6]),(0,[z2,z3,z82,z180,z8,z5]),(0,[z2,z3,z29,z397,z8,z6])],[(0,[z2,z3,z1162,z8,z5,z6])],[(0,[z0,z2,z3,z4,z231,z6])],[(0,[z0,z114,z2,z3,z29,z6]),(0,[z3,z4,z8,z451,z248,z6]),(0,[z0,z2,z3,z4,z101,z6])],[(0,[z2,z3,z103,z8,z5,z6]),(0,[z2,z3,z1163,z8,z5,z6]),(0,[z2,z3,z4,z5,z308,z6])],[(0,[z2,z3,z4,z5,z1164,z6]),(0,[z2,z3,z1165,z4,z8,z5]),(0,[z2,z3,z4,z8,z1166,z6]),(1,[z0,z2,z3,z37,z6]),(0,[z2,z3,z4,z21,z921,z6])],[(0,[z168,z39,z3,z23,z8,z5]),(0,[z2,z3,z1167,z8,z5,z6]),(0,[z2,z3,z4,z1168,z5,z6]),(0,[z3,z29,z8,z5,z54,z6]),(0,[z2,z143,z8,z12,z148,z6])],[(0,[z2,z3,z1169,z8,z5,z6]),(0,[z0,z698,z2,z3,z4,z6]),(0,[z2,z3,z8,z5,z1170,z6]),(0,[z3,z4,z8,z5,z6,z117]),(0,[z2,z3,z1171,z8,z5,z6]),(0,[z0,z2,z285,z3,z4,z6]),(0,[z1172,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z8,z1173,z6]),(0,[z2,z3,z1174,z8,z5,z6])],[(0,[z1,z3,z78,z21,z5,z6]),(0,[z2,z3,z8,z12,z134,z5]),(0,[z2,z3,z29,z8,z935,z6])],[(0,[z2,z3,z29,z8,z5,z218]),(0,[z9,z2,z4,z601,z10,z6]),(0,[z2,z3,z99,z152,z21,z6])],[(0,[z2,z3,z4,z1175,z8,z5]),(0,[z2,z3,z8,z1176,z5,z6]),(0,[z2,z3,z12,z5,z104,z6]),(0,[z1177,z2,z3,z4,z5,z6]),(0,[z2,z29,z8,z5,z6,z383]),(0,[z2,z3,z1178,z8,z5,z6])],[(0,[z69,z2,z4,z8,z5,z518]),(0,[z0,z2,z3,z29,z81,z6])],[(0,[z157,z14,z2,z3,z4,z6]),(0,[z2,z3,z418,z366,z5,z6]),(0,[z2,z3,z8,z1179,z5,z6])]],
   [[(0,[z455,z3,z4,z8,z102,z5])],[(0,[z2,z3,z1180,z8,z5,z6]),(0,[z1,z222,z2,z3,z8,z5]),(0,[z2,z3,z176,z4,z21,z5]),(0,[z16,z3,z200,z4,z8,z5]),(0,[z3,z4,z306,z8,z451,z5])],[(0,[z2,z3,z1181,z8,z5,z6]),(0,[z2,z8,z252,z12,z5,z6]),(0,[z2,z3,z1182,z8,z5,z6]),(0,[z1183,z2,z3,z4,z5,z6]),(0,[z0,z51,z2,z3,z29,z6]),(0,[z0,z2,z3,z4,z5,z894])],[(0,[z2,z3,z82,z8,z5,z336]),(0,[z1184,z3,z4,z8,z5,z6])],[(0,[z2,z3,z4,z8,z5,z1185])],[(0,[z1186,z2,z4,z8,z5,z6]),(0,[z2,z3,z8,z5,z50,z6]),(0,[z2,z3,z22,z12,z5,z59])],[(0,[z2,z3,z4,z8,z5,z1187]),(0,[z2,z3,z100,z108,z5,z6]),(0,[z2,z3,z397,z8,z172,z6]),(0,[z280,z0,z2,z3,z29,z6]),(0,[z2,z3,z4,z8,z1188,z6]),(0,[z0,z2,z3,z25,z4,z34]),(0,[z2,z3,z4,z21,z217,z6]),(0,[z2,z3,z1189,z8,z5,z6])],[(0,[z168,z2,z3,z4,z8,z5]),(0,[z0,z169,z2,z3,z4,z6]),(0,[z1190,z2,z3,z4,z5,z6]),(0,[z2,z3,z219,z21,z5,z6]),(0,[z0,z2,z3,z791,z5,z6])],[(0,[z2,z4,z24,z8,z252,z5]),(0,[z2,z525,z107,z8,z5,z6]),(0,[z2,z3,z8,z5,z1191,z6]),(0,[z2,z3,z29,z45,z8,z6]),(0,[z0,z2,z3,z4,z281,z6]),(0,[z2,z3,z1192,z8,z5,z6])],[(0,[z1,z3,z78,z8,z5,z6]),(0,[z2,z1193,z4,z8,z5,z6]),(0,[z2,z3,z8,z1194,z5,z6])],[(0,[z3,z78,z799,z8,z5,z6]),(0,[z14,z3,z4,z62,z63,z6]),(0,[z2,z3,z4,z5,z1195,z6]),(0,[z455,z3,z8,z5,z561,z6])],[(0,[z2,z468,z107,z8,z5,z6]),(0,[z2,z3,z8,z248,z1196,z6]),(0,[z0,z2,z3,z4,z43,z6]),(0,[z2,z3,z229,z21,z5,z6]),(0,[z455,z3,z4,z99,z8,z6]),(0,[z314,z2,z25,z4,z8,z5])],[],[(0,[z39,z3,z425,z8,z5,z6]),(0,[z2,z3,z8,z1197,z5,z6]),(0,[z2,z3,z170,z8,z12,z5]),(0,[z2,z3,z8,z97,z5,z6]),(0,[z2,z3,z4,z1198,z5,z6])],[(0,[z2,z3,z8,z1199,z5,z6]),(0,[z14,z3,z122,z63,z5,z6]),(0,[z2,z3,z29,z8,z270,z6]),(0,[z2,z3,z1200,z4,z8,z5]),(0,[z2,z3,z8,z1201,z5,z6])],[(0,[z0,z2,z3,z4,z5,z243]),(0,[z2,z3,z4,z8,z1202,z6]),(0,[z2,z3,z82,z8,z5,z298]),(0,[z2,z3,z1203,z8,z5,z6])]],
   [[(0,[z0,z2,z3,z29,z107,z6]),(0,[z0,z28,z2,z3,z4,z6])],[(0,[z0,z17,z2,z3,z29,z6])],[(0,[z2,z3,z4,z21,z5,z6]),(0,[z2,z3,z4,z5,z1204,z6]),(0,[z574,z3,z4,z8,z5,z30]),(0,[z2,z3,z181,z93,z5,z6]),(0,[z0,z2,z3,z29,z44,z6])],[(0,[z2,z3,z4,z8,z5,z1205]),(0,[z2,z3,z180,z21,z5,z6]),(0,[z2,z141,z4,z137,z8,z5]),(0,[z2,z3,z8,z5,z6,z1206]),(0,[z2,z3,z4,z102,z308,z34])],[(0,[z2,z3,z4,z8,z1207,z6]),(0,[z287,z3,z23,z8,z5,z6]),(0,[z1073,z72,z2,z3,z8,z6]),(0,[z2,z3,z4,z8,z217,z6])],[(0,[z2,z3,z219,z8,z5,z6]),(0,[z0,z2,z3,z29,z10,z6])],[(0,[z1208,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z570,z21,z6]),(0,[z0,z2,z3,z506,z4,z6]),(0,[z0,z2,z3,z161,z5,z6])],[(0,[z168,z2,z3,z8,z5,z186]),(0,[z196,z3,z78,z8,z5,z6]),(0,[z41,z3,z4,z5,z227,z6]),(0,[z2,z3,z397,z4,z8,z6]),(0,[z0,z3,z4,z5,z6,z117])],[(0,[z0,z114,z390,z4,z5,z6]),(0,[z0,z2,z3,z4,z504,z6]),(0,[z2,z3,z1209,z21,z5,z6])],[(0,[z2,z621,z40,z8,z5,z6]),(0,[z0,z245,z2,z3,z29,z6]),(0,[z2,z3,z229,z8,z5,z6])],[(0,[z1210,z2,z3,z8,z5,z6]),(0,[z1211,z2,z3,z8,z5,z6]),(0,[z2,z3,z1212,z8,z5,z6]),(0,[z69,z2,z88,z8,z5,z89]),(0,[z2,z3,z4,z22,z5,z173])],[(0,[z2,z3,z4,z8,z5,z1213]),(0,[z0,z2,z3,z221,z5,z6]),(0,[z1214,z2,z3,z8,z5,z6]),(0,[z245,z3,z4,z8,z5,z804]),(0,[z2,z3,z11,z8,z12,z6]),(0,[z2,z3,z29,z57,z5,z6]),(0,[z2,z3,z1113,z8,z5,z6])],[(0,[z114,z145,z4,z8,z5,z6]),(0,[z2,z3,z1215,z8,z5,z6]),(0,[z2,z3,z4,z1216,z5,z6]),(0,[z228,z3,z4,z306,z8,z5]),(0,[z130,z2,z3,z219,z5,z6]),(0,[z280,z2,z3,z4,z5,z173]),(0,[z2,z3,z4,z921,z101,z6])],[(0,[z2,z3,z1217,z8,z5,z6]),(0,[z2,z3,z8,z5,z1218,z6]),(0,[z2,z3,z1219,z21,z5,z6])],[(0,[z1143,z2,z3,z8,z5,z6])],[(0,[z14,z3,z4,z631,z5,z6]),(0,[z2,z3,z4,z21,z5,z277]),(0,[z2,z3,z4,z8,z5,z1220]),(0,[z2,z3,z4,z8,z1221,z6]),(1,[z2,z3,z790,z5,z6]),(0,[z2,z3,z4,z5,z156,z6]),(0,[z0,z2,z3,z4,z6,z733]),(0,[z2,z3,z4,z102,z21,z34]),(0,[z2,z3,z1222,z8,z5,z6])]],
   [[(0,[z2,z3,z4,z8,z5,z6]),(0,[z0,z36,z2,z3,z418,z6]),(0,[z1094,z72,z2,z3,z8,z6]),(0,[z204,z2,z8,z291,z5,z6])],[(0,[z2,z3,z1223,z8,z5,z6]),(0,[z0,z2,z3,z4,z704,z6]),(0,[z2,z182,z170,z107,z8,z5]),(0,[z2,z3,z180,z8,z5,z6])],[(0,[z0,z2,z3,z418,z8,z6]),(0,[z1224,z3,z4,z8,z5,z6]),(0,[z0,z2,z3,z403,z29,z6]),(0,[z0,z2,z3,z25,z4,z6]),(0,[z2,z3,z8,z5,z989,z6])],[(0,[z2,z4,z8,z66,z148,z5]),(0,[z2,z3,z21,z5,z841,z6])],[(0,[z2,z3,z221,z8,z5,z199]),(0,[z2,z3,z8,z5,z190,z6]),(0,[z72,z2,z3,z183,z8,z6])],[(0,[z2,z3,z4,z8,z1225,z6]),(0,[z1226,z2,z3,z4,z8,z5])],[(0,[z68,z2,z4,z64,z8,z5]),(0,[z2,z3,z1227,z8,z5,z6]),(0,[z2,z3,z1209,z8,z5,z6]),(0,[z2,z141,z3,z88,z8,z5]),(0,[z2,z3,z29,z8,z152,z6])],[(0,[z0,z2,z3,z4,z365,z6]),(0,[z2,z3,z4,z1228,z8,z5]),(0,[z9,z2,z8,z12,z10,z6])],[(0,[z2,z3,z1229,z8,z5,z6]),(0,[z520,z3,z4,z8,z66,z5]),(0,[z3,z37,z8,z5,z6,z117])],[(0,[z41,z3,z15,z12,z5,z6]),(0,[z16,z3,z4,z246,z8,z5]),(0,[z2,z3,z8,z5,z6,z1230]),(0,[z2,z3,z71,z21,z5,z6]),(0,[z2,z3,z8,z5,z1231,z6]),(0,[z0,z431,z2,z3,z4,z6]),(0,[z0,z2,z3,z5,z265,z6]),(0,[z2,z3,z4,z21,z5,z1232])],[(0,[z0,z316,z2,z3,z4,z6])],[(0,[z2,z3,z8,z62,z12,z6]),(0,[z2,z3,z4,z5,z1233,z6]),(0,[z3,z1234,z4,z8,z5,z6]),(0,[z2,z3,z1219,z8,z5,z6]),(0,[z2,z3,z4,z22,z5,z59])],[(0,[z2,z3,z8,z1235,z5,z6]),(0,[z2,z3,z4,z8,z1236,z6]),(0,[z874,z2,z3,z8,z5,z6])],[(0,[z2,z3,z4,z8,z5,z277]),(0,[z2,z326,z3,z8,z62,z6]),(0,[z2,z3,z4,z8,z5,z804]),(0,[z0,z2,z3,z29,z6,z70]),(0,[z2,z296,z3,z21,z5,z6]),(0,[z228,z3,z4,z363,z8,z5]),(0,[z478,z0,z2,z3,z29,z6])],[(0,[z2,z1237,z4,z8,z5,z6]),(0,[z0,z9,z2,z324,z4,z6]),(0,[z2,z3,z4,z21,z592,z6]),(0,[z2,z3,z8,z5,z935,z6])],[(0,[z39,z523,z3,z8,z5,z6]),(0,[z2,z4,z8,z5,z1238,z6]),(0,[z14,z326,z3,z63,z5,z6]),(0,[z0,z16,z2,z3,z25,z4]),(0,[z2,z3,z1239,z4,z8,z6]),(0,[z1240,z2,z3,z4,z8,z5]),(0,[z2,z3,z8,z1241,z5,z6])]],
   [[(0,[z2,z3,z4,z8,z1242,z6]),(0,[z2,z810,z4,z8,z5,z6]),(0,[z2,z3,z4,z5,z1243,z6]),(0,[z2,z3,z1244,z8,z5,z6]),(0,[z2,z3,z1245,z4,z8,z6]),(0,[z2,z3,z29,z401,z5,z6])],[(0,[z2,z3,z4,z8,z1246,z6]),(0,[z51,z2,z3,z397,z108,z6]),(0,[z0,z2,z3,z29,z480,z6])],[(0,[z2,z3,z4,z8,z5,z1247]),(0,[z405,z3,z23,z8,z5,z6]),(0,[z36,z3,z581,z8,z80,z6])],[(0,[z1248,z2,z4,z8,z5,z6]),(0,[z2,z3,z8,z1249,z5,z6]),(0,[z2,z3,z1250,z8,z5,z6]),(1,[z3,z4,z8,z5,z804]),(0,[z2,z3,z576,z4,z21,z5]),(0,[z0,z2,z143,z4,z148,z6]),(0,[z17,z2,z3,z21,z5,z186])],[(0,[z32,z3,z23,z8,z5,z6]),(0,[z2,z3,z85,z12,z5,z6]),(0,[z0,z2,z3,z37,z5,z6])],[(0,[z36,z3,z418,z8,z80,z6])],[(0,[z9,z2,z4,z8,z5,z218]),(0,[z0,z2,z3,z4,z5,z218]),(0,[z2,z3,z4,z1251,z5,z6]),(0,[z2,z3,z8,z5,z6,z1252]),(0,[z0,z216,z2,z3,z4,z6])],[(0,[z2,z4,z8,z5,z6,z1253]),(0,[z2,z3,z366,z12,z5,z6]),(0,[z2,z3,z71,z8,z5,z6]),(0,[z2,z3,z397,z107,z8,z6]),(0,[z2,z3,z4,z8,z5,z1232]),(0,[z51,z2,z3,z790,z5,z6]),(0,[z305,z0,z2,z3,z29,z6])],[(0,[z2,z3,z4,z1254,z8,z5]),(0,[z2,z3,z64,z8,z12,z5]),(0,[z2,z3,z8,z5,z1255,z6])],[],[(0,[z0,z639,z2,z3,z4,z6]),(0,[z0,z1153,z2,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z731])],[(0,[z2,z296,z3,z8,z5,z6]),(0,[z168,z2,z3,z75,z8,z5]),(0,[z2,z3,z4,z5,z1256,z6]),(0,[z2,z3,z4,z436,z5,z6]),(0,[z2,z3,z1257,z8,z5,z6])],[(0,[z2,z3,z4,z8,z1258,z6]),(0,[z912,z2,z3,z4,z5,z6]),(0,[z2,z3,z8,z1259,z5,z6]),(0,[z2,z3,z8,z5,z6,z1260]),(0,[z2,z3,z4,z8,z1261,z6]),(0,[z0,z2,z3,z4,z5,z964]),(0,[z0,z2,z3,z229,z101,z6])],[(0,[z2,z3,z4,z8,z1262,z6]),(0,[z9,z2,z4,z8,z66,z5])],[(0,[z114,z390,z4,z8,z5,z6]),(0,[z2,z3,z158,z21,z5,z6]),(0,[z2,z3,z1263,z8,z5,z6]),(0,[z2,z3,z99,z8,z1264,z6])],[(0,[z2,z3,z1265,z8,z5,z6]),(0,[z0,z2,z3,z544,z4,z6]),(0,[z2,z3,z581,z366,z5,z6]),(0,[z9,z2,z4,z8,z1071,z6]),(0,[z2,z3,z21,z5,z265,z6]),(0,[z2,z3,z1266,z8,z5,z6])]],
   [[(0,[z2,z3,z1267,z8,z5,z6]),(0,[z1268,z3,z4,z8,z5,z6]),(0,[z2,z3,z97,z5,z601,z6]),(0,[z2,z3,z8,z5,z1269,z6]),(0,[z3,z8,z12,z5,z6,z117])],[(0,[z2,z4,z8,z5,z115,z6]),(0,[z132,z164,z2,z4,z5,z6]),(0,[z1270,z2,z3,z4,z5,z6]),(0,[z0,z9,z2,z143,z4,z6]),(0,[z17,z2,z3,z8,z5,z186]),(0,[z0,z17,z2,z3,z5,z186])],[(0,[z2,z3,z139,z8,z5,z218]),(0,[z2,z3,z4,z665,z21,z6]),(0,[z2,z3,z8,z12,z619,z6])],[(0,[z2,z3,z1271,z8,z5,z6]),(0,[z0,z169,z633,z3,z4,z6]),(0,[z2,z3,z4,z317,z5,z6])],[(0,[z2,z3,z264,z8,z5,z243]),(0,[z2,z3,z4,z24,z21,z5]),(0,[z16,z3,z4,z8,z556,z5]),(0,[z2,z3,z4,z8,z1272,z6]),(0,[z0,z2,z521,z3,z4,z6]),(0,[z2,z3,z8,z12,z5,z1185]),(0,[z0,z2,z3,z12,z21,z6]),(0,[z2,z3,z99,z12,z21,z6])],[(0,[z1273,z2,z3,z4,z5,z6]),(0,[z533,z3,z78,z8,z5,z6]),(0,[z520,z3,z8,z97,z5,z6]),(0,[z2,z3,z576,z4,z5,z601]),(0,[z0,z2,z3,z4,z317,z6]),(0,[z56,z2,z3,z12,z5,z6])],[(0,[z2,z29,z8,z252,z5,z6]),(0,[z2,z3,z8,z248,z12,z6]),(0,[z2,z3,z29,z8,z66,z5]),(0,[z2,z4,z8,z5,z116,z42]),(0,[z2,z3,z8,z5,z1274,z6]),(0,[z0,z196,z2,z3,z4,z6])],[(0,[z2,z3,z4,z62,z85,z6]),(0,[z2,z3,z4,z22,z86,z5]),(0,[z228,z3,z183,z8,z5,z6]),(0,[z2,z3,z8,z5,z1275,z6]),(0,[z2,z3,z4,z5,z1276,z6])],[(0,[z0,z36,z2,z3,z581,z6]),(0,[z2,z3,z4,z8,z1277,z6]),(0,[z520,z130,z3,z4,z5,z6]),(0,[z130,z2,z3,z12,z5,z6]),(0,[z69,z2,z325,z4,z8,z5]),(0,[z3,z4,z1278,z8,z5,z6])],[(0,[z2,z3,z1279,z8,z5,z6]),(0,[z2,z3,z8,z1280,z5,z6]),(0,[z2,z3,z8,z1281,z5,z6])],[(0,[z96,z2,z4,z248,z81,z6]),(0,[z17,z2,z3,z8,z5,z273])],[(0,[z132,z2,z103,z8,z5,z6]),(0,[z9,z520,z4,z8,z5,z6]),(0,[z3,z4,z8,z66,z5,z54]),(0,[z2,z3,z8,z12,z629,z6]),(0,[z0,z2,z3,z29,z336,z6])],[(0,[z2,z3,z158,z8,z5,z6]),(0,[z0,z36,z3,z4,z80,z6]),(0,[z1282,z3,z4,z8,z5,z6]),(0,[z72,z2,z3,z4,z21,z6]),(0,[z455,z3,z4,z21,z5,z6])],[(0,[z520,z3,z219,z8,z5,z6]),(0,[z2,z3,z29,z8,z1264,z6]),(0,[z2,z3,z25,z4,z8,z173])],[(0,[z2,z3,z8,z1283,z5,z6]),(0,[z1284,z2,z3,z4,z8,z5]),(0,[z2,z3,z4,z1285,z5,z6]),(0,[z2,z3,z8,z1286,z5,z6])],[(0,[z0,z2,z3,z593,z4,z6]),(0,[z679,z0,z2,z3,z4,z6]),(0,[z2,z3,z29,z8,z442,z6])]],
   [[(0,[z2,z3,z8,z1287,z5,z6]),(0,[z169,z3,z103,z8,z133,z6]),(0,[z3,z4,z8,z5,z30,z232]),(0,[z2,z3,z403,z397,z4,z6]),(0,[z0,z2,z3,z1174,z5,z6])],[(0,[z2,z3,z4,z8,z5,z1288]),(0,[z1,z3,z8,z447,z5,z6]),(0,[z2,z3,z397,z78,z8,z6]),(0,[z2,z3,z1289,z8,z5,z6]),(0,[z2,z4,z8,z5,z977,z89]),(0,[z2,z3,z1290,z8,z5,z6])],[(0,[z132,z2,z4,z8,z134,z5]),(0,[z2,z3,z1291,z8,z5,z6]),(0,[z2,z3,z29,z125,z5,z6])],[(0,[z3,z4,z8,z5,z54,z6]),(0,[z1292,z2,z3,z4,z5,z6]),(0,[z1293,z2,z3,z4,z5,z6]),(0,[z2,z3,z29,z12,z21,z6]),(1,[z2,z3,z8,z935,z6])],[(0,[z2,z3,z29,z8,z554,z6]),(0,[z2,z3,z29,z8,z134,z5]),(0,[z2,z3,z8,z12,z217,z6])],[(0,[z0,z2,z3,z312,z4,z6]),(0,[z2,z3,z1294,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z1295]),(0,[z2,z1296,z4,z8,z5,z6]),(0,[z2,z3,z29,z8,z612,z6]),(0,[z2,z3,z4,z8,z248,z6]),(0,[z0,z2,z3,z261,z5,z6])],[(0,[z1297,z3,z4,z8,z5,z6]),(0,[z130,z2,z3,z576,z4,z5]),(0,[z3,z4,z8,z5,z6,z1298])],[(0,[z1299,z2,z3,z4,z8,z5]),(0,[z2,z3,z29,z8,z380,z6]),(0,[z0,z2,z3,z4,z6,z490])],[(0,[z520,z3,z4,z8,z5,z6]),(0,[z2,z3,z29,z149,z8,z5]),(0,[z2,z4,z64,z8,z252,z5]),(0,[z51,z2,z3,z491,z5,z6]),(0,[z2,z3,z1300,z8,z5,z6]),(0,[z135,z0,z2,z3,z29,z6]),(0,[z2,z3,z25,z4,z21,z95])],[(0,[z0,z2,z3,z4,z5,z1110]),(0,[z2,z4,z5,z308,z6,z383])],[(0,[z455,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z5,z1301,z6]),(0,[z2,z3,z317,z12,z5,z6])],[(0,[z16,z3,z4,z8,z5,z203]),(0,[z1302,z2,z3,z4,z5,z6]),(0,[z2,z3,z1303,z8,z5,z6]),(0,[z2,z3,z1304,z8,z5,z6])],[(0,[z0,z168,z2,z3,z4,z5]),(0,[z2,z3,z149,z4,z21,z5]),(0,[z3,z4,z8,z5,z855,z6]),(0,[z2,z3,z1305,z8,z5,z6])],[(0,[z2,z3,z4,z1306,z5,z6]),(0,[z0,z2,z3,z438,z5,z6]),(0,[z2,z3,z438,z125,z5,z6]),(0,[z2,z3,z161,z125,z5,z6]),(0,[z69,z2,z8,z5,z50,z89])],[(0,[z524,z3,z78,z8,z5,z6]),(0,[z157,z2,z3,z4,z21,z6]),(0,[z2,z3,z1307,z4,z8,z5]),(0,[z2,z3,z8,z1264,z5,z6]),(0,[z2,z3,z374,z8,z12,z6])],[(0,[z168,z2,z3,z92,z8,z5]),(0,[z2,z4,z8,z1308,z5,z6]),(0,[z16,z3,z4,z8,z309,z5])]],
   [[(0,[z2,z3,z8,z12,z5,z6]),(0,[z2,z326,z3,z24,z8,z5]),(0,[z0,z2,z421,z3,z4,z6]),(0,[z0,z2,z3,z29,z4,z6]),(0,[z0,z2,z3,z25,z4,z173]),(0,[z2,z1119,z3,z4,z8,z5])],[(0,[z639,z2,z3,z29,z8,z6]),(0,[z0,z2,z3,z158,z5,z6]),(0,[z2,z3,z8,z5,z1309,z6])],[(0,[z2,z3,z1310,z4,z8,z5]),(0,[z2,z3,z4,z8,z5,z1311]),(0,[z3,z4,z8,z80,z5,z243]),(0,[z2,z3,z170,z4,z21,z5]),(0,[z2,z3,z4,z5,z1312,z6])],[(0,[z114,z4,z350,z8,z5,z6]),(0,[z2,z3,z4,z8,z1313,z6]),(0,[z0,z2,z3,z4,z85,z6]),(0,[z2,z3,z1314,z8,z5,z6]),(0,[z2,z3,z1315,z8,z5,z6]),(0,[z51,z2,z3,z397,z8,z6]),(0,[z0,z2,z3,z29,z181,z6]),(0,[z2,z3,z374,z4,z22,z6])],[(0,[z2,z3,z4,z1316,z5,z6]),(0,[z2,z3,z1317,z8,z5,z6]),(0,[z2,z3,z176,z103,z8,z5]),(0,[z333,z3,z4,z8,z5,z70]),(0,[z3,z1318,z4,z8,z5,z6]),(0,[z2,z3,z4,z99,z317,z6])],[(0,[z157,z2,z3,z4,z24,z8]),(0,[z17,z2,z3,z75,z8,z5]),(0,[z2,z3,z1244,z8,z248,z6]),(1,[z56,z2,z3,z29,z6])],[(0,[z132,z2,z4,z21,z5,z6]),(0,[z2,z3,z4,z5,z1319,z6]),(0,[z2,z1320,z4,z8,z5,z6])],[(0,[z2,z3,z1321,z8,z5,z6]),(0,[z2,z296,z141,z3,z8,z5]),(0,[z0,z69,z2,z4,z5,z89]),(0,[z2,z3,z401,z12,z5,z6]),(0,[z1322,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z82,z5,z172])],[(0,[z2,z3,z4,z5,z1323,z6]),(0,[z96,z2,z4,z81,z5,z6]),(0,[z51,z2,z3,z74,z5,z6])],[(0,[z0,z147,z2,z3,z29,z6]),(0,[z0,z2,z3,z4,z24,z5]),(0,[z222,z2,z182,z3,z8,z5]),(0,[z2,z3,z47,z5,z417,z6])],[(0,[z2,z3,z4,z8,z5,z1324]),(0,[z2,z3,z1325,z8,z5,z6]),(0,[z2,z3,z1326,z8,z5,z6]),(0,[z41,z3,z29,z15,z5,z6]),(0,[z69,z2,z4,z21,z5,z89]),(0,[z2,z3,z29,z99,z8,z6]),(0,[z2,z3,z29,z8,z217,z6]),(0,[z2,z3,z4,z113,z21,z6])],[(0,[z1327,z2,z3,z4,z8,z6]),(0,[z2,z3,z1328,z8,z5,z6]),(0,[z2,z3,z21,z5,z943,z6])],[(0,[z2,z3,z8,z5,z777,z186])],[(0,[z2,z3,z8,z12,z5,z277]),(0,[z16,z3,z4,z8,z5,z70])],[(0,[z0,z2,z3,z103,z5,z6]),(0,[z2,z3,z1329,z8,z5,z6]),(0,[z2,z3,z8,z5,z1330,z6])],[(0,[z2,z3,z8,z5,z1331,z6]),(0,[z2,z4,z8,z102,z383,z34])]],
   [[(0,[z0,z3,z4,z5,z54,z6]),(0,[z56,z2,z3,z29,z44,z6])],[(0,[z16,z3,z8,z5,z190,z70])],[(0,[z2,z3,z4,z5,z1332,z6]),(0,[z169,z3,z4,z8,z134,z5]),(0,[z0,z2,z3,z311,z5,z6]),(0,[z0,z2,z3,z29,z18,z6]),(0,[z2,z3,z4,z99,z921,z6])],[(0,[z114,z390,z4,z21,z5,z6]),(0,[z2,z3,z92,z388,z5,z6]),(0,[z2,z3,z1138,z8,z5,z6]),(0,[z2,z3,z4,z8,z62,z6]),(0,[z169,z3,z4,z104,z133,z6]),(0,[z2,z3,z438,z21,z5,z6]),(0,[z2,z3,z8,z12,z673,z6])],[(0,[z132,z2,z4,z8,z5,z6]),(0,[z2,z3,z1333,z4,z8,z5]),(0,[z2,z4,z252,z21,z5,z6]),(0,[z2,z3,z1334,z8,z5,z6]),(0,[z2,z3,z4,z8,z1335,z6]),(0,[z0,z9,z2,z4,z116,z6]),(0,[z455,z3,z4,z5,z308,z6])],[(0,[z14,z3,z4,z63,z5,z6]),(0,[z2,z3,z8,z1336,z5,z6]),(0,[z2,z3,z161,z99,z8,z6]),(0,[z0,z664,z2,z3,z29,z6]),(0,[z0,z2,z3,z11,z12,z6]),(0,[z2,z3,z8,z5,z1337,z6]),(0,[z455,z3,z4,z436,z5,z6])],[(0,[z2,z3,z29,z8,z5,z6]),(0,[z2,z3,z1338,z8,z5,z6]),(0,[z0,z2,z3,z4,z6,z547])],[(0,[z0,z2,z3,z29,z23,z6]),(0,[z2,z3,z4,z1339,z5,z6]),(0,[z2,z3,z29,z8,z249,z6]),(0,[z2,z3,z93,z5,z260,z6])],[(0,[z2,z3,z1340,z4,z8,z5]),(0,[z2,z3,z4,z8,z5,z1341]),(0,[z69,z2,z4,z8,z5,z89])],[(0,[z2,z3,z4,z1342,z5,z6]),(0,[z2,z3,z4,z1343,z5,z6]),(0,[z169,z3,z4,z8,z133,z6]),(0,[z0,z2,z3,z244,z5,z6]),(0,[z2,z3,z244,z5,z104,z6]),(0,[z2,z3,z1344,z8,z5,z6]),(0,[z2,z3,z1345,z8,z5,z6]),(0,[z69,z2,z180,z8,z5,z89]),(0,[z2,z3,z29,z8,z512,z6]),(0,[z2,z3,z58,z8,z217,z6])],[(0,[z2,z3,z1346,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z1347]),(0,[z3,z4,z8,z80,z855,z6]),(0,[z2,z771,z3,z4,z5,z6])],[(0,[z164,z2,z3,z176,z4,z5]),(0,[z2,z40,z724,z8,z5,z6]),(0,[z2,z3,z82,z8,z5,z276]),(0,[z0,z780,z2,z4,z5,z6]),(0,[z1348,z0,z2,z3,z5,z6]),(0,[z0,z455,z3,z4,z8,z6]),(0,[z2,z3,z4,z8,z367,z34])],[(0,[z2,z3,z4,z8,z5,z1349]),(0,[z2,z3,z4,z8,z5,z1350]),(0,[z2,z3,z1351,z8,z5,z6]),(0,[z2,z3,z453,z8,z12,z6]),(0,[z51,z2,z3,z563,z5,z6]),(0,[z1284,z2,z3,z29,z8,z5])],[(0,[z2,z3,z4,z8,z1352,z6]),(0,[z2,z3,z1353,z8,z5,z6]),(0,[z2,z3,z8,z1354,z5,z6]),(0,[z2,z3,z18,z12,z5,z235])],[(0,[z2,z3,z4,z8,z5,z1355]),(0,[z2,z3,z1356,z8,z5,z6]),(0,[z2,z3,z29,z85,z5,z6]),(0,[z0,z2,z3,z229,z8,z6]),(0,[z0,z2,z3,z299,z5,z6]),(0,[z2,z3,z8,z5,z1033,z6])],[(0,[z0,z2,z3,z4,z408,z6]),(0,[z96,z2,z71,z81,z5,z6]),(0,[z162,z3,z289,z8,z5,z6]),(0,[z335,z2,z480,z8,z5,z6])]],
   [[(0,[z0,z2,z4,z5,z115,z6]),(0,[z9,z2,z29,z8,z10,z6]),(0,[z0,z2,z3,z4,z66,z5]),(0,[z0,z2,z143,z3,z438,z6]),(0,[z0,z2,z3,z29,z99,z6]),(0,[z2,z3,z4,z21,z5,z1357]),(0,[z4,z8,z5,z6,z117,z383])],[(0,[z2,z3,z438,z8,z5,z6]),(0,[z2,z3,z93,z286,z5,z6]),(0,[z2,z3,z8,z5,z225,z6]),(0,[z56,z2,z3,z29,z8,z6])],[(0,[z2,z3,z1358,z8,z5,z6]),(0,[z2,z3,z4,z99,z85,z6]),(0,[z2,z3,z8,z1359,z5,z6]),(0,[z520,z4,z8,z148,z5,z6]),(0,[z2,z3,z8,z5,z6,z1105]),(0,[z2,z3,z4,z18,z5,z235])],[(0,[z2,z3,z4,z8,z5,z1360]),(0,[z0,z2,z3,z4,z6,z577]),(0,[z823,z3,z4,z8,z5,z6]),(0,[z0,z915,z3,z4,z5,z6])],[(0,[z2,z3,z1361,z8,z5,z6]),(0,[z3,z4,z8,z5,z1362,z6]),(0,[z26,z2,z538,z4,z5,z6]),(0,[z0,z1184,z3,z4,z5,z6])],[(0,[z2,z1363,z4,z8,z5,z6]),(0,[z2,z3,z4,z5,z1364,z6])],[(0,[z0,z2,z3,z390,z29,z6]),(0,[z2,z3,z1365,z8,z5,z6]),(0,[z2,z3,z4,z8,z1366,z6]),(0,[z2,z3,z8,z5,z1367,z6])],[(0,[z1368,z2,z3,z4,z5,z6]),(0,[z3,z4,z15,z783,z5,z6]),(0,[z2,z8,z12,z5,z115,z6]),(0,[z164,z2,z3,z12,z5,z6]),(0,[z2,z3,z4,z248,z317,z6]),(0,[z2,z3,z4,z21,z5,z776]),(0,[z2,z3,z1369,z8,z5,z6]),(0,[z2,z3,z4,z8,z102,z34])],[(0,[z2,z3,z4,z1370,z5,z6]),(0,[z16,z296,z3,z8,z5,z70]),(0,[z3,z8,z451,z12,z5,z6]),(0,[z0,z2,z3,z29,z93,z6]),(0,[z0,z2,z3,z5,z282,z6])],[(0,[z2,z3,z4,z64,z8,z62]),(0,[z169,z3,z4,z8,z651,z6]),(0,[z0,z16,z2,z3,z29,z6]),(0,[z2,z3,z31,z8,z12,z6]),(0,[z192,z2,z3,z92,z5,z6])],[(0,[z0,z2,z3,z4,z6,z445]),(0,[z56,z2,z3,z11,z4,z6]),(0,[z2,z3,z8,z5,z1371,z6])],[(0,[z14,z633,z3,z4,z5,z6]),(0,[z2,z3,z103,z5,z104,z6]),(0,[z0,z2,z3,z4,z598,z6]),(0,[z2,z3,z219,z5,z601,z6]),(0,[z2,z3,z109,z8,z12,z6])],[(0,[z114,z4,z8,z456,z5,z6]),(0,[z197,z3,z23,z8,z5,z6]),(0,[z2,z1372,z4,z8,z5,z6])],[(0,[z39,z3,z289,z8,z5,z6]),(0,[z2,z3,z4,z8,z1373,z5]),(0,[z245,z3,z4,z21,z5,z30]),(0,[z2,z3,z1374,z8,z5,z6]),(0,[z520,z3,z4,z21,z5,z6]),(0,[z2,z3,z8,z1375,z5,z6])],[(0,[z2,z3,z1376,z8,z5,z6]),(0,[z0,z2,z3,z4,z134,z5]),(0,[z2,z3,z4,z8,z5,z880]),(0,[z2,z3,z4,z8,z5,z1357]),(0,[z0,z520,z3,z4,z5,z6]),(0,[z2,z3,z1377,z4,z8,z6]),(0,[z17,z2,z3,z8,z5,z777]),(0,[z2,z3,z4,z18,z5,z435])],[(0,[z245,z2,z296,z3,z8,z5]),(0,[z0,z2,z3,z4,z612,z6]),(0,[z2,z3,z8,z5,z1378,z6]),(0,[z0,z2,z3,z29,z397,z6]),(0,[z2,z3,z25,z8,z95,z282])]],
   [[(0,[z2,z3,z4,z134,z5,z104]),(0,[z9,z130,z2,z3,z4,z6]),(0,[z2,z1379,z3,z4,z8,z5]),(0,[z2,z3,z790,z108,z5,z6]),(0,[z2,z3,z29,z5,z308,z6]),(0,[z437,z3,z8,z447,z5,z6])],[(0,[z1380,z3,z4,z8,z5,z6]),(0,[z2,z3,z4,z18,z434,z5]),(0,[z0,z2,z3,z29,z6,z34]),(0,[z2,z3,z8,z12,z5,z1288]),(0,[z0,z2,z3,z4,z380,z6])],[(0,[z3,z799,z4,z8,z5,z6]),(0,[z0,z2,z3,z4,z619,z6]),(0,[z3,z4,z8,z5,z1149,z6]),(0,[z2,z3,z29,z8,z592,z6]),(0,[z0,z314,z2,z3,z4,z6]),(0,[z0,z2,z3,z46,z5,z6]),(0,[z1381,z2,z3,z8,z5,z6])],[(0,[z2,z3,z4,z8,z1382,z5]),(0,[z2,z838,z4,z8,z5,z6]),(0,[z2,z3,z1383,z8,z5,z6]),(0,[z0,z169,z2,z3,z12,z6]),(0,[z2,z3,z418,z99,z8,z6]),(0,[z0,z2,z3,z634,z4,z6]),(0,[z72,z96,z2,z4,z81,z6]),(0,[z2,z3,z1384,z8,z5,z6]),(0,[z0,z2,z3,z239,z4,z6])],[(0,[z1385,z2,z3,z4,z5,z6]),(0,[z2,z3,z1386,z8,z5,z6]),(0,[z2,z4,z8,z5,z1387,z6]),(0,[z222,z2,z3,z8,z12,z5]),(0,[z2,z3,z22,z5,z59,z225])],[(0,[z0,z169,z16,z3,z4,z6]),(0,[z2,z3,z4,z306,z21,z5]),(0,[z2,z1388,z4,z8,z5,z6]),(0,[z2,z3,z4,z8,z5,z776])],[(0,[z2,z3,z1389,z8,z5,z6]),(0,[z2,z3,z4,z5,z601,z6]),(0,[z0,z2,z4,z5,z6,z383]),(0,[z0,z2,z3,z4,z921,z6])],[(0,[z2,z3,z4,z1390,z5,z6]),(0,[z9,z2,z4,z8,z625,z6])],[(0,[z2,z3,z1391,z4,z8,z6]),(0,[z2,z3,z397,z23,z8,z6]),(0,[z702,z17,z2,z3,z8,z5]),(0,[z2,z3,z8,z1392,z5,z6]),(0,[z2,z3,z905,z4,z8,z5])],[(0,[z2,z3,z1393,z8,z5,z6]),(0,[z16,z3,z158,z8,z5,z70]),(0,[z2,z3,z8,z5,z172,z396]),(0,[z2,z3,z29,z317,z5,z6])],[(0,[z169,z4,z8,z115,z133,z6]),(0,[z2,z4,z8,z5,z6,z383]),(0,[z3,z4,z8,z5,z1394,z6]),(0,[z455,z3,z8,z12,z5,z6]),(0,[z0,z2,z3,z4,z5,z1108]),(1,[z0,z2,z3,z229,z6]),(0,[z2,z3,z1395,z8,z5,z6])],[(0,[z2,z3,z4,z8,z5,z1396]),(0,[z245,z3,z4,z8,z5,z30]),(0,[z69,z2,z4,z8,z5,z977]),(0,[z0,z2,z3,z4,z629,z6]),(0,[z2,z3,z993,z4,z8,z5]),(0,[z923,z2,z3,z8,z5,z6]),(0,[z1348,z2,z3,z8,z5,z6]),(0,[z2,z3,z374,z4,z6,z235])],[(0,[z2,z4,z8,z5,z1397,z6]),(0,[z2,z3,z29,z8,z476,z6]),(0,[z222,z2,z3,z180,z8,z5]),(0,[z192,z0,z2,z3,z29,z6]),(0,[z1398,z2,z4,z8,z5,z6]),(0,[z2,z3,z4,z5,z417,z6])],[(0,[z245,z2,z3,z88,z8,z5]),(0,[z2,z3,z4,z1399,z5,z6]),(0,[z2,z4,z8,z864,z5,z6]),(0,[z2,z3,z8,z1196,z5,z6]),(0,[z2,z3,z125,z12,z5,z6]),(0,[z2,z3,z11,z728,z4,z6]),(0,[z2,z3,z37,z99,z8,z6]),(0,[z2,z3,z299,z21,z5,z6])],[(0,[z1,z3,z8,z288,z5,z6]),(0,[z14,z3,z63,z12,z5,z6]),(0,[z157,z2,z4,z8,z252,z6]),(0,[z2,z3,z1400,z8,z5,z6]),(0,[z0,z2,z143,z3,z4,z6]),(0,[z0,z2,z3,z4,z498,z6]),(0,[z2,z3,z21,z5,z282,z6])],[(0,[z3,z838,z4,z8,z5,z6]),(0,[z2,z3,z418,z8,z5,z6]),(0,[z2,z3,z1401,z8,z5,z6]),(0,[z168,z2,z182,z3,z8,z5]),(0,[z1,z3,z8,z5,z6,z292]),(0,[z314,z2,z4,z8,z102,z5])]],
   [[(0,[z68,z2,z4,z21,z5,z6]),(0,[z96,z2,z81,z12,z5,z6])],[(0,[z157,z41,z2,z3,z4,z6]),(0,[z2,z3,z297,z21,z5,z6]),(0,[z2,z3,z4,z22,z5,z731])],[(0,[z2,z3,z795,z8,z5,z6]),(0,[z0,z41,z2,z3,z29,z6]),(0,[z0,z2,z3,z418,z4,z6]),(0,[z16,z3,z4,z21,z5,z70]),(0,[z2,z3,z4,z8,z1402,z6])],[(0,[z2,z3,z4,z1403,z8,z5]),(0,[z2,z3,z4,z8,z5,z1404]),(0,[z0,z2,z3,z561,z6,z34]),(0,[z2,z208,z4,z386,z5,z6])],[(0,[z2,z3,z4,z5,z1405,z6]),(0,[z2,z3,z581,z85,z5,z6]),(0,[z2,z3,z438,z317,z5,z6]),(0,[z2,z3,z161,z317,z5,z6]),(0,[z0,z2,z3,z4,z217,z6]),(0,[z2,z3,z1406,z21,z5,z6])],[(0,[z2,z3,z4,z1407,z5,z6]),(0,[z3,z4,z8,z5,z1408,z6]),(0,[z2,z3,z4,z21,z255,z6])],[(0,[z2,z3,z176,z4,z8,z5]),(0,[z2,z3,z4,z363,z21,z5]),(0,[z2,z3,z4,z8,z5,z977]),(0,[z1409,z2,z3,z4,z8,z6]),(0,[z0,z2,z3,z4,z6,z34])],[(0,[z169,z3,z4,z8,z134,z133]),(0,[z2,z3,z418,z85,z5,z6]),(0,[z2,z3,z4,z8,z5,z811]),(0,[z2,z3,z8,z1410,z5,z6]),(0,[z0,z2,z3,z397,z4,z6]),(0,[z2,z3,z4,z5,z731,z235])],[(0,[z39,z3,z23,z21,z5,z6])],[(0,[z2,z3,z1411,z8,z5,z6]),(0,[z2,z3,z4,z21,z5,z936]),(0,[z314,z2,z8,z5,z561,z6])],[(0,[z2,z3,z1412,z8,z5,z6]),(0,[z314,z2,z4,z99,z8,z6])],[(0,[z157,z2,z3,z29,z8,z6]),(0,[z2,z4,z8,z5,z1071,z6]),(0,[z2,z3,z299,z8,z5,z6]),(0,[z2,z3,z403,z93,z5,z6]),(0,[z2,z3,z29,z21,z5,z6]),(0,[z0,z2,z3,z538,z29,z6]),(0,[z2,z3,z4,z22,z59,z217])],[(0,[z2,z3,z397,z93,z8,z6])],[(0,[z16,z3,z8,z12,z5,z70]),(0,[z0,z2,z182,z107,z5,z6]),(0,[z2,z3,z4,z8,z5,z1413])],[(0,[z68,z2,z4,z8,z5,z6]),(0,[z2,z3,z139,z21,z5,z6]),(0,[z2,z3,z1414,z8,z5,z6]),(0,[z2,z3,z1415,z8,z5,z6]),(0,[z169,z3,z4,z21,z133,z6]),(0,[z72,z2,z3,z4,z8,z6]),(0,[z0,z2,z3,z25,z12,z6]),(0,[z2,z3,z8,z5,z172,z777]),(0,[z2,z3,z4,z5,z1416,z6])],[(0,[z2,z3,z4,z8,z5,z1417]),(0,[z2,z3,z297,z8,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z6]),(0,[z69,z2,z4,z8,z5,z124])],[(0,[z1418,z2,z3,z8,z5,z6]),(0,[z2,z3,z1419,z8,z5,z6]),(0,[z2,z3,z1420,z8,z5,z6]),(0,[z0,z2,z3,z4,z249,z6]),(0,[z2,z3,z8,z5,z238,z186]),(0,[z0,z2,z3,z29,z11,z6]),(0,[z2,z3,z4,z53,z6,z34])],[(0,[z2,z3,z1406,z8,z5,z6]),(0,[z2,z3,z92,z93,z5,z6]),(0,[z2,z3,z261,z21,z5,z6]),(0,[z2,z3,z374,z4,z22,z59])],[(0,[z0,z169,z3,z4,z30,z6]),(0,[z2,z3,z160,z21,z5,z6]),(0,[z2,z3,z1421,z8,z5,z6]),(0,[z0,z2,z3,z4,z512,z6]),(0,[z2,z3,z374,z4,z21,z6])],[(0,[z2,z3,z4,z8,z5,z1422]),(0,[z2,z3,z4,z5,z104,z6]),(0,[z664,z3,z4,z15,z5,z6]),(0,[z132,z2,z8,z12,z5,z6]),(0,[z1423,z2,z3,z8,z5,z6])],[(0,[z2,z3,z4,z5,z1424,z6]),(0,[z222,z2,z3,z82,z8,z5]),(0,[z478,z664,z3,z4,z5,z6])],[(0,[z39,z3,z23,z8,z5,z6]),(0,[z2,z3,z1425,z8,z5,z6]),(0,[z2,z3,z1426,z8,z5,z6]),(0,[z2,z3,z4,z8,z1427,z6]),(0,[z2,z3,z161,z21,z5,z6]),(0,[z2,z3,z82,z21,z5,z172]),(0,[z2,z3,z299,z22,z5,z59])],[(0,[z2,z3,z4,z8,z1428,z6]),(0,[z3,z4,z783,z63,z5,z6]),(0,[z2,z3,z1429,z8,z5,z6]),(0,[z2,z3,z8,z790,z5,z6]),(0,[z2,z3,z4,z8,z5,z936]),(0,[z2,z3,z714,z8,z5,z6]),(0,[z2,z3,z25,z4,z53,z6])],[(0,[z2,z3,z4,z8,z1430,z6]),(0,[z2,z3,z4,z1431,z5,z6]),(0,[z2,z3,z4,z8,z1432,z5]),(0,[z69,z2,z8,z12,z5,z89]),(0,[z2,z3,z29,z8,z5,z1220]),(0,[z2,z3,z29,z5,z156,z6]),(1,[z0,z314,z2,z4,z6]),(0,[z2,z3,z716,z21,z5,z6])],[(0,[z2,z3,z8,z1433,z5,z6]),(0,[z2,z1434,z4,z8,z5,z6])],[(0,[z2,z3,z1435,z8,z5,z6]),(0,[z2,z1436,z4,z8,z5,z6]),(0,[z0,z2,z667,z3,z4,z6]),(1,[z2,z3,z4,z921,z6]),(0,[z0,z2,z3,z4,z677,z6]),(0,[z2,z3,z58,z21,z5,z6]),(0,[z2,z3,z25,z4,z8,z95])],[(0,[z2,z3,z4,z8,z5,z1437]),(0,[z2,z3,z4,z1438,z5,z6]),(0,[z2,z3,z1439,z8,z5,z6]),(0,[z2,z3,z8,z1440,z5,z6]),(0,[z2,z3,z8,z194,z5,z151])],[(0,[z2,z3,z139,z8,z5,z6]),(0,[z2,z3,z1441,z8,z5,z6])],[(0,[z0,z2,z3,z4,z5,z277]),(0,[z2,z3,z1442,z8,z5,z6])],[(0,[z2,z3,z149,z4,z8,z5]),(0,[z0,z2,z3,z61,z4,z6]),(0,[z96,z2,z29,z81,z5,z6]),(0,[z2,z141,z3,z299,z8,z5])],[(0,[z2,z3,z4,z8,z5,z1443]),(0,[z2,z3,z4,z21,z5,z199]),(0,[z1444,z2,z3,z8,z5,z6]),(0,[z2,z3,z92,z613,z5,z6]),(0,[z72,z3,z4,z8,z451,z6]),(0,[z2,z3,z4,z1445,z5,z6]),(0,[z0,z2,z3,z29,z116,z6])]]]

def SA : ℕ × List W → Bool := fun c => !inB2 8 256 bkA c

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 490) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 490).take 491) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 981).take 479) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1460).take 21) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1481)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [490, 491, 479, 21] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_nil pbend))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 97).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 97).take 108).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 205).take 94).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 299).take 102).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 401).take 92).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc5 : chunkOK 5 ((bkB.flatten.drop 493).take 19).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [97, 108, 94, 102, 92, 19] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_cons pc5 (windowsF_nil pcend))))))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 8) (nb1 := 256) (g2 := 16) (nb2 := 512) (by norm_num) gf windowsC windowsB windowsA

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem witness_ok : ∀ x : Fin 6 → Bool, Circuit.eval witness (List.ofFn x) = target x := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_ok : ∀ k : Fin 256, target (fun i => (rows.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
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

end PEqualNP.Outside.L_meta_83405

theorem PEqualNP.Outside.L_meta_83405 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3936927872 * 2 ^ 32 + 3903373312) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3936927872 * 2 ^ 32 + 3903373312) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_83405.solve