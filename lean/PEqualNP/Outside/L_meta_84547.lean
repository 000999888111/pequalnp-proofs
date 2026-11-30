import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_84547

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
  Nat.testBit (3936938120 * 2 ^ 32 + 3902849024) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x0039b0edb0ddbe11#64 ++ 0x0000e6c3b6c376f8#64 ++ 0xf1fff1fff1fffe3f#64 ++ 0xefc7ffc7ffc7fff8#64 : BitVec 256),
   (0x06845616d62f86c8#64 ++ 0x401a11585b58be1b#64 ++ 0xfe847e1ffe3f8fd5#64 ++ 0x7bfa11f87ff8fe3f#64 : BitVec 256),
   (0x7b068b638b42db44#64 ++ 0x09ec1a2d8e2d0b6d#64 ++ 0xff078fe38fc3ffe6#64 ++ 0xfffc1e3f8e3f0fff#64 : BitVec 256),
   (0x3dd80dbc0df40d83#64 ++ 0x24f76036f037d036#64 ++ 0xfff80ffc0ffc0ff8#64 ++ 0xb3ffe03ff03ff03f#64 : BitVec 256),
   (0xdfef70000fbb6000#64 ++ 0xe37fbdc0003eed80#64 ++ 0x5ffff0000ffff03f#64 ++ 0x3d7fffc0003fffc0#64 : BitVec 256),
   (0xeff7efdb60000000#64 ++ 0x1fbfdfbf6d800000#64 ++ 0x6ffffffff000003f#64 ++ 0xc1bfffffffc00000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [12, 8]⟩, ⟨.and, [13, 3]⟩, ⟨.or, [11, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0039b0edb0ddbe11 0x0000e6c3b6c376f8 0xf1fff1fff1fffe3f 0xefc7ffc7ffc7fff8

def z1 : W := mkw 0x06845616d62f86c8 0x401a11585b58be1b 0xfe847e1ffe3f8fd5 0x7bfa11f87ff8fe3f

def z2 : W := mkw 0x3dd80dbc0df40d83 0x24f76036f037d036 0xfff80ffc0ffc0ff8 0xb3ffe03ff03ff03f

def z3 : W := mkw 0x7b068b638b42db44 0x09ec1a2d8e2d0b6d 0xff078fe38fc3ffe6 0xfffc1e3f8e3f0fff

def z4 : W := mkw 0xc22f7000029b6000 0xc308bdc0000a6d80 0x51fff00001fff03f 0x2d47ffc00007ffc0

def z5 : W := mkw 0xeff7efdb60000000 0x1fbfdfbf6d800000 0x6ffffffff000003f 0xc1bfffffffc00000

def z6 : W := mkw 0x0029300000992000 0x0000a4c000026480 0x51fff00001fff03f 0x2d47ffc00007ffc0

def z7 : W := mkw 0x0031a0c920000000 0x0000c68324800000 0x61fff1fff000003f 0xc187ffc7ffc00000

def z8 : W := mkw 0xdfef70000fbb6000 0xe37fbdc0003eed80 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z9 : W := mkw 0x100800240df40d83 0x204020009037d036 0x900000000ffc0fc0 0x32400000003ff03f

def z10 : W := mkw 0xffffefff6df40d83 0x3fffffbffdb7d036 0xfffffffffffc0fff 0xf3fffffffffff03f

def z11 : W := mkw 0x24d80dbc04f40d83 0x24936036f013d036 0xa0f80ffc003c0fd8 0x8283e03ff000f03f

def z12 : W := mkw 0x100000208b42db44 0x00400000822d0b6d 0x900000000fc3ffc0 0x3e400000003f0fff

def z13 : W := mkw 0x84f1649860000000 0x1613c59261800000 0x00f8701c70000019 0x0003e1c071c00000

def z14 : W := mkw 0x0684461240000000 0x001a111849000000 0x6e847e1ff0000015 0x41ba11f87fc00000

def z15 : W := mkw 0x001080edb0449e11 0x00004203b6c11278 0xa00001fff0000e00 0xc2800007ffc00038

def z16 : W := mkw 0xffff7dbc0fff6d83 0xe7fffdf6f03ffdb6 0xfffffffc0fffffff 0xbffffffff03fffff

def z17 : W := mkw 0x3fdc4fbe4df40d83 0x24ff713ef937d036 0xfffc7ffffffc0ffd 0xf3fff1fffffff03f

def z18 : W := mkw 0xefd64f9a40000000 0x1fbf593e69000000 0x6ff80ffc00000038 0x81bfe03ff0000000

def z19 : W := mkw 0x1dc800000db00000 0x207720000036c000 0x5ff800000ffc0038 0x317fe000003ff000

def z20 : W := mkw 0x06b5f6dff62f86c8 0x401ad7db7fd8be1b 0xfffffffffe3f8fff 0xfbfffffffff8fe3f

def z21 : W := mkw 0x04d8049c04b40483 0x241360127012d012 0x00f8001c003c0018 0x0003e0007000f000

def z22 : W := mkw 0x84e9700004b92000 0xe213a5c00012e480 0x00f87000003c0019 0x0003e1c00000f000

def z23 : W := mkw 0x20108dfdb0449f93 0x04804237f6c1127e 0xa0000ffff0000fc0 0xc280003fffc0003f

def z24 : W := mkw 0xffef7d100fbb6182 0xe7ffbdf4403eed86 0x5ffffe000ffff1ff 0x3d7ffff8003fffc7

def z25 : W := mkw 0x3dd88dfd8df49f83 0x24f76237f637d27e 0xffff8fff8ffffffe 0xfffffe3ffe3fffff

def z26 : W := mkw 0x793ba9e929d07915 0x09e4eea7a4a741e4 0x017b81e001c0702a 0x8405ee07800701c0

def z27 : W := mkw 0x7b3fbbefbbdfff55 0x09ecfeefbeef7ffd 0xffffffffffffffff 0xffffffffffffffff

def z28 : W := mkw 0x0039308c309d2411 0x0000e4c230c27490 0x00f8701c703c0019 0x0003e1c071c0f000

def z29 : W := mkw 0x7b060b020b024144 0x09ec182c082c0905 0x0e000e000e0001c0 0x1038003800380007

def z30 : W := mkw 0xefffefff60d40c01 0x1fbfffbffd835030 0xfffffffff1fc0e3f 0xe3ffffffffc7f038

def z31 : W := mkw 0x5b2f30000b9b6000 0x016cbcc0002e6d80 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z32 : W := mkw 0x3df93dbc3dfd2d93 0x24f7e4f6f0f7f4b6 0xfff87ffc7ffc0ff9 0xb3ffe1fff1fff03f

def z33 : W := mkw 0x7902896109405904 0x09e40a2584250164 0x010381e001c07022 0x84040e07800701c0

def z34 : W := mkw 0x3dd00d980d200182 0x24f7403660348006 0x6ff80ffc0e0001f8 0x91bfe03ff0380007

def z35 : W := mkw 0xffffffdb6fbb6000 0xffffffff6dbeed80 0x7ffffffffffff03f 0xfdffffffffffffc0

def z36 : W := mkw 0x00001004900d8600 0x0000004012403618 0xf084701ff03f8e15 0x6bc211c07fc0fe38

def z37 : W := mkw 0xefffeffb60d03811 0x1fbfffbfed8340e0 0x6ffffffff1c0703f 0xc5bfffffffc701c0

def z38 : W := mkw 0x1dd800ac0df40c01 0x20776002b037d030 0xfff801fc0ffc0e38 0xb3ffe007f03ff038

def z39 : W := mkw 0x5b0600000b024000 0x016c1800002c0900 0x5f0780000fc3f026 0x3d7c1e00003f0fc0

def z40 : W := mkw 0x6b068b4300000000 0x09ac1a2d0c000000 0x6f078fe380000026 0xc1bc1e3f8e000000

def z41 : W := mkw 0xc023a04120000000 0x1b008e8104800000 0x0003800000000002 0x00000e0000000000

def z42 : W := mkw 0x00001004962f86c8 0x400000401258be1b 0x900000000e3f8fc0 0x3a4000000038fe3f

def z43 : W := mkw 0x2dd00d9800000000 0x04b7403660000000 0x6ff80ffc00000038 0x81bfe03ff0000000

def z44 : W := mkw 0x0008102496ffbed9 0x40002040925bfefb 0x900000000fffffc0 0x3e400000003fffff

def z45 : W := mkw 0x3979a9e929d03913 0x24e5e6a7a4a740e4 0x017b81e001c0702a 0x8405ee07800701c0

def z46 : W := mkw 0x3df9bdfdbdfdbf93 0x24f7e6f7f6f7f6fe 0xffffffffffffffff 0xffffffffffffffff

def z47 : W := mkw 0x3dc80d100db00182 0x24f720344036c006 0x5ff80e000ffc01f8 0x317fe038003ff007

def z48 : W := mkw 0x0008102490ddbe11 0x00002040924376f8 0x9000000001fffe00 0x2e4000000007fff8

def z49 : W := mkw 0x02045202d20b8248 0x400811480b482e09 0x00047003f0038005 0x480011c00fc00e00

def z50 : W := mkw 0x20008b6380409b44 0x0880022d8e01026d 0xa0000fe380000fc0 0xc280003f8e00003f

def z51 : W := mkw 0x06b5e6db60000000 0x001ad79b6d800000 0x6ffffffff000003f 0xc1bfffffffc00000

def z52 : W := mkw 0xe973a9c920000000 0x1fa5cea724800000 0x61fff1fff000003f 0xc187ffc7ffc00000

def z53 : W := mkw 0x0010008800000000 0x0000400220000000 0x61f801fc00000038 0x8187e007f0000000

def z54 : W := mkw 0x20000d1000000182 0x0480003440000006 0x00000e00000001c0 0x0000003800000007

def z55 : W := mkw 0x0008100000992000 0x0000204000026480 0x1000000001fff000 0x2c4000000007ffc0

def z56 : W := mkw 0x3900092009400900 0x00e4002480250024 0xff000fe00fc00fe0 0xb3fc003f803f003f

def z57 : W := mkw 0x7fde8fff8ff6dfc7 0x2dff7a3ffe3fdb7f 0xffff8fff8ffffffe 0xfffffe3ffe3fffff

def z58 : W := mkw 0xc227f243820bf244 0xcb089fc90e082fc9 0x0007f0038003f007 0x4c001fc00e000fc0

def z59 : W := mkw 0xffeffb638ffbfb44 0xebffbfed8e3fefed 0xffffffe38fffffff 0xffffffff8e3fffff

def z60 : W := mkw 0x2684df77d66f9fcc 0x489a137ddf59be7f 0xfe847ffffe3f8fd5 0xfbfa11fffff8fe3f

def z61 : W := mkw 0x0021b041b009b210 0x000086c106c026c8 0x0007f003f003f007 0x4c001fc00fc00fc0

def z62 : W := mkw 0x0000002080409a00 0x0000000082010268 0x9000000001c3fe00 0x2e40000000070ff8

def z63 : W := mkw 0xdfef74140fbf6480 0xe37fbdd0503efd92 0xfffffe1c0fffffff 0x3ffffff8703fffff

def z64 : W := mkw 0x04805414542d0488 0x401201505150b412 0x0080701c703c0011 0x000201c071c0f000

def z65 : W := mkw 0x2df9bdfdb0ddbe11 0x04b7e6f7f6c376f8 0xfffffffff1fffe3f 0xefffffffffc7fff8

def z66 : W := mkw 0xbdf96dbc6df40d83 0x36f7e5b6f1b7d036 0xfff87ffc7ffc0ff9 0xb3ffe1fff1fff03f

def z67 : W := mkw 0xcfe7600000000000 0x033f9d8000000000 0x4ffff0000000003f 0x013fffc000000000

def z68 : W := mkw 0x395809a809d00903 0x24e56026a0274024 0x017801e001c00028 0x8005e00780070000

def z69 : W := mkw 0x06845000062b0000 0x401a11400018ac00 0x5e8470000e3f8015 0x397a11c00038fe00

def z70 : W := mkw 0xd96b200009906000 0xa365ac8000264180 0x017b800001c0702a 0x0405ee00000701c0

def z71 : W := mkw 0x84f9749c04bd2483 0xe613e5d27012f492 0x00f8701c003c0019 0x0003e1c07000f000

def z72 : W := mkw 0x3dc809200df00900 0x20f720248037c024 0xfff80fe00ffc0ff8 0xb3ffe03f803ff03f

def z73 : W := mkw 0x20108fdb60000000 0x1c80423f6d800000 0x20000ffff0000000 0xc080003fffc00000

def z74 : W := mkw 0xdfc640000f224000 0xe37f1900003c8900 0x0e0000000e000000 0x1038000000380000

def z75 : W := mkw 0x0000041400040480 0x0000001050001012 0xa0000e1c00000fc0 0x028000387000003f

def z76 : W := mkw 0xfff7ffffff6fdfcc 0x5fffdffffffdbf7f 0xffffffffffffffff 0xffffffffffffffff

def z77 : W := mkw 0x3dd81dbc9fff8fcb 0x64f76076f27ffe3f 0xfff80ffc0fff8ff8 0xbbffe03ff03ffe3f

def z78 : W := mkw 0x02045206d62f86c8 0x400811481b58be1b 0x90047003fe3f8fc5 0x7a4011c00ff8fe3f

def z79 : W := mkw 0xffc64b020f224144 0xebff192c083c8905 0x0e000e000e0001c0 0x1038003800380007

def z80 : W := mkw 0x06844612462200c8 0x401a111849188803 0x0e000e000e0001c0 0x1038003800380007

def z81 : W := mkw 0x06bdf6fff6ffbed9 0x401af7dbffdbfefb 0xffffffffffffffff 0xffffffffffffffff

def z82 : W := mkw 0x049804bc04f40c81 0x00126012f013d032 0xfff80ffc0ffc0ff8 0xb3ffe03ff03ff03f

def z83 : W := mkw 0xffffefdb69906000 0xbfffffbf6da64180 0x6ffffffff1c0703f 0xc5bfffffffc701c0

def z84 : W := mkw 0x1900000009000000 0x0064000000240000 0x5f0000000fc00020 0x317c0000003f0000

def z85 : W := mkw 0x1de930000db92000 0x2077a4c00036e480 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z86 : W := mkw 0x0204020282028240 0x000810080a080a09 0xfe040e038e038fc4 0x7bf810380e380e3f

def z87 : W := mkw 0x0480041404240480 0x0012001050109012 0xfe800e1c0e3c0fd0 0x33fa00387038f03f

def z88 : W := mkw 0xe973a9c920000000 0x1fa5cea724800000 0x017b81e00000002a 0x8005ee0780000000

def z89 : W := mkw 0x00000616d00486c8 0x000000185b40121b 0xa0000e1ff0000fc0 0x428000387fc0003f

def z90 : W := mkw 0xc227f243f20b8248 0x5b089fc90fc82e09 0x0007f003f0038007 0x48001fc00fc00e00

def z91 : W := mkw 0x0000002400440d83 0x0000000090011036 0x8000000000000fc0 0x020000000000003f

def z92 : W := mkw 0x001810ac90ddbe11 0x00006042b24376f8 0xf1f801fc01fffe38 0xafc7e007f007fff8

def z93 : W := mkw 0xdffff0e92ffb7811 0xe37fffc3a4bfede0 0x5ffff1e00ffff03f 0xbd7fffc7803fffc0

def z94 : W := mkw 0x000010009009b210 0x00000040024026c8 0x000000000003f000 0x0c00000000000fc0

def z95 : W := mkw 0x3900090009000100 0x00e4002400240004 0x0e000e000e0001c0 0x1038003800380007

def z96 : W := mkw 0x4206d243d20bd24c 0x49081b490f482f49 0x0007f003f003f007 0x4c001fc00fc00fc0

def z97 : W := mkw 0xffefff77dfffffcc 0xebffbffddf7fffff 0xffffffffffffffff 0xffffffffffffffff

def z98 : W := mkw 0xffef79200ffb6900 0xe3ffbde4803feda4 0xffffffe00fffffff 0xbfffffff803fffff

def z99 : W := mkw 0x001080e920401811 0x00004203a4810060 0x000001e000000000 0x8000000780000000

def z100 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z101 : W := mkw 0xeff7efdbe202d244 0x1fbfdfbf6f880b49 0x6ffffffff003f03f 0xcdbfffffffc00fc0

def z102 : W := mkw 0xeffffffff0ddbe11 0x1fbfffffffc376f8 0xfffffffff1fffe3f 0xefffffffffc7fff8

def z103 : W := mkw 0xcfef700004b92000 0xe33fbdc00012e480 0x4ffff000003c003f 0x013fffc00000f000

def z104 : W := mkw 0x0039a0e920d03811 0x0000e683a48340e0 0x017b81e001c0702a 0x8405ee07800701c0

def z105 : W := mkw 0xdffff0edbffffe11 0xe37fffc3b6fffff8 0xfffff1fffffffe3f 0xffffffc7fffffff8

def z106 : W := mkw 0x20108ffff0449e11 0x1c80423fffc11278 0xa0000ffff0000e00 0xc280003fffc00038

def z107 : W := mkw 0xc6a7f657f62f86c8 0x5b1a9fd95fd8be1b 0xfe87fe1ffe3f8fd7 0x7bfa1ff87ff8fe3f

def z108 : W := mkw 0x100810000fbb6000 0xe0402040003eed80 0x100000000ffff000 0x3c400000003fffc0

def z109 : W := mkw 0xffef7b020fbb6144 0xebffbdec083eed85 0x5ffffe000ffff1ff 0x3d7ffff8003fffc7

def z110 : W := mkw 0xdfe760000f224000 0xe37f9d80003c8900 0x4ffff0000e00003f 0x113fffc000380000

def z111 : W := mkw 0xfff7effbeb42db44 0x1fffdfbfefad0b6d 0xffffffffffc3ffff 0xffffffffffff0fff

def z112 : W := mkw 0x2dd00d9c04240480 0x04b7403670109012 0xfff80ffc0e3c0ff8 0xb3ffe03ff038f03f

def z113 : W := mkw 0xeff7ffdff62f86c8 0x5fbfdfff7fd8be1b 0xfffffffffe3f8fff 0xfbfffffffff8fe3f

def z114 : W := mkw 0xefe7eb4300000000 0x0bbf9fad0c000000 0x6fffffe38000003f 0xc1bfffff8e000000

def z115 : W := mkw 0x00009065904d9e00 0x0000024196413678 0xf187f1fff1fffe37 0xefc61fc7ffc7fff8

def z116 : W := mkw 0x06844616d00486c8 0x001a11185b40121b 0xee847e1ff0000fd5 0x43ba11f87fc0003f

def z117 : W := mkw 0x7b27bb63bb4bfb54 0x09ec9eed8eed2fed 0xff07ffe3ffc3ffe7 0xfffc1fff8fff0fff

def z118 : W := mkw 0x100810249bdfff55 0x00402040926f7ffd 0x900000000fffffc0 0x3e400000003fffff

def z119 : W := mkw 0x0000806180409a00 0x0000020186010268 0xf10781e381c3fe26 0xefc41e078e070ff8

def z120 : W := mkw 0x84e9700004b92000 0xe213a5c00012e480 0x51fff00001fff03f 0x2d47ffc00007ffc0

def z121 : W := mkw 0x00081004109d2411 0x0000204010427490 0x00000000003c0000 0x000000000000f000

def z122 : W := mkw 0x0039b0ed30dd3c11 0x0000e6c3b4c374f0 0x01fbf1fc71fc703b 0x8407efc7f1c7f1c0

def z123 : W := mkw 0xeff7efdb662200c8 0x5fbfdfbf6d988803 0x6ffffffffe0001ff 0xd1bffffffff80007

def z124 : W := mkw 0x0000100000090000 0x0000004000002400 0x50847000003f8015 0x294211c00000fe00

def z125 : W := mkw 0xfff7efdb6f224000 0xffffdfbf6dbc8900 0x6ffffffffe00003f 0xd1bffffffff80000

def z126 : W := mkw 0x100000000f224000 0xe0400000003c8900 0x000000000e000000 0x1000000000380000

def z127 : W := mkw 0x06845414062f0480 0x401a11505018bc12 0xfe847e1c0e3f8fd5 0x3bfa11f87038fe3f

def z128 : W := mkw 0xfffffdfdbfffff93 0xe7fffff7f6fffffe 0xffffffffffffffff 0xffffffffffffffff

def z129 : W := mkw 0x79028b638940db44 0x09e40a2d8e25036d 0xa1038fe381c07fe2 0xc6840e3f8e0701ff

def z130 : W := mkw 0xefc64f1240000000 0x1fbf193c49000000 0x0e000e0000000000 0x0038003800000000

def z131 : W := mkw 0xdfc650000f2b4000 0xe37f1940003cad00 0x5e8470000e3f8015 0x397a11c00038fe00

def z132 : W := mkw 0xdfef70249ffffe11 0xe37fbdc0927ffff8 0xdffff0000ffffe3f 0x3f7fffc0003ffff8

def z133 : W := mkw 0xeff7efdf64240480 0x1fbfdfbf7d909012 0xfffffffffe3c0fff 0xf3fffffffff8f03f

def z134 : W := mkw 0x06844612c2028240 0x001a11184b080a09 0xfe847e1ffe038fd5 0x7bfa11f87ff80e3f

def z135 : W := mkw 0x2dd00dbc00440d83 0x04b74036f0011036 0xeff80ffc00000ff8 0x83bfe03ff000003f

def z136 : W := mkw 0x0029b041b099b210 0x0000a6c106c266c8 0x51fff003f1fff03f 0x6d47ffc00fc7ffc0

def z137 : W := mkw 0x0204826382429a40 0x000812098e090a69 0xff078fe38fc3ffe6 0xfffc1e3f8e3f0fff

def z138 : W := mkw 0x04805414d42d8688 0x401201505350b61a 0xf084701ff03f8e15 0x6bc211c07fc0fe38

def z139 : W := mkw 0xdb6f70000b9b6000 0xe36dbdc0002e6d80 0x017ff00001c3f02f 0x0c05ffc000070fc0

def z140 : W := mkw 0x100010249f6fdfcc 0x40400040927dbf7f 0x900000000fffffc0 0x3e400000003fffff

def z141 : W := mkw 0x0039308c309d2411 0x0000e4c230c27490 0x51fff01c71fff03f 0x2d47ffc071c7ffc0

def z142 : W := mkw 0x001800ac00d40c01 0x00006002b0035030 0xf1f801fc01fc0e38 0xa3c7e007f007f038

def z143 : W := mkw 0x7b068b6309400900 0x09ec1a2d8c250024 0xff078fe38fc00fe6 0xf3fc1e3f8e3f003f

def z144 : W := mkw 0x3fdc4fbe4ff60dcb 0x64ff713ef93fd837 0xfff80ffc0ffc0ff8 0xb3ffe03ff03ff03f

def z145 : W := mkw 0xc963200000000000 0x03258c8000000000 0x017b80000000002a 0x0005ee0000000000

def z146 : W := mkw 0x9de970000db92000 0xe277a5c00036e480 0x5ff870000ffc0039 0x317fe1c0003ff000

def z147 : W := mkw 0xdfef60000db00000 0x237fbd800036c000 0x5ffff0000ffc003f 0x317fffc0003ff000

def z148 : W := mkw 0x420682638242da44 0x09081a098e090b69 0xf10781e381c3fe26 0xefc41e078e070ff8

def z149 : W := mkw 0x7b5e8beb8bd2db47 0x2ded7a2fae2f4b6d 0xff7f8fe38fc3ffee 0xfffdfe3f8e3f0fff

def z150 : W := mkw 0x5b0602028b02c240 0x016c18080a2c0b09 0xff078e038fc3ffe6 0x7ffc1e380e3f0fff

def z151 : W := mkw 0x8021700000092000 0xc20085c000002480 0x0000700000000001 0x000001c000000000

def z152 : W := mkw 0x4206824300000000 0x09081a090c000000 0x0007800380000006 0x40001e000e000000

def z153 : W := mkw 0xc227600000000000 0x03089d8000000000 0x0007f00000000007 0x00001fc000000000

def z154 : W := mkw 0x0031208820000000 0x0000c48220800000 0x00f8701c70000019 0x0003e1c071c00000

def z155 : W := mkw 0xedf3add920000000 0x1fb7ceb764800000 0x6ffb8ffc0000003a 0x81bfee3ff0000000

def z156 : W := mkw 0x420682438202d244 0x09081a090e080b49 0x000780038003f006 0x4c001e000e000fc0

def z157 : W := mkw 0xc2277000020b6000 0xc3089dc000082d80 0x0007f0000003f007 0x0c001fc000000fc0

def z158 : W := mkw 0x0031a0e9a0409a00 0x0000c683a6810268 0xf1fff1fff1c3fe3f 0xefc7ffc7ffc70ff8

def z159 : W := mkw 0x3dc00d100d200182 0x24f7003440348006 0x0e000e000e0001c0 0x1038003800380007

def z160 : W := mkw 0xc237e2cb60000000 0x1b08df8b2d800000 0x61fff1fff000003f 0xc187ffc7ffc00000

def z161 : W := mkw 0x2000092000400900 0x0080002480010024 0xa0000fe000000fc0 0x8280003f8000003f

def z162 : W := mkw 0x168c5616dfbfe6c8 0xe05a31585b7eff9b 0xfe847e1fffffffd5 0x7ffa11f87fffffff

def z163 : W := mkw 0x0000804180009200 0x0000020106000248 0x000780038003f006 0x4c001e000e000fc0

def z164 : W := mkw 0x6b37abcb20000000 0x09acdeaf2c800000 0x6ffffffff000003f 0xc1bfffffffc00000

def z165 : W := mkw 0x5b0680618b42da00 0x016c1a01862d0b68 0xff0781e38fc3fe26 0xfffc1e078e3f0ff8

def z166 : W := mkw 0xffff79a80ffb6903 0xe7fffde6a03feda4 0x5ffff1e00ffff03f 0xbd7fffc7803fffc0

def z167 : W := mkw 0x3dd80db809d00903 0x24f76036e0274024 0x6ff80ffc01c00038 0x81bfe03ff0070000

def z168 : W := mkw 0x20100dbc00440d83 0x04804036f0011036 0xa0000ffc00000fc0 0x8280003ff000003f

def z169 : W := mkw 0x14d804bc0df40d83 0x24536012f037d036 0x90f8001c0ffc0fd8 0x3243e000703ff03f

def z170 : W := mkw 0x023df2eff2dfbe59 0x4008f7cbbfcb7ef9 0xf1fff1fff1fffe3f 0xefc7ffc7ffc7fff8

def z171 : W := mkw 0x20008f77d0449fcc 0x0880023ddf41127f 0xa0000ffff0000fc0 0xc280003fffc0003f

def z172 : W := mkw 0xfdfb2dbc0df46d83 0xa7f7ecb6f037d1b6 0xfffb8ffc0ffc7ffa 0xb7ffee3ff03ff1ff

def z173 : W := mkw 0x0031a0c920000000 0x0000c68324800000 0x017b81e00000002a 0x8005ee0780000000

def z174 : W := mkw 0x3fc45f16df2f87ca 0x64ff117c5b7cbe1f 0xfe847e1ffe3f8fd5 0x7bfa11f87ff8fe3f

def z175 : W := mkw 0x06844612462200c8 0x401a111849188803 0x6e847e1ffe0001d5 0x51ba11f87ff80007

def z176 : W := mkw 0x7f86df77df6fdfcc 0x49fe1b7ddf7dbf7f 0xff87fffffffffff7 0xfffe1fffffffffff

def z177 : W := mkw 0x790289618b42db44 0x09e40a25862d0b6d 0x910381e00fc3ffe2 0xbe440e07803f0fff

def z178 : W := mkw 0x003930acb0ddbe11 0x0000e4c2b2c376f8 0x90f8701c71fffe19 0x2e43e1c071c7fff8

def z179 : W := mkw 0x3dd80dbc8ff6dfc7 0x24f76036f23fdb7f 0xfff80ffc0ffffff8 0xbfffe03ff03fffff

def z180 : W := mkw 0xe942090000000000 0x1fa5082400000000 0x0000000000000000 0x0000000000000000

def z181 : W := mkw 0xfffffbefbfffff55 0xebffffefbefffffd 0xffffffffffffffff 0xffffffffffffffff

def z182 : W := mkw 0x0021200000000000 0x0000848000000000 0x41fff0000000003f 0x0107ffc000000000

def z183 : W := mkw 0xdfef74145fbf6488 0xe37fbdd0517efd92 0x5ffff01c7ffff03f 0x3d7fffc071ffffc0

def z184 : W := mkw 0x2039bbefb0ddbf55 0x0880e6efbec376fd 0xf1fffffff1ffffff 0xefc7ffffffc7ffff

def z185 : W := mkw 0x00001004900d8600 0x0000004012403618 0x90000000003f8e00 0x2a4000000000fe38

def z186 : W := mkw 0x0480441044200088 0x4012011041108002 0x0000000000000000 0x0000000000000000

def z187 : W := mkw 0xdfef70000fbb6000 0xe37fbdc0003eed80 0x0ef870000e3c0019 0x103be1c00038f000

def z188 : W := mkw 0x1fcc5616dfbf86c8 0x607f31585b7efe1b 0xfffc7e1fffff8ffd 0x7bfff1f87ffffe3f

def z189 : W := mkw 0x02041206962f86c8 0x400810481a58be1b 0xfe040e038e3f8fc4 0x7bf810380e38fe3f

def z190 : W := mkw 0x06ad700006bb2000 0x401ab5c0001aec80 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z191 : W := mkw 0x0000061240000000 0x0000001849000000 0x20000e1ff0000000 0x408000387fc00000

def z192 : W := mkw 0xefe7ef5360000000 0x1fbf9fbd4d800000 0x0e07fe03f0000007 0x40381ff80fc00000

def z193 : W := mkw 0x00008041b0009210 0x0000020106c00248 0x00000003f0000000 0x400000000fc00000

def z194 : W := mkw 0x1dc000000d200000 0x2077000000348000 0x0e0000000e000000 0x1038000000380000

def z195 : W := mkw 0x0039b0edb0ddbe11 0x0000e6c3b6c376f8 0x917b81e001fffe2a 0xae45ee078007fff8

def z196 : W := mkw 0x0010049c00040483 0x0400401270001012 0x0000001c00000000 0x0000000070000000

def z197 : W := mkw 0xd22f70000fbb6000 0xe348bdc0003eed80 0x1007f0000ffff007 0x3c401fc0003fffc0

def z198 : W := mkw 0xd96b300009996000 0xa365acc000266580 0x51fff00001fff03f 0x2d47ffc00007ffc0

def z199 : W := mkw 0x0010008c30040411 0x0000400230c01010 0x0000001c70000000 0x0000000071c00000

def z200 : W := mkw 0xfdfbadfd2df40d83 0x3ff7eeb7f4b7d036 0xfffb8ffc0ffc0ffa 0xb3ffee3ff03ff03f

def z201 : W := mkw 0x06845612d20b8248 0x401a11584b482e09 0x6e847e1ff0038015 0x49ba11f87fc00e00

def z202 : W := mkw 0xdfef70240fff6d83 0xe37fbdc0903ffdb6 0xdffff0000fffffff 0x3f7fffc0003fffff

def z203 : W := mkw 0x39100dbc09440d83 0x04e44036f0251036 0xff000ffc0fc00fe0 0xb3fc003ff03f003f

def z204 : W := mkw 0x6b3fbbefb0ddbe11 0x09acfeefbec376f8 0xfffffffff1fffe3f 0xefffffffffc7fff8

def z205 : W := mkw 0x06844616462604c8 0x401a111859189813 0xfe800e1c0e3c0fd0 0x33fa00387038f03f

def z206 : W := mkw 0x001080c920000000 0x0000420324800000 0x200001fff0000000 0xc0800007ffc00000

def z207 : W := mkw 0xffc64f124f224000 0xffff193c493c8900 0x0e000e000e000000 0x1038003800380000

def z208 : W := mkw 0x0031a0edb0449e11 0x0000c683b6c11278 0xe1fff1fff0000e3f 0xc387ffc7ffc00038

def z209 : W := mkw 0xffde4fbe4df40d83 0x3fff793ef937d036 0xfff80ffc0ffc0ff8 0xb3ffe03ff03ff03f

def z210 : W := mkw 0x6f86cf5340000000 0x09be1b3d4d000000 0x6f87fffff0000037 0xc1be1fffffc00000

def z211 : W := mkw 0x5fce00000fb24000 0x217f3800003ec900 0x5fff80000ffff03e 0x3d7ffe00003fffc0

def z212 : W := mkw 0x20108fff80449fc7 0x0c80423ffe01127f 0xa0000fff80000fc0 0xc280003ffe00003f

def z213 : W := mkw 0x04f9349c34bd2493 0x2413e4d270d2f492 0x00f8701c703c0019 0x0003e1c071c0f000

def z214 : W := mkw 0x3dd85dbc5dfd0d8b 0x64f76176f177f436 0xfff87ffc7ffc0ff9 0xb3ffe1fff1fff03f

def z215 : W := mkw 0x00001000062b0000 0x400000400018ac00 0x100000000e3f8000 0x384000000038fe00

def z216 : W := mkw 0xdfff74986fbb6000 0xf77ffdd261beed80 0x5ffff01c7ffff03f 0x3d7fffc071ffffc0

def z217 : W := mkw 0x7b0609200b424900 0x01ec1824802d0924 0xff078fe00fc3ffe6 0xbffc1e3f803f0fff

def z218 : W := mkw 0x04b9749c74bd2499 0x4012e5d271d2f492 0x00f8701c703c0019 0x0003e1c071c0f000

def z219 : W := mkw 0x0480041004200080 0x0012001040108002 0x0e000e000e0001c0 0x1038003800380007

def z220 : W := mkw 0x7f865f16df2fc7cc 0x49fe197c5b7cbf1f 0xfe847e1ffe3f8fd5 0x7bfa11f87ff8fe3f

def z221 : W := mkw 0xe973afdb60000000 0x1fa5cebf6d800000 0x217b8ffff000002a 0xc085ee3fffc00000

def z222 : W := mkw 0x3dd81dbc9dfd8f83 0x24f76076f277f63e 0xfffc7fffffff8ffd 0xfbfff1fffffffe3f

def z223 : W := mkw 0x4227b243b20bf254 0x09089ec90ec82fc9 0x0007f003f003f007 0x4c001fc00fc00fc0

def z224 : W := mkw 0x20008b6380409b44 0x0880022d8e01026d 0xf1078fe381c3ffe6 0xefc41e3f8e070fff

def z225 : W := mkw 0xeff7ffdbf20b8248 0x5fbfdfff6fc82e09 0x6ffffffff003803f 0xc9bfffffffc00e00

def z226 : W := mkw 0xfff7effb69400900 0x1fffdfbfeda50024 0xffffffffffc00fff 0xf3ffffffffff003f

def z227 : W := mkw 0x001890edb0ddbe11 0x00006243b6c376f8 0xb00001fff1fffe00 0xeec00007ffc7fff8

def z228 : W := mkw 0x0000100090098200 0x0000004002402608 0x00047003f0038005 0x480011c00fc00e00

def z229 : W := mkw 0x0000804100000000 0x0000020104000000 0x610781e380000026 0xc1841e078e000000

def z230 : W := mkw 0x04c8000004b00000 0x201320000012c000 0x00f80000003c0018 0x0003e0000000f000

def z231 : W := mkw 0xeff7ffdb620b6000 0xdfbfdfff6d882d80 0x6ffffffff003f03f 0xcdbfffffffc00fc0

def z232 : W := mkw 0xefffffdb64b92000 0xffbfffff6d92e480 0x6ffffffff03c003f 0xc1bfffffffc0f000

def z233 : W := mkw 0x7b069b679b4fdf44 0x09ec1a6d9e6d3f7d 0xff87fffffffffff7 0xfffe1fffffffffff

def z234 : W := mkw 0x001086fff0449ed9 0x0000421bffc1127b 0xa0000ffff0000fc0 0xc280003fffc0003f

def z235 : W := mkw 0x4686d657d62fd6cc 0x491a1b595f58bf5b 0xfe87fe1ffe3fffd7 0x7ffa1ff87ff8ffff

def z236 : W := mkw 0x7fde0dbc0ff64d83 0x25ff7836f03fd936 0xffff8ffc0ffffffe 0xbffffe3ff03fffff

def z237 : W := mkw 0x6b068b6380409b44 0x09ac1a2d8e01026d 0xef078fe380000fe6 0xc3bc1e3f8e00003f

def z238 : W := mkw 0xeff7ffdff00d8600 0x1fbfdfff7fc03618 0xfffffffff03f8e3f 0xebffffffffc0fe38

def z239 : W := mkw 0x00001004962f86c8 0x400000401258be1b 0xf084701ffe3f8fd5 0x7bc211c07ff8fe3f

def z240 : W := mkw 0x0039b0e9b0d9ba11 0x0000e6c3a6c366e8 0x017ff1e3f1c3f02f 0xcc05ffc78fc70fc0

def z241 : W := mkw 0x84f1749c742d0488 0x5613c5d271d0b412 0x00f8701c703c0019 0x0003e1c071c0f000

def z242 : W := mkw 0xf97b29a809d06903 0xa7e5eca6a02741a4 0x017b81e001c0702a 0x8405ee07800701c0

def z243 : W := mkw 0x16845636df6fdfcc 0x405a1158db7dbf7f 0xfe847e1fffffffd5 0x7ffa11f87fffffff

def z244 : W := mkw 0xeff7ffdbf009b210 0x1fbfdfff6fc026c8 0x6ffffffff003f03f 0xcdbfffffffc00fc0

def z245 : W := mkw 0x100000000b024144 0x00400000002c0905 0x000000000e0001c0 0x1000000000380007

def z246 : W := mkw 0x3df9adfd2df40d83 0x24f7e6b7f4b7d036 0xfffffffffffc0fff 0xf3fffffffffff03f

def z247 : W := mkw 0xffef7f124fbb6000 0xffffbdfc493eed80 0x5ffffe000ffff03f 0x3d7ffff8003fffc0

def z248 : W := mkw 0x04805616d42d86c8 0x401201585b50b61b 0xa0807e1ff03c0fd1 0x428201f87fc0f03f

def z249 : W := mkw 0x0008002000d03811 0x00002000800340e0 0x0000000001c07000 0x04000000000701c0

def z250 : W := mkw 0x0000002000400800 0x0000000080010020 0xf10001e001c00e20 0xa3c4000780070038

def z251 : W := mkw 0x1008000009906000 0xa040200000264180 0x0000000001c07000 0x04000000000701c0

def z252 : W := mkw 0xfb27eb63eb42db44 0x1bec9fad8fad0b6d 0xff07ffe3ffc3ffe7 0xfffc1fff8fff0fff

def z253 : W := mkw 0x100810249dfdbf93 0x204020409277f6fe 0x900000000fffffc0 0x3e400000003fffff

def z254 : W := mkw 0x3df93dbc0dfd2d83 0x24f7e4f6f037f4b6 0xfffffffc0fffffff 0xbffffffff03fffff

def z255 : W := mkw 0x100810249ffffe11 0xe0402040927ffff8 0x900000000ffffe00 0x3e400000003ffff8

def z256 : W := mkw 0xfff7efdb6b024000 0x1fffdfbf6dac0900 0x7fffffffffc3f03f 0xfdffffffffff0fc0

def z257 : W := mkw 0x100810249fff8fcb 0x60402040927ffe3f 0x900000000fff8fc0 0x3a400000003ffe3f

def z258 : W := mkw 0x0039308cb09da611 0x0000e4c232c27698 0xf0fc701ff03f8e1d 0x6bc3f1c07fc0fe38

def z259 : W := mkw 0x2fd45f9ed62f86c8 0x44bf517e7b58be1b 0xfffc7ffffe3f8ffd 0xfbfff1fffff8fe3f

def z260 : W := mkw 0x100800248ff6dfc7 0x20402000923fdb7f 0x900000000fffffc0 0x3e400000003fffff

def z261 : W := mkw 0x84e1600000000000 0x0213858000000000 0x00f8700000000019 0x0003e1c000000000

def z262 : W := mkw 0x20108fff60440d83 0x1c80423ffd811036 0xa0000ffff0000fc0 0xc280003fffc0003f

def z263 : W := mkw 0x0008100004b92000 0xe00020400012e480 0x00000000003c0000 0x000000000000f000

def z264 : W := mkw 0x0204420240000000 0x0008110809000000 0x00047003f0000005 0x400011c00fc00000

def z265 : W := mkw 0x3979b9edb9ddbf13 0x24e5e6e7b6e776fc 0xf1fff1fff1fffe3f 0xefc7ffc7ffc7fff8

def z266 : W := mkw 0xf97ba9e929d00903 0x3fe5eea7a4a74024 0x017b81e001c0002a 0x8005ee0780070000

def z267 : W := mkw 0x4206020202024044 0x0908180808080901 0x0000000000000000 0x0000000000000000

def z268 : W := mkw 0x0480500004290000 0x401201400010a400 0x00807000003c0011 0x000201c00000f000

def z269 : W := mkw 0x0031b0c9b009b210 0x0000c6c326c026c8 0x61fff1fff003f03f 0xcd87ffc7ffc00fc0

def z270 : W := mkw 0xfff7efdb6d200182 0x3fffdfbf6db48006 0x6ffffffffe0001ff 0xd1bffffffff80007

def z271 : W := mkw 0x1948000009900000 0x2065200000264000 0x0178000001c00028 0x0005e00000070000

def z272 : W := mkw 0x1000002009400900 0x0040000080250024 0x900000000fc00fc0 0x32400000003f003f

def z273 : W := mkw 0x04d804bc04f40c83 0x24136012f013d032 0xf1f801fc01fc0e38 0xa3c7e007f007f038

def z274 : W := mkw 0x3fdc5fbedfff8fcb 0x64ff717efb7ffe3f 0xfffc7fffffff8ffd 0xfbfff1fffffffe3f

def z275 : W := mkw 0x0000002490449e11 0x0000000092411278 0x8000000000000e00 0x0200000000000038

def z276 : W := mkw 0x5b0682438b02d244 0x096c1a090e2c0b49 0x5f0780038fc3f026 0x7d7c1e000e3f0fc0

def z277 : W := mkw 0x3dc80d340df40d83 0x24f72034d037d036 0x9e000e000ffc0fc0 0x32780038003ff03f

def z278 : W := mkw 0x04d8549c54bd048b 0x641361527152f412 0x00f8701c703c0019 0x0003e1c071c0f000

def z279 : W := mkw 0x7b068b438b02d344 0x09ec1a2d0e2c0b4d 0x0e078e038e03f1c6 0x5c381e380e380fc7

def z280 : W := mkw 0x0000806180409a00 0x0000020186010268 0xa00001e380000e00 0xc28000078e000038

def z281 : W := mkw 0x001000ac00440c01 0x00004002b0011030 0xa00001fc00000e00 0x82800007f0000038

def z282 : W := mkw 0xc23ff2eff0ddbe11 0x1b08ffcbbfc376f8 0xf1fff1fff1fffe3f 0xefc7ffc7ffc7fff8

def z283 : W := mkw 0x0225f243f20bb258 0x400897c90fc82ec9 0x0007f003f003f007 0x4c001fc00fc00fc0

def z284 : W := mkw 0xdfef7616dfbfe6c8 0xe37fbdd85b7eff9b 0xfffffe1fffffffff 0x7ffffff87fffffff

def z285 : W := mkw 0x1039b0edbdfdbf93 0x2040e6c3b6f7f6fe 0xf1fff1ffffffffff 0xffc7ffc7ffffffff

def z286 : W := mkw 0x84c0400004200000 0xe213010000108000 0x0000000000000000 0x0000000000000000

def z287 : W := mkw 0x22048b6382429b44 0x0888122d8e090a6d 0xfe040fe38e038fc4 0xfbf8103f8e380e3f

def z288 : W := mkw 0x7b068b630b425944 0x09ec1a2d8c2d0965 0x0f038fe00fc071e2 0x943c0e3f803f01c7

def z289 : W := mkw 0xefffffdf709d2411 0x1fbfffff7dc27490 0x6ffffffff03c003f 0xc1bfffffffc0f000

def z290 : W := mkw 0xffeff9610ffb7904 0xebffbfe5843fede4 0x5ffff1e00ffff03f 0xbd7fffc7803fffc0

def z291 : W := mkw 0xefe76f1240000000 0x1fbf9dbc49000000 0x4ffffe000000003f 0x013ffff800000000

def z292 : W := mkw 0x06bdf0edb6ffbe11 0x401af7c3b6dbfef8 0xfffff1fffffffe3f 0xffffffc7fffffff8

def z293 : W := mkw 0x7b0e9b638ffbfb44 0xe9ec3a6d8e3fefed 0xff078fe38fffffe6 0xfffc1e3f8e3fffff

def z294 : W := mkw 0x0694d6fff66f9ed9 0x401a535bffd9be7b 0xfe847ffffe3f8fd5 0xfbfa11fffff8fe3f

def z295 : W := mkw 0x0204020282028240 0x000810080a080a09 0x0004000380038004 0x480010000e000e00

def z296 : W := mkw 0xefffefdf64b40483 0x3fbfffbf7d92d012 0x6ffffffff03c003f 0xc1bfffffffc0f000

def z297 : W := mkw 0x0021a04120000000 0x0000868104800000 0x0007f003f0000007 0x40001fc00fc00000

def z298 : W := mkw 0x7b068b638b42db44 0x09ec1a2d8e2d0b6d 0x010781e381c3f026 0xcc041e078e070fc0

def z299 : W := mkw 0x3f845f36df6f8fc8 0x40fe117cdb7dbe3f 0xff847fffffff8ff5 0xfbfe11fffffffe3f

def z300 : W := mkw 0xeb27eb4360000000 0x1bac9fad0d800000 0x6f07ffe3f0000027 0xc1bc1fff8fc00000

def z301 : W := mkw 0xc227e24360000000 0x1b089f890d800000 0x0007f003f0000007 0x40001fc00fc00000

def z302 : W := mkw 0x7b068f77db46dfcc 0x09ec1a3ddf6d1b7f 0xff078fffffc3ffe6 0xfffc1e3fffff0fff

def z303 : W := mkw 0x0029300000992000 0x0000a4c000026480 0x00f87000003c0019 0x0003e1c00000f000

def z304 : W := mkw 0x04d8049c04b40483 0x241360127012d012 0xfef80e1c0e3c0fd8 0x33fbe0387038f03f

def z305 : W := mkw 0xeff7effbe0409b44 0x1fbfdfbfef81026d 0xeffffffff0000fff 0xc3bfffffffc0003f

def z306 : W := mkw 0x84f9f4fdf0ddbe11 0x1613e7d3f7c376f8 0xf1fff1fff1fffe3f 0xefc7ffc7ffc7fff8

def z307 : W := mkw 0xcffff0edb0ddbe11 0x033fffc3b6c376f8 0xfffff1fff1fffe3f 0xefffffc7ffc7fff8

def z308 : W := mkw 0x8069200000902000 0xa201a48000024080 0x0078000000000008 0x0001e00000000000

def z309 : W := mkw 0x6fd68fdb00000000 0x0dbf5a3f6c000000 0x6fff8fff8000003e 0xc1bffe3ffe000000

def z310 : W := mkw 0xfff7efdb6b024144 0x1fffdfbf6dac0905 0x6ffffffffe0001ff 0xd1bffffffff80007

def z311 : W := mkw 0x0021300000092000 0x000084c000002480 0x0007f0000003f007 0x0c001fc000000fc0

def z312 : W := mkw 0x1000002009405904 0x0040000080250164 0x0000000001c07000 0x04000000000701c0

def z313 : W := mkw 0x04801414942d8680 0x001200505250b61a 0xfe847e1ffe3f8fd5 0x7bfa11f87ff8fe3f

def z314 : W := mkw 0x7b068b638b42db44 0x09ec1a2d8e2d0b6d 0xae000fe38e000fc0 0xd2b8003f8e38003f

def z315 : W := mkw 0x00293004909da600 0x0000a4c012427698 0xf1fff01ff1fffe3f 0x6fc7ffc07fc7fff8

def z316 : W := mkw 0x06845414562f0488 0x401a11505158bc12 0x5e84701c7e3f8015 0x397a11c071f8fe00

def z317 : W := mkw 0x0008002400d40c01 0x0000200090035030 0x9000000001fc0e00 0x224000000007f038

def z318 : W := mkw 0x84f9749864b92000 0xf613e5d26192e480 0x00f8701c703c0019 0x0003e1c071c0f000

def z319 : W := mkw 0xdfce40000fb24000 0xe37f3900003ec900 0x5ff800000ffc0038 0x317fe000003ff000

def z320 : W := mkw 0xffeffb430fbb6000 0xebffbfed0c3eed80 0x7fffffe38ffff03f 0xfdffffff8e3fffc0

def z321 : W := mkw 0x30180dbc0df40d83 0x24c06036f037d036 0xb0000ffc0ffc0fc0 0xb2c0003ff03ff03f

def z322 : W := mkw 0xc206400002024000 0xc308190000080900 0x0000000000000000 0x0000000000000000

def z323 : W := mkw 0x2950098800000000 0x04a5402620000000 0x017801e000000028 0x8005e00780000000

def z324 : W := mkw 0xdfef72028fbbe240 0xe37fbdc80a3eef89 0xfffffe038fffffff 0x7ffffff80e3fffff

def z325 : W := mkw 0x8021600060000000 0x1200858001800000 0x0000700070000001 0x000001c001c00000

def z326 : W := mkw 0x7fde0fbe0ff64dc7 0x2dff783ef83fd937 0xfff80ffc0ffc0ff8 0xb3ffe03ff03ff03f

def z327 : W := mkw 0xffc6cf73cb42db44 0x1fff1b3dcf2d0b6d 0xff078fe38fc3ffe6 0xfffc1e3f8e3f0fff

def z328 : W := mkw 0x7f868f778f66dfc4 0x09fe1a3dde3d9b7f 0xff878fff8ffffff6 0xfffe1e3ffe3fffff

def z329 : W := mkw 0x7f86cf73cb42db44 0x09fe1b3dcf2d0b6d 0xff87ffffffc3fff7 0xfffe1fffffff0fff

def z330 : W := mkw 0x0000824380009244 0x080002090e000249 0x0000000380000000 0x400000000e000000

def z331 : W := mkw 0x0684461240000000 0x001a111849000000 0x0e000e0000000000 0x0038003800000000

def z332 : W := mkw 0x7fbfffffffffffdd 0x49feffffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z333 : W := mkw 0x0204020200000000 0x0008100808000000 0x6e040e0380000004 0x41b810380e000000

def z334 : W := mkw 0x86ed7616d6bfa6c8 0xe21bb5d85b5afe9b 0xfefc7e1ffe3f8fdd 0x7bfbf1f87ff8fe3f

def z335 : W := mkw 0xf973a9e929405904 0x1fe5cea7a4a50164 0x017b81e001c0702a 0x8405ee07800701c0

def z336 : W := mkw 0x06bdf6fff0ddbe11 0x001af7dbffc376f8 0xfffffffff1fffe3f 0xefffffffffc7fff8

def z337 : W := mkw 0x0000000400040400 0x0000000010001010 0xf080001c003c0e10 0x23c200007000f038

def z338 : W := mkw 0x20000f1240000000 0x1c80003c49000000 0x00000e0000000000 0x0000003800000000

def z339 : W := mkw 0xf96ba96109d07904 0xabe5aea5842741e4 0x017b81e001c0702a 0x8405ee07800701c0

def z340 : W := mkw 0x06845612d62b82c8 0x401a11584b58ae0b 0x0e047e03fe0381c5 0x583811f80ff80e07

def z341 : W := mkw 0x20108befb0449f55 0x0880422fbec1127d 0xa0000ffff0000fc0 0xc280003fffc0003f

def z342 : W := mkw 0x06844612c62282c8 0x401a11184b188a0b 0xfe040e038e038fc4 0x7bf810380e380e3f

def z343 : W := mkw 0x0000000404240480 0x0000000010109012 0x900000000e3c0fc0 0x324000000038f03f

def z344 : W := mkw 0x0039a0ed20d43c11 0x0000e683b48350f0 0xf1fb81fc01fc7e3a 0xa7c7ee07f007f1f8

def z345 : W := mkw 0xffff7d980fbb6000 0xe7fffdf6603eed80 0x7ffffffc0ffff03f 0xbdfffffff03fffc0

def z346 : W := mkw 0x0000000490048600 0x0000000012401218 0xa000001ff0000e00 0x428000007fc00038

def z347 : W := mkw 0x0021a04120003010 0x00008681048000c0 0x0003800000007002 0x04000e00000001c0

def z348 : W := mkw 0x39580dbc09d40d83 0x24e56036f0275036 0xa1780ffc01c00fe8 0x8285e03ff007003f

def z349 : W := mkw 0x6f86df57d62f86c8 0x49be1b7d5f58be1b 0xff87fffffe3f8ff7 0xfbfe1ffffff8fe3f

def z350 : W := mkw 0x069c56bed6ff8ec9 0x401a715afb5bfe3b 0xfffc7fffffff8ffd 0xfbfff1fffffffe3f

def z351 : W := mkw 0xdfeff0618ffbfa00 0xe37fbfc1863fefe8 0xfffff1e38ffffe3f 0xffffffc78e3ffff8

def z352 : W := mkw 0x7b37abebab42db44 0x09ecdeafaead0b6d 0xffffffffffc3ffff 0xffffffffffff0fff

def z353 : W := mkw 0xcfef700000992000 0x033fbdc000026480 0x5ffff00001fff03f 0x2d7fffc00007ffc0

def z354 : W := mkw 0x100810208ffbfb44 0xe0402040823fefed 0x900000000fffffc0 0x3e400000003fffff

def z355 : W := mkw 0x3dd80d980db00000 0x24f760366036c000 0x7ff80ffc0ffc0038 0xb1ffe03ff03ff000

def z356 : W := mkw 0x3b040b228b428b40 0x00ec102c8a2d0a2d 0xff040fe38fc38fe4 0xfbfc103f8e3f0e3f

def z357 : W := mkw 0x0039a0edb0d4be11 0x0000e683b6c352f8 0xa17b81fff1c07e2a 0xc685ee07ffc701f8

def z358 : W := mkw 0x100810240fff6d83 0xe0402040903ffdb6 0x900000000fffffc0 0x3e400000003fffff

def z359 : W := mkw 0x5b0600208b42db44 0x016c1800822d0b6d 0xdf0780000fc3ffe6 0x3f7c1e00003f0fff

def z360 : W := mkw 0x0018008c00940401 0x0000600230025010 0x00f8001c003c0018 0x0003e0007000f000

def z361 : W := mkw 0x2df1add920000000 0x04b7c6b764800000 0x6ffffffff000003f 0xc1bfffffffc00000

def z362 : W := mkw 0x0000020280008240 0x000000080a000209 0xa0000e0380000fc0 0x428000380e00003f

def z363 : W := mkw 0x001880ed80d49e01 0x00006203b6035278 0xf1ff81ff81fffe3e 0xefc7fe07fe07fff8

def z364 : W := mkw 0x30008b638b42db44 0x08c0022d8e2d0b6d 0xb0000fe38fc3ffc0 0xfec0003f8e3f0fff

def z365 : W := mkw 0x7b060b020b024144 0x09ec182c082c0905 0x5f078e000fc3f1e6 0x3d7c1e38003f0fc7

def z366 : W := mkw 0x7902896109405904 0x09e40a2584250164 0xff038fe00fc07fe2 0xb7fc0e3f803f01ff

def z367 : W := mkw 0xffffeffb69d00903 0x3fffffbfeda74024 0x6ffffffff1c0003f 0xc1bfffffffc70000

def z368 : W := mkw 0xa4f1efdb60000000 0x1e93c7bf6d800000 0x20f87ffff0000019 0xc083e1ffffc00000

def z369 : W := mkw 0x4002804100005004 0x09000a0104000140 0x0003800000007002 0x04000e00000001c0

def z370 : W := mkw 0x04b9f4fdf4fdbe99 0x4012e7d3f7d3f6fa 0xf1fff1fff1fffe3f 0xefc7ffc7ffc7fff8

def z371 : W := mkw 0x04c0041004200082 0x2413001040108002 0x0000000000000000 0x0000000000000000

def z372 : W := mkw 0x06845616d62f86c8 0x401a11585b58be1b 0x9e000e000e3f8fc0 0x3a7800380038fe3f

def z373 : W := mkw 0xdfc646124f2240c8 0xe37f1918493c8903 0x0e000e000e0001c0 0x1038003800380007

def z374 : W := mkw 0x02045202d20b8248 0x400811480b482e09 0xfe047e03fe038fc5 0x7bf811f80ff80e3f

def z375 : W := mkw 0xdfef76124fbb60c8 0xe37fbdd8493eed83 0x5ffffe000ffff1ff 0x3d7ffff8003fffc7

def z376 : W := mkw 0x06844616d62686c8 0x401a11185b589a1b 0xae000e1ffe000fc0 0x52b800387ff8003f

def z377 : W := mkw 0x0029b06180d9ba00 0x0000a6c1860366e8 0xf1fff1e381fffe3f 0xefc7ffc78e07fff8

def z378 : W := mkw 0x0000000000000000 0x0000000000000000 0x6084701ff0000015 0x418211c07fc00000

def z379 : W := mkw 0x395809ac09d40d03 0x24e56026b0275034 0xf1f801fc01fc0e38 0xa3c7e007f007f038

def z380 : W := mkw 0xc227f041b20bf210 0xc3089fc106c82fc8 0x0007f003f003f007 0x4c001fc00fc00fc0

def z381 : W := mkw 0xdfef76124fbb6000 0xe37fbdd8493eed80 0x7ffffe1ffffff03f 0x7dfffff87fffffc0

def z382 : W := mkw 0x003930ac00dd2c01 0x0000e4c2b00374b0 0xf1fff1fc01fffe3f 0xafc7ffc7f007fff8

def z383 : W := mkw 0x0000000000000000 0x0000000000000000 0xfe000e000e000fc0 0x33f800380038003f

def z384 : W := mkw 0xd96b30000fbb6000 0xe365acc0003eed80 0x117b80000ffff02a 0x3c45ee00003fffc0

def z385 : W := mkw 0x20100d9800000000 0x0480403660000000 0x20000ffc00000000 0x8080003ff0000000

def z386 : W := mkw 0x001880edb0d49e11 0x00006203b6c35278 0xf1f801fff1fc0e38 0xe3c7e007ffc7f038

def z387 : W := mkw 0xffc64f124b024144 0x1fff193c492c0905 0x0e000e000e0001c0 0x1038003800380007

def z388 : W := mkw 0x7fffbfffbfffffd7 0x2dfffefffeffffff 0xffffffffffffffff 0xffffffffffffffff

def z389 : W := mkw 0xeff7effff0449e11 0x1fbfdfbfffc11278 0xeffffffff0000e3f 0xc3bfffffffc00038

def z390 : W := mkw 0xcfe77616d62f86c8 0x433f9dd85b58be1b 0xfffffe1ffe3f8fff 0x7bfffff87ff8fe3f

def z391 : W := mkw 0xeb77abcb20000000 0x1faddeaf2c800000 0x6f7f8fe38000002e 0xc1bdfe3f8e000000

def z392 : W := mkw 0x000000008202d244 0x0000000002080b49 0x000000000003f000 0x0c00000000000fc0

def z393 : W := mkw 0x001080edb0449e11 0x00004203b6c11278 0xf10781fff1c3fe26 0xefc41e07ffc70ff8

def z394 : W := mkw 0x423fb2efb2dffe55 0x0908fecbbecb7ff9 0xf1fff1fff1fffe3f 0xefc7ffc7ffc7fff8

def z395 : W := mkw 0xfb27fb638b4bfb44 0xcbec9fed8e2d2fed 0xff07ffe38fc3ffe7 0xfffc1fff8e3f0fff

def z396 : W := mkw 0x0684461644240480 0x001a111859109012 0xfe847e1ffe3c0fd5 0x73fa11f87ff8f03f

def z397 : W := mkw 0x1dc810000fbb6000 0xe0772040003eed80 0x5ff800000ffff038 0x3d7fe000003fffc0

def z398 : W := mkw 0x023db2efb2dfbe51 0x0008f6cbbecb7ef9 0xffffffffffffffff 0xffffffffffffffff

def z399 : W := mkw 0xffe7eb638b42db44 0x0bff9fad8e2d0b6d 0xffffffe38fc3ffff 0xffffffff8e3f0fff

def z400 : W := mkw 0x06845616562f04c8 0x401a11585958bc13 0x0e807e1c7e3c01d1 0x103a01f871f8f007

def z401 : W := mkw 0x7b06db63db4bdb4c 0x49ec1b6d8f6d2f6d 0xff07ffe3ffc3ffe7 0xfffc1fff8fff0fff

def z402 : W := mkw 0x7b069b679f6fdfcc 0x49ec1a6d9e7dbf7f 0xff078fe38fffffe6 0xfffc1e3f8e3fffff

def z403 : W := mkw 0xe97bb9edb0ddbe11 0x1fa5eee7b6c376f8 0xf1fff1fff1fffe3f 0xefc7ffc7ffc7fff8

def z404 : W := mkw 0x0008000404b40483 0x200020001012d012 0x00000000003c0000 0x000000000000f000

def z405 : W := mkw 0x391809ac09d40d01 0x00e46026b0275034 0xfff80ffc0ffc0ff8 0xb3ffe03ff03ff03f

def z406 : W := mkw 0xefd6cfdb60000000 0x1fbf5b3f6d800000 0x2e000ffff0000000 0xc0b8003fffc00000

def z407 : W := mkw 0x2fd44f9a40000000 0x04bf513e69000000 0x6ffc7ffff000003d 0xc1bff1ffffc00000

def z408 : W := mkw 0x5b3fb0edbbdffe11 0x016cfec3b6ef7ff8 0xfffff1fffffffe3f 0xffffffc7fffffff8

def z409 : W := mkw 0xfffffffbeffbfb44 0xffffffffefbfefed 0xffffffffffffffff 0xffffffffffffffff

def z410 : W := mkw 0x101800ac0df40d83 0x20406002b037d036 0xf1f801fc0ffc0ff8 0xb3c7e007f03ff03f

def z411 : W := mkw 0x102930000fbb6000 0xe040a4c0003eed80 0x51fff0000ffff03f 0x3d47ffc0003fffc0

def z412 : W := mkw 0x795a89e909d05907 0x2de56a27a4274164 0x017b81e001c0702a 0x8405ee07800701c0

def z413 : W := mkw 0x003930ac30dd2c11 0x0000e4c2b0c374b0 0xf1f871fc71fc0e39 0xa3c7e1c7f1c7f038

def z414 : W := mkw 0x0021300030092010 0x000084c000c02480 0x0000700070000001 0x000001c001c00000

def z415 : W := mkw 0x0684d677d66f9ec8 0x401a1359df59be7b 0xff87fffffffffff7 0xfffe1fffffffffff

def z416 : W := mkw 0x7dda8dfd0df45d87 0x2df76a37f437d176 0xfffb8ffc0ffc7ffa 0xb7ffee3ff03ff1ff

def z417 : W := mkw 0xeff7efdff00486c8 0x1fbfdfbf7fc0121b 0xeffffffff0000fff 0xc3bfffffffc0003f

def z418 : W := mkw 0x0021b061b049ba10 0x000086c186c126e8 0xf107f1e3f1c3fe27 0xefc41fc78fc70ff8

def z419 : W := mkw 0xdfef7202dfbbe248 0xe37fbdc80b7eef89 0x5ffff003fffff03f 0x7d7fffc00fffffc0

def z420 : W := mkw 0x3dd88dfdbdf49f93 0x24f76237f6f7d27e 0xfff80ffffffc0ff8 0xf3ffe03ffffff03f

def z421 : W := mkw 0x2039bdfdb0ddbf93 0x0480e6f7f6c376fe 0xf1fffffff1ffffff 0xefc7ffffffc7ffff

def z422 : W := mkw 0x2dd80dbc00d40c01 0x04b76036f0035030 0xfff80ffc01fc0e38 0xa3ffe03ff007f038

def z423 : W := mkw 0x001810ac90dd8e01 0x00006042b2437638 0xf1fc71fff1ff8e3d 0xebc7f1c7ffc7fe38

def z424 : W := mkw 0x0039b0e920d93811 0x0000e6c3a48364e0 0x51fff1e001fff03f 0xad47ffc78007ffc0

def z425 : W := mkw 0x4206000002024000 0x0108180000080900 0x000780000003f006 0x0c001e0000000fc0

def z426 : W := mkw 0x06bd769ef6bfa6d9 0x401af5da7bdafe9b 0xfefc7e1ffe3f8fdd 0x7bfbf1f87ff8fe3f

def z427 : W := mkw 0x7b068b430b024144 0x09ec1a2d0c2c0905 0x6f078fe38e0001e6 0xd1bc1e3f8e380007

def z428 : W := mkw 0x120402228b42db44 0x004810088a2d0b6d 0xfe040e038fc3ffc4 0x7ff810380e3f0fff

def z429 : W := mkw 0x06845202862b8240 0x401a11480a18ae09 0xfe847e038e3f8fd5 0x7bfa11f80e38fe3f

def z430 : W := mkw 0x0029200000902000 0x0000a48000024080 0x017b800001c0702a 0x0405ee00000701c0

def z431 : W := mkw 0x0000041450040488 0x0000001051401012 0x0000001c70000000 0x0000000071c00000

def z432 : W := mkw 0xdfeff041bfbbf210 0xe37fbfc106feefc8 0x5ffff003fffff03f 0x7d7fffc00fffffc0

def z433 : W := mkw 0x86f5669a60000000 0x161bd59a69800000 0x6efc7e1ff000001d 0x41bbf1f87fc00000

def z434 : W := mkw 0x7f86db638f6bdb44 0x49fe1b6d8e3daf6d 0xff87ffe38ffffff7 0xfffe1fff8e3fffff

def z435 : W := mkw 0xcfe77000062b0000 0x433f9dc00018ac00 0x5ffff0000e3f803f 0x397fffc00038fe00

def z436 : W := mkw 0x3939b9edb9ddbf11 0x00e4e6e7b6e776fc 0xffffffffffffffff 0xffffffffffffffff

def z437 : W := mkw 0x7b060b028b02c344 0x09ec182c0a2c0b0d 0xfe040e038e038fc4 0x7bf810380e380e3f

def z438 : W := mkw 0x00000612400000c8 0x0000001849000003 0x00000e00000001c0 0x0000003800000007

def z439 : W := mkw 0xeff7efdbe2028240 0x1fbfdfbf6f880a09 0xfffffffffe038fff 0xfbfffffffff80e3f

def z440 : W := mkw 0xefc64f12462200c8 0x5fbf193c49188803 0x0e000e000e0001c0 0x1038003800380007

def z441 : W := mkw 0xc6ef700006bb6000 0xe31bbdc0001aed80 0x00fff000003ff01f 0x0c03ffc00000ffc0

def z442 : W := mkw 0x5b0e10000fbb6000 0xe16c3840003eed80 0x5f0780000ffff026 0x3d7c1e00003fffc0

def z443 : W := mkw 0x04800616d42486c8 0x001200185b50921b 0xfe800e1ffe3c0fd0 0x73fa00387ff8f03f

def z444 : W := mkw 0x5f865616df2fc6c8 0x417e19585b7cbf1b 0xff87fe1ffffffff7 0x7ffe1ff87fffffff

def z445 : W := mkw 0xefc6cf5340000000 0x1fbf1b3d4d000000 0x6f078fe380000026 0xc1bc1e3f8e000000

def z446 : W := mkw 0x20108ffbe0409b44 0x1c80423fef81026d 0xa0000ffff0000fc0 0xc280003fffc0003f

def z447 : W := mkw 0x7b060b220b424944 0x09ec182c882d0925 0xff000fe00fc00fe0 0xb3fc003f803f003f

def z448 : W := mkw 0xfff7effb69405904 0x1fffdfbfeda50164 0x6ffffffff1c0703f 0xc5bfffffffc701c0

def z449 : W := mkw 0xdfe770000f2b6000 0xe37f9dc0003cad80 0x0e07f0000e03f007 0x1c381fc000380fc0

def z450 : W := mkw 0x7b2fbb638bdbfb44 0x09ecbeed8e2f6fed 0xffffffe38fffffff 0xffffffff8e3fffff

def z451 : W := mkw 0xdfeff2438fbbf244 0xeb7fbfc90e3eefc9 0x5ffff0038ffff03f 0x7d7fffc00e3fffc0

def z452 : W := mkw 0x02045616d20f86c8 0x400811585b483e1b 0xa0047e1ff0038fc5 0x4a8011f87fc00e3f

def z453 : W := mkw 0x0008000000900000 0x0000200000024000 0x51f8000001fc0038 0x2147e0000007f000

def z454 : W := mkw 0xcfc6400000000000 0x033f190000000000 0x0e00000000000000 0x0038000000000000

def z455 : W := mkw 0x00001000020b6000 0xc000004000082d80 0x000000000003f000 0x0c00000000000fc0

def z456 : W := mkw 0x20008b4300000000 0x0880022d0c000000 0x20000fe380000000 0xc080003f8e000000

def z457 : W := mkw 0x3dd81dbc9dfdbf93 0x24f76076f277f6fe 0xfff80ffc0ffffff8 0xbfffe03ff03fffff

def z458 : W := mkw 0x7b0e9b679bdfff55 0x09ec3a6d9e6f7ffd 0xff078fe38fffffe6 0xfffc1e3f8e3fffff

def z459 : W := mkw 0x1039b0edbffffe11 0xe040e6c3b6fffff8 0xf1fff1fffffffe3f 0xffc7ffc7fffffff8

def z460 : W := mkw 0x0000000000000000 0x0000000000000000 0x5107800001c3f026 0x2d441e0000070fc0

def z461 : W := mkw 0x7fdedfffdfffdfcf 0x6dff7b7fff7fff7f 0xffffffffffffffff 0xffffffffffffffff

def z462 : W := mkw 0x00001000920b8248 0x4000004002482e09 0x0000000000038000 0x0800000000000e00

def z463 : W := mkw 0x201009a800400903 0x04804026a0010024 0x000001e000000000 0x8000000780000000

def z464 : W := mkw 0x39008b6389409b44 0x08e4022d8e25026d 0xff000fe38fc00fe0 0xf3fc003f8e3f003f

def z465 : W := mkw 0x5b0600000b024000 0x016c1800002c0900 0x0e0000000e000000 0x1038000000380000

def z466 : W := mkw 0xdffff0c92fbb6000 0xe37fffc324beed80 0x7ffff1fffffff03f 0xfdffffc7ffffffc0

def z467 : W := mkw 0x0480000004200000 0x0012000000108000 0x5e8000000e3c0010 0x317a00000038f000

def z468 : W := mkw 0xd97bb0edb9ddfe11 0xa365eec3b6e777f8 0xf1fff1fff1fffe3f 0xefc7ffc7ffc7fff8

def z469 : W := mkw 0xdb2770000b0b6000 0xc36c9dc0002c2d80 0x5f07f0000fc3f027 0x3d7c1fc0003f0fc0

def z470 : W := mkw 0xdfeff2436fbb6000 0xfb7fbfc90dbeed80 0x5ffff003fffff03f 0x7d7fffc00fffffc0

def z471 : W := mkw 0xdffff6fffffffed9 0xe37fffdbfffffffb 0xffffffffffffffff 0xffffffffffffffff

def z472 : W := mkw 0x1dc804140db40480 0x207720105036d012 0xfff80e1c0ffc0ff8 0x33ffe038703ff03f

def z473 : W := mkw 0x3900896189409b00 0x00e402258625026c 0xff078fe38fc3ffe6 0xfffc1e3f8e3f0fff

def z474 : W := mkw 0x06a5f657f62fb6d8 0x401a97d95fd8bedb 0xfe87fe1ffe3fffd7 0x7ffa1ff87ff8ffff

def z475 : W := mkw 0x02045000020b0000 0x4008114000082c00 0x0004700000038005 0x080011c000000e00

def z476 : W := mkw 0x395809a809d00903 0x24e56026a0274024 0xff780fe00fc00fe8 0xb3fde03f803f003f

def z477 : W := mkw 0x3dd00dbc0d640d83 0x24f74036f0359036 0xae000ffc0e000fc0 0x92b8003ff038003f

def z478 : W := mkw 0x06845616d62f86c8 0x401a11585b58be1b 0x0084701ff03f8015 0x480211c07fc0fe00

def z479 : W := mkw 0x94e970000fbb6000 0xe253a5c0003eed80 0x10f870000ffff019 0x3c43e1c0003fffc0

def z480 : W := mkw 0x0684400006220000 0x401a110000188800 0x0e0000000e000000 0x1038000000380000

def z481 : W := mkw 0x84f9749c709d2411 0x1613e5d271c27490 0x00f8701c703c0019 0x0003e1c071c0f000

def z482 : W := mkw 0x2dd08fdb60000000 0x1cb7423f6d800000 0x6ff80ffff0000038 0xc1bfe03fffc00000

def z483 : W := mkw 0xbdf97dbc0dfd2d83 0xe6f7e5f6f037f4b6 0xfff87ffc0ffc0ff9 0xb3ffe1fff03ff03f

def z484 : W := mkw 0x3940090009000102 0x24e5002400240004 0x0000000000000000 0x0000000000000000

def z485 : W := mkw 0xdfce50000fbb6000 0xe37f3940003eed80 0x1e0000000ffff000 0x3c780000003fffc0

def z486 : W := mkw 0xc6f7e6db60000000 0x1f1bdf9b6d800000 0x00fff01ff000001f 0x4003ffc07fc00000

def z487 : W := mkw 0xc227e243e202d244 0x1b089f890f880b49 0x0007f003f003f007 0x4c001fc00fc00fc0

def z488 : W := mkw 0xeffffffff6ffbed9 0x5fbfffffffdbfefb 0xffffffffffffffff 0xffffffffffffffff

def z489 : W := mkw 0xfffffffffffffe11 0xfffffffffffffff8 0xfffffffffffffe3f 0xfffffffffffffff8

def z490 : W := mkw 0xc227f243f009b210 0x1b089fc90fc026c8 0x0007f003f003f007 0x4c001fc00fc00fc0

def z491 : W := mkw 0x7f864f124f2241cc 0x49fe193c493c8907 0x0e000e000e0001c0 0x1038003800380007

def z492 : W := mkw 0x06845616d00d8600 0x001a11585b403618 0xfe847e1ff03f8e15 0x6bfa11f87fc0fe38

def z493 : W := mkw 0x3fdc5dbc0fff0d83 0x64ff7176f03ffc36 0xfffc7ffc0fff8ffd 0xbbfff1fff03ffe3f

def z494 : W := mkw 0x7b060b228b42db44 0x09ec182c8a2d0b6d 0x9e000e000fc3ffc0 0x3e780038003f0fff

def z495 : W := mkw 0x6902894100000000 0x09a40a2504000000 0x010381e000000022 0x80040e0780000000

def z496 : W := mkw 0xdfff70ac0fff6c01 0xe37ffdc2b03ffdb0 0xfffff1fc0ffffe3f 0xbfffffc7f03ffff8

def z497 : W := mkw 0x06ad7616d6bfa6c8 0x401ab5d85b5afe9b 0xfffffe1fffffffff 0x7ffffff87fffffff

def z498 : W := mkw 0x3fc44f124f2201ca 0x64ff113c493c8807 0x0e000e000e0001c0 0x1038003800380007

def z499 : W := mkw 0x7f86cf73cf62dbcc 0x49fe1b3dcf3d8b6f 0xff078fe38fc3ffe6 0xfffc1e3f8e3f0fff

def z500 : W := mkw 0x02045206d20f8648 0x400811481b483e19 0xf084701ff03f8e15 0x6bc211c07fc0fe38

def z501 : W := mkw 0xffde4dbc0ff64d83 0xe7ff7936f03fd936 0xfff80ffc0ffc0ff8 0xb3ffe03ff03ff03f

def z502 : W := mkw 0xffc64f124d200182 0x3fff193c49348006 0x0e000e000e0001c0 0x1038003800380007

def z503 : W := mkw 0x100000000d200182 0x2040000000348006 0x000000000e0001c0 0x1000000000380007

def z504 : W := mkw 0xffffffdfffbfe6c8 0xffffffff7ffeff9b 0xffffffffffffffff 0xffffffffffffffff

def z505 : W := mkw 0xe97ba9e920d03811 0x1fa5eea7a48340e0 0x017b81e001c0702a 0x8405ee07800701c0

def z506 : W := mkw 0x7b068b430b024000 0x09ec1a2d0c2c0900 0x7f078fe38fc3f026 0xfdfc1e3f8e3f0fc0

def z507 : W := mkw 0x168c5636dfff8fcb 0x605a3158db7ffe3f 0xfe847e1fffff8fd5 0x7bfa11f87ffffe3f

def z508 : W := mkw 0x0000806100401800 0x0000020184010060 0x010381e001c07022 0x84040e07800701c0

def z509 : W := mkw 0x2dc00d1000000000 0x04b7003440000000 0x0e000e0000000000 0x0038003800000000

def z510 : W := mkw 0x3dc00d300d600982 0x24f70034c0358026 0xff000fe00fc00fe0 0xb3fc003f803f003f

def z511 : W := mkw 0xefc65f16d62f86c8 0x5fbf197c5b58be1b 0xfe847e1ffe3f8fd5 0x7bfa11f87ff8fe3f

def z512 : W := mkw 0xe237efdb60000000 0x1f88dfbf6d800000 0x2007fffff0000007 0xc0801fffffc00000

def z513 : W := mkw 0x0031b0cdb00d8600 0x0000c6c336c03618 0xf1fff1fff03f8e3f 0xebc7ffc7ffc0fe38

def z514 : W := mkw 0xfb77abebab42db44 0x1feddeafaead0b6d 0xff7f8fe38fc3ffee 0xfffdfe3f8e3f0fff

def z515 : W := mkw 0x0039b0cdb09db611 0x0000e6c336c276d8 0x00fff01ff03ff01f 0x4c03ffc07fc0ffc0

def z516 : W := mkw 0x201089c920000000 0x1c80422724800000 0x000001e000000000 0x8000000780000000

def z517 : W := mkw 0xfb6fab638bd2fb44 0xabedbead8e2f4bed 0xff7f8fe38fc3ffee 0xfffdfe3f8e3f0fff

def z518 : W := mkw 0x0204420242020048 0x4008110809080801 0x0000000000000000 0x0000000000000000

def z519 : W := mkw 0x0480041404240480 0x0012001050109012 0x0080001c003c0010 0x000200007000f000

def z520 : W := mkw 0x7fc60f120f2241c6 0x2dff183c483c8907 0x0e000e000e0001c0 0x1038003800380007

def z521 : W := mkw 0x1dc800240df40d83 0x207720009037d036 0xdff800000ffc0ff8 0x337fe000003ff03f

def z522 : W := mkw 0xeff7efdb60000000 0x1fbfdfbf6d800000 0x0f7b8fe00000002a 0x803dee3f80000000

def z523 : W := mkw 0x7fc68f738f62dbc6 0x2dff1a3dce3d8b6f 0xff078fe38fc3ffe6 0xfffc1e3f8e3f0fff

def z524 : W := mkw 0x7b0e8b678ff6dfc7 0x29ec3a2d9e3fdb7f 0xff078fe38fffffe6 0xfffc1e3f8e3fffff

def z525 : W := mkw 0x84f1e4d960000000 0x1613c79365800000 0x61fff1fff000003f 0xc187ffc7ffc00000

def z526 : W := mkw 0x7b168befbb46df55 0x09ec5a2fbeed1b7d 0xff078fffffc3ffe6 0xfffc1e3fffff0fff

def z527 : W := mkw 0x2031afdb60000000 0x1c80c6bf6d800000 0x61fffffff000003f 0xc187ffffffc00000

def z528 : W := mkw 0xeff7e9c920000000 0x1fbfdfa724800000 0x4ffff1e00000003f 0x813fffc780000000

def z529 : W := mkw 0xefffffdb60992000 0x1fbfffff6d826480 0x7ffffffff1fff03f 0xedffffffffc7ffc0

def z530 : W := mkw 0x0029302490ddbe11 0x0000a4c0924376f8 0xd1fff00001fffe3f 0x2f47ffc00007fff8

def z531 : W := mkw 0x790289618940db04 0x09e40a258625036c 0xf10781e381c3fe26 0xefc41e078e070ff8

def z532 : W := mkw 0x3dd80d9c0db40583 0x24f760367036d016 0x0ef80e1c0e3c01d8 0x103be0387038f007

def z533 : W := mkw 0xeff76f9a60000000 0x1fbfddbe69800000 0x0ef87e1c70000019 0x003be1f871c00000

def z534 : W := mkw 0xdfff749c0fbf6483 0xe77ffdd2703efd92 0x5ffff01c0ffff03f 0x3d7fffc0703fffc0

def z535 : W := mkw 0xdfef70208ffbfb44 0xe37fbdc0823fefed 0xdffff0000fffffff 0x3f7fffc0003fffff

def z536 : W := mkw 0x3dd88fff6df40d83 0x3cf7623ffdb7d036 0xfff80ffffffc0ff8 0xf3ffe03ffffff03f

def z537 : W := mkw 0xdfff708c3fbf6411 0xe37ffdc230fefd90 0x5ffff01c7ffff03f 0x3d7fffc071ffffc0

def z538 : W := mkw 0x7fce8b638ff2db44 0x29ff3a2d8e3fcb6d 0xffff8fe38ffffffe 0xfffffe3f8e3fffff

def z539 : W := mkw 0x86ed700006bb2000 0xe21bb5c0001aec80 0x5efc70000e3f801d 0x397bf1c00038fe00

def z540 : W := mkw 0x04805414d62f86c8 0x401201505358be1b 0x9080701c7e3f8fd1 0x3a4201c071f8fe3f

def z541 : W := mkw 0x26945fbed66f8fcb 0x449a517efb59be3f 0xfe847ffffe3f8fd5 0xfbfa11fffff8fe3f

def z542 : W := mkw 0x84f9649c64b40483 0x3613e5927192d012 0x00f8701c703c0019 0x0003e1c071c0f000

def z543 : W := mkw 0xcff7e0c920000000 0x033fdf8324800000 0x6ffff1fff000003f 0xc1bfffc7ffc00000

def z544 : W := mkw 0xedf3edd960000000 0x1fb7cfb765800000 0x01fbf1fc7000003b 0x8007efc7f1c00000

def z545 : W := mkw 0x0039a0e920d03811 0x0000e683a48340e0 0x61fff1fff1c0703f 0xc587ffc7ffc701c0

def z546 : W := mkw 0x3dd00db809400900 0x04f74036e0250024 0xfff80ffc0fc00ff8 0xb3ffe03ff03f003f

def z547 : W := mkw 0xdfc640000f224000 0xe37f1900003c8900 0x5f0780000fc3f026 0x3d7c1e00003f0fc0

def z548 : W := mkw 0x5902000009004000 0x0164080000240100 0x0103800001c07022 0x04040e00000701c0

def z549 : W := mkw 0xcff7649860000000 0x173fdd9261800000 0x4ffff01c7000003f 0x013fffc071c00000

def z550 : W := mkw 0xc6a7e65360000000 0x1b1a9f994d800000 0x6e87fe1ff0000017 0x41ba1ff87fc00000

def z551 : W := mkw 0xffffefdb6db00000 0x3fffffbf6db6c000 0x7ffffffffffc003f 0xf1fffffffffff000

def z552 : W := mkw 0x6b068b438202d244 0x09ac1a2d0e080b49 0x6f078fe38003f026 0xcdbc1e3f8e000fc0

def z553 : W := mkw 0x100080618b42db44 0x00400201862d0b6d 0xf10781e38fc3ffe6 0xffc41e078e3f0fff

def z554 : W := mkw 0x520682638b42db44 0x09481a098e2d0b6d 0x900780038fc3ffc6 0x7e401e000e3f0fff

def z555 : W := mkw 0x04b9b4fdb4fdbe91 0x0012e6d3f6d3f6fa 0xffffffffffffffff 0xffffffffffffffff

def z556 : W := mkw 0x1008002009d00903 0x2040200080274024 0x0000000001c00000 0x0000000000070000

def z557 : W := mkw 0x0008102490ddbe11 0x00002040924376f8 0xf084701ff1fffe15 0x6fc211c07fc7fff8

def z558 : W := mkw 0x3dd80db80df00983 0x24f76036e037c026 0x0f780fe00fc001e8 0x903de03f803f0007

def z559 : W := mkw 0x06845202d62b8248 0x401a11480b58ae09 0x5e847003fe3f8015 0x797a11c00ff8fe00

def z560 : W := mkw 0xffc6cb638f62db44 0xebff1b2d8e3d8b6d 0xff078fe38fc3ffe6 0xfffc1e3f8e3f0fff

def z561 : W := mkw 0x00000004900486c8 0x000000001240121b 0x8000000000000fc0 0x020000000000003f

def z562 : W := mkw 0x84e9741454bd2488 0xe213a5d05152f492 0x00f8701c703c0019 0x0003e1c071c0f000

def z563 : W := mkw 0x148804340df40d83 0x20522010d037d036 0xfe800e1c0ffc0fd0 0x33fa0038703ff03f

def z564 : W := mkw 0x5f8650000f2b4000 0x417e1940003cad00 0x5f87f0000ffff037 0x3d7e1fc0003fffc0

def z565 : W := mkw 0x0dc0000000000000 0x0037000000000000 0x4ff8000000000038 0x013fe00000000000

def z566 : W := mkw 0x0008906590ddbe11 0x00002241964376f8 0xf10781e381fffe26 0xefc41e078e07fff8

def z567 : W := mkw 0x20000b0200000144 0x0880002c08000005 0x00000e00000001c0 0x0000003800000007

def z568 : W := mkw 0xd942000009004000 0xa365080000240100 0x0000000000000000 0x0000000000000000

def z569 : W := mkw 0xdfef70049fbfe600 0xe37fbdc0127eff98 0xfffff01ffffffe3f 0x7fffffc07ffffff8

def z570 : W := mkw 0x3dd81dbc0fff6d83 0xe4f76076f03ffdb6 0xfff80ffc0ffffff8 0xbfffe03ff03fffff

def z571 : W := mkw 0x00000000062200c8 0x4000000000188803 0x000000000e0001c0 0x1000000000380007

def z572 : W := mkw 0x04805414542d0488 0x401201505150b412 0xfe807e1c7e3c0fd1 0x33fa01f871f8f03f

def z573 : W := mkw 0xdfef60000fb26000 0xe37fbd80003ec980 0x0f7b80000fc0702a 0x143dee00003f01c0

def z574 : W := mkw 0xc206420240000000 0x1b08190809000000 0x0000000000000000 0x0000000000000000

def z575 : W := mkw 0x3dd809a80df00903 0x24f76026a037c024 0x5ff801e00ffc0038 0xb17fe007803ff000

def z576 : W := mkw 0x3dd80fbeddf48fcb 0x24f7603efb77d23f 0xfff80ffffffc0ff8 0xf3ffe03ffffff03f

def z577 : W := mkw 0x3ffdffffffffbfdb 0x64fff7fffffffeff 0xffffffffffffffff 0xffffffffffffffff

def z578 : W := mkw 0xdfef600009906000 0xa37fbd8000264180 0x4ffff00001c0703f 0x053fffc0000701c0

def z579 : W := mkw 0x0000000080008200 0x0000000002000208 0xf004000380038e04 0x6bc010000e000e38

def z580 : W := mkw 0x0058008800900003 0x2401600220024000 0x0078000000000008 0x0001e00000000000

def z581 : W := mkw 0x100810049fbfe6c8 0xe0402040127eff9b 0x900000000fffffc0 0x3e400000003fffff

def z582 : W := mkw 0x0039208820902011 0x0000e48220824080 0x0078000000000008 0x0001e00000000000

def z583 : W := mkw 0x06845612462b00c8 0x401a11584918ac03 0x5e847e000e3f81d5 0x397a11f80038fe07

def z584 : W := mkw 0x0039a0e9a0d0ba11 0x0000e683a68342e8 0xf17f81e381c3fe2e 0xefc5fe078e070ff8

def z585 : W := mkw 0x06845004962f8600 0x401a11401258be18 0xfe84701ffe3f8e15 0x7bfa11c07ff8fe38

def z586 : W := mkw 0x0000002080409b44 0x000000008201026d 0x8000000000000fc0 0x020000000000003f

def z587 : W := mkw 0x84c0441040000000 0x1613011041000000 0x0000000000000000 0x0000000000000000

def z588 : W := mkw 0x0039b6fff0ddbed9 0x0000e6dbffc376fb 0xf1fffffff1ffffff 0xefc7ffffffc7ffff

def z589 : W := mkw 0xcfe7e24360000000 0x1b3f9f890d800000 0x4ffff003f000003f 0x413fffc00fc00000

def z590 : W := mkw 0x2694dfdff62f86c8 0x5c9a537f7fd8be1b 0xfe847ffffe3f8fd5 0xfbfa11fffff8fe3f

def z591 : W := mkw 0xdfc65616df2fc6c8 0xe37f19585b7cbf1b 0xfe847e1ffe3f8fd5 0x7bfa11f87ff8fe3f

def z592 : W := mkw 0x0039a0ed20d40c01 0x0000e683b4835030 0xf1fff1fff1fc0e3f 0xe3c7ffc7ffc7f038

def z593 : W := mkw 0x02040616d20686c8 0x000810185b481a1b 0xfe040e1ffe038fc4 0x7bf810387ff80e3f

def z594 : W := mkw 0xfffffffffbdfff55 0x1fffffffffef7ffd 0xffffffffffffffff 0xffffffffffffffff

def z595 : W := mkw 0x20100fbed0448fcb 0x0480403efb41123f 0xa0000ffff0000fc0 0xc280003fffc0003f

def z596 : W := mkw 0xcfe7661240000000 0x033f9d9849000000 0x6ffffe1ff000003f 0x41bffff87fc00000

def z597 : W := mkw 0x04801414962f86c8 0x401200505258be1b 0xfe800e1c0e3f8fd0 0x3bfa00387038fe3f

def z598 : W := mkw 0x0039b0c920992000 0x0000e6c324826480 0x71fff1fff1fff03f 0xedc7ffc7ffc7ffc0

def z599 : W := mkw 0x7b168fff8b46dfc7 0x0dec5a3ffe2d1b7f 0xff078fff8fc3ffe6 0xfffc1e3ffe3f0fff

def z600 : W := mkw 0x0010049860000000 0x1400401261800000 0x0000001c70000000 0x0000000071c00000

def z601 : W := mkw 0x24900dbc04640d83 0x04924036f0119036 0xfe800ffc0e3c0fd0 0xb3fa003ff038f03f

def z602 : W := mkw 0xffffefffeff6dfc7 0x3fffffbfffbfdb7f 0xffffffffffffffff 0xffffffffffffffff

def z603 : W := mkw 0x390009208b42db44 0x00e40024822d0b6d 0xff000fe00fc3ffe0 0xbffc003f803f0fff

def z604 : W := mkw 0x2dd80d9c04b40483 0x24b760367012d012 0x6ff80ffc003c0038 0x81bfe03ff000f000

def z605 : W := mkw 0x7902090009004104 0x09e4082400240104 0x0000000000000000 0x0000000000000000

def z606 : W := mkw 0xefc64f1240000000 0x1fbf193c49000000 0x6e847e1ff0000015 0x41ba11f87fc00000

def z607 : W := mkw 0x84f9708c34bd2411 0xe213e5c230d2f490 0x00f8701c703c0019 0x0003e1c071c0f000

def z608 : W := mkw 0x2039bffff0ddbe11 0x1c80e6ffffc376f8 0xf1fffffff1fffe3f 0xefc7ffffffc7fff8

def z609 : W := mkw 0xddeb20000db06000 0xa377ac800036c180 0x5ffb80000ffc703a 0x357fee00003ff1c0

def z610 : W := mkw 0xeff7efff60440d83 0x1fbfdfbffd811036 0xeffffffff0000fff 0xc3bfffffffc0003f

def z611 : W := mkw 0x3dd88fff8df49fc7 0x2cf7623ffe37d27f 0xfff80fff8ffc0ff8 0xf3ffe03ffe3ff03f

def z612 : W := mkw 0xc023200000006000 0x83008c8000000180 0x0003800000007002 0x04000e00000001c0

def z613 : W := mkw 0xeff7ffdf742d0488 0x5fbfdfff7dd0b412 0x6ffffffff03c003f 0xc1bfffffffc0f000

def z614 : W := mkw 0x7b068b6309405904 0x09ec1a2d8c250164 0x6f078fe381c07026 0xc5bc1e3f8e0701c0

def z615 : W := mkw 0x04d0049800000000 0x0413401260000000 0x00f8001c00000018 0x0003e00070000000

def z616 : W := mkw 0x4b06000000000000 0x012c180000000000 0x4f07800000000026 0x013c1e0000000000

def z617 : W := mkw 0x0204000002020000 0x0008100000080800 0x5e0400000e038004 0x3978100000380e00

def z618 : W := mkw 0x8071208820000000 0x1601c48220800000 0x0078000000000008 0x0001e00000000000

def z619 : W := mkw 0x0029b065b0ddbe11 0x0000a6c196c376f8 0x9007f003f1fffe07 0x6e401fc00fc7fff8

def z620 : W := mkw 0x00001004100d0400 0x0000004010403410 0x0080701c703c0011 0x000201c071c0f000

def z621 : W := mkw 0x84f9f0edb4fdbe11 0xe213e7c3b6d3f6f8 0xf1fff1fff1fffe3f 0xefc7ffc7ffc7fff8

def z622 : W := mkw 0x7b1e8bef8bd6df45 0x09ec7a2fbe2f5b7d 0xffff8fff8ffffffe 0xfffffe3ffe3fffff

def z623 : W := mkw 0xfffff9c92fbb6000 0xffffffe724beed80 0x5ffff1e00ffff03f 0xbd7fffc7803fffc0

def z624 : W := mkw 0x7fd68ffb8b42db44 0x0dff5a3fee2d0b6d 0xffff8fff8fc3fffe 0xfffffe3ffe3f0fff

def z625 : W := mkw 0x00000202d0008248 0x000000080b400209 0x00000003f0000000 0x400000000fc00000

def z626 : W := mkw 0xc227f243620b6000 0xdb089fc90d882d80 0x0007f003f003f007 0x4c001fc00fc00fc0

def z627 : W := mkw 0x3dc00d140d240582 0x24f7003450349016 0xfe800e1c0e3c0fd0 0x33fa00387038f03f

def z628 : W := mkw 0x420682438202d244 0x09081a090e080b49 0xfe078e038e03ffc6 0x7ff81e380e380fff

def z629 : W := mkw 0x3df9adfd2df43d93 0x24f7e6b7f4b7d0f6 0xfffb8ffc0ffc7ffa 0xb7ffee3ff03ff1ff

def z630 : W := mkw 0x390809240df40d83 0x20e420249037d036 0xff000fe00ffc0fe0 0xb3fc003f803ff03f

def z631 : W := mkw 0x0684400000000000 0x001a110000000000 0x4e84700000000015 0x013a11c000000000

def z632 : W := mkw 0x3dd80dbc0df40d83 0x24f76036f037d036 0x01f801fc01fc0038 0x8007e007f007f000

def z633 : W := mkw 0x06840616862686c0 0x001a10185a189a1b 0xfe840e1f8e3f8fd4 0x7bfa10387e38fe3f

def z634 : W := mkw 0x0021b045b00db610 0x000086c116c036d8 0xf087f01ff03ffe17 0x6fc21fc07fc0fff8

def z635 : W := mkw 0xeff7ffdb662b0000 0x5fbfdfff6d98ac00 0x7ffffffffe3f803f 0xf9fffffffff8fe00

def z636 : W := mkw 0x1df9b0edbdfdbe11 0x2077e6c3b6f7f6f8 0xfffff1fffffffe3f 0xffffffc7fffffff8

def z637 : W := mkw 0xc6a77616d62fe6c8 0xc31a9dd85b58bf9b 0xfe87fe1ffe3fffd7 0x7ffa1ff87ff8ffff

def z638 : W := mkw 0x6b068b6380409a00 0x09ac1a2d8e010268 0xff078fe381c3fe26 0xeffc1e3f8e070ff8

def z639 : W := mkw 0xcfe77000020b6000 0xc33f9dc000082d80 0x4ffff0000003f03f 0x0d3fffc000000fc0

def z640 : W := mkw 0x86f5769ef62f86c8 0x561bd5da7bd8be1b 0xfefc7e1ffe3f8fdd 0x7bfbf1f87ff8fe3f

def z641 : W := mkw 0x7b0689610b425904 0x09ec1a25842d0964 0x5f0781e00fc3f026 0xbd7c1e07803f0fc0

def z642 : W := mkw 0x168c50000fbb6000 0xe05a3140003eed80 0x5e8470000ffff015 0x3d7a11c0003fffc0

def z643 : W := mkw 0x6b168fdb60000000 0x1dac5a3f6d800000 0x6f078ffff0000026 0xc1bc1e3fffc00000

def z644 : W := mkw 0x3fdc0fbe8ff68fc3 0x24ff703efa3fda3f 0xfffc0fff8fff8ffc 0xfbfff03ffe3ffe3f

def z645 : W := mkw 0x62068b638242db44 0x09881a2d8e090b6d 0xa0078fe38003ffc6 0xce801e3f8e000fff

def z646 : W := mkw 0x2000896100401904 0x0880022584010064 0x000001e000000000 0x8000000780000000

def z647 : W := mkw 0xc23ff0edb2dffe11 0xc308ffc3b6cb7ff8 0xf1fff1fff1fffe3f 0xefc7ffc7ffc7fff8

def z648 : W := mkw 0x06845616542d0488 0x401a11585950b412 0x6e847e1ff03c0015 0x41ba11f87fc0f000

def z649 : W := mkw 0xc2277202d20be248 0xc3089dc80b482f89 0x0007f003f003f007 0x4c001fc00fc00fc0

def z650 : W := mkw 0x02041206920f8640 0x000810481a483e19 0xfe847e1ffe3f8fd5 0x7bfa11f87ff8fe3f

def z651 : W := mkw 0x0480441040000000 0x0012011041000000 0x0080701c70000011 0x000201c071c00000

def z652 : W := mkw 0x20108fdff00486c8 0x1c80423f7fc0121b 0xa0000ffff0000fc0 0xc280003fffc0003f

def z653 : W := mkw 0x20180dbc00d40d83 0x04806036f0035036 0xf1f80ffc01fc0ff8 0xa3c7e03ff007f03f

def z654 : W := mkw 0x1fcc50000fbb0000 0x607f3140003eec00 0x5ffc70000fff803d 0x397ff1c0003ffe00

def z655 : W := mkw 0xdfef70049fbfe6c8 0xe37fbdc0127eff9b 0xdffff0000fffffff 0x3f7fffc0003fffff

def z656 : W := mkw 0xd97ba0e929d07811 0xa365ee83a4a741e0 0x017b81e001c0702a 0x8405ee07800701c0

def z657 : W := mkw 0x06845612462b0000 0x401a11584918ac00 0x7e847e1ffe3f8015 0x79fa11f87ff8fe00

def z658 : W := mkw 0xffff7fbedfffefcb 0xe7fffdfefb7fffbf 0xffffffffffffffff 0xffffffffffffffff

def z659 : W := mkw 0x0000500050090008 0x4000014001402400 0x0000700070000001 0x000001c001c00000

def z660 : W := mkw 0xf97ba9c929906000 0xbfe5eea724a64180 0x017b81e001c0702a 0x8405ee07800701c0

def z661 : W := mkw 0x06845004962f86c8 0x401a11401258be1b 0xde8470000e3f8fd5 0x3b7a11c00038fe3f

def z662 : W := mkw 0x068c5636d6ffbed9 0x401a3158db5bfefb 0xfe847e1fffffffd5 0x7ffa11f87fffffff

def z663 : W := mkw 0x7fde8fff0df40d83 0x2dff7a3ffc37d036 0xffff8fff8ffc0ffe 0xf3fffe3ffe3ff03f

def z664 : W := mkw 0xdfe760000b024000 0x037f9d80002c0900 0x5ffff0000fc3f03f 0x3d7fffc0003f0fc0

def z665 : W := mkw 0x1039b0edbbdfff55 0x0040e6c3b6ef7ffd 0xf1fff1ffffffffff 0xffc7ffc7ffffffff

def z666 : W := mkw 0xc6a77000062b6000 0xc31a9dc00018ad80 0x5e87f0000e3ff017 0x3d7a1fc00038ffc0

def z667 : W := mkw 0x0000000082028240 0x0000000002080a09 0x900000000e038fc0 0x3a40000000380e3f

def z668 : W := mkw 0x04f9b4fdb4fdbe93 0x2413e6d3f6d3f6fa 0xf1fff1fff1fffe3f 0xefc7ffc7ffc7fff8

def z669 : W := mkw 0x0039b0cd309d2411 0x0000e6c334c27490 0x61fff1fff03c003f 0xc187ffc7ffc0f000

def z670 : W := mkw 0x100000000b024000 0x00400000002c0900 0x100000000fc3f000 0x3c400000003f0fc0

def z671 : W := mkw 0x7b168ffbeb42db44 0x1dec5a3fefad0b6d 0xff078fffffc3ffe6 0xfffc1e3fffff0fff

def z672 : W := mkw 0x2900090000000000 0x00a4002400000000 0x6f000fe000000020 0x81bc003f80000000

def z673 : W := mkw 0xadf16d9860000000 0x16b7c5b661800000 0x6ff87ffc70000039 0x81bfe1fff1c00000

def z674 : W := mkw 0x1dd8049c0db40483 0x247760127036d012 0x5ff8001c0ffc0038 0x317fe000703ff000

def z675 : W := mkw 0x0204020202020040 0x0008100808080801 0x0e000e000e0001c0 0x1038003800380007

def z676 : W := mkw 0xddeb70000db96000 0xe377adc00036e580 0x01fbf00001fc703b 0x0407efc00007f1c0

def z677 : W := mkw 0xffffffffffff8fcb 0x7ffffffffffffe3f 0xffffffffffff8fff 0xfbfffffffffffe3f

def z678 : W := mkw 0xffffffff6fff6d83 0xfffffffffdbffdb6 0xffffffffffffffff 0xffffffffffffffff

def z679 : W := mkw 0xeff7effbe0409a00 0x1fbfdfbfef810268 0xfffffffff1c3fe3f 0xefffffffffc70ff8

def z680 : W := mkw 0x7b3fabebabd2fb55 0x09ecfeafaeaf4bed 0xff7f8fe38fc3ffee 0xfffdfe3f8e3f0fff

def z681 : W := mkw 0xfffffffffdfdbf93 0x3ffffffffff7f6fe 0xffffffffffffffff 0xffffffffffffffff

def z682 : W := mkw 0x100800000db00000 0x204020000036c000 0x100000000ffc0000 0x30400000003ff000

def z683 : W := mkw 0x0039b0edb0ddbe11 0x0000e6c3b6c376f8 0xa0f871fff03c0e19 0xc283e1c7ffc0f038

def z684 : W := mkw 0x00001616d62f86c8 0x400000585b58be1b 0xb0000e1ffe3f8fc0 0x7ac000387ff8fe3f

def z685 : W := mkw 0x0031b0edb04dbe11 0x0000c6c3b6c136f8 0xa007f1fff003fe07 0xce801fc7ffc00ff8

def z686 : W := mkw 0x00001616d00d86c8 0x000000585b40361b 0xf0847e1ff03f8fd5 0x6bc211f87fc0fe3f

def z687 : W := mkw 0x06dc569ed6bf86cb 0x641b715a7b5afe1b 0xfefc7e1ffe3f8fdd 0x7bfbf1f87ff8fe3f

def z688 : W := mkw 0x3900092009400900 0x00e4002480250024 0x010001e001c00020 0x8004000780070000

def z689 : W := mkw 0xffff6dbc0df40d83 0x27fffdb6f037d036 0xfffffffc0ffc0fff 0xb3fffffff03ff03f

def z690 : W := mkw 0xdb6f20000b926000 0xa36dbc80002e4980 0x5f7f80000fc3f02e 0x3d7dfe00003f0fc0

def z691 : W := mkw 0x793bb9edb9ddff15 0x09e4eee7b6e777fc 0xf1fff1fff1fffe3f 0xefc7ffc7ffc7fff8

def z692 : W := mkw 0x0039b0edb6ffbed9 0x4000e6c3b6dbfefb 0xf1fff1ffffffffff 0xffc7ffc7ffffffff

def z693 : W := mkw 0x3d800d340d640d80 0x00f60034d0359036 0xff800ffc0ffc0ff0 0xb3fe003ff03ff03f

def z694 : W := mkw 0x00001004142d0488 0x400000401050b412 0x00000000003c0000 0x000000000000f000

def z695 : W := mkw 0x2694cfdb60000000 0x1c9a533f6d800000 0x6e847ffff0000015 0xc1ba11ffffc00000

def z696 : W := mkw 0xffc64d100f224182 0xe7ff1934403c8906 0x0e000e000e0001c0 0x1038003800380007

def z697 : W := mkw 0x001800a800d00801 0x00006002a0034020 0x017801e001c00028 0x8005e00780070000

def z698 : W := mkw 0x6b060b0200000000 0x09ac182c08000000 0x0e000e0000000000 0x0038003800000000

def z699 : W := mkw 0x0480041000000000 0x0012001040000000 0x6e800e1c00000010 0x01ba003870000000

def z700 : W := mkw 0xeb77ebcb60000000 0x1faddfaf2d800000 0x017ff1e3f000002f 0xc005ffc78fc00000

def z701 : W := mkw 0x395809ac0df40d83 0x24e56026b037d036 0x917801e00ffc0fe8 0xb245e007803ff03f

def z702 : W := mkw 0x001090edb04d9e11 0x00004243b6c13678 0xf08471fff03f8e15 0xebc211c7ffc0fe38

def z703 : W := mkw 0xeff76d9800000000 0x07bfddb660000000 0x6ffffffc0000003f 0x81bffffff0000000

def z704 : W := mkw 0x0000824360000000 0x180002090d800000 0x00000003f0000000 0x400000000fc00000

def z705 : W := mkw 0x6b068b4382028240 0x09ac1a2d0e080a09 0xff078fe38e038fe6 0xfbfc1e3f8e380e3f

def z706 : W := mkw 0xffffffff8fffffc7 0xeffffffffe3fffff 0xffffffff8fffffff 0xfffffffffe3fffff

def z707 : W := mkw 0x100810249fffff55 0xe0402040927ffffd 0x900000000fffffc0 0x3e400000003fffff

def z708 : W := mkw 0x0008102490ddbe11 0x00002040924376f8 0x80000000003c0e00 0x020000000000f038

def z709 : W := mkw 0x20108ffff0449fcc 0x1c80423fffc1127f 0xa0000ffff0000fc0 0xc280003fffc0003f

def z710 : W := mkw 0xfff7efdb6b024144 0x1fffdfbf6dac0905 0x7fffffffffc3f1ff 0xfdffffffffff0fc7

def z711 : W := mkw 0x001080ed80449e01 0x00004203b6011278 0xa00001ff80000e00 0xc2800007fe000038

def z712 : W := mkw 0x0490049c04240480 0x0012401270109012 0xfff80ffc0e3c0ff8 0xb3ffe03ff038f03f

def z713 : W := mkw 0xd22fe2676df40d83 0x3b48bf899db7d036 0x9007f003fffc0fc7 0x72401fc00ffff03f

def z714 : W := mkw 0xc6af700006bb6000 0xc31abdc0001aed80 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z715 : W := mkw 0x100810249fffdfcf 0x60402040927fff7f 0x900000000fffffc0 0x3e400000003fffff

def z716 : W := mkw 0x3dd80dbc5df40d8b 0x24f76036f177d036 0xfff80ffc7ffc0ff8 0xb3ffe03ff1fff03f

def z717 : W := mkw 0x797ba9e929d07917 0x2de5eea7a4a741e4 0x017b81e001c0702a 0x8405ee07800701c0

def z718 : W := mkw 0xffc64f124f224182 0xffff193c493c8906 0x0e000e000e0001c0 0x1038003800380007

def z719 : W := mkw 0x6fb7efdb60000000 0x09bedfbf6d800000 0x6ffffffff000003f 0xc1bfffffffc00000

def z720 : W := mkw 0x2031afdb60000000 0x1c80c6bf6d800000 0x20f87ffff0000019 0xc083e1ffffc00000

def z721 : W := mkw 0x0480041404240480 0x0012001050109012 0xfe847e1ffe3c0fd5 0x73fa11f87ff8f03f

def z722 : W := mkw 0xe973b9cdb62f86c8 0x5fa5cee736d8be1b 0x917b81e00e3f8fea 0xba45ee078038fe3f

def z723 : W := mkw 0x20108ffff0449fdb 0x0480423fffc1127f 0xa0000ffff0000fc0 0xc280003fffc0003f

def z724 : W := mkw 0xffc64f124f2241cc 0x5fff193c493c8907 0x0e000e000e0001c0 0x1038003800380007

def z725 : W := mkw 0xcff7e2cb60000000 0x1b3fdf8b2d800000 0x6ffff1fff000003f 0xc1bfffc7ffc00000

def z726 : W := mkw 0xefef7f1240992000 0x1fbfbdfc49026480 0x5ffffe0001fff03f 0x2d7ffff80007ffc0

def z727 : W := mkw 0x001080edb0449e11 0x00004203b6c11278 0x800001e000000e00 0x8200000780000038

def z728 : W := mkw 0xefce5f36d0ddbe11 0x1fbf397cdb4376f8 0x9e000e0001fffe00 0x2e7800380007fff8

def z729 : W := mkw 0x06845616d62fb6d8 0x401a11585b58bedb 0xfe847e1ffe3fffd5 0x7ffa11f87ff8ffff

def z730 : W := mkw 0x0000806180409a00 0x0000020186010268 0xff078fe38fc3ffe6 0xfffc1e3f8e3f0fff

def z731 : W := mkw 0xdb6f70000fbb6000 0xe36dbdc0003eed80 0x117ff0000ffff02f 0x3c45ffc0003fffc0

def z732 : W := mkw 0xeff7edd920000000 0x07bfdfb764800000 0x6ffffffff000003f 0xc1bfffffffc00000

def z733 : W := mkw 0xc6865616d62fc6c8 0xc31a19585b58bf1b 0xfe847e1ffe3f8fd5 0x7bfa11f87ff8fe3f

def z734 : W := mkw 0xcff7e4d960000000 0x173fdf9365800000 0x6ffff1fff000003f 0xc1bfffc7ffc00000

def z735 : W := mkw 0x001800ac00d40c01 0x00006002b0035030 0xfff80ffc0ffc0ff8 0xb3ffe03ff03ff03f

def z736 : W := mkw 0xd96b2616d994e6c8 0xa365ac985b66539b 0xa17b8e1ff1c07fea 0x4685ee387fc701ff

def z737 : W := mkw 0x84e9700000992000 0x0213a5c000026480 0x51fff00001fff03f 0x2d47ffc00007ffc0

def z738 : W := mkw 0x3dd809ac0df40d01 0x20f76026b037d034 0xfff80ffc0ffc0ff8 0xb3ffe03ff03ff03f

def z739 : W := mkw 0xffef7f124fbb6000 0xffffbdfc493eed80 0x7ffffe1ffffff03f 0x7dfffff87fffffc0

def z740 : W := mkw 0x7b37abcb2b024144 0x09ecdeaf2cac0905 0x6ffffffffe0001ff 0xd1bffffffff80007

def z741 : W := mkw 0xeff7efdb64200000 0x1fbfdfbf6d908000 0x7ffffffffe3c003f 0xf1fffffffff8f000

def z742 : W := mkw 0x7d82dd755d6d5d8c 0x49f60b75d575b576 0x0183f1fc71fc7033 0x84060fc7f1c7f1c0

def z743 : W := mkw 0x3dc809240df40d83 0x20f720249037d036 0xfff80fe00ffc0ff8 0xb3ffe03f803ff03f

def z744 : W := mkw 0x3de1bd51bd29b392 0x24f786f546f4a6ce 0x0e07fe03fe03f1c7 0x5c381ff80ff80fc7

def z745 : W := mkw 0x3900092009400900 0x00e4002480250024 0xff078fe00fc3ffe6 0xbffc1e3f803f0fff

def z746 : W := mkw 0x04f9349c04bd2483 0x2413e4d27012f492 0x00f8701c003c0019 0x0003e1c07000f000

def z747 : W := mkw 0x3dd80dbc0df40d83 0x24f76036f037d036 0xfffc7ffffffc0ffd 0xf3fff1fffffff03f

def z748 : W := mkw 0x120482638b42db44 0x004812098e2d0b6d 0xff078fe38fc3ffe6 0xfffc1e3f8e3f0fff

def z749 : W := mkw 0xeff7efdb64200082 0x3fbfdfbf6d908002 0x6ffffffff000003f 0xc1bfffffffc00000

def z750 : W := mkw 0xdff7e0c92f224000 0xe37fdf8324bc8900 0x6ffff1fffe00003f 0xd1bfffc7fff80000

def z751 : W := mkw 0x30189fdb6fbb6000 0xfcc0627f6dbeed80 0x30000ffffffff000 0xfcc0003fffffffc0

def z752 : W := mkw 0xeff7efdb60000000 0x1fbfdfbf6d800000 0x2ef87ffff0000019 0xc0bbe1ffffc00000

def z753 : W := mkw 0x0008102490ddbf93 0x00002040924376fe 0x9000000001ffffc0 0x2e4000000007ffff

def z754 : W := mkw 0x7dda0dbc0df44d87 0x2df76836f037d136 0xfff80ffc0ffc0ff8 0xb3ffe03ff03ff03f

def z755 : W := mkw 0x1dc800000db00000 0x207720000036c000 0x5fff80000ffff03e 0x3d7ffe00003fffc0

def z756 : W := mkw 0x86c45616d62f86c8 0xe21b11585b58be1b 0xfe847e1ffe3f8fd5 0x7bfa11f87ff8fe3f

def z757 : W := mkw 0xfff7efdb6f224182 0xffffdfbf6dbc8906 0x6ffffffffe0001ff 0xd1bffffffff80007

def z758 : W := mkw 0x06845616d62f86c8 0x401a11585b58be1b 0xae807e1ffe3c0fd1 0x52ba01f87ff8f03f

def z759 : W := mkw 0xeff7efdb60005004 0x1fbfdfbf6d800140 0x6ffffffff000703f 0xc5bfffffffc001c0

def z760 : W := mkw 0xfff7efdb6f2241cc 0x5fffdfbf6dbc8907 0x6ffffffffe0001ff 0xd1bffffffff80007

def z761 : W := mkw 0xbdd84dbc0df40d83 0xe6f76136f037d036 0xfff80ffc0ffc0ff8 0xb3ffe03ff03ff03f

def z762 : W := mkw 0xc22f700000992000 0x0308bdc000026480 0x51fff00001fff03f 0x2d47ffc00007ffc0

def z763 : W := mkw 0x0039b0e9a0d9ba00 0x0000e6c3a68366e8 0xf1fff1fff1fffe3f 0xefc7ffc7ffc7fff8

def z764 : W := mkw 0xcfef7000029b6000 0xc33fbdc0000a6d80 0x5ffff00001fff03f 0x2d7fffc00007ffc0

def z765 : W := mkw 0xdfd6c0edbf66de11 0xe37f5b03b6fd9b78 0xae0001fffe000e00 0xd2b80007fff80038

def z766 : W := mkw 0xe2377dbc024f6d83 0xc788ddf6f0093db6 0xa007fffc0003ffc7 0x8e801ffff0000fff

def z767 : W := mkw 0x7b0609208b42db44 0x01ec1824822d0b6d 0xff078fe00fc3ffe6 0xbffc1e3f803f0fff

def z768 : W := mkw 0xeff7efdb62020048 0x5fbfdfbf6d880801 0x6ffffffff000003f 0xc1bfffffffc00000

def z769 : W := mkw 0x7b3f3b8e3b9f6555 0x09ecfcee38ee7d95 0x0ef87e1c7e3c01d9 0x103be1f871f8f007

def z770 : W := mkw 0xcff7e6db60000000 0x033fdf9b6d800000 0x6ffffffff000003f 0xc1bfffffffc00000

def z771 : W := mkw 0xffef7f124fbb60c8 0xffffbdfc493eed83 0x5ffffe000ffff1ff 0x3d7ffff8003fffc7

def z772 : W := mkw 0x8031e0c960000000 0x1200c78325800000 0x61fff1fff000003f 0xc187ffc7ffc00000

def z773 : W := mkw 0x39180dbc09d40d83 0x04e46036f0275036 0xfff80ffc0ffc0ff8 0xb3ffe03ff03ff03f

def z774 : W := mkw 0x94f164b8eb42db44 0x1653c592e3ad0b6d 0x90f8701c7fc3ffd9 0x3e43e1c071ff0fff

def z775 : W := mkw 0xedf3add920000000 0x1fb7ceb764800000 0x6ffffffff000003f 0xc1bfffffffc00000

def z776 : W := mkw 0x0039b0cdb09da600 0x0000e6c336c27698 0xf1fff1fff1fffe3f 0xefc7ffc7ffc7fff8

def z777 : W := mkw 0xeff7efdb60003010 0x1fbfdfbf6d8000c0 0x6ffffffff000703f 0xc5bfffffffc001c0

def z778 : W := mkw 0x1de930000fbb6000 0xe077a4c0003eed80 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z779 : W := mkw 0x1008102499ddfe11 0xa0402040926777f8 0x9000000001fffe00 0x2e4000000007fff8

def z780 : W := mkw 0xefd64f9a40000000 0x1fbf593e69000000 0x6ffc7ffff000003d 0xc1bff1ffffc00000

def z781 : W := mkw 0x84f9749c34bd2493 0xe613e5d270d2f492 0x00f8701c703c0019 0x0003e1c071c0f000

def z782 : W := mkw 0xc227f243b20bf254 0xcb089fc90ec82fc9 0x0007f003f003f007 0x4c001fc00fc00fc0

def z783 : W := mkw 0x0008102492dfbe51 0x00002040924b7ef9 0x900000000fffffc0 0x3e400000003fffff

def z784 : W := mkw 0x22048b6382429b44 0x0888122d8e090a6d 0xff078fe38fc3ffe6 0xfffc1e3f8e3f0fff

def z785 : W := mkw 0x06bde6fb66f238d9 0x401af79bed9bc8e3 0x0f7b8fe00fc071ea 0x943dee3f803f01c7

def z786 : W := mkw 0x201089edb0449f13 0x04804227b6c1127c 0xa00001fff0000e00 0xc2800007ffc00038

def z787 : W := mkw 0x001080edb0449e11 0x00004203b6c11278 0xe08471fff0000e15 0xc38211c7ffc00038

def z788 : W := mkw 0xf97ba9e929d06903 0xbfe5eea7a4a741a4 0x017b81e001c0702a 0x8405ee07800701c0

def z789 : W := mkw 0x100810249ffffed9 0xe0402040927ffffb 0x900000000fffffc0 0x3e400000003fffff

def z790 : W := mkw 0x0039b0cd309d2411 0x0000e6c334c27490 0x71fff1fff1fff03f 0xedc7ffc7ffc7ffc0

def z791 : W := mkw 0x46de86df86b6d6c7 0x2d1b7a1b7e1adb5b 0x00ff801f803ff01e 0x4c03fe007e00ffc0

def z792 : W := mkw 0x100810249fffffd7 0x20402040927fffff 0x900000000fffffc0 0x3e400000003fffff

def z793 : W := mkw 0x0225f243f20b8248 0x400897c90fc82e09 0x0007f003f0038007 0x48001fc00fc00e00

def z794 : W := mkw 0x3dd80dbc0df40d83 0x24f76036f037d036 0xffff8ffc0ffffffe 0xbffffe3ff03fffff

def z795 : W := mkw 0x7b068b638b42db44 0x09ec1a2d8e2d0b6d 0xff87ffffffc3fff7 0xfffe1fffffff0fff

def z796 : W := mkw 0x0029b065b0ddbe11 0x0000a6c196c376f8 0x9003800001fffe02 0x2e400e000007fff8

def z797 : W := mkw 0x0008102494fdbe11 0xe00020409253f6f8 0x9000000001fffe00 0x2e4000000007fff8

def z798 : W := mkw 0x04d804bc04f40c83 0x24136012f013d032 0xfff80ffc0ffc0ff8 0xb3ffe03ff03ff03f

def z799 : W := mkw 0x022d3000029b2000 0x0008b4c0000a6c80 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z800 : W := mkw 0xfb468b638b42db44 0xabed1a2d8e2d0b6d 0xff078fe38fc3ffe6 0xfffc1e3f8e3f0fff

def z801 : W := mkw 0x0235a2cb20000000 0x0008d68b2c800000 0x6ffffffff000003f 0xc1bfffffffc00000

def z802 : W := mkw 0xdfef74104fbb6088 0xe37fbdd0413eed82 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z803 : W := mkw 0x02041206962f86c8 0x400810481a58be1b 0xfe847e1ffe3f8fd5 0x7bfa11f87ff8fe3f

def z804 : W := mkw 0x420682638242da44 0x09081a098e090b69 0xff078fe38fc3ffe6 0xfffc1e3f8e3f0fff

def z805 : W := mkw 0xddeb30000db96000 0xa377acc00036e580 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z806 : W := mkw 0x4b2f300000992000 0x012cbcc000026480 0x5ffff00001fff03f 0x2d7fffc00007ffc0

def z807 : W := mkw 0xffc64f124f2241c6 0x3fff193c493c8907 0x0e000e000e0001c0 0x1038003800380007

def z808 : W := mkw 0x8071a0c920000000 0x1601c68324800000 0x61fff1fff000003f 0xc187ffc7ffc00000

def z809 : W := mkw 0xeb77abcb20000000 0x1faddeaf2c800000 0x6ffffffff000003f 0xc1bfffffffc00000

def z810 : W := mkw 0x3dc80d300df00982 0x24f72034c037c026 0xfff80fe00ffc0ff8 0xb3ffe03f803ff03f

def z811 : W := mkw 0x001890ed90dd9e01 0x00006243b6437678 0xf1fff1fff1fffe3f 0xefc7ffc7ffc7fff8

def z812 : W := mkw 0x3dd809a80df00903 0x24f76026a037c024 0xfff80fe00ffc0ff8 0xb3ffe03f803ff03f

def z813 : W := mkw 0x04f1a4d920000000 0x0413c69364800000 0x61fff1fff000003f 0xc187ffc7ffc00000

def z814 : W := mkw 0x06845612c62b8240 0x401a11584b18ae09 0xfe847e1ffe3f8fd5 0x7bfa11f87ff8fe3f

def z815 : W := mkw 0x2df1afdb60000000 0x1cb7c6bf6d800000 0x6ffffffff000003f 0xc1bfffffffc00000

def z816 : W := mkw 0x0008102492dffe11 0xc0002040924b7ff8 0x9000000001fffe00 0x2e4000000007fff8

def z817 : W := mkw 0xf97ba9e929d07913 0xa7e5eea7a4a741e4 0x017b81e001c0702a 0x8405ee07800701c0

def z818 : W := mkw 0xe6f7efdb60000000 0x1f9bdfbf6d800000 0x20fffffff000001f 0xc083ffffffc00000

def z819 : W := mkw 0x0039a0eda0d49e01 0x0000e683b6835278 0xf1fff1fff1fffe3f 0xefc7ffc7ffc7fff8

def z820 : W := mkw 0xeff7efdb64200080 0x1fbfdfbf6d908002 0x6ffffffffe0001ff 0xd1bffffffff80007

def z821 : W := mkw 0x1008102499ddbf13 0x20402040926776fc 0x9000000001fffe00 0x2e4000000007fff8

def z822 : W := mkw 0x5b37a0c92b024000 0x016cde8324ac0900 0x7ffff1ffffc3f03f 0xfdffffc7ffff0fc0

def z823 : W := mkw 0x001084fdb0449e91 0x00004213f6c1127a 0xa0000ffff0000fc0 0xc280003fffc0003f

def z824 : W := mkw 0xf97ba9e929d07915 0x1fe5eea7a4a741e4 0x017b81e001c0702a 0x8405ee07800701c0

def z825 : W := mkw 0x3908092009d00900 0x00e4202480274024 0xfff80fe00ffc0ff8 0xb3ffe03f803ff03f

def z826 : W := mkw 0xffc64f124f2241cc 0xebff193c493c8907 0x0e000e000e0001c0 0x1038003800380007

def z827 : W := mkw 0xfff7efdb6f2241c6 0x3fffdfbf6dbc8907 0x6ffffffffe0001ff 0xd1bffffffff80007

def z828 : W := mkw 0xa4e9fb6384f9bb44 0xea93a7ed8e13e6ed 0xa0f87fe3803c0fd9 0xc283e1ff8e00f03f

def z829 : W := mkw 0xdfef74100fbb6082 0xe77fbdd0403eed82 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z830 : W := mkw 0xe237efdb60000000 0x1f88dfbf6d800000 0x61fffffff000003f 0xc187ffffffc00000

def z831 : W := mkw 0x7b068b438b02c240 0x09ec1a2d0e2c0b09 0xff078fe38fc3ffe6 0xfffc1e3f8e3f0fff

def z832 : W := mkw 0xd6ef70000fbb6000 0xe35bbdc0003eed80 0x10fff0000ffff01f 0x3c43ffc0003fffc0

def z833 : W := mkw 0x001080edb0449f93 0x00004203b6c1127e 0xa00001fff0000fc0 0xc2800007ffc0003f

def z834 : W := mkw 0xdfef70003fbb6010 0xe37fbdc000feed80 0x5ffff0007ffff03f 0x3d7fffc001ffffc0

def z835 : W := mkw 0x7b060b228b42cb40 0x01ec182c8a2d0b2d 0xff078fe38fc3ffe6 0xfffc1e3f8e3f0fff

def z836 : W := mkw 0xdfef70000fbb6000 0xe37fbdc0003eed80 0x1f7b80000ffff02a 0x3c7dee00003fffc0

def z837 : W := mkw 0x84f9749c74bd2499 0xe213e5d271d2f492 0x00f8701c703c0019 0x0003e1c071c0f000

def z838 : W := mkw 0x0031a0c920000000 0x0000c68324800000 0x71fff1fff1c3f03f 0xedc7ffc7ffc70fc0

def z839 : W := mkw 0xfff7efdb6f224000 0xffffdfbf6dbc8900 0x7fffffffffc3f03f 0xfdffffffffff0fc0

def z840 : W := mkw 0xefd6cffff0449e11 0x1fbf5b3fffc11278 0xae000ffff0000e00 0xc2b8003fffc00038

def z841 : W := mkw 0x100810249fffbfdb 0x60402040927ffeff 0x900000000fffffc0 0x3e400000003fffff

def z842 : W := mkw 0x7b2f3b020b9b6144 0x09ecbcec082e6d85 0x5ffffe000ffff1ff 0x3d7ffff8003fffc7

def z843 : W := mkw 0x04b1a4d920000000 0x0012c69364800000 0x6ffffffff000003f 0xc1bfffffffc00000

def z844 : W := mkw 0xeff7efdb62020000 0x1fbfdfbf6d880800 0x7ffffffffe03803f 0xf9fffffffff80e00

def z845 : W := mkw 0x3dd80dbc3df40d93 0x24f76036f0f7d036 0xfff80ffc7ffc0ff8 0xb3ffe03ff1fff03f

def z846 : W := mkw 0x0008102490ddbf55 0x00002040924376fd 0x9000000001ffffc0 0x2e4000000007ffff

def z847 : W := mkw 0x1dd804bc0df40c81 0x20776012f037d032 0xfff80ffc0ffc0ff8 0xb3ffe03ff03ff03f

def z848 : W := mkw 0x7b06cb63cb42db44 0x09ec1b2d8f2d0b6d 0xff07ffe3ffc3ffe7 0xfffc1fff8fff0fff

def z849 : W := mkw 0x3dd84dbc4df40d83 0x24f76136f137d036 0xfff87ffc7ffc0ff9 0xb3ffe1fff1fff03f

def z850 : W := mkw 0xfff7efdb69004000 0xbfffdfbf6da40100 0x6ffffffff000003f 0xc1bfffffffc00000

def z851 : W := mkw 0xeff7efdb600000c8 0x1fbfdfbf6d800003 0x6ffffffff00001ff 0xc1bfffffffc00007

def z852 : W := mkw 0xdfef72020fbb6044 0xeb7fbdc8083eed81 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z853 : W := mkw 0xeff7e9c920000000 0x1fbfdfa724800000 0x6ffff1fff000003f 0xc1bfffc7ffc00000

def z854 : W := mkw 0xaff56f9a60000000 0x16bfd5be69800000 0x6ffc7ffff000003d 0xc1bff1ffffc00000

def z855 : W := mkw 0x0029b06590ddbe00 0x0000a6c1964376f8 0xf1fff1fff1fffe3f 0xefc7ffc7ffc7fff8

def z856 : W := mkw 0x592b300009996000 0x0164acc000266580 0x51fff00001fff03f 0x2d47ffc00007ffc0

def z857 : W := mkw 0x02045206d20f8648 0x400811481b483e19 0xfe847e1ffe3f8fd5 0x7bfa11f87ff8fe3f

def z858 : W := mkw 0x24980dbc04f40d83 0x04926036f013d036 0xfff80ffc0ffc0ff8 0xb3ffe03ff03ff03f

def z859 : W := mkw 0xfb06cb63cb42db44 0x1bec1b2d8f2d0b6d 0xff078fe38fc3ffe6 0xfffc1e3f8e3f0fff

def z860 : W := mkw 0xedf3edd960000000 0x1fb7cfb765800000 0x61fff1fff000003f 0xc187ffc7ffc00000

def z861 : W := mkw 0xc6865616d62f86c8 0x5b1a19585b58be1b 0xfe847e1ffe3f8fd5 0x7bfa11f87ff8fe3f

def z862 : W := mkw 0xdfce40000fb24000 0xe37f3900003ec900 0x5fff80000ffff03e 0x3d7ffe00003fffc0

def z863 : W := mkw 0xa4f1efdb60000000 0x1e93c7bf6d800000 0x61fffffff000003f 0xc187ffffffc00000

def z864 : W := mkw 0x001080edb0449ed9 0x00004203b6c1127b 0xa00001fff0000fc0 0xc2800007ffc0003f

def z865 : W := mkw 0xeb77efdb60000000 0x1faddfbf6d800000 0x217ffffff000002f 0xc085ffffffc00000

def z866 : W := mkw 0x1029300009996000 0xa040a4c000266580 0x51fff00001fff03f 0x2d47ffc00007ffc0

def z867 : W := mkw 0xeff7efdb60000000 0x1fbfdfbf6d800000 0x7ffffffff1c3f03f 0xedffffffffc70fc0

def z868 : W := mkw 0xeff7ebcb20000000 0x0bbfdfaf2c800000 0x6ffffffff000003f 0xc1bfffffffc00000

def z869 : W := mkw 0x4227b243820bf244 0x09089ec90e082fc9 0x0007f0038003f007 0x4c001fc00e000fc0

def z870 : W := mkw 0xdfef72020fbb6040 0xe37fbdc8083eed81 0x5ffffe000ffff1ff 0x3d7ffff8003fffc7

def z871 : W := mkw 0x04801616d42d86c8 0x001200585b50b61b 0xfe847e1ffe3f8fd5 0x7bfa11f87ff8fe3f

def z872 : W := mkw 0x06845616d62fd6cc 0x401a11585b58bf5b 0xfe847e1ffe3fffd5 0x7ffa11f87ff8ffff

def z873 : W := mkw 0x3b5c5baadbdb8b4b 0x64ed716eab6f6e2d 0x017c71e3f1c3802d 0xc805f1c78fc70e00

def z874 : W := mkw 0x8029700000992000 0xc200a5c000026480 0x51fff00001fff03f 0x2d47ffc00007ffc0

def z875 : W := mkw 0x84f9749c54bd248b 0xe613e5d27152f492 0x00f8701c703c0019 0x0003e1c071c0f000

def z876 : W := mkw 0xc227f243d20bf24c 0xcb089fc90f482fc9 0x0007f003f003f007 0x4c001fc00fc00fc0

def z877 : W := mkw 0xeff7efdb66220000 0x5fbfdfbf6d988800 0x6ffffffffe00003f 0xd1bffffffff80000

def z878 : W := mkw 0x06c45616d62f86ca 0x641b11585b58be1b 0xfe847e1ffe3f8fd5 0x7bfa11f87ff8fe3f

def z879 : W := mkw 0x84f1e4d960000000 0x1613c79365800000 0x20f871fff0000019 0xc083e1c7ffc00000

def z880 : W := mkw 0xdb6f30000fbb6000 0xe36dbcc0003eed80 0x5f7f80000ffff02e 0x3d7dfe00003fffc0

def z881 : W := mkw 0x94e970000fbb6000 0xe253a5c0003eed80 0x51fff0000ffff03f 0x3d47ffc0003fffc0

def z882 : W := mkw 0x395809ac0df40d83 0x24e56026b037d036 0xff780fe00ffc0fe8 0xb3fde03f803ff03f

def z883 : W := mkw 0x100810249dfdbe11 0x204020409277f6f8 0x900000000ffffe00 0x3e400000003ffff8

def z884 : W := mkw 0x1fed70000fbb2000 0x607fb5c0003eec80 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z885 : W := mkw 0x7fce0f120fb241c6 0x2dff383c483ec907 0x5fff8e000ffff1fe 0x3d7ffe38003fffc7

def z886 : W := mkw 0x3dd00dbc0d640d80 0x04f74036f0359036 0xfff80ffc0ffc0ff8 0xb3ffe03ff03ff03f

def z887 : W := mkw 0x06845616542d0488 0x401a11585950b412 0xfe847e1ffe3c0fd5 0x73fa11f87ff8f03f

def z888 : W := mkw 0x06844616d42486c8 0x001a11185b50921b 0xfe847e1ffe3c0fd5 0x73fa11f87ff8f03f

def z889 : W := mkw 0x001084fdf0449e99 0x00004213f7c1127a 0xa00001fff0000e00 0xc2800007ffc00038

def z890 : W := mkw 0x0694c6fff6669ed9 0x401a531bffd99a7b 0xae000ffffe000fc0 0xd2b8003ffff8003f

def z891 : W := mkw 0x86ed700006bb2000 0xe21bb5c0001aec80 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z892 : W := mkw 0x06841616962f86c0 0x001a10585a58be1b 0xfe847e1ffe3f8fd5 0x7bfa11f87ff8fe3f

def z893 : W := mkw 0xdfef70000fbb6000 0xe37fbdc0003eed80 0x01fff00001fff03f 0x0c07ffc00007ffc0

def z894 : W := mkw 0x7b06cb63cb42db4c 0x49ec1b2d8f2d0b6d 0xff078fe38fc3ffe6 0xfffc1e3f8e3f0fff

def z895 : W := mkw 0x6ff7afdb20000000 0x0dbfdebf6c800000 0x6ffffffff000003f 0xc1bfffffffc00000

def z896 : W := mkw 0xdfef70000b9b6000 0x037fbdc0002e6d80 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z897 : W := mkw 0x2971a9c920000000 0x04a5c6a724800000 0x61fff1fff000003f 0xc187ffc7ffc00000

def z898 : W := mkw 0x20108ffff0449fdd 0x0880423fffc1127f 0xa0000ffff0000fc0 0xc280003fffc0003f

def z899 : W := mkw 0xd22f70000fbb6000 0xe348bdc0003eed80 0x51fff0000ffff03f 0x3d47ffc0003fffc0

def z900 : W := mkw 0xbdd84dbc4df40d83 0x36f76136f137d036 0xfff80ffc0ffc0ff8 0xb3ffe03ff03ff03f

def z901 : W := mkw 0x100810249fffffcc 0xe0402040927fffff 0x900000000fffffc0 0x3e400000003fffff

def z902 : W := mkw 0x2dd00dbc04640d83 0x04b74036f0119036 0xfff80ffc0e3c0ff8 0xb3ffe03ff038f03f

def z903 : W := mkw 0x06844616462604c8 0x401a111859189813 0xfe847e1ffe3c0fd5 0x73fa11f87ff8f03f

def z904 : W := mkw 0xeff7efdb60000000 0x1fbfdfbf6d800000 0x01fff1fff000003f 0xc007ffc7ffc00000

def z905 : W := mkw 0xddeb70000fbb6000 0xe377adc0003eed80 0x11fbf0000ffff03b 0x3c47efc0003fffc0

def z906 : W := mkw 0xeff7efdb62024000 0x1fbfdfbf6d880900 0x6ffffffff003f03f 0xcdbfffffffc00fc0

def z907 : W := mkw 0x0031a0c920000000 0x0000c68324800000 0x20f871fff0000019 0xc083e1c7ffc00000

def z908 : W := mkw 0x0008102492dfbe59 0x40002040924b7ef9 0x9000000001fffe00 0x2e4000000007fff8

def z909 : W := mkw 0x0008102490ddbed9 0x00002040924376fb 0x9000000001ffffc0 0x2e4000000007ffff

def z910 : W := mkw 0xffef7f120fbb61c6 0xefffbdfc483eed87 0x5ffffe000ffff1ff 0x3d7ffff8003fffc7

def z911 : W := mkw 0xadf1efdb60000000 0x1eb7c7bf6d800000 0x6ff87ffff0000039 0xc1bfe1ffffc00000

def z912 : W := mkw 0xdfef70000fbb60c8 0xe37fbdc0003eed83 0x5ffff0000ffff1ff 0x3d7fffc0003fffc7

def z913 : W := mkw 0x0039b0e920d93811 0x0000e6c3a48364e0 0x71fff1fff1fff03f 0xedc7ffc7ffc7ffc0

def z914 : W := mkw 0x4237a2cb20000000 0x0908de8b2c800000 0x61fff1fff000003f 0xc187ffc7ffc00000

def z915 : W := mkw 0x20108ffff0449f55 0x1c80423fffc1127d 0xa0000ffff0000fc0 0xc280003fffc0003f

def z916 : W := mkw 0xcfef700006bb2000 0x433fbdc0001aec80 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z917 : W := mkw 0x0031a0c920003010 0x0000c683248000c0 0x61fff1fff000703f 0xc587ffc7ffc001c0

def z918 : W := mkw 0xdfef72024fbb6000 0xe37fbdc8093eed80 0x5ffff003fffff03f 0x7d7fffc00fffffc0

def z919 : W := mkw 0x6b068b6382429a40 0x09ac1a2d8e090a69 0xff078fe38fc3ffe6 0xfffc1e3f8e3f0fff

def z920 : W := mkw 0x84f9749c74bd2493 0x3613e5d271d2f492 0x00f8701c703c0019 0x0003e1c071c0f000

def z921 : W := mkw 0xc227f243f20bf254 0x1b089fc90fc82fc9 0x0007f003f003f007 0x4c001fc00fc00fc0

def z922 : W := mkw 0xeff7efdb60006000 0x9fbfdfbf6d800180 0x6ffffffff000703f 0xc5bfffffffc001c0

def z923 : W := mkw 0x003930ac90ddae01 0x0000e4c2b24376b8 0xf1fff1fff1fffe3f 0xefc7ffc7ffc7fff8

def z924 : W := mkw 0x790289618940db04 0x09e40a258625036c 0xff078fe38fc3ffe6 0xfffc1e3f8e3f0fff

def z925 : W := mkw 0x0008102494fdbe91 0x000020409253f6fa 0x900000000fffffc0 0x3e400000003fffff

def z926 : W := mkw 0x7b468b638b42db46 0x2ded1a2d8e2d0b6d 0xff078fe38fc3ffe6 0xfffc1e3f8e3f0fff

def z927 : W := mkw 0xdb6f30000b9b6000 0xa36dbcc0002e6d80 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z928 : W := mkw 0x04a9700004b92000 0x4012a5c00012e480 0x51fff00001fff03f 0x2d47ffc00007ffc0

def z929 : W := mkw 0x84f9749c74bd2488 0xf613e5d271d2f492 0x00f8701c703c0019 0x0003e1c071c0f000

def z930 : W := mkw 0xffc64f124f2240c8 0xffff193c493c8903 0x0e000e000e0001c0 0x1038003800380007

def z931 : W := mkw 0x001080edb0449f55 0x00004203b6c1127d 0xa00001fff0000fc0 0xc2800007ffc0003f

def z932 : W := mkw 0x0029300004b92000 0xe000a4c00012e480 0x51fff00001fff03f 0x2d47ffc00007ffc0

def z933 : W := mkw 0xeff7efdb64200000 0xffbfdfbf6d908000 0x6ffffffff000003f 0xc1bfffffffc00000

def z934 : W := mkw 0xffef7f124fbb61ca 0xe7ffbdfc493eed87 0x5ffffe000ffff1ff 0x3d7ffff8003fffc7

def z935 : W := mkw 0xdfef700009996000 0xa37fbdc000266580 0x5ffff00001fff03f 0x2d7fffc00007ffc0

def z936 : W := mkw 0x7b0689610b425904 0x09ec1a25842d0964 0xff078fe00fc3ffe6 0xbffc1e3f803f0fff

def z937 : W := mkw 0xffef79000fbb6102 0xe7ffbde4003eed84 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z938 : W := mkw 0xd96b30000fbb6000 0xe365acc0003eed80 0x51fff0000ffff03f 0x3d47ffc0003fffc0

def z939 : W := mkw 0x06845616d20f8640 0x001a11585b483e19 0xfe847e1ffe3f8fd5 0x7bfa11f87ff8fe3f

def z940 : W := mkw 0x3dd80dbc0df45d87 0x24f76036f037d176 0xfff80ffc0ffc7ff8 0xb7ffe03ff03ff1ff

def z941 : W := mkw 0x7fd68fff8f66dfc7 0x2dff5a3ffe3d9b7f 0xae000fff8e000fc0 0xd2b8003ffe38003f

def z942 : W := mkw 0x4227f243f20bf25c 0x49089fc90fc82fc9 0x0007f003f003f007 0x4c001fc00fc00fc0

def z943 : W := mkw 0x20108ffff0449f93 0x1c80423fffc1127e 0xa0000ffff0000fc0 0xc280003fffc0003f

def z944 : W := mkw 0x06845616d62fe6c8 0xc01a11585b58bf9b 0xfe847e1ffe3fffd5 0x7ffa11f87ff8ffff

def z945 : W := mkw 0xf97ba9e929d07904 0xbfe5eea7a4a741e4 0x017b81e001c0702a 0x8405ee07800701c0

def z946 : W := mkw 0x20108fffe0449fc7 0x1c80423fff81127f 0xa0000ffff0000fc0 0xc280003fffc0003f

def z947 : W := mkw 0xddeb70000db96000 0xe377adc00036e580 0x51fff00001fff03f 0x2d47ffc00007ffc0

def z948 : W := mkw 0x6933a9c920000000 0x09a4cea724800000 0x61fff1fff000003f 0xc187ffc7ffc00000

def z949 : W := mkw 0x06845414962f8680 0x401a11505258be1a 0xfe847e1ffe3f8fd5 0x7bfa11f87ff8fe3f

def z950 : W := mkw 0xeff7efdb62024000 0xdfbfdfbf6d880900 0x6ffffffff000003f 0xc1bfffffffc00000

def z951 : W := mkw 0xedf3efdb60000000 0x1fb7cfbf6d800000 0x21fbfffff000003b 0xc087efffffc00000

def z952 : W := mkw 0xfff7efdb6f2240c8 0xffffdfbf6dbc8903 0x6ffffffffe0001ff 0xd1bffffffff80007

def z953 : W := mkw 0xe973afdb60000000 0x1fa5cebf6d800000 0x61fffffff000003f 0xc187ffffffc00000

def z954 : W := mkw 0xd96b300009996000 0xa365acc000266580 0x117b800001fff02a 0x2c45ee000007ffc0

def z955 : W := mkw 0xcfef700004b92000 0xe33fbdc00012e480 0x5ffff00001fff03f 0x2d7fffc00007ffc0

def z956 : W := mkw 0xdfef70000fbb6000 0xe37fbdc0003eed80 0x7ffff01ffffff03f 0x7dffffc07fffffc0

def z957 : W := mkw 0x0031b0edb04d9e00 0x0000c6c3b6c13678 0xf1fff1fff1fffe3f 0xefc7ffc7ffc7fff8

def z958 : W := mkw 0x201089edb0449f11 0x00804227b6c1127c 0xa0000ffff0000fc0 0xc280003fffc0003f

def z959 : W := mkw 0xfff7efdb69000102 0x3fffdfbf6da40004 0x6ffffffff000003f 0xc1bfffffffc00000

def z960 : W := mkw 0x3dd08dfdbd649f93 0x24f74237f6f5927e 0xae000ffffe000fc0 0xd2b8003ffff8003f

def z961 : W := mkw 0x3d980dbc0df40d81 0x00f66036f037d036 0xfff80ffc0ffc0ff8 0xb3ffe03ff03ff03f

def z962 : W := mkw 0x1929300009992000 0x0064a4c000266480 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z963 : W := mkw 0x0039b0c9b099b210 0x0000e6c326c266c8 0x71fff1fff1fff03f 0xedc7ffc7ffc7ffc0

def z964 : W := mkw 0xffef7f124fbb6144 0xffffbdfc493eed85 0x5ffffe000ffff1ff 0x3d7ffff8003fffc7

def z965 : W := mkw 0xeff7efdb60000000 0x1fbfdfbf6d800000 0xfffffffffe000fff 0xf3fffffffff8003f

def z966 : W := mkw 0x0029300000992000 0x0000a4c000026480 0x71fff01ff1fff03f 0x6dc7ffc07fc7ffc0

def z967 : W := mkw 0x068c5636d6ffbed9 0x401a3158db5bfefb 0x9e000e000fffffc0 0x3e780038003fffff

def z968 : W := mkw 0x3939a9e929d03911 0x00e4e6a7a4a740e4 0x017b81e001c0702a 0x8405ee07800701c0

def z969 : W := mkw 0x7b168befbb46df55 0x09ec5a2fbeed1b7d 0xae000ffffe000fc0 0xd2b8003ffff8003f

def z970 : W := mkw 0xc227f243f20be248 0xdb089fc90fc82f89 0x0007f003f003f007 0x4c001fc00fc00fc0

def z971 : W := mkw 0xdfef70000fbb6182 0xe37fbdc0003eed86 0x5ffff0000ffff1ff 0x3d7fffc0003fffc7

def z972 : W := mkw 0x391809ac0df40d83 0x20e46026b037d036 0xfff80ffc0ffc0ff8 0xb3ffe03ff03ff03f

def z973 : W := mkw 0x100810249fffefcb 0xe0402040927fffbf 0x900000000fffffc0 0x3e400000003fffff

def z974 : W := mkw 0xc02b300000996000 0x8300acc000026580 0x51fff00001fff03f 0x2d47ffc00007ffc0

def z975 : W := mkw 0x0029300030992010 0x0000a4c000c26480 0x51fff00071fff03f 0x2d47ffc001c7ffc0

def z976 : W := mkw 0x0031a2cb60000000 0x1800c68b2d800000 0x61fff1fff000003f 0xc187ffc7ffc00000

def z977 : W := mkw 0x6fd6cfdb40000000 0x0dbf5b3f6d000000 0x6ffffffff000003f 0xc1bfffffffc00000

def z978 : W := mkw 0x00001004900d8600 0x0000004012403618 0xfe847e1ffe3f8fd5 0x7bfa11f87ff8fe3f

def z979 : W := mkw 0x0008102496ff8ec9 0x40002040925bfe3b 0x900000000fff8fc0 0x3a400000003ffe3f

def z980 : W := mkw 0x7b068b63eb42db44 0x19ec1a2d8fad0b6d 0xff078fe3ffc3ffe6 0xfffc1e3f8fff0fff

def z981 : W := mkw 0x3fd44f9a4f2201ca 0x64ff513e693c8807 0x6ffc7ffffe0001fd 0xd1bff1fffff80007

def z982 : W := mkw 0x20108fffd0449fcf 0x0c80423fff41127f 0xa0000ffff0000fc0 0xc280003fffc0003f

def z983 : W := mkw 0xc6f7e6db60000000 0x1f1bdf9b6d800000 0x61fff1fff000003f 0xc187ffc7ffc00000

def z984 : W := mkw 0x3dc80d340df40d80 0x20f72034d037d036 0xfff80ffc0ffc0ff8 0xb3ffe03ff03ff03f

def z985 : W := mkw 0xfff7efdb69000000 0x1fffdfbf6da40000 0x7fffffffffc0003f 0xf1ffffffffff0000

def z986 : W := mkw 0x0039b0edb0ddbe11 0x0000e6c3b6c376f8 0xffffffffffffffff 0xffffffffffffffff

def z987 : W := mkw 0x001082eff0449e11 0x1800420bbfc11278 0xa00001fff0000e00 0xc2800007ffc00038

def z988 : W := mkw 0xdfef72024fbb6048 0xe37fbdc8093eed81 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z989 : W := mkw 0x20108dfd80449f83 0x04804237f601127e 0xa0000fff80000fc0 0xc280003ffe00003f

def z990 : W := mkw 0x001082efb0449e55 0x0800420bbec11279 0xa00001fff0000e00 0xc2800007ffc00038

def z991 : W := mkw 0x0008102492dffe55 0x00002040924b7ff9 0x9000000001fffe00 0x2e4000000007fff8

def z992 : W := mkw 0xc6b7e6db60000000 0x1b1adf9b6d800000 0x6ffffffff000003f 0xc1bfffffffc00000

def z993 : W := mkw 0xc227f243f20bf258 0xc3089fc90fc82fc9 0x0007f003f003f007 0x4c001fc00fc00fc0

def z994 : W := mkw 0xdfef70000fbb6144 0xe37fbdc0003eed85 0x5ffff0000ffff1ff 0x3d7fffc0003fffc7

def z995 : W := mkw 0xdfef72020fbb6000 0xe37fbdc8083eed80 0x7ffffe038ffff03f 0x7dfffff80e3fffc0

def z996 : W := mkw 0x2031add920000000 0x0480c6b764800000 0x61fffffff000003f 0xc187ffffffc00000

def z997 : W := mkw 0x390089618b42db44 0x00e40225862d0b6d 0xff078fe38fc3ffe6 0xfffc1e3f8e3f0fff

def z998 : W := mkw 0x5fce10000fbb6000 0xe17f3840003eed80 0x5fff80000ffff03e 0x3d7ffe00003fffc0

def z999 : W := mkw 0x7b068b630b424900 0x09ec1a2d8c2d0924 0xff078fe38fc3ffe6 0xfffc1e3f8e3f0fff

def z1000 : W := mkw 0x84f1e0c920000000 0x0213c78324800000 0x61fff1fff000003f 0xc187ffc7ffc00000

def z1001 : W := mkw 0x5b0e00000b924000 0x016c3800002e4900 0x5fff80000ffff03e 0x3d7ffe00003fffc0

def z1002 : W := mkw 0x3979a9e929d00903 0x24e5e6a7a4a74024 0x017b81e001c0002a 0x8005ee0780070000

def z1003 : W := mkw 0x0008102494fdbe93 0x200020409253f6fa 0x9000000001fffe00 0x2e4000000007fff8

def z1004 : W := mkw 0xc227f243f20bd24c 0x5b089fc90fc82f49 0x0007f003f003f007 0x4c001fc00fc00fc0

def z1005 : W := mkw 0x86f5e6db60000000 0x161bd79b6d800000 0x6ffffffff000003f 0xc1bfffffffc00000

def z1006 : W := mkw 0x7b068b638b42db44 0x09ec1a2d8e2d0b6d 0x9f038fe00fc3ffe2 0xbe7c0e3f803f0fff

def z1007 : W := mkw 0x3dd00d9c0d240582 0x24f7403670349016 0xfff80ffc0e3c0ff8 0xb3ffe03ff038f03f

def z1008 : W := mkw 0x001082efb0449e51 0x0000420bbec11279 0xa0000ffff0000fc0 0xc280003fffc0003f

def z1009 : W := mkw 0xdfef60000fb24000 0x237fbd80003ec900 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z1010 : W := mkw 0xdfef76124fbb60c8 0xe37fbdd8493eed83 0x7ffffe1ffffff1ff 0x7dfffff87fffffc7

def z1011 : W := mkw 0xdfef20000fb26000 0xa37fbc80003ec980 0x5fff80000ffff03e 0x3d7ffe00003fffc0

def z1012 : W := mkw 0x0031b0edb04dbe11 0x0000c6c3b6c136f8 0xa00071fff0000e01 0xc28001c7ffc00038

def z1013 : W := mkw 0x04b1e4d960000000 0x0012c79365800000 0x61fff1fff000003f 0xc187ffc7ffc00000

def z1014 : W := mkw 0x2dd80dbc04f40c81 0x04b76036f013d032 0xfff80ffc0ffc0ff8 0xb3ffe03ff03ff03f

def z1015 : W := mkw 0x0008102490ddbe11 0x00002040924376f8 0xd107800001fffe26 0x2f441e000007fff8

def z1016 : W := mkw 0x0031a6db60000000 0x0000c69b6d800000 0x61fffffff000003f 0xc187ffffffc00000

def z1017 : W := mkw 0xffef7d100fbb6000 0xe7ffbdf4403eed80 0x5ffffe000ffff03f 0x3d7ffff8003fffc0

def z1018 : W := mkw 0xc237e0c920000000 0x0308df8324800000 0x61fff1fff000003f 0xc187ffc7ffc00000

def z1019 : W := mkw 0xeb77ebcb60000000 0x1faddfaf2d800000 0x61fff1fff000003f 0xc187ffc7ffc00000

def z1020 : W := mkw 0x3dd80dbc09d40d01 0x04f76036f0275034 0xfff80ffc0ffc0ff8 0xb3ffe03ff03ff03f

def z1021 : W := mkw 0x06ad761240992000 0x001ab5d849026480 0x7ffffe1ff1fff03f 0x6dfffff87fc7ffc0

def z1022 : W := mkw 0x2031abcb20000000 0x0880c6af2c800000 0x61fffffff000003f 0xc187ffffffc00000

def z1023 : W := mkw 0xeff7efdb64200088 0x5fbfdfbf6d908002 0x6ffffffff000003f 0xc1bfffffffc00000

def z1024 : W := mkw 0x0031a4d960000000 0x1400c69365800000 0x61fff1fff000003f 0xc187ffc7ffc00000

def z1025 : W := mkw 0xddeb30000fbb6000 0xe377acc0003eed80 0x5ffb80000ffff03a 0x3d7fee00003fffc0

def z1026 : W := mkw 0xdfe770000f2b4000 0x437f9dc0003cad00 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z1027 : W := mkw 0x46865616d62fc6cc 0x491a19585b58bf1b 0xfe847e1ffe3f8fd5 0x7bfa11f87ff8fe3f

def z1028 : W := mkw 0x001086fff0449e11 0x0000421bffc11278 0xa0000ffff0000e00 0xc280003fffc00038

def z1029 : W := mkw 0x395809ac09d40d03 0x24e56026b0275034 0xfff80ffc0ffc0ff8 0xb3ffe03ff03ff03f

def z1030 : W := mkw 0x3dd80dbc0df40d83 0x24f76036f037d036 0xaef80ffc0e3c0fd8 0x92bbe03ff038f03f

def z1031 : W := mkw 0xeff7efdb60000144 0x1fbfdfbf6d800005 0x6ffffffff00001ff 0xc1bfffffffc00007

def z1032 : W := mkw 0xdfef74100fbb6080 0xe37fbdd0403eed82 0x5ffffe000ffff1ff 0x3d7ffff8003fffc7

def z1033 : W := mkw 0x0029300000992000 0x0000a4c000026480 0x117b800001fff02a 0x2c45ee000007ffc0

def z1034 : W := mkw 0x5fef30000fbb6000 0x217fbcc0003eed80 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z1035 : W := mkw 0x04a9300004b92000 0x0012a4c00012e480 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z1036 : W := mkw 0x0008102494fdbe99 0x400020409253f6fa 0x9000000001fffe00 0x2e4000000007fff8

def z1037 : W := mkw 0x3dd80dbc6df40d83 0x34f76036f1b7d036 0xfff80ffc7ffc0ff8 0xb3ffe03ff1fff03f

def z1038 : W := mkw 0x001084fdf0449e11 0x14004213f7c11278 0xa00001fff0000e00 0xc2800007ffc00038

def z1039 : W := mkw 0x3dd80dbc0df43d93 0x24f76036f037d0f6 0xfff80ffc0ffc7ff8 0xb7ffe03ff03ff1ff

def z1040 : W := mkw 0xeff7efdb62020040 0x1fbfdfbf6d880801 0x6ffffffffe0001ff 0xd1bffffffff80007

def z1041 : W := mkw 0x0008102496ffbe11 0x40002040925bfef8 0x900000000ffffe00 0x3e400000003ffff8

def z1042 : W := mkw 0x06ad700000992000 0x001ab5c000026480 0x5ffff00001fff03f 0x2d7fffc00007ffc0

def z1043 : W := mkw 0x04805414d42d8688 0x401201505350b61a 0xfe847e1ffe3f8fd5 0x7bfa11f87ff8fe3f

def z1044 : W := mkw 0x7b0e1b269bdfff55 0x09ec386c9a6f7ffd 0x9e000e000fffffc0 0x3e780038003fffff

def z1045 : W := mkw 0xf97ba9e929d07915 0xabe5eea7a4a741e4 0x017b81e001c0702a 0x8405ee07800701c0

def z1046 : W := mkw 0x2fd4cfdb60000000 0x1cbf533f6d800000 0x6ffc7ffff000003d 0xc1bff1ffffc00000

def z1047 : W := mkw 0x20108dfdb0449e11 0x04804237f6c11278 0xa0000ffff0000e00 0xc280003fffc00038

def z1048 : W := mkw 0x3dd80dbc0df40d83 0x24f76036f037d036 0x9f780fe00ffc0fe8 0xb27de03f803ff03f

def z1049 : W := mkw 0xdb6f70000b9b6000 0xe36dbdc0002e6d80 0x51fff00001fff03f 0x2d47ffc00007ffc0

def z1050 : W := mkw 0x3df1add92d200182 0x24f7c6b764b48006 0x6ffffffffe0001ff 0xd1bffffffff80007

def z1051 : W := mkw 0x0039b0edb0ddbf93 0x0000e6c3b6c376fe 0xf1fff1fff1ffffff 0xefc7ffc7ffc7ffff

def z1052 : W := mkw 0xfff7efdb6f2201ca 0x7fffdfbf6dbc8807 0x6ffffffffe0001ff 0xd1bffffffff80007

def z1053 : W := mkw 0x3dd80db80df00900 0x24f76036e037c024 0xfff80ffc0ffc0ff8 0xb3ffe03ff03ff03f

def z1054 : W := mkw 0xc973a0c920000000 0x0325ce8324800000 0x61fff1fff000003f 0xc187ffc7ffc00000

def z1055 : W := mkw 0xffef7f124fbb6182 0xffffbdfc493eed86 0x5ffffe000ffff1ff 0x3d7ffff8003fffc7

def z1056 : W := mkw 0x001082eff0449e59 0x0000420bbfc11279 0xa00001fff0000e00 0xc2800007ffc00038

def z1057 : W := mkw 0x1008102499ddbf11 0x00402040926776fc 0x900000000fffffc0 0x3e400000003fffff

def z1058 : W := mkw 0x790289618b42db44 0x09e40a25862d0b6d 0xff038fe00fc3ffe2 0xbffc0e3f803f0fff

def z1059 : W := mkw 0x100810249bdffe11 0x00402040926f7ff8 0x900000000ffffe00 0x3e400000003ffff8

def z1060 : W := mkw 0x1969300009992000 0x2065a4c000266480 0x51fff00001fff03f 0x2d47ffc00007ffc0

def z1061 : W := mkw 0x04805616d42d86c8 0x401201585b50b61b 0xfe807e1ffe3c0fd1 0x73fa01f87ff8f03f

def z1062 : W := mkw 0x201089edb0449f15 0x08804227b6c1127c 0xa00001fff0000e00 0xc2800007ffc00038

def z1063 : W := mkw 0x2dd00d9800000000 0x04b7403660000000 0x6ffc7ffff000003d 0xc1bff1ffffc00000

def z1064 : W := mkw 0x0694c6fff0449e11 0x001a531bffc11278 0xee847ffff0000e15 0xc3ba11ffffc00038

def z1065 : W := mkw 0x00293000029b6000 0xc000a4c0000a6d80 0x51fff00001fff03f 0x2d47ffc00007ffc0

def z1066 : W := mkw 0xdfef70006fbb6000 0xf37fbdc001beed80 0x5ffff0007ffff03f 0x3d7fffc001ffffc0

def z1067 : W := mkw 0x5faf70000fbb6000 0x417ebdc0003eed80 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z1068 : W := mkw 0xdfef70000db92000 0x237fbdc00036e480 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z1069 : W := mkw 0x001084fdb0449e93 0x04004213f6c1127a 0xa00001fff0000e00 0xc2800007ffc00038

def z1070 : W := mkw 0x7b068b63bb42db54 0x09ec1a2d8eed0b6d 0xff078fe3ffc3ffe6 0xfffc1e3f8fff0fff

def z1071 : W := mkw 0x24d80dbc04f40d83 0x24936036f013d036 0xfef80ffc0e3c0fd8 0xb3fbe03ff038f03f

def z1072 : W := mkw 0x0039b0edb0ddbed9 0x0000e6c3b6c376fb 0xf1fff1fff1ffffff 0xefc7ffc7ffc7ffff

def z1073 : W := mkw 0x86c45616d62f86c8 0x561b11585b58be1b 0xfe847e1ffe3f8fd5 0x7bfa11f87ff8fe3f

def z1074 : W := mkw 0xeb37ebcb60000000 0x1bacdfaf2d800000 0x6ffffffff000003f 0xc1bfffffffc00000

def z1075 : W := mkw 0xdfef70000fbb6000 0xe37fbdc0003eed80 0xfffffe000fffffff 0x3ffffff8003fffff

def z1076 : W := mkw 0xffc64f124f2241ca 0xe7ff193c493c8907 0x0e000e000e0001c0 0x1038003800380007

def z1077 : W := mkw 0x20108befb0449e11 0x0880422fbec11278 0xa0000ffff0000e00 0xc280003fffc00038

def z1078 : W := mkw 0x04e9300004b92000 0x2013a4c00012e480 0x51fff00001fff03f 0x2d47ffc00007ffc0

def z1079 : W := mkw 0x102930000db92000 0x2040a4c00036e480 0x51fff0000ffff03f 0x3d47ffc0003fffc0

def z1080 : W := mkw 0x3b048b638b429b40 0x00ec122d8e2d0a6d 0xff078fe38fc3ffe6 0xfffc1e3f8e3f0fff

def z1081 : W := mkw 0xdfef74104fbb6000 0xe37fbdd0413eed80 0x5ffff01c7ffff03f 0x3d7fffc071ffffc0

def z1082 : W := mkw 0xdfef72024fbb6000 0xfb7fbdc8093eed80 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z1083 : W := mkw 0x20108fffb0449fd7 0x0c80423ffec1127f 0xa0000ffff0000fc0 0xc280003fffc0003f

def z1084 : W := mkw 0x06845616d42d8680 0x001a11585b50b61a 0xfe847e1ffe3f8fd5 0x7bfa11f87ff8fe3f

def z1085 : W := mkw 0xefe7ef5340000000 0x0bbf9fbd4d000000 0x6ffffffff000003f 0xc1bfffffffc00000

def z1086 : W := mkw 0x100810249dfd8f83 0x204020409277f63e 0x900000000fff8fc0 0x3a400000003ffe3f

def z1087 : W := mkw 0xadf1edd960000000 0x16b7c7b765800000 0x6ffffffff000003f 0xc1bfffffffc00000

def z1088 : W := mkw 0xdfef74104fbb6000 0xf77fbdd0413eed80 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z1089 : W := mkw 0xfb06cb638b42db44 0xcbec1b2d8e2d0b6d 0xff078fe38fc3ffe6 0xfffc1e3f8e3f0fff

def z1090 : W := mkw 0x2031a9c920000000 0x1c80c6a724800000 0x61fff1fff000003f 0xc187ffc7ffc00000

def z1091 : W := mkw 0x20108ffff0449ed9 0x1c80423fffc1127b 0xa0000ffff0000fc0 0xc280003fffc0003f

def z1092 : W := mkw 0x0235e2cb60000000 0x0008d78b2d800000 0x61fff1fff000003f 0xc187ffc7ffc00000

def z1093 : W := mkw 0x422f3000029b6000 0x0108bcc0000a6d80 0x51fff00001fff03f 0x2d47ffc00007ffc0

def z1094 : W := mkw 0xc227f243f20bb258 0x5b089fc90fc82ec9 0x0007f003f003f007 0x4c001fc00fc00fc0

def z1095 : W := mkw 0x100810249fffff93 0xe0402040927ffffe 0x900000000fffffc0 0x3e400000003fffff

def z1096 : W := mkw 0xffef79000fbb6100 0xe3ffbde4003eed84 0x5ffffe000ffff1ff 0x3d7ffff8003fffc7

def z1097 : W := mkw 0x02041616d20f86c8 0x000810585b483e1b 0xfe847e1ffe3f8fd5 0x7bfa11f87ff8fe3f

def z1098 : W := mkw 0xf97ba9e929d05907 0x3fe5eea7a4a74164 0x017b81e001c0702a 0x8405ee07800701c0

def z1099 : W := mkw 0x06844616c62686c0 0x001a11185b189a1b 0xfe847e1ffe3f8fd5 0x7bfa11f87ff8fe3f

def z1100 : W := mkw 0x06845616462f0480 0x401a11585918bc12 0xfe847e1ffe3f8fd5 0x7bfa11f87ff8fe3f

def z1101 : W := mkw 0x06845206962f8640 0x401a11481a58be19 0xfe847e1ffe3f8fd5 0x7bfa11f87ff8fe3f

def z1102 : W := mkw 0x2ff5efdb60000000 0x04bfd7bf6d800000 0x6ffffffff000003f 0xc1bfffffffc00000

def z1103 : W := mkw 0x0010008800000000 0x0000400220000000 0x61fc71fff000003d 0xc187f1c7ffc00000

def z1104 : W := mkw 0xffc64f124f224144 0xffff193c493c8905 0x0e000e000e0001c0 0x1038003800380007

def z1105 : W := mkw 0x7b068b6389409b00 0x09ec1a2d8e25026c 0xff078fe38fc3ffe6 0xfffc1e3f8e3f0fff

def z1106 : W := mkw 0x1008102499ddff15 0x00402040926777fc 0x9000000001fffe00 0x2e4000000007fff8

def z1107 : W := mkw 0x20108bef80449f45 0x0880422fbe01127d 0xa0000fff80000fc0 0xc280003ffe00003f

def z1108 : W := mkw 0x39008b6389409b44 0x08e4022d8e25026d 0xff078fe38fc3ffe6 0xfffc1e3f8e3f0fff

def z1109 : W := mkw 0xc6ef700006bb6000 0xe31bbdc0001aed80 0x51fff00001fff03f 0x2d47ffc00007ffc0

def z1110 : W := mkw 0x5fce50000fbb4000 0x617f3940003eed00 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z1111 : W := mkw 0xdfef76124fbb6000 0xe37fbdd8493eed80 0x5ffffe000ffff03f 0x3d7ffff8003fffc0

def z1112 : W := mkw 0x6b37afdb60000000 0x1dacdebf6d800000 0x6ffffffff000003f 0xc1bfffffffc00000

def z1113 : W := mkw 0xfff7efdb6d200000 0x3fffdfbf6db48000 0x6ffffffffe00003f 0xd1bffffffff80000

def z1114 : W := mkw 0x0008102490dd8e01 0x0000204092437638 0x9000000001ff8e00 0x2a4000000007fe38

def z1115 : W := mkw 0x0039b0edb0ddbe11 0x0000e6c3b6c376f8 0x01fff1fff1fff03f 0xcc07ffc7ffc7ffc0

def z1116 : W := mkw 0x8069300000992000 0xa201a4c000026480 0x51fff00001fff03f 0x2d47ffc00007ffc0

def z1117 : W := mkw 0x3dd80d9c0db40480 0x24f760367036d012 0xfff80ffc0ffc0ff8 0xb3ffe03ff03ff03f

def z1118 : W := mkw 0x04f9749c74bd249b 0x6413e5d271d2f492 0x00f8701c703c0019 0x0003e1c071c0f000

def z1119 : W := mkw 0xffef79000fbb6000 0xffffbde4003eed80 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z1120 : W := mkw 0xf97ba9e929d03913 0x3fe5eea7a4a740e4 0x017b81e001c0702a 0x8405ee07800701c0

def z1121 : W := mkw 0xfdda0dbc0df40d83 0x3ff76836f037d036 0xfff80ffc0ffc0ff8 0xb3ffe03ff03ff03f

def z1122 : W := mkw 0xeff7efdb60000182 0x1fbfdfbf6d800006 0x6ffffffff00001ff 0xc1bfffffffc00007

def z1123 : W := mkw 0x100810249fffffdd 0x40402040927fffff 0x900000000fffffc0 0x3e400000003fffff

def z1124 : W := mkw 0xfff7efdb69004104 0x1fffdfbf6da40104 0x6ffffffff000003f 0xc1bfffffffc00000

def z1125 : W := mkw 0xfff7efdb6f224144 0xffffdfbf6dbc8905 0x6ffffffffe0001ff 0xd1bffffffff80007

def z1126 : W := mkw 0xdfef70005fbb6008 0xe37fbdc0017eed80 0x5ffff0007ffff03f 0x3d7fffc001ffffc0

def z1127 : W := mkw 0x5b2f30000fbb6000 0xe16cbcc0003eed80 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z1128 : W := mkw 0x2dd80d9c04b40483 0x24b760367012d012 0xfff80ffc0e3c0ff8 0xb3ffe03ff038f03f

def z1129 : W := mkw 0xdb2f70000b9b6000 0xc36cbdc0002e6d80 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z1130 : W := mkw 0xfff7efdb6b024000 0x1fffdfbf6dac0900 0x6ffffffffe00003f 0xd1bffffffff80000

def z1131 : W := mkw 0xffef7b020fbb6000 0xebffbdec083eed80 0x5ffffe000ffff03f 0x3d7ffff8003fffc0

def z1132 : W := mkw 0x04b9349c34bd2491 0x0012e4d270d2f492 0x00f8701c703c0019 0x0003e1c071c0f000

def z1133 : W := mkw 0x0039b0edb0ddbf55 0x0000e6c3b6c376fd 0xf1fff1fff1ffffff 0xefc7ffc7ffc7ffff

def z1134 : W := mkw 0xeff7efdb62024044 0x1fbfdfbf6d880901 0x6ffffffff000003f 0xc1bfffffffc00000

def z1135 : W := mkw 0x16ad70000fbb6000 0xe05ab5c0003eed80 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z1136 : W := mkw 0xc033a0c920000000 0x1b00ce8324800000 0x61fff1fff000003f 0xc187ffc7ffc00000

def z1137 : W := mkw 0x0de9300000992000 0x0037a4c000026480 0x5ffff00001fff03f 0x2d7fffc00007ffc0

def z1138 : W := mkw 0x102930000b9b6000 0x0040a4c0002e6d80 0x51fff0000ffff03f 0x3d47ffc0003fffc0

def z1139 : W := mkw 0xc96b300000992000 0x0325acc000026480 0x51fff00001fff03f 0x2d47ffc00007ffc0

def z1140 : W := mkw 0x201089edb0449e11 0x1c804227b6c11278 0xa00001fff0000e00 0xc2800007ffc00038

def z1141 : W := mkw 0x0694469a40000000 0x001a511a69000000 0x6ffc7ffff000003d 0xc1bff1ffffc00000

def z1142 : W := mkw 0xffef7f124fbb61cc 0xebffbdfc493eed87 0x5ffffe000ffff1ff 0x3d7ffff8003fffc7

def z1143 : W := mkw 0x4b37a0c920000000 0x012cde8324800000 0x6ffff1fff000003f 0xc1bfffc7ffc00000

def z1144 : W := mkw 0xfff7efdb69000100 0x1fffdfbf6da40004 0x6ffffffffe0001ff 0xd1bffffffff80007

def z1145 : W := mkw 0xffef79000fbb6000 0xe3ffbde4003eed80 0x7fffffe00ffff03f 0xbdffffff803fffc0

def z1146 : W := mkw 0x0df1a0c920000000 0x0037c68324800000 0x6ffff1fff000003f 0xc1bfffc7ffc00000

def z1147 : W := mkw 0xffef79000fbb6104 0xebffbde4003eed84 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z1148 : W := mkw 0x84f9749c64bd2483 0xf613e5d27192f492 0x00f8701c703c0019 0x0003e1c071c0f000

def z1149 : W := mkw 0xc227f243e20bf244 0xdb089fc90f882fc9 0x0007f003f003f007 0x4c001fc00fc00fc0

def z1150 : W := mkw 0x149804bc0df40d83 0x20526012f037d036 0xfff80ffc0ffc0ff8 0xb3ffe03ff03ff03f

def z1151 : W := mkw 0x022d7000029b2000 0x4008b5c0000a6c80 0x51fff00001fff03f 0x2d47ffc00007ffc0

def z1152 : W := mkw 0x84f9749c74bd2499 0x5613e5d271d2f492 0x00f8701c703c0019 0x0003e1c071c0f000

def z1153 : W := mkw 0x3dc81d349dfdbf93 0x24f72074d277f6fe 0x9e000e000fffffc0 0x3e780038003fffff

def z1154 : W := mkw 0xdfef74100fbb6000 0xe37fbdd0403eed80 0x7ffffe1c0ffff03f 0x3dfffff8703fffc0

def z1155 : W := mkw 0xeff76f9a40000000 0x07bfddbe69000000 0x6ffffffff000003f 0xc1bfffffffc00000

def z1156 : W := mkw 0x7b060b220b424944 0x09ec182c882d0925 0xff078fe00fc3ffe6 0xbffc1e3f803f0fff

def z1157 : W := mkw 0x7b068b63db42db4c 0x09ec1a2d8f6d0b6d 0xff078fe3ffc3ffe6 0xfffc1e3f8fff0fff

def z1158 : W := mkw 0xfff7efdb69004000 0x1fffdfbf6da40100 0x6ffffffff1c0703f 0xc5bfffffffc701c0

def z1159 : W := mkw 0x5b0682638b42da40 0x016c1a098e2d0b69 0xff078fe38fc3ffe6 0xfffc1e3f8e3f0fff

def z1160 : W := mkw 0x0008000000900000 0x0000200000024000 0x51ff800001fff03e 0x2d47fe000007ffc0

def z1161 : W := mkw 0x3dd80dbc0df46d83 0xa4f76036f037d1b6 0xfff80ffc0ffc7ff8 0xb7ffe03ff03ff1ff

def z1162 : W := mkw 0x0029300006bb2000 0x4000a4c0001aec80 0x51fff0000ffff03f 0x3d47ffc0003fffc0

def z1163 : W := mkw 0x06ad761246bb20c8 0x401ab5d8491aec83 0x5ffffe000ffff1ff 0x3d7ffff8003fffc7

def z1164 : W := mkw 0x7fc64f124f2241ce 0x6dff193c493c8907 0x0e000e000e0001c0 0x1038003800380007

def z1165 : W := mkw 0x06b5e0c920000000 0x001ad78324800000 0x6ffff1fff000003f 0xc1bfffc7ffc00000

def z1166 : W := mkw 0xfdda0dbc0df44d83 0xa7f76836f037d136 0xfff80ffc0ffc0ff8 0xb3ffe03ff03ff03f

def z1167 : W := mkw 0x06b5e6db662200c8 0x401ad79b6d988803 0x6ffffffffe0001ff 0xd1bffffffff80007

def z1168 : W := mkw 0x3fcc5f36dfff8fcb 0x64ff317cdb7ffe3f 0x9e000e000fff8fc0 0x3a780038003ffe3f

def z1169 : W := mkw 0x9de970000db92000 0xe277a5c00036e480 0x5ffff0000ffff03f 0x3d7fffc0003fffc0

def z1170 : W := mkw 0x7b0689618b42db00 0x01ec1a25862d0b6c 0xff078fe38fc3ffe6 0xfffc1e3f8e3f0fff

def z1171 : W := mkw 0x06845616d62f86c8 0x401a11585b58be1b 0xff87fe1ffffffff7 0x7ffe1ff87fffffff

def z1172 : W := mkw 0x0225b243b20bb250 0x000896c90ec82ec9 0x0007f003f003f007 0x4c001fc00fc00fc0

def z1173 : W := mkw 0x3de93d100db92182 0x24f7a4f44036e486 0x5ffffe000ffff1ff 0x3d7ffff8003fffc7

def z1174 : W := mkw 0x102930000fbb6000 0xe040a4c0003eed80 0x117b80000ffff02a 0x3c45ee00003fffc0

def z1175 : W := mkw 0xfb468b638b42db44 0x1fed1a2d8e2d0b6d 0xff078fe38fc3ffe6 0xfffc1e3f8e3f0fff

def z1176 : W := mkw 0xa6f5efdb60000000 0x1e9bd7bf6d800000 0x6efc7ffff000001d 0xc1bbf1ffffc00000

def z1177 : W := mkw 0x2931a9c920000000 0x00a4c6a724800000 0x6ffffffff000003f 0xc1bfffffffc00000

def z1178 : W := mkw 0x26b5efdb60000000 0x1c9ad7bf6d800000 0x6ffffffff000003f 0xc1bfffffffc00000

def z1179 : W := mkw 0xdfce50249ffffe11 0xe37f3940927ffff8 0x9e0000000ffffe00 0x3e780000003ffff8

def z1180 : W := mkw 0x5b0e10249bdffe11 0x016c3840926f7ff8 0xdf0780000ffffe26 0x3f7c1e00003ffff8

def z1181 : W := mkw 0x04801414962f86c8 0x401200505258be1b 0xfe847e1ffe3f8fd5 0x7bfa11f87ff8fe3f

def z1182 : W := mkw 0x7dda0dbc0df44d83 0x25f76836f037d136 0xfffb8ffc0ffc7ffa 0xb7ffee3ff03ff1ff

def z1183 : W := mkw 0x46865616d62fc6c8 0x411a19585b58bf1b 0xfe87fe1ffe3fffd7 0x7ffa1ff87ff8ffff

def z1184 : W := mkw 0x3dd84dbc4df40d8b 0x64f76136f137d036 0xfff80ffc0ffc0ff8 0xb3ffe03ff03ff03f

def z1185 : W := mkw 0x0039b0ed20dd2c01 0x0000e6c3b48374b0 0xf1fff1fff1fffe3f 0xefc7ffc7ffc7fff8

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(1,[z0,z1,z2,z3,z4,z5]),(0,[z6,z7,z0,z1,z2,z3,z8]),(0,[z0,z1,z9,z2,z3,z8,z10]),(0,[z0,z1,z11,z2,z3,z8,z5]),(0,[z0,z1,z12,z2,z13,z8,z5])],[(0,[z6,z0,z14,z1,z2,z3,z5]),(0,[z15,z0,z1,z2,z3,z5,z16]),(0,[z7,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z17,z3,z8,z5])],[(0,[z0,z1,z2,z3,z8,z18,z5]),(0,[z6,z0,z1,z19,z2,z3,z5]),(0,[z0,z1,z20,z2,z3,z8,z5]),(0,[z0,z21,z1,z2,z22,z8,z5])],[(0,[z0,z1,z23,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z24]),(0,[z0,z1,z2,z25,z3,z8,z5]),(0,[z0,z2,z26,z3,z27,z8,z5]),(0,[z28,z0,z1,z2,z29,z8,z5]),(0,[z7,z0,z21,z1,z2,z3,z8])],[(0,[z0,z1,z2,z3,z8,z5,z30]),(1,[z0,z1,z2,z31,z3,z5]),(0,[z0,z1,z2,z32,z3,z8,z5]),(0,[z15,z0,z1,z2,z33,z3,z5]),(0,[z0,z1,z34,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z35])],[(0,[z36,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z37]),(0,[z0,z1,z38,z2,z3,z8,z5]),(0,[z15,z0,z1,z2,z39,z3,z5]),(0,[z7,z0,z1,z2,z40,z3,z8]),(0,[z0,z1,z2,z3,z41,z8,z5]),(0,[z42,z0,z1,z43,z2,z3,z8])],[(0,[z44,z0,z1,z2,z3,z8,z5]),(0,[z0,z45,z2,z46,z3,z8,z5]),(0,[z15,z0,z1,z47,z2,z3,z5]),(1,[z48,z0,z1,z2,z3,z8]),(0,[z7,z0,z49,z1,z2,z3,z8]),(1,[z0,z1,z50,z2,z22,z5]),(0,[z0,z1,z2,z40,z3,z13,z8])],[(0,[z0,z0,z1,z2,z3,z8,z5]),(1,[z0,z1,z51,z2,z3,z8]),(1,[z0,z1,z2,z3,z8,z52]),(0,[z53,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z54,z2,z3,z8,z5]),(0,[z28,z0,z1,z2,z3,z8,z5]),(0,[z48,z0,z1,z2,z3,z27,z8]),(0,[z55,z48,z0,z1,z2,z3,z8]),(0,[z0,z1,z56,z3,z57,z8,z5]),(0,[z0,z1,z3,z58,z8,z5,z59]),(0,[z0,z1,z60,z2,z3,z8,z5])]],
   [[(0,[z61,z0,z1,z2,z3,z8,z5]),(1,[z0,z1,z2,z3,z5,z24]),(0,[z62,z48,z0,z1,z2,z3,z8]),(0,[z0,z1,z2,z3,z8,z63,z5]),(0,[z0,z64,z1,z2,z3,z8,z5]),(0,[z0,z1,z65,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z66,z8,z5]),(1,[z0,z1,z2,z3,z67,z35])],[(0,[z6,z0,z1,z68,z2,z3,z5]),(0,[z0,z69,z1,z2,z3,z70,z5]),(1,[z0,z1,z2,z71,z8,z5]),(1,[z0,z1,z72,z3,z8,z5]),(1,[z0,z1,z3,z58,z8,z5])],[(0,[z15,z0,z1,z43,z2,z3,z5])],[(0,[z6,z0,z1,z73,z2,z3,z5]),(0,[z48,z0,z1,z2,z3,z74,z8]),(0,[z75,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z76]),(0,[z0,z1,z2,z77,z3,z8,z5]),(0,[z0,z78,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z79])],[(0,[z80,z1,z81,z2,z3,z8,z5]),(0,[z0,z82,z1,z2,z3,z8,z5]),(0,[z6,z0,z1,z2,z29,z3,z5]),(0,[z7,z0,z1,z2,z3,z13,z8]),(0,[z48,z0,z1,z56,z2,z3,z8]),(0,[z0,z1,z2,z3,z8,z5,z83]),(0,[z0,z1,z84,z2,z3,z8,z5])],[(1,[z0,z1,z85,z2,z3,z5]),(0,[z6,z0,z86,z1,z2,z3,z5]),(0,[z0,z87,z2,z3,z8,z88,z5]),(0,[z89,z0,z69,z2,z3,z8,z5]),(1,[z0,z1,z3,z90,z8,z5]),(0,[z91,z0,z1,z2,z3,z8,z5]),(0,[z92,z0,z1,z2,z3,z8,z5])],[(0,[z0,z1,z2,z3,z8,z93,z5]),(0,[z94,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z95,z2,z3,z8,z5]),(0,[z0,z1,z2,z96,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z97]),(0,[z0,z1,z2,z3,z8,z5,z98])],[(0,[z99,z15,z0,z1,z2,z3,z5]),(0,[z100,z7,z0,z1,z2,z3,z8]),(0,[z0,z1,z2,z3,z8,z5,z101])]],
   [[(0,[z15,z0,z1,z2,z3,z5,z102]),(0,[z42,z0,z2,z3,z8,z88,z5]),(0,[z0,z1,z2,z3,z103,z8,z5])],[(0,[z36,z104,z1,z2,z3,z8,z5]),(0,[z7,z0,z1,z2,z3,z8,z105]),(0,[z0,z1,z106,z2,z3,z5,z102]),(0,[z0,z1,z2,z3,z107,z8,z5]),(0,[z0,z1,z108,z2,z3,z8,z5])],[(0,[z104,z0,z86,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z109]),(0,[z48,z0,z1,z2,z3,z110,z8]),(0,[z48,z0,z14,z1,z2,z3,z8]),(0,[z48,z0,z1,z2,z3,z8,z111]),(0,[z0,z87,z1,z2,z3,z8,z5]),(0,[z0,z1,z112,z3,z8,z5,z113]),(0,[z0,z1,z2,z22,z8,z5,z59]),(0,[z0,z1,z2,z3,z8,z114,z5])],[(0,[z48,z0,z1,z19,z2,z3,z8]),(0,[z115,z0,z1,z2,z3,z8,z5]),(0,[z89,z0,z1,z2,z3,z70,z5]),(0,[z0,z1,z2,z3,z58,z8,z5]),(0,[z0,z116,z1,z2,z3,z8,z5])],[(0,[z0,z1,z2,z3,z117,z8,z5]),(1,[z0,z1,z118,z2,z3,z8])],[(0,[z119,z28,z1,z2,z3,z8,z5]),(1,[z0,z1,z2,z3,z120,z5]),(0,[z6,z0,z1,z2,z3,z88,z5]),(0,[z121,z48,z0,z1,z2,z3,z8]),(0,[z122,z0,z1,z2,z3,z8,z5])],[(0,[z0,z1,z2,z3,z8,z5,z123]),(0,[z61,z0,z1,z56,z3,z8,z5]),(0,[z124,z6,z0,z1,z2,z3,z5]),(0,[z100,z15,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z8,z5,z125]),(0,[z0,z1,z126,z2,z3,z8,z5]),(0,[z0,z127,z1,z2,z3,z8,z5])],[(0,[z0,z1,z2,z3,z8,z5,z128]),(1,[z0,z1,z2,z3,z5,z109]),(0,[z0,z1,z2,z129,z3,z8,z5]),(0,[z0,z1,z2,z3,z90,z8,z5])]],
   [[(0,[z48,z15,z0,z1,z2,z3,z8]),(0,[z48,z1,z2,z3,z8,z130,z5]),(0,[z0,z86,z1,z2,z33,z8,z5])],[(0,[z0,z1,z2,z3,z131,z8,z5]),(1,[z0,z1,z23,z2,z3,z5]),(0,[z48,z0,z1,z2,z3,z8,z132]),(0,[z0,z1,z2,z3,z8,z5,z133]),(0,[z0,z134,z1,z2,z3,z8,z5]),(0,[z0,z1,z135,z2,z3,z8,z5])],[(0,[z7,z28,z0,z1,z2,z3,z8]),(0,[z48,z0,z1,z68,z2,z3,z8]),(0,[z136,z0,z1,z2,z3,z8,z5])],[(1,[z0,z137,z1,z2,z8,z5]),(0,[z0,z138,z1,z2,z3,z8,z5]),(0,[z15,z0,z1,z2,z3,z70,z5]),(0,[z0,z1,z2,z3,z139,z8,z5]),(0,[z0,z1,z140,z2,z3,z8,z5]),(0,[z141,z0,z1,z2,z3,z8,z5])],[(0,[z142,z1,z2,z46,z3,z8,z5]),(0,[z7,z0,z1,z2,z3,z8,z130]),(0,[z48,z0,z1,z73,z2,z3,z8]),(0,[z0,z1,z2,z143,z3,z8,z5])],[(0,[z0,z1,z2,z144,z3,z8,z5]),(1,[z0,z45,z2,z3,z8,z5]),(0,[z48,z0,z1,z2,z29,z3,z8]),(0,[z0,z1,z2,z3,z145,z8,z5]),(0,[z0,z1,z2,z3,z146,z8,z5]),(0,[z0,z1,z2,z3,z147,z8,z5])],[(0,[z0,z1,z2,z148,z3,z8,z5]),(0,[z119,z1,z2,z3,z27,z8,z5]),(0,[z48,z0,z86,z1,z2,z3,z8]),(0,[z0,z1,z2,z3,z149,z8,z5]),(0,[z0,z1,z2,z150,z3,z8,z5]),(0,[z0,z1,z2,z3,z151,z8,z5]),(0,[z0,z1,z2,z152,z3,z8,z5]),(0,[z0,z1,z2,z3,z153,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z111])],[(0,[z154,z0,z1,z2,z3,z8,z5]),(0,[z1,z2,z3,z74,z8,z130,z5]),(0,[z0,z1,z2,z3,z8,z155,z5]),(0,[z0,z1,z156,z3,z157,z8,z5]),(0,[z158,z0,z1,z2,z3,z8,z5])]],
   [[(0,[z0,z1,z159,z2,z3,z160,z8]),(0,[z15,z0,z1,z2,z3,z105,z5]),(0,[z15,z0,z1,z2,z3,z22,z5]),(0,[z0,z1,z3,z90,z8,z5,z113]),(0,[z0,z1,z161,z2,z3,z8,z5]),(0,[z0,z1,z162,z2,z3,z8,z5])],[(0,[z163,z0,z1,z2,z3,z8,z5]),(0,[z119,z0,z64,z1,z2,z8,z5]),(0,[z0,z1,z2,z164,z3,z27,z8]),(1,[z6,z7,z1,z2,z3,z8]),(0,[z0,z1,z2,z165,z3,z8,z5]),(0,[z15,z0,z1,z2,z3,z5,z113]),(0,[z1,z2,z3,z8,z130,z5,z102]),(0,[z0,z1,z2,z3,z8,z5,z166]),(0,[z0,z1,z2,z33,z3,z8,z5]),(0,[z0,z14,z1,z43,z2,z3,z8]),(0,[z0,z1,z167,z2,z3,z8,z5]),(0,[z0,z1,z168,z2,z3,z5,z16]),(0,[z0,z1,z169,z2,z3,z8,z5])],[(0,[z36,z0,z87,z2,z3,z8,z5]),(0,[z0,z170,z1,z2,z3,z8,z5]),(0,[z0,z1,z171,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z172]),(1,[z0,z1,z19,z3,z5,z16])],[(0,[z173,z0,z1,z2,z3,z8,z5])],[(0,[z0,z1,z2,z174,z3,z8,z5]),(0,[z15,z6,z1,z2,z3,z8,z5]),(0,[z7,z0,z1,z2,z3,z8,z35]),(0,[z0,z175,z1,z2,z3,z8,z5]),(0,[z0,z86,z1,z2,z176,z8,z5])],[(0,[z7,z0,z1,z159,z2,z3,z8]),(1,[z6,z7,z1,z2,z3,z5]),(0,[z6,z0,z1,z2,z3,z5,z16]),(0,[z0,z1,z2,z177,z3,z8,z5]),(0,[z0,z1,z168,z2,z39,z3,z5]),(0,[z178,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z179,z3,z8,z5])],[(0,[z0,z1,z2,z3,z8,z180,z5]),(0,[z0,z1,z2,z3,z8,z5,z181]),(0,[z182,z7,z0,z1,z2,z3,z8]),(0,[z0,z1,z2,z3,z8,z183,z5]),(0,[z0,z1,z184,z2,z3,z8,z5]),(0,[z0,z1,z73,z2,z3,z67,z8])],[(0,[z185,z0,z1,z2,z3,z8,z5]),(0,[z0,z186,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z187,z8,z5]),(0,[z0,z1,z188,z2,z3,z8,z5]),(0,[z0,z189,z1,z2,z3,z8,z5])]],
   [[(1,[z0,z1,z190,z2,z3,z5]),(0,[z6,z0,z1,z2,z33,z3,z5]),(0,[z191,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z39,z3,z8,z5])],[(0,[z0,z1,z2,z3,z8,z192,z5]),(0,[z193,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z194,z2,z3,z8,z5]),(0,[z6,z0,z1,z2,z39,z3,z5]),(0,[z195,z0,z1,z2,z3,z8,z5]),(0,[z196,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z197,z8,z5])],[(1,[z0,z1,z2,z3,z198,z5]),(0,[z0,z1,z2,z3,z198,z8,z5]),(0,[z199,z0,z1,z2,z3,z8,z5]),(0,[z15,z0,z1,z12,z2,z3,z5]),(1,[z0,z1,z108,z73,z2,z3])],[(1,[z7,z0,z1,z2,z3,z8]),(0,[z0,z1,z2,z3,z8,z5,z200]),(0,[z0,z201,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z202,z5]),(0,[z0,z1,z203,z2,z3,z8,z5]),(0,[z0,z1,z2,z204,z3,z8,z5])],[(0,[z36,z0,z81,z2,z3,z8,z5]),(2,[z6,z7,z1,z2,z3]),(0,[z0,z1,z19,z3,z8,z5,z16])],[(0,[z0,z205,z1,z2,z3,z8,z5]),(0,[z119,z48,z0,z1,z2,z3,z8]),(0,[z6,z7,z1,z2,z3,z8,z5]),(0,[z206,z0,z1,z2,z3,z8,z5]),(0,[z7,z0,z1,z108,z2,z3,z8]),(0,[z1,z2,z3,z8,z5,z207,z35]),(0,[z208,z0,z1,z2,z3,z8,z5])],[(0,[z0,z1,z159,z2,z3,z4,z5]),(0,[z7,z1,z2,z3,z74,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z209]),(0,[z0,z87,z1,z68,z3,z8,z5]),(0,[z0,z1,z2,z210,z3,z8,z5]),(1,[z0,z1,z2,z211,z3,z5]),(1,[z0,z1,z212,z2,z3,z5])],[(0,[z0,z213,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z214,z3,z8,z5]),(0,[z215,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z19,z156,z3,z8,z5]),(0,[z0,z1,z50,z2,z39,z8,z5]),(0,[z0,z1,z2,z3,z8,z216,z5])]],
   [[(0,[z15,z0,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z217,z8,z5,z16]),(0,[z0,z1,z73,z2,z3,z8,z5])],[(0,[z36,z0,z68,z2,z3,z8,z5]),(1,[z0,z218,z1,z2,z8,z5]),(0,[z0,z219,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z220,z8,z5]),(0,[z0,z1,z2,z3,z8,z221,z5]),(0,[z0,z1,z2,z3,z8,z5,z207])],[(0,[z0,z1,z2,z222,z3,z8,z5]),(0,[z0,z1,z223,z3,z27,z8,z5]),(1,[z15,z0,z1,z2,z3,z5]),(0,[z42,z0,z1,z2,z3,z8,z88]),(0,[z0,z1,z2,z39,z3,z22,z5])],[(0,[z7,z0,z1,z2,z3,z27,z8]),(0,[z0,z1,z224,z2,z3,z8,z5]),(0,[z48,z48,z0,z1,z2,z3,z8]),(0,[z0,z1,z2,z3,z8,z5,z225]),(0,[z0,z1,z2,z3,z8,z5,z226]),(0,[z0,z1,z2,z3,z71,z8,z5]),(0,[z227,z0,z1,z2,z3,z8,z5])],[(0,[z228,z0,z1,z2,z3,z8,z5]),(0,[z6,z0,z1,z2,z3,z5,z102]),(0,[z0,z1,z2,z3,z74,z8,z5]),(0,[z229,z7,z0,z1,z2,z3,z8]),(0,[z0,z230,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z231]),(0,[z0,z1,z2,z3,z8,z5,z232]),(1,[z0,z1,z12,z2,z13,z8]),(0,[z0,z1,z108,z2,z3,z8,z35])],[(0,[z0,z1,z2,z3,z233,z8,z5]),(0,[z234,z0,z1,z81,z2,z3,z5]),(0,[z28,z0,z1,z56,z2,z8,z5]),(0,[z0,z1,z2,z235,z3,z8,z5]),(0,[z0,z1,z2,z3,z236,z8,z5]),(0,[z0,z1,z2,z237,z3,z8,z5])],[(0,[z0,z1,z2,z3,z8,z5,z238]),(0,[z0,z1,z159,z2,z3,z5,z24]),(1,[z15,z6,z1,z2,z3,z5]),(0,[z239,z0,z1,z2,z3,z8,z5]),(0,[z240,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z241,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z242]),(0,[z0,z1,z243,z2,z3,z8,z5])],[(0,[z0,z1,z51,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z244]),(0,[z0,z1,z245,z2,z3,z8,z5]),(0,[z7,z0,z1,z2,z3,z74,z8]),(0,[z0,z1,z19,z50,z2,z3,z5])]],
   [[(0,[z15,z0,z1,z2,z3,z57,z5]),(0,[z0,z1,z2,z246,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z247])],[(0,[z0,z1,z190,z81,z2,z3,z5]),(0,[z48,z0,z1,z2,z33,z3,z8]),(0,[z0,z248,z1,z2,z3,z8,z5])],[(0,[z249,z0,z1,z2,z3,z8,z5]),(0,[z250,z0,z1,z2,z3,z8,z5]),(1,[z6,z1,z2,z3,z105,z5]),(0,[z48,z0,z1,z2,z39,z3,z8]),(0,[z0,z1,z251,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z252]),(0,[z0,z1,z12,z2,z3,z8,z5])],[(0,[z0,z1,z253,z2,z46,z3,z8]),(0,[z6,z0,z1,z2,z254,z3,z5]),(0,[z0,z1,z255,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z88,z5]),(0,[z0,z1,z56,z2,z22,z8,z5]),(0,[z0,z1,z19,z2,z3,z5,z16]),(0,[z0,z1,z2,z39,z3,z8,z256])],[(0,[z15,z104,z0,z1,z2,z3,z5]),(1,[z0,z1,z257,z2,z3,z8]),(0,[z258,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z259,z2,z3,z8,z5]),(0,[z0,z1,z50,z2,z22,z8,z5])],[(0,[z42,z6,z0,z1,z2,z3,z5]),(1,[z15,z7,z0,z1,z2,z3]),(1,[z0,z1,z2,z3,z5,z247]),(0,[z0,z1,z260,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z261,z8,z5])],[(0,[z15,z0,z64,z1,z2,z3,z5]),(0,[z7,z0,z1,z2,z246,z3,z8]),(0,[z7,z0,z1,z2,z3,z8,z111]),(0,[z0,z1,z262,z2,z3,z8,z5]),(0,[z263,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z40,z3,z8,z5])],[(0,[z6,z0,z1,z2,z3,z70,z5]),(0,[z7,z0,z1,z19,z2,z3,z8]),(0,[z48,z0,z1,z2,z3,z8,z16]),(0,[z0,z264,z1,z2,z3,z8,z5]),(0,[z0,z1,z265,z2,z3,z8,z5]),(0,[z0,z21,z1,z2,z156,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z266])]],
   [[(0,[z0,z1,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z267,z3,z8,z5]),(0,[z15,z0,z1,z50,z2,z3,z5]),(0,[z0,z268,z1,z2,z3,z8,z5]),(0,[z269,z0,z1,z2,z3,z8,z5])],[(1,[z0,z1,z2,z3,z8,z270]),(0,[z0,z1,z271,z2,z3,z8,z5]),(0,[z0,z1,z272,z2,z3,z8,z5])],[(0,[z1,z159,z2,z46,z3,z8,z5]),(1,[z61,z1,z159,z3,z8,z5]),(0,[z0,z273,z1,z2,z3,z8,z5]),(0,[z6,z0,z1,z2,z274,z3,z5]),(0,[z275,z15,z0,z1,z2,z3,z5])],[(0,[z142,z0,z1,z159,z3,z8,z5]),(0,[z15,z0,z1,z2,z3,z130,z5]),(0,[z15,z1,z2,z3,z74,z8,z5]),(0,[z0,z1,z2,z276,z3,z8,z5])],[(0,[z15,z0,z1,z81,z2,z3,z5]),(0,[z6,z0,z1,z2,z46,z3,z5]),(0,[z6,z0,z1,z2,z3,z105,z5]),(0,[z7,z0,z1,z277,z2,z3,z8]),(0,[z0,z278,z1,z2,z3,z8,z5]),(0,[z0,z1,z9,z2,z3,z8,z5])],[(0,[z0,z1,z2,z279,z3,z8,z5]),(0,[z182,z6,z0,z1,z2,z3,z5]),(0,[z6,z0,z1,z2,z3,z5,z113]),(0,[z280,z15,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z70,z8,z5]),(0,[z0,z1,z12,z2,z3,z13,z8])],[(0,[z281,z15,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z282,z8,z5])],[(0,[z0,z283,z1,z2,z3,z8,z5]),(0,[z0,z218,z1,z81,z2,z8,z5]),(0,[z104,z0,z80,z2,z3,z8,z5]),(0,[z28,z0,z86,z1,z2,z8,z5]),(0,[z6,z7,z0,z1,z2,z3,z5]),(0,[z0,z69,z1,z2,z3,z8,z5]),(0,[z0,z1,z108,z2,z3,z284,z5]),(0,[z0,z1,z285,z2,z3,z8,z5]),(0,[z0,z1,z2,z39,z3,z5,z59])]],
   [[(0,[z0,z1,z2,z3,z286,z8,z5]),(0,[z0,z1,z287,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z111,z35])],[(0,[z0,z1,z2,z288,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z289]),(0,[z7,z0,z1,z2,z29,z3,z8]),(0,[z0,z1,z2,z3,z110,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z290])],[(0,[z234,z0,z1,z2,z3,z8,z5]),(1,[z6,z0,z1,z2,z3,z5]),(0,[z15,z0,z1,z2,z3,z291,z5]),(0,[z15,z0,z1,z2,z3,z176,z5]),(0,[z0,z1,z292,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z293,z8,z5])],[(0,[z55,z6,z0,z1,z2,z3,z5]),(0,[z0,z1,z255,z2,z3,z8,z105]),(0,[z15,z0,z1,z294,z2,z3,z5]),(0,[z0,z1,z2,z3,z130,z5,z247]),(0,[z0,z295,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z296]),(0,[z0,z1,z19,z168,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z16])],[(0,[z0,z80,z1,z2,z3,z8,z5]),(0,[z297,z7,z0,z1,z2,z3,z8]),(0,[z0,z1,z2,z298,z3,z8,z5]),(0,[z0,z1,z2,z299,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z300,z5]),(0,[z0,z1,z2,z3,z301,z8,z5])],[(0,[z0,z1,z2,z3,z302,z8,z5])],[(0,[z0,z1,z190,z2,z3,z8,z5]),(0,[z303,z6,z0,z1,z2,z3,z5]),(0,[z48,z0,z1,z2,z3,z8,z102]),(0,[z0,z304,z1,z2,z3,z8,z5]),(0,[z0,z14,z1,z2,z3,z8,z88]),(0,[z0,z1,z212,z2,z3,z57,z5]),(0,[z0,z1,z2,z3,z8,z5,z305]),(0,[z0,z1,z2,z3,z306,z8,z5]),(0,[z0,z1,z2,z3,z307,z8,z5]),(0,[z0,z1,z108,z2,z3,z67,z5])],[(0,[z15,z0,z1,z2,z156,z3,z5]),(0,[z0,z1,z2,z3,z308,z8,z5]),(0,[z0,z1,z2,z309,z3,z8,z5])]],
   [[(0,[z0,z1,z2,z3,z8,z5,z310]),(0,[z311,z6,z0,z1,z2,z3,z5]),(0,[z15,z0,z1,z2,z3,z157,z5]),(0,[z48,z0,z1,z2,z3,z70,z8]),(1,[z0,z86,z2,z176,z8,z5]),(0,[z0,z1,z312,z2,z3,z8,z5]),(0,[z42,z0,z1,z9,z2,z3,z8])],[(0,[z142,z7,z0,z1,z2,z3,z8]),(1,[z0,z313,z2,z3,z8,z5]),(0,[z6,z0,z1,z2,z314,z3,z5]),(0,[z89,z0,z1,z2,z3,z8,z5]),(0,[z315,z0,z1,z2,z3,z8,z5])],[(0,[z119,z7,z0,z1,z2,z3,z8]),(0,[z0,z316,z1,z2,z3,z8,z5])],[(0,[z317,z0,z1,z2,z3,z8,z5]),(0,[z15,z0,z1,z2,z3,z5,z10]),(0,[z48,z0,z1,z2,z274,z3,z8]),(0,[z48,z0,z1,z2,z3,z8,z284]),(0,[z0,z87,z1,z43,z3,z8,z5]),(0,[z0,z1,z2,z3,z318,z8,z5])],[(0,[z6,z0,z0,z1,z2,z3,z5]),(0,[z7,z1,z2,z3,z8,z5,z102]),(1,[z42,z0,z2,z3,z8,z88])],[(0,[z0,z1,z2,z46,z3,z8,z5]),(0,[z48,z0,z1,z2,z46,z3,z8]),(0,[z0,z1,z2,z3,z319,z8,z5]),(0,[z15,z61,z0,z1,z2,z3,z5]),(1,[z6,z7,z0,z1,z2,z3]),(1,[z0,z1,z255,z2,z3,z8]),(0,[z0,z1,z2,z3,z8,z5,z320]),(0,[z0,z1,z321,z2,z3,z8,z5])],[(0,[z0,z1,z2,z3,z322,z8,z5]),(0,[z0,z1,z2,z3,z27,z8,z5]),(0,[z6,z0,z1,z2,z3,z301,z5]),(0,[z0,z1,z323,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z324,z5]),(0,[z89,z0,z2,z3,z70,z8,z5]),(0,[z0,z1,z2,z3,z325,z8,z5])],[]],
   [[(0,[z0,z1,z2,z3,z326,z8,z5]),(0,[z0,z1,z294,z2,z3,z8,z5]),(0,[z48,z7,z0,z1,z2,z3,z8]),(0,[z0,z1,z2,z3,z8,z5,z327]),(0,[z0,z1,z2,z3,z328,z8,z5]),(0,[z0,z68,z2,z3,z8,z88,z5]),(0,[z42,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z329,z8,z5]),(0,[z330,z0,z1,z2,z3,z8,z5])],[(0,[z0,z331,z1,z2,z3,z8,z5]),(0,[z119,z15,z0,z1,z2,z3,z5]),(0,[z15,z0,z1,z2,z3,z8,z5]),(0,[z275,z48,z0,z1,z2,z3,z8]),(0,[z0,z1,z112,z2,z3,z8,z5]),(0,[z0,z1,z72,z2,z3,z8,z5])],[(0,[z0,z1,z2,z3,z332,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z102]),(0,[z0,z1,z106,z2,z3,z8,z5]),(0,[z0,z1,z2,z211,z3,z57,z5]),(0,[z0,z1,z43,z2,z3,z301,z8])],[(0,[z0,z333,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z39,z8,z5,z59]),(0,[z0,z1,z2,z3,z334,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z335])],[(0,[z0,z1,z118,z2,z3,z8,z5]),(0,[z6,z0,z1,z2,z3,z57,z5]),(0,[z0,z1,z336,z2,z3,z8,z5])],[(0,[z337,z0,z1,z2,z3,z8,z5]),(1,[z6,z1,z2,z3,z130,z5])],[(0,[z0,z1,z338,z2,z3,z8,z5]),(0,[z0,z1,z19,z56,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z339])],[(0,[z0,z340,z1,z2,z3,z8,z5]),(1,[z0,z1,z341,z2,z3,z5]),(0,[z0,z342,z1,z2,z3,z8,z5]),(0,[z48,z15,z0,z1,z2,z3,z5]),(0,[z15,z0,z21,z1,z2,z3,z5]),(0,[z48,z0,z1,z2,z3,z8,z113]),(0,[z343,z0,z1,z2,z3,z8,z5]),(0,[z344,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z345])]],
   [[(0,[z346,z0,z1,z2,z3,z8,z5]),(0,[z347,z0,z1,z2,z3,z8,z5]),(0,[z6,z104,z0,z1,z2,z3,z5]),(0,[z48,z0,z175,z1,z2,z3,z8]),(0,[z0,z1,z2,z3,z8,z132,z5]),(0,[z0,z1,z348,z2,z3,z8,z5]),(0,[z0,z1,z2,z349,z3,z8,z5])],[(0,[z15,z0,z80,z1,z2,z3,z5]),(0,[z0,z1,z350,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z351,z5]),(0,[z0,z1,z2,z29,z3,z120,z5]),(0,[z0,z1,z2,z3,z352,z8,z5]),(1,[z0,z1,z2,z3,z353,z5]),(0,[z0,z1,z354,z2,z3,z8,z5]),(0,[z0,z1,z355,z2,z3,z8,z5])],[(0,[z0,z1,z85,z2,z46,z3,z5]),(0,[z6,z6,z0,z1,z2,z3,z5]),(0,[z6,z0,z64,z1,z2,z3,z5]),(0,[z15,z0,z49,z1,z2,z3,z5]),(0,[z0,z1,z356,z2,z3,z8,z5]),(0,[z357,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z358,z2,z3,z8,z5]),(0,[z0,z1,z2,z359,z3,z8,z5])],[(0,[z36,z48,z0,z1,z2,z3,z8]),(0,[z360,z0,z1,z2,z3,z8,z5]),(0,[z0,z213,z1,z2,z46,z8,z5]),(0,[z0,z1,z361,z2,z46,z3,z8]),(0,[z0,z1,z2,z29,z3,z5,z109]),(0,[z0,z1,z2,z29,z3,z8,z310]),(0,[z362,z0,z1,z2,z3,z8,z5]),(0,[z0,z64,z1,z2,z33,z8,z5]),(0,[z363,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z364,z2,z3,z8,z5])],[(0,[z0,z1,z2,z31,z3,z27,z5]),(0,[z6,z0,z1,z50,z2,z3,z5]),(0,[z15,z0,z1,z2,z365,z3,z5]),(0,[z15,z0,z69,z1,z2,z3,z5]),(0,[z0,z1,z2,z366,z3,z8,z5]),(1,[z0,z2,z3,z8,z5,z266])],[(0,[z36,z1,z81,z2,z3,z8,z5]),(0,[z7,z0,z1,z2,z33,z3,z8]),(0,[z48,z0,z0,z1,z2,z3,z8]),(0,[z0,z1,z2,z3,z8,z5,z367]),(0,[z0,z1,z2,z39,z3,z368,z8])],[(0,[z7,z0,z1,z2,z39,z3,z8]),(0,[z0,z1,z2,z369,z3,z8,z5]),(0,[z0,z370,z1,z2,z3,z8,z5])],[(0,[z142,z0,z49,z1,z3,z8,z5]),(0,[z0,z371,z1,z2,z3,z8,z5]),(0,[z6,z0,z1,z2,z3,z130,z5]),(0,[z48,z0,z1,z2,z3,z301,z8]),(1,[z0,z14,z2,z3,z8,z113])]],
   [[(0,[z6,z0,z1,z81,z2,z3,z5]),(0,[z0,z313,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z26,z3,z8,z5]),(0,[z15,z0,z1,z2,z3,z13,z5]),(0,[z7,z0,z1,z168,z2,z3,z8]),(0,[z0,z372,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z373,z8,z5]),(0,[z0,z374,z1,z2,z3,z8,z5])],[(0,[z0,z80,z1,z2,z3,z375,z5]),(0,[z303,z0,z1,z2,z3,z8,z5]),(0,[z6,z0,z376,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z74,z8,z125]),(0,[z7,z0,z87,z1,z2,z3,z8]),(0,[z377,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z72,z3,z8,z5,z59])],[(0,[z378,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z379,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z105,z5]),(0,[z0,z1,z2,z3,z380,z8,z5]),(0,[z0,z14,z1,z2,z3,z381,z5]),(0,[z382,z0,z1,z2,z3,z8,z5])],[(0,[z311,z0,z1,z2,z3,z8,z5]),(0,[z7,z0,z1,z2,z3,z352,z8]),(0,[z7,z0,z1,z2,z3,z8,z16]),(0,[z383,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z384,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z113]),(0,[z0,z1,z385,z2,z3,z8,z5]),(0,[z0,z1,z168,z3,z157,z8,z5]),(0,[z386,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z387])],[(0,[z0,z1,z2,z3,z388,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z389]),(0,[z94,z48,z0,z1,z2,z3,z8]),(0,[z0,z1,z68,z2,z3,z8,z5]),(0,[z0,z2,z33,z3,z176,z8,z5]),(0,[z0,z14,z1,z9,z2,z3,z8]),(0,[z0,z1,z2,z3,z390,z8,z5])],[(0,[z48,z0,z1,z2,z3,z57,z8]),(0,[z0,z1,z2,z3,z8,z391,z5]),(0,[z392,z0,z1,z2,z3,z8,z5]),(0,[z393,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z73,z2,z3,z8,z111])],[(0,[z6,z0,z1,z2,z3,z176,z5]),(0,[z0,z1,z2,z394,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z395]),(1,[z0,z396,z2,z3,z8,z5]),(0,[z0,z1,z397,z2,z3,z8,z5])],[(0,[z104,z0,z2,z33,z3,z8,z5]),(0,[z0,z1,z159,z2,z3,z8,z270]),(0,[z0,z87,z2,z274,z3,z8,z5]),(0,[z0,z398,z1,z2,z3,z8,z5]),(0,[z0,z64,z1,z2,z176,z8,z5]),(0,[z0,z1,z212,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z399])]],
   [[(0,[z142,z6,z0,z1,z2,z3,z5]),(0,[z0,z400,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z401,z8,z5]),(0,[z0,z1,z2,z3,z402,z8,z5]),(0,[z0,z1,z2,z3,z8,z403,z5]),(0,[z404,z0,z1,z2,z3,z8,z5])],[(0,[z48,z104,z0,z1,z2,z3,z8]),(0,[z142,z0,z1,z46,z3,z8,z5]),(0,[z119,z6,z0,z1,z2,z3,z5]),(1,[z0,z1,z405,z3,z8,z5]),(0,[z0,z1,z341,z2,z3,z8,z5]),(0,[z100,z6,z0,z1,z2,z3,z5]),(0,[z6,z0,z1,z2,z3,z406,z5]),(0,[z6,z0,z1,z43,z2,z3,z5]),(0,[z0,z1,z407,z2,z3,z8,z5]),(0,[z0,z1,z2,z408,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z409])],[(0,[z0,z1,z410,z2,z3,z8,z5]),(0,[z0,z1,z411,z2,z3,z130,z5]),(0,[z0,z1,z2,z412,z3,z8,z5]),(0,[z413,z0,z1,z2,z3,z8,z5])],[(0,[z414,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z415,z2,z3,z8,z5]),(0,[z6,z0,z1,z2,z156,z3,z5]),(0,[z48,z6,z0,z1,z2,z3,z8]),(0,[z48,z0,z64,z1,z2,z3,z8]),(0,[z0,z86,z2,z3,z176,z8,z5]),(0,[z0,z1,z2,z3,z416,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z417]),(0,[z418,z0,z1,z2,z3,z8,z5])],[(0,[z124,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z120,z8,z5]),(0,[z6,z0,z1,z2,z3,z157,z5]),(0,[z0,z1,z2,z3,z8,z419,z5]),(0,[z0,z14,z1,z2,z3,z8,z5])],[(0,[z0,z1,z2,z420,z3,z8,z5]),(0,[z48,z0,z1,z50,z2,z3,z8]),(0,[z0,z1,z3,z157,z8,z5,z16]),(0,[z0,z1,z421,z2,z3,z8,z5])],[(0,[z15,z28,z0,z1,z2,z3,z5]),(0,[z0,z1,z422,z2,z3,z8,z5]),(0,[z423,z0,z1,z2,z3,z8,z5]),(0,[z424,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z425,z3,z8,z5])],[(0,[z0,z1,z426,z2,z3,z8,z5]),(0,[z48,z6,z0,z1,z2,z3,z5]),(0,[z6,z0,z1,z2,z3,z5,z10]),(0,[z48,z0,z1,z2,z427,z3,z8]),(0,[z0,z1,z428,z2,z3,z8,z5]),(0,[z0,z1,z12,z2,z3,z8,z111])]],
   [[(0,[z15,z0,z1,z2,z3,z5,z59]),(0,[z0,z1,z56,z2,z156,z8,z5]),(0,[z0,z21,z1,z156,z3,z8,z5]),(1,[z0,z1,z2,z3,z8,z256]),(0,[z0,z429,z1,z2,z3,z8,z5])],[(0,[z48,z0,z1,z81,z2,z3,z8]),(0,[z0,z1,z168,z2,z3,z8,z5]),(0,[z0,z2,z3,z8,z5,z266,z10])],[(0,[z0,z1,z2,z3,z8,z52,z5]),(0,[z0,z1,z2,z3,z8,z5,z270]),(0,[z430,z6,z0,z1,z2,z3,z5]),(0,[z7,z0,z1,z2,z3,z8,z102]),(0,[z431,z0,z1,z2,z3,z8,z5])],[(0,[z0,z1,z2,z3,z8,z432,z5]),(0,[z7,z0,z1,z56,z2,z3,z8]),(0,[z0,z1,z2,z3,z433,z8,z5]),(0,[z0,z1,z2,z3,z434,z8,z5]),(0,[z0,z1,z2,z3,z435,z8,z5]),(0,[z0,z1,z2,z211,z3,z8,z5]),(0,[z0,z1,z2,z40,z3,z8,z111])],[(1,[z0,z213,z1,z2,z8,z5]),(0,[z0,z1,z436,z2,z3,z8,z5])],[(0,[z0,z1,z2,z437,z3,z8,z5]),(0,[z438,z0,z1,z2,z3,z8,z5]),(0,[z0,z313,z2,z46,z3,z8,z5]),(0,[z61,z0,z1,z159,z3,z8,z5]),(0,[z6,z0,z1,z2,z3,z8,z5]),(0,[z0,z69,z1,z2,z3,z284,z5]),(0,[z0,z1,z2,z71,z8,z5,z16])],[(1,[z0,z1,z2,z164,z3,z8]),(0,[z0,z1,z257,z2,z3,z8,z5]),(1,[z0,z49,z68,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z439]),(0,[z0,z1,z2,z3,z8,z440,z5]),(0,[z0,z1,z2,z3,z441,z8,z5]),(0,[z0,z1,z2,z442,z3,z8,z5])],[(0,[z7,z0,z1,z2,z274,z3,z8]),(0,[z48,z0,z1,z2,z3,z176,z8]),(1,[z0,z1,z112,z3,z8,z5]),(0,[z0,z443,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z444,z3,z8,z5])]],
   [[(0,[z0,z1,z2,z3,z8,z445,z5]),(0,[z0,z1,z446,z2,z3,z8,z5])],[(0,[z0,z80,z1,z2,z3,z8,z123]),(0,[z7,z0,z1,z2,z46,z3,z8]),(0,[z0,z1,z2,z447,z3,z8,z5]),(0,[z15,z0,z1,z159,z2,z3,z5]),(1,[z48,z6,z0,z1,z2,z3]),(0,[z7,z0,z14,z1,z2,z3,z8]),(0,[z0,z1,z2,z3,z8,z5,z448]),(0,[z0,z1,z50,z168,z2,z3,z5])],[(1,[z0,z82,z1,z3,z8,z5]),(0,[z0,z1,z2,z3,z449,z8,z5]),(0,[z0,z1,z2,z3,z450,z8,z5]),(0,[z7,z0,z372,z1,z2,z3,z8]),(0,[z48,z0,z1,z43,z2,z3,z8]),(1,[z0,z1,z411,z2,z3,z5]),(0,[z0,z1,z2,z3,z8,z451,z5]),(0,[z0,z452,z1,z2,z3,z8,z5])],[(0,[z453,z6,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z454,z8,z5]),(0,[z455,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z456,z2,z3,z8,z5])],[(1,[z36,z81,z2,z3,z8,z5]),(0,[z7,z7,z0,z1,z2,z3,z8]),(0,[z0,z1,z277,z2,z3,z8,z5]),(0,[z48,z0,z1,z2,z457,z3,z8]),(0,[z48,z0,z1,z2,z156,z3,z8]),(0,[z0,z1,z2,z3,z458,z8,z5]),(0,[z0,z1,z43,z2,z3,z8,z10]),(0,[z0,z1,z459,z2,z3,z8,z5])],[(0,[z99,z0,z1,z2,z3,z8,z5]),(0,[z6,z0,z80,z1,z2,z3,z5]),(0,[z119,z0,z21,z1,z2,z8,z5]),(0,[z460,z6,z0,z1,z2,z3,z5]),(0,[z48,z7,z1,z2,z3,z8,z5]),(0,[z185,z48,z0,z1,z2,z3,z8]),(0,[z48,z0,z1,z2,z3,z157,z8]),(0,[z0,z1,z2,z3,z461,z8,z5]),(0,[z462,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z463,z2,z3,z8,z5]),(0,[z0,z1,z464,z2,z3,z8,z5]),(0,[z0,z1,z9,z43,z3,z8,z5])],[(0,[z0,z1,z2,z465,z3,z8,z5]),(0,[z7,z0,z1,z2,z3,z8,z466]),(0,[z0,z467,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z468,z8,z5]),(0,[z0,z1,z2,z3,z469,z8,z5]),(0,[z0,z1,z2,z3,z8,z470,z5])],[(0,[z0,z82,z1,z81,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z471,z5]),(0,[z142,z0,z87,z1,z3,z8,z5]),(0,[z0,z1,z23,z2,z46,z3,z5]),(0,[z6,z0,z1,z2,z3,z22,z5]),(0,[z89,z0,z1,z2,z3,z284,z5]),(0,[z0,z1,z472,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z368,z8,z5])]],
   [[(0,[z36,z7,z0,z1,z2,z3,z8]),(0,[z6,z0,z69,z1,z2,z3,z5])],[(0,[z36,z0,z86,z2,z3,z8,z5]),(0,[z15,z142,z0,z1,z2,z3,z5]),(0,[z0,z1,z473,z2,z3,z8,z5]),(0,[z0,z1,z474,z2,z3,z8,z5]),(0,[z15,z0,z1,z108,z2,z3,z5]),(0,[z7,z0,z1,z68,z2,z3,z8]),(0,[z0,z475,z1,z2,z3,z8,z5]),(0,[z0,z1,z476,z2,z3,z8,z5])],[(1,[z0,z283,z1,z3,z8,z5]),(0,[z48,z61,z0,z1,z2,z3,z8]),(0,[z53,z7,z0,z1,z2,z3,z8]),(0,[z0,z87,z14,z2,z3,z8,z5]),(0,[z0,z1,z19,z2,z3,z157,z5]),(0,[z0,z1,z2,z40,z8,z5,z111])],[(0,[z61,z7,z0,z1,z2,z3,z8]),(0,[z0,z1,z477,z2,z3,z8,z5]),(0,[z7,z0,z1,z2,z3,z8,z113]),(0,[z7,z0,z1,z73,z2,z3,z8]),(0,[z0,z478,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z479,z8,z5])],[(0,[z100,z0,z1,z2,z3,z8,z5]),(0,[z6,z0,z1,z2,z3,z13,z5])],[(0,[z0,z480,z1,z2,z3,z8,z5]),(0,[z7,z0,z86,z1,z2,z3,z8]),(0,[z0,z1,z2,z3,z8,z130,z5]),(0,[z0,z1,z2,z3,z481,z8,z5]),(0,[z42,z0,z14,z2,z3,z8,z5]),(0,[z0,z1,z482,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z483,z8,z5])],[(0,[z104,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z484,z2,z3,z8,z5]),(0,[z0,z1,z405,z3,z27,z8,z5]),(1,[z7,z1,z2,z3,z74,z8]),(0,[z0,z1,z2,z3,z485,z8,z5]),(0,[z0,z1,z2,z3,z486,z8,z5]),(0,[z0,z1,z2,z3,z487,z8,z5])],[(0,[z36,z15,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z8,z5,z488]),(0,[z0,z1,z2,z3,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z489]),(0,[z15,z0,z1,z2,z3,z284,z5]),(0,[z0,z1,z2,z3,z490,z8,z5]),(0,[z0,z1,z2,z3,z491,z8,z5]),(1,[z1,z2,z3,z8,z5,z207])]],
   [[(0,[z0,z492,z1,z2,z3,z8,z5]),(0,[z0,z49,z1,z3,z301,z8,z5]),(0,[z0,z1,z2,z493,z3,z8,z5])],[(0,[z6,z0,z1,z12,z2,z3,z5]),(0,[z0,z1,z2,z494,z3,z8,z5]),(1,[z48,z1,z2,z3,z8,z130]),(0,[z48,z0,z1,z2,z3,z8,z10]),(0,[z0,z1,z2,z495,z3,z8,z5]),(0,[z0,z1,z2,z156,z3,z8,z5]),(0,[z0,z1,z73,z2,z3,z5,z35])],[(0,[z0,z1,z2,z3,z8,z496,z5]),(0,[z0,z1,z497,z2,z3,z8,z5]),(0,[z0,z1,z2,z254,z3,z8,z5]),(0,[z7,z0,z1,z20,z2,z3,z8]),(0,[z0,z1,z2,z498,z3,z8,z5])],[(0,[z0,z1,z2,z3,z499,z8,z5]),(0,[z7,z0,z1,z2,z3,z301,z8]),(0,[z0,z1,z19,z2,z3,z8,z5])],[(0,[z61,z1,z159,z2,z3,z8,z5]),(0,[z0,z500,z1,z2,z3,z8,z5])],[(1,[z15,z1,z2,z3,z74,z5]),(0,[z0,z1,z2,z3,z8,z5,z501]),(0,[z0,z1,z2,z3,z8,z5,z502])],[(0,[z48,z0,z80,z1,z2,z3,z8]),(0,[z0,z1,z503,z2,z3,z8,z5]),(0,[z119,z0,z1,z2,z27,z8,z5]),(0,[z1,z2,z29,z3,z27,z8,z5]),(0,[z15,z0,z1,z2,z3,z67,z5]),(0,[z0,z86,z64,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z504])],[(0,[z0,z1,z2,z3,z8,z406,z5]),(0,[z0,z1,z2,z3,z8,z505,z5])]],
   [[(0,[z15,z0,z1,z9,z2,z3,z5]),(0,[z249,z48,z0,z1,z2,z3,z8]),(0,[z48,z0,z1,z2,z3,z22,z8]),(0,[z0,z1,z2,z3,z13,z8,z5]),(0,[z0,z1,z2,z3,z67,z8,z5]),(0,[z0,z1,z2,z506,z3,z8,z5])],[(0,[z7,z0,z1,z2,z3,z57,z8]),(0,[z48,z0,z69,z1,z2,z3,z8]),(1,[z0,z64,z2,z33,z8,z5]),(0,[z0,z1,z2,z3,z8,z381,z5]),(0,[z0,z21,z1,z2,z3,z8,z5]),(0,[z0,z1,z507,z2,z3,z8,z5])],[(0,[z508,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z509,z2,z3,z8,z5]),(0,[z0,z1,z510,z2,z3,z8,z5]),(0,[z6,z28,z0,z1,z2,z3,z5]),(1,[z0,z1,z2,z3,z8,z125]),(0,[z0,z1,z2,z3,z8,z511,z5]),(1,[z0,z69,z2,z3,z284,z5]),(0,[z0,z1,z2,z3,z8,z512,z5]),(1,[z0,z1,z168,z3,z157,z5])],[(0,[z0,z1,z108,z73,z2,z3,z8])],[(0,[z28,z0,z64,z1,z2,z8,z5]),(0,[z6,z0,z1,z2,z3,z5,z59]),(0,[z513,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z514]),(0,[z515,z0,z1,z2,z3,z8,z5])],[(0,[z7,z104,z0,z1,z2,z3,z8]),(0,[z48,z0,z1,z2,z3,z13,z8]),(0,[z0,z1,z2,z274,z3,z8,z5]),(0,[z0,z1,z516,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z10])],[(0,[z453,z0,z1,z2,z3,z8,z5]),(0,[z0,z49,z1,z274,z3,z8,z5]),(1,[z0,z1,z2,z3,z381,z5])],[(0,[z0,z1,z2,z3,z8,z5,z517]),(0,[z0,z14,z2,z3,z8,z5,z113]),(0,[z0,z1,z108,z73,z2,z3,z5])]],
   [[(0,[z0,z518,z1,z2,z3,z8,z5]),(0,[z460,z0,z1,z2,z3,z8,z5]),(0,[z0,z519,z1,z2,z3,z8,z5]),(0,[z0,z14,z68,z2,z3,z8,z5])],[(0,[z61,z0,z49,z1,z3,z8,z5]),(0,[z7,z0,z1,z50,z2,z3,z8]),(0,[z0,z1,z2,z3,z520,z8,z5]),(1,[z0,z21,z1,z156,z8,z5]),(0,[z0,z1,z521,z2,z3,z8,z5])],[(0,[z0,z1,z2,z3,z8,z522,z5]),(0,[z48,z0,z1,z2,z3,z8,z105]),(0,[z154,z7,z0,z1,z2,z3,z8]),(0,[z48,z0,z1,z12,z2,z3,z8])],[(0,[z0,z1,z2,z3,z8,z8,z5]),(0,[z182,z0,z1,z2,z3,z8,z5])],[(1,[z142,z1,z46,z3,z8,z5]),(0,[z15,z0,z1,z2,z40,z3,z5]),(1,[z0,z1,z407,z2,z3,z8]),(0,[z0,z1,z2,z3,z157,z8,z5])],[(0,[z7,z0,z1,z81,z2,z3,z8]),(0,[z6,z0,z1,z159,z2,z3,z5]),(0,[z0,z1,z2,z3,z523,z8,z5]),(0,[z0,z1,z156,z3,z57,z8,z5]),(1,[z0,z1,z43,z3,z8,z10]),(0,[z0,z1,z2,z3,z524,z8,z5])],[(1,[z0,z1,z2,z3,z525,z8]),(0,[z0,z1,z2,z3,z526,z8,z5]),(0,[z173,z7,z0,z1,z2,z3,z8]),(0,[z0,z1,z2,z3,z70,z5,z35])],[(0,[z0,z137,z1,z2,z3,z8,z5]),(1,[z119,z1,z2,z27,z8,z5]),(0,[z0,z1,z405,z2,z3,z8,z5]),(0,[z0,z1,z527,z2,z3,z8,z5]),(0,[z0,z21,z1,z56,z3,z8,z5])]],
   [[(1,[z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z528,z5])],[(0,[z6,z0,z1,z2,z3,z5,z529]),(0,[z55,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z353,z5,z102]),(0,[z530,z0,z1,z2,z3,z8,z5])],[(0,[z0,z1,z81,z2,z3,z8,z5]),(0,[z44,z0,z1,z81,z2,z3,z8]),(0,[z0,z1,z2,z531,z3,z8,z5]),(0,[z61,z6,z0,z1,z2,z3,z5]),(0,[z62,z0,z1,z2,z3,z8,z5])],[(0,[z0,z80,z1,z2,z3,z8,z52]),(0,[z61,z0,z1,z46,z3,z8,z5]),(0,[z0,z1,z532,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z533,z5]),(0,[z48,z28,z0,z1,z2,z3,z8]),(0,[z6,z0,z1,z477,z2,z3,z5]),(0,[z0,z2,z3,z70,z8,z284,z5]),(0,[z0,z1,z2,z3,z8,z534,z5]),(0,[z0,z1,z2,z3,z8,z535,z5]),(0,[z0,z1,z2,z536,z3,z8,z5])],[(0,[z0,z1,z2,z164,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z537,z5]),(1,[z89,z0,z2,z3,z70,z5]),(0,[z0,z1,z2,z3,z538,z8,z5])],[(0,[z142,z0,z1,z156,z3,z8,z5]),(0,[z6,z0,z1,z108,z2,z3,z5]),(0,[z0,z1,z2,z3,z8,z466,z5]),(0,[z0,z1,z2,z3,z539,z8,z5]),(0,[z0,z540,z1,z2,z3,z8,z5])],[(1,[z234,z0,z1,z2,z3,z5]),(0,[z15,z0,z1,z2,z3,z88,z5]),(0,[z7,z0,z1,z43,z2,z3,z8]),(0,[z0,z21,z1,z2,z57,z8,z5]),(0,[z0,z1,z541,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z542,z8,z5])],[(1,[z0,z1,z2,z3,z160,z8]),(0,[z0,z1,z2,z3,z543,z8,z5]),(0,[z89,z48,z0,z1,z2,z3,z8]),(0,[z48,z0,z1,z2,z3,z8,z88]),(0,[z0,z1,z2,z3,z8,z544,z5]),(0,[z545,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z546,z2,z3,z8,z5])]],
   [[(0,[z0,z1,z2,z3,z547,z8,z5]),(0,[z206,z7,z0,z1,z2,z3,z8]),(1,[z0,z87,z274,z3,z8,z5]),(0,[z0,z1,z2,z548,z3,z8,z5]),(0,[z0,z1,z2,z3,z549,z8,z5])],[(0,[z229,z0,z1,z2,z3,z8,z5]),(0,[z28,z1,z2,z29,z3,z8,z5]),(0,[z0,z1,z2,z3,z550,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z551]),(0,[z0,z1,z2,z552,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z256])],[(0,[z0,z1,z2,z2,z3,z8,z5]),(0,[z15,z0,z1,z2,z3,z526,z5]),(0,[z0,z1,z553,z2,z3,z8,z5]),(0,[z0,z21,z1,z2,z39,z8,z5]),(0,[z0,z1,z2,z554,z3,z8,z5])],[(0,[z6,z0,z1,z2,z3,z284,z5]),(0,[z193,z15,z0,z1,z2,z3,z5]),(0,[z7,z0,z1,z2,z3,z485,z8]),(0,[z0,z555,z1,z2,z3,z8,z5]),(0,[z0,z49,z1,z2,z3,z8,z5]),(0,[z0,z1,z556,z2,z3,z8,z5]),(0,[z557,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z168,z2,z3,z157,z5]),(0,[z0,z1,z43,z3,z8,z5,z10])],[(0,[z0,z1,z558,z2,z3,z8,z5]),(0,[z199,z15,z0,z1,z2,z3,z5]),(0,[z0,z559,z1,z2,z3,z8,z5])],[(0,[z0,z1,z45,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z560]),(0,[z561,z0,z1,z2,z3,z8,z5])],[(1,[z44,z0,z1,z2,z3,z8]),(0,[z48,z0,z1,z159,z2,z3,z8]),(0,[z48,z0,z1,z2,z3,z8,z59]),(0,[z42,z48,z0,z1,z2,z3,z8]),(0,[z0,z1,z2,z3,z562,z8,z5]),(0,[z0,z1,z563,z2,z3,z8,z5])],[(0,[z121,z0,z1,z2,z3,z8,z5]),(0,[z206,z15,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z564,z3,z8,z5]),(0,[z0,z1,z565,z2,z3,z8,z5]),(0,[z0,z1,z2,z217,z3,z8,z5]),(0,[z566,z0,z1,z2,z3,z8,z5])]],
   [[(0,[z0,z1,z567,z2,z3,z8,z5]),(0,[z275,z0,z1,z2,z3,z8,z5])],[],[(0,[z6,z0,z1,z2,z3,z67,z5]),(0,[z15,z0,z1,z2,z3,z5,z35]),(0,[z0,z68,z2,z274,z3,z8,z5])],[(0,[z0,z1,z2,z3,z568,z8,z5]),(0,[z0,z1,z253,z2,z3,z8,z5]),(0,[z280,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z13,z8,z35]),(0,[z0,z1,z2,z3,z67,z8,z35])],[(0,[z0,z1,z2,z3,z8,z569,z5]),(0,[z281,z0,z1,z2,z3,z8,z5]),(0,[z6,z0,z1,z9,z2,z3,z5]),(0,[z0,z1,z2,z570,z3,z8,z5])],[(0,[z571,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z473,z2,z46,z8,z5]),(1,[z0,z1,z253,z2,z3,z8]),(0,[z28,z0,z21,z1,z2,z8,z5]),(0,[z7,z0,z1,z2,z3,z8,z10]),(0,[z0,z86,z1,z2,z3,z8,z5]),(0,[z0,z572,z1,z2,z3,z8,z5])],[(0,[z36,z0,z80,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z573,z8,z5]),(0,[z48,z142,z0,z1,z2,z3,z8]),(0,[z0,z1,z2,z3,z574,z8,z5]),(0,[z48,z0,z1,z108,z2,z3,z8]),(0,[z0,z1,z575,z2,z3,z8,z5])],[(0,[z0,z1,z2,z3,z543,z8,z105]),(0,[z7,z0,z1,z2,z3,z70,z8]),(0,[z0,z1,z2,z576,z3,z8,z5])]],
   [[(0,[z0,z1,z2,z577,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z375,z5]),(0,[z6,z1,z2,z3,z8,z130,z5]),(0,[z0,z1,z2,z3,z578,z8,z5])],[(0,[z579,z0,z1,z2,z3,z8,z5]),(0,[z61,z0,z87,z1,z3,z8,z5]),(0,[z0,z580,z1,z2,z3,z8,z5])],[(0,[z0,z283,z1,z81,z3,z8,z5]),(0,[z7,z0,z80,z1,z2,z3,z8]),(0,[z7,z0,z1,z2,z3,z8,z284]),(0,[z0,z1,z581,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z59])],[(0,[z582,z0,z1,z2,z3,z8,z5]),(0,[z0,z583,z1,z2,z3,z8,z5]),(0,[z584,z0,z1,z2,z3,z8,z5])],[(0,[z0,z585,z1,z2,z3,z8,z5]),(0,[z15,z0,z583,z1,z2,z3,z5]),(0,[z15,z0,z1,z168,z2,z3,z5]),(0,[z7,z0,z1,z2,z3,z22,z8]),(0,[z0,z14,z1,z2,z3,z384,z5]),(0,[z0,z1,z56,z3,z157,z8,z5])],[(1,[z0,z1,z2,z3,z375,z5]),(0,[z0,z1,z2,z3,z4,z8,z5]),(0,[z6,z0,z1,z497,z2,z3,z5]),(0,[z15,z0,z87,z1,z2,z3,z5]),(0,[z7,z0,z69,z1,z2,z3,z8]),(0,[z586,z0,z1,z2,z3,z8,z5])],[(0,[z0,z1,z2,z3,z587,z8,z5]),(0,[z6,z0,z21,z1,z2,z3,z5]),(0,[z0,z588,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z589,z8,z5]),(1,[z0,z1,z9,z3,z301,z8]),(0,[z0,z1,z590,z2,z3,z8,z5])],[(0,[z0,z1,z2,z3,z591,z8,z5])]],
   [[(0,[z6,z0,z1,z2,z40,z3,z5]),(1,[z48,z15,z0,z1,z2,z3]),(0,[z0,z1,z43,z2,z3,z8,z5]),(0,[z592,z0,z1,z2,z3,z8,z5]),(0,[z0,z593,z1,z2,z3,z8,z5])],[(0,[z297,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z594]),(0,[z6,z0,z49,z1,z2,z3,z5]),(0,[z0,z376,z1,z2,z3,z8,z5]),(0,[z0,z1,z595,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z596,z8,z5]),(0,[z0,z597,z1,z2,z3,z8,z5]),(1,[z598,z1,z2,z3,z8,z5])],[(0,[z0,z1,z2,z3,z599,z8,z5]),(0,[z600,z0,z1,z2,z3,z8,z5])],[(0,[z119,z0,z1,z2,z29,z8,z5]),(0,[z48,z0,z1,z2,z3,z67,z8]),(0,[z0,z1,z411,z2,z3,z8,z5]),(0,[z0,z1,z601,z2,z3,z8,z5]),(1,[z0,z1,z56,z57,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z602]),(0,[z0,z1,z603,z2,z3,z8,z5]),(0,[z0,z1,z604,z2,z3,z8,z5])],[(0,[z0,z1,z2,z605,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z606,z5]),(0,[z119,z0,z86,z1,z2,z8,z5]),(0,[z0,z1,z2,z3,z607,z8,z5]),(0,[z0,z396,z1,z2,z3,z8,z5]),(0,[z0,z1,z608,z2,z3,z8,z5])],[(0,[z48,z0,z1,z9,z2,z3,z8]),(0,[z0,z1,z2,z3,z609,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z610]),(0,[z0,z1,z2,z611,z3,z8,z5])],[(0,[z0,z80,z1,z2,z3,z198,z5]),(0,[z142,z0,z1,z2,z3,z8,z5]),(0,[z28,z0,z1,z2,z27,z8,z5]),(0,[z7,z0,z1,z12,z2,z3,z8]),(0,[z0,z1,z2,z3,z612,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z613]),(0,[z0,z1,z2,z614,z3,z8,z5]),(0,[z0,z615,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z616,z3,z8,z5])],[(0,[z119,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z529]),(0,[z0,z1,z2,z457,z3,z8,z5]),(0,[z0,z49,z1,z68,z3,z8,z5]),(0,[z0,z617,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z618,z8,z5]),(0,[z619,z0,z1,z2,z3,z8,z5])]],
   [[(0,[z620,z0,z1,z2,z3,z8,z5]),(1,[z0,z2,z26,z3,z8,z5]),(0,[z0,z49,z87,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z621,z8,z5])],[(0,[z0,z1,z2,z3,z622,z8,z5]),(0,[z0,z1,z118,z2,z3,z27,z8]),(1,[z7,z1,z2,z3,z8,z102]),(0,[z0,z1,z2,z3,z8,z5,z623]),(0,[z0,z1,z2,z3,z624,z8,z5])],[(0,[z15,z0,z1,z2,z3,z27,z5]),(0,[z15,z0,z1,z2,z420,z3,z5]),(0,[z625,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z56,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z626,z8,z5])],[(0,[z104,z80,z1,z2,z3,z8,z5]),(0,[z0,z1,z108,z2,z3,z70,z5]),(0,[z0,z1,z50,z2,z3,z8,z5])],[(0,[z0,z1,z627,z2,z3,z8,z5]),(1,[z0,z1,z2,z3,z8,z310]),(0,[z15,z0,z1,z2,z3,z5,z111]),(0,[z7,z0,z0,z1,z2,z3,z8]),(0,[z89,z7,z0,z1,z2,z3,z8]),(0,[z0,z1,z2,z628,z3,z8,z5])],[(0,[z0,z1,z2,z629,z3,z8,z5]),(0,[z48,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z630,z2,z3,z8,z5])],[(0,[z0,z1,z159,z2,z3,z8,z5]),(0,[z15,z0,z1,z2,z3,z74,z5]),(0,[z0,z1,z9,z2,z3,z301,z8])],[(0,[z15,z0,z1,z56,z2,z3,z5]),(0,[z0,z1,z2,z3,z8,z291,z5]),(0,[z48,z0,z21,z1,z2,z3,z8]),(0,[z0,z631,z1,z2,z3,z8,z5]),(0,[z0,z2,z3,z8,z88,z5,z113])]],
   [[(0,[z430,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z632,z2,z3,z8,z5]),(0,[z0,z633,z1,z2,z3,z8,z5]),(0,[z598,z1,z2,z3,z8,z5,z35])],[(1,[z0,z1,z223,z3,z8,z5]),(0,[z0,z1,z2,z365,z3,z8,z5]),(0,[z48,z0,z1,z2,z40,z3,z8]),(0,[z634,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z635]),(0,[z0,z1,z2,z3,z8,z284,z5])],[(0,[z48,z0,z49,z1,z2,z3,z8]),(0,[z0,z1,z636,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z637,z8,z5])],[(0,[z0,z1,z51,z81,z2,z3,z8]),(1,[z0,z1,z361,z2,z3,z8]),(0,[z15,z0,z1,z2,z274,z3,z5]),(0,[z89,z15,z0,z1,z2,z3,z5]),(0,[z42,z7,z0,z1,z2,z3,z8]),(0,[z7,z0,z1,z2,z3,z8,z88]),(0,[z0,z1,z2,z638,z3,z8,z5]),(0,[z0,z1,z2,z3,z639,z8,z5]),(0,[z0,z1,z2,z3,z640,z8,z5]),(0,[z598,z0,z1,z2,z3,z8,z5])],[(0,[z142,z0,z1,z56,z3,z8,z5]),(0,[z15,z7,z0,z1,z2,z3,z8]),(1,[z0,z1,z527,z2,z3,z8]),(0,[z0,z1,z2,z641,z3,z8,z5]),(0,[z0,z1,z642,z2,z3,z8,z5]),(0,[z0,z1,z2,z643,z3,z8,z5])],[(1,[z0,z1,z2,z3,z8,z123]),(0,[z15,z0,z1,z2,z46,z3,z5]),(0,[z15,z0,z14,z1,z2,z3,z5]),(0,[z0,z1,z527,z2,z3,z74,z8]),(0,[z0,z1,z2,z644,z3,z8,z5]),(0,[z0,z1,z2,z645,z3,z8,z5]),(0,[z0,z1,z50,z2,z3,z22,z5])],[(0,[z0,z1,z85,z2,z3,z8,z5]),(0,[z6,z0,z1,z2,z3,z5,z35]),(0,[z15,z0,z1,z19,z2,z3,z5]),(0,[z0,z1,z646,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z647,z8,z5]),(0,[z0,z1,z9,z3,z301,z8,z5]),(0,[z0,z648,z1,z2,z3,z8,z5])],[(0,[z15,z0,z1,z2,z3,z5,z389]),(0,[z48,z0,z1,z34,z2,z3,z8]),(0,[z0,z49,z68,z2,z3,z8,z5])]],
   [[(0,[z6,z1,z2,z3,z8,z105,z5]),(0,[z15,z7,z0,z1,z2,z3,z5]),(0,[z0,z69,z2,z3,z8,z284,z5]),(0,[z0,z1,z2,z3,z649,z8,z5]),(1,[z0,z1,z2,z39,z5,z59]),(1,[z0,z1,z2,z40,z8,z111])],[(0,[z0,z650,z1,z2,z3,z8,z5]),(1,[z48,z7,z1,z2,z3,z8]),(0,[z0,z1,z2,z3,z8,z5,z5]),(0,[z0,z651,z1,z2,z3,z8,z5]),(0,[z0,z1,z652,z2,z3,z8,z5])],[(0,[z42,z15,z0,z1,z2,z3,z5]),(0,[z7,z0,z64,z1,z2,z3,z8]),(0,[z7,z0,z1,z2,z3,z8,z59]),(0,[z42,z0,z1,z2,z3,z8,z113])],[(0,[z0,z1,z361,z2,z3,z8,z5]),(0,[z0,z1,z2,z223,z3,z8,z5]),(0,[z15,z15,z0,z1,z2,z3,z5]),(0,[z0,z1,z653,z2,z3,z8,z5]),(0,[z0,z1,z654,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z655,z5])],[(1,[z0,z1,z473,z2,z8,z5]),(0,[z0,z1,z2,z3,z656,z8,z5]),(0,[z0,z657,z1,z2,z3,z8,z5])],[(0,[z15,z0,z1,z68,z2,z3,z5]),(1,[z0,z1,z2,z3,z368,z8])],[(0,[z36,z0,z2,z33,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z658]),(0,[z659,z0,z1,z2,z3,z8,z5]),(0,[z0,z396,z2,z3,z8,z5,z10]),(0,[z0,z1,z2,z3,z8,z5,z660]),(0,[z0,z661,z1,z2,z3,z8,z5])],[(0,[z61,z0,z1,z156,z3,z8,z5]),(0,[z15,z0,z1,z73,z2,z3,z5]),(0,[z0,z1,z56,z2,z57,z8,z5]),(0,[z0,z1,z2,z3,z57,z8,z5])]],
   [[(1,[z0,z650,z2,z3,z8,z5]),(0,[z15,z0,z1,z2,z29,z3,z5]),(0,[z6,z0,z1,z168,z2,z3,z5]),(0,[z0,z1,z662,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z663,z8,z5]),(0,[z0,z1,z2,z3,z664,z8,z5]),(0,[z0,z1,z665,z2,z3,z8,z5])],[(0,[z6,z0,z87,z1,z2,z3,z5]),(0,[z15,z0,z86,z1,z2,z3,z5]),(0,[z48,z0,z1,z2,z3,z458,z8]),(0,[z0,z1,z2,z3,z666,z8,z5]),(0,[z667,z0,z1,z2,z3,z8,z5]),(0,[z0,z64,z2,z33,z3,z8,z5]),(0,[z0,z668,z1,z2,z3,z8,z5]),(0,[z669,z0,z1,z2,z3,z8,z5])],[(0,[z36,z6,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z160,z8,z5]),(0,[z0,z1,z341,z2,z3,z27,z5]),(1,[z28,z1,z2,z29,z8,z5]),(0,[z346,z15,z0,z1,z2,z3,z5]),(0,[z100,z48,z0,z1,z2,z3,z8]),(0,[z0,z1,z670,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z671,z8,z5])],[(0,[z0,z1,z2,z31,z3,z8,z5]),(1,[z0,z1,z2,z3,z543,z8]),(0,[z0,z1,z672,z2,z3,z8,z5]),(0,[z0,z1,z56,z2,z39,z8,z5])],[(0,[z0,z1,z2,z3,z673,z8,z5]),(0,[z0,z1,z674,z2,z3,z8,z5])],[(0,[z0,z675,z1,z2,z3,z8,z5]),(0,[z6,z0,z1,z2,z3,z450,z5]),(0,[z0,z1,z2,z314,z3,z8,z5]),(0,[z378,z7,z0,z1,z2,z3,z8])],[(0,[z104,z0,z87,z2,z3,z8,z5]),(0,[z7,z0,z1,z2,z3,z176,z8]),(0,[z0,z1,z2,z3,z676,z8,z5])],[(0,[z0,z218,z1,z2,z3,z8,z5]),(0,[z15,z0,z1,z2,z3,z301,z5]),(0,[z0,z87,z1,z3,z301,z8,z5]),(0,[z0,z1,z407,z2,z274,z3,z8]),(0,[z0,z1,z2,z3,z8,z5,z677])]],
   [[(0,[z48,z0,z1,z662,z2,z3,z8]),(0,[z48,z0,z1,z2,z3,z8,z130]),(0,[z0,z1,z2,z3,z8,z5,z678])],[],[(0,[z0,z1,z2,z3,z8,z5,z679]),(0,[z0,z1,z2,z29,z3,z525,z8]),(0,[z0,z1,z2,z3,z525,z8,z5]),(0,[z0,z1,z2,z3,z353,z8,z5]),(0,[z0,z1,z2,z427,z3,z8,z5]),(0,[z0,z1,z50,z2,z3,z5,z59]),(0,[z0,z1,z12,z2,z40,z8,z5])],[(0,[z0,z1,z2,z3,z680,z8,z5]),(0,[z142,z61,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z681]),(0,[z89,z6,z0,z1,z2,z3,z5]),(0,[z7,z0,z1,z2,z494,z3,z8]),(0,[z7,z0,z1,z2,z156,z3,z8]),(0,[z0,z1,z682,z2,z3,z8,z5]),(0,[z683,z0,z1,z2,z3,z8,z5])],[(0,[z0,z1,z2,z29,z3,z8,z5]),(0,[z7,z0,z1,z2,z3,z157,z8]),(0,[z317,z48,z0,z1,z2,z3,z8]),(0,[z0,z49,z1,z43,z3,z8,z5]),(0,[z684,z0,z1,z2,z3,z8,z5])],[(0,[z0,z1,z2,z3,z284,z5,z35]),(0,[z685,z0,z1,z2,z3,z8,z5])],[(0,[z6,z0,z1,z2,z3,z27,z5]),(0,[z686,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z176,z8,z5]),(1,[z0,z1,z2,z217,z8,z5])],[(0,[z0,z650,z2,z3,z27,z8,z5]),(0,[z7,z0,z1,z2,z3,z67,z8]),(0,[z0,z1,z687,z2,z3,z8,z5])]],
   [[(0,[z104,z0,z81,z2,z3,z8,z5]),(0,[z6,z0,z1,z2,z3,z5,z111]),(0,[z48,z0,z1,z2,z3,z8,z35]),(0,[z0,z1,z688,z2,z3,z8,z5]),(1,[z0,z1,z2,z3,z384,z5]),(0,[z0,z1,z2,z3,z22,z8,z5]),(0,[z0,z1,z73,z2,z3,z13,z8]),(0,[z0,z1,z2,z3,z8,z5,z689])],[(0,[z7,z0,z1,z9,z2,z3,z8]),(0,[z48,z0,z1,z168,z2,z3,z8]),(0,[z0,z1,z3,z301,z8,z5,z10]),(0,[z0,z1,z2,z13,z8,z5,z111]),(0,[z0,z1,z2,z3,z67,z5,z35])],[(0,[z6,z0,z1,z2,z3,z74,z5]),(1,[z0,z1,z106,z2,z3,z5]),(0,[z48,z0,z87,z1,z2,z3,z8]),(0,[z0,z1,z2,z3,z690,z8,z5]),(0,[z0,z1,z2,z691,z3,z8,z5]),(0,[z0,z692,z1,z2,z3,z8,z5])],[(0,[z15,z6,z0,z1,z2,z3,z5]),(0,[z6,z0,z1,z56,z2,z3,z5]),(0,[z0,z1,z693,z2,z3,z8,z5]),(0,[z694,z0,z1,z2,z3,z8,z5]),(0,[z0,z1,z695,z2,z3,z8,z5])],[(0,[z1,z2,z3,z74,z8,z105,z5]),(0,[z0,z1,z257,z2,z274,z3,z8]),(0,[z0,z1,z19,z2,z39,z3,z5]),(0,[z0,z1,z2,z3,z8,z5,z696])],[(0,[z697,z0,z1,z2,z3,z8,z5]),(0,[z104,z0,z68,z2,z3,z8,z5]),(0,[z119,z0,z1,z56,z2,z8,z5]),(0,[z0,z1,z2,z698,z3,z8,z5]),(0,[z0,z1,z47,z2,z3,z8,z5]),(0,[z0,z699,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z700,z5]),(0,[z0,z87,z1,z274,z3,z8,z5]),(0,[z0,z1,z701,z2,z3,z8,z5])],[(0,[z702,z0,z1,z2,z3,z8,z5]),(0,[z0,z14,z1,z2,z3,z8,z113]),(0,[z0,z1,z2,z3,z8,z703,z5]),(0,[z704,z0,z1,z2,z3,z8,z5])],[(0,[z0,z137,z1,z81,z2,z8,z5]),(0,[z0,z1,z2,z705,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z5,z706])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z6,z7,z1,z2,z46,z3]),(0,[z0,z1,z223,z3,z8,z5]),(0,[z0,z1,z707,z2,z3,z8]),(0,[z0,z1,z168,z420,z3,z5]),(0,[z708,z0,z1,z2,z3,z8]),(0,[z0,z1,z709,z2,z3,z5])],[(0,[z0,z45,z2,z3,z8,z5]),(0,[z0,z87,z350,z3,z8,z5]),(0,[z28,z0,z650,z2,z8,z5]),(0,[z15,z0,z1,z2,z3,z710])],[(0,[z0,z1,z361,z2,z3,z8]),(0,[z61,z1,z159,z3,z8,z270]),(0,[z0,z1,z118,z341,z2,z3]),(0,[z0,z1,z2,z3,z525,z109]),(0,[z711,z0,z1,z2,z3,z5]),(0,[z7,z0,z712,z1,z3,z8]),(0,[z0,z1,z3,z301,z713,z8])],[(0,[z7,z0,z1,z190,z2,z3]),(0,[z0,z1,z2,z3,z714,z5]),(0,[z0,z1,z118,z223,z3,z8]),(0,[z0,z1,z715,z2,z3,z8]),(0,[z0,z1,z716,z3,z8,z5])],[(0,[z0,z283,z218,z1,z8,z5]),(0,[z0,z2,z717,z3,z8,z5]),(0,[z6,z0,z1,z2,z3,z160]),(0,[z1,z2,z3,z8,z130,z125]),(0,[z1,z2,z3,z8,z5,z718])],[(0,[z0,z1,z2,z719,z3,z8]),(0,[z0,z1,z720,z2,z3,z8]),(0,[z6,z7,z1,z2,z3,z8]),(0,[z0,z721,z2,z3,z8,z5]),(0,[z0,z1,z43,z3,z8,z133]),(0,[z42,z0,z2,z3,z8,z722])],[(0,[z0,z1,z723,z2,z3,z5]),(0,[z6,z0,z313,z2,z3,z5]),(0,[z1,z2,z3,z8,z5,z724]),(0,[z0,z1,z72,z39,z8,z5])],[(0,[z0,z1,z2,z3,z725,z8]),(0,[z6,z1,z2,z3,z726,z5]),(0,[z727,z0,z1,z2,z3,z5]),(0,[z0,z1,z156,z8,z5,z395])]],
   [[(0,[z44,z0,z82,z1,z3,z8]),(0,[z0,z1,z2,z3,z375,z52]),(0,[z6,z7,z1,z2,z3,z10]),(0,[z1,z2,z3,z8,z728,z5]),(0,[z48,z0,z729,z2,z3,z8]),(0,[z730,z0,z1,z2,z8,z5]),(0,[z0,z1,z2,z3,z731,z5])],[(0,[z0,z1,z2,z3,z8,z732]),(0,[z0,z2,z3,z733,z8,z5]),(0,[z0,z1,z2,z3,z734,z8]),(0,[z280,z0,z1,z2,z526,z5]),(0,[z735,z0,z1,z3,z8,z5]),(0,[z89,z0,z2,z3,z736,z5]),(0,[z0,z1,z2,z3,z737,z5])],[(0,[z6,z0,z283,z1,z3,z5]),(0,[z6,z0,z1,z2,z3,z270]),(0,[z0,z1,z738,z3,z8,z5]),(0,[z0,z1,z43,z246,z3,z8]),(0,[z0,z1,z9,z457,z3,z8]),(0,[z0,z1,z2,z39,z368,z59])],[(0,[z0,z1,z2,z3,z5,z739]),(0,[z0,z1,z473,z2,z8,z5]),(0,[z0,z1,z2,z3,z740,z8]),(0,[z0,z1,z2,z3,z8,z741]),(0,[z0,z1,z2,z742,z8,z5]),(0,[z0,z1,z743,z3,z8,z5])],[(0,[z0,z1,z190,z2,z3,z5]),(0,[z48,z234,z0,z1,z2,z3]),(0,[z61,z1,z744,z3,z8,z5]),(0,[z6,z7,z1,z159,z2,z3]),(0,[z6,z0,z1,z745,z2,z5]),(0,[z6,z0,z746,z1,z2,z5]),(0,[z7,z0,z69,z2,z3,z284]),(0,[z185,z0,z662,z2,z3,z8]),(0,[z48,z0,z49,z68,z3,z8]),(0,[z0,z1,z19,z3,z5,z98]),(0,[z196,z0,z1,z2,z39,z5])],[(0,[z0,z1,z747,z3,z8,z5]),(0,[z0,z1,z748,z2,z8,z5]),(0,[z0,z1,z2,z3,z8,z749]),(0,[z1,z2,z3,z74,z8,z750]),(0,[z0,z1,z751,z2,z3,z5]),(0,[z206,z598,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z198,z5]),(0,[z142,z1,z253,z46,z3,z8]),(0,[z0,z1,z2,z3,z8,z752]),(0,[z119,z650,z2,z27,z8,z5]),(0,[z15,z6,z7,z1,z2,z3]),(0,[z6,z357,z1,z2,z3,z5]),(0,[z7,z1,z421,z2,z3,z8]),(0,[z48,z1,z2,z3,z8,z502]),(0,[z115,z0,z86,z2,z8,z5]),(0,[z753,z0,z1,z2,z3,z8]),(0,[z0,z1,z108,z73,z2,z3])],[(0,[z7,z0,z1,z2,z3,z8]),(0,[z0,z650,z2,z3,z8,z5]),(0,[z0,z1,z3,z754,z8,z5]),(0,[z0,z1,z755,z2,z3,z5]),(0,[z119,z15,z1,z2,z27,z5]),(0,[z0,z2,z3,z756,z8,z5]),(0,[z28,z1,z2,z29,z525,z8]),(0,[z0,z1,z2,z3,z8,z757])]],
   [[(0,[z36,z6,z7,z1,z2,z3])],[(0,[z36,z555,z2,z3,z8,z5]),(0,[z28,z1,z2,z29,z8,z5]),(0,[z6,z0,z758,z2,z3,z5]),(0,[z6,z0,z21,z1,z156,z5]),(0,[z6,z0,z1,z43,z3,z10]),(0,[z0,z1,z2,z3,z8,z759]),(0,[z0,z1,z2,z3,z8,z760]),(0,[z0,z657,z2,z3,z284,z5])],[(0,[z0,z2,z3,z8,z722,z5]),(0,[z0,z1,z212,z2,z3,z5]),(1,[z0,z1,z3,z713,z8])],[(0,[z0,z1,z3,z761,z8,z5]),(0,[z6,z0,z1,z407,z2,z3]),(0,[z7,z1,z2,z3,z8,z728])],[(0,[z0,z1,z2,z3,z762,z5]),(0,[z763,z1,z2,z3,z8,z5])],[(0,[z0,z218,z1,z2,z8,z5]),(0,[z48,z0,z82,z1,z3,z8]),(0,[z0,z1,z2,z3,z764,z5]),(0,[z1,z2,z3,z765,z8,z5]),(0,[z89,z6,z7,z1,z2,z3]),(0,[z15,z1,z421,z2,z3,z5])],[(0,[z15,z0,z1,z2,z3,z5]),(0,[z423,z6,z1,z2,z3,z5]),(0,[z619,z7,z1,z2,z3,z8]),(1,[z0,z1,z3,z766,z5]),(0,[z0,z1,z2,z767,z8,z5])],[(0,[z142,z6,z1,z46,z3,z5]),(0,[z48,z0,z1,z405,z3,z8]),(0,[z6,z7,z1,z2,z3,z157])]],
   [[(0,[z0,z1,z2,z3,z8,z768]),(0,[z61,z6,z1,z159,z3,z5]),(1,[z1,z2,z769,z8,z5]),(0,[z15,z0,z1,z118,z2,z3]),(0,[z6,z7,z1,z2,z3,z57]),(0,[z48,z0,z1,z212,z2,z3]),(1,[z0,z2,z3,z736,z5]),(0,[z0,z1,z12,z2,z13,z8])],[(0,[z0,z1,z2,z3,z770,z8]),(0,[z6,z0,z650,z2,z3,z5]),(0,[z7,z0,z1,z341,z2,z3]),(0,[z28,z370,z1,z2,z8,z5]),(0,[z6,z7,z1,z2,z3,z105]),(0,[z0,z1,z2,z3,z5,z771]),(0,[z0,z1,z2,z3,z772,z8])],[(0,[z0,z218,z1,z190,z2,z5]),(0,[z347,z0,z87,z3,z8,z5]),(0,[z1,z2,z3,z769,z8,z5]),(0,[z7,z0,z1,z223,z3,z8]),(0,[z0,z1,z773,z3,z8,z5]),(0,[z15,z6,z1,z2,z3,z5]),(0,[z0,z1,z2,z314,z22,z5]),(0,[z6,z7,z1,z2,z3,z70]),(0,[z206,z0,z1,z2,z3,z485]),(0,[z7,z1,z336,z2,z3,z8]),(0,[z94,z0,z1,z34,z3,z8]),(0,[z0,z1,z3,z8,z766,z5]),(0,[z0,z1,z2,z774,z8,z111])],[(0,[z0,z1,z2,z3,z8,z775]),(0,[z227,z7,z1,z2,z3,z8]),(0,[z776,z1,z2,z3,z8,z5]),(0,[z0,z1,z3,z157,z766,z5])],[(0,[z0,z1,z2,z3,z8,z777]),(0,[z0,z1,z778,z2,z3,z5]),(0,[z100,z6,z7,z1,z2,z3]),(0,[z6,z7,z1,z108,z2,z3]),(0,[z7,z0,z1,z2,z3,z384]),(0,[z0,z1,z779,z2,z3,z8])],[(0,[z0,z1,z85,z361,z2,z3]),(0,[z6,z0,z1,z257,z2,z3]),(0,[z7,z0,z1,z2,z3,z353]),(0,[z0,z1,z2,z217,z8,z5])],[(0,[z0,z68,z629,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z780]),(0,[z0,z1,z2,z781,z8,z5]),(0,[z0,z1,z3,z782,z8,z5]),(0,[z48,z1,z285,z2,z3,z8]),(0,[z783,z0,z1,z2,z3,z8])],[(0,[z0,z87,z1,z407,z3,z8]),(0,[z0,z1,z2,z3,z384,z5])]],
   [[(0,[z0,z1,z784,z2,z8,z5]),(0,[z0,z1,z257,z2,z3,z8]),(0,[z0,z1,z56,z211,z3,z5]),(0,[z0,z21,z1,z483,z8,z5]),(0,[z530,z0,z1,z108,z2,z3])],[(0,[z36,z785,z2,z3,z8,z5]),(0,[z0,z86,z415,z2,z8,z5]),(0,[z15,z0,z1,z223,z3,z5]),(0,[z28,z668,z1,z2,z8,z5]),(0,[z15,z7,z0,z1,z2,z3]),(0,[z48,z0,z1,z56,z57,z8]),(0,[z0,z1,z12,z2,z458,z8]),(0,[z0,z1,z786,z2,z3,z5]),(1,[z0,z1,z56,z211,z5])],[(0,[z7,z0,z1,z168,z3,z157]),(0,[z787,z0,z1,z2,z3,z5]),(0,[z0,z2,z3,z8,z5,z788])],[(0,[z6,z7,z1,z2,z29,z3]),(0,[z182,z0,z1,z2,z3,z35]),(0,[z6,z1,z338,z2,z3,z5]),(0,[z0,z1,z2,z3,z8,z750]),(0,[z0,z14,z556,z2,z3,z8]),(0,[z0,z1,z72,z2,z39,z5])],[(0,[z36,z48,z81,z2,z3,z8]),(1,[z6,z7,z1,z2,z3]),(0,[z6,z7,z1,z2,z314,z3]),(0,[z377,z7,z1,z2,z3,z8]),(0,[z0,z1,z168,z3,z766,z5]),(0,[z55,z598,z1,z2,z3,z8])],[(0,[z0,z1,z789,z2,z3,z8]),(0,[z0,z1,z2,z3,z8,z270]),(0,[z0,z1,z118,z405,z3,z8]),(0,[z6,z7,z1,z277,z2,z3]),(0,[z0,z1,z2,z3,z596,z35]),(0,[z0,z14,z2,z3,z8,z722]),(0,[z0,z1,z2,z3,z713,z8]),(0,[z0,z1,z72,z39,z5,z59]),(0,[z790,z1,z2,z3,z8,z5])],[(0,[z0,z1,z253,z23,z2,z3]),(0,[z48,z15,z6,z1,z2,z3]),(0,[z6,z7,z1,z2,z3,z88]),(0,[z598,z1,z2,z3,z284,z5]),(0,[z0,z1,z156,z791,z8,z5])],[(0,[z0,z1,z792,z2,z3,z8]),(0,[z0,z793,z1,z3,z8,z5])]],
   [[(0,[z6,z0,z1,z794,z3,z5]),(0,[z6,z1,z2,z3,z5,z207]),(0,[z7,z0,z1,z2,z795,z8]),(0,[z796,z0,z1,z2,z3,z8]),(0,[z797,z0,z1,z2,z3,z8])],[(0,[z0,z798,z1,z3,z8,z5]),(0,[z0,z1,z23,z361,z2,z3]),(0,[z48,z6,z7,z1,z2,z3]),(0,[z15,z1,z527,z2,z3,z74]),(0,[z7,z1,z2,z3,z491,z8]),(0,[z0,z1,z34,z3,z8,z10]),(0,[z0,z799,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z766,z5])],[(0,[z0,z137,z82,z1,z8,z5]),(0,[z119,z398,z1,z2,z8,z5]),(0,[z297,z6,z7,z1,z2,z3]),(0,[z48,z669,z1,z2,z3,z8]),(0,[z48,z0,z86,z2,z176,z8]),(0,[z48,z0,z69,z2,z3,z284])],[(0,[z0,z1,z2,z8,z5,z800]),(0,[z48,z0,z1,z2,z3,z375]),(0,[z0,z1,z2,z31,z3,z5]),(0,[z15,z0,z1,z255,z2,z3]),(0,[z7,z424,z1,z2,z3,z8]),(0,[z48,z0,z1,z19,z3,z16]),(0,[z0,z801,z1,z2,z3,z8])],[(0,[z0,z1,z2,z3,z802,z5]),(0,[z142,z1,z361,z46,z3,z8]),(0,[z0,z803,z2,z3,z8,z5])],[(0,[z0,z1,z2,z804,z8,z5]),(0,[z0,z1,z2,z3,z805,z5]),(0,[z6,z7,z1,z9,z2,z3]),(0,[z6,z7,z1,z2,z3,z59]),(1,[z0,z396,z43,z3,z8]),(0,[z0,z1,z2,z806,z3,z5]),(0,[z598,z1,z2,z3,z8,z111]),(0,[z598,z1,z2,z3,z67,z5])],[(0,[z0,z1,z2,z3,z8,z52]),(0,[z0,z1,z51,z2,z3,z8]),(0,[z6,z7,z1,z20,z2,z3]),(0,[z0,z376,z2,z3,z70,z5]),(0,[z48,z15,z1,z2,z3,z74]),(0,[z566,z7,z1,z2,z3,z8]),(0,[z0,z112,z3,z8,z88,z5]),(0,[z1,z2,z3,z8,z5,z807])],[(0,[z36,z44,z81,z2,z3,z8]),(0,[z0,z1,z2,z3,z5,z24]),(0,[z206,z6,z7,z1,z2,z3]),(0,[z6,z1,z2,z3,z5,z247]),(0,[z0,z1,z2,z3,z808,z8]),(0,[z0,z396,z3,z301,z8,z5]),(0,[z0,z1,z2,z3,z67,z35])]],
   [[(0,[z0,z1,z2,z3,z8,z809]),(0,[z7,z28,z1,z2,z29,z8]),(0,[z303,z0,z1,z2,z314,z5]),(0,[z6,z7,z1,z2,z3,z22]),(0,[z15,z0,z1,z810,z3,z5]),(0,[z0,z1,z2,z71,z8,z5]),(0,[z0,z1,z751,z2,z3,z35])],[(0,[z142,z313,z46,z3,z8,z5]),(0,[z6,z0,z2,z26,z3,z5]),(0,[z182,z0,z1,z2,z3,z529]),(0,[z42,z15,z0,z2,z3,z88]),(0,[z7,z0,z49,z68,z3,z8]),(0,[z811,z1,z2,z3,z8,z5]),(0,[z0,z1,z812,z3,z8,z5])],[(0,[z15,z424,z1,z2,z3,z5]),(0,[z0,z813,z1,z2,z3,z8]),(0,[z0,z814,z2,z3,z8,z5])],[(0,[z0,z1,z815,z2,z3,z8]),(0,[z6,z7,z1,z2,z3,z406]),(0,[z816,z0,z1,z2,z3,z8])],[(0,[z0,z2,z3,z8,z5,z817]),(0,[z119,z48,z1,z2,z27,z8]),(0,[z0,z86,z2,z176,z8,z5]),(0,[z0,z1,z2,z3,z8,z818]),(1,[z0,z1,z791,z8,z5]),(0,[z0,z1,z156,z211,z3,z5]),(0,[z819,z1,z2,z3,z8,z5])],[(0,[z0,z313,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z820]),(0,[z119,z0,z1,z405,z8,z5]),(0,[z462,z0,z1,z43,z3,z8]),(0,[z0,z1,z821,z2,z3,z8]),(0,[z0,z2,z742,z176,z8,z5])],[(0,[z36,z0,z82,z3,z8,z5]),(0,[z6,z0,z1,z72,z3,z5]),(0,[z7,z0,z87,z274,z3,z8]),(0,[z0,z1,z2,z822,z3,z8])],[(0,[z15,z28,z1,z2,z29,z5]),(0,[z275,z0,z1,z2,z3,z291]),(0,[z15,z0,z1,z2,z217,z5]),(0,[z823,z0,z1,z2,z3,z5])]],
   [[(0,[z48,z0,z213,z1,z2,z8]),(0,[z0,z2,z3,z8,z5,z824]),(0,[z0,z1,z825,z3,z8,z5]),(0,[z15,z0,z49,z68,z3,z5]),(0,[z48,z692,z1,z2,z3,z8]),(0,[z1,z2,z3,z8,z5,z826]),(0,[z0,z1,z50,z72,z3,z5])],[(0,[z55,z0,z1,z2,z3,z406]),(0,[z6,z7,z49,z1,z2,z3]),(0,[z6,z7,z1,z2,z3,z176]),(0,[z199,z0,z1,z2,z365,z5]),(0,[z0,z1,z2,z3,z8,z827]),(0,[z0,z1,z2,z22,z828,z5])],[(0,[z36,z190,z81,z2,z3,z5]),(0,[z7,z0,z82,z1,z3,z8]),(0,[z0,z1,z2,z3,z829,z5]),(0,[z0,z1,z2,z3,z8,z830]),(0,[z386,z6,z1,z2,z3,z5]),(0,[z6,z7,z1,z2,z3,z529]),(0,[z0,z1,z2,z831,z8,z5]),(0,[z0,z1,z2,z3,z832,z5]),(0,[z833,z0,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z834,z5]),(0,[z0,z1,z118,z2,z3,z8]),(0,[z6,z0,z1,z9,z3,z301]),(0,[z7,z0,z1,z411,z2,z3]),(0,[z0,z87,z17,z3,z8,z5]),(0,[z0,z1,z2,z835,z8,z5])],[(0,[z0,z1,z2,z3,z836,z5]),(0,[z0,z1,z2,z837,z8,z5]),(0,[z0,z1,z2,z3,z120,z5]),(0,[z7,z0,z1,z405,z3,z8]),(0,[z1,z2,z29,z769,z8,z5]),(0,[z136,z7,z1,z2,z3,z8]),(0,[z0,z14,z2,z3,z8,z133]),(0,[z838,z0,z1,z2,z3,z8])],[(0,[z0,z1,z253,z85,z2,z3]),(0,[z0,z1,z2,z3,z8,z839]),(0,[z28,z1,z2,z29,z8,z310]),(0,[z0,z1,z2,z3,z840,z5]),(0,[z6,z1,z459,z2,z3,z5]),(0,[z15,z0,z87,z274,z3,z5]),(0,[z7,z0,z1,z212,z2,z3]),(0,[z0,z1,z2,z494,z13,z8])],[(0,[z0,z1,z841,z2,z3,z8]),(0,[z0,z1,z2,z3,z842,z5]),(0,[z378,z0,z20,z2,z3,z8]),(0,[z0,z843,z1,z2,z3,z8]),(0,[z0,z1,z2,z3,z8,z844]),(0,[z0,z1,z19,z3,z766,z5])],[(0,[z0,z1,z2,z3,z160,z24]),(0,[z0,z1,z845,z3,z8,z5]),(0,[z846,z0,z1,z2,z3,z8])]],
   [[(0,[z0,z1,z847,z3,z8,z5]),(0,[z142,z1,z744,z3,z8,z5]),(0,[z142,z45,z46,z3,z8,z5]),(0,[z0,z650,z223,z3,z8,z5]),(0,[z6,z7,z21,z1,z2,z3]),(0,[z48,z0,z2,z3,z8,z266]),(0,[z0,z1,z2,z848,z8,z5]),(0,[z0,z1,z849,z3,z8,z5]),(0,[z0,z1,z56,z236,z8,z5])],[(0,[z15,z0,z82,z1,z3,z5]),(0,[z0,z1,z2,z3,z8,z850]),(0,[z0,z1,z2,z3,z8,z851]),(0,[z6,z0,z1,z2,z3,z256]),(0,[z15,z315,z1,z2,z3,z5]),(0,[z48,z0,z1,z3,z90,z8]),(1,[z0,z2,z3,z8,z722]),(0,[z0,z1,z3,z713,z8,z10])],[(0,[z15,z0,z1,z361,z2,z3]),(0,[z0,z1,z2,z3,z852,z5]),(0,[z229,z6,z7,z1,z2,z3]),(0,[z7,z0,z1,z2,z3,z381])],[(0,[z785,z81,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z853]),(0,[z0,z1,z2,z3,z198,z123]),(0,[z0,z1,z341,z2,z3,z5]),(0,[z15,z0,z1,z405,z3,z5]),(0,[z6,z7,z1,z2,z40,z3]),(0,[z0,z1,z108,z2,z3,z132]),(0,[z0,z1,z2,z3,z854,z8]),(0,[z855,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z856,z3,z5])],[(0,[z234,z0,z218,z1,z2,z5]),(0,[z0,z857,z2,z3,z8,z5]),(0,[z346,z0,z294,z2,z3,z5]),(0,[z208,z0,z1,z73,z2,z3])],[(0,[z0,z1,z858,z3,z8,z5]),(0,[z0,z1,z2,z8,z5,z859]),(0,[z0,z1,z2,z3,z353,z5]),(0,[z48,z6,z1,z2,z3,z105]),(0,[z0,z407,z68,z2,z3,z8])],[(0,[z6,z7,z1,z81,z2,z3]),(0,[z0,z2,z31,z26,z3,z5]),(0,[z7,z0,z1,z56,z57,z8])],[(0,[z0,z1,z2,z3,z8,z860]),(0,[z0,z2,z3,z861,z8,z5]),(0,[z0,z1,z2,z3,z862,z5]),(0,[z0,z1,z2,z3,z863,z8]),(0,[z6,z598,z1,z2,z3,z5]),(0,[z15,z0,z1,z845,z3,z5]),(0,[z0,z14,z112,z2,z3,z8]),(0,[z864,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z791,z8,z5])]],
   [[(0,[z36,z7,z81,z2,z3,z8]),(0,[z0,z49,z474,z3,z8,z5]),(0,[z0,z712,z1,z3,z8,z5])],[(0,[z0,z1,z56,z25,z8,z5]),(0,[z119,z1,z2,z31,z27,z5]),(0,[z0,z1,z2,z3,z8,z865]),(0,[z0,z1,z866,z2,z3,z5]),(0,[z0,z1,z212,z56,z57,z5]),(0,[z0,z1,z19,z3,z5,z16])],[(0,[z0,z313,z253,z2,z3,z8]),(0,[z6,z685,z1,z2,z3,z5]),(0,[z55,z6,z7,z1,z2,z3]),(0,[z206,z0,z1,z108,z2,z3]),(0,[z7,z1,z106,z2,z3,z102])],[(0,[z15,z0,z1,z2,z3,z123]),(0,[z0,z1,z2,z3,z8,z867]),(0,[z0,z1,z2,z3,z8,z868]),(0,[z430,z0,z376,z2,z3,z5]),(0,[z6,z0,z1,z869,z3,z5]),(0,[z15,z0,z1,z2,z3,z125])],[(0,[z44,z0,z218,z1,z2,z8]),(0,[z0,z1,z2,z3,z870,z5]),(0,[z0,z871,z2,z3,z8,z5]),(0,[z6,z7,z1,z2,z3,z5]),(0,[z0,z872,z2,z3,z8,z5])],[(0,[z0,z1,z869,z3,z8,z5]),(0,[z6,z7,z1,z2,z39,z3]),(0,[z15,z0,z1,z56,z57,z5]),(0,[z0,z49,z873,z3,z8,z5]),(0,[z0,z1,z2,z3,z874,z5])],[(0,[z0,z1,z341,z223,z3,z5]),(0,[z48,z28,z1,z2,z29,z8]),(0,[z1,z2,z3,z74,z5,z247]),(0,[z0,z1,z2,z3,z67,z466]),(0,[z48,z0,z1,z2,z217,z8]),(0,[z0,z1,z2,z875,z8,z5]),(0,[z0,z1,z3,z876,z8,z5])],[(0,[z0,z82,z1,z190,z3,z5]),(0,[z0,z1,z2,z3,z8,z877]),(0,[z0,z878,z2,z3,z8,z5]),(0,[z453,z0,z1,z254,z3,z5]),(0,[z6,z158,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z879,z8]),(0,[z7,z0,z86,z2,z176,z8]),(0,[z0,z87,z257,z274,z3,z8]),(0,[z0,z1,z2,z3,z880,z5]),(0,[z0,z1,z9,z77,z3,z8]),(0,[z0,z396,z43,z3,z8,z10])]],
   [[(0,[z36,z137,z81,z2,z8,z5]),(0,[z7,z0,z1,z2,z3,z375]),(0,[z0,z1,z2,z3,z881,z5]),(0,[z6,z0,z49,z68,z3,z5]),(0,[z7,z0,z1,z19,z3,z16]),(0,[z48,z0,z1,z3,z58,z8]),(0,[z0,z1,z882,z3,z8,z5]),(0,[z598,z1,z2,z3,z67,z35])],[(0,[z0,z1,z883,z2,z3,z8])],[(0,[z48,z0,z1,z2,z31,z3]),(0,[z6,z1,z2,z408,z3,z5]),(0,[z15,z0,z1,z2,z40,z111]),(0,[z0,z396,z2,z3,z8,z5])],[(0,[z0,z1,z884,z2,z3,z5]),(0,[z48,z0,z1,z2,z3,z24]),(0,[z6,z7,z1,z19,z2,z3]),(0,[z0,z1,z2,z3,z885,z5]),(0,[z115,z7,z1,z2,z3,z8]),(0,[z0,z1,z886,z3,z8,z5]),(0,[z0,z1,z2,z39,z5,z98]),(0,[z0,z887,z2,z3,z8,z5]),(0,[z0,z888,z2,z3,z8,z5])],[(0,[z6,z683,z1,z2,z3,z5]),(0,[z15,z0,z1,z2,z3,z368]),(0,[z7,z1,z184,z2,z3,z8]),(0,[z48,z0,z87,z274,z3,z8]),(0,[z889,z0,z1,z2,z3,z5])],[(0,[z0,z1,z890,z2,z3,z5]),(0,[z0,z1,z2,z3,z891,z5]),(0,[z48,z0,z1,z2,z3,z198]),(0,[z6,z7,z69,z1,z2,z3]),(0,[z0,z1,z56,z791,z8,z5]),(0,[z0,z1,z2,z211,z3,z5])],[(0,[z15,z0,z86,z2,z176,z5]),(0,[z0,z1,z72,z22,z8,z5])],[(0,[z0,z283,z1,z190,z3,z5]),(0,[z234,z0,z1,z51,z2,z3]),(0,[z0,z1,z253,z473,z2,z8]),(0,[z0,z892,z2,z3,z8,z5]),(0,[z7,z1,z2,z3,z8,z403]),(0,[z0,z1,z2,z3,z893,z5]),(0,[z0,z1,z56,z2,z211,z5]),(0,[z0,z1,z2,z506,z8,z111])]],
   [[(0,[z44,z6,z0,z1,z2,z3]),(0,[z0,z1,z2,z894,z8,z5]),(0,[z119,z7,z1,z2,z27,z8]),(0,[z0,z1,z2,z39,z450,z5])],[(0,[z0,z1,z2,z895,z3,z8]),(0,[z119,z1,z118,z2,z27,z8]),(0,[z0,z1,z2,z3,z896,z5]),(0,[z6,z7,z1,z12,z2,z3]),(0,[z48,z0,z1,z411,z2,z3]),(0,[z0,z1,z897,z2,z3,z8])],[(0,[z0,z213,z1,z361,z2,z8])],[(0,[z0,z1,z898,z2,z3,z5]),(0,[z0,z1,z2,z3,z899,z5]),(0,[z6,z0,z1,z405,z3,z5]),(0,[z0,z1,z3,z900,z8,z5]),(0,[z6,z1,z255,z2,z3,z105]),(0,[z6,z7,z1,z73,z2,z3]),(0,[z15,z1,z184,z2,z3,z5]),(0,[z0,z1,z901,z2,z3,z8]),(0,[z0,z1,z902,z3,z8,z5]),(0,[z0,z1,z168,z2,z217,z5])],[(0,[z0,z903,z2,z3,z8,z5]),(0,[z0,z1,z223,z31,z3,z5]),(0,[z0,z1,z2,z3,z8,z904]),(0,[z0,z1,z2,z3,z905,z5]),(1,[z0,z2,z742,z8,z5]),(0,[z0,z1,z2,z3,z8,z256]),(0,[z0,z1,z12,z2,z774,z8]),(0,[z0,z1,z108,z751,z2,z3])],[(0,[z7,z0,z213,z1,z2,z8]),(0,[z0,z1,z791,z3,z8,z5]),(0,[z0,z1,z3,z157,z451,z5]),(0,[z0,z1,z2,z3,z8,z906]),(0,[z598,z0,z1,z2,z3,z67])],[(0,[z142,z1,z85,z46,z3,z5]),(0,[z907,z0,z1,z2,z3,z8]),(0,[z908,z0,z1,z2,z3,z8]),(0,[z909,z0,z1,z2,z3,z8]),(0,[z0,z1,z2,z3,z5,z910]),(0,[z0,z1,z2,z3,z911,z8])],[(0,[z36,z234,z81,z2,z3,z5]),(0,[z234,z0,z137,z1,z2,z5]),(0,[z0,z1,z2,z3,z912,z5]),(0,[z6,z7,z1,z2,z246,z3]),(0,[z0,z1,z19,z254,z3,z5])]],
   [[(0,[z0,z213,z1,z2,z8,z5]),(0,[z0,z1,z118,z2,z31,z3]),(0,[z48,z0,z1,z2,z3,z381])],[(0,[z119,z1,z341,z2,z27,z5]),(0,[z6,z1,z2,z3,z105,z5]),(0,[z1,z2,z3,z353,z130,z5]),(0,[z913,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z914,z3,z8])],[(0,[z0,z1,z915,z2,z3,z5]),(0,[z48,z0,z1,z2,z3,z109]),(0,[z6,z1,z2,z3,z5,z387]),(0,[z0,z1,z2,z427,z8,z111]),(0,[z0,z49,z68,z3,z8,z5])],[(0,[z0,z1,z2,z3,z916,z5]),(0,[z15,z0,z2,z3,z5,z266]),(0,[z0,z1,z2,z3,z8,z728]),(0,[z0,z1,z217,z157,z8,z5])],[(0,[z15,z0,z213,z1,z2,z5]),(0,[z0,z1,z85,z473,z2,z5]),(0,[z0,z1,z2,z3,z5,z247]),(0,[z229,z0,z1,z2,z352,z8])],[(0,[z48,z6,z0,z1,z2,z3]),(0,[z7,z0,z2,z3,z8,z266]),(0,[z917,z0,z1,z2,z3,z8]),(0,[z0,z1,z2,z3,z918,z5]),(0,[z0,z14,z112,z3,z8,z113]),(0,[z42,z0,z1,z112,z3,z8]),(0,[z0,z1,z2,z359,z13,z8])],[(0,[z36,z218,z81,z2,z8,z5]),(0,[z0,z82,z1,z3,z8,z5]),(0,[z0,z1,z2,z919,z8,z5]),(0,[z0,z1,z2,z920,z8,z5]),(0,[z0,z1,z3,z921,z8,z5]),(0,[z0,z1,z2,z365,z5,z59]),(0,[z7,z1,z2,z3,z8,z79]),(0,[z7,z0,z1,z3,z90,z8]),(0,[z0,z1,z2,z3,z8,z922]),(0,[z0,z1,z43,z3,z713,z8])],[(0,[z44,z0,z137,z1,z2,z8]),(0,[z6,z7,z1,z2,z156,z3]),(0,[z6,z7,z1,z2,z3,z130]),(0,[z923,z1,z2,z3,z8,z5]),(0,[z0,z1,z50,z2,z828,z5])]],
   [[(0,[z36,z81,z2,z3,z8,z5]),(0,[z0,z313,z361,z2,z3,z8]),(0,[z0,z64,z426,z2,z8,z5]),(0,[z0,z1,z2,z3,z120,z310]),(1,[z0,z87,z407,z3,z8]),(0,[z363,z0,z1,z56,z8,z5])],[(0,[z0,z1,z2,z924,z8,z5]),(0,[z61,z1,z159,z3,z8,z5]),(0,[z6,z6,z7,z1,z2,z3]),(0,[z6,z7,z1,z2,z3,z301]),(0,[z0,z746,z1,z2,z8,z5]),(0,[z48,z0,z1,z2,z71,z8]),(0,[z925,z0,z1,z2,z3,z8])],[(0,[z0,z1,z2,z926,z8,z5]),(0,[z0,z1,z2,z3,z927,z5]),(0,[z142,z1,z23,z46,z3,z5]),(0,[z6,z0,z1,z2,z40,z111]),(0,[z1,z2,z3,z543,z74,z8]),(0,[z15,z7,z1,z2,z3,z102]),(0,[z0,z928,z1,z2,z3,z5]),(0,[z0,z1,z2,z929,z8,z5])],[(0,[z0,z650,z2,z31,z3,z5]),(0,[z6,z7,z1,z56,z2,z3]),(0,[z15,z0,z1,z12,z2,z13]),(0,[z121,z0,z1,z2,z427,z8]),(0,[z1,z2,z3,z8,z5,z930]),(0,[z0,z1,z2,z3,z664,z35]),(0,[z931,z0,z1,z2,z3,z5])],[(0,[z0,z87,z222,z3,z8,z5]),(0,[z0,z785,z2,z3,z8,z5]),(0,[z48,z142,z1,z46,z3,z8]),(0,[z6,z0,z1,z2,z3,z368]),(0,[z932,z0,z1,z2,z3,z5])],[(0,[z61,z1,z394,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z933]),(0,[z7,z1,z2,z3,z8,z529]),(0,[z15,z0,z1,z3,z90,z5]),(0,[z48,z545,z1,z2,z3,z8]),(0,[z0,z1,z2,z3,z5,z934])],[(0,[z0,z283,z1,z3,z8,z5]),(0,[z234,z0,z283,z1,z3,z5]),(0,[z0,z1,z2,z3,z935,z5]),(0,[z15,z0,z1,z2,z164,z3]),(0,[z0,z1,z405,z164,z3,z8]),(0,[z6,z669,z1,z2,z3,z5]),(0,[z0,z1,z2,z936,z8,z5])],[(0,[z0,z1,z2,z3,z5,z937]),(0,[z0,z1,z2,z3,z938,z5]),(0,[z48,z0,z1,z23,z2,z3]),(0,[z61,z170,z1,z3,z8,z5]),(0,[z0,z939,z2,z3,z8,z5]),(0,[z0,z1,z810,z3,z8,z5]),(0,[z6,z7,z1,z2,z3,z35]),(0,[z7,z588,z1,z2,z3,z8]),(0,[z0,z1,z940,z3,z8,z5]),(1,[z0,z14,z112,z3,z8])]],
   [[(0,[z0,z1,z23,z473,z2,z5]),(0,[z61,z1,z159,z3,z160,z8]),(0,[z0,z118,z2,z26,z3,z8]),(0,[z0,z1,z341,z405,z3,z5]),(0,[z0,z1,z2,z3,z941,z5]),(0,[z48,z15,z7,z1,z2,z3])],[(0,[z6,z0,z1,z2,z3,z5]),(0,[z0,z1,z942,z3,z8,z5]),(0,[z0,z1,z943,z2,z3,z5]),(0,[z0,z1,z47,z3,z5,z16]),(0,[z7,z1,z2,z3,z8,z125]),(0,[z0,z944,z2,z3,z8,z5]),(0,[z0,z2,z3,z8,z5,z945]),(0,[z1,z2,z3,z67,z207,z35])],[(0,[z0,z1,z946,z2,z3,z5])],[(0,[z0,z86,z2,z233,z8,z5]),(0,[z0,z1,z2,z3,z947,z5]),(0,[z6,z0,z1,z118,z2,z3]),(0,[z311,z0,z1,z477,z3,z5]),(0,[z7,z0,z1,z2,z217,z8]),(0,[z7,z1,z2,z3,z306,z8]),(0,[z48,z592,z1,z2,z3,z8])],[(0,[z48,z0,z137,z1,z2,z8]),(0,[z7,z0,z1,z2,z3,z836]),(0,[z423,z0,z87,z3,z8,z5]),(0,[z0,z68,z3,z8,z5,z200]),(0,[z0,z1,z2,z948,z3,z8])],[(0,[z0,z1,z361,z473,z2,z8]),(0,[z0,z949,z2,z3,z8,z5]),(0,[z15,z0,z1,z2,z3,z525]),(0,[z6,z0,z1,z825,z3,z5]),(0,[z6,z7,z87,z1,z2,z3]),(0,[z6,z1,z2,z3,z440,z5]),(0,[z7,z0,z1,z3,z58,z8]),(0,[z48,z1,z2,z3,z8,z130]),(0,[z0,z1,z19,z2,z217,z5])],[(0,[z44,z0,z283,z1,z3,z8]),(0,[z0,z1,z2,z3,z8,z950]),(0,[z6,z208,z1,z2,z3,z5]),(0,[z6,z173,z7,z1,z2,z3]),(0,[z15,z588,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z110,z35]),(0,[z0,z1,z2,z3,z8,z951]),(0,[z0,z1,z2,z3,z8,z952])],[(0,[z0,z1,z2,z3,z8,z953]),(0,[z0,z1,z2,z3,z4,z160]),(0,[z7,z0,z1,z2,z31,z3]),(0,[z0,z1,z2,z3,z109,z310]),(0,[z0,z1,z2,z3,z8,z710]),(0,[z48,z0,z1,z2,z3,z954]),(0,[z0,z116,z2,z3,z70,z5])]],
   [[(0,[z142,z1,z473,z46,z8,z5]),(0,[z7,z0,z1,z2,z3,z24]),(0,[z0,z1,z2,z3,z955,z5]),(0,[z15,z0,z1,z2,z3,z543]),(0,[z15,z377,z1,z2,z3,z5])],[(0,[z36,z0,z137,z2,z8,z5])],[(0,[z7,z0,z1,z2,z3,z198])],[(0,[z0,z1,z2,z3,z956,z5]),(0,[z0,z650,z118,z2,z3,z8]),(0,[z6,z0,z2,z3,z5,z266]),(0,[z957,z1,z2,z3,z8,z5]),(0,[z42,z0,z2,z3,z8,z88]),(0,[z0,z1,z958,z2,z3,z5]),(0,[z0,z1,z50,z2,z599,z5])],[(0,[z0,z1,z2,z3,z8,z959]),(0,[z6,z0,z1,z223,z3,z5]),(0,[z6,z7,z0,z1,z2,z3]),(0,[z6,z692,z1,z2,z3,z5]),(0,[z0,z1,z255,z2,z3,z8]),(0,[z0,z1,z50,z2,z526,z5]),(0,[z15,z0,z1,z3,z58,z5]),(0,[z7,z1,z2,z3,z282,z8]),(0,[z0,z87,z407,z3,z8,z5]),(0,[z0,z1,z2,z39,z538,z5])],[(0,[z0,z1,z960,z2,z3,z5]),(0,[z15,z0,z1,z253,z2,z3]),(0,[z0,z1,z2,z3,z4,z270]),(0,[z15,z0,z1,z527,z2,z3]),(0,[z0,z64,z2,z33,z8,z5])],[(0,[z28,z1,z2,z29,z120,z5]),(0,[z206,z6,z1,z2,z3,z5]),(0,[z0,z1,z168,z3,z157,z5]),(0,[z598,z1,z73,z2,z3,z5])],[(0,[z0,z1,z961,z3,z8,z5]),(0,[z48,z269,z1,z2,z3,z8]),(0,[z0,z1,z962,z2,z3,z5]),(0,[z963,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z5,z964])]],
   [[(0,[z28,z1,z2,z29,z5,z109]),(0,[z0,z1,z2,z3,z8,z965]),(0,[z966,z0,z1,z2,z3,z5])],[(0,[z0,z1,z967,z2,z3,z8]),(0,[z6,z7,z1,z168,z2,z3]),(0,[z1,z2,z3,z8,z728,z102]),(0,[z0,z968,z2,z3,z8,z5]),(0,[z0,z396,z1,z43,z3,z8])],[(0,[z0,z1,z2,z3,z969,z5]),(0,[z315,z7,z1,z2,z3,z8]),(0,[z0,z2,z3,z736,z8,z5]),(0,[z0,z1,z3,z970,z8,z5]),(0,[z0,z1,z19,z217,z3,z5])],[(0,[z0,z650,z341,z2,z3,z5]),(0,[z0,z1,z2,z31,z164,z3]),(0,[z6,z0,z1,z12,z2,z13]),(0,[z15,z1,z2,z3,z765,z5]),(0,[z0,z69,z2,z3,z736,z5])],[(0,[z0,z1,z2,z3,z971,z5]),(0,[z0,z1,z972,z3,z8,z5]),(0,[z6,z1,z2,z3,z130,z5]),(0,[z0,z1,z973,z2,z3,z8]),(0,[z0,z14,z2,z3,z381,z113])],[(0,[z15,z0,z1,z2,z3,z310]),(0,[z6,z154,z7,z1,z2,z3]),(0,[z6,z1,z2,z498,z3,z5]),(0,[z6,z1,z636,z2,z3,z5]),(0,[z182,z0,z1,z2,z3,z466]),(0,[z48,z0,z1,z106,z2,z3]),(0,[z48,z513,z1,z2,z3,z8]),(0,[z0,z1,z2,z3,z974,z5]),(0,[z0,z14,z1,z112,z3,z8]),(0,[z975,z0,z1,z2,z3,z5]),(0,[z976,z0,z1,z2,z3,z8]),(0,[z0,z1,z3,z713,z8,z5])],[(0,[z48,z0,z1,z85,z2,z3]),(0,[z28,z0,z1,z405,z8,z5]),(0,[z6,z0,z1,z255,z2,z3]),(0,[z48,z0,z1,z50,z2,z22]),(0,[z0,z873,z274,z3,z8,z5]),(0,[z0,z1,z2,z977,z3,z8]),(0,[z978,z0,z2,z3,z8,z5])],[(0,[z979,z0,z1,z2,z3,z8]),(0,[z7,z0,z1,z2,z3,z109]),(0,[z15,z530,z1,z2,z3,z5]),(0,[z0,z1,z2,z980,z8,z5])]],
   [[(0,[z7,z195,z1,z2,z3,z8]),(0,[z0,z1,z407,z2,z3,z8])],[(0,[z15,z0,z1,z473,z2,z5]),(0,[z6,z7,z1,z2,z3,z111]),(0,[z0,z1,z2,z981,z3,z8]),(0,[z0,z1,z982,z2,z3,z5]),(0,[z0,z1,z108,z695,z2,z3]),(0,[z0,z1,z43,z3,z8,z10]),(1,[z0,z1,z751,z2,z3])],[(0,[z0,z1,z2,z3,z983,z8]),(0,[z0,z1,z2,z3,z525,z8]),(0,[z0,z1,z794,z3,z8,z5]),(0,[z48,z0,z21,z1,z156,z8])],[(0,[z119,z1,z2,z27,z8,z5]),(0,[z6,z1,z2,z3,z291,z5]),(0,[z227,z6,z1,z2,z3,z5]),(0,[z6,z1,z2,z3,z491,z5]),(1,[z7,z1,z2,z3,z353]),(0,[z275,z0,z1,z2,z3,z110]),(0,[z0,z2,z3,z8,z5,z266]),(0,[z0,z1,z984,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z985])],[(0,[z0,z1,z2,z3,z8,z5]),(0,[z311,z6,z7,z1,z2,z3]),(0,[z6,z1,z2,z3,z5,z502]),(0,[z986,z1,z2,z3,z8,z5]),(0,[z987,z0,z1,z2,z3,z5])],[(0,[z104,z0,z82,z3,z8,z5]),(0,[z0,z1,z2,z3,z988,z5]),(0,[z48,z0,z45,z2,z3,z8]),(0,[z0,z1,z989,z2,z3,z5]),(0,[z990,z0,z1,z2,z3,z5]),(0,[z991,z0,z1,z2,z3,z8]),(0,[z0,z396,z9,z2,z3,z8])],[(0,[z0,z1,z2,z3,z992,z8]),(0,[z0,z1,z3,z993,z8,z5]),(0,[z0,z1,z2,z3,z994,z5]),(0,[z1,z2,z3,z8,z207,z125]),(0,[z7,z0,z1,z2,z71,z8]),(0,[z0,z1,z2,z3,z995,z5]),(0,[z0,z14,z2,z3,z8,z113])],[(0,[z53,z0,z1,z246,z3,z8]),(0,[z0,z86,z2,z742,z8,z5]),(0,[z0,z1,z996,z2,z3,z8])]],
   [[(0,[z48,z0,z1,z2,z3,z4]),(0,[z1,z2,z769,z27,z8,z5]),(0,[z0,z223,z26,z3,z8,z5]),(0,[z6,z7,z1,z2,z3,z352]),(0,[z0,z69,z497,z2,z3,z5]),(0,[z297,z0,z1,z277,z3,z8]),(0,[z89,z0,z2,z3,z70,z5])],[(0,[z0,z1,z997,z2,z8,z5]),(0,[z48,z0,z396,z2,z3,z8])],[(0,[z0,z137,z1,z51,z2,z8]),(0,[z1,z2,z744,z3,z8,z5]),(0,[z0,z1,z2,z769,z8,z5]),(0,[z48,z0,z650,z2,z3,z8]),(0,[z6,z28,z1,z2,z29,z5]),(1,[z6,z1,z2,z3,z543]),(0,[z6,z0,z1,z2,z217,z5]),(0,[z48,z1,z411,z2,z3,z130]),(0,[z0,z1,z2,z998,z3,z5])],[(0,[z119,z6,z7,z1,z2,z3]),(0,[z119,z1,z436,z2,z8,z5]),(0,[z124,z6,z7,z1,z2,z3]),(0,[z48,z6,z1,z2,z3,z130]),(0,[z0,z1,z873,z3,z8,z5]),(0,[z0,z1,z2,z999,z8,z5]),(0,[z0,z396,z43,z3,z8,z5]),(0,[z0,z1,z2,z3,z1000,z8]),(0,[z0,z1,z2,z40,z774,z8])],[(0,[z0,z1,z2,z1001,z3,z5]),(0,[z142,z555,z1,z3,z8,z5]),(0,[z142,z1,z436,z3,z8,z5]),(0,[z7,z0,z1,z23,z2,z3]),(0,[z124,z0,z497,z2,z3,z5]),(0,[z6,z7,z1,z2,z3,z450]),(0,[z6,z7,z1,z2,z494,z3]),(0,[z6,z0,z1,z3,z58,z5]),(0,[z7,z0,z1002,z2,z3,z8]),(0,[z0,z87,z274,z3,z8,z5]),(0,[z1003,z0,z1,z2,z3,z8])],[(0,[z0,z213,z1,z253,z2,z8]),(0,[z48,z0,z1,z2,z3,z120]),(0,[z6,z0,z1,z527,z2,z3]),(0,[z15,z0,z1,z2,z71,z5]),(0,[z0,z14,z20,z2,z3,z8]),(0,[z0,z1,z3,z1004,z8,z5])],[(0,[z0,z1,z2,z3,z1005,z8]),(0,[z55,z0,z1,z2,z3,z132]),(0,[z0,z1,z3,z766,z5,z16])],[(0,[z0,z1,z2,z1006,z8,z5]),(0,[z0,z1,z1007,z3,z8,z5]),(0,[z119,z1,z405,z27,z8,z5]),(0,[z7,z178,z1,z2,z3,z8]),(0,[z1008,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1009,z5])]],
   [[(0,[z0,z137,z283,z1,z8,z5]),(0,[z0,z1,z405,z3,z8,z5]),(0,[z15,z142,z1,z46,z3,z5]),(0,[z6,z0,z87,z274,z3,z5]),(0,[z15,z1,z2,z3,z5,z696]),(0,[z0,z1,z2,z3,z1010,z5]),(0,[z0,z1,z2,z3,z1011,z5]),(0,[z1012,z0,z1,z2,z3,z5]),(1,[z598,z1,z2,z3,z67])],[(0,[z7,z0,z137,z1,z2,z8]),(1,[z1,z2,z3,z765,z5]),(0,[z275,z0,z1,z2,z3,z67]),(0,[z0,z175,z2,z3,z8,z113]),(0,[z0,z1,z72,z39,z3,z5])],[(0,[z0,z313,z85,z2,z3,z5]),(0,[z48,z61,z1,z159,z3,z8]),(0,[z6,z1,z2,z3,z543,z8]),(0,[z7,z1,z2,z3,z8,z696]),(0,[z0,z1013,z1,z2,z3,z8]),(0,[z0,z1,z2,z774,z8,z5])],[(0,[z0,z1,z1014,z3,z8,z5]),(0,[z0,z1,z341,z2,z164,z3]),(0,[z0,z1,z2,z3,z120,z525]),(0,[z6,z1,z2,z3,z765,z5]),(0,[z48,z1,z2,z3,z130,z247]),(0,[z0,z873,z2,z3,z8,z5]),(0,[z1015,z0,z1,z2,z3,z8])],[(0,[z6,z0,z82,z1,z3,z5]),(0,[z48,z0,z218,z1,z2,z8]),(0,[z460,z0,z1,z2,z450,z5]),(0,[z0,z372,z2,z3,z8,z88])],[(0,[z6,z0,z1,z361,z2,z3]),(0,[z0,z2,z3,z742,z8,z5]),(0,[z1016,z0,z1,z2,z3,z8])],[(0,[z0,z1,z2,z3,z5,z1017]),(0,[z6,z7,z28,z1,z2,z3]),(0,[z0,z1,z2,z3,z1018,z8])],[(0,[z44,z15,z0,z1,z2,z3]),(0,[z0,z1,z2,z3,z8,z1019])]],
   [[(0,[z15,z0,z137,z1,z2,z5]),(0,[z48,z0,z1,z473,z2,z8]),(0,[z0,z1,z1020,z3,z8,z5]),(0,[z0,z1,z1021,z2,z3,z5]),(0,[z6,z1,z292,z2,z3,z5])],[(0,[z0,z1,z253,z2,z3,z8]),(1,[z0,z873,z3,z8,z5]),(0,[z0,z1,z19,z3,z236,z5]),(0,[z0,z1,z1022,z2,z3,z8]),(0,[z0,z1,z2,z13,z774,z8])],[(0,[z0,z1,z2,z3,z8,z1023]),(0,[z6,z7,z1,z477,z2,z3]),(0,[z1024,z0,z1,z2,z3,z8]),(0,[z0,z1,z73,z2,z442,z3])],[(0,[z142,z0,z1,z473,z8,z5]),(0,[z15,z7,z1,z2,z3,z74]),(0,[z0,z1,z2,z3,z1025,z5]),(0,[z0,z1,z2,z3,z1026,z5]),(0,[z0,z1,z751,z2,z3,z67])],[(0,[z0,z2,z1027,z3,z8,z5]),(0,[z55,z0,z1,z73,z2,z3]),(0,[z6,z1,z2,z3,z466,z5]),(0,[z15,z136,z1,z2,z3,z5]),(0,[z363,z7,z1,z2,z3,z8]),(0,[z1028,z0,z1,z2,z3,z5])],[(0,[z1,z785,z2,z3,z8,z5]),(0,[z0,z1,z1029,z3,z8,z5]),(0,[z0,z1,z1030,z3,z8,z5]),(0,[z0,z1,z2,z164,z3,z8]),(0,[z6,z1,z285,z2,z3,z5]),(0,[z0,z1,z73,z2,z3,z389]),(0,[z7,z0,z721,z2,z3,z8]),(0,[z249,z0,z175,z2,z3,z8]),(0,[z0,z1,z39,z58,z5,z59])],[(0,[z6,z0,z1,z2,z3,z123]),(0,[z0,z313,z23,z2,z3,z5]),(0,[z6,z0,z1,z2,z3,z125]),(0,[z1,z2,z3,z8,z130,z728]),(0,[z48,z0,z1,z112,z3,z8]),(0,[z0,z1,z112,z3,z8,z5]),(0,[z0,z87,z14,z43,z3,z8])],[(0,[z142,z7,z1,z46,z3,z8]),(0,[z0,z1,z2,z3,z8,z1031]),(0,[z6,z7,z1,z497,z2,z3]),(0,[z6,z7,z1,z43,z2,z3]),(0,[z15,z1,z2,z3,z5,z79])]],
   [[(0,[z36,z398,z2,z3,z8,z5]),(0,[z0,z218,z1,z51,z2,z8]),(0,[z0,z1,z2,z3,z1032,z5]),(0,[z61,z7,z1,z159,z3,z8]),(0,[z1,z2,z3,z130,z726,z5]),(0,[z1033,z0,z1,z2,z3,z5]),(0,[z6,z0,z1,z56,z57,z5])],[(0,[z0,z1,z2,z3,z375,z5]),(0,[z0,z313,z213,z2,z8,z5]),(0,[z0,z1,z2,z1034,z3,z5]),(0,[z15,z0,z1,z2,z3,z160]),(0,[z0,z1,z411,z2,z3,z5]),(0,[z48,z0,z64,z2,z33,z8]),(0,[z0,z1035,z1,z2,z3,z5]),(0,[z1036,z0,z1,z2,z3,z8]),(0,[z0,z1,z168,z611,z3,z5]),(0,[z0,z1,z1037,z3,z8,z5]),(0,[z1038,z0,z1,z2,z3,z5])],[(0,[z0,z1,z1039,z3,z8,z5]),(0,[z48,z0,z2,z26,z3,z8]),(0,[z7,z0,z1,z106,z2,z3]),(0,[z48,z1,z2,z3,z8,z440]),(0,[z48,z1,z2,z3,z8,z207]),(0,[z227,z0,z1,z2,z3,z35])],[(0,[z0,z1,z2,z3,z8,z1040]),(0,[z7,z0,z1,z85,z2,z3]),(0,[z7,z0,z1,z50,z2,z22])],[(0,[z6,z0,z1,z1030,z3,z5]),(0,[z1041,z0,z1,z2,z3,z8]),(0,[z0,z1,z1042,z2,z3,z5])],[(0,[z61,z0,z313,z3,z8,z5]),(0,[z0,z1043,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z1044,z8]),(0,[z0,z2,z3,z8,z5,z1045]),(0,[z48,z0,z1,z1007,z3,z8]),(0,[z0,z1,z1046,z2,z3,z8]),(0,[z0,z1,z1047,z2,z3,z5])],[(0,[z15,z1,z2,z3,z74,z125]),(0,[z0,z87,z259,z3,z8,z5])],[(0,[z15,z0,z1,z2,z3,z270]),(0,[z430,z6,z7,z1,z2,z3]),(0,[z6,z7,z64,z1,z2,z3]),(0,[z7,z0,z1,z1048,z3,z8]),(0,[z7,z0,z21,z1,z156,z8]),(0,[z0,z1,z56,z211,z57,z5])]],
   [[(0,[z0,z1,z2,z3,z1049,z5]),(0,[z0,z1,z2,z3,z198,z52]),(1,[z1,z744,z3,z8,z5]),(0,[z0,z1,z2,z1050,z3,z8]),(0,[z6,z0,z1,z2,z3,z752]),(0,[z0,z87,z873,z3,z8,z5]),(0,[z1051,z1,z2,z3,z8,z5])],[(0,[z6,z7,z376,z1,z2,z3]),(0,[z6,z0,z86,z2,z176,z5]),(0,[z6,z545,z1,z2,z3,z5]),(0,[z15,z0,z14,z2,z3,z113]),(0,[z7,z141,z1,z2,z3,z8]),(0,[z7,z1,z2,z3,z353,z102]),(0,[z7,z1,z2,z204,z3,z8]),(0,[z0,z1,z2,z3,z8,z1052]),(0,[z0,z1,z1053,z3,z8,z5])],[(0,[z61,z0,z1,z473,z8,z5]),(0,[z7,z0,z45,z2,z3,z8]),(0,[z0,z253,z45,z2,z3,z8]),(0,[z0,z1,z2,z3,z1054,z8]),(0,[z598,z1,z2,z3,z70,z5]),(0,[z0,z1,z2,z3,z5,z1055])],[(0,[z0,z213,z1,z23,z2,z5]),(0,[z119,z2,z26,z27,z8,z5]),(0,[z154,z0,z1,z2,z494,z8])],[(0,[z0,z2,z26,z3,z8,z5]),(0,[z142,z6,z7,z1,z2,z3]),(0,[z0,z313,z473,z2,z8,z5]),(0,[z6,z7,z1,z2,z33,z3]),(0,[z1056,z0,z1,z2,z3,z5])],[(0,[z7,z0,z1,z2,z3,z4]),(0,[z7,z1,z2,z3,z74,z8]),(0,[z0,z1,z1057,z2,z3,z8]),(0,[z0,z1,z791,z57,z8,z5])],[(0,[z1,z159,z744,z3,z8,z5]),(0,[z6,z7,z1,z2,z274,z3]),(0,[z6,z7,z1,z2,z3,z16]),(0,[z1,z2,z3,z8,z5,z207]),(0,[z99,z0,z583,z2,z3,z5]),(0,[z15,z0,z21,z1,z156,z5]),(0,[z15,z0,z1,z43,z3,z10]),(0,[z7,z0,z396,z2,z3,z8]),(0,[z0,z1,z2,z1058,z8,z5])],[(0,[z36,z82,z81,z3,z8,z5]),(0,[z7,z0,z650,z2,z3,z8]),(0,[z460,z6,z7,z1,z2,z3]),(0,[z6,z592,z1,z2,z3,z5]),(0,[z0,z1,z56,z538,z8,z5]),(0,[z0,z1,z1059,z2,z3,z8]),(1,[z0,z1,z72,z39,z5])]],
   [[(0,[z36,z6,z81,z2,z3,z5]),(0,[z15,z0,z1,z2,z3,z52]),(0,[z6,z7,z598,z1,z2,z3]),(0,[z0,z1,z745,z2,z8,z5]),(0,[z15,z141,z1,z2,z3,z5]),(0,[z7,z1,z2,z3,z307,z8]),(0,[z48,z1,z665,z2,z3,z8]),(0,[z0,z1,z1060,z2,z3,z5]),(0,[z0,z2,z3,z736,z284,z5]),(0,[z0,z1061,z2,z3,z8,z5]),(0,[z598,z1,z2,z3,z13,z8])],[(0,[z15,z0,z45,z2,z3,z5]),(0,[z6,z1,z2,z3,z647,z5]),(0,[z48,z0,z1,z2,z211,z3]),(0,[z0,z1,z1062,z2,z3,z5])],[(0,[z0,z1,z1063,z2,z3,z8]),(0,[z7,z0,z1,z2,z3,z120]),(0,[z0,z1,z1064,z2,z3,z5]),(0,[z0,z1002,z2,z3,z8,z5]),(0,[z1065,z0,z1,z2,z3,z5]),(0,[z0,z1,z73,z751,z2,z3])],[(0,[z0,z1,z3,z301,z8,z225]),(0,[z0,z1,z2,z3,z1066,z5])],[(0,[z0,z1,z2,z1067,z3,z5]),(0,[z0,z1,z2,z3,z1068,z5]),(0,[z6,z7,z86,z1,z2,z3]),(0,[z15,z1,z2,z3,z74,z5]),(0,[z7,z1,z2,z3,z110,z8]),(0,[z42,z0,z662,z2,z3,z8]),(0,[z1069,z0,z1,z2,z3,z5])],[(0,[z234,z0,z82,z1,z3,z5]),(0,[z0,z1,z2,z1070,z8,z5]),(0,[z15,z0,z396,z2,z3,z5]),(0,[z0,z1,z1071,z3,z8,z5]),(0,[z1072,z1,z2,z3,z8,z5])],[(0,[z15,z0,z650,z2,z3,z5]),(0,[z0,z2,z3,z1073,z8,z5]),(0,[z89,z48,z0,z2,z3,z70]),(0,[z0,z1,z2,z3,z954,z5])],[(0,[z36,z283,z81,z3,z8,z5]),(0,[z6,z0,z213,z1,z2,z5]),(0,[z0,z1,z2,z3,z8,z1074]),(0,[z0,z1,z2,z3,z1075,z5]),(0,[z1,z2,z3,z8,z5,z1076]),(0,[z0,z68,z873,z3,z8,z5]),(0,[z0,z1,z1077,z2,z3,z5])]],
   [[(0,[z0,z213,z45,z2,z8,z5]),(0,[z0,z2,z164,z26,z3,z8]),(0,[z0,z1,z527,z2,z3,z8]),(0,[z89,z0,z294,z2,z3,z5]),(0,[z48,z598,z1,z2,z3,z8]),(0,[z0,z1078,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z8,z123]),(0,[z7,z0,z218,z1,z2,z8]),(0,[z0,z137,z1,z190,z2,z5]),(0,[z61,z1,z159,z3,z4,z5]),(0,[z0,z1,z2,z3,z8,z125]),(0,[z7,z1,z2,z3,z520,z8]),(0,[z0,z69,z2,z3,z284,z5]),(0,[z0,z1,z1079,z2,z3,z5])],[(0,[z0,z1,z1080,z2,z8,z5]),(0,[z48,z0,z313,z2,z3,z8]),(0,[z206,z0,z1,z2,z3,z389]),(0,[z15,z0,z1,z257,z2,z3]),(0,[z0,z1,z19,z56,z39,z5])],[(0,[z61,z6,z7,z1,z2,z3]),(0,[z119,z1,z2,z164,z27,z8]),(0,[z115,z6,z1,z2,z3,z5]),(0,[z6,z269,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1081,z5]),(0,[z0,z1,z43,z17,z3,z8]),(0,[z0,z43,z3,z8,z266,z10])],[(0,[z0,z1,z2,z3,z1082,z5]),(0,[z0,z1,z2,z39,z5,z59]),(0,[z0,z1,z2,z40,z8,z111])],[(0,[z7,z0,z1,z473,z2,z8]),(0,[z0,z1,z1083,z2,z3,z5]),(0,[z0,z1084,z2,z3,z8,z5]),(0,[z6,z7,z1,z2,z3,z102]),(0,[z15,z0,z1,z2,z1070,z5]),(0,[z193,z0,z1,z47,z3,z5]),(0,[z48,z7,z1,z2,z3,z8]),(0,[z48,z0,z1,z1039,z3,z8]),(0,[z0,z1,z2,z3,z8,z1085]),(0,[z0,z1,z2,z3,z381,z5])],[(0,[z0,z1,z1086,z2,z3,z8]),(0,[z48,z0,z283,z1,z3,z8]),(0,[z0,z1,z2,z3,z1087,z8]),(0,[z15,z61,z1,z159,z3,z5]),(0,[z0,z1,z2,z3,z1088,z5]),(0,[z0,z1,z751,z2,z3,z8])],[(0,[z0,z1,z2,z8,z5,z1089]),(0,[z0,z21,z1,z32,z8,z5]),(0,[z0,z1,z2,z3,z736,z5]),(0,[z0,z1,z1090,z2,z3,z8])]],
   [[(0,[z15,z0,z218,z1,z2,z5]),(0,[z119,z6,z1,z2,z27,z5]),(0,[z6,z0,z1,z3,z90,z5]),(0,[z7,z382,z1,z2,z3,z8]),(0,[z48,z158,z1,z2,z3,z8]),(0,[z0,z2,z3,z8,z88,z367]),(0,[z0,z21,z1,z156,z8,z5]),(0,[z330,z0,z1,z19,z3,z5])],[(0,[z61,z1,z159,z3,z5,z24]),(0,[z6,z0,z1,z2,z164,z3]),(0,[z6,z7,z1,z68,z2,z3]),(0,[z6,z0,z14,z2,z3,z113]),(0,[z6,z513,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z368,z8])],[(0,[z0,z1,z1091,z2,z3,z5]),(0,[z0,z213,z1,z85,z2,z5]),(0,[z119,z1,z2,z769,z8,z5]),(0,[z6,z7,z1,z2,z3,z284]),(0,[z7,z0,z1,z747,z3,z8]),(0,[z0,z1092,z1,z2,z3,z8])],[(0,[z142,z1,z46,z3,z8,z5]),(0,[z7,z0,z1,z112,z3,z8]),(0,[z48,z0,z1,z2,z3,z247]),(0,[z0,z1,z2,z1093,z3,z5])],[(0,[z0,z1,z3,z1094,z8,z5]),(0,[z0,z1,z1095,z2,z3,z8]),(0,[z0,z1,z2,z3,z5,z1096]),(0,[z0,z341,z2,z26,z3,z5]),(0,[z0,z1097,z2,z3,z8,z5]),(0,[z0,z2,z3,z70,z736,z5])],[(0,[z142,z213,z1,z46,z8,z5]),(0,[z15,z1,z2,z3,z5,z207]),(0,[z7,z0,z793,z1,z3,z8]),(0,[z0,z2,z3,z8,z5,z1098])],[(0,[z6,z7,z80,z1,z2,z3]),(0,[z303,z6,z7,z1,z2,z3]),(0,[z6,z1,z2,z3,z621,z5]),(0,[z173,z0,z372,z2,z3,z8]),(0,[z7,z0,z64,z2,z33,z8]),(0,[z0,z1099,z2,z3,z8,z5]),(0,[z0,z1100,z2,z3,z8,z5])],[(0,[z414,z0,z1,z56,z8,z5]),(0,[z7,z0,z2,z26,z3,z8]),(0,[z0,z1101,z2,z3,z8,z5]),(0,[z6,z7,z1,z2,z3,z13]),(0,[z0,z1,z2,z3,z543,z8]),(0,[z15,z382,z1,z2,z3,z5]),(0,[z7,z1,z2,z3,z8,z207])]],
   [[(0,[z104,z0,z137,z2,z8,z5]),(0,[z0,z1,z1102,z2,z3,z8]),(0,[z6,z0,z1,z2,z3,z52]),(0,[z6,z0,z1,z2,z3,z525]),(0,[z0,z1,z2,z3,z765,z5]),(0,[z0,z1,z56,z211,z8,z5]),(0,[z0,z1,z2,z3,z828,z5])],[(0,[z0,z1,z190,z51,z2,z3]),(0,[z44,z0,z1,z190,z2,z3]),(0,[z0,z2,z33,z680,z8,z5]),(0,[z6,z0,z45,z2,z3,z5]),(0,[z6,z7,z1,z2,z3,z466]),(0,[z1103,z0,z1,z2,z3,z8]),(0,[z1,z2,z3,z8,z5,z1104])],[(0,[z0,z1,z2,z1105,z8,z5]),(0,[z15,z0,z1,z112,z3,z5]),(0,[z7,z1,z2,z3,z373,z8]),(0,[z48,z0,z1,z2,z3,z1010]),(0,[z0,z1,z1106,z2,z3,z8]),(0,[z42,z0,z507,z2,z3,z8])],[(0,[z0,z1,z1107,z2,z3,z5]),(0,[z1,z744,z46,z3,z8,z5]),(0,[z0,z1,z1108,z2,z8,z5]),(0,[z0,z729,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z1109,z5]),(0,[z6,z0,z1,z2,z3,z543]),(0,[z7,z1,z2,z3,z8,z750])],[(0,[z582,z0,z86,z2,z8,z5]),(0,[z702,z6,z1,z2,z3,z5]),(0,[z7,z0,z1,z72,z3,z8])],[(0,[z234,z0,z1,z2,z3,z5]),(0,[z6,z0,z396,z2,z3,z5]),(0,[z15,z0,z64,z2,z33,z5]),(0,[z0,z1,z2,z1110,z3,z5])],[(0,[z0,z1,z2,z3,z1111,z5]),(0,[z0,z1,z2,z3,z160,z8]),(0,[z15,z0,z2,z26,z3,z5]),(0,[z0,z1,z223,z164,z3,z8]),(0,[z0,z1,z2,z1112,z3,z8]),(0,[z6,z7,z1,z2,z3,z113])],[(0,[z0,z1,z2,z3,z8,z1113]),(0,[z6,z1,z2,z3,z307,z5]),(0,[z317,z0,z1,z457,z3,z8]),(0,[z1114,z0,z1,z2,z3,z8]),(0,[z1115,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z1116,z5]),(0,[z0,z1,z1117,z3,z8,z5])]],
   [[(0,[z0,z1118,z1,z2,z8,z5]),(0,[z0,z1,z2,z3,z5,z1119]),(0,[z6,z0,z1,z253,z2,z3]),(0,[z0,z2,z3,z8,z5,z1120]),(0,[z0,z650,z405,z3,z8,z5]),(0,[z28,z1,z2,z769,z8,z5]),(0,[z48,z0,z1,z2,z39,z59])],[(0,[z0,z85,z45,z2,z3,z5]),(0,[z0,z758,z2,z3,z8,z5]),(0,[z15,z1,z2,z3,z373,z5]),(0,[z598,z1,z108,z2,z3,z8])],[(0,[z0,z1,z3,z8,z5,z1121]),(0,[z0,z361,z45,z2,z3,z8]),(0,[z0,z1,z2,z3,z8,z1122]),(0,[z48,z15,z1,z2,z3,z130]),(0,[z0,z1,z19,z217,z5,z16])],[(0,[z15,z0,z1,z51,z2,z3]),(0,[z0,z1,z1123,z2,z3,z8]),(0,[z15,z0,z1,z72,z3,z5]),(0,[z0,z14,z112,z3,z8,z5]),(0,[z0,z1,z2,z3,z774,z8])],[(0,[z36,z51,z81,z2,z3,z8]),(0,[z0,z1,z2,z3,z8,z1124]),(0,[z0,z1,z56,z622,z8,z5]),(0,[z0,z1,z2,z3,z24,z270]),(0,[z1,z2,z3,z765,z105,z5]),(0,[z0,z1,z2,z828,z8,z5]),(0,[z0,z1,z2,z3,z8,z1125])],[(0,[z44,z0,z1,z2,z3,z8]),(0,[z0,z82,z1,z51,z3,z8]),(0,[z0,z1,z2,z3,z1126,z5]),(0,[z0,z21,z1,z791,z8,z5]),(1,[z0,z1,z19,z217,z5]),(1,[z0,z1,z2,z828,z5])],[(0,[z48,z0,z1,z190,z2,z3]),(0,[z0,z1,z2,z3,z375,z123]),(0,[z0,z1,z2,z1127,z3,z5]),(0,[z0,z1,z106,z2,z3,z5]),(0,[z0,z583,z2,z3,z284,z5]),(0,[z7,z0,z1,z2,z211,z3]),(0,[z0,z14,z2,z3,z384,z113])],[(0,[z0,z1,z1128,z3,z8,z5]),(0,[z0,z2,z3,z8,z722,z113]),(0,[z0,z21,z1,z2,z211,z5])]],
   [[(0,[z6,z0,z218,z1,z2,z5]),(0,[z234,z7,z0,z1,z2,z3]),(0,[z0,z1,z2,z3,z1129,z5]),(0,[z6,z0,z1,z2,z3,z310]),(0,[z0,z1,z2,z3,z8,z1130]),(0,[z0,z1,z2,z3,z5,z1131]),(0,[z15,z0,z1,z9,z3,z301]),(0,[z557,z7,z1,z2,z3,z8]),(0,[z0,z1132,z1,z2,z8,z5])],[(0,[z142,z0,z313,z3,z8,z5]),(0,[z6,z1,z2,z3,z543,z5]),(0,[z1133,z1,z2,z3,z8,z5])],[(0,[z6,z7,z1,z2,z3,z67]),(0,[z89,z7,z0,z2,z3,z70])],[(0,[z0,z1,z2,z3,z8,z1134]),(0,[z6,z1,z2,z3,z468,z5]),(0,[z0,z1,z2,z3,z291,z35])],[(0,[z0,z1,z1135,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z5]),(0,[z6,z0,z1,z473,z2,z5]),(0,[z530,z7,z1,z2,z3,z8]),(0,[z48,z1,z2,z3,z8,z387]),(0,[z0,z1,z2,z3,z1136,z8]),(0,[z0,z64,z2,z742,z8,z5]),(0,[z0,z1,z1137,z2,z3,z5]),(0,[z0,z1,z1138,z2,z3,z5])],[(0,[z0,z283,z1,z51,z3,z8]),(0,[z0,z650,z2,z164,z3,z8]),(0,[z6,z7,z1,z2,z254,z3]),(0,[z7,z598,z1,z2,z3,z8]),(0,[z0,z1,z2,z3,z1139,z5]),(0,[z0,z1,z1140,z2,z3,z5])],[(0,[z0,z1,z1141,z2,z3,z8]),(0,[z55,z7,z1,z2,z3,z8]),(0,[z0,z1,z108,z2,z3,z406]),(0,[z15,z0,z1,z2,z3,z256]),(0,[z0,z1,z2,z3,z5,z1142]),(0,[z0,z1,z56,z151,z8,z5]),(0,[z0,z1,z2,z1143,z3,z8]),(0,[z598,z1,z2,z3,z67,z8])],[(0,[z0,z1,z1048,z3,z8,z5]),(0,[z0,z1,z744,z3,z8,z5]),(0,[z7,z0,z313,z2,z3,z8]),(0,[z0,z1,z2,z3,z8,z1144]),(0,[z0,z1,z2,z3,z5,z1145]),(0,[z0,z1,z1146,z2,z3,z8])]],
   [[(0,[z0,z1,z2,z3,z5,z1147]),(0,[z42,z6,z7,z1,z2,z3]),(0,[z281,z0,z1,z420,z3,z5]),(0,[z0,z87,z407,z2,z3,z8]),(0,[z0,z49,z3,z107,z8,z5]),(0,[z0,z1,z2,z1148,z8,z5]),(0,[z0,z1,z3,z1149,z8,z5]),(1,[z0,z1,z2,z774,z8])],[(0,[z7,z0,z1,z2,z1006,z8]),(0,[z92,z7,z1,z2,z3,z8]),(1,[z1,z2,z3,z8,z728]),(0,[z0,z1,z2,z39,z828,z5])],[(0,[z48,z0,z1,z2,z3,z8]),(0,[z0,z1,z1150,z3,z8,z5]),(0,[z6,z7,z104,z1,z2,z3]),(0,[z6,z0,z1,z112,z3,z5]),(0,[z42,z6,z0,z2,z3,z88]),(0,[z0,z1151,z1,z2,z3,z5]),(0,[z0,z1,z50,z2,z22,z5])],[(0,[z7,z0,z283,z1,z3,z8]),(0,[z0,z1,z2,z1152,z8,z5]),(0,[z6,z7,z14,z1,z2,z3]),(0,[z48,z0,z903,z2,z3,z8]),(0,[z0,z2,z3,z8,z88,z722])],[(0,[z0,z1,z1153,z2,z3,z8]),(0,[z0,z405,z26,z3,z8,z5]),(0,[z6,z7,z1,z2,z3,z485]),(0,[z15,z598,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1154,z5]),(0,[z0,z1,z2,z3,z8,z1155]),(0,[z0,z2,z33,z742,z8,z5])],[(0,[z6,z0,z1,z2,z3,z867]),(0,[z6,z0,z64,z2,z33,z5]),(0,[z15,z0,z1,z2,z1156,z5]),(0,[z0,z1,z2,z1157,z8,z5]),(0,[z0,z1,z2,z3,z8,z1158]),(0,[z0,z1,z72,z3,z8,z5]),(0,[z0,z1,z3,z58,z8,z5]),(0,[z0,z1,z19,z71,z5,z16]),(0,[z0,z1,z9,z3,z301,z8])],[(0,[z0,z1,z2,z1159,z8,z5]),(0,[z15,z0,z313,z2,z3,z5]),(0,[z7,z1,z65,z2,z3,z8]),(0,[z48,z1,z2,z3,z8,z728])],[(0,[z48,z15,z0,z1,z2,z3]),(0,[z1160,z0,z1,z2,z3,z5]),(0,[z7,z1,z608,z2,z3,z8]),(0,[z48,z208,z1,z2,z3,z8]),(0,[z1,z2,z3,z5,z207,z247]),(0,[z0,z14,z259,z2,z3,z8]),(0,[z0,z1,z19,z217,z8,z5])]],
   [[(0,[z0,z1,z156,z117,z8,z5]),(0,[z598,z1,z2,z3,z8,z5]),(0,[z6,z0,z1,z2,z71,z5]),(0,[z7,z1,z126,z2,z3,z8]),(0,[z7,z0,z1,z2,z3,z247]),(0,[z0,z1,z1161,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z722]),(0,[z1162,z0,z1,z2,z3,z5])],[(0,[z0,z1,z1163,z2,z3,z5]),(0,[z0,z1,z85,z2,z3,z5]),(0,[z0,z473,z45,z2,z8,z5]),(0,[z6,z1,z2,z3,z543,z105]),(0,[z0,z1,z2,z40,z352,z8]),(0,[z7,z1,z2,z3,z353,z8]),(0,[z0,z1,z3,z90,z8,z5])],[(0,[z15,z0,z283,z1,z3,z5]),(0,[z48,z0,z1,z72,z3,z8]),(0,[z1,z2,z3,z1164,z8,z5]),(0,[z0,z1,z1165,z2,z3,z8]),(0,[z0,z1,z56,z57,z8,z5]),(0,[z0,z1,z2,z39,z59,z256])],[(0,[z6,z0,z1,z51,z2,z3]),(0,[z0,z1,z3,z8,z5,z1166]),(0,[z119,z0,z650,z2,z8,z5]),(0,[z0,z14,z3,z90,z8,z113])],[(0,[z0,z1,z1167,z2,z3,z8]),(0,[z48,z0,z1,z341,z2,z3]),(0,[z0,z1,z405,z31,z3,z5]),(0,[z378,z6,z7,z1,z2,z3]),(0,[z0,z1,z2,z1168,z3,z8]),(0,[z0,z1,z9,z3,z713,z8])],[(0,[z0,z1,z2,z795,z8,z5]),(0,[z0,z1,z2,z3,z1169,z5]),(0,[z0,z1,z2,z1170,z8,z5]),(0,[z48,z0,z1,z223,z3,z8]),(0,[z0,z1,z277,z3,z301,z8]),(0,[z7,z1,z2,z3,z353,z5])],[(0,[z0,z1171,z2,z3,z8,z5]),(0,[z6,z0,z1171,z2,z3,z5]),(0,[z15,z1,z608,z2,z3,z5]),(0,[z62,z0,z1,z2,z458,z8]),(0,[z0,z1172,z1,z3,z8,z5])],[(0,[z0,z1,z2,z1173,z3,z5]),(0,[z0,z1,z2,z1156,z8,z5]),(0,[z6,z7,z372,z1,z2,z3]),(0,[z15,z0,z1,z2,z3,z879]),(0,[z48,z0,z1,z2,z3,z384])]],
   [[(0,[z0,z1,z1174,z2,z3,z5]),(0,[z6,z7,z1,z2,z3,z27]),(0,[z393,z6,z1,z2,z3,z5]),(0,[z182,z6,z7,z1,z2,z3]),(0,[z6,z7,z1,z50,z2,z3]),(0,[z7,z1,z2,z3,z8,z102]),(0,[z48,z0,z1,z2,z3,z353])],[(0,[z0,z1,z2,z8,z5,z1175]),(0,[z453,z6,z7,z1,z2,z3]),(0,[z0,z1,z2,z3,z726,z5]),(0,[z7,z0,z1,z2,z3,z956]),(0,[z48,z1,z459,z2,z3,z8]),(0,[z0,z1,z2,z3,z1176,z8])],[(0,[z0,z1,z2,z3,z67,z529]),(0,[z0,z87,z407,z274,z3,z8]),(0,[z0,z1,z1177,z2,z3,z8])],[(0,[z6,z0,z137,z1,z2,z5]),(0,[z0,z1,z1178,z2,z3,z8]),(0,[z0,z1,z2,z3,z5,z109]),(0,[z0,z1,z2,z3,z8,z310]),(0,[z0,z1,z2,z3,z1179,z8]),(0,[z15,z0,z1,z407,z2,z3]),(0,[z0,z1,z2,z1180,z3,z8]),(0,[z0,z1,z2,z828,z5,z59])],[(0,[z0,z82,z218,z1,z8,z5]),(0,[z0,z1181,z2,z3,z8,z5]),(0,[z6,z1,z665,z2,z3,z5]),(0,[z0,z87,z3,z41,z8,z5]),(0,[z0,z1,z3,z1182,z8,z5]),(0,[z0,z2,z1183,z3,z8,z5])],[(0,[z0,z1,z1184,z3,z8,z5]),(0,[z0,z1,z23,z2,z3,z5]),(0,[z53,z6,z7,z1,z2,z3]),(0,[z6,z7,z7,z1,z2,z3]),(0,[z1,z2,z3,z74,z765,z5]),(0,[z7,z0,z1,z2,z39,z59]),(0,[z0,z1,z73,z2,z3,z485]),(0,[z48,z0,z1,z168,z3,z157]),(0,[z0,z1,z2,z22,z534,z5]),(0,[z1185,z1,z2,z3,z8,z5])],[(0,[z0,z23,z45,z2,z3,z5]),(0,[z0,z1,z477,z3,z157,z5]),(0,[z6,z7,z1,z2,z3,z74])],[(0,[z36,z15,z81,z2,z3,z5]),(0,[z0,z137,z1,z2,z8,z5]),(0,[z44,z234,z0,z1,z2,z3]),(0,[z119,z1,z223,z27,z8,z5]),(0,[z0,z49,z1,z407,z3,z8]),(0,[z0,z396,z43,z2,z3,z8])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 504) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 504).take 507) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1011).take 347) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1358)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [504, 507, 347] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 63).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 63).take 67).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 130).take 62).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 192).take 62).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 254).take 2).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [63, 67, 62, 62, 2] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_nil pcend)))))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 8) (nb1 := 256) (g2 := 8) (nb2 := 256) (by norm_num) gf windowsC windowsB windowsA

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

end PEqualNP.Outside.L_meta_84547

theorem PEqualNP.Outside.L_meta_84547 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3936938120 * 2 ^ 32 + 3902849024) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3936938120 * 2 ^ 32 + 3902849024) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_84547.solve