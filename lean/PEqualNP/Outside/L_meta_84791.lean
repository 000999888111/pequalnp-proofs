import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_84791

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
  Nat.testBit (3941132288 * 2 ^ 32 + 3934816256) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x20e0ee0ec19b6da0#64 ++ 0x1041c1dc1d8336db#64 ++ 0xe7e1fe1fc3fffffb#64 ++ 0x5fcfc3fc3f87ffff#64 : BitVec 256),
   (0x0a2e16e15c45b694#64 ++ 0x08145c2dc2b88b6d#64 ++ 0xfa3e1fe1fc47ffad#64 ++ 0xebf47c3fc3f88fff#64 : BitVec 256),
   (0x743763762f871c0d#64 ++ 0x44e86ec6ec5f0e38#64 ++ 0x7c3fe3fe3f871c4f#64 ++ 0xb2f87fc7fc7f0e38#64 : BitVec 256),
   (0x5f4001bbb6e81b03#64 ++ 0x02be8003776dd036#64 ++ 0x7fc003fffff81ff1#64 ++ 0xfcff8007fffff03f#64 : BitVec 256),
   (0x9f9bb8003b76c000#64 ++ 0xc13f37700076ed80#64 ++ 0xfffffc003fffe07e#64 ++ 0x3ffffff8007fffc0#64 : BitVec 256),
   (0xdffddfddc0000000#64 ++ 0x3fbffbbfbb800000#64 ++ 0x5fffffffc000007f#64 ++ 0xc0bfffffff800000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [13, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0a2e16e15c45b694 0x08145c2dc2b88b6d 0xfa3e1fe1fc47ffad 0xebf47c3fc3f88fff

def z1 : W := mkw 0x20e0ee0ec19b6da0 0x1041c1dc1d8336db 0xe7e1fe1fc3fffffb 0x5fcfc3fc3f87ffff

def z2 : W := mkw 0x5f4001bbb6e81b03 0x02be8003776dd036 0x7fc003fffff81ff1 0xfcff8007fffff03f

def z3 : W := mkw 0x5f6007bbf6e93f83 0x02bec00f77edd27f 0xffe01ffffffffff9 0xffffc03fffffffff

def z4 : W := mkw 0x743763762f871c0d 0x44e86ec6ec5f0e38 0x7c3fe3fe3f871c4f 0xb2f87fc7fc7f0e38

def z5 : W := mkw 0x9f9bb8003b76c000 0xc13f37700076ed80 0xfffffc003fffe07e 0x3ffffff8007fffc0

def z6 : W := mkw 0xdffddfddc0000000 0x3fbffbbfbb800000 0x5fffffffc000007f 0xc0bfffffff800000

def z7 : W := mkw 0x4a4001bb94c81b03 0x0294800377299036 0x7a0003fffc401fa1 0xe8f40007fff8803f

def z8 : W := mkw 0x00c08c08c01861a0 0x10018118118030c3 0x83c01c01c078e3b0 0x4d0780380380f1c7

def z9 : W := mkw 0x5435435400000000 0x04a86a86a8000000 0x5c3fe3fe0000004f 0x80b87fc7fc000000

def z10 : W := mkw 0xdfdbb9bbbffedb03 0xc3bfb773777ffdb6 0xffffffffffffffff 0xffffffffffffffff

def z11 : W := mkw 0xffbffb762f871c0d 0x45ff7ff6ec5f0e38 0x7ffffffe3f871c7f 0xb2fffffffc7f0e38

def z12 : W := mkw 0x0a0e10e11c449214 0x08141c21c2388924 0x181e01e03c000004 0xa0303c03c0780000

def z13 : W := mkw 0x801d104000000000 0x2d003a2080000000 0x001e000000000004 0x00003c0000000000

def z14 : W := mkw 0x20002000011364a0 0x00400040000226c9 0x800000000007e000 0x0300000000000fc0

def z15 : W := mkw 0x0a2e16e15c449214 0x08145c2dc2b88924 0x5a3e1fe1fc00002d 0xe0b47c3fc3f80000

def z16 : W := mkw 0x9f9b98003a648000 0xc13f37300074c900 0x5ffffc003c00007e 0x20bffff800780000

def z17 : W := mkw 0xdffddfddd0680302 0x3fbffbbfbba0d006 0x5fffffffc07803ff 0xccbfffffff80f007

def z18 : W := mkw 0x0b40008990680302 0x021680011320d006 0x03c00001c07803b0 0x4c0780000380f007

def z19 : W := mkw 0xd5d1a91aa3ba4903 0xc3aba35235477492 0x05c1e01e03b80052 0x140b83c03c077000

def z20 : W := mkw 0x541321322f861801 0x40a82642645f0c30 0x7c3fe3fe3f871c4f 0xb2f87fc7fc7f0e38

def z21 : W := mkw 0x000220002b060000 0x4000044000560c00 0x200000003f870000 0x32400000007f0e00

def z22 : W := mkw 0x5f4001b994401200 0x02be800373288024 0x7fc003fffc401ff1 0xe8ff8007fff8803f

def z23 : W := mkw 0x541701702e04100d 0x44a82e02e05c0820 0x181e01e03c000004 0xa0303c03c0780000

def z24 : W := mkw 0x74f7ef7eef9f7dad 0x54e9efdefddf3efb 0xffffffffffffffff 0xffffffffffffffff

def z25 : W := mkw 0x002606e14c053694 0x08004c0dc2980a6d 0x783e03e1fc071f8d 0xe2f07c07c3f80e3f

def z26 : W := mkw 0x00e0ce0cc01861a0 0x1001c19c198030c3 0xc7e1fe1fc078e3fb 0x4d8fc3fc3f80f1c7

def z27 : W := mkw 0x200220222f871c0d 0x40400440445f0e38 0x200000003f871c00 0x32400000007f0e38

def z28 : W := mkw 0x002602600c051404 0x00004c04c0180a28 0x783e03e03c071c0d 0xa2f07c07c0780e38

def z29 : W := mkw 0x20c0e80e819a4920 0x104181d01d033492 0x05c1e01e03b80052 0x140b83c03c077000

def z30 : W := mkw 0x543743740c051404 0x04a86e86e8180a28 0x7c3fe3fe3c071c4f 0xa2f87fc7fc780e38

def z31 : W := mkw 0x20002002019b6da0 0x00400040040336db 0xa000000003ffff80 0x1f4000000007ffff

def z32 : W := mkw 0x543743742e04100d 0x44a86e86e85c0820 0x5c3fe3fe3c00004f 0xa0b87fc7fc780000

def z33 : W := mkw 0x1f00000032600000 0x003e00000064c000 0x7fc000003ff80070 0x3cff8000007ff000

def z34 : W := mkw 0x0000000000000000 0x0000000000000000 0x62000201c0401fa1 0x48c400040380803f

def z35 : W := mkw 0x0000002004001000 0x0000000040080020 0x780003e03c001c01 0xa0f00007c0780038

def z36 : W := mkw 0x0024024000000000 0x0000480480000000 0x583e03e00000000d 0x80b07c07c0000000

def z37 : W := mkw 0x7411611623820809 0x44e822c22c470410 0x0401e01e03800042 0x100803c03c070000

def z38 : W := mkw 0x20e0ee0ec19a4920 0x1041c1dc1d833492 0x47e1fe1fc3b8007b 0x548fc3fc3f877000

def z39 : W := mkw 0x7420633627831c01 0x00e840c66c4f0638 0x7c21e3fe3f871c4b 0xb2f843c7fc7f0e38

def z40 : W := mkw 0xf5d1e91ea3820809 0x77eba3d23d470410 0x05c1e01e03800052 0x100b83c03c070000

def z41 : W := mkw 0x0a0a100018448000 0x0014142000308900 0xfa3e1c003c47e02c 0x2bf47c3800788fc0

def z42 : W := mkw 0x0000000000000000 0x0000000000000000 0x67c0000003f80070 0x1ccf80000007f000

def z43 : W := mkw 0x2000202237fb7fa3 0x00400040446ff6ff 0xa00000003fffff80 0x3f400000007fffff

def z44 : W := mkw 0x0a0e14e15c44b294 0x08141c29c2b88965 0x9a1e1de1fc40e3a4 0xe9343c3bc3f881c7

def z45 : W := mkw 0xdf9fb9d13b76c000 0xefbf3f73a276ed80 0xfffffde03fffe07e 0xbffffffbc07fffc0

def z46 : W := mkw 0x60e0efbfc59b7fa3 0x12c1c1df7f8b36ff 0xe7e1ffffc3fffffb 0xdfcfc3ffff87ffff

def z47 : W := mkw 0xdfd999bbb6e81b03 0x03bfb333776dd036 0x7ffffffffff81fff 0xfcfffffffffff03f

def z48 : W := mkw 0x0000002014401200 0x0000000040288024 0x200000003c401f80 0x284000000078803f

def z49 : W := mkw 0x1500000022200000 0x002a000000444000 0x05c0000003b80050 0x140b800000077000

def z50 : W := mkw 0xdf1d11d100000000 0x2fbe3a23a2000000 0x181e01e000000004 0x80303c03c0000000

def z51 : W := mkw 0x0000002236e81b03 0x00000000446dd036 0x200000003ff81f80 0x3c400000007ff03f

def z52 : W := mkw 0x0a2e16c14805a494 0x08145c2d82900b49 0xda3e1fe1c007e02d 0xc3b47c3fc3800fc0

def z53 : W := mkw 0x0020020000010400 0x0000400400000208 0x6020020000071c09 0x02c0400400000e38

def z54 : W := mkw 0x002406e144013694 0x0800480dc288026d 0x000003e1c0001f81 0xc0000007c380003f

def z55 : W := mkw 0x0080a80001124000 0x0001015000022480 0xe7e1fc0003ffe07a 0x1fcfc3f80007ffc0

def z56 : W := mkw 0x743767f76f873e9d 0x4ce86ecfeedf0e7d 0x7c3fe3ffff871fcf 0xf2f87fc7ffff0e3f

def z57 : W := mkw 0x2000000200892da0 0x004000000401125b 0x0000000000001f80 0x000000000000003f

def z58 : W := mkw 0x0aeedeeddc45b694 0x1815ddbddbb88b6d 0xfffffffffc47ffff 0xebfffffffff88fff

def z59 : W := mkw 0x203f76444907a49c 0x4c407eec88920f49 0x803ffc000007e00e 0x03007ff800000fc0

def z60 : W := mkw 0x4040411c80000000 0x3680808239000000 0x0000001e00000000 0x000000003c000000

def z61 : W := mkw 0x0a2e16e15c45b694 0x08145c2dc2b88b6d 0x983e1de03c07e00c 0xa3307c3bc0780fc0

def z62 : W := mkw 0x0a2e16c15845a694 0x08145c2d82b08b4d 0x823e1c01c047e3ac 0x4b047c3803808fc7

def z63 : W := mkw 0x5f1701f13e64120f 0x46be2e03e27cc824 0x181e01e03c000004 0xa0303c03c0780000

def z64 : W := mkw 0xffbffb763ff7dc0d 0xc5ff7ff6ec7fefb8 0xfffffffe3ffffc7f 0xbffffffffc7ffff8

def z65 : W := mkw 0x0a0a14a15c45b694 0x0814142942b88b6d 0xa2001c01fc47ffa0 0x6b44003803f88fff

def z66 : W := mkw 0xdf1f11d13a648000 0xefbe3e23a274c900 0x181e01e03c000004 0xa0303c03c0780000

def z67 : W := mkw 0x0020060040012480 0x0000400c00800249 0xe2201e01c047ffa9 0x4bc4403c03808fff

def z68 : W := mkw 0x2aeefeefdddfffb4 0x1855ddfddfbbbfff 0xffffffffffffffff 0xffffffffffffffff

def z69 : W := mkw 0x5540011aa2a80903 0x02aa800235455012 0x05c0001e03b80050 0x140b80003c077000

def z70 : W := mkw 0x5f6c17fbf6e81b03 0x0abed82ff7edd036 0x7ffe1ffffff81ffd 0xfcfffc3ffffff03f

def z71 : W := mkw 0x5440013aa6881901 0x00a88002754d1032 0x7fc003fffff81ff1 0xfcff8007fffff03f

def z72 : W := mkw 0x8be8de8dc0000000 0x3b17d1bd1b800000 0x47e1fe1fc000007b 0x408fc3fc3f800000

def z73 : W := mkw 0xdfbffb543b76c000 0xc5bf7ff6a876ed80 0xfffffffe3fffe07f 0xbffffffffc7fffc0

def z74 : W := mkw 0xdf1f11f12e04100d 0x6fbe3e23e25c0820 0x181e01e03c000004 0xa0303c03c0780000

def z75 : W := mkw 0x8bc89c89c0000000 0x3b17913913800000 0x03c01c01c0000030 0x4007803803800000

def z76 : W := mkw 0x0a08100010408000 0x0014102000208100 0x82001c000040e020 0x09040038000081c0

def z77 : W := mkw 0xdfd9d91c80000000 0x37bfb3b239000000 0x5ffffc1e0000007e 0x00bffff83c000000

def z78 : W := mkw 0x20a0ee04411364a0 0x104141dc088226c9 0x8021fc000007e00a 0x030043f800000fc0

def z79 : W := mkw 0x7fe0efbff7fb7fa3 0x12ffc1df7feff6ff 0xffe1fffffffffffb 0xffffc3ffffffffff

def z80 : W := mkw 0x141320002b060000 0x4028264000560c00 0x7c3fe0003f87004e 0x32f87fc0007f0e00

def z81 : W := mkw 0x5400013226801801 0x00a80002644d0030 0x7c0003fe3f801c41 0xb0f80007fc7f0038

def z82 : W := mkw 0x743763562b870c0d 0x44e86ec6ac570e18 0x043fe01e0387004e 0x12087fc03c070e00

def z83 : W := mkw 0xdfdbb91abbfec903 0xc3bfb7723577fd92 0xfffffc1e3fffe07e 0x3ffffff83c7fffc0

def z84 : W := mkw 0x5f4815bbf6e8bb93 0x0abe902b77edd177 0xffc01ffffff8fff1 0xfdff803ffffff1ff

def z85 : W := mkw 0x2020620601830c00 0x004040c40c030618 0x6421e21e03871c4b 0x12c843c43c070e38

def z86 : W := mkw 0x7f6047bff6e93fa3 0x12fec08f7fedd27f 0x7fc003fffff81ff1 0xfcff8007fffff03f

def z87 : W := mkw 0x0000000000012480 0x0000000000000249 0xa00000000047ff80 0x0b40000000008fff

def z88 : W := mkw 0x20e2ee2edddfffb4 0x1041c5dc5dbbbfff 0xe7e1fe1ffffffffb 0x7fcfc3fc3fffffff

def z89 : W := mkw 0x0020420400000000 0x0000408408000000 0x4421e21e0000004b 0x008843c43c000000

def z90 : W := mkw 0x20e2ee2eef9f7dad 0x5041c5dc5ddf3efb 0xe7e1fe1ffffffffb 0x7fcfc3fc3fffffff

def z91 : W := mkw 0x20c0e80e819b6da0 0x104181d01d0336db 0xa5c1e01e03ffffd2 0x1f4b83c03c07ffff

def z92 : W := mkw 0x00e0ce0cc0000000 0x1001c19c19800000 0x47e1fe1fc000007b 0x408fc3fc3f800000

def z93 : W := mkw 0x0b40008980000000 0x0216800113000000 0x03c00001c0000030 0x4007800003800000

def z94 : W := mkw 0x603763760d871c0d 0x44c06ec6ec1b0e38 0x003fe3fe00071c0f 0x82007fc7fc000e38

def z95 : W := mkw 0x0000000032600000 0x000000000064c000 0x200000003ff80000 0x3c400000007ff000

def z96 : W := mkw 0x203762662f871c0d 0x44406ec4cc5f0e38 0x203fe0003f871c0e 0x32407fc0007f0e38

def z97 : W := mkw 0x00c0ac08c11a61a0 0x10018158118234c3 0xe7e1fc01c3ffe3fa 0x5fcfc3f80387ffc7

def z98 : W := mkw 0x001700400804000c 0x44002e0080100800 0x001e000000000004 0x00003c0000000000

def z99 : W := mkw 0x2020420600810c00 0x004040840c010218 0x0000021e00001c01 0x000000043c000038

def z100 : W := mkw 0x2060460ec0892da0 0x1040c08c1d81125b 0x0000021fc0001f81 0x400000043f80003f

def z101 : W := mkw 0xfffdffdfc19b6da0 0x3ffffbffbf8336db 0xffffffffc3ffffff 0xdfffffffff87ffff

def z102 : W := mkw 0x9591a80023324000 0xc12b235000466480 0x05c1e00003b80052 0x140b83c000077000

def z103 : W := mkw 0x606447dfc0892da0 0x3ec0c88fbf81125b 0x000003ffc0001f81 0xc0000007ff80003f

def z104 : W := mkw 0x9f99980000000000 0x013f333000000000 0x5ffffc000000007e 0x00bffff800000000

def z105 : W := mkw 0x5f0001b336e01a03 0x02be0003666dc034 0x7c0003fe3f801c41 0xb0f80007fc7f0038

def z106 : W := mkw 0x7f7763ffbfef1f0f 0x46feeec7ff7fde3e 0x7fffe3ffffff1fff 0xfeffffc7fffffe3f

def z107 : W := mkw 0x9f9bb8223ffedb03 0xc13f3770447ffdb6 0xfffffc003ffffffe 0x3ffffff8007fffff

def z108 : W := mkw 0x000220003b76c000 0xc00004400076ed80 0xa00000003fffe000 0x3f400000007fffc0

def z109 : W := mkw 0xdfffffddfb76c000 0xffbfffffbbf6ed80 0xffffffffffffe07f 0xffffffffffffffc0

def z110 : W := mkw 0x8091c80400000000 0x3501239008000000 0x0001e00000000002 0x000003c000000000

def z111 : W := mkw 0x602447f744813e9d 0x0cc0488fee89027d 0x000003ffc0001f81 0xc0000007ff80003f

def z112 : W := mkw 0x0000000200880900 0x0000000004011012 0x2000000003f81f80 0x1c4000000007f03f

def z113 : W := mkw 0x9f1b10003a648000 0xc13e36200074c900 0x181e00003c000004 0x20303c0000780000

def z114 : W := mkw 0xdfbddb5400000000 0x05bf7bb6a8000000 0x5ffffffe0000007f 0x80bffffffc000000

def z115 : W := mkw 0x5411411400000000 0x04a8228228000000 0x0401e01e00000042 0x000803c03c000000

def z116 : W := mkw 0x74d1e91ea39a4929 0x54e9a3d23d473492 0x05c1e01e03b80052 0x140b83c03c077000

def z117 : W := mkw 0x0b4000abb6e81b03 0x02168001576dd036 0x23c00001fff81fb0 0x7c47800003fff03f

def z118 : W := mkw 0x60e4ef7ec59b7dad 0x14c1c9defd8b36fb 0xe7e1ffffc3fffffb 0xdfcfc3ffff87ffff

def z119 : W := mkw 0xd5f5cb5c80000000 0x37abeb96b9000000 0x5dffe3fe0000005f 0x80bbffc7fc000000

def z120 : W := mkw 0x602643760c851c0d 0x04c04c86ec190a38 0x783e03fe3c071c0d 0xa2f07c07fc780e38

def z121 : W := mkw 0x9f1b30003b76c000 0xc13e36600076ed80 0xb81e00003fffe004 0x3f703c00007fffc0

def z122 : W := mkw 0x5540011aa2a80903 0x02aa800235455012 0x67c0021fc3f81ff1 0x5ccf80043f87f03f

def z123 : W := mkw 0x0a00008100000000 0x0014000102000000 0x5a0003e1c0000021 0xc0b40007c3800000

def z124 : W := mkw 0x8a9bb8001956c000 0xc11537700032ad80 0xfa3ffc003c47e02e 0x2bf47ff800788fc0

def z125 : W := mkw 0x5400013236e81b03 0x00a80002646dd036 0x7c0003fe3ff81fc1 0xbcf80007fc7ff03f

def z126 : W := mkw 0x00e08e08c01965a0 0x1001c11c118032cb 0xe3e01e01c07fffb9 0x4fc7c03c0380ffff

def z127 : W := mkw 0x20204604400124a0 0x1040408c08800249 0x0000000000000000 0x0000000000000000

def z128 : W := mkw 0x2000200201830c00 0x0040004004030618 0x2000000003871c00 0x1240000000070e38

def z129 : W := mkw 0xdfddd9dd80000000 0x3fbfbbb3bb000000 0x1ddfe1fe00000056 0x803bbfc3fc000000

def z130 : W := mkw 0x5500011022200003 0x02aa000220444000 0x0000000000000000 0x0000000000000000

def z131 : W := mkw 0x0a0000a114401200 0x0014000142288024 0x180001e03c000000 0xa0300003c0780000

def z132 : W := mkw 0x000e104008048014 0x08001c2080100900 0x001e000000000004 0x00003c0000000000

def z133 : W := mkw 0x0a00008110400200 0x0014000102208004 0x02000001c04003a0 0x4804000003808007

def z134 : W := mkw 0x5e0001b336c01a01 0x00bc0003666d8034 0x7e0003ffffc01fe1 0xf8fc0007ffff803f

def z135 : W := mkw 0x1493a8002b164000 0x4029275000562c80 0xfffffc003fffe07e 0x3ffffff8007fffc0

def z136 : W := mkw 0x1400000022000000 0x0028000000440000 0x7c0000003f800040 0x30f80000007f0000

def z137 : W := mkw 0xabe8fe8fc19b6da0 0x3b57d1fd1f8336db 0xe7e1fe1fc3fffffb 0x5fcfc3fc3f87ffff

def z138 : W := mkw 0x0a2c16c140000000 0x0814582d82800000 0x5a3e1fe1c000002d 0xc0b47c3fc3800000

def z139 : W := mkw 0xdfffdffddc45b694 0x3fbfffbffbb88b6d 0xfffffffffc47ffff 0xebfffffffff88fff

def z140 : W := mkw 0xdffddfddc01861a0 0x3fbffbbfbb8030c3 0xdfffffffc078e3ff 0xcdbfffffff80f1c7

def z141 : W := mkw 0x9fbf9ee15c45b694 0x093f7f3dc2b88b6d 0xffffffe1fc47ffff 0xebffffffc3f88fff

def z142 : W := mkw 0x4a6e57fddc45b694 0x3e94dcaffbb88b6d 0xfa3e1ffffc47ffad 0xebf47c3ffff88fff

def z143 : W := mkw 0x20aefe444917e4b4 0x18415dfc88922fc9 0x803ffc000007e00e 0x03007ff800000fc0

def z144 : W := mkw 0xdfd1c99d80000000 0x37bfa3933b000000 0x5fc1e3ffc0000073 0xc0bf83c7ff800000

def z145 : W := mkw 0x5f6603fbbeed1f07 0x02becc07f77dda3e 0x7ffe03ffffff1ffd 0xfefffc07fffffe3f

def z146 : W := mkw 0x002406c140000000 0x0800480d82800000 0x000003e1c0000001 0xc0000007c3800000

def z147 : W := mkw 0xdfc89d99c0000000 0x3bbf913b33800000 0x5fc01fffc0000071 0xc0bf803fff800000

def z148 : W := mkw 0xdffddffff6e81b03 0x3fbffbbfffedd036 0x7ffffffffff81fff 0xfcfffffffffff03f

def z149 : W := mkw 0x5f6e17f9dc45b694 0x0abedc2ff3b88b6d 0xfffe1ffffc47fffd 0xebfffc3ffff88fff

def z150 : W := mkw 0x9fbfbee17f77f694 0xc93f7f7dc2feefed 0xffffffe1ffffffff 0xffffffffc3ffffff

def z151 : W := mkw 0xd5d1c91c80000000 0x37aba39239000000 0x05c1e01e00000052 0x000b83c03c000000

def z152 : W := mkw 0x0b00008110600202 0x021600010220c004 0x0000000000000000 0x0000000000000000

def z153 : W := mkw 0xa0bdfe44411364a0 0x3d417bfc888226c9 0x803ffc000007e00e 0x03007ff800000fc0

def z154 : W := mkw 0xdffddfffe6801801 0x3fbffbbfffcd0030 0x7fffffffff801c7f 0xf0ffffffffff0038

def z155 : W := mkw 0x5400011000000000 0x00a8000220000000 0x5c0003fe00000041 0x80b80007fc000000

def z156 : W := mkw 0x406447ddc0000000 0x3e80c88fbb800000 0x000003ffc0000001 0xc0000007ff800000

def z157 : W := mkw 0x002e16404805a494 0x08005c2c80900b49 0x803e1c000007e00c 0x03007c3800000fc0

def z158 : W := mkw 0x0a0000a114401200 0x0014000142288024 0x7a0003e1fc401fa1 0xe8f40007c3f8803f

def z159 : W := mkw 0x8180880000304000 0x8103011000006080 0x01c0000000380010 0x0403800000007000

def z160 : W := mkw 0x9f99b80023324000 0xc13f337000466480 0x5ffffc0003b8007e 0x14bffff800077000

def z161 : W := mkw 0x20e0ee0cc11364a0 0x1041c1dc198226c9 0xc7e1fe1fc007e07b 0x438fc3fc3f800fc0

def z162 : W := mkw 0xdf3d53d500000000 0x2fbe7aa7aa000000 0x5c3fe3fe0000004f 0x80b87fc7fc000000

def z163 : W := mkw 0xbffbfe0efbffeda0 0xd17ff7fc1df7ffdb 0xfffffe1fffffffff 0x7ffffffc3fffffff

def z164 : W := mkw 0x404001bb84881b03 0x0280800377091036 0x000003ffc0001f81 0xc0000007ff80003f

def z165 : W := mkw 0x5f40019980000000 0x02be800333000000 0x5fc003ffc0000071 0xc0bf8007ff800000

def z166 : W := mkw 0x000400e104001214 0x08000801c2080024 0x000001e000000000 0x80000003c0000000

def z167 : W := mkw 0x74f7eb7eaf9f5d2d 0x54e9efd6fd5f3eba 0x7dffe3fe3fbf1c5f 0xb6fbffc7fc7f7e38

def z168 : W := mkw 0x5f0001b136601203 0x02be0003626cc024 0x180001e03c000000 0xa0300003c0780000

def z169 : W := mkw 0x6064477ec4893dad 0x14c0c88efd89127b 0x000003ffc0001f81 0xc0000007ff80003f

def z170 : W := mkw 0x74f7ef7eef871c0d 0x54e9efdefddf0e38 0x7fffffffff871c7f 0xf2ffffffffff0e38

def z171 : W := mkw 0x8abfdee55c45b694 0x3d157fbdcab88b6d 0xfa3fffe1fc47ffaf 0xebf47fffc3f88fff

def z172 : W := mkw 0x141320003b76c000 0xc02826400076ed80 0xfc3fe0003fffe04e 0x3ff87fc0007fffc0

def z173 : W := mkw 0x741761762f86180d 0x44e82ec2ec5f0c30 0x1c1fe1fe3f800046 0xb0383fc3fc7f0000

def z174 : W := mkw 0x7effffffffdfffbd 0x5cfdffffffffbfff 0xffffffffffffffff 0xffffffffffffffff

def z175 : W := mkw 0x206446efc4893fb4 0x1840c88ddf89127f 0x000003ffc0001f81 0xc0000007ff80003f

def z176 : W := mkw 0x200220221ddfffb4 0x00400440443bbfff 0xa00000003fffff80 0x3f400000007fffff

def z177 : W := mkw 0x400401d100000000 0x2e800803a2000000 0x000001e000000000 0x80000003c0000000

def z178 : W := mkw 0x00808c00401060a0 0x10010118008020c1 0x80001c000000e000 0x01000038000001c0

def z179 : W := mkw 0x5435437626801801 0x04a86a86ec4d0030 0x7c3fe3fe3f801c4f 0xb0f87fc7fc7f0038

def z180 : W := mkw 0xfffffbffbfffdf0f 0xc7fffff7ff7fffbe 0xffffffffffffffff 0xffffffffffffffff

def z181 : W := mkw 0xdffddfffc4881b03 0x3fbffbbfff891036 0x5fffffffc0001fff 0xc0bfffffff80003f

def z182 : W := mkw 0x8b8898001070c000 0x811711300020e180 0x83c01c000078e030 0x0d0780380000f1c0

def z183 : W := mkw 0xffffffffef871c0d 0x7fffffffffdf0e38 0x7fffffffff871c7f 0xf2ffffffffff0e38

def z184 : W := mkw 0x20e0ce0ec0892da0 0x1041c19c1d81125b 0x47e1fe1fc0001ffb 0x408fc3fc3f80003f

def z185 : W := mkw 0x7431631623830c09 0x44e862c62c470618 0x6421e21e03871c4b 0x12c843c43c070e38

def z186 : W := mkw 0xdfffffddeb060000 0x7fbfffffbbd60c00 0x7fffffffff87007f 0xf2ffffffffff0e00

def z187 : W := mkw 0x5f6e17fbfeedbf97 0x0abedc2ff7fddb7f 0xfffe1ffffffffffd 0xfffffc3fffffffff

def z188 : W := mkw 0x9f9bbc817b76e290 0xc93f377902f6edc5 0xfffffc01ffffe3fe 0x7ffffff803ffffc7

def z189 : W := mkw 0x9593a8003b76c000 0xc12b27500076ed80 0xa5c1e0003fffe052 0x3f4b83c0007fffc0

def z190 : W := mkw 0x0040000a80880900 0x0000800015011012 0x67c0021fc3f81ff1 0x5ccf80043f87f03f

def z191 : W := mkw 0x0000200023324000 0xc000004000466480 0x0000000003b80000 0x1400000000077000

def z192 : W := mkw 0x5415015000000000 0x04a82a02a0000000 0x181e01e000000004 0x80303c03c0000000

def z193 : W := mkw 0xffffffffdddfffb4 0x3fffffffffbbbfff 0xffffffffffffffff 0xffffffffffffffff

def z194 : W := mkw 0x20e4eeefc59b7fb4 0x1841c9dddf8b36ff 0xe7e1ffffc3fffffb 0xdfcfc3ffff87ffff

def z195 : W := mkw 0x1f2e16e17e65b694 0x083e5c2dc2fccb6d 0xfffe1fe1fffffffd 0xfffffc3fc3ffffff

def z196 : W := mkw 0x6024437604811c0d 0x04c04886ec090238 0x000003fe00001c01 0x80000007fc000038

def z197 : W := mkw 0x2a2e36e37fc7be9d 0x48545c6dc6ff8f7d 0xfa3e1fe1ffc7ffad 0xfbf47c3fc3ff8fff

def z198 : W := mkw 0x406447fdc4013694 0x3e80c88ffb88026d 0x000003ffc0001f81 0xc0000007ff80003f

def z199 : W := mkw 0x80bdde4440000000 0x3d017bbc88800000 0x003ffc000000000e 0x00007ff800000000

def z200 : W := mkw 0x0082a8003b76c000 0xc00105500076ed80 0xe7e1fc003fffe07a 0x3fcfc3f8007fffc0

def z201 : W := mkw 0x809bb8000916c000 0xc101377000122d80 0x803ffc000007e00e 0x03007ff800000fc0

def z202 : W := mkw 0xdfdbb999bb76c000 0xc3bfb7733376ed80 0xffffffffffffe07f 0xffffffffffffffc0

def z203 : W := mkw 0x20c0ac0ac19b6da0 0x10418158158336db 0xa3c01c01c3ffffb0 0x5f4780380387ffff

def z204 : W := mkw 0x9f9998001070c000 0x813f33300020e180 0xdffffc000078e07e 0x0dbffff80000f1c0

def z205 : W := mkw 0xc0fddfddc0000000 0x3f81fbbfbb800000 0x003fffffc000000f 0xc0007fffff800000

def z206 : W := mkw 0x5f40019ba2a80903 0x02be800337455012 0x5fc003ffc3b80071 0xd4bf8007ff877000

def z207 : W := mkw 0x5f7543dd80000000 0x06beea87bb000000 0x5fffe3ffc000007f 0xc0bfffc7ff800000

def z208 : W := mkw 0x200220222f9f7dad 0x40400440445f3efb 0xa00000003fffff80 0x3f400000007fffff

def z209 : W := mkw 0x000220223ffedb03 0xc0000440447ffdb6 0xa00000003fffff80 0x3f400000007fffff

def z210 : W := mkw 0x0ac89c89d058e3b0 0x1815913913a0b1c7 0x83c01c01c078e3b0 0x4d0780380380f1c7

def z211 : W := mkw 0x0080a80001124000 0x0001015000022480 0x8021fc000007e00a 0x030043f800000fc0

def z212 : W := mkw 0x543763542b060000 0x44a86ec6a8560c00 0x7c3fe3fe3f87004f 0xb2f87fc7fc7f0e00

def z213 : W := mkw 0x0a0814815040a290 0x0814102902a08145 0x82001c01c040e3a0 0x49040038038081c7

def z214 : W := mkw 0x2aaefee55d57f6b4 0x18555dfdcabaafed 0xfa3fffe1fc47ffaf 0xebf47fffc3f88fff

def z215 : W := mkw 0x002606604c053484 0x00004c0cc0980a69 0xfa3e1fe1fc47ffad 0xebf47c3fc3f88fff

def z216 : W := mkw 0x0040002ab6e81b03 0x00008000556dd036 0x67c0021ffff81ff1 0x7ccf80043ffff03f

def z217 : W := mkw 0x1f0220003b76c000 0xc03e04400076ed80 0xffc000003fffe070 0x3fff8000007fffc0

def z218 : W := mkw 0x7e3f73f73fc79e1d 0x4cfc7ee7ee7f8f3c 0x7c3fe3fe3f871c4f 0xb2f87fc7fc7f0e38

def z219 : W := mkw 0x0040008980080302 0x0200800113001006 0x00000001c0000380 0x4000000003800007

def z220 : W := mkw 0x2040200a819b6da0 0x00408040150336db 0xe7c0021fc3fffff1 0x5fcf80043f87ffff

def z221 : W := mkw 0x1411000000000000 0x0028220000000000 0x5c3fe0000000004e 0x00b87fc000000000

def z222 : W := mkw 0x0a4000ab94c81b00 0x0014800157299036 0x7fc003fffff81ff1 0xfcff8007fffff03f

def z223 : W := mkw 0x7e3f77f77fc7be9d 0x4cfc7eefeeff8f7d 0xfe3fffffffc7ffef 0xfbfc7fffffff8fff

def z224 : W := mkw 0xffffffffffc7be9d 0x7fffffffffff8f7d 0xffffffffffc7ffff 0xfbffffffffff8fff

def z225 : W := mkw 0x9fd99c89c0000000 0x3b3fb33913800000 0x5ffffc01c000007e 0x40bffff803800000

def z226 : W := mkw 0x544001bba6881b03 0x02a88003774d1036 0x7c0003ffff801fc1 0xf0f80007ffff003f

def z227 : W := mkw 0x5f40019bb2e80b03 0x02be80033765d016 0x07c0001fc3f803f0 0x5c0f80003f87f007

def z228 : W := mkw 0x5f4001b9b6681303 0x02be8003736cd026 0x1bc001e1fc7803b0 0xec378003c3f8f007

def z229 : W := mkw 0x9f9b98003a74c000 0xc13f37300074e980 0x9bde1c003c78e034 0x2d37bc380078f1c0

def z230 : W := mkw 0x0a08100000000000 0x0014102000000000 0x5a3e1c000000002c 0x00b47c3800000000

def z231 : W := mkw 0x0aecdecdc0000000 0x1815d9bd9b800000 0x5fffffffc000007f 0xc0bfffffff800000

def z232 : W := mkw 0x0a2c16e154401200 0x0814582dc2a88024 0x7a3e1fe1fc401fad 0xe8f47c3fc3f8803f

def z233 : W := mkw 0x74f5ef5ec19b6da0 0x14e9ebdebd8336db 0xffffffffc3ffffff 0xdfffffffff87ffff

def z234 : W := mkw 0xdfd1c9bfb6e81b03 0x37bfa3937f6dd036 0x7fc1e3fffff81ff3 0xfcff83c7fffff03f

def z235 : W := mkw 0x9fbffe447b76c000 0xfd3f7ffc88f6ed80 0xfffffc003fffe07e 0x3ffffff8007fffc0

def z236 : W := mkw 0x0a0a14815844a290 0x0814142902b08945 0xfa3e1c01fc47e3ac 0x6bf47c3803f88fc7

def z237 : W := mkw 0xdfc89dbbf6e81b03 0x3bbf913b77edd036 0x7fc01ffffff81ff1 0xfcff803ffffff03f

def z238 : W := mkw 0x2020620401030400 0x004040c408020608 0x0021e0000007000a 0x020043c000000e00

def z239 : W := mkw 0x002c164040000000 0x0800582c80800000 0x003e1c000000000c 0x00007c3800000000

def z240 : W := mkw 0x0a2e16405845a494 0x08145c2c80b08b49 0xfa3e1c003c47e02c 0x2bf47c3800788fc0

def z241 : W := mkw 0x2aeafe0ed9dfeda0 0x1055d5fc1db3bfdb 0xfffffe1fffffffff 0x7ffffffc3fffffff

def z242 : W := mkw 0x7f4021bbb7fb7fa3 0x02fe8043776ff6ff 0xffc003fffffffff1 0xffff8007ffffffff

def z243 : W := mkw 0x203762440907040c 0x44406ec488120e08 0x003fe0000007000e 0x02007fc000000e00

def z244 : W := mkw 0x7411613627821809 0x44e822c26c4f0430 0x7c01e3fe3f801c43 0xb0f803c7fc7f0038

def z245 : W := mkw 0x2a3f76e55d47b69c 0x4c547eedcaba8f6d 0xfa3fffe1fc47ffaf 0xebf47fffc3f88fff

def z246 : W := mkw 0x809bb8003b76c000 0xc10137700076ed80 0xa03ffc003fffe00e 0x3f407ff8007fffc0

def z247 : W := mkw 0x547547ddc0000000 0x3ea8ea8fbb800000 0x5c3fe3ffc000004f 0xc0b87fc7ff800000

def z248 : W := mkw 0x0a2c16c140012480 0x0814582d82800249 0xfa3e1fe1c047ffad 0xcbf47c3fc3808fff

def z249 : W := mkw 0x4040019980000000 0x0280800333000000 0x000003ffc0000001 0xc0000007ff800000

def z250 : W := mkw 0x20a0ee04411364a0 0x104141dc088226c9 0xe221fe01c047ffab 0x4bc443fc03808fff

def z251 : W := mkw 0x200220223fc7be9d 0x40400440447f8f7d 0xa00000003fc7ff80 0x3b400000007f8fff

def z252 : W := mkw 0x4a6c57ddc0000000 0x3e94d8afbb800000 0x5a3e1fffc000002d 0xc0b47c3fff800000

def z253 : W := mkw 0x1f40000ab2e80900 0x003e80001565d012 0x7fc0021ffff81ff1 0x7cff80043ffff03f

def z254 : W := mkw 0xd4bddf5440000000 0x3da97bbea8800000 0x5c3ffffe0000004f 0x80b87ffffc000000

def z255 : W := mkw 0xdf7d57ddc0000000 0x3fbefaafbb800000 0x181e03ffc0000005 0xc0303c07ff800000

def z256 : W := mkw 0xff3f73763fe79c0d 0xc5fe7ee6ec7fcf38 0x7c3fe3fe3f871c4f 0xb2f87fc7fc7f0e38

def z257 : W := mkw 0x0a0a10a11c449200 0x0014142142388924 0xfa3e1fe1fc47ffad 0xebf47c3fc3f88fff

def z258 : W := mkw 0x200220223ff7dc0d 0xc0400440447fefb8 0xa00000003ffffc00 0x3f400000007ffff8

def z259 : W := mkw 0x0000000000000000 0x0000000000000000 0xe2201c000047e028 0x0bc4403800008fc0

def z260 : W := mkw 0xdffdffddc1124000 0x3fbffbffbb822480 0xffffffffc3ffe07f 0xdfffffffff87ffc0

def z261 : W := mkw 0x20e0ee0ec19b6da0 0x1041c1dc1d8336db 0x85e1fc1e03bfe05a 0x170bc3f83c077fc0

def z262 : W := mkw 0x400401700400100d 0x04800802e0080020 0x000001e000000000 0x80000003c0000000

def z263 : W := mkw 0x5f7543ffb6e81b03 0x06beea87ff6dd036 0x7fffe3fffff81fff 0xfcffffc7fffff03f

def z264 : W := mkw 0x60e4efdfc19b6da0 0x3ec1c9dfbf8336db 0xe7e1ffffc3fffffb 0xdfcfc3ffff87ffff

def z265 : W := mkw 0x543703702e05140d 0x44a86e06e05c0a28 0x783e03e03c071c0d 0xa2f07c07c0780e38

def z266 : W := mkw 0x000a100008048000 0x0000142000100900 0x803e1c000007e00c 0x03007c3800000fc0

def z267 : W := mkw 0x000200223eedbf97 0x00000400447ddb7f 0xa00000003fffff80 0x3f400000007fffff

def z268 : W := mkw 0x000200201c45b694 0x0000040040388b6d 0xa00000003c47ff80 0x2b40000000788fff

def z269 : W := mkw 0xf5b7eb762fb75c0d 0xc5eb6fd6ec5f6eb8 0x7dffe3fe3fbf1c5f 0xb6fbffc7fc7f7e38

def z270 : W := mkw 0x5f0001b136601203 0x02be0003626cc024 0x7fc001e03ff80070 0xbcff8003c07ff000

def z271 : W := mkw 0x0b00000010600000 0x001600000020c000 0x03c0000000780030 0x0c0780000000f000

def z272 : W := mkw 0x743763763fef1f0f 0x44e86ec6ec7fde3e 0x7c3fe3fe3fff1fcf 0xbef87fc7fc7ffe3f

def z273 : W := mkw 0x80bfbe404917e494 0xc9017f7c80922fc9 0x803ffc000007e00e 0x03007ff800000fc0

def z274 : W := mkw 0x2060460ec0892da0 0x1040c08c1d81125b 0x67c0021fc3f81ff1 0x5ccf80043f87f03f

def z275 : W := mkw 0x8b8ab8003b76c000 0xc11715700076ed80 0xa3c01c003fffe030 0x3f478038007fffc0

def z276 : W := mkw 0x5f4221bbbffedb03 0xc2be8443777ffdb6 0xffc003fffffffff1 0xffff8007ffffffff

def z277 : W := mkw 0x1f00002236e81b03 0x003e0000446dd036 0x7fc000003ff81ff0 0x3cff8000007ff03f

def z278 : W := mkw 0x0a00000010400000 0x0014000000208000 0x7a0000003c400020 0x28f4000000788000

def z279 : W := mkw 0x00e0ce0ec0880900 0x1001c19c1d811012 0x67e1fe1fc3f81ffb 0x5ccfc3fc3f87f03f

def z280 : W := mkw 0xbff9fe0ec19b6da0 0x117ff3fc1d8336db 0xfffffe1fc3ffffff 0x5ffffffc3f87ffff

def z281 : W := mkw 0x9593a8002b364000 0xc12b275000566c80 0x7dffe0003fbf005e 0x36fbffc0007f7e00

def z282 : W := mkw 0x2060460ec0892da0 0x1040c08c1d81125b 0xe2201e1fc047ffa9 0x4bc4403c3f808fff

def z283 : W := mkw 0x0040000880080100 0x0000800011001002 0x03c00001c07803b0 0x4c0780000380f007

def z284 : W := mkw 0x0a8ab8001956c000 0x001515700032ad80 0xfffffc003fffe07e 0x3ffffff8007fffc0

def z285 : W := mkw 0xdffddfdfe2a80903 0x3fbffbbfbfc55012 0x5fffffffc3b8007f 0xd4bfffffff877000

def z286 : W := mkw 0x0a08148140000000 0x0814102902800000 0x02001c01c0000020 0x4004003803800000

def z287 : W := mkw 0xdf3f17f15c45b694 0x2fbe7e2fe2b88b6d 0xfa3e1fe1fc47ffad 0xebf47c3fc3f88fff

def z288 : W := mkw 0x809bb8000916c000 0xc101377000122d80 0xe7fffc0003ffe07e 0x1fcffff80007ffc0

def z289 : W := mkw 0x0b40008b90e80b02 0x021680011721d016 0x67c0021fc3f81ff1 0x5ccf80043f87f03f

def z290 : W := mkw 0x9fdbb889bb7ec302 0xc33fb7711376fd86 0xfffffc01ffffe3fe 0x7ffffff803ffffc7

def z291 : W := mkw 0x0035424400000000 0x04006a8488000000 0x003fe0000000000e 0x00007fc000000000

def z292 : W := mkw 0x9f9bb8002b060000 0x413f377000560c00 0x7ffffc003f87007e 0x32fffff8007f0e00

def z293 : W := mkw 0x0a0a100018448000 0x0014142000308900 0x181e00003c000004 0x20303c0000780000

def z294 : W := mkw 0xdffddfddd040a290 0x3fbffbbfbba08145 0xdfffffffc040e3ff 0xc9bfffffff8081c7

def z295 : W := mkw 0x000600600c041004 0x00000c00c0180820 0x181e01e03c000004 0xa0303c03c0780000

def z296 : W := mkw 0x1e1b30003b468000 0x403c366000768d00 0xfe3ffc003fc7e06e 0x3bfc7ff8007f8fc0

def z297 : W := mkw 0x5f5701fbbeec1b0f 0x46beae03f77dd836 0x7fde03fffff81ff5 0xfcffbc07fffff03f

def z298 : W := mkw 0x0a2602e11c451604 0x00144c05c2388a2c 0x7a3e03e1fc471fad 0xeaf47c07c3f88e3f

def z299 : W := mkw 0x4a6e17fbdccdbf97 0x0a94dc2ff7b99b7f 0xfa3e1ffffc47ffad 0xebf47c3ffff88fff

def z300 : W := mkw 0x5f40019990680302 0x02be80033320d006 0x5fc003ffc07803f1 0xccbf8007ff80f007

def z301 : W := mkw 0xdf5b11bbbeec9b03 0xc3beb623777dd936 0x7fde03fffff81ff5 0xfcffbc07fffff03f

def z302 : W := mkw 0xbf9bb8023bffeda0 0xc17f37700477ffdb 0xfffffc003ffffffe 0x3ffffff8007fffff

def z303 : W := mkw 0x2080a802019b6da0 0x00410150040336db 0xe7e1fc0003fffffa 0x1fcfc3f80007ffff

def z304 : W := mkw 0x0026024008050404 0x00004c0480100a08 0x003e00000007000c 0x02007c0000000e00

def z305 : W := mkw 0x000200200c051404 0x0000040040180a28 0x200000003c071c00 0x2240000000780e38

def z306 : W := mkw 0xb5f1ee0ee3bb6da0 0xd16be3dc1dc776db 0xe7e1fe1fc3fffffb 0x5fcfc3fc3f87ffff

def z307 : W := mkw 0xdffdffdde3324000 0xffbffbffbbc66480 0x5fffffffc3b8007f 0xd4bfffffff877000

def z308 : W := mkw 0x0a0e10e11c449214 0x08141c21c2388924 0x7a1e03e1fc401fa5 0xe8f43c07c3f8803f

def z309 : W := mkw 0x8bc89c89d0680302 0x3b17913913a0d006 0x03c01c01c07803b0 0x4c0780380380f007

def z310 : W := mkw 0x406447ffc4881b03 0x3e80c88fff891036 0x000003ffc0001f81 0xc0000007ff80003f

def z311 : W := mkw 0x404001bbb6e81b03 0x02808003776dd036 0x200003fffff81f81 0xfc400007fffff03f

def z312 : W := mkw 0xdf1b11b13e649203 0xc3be3623627cc924 0x181e01e03c000004 0xa0303c03c0780000

def z313 : W := mkw 0x80bffe444916c000 0xfd017ffc88922d80 0x803ffc000007e00e 0x03007ff800000fc0

def z314 : W := mkw 0x2aecfecfc19b6da0 0x1855d9fd9f8336db 0xffffffffc3ffffff 0xdfffffffff87ffff

def z315 : W := mkw 0x0a2e12e11c459614 0x08145c25c2388b2c 0x783e03e03c071c0d 0xa2f07c07c0780e38

def z316 : W := mkw 0x20206206019b6da0 0x004040c40c0336db 0xe421e21e03ffffcb 0x1fc843c43c07ffff

def z317 : W := mkw 0x0002000018448000 0x0000040000308900 0xa00000003c47e000 0x2b40000000788fc0

def z318 : W := mkw 0x1f80a80033724000 0x003f01500066e480 0xffe1fc003fffe07a 0x3fffc3f8007fffc0

def z319 : W := mkw 0x80889c0040000000 0x3901113800800000 0x00001c0000000000 0x0000003800000000

def z320 : W := mkw 0x1f400089b2680302 0x023e80011364d006 0x7fc00001fff803f0 0x7cff800003fff007

def z321 : W := mkw 0xd5d1e91ca3324000 0xf7aba3d239466480 0x05c1e01e03b80052 0x140b83c03c077000

def z322 : W := mkw 0x20a0ea0601934c00 0x004141d40c032698 0xe7e1fe1e03fffc7b 0x1fcfc3fc3c07fff8

def z323 : W := mkw 0xfffddfffc4811c0d 0x3ffffbbfff890238 0x5fffffffc0001c7f 0xc0bfffffff800038

def z324 : W := mkw 0xbffffeefffffffb4 0xd97ffffddfffffff 0xffffffffffffffff 0xffffffffffffffff

def z325 : W := mkw 0x8091a80001124000 0xc101235000022480 0x0001e00000000002 0x000003c000000000

def z326 : W := mkw 0x5f4201bbbeedbf97 0x02be8403777ddb7f 0xffc003fffffffff1 0xffff8007ffffffff

def z327 : W := mkw 0x20b7ee44491764ac 0x54416fdc88922ec9 0x803ffc000007e00e 0x03007ff800000fc0

def z328 : W := mkw 0x5fc08dbbf6f87ba3 0x12bf811b77edf0f7 0xffc01ffffff8fff1 0xfdff803ffffff1ff

def z329 : W := mkw 0x4b4001bb94e81b03 0x029680037729d036 0x03c003ffc0781fb1 0xcc078007ff80f03f

def z330 : W := mkw 0x0a0e10e11c45b694 0x08141c21c2388b6d 0xb81e01e03c47ff84 0xab703c03c0788fff

def z331 : W := mkw 0x743743762e851c0d 0x44e86e86ec5d0a38 0x181e03fe3c001c05 0xa0303c07fc780038

def z332 : W := mkw 0x9ffbfe0cfb76c000 0xd13ff7fc19f6ed80 0xfffffe1fffffe07f 0x7ffffffc3fffffc0

def z333 : W := mkw 0x7fe0ef9fc19b6da0 0x12ffc1df3f8336db 0xffe1ffffc3fffffb 0xdfffc3ffff87ffff

def z334 : W := mkw 0xdffddfddd070c000 0xbfbffbbfbba0e180 0xdfffffffc078e07f 0xcdbfffffff80f1c0

def z335 : W := mkw 0x2040400e80880920 0x104080801d011012 0x0000001e00000000 0x000000003c000000

def z336 : W := mkw 0x74f1ef1ee39b6da9 0x54e9e3de3dc736db 0xe7e1fe1fc3fffffb 0x5fcfc3fc3f87ffff

def z337 : W := mkw 0x20e0ee0ec19b6da0 0x1041c1dc1d8336db 0x05c1e21fc3b81fd3 0x540b83c43f87703f

def z338 : W := mkw 0x0a0c10c100000000 0x0814182182000000 0x181e01e000000004 0x80303c03c0000000

def z339 : W := mkw 0x0060060ac0892d80 0x0000c00c1581125b 0xe7e01e1fc3fffff9 0x5fcfc03c3f87ffff

def z340 : W := mkw 0x5f4001b9b6601203 0x02be8003736cc024 0x5fc003fffc000071 0xe0bf8007fff80000

def z341 : W := mkw 0x20e0ee0ec19b6da0 0x1041c1dc1d8336db 0x8021fe1fc007ff8b 0x430043fc3f800fff

def z342 : W := mkw 0x202662660d871c04 0x00404cc4cc1b0e38 0x7c3fe3fe3f871c4f 0xb2f87fc7fc7f0e38

def z343 : W := mkw 0x7e3f73763fc79c0d 0x44fc7ee6ec7f8f38 0xfe3ffffe3fc7fc6f 0xbbfc7ffffc7f8ff8

def z344 : W := mkw 0xfffdffddc11364a0 0x3ffffbffbb8226c9 0xdfffffffc007e07f 0xc3bfffffff800fc0

def z345 : W := mkw 0x20a0ee04411364a0 0x104141dc088226c9 0xe7e1fc0003ffe07a 0x1fcfc3f80007ffc0

def z346 : W := mkw 0xf4bffb762f97dc0d 0xc5e97ff6ec5f2fb8 0xfc3ffffe3f87fc4f 0xb3f87ffffc7f0ff8

def z347 : W := mkw 0x80fdde4cc0000000 0x3d01fbbc99800000 0x47fffe1fc000007f 0x408ffffc3f800000

def z348 : W := mkw 0x5f4e11fbbeec9b17 0x0abe9c23f77dd936 0x7fde03fffff81ff5 0xfcffbc07fffff03f

def z349 : W := mkw 0x202442440001040c 0x0440488488000208 0x0000000000000000 0x0000000000000000

def z350 : W := mkw 0x7f7763ffaf871c0d 0x46feeec7ff5f0e38 0x7fffe3ffff871c7f 0xf2ffffc7ffff0e38

def z351 : W := mkw 0x801b100008048000 0xc100362000100900 0x001e000000000004 0x00003c0000000000

def z352 : W := mkw 0x8b08100010608000 0x811610200020c100 0x0000000000000000 0x0000000000000000

def z353 : W := mkw 0x2ae0eeafd5db7fa0 0x1055c1dd5fabb6ff 0xffe1fffffffffffb 0xffffc3ffffffffff

def z354 : W := mkw 0x20e0ea0e819b4d20 0x1041c1d41d03369a 0x65e1e21e03bf1c5b 0x16cbc3c43c077e38

def z355 : W := mkw 0x74b7ef766f977cad 0x54e96fdeecdf2ef9 0xfc3ffffe3f87fc4f 0xb3f87ffffc7f0ff8

def z356 : W := mkw 0x5e2e17f37ec5be95 0x08bc5c2fe6fd8b7d 0xfe3e1fffffc7ffed 0xfbfc7c3fffff8fff

def z357 : W := mkw 0xbf9bb8223ff7dc0d 0xc17f3770447fefb8 0xfffffc003ffffc7e 0x3ffffff8007ffff8

def z358 : W := mkw 0x741361162b860809 0x44e826c22c570c10 0x7c3fe01e3f87004e 0x32f87fc03c7f0e00

def z359 : W := mkw 0x8abfbee15d57f694 0xc9157f7dc2baafed 0xfa3fffe1fc47ffaf 0xebf47fffc3f88fff

def z360 : W := mkw 0x743763540907040c 0x44e86ec6a8120e08 0x5c3fe3fe0007004f 0x82b87fc7fc000e00

def z361 : W := mkw 0x9f9b980018448000 0x013f373000308900 0xfffffc003c47e07e 0x2bfffff800788fc0

def z362 : W := mkw 0x7f4221bbbfef1f0f 0x42fe8443777fde3e 0x7fc003ffffff1ff1 0xfeff8007fffffe3f

def z363 : W := mkw 0x743767766f873c8d 0x44e86eceecdf0e79 0xfe3fffffffc7ffef 0xfbfc7fffffff8fff

def z364 : W := mkw 0x8bec9ec9c0000000 0x3b17d93d93800000 0x5bfe1fe1c000003d 0xc0b7fc3fc3800000

def z365 : W := mkw 0xdfbddfd540000000 0x3fbf7bbfaa800000 0x183ffde00000000e 0x80307ffbc0000000

def z366 : W := mkw 0x7ff7efffffff7faf 0x56ffefdffffffeff 0xffffffffffffffff 0xffffffffffffffff

def z367 : W := mkw 0x2060620e818b0d00 0x0040c0c41d03161a 0x67e1e21fc3ff1ffb 0x5ecfc3c43f87fe3f

def z368 : W := mkw 0x9fbfba603f77d404 0xc13f7f74c07eefa8 0xffffffe03ffffc7f 0xbfffffffc07ffff8

def z369 : W := mkw 0xf591e91623b24809 0xc5eb23d22c476490 0x05c1e01e03b80052 0x140b83c03c077000

def z370 : W := mkw 0x74e0ef3ee79b7da1 0x10e9c1de7dcf36fb 0xffe1fffffffffffb 0xffffc3ffffffffff

def z371 : W := mkw 0x5f5321bbbfee1b03 0x42bea643777fdc36 0x7fffe3ffffff1fff 0xfeffffc7fffffe3f

def z372 : W := mkw 0xa0bffa440917c40c 0xc5417ff488122f88 0x803ffc000007e00e 0x03007ff800000fc0

def z373 : W := mkw 0x0020060040012480 0x0000400c00800249 0x00000201c0001f81 0x400000040380003f

def z374 : W := mkw 0xffffffdffbffeda0 0xffffffffbff7ffdb 0xffffffffffffffff 0xffffffffffffffff

def z375 : W := mkw 0x5f00013236e01801 0x00be0002646dc030 0x7fc003fe3ff81c71 0xbcff8007fc7ff038

def z376 : W := mkw 0xfffdfffff7fb7fa3 0x3ffffbffffeff6ff 0xffffffffffffffff 0xffffffffffffffff

def z377 : W := mkw 0xdffddfdfc0880900 0x3fbffbbfbf811012 0x7fffffffc3f81fff 0xdcffffffff87f03f

def z378 : W := mkw 0x0080880000104000 0x0001011000002080 0x83c01c000078e030 0x0d0780380000f1c0

def z379 : W := mkw 0xfffffffffff7dc0d 0xffffffffffffefb8 0xfffffffffffffc7f 0xfffffffffffffff8

def z380 : W := mkw 0x00400489c0000000 0x3a00800913800000 0x00000001c0000000 0x4000000003800000

def z381 : W := mkw 0x00c0880880184120 0x1001811011003082 0x01c0000000380010 0x0403800000007000

def z382 : W := mkw 0x2ae8fe8fd1dbefb0 0x1855d1fd1fa3b7df 0xe7e1fe1fc3fffffb 0x5fcfc3fc3f87ffff

def z383 : W := mkw 0x5f40011ab2e80903 0x02be80023565d012 0x7fc0001e3ff80070 0x3cff80003c7ff000

def z384 : W := mkw 0x743763762f9f7dad 0x44e86ec6ec5f3efb 0xfc3fe3fe3fffffcf 0xbff87fc7fc7fffff

def z385 : W := mkw 0x1f1320003b660000 0x403e26400076cc00 0x7fffe0003fff007e 0x3effffc0007ffe00

def z386 : W := mkw 0x743f77766f87bc9d 0x4ce87eeeecdf0f79 0xfc3ffffe3f87fc4f 0xb3f87ffffc7f0ff8

def z387 : W := mkw 0x5fe0cf9dc0000000 0x12bfc19f3b800000 0x5fe1ffffc000007b 0xc0bfc3ffff800000

def z388 : W := mkw 0xffffff7efffffdad 0xd5fffffefdfffffb 0xffffffffffffffff 0xffffffffffffffff

def z389 : W := mkw 0x0000002004013694 0x000000004008026d 0x0000000000001f80 0x000000000000003f

def z390 : W := mkw 0xdfdd9dd9c0000000 0x3fbfbb3bb3800000 0x1bde1de1c0000034 0xc037bc3bc3800000

def z391 : W := mkw 0x541721702f06100d 0x44a82e42e05e0c20 0x7c3fe1e03f87004e 0xb2f87fc3c07f0e00

def z392 : W := mkw 0x5e3f57f55c45b694 0x0cbc7eafeab88b6d 0xfe3ffffffc47ffef 0xebfc7ffffff88fff

def z393 : W := mkw 0x20e0ce0ec0996da0 0x1041c19c1d8132db 0x83c01e1fc078ffb1 0x4d07803c3f80f1ff

def z394 : W := mkw 0x9fdbbc89fb76c000 0xfb3fb77913f6ed80 0xfffffc01ffffe07e 0x7ffffff803ffffc0

def z395 : W := mkw 0x7435635623820809 0x44e86ac6ac470410 0x5c3fe3fe0380004f 0x90b87fc7fc070000

def z396 : W := mkw 0x0000000200800800 0x0000000004010010 0x6400021e03801c41 0x10c800043c070038

def z397 : W := mkw 0x00000000001861a0 0x00000000000030c3 0x800000000078e380 0x0d0000000000f1c7

def z398 : W := mkw 0x000200202e04100d 0x40000400405c0820 0x000000003c000000 0x2000000000780000

def z399 : W := mkw 0x5f0e11f13e649217 0x0abe1c23e27cc924 0x181e01e03c000004 0xa0303c03c0780000

def z400 : W := mkw 0x7f7f77ffffefbf9f 0x4efefeefffffdf7f 0xffffffffffffffff 0xffffffffffffffff

def z401 : W := mkw 0x000000001040a290 0x0000000000208145 0x800000000040e380 0x09000000000081c7

def z402 : W := mkw 0x203762640d07140c 0x44406ec4c81a0e28 0x783fe3e03c071c0f 0xa2f07fc7c0780e38

def z403 : W := mkw 0x0000048140002290 0x0800000902800045 0x00000001c0000380 0x4000000003800007

def z404 : W := mkw 0x5f4a11bbbeec9b03 0x02be9423777dd936 0xfffe1ffffffffffd 0xfffffc3fffffffff

def z405 : W := mkw 0xdfffdfddd8448000 0x3fbfffbfbbb08900 0xfffffffffc47e07f 0xebfffffffff88fc0

def z406 : W := mkw 0x7f3763f73fe71e0f 0x46fe6ec7ee7fce3c 0x7c3fe3fe3f871c4f 0xb2f87fc7fc7f0e38

def z407 : W := mkw 0x0a2c16e15441b694 0x0814582dc2a8836d 0x82001fe1c040ffa1 0xc904003fc38081ff

def z408 : W := mkw 0x9f1b10003a648000 0xc13e36200074c900 0x7fde00003ff80074 0x3cffbc00007ff000

def z409 : W := mkw 0x7477677eef8f3dad 0x54e8eecefddf1e7b 0x7c3fe3ffff871fcf 0xf2f87fc7ffff0e3f

def z410 : W := mkw 0x20f7ee4ec99f6dac 0x5441efdc9d933edb 0xe7fffe1fc3ffffff 0x5fcffffc3f87ffff

def z411 : W := mkw 0x0000002036601203 0x00000000406cc024 0x000000003c000000 0x2000000000780000

def z412 : W := mkw 0xa0fbfe0ec99feda0 0xd141f7fc1d933fdb 0xe7fffe1fc3ffffff 0x5fcffffc3f87ffff

def z413 : W := mkw 0x4024435400000000 0x04804886a8000000 0x000003fe00000001 0x80000007fc000000

def z414 : W := mkw 0x0140000880280102 0x0202800011005002 0x01c0000000380010 0x0403800000007000

def z415 : W := mkw 0x202622622f871c0d 0x40404c44c45f0e38 0x783e03e03f871c0d 0xb2f07c07c07f0e38

def z416 : W := mkw 0x747763ffaf8f1f0f 0x46e8eec7ff5f1e3e 0x7c3fe3ffff871fcf 0xf2f87fc7ffff0e3f

def z417 : W := mkw 0x9f1b10003a648000 0xc13e36200074c900 0xfa3e1c003c47e02c 0x2bf47c3800788fc0

def z418 : W := mkw 0x4040011a80880903 0x0280800235011012 0x0000001e00000000 0x000000003c000000

def z419 : W := mkw 0x0b4000a994681302 0x021680015328d026 0x7bc003e1fc781fb1 0xecf78007c3f8f03f

def z420 : W := mkw 0x959bb8002b36c000 0xc12b377000566d80 0x85fffc0003bfe05e 0x170bfff800077fc0

def z421 : W := mkw 0x741361362f871c0d 0x44e826c26c5f0e38 0x2401e01e3f871c42 0x324803c03c7f0e38

def z422 : W := mkw 0x0000002204881b03 0x0000000044091036 0x0000000000001f80 0x000000000000003f

def z423 : W := mkw 0x5540011880000000 0x02aa800231000000 0x05c0001e00000050 0x000b80003c000000

def z424 : W := mkw 0x1f00000000000000 0x003e000000000000 0x5fc0000000000070 0x00bf800000000000

def z425 : W := mkw 0x6a2e57f75cc5be9d 0x0cd45cafeeb98b7d 0xfa3e1ffffc47ffad 0xebf47c3ffff88fff

def z426 : W := mkw 0x0002000008040000 0x0000040000100800 0x783e00003c07000c 0x22f07c0000780e00

def z427 : W := mkw 0x9fbd9ec140000000 0x093f7b3d82800000 0x5fffffe1c000007f 0xc0bfffffc3800000

def z428 : W := mkw 0x00e0ce0cc0012480 0x1001c19c19800249 0xe7e1fe1fc047fffb 0x4bcfc3fc3f808fff

def z429 : W := mkw 0x200220223fef1f0f 0x40400440447fde3e 0x200000003fff1f80 0x3e400000007ffe3f

def z430 : W := mkw 0x0a2e12601c459404 0x00145c24c0388b28 0xfa3e1fe03c47fc2d 0xabf47c3fc0788ff8

def z431 : W := mkw 0x2060660ec19b6da0 0x1040c0cc1d8336db 0xa000021fc3ffff81 0x5f4000043f87ffff

def z432 : W := mkw 0xdfffdffddc449214 0x3fbfffbffbb88924 0x5ffffffffc00007f 0xe0bffffffff80000

def z433 : W := mkw 0x743763763fc7be9d 0x44e86ec6ec7f8f7d 0xfc3fe3fe3fc7ffcf 0xbbf87fc7fc7f8fff

def z434 : W := mkw 0x5f00019100000000 0x02be000322000000 0x180001e000000000 0x80300003c0000000

def z435 : W := mkw 0x7f6063bfb7eb1f03 0x02fec0c77f6fd63e 0x7fe1e3ffffff1ffb 0xfeffc3c7fffffe3f

def z436 : W := mkw 0x0a2e16e14c051404 0x08145c2dc2980a28 0x7a3e1fe1fc071c2d 0xe2f47c3fc3f80e38

def z437 : W := mkw 0x0a0000a336e81b03 0x00140001466dd036 0x7a0003e1fff81fa1 0xfcf40007c3fff03f

def z438 : W := mkw 0xdf9bb9b13f76d203 0xc3bf3773627eeda4 0xfffffde03fffe07e 0xbffffffbc07fffc0

def z439 : W := mkw 0x9f99b80001124000 0x013f337000022480 0xfffffc0003ffe07e 0x1ffffff80007ffc0

def z440 : W := mkw 0x9f9bb8003b76c000 0xc13f37700076ed80 0x1ddfe0003fb80056 0x343bbfc0007f7000

def z441 : W := mkw 0x2037624609870c0c 0x44406ec48c130e18 0x643fe21e03871c4f 0x12c87fc43c070e38

def z442 : W := mkw 0xdfd9999980000000 0x03bfb33333000000 0x5fffffffc000007f 0xc0bfffffff800000

def z443 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z444 : W := mkw 0x5f0001b136601203 0x02be0003626cc024 0x7a0003e1fc401fa1 0xe8f40007c3f8803f

def z445 : W := mkw 0x0000000222a80903 0x0000000004455012 0x0000000003b80000 0x1400000000077000

def z446 : W := mkw 0xdf5d11d980000000 0x2fbeba23b3000000 0x5fde03ffc0000075 0xc0bfbc07ff800000

def z447 : W := mkw 0x0a2e16c158448000 0x08145c2d82b08900 0xfa3e1fe1fc47e02d 0xebf47c3fc3f88fc0

def z448 : W := mkw 0xdfffdfddc805a494 0x3fbfffbfbb900b49 0xdfffffffc007e07f 0xc3bfffffff800fc0

def z449 : W := mkw 0x6024637605831c0d 0x04c048c6ec0b0638 0x6421e3fe03871c4b 0x92c843c7fc070e38

def z450 : W := mkw 0x9f1f10e13e649214 0xc93e3e21c27cc924 0x181e01e03c000004 0xa0303c03c0780000

def z451 : W := mkw 0x9f9bb8003b76c000 0xc13f37700076ed80 0x983ffc003c07e00e 0x23307ff800780fc0

def z452 : W := mkw 0x8bc89c89c01861a0 0x3b179139138030c3 0x83c01c01c078e3b0 0x4d0780380380f1c7

def z453 : W := mkw 0xdfd1a9bbb7fa5b03 0xc3bfa353776ff4b6 0x7fc1e3fffff81ff3 0xfcff83c7fffff03f

def z454 : W := mkw 0x8b88b8001172c000 0x811711700022e580 0xe7e1fc0003ffe07a 0x1fcfc3f80007ffc0

def z455 : W := mkw 0x54f5cf5cc0000000 0x14a9eb9eb9800000 0x5fffffffc000007f 0xc0bfffffff800000

def z456 : W := mkw 0x143722602f071404 0x40286e44c05e0e28 0x7c3fe3e03f871c4f 0xb2f87fc7c07f0e38

def z457 : W := mkw 0xdfdbf91cbb76c000 0xf7bfb7f23976ed80 0xfffffc1e3fffe07e 0x3ffffff83c7fffc0

def z458 : W := mkw 0x5fc0a9bbb7fa5b03 0x02bf8153776ff4b6 0xffe1fffffffffffb 0xffffc3ffffffffff

def z459 : W := mkw 0x5f6447ddc0000000 0x3ebec88fbb800000 0x5fc003ffc0000071 0xc0bf8007ff800000

def z460 : W := mkw 0x0a2e16e37eedbf97 0x08145c2dc6fddb7f 0xfa3e1fe1ffffffad 0xfff47c3fc3ffffff

def z461 : W := mkw 0xdffddfddc0012480 0x3fbffbbfbb800249 0xffffffffc047ffff 0xcbffffffff808fff

def z462 : W := mkw 0x554001bba6a81b03 0x02aa8003774d5036 0x05c003ffc3b81fd1 0xd40b8007ff87703f

def z463 : W := mkw 0x0a0e10e11c449214 0x08141c21c2388924 0xfa3e1de03c47e02c 0xabf47c3bc0788fc0

def z464 : W := mkw 0xdffddfddf2600000 0x3fbffbbfbbe4c000 0x7ffffffffff8007f 0xfcfffffffffff000

def z465 : W := mkw 0x00c0a80a819a4900 0x0001815015033492 0xe7e1fe1fc3fffffb 0x5fcfc3fc3f87ffff

def z466 : W := mkw 0x1e3f36e17f47b694 0x483c7e6dc2fe8f6d 0xfe3fffe1ffc7ffef 0xfbfc7fffc3ff8fff

def z467 : W := mkw 0x404001bb84881b03 0x0280800377091036 0x67c003ffc3f81ff1 0xdccf8007ff87f03f

def z468 : W := mkw 0x2080e80401124020 0x104101d008022480 0x0001e00000000002 0x000003c000000000

def z469 : W := mkw 0x5f4001bba6801801 0x02be8003774d0030 0x7fc003ffff801c71 0xf0ff8007ffff0038

def z470 : W := mkw 0x0a6e16ebdccdbf94 0x0814dc2dd7b99b7f 0xfffe1ffffffffffd 0xfffffc3fffffffff

def z471 : W := mkw 0x400001b104001203 0x0280000362080024 0x000001e000000000 0x80000003c0000000

def z472 : W := mkw 0x808898000010c000 0x8101113000002180 0x80001c000000e000 0x01000038000001c0

def z473 : W := mkw 0xffffffffef9f7dad 0x7fffffffffdf3efb 0xffffffffffffffff 0xffffffffffffffff

def z474 : W := mkw 0x8bc89c08d078e1a0 0x9117913811a0f1c3 0x83c01c01c078e3b0 0x4d0780380380f1c7

def z475 : W := mkw 0x34f3ee0eeb9f6da0 0x5069e7dc1dd73edb 0xfffffe1fffffffff 0x7ffffffc3fffffff

def z476 : W := mkw 0x75c0e91ea3ba4923 0x12eb81d23d477492 0x05c1e01e03b80052 0x140b83c03c077000

def z477 : W := mkw 0xfffddfdfc0892da0 0x3ffffbbfbf81125b 0x5fffffffc0001fff 0xc0bfffffff80003f

def z478 : W := mkw 0x341320222f871c0d 0x40682640445f0e38 0x7c3fe0003f871c4e 0x32f87fc0007f0e38

def z479 : W := mkw 0x0a0a30003b76c000 0xc01414600076ed80 0xfa3e1c003fffe02c 0x3ff47c38007fffc0

def z480 : W := mkw 0x9f3f16e17e65b694 0xc93e7e2dc2fccb6d 0xfa3e1fe1fc47ffad 0xebf47c3fc3f88fff

def z481 : W := mkw 0x00a0ce0440000000 0x1001419c08800000 0x0021fc000000000a 0x000043f800000000

def z482 : W := mkw 0x8bc898899078c302 0x831791311320f186 0x83c01c01c078e3b0 0x4d0780380380f1c7

def z483 : W := mkw 0x5400011222800801 0x00a8000224450010 0x0400001e03800040 0x100800003c070000

def z484 : W := mkw 0x81c0880880000000 0x3303811011000000 0x01c0000000000010 0x0003800000000000

def z485 : W := mkw 0x5400013026001001 0x00a80002604c0020 0x180001e03c000000 0xa0300003c0780000

def z486 : W := mkw 0x343762442b07040c 0x44686ec488560e08 0x7c3fe0003f87004e 0x32f87fc0007f0e00

def z487 : W := mkw 0xdfffdffdcc051404 0x3fbfffbffb980a28 0x7ffffffffc071c7f 0xe2fffffffff80e38

def z488 : W := mkw 0x5e1f11f13e44921d 0x4cbc3e23e27c8924 0x181e01e03c000004 0xa0303c03c0780000

def z489 : W := mkw 0x5540013ab6e81b03 0x02aa8002756dd036 0x25c0001e3ff81fd0 0x3c4b80003c7ff03f

def z490 : W := mkw 0x8bc89c89d040a290 0x3b17913913a08145 0x83c01c01c040e3b0 0x49078038038081c7

def z491 : W := mkw 0x9f9bb8000916c000 0xc13f377000122d80 0xdffffc000007e07e 0x03bffff800000fc0

def z492 : W := mkw 0x5f6407fbf6e93f97 0x0abec80ff7edd27f 0x7fc003fffff81ff1 0xfcff8007fffff03f

def z493 : W := mkw 0x8b08108100000000 0x2b16102102000000 0x0000000000000000 0x0000000000000000

def z494 : W := mkw 0xdfffdffffeedbf97 0x3fbfffbffffddb7f 0xffffffffffffffff 0xffffffffffffffff

def z495 : W := mkw 0x747767ffef871c0d 0x7ee8eecfffdf0e38 0x7c3fe3ffff871c4f 0xf2f87fc7ffff0e38

def z496 : W := mkw 0x5f6c17d9c0000000 0x0abed82fb3800000 0x5ffe1fffc000007d 0xc0bffc3fff800000

def z497 : W := mkw 0xff3f73f72f871c0d 0x6ffe7ee7ee5f0e38 0x7c3fe3fe3f871c4f 0xb2f87fc7fc7f0e38

def z498 : W := mkw 0x0000000010680302 0x000000000020d006 0x0000000000780380 0x0c0000000000f007

def z499 : W := mkw 0x2011600401020008 0x444022c008020400 0x0001e00000000002 0x000003c000000000

def z500 : W := mkw 0xffbffff77ff7fe9d 0xcdff7fffeeffeffd 0xffffffffffffffff 0xffffffffffffffff

def z501 : W := mkw 0x2a6e56efdccdbfb4 0x1854dcaddfb99b7f 0xfa3e1ffffc47ffad 0xebf47c3ffff88fff

def z502 : W := mkw 0x743763763ff7dc0d 0xc4e86ec6ec7fefb8 0xfc3fe3fe3ffffc4f 0xbff87fc7fc7ffff8

def z503 : W := mkw 0x20c0ec0ec19a69a0 0x104181d81d8334d3 0x87c1fc1fc3f8e3f2 0x5d0f83f83f87f1c7

def z504 : W := mkw 0xff9bf9163bf6c809 0xc5ff37f22c77ed90 0xfffffc1e3fffe07e 0x3ffffff83c7fffc0

def z505 : W := mkw 0x9f19100000000000 0x013e322000000000 0x181e000000000004 0x00303c0000000000

def z506 : W := mkw 0x0b6e16e9dc6db796 0x0a16dc2dd3b8db6f 0xfbfe1fe1fc7fffbd 0xeff7fc3fc3f8ffff

def z507 : W := mkw 0x740221322f871c0d 0x40e80442645f0e38 0x7c0003fe3f871c41 0xb2f80007fc7f0e38

def z508 : W := mkw 0x406407fbc4893f97 0x0a80c80ff789127f 0x000003ffc0001f81 0xc0000007ff80003f

def z509 : W := mkw 0x2000200223820809 0x4040004004470410 0x0000000003800000 0x1000000000070000

def z510 : W := mkw 0xffffffddc907040c 0x7fffffffbb920e08 0x5fffffffc007007f 0xc2bfffffff800e00

def z511 : W := mkw 0x002206205c45b694 0x0000440c40b88b6d 0xe2201e01fc47ffa9 0x6bc4403c03f88fff

def z512 : W := mkw 0x20a0ee06419b6da0 0x104141dc0c8336db 0xa021fc0003ffff8a 0x1f4043f80007ffff

def z513 : W := mkw 0x7feeffffffffffb7 0x1affddffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z514 : W := mkw 0x00c0c80c80000000 0x1001819019000000 0x05c1e01e00000052 0x000b83c03c000000

def z515 : W := mkw 0x9fbfbe407b77e494 0xc93f7f7c80f6efc9 0xfffffc003fffe07e 0x3ffffff8007fffc0

def z516 : W := mkw 0xd5f5cfddc0000000 0x3fabeb9fbb800000 0x05c1e3ffc0000053 0xc00b83c7ff800000

def z517 : W := mkw 0xdffffffdff77f694 0xffbffffffbfeefed 0xffffffffffffffff 0xffffffffffffffff

def z518 : W := mkw 0x40e4cfddc0000000 0x3e81c99fbb800000 0x47e1ffffc000007b 0xc08fc3ffff800000

def z519 : W := mkw 0x0020060040000000 0x0000400c00800000 0x42201e01c0000029 0x4084403c03800000

def z520 : W := mkw 0x141300002a040000 0x4028260000540800 0x181e00003c000004 0x20303c0000780000

def z521 : W := mkw 0x9fdbb80abbfec900 0xc13fb7701577fd92 0xfffffe1fffffffff 0x7ffffffc3fffffff

def z522 : W := mkw 0x00c08c08c0000000 0x1001811811800000 0x03c01c01c0000030 0x4007803803800000

def z523 : W := mkw 0x0013200009060000 0x4000264000120c00 0x003fe0000007000e 0x02007fc000000e00

def z524 : W := mkw 0x542603722e851c05 0x00a84c06e45d0a38 0x7c3e03fe3f871c4d 0xb2f87c07fc7f0e38

def z525 : W := mkw 0x8bee9ee9dc45b694 0x3b17dd3dd3b88b6d 0xfbfe1fe1fc47ffbd 0xebf7fc3fc3f88fff

def z526 : W := mkw 0x20c0e80e819a4920 0x104181d01d033492 0xe7e1fc1e03ffe07a 0x1fcfc3f83c07ffc0

def z527 : W := mkw 0x541701722e84180d 0x44a82e02e45d0830 0x7c1e03fe3f801c45 0xb0f83c07fc7f0038

def z528 : W := mkw 0x6000411600800809 0x04c000822c010010 0x0000001e00000000 0x000000003c000000

def z529 : W := mkw 0xf5f1ef1ec19b6da0 0x37ebe3de3d8336db 0xe7e1fe1fc3fffffb 0x5fcfc3fc3f87ffff

def z530 : W := mkw 0xfffbffbfffffffa3 0xd3fff7ff7fffffff 0xffffffffffffffff 0xffffffffffffffff

def z531 : W := mkw 0xdf5d11fbb6e81b03 0x2fbeba23f76dd036 0x7fde03fffff81ff5 0xfcffbc07fffff03f

def z532 : W := mkw 0x0a2c16e144013694 0x0814582dc288026d 0x5a3e1fe1c0001fad 0xc0b47c3fc380003f

def z533 : W := mkw 0x7435437604811c0d 0x04e86a86ec090238 0x5c3fe3fe00001c4f 0x80b87fc7fc000038

def z534 : W := mkw 0x0000040040002080 0x0000000800800041 0x82001c01c040e3a0 0x49040038038081c7

def z535 : W := mkw 0x9fbbbe007b77e480 0xc13f777c00f6efc9 0xfffffe01ffffffff 0x7ffffffc03ffffff

def z536 : W := mkw 0xdfffbffbffffff97 0xcbbfff7ff7ffffff 0xffffffffffffffff 0xffffffffffffffff

def z537 : W := mkw 0x0000200001124000 0x0000004000022480 0xa000000003ffe000 0x1f4000000007ffc0

def z538 : W := mkw 0x741721722f871c0d 0x44e82e42e45f0e38 0x381e01e03f871c04 0xb2703c03c07f0e38

def z539 : W := mkw 0x00400408c00821a0 0x1000800811801043 0x00000001c0000380 0x4000000003800007

def z540 : W := mkw 0x7f6443ffb6e91f0f 0x06fec887ff6dd23e 0x7fc003fffff81ff1 0xfcff8007fffff03f

def z541 : W := mkw 0x7551611ea3aa090b 0x46eaa2c23d475412 0x05c1e01e03b80052 0x140b83c03c077000

def z542 : W := mkw 0x0020060040012480 0x0000400c00800249 0x80201c000007e008 0x0300403800000fc0

def z543 : W := mkw 0x9fdbbc08fb7ee1a0 0xd13fb77811f6fdc3 0xfffffc01ffffe3fe 0x7ffffff803ffffc7

def z544 : W := mkw 0x0a0814a15440b290 0x0814102942a88165 0xfa001fe1fc40ffa1 0xe9f4003fc3f881ff

def z545 : W := mkw 0x0a2c16c15040a290 0x0814582d82a08145 0xda3e1fe1c040e3ad 0xc9b47c3fc38081c7

def z546 : W := mkw 0x9591a80023324000 0xc12b235000466480 0xe7e1fc0003ffe07a 0x1fcfc3f80007ffc0

def z547 : W := mkw 0x5f6447fff6e81b03 0x3ebec88fffedd036 0x7fc003fffff81ff1 0xfcff8007fffff03f

def z548 : W := mkw 0x1411200023020000 0x4028224000460400 0x0401e00003800042 0x100803c000070000

def z549 : W := mkw 0x7435635601830c00 0x04e86ac6ac030618 0x7c3fe3fe03871c4f 0x92f87fc7fc070e38

def z550 : W := mkw 0x8bfddecdc0000000 0x3f17fbbd9b800000 0x03fffc01c000003e 0x4007fff803800000

def z551 : W := mkw 0x000814004000a090 0x0800102800800141 0x80001c000000e000 0x01000038000001c0

def z552 : W := mkw 0x9591880000000000 0x012b231000000000 0x05c1e00000000052 0x000b83c000000000

def z553 : W := mkw 0x0a2816815041a690 0x0814502d02a0834d 0xe2201e01c047ffa9 0x4bc4403c03808fff

def z554 : W := mkw 0x000220000916c000 0xc000044000122d80 0x800000000007e000 0x0300000000000fc0

def z555 : W := mkw 0x5f4001bbb6e81b03 0x02be8003776dd036 0x1dc001fe3fb80050 0xb43b8003fc7f7000

def z556 : W := mkw 0xd5f1cf1cc0000000 0x37abe39e39800000 0x47e1fe1fc000007b 0x408fc3fc3f800000

def z557 : W := mkw 0xa0bffe444907040c 0x7d417ffc88920e08 0x003ffc000007000e 0x02007ff800000e00

def z558 : W := mkw 0xd511011000000000 0x27aa220220000000 0x0000000000000000 0x0000000000000000

def z559 : W := mkw 0xf4bfff766f871c0d 0x7de97ffeecdf0e38 0x7c3ffffe3f871c4f 0xb2f87ffffc7f0e38

def z560 : W := mkw 0x9f91a80033724000 0xc13f23500066e480 0x7fc1e0003ff80072 0x3cff83c0007ff000

def z561 : W := mkw 0x0040000880000000 0x0000800011000000 0x47c0021fc0000071 0x408f80043f800000

def z562 : W := mkw 0x5f4001bbb6e81b03 0x02be8003776dd036 0x180003fffc001f81 0xe0300007fff8003f

def z563 : W := mkw 0x002406e144013694 0x0800480dc288026d 0xe2201fe1c047ffa9 0xcbc4403fc3808fff

def z564 : W := mkw 0x2a2e36e35ddfffb4 0x08545c6dc6bbbfff 0xfa3e1fe1ffffffad 0xfff47c3fc3ffffff

def z565 : W := mkw 0x8bc89c89d070c000 0xbb17913913a0e180 0x83c01c01c078e030 0x4d0780380380f1c0

def z566 : W := mkw 0xffffffffffef1f0f 0x7fffffffffffde3e 0x7fffffffffff1fff 0xfefffffffffffe3f

def z567 : W := mkw 0xbfbbfa063bf7cc00 0xc17f77f40c77ef98 0xfffffe1e3ffffc7f 0x3ffffffc3c7ffff8

def z568 : W := mkw 0xbfbffa443b77c40c 0xc57f7ff48876ef88 0xfffffc003fffe07e 0x3ffffff8007fffc0

def z569 : W := mkw 0xdf9d99d100000000 0x2fbf3b33a2000000 0x5ffffde00000007e 0x80bffffbc0000000

def z570 : W := mkw 0xd5d1c91ea2a80903 0x37aba3923d455012 0x05c1e01e03b80052 0x140b83c03c077000

def z571 : W := mkw 0x002602601c45b694 0x00004c04c0388b6d 0xf83e03e03c47ff8d 0xabf07c07c0788fff

def z572 : W := mkw 0x7fc0e9bfb7fa5b23 0x12ff81d37f6ff4b6 0x7fc1e3fffff81ff3 0xfcff83c7fffff03f

def z573 : W := mkw 0xa0bbfe044917e4a0 0xd14177fc08922fc9 0x803ffc000007e00e 0x03007ff800000fc0

def z574 : W := mkw 0xbfdbf80ebbfec920 0xd17fb7f01d77fd92 0xfffffc1e3fffe07e 0x3ffffff83c7fffc0

def z575 : W := mkw 0xdf3d17d140000000 0x2fbe7a2fa2800000 0x5a3e1fe1c000002d 0xc0b47c3fc3800000

def z576 : W := mkw 0x5e3d57d540000000 0x0cbc7aafaa800000 0x5e3fffffc000006f 0xc0bc7fffff800000

def z577 : W := mkw 0x002e16e14c05b694 0x08005c2dc2980b6d 0x803e1fe1c007ff8d 0xc3007c3fc3800fff

def z578 : W := mkw 0xdf1f11f11c449214 0x2fbe3e23e2388924 0x181e01e03c000004 0xa0303c03c0780000

def z579 : W := mkw 0x5e3f17f17e45b69d 0x4cbc7e2fe2fc8b6d 0xfa3e1fe1fc47ffad 0xebf47c3fc3f88fff

def z580 : W := mkw 0x7577637eafaf1d0f 0x46eaeec6fd5f5e3a 0x7dffe3fe3fbf1c5f 0xb6fbffc7fc7f7e38

def z581 : W := mkw 0xdffddffdd4401200 0x3fbffbbffba88024 0x7ffffffffc401fff 0xe8fffffffff8803f

def z582 : W := mkw 0xbfbbfe047b77e4a0 0xd17f77fc08f6efc9 0xfffffc003fffe07e 0x3ffffff8007fffc0

def z583 : W := mkw 0x0a2406e154413694 0x0814480dc2a8826d 0x7a0003e1fc401fa1 0xe8f40007c3f8803f

def z584 : W := mkw 0x1f0000a136601200 0x003e0001426cc024 0x7fc003e1fff81ff1 0xfcff8007c3fff03f

def z585 : W := mkw 0x4000013204801801 0x0080000264090030 0x000003fe00001c01 0x80000007fc000038

def z586 : W := mkw 0x000000001070c000 0x800000000020e180 0x800000000078e000 0x0d0000000000f1c0

def z587 : W := mkw 0x743763742f07140d 0x44e86ec6e85e0e28 0x183fe1e03c07000e 0xa2307fc3c0780e00

def z588 : W := mkw 0x0080880000000000 0x0001011000000000 0x47e1fc000000007a 0x008fc3f800000000

def z589 : W := mkw 0x0024064040012494 0x0800480c80800249 0x0000000000000000 0x0000000000000000

def z590 : W := mkw 0x9f9bb8203f77f694 0xc13f3770407eefed 0xfffffc003ffffffe 0x3ffffff8007fffff

def z591 : W := mkw 0x0040000a80880900 0x0000800015011012 0x0000021fc0001f81 0x400000043f80003f

def z592 : W := mkw 0xfffdffdfc1830c00 0x3ffffbffbf830618 0x7fffffffc3871c7f 0xd2ffffffff870e38

def z593 : W := mkw 0x0040000a80880900 0x0000800015011012 0x05c0001e03b80050 0x140b80003c077000

def z594 : W := mkw 0x1f00000032600000 0x003e00000064c000 0x180000003c000000 0x2030000000780000

def z595 : W := mkw 0x0a2e16e15c45b694 0x08145c2dc2b88b6d 0x181e03e1fc001f85 0xe0303c07c3f8003f

def z596 : W := mkw 0x949bb8002b16c000 0xc129377000562d80 0xfc3ffc003f87e04e 0x33f87ff8007f0fc0

def z597 : W := mkw 0x200220000907040c 0x4040044000120e08 0x0000000000070000 0x0200000000000e00

def z598 : W := mkw 0x0b481489d068a392 0x0a16902913a0d147 0x83c01c01c078e3b0 0x4d0780380380f1c7

def z599 : W := mkw 0xb5d1e80ea3ba4920 0xd16ba3d01d477492 0x05c1e01e03b80052 0x140b83c03c077000

def z600 : W := mkw 0x000200201c449214 0x0000040040388924 0x000000003c000000 0x2000000000780000

def z601 : W := mkw 0x5f40019b80880900 0x02be800337011012 0x7fc003ffc3f81ff1 0xdcff8007ff87f03f

def z602 : W := mkw 0x20c0e80e819a4920 0x104181d01d033492 0x67c1e21fc3f81ff3 0x5ccf83c43f87f03f

def z603 : W := mkw 0x0bc08c89d07863a2 0x1217811913a0f0c7 0x83c01c01c078e3b0 0x4d0780380380f1c7

def z604 : W := mkw 0x0a2e36e17f77f694 0xc8145c6dc2feefed 0xfa3e1fe1ffffffad 0xfff47c3fc3ffffff

def z605 : W := mkw 0x000000a104001200 0x0000000142080024 0x000003e1c0001f81 0xc0000007c380003f

def z606 : W := mkw 0x0a0200a11c45b694 0x0014040142388b6d 0xfa0003e1fc47ffa1 0xebf40007c3f88fff

def z607 : W := mkw 0x9511000022200000 0xc12a220000444000 0x0000000000000000 0x0000000000000000

def z608 : W := mkw 0x00a0ae0041136480 0x0001415c008226c9 0xe7e1fe01c3fffffb 0x5fcfc3fc0387ffff

def z609 : W := mkw 0x606047bfc4893fa3 0x12c0c08f7f89127f 0x000003ffc0001f81 0xc0000007ff80003f

def z610 : W := mkw 0x0aaebee15d57f694 0x08155d7dc2baafed 0xffffffe1ffffffff 0xffffffffc3ffffff

def z611 : W := mkw 0x000200003a648000 0xc00004000074c900 0x000000003c000000 0x2000000000780000

def z612 : W := mkw 0x202262262f871c0d 0x404044c44c5f0e38 0x6421e21e3f871c4b 0x32c843c43c7f0e38

def z613 : W := mkw 0x0024026004011404 0x00004804c0080228 0x000003e000001c01 0x80000007c0000038

def z614 : W := mkw 0x9fbfbec17b76c000 0xc93f7f7d82f6ed80 0xffffffe1ffffe07f 0xffffffffc3ffffc0

def z615 : W := mkw 0x00c08c0ac09869a0 0x10018118158130d3 0xe7c01e1fc3f8fff1 0x5dcf803c3f87f1ff

def z616 : W := mkw 0x8099980000000000 0x0101333000000000 0x003ffc000000000e 0x00007ff800000000

def z617 : W := mkw 0x000200000805a494 0x0000040000100b49 0x800000000007e000 0x0300000000000fc0

def z618 : W := mkw 0xdffddffdc4013694 0x3fbffbbffb88026d 0x5fffffffc0001fff 0xc0bfffffff80003f

def z619 : W := mkw 0xfffdffdfc19a4920 0x3ffffbffbf833492 0x5fffffffc3b8007f 0xd4bfffffff877000

def z620 : W := mkw 0x20202602419b6da0 0x0040404c048336db 0xe2201e01c3ffffa9 0x5fc4403c0387ffff

def z621 : W := mkw 0x002606e15c45b694 0x08004c0dc2b88b6d 0xa00003e1fc47ff81 0xeb400007c3f88fff

def z622 : W := mkw 0x8b8a98001874c000 0x811715300030e980 0xfbfe1c003c7fe03c 0x2ff7fc380078ffc0

def z623 : W := mkw 0x8b9bb8001976c000 0xc11737700032ed80 0x83fffc00007fe03e 0x0f07fff80000ffc0

def z624 : W := mkw 0x20e2ee0efbffeda0 0xd041c5dc1df7ffdb 0xe7e1fe1ffffffffb 0x7fcfc3fc3fffffff

def z625 : W := mkw 0x74b7eb762f975c0d 0x44e96fd6ec5f2eb8 0xfffffffe3ffffc7f 0xbffffffffc7ffff8

def z626 : W := mkw 0x9ff9de0cc0000000 0x113ff3bc19800000 0x5ffffe1fc000007f 0x40bffffc3f800000

def z627 : W := mkw 0x0060460cc0000000 0x1000c08c19800000 0x0000021fc0000001 0x400000043f800000

def z628 : W := mkw 0x7f5161bfb7ea1b0b 0x46fea2c37f6fd436 0x7fc1e3fffff81ff3 0xfcff83c7fffff03f

def z629 : W := mkw 0x5540013aa6a81903 0x02aa8002754d5032 0x7dc003fe3fb81c51 0xb4fb8007fc7f7038

def z630 : W := mkw 0xdfffdfddfa648000 0xffbfffbfbbf4c900 0x5ffffffffc00007f 0xe0bffffffff80000

def z631 : W := mkw 0x20a0ee0641936ca0 0x104141dc0c8326d9 0xe421fe1e0387fc4b 0x13c843fc3c070ff8

def z632 : W := mkw 0x0a08108110408210 0x0814102102208104 0x0000000000000000 0x0000000000000000

def z633 : W := mkw 0x0024464440000000 0x3c00488c88800000 0x0000000000000000 0x0000000000000000

def z634 : W := mkw 0xdffddffdf6601203 0x3fbffbbffbecc024 0x5ffffffffc00007f 0xe0bffffffff80000

def z635 : W := mkw 0x7435637627831c0d 0x44e86ac6ec4f0638 0x0401e3fe03801c43 0x900803c7fc070038

def z636 : W := mkw 0x8b889c815070e290 0x8917113902a0e1c5 0x83c01c01c078e3b0 0x4d0780380380f1c7

def z637 : W := mkw 0xf5f7eb7eaf871c0d 0x77ebefd6fd5f0e38 0x7dffe3fe3f871c5f 0xb2fbffc7fc7f0e38

def z638 : W := mkw 0x9f1b30003b668000 0xc13e36600076cd00 0x7c3fe0003f87004e 0x32f87fc0007f0e00

def z639 : W := mkw 0x343362062b870c00 0x406866c40c570e18 0x7c3fe21e3f871c4f 0x32f87fc43c7f0e38

def z640 : W := mkw 0x8b88980000000000 0x0117113000000000 0x03c01c0000000030 0x0007803800000000

def z641 : W := mkw 0x2020660641832c80 0x004040cc0c830659 0xe621fe1fc3c7ffeb 0x5bcc43fc3f878fff

def z642 : W := mkw 0xd5fddf5cc0000000 0x3fabfbbeb9800000 0x05fffc1e0000005e 0x000bfff83c000000

def z643 : W := mkw 0x000220203f77f694 0xc0000440407eefed 0xa00000003fffff80 0x3f400000007fffff

def z644 : W := mkw 0x7e3f77f76f871c0d 0x4cfc7eefeedf0e38 0x7e3fffffff871c6f 0xf2fc7fffffff0e38

def z645 : W := mkw 0x5fe0cfbff6e81b03 0x12bfc19f7fedd036 0x7fe1fffffff81ffb 0xfcffc3fffffff03f

def z646 : W := mkw 0xa0fdfe4ec19b6da0 0x3d41fbfc9d8336db 0xe7fffe1fc3ffffff 0x5fcffffc3f87ffff

def z647 : W := mkw 0xfffdffdfe3820809 0x7ffffbffbfc70410 0x5fffffffc380007f 0xd0bfffffff870000

def z648 : W := mkw 0x8abddec540000000 0x3d157bbd8a800000 0x5a3fffe1c000002f 0xc0b47fffc3800000

def z649 : W := mkw 0x2be0ee8fd1fb6fa2 0x1257c1dd1fa3f6df 0xe7e1fe1fc3fffffb 0x5fcfc3fc3f87ffff

def z650 : W := mkw 0x7424437626811c0d 0x04e84886ec4d0238 0x7c0003fe3f801c41 0xb0f80007fc7f0038

def z651 : W := mkw 0x5f2e17f17e65b697 0x0abe5c2fe2fccb6d 0xfa3e1fe1fc47ffad 0xebf47c3fc3f88fff

def z652 : W := mkw 0xdfd9dd9dc0000000 0x3fbfb3bb3b800000 0x07c1fc1fc0000072 0x400f83f83f800000

def z653 : W := mkw 0x5f0001b336e81b03 0x02be0003666dd036 0x380001e03ff81f80 0xbc700003c07ff03f

def z654 : W := mkw 0x606443ff84891f0f 0x06c0c887ff09123e 0x000003ffc0001f81 0xc0000007ff80003f

def z655 : W := mkw 0x2000002204811c0d 0x0040000044090238 0x0000000000001c00 0x0000000000000038

def z656 : W := mkw 0x9f9fb8e13f76d214 0xc93f3f71c27eeda4 0xfffffde03fffe07e 0xbffffffbc07fffc0

def z657 : W := mkw 0x1f0a10003a648000 0x003e14200074c900 0xfffe1c003fffe07c 0x3ffffc38007fffc0

def z658 : W := mkw 0x20002002019a4920 0x0040004004033492 0x0000000003b80000 0x1400000000077000

def z659 : W := mkw 0xcbecdfddc0000000 0x3f97d9bfbb800000 0x03c01fffc0000031 0xc007803fff800000

def z660 : W := mkw 0x3fe0ee0ef3fb6da0 0x107fc1dc1de7f6db 0xffe1fe1ffffffffb 0x7fffc3fc3fffffff

def z661 : W := mkw 0x7f3763763fe71c0d 0x44fe6ec6ec7fce38 0x7fffe3fe3fff1c7f 0xbeffffc7fc7ffe38

def z662 : W := mkw 0x2a2e76e75dc7be94 0x08545cedcebb8f7d 0xfe3fffffffc7ffef 0xfbfc7fffffff8fff

def z663 : W := mkw 0xdf9fb9703f76d00d 0xc5bf3f72e07eeda0 0xfffffde03fffe07e 0xbffffffbc07fffc0

def z664 : W := mkw 0xdf9bb9323ff6d801 0xc1bf3772647fedb0 0xfffffffe3ffffc7f 0xbffffffffc7ffff8

def z665 : W := mkw 0x8bae9ee15c75f694 0x89175d3dc2b8ebed 0xfbfe1fe1fc7fffbd 0xeff7fc3fc3f8ffff

def z666 : W := mkw 0x75e0ef1ee3bb6da3 0x12ebc1de3dc776db 0xe7e1fe1fc3fffffb 0x5fcfc3fc3f87ffff

def z667 : W := mkw 0x20e6ee6ecd9f7da4 0x1041cddcdd9b3efb 0xffffffffffffffff 0xffffffffffffffff

def z668 : W := mkw 0xdfffffddc916c000 0xffbfffffbb922d80 0xdfffffffc007e07f 0xc3bfffffff800fc0

def z669 : W := mkw 0xdf1d11f136601203 0x2fbe3a23e26cc024 0x181e01e03c000004 0xa0303c03c0780000

def z670 : W := mkw 0x9f99980032600000 0x013f33300064c000 0x7ffffc003ff8007e 0x3cfffff8007ff000

def z671 : W := mkw 0x9f9bb8a13f76d200 0xc13f3771427eeda4 0xffffffe1ffffffff 0xffffffffc3ffffff

def z672 : W := mkw 0x0a2a16005845a480 0x0014542c00b08b49 0xfa3e1e01fc47ffad 0x6bf47c3c03f88fff

def z673 : W := mkw 0x7477637eaf8f1d0d 0x44e8eec6fd5f1e3a 0x7fffe3ffffff1fff 0xfeffffc7fffffe3f

def z674 : W := mkw 0xdf1f11703e64900d 0xc5be3e22e07cc920 0x181e01e03c000004 0xa0303c03c0780000

def z675 : W := mkw 0x2060660ec18b2da0 0x1040c0cc1d83165b 0x6421e21fc3871fcb 0x52c843c43f870e3f

def z676 : W := mkw 0x00e0ee0cc1124000 0x1001c1dc19822480 0xe7e1fe1fc3ffe07b 0x5fcfc3fc3f87ffc0

def z677 : W := mkw 0x606447ffc4811c0d 0x3ec0c88fff890238 0x000003ffc0001c01 0xc0000007ff800038

def z678 : W := mkw 0x20e0ee0cc11b65a0 0x1041c1dc198236cb 0x83e1fc01c07fe3ba 0x4f07c3f80380ffc7

def z679 : W := mkw 0x7e3763f73fc71e0d 0x44fc6ec7ee7f8e3c 0x7e3fe3ffffc71fef 0xfafc7fc7ffff8e3f

def z680 : W := mkw 0x20e0ee0ec1830c00 0x1041c1dc1d830618 0x67e1fe1fc3871c7b 0x52cfc3fc3f870e38

def z681 : W := mkw 0x0000002226801801 0x00000000444d0030 0x200000003f801c00 0x30400000007f0038

def z682 : W := mkw 0x5f400199b2600000 0x02be80033364c000 0x7fc003fffff80071 0xfcff8007fffff000

def z683 : W := mkw 0x0080a80001124000 0x0001015000022480 0x05c1e00003b80052 0x140b83c000077000

def z684 : W := mkw 0x2000600601820800 0x004000c00c030410 0x0401e01e03800042 0x100803c03c070000

def z685 : W := mkw 0x200220023bffeda0 0xc04004400477ffdb 0xa00000003fffff80 0x3f400000007fffff

def z686 : W := mkw 0x0a0a10201c45b694 0x0014142040388b6d 0xfa3e1c003c47ffac 0x2bf47c3800788fff

def z687 : W := mkw 0x5411011022000009 0x44a8220220440000 0x0000000000000000 0x0000000000000000

def z688 : W := mkw 0x9fbdde4440000000 0x3d3f7bbc88800000 0x5ffffc000000007e 0x00bffff800000000

def z689 : W := mkw 0x0a2006a154413680 0x0014400d42a8826d 0xfa201fe1fc47ffa9 0xebf4403fc3f88fff

def z690 : W := mkw 0x002e16404805a494 0x08005c2c80900b49 0xe23e1e01c047ffad 0x4bc47c3c03808fff

def z691 : W := mkw 0xf5d1e91e819a4920 0x37eba3d23d033492 0x05c1e01e03b80052 0x140b83c03c077000

def z692 : W := mkw 0x002e16604c05b494 0x08005c2cc0980b69 0xf83e1fe03c07fc0d 0xa3f07c3fc0780ff8

def z693 : W := mkw 0x9f99b8003372c000 0xc13f33700066e580 0x87c1fc0003f8e072 0x1d0f83f80007f1c0

def z694 : W := mkw 0x9f8898003270c000 0x813f11300064e180 0xffc01c003ff8e070 0x3dff8038007ff1c0

def z695 : W := mkw 0x002e16605c45b694 0x08005c2cc0b88b6d 0xa03e1c003c47ff8c 0x2b407c3800788fff

def z696 : W := mkw 0x20e0ee2ef7fb7fa3 0x1041c1dc5deff6ff 0xe7e1fe1ffffffffb 0x7fcfc3fc3fffffff

def z697 : W := mkw 0xdfc899bbb6f8db03 0x83bf9133776df1b6 0xffc01ffffff8fff1 0xfdff803ffffff1ff

def z698 : W := mkw 0x20eefe4ec99fedb4 0x1841ddfc9d933fdb 0xe7fffe1fc3ffffff 0x5fcffffc3f87ffff

def z699 : W := mkw 0x0aee9ee9dc5df7b4 0x1815dd3dd3b8bbef 0xfbfe1fe1fc7fffbd 0xeff7fc3fc3f8ffff

def z700 : W := mkw 0xabe8fe0ed1fbeda0 0x9157d1fc1da3f7db 0xe7e1fe1fc3fffffb 0x5fcfc3fc3f87ffff

def z701 : W := mkw 0x5f4001bb84881b03 0x02be800377091036 0x5fc003ffc0001ff1 0xc0bf8007ff80003f

def z702 : W := mkw 0x602663762f871c0d 0x44c04cc6ec5f0e38 0x200003fe3f871c01 0xb2400007fc7f0e38

def z703 : W := mkw 0x80bfde444805a494 0x3d017fbc88900b49 0x803ffc000007e00e 0x03007ff800000fc0

def z704 : W := mkw 0x0000200001020000 0x0000004000020400 0x6421e0000387004a 0x12c843c000070e00

def z705 : W := mkw 0xdfffdffdee04100d 0x7fbfffbffbdc0820 0x5ffffffffc00007f 0xe0bffffffff80000

def z706 : W := mkw 0xdffffffffffedb03 0xffbffffffffffdb6 0xffffffffffffffff 0xffffffffffffffff

def z707 : W := mkw 0xd535435400000000 0x27aa6a86a8000000 0x5c3fe3fe0000004f 0x80b87fc7fc000000

def z708 : W := mkw 0x200220223ff7fe9d 0xc0400440447feffd 0xa00000003fffff80 0x3f400000007fffff

def z709 : W := mkw 0x5f40013ab6e81901 0x00be8002756dd032 0x7fc003fffff81ff1 0xfcff8007fffff03f

def z710 : W := mkw 0xc0dbb9bb8d9edb03 0xc381b773771b3db6 0x803fffffc007ff8f 0xc3007fffff800fff

def z711 : W := mkw 0x2acef8ef9ddedb34 0x18559df1df3bbdb6 0x1ddfe1fe3fb80056 0xb43bbfc3fc7f7000

def z712 : W := mkw 0xbf7b560efaedada0 0xd17ef6ac1df5db5b 0x181e021ffc001f85 0x60303c043ff8003f

def z713 : W := mkw 0xd5d3c93c9c45b694 0x37aba79279388b6d 0xa5c1e01e3c47ffd2 0x2b4b83c03c788fff

def z714 : W := mkw 0x000220222f861801 0x40000440445f0c30 0x200000003f871c00 0x32400000007f0e38

def z715 : W := mkw 0x5440013ab6e81b03 0x00a88002756dd036 0x7fc003fffff81ff1 0xfcff8007fffff03f

def z716 : W := mkw 0x0b2e16e15c65b694 0x08165c2dc2b8cb6d 0xfbfe1fe1fc7fffbd 0xeff7fc3fc3f8ffff

def z717 : W := mkw 0x741361362f861809 0x44e826c26c5f0c30 0x7c3fe3fe3f871c4f 0xb2f87fc7fc7f0e38

def z718 : W := mkw 0x8b9bb8003b76c000 0xc11737700076ed80 0xa3fffc003fffe03e 0x3f47fff8007fffc0

def z719 : W := mkw 0x200220223fc79c0d 0x40400440447f8f38 0xa00000003fc7fc00 0x3b400000007f8ff8

def z720 : W := mkw 0x743743762e851c0d 0x44e86e86ec5d0a38 0x5c3fe3fe3c001c4f 0xa0b87fc7fc780038

def z721 : W := mkw 0x00e0ee0ec19a4900 0x1001c1dc1d833492 0xe7e1fe1fc3fffffb 0x5fcfc3fc3f87ffff

def z722 : W := mkw 0x200220220d871c04 0x00400440441b0e38 0x200000003f871c00 0x32400000007f0e38

def z723 : W := mkw 0x200220222f873e9d 0x40400440445f0e7d 0x200000003f871f80 0x32400000007f0e3f

def z724 : W := mkw 0x743763762f8f1d0d 0x44e86ec6ec5f1e3a 0x7c3fe3fe3fff1fcf 0xbef87fc7fc7ffe3f

def z725 : W := mkw 0x606447ffc4893fa3 0x3ec0c88fff89127f 0x000003ffc0001f81 0xc0000007ff80003f

def z726 : W := mkw 0x543743762e851c05 0x04a86e86ec5d0a38 0x7c3fe3fe3f871c4f 0xb2f87fc7fc7f0e38

def z727 : W := mkw 0xd5b5cb5400000000 0x05ab6b96a8000000 0x5dffe3fe0000005f 0x80bbffc7fc000000

def z728 : W := mkw 0x3f0220223fe71c0d 0x407e0440447fce38 0x7fc000003fff1c70 0x3eff8000007ffe38

def z729 : W := mkw 0x406667ddfb76c000 0xfe80cccfbbf6ed80 0xa00003ffffffe001 0xff400007ffffffc0

def z730 : W := mkw 0xa0bffe444917e49c 0xcd417ffc88922fc9 0x803ffc000007e00e 0x03007ff800000fc0

def z731 : W := mkw 0x7fa0efb5777376a3 0x12ff41df6aeee6ed 0x9821fde03c07e00a 0xa33043fbc0780fc0

def z732 : W := mkw 0xf5d1e91ea3ba490b 0xc7eba3d23d477492 0x05c1e01e03b80052 0x140b83c03c077000

def z733 : W := mkw 0x606447ffc4893faf 0x16c0c88fff89127f 0x000003ffc0001f81 0xc0000007ff80003f

def z734 : W := mkw 0x2a2e56e55c45b6b4 0x18545cadcab88b6d 0xfa3e1fe1fc47ffad 0xebf47c3fc3f88fff

def z735 : W := mkw 0xabcabcabef871c0d 0x7b57957957df0e38 0x23c01c01ff871c30 0x7247803803ff0e38

def z736 : W := mkw 0x541741742e04100d 0x44a82e82e85c0820 0x1c1fe1fe3c000046 0xa0383fc3fc780000

def z737 : W := mkw 0x0a2e56e55c45b694 0x08145cadcab88b6d 0xfe3ffffffc47ffef 0xebfc7ffffff88fff

def z738 : W := mkw 0x8bc89c89d0600000 0x3b17913913a0c000 0x03c01c01c0780030 0x4c0780380380f000

def z739 : W := mkw 0x0a8ab8003b76c000 0xc01515700076ed80 0xfffffc003fffe07e 0x3ffffff8007fffc0

def z740 : W := mkw 0x8b8ab8001976c000 0x811715700032ed80 0xfffffc003fffe07e 0x3ffffff8007fffc0

def z741 : W := mkw 0xd4fddfddc0000000 0x3fa9fbbfbb800000 0x5c3fffffc000004f 0xc0b87fffff800000

def z742 : W := mkw 0xdffddfddd078c302 0xbfbffbbfbba0f186 0xdfffffffc078e3ff 0xcdbfffffff80f1c7

def z743 : W := mkw 0x2064466ec4893da4 0x1040c88cdd89127b 0x000003ffc0001f81 0xc0000007ff80003f

def z744 : W := mkw 0x9f9bb8813b76c200 0xc13f37710276ed84 0xfffffc01ffffe3fe 0x7ffffff803ffffc7

def z745 : W := mkw 0xdf9bb9913b76c000 0xc3bf37732276ed80 0xfffffde03fffe07e 0xbffffffbc07fffc0

def z746 : W := mkw 0x543743542a040000 0x44a86e86a8540800 0x5c3fe3fe3c00004f 0xa0b87fc7fc780000

def z747 : W := mkw 0x2a0a34a37fc7be9d 0x4854146946ff8f7d 0xa2001c01ffc7ffa0 0x7b44003803ff8fff

def z748 : W := mkw 0x556e175aeaadad97 0x0aaadc2eb5d55b5b 0x85fe1c1e03bfe05c 0x170bfc383c077fc0

def z749 : W := mkw 0x743767766f9f7dad 0x44e86eceecdf3efb 0xfe3fffffffffffef 0xfffc7fffffffffff

def z750 : W := mkw 0x8b2e16e15c45b694 0x2b165c2dc2b88b6d 0xfa3e1fe1fc47ffad 0xebf47c3fc3f88fff

def z751 : W := mkw 0xc0fddfddc0000000 0x3f81fbbfbb800000 0x47ffffffc000007f 0xc08fffffff800000

def z752 : W := mkw 0xdffddbdd80000000 0x3fbffbb7bb000000 0x5dffe3fe0000005f 0x80bbffc7fc000000

def z753 : W := mkw 0x200220222f86180d 0x40400440445f0c30 0x000000003f800000 0x30000000007f0000

def z754 : W := mkw 0x200220223fc79e1d 0x40400440447f8f3c 0x200000003f871c00 0x32400000007f0e38

def z755 : W := mkw 0x002e16e14c05b694 0x08005c2dc2980b6d 0xf83e1fe1fc07ff8d 0xe3f07c3fc3f80fff

def z756 : W := mkw 0x5411013226801801 0x00a82202644d0030 0x7c3fe3fe3f801c4f 0xb0f87fc7fc7f0038

def z757 : W := mkw 0x5f35435400000000 0x04be6a86a8000000 0x5fffe3fe0000007f 0x80bfffc7fc000000

def z758 : W := mkw 0x8bc89c89d068a392 0x3b17913913a0d147 0x83c01c01c078e3b0 0x4d0780380380f1c7

def z759 : W := mkw 0xab8ab8223ff7dc0d 0xc1571570447fefb8 0xa3c01c003ffffc30 0x3f478038007ffff8

def z760 : W := mkw 0x959bb8003b76c000 0xc12b37700076ed80 0xa5fffc003fffe05e 0x3f4bfff8007fffc0

def z761 : W := mkw 0x547543dd80000000 0x06a8ea87bb000000 0x5c3fe3ffc000004f 0xc0b87fc7ff800000

def z762 : W := mkw 0x200220223fe71c0d 0x40400440447fce38 0x200000003fff1c00 0x3e400000007ffe38

def z763 : W := mkw 0x8becdecdc0000000 0x3b17d9bd9b800000 0x5fffffffc000007f 0xc0bfffffff800000

def z764 : W := mkw 0xdfd99d99c0000000 0x3bbfb33b33800000 0x5fffffffc000007f 0xc0bfffffff800000

def z765 : W := mkw 0xdfd999999078c302 0x83bfb3333320f186 0xdfffffffc078e3ff 0xcdbfffffff80f1c7

def z766 : W := mkw 0xdf7d53dd80000000 0x2fbefaa7bb000000 0x5fffe3ffc000007f 0xc0bfffc7ff800000

def z767 : W := mkw 0xdf4811bbb6e81b03 0x2bbe9023776dd036 0x7fc003fffff81ff1 0xfcff8007fffff03f

def z768 : W := mkw 0x543743742e05140d 0x44a86e86e85c0a28 0x7c3fe3fe3c071c4f 0xa2f87fc7fc780e38

def z769 : W := mkw 0x7e19759773c2aa99 0x4cfc32eb2ee78555 0x8601fc1fc3c0e3e2 0x590c03f83f8781c7

def z770 : W := mkw 0x002e16604c05b494 0x08005c2cc0980b69 0xfa3e1fe1fc47ffad 0xebf47c3fc3f88fff

def z771 : W := mkw 0x0a2e16e14c053484 0x08145c2dc2980a69 0xfa3e1fe1fc47ffad 0xebf47c3fc3f88fff

def z772 : W := mkw 0x343762662f871c04 0x40686ec4cc5f0e38 0x7c3fe3fe3f871c4f 0xb2f87fc7fc7f0e38

def z773 : W := mkw 0x80bffe444917e494 0xfd017ffc88922fc9 0x803ffc000007e00e 0x03007ff800000fc0

def z774 : W := mkw 0xdffddfddc0012480 0x3fbffbbfbb800249 0x5fffffffc0001fff 0xc0bfffffff80003f

def z775 : W := mkw 0x9f9bb8001956c000 0x013f37700032ad80 0xfffffc003fffe07e 0x3ffffff8007fffc0

def z776 : W := mkw 0xdffddfddc01965a0 0x3fbffbbfbb8032cb 0xffffffffc07fffff 0xcfffffffff80ffff

def z777 : W := mkw 0x95b5aee167337694 0xc92b6b5dc2ce66ed 0x05c1e3e1c3b81fd3 0xd40b83c7c387703f

def z778 : W := mkw 0x75d1e91ea3ba492b 0x56eba3d23d477492 0x05c1e01e03b80052 0x140b83c03c077000

def z779 : W := mkw 0x0a0e10e11c449214 0x08141c21c2388924 0xfa3e1fe1fc47ffad 0xebf47c3fc3f88fff

def z780 : W := mkw 0x742663762f871c05 0x00e84cc6ec5f0e38 0x7c3fe3fe3f871c4f 0xb2f87fc7fc7f0e38

def z781 : W := mkw 0x543543d500000000 0x2ea86a87aa000000 0x5c3fe3fe0000004f 0x80b87fc7fc000000

def z782 : W := mkw 0x8bc89c89d0608000 0xbb17913913a0c100 0x03c01c01c0000030 0x4007803803800000

def z783 : W := mkw 0x8afddecdc0000000 0x3d15fbbd9b800000 0x5fffffffc000007f 0xc0bfffffff800000

def z784 : W := mkw 0x8bc89c89d078e3b0 0x9917913913a0f1c7 0x83c01c01c078e3b0 0x4d0780380380f1c7

def z785 : W := mkw 0x202662662f871c0d 0x40404cc4cc5f0e38 0x7c3fe3fe3f871c4f 0xb2f87fc7fc7f0e38

def z786 : W := mkw 0xdffddf5cc0000000 0x15bffbbeb9800000 0x5fffffffc000007f 0xc0bfffffff800000

def z787 : W := mkw 0x200220223ffffdad 0xc0400440447ffffb 0xa00000003fffff80 0x3f400000007fffff

def z788 : W := mkw 0xa0bffe44491764ac 0x7d417ffc88922ec9 0x803ffc000007e00e 0x03007ff800000fc0

def z789 : W := mkw 0xa0bffe444917e4b4 0xd9417ffc88922fc9 0x803ffc000007e00e 0x03007ff800000fc0

def z790 : W := mkw 0x8bc89c89d078e1a0 0xbb17913913a0f1c3 0x83c01c01c078e3b0 0x4d0780380380f1c7

def z791 : W := mkw 0xdffddfddc0002080 0x3fbffbbfbb800041 0xdfffffffc040e3ff 0xc9bfffffff8081c7

def z792 : W := mkw 0x5f7543dd90680302 0x06beea87bb20d006 0x5fffe3ffc07803ff 0xccbfffc7ff80f007

def z793 : W := mkw 0x2b7762cd996f070e 0x4656eec59b32de0e 0x03ffe001c07f03be 0x4e07ffc00380fe07

def z794 : W := mkw 0x80bdde6676e81b03 0x3d017bbcccedd036 0x203ffc003ff81f8e 0x3c407ff8007ff03f

def z795 : W := mkw 0x741761762f86180d 0x44e82ec2ec5f0c30 0x7c1fe3fe3f801c47 0xb0f83fc7fc7f0038

def z796 : W := mkw 0xdffddfddc0000000 0x3fbffbbfbb800000 0xffffffffc047e07f 0xcbffffffff808fc0

def z797 : W := mkw 0x5435435422000000 0x04a86a86a8440000 0x7c3fe3fe3f80004f 0xb0f87fc7fc7f0000

def z798 : W := mkw 0x743763762f97dc0d 0xc4e86ec6ec5f2fb8 0xfc3fe3fe3f87fc4f 0xb3f87fc7fc7f0ff8

def z799 : W := mkw 0xdffd9fd9c0000000 0x0bbffb3fb3800000 0x5fffffffc000007f 0xc0bfffffff800000

def z800 : W := mkw 0xd5f5cfddc0000000 0x3fabeb9fbb800000 0x5dffe3ffc000005f 0xc0bbffc7ff800000

def z801 : W := mkw 0x2a2e56e55c45b69c 0x0c545cadcab88b6d 0xfa3e1fe1fc47ffad 0xebf47c3fc3f88fff

def z802 : W := mkw 0x200220222f873c8d 0x40400440445f0e79 0xa00000003fc7ff80 0x3b400000007f8fff

def z803 : W := mkw 0x743763762f873e9d 0x44e86ec6ec5f0e7d 0x7c3fe3fe3f871fcf 0xb2f87fc7fc7f0e3f

def z804 : W := mkw 0xd5d5c95c80000000 0x37abab92b9000000 0x1ddfe1fe00000056 0x803bbfc3fc000000

def z805 : W := mkw 0x200220221dc7be94 0x00400440443b8f7d 0xa00000003fc7ff80 0x3b400000007f8fff

def z806 : W := mkw 0x54d78d78ee1c71ad 0x54a9af1af1dc38e3 0x9bde1de1fc78e3b4 0xed37bc3bc3f8f1c7

def z807 : W := mkw 0x743763762f871c0d 0x44e86ec6ec5f0e38 0xfe3ffffe3fc7fc6f 0xbbfc7ffffc7f8ff8

def z808 : W := mkw 0x4aecdfddc0000000 0x3e95d9bfbb800000 0x5fffffffc000007f 0xc0bfffffff800000

def z809 : W := mkw 0x7435637627831c01 0x04e86ac6ec4f0638 0x7c3fe3fe3f871c4f 0xb2f87fc7fc7f0e38

def z810 : W := mkw 0xa0bffe444917e4a0 0xfd417ffc88922fc9 0x803ffc000007e00e 0x03007ff800000fc0

def z811 : W := mkw 0x200220220d871c0d 0x40400440441b0e38 0x0000000000071c00 0x0200000000000e38

def z812 : W := mkw 0x4b4001bbb6e81b03 0x02968003776dd036 0x23c003fffff81fb1 0xfc478007fffff03f

def z813 : W := mkw 0x743767766f873c8d 0x44e86eceecdf0e79 0x7c3fe3ffff871fcf 0xf2f87fc7ffff0e3f

def z814 : W := mkw 0x0a4000abb6e81b03 0x00148001576dd036 0x7fc003fffff81ff1 0xfcff8007fffff03f

def z815 : W := mkw 0x54f5cb5c80000000 0x14a9eb96b9000000 0x5dffe3fe0000005f 0x80bbffc7fc000000

def z816 : W := mkw 0x743363362f871c01 0x40e866c66c5f0e38 0x7c3fe3fe3f871c4f 0xb2f87fc7fc7f0e38

def z817 : W := mkw 0x407547ddc0000000 0x3e80ea8fbb800000 0x003fe3ffc000000f 0xc0007fc7ff800000

def z818 : W := mkw 0x5e3d535400000000 0x04bc7aa6a8000000 0x5e3ffffe0000006f 0x80bc7ffffc000000

def z819 : W := mkw 0x5f4811bbb6e81b03 0x02be9023776dd036 0x7ffe1ffffff81ffd 0xfcfffc3ffffff03f

def z820 : W := mkw 0x000220223fee1b03 0x40000440447fdc36 0x200000003fff1f80 0x3e400000007ffe3f

def z821 : W := mkw 0x5e3d53d500000000 0x0cbc7aa7aa000000 0x5c3fe3fe0000004f 0x80b87fc7fc000000

def z822 : W := mkw 0x5475475cc0000000 0x14a8ea8eb9800000 0x5c3fe3ffc000004f 0xc0b87fc7ff800000

def z823 : W := mkw 0x8bc89c89d058e3b0 0x3b17913913a0b1c7 0x83c01c01c078e3b0 0x4d0780380380f1c7

def z824 : W := mkw 0xdffddfddd0408000 0x3fbffbbfbba08100 0xdfffffffc040e07f 0xc9bfffffff8081c0

def z825 : W := mkw 0xdf1f11f13e649217 0x2fbe3e23e27cc924 0x181e01e03c000004 0xa0303c03c0780000

def z826 : W := mkw 0xf5d1e91ea39a4929 0x77eba3d23d473492 0x05c1e01e03b80052 0x140b83c03c077000

def z827 : W := mkw 0xff1d31d3019b6da0 0x2ffe3a63a60336db 0xb81e01e003ffff84 0x9f703c03c007ffff

def z828 : W := mkw 0x743743760c851c0d 0x04e86e86ec190a38 0x7c3fe3fe3c071c4f 0xa2f87fc7fc780e38

def z829 : W := mkw 0x200220222f975c0d 0x40400440445f2eb8 0xa00000003ffffc00 0x3f400000007ffff8

def z830 : W := mkw 0xdffddfddc0000000 0x3fbffbbfbb800000 0x1ddfe3ffc0000057 0xc03bbfc7ff800000

def z831 : W := mkw 0x543743740c041004 0x04a86e86e8180820 0x5c3fe3fe3c00004f 0xa0b87fc7fc780000

def z832 : W := mkw 0x741321322f871c0d 0x44e82642645f0e38 0x200000003f871c00 0x32400000007f0e38

def z833 : W := mkw 0xdf1f11f13e64921d 0xcdbe3e23e27cc924 0x181e01e03c000004 0xa0303c03c0780000

def z834 : W := mkw 0x0ac89c89d040a290 0x1815913913a08145 0x83c01c01c040e3b0 0x49078038038081c7

def z835 : W := mkw 0x20c2ac2aef9f7dad 0x5041855855df3efb 0xa3c01c01ffffffb0 0x7f47803803ffffff

def z836 : W := mkw 0xdfd9d99d80000000 0x37bfb3b33b000000 0x5fffffffc000007f 0xc0bfffffff800000

def z837 : W := mkw 0x0a2e16605c45b484 0x00145c2cc0b88b69 0xfa3e1fe1fc47ffad 0xebf47c3fc3f88fff

def z838 : W := mkw 0x5f7d57ddc0000000 0x0ebefaafbb800000 0x5fffffffc000007f 0xc0bfffffff800000

def z839 : W := mkw 0x0082a80009164000 0x0001055000122c80 0xfffffc003fffe07e 0x3ffffff8007fffc0

def z840 : W := mkw 0x743763762f871c0d 0x44e86ec6ec5f0e38 0x1c1fe3fe3f801c47 0xb0383fc7fc7f0038

def z841 : W := mkw 0xdfbddfd540000000 0x3fbf7bbfaa800000 0x5c3ffffe0000004f 0x80b87ffffc000000

def z842 : W := mkw 0xdffddfddc00821a0 0x3fbffbbfbb801043 0x5fffffffc00003ff 0xc0bfffffff800007

def z843 : W := mkw 0x743767766f873cad 0x54e86eceecdf0e79 0x7c3fe3fe3f871c4f 0xb2f87fc7fc7f0e38

def z844 : W := mkw 0x8bc89c89d0600202 0x3b17913913a0c004 0x03c01c01c0000030 0x4007803803800000

def z845 : W := mkw 0x00e0ee0cc1136480 0x1001c1dc198226c9 0xe7e1fe1fc3fffffb 0x5fcfc3fc3f87ffff

def z846 : W := mkw 0x9f9bb8003b76c000 0xc13f37700076ed80 0x9dfffc003fbfe05e 0x373bfff8007f7fc0

def z847 : W := mkw 0xfffddfddc00124a0 0x3ffffbbfbb800249 0x5fffffffc000007f 0xc0bfffffff800000

def z848 : W := mkw 0xdffddfddd07863a2 0x3fbffbbfbba0f0c7 0xdfffffffc078e3ff 0xcdbfffffff80f1c7

def z849 : W := mkw 0x8bc89c89d07863a2 0x3b17913913a0f0c7 0x83c01c01c078e3b0 0x4d0780380380f1c7

def z850 : W := mkw 0x0a0a10a11c45b694 0x0014142142388b6d 0xfa3e1fe1fc47ffad 0xebf47c3fc3f88fff

def z851 : W := mkw 0xdf3d57d540000000 0x2fbe7aafaa800000 0x5e3fffffc000006f 0xc0bc7fffff800000

def z852 : W := mkw 0x743763762fb75c0d 0xc4e86ec6ec5f6eb8 0x7c3fe3fe3fbf1c4f 0xb6f87fc7fc7f7e38

def z853 : W := mkw 0xdffddfddf2680302 0x3fbffbbfbbe4d006 0x7ffffffffff803ff 0xfcfffffffffff007

def z854 : W := mkw 0x20c0ec0ec19b6da0 0x104181d81d8336db 0xa7c1fc1fc3fffff2 0x5f4f83f83f87ffff

def z855 : W := mkw 0x554001bba6a81b03 0x02aa8003774d5036 0x7dc003ffffb81fd1 0xf4fb8007ffff703f

def z856 : W := mkw 0x543d575440000000 0x0ca87aaea8800000 0x5c3ffffe0000004f 0x80b87ffffc000000

def z857 : W := mkw 0xdffddfddd0408210 0x3fbffbbfbba08104 0x5fffffffc000007f 0xc0bfffffff800000

def z858 : W := mkw 0xdfddd9dd80000000 0x3fbfbbb3bb000000 0x5ffffdfe0000007e 0x80bffffbfc000000

def z859 : W := mkw 0xdffddfddd070e290 0xbfbffbbfbba0e1c5 0xdfffffffc078e3ff 0xcdbfffffff80f1c7

def z860 : W := mkw 0x20e4ee4ec19b6da0 0x1041c9dc9d8336db 0xffffffffc3ffffff 0xdfffffffff87ffff

def z861 : W := mkw 0xdffddfddc000a090 0x3fbffbbfbb800141 0xdfffffffc000e07f 0xc1bfffffff8001c0

def z862 : W := mkw 0xdfbddfd540000000 0x0dbf7bbfaa800000 0x5fffffffc000007f 0xc0bfffffff800000

def z863 : W := mkw 0x743763562b860809 0x44e86ec6ac570c10 0x7c3fe3fe3f87004f 0xb2f87fc7fc7f0e00

def z864 : W := mkw 0x2a2c36c3419b6da0 0x0854586d868336db 0xfa3e1fe1c3ffffad 0xdff47c3fc387ffff

def z865 : W := mkw 0x200220223fffdf0f 0xc0400440447fffbe 0xa00000003fffff80 0x3f400000007fffff

def z866 : W := mkw 0x5415415400000000 0x04a82a82a8000000 0x1c1fe1fe00000046 0x80383fc3fc000000

def z867 : W := mkw 0x603763760d871c0d 0x44c06ec6ec1b0e38 0x783fe3fe3c071c0f 0xa2f07fc7fc780e38

def z868 : W := mkw 0x200220222f977cad 0x40400440445f2ef9 0xa00000003f87fc00 0x33400000007f0ff8

def z869 : W := mkw 0xdf4811bbb6e89b03 0x83be9023776dd136 0x7fc003fffff81ff1 0xfcff8007fffff03f

def z870 : W := mkw 0xdffddbdd80000000 0x07bffbb7bb000000 0x5fffffffc000007f 0xc0bfffffff800000

def z871 : W := mkw 0x606447ffc4893fb4 0x3ec0c88fff89127f 0x000003ffc0001f81 0xc0000007ff80003f

def z872 : W := mkw 0xdffddfddd078e1a0 0xbfbffbbfbba0f1c3 0xdfffffffc078e3ff 0xcdbfffffff80f1c7

def z873 : W := mkw 0x8bc89c89d078c302 0xbb17913913a0f186 0x83c01c01c078e3b0 0x4d0780380380f1c7

def z874 : W := mkw 0x4a4001bb94c81b03 0x0294800377299036 0x7fc003fffff81ff1 0xfcff8007fffff03f

def z875 : W := mkw 0x743763762f873c8d 0x44e86ec6ec5f0e79 0xfc3fe3fe3fc7ffcf 0xbbf87fc7fc7f8fff

def z876 : W := mkw 0x8bc89c89d078e392 0x8b17913913a0f1c7 0x83c01c01c078e3b0 0x4d0780380380f1c7

def z877 : W := mkw 0x200220222f8f1d0d 0x40400440445f1e3a 0x200000003fff1f80 0x3e400000007ffe3f

def z878 : W := mkw 0x0a2e16e15c449200 0x08145c2dc2b88924 0xfa3e1fe1fc47ffad 0xebf47c3fc3f88fff

def z879 : W := mkw 0x2acabcabdddfffb4 0x1855957957bbbfff 0xa3c01c01ffffffb0 0x7f47803803ffffff

def z880 : W := mkw 0x543763742f06100d 0x44a86ec6e85e0c20 0x7c3fe3fe3f87004f 0xb2f87fc7fc7f0e00

def z881 : W := mkw 0x5f422199bb76c000 0xc2be84433376ed80 0xffc003ffffffe071 0xffff8007ffffffc0

def z882 : W := mkw 0x959bb8002b36c000 0xc12b377000566d80 0xfdfffc003fbfe05e 0x37fbfff8007f7fc0

def z883 : W := mkw 0x1f1b30003b668000 0x403e36600076cd00 0xfffffc003fffe07e 0x3ffffff8007fffc0

def z884 : W := mkw 0xa0bffe444917e4ac 0xd5417ffc88922fc9 0x803ffc000007e00e 0x03007ff800000fc0

def z885 : W := mkw 0x8bc89c89d0400200 0x3b17913913a08004 0x03c01c01c04003b0 0x4807803803808007

def z886 : W := mkw 0x8bc89c89d0408000 0x3b17913913a08100 0x83c01c01c040e030 0x49078038038081c0

def z887 : W := mkw 0x743763762f977cad 0x44e86ec6ec5f2ef9 0xfc3fe3fe3f87fc4f 0xb3f87fc7fc7f0ff8

def z888 : W := mkw 0x200220223fe71e0f 0x40400440447fce3c 0x200000003f871c00 0x32400000007f0e38

def z889 : W := mkw 0x54b5cb5400000000 0x04a96b96a8000000 0x5ffffffe0000007f 0x80bffffffc000000

def z890 : W := mkw 0x00e0ce0ec0892d80 0x1001c19c1d81125b 0xe7e1fe1fc3fffffb 0x5fcfc3fc3f87ffff

def z891 : W := mkw 0x8bc8988990680302 0x031791311320d006 0x03c01c01c07803b0 0x4c0780380380f007

def z892 : W := mkw 0xdfddd9dd80000000 0x3fbfbbb3bb000000 0x5fdfe3ffc0000077 0xc0bfbfc7ff800000

def z893 : W := mkw 0x5435475440000000 0x04a86a8ea8800000 0x5e3fffffc000006f 0xc0bc7fffff800000

def z894 : W := mkw 0xdf3d535400000000 0x05be7aa6a8000000 0x5c3fe3fe0000004f 0x80b87fc7fc000000

def z895 : W := mkw 0xdffddfddc0012480 0x3fbffbbfbb800249 0xdfffffffc007e07f 0xc3bfffffff800fc0

def z896 : W := mkw 0x0aecdecdd058e3b0 0x1815d9bd9ba0b1c7 0xdfffffffc078e3ff 0xcdbfffffff80f1c7

def z897 : W := mkw 0xd4b5cb5400000000 0x35a96b96a8000000 0x5c3fe3fe0000004f 0x80b87fc7fc000000

def z898 : W := mkw 0x543547d540000000 0x0ca86a8faa800000 0x5c3fe3ffc000004f 0xc0b87fc7ff800000

def z899 : W := mkw 0x9f9bb8813b76c202 0xc33f37710276ed84 0xfffffc003fffe07e 0x3ffffff8007fffc0

def z900 : W := mkw 0xdf9bb9103b76c000 0xc1bf37722076ed80 0xfffffffe3fffe07f 0xbffffffffc7fffc0

def z901 : W := mkw 0xf53763762fa71c0d 0xc5ea6ec6ec5f4e38 0x7c3fe3fe3f871c4f 0xb2f87fc7fc7f0e38

def z902 : W := mkw 0x200220222f87bc9d 0x40400440445f0f79 0xa00000003f87fc00 0x33400000007f0ff8

def z903 : W := mkw 0x0a2c56c540000000 0x081458ad8a800000 0x5e3fffffc000006f 0xc0bc7fffff800000

def z904 : W := mkw 0xdffddfddc0010400 0x3fbffbbfbb800208 0x7fffffffc0071c7f 0xc2ffffffff800e38

def z905 : W := mkw 0x00e2ce2cdc45b694 0x1001c59c59b88b6d 0xe7e1fe1ffc47fffb 0x6bcfc3fc3ff88fff

def z906 : W := mkw 0x5435475440012480 0x04a86a8ea8800249 0xfe3fffffc047ffef 0xcbfc7fffff808fff

def z907 : W := mkw 0x20c0e80e819a4920 0x104181d01d033492 0xe7e1fe1fc3fffffb 0x5fcfc3fc3f87ffff

def z908 : W := mkw 0x5e3d57d55040a290 0x0cbc7aafaaa08145 0xde3fffffc040e3ef 0xc9bc7fffff8081c7

def z909 : W := mkw 0xdf1f11f13e649214 0xefbe3e23e27cc924 0x181e01e03c000004 0xa0303c03c0780000

def z910 : W := mkw 0x0040002a84881900 0x0000800055091032 0x7fc003fffff81ff1 0xfcff8007fffff03f

def z911 : W := mkw 0x5411011000000000 0x00a8220220000000 0x5c3fe3fe0000004f 0x80b87fc7fc000000

def z912 : W := mkw 0x9593a8002b364000 0xc12b275000566c80 0xfffffc003fffe07e 0x3ffffff8007fffc0

def z913 : W := mkw 0x200220222f9f5d2d 0x40400440445f3eba 0x200000003fbf1c00 0x36400000007f7e38

def z914 : W := mkw 0x5f4811bbb6e89b03 0x02be9023776dd136 0xffc01ffffff8fff1 0xfdff803ffffff1ff

def z915 : W := mkw 0x5f0001b336e01a01 0x00be0003666dc034 0x7fc003fffff81ff1 0xfcff8007fffff03f

def z916 : W := mkw 0x200220222f8f3dad 0x40400440445f1e7b 0x200000003f871f80 0x32400000007f0e3f

def z917 : W := mkw 0xdffddfddc0000000 0x3fbffbbfbb800000 0x1dfffdfe0000005e 0x803bfffbfc000000

def z918 : W := mkw 0x743767766f873c8d 0x44e86eceecdf0e79 0xfc3ffffe3f87fc4f 0xb3f87ffffc7f0ff8

def z919 : W := mkw 0x1e9bb8003b56c000 0x403d37700076ad80 0xfffffc003fffe07e 0x3ffffff8007fffc0

def z920 : W := mkw 0x20e0ea0e819b4d00 0x0041c1d41d03369a 0xe7e1fe1fc3fffffb 0x5fcfc3fc3f87ffff

def z921 : W := mkw 0x0bc89c89d078e3b2 0x1a17913913a0f1c7 0x83c01c01c078e3b0 0x4d0780380380f1c7

def z922 : W := mkw 0xd4fddf5cc0000000 0x3da9fbbeb9800000 0x5fffffffc000007f 0xc0bfffffff800000

def z923 : W := mkw 0x54f5cf5cc01861a0 0x14a9eb9eb98030c3 0xdfffffffc078e3ff 0xcdbfffffff80f1c7

def z924 : W := mkw 0x554001bbb6e81b03 0x02aa8003776dd036 0x25c003fffff81fd1 0xfc4b8007fffff03f

def z925 : W := mkw 0xf5d1e91ea3ba4923 0x37eba3d23d477492 0x05c1e01e03b80052 0x140b83c03c077000

def z926 : W := mkw 0xdffddfddc010c000 0xbfbffbbfbb802180 0xdfffffffc000e07f 0xc1bfffffff8001c0

def z927 : W := mkw 0x743763762f86180d 0x44e86ec6ec5f0c30 0x5c3fe3fe3f80004f 0xb0b87fc7fc7f0000

def z928 : W := mkw 0xdf1f11f13e649217 0xcbbe3e23e27cc924 0x181e01e03c000004 0xa0303c03c0780000

def z929 : W := mkw 0x0a0e14e15c45b694 0x08141c29c2b88b6d 0xba1e1de1fc47ffa4 0xeb743c3bc3f88fff

def z930 : W := mkw 0x202226226f873c8d 0x4040444c44df0e79 0xe2201e01ffc7ffa9 0x7bc4403c03ff8fff

def z931 : W := mkw 0x5f51019980000000 0x02bea20333000000 0x5fffe3ffc000007f 0xc0bfffc7ff800000

def z932 : W := mkw 0x5f4001bba6881901 0x02be8003774d1032 0x7fc003fffff81ff1 0xfcff8007fffff03f

def z933 : W := mkw 0x200220223fffffa3 0xc0400440447fffff 0xa00000003fffff80 0x3f400000007fffff

def z934 : W := mkw 0x5f3543d500000000 0x06be6a87aa000000 0x5c3fe3fe0000004f 0x80b87fc7fc000000

def z935 : W := mkw 0x743763762f871c0d 0x44e86ec6ec5f0e38 0x183fe3fe3c071c0f 0xa2307fc7fc780e38

def z936 : W := mkw 0x0a2a16a15c45b680 0x0014542d42b88b6d 0xfa3e1fe1fc47ffad 0xebf47c3fc3f88fff

def z937 : W := mkw 0x544001bba6881b03 0x02a88003774d1036 0x7fc003fffff81ff1 0xfcff8007fffff03f

def z938 : W := mkw 0xdfbddb541070c000 0x85bf7bb6a820e180 0xdffffffe0078e07f 0x8dbffffffc00f1c0

def z939 : W := mkw 0xc0bddf5440000000 0x3d817bbea8800000 0x003ffffe0000000f 0x80007ffffc000000

def z940 : W := mkw 0x0b4000ab94e81b02 0x021680015729d036 0x7fc003fffff81ff1 0xfcff8007fffff03f

def z941 : W := mkw 0x202662662f871c0d 0x44404cc4cc5f0e38 0x200000003f871c00 0x32400000007f0e38

def z942 : W := mkw 0x5f5101bbb6e81b03 0x02bea203776dd036 0x7fffe3fffff81fff 0xfcffffc7fffff03f

def z943 : W := mkw 0xdffddfdde2200000 0xffbffbbfbbc44000 0x5fffffffc000007f 0xc0bfffffff800000

def z944 : W := mkw 0x743763542b07040c 0x44e86ec6a8560e08 0x7c3fe3fe3f87004f 0xb2f87fc7fc7f0e00

def z945 : W := mkw 0x606447ffc4893fbd 0x1cc0c88fff89127f 0x000003ffc0001f81 0xc0000007ff80003f

def z946 : W := mkw 0x743763742f07140d 0x44e86ec6e85e0e28 0x5c3fe3fe3c07004f 0xa2b87fc7fc780e00

def z947 : W := mkw 0x743763762f975c0d 0x44e86ec6ec5f2eb8 0xfc3fe3fe3ffffc4f 0xbff87fc7fc7ffff8

def z948 : W := mkw 0x00c0ac0ac19a69a0 0x10018158158334d3 0xe7e1fe1fc3fffffb 0x5fcfc3fc3f87ffff

def z949 : W := mkw 0xebacdb7614f1dc0d 0x85d759b6ec29e3b8 0x83c01ffe0078fc31 0x8d07803ffc00f1f8

def z950 : W := mkw 0x200220220d9f7da4 0x00400440441b3efb 0xa00000003fffff80 0x3f400000007fffff

def z951 : W := mkw 0x2b4220abbfef1f0f 0x42568441577fde3e 0x23c00001ffff1fb0 0x7e47800003fffe3f

def z952 : W := mkw 0x743763740d07140c 0x44e86ec6e81a0e28 0x7c3fe3fe3c071c4f 0xa2f87fc7fc780e38

def z953 : W := mkw 0x753763762fa71c0f 0x46ea6ec6ec5f4e38 0x7c3fe3fe3f871c4f 0xb2f87fc7fc7f0e38

def z954 : W := mkw 0x0a2c16e154413680 0x0814582dc2a8826d 0xfa3e1fe1fc47ffad 0xebf47c3fc3f88fff

def z955 : W := mkw 0x5e3543d500000000 0x04bc6a87aa000000 0x5e3fe3ffc000006f 0xc0bc7fc7ff800000

def z956 : W := mkw 0x340220222f871c0d 0x40680440445f0e38 0x7c0000003f871c40 0x32f80000007f0e38

def z957 : W := mkw 0x9ffddecdc0000000 0x193ffbbd9b800000 0x5fffffffc000007f 0xc0bfffffff800000

def z958 : W := mkw 0x20a6ee44491764a4 0x10414ddc88922ec9 0x803ffc000007e00e 0x03007ff800000fc0

def z959 : W := mkw 0xdffddfddf2600000 0x3fbffbbfbbe4c000 0x5ffffffffc00007f 0xe0bffffffff80000

def z960 : W := mkw 0x002606e14c053694 0x08004c0dc2980a6d 0xfa3e1fe1fc47ffad 0xebf47c3fc3f88fff

def z961 : W := mkw 0xdffddfddd058e3b0 0x3fbffbbfbba0b1c7 0xdfffffffc078e3ff 0xcdbfffffff80f1c7

def z962 : W := mkw 0xdff9df9dc0000000 0x13bff3bf3b800000 0x5fffffffc000007f 0xc0bfffffff800000

def z963 : W := mkw 0x9f9bb8003b76c000 0xc13f37700076ed80 0xfffffe01ffffffff 0x7ffffffc03ffffff

def z964 : W := mkw 0x203762660d871c0c 0x44406ec4cc1b0e38 0x7c3fe3fe3f871c4f 0xb2f87fc7fc7f0e38

def z965 : W := mkw 0x0024424400000000 0x0000488488000000 0x5c3fe3fe0000004f 0x80b87fc7fc000000

def z966 : W := mkw 0x541321102b060000 0x40a8264220560c00 0x7c3fe3fe3f87004f 0xb2f87fc7fc7f0e00

def z967 : W := mkw 0x543723722f871c05 0x40a86e46e45f0e38 0x7c3fe3fe3f871c4f 0xb2f87fc7fc7f0e38

def z968 : W := mkw 0x606447ffc4893fb7 0x1ac0c88fff89127f 0x000003ffc0001f81 0xc0000007ff80003f

def z969 : W := mkw 0x200220223fdfffbd 0x40400440447fbfff 0xa00000003fffff80 0x3f400000007fffff

def z970 : W := mkw 0x9f9bb8813b76c000 0xc13f37710276ed80 0xffffffe1ffffe07f 0xffffffffc3ffffc0

def z971 : W := mkw 0xdffddfddd0400000 0x3fbffbbfbba08000 0x7ffffffffc40007f 0xe8fffffffff88000

def z972 : W := mkw 0x9f9bb8813b76c000 0xeb3f37710276ed80 0xfffffc003fffe07e 0x3ffffff8007fffc0

def z973 : W := mkw 0xdffddfddc0104000 0x3fbffbbfbb802080 0xdfffffffc078e07f 0xcdbfffffff80f1c0

def z974 : W := mkw 0xd5d1e91ea3ba4903 0xf7aba3d23d477492 0x05c1e01e03b80052 0x140b83c03c077000

def z975 : W := mkw 0x7435437626811c0d 0x04e86a86ec4d0238 0x7c3fe3fe3f801c4f 0xb0f87fc7fc7f0038

def z976 : W := mkw 0x0b2e16e15c65b696 0x0a165c2dc2b8cb6d 0xfa3e1fe1fc47ffad 0xebf47c3fc3f88fff

def z977 : W := mkw 0x602663760d871c0d 0x04c04cc6ec1b0e38 0x7c3fe3fe3f871c4f 0xb2f87fc7fc7f0e38

def z978 : W := mkw 0x20e4ee4ec19b6db4 0x1841c9dc9d8336db 0xe7e1fe1fc3fffffb 0x5fcfc3fc3f87ffff

def z979 : W := mkw 0x404001bbb6e81b03 0x02808003776dd036 0x67c003fffff81ff1 0xfccf8007fffff03f

def z980 : W := mkw 0x200220222f8f1f0f 0x40400440445f1e3e 0x200000003f871f80 0x32400000007f0e3f

def z981 : W := mkw 0x200220223fffffb4 0xc0400440447fffff 0xa00000003fffff80 0x3f400000007fffff

def z982 : W := mkw 0x743763562b870c00 0x44e86ec6ac570e18 0x7c3fe3fe3f871c4f 0xb2f87fc7fc7f0e38

def z983 : W := mkw 0x743763762f8f3dad 0x44e86ec6ec5f1e7b 0x7c3fe3fe3f871fcf 0xb2f87fc7fc7f0e3f

def z984 : W := mkw 0x743543540001040c 0x04e86a86a8000208 0x5c3fe3fe0000004f 0x80b87fc7fc000000

def z985 : W := mkw 0x741761762f871c0d 0x44e82ec2ec5f0e38 0x3c1fe1fe3f871c46 0xb2783fc3fc7f0e38

def z986 : W := mkw 0x1f4000abb6e81b00 0x003e8001576dd036 0x7fc003fffff81ff1 0xfcff8007fffff03f

def z987 : W := mkw 0xdffddfddc0000000 0x3fbffbbfbb800000 0x183fffffc000000f 0xc0307fffff800000

def z988 : W := mkw 0x54b5cf5440000000 0x14a96b9ea8800000 0x5c3ffffe0000004f 0x80b87ffffc000000

def z989 : W := mkw 0x5f4001bbb6e81b03 0x02be8003776dd036 0x1dc003ffffb81fd1 0xf43b8007ffff703f

def z990 : W := mkw 0xa0bffe444917e4b4 0x3d417ffc88922fc9 0x803ffc000007e00e 0x03007ff800000fc0

def z991 : W := mkw 0x2060660ec18b2d80 0x0040c0cc1d83165b 0xe7e1fe1fc3fffffb 0x5fcfc3fc3f87ffff

def z992 : W := mkw 0x9f9bb8002b164000 0x413f377000562c80 0xfffffc003fffe07e 0x3ffffff8007fffc0

def z993 : W := mkw 0x200220223fe79c0d 0xc0400440447fcf38 0x200000003f871c00 0x32400000007f0e38

def z994 : W := mkw 0xcbfddfddc0000000 0x3f97fbbfbb800000 0x03ffffffc000003f 0xc007ffffff800000

def z995 : W := mkw 0x5f5101bbb6e81b0b 0x46bea203776dd036 0x7fc003fffff81ff1 0xfcff8007fffff03f

def z996 : W := mkw 0xdffddfddc0012494 0x3fbffbbfbb800249 0x5fffffffc000007f 0xc0bfffffff800000

def z997 : W := mkw 0xdfbddf5440000000 0x3dbf7bbea8800000 0x5ffffffe0000007f 0x80bffffffc000000

def z998 : W := mkw 0x5f35435432600000 0x04be6a86a864c000 0x7fffe3fe3ff8007f 0xbcffffc7fc7ff000

def z999 : W := mkw 0x5f4001bbb6e81b03 0x02be8003776dd036 0xffe01ffffffffff9 0xffffc03fffffffff

def z1000 : W := mkw 0xdf5101bbb6e81b03 0x27bea203776dd036 0x7fc003fffff81ff1 0xfcff8007fffff03f

def z1001 : W := mkw 0xdffddb5c80000000 0x37bffbb6b9000000 0x5ffffffe0000007f 0x80bffffffc000000

def z1002 : W := mkw 0x743763762faf1d0f 0x44e86ec6ec5f5e3a 0x7c3fe3fe3fbf1c4f 0xb6f87fc7fc7f7e38

def z1003 : W := mkw 0x543763742f071404 0x44a86ec6e85e0e28 0x7c3fe3fe3f871c4f 0xb2f87fc7fc7f0e38

def z1004 : W := mkw 0x949bb8002b16c000 0xc129377000562d80 0xfffffc003fffe07e 0x3ffffff8007fffc0

def z1005 : W := mkw 0x743763762f871c0d 0x44e86ec6ec5f0e38 0x1c3fe1fe3f87004e 0xb2387fc3fc7f0e00

def z1006 : W := mkw 0x5f1f11f13e64921f 0x4ebe3e23e27cc924 0x181e01e03c000004 0xa0303c03c0780000

def z1007 : W := mkw 0x5e7d57ddc0000000 0x3ebcfaafbb800000 0x5e3fffffc000006f 0xc0bc7fffff800000

def z1008 : W := mkw 0x8bc89c89d078e3a2 0x9317913913a0f1c7 0x83c01c01c078e3b0 0x4d0780380380f1c7

def z1009 : W := mkw 0x743763762f871c0d 0x44e86ec6ec5f0e38 0x7fffe3fe3fff1c7f 0xbeffffc7fc7ffe38

def z1010 : W := mkw 0xf5d1e91ea3ba4929 0xd5eba3d23d477492 0x05c1e01e03b80052 0x140b83c03c077000

def z1011 : W := mkw 0x5540013aa6a81903 0x02aa8002754d5032 0x7fc003fffff81ff1 0xfcff8007fffff03f

def z1012 : W := mkw 0xdffddfddc01060a0 0x3fbffbbfbb8020c1 0xdfffffffc000e07f 0xc1bfffffff8001c0

def z1013 : W := mkw 0x5fecdfddc0000000 0x1abfd9bfbb800000 0x5fffffffc000007f 0xc0bfffffff800000

def z1014 : W := mkw 0xd43d535400000000 0x2da87aa6a8000000 0x5c3fe3fe0000004f 0x80b87fc7fc000000

def z1015 : W := mkw 0xdffddfdde2000000 0x3fbffbbfbbc40000 0x7fffffffff80007f 0xf0ffffffffff0000

def z1016 : W := mkw 0xdf9bb9103b76c009 0xc5bf37722076ed80 0xfffffc003fffe07e 0x3ffffff8007fffc0

def z1017 : W := mkw 0x0a2e12e11c459604 0x00145c25c2388b2c 0xfa3e1fe1fc47ffad 0xebf47c3fc3f88fff

def z1018 : W := mkw 0x5f7547ddc0000000 0x3ebeea8fbb800000 0x5fffe3ffc000007f 0xc0bfffc7ff800000

def z1019 : W := mkw 0x1f8ab8003b76c000 0x003f15700076ed80 0xfffffc003fffe07e 0x3ffffff8007fffc0

def z1020 : W := mkw 0xdffddfddc0184120 0x3fbffbbfbb803082 0x5fffffffc038007f 0xc4bfffffff807000

def z1021 : W := mkw 0x5437435408040000 0x04a86e86a8100800 0x7c3fe3fe3c07004f 0xa2f87fc7fc780e00

def z1022 : W := mkw 0x0a2e16e15c45b694 0x08145c2dc2b88b6d 0x983e1fe1fc07ff8d 0xe3307c3fc3f80fff

def z1023 : W := mkw 0x5475435c80000000 0x36a8ea86b9000000 0x5c3fe3fe0000004f 0x80b87fc7fc000000

def z1024 : W := mkw 0x743763762f871c0d 0x44e86ec6ec5f0e38 0x7e3fe3ffffc71fef 0xfafc7fc7ffff8e3f

def z1025 : W := mkw 0x7435637627821809 0x44e86ac6ec4f0430 0x7c3fe3fe3f801c4f 0xb0f87fc7fc7f0038

def z1026 : W := mkw 0x5f4001b9b6601200 0x02be8003736cc024 0x7fc003fffff81ff1 0xfcff8007fffff03f

def z1027 : W := mkw 0x8bc89c89d070e290 0xbb17913913a0e1c5 0x83c01c01c078e3b0 0x4d0780380380f1c7

def z1028 : W := mkw 0x00e68e68cc1d75a4 0x1001cd1cd1983aeb 0xfbfe1fe1fc7fffbd 0xeff7fc3fc3f8ffff

def z1029 : W := mkw 0x2a28768751c3ae90 0x085450ed0ea3875d 0xe621fe1fc3c7ffeb 0x5bcc43fc3f878fff

def z1030 : W := mkw 0xdffddfddc0080302 0x3fbffbbfbb801006 0x5fffffffc00003ff 0xc0bfffffff800007

def z1031 : W := mkw 0xdfddddddc0000000 0x3fbfbbbbbb800000 0x1fdffdffc0000076 0xc03fbffbff800000

def z1032 : W := mkw 0x5f4811bbb6e89b13 0x0abe9023776dd136 0x7fc003fffff81ff1 0xfcff8007fffff03f

def z1033 : W := mkw 0x753763762fa71c0d 0x44ea6ec6ec5f4e38 0x7dffe3fe3fbf1c5f 0xb6fbffc7fc7f7e38

def z1034 : W := mkw 0xdffddfddd041a690 0x3fbffbbfbba0834d 0xffffffffc047ffff 0xcbffffffff808fff

def z1035 : W := mkw 0x8bcab8abbffedb03 0xc3179571577ffdb6 0xa3c01c01ffffffb0 0x7f47803803ffffff

def z1036 : W := mkw 0x8bc898899070c000 0x831791311320e180 0x83c01c01c078e030 0x4d0780380380f1c0

def z1037 : W := mkw 0x20e4ee4ec19b6dac 0x1441c9dc9d8336db 0xe7e1fe1fc3fffffb 0x5fcfc3fc3f87ffff

def z1038 : W := mkw 0x5ff5cfddc0000000 0x16bfeb9fbb800000 0x5fffffffc000007f 0xc0bfffffff800000

def z1039 : W := mkw 0x4035435400000000 0x04806a86a8000000 0x003fe3fe0000000f 0x80007fc7fc000000

def z1040 : W := mkw 0xdffddfdde2000009 0x7fbffbbfbbc40000 0x5fffffffc000007f 0xc0bfffffff800000

def z1041 : W := mkw 0xd5f5cf5cc0000000 0x37abeb9eb9800000 0x5fffffffc000007f 0xc0bfffffff800000

def z1042 : W := mkw 0xcafddfddc0000000 0x3f95fbbfbb800000 0x5a3fffffc000002f 0xc0b47fffff800000

def z1043 : W := mkw 0x002642640c051404 0x00004c84c8180a28 0x7c3fe3fe3c071c4f 0xa2f87fc7fc780e38

def z1044 : W := mkw 0xdffddfddf270c000 0xbfbffbbfbbe4e180 0xfffffffffff8e07f 0xfdfffffffffff1c0

def z1045 : W := mkw 0x5435435422000009 0x44a86a86a8440000 0x5c3fe3fe0000004f 0x80b87fc7fc000000

def z1046 : W := mkw 0x200220222faf1d0f 0x40400440445f5e3a 0x200000003fbf1c00 0x36400000007f7e38

def z1047 : W := mkw 0x20e4ee4ec19b6da0 0x3c41c9dc9d8336db 0xe7e1fe1fc3fffffb 0x5fcfc3fc3f87ffff

def z1048 : W := mkw 0x200220222f97dc0d 0xc0400440445f2fb8 0xa00000003f87fc00 0x33400000007f0ff8

def z1049 : W := mkw 0x543743762e84180d 0x44a86e86ec5d0830 0x7c3fe3fe3f801c4f 0xb0f87fc7fc7f0038

def z1050 : W := mkw 0x606447ffc4893dad 0x3ec0c88fff89127b 0x000003ffc0001f81 0xc0000007ff80003f

def z1051 : W := mkw 0xdf7d57ddc0000000 0x3fbefaafbb800000 0x5c3fe3ffc000004f 0xc0b87fc7ff800000

def z1052 : W := mkw 0x9f9b98003a648000 0x013f37300074c900 0xfffffc003fffe07e 0x3ffffff8007fffc0

def z1053 : W := mkw 0xdf1f11f13e649203 0xefbe3e23e27cc924 0x181e01e03c000004 0xa0303c03c0780000

def z1054 : W := mkw 0xd5fddf5cc0000000 0x3fabfbbeb9800000 0x5dfffffe0000005f 0x80bbfffffc000000

def z1055 : W := mkw 0xdff5cbdd80000000 0x37bfeb97bb000000 0x5fffe3ffc000007f 0xc0bfffc7ff800000

def z1056 : W := mkw 0x743763762f9f5d2d 0x44e86ec6ec5f3eba 0x7c3fe3fe3fbf1c4f 0xb6f87fc7fc7f7e38

def z1057 : W := mkw 0x406447ffc4893f97 0x3e80c88fff89127f 0x000003ffc0001f81 0xc0000007ff80003f

def z1058 : W := mkw 0x743767766f871c0d 0x44e86eceecdf0e38 0x7e3fffffff871c6f 0xf2fc7fffffff0e38

def z1059 : W := mkw 0xdffddfddd0600202 0x3fbffbbfbba0c004 0x5fffffffc000007f 0xc0bfffffff800000

def z1060 : W := mkw 0x743763762f8f1f0f 0x44e86ec6ec5f1e3e 0x7c3fe3fe3f871fcf 0xb2f87fc7fc7f0e3f

def z1061 : W := mkw 0x5e4001bbb6c81b01 0x00bc8003776d9036 0x7fc003fffff81ff1 0xfcff8007fffff03f

def z1062 : W := mkw 0x5f4001bb94c81b00 0x02be800377299036 0x7fc003fffff81ff1 0xfcff8007fffff03f

def z1063 : W := mkw 0x54f5cfddc0000000 0x3ea9eb9fbb800000 0x5fffffffc000007f 0xc0bfffffff800000

def z1064 : W := mkw 0xdf5911bbb6e81b03 0x03beb223776dd036 0x7fde03fffff81ff5 0xfcffbc07fffff03f

def z1065 : W := mkw 0xdffddfdde2200000 0x3fbffbbfbbc44000 0x5fffffffc3b8007f 0xd4bfffffff877000

def z1066 : W := mkw 0x00e4ce4cc0000000 0x1001c99c99800000 0x5fffffffc000007f 0xc0bfffffff800000

def z1067 : W := mkw 0x741761762f86180d 0x44e82ec2ec5f0c30 0x7c3fe1fe3f87004e 0xb2f87fc3fc7f0e00

def z1068 : W := mkw 0xdffddfddc0280102 0x3fbffbbfbb805002 0x5fffffffc038007f 0xc4bfffffff807000

def z1069 : W := mkw 0x1f93a8003b764000 0x403f27500076ec80 0xfffffc003fffe07e 0x3ffffff8007fffc0

def z1070 : W := mkw 0xf5d1e91ea3ba4923 0xd3eba3d23d477492 0x05c1e01e03b80052 0x140b83c03c077000

def z1071 : W := mkw 0x200220222fb75c0d 0xc0400440445f6eb8 0x200000003fbf1c00 0x36400000007f7e38

def z1072 : W := mkw 0xdfbddbd500000000 0x2fbf7bb7aa000000 0x5ffffffe0000007f 0x80bffffffc000000

def z1073 : W := mkw 0x200220223fffffb7 0x00400440447fffff 0xa00000003fffff80 0x3f400000007fffff

def z1074 : W := mkw 0x202222222f871c0d 0x40404444445f0e38 0x602002003f871c09 0x32c04004007f0e38

def z1075 : W := mkw 0xdf9bb9103b76c000 0xe7bf37722076ed80 0xfffffc003fffe07e 0x3ffffff8007fffc0

def z1076 : W := mkw 0x5435437404001000 0x04a86a86e8080020 0x7c3fe3fe3c001c4f 0xa0f87fc7fc780038

def z1077 : W := mkw 0x809bb8003b76c000 0xc10137700076ed80 0xe7fffc003fffe07e 0x3fcffff8007fffc0

def z1078 : W := mkw 0x200220223fff7faf 0x40400440447ffeff 0xa00000003fffff80 0x3f400000007fffff

def z1079 : W := mkw 0x5f40019bb2e80900 0x02be80033765d012 0x7fc003fffff81ff1 0xfcff8007fffff03f

def z1080 : W := mkw 0xdffddfddd0608000 0xbfbffbbfbba0c100 0x5fffffffc000007f 0xc0bfffffff800000

def z1081 : W := mkw 0xdffddfddc0000000 0x3fbffbbfbb800000 0x7fffffffc3f8007f 0xdcffffffff87f000

def z1082 : W := mkw 0xdfdd99d980000000 0x2fbfbb33b3000000 0x5fffffffc000007f 0xc0bfffffff800000

def z1083 : W := mkw 0x9f99982236e81b03 0x013f3330446dd036 0x7ffffc003ff81ffe 0x3cfffff8007ff03f

def z1084 : W := mkw 0x0a2e16c15845a480 0x08145c2d82b08b49 0xfa3e1fe1fc47ffad 0xebf47c3fc3f88fff

def z1085 : W := mkw 0x20c0a80a819b6da0 0x00418150150336db 0xe7e1fe1fc3fffffb 0x5fcfc3fc3f87ffff

def z1086 : W := mkw 0xdffddfddd0400200 0x3fbffbbfbba08004 0x5fffffffc04003ff 0xc8bfffffff808007

def z1087 : W := mkw 0x1493a8003b76c000 0xc02927500076ed80 0xfffffc003fffe07e 0x3ffffff8007fffc0

def z1088 : W := mkw 0x0a2e56e55c45b694 0x3c145cadcab88b6d 0xfa3e1fe1fc47ffad 0xebf47c3fc3f88fff

def z1089 : W := mkw 0x8a9bb8001956c000 0xc11537700032ad80 0xfffffc003fffe07e 0x3ffffff8007fffc0

def z1090 : W := mkw 0x5575435c80000000 0x06aaea86b9000000 0x5dffe3fe0000005f 0x80bbffc7fc000000

def z1091 : W := mkw 0x9f99b80033724000 0x013f33700066e480 0xfffffc003fffe07e 0x3ffffff8007fffc0

def z1092 : W := mkw 0x5435437426001001 0x04a86a86e84c0020 0x5c3fe3fe3c00004f 0xa0b87fc7fc780000

def z1093 : W := mkw 0xdffddfddc0000000 0x3fbffbbfbb800000 0x7fffffffc0401fff 0xc8ffffffff80803f

def z1094 : W := mkw 0xdf5101bbb6e81b03 0xc3bea203776dd036 0x7fc003fffff81ff1 0xfcff8007fffff03f

def z1095 : W := mkw 0x543763762f861801 0x44a86ec6ec5f0c30 0x7c3fe3fe3f871c4f 0xb2f87fc7fc7f0e38

def z1096 : W := mkw 0x5435475440000000 0x3ca86a8ea8800000 0x5c3fe3fe0000004f 0x80b87fc7fc000000

def z1097 : W := mkw 0xdffddfddd068a392 0x3fbffbbfbba0d147 0xdfffffffc078e3ff 0xcdbfffffff80f1c7

def z1098 : W := mkw 0xdffddfddc0080100 0x3fbffbbfbb801002 0x5fffffffc07803ff 0xccbfffffff80f007

def z1099 : W := mkw 0x5efddfddc0000000 0x1cbdfbbfbb800000 0x5fffffffc000007f 0xc0bfffffff800000

def z1100 : W := mkw 0xd4bddb5400000000 0x05a97bb6a8000000 0x5c3ffffe0000004f 0x80b87ffffc000000

def z1101 : W := mkw 0x0a0a14a15c44b290 0x0814142942b88965 0xfa3e1fe1fc47ffad 0xebf47c3fc3f88fff

def z1102 : W := mkw 0xdf9bb9103b76c003 0xc3bf37722076ed80 0xfffffc003fffe07e 0x3ffffff8007fffc0

def z1103 : W := mkw 0x00e0ae0ac19b6d80 0x0001c15c158336db 0xe7e1fe1fc3fffffb 0x5fcfc3fc3f87ffff

def z1104 : W := mkw 0x743763762f87bc9d 0x44e86ec6ec5f0f79 0xfc3fe3fe3f87fc4f 0xb3f87fc7fc7f0ff8

def z1105 : W := mkw 0xdebddfd540000000 0x3dbd7bbfaa800000 0x5e3fffffc000006f 0xc0bc7fffff800000

def z1106 : W := mkw 0x743767766f871c0d 0x7ce86eceecdf0e38 0x7c3fe3fe3f871c4f 0xb2f87fc7fc7f0e38

def z1107 : W := mkw 0x200220223fefbf9f 0x40400440447fdf7f 0xa00000003fffff80 0x3f400000007fffff

def z1108 : W := mkw 0x743767766f873c9d 0x4ce86eceecdf0e79 0x7c3fe3fe3f871c4f 0xb2f87fc7fc7f0e38

def z1109 : W := mkw 0xf53763762f871c0d 0x67ea6ec6ec5f0e38 0x7c3fe3fe3f871c4f 0xb2f87fc7fc7f0e38

def z1110 : W := mkw 0x200220223fc71e0d 0x40400440447f8e3c 0x200000003fc71f80 0x3a400000007f8e3f

def z1111 : W := mkw 0x000220223fffff97 0xc0000440447fffff 0xa00000003fffff80 0x3f400000007fffff

def z1112 : W := mkw 0x0a2e16e15c45b694 0x08145c2dc2b88b6d 0xfffe1fe1fffffffd 0xfffffc3fc3ffffff

def z1113 : W := mkw 0x9f9bb8813b76c210 0xc93f37710276ed84 0xfffffc003fffe07e 0x3ffffff8007fffc0

def z1114 : W := mkw 0xd5fddfddc0000000 0x3fabfbbfbb800000 0x05ffffffc000005f 0xc00bffffff800000

def z1115 : W := mkw 0x20a0ee0641936c80 0x004141dc0c8326d9 0xe7e1fe1fc3fffffb 0x5fcfc3fc3f87ffff

def z1116 : W := mkw 0xdf1f11f13e64920f 0xc7be3e23e27cc924 0x181e01e03c000004 0xa0303c03c0780000

def z1117 : W := mkw 0x8bc89c89d0408210 0x3b17913913a08104 0x03c01c01c0000030 0x4007803803800000

def z1118 : W := mkw 0xfffddfddc001040c 0x3ffffbbfbb800208 0x5fffffffc000007f 0xc0bfffffff800000

def z1119 : W := mkw 0x5475435c80000000 0x04a8ea86b9000000 0x5fffe3ffc000007f 0xc0bfffc7ff800000

def z1120 : W := mkw 0x0a2606e15c453684 0x00144c0dc2b88a6d 0xfa3e1fe1fc47ffad 0xebf47c3fc3f88fff

def z1121 : W := mkw 0x002606605c45b694 0x00004c0cc0b88b6d 0xfa3e1fe1fc47ffad 0xebf47c3fc3f88fff

def z1122 : W := mkw 0xdf99991000000000 0x01bf333220000000 0x5ffffffe0000007f 0x80bffffffc000000

def z1123 : W := mkw 0x000220223ff6d801 0xc0000440447fedb0 0xa00000003ffffc00 0x3f400000007ffff8

def z1124 : W := mkw 0x741321322f871c0d 0x40e82642645f0e38 0x7c3fe3fe3f871c4f 0xb2f87fc7fc7f0e38

def z1125 : W := mkw 0x20bffe444917e4bc 0x5c417ffc88922fc9 0x803ffc000007e00e 0x03007ff800000fc0

def z1126 : W := mkw 0xdf1d51d500000000 0x2fbe3aa3aa000000 0x1c1fe1fe00000046 0x80383fc3fc000000

def z1127 : W := mkw 0x606447ffc4893f9f 0x0ec0c88fff89127f 0x000003ffc0001f81 0xc0000007ff80003f

def z1128 : W := mkw 0xf5d1e91ea3ba4920 0xf7eba3d23d477492 0x05c1e01e03b80052 0x140b83c03c077000

def z1129 : W := mkw 0x743763760d871c04 0x04e86ec6ec1b0e38 0x7c3fe3fe3f871c4f 0xb2f87fc7fc7f0e38

def z1130 : W := mkw 0xdffddfddc0304000 0xbfbffbbfbb806080 0x5fffffffc038007f 0xc4bfffffff807000

def z1131 : W := mkw 0xdffddfddc0002290 0x3fbffbbfbb800045 0x5fffffffc00003ff 0xc0bfffffff800007

def z1132 : W := mkw 0x5435435400010400 0x04a86a86a8000208 0x7c3fe3fe00071c4f 0x82f87fc7fc000e38

def z1133 : W := mkw 0xdffddfdde2200003 0x3fbffbbfbbc44000 0x5fffffffc000007f 0xc0bfffffff800000

def z1134 : W := mkw 0x541721722f86180d 0x44a82e42e45f0c30 0x7c3fe3fe3f871c4f 0xb2f87fc7fc7f0e38

def z1135 : W := mkw 0x8b2e16e15c65b694 0x89165c2dc2b8cb6d 0xfa3e1fe1fc47ffad 0xebf47c3fc3f88fff

def z1136 : W := mkw 0xdffddfddd0600000 0x3fbffbbfbba0c000 0x5fffffffc078007f 0xccbfffffff80f000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z1,z7,z2,z4,z5,z6]),(0,[z8,z0,z1,z9,z2,z4,z5]),(0,[z0,z1,z9,z2,z4,z5,z10]),(0,[z0,z1,z2,z4,z5,z6,z11])],[(0,[z12,z0,z1,z9,z2,z4,z5]),(0,[z0,z1,z2,z4,z13,z5,z6]),(0,[z0,z14,z1,z2,z4,z5,z6]),(0,[z15,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z16,z5,z6]),(1,[z0,z1,z2,z4,z5,z17]),(0,[z0,z18,z1,z9,z2,z4,z5]),(1,[z1,z2,z4,z5,z19,z6]),(0,[z0,z1,z20,z2,z5,z10,z6]),(0,[z21,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z22,z2,z4,z5,z6]),(0,[z0,z23,z2,z4,z24,z5,z6])],[(0,[z25,z0,z1,z2,z4,z5,z6]),(0,[z26,z0,z27,z1,z2,z4,z5])],[(0,[z28,z29,z1,z2,z4,z5,z6]),(0,[z0,z1,z30,z2,z4,z5,z6]),(0,[z0,z31,z1,z32,z2,z5,z6]),(0,[z0,z33,z1,z2,z4,z10,z6])],[(0,[z34,z0,z1,z2,z4,z5,z6]),(0,[z35,z0,z1,z2,z4,z5,z6]),(0,[z36,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z37,z24,z5,z6]),(0,[z0,z38,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z39,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z40])],[(0,[z41,z0,z1,z2,z4,z5,z6]),(0,[z42,z0,z1,z2,z4,z5,z6]),(0,[z0,z43,z1,z2,z4,z5,z6]),(0,[z44,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z45,z6]),(0,[z0,z1,z2,z46,z4,z5,z6]),(0,[z21,z0,z27,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z47,z6])],[(0,[z48,z0,z1,z2,z4,z5,z6]),(0,[z0,z49,z1,z2,z4,z5,z6]),(0,[z0,z27,z1,z2,z4,z5,z50]),(0,[z0,z33,z1,z2,z4,z5,z6]),(0,[z51,z0,z1,z2,z4,z5,z6]),(0,[z52,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z53,z0,z1,z2,z4,z5,z6]),(0,[z54,z0,z1,z2,z4,z5,z6]),(0,[z55,z41,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z56,z5,z6]),(0,[z55,z0,z1,z9,z2,z4,z5]),(0,[z0,z57,z1,z2,z4,z5,z6]),(0,[z0,z58,z1,z2,z4,z5,z6])],[(0,[z0,z59,z1,z2,z4,z5,z6]),(0,[z0,z1,z60,z2,z4,z5,z6]),(0,[z61,z0,z1,z2,z4,z5,z6]),(0,[z62,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z63,z2,z4,z5,z6]),(0,[z0,z1,z9,z2,z4,z5,z64]),(0,[z65,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z66,z6])],[(0,[z67,z0,z29,z2,z4,z5,z6]),(0,[z0,z1,z68,z2,z4,z5,z6]),(0,[z0,z27,z1,z69,z2,z4,z5]),(0,[z0,z1,z2,z70,z4,z5,z6]),(1,[z0,z1,z71,z4,z5,z6]),(0,[z0,z1,z2,z4,z72,z5,z6]),(0,[z0,z1,z9,z2,z4,z5,z73]),(0,[z0,z1,z2,z4,z5,z74,z6]),(1,[z0,z27,z1,z2,z75,z5])],[(0,[z76,z0,z1,z2,z4,z5,z6]),(0,[z41,z0,z27,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z77,z6]),(0,[z0,z78,z1,z4,z79,z5,z6]),(0,[z0,z80,z1,z81,z2,z5,z6])],[(0,[z0,z1,z2,z82,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z83,z6]),(0,[z0,z1,z2,z84,z4,z5,z6]),(0,[z0,z85,z1,z9,z2,z4,z5]),(0,[z0,z1,z2,z4,z86,z5,z6]),(0,[z0,z33,z27,z1,z2,z4,z5]),(0,[z51,z0,z27,z1,z2,z4,z5])],[(0,[z87,z0,z1,z2,z4,z5,z6]),(0,[z54,z0,z27,z1,z2,z4,z5]),(0,[z0,z1,z88,z2,z4,z5,z6]),(0,[z89,z0,z1,z9,z2,z4,z5]),(0,[z0,z1,z9,z2,z4,z75,z5]),(0,[z0,z27,z1,z90,z2,z4,z5])],[(0,[z0,z91,z1,z2,z4,z5,z6]),(0,[z92,z0,z1,z2,z4,z5,z6]),(0,[z0,z93,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z94,z4,z5,z6]),(0,[z95,z0,z1,z2,z4,z5,z6]),(0,[z0,z96,z1,z2,z4,z5,z6]),(0,[z97,z0,z1,z2,z4,z5,z6])],[(0,[z98,z0,z1,z2,z4,z5,z6]),(0,[z0,z99,z1,z2,z4,z5,z6]),(0,[z0,z100,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z50,z6,z101])]],
   [[(0,[z41,z0,z1,z2,z4,z102,z6]),(0,[z0,z1,z2,z103,z4,z5,z6]),(0,[z0,z1,z2,z4,z104,z5,z6])],[(0,[z0,z1,z105,z2,z4,z5,z6]),(0,[z0,z1,z32,z2,z4,z5,z6]),(0,[z0,z1,z9,z2,z4,z106,z5]),(0,[z0,z1,z2,z4,z5,z107,z6]),(0,[z108,z0,z1,z2,z4,z5,z109])],[(0,[z0,z1,z2,z4,z110,z5,z6]),(0,[z28,z0,z1,z9,z2,z5,z6]),(0,[z0,z1,z2,z111,z4,z5,z6]),(0,[z112,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z24,z75,z5,z6]),(0,[z0,z100,z1,z2,z4,z113,z6]),(0,[z0,z1,z2,z4,z5,z114,z64]),(0,[z0,z1,z115,z9,z2,z4,z5])],[(0,[z0,z1,z2,z4,z116,z5,z6]),(0,[z92,z0,z27,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z6,z64]),(0,[z0,z117,z1,z2,z4,z5,z6])],[(0,[z0,z27,z85,z1,z2,z4,z5]),(0,[z0,z1,z2,z118,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z119,z6]),(0,[z0,z1,z2,z120,z4,z5,z6]),(0,[z0,z1,z2,z4,z121,z5,z6])],[(0,[z0,z1,z122,z2,z4,z5,z6]),(0,[z0,z29,z1,z9,z2,z4,z5]),(0,[z123,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z124,z5,z6]),(0,[z0,z1,z2,z37,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z19,z6]),(0,[z0,z1,z125,z2,z4,z5,z6])],[(0,[z126,z0,z1,z2,z4,z5,z6]),(0,[z0,z127,z1,z2,z4,z5,z6]),(0,[z0,z128,z1,z2,z4,z5,z6]),(0,[z0,z27,z1,z2,z4,z5,z109])]],
   [[(1,[z0,z1,z2,z4,z5,z129]),(0,[z0,z1,z130,z2,z4,z5,z6]),(0,[z131,z0,z1,z2,z4,z5,z6]),(0,[z132,z0,z1,z2,z4,z5,z6]),(0,[z133,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z134,z2,z4,z5,z6]),(0,[z0,z135,z1,z2,z4,z24,z6]),(0,[z0,z136,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z137,z6])],[(0,[z138,z0,z1,z2,z4,z5,z139]),(0,[z0,z1,z2,z4,z5,z6,z140]),(0,[z0,z1,z2,z4,z5,z141,z6]),(0,[z0,z1,z142,z2,z4,z5,z6])],[(1,[z0,z143,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z144,z6]),(0,[z0,z1,z2,z145,z4,z5,z6]),(0,[z146,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z147,z6]),(0,[z51,z0,z1,z2,z4,z5,z148]),(0,[z0,z1,z90,z2,z4,z5,z6])],[(0,[z54,z55,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z149,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z150,z6]),(0,[z0,z27,z1,z2,z4,z5,z151]),(0,[z0,z152,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z153,z6]),(0,[z0,z128,z27,z1,z2,z4,z5])],[(0,[z0,z1,z2,z4,z5,z6,z154]),(0,[z0,z1,z155,z9,z2,z4,z5]),(0,[z108,z0,z1,z156,z2,z4,z6])],[(0,[z157,z158,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z159,z5,z6]),(0,[z0,z1,z2,z4,z160,z5,z6]),(0,[z0,z161,z1,z2,z4,z5,z6])],[(0,[z8,z0,z1,z2,z4,z5,z162]),(0,[z55,z0,z1,z2,z4,z163,z6]),(0,[z0,z33,z1,z164,z4,z5,z6])]],
   [[(0,[z0,z1,z165,z2,z4,z5,z148])],[(0,[z166,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z167,z5,z6]),(1,[z0,z1,z2,z4,z5,z119]),(1,[z0,z33,z1,z4,z10,z6])],[(0,[z0,z1,z9,z69,z2,z4,z5]),(0,[z92,z138,z0,z1,z2,z4,z5]),(0,[z0,z1,z9,z168,z2,z4,z5]),(0,[z0,z1,z2,z169,z4,z5,z6]),(0,[z0,z1,z2,z4,z170,z5,z6]),(0,[z0,z1,z2,z4,z171,z5,z6]),(0,[z0,z80,z1,z2,z4,z6,z64]),(0,[z0,z172,z1,z2,z4,z5,z6])],[(0,[z67,z0,z1,z2,z173,z5,z6]),(0,[z0,z1,z2,z4,z174,z5,z6]),(0,[z0,z175,z1,z68,z2,z4,z6]),(1,[z0,z176,z1,z2,z4,z5]),(1,[z0,z1,z2,z4,z5,z140]),(0,[z0,z1,z177,z2,z4,z5,z6]),(1,[z0,z80,z1,z2,z6,z64])],[(0,[z0,z1,z2,z2,z4,z5,z6]),(0,[z178,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z179,z2,z4,z5,z6]),(0,[z0,z1,z156,z2,z4,z6,z109])],[(1,[z0,z175,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z24,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z180]),(0,[z0,z1,z2,z4,z5,z6,z181]),(1,[z0,z1,z9,z2,z182,z5]),(0,[z0,z1,z2,z4,z5,z6,z183]),(0,[z0,z184,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z173,z4,z5,z6]),(0,[z0,z1,z2,z185,z4,z5,z6]),(0,[z28,z0,z1,z2,z75,z5,z6]),(0,[z0,z1,z168,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z186]),(0,[z0,z1,z156,z2,z4,z5,z6])],[(1,[z158,z1,z187,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z188,z6]),(0,[z0,z1,z2,z4,z189,z5,z6])]],
   [[(0,[z157,z190,z0,z1,z4,z5,z6]),(0,[z191,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z192,z9,z2,z4,z5]),(0,[z0,z27,z1,z2,z4,z104,z5])],[(0,[z67,z28,z1,z2,z4,z5,z6]),(0,[z0,z143,z1,z68,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z193]),(0,[z0,z1,z194,z2,z4,z5,z6]),(0,[z0,z78,z1,z2,z4,z5,z6]),(0,[z0,z195,z1,z2,z4,z5,z6]),(0,[z0,z27,z1,z2,z196,z4,z5]),(0,[z0,z27,z1,z197,z2,z4,z5])],[(0,[z0,z1,z198,z2,z4,z5,z6]),(0,[z0,z1,z4,z199,z5,z6,z148])],[(0,[z67,z0,z1,z2,z4,z5,z6]),(0,[z200,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z164,z2,z4,z201,z6]),(0,[z0,z1,z2,z4,z5,z202,z6]),(0,[z0,z203,z1,z9,z2,z4,z5]),(0,[z0,z27,z1,z2,z4,z204,z5])],[(1,[z0,z1,z32,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z205,z6])],[(0,[z0,z1,z164,z2,z4,z10,z6])],[(0,[z1,z69,z2,z4,z102,z5,z6]),(0,[z28,z0,z1,z9,z2,z4,z5])],[(0,[z0,z1,z206,z2,z4,z5,z6]),(1,[z0,z1,z2,z207,z4,z5]),(0,[z0,z1,z9,z2,z4,z5,z109]),(0,[z0,z1,z197,z2,z4,z5,z6])]],
   [[(0,[z67,z0,z27,z1,z2,z4,z5]),(0,[z1,z2,z4,z116,z24,z5,z6]),(1,[z0,z208,z1,z2,z4,z5]),(0,[z0,z1,z164,z2,z4,z5,z6]),(0,[z209,z0,z1,z2,z4,z5,z6])],[(1,[z0,z210,z1,z2,z5,z6]),(0,[z190,z55,z0,z2,z4,z5,z6]),(0,[z211,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z9,z2,z5,z183])],[(1,[z0,z1,z212,z2,z5,z6])],[(0,[z213,z0,z1,z2,z37,z5,z6]),(0,[z0,z1,z214,z2,z4,z5,z6]),(0,[z215,z0,z1,z2,z4,z5,z6]),(0,[z216,z0,z1,z2,z4,z5,z6]),(0,[z0,z217,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z218,z5,z6]),(0,[z41,z1,z69,z2,z4,z5,z6])],[],[(1,[z157,z1,z69,z4,z5,z6]),(0,[z0,z1,z2,z4,z4,z5,z6]),(0,[z1,z2,z4,z102,z5,z150,z6]),(0,[z219,z0,z1,z2,z4,z5,z6]),(0,[z0,z220,z1,z2,z4,z5,z6]),(0,[z0,z221,z1,z2,z4,z5,z6])],[(0,[z0,z222,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z223,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z224]),(0,[z0,z18,z1,z2,z4,z5,z17]),(0,[z0,z1,z2,z4,z5,z225,z6]),(0,[z0,z1,z226,z2,z4,z5,z6])],[(0,[z0,z1,z227,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z151,z101]),(0,[z0,z1,z228,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z229,z5,z6]),(1,[z0,z18,z1,z9,z2,z5]),(1,[z0,z1,z20,z2,z5,z6]),(0,[z0,z1,z156,z2,z4,z5,z148])],[(0,[z230,z0,z1,z2,z4,z5,z6]),(0,[z51,z0,z1,z2,z4,z199,z5])],[(1,[z0,z231,z1,z2,z4,z5]),(0,[z0,z231,z1,z68,z2,z4,z5]),(0,[z0,z1,z2,z4,z106,z5,z6]),(0,[z232,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z196,z182,z6]),(0,[z0,z1,z9,z2,z4,z233,z5])],[(0,[z0,z1,z2,z4,z5,z234,z6]),(0,[z0,z1,z2,z4,z5,z235,z6]),(0,[z236,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z237,z6])],[(0,[z0,z238,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z169,z4,z24,z6]),(1,[z0,z100,z2,z4,z113,z6]),(0,[z0,z27,z1,z2,z4,z5,z6])],[(0,[z239,z0,z1,z2,z4,z5,z6]),(0,[z190,z0,z1,z2,z4,z5,z6]),(0,[z240,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z241,z2,z4,z5,z6]),(0,[z0,z78,z1,z81,z4,z5,z6]),(0,[z55,z0,z2,z4,z5,z163,z6]),(0,[z0,z1,z2,z4,z5,z6,z101]),(0,[z0,z1,z2,z4,z242,z5,z6]),(0,[z0,z243,z1,z9,z2,z4,z5]),(0,[z0,z27,z1,z9,z2,z5,z6]),(1,[z0,z1,z2,z4,z104,z109])]],
   [[(0,[z0,z1,z2,z244,z4,z5,z6]),(1,[z0,z18,z243,z1,z5,z6]),(0,[z0,z1,z245,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z5,z205]),(0,[z0,z1,z2,z4,z246,z5,z6]),(0,[z0,z1,z165,z2,z4,z199,z5]),(1,[z0,z1,z247,z2,z4,z5])],[(0,[z0,z1,z2,z4,z5,z129,z6]),(0,[z213,z0,z1,z2,z4,z5,z6]),(0,[z92,z0,z31,z2,z4,z5,z6]),(0,[z248,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z249,z2,z4,z5,z6]),(0,[z0,z1,z9,z2,z196,z4,z5])],[(0,[z0,z250,z1,z2,z4,z5,z6]),(0,[z0,z251,z1,z2,z4,z223,z5]),(0,[z0,z1,z252,z2,z4,z5,z6]),(0,[z0,z253,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z5,z254]),(0,[z0,z1,z4,z201,z5,z10,z6]),(0,[z0,z27,z27,z1,z2,z4,z5])],[(0,[z213,z0,z1,z2,z223,z5,z6]),(0,[z213,z0,z1,z9,z2,z5,z6]),(0,[z190,z0,z27,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z255,z6]),(0,[z0,z1,z2,z4,z5,z6,z256]),(0,[z257,z1,z2,z4,z5,z10,z6]),(0,[z0,z258,z1,z2,z4,z5,z64])],[(0,[z259,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z9,z2,z24,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z260]),(1,[z0,z1,z2,z4,z5,z114]),(0,[z0,z1,z9,z2,z5,z6,z183])],[(0,[z0,z261,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z187,z4,z5,z6]),(0,[z0,z1,z262,z2,z4,z5,z6]),(0,[z0,z1,z9,z2,z263,z4,z5]),(0,[z0,z1,z2,z264,z4,z5,z6])],[(0,[z213,z0,z27,z1,z2,z4,z5]),(0,[z257,z0,z1,z2,z4,z5,z6])],[(0,[z0,z231,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z265,z2,z4,z5,z6])],[(0,[z266,z0,z1,z2,z4,z5,z6]),(0,[z0,z100,z2,z4,z113,z5,z6])],[(0,[z267,z0,z1,z2,z4,z5,z6]),(0,[z268,z0,z1,z2,z4,z5,z6])],[(0,[z158,z41,z1,z2,z4,z5,z6]),(0,[z0,z27,z1,z2,z37,z4,z5]),(0,[z0,z1,z2,z4,z5,z6,z269]),(0,[z0,z1,z270,z2,z4,z5,z6]),(0,[z0,z271,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z272,z5,z6])],[(0,[z12,z0,z68,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z273,z5,z6]),(0,[z0,z1,z2,z207,z4,z106,z5]),(0,[z0,z274,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z275,z5,z6]),(0,[z0,z1,z2,z4,z75,z5,z6]),(0,[z0,z1,z2,z276,z4,z5,z6]),(0,[z0,z277,z1,z2,z4,z5,z6])],[(0,[z278,z0,z1,z2,z4,z5,z6]),(0,[z279,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z280,z6])],[(0,[z0,z1,z2,z4,z281,z5,z6]),(0,[z0,z282,z1,z2,z4,z5,z6]),(0,[z283,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z182,z5,z6])],[(1,[z0,z284,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z6,z285]),(0,[z286,z0,z1,z2,z4,z5,z6]),(0,[z268,z0,z27,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z287,z6])]],
   [[(0,[z0,z1,z2,z4,z288,z5,z6]),(0,[z0,z27,z1,z2,z4,z5,z148])],[(0,[z157,z0,z78,z1,z4,z5,z6]),(0,[z54,z1,z2,z4,z102,z5,z6]),(0,[z1,z2,z4,z5,z151,z6,z139]),(0,[z0,z168,z2,z4,z113,z5,z6]),(0,[z0,z289,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z290,z6]),(0,[z0,z1,z2,z196,z4,z6,z64]),(0,[z291,z0,z1,z9,z2,z4,z5]),(0,[z0,z1,z2,z4,z292,z5,z6])],[(0,[z293,z0,z1,z2,z4,z5,z6])],[(0,[z0,z18,z243,z1,z2,z5,z6]),(0,[z0,z1,z9,z2,z4,z275,z5]),(0,[z0,z27,z1,z2,z75,z5,z6])],[(0,[z158,z1,z2,z187,z4,z5,z6]),(0,[z213,z0,z1,z2,z4,z5,z294]),(0,[z190,z0,z1,z81,z4,z5,z6]),(0,[z0,z1,z156,z2,z4,z104,z5])],[(0,[z295,z0,z1,z2,z4,z5,z6]),(0,[z0,z296,z1,z2,z4,z5,z6]),(0,[z268,z0,z31,z1,z2,z4,z5]),(0,[z0,z1,z2,z297,z4,z5,z6]),(0,[z298,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z299,z2,z4,z5,z6]),(0,[z0,z1,z9,z2,z4,z5,z6]),(0,[z108,z0,z1,z9,z2,z4,z5]),(0,[z0,z1,z300,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z301,z6]),(0,[z0,z1,z2,z4,z5,z302,z6]),(0,[z108,z0,z1,z165,z2,z4,z5]),(1,[z51,z0,z1,z4,z199,z5])],[(0,[z213,z0,z1,z2,z75,z5,z6]),(0,[z0,z303,z1,z2,z4,z5,z6])]],
   [[(0,[z304,z0,z1,z2,z4,z5,z6]),(0,[z305,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z306,z6]),(0,[z0,z1,z2,z4,z5,z6,z307]),(0,[z308,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z309,z5,z6,z148]),(0,[z0,z1,z310,z2,z4,z5,z6]),(0,[z0,z1,z311,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z151,z6]),(1,[z215,z1,z2,z4,z5,z6]),(0,[z8,z0,z1,z2,z4,z5,z140]),(0,[z0,z2,z4,z5,z312,z10,z6]),(0,[z0,z27,z1,z2,z4,z4,z5])],[(0,[z28,z8,z0,z1,z2,z5,z6]),(1,[z0,z1,z165,z4,z5,z148]),(1,[z0,z27,z1,z9,z2,z5]),(0,[z0,z1,z2,z4,z313,z5,z6])],[(0,[z0,z1,z314,z2,z4,z5,z6]),(0,[z315,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z165,z4,z5,z6,z148]),(0,[z0,z27,z1,z9,z2,z4,z5]),(0,[z0,z316,z1,z2,z4,z5,z6])],[(0,[z317,z0,z1,z2,z4,z5,z6]),(0,[z0,z318,z1,z2,z4,z5,z6]),(0,[z0,z243,z1,z81,z2,z5,z6]),(0,[z0,z1,z2,z4,z319,z5,z6]),(0,[z0,z27,z1,z165,z2,z4,z5]),(0,[z0,z320,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z321,z6])],[(0,[z158,z0,z78,z1,z4,z5,z6]),(0,[z268,z92,z0,z1,z2,z4,z5]),(0,[z0,z80,z1,z2,z196,z5,z6]),(0,[z0,z1,z2,z182,z5,z6,z64]),(0,[z305,z0,z27,z1,z2,z4,z5])],[(0,[z0,z1,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z113,z5,z163,z6]),(0,[z0,z33,z1,z4,z5,z10,z6]),(0,[z0,z322,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z114,z6]),(0,[z0,z1,z2,z4,z5,z6,z323])],[(0,[z0,z1,z2,z4,z5,z324,z6]),(0,[z157,z0,z1,z187,z4,z5,z6]),(0,[z0,z1,z2,z4,z325,z5,z6]),(0,[z0,z1,z2,z326,z4,z5,z6]),(1,[z0,z327,z1,z4,z5,z6]),(0,[z0,z1,z2,z328,z4,z5,z6]),(0,[z0,z1,z329,z2,z4,z5,z6])]],
   [[(0,[z0,z27,z100,z1,z2,z4,z5]),(0,[z330,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z50,z6]),(0,[z0,z1,z179,z2,z5,z6,z148])],[(1,[z0,z1,z2,z173,z5,z6]),(0,[z0,z1,z2,z331,z4,z5,z6]),(0,[z55,z0,z1,z2,z196,z4,z6]),(0,[z0,z1,z2,z4,z5,z332,z6]),(0,[z0,z1,z2,z4,z333,z5,z6]),(0,[z0,z1,z2,z4,z309,z5,z6]),(0,[z0,z1,z2,z4,z182,z5,z334])],[(0,[z0,z210,z1,z2,z4,z5,z6]),(0,[z0,z335,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z336,z5,z6]),(0,[z0,z337,z1,z2,z4,z5,z6]),(0,[z0,z1,z9,z2,z4,z5,z50])],[(0,[z338,z0,z1,z2,z4,z5,z6])],[(0,[z29,z1,z68,z2,z4,z5,z6]),(0,[z339,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z30,z2,z5,z6]),(0,[z0,z31,z1,z2,z4,z5,z101]),(0,[z0,z1,z340,z2,z4,z5,z6]),(0,[z0,z341,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z201,z5,z6])],[],[(0,[z0,z342,z1,z68,z2,z5,z6]),(0,[z0,z1,z2,z4,z343,z5,z6]),(0,[z0,z1,z2,z4,z5,z151,z50]),(0,[z0,z1,z2,z4,z5,z6,z344]),(0,[z0,z345,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z346]),(1,[z0,z258,z1,z2,z4,z5]),(0,[z36,z0,z1,z9,z2,z4,z5])],[(0,[z41,z0,z1,z9,z2,z4,z5])]],
   [[(0,[z268,z1,z2,z4,z5,z151,z6]),(0,[z0,z1,z2,z4,z347,z5,z6]),(0,[z0,z33,z1,z9,z2,z4,z5]),(0,[z0,z1,z9,z2,z4,z5,z148]),(0,[z51,z0,z1,z4,z199,z5,z6]),(0,[z51,z0,z1,z9,z2,z4,z5])],[(1,[z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z348,z4,z5,z6]),(0,[z1,z69,z2,z187,z4,z5,z6]),(1,[z28,z1,z2,z223,z5,z6]),(0,[z54,z0,z1,z9,z2,z4,z5]),(0,[z0,z349,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z350,z5,z6])],[(0,[z0,z1,z2,z4,z351,z5,z6]),(0,[z0,z1,z2,z4,z352,z5,z6]),(0,[z0,z27,z1,z2,z4,z201,z5]),(0,[z65,z0,z1,z9,z2,z4,z5])],[(0,[z0,z1,z68,z9,z2,z4,z5]),(0,[z0,z27,z1,z2,z187,z4,z5]),(1,[z28,z0,z1,z9,z2,z5])],[(0,[z0,z1,z353,z2,z4,z5,z6]),(0,[z0,z354,z1,z2,z4,z5,z6]),(0,[z268,z0,z1,z2,z4,z5,z151]),(0,[z0,z1,z247,z2,z4,z182,z5])],[(1,[z268,z1,z2,z4,z5,z151]),(0,[z0,z1,z2,z4,z355,z5,z6]),(0,[z0,z1,z356,z2,z4,z5,z6]),(0,[z0,z1,z9,z2,z182,z5,z6]),(0,[z0,z1,z2,z75,z5,z6,z183])],[(0,[z0,z27,z29,z1,z2,z4,z5]),(0,[z0,z27,z1,z2,z4,z5,z150]),(1,[z0,z27,z1,z2,z4,z5]),(0,[z0,z27,z1,z2,z4,z5,z357])],[(0,[z190,z158,z0,z1,z4,z5,z6]),(0,[z0,z1,z2,z358,z4,z5,z6]),(0,[z55,z0,z168,z2,z4,z5,z6]),(0,[z92,z0,z1,z9,z2,z4,z5]),(0,[z0,z1,z2,z4,z359,z5,z6]),(0,[z0,z1,z2,z360,z4,z5,z6])]],
   [[(0,[z29,z1,z2,z37,z4,z5,z6]),(0,[z0,z1,z2,z4,z361,z5,z6]),(0,[z0,z100,z1,z9,z2,z4,z5]),(0,[z0,z1,z164,z4,z201,z5,z6]),(0,[z0,z27,z1,z2,z4,z199,z5])],[(1,[z0,z1,z2,z169,z4,z6]),(0,[z0,z1,z9,z2,z4,z4,z5]),(0,[z0,z27,z1,z2,z4,z362,z5])],[(0,[z67,z0,z1,z2,z363,z5,z6]),(0,[z0,z1,z2,z4,z364,z5,z6]),(0,[z0,z1,z2,z4,z5,z365,z6]),(0,[z0,z1,z2,z4,z366,z5,z6]),(0,[z0,z78,z1,z168,z4,z5,z6]),(0,[z0,z27,z1,z2,z4,z113,z5]),(0,[z0,z367,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z368,z6]),(0,[z0,z1,z2,z4,z5,z6,z369])],[(0,[z0,z1,z9,z165,z2,z4,z5]),(0,[z0,z117,z1,z9,z2,z4,z5])],[(0,[z0,z1,z23,z2,z37,z5,z6]),(1,[z0,z1,z179,z2,z5,z6])],[(0,[z0,z1,z2,z4,z370,z5,z6]),(0,[z0,z1,z2,z371,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z372,z6])],[(0,[z373,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z9,z2,z4,z5,z151]),(0,[z0,z1,z2,z4,z5,z6,z374]),(0,[z0,z1,z375,z2,z4,z5,z6])]],
   [[(0,[z190,z0,z2,z4,z113,z5,z6]),(0,[z55,z0,z100,z2,z4,z5,z6])],[(0,[z0,z27,z1,z2,z4,z102,z5]),(0,[z0,z1,z2,z4,z5,z6,z376]),(0,[z0,z18,z1,z2,z4,z5,z254])],[],[(0,[z0,z1,z2,z4,z5,z6,z377]),(0,[z378,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z10,z6]),(0,[z0,z1,z2,z4,z5,z6,z379]),(0,[z380,z0,z1,z2,z4,z5,z6])],[(0,[z381,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z382,z2,z4,z5,z6]),(0,[z0,z1,z383,z2,z4,z5,z6]),(0,[z0,z168,z2,z4,z79,z5,z6]),(0,[z0,z1,z2,z4,z384,z5,z6]),(0,[z0,z385,z1,z2,z4,z5,z6]),(1,[z0,z1,z164,z4,z201,z6]),(0,[z0,z1,z212,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z109])],[(0,[z0,z1,z2,z4,z363,z5,z6]),(0,[z0,z1,z2,z4,z386,z5,z6]),(0,[z0,z1,z2,z387,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z388])],[(0,[z0,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z5,z6]),(0,[z389,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z390,z6]),(0,[z0,z1,z391,z2,z4,z5,z6]),(0,[z0,z80,z100,z1,z2,z4,z6]),(0,[z0,z1,z392,z2,z4,z5,z6])],[(1,[z0,z222,z1,z4,z5,z6]),(0,[z12,z0,z29,z2,z4,z5,z6]),(0,[z0,z393,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z394,z6])]],
   [[(0,[z0,z1,z2,z395,z4,z5,z6]),(0,[z396,z0,z1,z2,z4,z5,z6]),(0,[z397,z0,z1,z2,z4,z5,z6]),(0,[z398,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z204,z5,z6])],[(0,[z157,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z399,z2,z4,z5,z6]),(0,[z0,z27,z1,z2,z4,z5,z163])],[(0,[z67,z12,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z400,z5,z6]),(0,[z401,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z30,z2,z5,z6,z139]),(0,[z0,z1,z9,z2,z4,z201,z5])],[(0,[z0,z402,z1,z2,z4,z5,z6]),(0,[z403,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z404,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z405]),(0,[z0,z1,z2,z4,z406,z5,z6]),(0,[z0,z1,z23,z2,z4,z5,z6]),(0,[z407,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z9,z2,z4,z104,z5])],[(0,[z0,z1,z2,z4,z408,z5,z6]),(0,[z0,z1,z2,z4,z5,z162,z6]),(0,[z0,z1,z2,z4,z409,z5,z6]),(0,[z0,z31,z1,z2,z4,z5,z6]),(0,[z0,z1,z410,z2,z4,z5,z6])],[(0,[z0,z1,z23,z2,z223,z5,z6]),(0,[z411,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z23,z9,z2,z5,z6]),(0,[z398,z0,z27,z1,z2,z4,z5])],[(0,[z157,z0,z27,z1,z2,z4,z5]),(0,[z0,z100,z1,z2,z196,z4,z6]),(0,[z0,z31,z2,z4,z5,z50,z6]),(0,[z0,z1,z2,z4,z5,z412,z6]),(0,[z0,z1,z413,z2,z4,z5,z6])],[(0,[z414,z0,z1,z2,z4,z5,z6]),(0,[z28,z1,z2,z4,z223,z5,z6]),(0,[z0,z415,z1,z2,z4,z5,z6]),(0,[z190,z0,z1,z168,z4,z5,z6]),(0,[z0,z100,z1,z2,z4,z163,z6]),(0,[z0,z1,z2,z4,z416,z5,z6]),(0,[z0,z1,z156,z9,z2,z4,z5])]],
   [[(0,[z0,z1,z2,z4,z417,z5,z6]),(0,[z0,z1,z418,z2,z4,z5,z6]),(0,[z28,z0,z85,z1,z2,z5,z6]),(0,[z0,z419,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z19,z10,z6])],[(0,[z0,z1,z2,z4,z420,z5,z6]),(0,[z268,z138,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z421,z4,z5,z6]),(0,[z190,z0,z243,z1,z4,z5,z6]),(0,[z0,z31,z27,z1,z2,z4,z5]),(0,[z422,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z423,z2,z4,z5,z6]),(0,[z0,z78,z1,z9,z2,z4,z5]),(0,[z0,z27,z1,z2,z4,z24,z5]),(0,[z0,z424,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z425,z4,z5,z6])],[(0,[z426,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z427,z6]),(0,[z428,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z81,z2,z4,z5,z6]),(0,[z0,z429,z1,z2,z4,z106,z5]),(0,[z430,z0,z1,z2,z4,z5,z6]),(0,[z0,z431,z1,z2,z4,z5,z6])],[(0,[z67,z0,z1,z9,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z6,z432]),(0,[z138,z0,z31,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z433,z5,z6]),(0,[z0,z1,z434,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z435,z5,z6]),(0,[z436,z0,z1,z2,z4,z5,z6])],[(0,[z158,z0,z1,z2,z4,z5,z6]),(0,[z437,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z438,z6]),(0,[z0,z1,z2,z4,z439,z5,z6]),(0,[z0,z80,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z440,z5,z6]),(0,[z8,z0,z1,z2,z24,z5,z6])],[(0,[z0,z284,z1,z2,z4,z5,z6]),(0,[z0,z441,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z442,z10]),(0,[z0,z80,z1,z2,z4,z182,z6]),(0,[z0,z258,z1,z2,z4,z5,z6])]],
   [[(0,[z443,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z444,z2,z4,z5,z6]),(0,[z445,z0,z1,z2,z4,z5,z6]),(1,[z213,z0,z1,z9,z2,z5]),(0,[z0,z1,z2,z4,z5,z446,z6]),(0,[z0,z1,z81,z2,z106,z5,z6]),(0,[z0,z1,z2,z207,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z312,z6]),(0,[z447,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z448]),(0,[z0,z1,z9,z2,z4,z102,z5]),(0,[z0,z27,z78,z1,z2,z4,z5]),(0,[z0,z1,z2,z449,z4,z5,z6]),(0,[z0,z31,z1,z2,z4,z5,z50]),(0,[z0,z1,z164,z9,z2,z4,z5]),(0,[z0,z1,z2,z196,z182,z5,z6])],[(0,[z158,z0,z27,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z450,z5,z6]),(0,[z0,z27,z1,z2,z4,z5,z139]),(0,[z0,z1,z2,z4,z451,z5,z6]),(0,[z0,z1,z2,z4,z452,z5,z6]),(0,[z0,z80,z27,z1,z2,z4,z5]),(0,[z108,z0,z1,z156,z2,z4,z5])],[(1,[z54,z1,z2,z4,z102,z6]),(0,[z0,z1,z2,z4,z5,z453,z6]),(0,[z0,z1,z2,z4,z454,z5,z6])],[(0,[z0,z1,z455,z2,z4,z5,z6]),(1,[z0,z1,z2,z309,z5,z6])],[(0,[z0,z456,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z457,z6]),(0,[z0,z1,z2,z458,z4,z5,z6]),(0,[z0,z1,z2,z459,z4,z5,z6]),(0,[z0,z460,z1,z2,z4,z5,z6]),(0,[z443,z0,z27,z1,z2,z4,z5])],[(0,[z67,z0,z1,z2,z4,z5,z461]),(1,[z0,z251,z1,z2,z4,z5]),(0,[z213,z1,z2,z37,z4,z5,z6]),(1,[z0,z80,z1,z9,z2,z5]),(0,[z0,z1,z2,z182,z75,z5,z6])],[(0,[z0,z1,z462,z2,z4,z5,z6]),(0,[z463,z0,z1,z2,z4,z5,z6]),(0,[z0,z33,z1,z2,z4,z5,z464]),(1,[z465,z0,z2,z4,z5,z6]),(0,[z0,z466,z1,z2,z4,z5,z6]),(0,[z0,z221,z1,z9,z2,z4,z5])]],
   [[(0,[z0,z1,z2,z4,z113,z5,z6]),(0,[z0,z1,z467,z2,z4,z5,z6]),(0,[z0,z27,z1,z156,z2,z4,z5])],[(0,[z0,z468,z1,z2,z4,z5,z6]),(0,[z0,z27,z1,z23,z2,z4,z5]),(0,[z0,z1,z23,z2,z75,z5,z6]),(0,[z0,z1,z9,z2,z4,z5,z163]),(0,[z0,z1,z469,z2,z4,z5,z6])],[(0,[z0,z470,z1,z2,z4,z5,z6]),(0,[z0,z1,z471,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z472,z5,z6])],[(0,[z0,z33,z1,z2,z4,z5,z205]),(1,[z0,z2,z4,z5,z312,z6])],[(0,[z0,z1,z2,z4,z5,z6,z473]),(0,[z0,z1,z2,z4,z474,z5,z6]),(0,[z0,z1,z156,z2,z4,z199,z5]),(0,[z0,z1,z475,z2,z4,z5,z6])],[(0,[z0,z176,z1,z68,z2,z4,z5]),(0,[z0,z1,z2,z4,z476,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z477]),(0,[z0,z1,z478,z2,z4,z5,z6])],[(0,[z479,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z71,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z480,z5,z6]),(0,[z0,z1,z2,z4,z5,z148,z109])],[(1,[z12,z29,z2,z4,z5,z6]),(0,[z268,z0,z1,z2,z4,z5,z139]),(0,[z190,z0,z1,z9,z2,z4,z5]),(0,[z481,z0,z1,z2,z4,z5,z6]),(0,[z8,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z71,z4,z24,z5,z6]),(0,[z0,z1,z2,z4,z482,z5,z6])]],
   [[(0,[z0,z1,z483,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z484,z5,z6]),(0,[z0,z1,z485,z2,z4,z5,z6]),(0,[z0,z1,z486,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z487]),(0,[z0,z1,z488,z2,z4,z5,z6]),(0,[z0,z1,z489,z2,z4,z5,z6]),(0,[z0,z1,z81,z2,z75,z5,z6])],[(0,[z213,z0,z1,z9,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z6,z6]),(0,[z0,z1,z2,z4,z490,z5,z6]),(0,[z0,z1,z9,z2,z4,z24,z5]),(0,[z0,z1,z81,z4,z106,z5,z6]),(0,[z51,z0,z1,z165,z4,z5,z6]),(0,[z0,z1,z2,z4,z491,z5,z6]),(0,[z0,z1,z2,z4,z199,z5,z109])],[(0,[z0,z1,z2,z492,z4,z5,z6]),(0,[z138,z0,z1,z2,z4,z5,z151]),(0,[z190,z0,z2,z4,z79,z5,z6]),(0,[z0,z1,z2,z4,z493,z5,z6]),(0,[z0,z1,z81,z2,z182,z5,z6])],[(0,[z0,z175,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z494]),(0,[z41,z0,z1,z2,z4,z150,z6]),(0,[z41,z1,z2,z4,z5,z150,z6]),(0,[z8,z0,z27,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z495,z5,z6])],[(0,[z0,z1,z2,z496,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z497]),(0,[z498,z0,z1,z2,z4,z5,z6])],[(0,[z0,z499,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z500]),(0,[z0,z1,z9,z2,z37,z4,z5]),(0,[z54,z0,z1,z2,z4,z150,z6]),(0,[z0,z1,z501,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z502,z5,z6])],[(0,[z0,z222,z1,z68,z4,z5,z6]),(0,[z0,z503,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z504]),(0,[z55,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z505,z5,z6])]],
   [[(0,[z0,z506,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z507,z4,z5,z6])],[(0,[z0,z1,z508,z2,z4,z5,z6])],[(0,[z0,z509,z1,z2,z4,z5,z6]),(0,[z0,z1,z9,z2,z4,z5,z139]),(0,[z0,z208,z1,z2,z4,z5,z6]),(0,[z55,z0,z1,z2,z4,z113,z6]),(0,[z0,z1,z2,z4,z5,z6,z510])],[(0,[z268,z0,z1,z9,z2,z4,z5]),(0,[z92,z0,z1,z2,z4,z5,z101]),(0,[z511,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z69,z2,z4,z5,z6]),(1,[z0,z135,z1,z2,z4,z6]),(0,[z55,z0,z27,z1,z2,z4,z5]),(0,[z92,z0,z2,z4,z5,z6,z101]),(0,[z0,z512,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z513,z5,z6]),(0,[z514,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z515,z6]),(0,[z0,z1,z2,z4,z5,z516,z6]),(0,[z0,z1,z2,z4,z5,z6,z517]),(0,[z0,z1,z518,z2,z4,z5,z6]),(0,[z0,z80,z1,z2,z5,z6,z64]),(0,[z108,z0,z1,z2,z4,z104,z6])],[(0,[z519,z0,z1,z2,z4,z5,z6]),(0,[z158,z0,z1,z187,z4,z5,z6]),(0,[z0,z251,z1,z2,z4,z5,z6]),(0,[z0,z243,z78,z1,z4,z5,z6]),(0,[z0,z520,z1,z2,z4,z5,z6])],[(0,[z157,z1,z69,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z521,z6]),(0,[z522,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z384,z5,z6]),(0,[z523,z0,z1,z2,z4,z5,z6]),(0,[z0,z509,z27,z1,z2,z4,z5])]],
   [[(1,[z0,z1,z2,z363,z5,z6]),(0,[z0,z1,z524,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z525,z5,z6])],[(0,[z0,z1,z115,z2,z4,z5,z6]),(0,[z0,z526,z1,z2,z4,z5,z6]),(0,[z0,z1,z527,z2,z4,z5,z6]),(1,[z0,z1,z23,z9,z2,z5])],[(1,[z0,z342,z1,z2,z5,z6]),(0,[z0,z1,z2,z528,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z529]),(0,[z0,z1,z2,z4,z5,z6,z530]),(0,[z0,z1,z2,z4,z5,z531,z6]),(0,[z0,z27,z1,z2,z4,z75,z5]),(0,[z532,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z533,z4,z5,z6])],[(0,[z534,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z535,z6]),(0,[z0,z1,z2,z4,z5,z6,z536]),(0,[z537,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z538,z4,z5,z6])],[(1,[z0,z78,z168,z4,z5,z6]),(0,[z539,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z540,z5,z6]),(0,[z0,z27,z1,z2,z4,z182,z5])],[(0,[z0,z29,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z294]),(0,[z0,z1,z2,z4,z5,z50,z139]),(0,[z0,z85,z2,z4,z24,z5,z6]),(0,[z0,z1,z2,z4,z541,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z148]),(0,[z0,z1,z2,z4,z5,z6,z334])],[(0,[z542,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z543,z6]),(0,[z55,z0,z80,z1,z2,z4,z6]),(0,[z544,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z9,z9,z2,z4,z5]),(0,[z545,z0,z1,z2,z4,z5,z6])],[(0,[z67,z1,z68,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z546,z5,z6]),(1,[z0,z1,z2,z4,z5,z442]),(0,[z0,z27,z1,z300,z2,z4,z5]),(0,[z0,z1,z2,z547,z4,z5,z6])]],
   [[(0,[z0,z548,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z549,z4,z5,z6]),(0,[z0,z1,z2,z4,z550,z5,z6]),(0,[z0,z18,z1,z2,z182,z5,z6])],[(0,[z551,z0,z1,z2,z4,z5,z6]),(0,[z213,z0,z85,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z552,z5,z6]),(0,[z553,z0,z1,z2,z4,z5,z6]),(0,[z554,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z555,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z556,z6]),(0,[z0,z1,z2,z4,z5,z557,z6])],[(0,[z0,z1,z2,z4,z5,z558,z6]),(0,[z0,z1,z2,z24,z223,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z559]),(0,[z545,z0,z27,z1,z2,z4,z5])],[(0,[z0,z1,z2,z4,z560,z5,z6]),(0,[z561,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z562,z2,z4,z5,z6]),(0,[z563,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z564,z2,z4,z5,z6]),(0,[z0,z1,z20,z2,z4,z5,z6]),(0,[z0,z1,z2,z196,z4,z5,z6]),(0,[z0,z1,z2,z4,z565,z5,z6])],[(1,[z8,z0,z23,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z566])],[(0,[z8,z213,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z567,z6]),(0,[z0,z1,z2,z4,z5,z568,z6]),(0,[z0,z1,z2,z196,z4,z182,z6])],[(0,[z28,z0,z1,z2,z37,z5,z6]),(1,[z0,z1,z2,z4,z5,z294]),(0,[z0,z1,z2,z4,z5,z569,z6]),(0,[z0,z33,z1,z2,z4,z201,z6]),(0,[z0,z1,z2,z4,z5,z570,z6]),(1,[z0,z1,z2,z4,z5,z334]),(0,[z0,z1,z2,z4,z233,z5,z6]),(0,[z571,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z572,z5,z6]),(1,[z0,z1,z455,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z573,z6]),(0,[z0,z27,z1,z2,z4,z5,z183])],[(0,[z0,z1,z2,z4,z5,z574,z6]),(0,[z0,z1,z2,z4,z5,z575,z6]),(0,[z0,z1,z576,z2,z4,z223,z5]),(1,[z213,z1,z2,z37,z5,z6]),(0,[z577,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z357,z6])],[(1,[z0,z1,z576,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z578,z6]),(0,[z0,z1,z579,z2,z4,z5,z6]),(0,[z0,z1,z212,z2,z5,z6,z109])],[(0,[z67,z1,z2,z37,z4,z5,z6]),(0,[z0,z1,z2,z4,z580,z5,z6]),(0,[z0,z1,z2,z4,z79,z5,z6])],[(0,[z138,z0,z1,z2,z4,z5,z6]),(0,[z8,z0,z23,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z581]),(1,[z41,z1,z2,z4,z150,z6]),(0,[z0,z1,z2,z4,z5,z582,z6]),(0,[z0,z18,z80,z1,z2,z5,z6]),(0,[z583,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z9,z2,z187,z4,z5]),(0,[z54,z41,z1,z2,z4,z5,z6]),(0,[z0,z584,z1,z2,z4,z5,z6]),(0,[z0,z1,z585,z2,z4,z5,z6]),(0,[z586,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z102,z5,z6]),(0,[z0,z1,z2,z587,z4,z5,z6]),(0,[z0,z27,z1,z168,z2,z4,z5]),(0,[z0,z1,z192,z2,z4,z5,z6]),(0,[z588,z0,z1,z2,z4,z5,z6]),(1,[z92,z0,z2,z4,z5,z101]),(1,[z0,z1,z81,z106,z5,z6])]],
   [[(0,[z589,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z590,z6]),(0,[z591,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z592]),(0,[z0,z1,z2,z4,z199,z5,z6])],[(0,[z593,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z9,z2,z4,z5,z150]),(0,[z138,z0,z27,z1,z2,z4,z5]),(0,[z0,z27,z243,z1,z2,z4,z5])],[(0,[z0,z1,z2,z4,z5,z6,z461]),(0,[z157,z0,z1,z69,z4,z5,z6]),(0,[z0,z594,z1,z2,z4,z5,z6]),(0,[z0,z327,z1,z2,z4,z5,z6]),(0,[z595,z0,z1,z2,z4,z5,z6]),(0,[z0,z31,z1,z2,z384,z5,z6]),(0,[z0,z1,z2,z4,z596,z5,z6]),(0,[z0,z597,z1,z2,z4,z5,z6]),(0,[z0,z1,z165,z2,z4,z5,z6]),(1,[z0,z1,z9,z2,z4,z5]),(0,[z0,z203,z1,z2,z4,z5,z6])],[(0,[z0,z284,z1,z68,z2,z4,z6]),(0,[z0,z598,z1,z2,z4,z5,z6]),(0,[z0,z327,z1,z4,z24,z5,z6]),(0,[z0,z1,z2,z4,z5,z599,z6]),(0,[z0,z1,z9,z2,z4,z199,z5]),(0,[z0,z1,z2,z4,z104,z6,z109])],[(0,[z0,z1,z9,z2,z4,z182,z5])],[(0,[z600,z0,z1,z2,z4,z5,z6]),(0,[z28,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z139,z101]),(0,[z0,z1,z9,z2,z4,z113,z5]),(0,[z0,z1,z601,z2,z4,z5,z6])],[(0,[z0,z602,z1,z2,z4,z5,z6])],[(0,[z28,z0,z1,z2,z223,z5,z6]),(0,[z54,z0,z1,z2,z4,z102,z6]),(0,[z0,z603,z1,z2,z4,z5,z6]),(0,[z0,z429,z1,z2,z4,z5,z6]),(0,[z0,z597,z27,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z362,z5,z6]),(0,[z0,z604,z1,z2,z4,z5,z6])]],
   [[(0,[z605,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z81,z9,z2,z5,z6]),(0,[z606,z0,z1,z2,z4,z5,z6])],[(0,[z0,z342,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z607,z5,z6]),(0,[z0,z27,z1,z2,z4,z223,z5]),(0,[z608,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z609,z4,z5,z6]),(0,[z0,z610,z1,z2,z4,z5,z6]),(0,[z611,z0,z1,z2,z4,z5,z6]),(0,[z0,z612,z1,z2,z4,z5,z6])],[(0,[z613,z0,z1,z2,z4,z5,z6]),(0,[z28,z0,z27,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z614,z6]),(0,[z615,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z482,z5,z6]),(0,[z0,z1,z2,z4,z616,z5,z6]),(0,[z0,z80,z1,z9,z2,z5,z6])],[(0,[z617,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z618]),(1,[z209,z0,z1,z2,z4,z5])],[(1,[z0,z1,z2,z4,z5,z461]),(0,[z0,z1,z2,z4,z5,z6,z619]),(0,[z0,z620,z1,z2,z4,z5,z6]),(1,[z55,z0,z2,z4,z163,z6]),(0,[z621,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z622,z5,z6]),(1,[z0,z1,z2,z490,z5,z6]),(0,[z0,z1,z2,z4,z623,z5,z6]),(0,[z0,z1,z624,z2,z4,z5,z6])],[(0,[z158,z0,z1,z69,z4,z5,z6]),(0,[z158,z1,z2,z4,z102,z5,z6])],[(0,[z67,z0,z68,z2,z4,z5,z6]),(0,[z12,z29,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z625,z5,z6]),(0,[z0,z1,z2,z4,z5,z626,z6]),(0,[z627,z0,z1,z2,z4,z5,z6]),(0,[z0,z27,z1,z81,z2,z4,z5])]],
   [[(0,[z0,z1,z2,z4,z628,z5,z6]),(0,[z92,z0,z1,z2,z4,z5,z50]),(0,[z0,z1,z2,z4,z5,z254,z6]),(0,[z0,z1,z9,z2,z4,z5,z183])],[(0,[z0,z27,z1,z164,z2,z4,z5])],[(0,[z67,z0,z1,z2,z4,z5,z129]),(0,[z0,z1,z629,z2,z4,z5,z6]),(0,[z215,z1,z2,z4,z24,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z630]),(0,[z0,z27,z1,z2,z4,z5,z101]),(0,[z0,z631,z1,z2,z4,z5,z6])],[(0,[z632,z0,z1,z2,z4,z5,z6]),(0,[z209,z0,z1,z2,z4,z5,z10]),(0,[z633,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z634])],[(0,[z0,z1,z2,z635,z4,z5,z6]),(0,[z0,z1,z2,z4,z636,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z637]),(0,[z190,z0,z1,z4,z79,z5,z6]),(1,[z0,z85,z2,z24,z5,z6]),(0,[z0,z85,z1,z2,z24,z5,z6]),(0,[z0,z1,z2,z4,z638,z5,z6])],[(0,[z0,z1,z639,z2,z4,z5,z6]),(0,[z0,z243,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z640,z5,z6])],[(1,[z67,z68,z2,z4,z5,z6]),(0,[z8,z0,z1,z23,z2,z5,z6]),(0,[z465,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z641,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z642,z6]),(1,[z190,z0,z4,z79,z5,z6]),(0,[z8,z0,z85,z2,z4,z5,z6]),(0,[z0,z1,z455,z2,z4,z24,z5]),(0,[z0,z1,z9,z392,z2,z4,z5])],[(0,[z157,z0,z1,z9,z2,z4,z5]),(0,[z643,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z644,z5,z6]),(0,[z138,z0,z1,z9,z2,z4,z5]),(0,[z0,z1,z2,z645,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z646,z6])],[(0,[z12,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z647]),(0,[z0,z18,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z648,z5,z6]),(0,[z0,z1,z23,z9,z2,z4,z5]),(0,[z0,z1,z649,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z442,z6]),(0,[z0,z1,z2,z650,z4,z5,z6])],[(0,[z0,z27,z1,z2,z4,z79,z5]),(0,[z0,z1,z651,z2,z4,z5,z6]),(0,[z0,z31,z1,z9,z2,z4,z5]),(0,[z0,z18,z1,z9,z2,z5,z6])],[(0,[z0,z1,z2,z4,z5,z652,z6]),(0,[z0,z1,z653,z2,z4,z5,z6]),(0,[z0,z1,z2,z654,z4,z5,z6]),(1,[z257,z1,z2,z4,z5,z6]),(0,[z0,z80,z1,z2,z75,z5,z6]),(0,[z0,z655,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z656,z6]),(0,[z0,z657,z1,z2,z4,z5,z6]),(0,[z0,z1,z413,z9,z2,z4,z5])]],
   [[(0,[z12,z0,z27,z1,z2,z4,z5]),(0,[z0,z658,z1,z2,z4,z5,z6]),(0,[z0,z18,z1,z2,z106,z5,z6]),(0,[z0,z18,z27,z1,z2,z4,z5]),(0,[z0,z27,z1,z2,z4,z5,z10]),(0,[z0,z1,z2,z4,z5,z659,z6]),(0,[z0,z1,z2,z4,z5,z73,z6])],[(0,[z0,z1,z9,z2,z4,z223,z5]),(1,[z0,z1,z2,z4,z5,z162]),(0,[z51,z108,z0,z1,z2,z4,z5])],[(0,[z0,z1,z576,z2,z4,z5,z6]),(0,[z0,z1,z660,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z661,z5,z6]),(0,[z0,z1,z2,z4,z104,z5,z109])],[(0,[z0,z1,z662,z2,z4,z5,z6]),(0,[z0,z85,z1,z23,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z663,z6]),(0,[z0,z1,z2,z4,z5,z664,z6]),(0,[z0,z18,z243,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z665,z5,z6]),(0,[z0,z655,z27,z1,z2,z4,z5])],[(0,[z0,z176,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z666,z5,z6]),(0,[z0,z1,z667,z2,z4,z5,z6]),(1,[z0,z31,z2,z4,z5,z50]),(0,[z0,z1,z81,z9,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z6,z668]),(0,[z0,z1,z2,z4,z5,z669,z6]),(0,[z0,z1,z2,z4,z670,z5,z6])],[(0,[z0,z1,z2,z4,z5,z671,z6]),(0,[z672,z0,z1,z2,z4,z5,z6])],[(0,[z0,z27,z1,z68,z2,z4,z5]),(0,[z158,z0,z1,z9,z2,z4,z5]),(0,[z0,z1,z2,z4,z673,z5,z6]),(0,[z0,z85,z1,z2,z4,z5,z6]),(0,[z0,z80,z1,z9,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z674,z6]),(0,[z0,z675,z1,z2,z4,z5,z6]),(0,[z676,z0,z1,z2,z4,z5,z6])],[(0,[z89,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z81,z9,z2,z5]),(0,[z0,z1,z2,z4,z5,z6,z464]),(0,[z0,z1,z2,z482,z5,z10,z6]),(0,[z0,z1,z2,z677,z4,z5,z6]),(1,[z0,z1,z2,z565,z5,z6])]],
   [[(0,[z28,z213,z1,z2,z4,z5,z6]),(0,[z0,z678,z1,z2,z4,z5,z6]),(0,[z291,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z679,z5,z6]),(0,[z0,z78,z168,z2,z4,z5,z6]),(0,[z0,z27,z1,z2,z4,z5,z64]),(0,[z443,z0,z1,z9,z2,z4,z5]),(0,[z0,z680,z1,z2,z4,z5,z6])],[(0,[z0,z1,z9,z2,z4,z5,z101]),(0,[z681,z0,z1,z2,z4,z5,z6]),(0,[z51,z0,z1,z2,z4,z104,z5]),(0,[z0,z1,z682,z2,z4,z5,z6])],[(0,[z683,z0,z1,z2,z4,z5,z6])],[(0,[z0,z684,z1,z2,z4,z5,z6]),(0,[z0,z685,z1,z2,z4,z5,z6]),(0,[z108,z0,z1,z2,z4,z5,z6]),(0,[z686,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z687,z2,z4,z5,z6]),(0,[z0,z243,z1,z4,z106,z5,z6]),(0,[z0,z1,z2,z4,z5,z688,z6]),(0,[z0,z1,z247,z2,z4,z5,z6]),(0,[z0,z1,z2,z263,z4,z5,z6])],[(0,[z1,z2,z37,z4,z223,z5,z6]),(0,[z689,z0,z1,z2,z4,z5,z6]),(0,[z690,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z163,z6]),(0,[z0,z1,z2,z4,z5,z6,z691]),(0,[z692,z0,z1,z2,z4,z5,z6])],[(0,[z0,z210,z1,z68,z2,z5,z6]),(0,[z0,z1,z2,z4,z693,z5,z6]),(0,[z41,z0,z100,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z6,z139]),(0,[z0,z208,z1,z2,z4,z24,z5]),(0,[z0,z1,z2,z4,z5,z6,z17]),(0,[z0,z1,z2,z4,z694,z5,z6]),(0,[z681,z0,z27,z1,z2,z4,z5])]],
   [[(0,[z695,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z165,z2,z4,z104,z5]),(0,[z0,z1,z696,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z697,z6])],[(0,[z213,z0,z1,z2,z4,z5,z119]),(0,[z54,z0,z100,z1,z2,z4,z6]),(0,[z0,z18,z1,z81,z4,z5,z6]),(0,[z0,z27,z1,z2,z4,z106,z5]),(1,[z0,z429,z1,z2,z4,z5]),(0,[z0,z18,z1,z2,z75,z5,z6]),(1,[z0,z1,z2,z4,z5,z464]),(0,[z108,z0,z27,z1,z2,z4,z5]),(0,[z0,z1,z2,z565,z5,z6,z109])],[(0,[z138,z1,z2,z4,z5,z6,z139])],[(1,[z0,z1,z9,z2,z24,z5])],[(0,[z0,z143,z1,z2,z4,z5,z6]),(0,[z0,z1,z698,z2,z4,z5,z6]),(0,[z0,z699,z1,z2,z4,z5,z6]),(0,[z465,z0,z2,z4,z5,z10,z6]),(0,[z0,z1,z2,z4,z5,z700,z6]),(0,[z0,z1,z701,z2,z4,z5,z6])],[(1,[z138,z1,z2,z4,z5,z139]),(0,[z190,z0,z78,z2,z4,z5,z6]),(0,[z0,z1,z9,z2,z4,z79,z5]),(0,[z0,z135,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z702,z4,z5,z6])],[(1,[z1,z2,z4,z116,z5,z6]),(0,[z26,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z703,z5,z6]),(0,[z0,z1,z2,z490,z5,z6,z139]),(0,[z704,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z705]),(0,[z0,z1,z155,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z706])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z4,z5,z707]),(0,[z0,z708,z1,z2,z4,z5]),(0,[z0,z208,z1,z9,z2,z5]),(0,[z0,z1,z709,z4,z5,z6]),(0,[z0,z33,z1,z4,z710,z6])],[(1,[z711,z2,z4,z5,z6]),(0,[z545,z0,z1,z9,z2,z5])],[(0,[z0,z2,z4,z113,z712,z6]),(1,[z0,z1,z4,z710,z6]),(0,[z465,z257,z2,z4,z5,z6])],[(0,[z138,z1,z2,z4,z5,z713]),(0,[z714,z0,z1,z20,z2,z5]),(0,[z398,z26,z0,z2,z4,z5])],[(0,[z215,z208,z1,z2,z4,z5]),(0,[z0,z1,z715,z4,z5,z6]),(0,[z0,z1,z9,z2,z384,z5]),(0,[z716,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z482,z5,z442])],[(0,[z0,z33,z1,z4,z10,z6])],[(0,[z67,z68,z2,z4,z5,z6]),(0,[z0,z1,z2,z717,z5,z6]),(0,[z0,z1,z9,z2,z4,z718])],[(0,[z0,z176,z1,z2,z4,z5]),(0,[z0,z719,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z713]),(0,[z0,z1,z2,z4,z5,z140]),(1,[z0,z1,z9,z71,z5]),(0,[z0,z1,z2,z720,z5,z6]),(0,[z721,z0,z2,z4,z5,z6]),(0,[z586,z0,z1,z9,z2,z5])]],
   [[(0,[z0,z722,z1,z2,z4,z5]),(0,[z0,z723,z1,z2,z4,z5]),(0,[z190,z0,z4,z79,z5,z6]),(0,[z0,z1,z2,z724,z5,z6]),(0,[z0,z1,z2,z725,z4,z6]),(0,[z0,z1,z2,z4,z718,z6])],[(0,[z0,z1,z726,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z727]),(0,[z0,z1,z728,z2,z4,z5]),(0,[z0,z1,z9,z2,z182,z5]),(0,[z0,z1,z729,z2,z4,z109])],[(0,[z67,z68,z2,z363,z5,z6]),(0,[z0,z1,z4,z5,z730,z6]),(0,[z0,z1,z4,z731,z5,z6]),(0,[z1,z2,z4,z5,z6,z732]),(0,[z21,z0,z1,z212,z2,z5])],[(0,[z0,z1,z2,z733,z4,z6]),(0,[z1,z734,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z712,z6]),(1,[z0,z1,z2,z5,z735])],[(0,[z0,z1,z524,z9,z2,z5]),(0,[z0,z1,z736,z2,z5,z6]),(0,[z737,z1,z2,z4,z5,z6]),(0,[z0,z100,z2,z118,z4,z6]),(0,[z0,z1,z81,z207,z106,z5]),(0,[z0,z1,z2,z738,z5,z464])],[(0,[z0,z739,z1,z2,z4,z6]),(0,[z257,z1,z2,z4,z5,z6]),(0,[z0,z135,z1,z9,z2,z4]),(0,[z0,z1,z23,z2,z5,z162]),(0,[z0,z1,z9,z2,z454,z5]),(0,[z209,z465,z0,z2,z4,z5])],[(0,[z0,z27,z1,z2,z533,z5])],[(0,[z0,z1,z2,z4,z740,z6]),(0,[z29,z711,z2,z4,z5,z6]),(0,[z157,z1,z9,z69,z4,z5]),(0,[z0,z1,z2,z490,z5,z294]),(0,[z0,z203,z2,z4,z5,z50]),(0,[z0,z1,z2,z4,z5,z741]),(0,[z0,z1,z2,z4,z5,z742])]],
   [[(0,[z0,z743,z1,z2,z4,z6]),(0,[z0,z1,z9,z2,z5,z637]),(0,[z0,z1,z2,z4,z5,z162]),(0,[z0,z1,z32,z2,z5,z6]),(0,[z0,z1,z9,z2,z352,z5])],[(0,[z0,z1,z2,z4,z744,z6]),(0,[z0,z1,z2,z4,z745,z6]),(0,[z0,z1,z746,z2,z5,z6])],[(0,[z0,z1,z747,z2,z4,z5]),(0,[z0,z243,z1,z355,z5,z6]),(0,[z215,z1,z9,z2,z24,z5]),(0,[z257,z27,z1,z2,z4,z5])],[(0,[z1,z748,z2,z4,z5,z6]),(0,[z0,z1,z9,z629,z2,z5]),(0,[z0,z1,z2,z749,z5,z6]),(0,[z1,z2,z4,z750,z5,z6]),(0,[z0,z80,z1,z9,z2,z275])],[(0,[z0,z27,z175,z1,z2,z4]),(0,[z0,z1,z2,z4,z5,z751]),(0,[z0,z208,z1,z2,z4,z5]),(0,[z0,z33,z1,z9,z4,z10])],[(0,[z0,z1,z2,z4,z5,z752]),(0,[z0,z753,z1,z2,z4,z5]),(0,[z0,z754,z1,z2,z4,z5]),(0,[z0,z1,z9,z2,z587,z5]),(0,[z755,z1,z2,z4,z5,z6]),(0,[z0,z1,z756,z2,z5,z6])],[(0,[z0,z31,z2,z384,z5,z50]),(0,[z0,z1,z81,z9,z2,z5]),(0,[z0,z1,z757,z2,z4,z5]),(0,[z209,z0,z1,z20,z2,z5]),(0,[z0,z1,z212,z2,z5,z6]),(0,[z0,z1,z2,z565,z5,z6])],[(0,[z35,z0,z1,z9,z2,z5]),(0,[z0,z1,z2,z758,z5,z6]),(0,[z55,z0,z241,z2,z4,z6]),(0,[z0,z85,z455,z2,z24,z5]),(0,[z0,z1,z2,z4,z5,z759])]],
   [[(0,[z0,z1,z2,z4,z760,z6]),(0,[z138,z1,z392,z2,z4,z5]),(0,[z26,z0,z2,z4,z5,z101]),(0,[z257,z1,z2,z4,z5,z442]),(0,[z0,z1,z761,z2,z4,z5])],[(0,[z0,z327,z1,z9,z4,z5]),(0,[z0,z762,z1,z2,z4,z5]),(0,[z0,z33,z1,z4,z442,z10])],[(0,[z0,z1,z2,z4,z763,z5]),(0,[z157,z1,z69,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z764]),(0,[z0,z1,z2,z4,z5,z765]),(0,[z0,z1,z9,z226,z2,z5])],[(0,[z0,z1,z2,z4,z5,z766]),(0,[z0,z1,z4,z5,z767,z6]),(0,[z0,z1,z165,z263,z4,z5])],[(0,[z0,z284,z231,z1,z2,z4]),(0,[z0,z1,z768,z2,z5,z6]),(0,[z28,z1,z576,z2,z223,z5]),(0,[z1,z2,z37,z769,z5,z6]),(0,[z770,z1,z2,z4,z5,z6]),(0,[z771,z1,z2,z4,z5,z6])],[(0,[z0,z1,z772,z2,z5,z6]),(0,[z0,z1,z382,z9,z2,z5]),(0,[z0,z1,z4,z773,z5,z6]),(0,[z0,z4,z731,z79,z5,z6]),(0,[z0,z135,z327,z1,z4,z6]),(0,[z0,z1,z32,z2,z5,z50]),(0,[z51,z0,z1,z276,z4,z5])],[(0,[z0,z1,z2,z4,z5,z774]),(0,[z0,z1,z2,z4,z775,z6]),(0,[z0,z1,z2,z4,z5,z776]),(1,[z1,z2,z4,z777,z6])],[(0,[z0,z222,z231,z1,z4,z5]),(0,[z158,z27,z1,z187,z4,z5]),(0,[z1,z2,z4,z778,z5,z6]),(0,[z779,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z780,z5,z6]),(0,[z0,z429,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z464]),(0,[z0,z1,z9,z2,z309,z5])],[(0,[z0,z1,z667,z9,z2,z5]),(0,[z8,z0,z23,z2,z5,z162]),(0,[z0,z1,z781,z2,z4,z5])],[(0,[z0,z1,z9,z2,z24,z5]),(0,[z0,z1,z2,z782,z5,z6])],[(0,[z0,z1,z2,z4,z783,z5]),(0,[z0,z1,z2,z784,z5,z6]),(0,[z0,z785,z1,z2,z5,z6]),(0,[z0,z1,z9,z227,z2,z5]),(0,[z0,z1,z2,z4,z5,z786]),(0,[z0,z787,z1,z2,z4,z5]),(0,[z0,z1,z4,z5,z788,z6]),(0,[z436,z0,z1,z9,z2,z5]),(0,[z0,z1,z2,z4,z104,z109])],[(0,[z67,z68,z9,z2,z4,z5]),(0,[z28,z1,z9,z2,z223,z5]),(0,[z138,z1,z2,z4,z5,z139]),(0,[z0,z18,z243,z1,z5,z6]),(0,[z0,z1,z2,z4,z5,z205]),(0,[z0,z1,z247,z2,z4,z5])],[(0,[z1,z2,z4,z116,z5,z6]),(0,[z0,z1,z4,z5,z789,z6]),(0,[z0,z415,z1,z9,z2,z5]),(0,[z65,z1,z2,z4,z5,z151]),(0,[z0,z1,z2,z790,z5,z6])],[(0,[z0,z1,z2,z4,z5,z254]),(0,[z0,z27,z1,z2,z196,z182]),(0,[z0,z1,z2,z4,z204,z109])],[(0,[z0,z1,z2,z4,z5,z791]),(0,[z67,z143,z68,z4,z5,z6]),(0,[z157,z1,z214,z4,z5,z6]),(0,[z0,z80,z258,z1,z2,z64])]],
   [[(0,[z0,z222,z342,z1,z5,z6]),(0,[z1,z2,z4,z5,z19,z6]),(0,[z1,z69,z748,z4,z5,z6]),(0,[z0,z1,z30,z2,z5,z101]),(0,[z0,z1,z2,z4,z5,z17]),(0,[z0,z1,z2,z792,z4,z5]),(0,[z0,z243,z1,z793,z5,z6]),(0,[z0,z1,z2,z4,z794,z5])],[(0,[z0,z1,z2,z795,z5,z6]),(0,[z8,z0,z382,z2,z5,z6]),(0,[z0,z100,z194,z2,z4,z6]),(0,[z0,z1,z9,z2,z409,z5]),(0,[z0,z1,z212,z2,z5,z148]),(0,[z0,z1,z2,z4,z5,z735])],[(0,[z0,z1,z2,z4,z5,z796]),(0,[z215,z8,z1,z2,z5,z6]),(0,[z0,z1,z81,z2,z207,z5]),(0,[z0,z1,z9,z2,z5,z17]),(0,[z0,z1,z797,z2,z4,z5]),(0,[z0,z1,z2,z798,z5,z6])],[(0,[z0,z2,z4,z5,z712,z6]),(0,[z0,z1,z9,z2,z650,z5]),(0,[z0,z1,z9,z2,z5,z735])],[(0,[z1,z2,z37,z363,z5,z6]),(0,[z0,z284,z27,z1,z2,z4]),(0,[z0,z135,z1,z2,z75,z6])],[(0,[z1,z69,z4,z5,z453,z6]),(0,[z213,z1,z2,z525,z5,z6]),(0,[z0,z1,z4,z710,z10,z6]),(0,[z27,z1,z2,z4,z5,z19])],[(0,[z0,z222,z284,z1,z4,z6]),(0,[z0,z1,z2,z4,z5,z799]),(0,[z0,z1,z2,z4,z5,z800]),(0,[z1,z801,z2,z4,z5,z6])],[(0,[z0,z802,z1,z2,z363,z5]),(0,[z0,z222,z27,z1,z4,z5]),(0,[z12,z711,z2,z4,z5,z6]),(0,[z0,z1,z2,z803,z5,z6]),(0,[z190,z0,z1,z81,z9,z5]),(0,[z0,z1,z2,z4,z5,z804]),(0,[z0,z1,z156,z179,z2,z5]),(0,[z0,z1,z729,z2,z4,z6])]],
   [[(0,[z67,z176,z68,z2,z4,z5]),(1,[z1,z2,z4,z5,z713]),(0,[z0,z805,z1,z2,z4,z5]),(0,[z0,z806,z2,z4,z5,z6]),(0,[z0,z27,z1,z81,z106,z5])],[],[(0,[z0,z1,z2,z807,z5,z6]),(0,[z67,z175,z68,z2,z4,z6]),(0,[z0,z1,z808,z2,z4,z5]),(0,[z1,z2,z4,z777,z5,z6]),(0,[z0,z1,z2,z809,z5,z6]),(0,[z0,z1,z9,z2,z5,z705])],[(0,[z215,z327,z1,z4,z5,z6]),(0,[z0,z1,z4,z5,z810,z6]),(0,[z1,z2,z4,z5,z19,z442]),(0,[z0,z1,z9,z2,z5,z11])],[(0,[z1,z748,z187,z4,z5,z6]),(0,[z0,z811,z1,z2,z4,z5]),(0,[z0,z1,z812,z9,z4,z5])],[(0,[z0,z1,z2,z813,z5,z6]),(0,[z0,z814,z1,z4,z5,z6]),(0,[z0,z1,z815,z2,z4,z5]),(0,[z0,z1,z9,z2,z421,z5]),(0,[z138,z58,z1,z2,z4,z5]),(0,[z0,z1,z9,z2,z490,z5]),(0,[z0,z1,z2,z816,z5,z6]),(0,[z0,z23,z806,z2,z5,z6]),(0,[z0,z1,z817,z2,z4,z5]),(0,[z0,z1,z2,z482,z5,z742]),(0,[z0,z80,z27,z1,z2,z64])],[(0,[z0,z402,z1,z9,z2,z5]),(0,[z0,z1,z818,z2,z4,z5]),(0,[z0,z1,z819,z4,z5,z6]),(0,[z820,z0,z1,z2,z4,z5])],[(0,[z0,z1,z2,z173,z5,z129]),(0,[z0,z1,z821,z2,z4,z5]),(0,[z0,z1,z822,z2,z4,z5]),(0,[z0,z1,z81,z263,z5,z6])]],
   [[(0,[z0,z1,z2,z823,z5,z6]),(0,[z0,z1,z9,z2,z355,z5]),(0,[z0,z1,z2,z182,z290,z6])],[(0,[z0,z1,z2,z4,z5,z824]),(0,[z138,z0,z1,z32,z2,z5])],[(0,[z0,z2,z4,z5,z825,z6]),(0,[z76,z0,z1,z9,z2,z5]),(0,[z1,z2,z4,z5,z6,z826]),(0,[z0,z1,z2,z4,z5,z827]),(0,[z0,z1,z9,z2,z596,z5])],[(0,[z0,z222,z175,z1,z4,z6]),(0,[z157,z1,z748,z4,z5,z6]),(0,[z0,z1,z9,z2,z5,z269]),(0,[z0,z1,z2,z828,z5,z6]),(0,[z0,z1,z9,z2,z644,z5]),(0,[z0,z829,z1,z2,z4,z5]),(0,[z51,z0,z1,z4,z362,z5])],[(0,[z0,z1,z2,z4,z5,z830]),(0,[z0,z1,z831,z2,z5,z6]),(0,[z1,z2,z4,z769,z5,z6])],[(0,[z0,z802,z1,z2,z4,z5]),(0,[z0,z18,z1,z793,z5,z6])],[(0,[z0,z1,z2,z832,z4,z5]),(0,[z28,z0,z1,z576,z2,z5]),(0,[z0,z2,z4,z5,z833,z6]),(0,[z1,z2,z4,z102,z777,z6]),(0,[z0,z135,z85,z2,z24,z6]),(0,[z0,z1,z9,z71,z2,z5]),(0,[z0,z834,z1,z2,z5,z6]),(0,[z0,z1,z2,z75,z5,z17]),(0,[z0,z1,z2,z182,z5,z254])],[(0,[z0,z1,z2,z4,z5,z129]),(0,[z28,z213,z1,z9,z2,z5]),(0,[z0,z835,z1,z9,z2,z5]),(0,[z0,z1,z2,z196,z409,z6]),(0,[z0,z1,z9,z2,z5,z74]),(0,[z0,z1,z2,z75,z5,z735])]],
   [[(0,[z0,z1,z2,z4,z5,z836]),(0,[z0,z316,z2,z24,z5,z6]),(0,[z837,z1,z2,z4,z5,z6])],[(0,[z0,z176,z342,z1,z2,z5]),(0,[z0,z1,z2,z838,z4,z5]),(0,[z839,z0,z1,z2,z4,z6]),(0,[z54,z1,z501,z2,z4,z6]),(0,[z215,z0,z1,z9,z2,z5]),(0,[z0,z1,z9,z2,z474,z5])],[(0,[z0,z1,z2,z840,z5,z6]),(0,[z0,z722,z342,z1,z2,z5]),(0,[z0,z1,z2,z4,z5,z841]),(0,[z0,z1,z2,z4,z5,z842]),(0,[z0,z203,z23,z2,z5,z6])],[(0,[z0,z1,z2,z363,z5,z129]),(0,[z0,z1,z2,z843,z5,z6]),(0,[z0,z1,z2,z844,z5,z6]),(0,[z0,z27,z85,z2,z24,z5]),(0,[z0,z1,z9,z32,z2,z5])],[(0,[z845,z0,z2,z4,z5,z6]),(0,[z0,z27,z1,z2,z452,z5]),(0,[z0,z1,z212,z2,z104,z5])],[(0,[z0,z1,z2,z4,z846,z6]),(0,[z0,z1,z2,z4,z5,z847]),(0,[z215,z1,z2,z169,z4,z6]),(0,[z0,z1,z9,z71,z5,z6]),(0,[z0,z1,z2,z4,z710,z6]),(0,[z1,z9,z2,z4,z5,z19])],[(0,[z0,z1,z2,z4,z5,z848]),(0,[z0,z1,z2,z849,z5,z6]),(0,[z0,z135,z27,z1,z2,z4]),(0,[z850,z1,z2,z4,z5,z6])],[(0,[z428,z0,z2,z4,z5,z101]),(0,[z0,z1,z527,z9,z2,z5]),(0,[z0,z168,z4,z5,z301,z6]),(0,[z0,z23,z9,z2,z24,z5]),(0,[z0,z1,z71,z75,z5,z6]),(0,[z0,z135,z1,z9,z2,z24]),(0,[z0,z1,z9,z2,z169,z4]),(0,[z498,z0,z1,z9,z2,z5]),(0,[z0,z1,z9,z2,z292,z5])]],
   [[(0,[z0,z1,z2,z4,z5,z851]),(0,[z0,z1,z2,z4,z5,z119]),(0,[z0,z1,z30,z2,z5,z6]),(0,[z0,z27,z1,z71,z4,z5]),(0,[z55,z0,z475,z2,z4,z6]),(0,[z0,z20,z2,z5,z312,z6])],[(0,[z0,z1,z2,z852,z5,z6]),(0,[z0,z27,z1,z2,z360,z5]),(0,[z0,z80,z1,z2,z114,z64]),(0,[z0,z1,z2,z4,z5,z853])],[(0,[z0,z327,z1,z9,z24,z5]),(0,[z0,z203,z23,z9,z2,z5]),(0,[z0,z18,z1,z2,z792,z5]),(0,[z0,z80,z1,z2,z6,z64]),(0,[z0,z258,z1,z2,z4,z5])],[(0,[z0,z854,z2,z4,z5,z6]),(0,[z27,z1,z2,z4,z116,z5]),(0,[z0,z327,z1,z169,z4,z6]),(0,[z0,z289,z1,z9,z2,z5]),(0,[z0,z80,z1,z2,z5,z254]),(0,[z465,z0,z20,z2,z5,z6])],[(0,[z0,z175,z1,z2,z4,z6]),(0,[z0,z85,z327,z24,z5,z6]),(0,[z0,z80,z1,z9,z2,z182])],[(0,[z28,z1,z2,z223,z5,z6]),(0,[z0,z1,z855,z4,z5,z6]),(0,[z0,z152,z1,z9,z2,z5]),(0,[z0,z33,z27,z1,z4,z10]),(0,[z0,z1,z9,z2,z565,z5])],[(0,[z158,z1,z187,z4,z5,z6]),(0,[z0,z1,z856,z2,z4,z5]),(0,[z1,z2,z4,z5,z713,z139])],[(0,[z0,z1,z2,z4,z5,z857]),(0,[z28,z0,z1,z9,z2,z5]),(0,[z0,z620,z2,z4,z5,z50]),(1,[z0,z135,z1,z9,z2])]],
   [[(0,[z0,z1,z2,z4,z5,z858]),(0,[z0,z1,z2,z4,z5,z859]),(0,[z0,z1,z9,z2,z5,z154]),(0,[z0,z860,z9,z2,z4,z5])],[(0,[z190,z0,z353,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z861]),(0,[z0,z1,z2,z4,z5,z862]),(0,[z0,z1,z2,z863,z5,z6]),(0,[z268,z1,z2,z4,z5,z151]),(0,[z0,z1,z864,z2,z4,z5]),(0,[z0,z865,z1,z2,z4,z5])],[(0,[z0,z1,z866,z2,z173,z5]),(0,[z0,z1,z2,z867,z5,z6]),(0,[z41,z27,z1,z2,z4,z150]),(0,[z0,z868,z1,z2,z4,z5])],[(0,[z0,z1,z9,z2,z39,z5]),(0,[z0,z1,z806,z2,z5,z6]),(0,[z0,z835,z1,z2,z4,z5]),(0,[z0,z1,z4,z5,z869,z6]),(0,[z0,z1,z2,z309,z5,z17])],[(0,[z0,z1,z2,z4,z5,z870])],[(0,[z0,z1,z2,z871,z4,z6]),(0,[z158,z470,z1,z4,z5,z6]),(0,[z41,z610,z1,z2,z4,z6]),(0,[z0,z1,z30,z2,z5,z50]),(0,[z0,z1,z2,z169,z4,z6]),(0,[z0,z80,z1,z2,z625,z6]),(0,[z0,z1,z2,z4,z5,z872]),(0,[z0,z1,z2,z873,z5,z6]),(0,[z0,z27,z1,z2,z502,z5])],[(0,[z0,z1,z9,z2,z173,z5]),(0,[z0,z1,z874,z4,z5,z6]),(0,[z0,z1,z2,z207,z4,z5]),(0,[z0,z1,z9,z2,z5,z346])],[(0,[z0,z1,z2,z875,z5,z6]),(0,[z0,z1,z2,z876,z5,z6]),(0,[z0,z1,z9,z2,z244,z5]),(0,[z0,z877,z1,z2,z4,z5]),(0,[z190,z0,z27,z4,z79,z5]),(0,[z878,z1,z2,z4,z5,z6]),(0,[z0,z128,z90,z2,z4,z5])]],
   [[(0,[z0,z210,z1,z2,z5,z6]),(0,[z0,z1,z879,z2,z4,z5]),(0,[z54,z1,z2,z4,z777,z6]),(0,[z0,z78,z1,z81,z9,z5]),(0,[z0,z1,z880,z2,z5,z6]),(0,[z0,z1,z2,z881,z4,z5]),(0,[z0,z1,z9,z2,z5,z183])],[(0,[z0,z1,z2,z4,z882,z6]),(0,[z0,z135,z208,z1,z2,z4]),(0,[z0,z1,z9,z2,z5,z186])],[(0,[z0,z883,z1,z2,z4,z6])],[(0,[z0,z210,z176,z1,z2,z5]),(0,[z0,z85,z667,z2,z5,z6]),(0,[z0,z1,z4,z5,z884,z6]),(0,[z8,z0,z23,z2,z5,z140]),(0,[z0,z1,z797,z2,z5,z464])],[(0,[z553,z1,z2,z37,z5,z6]),(0,[z108,z0,z1,z212,z2,z5])],[(0,[z0,z1,z2,z885,z5,z6]),(0,[z213,z1,z2,z37,z5,z119]),(0,[z0,z1,z2,z886,z5,z6]),(0,[z0,z1,z9,z2,z120,z5])],[(0,[z268,z0,z1,z30,z2,z5]),(0,[z268,z1,z197,z2,z4,z5]),(0,[z0,z1,z81,z673,z5,z6]),(0,[z0,z1,z2,z887,z5,z6]),(0,[z0,z888,z1,z2,z4,z5]),(0,[z0,z208,z327,z1,z4,z5]),(0,[z0,z1,z889,z2,z4,z5]),(0,[z0,z1,z4,z794,z5,z6]),(0,[z0,z1,z812,z4,z5,z6])],[(0,[z890,z0,z2,z4,z5,z6]),(0,[z55,z0,z27,z2,z4,z163]),(0,[z0,z1,z2,z891,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z892]),(0,[z0,z1,z893,z2,z4,z5]),(0,[z67,z342,z1,z2,z5,z6]),(0,[z0,z210,z1,z9,z2,z5]),(0,[z0,z641,z2,z24,z5,z6]),(0,[z0,z1,z2,z4,z5,z894]),(0,[z0,z18,z1,z9,z2,z5]),(0,[z0,z1,z20,z2,z5,z6])],[(0,[z0,z1,z2,z4,z5,z895]),(0,[z0,z896,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z897]),(0,[z0,z1,z898,z2,z4,z5]),(0,[z0,z1,z2,z4,z899,z6]),(0,[z0,z1,z2,z4,z900,z6]),(0,[z0,z33,z1,z4,z205,z10])],[(0,[z0,z231,z1,z2,z4,z5]),(0,[z0,z1,z2,z5,z6,z901]),(0,[z0,z806,z2,z24,z5,z6]),(0,[z0,z85,z71,z24,z5,z6]),(0,[z0,z1,z2,z196,z182,z6])],[(0,[z0,z222,z1,z4,z5,z6]),(0,[z0,z902,z1,z2,z4,z5]),(0,[z213,z0,z1,z576,z2,z5]),(0,[z903,z0,z1,z2,z4,z5]),(0,[z1,z9,z2,z4,z116,z5])],[(0,[z0,z1,z2,z4,z5,z904]),(0,[z905,z0,z1,z2,z4,z5]),(0,[z0,z85,z9,z2,z24,z5]),(0,[z0,z100,z2,z4,z113,z6])],[(0,[z0,z176,z143,z1,z4,z5])],[(0,[z0,z1,z906,z2,z4,z5]),(0,[z0,z907,z2,z4,z5,z6]),(0,[z0,z1,z908,z2,z4,z5]),(0,[z0,z2,z4,z5,z909,z6])],[(0,[z1,z2,z4,z102,z83,z6]),(0,[z8,z0,z806,z2,z5,z6])]],
   [[(0,[z0,z1,z20,z9,z2,z5]),(0,[z0,z1,z2,z5,z735,z183])],[(0,[z910,z0,z1,z4,z5,z6]),(0,[z0,z27,z1,z30,z2,z5]),(0,[z0,z1,z165,z309,z5,z148]),(0,[z0,z1,z9,z2,z507,z5])],[(0,[z0,z208,z1,z2,z169,z4]),(0,[z0,z208,z1,z2,z384,z5]),(0,[z0,z1,z911,z2,z4,z5])],[(0,[z0,z1,z2,z4,z912,z6]),(0,[z0,z1,z20,z2,z5,z442]),(0,[z0,z1,z179,z165,z2,z5]),(0,[z0,z27,z1,z2,z272,z5]),(0,[z0,z1,z2,z4,z5,z114])],[(0,[z0,z913,z1,z2,z4,z5]),(0,[z0,z1,z914,z4,z5,z6]),(0,[z0,z1,z2,z565,z5,z334])],[(0,[z0,z222,z210,z1,z5,z6]),(0,[z0,z1,z915,z4,z5,z6]),(0,[z0,z1,z71,z455,z4,z5]),(0,[z0,z208,z1,z2,z75,z5]),(0,[z737,z1,z9,z2,z4,z5])],[(0,[z0,z1,z9,z2,z386,z5]),(0,[z553,z0,z1,z9,z2,z5]),(0,[z0,z916,z1,z2,z4,z5]),(0,[z0,z33,z1,z482,z10,z6]),(0,[z257,z1,z9,z2,z4,z5])],[(0,[z0,z1,z2,z4,z5,z917]),(0,[z0,z1,z2,z918,z5,z6]),(0,[z0,z18,z1,z5,z697,z6])]],
   [[(0,[z0,z1,z649,z9,z2,z5])],[(0,[z67,z68,z2,z4,z5,z461]),(0,[z55,z0,z2,z4,z521,z6]),(0,[z465,z0,z33,z4,z10,z6]),(0,[z0,z1,z2,z4,z104,z202]),(0,[z0,z1,z4,z794,z5,z148])],[(0,[z67,z68,z2,z4,z5,z129]),(0,[z0,z919,z1,z2,z4,z6]),(0,[z215,z1,z2,z37,z5,z6])],[(0,[z0,z920,z2,z4,z5,z6])],[(0,[z0,z921,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z922]),(0,[z0,z1,z923,z2,z4,z5]),(1,[z0,z2,z4,z712,z6]),(0,[z0,z117,z1,z81,z9,z5]),(0,[z0,z18,z1,z2,z207,z5])],[(0,[z0,z1,z2,z196,z182,z334])],[(0,[z0,z284,z1,z2,z4,z6]),(0,[z0,z1,z924,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z925]),(0,[z0,z27,z78,z168,z4,z5]),(0,[z257,z1,z2,z482,z5,z6]),(0,[z0,z1,z179,z2,z5,z109]),(0,[z0,z1,z9,z300,z2,z5])],[(0,[z0,z1,z2,z4,z5,z926]),(0,[z2,z4,z5,z19,z312,z6])]],
   [[(0,[z0,z1,z2,z927,z5,z6]),(0,[z0,z2,z4,z5,z928,z6]),(0,[z929,z1,z2,z4,z5,z6]),(0,[z0,z1,z486,z9,z2,z5])],[(0,[z0,z930,z1,z2,z4,z5]),(0,[z55,z0,z80,z1,z9,z2]),(0,[z0,z1,z2,z931,z4,z5])],[(0,[z0,z753,z1,z2,z173,z5]),(0,[z0,z1,z932,z4,z5,z6]),(0,[z692,z0,z1,z9,z2,z5]),(0,[z0,z1,z9,z2,z702,z5])],[(0,[z158,z1,z9,z187,z4,z5]),(0,[z0,z1,z9,z2,z281,z5]),(0,[z465,z0,z2,z4,z5,z6])],[(0,[z0,z933,z1,z2,z4,z5]),(0,[z0,z135,z1,z9,z2,z6]),(0,[z0,z1,z2,z738,z5,z6]),(0,[z407,z0,z1,z9,z2,z5])],[(0,[z248,z1,z2,z4,z5,z139]),(0,[z0,z1,z934,z2,z4,z5]),(0,[z51,z0,z1,z4,z199,z5])],[(0,[z0,z1,z2,z935,z5,z6]),(0,[z936,z1,z2,z4,z5,z6]),(0,[z0,z1,z937,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z827]),(0,[z0,z1,z2,z4,z5,z938]),(0,[z0,z1,z2,z4,z5,z939])],[(0,[z0,z940,z1,z4,z5,z6]),(0,[z0,z2,z4,z5,z312,z6]),(0,[z0,z2,z4,z5,z50,z827]),(0,[z0,z27,z1,z164,z4,z201]),(0,[z0,z1,z478,z9,z2,z5]),(0,[z0,z27,z1,z212,z2,z5])]],
   [[(0,[z215,z1,z2,z4,z5,z6]),(0,[z0,z27,z1,z2,z433,z5]),(0,[z215,z135,z1,z2,z4,z6]),(0,[z0,z27,z2,z4,z5,z312]),(0,[z0,z27,z1,z2,z482,z5]),(0,[z0,z941,z1,z2,z4,z5]),(0,[z0,z1,z9,z2,z204,z5]),(0,[z0,z1,z9,z942,z4,z5])],[(0,[z67,z210,z68,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z943]),(0,[z54,z27,z1,z2,z4,z102]),(0,[z0,z1,z9,z2,z169,z24]),(0,[z209,z257,z1,z2,z4,z5]),(0,[z0,z1,z9,z2,z416,z5]),(0,[z0,z1,z2,z944,z5,z6]),(0,[z0,z1,z165,z4,z5,z148]),(0,[z0,z27,z1,z9,z2,z5])],[(0,[z0,z1,z2,z945,z4,z6]),(0,[z632,z0,z1,z9,z2,z5]),(0,[z28,z1,z2,z769,z5,z6]),(0,[z28,z1,z9,z392,z2,z5]),(0,[z215,z1,z2,z223,z5,z6]),(0,[z215,z1,z9,z2,z5,z6]),(0,[z257,z33,z1,z4,z10,z6]),(0,[z0,z1,z164,z9,z4,z201]),(0,[z0,z1,z9,z2,z196,z182])],[(0,[z12,z29,z2,z4,z5,z6]),(0,[z0,z1,z2,z946,z5,z6]),(0,[z0,z80,z100,z1,z9,z2]),(0,[z0,z1,z2,z182,z5,z114])],[(0,[z215,z1,z2,z363,z5,z6]),(0,[z0,z1,z2,z769,z5,z6]),(0,[z28,z0,z1,z2,z5,z162]),(0,[z0,z1,z23,z576,z2,z5]),(0,[z0,z835,z1,z2,z24,z5]),(0,[z0,z1,z2,z947,z5,z6]),(0,[z0,z1,z9,z2,z370,z5]),(0,[z0,z1,z81,z247,z2,z5]),(0,[z948,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z196,z6,z949])],[(0,[z215,z27,z1,z2,z4,z5]),(0,[z0,z1,z4,z201,z710,z6]),(0,[z0,z1,z179,z165,z5,z148])],[(0,[z0,z175,z1,z9,z2,z4]),(0,[z0,z327,z1,z4,z5,z6]),(0,[z0,z135,z1,z71,z4,z6])],[(0,[z0,z950,z1,z2,z4,z5]),(0,[z0,z1,z793,z4,z5,z6]),(0,[z0,z1,z951,z2,z4,z5]),(0,[z36,z1,z392,z2,z4,z5])]],
   [[(0,[z0,z1,z2,z173,z5,z6]),(0,[z29,z2,z4,z336,z5,z6]),(0,[z0,z1,z2,z952,z5,z6]),(0,[z8,z0,z27,z23,z2,z5]),(0,[z465,z0,z27,z2,z4,z5])],[(0,[z0,z210,z231,z1,z2,z5]),(0,[z0,z1,z4,z199,z794,z5])],[(0,[z0,z1,z2,z953,z5,z6]),(0,[z426,z0,z1,z9,z2,z5])],[(0,[z67,z231,z68,z2,z4,z5]),(0,[z213,z699,z1,z2,z5,z6]),(0,[z954,z1,z2,z4,z5,z6]),(0,[z0,z78,z9,z168,z4,z5])],[(0,[z67,z222,z68,z4,z5,z6]),(0,[z0,z1,z955,z2,z4,z5]),(0,[z133,z0,z1,z9,z2,z5]),(0,[z158,z1,z404,z4,z5,z6]),(0,[z0,z136,z1,z9,z2,z5]),(0,[z0,z1,z956,z2,z4,z5]),(0,[z0,z1,z165,z4,z5,z47]),(0,[z51,z0,z1,z179,z2,z5]),(0,[z0,z1,z212,z2,z199,z5]),(0,[z0,z1,z155,z263,z4,z5])],[(0,[z0,z1,z2,z4,z5,z957]),(0,[z0,z958,z1,z4,z5,z6]),(0,[z1,z2,z4,z777,z150,z6]),(0,[z0,z1,z2,z4,z5,z959]),(0,[z960,z1,z2,z4,z5,z6])],[(0,[z0,z210,z1,z2,z5,z961]),(0,[z0,z1,z2,z4,z5,z962])],[(0,[z0,z1,z2,z4,z963,z6]),(0,[z0,z964,z1,z2,z5,z6]),(0,[z965,z0,z1,z2,z4,z5]),(0,[z0,z168,z4,z731,z5,z6]),(0,[z0,z1,z966,z2,z5,z6]),(0,[z0,z1,z90,z9,z2,z5])]],
   [[(0,[z0,z1,z2,z4,z5,z6]),(0,[z0,z598,z1,z9,z2,z5]),(0,[z0,z1,z967,z2,z5,z6]),(0,[z138,z1,z2,z490,z5,z139]),(0,[z0,z80,z1,z2,z5,z114])],[(0,[z0,z143,z1,z9,z4,z5]),(0,[z0,z78,z410,z4,z5,z6]),(0,[z1,z9,z2,z116,z24,z5])],[(0,[z28,z1,z2,z363,z5,z6]),(0,[z92,z0,z314,z2,z4,z5])],[(0,[z0,z31,z32,z2,z5,z50])],[(0,[z0,z1,z2,z363,z5,z6]),(0,[z0,z1,z2,z968,z4,z6]),(0,[z0,z969,z1,z2,z4,z5]),(0,[z215,z1,z455,z2,z4,z5])],[(0,[z0,z27,z1,z2,z4,z5]),(0,[z0,z1,z893,z2,z363,z5]),(0,[z545,z1,z2,z4,z5,z139]),(0,[z0,z85,z806,z2,z5,z6]),(0,[z0,z1,z9,z2,z5,z497]),(0,[z0,z1,z81,z371,z5,z6]),(0,[z0,z33,z1,z4,z10,z464]),(0,[z0,z1,z329,z9,z2,z5])],[(0,[z0,z342,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z970,z6]),(0,[z0,z1,z9,z2,z580,z5]),(0,[z0,z2,z4,z113,z438,z6]),(0,[z215,z1,z2,z75,z5,z6]),(0,[z0,z27,z1,z179,z2,z5]),(1,[z0,z1,z2,z6,z949]),(0,[z0,z1,z2,z182,z5,z938]),(0,[z545,z509,z1,z2,z4,z5])],[(0,[z158,z1,z748,z4,z5,z6]),(0,[z0,z1,z942,z4,z5,z6])]],
   [[(0,[z295,z0,z1,z9,z2,z5]),(0,[z0,z1,z2,z4,z5,z971]),(0,[z0,z78,z168,z4,z5,z6]),(0,[z0,z1,z2,z4,z972,z6]),(0,[z0,z1,z2,z4,z5,z973]),(0,[z398,z0,z1,z9,z2,z5]),(0,[z1,z2,z4,z5,z974,z6]),(0,[z0,z1,z2,z975,z5,z6])],[(0,[z0,z210,z27,z1,z2,z5]),(0,[z28,z381,z1,z2,z5,z6]),(0,[z976,z1,z2,z4,z5,z6]),(0,[z0,z100,z2,z4,z712,z6]),(0,[z0,z1,z9,z2,z5,z700])],[(0,[z0,z1,z9,z2,z56,z5]),(1,[z0,z1,z793,z5,z6]),(0,[z257,z1,z20,z2,z5,z6])],[(0,[z0,z1,z2,z977,z5,z6]),(0,[z126,z0,z23,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z442])],[(0,[z0,z231,z342,z1,z2,z5]),(0,[z0,z978,z2,z4,z5,z6]),(0,[z213,z27,z1,z2,z37,z5]),(0,[z0,z1,z979,z4,z5,z6]),(0,[z0,z1,z179,z2,z5,z6]),(0,[z1,z2,z482,z5,z19,z6]),(0,[z0,z980,z1,z2,z4,z5])],[(0,[z0,z1,z9,z2,z693,z5]),(0,[z0,z23,z9,z2,z233,z5])],[(0,[z0,z981,z1,z2,z4,z5]),(0,[z0,z1,z81,z9,z263,z5])],[(0,[z67,z284,z68,z2,z4,z6]),(0,[z1,z2,z769,z223,z5,z6]),(1,[z215,z1,z9,z2,z5]),(0,[z1,z71,z4,z116,z5,z6]),(0,[z0,z1,z2,z982,z5,z6]),(0,[z0,z1,z2,z983,z5,z6]),(0,[z0,z27,z100,z2,z4,z113]),(0,[z0,z1,z4,z5,z710,z6]),(0,[z0,z1,z2,z984,z4,z5]),(0,[z51,z0,z1,z4,z794,z5])]],
   [[(0,[z0,z1,z2,z985,z5,z6]),(0,[z0,z986,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z987]),(0,[z190,z0,z4,z731,z5,z6]),(0,[z0,z1,z164,z4,z710,z6])],[(0,[z67,z28,z1,z9,z2,z5]),(0,[z511,z1,z2,z4,z5,z151]),(0,[z0,z1,z988,z2,z4,z5]),(0,[z291,z0,z117,z1,z4,z5])],[(0,[z67,z711,z2,z4,z5,z6]),(0,[z1,z455,z2,z4,z116,z5]),(0,[z681,z0,z1,z9,z2,z5]),(0,[z209,z0,z2,z4,z5,z312]),(0,[z209,z0,z1,z2,z482,z5]),(1,[z0,z1,z4,z794,z5]),(0,[z0,z1,z2,z5,z735,z6])],[(0,[z0,z1,z2,z4,z5,z294]),(0,[z268,z1,z564,z2,z4,z5]),(0,[z0,z1,z164,z4,z201,z6])],[(0,[z0,z1,z989,z4,z5,z6]),(0,[z0,z1,z4,z5,z990,z6]),(0,[z0,z991,z2,z4,z5,z6]),(0,[z0,z1,z455,z2,z4,z5]),(0,[z0,z1,z9,z71,z4,z5]),(0,[z0,z1,z2,z4,z992,z6]),(0,[z0,z993,z1,z2,z4,z5]),(0,[z714,z0,z1,z2,z4,z5]),(0,[z0,z1,z729,z2,z4,z5])],[(0,[z0,z210,z175,z1,z2,z6]),(0,[z0,z78,z698,z4,z5,z6]),(0,[z213,z1,z2,z37,z5,z6]),(0,[z28,z641,z1,z2,z5,z6]),(0,[z0,z2,z4,z5,z827,z101]),(0,[z0,z18,z1,z81,z9,z5]),(0,[z0,z1,z2,z4,z5,z994])],[(0,[z0,z1,z995,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z996]),(0,[z0,z1,z576,z2,z4,z5]),(0,[z268,z1,z2,z4,z5,z713])],[(0,[z213,z1,z2,z769,z5,z6]),(0,[z0,z1,z485,z9,z2,z5]),(0,[z0,z1,z2,z4,z5,z997]),(0,[z0,z1,z998,z2,z4,z5]),(0,[z0,z655,z1,z2,z4,z204])]],
   [[(0,[z0,z1,z999,z4,z5,z6])],[(0,[z711,z68,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z1000,z6]),(0,[z0,z1,z2,z182,z394,z6]),(0,[z681,z0,z1,z4,z362,z5]),(0,[z0,z1,z212,z2,z104,z109]),(0,[z0,z1,z2,z565,z104,z109])],[(0,[z0,z175,z143,z1,z4,z6]),(0,[z0,z1,z2,z4,z5,z1001])],[(0,[z0,z284,z176,z1,z2,z4]),(0,[z28,z29,z1,z9,z2,z5]),(0,[z0,z1,z2,z1002,z5,z6]),(0,[z28,z65,z1,z9,z2,z5]),(0,[z0,z1,z1003,z2,z5,z6]),(0,[z190,z0,z9,z4,z79,z5]),(0,[z0,z1,z2,z4,z1004,z6]),(0,[z92,z0,z2,z4,z5,z101]),(0,[z0,z1,z81,z106,z5,z6])],[(0,[z0,z1,z2,z1005,z5,z6]),(0,[z0,z1006,z2,z4,z5,z6]),(0,[z0,z1,z1007,z2,z4,z5]),(0,[z0,z1,z2,z1008,z5,z6]),(0,[z0,z854,z9,z2,z4,z5])],[(1,[z1,z2,z769,z5,z6]),(0,[z0,z1,z2,z1009,z5,z6]),(0,[z1,z2,z4,z5,z6,z1010]),(0,[z0,z1,z391,z9,z2,z5])],[(0,[z0,z1,z1011,z4,z5,z6]),(0,[z41,z1,z9,z2,z4,z150]),(0,[z0,z1,z2,z4,z5,z1012]),(0,[z1,z20,z2,z5,z19,z6]),(0,[z89,z0,z2,z4,z233,z5])],[]],
   [[(0,[z0,z284,z342,z1,z2,z6]),(0,[z0,z31,z2,z4,z5,z827]),(0,[z465,z2,z4,z5,z19,z6]),(0,[z0,z277,z1,z4,z199,z5])],[(0,[z0,z1,z2,z1013,z4,z5]),(0,[z0,z1,z2,z4,z5,z1014]),(0,[z215,z85,z2,z24,z5,z6]),(0,[z0,z1,z2,z4,z5,z1015]),(0,[z0,z597,z1,z300,z4,z5])],[(0,[z0,z1,z2,z4,z1016,z6]),(0,[z1017,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z1018,z4,z5])],[(0,[z0,z1019,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z1020]),(0,[z157,z27,z1,z69,z4,z5]),(0,[z0,z1,z1021,z2,z5,z6]),(0,[z41,z1,z2,z4,z777,z6]),(0,[z1022,z1,z2,z4,z5,z6]),(0,[z0,z1,z71,z169,z4,z6]),(0,[z55,z0,z9,z2,z4,z163]),(0,[z0,z271,z1,z9,z2,z5]),(0,[z0,z18,z1,z5,z237,z6])],[(0,[z0,z1,z1023,z2,z4,z5]),(0,[z0,z1,z2,z4,z6,z949])],[(0,[z0,z1,z2,z1024,z5,z6]),(0,[z0,z1,z2,z1025,z5,z6]),(0,[z213,z1,z9,z2,z37,z5]),(0,[z0,z1,z1026,z4,z5,z6]),(0,[z0,z1,z2,z1027,z5,z6]),(0,[z0,z1,z247,z2,z196,z182])],[(0,[z0,z210,z143,z1,z5,z6]),(1,[z0,z4,z731,z5,z6]),(0,[z0,z1,z475,z9,z2,z5])],[(0,[z0,z1,z748,z4,z5,z6]),(0,[z213,z0,z1,z9,z2,z5]),(0,[z1028,z0,z1,z2,z5,z6]),(0,[z209,z0,z1,z2,z4,z5]),(0,[z65,z1,z115,z2,z4,z5])]],
   [[(0,[z1,z711,z2,z4,z5,z6]),(0,[z0,z1,z1029,z2,z5,z6]),(0,[z208,z1,z2,z4,z116,z5]),(0,[z55,z0,z2,z4,z163,z6]),(0,[z92,z0,z2,z4,z5,z827])],[(0,[z213,z0,z1,z908,z2,z5]),(0,[z0,z1,z2,z4,z5,z1030]),(0,[z0,z18,z243,z1,z9,z5]),(0,[z0,z1,z9,z469,z2,z5])],[(0,[z0,z1,z2,z4,z5,z1031]),(0,[z0,z1,z1032,z4,z5,z6]),(0,[z0,z1,z2,z1033,z5,z6]),(0,[z54,z1,z2,z4,z102,z6]),(0,[z0,z1,z2,z4,z5,z1034]),(0,[z0,z18,z243,z1,z5,z254]),(0,[z0,z1,z2,z4,z1035,z5]),(0,[z0,z1,z2,z1036,z5,z6])],[(0,[z67,z68,z2,z173,z5,z6]),(0,[z28,z1,z392,z2,z5,z6]),(0,[z138,z0,z1,z30,z2,z5]),(0,[z190,z0,z4,z370,z5,z6]),(0,[z55,z0,z2,z4,z712,z6]),(0,[z0,z429,z1,z81,z106,z5]),(0,[z0,z1,z2,z309,z5,z6]),(0,[z0,z1,z9,z2,z350,z5]),(0,[z0,z1,z9,z2,z4,z900])],[(0,[z0,z18,z243,z1,z5,z17])],[(0,[z41,z1,z2,z4,z671,z6]),(0,[z0,z251,z1,z2,z4,z5]),(0,[z0,z80,z1,z9,z2,z5])],[(0,[z67,z27,z68,z2,z4,z5]),(0,[z0,z100,z9,z2,z4,z113]),(0,[z0,z1037,z2,z4,z5,z6])],[(0,[z67,z342,z68,z2,z5,z6]),(0,[z0,z1,z2,z1038,z4,z5]),(0,[z0,z1,z1039,z2,z4,z5])]],
   [[(0,[z0,z231,z143,z1,z4,z5]),(0,[z209,z1,z2,z4,z5,z19])],[(0,[z0,z85,z2,z24,z5,z6]),(0,[z85,z2,z116,z24,z5,z6]),(0,[z0,z33,z1,z797,z2,z5])],[(0,[z0,z1,z2,z4,z5,z1040]),(0,[z305,z0,z1,z9,z2,z5]),(0,[z0,z208,z85,z2,z24,z5]),(0,[z0,z327,z1,z455,z4,z5]),(0,[z0,z520,z1,z9,z2,z5])],[(0,[z0,z1,z2,z4,z5,z1041]),(0,[z0,z1,z2,z4,z5,z1042]),(0,[z1043,z0,z1,z2,z5,z6]),(1,[z0,z1,z797,z2,z5]),(0,[z0,z1,z165,z4,z794,z5]),(0,[z0,z1,z9,z2,z5,z938])],[(0,[z0,z1,z2,z4,z5,z1044]),(0,[z0,z9,z2,z4,z5,z312]),(0,[z0,z27,z1,z2,z309,z5])],[(0,[z0,z1,z1045,z2,z4,z5]),(0,[z0,z1,z9,z30,z2,z5])],[(0,[z0,z1,z2,z4,z5,z961]),(0,[z0,z1046,z1,z2,z4,z5]),(0,[z28,z1,z662,z2,z5,z6]),(0,[z0,z1047,z2,z4,z5,z6]),(0,[z0,z1048,z1,z2,z4,z5])],[(0,[z0,z1,z1049,z2,z5,z6]),(0,[z0,z208,z1,z71,z4,z5]),(0,[z0,z1,z2,z1050,z4,z6]),(0,[z0,z1,z9,z2,z792,z5])]],
   [[(0,[z0,z210,z1,z2,z5,z707]),(0,[z28,z27,z1,z2,z223,z5]),(0,[z0,z31,z88,z2,z4,z5]),(0,[z0,z603,z1,z9,z2,z5]),(0,[z0,z85,z2,z169,z24,z6]),(0,[z0,z1,z2,z4,z5,z1051])],[(0,[z965,z0,z342,z1,z2,z5]),(0,[z0,z176,z175,z1,z2,z4]),(0,[z0,z1,z2,z4,z1052,z6]),(0,[z0,z78,z4,z731,z5,z6]),(0,[z465,z0,z2,z4,z5,z442]),(0,[z0,z1,z911,z20,z2,z5]),(0,[z0,z2,z4,z5,z1053,z6]),(0,[z21,z0,z1,z9,z2,z5])],[(0,[z0,z27,z1,z2,z363,z5]),(0,[z0,z1,z2,z4,z5,z1054]),(0,[z0,z1,z729,z2,z4,z104])],[(0,[z0,z1,z2,z4,z5,z1055]),(0,[z327,z1,z4,z116,z5,z6]),(0,[z0,z1,z797,z2,z5,z6])],[(0,[z0,z1,z2,z1056,z5,z6]),(0,[z0,z1,z1057,z2,z4,z6]),(0,[z0,z1,z9,z2,z170,z5]),(0,[z0,z612,z1,z9,z2,z5]),(0,[z0,z1,z2,z182,z6,z949]),(0,[z25,z0,z1,z9,z2,z5])],[(0,[z0,z1,z2,z1058,z5,z6]),(0,[z0,z1,z9,z2,z538,z5]),(0,[z0,z2,z4,z5,z312,z442])],[(0,[z0,z18,z1,z247,z2,z5])],[(0,[z0,z27,z342,z1,z2,z5]),(0,[z0,z1,z2,z4,z5,z1059]),(0,[z0,z1,z9,z2,z5,z473]),(0,[z0,z1,z9,z2,z623,z5]),(0,[z0,z1,z793,z106,z5,z6]),(0,[z0,z1,z2,z1060,z5,z6]),(0,[z0,z1,z682,z4,z5,z148]),(0,[z0,z27,z1,z2,z5,z735])]],
   [[(0,[z0,z1,z1061,z4,z5,z6]),(0,[z1,z2,z37,z167,z5,z6]),(0,[z0,z1,z9,z265,z2,z5]),(0,[z0,z2,z4,z731,z5,z6]),(0,[z0,z31,z2,z4,z5,z50])],[(0,[z0,z1,z1062,z4,z5,z6])],[(0,[z0,z33,z4,z312,z10,z6])],[(0,[z0,z135,z1,z2,z4,z6])],[(0,[z0,z284,z143,z1,z4,z6]),(0,[z0,z1,z9,z2,z5,z487]),(0,[z0,z1,z1063,z2,z4,z5]),(0,[z0,z1,z4,z5,z1064,z6])],[(0,[z0,z1,z2,z4,z5,z1065]),(0,[z1066,z0,z1,z2,z4,z5]),(0,[z0,z1,z9,z71,z24,z5]),(0,[z0,z1,z2,z6,z949,z64])],[(0,[z0,z1,z2,z1067,z5,z6]),(0,[z0,z1,z2,z4,z5,z1068]),(0,[z0,z1069,z1,z2,z4,z6]),(0,[z0,z1,z2,z384,z5,z6]),(0,[z0,z31,z90,z2,z4,z5])],[(0,[z0,z1,z576,z2,z24,z5]),(0,[z1,z2,z4,z5,z6,z1070]),(0,[z0,z96,z1,z9,z2,z5])]],
   [[(0,[z0,z711,z2,z4,z5,z6]),(0,[z0,z1071,z1,z2,z4,z5]),(0,[z0,z1,z23,z9,z2,z5]),(0,[z0,z1,z2,z4,z5,z1072])],[(0,[z0,z1073,z1,z2,z4,z5]),(0,[z0,z27,z1,z2,z490,z5]),(0,[z135,z1,z2,z4,z116,z6]),(0,[z0,z1,z81,z9,z106,z5]),(0,[z0,z18,z27,z243,z1,z5]),(0,[z0,z80,z1,z2,z6,z949]),(0,[z929,z1,z9,z2,z4,z5])],[(0,[z0,z1074,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z1075,z6]),(0,[z190,z0,z458,z4,z5,z6])],[(0,[z0,z1,z1076,z2,z5,z6]),(0,[z0,z1,z9,z2,z673,z5]),(0,[z0,z1,z2,z4,z1077,z6]),(0,[z0,z1,z9,z212,z2,z5])],[(0,[z138,z1,z30,z2,z5,z139]),(0,[z268,z0,z1,z32,z2,z5]),(0,[z465,z0,z9,z2,z4,z5]),(0,[z0,z1,z9,z2,z482,z5]),(0,[z0,z1,z300,z4,z5,z148]),(0,[z0,z80,z1,z2,z73,z6])],[(0,[z54,z1,z9,z2,z4,z102]),(0,[z0,z1078,z1,z2,z4,z5]),(0,[z0,z1,z1079,z4,z5,z6])],[(0,[z215,z1,z71,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1080])],[(0,[z0,z1,z9,z908,z2,z5]),(0,[z0,z27,z327,z1,z4,z5]),(0,[z0,z80,z1,z2,z664,z6])]],
   [[(1,[z1,z748,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1081]),(0,[z0,z1,z2,z4,z5,z1082]),(0,[z0,z1,z2,z4,z1083,z5]),(0,[z0,z203,z192,z2,z4,z5])],[(0,[z0,z342,z1,z9,z2,z5]),(0,[z0,z231,z175,z1,z2,z4]),(0,[z215,z1,z9,z2,z4,z5]),(0,[z1084,z1,z2,z4,z5,z6]),(0,[z0,z1085,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z1086]),(0,[z1,z2,z4,z5,z151,z713]),(0,[z0,z1087,z1,z2,z4,z6]),(0,[z1088,z1,z2,z4,z5,z6])],[(0,[z0,z1,z9,z2,z363,z5]),(0,[z0,z1,z2,z4,z1089,z6]),(0,[z0,z342,z175,z1,z2,z6]),(0,[z401,z0,z1,z9,z2,z5])],[(0,[z8,z0,z23,z2,z5,z6]),(0,[z465,z0,z2,z482,z5,z6])],[(0,[z0,z1,z1090,z2,z4,z5]),(0,[z0,z1,z2,z4,z1091,z6]),(0,[z0,z1,z1092,z2,z5,z6])],[(1,[z0,z2,z4,z5,z827]),(0,[z0,z1,z2,z4,z5,z334])],[(0,[z0,z1,z2,z4,z5,z1093]),(0,[z0,z1,z4,z5,z1094,z6]),(0,[z0,z27,z1,z32,z2,z5]),(0,[z0,z1,z1095,z2,z5,z6])]],
   [[(0,[z67,z667,z2,z4,z5,z6]),(0,[z0,z1,z9,z2,z5,z294]),(0,[z209,z0,z33,z1,z4,z10]),(0,[z0,z1,z1096,z2,z482,z5]),(0,[z0,z1,z9,z2,z5,z334])],[(0,[z0,z1,z2,z4,z5,z1097]),(0,[z0,z1,z2,z4,z5,z1098]),(0,[z0,z2,z4,z712,z163,z6])],[(0,[z0,z1,z1099,z2,z4,z5]),(0,[z0,z1,z9,z2,z625,z5]),(0,[z0,z1,z793,z81,z5,z6]),(0,[z0,z1,z2,z4,z5,z1100]),(0,[z0,z221,z1,z2,z4,z73])],[(0,[z0,z27,z1,z2,z169,z4]),(0,[z0,z27,z1,z2,z549,z5]),(0,[z0,z27,z1,z2,z384,z5]),(0,[z1101,z1,z2,z4,z5,z6]),(0,[z33,z1,z4,z19,z10,z6])],[(0,[z0,z1,z2,z4,z1102,z6]),(0,[z1103,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z1104,z5,z6]),(0,[z0,z1,z2,z4,z5,z1105]),(0,[z213,z0,z1,z2,z5,z162]),(0,[z41,z1,z2,z4,z150,z6]),(0,[z8,z0,z23,z9,z2,z5]),(0,[z0,z1,z2,z1106,z5,z6])],[(0,[z0,z1,z866,z2,z4,z5]),(0,[z0,z1,z9,z2,z167,z5]),(0,[z305,z0,z1,z30,z2,z5]),(0,[z0,z1,z9,z2,z331,z5]),(0,[z305,z1,z197,z2,z4,z5])],[(0,[z0,z1107,z1,z2,z4,z5]),(0,[z0,z1,z2,z1108,z5,z6]),(0,[z0,z1,z71,z4,z5,z6]),(0,[z0,z1,z9,z2,z5,z559]),(0,[z0,z27,z1,z2,z75,z5])],[(0,[z0,z1,z2,z5,z6,z1109]),(0,[z0,z1110,z1,z2,z4,z5]),(0,[z0,z860,z2,z4,z5,z6]),(0,[z62,z0,z1,z9,z2,z5]),(0,[z0,z1,z793,z2,z5,z6]),(0,[z0,z33,z1,z20,z10,z6])]],
   [[(0,[z1111,z0,z1,z2,z4,z5]),(0,[z28,z251,z1,z2,z223,z5]),(0,[z1112,z1,z2,z4,z5,z6]),(0,[z0,z1,z639,z9,z2,z5]),(0,[z0,z1,z32,z2,z5,z101])],[(0,[z0,z1,z9,z2,z4,z5]),(0,[z0,z222,z176,z1,z4,z5]),(0,[z0,z1,z2,z4,z1113,z6]),(0,[z0,z1,z2,z4,z5,z1114]),(0,[z0,z1115,z2,z4,z5,z6]),(0,[z0,z135,z1,z9,z2,z5]),(0,[z0,z2,z4,z5,z1116,z6]),(0,[z0,z27,z1,z2,z565,z5])],[(0,[z0,z1,z2,z1117,z5,z6]),(0,[z0,z27,z1,z2,z395,z5]),(0,[z0,z1,z9,z179,z2,z5]),(0,[z0,z1,z2,z4,z5,z1118]),(0,[z0,z117,z1,z4,z199,z5]),(0,[z0,z1,z9,z2,z495,z5])],[(0,[z0,z1,z2,z173,z5,z461]),(0,[z0,z27,z143,z1,z4,z5]),(0,[z0,z284,z1,z9,z2,z4]),(0,[z0,z2,z482,z5,z312,z6])],[(0,[z0,z342,z143,z1,z5,z6]),(0,[z0,z1,z1119,z2,z4,z5]),(0,[z1120,z1,z2,z4,z5,z6]),(0,[z1121,z1,z2,z4,z5,z6]),(0,[z92,z0,z2,z4,z233,z5]),(0,[z0,z27,z1,z20,z2,z5])],[(0,[z0,z284,z210,z1,z2,z6]),(0,[z0,z1,z2,z4,z777,z6]),(0,[z0,z1,z9,z2,z636,z5]),(0,[z0,z1,z2,z4,z5,z1122]),(0,[z0,z1,z2,z4,z670,z109]),(0,[z108,z0,z1,z2,z4,z107])],[(0,[z0,z222,z1,z9,z4,z5]),(0,[z1123,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z1124,z5,z6])],[(0,[z0,z1125,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1126])]],
   [[(0,[z342,z29,z1,z2,z5,z6]),(0,[z215,z85,z1,z2,z5,z6])],[(0,[z0,z1,z2,z1127,z4,z6]),(0,[z1,z2,z4,z5,z713,z6]),(0,[z0,z135,z1,z455,z2,z4]),(0,[z1,z2,z4,z5,z6,z1128]),(0,[z0,z1,z2,z482,z5,z6])],[(0,[z0,z27,z1,z2,z173,z5]),(0,[z0,z1,z2,z1129,z5,z6]),(0,[z0,z1,z2,z4,z5,z1130]),(0,[z0,z1,z2,z4,z5,z1131]),(0,[z0,z456,z1,z9,z2,z5]),(0,[z0,z1,z455,z2,z169,z4]),(0,[z681,z0,z1,z179,z2,z5])],[(0,[z0,z1,z2,z4,z5,z461]),(0,[z213,z1,z2,z37,z5,z294])],[(0,[z0,z1,z2,z490,z5,z6]),(0,[z0,z1,z2,z75,z5,z294]),(0,[z0,z1,z9,z2,z358,z5]),(0,[z257,z2,z4,z5,z312,z6]),(0,[z0,z80,z1,z9,z2,z64]),(0,[z0,z1,z2,z5,z6,z949]),(0,[z0,z1,z2,z75,z5,z334])],[(0,[z0,z1,z1132,z2,z4,z5]),(0,[z0,z1,z1096,z2,z4,z5]),(0,[z0,z80,z1,z9,z2,z73])],[(0,[z0,z143,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1133]),(0,[z0,z1,z1134,z2,z5,z6]),(0,[z1,z2,z169,z4,z116,z6]),(0,[z1,z2,z4,z1135,z5,z6]),(0,[z398,z0,z1,z32,z2,z5]),(0,[z0,z1,z2,z4,z104,z73])],[(0,[z0,z1,z2,z363,z5,z461]),(1,[z0,z806,z2,z5,z6]),(0,[z0,z1,z2,z24,z5,z162]),(0,[z0,z1,z2,z4,z5,z1136])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 527) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 527).take 524) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1051).take 144) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1195)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [527, 524, 144] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 106).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 106).take 104).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 210).take 46).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [106, 104, 46] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_nil pcend)))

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

end PEqualNP.Outside.L_meta_84791

theorem PEqualNP.Outside.L_meta_84791 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132288 * 2 ^ 32 + 3934816256) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132288 * 2 ^ 32 + 3934816256) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_84791.solve