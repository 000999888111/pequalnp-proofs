import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_84419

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
  Nat.testBit (3903383688 * 2 ^ 32 + 3902842880) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x0014d835b05b6b68#64 ++ 0x0000a6c1ad82db5b#64 ++ 0xfe3ff87ff0ffffff#64 ++ 0xf7f1ffc3ff87ffff#64 : BitVec 256),
   (0x0aca2b8ad72f18a5#64 ++ 0x2056515c56b978c5#64 ++ 0xbfce3f8fff3f18ed#64 ++ 0xfdfe71fc7ff9f8c7#64 : BitVec 256),
   (0x856345d38b85bd03#64 ++ 0x042b1a2e9c5c2de8#64 ++ 0xeff3c7f38fc7ff16#64 ++ 0xbf7f9e3f9c7e3ff8#64 : BitVec 256),
   (0x57bc06ec0df016c0#64 ++ 0x92bde037606f80b6#64 ++ 0x3ffc07fc0ff81ff8#64 ++ 0xd9ffe03fe07fc0ff#64 : BitVec 256),
   (0x3bffb8000efec000#64 ++ 0x71dffdc00077f600#64 ++ 0xcbfff8000fffe01f#64 ++ 0x1e5fffc0007fff00#64 : BitVec 256),
   (0xfdfff77f60000000#64 ++ 0x0fefffbbfb000000#64 ++ 0x0dfffffff000001f#64 ++ 0xe06fffffff800000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [11, 7]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [10, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x00000800100a0020 0x0000004000805001 0x100c380c703800e9 0x408061c06381c007

def z1 : W := mkw 0x0014d835b05b6b68 0x0000a6c1ad82db5b 0xfe3ff87ff0ffffff 0xf7f1ffc3ff87ffff

def z2 : W := mkw 0x0aca2b8ad72f18a5 0x2056515c56b978c5 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z3 : W := mkw 0x3bffb8000efec000 0x71dffdc00077f600 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z4 : W := mkw 0x57bc06ec0df016c0 0x92bde037606f80b6 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z5 : W := mkw 0x856345d38b85bd03 0x042b1a2e9c5c2de8 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z6 : W := mkw 0xfdfff77f60000000 0x0fefffbbfb000000 0x0dfffffff000001f 0xe06fffffff800000

def z7 : W := mkw 0x000043bff1013bed 0x0000021dff8809df 0x340007fff0001fe0 0xe1a0003fff8000ff

def z8 : W := mkw 0x5534d47528d06748 0x92a9a6a3a946833a 0x4031c07000c0e712 0x02018e0380060738

def z9 : W := mkw 0x02000880972f18a5 0x2010004404b978c5 0xb20000000f3f18e0 0x1d9000000079f8c7

def z10 : W := mkw 0x5ffe2feedfff1ee5 0xb2fff17f76fff8f7 0xbffe3fffffff1ffd 0xfdfff1fffffff8ff

def z11 : W := mkw 0x2a43b8000efec000 0x71521dc00077f600 0xc203f8000fffe007 0x1e101fc0007fff00

def z12 : W := mkw 0x55bc066c00000000 0x02ade03360000000 0x0dfc07fc00000018 0xc06fe03fe0000000

def z13 : W := mkw 0x00000800900b0820 0x0000004004805841 0xbe0e380ff03f18ed 0xf5f071c07f81f8c7

def z14 : W := mkw 0x840045d381013d03 0x0420022e9c0809e8 0x240007f380001f00 0xa120003f9c0000f8

def z15 : W := mkw 0x57bcdefdbdfb7fe8 0x92bde6f7edefdbff 0xffffffffffffffff 0xffffffffffffffff

def z16 : W := mkw 0xfdeb67dbcb85bd03 0x0fef5b3ede5c2de8 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z17 : W := mkw 0x2acbb800062ec000 0x61565dc000317600 0xcbcff8000f3fe00f 0x1e5e7fc00079ff00

def z18 : W := mkw 0x5534046408d00640 0x92a9a02320468032 0x0030007000c00710 0x0001800380060038

def z19 : W := mkw 0xc56347ff8b85bfc3 0x862b1a3ffc5c2dfe 0xfff3c7ff8fc7fff6 0xffff9e3ffc7e3fff

def z20 : W := mkw 0x020008000efec000 0x701000400077f600 0xc20000000fffe000 0x1e100000007fff00

def z21 : W := mkw 0x0014d835305a4268 0x0000a6c1a982d213 0x1c3ff87ff03800ff 0xe0e1ffc3ff81c007

def z22 : W := mkw 0x00000800900b0820 0x0000004004805841 0xb2000000003f18e0 0x159000000001f8c7

def z23 : W := mkw 0x852145d38981bd03 0x04290a2e9c4c0de8 0x6431c7f380c0ff12 0xa3218e3f9c0607f8

def z24 : W := mkw 0x3bffb9828fffd801 0x71dffdcc147ffec0 0xefffff838ffff81f 0xbf7ffffc1c7fffc0

def z25 : W := mkw 0x88436913d20fa927 0x24421b489e907d49 0xc003f803f007e007 0x26001fc01f803f00

def z26 : W := mkw 0x8feb6fdbdfafbda7 0x247f5b7edefd7ded 0xffffffffffffffff 0xffffffffffffffff

def z27 : W := mkw 0x3bffb8808ffffd03 0x71dffdc4047fffe8 0xebfff8000fffff1f 0x1f5fffc0007ffff8

def z28 : W := mkw 0x0000401100002100 0x0000020088000108 0x4031c07000c0e712 0x02018e0380060738

def z29 : W := mkw 0x856305c20b849403 0x042b182e105c24a0 0x01c007800f000000 0x080e003c00780000

def z30 : W := mkw 0x08ca230a40000000 0x0046511852000000 0x0dce3f8ff000000d 0xe06e71fc7f800000

def z31 : W := mkw 0x0a882a08542a00a4 0x2054415042a15005 0x100c380c703800e9 0x408061c06381c007

def z32 : W := mkw 0x85634dd39b8fbd23 0x042b1a6e9cdc7de9 0xffffffffffffffff 0xffffffffffffffff

def z33 : W := mkw 0x0000401180012900 0x000002008c000948 0xee33c07380c7ff16 0xb7719e039c063ff8

def z34 : W := mkw 0x3beb238a4fa49085 0x71df591c527d2484 0x01c007800f000000 0x080e003c00780000

def z35 : W := mkw 0x0288028805201080 0x0014401440290084 0x3fcc078c0f3818e8 0xd9fe603c6079c0c7

def z36 : W := mkw 0x7fffbeec0ffed6c0 0xf3fffdf7607ff6b6 0xfffffffc0fffffff 0xdfffffffe07fffff

def z37 : W := mkw 0x020000000cf00000 0x1010000000678000 0x020000000ff80000 0x18100000007fc000

def z38 : W := mkw 0x040004c001001400 0x00200026000800a0 0x240007f000001f00 0x8120003f800000f8

def z39 : W := mkw 0x00149800905b6b68 0x0000a4c00482db5b 0xfa3ff80000ffffff 0x17d1ffc00007ffff

def z40 : W := mkw 0x0014d03520506348 0x0000a681a902831a 0x4031c07000c0e712 0x02018e0380060738

def z41 : W := mkw 0x0aca238a47241085 0x2056511c52392084 0x01c007800f000000 0x080e003c00780000

def z42 : W := mkw 0x020008809dfb7fe8 0x9010004404efdbff 0xf20000000fffffe0 0x1f900000007fffff

def z43 : W := mkw 0xa857f13760000000 0x0d42bf89bb000000 0x0c3ff87ff000001f 0xe061ffc3ff800000

def z44 : W := mkw 0xffffffffffffd8a5 0x7ffffffffffffec5 0xfffffffffffff8ff 0xffffffffffffffc7

def z45 : W := mkw 0xc40047fff10118a5 0x0e20023fff8808c5 0x340007fff00018e0 0xe1a0003fff8000c7

def z46 : W := mkw 0x0043000002048000 0x0002180000102400 0xc003c0000007e006 0x06001e0000003f00

def z47 : W := mkw 0x00149800005a4000 0x0000a4c00002d200 0xca3ff80000ffe01f 0x1651ffc00007ff00

def z48 : W := mkw 0x13bc00000cf00000 0x109de00000678000 0x0bfc00000ff80018 0x185fe000007fc000

def z49 : W := mkw 0x55bcd67d20000000 0x02ade6b3e9000000 0x0dfffffff000001f 0xe06fffffff800000

def z50 : W := mkw 0x0aca2800062e0000 0x2056514000317000 0x8bce38000f3f000d 0x1c5e71c00079f800

def z51 : W := mkw 0x39ffb00000000000 0x01cffd8000000000 0x09fff8000000001f 0x004fffc000000000

def z52 : W := mkw 0x39ffb0000a848000 0x01cffd8000542400 0xcbfff8000fc7e01f 0x1e5fffc0007e3f00

def z53 : W := mkw 0x0000d01120006108 0x0000068089000308 0x4001c0000000e002 0x02000e0000000700

def z54 : W := mkw 0x7fffbc640efec640 0xf3fffde32077f632 0xcbfff8700fffe71f 0x1e5fffc3807fff38

def z55 : W := mkw 0x0aca238a47241085 0x2056511c52392084 0x0dce3f8fff00000d 0xe86e71fc7ff80000

def z56 : W := mkw 0x0000030a40000000 0x0000001852000000 0x0400078ff0000000 0xe020003c7f800000

def z57 : W := mkw 0x3135900008d0c000 0x5189ac8000468600 0x4031c00000c0e012 0x02018e0000060700

def z58 : W := mkw 0x0000d811b00b6928 0x000006c08d805b49 0xc003f803f007e007 0x26001fc01f803f00

def z59 : W := mkw 0x7fffbe6c0efec000 0x73fffdf36077f600 0xcffffffc0fffe01f 0xde7fffffe07fff00

def z60 : W := mkw 0x072004c00df016c0 0x90390026006f80b6 0x3ff007f00ff81ff0 0x99ff803f807fc0ff

def z61 : W := mkw 0x789cb22c60000000 0x0bc4e59163000000 0x000c380c70000009 0x400061c063800000

def z62 : W := mkw 0x856305c20b849403 0x042b182e105c24a0 0xcbf3c7800fc7e016 0x1e5f9e3c007e3f00

def z63 : W := mkw 0x3bfff8352efec000 0x71dfffc1a977f600 0xcffff87fffffe01f 0xfe7fffc3ffffff00

def z64 : W := mkw 0x0014403580512b40 0x0000a201ac02895a 0xfe3fc07f80fffffe 0xf7f1fe03fc07ffff

def z65 : W := mkw 0xa843f11360000000 0x0d421f889b000000 0x0003f803f0000007 0x20001fc01f800000

def z66 : W := mkw 0xfffff7ff6df016c0 0x9fffffbffb6f80b6 0x3ffffffffff81fff 0xf9ffffffffffc0ff

def z67 : W := mkw 0xfdffff7f705a4268 0x0feffffbfb82d213 0x1dfffffff03800ff 0xe0efffffff81c007

def z68 : W := mkw 0x5a9c2a2c547a02e4 0xb2d4e15162a3d017 0x100c380c703800e9 0x408061c06381c007

def z69 : W := mkw 0x8deb675b40000000 0x046f5b3ada000000 0x0dfffffff000001f 0xe06fffffff800000

def z70 : W := mkw 0x7014902420000000 0x0b80a48121000000 0x0000000000000000 0x0000000000000000

def z71 : W := mkw 0x7ffffefdbfffffe8 0xf3fffff7edffffff 0xffffffffffffffff 0xffffffffffffffff

def z72 : W := mkw 0x856345538a85ad03 0x042b1a2a9c542d68 0xc033c07380c7e716 0x26019e039c063f38

def z73 : W := mkw 0x00000800905b6b68 0x000000400482db5b 0xfe0e380ff0ffffed 0xf7f071c07f87ffff

def z74 : W := mkw 0x0a422982d72f18a5 0x2052114c16b978c5 0xb2023803ff3f18e5 0x3d9011c01ff9f8c7

def z75 : W := mkw 0x00004811905b6b68 0x000002408c82db5b 0xfe33c07380fffff6 0xb7f19e039c07ffff

def z76 : W := mkw 0x7adebbaef72f18a5 0x2bd6f5dd77b978c5 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z77 : W := mkw 0x017798000adec000 0x000bbcc00056f600 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z78 : W := mkw 0x8577ddf7bbdfff6b 0x042bbeefbddefffb 0xffffffffffffffff 0xffffffffffffffff

def z79 : W := mkw 0x016300000a848000 0x000b180000542400 0xcbf3c0000fc7e016 0x1e5f9e00007e3f00

def z80 : W := mkw 0xd7ff47ff8ff5bfc3 0x96bffa3ffc7fadfe 0xffffc7ff8ffffffe 0xfffffe3ffc7fffff

def z81 : W := mkw 0x3bfff835beffeb68 0x71dfffc1adf7ff5b 0xfffff87fffffffff 0xffffffc3ffffffff

def z82 : W := mkw 0x2843b800020ec000 0x61421dc000107600 0xc003f8000007e007 0x06001fc000003f00

def z83 : W := mkw 0x856345530880a502 0x042b1a2a98440528 0x4df3c7f380c0e716 0xa26f9e3f9c060738

def z84 : W := mkw 0x0000000090010820 0x0000000004800841 0x3400000ff00018e0 0xe1a000007f8000c7

def z85 : W := mkw 0x00004035b0012b68 0x00000201ad80095b 0x3400007ff0001fe0 0xe1a00003ff8000ff

def z86 : W := mkw 0x3beb20000ea48000 0x71df590000752400 0x01c000000f000000 0x080e000000780000

def z87 : W := mkw 0x00149824305a4268 0x0000a4c12182d213 0x100c380c703800e9 0x408061c06381c007

def z88 : W := mkw 0x529c022c047002c0 0x9294e01160238016 0x100c000c003800e8 0x408060006001c007

def z89 : W := mkw 0x00000800905b6b68 0x000000400482db5b 0xf200000000ffffe0 0x179000000007ffff

def z90 : W := mkw 0x0014d03520000000 0x0000a681a9000000 0x0c3ff87ff000001f 0xe061ffc3ff800000

def z91 : W := mkw 0x016300808b85bd03 0x000b1804045c2de8 0xebf3c0000fc7ff16 0x1f5f9e00007e3ff8

def z92 : W := mkw 0x0014d835b05b6b68 0x0000a6c1ad82db5b 0xd00ff80ff03fe0ef 0x66807fc07f81ff07

def z93 : W := mkw 0xc40047ff81013fc3 0x8620023ffc0809fe 0x340007ff80001fe0 0xe1a0003ffc0000ff

def z94 : W := mkw 0xf521044000000000 0x0fa9082200000000 0x0000000000000000 0x0000000000000000

def z95 : W := mkw 0xffffbf4a4efec000 0x7ffffdfa5277f600 0xcbffff800fffe01f 0x1e5ffffc007fff00

def z96 : W := mkw 0xf535d47520000000 0x0fa9aea3a9000000 0x0031c07000000012 0x00018e0380000000

def z97 : W := mkw 0xffffff7f6efec000 0x7ffffffbfb77f600 0xcfffffffffffe01f 0xfe7fffffffffff00

def z98 : W := mkw 0xbffffdd38ffffd03 0x75ffffee9c7fffe8 0xeffffff38fffff1f 0xbf7fffff9c7ffff8

def z99 : W := mkw 0x0014002400500240 0x0000a00120028012 0x3e3c007c00f81ff8 0xd1f1e003e007c0ff

def z100 : W := mkw 0x2857f835b25feb68 0x6142bfc1ad92ff5b 0xfe3ff87ff0ffffff 0xf7f1ffc3ff87ffff

def z101 : W := mkw 0x0000038ad10118a5 0x0000001c568808c5 0x3400078ff00018e0 0xe1a0003c7f8000c7

def z102 : W := mkw 0x440046fdb1013fe8 0x82200237ed8809ff 0x340007fff0001fe0 0xe1a0003fff8000ff

def z103 : W := mkw 0xfdeb274a40000000 0x0fef593a52000000 0x01c0078000000000 0x000e003c00000000

def z104 : W := mkw 0x39ffb30a40000000 0x01cffd9852000000 0x0dffff8ff000001f 0xe06ffffc7f800000

def z105 : W := mkw 0x5fea27ca4fa41485 0xb2ff513e527d20a4 0x01c007800f000000 0x080e003c00780000

def z106 : W := mkw 0x852144510880a502 0x04290a2288440528 0x4031c07000c0e712 0x02018e0380060738

def z107 : W := mkw 0xfdfff77f60500240 0x0fefffbbfb028012 0x3ffffffff0f81fff 0xf1ffffffff87c0ff

def z108 : W := mkw 0x0000d01120000000 0x0000068089000000 0x0003f803f0000007 0x20001fc01f800000

def z109 : W := mkw 0x856345d383051801 0x042b1a2e9c1828c0 0xaff3c7f38f071816 0xbd7f9e3f9c7838c0

def z110 : W := mkw 0x052004c009801400 0x00290026004c00a0 0x2ff007f00fc01f10 0x997f803f807e00f8

def z111 : W := mkw 0x804341138205a903 0x04021a089c102d48 0xc003c0038007e006 0x26001e001c003f00

def z112 : W := mkw 0xffffff7ffeffeb68 0x7ffffffbfff7ff5b 0xffffffffffffffff 0xffffffffffffffff

def z113 : W := mkw 0x0aca238a47241085 0x2056511c52392084 0x3fcc078c0f3818e8 0xd9fe603c6079c0c7

def z114 : W := mkw 0x3bffb8243efec268 0x71dffdc121f7f613 0xdbfff80c7fffe0ff 0x5edfffc063ffff07

def z115 : W := mkw 0x021400a40df016c0 0x9010a005206f80b6 0x3e3c007c0ff81ff8 0xd9f1e003e07fc0ff

def z116 : W := mkw 0x016301828b859801 0x000b180c145c2cc0 0xeff3c7838fc7f816 0xbf7f9e3c1c7e3fc0

def z117 : W := mkw 0xf577d57720000000 0x0fabbeabb9000000 0x0df3c7f380000016 0xa06f9e3f9c000000

def z118 : W := mkw 0x08ca2b0ad20f0825 0x2046515856907841 0x8dce3f8ff007000d 0xe46e71fc7f803800

def z119 : W := mkw 0x052044d189813d00 0x002902268c4c09e8 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z120 : W := mkw 0x57a806c80da01480 0x92bd4036406d00a4 0x01c007800f000000 0x080e003c00780000

def z121 : W := mkw 0x3fffbcc00ffed400 0x71fffde6007ff6a0 0xeffffff00fffff1f 0x9f7fffff807ffff8

def z122 : W := mkw 0x0042419383053901 0x0002120c9c1829c8 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z123 : W := mkw 0x020008809fff1ee5 0xb010004404fff8f7 0xb20000000fff1fe0 0x1d900000007ff8ff

def z124 : W := mkw 0xfdfff77f6a848000 0x0fefffbbfb542400 0xcfffffffffc7e01f 0xfe7ffffffffe3f00

def z125 : W := mkw 0x02000880977f7bed 0x2010004404bbfbdf 0xf20000000fffffe0 0x1f900000007fffff

def z126 : W := mkw 0x0adefbbff77f7bed 0x2056f7ddffbbfbdf 0xffffffffffffffff 0xffffffffffffffff

def z127 : W := mkw 0xbfeb65d38fa5bd03 0x75ff5b2e9c7d2de8 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z128 : W := mkw 0x0000008001001000 0x0000000400080080 0x2fc007800f001800 0x997e003c007800c0

def z129 : W := mkw 0x00000800920f0825 0x2000004004907841 0x8000000000070000 0x0400000000003800

def z130 : W := mkw 0x020000800df016c0 0x90100004006f80b6 0x320000000ff81fe0 0x19900000007fc0ff

def z131 : W := mkw 0x0a9cba2c747a42ec 0x2054e5d163a3d217 0x100c380c703800e9 0x408061c06381c007

def z132 : W := mkw 0x8521044008808402 0x0429082200440420 0x0000000000000000 0x0000000000000000

def z133 : W := mkw 0x0014002400500240 0x0000a00120028012 0x0030007000c00710 0x0001800380060038

def z134 : W := mkw 0xfdffff7ff05b6b68 0x0feffffbff82db5b 0xfffffffff0ffffff 0xf7ffffffff87ffff

def z135 : W := mkw 0xc400477f60000000 0x0e20023bfb000000 0x040007fff0000000 0xe020003fff800000

def z136 : W := mkw 0x08def33f60000000 0x0046f799fb000000 0x0dfffffff000001f 0xe06fffffff800000

def z137 : W := mkw 0x856305c20b849403 0x042b182e105c24a0 0x2ff007f00fc01f10 0x997f803f807e00f8

def z138 : W := mkw 0x056304c00b849400 0x002b1826005c24a0 0xeff3c7f00fc7ff16 0x9f7f9e3f807e3ff8

def z139 : W := mkw 0x55bc06ec010016c0 0x82ade037600800b6 0x3dfc07fc00001ff8 0xc1efe03fe00000ff

def z140 : W := mkw 0x0000d811b00b6928 0x000006c08d805b49 0xee33f873f0c7ff17 0xb7719fc39f863ff8

def z141 : W := mkw 0x440006c801001480 0x82200036400800a4 0x0000078000000000 0x0000003c00000000

def z142 : W := mkw 0x844245d383053d03 0x0422122e9c1829e8 0xafc207f38f071f04 0xbd7e103f9c7838f8

def z143 : W := mkw 0x02000800142a00a4 0x2010004000a15005 0x10000000003800e0 0x008000000001c007

def z144 : W := mkw 0xb9fff11360000000 0x0dcfff889b000000 0x09fff803f000001f 0x204fffc01f800000

def z145 : W := mkw 0xd7bc47ff8df13fc3 0x96bde23ffc6f89fe 0x3ffc07ff8ff81ff8 0xf9ffe03ffc7fc0ff

def z146 : W := mkw 0x856345d309801400 0x042b1a2e984c00a0 0x2ff3c7f38fc01f16 0xb97f9e3f9c7e00f8

def z147 : W := mkw 0xa843210240000000 0x0d42190812000000 0x0000000000000000 0x0000000000000000

def z148 : W := mkw 0xdfff6fffdfffbfe7 0xb6fffb7ffefffdff 0xffffffffffffffff 0xffffffffffffffff

def z149 : W := mkw 0x33bd90000cf0c000 0x519dec8000678600 0x4bfdc0000ff8e01a 0x1a5fee00007fc700

def z150 : W := mkw 0x08422902d20f0825 0x2042114816907841 0x80023803f0070005 0x240011c01f803800

def z151 : W := mkw 0x0000000008d00640 0x9000000000468032 0x0000000000c00700 0x0000000000060038

def z152 : W := mkw 0x08defb3ff05b6b68 0x0046f7d9ff82db5b 0xfffffffff0ffffff 0xf7ffffffff87ffff

def z153 : W := mkw 0x0200008005201080 0x0010000400290084 0x320000000f3818e0 0x199000000079c0c7

def z154 : W := mkw 0x0014d835205a4000 0x0000a6c1a902d200 0xce3ff87ff0ffe01f 0xf671ffc3ff87ff00

def z155 : W := mkw 0x3135900000000000 0x0189ac8000000000 0x0031c00000000012 0x00018e0000000000

def z156 : W := mkw 0x3bffb8800ffed6c0 0xf1dffdc4007ff6b6 0xfbfff8000fffffff 0x1fdfffc0007fffff

def z157 : W := mkw 0x0000002430000268 0x0000000121800013 0x1000000c700000e0 0x4080000063800007

def z158 : W := mkw 0x3bffbb8adfffd8a5 0x71dffddc56fffec5 0xffffff8ffffff8ff 0xfffffffc7fffffc7

def z159 : W := mkw 0x8feb27ca4fa49487 0x247f593e527d24a4 0x01c007800f000000 0x080e003c00780000

def z160 : W := mkw 0x844345d38305bd03 0x04221a2e9c182de8 0xe403c7f38007ff06 0xa7201e3f9c003ff8

def z161 : W := mkw 0xffffffff6ffed6c0 0xfffffffffb7ff6b6 0xffffffffffffffff 0xffffffffffffffff

def z162 : W := mkw 0x000000808b85bd03 0x00000004045c2de8 0xe20000000fc7ff00 0x1f100000007e3ff8

def z163 : W := mkw 0x856345530a848000 0x042b1a2a98542400 0xcff3c7f38fc7e016 0xbe7f9e3f9c7e3f00

def z164 : W := mkw 0x0042010200000000 0x0002100810000000 0x0dc2078380000004 0xa06e103c1c000000

def z165 : W := mkw 0x3bffbb8ad72f18a5 0x21dffddc56b978c5 0xbfffff8fff3f18ff 0xfdfffffc7ff9f8c7

def z166 : W := mkw 0xd5ff477f00000000 0x06affa3bf8000000 0x0dffc7ff8000001e 0xe06ffe3ffc000000

def z167 : W := mkw 0x7bffba2c6efec000 0x7bdffdd16377f600 0xcbfff80c7fffe01f 0x5e5fffc063ffff00

def z168 : W := mkw 0xc414d77f60000000 0x0e20a6bbfb000000 0x0c3ffffff000001f 0xe061ffffff800000

def z169 : W := mkw 0x77bd96ec0df0d6c0 0xd3bdecb7606f86b6 0x7ffdc7fc0ff8fffa 0xdbffee3fe07fc7ff

def z170 : W := mkw 0xfdfff77f6880a502 0x0fefffbbfb440528 0x4dfffffff0c0e71f 0xe26fffffff860738

def z171 : W := mkw 0xfdffff7f620ec000 0x6feffffbfb107600 0xcdfffffff007e01f 0xe66fffffff803f00

def z172 : W := mkw 0x389cb00000000000 0x01c4e58000000000 0x000c380000000009 0x000061c000000000

def z173 : W := mkw 0x13bc98000cfa4000 0x109de4c00067d200 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z174 : W := mkw 0x0014d03520506348 0x0000a681a902831a 0x7e3dc07c00f8fffa 0xd3f1ee03e007c7ff

def z175 : W := mkw 0x840047dbd1013da7 0x0420023ede8809ed 0x340007fff0001fe0 0xe1a0003fff8000ff

def z176 : W := mkw 0x8414ddf7b15b7f6b 0x0420a6efbd8adbfb 0xfe3ffffff0ffffff 0xf7f1ffffff87ffff

def z177 : W := mkw 0x8043d913b20fe92b 0x04021ec89d907f49 0xc003f803f007e007 0x26001fc01f803f00

def z178 : W := mkw 0x0014d835305a6368 0x0000a6c1a982d31b 0x503df87c70f8e7fb 0x4281efc3e387c73f

def z179 : W := mkw 0x317790000ad4c000 0x518bbc800056a600 0xcbf3c0000fc7e016 0x1e5f9e00007e3f00

def z180 : W := mkw 0xa843f913f20f0825 0x2d421fc89f907841 0x8003f803f0070007 0x24001fc01f803800

def z181 : W := mkw 0x0aca2a08562e00a4 0x2056515042b17005 0x9bce380c7f3f00ed 0x5cde71c063f9f807

def z182 : W := mkw 0xfffff77f6cf00000 0x1fffffbbfb678000 0x0ffffffffff8001f 0xf87fffffffffc000

def z183 : W := mkw 0x0014d835b05b6b68 0x0000a6c1ad82db5b 0xf231c07000fffff2 0x17918e038007ffff

def z184 : W := mkw 0x816341138a85a903 0x040b1a089c542d48 0xcbf3c0038fc7e016 0x3e5f9e001c7e3f00

def z185 : W := mkw 0x00000080010016c0 0x80000004000800b6 0x3000000000001fe0 0x01800000000000ff

def z186 : W := mkw 0x0aca238a45201080 0x0056511c52290084 0x3fce3f8fff3818ed 0xf9fe71fc7ff9c0c7

def z187 : W := mkw 0x840045f7b1013f6b 0x0420022fbd8809fb 0x340007fff0001fe0 0xe1a0003fff8000ff

def z188 : W := mkw 0x3bffb902deffc825 0x71dffdc816f7fe41 0xcbfff803ffffe01f 0x3e5fffc01fffff00

def z189 : W := mkw 0xfffffffff72f18a5 0x2fffffffffb978c5 0xbfffffffff3f18ff 0xfdfffffffff9f8c7

def z190 : W := mkw 0x3a9cb800047a4000 0x71d4e5c00023d200 0x000c380000380009 0x000061c00001c000

def z191 : W := mkw 0x57ff06ec0ff496c0 0x92bff837607fa4b6 0xffffc7fc0ffffffe 0xdffffe3fe07fffff

def z192 : W := mkw 0x5ffe2feed72f18a5 0x22fff17f76b978c5 0xbffe3fffff3f18fd 0xfdfff1fffff9f8c7

def z193 : W := mkw 0x0aca200006240000 0x2056510000312000 0x01c000000f000000 0x080e000000780000

def z194 : W := mkw 0x8deb67dbcb85bd03 0x046f5b3ede5c2de8 0xefffffffffc7ff1f 0xff7ffffffffe3ff8

def z195 : W := mkw 0x529c02ac057012c0 0x9294e015602b8096 0x3fcc078c0f3818e8 0xd9fe603c6079c0c7

def z196 : W := mkw 0x2843b00000000000 0x01421d8000000000 0x0003f80000000007 0x00001fc000000000

def z197 : W := mkw 0xb535d45108d0e502 0x55a9aea288468728 0x4031c07000c0e712 0x02018e0380060738

def z198 : W := mkw 0x0000018281011801 0x0000000c140808c0 0x2400078380001800 0xa120003c1c0000c0

def z199 : W := mkw 0x0214d8b5bdfb7fe8 0x9010a6c5adefdbff 0xfe3ff87fffffffff 0xfff1ffc3ffffffff

def z200 : W := mkw 0x8577d5f7abd5ff4b 0x042bbeafbd5eaffa 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z201 : W := mkw 0x00149800905b4820 0x0000a4c00482da41 0xfe3ff80ff0fff8ff 0xf7f1ffc07f87ffc7

def z202 : W := mkw 0xc400447520000000 0x0e200223a9000000 0x0000007000000000 0x0000000380000000

def z203 : W := mkw 0xb577d5d38bd5fd03 0x55abbeae9c5eafe8 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z204 : W := mkw 0xc40047ff610016c0 0x8e20023ffb0800b6 0x340007fff0001fe0 0xe1a0003fff8000ff

def z205 : W := mkw 0x856345d38b85bd03 0x042b1a2e9c5c2de8 0xc1c3c7838f07e006 0x2e0e1e3c1c783f00

def z206 : W := mkw 0x57bc06ec0da01480 0x92bde037606d00a4 0x0dfc07fc0f000018 0xc86fe03fe0780000

def z207 : W := mkw 0x0042018283051801 0x0002100c141828c0 0xafc207838f071804 0xbd7e103c1c7838c0

def z208 : W := mkw 0xbdfff5d38b85bd03 0x05efffae9c5c2de8 0xeffffff38fc7ff1f 0xbf7fffff9c7e3ff8

def z209 : W := mkw 0xfdfff7ffeb85bd03 0x0fefffbfff5c2de8 0xefffffffffc7ff1f 0xff7ffffffffe3ff8

def z210 : W := mkw 0x0000008081013d03 0x00000004040809e8 0x2000000000001f00 0x01000000000000f8

def z211 : W := mkw 0x7bffba2c0efec2c0 0xf3dffdd16077f616 0xdbfff80c0fffe0ff 0x5edfffc0607fff07

def z212 : W := mkw 0x02880a88952b18a0 0x0014405444a958c5 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z213 : W := mkw 0x57bc066c0cf006c0 0x92bde03360678036 0x103c007c00f807f8 0x4081e003e007c03f

def z214 : W := mkw 0x0aca2b8ad72f18a5 0x2056515c56b978c5 0x81c23f83ff070005 0x2c0e11fc1ff83800

def z215 : W := mkw 0x00420982930f1821 0x0002104c149878c1 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z216 : W := mkw 0x08422800020e0000 0x2042114000107000 0x8002380000070005 0x040011c000003800

def z217 : W := mkw 0x2843b902d20fc825 0x61421dc816907e41 0xc003f803f007e007 0x26001fc01f803f00

def z218 : W := mkw 0x3135d03528d0e348 0x5189ae81a946871a 0x4031c07000c0e712 0x02018e0380060738

def z219 : W := mkw 0x55a8064800000000 0x02ad403240000000 0x01c0078000000000 0x000e003c00000000

def z220 : W := mkw 0x08ca200000000000 0x0046510000000000 0x09ce38000000000d 0x004e71c000000000

def z221 : W := mkw 0x0014d03520506348 0x0000a681a902831a 0x4c3ff87ff0c0e71f 0xe261ffc3ff860738

def z222 : W := mkw 0x4414defdb15b7fe8 0x8220a6f7ed8adbff 0xfe3ffffff0ffffff 0xf7f1ffffff87ffff

def z223 : W := mkw 0x0014d03520500240 0x0000a681a9028012 0x3e3ff87ff0f81fff 0xf1f1ffc3ff87c0ff

def z224 : W := mkw 0x3beb20000ea48000 0x71df590000752400 0xcbf3c0000fc7e016 0x1e5f9e00007e3f00

def z225 : W := mkw 0x028802880df016c0 0x90144014406f80b6 0x3fcc078c0ff81fe8 0xd9fe603c607fc0ff

def z226 : W := mkw 0x2963b8000a8ec000 0x614b1dc000547600 0xcbf3f8000fc7e017 0x1e5f9fc0007e3f00

def z227 : W := mkw 0x13bc00240cf00240 0x109de00120678012 0x3ffc007c0ff81ff8 0xd9ffe003e07fc0ff

def z228 : W := mkw 0x39ffb800005a4000 0x01cffdc00002d200 0xcbfff80000ffe01f 0x165fffc00007ff00

def z229 : W := mkw 0x08ca2b0ad00b0820 0x0046515856805841 0xbfce3f8ff03f18ed 0xf5fe71fc7f81f8c7

def z230 : W := mkw 0x57bc07eeddf11ee5 0x92bde03f76ef88f7 0x3ffc07fffff81ff8 0xf9ffe03fffffc0ff

def z231 : W := mkw 0x5534046400000000 0x02a9a02320000000 0x0030007000000010 0x0001800380000000

def z232 : W := mkw 0x0177d835badfeb68 0x000bbec1add6ff5b 0xfffff87fffffffff 0xffffffc3ffffffff

def z233 : W := mkw 0x876345d38ff5bfc3 0x943b1a2e9c7fadfe 0xfff3c7f38ffffff6 0xbfff9e3f9c7fffff

def z234 : W := mkw 0x0a88220844200084 0x2054411042210004 0x0000000000000000 0x0000000000000000

def z235 : W := mkw 0x440006ec010016c0 0x82200037600800b6 0x340007fc00001fe0 0xc1a0003fe00000ff

def z236 : W := mkw 0xffeb27ca4da01480 0x9fff593e526d00a4 0x01c007800f000000 0x080e003c00780000

def z237 : W := mkw 0x3135980008dac000 0x5189acc00046d600 0xca3ff80000ffe01f 0x1651ffc00007ff00

def z238 : W := mkw 0x0000008083051801 0x00000004041828c0 0xa20000000f071800 0x1d100000007838c0

def z239 : W := mkw 0xffffffffffafbda7 0x2ffffffffffd7ded 0xffffffffffffffff 0xffffffffffffffff

def z240 : W := mkw 0xec43f77f60000000 0x0f621fbbfb000000 0x0403fffff0000007 0xe0201fffff800000

def z241 : W := mkw 0x2acbbb8ad72fd8a5 0x61565ddc56b97ec5 0xffcfff8fff3ff8ef 0xfffe7ffc7ff9ffc7

def z242 : W := mkw 0x8563455300000000 0x042b1a2a98000000 0x0df3c7f380000016 0xa06f9e3f9c000000

def z243 : W := mkw 0x3bffb8009effc820 0x71dffdc004f7fe41 0xfffff80ffffff8ff 0xffffffc07fffffc7

def z244 : W := mkw 0x441406ec015016c0 0x8220a037600a80b6 0x3e3c07fc00f81ff8 0xd1f1e03fe007c0ff

def z245 : W := mkw 0x02000880972f18a5 0x2010004404b978c5 0xbe0e380fff3f18ed 0xfdf071c07ff9f8c7

def z246 : W := mkw 0x8d636dd3db8fbd27 0x246b1b6e9edc7de9 0xeff3fff3ffc7ff17 0xbf7f9fff9ffe3ff8

def z247 : W := mkw 0xa8cbf31b60000000 0x0d465f98db000000 0x0dcfff8ff000000f 0xe06e7ffc7f800000

def z248 : W := mkw 0xd7eb07ca0fa49483 0x96bf583e507d24a4 0x01c007800f000000 0x080e003c00780000

def z249 : W := mkw 0x1134000008d00000 0x1089a00000468000 0x0030000000c00010 0x0001800000060000

def z250 : W := mkw 0x00000b8ad10b18a5 0x0000005c568858c5 0xbe0e3f8ff03f18ed 0xf5f071fc7f81f8c7

def z251 : W := mkw 0x00004811900b2920 0x000002408c805949 0xfe3ff87ff0ffffff 0xf7f1ffc3ff87ffff

def z252 : W := mkw 0x804341938305b903 0x04021a0c9c182dc8 0xefc3c7838f07f806 0xbf7e1e3c1c783fc0

def z253 : W := mkw 0x57fe07ee8ff51ec1 0x92bff03f747fa8f6 0xbffe07ff8fff1ffc 0xfdfff03ffc7ff8ff

def z254 : W := mkw 0x7fff26ec0ff496c0 0xf3fff937607fa4b6 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z255 : W := mkw 0x1bfe2b8adfff18a5 0x30dff15c56fff8c5 0xbffe3f8fffff18fd 0xfdfff1fc7ffff8c7

def z256 : W := mkw 0x856345d38b85bd03 0x042b1a2e9c5c2de8 0x25c007f38f001f00 0xa92e003f9c7800f8

def z257 : W := mkw 0x2857b800025ec000 0x6142bdc00012f600 0xca3ff80000ffe01f 0x1651ffc00007ff00

def z258 : W := mkw 0x020008809fffd8a5 0x7010004404fffec5 0xf20000000ffff8e0 0x1f900000007fffc7

def z259 : W := mkw 0x08002800500a0024 0x2040014002805001 0x0000380070000001 0x000001c003800000

def z260 : W := mkw 0x573404e40df016c0 0x92b9a027206f80b6 0x323000700ff81ff0 0x19918003807fc0ff

def z261 : W := mkw 0x00009800000a4000 0x000004c000005200 0xc003f8000007e007 0x06001fc000003f00

def z262 : W := mkw 0x0014002400000000 0x0000a00120000000 0x0c3c007c00000018 0xc061e003e0000000

def z263 : W := mkw 0x0014d035b0012b68 0x0000a681ad80095b 0x3c3ff87ff0001fff 0xe1e1ffc3ff8000ff

def z264 : W := mkw 0x052004c009801400 0x00290026004c00a0 0x01c007800f000000 0x080e003c00780000

def z265 : W := mkw 0xfffff7ff6da01480 0x9fffffbffb6d00a4 0x0dffffffff00001f 0xe86ffffffff80000

def z266 : W := mkw 0x57bc04640cf00640 0x92bde02320678032 0x0bfc00700ff80718 0x185fe003807fc038

def z267 : W := mkw 0xa001d01120000000 0x0d000e8089000000 0x0001c00000000002 0x00000e0000000000

def z268 : W := mkw 0x0aca2b8adfff1ee5 0xb056515c56fff8f7 0xbfce3f8fffff1fed 0xfdfe71fc7ffff8ff

def z269 : W := mkw 0x00149800005a4000 0x0000a4c00002d200 0x000c380000380009 0x000061c00001c000

def z270 : W := mkw 0xffeb27ca47241085 0x2fff593e52392084 0x01c007800f000000 0x080e003c00780000

def z271 : W := mkw 0x852045d389813d03 0x0429022e9c4c09e8 0x2ff007f38fc01f10 0xb97f803f9c7e00f8

def z272 : W := mkw 0xffffffffeffffd03 0x7fffffffff7fffe8 0xefffffffffffff1f 0xff7ffffffffffff8

def z273 : W := mkw 0x0000000000000000 0x0000000000000000 0x3e0c000c003818e8 0xd1f060006001c0c7

def z274 : W := mkw 0xfdfff77fe0012900 0x0fefffbbff000948 0xeffffffff0c7ff1f 0xf77fffffff863ff8

def z275 : W := mkw 0x3014900000504000 0x5180a48000028200 0x0000000000000000 0x0000000000000000

def z276 : W := mkw 0x3bffba085efec0a4 0x71dffdd042f7f605 0xdbfff80c7fffe0ff 0x5edfffc063ffff07

def z277 : W := mkw 0x0200008007241085 0x2010000400392084 0x000000000f000000 0x0800000000780000

def z278 : W := mkw 0x804341938b85bd03 0x04021a0c9c5c2de8 0xe203c0038fc7ff06 0x3f101e001c7e3ff8

def z279 : W := mkw 0x3bfffbbffffffbed 0x71dfffddffffffdf 0xffffffffffffffff 0xffffffffffffffff

def z280 : W := mkw 0x0000401180012900 0x000002008c000948 0x2400007380001f00 0xa12000039c0000f8

def z281 : W := mkw 0x8000411360000000 0x0c0002089b000000 0x00000003f0000000 0x200000001f800000

def z282 : W := mkw 0xbffffdf7bfffff6b 0x75ffffefbdfffffb 0xffffffffffffffff 0xffffffffffffffff

def z283 : W := mkw 0x5ffeffffffff7fed 0xb2fff7fffffffbff 0xffffffffffffffff 0xffffffffffffffff

def z284 : W := mkw 0x55bc066c08d00640 0x92ade03360468032 0x0dfc07fc00c00718 0xc06fe03fe0060038

def z285 : W := mkw 0x55bcde7db05b6b68 0x02ade6f3ed82db5b 0xfffffffff0ffffff 0xf7ffffffff87ffff

def z286 : W := mkw 0x78deb32e60000000 0x0bc6f59973000000 0x0dce3f8ff000000d 0xe06e71fc7f800000

def z287 : W := mkw 0x036308000efec000 0x701b18400077f600 0xcbf3c0000fffe016 0x1e5f9e00007fff00

def z288 : W := mkw 0x0842210242040005 0x2042110812102000 0x0000000000000000 0x0000000000000000

def z289 : W := mkw 0x3adeb800067e4000 0x71d6f5c00033f200 0x8bce38000f3f000d 0x1c5e71c00079f800

def z290 : W := mkw 0x5ffe27ee4df016c0 0x92fff13f726f80b6 0x3ffe3ffffff81ffd 0xf9fff1ffffffc0ff

def z291 : W := mkw 0x7fbcb6ec6df016c0 0x9bfde5b7636f80b6 0x3ffc3ffc7ff81ff9 0xd9ffe1ffe3ffc0ff

def z292 : W := mkw 0x3bffbb0a4efec000 0x71dffdd85277f600 0xcfffff8fffffe01f 0xfe7ffffc7fffff00

def z293 : W := mkw 0xfffff7ff67241085 0x2fffffbffb392084 0x0dffffffff00001f 0xe86ffffffff80000

def z294 : W := mkw 0x020008809fafbda7 0x2010004404fd7ded 0xf20000000fffffe0 0x1f900000007fffff

def z295 : W := mkw 0x17bc04c00df01400 0x10bde026006f80a0 0x2ffc07f00ff81f18 0x997fe03f807fc0f8

def z296 : W := mkw 0x39fff835b05b6b68 0x01cfffc1ad82db5b 0xfffff87ff0ffffff 0xf7ffffc3ff87ffff

def z297 : W := mkw 0x7fffbec80ffed480 0xf3fffdf6407ff6a4 0xcbffff800fffe01f 0x1e5ffffc007fff00

def z298 : W := mkw 0x053404e409d01640 0x0029a027204e80b2 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z299 : W := mkw 0x55bc066c00500240 0x02ade03360028012 0x3ffc07fc00f81ff8 0xd1ffe03fe007c0ff

def z300 : W := mkw 0x8535dc75b8dbef6a 0x0429aee3adc6df7b 0xfe3ff87ff0ffffff 0xf7f1ffc3ff87ffff

def z301 : W := mkw 0x0042038ad30518a5 0x0002101c569828c5 0xbfc2078fff0718e4 0xfdfe103c7ff838c7

def z302 : W := mkw 0xc563477f60000000 0x0e2b1a3bfb000000 0x0df3c7fff0000016 0xe06f9e3fff800000

def z303 : W := mkw 0x3135d835b8dbeb68 0x5189aec1adc6df5b 0xfe3ff87ff0ffffff 0xf7f1ffc3ff87ffff

def z304 : W := mkw 0x0088020800000000 0x0004401040000000 0x0dcc078c00000008 0xc06e603c60000000

def z305 : W := mkw 0x852144d18b85bd03 0x04290a268c5c2de8 0xe231c0700fc7ff12 0x1f118e03807e3ff8

def z306 : W := mkw 0x2800b800000a4000 0x614005c000005200 0x0000380000000001 0x000001c000000000

def z307 : W := mkw 0xa843f913620ec000 0x6d421fc89b107600 0xc003f803f007e007 0x26001fc01f803f00

def z308 : W := mkw 0x3bebb8000eaec000 0x71df5dc000757600 0xc1c3f8000f07e007 0x0e0e1fc000783f00

def z309 : W := mkw 0x0aca2b8adfffd8a5 0x7056515c56fffec5 0xffce3f8ffffff8ed 0xfffe71fc7fffffc7

def z310 : W := mkw 0x8563455380012900 0x042b1a2a9c000948 0xeff3c7f380c7ff16 0xb77f9e3f9c063ff8

def z311 : W := mkw 0x0aca2b0a542a00a4 0x2056515852a15005 0x1dce3f8ff03800ed 0xe0ee71fc7f81c007

def z312 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z313 : W := mkw 0x0beb2b8adfaf98a5 0x205f595c56fd7cc5 0xffffff8ffffff8ff 0xfffffffc7fffffc7

def z314 : W := mkw 0x0adeb800067e4000 0x2056f5c00033f200 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z315 : W := mkw 0x8577d57720000000 0x042bbeabb9000000 0x0dfffffff000001f 0xe06fffffff800000

def z316 : W := mkw 0xfdbdf67d60000000 0x0fedefb3eb000000 0x003df87c7000001b 0x4001efc3e3800000

def z317 : W := mkw 0x0000000000000000 0x0000000000000000 0xca33c00000c7e016 0x16519e0000063f00

def z318 : W := mkw 0x569c06ec057016c0 0x92b4e037602b80b6 0x340c07fc00381fe8 0xc1a0603fe001c0ff

def z319 : W := mkw 0x3bfff8352efee348 0x71dfffc1a977f71a 0xcbfff8700fffe71f 0x1e5fffc3807fff38

def z320 : W := mkw 0x000008809bdfff6b 0x0000004404defffb 0xf20000000fffffe0 0x1f900000007fffff

def z321 : W := mkw 0xccca677f60000000 0x0e66533bfb000000 0x0dce3ffff000000d 0xe06e71ffff800000

def z322 : W := mkw 0x3bfff8118effe900 0x71dfffc08c77ff48 0xeffff8738fffff1f 0xbf7fffc39c7ffff8

def z323 : W := mkw 0x789cf23d60000000 0x0bc4e791eb000000 0x0c3ff87ff000001f 0xe061ffc3ff800000

def z324 : W := mkw 0xfdfff77f68d0c000 0x5fefffbbfb468600 0x4dfffffff0c0e01f 0xe26fffffff860700

def z325 : W := mkw 0x7a9cba2c047a42c0 0xf3d4e5d16023d216 0x100c380c003800e9 0x408061c06001c007

def z326 : W := mkw 0xa843f913820fe903 0x65421fc89c107f48 0xc003f8038007e007 0x26001fc01c003f00

def z327 : W := mkw 0xfdffb74a40000000 0x0feffdba52000000 0x09ffff800000001f 0x004ffffc00000000

def z328 : W := mkw 0x3bffb0000cf00000 0x11dffd8000678000 0x0bfff8000ff8001f 0x185fffc0007fc000

def z329 : W := mkw 0x53bc022c0cf002c0 0x929de01160678016 0x1bfc000c0ff800f8 0x58dfe000607fc007

def z330 : W := mkw 0x0014d835b00b0820 0x0000a6c1ad805841 0xbe3ff87ff03f18ff 0xf5f1ffc3ff81f8c7

def z331 : W := mkw 0xd7bc47ff6df016c0 0x9ebde23ffb6f80b6 0x3ffc07fffff81ff8 0xf9ffe03fffffc0ff

def z332 : W := mkw 0xf535d47528d00640 0x9fa9aea3a9468032 0x0031c07000c00712 0x00018e0380060038

def z333 : W := mkw 0x0aca6b9bd72f39a5 0x2056535cdeb979cd 0xffffffffffffffff 0xffffffffffffffff

def z334 : W := mkw 0x0842210240000000 0x0042110812000000 0x00023803f0000005 0x200011c01f800000

def z335 : W := mkw 0xfdfff77f68d00640 0x9fefffbbfb468032 0x0dfffffff0c0071f 0xe06fffffff860038

def z336 : W := mkw 0xad63f5d3eb85bd03 0x0d6b1fae9f5c2de8 0xeff3fff3ffc7ff17 0xbf7f9fff9ffe3ff8

def z337 : W := mkw 0x789cba2c705a4268 0x0bc4e5d16382d213 0x100c380c703800e9 0x408061c06381c007

def z338 : W := mkw 0xd5bc477f60000000 0x0eade23bfb000000 0x0dfc07fff0000018 0xe06fe03fff800000

def z339 : W := mkw 0xfdffb76e60000000 0x0feffdbb73000000 0x01cc3f8c70000009 0x400e61fc63800000

def z340 : W := mkw 0x00000080910118a5 0x00000004048808c5 0x30000000000018e0 0x01800000000000c7

def z341 : W := mkw 0x00149824005a4240 0x0000a4c12002d212 0xfe3ff87c00ffffff 0xd7f1ffc3e007ffff

def z342 : W := mkw 0x00000800020ec000 0x6000004000107600 0xc00000000007e000 0x0600000000003f00

def z343 : W := mkw 0x452006ec098016c0 0x82290037604c00b6 0x3ff007fc0fc01ff0 0xd9ff803fe07e00ff

def z344 : W := mkw 0x3adfb800067ec000 0x71d6fdc00033f600 0xc00ff800003fe00f 0x06007fc00001ff00

def z345 : W := mkw 0x0014d035a0012900 0x0000a681ad000948 0xee3ff87ff0c7ff1f 0xf771ffc3ff863ff8

def z346 : W := mkw 0x0842f913f20f692d 0x204217c89f907b49 0xc003f803f007e007 0x26001fc01f803f00

def z347 : W := mkw 0x0014d835b05b6b68 0x0000a6c1ad82db5b 0x340c387ff0381fe9 0xe1a061c3ff81c0ff

def z348 : W := mkw 0x3a9cf835b47b6b68 0x71d4e7c1ada3db5b 0xfe3ff87ff0ffffff 0xf7f1ffc3ff87ffff

def z349 : W := mkw 0x0014000000500000 0x0000a00000028000 0x0a3c000000f80018 0x1051e0000007c000

def z350 : W := mkw 0x840045d38b85bd03 0x0420022e9c5c2de8 0xe60007f38fc7ff00 0xbf30003f9c7e3ff8

def z351 : W := mkw 0x57bc066c0cf00000 0x12bde03360678000 0x0ffc07fc0ff80018 0xd87fe03fe07fc000

def z352 : W := mkw 0xfffff77f6ea48000 0x7fffffbbfb752400 0x0dffffffff00001f 0xe86ffffffff80000

def z353 : W := mkw 0x8043010202048003 0x0402180810102400 0x0000000000000000 0x0000000000000000

def z354 : W := mkw 0x57bc0eec0ffed6c0 0xf2bde077607ff6b6 0xfffc07fc0ffffff8 0xdfffe03fe07fffff

def z355 : W := mkw 0x0014902420504248 0x0000a48121028212 0x0000000000000000 0x0000000000000000

def z356 : W := mkw 0x333598000efec000 0x7199acc00077f600 0xc231c0000fffe012 0x1e118e00007fff00

def z357 : W := mkw 0xfdfff7ff6b849403 0x0fefffbffb5c24a0 0x0dffffffff00001f 0xe86ffffffff80000

def z358 : W := mkw 0x8043411300000000 0x04021a0898000000 0x0003c00380000006 0x20001e001c000000

def z359 : W := mkw 0xd7ff47ff0df016c0 0x96bffa3ff86f80b6 0x3fffc7ff8ff81ffe 0xf9fffe3ffc7fc0ff

def z360 : W := mkw 0xd7eb47db8fa5bd83 0x96bf5a3edc7d2dec 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z361 : W := mkw 0x5dfe276e40000000 0x02eff13b72000000 0x0dfe3ffff000001d 0xe06ff1ffff800000

def z362 : W := mkw 0x0000d835b00b6b68 0x000006c1ad805b5b 0xf403f87ff007ffe7 0xe7a01fc3ff803fff

def z363 : W := mkw 0xf535d4752880a502 0x0fa9aea3a9440528 0x4031c07000c0e712 0x02018e0380060738

def z364 : W := mkw 0x0014002400500240 0x0000a00120028012 0x100c000c003800e8 0x408060006001c007

def z365 : W := mkw 0x000000800b849403 0x00000004005c24a0 0x000000000f000000 0x0800000000780000

def z366 : W := mkw 0x85634dd39bdfff6b 0x042b1a6e9cdefffb 0xfff3c7f38ffffff6 0xbfff9e3f9c7fffff

def z367 : W := mkw 0xfdfff7ff69801400 0x0fefffbffb4c00a0 0x2fffffffffc01f1f 0xf97ffffffffe00f8

def z368 : W := mkw 0x8fffffffffffffef 0x247fffffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z369 : W := mkw 0xbfffffdbdffffda7 0x75fffffedeffffed 0xffffffffffffffff 0xffffffffffffffff

def z370 : W := mkw 0x0288020804200080 0x0014401040210004 0x100c000c003800e8 0x408060006001c007

def z371 : W := mkw 0x13bcd835bcfb6b68 0x109de6c1ade7db5b 0xfffff87fffffffff 0xffffffc3ffffffff

def z372 : W := mkw 0x00004011b0012928 0x000002008d800949 0x00000003f0000000 0x200000001f800000

def z373 : W := mkw 0x00000800105a4268 0x000000400082d213 0x10000000003800e0 0x008000000001c007

def z374 : W := mkw 0xceca6ffff72f18a5 0x2e76537fffb978c5 0xbfce3fffff3f18ed 0xfdfe71fffff9f8c7

def z375 : W := mkw 0x840005c201001403 0x0420002e100800a0 0x0000078000000000 0x0000003c00000000

def z376 : W := mkw 0x021498000efec000 0x7010a4c00077f600 0xca3ff8000fffe01f 0x1e51ffc0007fff00

def z377 : W := mkw 0x02880a88972f18a5 0x2014405444b978c5 0xbfcc078c0f3f18e8 0xddfe603c6079f8c7

def z378 : W := mkw 0x0000000000506348 0x000000000002831a 0x4000000000c0e700 0x0200000000060738

def z379 : W := mkw 0x57bc06ec0df016c0 0x92bde037606f80b6 0x11cc078c0f3800e8 0x488e603c6079c007

def z380 : W := mkw 0xc40047ffe1013d03 0x0e20023fff0809e8 0x240007fff0001f00 0xe120003fff8000f8

def z381 : W := mkw 0x0520044008800400 0x0029002200440020 0x0030007000c00710 0x0001800380060038

def z382 : W := mkw 0x0adef835b67f6b68 0x2056f7c1adb3fb5b 0xfffff87fffffffff 0xffffffc3ffffffff

def z383 : W := mkw 0x468806ec052016c0 0x82344037602900b6 0x3fcc07fc0f381fe8 0xd9fe603fe079c0ff

def z384 : W := mkw 0xfc9cf77f60000000 0x0fe4e7bbfb000000 0x040c3ffff0000009 0xe02061ffff800000

def z385 : W := mkw 0x7fbcbeec0dfa56c0 0xf3fde5f7606fd2b6 0x3ffc3ffc0ff81ff9 0xd9ffe1ffe07fc0ff

def z386 : W := mkw 0x79ffb22c60000000 0x0bcffd9163000000 0x09fff80c7000001f 0x404fffc063800000

def z387 : W := mkw 0x0214d835beffeb68 0x7010a6c1adf7ff5b 0xfe3ff87fffffffff 0xfff1ffc3ffffffff

def z388 : W := mkw 0xc400477ff0012b68 0x0e20023bff80095b 0x340007fff0001fe0 0xe1a0003fff8000ff

def z389 : W := mkw 0x07a806c80da01480 0x003d4036406d00a4 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z390 : W := mkw 0xffeb274a4ea48000 0x7fff593a52752400 0x01c007800f000000 0x080e003c00780000

def z391 : W := mkw 0x02000000047002c0 0x9010000000238016 0x10000000003800e0 0x008000000001c007

def z392 : W := mkw 0x3bffbb8a4ffed085 0x71dffddc527ff684 0xcbffff800fffe01f 0x1e5ffffc007fff00

def z393 : W := mkw 0x440007eed1011ee5 0x8220003f768808f7 0x340007fff0001fe0 0xe1a0003fff8000ff

def z394 : W := mkw 0xfdfff77f60000000 0x0fefffbbfb000000 0x01f1c7f000000012 0x000f8e3f80000000

def z395 : W := mkw 0x39fff03520000000 0x01cfff81a9000000 0x0dfff87ff000001f 0xe06fffc3ff800000

def z396 : W := mkw 0x529c9a2c347a42e8 0x9294e4d161a3d217 0x100c380c703800e9 0x408061c06381c007

def z397 : W := mkw 0x020000800da01480 0x90100004006d00a4 0x000000000f000000 0x0800000000780000

def z398 : W := mkw 0xd7ff07ee0ff496c3 0x96bff83f707fa4b6 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z399 : W := mkw 0x0214d8b5b77f7bed 0x2010a6c5adbbfbdf 0xfe3ff87fffffffff 0xfff1ffc3ffffffff

def z400 : W := mkw 0x57bc0eec9fff1ee5 0xb2bde07764fff8f7 0xbffc07fc0fff1ff8 0xddffe03fe07ff8ff

def z401 : W := mkw 0x016300000a848000 0x000b180000542400 0x01c000000f000000 0x080e000000780000

def z402 : W := mkw 0x5ffe27ee4ff416c5 0xb2fff13f727fa0b6 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z403 : W := mkw 0x0a882800042a0000 0x2054414000215000 0x000c380000380009 0x000061c00001c000

def z404 : W := mkw 0x856305c28b85bd03 0x042b182e145c2de8 0xe3c007800fc7ff00 0x1f1e003c007e3ff8

def z405 : W := mkw 0x5ade2baed77f1ae5 0xb2d6f15d76bbf8d7 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z406 : W := mkw 0x0aca238ad72518a5 0x2056511c56b928c5 0x35c0078fff0018e0 0xe9ae003c7ff800c7

def z407 : W := mkw 0xc414df7ff05b6b68 0x0e20a6fbff82db5b 0xfe3ffffff0ffffff 0xf7f1ffffff87ffff

def z408 : W := mkw 0x2800b00060000000 0x0940058003000000 0x0000380070000001 0x000001c003800000

def z409 : W := mkw 0xa843f913f00b6928 0x0d421fc89f805b49 0xc003f803f007e007 0x26001fc01f803f00

def z410 : W := mkw 0xfffff7ff65201080 0x0fffffbffb290084 0x3fffffffff3818ff 0xf9fffffffff9c0c7

def z411 : W := mkw 0xad63f55360000000 0x0d6b1faa9b000000 0x0df3fff3f0000017 0xa06f9fff9f800000

def z412 : W := mkw 0x3bbcb8000cfa4000 0x71dde5c00067d200 0x0bfc38000ff80019 0x185fe1c0007fc000

def z413 : W := mkw 0xaacbfb9bf72f18a5 0x2d565fdcdfb978c5 0xbfcfff8fff3f18ef 0xfdfe7ffc7ff9f8c7

def z414 : W := mkw 0xfdebf75b60000000 0x0fef5fbadb000000 0x01c3ff83f0000007 0x200e1ffc1f800000

def z415 : W := mkw 0xfffffc752efec000 0x7fffffe3a977f600 0xcbfff8700fffe01f 0x1e5fffc3807fff00

def z416 : W := mkw 0x3bffb0000ef4c000 0x71dffd800077a600 0x41f1c0000fc0e012 0x0a0f8e00007e0700

def z417 : W := mkw 0x8535d47528d0e74a 0x0429aea3a946873a 0x4031c07000c0e712 0x02018e0380060738

def z418 : W := mkw 0x57a806c80df016c0 0x92bd4036406f80b6 0x33c007800ff81fe0 0x199e003c007fc0ff

def z419 : W := mkw 0x02420982972f18a5 0x2012104c14b978c5 0xbfc207838f3f18e4 0xbdfe103c1c79f8c7

def z420 : W := mkw 0x00149824305a4268 0x0000a4c12182d213 0xda3ff80c70ffe0ff 0x56d1ffc06387ff07

def z421 : W := mkw 0x8400455300000000 0x0420022a98000000 0x040007f380000000 0xa020003f9c000000

def z422 : W := mkw 0xfffff7ffeff5bfc3 0x9fffffbfff7fadfe 0xffffffffffffffff 0xffffffffffffffff

def z423 : W := mkw 0x856345f7bb85bf6b 0x042b1a2fbddc2dfb 0xfff3c7ffffc7fff6 0xffff9e3ffffe3fff

def z424 : W := mkw 0xbffffd530efec000 0x75ffffea9877f600 0xcffffff38fffe01f 0xbe7fffff9c7fff00

def z425 : W := mkw 0x0014d835b05b6b68 0x0000a6c1ad82db5b 0xc033f873f0c7e717 0x26019fc39f863f38

def z426 : W := mkw 0x3bffba880ffed080 0x71dffdd4407ff684 0xffffff8c0ffff8ff 0xdffffffc607fffc7

def z427 : W := mkw 0x0aca2b0ad62f08a5 0x2056515856b17845 0x900e380ff03f00ed 0x648071c07f81f807

def z428 : W := mkw 0x08422b8ad30f18a5 0x2042115c569878c5 0xb4023f8ff00718e5 0xe5a011fc7f8038c7

def z429 : W := mkw 0x00004035b0012b68 0x00000201ad80095b 0xfe33c07ff0c7fff6 0xf7f19e03ff863fff

def z430 : W := mkw 0xfdfff77fe205a903 0x0fefffbbff102d48 0xcdfffffff007e01f 0xe66fffffff803f00

def z431 : W := mkw 0x3bffb8240efec240 0x71dffdc12077f612 0xfffff87c0fffffff 0xdfffffc3e07fffff

def z432 : W := mkw 0x3bffb8009effeb68 0x71dffdc004f7ff5b 0xfbfff8000fffffff 0x1fdfffc0007fffff

def z433 : W := mkw 0x02000800062e0000 0x2010004000317000 0x820000000f3f0000 0x1c1000000079f800

def z434 : W := mkw 0x4400046400000640 0x8220002320000032 0x0000007000000700 0x0000000380000038

def z435 : W := mkw 0x08ca238ad10118a5 0x0046511c568808c5 0x3dce3f8ff00018ed 0xe1ee71fc7f8000c7

def z436 : W := mkw 0x00000800005a4000 0x000000400002d200 0xc200000000ffe000 0x161000000007ff00

def z437 : W := mkw 0x0288000004200000 0x0014400000210000 0x0bcc00000f380008 0x185e60000079c000

def z438 : W := mkw 0x5014002400500240 0x9280a00120028012 0x0000000000000000 0x0000000000000000

def z439 : W := mkw 0x00144035b0512b68 0x0000a201ad82895b 0x3e3c007ff0f81ff8 0xf1f1e003ff87c0ff

def z440 : W := mkw 0xbbfff9138effe903 0x75dfffc89c77ff48 0xcbfff8038fffe01f 0x3e5fffc01c7fff00

def z441 : W := mkw 0x0000d811b05b6b68 0x000006c08d82db5b 0xf203f803f0ffffe7 0x37901fc01f87ffff

def z442 : W := mkw 0x8feb6fdbd72f18a5 0x247f5b7edeb978c5 0xbfffffffff3f18ff 0xfdfffffffff9f8c7

def z443 : W := mkw 0x857745f78bd5bf43 0x042bba2fbc5eadfa 0xffffc7ff8ffffffe 0xfffffe3ffc7fffff

def z444 : W := mkw 0x02ca038a87251881 0x0016501c543928c4 0xbfce078f8f3f18ec 0xfdfe703c7c79f8c7

def z445 : W := mkw 0x8000411380012903 0x040002089c000948 0x0000000380000000 0x200000001c000000

def z446 : W := mkw 0xfdeb274a40000000 0x0fef593a52000000 0x0dce3f8ff000000d 0xe06e71fc7f800000

def z447 : W := mkw 0x0aca2b8a472e1085 0x2056515c52397084 0x8bce3f800f3f000d 0x1c5e71fc0079f800

def z448 : W := mkw 0xffffff7f742a00a4 0x2ffffffbfba15005 0x1dfffffff03800ff 0xe0efffffff81c007

def z449 : W := mkw 0x856305c28b859c03 0x042b182e145c2ce0 0xafc207838f071804 0xbd7e103c1c7838c0

def z450 : W := mkw 0x029cdabdb57b7be8 0x0014e6d5edabdbdf 0xffffffffffffffff 0xffffffffffffffff

def z451 : W := mkw 0x852144d10980b502 0x04290a26884c05a8 0x6ff1c7f00fc0ff12 0x9b7f8e3f807e07f8

def z452 : W := mkw 0x0888220840000000 0x0044411042000000 0x000c380c70000009 0x400061c063800000

def z453 : W := mkw 0x3adebb8ad77f58a5 0x71d6f5dc56bbfac5 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z454 : W := mkw 0x3a9cb800047a4000 0x71d4e5c00023d200 0xca3ff80000ffe01f 0x1651ffc00007ff00

def z455 : W := mkw 0x39ffb800020ec000 0x61cffdc000107600 0xc9fff8000007e01f 0x064fffc000003f00

def z456 : W := mkw 0x08ca230a40000000 0x0046511852000000 0x01c0078000000000 0x000e003c00000000

def z457 : W := mkw 0x7dbcb66c60000000 0x0bede5b363000000 0x0dfc3ffc70000019 0xc06fe1ffe3800000

def z458 : W := mkw 0xa843f113e205a903 0x0d421f889f102d48 0xc003f803f007e007 0x26001fc01f803f00

def z459 : W := mkw 0xffffff7f662e0000 0x2ffffffbfb317000 0x8fffffffff3f001f 0xfc7ffffffff9f800

def z460 : W := mkw 0x000000008205a903 0x0000000004102d48 0xc00000000007e000 0x0600000000003f00

def z461 : W := mkw 0x7fffb6ec0df016c0 0x93fffdb7606f80b6 0x3ffffffc0ff81fff 0xd9ffffffe07fc0ff

def z462 : W := mkw 0x13ff00000ef48000 0x109ff8000077a400 0xcbffc0000fffe01e 0x1e5ffe00007fff00

def z463 : W := mkw 0xd7ffdfffbfffffeb 0x96bffefffdffffff 0xffffffffffffffff 0xffffffffffffffff

def z464 : W := mkw 0x8feb2fcadfaf9ca7 0x247f597e56fd7ce5 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z465 : W := mkw 0x3bbdb8000cfac000 0x71ddedc00067d600 0x403df80000f8e01b 0x0201efc00007c700

def z466 : W := mkw 0x0a882b8ad52b18a5 0x2054415c56a958c5 0x340c3f8ff03818e9 0xe1a061fc7f81c0c7

def z467 : W := mkw 0x0fea2fcadfaf1ca5 0x207f517e56fd78e5 0xbffe3fffffff1ffd 0xfdfff1fffffff8ff

def z468 : W := mkw 0xffffff7f647a4000 0x7ffffffbfb23d200 0x0dfffffff038001f 0xe06fffffff81c000

def z469 : W := mkw 0x852144518881ad02 0x04290a228c440d68 0xee33c07380c7ff16 0xb7719e039c063ff8

def z470 : W := mkw 0x00000800900b6928 0x0000004004805b49 0xc00000000007e000 0x0600000000003f00

def z471 : W := mkw 0x3bffb8000efec000 0x71dffdc00077f600 0x01cc38000f380009 0x080e61c00079c000

def z472 : W := mkw 0x856344510a84a502 0x042b1a2288542528 0xcbf3c0700fc7e716 0x1e5f9e03807e3f38

def z473 : W := mkw 0x3a9cb824347a4268 0x71d4e5c121a3d213 0x100c380c703800e9 0x408061c06381c007

def z474 : W := mkw 0x0acafb9bf72f79ad 0x205657dcdfb97bcd 0xffcfff8fff3ff8ef 0xfffe7ffc7ff9ffc7

def z475 : W := mkw 0x8057d937b25feb6b 0x0402bec9bd92ff5b 0xfe3ff87ff0ffffff 0xf7f1ffc3ff87ffff

def z476 : W := mkw 0x0adebb8ad77f58a5 0x2056f5dc56bbfac5 0xffffff8ffffff8ff 0xfffffffc7fffffc7

def z477 : W := mkw 0xfdfff7fff10118a5 0x0fefffbfff8808c5 0x3dfffffff00018ff 0xe1efffffff8000c7

def z478 : W := mkw 0x57bc066c047002c0 0x92bde03360238016 0x1dfc07fc003800f8 0xc0efe03fe001c007

def z479 : W := mkw 0xffeb2fcad72f18a5 0x2fff597e56b978c5 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z480 : W := mkw 0xfdfff77f60506348 0x0fefffbbfb02831a 0x4dfffffff0c0e71f 0xe26fffffff860738

def z481 : W := mkw 0x0aca238ac7251885 0x2056511c563928c4 0xafc207838f071804 0xbd7e103c1c7838c0

def z482 : W := mkw 0x8563054200000000 0x042b182a10000000 0x01c0078000000000 0x000e003c00000000

def z483 : W := mkw 0x3977b8000adec000 0x71cbbdc00056f600 0xc033f80000c7e017 0x06019fc000063f00

def z484 : W := mkw 0x0000403520002348 0x00000201a900011a 0x0000007000000700 0x0000000380000038

def z485 : W := mkw 0x0000038a41001085 0x0000001c52080084 0x0000078000000000 0x0000003c00000000

def z486 : W := mkw 0x3121000008808000 0x5189080000440400 0x0000000000000000 0x0000000000000000

def z487 : W := mkw 0xfffffffffdfb7fe8 0x9fffffffffefdbff 0xffffffffffffffff 0xffffffffffffffff

def z488 : W := mkw 0x57bcd6fd2df016c0 0x92bde6b7e96f80b6 0x3ffffffffff81fff 0xf9ffffffffffc0ff

def z489 : W := mkw 0x0000008009801400 0x00000004004c00a0 0x220000000fc01f00 0x19100000007e00f8

def z490 : W := mkw 0xbdfff55300000000 0x05efffaa98000000 0x0dfffff38000001f 0xa06fffff9c000000

def z491 : W := mkw 0x87634dd38ffffd03 0x743b1a6e9c7fffe8 0xeff3c7f38fffff16 0xbf7f9e3f9c7ffff8

def z492 : W := mkw 0x0056d9b7b35f7b69 0x0002b6cdbd9afbdb 0xffffffffffffffff 0xffffffffffffffff

def z493 : W := mkw 0xfdfff7ffe3051801 0x0fefffbfff1828c0 0xafffffffff07181f 0xfd7ffffffff838c0

def z494 : W := mkw 0xfdfff7ffe1013d03 0x0fefffbfff0809e8 0x2dfffffff0001f1f 0xe16fffffff8000f8

def z495 : W := mkw 0x0000000000000000 0x0000000000000000 0x0c0e380ff000000d 0xe06071c07f800000

def z496 : W := mkw 0xfdffff7ff00b6928 0x0feffffbff805b49 0xcdfffffff007e01f 0xe66fffffff803f00

def z497 : W := mkw 0x8feb6dd38fafbd03 0x247f5b6e9c7d7de8 0xeffffff38fffff1f 0xbf7fffff9c7ffff8

def z498 : W := mkw 0x0beb28000eae8000 0x205f594000757400 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z499 : W := mkw 0x0000000080010800 0x0000000004000840 0xae02000380071804 0xb57010001c0038c0

def z500 : W := mkw 0x553406ec09d016c0 0x92a9a037604e80b6 0x343007fc00c01ff0 0xc1a1803fe00600ff

def z501 : W := mkw 0x7a9cba2c742a00a4 0x2bd4e5d163a15005 0x100c380c703800e9 0x408061c06381c007

def z502 : W := mkw 0x7535946408d0c640 0xd3a9aca320468632 0x4031c07000c0e712 0x02018e0380060738

def z503 : W := mkw 0x02000800047a4000 0x701000400023d200 0x0000000000380000 0x000000000001c000

def z504 : W := mkw 0x00000800900b0820 0x0000004004805841 0x80023803f0070005 0x240011c01f803800

def z505 : W := mkw 0x3beb28000eae8000 0x71df594000757400 0x8bce38000f3f000d 0x1c5e71c00079f800

def z506 : W := mkw 0x2843200002048000 0x6142190000102400 0x0000000000000000 0x0000000000000000

def z507 : W := mkw 0x5fea2fcadfaf1ca5 0xb2ff517e56fd78e5 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z508 : W := mkw 0x7fffbfeedfffdee5 0xf3fffdff76fffef7 0xffffffffffffffff 0xffffffffffffffff

def z509 : W := mkw 0x0aca2902d62f0825 0x2056514816b17841 0x8bce3803ff3f000d 0x3c5e71c01ff9f800

def z510 : W := mkw 0x020000808ff5bfc3 0x90100004047fadfe 0xf20000000fffffe0 0x1f900000007fffff

def z511 : W := mkw 0x7888220840000000 0x0bc4411042000000 0x0000000000000000 0x0000000000000000

def z512 : W := mkw 0x0aca2b8ad77f7bed 0x2056515c56bbfbdf 0xffce3f8fffffffed 0xfffe71fc7fffffff

def z513 : W := mkw 0x0120000008800000 0x0009000000440000 0x0bf000000fc00010 0x185f8000007e0000

def z514 : W := mkw 0xf535d47528d0c000 0x5fa9aea3a9468600 0x4031c07000c0e012 0x02018e0380060700

def z515 : W := mkw 0x0aca2880972f18a5 0x2056514404b978c5 0xbbce38000f3f18ed 0x1dde71c00079f8c7

def z516 : W := mkw 0x08422982d30f1825 0x2042114c169878c1 0xafc23f83ff071805 0xbd7e11fc1ff838c0

def z517 : W := mkw 0x57bc46fdbdf13fe8 0x92bde237edef89ff 0x3ffc07fffff81ff8 0xf9ffe03fffffc0ff

def z518 : W := mkw 0x856347dbdb85bda7 0x042b1a3ededc2ded 0xfff3c7ffffc7fff6 0xffff9e3ffffe3fff

def z519 : W := mkw 0xfdfff47520000000 0x0fefffa3a9000000 0x09fff8700000001f 0x004fffc380000000

def z520 : W := mkw 0x8400445100002502 0x0420022288000128 0x0000007000000700 0x0000000380000038

def z521 : W := mkw 0x7a9cba2c647a4000 0x7bd4e5d16323d200 0x000c380c70380009 0x400061c06381c000

def z522 : W := mkw 0x0adefbbff72f18a5 0x2056f7ddffb978c5 0xbfffffffff3f18ff 0xfdfffffffff9f8c7

def z523 : W := mkw 0x0014d811805b6900 0x0000a6c08c02db48 0xee3ff87380ffff1f 0xb771ffc39c07fff8

def z524 : W := mkw 0xfffffffff77f7bed 0x2fffffffffbbfbdf 0xffffffffffffffff 0xffffffffffffffff

def z525 : W := mkw 0xfdfff77ff0012b68 0x0fefffbbff80095b 0x3dfffffff0001fff 0xe1efffffff8000ff

def z526 : W := mkw 0x0000000090012b68 0x000000000480095b 0x3000000000001fe0 0x01800000000000ff

def z527 : W := mkw 0x3bfff811beffe928 0x71dfffc08df7ff49 0xcbfff803ffffe01f 0x3e5fffc01fffff00

def z528 : W := mkw 0xfdffff7ff20f0825 0x2feffffbff907841 0x8dfffffff007001f 0xe46fffffff803800

def z529 : W := mkw 0x8521445100000000 0x04290a2288000000 0x0031c07000000012 0x00018e0380000000

def z530 : W := mkw 0x57bc06ec8ff5bfc3 0x92bde037647fadfe 0xfffc07fc0ffffff8 0xdfffe03fe07fffff

def z531 : W := mkw 0x0014dbbff15b7bed 0x0000a6ddff8adbdf 0xfe3ffffff0ffffff 0xf7f1ffffff87ffff

def z532 : W := mkw 0x57bc46fd8df13fc0 0x92bde237ec6f89fe 0xffffc7ff8ffffffe 0xfffffe3ffc7fffff

def z533 : W := mkw 0xf577d5f7ab85bd03 0x0fabbeafbd5c2de8 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z534 : W := mkw 0x0000d811b00b6928 0x000006c08d805b49 0xfe0ff80ff03ff8ef 0xf7f07fc07f81ffc7

def z535 : W := mkw 0x7dffb66c00000000 0x03effdb360000000 0x0dfffffc0000001f 0xc06fffffe0000000

def z536 : W := mkw 0x8563ddd3bb8ffd2b 0x042b1eee9ddc7fe9 0xeff3fff3ffc7ff17 0xbf7f9fff9ffe3ff8

def z537 : W := mkw 0xf535dc75b05b6b68 0x0fa9aee3ad82db5b 0xfe3ff87ff0ffffff 0xf7f1ffc3ff87ffff

def z538 : W := mkw 0x57bc9eec3dfa56e8 0x92bde4f761efd2b7 0x3ffc3ffc7ff81ff9 0xd9ffe1ffe3ffc0ff

def z539 : W := mkw 0x0aca2b8a572e10a5 0x2056515c52b97085 0x11cc3f8c7f3800e9 0x488e61fc63f9c007

def z540 : W := mkw 0x3bffb0000ea48000 0x71dffd8000752400 0x09fff8000f00001f 0x084fffc000780000

def z541 : W := mkw 0x8577ddd38bdffd03 0x042bbeee9c5effe8 0xeffffff38fffff1f 0xbf7fffff9c7ffff8

def z542 : W := mkw 0x0aca6bbff72f3bed 0x2056535dffb979df 0xbfce3fffff3f1fed 0xfdfe71fffff9f8ff

def z543 : W := mkw 0x553404e409d01640 0x92a9a027204e80b2 0x2ff007f00fc01f10 0x997f803f807e00f8

def z544 : W := mkw 0xfdfff7ff610016c0 0x8fefffbffb0800b6 0x3dfffffff0001fff 0xe1efffffff8000ff

def z545 : W := mkw 0x00140824905b6b68 0x0000a0412482db5b 0xfe3c007c00fffff8 0xd7f1e003e007ffff

def z546 : W := mkw 0x0ade2baed77f1ae5 0x2056f15d76bbf8d7 0xbffe3fffffff1ffd 0xfdfff1fffffff8ff

def z547 : W := mkw 0xf7bdd6fd2df016c0 0x9fbdeeb7e96f80b6 0x3ffdc7fc0ff81ffa 0xd9ffee3fe07fc0ff

def z548 : W := mkw 0xfdeb675b40000000 0x0fef5b3ada000000 0x0df3c7f380000016 0xa06f9e3f9c000000

def z549 : W := mkw 0x3beb28000efec000 0x71df59400077f600 0xc3c000000fffe000 0x1e1e0000007fff00

def z550 : W := mkw 0xf5bdd67d20000000 0x0fadeeb3e9000000 0x0dfdc7fc0000001a 0xc06fee3fe0000000

def z551 : W := mkw 0x0000000000000000 0x0000000000000000 0x2e30007000c01f10 0x91718003800600f8

def z552 : W := mkw 0x0014d835205a6348 0x0000a6c1a902d31a 0xca3ff87000ffe71f 0x1651ffc38007ff38

def z553 : W := mkw 0xd5ff47ff8b85bd03 0x06affa3ffc5c2de8 0xefffc7ff8fc7ff1e 0xff7ffe3ffc7e3ff8

def z554 : W := mkw 0x029c02ac057012c0 0x0014e015602b8096 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z555 : W := mkw 0xffff27ee4df016c0 0x9ffff93f726f80b6 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z556 : W := mkw 0x7a9cb22c647002c0 0x9bd4e59163238016 0x100c380c703800e9 0x408061c06381c007

def z557 : W := mkw 0x0014d03520000000 0x0000a681a9000000 0x0031c07000000012 0x00018e0380000000

def z558 : W := mkw 0x0014902420000000 0x0000a48121000000 0x000c380c70000009 0x400061c063800000

def z559 : W := mkw 0xfd77f57760000000 0x0febbfabbb000000 0x0033f873f0000017 0x20019fc39f800000

def z560 : W := mkw 0x020000000ea48000 0x7010000000752400 0x000000000f000000 0x0800000000780000

def z561 : W := mkw 0x00009800300a4028 0x000004c001805201 0x0000380070000001 0x000001c003800000

def z562 : W := mkw 0x0aca2b0a462e0000 0x2056515852317000 0x8fce3f8fff3f000d 0xfc7e71fc7ff9f800

def z563 : W := mkw 0xa857f937f05b6b68 0x0d42bfc9bf82db5b 0xfe3ff87ff0ffffff 0xf7f1ffc3ff87ffff

def z564 : W := mkw 0x0aca2a88072e1080 0x2056515440397084 0xbfce3f8c0f3f18ed 0xddfe71fc6079f8c7

def z565 : W := mkw 0xfdfffffffbdfff6b 0x0fefffffffdefffb 0xffffffffffffffff 0xffffffffffffffff

def z566 : W := mkw 0x87634dd39fafbda7 0x243b1a6e9cfd7ded 0xfff3c7f38ffffff6 0xbfff9e3f9c7fffff

def z567 : W := mkw 0xf8dff33f60000000 0x0fc6ff99fb000000 0x000ff80ff000000f 0x60007fc07f800000

def z568 : W := mkw 0x509c022c00000000 0x0284e01160000000 0x000c000c00000008 0x4000600060000000

def z569 : W := mkw 0x00140824905b0a60 0x0000a0412482d853 0xbe3e387ff0ff1ffd 0xf5f1f1c3ff87f8ff

def z570 : W := mkw 0x8eca6fdbd72f3da7 0x2476537edeb979ed 0xbfce3fffff3f1fed 0xfdfe71fffff9f8ff

def z571 : W := mkw 0x57a806c80da01480 0x92bd4036406d00a4 0x3fcc078c0f3818e8 0xd9fe603c6079c0c7

def z572 : W := mkw 0x856345d30b84b503 0x042b1a2e985c25a8 0x41f1c7f00fc0e712 0x0a0f8e3f807e0738

def z573 : W := mkw 0x0000403520000000 0x00000201a9000000 0x0400007ff0000000 0xe0200003ff800000

def z574 : W := mkw 0x856345d381013d03 0x042b1a2e9c0809e8 0x2df3c7f380001f16 0xa16f9e3f9c0000f8

def z575 : W := mkw 0x00149824b05b4a68 0x0000a4c12582da53 0xbe0e380ff03f18ed 0xf5f071c07f81f8c7

def z576 : W := mkw 0x4000022c60000000 0x0a00001163000000 0x0000000c70000000 0x4000000063800000

def z577 : W := mkw 0xbbfff9136efec000 0x7ddfffc89b77f600 0xcbfff803ffffe01f 0x3e5fffc01fffff00

def z578 : W := mkw 0x39ffb00008d0c000 0x51cffd8000468600 0x49fff80000c0e01f 0x024fffc000060700

def z579 : W := mkw 0x0000000080012900 0x0000000004000948 0xe200000000c7ff00 0x1710000000063ff8

def z580 : W := mkw 0x87eb47db8fa5bd83 0x043f5a3edc7d2dec 0xffffc7ff8ffffffe 0xfffffe3ffc7fffff

def z581 : W := mkw 0x0aca28000efec000 0x705651400077f600 0xcbce38000fffe00d 0x1e5e71c0007fff00

def z582 : W := mkw 0x8acb6b9bd72fb9a7 0x24565b5cdeb97dcd 0xffcfff8fff3ff8ef 0xfffe7ffc7ff9ffc7

def z583 : W := mkw 0x856345538205a903 0x042b1a2a9c102d48 0xcdf3c7f38007e016 0xa66f9e3f9c003f00

def z584 : W := mkw 0x00000102d0010825 0x0000000816800841 0x00000003f0000000 0x200000001f800000

def z585 : W := mkw 0x0014d035a0516b48 0x0000a681ad028b5a 0xee33c07380c7ff16 0xb7719e039c063ff8

def z586 : W := mkw 0x13bc08000efec000 0x709de0400077f600 0xcbfc00000fffe018 0x1e5fe000007fff00

def z587 : W := mkw 0x0000000008d0c000 0x5000000000468600 0x4000000000c0e000 0x0200000000060700

def z588 : W := mkw 0x529c02ac0df016c0 0x9294e015606f80b6 0x320c000c0ff81fe8 0x59906000607fc0ff

def z589 : W := mkw 0x5fbc2eec5dfa16e4 0xb2fde17762efd0b7 0x3ffc3ffc7ff81ff9 0xd9ffe1ffe3ffc0ff

def z590 : W := mkw 0x0014d811b05b6928 0x0000a6c08d82db49 0xca3ff803f0ffe01f 0x3651ffc01f87ff00

def z591 : W := mkw 0x0014d8b5bbdfff6b 0x0000a6c5addefffb 0xfe3ff87fffffffff 0xfff1ffc3ffffffff

def z592 : W := mkw 0x000040918b85bd03 0x000002048c5c2de8 0xee33c0738fc7ff16 0xbf719e039c7e3ff8

def z593 : W := mkw 0xf535d77f60000000 0x0fa9aebbfb000000 0x0431c7fff0000012 0xe0218e3fff800000

def z594 : W := mkw 0x0520044000000000 0x0029002200000000 0x0df007f000000010 0x806f803f80000000

def z595 : W := mkw 0x0a882a88552a10a4 0x2054415442a95085 0x3fcc3f8c7f3818e9 0xd9fe61fc63f9c0c7

def z596 : W := mkw 0x57bcd6fd2df077c8 0x92bde6b7e96f83be 0x7ffdc7fc0ff8fffa 0xdbffee3fe07fc7ff

def z597 : W := mkw 0x13bc00800df016c0 0x909de004006f80b6 0x3bfc00000ff81ff8 0x19dfe000007fc0ff

def z598 : W := mkw 0x8577d5f7ab85bd03 0x042bbeafbd5c2de8 0xefffffffffc7ff1f 0xff7ffffffffe3ff8

def z599 : W := mkw 0x0014900000504000 0x0000a48000028200 0x4031c00000c0e012 0x02018e0000060700

def z600 : W := mkw 0x3bff20000ef48000 0x71dff9000077a400 0x0bfc00000ff80018 0x185fe000007fc000

def z601 : W := mkw 0x5ffe2eec0ffe16c0 0xb2fff177607ff0b6 0xbffe3ffc0fff1ffd 0xddfff1ffe07ff8ff

def z602 : W := mkw 0x056205c28b851c01 0x002b102e145c28e0 0xaff207f38fc71f14 0xbd7f903f9c7e38f8

def z603 : W := mkw 0x800140110000a102 0x04000a0088000508 0x4001c0000000e002 0x02000e0000000700

def z604 : W := mkw 0x020008808ffffd03 0x70100044047fffe8 0xe20000000fffff00 0x1f100000007ffff8

def z605 : W := mkw 0x57bc0eec9dfb1ee0 0x92bde07764efd8f7 0xbffe3fffffff1ffd 0xfdfff1fffffff8ff

def z606 : W := mkw 0xbffffc510efee502 0x75ffffe28877f728 0xcbfff8700fffe71f 0x1e5fffc3807fff38

def z607 : W := mkw 0xfffff77f647002c0 0x9fffffbbfb238016 0x1dfffffff03800ff 0xe0efffffff81c007

def z608 : W := mkw 0x856345d30b849403 0x042b1a2e985c24a0 0x0df3c7f38f000016 0xa86f9e3f9c780000

def z609 : W := mkw 0x00000800000a0000 0x0000004000005000 0x8a0e3800003f000d 0x145071c00001f800

def z610 : W := mkw 0x0288028805201080 0x0014401440290084 0x01c007800f000000 0x080e003c00780000

def z611 : W := mkw 0x57a806ec0da016c0 0x92bd4037606d00b6 0x35c007fc0f001fe0 0xc9ae003fe07800ff

def z612 : W := mkw 0x0aca2800962f0820 0x2056514004b17841 0xbfce380fff3f18ed 0xfdfe71c07ff9f8c7

def z613 : W := mkw 0x2843f811b20fe928 0x61421fc08d907f49 0xc003f803f007e007 0x26001fc01f803f00

def z614 : W := mkw 0xfdff276e40000000 0x0feff93b72000000 0x0dfc07fc00000018 0xc06fe03fe0000000

def z615 : W := mkw 0x5288020804200080 0x9294401040210004 0x0000000000000000 0x0000000000000000

def z616 : W := mkw 0x789cfa3df05b6b68 0x0bc4e7d1ef82db5b 0xfe3ff87ff0ffffff 0xf7f1ffc3ff87ffff

def z617 : W := mkw 0x5520044008800400 0x92a9002200440020 0x0000000000000000 0x0000000000000000

def z618 : W := mkw 0x020008009effeb68 0x7010004004f7ff5b 0xf20000000fffffe0 0x1f900000007fffff

def z619 : W := mkw 0x02000b8ad72f18a5 0x2010005c56b978c5 0xb600078fff3f18e0 0xfdb0003c7ff9f8c7

def z620 : W := mkw 0x0288038ad52118a5 0x0014401c56a908c5 0x3fcc078fff3818e8 0xf9fe603c7ff9c0c7

def z621 : W := mkw 0x00149824305a4268 0x0000a4c12182d213 0x3e3c387c70f81ff9 0xd1f1e1c3e387c0ff

def z622 : W := mkw 0xfdeb27ca4b849403 0x0fef593e525c24a0 0x01c007800f000000 0x080e003c00780000

def z623 : W := mkw 0xfdffff7ff00b0820 0x0feffffbff805841 0xbffffffff03f18ff 0xf5ffffffff81f8c7

def z624 : W := mkw 0x0014900000000000 0x0000a48000000000 0x083ff8000000001f 0x0041ffc000000000

def z625 : W := mkw 0x0163000000000000 0x000b180000000000 0x09f3c00000000016 0x004f9e0000000000

def z626 : W := mkw 0x39eb200000000000 0x01cf590000000000 0x01c0000000000000 0x000e000000000000

def z627 : W := mkw 0x804341138205a903 0x04021a089c102d48 0xee33c07380c7ff16 0xb7719e039c063ff8

def z628 : W := mkw 0x0aca2982872f1801 0x2056514c143978c0 0xafce3f838f3f180d 0xbd7e71fc1c79f8c0

def z629 : W := mkw 0x57bc06c80df01480 0x92bde036406f80a4 0x0bfc07800ff80018 0x185fe03c007fc000

def z630 : W := mkw 0x7feb26c80fa49480 0xf3ff5936407d24a4 0x01c007800f000000 0x080e003c00780000

def z631 : W := mkw 0x0000000000500240 0x0000000000028012 0x3200000000f81fe0 0x119000000007c0ff

def z632 : W := mkw 0x57bc06ec05201080 0x02bde03760290084 0x3ffc07fc0f3818f8 0xd9ffe03fe079c0c7

def z633 : W := mkw 0x3bffb8809fffd8a5 0x71dffdc404fffec5 0xfbfff8000ffff8ff 0x1fdfffc0007fffc7

def z634 : W := mkw 0x3bffb800047a4000 0x71dffdc00023d200 0x09fff8000038001f 0x004fffc00001c000

def z635 : W := mkw 0x0a882a08d42b08a4 0x2054415046a15845 0xbe0e380ff03f18ed 0xf5f071c07f81f8c7

def z636 : W := mkw 0x00000208500000a4 0x0000001042800005 0x1000000c700000e0 0x4080000063800007

def z637 : W := mkw 0x3beb2b8adfaf98a5 0x71df595c56fd7cc5 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z638 : W := mkw 0x0000401100000000 0x0000020088000000 0x0c33c07380000016 0xa0619e039c000000

def z639 : W := mkw 0xc400074a40000000 0x0e20003a52000000 0x0000078000000000 0x0000003c00000000

def z640 : W := mkw 0xad63fdd38b8ffd03 0x656b1fee9c5c7fe8 0xeff3fff38fc7ff17 0xbf7f9fff9c7e3ff8

def z641 : W := mkw 0x840045d381013d03 0x0420022e9c0809e8 0xee33c7f380c7ff16 0xb7719e3f9c063ff8

def z642 : W := mkw 0xc56347ffeb85bd03 0x0e2b1a3fff5c2de8 0xeff3c7ffffc7ff16 0xff7f9e3ffffe3ff8

def z643 : W := mkw 0x3a9cba08547a40a4 0x71d4e5d042a3d205 0x100c380c703800e9 0x408061c06381c007

def z644 : W := mkw 0x3bffb800062e0000 0x21dffdc000317000 0x8bfff8000f3f001f 0x1c5fffc00079f800

def z645 : W := mkw 0xd535447508d0a742 0x96a9aa23a846853a 0x4031c07000c0e712 0x02018e0380060738

def z646 : W := mkw 0xd57745f78bd5bf43 0x96abba2fbc5eadfa 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z647 : W := mkw 0x020008800ffed6c0 0xf0100044007ff6b6 0xf20000000fffffe0 0x1f900000007fffff

def z648 : W := mkw 0x0000028801001080 0x0000001440080084 0x3400078c000018e0 0xc1a0003c600000c7

def z649 : W := mkw 0x00149824b05b6b68 0x0000a4c12582db5b 0xf20c380c70ffffe9 0x579061c06387ffff

def z650 : W := mkw 0x0042018203041001 0x0002100c10182080 0x01c007800f000000 0x080e003c00780000

def z651 : W := mkw 0x4400066c00000000 0x0220003360000000 0x040007fc00000000 0xc020003fe0000000

def z652 : W := mkw 0xf535d47520506348 0x0fa9aea3a902831a 0x4031c07000c0e712 0x02018e0380060738

def z653 : W := mkw 0xffffffffffff1ee5 0xbffffffffffff8f7 0xbfffffffffff1fff 0xfdfffffffffff8ff

def z654 : W := mkw 0x55bc06ec09801400 0x02ade037604c00a0 0x2ffc07fc0fc01f18 0xd97fe03fe07e00f8

def z655 : W := mkw 0x97ff45d38ff5bd03 0x14bffa2e9c7fade8 0xefffc7f38fffff1e 0xbf7ffe3f9c7ffff8

def z656 : W := mkw 0x529cda3db47b6be8 0x9294e6d1eda3db5f 0xfe3ff87ff0ffffff 0xf7f1ffc3ff87ffff

def z657 : W := mkw 0x0adebbaef77f5aed 0x2056f5dd77bbfad7 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z658 : W := mkw 0x5534dc75b8db6f68 0x92a9a6e3adc6db7b 0xfe3ff87ff0ffffff 0xf7f1ffc3ff87ffff

def z659 : W := mkw 0x11bc000000000000 0x008de00000000000 0x09fc000000000018 0x004fe00000000000

def z660 : W := mkw 0x0014d835b00b6928 0x0000a6c1ad805b49 0xcc3ff87ff007e01f 0xe661ffc3ff803f00

def z661 : W := mkw 0x08ca238ac3051801 0x0046511c561828c0 0xafce3f8fff07180d 0xfd7e71fc7ff838c0

def z662 : W := mkw 0x3a88200004200000 0x71d4410000210000 0x0000000000000000 0x0000000000000000

def z663 : W := mkw 0x0a9cfa3df47b6bec 0x2054e7d1efa3db5f 0xfe3ff87ff0ffffff 0xf7f1ffc3ff87ffff

def z664 : W := mkw 0x8577dd77b05b6b68 0x042bbeebbd82db5b 0xfffffffff0ffffff 0xf7ffffffff87ffff

def z665 : W := mkw 0xfdffff7f605a4000 0x0feffffbfb02d200 0xcffffffff0ffe01f 0xf67fffffff87ff00

def z666 : W := mkw 0x00004835b05b6b68 0x00000241ad82db5b 0xf600007ff0ffffe0 0xf7b00003ff87ffff

def z667 : W := mkw 0x0000401180012900 0x000002008c000948 0xc003c0038007e006 0x26001e001c003f00

def z668 : W := mkw 0x0121000008808000 0x0009080000440400 0x4031c00000c0e012 0x02018e0000060700

def z669 : W := mkw 0xbfeb25c20fa49403 0x75ff592e107d24a0 0x01c007800f000000 0x080e003c00780000

def z670 : W := mkw 0x57bc06ec0df016c0 0x92bde037606f80b6 0x01f007f00fc00710 0x080f803f807e0038

def z671 : W := mkw 0x4000022c000002c0 0x8200001160000016 0x1000000c000000e0 0x4080000060000007

def z672 : W := mkw 0x529c022c047002c0 0x9294e01160238016 0x3e3c007c00f81ff8 0xd1f1e003e007c0ff

def z673 : W := mkw 0x460006ec0df016c0 0x92300037606f80b6 0x360007fc0ff81fe0 0xd9b0003fe07fc0ff

def z674 : W := mkw 0x5534046408d00640 0x92a9a02320468032 0x3e3c007c00f81ff8 0xd1f1e003e007c0ff

def z675 : W := mkw 0x000000000880a502 0x0000000000440528 0x4000000000c0e700 0x0200000000060738

def z676 : W := mkw 0x000000000a848000 0x0000000000542400 0xc20000000fc7e000 0x1e100000007e3f00

def z677 : W := mkw 0x08422902d20f0825 0x2042114816907841 0xbe0e380ff03f18ed 0xf5f071c07f81f8c7

def z678 : W := mkw 0x0014d035b0516b68 0x0000a681ad828b5b 0x7431c07ff0c0fff2 0xe3a18e03ff8607ff

def z679 : W := mkw 0x200190000000c000 0x41000c8000000600 0x4001c0000000e002 0x02000e0000000700

def z680 : W := mkw 0x4eca2feed72f1ee5 0xa276517f76b978f7 0xbfce3fffff3f1fed 0xfdfe71fffff9f8ff

def z681 : W := mkw 0x0042000002040000 0x0002100000102000 0x8bc200000f070004 0x1c5e100000783800

def z682 : W := mkw 0x13a800000ca00000 0x109d400000650000 0x01c000000f000000 0x080e000000780000

def z683 : W := mkw 0xffffffff8fffffc3 0xf7fffffffc7ffffe 0xffffffff8fffffff 0xfffffffffc7fffff

def z684 : W := mkw 0x016340118a85a900 0x000b1a008c542d48 0xeff3c0738fc7ff16 0xbf7f9e039c7e3ff8

def z685 : W := mkw 0x8feb67dbcfa5bd87 0x247f5b3ede7d2dec 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z686 : W := mkw 0x57bc9eec0dfa56c0 0x92bde4f7606fd2b6 0xfffffffc0fffffff 0xdfffffffe07fffff

def z687 : W := mkw 0xd7bd46fd0df0b7c2 0x96bdea37e86f85be 0x7ffdc7fc0ff8fffa 0xdbffee3fe07fc7ff

def z688 : W := mkw 0x0534dcf5b9db7f68 0x0029a6e7adcedbfb 0xffffffffffffffff 0xffffffffffffffff

def z689 : W := mkw 0x052004c08b85bd03 0x00290026045c2de8 0xeff007f00fc7ff10 0x9f7f803f807e3ff8

def z690 : W := mkw 0xf535d47520000000 0x0fa9aea3a9000000 0x0c3ff87ff000001f 0xe061ffc3ff800000

def z691 : W := mkw 0x00004835b00b2b68 0x00000241ad80595b 0xbe0e387ff03f1fed 0xf5f071c3ff81f8ff

def z692 : W := mkw 0x0a882a88d72f18a5 0x2054415446b978c5 0xb20c380c7f3f18e9 0x5d9061c063f9f8c7

def z693 : W := mkw 0xfdeb677f60000000 0x0fef5b3bfb000000 0x05c007fff0000000 0xe02e003fff800000

def z694 : W := mkw 0xbfffbdc20ffed403 0x75fffdee107ff6a0 0xcbffff800fffe01f 0x1e5ffffc007fff00

def z695 : W := mkw 0x0aca2b8ad72f18a5 0x2056515c56b978c5 0xb3c007800f3f18e0 0x1d9e003c0079f8c7

def z696 : W := mkw 0x0042010282050801 0x0002100814102840 0x8002000380070004 0x240010001c003800

def z697 : W := mkw 0x004201828b85bd03 0x0002100c145c2de8 0xefc207838fc7ff04 0xbf7e103c1c7e3ff8

def z698 : W := mkw 0x1bfe28000efe0000 0x30dff1400077f000 0x8bfe38000fff001d 0x1c5ff1c0007ff800

def z699 : W := mkw 0x0000002400000240 0x0000000120000012 0x3400007c00001fe0 0xc1a00003e00000ff

def z700 : W := mkw 0x13bc02880df01080 0x109de014406f8084 0x3ffc078c0ff818f8 0xd9ffe03c607fc0c7

def z701 : W := mkw 0x3a9cb8000efec000 0x71d4e5c00077f600 0xc20c38000fffe009 0x1e1061c0007fff00

def z702 : W := mkw 0x57a806c80da01480 0x92bd4036406d00a4 0x2ff007f00fc01f10 0x997f803f807e00f8

def z703 : W := mkw 0x57bc0eec9dfb7fe8 0x92bde07764efdbff 0xfffc07fc0ffffff8 0xdfffe03fe07fffff

def z704 : W := mkw 0x0856f937f25f6b6d 0x2042b7c9bf92fb5b 0xfe3ff87ff0ffffff 0xf7f1ffc3ff87ffff

def z705 : W := mkw 0x129c000004700000 0x1094e00000238000 0x000c000000380008 0x000060000001c000

def z706 : W := mkw 0x0aca2b8adfafbda7 0x2056515c56fd7ded 0xffce3f8fffffffed 0xfffe71fc7fffffff

def z707 : W := mkw 0x57a8ded9bdab7da8 0x92bd46f6cded5bed 0xc1c3ff83ff07e007 0x2e0e1ffc1ff83f00

def z708 : W := mkw 0x09eb230a4a848000 0x004f591852542400 0xcfffff8fffc7e01f 0xfe7ffffc7ffe3f00

def z709 : W := mkw 0x020008809faf98a5 0x2010004404fd7cc5 0xf20000000ffff8e0 0x1f900000007fffc7

def z710 : W := mkw 0x39ffb8000a8ec000 0x61cffdc000547600 0xcbfff8000fc7e01f 0x1e5fffc0007e3f00

def z711 : W := mkw 0x000008809b8ffd2b 0x0000004404dc7fe9 0xe20000000fc7ff00 0x1f100000007e3ff8

def z712 : W := mkw 0x0042010200000000 0x0002100810000000 0x0dce3f8ff000000d 0xe06e71fc7f800000

def z713 : W := mkw 0xb9fff31b60000000 0x0dcfff98db000000 0x0dffff8ff000001f 0xe06ffffc7f800000

def z714 : W := mkw 0x317798000adec000 0x518bbcc00056f600 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z715 : W := mkw 0x08caf31b60000000 0x00465798db000000 0x0dcfff8ff000000f 0xe06e7ffc7f800000

def z716 : W := mkw 0x040044d181013d00 0x002002268c0809e8 0x240007f380001f00 0xa120003f9c0000f8

def z717 : W := mkw 0xfdff276e40000000 0x0feff93b72000000 0x0dfe3ffff000001d 0xe06ff1ffff800000

def z718 : W := mkw 0x8d6365d3cb85bd03 0x046b1b2e9e5c2de8 0xeff3fff3ffc7ff17 0xbf7f9fff9ffe3ff8

def z719 : W := mkw 0x38deb30a40000000 0x01c6f59852000000 0x0dce3f8ff000000d 0xe06e71fc7f800000

def z720 : W := mkw 0x0aca2b8ad72fb9a7 0x2056515c56b97dcd 0xffce3f8fff3ff8ed 0xfffe71fc7ff9ffc7

def z721 : W := mkw 0x0214d8b5b77f7bed 0x2010a6c5adbbfbdf 0xf231c0700ffffff2 0x1f918e03807fffff

def z722 : W := mkw 0x553404e409d01640 0x92a9a027204e80b2 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z723 : W := mkw 0x036308000eae8000 0x201b184000757400 0xcbf3c0000fffe016 0x1e5f9e00007fff00

def z724 : W := mkw 0x3bffb8000efec000 0x71dffdc00077f600 0xeffff8700fffff1f 0x9f7fffc3807ffff8

def z725 : W := mkw 0x08ca230a42040000 0x0046511852102000 0x8fce3f8fff07000d 0xfc7e71fc7ff83800

def z726 : W := mkw 0x0a9cfbbff57b7bed 0x2054e7ddffabdbdf 0x340c3ffff0381fe9 0xe1a061ffff81c0ff

def z727 : W := mkw 0xfc9cf77f60000000 0x0fe4e7bbfb000000 0x0c3ffffff000001f 0xe061ffffff800000

def z728 : W := mkw 0xfdfff77f600002c0 0x8fefffbbfb000016 0x1dfffffff00000ff 0xe0efffffff800007

def z729 : W := mkw 0x856345d389813d00 0x042b1a2e9c4c09e8 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z730 : W := mkw 0xfdfff77f68800400 0x9fefffbbfb440020 0x0dfffffff000001f 0xe06fffffff800000

def z731 : W := mkw 0x529c9a2c047a42c0 0x9294e4d16023d216 0x100c380c003800e9 0x408061c06001c007

def z732 : W := mkw 0x39ffb0000ad4c000 0x51cffd800056a600 0xcbfff8000fc7e01f 0x1e5fffc0007e3f00

def z733 : W := mkw 0xfdfff77f60006108 0x0fefffbbfb000308 0x4dfffffff000e01f 0xe26fffffff800700

def z734 : W := mkw 0xf535d77f60000000 0x0fa9aebbfb000000 0x0c3ffffff000001f 0xe061ffffff800000

def z735 : W := mkw 0x852045d389813d03 0x0429022e9c4c09e8 0x243007f380c01f10 0xa121803f9c0600f8

def z736 : W := mkw 0x840045d381013d03 0x0420022e9c0809e8 0x2e3007f380c01f10 0xb171803f9c0600f8

def z737 : W := mkw 0xfffff77f64200080 0x0fffffbbfb210004 0x1dfffffff03800ff 0xe0efffffff81c007

def z738 : W := mkw 0x3bffba084efec000 0x71dffdd04277f600 0xcbfff80c7fffe01f 0x5e5fffc063ffff00

def z739 : W := mkw 0x029c9800047a4000 0x0014e4c00023d200 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z740 : W := mkw 0x072004c00da01480 0x00390026006d00a4 0x3ff007f00ff81ff0 0x99ff803f807fc0ff

def z741 : W := mkw 0x856345d381013d03 0x042b1a2e9c0809e8 0x25c007f380001f00 0xa12e003f9c0000f8

def z742 : W := mkw 0x6c43beec030ed6c0 0xe3621df7601876b6 0xf403fffc0007ffe7 0xc7a01fffe0003fff

def z743 : W := mkw 0xbbffb9024efec000 0x7ddffdc81277f600 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z744 : W := mkw 0xfd77f57760000000 0x0febbfabbb000000 0x0df3fff3f0000017 0xa06f9fff9f800000

def z745 : W := mkw 0xfdfff77f60000640 0x8fefffbbfb000032 0x0dfffffff000071f 0xe06fffffff800038

def z746 : W := mkw 0x840045d381013fc3 0x8420022e9c0809fe 0x340007f380001fe0 0xa1a0003f9c0000ff

def z747 : W := mkw 0xfffff77f66240000 0x2fffffbbfb312000 0x0dffffffff00001f 0xe86ffffffff80000

def z748 : W := mkw 0x09eb230a40000000 0x004f591852000000 0x0dffff8ff000001f 0xe06ffffc7f800000

def z749 : W := mkw 0x0acb2800062e8000 0x2056594000317400 0xcbcff8000f3fe00f 0x1e5e7fc00079ff00

def z750 : W := mkw 0x856345d383053901 0x042b1a2e9c1829c8 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z751 : W := mkw 0x036300000ea48000 0x701b180000752400 0xcbf3c0000fc7e016 0x1e5f9e00007e3f00

def z752 : W := mkw 0xbdfff55360000000 0x0defffaa9b000000 0x0dfffff3f000001f 0xa06fffff9f800000

def z753 : W := mkw 0x2b63b8000efec000 0x715b1dc00077f600 0xcbf3f8000fffe017 0x1e5f9fc0007fff00

def z754 : W := mkw 0x28cbb30a40000000 0x01465d9852000000 0x0dcfff8ff000000f 0xe06e7ffc7f800000

def z755 : W := mkw 0x3bffba2c7efec2ec 0x71dffdd163f7f617 0xdbfff80c7fffe0ff 0x5edfffc063ffff07

def z756 : W := mkw 0x78ca230a40000000 0x0bc6511852000000 0x0dce3f8ff000000d 0xe06e71fc7f800000

def z757 : W := mkw 0xd53445f789d13f43 0x96a9a22fbc4e89fa 0x243007f380c01f10 0xa121803f9c0600f8

def z758 : W := mkw 0x313590000ad4c000 0x5189ac800056a600 0xc231c0000fc7e012 0x1e118e00007e3f00

def z759 : W := mkw 0x8843f913f20fe92f 0x24421fc89f907f49 0xc003f803f007e007 0x26001fc01f803f00

def z760 : W := mkw 0x816301020a848003 0x040b180810542400 0xcbf3c0000fc7e016 0x1e5f9e00007e3f00

def z761 : W := mkw 0xf535d47528d0e74a 0x0fa9aea3a946873a 0x4031c07000c0e712 0x02018e0380060738

def z762 : W := mkw 0xfdeb67dbc1013d03 0x0fef5b3ede0809e8 0x25c007f380001f00 0xa12e003f9c0000f8

def z763 : W := mkw 0xcc42677f60000000 0x0e62133bfb000000 0x04023ffff0000005 0xe02011ffff800000

def z764 : W := mkw 0x0aca2b8ad72f3da7 0x2056515c56b979ed 0xbfce3f8fff3f1fed 0xfdfe71fc7ff9f8ff

def z765 : W := mkw 0x856345d38b85bd03 0x042b1a2e9c5c2de8 0xc1f3c7f38fc7e716 0x2e0f9e3f9c7e3f38

def z766 : W := mkw 0x0a422982d72f18a5 0x2052114c16b978c5 0xb20000000f3f18e0 0x1d9000000079f8c7

def z767 : W := mkw 0xcc88677f60000000 0x0e64433bfb000000 0x040c3ffff0000009 0xe02061ffff800000

def z768 : W := mkw 0x3bffb8000eaec000 0x71dffdc000757600 0xc9fff8000f07e01f 0x0e4fffc000783f00

def z769 : W := mkw 0x028802ac052012c0 0x0014401560290096 0x3fcc07fc0f381fe8 0xd9fe603fe079c0ff

def z770 : W := mkw 0x57bc06ec052016c0 0x82bde037602900b6 0x3ffc07fc0f381ff8 0xd9ffe03fe079c0ff

def z771 : W := mkw 0x7fffbe6c6efec000 0x7bfffdf36377f600 0xcffffffc7fffe01f 0xde7fffffe3ffff00

def z772 : W := mkw 0xf735dcf5b72f18a5 0x2fb9aee7adb978c5 0xb231c0700f3f18f2 0x1d918e038079f8c7

def z773 : W := mkw 0xfdfff77f62040000 0x0fefffbbfb102000 0x8fffffffff07001f 0xfc7ffffffff83800

def z774 : W := mkw 0xc6004f7f6efec000 0x7e30027bfb77f600 0xc60007ffffffe000 0xfe30003fffffff00

def z775 : W := mkw 0x020008809faf9ca7 0x2010004404fd7ce5 0xb20000000f3f18e0 0x1d9000000079f8c7

def z776 : W := mkw 0x80434913920fe92b 0x04021a489c907f49 0xc003c0038007e006 0x26001e001c003f00

def z777 : W := mkw 0x02149800067e4000 0x2010a4c00033f200 0xca3ff8000fffe01f 0x1e51ffc0007fff00

def z778 : W := mkw 0x47a806ec0da016c0 0x823d4037606d00b6 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z779 : W := mkw 0x07bc06ec0df016c0 0x003de037606f80b6 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z780 : W := mkw 0x02000880977f1ae5 0x2010004404bbf8d7 0xb20000000fff1fe0 0x1d900000007ff8ff

def z781 : W := mkw 0x020098000efec000 0x701004c00077f600 0xc203f8000fffe007 0x1e101fc0007fff00

def z782 : W := mkw 0x85779de63bded66b 0x042bbcef31def6b3 0x11cc3f8c7f3800e9 0x488e61fc63f9c007

def z783 : W := mkw 0x7bffba084efec000 0x7bdffdd04277f600 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z784 : W := mkw 0xc400477f60000000 0x0e20023bfb000000 0x0c0e3ffff000000d 0xe06071ffff800000

def z785 : W := mkw 0x1bff28000efe8000 0x30dff9400077f400 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z786 : W := mkw 0x0bffb8000efec000 0x205ffdc00077f600 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z787 : W := mkw 0x3aca2b8ad72f18a5 0x71d6515c56b978c5 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z788 : W := mkw 0x3135938ad9d1d8a5 0x5189ac9c56ce8ec5 0x7431c78ff0c0f8f2 0xe3a18e3c7f8607c7

def z789 : W := mkw 0x3bffb8006efec000 0x79dffdc00377f600 0xcbfff8007fffe01f 0x1e5fffc003ffff00

def z790 : W := mkw 0x3beb6035bea5ab68 0x71df5b01adf52d5b 0x35c0007fff001fe0 0xe9ae0003fff800ff

def z791 : W := mkw 0x57bc06ec0da01480 0x02bde037606d00a4 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z792 : W := mkw 0x08426913d20f2925 0x204213489e907949 0xc003f803f007e007 0x26001fc01f803f00

def z793 : W := mkw 0x3bffb0000ea48000 0x71dffd8000752400 0xcbfff8000fc7e01f 0x1e5fffc0007e3f00

def z794 : W := mkw 0x7bffb8240efec240 0xf3dffdc12077f612 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z795 : W := mkw 0x840047fff1013fef 0x0420023fff8809ff 0x340007fff0001fe0 0xe1a0003fff8000ff

def z796 : W := mkw 0x3bffb8000efec240 0x71dffdc00077f612 0xfbfff8000fffffff 0x1fdfffc0007fffff

def z797 : W := mkw 0xa8dff33f60000000 0x0d46ff99fb000000 0x0dfffffff000001f 0xe06fffffff800000

def z798 : W := mkw 0xfffff77f64200000 0x7fffffbbfb210000 0x0dfffffff000001f 0xe06fffffff800000

def z799 : W := mkw 0x80434913920fa923 0x04021a489c907d49 0xc003f803f007e007 0x26001fc01f803f00

def z800 : W := mkw 0xd5ffd77f20000000 0x06affebbf9000000 0x0dfffffff000001f 0xe06fffffff800000

def z801 : W := mkw 0xc577d77f60000000 0x0e2bbebbfb000000 0x0dfffffff000001f 0xe06fffffff800000

def z802 : W := mkw 0x7fffbe6c0efec640 0xf3fffdf36077f632 0xcffffffc0fffe71f 0xde7fffffe07fff38

def z803 : W := mkw 0x0000409181013900 0x000002048c0809c8 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z804 : W := mkw 0x8fa96e595caaa5a6 0x247d4b72cae5552d 0x503df87c70f8e7fb 0x4281efc3e387c73f

def z805 : W := mkw 0x032108000efec000 0x701908400077f600 0xc231c0000fffe012 0x1e118e00007fff00

def z806 : W := mkw 0x0aca2b8ad72f18a5 0x2056515c56b978c5 0xffffff8ffffff8ff 0xfffffffc7fffffc7

def z807 : W := mkw 0x3bffb9024efec005 0x71dffdc81277f600 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z808 : W := mkw 0x08ca230a40000000 0x0046511852000000 0x01c23f83f0000005 0x200e11fc1f800000

def z809 : W := mkw 0xfdfff77f60500240 0x0fefffbbfb028012 0x1dfffffff03800ff 0xe0efffffff81c007

def z810 : W := mkw 0x53ff022c0ef482c0 0x929ff8116077a416 0xdbffc00c0fffe0fe 0x5edffe00607fff07

def z811 : W := mkw 0x0000419381013901 0x0000020c9c0809c8 0x240007f380001f00 0xa120003f9c0000f8

def z812 : W := mkw 0x13ff08000efec000 0x709ff8400077f600 0xcbffc0000fffe01e 0x1e5ffe00007fff00

def z813 : W := mkw 0x2a57b8000efec000 0x7152bdc00077f600 0xca3ff8000fffe01f 0x1e51ffc0007fff00

def z814 : W := mkw 0xc40047ffe1013fc3 0x8e20023fff0809fe 0x340007fff0001fe0 0xe1a0003fff8000ff

def z815 : W := mkw 0x0042000002040000 0x0002100000102000 0xcbf3c0000fc7e016 0x1e5f9e00007e3f00

def z816 : W := mkw 0x020008809faf1ca5 0xb010004404fd78e5 0xb20000000f3f18e0 0x1d9000000079f8c7

def z817 : W := mkw 0x0014d33f60000000 0x0000a699fb000000 0x0c3ffffff000001f 0xe061ffffff800000

def z818 : W := mkw 0xfd77f77f60000000 0x0febbfbbfb000000 0x0433fffff0000017 0xe0219fffff800000

def z819 : W := mkw 0x3b77b8000efec000 0x71dbbdc00077f600 0xc233f8000fffe017 0x1e119fc0007fff00

def z820 : W := mkw 0x57bc06ec0df0d6c0 0xd2bde037606f86b6 0x7ffc07fc0ff8fff8 0xdbffe03fe07fc7ff

def z821 : W := mkw 0xfdbdf77f60000000 0x0fedefbbfb000000 0x043dfffff000001b 0xe021efffff800000

def z822 : W := mkw 0x8deb675b4880a502 0x046f5b3ada440528 0x4dfffffff0c0e71f 0xe26fffffff860738

def z823 : W := mkw 0x09eb20000a848000 0x004f590000542400 0xcbfff8000fc7e01f 0x1e5fffc0007e3f00

def z824 : W := mkw 0xaa43f1936df016c0 0x9d521f8c9b6f80b6 0x3203f803fff81fe7 0x39901fc01fffc0ff

def z825 : W := mkw 0x3bffba080efec000 0x71dffdd04077f600 0xcfffff8c0fffe01f 0xde7ffffc607fff00

def z826 : W := mkw 0x8d63655340000000 0x046b1b2a9a000000 0x0df3fff3f0000017 0xa06f9fff9f800000

def z827 : W := mkw 0x789cb2aceb85bd03 0x0bc4e595675c2de8 0xe20c380c7fc7ff09 0x5f1061c063fe3ff8

def z828 : W := mkw 0x2acb2b8ad72f98a5 0x6156595c56b97cc5 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z829 : W := mkw 0x840045d3e1013d03 0x0c20022e9f0809e8 0x240007f3f0001f00 0xa120003f9f8000f8

def z830 : W := mkw 0x000040b5b1013f6b 0x00000205ad8809fb 0x3400007ff0001fe0 0xe1a00003ff8000ff

def z831 : W := mkw 0xfdfff77f6a848000 0x0fefffbbfb542400 0x0dffffffff00001f 0xe86ffffffff80000

def z832 : W := mkw 0x052004c009d01640 0x00290026004e80b2 0x3ff007f00ff81ff0 0x99ff803f807fc0ff

def z833 : W := mkw 0x17bc06c80df01480 0x10bde036406f80a4 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z834 : W := mkw 0x33bd98000efec000 0x719decc00077f600 0xcbfdc0000fffe01a 0x1e5fee00007fff00

def z835 : W := mkw 0xf8dff33f60000000 0x0fc6ff99fb000000 0x0dcfff8ff000000f 0xe06e7ffc7f800000

def z836 : W := mkw 0x57bc06ec0df016c0 0x92bde037606f80b6 0x35cc07fc0f381fe8 0xc9ae603fe079c0ff

def z837 : W := mkw 0x000040b5b1013bed 0x00000205ad8809df 0x3400007ff0001fe0 0xe1a00003ff8000ff

def z838 : W := mkw 0x569c06ec057016c0 0x92b4e037602b80b6 0x3fcc07fc0f381fe8 0xd9fe603fe079c0ff

def z839 : W := mkw 0x57a806c80da01480 0x92bd4036406d00a4 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z840 : W := mkw 0x57bc06ec0df016c0 0x92bde037606f80b6 0x3ffe3ffffff81ffd 0xf9fff1ffffffc0ff

def z841 : W := mkw 0x7bffb8242efec000 0x7bdffdc12177f600 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z842 : W := mkw 0xed63f77f60000000 0x0f6b1fbbfb000000 0x0df3fffff0000017 0xe06f9fffff800000

def z843 : W := mkw 0x7a9cba2c647a42c0 0xfbd4e5d16323d216 0x100c380c703800e9 0x408061c06381c007

def z844 : W := mkw 0x844345d38305bd03 0x04221a2e9c182de8 0x240007f380001f00 0xa120003f9c0000f8

def z845 : W := mkw 0x0aca2b8ad72f39a5 0x2056515c56b979cd 0xffce3f8fffffffed 0xfffe71fc7fffffff

def z846 : W := mkw 0x016301020a848000 0x000b180810542400 0xcff3c7838fc7e016 0xbe7f9e3c1c7e3f00

def z847 : W := mkw 0x57bc06ec0df016c0 0x92bde037606f80b6 0x33f007f00ff81ff0 0x199f803f807fc0ff

def z848 : W := mkw 0x017790000a848000 0x000bbc8000542400 0xcbfff8000fc7e01f 0x1e5fffc0007e3f00

def z849 : W := mkw 0x4414d67d20000000 0x0220a6b3e9000000 0x0c3ffffff000001f 0xe061ffffff800000

def z850 : W := mkw 0xfdfff75b60000000 0x0fefffbadb000000 0x09ffff83f000001f 0x204ffffc1f800000

def z851 : W := mkw 0x016308000adec000 0x000b18400056f600 0xcbf3c0000fffe016 0x1e5f9e00007fff00

def z852 : W := mkw 0x02880a88972f18a5 0x2014405444b978c5 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z853 : W := mkw 0x056304400a848400 0x002b182200542420 0xcbf3c0700fc7e716 0x1e5f9e03807e3f38

def z854 : W := mkw 0x7bffbb2e6efec000 0x7bdffdd97377f600 0xcfffff8fffffe01f 0xfe7ffffc7fffff00

def z855 : W := mkw 0x7014d835b05b6b68 0x0b80a6c1ad82db5b 0xfe3ff87ff0ffffff 0xf7f1ffc3ff87ffff

def z856 : W := mkw 0x3beb28000eae8000 0x71df594000757400 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z857 : W := mkw 0xfffff77f6ea48000 0x7fffffbbfb752400 0xcfffffffffc7e01f 0xfe7ffffffffe3f00

def z858 : W := mkw 0x557704640ad48640 0x92abb8232056a432 0xcbf3c0700fc7e716 0x1e5f9e03807e3f38

def z859 : W := mkw 0xffeb27ca4fa49480 0xffff593e527d24a4 0x01c007800f000000 0x080e003c00780000

def z860 : W := mkw 0xbe9cfdd3857b7d03 0x75f4e7ee9c2bdbe8 0x240c3ff380381f09 0xa12061ff9c01c0f8

def z861 : W := mkw 0xbfffbc400efec402 0x75fffde20077f620 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z862 : W := mkw 0x13bc98000efec000 0x709de4c00077f600 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z863 : W := mkw 0x00000880915b7fe8 0x80000044048adbff 0xf200000000ffffe0 0x179000000007ffff

def z864 : W := mkw 0x00000880930f1821 0x00000044049878c1 0xb20000000f3f18e0 0x1d9000000079f8c7

def z865 : W := mkw 0x3fffbc400efec000 0x71fffde20077f600 0xcffffff00fffe01f 0x9e7fffff807fff00

def z866 : W := mkw 0x7bffba2c3efec2e8 0xf3dffdd161f7f617 0xdbfff80c7fffe0ff 0x5edfffc063ffff07

def z867 : W := mkw 0x0aca2800062e0000 0x2056514000317000 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z868 : W := mkw 0x856345d39b85bda7 0x042b1a2e9cdc2ded 0xfff3c7f38fc7fff6 0xbfff9e3f9c7e3fff

def z869 : W := mkw 0xf7bd06ec0df016c0 0x9fbde837606f80b6 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z870 : W := mkw 0x440046fd81013fc0 0x82200237ec0809fe 0x340007ff80001fe0 0xe1a0003ffc0000ff

def z871 : W := mkw 0xffeb27ca4fa49487 0x2fff593e527d24a4 0x01c007800f000000 0x080e003c00780000

def z872 : W := mkw 0xd5bc47ff81013d03 0x06ade23ffc0809e8 0x2dfc07ff80001f18 0xe16fe03ffc0000f8

def z873 : W := mkw 0xfdfff77f62040005 0x2fefffbbfb102000 0x0dfffffff000001f 0xe06fffffff800000

def z874 : W := mkw 0xfdfff77f60000000 0x0fefffbbfb000000 0x01cfff8ff000000f 0x600e7ffc7f800000

def z875 : W := mkw 0xfcdef77f60000000 0x0fe6f7bbfb000000 0x0dce3ffff000000d 0xe06e71ffff800000

def z876 : W := mkw 0x5d762d66dadf0e65 0xb2ebb16b36d6f873 0x80323873f0c70715 0x240191c39f863838

def z877 : W := mkw 0x5534d47528d00640 0x92a9a6a3a9468032 0x0031c07000c00712 0x00018e0380060038

def z878 : W := mkw 0x5fbc26ec4df016c0 0x92fde137626f80b6 0x3ffc3ffc7ff81ff9 0xd9ffe1ffe3ffc0ff

def z879 : W := mkw 0xfdfff77f62048000 0x0fefffbbfb102400 0xcdfffffff007e01f 0xe66fffffff803f00

def z880 : W := mkw 0xd2df433f8675abc3 0x9696fa19fc33ad5e 0xd00fc00f803fe0ee 0x66807e007c01ff07

def z881 : W := mkw 0x840045f781013f43 0x0420022fbc0809fa 0x340007ff80001fe0 0xe1a0003ffc0000ff

def z882 : W := mkw 0x0042d913b20f6929 0x000216c89d907b49 0xc003f803f007e007 0x26001fc01f803f00

def z883 : W := mkw 0x804341938305b903 0x04021a0c9c182dc8 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z884 : W := mkw 0x3bffb8000efec2c0 0xf1dffdc00077f616 0xdbfff8000fffe0ff 0x1edfffc0007fff07

def z885 : W := mkw 0xf5bdd67d20000000 0x0fadeeb3e9000000 0x0dfffffff000001f 0xe06fffffff800000

def z886 : W := mkw 0xa843f913b20fe92b 0x65421fc89d907f49 0xc003f803f007e007 0x26001fc01f803f00

def z887 : W := mkw 0x3bebb8000eaec000 0x71df5dc000757600 0xcbf3f8000fc7e017 0x1e5f9fc0007e3f00

def z888 : W := mkw 0x3bffb8001efec0a4 0x71dffdc000f7f605 0xdbfff8000fffe0ff 0x1edfffc0007fff07

def z889 : W := mkw 0x0000030a40000000 0x0000001852000000 0x0c0e3f8ff000000d 0xe06071fc7f800000

def z890 : W := mkw 0x841445f781513f43 0x0420a22fbc0a89fa 0x3e3c07ff80f81ff8 0xf1f1e03ffc07c0ff

def z891 : W := mkw 0xc40045f7a1013d03 0x0e20022fbd0809e8 0x240007f380001f00 0xa120003f9c0000f8

def z892 : W := mkw 0xec00f77f60000000 0x0f6007bbfb000000 0x04003ffff0000001 0xe02001ffff800000

def z893 : W := mkw 0x3bffb8240efec240 0x71dffdc12077f612 0xcbfff8700fffe71f 0x1e5fffc3807fff38

def z894 : W := mkw 0x056304400a848000 0x002b182200542400 0xcff3c7f00fc7e016 0x9e7f9e3f807e3f00

def z895 : W := mkw 0x0aca2982972f1821 0x2056514c14b978c1 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z896 : W := mkw 0x02000880957b7be8 0x0010004404abdbdf 0xf20000000fffffe0 0x1f900000007fffff

def z897 : W := mkw 0x39eb20000a848000 0x01cf590000542400 0xcbf3c0000fc7e016 0x1e5f9e00007e3f00

def z898 : W := mkw 0x844245d383053d03 0x0422122e9c1829e8 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z899 : W := mkw 0x016300000ad4c000 0x500b18000056a600 0xcbf3c0000fc7e016 0x1e5f9e00007e3f00

def z900 : W := mkw 0x7fffbc640efec640 0xf3fffde32077f632 0xfffff87c0fffffff 0xdfffffc3e07fffff

def z901 : W := mkw 0x8563455300000000 0x042b1a2a98000000 0x0dfffffff000001f 0xe06fffffff800000

def z902 : W := mkw 0x77bc96ec0df056c0 0xd3bde4b7606f82b6 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z903 : W := mkw 0x2a43b800062ec000 0x61521dc000317600 0xc203f8000f3fe007 0x1e101fc00079ff00

def z904 : W := mkw 0x08deb30a40000000 0x0046f59852000000 0x0dffff8ff000001f 0xe06ffffc7f800000

def z905 : W := mkw 0x7dfff67d20000000 0x03efffb3e9000000 0x0dfffffff000001f 0xe06fffffff800000

def z906 : W := mkw 0xfffff77f6ef48000 0x7fffffbbfb77a400 0x0ffffffffff8001f 0xf87fffffffffc000

def z907 : W := mkw 0x8cca67dbc1013d03 0x0466533ede0809e8 0x2dce3ffff0001f0d 0xe16e71ffff8000f8

def z908 : W := mkw 0x57bc96ec0df056c0 0x92bde4b7606f82b6 0x7ffdc7fc0ff8fffa 0xdbffee3fe07fc7ff

def z909 : W := mkw 0x856345d30b849400 0x042b1a2e985c24a0 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z910 : W := mkw 0x296320000a848000 0x614b190000542400 0xcbf3c0000fc7e016 0x1e5f9e00007e3f00

def z911 : W := mkw 0xbdfff75b40000000 0x05efffbada000000 0x0dfffffff000001f 0xe06fffffff800000

def z912 : W := mkw 0xaacb2b8ad72f18a5 0x2d56595c56b978c5 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z913 : W := mkw 0x8000439bd10139a7 0x0400021cde8809cd 0x3400078ff00018e0 0xe1a0003c7f8000c7

def z914 : W := mkw 0x020008809fffffeb 0x9010004404ffffff 0xf20000000fffffe0 0x1f900000007fffff

def z915 : W := mkw 0x39ffb30a48d0c000 0x51cffd9852468600 0x4dffff8ff0c0e01f 0xe26ffffc7f860700

def z916 : W := mkw 0x7bffba2c7efec268 0x7bdffdd163f7f613 0xdbfff80c7fffe0ff 0x5edfffc063ffff07

def z917 : W := mkw 0x317790000a848000 0x018bbc8000542400 0xcbf3c0000fc7e016 0x1e5f9e00007e3f00

def z918 : W := mkw 0x0534d47528d06748 0x0029a6a3a946833a 0x4031c07000c0e712 0x02018e0380060738

def z919 : W := mkw 0xc400d77f60000000 0x0e2006bbfb000000 0x0403fffff0000007 0xe0201fffff800000

def z920 : W := mkw 0xfdfff77f68800000 0x0fefffbbfb440000 0x0fffffffffc0001f 0xf87ffffffffe0000

def z921 : W := mkw 0x004300000a848000 0x0002180000542400 0xc203c0000fc7e006 0x1e101e00007e3f00

def z922 : W := mkw 0xfdeb2f4ad05b6b68 0x0fef597a5682db5b 0xf3c0078000ffffe0 0x179e003c0007ffff

def z923 : W := mkw 0x856345d3db85bd27 0x042b1a2e9edc2de9 0xeff3c7f3ffc7ff16 0xbf7f9e3f9ffe3ff8

def z924 : W := mkw 0x5dfe276e48d00640 0x92eff13b72468032 0x0dfe3ffff0c0071d 0xe06ff1ffff860038

def z925 : W := mkw 0x00000880910b1820 0x00000044048858c1 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z926 : W := mkw 0x02000880972fb9a7 0x2010004404b97dcd 0xf20000000f3ff8e0 0x1f9000000079ffc7

def z927 : W := mkw 0x3bffb8000efec000 0x71dffdc00077f600 0xcffff80fffffe01f 0xfe7fffc07fffff00

def z928 : W := mkw 0x78def33f60000000 0x0bc6f799fb000000 0x0dfffffff000001f 0xe06fffffff800000

def z929 : W := mkw 0x13ff98000efec000 0x109ffcc00077f600 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z930 : W := mkw 0xfffff77f6cf0c000 0x5fffffbbfb678600 0x4ffffffffff8e01f 0xfa7fffffffffc700

def z931 : W := mkw 0x13bc4035bcf12b68 0x109de201ade7895b 0x3ffc007ffff81ff8 0xf9ffe003ffffc0ff

def z932 : W := mkw 0x7bffba2c0efec2c0 0xf3dffdd16077f616 0xfffff87c0fffffff 0xdfffffc3e07fffff

def z933 : W := mkw 0x029c9a2c347a42e8 0x0014e4d161a3d217 0x100c380c703800e9 0x408061c06381c007

def z934 : W := mkw 0x3bffb800062ec000 0x61dffdc000317600 0xcbfff8000f3fe01f 0x1e5fffc00079ff00

def z935 : W := mkw 0x012100000a848000 0x0009080000542400 0xc231c0000fc7e012 0x1e118e00007e3f00

def z936 : W := mkw 0x88cb631b40000000 0x04465b18da000000 0x0dcfff8ff000000f 0xe06e7ffc7f800000

def z937 : W := mkw 0xfdfff77f60000000 0x0fefffbbfb000000 0x05cc3ffff0000009 0xe02e61ffff800000

def z938 : W := mkw 0xc40047ff81013d03 0x0620023ffc0809e8 0x240007ff80001f00 0xe120003ffc0000f8

def z939 : W := mkw 0xffffbf6e4efec000 0x7ffffdfb7277f600 0xcffffffc0fffe01f 0xde7fffffe07fff00

def z940 : W := mkw 0x052004c009801400 0x00290026004c00a0 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z941 : W := mkw 0x0288028805201080 0x0014401440290084 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z942 : W := mkw 0x037798000efec000 0x701bbcc00077f600 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z943 : W := mkw 0x02420982972f18a5 0x2012104c14b978c5 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z944 : W := mkw 0xb56345d38b85bd03 0x55ab1a2e9c5c2de8 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z945 : W := mkw 0x58de232e40000000 0x02c6f11972000000 0x0dce3f8ff000000d 0xe06e71fc7f800000

def z946 : W := mkw 0xa8cb230a40000000 0x0d46591852000000 0x0dce3f8ff000000d 0xe06e71fc7f800000

def z947 : W := mkw 0x0014d811905b6920 0x0000a6c08c82db49 0xfe3ff87ff0ffffff 0xf7f1ffc3ff87ffff

def z948 : W := mkw 0x840045f7a1013f4b 0x0420022fbd0809fa 0x240007f380001f00 0xa120003f9c0000f8

def z949 : W := mkw 0x02000880972f18a5 0x2010004404b978c5 0xbe0c000c0f3f18e8 0xddf060006079f8c7

def z950 : W := mkw 0xfdfff77f60000000 0x0fefffbbfb000000 0x3ffffffff03818ff 0xf1ffffffff81c0c7

def z951 : W := mkw 0x0aca230a44200080 0x0056511852210004 0x1dce3f8ff03800ed 0xe0ee71fc7f81c007

def z952 : W := mkw 0x3beb20000ea48000 0x71df590000752400 0xc1c3c0000f07e006 0x0e0e1e0000783f00

def z953 : W := mkw 0xbfeb27ca4fa49487 0x75ff593e527d24a4 0x01c007800f000000 0x080e003c00780000

def z954 : W := mkw 0x02000880972f3da7 0x2010004404b979ed 0xb20000000f3f1fe0 0x1d9000000079f8ff

def z955 : W := mkw 0x5fbc26ec4df016c4 0xb2fde137626f80b6 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z956 : W := mkw 0x036300000ef48000 0x101b18000077a400 0xcbf3c0000fffe016 0x1e5f9e00007fff00

def z957 : W := mkw 0x856305420a848000 0x042b182a10542400 0xcbf3c7800fc7e016 0x1e5f9e3c007e3f00

def z958 : W := mkw 0x8cca675b40000000 0x0466533ada000000 0x0dce3ffff000000d 0xe06e71ffff800000

def z959 : W := mkw 0x57bc96ec0df016c0 0x92bde4b7606f80b6 0x3ffffffc0ff81fff 0xd9ffffffe07fc0ff

def z960 : W := mkw 0x57a806ec0df016c0 0x92bd4037606f80b6 0x37c007fc0ff81fe0 0xd9be003fe07fc0ff

def z961 : W := mkw 0x2adfb800067ec000 0x6156fdc00033f600 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z962 : W := mkw 0x17bc04e40df01640 0x10bde027206f80b2 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z963 : W := mkw 0x02000880972f3bed 0x2010004404b979df 0xb20000000f3f1fe0 0x1d9000000079f8ff

def z964 : W := mkw 0x8577d57728d0e74a 0x042bbeabb946873a 0x4dfffffff0c0e71f 0xe26fffffff860738

def z965 : W := mkw 0x073404e40df016c0 0x9039a027206f80b6 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z966 : W := mkw 0xfffff77f647002c0 0x9fffffbbfb238016 0x3ffffffff0f81fff 0xf1ffffffff87c0ff

def z967 : W := mkw 0xa843f913f20f692d 0x2d421fc89f907b49 0xc003f803f007e007 0x26001fc01f803f00

def z968 : W := mkw 0x3beb230a4ea48000 0x71df591852752400 0x0dce3f8fff00000d 0xe86e71fc7ff80000

def z969 : W := mkw 0x57bc06ec0df016c0 0x92bde037606f80b6 0xffffc7fc0ffffffe 0xdffffe3fe07fffff

def z970 : W := mkw 0x7fffbe480efec000 0x73fffdf24077f600 0xcbffff800fffe01f 0x1e5ffffc007fff00

def z971 : W := mkw 0x3bffb8242efec000 0x71dffdc12177f600 0xcbfff80c7fffe01f 0x5e5fffc063ffff00

def z972 : W := mkw 0x0288028805201080 0x0014401440290084 0x3fce3f8fff3818ed 0xf9fe71fc7ff9c0c7

def z973 : W := mkw 0xadebf75b60000000 0x0d6f5fbadb000000 0x0dfffffff000001f 0xe06fffffff800000

def z974 : W := mkw 0xac43f55360000000 0x0d621faa9b000000 0x0403fff3f0000007 0xa0201fff9f800000

def z975 : W := mkw 0x029c02ac0df016c0 0x9014e015606f80b6 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z976 : W := mkw 0xfffff77f6cf00240 0x1fffffbbfb678012 0x3ffffffffff81fff 0xf9ffffffffffc0ff

def z977 : W := mkw 0x00004835b00b2b68 0x00000241ad80595b 0xfe3ff87ff0ffffff 0xf7f1ffc3ff87ffff

def z978 : W := mkw 0x2bebb8000eaec000 0x615f5dc000757600 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z979 : W := mkw 0xf577d57720000000 0x0fabbeabb9000000 0x0dfffffff000001f 0xe06fffffff800000

def z980 : W := mkw 0x0aca2b0ad62f0820 0x2056515856b17841 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z981 : W := mkw 0x53bc9a2c3cfa42e8 0x929de4d161e7d217 0xdbfff80c7fffe0ff 0x5edfffc063ffff07

def z982 : W := mkw 0x220198000efec000 0x71100cc00077f600 0xc201c0000fffe002 0x1e100e00007fff00

def z983 : W := mkw 0x8563d55320000000 0x042b1eaa99000000 0x0df3fff3f0000017 0xa06f9fff9f800000

def z984 : W := mkw 0x00000880935f7b69 0x00000044049afbdb 0xf20000000fffffe0 0x1f900000007fffff

def z985 : W := mkw 0x3bffb9020efec000 0x71dffdc81077f600 0xcfffff838fffe01f 0xbe7ffffc1c7fff00

def z986 : W := mkw 0x0acb2b8ad72f98a5 0x2056595c56b97cc5 0xffcfff8fff3ff8ef 0xfffe7ffc7ff9ffc7

def z987 : W := mkw 0x8dfff77f60000000 0x046fffbbfb000000 0x0dfffffff000001f 0xe06fffffff800000

def z988 : W := mkw 0xbbffb9020efec003 0x75dffdc81077f600 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z989 : W := mkw 0x57a806ec0da016c0 0x92bd4037606d00b6 0x3fcc07fc0f381fe8 0xd9fe603fe079c0ff

def z990 : W := mkw 0x0088020800000000 0x0004401040000000 0x0dce3f8ff000000d 0xe06e71fc7f800000

def z991 : W := mkw 0x3bffb8001efec268 0x71dffdc000f7f613 0xdbfff8000fffe0ff 0x1edfffc0007fff07

def z992 : W := mkw 0xfdebf75b60000000 0x0fef5fbadb000000 0x0dcfff8ff000000f 0xe06e7ffc7f800000

def z993 : W := mkw 0x0aca2b8ad72f18a5 0x2056515c56b978c5 0x91ce3f8fff3f00ed 0x6c8e71fc7ff9f807

def z994 : W := mkw 0x02000880952b18a0 0x0010004404a958c5 0xb20000000f3f18e0 0x1d9000000079f8c7

def z995 : W := mkw 0x856345d38b85bd03 0x042b1a2e9c5c2de8 0xe3f1c7f00fc7ff12 0x1f1f8e3f807e3ff8

def z996 : W := mkw 0xfdfff77f68d00000 0x1fefffbbfb468000 0x0dfffffff0c0001f 0xe06fffffff860000

def z997 : W := mkw 0x0beb2a085eae80a4 0x205f595042f57405 0xdbfff80c7fffe0ff 0x5edfffc063ffff07

def z998 : W := mkw 0xfdfff77f68808000 0x5fefffbbfb440400 0x0dfffffff000001f 0xe06fffffff800000

def z999 : W := mkw 0x08ca631b40000000 0x00465318da000000 0x0dfffffff000001f 0xe06fffffff800000

def z1000 : W := mkw 0x00569800025e4000 0x0002b4c00012f200 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z1001 : W := mkw 0x3bffb9024efec000 0x71dffdc81277f600 0xcbfff803ffffe01f 0x3e5fffc01fffff00

def z1002 : W := mkw 0x7fbc26ec4df016c0 0x9bfde137626f80b6 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z1003 : W := mkw 0x856345d30b84b503 0x042b1a2e985c25a8 0xcbf3c7f00fc7e716 0x1e5f9e3f807e3f38

def z1004 : W := mkw 0x7fffbe6c0efec6c0 0xf3fffdf36077f636 0xdbfff87c0fffe7ff 0x5edfffc3e07fff3f

def z1005 : W := mkw 0xfdfff77f60500240 0x0fefffbbfb028012 0x0dfffffff0c0071f 0xe06fffffff860038

def z1006 : W := mkw 0xfdfff77f68d06748 0x9fefffbbfb46833a 0x4dfffffff0c0e71f 0xe26fffffff860738

def z1007 : W := mkw 0x000042bdb1013be8 0x00000215ed8809df 0x340007fff0001fe0 0xe1a0003fff8000ff

def z1008 : W := mkw 0xfffff77f6cf002c0 0x9fffffbbfb678016 0x1ffffffffff800ff 0xf8ffffffffffc007

def z1009 : W := mkw 0x020008809faf1ca5 0x2010004404fd78e5 0xb20000000fff1fe0 0x1d900000007ff8ff

def z1010 : W := mkw 0x77bd06ec0df096c0 0xd3bde837606f84b6 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z1011 : W := mkw 0x57bd06ec0df096c0 0x92bde837606f84b6 0x7ffdc7fc0ff8fffa 0xdbffee3fe07fc7ff

def z1012 : W := mkw 0x0043000002048000 0x0002180000102400 0xcbc3c0000f07e006 0x1e5e1e0000783f00

def z1013 : W := mkw 0x472006ec0df016c0 0x92390037606f80b6 0x3ff007fc0ff81ff0 0xd9ff803fe07fc0ff

def z1014 : W := mkw 0x0000088099db7f68 0x0000004404cedbfb 0xf20000000fffffe0 0x1f900000007fffff

def z1015 : W := mkw 0x0aca2b8ad72f18a5 0x2056515c56b978c5 0xbffe3fffffff1ffd 0xfdfff1fffffff8ff

def z1016 : W := mkw 0x7bffba2c6efec2c0 0xfbdffdd16377f616 0xdbfff80c7fffe0ff 0x5edfffc063ffff07

def z1017 : W := mkw 0x13bc02ac0df012c0 0x109de015606f8096 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z1018 : W := mkw 0xc40047db81013d83 0x8620023edc0809ec 0x240007f380001f00 0xa120003f9c0000f8

def z1019 : W := mkw 0x0adef3bf677473cd 0x2056f79dfb3ba39e 0x41f1c7f00fc0e712 0x0a0f8e3f807e0738

def z1020 : W := mkw 0x08de232e40500240 0x0046f11972028012 0x3ffe3ffff0f81ffd 0xf1fff1ffff87c0ff

def z1021 : W := mkw 0x02000880972f39a5 0x2010004404b979cd 0xf20000000fffffe0 0x1f900000007fffff

def z1022 : W := mkw 0x852144d18b85bd03 0x04290a268c5c2de8 0xeff1c7f00fc7ff12 0x9f7f8e3f807e3ff8

def z1023 : W := mkw 0x39fff33f60000000 0x01cfff99fb000000 0x0dfffffff000001f 0xe06fffffff800000

def z1024 : W := mkw 0xad63f55360000000 0x0d6b1faa9b000000 0x01c3ff83f0000007 0x200e1ffc1f800000

def z1025 : W := mkw 0x0000409181013d03 0x000002048c0809e8 0x2400007380001f00 0xa12000039c0000f8

def z1026 : W := mkw 0x0888230a40000000 0x0044411852000000 0x040c3f8ff0000009 0xe02061fc7f800000

def z1027 : W := mkw 0x55bc066c00000000 0x02ade03360000000 0x0dfe3ffff000001d 0xe06ff1ffff800000

def z1028 : W := mkw 0x020008809fff18a5 0x3010004404fff8c5 0xb20000000fff18e0 0x1d900000007ff8c7

def z1029 : W := mkw 0x840045d391013d23 0x0420022e9c8809e9 0x340007fff0001fe0 0xe1a0003fff8000ff

def z1030 : W := mkw 0x7a9cba2c747a42ec 0x2bd4e5d163a3d217 0x100c380c703800e9 0x408061c06381c007

def z1031 : W := mkw 0x0aca230a44200084 0x2056511852210004 0x0dce3f8ff000000d 0xe06e71fc7f800000

def z1032 : W := mkw 0xfdbcf77f60000000 0x0fede7bbfb000000 0x0dfc3ffff0000019 0xe06fe1ffff800000

def z1033 : W := mkw 0x3bffbb0a5efec0a4 0x71dffdd852f7f605 0xdfffff8fffffe0ff 0xfefffffc7fffff07

def z1034 : W := mkw 0xfffff77f64200084 0x2fffffbbfb210004 0x0dfffffff000001f 0xe06fffffff800000

def z1035 : W := mkw 0x28cab30a60000000 0x0946559853000000 0x0dce3f8ff000000d 0xe06e71fc7f800000

def z1036 : W := mkw 0x8000419381013903 0x0400020c9c0809c8 0x2400078380001800 0xa120003c1c0000c0

def z1037 : W := mkw 0xfdfff77f60002502 0x0fefffbbfb000128 0x0dfffffff000071f 0xe06fffffff800038

def z1038 : W := mkw 0xfdfff77f60000000 0x0fefffbbfb000000 0xcffffffff0c7e01f 0xf67fffffff863f00

def z1039 : W := mkw 0xffffbc400efec000 0x7ffffde20077f600 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z1040 : W := mkw 0xfdfff77f6ad4c000 0x5fefffbbfb56a600 0xcfffffffffc7e01f 0xfe7ffffffffe3f00

def z1041 : W := mkw 0xfffff77f6cf006c0 0x9fffffbbfb678036 0x1dfffffff0f807ff 0xe0efffffff87c03f

def z1042 : W := mkw 0x844245d381013d03 0x0422122e9c0809e8 0x2dc207f380001f04 0xa16e103f9c0000f8

def z1043 : W := mkw 0xfcdff77f60000000 0x0fe6ffbbfb000000 0x040ffffff000000f 0xe0207fffff800000

def z1044 : W := mkw 0x3014d835b05b6b68 0x5180a6c1ad82db5b 0xfe3ff87ff0ffffff 0xf7f1ffc3ff87ffff

def z1045 : W := mkw 0x00000880915b7f6b 0x00000044048adbfb 0xf200000000ffffe0 0x179000000007ffff

def z1046 : W := mkw 0x840044d181013d03 0x042002268c0809e8 0x2000007000001f00 0x01000003800000f8

def z1047 : W := mkw 0x0a882b8ad52b18a5 0x2054415c56a958c5 0x3fcc3f8fff3818e9 0xf9fe61fc7ff9c0c7

def z1048 : W := mkw 0xad6365d3cb85bd03 0x0d6b1b2e9e5c2de8 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z1049 : W := mkw 0xc414d77f60000000 0x0e20a6bbfb000000 0x040c3ffff0000009 0xe02061ffff800000

def z1050 : W := mkw 0x856344d10b84b502 0x042b1a26885c25a8 0xeff3c7f00fc7ff16 0x9f7f9e3f807e3ff8

def z1051 : W := mkw 0x4cca276e40000000 0x0266513b72000000 0x0dce3ffff000000d 0xe06e71ffff800000

def z1052 : W := mkw 0xd69c47ff85713fc3 0x96b4e23ffc2b89fe 0x340c07ff80381fe8 0xe1a0603ffc01c0ff

def z1053 : W := mkw 0x00000880915b7bed 0x00000044048adbdf 0xf200000000ffffe0 0x179000000007ffff

def z1054 : W := mkw 0x00000880930f1825 0x20000044049878c1 0xa20000000f071800 0x1d100000007838c0

def z1055 : W := mkw 0x840047dbc1013d03 0x0420023ede0809e8 0x240007fff0001f00 0xe120003fff8000f8

def z1056 : W := mkw 0x469c06ec057016c0 0x8234e037602b80b6 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z1057 : W := mkw 0x7a9cba2c747a42e8 0x9bd4e5d163a3d217 0x100c380c703800e9 0x408061c06381c007

def z1058 : W := mkw 0xeccbf77f60000000 0x0f665fbbfb000000 0x0dcffffff000000f 0xe06e7fffff800000

def z1059 : W := mkw 0xd535d47528d0e74a 0x96a9aea3a946873a 0x4031c07000c0e712 0x02018e0380060738

def z1060 : W := mkw 0xa843f31b60000000 0x0d421f98db000000 0x0403ff8ff0000007 0xe0201ffc7f800000

def z1061 : W := mkw 0x1bfe230a4cf00000 0x10dff11852678000 0x0ffe3f8ffff8001d 0xf87ff1fc7fffc000

def z1062 : W := mkw 0x036308809faf98a5 0x201b184404fd7cc5 0xfbf3c0000ffff8f6 0x1fdf9e00007fffc7

def z1063 : W := mkw 0xfdfff77f68808402 0x0fefffbbfb440420 0x0dfffffff000001f 0xe06fffffff800000

def z1064 : W := mkw 0x08422982d30f1825 0x2042114c169878c1 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z1065 : W := mkw 0x569cdefdb57b7fe8 0x92b4e6f7edabdbff 0x340c3ffff0381fe9 0xe1a061ffff81c0ff

def z1066 : W := mkw 0x0aca2b8a572e10a5 0x2056515c52b97085 0x1dce3f8fff3800ed 0xe8ee71fc7ff9c007

def z1067 : W := mkw 0xfffff77f64200000 0x0fffffbbfb210000 0x0fffffffff38001f 0xf87ffffffff9c000

def z1068 : W := mkw 0x77bd96ec0df016c0 0x93bdecb7606f80b6 0x3ffdc7fc0ff81ffa 0xd9ffee3fe07fc0ff

def z1069 : W := mkw 0xfdeb677f60000000 0x0fef5b3bfb000000 0x0dce3ffff000000d 0xe06e71ffff800000

def z1070 : W := mkw 0xfdfff77f62048000 0x6fefffbbfb102400 0x0dfffffff000001f 0xe06fffffff800000

def z1071 : W := mkw 0x3bffb8000efec640 0xf1dffdc00077f632 0xcbfff8000fffe71f 0x1e5fffc0007fff38

def z1072 : W := mkw 0x333598000efec000 0x7199acc00077f600 0xca3ff8000fffe01f 0x1e51ffc0007fff00

def z1073 : W := mkw 0xc40047ffd1013fe7 0x8620023ffe8809ff 0x340007fff0001fe0 0xe1a0003fff8000ff

def z1074 : W := mkw 0x57bc06ec6df016c0 0x9abde037636f80b6 0x3ffc07fc7ff81ff8 0xd9ffe03fe3ffc0ff

def z1075 : W := mkw 0xf56345d38b85bd03 0x0fab1a2e9c5c2de8 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z1076 : W := mkw 0x77bc96ec2df016c0 0x9bbde4b7616f80b6 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z1077 : W := mkw 0x0dea274a40000000 0x006f513a52000000 0x0dfe3ffff000001d 0xe06ff1ffff800000

def z1078 : W := mkw 0x020008809fff7fed 0xb010004404fffbff 0xf20000000fffffe0 0x1f900000007fffff

def z1079 : W := mkw 0x08426913f20f292d 0x204213489f907949 0x80023803f0070005 0x240011c01f803800

def z1080 : W := mkw 0xfdfff77f68808000 0x0fefffbbfb440400 0x4dfffffff0c0e01f 0xe26fffffff860700

def z1081 : W := mkw 0x08deb32e60000000 0x0046f59973000000 0x0dce3f8ff000000d 0xe06e71fc7f800000

def z1082 : W := mkw 0x7aca2b8ad72f18a5 0x2bd6515c56b978c5 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z1083 : W := mkw 0x024308000efec000 0x701218400077f600 0xc203c0000fffe006 0x1e101e00007fff00

def z1084 : W := mkw 0x07a806c80df016c0 0x903d4036406f80b6 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z1085 : W := mkw 0x852144d18981bd02 0x04290a268c4c0de8 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z1086 : W := mkw 0x840045d3b1013d2b 0x0420022e9d8809e9 0x240007f3f0001f00 0xa120003f9f8000f8

def z1087 : W := mkw 0xa843f11360000000 0x0d421f889b000000 0x0dc3ff83f0000007 0xa06e1ffc1f800000

def z1088 : W := mkw 0xfdfff77f60504000 0x5fefffbbfb028200 0x0dfffffff000001f 0xe06fffffff800000

def z1089 : W := mkw 0x0120000008800000 0x0009000000440000 0xcbf3c0000fc7e016 0x1e5f9e00007e3f00

def z1090 : W := mkw 0x017700000ad48000 0x000bb8000056a400 0xcbffc0000fffe01e 0x1e5ffe00007fff00

def z1091 : W := mkw 0x0acab800062e4000 0x205655c000317200 0xcbcff8000f3fe00f 0x1e5e7fc00079ff00

def z1092 : W := mkw 0x7a9cba2c547a42e4 0xf3d4e5d162a3d217 0x100c380c703800e9 0x408061c06381c007

def z1093 : W := mkw 0x7a9cba2c747a4268 0x7bd4e5d163a3d213 0x100c380c703800e9 0x408061c06381c007

def z1094 : W := mkw 0x016341938b85b901 0x000b1a0c9c5c2dc8 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z1095 : W := mkw 0x117700000ad48000 0x108bb8000056a400 0xcbf3c0000fc7e016 0x1e5f9e00007e3f00

def z1096 : W := mkw 0x0aca230a44200000 0x0056511852210000 0x0fce3f8fff38000d 0xf87e71fc7ff9c000

def z1097 : W := mkw 0xccdef77f60000000 0x0e66f7bbfb000000 0x0dfffffff000001f 0xe06fffffff800000

def z1098 : W := mkw 0x3bffbb0a4efec000 0x71dffdd85277f600 0xcbffff800fffe01f 0x1e5ffffc007fff00

def z1099 : W := mkw 0x3bff20000ef48000 0x71dff9000077a400 0xcbffc0000fffe01e 0x1e5ffe00007fff00

def z1100 : W := mkw 0xfc9cf7ffe1013d03 0x0fe4e7bfff0809e8 0x240c3ffff0001f09 0xe12061ffff8000f8

def z1101 : W := mkw 0x840045d381013d03 0x0420022e9c0809e8 0x0000078380000000 0x2000003c1c000000

def z1102 : W := mkw 0x056344d18b85bd00 0x002b1a268c5c2de8 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z1103 : W := mkw 0x87214cd19fafbda7 0x24390a668cfd7ded 0xf231c0700ffffff2 0x1f918e03807fffff

def z1104 : W := mkw 0xf535d47528d0a742 0x9fa9aea3a946853a 0x4031c07000c0e712 0x02018e0380060738

def z1105 : W := mkw 0x020008809faf98a5 0x7010004404fd7cc5 0xb20000000f3f18e0 0x1d9000000079f8c7

def z1106 : W := mkw 0xfdfff77f68d0e502 0x5fefffbbfb468728 0x4dfffffff0c0e71f 0xe26fffffff860738

def z1107 : W := mkw 0xbdfff57720000000 0x05efffabb9000000 0x0dfffffff000001f 0xe06fffffff800000

def z1108 : W := mkw 0xfdfff77f60000000 0x0fefffbbfb000000 0x2ffffffff0c01f1f 0xf17fffffff8600f8

def z1109 : W := mkw 0x020008809dfb1ee0 0x9010004404efd8f7 0xb20000000fff1fe0 0x1d900000007ff8ff

def z1110 : W := mkw 0x7feb27ca4fa49485 0xf3ff593e527d24a4 0x01c007800f000000 0x080e003c00780000

def z1111 : W := mkw 0x0aca2b0a562e00a4 0x2056515852b17005 0x9fce3f8fff3f00ed 0xfcfe71fc7ff9f807

def z1112 : W := mkw 0x016308000a8e8000 0x000b184000547400 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z1113 : W := mkw 0x020008809fffdee5 0xf010004404fffef7 0xf20000000fffffe0 0x1f900000007fffff

def z1114 : W := mkw 0x021498000efec000 0x7010a4c00077f600 0xc231c0000fffe012 0x1e118e00007fff00

def z1115 : W := mkw 0x7fffbc400efec400 0xf3fffde20077f620 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z1116 : W := mkw 0xfdfff77f68d00640 0x9fefffbbfb468032 0x3ffffffff0f81fff 0xf1ffffffff87c0ff

def z1117 : W := mkw 0x0aca2b8ad52b18a0 0x0056515c56a958c5 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z1118 : W := mkw 0x3bffb0000ef4c000 0x71dffd800077a600 0xcbf3c0000fc7e016 0x1e5f9e00007e3f00

def z1119 : W := mkw 0x856345538a85a900 0x042b1a2a9c542d48 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z1120 : W := mkw 0xfdfff77f60506348 0x0fefffbbfb02831a 0x7ffffffff0f8ffff 0xf3ffffffff87c7ff

def z1121 : W := mkw 0x021498000cfa4000 0x1010a4c00067d200 0xca3ff8000fffe01f 0x1e51ffc0007fff00

def z1122 : W := mkw 0x856345d38b85bd03 0x042b1a2e9c5c2de8 0xffffc7ff8ffffffe 0xfffffe3ffc7fffff

def z1123 : W := mkw 0x3bffb8001efec020 0x71dffdc000f7f601 0xdbfff80c7fffe0ff 0x5edfffc063ffff07

def z1124 : W := mkw 0x39ffb8000adec000 0x01cffdc00056f600 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z1125 : W := mkw 0x856345d38b85bd03 0x042b1a2e9c5c2de8 0xefffffffffc7ff1f 0xff7ffffffffe3ff8

def z1126 : W := mkw 0x016300000a848000 0x000b180000542400 0xc1c3c0000f07e006 0x0e0e1e0000783f00

def z1127 : W := mkw 0x096328000a8e8000 0x204b194000547400 0xcbf3f8000fc7e017 0x1e5f9fc0007e3f00

def z1128 : W := mkw 0x529c0aac977f1ae5 0xb294e05564bbf8d7 0xb20c000c0f3f18e8 0x5d9060006079f8c7

def z1129 : W := mkw 0x7fbc26ec0df016c0 0xf3fde137606f80b6 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z1130 : W := mkw 0x1bfeb8000efe4000 0x30dff5c00077f200 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z1131 : W := mkw 0x02000880977f5aed 0x2010004404bbfad7 0xb20000000f3f18e0 0x1d9000000079f8c7

def z1132 : W := mkw 0x8deb274a40000000 0x046f593a52000000 0x0dce3f8ff000000d 0xe06e71fc7f800000

def z1133 : W := mkw 0x333598809fffd8a5 0x7199acc404fffec5 0xf231c0000ffff8f2 0x1f918e00007fffc7

def z1134 : W := mkw 0x5014d835b05b6b68 0x9280a6c1ad82db5b 0xfe3ff87ff0ffffff 0xf7f1ffc3ff87ffff

def z1135 : W := mkw 0x0aca230a46240000 0x2056511852312000 0x0dce3f8fff00000d 0xe86e71fc7ff80000

def z1136 : W := mkw 0x3bffb8005efec024 0x71dffdc002f7f601 0xcbfff8007fffe01f 0x1e5fffc003ffff00

def z1137 : W := mkw 0x453406ec09d016c0 0x8229a037604e80b6 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z1138 : W := mkw 0x068806c805201480 0x00344036402900a4 0x3fcc07fc0f381fe8 0xd9fe603fe079c0ff

def z1139 : W := mkw 0xfdfff77f60000000 0x0fefffbbfb000000 0x01f3fff3f0000017 0x200f9fff9f800000

def z1140 : W := mkw 0x3a9cba2c747a42ec 0x71d4e5d163a3d217 0x100c380c703800e9 0x408061c06381c007

def z1141 : W := mkw 0x020008809fffffef 0x2010004404ffffff 0xf20000000fffffe0 0x1f900000007fffff

def z1142 : W := mkw 0x7dbcf67d60000000 0x0bede7b3eb000000 0x0dfffffff000001f 0xe06fffffff800000

def z1143 : W := mkw 0x3bffba080efec080 0x71dffdd04077f604 0xdbfff80c0fffe0ff 0x5edfffc0607fff07

def z1144 : W := mkw 0xfdfff77f6000a102 0x0fefffbbfb000508 0x4dfffffff000e01f 0xe26fffffff800700

def z1145 : W := mkw 0x57a806c80df016c0 0x92bd4036406f80b6 0x3ff007f00ff81ff0 0x99ff803f807fc0ff

def z1146 : W := mkw 0x016300000a848000 0x000b180000542400 0xeff3c0700fc7ff16 0x9f7f9e03807e3ff8

def z1147 : W := mkw 0x7bffba080efec080 0xf3dffdd04077f604 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z1148 : W := mkw 0x789cb32e60000000 0x0bc4e59973000000 0x040c3f8ff0000009 0xe02061fc7f800000

def z1149 : W := mkw 0x0beb28000efec000 0x705f59400077f600 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z1150 : W := mkw 0x8414ddf7b15b7f6b 0x0420a6efbd8adbfb 0x340c3ffff0381fe9 0xe1a061ffff81c0ff

def z1151 : W := mkw 0x57bc06ec057012c0 0x02bde037602b8096 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z1152 : W := mkw 0xfdffb76e60000000 0x0feffdbb73000000 0x0dce3f8ff000000d 0xe06e71fc7f800000

def z1153 : W := mkw 0x056245d38b853d01 0x002b122e9c5c29e8 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z1154 : W := mkw 0x3bffba084efec084 0x71dffdd04277f604 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z1155 : W := mkw 0xf535d47528d0e348 0x5fa9aea3a946871a 0x4031c07000c0e712 0x02018e0380060738

def z1156 : W := mkw 0xf535d47528d0c640 0xdfa9aea3a9468632 0x4031c07000c0e712 0x02018e0380060738

def z1157 : W := mkw 0x000000000a848000 0x0000000000542400 0xca33c0000fc7e016 0x1e519e00007e3f00

def z1158 : W := mkw 0x0aca238ad52118a5 0x0056511c56a908c5 0x3fce3f8fff3818ed 0xf9fe71fc7ff9c0c7

def z1159 : W := mkw 0xfdfff77f68d0e74a 0x0fefffbbfb46873a 0x4dfffffff0c0e71f 0xe26fffffff860738

def z1160 : W := mkw 0x840045d3d1013d27 0x0420022e9e8809e9 0x240007f3f0001f00 0xa120003f9f8000f8

def z1161 : W := mkw 0x88426913d20f2927 0x244213489e907949 0x80023803f0070005 0x240011c01f803800

def z1162 : W := mkw 0xfdfff77f68d0e348 0x5fefffbbfb46871a 0x4dfffffff0c0e71f 0xe26fffffff860738

def z1163 : W := mkw 0x3beb28000efec000 0x71df59400077f600 0xcbf3c0000fffe016 0x1e5f9e00007fff00

def z1164 : W := mkw 0x3bbdb8000efec000 0x71ddedc00077f600 0xc23df8000fffe01b 0x1e11efc0007fff00

def z1165 : W := mkw 0xc40047fff1013fe8 0x8e20023fff8809ff 0x340007fff0001fe0 0xe1a0003fff8000ff

def z1166 : W := mkw 0xc40047fff1013f6b 0x0e20023fff8809fb 0x340007fff0001fe0 0xe1a0003fff8000ff

def z1167 : W := mkw 0x8e886fdbd52b3da7 0x2474437edea959ed 0x340c3ffff0381fe9 0xe1a061ffff81c0ff

def z1168 : W := mkw 0x3adeb800067e4000 0x71d6f5c00033f200 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z1169 : W := mkw 0x08ca633f60000000 0x00465319fb000000 0x0dce3ffff000000d 0xe06e71ffff800000

def z1170 : W := mkw 0x8535dcf5bbdfff6b 0x0429aee7addefffb 0xf231c0700ffffff2 0x1f918e03807fffff

def z1171 : W := mkw 0x0aca2b8ad72f79ad 0x2056515c56b97bcd 0xffce3f8fff3ff8ed 0xfffe71fc7ff9ffc7

def z1172 : W := mkw 0xfdfff77f6000c000 0x4fefffbbfb000600 0x4dfffffff000e01f 0xe26fffffff800700

def z1173 : W := mkw 0x13bc00000cf00000 0x109de00000678000 0xcbffc0000fffe01e 0x1e5ffe00007fff00

def z1174 : W := mkw 0x02000880977f58a5 0x2010004404bbfac5 0xf20000000ffff8e0 0x1f900000007fffc7

def z1175 : W := mkw 0x337798000efec000 0x719bbcc00077f600 0xcbf3c0000fffe016 0x1e5f9e00007fff00

def z1176 : W := mkw 0x3bffb0000ef48000 0x11dffd800077a400 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z1177 : W := mkw 0x5ade232e447002c0 0x92d6f11972238016 0x1dce3f8ff03800ed 0xe0ee71fc7f81c007

def z1178 : W := mkw 0xfdfff77f68800400 0x0fefffbbfb440020 0x0dfffffff0c0071f 0xe06fffffff860038

def z1179 : W := mkw 0x8d6365d3cb85bd07 0x246b1b2e9e5c2de8 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z1180 : W := mkw 0x03eb00000ea48000 0x001f580000752400 0xcbffc0000fffe01e 0x1e5ffe00007fff00

def z1181 : W := mkw 0x0aca238ac7251881 0x0056511c563928c4 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z1182 : W := mkw 0x0aca2880972f18a5 0x2056514404b978c5 0xb3c000000f3f18e0 0x1d9e00000079f8c7

def z1183 : W := mkw 0x02420880972f18a5 0x2012104404b978c5 0xbbc200000f3f18e4 0x1dde10000079f8c7

def z1184 : W := mkw 0xfdfff77f6a84a502 0x0fefffbbfb542528 0xcfffffffffc7e71f 0xfe7ffffffffe3f38

def z1185 : W := mkw 0xddfe677f60000000 0x0eeff33bfb000000 0x0dfe3ffff000001d 0xe06ff1ffff800000

def z1186 : W := mkw 0x852045d389813d03 0x0429022e9c4c09e8 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z1187 : W := mkw 0x02000880972f18a5 0x2010004404b978c5 0x800000000f070000 0x0c00000000783800

def z1188 : W := mkw 0xad77f57760000000 0x0d6bbfabbb000000 0x0dfffffff000001f 0xe06fffffff800000

def z1189 : W := mkw 0x3bffb8243efec268 0x71dffdc121f7f613 0xfffff87c7fffffff 0xdfffffc3e3ffffff

def z1190 : W := mkw 0x573404e40df016c0 0x92b9a027206f80b6 0x3ff007f00ff81ff0 0x99ff803f807fc0ff

def z1191 : W := mkw 0x02880a88972f18a5 0x2014405444b978c5 0xb20c000c0f3f18e8 0x5d9060006079f8c7

def z1192 : W := mkw 0x0aca2b8a552a10a4 0x2056515c52a95085 0x3fce3f8fff3818ed 0xf9fe71fc7ff9c0c7

def z1193 : W := mkw 0x017700240ad48240 0x000bb8012056a412 0xffffc07c0ffffffe 0xdffffe03e07fffff

def z1194 : W := mkw 0x3bffb8000efec000 0x71dffdc00077f600 0xfffff80c0ffff8ff 0xdfffffc0607fffc7

def z1195 : W := mkw 0xfdfff77f60504248 0x0fefffbbfb028212 0x0dfffffff000001f 0xe06fffffff800000

def z1196 : W := mkw 0x856345d3bb85bd2b 0x042b1a2e9ddc2de9 0xeff3c7f3ffc7ff16 0xbf7f9e3f9ffe3ff8

def z1197 : W := mkw 0x2963b8000a8ec000 0x614b1dc000547600 0xc1c3f8000f07e007 0x0e0e1fc000783f00

def z1198 : W := mkw 0x0aca2b8ad72fd8a5 0x6056515c56b97ec5 0xffce3f8fff3ff8ed 0xfffe71fc7ff9ffc7

def z1199 : W := mkw 0xfdfff77f60002348 0x0fefffbbfb00011a 0x0dfffffff000071f 0xe06fffffff800038

def z1200 : W := mkw 0x08ca230a42040005 0x2046511852102000 0x0dce3f8ff000000d 0xe06e71fc7f800000

def z1201 : W := mkw 0x0aca2b8ad72f18a5 0x2056515c56b978c5 0x35cc3f8fff3818e9 0xe9ae61fc7ff9c0c7

def z1202 : W := mkw 0xfdfff77f60000240 0x0fefffbbfb000012 0x3dfffffff0001fff 0xe1efffffff8000ff

def z1203 : W := mkw 0x0534d47520000000 0x0029a6a3a9000000 0x0dfffffff000001f 0xe06fffffff800000

def z1204 : W := mkw 0x840045d391013da7 0x0420022e9c8809ed 0x340007f380001fe0 0xa1a0003f9c0000ff

def z1205 : W := mkw 0x009cd23d20000000 0x0004e691e9000000 0x0dfffffff000001f 0xe06fffffff800000

def z1206 : W := mkw 0x0842230a40000000 0x0042111852000000 0x04023f8ff0000005 0xe02011fc7f800000

def z1207 : W := mkw 0x13bc08809fff18a5 0x309de04404fff8c5 0xbbfc00000fff18f8 0x1ddfe000007ff8c7

def z1208 : W := mkw 0x2963b0000a848000 0x014b1d8000542400 0xcbf3f8000fc7e017 0x1e5f9fc0007e3f00

def z1209 : W := mkw 0x7fffbc640efec000 0x73fffde32077f600 0xcbfff8700fffe01f 0x1e5fffc3807fff00

def z1210 : W := mkw 0x7fffbf6e4efec000 0x73fffdfb7277f600 0xcfffffffffffe01f 0xfe7fffffffffff00

def z1211 : W := mkw 0xf535d47528d06748 0x9fa9aea3a946833a 0x4031c07000c0e712 0x02018e0380060738

def z1212 : W := mkw 0xd5bcd77f60000000 0x0eade6bbfb000000 0x0dfffffff000001f 0xe06fffffff800000

def z1213 : W := mkw 0x02880b8ad52b18a5 0x0014405c56a958c5 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z1214 : W := mkw 0x5dea274a40000000 0x02ef513a52000000 0x0dce3f8ff000000d 0xe06e71fc7f800000

def z1215 : W := mkw 0x856305c20b849403 0x042b182e105c24a0 0xeff3c7f00fc7ff16 0x9f7f9e3f807e3ff8

def z1216 : W := mkw 0xffffbf4a4efec000 0x7ffffdfa5277f600 0xcfffff8fffffe01f 0xfe7ffffc7fffff00

def z1217 : W := mkw 0x0000439bd10139a5 0x0000021cde8809cd 0x340007fff0001fe0 0xe1a0003fff8000ff

def z1218 : W := mkw 0xfffff77f6cf00640 0x9fffffbbfb678032 0x0ffffffffff8071f 0xf87fffffffffc038

def z1219 : W := mkw 0x79ffb32e60000000 0x0bcffd9973000000 0x0dffff8ff000001f 0xe06ffffc7f800000

def z1220 : W := mkw 0xfffff77f6ef48000 0x1fffffbbfb77a400 0xcfffffffffffe01f 0xfe7fffffffffff00

def z1221 : W := mkw 0x8414d57720000000 0x0420a6abb9000000 0x0c3ffffff000001f 0xe061ffffff800000

def z1222 : W := mkw 0x856304400a848402 0x042b182200542420 0xcbf3c0000fc7e016 0x1e5f9e00007e3f00

def z1223 : W := mkw 0x316300000a848000 0x518b180000542400 0xcbf3c0000fc7e016 0x1e5f9e00007e3f00

def z1224 : W := mkw 0x216390000a84c000 0x410b1c8000542600 0xcbf3c0000fc7e016 0x1e5f9e00007e3f00

def z1225 : W := mkw 0xfdebf75b60000000 0x0fef5fbadb000000 0x0df3fff3f0000017 0xa06f9fff9f800000

def z1226 : W := mkw 0x000008809b8fbd27 0x2000004404dc7de9 0xe20000000fc7ff00 0x1f100000007e3ff8

def z1227 : W := mkw 0x0134980008da4000 0x0009a4c00046d200 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z1228 : W := mkw 0x0000d811b00b6928 0x000006c08d805b49 0xfe3ff87ff0ffffff 0xf7f1ffc3ff87ffff

def z1229 : W := mkw 0x7bffba2c0efec000 0x73dffdd16077f600 0xcbfff80c0fffe01f 0x5e5fffc0607fff00

def z1230 : W := mkw 0x0aca2b8a472e1080 0x2056515c52397084 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z1231 : W := mkw 0x3a9cb8000efec000 0x71d4e5c00077f600 0xca3ff8000fffe01f 0x1e51ffc0007fff00

def z1232 : W := mkw 0xccca274a40000000 0x0e66513a52000000 0x0dce3f8ff000000d 0xe06e71fc7f800000

def z1233 : W := mkw 0x00000880910b18a5 0x00000044048858c5 0xb2000000003f18e0 0x159000000001f8c7

def z1234 : W := mkw 0xfdebf77f60000000 0x0fef5fbbfb000000 0x05c3fffff0000007 0xe02e1fffff800000

def z1235 : W := mkw 0xec43f75b60000000 0x0f621fbadb000000 0x0003ff83f0000007 0x20001ffc1f800000

def z1236 : W := mkw 0x33bd98000cfac000 0x519decc00067d600 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z1237 : W := mkw 0xffeb27ca4fa49483 0x9fff593e527d24a4 0x01c007800f000000 0x080e003c00780000

def z1238 : W := mkw 0xa843f913f20fe92b 0x0d421fc89f907f49 0xc003f803f007e007 0x26001fc01f803f00

def z1239 : W := mkw 0x02880880972f18a5 0x2014404404b978c5 0xbbcc00000f3f18e8 0x1dde60000079f8c7

def z1240 : W := mkw 0xfdfff77f60504000 0x0fefffbbfb028200 0x4dfffffff0c0e01f 0xe26fffffff860700

def z1241 : W := mkw 0x19fe230a40000000 0x00cff11852000000 0x0dfe3f8ff000001d 0xe06ff1fc7f800000

def z1242 : W := mkw 0xfdfff77f60002100 0x0fefffbbfb000108 0x4dfffffff0c0e71f 0xe26fffffff860738

def z1243 : W := mkw 0x3bffb8000efec000 0x71dffdc00077f600 0xc1cff8000f3fe00f 0x0e0e7fc00079ff00

def z1244 : W := mkw 0x0adeba2c767e42ec 0x2056f5d163b3f217 0xdbfff80c7fffe0ff 0x5edfffc063ffff07

def z1245 : W := mkw 0x39eb230a40000000 0x01cf591852000000 0x0dce3f8ff000000d 0xe06e71fc7f800000

def z1246 : W := mkw 0x7dfeb76e60000000 0x0beff5bb73000000 0x0dfe3ffff000001d 0xe06ff1ffff800000

def z1247 : W := mkw 0x3bffb8240efec000 0x71dffdc12077f600 0xcffff87c0fffe01f 0xde7fffc3e07fff00

def z1248 : W := mkw 0x11ff00000a848000 0x008ff80000542400 0xcbffc0000fc7e01e 0x1e5ffe00007e3f00

def z1249 : W := mkw 0x056304c08b85bd03 0x002b1826045c2de8 0xeff3c7f00fc7ff16 0x9f7f9e3f807e3ff8

def z1250 : W := mkw 0x02ca0b8a972f18a1 0x0016505c54b978c5 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z1251 : W := mkw 0x0014d835b00b2920 0x0000a6c1ad805949 0xfe3ff87ff0ffffff 0xf7f1ffc3ff87ffff

def z1252 : W := mkw 0x0842210240000000 0x0042110812000000 0x0dc23f83f0000005 0xa06e11fc1f800000

def z1253 : W := mkw 0x80434913920fa927 0x24021a489c907d49 0xc003c0038007e006 0x26001e001c003f00

def z1254 : W := mkw 0x052044d18b85bd03 0x002902268c5c2de8 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z1255 : W := mkw 0x840045f7a1013d03 0x0420022fbd0809e8 0x240007fff0001f00 0xe120003fff8000f8

def z1256 : W := mkw 0x852045d381013d03 0x0429022e9c0809e8 0x2df007f380001f10 0xa16f803f9c0000f8

def z1257 : W := mkw 0xfdeb274a4a848000 0x0fef593a52542400 0xcbf3c7800fc7e016 0x1e5f9e3c007e3f00

def z1258 : W := mkw 0xc40047fff1013da7 0x0e20023fff8809ed 0x340007fff0001fe0 0xe1a0003fff8000ff

def z1259 : W := mkw 0x852145d38981bd03 0x04290a2e9c4c0de8 0x240007f380001f00 0xa120003f9c0000f8

def z1260 : W := mkw 0xad6365d38b85bd03 0x656b1b2e9c5c2de8 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z1261 : W := mkw 0x0aca238a47241085 0x2056511c52392084 0x3fce3f8fff3818ed 0xf9fe71fc7ff9c0c7

def z1262 : W := mkw 0xfdeb274a40000000 0x0fef593a52000000 0x01c23f83f0000005 0x200e11fc1f800000

def z1263 : W := mkw 0x3977b8000adec000 0x71cbbdc00056f600 0xcbf3f8000fc7e017 0x1e5f9fc0007e3f00

def z1264 : W := mkw 0x8000419381013d03 0x0400020c9c0809e8 0x2000000380001f00 0x210000001c0000f8

def z1265 : W := mkw 0x57bc066c0cf00240 0x12bde03360678012 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z1266 : W := mkw 0x5a9cba2c747a42ec 0xb2d4e5d163a3d217 0x100c380c703800e9 0x408061c06381c007

def z1267 : W := mkw 0x021408a4977f1ae5 0x2010a04524bbf8d7 0xbe3c007c0fff1ff8 0xddf1e003e07ff8ff

def z1268 : W := mkw 0x0056d13720000000 0x0002b689b9000000 0x0dfffffff000001f 0xe06fffffff800000

def z1269 : W := mkw 0x840047db81013d83 0x0420023edc0809ec 0x340007ff80001fe0 0xe1a0003ffc0000ff

def z1270 : W := mkw 0x33ff90000ef4c000 0x519ffc800077a600 0xcbffc0000fffe01e 0x1e5ffe00007fff00

def z1271 : W := mkw 0xa843f913d20fe927 0x65421fc89e907f49 0xc003f803f007e007 0x26001fc01f803f00

def z1272 : W := mkw 0xfdffb74a40000000 0x0feffdba52000000 0x0dffff8ff000001f 0xe06ffffc7f800000

def z1273 : W := mkw 0x0beb20000ea48000 0x205f590000752400 0xcbf3c0000fc7e016 0x1e5f9e00007e3f00

def z1274 : W := mkw 0x5aca2b8ad72f18a5 0xb2d6515c56b978c5 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z1275 : W := mkw 0x44149eec015a56c0 0x8220a4f7600ad2b6 0xfe3ffffc00ffffff 0xd7f1ffffe007ffff

def z1276 : W := mkw 0x7dffb76e40000000 0x03effdbb72000000 0x0dfffffff000001f 0xe06fffffff800000

def z1277 : W := mkw 0x7fbcb6ec0df016c0 0x93fde5b7606f80b6 0x3ffc3ffc0ff81ff9 0xd9ffe1ffe07fc0ff

def z1278 : W := mkw 0x0014d035a0512b40 0x0000a681ad02895a 0xfe3ff87ff0ffffff 0xf7f1ffc3ff87ffff

def z1279 : W := mkw 0x17bc04c00df016c0 0x90bde026006f80b6 0x3ffc07f00ff81ff8 0x99ffe03f807fc0ff

def z1280 : W := mkw 0xfdeb675b40000000 0x0fef5b3ada000000 0x0dfffffff000001f 0xe06fffffff800000

def z1281 : W := mkw 0x3adfb800067ec000 0x71d6fdc00033f600 0xcbcff8000f3fe00f 0x1e5e7fc00079ff00

def z1282 : W := mkw 0x08de232e40000000 0x0046f11972000000 0x0dfe3ffff000001d 0xe06ff1ffff800000

def z1283 : W := mkw 0xfffff77f64200080 0x9fffffbbfb210004 0x0dfffffff000001f 0xe06fffffff800000

def z1284 : W := mkw 0x017790000ad4c000 0x000bbc800056a600 0xcbf3c0000fc7e016 0x1e5f9e00007e3f00

def z1285 : W := mkw 0x3bffb8003efec028 0x71dffdc001f7f601 0xcbfff8007fffe01f 0x1e5fffc003ffff00

def z1286 : W := mkw 0x57340ce49fff1ee5 0xb2b9a06724fff8f7 0xb23000700fff1ff0 0x1d918003807ff8ff

def z1287 : W := mkw 0x3bffb8000efec000 0x71dffdc00077f600 0xc3f1c0000fffe012 0x1e1f8e00007fff00

def z1288 : W := mkw 0x55bcd67d28d06748 0x92ade6b3e946833a 0x4dfffffff0c0e71f 0xe26fffffff860738

def z1289 : W := mkw 0xfffff77f6ca00000 0x1fffffbbfb650000 0x0dffffffff00001f 0xe86ffffffff80000

def z1290 : W := mkw 0x468806ec0df016c0 0x92344037606f80b6 0x3fcc07fc0ff81fe8 0xd9fe603fe07fc0ff

def z1291 : W := mkw 0xddff677f40000000 0x06effb3bfa000000 0x0dfffffff000001f 0xe06fffffff800000

def z1292 : W := mkw 0x017798243adec268 0x000bbcc121d6f613 0xdbfff80c7fffe0ff 0x5edfffc063ffff07

def z1293 : W := mkw 0x02000880972f79ad 0x2010004404b97bcd 0xf20000000f3ff8e0 0x1f9000000079ffc7

def z1294 : W := mkw 0x020008809fffffe8 0xf010004404ffffff 0xf20000000fffffe0 0x1f900000007fffff

def z1295 : W := mkw 0x3bffb8240efec240 0x71dffdc12077f612 0xdbfff80c0fffe0ff 0x5edfffc0607fff07

def z1296 : W := mkw 0x00004811905b6b68 0x000002408c82db5b 0xfe3ff87ff0ffffff 0xf7f1ffc3ff87ffff

def z1297 : W := mkw 0x020008000efec000 0x701000400077f600 0xca33c0000fffe016 0x1e519e00007fff00

def z1298 : W := mkw 0x840047dbc1013d87 0x0420023ede0809ec 0x240007f380001f00 0xa120003f9c0000f8

def z1299 : W := mkw 0x5734dcf5bdfb7fe8 0x92b9a6e7adefdbff 0xf231c0700ffffff2 0x1f918e03807fffff

def z1300 : W := mkw 0xd56345d38b85bd03 0x96ab1a2e9c5c2de8 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z1301 : W := mkw 0x016398000a8ec000 0x000b1cc000547600 0xcbf3f8000fc7e017 0x1e5f9fc0007e3f00

def z1302 : W := mkw 0x02000880972f1ee5 0xa010004404b978f7 0xb20000000f3f1fe0 0x1d9000000079f8ff

def z1303 : W := mkw 0x3fffbc400efec400 0x71fffde20077f620 0xcbfff8700fffe71f 0x1e5fffc3807fff38

def z1304 : W := mkw 0x3bffb8000eae8000 0x21dffdc000757400 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z1305 : W := mkw 0x0adeb8000efec000 0x7056f5c00077f600 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z1306 : W := mkw 0x2843b800020ec000 0x61421dc000107600 0xcbc3f8000f07e007 0x1e5e1fc000783f00

def z1307 : W := mkw 0x2acbb8000efec000 0x71565dc00077f600 0xcbcff8000fffe00f 0x1e5e7fc0007fff00

def z1308 : W := mkw 0x2843b8000a8ec000 0x61421dc000547600 0xc203f8000fc7e007 0x1e101fc0007e3f00

def z1309 : W := mkw 0x3bffb800067e4000 0x21dffdc00033f200 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z1310 : W := mkw 0xa8cbf31b60000000 0x0d465f98db000000 0x01c3ff83f0000007 0x200e1ffc1f800000

def z1311 : W := mkw 0xdfeb27ca4fa49487 0xb6ff593e527d24a4 0x01c007800f000000 0x080e003c00780000

def z1312 : W := mkw 0x79ffb22c6a848000 0x0bcffd9163542400 0xcbfff80c7fc7e01f 0x5e5fffc063fe3f00

def z1313 : W := mkw 0x3bebb8000efec000 0x71df5dc00077f600 0xc3c3f8000fffe007 0x1e1e1fc0007fff00

def z1314 : W := mkw 0x02000880952b18a5 0x2010004404a958c5 0x30000000003818e0 0x018000000001c0c7

def z1315 : W := mkw 0x57bc96ec2df056c8 0x92bde4b7616f82b6 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z1316 : W := mkw 0x5dfef77f60000000 0x02eff7bbfb000000 0x0dfffffff000001f 0xe06fffffff800000

def z1317 : W := mkw 0x02000880977f1ae5 0xb010004404bbf8d7 0xb20000000f3f18e0 0x1d9000000079f8c7

def z1318 : W := mkw 0xc40047fff1013bed 0x0e20023fff8809df 0x340007fff0001fe0 0xe1a0003fff8000ff

def z1319 : W := mkw 0xb535d47528d0e74a 0x55a9aea3a946873a 0x4031c07000c0e712 0x02018e0380060738

def z1320 : W := mkw 0x856345d39b85bd23 0x042b1a2e9cdc2de9 0xfff3c7ffffc7fff6 0xffff9e3ffffe3fff

def z1321 : W := mkw 0xc40047ffb1013feb 0x8620023ffd8809ff 0x340007fff0001fe0 0xe1a0003fff8000ff

def z1322 : W := mkw 0x2977b8000adec000 0x614bbdc00056f600 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z1323 : W := mkw 0x001400a401501240 0x0000a005200a8092 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z1324 : W := mkw 0x02000880972fd8a5 0x6010004404b97ec5 0xf20000000f3ff8e0 0x1f9000000079ffc7

def z1325 : W := mkw 0x55bc06ec09d01640 0x02ade037604e80b2 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z1326 : W := mkw 0x00144835905b2b60 0x0000a241ac82d95b 0xfe3ff87ff0ffffff 0xf7f1ffc3ff87ffff

def z1327 : W := mkw 0x00149824905b4a60 0x0000a4c12482da53 0xfe3ff87ff0ffffff 0xf7f1ffc3ff87ffff

def z1328 : W := mkw 0x7535d47528d0e748 0xd3a9aea3a946873a 0x4031c07000c0e712 0x02018e0380060738

def z1329 : W := mkw 0x3beb28809faf98a5 0x71df594404fd7cc5 0xb3c000000f3f18e0 0x1d9e00000079f8c7

def z1330 : W := mkw 0x3bbcb8000cfa4000 0x71dde5c00067d200 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z1331 : W := mkw 0x020008809fffbfe7 0xb010004404fffdff 0xf20000000fffffe0 0x1f900000007fffff

def z1332 : W := mkw 0x08ca230a40000000 0x0046511852000000 0x3fce3f8ff03818ed 0xf1fe71fc7f81c0c7

def z1333 : W := mkw 0x000041b7b1013b69 0x0000020dbd8809db 0x340007fff0001fe0 0xe1a0003fff8000ff

def z1334 : W := mkw 0x57bc96ec2df016c0 0x92bde4b7616f80b6 0x3ffc3ffc7ff81ff9 0xd9ffe1ffe3ffc0ff

def z1335 : W := mkw 0xcdeb677f60000000 0x0e6f5b3bfb000000 0x0dfffffff000001f 0xe06fffffff800000

def z1336 : W := mkw 0xbfffbd420efec000 0x75fffdea1077f600 0xcbffff800fffe01f 0x1e5ffffc007fff00

def z1337 : W := mkw 0x020008809fffff6b 0x7010004404fffffb 0xf20000000fffffe0 0x1f900000007fffff

def z1338 : W := mkw 0xc40045f781013f43 0x8620022fbc0809fa 0x240007f380001f00 0xa120003f9c0000f8

def z1339 : W := mkw 0xfdfff77f60500240 0x9fefffbbfb028012 0x0dfffffff000001f 0xe06fffffff800000

def z1340 : W := mkw 0x000040b5b1013fe8 0x80000205ad8809ff 0x3400007ff0001fe0 0xe1a00003ff8000ff

def z1341 : W := mkw 0x7a9cba2c347a42e8 0xf3d4e5d161a3d217 0x100c380c703800e9 0x408061c06381c007

def z1342 : W := mkw 0xfffff77f64700000 0x1fffffbbfb238000 0x0dfffffff038001f 0xe06fffffff81c000

def z1343 : W := mkw 0x2a43b8000eaec000 0x71521dc000757600 0xc003f8000f07e007 0x0e001fc000783f00

def z1344 : W := mkw 0x840045d391013f6b 0x0420022e9c8809fb 0x340007f380001fe0 0xa1a0003f9c0000ff

def z1345 : W := mkw 0x856345d3eb85bd03 0x0c2b1a2e9f5c2de8 0xeff3c7f3ffc7ff16 0xbf7f9e3f9ffe3ff8

def z1346 : W := mkw 0xa843f913f20fe928 0x6d421fc89f907f49 0xc003f803f007e007 0x26001fc01f803f00

def z1347 : W := mkw 0x48ca232e60000000 0x0a46511973000000 0x0dce3f8ff000000d 0xe06e71fc7f800000

def z1348 : W := mkw 0x08ca2b8ad30f1821 0x0046515c569878c1 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z1349 : W := mkw 0x13eb00000ea48000 0x109f580000752400 0xcbf3c0000fc7e016 0x1e5f9e00007e3f00

def z1350 : W := mkw 0xffffbf6e6efec000 0x7ffffdfb7377f600 0xcbffff8c7fffe01f 0x5e5ffffc63ffff00

def z1351 : W := mkw 0xfdfff77f68d0a742 0x9fefffbbfb46853a 0x4dfffffff0c0e71f 0xe26fffffff860738

def z1352 : W := mkw 0x3adfb8000efec000 0x71d6fdc00077f600 0xc20ff8000fffe00f 0x1e107fc0007fff00

def z1353 : W := mkw 0x016308000a8ec000 0x600b184000547600 0xcbf3c0000fc7e016 0x1e5f9e00007e3f00

def z1354 : W := mkw 0x2843f913f20fe92d 0x61421fc89f907f49 0xc003f803f007e007 0x26001fc01f803f00

def z1355 : W := mkw 0x7bffba2c5efec2e4 0xf3dffdd162f7f617 0xdbfff80c7fffe0ff 0x5edfffc063ffff07

def z1356 : W := mkw 0x001498000adec000 0x0000a4c00056f600 0xca3ff8000fffe01f 0x1e51ffc0007fff00

def z1357 : W := mkw 0x3bebb8000eaec000 0x71df5dc000757600 0xcbcff8000f3fe00f 0x1e5e7fc00079ff00

def z1358 : W := mkw 0x0214d0b52df016c0 0x9010a685a96f80b6 0x3e3ff87ffff81fff 0xf9f1ffc3ffffc0ff

def z1359 : W := mkw 0x00000880930f18a5 0x20000044049878c5 0xb0000000000718e0 0x05800000000038c7

def z1360 : W := mkw 0x0a882a88d52b18a4 0x2054415446a958c5 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z1361 : W := mkw 0x2acbb800062ec000 0x61565dc000317600 0xc1c3f8000f07e007 0x0e0e1fc000783f00

def z1362 : W := mkw 0x88ca631b60000000 0x0c465318db000000 0x0dce3f8ff000000d 0xe06e71fc7f800000

def z1363 : W := mkw 0x02000880977f58a5 0x7010004404bbfac5 0xb20000000f3f18e0 0x1d9000000079f8c7

def z1364 : W := mkw 0xd7bd06ec0df096c2 0x96bde837606f84b6 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z1365 : W := mkw 0x529c02ac057012c0 0x9294e015602b8096 0x3ffc07fc0ff81ff8 0xd9ffe03fe07fc0ff

def z1366 : W := mkw 0x3bffb8000cfa4000 0x11dffdc00067d200 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z1367 : W := mkw 0x020008809ffffda7 0x7010004404ffffed 0xf20000000fffffe0 0x1f900000007fffff

def z1368 : W := mkw 0x056305c28b859c01 0x002b182e145c2ce0 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z1369 : W := mkw 0xc40047dbc1013d03 0x0e20023ede0809e8 0x240007f380001f00 0xa120003f9c0000f8

def z1370 : W := mkw 0x0a882a88d72f18a5 0x2054415446b978c5 0xb20000000f3f18e0 0x1d9000000079f8c7

def z1371 : W := mkw 0x0000439bf10139ad 0x0000021cdf8809cd 0x3400078ff00018e0 0xe1a0003c7f8000c7

def z1372 : W := mkw 0x08def33f60506348 0x0046f799fb02831a 0x4dfffffff0c0e71f 0xe26fffffff860738

def z1373 : W := mkw 0x020008809ffffbed 0x7010004404ffffdf 0xf20000000fffffe0 0x1f900000007fffff

def z1374 : W := mkw 0x440047fff1013fed 0x8220023fff8809ff 0x340007fff0001fe0 0xe1a0003fff8000ff

def z1375 : W := mkw 0xfdfff77f60500000 0x0fefffbbfb028000 0x0ffffffff0f8001f 0xf07fffffff87c000

def z1376 : W := mkw 0xfdfff77f68d0c640 0xdfefffbbfb468632 0x4dfffffff0c0e71f 0xe26fffffff860738

def z1377 : W := mkw 0x55bc0e6c905b6b68 0x02ade0736482db5b 0xfffc07fc00fffff8 0xd7ffe03fe007ffff

def z1378 : W := mkw 0x856345530a84a502 0x042b1a2a98542528 0xcff3c7f38fc7e716 0xbe7f9e3f9c7e3f38

def z1379 : W := mkw 0x55ff066c0a848000 0x02aff83360542400 0xcfffc7fc0fc7e01e 0xde7ffe3fe07e3f00

def z1380 : W := mkw 0xfffff77f6ef4c000 0x7fffffbbfb77a600 0x4dffffffffc0e01f 0xea6ffffffffe0700

def z1381 : W := mkw 0x3bffb8242efec248 0x71dffdc12177f612 0xcbfff8000fffe01f 0x1e5fffc0007fff00

def z1382 : W := mkw 0xec57f77f60000000 0x0f62bfbbfb000000 0x0c3ffffff000001f 0xe061ffffff800000

def z1383 : W := mkw 0x0014d835205a4240 0x0000a6c1a902d212 0xfe3ff87ff0ffffff 0xf7f1ffc3ff87ffff

def z1384 : W := mkw 0x7fffbe6c0efec2c0 0xf3fffdf36077f616 0xdffffffc0fffe0ff 0xdeffffffe07fff07

def z1385 : W := mkw 0x00420b8ad30f18a5 0x0002105c569878c5 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z1386 : W := mkw 0x7fffbe6c0efec240 0x73fffdf36077f612 0xfffffffc0fffffff 0xdfffffffe07fffff

def z1387 : W := mkw 0x7bffba2c7efec0a4 0x7bdffdd163f7f605 0xdbfff80c7fffe0ff 0x5edfffc063ffff07

def z1388 : W := mkw 0x3bffb8000efec000 0x71dffdc00077f600 0xc1f3f8000fc7e017 0x0e0f9fc0007e3f00

def z1389 : W := mkw 0x8acb2b8ad72f98a7 0x2456595c56b97cc5 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z1390 : W := mkw 0x000008809b8fbd23 0x0000004404dc7de9 0xf20000000fffffe0 0x1f900000007fffff

def z1391 : W := mkw 0x004241938b85bd03 0x0002120c9c5c2de8 0xeff3c7f38fc7ff16 0xbf7f9e3f9c7e3ff8

def z1392 : W := mkw 0xa843f913f20fa927 0x2d421fc89f907d49 0xc003f803f007e007 0x26001fc01f803f00

def z1393 : W := mkw 0x040044f5b1013f68 0x00200227ad8809fb 0x340007fff0001fe0 0xe1a0003fff8000ff

def z1394 : W := mkw 0x052004c009801400 0x00290026004c00a0 0xeff3c7f00fc7ff16 0x9f7f9e3f807e3ff8

def z1395 : W := mkw 0x0aca2a88972f18a0 0x2056515444b978c5 0xbfce3f8fff3f18ed 0xfdfe71fc7ff9f8c7

def z1396 : W := mkw 0xfdfff77f62048003 0x0fefffbbfb102400 0x0dfffffff000001f 0xe06fffffff800000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z4,z5,z6]),(1,[z1,z3,z8,z4,z5,z6]),(0,[z1,z9,z2,z3,z4,z10,z5]),(0,[z1,z2,z11,z12,z4,z5,z6])],[(0,[z13,z1,z2,z4,z14,z5,z6]),(0,[z1,z2,z4,z15,z14,z5,z6]),(0,[z1,z2,z3,z4,z5,z16,z6]),(1,[z1,z2,z17,z4,z5,z6]),(0,[z1,z2,z18,z4,z14,z5,z6]),(0,[z1,z2,z3,z4,z5,z19,z6]),(0,[z1,z20,z2,z4,z14,z5,z6]),(0,[z21,z1,z2,z3,z4,z5,z6])],[(0,[z22,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z23,z5,z6]),(0,[z1,z2,z3,z24,z4,z5,z6]),(0,[z1,z2,z3,z5,z25,z26,z6]),(0,[z1,z2,z3,z27,z4,z5,z6])],[(0,[z28,z1,z2,z3,z4,z5,z6]),(0,[z1,z9,z2,z3,z4,z29,z5]),(0,[z1,z30,z31,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z32,z6]),(0,[z33,z1,z2,z4,z14,z5,z6]),(0,[z1,z2,z34,z3,z4,z5,z6]),(0,[z1,z35,z2,z3,z36,z5,z6]),(0,[z1,z37,z2,z3,z4,z5,z6]),(0,[z1,z38,z2,z3,z4,z5,z6]),(0,[z39,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z11,z3,z4,z5,z6])],[(0,[z40,z1,z41,z3,z4,z5,z6]),(0,[z1,z42,z2,z3,z4,z15,z5]),(0,[z1,z2,z3,z4,z5,z43,z6]),(0,[z1,z2,z3,z4,z5,z6,z44]),(1,[z1,z9,z30,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z45,z6]),(0,[z1,z46,z2,z3,z4,z5,z6])],[(0,[z47,z1,z2,z48,z4,z5,z6]),(0,[z1,z2,z3,z49,z4,z15,z5]),(0,[z1,z50,z2,z4,z14,z5,z6]),(0,[z1,z2,z48,z3,z36,z5,z6]),(0,[z1,z2,z51,z4,z14,z5,z6]),(0,[z1,z2,z52,z3,z4,z5,z6])],[(0,[z53,z1,z2,z3,z4,z5,z6]),(0,[z1,z9,z41,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z54,z5,z6])]],
   [[(0,[z1,z55,z2,z3,z4,z5,z6]),(0,[z56,z1,z2,z3,z4,z5,z6]),(0,[z1,z9,z2,z57,z3,z4,z5])],[(0,[z58,z1,z2,z4,z14,z5,z6]),(0,[z1,z2,z12,z4,z59,z5,z6]),(0,[z1,z60,z2,z3,z61,z5,z6])],[(0,[z1,z2,z3,z4,z62,z5,z6]),(1,[z1,z42,z2,z3,z4,z5]),(0,[z1,z2,z3,z63,z4,z5,z6]),(0,[z64,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z65,z6,z66])],[(0,[z1,z2,z3,z4,z5,z6,z67]),(0,[z1,z2,z3,z4,z68,z5,z6]),(1,[z1,z2,z3,z4,z5,z69]),(0,[z1,z2,z3,z4,z70,z5,z6])],[(0,[z1,z2,z3,z4,z71,z5,z6]),(0,[z1,z2,z3,z4,z72,z5,z6]),(0,[z73,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z48,z4,z36,z5,z6]),(0,[z1,z74,z2,z3,z4,z5,z6]),(0,[z75,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z76,z5,z6])],[(0,[z1,z77,z2,z4,z5,z78,z6]),(0,[z1,z79,z2,z4,z5,z80,z6])],[(0,[z1,z30,z2,z3,z81,z4,z5]),(0,[z1,z9,z2,z82,z3,z4,z5]),(0,[z1,z2,z3,z4,z83,z5,z6])],[(0,[z84,z1,z2,z3,z4,z5,z6]),(0,[z85,z1,z2,z48,z4,z5,z6]),(0,[z1,z2,z82,z86,z4,z5,z6]),(0,[z87,z1,z2,z3,z88,z4,z6]),(0,[z89,z90,z2,z3,z4,z5,z6]),(0,[z1,z91,z2,z3,z4,z5,z6]),(0,[z92,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z93,z80,z6])]],
   [[(0,[z13,z1,z9,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z94,z6]),(0,[z1,z2,z3,z4,z5,z6,z95]),(0,[z1,z20,z9,z2,z3,z4,z5])],[(0,[z1,z35,z3,z4,z5,z96,z6]),(0,[z1,z9,z2,z3,z18,z4,z5]),(1,[z1,z79,z2,z4,z5,z6]),(0,[z1,z79,z2,z4,z5,z6,z97]),(0,[z1,z2,z4,z14,z5,z98,z6]),(0,[z1,z20,z2,z3,z4,z5,z97])],[(0,[z99,z1,z79,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z15,z5,z6]),(0,[z1,z2,z100,z3,z4,z5,z6]),(0,[z1,z79,z2,z51,z4,z5,z6]),(1,[z1,z2,z52,z4,z5,z6])],[(0,[z101,z85,z1,z2,z4,z5,z6]),(0,[z1,z2,z102,z4,z15,z5,z6]),(0,[z33,z1,z9,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z103,z6]),(0,[z1,z2,z104,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z105,z5,z6]),(0,[z1,z2,z3,z4,z106,z5,z6])],[(1,[z1,z2,z3,z4,z5,z107]),(0,[z108,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z17,z18,z4,z5,z6]),(0,[z1,z2,z3,z4,z109,z5,z6]),(0,[z1,z110,z2,z3,z4,z111,z6])],[(0,[z1,z2,z3,z4,z5,z6,z112]),(0,[z99,z1,z2,z3,z4,z5,z107]),(0,[z1,z113,z2,z3,z4,z5,z6]),(1,[z1,z2,z114,z4,z5,z6]),(0,[z1,z115,z2,z3,z4,z5,z6]),(0,[z1,z116,z2,z3,z4,z5,z6]),(0,[z1,z35,z2,z3,z18,z5,z6]),(0,[z1,z2,z3,z4,z5,z117,z6]),(0,[z1,z79,z2,z4,z5,z96,z6]),(0,[z1,z118,z2,z3,z4,z5,z6])],[(1,[z1,z119,z2,z3,z4,z6]),(1,[z58,z2,z3,z120,z5,z6]),(0,[z1,z35,z2,z3,z10,z5,z6]),(0,[z1,z2,z3,z121,z4,z5,z6])],[(1,[z1,z122,z2,z3,z4,z6]),(0,[z87,z1,z79,z2,z4,z5,z6]),(0,[z1,z123,z2,z3,z4,z5,z6]),(0,[z1,z30,z2,z3,z4,z5,z96]),(0,[z1,z2,z3,z4,z5,z6,z124]),(0,[z1,z2,z3,z88,z4,z5,z6])]],
   [[(0,[z1,z125,z2,z126,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z127,z6]),(0,[z58,z1,z9,z2,z3,z4,z5]),(0,[z128,z1,z2,z3,z4,z5,z6]),(0,[z129,z1,z9,z2,z3,z4,z5]),(0,[z1,z9,z2,z3,z4,z5,z65])],[(0,[z1,z79,z130,z2,z4,z5,z6])],[(1,[z1,z2,z3,z4,z5,z6]),(1,[z1,z131,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z132,z5,z6]),(0,[z133,z1,z2,z3,z4,z5,z6]),(0,[z40,z1,z79,z2,z4,z5,z6]),(0,[z1,z9,z2,z3,z4,z5,z134]),(0,[z1,z9,z2,z3,z4,z5,z135])],[(1,[z1,z136,z2,z3,z4,z5]),(0,[z99,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z137,z5,z6]),(0,[z1,z30,z2,z3,z18,z4,z5]),(1,[z1,z138,z2,z3,z4,z6]),(0,[z1,z2,z3,z139,z4,z5,z6]),(0,[z140,z1,z2,z3,z4,z5,z6])],[(0,[z2,z86,z3,z81,z4,z5,z6]),(0,[z1,z2,z3,z141,z4,z5,z6]),(0,[z1,z2,z3,z4,z142,z5,z6]),(0,[z1,z143,z2,z3,z4,z5,z6]),(0,[z1,z9,z2,z3,z4,z14,z5])],[(0,[z1,z35,z2,z3,z111,z5,z6]),(0,[z1,z9,z2,z3,z88,z4,z5]),(0,[z1,z2,z3,z4,z5,z144,z6]),(0,[z1,z2,z3,z4,z5,z145,z6]),(0,[z1,z2,z3,z4,z146,z5,z6])],[(0,[z1,z2,z3,z4,z5,z147,z6]),(0,[z1,z2,z3,z4,z5,z148,z6]),(0,[z1,z2,z149,z3,z4,z5,z6]),(0,[z1,z9,z150,z2,z3,z4,z5]),(0,[z151,z1,z2,z3,z4,z5,z6]),(0,[z1,z30,z152,z2,z3,z4,z5]),(0,[z1,z153,z9,z2,z3,z4,z5]),(0,[z154,z1,z2,z3,z4,z5,z6]),(0,[z1,z130,z2,z3,z12,z5,z6])],[(0,[z1,z2,z155,z3,z4,z5,z6]),(0,[z1,z79,z2,z4,z5,z26,z6]),(0,[z1,z2,z3,z156,z4,z5,z6])]],
   [[(0,[z7,z1,z2,z126,z4,z5,z6]),(0,[z157,z1,z2,z3,z4,z5,z6]),(0,[z87,z1,z2,z3,z4,z5,z6]),(0,[z1,z9,z2,z3,z158,z4,z5]),(0,[z1,z2,z158,z4,z14,z5,z6]),(0,[z1,z20,z2,z57,z4,z5,z6]),(1,[z2,z3,z4,z5,z159,z6]),(0,[z1,z2,z3,z4,z160,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z161]),(0,[z162,z1,z79,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z163,z5,z6])],[(0,[z1,z164,z30,z2,z3,z4,z5]),(0,[z1,z2,z48,z82,z4,z5,z6]),(0,[z1,z2,z3,z165,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z166,z6]),(1,[z1,z2,z4,z167,z5,z6])],[(1,[z1,z2,z3,z4,z5,z168]),(0,[z89,z1,z79,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z169,z5,z6]),(0,[z1,z2,z3,z4,z106,z5,z170])],[(0,[z40,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z171]),(0,[z1,z2,z172,z3,z4,z5,z6])],[(0,[z1,z2,z82,z81,z4,z5,z6]),(0,[z1,z2,z173,z4,z15,z5,z6]),(0,[z174,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z4,z175,z5,z6]),(0,[z1,z2,z4,z14,z176,z5,z6])],[(0,[z1,z136,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z177,z5,z78,z6]),(0,[z1,z50,z2,z57,z4,z5,z6]),(0,[z178,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z179,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z180,z6]),(0,[z1,z9,z2,z2,z3,z4,z5]),(1,[z1,z79,z9,z2,z4,z5]),(0,[z1,z181,z2,z4,z14,z5,z6])],[(0,[z90,z2,z3,z4,z5,z6,z134]),(0,[z101,z1,z50,z3,z4,z5,z6]),(0,[z1,z2,z48,z3,z4,z5,z182]),(0,[z1,z110,z2,z3,z88,z5,z6]),(0,[z162,z1,z2,z3,z4,z5,z66])],[(0,[z1,z3,z18,z4,z5,z96,z6]),(0,[z183,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z184,z5,z6]),(0,[z185,z1,z2,z3,z4,z5,z6]),(0,[z1,z79,z2,z4,z5,z5,z6]),(0,[z1,z186,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z187,z5,z6]),(0,[z1,z2,z3,z188,z4,z5,z6]),(0,[z1,z30,z2,z3,z4,z111,z5]),(0,[z1,z2,z3,z4,z5,z6,z189]),(0,[z1,z9,z2,z190,z3,z4,z5]),(0,[z1,z79,z2,z4,z191,z5,z6]),(0,[z1,z2,z12,z4,z14,z5,z6]),(0,[z1,z2,z3,z4,z192,z5,z6])],[(0,[z1,z193,z2,z3,z4,z5,z6]),(0,[z99,z1,z35,z2,z3,z5,z6]),(1,[z1,z2,z3,z4,z5,z170]),(0,[z1,z30,z2,z3,z4,z5,z194]),(0,[z1,z79,z2,z4,z5,z135,z6]),(0,[z162,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z158,z4,z5,z6]),(0,[z1,z150,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z195,z4,z5,z6]),(0,[z1,z138,z2,z3,z4,z36,z6]),(0,[z1,z2,z196,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z197,z6]),(0,[z198,z1,z2,z4,z14,z5,z6]),(0,[z1,z199,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z200,z6]),(0,[z201,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z202,z6]),(0,[z1,z2,z3,z4,z5,z203,z6]),(0,[z1,z2,z3,z4,z5,z204,z6])],[(0,[z33,z41,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z205,z5,z6]),(0,[z58,z1,z2,z3,z111,z5,z6]),(0,[z1,z3,z4,z106,z5,z26,z6]),(0,[z1,z9,z110,z2,z3,z4,z5]),(0,[z162,z1,z2,z3,z4,z61,z6])],[(0,[z1,z2,z3,z206,z4,z5,z6]),(0,[z1,z207,z2,z3,z4,z106,z6]),(0,[z1,z9,z2,z3,z4,z106,z5]),(0,[z1,z79,z30,z2,z4,z5,z6]),(0,[z1,z2,z4,z36,z5,z6,z97]),(0,[z1,z2,z3,z4,z5,z208,z6])],[(0,[z87,z1,z31,z2,z3,z4,z6]),(0,[z1,z9,z2,z3,z4,z5,z209]),(0,[z1,z79,z2,z4,z5,z65,z6]),(0,[z210,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z88,z4,z211,z5,z6])],[(1,[z1,z212,z3,z4,z5,z6]),(0,[z1,z2,z3,z213,z4,z5,z6])]],
   [[(0,[z1,z214,z2,z3,z4,z5,z6]),(1,[z1,z215,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z177,z5,z6]),(0,[z1,z216,z2,z3,z4,z5,z6]),(0,[z1,z2,z217,z3,z4,z5,z6]),(0,[z1,z35,z110,z2,z3,z5,z6]),(1,[z1,z31,z3,z4,z106,z6])],[(0,[z1,z2,z218,z3,z4,z5,z6]),(0,[z1,z2,z3,z102,z4,z5,z6]),(0,[z1,z2,z3,z219,z4,z5,z6]),(0,[z1,z220,z2,z3,z4,z5,z6]),(0,[z221,z1,z9,z2,z3,z4,z5]),(0,[z1,z9,z2,z48,z3,z4,z5]),(0,[z1,z9,z2,z3,z4,z61,z5]),(0,[z1,z2,z3,z222,z4,z5,z6]),(1,[z1,z2,z3,z12,z5,z66]),(0,[z223,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z52,z4,z5,z6,z209])],[(0,[z1,z131,z2,z126,z3,z4,z6]),(1,[z1,z2,z224,z4,z5,z6]),(0,[z1,z225,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z14,z5,z80,z6]),(0,[z1,z2,z4,z61,z14,z5,z6]),(0,[z1,z2,z226,z3,z4,z5,z6])],[(1,[z1,z125,z2,z3,z4,z5]),(0,[z1,z2,z227,z3,z4,z5,z6]),(0,[z1,z2,z228,z3,z4,z5,z6])],[(0,[z1,z229,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z230,z5,z6]),(0,[z1,z2,z3,z231,z4,z5,z6]),(0,[z1,z232,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z233,z6])],[(0,[z1,z234,z2,z3,z4,z5,z6]),(0,[z1,z79,z150,z2,z4,z5,z6]),(0,[z1,z9,z2,z3,z235,z4,z5]),(0,[z1,z2,z3,z12,z4,z5,z66])],[(0,[z1,z9,z2,z3,z4,z15,z5]),(0,[z1,z110,z30,z2,z3,z4,z5]),(0,[z1,z2,z4,z14,z5,z6,z97]),(0,[z1,z2,z3,z4,z5,z6,z236])],[(0,[z1,z2,z237,z3,z4,z5,z6]),(0,[z238,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z239]),(0,[z1,z79,z30,z2,z3,z4,z5]),(1,[z1,z2,z3,z4,z5,z240]),(0,[z1,z2,z241,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z242,z209])]],
   [[(0,[z1,z2,z3,z243,z4,z5,z6]),(0,[z13,z1,z126,z3,z4,z5,z6]),(0,[z85,z1,z2,z81,z4,z5,z6]),(0,[z1,z2,z3,z244,z4,z5,z6]),(0,[z2,z3,z4,z5,z103,z6,z134]),(0,[z1,z245,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z246,z6]),(0,[z1,z2,z3,z18,z4,z5,z247]),(0,[z1,z2,z3,z4,z5,z248,z6]),(0,[z1,z2,z3,z12,z4,z5,z6])],[(0,[z1,z2,z249,z3,z4,z5,z6])],[(0,[z250,z1,z2,z3,z4,z5,z6]),(1,[z251,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z14,z5,z96,z6])],[(0,[z1,z30,z2,z3,z4,z5,z103]),(0,[z1,z2,z3,z4,z252,z5,z6]),(0,[z1,z2,z3,z4,z253,z5,z6]),(0,[z1,z2,z48,z3,z235,z5,z6]),(0,[z1,z2,z3,z4,z242,z5,z65])],[(0,[z1,z2,z3,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z254,z5,z6]),(0,[z1,z30,z2,z3,z120,z4,z5]),(0,[z1,z9,z31,z2,z3,z4,z5]),(0,[z1,z2,z255,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z256,z5,z6]),(0,[z1,z2,z257,z3,z4,z5,z6]),(0,[z1,z258,z2,z3,z158,z4,z5])],[(0,[z41,z2,z126,z3,z4,z5,z6]),(0,[z1,z259,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z260,z4,z5,z6]),(0,[z1,z2,z82,z4,z5,z6,z97])],[(0,[z40,z1,z3,z4,z106,z5,z6]),(0,[z261,z1,z2,z3,z4,z5,z6]),(0,[z262,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z48,z4,z14,z5,z6]),(0,[z263,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z264,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z265]),(0,[z1,z30,z2,z3,z4,z5,z78]),(0,[z1,z2,z3,z266,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z267,z6]),(0,[z1,z2,z268,z3,z4,z5,z6])],[(0,[z269,z1,z2,z3,z4,z5,z6]),(0,[z1,z152,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z270]),(0,[z1,z2,z3,z4,z271,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z272])],[(0,[z273,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z86,z4,z14,z5,z6]),(0,[z1,z2,z3,z4,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z274]),(0,[z1,z2,z275,z3,z4,z5,z6]),(1,[z1,z2,z276,z4,z5,z6]),(0,[z1,z277,z9,z2,z3,z4,z5]),(0,[z1,z110,z2,z4,z14,z5,z6]),(0,[z1,z2,z3,z4,z278,z5,z6])],[(0,[z13,z1,z207,z3,z4,z5,z6]),(0,[z1,z2,z3,z279,z4,z5,z6]),(1,[z1,z2,z3,z5,z25,z6]),(0,[z1,z79,z2,z4,z14,z5,z6])],[(0,[z280,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z69,z26]),(0,[z1,z2,z3,z4,z281,z5,z6]),(0,[z1,z130,z2,z3,z4,z5,z66])],[(0,[z13,z1,z3,z18,z4,z5,z6]),(0,[z1,z79,z2,z126,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z282,z6]),(0,[z58,z1,z2,z3,z120,z5,z6]),(0,[z1,z30,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z283,z5,z6]),(0,[z1,z2,z3,z4,z175,z5,z6]),(0,[z1,z9,z2,z3,z284,z4,z5]),(0,[z1,z2,z3,z4,z5,z98,z6]),(0,[z1,z2,z3,z285,z4,z5,z6])],[(0,[z1,z9,z2,z3,z81,z4,z5]),(0,[z1,z2,z3,z4,z286,z5,z6]),(0,[z1,z79,z2,z4,z242,z5,z6]),(0,[z1,z2,z190,z3,z4,z14,z6]),(0,[z1,z130,z2,z3,z4,z5,z6]),(1,[z1,z287,z2,z4,z5,z6])]],
   [[(0,[z1,z288,z2,z3,z4,z5,z6]),(0,[z1,z2,z289,z3,z4,z5,z6]),(0,[z1,z30,z2,z3,z4,z36,z5]),(0,[z1,z79,z9,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z290,z5,z6]),(1,[z1,z2,z3,z291,z5,z6])],[(1,[z33,z2,z3,z4,z78,z6]),(1,[z1,z2,z292,z4,z5,z6]),(0,[z1,z2,z3,z88,z4,z111,z6]),(0,[z1,z130,z2,z3,z5,z65,z6])],[(0,[z1,z2,z3,z4,z5,z6,z293]),(0,[z47,z1,z20,z2,z4,z5,z6]),(0,[z1,z20,z2,z158,z4,z5,z6]),(0,[z1,z294,z2,z3,z4,z5,z6]),(0,[z1,z30,z2,z3,z4,z5,z98]),(0,[z1,z2,z295,z3,z4,z5,z6]),(0,[z1,z2,z296,z3,z4,z5,z6])],[(0,[z1,z2,z126,z3,z4,z5,z6]),(0,[z58,z2,z3,z120,z4,z5,z6]),(0,[z90,z1,z79,z2,z4,z5,z6]),(1,[z1,z150,z3,z18,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z170]),(0,[z1,z2,z4,z14,z5,z5,z6]),(0,[z1,z2,z3,z4,z61,z5,z6])],[(0,[z1,z2,z3,z4,z297,z5,z6]),(0,[z1,z298,z2,z3,z5,z78,z6]),(0,[z1,z2,z3,z299,z4,z5,z6]),(0,[z1,z2,z3,z4,z300,z5,z6]),(0,[z1,z301,z2,z3,z4,z5,z6])],[(0,[z1,z41,z2,z3,z4,z5,z6]),(0,[z1,z2,z173,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z302,z6])],[(0,[z1,z30,z2,z86,z3,z4,z5]),(0,[z33,z1,z2,z3,z88,z4,z6]),(0,[z1,z2,z303,z3,z4,z5,z6]),(0,[z1,z304,z30,z2,z3,z4,z5]),(0,[z1,z30,z2,z3,z4,z305,z5]),(0,[z1,z2,z306,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z307,z6])]],
   [[(0,[z1,z9,z2,z3,z4,z5,z96]),(0,[z1,z79,z2,z4,z5,z6,z209])],[(0,[z1,z2,z3,z81,z4,z5,z6]),(0,[z1,z2,z308,z3,z4,z5,z6]),(0,[z1,z2,z309,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z242,z5,z209])],[(0,[z1,z2,z86,z4,z36,z5,z6]),(0,[z1,z2,z3,z4,z310,z5,z6]),(0,[z1,z79,z9,z2,z3,z4,z5]),(0,[z1,z2,z82,z3,z4,z5,z6]),(0,[z1,z311,z2,z3,z4,z5,z6])],[(1,[z47,z2,z81,z4,z5,z6]),(1,[z1,z2,z173,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z103,z66]),(0,[z312,z1,z30,z2,z3,z4,z5]),(0,[z1,z79,z2,z4,z36,z5,z6]),(0,[z1,z79,z2,z313,z4,z5,z6]),(0,[z1,z2,z4,z14,z5,z65,z6]),(0,[z1,z2,z3,z4,z211,z5,z6])],[(0,[z1,z2,z314,z3,z4,z5,z6]),(0,[z101,z47,z1,z2,z4,z5,z6]),(0,[z47,z1,z79,z2,z4,z5,z6]),(0,[z85,z1,z20,z2,z4,z5,z6]),(0,[z1,z79,z2,z4,z5,z78,z6]),(1,[z1,z2,z3,z4,z5,z315]),(0,[z101,z1,z2,z158,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z316,z6]),(0,[z317,z1,z79,z2,z4,z5,z6]),(0,[z1,z79,z2,z318,z4,z5,z6]),(1,[z1,z110,z2,z3,z80,z6])],[(0,[z1,z2,z3,z319,z4,z5,z6]),(1,[z320,z1,z2,z3,z4,z5]),(0,[z90,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z57,z3,z4,z5,z321])],[(0,[z1,z2,z3,z322,z4,z5,z6]),(0,[z1,z2,z3,z4,z323,z5,z6]),(0,[z1,z2,z57,z3,z4,z5,z324]),(0,[z1,z123,z2,z3,z4,z10,z5]),(1,[z1,z2,z3,z4,z325,z6]),(0,[z1,z2,z3,z4,z5,z326,z6])],[(0,[z1,z2,z3,z4,z5,z327,z6]),(1,[z90,z2,z3,z4,z5,z134]),(0,[z1,z2,z328,z3,z4,z5,z6])]],
   [[(1,[z1,z35,z3,z10,z5,z6]),(0,[z1,z2,z329,z4,z14,z5,z6]),(0,[z1,z2,z3,z88,z111,z5,z6])],[(0,[z1,z2,z57,z3,z169,z5,z6]),(0,[z251,z2,z3,z4,z5,z26,z6]),(0,[z330,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z176,z5,z6]),(0,[z1,z2,z3,z4,z5,z331,z6]),(0,[z1,z3,z4,z5,z332,z6,z66])],[(0,[z1,z2,z333,z3,z4,z5,z6]),(0,[z1,z334,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z18,z4,z5,z335]),(0,[z1,z2,z3,z4,z5,z336,z6])],[(0,[z1,z122,z2,z126,z3,z4,z6]),(0,[z1,z2,z3,z4,z337,z5,z6]),(0,[z1,z2,z3,z4,z5,z338,z6])],[(0,[z1,z2,z3,z4,z5,z339,z6]),(0,[z340,z1,z2,z3,z4,z5,z6]),(0,[z341,z1,z2,z3,z4,z5,z6]),(0,[z342,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z343,z4,z5,z6]),(0,[z1,z2,z344,z3,z4,z5,z6]),(1,[z1,z2,z4,z59,z5,z6]),(0,[z345,z1,z2,z3,z4,z5,z6])],[(0,[z1,z346,z2,z3,z4,z5,z6]),(0,[z47,z1,z2,z3,z4,z5,z6]),(0,[z47,z1,z2,z86,z4,z5,z6]),(0,[z317,z1,z2,z3,z4,z5,z6]),(0,[z85,z1,z79,z2,z4,z5,z6]),(0,[z101,z1,z79,z2,z4,z5,z6]),(0,[z56,z1,z30,z2,z3,z4,z5]),(0,[z347,z1,z79,z2,z4,z5,z6])],[(0,[z87,z1,z2,z114,z4,z5,z6]),(0,[z1,z31,z2,z179,z4,z5,z6]),(1,[z1,z79,z110,z2,z4,z6]),(0,[z1,z2,z348,z3,z4,z5,z6])],[(0,[z349,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z49,z4,z5]),(0,[z1,z2,z4,z36,z14,z5,z6]),(0,[z1,z79,z232,z2,z4,z5,z6]),(0,[z312,z1,z2,z4,z14,z5,z6]),(0,[z1,z2,z3,z4,z350,z5,z6]),(0,[z1,z2,z3,z351,z4,z5,z6]),(1,[z1,z186,z3,z4,z5,z6])]],
   [[(0,[z13,z33,z2,z3,z4,z5,z6]),(0,[z1,z2,z86,z3,z4,z5,z352]),(0,[z1,z2,z3,z4,z353,z5,z6]),(0,[z1,z2,z3,z4,z354,z5,z6])],[(0,[z13,z1,z35,z3,z4,z5,z6]),(0,[z355,z1,z2,z3,z4,z5,z6]),(0,[z1,z79,z41,z2,z4,z5,z6]),(0,[z99,z1,z150,z2,z3,z5,z6]),(0,[z87,z1,z110,z2,z3,z4,z6]),(0,[z1,z2,z4,z14,z5,z6,z134]),(0,[z1,z35,z3,z4,z10,z5,z6]),(1,[z1,z2,z356,z4,z5,z6]),(0,[z1,z9,z2,z3,z4,z111,z5]),(0,[z1,z2,z190,z3,z4,z98,z6])],[(1,[z13,z126,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z357]),(0,[z1,z79,z2,z57,z4,z5,z6]),(0,[z251,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z182]),(0,[z1,z2,z3,z4,z358,z5,z6]),(0,[z1,z2,z3,z4,z5,z359,z6])],[(0,[z1,z2,z3,z4,z5,z360,z6]),(0,[z162,z89,z1,z2,z3,z4,z5]),(1,[z101,z1,z57,z4,z5,z6]),(0,[z1,z2,z3,z4,z361,z5,z6])],[(0,[z87,z2,z3,z4,z29,z5,z6]),(0,[z89,z1,z2,z3,z4,z5,z103]),(0,[z1,z2,z3,z276,z4,z5,z6]),(0,[z362,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z363,z6])],[(0,[z364,z1,z2,z3,z4,z5,z6]),(0,[z365,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z366,z6]),(0,[z1,z2,z57,z4,z5,z6,z97]),(0,[z1,z79,z2,z4,z10,z5,z6]),(0,[z1,z30,z2,z3,z4,z5,z80]),(0,[z1,z2,z3,z4,z5,z240,z6]),(1,[z1,z2,z190,z4,z14,z6]),(0,[z1,z38,z2,z4,z14,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z367])],[(0,[z1,z2,z3,z4,z5,z368,z6]),(0,[z85,z1,z2,z3,z4,z5,z6]),(0,[z85,z1,z2,z86,z4,z5,z6]),(0,[z1,z3,z8,z4,z15,z5,z6]),(0,[z101,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z369,z6]),(0,[z1,z370,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z194,z6]),(0,[z1,z2,z371,z3,z4,z5,z6]),(0,[z347,z1,z2,z3,z4,z5,z6])],[(0,[z372,z1,z2,z3,z4,z5,z6]),(0,[z373,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z374,z6]),(0,[z1,z2,z3,z4,z5,z80,z6])]],
   [[(0,[z1,z207,z79,z2,z4,z5,z6]),(0,[z1,z79,z2,z82,z4,z5,z6]),(0,[z1,z2,z4,z14,z14,z5,z6])],[(0,[z1,z2,z3,z4,z375,z5,z6]),(0,[z1,z2,z3,z120,z4,z5,z6]),(0,[z1,z376,z2,z4,z5,z103,z6]),(0,[z1,z30,z50,z2,z3,z4,z5]),(0,[z1,z207,z2,z3,z4,z26,z6]),(0,[z1,z2,z3,z4,z5,z66,z97]),(0,[z1,z377,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z61,z242,z5])],[(0,[z13,z2,z126,z3,z4,z5,z6]),(0,[z378,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z379,z4,z5,z6]),(0,[z1,z30,z2,z3,z260,z4,z5]),(0,[z1,z186,z3,z4,z5,z6,z66]),(1,[z1,z2,z4,z5,z380,z6])],[(0,[z1,z2,z18,z4,z54,z5,z6]),(0,[z1,z381,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z25,z6]),(0,[z1,z2,z3,z4,z5,z6,z97])],[(0,[z1,z79,z2,z4,z29,z5,z6]),(0,[z89,z1,z130,z2,z3,z4,z5]),(0,[z1,z2,z382,z3,z4,z5,z6]),(0,[z1,z2,z3,z383,z4,z5,z6]),(0,[z1,z2,z4,z175,z5,z26,z6]),(1,[z1,z79,z2,z4,z5,z384]),(0,[z1,z79,z2,z4,z111,z5,z6]),(0,[z1,z2,z4,z14,z242,z5,z6])],[(0,[z1,z2,z3,z4,z385,z5,z6])],[(0,[z33,z1,z31,z2,z3,z4,z6]),(0,[z89,z1,z2,z3,z4,z5,z6]),(0,[z312,z1,z9,z2,z3,z4,z5]),(0,[z1,z79,z2,z235,z4,z5,z6]),(0,[z1,z2,z3,z4,z386,z5,z6]),(0,[z1,z387,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z388,z6]),(0,[z1,z389,z2,z3,z5,z26,z6]),(1,[z1,z30,z2,z3,z4,z5]),(0,[z1,z9,z30,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z96,z6]),(0,[z1,z2,z3,z4,z5,z6,z390])]],
   [[(0,[z1,z346,z2,z126,z3,z5,z6]),(0,[z99,z1,z30,z2,z3,z4,z5]),(0,[z1,z391,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z392,z4,z5,z6]),(0,[z1,z2,z3,z393,z4,z5,z6]),(0,[z1,z207,z2,z3,z4,z5,z6]),(0,[z1,z287,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z291,z5,z6])],[(0,[z1,z2,z3,z4,z5,z394,z6]),(0,[z47,z1,z2,z81,z4,z5,z6]),(0,[z22,z1,z9,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z384,z6])],[(0,[z1,z2,z395,z3,z4,z5,z6]),(1,[z1,z2,z3,z396,z4,z6]),(1,[z1,z2,z3,z4,z286,z5]),(0,[z1,z30,z2,z3,z4,z5,z189])],[(0,[z1,z2,z314,z126,z4,z5,z6]),(0,[z1,z397,z2,z3,z4,z5,z6]),(0,[z1,z9,z2,z3,z4,z5,z103])],[(0,[z1,z131,z2,z3,z4,z5,z6]),(0,[z1,z9,z2,z3,z120,z4,z5]),(0,[z1,z2,z3,z4,z5,z315,z78]),(0,[z87,z1,z30,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z398,z6]),(0,[z1,z9,z399,z2,z3,z4,z5]),(0,[z1,z9,z2,z3,z4,z400,z5]),(0,[z1,z401,z79,z2,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z384]),(0,[z1,z2,z4,z14,z5,z6,z209]),(0,[z1,z2,z3,z4,z61,z6,z209])],[(1,[z1,z2,z314,z4,z5,z6]),(0,[z1,z2,z3,z4,z402,z5,z6]),(1,[z89,z2,z3,z4,z5,z103]),(0,[z1,z403,z2,z3,z4,z5,z6]),(0,[z1,z30,z3,z4,z5,z6,z189]),(0,[z1,z30,z2,z3,z12,z4,z5]),(0,[z1,z2,z3,z4,z5,z135,z209])],[(0,[z47,z1,z50,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z404,z5,z6]),(0,[z1,z3,z18,z4,z10,z5,z6])]],
   [[(0,[z40,z1,z30,z2,z3,z4,z5]),(0,[z58,z1,z2,z3,z15,z5,z6]),(0,[z33,z1,z2,z3,z4,z29,z6]),(0,[z1,z2,z88,z4,z14,z5,z6]),(1,[z1,z2,z51,z4,z5,z97])],[(0,[z1,z2,z3,z4,z5,z6,z352]),(0,[z1,z9,z2,z3,z4,z5,z78]),(0,[z1,z2,z4,z14,z5,z78,z6]),(0,[z1,z2,z57,z3,z4,z5,z6]),(0,[z1,z294,z2,z3,z4,z5,z26]),(0,[z1,z2,z3,z4,z405,z5,z6])],[(0,[z1,z2,z3,z4,z5,z315,z6]),(0,[z1,z2,z3,z114,z4,z5,z6]),(0,[z1,z2,z82,z3,z36,z5,z6]),(0,[z1,z79,z2,z4,z5,z6,z124])],[(0,[z1,z406,z2,z3,z4,z5,z6]),(0,[z1,z212,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z396,z4,z15,z6]),(0,[z87,z1,z2,z224,z4,z5,z6]),(1,[z1,z2,z3,z4,z361,z5]),(1,[z1,z2,z4,z14,z5,z6]),(0,[z1,z2,z3,z4,z5,z407,z6]),(0,[z1,z2,z408,z3,z4,z5,z6])],[(0,[z99,z1,z2,z4,z14,z5,z6]),(0,[z1,z2,z3,z4,z5,z409,z6]),(0,[z1,z2,z3,z4,z5,z6,z410]),(0,[z183,z1,z30,z2,z3,z4,z5]),(0,[z1,z2,z3,z88,z4,z5,z411]),(0,[z1,z2,z412,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z413,z6])],[(0,[z1,z2,z3,z4,z5,z414,z6]),(0,[z1,z2,z3,z4,z5,z6,z415])],[(0,[z1,z2,z416,z3,z4,z5,z6]),(0,[z1,z401,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z417,z5,z6]),(0,[z1,z2,z3,z418,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z65,z103]),(0,[z1,z9,z2,z3,z4,z5,z6]),(0,[z162,z1,z30,z2,z3,z4,z5]),(0,[z1,z419,z2,z3,z4,z5,z6])],[(1,[z1,z77,z2,z4,z5,z6]),(0,[z1,z150,z30,z2,z3,z4,z5]),(0,[z1,z30,z2,z51,z3,z4,z5]),(0,[z420,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z421,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z422]),(1,[z1,z2,z3,z4,z5,z411])]],
   [[(0,[z1,z2,z3,z4,z5,z423,z6]),(0,[z85,z1,z50,z2,z4,z5,z6]),(0,[z1,z79,z2,z3,z4,z5,z384]),(0,[z1,z2,z3,z4,z5,z424,z6])],[(0,[z1,z2,z3,z4,z5,z5,z6]),(0,[z87,z1,z2,z4,z14,z5,z6]),(0,[z425,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z426,z4,z5,z6]),(0,[z1,z9,z2,z3,z4,z36,z5]),(0,[z1,z181,z2,z3,z4,z5,z6]),(0,[z1,z427,z2,z3,z4,z5,z6]),(0,[z1,z287,z2,z4,z61,z5,z6])],[(0,[z85,z2,z86,z3,z4,z5,z6]),(0,[z1,z428,z2,z3,z4,z5,z6]),(0,[z1,z79,z2,z190,z4,z5,z6]),(0,[z1,z2,z3,z4,z191,z5,z6]),(0,[z429,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z430])],[(1,[z1,z2,z431,z4,z5,z6]),(0,[z1,z2,z3,z432,z4,z5,z6]),(0,[z1,z433,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z434,z4,z5,z6]),(0,[z1,z435,z2,z3,z4,z5,z6])],[(0,[z40,z1,z2,z4,z14,z5,z6]),(0,[z436,z1,z2,z3,z4,z5,z6]),(0,[z99,z1,z2,z431,z4,z5,z6]),(0,[z1,z437,z2,z3,z4,z5,z6]),(1,[z1,z2,z104,z3,z4,z5]),(0,[z1,z2,z3,z438,z4,z5,z6]),(0,[z1,z9,z2,z3,z4,z5,z98]),(0,[z439,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z440,z6]),(0,[z441,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z442,z6])],[(0,[z1,z2,z3,z4,z5,z443,z6]),(1,[z1,z50,z158,z4,z5,z6]),(0,[z1,z30,z2,z3,z4,z5,z66]),(0,[z1,z2,z3,z4,z5,z6,z182]),(0,[z1,z444,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z380,z6,z209])],[(0,[z1,z220,z30,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z305,z5,z6]),(0,[z1,z2,z3,z4,z445,z5,z6]),(0,[z1,z79,z110,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z167,z5,z6])],[(1,[z1,z2,z3,z4,z5,z446]),(0,[z1,z447,z2,z3,z4,z5,z6]),(0,[z1,z150,z2,z3,z235,z5,z6]),(0,[z1,z2,z4,z14,z5,z26,z6]),(0,[z1,z2,z3,z4,z5,z6,z448]),(0,[z1,z2,z4,z386,z14,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z449,z5,z6]),(0,[z1,z9,z2,z86,z3,z4,z5]),(0,[z1,z215,z3,z4,z5,z78,z6]),(0,[z1,z450,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z451,z5,z6]),(0,[z1,z207,z31,z3,z4,z5,z6]),(0,[z1,z452,z2,z3,z4,z5,z6]),(0,[z1,z399,z2,z3,z4,z5,z6]),(0,[z1,z2,z453,z3,z4,z5,z6]),(0,[z1,z130,z2,z3,z111,z5,z6]),(0,[z1,z2,z3,z4,z5,z65,z6])],[(0,[z1,z2,z454,z3,z4,z5,z6]),(1,[z1,z79,z30,z2,z4,z5])],[(0,[z1,z35,z30,z3,z4,z5,z6]),(1,[z1,z9,z2,z3,z4,z5]),(0,[z162,z1,z2,z4,z14,z5,z6]),(1,[z1,z2,z4,z5,z93,z6]),(0,[z1,z2,z455,z3,z4,z5,z6])],[(0,[z1,z456,z2,z3,z4,z5,z6]),(0,[z99,z1,z9,z2,z3,z4,z5]),(0,[z89,z1,z2,z3,z4,z242,z5]),(0,[z1,z150,z2,z4,z14,z5,z6]),(0,[z1,z79,z2,z48,z4,z5,z6]),(0,[z1,z2,z190,z3,z88,z4,z6]),(0,[z1,z2,z3,z4,z457,z5,z6])],[(0,[z47,z1,z2,z4,z5,z6,z97]),(0,[z1,z143,z9,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z380,z6])],[(0,[z320,z1,z2,z3,z4,z5,z78]),(0,[z1,z2,z4,z10,z14,z5,z6]),(0,[z1,z20,z2,z51,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z458,z6])],[(0,[z1,z215,z2,z3,z4,z5,z6]),(0,[z90,z1,z2,z3,z4,z5,z103]),(0,[z1,z2,z3,z4,z5,z6,z459]),(0,[z460,z1,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z29,z5,z78,z6]),(0,[z210,z1,z2,z4,z14,z5,z6]),(0,[z1,z2,z3,z4,z461,z5,z6]),(1,[z1,z2,z462,z4,z5,z6]),(0,[z1,z2,z3,z12,z4,z5,z65])]],
   [[(0,[z40,z1,z2,z3,z4,z5,z446]),(0,[z1,z2,z3,z4,z5,z463,z6]),(0,[z1,z42,z2,z3,z4,z5,z6]),(0,[z87,z1,z2,z3,z4,z78,z6]),(0,[z87,z1,z9,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z464,z6]),(0,[z1,z2,z465,z3,z4,z5,z6]),(0,[z1,z79,z466,z2,z4,z5,z6]),(0,[z1,z2,z467,z3,z4,z5,z6])],[(0,[z1,z2,z3,z49,z4,z5,z6]),(0,[z1,z2,z4,z14,z29,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z468]),(0,[z1,z2,z4,z375,z14,z5,z6]),(0,[z1,z2,z4,z14,z5,z135,z6]),(0,[z1,z2,z51,z4,z5,z6,z97])],[(0,[z1,z136,z2,z126,z3,z4,z5]),(0,[z1,z2,z3,z4,z469,z5,z6]),(0,[z470,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z471,z3,z4,z5,z6]),(0,[z320,z1,z2,z3,z4,z5,z6]),(0,[z1,z376,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z472,z5,z6]),(0,[z1,z35,z150,z3,z4,z5,z6]),(1,[z1,z294,z2,z3,z4,z5]),(1,[z1,z2,z3,z88,z111,z6])],[(0,[z40,z1,z9,z2,z3,z4,z5]),(0,[z1,z2,z473,z3,z4,z5,z6]),(0,[z58,z99,z2,z3,z4,z5,z6]),(0,[z1,z2,z474,z3,z4,z5,z6]),(0,[z1,z50,z2,z158,z4,z5,z6]),(0,[z1,z2,z3,z4,z475,z5,z6])],[(0,[z1,z2,z476,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z414]),(0,[z1,z2,z3,z4,z5,z6,z477]),(0,[z1,z31,z2,z3,z4,z106,z6]),(0,[z1,z2,z3,z478,z4,z5,z6])],[(0,[z85,z1,z2,z4,z5,z6,z97]),(0,[z99,z1,z2,z3,z4,z5,z414]),(0,[z1,z2,z3,z4,z5,z6,z479]),(0,[z1,z150,z2,z3,z36,z5,z6]),(0,[z1,z31,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z4,z5,z480]),(0,[z90,z1,z130,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z134]),(0,[z1,z79,z31,z2,z4,z5,z6]),(0,[z1,z110,z2,z3,z5,z6,z66])],[(0,[z13,z1,z79,z2,z4,z5,z6]),(0,[z1,z481,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z482,z5,z6]),(0,[z1,z2,z483,z3,z4,z5,z6])]],
   [[(0,[z484,z1,z2,z3,z4,z5,z6]),(0,[z485,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z383,z5,z6])],[(0,[z1,z2,z486,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z352]),(0,[z1,z2,z3,z4,z5,z6,z487]),(0,[z1,z2,z3,z4,z488,z5,z6]),(0,[z1,z35,z2,z3,z4,z5,z6]),(0,[z162,z1,z9,z2,z3,z4,z5]),(0,[z489,z1,z2,z3,z4,z5,z6])],[(0,[z33,z1,z79,z2,z4,z5,z6]),(0,[z2,z3,z4,z5,z159,z26,z6]),(0,[z1,z30,z30,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z490,z6]),(0,[z1,z2,z3,z4,z5,z491,z6])],[(0,[z1,z2,z3,z4,z5,z446,z6]),(0,[z1,z77,z2,z3,z4,z5,z6]),(0,[z89,z1,z9,z2,z3,z4,z5]),(0,[z1,z258,z2,z3,z4,z5,z6]),(0,[z1,z492,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z493]),(0,[z1,z2,z82,z235,z4,z5,z6]),(0,[z1,z79,z2,z12,z4,z5,z6]),(0,[z1,z2,z4,z14,z5,z6,z494]),(0,[z1,z130,z110,z2,z3,z5,z6]),(1,[z1,z130,z2,z3,z5,z65]),(0,[z1,z2,z3,z61,z291,z5,z6])],[(0,[z495,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z496]),(0,[z89,z1,z2,z3,z4,z5,z97]),(0,[z1,z2,z3,z4,z5,z497,z6]),(0,[z1,z2,z3,z18,z4,z5,z6]),(0,[z1,z130,z30,z2,z3,z4,z5]),(0,[z1,z2,z190,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z332,z6])],[(1,[z1,z2,z498,z4,z5,z6]),(0,[z1,z79,z2,z4,z5,z6,z66]),(0,[z1,z2,z3,z4,z14,z5,z6]),(0,[z1,z2,z4,z111,z14,z5,z6])],[(0,[z499,z1,z2,z3,z4,z5,z6]),(0,[z1,z122,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z500,z4,z5,z6]),(1,[z1,z30,z3,z18,z4,z5]),(0,[z1,z207,z9,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z501,z5,z6]),(0,[z1,z9,z2,z3,z4,z5,z80]),(0,[z1,z2,z3,z4,z502,z5,z6]),(0,[z1,z503,z2,z3,z4,z5,z6]),(0,[z1,z2,z462,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z242,z5,z66])],[(0,[z504,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z505,z3,z4,z5,z6]),(0,[z40,z1,z2,z3,z4,z5,z480]),(0,[z1,z2,z506,z3,z4,z5,z6]),(0,[z99,z1,z2,z3,z111,z5,z6]),(0,[z58,z1,z79,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z507,z5,z6]),(0,[z89,z1,z2,z3,z12,z4,z5]),(0,[z1,z2,z3,z4,z508,z5,z6]),(0,[z1,z509,z2,z3,z4,z5,z6]),(0,[z1,z510,z2,z3,z4,z5,z6])]],
   [[(0,[z13,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z511,z5,z6]),(0,[z1,z2,z512,z3,z4,z5,z6]),(0,[z1,z2,z3,z284,z4,z5,z6]),(0,[z1,z513,z79,z2,z4,z5,z6]),(0,[z1,z20,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z514,z6]),(0,[z1,z515,z2,z3,z4,z5,z6]),(0,[z1,z516,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z517,z5,z6]),(0,[z33,z1,z110,z2,z3,z4,z6]),(1,[z1,z3,z4,z417,z5,z6]),(0,[z1,z2,z3,z4,z5,z518,z6]),(0,[z1,z2,z3,z4,z242,z5,z6])],[(0,[z1,z9,z50,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z519,z6]),(0,[z1,z2,z3,z4,z361,z10,z5]),(0,[z1,z2,z4,z520,z14,z5,z6]),(0,[z1,z2,z3,z4,z521,z5,z6])],[(0,[z33,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z522,z3,z4,z5,z6]),(0,[z523,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z524]),(0,[z1,z2,z3,z4,z5,z6,z525]),(1,[z1,z20,z2,z4,z5,z135])],[(0,[z526,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z527,z4,z5,z6]),(0,[z1,z50,z2,z3,z4,z5,z6]),(0,[z1,z30,z2,z3,z4,z242,z5]),(0,[z1,z2,z51,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z528]),(0,[z1,z150,z2,z3,z18,z5,z6]),(0,[z1,z2,z3,z4,z529,z5,z6]),(0,[z1,z30,z2,z4,z14,z5,z6]),(0,[z1,z2,z3,z4,z530,z5,z6])],[(0,[z1,z531,z2,z3,z4,z5,z6]),(0,[z1,z150,z2,z3,z10,z5,z6]),(0,[z238,z1,z9,z2,z3,z4,z5]),(0,[z1,z79,z2,z3,z4,z98,z6])]],
   [[(0,[z58,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z532,z5,z6]),(0,[z129,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z533,z6]),(0,[z1,z130,z2,z4,z14,z5,z6])],[(1,[z7,z1,z2,z4,z5,z6]),(0,[z534,z1,z2,z3,z4,z5,z6]),(0,[z1,z513,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z535,z5,z6])],[(1,[z1,z2,z308,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z536,z6]),(0,[z90,z1,z30,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z209]),(1,[z162,z1,z2,z3,z4,z61])],[(0,[z99,z1,z2,z308,z4,z5,z6]),(0,[z99,z2,z3,z4,z15,z5,z6]),(0,[z1,z2,z3,z4,z5,z134,z66]),(1,[z1,z2,z4,z5,z6,z95]),(0,[z1,z2,z158,z4,z5,z6,z97]),(0,[z1,z2,z498,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z537,z6]),(0,[z1,z2,z3,z329,z4,z5,z6])],[(0,[z40,z41,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z538,z5,z6]),(0,[z1,z9,z2,z3,z4,z5,z189])],[(0,[z1,z2,z3,z4,z36,z5,z6])],[(0,[z1,z539,z2,z3,z4,z5,z6]),(0,[z1,z2,z540,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z520,z5,z6]),(0,[z1,z153,z2,z3,z4,z5,z6]),(0,[z1,z150,z2,z3,z111,z5,z6]),(0,[z1,z2,z3,z318,z4,z5,z6])],[(0,[z1,z41,z2,z4,z14,z5,z6]),(0,[z1,z2,z3,z4,z5,z541,z6]),(0,[z1,z2,z542,z3,z4,z5,z6]),(0,[z85,z1,z2,z235,z4,z5,z6]),(0,[z1,z2,z3,z543,z4,z5,z6]),(0,[z1,z334,z30,z2,z3,z4,z5]),(0,[z1,z2,z3,z292,z4,z5,z6]),(0,[z1,z9,z2,z3,z12,z4,z5]),(0,[z1,z2,z82,z3,z235,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z544]),(0,[z545,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z546,z3,z4,z5,z6]),(0,[z1,z433,z9,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z547,z6])],[(0,[z1,z2,z3,z4,z5,z548,z6]),(0,[z1,z31,z3,z4,z106,z5,z6])],[(0,[z1,z30,z2,z126,z3,z4,z5]),(0,[z47,z1,z30,z2,z3,z4,z5]),(0,[z99,z1,z110,z2,z3,z5,z6]),(0,[z1,z2,z549,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z550,z6]),(0,[z1,z2,z3,z4,z325,z5,z6])],[(0,[z1,z2,z82,z4,z14,z5,z6])],[(0,[z551,z1,z2,z3,z4,z5,z6]),(0,[z552,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z57,z3,z383,z5,z6]),(0,[z1,z2,z3,z4,z5,z553,z6])],[(0,[z1,z2,z81,z4,z14,z5,z6]),(0,[z90,z1,z2,z3,z4,z242,z5]),(1,[z1,z30,z2,z292,z4,z5]),(1,[z1,z9,z3,z4,z5,z96])],[(0,[z1,z554,z2,z3,z4,z5,z6]),(0,[z1,z119,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z396,z4,z5,z6]),(0,[z58,z1,z35,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z555]),(1,[z1,z2,z3,z4,z5,z247]),(0,[z1,z30,z2,z3,z4,z5,z26]),(0,[z1,z30,z2,z3,z4,z5,z97]),(0,[z1,z2,z3,z4,z556,z5,z6])],[(0,[z557,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z187,z5,z78,z6]),(0,[z558,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z559,z6]),(0,[z1,z130,z9,z2,z3,z4,z5])]],
   [[(0,[z41,z2,z3,z4,z29,z5,z6]),(0,[z1,z560,z2,z3,z4,z5,z6]),(0,[z99,z1,z2,z3,z120,z5,z6]),(0,[z1,z79,z2,z4,z15,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z335]),(0,[z1,z30,z2,z292,z4,z5,z6]),(0,[z1,z2,z3,z4,z400,z5,z6]),(0,[z1,z9,z2,z51,z3,z4,z5]),(0,[z1,z2,z48,z3,z4,z5,z240])],[(0,[z1,z2,z3,z4,z5,z6,z480]),(0,[z561,z1,z2,z3,z4,z5,z6]),(0,[z1,z79,z2,z4,z5,z103,z6]),(0,[z1,z79,z2,z4,z106,z5,z6]),(0,[z1,z562,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z563,z6])],[(0,[z87,z1,z207,z2,z3,z4,z6]),(1,[z1,z35,z30,z3,z4,z5]),(0,[z1,z564,z2,z3,z4,z5,z6]),(1,[z1,z2,z82,z235,z5,z6])],[(0,[z40,z1,z126,z3,z4,z5,z6]),(0,[z85,z1,z30,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z565]),(0,[z101,z1,z30,z2,z3,z4,z5]),(0,[z1,z9,z2,z3,z4,z5,z566]),(0,[z1,z2,z3,z4,z5,z567,z6]),(0,[z1,z2,z3,z568,z4,z5,z6])],[(0,[z13,z1,z3,z4,z106,z5,z6]),(0,[z89,z2,z3,z4,z5,z103,z6]),(0,[z569,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z26,z6]),(1,[z1,z30,z2,z356,z4,z5]),(1,[z1,z79,z2,z4,z14,z6]),(0,[z1,z2,z4,z14,z5,z570,z6])],[(0,[z1,z2,z3,z571,z4,z5,z6]),(0,[z1,z3,z4,z417,z5,z78,z6]),(0,[z1,z31,z2,z276,z4,z5,z6]),(1,[z1,z79,z2,z88,z4,z6]),(0,[z1,z79,z2,z88,z4,z5,z6]),(0,[z1,z2,z3,z4,z61,z5,z97])],[(0,[z47,z1,z2,z4,z14,z5,z6]),(0,[z1,z119,z2,z3,z4,z15,z6]),(0,[z1,z9,z2,z3,z4,z5,z66])],[(0,[z1,z2,z3,z4,z572,z5,z6]),(0,[z573,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z10,z5,z6]),(0,[z1,z2,z3,z4,z574,z5,z6]),(1,[z1,z3,z4,z5,z332,z6])]],
   [[(0,[z575,z1,z2,z3,z4,z5,z6]),(1,[z1,z30,z2,z4,z14,z5]),(0,[z1,z2,z3,z576,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z577,z6])],[(1,[z1,z389,z2,z3,z5,z6]),(0,[z1,z9,z2,z578,z3,z4,z5]),(0,[z221,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z59,z5,z6])],[(0,[z579,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z580,z6]),(0,[z1,z581,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z325,z36,z6]),(0,[z1,z2,z4,z14,z5,z6,z66]),(0,[z1,z2,z3,z4,z5,z582,z6]),(0,[z1,z2,z3,z4,z583,z5,z6])],[(1,[z1,z2,z4,z187,z5,z6]),(0,[z89,z1,z30,z2,z3,z4,z5]),(0,[z584,z1,z2,z3,z4,z5,z6]),(0,[z585,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z135,z66]),(0,[z1,z110,z2,z3,z5,z80,z6]),(0,[z1,z2,z586,z3,z4,z5,z6]),(0,[z162,z1,z2,z3,z4,z5,z65])],[(0,[z587,z1,z2,z3,z4,z5,z6])],[(0,[z1,z1,z2,z3,z4,z5,z6]),(0,[z13,z1,z41,z3,z4,z5,z6]),(0,[z1,z2,z81,z4,z36,z5,z6]),(1,[z1,z2,z3,z177,z5,z6]),(0,[z90,z1,z9,z2,z3,z4,z5]),(0,[z1,z2,z3,z588,z4,z5,z6])],[(0,[z40,z1,z207,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z29,z5,z6]),(0,[z90,z1,z2,z3,z4,z5,z97]),(0,[z1,z207,z30,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z589,z5,z6]),(0,[z590,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z135,z6]),(0,[z1,z2,z3,z4,z111,z5,z6]),(0,[z1,z591,z2,z3,z4,z5,z6])],[(0,[z85,z1,z2,z4,z14,z5,z6]),(0,[z1,z2,z3,z4,z5,z168,z6]),(0,[z89,z1,z2,z3,z4,z5,z134]),(0,[z89,z1,z2,z3,z4,z5,z135]),(0,[z592,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z593,z6]),(0,[z101,z1,z2,z4,z14,z5,z6]),(0,[z1,z30,z2,z3,z4,z10,z5]),(0,[z1,z594,z2,z3,z4,z5,z6]),(0,[z1,z110,z2,z3,z4,z80,z6]),(0,[z1,z2,z3,z4,z5,z411,z6]),(1,[z1,z2,z11,z4,z5,z6])]],
   [[(0,[z40,z1,z3,z18,z4,z5,z6]),(0,[z1,z2,z120,z4,z14,z5,z6]),(0,[z1,z2,z3,z235,z4,z5,z6]),(0,[z1,z466,z2,z3,z4,z5,z6]),(0,[z1,z595,z2,z3,z4,z5,z6])],[(0,[z1,z554,z2,z126,z3,z5,z6]),(0,[z1,z2,z3,z4,z596,z5,z6]),(0,[z90,z1,z2,z3,z12,z4,z5]),(0,[z198,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z597,z3,z4,z5,z6]),(0,[z1,z2,z462,z4,z5,z80,z6])],[(0,[z1,z30,z2,z3,z4,z29,z5]),(0,[z1,z2,z3,z4,z5,z598,z6]),(0,[z1,z2,z4,z5,z103,z6,z95]),(0,[z1,z2,z226,z88,z4,z5,z6]),(0,[z1,z2,z3,z4,z242,z6,z209])],[(0,[z1,z2,z3,z4,z5,z247,z6]),(0,[z1,z2,z3,z4,z5,z159,z6])],[(0,[z599,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z102,z4,z5,z6]),(0,[z1,z2,z600,z3,z4,z5,z6]),(0,[z1,z79,z2,z120,z4,z5,z6]),(0,[z1,z164,z2,z3,z4,z5,z6]),(0,[z340,z1,z9,z2,z3,z4,z5])],[(0,[z85,z47,z2,z3,z4,z5,z6]),(0,[z47,z1,z9,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z601,z5,z6]),(0,[z1,z602,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z603,z5,z6]),(0,[z1,z604,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z605,z5,z6]),(0,[z1,z30,z41,z2,z3,z4,z5]),(0,[z1,z2,z224,z3,z4,z5,z6]),(0,[z1,z79,z2,z4,z5,z6,z189]),(0,[z1,z20,z2,z4,z36,z5,z6])],[(0,[z33,z2,z3,z4,z5,z78,z6]),(0,[z89,z1,z2,z4,z14,z5,z6]),(0,[z1,z30,z2,z57,z3,z4,z5]),(0,[z1,z150,z3,z18,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z606,z6]),(0,[z1,z30,z2,z356,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z607]),(0,[z1,z2,z3,z111,z5,z6,z66])]],
   [[(0,[z33,z1,z2,z3,z4,z78,z6]),(0,[z1,z2,z3,z4,z608,z5,z6]),(0,[z1,z79,z2,z158,z4,z5,z6]),(0,[z1,z31,z2,z3,z4,z26,z6]),(0,[z1,z79,z2,z3,z4,z14,z6]),(0,[z1,z79,z20,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z494])],[(0,[z1,z79,z2,z3,z88,z4,z6]),(0,[z1,z2,z4,z445,z14,z5,z6])],[(0,[z609,z1,z2,z3,z4,z5,z6]),(0,[z1,z610,z2,z3,z4,z5,z6]),(0,[z1,z277,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z611,z4,z5,z6]),(0,[z1,z612,z2,z3,z4,z5,z6]),(0,[z1,z2,z613,z3,z4,z5,z6]),(0,[z1,z207,z2,z4,z14,z5,z6])],[(0,[z1,z2,z3,z4,z5,z614,z6]),(0,[z1,z2,z3,z615,z4,z5,z6]),(0,[z1,z50,z2,z4,z36,z5,z6]),(1,[z1,z123,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z69,z6]),(0,[z1,z9,z30,z2,z3,z4,z5]),(0,[z1,z9,z2,z3,z4,z83,z5]),(0,[z1,z2,z51,z3,z4,z5,z97]),(0,[z1,z2,z3,z4,z616,z5,z6])],[(0,[z1,z2,z3,z617,z4,z5,z6]),(0,[z1,z618,z2,z3,z4,z5,z6])],[(1,[z99,z2,z3,z15,z5,z6]),(1,[z1,z376,z2,z4,z5,z6]),(0,[z1,z30,z2,z82,z3,z4,z5]),(0,[z1,z79,z2,z4,z5,z384,z6]),(0,[z1,z619,z2,z3,z4,z5,z6])],[(0,[z85,z1,z9,z2,z3,z4,z5]),(0,[z101,z1,z9,z2,z3,z4,z5]),(0,[z1,z620,z2,z3,z4,z5,z6]),(1,[z1,z79,z2,z4,z98,z6]),(0,[z621,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z622,z6])],[(0,[z1,z2,z3,z4,z5,z6,z623]),(0,[z624,z1,z2,z3,z4,z5,z6]),(0,[z101,z1,z2,z4,z36,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z324]),(0,[z1,z2,z3,z4,z5,z566,z6]),(0,[z1,z138,z2,z3,z4,z5,z6]),(0,[z1,z625,z79,z2,z4,z5,z6])]],
   [[(0,[z1,z2,z626,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z627,z5,z6]),(0,[z1,z50,z3,z158,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z335]),(0,[z1,z30,z2,z3,z292,z4,z5]),(0,[z1,z628,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z61,z167,z5,z6])],[(0,[z1,z2,z3,z629,z4,z5,z6]),(0,[z1,z212,z3,z4,z15,z5,z6]),(0,[z1,z30,z2,z356,z3,z4,z5]),(0,[z1,z2,z3,z4,z630,z5,z6]),(0,[z1,z79,z79,z2,z4,z5,z6]),(0,[z162,z1,z2,z3,z4,z242,z6]),(0,[z162,z1,z2,z3,z4,z5,z209])],[(0,[z631,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z57,z4,z14,z5,z6]),(0,[z1,z2,z3,z632,z4,z5,z6]),(0,[z1,z9,z2,z3,z633,z4,z5])],[(1,[z1,z9,z2,z4,z14,z5]),(0,[z1,z2,z235,z4,z14,z5,z6]),(0,[z1,z110,z2,z190,z3,z4,z6]),(0,[z1,z2,z634,z3,z4,z5,z6])],[(0,[z162,z1,z2,z3,z4,z61,z5])],[(0,[z1,z2,z3,z8,z4,z5,z6]),(0,[z1,z452,z30,z2,z3,z4,z5])],[(0,[z1,z635,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z14,z5,z103,z6]),(0,[z636,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z14,z106,z5,z6]),(0,[z1,z9,z2,z3,z4,z242,z5]),(0,[z1,z2,z48,z3,z4,z5,z6])],[(0,[z1,z2,z637,z3,z4,z5,z6]),(0,[z638,z1,z2,z3,z4,z5,z6]),(0,[z1,z30,z2,z3,z4,z5,z65]),(0,[z1,z9,z2,z4,z14,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z639,z6]),(0,[z1,z456,z30,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z640,z6]),(0,[z1,z625,z2,z3,z4,z5,z6]),(0,[z1,z79,z110,z2,z3,z4,z6]),(0,[z420,z1,z2,z4,z14,z5,z6])],[(1,[z1,z554,z2,z3,z5,z6]),(0,[z1,z2,z86,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z641,z5,z6]),(1,[z1,z298,z2,z3,z5,z6]),(0,[z1,z298,z2,z3,z4,z5,z6]),(0,[z162,z90,z1,z2,z3,z4,z5]),(0,[z1,z30,z2,z3,z4,z5,z134]),(0,[z1,z2,z3,z4,z5,z65,z134]),(0,[z1,z30,z2,z3,z4,z5,z135]),(0,[z1,z2,z3,z4,z5,z65,z135]),(0,[z1,z2,z3,z4,z5,z642,z6]),(0,[z1,z110,z2,z3,z4,z5,z6]),(0,[z1,z130,z2,z3,z4,z5,z65])],[(0,[z1,z79,z2,z86,z4,z5,z6]),(0,[z2,z3,z120,z4,z15,z5,z6]),(0,[z1,z2,z643,z3,z4,z5,z6]),(0,[z1,z2,z644,z3,z4,z5,z6]),(0,[z1,z79,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z645,z6])],[(0,[z1,z2,z3,z4,z5,z646,z6]),(1,[z1,z2,z179,z4,z5,z6]),(0,[z1,z30,z2,z3,z4,z14,z5]),(0,[z1,z647,z2,z3,z4,z5,z6]),(0,[z1,z20,z2,z82,z4,z5,z6])],[(0,[z13,z2,z3,z4,z29,z5,z6]),(0,[z40,z1,z35,z3,z4,z5,z6]),(1,[z1,z258,z2,z3,z4,z5]),(0,[z648,z1,z2,z3,z4,z5,z6]),(0,[z1,z110,z150,z2,z3,z5,z6]),(0,[z1,z30,z2,z3,z88,z4,z5]),(0,[z649,z1,z2,z3,z4,z5,z6])],[(0,[z1,z650,z2,z3,z4,z5,z6]),(1,[z1,z2,z4,z54,z5,z6]),(0,[z1,z2,z3,z651,z4,z5,z6]),(0,[z1,z2,z4,z421,z14,z5,z6]),(0,[z1,z2,z4,z5,z135,z6,z97])],[(0,[z1,z2,z3,z4,z5,z652,z6]),(0,[z101,z1,z2,z57,z4,z5,z6]),(0,[z1,z9,z35,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z653]),(0,[z1,z2,z3,z654,z4,z5,z6])],[(0,[z1,z30,z2,z3,z158,z4,z5]),(0,[z1,z30,z2,z3,z4,z290,z5]),(0,[z1,z2,z3,z4,z5,z655,z6]),(0,[z1,z20,z2,z4,z5,z135,z6])]],
   [[(0,[z1,z2,z3,z431,z4,z5,z6]),(0,[z1,z50,z2,z82,z4,z5,z6]),(0,[z1,z57,z3,z158,z4,z5,z6]),(0,[z101,z1,z57,z3,z4,z5,z6]),(0,[z1,z2,z498,z4,z5,z26,z6]),(0,[z280,z1,z2,z4,z14,z5,z6]),(0,[z1,z2,z4,z14,z5,z145,z6]),(0,[z1,z2,z3,z4,z61,z5,z135]),(0,[z1,z2,z3,z656,z4,z5,z6])],[(0,[z47,z2,z3,z81,z4,z5,z6]),(0,[z47,z1,z2,z235,z4,z5,z6]),(0,[z1,z2,z86,z3,z4,z5,z168]),(0,[z1,z2,z657,z3,z4,z5,z6]),(0,[z1,z2,z3,z658,z4,z5,z6]),(0,[z1,z2,z659,z3,z4,z5,z6]),(0,[z660,z1,z2,z3,z4,z5,z6])],[(0,[z33,z87,z2,z3,z4,z5,z6]),(0,[z1,z30,z3,z18,z4,z5,z6]),(0,[z1,z661,z2,z3,z4,z5,z6])],[(0,[z1,z9,z2,z126,z3,z4,z5]),(0,[z1,z2,z662,z3,z4,z5,z6]),(0,[z99,z1,z2,z3,z15,z5,z6]),(0,[z1,z663,z2,z3,z4,z5,z6]),(1,[z1,z2,z48,z36,z5,z6]),(0,[z1,z2,z235,z4,z36,z5,z6]),(1,[z1,z79,z2,z4,z5,z124]),(0,[z1,z2,z313,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z664,z6])],[(0,[z1,z2,z3,z4,z5,z6,z665]),(0,[z101,z1,z2,z82,z4,z5,z6]),(0,[z1,z30,z2,z2,z3,z4,z5]),(0,[z1,z79,z2,z4,z5,z98,z6]),(0,[z666,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z88,z4,z5,z607])],[(0,[z667,z1,z2,z3,z4,z5,z6]),(0,[z1,z668,z79,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z669,z6]),(0,[z1,z2,z3,z12,z5,z6,z66]),(1,[z1,z60,z2,z3,z5,z6])],[(0,[z1,z2,z3,z670,z4,z5,z6]),(0,[z1,z125,z2,z3,z4,z5,z6]),(0,[z58,z1,z150,z2,z3,z5,z6]),(0,[z1,z35,z30,z2,z3,z4,z5]),(0,[z1,z9,z9,z2,z3,z4,z5]),(0,[z1,z2,z3,z671,z4,z5,z6]),(1,[z1,z2,z4,z211,z5,z6])],[(0,[z1,z2,z3,z672,z4,z5,z6]),(0,[z1,z9,z2,z3,z4,z5,z26]),(0,[z1,z30,z2,z190,z3,z4,z5]),(0,[z1,z9,z2,z3,z4,z5,z97]),(0,[z1,z2,z3,z673,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z93,z6]),(1,[z1,z2,z3,z4,z5,z607])]],
   [[(0,[z1,z2,z126,z4,z14,z5,z6]),(0,[z1,z2,z3,z674,z4,z5,z6]),(0,[z675,z1,z2,z3,z4,z5,z6]),(0,[z676,z1,z79,z2,z4,z5,z6])],[(0,[z1,z677,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z78,z6]),(0,[z90,z1,z2,z3,z4,z5,z134]),(0,[z90,z1,z2,z3,z4,z5,z135]),(0,[z678,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z679,z3,z4,z5,z6]),(0,[z495,z1,z30,z2,z3,z4,z5]),(0,[z1,z2,z3,z680,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z570,z6]),(1,[z1,z2,z226,z4,z5,z6])],[(0,[z1,z681,z79,z2,z4,z5,z6]),(0,[z1,z79,z2,z4,z61,z5,z6])],[(0,[z1,z2,z682,z3,z4,z5,z6]),(0,[z1,z207,z3,z4,z5,z26,z6]),(0,[z1,z3,z4,z5,z96,z6,z189]),(0,[z1,z2,z4,z14,z5,z6,z189]),(0,[z1,z2,z3,z4,z5,z6,z683])],[(0,[z1,z684,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z107]),(0,[z1,z30,z2,z3,z4,z106,z5]),(1,[z1,z2,z3,z4,z5,z124])],[(0,[z13,z1,z30,z2,z3,z4,z5]),(0,[z87,z1,z2,z3,z4,z29,z6]),(0,[z1,z389,z2,z3,z4,z5,z6]),(0,[z1,z20,z30,z2,z3,z4,z5]),(0,[z1,z30,z2,z3,z4,z5,z209]),(0,[z312,z1,z79,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z685,z6]),(0,[z1,z2,z3,z4,z686,z5,z6]),(0,[z1,z668,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z321]),(0,[z1,z35,z2,z3,z235,z5,z6]),(0,[z1,z31,z2,z4,z14,z5,z6]),(0,[z1,z2,z3,z4,z5,z687,z6]),(0,[z1,z2,z3,z4,z286,z106,z5]),(1,[z1,z30,z3,z4,z5,z189]),(0,[z1,z9,z3,z4,z5,z96,z6]),(0,[z1,z688,z2,z3,z4,z5,z6]),(0,[z1,z689,z2,z3,z4,z5,z6])],[(0,[z13,z40,z2,z3,z4,z5,z6]),(0,[z1,z2,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z690,z6]),(0,[z1,z79,z2,z81,z4,z5,z6]),(0,[z691,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z324]),(0,[z1,z2,z17,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z66]),(0,[z1,z692,z2,z3,z4,z5,z6])]],
   [[(0,[z33,z1,z30,z2,z3,z4,z5]),(0,[z1,z2,z104,z3,z158,z4,z5]),(1,[z1,z207,z3,z4,z26,z6]),(0,[z1,z30,z2,z48,z3,z4,z5]),(0,[z1,z30,z2,z3,z4,z61,z5])],[(0,[z1,z2,z3,z4,z5,z693,z6]),(0,[z1,z2,z3,z4,z5,z694,z6]),(0,[z90,z1,z2,z4,z14,z5,z6]),(0,[z1,z79,z2,z4,z5,z6,z134]),(0,[z1,z2,z3,z4,z5,z321,z6]),(0,[z1,z2,z356,z3,z4,z5,z6]),(0,[z676,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z65,z97]),(0,[z1,z20,z2,z3,z4,z5,z135])],[(0,[z33,z1,z207,z2,z3,z4,z6]),(0,[z1,z695,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z6]),(1,[z1,z2,z3,z169,z5,z6]),(0,[z1,z304,z2,z3,z4,z5,z6]),(0,[z1,z35,z2,z4,z14,z5,z6]),(0,[z1,z2,z3,z633,z4,z5,z6])],[(0,[z1,z681,z2,z3,z4,z5,z6]),(0,[z1,z696,z2,z3,z4,z5,z6]),(0,[z1,z697,z2,z3,z4,z5,z6])],[(1,[z1,z346,z2,z3,z5,z6]),(0,[z58,z1,z110,z2,z3,z5,z6]),(0,[z1,z79,z50,z2,z4,z5,z6]),(0,[z1,z2,z698,z3,z4,z5,z6]),(0,[z1,z30,z2,z3,z235,z4,z5]),(0,[z1,z46,z79,z2,z4,z5,z6]),(0,[z1,z2,z3,z111,z5,z80,z6])],[(0,[z699,z1,z2,z3,z4,z5,z6]),(1,[z85,z2,z86,z4,z5,z6]),(0,[z1,z30,z2,z3,z4,z15,z5]),(0,[z58,z1,z30,z2,z3,z4,z5]),(0,[z1,z2,z700,z3,z4,z5,z6]),(0,[z1,z79,z35,z2,z4,z5,z6]),(0,[z1,z2,z190,z4,z14,z5,z6]),(0,[z1,z2,z3,z88,z4,z80,z6]),(0,[z1,z2,z701,z3,z4,z5,z6])],[(0,[z312,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z702,z4,z5,z6]),(0,[z1,z2,z3,z4,z703,z5,z6]),(0,[z1,z704,z2,z3,z4,z5,z6]),(0,[z1,z2,z705,z3,z4,z5,z6]),(0,[z1,z2,z51,z3,z4,z5,z135]),(0,[z1,z2,z3,z4,z5,z209,z97])],[(0,[z1,z79,z2,z18,z4,z5,z6]),(0,[z1,z2,z578,z3,z4,z5,z6]),(0,[z1,z79,z2,z3,z4,z5,z124]),(0,[z1,z2,z706,z3,z4,z5,z6]),(0,[z1,z60,z2,z3,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(1,[z2,z3,z707,z5,z6]),(0,[z1,z215,z4,z187,z5,z6]),(0,[z1,z708,z2,z3,z4,z5]),(0,[z1,z79,z709,z2,z4,z5]),(0,[z1,z668,z466,z4,z5,z6]),(0,[z1,z2,z710,z4,z5,z6])],[(0,[z711,z1,z2,z3,z4,z5]),(0,[z1,z712,z215,z3,z4,z5]),(0,[z1,z9,z2,z4,z187,z5]),(0,[z89,z1,z2,z4,z5,z95]),(0,[z1,z2,z3,z4,z5,z713]),(0,[z1,z30,z3,z4,z192,z5])],[(0,[z1,z2,z714,z4,z5,z6]),(0,[z1,z715,z2,z3,z4,z5]),(0,[z1,z215,z3,z177,z5,z6]),(0,[z1,z9,z2,z4,z59,z5])],[(0,[z1,z716,z2,z4,z5,z6]),(0,[z1,z79,z2,z4,z137,z6])],[(0,[z666,z1,z2,z4,z5,z97])],[(0,[z1,z2,z3,z4,z5,z717]),(0,[z1,z2,z3,z4,z718,z6]),(0,[z1,z150,z30,z3,z18,z5]),(0,[z1,z2,z4,z325,z211,z6]),(0,[z1,z2,z719,z3,z4,z5]),(0,[z1,z720,z3,z4,z5,z6])],[(0,[z13,z7,z126,z4,z5,z6]),(0,[z1,z721,z2,z3,z4,z5]),(0,[z1,z2,z3,z722,z5,z6]),(0,[z1,z79,z30,z2,z4,z98]),(0,[z1,z9,z723,z2,z4,z5])],[(0,[z1,z3,z4,z106,z200,z6]),(0,[z1,z2,z724,z4,z5,z6]),(0,[z1,z30,z2,z4,z175,z5]),(0,[z1,z79,z725,z2,z4,z5]),(0,[z1,z2,z4,z14,z5,z411])],[(0,[z1,z726,z2,z4,z5,z6]),(0,[z1,z79,z2,z4,z5,z727]),(0,[z1,z2,z88,z111,z14,z6])],[(0,[z47,z1,z2,z4,z5,z124]),(0,[z1,z30,z3,z8,z4,z5]),(0,[z1,z2,z3,z4,z5,z728])],[(0,[z1,z2,z3,z4,z729,z6]),(0,[z33,z1,z215,z3,z4,z6]),(0,[z1,z287,z2,z4,z5,z135])],[(0,[z1,z9,z554,z2,z3,z5]),(0,[z1,z2,z3,z4,z5,z730]),(0,[z1,z2,z3,z731,z4,z6]),(0,[z238,z1,z2,z3,z4,z566]),(0,[z1,z9,z2,z732,z4,z5])],[(0,[z1,z2,z3,z4,z5,z733]),(0,[z1,z2,z3,z4,z5,z734]),(0,[z1,z2,z4,z735,z5,z6]),(0,[z1,z79,z2,z12,z5,z66]),(0,[z1,z287,z2,z4,z5,z384])],[(0,[z1,z2,z4,z736,z5,z6]),(0,[z1,z2,z3,z4,z5,z737]),(0,[z1,z30,z2,z738,z4,z5])],[(0,[z1,z739,z2,z4,z5,z6]),(0,[z1,z9,z740,z2,z3,z5])],[(0,[z1,z346,z30,z2,z3,z5]),(0,[z1,z2,z4,z741,z5,z6]),(0,[z1,z20,z2,z169,z5,z6]),(0,[z1,z79,z30,z2,z88,z4]),(0,[z1,z2,z235,z742,z5,z6]),(0,[z1,z2,z3,z351,z5,z66])]],
   [[(0,[z1,z2,z4,z5,z743,z6]),(0,[z1,z2,z3,z4,z5,z744])],[(0,[z99,z212,z3,z15,z5,z6]),(0,[z1,z2,z3,z4,z5,z745]),(0,[z1,z3,z18,z5,z547,z6]),(0,[z1,z30,z241,z3,z4,z5])],[(0,[z1,z2,z4,z14,z62,z6]),(0,[z2,z4,z14,z5,z159,z6]),(0,[z1,z2,z48,z36,z5,z6]),(0,[z1,z79,z2,z4,z5,z240]),(0,[z1,z2,z4,z746,z5,z6])],[(0,[z13,z125,z126,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z747]),(0,[z1,z30,z2,z498,z4,z5]),(0,[z1,z79,z748,z2,z4,z5]),(0,[z1,z153,z186,z3,z4,z5])],[(0,[z13,z3,z4,z132,z5,z6]),(0,[z1,z31,z3,z4,z106,z6]),(0,[z1,z60,z2,z3,z5,z6]),(0,[z1,z110,z2,z462,z4,z6]),(0,[z1,z2,z749,z4,z5,z6])],[(0,[z1,z79,z131,z2,z4,z6]),(0,[z1,z2,z3,z4,z750,z6]),(0,[z1,z751,z2,z4,z5,z6]),(0,[z251,z79,z2,z4,z5,z6]),(0,[z1,z2,z4,z211,z5,z6])],[(0,[z1,z2,z3,z4,z5,z752]),(0,[z1,z2,z753,z4,z5,z6])],[(0,[z33,z215,z3,z4,z5,z6]),(0,[z1,z9,z2,z276,z4,z5]),(0,[z1,z2,z754,z3,z4,z5])],[(0,[z1,z2,z755,z4,z5,z6]),(0,[z1,z2,z48,z686,z5,z6]),(0,[z1,z2,z3,z4,z756,z5]),(0,[z1,z9,z50,z158,z4,z5]),(0,[z1,z79,z2,z169,z5,z6]),(0,[z1,z30,z18,z4,z54,z5]),(0,[z1,z2,z4,z5,z757,z6]),(0,[z1,z9,z2,z52,z4,z5]),(0,[z1,z2,z226,z4,z5,z6]),(0,[z1,z681,z313,z4,z5,z6]),(0,[z1,z2,z758,z4,z5,z6])],[(0,[z1,z2,z3,z5,z759,z6]),(0,[z1,z2,z4,z760,z5,z6]),(0,[z1,z2,z3,z396,z49,z4]),(0,[z1,z3,z4,z5,z761,z6]),(0,[z1,z2,z3,z299,z5,z66]),(0,[z1,z258,z2,z4,z14,z5])],[(0,[z33,z2,z4,z187,z78,z6]),(0,[z1,z2,z4,z5,z762,z6])],[(0,[z1,z2,z3,z4,z5,z763]),(0,[z129,z1,z2,z3,z284,z5]),(0,[z1,z2,z3,z4,z5,z124]),(0,[z1,z2,z4,z5,z135,z494]),(0,[z1,z764,z3,z4,z5,z6])],[(0,[z33,z2,z3,z177,z78,z6]),(0,[z1,z150,z18,z54,z5,z6])],[(0,[z1,z2,z3,z4,z765,z6]),(0,[z1,z766,z2,z3,z4,z5]),(0,[z1,z2,z4,z5,z65,z95]),(0,[z1,z2,z3,z4,z5,z321]),(0,[z1,z2,z4,z14,z5,z335]),(0,[z1,z2,z3,z4,z5,z767]),(0,[z1,z2,z88,z211,z111,z6])],[(0,[z1,z2,z4,z14,z5,z480]),(0,[z1,z2,z768,z4,z5,z6]),(0,[z1,z77,z30,z2,z4,z5]),(0,[z1,z79,z2,z5,z25,z6]),(0,[z1,z79,z708,z2,z4,z5]),(0,[z1,z38,z138,z2,z4,z6]),(0,[z1,z2,z4,z242,z380,z209])],[(0,[z1,z35,z3,z361,z10,z5]),(0,[z1,z130,z2,z3,z400,z5])]],
   [[],[(0,[z1,z769,z2,z3,z5,z6]),(0,[z1,z2,z3,z770,z5,z6])],[(0,[z1,z437,z2,z36,z5,z6]),(0,[z1,z30,z2,z3,z4,z325]),(0,[z1,z2,z4,z14,z19,z6])],[(0,[z1,z2,z396,z4,z14,z6]),(0,[z1,z2,z82,z318,z5,z6])],[(0,[z1,z9,z3,z8,z4,z5]),(0,[z101,z1,z57,z4,z5,z324]),(0,[z1,z35,z467,z3,z5,z6]),(0,[z1,z9,z60,z2,z3,z5]),(0,[z162,z1,z2,z3,z291,z5])],[],[(0,[z1,z2,z276,z4,z5,z6]),(0,[z1,z2,z4,z771,z5,z6])],[(0,[z1,z3,z4,z5,z772,z6]),(0,[z1,z2,z48,z325,z36,z6]),(0,[z1,z79,z2,z4,z5,z773]),(1,[z1,z2,z4,z5,z774])],[(0,[z7,z1,z122,z2,z4,z6]),(0,[z1,z79,z212,z4,z5,z6]),(0,[z1,z775,z2,z3,z4,z5]),(0,[z1,z2,z3,z776,z5,z6]),(0,[z1,z2,z17,z4,z5,z6]),(0,[z251,z2,z4,z175,z5,z6]),(0,[z1,z777,z2,z4,z5,z6])],[(0,[z101,z1,z4,z502,z5,z6]),(0,[z1,z2,z3,z778,z5,z6]),(0,[z1,z35,z30,z3,z290,z5]),(0,[z1,z287,z30,z2,z4,z5])],[(0,[z1,z779,z2,z3,z5,z6]),(0,[z1,z3,z18,z596,z5,z6]),(0,[z1,z780,z2,z3,z4,z5]),(0,[z1,z781,z2,z4,z5,z6]),(0,[z2,z3,z4,z782,z78,z6]),(0,[z1,z2,z4,z783,z5,z6]),(0,[z1,z294,z2,z4,z175,z5])],[(0,[z1,z2,z3,z4,z5,z784])],[(0,[z1,z35,z3,z4,z5,z446]),(0,[z85,z2,z86,z4,z5,z168]),(0,[z1,z2,z4,z5,z321,z97]),(0,[z1,z9,z2,z226,z4,z5])],[(0,[z1,z2,z785,z4,z5,z6]),(0,[z1,z2,z3,z291,z5,z6])],[(0,[z1,z2,z786,z4,z5,z6]),(0,[z1,z787,z3,z4,z5,z6]),(0,[z33,z2,z3,z4,z78,z6]),(0,[z320,z1,z3,z4,z417,z5]),(1,[z1,z788,z4,z5,z6]),(0,[z1,z30,z3,z4,z5,z410]),(0,[z1,z9,z2,z498,z4,z5]),(0,[z22,z399,z2,z3,z4,z5]),(0,[z1,z2,z789,z4,z5,z6])],[(0,[z2,z86,z790,z4,z5,z6]),(0,[z1,z79,z2,z4,z5,z315]),(0,[z1,z50,z313,z4,z5,z6]),(0,[z1,z2,z3,z791,z5,z6]),(0,[z1,z2,z190,z4,z211,z6])]],
   [[(0,[z1,z792,z2,z3,z5,z6]),(0,[z1,z2,z793,z4,z5,z6]),(0,[z151,z1,z30,z3,z4,z5]),(0,[z1,z2,z4,z794,z5,z6])],[(0,[z1,z2,z4,z795,z5,z6]),(0,[z1,z110,z2,z3,z532,z6]),(0,[z1,z79,z30,z2,z4,z14])],[(0,[z1,z79,z2,z4,z310,z6]),(0,[z89,z199,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z69])],[(0,[z1,z2,z796,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z797]),(0,[z1,z2,z3,z4,z5,z798])],[(0,[z1,z2,z3,z799,z5,z6]),(0,[z1,z212,z30,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z800]),(0,[z101,z1,z788,z4,z5,z6]),(0,[z162,z1,z2,z3,z61,z291])],[(0,[z85,z1,z2,z4,z5,z182]),(0,[z1,z2,z3,z4,z5,z801]),(0,[z1,z294,z2,z498,z4,z5])],[(0,[z1,z554,z30,z2,z3,z5]),(0,[z47,z2,z81,z4,z5,z6]),(0,[z1,z2,z173,z4,z5,z6]),(0,[z1,z9,z2,z102,z4,z5]),(0,[z1,z42,z2,z173,z4,z5]),(0,[z1,z298,z30,z2,z3,z5]),(0,[z1,z9,z2,z4,z802,z5]),(0,[z1,z79,z110,z2,z318,z6]),(0,[z1,z79,z60,z2,z5,z6])],[(0,[z1,z2,z102,z49,z4,z5]),(0,[z803,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z804,z6]),(0,[z1,z805,z2,z4,z5,z6]),(0,[z1,z79,z806,z4,z5,z6])],[(0,[z1,z2,z807,z4,z5,z6]),(0,[z1,z808,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z809]),(0,[z1,z2,z810,z4,z5,z6])],[(0,[z13,z122,z3,z4,z5,z6]),(0,[z811,z1,z2,z4,z5,z6]),(0,[z1,z806,z3,z4,z5,z6]),(0,[z183,z2,z3,z4,z5,z103]),(0,[z1,z2,z812,z4,z5,z6])],[(0,[z1,z2,z813,z4,z5,z6])],[(0,[z1,z31,z276,z4,z106,z6]),(0,[z1,z30,z3,z4,z5,z332]),(0,[z1,z2,z4,z5,z814,z6])],[(0,[z1,z815,z2,z4,z5,z6]),(0,[z1,z9,z2,z3,z4,z325])],[(0,[z1,z816,z2,z3,z4,z5]),(0,[z817,z1,z2,z3,z4,z5]),(0,[z1,z79,z602,z2,z4,z6]),(0,[z1,z2,z4,z14,z5,z247]),(0,[z1,z79,z2,z4,z14,z384]),(0,[z1,z2,z3,z278,z5,z66])],[(0,[z1,z2,z3,z4,z5,z818]),(0,[z1,z2,z819,z4,z5,z6])]],
   [[(0,[z1,z30,z50,z158,z4,z5]),(0,[z1,z2,z3,z820,z5,z6])],[(0,[z85,z2,z4,z176,z5,z6]),(0,[z1,z2,z3,z4,z5,z821]),(0,[z1,z2,z3,z4,z5,z822])],[(0,[z1,z30,z2,z3,z383,z5]),(0,[z1,z30,z823,z2,z4,z5]),(0,[z1,z79,z110,z2,z4,z6]),(0,[z1,z2,z3,z5,z824,z6])],[(0,[z99,z119,z2,z3,z15,z6]),(0,[z1,z2,z825,z4,z5,z6]),(0,[z1,z79,z35,z110,z2,z6]),(1,[z1,z708,z2,z4,z5])],[(0,[z101,z1,z2,z169,z5,z6]),(0,[z1,z2,z3,z4,z5,z826]),(0,[z1,z452,z2,z3,z4,z305]),(0,[z1,z2,z3,z4,z827,z209]),(0,[z1,z2,z3,z4,z827,z5])],[(0,[z1,z828,z3,z4,z5,z6]),(0,[z1,z823,z2,z4,z5,z6]),(0,[z1,z2,z4,z829,z5,z6]),(0,[z830,z1,z2,z4,z5,z6])],[(0,[z1,z79,z30,z18,z4,z5]),(0,[z1,z110,z2,z3,z191,z6])],[(0,[z2,z3,z4,z5,z159,z6]),(0,[z2,z790,z81,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z831]),(0,[z1,z832,z2,z3,z5,z6]),(0,[z1,z138,z50,z2,z4,z6]),(0,[z1,z2,z833,z3,z5,z6]),(0,[z1,z2,z834,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z835]),(0,[z251,z2,z3,z5,z25,z6]),(0,[z1,z79,z2,z836,z5,z6])],[(0,[z1,z122,z9,z2,z3,z4]),(0,[z1,z30,z3,z4,z417,z5]),(0,[z1,z9,z777,z2,z4,z5]),(0,[z837,z1,z2,z4,z5,z6]),(0,[z1,z20,z2,z633,z4,z5]),(0,[z1,z20,z138,z2,z4,z6]),(0,[z1,z79,z2,z838,z5,z6]),(0,[z1,z2,z4,z167,z5,z6])],[(0,[z99,z2,z308,z15,z5,z6]),(0,[z320,z1,z77,z2,z4,z5]),(0,[z1,z2,z4,z36,z5,z124])],[(0,[z1,z2,z3,z839,z5,z6])],[(0,[z1,z2,z3,z840,z5,z6]),(0,[z1,z123,z2,z4,z14,z5]),(0,[z294,z2,z3,z4,z5,z159]),(0,[z1,z2,z4,z841,z5,z6]),(0,[z1,z2,z3,z4,z5,z842]),(0,[z1,z2,z3,z4,z843,z6]),(0,[z1,z2,z3,z88,z111,z607])],[(0,[z1,z122,z2,z4,z14,z6]),(0,[z1,z2,z4,z844,z5,z6]),(0,[z1,z845,z3,z4,z5,z6]),(0,[z1,z79,z9,z2,z4,z5]),(0,[z1,z846,z30,z2,z4,z5]),(0,[z1,z2,z82,z742,z5,z6]),(0,[z1,z2,z3,z88,z385,z6])],[(0,[z1,z2,z3,z847,z5,z6]),(0,[z1,z848,z2,z4,z5,z6]),(0,[z1,z30,z292,z4,z5,z189]),(0,[z1,z2,z3,z849,z4,z5]),(0,[z162,z1,z2,z4,z61,z167])],[(0,[z1,z2,z3,z4,z5,z850]),(0,[z1,z9,z119,z2,z3,z4]),(0,[z1,z79,z2,z396,z4,z6]),(0,[z1,z851,z2,z4,z5,z6]),(0,[z1,z79,z2,z4,z286,z5]),(0,[z1,z2,z4,z5,z380,z6])],[(0,[z1,z125,z346,z2,z3,z5]),(0,[z1,z852,z3,z4,z5,z6]),(0,[z1,z853,z2,z4,z5,z6]),(0,[z1,z2,z4,z286,z854,z5]),(0,[z1,z30,z74,z3,z4,z5])]],
   [[(0,[z1,z2,z3,z4,z5,z170]),(0,[z2,z3,z4,z855,z5,z6]),(0,[z1,z138,z2,z4,z14,z6]),(0,[z1,z110,z2,z462,z80,z6])],[(0,[z13,z33,z207,z3,z4,z6]),(0,[z1,z2,z856,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z857]),(0,[z1,z2,z858,z4,z5,z6]),(0,[z1,z79,z138,z2,z4,z6]),(0,[z2,z3,z4,z5,z6,z859]),(0,[z1,z2,z190,z4,z860,z6]),(0,[z1,z2,z3,z4,z827,z242])],[(0,[z1,z2,z4,z5,z861,z6]),(0,[z1,z2,z862,z4,z5,z6]),(0,[z863,z1,z2,z3,z4,z5])],[(0,[z1,z30,z2,z3,z4,z5]),(0,[z864,z1,z215,z3,z4,z5]),(0,[z1,z2,z3,z4,z83,z209]),(0,[z1,z2,z865,z4,z5,z6])],[(0,[z1,z2,z396,z4,z866,z6]),(0,[z1,z867,z2,z4,z5,z6]),(0,[z1,z3,z4,z106,z804,z6]),(0,[z1,z30,z2,z226,z4,z5])],[(0,[z1,z79,z258,z2,z4,z5]),(0,[z1,z79,z186,z4,z5,z6]),(0,[z1,z79,z2,z4,z242,z209])],[(0,[z1,z9,z2,z3,z4,z868]),(0,[z1,z2,z52,z4,z242,z209])],[(0,[z1,z215,z3,z4,z5,z6]),(0,[z85,z2,z4,z5,z6,z390]),(0,[z1,z30,z595,z3,z4,z5]),(0,[z1,z9,z3,z4,z5,z332]),(0,[z1,z2,z3,z111,z5,z607])],[(0,[z1,z2,z3,z5,z869,z6]),(0,[z1,z2,z870,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z652]),(0,[z2,z3,z4,z5,z6,z871]),(0,[z1,z79,z2,z4,z98,z384]),(0,[z1,z2,z4,z5,z872,z6])],[(0,[z1,z554,z131,z2,z3,z6]),(0,[z33,z234,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z873]),(0,[z1,z2,z3,z4,z5,z874]),(0,[z1,z2,z4,z14,z5,z107]),(0,[z1,z2,z3,z88,z538,z6]),(0,[z1,z2,z3,z4,z5,z875]),(0,[z1,z3,z18,z876,z5,z6]),(0,[z1,z709,z2,z3,z4,z5])],[(0,[z1,z3,z877,z4,z5,z6]),(0,[z1,z30,z2,z3,z878,z5]),(0,[z1,z2,z3,z4,z5,z879]),(0,[z1,z2,z3,z4,z880,z6]),(1,[z1,z2,z3,z4,z827])],[(0,[z1,z2,z4,z881,z5,z6]),(0,[z1,z882,z2,z3,z5,z6]),(0,[z1,z9,z287,z2,z4,z5])],[(0,[z1,z2,z3,z4,z883,z6]),(0,[z1,z2,z884,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z885]),(0,[z1,z2,z3,z5,z886,z6]),(0,[z1,z2,z887,z4,z5,z6]),(0,[z1,z9,z2,z3,z383,z5]),(0,[z1,z9,z2,z888,z4,z5])],[(0,[z889,z1,z2,z3,z4,z5]),(0,[z1,z2,z4,z890,z5,z6]),(0,[z1,z2,z4,z5,z891,z6]),(0,[z1,z2,z82,z4,z5,z124]),(0,[z1,z91,z2,z4,z14,z6]),(0,[z1,z2,z462,z4,z5,z892])],[(0,[z1,z2,z893,z4,z5,z6]),(0,[z1,z30,z2,z102,z4,z5]),(0,[z1,z207,z498,z4,z26,z6]),(0,[z495,z1,z2,z292,z4,z5]),(0,[z1,z79,z110,z2,z4,z124]),(0,[z1,z894,z2,z4,z5,z6])]],
   [[(0,[z7,z1,z125,z2,z4,z5])],[(0,[z1,z30,z612,z3,z4,z5]),(0,[z1,z895,z3,z4,z5,z6]),(0,[z1,z896,z2,z3,z4,z5]),(0,[z1,z3,z4,z5,z332,z335])],[(0,[z1,z2,z897,z4,z5,z6]),(0,[z1,z2,z4,z5,z135,z124])],[(0,[z1,z122,z2,z314,z4,z6]),(0,[z1,z2,z3,z4,z898,z6]),(0,[z33,z492,z2,z3,z4,z6]),(0,[z1,z9,z3,z4,z417,z5]),(0,[z1,z2,z82,z500,z5,z6]),(0,[z1,z35,z3,z4,z361,z5]),(0,[z1,z2,z3,z260,z5,z65]),(0,[z1,z2,z3,z4,z5,z411])],[(0,[z1,z212,z119,z3,z4,z6]),(0,[z1,z2,z356,z4,z5,z321]),(0,[z1,z207,z3,z4,z69,z26]),(0,[z1,z2,z4,z286,z14,z5]),(0,[z1,z899,z2,z4,z5,z6])],[(0,[z1,z2,z4,z900,z5,z6]),(1,[z2,z790,z4,z5,z6]),(0,[z99,z2,z431,z15,z5,z6]),(0,[z1,z9,z229,z3,z4,z5]),(0,[z1,z164,z2,z3,z4,z194]),(0,[z1,z79,z689,z2,z4,z6]),(0,[z1,z60,z2,z167,z5,z6])],[(0,[z1,z79,z2,z4,z541,z6]),(0,[z101,z1,z57,z4,z5,z321]),(0,[z1,z31,z3,z4,z106,z170]),(0,[z1,z30,z2,z3,z840,z5])],[],[(0,[z1,z2,z3,z4,z901,z5]),(0,[z1,z2,z104,z3,z4,z5])],[(0,[z1,z30,z131,z2,z3,z4]),(0,[z1,z2,z3,z902,z5,z6]),(0,[z1,z2,z903,z4,z5,z6]),(0,[z1,z2,z88,z810,z4,z6])],[(0,[z1,z904,z2,z3,z4,z5]),(0,[z1,z110,z2,z3,z5,z607])],[(0,[z1,z2,z3,z4,z5,z446]),(0,[z13,z1,z554,z3,z5,z6]),(0,[z47,z1,z2,z4,z5,z352]),(0,[z1,z2,z3,z4,z905,z5]),(0,[z2,z3,z707,z15,z5,z6]),(0,[z1,z2,z3,z4,z5,z906]),(0,[z58,z2,z3,z475,z5,z6]),(0,[z545,z2,z3,z4,z5,z103]),(0,[z1,z30,z2,z4,z5,z907]),(0,[z1,z20,z2,z4,z5,z338]),(0,[z1,z79,z2,z4,z574,z6])],[(0,[z1,z2,z3,z908,z5,z6]),(0,[z1,z3,z8,z49,z4,z5]),(0,[z1,z2,z3,z4,z909,z6])],[(0,[z1,z2,z910,z396,z4,z6]),(0,[z1,z30,z2,z4,z5,z93]),(0,[z1,z79,z2,z4,z350,z6])],[(0,[z1,z9,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z911]),(0,[z1,z30,z3,z4,z5,z582]),(0,[z1,z2,z292,z4,z5,z66])],[(0,[z341,z2,z81,z4,z5,z6]),(0,[z1,z79,z2,z4,z5,z414]),(0,[z1,z3,z4,z5,z912,z6]),(0,[z676,z1,z2,z4,z5,z384]),(0,[z1,z2,z4,z913,z5,z6])]],
   [[(0,[z1,z554,z2,z14,z5,z6]),(0,[z53,z1,z35,z3,z5,z6]),(0,[z47,z2,z371,z4,z5,z6]),(0,[z1,z298,z2,z14,z5,z6]),(0,[z1,z35,z30,z3,z235,z5])],[(0,[z1,z914,z2,z3,z4,z5]),(0,[z1,z2,z915,z3,z4,z5]),(0,[z1,z9,z150,z3,z18,z5])],[(0,[z1,z2,z4,z916,z5,z6]),(0,[z1,z2,z917,z4,z5,z6]),(0,[z1,z918,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z919]),(0,[z1,z79,z2,z383,z5,z6]),(0,[z1,z150,z3,z18,z5,z6]),(0,[z1,z79,z2,z4,z5,z920]),(0,[z1,z921,z2,z4,z5,z6])],[(0,[z1,z346,z131,z2,z3,z6]),(0,[z90,z2,z3,z4,z5,z922]),(0,[z1,z2,z3,z4,z923,z6]),(0,[z1,z3,z18,z4,z924,z5]),(0,[z925,z1,z3,z4,z5,z6])],[(0,[z1,z926,z2,z3,z4,z5])],[(0,[z1,z2,z927,z4,z5,z6]),(0,[z99,z2,z3,z15,z5,z414]),(0,[z1,z130,z2,z3,z703,z5]),(1,[z1,z3,z876,z5,z6]),(0,[z1,z294,z2,z3,z4,z5]),(0,[z1,z181,z4,z520,z5,z6]),(0,[z1,z2,z3,z88,z111,z6])],[(0,[z1,z2,z3,z4,z928,z5]),(0,[z1,z2,z929,z4,z5,z6]),(0,[z1,z150,z3,z5,z582,z6]),(0,[z1,z9,z309,z3,z4,z5])],[(0,[z99,z1,z79,z110,z2,z6]),(0,[z1,z2,z3,z4,z5,z930])],[(0,[z1,z2,z931,z4,z5,z6]),(0,[z1,z2,z4,z932,z5,z6]),(0,[z1,z933,z2,z3,z4,z6]),(0,[z1,z2,z934,z4,z5,z6]),(0,[z1,z207,z389,z3,z26,z6])],[(0,[z1,z935,z30,z2,z4,z5]),(0,[z1,z2,z4,z211,z5,z411])],[(0,[z1,z2,z3,z4,z5,z936])],[(0,[z320,z1,z2,z3,z4,z5]),(0,[z1,z186,z3,z4,z5,z103]),(0,[z1,z2,z4,z14,z5,z240]),(0,[z1,z130,z2,z3,z5,z824])],[(0,[z1,z2,z3,z4,z5,z352]),(0,[z101,z1,z542,z4,z5,z6]),(0,[z101,z1,z138,z2,z4,z6]),(0,[z56,z1,z2,z356,z4,z5]),(0,[z1,z2,z3,z4,z325,z6]),(0,[z1,z2,z226,z4,z5,z411])],[(0,[z90,z2,z3,z4,z5,z134]),(0,[z1,z30,z4,z14,z5,z189])],[(0,[z58,z704,z2,z3,z5,z6]),(0,[z90,z1,z2,z4,z5,z95]),(0,[z251,z2,z4,z14,z5,z6]),(0,[z64,z1,z110,z2,z3,z6]),(0,[z1,z2,z3,z478,z5,z66])]],
   [[(0,[z1,z20,z2,z4,z5,z693]),(0,[z1,z3,z4,z756,z417,z5]),(0,[z101,z1,z30,z57,z4,z5]),(0,[z1,z79,z2,z4,z5,z182]),(0,[z1,z79,z2,z4,z5,z937]),(0,[z1,z2,z4,z59,z5,z66]),(0,[z1,z2,z4,z5,z938,z6])],[(0,[z1,z2,z498,z4,z5,z6]),(0,[z162,z1,z2,z3,z4,z827])],[(0,[z1,z42,z2,z4,z14,z5]),(0,[z1,z2,z4,z5,z6,z939]),(0,[z1,z30,z3,z18,z4,z5]),(0,[z1,z2,z167,z291,z5,z6])],[(0,[z1,z940,z2,z3,z5,z6]),(0,[z1,z941,z2,z3,z5,z6]),(0,[z1,z942,z2,z4,z5,z6])],[(0,[z33,z2,z3,z4,z32,z6]),(0,[z40,z1,z122,z3,z4,z6]),(0,[z1,z9,z131,z2,z3,z4]),(0,[z1,z943,z3,z4,z5,z6]),(0,[z1,z30,z2,z825,z4,z5])],[(0,[z1,z2,z3,z4,z944,z6]),(0,[z1,z79,z2,z810,z4,z6]),(0,[z1,z2,z3,z4,z945,z5])],[(0,[z1,z2,z3,z49,z4,z5]),(0,[z1,z186,z3,z4,z5,z6]),(0,[z1,z79,z2,z4,z211,z6])],[(0,[z1,z2,z473,z4,z14,z6]),(0,[z1,z3,z8,z4,z5,z946]),(0,[z33,z215,z3,z4,z78,z6]),(0,[z947,z2,z3,z4,z5,z6]),(0,[z162,z1,z60,z2,z3,z61])],[(0,[z1,z2,z4,z948,z5,z6]),(0,[z1,z2,z308,z4,z5,z107]),(0,[z1,z949,z2,z3,z4,z5]),(0,[z1,z2,z356,z4,z5,z6]),(0,[z1,z79,z150,z18,z5,z6]),(0,[z1,z9,z2,z4,z5,z93])],[(0,[z13,z126,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z950]),(0,[z101,z1,z57,z4,z5,z6]),(0,[z1,z35,z30,z3,z36,z5]),(0,[z1,z951,z2,z3,z4,z5]),(0,[z1,z2,z952,z4,z5,z6])],[(0,[z1,z346,z2,z14,z5,z6]),(0,[z1,z30,z539,z3,z4,z5]),(0,[z1,z215,z77,z4,z5,z6]),(0,[z2,z3,z4,z5,z953,z6]),(0,[z1,z954,z2,z3,z4,z5])],[(0,[z1,z2,z3,z955,z5,z6]),(0,[z1,z79,z2,z4,z127,z6]),(0,[z1,z2,z351,z36,z5,z6]),(0,[z1,z2,z313,z4,z5,z124]),(0,[z1,z956,z2,z4,z5,z6])],[(0,[z1,z2,z4,z957,z5,z6]),(0,[z1,z30,z3,z4,z5,z570]),(0,[z1,z30,z181,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z958])],[(0,[z1,z2,z3,z959,z5,z6]),(0,[z1,z2,z3,z960,z5,z6]),(0,[z1,z4,z187,z417,z5,z6])],[(0,[z1,z2,z961,z4,z5,z6]),(0,[z1,z138,z2,z4,z6,z97])]],
   [[(0,[z1,z2,z226,z88,z111,z6])],[(0,[z1,z2,z962,z3,z5,z6]),(0,[z1,z963,z2,z3,z4,z5]),(0,[z1,z35,z546,z3,z5,z6])],[(0,[z1,z30,z218,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z964]),(0,[z1,z965,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z966])],[(0,[z1,z2,z3,z5,z967,z6]),(0,[z1,z2,z968,z3,z4,z5]),(0,[z1,z30,z2,z308,z4,z5]),(0,[z1,z2,z177,z14,z5,z6]),(0,[z221,z277,z2,z3,z4,z5]),(0,[z1,z153,z2,z3,z400,z5]),(0,[z1,z9,z2,z4,z5,z380])],[(0,[z1,z2,z3,z969,z5,z6]),(0,[z1,z2,z4,z970,z5,z6]),(0,[z1,z2,z971,z4,z5,z6]),(0,[z1,z972,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z973]),(0,[z1,z2,z4,z14,z5,z974]),(0,[z1,z2,z3,z4,z827,z6])],[(0,[z1,z975,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z976]),(0,[z977,z2,z3,z4,z5,z6]),(0,[z1,z2,z978,z4,z5,z6]),(0,[z1,z2,z329,z36,z5,z6]),(0,[z1,z2,z3,z4,z5,z824])],[(0,[z1,z2,z3,z4,z5,z979]),(0,[z1,z980,z3,z4,z5,z6])],[],[(0,[z1,z2,z981,z4,z5,z6]),(0,[z1,z2,z3,z4,z242,z598]),(0,[z1,z9,z376,z2,z4,z5]),(0,[z1,z2,z982,z4,z361,z5])],[(0,[z1,z110,z2,z3,z443,z6]),(0,[z1,z2,z4,z14,z5,z315]),(0,[z1,z30,z2,z3,z4,z718])],[(0,[z1,z2,z3,z4,z5,z983]),(0,[z1,z619,z30,z3,z4,z5])],[(0,[z1,z30,z2,z114,z4,z5]),(0,[z984,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z111,z880,z6])],[(0,[z1,z30,z2,z173,z4,z5]),(0,[z2,z3,z4,z5,z922,z134]),(0,[z1,z2,z985,z4,z5,z6]),(0,[z1,z377,z30,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z384])],[(0,[z89,z2,z3,z4,z5,z103]),(0,[z1,z150,z17,z18,z5,z6])],[(0,[z40,z30,z41,z3,z4,z5]),(0,[z1,z79,z30,z4,z5,z189]),(0,[z1,z2,z3,z291,z5,z97])],[(0,[z13,z492,z3,z4,z5,z6]),(0,[z1,z79,z986,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z987]),(0,[z99,z2,z3,z396,z15,z6]),(0,[z1,z2,z4,z5,z988,z6]),(0,[z1,z30,z2,z356,z4,z5]),(0,[z198,z1,z4,z5,z570,z6])],[(0,[z1,z2,z4,z14,z423,z6]),(0,[z1,z2,z3,z4,z5,z946]),(0,[z1,z207,z3,z25,z26,z6]),(0,[z1,z2,z4,z386,z5,z97])],[(0,[z1,z2,z3,z989,z5,z6]),(0,[z58,z2,z120,z14,z5,z6]),(0,[z1,z2,z3,z4,z361,z5]),(0,[z1,z79,z9,z2,z4,z98]),(0,[z1,z79,z2,z671,z4,z6])],[],[(0,[z1,z2,z431,z4,z5,z107]),(0,[z1,z990,z2,z3,z4,z5]),(0,[z1,z30,z2,z4,z14,z5]),(0,[z347,z401,z2,z4,z5,z6])],[(0,[z1,z215,z298,z3,z5,z6]),(0,[z1,z2,z3,z556,z111,z6])],[(0,[z1,z2,z235,z517,z5,z6]),(0,[z1,z2,z991,z4,z5,z6]),(0,[z162,z1,z2,z3,z4,z556])],[(0,[z1,z2,z3,z4,z5,z992]),(0,[z1,z79,z130,z110,z2,z6])],[(0,[z1,z993,z3,z4,z5,z6]),(0,[z1,z994,z212,z3,z4,z5]),(0,[z1,z79,z35,z30,z4,z5]),(0,[z1,z30,z2,z3,z4,z995]),(0,[z1,z79,z2,z4,z860,z6])],[(0,[z1,z2,z3,z4,z5,z996]),(0,[z1,z2,z997,z4,z5,z6])],[(0,[z1,z2,z4,z14,z5,z168]),(0,[z1,z716,z119,z2,z4,z6])],[(0,[z1,z2,z3,z4,z5,z998]),(0,[z1,z119,z30,z2,z3,z4]),(0,[z1,z2,z3,z111,z536,z6]),(0,[z1,z999,z2,z3,z4,z5]),(0,[z1,z1000,z2,z4,z5,z6]),(0,[z1,z30,z2,z1001,z4,z5]),(0,[z1,z9,z661,z3,z4,z5]),(0,[z1,z79,z9,z2,z4,z83]),(0,[z1,z79,z9,z2,z88,z4]),(0,[z162,z1,z186,z3,z4,z5])],[(0,[z1,z2,z3,z1002,z5,z6]),(0,[z1,z30,z17,z18,z4,z5]),(0,[z1,z30,z3,z4,z5,z772]),(0,[z1,z2,z3,z284,z5,z66])],[(0,[z1,z2,z3,z4,z1003,z6]),(0,[z1,z30,z3,z4,z5,z335])],[(0,[z1,z9,z2,z308,z4,z5]),(0,[z99,z2,z102,z15,z5,z6]),(0,[z1,z2,z4,z1004,z5,z6]),(0,[z1,z110,z2,z3,z880,z6])],[(0,[z1,z2,z3,z4,z5,z1005]),(0,[z1,z212,z3,z396,z4,z6]),(0,[z1,z2,z3,z12,z5,z824])]],
   [[(0,[z1,z3,z8,z4,z5,z1006]),(0,[z1,z119,z3,z8,z4,z6]),(0,[z1,z287,z60,z2,z5,z6])],[(0,[z1007,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z93,z6]),(0,[z1,z625,z2,z4,z5,z124])],[(0,[z33,z2,z3,z4,z315,z78]),(0,[z1,z150,z18,z14,z5,z6]),(0,[z1,z30,z3,z632,z4,z5]),(0,[z1,z2,z4,z14,z5,z1008]),(0,[z1,z1009,z2,z3,z4,z5])],[(0,[z1,z2,z3,z1010,z5,z6]),(0,[z1,z986,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z860,z6])],[(0,[z13,z122,z126,z3,z4,z6]),(0,[z1,z125,z554,z2,z3,z5]),(0,[z1,z79,z123,z2,z4,z5]),(0,[z1,z46,z2,z318,z5,z6]),(0,[z1,z186,z3,z4,z5,z97])],[(0,[z1,z2,z498,z4,z5,z69])],[(0,[z1,z9,z2,z114,z4,z5]),(0,[z1,z2,z3,z1011,z5,z6]),(0,[z1,z1012,z2,z4,z5,z6]),(0,[z1,z2,z3,z1013,z5,z6])],[(0,[z1,z212,z4,z14,z5,z6]),(0,[z1,z9,z2,z173,z4,z5]),(0,[z1,z30,z2,z3,z169,z5]),(0,[z1014,z1,z2,z3,z4,z5]),(0,[z1,z186,z3,z12,z4,z5])],[(0,[z1,z1015,z3,z4,z5,z6]),(0,[z1,z298,z2,z187,z5,z6]),(0,[z1,z35,z110,z30,z3,z5]),(0,[z251,z207,z2,z3,z4,z6]),(0,[z1,z2,z4,z1016,z5,z6])],[(0,[z1,z376,z2,z4,z5,z6]),(0,[z1,z42,z2,z3,z396,z4]),(0,[z1,z2,z4,z5,z95,z66]),(0,[z1,z79,z2,z88,z4,z607])],[(0,[z1,z2,z1017,z3,z5,z6]),(0,[z1,z2,z4,z5,z1018,z6]),(0,[z1,z77,z9,z2,z4,z5]),(0,[z1,z35,z3,z680,z5,z6]),(0,[z280,z2,z4,z176,z5,z6])],[(0,[z1,z1019,z3,z4,z5,z6]),(0,[z1,z30,z2,z314,z4,z5]),(0,[z90,z152,z2,z3,z4,z5]),(0,[z1,z2,z3,z169,z5,z324]),(0,[z1,z9,z2,z356,z4,z5]),(0,[z1,z419,z30,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z772]),(0,[z1,z30,z2,z4,z5,z380])],[(0,[z1,z1020,z2,z3,z4,z5]),(0,[z1,z1021,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z335])],[(0,[z1,z2,z3,z4,z5,z480]),(0,[z1,z30,z333,z3,z4,z5]),(0,[z1,z2,z3,z4,z1022,z6])],[(0,[z1,z2,z1023,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1024]),(0,[z1025,z1,z2,z4,z5,z6]),(0,[z1,z79,z1026,z2,z4,z5]),(0,[z1,z79,z2,z88,z4,z124]),(0,[z162,z1,z287,z2,z4,z61])],[(0,[z1,z2,z3,z1027,z4,z5]),(0,[z1,z2,z173,z49,z4,z5]),(0,[z1,z9,z2,z4,z14,z5]),(0,[z1,z620,z30,z3,z4,z5]),(0,[z1,z2,z4,z14,z242,z209])]],
   [[(0,[z569,z1,z35,z3,z5,z6]),(0,[z1,z9,z138,z2,z3,z4]),(0,[z1,z1028,z2,z3,z4,z5])],[(0,[z1,z2,z4,z1029,z5,z6]),(0,[z1,z684,z2,z4,z14,z6]),(0,[z1,z79,z110,z2,z80,z6])],[(0,[z1,z2,z3,z4,z1030,z6]),(0,[z1,z2,z4,z14,z518,z6]),(0,[z1,z3,z4,z5,z804,z6]),(0,[z1,z2,z11,z12,z5,z66])],[(0,[z1,z119,z2,z102,z4,z6]),(0,[z1,z1031,z2,z3,z4,z5]),(0,[z1,z79,z2,z4,z5,z1032])],[(0,[z1,z122,z125,z2,z3,z4]),(0,[z1,z2,z17,z4,z5,z247]),(0,[z1,z2,z1033,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1034]),(0,[z1,z298,z2,z3,z5,z6]),(0,[z251,z389,z2,z3,z5,z6]),(0,[z1,z2,z1035,z3,z4,z5])],[(0,[z1,z35,z3,z290,z5,z6]),(0,[z1,z2,z4,z1036,z5,z6]),(0,[z1,z2,z4,z14,z5,z1037]),(0,[z1,z2,z328,z4,z5,z97])],[(0,[z1,z2,z179,z4,z5,z6]),(0,[z1,z79,z2,z4,z451,z6]),(0,[z1,z9,z3,z4,z5,z772]),(0,[z1,z186,z3,z111,z5,z6])],[(0,[z1,z79,z125,z2,z4,z5]),(0,[z85,z1,z2,z4,z5,z124]),(0,[z1,z2,z292,z4,z5,z65])],[(0,[z1,z2,z4,z54,z5,z6]),(0,[z1,z79,z2,z4,z5,z1038]),(0,[z1,z725,z2,z3,z4,z5]),(0,[z1,z2,z3,z291,z5,z135])],[(0,[z1,z2,z4,z5,z6,z1039]),(0,[z1,z2,z3,z4,z5,z1006]),(0,[z58,z2,z3,z707,z5,z6]),(0,[z1,z2,z3,z4,z5,z1040]),(0,[z1,z79,z2,z4,z5,z607])],[(0,[z1,z2,z3,z4,z5,z1041])],[(0,[z89,z1,z2,z4,z59,z5]),(0,[z1,z740,z2,z3,z5,z6])],[(0,[z99,z1,z35,z30,z3,z5]),(0,[z320,z1,z2,z4,z14,z5]),(0,[z1,z79,z9,z2,z4,z14]),(1,[z1,z2,z4,z860,z6])],[(0,[z85,z531,z2,z4,z5,z6]),(0,[z1,z2,z4,z1042,z5,z6]),(0,[z1,z2,z3,z4,z5,z1043])],[(0,[z1,z2,z104,z4,z5,z97])]],
   [[(0,[z7,z1,z2,z4,z5,z6]),(0,[z2,z1044,z3,z4,z5,z6]),(0,[z1,z2,z292,z4,z290,z5])],[(0,[z162,z1,z2,z3,z4,z61])],[(0,[z1,z2,z4,z5,z6,z95]),(0,[z1,z9,z2,z3,z169,z5]),(0,[z1,z79,z2,z4,z5,z324]),(0,[z1045,z1,z2,z3,z4,z5])],[(0,[z2,z3,z4,z5,z69,z159]),(0,[z1,z2,z738,z4,z5,z6]),(0,[z1,z31,z3,z4,z286,z106]),(0,[z1,z444,z30,z3,z4,z5]),(0,[z1,z2,z4,z1046,z5,z6]),(0,[z1,z79,z1047,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1048,z6]),(0,[z1,z2,z3,z4,z5,z1049]),(0,[z1,z2,z3,z4,z1050,z6]),(0,[z1,z389,z30,z2,z3,z5]),(0,[z1,z2,z4,z854,z5,z6]),(0,[z1,z2,z3,z1051,z4,z5]),(0,[z1,z2,z4,z5,z1052,z6]),(0,[z1,z2,z597,z3,z5,z65])],[(0,[z7,z1,z136,z2,z4,z5]),(0,[z1053,z1,z2,z3,z4,z5])],[(0,[z1,z9,z2,z314,z4,z5]),(0,[z1,z110,z2,z3,z580,z6]),(0,[z1054,z1,z2,z3,z4,z5]),(0,[z1,z9,z268,z3,z4,z5]),(0,[z420,z2,z4,z375,z5,z6])],[(0,[z1,z30,z2,z4,z1055,z5])],[(0,[z1,z2,z3,z1056,z5,z6]),(0,[z1,z2,z356,z292,z4,z5]),(0,[z162,z1,z2,z3,z4,z566])],[(0,[z1,z2,z4,z14,z5,z414]),(0,[z215,z3,z4,z29,z5,z6]),(0,[z1,z712,z2,z3,z4,z5]),(0,[z1,z115,z2,z3,z5,z65])],[(0,[z1,z2,z3,z4,z1057,z6]),(0,[z1,z2,z3,z4,z5,z1058]),(0,[z1,z2,z4,z59,z5,z65])],[(0,[z1,z3,z4,z5,z1059,z6]),(0,[z1,z2,z177,z187,z5,z6]),(0,[z1,z2,z3,z4,z5,z1060]),(0,[z1,z207,z3,z4,z804,z6]),(0,[z1,z2,z1061,z3,z4,z5]),(0,[z1,z1062,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z1063]),(0,[z1,z1064,z3,z4,z5,z6]),(0,[z1,z30,z2,z292,z4,z5])],[(0,[z1,z2,z1065,z4,z5,z6]),(0,[z1,z1066,z3,z4,z5,z6]),(0,[z1,z79,z4,z417,z5,z6]),(0,[z1,z116,z2,z4,z14,z6]),(0,[z1,z2,z3,z4,z5,z247])],[(0,[z2,z3,z4,z5,z103,z922]),(0,[z1,z2,z3,z4,z5,z1067]),(0,[z1,z35,z2,z54,z5,z6]),(0,[z1,z30,z2,z3,z847,z5]),(0,[z1,z30,z181,z4,z14,z5])],[(0,[z1,z2,z3,z1068,z5,z6]),(0,[z1,z186,z3,z4,z5,z135])]],
   [[(0,[z1,z346,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z1069]),(0,[z1,z2,z3,z4,z5,z1070]),(0,[z1,z77,z2,z4,z5,z315]),(0,[z1,z79,z110,z2,z4,z384])],[(0,[z85,z2,z86,z4,z5,z6]),(0,[z1,z2,z4,z187,z5,z315]),(0,[z1,z35,z30,z3,z4,z5]),(0,[z1,z2,z1071,z4,z5,z6]),(0,[z1,z2,z292,z4,z61,z5]),(0,[z1,z2,z356,z4,z5,z135])],[(0,[z99,z3,z8,z15,z5,z6]),(0,[z1,z79,z110,z30,z2,z4]),(1,[z1,z2,z742,z5,z6])],[(0,[z1,z2,z1072,z4,z5,z6]),(0,[z99,z688,z2,z3,z5,z6]),(0,[z1,z79,z2,z177,z5,z6]),(0,[z251,z1,z207,z3,z4,z6])],[(0,[z1,z2,z4,z5,z1073,z6]),(0,[z1,z79,z2,z88,z4,z6]),(0,[z1,z2,z3,z1074,z5,z6])],[(0,[z1,z102,z8,z4,z5,z6]),(0,[z1,z79,z31,z4,z106,z6])],[(0,[z1,z2,z3,z4,z1075,z6]),(0,[z1,z2,z17,z4,z5,z335]),(0,[z1,z207,z4,z175,z26,z6]),(0,[z1,z2,z3,z1076,z5,z6]),(0,[z1,z2,z179,z4,z5,z767]),(0,[z1,z2,z1077,z3,z4,z5])],[(0,[z1,z1078,z2,z3,z4,z5]),(0,[z1,z1079,z2,z3,z5,z6]),(0,[z1,z8,z4,z14,z5,z6]),(0,[z90,z2,z3,z285,z4,z5]),(0,[z1,z2,z48,z191,z5,z6]),(0,[z1,z2,z3,z4,z61,z827])],[(0,[z89,z591,z2,z3,z4,z5]),(0,[z1,z35,z10,z14,z5,z6]),(0,[z1,z9,z2,z903,z4,z5])],[(0,[z1,z2,z3,z4,z5,z1080]),(0,[z1,z9,z30,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z892])],[(0,[z1,z1081,z2,z3,z4,z5]),(0,[z1,z9,z512,z3,z4,z5]),(0,[z1,z79,z2,z4,z160,z6]),(0,[z1,z2,z4,z14,z5,z182])],[],[(0,[z1,z3,z4,z1082,z5,z6]),(0,[z1,z207,z294,z3,z4,z26]),(0,[z1,z2,z48,z36,z5,z240]),(0,[z1,z1083,z2,z4,z5,z6])],[(0,[z2,z1019,z3,z4,z5,z6]),(0,[z1,z79,z35,z10,z5,z6]),(0,[z1,z1084,z2,z3,z5,z6]),(0,[z1,z30,z2,z11,z4,z5])],[(0,[z13,z122,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z1085,z6]),(0,[z1,z2,z4,z36,z5,z352]),(0,[z1,z2,z4,z1086,z5,z6]),(0,[z1,z57,z788,z4,z5,z6]),(0,[z1,z433,z2,z633,z4,z5])],[(0,[z1,z2,z3,z4,z5,z1087]),(0,[z1,z9,z311,z3,z4,z5])]],
   [[(0,[z1,z122,z346,z2,z3,z6]),(0,[z1,z2,z3,z4,z5,z1088]),(0,[z1,z79,z2,z4,z146,z6])],[(0,[z58,z79,z2,z120,z5,z6]),(0,[z1,z2,z104,z292,z4,z5]),(0,[z1,z30,z3,z4,z5,z645]),(0,[z1,z79,z38,z2,z4,z6])],[(0,[z1,z1089,z2,z4,z5,z6]),(0,[z1,z9,z55,z3,z4,z5]),(0,[z1,z181,z158,z4,z5,z6])],[(0,[z1,z1090,z2,z4,z5,z6]),(0,[z1,z2,z1091,z4,z5,z6]),(0,[z1,z2,z3,z4,z1092,z6])],[],[(0,[z1,z79,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z1093,z6]),(0,[z33,z298,z2,z3,z78,z6])],[(0,[z1,z1094,z2,z3,z4,z6]),(0,[z1,z173,z8,z4,z5,z6]),(0,[z1,z2,z1095,z4,z5,z6]),(0,[z1,z1096,z2,z3,z4,z5])],[(0,[z1,z298,z3,z417,z5,z6]),(0,[z1,z9,z2,z292,z4,z5])],[(0,[z1,z2,z3,z4,z5,z1097]),(0,[z1,z2,z3,z4,z5,z107])],[(0,[z1,z2,z1098,z4,z5,z6]),(0,[z1,z2,z114,z4,z5,z6]),(0,[z1,z79,z8,z4,z5,z6]),(0,[z1,z389,z2,z175,z5,z6]),(0,[z1,z2,z356,z4,z5,z97]),(0,[z1,z30,z3,z4,z5,z374]),(0,[z1,z30,z3,z4,z76,z5])],[(0,[z1,z119,z2,z3,z4,z6]),(0,[z1,z2,z1099,z4,z5,z6]),(1,[z1,z3,z4,z804,z6]),(0,[z389,z2,z3,z5,z159,z6]),(0,[z1,z2,z4,z802,z5,z6]),(0,[z1,z9,z4,z14,z5,z96]),(0,[z1,z2,z4,z5,z1100,z6])],[(0,[z1,z2,z4,z1101,z5,z6]),(0,[z1,z79,z4,z5,z332,z6])],[(0,[z99,z2,z3,z15,z5,z6]),(0,[z1,z3,z177,z417,z5,z6]),(0,[z1,z2,z104,z4,z14,z5]),(0,[z251,z207,z3,z4,z26,z6])],[(0,[z1,z1102,z2,z3,z4,z6]),(0,[z1,z2,z3,z169,z5,z321])],[(0,[z1,z131,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z1103]),(0,[z1,z3,z4,z5,z1104,z6])],[(0,[z1,z136,z2,z3,z4,z5]),(0,[z1,z1105,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1106])]],
   [[(0,[z1,z2,z3,z4,z5,z1107]),(0,[z1,z2,z3,z4,z5,z1108])],[(0,[z1,z1109,z2,z3,z4,z5]),(0,[z1,z2,z540,z4,z5,z97]),(0,[z2,z3,z4,z1110,z5,z6]),(0,[z1,z1111,z4,z14,z5,z6])],[(0,[z1,z1112,z2,z4,z5,z6]),(0,[z1,z3,z4,z417,z5,z315]),(0,[z1,z1113,z2,z3,z4,z5])],[(0,[z1,z1114,z2,z4,z5,z6]),(0,[z1,z2,z82,z4,z5,z352]),(0,[z33,z2,z3,z4,z782,z6])],[],[(0,[z1,z2,z4,z1115,z5,z6]),(0,[z1,z2,z3,z4,z5,z1116]),(0,[z1,z1117,z3,z4,z5,z6]),(0,[z1,z2,z224,z88,z4,z6])],[(0,[z1,z2,z1118,z4,z5,z6]),(0,[z1,z2,z3,z4,z1119,z6]),(0,[z1,z2,z3,z4,z5,z1120]),(0,[z1,z30,z692,z3,z4,z5]),(0,[z1,z1121,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1122,z6]),(0,[z1,z2,z1123,z4,z5,z6]),(0,[z87,z1,z298,z2,z3,z6]),(0,[z1,z2,z1124,z4,z5,z6]),(0,[z90,z1,z2,z4,z59,z5])],[(0,[z1,z2,z3,z4,z1125,z6]),(0,[z1,z554,z2,z3,z5,z6]),(0,[z1,z50,z476,z4,z5,z6]),(0,[z1,z1126,z2,z4,z5,z6]),(0,[z1,z2,z308,z4,z5,z414]),(0,[z1,z212,z102,z4,z5,z6]),(0,[z1,z2,z549,z4,z5,z135]),(0,[z1,z2,z4,z175,z5,z6]),(0,[z1,z1127,z2,z4,z5,z6]),(0,[z1,z9,z2,z11,z4,z5]),(0,[z1,z2,z51,z4,z5,z124])],[],[(0,[z58,z1,z212,z3,z5,z6]),(0,[z1,z294,z2,z4,z14,z5]),(0,[z1,z452,z2,z292,z4,z5]),(0,[z1,z2,z3,z1128,z4,z5])],[(0,[z1,z2,z3,z1129,z5,z6]),(0,[z1,z20,z2,z4,z5,z321]),(0,[z1,z2,z3,z4,z5,z774])],[(0,[z13,z30,z126,z3,z4,z5]),(0,[z1,z2,z1130,z4,z5,z6]),(0,[z1,z9,z298,z2,z3,z5]),(0,[z1,z1131,z2,z3,z4,z5]),(0,[z1,z30,z356,z18,z4,z5])],[(0,[z1,z2,z3,z4,z5,z1132]),(0,[z1,z2,z1133,z3,z4,z5]),(0,[z2,z3,z1134,z4,z5,z6])],[(0,[z7,z1,z346,z2,z5,z6]),(0,[z1,z1135,z2,z3,z4,z5]),(0,[z33,z215,z2,z3,z4,z6]),(0,[z1,z30,z3,z4,z5,z442]),(0,[z1,z2,z4,z5,z384,z124]),(0,[z1,z79,z2,z4,z491,z6])],[(0,[z1,z150,z3,z18,z5,z247])]],
   [[(0,[z1,z3,z18,z4,z5,z446]),(0,[z1,z79,z2,z4,z497,z6]),(0,[z1,z2,z1136,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z727]),(0,[z1,z2,z3,z1137,z5,z6]),(0,[z1,z1138,z2,z14,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1139]),(0,[z1,z2,z1140,z3,z4,z6]),(0,[z1,z2,z292,z4,z5,z194]),(0,[z1,z79,z1062,z2,z4,z5]),(0,[z1,z79,z2,z4,z5,z124]),(0,[z1,z2,z4,z14,z860,z6])],[(0,[z1,z2,z52,z4,z5,z124])],[(0,[z1,z1141,z2,z3,z4,z5]),(0,[z1,z2,z910,z4,z5,z6]),(0,[z1,z2,z3,z4,z1142,z5]),(0,[z1,z79,z2,z4,z5,z321]),(0,[z1,z2,z1143,z4,z5,z6])],[(0,[z1,z136,z131,z2,z3,z4]),(0,[z89,z376,z2,z4,z5,z103]),(0,[z1,z2,z3,z4,z5,z1144]),(0,[z1,z2,z3,z12,z5,z66])],[(0,[z1,z2,z3,z1145,z5,z6])],[(0,[z1,z304,z2,z3,z290,z5]),(0,[z1,z2,z4,z421,z5,z494])],[(0,[z1,z1146,z2,z4,z5,z6])],[(0,[z85,z2,z222,z4,z5,z6]),(0,[z1,z2,z4,z1147,z5,z6]),(0,[z1,z2,z3,z4,z1148,z5]),(0,[z1,z2,z1149,z4,z5,z6])],[(0,[z1,z2,z4,z1150,z5,z6]),(0,[z320,z1,z298,z2,z3,z5]),(0,[z1,z130,z2,z3,z5,z567])],[(0,[z1,z2,z3,z4,z5,z240])],[(0,[z1,z2,z3,z1151,z5,z6]),(0,[z1,z2,z3,z4,z5,z1152]),(0,[z89,z2,z3,z4,z5,z390]),(0,[z101,z1,z9,z57,z4,z5])],[(0,[z1,z1153,z2,z3,z4,z6]),(0,[z1,z2,z1154,z4,z5,z6]),(0,[z1,z2,z169,z14,z5,z6]),(0,[z1,z1026,z2,z3,z4,z5]),(0,[z1,z30,z3,z4,z5,z189])],[(0,[z251,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z1155,z6]),(0,[z1,z30,z2,z3,z396,z4]),(0,[z495,z152,z2,z3,z4,z5]),(0,[z1,z428,z2,z36,z5,z6]),(0,[z1,z2,z3,z88,z111,z411])],[(0,[z320,z33,z2,z3,z4,z78]),(0,[z1,z79,z298,z2,z5,z6]),(0,[z1,z79,z2,z4,z337,z6]),(0,[z1,z30,z2,z3,z4,z1125]),(0,[z1,z2,z4,z325,z14,z6]),(0,[z1,z3,z4,z5,z1156,z6]),(0,[z1,z954,z2,z4,z14,z5])]],
   [[(0,[z13,z1,z122,z3,z4,z6]),(0,[z1157,z1,z2,z4,z5,z6]),(0,[z1,z31,z179,z4,z106,z6])],[(0,[z1,z42,z212,z3,z4,z5]),(0,[z1,z2,z3,z169,z5,z6]),(0,[z1,z2,z292,z4,z5,z209]),(0,[z1,z1158,z3,z4,z5,z6])],[(0,[z1,z3,z4,z417,z5,z1159]),(0,[z1,z30,z2,z985,z4,z5])],[(0,[z1,z122,z79,z2,z4,z6]),(0,[z1,z30,z2,z224,z4,z5]),(0,[z1,z2,z4,z1160,z5,z6]),(0,[z1,z30,z515,z3,z4,z5]),(0,[z1,z668,z2,z4,z5,z124]),(0,[z1045,z1,z2,z4,z14,z5])],[(0,[z1,z2,z431,z4,z5,z414]),(0,[z1,z79,z2,z291,z5,z6]),(0,[z1,z2,z3,z5,z1161,z6])],[(0,[z33,z79,z2,z4,z78,z6]),(0,[z1,z30,z2,z4,z1042,z5])],[(0,[z99,z450,z2,z3,z5,z6]),(0,[z1,z2,z3,z177,z5,z315]),(0,[z1,z110,z2,z14,z80,z6]),(1,[z1,z2,z3,z880,z6])],[(0,[z13,z9,z126,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1162]),(0,[z1,z3,z396,z8,z4,z6]),(0,[z1,z2,z1163,z4,z5,z6]),(0,[z1,z35,z30,z292,z4,z5]),(0,[z1,z2,z3,z5,z25,z6]),(0,[z1,z30,z2,z1164,z4,z5])],[(0,[z1,z207,z79,z4,z26,z6])],[(0,[z1,z2,z4,z5,z1165,z6]),(0,[z1,z2,z4,z5,z1166,z6]),(0,[z1,z2,z4,z5,z1167,z6]),(0,[z1,z79,z2,z4,z5,z69])],[(1,[z13,z122,z3,z4,z6]),(0,[z1,z2,z1168,z4,z5,z6]),(0,[z85,z1,z2,z4,z5,z352]),(0,[z1,z2,z266,z36,z5,z6]),(0,[z1,z130,z2,z14,z5,z65])],[(0,[z1,z1169,z2,z3,z4,z5]),(0,[z864,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z1170,z5]),(0,[z1,z220,z2,z292,z4,z5]),(0,[z1,z2,z4,z5,z774,z6])],[(0,[z1019,z126,z3,z4,z5,z6]),(0,[z1,z50,z788,z4,z5,z6]),(0,[z1,z2,z1001,z4,z5,z6]),(0,[z251,z31,z2,z3,z4,z6]),(0,[z1,z30,z2,z3,z291,z5])],[(0,[z1,z554,z2,z314,z5,z6]),(0,[z1,z125,z131,z2,z3,z4])],[(0,[z1,z1171,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z868,z6]),(0,[z1,z35,z30,z356,z4,z5])],[(0,[z1,z30,z3,z165,z4,z5])]],
   [[(0,[z1,z2,z3,z4,z5,z773]),(0,[z1,z2,z3,z4,z5,z1172])],[(0,[z1,z150,z3,z18,z5,z335]),(0,[z1,z594,z2,z3,z5,z66])],[(0,[z1,z35,z30,z4,z14,z5]),(0,[z1,z46,z2,z4,z5,z124])],[(0,[z1,z2,z1173,z4,z5,z6]),(0,[z1,z30,z2,z190,z4,z14]),(0,[z1,z3,z4,z5,z96,z772]),(0,[z1,z2,z3,z4,z5,z974]),(0,[z1,z2,z12,z59,z5,z66])],[(0,[z1,z3,z4,z5,z96,z335]),(0,[z1,z110,z30,z2,z3,z80]),(0,[z1,z2,z4,z14,z5,z607])],[(0,[z99,z2,z173,z15,z5,z6]),(0,[z58,z1,z119,z2,z3,z6])],[(0,[z1,z215,z30,z3,z4,z5]),(0,[z1,z9,z30,z356,z4,z5])],[(0,[z1,z1174,z2,z3,z4,z5]),(0,[z47,z2,z790,z4,z5,z6]),(0,[z1,z30,z2,z3,z5,z25]),(0,[z1,z2,z1175,z4,z5,z6]),(0,[z1,z2,z1176,z4,z5,z6])],[(0,[z47,z387,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z315]),(0,[z1,z2,z3,z4,z1177,z5]),(0,[z1,z9,z110,z2,z3,z80]),(0,[z1,z79,z2,z4,z5,z821])],[(0,[z1,z122,z136,z2,z3,z4]),(0,[z1,z9,z2,z3,z396,z4]),(0,[z1,z2,z3,z111,z246,z6]),(0,[z1,z2,z3,z4,z5,z1178]),(0,[z1,z2,z52,z4,z5,z6])],[(0,[z251,z3,z4,z106,z5,z6]),(0,[z1,z9,z30,z4,z14,z5])],[(0,[z1,z2,z3,z4,z1179,z6]),(0,[z1,z50,z2,z169,z5,z6])],[(0,[z1,z2,z4,z14,z5,z324]),(0,[z1,z35,z3,z10,z5,z6]),(0,[z1,z1180,z2,z4,z5,z6]),(0,[z1,z2,z4,z175,z5,z69])],[(0,[z1,z79,z136,z2,z4,z5]),(0,[z1,z207,z4,z14,z26,z6]),(0,[z1,z138,z2,z48,z36,z6]),(0,[z1,z1181,z3,z4,z5,z6])],[(0,[z1,z1182,z2,z3,z4,z5]),(0,[z1,z9,z2,z224,z4,z5]),(0,[z347,z1,z2,z4,z5,z124]),(0,[z1,z79,z2,z4,z5,z831]),(0,[z1,z79,z1183,z2,z4,z5])],[(0,[z1,z2,z3,z4,z5,z1184]),(0,[z1,z30,z2,z82,z235,z5]),(0,[z1,z79,z2,z88,z4,z384])]],
   [[],[(0,[z1,z2,z3,z4,z5,z1185]),(0,[z1,z207,z30,z3,z4,z26])],[(0,[z1,z3,z4,z876,z5,z6]),(0,[z1,z9,z2,z4,z167,z5])],[(0,[z1,z2,z3,z4,z1186,z6]),(0,[z1,z119,z2,z173,z4,z6]),(0,[z1,z2,z3,z4,z782,z6]),(0,[z2,z3,z4,z5,z922,z6]),(0,[z1,z60,z30,z2,z3,z5]),(0,[z1,z91,z2,z3,z4,z61])],[(0,[z1,z1187,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1188]),(0,[z1,z79,z9,z30,z4,z5]),(0,[z1,z110,z2,z93,z80,z6]),(0,[z1,z2,z3,z457,z5,z66])],[(0,[z30,z2,z3,z4,z5,z159]),(0,[z1,z79,z2,z329,z4,z6]),(0,[z1,z2,z1189,z4,z5,z6])],[],[(0,[z1,z2,z4,z5,z327,z97]),(0,[z1,z30,z3,z4,z5,z479]),(0,[z1,z3,z18,z4,z361,z5]),(0,[z1,z79,z110,z150,z2,z6]),(0,[z1,z2,z3,z1190,z5,z6]),(0,[z1,z79,z2,z4,z5,z170]),(0,[z1,z9,z2,z3,z291,z5]),(0,[z1,z1191,z2,z3,z4,z5]),(0,[z1,z1192,z3,z4,z5,z6])],[(0,[z1,z346,z2,z314,z5,z6]),(0,[z1,z1193,z2,z4,z5,z6]),(0,[z1,z30,z2,z3,z177,z5]),(0,[z1,z110,z2,z3,z233,z6])],[(0,[z1,z2,z1194,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1195]),(0,[z1,z2,z3,z4,z5,z168]),(0,[z1,z2,z3,z4,z1196,z6]),(0,[z1,z2,z1197,z4,z5,z6]),(0,[z1,z1198,z3,z4,z5,z6]),(0,[z1,z79,z2,z88,z4,z411])],[(0,[z1,z2,z3,z4,z5,z1199])],[(0,[z1,z35,z3,z605,z5,z6]),(0,[z1,z119,z2,z4,z14,z6]),(0,[z1,z77,z4,z417,z5,z6]),(0,[z1,z79,z2,z4,z566,z6])],[(0,[z1,z2,z102,z396,z4,z6]),(0,[z1,z1200,z2,z3,z4,z5]),(0,[z1,z2,z742,z36,z5,z6]),(0,[z1,z2,z196,z4,z5,z97])],[(0,[z1,z1201,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1202]),(0,[z1,z1203,z2,z3,z4,z5])],[(0,[z1,z9,z2,z190,z4,z14]),(0,[z1,z2,z4,z1204,z5,z6])],[(0,[z1,z131,z2,z4,z14,z6]),(0,[z1,z2,z1164,z4,z5,z6]),(0,[z1,z31,z3,z4,z804,z6]),(0,[z1,z30,z2,z819,z4,z5]),(0,[z1,z2,z3,z4,z242,z194])]],
   [[(0,[z1,z2,z3,z836,z5,z6]),(0,[z1,z1205,z2,z3,z4,z5]),(0,[z1,z389,z2,z14,z5,z6]),(0,[z317,z1,z2,z4,z5,z124]),(0,[z1,z79,z2,z4,z5,z875])],[(0,[z1,z77,z2,z177,z5,z6]),(0,[z223,z2,z3,z4,z5,z134]),(0,[z89,z2,z4,z5,z103,z95]),(0,[z1,z2,z3,z838,z5,z6]),(0,[z1,z1206,z2,z3,z4,z5]),(0,[z1,z2,z1207,z3,z4,z5]),(0,[z1,z79,z2,z4,z5,z879]),(0,[z1,z79,z110,z2,z6,z66]),(0,[z1,z2,z3,z4,z5,z1008]),(0,[z1,z2,z1208,z4,z5,z6])],[(0,[z2,z3,z120,z707,z5,z6]),(0,[z1,z2,z4,z1209,z5,z6]),(0,[z251,z2,z3,z4,z5,z69]),(0,[z1,z9,z2,z3,z5,z25]),(0,[z1,z2,z12,z14,z5,z66]),(0,[z1,z2,z4,z521,z14,z6]),(0,[z1,z2,z4,z5,z135,z774])],[(0,[z1,z150,z3,z502,z5,z6]),(0,[z1,z2,z291,z14,z5,z6])],[(0,[z87,z79,z2,z4,z29,z6]),(0,[z1,z2,z4,z361,z1210,z5]),(0,[z1,z2,z4,z5,z907,z6]),(0,[z1,z79,z130,z2,z5,z65])],[(0,[z1,z3,z4,z5,z1211,z6]),(0,[z1,z30,z2,z4,z54,z5]),(0,[z1,z30,z2,z1098,z4,z5]),(0,[z1,z3,z4,z5,z772,z189])],[(0,[z1,z212,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1212]),(0,[z1,z30,z3,z4,z502,z5]),(0,[z1,z2,z3,z5,z880,z6])],[(0,[z1,z1213,z3,z4,z5,z6]),(0,[z1,z2,z3,z396,z4,z6]),(0,[z1,z2,z3,z4,z1214,z5]),(0,[z1,z2,z3,z4,z286,z5])],[(0,[z1,z2,z3,z4,z1215,z6]),(0,[z1,z2,z3,z4,z5,z1159]),(0,[z1,z2,z3,z383,z5,z321])],[(0,[z1,z2,z4,z5,z446,z1216]),(0,[z1,z2,z224,z4,z5,z6]),(0,[z1217,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1218]),(0,[z1,z2,z3,z383,z5,z324]),(0,[z1,z150,z2,z54,z5,z6]),(0,[z1,z2,z3,z588,z5,z65])],[(0,[z1,z2,z314,z4,z5,z6]),(0,[z1,z125,z2,z3,z4,z5]),(0,[z1,z79,z2,z4,z256,z6]),(0,[z1,z123,z35,z3,z10,z5]),(0,[z1,z294,z2,z3,z5,z25]),(0,[z1,z30,z2,z1072,z4,z5]),(0,[z1,z9,z2,z82,z235,z5]),(0,[z1,z2,z48,z36,z5,z182]),(0,[z1,z79,z2,z4,z5,z411]),(0,[z1,z2,z4,z1219,z14,z5]),(0,[z1,z2,z462,z4,z5,z1220]),(0,[z1,z186,z3,z12,z5,z66])],[(0,[z89,z399,z2,z3,z4,z5]),(0,[z1,z9,z389,z2,z3,z5]),(0,[z1,z79,z294,z2,z4,z5]),(0,[z1,z2,z3,z5,z25,z69]),(0,[z1,z79,z2,z4,z655,z6])],[(0,[z162,z1,z2,z3,z4,z366]),(0,[z1,z2,z4,z1055,z5,z6]),(0,[z1,z2,z4,z14,z1221,z5])],[(0,[z1,z2,z4,z1222,z5,z6]),(0,[z1,z2,z1223,z4,z5,z6]),(0,[z1,z562,z158,z4,z5,z6])],[(0,[z1,z2,z1224,z4,z5,z6]),(0,[z183,z1,z2,z292,z4,z5]),(0,[z1,z2,z3,z4,z242,z209])],[(0,[z1,z2,z4,z14,z5,z6]),(0,[z1,z30,z2,z4,z5,z95])]],
   [[(0,[z85,z2,z86,z4,z5,z352]),(0,[z1,z2,z3,z4,z5,z1225]),(0,[z1226,z1,z2,z3,z4,z5]),(0,[z1,z1227,z2,z4,z5,z6])],[(0,[z1,z2,z4,z866,z5,z6]),(0,[z1,z79,z2,z4,z536,z6]),(0,[z320,z1,z215,z3,z4,z5]),(0,[z320,z1,z79,z2,z4,z5]),(0,[z1,z2,z4,z191,z5,z124])],[(0,[z1,z79,z2,z4,z5,z446]),(0,[z33,z688,z2,z3,z4,z6]),(0,[z1228,z2,z3,z4,z5,z6]),(0,[z1,z2,z462,z88,z4,z6]),(0,[z1,z2,z4,z1229,z5,z6])],[(0,[z1,z9,z346,z2,z3,z5]),(0,[z1,z9,z2,z3,z177,z5]),(0,[z1,z294,z389,z2,z3,z5]),(0,[z1,z1230,z3,z4,z5,z6])],[(0,[z1,z2,z1231,z4,z5,z6]),(0,[z1,z30,z356,z4,z5,z189])],[(0,[z1,z2,z3,z4,z5,z1232]),(0,[z1233,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1037]),(0,[z1,z389,z2,z498,z5,z6]),(0,[z1,z2,z235,z5,z145,z6])],[(0,[z1,z131,z2,z314,z4,z6]),(1,[z251,z207,z3,z4,z6]),(0,[z1,z30,z31,z3,z4,z106]),(0,[z1,z1138,z2,z3,z5,z6])],[(0,[z1,z207,z3,z4,z32,z6]),(0,[z1,z136,z2,z314,z4,z5]),(0,[z1,z20,z2,z104,z4,z5])],[],[(0,[z1,z2,z224,z4,z5,z857]),(0,[z1,z30,z2,z179,z4,z5])],[(0,[z101,z1,z57,z169,z5,z6]),(0,[z1,z35,z30,z3,z111,z5]),(0,[z1,z30,z2,z4,z167,z5])],[(0,[z13,z1019,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1234]),(0,[z1,z2,z3,z4,z5,z1235]),(0,[z1,z79,z2,z4,z23,z6]),(0,[z1,z30,z2,z462,z4,z5]),(0,[z1,z9,z2,z3,z88,z111])],[(0,[z1,z2,z1236,z4,z5,z6]),(0,[z1,z35,z2,z431,z5,z6]),(0,[z1,z2,z788,z4,z5,z6]),(0,[z1,z334,z2,z292,z4,z5]),(0,[z317,z232,z2,z4,z5,z6])],[(0,[z1,z79,z2,z4,z142,z6]),(0,[z1,z30,z2,z3,z4,z1022]),(0,[z1,z79,z2,z88,z111,z6])],[(0,[z1,z79,z389,z2,z5,z6]),(0,[z1,z287,z2,z4,z5,z6]),(0,[z1,z2,z329,z445,z5,z6]),(0,[z2,z3,z4,z5,z6,z1237])],[(0,[z1,z2,z3,z5,z1238,z6]),(0,[z1,z2,z48,z742,z5,z6])]],
   [[(0,[z1,z1114,z2,z4,z5,z446]),(0,[z1,z79,z2,z104,z4,z5]),(0,[z1,z9,z2,z4,z54,z5]),(0,[z1,z1239,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z1240]),(0,[z320,z1,z2,z3,z177,z5]),(0,[z1,z2,z292,z4,z5,z6]),(0,[z1,z153,z30,z3,z4,z5]),(0,[z1,z2,z1241,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z1242]),(0,[z1,z2,z1243,z4,z5,z6]),(0,[z1,z258,z50,z158,z4,z5]),(0,[z1,z9,z30,z292,z4,z5]),(0,[z1,z30,z708,z2,z4,z5])],[(0,[z251,z30,z2,z3,z4,z5]),(0,[z2,z498,z4,z5,z159,z6]),(0,[z1,z2,z462,z4,z5,z6])],[(0,[z1,z2,z1244,z4,z5,z6]),(0,[z1,z2,z1245,z3,z4,z5]),(0,[z1,z79,z2,z4,z5,z352]),(0,[z1,z376,z30,z2,z4,z5]),(0,[z1,z2,z3,z4,z1246,z5]),(0,[z1,z2,z3,z4,z61,z305]),(0,[z1,z79,z2,z4,z325,z6])],[(0,[z2,z790,z3,z4,z5,z6]),(0,[z1,z2,z1247,z4,z5,z6]),(0,[z1,z994,z2,z3,z4,z5]),(0,[z58,z30,z2,z3,z120,z5]),(0,[z90,z79,z2,z4,z5,z134]),(0,[z1,z31,z4,z14,z106,z6]),(0,[z1,z30,z2,z3,z1190,z5]),(0,[z1,z513,z2,z191,z5,z6]),(0,[z162,z1,z2,z4,z61,z14]),(0,[z1,z2,z1248,z4,z5,z6])],[(0,[z1,z79,z346,z2,z5,z6]),(0,[z1,z9,z3,z4,z5,z514])],[(0,[z47,z1,z2,z4,z5,z182]),(0,[z1,z1249,z2,z3,z4,z6])],[(0,[z1,z2,z3,z4,z5,z414])],[(0,[z47,z30,z2,z81,z4,z5]),(0,[z1,z1250,z3,z4,z5,z6])],[(0,[z99,z42,z2,z3,z15,z5]),(0,[z1,z9,z2,z4,z5,z95]),(0,[z1251,z2,z3,z4,z5,z6]),(0,[z1,z1252,z2,z3,z4,z5]),(0,[z210,z1,z2,z4,z386,z5])],[(0,[z1,z2,z227,z36,z5,z6]),(0,[z1,z110,z2,z3,z80,z6])],[(0,[z1,z2,z3,z111,z5,z107]),(0,[z1,z2,z3,z383,z5,z6]),(0,[z101,z1,z4,z5,z570,z6]),(0,[z1,z2,z3,z1253,z5,z6]),(0,[z1,z2,z4,z14,z5,z124])],[(0,[z1,z79,z2,z49,z4,z5]),(0,[z1,z1254,z2,z3,z4,z6]),(0,[z1,z2,z4,z1255,z5,z6]),(0,[z207,z3,z4,z159,z26,z6]),(1,[z1,z3,z4,z5,z772]),(0,[z1,z9,z706,z3,z4,z5]),(0,[z1,z2,z4,z1256,z5,z6])],[(0,[z1,z79,z2,z4,z641,z6]),(0,[z1,z2,z4,z5,z1257,z6]),(0,[z1,z2,z4,z14,z5,z321]),(0,[z9,z2,z3,z4,z5,z159]),(0,[z1,z2,z4,z5,z1258,z6])],[(0,[z1,z2,z4,z1259,z5,z6]),(0,[z1,z125,z2,z314,z4,z5]),(0,[z1,z2,z3,z4,z1260,z6]),(0,[z1,z1261,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1262]),(0,[z1,z30,z2,z4,z1046,z5]),(0,[z1,z20,z2,z292,z4,z5]),(0,[z1,z130,z2,z3,z5,z65])]],
   [[(0,[z1,z2,z3,z4,z995,z6]),(0,[z33,z1,z298,z2,z3,z6]),(0,[z1,z2,z4,z361,z14,z5])],[(0,[z1,z554,z136,z2,z3,z5]),(0,[z1,z2,z1263,z4,z5,z6]),(0,[z1,z9,z31,z3,z4,z106]),(0,[z1,z79,z2,z295,z4,z6]),(0,[z1,z2,z4,z1264,z5,z6])],[(0,[z1,z2,z3,z5,z824,z66])],[(0,[z1,z2,z3,z1265,z5,z6]),(0,[z1,z2,z4,z59,z5,z6])],[(0,[z1,z2,z3,z4,z1266,z6]),(0,[z1,z1267,z2,z3,z4,z5]),(0,[z1,z9,z2,z179,z4,z5])],[(0,[z1,z150,z474,z3,z5,z6]),(0,[z1,z1268,z2,z3,z4,z5])],[(0,[z99,z2,z15,z14,z5,z6]),(0,[z90,z2,z3,z4,z5,z407]),(0,[z1,z9,z2,z462,z4,z5])],[(0,[z1,z2,z4,z1269,z5,z6]),(0,[z1,z2,z1270,z4,z5,z6]),(0,[z1,z2,z4,z54,z5,z335])],[(0,[z1,z2,z3,z5,z1271,z6]),(0,[z1,z2,z3,z878,z5,z6]),(0,[z1,z20,z2,z4,z5,z135])],[(0,[z1,z2,z3,z4,z5,z1272]),(0,[z1,z2,z1273,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z937]),(0,[z1,z3,z4,z1274,z5,z6]),(0,[z1,z2,z383,z14,z5,z6]),(0,[z1,z2,z3,z4,z5,z182])],[(0,[z1,z2,z1275,z4,z5,z6]),(0,[z1,z2,z3,z4,z1276,z5]),(0,[z1,z30,z2,z4,z211,z5]),(0,[z1,z2,z82,z139,z5,z6]),(0,[z1,z20,z2,z4,z5,z384]),(0,[z1,z2,z3,z1277,z5,z6]),(0,[z1,z2,z14,z5,z1161,z6])],[(0,[z7,z1,z30,z2,z4,z5]),(0,[z1,z138,z2,z86,z4,z6]),(0,[z1,z79,z2,z969,z5,z6]),(0,[z1278,z2,z3,z4,z5,z6])],[(0,[z1,z79,z110,z2,z191,z6]),(0,[z1,z2,z190,z4,z14,z6])],[(0,[z1,z131,z2,z755,z4,z6]),(0,[z439,z2,z86,z4,z5,z6]),(0,[z1,z77,z298,z2,z5,z6]),(0,[z1,z2,z149,z36,z5,z6]),(0,[z2,z3,z5,z25,z159,z6]),(0,[z1,z2,z3,z291,z242,z5])],[(0,[z1,z2,z308,z4,z5,z6]),(0,[z251,z9,z2,z3,z4,z5]),(0,[z1,z2,z732,z4,z5,z6])],[(0,[z1,z131,z2,z1223,z4,z6]),(0,[z1,z110,z2,z3,z5,z107]),(0,[z1,z212,z173,z4,z5,z6]),(0,[z33,z2,z4,z14,z78,z6]),(0,[z1,z2,z1279,z3,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z1280]),(0,[z1,z2,z173,z396,z4,z6]),(0,[z58,z9,z2,z3,z120,z5]),(0,[z1,z2,z3,z4,z5,z922])],[(0,[z87,z1,z215,z3,z4,z6]),(0,[z1,z215,z3,z4,z5,z315]),(0,[z1,z2,z1281,z4,z5,z6]),(0,[z1,z805,z2,z4,z286,z5]),(0,[z1,z30,z2,z48,z36,z5]),(0,[z1,z846,z2,z4,z5,z6]),(0,[z1,z2,z4,z860,z98,z6])],[],[(0,[z1,z136,z2,z4,z14,z5]),(0,[z47,z2,z382,z4,z5,z6]),(0,[z1,z1282,z2,z3,z4,z5]),(0,[z1,z4,z14,z417,z5,z6]),(0,[z1,z2,z4,z14,z5,z69]),(0,[z1,z30,z2,z3,z88,z111]),(0,[z1,z79,z2,z4,z5,z384])],[(0,[z47,z9,z2,z81,z4,z5]),(0,[z1,z30,z474,z3,z4,z5]),(0,[z89,z79,z2,z4,z5,z103]),(0,[z1,z2,z888,z4,z5,z6]),(0,[z1,z2,z4,z184,z14,z6])],[(0,[z1,z815,z122,z2,z4,z6])],[(0,[z99,z1,z212,z3,z5,z6]),(0,[z251,z294,z2,z3,z4,z5])],[(0,[z13,z333,z3,z4,z5,z6]),(0,[z1,z79,z2,z4,z640,z6])],[(0,[z1,z122,z554,z2,z3,z6]),(0,[z1,z2,z3,z4,z5,z1283])],[(0,[z13,z346,z126,z3,z5,z6]),(0,[z1,z1284,z2,z4,z5,z6]),(0,[z99,z2,z3,z707,z5,z6]),(0,[z1,z1089,z119,z2,z4,z6]),(0,[z1,z2,z1285,z4,z5,z6]),(0,[z1,z2,z3,z12,z488,z5]),(0,[z1,z2,z3,z1286,z4,z5]),(0,[z1,z79,z2,z4,z361,z5]),(0,[z1,z30,z2,z1287,z4,z5]),(0,[z1,z9,z3,z4,z5,z96]),(0,[z1,z2,z4,z14,z163,z6])],[(0,[z347,z2,z86,z4,z5,z6]),(0,[z1,z2,z3,z1288,z4,z5]),(0,[z1,z79,z2,z4,z83,z6])],[(0,[z1,z2,z3,z4,z5,z1289]),(0,[z2,z3,z707,z4,z5,z6]),(0,[z1,z30,z113,z3,z4,z5]),(0,[z1,z2,z57,z4,z5,z124])],[(0,[z1,z346,z136,z2,z3,z5]),(0,[z99,z30,z2,z3,z15,z5]),(0,[z1,z2,z3,z1290,z5,z6]),(0,[z1,z2,z3,z4,z5,z1291]),(0,[z1,z2,z4,z5,z774,z97])],[(0,[z1,z1292,z2,z4,z5,z6]),(0,[z1,z287,z2,z291,z5,z6])],[(0,[z13,z450,z3,z4,z5,z6]),(0,[z1,z1293,z2,z3,z4,z5]),(0,[z1,z35,z30,z3,z260,z5])],[(0,[z837,z1,z9,z2,z4,z5]),(0,[z1,z748,z2,z3,z4,z5]),(0,[z1,z2,z51,z4,z5,z97]),(0,[z1,z2,z3,z88,z880,z6]),(0,[z1,z130,z186,z3,z4,z5])]],
   [[(0,[z1,z334,z2,z3,z260,z5]),(0,[z1,z1111,z3,z4,z5,z6])],[(0,[z1,z1294,z2,z3,z4,z5]),(0,[z1,z2,z82,z244,z5,z6]),(0,[z1,z2,z1295,z4,z5,z6]),(0,[z1,z9,z212,z3,z4,z5]),(0,[z33,z30,z2,z3,z4,z78]),(0,[z1,z2,z3,z4,z1219,z5]),(0,[z251,z2,z498,z4,z5,z6]),(0,[z1,z79,z2,z4,z208,z6])],[(0,[z1296,z2,z3,z4,z5,z6])],[(0,[z1,z2,z1287,z4,z5,z6]),(0,[z1,z215,z79,z4,z5,z6]),(0,[z1,z186,z3,z4,z242,z5])],[(0,[z1,z150,z2,z431,z5,z6]),(0,[z1,z42,z3,z8,z4,z5]),(0,[z1,z1297,z2,z4,z5,z6]),(0,[z1,z30,z2,z834,z4,z5]),(0,[z340,z1,z2,z578,z4,z5]),(0,[z1,z1183,z2,z3,z4,z5]),(1,[z1,z2,z3,z5,z824])],[(0,[z1,z389,z2,z3,z5,z6]),(0,[z1,z3,z876,z10,z5,z6]),(0,[z1,z9,z2,z4,z211,z5]),(0,[z1,z2,z4,z5,z384,z97])],[(0,[z1,z2,z4,z1298,z5,z6]),(0,[z1,z77,z2,z4,z5,z6]),(0,[z1,z2,z3,z1299,z4,z5])],[(0,[z1,z2,z4,z187,z5,z6]),(0,[z1,z9,z435,z3,z4,z5])],[(0,[z1,z2,z3,z4,z1300,z6]),(0,[z1,z1301,z2,z4,z5,z6]),(0,[z1,z2,z169,z5,z6,z97]),(0,[z1,z2,z4,z54,z5,z247]),(0,[z1,z2,z578,z4,z5,z97]),(0,[z1,z1302,z2,z3,z4,z5])],[(0,[z58,z1,z79,z110,z2,z6]),(0,[z1,z2,z1303,z4,z5,z6]),(0,[z1,z2,z1304,z4,z5,z6]),(0,[z1,z79,z2,z121,z4,z6])],[(0,[z1,z2,z1305,z4,z5,z6]),(0,[z1,z2,z431,z4,z5,z6]),(0,[z1,z30,z18,z4,z14,z5]),(0,[z79,z2,z4,z5,z159,z6]),(0,[z183,z456,z2,z3,z4,z5]),(0,[z1,z30,z564,z3,z4,z5]),(0,[z1,z2,z52,z4,z5,z97]),(0,[z1,z2,z226,z4,z5,z607])],[(0,[z1,z125,z2,z4,z14,z5]),(0,[z1,z31,z657,z3,z4,z6]),(0,[z221,z2,z3,z4,z5,z134]),(0,[z1,z2,z1306,z4,z5,z6]),(0,[z1,z79,z2,z4,z556,z6])],[(0,[z1,z122,z30,z2,z3,z4]),(0,[z1,z50,z158,z4,z5,z6]),(0,[z1,z9,z2,z48,z36,z5]),(0,[z1,z138,z2,z235,z4,z6])],[(0,[z7,z1,z131,z2,z4,z6]),(0,[z1,z2,z1307,z4,z5,z6]),(0,[z1,z79,z2,z1011,z5,z6]),(0,[z1,z2,z1308,z4,z5,z6])],[(0,[z13,z79,z126,z4,z5,z6]),(0,[z1,z2,z1309,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1310]),(0,[z1,z2,z3,z707,z5,z6]),(0,[z1,z2,z49,z4,z14,z5]),(0,[z1,z788,z158,z4,z5,z6]),(0,[z2,z3,z4,z5,z1311,z6])],[(0,[z1,z2,z4,z1312,z5,z6])]],
   [[(0,[z122,z41,z2,z3,z4,z6]),(0,[z1,z79,z30,z2,z4,z5]),(0,[z1,z138,z30,z2,z3,z4])],[(0,[z13,z314,z126,z4,z5,z6]),(0,[z1,z2,z1313,z4,z5,z6]),(0,[z1,z2,z4,z14,z5,z170]),(0,[z1,z2,z3,z4,z860,z6]),(0,[z1,z4,z14,z5,z332,z6])],[(0,[z1,z79,z1314,z2,z4,z5])],[(0,[z1,z30,z2,z431,z4,z5]),(0,[z1,z30,z186,z3,z4,z5]),(0,[z1,z138,z150,z2,z3,z6]),(0,[z1,z79,z2,z4,z5,z335]),(0,[z1,z708,z2,z4,z5,z6])],[(0,[z1,z79,z2,z4,z5,z480]),(0,[z1,z79,z42,z2,z4,z5]),(0,[z1,z2,z643,z4,z14,z6])],[(0,[z1,z2,z3,z1315,z5,z6]),(0,[z1,z2,z175,z5,z25,z6])],[(0,[z7,z1,z554,z2,z5,z6]),(0,[z1,z2,z3,z4,z1316,z5]),(0,[z1,z1317,z2,z3,z4,z5])],[(0,[z13,z131,z126,z3,z4,z6]),(0,[z99,z9,z2,z3,z15,z5]),(0,[z1,z2,z483,z235,z5,z6]),(0,[z1,z30,z3,z284,z4,z5]),(0,[z1,z2,z4,z36,z5,z182])],[(0,[z1,z2,z4,z5,z1318,z6]),(0,[z1,z2,z4,z5,z6,z1216]),(0,[z624,z1,z2,z4,z5,z97]),(0,[z1,z3,z4,z5,z1319,z6]),(0,[z1,z215,z4,z14,z5,z6]),(0,[z90,z2,z3,z4,z5,z664]),(0,[z1,z35,z3,z876,z5,z6]),(0,[z1,z79,z110,z2,z88,z6])],[(0,[z1,z2,z3,z4,z1320,z6]),(0,[z1,z2,z4,z5,z1321,z6]),(0,[z1,z2,z1322,z4,z5,z6]),(0,[z1323,z1,z2,z3,z5,z6]),(0,[z1,z30,z3,z4,z5,z413]),(0,[z1,z1324,z2,z3,z4,z5])],[(0,[z1,z2,z3,z1325,z5,z6]),(0,[z1326,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z12,z290,z5]),(0,[z1,z79,z2,z4,z98,z6])],[(0,[z1,z79,z2,z4,z32,z6]),(0,[z1327,z2,z3,z4,z5,z6]),(0,[z1,z79,z9,z110,z2,z4])],[(0,[z1,z119,z2,z3,z49,z4]),(0,[z33,z9,z2,z3,z4,z78])],[(0,[z1,z79,z2,z4,z14,z124])],[(0,[z1,z138,z2,z81,z4,z6]),(0,[z420,z2,z81,z4,z5,z6]),(0,[z1,z3,z4,z1328,z5,z6]),(0,[z1,z2,z1329,z3,z4,z5]),(0,[z1,z2,z1330,z4,z5,z6]),(0,[z1,z1331,z2,z3,z4,z5])],[(0,[z1,z207,z333,z3,z4,z6]),(0,[z1,z935,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z920]),(0,[z1,z764,z4,z14,z5,z6]),(0,[z1,z60,z2,z14,z5,z6]),(0,[z1,z2,z4,z14,z642,z6])]],
   [[(0,[z1,z1332,z2,z3,z4,z5]),(0,[z1,z50,z104,z158,z4,z5]),(0,[z1,z788,z3,z4,z5,z6]),(0,[z1,z30,z3,z4,z924,z5])],[(0,[z13,z554,z126,z3,z5,z6]),(0,[z99,z1,z119,z2,z3,z6]),(0,[z89,z1,z2,z292,z4,z5]),(0,[z1333,z1,z2,z4,z5,z6]),(0,[z251,z207,z3,z4,z5,z6]),(0,[z1,z2,z51,z292,z4,z5])],[(0,[z1,z2,z3,z1334,z5,z6]),(0,[z1,z2,z3,z4,z5,z1335]),(0,[z1,z2,z4,z461,z5,z97])],[(0,[z561,z1,z110,z2,z3,z6]),(0,[z1,z2,z4,z5,z1336,z6]),(0,[z1,z30,z695,z3,z4,z5]),(0,[z1,z2,z3,z4,z242,z336])],[(0,[z1,z1337,z2,z3,z4,z5]),(0,[z1,z2,z4,z5,z1338,z6]),(0,[z1,z2,z3,z4,z5,z1339])],[(0,[z101,z1,z57,z383,z5,z6]),(0,[z1,z79,z2,z4,z5,z1043]),(0,[z1340,z1,z2,z4,z5,z6])],[(0,[z1,z2,z158,z4,z5,z124]),(0,[z1,z35,z30,z3,z10,z5]),(0,[z1,z2,z3,z742,z5,z6])],[],[(0,[z1,z3,z4,z417,z5,z6]),(0,[z1,z2,z3,z4,z1341,z6]),(0,[z1,z258,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1342]),(0,[z1,z2,z3,z880,z80,z6])],[],[],[(0,[z1,z2,z1343,z4,z5,z6])],[(0,[z1,z2,z4,z14,z5,z446]),(0,[z320,z1,z2,z4,z187,z5]),(0,[z1,z110,z2,z224,z4,z6]),(0,[z1,z2,z4,z1344,z5,z6]),(0,[z1,z79,z2,z4,z68,z6]),(0,[z1,z30,z2,z1175,z4,z5]),(0,[z1,z9,z118,z3,z4,z5]),(0,[z1,z2,z82,z4,z5,z182]),(0,[z1,z2,z4,z742,z5,z6]),(0,[z1,z2,z3,z4,z1345,z6]),(0,[z1,z2,z3,z4,z5,z1032])],[(0,[z1,z2,z3,z5,z1346,z6]),(0,[z1,z35,z30,z3,z18,z5]),(0,[z1,z2,z3,z1347,z4,z5])],[(0,[z1,z9,z2,z431,z4,z5]),(0,[z1,z42,z119,z2,z3,z4]),(0,[z1,z9,z35,z3,z10,z5]),(0,[z1,z9,z186,z3,z4,z5]),(0,[z1,z79,z2,z4,z336,z6])],[(0,[z40,z1,z554,z3,z5,z6]),(0,[z99,z2,z3,z49,z15,z5]),(0,[z1,z2,z3,z4,z924,z5])]],
   [[(0,[z1,z2,z790,z4,z5,z6]),(0,[z1,z2,z14,z5,z25,z6])],[(0,[z1,z1348,z3,z4,z5,z6]),(0,[z1,z30,z2,z17,z4,z5])],[(0,[z1,z2,z3,z4,z5,z1038]),(0,[z1,z2,z1349,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1350]),(0,[z1,z215,z9,z3,z4,z5]),(0,[z1,z466,z57,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z607]),(0,[z1,z2,z3,z4,z5,z1351])],[(0,[z1,z79,z2,z4,z5,z247])],[(0,[z811,z1,z122,z2,z4,z6]),(0,[z1,z2,z52,z4,z5,z135])],[(0,[z33,z77,z2,z4,z78,z6]),(0,[z1,z50,z241,z4,z5,z6]),(0,[z1,z2,z179,z4,z5,z1040]),(0,[z1,z2,z1352,z4,z5,z6])],[(0,[z1,z990,z212,z3,z4,z5]),(0,[z1,z138,z2,z48,z4,z6]),(0,[z1,z79,z2,z4,z98,z124]),(0,[z1,z1353,z2,z4,z5,z6])],[(0,[z1,z2,z1354,z3,z5,z6]),(0,[z1,z245,z30,z3,z4,z5])],[(0,[z1,z2,z4,z1355,z5,z6]),(0,[z1,z389,z2,z3,z5,z69]),(0,[z1,z79,z9,z2,z4,z566]),(0,[z1,z3,z12,z5,z332,z66]),(0,[z1356,z1,z2,z4,z5,z6])],[(0,[z1,z2,z1357,z4,z5,z6]),(0,[z1,z1358,z2,z3,z4,z5]),(0,[z1,z30,z2,z927,z4,z5]),(0,[z1359,z1,z2,z3,z4,z5])],[(0,[z1,z79,z554,z2,z5,z6]),(0,[z1,z1360,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z324]),(0,[z1,z2,z4,z1210,z5,z6]),(0,[z1,z2,z3,z5,z65,z824])],[(0,[z1,z2,z1361,z4,z5,z6]),(0,[z1,z35,z138,z2,z3,z6]),(0,[z1,z207,z3,z4,z26,z6]),(0,[z1,z2,z4,z535,z5,z97])],[(0,[z1,z207,z9,z3,z4,z26]),(0,[z1,z2,z3,z4,z5,z1362]),(0,[z1,z79,z1201,z4,z5,z6]),(0,[z1,z1363,z2,z3,z4,z5])],[(0,[z1,z2,z3,z5,z1364,z6]),(0,[z1,z2,z4,z14,z5,z352]),(0,[z1,z212,z3,z49,z4,z5]),(0,[z1,z79,z9,z4,z5,z96])],[(0,[z1,z79,z119,z2,z4,z6]),(0,[z90,z2,z4,z14,z5,z134]),(0,[z1,z186,z3,z4,z5,z134]),(0,[z1,z9,z2,z4,z175,z5]),(0,[z1,z287,z2,z4,z5,z97])]],
   [[(0,[z1,z30,z522,z3,z4,z5]),(0,[z1,z79,z2,z4,z5,z1080]),(0,[z1,z38,z2,z5,z145,z6])],[(0,[z1,z2,z3,z1365,z5,z6]),(0,[z1,z2,z82,z235,z5,z6])],[(0,[z47,z232,z2,z4,z5,z6]),(1,[z2,z3,z4,z5,z922]),(0,[z1,z79,z2,z4,z203,z6])],[(0,[z1,z2,z1366,z4,z5,z6]),(0,[z1,z79,z2,z4,z14,z6])],[(0,[z7,z1,z9,z2,z4,z5]),(0,[z1,z3,z8,z4,z5,z6])],[(0,[z1,z1367,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1220])],[(0,[z1,z30,z2,z4,z187,z5]),(0,[z1,z1368,z2,z3,z4,z6]),(0,[z1,z3,z4,z5,z332,z6])],[(0,[z1,z2,z4,z5,z1369,z6]),(0,[z1,z30,z2,z4,z59,z5]),(0,[z1,z186,z4,z14,z5,z6])],[(0,[z1,z1370,z2,z3,z4,z5]),(0,[z1,z2,z4,z14,z472,z6]),(0,[z1,z3,z4,z804,z26,z6]),(0,[z1,z2,z3,z4,z163,z209])],[],[(0,[z13,z126,z4,z14,z5,z6]),(0,[z1371,z1,z2,z4,z5,z6]),(0,[z1,z9,z2,z3,z1253,z5]),(0,[z1,z2,z4,z211,z5,z607])],[(0,[z1,z1372,z2,z3,z4,z5]),(0,[z1,z1373,z2,z3,z4,z5]),(0,[z1,z2,z1374,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z363])],[(0,[z1,z2,z3,z4,z5,z1375]),(0,[z1,z2,z3,z177,z5,z6]),(0,[z1,z2,z224,z4,z5,z1049]),(0,[z1,z9,z2,z17,z4,z5]),(0,[z1,z2,z586,z4,z5,z135])],[(0,[z355,z1,z207,z3,z4,z6]),(0,[z1,z2,z498,z5,z25,z6])],[(0,[z1,z42,z2,z3,z4,z5]),(0,[z1,z30,z4,z14,z5,z570]),(0,[z1,z2,z11,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1376]),(0,[z1,z79,z2,z4,z271,z6]),(0,[z1,z2,z4,z14,z5,z958])],[(0,[z1,z79,z2,z4,z5,z107]),(0,[z1,z2,z3,z1377,z4,z5]),(0,[z1,z2,z3,z4,z1378,z6]),(0,[z1,z79,z2,z4,z246,z6]),(0,[z1,z9,z2,z4,z1204,z5]),(0,[z1,z2,z1379,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z1380]),(0,[z1,z2,z1381,z4,z5,z6]),(0,[z1,z150,z3,z876,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1382])],[],[(0,[z1,z2,z102,z4,z5,z6]),(0,[z99,z79,z2,z15,z5,z6]),(0,[z1,z9,z562,z3,z4,z5]),(0,[z1383,z2,z3,z4,z5,z6]),(0,[z1,z1047,z3,z4,z5,z6]),(0,[z1,z2,z4,z1384,z5,z6])],[(0,[z1,z1385,z3,z4,z5,z6]),(1,[z33,z215,z3,z4,z6]),(0,[z1,z2,z4,z1386,z5,z6]),(0,[z1,z2,z982,z4,z5,z6]),(0,[z1,z2,z4,z1387,z5,z6])],[(0,[z1,z2,z1388,z4,z5,z6]),(0,[z1,z3,z4,z5,z1389,z6]),(0,[z1,z30,z292,z18,z4,z5]),(0,[z1,z110,z186,z3,z5,z6])],[(0,[z1,z79,z2,z4,z572,z6]),(0,[z85,z2,z790,z4,z5,z6]),(0,[z99,z2,z3,z15,z5,z107]),(0,[z89,z2,z3,z4,z5,z922])],[(0,[z1,z2,z3,z876,z5,z6]),(0,[z2,z4,z175,z5,z159,z6])],[(0,[z1390,z1,z2,z3,z4,z5]),(0,[z1,z1391,z2,z3,z4,z6]),(0,[z33,z3,z4,z417,z78,z6]),(0,[z1,z1314,z2,z3,z4,z5]),(0,[z1,z2,z51,z4,z5,z774])],[(0,[z1,z2,z3,z5,z1392,z6]),(0,[z1,z143,z2,z3,z4,z83]),(0,[z162,z1,z79,z2,z4,z61]),(0,[z1,z20,z2,z4,z5,z774])],[(0,[z58,z2,z3,z120,z5,z6]),(0,[z1,z42,z2,z102,z4,z5]),(0,[z1,z123,z2,z3,z4,z5]),(0,[z1,z1393,z2,z4,z5,z6])],[(0,[z13,z136,z126,z3,z4,z5]),(0,[z1,z122,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z1221,z5])],[(0,[z1,z1394,z2,z3,z4,z6]),(0,[z90,z1,z2,z292,z4,z5]),(0,[z1,z30,z2,z276,z4,z5])],[(0,[z1,z1395,z3,z4,z5,z6]),(0,[z1,z79,z2,z4,z5,z168]),(0,[z1,z2,z3,z4,z5,z1396]),(0,[z1,z30,z2,z52,z4,z5]),(0,[z1,z2,z4,z14,z5,z384])],[(0,[z1,z2,z3,z4,z5,z6]),(0,[z58,z1,z35,z30,z3,z5]),(0,[z89,z2,z4,z14,z5,z103]),(0,[z1,z435,z57,z4,z5,z6])],[(0,[z2,z3,z4,z5,z782,z6]),(0,[z1,z298,z2,z3,z5,z315]),(0,[z1,z9,z2,z3,z4,z1378]),(0,[z1,z723,z2,z4,z5,z6]),(0,[z1,z138,z2,z3,z4,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 495) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 495).take 497) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 992).take 456) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1448)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [495, 497, 456] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 121).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 121).take 142).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 263).take 137).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 400).take 112).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [121, 142, 137, 112] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_nil pcend))))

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

end PEqualNP.Outside.L_meta_84419

theorem PEqualNP.Outside.L_meta_84419 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3903383688 * 2 ^ 32 + 3902842880) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3903383688 * 2 ^ 32 + 3902842880) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_84419.solve