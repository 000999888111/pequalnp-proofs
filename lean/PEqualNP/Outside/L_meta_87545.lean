import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_87545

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
  Nat.testBit (3941132480 * 2 ^ 32 + 3907577856) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x40e3637c0b0dc368#64 ++ 0x02071b1be0586e1b#64 ++ 0xe7e7e7fc1f1fc7fd#64 ++ 0xff3f3f3fe0f8fe3f#64 : BitVec 256),
   (0x8a08a8ada562d8a4#64 ++ 0x045045456d2b16c5#64 ++ 0xfa18f8ffe7e3f8ee#64 ++ 0xdfd0c7c7ff3f1fc7#64 : BitVec 256),
   (0x34151516d1b46d02#64 ++ 0x01a0a8a8b68da368#64 ++ 0xfc1f1f1ff9fc7f17#64 ++ 0x6fe0f8f8ffcfe3f8#64 : BitVec 256),
   (0x3f601ec07e0036c1#64 ++ 0x29fb00f603f001b6#64 ++ 0x7fe01fe07e007ff8#64 ++ 0x7bff00ff03f003ff#64 : BitVec 256),
   (0x1fbec0007edb0000#64 ++ 0x98fdf60003f6d800#64 ++ 0xbfffe0007fff801f#64 ++ 0x8dffff0003fffc00#64 : BitVec 256),
   (0xdfdffffb00000000#64 ++ 0x76feffffd8000000#64 ++ 0xdfffffff80000000#64 ++ 0x0efffffffc000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [8, 11]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [7, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x1fbec0007edb0000 0x98fdf60003f6d800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z1 : W := mkw 0x34151516d1b46d02 0x01a0a8a8b68da368 0xfc1f1f1ff9fc7f17 0x6fe0f8f8ffcfe3f8

def z2 : W := mkw 0x3f601ec07e0036c1 0x29fb00f603f001b6 0x7fe01fe07e007ff8 0x7bff00ff03f003ff

def z3 : W := mkw 0x40e3637c0b0dc368 0x02071b1be0586e1b 0xe7e7e7fc1f1fc7fd 0xff3f3f3fe0f8fe3f

def z4 : W := mkw 0x8a08a8ada562d8a4 0x045045456d2b16c5 0xfa18f8ffe7e3f8ee 0xdfd0c7c7ff3f1fc7

def z5 : W := mkw 0xbe1c9c83f4f23c86 0x05f0e4e41fa791e4 0x18181803e0e03802 0x00c0c0c01f0701c0

def z6 : W := mkw 0xdfdffffb00000000 0x76feffffd8000000 0xdfffffff80000000 0x0efffffffc000000

def z7 : W := mkw 0xcbcaeae900000000 0x765e575748000000 0xdbf8f8ff80000000 0x0edfc7c7fc000000

def z8 : W := mkw 0x1415151200000000 0x00a0a8a890000000 0xdc1f1f1f80000000 0x0ee0f8f8fc000000

def z9 : W := mkw 0xdfdfffffa562d8a4 0x76fefffffd2b16c5 0xffffffffe7e3f8ee 0xdfffffffff3f1fc7

def z10 : W := mkw 0x3e151d96f5b47d82 0x01f0a8ecb7ada3ec 0xfe1f1ffffffc7fff 0x7ff0f8ffffffe3ff

def z11 : W := mkw 0xca9fe9bfa562d8a4 0x5654ff4dfd2b16c5 0xfa1ff8ffe7e3f8ee 0xdfd0ffc7ff3f1fc7

def z12 : W := mkw 0xc08be13d816fc92c 0x06045f09ec0b7e49 0x801fe01f81ff8007 0x8400ff00fc0ffc00

def z13 : W := mkw 0xbf603eedff20fee5 0x2dfb01f76ff907f7 0x7fe01ffffe007ff8 0x7bff00fffff003ff

def z14 : W := mkw 0x1f401ec000000000 0x20fa00f600000000 0x5fe01fe000000000 0x0aff00ff00000000

def z15 : W := mkw 0xc09fe13b00000000 0x5604ff09d8000000 0x801fe01f80000000 0x0400ff00fc000000

def z16 : W := mkw 0x002000040b0dc368 0x0001000020586e1b 0x200000001f1fc7fd 0xf100000000f8fe3f

def z17 : W := mkw 0x40c3637800000000 0x02061b1bc0000000 0xc7e7e7fc00000000 0x0e3f3f3fe0000000

def z18 : W := mkw 0x8a28a8adaf6fdbec 0x045145456d7b7edf 0xfa18f8ffffffffff 0xffd0c7c7ffffffff

def z19 : W := mkw 0x3f601ec4ff62fee5 0x29fb00f627fb17f7 0x7fe01fe07fe3fffe 0xfbff00ff03ff1fff

def z20 : W := mkw 0xdfdffffb00db0000 0xf6feffffd806d800 0xdfffffff81ff8007 0x8efffffffc0ffc00

def z21 : W := mkw 0xdffffffb0a090000 0x76ffffffd8504800 0xffffffff9f1f801d 0x8ffffffffcf8fc00

def z22 : W := mkw 0xdffffffb7edb0000 0xfeffffffdbf6d800 0xffffffffffff801f 0x8ffffffffffffc00

def z23 : W := mkw 0x8008a02900428024 0x0400450148021401 0x0000e00000038000 0x8000070000001c00

def z24 : W := mkw 0xbf68bee97e42b6e5 0x2dfb45f74bf215b7 0x7fe0ffe07e03fff8 0xfbff07ff03f01fff

def z25 : W := mkw 0xcbebebfd0b0dc368 0x765f5f5fe8586e1b 0xe7e7e7fc1f1fc7fd 0xff3f3f3fe0f8fe3f

def z26 : W := mkw 0x3500140050002401 0x29a800a002800120 0x0000000000000000 0x0000000000000000

def z27 : W := mkw 0x1fb640007e990000 0x98fdb20003f4c800 0x3fe700007e1c0019 0x09ff380003f0e000

def z28 : W := mkw 0x8008a02da562d8a4 0x040045016d2b16c5 0xa018e01fe7e3f8ee 0xd500c700ff3f1fc7

def z29 : W := mkw 0x9f1c9c83a4621884 0x74f8e4e41d2310c4 0x18181803e0e03802 0x00c0c0c01f0701c0

def z30 : W := mkw 0x009ec00000db0000 0x9004f6000006d800 0x801fe00001ff8007 0x8400ff00000ffc00

def z31 : W := mkw 0x20401ec0000036c1 0x210200f6000001b6 0x40001fe000007fe0 0x720000ff000003ff

def z32 : W := mkw 0x1414000050900000 0x00a0a00002848000 0xbc1f000079fc0017 0x0de0f80003cfe000

def z33 : W := mkw 0x3fbfd516ffff6d02 0x99fdfea8b7fffb68 0xffffff1fffffff1f 0xeffffff8fffffff8

def z34 : W := mkw 0x2040164000002641 0x210200b200000132 0x0000070000000700 0x2000003800000038

def z35 : W := mkw 0x002000000a090000 0x0001000000504800 0x200000001f1f801d 0x8100000000f8fc00

def z36 : W := mkw 0x00000004a562d8a4 0x00000000252b16c5 0x2000000067e3f8ee 0xd1000000033f1fc7

def z37 : W := mkw 0x002000007edb0000 0x8801000003f6d800 0x200000007fff801f 0x8100000003fffc00

def z38 : W := mkw 0x0040024000000000 0x0002001200000000 0x47e007e000000000 0x0a3f003f00000000

def z39 : W := mkw 0xffdffffb74003481 0x7ffeffffdba001a4 0xdfffffffe0003800 0x0effffffff0001c0

def z40 : W := mkw 0x9f1c9c8300000000 0x74f8e4e418000000 0x1818180380000000 0x00c0c0c01c000000

def z41 : W := mkw 0x2001151681246d02 0x010008a8b4092368 0x40001f1f80007f00 0x620000f8fc0003f8

def z42 : W := mkw 0x4083613c010dc128 0x02041b09e0086e09 0x8007e01c011f8005 0x84003f00e008fc00

def z43 : W := mkw 0x2001151681246d02 0x010008a8b4092368 0xe4071f1f991c7f15 0x6f2038f8fcc8e3f8

def z44 : W := mkw 0x3f601ec07edb36c1 0xa9fb00f603f6d9b6 0x7fe01fe07fffffff 0xfbff00ff03ffffff

def z45 : W := mkw 0x0a00088024001080 0x0050004401200084 0x7a0018e0660078e8 0x5bd000c7033003c7

def z46 : W := mkw 0xbf68beedff62fee5 0x2dfb45f76ffb17f7 0xfff8ffffffe3fffe 0xffffc7ffffff1fff

def z47 : W := mkw 0xc0e36bfd8b2ddbec 0x06071b5fec596edf 0xe7e7ffff9f1ffffd 0xff3f3ffffcf8ffff

def z48 : W := mkw 0x40e2626c0b09c268 0x0207131360584e13 0xe3e0e0fc0703c0ec 0xdf1f0707e0381e07

def z49 : W := mkw 0xdffffffb2e4b0000 0xfeffffffd9725800 0xdfffffff86038008 0x8efffffffc301c00

def z50 : W := mkw 0x4041237c0104c368 0x0202091be008261b 0x400007fc000047e0 0x7200003fe000023f

def z51 : W := mkw 0x1f1c800074d20000 0x98f8e40003a69000 0x1818000060e00002 0x00c0c00003070000

def z52 : W := mkw 0x20601ec00a0036c1 0x210300f6005001b6 0x67e01fe01e007ff8 0x7b3f00ff00f003ff

def z53 : W := mkw 0x4083613800000000 0x02041b09c0000000 0x8007e01c00000000 0x04003f00e0000000

def z54 : W := mkw 0x0001011681244902 0x00000808b4092248 0x0000001f80000000 0x00000000fc000000

def z55 : W := mkw 0xc0c37ffb00000000 0x66061bffd8000000 0xc7e7ffff80000000 0x0e3f3ffffc000000

def z56 : W := mkw 0x40e363780a090000 0x02071b1bc0504800 0xe7e7e7fc1f1f801d 0x8f3f3f3fe0f8fc00

def z57 : W := mkw 0x0015011681b44902 0x0000a808b40da248 0x801f001f81fc0007 0x0400f800fc0fe000

def z58 : W := mkw 0x006002400a000240 0x0003001200500012 0x67e007e01e0047f8 0x7b3f003f00f0023f

def z59 : W := mkw 0x202000007e0036c1 0x0901000003f001b6 0x200000007e007ff8 0x7100000003f003ff

def z60 : W := mkw 0xbf1d9d97d1b46d02 0x75f8ececbe8da368 0xfc1f1f1ff9fc7f17 0x6fe0f8f8ffcfe3f8

def z61 : W := mkw 0x7455377ed1b4ef6a 0x03a2a9bbf68da77b 0xfc1f1ffff9fc7ff7 0x7fe0f8ffffcfe3ff

def z62 : W := mkw 0x809ee02d81fbc824 0x9404f7016c0fde41 0x801fe01f81ff8007 0x8400ff00fc0ffc00

def z63 : W := mkw 0xdfdffffb244290a4 0x76feffffd9221485 0xdfffffff860380e8 0x9efffffffc301c07

def z64 : W := mkw 0x1fbec004fffbd8a4 0x98fdf60027ffdec5 0xbfffe0007ffff8ff 0xddffff0003ffffc7

def z65 : W := mkw 0xcbcbfffb00000000 0x765e5fffd8000000 0x43e0ffff80000000 0x021f07fffc000000

def z66 : W := mkw 0x40e3637c0b0dc368 0x02071b1be0586e1b 0x83e7e0fc071f80ed 0x941f3f07e038fc07

def z67 : W := mkw 0x0000000481204800 0x0000000024090240 0xf818181fe1e07806 0x4fc0c0c0ff0f03c0

def z68 : W := mkw 0x40e3637c8b2dcb68 0x02071b1be4596e5b 0xffffffffffffffff 0xffffffffffffffff

def z69 : W := mkw 0x40c3637c010dc368 0x02061b1be0086e1b 0xc007e7fc011fc7e5 0xf6003f3fe008fe3f

def z70 : W := mkw 0x3414140050902400 0x01a0a0a002848120 0xfc1f1f0079fc7f17 0x6fe0f8f803cfe3f8

def z71 : W := mkw 0x3f201c807e0036c1 0x29f900e403f001b6 0x380018007e007ff8 0x71c000c003f003ff

def z72 : W := mkw 0x3f401ec0000036c1 0x21fa00f6000001b6 0x5fe01fe000007fe0 0x7aff00ff000003ff

def z73 : W := mkw 0xffffffffffb47fc3 0x7ffffffffffda3fe 0xfffffffffffc7fff 0x7fffffffffffe3ff

def z74 : W := mkw 0x20200004ffb47fc3 0x0901000027fda3fe 0x200000007ffc7fff 0x7100000003ffe3ff

def z75 : W := mkw 0x3ffedec07edb36c1 0xb9fff6f603f6d9b6 0xffffffe07fffffff 0xffffffff03ffffff

def z76 : W := mkw 0x1f6002407e000240 0x08fb001203f00012 0x7fe007e07e0047f8 0x7bff003f03f0023f

def z77 : W := mkw 0x000000040104c368 0x000000002008261b 0x00000000000047e0 0x700000000000023f

def z78 : W := mkw 0x3400140050002400 0x01a000a002800120 0x7c001f0078007f10 0x6be000f803c003f8

def z79 : W := mkw 0x3f751fd6ffb47fc3 0x29fba8feb7fda3fe 0xffff1ffffffc7fff 0x7ffff8ffffffe3ff

def z80 : W := mkw 0x4097613e81bdc92a 0x0204bb09f40dee49 0x801fe01f81ff8007 0x8400ff00fc0ffc00

def z81 : W := mkw 0x34151512d0b42d02 0x01a0a8a89685a168 0x1c1f1f03f8fc3f13 0x20e0f8f81fc7e1f8

def z82 : W := mkw 0x800028ad8120d8a4 0x040001456c0906c5 0x400018ff800078e0 0x520000c7fc0003c7

def z83 : W := mkw 0x8a08a8a9244290a4 0x0450454549221485 0x7a00f8e06603f8e8 0xdbd007c703301fc7

def z84 : W := mkw 0x20150116d1b46d02 0x0100a808b68da368 0xa01f001ff9fc7f17 0x6500f800ffcfe3f8

def z85 : W := mkw 0x40e343500a0d0348 0x02071a1a8050681a 0x05e70700181c0711 0x202f383800c0e038

def z86 : W := mkw 0xcaebebfdaf6fdbec 0x06575f5fed7b7edf 0xffffffffffffffff 0xffffffffffffffff

def z87 : W := mkw 0x152000005a000000 0x08a9000002d00000 0x05e0000018000010 0x002f000000c00000

def z88 : W := mkw 0xcbdfebfb00000000 0x765eff5fd8000000 0x83ffe0ff80000000 0x041fff07fc000000

def z89 : W := mkw 0xdffffffb0a098268 0x76ffffffd8504c13 0xdfffffff860380e8 0x9efffffffc301c07

def z90 : W := mkw 0x00a240000a090000 0x0005120000504800 0xa7e7e0001f1f801d 0x8d3f3f0000f8fc00

def z91 : W := mkw 0x9fbee02dfffbc824 0x9cfdf7016fffde41 0xbfffe01fffff801f 0x8dffff00fffffc00

def z92 : W := mkw 0x0a08800024420000 0x0050440001221000 0xba18e00067e3800e 0x8dd0c700033f1c00

def z93 : W := mkw 0x35601ec05a0036c1 0x29ab00f602d001b6 0x45e01fe018007ff0 0x722f00ff00c003ff

def z94 : W := mkw 0x0a08800024420000 0x0050440001221000 0x1818000060e00002 0x00c0c00003070000

def z95 : W := mkw 0x3e1d9516f5f66d02 0x01f0eca8b7afb368 0xfe1fff1fffffff1f 0xeff0fff8fffffff8

def z96 : W := mkw 0x20200004dbbdef6a 0x0101000026ddef7b 0x200000007fffffff 0xf100000003ffffff

def z97 : W := mkw 0x8a08a8ad81204800 0x045045456c090240 0xfa18f8ffe1e07806 0x4fd0c7c7ff0f03c0

def z98 : W := mkw 0x1faac0007e4b0000 0x98fd560003f25800 0x3fe0e0007e038018 0x89ff070003f01c00

def z99 : W := mkw 0x15bec0005adb0000 0x98adf60002d6d800 0x85ffe00019ff8017 0x842fff0000cffc00

def z100 : W := mkw 0x1415151681204800 0x00a0a8a8b4090240 0xfc1f1f1fe1e07806 0x4fe0f8f8ff0f03c0

def z101 : W := mkw 0x40e262680a098268 0x0207131340504c13 0x03e0e0e0060380e8 0x901f070700301c07

def z102 : W := mkw 0x1415151681b44902 0x00a0a8a8b40da248 0xdc1f1f1f81fc0007 0x0ee0f8f8fc0fe000

def z103 : W := mkw 0x9fbedc837edb0000 0xfcfdf6e41bf6d800 0xbffff803ffff801f 0x8dffffc01ffffc00

def z104 : W := mkw 0x5fffe37c7fdfc368 0x9affff1be3fefe1b 0xffffe7fc7fffc7ff 0xffffff3fe3fffe3f

def z105 : W := mkw 0x0000000401004000 0x0000000020080200 0xe000001c01004004 0x4f000000e0080200

def z106 : W := mkw 0x7fe37ff87e0036c1 0x2bff1bffc3f001b6 0xffe7fffc7e007ff8 0x7fff3fffe3f003ff

def z107 : W := mkw 0xdfdffffb24420000 0x76feffffd9221000 0xffffffffe7e3800e 0x8fffffffff3f1c00

def z108 : W := mkw 0x3f611fd47f0477c1 0x29fb08fea3f823be 0xffe71ffc7f1c7ffd 0x7fff38ffe3f8e3ff

def z109 : W := mkw 0x41c2424000000000 0x720e121200000000 0x01e0000000000000 0x000f000000000000

def z110 : W := mkw 0x00e242400a090240 0x0007121200504812 0xe7e7e7e01f1fc7fd 0xff3f3f3f00f8fe3f

def z111 : W := mkw 0xc09fe13f81b44902 0x5604ff09fc0da248 0x801fe01f81fc0007 0x0400ff00fc0fe000

def z112 : W := mkw 0x9f48bee900000000 0x24fa45f748000000 0xdff8ffff80000000 0x0effc7fffc000000

def z113 : W := mkw 0x346016405a002640 0x01a300b202d00132 0x7fe01fe07e007ff8 0x7bff00ff03f003ff

def z114 : W := mkw 0x74f7777edbbdef6a 0x03a7bbbbf6ddef7b 0xffffffffffffffff 0xffffffffffffffff

def z115 : W := mkw 0x34141402d0b02c02 0x01a0a0a016858160 0x7c181f03f8e07f12 0x6be0c0f81fc703f8

def z116 : W := mkw 0x1fbec0007edb0000 0x98fdf60003f6d800 0x1dff000078fc0013 0x00eff80003c7e000

def z117 : W := mkw 0x0000202c0100c020 0x0000010160080601 0xe200e0fc0703c0ec 0xdf100707e0381e07

def z118 : W := mkw 0x002000000a0d0348 0x000100000050681a 0x00000000181c0711 0x2000000000c0e038

def z119 : W := mkw 0x4bebe37c2f4fc368 0x9a5f5f1be17a7e1b 0xe7e7e7fc1f1fc7fd 0xff3f3f3fe0f8fe3f

def z120 : W := mkw 0x4aebe37c2f4fc368 0x02575f1be17a7e1b 0xffffe7fc7fffc7ff 0xffffff3fe3fffe3f

def z121 : W := mkw 0x60e3637cdbbdef6a 0x03071b1be6ddef7b 0xe7e7e7fc7fffffff 0xff3f3f3fe3ffffff

def z122 : W := mkw 0x20000004d1b46d02 0x01000000268da368 0x2000000079fc7f17 0x6100000003cfe3f8

def z123 : W := mkw 0x2000140000002400 0x010000a000000120 0x40001f0000007f00 0x620000f8000003f8

def z124 : W := mkw 0xd5dff77b00000000 0x76aeffbbd8000000 0x85ffe71f80000000 0x042fff38fc000000

def z125 : W := mkw 0x55d7575200000000 0x72aebaba90000000 0x05e7070000000000 0x002f383800000000

def z126 : W := mkw 0x8a08a8a900000000 0x0450454548000000 0xda18f8ff80000000 0x0ed0c7c7fc000000

def z127 : W := mkw 0xd4553ffb00000000 0x66a2a9ffd8000000 0xdc1f1fff80000000 0x0ee0f8fffc000000

def z128 : W := mkw 0x0baac0002e4b0000 0x985d560001725800 0x03e0e00006038008 0x801f070000301c00

def z129 : W := mkw 0xf4553fffd1b46d02 0x67a2a9fffe8da368 0xfc1f1ffff9fc7f17 0x6fe0f8ffffcfe3f8

def z130 : W := mkw 0x3f001c8074003481 0x29f800e403a001a4 0x7a0018e0660078e8 0x5bd000c7033003c7

def z131 : W := mkw 0x1f00000000000000 0x00f8000000000000 0x1fe0000000000000 0x08ff000000000000

def z132 : W := mkw 0x3fe25ec07e0936c1 0x29ff12f603f049b6 0xffe7ffe07f1ffffd 0xffff3fff03f8ffff

def z133 : W := mkw 0x40c2626800000000 0x0206131340000000 0x03e0e0e000000000 0x001f070700000000

def z134 : W := mkw 0xdfffffff0b0dc368 0x76fffffff8586e1b 0xffffffff9f1fc7fd 0xfffffffffcf8fe3f

def z135 : W := mkw 0x3415151250942502 0x01a0a8a89284a128 0xdc1f1f1f981c0711 0x2ee0f8f8fcc0e038

def z136 : W := mkw 0x0000000000000000 0x0000000000000000 0x6400070018004710 0x6b20003800c00238

def z137 : W := mkw 0x4083613c010dc128 0x02041b09e0086e09 0xe207e0fc071fc0ed 0xdf103f07e038fe07

def z138 : W := mkw 0x5fd75fd200000000 0x72febafe90000000 0x5fe71fe000000000 0x0aff38ff00000000

def z139 : W := mkw 0xcaeaeae92e4b92ec 0x0657575749725c97 0x03e0e0e0060380e8 0x901f070700301c07

def z140 : W := mkw 0x55f757525a990000 0xfaafbaba92d4c800 0x05e70700181c0011 0x002f383800c0e000

def z141 : W := mkw 0x34351516ffb47fc3 0x09a1a8a8b7fda3fe 0xfc1f1f1ffffc7fff 0x7fe0f8f8ffffe3ff

def z142 : W := mkw 0x0000202ca562d8a4 0x00000101652b16c5 0xe200e0fc67e3f8ee 0xdf100707e33f1fc7

def z143 : W := mkw 0x1fbec0002e4b0000 0x98fdf60001725800 0x9fffe00006038008 0x8cffff0000301c00

def z144 : W := mkw 0x00401ec000000000 0x200200f600000000 0x40001fe000000000 0x020000ff00000000

def z145 : W := mkw 0xdffffffffffbd8a4 0xfeffffffffffdec5 0xfffffffffffff8ff 0xdfffffffffffffc7

def z146 : W := mkw 0x14b640005a990000 0x00a5b20002d4c800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z147 : W := mkw 0x34141402d0b02c02 0x01a0a0a016858160 0x18181803e0e03802 0x00c0c0c01f0701c0

def z148 : W := mkw 0x3f689ec07e4236c1 0x29fb44f603f211b6 0xfff8ffe07fe3fffe 0xffffc7ff03ff1fff

def z149 : W := mkw 0xd5d77ffb00000000 0x76aebbffd8000000 0x45e71fff80000000 0x022f38fffc000000

def z150 : W := mkw 0x0b600ac02e0012c1 0x285b005601700096 0x67e007e01e0047f8 0x7b3f003f00f0023f

def z151 : W := mkw 0xcbcaeae900000000 0x765e575748000000 0x03e0e0e000000000 0x001f070700000000

def z152 : W := mkw 0x34141406d1b46d02 0x01a0a0a0368da368 0x38181803f9fc7f17 0x61c0c0c01fcfe3f8

def z153 : W := mkw 0x8008a02d8162c824 0x040045016c0b1641 0xf818f81fe1e3f806 0xcfc0c7c0ff0f1fc0

def z154 : W := mkw 0x1fbfc1147fdf4100 0x98fdfe08a3fefa08 0xffffe71c7fffc71f 0xefffff38e3fffe38

def z155 : W := mkw 0x1400000050000000 0x00a0000002800000 0x3c00000078000010 0x09e0000003c00000

def z156 : W := mkw 0x60413ffc0104f7e9 0x230209ffe00827bf 0x40001ffc00007fe0 0x720000ffe00003ff

def z157 : W := mkw 0xbf689ec1fe623ec5 0x2dfb44f60ff311f6 0x7ff81fe3fee07ffa 0x7bffc0ff1ff703ff

def z158 : W := mkw 0x3f2014007e002400 0x09f900a003f00120 0x7fe01f007e007f18 0x6bff00f803f003f8

def z159 : W := mkw 0x00200004fffbd8a4 0x8801000027ffdec5 0x200000007ffff8ff 0xd100000003ffffc7

def z160 : W := mkw 0xffdfffffd1b46d02 0x77fefffffe8da368 0xfffffffff9fc7f17 0x6fffffffffcfe3f8

def z161 : W := mkw 0x9f1cbcab00000000 0x74f8e5e558000000 0xda18f8ff80000000 0x0ed0c7c7fc000000

def z162 : W := mkw 0x3fbec0007edb36c1 0x99fdf60003f6d9b6 0xbfffe0007fffffff 0xfdffff0003ffffff

def z163 : W := mkw 0x00200004af6fdbec 0x00010000257b7edf 0x200000007fffffff 0xf100000003ffffff

def z164 : W := mkw 0x9fbee8adfffbd8a4 0x9cfdf7456fffdec5 0xfffff8fffffff8ff 0xdfffffc7ffffffc7

def z165 : W := mkw 0x0a000884a5205880 0x00500044252902c4 0xfa1818ffe7e078ee 0x5fd0c0c7ff3f03c7

def z166 : W := mkw 0x3fbfd5127edf2502 0x99fdfea893f6f928 0xbfffe7007fff871f 0xadffff3803fffc38

def z167 : W := mkw 0x0baac0002e4b0000 0x985d560001725800 0xbbf8e00067e3800e 0x8ddfc700033f1c00

def z168 : W := mkw 0xfffffffb7e0036c1 0x7fffffffdbf001b6 0xfffffffffe007ff8 0x7ffffffffff003ff

def z169 : W := mkw 0x8a08a8ad8120d8a4 0x045045456c0906c5 0xda18f8ff800078e0 0x5ed0c7c7fc0003c7

def z170 : W := mkw 0x3415151250942502 0x01a0a8a89284a128 0x04070700181c0711 0x2020383800c0e038

def z171 : W := mkw 0x40e3637c0b0dc368 0x02071b1be0586e1b 0x45e707fc181c47f1 0x722f383fe0c0e23f

def z172 : W := mkw 0x74f757525a9d274a 0x03a7baba92d4e93a 0x05e70700181c0711 0x202f383800c0e038

def z173 : W := mkw 0x8a08a8a9244290a4 0x0450454549221485 0x0200e0e0060380e8 0x9010070700301c07

def z174 : W := mkw 0xdfdfffff010dc128 0x76fefffff8086e09 0xdfffffff811f8005 0x8efffffffc08fc00

def z175 : W := mkw 0x8a088881a4621884 0x045044440d2310c4 0x18181803e0e03802 0x00c0c0c01f0701c0

def z176 : W := mkw 0x0014000000900000 0x0000a00000048000 0x801f000001fc0007 0x0400f800000fe000

def z177 : W := mkw 0x4061237c0b04c368 0x0203091be058261b 0x67e007fc1e0047f8 0x7b3f003fe0f0023f

def z178 : W := mkw 0x8000088180201884 0x040000440c0100c4 0x0000180380003800 0x000000c01c0001c0

def z179 : W := mkw 0x2001151681246d02 0x010008a8b4092368 0xf8181f1fe1e07f06 0x6fc0c0f8ff0f03f8

def z180 : W := mkw 0x00000000244290a4 0x0000000001221485 0x00000000060380e8 0x9000000000301c07

def z181 : W := mkw 0x3f551fd6d1b46d02 0x21faa8feb68da368 0xffff1ffff9fc7f17 0x6ffff8ffffcfe3f8

def z182 : W := mkw 0x5fffd7527edb0000 0xfafffeba93f6d800 0xbfffe7007fff801f 0x8dffff3803fffc00

def z183 : W := mkw 0x40c3637c01044100 0x02061b1be0082208 0xe7e7e7fc191c4715 0x6f3f3f3fe0c8e238

def z184 : W := mkw 0x0a0028ac2500d0a0 0x0050014561280685 0xfa00f8fc6703f8ec 0xdfd007c7e3381fc7

def z185 : W := mkw 0x0000000000db0000 0x800000000006d800 0x0000000001ff8007 0x80000000000ffc00

def z186 : W := mkw 0x8a1da9bfa5f6d9a6 0x0450ed4dfd2fb6cd 0xfa1ff8ffe7fff8ef 0xdfd0ffc7ff3fffc7

def z187 : W := mkw 0x3f751fd27e0036c1 0x29fba8fe93f001b6 0xffff1ffffe007ff8 0x7ffff8fffff003ff

def z188 : W := mkw 0x3f151d96f5b47d83 0x29f8a8ecb7ada3ec 0xfc1f1f1ff9fc7f17 0x6fe0f8f8ffcfe3f8

def z189 : W := mkw 0x5fe37ffc0b0dc368 0x22ff1bffe0586e1b 0xffe7fffc1f1fc7fd 0xffff3fffe0f8fe3f

def z190 : W := mkw 0x1414000000000000 0x00a0a00000000000 0x9c1f000000000000 0x0ce0f80000000000

def z191 : W := mkw 0x00a240000a090000 0x0005120000504800 0x03e0e00006038008 0x801f070000301c00

def z192 : W := mkw 0xca49bfffa562d8a4 0x66524dfffd2b16c5 0xfa18ffffe7e3f8ee 0xdfd0c7ffff3f1fc7

def z193 : W := mkw 0xc0413ffb00000000 0x660209ffd8000000 0x40001fff80000000 0x020000fffc000000

def z194 : W := mkw 0xdfdfffff0100c020 0x76fefffff8080601 0xffffffff8703c0ec 0xdffffffffc381e07

def z195 : W := mkw 0xdfdffffb74d20000 0xfefeffffdba69000 0xdfffffffe0e00002 0x0effffffff070000

def z196 : W := mkw 0xdffffffb2e0012c1 0x7effffffd9700096 0xdfffffff860000e8 0x1efffffffc300007

def z197 : W := mkw 0xbf7c9ec37e0036c1 0x7dfbe4f61bf001b6 0x7ff81fe3fe007ff8 0x7bffc0ff1ff003ff

def z198 : W := mkw 0x8a08a8ada562d8a4 0x045045456d2b16c5 0x4200f8ff8603f8e8 0xd21007c7fc301fc7

def z199 : W := mkw 0x1f9fd51200000000 0x10fcfea890000000 0xdfffff1f80000000 0x0efffff8fc000000

def z200 : W := mkw 0x15b640005a990000 0x98adb20002d4c800 0x05e70000181c0011 0x002f380000c0e000

def z201 : W := mkw 0x74f7777e5b9de76a 0x03a7bbbbf2dcef3b 0xe7e7e7fc1f1fc7fd 0xff3f3f3fe0f8fe3f

def z202 : W := mkw 0x1fbee02c7fdbc020 0x98fdf70163fede01 0xffffe0fc7fffc0ff 0xdfffff07e3fffe07

def z203 : W := mkw 0x9f1c8881f4f21884 0x9cf8e4440fa790c4 0x18181803e0e03802 0x00c0c0c01f0701c0

def z204 : W := mkw 0x0001011481244900 0x00000808a4092248 0xfc1f1f1ff9fc7f17 0x6fe0f8f8ffcfe3f8

def z205 : W := mkw 0xdfdffffb24001080 0x76feffffd9200084 0xffffffffe60078e8 0x5fffffffff3003c7

def z206 : W := mkw 0x2000000050002400 0x0100000002800120 0x2000000078007f10 0x6100000003c003f8

def z207 : W := mkw 0x8b68aaedaf62dae5 0x2c5b45576d7b16d7 0xfbf8f8ffe7e3f8ee 0xdfdfc7c7ff3f1fc7

def z208 : W := mkw 0x1fa240007e090000 0x08fd120003f04800 0xbfe7e0007f1f801d 0x8dff3f0003f8fc00

def z209 : W := mkw 0x0015011681b44902 0x0000a808b40da248 0xe41f071f99fc4717 0x6f20f838fccfe238

def z210 : W := mkw 0xca8be9bda56fd9ac 0x06545f4ded2b7ecd 0xfa1ff8ffe7fff8ef 0xdfd0ffc7ff3fffc7

def z211 : W := mkw 0x34151516d1b46d02 0x01a0a8a8b68da368 0x841f071f99fc0717 0x2420f838fccfe038

def z212 : W := mkw 0x0a088004a5624800 0x00504400252b1240 0xfa18f81fe7e3f80e 0xcfd0c7c0ff3f1fc0

def z213 : W := mkw 0xcbcbebf900000000 0x765e5f5fc8000000 0xc7e7e7fc00000000 0x0e3f3f3fe0000000

def z214 : W := mkw 0x40e363780a0d8368 0x02071b1bc0506c1b 0x07e7e7e01e1f87f9 0xb03f3f3f00f0fc3f

def z215 : W := mkw 0x1f9ec00000000000 0x10fcf60000000000 0x9fffe00000000000 0x0cffff0000000000

def z216 : W := mkw 0x1415151250900000 0x00a0a8a892848000 0xfc1f1f1ff9fc0017 0x0fe0f8f8ffcfe000

def z217 : W := mkw 0x40f7637e8bbdcb6a 0x0207bb1bf45dee5b 0xe7ffe7ff9fffc7ff 0xff3fff3ffcfffe3f

def z218 : W := mkw 0x8a08888124421084 0x0450444409221084 0x0000000000000000 0x0000000000000000

def z219 : W := mkw 0x1e1c800074d20000 0x00f0e40003a69000 0xbe1fe0007fff801f 0x8df0ff0003fffc00

def z220 : W := mkw 0x55f757520a0d0348 0x72afbaba9050681a 0x05e70700181c0711 0x202f383800c0e038

def z221 : W := mkw 0x3f611fd6ff247fc3 0x29fb08feb7f923fe 0x7fe01ffffe007ff8 0x7bff00fffff003ff

def z222 : W := mkw 0xfeffffffffffffee 0x07f7ffffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z223 : W := mkw 0xdffffffb0a0d0348 0x76ffffffd850681a 0xdfffffff981c0711 0x2efffffffcc0e038

def z224 : W := mkw 0xffdfffff81246d02 0x77fefffffc092368 0xdfffffff80007f00 0x6efffffffc0003f8

def z225 : W := mkw 0x1f1c800000000000 0x10f8e40000000000 0x1818000000000000 0x00c0c00000000000

def z226 : W := mkw 0x1f2000007e000000 0x08f9000003f00000 0x3fe000007e000018 0x09ff000003f00000

def z227 : W := mkw 0xdf413ffb00000000 0x66fa09ffd8000000 0x5fe01fff80000000 0x0aff00fffc000000

def z228 : W := mkw 0x20011516d1b46d02 0x010008a8b68da368 0x60001f1ff9fc7f17 0x630000f8ffcfe3f8

def z229 : W := mkw 0x3fbec004ffff6d02 0x99fdf60027fffb68 0xbfffe0007fffff1f 0xedffff0003fffff8

def z230 : W := mkw 0x1f9ec00074db0000 0x98fcf60003a6d800 0x981fe00061ff8007 0x84c0ff00030ffc00

def z231 : W := mkw 0x20000004d1b46d02 0x01000000268da368 0xf818181ff9fc7f17 0x6fc0c0c0ffcfe3f8

def z232 : W := mkw 0x7f613ffc7f04f7e9 0x2bfb09ffe3f827bf 0x7fe01ffc7e007ff8 0x7bff00ffe3f003ff

def z233 : W := mkw 0x0014000280b00802 0x0000a00014058040 0x0018000380e00002 0x0000c0001c070000

def z234 : W := mkw 0x0001011401044100 0x00000808a0082208 0xe407071c191c4715 0x6f203838e0c8e238

def z235 : W := mkw 0x3f1c9c8074d23481 0xb9f8e4e403a691a4 0x1818180060e03802 0x00c0c0c0030701c0

def z236 : W := mkw 0x15b640005a990000 0x98adb20002d4c800 0xbdff000079fc0017 0x0deff80003cfe000

def z237 : W := mkw 0x0060226c0b00c260 0x0003011360580613 0xe7e0e7fc1f03c7fc 0xff3f073fe0f81e3f

def z238 : W := mkw 0x4097411200000000 0x5204ba0890000000 0x0007000000000000 0x0000380000000000

def z239 : W := mkw 0x1f9ec00000db0000 0x90fcf6000006d800 0x9fffe00001ff8007 0x8cffff00000ffc00

def z240 : W := mkw 0x1f9ec00074d20000 0x98fcf60003a69000 0x9fffe00060e00002 0x0cffff0003070000

def z241 : W := mkw 0x206002407e0036c1 0x0903001203f001b6 0x67e007e07e007ff8 0x7b3f003f03f003ff

def z242 : W := mkw 0x3f6016407e002641 0x29fb00b203f00132 0x3fe007007e000718 0x29ff003803f00038

def z243 : W := mkw 0xc09fe13b00db0000 0xd604ff09d806d800 0x801fe01f81ff8007 0x8400ff00fc0ffc00

def z244 : W := mkw 0x3f141c82f4b03c83 0x29f8a0e417a581e4 0x18181803e0e03802 0x00c0c0c01f0701c0

def z245 : W := mkw 0xdffffffb0a000240 0x76ffffffd8500012 0xffffffff9e0047f8 0x7ffffffffcf0023f

def z246 : W := mkw 0x20200004ffff6d02 0x8901000027fffb68 0x200000007fffff1f 0xe100000003fffff8

def z247 : W := mkw 0x0a08800000000000 0x0050440000000000 0x9a18e00000000000 0x0cd0c70000000000

def z248 : W := mkw 0x6041377e8124ef6a 0x030209bbf409277b 0x40001fff80007fe0 0x720000fffc0003ff

def z249 : W := mkw 0x0000000481204800 0x0000000024090240 0x2000000061e07806 0x41000000030f03c0

def z250 : W := mkw 0x2000000050942502 0x010000000284a128 0x00000000181c0711 0x2000000000c0e038

def z251 : W := mkw 0x1415151601044100 0x00a0a8a8b0082208 0xfc1f1f1f991c4715 0x6fe0f8f8fcc8e238

def z252 : W := mkw 0x55f7777e0b0dc368 0x72afbbbbf0586e1b 0xe7e7e7fc1f1fc7fd 0xff3f3f3fe0f8fe3f

def z253 : W := mkw 0x349fd516d1ff6d02 0x91a4fea8b68ffb68 0xfc1fff1ff9ffff17 0xefe0fff8ffcffff8

def z254 : W := mkw 0x1400140000000000 0x00a000a000000000 0x5c001f0000000000 0x0ae000f800000000

def z255 : W := mkw 0x0000000481b44902 0x00000000240da248 0x0000000001fc0007 0x00000000000fe000

def z256 : W := mkw 0x3414140250902402 0x01a0a0a012848120 0x0000000000000000 0x0000000000000000

def z257 : W := mkw 0x8a08a8ada562d8a4 0x045045456d2b16c5 0x9818f81fe1e3b806 0x84c0c7c0ff0f1dc0

def z258 : W := mkw 0x00bec0000adb0000 0x9005f6000056d800 0xa7ffe0001fff801f 0x8d3fff0000fffc00

def z259 : W := mkw 0x3f001c8074003481 0x29f800e403a001a4 0x1800180060003800 0x00c000c0030001c0

def z260 : W := mkw 0xdfdfffff8162c824 0x76fefffffc0b1641 0xdfffffff81e38006 0x8efffffffc0f1c00

def z261 : W := mkw 0x356016405a002641 0x29ab00b202d00132 0x05e0070018000710 0x202f003800c00038

def z262 : W := mkw 0x4be36bfc2f0dd3e9 0x2a5f1b5fe1786e9f 0xe7e7e7fc1f1fc7fd 0xff3f3f3fe0f8fe3f

def z263 : W := mkw 0x0001011000040100 0x0000080880002008 0x04070700181c0711 0x2020383800c0e038

def z264 : W := mkw 0x202000005a002641 0x0901000002d00132 0x0000000018000710 0x2000000000c00038

def z265 : W := mkw 0x40c3637c010dc128 0x02061b1be0086e09 0xc7e7e7fc011f8005 0x8e3f3f3fe008fc00

def z266 : W := mkw 0x15b640007edb0000 0x98adb20003f6d800 0x25e700007fff801f 0x812f380003fffc00

def z267 : W := mkw 0x4061237c0b0dc368 0x0203091be0586e1b 0x600007fc1f1fc7fd 0xf300003fe0f8fe3f

def z268 : W := mkw 0x006103540b044340 0x0003081aa058221a 0xe7e707fc1f1c47fd 0x7f3f383fe0f8e23f

def z269 : W := mkw 0xdfcafee900000000 0x76fe57f748000000 0x5fe0ffe000000000 0x0aff07ff00000000

def z270 : W := mkw 0x1f601ec02e0012c1 0x28fb00f601700096 0x5fe01fe0060000e8 0x1aff00ff00300007

def z271 : W := mkw 0xdfdffffba4621884 0x76feffffdd2310c4 0xdfffffffe0e03802 0x0effffffff0701c0

def z272 : W := mkw 0x0a08800024420000 0x0050440001221000 0x0200e00006038008 0x8010070000301c00

def z273 : W := mkw 0x0001151200000000 0x000008a890000000 0x40001f1f80000000 0x020000f8fc000000

def z274 : W := mkw 0xdf5dbffb00000000 0x76faedffd8000000 0x58181fff80000000 0x02c0c0fffc000000

def z275 : W := mkw 0x1414140200000000 0x00a0a0a010000000 0x1818180380000000 0x00c0c0c01c000000

def z276 : W := mkw 0x3e001c8074003480 0x01f000e403a001a4 0x7e001fe07e007ff8 0x7bf000ff03f003ff

def z277 : W := mkw 0xffdffffb50942502 0x77feffffda84a128 0xdfffffff981c0711 0x2efffffffcc0e038

def z278 : W := mkw 0x1fbec0005a990000 0x98fdf60002d4c800 0x9fffe000181c0011 0x0cffff0000c0e000

def z279 : W := mkw 0x2b601ec02e0036c1 0x295b00f6017001b6 0x43e01fe006007fe8 0x721f00ff003003ff

def z280 : W := mkw 0xffdffffb000036c1 0x77feffffd80001b6 0xdfffffff80007fe0 0x7efffffffc0003ff

def z281 : W := mkw 0x2a401ec0240036c1 0x215200f6012001b6 0x7a001fe066007fe8 0x7bd000ff033003ff

def z282 : W := mkw 0x1fbec0047fdfc368 0x98fdf60023fefe1b 0xbfffe0007fffc7ff 0xfdffff0003fffe3f

def z283 : W := mkw 0x40c3637c0100c020 0x02061b1be0080601 0xe7e7e7fc0703c0ec 0xdf3f3f3fe0381e07

def z284 : W := mkw 0x40e3637c0b0dc368 0x02071b1be0586e1b 0x43e0e7fc0603c7e8 0xf21f073fe0301e3f

def z285 : W := mkw 0x002000000a000000 0x0001000000500000 0x27e000001e000018 0x093f000000f00000

def z286 : W := mkw 0x1ffecac07edb12c1 0xb8fff65603f6d896 0xbfffe0e07fff80ff 0x9dffff0703fffc07

def z287 : W := mkw 0x20000000d0b02c02 0x0100000006858160 0x0000000060e03802 0x00000000030701c0

def z288 : W := mkw 0xcbeaeae90a098268 0x765f575748504c13 0x03e0e0e0060380e8 0x901f070700301c07

def z289 : W := mkw 0x00a240007edb0000 0x8805120003f6d800 0xa7e7e0007fff801f 0x8d3f3f0003fffc00

def z290 : W := mkw 0x0b600ac02e0012c1 0x285b005601700096 0x03e000e0060000e8 0x101f000700300007

def z291 : W := mkw 0x9f9edc8300000000 0x74fcf6e418000000 0x9ffff80380000000 0x0cffffc01c000000

def z292 : W := mkw 0x8008a02d8162c824 0x040045016c0b1641 0x8018e01f81e38006 0x8400c700fc0f1c00

def z293 : W := mkw 0x74f75756dbbd6f4a 0x03a7babab6ddeb7a 0xfdff1f1ff9fc7f17 0x6feff8f8ffcfe3f8

def z294 : W := mkw 0x01a240000a090000 0x980d120000504800 0x01e0000000000000 0x000f000000000000

def z295 : W := mkw 0x9f28a8adff62d8a4 0x0cf945456ffb16c5 0xfff8f8ffffe3f8fe 0xdfffc7c7ffff1fc7

def z296 : W := mkw 0x3f1d9516f5f66d02 0x99f8eca8b7afb368 0xfc1f1f1ff9fc7f17 0x6fe0f8f8ffcfe3f8

def z297 : W := mkw 0x14140004d1b04800 0x00a0a000268d8240 0xfc1f181ff9fc7817 0x4fe0f8c0ffcfe3c0

def z298 : W := mkw 0x1f2008807e001080 0x08f9004403f00084 0x7fe018e07e0078f8 0x5bff00c703f003c7

def z299 : W := mkw 0xbf08bcadf562fca5 0x2df845e56fab17e5 0xfa18f8ffe7e3f8ee 0xdfd0c7c7ff3f1fc7

def z300 : W := mkw 0x0a088004a562d8a4 0x00504400252b16c5 0xba18e00067e3f8ee 0xddd0c700033f1fc7

def z301 : W := mkw 0x35751756dbb46f43 0x29aba8bab6dda37a 0xfdff1f1ff9fc7f17 0x6feff8f8ffcfe3f8

def z302 : W := mkw 0x40e3637caf6fdbec 0x02071b1be57b7edf 0xe7e7e7fc7fffffff 0xff3f3f3fe3ffffff

def z303 : W := mkw 0x001c800000d20000 0x9000e40000069000 0x0018000000e00002 0x0000c00000070000

def z304 : W := mkw 0x5fdfe37800000000 0x12feff1bc0000000 0xdfffe7fc00000000 0x0effff3fe0000000

def z305 : W := mkw 0x35b75516dbbd6d02 0x99adbaa8b6ddeb68 0xfdff1f1ff9fc7f17 0x6feff8f8ffcfe3f8

def z306 : W := mkw 0xaa09bdbfa566fda6 0x05504dedfd2b37ed 0xfa18ffffe7e3ffee 0xffd0c7ffff3f1fff

def z307 : W := mkw 0x3f9fd516d1b46d02 0x11fcfea8b68da368 0xffffff1ff9fc7f17 0x6ffffff8ffcfe3f8

def z308 : W := mkw 0xcbcaeaeda562d8a4 0x765e57576d2b16c5 0xfbf8f8ffe7e3f8ee 0xdfdfc7c7ff3f1fc7

def z309 : W := mkw 0x9e1dbdbfa562d8a4 0x04f0ededfd2b16c5 0xfe1fffffe7e3f8ee 0xdff0ffffff3f1fc7

def z310 : W := mkw 0xbf1c9c83d0b02c02 0x75f8e4e41e858160 0x18181803e0e03802 0x00c0c0c01f0701c0

def z311 : W := mkw 0x8a08a8a9244290a4 0x0450454549221485 0xda18f8ff860380e8 0x9ed0c7c7fc301c07

def z312 : W := mkw 0x8b68aae92e4292e5 0x2c5b455749721497 0x03e0e0e0060380e8 0x901f070700301c07

def z313 : W := mkw 0xc0402ae900000000 0x6602015748000000 0x000000e000000000 0x0000000700000000

def z314 : W := mkw 0x9f9ee8a900000000 0x14fcf74548000000 0xdffff8ff80000000 0x0effffc7fc000000

def z315 : W := mkw 0x54d7777a00000000 0x02a6bbbbd0000000 0xdfffffff80000000 0x0efffffffc000000

def z316 : W := mkw 0x0000000000000000 0x0000000000000000 0xd818181f80000000 0x0ec0c0c0fc000000

def z317 : W := mkw 0xc001213b00000000 0x46000909d8000000 0x0000001f80000000 0x00000000fc000000

def z318 : W := mkw 0x0000202c8120c820 0x0000010164090641 0xfa18f8ffe7e3f8ee 0xdfd0c7c7ff3f1fc7

def z319 : W := mkw 0x1f1c800074d20000 0x98f8e40003a69000 0xbc1f000079fc0017 0x0de0f80003cfe000

def z320 : W := mkw 0x0baac0007edb0000 0x985d560003f6d800 0x23e0e0007fff801f 0x811f070003fffc00

def z321 : W := mkw 0x34351516ffff6d02 0x89a1a8a8b7fffb68 0xfc1f1f1fffffff1f 0xefe0f8f8fffffff8

def z322 : W := mkw 0xffdffffb50002400 0x77feffffda800120 0xfffffffff8007f10 0x6fffffffffc003f8

def z323 : W := mkw 0x1fbec0007e000000 0x18fdf60003f00000 0xbfffe0007e000018 0x0dffff0003f00000

def z324 : W := mkw 0xb4153dbfd1b4fda6 0x05a0a9edfe8da7ed 0xfc1f1ffff9fc7ff7 0x7fe0f8ffffcfe3ff

def z325 : W := mkw 0x800028ada562d8a4 0x040001456d2b16c5 0x600018ffe7e3f8ee 0xd30000c7ff3f1fc7

def z326 : W := mkw 0x3415151250002400 0x01a0a8a892800120 0xfc1f1f1ff8007f10 0x6fe0f8f8ffc003f8

def z327 : W := mkw 0xcbeaeae92e0012c1 0x7e5f575749700096 0x03e0e0e0060000e8 0x101f070700300007

def z328 : W := mkw 0x0000202800000000 0x0000010140000000 0xc200e0fc00000000 0x0e100707e0000000

def z329 : W := mkw 0x00a2602c0b09c020 0x0005130160584e01 0xe7e7e0fc1f1fc0fd 0xdf3f3f07e0f8fe07

def z330 : W := mkw 0x60e37ffc0b0df7e9 0x23071bffe0586fbf 0xe7e7fffc1f1ffffd 0xff3f3fffe0f8ffff

def z331 : W := mkw 0x3f7c9ec07ed236c1 0xb9fbe4f603f691b6 0x7ff81fe07ee07ffa 0x7bffc0ff03f703ff

def z332 : W := mkw 0x4beae2682e4b8268 0x9a5f571341725c13 0x03e0e0e0060380e8 0x901f070700301c07

def z333 : W := mkw 0xdfdfffff01044100 0x76fefffff8082208 0xffffffff991c4715 0x6ffffffffcc8e238

def z334 : W := mkw 0x40a3613c0b0dc368 0x02051b09e0586e1b 0xa007e01c1f1fc7fd 0xf5003f00e0f8fe3f

def z335 : W := mkw 0x8a088885a5625884 0x045044442d2b12c4 0xf818181fe1e07806 0x4fc0c0c0ff0f03c0

def z336 : W := mkw 0x1fbec8807edb1080 0x98fdf64403f6d884 0xfffff8e07ffff8ff 0xdfffffc703ffffc7

def z337 : W := mkw 0x9fbec881fefb1884 0x9cfdf6440ff7d8c4 0xbffff803ffffb81f 0x8dffffc01ffffdc0

def z338 : W := mkw 0x0000000481204800 0x0000000024090240 0x4000181f80007800 0x420000c0fc0003c0

def z339 : W := mkw 0x3400140050002400 0x01a000a002800120 0x0400070018000710 0x2020003800c00038

def z340 : W := mkw 0xffdffffbd0b02c02 0x77feffffde858160 0xdfffffffe0e03802 0x0effffffff0701c0

def z341 : W := mkw 0x8a08a8ada562d8a4 0x045045456d2b16c5 0x2200e0e067e3f8ee 0xd1100707033f1fc7

def z342 : W := mkw 0x1414000050900000 0x00a0a00002848000 0x04070000181c0011 0x0020380000c0e000

def z343 : W := mkw 0x3f1c9402f4f22c02 0x99f8e4a017a79160 0x18181803e0e03802 0x00c0c0c01f0701c0

def z344 : W := mkw 0x0000000000000000 0x0000000000000000 0x620000e0060040e8 0x5b10000700300207

def z345 : W := mkw 0xbf089c81f4623c85 0x2df844e40fa311e4 0x18181803e0e03802 0x00c0c0c01f0701c0

def z346 : W := mkw 0x1540164000000000 0x20aa00b200000000 0x05e0070000000000 0x002f003800000000

def z347 : W := mkw 0x0bbec0002edb0000 0x985df6000176d800 0x83ffe00007ff800f 0x841fff00003ffc00

def z348 : W := mkw 0x00000004a562d8a4 0x00000000252b16c5 0xf818181fe7e3f8ee 0xdfc0c0c0ff3f1fc7

def z349 : W := mkw 0x34751756dbb46f42 0x01a3a8bab6dda37a 0xffff1ffffffc7fff 0x7ffff8ffffffe3ff

def z350 : W := mkw 0xffebfffdff6fffed 0x2fff5fffeffb7fff 0xffffffffffffffff 0xffffffffffffffff

def z351 : W := mkw 0x3fbed402fefb2c02 0x99fdf6a017f7d960 0xbffff803ffffb81f 0x8dffffc01ffffdc0

def z352 : W := mkw 0x9fbee8a97edb90a4 0x9cfdf7454bf6dc85 0xbfffe0e07fff80ff 0x9dffff0703fffc07

def z353 : W := mkw 0x0b08800024420000 0x9858440001221000 0x0000000000000000 0x0000000000000000

def z354 : W := mkw 0x0000000050900000 0x0000000002848000 0x2000000079fc0017 0x0100000003cfe000

def z355 : W := mkw 0x8a088885a562d8a4 0x045044442d2b16c5 0x38181803e7e3f8ee 0xd1c0c0c01f3f1fc7

def z356 : W := mkw 0x34151516f5f6fda6 0x01a0a8a8b7afb7ed 0xfc1f1f1fffffffff 0xffe0f8f8ffffffff

def z357 : W := mkw 0xca49bffb00000000 0x66524dffd8000000 0xda18ffff80000000 0x0ed0c7fffc000000

def z358 : W := mkw 0xc0dfe37b00000000 0x5606ff1bd8000000 0xc7ffe7ff80000000 0x0e3fff3ffc000000

def z359 : W := mkw 0x1415011451944100 0x00a0a808a28ca208 0xfc1f071c79fc4717 0x6fe0f838e3cfe238

def z360 : W := mkw 0x9f1ca8adf5f2d8a4 0x9cf8e5456faf96c5 0xfa18f8ffe7e3f8ee 0xdfd0c7c7ff3f1fc7

def z361 : W := mkw 0x002000002e0012c1 0x0801000001700096 0x00000000060000e8 0x1000000000300007

def z362 : W := mkw 0x00bec0007edb0000 0x9805f60003f6d800 0xa01fe0007fff801f 0x8500ff0003fffc00

def z363 : W := mkw 0x80001c8300000000 0x640000e418000000 0x0000180380000000 0x000000c01c000000

def z364 : W := mkw 0x342014007e0036c1 0x09a100a003f001b6 0x7c001f007e007ff8 0x7be000f803f003ff

def z365 : W := mkw 0xc0ffe37f0b0dc368 0x5607ff1bf8586e1b 0xe7ffe7ff9f1fc7fd 0xff3fff3ffcf8fe3f

def z366 : W := mkw 0xdfdfffff0104c368 0x76fefffff808261b 0xdfffffff800047e0 0x7efffffffc00023f

def z367 : W := mkw 0x7fe37ffc7f0df7e9 0x2bff1bffe3f86fbf 0xffe7fffc7f1ffffd 0xffff3fffe3f8ffff

def z368 : W := mkw 0xbf7dbffffff6ffe7 0x2dfbedffffffb7ff 0xffffffffffffffff 0xffffffffffffffff

def z369 : W := mkw 0x1f551fd200000000 0x20faa8fe90000000 0xdfff1fff80000000 0x0efff8fffc000000

def z370 : W := mkw 0x00000004010dc128 0x0000000020086e09 0x00000000011f8005 0x800000000008fc00

def z371 : W := mkw 0x0000000000000000 0x0000000000000000 0xa200e0000703800c 0x8d10070000381c00

def z372 : W := mkw 0x34151512d0b02c02 0x01a0a8a896858160 0xdc1f1f1fe0e03802 0x0ee0f8f8ff0701c0

def z373 : W := mkw 0xcaebebfd0b0dc368 0x06575f5fe8586e1b 0xffffffff9f1fc7fd 0xfffffffffcf8fe3f

def z374 : W := mkw 0xcbcaeae9244290a4 0x765e575749221485 0x03e0e0e0060380e8 0x901f070700301c07

def z375 : W := mkw 0xcacbebf900000000 0x06565f5fc8000000 0xdfffffff80000000 0x0efffffffc000000

def z376 : W := mkw 0x1514140200000000 0x70a8a0a010000000 0x0000000000000000 0x0000000000000000

def z377 : W := mkw 0x74d7777ed1b46d02 0x03a6bbbbf68da368 0xfffffffff9fc7f17 0x6fffffffffcfe3f8

def z378 : W := mkw 0x800028a9000090a4 0x0400014548000485 0x000000e0000000e0 0x1000000700000007

def z379 : W := mkw 0x0000000401044100 0x0000000020082208 0x20000000191c4715 0x6100000000c8e238

def z380 : W := mkw 0xbe1dbdbff5f6fda6 0x05f0ededffafb7ed 0xfe1fffffffffffff 0xfff0ffffffffffff

def z381 : W := mkw 0xcaebebfd2f4fd3ec 0x06575f5fe97a7e9f 0xe7e7e7fc1f1fc7fd 0xff3f3f3fe0f8fe3f

def z382 : W := mkw 0xdfdfdfd300000000 0x76fefefe98000000 0x1dff1f0380000000 0x00eff8f81c000000

def z383 : W := mkw 0xdfdfffff81204800 0x76fefffffc090240 0xffffffffe1e07806 0x4fffffffff0f03c0

def z384 : W := mkw 0x3415151250942502 0x01a0a8a89284a128 0x7c071f00781c7f11 0x6be038f803c0e3f8

def z385 : W := mkw 0x34551fd6d1b47fc3 0x21a2a8feb68da3fe 0xfc1f1ffff9fc7ff7 0x7fe0f8ffffcfe3ff

def z386 : W := mkw 0x3f2000007e0036c1 0x09f9000003f001b6 0x3fe000007e007ff8 0x79ff000003f003ff

def z387 : W := mkw 0xaa08a8adf5f6fda6 0x055045456fafb7ed 0xfa18f8ffffffffff 0xffd0c7c7ffffffff

def z388 : W := mkw 0x40e363780a0d0348 0x02071b1bc050681a 0xc7e7e7fc181c0711 0x2e3f3f3fe0c0e038

def z389 : W := mkw 0x9e1ca8adf5f2d8a4 0x04f0e5456faf96c5 0xfe1ff8fffffff8ff 0xdff0ffc7ffffffc7

def z390 : W := mkw 0x9f9ee8ada562d8a4 0x14fcf7456d2b16c5 0xfffff8ffe7e3f8ee 0xdfffffc7ff3f1fc7

def z391 : W := mkw 0x016002400a000241 0x280b001200500012 0x01e0000000000000 0x000f000000000000

def z392 : W := mkw 0x356016407e0036c1 0x29ab00b203f001b6 0x25e007007e007ff8 0x712f003803f003ff

def z393 : W := mkw 0x15b640005a990000 0x98adb20002d4c800 0xa7e7e0001f1f801d 0x8d3f3f0000f8fc00

def z394 : W := mkw 0x0a600ac02e0012c0 0x0053005601700096 0x7fe01fe07e007ff8 0x7bff00ff03f003ff

def z395 : W := mkw 0x000000048120d8a4 0x00000000240906c5 0x00000000000078e0 0x50000000000003c7

def z396 : W := mkw 0xbe1d9d97f5f67d86 0x05f0ececbfafb3ec 0xfc1f1f1ff9fc7f17 0x6fe0f8f8ffcfe3f8

def z397 : W := mkw 0x35b755125a9d2502 0x99adbaa892d4e928 0x05e70700181c0711 0x202f383800c0e038

def z398 : W := mkw 0x34151516d1b46d02 0x01a0a8a8b68da368 0x981f181fe1fc3807 0x04c0f8c0ff0fe1c0

def z399 : W := mkw 0x0a9ec00024db0000 0x9054f6000126d800 0xba1fe00067ff800f 0x8dd0ff00033ffc00

def z400 : W := mkw 0x0001011401044100 0x00000808a0082208 0x4000071c00004700 0x62000038e0000238

def z401 : W := mkw 0x3f401ec050002400 0x21fa00f602800120 0x7fe01fe078007f10 0x6bff00ff03c003f8

def z402 : W := mkw 0x4041035000040348 0x0202081a8000201a 0x0000070000000700 0x2000003800000038

def z403 : W := mkw 0x40e262680a098268 0x0207131340504c13 0x67e0e7e01e03c7f8 0xfb3f073f00f01e3f

def z404 : W := mkw 0x9fbee8a97edb0000 0x9cfdf7454bf6d800 0xfffff8ffffff801f 0x8fffffc7fffffc00

def z405 : W := mkw 0x20411fd681247fc3 0x210208feb40923fe 0x40001fff80007fe0 0x720000fffc0003ff

def z406 : W := mkw 0x1fbfc116ffff4902 0x98fdfe08b7fffa48 0xbfffe01fffff801f 0x8dffff00fffffc00

def z407 : W := mkw 0x7fe27ee87e09b6e9 0x2bff13f743f04db7 0x7fe0ffe07e03fff8 0xfbff07ff03f01fff

def z408 : W := mkw 0xffffffff7f0df7e9 0x7ffffffffbf86fbf 0xffffffffff1ffffd 0xfffffffffff8ffff

def z409 : W := mkw 0x3f001c8074003481 0x29f800e403a001a4 0x7c001f0078007f10 0x6be000f803c003f8

def z410 : W := mkw 0xaa48beeda562fee5 0x255245f76d2b17f7 0xfa18ffffe7e3ffee 0xffd0c7ffff3f1fff

def z411 : W := mkw 0x3fbed4007edb2400 0x99fdf6a003f6d920 0xffffff007fffff1f 0xeffffff803fffff8

def z412 : W := mkw 0x8a68aaedaf62dae4 0x045345576d7b16d7 0xfff8ffffffe3fffe 0xffffc7ffffff1fff

def z413 : W := mkw 0x8a08a8a9244290a4 0x0450454549221485 0xba18e0e067e380ee 0x9dd0c707033f1c07

def z414 : W := mkw 0xdffeeae97edb0000 0xfefff7574bf6d800 0xbfffe0e07fff801f 0x8dffff0703fffc00

def z415 : W := mkw 0x40e343500a0d0348 0x02071a1a8050681a 0x67e707e01e1c47f9 0x7b3f383f00f0e23f

def z416 : W := mkw 0x1ffedec07edb0000 0xb8fff6f603f6d800 0xffffffe07fff801f 0x8fffffff03fffc00

def z417 : W := mkw 0xdfdffffb50900000 0x76feffffda848000 0xfffffffff9fc0017 0x0fffffffffcfe000

def z418 : W := mkw 0x0a08a02c2542c020 0x00504501612a1601 0xfa18e0fc67e3c0ee 0xdfd0c707e33f1e07

def z419 : W := mkw 0x0015011681b44902 0x0000a808b40da248 0xf81f181fe1fc7807 0x4fc0f8c0ff0fe3c0

def z420 : W := mkw 0x75f757525a002641 0x7bafbaba92d00132 0x05e7070018000710 0x202f383800c00038

def z421 : W := mkw 0x00400ac0000012c1 0x2002005600000096 0x000000e0000000e0 0x1000000700000007

def z422 : W := mkw 0x4001213c0104c128 0x02000909e0082609 0x0000001c00000000 0x00000000e0000000

def z423 : W := mkw 0x8a088881a4621884 0x045044440d2310c4 0xba18f803e7e3b80e 0x8dd0c7c01f3f1dc0

def z424 : W := mkw 0x0000000080200800 0x0000000004010040 0x18181803e0e03802 0x00c0c0c01f0701c0

def z425 : W := mkw 0x40e3637c0b0dc368 0x02071b1be0586e1b 0x85e7e71c191f8715 0xa42f3f38e0c8fc38

def z426 : W := mkw 0x8008a02d8162c824 0x040045016c0b1641 0xe218e0ff87e3c0ee 0xdf10c707fc3f1e07

def z427 : W := mkw 0x34141406d1b06c02 0x01a0a0a0368d8360 0xf818181fe1e07806 0x4fc0c0c0ff0f03c0

def z428 : W := mkw 0xc0413fff8120d8a4 0x660209fffc0906c5 0x40001fff800078e0 0x520000fffc0003c7

def z429 : W := mkw 0x3f741ec07e9036c1 0x29fba0f603f481b6 0xffff1fe07ffc7fff 0x7ffff8ff03ffe3ff

def z430 : W := mkw 0x3fffdfd6ffff7fc3 0xb9fffefeb7fffbfe 0xffffffffffffffff 0xffffffffffffffff

def z431 : W := mkw 0x7ffffffc7fdff7e9 0xbbffffffe3feffbf 0xfffffffc7fffffff 0xffffffffe3ffffff

def z432 : W := mkw 0x8000202d8120c824 0x040001016c090641 0x0000001f80000000 0x00000000fc000000

def z433 : W := mkw 0x3f601ec07e0036c1 0x29fb00f603f001b6 0x1be018e0660038e8 0x10df00c7033001c7

def z434 : W := mkw 0x00a240040b0dc368 0x0005120020586e1b 0xa7e7e0001f1fc7fd 0xfd3f3f0000f8fe3f

def z435 : W := mkw 0x801da13f81f6c926 0x0400ed09fc0fb649 0x801fe01f81ff8007 0x8400ff00fc0ffc00

def z436 : W := mkw 0x4be26ae82e0992e9 0x2a5f135741704c97 0x03e0e0e0060380e8 0x901f070700301c07

def z437 : W := mkw 0x0008800000420000 0x0000440000021000 0x8018e00001e38006 0x8400c700000f1c00

def z438 : W := mkw 0x0a00088024001080 0x0050004401200084 0x1800180060003800 0x00c000c0030001c0

def z439 : W := mkw 0xa0403eed8120fee5 0x250201f76c0907f7 0x40001fff80007fe0 0x720000fffc0003ff

def z440 : W := mkw 0x9e1dbdbb00000000 0x04f0ededd8000000 0xde1fffff80000000 0x0ef0fffffc000000

def z441 : W := mkw 0x34140004d1b46d02 0x01a0a000268da368 0xbc1f000079fc7f17 0x6de0f80003cfe3f8

def z442 : W := mkw 0x0aaac0002e4b0000 0x0055560001725800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z443 : W := mkw 0x34151516d1b46d02 0x01a0a8a8b68da368 0x2407070079fc7f17 0x6120383803cfe3f8

def z444 : W := mkw 0x55d7575200000000 0x72aebaba90000000 0xddff1f1f80000000 0x0eeff8f8fc000000

def z445 : W := mkw 0x20200004ff62fee5 0x0901000027fb17f7 0x200000007fe3fffe 0xf100000003ff1fff

def z446 : W := mkw 0x1f601ec00a000240 0x20fb00f600500012 0x7fe01fe01e0047f8 0x7bff00ff00f0023f

def z447 : W := mkw 0x4041175200000000 0x620208ba90000000 0x0000070000000000 0x0000003800000000

def z448 : W := mkw 0x5fbfe13c7fdfc128 0x9afdff09e3fefe09 0xbfffe01c7fff801f 0x8dffff00e3fffc00

def z449 : W := mkw 0x40e343540b0dc368 0x02071a1aa0586e1b 0x25e707001f1fc7fd 0xf12f383800f8fe3f

def z450 : W := mkw 0x2a2008807e0036c1 0x0951004403f001b6 0x7a0018e07e007ff8 0x7bd000c703f003ff

def z451 : W := mkw 0x002000047fdfc368 0x8801000023fefe1b 0x200000007fffc7ff 0xf100000003fffe3f

def z452 : W := mkw 0xff613ffb7e0036c1 0x6ffb09ffdbf001b6 0x7fe01ffffe007ff8 0x7bff00fffff003ff

def z453 : W := mkw 0x7ff75fd27e0036c1 0x7bffbafe93f001b6 0x7fe71fe07e007ff8 0x7bff38ff03f003ff

def z454 : W := mkw 0x1f601ec07e000000 0x28fb00f603f00000 0x7fe01fe07e000018 0x0bff00ff03f00000

def z455 : W := mkw 0x8a08a8ada562d8a4 0x045045456d2b16c5 0x581818ffe0e078e2 0x52c0c0c7ff0703c7

def z456 : W := mkw 0x0015011200940102 0x0000a8089004a008 0x00070000001c0001 0x000038000000e000

def z457 : W := mkw 0xdfdffffb00000000 0x76feffffd8000000 0x07e7e7e000000000 0x003f3f3f00000000

def z458 : W := mkw 0x006002400a000240 0x0003001200500012 0x03e000e0060000e8 0x101f000700300007

def z459 : W := mkw 0x800028ad8120d8a4 0x040001456c0906c5 0xf81818ffe1e078e6 0x5fc0c0c7ff0f03c7

def z460 : W := mkw 0x8a0028ada520d8a4 0x045001456d2906c5 0x7a0018ffe60078e8 0x5bd000c7ff3003c7

def z461 : W := mkw 0x8a28a8adfffbd8a4 0x8c5145456fffdec5 0xfa18f8fffffff8ff 0xdfd0c7c7ffffffc7

def z462 : W := mkw 0x4ae36bfc2f0dd3e8 0x02571b5fe1786e9f 0xffe7fffc7f1ffffd 0xffff3fffe3f8ffff

def z463 : W := mkw 0xffffffffff62fee5 0x7ffffffffffb17f7 0xffffffffffe3fffe 0xffffffffffff1fff

def z464 : W := mkw 0xbe08bcadf562fca4 0x05f045e56fab17e5 0xfe18ffffffe3fffe 0xfff0c7ffffff1fff

def z465 : W := mkw 0x1fbec0007edb0000 0x98fdf60003f6d800 0x07e7e0001e1f8019 0x803f3f0000f0fc00

def z466 : W := mkw 0xe0413fff81246d02 0x670209fffc092368 0x40001fff80007f00 0x620000fffc0003f8

def z467 : W := mkw 0xbe1dbdbfd1b46d02 0x05f0ededfe8da368 0xfe1ffffff9fc7f17 0x6ff0ffffffcfe3f8

def z468 : W := mkw 0x40a3613c0b0dc128 0x02051b09e0586e09 0xa7e7e01c1f1f801d 0x8d3f3f00e0f8fc00

def z469 : W := mkw 0x20001c8000003481 0x210000e4000001a4 0x0000180000003800 0x000000c0000001c0

def z470 : W := mkw 0x006002400a000240 0x0003001200500012 0x05e0070018000710 0x202f003800c00038

def z471 : W := mkw 0x3f601ec47f0df7e9 0x29fb00f623f86fbf 0x7fe01fe07f1ffffd 0xfbff00ff03f8ffff

def z472 : W := mkw 0x55f743505a9d0348 0x9aafba1a82d4e81a 0x05e70700181c0711 0x202f383800c0e038

def z473 : W := mkw 0x356016405a002641 0x29ab00b202d00132 0x67e007e01e0047f8 0x7b3f003f00f0023f

def z474 : W := mkw 0x3ff65ec07e9936c1 0xb9ffb2f603f4c9b6 0x7fe71fe07e1c7ff9 0x7bff38ff03f0e3ff

def z475 : W := mkw 0x1f3400007e900000 0x08f9a00003f48000 0xbfff00007ffc001f 0x0dfff80003ffe000

def z476 : W := mkw 0x356016405a002641 0x29ab00b202d00132 0x7de01f0078007f10 0x6bef00f803c003f8

def z477 : W := mkw 0x2000000481246d02 0x0100000024092368 0x0000000000007f00 0x60000000000003f8

def z478 : W := mkw 0x3f601ec07e0036c1 0x29fb00f603f001b6 0x07e007e01e0007f8 0x303f003f00f0003f

def z479 : W := mkw 0x8008a02900000000 0x0400450148000000 0x8018e01f80000000 0x0400c700fc000000

def z480 : W := mkw 0x0096400000990000 0x9004b2000004c800 0x00070000001c0001 0x000038000000e000

def z481 : W := mkw 0x34001404d1206c00 0x01a000a026890360 0xfc181f1ff9e07f16 0x6fe0c0f8ffcf03f8

def z482 : W := mkw 0x1f2000007edb0000 0x88f9000003f6d800 0x3fe000007fff801f 0x89ff000003fffc00

def z483 : W := mkw 0x3f601ec07e0036c1 0x29fb00f603f001b6 0x1de01f0078003f10 0x20ef00f803c001f8

def z484 : W := mkw 0x1f401ec024001080 0x20fa00f601200084 0x7fe01fe0660078e8 0x5bff00ff033003c7

def z485 : W := mkw 0x3400140050002400 0x01a000a002800120 0x1800180060003800 0x00c000c0030001c0

def z486 : W := mkw 0x4040226800008268 0x0202011340000413 0x000000e0000000e0 0x1000000700000007

def z487 : W := mkw 0x8a08a8ada562d8a4 0x045045456d2b16c5 0x8218e0ff87e380ee 0x9410c707fc3f1c07

def z488 : W := mkw 0x149ec00050db0000 0x90a4f6000286d800 0xbc1fe00079ff8017 0x8de0ff0003cffc00

def z489 : W := mkw 0x54f7637c5b9dc368 0x02a7bb1be2dcee1b 0xffffe7fc7fffc7ff 0xffffff3fe3fffe3f

def z490 : W := mkw 0x55f7637c5b9dc368 0x9aafbb1be2dcee1b 0xe7e7e7fc1f1fc7fd 0xff3f3f3fe0f8fe3f

def z491 : W := mkw 0xa0013dbf8124fda6 0x050009edfc0927ed 0x40001fff80007fe0 0x720000fffc0003ff

def z492 : W := mkw 0xe0413ffb000036c1 0x670209ffd80001b6 0x40001fff80007fe0 0x720000fffc0003ff

def z493 : W := mkw 0x20010114d1b46d02 0x01000808a68da368 0xe407071c79fc7f17 0x6f203838e3cfe3f8

def z494 : W := mkw 0xc0dffffb00000000 0x7606ffffd8000000 0xc01fffff80000000 0x0600fffffc000000

def z495 : W := mkw 0x1fbec0007edb0000 0x98fdf60003f6d800 0x1bf8e00066e3800a 0x80dfc70003371c00

def z496 : W := mkw 0x002101140b0dc368 0x00010808a0586e1b 0xe407071c1f1fc7fd 0xff203838e0f8fe3f

def z497 : W := mkw 0xc09fe13f010dc128 0x5604ff09f8086e09 0x801fe01f811f8005 0x8400ff00fc08fc00

def z498 : W := mkw 0xc09fe13f8162c824 0x5604ff09fc0b1641 0x801fe01f81e38006 0x8400ff00fc0f1c00

def z499 : W := mkw 0x34141402d0b02c02 0x01a0a0a016858160 0xbc1f1803f9fc3817 0x0de0f8c01fcfe1c0

def z500 : W := mkw 0x3fbedc807edb3481 0xb9fdf6e403f6d9a4 0xbffff8007fffb81f 0x8dffffc003fffdc0

def z501 : W := mkw 0xc0413fff0104c368 0x660209fff808261b 0x40001fff800047e0 0x720000fffc00023f

def z502 : W := mkw 0x0000000000000000 0x0000000000000000 0xa4070000191c0015 0x0d20380000c8e000

def z503 : W := mkw 0x1fbec004fffb4800 0x98fdf60027ffda40 0xfffff81ffffff81f 0xcfffffc0ffffffc0

def z504 : W := mkw 0x1f9ec00024420000 0x10fcf60001221000 0xbfffe00067e3800e 0x8dffff00033f1c00

def z505 : W := mkw 0x0b2000002e000000 0x0859000001700000 0x03e0000006000008 0x001f000000300000

def z506 : W := mkw 0x60e3777e8b2def6a 0x03071bbbf4596f7b 0xe7e7ffff9f1ffffd 0xff3f3ffffcf8ffff

def z507 : W := mkw 0xdfdeeae900000000 0x76fef75748000000 0x9fffe0e000000000 0x0cffff0700000000

def z508 : W := mkw 0x3f601ec4ffb47fc3 0x29fb00f627fda3fe 0x7fe01fe07ffc7fff 0x7bff00ff03ffe3ff

def z509 : W := mkw 0x8a08a8a9a4621884 0x045045454d2310c4 0xda18f8ffe0e03802 0x0ed0c7c7ff0701c0

def z510 : W := mkw 0x0040024000000240 0x0002001200000012 0x400007e0000047e0 0x7200003f0000023f

def z511 : W := mkw 0x002000000a098268 0x0001000000504c13 0x00000000060380e8 0x9000000000301c07

def z512 : W := mkw 0x8a08a8a924001080 0x0450454549200084 0xfa18f8ffe60078e8 0x5fd0c7c7ff3003c7

def z513 : W := mkw 0x0000000000000000 0x0000000000000000 0x7800180060007800 0x4bc000c0030003c0

def z514 : W := mkw 0xffffffffdbbdef6a 0x77fffffffeddef7b 0xffffffffffffffff 0xffffffffffffffff

def z515 : W := mkw 0x002000000a000240 0x0001000000500012 0x200000001e0047f8 0x7100000000f0023f

def z516 : W := mkw 0xdf9ffdbb00000000 0x76fcffedd8000000 0x981ff81f80000000 0x04c0ffc0fc000000

def z517 : W := mkw 0x8baae8a92e4b90a4 0x9c5d574549725c85 0x03e0e0e0060380e8 0x901f070700301c07

def z518 : W := mkw 0x4041237c0104c368 0x0202091be008261b 0xe40707fc191c47f5 0x7f20383fe0c8e23f

def z519 : W := mkw 0x3f401ec074003481 0x29fa00f603a001a4 0x5fe01fe060003800 0x0aff00ff030001c0

def z520 : W := mkw 0x008ac000004b0000 0x9004560000025800 0x0000e00000038000 0x8000070000001c00

def z521 : W := mkw 0x002000007e000000 0x0801000003f00000 0x200000007e000018 0x0100000003f00000

def z522 : W := mkw 0x00a240000a090000 0x0005120000504800 0x05e70000181c0011 0x002f380000c0e000

def z523 : W := mkw 0x0001213c0104c120 0x00000909e0082609 0xe607e7fc1f1fc7fd 0xff303f3fe0f8fe3f

def z524 : W := mkw 0x0b600ac02e0012c1 0x285b005601700096 0x7be018e0660078e8 0x5bdf00c7033003c7

def z525 : W := mkw 0x143400007edb0000 0x88a1a00003f6d800 0xbc1f00007fff801f 0x8de0f80003fffc00

def z526 : W := mkw 0x202000047f0df7e9 0x0901000023f86fbf 0x200000007f1ffffd 0xf100000003f8ffff

def z527 : W := mkw 0x1fbec0000a090000 0x10fdf60000504800 0xbfffe0001f1f801d 0x8dffff0000f8fc00

def z528 : W := mkw 0x75d7575250942502 0x73aebaba9284a128 0x05e70700181c0711 0x202f383800c0e038

def z529 : W := mkw 0x1414000050900000 0x00a0a00002848000 0x1818000060e00002 0x00c0c00003070000

def z530 : W := mkw 0x8a08a8a9a46298a4 0x045045454d2314c5 0x1a18f8e3e6e3b8ea 0x90d0c7c71f371dc7

def z531 : W := mkw 0x0000202c0100c020 0x0000010160080601 0x8000e01c01038004 0x84000700e0081c00

def z532 : W := mkw 0xcacbebfda562d8a4 0x06565f5fed2b16c5 0xffffffffe7e3f8ee 0xdfffffffff3f1fc7

def z533 : W := mkw 0x0beacac02e4b12c1 0xb85f565601725896 0x03e0e0e0060380e8 0x901f070700301c07

def z534 : W := mkw 0x35f656405a992641 0xb9afb2b202d4c932 0x05e70700181c0711 0x202f383800c0e038

def z535 : W := mkw 0x4041237800000000 0x0202091bc0000000 0x400007fc00000000 0x0200003fe0000000

def z536 : W := mkw 0xc08ae02900000000 0x5604570148000000 0x0000e00000000000 0x0000070000000000

def z537 : W := mkw 0x40e242400a090248 0x0207121200504812 0x01e0000000000000 0x000f000000000000

def z538 : W := mkw 0x2b600ac07e0036c1 0x295b005603f001b6 0x23e000e07e007ff8 0x711f000703f003ff

def z539 : W := mkw 0x34001404d1b46d02 0x01a000a0268da368 0x7c001f0079fc7f17 0x6be000f803cfe3f8

def z540 : W := mkw 0x5fffe3787edb0000 0x9affff1bc3f6d800 0xffffe7fc7fff801f 0x8fffff3fe3fffc00

def z541 : W := mkw 0x2000140280202c02 0x010000a014010160 0x0000180380003800 0x000000c01c0001c0

def z542 : W := mkw 0x1fdedec000000000 0x30fef6f600000000 0xdfffffe000000000 0x0effffff00000000

def z543 : W := mkw 0x202000007edb36c1 0x8901000003f6d9b6 0x200000007fffffff 0xf100000003ffffff

def z544 : W := mkw 0x40e2626c0b0dc368 0x0207131360586e1b 0x23e0e0e01f1fc7fd 0xf11f070700f8fe3f

def z545 : W := mkw 0x3ffed6407edb2641 0xb9fff6b203f6d932 0xbfffe7007fff871f 0xadffff3803fffc38

def z546 : W := mkw 0x3ffedec07e0036c1 0x39fff6f603f001b6 0xffffffe07e007ff8 0x7fffffff03f003ff

def z547 : W := mkw 0x000000048162c824 0x00000000240b1641 0x0000000001e38006 0x80000000000f1c00

def z548 : W := mkw 0x1f3c80007edb0000 0x98f9e40003f6d800 0x381800007fff801f 0x81c0c00003fffc00

def z549 : W := mkw 0x357517525a942743 0x29aba8ba92d4a13a 0x05e70700181c0711 0x202f383800c0e038

def z550 : W := mkw 0x006002440b0dc368 0x0003001220586e1b 0x67e007e01f1fc7fd 0xfb3f003f00f8fe3f

def z551 : W := mkw 0x34401ec0500036c1 0x21a200f6028001b6 0x7c001fe078007ff0 0x7be000ff03c003ff

def z552 : W := mkw 0x3415151681246d02 0x01a0a8a8b4092368 0xdc1f1f1f80007f00 0x6ee0f8f8fc0003f8

def z553 : W := mkw 0x75e357505a0d2749 0x2baf1aba82d0693a 0x05e70700181c0711 0x202f383800c0e038

def z554 : W := mkw 0x40e363780a000240 0x02071b1bc0500012 0xe7e7e7fc1e0047f8 0x7f3f3f3fe0f0023f

def z555 : W := mkw 0x3f401ec0740036c1 0x29fa00f603a001b6 0x58001fe060007fe0 0x72c000ff030003ff

def z556 : W := mkw 0x1f3c80007ed20000 0x98f9e40003f69000 0x3ff800007ee0001a 0x09ffc00003f70000

def z557 : W := mkw 0x00000000a4621884 0x00000000052310c4 0x0000000060e03802 0x00000000030701c0

def z558 : W := mkw 0x8008800180620804 0x040044000c031040 0x0018000380e00002 0x0000c0001c070000

def z559 : W := mkw 0x9f1d9d9300000000 0x74f8ecec98000000 0xdc1f1f1f80000000 0x0ee0f8f8fc000000

def z560 : W := mkw 0x002000002e4b0000 0x8801000001725800 0x0000000006038008 0x8000000000301c00

def z561 : W := mkw 0x3415353ed1b4ed22 0x01a0a9a9f68da769 0xfe1fffffffffffff 0xfff0ffffffffffff

def z562 : W := mkw 0xdfbfe13b7edb0000 0xdefdff09dbf6d800 0xbfffe01fffff801f 0x8dffff00fffffc00

def z563 : W := mkw 0x0a2880007edb0000 0x8851440003f6d800 0xba18e0007fff801f 0x8dd0c70003fffc00

def z564 : W := mkw 0x3f741ec2feb03ec3 0x29fba0f617f581f6 0x7ff81fe3fee07ffa 0x7bffc0ff1ff703ff

def z565 : W := mkw 0x55d7777a00000000 0x72aebbbbd0000000 0xc7e7e7fc00000000 0x0e3f3f3fe0000000

def z566 : W := mkw 0xdfdfffff8120d8a4 0x76fefffffc0906c5 0xdfffffff800078e0 0x5efffffffc0003c7

def z567 : W := mkw 0x3f601ec05a002641 0x29fb00f602d00132 0x5fe01fe018000710 0x2aff00ff00c00038

def z568 : W := mkw 0x0a08888024421080 0x0050444401221084 0xfa18f8e067e3f8ee 0xdfd0c7c7033f1fc7

def z569 : W := mkw 0xcbeaeae92e4b0000 0xfe5f575749725800 0x03e0e0e006038008 0x801f070700301c00

def z570 : W := mkw 0xdfdfffff81b44902 0x76fefffffc0da248 0xdfffffff81fc0007 0x0efffffffc0fe000

def z571 : W := mkw 0xd49ff53b00000000 0x56a4ffa9d8000000 0xdc1fff1f80000000 0x0ee0fff8fc000000

def z572 : W := mkw 0x8a08a8ad8162c824 0x045045456c0b1641 0xda18f8ff81e38006 0x8ed0c7c7fc0f1c00

def z573 : W := mkw 0x75e3777c5b0de769 0x2baf1bbbe2d86f3b 0xe7e7e7fc1f1fc7fd 0xff3f3f3fe0f8fe3f

def z574 : W := mkw 0x8a08a8ad0100c020 0x0450454568080601 0xfa18f8ff8703c0ec 0xdfd0c7c7fc381e07

def z575 : W := mkw 0x40e343540b0d4348 0x02071a1aa0586a1a 0xe5e7071c191c4715 0x6f2f3838e0c8e238

def z576 : W := mkw 0x40ffe37c0bdfc368 0x9207ff1be05efe1b 0xe7ffe7fc1fffc7ff 0xff3fff3fe0fffe3f

def z577 : W := mkw 0x009fc11681ff4902 0x9004fe08b40ffa48 0x801fe01f81ff8007 0x8400ff00fc0ffc00

def z578 : W := mkw 0xbfbffdbffffffda6 0x9dfdffedffffffed 0xffffffffffffffff 0xffffffffffffffff

def z579 : W := mkw 0x1f00000074000000 0x08f8000003a00000 0x1800000060000000 0x00c0000003000000

def z580 : W := mkw 0x409fe13c01dfc128 0x9204ff09e00efe09 0x801fe01c01ff8007 0x8400ff00e00ffc00

def z581 : W := mkw 0x34151516d1b46d02 0x01a0a8a8b68da368 0x44071f1f981c7f11 0x622038f8fcc0e3f8

def z582 : W := mkw 0xb41db53fd1f6ed26 0x05a0eda9fe8fb769 0xfc1fff1ff9ffff17 0xefe0fff8ffcffff8

def z583 : W := mkw 0x7fe35fd07e0d37c9 0x2bff1afe83f069be 0x7fe71fe07e1c7ff9 0x7bff38ff03f0e3ff

def z584 : W := mkw 0x0020202c0b0dc368 0x0001010160586e1b 0xe200e0fc1f1fc7fd 0xff100707e0f8fe3f

def z585 : W := mkw 0x4082602800098028 0x0204130140004c01 0x0000e00000038000 0x8000070000001c00

def z586 : W := mkw 0x8a088881a4621884 0x045044440d2310c4 0x7a1818e3e6e078ea 0x5bd0c0c71f3703c7

def z587 : W := mkw 0x74e3777c5b0de768 0x03a71bbbe2d86f3b 0xffe7fffc7f1ffffd 0xffff3fffe3f8ffff

def z588 : W := mkw 0x801c800300000000 0x5400e40018000000 0x0018000380000000 0x0000c0001c000000

def z589 : W := mkw 0x1596400000000000 0x10acb20000000000 0x05e7000000000000 0x002f380000000000

def z590 : W := mkw 0xdffffffb5a990000 0xfeffffffdad4c800 0xdfffffff981c0011 0x0efffffffcc0e000

def z591 : W := mkw 0xc0e37fff0b0dc368 0x66071bfff8586e1b 0xe7e7ffff9f1fc7fd 0xff3f3ffffcf8fe3f

def z592 : W := mkw 0x1f9ec00050900000 0x10fcf60002848000 0xbfffe00079fc0017 0x0dffff0003cfe000

def z593 : W := mkw 0x40834110000d0108 0x02041a0880006808 0x00070000001c0001 0x000038000000e000

def z594 : W := mkw 0x4041237c0104c368 0x0202091be008261b 0xe200e7fc0703c7ec 0xff10073fe0381e3f

def z595 : W := mkw 0x5fdfd75200000000 0x72fefeba90000000 0x9fffe70000000000 0x0cffff3800000000

def z596 : W := mkw 0x0082400000090000 0x0004120000004800 0x8007e000011f8005 0x84003f000008fc00

def z597 : W := mkw 0xdfffffff7fdfc368 0xfefffffffbfefe1b 0xffffffffffffc7ff 0xfffffffffffffe3f

def z598 : W := mkw 0x40e363780a098268 0x02071b1bc0504c13 0xc7e7e7fc060380e8 0x9e3f3f3fe0301c07

def z599 : W := mkw 0x7ffff77effffef6a 0x9bffffbbf7ffff7b 0xffffffffffffffff 0xffffffffffffffff

def z600 : W := mkw 0x40e343500a0d0348 0x02071a1a8050681a 0xa7e7e7001f1f871d 0xad3f3f3800f8fc38

def z601 : W := mkw 0x0082400000000000 0x0004120000000000 0x87e7e00000000000 0x0c3f3f0000000000

def z602 : W := mkw 0x75d75756d1b46d02 0x73aebabab68da368 0xfdff1f1ff9fc7f17 0x6feff8f8ffcfe3f8

def z603 : W := mkw 0x8a08a02da562c824 0x045045016d2b1641 0xba18e01fe7e3800e 0x8dd0c700ff3f1c00

def z604 : W := mkw 0x8a09a9bda566d9a4 0x04504d4ded2b36cd 0xfe1fffffffffffff 0xfff0ffffffffffff

def z605 : W := mkw 0x3f603eec7f00f6e1 0x29fb01f763f807b7 0xffe0fffc7f03fffc 0xffff07ffe3f81fff

def z606 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z607 : W := mkw 0x8baae8adaf6bd8a4 0x9c5d57456d7b5ec5 0xfbf8f8ffe7e3f8ee 0xdfdfc7c7ff3f1fc7

def z608 : W := mkw 0x34b75516dbbd6d02 0x01a5baa8b6ddeb68 0xffffff1fffffff1f 0xeffffff8fffffff8

def z609 : W := mkw 0x5fffe37c0b0dc368 0x12ffff1be0586e1b 0xffffe7fc1f1fc7fd 0xffffff3fe0f8fe3f

def z610 : W := mkw 0x1ffec2407edb0240 0x98fff61203f6d812 0xffffe7e07fffc7ff 0xffffff3f03fffe3f

def z611 : W := mkw 0xca49abfda566dbec 0x06524d5fed2b36df 0xfa18ffffe7e3ffee 0xffd0c7ffff3f1fff

def z612 : W := mkw 0xdfffffffaf6fdbec 0x76fffffffd7b7edf 0xffffffffffffffff 0xffffffffffffffff

def z613 : W := mkw 0x4083613c010dc128 0x02041b09e0086e09 0xe407e71c191fc715 0xef203f38e0c8fe38

def z614 : W := mkw 0x0baac0002e4b0000 0x985d560001725800 0xa7e7e0001f1f801d 0x8d3f3f0000f8fc00

def z615 : W := mkw 0x0b00088024001081 0x2858004401200084 0x0000000000000000 0x0000000000000000

def z616 : W := mkw 0xc0412bfd8124dbec 0x0602095fec0926df 0x40001fff80007fe0 0x720000fffc0003ff

def z617 : W := mkw 0xdf9fe13b00000000 0x56fcff09d8000000 0x9fffe01f80000000 0x0cffff00fc000000

def z618 : W := mkw 0xdfffebfdffffdbec 0x9effff5feffffedf 0xffffffffffffffff 0xffffffffffffffff

def z619 : W := mkw 0x0000000074d20000 0x8800000003a69000 0x0000000060e00002 0x0000000003070000

def z620 : W := mkw 0x3415151651946502 0x01a0a8a8b28ca328 0xe407071c191c4715 0x6f203838e0c8e238

def z621 : W := mkw 0x0b8ac00000000000 0x105c560000000000 0x03e0e00000000000 0x001f070000000000

def z622 : W := mkw 0xdfdefeeb00000000 0x76fef7f758000000 0x1bf8f8e380000000 0x00dfc7c71c000000

def z623 : W := mkw 0x1f1c800074d20000 0x98f8e40003a69000 0xba18e00067e3800e 0x8dd0c700033f1c00

def z624 : W := mkw 0xbf68bee97e0036c1 0x2dfb45f74bf001b6 0xfff8fffffe007ff8 0x7fffc7fffff003ff

def z625 : W := mkw 0x8aaae8adaf6bd8a4 0x045557456d7b5ec5 0xfffff8fffffff8ff 0xdfffffc7ffffffc7

def z626 : W := mkw 0x60e3637c7f0df7e9 0x0b071b1be3f86fbf 0xe7e7e7fc7f1ffffd 0xff3f3f3fe3f8ffff

def z627 : W := mkw 0x7497753ed1bded2a 0x03a4bba9f68def69 0xfc1fff1ff9ffff17 0xefe0fff8ffcffff8

def z628 : W := mkw 0x3f351516ffb46d02 0x09f9a8a8b7fda368 0xffff1f1ffffc7f1f 0x6ffff8f8ffffe3f8

def z629 : W := mkw 0xcaeaeaedaf6bdaec 0x065757576d7b5ed7 0xfbf8f8ffe7e3f8ee 0xdfdfc7c7ff3f1fc7

def z630 : W := mkw 0x3415151250942502 0x01a0a8a89284a128 0xbc1f070079fc0717 0x2de0f83803cfe038

def z631 : W := mkw 0x20601ec07e0036c1 0x290300f603f001b6 0x60001fe07e007ff8 0x730000ff03f003ff

def z632 : W := mkw 0xf49ff53fd1b46d02 0x57a4ffa9fe8da368 0xfc1fff1ff9fc7f17 0x6fe0fff8ffcfe3f8

def z633 : W := mkw 0xdffffffb7e000000 0x7effffffdbf00000 0xfffffffffe000018 0x0ffffffffff00000

def z634 : W := mkw 0xffffffffffff6d02 0xfffffffffffffb68 0xffffffffffffff1f 0xeffffffffffffff8

def z635 : W := mkw 0x002000005a990000 0x8801000002d4c800 0x00000000181c0011 0x0000000000c0e000

def z636 : W := mkw 0xaa28a8adff62fee5 0x0d5145456ffb17f7 0xfa18f8ffffe3fffe 0xffd0c7c7ffff1fff

def z637 : W := mkw 0x1415151200000000 0x00a0a8a890000000 0x0407070000000000 0x0020383800000000

def z638 : W := mkw 0xc0ebe37d8b6fcb6c 0x06075f1bec5b7e5b 0xe7ffe7ff9fffc7ff 0xff3fff3ffcfffe3f

def z639 : W := mkw 0xffdffffff5f6fda6 0x77feffffffafb7ed 0xffffffffffffffff 0xffffffffffffffff

def z640 : W := mkw 0x0a00088000000000 0x0050004400000000 0x5a0018e000000000 0x0ad000c700000000

def z641 : W := mkw 0xbf1c9c8374003481 0x7df8e4e41ba001a4 0x18181803e0003800 0x00c0c0c01f0001c0

def z642 : W := mkw 0x0000088000001080 0x0000004400000084 0x400018e0000078e0 0x520000c7000003c7

def z643 : W := mkw 0x0000202c0100c020 0x0000010160080601 0x400000fc000040e0 0x52000007e0000207

def z644 : W := mkw 0x2000000074003481 0x0900000003a001a4 0x0000000060003800 0x00000000030001c0

def z645 : W := mkw 0x54f7777e0b0dc368 0x02a7bbbbf0586e1b 0xffffffff9f1fc7fd 0xfffffffffcf8fe3f

def z646 : W := mkw 0x9f48beeda562d8a4 0x24fa45f76d2b16c5 0xfff8ffffe7e3f8ee 0xdfffc7ffff3f1fc7

def z647 : W := mkw 0x5fffc3507edf0348 0x9afffe1a83f6f81a 0xbfffe7007fff871f 0xadffff3803fffc38

def z648 : W := mkw 0x1f600ac07e0012c1 0x28fb005603f00096 0x3fe000e07e0000f8 0x19ff000703f00007

def z649 : W := mkw 0x40e3637c7fdfc368 0x8a071b1be3fefe1b 0xe7e7e7fc7fffc7ff 0xff3f3f3fe3fffe3f

def z650 : W := mkw 0x3f751fd27e9437c3 0x29fba8fe93f4a1be 0x7fe71fe07e1c7ff9 0x7bff38ff03f0e3ff

def z651 : W := mkw 0x00a341140b0d4100 0x00051a08a0586a08 0xe7e7e71c1f1fc71d 0xef3f3f38e0f8fe38

def z652 : W := mkw 0xffeafee97e0036c1 0x7fff57f74bf001b6 0x7fe0ffe07e007ff8 0x7bff07ff03f003ff

def z653 : W := mkw 0x9f5c9ec300000000 0x74fae4f618000000 0x5ff81fe380000000 0x0affc0ff1c000000

def z654 : W := mkw 0xbffefeedfffbfee5 0xbdfff7f76fffdff7 0xffffffffffffffff 0xffffffffffffffff

def z655 : W := mkw 0x009ec00000000000 0x1004f60000000000 0x801fe00000000000 0x0400ff0000000000

def z656 : W := mkw 0x20000000000036c1 0x01000000000001b6 0x0000000000007fe0 0x70000000000003ff

def z657 : W := mkw 0x800028a900000000 0x0400014548000000 0x400018ff80000000 0x020000c7fc000000

def z658 : W := mkw 0x0000000481204800 0x0000000024090240 0x8018001f81e00006 0x0400c000fc0f0000

def z659 : W := mkw 0x1f2880007e420000 0x08f9440003f21000 0xbff8e0007fe3801e 0x8dffc70003ff1c00

def z660 : W := mkw 0x34151516d1b46d02 0x01a0a8a8b68da368 0x58181f1fe0e07f02 0x62c0c0f8ff0703f8

def z661 : W := mkw 0x3401151451046500 0x01a008a8a2882328 0xfc071f1c791c7f15 0x6fe038f8e3c8e3f8

def z662 : W := mkw 0x0001011000000000 0x0000080880000000 0xc407071c00000000 0x0e203838e0000000

def z663 : W := mkw 0x3f601ec4ff207ec1 0x29fb00f627f903f6 0xfff81fffffe07ffe 0x7fffc0ffffff03ff

def z664 : W := mkw 0xfffffffb7edb36c1 0xffffffffdbf6d9b6 0xffffffffffffffff 0xffffffffffffffff

def z665 : W := mkw 0x8b08888100000000 0x7458444408000000 0x0000000000000000 0x0000000000000000

def z666 : W := mkw 0xbe1cbcaff5f2fca6 0x05f0e5e57faf97e5 0xfa18f8ffe7e3f8ee 0xdfd0c7c7ff3f1fc7

def z667 : W := mkw 0x5fc37ff800000000 0x22fe1bffc0000000 0xdfe7fffc00000000 0x0eff3fffe0000000

def z668 : W := mkw 0x2001151200042502 0x010008a890002128 0x0000070000000700 0x2000003800000038

def z669 : W := mkw 0x8008a8ad8162d8a4 0x040045456c0b16c5 0xc018f8ff81e3f8e6 0xd600c7c7fc0f1fc7

def z670 : W := mkw 0x5ffee2687edb8268 0x9afff71343f6dc13 0xbfffe0e07fff80ff 0x9dffff0703fffc07

def z671 : W := mkw 0xca9fe9bb00000000 0x5654ff4dd8000000 0xda1ff8ff80000000 0x0ed0ffc7fc000000

def z672 : W := mkw 0x0a000884a562d8a4 0x00500044252b16c5 0x7a0018e067e3f8ee 0xdbd000c7033f1fc7

def z673 : W := mkw 0x20000004f5f6fda6 0x0100000027afb7ed 0x200000007fffffff 0xf100000003ffffff

def z674 : W := mkw 0x8a08a8a900000000 0x0450454548000000 0x0200e0e000000000 0x0010070700000000

def z675 : W := mkw 0x9f1cbcafa562d8a4 0x74f8e5e57d2b16c5 0xfa18f8ffe7e3f8ee 0xdfd0c7c7ff3f1fc7

def z676 : W := mkw 0x40e262680a098268 0x0207131340504c13 0xa7e7e0e01f1f80fd 0x9d3f3f0700f8fc07

def z677 : W := mkw 0x800028ad8120d8a4 0x040001456c0906c5 0xe200f8ff8703f8ec 0xdf1007c7fc381fc7

def z678 : W := mkw 0x40c3637c0104c368 0x02061b1be008261b 0xc7e7e7fc000047e0 0x7e3f3f3fe000023f

def z679 : W := mkw 0x0015011200000000 0x0000a80890000000 0x801f001f80000000 0x0400f800fc000000

def z680 : W := mkw 0xfffffffb5a002641 0x7fffffffdad00132 0xdfffffff98000710 0x2efffffffcc00038

def z681 : W := mkw 0x40c3435000000000 0x02061a1a80000000 0x05e7070000000000 0x002f383800000000

def z682 : W := mkw 0x0000000000000000 0x0000000000000000 0xb818000061e00006 0x0dc0c000030f0000

def z683 : W := mkw 0x3feadec07e4b36c1 0xb9ff56f603f259b6 0x7fe0ffe07e03fff8 0xfbff07ff03f01fff

def z684 : W := mkw 0x8a9ee8ada5fbd8a4 0x9454f7456d2fdec5 0xfa1ff8ffe7fff8ef 0xdfd0ffc7ff3fffc7

def z685 : W := mkw 0x0a00088024001080 0x0050004401200084 0x020000e0060000e8 0x1010000700300007

def z686 : W := mkw 0x0000202800008020 0x0000010140000401 0x0200e0e0060380e8 0x9010070700301c07

def z687 : W := mkw 0x2015151681b46d02 0x0100a8a8b40da368 0xc01f1f1f81fc7f07 0x6600f8f8fc0fe3f8

def z688 : W := mkw 0x34351516dbbdef6a 0x01a1a8a8b6ddef7b 0xfc1f1f1fffffffff 0xffe0f8f8ffffffff

def z689 : W := mkw 0x5fe3637c7f0dc368 0x0aff1b1be3f86e1b 0xffe7e7fc7f1fc7fd 0xffff3f3fe3f8fe3f

def z690 : W := mkw 0x9f1c9c8374d20000 0xfcf8e4e41ba69000 0x18181803e0e00002 0x00c0c0c01f070000

def z691 : W := mkw 0x7ff77ffeffbdffeb 0x2bffbbfff7fdefff 0xffffffffffffffff 0xffffffffffffffff

def z692 : W := mkw 0x14150116d1b44902 0x00a0a808b68da248 0xbc1f001ff9fc0017 0x0de0f800ffcfe000

def z693 : W := mkw 0x8a08a8a924420000 0x0450454549221000 0xfa18f8ffe7e3800e 0x8fd0c7c7ff3f1c00

def z694 : W := mkw 0x0001011401044100 0x00000808a0082208 0x8007001c011c0005 0x04003800e008e000

def z695 : W := mkw 0x1f001c8000000000 0x20f800e400000000 0x1800180000000000 0x00c000c000000000

def z696 : W := mkw 0x000000040100c020 0x0000000020080601 0x200000000703c0ec 0xd100000000381e07

def z697 : W := mkw 0x8a08888100000000 0x0450444408000000 0x1818180380000000 0x00c0c0c01c000000

def z698 : W := mkw 0x0000000024420000 0x0000000001221000 0x2000000067e3800e 0x81000000033f1c00

def z699 : W := mkw 0x0a00000024000000 0x0050000001200000 0x3a00000066000008 0x09d0000003300000

def z700 : W := mkw 0x34011516d1246d02 0x01a008a8b6892368 0x7c001f1ff8007f10 0x6be000f8ffc003f8

def z701 : W := mkw 0x1fbfd5127edb0000 0x98fdfea893f6d800 0xffffff1fffff801f 0x8ffffff8fffffc00

def z702 : W := mkw 0x0000000024001080 0x0000000001200084 0x20000000660078e8 0x51000000033003c7

def z703 : W := mkw 0x1514000050900000 0x98a8a00002848000 0x0000000000000000 0x0000000000000000

def z704 : W := mkw 0x3f201c807e003481 0x29f900e403f001a4 0x3fe018007e003818 0x09ff00c003f001c0

def z705 : W := mkw 0x0b400ac000000000 0x205a005600000000 0x03e000e000000000 0x001f000700000000

def z706 : W := mkw 0x8a08a8ad2542d0a4 0x04504545692a1685 0xe200e0fc0703c0ec 0xdf100707e0381e07

def z707 : W := mkw 0x3f601ec07e9936c1 0xa9fb00f603f4c9b6 0x7fe01fe07e1c7ff9 0x7bff00ff03f0e3ff

def z708 : W := mkw 0x40e3637c8b2dcb68 0x02071b1be4596e5b 0xe7ffe7ff9fffc7ff 0xff3fff3ffcfffe3f

def z709 : W := mkw 0xdfdffffb74db0000 0xfefeffffdba6d800 0xdfffffffe1ff8007 0x8effffffff0ffc00

def z710 : W := mkw 0xe0bfe13b7e0036c1 0x5f05ff09dbf001b6 0xa01fe01ffe007ff8 0x7500ff00fff003ff

def z711 : W := mkw 0x3fbedc807edb3481 0xb9fdf6e403f6d9a4 0xfffff8e07ffff8ff 0xdfffffc703ffffc7

def z712 : W := mkw 0x40c3777a00000000 0x02061bbbd0000000 0xc7e7ffff80000000 0x0e3f3ffffc000000

def z713 : W := mkw 0xdfdffffb00428024 0x76feffffd8021401 0xdfffffff80038000 0x8efffffffc001c00

def z714 : W := mkw 0x00b640000a990000 0x0005b2000054c800 0xa7ffe0001fff801f 0x8d3fff0000fffc00

def z715 : W := mkw 0xdfdffffb24001081 0x7efeffffd9200084 0xdfffffff80000000 0x0efffffffc000000

def z716 : W := mkw 0x1fbed4027edb0000 0x98fdf6a013f6d800 0xbffff803ffff801f 0x8dffffc01ffffc00

def z717 : W := mkw 0x34151516d1b46d02 0x01a0a8a8b68da368 0x9c1f1f1ff9fc3f17 0x24e0f8f8ffcfe1f8

def z718 : W := mkw 0xcbeaeae92e4b92ed 0x2e5f575749725c97 0x03e0e0e0060380e8 0x901f070700301c07

def z719 : W := mkw 0x40e3637c0b0dc368 0x02071b1be0586e1b 0x87e7e7fc1f1f87fd 0xb43f3f3fe0f8fc3f

def z720 : W := mkw 0xdedffffb00000000 0x06f6ffffd8000000 0xdfffffff80000000 0x0efffffffc000000

def z721 : W := mkw 0x1fbedc807edb0000 0xb8fdf6e403f6d800 0xbffff8007fff801f 0x8dffffc003fffc00

def z722 : W := mkw 0xffdffffb74d23481 0xfffeffffdba691a4 0xdfffffffe0e03802 0x0effffffff0701c0

def z723 : W := mkw 0x15bec0005adb0000 0x98adf60002d6d800 0xbdffe00079ff8017 0x8defff0003cffc00

def z724 : W := mkw 0xbe1dbdbb74d6b5a6 0x05f0ededdba6b5ad 0x0607e7e01e1f87f9 0xb0303f3f00f0fc3f

def z725 : W := mkw 0x20200004dbbd6d02 0x0101000026ddeb68 0x200000007fffff1f 0xe100000003fffff8

def z726 : W := mkw 0x1fbed4007edb0000 0x98fdf6a003f6d800 0xffffff007fff801f 0x8ffffff803fffc00

def z727 : W := mkw 0x40e343500a0d0348 0x02071a1a8050681a 0xe7e7e7e01f1fc7fd 0xff3f3f3f00f8fe3f

def z728 : W := mkw 0x0b750bd6afb45bc3 0x285ba85eb57da2de 0x83ff00ff87fc00ef 0x141ff807fc3fe007

def z729 : W := mkw 0x4041237c8124cb68 0x0202091be409265b 0x40001fff80007fe0 0x720000fffc0003ff

def z730 : W := mkw 0x0015011681b44902 0x0000a808b40da248 0xfc1f1f1ff9fc7f17 0x6fe0f8f8ffcfe3f8

def z731 : W := mkw 0x55d75756a562d8a4 0x72aebabab52b16c5 0x25e7070067e3f8ee 0xd12f3838033f1fc7

def z732 : W := mkw 0x3f601ec07e0036c1 0x29fb00f603f001b6 0xfff81fe07fe07ffe 0x7fffc0ff03ff03ff

def z733 : W := mkw 0x5fdff77a00000000 0x12feffbbd0000000 0xdfffffff80000000 0x0efffffffc000000

def z734 : W := mkw 0xc09fe13d81ffc92c 0x9604ff09ec0ffe49 0x801fe01f81ff8007 0x8400ff00fc0ffc00

def z735 : W := mkw 0x1555175200000000 0x20aaa8ba90000000 0xddff1f1f80000000 0x0eeff8f8fc000000

def z736 : W := mkw 0xc0613ffb7edb0000 0xee0309ffdbf6d800 0x60001fffffff801f 0x830000fffffffc00

def z737 : W := mkw 0xdfdfe37b00000000 0x56feff1bd8000000 0xdfffe7ff80000000 0x0effff3ffc000000

def z738 : W := mkw 0x8a08a8ada566d9a4 0x045045456d2b36cd 0xfa18f8ffffffffff 0xffd0c7c7ffffffff

def z739 : W := mkw 0xcadfebfb00000000 0x5656ff5fd8000000 0xdfffffff80000000 0x0efffffffc000000

def z740 : W := mkw 0x15b640007edb0000 0x98adb20003f6d800 0xa7e7e0007fff801f 0x8d3f3f0003fffc00

def z741 : W := mkw 0x5f5da37c75d6c368 0x9afaed1be3aeb61b 0x581807fc60e047e2 0x72c0c03fe307023f

def z742 : W := mkw 0x40e3637e8b2dcb6a 0x02071b1bf4596e5b 0xe7e7e7ff9f1fc7fd 0xff3f3f3ffcf8fe3f

def z743 : W := mkw 0xebcaeaedd1b46d02 0x775e57576e8da368 0x23e0e0e079fc7f17 0x611f070703cfe3f8

def z744 : W := mkw 0xdfdffffb00090000 0x76feffffd8004800 0xdfffffff811f8005 0x8efffffffc08fc00

def z745 : W := mkw 0xcbcaeae900000000 0x765e575748000000 0x83f8e0ff80000000 0x041fc707fc000000

def z746 : W := mkw 0x3f601ec07e0036c1 0x29fb00f603f001b6 0x5be01fe066007fe8 0x72df00ff033003ff

def z747 : W := mkw 0x3f601ec07e0036c1 0x29fb00f603f001b6 0xfff81ffffe007ff8 0x7fffc0fffff003ff

def z748 : W := mkw 0x3f601ec07e0036c1 0x29fb00f603f001b6 0x27e007e07e007ff8 0x713f003f03f003ff

def z749 : W := mkw 0xc0c3637b00000000 0x46061b1bd8000000 0xc7e7e7ff80000000 0x0e3f3f3ffc000000

def z750 : W := mkw 0x00e2626c0b09c260 0x0007131360584e13 0xe7e7e7fc1f1fc7fd 0xff3f3f3fe0f8fe3f

def z751 : W := mkw 0x00200004af6bd8a4 0x00010000257b5ec5 0x200000007ffff8ff 0xd100000003ffffc7

def z752 : W := mkw 0x3f401ec0740036c1 0x29fa00f603a001b6 0x5fe01fe060007fe0 0x7aff00ff030003ff

def z753 : W := mkw 0xffdffffb240036c1 0x77feffffd92001b6 0xffffffffe6007fe8 0x7fffffffff3003ff

def z754 : W := mkw 0x9f5d9fd300000000 0x74faecfe98000000 0xdfff1fff80000000 0x0efff8fffc000000

def z755 : W := mkw 0xffdffffb00003481 0x77feffffd80001a4 0xdfffffff80003800 0x0efffffffc0001c0

def z756 : W := mkw 0x00200004fffb4800 0x8801000027ffda40 0x200000007ffff81f 0xc100000003ffffc0

def z757 : W := mkw 0xcbcbebfb00000000 0x765e5f5fd8000000 0x03e0e0ff80000000 0x001f0707fc000000

def z758 : W := mkw 0xdfdffffb24000000 0x76feffffd9200000 0xffffffffe6000008 0x0fffffffff300000

def z759 : W := mkw 0x8b48aae900000000 0x245a455748000000 0xdbf8f8ff80000000 0x0edfc7c7fc000000

def z760 : W := mkw 0x343515127e0036c1 0x09a1a8a893f001b6 0xfc1f1f1ffe007ff8 0x7fe0f8f8fff003ff

def z761 : W := mkw 0x20dedec000db36c1 0xb106f6f60006d9b6 0xc01fffe001ffffe7 0xf600ffff000fffff

def z762 : W := mkw 0xdfdffffb00000000 0x76feffffd8000000 0xffffffffe1e00006 0x0fffffffff0f0000

def z763 : W := mkw 0x143515127edb0000 0x88a1a8a893f6d800 0xfc1f1f1fffff801f 0x8fe0f8f8fffffc00

def z764 : W := mkw 0xdf553ffb00000000 0x66faa9ffd8000000 0xdfff1fff80000000 0x0efff8fffc000000

def z765 : W := mkw 0x2001151681246d02 0x010008a8b4092368 0xfc1f1f1ff9fc7f17 0x6fe0f8f8ffcfe3f8

def z766 : W := mkw 0x8a08a8ada562d8a4 0x045045456d2b16c5 0xfe18ffffffe3fffe 0xfff0c7ffffff1fff

def z767 : W := mkw 0x8b08a8ada562d8a5 0x2c5845456d2b16c5 0xfa18f8ffe7e3f8ee 0xdfd0c7c7ff3f1fc7

def z768 : W := mkw 0xd5dff77b00000000 0x76aeffbbd8000000 0xddffff1f80000000 0x0eeffff8fc000000

def z769 : W := mkw 0xbf1c9c83f4f23c86 0x9df8e4e41fa791e4 0x18181803e0e03802 0x00c0c0c01f0701c0

def z770 : W := mkw 0x1faac0007e4b0000 0x08fd560003f25800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z771 : W := mkw 0x35151516d1b46d03 0x29a8a8a8b68da368 0xfc1f1f1ff9fc7f17 0x6fe0f8f8ffcfe3f8

def z772 : W := mkw 0x5fd75fd200000000 0x72febafe90000000 0xdfff1fff80000000 0x0efff8fffc000000

def z773 : W := mkw 0x40e3637c0b0dc368 0x02071b1be0586e1b 0xffffffff9f1fc7fd 0xfffffffffcf8fe3f

def z774 : W := mkw 0x34011514d1246d00 0x01a008a8a6892368 0xfc1f1f1ff9fc7f17 0x6fe0f8f8ffcfe3f8

def z775 : W := mkw 0xdf9ff53b00000000 0x56fcffa9d8000000 0xdfffff1f80000000 0x0efffff8fc000000

def z776 : W := mkw 0x3f689ec07e0036c1 0x29fb44f603f001b6 0xfff8ffe07e007ff8 0x7fffc7ff03f003ff

def z777 : W := mkw 0xb568b66ddb62ee65 0x2dab45b36edb1773 0x85f8e71f99e38716 0xa42fc738fccf1c38

def z778 : W := mkw 0x3f689ec07e4236c1 0xb9fb44f603f211b6 0x7fe01fe07e007ff8 0x7bff00ff03f003ff

def z779 : W := mkw 0x35601ec07e0036c1 0x29ab00f603f001b6 0x65e01fe07e007ff8 0x732f00ff03f003ff

def z780 : W := mkw 0xbf689ec17e0036c1 0x7dfb44f60bf001b6 0x7fe01fe07e007ff8 0x7bff00ff03f003ff

def z781 : W := mkw 0x0a0028aca520d8a0 0x00500145652906c5 0xfa18f8ffe7e3f8ee 0xdfd0c7c7ff3f1fc7

def z782 : W := mkw 0x0abec0002edb0000 0x9055f6000176d800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z783 : W := mkw 0x20200004dbbd6f4a 0x0101000026ddeb7a 0x2000000079fc7f17 0x6100000003cfe3f8

def z784 : W := mkw 0x009ec00000db0000 0x9004f6000006d800 0x87ffe00001ff8007 0x8c3fff00000ffc00

def z785 : W := mkw 0x75f757525a9d274a 0x9bafbaba92d4e93a 0x05e70700181c0711 0x202f383800c0e038

def z786 : W := mkw 0x002000048b6fcb6c 0x00010000245b7e5b 0x200000001fffc7ff 0xf100000000fffe3f

def z787 : W := mkw 0x9f3c9c870b0dc368 0x74f9e4e438586e1b 0x381818039f1fc7fd 0xf1c0c0c01cf8fe3f

def z788 : W := mkw 0xcacbfffb00000000 0x66565fffd8000000 0xdfffffff80000000 0x0efffffffc000000

def z789 : W := mkw 0x55d7575200000000 0x72aebaba90000000 0x85ff071f80000000 0x042ff838fc000000

def z790 : W := mkw 0x4041237e8124cb6a 0x0202091bf409265b 0x400007ff800047e0 0x7200003ffc00023f

def z791 : W := mkw 0x1f9ec00074db0000 0x98fcf60003a6d800 0x9fffe00061ff8007 0x8cffff00030ffc00

def z792 : W := mkw 0xffdffffb50942502 0x77feffffda84a128 0xfffffffff81c7f11 0x6fffffffffc0e3f8

def z793 : W := mkw 0x00200004af62dae4 0x00010000257b16d7 0x200000007fe3fffe 0xf100000003ff1fff

def z794 : W := mkw 0x20200004dbb46f43 0x0901000026dda37a 0x2000000079fc7f17 0x6100000003cfe3f8

def z795 : W := mkw 0x1f9ec00074d20000 0x10fcf60003a69000 0xbfffe0007fff801f 0x8dffff0003fffc00

def z796 : W := mkw 0x20200004ffffef6a 0x8901000027ffff7b 0x200000007fffffff 0xf100000003ffffff

def z797 : W := mkw 0x01bec0000adb0000 0x980df6000056d800 0x81ffe00001ff8007 0x840fff00000ffc00

def z798 : W := mkw 0x4083613c816fc92c 0x02041b09e40b7e49 0x8007e01c01ff8007 0x84003f00e00ffc00

def z799 : W := mkw 0x159ec00000db0000 0x90acf6000006d800 0x85ffe00001ff8007 0x842fff00000ffc00

def z800 : W := mkw 0x40e3637c0b0dc368 0x02071b1be0586e1b 0xffffe7fc7fffc7ff 0xffffff3fe3fffe3f

def z801 : W := mkw 0x8a08a8a924421080 0x0450454549221084 0xfa18f8ffe7e3f8ee 0xdfd0c7c7ff3f1fc7

def z802 : W := mkw 0xdfdffffb00000000 0x76feffffd8000000 0xffffffffe0007800 0x4fffffffff0003c0

def z803 : W := mkw 0xc0dfe37b00000000 0x5606ff1bd8000000 0x83ffe0ff80000000 0x041fff07fc000000

def z804 : W := mkw 0x00e242440b0dc368 0x0007121220586e1b 0xe7e7e7e01f1fc7fd 0xff3f3f3f00f8fe3f

def z805 : W := mkw 0x3f601ec07e0036c1 0x29fb00f603f001b6 0xffe0ffe07f03fffc 0xffff07ff03f81fff

def z806 : W := mkw 0xbf7c9ec37ed236c1 0xfdfbe4f61bf691b6 0x7ff81fe3fee07ffa 0x7bffc0ff1ff703ff

def z807 : W := mkw 0xdfdffffb00008020 0x76feffffd8000401 0xdfffffff860380e8 0x9efffffffc301c07

def z808 : W := mkw 0x20200004dbbd6d02 0x8901000026ddeb68 0x2000000079fc7f17 0x6100000003cfe3f8

def z809 : W := mkw 0x3f601ec07e9036c1 0x29fb00f603f481b6 0x7fe01fe07ffc7fff 0x7bff00ff03ffe3ff

def z810 : W := mkw 0xe0613ffb7e0036c1 0x6f0309ffdbf001b6 0x60001ffffe007ff8 0x730000fffff003ff

def z811 : W := mkw 0x40e3637c0b0dc368 0x02071b1be0586e1b 0x27e7e7e01f1fc7fd 0xf13f3f3f00f8fe3f

def z812 : W := mkw 0x1497551200000000 0x00a4baa890000000 0xdfffff1f80000000 0x0efffff8fc000000

def z813 : W := mkw 0xcbcbfffb00000000 0x765e5fffd8000000 0xc7e7ffff80000000 0x0e3f3ffffc000000

def z814 : W := mkw 0x1f3c80007ed20000 0x08f9e40003f69000 0xbfffe0007fff801f 0x8dffff0003fffc00

def z815 : W := mkw 0xdfdffffb50900000 0x76feffffda848000 0xdfffffff981c0011 0x0efffffffcc0e000

def z816 : W := mkw 0x3f401ec0240036c1 0x21fa00f6012001b6 0x7fe01fe066007fe8 0x7bff00ff033003ff

def z817 : W := mkw 0xd4d77ffb00000000 0x66a6bbffd8000000 0xdfffffff80000000 0x0efffffffc000000

def z818 : W := mkw 0x3f7c9ec07e0036c1 0x39fbe4f603f001b6 0x7ff81fe07e007ff8 0x7bffc0ff03f003ff

def z819 : W := mkw 0x40d7637a00000000 0x0206bb1bd0000000 0xc7ffe7ff80000000 0x0e3fff3ffc000000

def z820 : W := mkw 0x1f401ec4a562d8a4 0x20fa00f6252b16c5 0x7fe01fe067e3f8ee 0xdbff00ff033f1fc7

def z821 : W := mkw 0xdfcbfffb00000000 0x76fe5fffd8000000 0x5fe0ffff80000000 0x0aff07fffc000000

def z822 : W := mkw 0x34141404d1b06c00 0x01a0a0a0268d8360 0xfc1f1f1ff9fc7f17 0x6fe0f8f8ffcfe3f8

def z823 : W := mkw 0x3f601ec07e0036c1 0x29fb00f603f001b6 0x47e01fe01e007ff8 0x723f00ff00f003ff

def z824 : W := mkw 0x75f757525a992641 0xfbafbaba92d4c932 0x05e70700181c0711 0x202f383800c0e038

def z825 : W := mkw 0x3f601ec05a002640 0x21fb00f602d00132 0x7fe01fe07e007ff8 0x7bff00ff03f003ff

def z826 : W := mkw 0x4083613c81bdc92a 0x02041b09e40dee49 0x8007e01c01ff8007 0x84003f00e00ffc00

def z827 : W := mkw 0xffdffffb74003481 0x7ffeffffdba001a4 0xffffffffe60078e8 0x5fffffffff3003c7

def z828 : W := mkw 0x2babd516af6f6d02 0x995d5ea8b57b7b68 0x43e0ff1f8603ff08 0xe21f07f8fc301ff8

def z829 : W := mkw 0x3f6016407e002640 0x09fb00b203f00132 0x7fe01fe07e007ff8 0x7bff00ff03f003ff

def z830 : W := mkw 0xcbdfebfb00000000 0x765eff5fd8000000 0xc7ffe7ff80000000 0x0e3fff3ffc000000

def z831 : W := mkw 0xcaebcbd1ae6f1bcc 0x06575e5e8d7378de 0x1dff1f03f8fc3f13 0x20eff8f81fc7e1f8

def z832 : W := mkw 0x7f837dbc750df5a9 0x2bfc1bede3a86fad 0x9807f81c611fb805 0x84c03fc0e308fdc0

def z833 : W := mkw 0x00a3613c0b0dc120 0x00051b09e0586e09 0xe7e7e7fc1f1fc7fd 0xff3f3f3fe0f8fe3f

def z834 : W := mkw 0x20200004fffbfee5 0x8901000027ffdff7 0x200000007fffffff 0xf100000003ffffff

def z835 : W := mkw 0x1f401ec000000000 0x20fa00f600000000 0xdff81fff80000000 0x0effc0fffc000000

def z836 : W := mkw 0xd5d77ffb00000000 0x76aebbffd8000000 0xddff1fff80000000 0x0eeff8fffc000000

def z837 : W := mkw 0xdf9fe9bb00000000 0x56fcff4dd8000000 0xdffff8ff80000000 0x0effffc7fc000000

def z838 : W := mkw 0xe0413fff8124fda6 0x670209fffc0927ed 0x40001fff80007fe0 0x720000fffc0003ff

def z839 : W := mkw 0xc09fe13f816fc92c 0x5604ff09fc0b7e49 0x801fe01f81ff8007 0x8400ff00fc0ffc00

def z840 : W := mkw 0x0bbec0007edb0000 0x985df60003f6d800 0xa3ffe0007fff801f 0x851fff0003fffc00

def z841 : W := mkw 0x0baac0002e4b0000 0x985d560001725800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z842 : W := mkw 0x00200004af6bd8a4 0x88010000257b5ec5 0x2000000067e3f8ee 0xd1000000033f1fc7

def z843 : W := mkw 0x14150114d1b44900 0x00a0a808a68da248 0xfc1f1f1ff9fc7f17 0x6fe0f8f8ffcfe3f8

def z844 : W := mkw 0xd5d77ffb00000000 0x76aebbffd8000000 0xc7e7ffff80000000 0x0e3f3ffffc000000

def z845 : W := mkw 0xc0c36bf900000000 0x06061b5fc8000000 0xc7e7ffff80000000 0x0e3f3ffffc000000

def z846 : W := mkw 0x9f9efcab00000000 0x74fcf7e558000000 0xdffff8ff80000000 0x0effffc7fc000000

def z847 : W := mkw 0x1f9ec004a562d8a4 0x10fcf600252b16c5 0xbfffe00067e3f8ee 0xddffff00033f1fc7

def z848 : W := mkw 0x3f741ec07e0036c1 0x29fba0f603f001b6 0xffff1fe07e007ff8 0x7ffff8ff03f003ff

def z849 : W := mkw 0xbf1c9c81f4f23c85 0xbdf8e4e40fa791e4 0x18181803e0e03802 0x00c0c0c01f0701c0

def z850 : W := mkw 0x356016405a002641 0x29ab00b202d00132 0x7fe01fe07e007ff8 0x7bff00ff03f003ff

def z851 : W := mkw 0x3f601ec07e0036c1 0x29fb00f603f001b6 0xffe71fe07f1c7ffd 0x7fff38ff03f8e3ff

def z852 : W := mkw 0xdfdffffb00000000 0x76feffffd8000000 0x9dffff1f80000000 0x04effff8fc000000

def z853 : W := mkw 0x00200004ffffdbec 0x8801000027fffedf 0x200000007fffffff 0xf100000003ffffff

def z854 : W := mkw 0xdfdff77b00000000 0x76feffbbd8000000 0x9fffe71f80000000 0x0cffff38fc000000

def z855 : W := mkw 0xdfdffffb00000240 0x76feffffd8000012 0xdfffffff800047e0 0x7efffffffc00023f

def z856 : W := mkw 0x8a08a8a9a46298a4 0x045045454d2314c5 0xda18f8ffe6e3b8ea 0x9ed0c7c7ff371dc7

def z857 : W := mkw 0x1fdfdfd200000000 0x30fefefe90000000 0xdfffffff80000000 0x0efffffffc000000

def z858 : W := mkw 0x00bec0007edb0000 0x9805f60003f6d800 0xa7ffe0007fff801f 0x8d3fff0003fffc00

def z859 : W := mkw 0x4041237c8124dbec 0x0202091be40926df 0x400007fc00007fe0 0x7200003fe00003ff

def z860 : W := mkw 0x95b668addbb9d8a4 0x9cadb3456eddcec5 0x45e718ff981c78f1 0x522f38c7fcc0e3c7

def z861 : W := mkw 0xbf1c9c83f4f23c87 0x2df8e4e41fa791e4 0x18181803e0e03802 0x00c0c0c01f0701c0

def z862 : W := mkw 0x0b600ac02e0012c1 0x285b005601700096 0x7fe01fe07e007ff8 0x7bff00ff03f003ff

def z863 : W := mkw 0x00200004fffbc824 0x8801000027ffde41 0x200000007fff801f 0x8100000003fffc00

def z864 : W := mkw 0x2b601ec02e0036c1 0x295b00f6017001b6 0x7be01fe066007fe8 0x7bdf00ff033003ff

def z865 : W := mkw 0xdfdffffb00000000 0x76feffffd8000000 0xffffffff98004710 0x6ffffffffcc00238

def z866 : W := mkw 0x1fbec0000adb0000 0x90fdf6000056d800 0xbfffe0001fff801f 0x8dffff0000fffc00

def z867 : W := mkw 0x00a240000a090000 0x0005120000504800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z868 : W := mkw 0xd4dff77b00000000 0x56a6ffbbd8000000 0xdfffffff80000000 0x0efffffffc000000

def z869 : W := mkw 0xc041237d8124cb6c 0x0602091bec09265b 0x400007ff800047e0 0x7200003ffc00023f

def z870 : W := mkw 0xdfdffffb74d20000 0xfefeffffdba69000 0xffffffffe7e3800e 0x8fffffffff3f1c00

def z871 : W := mkw 0x1f15151200000000 0x00f8a8a890000000 0xdfff1f1f80000000 0x0efff8f8fc000000

def z872 : W := mkw 0x3f601ec00a0036c1 0x21fb00f6005001b6 0x7fe01fe01e007ff8 0x7bff00ff00f003ff

def z873 : W := mkw 0x2b600ac07e0036c1 0x295b005603f001b6 0x67e007e07e007ff8 0x7b3f003f03f003ff

def z874 : W := mkw 0xcbcaeaeda562d8a4 0x765e57576d2b16c5 0x23e0e0e067e3f8ee 0xd11f0707033f1fc7

def z875 : W := mkw 0x20200004ff20fee5 0x0901000027f907f7 0x200000007e007ff8 0x7100000003f003ff

def z876 : W := mkw 0xdfdffffb00040348 0x76feffffd800201a 0xdfffffff80000700 0x2efffffffc000038

def z877 : W := mkw 0xdfdffffb00040100 0x76feffffd8002008 0xdfffffff981c0711 0x2efffffffcc0e038

def z878 : W := mkw 0xdfdefeeb00000000 0x76fef7f758000000 0xdbf8f8ff80000000 0x0edfc7c7fc000000

def z879 : W := mkw 0xcacaeae900000000 0x0656575748000000 0xdbf8f8ff80000000 0x0edfc7c7fc000000

def z880 : W := mkw 0x15bec0007edb0000 0x98adf60003f6d800 0xa5ffe0007fff801f 0x852fff0003fffc00

def z881 : W := mkw 0x8a08a8ada562d8a4 0x045045456d2b16c5 0x5a18f8ffe6e3f8ea 0xd2d0c7c7ff371fc7

def z882 : W := mkw 0xcbcbfffb00000000 0x765e5fffd8000000 0xdbf8ffff80000000 0x0edfc7fffc000000

def z883 : W := mkw 0x75f757525a9d274b 0x2bafbaba92d4e93a 0x05e70700181c0711 0x202f383800c0e038

def z884 : W := mkw 0x9f5cbeeb00000000 0x74fae5f758000000 0xdff8ffff80000000 0x0effc7fffc000000

def z885 : W := mkw 0x00aac0000a4b0000 0x0005560000525800 0xa7ffe0001fff801f 0x8d3fff0000fffc00

def z886 : W := mkw 0xdfdfdfd300000000 0x76fefefe98000000 0xddff1f1f80000000 0x0eeff8f8fc000000

def z887 : W := mkw 0x1fbec0007edb0240 0x98fdf60003f6d812 0xbfffe0007fffc7ff 0xfdffff0003fffe3f

def z888 : W := mkw 0x8008a02d8162c824 0x040045016c0b1641 0xfa18f8ffe7e3f8ee 0xdfd0c7c7ff3f1fc7

def z889 : W := mkw 0x3f741ec27e9036c3 0x29fba0f613f481b6 0x7fe01fe07e007ff8 0x7bff00ff03f003ff

def z890 : W := mkw 0xbfbedc837edb3481 0xfdfdf6e41bf6d9a4 0xbffff803ffffb81f 0x8dffffc01ffffdc0

def z891 : W := mkw 0x3f741ec07edb36c1 0xa9fba0f603f6d9b6 0xffff1fe07fffffff 0xfffff8ff03ffffff

def z892 : W := mkw 0xdfdffffb24421080 0x76feffffd9221084 0xffffffffe7e3f8ee 0xdfffffffff3f1fc7

def z893 : W := mkw 0x34151516d1b46d02 0x01a0a8a8b68da368 0xfe1fff1fffffff1f 0xeff0fff8fffffff8

def z894 : W := mkw 0xdfdffffb00000000 0x76feffffd8000000 0xffffffff8703800c 0x8ffffffffc381c00

def z895 : W := mkw 0x1fbec0007edb0000 0x98fdf60003f6d800 0xfffff8007ffff81f 0xcfffffc003ffffc0

def z896 : W := mkw 0xa0413fff8124ffe7 0x250209fffc0927ff 0x40001fff80007fe0 0x720000fffc0003ff

def z897 : W := mkw 0x00200004ffff4902 0x8801000027fffa48 0x200000007fff801f 0x8100000003fffc00

def z898 : W := mkw 0xc09fe13f81bdc92a 0x5604ff09fc0dee49 0x801fe01f81ff8007 0x8400ff00fc0ffc00

def z899 : W := mkw 0x9fbec8817edb0000 0xfcfdf6440bf6d800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z900 : W := mkw 0x3f741ec07e9036c1 0xb9fba0f603f481b6 0x7fe01fe07e007ff8 0x7bff00ff03f003ff

def z901 : W := mkw 0x3fbed4007edb2400 0x99fdf6a003f6d920 0xbffff8007fffb81f 0x8dffffc003fffdc0

def z902 : W := mkw 0x1fa240007edb0000 0x88fd120003f6d800 0xbfe7e0007fff801f 0x8dff3f0003fffc00

def z903 : W := mkw 0xbf1c9c8374d23481 0xfdf8e4e41ba691a4 0x18181803e0e03802 0x00c0c0c01f0701c0

def z904 : W := mkw 0x002000048b2dcb68 0x0001000024596e5b 0x200000007fffffff 0xf100000003ffffff

def z905 : W := mkw 0x1fbec0007edb0000 0x98fdf60003f6d800 0xfffff81fffff801f 0x8fffffc0fffffc00

def z906 : W := mkw 0x9fbec8817edb0000 0x9cfdf6440bf6d800 0xbffff803ffff801f 0x8dffffc01ffffc00

def z907 : W := mkw 0xdfdffffb000090a4 0x76feffffd8000485 0xdfffffff800000e0 0x1efffffffc000007

def z908 : W := mkw 0x5fd77ffa00000000 0x22febbffd0000000 0xdfffffff80000000 0x0efffffffc000000

def z909 : W := mkw 0x1fbec8807edb1081 0xb8fdf64403f6d884 0xbfffe0007fff801f 0x8dffff0003fffc00

def z910 : W := mkw 0xdfdffffb24001080 0x76feffffd9200084 0xdfffffffe0003800 0x0effffffff0001c0

def z911 : W := mkw 0x3f6002407e0036c1 0x09fb001203f001b6 0x7fe007e07e007ff8 0x7bff003f03f003ff

def z912 : W := mkw 0x74f6766adab9ae6a 0x03a7b3b356d5cd73 0x1bf8f8e3e6e3b8ea 0x90dfc7c71f371dc7

def z913 : W := mkw 0x409fe13e81ffc92a 0x9204ff09f40ffe49 0x801fe01f81ff8007 0x8400ff00fc0ffc00

def z914 : W := mkw 0x9f9ffdbb00000000 0x14fcffedd8000000 0xdfffffff80000000 0x0efffffffc000000

def z915 : W := mkw 0x3f401ec4d1b46d02 0x21fa00f6268da368 0x7fe01fe079fc7f17 0x6bff00ff03cfe3f8

def z916 : W := mkw 0x1fbec8807edb1080 0x98fdf64403f6d884 0xbffff8007fffb81f 0x8dffffc003fffdc0

def z917 : W := mkw 0xffdffffb00002641 0x77feffffd8000132 0xdfffffff80000700 0x2efffffffc000038

def z918 : W := mkw 0xdfdffffb24db0000 0xf6feffffd926d800 0xffffffffe7ff800f 0x8fffffffff3ffc00

def z919 : W := mkw 0xcbeaeae92e4b92ec 0x765f575749725c97 0x03e0e0e0060380e8 0x901f070700301c07

def z920 : W := mkw 0x3e601ec07e0036c0 0x01f300f603f001b6 0x7fe01fe07e007ff8 0x7bff00ff03f003ff

def z921 : W := mkw 0x40c3637800000000 0x02061b1bc0000000 0xdfffffff80000000 0x0efffffffc000000

def z922 : W := mkw 0x40e363780a090240 0x02071b1bc0504812 0xe7e7e7fc1f1fc7fd 0xff3f3f3fe0f8fe3f

def z923 : W := mkw 0xffdffffb50902400 0x77feffffda848120 0xfffffffff9fc7f17 0x6fffffffffcfe3f8

def z924 : W := mkw 0xdfdffffb24420000 0x76feffffd9221000 0xdfffffffe0e00002 0x0effffffff070000

def z925 : W := mkw 0x1f9ec00000000000 0x10fcf60000000000 0xdffff81f80000000 0x0effffc0fc000000

def z926 : W := mkw 0x40c3637c0104c120 0x02061b1be0082609 0xe7e7e7fc1f1fc7fd 0xff3f3f3fe0f8fe3f

def z927 : W := mkw 0xe0413fff8124ffee 0x070209fffc0927ff 0x40001fff80007fe0 0x720000fffc0003ff

def z928 : W := mkw 0x3f741ec27e0036c1 0x29fba0f613f001b6 0x7ff81fe3fe007ff8 0x7bffc0ff1ff003ff

def z929 : W := mkw 0x34151516d1b46d02 0x01a0a8a8b68da368 0x5c1f1f1ff8fc7f13 0x62e0f8f8ffc7e3f8

def z930 : W := mkw 0xc0c37ffb00000000 0x66061bffd8000000 0x45e71fff80000000 0x022f38fffc000000

def z931 : W := mkw 0xdfdfebfb00000000 0x76feff5fd8000000 0x9fffe0ff80000000 0x0cffff07fc000000

def z932 : W := mkw 0x20200004ffbdffeb 0x0901000027fdefff 0x200000007fffffff 0xf100000003ffffff

def z933 : W := mkw 0x2b601ec07e0036c1 0x295b00f603f001b6 0x63e01fe07e007ff8 0x731f00ff03f003ff

def z934 : W := mkw 0xdf49bffb00000000 0x66fa4dffd8000000 0xdff8ffff80000000 0x0effc7fffc000000

def z935 : W := mkw 0x3f741ec07e9036c1 0x29fba0f603f481b6 0x7fe71fe07e1c7ff9 0x7bff38ff03f0e3ff

def z936 : W := mkw 0x9f403ee900000000 0x24fa01f748000000 0x5fe01fff80000000 0x0aff00fffc000000

def z937 : W := mkw 0x8a08a8ad8120c820 0x045045456c090641 0xfa18f8ffe7e3f8ee 0xdfd0c7c7ff3f1fc7

def z938 : W := mkw 0x6041237c8124ef6a 0x0302091be409277b 0x400007fc00007fe0 0x7200003fe00003ff

def z939 : W := mkw 0x20200004ffffffee 0x0101000027ffffff 0x200000007fffffff 0xf100000003ffffff

def z940 : W := mkw 0x34601ec05a0036c1 0x21a300f602d001b6 0x7fe01fe07e007ff8 0x7bff00ff03f003ff

def z941 : W := mkw 0x20200004ffb46d02 0x0901000027fda368 0x200000007ffc7f1f 0x6100000003ffe3f8

def z942 : W := mkw 0x34151516d1b4ed22 0x01a0a8a8b68da769 0xfc1f1f1fffffffff 0xffe0f8f8ffffffff

def z943 : W := mkw 0xdfdffffb00420000 0x76feffffd8021000 0xdfffffff81e38006 0x8efffffffc0f1c00

def z944 : W := mkw 0xdfcafee900000000 0x76fe57f748000000 0xdff8ffff80000000 0x0effc7fffc000000

def z945 : W := mkw 0x15b640005a990000 0x98adb20002d4c800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z946 : W := mkw 0x346016407e0036c1 0x09a300b203f001b6 0x7fe01fe07e007ff8 0x7bff00ff03f003ff

def z947 : W := mkw 0x3f689ec07edb36c1 0xa9fb44f603f6d9b6 0xfff8ffe07fffffff 0xffffc7ff03ffffff

def z948 : W := mkw 0x21601ec00a0036c1 0x290b00f6005001b6 0x41e01fe000007fe0 0x720f00ff000003ff

def z949 : W := mkw 0x35601ec05a0036c1 0x29ab00f602d001b6 0x67e01fe01e007ff8 0x7b3f00ff00f003ff

def z950 : W := mkw 0xdfdffffb50900000 0x76feffffda848000 0xdfffffffe0e00002 0x0effffffff070000

def z951 : W := mkw 0x35f757525a9d2743 0xb9afbaba92d4e93a 0x05e70700181c0711 0x202f383800c0e038

def z952 : W := mkw 0xc0413ffb00000000 0x660209ffd8000000 0x47e01fff80000000 0x0a3f00fffc000000

def z953 : W := mkw 0xc0dfe37b00000000 0x5606ff1bd8000000 0x85ffe71f80000000 0x042fff38fc000000

def z954 : W := mkw 0x8a08a8ada562d8a4 0x045045456d2b16c5 0x9a18f8ffe7e3b8ee 0x94d0c7c7ff3f1dc7

def z955 : W := mkw 0xdfdffffb00940102 0x76feffffd804a008 0xdfffffff801c0001 0x0efffffffc00e000

def z956 : W := mkw 0x809fe13f81ffc926 0x9404ff09fc0ffe49 0x801fe01f81ff8007 0x8400ff00fc0ffc00

def z957 : W := mkw 0x60413ffe8124ffeb 0x230209fff40927ff 0x40001fff80007fe0 0x720000fffc0003ff

def z958 : W := mkw 0x15bec0005adb0000 0x98adf60002d6d800 0xa7ffe0001fff801f 0x8d3fff0000fffc00

def z959 : W := mkw 0xffdffffb00002400 0x77feffffd8000120 0xdfffffff80007f00 0x6efffffffc0003f8

def z960 : W := mkw 0xc0e3637f0b0dc368 0x46071b1bf8586e1b 0xe7e7e7ff9f1fc7fd 0xff3f3f3ffcf8fe3f

def z961 : W := mkw 0xcbdfebfb00000000 0x765eff5fd8000000 0xdbfff8ff80000000 0x0edfffc7fc000000

def z962 : W := mkw 0x0061237c0b04c360 0x0003091be058261b 0xe7e7e7fc1f1fc7fd 0xff3f3f3fe0f8fe3f

def z963 : W := mkw 0xcbeaeae92e4b12c1 0xfe5f575749725896 0x03e0e0e0060380e8 0x901f070700301c07

def z964 : W := mkw 0x8b08a8ada562d8a4 0x745845456d2b16c5 0xfa18f8ffe7e3f8ee 0xdfd0c7c7ff3f1fc7

def z965 : W := mkw 0x3f201c807e003480 0x09f900e403f001a4 0x7fe01fe07e007ff8 0x7bff00ff03f003ff

def z966 : W := mkw 0x202000048b2def6a 0x0101000024596f7b 0x200000001f1ffffd 0xf100000000f8ffff

def z967 : W := mkw 0x3fbed4007edb2400 0x99fdf6a003f6d920 0xbfffe7007fff871f 0xadffff3803fffc38

def z968 : W := mkw 0x1fbec8807edb0000 0x98fdf64403f6d800 0xfffff8e07fff801f 0x8fffffc703fffc00

def z969 : W := mkw 0x35151516d1b46d02 0x71a8a8a8b68da368 0xfc1f1f1ff9fc7f17 0x6fe0f8f8ffcfe3f8

def z970 : W := mkw 0xdf9ffdbb00000000 0x76fcffedd8000000 0x9ffff81f80000000 0x0cffffc0fc000000

def z971 : W := mkw 0xffdffffb74003480 0x77feffffdba001a4 0xfffffffffe007ff8 0x7ffffffffff003ff

def z972 : W := mkw 0x20010114d1b46d02 0x01000808a68da368 0xfc1f1f1ff9fc7f17 0x6fe0f8f8ffcfe3f8

def z973 : W := mkw 0xffdffffb500036c1 0x77feffffda8001b6 0xfffffffff8007ff0 0x7fffffffffc003ff

def z974 : W := mkw 0x1fbec0002edb0000 0x98fdf6000176d800 0x9fffe00007ff800f 0x8cffff00003ffc00

def z975 : W := mkw 0xcbeaeae92e4b92ec 0x9e5f575749725c97 0x03e0e0e0060380e8 0x901f070700301c07

def z976 : W := mkw 0x20200004dbb46f42 0x0101000026dda37a 0x200000007ffc7fff 0x7100000003ffe3ff

def z977 : W := mkw 0x3f601ec07e4b36c1 0xa9fb00f603f259b6 0x7fe01fe07e03fff8 0xfbff00ff03f01fff

def z978 : W := mkw 0xd5dff77b00000000 0x76aeffbbd8000000 0xc7ffe7ff80000000 0x0e3fff3ffc000000

def z979 : W := mkw 0xdfdffffb50000000 0x76feffffda800000 0xfffffffff8000010 0x0fffffffffc00000

def z980 : W := mkw 0xc0dffffb00000000 0x7606ffffd8000000 0xc7ffffff80000000 0x0e3ffffffc000000

def z981 : W := mkw 0x8a8ae8a900000000 0x0454574548000000 0xdffff8ff80000000 0x0effffc7fc000000

def z982 : W := mkw 0xbf689ec17e4236c5 0x2dfb44f60bf211b6 0x7fe01fe07e007ff8 0x7bff00ff03f003ff

def z983 : W := mkw 0x1fbec0005a990000 0x10fdf60002d4c800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z984 : W := mkw 0x00bec0000adb0000 0x9005f6000056d800 0x85ffe00019ff8017 0x842fff0000cffc00

def z985 : W := mkw 0x1f600ac07e0012c0 0x08fb005603f00096 0x7fe01fe07e007ff8 0x7bff00ff03f003ff

def z986 : W := mkw 0x1fbec0007edb1080 0x98fdf60003f6d884 0xbfffe0007ffff8ff 0xddffff0003ffffc7

def z987 : W := mkw 0x1f601ec02e0012c0 0x20fb00f601700096 0x7fe01fe07e007ff8 0x7bff00ff03f003ff

def z988 : W := mkw 0x2a600ac07e0036c1 0x0953005603f001b6 0x7fe01fe07e007ff8 0x7bff00ff03f003ff

def z989 : W := mkw 0x40e3637c8b2dcb68 0x02071b1be4596e5b 0xe7e7e7fc7fffffff 0xff3f3f3fe3ffffff

def z990 : W := mkw 0x3fbec0007edb3481 0x99fdf60003f6d9a4 0xbfffe0007fffb81f 0x8dffff0003fffdc0

def z991 : W := mkw 0x20401ec0000036c1 0x210200f6000001b6 0x47e01fe000007fe0 0x7a3f00ff000003ff

def z992 : W := mkw 0x1fbec0007edb0000 0x98fdf60003f6d800 0x9dffe00079ff8017 0x84efff0003cffc00

def z993 : W := mkw 0x3f601ec07e0036c1 0x29fb00f603f001b6 0x5de01fe078007ff0 0x72ef00ff03c003ff

def z994 : W := mkw 0x4083613c812dc928 0x02041b09e4096e49 0x801fe01f81ff8007 0x8400ff00fc0ffc00

def z995 : W := mkw 0xaa28a8a97e0036c1 0x0d5145454bf001b6 0xfa18f8fffe007ff8 0x7fd0c7c7fff003ff

def z996 : W := mkw 0xdfdffffb244290a4 0x76feffffd9221485 0xffffffffe7e380ee 0x9fffffffff3f1c07

def z997 : W := mkw 0x1fbec0007edb12c1 0x98fdf60003f6d896 0xbfffe0007fff80ff 0x9dffff0003fffc07

def z998 : W := mkw 0x00bec0000adb0000 0x9005f6000056d800 0x83ffe00007ff800f 0x841fff00003ffc00

def z999 : W := mkw 0x3f7c9ec07edb36c1 0xb9fbe4f603f6d9b6 0x7ff81fe07fffffff 0xfbffc0ff03ffffff

def z1000 : W := mkw 0x3f401ec074003480 0x21fa00f603a001a4 0x7fe01fe07e007ff8 0x7bff00ff03f003ff

def z1001 : W := mkw 0xd5d7777b00000000 0x76aebbbbd8000000 0x05e7071f80000000 0x002f3838fc000000

def z1002 : W := mkw 0x8beaeae92e4b92e5 0xbc5f575749725c97 0x03e0e0e0060380e8 0x901f070700301c07

def z1003 : W := mkw 0x1fbec0002e4b0000 0x10fdf60001725800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z1004 : W := mkw 0x3415151250902400 0x01a0a8a892848120 0xfc1f1f1ff9fc7f17 0x6fe0f8f8ffcfe3f8

def z1005 : W := mkw 0x1fbec0007edb0000 0x98fdf60003f6d800 0x9bffe00067ff800f 0x84dfff00033ffc00

def z1006 : W := mkw 0x002000048bbdcb6a 0x00010000245dee5b 0x200000001fffc7ff 0xf100000000fffe3f

def z1007 : W := mkw 0xc0c37ffb00000000 0x66061bffd8000000 0x43e0ffff80000000 0x021f07fffc000000

def z1008 : W := mkw 0x006002400a000240 0x0003001200500012 0x7fe01fe07e007ff8 0x7bff00ff03f003ff

def z1009 : W := mkw 0xffdffffb50002401 0x7ffeffffda800120 0xdfffffff80000000 0x0efffffffc000000

def z1010 : W := mkw 0x356016407e0036c1 0x29ab00b203f001b6 0x67e007e07e007ff8 0x7b3f003f03f003ff

def z1011 : W := mkw 0x40e363780a0d8368 0x02071b1bc0506c1b 0xc7e7e7fc1e1f87f9 0xbe3f3f3fe0f0fc3f

def z1012 : W := mkw 0x40e262680a098268 0x0207131340504c13 0xe7e7e7e01f1fc7fd 0xff3f3f3f00f8fe3f

def z1013 : W := mkw 0xdfdffffb000d0108 0x76feffffd8006808 0xdfffffff801c0001 0x0efffffffc00e000

def z1014 : W := mkw 0xbf689ec17e0036c1 0x2dfb44f60bf001b6 0x7ff81fe3fe007ff8 0x7bffc0ff1ff003ff

def z1015 : W := mkw 0xdfcbfff900000000 0x26fe5fffc8000000 0xdfffffff80000000 0x0efffffffc000000

def z1016 : W := mkw 0x1597551200000000 0x10acbaa890000000 0xddff1f1f80000000 0x0eeff8f8fc000000

def z1017 : W := mkw 0x3f9ec004d1b46d02 0x11fcf600268da368 0xbfffe00079fc7f17 0x6dffff0003cfe3f8

def z1018 : W := mkw 0x8a48aae900000000 0x0452455748000000 0xdff8ffff80000000 0x0effc7fffc000000

def z1019 : W := mkw 0xdfdffffb00008268 0x76feffffd8000413 0xdfffffff800000e0 0x1efffffffc000007

def z1020 : W := mkw 0x1f411fd200000000 0x20fa08fe90000000 0x5fe01fff80000000 0x0aff00fffc000000

def z1021 : W := mkw 0xdfdeeae900000000 0x76fef75748000000 0xdffff8ff80000000 0x0effffc7fc000000

def z1022 : W := mkw 0x55d7575200000000 0x72aebaba90000000 0x45e71f1f80000000 0x022f38f8fc000000

def z1023 : W := mkw 0xdfc37ffb00000000 0x66fe1bffd8000000 0xdfe7ffff80000000 0x0eff3ffffc000000

def z1024 : W := mkw 0xc083613d812dc92c 0x06041b09ec096e49 0x8007e01f811f8005 0x84003f00fc08fc00

def z1025 : W := mkw 0x8b08a8ada562d8a4 0x9c5845456d2b16c5 0xfa18f8ffe7e3f8ee 0xdfd0c7c7ff3f1fc7

def z1026 : W := mkw 0xe0413ffd8124ffed 0x270209ffec0927ff 0x40001fff80007fe0 0x720000fffc0003ff

def z1027 : W := mkw 0x3f401ec0500036c1 0x21fa00f6028001b6 0x7fe01fe078007ff0 0x7bff00ff03c003ff

def z1028 : W := mkw 0xcbcbebf900000000 0x765e5f5fc8000000 0xdfffffff80000000 0x0efffffffc000000

def z1029 : W := mkw 0xc1c37ffb00000000 0x760e1bffd8000000 0x41e01fff80000000 0x020f00fffc000000

def z1030 : W := mkw 0x00a240000adb0000 0x800512000056d800 0xa7e7e0001fff801f 0x8d3f3f0000fffc00

def z1031 : W := mkw 0x2a601ec02e0036c1 0x215300f6017001b6 0x7fe01fe07e007ff8 0x7bff00ff03f003ff

def z1032 : W := mkw 0xdfdffffb74d20000 0x76feffffdba69000 0xffffffffffff801f 0x8ffffffffffffc00

def z1033 : W := mkw 0xffdffffb740036c1 0x7ffeffffdba001b6 0xdfffffffe0007fe0 0x7effffffff0003ff

def z1034 : W := mkw 0x1415151681244900 0x00a0a8a8b4092248 0xfc1f1f1ff9fc7f17 0x6fe0f8f8ffcfe3f8

def z1035 : W := mkw 0xdfdffffb00000000 0x76feffffd8000000 0x5dff1fff80000000 0x02eff8fffc000000

def z1036 : W := mkw 0x00200004af6bdaec 0x00010000257b5ed7 0x2000000067e3f8ee 0xd1000000033f1fc7

def z1037 : W := mkw 0x3f1c9c82f4f23c83 0xb9f8e4e417a791e4 0x18181803e0e03802 0x00c0c0c01f0701c0

def z1038 : W := mkw 0xc0e3637d8b2dcb6c 0x06071b1bec596e5b 0xe7e7e7ff9f1fc7fd 0xff3f3f3ffcf8fe3f

def z1039 : W := mkw 0x3f7c9ec07ed236c1 0x29fbe4f603f691b6 0xffffffe07fffffff 0xffffffff03ffffff

def z1040 : W := mkw 0x9fbec0037edb0000 0xdcfdf6001bf6d800 0xbfffe003ffff801f 0x8dffff001ffffc00

def z1041 : W := mkw 0xdfdffffb74000000 0x7efeffffdba00000 0xdfffffffe0000000 0x0effffffff000000

def z1042 : W := mkw 0xdfdffffb00000000 0x76feffffd8000000 0x47e7ffff80000000 0x023f3ffffc000000

def z1043 : W := mkw 0xdfdffffb00d20000 0xf6feffffd8069000 0xdfffffff80e00002 0x0efffffffc070000

def z1044 : W := mkw 0x40e3637c0b0dc368 0x02071b1be0586e1b 0xffe7fffc7f1ffffd 0xffff3fffe3f8ffff

def z1045 : W := mkw 0xffdffffb74003481 0x7ffeffffdba001a4 0xfffffffff8007f10 0x6fffffffffc003f8

def z1046 : W := mkw 0x3f689ec07e4236c1 0x29fb44f603f211b6 0x7ff81fe07ee07ffa 0x7bffc0ff03f703ff

def z1047 : W := mkw 0x14bec0005adb0000 0x90a5f60002d6d800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z1048 : W := mkw 0x9f9ee02900000000 0x14fcf70148000000 0x9fffe01f80000000 0x0cffff00fc000000

def z1049 : W := mkw 0x20200004ff6fffed 0x0901000027fb7fff 0x200000007fffffff 0xf100000003ffffff

def z1050 : W := mkw 0x40e363780a0d8368 0x02071b1bc0506c1b 0xa7e7e7e01f1f87fd 0xbd3f3f3f00f8fc3f

def z1051 : W := mkw 0xcb9fe13b00000000 0x565cff09d8000000 0x83ffe01f80000000 0x041fff00fc000000

def z1052 : W := mkw 0xdf5dbffb00000000 0x76faedffd8000000 0x5ff81fff80000000 0x0affc0fffc000000

def z1053 : W := mkw 0xd59fe13b00000000 0x56acff09d8000000 0x85ffe01f80000000 0x042fff00fc000000

def z1054 : W := mkw 0x1fbed4027edb0000 0xf8fdf6a013f6d800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z1055 : W := mkw 0x00200004af62dae5 0x08010000257b16d7 0x2000000067e3f8ee 0xd1000000033f1fc7

def z1056 : W := mkw 0x9f9fdd9300000000 0x74fcfeec98000000 0xdfffff1f80000000 0x0efffff8fc000000

def z1057 : W := mkw 0x00e343540b0d4340 0x00071a1aa0586a1a 0xe7e7e7fc1f1fc7fd 0xff3f3f3fe0f8fe3f

def z1058 : W := mkw 0xdfdffffb24420000 0x76feffffd9221000 0xdfffffff86038008 0x8efffffffc301c00

def z1059 : W := mkw 0xc09fe13b00000000 0x5604ff09d8000000 0x87ffe01f80000000 0x0c3fff00fc000000

def z1060 : W := mkw 0x1fbec0005adb0000 0x98fdf60002d6d800 0x9fffe00019ff8017 0x8cffff0000cffc00

def z1061 : W := mkw 0x3fbedc807edb36c1 0xb9fdf6e403f6d9b6 0xbffff8007fffffff 0xfdffffc003ffffff

def z1062 : W := mkw 0xdfdffffb00000000 0x76feffffd8000000 0x87ffe7ff80000000 0x043fff3ffc000000

def z1063 : W := mkw 0xffdffffb50002400 0x77feffffda800120 0xdfffffffe0003800 0x0effffffff0001c0

def z1064 : W := mkw 0xcb413ffb00000000 0x665a09ffd8000000 0x43e01fff80000000 0x021f00fffc000000

def z1065 : W := mkw 0xbf1c9c83f4f23c86 0x75f8e4e41fa791e4 0x18181803e0e03802 0x00c0c0c01f0701c0

def z1066 : W := mkw 0xd5413ffb00000000 0x66aa09ffd8000000 0x45e01fff80000000 0x022f00fffc000000

def z1067 : W := mkw 0x4083613e812dc92a 0x02041b09f4096e49 0x8007e01f811f8005 0x84003f00fc08fc00

def z1068 : W := mkw 0x3f601ec07e4236c1 0x29fb00f603f211b6 0x7fe01fe07fe3fffe 0xfbff00ff03ff1fff

def z1069 : W := mkw 0x8b8ae8a900000000 0x145c574548000000 0xdbf8f8ff80000000 0x0edfc7c7fc000000

def z1070 : W := mkw 0x20200004fff6ffe7 0x0901000027ffb7ff 0x200000007fffffff 0xf100000003ffffff

def z1071 : W := mkw 0x20601ec00a0036c1 0x210300f6005001b6 0x43e01fe006007fe8 0x721f00ff003003ff

def z1072 : W := mkw 0xe0413fff8124ef6a 0x670209fffc09277b 0x40001fff80007fe0 0x720000fffc0003ff

def z1073 : W := mkw 0x0bbec0002edb0000 0x985df6000176d800 0xbbffe00067ff800f 0x8ddfff00033ffc00

def z1074 : W := mkw 0x9f5dbffb00000000 0x24faedffd8000000 0xdfffffff80000000 0x0efffffffc000000

def z1075 : W := mkw 0x1f9ec00024db0000 0x90fcf6000126d800 0xbfffe00067ff800f 0x8dffff00033ffc00

def z1076 : W := mkw 0x3f601ec02e0036c1 0x29fb00f6017001b6 0x5fe01fe006007fe8 0x7aff00ff003003ff

def z1077 : W := mkw 0x40e3637c8b2dcb68 0x02071b1be4596e5b 0xe7e7ffff9f1ffffd 0xff3f3ffffcf8ffff

def z1078 : W := mkw 0xdfdfebf900000000 0x16feff5fc8000000 0xdfffffff80000000 0x0efffffffc000000

def z1079 : W := mkw 0x1fb640007e990000 0x08fdb20003f4c800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z1080 : W := mkw 0xdfdffffb00900000 0x76feffffd8048000 0xdfffffff81fc0007 0x0efffffffc0fe000

def z1081 : W := mkw 0x75f757525a9d274a 0x73afbaba92d4e93a 0x05e70700181c0711 0x202f383800c0e038

def z1082 : W := mkw 0xffdffffb50902402 0x77feffffda848120 0xdfffffff80000000 0x0efffffffc000000

def z1083 : W := mkw 0x2b401ec0000036c1 0x215a00f6000001b6 0x43e01fe000007fe0 0x721f00ff000003ff

def z1084 : W := mkw 0x20200004fffffda6 0x8901000027ffffed 0x200000007fffffff 0xf100000003ffffff

def z1085 : W := mkw 0xdfdffffb74d20000 0xfefeffffdba69000 0xfffffffff9fc0017 0x0fffffffffcfe000

def z1086 : W := mkw 0x9fdefee900000000 0x34fef7f748000000 0xdfffffff80000000 0x0efffffffc000000

def z1087 : W := mkw 0xbf601ec37e0036c1 0x6dfb00f61bf001b6 0x7fe01fe3fe007ff8 0x7bff00ff1ff003ff

def z1088 : W := mkw 0x800028ad8120d8a4 0x040001456c0906c5 0xfa18f8ffe7e3f8ee 0xdfd0c7c7ff3f1fc7

def z1089 : W := mkw 0x3fbed4027edb2402 0x99fdf6a013f6d920 0xbfffe0007fff801f 0x8dffff0003fffc00

def z1090 : W := mkw 0x5fdfd75200000000 0x72fefeba90000000 0xdfffff1f80000000 0x0efffff8fc000000

def z1091 : W := mkw 0xc0bfe13b7edb0000 0xde05ff09dbf6d800 0xa01fe01fffff801f 0x8500ff00fffffc00

def z1092 : W := mkw 0x1fbec0007edb0000 0x98fdf60003f6d800 0x87ffe0001fff801f 0x843fff0000fffc00

def z1093 : W := mkw 0xc09fe13f81f6c926 0x5604ff09fc0fb649 0x801fe01f81ff8007 0x8400ff00fc0ffc00

def z1094 : W := mkw 0xcbdffffb00000000 0x765effffd8000000 0xc3ffffff80000000 0x061ffffffc000000

def z1095 : W := mkw 0x40e363780a0d8368 0x02071b1bc0506c1b 0x67e7e7e01e1fc7f9 0xfb3f3f3f00f0fe3f

def z1096 : W := mkw 0x0a088884a5625880 0x00504444252b12c4 0xfa18f8ffe7e3f8ee 0xdfd0c7c7ff3f1fc7

def z1097 : W := mkw 0xd5dffffb00000000 0x76aeffffd8000000 0xc5ffffff80000000 0x062ffffffc000000

def z1098 : W := mkw 0x00600ac00a0012c0 0x0003005600500096 0x67e01fe01e007ff8 0x7b3f00ff00f003ff

def z1099 : W := mkw 0x20601ec00a0036c1 0x210300f6005001b6 0x45e01fe018007ff0 0x722f00ff00c003ff

def z1100 : W := mkw 0xc09fe13f81ffc92e 0x0604ff09fc0ffe49 0x801fe01f81ff8007 0x8400ff00fc0ffc00

def z1101 : W := mkw 0xc0cbe37900000000 0x06065f1bc8000000 0xc7ffe7ff80000000 0x0e3fff3ffc000000

def z1102 : W := mkw 0xdfdffffb00000000 0x76feffffd8000000 0x5bf8ffff80000000 0x02dfc7fffc000000

def z1103 : W := mkw 0x35601ec05a0036c1 0x29ab00f602d001b6 0x7de01fe078007ff0 0x7bef00ff03c003ff

def z1104 : W := mkw 0xffdffffb50942502 0x77feffffda84a128 0xfffffffff9fc0717 0x2fffffffffcfe038

def z1105 : W := mkw 0x0baac0007edb0000 0x985d560003f6d800 0xa7e7e0007fff801f 0x8d3f3f0003fffc00

def z1106 : W := mkw 0x3fbed4007edb36c1 0x99fdf6a003f6d9b6 0xffffff007fffffff 0xfffffff803ffffff

def z1107 : W := mkw 0x206016400a002640 0x010300b200500132 0x67e01fe01e007ff8 0x7b3f00ff00f003ff

def z1108 : W := mkw 0xdfdffffb00000000 0x76feffffd8000000 0xffffffff991c0015 0x0ffffffffcc8e000

def z1109 : W := mkw 0x3f689ec07e4236c1 0x29fb44f603f211b6 0x7fe0ffe07e03fff8 0xfbff07ff03f01fff

def z1110 : W := mkw 0x40e3637c0b0dc368 0x02071b1be0586e1b 0x47e7e7fc1e1fc7f9 0xf23f3f3fe0f0fe3f

def z1111 : W := mkw 0x9f08a8a900000000 0x04f8454548000000 0xdff8f8ff80000000 0x0effc7c7fc000000

def z1112 : W := mkw 0x9fbec8817edb1084 0x9cfdf6440bf6d884 0xbfffe0007fff801f 0x8dffff0003fffc00

def z1113 : W := mkw 0x0b9ec00000db0000 0x905cf6000006d800 0x83ffe00001ff8007 0x841fff00000ffc00

def z1114 : W := mkw 0xc0413fff8124dbec 0x660209fffc0926df 0x40001fff80007fe0 0x720000fffc0003ff

def z1115 : W := mkw 0x3f601ec07ed236c1 0xa9fb00f603f691b6 0x7fe01fe07ee07ffa 0x7bff00ff03f703ff

def z1116 : W := mkw 0xdfdffffb24420000 0xfefeffffd9221000 0xdfffffff80000000 0x0efffffffc000000

def z1117 : W := mkw 0x1fbec0007edb0000 0x98fdf60003f6d800 0x27e7e0007fff801f 0x813f3f0003fffc00

def z1118 : W := mkw 0x006002402e0012c0 0x0003001201700096 0x67e007e07e007ff8 0x7b3f003f03f003ff

def z1119 : W := mkw 0x3fbec0007edb2400 0x99fdf60003f6d920 0xbfffe0007fffff1f 0xedffff0003fffff8

def z1120 : W := mkw 0xdfdffffb24001080 0x76feffffd9200084 0xdfffffff860000e8 0x1efffffffc300007

def z1121 : W := mkw 0x3f7c9ec07ed236c1 0xb9fbe4f603f691b6 0xfff8ffe07fe3fffe 0xffffc7ff03ff1fff

def z1122 : W := mkw 0xdfdffffb000012c1 0x76feffffd8000096 0xdfffffff800000e0 0x1efffffffc000007

def z1123 : W := mkw 0x00a240005a990000 0x0005120002d4c800 0xa7e7e0007fff801f 0x8d3f3f0003fffc00

def z1124 : W := mkw 0x35151516d1b46d02 0x99a8a8a8b68da368 0xfc1f1f1ff9fc7f17 0x6fe0f8f8ffcfe3f8

def z1125 : W := mkw 0xffdffffb50002400 0x77feffffda800120 0xdfffffff98000710 0x2efffffffcc00038

def z1126 : W := mkw 0xdfdffffb00098028 0x76feffffd8004c01 0xdfffffff80038000 0x8efffffffc001c00

def z1127 : W := mkw 0x3fbedc807edb3480 0x99fdf6e403f6d9a4 0xffffffe07fffffff 0xffffffff03ffffff

def z1128 : W := mkw 0x1455175200000000 0x00a2a8ba90000000 0xdfff1fff80000000 0x0efff8fffc000000

def z1129 : W := mkw 0x35401ec0000036c1 0x21aa00f6000001b6 0x45e01fe000007fe0 0x722f00ff000003ff

def z1130 : W := mkw 0xdfd77ffb00000000 0x76febbffd8000000 0x5fe71fff80000000 0x0aff38fffc000000

def z1131 : W := mkw 0xdfdffffb50db0000 0xf6feffffda86d800 0xfffffffff9ff8017 0x8fffffffffcffc00

def z1132 : W := mkw 0x3f741ec27e0036c1 0x79fba0f613f001b6 0x7fe01fe07e007ff8 0x7bff00ff03f003ff

def z1133 : W := mkw 0x20200004ffff7fc3 0x8901000027fffbfe 0x200000007fffffff 0xf100000003ffffff

def z1134 : W := mkw 0xffdffffb00042502 0x77feffffd8002128 0xdfffffff80000700 0x2efffffffc000038

def z1135 : W := mkw 0x14b640007edb0000 0x88a5b20003f6d800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z1136 : W := mkw 0xdfdffffb00000000 0x76feffffd8000000 0xffffffff860040e8 0x5ffffffffc300207

def z1137 : W := mkw 0x3f601ec07e0936c1 0x29fb00f603f049b6 0x7fe01fe07f1ffffd 0xfbff00ff03f8ffff

def z1138 : W := mkw 0x3fbec0007edb2641 0x99fdf60003f6d932 0xbfffe0007fff871f 0xadffff0003fffc38

def z1139 : W := mkw 0x00a240002e4b0000 0x0005120001725800 0xa7e7e0007fff801f 0x8d3f3f0003fffc00

def z1140 : W := mkw 0xdfdffffb50900000 0xfefeffffda848000 0xdfffffff80000000 0x0efffffffc000000

def z1141 : W := mkw 0x55d7777a00000000 0x72aebbbbd0000000 0xdfffffff80000000 0x0efffffffc000000

def z1142 : W := mkw 0x3fbed4007edb2401 0xb9fdf6a003f6d920 0xbfffe0007fff801f 0x8dffff0003fffc00

def z1143 : W := mkw 0xdfdffffb244290a4 0x76feffffd9221485 0xffffffffe603f8e8 0xdfffffffff301fc7

def z1144 : W := mkw 0x3f601ec05a0036c1 0x29fb00f602d001b6 0x5fe01fe018007ff0 0x7aff00ff00c003ff

def z1145 : W := mkw 0x8a28a8a97edb0000 0x8c5145454bf6d800 0xfa18f8ffffff801f 0x8fd0c7c7fffffc00

def z1146 : W := mkw 0x20200004ff207ec1 0x0901000027f903f6 0x200000007fe07ffe 0x7100000003ff03ff

def z1147 : W := mkw 0x1fbec0007edb0000 0x98fdf60003f6d800 0xffffe0e07fffc0ff 0xdfffff0703fffe07

def z1148 : W := mkw 0x34151516d1b46d02 0x01a0a8a8b68da368 0xfe1f1ffffffc7fff 0x7ff0f8ffffffe3ff

def z1149 : W := mkw 0x0aaac0007edb0000 0x8855560003f6d800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z1150 : W := mkw 0x8a08a8ada562d8a4 0x045045456d2b16c5 0xfe1ff8fffffff8ff 0xdff0ffc7ffffffc7

def z1151 : W := mkw 0x3f741ec07e9036c1 0x29fba0f603f481b6 0x7ff81fe07ee07ffa 0x7bffc0ff03f703ff

def z1152 : W := mkw 0x2b601ec02e0036c1 0x295b00f6017001b6 0x67e01fe01e007ff8 0x7b3f00ff00f003ff

def z1153 : W := mkw 0x1fbec0007edb0000 0x98fdf60003f6d800 0xffffe7007fffc71f 0xefffff3803fffe38

def z1154 : W := mkw 0xdfdffffb24421084 0x76feffffd9221084 0xdfffffff80000000 0x0efffffffc000000

def z1155 : W := mkw 0x1f9fc11200000000 0x10fcfe0890000000 0x9fffe01f80000000 0x0cffff00fc000000

def z1156 : W := mkw 0x3fbedc807edb3481 0xb9fdf6e403f6d9a4 0xffffff007fffff1f 0xeffffff803fffff8

def z1157 : W := mkw 0x00200004ff62d8a4 0x0801000027fb16c5 0x200000007fe3f8fe 0xd100000003ff1fc7

def z1158 : W := mkw 0x1fbec8807edb1080 0x98fdf64403f6d884 0xbfffe0e07fff80ff 0x9dffff0703fffc07

def z1159 : W := mkw 0x1f9ec00050db0000 0x90fcf6000286d800 0xbfffe00079ff8017 0x8dffff0003cffc00

def z1160 : W := mkw 0xc1dfe37b00000000 0x760eff1bd8000000 0x81ffe01f80000000 0x040fff00fc000000

def z1161 : W := mkw 0xdfdffffb00001080 0x76feffffd8000084 0xdfffffff800078e0 0x5efffffffc0003c7

def z1162 : W := mkw 0x0bbec0002edb0000 0x985df6000176d800 0xa7ffe0001fff801f 0x8d3fff0000fffc00

def z1163 : W := mkw 0x206002405a002640 0x0103001202d00132 0x67e007e07e007ff8 0x7b3f003f03f003ff

def z1164 : W := mkw 0x0a08a02ca562c820 0x00504501652b1641 0xfa18f8ffe7e3f8ee 0xdfd0c7c7ff3f1fc7

def z1165 : W := mkw 0xdfdffffb004b0000 0xf6feffffd8025800 0xdfffffff80038000 0x8efffffffc001c00

def z1166 : W := mkw 0x20200004ff247fc3 0x0901000027f923fe 0x200000007e007ff8 0x7100000003f003ff

def z1167 : W := mkw 0x3f7c9ec07ed236c1 0xb9fbe4f603f691b6 0xffff1fe07ffc7fff 0x7ffff8ff03ffe3ff

def z1168 : W := mkw 0x1ebec0007edb0000 0x00f5f60003f6d800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z1169 : W := mkw 0x34151512d0b42d02 0x01a0a8a89685a168 0xdc1f1f1ff8fc3f13 0x2ee0f8f8ffc7e1f8

def z1170 : W := mkw 0x002000048b2ddbec 0x0001000024596edf 0x200000001f1ffffd 0xf100000000f8ffff

def z1171 : W := mkw 0x75d75756d1b46d02 0x73aebabab68da368 0x25e7070079fc7f17 0x612f383803cfe3f8

def z1172 : W := mkw 0x20601ec07e0036c1 0x290300f603f001b6 0x67e01fe07e007ff8 0x7b3f00ff03f003ff

def z1173 : W := mkw 0x206002400a0036c1 0x01030012005001b6 0x67e007e01e007ff8 0x7b3f003f00f003ff

def z1174 : W := mkw 0xdfdffffb00000000 0x76feffffd8000000 0x9bfff8ff80000000 0x04dfffc7fc000000

def z1175 : W := mkw 0x0000202ca562d8a4 0x00000101652b16c5 0xfa18f8ffe7e3f8ee 0xdfd0c7c7ff3f1fc7

def z1176 : W := mkw 0x3fbec8807edb36c1 0x99fdf64403f6d9b6 0xfffff8e07fffffff 0xffffffc703ffffff

def z1177 : W := mkw 0xdfdffffb00990000 0xf6feffffd804c800 0xdfffffff801c0001 0x0efffffffc00e000

def z1178 : W := mkw 0x54d7575200000000 0x02a6baba90000000 0xddff1f1f80000000 0x0eeff8f8fc000000

def z1179 : W := mkw 0xcbcaeae900000000 0x765e575748000000 0x43e0f8ff80000000 0x021f07c7fc000000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(1,[z0,z1,z2,z3,z4,z7]),(0,[z8,z0,z1,z2,z3,z4,z9]),(0,[z0,z1,z10,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z11,z6]),(1,[z0,z1,z3,z4,z12,z6])],[(0,[z0,z1,z2,z3,z4,z13,z6]),(0,[z14,z0,z1,z2,z3,z4,z15]),(0,[z16,z0,z1,z2,z17,z4,z6]),(0,[z0,z1,z2,z3,z4,z18,z6]),(0,[z0,z1,z2,z19,z3,z4,z6])],[(1,[z0,z1,z2,z3,z4,z20]),(0,[z0,z1,z2,z3,z4,z6,z21])],[(0,[z0,z1,z2,z3,z4,z9,z22]),(0,[z0,z1,z2,z3,z23,z4,z6]),(0,[z0,z1,z2,z3,z4,z24,z6]),(0,[z16,z8,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z25,z6]),(0,[z0,z1,z26,z2,z3,z4,z6]),(0,[z27,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z28,z4,z6]),(0,[z0,z1,z2,z3,z4,z29,z6])],[(0,[z30,z0,z31,z1,z3,z4,z6])],[(0,[z32,z1,z2,z33,z3,z4,z6]),(0,[z0,z34,z1,z2,z3,z4,z6]),(0,[z35,z0,z1,z2,z3,z4,z6]),(0,[z36,z37,z0,z1,z2,z3,z4]),(0,[z38,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z39]),(0,[z0,z1,z2,z3,z4,z40,z6])],[(0,[z41,z1,z2,z33,z3,z4,z6]),(0,[z0,z31,z1,z42,z3,z4,z6]),(0,[z0,z43,z1,z2,z3,z4,z6]),(1,[z0,z1,z44,z3,z4,z6]),(0,[z45,z0,z1,z2,z3,z46,z6])],[(0,[z0,z1,z2,z3,z4,z47,z6]),(0,[z0,z1,z2,z48,z3,z4,z6]),(0,[z36,z16,z0,z1,z2,z3,z4])]],
   [[(0,[z0,z1,z2,z3,z4,z6,z49]),(0,[z30,z1,z2,z50,z3,z4,z6]),(0,[z51,z0,z52,z1,z3,z4,z6]),(0,[z0,z1,z2,z53,z3,z4,z6])],[(0,[z54,z0,z1,z2,z3,z4,z6]),(0,[z51,z0,z1,z2,z3,z4,z55]),(0,[z0,z1,z2,z56,z3,z4,z6]),(0,[z57,z58,z0,z1,z3,z4,z6]),(0,[z36,z0,z59,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z60,z6])],[(0,[z0,z1,z2,z3,z61,z4,z6]),(0,[z0,z1,z2,z3,z62,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z63]),(0,[z0,z64,z1,z2,z3,z4,z6])],[(1,[z0,z1,z2,z3,z4,z65]),(0,[z37,z1,z2,z50,z3,z4,z6]),(0,[z0,z1,z2,z66,z3,z4,z6]),(0,[z67,z0,z1,z2,z68,z4,z6])],[(0,[z0,z1,z2,z69,z3,z4,z6]),(0,[z0,z70,z1,z2,z3,z4,z6]),(0,[z0,z1,z71,z2,z3,z4,z6])],[(0,[z37,z0,z1,z72,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z73]),(1,[z0,z74,z1,z2,z3,z4])],[(0,[z51,z0,z1,z2,z50,z4,z6])],[(0,[z0,z1,z2,z75,z3,z4,z6]),(0,[z1,z2,z75,z50,z3,z4,z6]),(0,[z45,z0,z1,z2,z3,z4,z6])]],
   [[(0,[z76,z0,z1,z2,z3,z4,z6]),(0,[z77,z0,z1,z2,z3,z4,z6]),(0,[z58,z0,z78,z1,z3,z4,z6]),(0,[z0,z1,z2,z79,z3,z4,z6]),(0,[z0,z1,z2,z80,z3,z4,z6]),(0,[z0,z81,z1,z2,z3,z4,z6])],[(0,[z1,z2,z50,z3,z82,z4,z6]),(0,[z0,z1,z2,z3,z83,z4,z6]),(0,[z0,z1,z2,z3,z68,z4,z6]),(0,[z0,z84,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z85,z3,z86,z6])],[(0,[z87,z0,z1,z2,z3,z4,z6]),(0,[z0,z78,z1,z2,z3,z4,z88]),(0,[z0,z1,z2,z3,z4,z6,z89])],[(0,[z90,z0,z1,z2,z50,z4,z6]),(0,[z0,z1,z2,z3,z4,z91,z6])],[(0,[z0,z1,z75,z42,z3,z4,z6]),(0,[z92,z0,z1,z93,z3,z4,z6])],[(0,[z94,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z95,z2,z3,z4,z6]),(0,[z0,z96,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z97,z4,z6])],[(0,[z14,z0,z1,z2,z3,z4,z22]),(0,[z98,z0,z1,z2,z3,z4,z6]),(1,[z99,z1,z2,z3,z4,z6]),(0,[z100,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z101,z4,z86,z6]),(0,[z102,z0,z1,z2,z3,z4,z6]),(1,[z1,z2,z3,z4,z103,z6])]],
   [[(1,[z90,z1,z2,z104,z4,z6]),(0,[z0,z1,z72,z2,z3,z4,z6]),(0,[z105,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z106,z4,z6])],[(1,[z0,z1,z2,z3,z4,z107]),(0,[z0,z1,z2,z108,z3,z4,z6]),(0,[z0,z1,z2,z3,z109,z4,z6]),(0,[z0,z1,z2,z42,z3,z4,z6]),(0,[z0,z59,z1,z2,z3,z4,z6])],[(0,[z110,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z111,z6]),(0,[z0,z1,z2,z3,z4,z112,z6])],[(0,[z0,z1,z113,z3,z114,z4,z6]),(0,[z0,z115,z1,z2,z3,z4,z6]),(0,[z116,z0,z1,z2,z3,z4,z6]),(0,[z117,z0,z1,z2,z3,z86,z6]),(0,[z118,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z119,z4,z6]),(0,[z0,z1,z2,z3,z120,z4,z6]),(0,[z0,z1,z2,z3,z121,z4,z6]),(0,[z0,z122,z59,z1,z2,z3,z4])],[(0,[z0,z123,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z124]),(0,[z0,z1,z2,z3,z125,z126,z4])],[(0,[z0,z1,z2,z3,z4,z127,z6]),(0,[z128,z1,z2,z75,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z129]),(0,[z0,z1,z130,z2,z3,z4,z6])],[(0,[z131,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z132,z3,z4,z6]),(0,[z0,z1,z2,z133,z3,z4,z6]),(0,[z58,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z134]),(0,[z0,z1,z2,z3,z4,z103,z6]),(0,[z0,z135,z1,z2,z3,z4,z6])]],
   [[(0,[z136,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z137,z3,z4,z6]),(0,[z0,z1,z2,z3,z138,z4,z6]),(0,[z0,z2,z3,z4,z139,z86,z6])],[(0,[z32,z0,z41,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z140,z4,z6]),(0,[z0,z1,z141,z2,z3,z4,z6]),(0,[z142,z0,z1,z2,z3,z4,z6])],[(0,[z143,z0,z1,z2,z3,z4,z6])],[(0,[z32,z0,z1,z2,z3,z4,z65]),(0,[z144,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z145]),(0,[z146,z0,z1,z2,z3,z4,z6]),(0,[z0,z147,z2,z101,z3,z4,z6])],[(1,[z0,z1,z148,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z149,z6]),(0,[z150,z0,z1,z2,z3,z4,z6]),(1,[z0,z122,z2,z3,z4,z151]),(0,[z0,z152,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z153,z4,z6]),(0,[z0,z154,z1,z2,z3,z4,z6])],[(0,[z155,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z156,z4,z6]),(0,[z0,z1,z2,z3,z4,z157,z6])],[(0,[z0,z1,z158,z2,z3,z4,z6]),(1,[z159,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z85,z114,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z160]),(0,[z0,z1,z2,z3,z4,z86,z6]),(0,[z0,z1,z2,z3,z4,z161,z6])]],
   [[(0,[z14,z0,z31,z1,z3,z4,z6]),(0,[z92,z1,z2,z50,z3,z4,z6]),(1,[z1,z2,z162,z3,z4,z6]),(0,[z163,z0,z1,z2,z3,z4,z6]),(1,[z36,z0,z1,z2,z3,z125])],[(0,[z159,z0,z1,z2,z3,z4,z164]),(0,[z0,z1,z2,z3,z4,z151,z22]),(0,[z165,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z166,z3,z4,z6]),(0,[z167,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z125,z4,z168])],[(0,[z0,z1,z2,z3,z169,z4,z6]),(0,[z0,z170,z1,z2,z3,z4,z7])],[(0,[z0,z31,z1,z3,z4,z15,z6]),(0,[z0,z1,z2,z171,z3,z4,z6]),(0,[z0,z1,z2,z3,z172,z4,z6]),(0,[z67,z0,z170,z2,z3,z4,z6]),(0,[z0,z170,z2,z3,z173,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z174])],[(0,[z0,z1,z2,z85,z175,z4,z6])],[],[(0,[z176,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z177,z3,z4,z6]),(0,[z0,z1,z2,z3,z178,z4,z6]),(0,[z0,z179,z1,z2,z3,z4,z6]),(0,[z180,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z181,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z182,z4,z6])],[(1,[z0,z1,z2,z3,z172,z6]),(1,[z0,z170,z2,z3,z173,z6]),(0,[z0,z2,z3,z4,z151,z6,z160]),(0,[z0,z1,z2,z183,z3,z4,z6]),(0,[z184,z0,z1,z2,z3,z4,z6])]],
   [[(0,[z0,z147,z1,z2,z114,z4,z6]),(0,[z58,z0,z59,z1,z3,z4,z6]),(0,[z0,z1,z2,z162,z3,z4,z6])],[(0,[z185,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z186,z6]),(0,[z0,z1,z2,z187,z3,z4,z6]),(0,[z0,z1,z188,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z189,z4,z6]),(0,[z0,z1,z2,z85,z3,z4,z6])],[(0,[z190,z0,z1,z2,z3,z4,z6]),(0,[z191,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z192,z6]),(0,[z0,z1,z2,z3,z125,z4,z193]),(0,[z0,z1,z2,z3,z4,z6,z194])],[(0,[z128,z41,z1,z2,z3,z4,z6]),(0,[z51,z0,z1,z2,z3,z4,z195]),(0,[z0,z1,z2,z3,z4,z6,z196]),(0,[z36,z0,z1,z2,z17,z3,z4]),(0,[z0,z1,z3,z4,z40,z197,z6])],[(0,[z0,z1,z2,z3,z198,z4,z6]),(0,[z199,z0,z1,z2,z33,z3,z4]),(0,[z200,z1,z2,z75,z3,z4,z6]),(0,[z0,z1,z2,z3,z201,z4,z6]),(0,[z0,z202,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z17,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z203,z6]),(0,[z58,z0,z1,z3,z4,z6,z168]),(0,[z204,z0,z1,z2,z3,z4,z6])],[(0,[z0,z78,z2,z79,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z205])],[(0,[z0,z206,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z207,z6]),(0,[z208,z0,z1,z2,z3,z4,z6]),(0,[z209,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z210,z6]),(0,[z0,z211,z1,z2,z3,z4,z6])]],
   [[(0,[z212,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z213,z6]),(0,[z0,z1,z2,z214,z3,z4,z6])],[(0,[z215,z0,z1,z2,z3,z4,z6]),(0,[z216,z0,z1,z2,z3,z4,z6]),(0,[z0,z78,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z217,z4,z6]),(0,[z0,z1,z2,z3,z218,z4,z6]),(0,[z219,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z220,z4,z6]),(1,[z0,z1,z2,z3,z126,z9]),(0,[z36,z0,z1,z2,z3,z4,z9])],[(0,[z0,z1,z2,z221,z3,z4,z6]),(0,[z0,z1,z2,z3,z82,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z222]),(0,[z0,z1,z2,z3,z4,z6,z223])],[(0,[z0,z1,z2,z3,z4,z6,z224]),(0,[z225,z0,z1,z2,z3,z4,z6]),(0,[z117,z0,z1,z2,z3,z4,z6])],[(0,[z226,z0,z1,z2,z3,z4,z6]),(0,[z30,z0,z1,z2,z3,z4,z227]),(0,[z0,z228,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z229,z3,z4,z6]),(0,[z230,z0,z1,z2,z3,z4,z6]),(0,[z0,z231,z1,z2,z3,z4,z6])],[(0,[z1,z2,z33,z75,z3,z4,z6]),(0,[z0,z1,z2,z3,z232,z4,z6]),(1,[z0,z78,z79,z3,z4,z6]),(0,[z233,z0,z1,z2,z3,z4,z6]),(0,[z234,z0,z1,z2,z114,z4,z6])],[(0,[z32,z1,z2,z50,z3,z4,z6]),(0,[z8,z0,z1,z2,z3,z4,z160])],[(0,[z0,z1,z235,z2,z75,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z195]),(0,[z236,z0,z1,z2,z3,z4,z6]),(0,[z237,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z112]),(0,[z0,z1,z2,z238,z3,z4,z6]),(0,[z239,z59,z1,z2,z3,z4,z6]),(0,[z240,z0,z1,z2,z3,z4,z6]),(0,[z0,z241,z1,z3,z4,z40,z6])]],
   [[(0,[z0,z31,z1,z79,z3,z4,z6]),(0,[z0,z1,z2,z3,z125,z4,z22])],[(0,[z51,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z242,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z243,z6]),(0,[z0,z1,z244,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z245]),(0,[z0,z1,z2,z85,z3,z175,z6])],[(1,[z0,z246,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z55,z6]),(0,[z247,z0,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z248,z114,z4,z6]),(0,[z249,z0,z1,z2,z3,z4,z6]),(0,[z0,z250,z1,z2,z3,z4,z6]),(0,[z16,z0,z1,z2,z3,z4,z6]),(0,[z251,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z252,z4,z6])],[(0,[z0,z1,z253,z2,z3,z4,z6]),(0,[z254,z0,z1,z2,z3,z4,z6]),(0,[z255,z0,z1,z2,z3,z4,z6]),(0,[z0,z256,z1,z2,z3,z4,z6]),(1,[z8,z0,z2,z3,z4,z160]),(0,[z0,z1,z2,z3,z257,z4,z6]),(0,[z258,z1,z259,z2,z3,z4,z6]),(0,[z0,z1,z259,z42,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z260])],[],[(0,[z0,z31,z1,z261,z3,z4,z6]),(0,[z0,z1,z2,z3,z262,z4,z6]),(0,[z263,z0,z1,z2,z3,z4,z6]),(0,[z0,z264,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z265,z3,z4,z6]),(0,[z266,z0,z1,z2,z3,z4,z6])],[(0,[z90,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z267,z3,z4,z6]),(0,[z268,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z269,z6]),(0,[z270,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z271])]],
   [[(0,[z272,z0,z1,z2,z3,z4,z6]),(0,[z273,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z274,z6]),(0,[z0,z78,z1,z42,z3,z4,z6]),(0,[z275,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z276,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z277]),(0,[z278,z0,z1,z2,z3,z4,z6])],[(0,[z32,z0,z279,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z280]),(0,[z1,z2,z3,z4,z40,z103,z6])],[(0,[z0,z281,z1,z2,z3,z4,z6]),(0,[z0,z282,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z283,z3,z4,z6])],[(0,[z0,z1,z2,z284,z3,z4,z6]),(0,[z30,z0,z1,z2,z3,z4,z6]),(0,[z285,z0,z1,z2,z3,z4,z6]),(0,[z30,z31,z1,z2,z3,z4,z6]),(0,[z30,z90,z1,z2,z3,z4,z6]),(1,[z51,z1,z2,z50,z4,z6]),(0,[z0,z286,z1,z2,z3,z4,z6]),(0,[z117,z0,z1,z2,z3,z175,z6])],[(0,[z200,z0,z1,z2,z3,z164,z6]),(0,[z0,z287,z1,z2,z3,z4,z6]),(0,[z0,z122,z1,z2,z3,z4,z9]),(0,[z0,z1,z2,z3,z4,z288,z6]),(0,[z289,z0,z1,z2,z3,z4,z6])],[(0,[z290,z0,z31,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z291,z6]),(0,[z0,z1,z261,z2,z3,z292,z6]),(0,[z0,z1,z2,z3,z293,z4,z6])],[(0,[z294,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z295,z6]),(0,[z37,z90,z1,z2,z3,z4,z6]),(0,[z0,z1,z296,z2,z3,z4,z6]),(0,[z297,z0,z1,z2,z3,z4,z6]),(0,[z298,z0,z1,z2,z3,z4,z6]),(0,[z37,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z299,z6])],[(0,[z300,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z301,z2,z3,z4,z6]),(1,[z0,z59,z1,z3,z4,z15]),(1,[z117,z0,z1,z2,z86,z6]),(0,[z0,z1,z2,z3,z302,z4,z6])]],
   [[(0,[z303,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z304,z4,z6]),(0,[z0,z1,z305,z2,z3,z4,z6]),(0,[z67,z117,z0,z1,z2,z3,z6])],[(0,[z0,z1,z2,z3,z4,z306,z6]),(0,[z30,z1,z2,z3,z4,z164,z6]),(0,[z0,z1,z2,z307,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z308,z6])],[(0,[z0,z1,z2,z3,z4,z309,z6]),(0,[z0,z1,z2,z3,z4,z310,z6]),(0,[z0,z1,z2,z3,z311,z4,z6]),(1,[z0,z1,z2,z3,z4,z205]),(0,[z0,z1,z2,z3,z4,z312,z6])],[(0,[z0,z1,z2,z3,z4,z313,z6]),(1,[z0,z1,z2,z3,z4,z314]),(1,[z0,z1,z2,z3,z315,z4])],[(0,[z226,z1,z2,z75,z3,z4,z6]),(0,[z316,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z317,z6]),(1,[z0,z1,z93,z3,z4,z6]),(0,[z318,z0,z1,z2,z3,z114,z6]),(0,[z319,z0,z1,z2,z3,z4,z6]),(0,[z320,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z321,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z322]),(0,[z323,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z324,z6]),(0,[z0,z1,z2,z3,z325,z4,z6]),(0,[z117,z0,z170,z1,z2,z3,z6]),(0,[z0,z326,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z327,z6]),(0,[z328,z0,z1,z2,z3,z4,z6])]],
   [[(0,[z1,z2,z75,z3,z4,z164,z6]),(0,[z329,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z330,z4,z6]),(1,[z0,z1,z331,z3,z4,z6])],[(0,[z0,z1,z2,z3,z332,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z333]),(0,[z0,z1,z2,z334,z3,z4,z6]),(0,[z0,z59,z1,z2,z3,z126,z4])],[(0,[z0,z1,z2,z3,z335,z4,z6]),(1,[z336,z1,z2,z3,z4,z6])],[(0,[z30,z128,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z337,z6])],[(1,[z128,z41,z2,z3,z4,z6]),(0,[z338,z0,z1,z2,z3,z4,z6]),(0,[z0,z339,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z340]),(0,[z0,z1,z2,z3,z341,z4,z6]),(0,[z8,z14,z0,z1,z2,z3,z4]),(0,[z45,z0,z1,z261,z3,z4,z6])],[(0,[z342,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z343,z2,z3,z4,z6]),(0,[z90,z1,z2,z75,z3,z4,z6]),(0,[z37,z0,z122,z1,z2,z3,z4]),(0,[z344,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z42,z3,z292,z4,z6]),(0,[z0,z1,z2,z3,z4,z345,z6]),(0,[z346,z0,z1,z2,z3,z4,z6])],[(0,[z0,z246,z1,z2,z3,z4,z6]),(0,[z200,z1,z2,z3,z82,z4,z6])]],
   [[],[(0,[z347,z0,z1,z2,z3,z4,z6]),(0,[z348,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z349,z2,z3,z4,z6]),(0,[z45,z0,z1,z42,z3,z4,z6]),(0,[z0,z1,z261,z3,z292,z4,z6])],[(0,[z0,z1,z2,z3,z315,z4,z6]),(0,[z0,z122,z2,z3,z4,z151,z6]),(0,[z0,z1,z2,z3,z4,z6,z350])],[(0,[z128,z0,z41,z2,z3,z4,z6]),(0,[z0,z1,z2,z351,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z352,z6]),(0,[z0,z336,z1,z2,z3,z4,z6])],[(0,[z353,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z277])],[(0,[z354,z0,z1,z2,z3,z4,z6]),(0,[z37,z0,z1,z44,z3,z4,z6]),(0,[z0,z1,z2,z3,z355,z4,z6]),(0,[z0,z1,z356,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z357,z6]),(0,[z0,z1,z113,z2,z3,z4,z6]),(0,[z0,z1,z2,z114,z4,z86,z6]),(0,[z0,z1,z259,z2,z3,z4,z358]),(0,[z0,z59,z1,z2,z3,z4,z168])],[(0,[z58,z0,z1,z75,z3,z4,z6]),(0,[z359,z0,z1,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z360,z6]),(0,[z57,z290,z0,z1,z3,z4,z6]),(0,[z361,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z173,z4,z6]),(0,[z362,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z363,z4,z6]),(0,[z67,z0,z2,z101,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z63]),(0,[z0,z1,z364,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z365,z6])],[(0,[z0,z1,z2,z3,z4,z6,z366]),(0,[z0,z1,z42,z3,z367,z4,z6])],[(0,[z0,z1,z2,z3,z4,z368,z6]),(0,[z369,z0,z1,z2,z79,z3,z4]),(1,[z1,z2,z3,z248,z4,z6]),(0,[z0,z1,z80,z3,z114,z4,z6]),(0,[z0,z59,z1,z42,z3,z4,z6]),(0,[z370,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z65,z6]),(0,[z371,z0,z1,z2,z3,z4,z6]),(0,[z8,z215,z0,z1,z2,z3,z4]),(0,[z0,z1,z3,z292,z4,z46,z6]),(0,[z0,z372,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z373,z6]),(0,[z0,z1,z2,z3,z4,z374,z6])],[(0,[z0,z74,z1,z2,z79,z3,z4]),(0,[z0,z1,z2,z3,z4,z375,z86]),(0,[z376,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z377,z4,z6])],[(0,[z0,z1,z2,z3,z378,z4,z6]),(0,[z0,z31,z1,z3,z4,z46,z6]),(0,[z1,z2,z3,z4,z193,z6,z22]),(0,[z379,z0,z1,z2,z3,z4,z6]),(0,[z67,z0,z2,z3,z4,z380,z6]),(0,[z0,z1,z2,z3,z4,z381,z6]),(0,[z0,z1,z2,z3,z125,z4,z15]),(0,[z0,z1,z2,z3,z4,z382,z6])],[(0,[z90,z0,z1,z2,z104,z4,z6]),(0,[z0,z59,z1,z2,z3,z4,z193]),(0,[z0,z1,z2,z3,z4,z6,z383]),(0,[z58,z0,z1,z259,z3,z4,z6]),(0,[z0,z384,z1,z2,z3,z4,z6]),(0,[z14,z0,z1,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z385,z2,z3,z4,z6]),(0,[z0,z1,z386,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z387,z6]),(0,[z0,z1,z2,z388,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z389,z6]),(0,[z0,z1,z2,z50,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z390,z6]),(0,[z391,z0,z1,z2,z3,z4,z6]),(1,[z45,z0,z1,z3,z46,z6]),(0,[z0,z1,z392,z2,z3,z4,z6])],[(0,[z393,z0,z1,z2,z3,z4,z6])],[(0,[z90,z41,z1,z2,z3,z4,z6]),(1,[z0,z52,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z248,z4,z6]),(1,[z318,z0,z1,z2,z3,z6]),(0,[z394,z0,z1,z3,z4,z86,z6]),(1,[z16,z0,z1,z2,z4,z40])],[(1,[z0,z279,z1,z3,z4,z6]),(0,[z0,z1,z2,z331,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z55]),(0,[z395,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z396,z6])],[(0,[z0,z1,z397,z2,z3,z4,z6]),(0,[z0,z398,z1,z2,z3,z4,z6]),(0,[z399,z0,z1,z2,z3,z4,z6]),(0,[z117,z0,z1,z2,z85,z4,z6]),(0,[z0,z1,z2,z17,z3,z126,z4])],[(0,[z400,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z401,z2,z3,z4,z6])],[(0,[z0,z1,z2,z402,z3,z4,z6]),(0,[z0,z1,z2,z403,z3,z4,z6]),(1,[z67,z0,z2,z3,z380,z6]),(0,[z36,z0,z1,z2,z3,z4,z160]),(0,[z0,z1,z2,z3,z4,z404,z6])]],
   [[(0,[z0,z405,z1,z2,z3,z4,z6]),(0,[z0,z406,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z407,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z408]),(1,[z0,z241,z1,z3,z4,z6])],[(0,[z215,z1,z2,z3,z4,z6,z22]),(0,[z0,z1,z409,z2,z3,z4,z6]),(0,[z45,z99,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z126,z4,z9])],[(0,[z0,z1,z2,z3,z4,z410,z6]),(0,[z215,z0,z1,z2,z3,z126,z4]),(1,[z1,z2,z411,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z412,z6])],[(0,[z0,z1,z2,z3,z413,z4,z6]),(0,[z0,z1,z2,z3,z4,z380,z6]),(0,[z0,z1,z2,z3,z4,z6,z414]),(0,[z0,z1,z2,z415,z3,z4,z6]),(0,[z0,z416,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z417]),(0,[z0,z1,z75,z3,z4,z46,z6]),(0,[z57,z290,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z114,z4,z6]),(0,[z0,z1,z2,z3,z292,z4,z6])],[(0,[z418,z0,z1,z2,z3,z4,z6]),(0,[z0,z147,z1,z2,z3,z4,z6]),(0,[z419,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z420,z4,z6])],[(0,[z421,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z422,z3,z4,z6]),(0,[z0,z1,z2,z3,z423,z4,z6]),(0,[z424,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z125,z6,z9])],[(0,[z0,z1,z2,z425,z3,z4,z6]),(0,[z0,z1,z2,z3,z126,z6,z9])]],
   [[(0,[z8,z0,z1,z2,z3,z125,z4]),(0,[z0,z1,z2,z3,z426,z4,z6]),(0,[z45,z0,z1,z2,z3,z4,z124]),(0,[z14,z0,z59,z1,z3,z4,z6]),(1,[z239,z1,z2,z3,z4,z6]),(0,[z0,z427,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z428,z6])],[(1,[z110,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z46,z6]),(0,[z0,z1,z2,z17,z3,z4,z168]),(0,[z0,z1,z2,z3,z175,z4,z6])],[(1,[z0,z1,z429,z3,z4,z6]),(0,[z0,z1,z2,z430,z3,z4,z6]),(0,[z41,z1,z2,z50,z3,z4,z6]),(0,[z0,z1,z2,z3,z431,z4,z6]),(0,[z0,z1,z2,z3,z432,z4,z6]),(0,[z0,z1,z2,z411,z3,z4,z6]),(0,[z0,z78,z1,z79,z3,z4,z6]),(0,[z0,z1,z433,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z151,z6])],[(1,[z226,z1,z75,z3,z4,z6]),(0,[z434,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z435,z4,z6]),(0,[z0,z1,z2,z3,z436,z4,z6]),(0,[z59,z1,z2,z162,z3,z4,z6]),(0,[z16,z0,z1,z2,z3,z126,z4])],[(0,[z128,z32,z1,z2,z3,z4,z6]),(0,[z226,z0,z1,z75,z3,z4,z6]),(0,[z437,z0,z1,z2,z3,z4,z6]),(0,[z30,z215,z1,z2,z3,z4,z6]),(0,[z90,z1,z2,z3,z104,z4,z6]),(0,[z438,z0,z1,z2,z3,z4,z6])],[(0,[z290,z0,z78,z1,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z88]),(0,[z0,z1,z2,z3,z4,z7,z6]),(0,[z0,z1,z2,z3,z4,z439,z6]),(0,[z14,z0,z1,z3,z4,z6,z168])],[(0,[z90,z1,z2,z3,z4,z6,z22]),(0,[z215,z0,z1,z2,z3,z4,z168]),(1,[z57,z290,z0,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z440,z6])],[(0,[z37,z215,z1,z2,z3,z4,z6]),(0,[z0,z441,z1,z2,z3,z4,z6]),(1,[z442,z1,z2,z3,z4,z6]),(0,[z0,z443,z1,z2,z3,z4,z6])]],
   [[(1,[z92,z1,z2,z3,z164,z6]),(1,[z0,z1,z2,z3,z444,z4]),(0,[z0,z1,z2,z3,z367,z4,z6]),(0,[z0,z445,z1,z2,z3,z4,z46]),(0,[z442,z0,z1,z2,z3,z4,z6])],[(0,[z0,z122,z1,z2,z17,z3,z4]),(0,[z446,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z4,z6]),(0,[z0,z1,z2,z447,z3,z4,z6]),(0,[z0,z1,z2,z17,z3,z4,z193]),(0,[z234,z0,z1,z2,z3,z4,z6]),(0,[z0,z122,z1,z2,z3,z4,z160]),(0,[z0,z1,z2,z3,z448,z4,z6]),(0,[z99,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z17,z4,z6,z134]),(0,[z0,z1,z2,z449,z3,z4,z6]),(0,[z0,z450,z1,z2,z3,z4,z6])],[(0,[z451,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z452]),(0,[z0,z1,z2,z3,z453,z4,z6])],[(0,[z30,z1,z2,z33,z3,z4,z6]),(1,[z215,z1,z2,z3,z4,z22]),(0,[z215,z0,z122,z1,z2,z3,z4]),(0,[z454,z0,z1,z2,z3,z4,z6]),(0,[z204,z0,z2,z3,z4,z86,z6])],[(0,[z0,z1,z2,z3,z455,z4,z6]),(0,[z456,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z457,z6]),(0,[z8,z0,z1,z2,z3,z4,z151]),(0,[z0,z1,z259,z2,z3,z4,z39])],[(0,[z0,z2,z101,z3,z173,z4,z6]),(0,[z0,z170,z1,z2,z3,z4,z277])],[(0,[z215,z0,z1,z2,z3,z4,z193]),(0,[z37,z0,z1,z2,z3,z126,z4]),(0,[z458,z0,z1,z2,z3,z4,z6]),(0,[z16,z0,z1,z2,z3,z4,z168])]],
   [[(0,[z0,z1,z2,z3,z459,z4,z6]),(0,[z0,z1,z2,z3,z460,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z6]),(0,[z0,z1,z2,z3,z4,z461,z6]),(0,[z0,z1,z2,z3,z462,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z463]),(0,[z0,z59,z1,z3,z4,z15,z6])],[(0,[z30,z1,z2,z3,z4,z193,z6]),(0,[z0,z1,z2,z3,z4,z464,z6]),(0,[z0,z96,z1,z2,z3,z114,z4]),(0,[z465,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z466]),(0,[z0,z1,z2,z3,z4,z467,z6])],[(1,[z32,z2,z33,z3,z4,z6]),(0,[z0,z74,z1,z2,z3,z4,z6]),(1,[z234,z0,z2,z114,z4,z6])],[(0,[z30,z0,z1,z75,z3,z4,z6]),(0,[z0,z1,z2,z468,z3,z4,z6]),(1,[z0,z2,z3,z4,z139,z6])],[(0,[z215,z1,z2,z75,z3,z4,z6]),(0,[z0,z469,z1,z2,z3,z4,z6]),(0,[z90,z0,z1,z259,z2,z4,z6]),(0,[z37,z1,z2,z3,z4,z193,z6]),(0,[z290,z0,z1,z2,z3,z4,z6]),(0,[z470,z0,z1,z2,z3,z4,z6])],[(0,[z31,z1,z2,z75,z3,z4,z6]),(0,[z16,z0,z122,z1,z2,z3,z4]),(0,[z0,z1,z2,z471,z3,z4,z6])],[(0,[z0,z1,z2,z3,z472,z4,z6]),(0,[z0,z1,z2,z3,z4,z193,z9]),(0,[z36,z14,z0,z1,z2,z3,z4]),(0,[z0,z1,z473,z2,z3,z4,z6])],[(0,[z0,z1,z2,z474,z3,z4,z6]),(0,[z475,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z476,z2,z3,z4,z6]),(1,[z14,z0,z1,z3,z4,z168]),(0,[z239,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z15,z9])]],
   [[(0,[z0,z279,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z417]),(0,[z0,z477,z1,z2,z3,z4,z6]),(0,[z1,z2,z75,z3,z4,z193,z6]),(0,[z16,z0,z1,z2,z3,z4,z193])],[(0,[z0,z1,z478,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z479,z4,z6])],[(0,[z32,z0,z1,z429,z3,z4,z6]),(0,[z480,z0,z1,z2,z3,z4,z6]),(0,[z234,z0,z147,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z172,z114,z6]),(0,[z0,z1,z2,z3,z4,z124,z6]),(0,[z0,z481,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z168]),(0,[z482,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z483,z2,z3,z4,z6]),(0,[z484,z0,z1,z2,z3,z4,z6])],[(1,[z37,z1,z2,z3,z4,z193]),(0,[z37,z0,z1,z2,z3,z4,z168]),(0,[z0,z485,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z486,z3,z4,z6])],[(0,[z0,z1,z2,z429,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z227]),(0,[z289,z1,z2,z3,z4,z40,z6]),(0,[z36,z0,z1,z2,z3,z4,z6])],[(1,[z0,z1,z2,z3,z4,z195]),(0,[z0,z1,z2,z3,z487,z4,z6]),(0,[z488,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z489,z4,z6]),(0,[z0,z1,z2,z3,z490,z4,z6]),(0,[z0,z1,z2,z3,z4,z491,z6]),(0,[z0,z1,z2,z3,z4,z6,z492]),(0,[z0,z493,z1,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z494,z6]),(0,[z110,z0,z1,z2,z75,z4,z6]),(0,[z0,z78,z1,z2,z3,z4,z322]),(0,[z495,z0,z1,z2,z3,z4,z6])],[(0,[z30,z0,z1,z2,z3,z4,z20]),(0,[z496,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z259,z2,z42,z4,z6]),(0,[z0,z1,z2,z3,z4,z497,z6]),(0,[z0,z1,z2,z3,z4,z498,z6])],[(0,[z0,z499,z1,z2,z3,z4,z6]),(0,[z0,z2,z101,z3,z114,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z20]),(0,[z347,z78,z1,z2,z3,z4,z6]),(0,[z1,z259,z2,z500,z3,z4,z6]),(0,[z0,z1,z261,z2,z3,z46,z6]),(0,[z0,z1,z2,z3,z4,z501,z6])],[(0,[z502,z0,z1,z2,z3,z4,z6]),(0,[z37,z0,z1,z2,z3,z4,z193]),(0,[z0,z503,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z314,z6]),(0,[z36,z215,z0,z1,z2,z3,z4]),(0,[z504,z0,z1,z2,z3,z4,z6])],[(0,[z32,z0,z2,z33,z3,z4,z6]),(0,[z505,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z506,z4,z6]),(0,[z0,z1,z2,z3,z4,z507,z6]),(0,[z58,z51,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z508,z3,z4,z6]),(0,[z0,z1,z2,z3,z509,z4,z6])],[(0,[z510,z0,z1,z2,z3,z4,z6]),(0,[z57,z0,z1,z2,z3,z4,z6]),(0,[z511,z0,z1,z2,z3,z4,z6]),(0,[z8,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z512,z4,z6])]],
   [[(1,[z30,z31,z1,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z280]),(0,[z146,z1,z2,z3,z114,z4,z6])],[(0,[z513,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z514]),(0,[z0,z1,z2,z3,z4,z9,z168])],[(0,[z515,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z516,z6]),(0,[z58,z45,z0,z1,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z517,z6]),(0,[z0,z59,z1,z2,z3,z4,z15]),(0,[z0,z1,z2,z17,z3,z4,z40])],[(1,[z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z518,z3,z4,z6]),(1,[z0,z1,z259,z42,z4,z6]),(0,[z0,z1,z261,z2,z3,z4,z6]),(0,[z0,z1,z519,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z197,z6]),(0,[z36,z0,z1,z2,z3,z125,z6])],[(0,[z520,z0,z1,z2,z3,z4,z6]),(0,[z521,z0,z1,z2,z3,z4,z6]),(0,[z522,z0,z1,z2,z3,z4,z6]),(0,[z51,z0,z1,z2,z104,z4,z6]),(0,[z523,z0,z1,z2,z3,z4,z6]),(0,[z524,z0,z1,z2,z3,z4,z6]),(0,[z525,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z112,z46])],[(0,[z199,z0,z1,z2,z3,z4,z6]),(0,[z92,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z72,z3,z4,z6]),(0,[z0,z526,z1,z2,z3,z4,z6]),(0,[z527,z0,z1,z2,z3,z4,z6])],[(0,[z90,z92,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z528,z4,z6])]],
   [[(0,[z529,z0,z1,z2,z3,z4,z6]),(0,[z32,z0,z1,z2,z3,z4,z417]),(0,[z0,z31,z1,z2,z3,z4,z280]),(0,[z0,z52,z1,z2,z3,z4,z6]),(0,[z78,z1,z2,z411,z3,z4,z6]),(0,[z0,z1,z2,z3,z530,z4,z6]),(0,[z0,z1,z2,z101,z85,z4,z6]),(0,[z531,z0,z1,z2,z3,z4,z6]),(0,[z45,z0,z1,z2,z3,z292,z6]),(0,[z14,z0,z1,z2,z3,z126,z4]),(0,[z0,z1,z2,z3,z4,z532,z6])],[(0,[z533,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z534,z2,z3,z4,z6]),(0,[z0,z1,z2,z535,z3,z4,z6]),(0,[z163,z0,z1,z2,z3,z4,z86])],[(0,[z37,z0,z1,z2,z3,z4,z22]),(0,[z0,z1,z2,z3,z4,z536,z6]),(0,[z0,z1,z2,z537,z3,z4,z6]),(0,[z0,z538,z1,z2,z3,z4,z6]),(0,[z0,z539,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z540,z4,z6])],[(0,[z0,z541,z1,z2,z3,z4,z6]),(0,[z67,z234,z0,z2,z3,z4,z6])],[(0,[z0,z0,z1,z2,z3,z4,z6]),(0,[z0,z31,z1,z2,z3,z4,z6]),(0,[z0,z542,z1,z2,z3,z4,z6]),(0,[z0,z543,z1,z2,z3,z4,z6]),(0,[z30,z200,z1,z2,z3,z4,z6]),(0,[z92,z1,z2,z3,z4,z164,z6]),(0,[z67,z0,z1,z2,z3,z380,z6]),(0,[z0,z1,z2,z544,z3,z4,z6]),(0,[z0,z1,z2,z545,z3,z4,z6])],[(0,[z0,z1,z2,z546,z3,z4,z6]),(0,[z45,z0,z1,z2,z3,z4,z205]),(0,[z547,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z3,z4,z12,z86,z6])],[(0,[z548,z0,z1,z2,z3,z4,z6])],[(0,[z14,z0,z1,z75,z3,z4,z6]),(0,[z0,z1,z549,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z126,z4,z160]),(0,[z550,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z139,z6]),(0,[z0,z1,z2,z175,z4,z86,z6]),(1,[z0,z1,z2,z17,z4,z134])]],
   [[(0,[z0,z1,z551,z2,z3,z4,z6]),(0,[z0,z552,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z553,z4,z6]),(0,[z0,z1,z2,z554,z3,z4,z6])],[(0,[z0,z1,z235,z2,z3,z4,z6]),(0,[z0,z1,z555,z2,z3,z4,z6]),(0,[z92,z0,z1,z2,z3,z82,z6]),(0,[z0,z1,z2,z101,z3,z4,z6]),(1,[z146,z1,z2,z3,z4,z6]),(0,[z556,z0,z1,z2,z3,z4,z6]),(0,[z557,z0,z1,z2,z3,z4,z6]),(0,[z16,z0,z1,z2,z3,z4,z40]),(0,[z36,z0,z1,z2,z3,z125,z4])],[(0,[z0,z1,z2,z3,z4,z6,z107]),(0,[z0,z1,z2,z3,z4,z164,z6]),(0,[z0,z1,z2,z3,z558,z4,z6])],[(0,[z0,z147,z1,z2,z101,z4,z6]),(0,[z0,z1,z2,z3,z4,z559,z6]),(0,[z8,z0,z2,z3,z4,z6,z160])],[(0,[z560,z0,z1,z2,z3,z4,z6]),(0,[z14,z0,z1,z2,z3,z4,z168]),(0,[z0,z1,z561,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z562,z6]),(0,[z563,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z564,z3,z4,z6]),(0,[z45,z336,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z565,z4,z6]),(0,[z0,z241,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z566]),(0,[z0,z1,z42,z3,z4,z6,z168]),(0,[z0,z1,z567,z2,z3,z4,z6])]],
   [[(0,[z568,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z569,z6]),(0,[z0,z59,z1,z2,z3,z4,z22]),(0,[z0,z1,z2,z3,z4,z6,z570]),(0,[z0,z1,z2,z3,z4,z571,z6]),(0,[z0,z1,z2,z3,z572,z4,z6])],[(0,[z0,z1,z2,z3,z573,z4,z6]),(0,[z0,z1,z2,z3,z574,z4,z6]),(0,[z16,z0,z1,z2,z4,z40,z6])],[(0,[z0,z1,z2,z575,z3,z4,z6]),(0,[z14,z0,z122,z1,z2,z3,z4])],[(0,[z128,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z576,z4,z6]),(1,[z369,z0,z1,z2,z3,z4]),(0,[z67,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z126,z4,z151]),(0,[z258,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z17,z3,z4,z134])],[(0,[z32,z0,z1,z2,z3,z4,z6]),(0,[z90,z32,z1,z2,z3,z4,z6]),(0,[z577,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z578,z6]),(0,[z579,z0,z1,z2,z3,z4,z6])],[(0,[z14,z0,z1,z2,z3,z4,z193])],[(0,[z0,z1,z2,z580,z3,z4,z6]),(0,[z0,z581,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z444,z4,z6]),(0,[z36,z0,z1,z2,z3,z4,z151]),(0,[z0,z1,z2,z3,z4,z582,z6]),(0,[z0,z1,z2,z17,z3,z4,z15]),(0,[z0,z1,z2,z3,z583,z4,z6]),(0,[z584,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z2,z3,z4,z6]),(0,[z0,z1,z79,z75,z3,z4,z6]),(0,[z0,z1,z2,z585,z3,z4,z6]),(0,[z67,z0,z1,z2,z85,z3,z6]),(0,[z0,z170,z1,z2,z3,z380,z6]),(0,[z0,z1,z3,z4,z15,z6,z168])]],
   [[(0,[z234,z0,z1,z2,z101,z4,z6]),(0,[z0,z1,z2,z3,z586,z4,z6])],[(0,[z0,z1,z2,z3,z3,z4,z6]),(0,[z1,z2,z50,z3,z104,z4,z6]),(0,[z0,z1,z2,z3,z587,z4,z6]),(0,[z0,z1,z2,z3,z588,z4,z6]),(0,[z45,z0,z1,z3,z4,z46,z6])],[(0,[z589,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z590]),(0,[z0,z1,z2,z3,z4,z591,z6])],[(0,[z1,z2,z50,z3,z4,z6,z22]),(0,[z215,z0,z1,z2,z3,z4,z15]),(0,[z0,z1,z2,z3,z4,z88,z6]),(0,[z592,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z593,z3,z4,z6])],[(0,[z90,z1,z2,z3,z82,z4,z6]),(0,[z0,z1,z2,z594,z3,z4,z6]),(0,[z0,z1,z2,z3,z595,z4,z6]),(0,[z37,z8,z0,z1,z2,z3,z4]),(0,[z0,z122,z1,z2,z3,z125,z4])],[(1,[z58,z0,z1,z367,z4,z6])],[(0,[z596,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z597]),(0,[z0,z1,z2,z598,z3,z4,z6])],[(0,[z0,z1,z2,z3,z599,z4,z6]),(0,[z0,z1,z2,z600,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z151,z168]),(0,[z58,z0,z1,z2,z42,z4,z6])]],
   [[(0,[z0,z1,z1,z2,z3,z4,z6]),(0,[z8,z0,z59,z1,z2,z3,z4]),(0,[z394,z0,z1,z2,z3,z4,z6])],[(0,[z601,z0,z1,z2,z3,z4,z6]),(1,[z1,z2,z500,z3,z4,z6]),(0,[z16,z0,z1,z2,z3,z4,z134]),(0,[z36,z0,z1,z2,z3,z126,z6]),(0,[z0,z1,z2,z3,z602,z4,z6])],[(0,[z0,z1,z2,z3,z603,z4,z6]),(0,[z51,z0,z1,z259,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z604,z6]),(1,[z0,z1,z2,z214,z4,z6]),(0,[z0,z1,z2,z605,z3,z4,z6])],[(0,[z606,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z607,z6]),(1,[z347,z1,z2,z3,z4,z6]),(0,[z369,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z608,z2,z3,z4,z6]),(0,[z58,z90,z0,z1,z2,z4,z6]),(0,[z92,z200,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z609,z4,z6]),(0,[z0,z1,z2,z3,z4,z193,z160]),(0,[z290,z0,z2,z79,z3,z4,z6]),(0,[z0,z610,z1,z2,z3,z4,z6]),(0,[z58,z0,z1,z3,z292,z4,z6]),(1,[z0,z445,z1,z2,z3,z4]),(0,[z16,z0,z1,z2,z3,z4,z15]),(1,[z0,z1,z3,z4,z197,z6])],[(0,[z90,z51,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z611,z6]),(0,[z0,z1,z2,z3,z4,z15,z160])],[(0,[z0,z170,z1,z2,z3,z4,z6]),(1,[z204,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z612])],[(0,[z0,z1,z2,z613,z3,z4,z6]),(0,[z614,z0,z1,z2,z3,z4,z6])]],
   [[(0,[z58,z0,z31,z1,z3,z4,z6]),(0,[z92,z0,z1,z2,z3,z4,z107]),(0,[z615,z0,z1,z2,z3,z4,z6]),(1,[z1,z2,z3,z4,z616,z6]),(0,[z0,z1,z2,z3,z4,z12,z6])],[(1,[z0,z1,z2,z3,z4,z617]),(0,[z0,z1,z2,z3,z4,z6,z618]),(0,[z619,z0,z1,z2,z3,z4,z6]),(0,[z200,z0,z1,z2,z3,z4,z6]),(0,[z0,z122,z1,z2,z3,z4,z151]),(0,[z0,z1,z2,z500,z3,z4,z6]),(0,[z0,z620,z1,z2,z3,z4,z6])],[(0,[z621,z0,z1,z2,z3,z4,z6]),(0,[z30,z226,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z622,z6]),(0,[z0,z170,z1,z2,z85,z3,z6]),(0,[z623,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z17,z3,z4,z22]),(0,[z0,z1,z2,z3,z4,z624,z6])],[(0,[z290,z0,z1,z75,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z625,z6]),(0,[z117,z0,z1,z2,z4,z86,z6]),(0,[z0,z1,z2,z3,z125,z4,z6])],[(0,[z0,z1,z2,z3,z626,z4,z6]),(0,[z0,z1,z2,z3,z126,z4,z6])],[(0,[z92,z0,z1,z2,z3,z164,z6]),(0,[z0,z1,z2,z44,z3,z4,z6]),(0,[z0,z1,z2,z3,z315,z114,z4]),(0,[z67,z0,z1,z2,z3,z173,z6]),(0,[z0,z2,z3,z173,z4,z380,z6]),(0,[z58,z0,z1,z2,z367,z4,z6]),(1,[z0,z1,z2,z3,z4,z358]),(0,[z0,z1,z2,z3,z627,z4,z6]),(1,[z0,z1,z261,z3,z292,z6])],[(0,[z0,z1,z628,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z314,z164]),(0,[z234,z0,z2,z3,z173,z4,z6]),(0,[z0,z1,z2,z3,z4,z629,z6])]],
   [[(0,[z0,z630,z1,z2,z3,z4,z6]),(0,[z0,z631,z1,z2,z3,z4,z6]),(0,[z215,z0,z1,z2,z3,z4,z22]),(0,[z37,z0,z1,z2,z3,z4,z15]),(0,[z0,z1,z2,z3,z4,z193,z151]),(0,[z58,z0,z1,z3,z367,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z632]),(0,[z0,z1,z2,z3,z4,z616,z6])],[(0,[z0,z41,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z633]),(0,[z0,z31,z1,z2,z3,z4,z617]),(0,[z0,z1,z2,z3,z4,z15,z151]),(0,[z0,z1,z2,z3,z4,z358,z6])],[(0,[z0,z1,z2,z3,z4,z6,z634]),(0,[z635,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z173,z4,z63]),(0,[z0,z1,z2,z3,z4,z636,z6])],[(0,[z92,z0,z1,z148,z3,z4,z6]),(1,[z0,z96,z1,z2,z3,z4]),(0,[z637,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z638,z6])],[(0,[z200,z0,z1,z2,z3,z82,z6]),(0,[z0,z1,z2,z3,z4,z6,z639]),(0,[z640,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z641,z6]),(0,[z0,z1,z2,z3,z4,z375,z6])],[(0,[z0,z246,z1,z2,z33,z3,z4]),(0,[z642,z0,z1,z2,z3,z4,z6]),(0,[z643,z0,z1,z2,z3,z4,z6]),(0,[z0,z644,z1,z2,z3,z4,z6])],[(0,[z318,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z645,z4,z6]),(0,[z0,z1,z2,z3,z4,z646,z6]),(1,[z163,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z647,z4,z6])],[(0,[z648,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z649,z4,z6])]],
   [[(0,[z128,z0,z2,z33,z3,z4,z6]),(0,[z1,z2,z3,z82,z4,z164,z6]),(0,[z0,z1,z2,z650,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z160,z168])],[(0,[z651,z0,z1,z2,z3,z4,z6]),(0,[z16,z0,z1,z2,z3,z4,z22]),(0,[z67,z0,z1,z2,z214,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z39]),(0,[z1,z2,z3,z4,z616,z86,z6]),(0,[z0,z1,z2,z3,z4,z6,z9])],[(1,[z0,z1,z235,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z227,z6]),(0,[z0,z1,z2,z3,z4,z6,z652])],[(0,[z0,z1,z2,z3,z4,z617,z6]),(1,[z258,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z653,z6])],[],[(0,[z0,z1,z2,z3,z4,z654,z6]),(0,[z655,z0,z1,z2,z3,z4,z6]),(0,[z0,z656,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z657,z4,z6]),(0,[z658,z0,z1,z2,z3,z4,z6]),(0,[z659,z0,z1,z2,z3,z4,z6])],[(0,[z0,z660,z1,z2,z3,z4,z6]),(0,[z51,z0,z1,z331,z3,z4,z6]),(0,[z0,z1,z2,z3,z444,z173,z4]),(0,[z0,z661,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z40,z6,z134])],[(0,[z0,z1,z93,z2,z3,z4,z6]),(0,[z159,z0,z1,z2,z3,z4,z6]),(0,[z57,z0,z78,z2,z3,z4,z6]),(0,[z662,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z663,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z375])]],
   [[(0,[z0,z1,z2,z3,z4,z6,z664]),(0,[z57,z0,z1,z79,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z665,z6]),(0,[z0,z1,z2,z3,z4,z666,z6]),(0,[z0,z1,z2,z3,z667,z4,z6])],[(0,[z0,z668,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z669,z4,z6]),(0,[z0,z1,z2,z3,z670,z4,z6]),(0,[z0,z170,z1,z2,z3,z173,z6]),(0,[z0,z1,z259,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z671,z6]),(0,[z672,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z104,z4,z6]),(0,[z0,z673,z1,z2,z3,z4,z6])],[(0,[z234,z0,z2,z3,z114,z4,z6]),(0,[z0,z1,z2,z3,z674,z4,z6]),(0,[z0,z122,z1,z2,z3,z4,z6]),(0,[z0,z1,z259,z2,z367,z4,z6]),(0,[z0,z1,z2,z3,z4,z675,z6])],[(0,[z0,z1,z2,z676,z3,z4,z6]),(0,[z0,z1,z261,z75,z3,z4,z6]),(0,[z0,z1,z2,z3,z677,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z22]),(0,[z0,z1,z2,z678,z3,z4,z6]),(0,[z679,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z68,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z680])],[(0,[z0,z1,z2,z33,z3,z4,z6]),(0,[z226,z0,z31,z1,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z149]),(1,[z0,z1,z80,z3,z4,z6]),(0,[z0,z445,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z681,z3,z4,z6])],[(0,[z682,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z683,z3,z4,z6]),(0,[z0,z1,z75,z3,z4,z15,z6]),(0,[z0,z1,z2,z3,z4,z684,z6]),(0,[z685,z0,z1,z2,z3,z4,z6]),(0,[z686,z0,z1,z2,z3,z4,z6]),(0,[z8,z0,z122,z2,z3,z4,z6])],[(0,[z0,z687,z1,z2,z3,z4,z6]),(0,[z92,z0,z1,z2,z3,z4,z149]),(0,[z0,z1,z2,z3,z4,z6,z322]),(0,[z0,z1,z688,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z689,z4,z6]),(0,[z0,z1,z2,z3,z4,z690,z6]),(0,[z0,z1,z2,z3,z691,z4,z6]),(1,[z394,z0,z1,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z22,z160]),(0,[z57,z0,z1,z42,z3,z4,z6])],[(0,[z692,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z193,z6]),(0,[z0,z1,z2,z3,z693,z4,z6]),(0,[z694,z0,z1,z2,z3,z4,z6]),(1,[z0,z147,z2,z101,z4,z6]),(0,[z8,z0,z1,z2,z17,z3,z4]),(0,[z695,z0,z1,z2,z3,z4,z6]),(0,[z696,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z15,z6]),(0,[z442,z1,z2,z3,z4,z86,z6]),(0,[z0,z1,z2,z3,z697,z4,z6])],[(0,[z0,z1,z2,z148,z3,z4,z6]),(0,[z698,z0,z1,z2,z3,z4,z6])],[(1,[z199,z0,z1,z2,z3,z4]),(0,[z699,z0,z1,z2,z3,z4,z6]),(0,[z0,z700,z1,z2,z3,z4,z6]),(0,[z0,z701,z1,z2,z3,z4,z6]),(1,[z289,z1,z2,z3,z4,z6])],[(0,[z51,z1,z2,z50,z3,z4,z6]),(1,[z0,z1,z113,z3,z4,z6]),(0,[z702,z0,z1,z2,z3,z4,z6])],[(0,[z703,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z704,z2,z3,z4,z6]),(0,[z705,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z706,z4,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z30,z1,z2,z3,z4,z617]),(0,[z0,z1,z707,z3,z4,z6]),(0,[z0,z1,z2,z708,z4,z6]),(0,[z0,z1,z2,z3,z4,z709]),(1,[z0,z1,z3,z4,z710]),(0,[z1,z2,z711,z3,z4,z6])],[(0,[z0,z1,z2,z712,z3,z4]),(0,[z0,z1,z2,z3,z4,z713]),(0,[z714,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z715]),(0,[z716,z1,z2,z3,z4,z6]),(0,[z0,z717,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z718,z6]),(0,[z258,z1,z2,z3,z4,z358]),(0,[z204,z0,z2,z85,z3,z6])],[(0,[z482,z1,z75,z3,z4,z6]),(0,[z0,z1,z2,z719,z4,z6]),(0,[z234,z0,z80,z114,z4,z6]),(0,[z163,z0,z2,z3,z4,z139])],[(0,[z0,z1,z3,z4,z15,z280]),(0,[z0,z1,z2,z3,z4,z720]),(0,[z721,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z722]),(0,[z601,z1,z2,z3,z4,z22]),(0,[z723,z1,z2,z3,z4,z6]),(0,[z0,z170,z2,z3,z724,z6]),(0,[z117,z1,z2,z616,z86,z6])],[(0,[z0,z725,z1,z2,z3,z4]),(0,[z726,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z358]),(0,[z0,z1,z259,z42,z4,z358]),(0,[z0,z1,z261,z3,z292,z6]),(0,[z0,z3,z4,z12,z139,z6])],[(0,[z0,z1,z2,z727,z4,z6]),(0,[z290,z728,z0,z3,z4,z6]),(0,[z0,z427,z2,z101,z4,z6])],[(0,[z1,z2,z729,z3,z4,z6]),(0,[z36,z0,z1,z2,z3,z528]),(0,[z0,z1,z2,z3,z311,z9]),(0,[z730,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z731,z9])]],
   [[(0,[z0,z1,z429,z3,z4,z65]),(0,[z0,z1,z732,z3,z4,z6]),(0,[z0,z1,z2,z3,z733,z4]),(0,[z0,z1,z148,z3,z4,z6]),(0,[z0,z1,z3,z4,z734,z6]),(0,[z1,z2,z411,z3,z4,z322]),(0,[z0,z122,z2,z3,z4,z151]),(0,[z735,z0,z1,z2,z3,z4])],[(0,[z215,z1,z2,z3,z4,z736]),(0,[z45,z0,z1,z3,z46,z124]),(0,[z289,z1,z3,z4,z197,z6])],[(0,[z0,z1,z2,z3,z4,z737])],[(0,[z0,z1,z235,z331,z4,z6]),(0,[z239,z1,z2,z3,z4,z22]),(0,[z0,z1,z2,z3,z738,z6]),(0,[z234,z0,z2,z68,z4,z6]),(0,[z38,z0,z1,z3,z4,z168]),(0,[z0,z1,z2,z3,z4,z739]),(0,[z740,z1,z2,z3,z4,z6])],[(0,[z90,z1,z2,z741,z4,z6]),(0,[z163,z0,z1,z3,z4,z12])],[(0,[z0,z1,z2,z742,z4,z6]),(0,[z504,z1,z2,z3,z4,z22]),(0,[z8,z0,z2,z3,z4,z743]),(0,[z163,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z744]),(0,[z0,z1,z2,z3,z4,z745]),(0,[z117,z204,z0,z2,z3,z6]),(0,[z204,z0,z3,z4,z12,z6])],[(0,[z0,z1,z746,z3,z4,z6]),(0,[z234,z2,z248,z114,z4,z6]),(0,[z0,z1,z747,z3,z4,z6]),(0,[z0,z1,z748,z3,z4,z6])]],
   [[(0,[z0,z1,z235,z2,z4,z749]),(0,[z750,z0,z1,z2,z4,z6]),(0,[z751,z0,z1,z2,z3,z4]),(0,[z0,z1,z752,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z743]),(0,[z0,z1,z2,z17,z4,z365])],[(0,[z90,z1,z235,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z753]),(0,[z0,z1,z2,z3,z4,z754])],[(0,[z0,z1,z2,z3,z4,z755]),(0,[z756,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z172,z6]),(0,[z0,z170,z2,z3,z173,z6]),(0,[z336,z1,z261,z3,z4,z6])],[(0,[z87,z1,z75,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z757])],[(0,[z0,z1,z2,z3,z4,z758]),(0,[z1,z331,z50,z3,z4,z6]),(0,[z92,z1,z93,z3,z164,z6]),(0,[z0,z1,z2,z3,z4,z759]),(0,[z0,z1,z760,z2,z3,z4]),(0,[z1,z259,z500,z42,z4,z6]),(0,[z0,z1,z3,z4,z710,z168])],[(0,[z226,z761,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z375])],[(0,[z215,z1,z2,z3,z4,z404])]],
   [[(0,[z1,z429,z50,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z762]),(0,[z32,z2,z33,z3,z4,z65]),(0,[z1,z2,z75,z3,z4,z617]),(0,[z763,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z764]),(0,[z128,z700,z2,z3,z4,z6]),(0,[z0,z765,z2,z3,z4,z6]),(0,[z117,z0,z1,z2,z68,z6])],[(0,[z58,z90,z1,z75,z4,z6]),(0,[z0,z1,z2,z3,z766,z6]),(0,[z0,z1,z2,z3,z767,z6]),(0,[z0,z1,z2,z3,z4,z768])],[(0,[z36,z0,z1,z2,z3,z461]),(0,[z234,z0,z2,z315,z114,z4]),(0,[z0,z1,z2,z68,z4,z6])],[(0,[z0,z1,z2,z4,z769,z6]),(0,[z0,z1,z2,z3,z4,z149]),(0,[z0,z1,z80,z3,z4,z6]),(0,[z318,z146,z1,z2,z3,z6]),(0,[z770,z1,z2,z3,z4,z6]),(0,[z0,z771,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z772,z4]),(0,[z0,z1,z2,z773,z4,z6]),(0,[z0,z774,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z775]),(0,[z0,z1,z776,z3,z4,z6]),(0,[z0,z2,z101,z4,z381,z6])],[(0,[z0,z31,z1,z3,z4,z112]),(0,[z51,z1,z331,z50,z4,z6]),(0,[z0,z52,z1,z3,z4,z55]),(0,[z394,z0,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z731,z126])]],
   [[(0,[z58,z0,z1,z235,z4,z6]),(0,[z0,z543,z1,z3,z4,z15]),(0,[z146,z1,z2,z3,z172,z6]),(0,[z0,z1,z3,z292,z777,z6])],[(0,[z0,z1,z778,z3,z4,z6]),(0,[z51,z1,z2,z50,z4,z195]),(0,[z0,z1,z779,z3,z4,z6]),(0,[z0,z1,z3,z4,z780,z6]),(0,[z0,z1,z2,z17,z4,z373])],[(0,[z781,z0,z1,z2,z3,z6]),(0,[z782,z1,z2,z3,z4,z6])],[(0,[z1,z704,z75,z3,z4,z6]),(0,[z215,z1,z44,z3,z4,z6]),(0,[z0,z783,z1,z2,z3,z4])],[(0,[z199,z0,z1,z2,z3,z4]),(0,[z289,z1,z2,z3,z4,z6]),(0,[z0,z1,z72,z3,z4,z15]),(0,[z117,z204,z0,z2,z86,z6]),(0,[z784,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z785,z6]),(0,[z318,z0,z96,z1,z2,z3]),(0,[z67,z0,z561,z2,z3,z6]),(0,[z786,z0,z1,z2,z3,z4])],[(0,[z0,z246,z1,z2,z3,z4]),(0,[z90,z1,z2,z120,z4,z6]),(0,[z37,z1,z2,z3,z4,z736]),(0,[z0,z1,z2,z4,z787,z134])],[(0,[z0,z1,z2,z3,z4,z788]),(0,[z0,z1,z2,z3,z789,z4]),(0,[z0,z1,z2,z3,z4,z7]),(0,[z8,z0,z2,z3,z4,z160]),(0,[z0,z1,z3,z4,z12,z375])]],
   [[(0,[z0,z74,z78,z79,z3,z4]),(0,[z1,z2,z790,z3,z4,z6]),(0,[z791,z1,z2,z3,z4,z6]),(0,[z1,z500,z42,z3,z4,z6]),(0,[z336,z1,z2,z3,z4,z205]),(0,[z0,z1,z2,z3,z4,z792])],[(0,[z146,z1,z80,z3,z4,z6]),(0,[z793,z0,z1,z2,z3,z4]),(0,[z0,z794,z1,z2,z3,z4]),(0,[z16,z0,z1,z2,z4,z787])],[(0,[z318,z0,z1,z2,z3,z315]),(0,[z795,z1,z2,z3,z4,z6]),(0,[z58,z1,z162,z3,z4,z6]),(0,[z1,z2,z500,z3,z4,z358])],[(0,[z0,z796,z1,z2,z3,z4]),(0,[z728,z0,z1,z3,z4,z6]),(0,[z797,z1,z2,z3,z4,z6]),(0,[z0,z1,z798,z3,z4,z6]),(0,[z799,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z800,z4,z6]),(0,[z1,z2,z3,z4,z193,z20]),(0,[z0,z1,z2,z3,z4,z39]),(0,[z0,z1,z259,z42,z4,z39])],[(0,[z0,z1,z2,z3,z801,z6]),(0,[z0,z1,z2,z3,z4,z802]),(0,[z0,z1,z2,z3,z4,z803])],[(0,[z548,z1,z2,z3,z4,z193]),(0,[z0,z1,z3,z4,z777,z6])],[(0,[z369,z0,z1,z75,z3,z4]),(0,[z804,z0,z1,z2,z4,z6]),(0,[z290,z692,z0,z3,z4,z6]),(0,[z0,z1,z805,z3,z4,z6]),(0,[z0,z1,z3,z4,z806,z6]),(0,[z0,z1,z2,z3,z4,z807])]],
   [[(0,[z0,z808,z1,z2,z3,z4])],[(0,[z1,z113,z3,z248,z4,z6])],[(0,[z0,z1,z2,z3,z4,z65])],[(0,[z0,z1,z809,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z810]),(0,[z0,z1,z2,z811,z4,z6]),(0,[z59,z1,z162,z3,z4,z15])],[(0,[z0,z74,z1,z2,z3,z4]),(0,[z0,z2,z3,z173,z724,z6])],[(0,[z812,z0,z1,z2,z3,z4]),(0,[z58,z0,z1,z587,z4,z6]),(0,[z0,z1,z3,z292,z210,z6]),(0,[z241,z1,z3,z4,z103,z6])],[(0,[z0,z1,z2,z3,z4,z813]),(0,[z814,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z815]),(0,[z0,z1,z2,z3,z4,z314]),(0,[z0,z1,z816,z3,z4,z6]),(0,[z0,z1,z2,z3,z315,z4])]],
   [[(0,[z0,z1,z2,z3,z4,z817]),(0,[z0,z1,z818,z3,z4,z6]),(0,[z0,z1,z2,z819,z3,z4]),(1,[z0,z2,z3,z4,z743]),(0,[z0,z1,z3,z4,z6,z710]),(0,[z204,z442,z2,z3,z4,z6])],[(0,[z0,z1,z93,z3,z4,z6]),(0,[z0,z1,z72,z3,z4,z22]),(0,[z0,z539,z2,z3,z4,z151]),(0,[z45,z0,z1,z3,z777,z6]),(0,[z820,z0,z1,z2,z3,z4]),(0,[z239,z1,z2,z3,z4,z15])],[(0,[z1,z44,z50,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z322]),(0,[z318,z234,z0,z2,z114,z6]),(0,[z0,z122,z688,z2,z3,z4]),(0,[z16,z1,z2,z4,z40,z103])],[(0,[z0,z1,z2,z3,z4,z821]),(0,[z131,z1,z75,z3,z4,z6]),(0,[z0,z822,z2,z3,z4,z6]),(0,[z30,z631,z1,z3,z4,z6]),(0,[z204,z0,z2,z101,z4,z6]),(0,[z0,z135,z2,z3,z4,z160])],[(0,[z0,z1,z823,z3,z4,z6]),(0,[z14,z0,z1,z187,z3,z4]),(0,[z336,z1,z3,z4,z46,z6])],[(0,[z99,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z824,z6]),(0,[z0,z78,z79,z3,z4,z88]),(0,[z0,z1,z825,z3,z4,z6]),(0,[z0,z1,z2,z85,z201,z6]),(0,[z0,z1,z826,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z827])],[(0,[z1,z2,z3,z4,z103,z6]),(0,[z8,z0,z1,z72,z3,z4]),(0,[z45,z0,z1,z3,z46,z205])],[(0,[z828,z1,z2,z3,z4,z6]),(0,[z0,z1,z829,z3,z4,z6]),(0,[z1,z2,z50,z3,z4,z195]),(0,[z67,z0,z2,z101,z85,z6]),(0,[z0,z1,z42,z4,z638,z6])]],
   [[(0,[z0,z1,z42,z4,z641,z6]),(0,[z204,z0,z2,z3,z4,z375])],[(0,[z128,z41,z2,z3,z4,z6]),(0,[z32,z429,z33,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z830]),(0,[z0,z1,z2,z4,z831,z6])],[(0,[z0,z1,z235,z2,z4,z722]),(0,[z8,z0,z2,z3,z377,z4]),(0,[z0,z1,z2,z832,z4,z6]),(0,[z163,z394,z0,z1,z3,z4])],[(0,[z833,z0,z1,z2,z4,z6]),(0,[z0,z834,z1,z2,z3,z4]),(0,[z1,z148,z50,z3,z4,z6]),(0,[z67,z0,z2,z537,z3,z6]),(0,[z835,z0,z1,z2,z3,z4]),(0,[z0,z122,z141,z2,z3,z4]),(0,[z117,z0,z1,z2,z831,z6]),(1,[z0,z1,z2,z3,z731])],[(0,[z0,z279,z1,z3,z4,z417]),(0,[z0,z1,z2,z3,z4,z836]),(0,[z761,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z837]),(0,[z146,z1,z2,z3,z315,z4]),(0,[z0,z59,z1,z3,z4,z516]),(0,[z0,z1,z3,z832,z4,z6]),(0,[z0,z1,z3,z4,z653,z168]),(0,[z0,z1,z2,z3,z4,z124])],[(0,[z204,z0,z2,z68,z4,z6]),(0,[z1,z2,z3,z4,z6,z838]),(0,[z0,z2,z3,z4,z151,z743]),(0,[z0,z1,z3,z4,z839,z6])],[(0,[z1,z628,z75,z3,z4,z6]),(0,[z840,z1,z2,z3,z4,z6]),(0,[z841,z1,z2,z3,z4,z6]),(0,[z16,z0,z1,z3,z4,z197])],[(0,[z842,z0,z1,z2,z3,z4]),(0,[z843,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z844]),(0,[z0,z1,z2,z3,z4,z845]),(0,[z16,z0,z1,z2,z121,z4])]],
   [[(0,[z0,z1,z331,z3,z4,z55]),(0,[z0,z1,z2,z3,z4,z846]),(0,[z847,z0,z1,z2,z3,z4]),(0,[z67,z523,z0,z2,z3,z6]),(0,[z163,z442,z1,z2,z3,z4])],[(0,[z0,z1,z848,z3,z4,z6]),(0,[z0,z1,z2,z4,z849,z6]),(0,[z0,z52,z1,z3,z4,z195]),(0,[z0,z1,z850,z3,z4,z6]),(0,[z58,z0,z1,z626,z4,z6])],[(0,[z0,z1,z851,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z852]),(0,[z239,z59,z1,z3,z4,z15])],[(0,[z1,z158,z75,z3,z4,z6]),(0,[z90,z1,z148,z3,z4,z6]),(0,[z853,z0,z1,z2,z3,z4]),(0,[z0,z96,z1,z113,z3,z4]),(0,[z117,z0,z2,z139,z86,z6])],[(0,[z0,z1,z2,z3,z4,z854])],[(0,[z0,z1,z2,z3,z4,z855]),(0,[z0,z1,z2,z3,z856,z6]),(0,[z0,z1,z2,z3,z4,z63])],[(0,[z159,z0,z1,z2,z3,z4])],[(0,[z1,z2,z3,z248,z4,z6]),(0,[z1,z2,z162,z3,z4,z6]),(0,[z1,z2,z3,z4,z736,z22]),(0,[z1,z2,z729,z68,z4,z6]),(0,[z36,z0,z1,z2,z3,z125])]],
   [[(0,[z70,z2,z33,z3,z4,z6]),(0,[z0,z857,z1,z2,z3,z4]),(0,[z90,z610,z1,z2,z4,z6]),(0,[z1,z411,z42,z3,z4,z6]),(0,[z0,z443,z2,z3,z4,z151]),(0,[z858,z1,z2,z3,z4,z6]),(0,[z14,z0,z1,z3,z4,z710]),(0,[z1,z2,z859,z3,z4,z6])],[(0,[z0,z1,z148,z3,z4,z149]),(0,[z0,z1,z2,z3,z860,z6]),(0,[z0,z1,z2,z4,z861,z6]),(0,[z862,z0,z1,z3,z4,z6]),(0,[z1,z2,z500,z3,z4,z39]),(0,[z863,z0,z1,z2,z3,z4]),(0,[z14,z0,z1,z3,z4,z624])],[(0,[z0,z864,z1,z3,z4,z6]),(0,[z0,z441,z2,z3,z4,z151]),(0,[z0,z1,z2,z3,z4,z865]),(0,[z866,z1,z2,z3,z4,z6])],[(0,[z318,z0,z1,z2,z68,z6]),(0,[z867,z1,z2,z3,z4,z6]),(0,[z2,z3,z4,z616,z139,z6])],[(0,[z0,z1,z2,z3,z4,z868]),(0,[z1,z2,z3,z4,z869,z6]),(0,[z0,z1,z2,z3,z4,z870])],[(0,[z32,z608,z2,z3,z4,z6]),(0,[z871,z0,z1,z2,z3,z4]),(0,[z0,z1,z872,z3,z4,z6]),(0,[z0,z873,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z874]),(0,[z45,z0,z1,z3,z46,z6]),(0,[z0,z1,z2,z17,z4,z787])],[(0,[z0,z875,z1,z2,z3,z4]),(0,[z525,z1,z2,z3,z4,z193]),(0,[z0,z2,z3,z4,z724,z6])],[(0,[z0,z52,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z876]),(0,[z0,z1,z2,z3,z4,z877]),(0,[z0,z1,z2,z3,z4,z878]),(0,[z0,z1,z2,z3,z4,z879]),(0,[z880,z1,z2,z3,z4,z6])]],
   [[(0,[z0,z279,z1,z3,z4,z6]),(0,[z14,z1,z75,z3,z4,z193]),(0,[z0,z1,z2,z4,z40,z787])],[(0,[z298,z1,z75,z3,z4,z6]),(0,[z30,z1,z555,z3,z4,z6]),(0,[z1,z79,z411,z3,z4,z6])],[(0,[z0,z1,z2,z3,z881,z6]),(0,[z0,z1,z2,z3,z4,z882]),(0,[z0,z1,z2,z3,z883,z6]),(0,[z394,z442,z1,z3,z4,z6])],[(0,[z67,z0,z2,z3,z380,z6]),(0,[z0,z1,z2,z3,z4,z884]),(0,[z885,z1,z2,z3,z4,z6])],[(0,[z0,z1,z80,z3,z172,z6]),(0,[z0,z1,z2,z3,z4,z886]),(0,[z887,z1,z2,z3,z4,z6])],[],[(0,[z568,z1,z2,z3,z164,z6]),(0,[z0,z1,z259,z331,z4,z6]),(0,[z0,z1,z2,z3,z888,z6]),(0,[z0,z1,z889,z3,z4,z6]),(0,[z1,z2,z3,z4,z890,z6])],[]],
   [[(0,[z0,z170,z2,z3,z293,z6]),(0,[z0,z1,z891,z3,z4,z6]),(0,[z1,z3,z4,z103,z197,z6]),(0,[z0,z1,z2,z3,z126,z9])],[(1,[z761,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z892]),(0,[z1,z2,z3,z82,z611,z6]),(0,[z347,z1,z2,z3,z4,z322]),(0,[z57,z0,z3,z627,z4,z6])],[(0,[z32,z2,z33,z3,z4,z417]),(0,[z215,z1,z2,z3,z4,z20]),(0,[z0,z893,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z894]),(0,[z895,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z896,z6]),(0,[z897,z0,z1,z2,z3,z4]),(0,[z394,z0,z1,z3,z4,z375])],[(0,[z0,z1,z3,z4,z898,z6]),(0,[z1,z2,z3,z4,z899,z6])],[(0,[z828,z2,z33,z3,z4,z6]),(0,[z30,z281,z1,z3,z4,z6]),(0,[z0,z1,z900,z3,z4,z6]),(0,[z0,z78,z79,z3,z4,z6]),(0,[z1,z2,z901,z3,z4,z6]),(0,[z902,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z4,z903,z6]),(0,[z399,z31,z1,z3,z4,z6]),(0,[z57,z728,z0,z3,z4,z6]),(0,[z96,z1,z2,z3,z248,z4]),(0,[z0,z1,z113,z3,z172,z6]),(0,[z904,z0,z1,z2,z68,z4])],[(0,[z905,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z112]),(0,[z14,z1,z162,z3,z4,z6]),(0,[z394,z0,z3,z4,z139,z6]),(0,[z1,z2,z3,z4,z906,z6])],[(0,[z159,z92,z1,z2,z3,z164]),(1,[z1,z2,z3,z4,z736]),(0,[z318,z0,z1,z2,z85,z6]),(0,[z0,z170,z2,z3,z173,z7])]],
   [[(0,[z0,z1,z2,z3,z4,z907]),(0,[z1,z75,z3,z4,z295,z6]),(0,[z0,z1,z2,z3,z908,z4]),(0,[z909,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z910]),(1,[z0,z1,z2,z4,z787])],[(0,[z0,z1,z911,z3,z4,z6]),(1,[z0,z2,z912,z4,z6])],[(0,[z0,z1,z913,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z914]),(0,[z0,z2,z101,z912,z4,z6]),(0,[z0,z2,z3,z4,z743,z160]),(0,[z0,z1,z915,z2,z3,z4]),(0,[z916,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z917]),(0,[z0,z2,z912,z114,z4,z6]),(0,[z258,z1,z2,z3,z4,z39]),(0,[z0,z1,z2,z3,z777,z6]),(0,[z0,z1,z2,z3,z4,z918]),(0,[z0,z2,z3,z4,z919,z6])],[(0,[z215,z1,z2,z3,z4,z664]),(0,[z92,z1,z2,z3,z164,z6]),(0,[z14,z0,z1,z3,z4,z452]),(0,[z0,z1,z920,z3,z4,z6]),(0,[z0,z1,z2,z921,z68,z4])],[(0,[z1,z2,z50,z506,z4,z6]),(0,[z0,z1,z2,z922,z4,z6]),(0,[z14,z0,z1,z3,z4,z280]),(0,[z318,z0,z1,z2,z86,z6])],[(0,[z0,z1,z2,z3,z4,z923]),(0,[z0,z1,z2,z3,z4,z924]),(0,[z925,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z926,z4,z6])],[(0,[z1,z2,z3,z4,z6,z927]),(0,[z0,z1,z928,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z710])]],
   [[(0,[z369,z0,z31,z1,z3,z4]),(0,[z0,z929,z2,z3,z4,z6]),(0,[z58,z0,z1,z331,z4,z6]),(0,[z0,z1,z2,z3,z4,z930])],[(0,[z200,z1,z148,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z931]),(0,[z51,z1,z2,z50,z4,z6]),(0,[z0,z1,z331,z3,z4,z195]),(0,[z0,z932,z1,z2,z3,z4])],[(0,[z0,z933,z1,z3,z4,z6]),(0,[z32,z828,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z934]),(0,[z0,z1,z2,z831,z86,z6])],[(0,[z0,z1,z935,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z936]),(0,[z0,z1,z2,z3,z937,z6]),(0,[z1,z2,z3,z938,z4,z6])],[(0,[z0,z1,z148,z3,z4,z107]),(0,[z0,z939,z1,z2,z3,z4]),(0,[z0,z326,z2,z3,z4,z160]),(0,[z36,z239,z1,z2,z3,z4]),(0,[z204,z394,z0,z3,z4,z6])],[(0,[z32,z2,z33,z3,z4,z6]),(0,[z0,z1,z940,z3,z4,z6]),(0,[z234,z0,z2,z114,z4,z6]),(0,[z67,z0,z2,z3,z724,z6]),(0,[z0,z59,z1,z3,z4,z15]),(0,[z117,z0,z1,z2,z86,z6])],[(0,[z0,z941,z1,z2,z3,z4]),(0,[z1,z75,z3,z4,z494,z6]),(0,[z8,z0,z2,z3,z602,z4]),(0,[z0,z942,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z943]),(0,[z0,z1,z2,z3,z4,z944]),(0,[z945,z1,z2,z3,z4,z6]),(0,[z0,z1,z946,z3,z4,z6]),(0,[z58,z336,z1,z3,z4,z6]),(0,[z0,z1,z947,z3,z4,z6])],[(0,[z318,z0,z1,z80,z3,z6]),(0,[z0,z1,z2,z3,z4,z205]),(0,[z117,z0,z1,z2,z375,z86]),(0,[z163,z1,z2,z3,z4,z616])],[(0,[z30,z1,z2,z3,z4,z314]),(0,[z0,z1,z261,z3,z603,z6]),(0,[z1,z2,z411,z3,z4,z88]),(0,[z0,z2,z3,z912,z4,z6]),(0,[z0,z948,z1,z3,z4,z6])],[(0,[z0,z1,z949,z3,z4,z6]),(0,[z37,z1,z2,z3,z4,z492])],[(0,[z0,z1,z2,z3,z4,z950]),(0,[z1,z2,z50,z3,z4,z417]),(0,[z0,z1,z951,z2,z3,z6]),(0,[z58,z1,z411,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z952]),(0,[z0,z1,z2,z3,z4,z953])],[(0,[z475,z1,z75,z3,z4,z6]),(0,[z0,z31,z1,z3,z4,z227]),(0,[z30,z31,z1,z3,z4,z227]),(0,[z0,z2,z3,z173,z629,z6])],[(0,[z58,z0,z1,z132,z4,z6]),(0,[z0,z1,z2,z3,z954,z6]),(0,[z0,z1,z2,z3,z4,z955]),(0,[z0,z1,z2,z17,z645,z4]),(0,[z0,z1,z42,z3,z4,z39])],[(0,[z0,z1,z3,z956,z4,z6]),(0,[z37,z1,z2,z3,z4,z193]),(0,[z78,z79,z411,z3,z4,z6]),(0,[z1,z2,z3,z957,z4,z6])]],
   [[(0,[z0,z1,z331,z3,z4,z6]),(0,[z0,z1,z235,z42,z4,z6]),(0,[z90,z1,z331,z3,z4,z6]),(0,[z51,z1,z2,z500,z4,z6]),(0,[z958,z1,z2,z3,z4,z6]),(0,[z0,z1,z3,z777,z46,z6]),(0,[z0,z59,z1,z3,z4,z710]),(0,[z0,z1,z2,z3,z831,z6])],[(0,[z0,z1,z2,z3,z4,z227]),(0,[z8,z0,z2,z307,z3,z4]),(0,[z37,z1,z72,z3,z4,z193]),(0,[z234,z0,z96,z2,z114,z4]),(0,[z1,z80,z3,z248,z4,z6]),(0,[z0,z1,z2,z3,z125,z341])],[(0,[z0,z1,z2,z3,z4,z959]),(0,[z336,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z960,z6]),(0,[z0,z1,z2,z3,z4,z195]),(0,[z0,z1,z93,z3,z4,z149]),(0,[z216,z0,z2,z3,z4,z160]),(0,[z0,z1,z2,z3,z4,z961]),(0,[z728,z0,z2,z3,z4,z6]),(0,[z0,z122,z2,z3,z4,z374])],[(0,[z962,z0,z1,z2,z4,z6])],[(0,[z0,z2,z3,z4,z963,z6]),(0,[z0,z1,z2,z3,z964,z6]),(1,[z0,z2,z3,z724,z6])],[(0,[z0,z1,z965,z3,z4,z6]),(0,[z0,z966,z1,z2,z3,z4]),(0,[z1,z2,z967,z3,z4,z6]),(0,[z968,z1,z2,z3,z4,z6]),(0,[z0,z969,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z970]),(0,[z1,z2,z50,z741,z4,z6]),(0,[z0,z96,z1,z2,z3,z172]),(0,[z0,z1,z2,z3,z4,z971]),(0,[z0,z1,z2,z3,z512,z9]),(0,[z0,z972,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z973]),(0,[z0,z761,z1,z3,z4,z6]),(0,[z31,z761,z1,z3,z4,z6]),(0,[z974,z1,z2,z3,z4,z6]),(0,[z0,z170,z2,z3,z444,z173])]],
   [[(0,[z36,z0,z1,z2,z3,z636])],[(0,[z0,z2,z3,z4,z975,z6]),(0,[z0,z59,z1,z3,z4,z243]),(0,[z37,z1,z2,z229,z3,z4]),(0,[z0,z1,z113,z3,z315,z4]),(0,[z0,z976,z1,z2,z3,z4]),(0,[z0,z450,z1,z3,z4,z15])],[(0,[z0,z1,z977,z3,z4,z6]),(0,[z0,z631,z1,z3,z4,z15]),(0,[z0,z1,z2,z3,z4,z978])],[(0,[z0,z1,z2,z3,z4,z979]),(0,[z0,z1,z2,z3,z4,z980]),(0,[z0,z1,z2,z3,z4,z981]),(0,[z347,z78,z79,z3,z4,z6]),(0,[z0,z1,z3,z4,z982,z6]),(0,[z0,z1,z2,z3,z4,z277]),(0,[z36,z0,z1,z2,z3,z18])],[(1,[z828,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z280]),(0,[z761,z1,z75,z3,z4,z6]),(0,[z16,z0,z1,z2,z4,z690]),(0,[z300,z0,z1,z2,z3,z125]),(0,[z0,z1,z42,z3,z4,z322]),(0,[z983,z1,z2,z3,z4,z6]),(0,[z984,z1,z2,z3,z4,z6])],[(0,[z985,z0,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z736]),(0,[z0,z170,z2,z3,z173,z63]),(0,[z986,z1,z2,z3,z4,z6]),(0,[z987,z0,z1,z3,z4,z6]),(0,[z0,z988,z1,z3,z4,z6])],[(0,[z505,z1,z75,z3,z4,z6]),(0,[z0,z1,z72,z3,z4,z280]),(0,[z92,z1,z2,z3,z625,z6]),(0,[z0,z1,z2,z989,z4,z6]),(0,[z58,z0,z1,z3,z4,z39]),(0,[z1,z2,z990,z3,z4,z6])],[(0,[z0,z991,z1,z3,z4,z6])]],
   [[(0,[z230,z31,z1,z3,z4,z6]),(0,[z347,z1,z2,z3,z4,z88]),(0,[z0,z1,z2,z85,z68,z6]),(0,[z992,z1,z2,z3,z4,z6]),(1,[z0,z1,z832,z4,z6])],[(0,[z0,z1,z993,z3,z4,z6]),(0,[z92,z1,z2,z3,z314,z164]),(0,[z0,z1,z994,z3,z4,z6]),(0,[z8,z0,z181,z2,z3,z4]),(0,[z45,z0,z1,z3,z412,z6]),(0,[z0,z1,z2,z3,z4,z995])],[(0,[z0,z1,z2,z3,z4,z996]),(0,[z0,z1,z72,z3,z4,z6]),(0,[z1,z2,z75,z3,z4,z314]),(0,[z997,z1,z2,z3,z4,z6]),(0,[z998,z1,z2,z3,z4,z6]),(0,[z0,z1,z259,z832,z4,z6]),(0,[z484,z0,z1,z3,z4,z168]),(0,[z0,z1,z999,z3,z4,z6])],[(0,[z0,z1,z1000,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z743])],[(0,[z234,z0,z2,z172,z114,z6]),(0,[z0,z1,z42,z832,z4,z6])],[(0,[z0,z1,z429,z3,z4,z417]),(0,[z0,z1,z2,z3,z4,z1001]),(0,[z0,z2,z3,z4,z1002,z6]),(0,[z0,z1,z42,z217,z4,z6]),(0,[z442,z2,z3,z4,z139,z6]),(0,[z1003,z1,z2,z3,z4,z6])],[(0,[z0,z1004,z2,z3,z4,z6]),(0,[z1005,z1,z2,z3,z4,z6])],[(0,[z1006,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1007]),(0,[z1008,z0,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1009])]],
   [[(0,[z362,z1,z2,z3,z4,z193]),(0,[z0,z1,z1010,z3,z4,z6])],[(0,[z568,z0,z1,z3,z46,z6]),(0,[z0,z1,z2,z1011,z4,z6])],[(0,[z0,z1,z2,z1012,z4,z6]),(0,[z318,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z1013]),(0,[z204,z163,z0,z2,z3,z4]),(0,[z0,z1,z3,z4,z1014,z6]),(0,[z16,z0,z1,z2,z4,z40])],[(0,[z0,z1,z2,z3,z4,z55]),(0,[z51,z1,z2,z741,z4,z6]),(0,[z867,z1,z2,z68,z4,z6]),(0,[z0,z1,z2,z3,z4,z1015])],[(0,[z1,z429,z33,z3,z4,z6]),(0,[z58,z0,z1,z3,z4,z322]),(0,[z0,z1,z519,z3,z4,z168])],[(0,[z146,z1,z2,z3,z4,z6]),(0,[z1016,z0,z1,z2,z3,z4]),(0,[z215,z1,z2,z3,z4,z562]),(0,[z0,z2,z3,z4,z375,z139])],[(0,[z32,z279,z33,z3,z4,z6]),(0,[z0,z1,z2,z1017,z3,z4]),(0,[z0,z1,z2,z3,z4,z1018])],[(0,[z0,z241,z1,z3,z4,z6]),(0,[z16,z289,z1,z2,z4,z40])]],
   [[(0,[z0,z1,z2,z3,z4,z1019]),(0,[z1020,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1021]),(0,[z0,z1,z2,z3,z1022,z4]),(0,[z0,z1,z2,z3,z4,z1023]),(0,[z0,z1,z3,z4,z1024,z6]),(0,[z1,z2,z17,z3,z4,z103])],[(0,[z1,z2,z411,z3,z4,z6])],[(0,[z0,z1,z2,z3,z1025,z6]),(0,[z1,z2,z3,z4,z6,z1026])],[(0,[z0,z1,z1027,z3,z4,z6]),(0,[z1,z2,z50,z3,z4,z20]),(0,[z0,z1,z2,z3,z4,z1028]),(0,[z0,z1,z2,z3,z4,z1029]),(0,[z1030,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z126,z532])],[(0,[z0,z1031,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1032]),(0,[z58,z0,z1,z832,z4,z6]),(0,[z45,z0,z445,z1,z3,z46]),(0,[z0,z1,z17,z3,z4,z197])],[(0,[z1,z235,z2,z50,z4,z6]),(0,[z239,z1,z2,z3,z126,z4])],[(0,[z285,z1,z75,z3,z4,z6]),(0,[z556,z1,z75,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1033]),(0,[z0,z1,z93,z3,z4,z107]),(0,[z0,z1,z2,z17,z4,z591]),(0,[z1034,z0,z2,z3,z4,z6])],[(0,[z239,z1,z2,z3,z4,z6])]],
   [[(0,[z110,z0,z1,z2,z4,z6]),(0,[z488,z31,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1035]),(0,[z1036,z0,z1,z2,z3,z4])],[(0,[z0,z1,z429,z3,z4,z6]),(0,[z90,z1,z429,z3,z4,z6]),(0,[z90,z1,z2,z489,z4,z6]),(0,[z0,z1,z1037,z2,z4,z6]),(0,[z0,z1,z2,z4,z1038,z6]),(0,[z0,z1,z1039,z3,z4,z6]),(0,[z1,z2,z3,z4,z1040,z6])],[(0,[z226,z1,z75,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1041])],[(0,[z0,z1,z2,z3,z4,z1042]),(0,[z659,z1,z75,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1043]),(0,[z0,z1,z2,z1044,z4,z6]),(0,[z0,z1,z2,z3,z4,z1045]),(0,[z117,z394,z0,z1,z86,z6])],[(0,[z32,z246,z2,z33,z3,z4]),(0,[z0,z1,z1046,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z88]),(0,[z904,z0,z1,z2,z3,z4])],[(0,[z57,z290,z0,z3,z4,z6])],[(0,[z0,z1,z75,z3,z4,z112]),(0,[z442,z1,z2,z3,z4,z6]),(0,[z1047,z1,z2,z3,z4,z6]),(0,[z99,z1,z2,z3,z4,z124]),(0,[z0,z1,z2,z3,z731,z6])],[(0,[z0,z1,z2,z3,z444,z4]),(0,[z0,z2,z3,z724,z380,z6])]],
   [[(0,[z32,z199,z2,z33,z3,z4]),(0,[z30,z199,z1,z2,z3,z4]),(0,[z204,z0,z2,z114,z4,z6]),(0,[z0,z1,z2,z3,z4,z1048])],[(0,[z239,z1,z2,z3,z4,z168]),(0,[z117,z442,z1,z2,z86,z6]),(0,[z117,z163,z0,z1,z2,z86])],[(0,[z0,z828,z2,z3,z4,z6]),(0,[z1,z2,z3,z315,z248,z4]),(0,[z0,z1049,z1,z2,z3,z4])],[(0,[z0,z1,z2,z1050,z4,z6]),(0,[z1,z235,z2,z500,z4,z6]),(0,[z215,z1,z2,z3,z4,z22]),(0,[z0,z1,z2,z921,z3,z4]),(0,[z0,z1,z334,z3,z4,z168])],[(0,[z0,z1,z2,z3,z4,z1051]),(0,[z0,z1,z2,z3,z4,z1052]),(0,[z234,z0,z2,z912,z4,z6]),(0,[z0,z1,z2,z3,z126,z308])],[(0,[z92,z1,z2,z3,z164,z149]),(0,[z0,z1,z2,z3,z4,z1053]),(0,[z1054,z1,z2,z3,z4,z6])],[(0,[z0,z78,z349,z3,z4,z6]),(0,[z1055,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z125,z731])],[(0,[z347,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1056]),(0,[z37,z1,z2,z3,z4,z274]),(0,[z239,z122,z1,z2,z3,z4])]],
   [[(0,[z1057,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z1058]),(0,[z0,z1,z2,z3,z4,z1059]),(0,[z0,z1,z3,z4,z197,z6]),(0,[z0,z445,z1,z2,z3,z4])],[(0,[z30,z31,z1,z3,z4,z617]),(0,[z1060,z1,z2,z3,z4,z6]),(0,[z1,z2,z1061,z3,z4,z6])],[(0,[z128,z1,z429,z3,z4,z6]),(0,[z239,z1,z2,z3,z4,z20]),(0,[z1,z2,z50,z3,z4,z107]),(0,[z92,z1,z2,z3,z860,z6]),(0,[z0,z1,z2,z3,z4,z1062]),(0,[z0,z2,z3,z4,z139,z6])],[(0,[z0,z1,z2,z3,z4,z1063]),(0,[z0,z1,z2,z3,z4,z1064]),(0,[z0,z1,z2,z4,z1065,z6]),(0,[z16,z1,z2,z3,z4,z103]),(0,[z0,z1,z2,z3,z731,z4])],[(0,[z1,z2,z3,z4,z616,z6]),(0,[z563,z1,z2,z3,z4,z193]),(0,[z0,z1,z2,z3,z4,z1066])],[(0,[z0,z1,z1067,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z617]),(0,[z0,z1,z1068,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z1069]),(0,[z0,z1070,z1,z2,z3,z4]),(0,[z14,z0,z1,z3,z4,z168]),(0,[z1,z162,z3,z4,z15,z6])],[(0,[z0,z1,z2,z3,z4,z417]),(0,[z90,z1,z2,z3,z4,z417]),(0,[z1,z2,z50,z4,z690,z6]),(0,[z0,z1071,z1,z3,z4,z6]),(0,[z442,z1,z3,z4,z12,z6])]],
   [[(0,[z30,z1,z551,z3,z4,z6]),(0,[z1,z2,z3,z4,z6,z1072]),(0,[z0,z1,z401,z3,z4,z168]),(0,[z45,z99,z1,z3,z46,z6]),(0,[z672,z0,z1,z2,z3,z125])],[(0,[z240,z1,z2,z3,z4,z22]),(0,[z1073,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1074]),(0,[z0,z2,z101,z68,z4,z6]),(0,[z1075,z1,z2,z3,z4,z6])],[(0,[z0,z1,z1076,z3,z4,z6]),(0,[z0,z1,z2,z1077,z4,z6]),(0,[z0,z1,z2,z3,z4,z1078]),(0,[z1079,z1,z2,z3,z4,z6])],[(0,[z128,z828,z2,z3,z4,z6]),(0,[z1,z44,z3,z4,z193,z6]),(0,[z0,z1,z80,z3,z315,z4]),(0,[z14,z0,z1,z3,z4,z492])],[(0,[z0,z1,z2,z3,z4,z1080]),(0,[z0,z1,z2,z3,z126,z390]),(0,[z0,z1,z2,z912,z4,z6]),(0,[z0,z1,z2,z3,z1081,z6]),(0,[z0,z1,z2,z3,z4,z1082]),(0,[z67,z0,z2,z214,z380,z6]),(0,[z0,z1083,z1,z3,z4,z6]),(0,[z45,z0,z1,z3,z112,z46]),(0,[z394,z1,z3,z4,z616,z6])],[(0,[z0,z1084,z1,z2,z3,z4]),(0,[z58,z0,z1,z330,z4,z6]),(0,[z90,z1,z2,z3,z4,z195]),(0,[z0,z1,z2,z3,z4,z1085]),(0,[z16,z0,z1,z4,z40,z197])],[(0,[z0,z1,z2,z3,z4,z1086])],[(0,[z0,z1,z3,z4,z1087,z6]),(0,[z0,z96,z1,z2,z3,z4])]],
   [[(0,[z0,z1,z2,z3,z1088,z6]),(0,[z234,z0,z113,z114,z4,z6]),(0,[z1,z2,z1089,z3,z4,z6])],[(0,[z0,z1,z2,z3,z1090,z4]),(0,[z0,z1,z75,z3,z4,z227]),(0,[z0,z1,z2,z741,z4,z6]),(0,[z1,z2,z267,z3,z4,z22]),(0,[z0,z1,z2,z3,z4,z1091]),(0,[z1092,z1,z2,z3,z4,z6]),(0,[z0,z1,z3,z4,z1093,z6]),(0,[z0,z59,z1,z508,z3,z4])],[(0,[z0,z1,z2,z3,z4,z1094]),(0,[z30,z761,z1,z3,z4,z6]),(0,[z0,z122,z321,z2,z3,z4]),(0,[z0,z1,z2,z1095,z4,z6])],[(0,[z1096,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z1097]),(0,[z30,z31,z1,z3,z4,z280]),(0,[z592,z1,z2,z3,z4,z22]),(0,[z0,z78,z79,z3,z4,z322]),(0,[z728,z0,z79,z3,z4,z6]),(0,[z0,z170,z2,z3,z173,z277]),(0,[z0,z1,z42,z3,z4,z205])],[(0,[z1098,z0,z1,z3,z4,z6]),(0,[z0,z1099,z1,z3,z4,z6])],[(0,[z90,z1,z2,z576,z4,z6]),(0,[z37,z64,z1,z2,z3,z4]),(0,[z0,z1,z3,z4,z1100,z6]),(0,[z0,z1,z2,z3,z4,z1101])],[(0,[z0,z1,z235,z2,z4,z6]),(0,[z1,z2,z50,z4,z47,z6]),(0,[z36,z0,z1,z72,z3,z4])],[(0,[z0,z1,z2,z3,z4,z1102]),(0,[z30,z31,z1,z3,z4,z6]),(0,[z258,z1,z2,z3,z4,z6]),(0,[z1,z148,z3,z4,z164,z6]),(0,[z258,z1,z259,z42,z4,z6])]],
   [[(0,[z0,z1,z1103,z3,z4,z6]),(0,[z1,z2,z3,z4,z291,z22]),(0,[z0,z1,z2,z3,z4,z1104]),(0,[z0,z122,z1,z72,z3,z4]),(0,[z1105,z1,z2,z3,z4,z6])],[(0,[z14,z0,z1,z3,z4,z664]),(0,[z1,z2,z1106,z3,z4,z6])],[(0,[z0,z1107,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z749]),(0,[z1,z2,z3,z248,z172,z6])],[(0,[z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1108]),(0,[z0,z1,z1109,z3,z4,z6]),(0,[z0,z1,z72,z3,z126,z4]),(0,[z1,z2,z3,z4,z193,z736]),(0,[z0,z1,z259,z42,z4,z6]),(0,[z58,z1,z500,z3,z4,z6]),(0,[z1,z3,z4,z616,z12,z6])],[(0,[z146,z96,z1,z2,z3,z4]),(0,[z0,z147,z2,z912,z4,z6]),(0,[z336,z1,z42,z3,z4,z6])],[],[(0,[z0,z1,z2,z1110,z4,z6]),(1,[z728,z0,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z1111]),(0,[z1,z386,z75,z3,z4,z6]),(0,[z1,z2,z3,z4,z1112,z6]),(0,[z1113,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z1114,z6])]],
   [[(0,[z0,z1,z1115,z3,z4,z6]),(0,[z1,z2,z3,z860,z164,z6]),(0,[z318,z234,z0,z2,z3,z6])],[(0,[z0,z1,z2,z3,z4,z1116]),(0,[z92,z1,z2,z3,z164,z107]),(0,[z37,z1,z44,z3,z4,z193]),(0,[z0,z1,z994,z68,z4,z6]),(0,[z0,z1,z2,z3,z4,z787])],[(0,[z1117,z1,z2,z3,z4,z6]),(0,[z0,z1,z832,z367,z4,z6]),(0,[z0,z1,z2,z4,z787,z6]),(0,[z1118,z0,z1,z3,z4,z6])],[(0,[z290,z1,z411,z3,z4,z6]),(0,[z318,z0,z1,z113,z3,z6]),(0,[z58,z0,z1,z3,z4,z205]),(0,[z45,z336,z1,z3,z46,z6])],[(0,[z1,z2,z1119,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1120]),(0,[z1,z162,z42,z3,z4,z6]),(0,[z0,z1,z1121,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z1122]),(0,[z1123,z1,z2,z3,z4,z6])],[(0,[z0,z1,z42,z3,z4,z280]),(0,[z1,z2,z3,z741,z4,z6]),(0,[z0,z1124,z2,z3,z4,z6]),(0,[z369,z0,z78,z79,z3,z4]),(0,[z0,z147,z2,z101,z4,z6]),(0,[z0,z1,z2,z17,z4,z134])],[(0,[z41,z828,z2,z3,z4,z6]),(0,[z0,z1,z72,z3,z4,z168]),(0,[z1008,z0,z1,z68,z4,z6]),(0,[z0,z1,z2,z3,z724,z6]),(0,[z0,z59,z1,z19,z3,z4])]],
   [[(0,[z1,z2,z741,z104,z4,z6]),(0,[z0,z1,z2,z3,z4,z1125]),(0,[z0,z1,z2,z3,z4,z1126]),(0,[z1,z2,z1127,z3,z4,z6]),(0,[z1128,z0,z1,z2,z3,z4]),(0,[z0,z1,z1129,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z1130]),(0,[z0,z1,z2,z3,z4,z1131]),(0,[z0,z1,z1132,z3,z4,z6])],[(0,[z30,z31,z1,z3,z4,z20]),(0,[z0,z1,z113,z3,z4,z6]),(0,[z728,z0,z78,z3,z4,z6]),(0,[z0,z122,z2,z3,z4,z743]),(0,[z0,z1,z364,z3,z4,z15])],[(0,[z0,z1133,z1,z2,z3,z4]),(0,[z1,z75,z69,z3,z4,z6]),(0,[z99,z1,z2,z3,z4,z205])],[(0,[z0,z1,z2,z3,z4,z1134]),(0,[z92,z1,z148,z3,z164,z6]),(0,[z1,z2,z3,z4,z860,z6]),(0,[z1135,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1136]),(0,[z0,z1,z3,z4,z12,z6])],[(0,[z226,z1,z235,z75,z4,z6]),(0,[z0,z1,z1137,z3,z4,z6]),(0,[z8,z239,z1,z2,z3,z4]),(0,[z1,z2,z1138,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z20]),(0,[z215,z1,z75,z3,z4,z15]),(0,[z543,z1,z2,z3,z4,z193]),(0,[z90,z1,z2,z3,z4,z20]),(1,[z1,z2,z741,z4,z6]),(0,[z67,z0,z2,z68,z380,z6]),(0,[z0,z1,z3,z4,z15,z710]),(0,[z1139,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z1140]),(0,[z117,z0,z1,z12,z86,z6])]],
   [[(0,[z0,z1,z72,z3,z4,z193]),(0,[z0,z1,z2,z3,z1141,z4]),(0,[z1,z2,z1142,z3,z4,z6])],[(0,[z0,z1,z2,z3,z693,z9]),(0,[z0,z96,z1,z80,z3,z4])],[(0,[z0,z1,z44,z3,z4,z6]),(0,[z90,z1,z44,z3,z4,z6]),(0,[z369,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1143])],[(0,[z0,z1,z1144,z3,z4,z6]),(0,[z1,z2,z3,z4,z736,z6]),(0,[z0,z1,z2,z3,z4,z1145]),(0,[z0,z1146,z1,z2,z3,z4]),(0,[z1147,z1,z2,z3,z4,z6]),(0,[z0,z1148,z2,z3,z4,z6]),(0,[z36,z0,z1,z2,z3,z731])],[(0,[z0,z70,z79,z3,z4,z6]),(0,[z1149,z1,z2,z3,z4,z6])],[],[(0,[z0,z1,z2,z3,z1150,z6]),(0,[z58,z0,z1,z3,z4,z280]),(0,[z318,z0,z2,z101,z3,z6])],[(0,[z0,z1,z1151,z3,z4,z6]),(0,[z146,z1,z113,z3,z4,z6])]],
   [[(0,[z0,z1152,z1,z3,z4,z6]),(0,[z289,z241,z1,z3,z4,z6])],[(0,[z90,z1,z2,z649,z4,z6]),(0,[z90,z1,z2,z500,z4,z6]),(0,[z1153,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1154]),(0,[z442,z1,z2,z3,z4,z375]),(0,[z16,z0,z241,z1,z4,z40])],[(0,[z110,z226,z1,z75,z4,z6]),(0,[z1155,z0,z1,z2,z3,z4]),(0,[z1,z2,z1156,z3,z4,z6])],[(0,[z1157,z0,z1,z2,z3,z4]),(0,[z1158,z1,z2,z3,z4,z6]),(0,[z1159,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1160]),(0,[z336,z1,z2,z3,z4,z124]),(0,[z0,z1,z2,z3,z126,z646]),(0,[z16,z0,z1,z2,z4,z641])],[(0,[z0,z1,z2,z3,z4,z1161]),(0,[z215,z1,z2,z3,z4,z243]),(0,[z1162,z1,z2,z3,z4,z6]),(0,[z0,z1163,z1,z3,z4,z6]),(0,[z58,z0,z1,z367,z4,z6])],[(0,[z199,z1,z2,z75,z3,z4]),(0,[z1164,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z1165]),(0,[z67,z0,z2,z3,z604,z6])],[(0,[z0,z1166,z1,z2,z3,z4]),(0,[z51,z52,z1,z50,z4,z6]),(0,[z0,z1,z2,z3,z315,z172]),(0,[z0,z1,z71,z3,z4,z15])],[(0,[z41,z2,z3,z61,z4,z6]),(0,[z51,z1,z2,z50,z4,z55]),(0,[z0,z1,z1167,z3,z4,z6])]],
   [[(0,[z1,z2,z500,z3,z4,z6]),(0,[z234,z146,z2,z114,z4,z6]),(0,[z1168,z1,z2,z3,z4,z6]),(0,[z0,z1169,z2,z3,z4,z6]),(0,[z16,z0,z1,z2,z302,z4])],[(0,[z0,z1,z2,z214,z4,z6])],[(0,[z0,z279,z1,z3,z4,z65]),(0,[z1170,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z1171,z4])],[(0,[z362,z31,z1,z3,z4,z6]),(0,[z0,z1172,z1,z3,z4,z6]),(0,[z0,z1173,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1174]),(0,[z1175,z0,z1,z2,z3,z6])],[(0,[z90,z1,z2,z104,z4,z6]),(0,[z318,z1,z2,z3,z248,z6]),(0,[z58,z0,z1,z462,z4,z6]),(1,[z0,z1,z3,z777,z6]),(0,[z0,z1,z261,z3,z777,z6])],[(0,[z90,z1,z2,z3,z4,z107]),(0,[z0,z1,z2,z3,z4,z107]),(0,[z239,z1,z2,z3,z4,z193]),(0,[z204,z0,z2,z3,z4,z6]),(0,[z1,z2,z1176,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z1177]),(0,[z0,z1,z2,z3,z1178,z4])],[(0,[z0,z1,z2,z3,z4,z1179]),(0,[z215,z701,z1,z2,z3,z4]),(0,[z204,z2,z3,z4,z616,z6]),(0,[z1,z2,z3,z4,z616,z375])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 546) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 546).take 540) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1086).take 42) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1128)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [546, 540, 42] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 133).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 133).take 123).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [133, 123] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_nil pcend))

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

end PEqualNP.Outside.L_meta_87545

theorem PEqualNP.Outside.L_meta_87545 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132480 * 2 ^ 32 + 3907577856) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132480 * 2 ^ 32 + 3907577856) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_87545.solve