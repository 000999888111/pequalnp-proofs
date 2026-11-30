import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_91490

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
  Nat.testBit (3901286528 * 2 ^ 32 + 3901259904) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x003560eec1dadb44#64 ++ 0x08003560eec1dadb#64 ++ 0xfc7fe1ffc3ffff7e#64 ++ 0xfefc7fe1ffc3ffff#64 : BitVec 256),
   (0x0d8aae175c2d6d22#64 ++ 0x040d8aae175c2d6d#64 ++ 0xff8ffe1ffc3fffbf#64 ++ 0x6fff8ffe1ffc3fff#64 : BitVec 256),
   (0x52d31761aec63611#64 ++ 0x4252d31761aec636#64 ++ 0x7ff31fe1ffc63fdf#64 ++ 0xb77ff31fe1ffc63f#64 : BitVec 256),
   (0x3f6c1bba3778380f#64 ++ 0x213f6c1bba377838#64 ++ 0xdffc1ffe3ff838eb#64 ++ 0xbbdffc1ffe3ff838#64 : BitVec 256),
   (0xf7ffc0003bb78000#64 ++ 0xe0f7ffc0003bb780#64 ++ 0x97ffe0003fffc0f3#64 ++ 0xc397ffe0003fffc0#64 : BitVec 256),
   (0xfbfffdddc0000000#64 ++ 0x1ffbfffdddc00000#64 ++ 0x1bffffffc0000003#64 ++ 0xfc1bffffffc00000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [12, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x003560eec1dadb44 0x08003560eec1dadb 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z1 : W := mkw 0x0d8aae175c2d6d22 0x040d8aae175c2d6d 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z2 : W := mkw 0x3f6c1bba3778380f 0x213f6c1bba377838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z3 : W := mkw 0x52d31761aec63611 0x4252d31761aec636 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z4 : W := mkw 0xf7ffc0003bb78000 0xe0f7ffc0003bb780 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z5 : W := mkw 0xfbfffdddc0000000 0x1ffbfffdddc00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z6 : W := mkw 0x52d317012e862411 0x4252d317012e8624 0x17f31e003fc600d3 0x8317f31e003fc600

def z7 : W := mkw 0xf2f757e9aec63611 0x5bf2f757e9aec636 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z8 : W := mkw 0xf240110000000000 0x13f2401100000000 0x0000000000000000 0x0000000000000000

def z9 : W := mkw 0x00116044c0000000 0x0800116044c00000 0x0003e001c0000000 0x440003e001c00000

def z10 : W := mkw 0xffffdb103fb7a00b 0xe1ffffdb103fb7a0 0x97fffe003fffc0f3 0xc397fffe003fffc0

def z11 : W := mkw 0xc093e044c887c340 0xc8c093e044c887c3 0x2003e001c007c714 0x442003e001c007c7

def z12 : W := mkw 0x0082a40548054520 0x040082a405480545 0x2003e001c007c714 0x442003e001c007c7

def z13 : W := mkw 0x3feebfbf7f7d7d2f 0x253feebfbf7f7d7d 0xffffffffffffffff 0xffffffffffffffff

def z14 : W := mkw 0x058a800018250000 0x00058a8000182500 0x978fe0003c3fc0b3 0x43978fe0003c3fc0

def z15 : W := mkw 0xfffffdddd8250000 0x1ffffffdddd82500 0x9ffffffffc3fc0b3 0xff9ffffffffc3fc0

def z16 : W := mkw 0x058aa40558254520 0x04058aa405582545 0xb78fe001fc3fc7b7 0x47b78fe001fc3fc7

def z17 : W := mkw 0xfffffdddd1318000 0xbffffffdddd13180 0x9bffffffc039c023 0xfc9bffffffc039c0

def z18 : W := mkw 0xc093e445c8878000 0xdec093e445c88780 0x0003e001c007c010 0x440003e001c007c0

def z19 : W := mkw 0x0d8aae155c252422 0x040d8aae155c2524 0x1b8ffe1ffc000083 0x6d1b8ffe1ffc0000

def z20 : W := mkw 0xbb6cf99c40000000 0x1dbb6cf99c400000 0x1bfcfffe00000003 0xf81bfcfffe000000

def z21 : W := mkw 0x1240130026002001 0x0012401300260020 0x03801e003c000081 0x0103801e003c0000

def z22 : W := mkw 0x0d080a1214282802 0x000d080a12142828 0xdf8c1e1e3c3838ab 0x2bdf8c1e1e3c3838

def z23 : W := mkw 0x52d300002a860000 0x4052d300002a8600 0x17f300003fc600d3 0x8317f300003fc600

def z24 : W := mkw 0xf7ffd761bff7b611 0xe2f7ffd761bff7b6 0xffffffe1ffffffff 0xf7ffffffe1ffffff

def z25 : W := mkw 0x058a86011c252400 0x00058a86011c2524 0xff8ffe01fc3fffbf 0x67ff8ffe01fc3fff

def z26 : W := mkw 0x000002202ec63611 0x40000002202ec636 0x640000003fc63fdc 0x03640000003fc63f

def z27 : W := mkw 0xa92ce89c40000000 0x1da92ce89c400000 0x000ce01e00000000 0x48000ce01e000000

def z28 : W := mkw 0xf3ffc00000000000 0x00f3ffc000000000 0x13ffe00000000003 0xc013ffe000000000

def z29 : W := mkw 0x3b6c199800000000 0x013b6c1998000000 0x1bfc1ffe00000003 0xb81bfc1ffe000000

def z30 : W := mkw 0x3f481b103620200b 0x213f481b10362020 0x03801e003c000081 0x0103801e003c0000

def z31 : W := mkw 0xf27551c8a3928000 0xfbf27551c8a39280 0x007001e003c00040 0x90007001e003c000

def z32 : W := mkw 0xfffffdddfbb78000 0xfffffffdddfbb780 0x9fffffffffffc0f3 0xff9fffffffffffc0

def z33 : W := mkw 0x00110260aec63611 0x4000110260aec636 0x7c7301e1ffc63fde 0xb77c7301e1ffc63f

def z34 : W := mkw 0x040002021c2d6d22 0x00040002021c2d6d 0xe40000003c3fffbc 0x03e40000003c3fff

def z35 : W := mkw 0x003540aa01da9804 0x00003540aa01da98 0xdc7fe1fe03fff87a 0xfadc7fe1fe03fff8

def z36 : W := mkw 0xffffdbba3fffb80f 0xe1ffffdbba3fffb8 0xdffffffe3ffff8fb 0xfbdffffffe3ffff8

def z37 : W := mkw 0x0800199800000000 0x0108001998000000 0x08001ffe00000000 0x3808001ffe000000

def z38 : W := mkw 0xa52cc00011318000 0xa0a52cc000113180 0x800ce0000039c020 0x40800ce0000039c0

def z39 : W := mkw 0x3f6c199a1138080e 0x213f6c199a113808 0x9bfc1ffe00380023 0xb89bfc1ffe003800

def z40 : W := mkw 0x003540e881d29244 0x08003540e881d292 0x007001e003c00040 0x90007001e003c000

def z41 : W := mkw 0x326411a82350100d 0x21326411a8235010 0x007001e003c00040 0x90007001e003c000

def z42 : W := mkw 0x0011006080c21200 0x000011006080c212 0x7c7301e1c3c63f5e 0xb67c7301e1c3c63f

def z43 : W := mkw 0x52f777efefdeff55 0x4a52f777efefdeff 0xffffffffffffffff 0xffffffffffffffff

def z44 : W := mkw 0x52c217012e042411 0x4252c217012e0424 0x03801e003c000081 0x0103801e003c0000

def z45 : W := mkw 0x008206010c042400 0x00008206010c0424 0x7f831e01fc063f9f 0x277f831e01fc063f

def z46 : W := mkw 0x040002223778380f 0x2004000222377838 0xc40000003ff838e8 0x03c40000003ff838

def z47 : W := mkw 0xf27551c880000000 0x1bf27551c8800000 0x007001e000000000 0x90007001e0000000

def z48 : W := mkw 0xfbfffdddc082c340 0x1ffbfffdddc082c3 0x3bffffffc007c717 0xfc3bffffffc007c7

def z49 : W := mkw 0x0800281640084922 0x0408002816400849 0x0000001e00000000 0x080000001e000000

def z50 : W := mkw 0x08001d1100000000 0x1708001d11000000 0x00001e0000000000 0x0000001e00000000

def z51 : W := mkw 0x08003dddc0000000 0x1f08003dddc00000 0x08001fffc0000000 0x3c08001fffc00000

def z52 : W := mkw 0x0d082a1654286902 0x000d082a16542869 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z53 : W := mkw 0x3b6c19ba01581804 0x013b6c19ba015818 0xdffc1ffe03f8386b 0xbadffc1ffe03f838

def z54 : W := mkw 0xff7d5bfab778380f 0x3bff7d5bfab77838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z55 : W := mkw 0xc093c00008878000 0xc0c093c000088780 0x0003e0000007c010 0x400003e0000007c0

def z56 : W := mkw 0x003562eeefdeff55 0x48003562eeefdeff 0xfc7fe1fffffffffe 0xfffc7fe1ffffffff

def z57 : W := mkw 0x05bfc00019b78000 0x0005bfc00019b780 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z58 : W := mkw 0xfbffffffefdeff55 0x5ffbffffffefdeff 0xffffffffffffffff 0xffffffffffffffff

def z59 : W := mkw 0x08000a1204082802 0x0008000a12040828 0x48001e1e00003808 0x2848001e1e000038

def z60 : W := mkw 0xfbcabd1540000000 0x17fbcabd15400000 0x1b8ffe1fc0000003 0x6c1b8ffe1fc00000

def z61 : W := mkw 0x327551e8a3d2924d 0x29327551e8a3d292 0x007001e003c00040 0x90007001e003c000

def z62 : W := mkw 0x0000002201dadb44 0x000000002201dadb 0xe400000003ffff7c 0x02e400000003ffff

def z63 : W := mkw 0xffffff77ffffff33 0xe6ffffff77ffffff 0xffffffffffffffff 0xffffffffffffffff

def z64 : W := mkw 0xf7ffd3203ff7b001 0xe0f7ffd3203ff7b0 0xdfffffe03ffff8fb 0xf3dfffffe03ffff8

def z65 : W := mkw 0x292c089800000000 0x01292c0898000000 0x000c001e00000000 0x08000c001e000000

def z66 : W := mkw 0x0011000000820000 0x0000110000008200 0x1473000003c60052 0x821473000003c600

def z67 : W := mkw 0xffffffbf7ffffd2f 0xe5ffffffbf7ffffd 0xffffffffffffffff 0xffffffffffffffff

def z68 : W := mkw 0xffca8e113e252422 0xe4ffca8e113e2524 0x03801e003c000081 0x0103801e003c0000

def z69 : W := mkw 0x52d302202ec63611 0x4052d302202ec636 0x77f300003fc63fdf 0x8377f300003fc63f

def z70 : W := mkw 0xfbfffdffc1581804 0x1ffbfffdffc15818 0xdfffffffc3f8386b 0xfedfffffffc3f838

def z71 : W := mkw 0x008226074c0c6d00 0x00008226074c0c6d 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z72 : W := mkw 0x08001bba0448380f 0x0108001bba044838 0x48001ffe00003808 0x3848001ffe000038

def z73 : W := mkw 0xfbca9d1100000000 0x17fbca9d11000000 0x03801e0000000001 0x0003801e00000000

def z74 : W := mkw 0xa52cc0003bb78000 0xe0a52cc0003bb780 0x840ce0003fffc0f0 0x43840ce0003fffc0

def z75 : W := mkw 0x3f6c3bbe7778790f 0x213f6c3bbe777879 0xffffffffffffffff 0xffffffffffffffff

def z76 : W := mkw 0x0000200440000000 0x0000002004400000 0x180fe01fc0000002 0x6c180fe01fc00000

def z77 : W := mkw 0xfbfffdddc8860610 0x5ffbfffdddc88606 0x3bffffffc0060717 0xfc3bffffffc00607

def z78 : W := mkw 0xf7ffc00033300000 0x20f7ffc000333000 0x97ffe0003ff800e3 0xc397ffe0003ff800

def z79 : W := mkw 0xd2d3f765eec63611 0x5ed2d3f765eec636 0x7ff3ffe1ffc63fdf 0xf77ff3ffe1ffc63f

def z80 : W := mkw 0xffffe89c7bb78000 0xfdffffe89c7bb780 0x97ffe01e3fffc0f3 0xcb97ffe01e3fffc0

def z81 : W := mkw 0x0000200640084900 0x0000002006400849 0xfc0fe01fc03fff3e 0x6efc0fe01fc03fff

def z82 : W := mkw 0x0011004080820200 0x0000110040808202 0x20030001c0060714 0x0420030001c00607

def z83 : W := mkw 0x527551e8a3d29255 0x4a527551e8a3d292 0x007001e003c00040 0x90007001e003c000

def z84 : W := mkw 0xfbdb9d5180000000 0x17fbdb9d51800000 0x1bf31fe1c0000003 0xb41bf31fe1c00000

def z85 : W := mkw 0x0035400001928000 0x0000354000019280 0x947fe00003ffc072 0xc2947fe00003ffc0

def z86 : W := mkw 0xf27540e8a3d29244 0xe8f27540e8a3d292 0x007001e003c00040 0x90007001e003c000

def z87 : W := mkw 0x52f777edeec63611 0x4a52f777edeec636 0x7fffffffffc63fdf 0xff7fffffffffc63f

def z88 : W := mkw 0xfa757dddc0000000 0x1ffa757dddc00000 0x08701fffc0000000 0xbc08701fffc00000

def z89 : W := mkw 0x098aac1540000000 0x04098aac15400000 0x1b8ffe1fc0000003 0x6c1b8ffe1fc00000

def z90 : W := mkw 0xf3ffc00023928000 0xe0f3ffc000239280 0x13ffe00003c00043 0xc013ffe00003c000

def z91 : W := mkw 0x048206031c2d6d22 0x00048206031c2d6d 0xff831e01fc3fffbf 0x27ff831e01fc3fff

def z92 : W := mkw 0x0000000000000000 0x0000000000000000 0x7c030001c0063f1e 0x267c030001c0063f

def z93 : W := mkw 0x3f7d7bfef7fafb4f 0x293f7d7bfef7fafb 0xffffffffffffffff 0xffffffffffffffff

def z94 : W := mkw 0x409317618cc63611 0x42409317618cc636 0x68031fe1c0063f1c 0x3468031fe1c0063f

def z95 : W := mkw 0x1a401bba2648380f 0x011a401bba264838 0x5ff01ffe3fc038cb 0xbb5ff01ffe3fc038

def z96 : W := mkw 0xadaeee9f5c2d6d22 0x1dadaeee9f5c2d6d 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z97 : W := mkw 0x0d8aac1558250000 0x040d8aac15582500 0x9f8ffe1ffc3fc0b3 0x6f9f8ffe1ffc3fc0

def z98 : W := mkw 0x5240110022000011 0x4252401100220000 0x0000000000000000 0x0000000000000000

def z99 : W := mkw 0x000060044000c140 0x08000060044000c1 0x0000e0000001c000 0x400000e0000001c0

def z100 : W := mkw 0x0d8a8e111c252422 0x040d8a8e111c2524 0x7f831e01fc063f9f 0x277f831e01fc063f

def z101 : W := mkw 0x7fff1ffbbffe3e1f 0x637fff1ffbbffe3e 0xffff1ffffffe3fff 0xbfffff1ffffffe3f

def z102 : W := mkw 0xfffffffff778380f 0x3ffffffffff77838 0xdffffffffff838eb 0xffdffffffffff838

def z103 : W := mkw 0x7fff1bba3ffe380f 0x617fff1bba3ffe38 0xdfff1ffe3ffe38fb 0xbbdfff1ffe3ffe38

def z104 : W := mkw 0x0d8abf77dc6d7f33 0x060d8abf77dc6d7f 0xff8ffffffc3fffbf 0x7fff8ffffffc3fff

def z105 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z106 : W := mkw 0x08357dffc1dadb44 0x1f08357dffc1dadb 0xfc7fffffc3ffff7e 0xfefc7fffffc3ffff

def z107 : W := mkw 0x3f6c1b9a3738280f 0x213f6c1b9a373828 0x838c1e1e3c3800a1 0x09838c1e1e3c3800

def z108 : W := mkw 0x003560ccc0000000 0x08003560ccc00000 0x187fe1ffc0000002 0xfc187fe1ffc00000

def z109 : W := mkw 0x08003fbf44487d2f 0x0508003fbf44487d 0x68001fffc0003f0c 0x3c68001fffc0003f

def z110 : W := mkw 0xc493c0003bb78000 0xe0c493c0003bb780 0x8403e0003fffc0f0 0x438403e0003fffc0

def z111 : W := mkw 0x0000176184403611 0x0200001761844036 0x68001fe1c0003f0c 0x3468001fe1c0003f

def z112 : W := mkw 0x000020eec0485b44 0x08000020eec0485b 0x680001ffc0003f0c 0x3c680001ffc0003f

def z113 : W := mkw 0xf7ca80003a250000 0xe0f7ca80003a2500 0x038000003c000081 0x01038000003c0000

def z114 : W := mkw 0x0d08a81650294922 0x040d08a816502949 0x800ce01e0039c020 0x48800ce01e0039c0

def z115 : W := mkw 0x52511360aec63611 0x4252511360aec636 0x647001e03fc63fdc 0x93647001e03fc63f

def z116 : W := mkw 0x002420eec1585b44 0x08002420eec1585b 0xfc7c01ffc3f83f6e 0xbefc7c01ffc3f83f

def z117 : W := mkw 0x003560ccc082c340 0x08003560ccc082c3 0x387fe1ffc007c716 0xfc387fe1ffc007c7

def z118 : W := mkw 0x0082800008050000 0x0000828000080500 0x0003e0000007c010 0x400003e0000007c0

def z119 : W := mkw 0x0508800010210000 0x0005088000102100 0x800ce0000039c020 0x40800ce0000039c0

def z120 : W := mkw 0xc093e445c0000000 0x1ec093e445c00000 0x0003e001c0000000 0x440003e001c00000

def z121 : W := mkw 0xfffffdfffbffdb44 0xfffffffdfffbffdb 0xffffffffffffffff 0xffffffffffffffff

def z122 : W := mkw 0x376c000033300000 0x20376c0000333000 0x97fc00003ff800e3 0x8397fc00003ff800

def z123 : W := mkw 0x0035406081d29200 0x000035406081d292 0xfc7fe1e1c3ffff7e 0xf6fc7fe1e1c3ffff

def z124 : W := mkw 0x000020eec1dadb44 0x08000020eec1dadb 0xec0001ffc3ffff7c 0x3eec0001ffc3ffff

def z125 : W := mkw 0xad2ce89c51318000 0xbdad2ce89c513180 0x800ce01e0039c020 0x48800ce01e0039c0

def z126 : W := mkw 0xf3ca800000000000 0x00f3ca8000000000 0x0380000000000001 0x0003800000000000

def z127 : W := mkw 0x0d3de8fed1fbdb66 0x0c0d3de8fed1fbdb 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z128 : W := mkw 0x0d2c0aba15783806 0x000d2c0aba157838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z129 : W := mkw 0x52d31741ae862611 0x4252d31741ae8626 0x23831e01fc060795 0x0523831e01fc0607

def z130 : W := mkw 0xa508800010210000 0xa0a5088000102100 0x0000000000000000 0x0000000000000000

def z131 : W := mkw 0x0024608e4118c944 0x080024608e4118c9 0x800ce01e0039c020 0x48800ce01e0039c0

def z132 : W := mkw 0x5bdbbd55c0000000 0x065bdbbd55c00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z133 : W := mkw 0x5fdbbf77feef7f33 0x465fdbbf77feef7f 0xffffffffffffffff 0xffffffffffffffff

def z134 : W := mkw 0x08356effc5daff66 0x0c08356effc5daff 0xfc7fffffc3ffff7e 0xfefc7fffffc3ffff

def z135 : W := mkw 0xf275400023928000 0xe0f2754000239280 0x0070000003c00040 0x800070000003c000

def z136 : W := mkw 0xffffffdfdc2d6d22 0x1fffffffdfdc2d6d 0xfffffffffc3fffbf 0xfffffffffffc3fff

def z137 : W := mkw 0xf27551a823d2900d 0xe1f27551a823d290 0x007001e003c00040 0x90007001e003c000

def z138 : W := mkw 0x0400000033300000 0x2004000000333000 0x840000003ff800e0 0x03840000003ff800

def z139 : W := mkw 0x0000154180000000 0x0200001541800000 0x08001fe1c0000000 0x3408001fe1c00000

def z140 : W := mkw 0xf7ffc0aa3bff9804 0xe0f7ffc0aa3bff98 0xdfffe1fe3ffff8fb 0xfbdfffe1fe3ffff8

def z141 : W := mkw 0x000037efc4487f55 0x0a000037efc4487f 0x68001fffc0003f0c 0x3c68001fffc0003f

def z142 : W := mkw 0x52d3154180000000 0x0252d31541800000 0x1bf31fe1c0000003 0xb41bf31fe1c00000

def z143 : W := mkw 0xfbfffffdeec63611 0x5ffbfffffdeec636 0x7fffffffffc63fdf 0xff7fffffffffc63f

def z144 : W := mkw 0xf7ffd7013fb7a411 0xe2f7ffd7013fb7a4 0x97fffe003fffc0f3 0xc397fffe003fffc0

def z145 : W := mkw 0x1240132026403001 0x0012401320264030 0x5ff01fe03fc038cb 0xb35ff01fe03fc038

def z146 : W := mkw 0x12401761a6403611 0x0212401761a64036 0x7ff01fe1ffc03fcf 0xb77ff01fe1ffc03f

def z147 : W := mkw 0x003577efc5daff55 0x0a003577efc5daff 0xfc7fffffc3ffff7e 0xfefc7fffffc3ffff

def z148 : W := mkw 0x001120eec0ca5b44 0x08001120eec0ca5b 0x7c7301ffc3c63f5e 0xbe7c7301ffc3c63f

def z149 : W := mkw 0xffca9d113a250000 0xf7ffca9d113a2500 0x03801e003c000081 0x0103801e003c0000

def z150 : W := mkw 0x000000aa00481804 0x00000000aa004818 0x480001fe00003808 0x38480001fe000038

def z151 : W := mkw 0x0908081000000000 0x0009080810000000 0x1b8c1e1e00000003 0x281b8c1e1e000000

def z152 : W := mkw 0x040002223eef7f33 0x40040002223eef7f 0xe40000003ffffffc 0x03e40000003fffff

def z153 : W := mkw 0x0d8abfbf5c6d7d2f 0x050d8abfbf5c6d7d 0xff8ffffffc3fffbf 0x7fff8ffffffc3fff

def z154 : W := mkw 0xf7ffd1a83bf7900d 0xe1f7ffd1a83bf790 0x97ffe1e03fffc0f3 0xd397ffe1e03fffc0

def z155 : W := mkw 0x2d2c089a1138080e 0x212d2c089a113808 0x800c001e00380020 0x08800c001e003800

def z156 : W := mkw 0x040022065c2d6d22 0x00040022065c2d6d 0xfc0fe01ffc3fffbe 0x6ffc0fe01ffc3fff

def z157 : W := mkw 0x37ee80003b350000 0x2037ee80003b3500 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z158 : W := mkw 0x3748000032200000 0x2037480000322000 0x038000003c000081 0x01038000003c0000

def z159 : W := mkw 0x52c2150100000000 0x0252c21501000000 0x03801e0000000001 0x0003801e00000000

def z160 : W := mkw 0x000020ccc0000000 0x08000020ccc00000 0x080001ffc0000000 0x3c080001ffc00000

def z161 : W := mkw 0x4093a445c8874730 0x464093a445c88747 0x2003e001c007c714 0x442003e001c007c7

def z162 : W := mkw 0x52511160a2c21211 0x4252511160a2c212 0x007001e003c00040 0x90007001e003c000

def z163 : W := mkw 0x5251000022820000 0x4052510000228200 0x0070000003c00040 0x800070000003c000

def z164 : W := mkw 0xfbfffddde3928000 0xfffbfffddde39280 0x1bffffffc3c00043 0xfc1bffffffc3c000

def z165 : W := mkw 0x00116044c082c340 0x0800116044c082c3 0x2003e001c007c714 0x442003e001c007c7

def z166 : W := mkw 0x000000020118c944 0x00000000020118c9 0x800000000039c020 0x00800000000039c0

def z167 : W := mkw 0x7fff1ffbb778380f 0x237fff1ffbb77838 0xdfff1ffffff838eb 0xbfdfff1ffffff838

def z168 : W := mkw 0x058a82021c2d6d22 0x00058a82021c2d6d 0xf78fe0003c3fffbf 0x43f78fe0003c3fff

def z169 : W := mkw 0x000000000082c340 0x00000000000082c3 0x200000000007c714 0x00200000000007c7

def z170 : W := mkw 0x000002222fdeff55 0x40000002222fdeff 0xe40000003ffffffc 0x03e40000003fffff

def z171 : W := mkw 0xf7ffd160bbf79211 0xe2f7ffd160bbf792 0x97ffe1e03fffc0f3 0xd397ffe1e03fffc0

def z172 : W := mkw 0xfffffffffffe3e1f 0x7ffffffffffffe3e 0xfffffffffffe3fff 0xfffffffffffffe3f

def z173 : W := mkw 0xffffd9983bb78000 0xe1ffffd9983bb780 0x9ffffffe3fffc0f3 0xfb9ffffffe3fffc0

def z174 : W := mkw 0x08003fffc448380f 0x1f08003fffc44838 0x48001fffc0003808 0x3c48001fffc00038

def z175 : W := mkw 0xcd9bee57dc2d6d22 0x1ecd9bee57dc2d6d 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z176 : W := mkw 0x003560cec118c944 0x08003560cec118c9 0x987fe1ffc039c022 0xfc987fe1ffc039c0

def z177 : W := mkw 0xf7ffc0003bb78000 0xe0f7ffc0003bb780 0x03f000003fc000c1 0x8103f000003fc000

def z178 : W := mkw 0xfbfffdfdc0c21200 0x1ffbfffdfdc0c212 0x7fffffffc3c63f5f 0xfe7fffffffc3c63f

def z179 : W := mkw 0xf3ffe0ccc0000000 0x08f3ffe0ccc00000 0x1bffe1ffc0000003 0xfc1bffe1ffc00000

def z180 : W := mkw 0xfbfffdffc1dadb44 0x1ffbfffdffc1dadb 0xffffffffc3ffff7f 0xfeffffffffc3ffff

def z181 : W := mkw 0x4093044188860610 0x4240930441888606 0x20030001c0060714 0x0420030001c00607

def z182 : W := mkw 0xffffdd113bb78000 0xf7ffffdd113bb780 0x97fffe003fffc0f3 0xc397fffe003fffc0

def z183 : W := mkw 0x0082040108040400 0x0000820401080404 0x20030001c0060714 0x0420030001c00607

def z184 : W := mkw 0x0400000210294922 0x0004000002102949 0x800000000039c020 0x00800000000039c0

def z185 : W := mkw 0xffffee177fbfed22 0xe4ffffee177fbfed 0xfffffe1fffffffff 0xeffffffe1fffffff

def z186 : W := mkw 0x336c000000000000 0x00336c0000000000 0x13fc000000000003 0x8013fc0000000000

def z187 : W := mkw 0x0000022026403001 0x0000000220264030 0x440000003fc038c8 0x03440000003fc038

def z188 : W := mkw 0x043562eef7fafb4f 0x28043562eef7fafb 0xfc7fe1fffffffffe 0xfffc7fe1ffffffff

def z189 : W := mkw 0x0d080a1014202002 0x000d080a10142020 0x03801e003c000081 0x0103801e003c0000

def z190 : W := mkw 0x0082040100000000 0x0000820401000000 0x1b831e01c0000003 0x241b831e01c00000

def z191 : W := mkw 0xb76cc00033318000 0xa0b76cc000333180 0x97fce0003ff9c0e3 0xc397fce0003ff9c0

def z192 : W := mkw 0xc093c44188878610 0xc2c093c441888786 0x2003e001c007c714 0x442003e001c007c7

def z193 : W := mkw 0x0d08881010210022 0x040d088810102100 0x0000000000000000 0x0000000000000000

def z194 : W := mkw 0x08002e1744086d22 0x0408002e1744086d 0x68001e1fc0003f0c 0x2c68001e1fc0003f

def z195 : W := mkw 0x08000e1104002422 0x0408000e11040024 0x00001e0000000000 0x0000001e00000000

def z196 : W := mkw 0x4082040108040410 0x4240820401080404 0x0000000000000000 0x0000000000000000

def z197 : W := mkw 0x040000003bb78000 0xe0040000003bb780 0x840000003fffc0f0 0x03840000003fffc0

def z198 : W := mkw 0x0011006080c21200 0x000011006080c212 0x007001e003c00040 0x90007001e003c000

def z199 : W := mkw 0xf7ffe0eefbffdb44 0xe8f7ffe0eefbffdb 0xffffe1ffffffffff 0xffffffe1ffffffff

def z200 : W := mkw 0x000000202350100d 0x2000000020235010 0x0000000003c00040 0x000000000003c000

def z201 : W := mkw 0xfbcabdddc0000000 0x1ffbcabdddc00000 0x0b801fffc0000001 0x3c0b801fffc00000

def z202 : W := mkw 0x0000002000401000 0x0000000020004010 0x5c7001e003c0384a 0xb25c7001e003c038

def z203 : W := mkw 0x52f775cdc0000000 0x0a52f775cdc00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z204 : W := mkw 0xfbfffdffc0485b44 0x1ffbfffdffc0485b 0x7bffffffc0003f0f 0xfc7bffffffc0003f

def z205 : W := mkw 0x7bff1dd980000000 0x037bff1dd9800000 0x1bff1fffc0000003 0xbc1bff1fffc00000

def z206 : W := mkw 0xfbffffdfc4086d22 0x1ffbffffdfc4086d 0x7bffffffc0003f0f 0xfc7bffffffc0003f

def z207 : W := mkw 0x3f481b303660300b 0x213f481b30366030 0x5ff01fe03fc038cb 0xb35ff01fe03fc038

def z208 : W := mkw 0x000000002a860000 0x40000000002a8600 0x040000003fc600d0 0x03040000003fc600

def z209 : W := mkw 0x376c132037703001 0x20376c1320377030 0xdffc1fe03ff838eb 0xb3dffc1fe03ff838

def z210 : W := mkw 0xf7ffd541bbb78000 0xe2f7ffd541bbb780 0x9fffffe1ffffc0f3 0xf79fffffe1ffffc0

def z211 : W := mkw 0xf7ffe4057bb7c520 0xe4f7ffe4057bb7c5 0xb7ffe001ffffc7f7 0xc7b7ffe001ffffc7

def z212 : W := mkw 0xfbfffdddc8054520 0x1ffbfffdddc80545 0x3bffffffc007c717 0xfc3bffffffc007c7

def z213 : W := mkw 0xfbfffdfde2c21211 0x5ffbfffdfde2c212 0x1bffffffc3c00043 0xfc1bffffffc3c000

def z214 : W := mkw 0x040002223fffb80f 0xe0040002223fffb8 0xc40000003ffff8f8 0x03c40000003ffff8

def z215 : W := mkw 0xf3ffd54180000000 0x02f3ffd541800000 0x1bffffe1c0000003 0xf41bffffe1c00000

def z216 : W := mkw 0xffffffffffffb80f 0xffffffffffffffb8 0xdffffffffffff8fb 0xffdffffffffffff8

def z217 : W := mkw 0x002400aa01581804 0x00002400aa015818 0xdc7c01fe03f8386a 0xbadc7c01fe03f838

def z218 : W := mkw 0x0400022237fafb4f 0x200400022237fafb 0xe40000003ffffffc 0x03e40000003fffff

def z219 : W := mkw 0x0000006080401200 0x0000000060804012 0x680001e1c0003f0c 0x34680001e1c0003f

def z220 : W := mkw 0x00b7e4efc9dfdf64 0x0c00b7e4efc9dfdf 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z221 : W := mkw 0xfbfffdddea860000 0x5ffbfffdddea8600 0x1fffffffffc600d3 0xff1fffffffffc600

def z222 : W := mkw 0x00002445c0000000 0x1e00002445c00000 0x00000001c0000000 0x0400000001c00000

def z223 : W := mkw 0x376c02223778380f 0x20376c0222377838 0xd7fc00003ff838eb 0x83d7fc00003ff838

def z224 : W := mkw 0x002400a801501004 0x00002400a8015010 0x007001e003c00040 0x90007001e003c000

def z225 : W := mkw 0x52d31160aac61211 0x4252d31160aac612 0x17f301e03fc600d3 0x9317f301e03fc600

def z226 : W := mkw 0x0dbfeeffddffff66 0x0c0dbfeeffddffff 0xffffffffffffffff 0xffffffffffffffff

def z227 : W := mkw 0x3fffffffffffff6f 0x2d3fffffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z228 : W := mkw 0x0093e445c887c760 0x0c0093e445c887c7 0x2003e001c007c714 0x442003e001c007c7

def z229 : W := mkw 0x08002effc4487f66 0x0c08002effc4487f 0x68001fffc0003f0c 0x3c68001fffc0003f

def z230 : W := mkw 0x0d8a8e111c252422 0x040d8a8e111c2524 0x03801e003c000081 0x0103801e003c0000

def z231 : W := mkw 0x327571eee3dadb4d 0x29327571eee3dadb 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z232 : W := mkw 0xf3ffc00001928000 0x00f3ffc000019280 0x97ffe00003ffc073 0xc297ffe00003ffc0

def z233 : W := mkw 0x040002003620200b 0x2004000200362020 0x000000003c000080 0x01000000003c0000

def z234 : W := mkw 0xa53dc00011b38000 0xa0a53dc00011b380 0x947fe00003ffc072 0xc2947fe00003ffc0

def z235 : W := mkw 0x0d8a8a121c2d2802 0x000d8a8a121c2d28 0xdf8ffe1e3c3ff8bb 0x6bdf8ffe1e3c3ff8

def z236 : W := mkw 0x0d9bee57dcafef62 0x0c0d9bee57dcafef 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z237 : W := mkw 0x3fcabf177e2d6d2b 0x253fcabf177e2d6d 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z238 : W := mkw 0xe5bfc00019b78000 0xe0e5bfc00019b780 0x800fe000003fc030 0x40800fe000003fc0

def z239 : W := mkw 0x018a800000000000 0x00018a8000000000 0x138fe00000000003 0x40138fe000000000

def z240 : W := mkw 0x3f6c1bba3fffb80f 0xe13f6c1bba3fffb8 0xdffc1ffe3ffff8fb 0xbbdffc1ffe3ffff8

def z241 : W := mkw 0x0000000200080800 0x0000000002000808 0xdc0c001e0038382a 0x2adc0c001e003838

def z242 : W := mkw 0x043540003bb78000 0xe0043540003bb780 0x947fe0003fffc0f2 0xc3947fe0003fffc0

def z243 : W := mkw 0x000002000c042400 0x00000002000c0424 0x640000003c063f9c 0x03640000003c063f

def z244 : W := mkw 0xfbffd99800000000 0x01fbffd998000000 0x1bfffffe00000003 0xf81bfffffe000000

def z245 : W := mkw 0xc011400000828000 0xc0c0114000008280 0x0000000000000000 0x0000000000000000

def z246 : W := mkw 0x000011a80040100d 0x01000011a8004010 0x000001e000000000 0x10000001e0000000

def z247 : W := mkw 0x0000132004403001 0x0000001320044030 0x48001fe000003808 0x3048001fe0000038

def z248 : W := mkw 0x1240110000000000 0x0012401100000000 0x1bf01fe000000003 0xb01bf01fe0000000

def z249 : W := mkw 0xf7ca97013e252411 0xe2f7ca97013e2524 0x03801e003c000081 0x0103801e003c0000

def z250 : W := mkw 0xf7ffe0067bbfc900 0xe0f7ffe0067bbfc9 0xffffe01fffffffff 0xefffffe01fffffff

def z251 : W := mkw 0x0000000000000000 0x0000000000000000 0x940fe000003fc032 0x42940fe000003fc0

def z252 : W := mkw 0x52d3000000000000 0x0052d30000000000 0x13f3000000000003 0x8013f30000000000

def z253 : W := mkw 0xf240000022000000 0xe0f2400000220000 0x0000000000000000 0x0000000000000000

def z254 : W := mkw 0xfbffffddcc042400 0x1ffbffffddcc0424 0x7ffffffffc063f9f 0xff7ffffffffc063f

def z255 : W := mkw 0x008206010c042400 0x00008206010c0424 0x03801e003c000081 0x0103801e003c0000

def z256 : W := mkw 0x0d8aae375dffff66 0x040d8aae375dffff 0xff8ffe1fffffffff 0x6fff8ffe1fffffff

def z257 : W := mkw 0x3f6c3fbf77787d2f 0x253f6c3fbf77787d 0xfffc1ffffff83fef 0xbffffc1ffffff83f

def z258 : W := mkw 0x0082840108050420 0x0400828401080504 0x0000000000000000 0x0000000000000000

def z259 : W := mkw 0x40936445c886c750 0x4a40936445c886c7 0x2003e001c007c714 0x442003e001c007c7

def z260 : W := mkw 0x3fca9f113e25242b 0x253fca9f113e2524 0x03801e003c000081 0x0103801e003c0000

def z261 : W := mkw 0x003540e881d29244 0x08003540e881d292 0x7c7301e1c3c63f5e 0xb67c7301e1c3c63f

def z262 : W := mkw 0x126413aa27583805 0x00126413aa275838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z263 : W := mkw 0x2d2ca89e5139492e 0x252d2ca89e513949 0x800ce01e0039c020 0x48800ce01e0039c0

def z264 : W := mkw 0xa5aec00019358000 0xa0a5aec000193580 0x978fe0003c3fc0b3 0x43978fe0003c3fc0

def z265 : W := mkw 0x0000000023928000 0xe000000000239280 0x0000000003c00040 0x000000000003c000

def z266 : W := mkw 0x008206212ec63611 0x40008206212ec636 0x7f831e01ffc63fdf 0x277f831e01ffc63f

def z267 : W := mkw 0xc082800008050000 0xc0c0828000080500 0x0000000000000000 0x0000000000000000

def z268 : W := mkw 0x0d8a0e131c2c2c02 0x000d8a0e131c2c2c 0xff8f1e1ffc3e3fbf 0x2fff8f1e1ffc3e3f

def z269 : W := mkw 0xffca9b103e25200b 0xe1ffca9b103e2520 0x03801e003c000081 0x0103801e003c0000

def z270 : W := mkw 0x0400020214282802 0x0004000202142828 0xc40000003c3838a8 0x03c40000003c3838

def z271 : W := mkw 0xa12cc00000000000 0x00a12cc000000000 0x000ce00000000000 0x40000ce000000000

def z272 : W := mkw 0xfbffffffc448380f 0x1ffbffffffc44838 0x5bffffffc000380b 0xfc5bffffffc00038

def z273 : W := mkw 0x326411aa2358180d 0x21326411aa235818 0xdc7c01fe03f8386a 0xbadc7c01fe03f838

def z274 : W := mkw 0x5251114080000000 0x0252511140800000 0x007001e000000000 0x90007001e0000000

def z275 : W := mkw 0x52d313202ec63001 0x4052d313202ec630 0x5ff31fe03fc638db 0xb35ff31fe03fc638

def z276 : W := mkw 0x12511360a6c23201 0x0012511360a6c232 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z277 : W := mkw 0xf7ffe08e7bbfc944 0xe8f7ffe08e7bbfc9 0x97ffe01e3fffc0f3 0xcb97ffe01e3fffc0

def z278 : W := mkw 0x72f717e9afd6361d 0x6372f717e9afd636 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z279 : W := mkw 0xffffe8167bbfc922 0xe4ffffe8167bbfc9 0x97ffe01e3fffc0f3 0xcb97ffe01e3fffc0

def z280 : W := mkw 0x7fca1f113e24241b 0x637fca1f113e2424 0x03801e003c000081 0x0103801e003c0000

def z281 : W := mkw 0x0daeee9f5d3ded66 0x0c0daeee9f5d3ded 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z282 : W := mkw 0xc093e445c8054520 0x1ec093e445c80545 0x2003e001c007c714 0x442003e001c007c7

def z283 : W := mkw 0xffca9f113620200b 0x37ffca9f11362020 0x03801e003c000081 0x0103801e003c0000

def z284 : W := mkw 0x2d2c689e5138c94e 0x292d2c689e5138c9 0x800ce01e0039c020 0x48800ce01e0039c0

def z285 : W := mkw 0xfffffdddfa250000 0xfffffffdddfa2500 0x1bfffffffc000083 0xfd1bfffffffc0000

def z286 : W := mkw 0x3beebd9d40000000 0x053beebd9d400000 0x1bffffffc0000003 0xfc1bffffffc00000

def z287 : W := mkw 0x00356006419ac900 0x0000356006419ac9 0xfc7fe01fc3ffff7e 0xeefc7fe01fc3ffff

def z288 : W := mkw 0x127573eee7dafb45 0x08127573eee7dafb 0xffffffffffffffff 0xffffffffffffffff

def z289 : W := mkw 0x0000044180000610 0x0200000441800006 0x20000001c0000704 0x0420000001c00007

def z290 : W := mkw 0xc093e445c8860610 0x5ec093e445c88606 0x2003e001c0060714 0x442003e001c00607

def z291 : W := mkw 0xf7dbc0003aa78000 0xe0f7dbc0003aa780 0x0383e0003c07c091 0x410383e0003c07c0

def z292 : W := mkw 0x3fee1fbb3f7c3c0f 0x213fee1fbb3f7c3c 0xffff1ffffffe3fff 0xbfffff1ffffffe3f

def z293 : W := mkw 0x0000240540004520 0x0400002405400045 0x20000001c0000704 0x0420000001c00007

def z294 : W := mkw 0x000020eec0485b44 0x08000020eec0485b 0xfc0fe1ffc03fff3e 0x7efc0fe1ffc03fff

def z295 : W := mkw 0x366413aa3778380f 0x21366413aa377838 0xc47001e03ff838e8 0x93c47001e03ff838

def z296 : W := mkw 0x08002c1540000000 0x0408002c15400000 0x08001e1fc0000000 0x2c08001e1fc00000

def z297 : W := mkw 0x0024000001100000 0x0000240000011000 0x947c000003f80062 0x82947c000003f800

def z298 : W := mkw 0xfbee9d9900000000 0x17fbee9d99000000 0x1bfc1ffe00000003 0xb81bfc1ffe000000

def z299 : W := mkw 0x3f7d5bba37fab80f 0x213f7d5bba37fab8 0xdffffffe3ffff8fb 0xfbdffffffe3ffff8

def z300 : W := mkw 0x0000000001928000 0x0000000000019280 0x8400000003ffc070 0x028400000003ffc0

def z301 : W := mkw 0x3f6cbbbe7779792f 0x253f6cbbbe777979 0xdffcfffe3ff9f8eb 0xfbdffcfffe3ff9f8

def z302 : W := mkw 0x040002023fbfed22 0xe0040002023fbfed 0xe40000003ffffffc 0x03e40000003fffff

def z303 : W := mkw 0xf7ffc2223fffb80f 0xe0f7ffc2223fffb8 0xd7ffe0003ffff8fb 0xc3d7ffe0003ffff8

def z304 : W := mkw 0x0d080a121c2d6d22 0x000d080a121c2d6d 0xff8c1e1e3c3fffbf 0x2bff8c1e1e3c3fff

def z305 : W := mkw 0x08003bfec4487b4f 0x0908003bfec4487b 0x68001fffc0003f0c 0x3c68001fffc0003f

def z306 : W := mkw 0x0000020204086d22 0x000000020204086d 0x6000000000003f0c 0x006000000000003f

def z307 : W := mkw 0x0000002201581804 0x0000000022015818 0xc400000003f83868 0x02c400000003f838

def z308 : W := mkw 0x003560ccc1928000 0x08003560ccc19280 0x9c7fe1ffc3ffc072 0xfe9c7fe1ffc3ffc0

def z309 : W := mkw 0x5ad33ffdeec63611 0x5f5ad33ffdeec636 0x7ff31fffffc63fdf 0xbf7ff31fffffc63f

def z310 : W := mkw 0x0000170104002411 0x0200001701040024 0x00001e0000000000 0x0000001e00000000

def z311 : W := mkw 0xf7ffc0223bffdb44 0xe0f7ffc0223bffdb 0xf7ffe0003fffffff 0xc3f7ffe0003fffff

def z312 : W := mkw 0x3f6c0a1237382802 0x203f6c0a12373828 0xdffc1e1e3ff838eb 0xabdffc1e1e3ff838

def z313 : W := mkw 0x52d30441aa860610 0x4252d30441aa8606 0x37f30001ffc607d7 0x8737f30001ffc607

def z314 : W := mkw 0xf27571ccc0000000 0x1bf27571ccc00000 0x187fe1ffc0000002 0xfc187fe1ffc00000

def z315 : W := mkw 0x3f7d7bfef778380f 0x293f7d7bfef77838 0xdffffffffff838eb 0xffdffffffffff838

def z316 : W := mkw 0xbf6cdbba3779b80f 0xa1bf6cdbba3779b8 0xdffcfffe3ff9f8eb 0xfbdffcfffe3ff9f8

def z317 : W := mkw 0x2d0808101020000a 0x212d080810102000 0x0000000000000000 0x0000000000000000

def z318 : W := mkw 0x0d8a8e111c252422 0x040d8a8e111c2524 0x978ffe003c3fc0b3 0x43978ffe003c3fc0

def z319 : W := mkw 0x252c000011300000 0x20252c0000113000 0x800c000000380020 0x00800c0000003800

def z320 : W := mkw 0x7f7d1bfab7fa3a1f 0x637f7d1bfab7fa3a 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z321 : W := mkw 0x000002220448380f 0x0000000222044838 0x4000000000003808 0x0040000000000038

def z322 : W := mkw 0x56d31763bffe3e1f 0x6256d31763bffe3e 0xfff31fe1fffe3fff 0xb7fff31fe1fffe3f

def z323 : W := mkw 0x098aac1740084900 0x04098aac17400849 0xff8ffe1fc03fff3f 0x6eff8ffe1fc03fff

def z324 : W := mkw 0x3f6c1bba3f7d7d2f 0x213f6c1bba3f7d7d 0xfffc1ffe3fffffff 0xbbfffc1ffe3fffff

def z325 : W := mkw 0x09bfecddc0000000 0x0c09bfecddc00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z326 : W := mkw 0xf275400023928000 0xe0f2754000239280 0x947fe00003ffc072 0xc2947fe00003ffc0

def z327 : W := mkw 0x0d08081210280802 0x000d080812102808 0x800c001e00380020 0x08800c001e003800

def z328 : W := mkw 0x52c217012e042411 0x4252c217012e0424 0x7f831e01fc063f9f 0x277f831e01fc063f

def z329 : W := mkw 0x3fee9bba3f7d380f 0x213fee9bba3f7d38 0xdffffffe3ffff8fb 0xfbdffffffe3ffff8

def z330 : W := mkw 0xffffee175c2d6d22 0x04ffffee175c2d6d 0xfffffe1ffc3fffbf 0xeffffffe1ffc3fff

def z331 : W := mkw 0xf3ffd761aec63611 0x42f3ffd761aec636 0x7fffffe1ffc63fdf 0xf77fffffe1ffc63f

def z332 : W := mkw 0xa92cfdddc0000000 0x1fa92cfdddc00000 0x080cffffc0000000 0x7c080cffffc00000

def z333 : W := mkw 0x0d8a8e131c2d2c22 0x040d8a8e131c2d2c 0xdf8c1e1e3c3838ab 0x2bdf8c1e1e3c3838

def z334 : W := mkw 0x0d8abfdfdc2d6d22 0x1f0d8abfdfdc2d6d 0xff8ffffffc3fffbf 0x7fff8ffffffc3fff

def z335 : W := mkw 0xfffffbfefffffb4f 0xe9fffffbfefffffb 0xffffffffffffffff 0xffffffffffffffff

def z336 : W := mkw 0xc0b7c00009978000 0xc0c0b7c000099780 0x947fe00003ffc072 0xc2947fe00003ffc0

def z337 : W := mkw 0xf7ffc2203ff7b611 0xe0f7ffc2203ff7b6 0xf7ffe0003fffffff 0xc3f7ffe0003fffff

def z338 : W := mkw 0xffee9bba3f7d380f 0xe1ffee9bba3f7d38 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z339 : W := mkw 0x0d3d6afed5fafb46 0x080d3d6afed5fafb 0xffffffffffffffff 0xffffffffffffffff

def z340 : W := mkw 0xffffffdfffbfed22 0xffffffffdfffbfed 0xffffffffffffffff 0xffffffffffffffff

def z341 : W := mkw 0x3b7d79dcc0000000 0x093b7d79dcc00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z342 : W := mkw 0x08357dddc0000000 0x1f08357dddc00000 0x187fffffc0000002 0xfc187fffffc00000

def z343 : W := mkw 0xf2f740002b968000 0xe0f2f740002b9680 0x17f300003fc600d3 0x8317f300003fc600

def z344 : W := mkw 0x0000200640084900 0x0000002006400849 0x6800001fc0003f0c 0x2c6800001fc0003f

def z345 : W := mkw 0x3b6c19b82350100d 0x213b6c19b8235010 0x1bfc1ffe03c00043 0xb81bfc1ffe03c000

def z346 : W := mkw 0xf7ffc2023fbfed22 0xe0f7ffc2023fbfed 0xf7ffe0003fffffff 0xc3f7ffe0003fffff

def z347 : W := mkw 0xfffffffff7fafb4f 0x3ffffffffff7fafb 0xffffffffffffffff 0xffffffffffffffff

def z348 : W := mkw 0x3f481b323778380f 0x213f481b32377838 0xc7801e003ff838e9 0x03c7801e003ff838

def z349 : W := mkw 0x08003dffc0485b44 0x1f08003dffc0485b 0x68001fffc0003f0c 0x3c68001fffc0003f

def z350 : W := mkw 0xfbfffdddc8878000 0xdffbfffdddc88780 0x1bffffffc007c013 0xfc1bffffffc007c0

def z351 : W := mkw 0xffee9fbb3778380f 0x37ffee9fbb377838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z352 : W := mkw 0x3264000023100000 0x2032640000231000 0x0070000003c00040 0x800070000003c000

def z353 : W := mkw 0xf77dc00033b38000 0xe0f77dc00033b380 0x807ce00003f9c060 0xc0807ce00003f9c0

def z354 : W := mkw 0x0000200440004100 0x0000002004400041 0x2003e001c007c714 0x442003e001c007c7

def z355 : W := mkw 0x52f740002b968000 0x4052f740002b9680 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z356 : W := mkw 0xcd9bee175cafed22 0xc4cd9bee175cafed 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z357 : W := mkw 0x000011c880000000 0x1b000011c8800000 0x000001e000000000 0x10000001e0000000

def z358 : W := mkw 0x3b7d79fec1dadb44 0x093b7d79fec1dadb 0xffffffffc3ffff7f 0xfeffffffffc3ffff

def z359 : W := mkw 0x003540ea81da9a44 0x08003540ea81da9a 0xdc7c01fe03f8386a 0xbadc7c01fe03f838

def z360 : W := mkw 0x52d306012e862400 0x4052d306012e8624 0x7ff31e01ffc63fdf 0xa77ff31e01ffc63f

def z361 : W := mkw 0x3f6c1bb83770300f 0x213f6c1bb8377030 0x03f01fe03fc000c1 0x9103f01fe03fc000

def z362 : W := mkw 0x12c217212e443401 0x0012c217212e4434 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z363 : W := mkw 0x376c11a83370100d 0x21376c11a8337010 0x97fc01e03ff800e3 0x9397fc01e03ff800

def z364 : W := mkw 0x377d60eef3fadb44 0x28377d60eef3fadb 0xffffe1ffffffffff 0xffffffe1ffffffff

def z365 : W := mkw 0xf3ffe0eec1dadb44 0x08f3ffe0eec1dadb 0xffffe1ffc3ffff7f 0xfeffffe1ffc3ffff

def z366 : W := mkw 0x5fca9f113e252433 0x465fca9f113e2524 0x03801e003c000081 0x0103801e003c0000

def z367 : W := mkw 0x003540e881d29244 0x08003540e881d292 0x947fe1e003ffc072 0xd2947fe1e003ffc0

def z368 : W := mkw 0xfffffdddf3300000 0x3ffffffdddf33000 0x9ffffffffff800e3 0xff9ffffffffff800

def z369 : W := mkw 0x0d8aae377f7d7d2f 0x240d8aae377f7d7d 0xff8ffe1fffffffff 0x6fff8ffe1fffffff

def z370 : W := mkw 0x3feeae177f3d6d22 0x243feeae177f3d6d 0xfffffe1fffffffff 0xeffffffe1fffffff

def z371 : W := mkw 0x0000000008878000 0xc000000000088780 0x000000000007c010 0x00000000000007c0

def z372 : W := mkw 0xff7d5bba37fab80f 0xe1ff7d5bba37fab8 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z373 : W := mkw 0xf67540003bb78000 0xe0f67540003bb780 0x847000003fffc0f0 0x83847000003fffc0

def z374 : W := mkw 0x0882ae174c0d6d22 0x040882ae174c0d6d 0x6803fe1fc007ff1c 0x6c6803fe1fc007ff

def z375 : W := mkw 0x77ff1761bff63611 0x6277ff1761bff636 0xffff1fe1fffe3fff 0xb7ffff1fe1fffe3f

def z376 : W := mkw 0x0d08ae1754296d22 0x040d08ae1754296d 0xe80cfe1fc039ff2c 0x6ce80cfe1fc039ff

def z377 : W := mkw 0x5ad33dddc0000000 0x1f5ad33dddc00000 0x1bf31fffc0000003 0xbc1bf31fffc00000

def z378 : W := mkw 0x002420ae41585904 0x00002420ae415859 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z379 : W := mkw 0x0d8aae177fbfed22 0xe40d8aae177fbfed 0xff8ffe1fffffffff 0x6fff8ffe1fffffff

def z380 : W := mkw 0xfb7df9dcc0000000 0x1ffb7df9dcc00000 0x007ce1fe00000000 0xd8007ce1fe000000

def z381 : W := mkw 0x00112066c0ca5b00 0x0000112066c0ca5b 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z382 : W := mkw 0x124013202ec63611 0x40124013202ec636 0x7ff01fe03fc63fdf 0xb37ff01fe03fc63f

def z383 : W := mkw 0x52f775efc1dadb44 0x0a52f775efc1dadb 0xffffffffc3ffff7f 0xfeffffffffc3ffff

def z384 : W := mkw 0xf7eec0003b358000 0xe0f7eec0003b3580 0x838ce0003c39c0a1 0x41838ce0003c39c0

def z385 : W := mkw 0x5fcabf177e2d6d33 0x465fcabf177e2d6d 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z386 : W := mkw 0x042402aa3778380f 0x20042402aa377838 0xdc7c01fe3ff838ea 0xbbdc7c01fe3ff838

def z387 : W := mkw 0xfbfffdfde350100d 0x3ffbfffdfde35010 0x1bffffffc3c00043 0xfc1bffffffc3c000

def z388 : W := mkw 0xffffffffddffff66 0x1fffffffffddffff 0xffffffffffffffff 0xffffffffffffffff

def z389 : W := mkw 0xa52ce08e5139c944 0xa8a52ce08e5139c9 0x800ce01e0039c020 0x48800ce01e0039c0

def z390 : W := mkw 0x409306418c862610 0x42409306418c8626 0x7f831e01fc063f9f 0x277f831e01fc063f

def z391 : W := mkw 0xd2d3c0002a878000 0xc0d2d3c0002a8780 0x17f3e0003fc7c0d3 0xc317f3e0003fc7c0

def z392 : W := mkw 0xc093e445c082c340 0x1ec093e445c082c3 0x2003e001c007c714 0x442003e001c007c7

def z393 : W := mkw 0x0000020004002000 0x0000000200040020 0x5f801e003c00388b 0x235f801e003c0038

def z394 : W := mkw 0x4011004080820210 0x4240110040808202 0x0000000000000000 0x0000000000000000

def z395 : W := mkw 0x040002223f7d7d2f 0x20040002223f7d7d 0xe40000003ffffffc 0x03e40000003fffff

def z396 : W := mkw 0x05bfe0eed9ffdb44 0x0805bfe0eed9ffdb 0xffffe1ffffffffff 0xffffffe1ffffffff

def z397 : W := mkw 0x52c200002a040000 0x4052c200002a0400 0x038000003c000081 0x01038000003c0000

def z398 : W := mkw 0x00b766efcddeff44 0x0800b766efcddeff 0xffffffffffffffff 0xffffffffffffffff

def z399 : W := mkw 0xfffffddfd0294922 0x1ffffffddfd02949 0x9bffffffc039c023 0xfc9bffffffc039c0

def z400 : W := mkw 0xf7ffd1c8bbb78000 0xfbf7ffd1c8bbb780 0x97ffe1e03fffc0f3 0xd397ffe1e03fffc0

def z401 : W := mkw 0x3b6c1bb826403001 0x013b6c1bb8264030 0x5ffc1ffe3fc038cb 0xbb5ffc1ffe3fc038

def z402 : W := mkw 0xf7db9761bee73611 0xe2f7db9761bee736 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z403 : W := mkw 0x3f6c7bbe7778f94f 0x293f6c7bbe7778f9 0xdffcfffe3ff9f8eb 0xfbdffcfffe3ff9f8

def z404 : W := mkw 0x52d31763afdeff55 0x4252d31763afdeff 0xfff31fe1ffffffff 0xb7fff31fe1ffffff

def z405 : W := mkw 0x727511e8a3d2121d 0x63727511e8a3d212 0x007001e003c00040 0x90007001e003c000

def z406 : W := mkw 0x376c00aa33781804 0x20376c00aa337818 0xdffc01fe3ff838eb 0xbbdffc01fe3ff838

def z407 : W := mkw 0x0000002200485b44 0x000000002200485b 0x6000000000003f0c 0x006000000000003f

def z408 : W := mkw 0x003560eec0485b44 0x08003560eec0485b 0x787fe1ffc0003f0e 0xfc787fe1ffc0003f

def z409 : W := mkw 0x52511160a2c21211 0x4252511160a2c212 0x7c7301e1c3c63f5e 0xb67c7301e1c3c63f

def z410 : W := mkw 0x57db9761bee73611 0x4257db9761bee736 0xffffffe1ffffffff 0xf7ffffffe1ffffff

def z411 : W := mkw 0x001160eec0cadb44 0x08001160eec0cadb 0x6803e1ffc007ff1c 0x7c6803e1ffc007ff

def z412 : W := mkw 0x0035400001928000 0x0000354000019280 0x0070000003c00040 0x800070000003c000

def z413 : W := mkw 0x40b764efc9dedf54 0x4a40b764efc9dedf 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z414 : W := mkw 0x098aac1548054520 0x04098aac15480545 0x3b8ffe1fc007c717 0x6c3b8ffe1fc007c7

def z415 : W := mkw 0x52d31761aec63611 0x4252d31761aec636 0x03f01fe03fc000c1 0x9103f01fe03fc000

def z416 : W := mkw 0x040002221dffff66 0x00040002221dffff 0xe40000003ffffffc 0x03e40000003fffff

def z417 : W := mkw 0x000000e880401244 0x08000000e8804012 0x000001e000000000 0x10000001e0000000

def z418 : W := mkw 0x0d9bae77dcef7f22 0x040d9bae77dcef7f 0xffffffffffffffff 0xffffffffffffffff

def z419 : W := mkw 0x058a80003bb78000 0xe0058a80003bb780 0x978fe0003fffc0f3 0x43978fe0003fffc0

def z420 : W := mkw 0x56d300003bb78000 0xe056d300003bb780 0x97f300003fffc0f3 0x8397f300003fffc0

def z421 : W := mkw 0xa908881000000000 0x15a9088810000000 0x0000000000000000 0x0000000000000000

def z422 : W := mkw 0xfbfffdddc1928000 0x1ffbfffdddc19280 0x9fffffffc3ffc073 0xfe9fffffffc3ffc0

def z423 : W := mkw 0x058a800018250000 0x00058a8000182500 0x038000003c000081 0x01038000003c0000

def z424 : W := mkw 0xf7ffc441bbb78610 0xe2f7ffc441bbb786 0xb7ffe001ffffc7f7 0xc7b7ffe001ffffc7

def z425 : W := mkw 0x7fdb1f71bee6361b 0x637fdb1f71bee636 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z426 : W := mkw 0xffffffdfd4282802 0x1fffffffdfd42828 0xdffffffffc3838ab 0xffdffffffffc3838

def z427 : W := mkw 0x0000a00440014120 0x040000a004400141 0x0000e0000001c000 0x400000e0000001c0

def z428 : W := mkw 0x0d2ce89e5139c966 0x0c0d2ce89e5139c9 0x800ce01e0039c020 0x48800ce01e0039c0

def z429 : W := mkw 0x3f6c1b103730200b 0x213f6c1b10373020 0x97fc1e003ff800e3 0x8397fc1e003ff800

def z430 : W := mkw 0x0000060104002400 0x0000000601040024 0x68001e01c0003f0c 0x2468001e01c0003f

def z431 : W := mkw 0x3f6c199833300000 0x213f6c1998333000 0x9ffc1ffe3ff800e3 0xbb9ffc1ffe3ff800

def z432 : W := mkw 0xc093c00000000000 0x00c093c000000000 0x0003e00000000000 0x400003e000000000

def z433 : W := mkw 0xc093e4054887c520 0xc4c093e4054887c5 0x2003e001c007c714 0x442003e001c007c7

def z434 : W := mkw 0x3264118800000000 0x0132641188000000 0x007001e000000000 0x90007001e0000000

def z435 : W := mkw 0x3fee9fbb3f7d3c2f 0x253fee9fbb3f7d3c 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z436 : W := mkw 0x0d8aae155c256522 0x040d8aae155c2565 0x2383fe01fc07c795 0x452383fe01fc07c7

def z437 : W := mkw 0x377d400033b28000 0x20377d400033b280 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z438 : W := mkw 0x3feebfbf7778380f 0x253feebfbf777838 0xdffffffffff838eb 0xffdffffffffff838

def z439 : W := mkw 0x0000200640084900 0x0000002006400849 0x800ce01e0039c020 0x48800ce01e0039c0

def z440 : W := mkw 0x52d317418c042400 0x0252d317418c0424 0x7ff31fe1fc063f9f 0xb77ff31fe1fc063f

def z441 : W := mkw 0x0dbfeedfdc2d6d22 0x0c0dbfeedfdc2d6d 0xfffffffffc3fffbf 0xfffffffffffc3fff

def z442 : W := mkw 0x0800289c40000000 0x1d0800289c400000 0x0000001e00000000 0x080000001e000000

def z443 : W := mkw 0x3f6c3ffff778380f 0x3f3f6c3ffff77838 0xdffc1ffffff838eb 0xbfdffc1ffffff838

def z444 : W := mkw 0x0400000018250000 0x0004000000182500 0x840000003c3fc0b0 0x03840000003c3fc0

def z445 : W := mkw 0x098aae1744086d22 0x04098aae1744086d 0x7b8ffe1fc0003f0f 0x6c7b8ffe1fc0003f

def z446 : W := mkw 0xa024400001108000 0xa0a0244000011080 0x0000000000000000 0x0000000000000000

def z447 : W := mkw 0x0400000011318000 0xa004000000113180 0x800000000039c020 0x00800000000039c0

def z448 : W := mkw 0xfbffffddee042411 0x5ffbffffddee0424 0x1bfffffffc000083 0xfd1bfffffffc0000

def z449 : W := mkw 0xa93de8dcc0000000 0x1da93de8dcc00000 0x187fe1ffc0000002 0xfc187fe1ffc00000

def z450 : W := mkw 0x003560eec1dadb44 0x08003560eec1dadb 0x687001ffc3c03f4c 0xbc687001ffc3c03f

def z451 : W := mkw 0x008217618c443611 0x02008217618c4436 0x7f831fe1fc063f9f 0x377f831fe1fc063f

def z452 : W := mkw 0xf2755160a3d29211 0xe2f2755160a3d292 0x007001e003c00040 0x90007001e003c000

def z453 : W := mkw 0x4093046188c61610 0x424093046188c616 0x7c7301e1c3c63f5e 0xb67c7301e1c3c63f

def z454 : W := mkw 0x0d8aae175c2d6d22 0x040d8aae175c2d6d 0x6b801e1ffc003f8d 0x2d6b801e1ffc003f

def z455 : W := mkw 0x003560ecc1d2d344 0x08003560ecc1d2d3 0x2073e1e1c3c7c754 0xd42073e1e1c3c7c7

def z456 : W := mkw 0xf7ffc00018250000 0x00f7ffc000182500 0x97ffe0003c3fc0b3 0xc397ffe0003c3fc0

def z457 : W := mkw 0x040000021138080e 0x2004000002113808 0x8000000000380020 0x0080000000003800

def z458 : W := mkw 0xffcaae177e2d6d22 0xe4ffcaae177e2d6d 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z459 : W := mkw 0x0daeaebf5d7d7d26 0x040daeaebf5d7d7d 0xffffffffffffffff 0xffffffffffffffff

def z460 : W := mkw 0x3f7d1bfab7fa3a0f 0x213f7d1bfab7fa3a 0xffff1ffffffe3fff 0xbfffff1ffffffe3f

def z461 : W := mkw 0x57db80003aa70000 0x4057db80003aa700 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z462 : W := mkw 0xad2cc89a1139880e 0xa1ad2cc89a113988 0x800ce01e0039c020 0x48800ce01e0039c0

def z463 : W := mkw 0x08002e1744086d22 0x0408002e1744086d 0xfc0ffe1fc03fff3e 0x6efc0ffe1fc03fff

def z464 : W := mkw 0x0482a6075c2d6d22 0x040482a6075c2d6d 0xe403e001fc3fffbc 0x47e403e001fc3fff

def z465 : W := mkw 0xf27571eec1dadb44 0x1bf27571eec1dadb 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z466 : W := mkw 0xf7ffe0ccfbb78000 0xe8f7ffe0ccfbb780 0x9fffe1ffffffc0f3 0xff9fffe1ffffffc0

def z467 : W := mkw 0x3f6c1b9a14282802 0x013f6c1b9a142828 0xdffc1ffe3c3838ab 0xbbdffc1ffe3c3838

def z468 : W := mkw 0xffffca123fbfa802 0xe0ffffca123fbfa8 0xdffffe1e3ffff8fb 0xebdffffe1e3ffff8

def z469 : W := mkw 0x40930661aec63611 0x4240930661aec636 0x64030001ffc63fdc 0x0764030001ffc63f

def z470 : W := mkw 0x3f6c1bba3ffe3e1f 0x613f6c1bba3ffe3e 0xfffc1ffe3ffe3fff 0xbbfffc1ffe3ffe3f

def z471 : W := mkw 0x00116046c08acb40 0x0800116046c08acb 0xfc0fe01fc03fff3e 0x6efc0fe01fc03fff

def z472 : W := mkw 0x08003f77c4487f33 0x0608003f77c4487f 0x68001fffc0003f0c 0x3c68001fffc0003f

def z473 : W := mkw 0x2d3d68fed1fadb4e 0x292d3d68fed1fadb 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z474 : W := mkw 0x0035608e419ac944 0x080035608e419ac9 0x947fe01e03ffc072 0xca947fe01e03ffc0

def z475 : W := mkw 0xfbca9f112e042411 0x57fbca9f112e0424 0x03801e003c000081 0x0103801e003c0000

def z476 : W := mkw 0x000002002e042411 0x40000002002e0424 0x000000003c000080 0x01000000003c0000

def z477 : W := mkw 0xf7ffc6013fb7a400 0xe0f7ffc6013fb7a4 0xfffffe01ffffffff 0xe7fffffe01ffffff

def z478 : W := mkw 0xfffffffdfff7b611 0xfffffffffdfff7b6 0xffffffffffffffff 0xffffffffffffffff

def z479 : W := mkw 0x009306618cc63600 0x00009306618cc636 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z480 : W := mkw 0xffca9f111c252422 0x17ffca9f111c2524 0x03801e003c000081 0x0103801e003c0000

def z481 : W := mkw 0x003560cec19acb44 0x08003560cec19acb 0xa00fe01fc03fc734 0x4ca00fe01fc03fc7

def z482 : W := mkw 0x3b48191000000000 0x013b481910000000 0x03801e0000000001 0x0003801e00000000

def z483 : W := mkw 0x52d3176184403611 0x0252d31761844036 0x7bf31fe1c0003f0f 0xb47bf31fe1c0003f

def z484 : W := mkw 0xffffffddf620200b 0x3fffffffddf62020 0x1bfffffffc000083 0xfd1bfffffffc0000

def z485 : W := mkw 0x0024608e4118c944 0x080024608e4118c9 0xfc0fe01fc03fff3e 0x6efc0fe01fc03fff

def z486 : W := mkw 0xf7ffc060bbf79200 0xe0f7ffc060bbf792 0xffffe1e1ffffffff 0xf7ffffe1e1ffffff

def z487 : W := mkw 0xfbffdd1100000000 0x17fbffdd11000000 0x13fffe0000000003 0xc013fffe00000000

def z488 : W := mkw 0x1fcabf377e6d7d23 0x041fcabf377e6d7d 0xffffffffffffffff 0xffffffffffffffff

def z489 : W := mkw 0x52d33767eece7f11 0x4252d33767eece7f 0xffffffffffffffff 0xffffffffffffffff

def z490 : W := mkw 0x7fffbfffffff7f3f 0x677fffbfffffff7f 0xffffffffffffffff 0xffffffffffffffff

def z491 : W := mkw 0xad2ce8165139c922 0xa4ad2ce8165139c9 0x800ce01e0039c020 0x48800ce01e0039c0

def z492 : W := mkw 0x3b6c3dddc0000000 0x1f3b6c3dddc00000 0x1bfc1fffc0000003 0xbc1bfc1fffc00000

def z493 : W := mkw 0xf2f75761afd6b611 0xe2f2f75761afd6b6 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z494 : W := mkw 0x040002223ffe3e1f 0x60040002223ffe3e 0xe40000003ffe3ffc 0x03e40000003ffe3f

def z495 : W := mkw 0xf3ffc00008878000 0xc0f3ffc000088780 0x13ffe0000007c013 0xc013ffe0000007c0

def z496 : W := mkw 0xc893fdddc0000000 0x1fc893fdddc00000 0x0803ffffc0000000 0x7c0803ffffc00000

def z497 : W := mkw 0x0000002000c21200 0x000000002000c212 0x6400000003c63f5c 0x026400000003c63f

def z498 : W := mkw 0x003560eec1581804 0x08003560eec15818 0xdc7fe1ffc3f8386a 0xfedc7fe1ffc3f838

def z499 : W := mkw 0x0d080a323778380f 0x200d080a32377838 0xdf8c1e1e3ff838eb 0x2bdf8c1e1e3ff838

def z500 : W := mkw 0x003560ecc0c21200 0x08003560ecc0c212 0x7c7fe1ffc3c63f5e 0xfe7c7fe1ffc3c63f

def z501 : W := mkw 0x0d8aae377eef7f33 0x440d8aae377eef7f 0xff8ffe1fffffffff 0x6fff8ffe1fffffff

def z502 : W := mkw 0x52d337efeece7f55 0x4a52d337efeece7f 0x7ff31fffffc63fdf 0xbf7ff31fffffc63f

def z503 : W := mkw 0x3f6c1b983620200b 0x213f6c1b98362020 0x1bfc1ffe3c000083 0xb91bfc1ffe3c0000

def z504 : W := mkw 0x040002203ff7b611 0xe0040002203ff7b6 0xe40000003ffffffc 0x03e40000003fffff

def z505 : W := mkw 0x0035402201dadb44 0x000035402201dadb 0xf47fe00003ffff7e 0xc2f47fe00003ffff

def z506 : W := mkw 0x5fdb1f73beee3e13 0x425fdb1f73beee3e 0xffff1ffffffe3fff 0xbfffff1ffffffe3f

def z507 : W := mkw 0x0082a407480d4d20 0x040082a407480d4d 0xfc0fe01fc03fff3e 0x6efc0fe01fc03fff

def z508 : W := mkw 0x5bdbbf75eec63611 0x465bdbbf75eec636 0x7fffffffffc63fdf 0xff7fffffffffc63f

def z509 : W := mkw 0x0d08aa165c2d6d22 0x040d08aa165c2d6d 0xe40ce01e3c3fffbc 0x4be40ce01e3c3fff

def z510 : W := mkw 0x2daeae9f5d3d6d2e 0x252daeae9f5d3d6d 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z511 : W := mkw 0x098aae154c042400 0x04098aae154c0424 0x7f8ffe1ffc063f9f 0x6f7f8ffe1ffc063f

def z512 : W := mkw 0x2d2c08ba1178180e 0x212d2c08ba117818 0xdc7c01fe03f8386a 0xbadc7c01fe03f838

def z513 : W := mkw 0x0508000010200000 0x0005080000102000 0x978c00003c3800a3 0x03978c00003c3800

def z514 : W := mkw 0x0082000008040000 0x0000820000080400 0x178300003c060093 0x03178300003c0600

def z515 : W := mkw 0xa9aeec9d40000000 0x1da9aeec9d400000 0x1b8ffe1fc0000003 0x6c1b8ffe1fc00000

def z516 : W := mkw 0x56d31763beef7f33 0x4256d31763beef7f 0xfff31fe1ffffffff 0xb7fff31fe1ffffff

def z517 : W := mkw 0x00356044c192c340 0x0800356044c192c3 0xb47fe001c3ffc776 0xc6b47fe001c3ffc7

def z518 : W := mkw 0x376c00003bb78000 0xe0376c00003bb780 0x97fc00003fffc0f3 0x8397fc00003fffc0

def z519 : W := mkw 0x0024400001108000 0x0000244000011080 0x800ce0000039c020 0x40800ce0000039c0

def z520 : W := mkw 0x52d3b765eec77731 0x4652d3b765eec777 0x7ff3ffe1ffc7ffdf 0xf77ff3ffe1ffc7ff

def z521 : W := mkw 0x5fdbae177eaf6d22 0x445fdbae177eaf6d 0xfffffe1fffffffff 0xeffffffe1fffffff

def z522 : W := mkw 0x08001ffb84483e1f 0x0308001ffb84483e 0x68001fffc0003f0c 0x3c68001fffc0003f

def z523 : W := mkw 0xa53de0eed1fbdb44 0xa8a53de0eed1fbdb 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z524 : W := mkw 0x0c001bba3778380f 0x210c001bba377838 0xcc001ffe3ff838e8 0x3bcc001ffe3ff838

def z525 : W := mkw 0x527571eee3dadb55 0x4a527571eee3dadb 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z526 : W := mkw 0x098abdddc0000000 0x1f098abdddc00000 0x1b8fffffc0000003 0x7c1b8fffffc00000

def z527 : W := mkw 0xfbfffffdc4403611 0x1ffbfffffdc44036 0x7bffffffc0003f0f 0xfc7bffffffc0003f

def z528 : W := mkw 0xffffdbba3778380f 0x21ffffdbba377838 0xdffffffe3ff838eb 0xfbdffffffe3ff838

def z529 : W := mkw 0x52f717ebafde3e15 0x4252f717ebafde3e 0xffff1ffffffe3fff 0xbfffff1ffffffe3f

def z530 : W := mkw 0x0000208e40084944 0x080000208e400849 0x0000001e00000000 0x080000001e000000

def z531 : W := mkw 0x0035400000000000 0x0000354000000000 0x107fe00000000002 0xc0107fe000000000

def z532 : W := mkw 0x043562eeddffff66 0x08043562eeddffff 0xfc7fe1fffffffffe 0xfffc7fe1ffffffff

def z533 : W := mkw 0x0024008800000000 0x0000240088000000 0x187c01fe00000002 0xb8187c01fe000000

def z534 : W := mkw 0x5fdb9f71bee73633 0x465fdb9f71bee736 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z535 : W := mkw 0xc082840100000000 0x16c0828401000000 0x0000000000000000 0x0000000000000000

def z536 : W := mkw 0x0011400000828000 0x0000114000008280 0x0003e0000007c010 0x400003e0000007c0

def z537 : W := mkw 0xf7ca80003bb78000 0xe0f7ca80003bb780 0x878000003fffc0f1 0x03878000003fffc0

def z538 : W := mkw 0xf7ffc0003a250000 0xe0f7ffc0003a2500 0x13ffe0003c000083 0xc113ffe0003c0000

def z539 : W := mkw 0xad2ce89e5138080e 0x3dad2ce89e513808 0x800ce01e00380020 0x48800ce01e003800

def z540 : W := mkw 0x003500ea81da1a04 0x00003500ea81da1a 0xfc7f01ffc3fe3f7e 0xbefc7f01ffc3fe3f

def z541 : W := mkw 0x52d3154188860610 0x4252d31541888606 0x3bf31fe1c0060717 0xb43bf31fe1c00607

def z542 : W := mkw 0xffffffffff7d7d2f 0x3fffffffffff7d7d 0xffffffffffffffff 0xffffffffffffffff

def z543 : W := mkw 0x003560eec1dadb44 0x08003560eec1dadb 0x807ce1fe03f9c060 0xd8807ce1fe03f9c0

def z544 : W := mkw 0x08357bfec5dafb4f 0x0908357bfec5dafb 0xfc7fffffc3ffff7e 0xfefc7fffffc3ffff

def z545 : W := mkw 0xadaeee175d3ded22 0xa4adaeee175d3ded 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z546 : W := mkw 0xf2f7c0002b978000 0xe0f2f7c0002b9780 0x0073e00003c7c050 0xc00073e00003c7c0

def z547 : W := mkw 0x0d8aac17582d4d22 0x040d8aac17582d4d 0xa00fe01fc03fc734 0x4ca00fe01fc03fc7

def z548 : W := mkw 0x002460ae4158d944 0x08002460ae4158d9 0xdc7ce1fe03f9f86a 0xfadc7ce1fe03f9f8

def z549 : W := mkw 0x003540ea81dadb44 0x08003540ea81dadb 0xe47001e003ffff7c 0x92e47001e003ffff

def z550 : W := mkw 0x52d31761a6403001 0x0252d31761a64030 0x5ff31fe1ffc038cb 0xb75ff31fe1ffc038

def z551 : W := mkw 0x0d8aac1750294922 0x040d8aac17502949 0x9b8ffe1fc039c023 0x6c9b8ffe1fc039c0

def z552 : W := mkw 0x08003fdfc4086d22 0x1f08003fdfc4086d 0x68001fffc0003f0c 0x3c68001fffc0003f

def z553 : W := mkw 0x2d2c0aba3778380f 0x212d2c0aba377838 0xc40c001e3ff838e8 0x0bc40c001e3ff838

def z554 : W := mkw 0xfffffffffeef7f33 0x5ffffffffffeef7f 0xffffffffffffffff 0xffffffffffffffff

def z555 : W := mkw 0x4093000008860000 0x4040930000088600 0x0003000000060010 0x0000030000000600

def z556 : W := mkw 0x002460eec158db44 0x08002460eec158db 0xe80ce1ffc039ff2c 0x7ce80ce1ffc039ff

def z557 : W := mkw 0x52c217212e443411 0x4252c217212e4434 0x5ff01fe03fc038cb 0xb35ff01fe03fc038

def z558 : W := mkw 0xd2d3d761aec7b611 0xc2d2d3d761aec7b6 0x7ff3ffe1ffc7ffdf 0xf77ff3ffe1ffc7ff

def z559 : W := mkw 0xc0b7e4cdc0000000 0x1ec0b7e4cdc00000 0x187fe1ffc0000002 0xfc187fe1ffc00000

def z560 : W := mkw 0x0908a81440000000 0x040908a814400000 0x000ce01e00000000 0x48000ce01e000000

def z561 : W := mkw 0xf3ffd1c880000000 0x1bf3ffd1c8800000 0x13ffe1e000000003 0xd013ffe1e0000000

def z562 : W := mkw 0x1240000022000000 0x0012400000220000 0x17f000003fc000c3 0x8317f000003fc000

def z563 : W := mkw 0xffffdffbbfffbe1f 0xe3ffffdffbbfffbe 0xffffffffffffffff 0xffffffffffffffff

def z564 : W := mkw 0x0082a6054c056520 0x040082a6054c0565 0x7f83fe01fc07ff9f 0x677f83fe01fc07ff

def z565 : W := mkw 0x040002001c252422 0x00040002001c2524 0x000000003c000080 0x01000000003c0000

def z566 : W := mkw 0x0000002022c21211 0x400000002022c212 0x0000000003c00040 0x000000000003c000

def z567 : W := mkw 0xbf6cfbbe7778380f 0x3dbf6cfbbe777838 0xdffcfffe3ff838eb 0xfbdffcfffe3ff838

def z568 : W := mkw 0x00002044c0004340 0x0800002044c00043 0x20000001c0000704 0x0420000001c00007

def z569 : W := mkw 0x08001b100400200b 0x0108001b10040020 0x00001e0000000000 0x0000001e00000000

def z570 : W := mkw 0x326413a82750300d 0x21326413a8275030 0x5ff01fe03fc038cb 0xb35ff01fe03fc038

def z571 : W := mkw 0x0000000008860610 0x4000000000088606 0x2000000000060714 0x0020000000000607

def z572 : W := mkw 0x56d31761bff7b611 0xe256d31761bff7b6 0xfff31fe1ffffffff 0xb7fff31fe1ffffff

def z573 : W := mkw 0x0082a40540000000 0x040082a405400000 0x0003e001c0000000 0x440003e001c00000

def z574 : W := mkw 0x4d9bae57dcaf6f32 0x464d9bae57dcaf6f 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z575 : W := mkw 0x002400aa01dadb44 0x00002400aa01dadb 0xfc7c01fe03ffff7e 0xbafc7c01fe03ffff

def z576 : W := mkw 0x0011176184c23611 0x020011176184c236 0x7c731fe1c3c63f5e 0xb67c731fe1c3c63f

def z577 : W := mkw 0x3f481bba3668380f 0x213f481bba366838 0x4b801ffe3c003889 0x394b801ffe3c0038

def z578 : W := mkw 0xf2f7f5cdc0000000 0x1ff2f7f5cdc00000 0x0073e1e1c0000000 0xd40073e1e1c00000

def z579 : W := mkw 0x52511761a6c23611 0x4252511761a6c236 0x68701fe1c3c03f4c 0xb468701fe1c3c03f

def z580 : W := mkw 0x5ad31ffbaece3e1f 0x435ad31ffbaece3e 0x7ff31fffffc63fdf 0xbf7ff31fffffc63f

def z581 : W := mkw 0xfbfffddfc0084900 0x1ffbfffddfc00849 0xffffffffc03fff3f 0xfeffffffffc03fff

def z582 : W := mkw 0x0000022004403611 0x0000000220044036 0x6000000000003f0c 0x006000000000003f

def z583 : W := mkw 0xf7ffe044fbb7c340 0xe8f7ffe044fbb7c3 0xb7ffe001ffffc7f7 0xc7b7ffe001ffffc7

def z584 : W := mkw 0xfb7d59d880000000 0x1bfb7d59d8800000 0x1bfc1ffe00000003 0xb81bfc1ffe000000

def z585 : W := mkw 0x0000202641dadb44 0x000000202641dadb 0xfc0fe01fc3ffff7e 0x6efc0fe01fc3ffff

def z586 : W := mkw 0x0800089a0008080e 0x010800089a000808 0x0000001e00000000 0x080000001e000000

def z587 : W := mkw 0x0011404080828240 0x0800114040808282 0x0000000000000000 0x0000000000000000

def z588 : W := mkw 0x08003ffdc4403611 0x1f08003ffdc44036 0x68001fffc0003f0c 0x3c68001fffc0003f

def z589 : W := mkw 0xfbfffddfc118c944 0x1ffbfffddfc118c9 0x9bffffffc039c023 0xfc9bffffffc039c0

def z590 : W := mkw 0x52d3156180c21200 0x0252d3156180c212 0x7ff31fe1c3c63f5f 0xb67ff31fe1c3c63f

def z591 : W := mkw 0xf77d400033b28000 0xe0f77d400033b280 0x97fc00003ff800e3 0x8397fc00003ff800

def z592 : W := mkw 0xfbfffffde6403001 0x1ffbfffffde64030 0x5fffffffffc038cb 0xff5fffffffffc038

def z593 : W := mkw 0xa93de8fec1dadb44 0x1da93de8fec1dadb 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z594 : W := mkw 0x0d8aae175c2d6d22 0x040d8aae175c2d6d 0x838cfe1e3c39c0a1 0x49838cfe1e3c39c0

def z595 : W := mkw 0x1f481b3236683803 0x001f481b32366838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z596 : W := mkw 0xf27560eee3dadb44 0xe8f27560eee3dadb 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z597 : W := mkw 0x3f6c089a3338080e 0x213f6c089a333808 0x97fc001e3ff800e3 0x8b97fc001e3ff800

def z598 : W := mkw 0x52d31541aa860000 0x4252d31541aa8600 0x1ff31fe1ffc600d3 0xb71ff31fe1ffc600

def z599 : W := mkw 0x00116064c0c2d340 0x0800116064c0c2d3 0x7c73e1e1c3c7ff5e 0xf67c73e1e1c3c7ff

def z600 : W := mkw 0xf7ffc00011318000 0xa0f7ffc000113180 0x93ffe0000039c023 0xc093ffe0000039c0

def z601 : W := mkw 0x0000000200084900 0x0000000002000849 0xe4000000003fff3c 0x02e4000000003fff

def z602 : W := mkw 0xf7fff7efffffff55 0xeaf7fff7efffffff 0xffffffffffffffff 0xffffffffffffffff

def z603 : W := mkw 0x0d8aaeffdc6d7f66 0x0c0d8aaeffdc6d7f 0xff8ffffffc3fffbf 0x7fff8ffffffc3fff

def z604 : W := mkw 0x003560cec0084900 0x08003560cec00849 0xfc7fe1ffc03fff3e 0xfefc7fe1ffc03fff

def z605 : W := mkw 0x0024408801108044 0x0800244088011080 0x0000000000000000 0x0000000000000000

def z606 : W := mkw 0xfbdbfd55c0000000 0x1ffbdbfd55c00000 0x0383fe01c0000001 0x440383fe01c00000

def z607 : W := mkw 0x7fee1fbb3f7c3c1f 0x637fee1fbb3f7c3c 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z608 : W := mkw 0xffffce113fb7a422 0xe4ffffce113fb7a4 0x97fffe003fffc0f3 0xc397fffe003fffc0

def z609 : W := mkw 0xc0b7e0eec9dfdb44 0xc8c0b7e0eec9dfdb 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z610 : W := mkw 0xfbffe89c40000000 0x1dfbffe89c400000 0x13ffe01e00000003 0xc813ffe01e000000

def z611 : W := mkw 0x52c21761ae443611 0x4252c21761ae4436 0x6b801fe1fc003f8d 0x356b801fe1fc003f

def z612 : W := mkw 0xa92ce89e4118c944 0x1da92ce89e4118c9 0x800ce01e0039c020 0x48800ce01e0039c0

def z613 : W := mkw 0xf7ee80003b350000 0xe0f7ee80003b3500 0x97fc00003ff800e3 0x8397fc00003ff800

def z614 : W := mkw 0x0d08a81650294922 0x040d08a816502949 0xfc0fe01fc03fff3e 0x6efc0fe01fc03fff

def z615 : W := mkw 0x7fff7ffffffeff5f 0x6b7fff7ffffffeff 0xffffffffffffffff 0xffffffffffffffff

def z616 : W := mkw 0x2d2c0a9a1538280e 0x212d2c0a9a153828 0xdf8c1e1e3c3838ab 0x2bdf8c1e1e3c3838

def z617 : W := mkw 0x5ad33f77eece7f33 0x465ad33f77eece7f 0x7ff31fffffc63fdf 0xbf7ff31fffffc63f

def z618 : W := mkw 0xffcabf175c2d6d22 0x17ffcabf175c2d6d 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z619 : W := mkw 0xf275400000000000 0x00f2754000000000 0x0070000000000000 0x8000700000000000

def z620 : W := mkw 0xe9bfecddc0000000 0x1fe9bfecddc00000 0x000fe01fc0000000 0x4c000fe01fc00000

def z621 : W := mkw 0xf3ffc0002a860000 0x40f3ffc0002a8600 0x17ffe0003fc600d3 0xc317ffe0003fc600

def z622 : W := mkw 0x52d30060aac61200 0x4052d30060aac612 0x7ff301e1ffc63fdf 0xb77ff301e1ffc63f

def z623 : W := mkw 0x52f760eeebdedb44 0x4852f760eeebdedb 0xffffe1ffffffffff 0xffffffe1ffffffff

def z624 : W := mkw 0x0c002e175c2d6d22 0x040c002e175c2d6d 0xec001e1ffc3fffbc 0x2fec001e1ffc3fff

def z625 : W := mkw 0x3feebf9f5c2d6d22 0x053feebf9f5c2d6d 0xfffffffffc3fffbf 0xfffffffffffc3fff

def z626 : W := mkw 0x7bff1ff9aec63611 0x437bff1ff9aec636 0x7fff1fffffc63fdf 0xbf7fff1fffffc63f

def z627 : W := mkw 0x0011006281dadb44 0x000011006281dadb 0xfc7301e1c3ffff7e 0xb6fc7301e1c3ffff

def z628 : W := mkw 0xf27551e881d29244 0x1bf27551e881d292 0x007001e003c00040 0x90007001e003c000

def z629 : W := mkw 0x1240112022401001 0x0012401120224010 0x007001e003c00040 0x90007001e003c000

def z630 : W := mkw 0xf2f755c980000000 0x1bf2f755c9800000 0x1bf31fe1c0000003 0xb41bf31fe1c00000

def z631 : W := mkw 0x0d8a8e131c2d6d22 0x040d8a8e131c2d6d 0xe7801e003c3fffbd 0x03e7801e003c3fff

def z632 : W := mkw 0x8000c00000018000 0x808000c000000180 0x0000e0000001c000 0x400000e0000001c0

def z633 : W := mkw 0x52d37765eec6f751 0x4a52d37765eec6f7 0x7ff3ffe1ffc7ffdf 0xf77ff3ffe1ffc7ff

def z634 : W := mkw 0x00116066c1dadb44 0x0800116066c1dadb 0xe403e001c3ffff7c 0x46e403e001c3ffff

def z635 : W := mkw 0x52d31741ae042411 0x4252d31741ae0424 0x1bf31fe1fc000083 0xb51bf31fe1fc0000

def z636 : W := mkw 0x52d31561a2c21211 0x4252d31561a2c212 0x1bf31fe1c3c00043 0xb41bf31fe1c3c000

def z637 : W := mkw 0x0d8aae1754282802 0x040d8aae17542828 0xdf8ffe1ffc3838ab 0x6fdf8ffe1ffc3838

def z638 : W := mkw 0xfbeefd9d40000000 0x1ffbeefd9d400000 0x038cfe1e00000001 0x48038cfe1e000000

def z639 : W := mkw 0xf27551e8a350100d 0x3bf27551e8a35010 0x007001e003c00040 0x90007001e003c000

def z640 : W := mkw 0x3f481b123628280b 0x213f481b12362828 0xdf8c1e1e3c3838ab 0x2bdf8c1e1e3c3838

def z641 : W := mkw 0x09bfecffc1dadb44 0x0c09bfecffc1dadb 0xffffffffc3ffff7f 0xfeffffffffc3ffff

def z642 : W := mkw 0x0011004080000000 0x0000110040800000 0x187301e1c0000002 0xb4187301e1c00000

def z643 : W := mkw 0xfffffddfd138080e 0x3ffffffddfd13808 0x9bffffffc0380023 0xfc9bffffffc03800

def z644 : W := mkw 0x202400880110000c 0x2120240088011000 0x0000000000000000 0x0000000000000000

def z645 : W := mkw 0x0d081bba1468380f 0x010d081bba146838 0xdf8c1ffe3c3838ab 0x3bdf8c1ffe3c3838

def z646 : W := mkw 0x4093044180000000 0x0240930441800000 0x00030001c0000000 0x0400030001c00000

def z647 : W := mkw 0x164013223778380f 0x2016401322377838 0xdff01fe03ff838eb 0xb3dff01fe03ff838

def z648 : W := mkw 0x00001761aec63611 0x4200001761aec636 0x6c001fe1ffc63fdc 0x376c001fe1ffc63f

def z649 : W := mkw 0x002460ae41dadb44 0x08002460ae41dadb 0xe40ce01e03ffff7c 0x4ae40ce01e03ffff

def z650 : W := mkw 0xfbffddd980000000 0x1ffbffddd9800000 0x03f01fe000000001 0x9003f01fe0000000

def z651 : W := mkw 0xffffeeffffffff66 0xecffffeeffffffff 0xffffffffffffffff 0xffffffffffffffff

def z652 : W := mkw 0x77ff00003bb60000 0x6077ff00003bb600 0x97ff00003ffe00f3 0x8397ff00003ffe00

def z653 : W := mkw 0x52f75761afd6b611 0x4252f75761afd6b6 0xffffffe1ffffffff 0xf7ffffffe1ffffff

def z654 : W := mkw 0x058aa006582d4900 0x00058aa006582d49 0xff8fe01ffc3fffbf 0x6fff8fe01ffc3fff

def z655 : W := mkw 0x3b6c1bba0448380f 0x013b6c1bba044838 0x5bfc1ffe0000380b 0xb85bfc1ffe000038

def z656 : W := mkw 0xfbfffdfdc1d29244 0x1ffbfffdfdc1d292 0x1bffffffc3c00043 0xfc1bffffffc3c000

def z657 : W := mkw 0xd2d3f545c0000000 0x1ed2d3f545c00000 0x1bf3ffe1c0000003 0xf41bf3ffe1c00000

def z658 : W := mkw 0x0d08aa1654296922 0x040d08aa16542969 0xdf8cfe1e3c39f8ab 0x6bdf8cfe1e3c39f8

def z659 : W := mkw 0x5fdbbf57dc2d6d22 0x065fdbbf57dc2d6d 0xfffffffffc3fffbf 0xfffffffffffc3fff

def z660 : W := mkw 0x52f757e9afd6b655 0x4a52f757e9afd6b6 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z661 : W := mkw 0xf7ffc0e8bbf79244 0xe8f7ffc0e8bbf792 0x97ffe1e03fffc0f3 0xd397ffe1e03fffc0

def z662 : W := mkw 0x3f6c19ba3378180f 0x213f6c19ba337818 0x807c01fe03f80060 0x98807c01fe03f800

def z663 : W := mkw 0xffffffdddc252422 0x1fffffffdddc2524 0x1bfffffffc000083 0xfd1bfffffffc0000

def z664 : W := mkw 0xfbffec1540000000 0x04fbffec15400000 0x1bfffe1fc0000003 0xec1bfffe1fc00000

def z665 : W := mkw 0x0024608c40000000 0x080024608c400000 0x000ce01e00000000 0x48000ce01e000000

def z666 : W := mkw 0xa024408800000000 0x19a0244088000000 0x0000000000000000 0x0000000000000000

def z667 : W := mkw 0x043560eefbffdb44 0xe8043560eefbffdb 0xfc7fe1fffffffffe 0xfffc7fe1ffffffff

def z668 : W := mkw 0x098a8c1100000000 0x04098a8c11000000 0x03801e0000000001 0x0003801e00000000

def z669 : W := mkw 0x0d8aa816582d4922 0x040d8aa816582d49 0x978fe01e3c3fc0b3 0x4b978fe01e3c3fc0

def z670 : W := mkw 0xf27551e8a2c21211 0x5bf27551e8a2c212 0x007001e003c00040 0x90007001e003c000

def z671 : W := mkw 0x3240110022000009 0x2132401100220000 0x0000000000000000 0x0000000000000000

def z672 : W := mkw 0xf7db80003aa70000 0xe0f7db80003aa700 0x17f300003fc600d3 0x8317f300003fc600

def z673 : W := mkw 0xc59bc00018a78000 0xc0c59bc00018a780 0x978fe0003c3fc0b3 0x43978fe0003c3fc0

def z674 : W := mkw 0x3f7d5bfab7faba4f 0x293f7d5bfab7faba 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z675 : W := mkw 0x0000000008054520 0x0000000000080545 0x200000000007c714 0x00200000000007c7

def z676 : W := mkw 0xffffc89a3bbf880e 0xe1ffffc89a3bbf88 0x97ffe01e3fffc0f3 0xcb97ffe01e3fffc0

def z677 : W := mkw 0x2d2c1bba1578380f 0x212d2c1bba157838 0xc80c1ffe00383828 0x38c80c1ffe003838

def z678 : W := mkw 0xf7ca80003a250000 0xe0f7ca80003a2500 0x978fe0003c3fc0b3 0x43978fe0003c3fc0

def z679 : W := mkw 0x52c217212ec63611 0x4252c217212ec636 0x67801e003fc63fdd 0x0367801e003fc63f

def z680 : W := mkw 0x3f6c1bba37fafb4f 0x213f6c1bba37fafb 0xfffc1ffe3fffffff 0xbbfffc1ffe3fffff

def z681 : W := mkw 0xf7ffe445fbb78000 0xfef7ffe445fbb780 0x97ffe001ffffc0f3 0xc797ffe001ffffc0

def z682 : W := mkw 0x08241bba0558380f 0x0108241bba055838 0xdc7c1ffe03f8386a 0xbadc7c1ffe03f838

def z683 : W := mkw 0x0d082e1754286d22 0x040d082e1754286d 0xff8c1e1ffc383faf 0x2fff8c1e1ffc383f

def z684 : W := mkw 0x08822e174c0c6d22 0x0408822e174c0c6d 0x7f831e1ffc063f9f 0x2f7f831e1ffc063f

def z685 : W := mkw 0x0dbfee175dbfed22 0x040dbfee175dbfed 0xfffffe1fffffffff 0xeffffffe1fffffff

def z686 : W := mkw 0x040000223bffdb44 0xe0040000223bffdb 0xe40000003ffffffc 0x03e40000003fffff

def z687 : W := mkw 0x52d31561aac61611 0x4252d31561aac616 0x207301e1c3c60754 0x94207301e1c3c607

def z688 : W := mkw 0xc0b7e4efc1dadb44 0x1ec0b7e4efc1dadb 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z689 : W := mkw 0x0000002001d29244 0x000000002001d292 0x0000000003c00040 0x000000000003c000

def z690 : W := mkw 0xfbdb9f71aec63611 0x57fbdb9f71aec636 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z691 : W := mkw 0x3f6c3bfef7787b4f 0x293f6c3bfef7787b 0xfffc1ffffff83fef 0xbffffc1ffffff83f

def z692 : W := mkw 0xc99bec55c0000000 0x1ec99bec55c00000 0x1b8ffe1fc0000003 0x6c1b8ffe1fc00000

def z693 : W := mkw 0x003560ecc1d29244 0x08003560ecc1d292 0x187fe1ffc3c00042 0xfc187fe1ffc3c000

def z694 : W := mkw 0x0024008a01180804 0x000024008a011808 0x800c001e00380020 0x08800c001e003800

def z695 : W := mkw 0x040000003a250000 0xe0040000003a2500 0x000000003c000080 0x01000000003c0000

def z696 : W := mkw 0x8000e00440000000 0x1c8000e004400000 0x0000e00000000000 0x400000e000000000

def z697 : W := mkw 0xc011404080000000 0x1ac0114040800000 0x0000000000000000 0x0000000000000000

def z698 : W := mkw 0x52511360a6c23211 0x4252511360a6c232 0x5ff01fe03fc038cb 0xb35ff01fe03fc038

def z699 : W := mkw 0xf3ffe445c0000000 0x1ef3ffe445c00000 0x13ffe001c0000003 0xc413ffe001c00000

def z700 : W := mkw 0x5fffffffffffff77 0x4e5fffffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z701 : W := mkw 0x003540c880000000 0x08003540c8800000 0x007001e000000000 0x90007001e0000000

def z702 : W := mkw 0x0000116080401211 0x0200001160804012 0x000001e000000000 0x10000001e0000000

def z703 : W := mkw 0xffffec157bb78000 0xe4ffffec157bb780 0x9ffffe1fffffc0f3 0xef9ffffe1fffffc0

def z704 : W := mkw 0x3a641bba2758380f 0x213a641bba275838 0x48701ffe03c03848 0xb848701ffe03c038

def z705 : W := mkw 0xad2ce89e50294922 0x1dad2ce89e502949 0x800ce01e0039c020 0x48800ce01e0039c0

def z706 : W := mkw 0x3f6c1ffbb7783e1f 0x233f6c1ffbb7783e 0xfffc1ffffff83fef 0xbffffc1ffffff83f

def z707 : W := mkw 0x5f59b976f2eb5b33 0x465f59b976f2eb5b 0x807ce1fe03f9c060 0xd8807ce1fe03f9c0

def z708 : W := mkw 0xf7ffd1003bb78000 0xe0f7ffd1003bb780 0x9fffffe03fffc0f3 0xf39fffffe03fffc0

def z709 : W := mkw 0x093d68dcc0000000 0x08093d68dcc00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z710 : W := mkw 0x3b7d7dddc0000000 0x1f3b7d7dddc00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z711 : W := mkw 0x040002223779b80f 0xa0040002223779b8 0xc40000003ff9f8e8 0x03c40000003ff9f8

def z712 : W := mkw 0xad2ce89e5138c94e 0x3dad2ce89e5138c9 0x800ce01e0039c020 0x48800ce01e0039c0

def z713 : W := mkw 0xa52cc00033318000 0xa0a52cc000333180 0x840ce0003ff9c0e0 0x43840ce0003ff9c0

def z714 : W := mkw 0xf7ffc4013bb78420 0xe4f7ffc4013bb784 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z715 : W := mkw 0xc03560eec1dadb44 0x1ac03560eec1dadb 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z716 : W := mkw 0x08113dddc0000000 0x1f08113dddc00000 0x18731fffc0000002 0xbc18731fffc00000

def z717 : W := mkw 0x1b48191000000000 0x001b481910000000 0x1bfc1ffe00000003 0xb81bfc1ffe000000

def z718 : W := mkw 0x4093a445c8860610 0x464093a445c88606 0x2003e001c0060714 0x442003e001c00607

def z719 : W := mkw 0xffffddd9bbb78000 0xe3ffffddd9bbb780 0x9fffffffffffc0f3 0xff9fffffffffffc0

def z720 : W := mkw 0x041140003bb78000 0xe0041140003bb780 0x8403e0003fffc0f0 0x438403e0003fffc0

def z721 : W := mkw 0xc093e445c887c340 0xdec093e445c887c3 0x2003e001c007c714 0x442003e001c007c7

def z722 : W := mkw 0xfbdbbd55c0000000 0x17fbdbbd55c00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z723 : W := mkw 0xad2ce89e5139c94e 0xa9ad2ce89e5139c9 0x800ce01e0039c020 0x48800ce01e0039c0

def z724 : W := mkw 0xffffd9d8bbb78000 0xfbffffd9d8bbb780 0x9ffffffe3fffc0f3 0xfb9ffffffe3fffc0

def z725 : W := mkw 0x6dbf0cdb99be0e1e 0x636dbf0cdb99be0e 0xa00f001fc03e0734 0x0ca00f001fc03e07

def z726 : W := mkw 0x409306618cc63610 0x42409306618cc636 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z727 : W := mkw 0xfffffd9d7bb78000 0xe5fffffd9d7bb780 0x9fffffffffffc0f3 0xff9fffffffffffc0

def z728 : W := mkw 0xfa756e17679aed22 0xe4fa756e17679aed 0x68701e1fc3c03f4c 0xac68701e1fc3c03f

def z729 : W := mkw 0xc493e667f778380f 0x3ec493e667f77838 0xc403e001fff838e8 0x47c403e001fff838

def z730 : W := mkw 0x0dbfcef99df7b666 0x0c0dbfcef99df7b6 0x03f01fe03fc000c1 0x9103f01fe03fc000

def z731 : W := mkw 0x3f7d79dcf3b28000 0x293f7d79dcf3b280 0x9fffffffffffc0f3 0xff9fffffffffffc0

def z732 : W := mkw 0xfffffdddf3b28000 0xfffffffdddf3b280 0x9ffffffffff800e3 0xff9ffffffffff800

def z733 : W := mkw 0xa52cd7619571b611 0xa2a52cd7619571b6 0xe80cffe1c039ff2c 0x74e80cffe1c039ff

def z734 : W := mkw 0x009317618cc63611 0x02009317618cc636 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z735 : W := mkw 0xc03560eec1dadb44 0xc8c03560eec1dadb 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z736 : W := mkw 0x2d2ce89e5139c96e 0x2d2d2ce89e5139c9 0x800ce01e0039c020 0x48800ce01e0039c0

def z737 : W := mkw 0xfbca9d3301dadb44 0x17fbca9d3301dadb 0xe7801e0003ffff7d 0x02e7801e0003ffff

def z738 : W := mkw 0x3a641bba2758380f 0x213a641bba275838 0x5ff01ffe3fc038cb 0xbb5ff01ffe3fc038

def z739 : W := mkw 0xc893dbba0ccfb80f 0xc1c893dbba0ccfb8 0x4803fffe0007f818 0x784803fffe0007f8

def z740 : W := mkw 0x40932445c8864710 0x4240932445c88647 0x2003e001c007c714 0x442003e001c007c7

def z741 : W := mkw 0x127551e8a3d29245 0x08127551e8a3d292 0x007001e003c00040 0x90007001e003c000

def z742 : W := mkw 0x0024008801100000 0x0000240088011000 0x9c7c01fe03f80062 0xba9c7c01fe03f800

def z743 : W := mkw 0x3f6c1b983730200b 0x213f6c1b98373020 0x9ffc1ffe3ff800e3 0xbb9ffc1ffe3ff800

def z744 : W := mkw 0x2d2c289e5138492e 0x252d2c289e513849 0x800c001e00380020 0x08800c001e003800

def z745 : W := mkw 0x12d31761aec63601 0x0012d31761aec636 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z746 : W := mkw 0xad2ce89e5139c92e 0xa5ad2ce89e5139c9 0x800ce01e0039c020 0x48800ce01e0039c0

def z747 : W := mkw 0xfb7d599823928000 0xe1fb7d5998239280 0x1bfc1ffe03c00043 0xb81bfc1ffe03c000

def z748 : W := mkw 0xfbfffdddc0004100 0x1ffbfffdddc00041 0x3bffffffc007c717 0xfc3bffffffc007c7

def z749 : W := mkw 0xffffd9103bb78000 0xe1ffffd9103bb780 0x97fffe003fffc0f3 0xc397fffe003fffc0

def z750 : W := mkw 0x7b7d19d880000000 0x037b7d19d8800000 0x1bfc1ffe00000003 0xb81bfc1ffe000000

def z751 : W := mkw 0x52d311002a860000 0x4052d311002a8600 0x1ff31fe03fc600d3 0xb31ff31fe03fc600

def z752 : W := mkw 0x08002ebf44487d26 0x0408002ebf44487d 0x68001fffc0003f0c 0x3c68001fffc0003f

def z753 : W := mkw 0x002420ae41dadb44 0x00002420ae41dadb 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z754 : W := mkw 0x0800399c40000000 0x1d0800399c400000 0x08001ffe00000000 0x3808001ffe000000

def z755 : W := mkw 0xa92ceabc6ec63611 0x5da92ceabc6ec636 0x640ce01e3fc63fdc 0x4b640ce01e3fc63f

def z756 : W := mkw 0x00930661aec63611 0x4000930661aec636 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z757 : W := mkw 0x040002223fffff55 0xe0040002223fffff 0xe40000003ffffffc 0x03e40000003fffff

def z758 : W := mkw 0x1fca9f113e252423 0x041fca9f113e2524 0x03801e003c000081 0x0103801e003c0000

def z759 : W := mkw 0x52511761a6c23611 0x4252511761a6c236 0x7ff01fe1ffc03fcf 0xb77ff01fe1ffc03f

def z760 : W := mkw 0xfaf77dddc0000000 0x1ffaf77dddc00000 0x1bf31fffc0000003 0xbc1bf31fffc00000

def z761 : W := mkw 0x040002223fff7f3f 0x60040002223fff7f 0xe40000003ffffffc 0x03e40000003fffff

def z762 : W := mkw 0x040002223f7c3c0f 0x20040002223f7c3c 0xe40000003ffe3ffc 0x03e40000003ffe3f

def z763 : W := mkw 0xbb6c599800000000 0x19bb6c5998000000 0x1bfc1ffe00000003 0xb81bfc1ffe000000

def z764 : W := mkw 0x1240172126403401 0x0012401721264034 0x7ff01fe1ffc03fcf 0xb77ff01fe1ffc03f

def z765 : W := mkw 0x0d082e1754286d22 0x040d082e1754286d 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z766 : W := mkw 0xf7dbc0003bb78000 0xe0f7dbc0003bb780 0x8783e0003fffc0f1 0x438783e0003fffc0

def z767 : W := mkw 0x52c21761ae443611 0x4252c21761ae4436 0x7ff01fe1ffc03fcf 0xb77ff01fe1ffc03f

def z768 : W := mkw 0xfbfffdddc8050000 0x1ffbfffdddc80500 0x1bffffffc007c013 0xfc1bffffffc007c0

def z769 : W := mkw 0xbf6c5bba3778b80f 0xa1bf6c5bba3778b8 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z770 : W := mkw 0x2d080a323778380f 0x212d080a32377838 0xc40000003ff838e8 0x03c40000003ff838

def z771 : W := mkw 0x40932445c8860610 0x5e40932445c88606 0x20030001c0060714 0x0420030001c00607

def z772 : W := mkw 0xfffff9dcfbb78000 0xe9fffff9dcfbb780 0x9fffffffffffc0f3 0xff9fffffffffffc0

def z773 : W := mkw 0xf7caa0eefa6d5b44 0xe8f7caa0eefa6d5b 0x6b8001fffc003f8d 0x3d6b8001fffc003f

def z774 : W := mkw 0x1f481b323778380f 0x201f481b32377838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z775 : W := mkw 0x3f6c199811300000 0x213f6c1998113000 0x9bfc1ffe00380023 0xb89bfc1ffe003800

def z776 : W := mkw 0x7bff7dddc0000000 0x0b7bff7dddc00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z777 : W := mkw 0x3f481bba3668380f 0x213f481bba366838 0x5ff01ffe3fc038cb 0xbb5ff01ffe3fc038

def z778 : W := mkw 0x001120eec0ca5b44 0x08001120eec0ca5b 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z779 : W := mkw 0x3f6c1bb837703001 0x213f6c1bb8377030 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z780 : W := mkw 0x3b7d599801928000 0x013b7d5998019280 0x9ffffffe03ffc073 0xfa9ffffffe03ffc0

def z781 : W := mkw 0xe9bffdddc0000000 0x1fe9bffdddc00000 0x080fffffc0000000 0x7c080fffffc00000

def z782 : W := mkw 0xf6f7c0003bb78000 0xe0f6f7c0003bb780 0x8473e0003fffc0f0 0xc38473e0003fffc0

def z783 : W := mkw 0xffee9d993b350000 0xf7ffee9d993b3500 0x9ffc1ffe3ff800e3 0xbb9ffc1ffe3ff800

def z784 : W := mkw 0x058a82223f7d380f 0x20058a82223f7d38 0xd78fe0003ffff8fb 0x43d78fe0003ffff8

def z785 : W := mkw 0x72d31761aec63619 0x6372d31761aec636 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z786 : W := mkw 0xfa757ddde3928000 0xfffa757ddde39280 0x08701fffc3c00040 0xbc08701fffc3c000

def z787 : W := mkw 0xfbffd99808878000 0xc1fbffd998088780 0x1bfffffe0007c013 0xf81bfffffe0007c0

def z788 : W := mkw 0x0000022204487f66 0x000000022204487f 0x6000000000003f0c 0x006000000000003f

def z789 : W := mkw 0xf7ffc0003bb78610 0xe0f7ffc0003bb786 0xb7ffe0003fffc7f7 0xc3b7ffe0003fffc7

def z790 : W := mkw 0xf7ffc00019b78000 0x00f7ffc00019b780 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z791 : W := mkw 0x08003d55c0000000 0x0608003d55c00000 0x08001fffc0000000 0x3c08001fffc00000

def z792 : W := mkw 0x3a643dddc0000000 0x1f3a643dddc00000 0x08701fffc0000000 0xbc08701fffc00000

def z793 : W := mkw 0x000002222ece7f33 0x40000002222ece7f 0x640000003fc63fdc 0x03640000003fc63f

def z794 : W := mkw 0x0000066184403611 0x0200000661844036 0x60000001c0003f0c 0x0460000001c0003f

def z795 : W := mkw 0x000002222ece7f11 0x40000002222ece7f 0xe40000003ffffffc 0x03e40000003fffff

def z796 : W := mkw 0xad8aae175c2d6d22 0xa4ad8aae175c2d6d 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z797 : W := mkw 0x3bfffdddc0000000 0x0d3bfffdddc00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z798 : W := mkw 0x040002223779792f 0x2004000222377979 0xc40000003ff9f8e8 0x03c40000003ff9f8

def z799 : W := mkw 0x08002e77c4487f22 0x0408002e77c4487f 0x68001fffc0003f0c 0x3c68001fffc0003f

def z800 : W := mkw 0x08247dddc0000000 0x1f08247dddc00000 0x080cffffc0000000 0x7c080cffffc00000

def z801 : W := mkw 0xff6c1bba3778380f 0x33ff6c1bba377838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z802 : W := mkw 0xa93dfdddc0000000 0x1fa93dfdddc00000 0x187fffffc0000002 0xfc187fffffc00000

def z803 : W := mkw 0x00356066c1dadb00 0x0000356066c1dadb 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z804 : W := mkw 0x3f6c3dddf3300000 0x3f3f6c3dddf33000 0x9ffc1ffffff800e3 0xbf9ffc1ffffff800

def z805 : W := mkw 0x000033eec4487b45 0x08000033eec4487b 0x68001fffc0003f0c 0x3c68001fffc0003f

def z806 : W := mkw 0xf2d31761aec63611 0x53f2d31761aec636 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z807 : W := mkw 0xfa403dddc0000000 0x1ffa403dddc00000 0x08001fffc0000000 0x3c08001fffc00000

def z808 : W := mkw 0xfbfffdddc8040000 0x1ffbfffdddc80400 0x1ffffffffc060093 0xff1ffffffffc0600

def z809 : W := mkw 0x3f6c5bba3778b84f 0x293f6c5bba3778b8 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z810 : W := mkw 0xf7ffc2223fffff55 0xe0f7ffc2223fffff 0xf7ffe0003fffffff 0xc3f7ffe0003fffff

def z811 : W := mkw 0xfffffdddd9358000 0xbffffffdddd93580 0x9ffffffffc3fc0b3 0xff9ffffffffc3fc0

def z812 : W := mkw 0x00116066c0cadb44 0x0800116066c0cadb 0x6003e001c007ff1c 0x446003e001c007ff

def z813 : W := mkw 0xfbfffddde2000000 0x1ffbfffddde20000 0x1fffffffffc000c3 0xff1fffffffffc000

def z814 : W := mkw 0xfffffdddf3318000 0xbffffffdddf33180 0x9ffffffffff9c0e3 0xff9ffffffffff9c0

def z815 : W := mkw 0x5bdbbd55c8874730 0x465bdbbd55c88747 0x3bffffffc007c717 0xfc3bffffffc007c7

def z816 : W := mkw 0xffca9f113e252422 0xf7ffca9f113e2524 0x03801e003c000081 0x0103801e003c0000

def z817 : W := mkw 0xfbdbfdddc0000000 0x1ffbdbfdddc00000 0x0b83ffffc0000001 0x7c0b83ffffc00000

def z818 : W := mkw 0xfffffdddf2200000 0x3ffffffdddf22000 0x1bfffffffc000083 0xfd1bfffffffc0000

def z819 : W := mkw 0xfbfffdddc0828000 0xdffbfffdddc08280 0x1bffffffc0000003 0xfc1bffffffc00000

def z820 : W := mkw 0xfbfffdddc0000000 0x1ffbfffdddc00000 0x7fffffffc0063f1f 0xfe7fffffffc0063f

def z821 : W := mkw 0x08002cddc0000000 0x0c08002cddc00000 0x08001fffc0000000 0x3c08001fffc00000

def z822 : W := mkw 0x000026efc4487f44 0x08000026efc4487f 0x68001fffc0003f0c 0x3c68001fffc0003f

def z823 : W := mkw 0xc493c2223fffb80f 0xe0c493c2223fffb8 0xc403e0003ffff8f8 0x43c403e0003ffff8

def z824 : W := mkw 0x0000022204487f55 0x000000022204487f 0x6000000000003f0c 0x006000000000003f

def z825 : W := mkw 0x0000022205dafb4f 0x000000022205dafb 0xe400000003ffff7c 0x02e400000003ffff

def z826 : W := mkw 0xc093e445c8878610 0xdec093e445c88786 0x2003e001c007c714 0x442003e001c007c7

def z827 : W := mkw 0xfbfffdddc1108044 0x1ffbfffdddc11080 0x1bffffffc0000003 0xfc1bffffffc00000

def z828 : W := mkw 0x098aacddc0000000 0x0c098aacddc00000 0x1b8fffffc0000003 0x7c1b8fffffc00000

def z829 : W := mkw 0xfbfffdddc8050420 0x1ffbfffdddc80504 0x1bffffffc0000003 0xfc1bffffffc00000

def z830 : W := mkw 0xfaf7fdddc0000000 0x1ffaf7fdddc00000 0x0873ffffc0000000 0xfc0873ffffc00000

def z831 : W := mkw 0x52511360a6c23211 0x4252511360a6c232 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z832 : W := mkw 0xc093e445c8874730 0x5ec093e445c88747 0x2003e001c007c714 0x442003e001c007c7

def z833 : W := mkw 0xf7eec0003b358000 0xe0f7eec0003b3580 0x97fce0003ff9c0e3 0xc397fce0003ff9c0

def z834 : W := mkw 0x08357dddc1928000 0x1f08357dddc19280 0x9c7fffffc3ffc072 0xfe9c7fffffc3ffc0

def z835 : W := mkw 0x57db80003bb78000 0xe057db80003bb780 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z836 : W := mkw 0xffffdff9bff7b611 0xe3ffffdff9bff7b6 0xffffffffffffffff 0xffffffffffffffff

def z837 : W := mkw 0x08002afec4487b46 0x0808002afec4487b 0x68001fffc0003f0c 0x3c68001fffc0003f

def z838 : W := mkw 0x52d31761a6403611 0x0252d31761a64036 0x7ff31fe1ffc03fcf 0xb77ff31fe1ffc03f

def z839 : W := mkw 0xffcabdddfa250000 0xffffcabdddfa2500 0x0b801ffffc000081 0x3d0b801ffffc0000

def z840 : W := mkw 0x3b6c399c40000000 0x013b6c399c400000 0x1bffffffc0000003 0xfc1bffffffc00000

def z841 : W := mkw 0xf7db80003aa70000 0xe0f7db80003aa700 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z842 : W := mkw 0x08822e174c0c6d22 0x0408822e174c0c6d 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z843 : W := mkw 0xbb7df9dcc0000000 0x1dbb7df9dcc00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z844 : W := mkw 0x002420eec1585b44 0x08002420eec1585b 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z845 : W := mkw 0xffffc8103bb78000 0xe0ffffc8103bb780 0x9ffffe1e3fffc0f3 0xeb9ffffe1e3fffc0

def z846 : W := mkw 0x364013223778380f 0x2136401322377838 0xc40000003ff838e8 0x03c40000003ff838

def z847 : W := mkw 0xc093e445c887c520 0xdec093e445c887c5 0x2003e001c007c714 0x442003e001c007c7

def z848 : W := mkw 0x0400022237faba4f 0x200400022237faba 0xc40000003ff838e8 0x03c40000003ff838

def z849 : W := mkw 0xcd8aae175c2d6d22 0x16cd8aae175c2d6d 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z850 : W := mkw 0x048280003bb78000 0xe0048280003bb780 0x8403e0003fffc0f0 0x438403e0003fffc0

def z851 : W := mkw 0x0400022215fafb46 0x000400022215fafb 0xe40000003ffffffc 0x03e40000003fffff

def z852 : W := mkw 0x040002223ffe380f 0x60040002223ffe38 0xc40000003ffe38f8 0x03c40000003ffe38

def z853 : W := mkw 0x1264118800000000 0x0012641188000000 0x1bfc1ffe00000003 0xb81bfc1ffe000000

def z854 : W := mkw 0xfffffdddfbb78610 0xfffffffdddfbb786 0xbfffffffffffc7f7 0xffbfffffffffffc7

def z855 : W := mkw 0x042402223778380f 0x2004240222377838 0xd47c00003ff838ea 0x83d47c00003ff838

def z856 : W := mkw 0x126413a826403001 0x00126413a8264030 0x5ffc1ffe3fc038cb 0xbb5ffc1ffe3fc038

def z857 : W := mkw 0xc9bfecddc0000000 0x1ec9bfecddc00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z858 : W := mkw 0xfbfffdddc886c750 0x5ffbfffdddc886c7 0x3bffffffc007c717 0xfc3bffffffc007c7

def z859 : W := mkw 0xc093e445c8860000 0x5ec093e445c88600 0x0003e001c0060010 0x440003e001c00600

def z860 : W := mkw 0xfbffdd9900000000 0x17fbffdd99000000 0x1bfffffe00000003 0xf81bfffffe000000

def z861 : W := mkw 0x0d8aae1754286902 0x040d8aae17542869 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z862 : W := mkw 0xffca9f113e25242b 0xe5ffca9f113e2524 0x03801e003c000081 0x0103801e003c0000

def z863 : W := mkw 0x1a40199800000000 0x011a401998000000 0x1bf01ffe00000003 0xb81bf01ffe000000

def z864 : W := mkw 0xf7ffc0003bb78000 0xe0f7ffc0003bb780 0x83fce0003ff9c0e1 0xc183fce0003ff9c0

def z865 : W := mkw 0x0482a6277f7d7d2f 0x240482a6277f7d7d 0xe403e001fffffffc 0x47e403e001ffffff

def z866 : W := mkw 0x0d8aac17582d4900 0x040d8aac17582d49 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z867 : W := mkw 0x124013aa26483805 0x00124013aa264838 0x5ff01ffe3fc038cb 0xbb5ff01ffe3fc038

def z868 : W := mkw 0xf7ffd1003bb78000 0xf3f7ffd1003bb780 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z869 : W := mkw 0xfbfffdddeb968000 0x5ffbfffdddeb9680 0x9fffffffffffc0f3 0xff9fffffffffffc0

def z870 : W := mkw 0x08003d9d40000000 0x0508003d9d400000 0x08001fffc0000000 0x3c08001fffc00000

def z871 : W := mkw 0x3b483dddc0000000 0x1f3b483dddc00000 0x0b801fffc0000001 0x3c0b801fffc00000

def z872 : W := mkw 0xdbdbfd55c0000000 0x1edbdbfd55c00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z873 : W := mkw 0xcd8aae175c2d6d22 0xc4cd8aae175c2d6d 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z874 : W := mkw 0xfbfffdddc0018000 0x9ffbfffdddc00180 0x1bffffffc001c003 0xfc1bffffffc001c0

def z875 : W := mkw 0xfb6c199800000000 0x13fb6c1998000000 0x1bfc1ffe00000003 0xb81bfc1ffe000000

def z876 : W := mkw 0xf77dc00033b38000 0xe0f77dc00033b380 0x97fce0003ff9c0e3 0xc397fce0003ff9c0

def z877 : W := mkw 0xbb6c999800000000 0x15bb6c9998000000 0x1bfc1ffe00000003 0xb81bfc1ffe000000

def z878 : W := mkw 0x37ee80003bb78000 0xe037ee80003bb780 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z879 : W := mkw 0x0400022215783806 0x0004000222157838 0xc40000003ff838e8 0x03c40000003ff838

def z880 : W := mkw 0xf7ffc0003b350000 0x20f7ffc0003b3500 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z881 : W := mkw 0x44930663bffe3e1f 0x6244930663bffe3e 0xe4030001fffe3ffc 0x07e4030001fffe3f

def z882 : W := mkw 0x08001d9900000000 0x1708001d99000000 0x08001ffe00000000 0x3808001ffe000000

def z883 : W := mkw 0x0400022237787b4f 0x200400022237787b 0xe40000003ff83fec 0x03e40000003ff83f

def z884 : W := mkw 0x003560cec19ac900 0x08003560cec19ac9 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z885 : W := mkw 0xfbfffdddc0000000 0x1ffbfffdddc00000 0x9fffffffc03fc033 0xfe9fffffffc03fc0

def z886 : W := mkw 0x0d8abdddd8250000 0x1f0d8abdddd82500 0x9f8ffffffc3fc0b3 0x7f9f8ffffffc3fc0

def z887 : W := mkw 0x3f597b54f6a2e34b 0x293f597b54f6a2e3 0x2383fe01fc07c795 0x452383fe01fc07c7

def z888 : W := mkw 0xf67553ca9c2d6d22 0x1bf67553ca9c2d6d 0xe47001e03c3fffbc 0x93e47001e03c3fff

def z889 : W := mkw 0x08357dddc0000000 0x1f08357dddc00000 0x08701fffc0000000 0xbc08701fffc00000

def z890 : W := mkw 0x000035cdc0000000 0x0a000035cdc00000 0x08001fffc0000000 0x3c08001fffc00000

def z891 : W := mkw 0x040002221468380f 0x0004000222146838 0xc40000003c3838a8 0x03c40000003c3838

def z892 : W := mkw 0xfffffdddfaa70000 0x5ffffffdddfaa700 0x9fffffffffffc0f3 0xff9fffffffffffc0

def z893 : W := mkw 0xa8247dddc0000000 0x1fa8247dddc00000 0x08001fffc0000000 0x3c08001fffc00000

def z894 : W := mkw 0x0000022204487f33 0x000000022204487f 0x6000000000003f0c 0x006000000000003f

def z895 : W := mkw 0xfbffd9d880000000 0x1bfbffd9d8800000 0x1bfffffe00000003 0xf81bfffffe000000

def z896 : W := mkw 0xfffffdddd9b78000 0x1ffffffdddd9b780 0x9fffffffffffc0f3 0xff9fffffffffffc0

def z897 : W := mkw 0xf7ffc0003bb78000 0xe0f7ffc0003bb780 0xffffe001ffffffff 0xe7ffffe001ffffff

def z898 : W := mkw 0x08003fffc4487f3f 0x0708003fffc4487f 0x68001fffc0003f0c 0x3c68001fffc0003f

def z899 : W := mkw 0x166413aa3778380f 0x20166413aa377838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z900 : W := mkw 0xfbfffdddc0004520 0x1ffbfffdddc00045 0x3bffffffc0000707 0xfc3bffffffc00007

def z901 : W := mkw 0xf7ca80003bb78000 0xe0f7ca80003bb780 0x978fe0003fffc0f3 0x43978fe0003fffc0

def z902 : W := mkw 0x04116266f7fafb4f 0x2804116266f7fafb 0xe403e001fffffffc 0x47e403e001ffffff

def z903 : W := mkw 0xd7dbc0003aa78000 0xc0d7dbc0003aa780 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z904 : W := mkw 0x4493a667feef7f33 0x464493a667feef7f 0xe403e001fffffffc 0x47e403e001ffffff

def z905 : W := mkw 0x000022eec4487b4f 0x08000022eec4487b 0x680001ffc0003f0c 0x3c680001ffc0003f

def z906 : W := mkw 0xfffffdddd0210000 0xbffffffdddd02100 0x1bffffffc0000003 0xfc1bffffffc00000

def z907 : W := mkw 0x092c089800000000 0x00092c0898000000 0x1bfc1ffe00000003 0xb81bfc1ffe000000

def z908 : W := mkw 0xfbfffdddc1928000 0x1ffbfffdddc19280 0x1bffffffc3c00043 0xfc1bffffffc3c000

def z909 : W := mkw 0x40936667efdeff55 0x4a40936667efdeff 0xe403e001fffffffc 0x47e403e001ffffff

def z910 : W := mkw 0xf7ffc00033b28000 0x20f7ffc00033b280 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z911 : W := mkw 0xd2d39761aec63611 0x56d2d39761aec636 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z912 : W := mkw 0xa5bfc00019b78000 0xa0a5bfc00019b780 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z913 : W := mkw 0xfbfffddde2000000 0xfffbfffddde20000 0x1bffffffc0000003 0xfc1bffffffc00000

def z914 : W := mkw 0x09083dddc0000000 0x1f09083dddc00000 0x1b8c1fffc0000003 0x3c1b8c1fffc00000

def z915 : W := mkw 0xfffffdddd8250000 0x1ffffffdddd82500 0x1bfffffffc000083 0xfd1bfffffffc0000

def z916 : W := mkw 0xfb7d7dddc0000000 0x1ffb7d7dddc00000 0x1bfc1fffc0000003 0xbc1bfc1fffc00000

def z917 : W := mkw 0x3f6c1bba15783806 0x013f6c1bba157838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z918 : W := mkw 0xffee99983a250000 0xe1ffee99983a2500 0x1bfc1ffe3c000083 0xb91bfc1ffe3c0000

def z919 : W := mkw 0xd2f7f5cdc0000000 0x1ed2f7f5cdc00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z920 : W := mkw 0xfbfffdddea040000 0x5ffbfffdddea0400 0x1bfffffffc000083 0xfd1bfffffffc0000

def z921 : W := mkw 0xfffffdddfb358000 0xfffffffdddfb3580 0x9bfffffffc39c0a3 0xfd9bfffffffc39c0

def z922 : W := mkw 0xf77dc0003bb78000 0xe0f77dc0003bb780 0x847ce0003fffc0f0 0xc3847ce0003fffc0

def z923 : W := mkw 0x0d08081010200000 0x000d080810102000 0x9f8c1e1e3c3800a3 0x2b9f8c1e1e3c3800

def z924 : W := mkw 0x0011026084c23200 0x000011026084c232 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z925 : W := mkw 0xd2d39761aec73611 0xc2d2d39761aec736 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z926 : W := mkw 0x0000220644086900 0x0000002206440869 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z927 : W := mkw 0x083579dcc0000000 0x09083579dcc00000 0x187fffffc0000002 0xfc187fffffc00000

def z928 : W := mkw 0x00936445c886c740 0x0800936445c886c7 0x2003e001c007c714 0x442003e001c007c7

def z929 : W := mkw 0x376c800033310000 0x20376c8000333100 0x97fce0003ff9c0e3 0xc397fce0003ff9c0

def z930 : W := mkw 0xfbfffdddc887c760 0x1ffbfffdddc887c7 0x3bffffffc007c717 0xfc3bffffffc007c7

def z931 : W := mkw 0x05bfc0003bb78000 0xe005bfc0003bb780 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z932 : W := mkw 0xffffdd993bb78000 0xf7ffffdd993bb780 0x9ffffffe3fffc0f3 0xfb9ffffffe3fffc0

def z933 : W := mkw 0x08002e3744487d2f 0x0408002e3744487d 0x68001e1fc0003f0c 0x2c68001e1fc0003f

def z934 : W := mkw 0x0d080a3214683802 0x000d080a32146838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z935 : W := mkw 0x377d40003bb78000 0xe0377d40003bb780 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z936 : W := mkw 0xc893fdddc8878000 0xdfc893fdddc88780 0x0803ffffc007c010 0x7c0803ffffc007c0

def z937 : W := mkw 0x05bfc2221dffff66 0x0005bfc2221dffff 0xf7ffe0003fffffff 0xc3f7ffe0003fffff

def z938 : W := mkw 0x326413aa2758380d 0x21326413aa275838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z939 : W := mkw 0x3f6c1bba3778380f 0x213f6c1bba377838 0xdffffffe3ffff8fb 0xfbdffffffe3ffff8

def z940 : W := mkw 0x2d2c289e5138494e 0x292d2c289e513849 0x800c001e00380020 0x08800c001e003800

def z941 : W := mkw 0xfbfffdddea878000 0xdffbfffdddea8780 0x1fffffffffc7c0d3 0xff1fffffffffc7c0

def z942 : W := mkw 0xc8117dddc0000000 0x1fc8117dddc00000 0x08001fffc0000000 0x3c08001fffc00000

def z943 : W := mkw 0xa908bdddc0000000 0x1fa908bdddc00000 0x08001fffc0000000 0x3c08001fffc00000

def z944 : W := mkw 0x3f6c1bba3778f94f 0x213f6c1bba3778f9 0xdffc1ffe3ff9f8eb 0xbbdffc1ffe3ff9f8

def z945 : W := mkw 0xfffffdddfaa78000 0xfffffffdddfaa780 0x1bfffffffc07c093 0xfd1bfffffffc07c0

def z946 : W := mkw 0x52f775cdc886c750 0x4a52f775cdc886c7 0x3bffffffc007c717 0xfc3bffffffc007c7

def z947 : W := mkw 0xa9bfecddc0000000 0x1da9bfecddc00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z948 : W := mkw 0x0435422237fab80f 0x200435422237fab8 0xd47fe0003ffff8fa 0xc3d47fe0003ffff8

def z949 : W := mkw 0xf7ffc2223ffffd2f 0xe0f7ffc2223ffffd 0xf7ffe0003fffffff 0xc3f7ffe0003fffff

def z950 : W := mkw 0x3bee999800000000 0x013bee9998000000 0x1bfffffe00000003 0xf81bfffffe000000

def z951 : W := mkw 0x040002223e6d7d23 0x00040002223e6d7d 0xe40000003ffffffc 0x03e40000003fffff

def z952 : W := mkw 0xbb6cd99800000000 0x01bb6cd998000000 0x1bfcfffe00000003 0xf81bfcfffe000000

def z953 : W := mkw 0xd2d3d761aec63611 0x42d2d3d761aec636 0x7ff3ffe1ffc63fdf 0xf77ff3ffe1ffc63f

def z954 : W := mkw 0x374802223778380f 0x2037480222377838 0xc78000003ff838e9 0x03c78000003ff838

def z955 : W := mkw 0x3f6c199832200000 0x213f6c1998322000 0x1bfc1ffe3c000083 0xb91bfc1ffe3c0000

def z956 : W := mkw 0x3f6c1b9a37382802 0x213f6c1b9a373828 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z957 : W := mkw 0x08003f3744487d23 0x0408003f3744487d 0x68001fffc0003f0c 0x3c68001fffc0003f

def z958 : W := mkw 0x7bff19982a860000 0x417bff19982a8600 0x1fff1ffe3fc600d3 0xbb1fff1ffe3fc600

def z959 : W := mkw 0x3f6c0aba37783806 0x203f6c0aba377838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z960 : W := mkw 0xfffffdddf3b28000 0x3ffffffdddf3b280 0x9fffffffffffc0f3 0xff9fffffffffffc0

def z961 : W := mkw 0xfffffdddd0210022 0x1ffffffdddd02100 0x1bffffffc0000003 0xfc1bffffffc00000

def z962 : W := mkw 0xfbeebdddc0000000 0x1ffbeebdddc00000 0x1bfc1fffc0000003 0xbc1bfc1fffc00000

def z963 : W := mkw 0xfffffdddfbb7c520 0xfffffffdddfbb7c5 0xbfffffffffffc7f7 0xffbfffffffffffc7

def z964 : W := mkw 0xfb7dfdddc0000000 0x1ffb7dfdddc00000 0x087cffffc0000000 0xfc087cffffc00000

def z965 : W := mkw 0x3f6c1bba36683803 0x013f6c1bba366838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z966 : W := mkw 0x0400022237787d2f 0x200400022237787d 0xe40000003ff83fec 0x03e40000003ff83f

def z967 : W := mkw 0x366402223778380f 0x2036640222377838 0xc47000003ff838e8 0x83c47000003ff838

def z968 : W := mkw 0xf7ffc441bbb78000 0xe2f7ffc441bbb780 0x97ffe001ffffc0f3 0xc797ffe001ffffc0

def z969 : W := mkw 0xc882bdddc0000000 0x1fc882bdddc00000 0x08001fffc0000000 0x3c08001fffc00000

def z970 : W := mkw 0x52d31741ae862400 0x4252d31741ae8624 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z971 : W := mkw 0x3b6c1dd980000000 0x033b6c1dd9800000 0x1bfc1fffc0000003 0xbc1bfc1fffc00000

def z972 : W := mkw 0x000002222fde3e15 0x40000002222fde3e 0xe40000003ffe3ffc 0x03e40000003ffe3f

def z973 : W := mkw 0x0c003dddfbb78000 0xff0c003dddfbb780 0x8c001fffffffc0f0 0x3f8c001fffffffc0

def z974 : W := mkw 0x52d335cdc0000000 0x0a52d335cdc00000 0x1bf31fffc0000003 0xbc1bf31fffc00000

def z975 : W := mkw 0x3b6c199823100000 0x213b6c1998231000 0x1bfc1ffe03c00043 0xb81bfc1ffe03c000

def z976 : W := mkw 0xfbfffdddc0004340 0x1ffbfffdddc00043 0x3bffffffc0000707 0xfc3bffffffc00007

def z977 : W := mkw 0x3f6c5bba3778b80f 0x213f6c5bba3778b8 0xdffcfffe3ff9f8eb 0xfbdffcfffe3ff9f8

def z978 : W := mkw 0x000022eec4487f66 0x08000022eec4487f 0x680001ffc0003f0c 0x3c680001ffc0003f

def z979 : W := mkw 0x292c3dddc0000000 0x1f292c3dddc00000 0x080c1fffc0000000 0x3c080c1fffc00000

def z980 : W := mkw 0x2d8aae175c2d6d2a 0x252d8aae175c2d6d 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z981 : W := mkw 0xe5bfc0003bb78000 0xe0e5bfc0003bb780 0x840fe0003fffc0f0 0x43840fe0003fffc0

def z982 : W := mkw 0xfffffdddd0210000 0x1ffffffdddd02100 0x9bffffffc039c023 0xfc9bffffffc039c0

def z983 : W := mkw 0x0400022237fab80f 0xe00400022237fab8 0xc40000003ff838e8 0x03c40000003ff838

def z984 : W := mkw 0xa52cc2223779b80f 0xa0a52cc2223779b8 0xc40ce0003ff9f8e8 0x43c40ce0003ff9f8

def z985 : W := mkw 0x12401761aec63611 0x4212401761aec636 0x7ff01fe1ffc63fdf 0xb77ff01fe1ffc63f

def z986 : W := mkw 0xffca9f113e252411 0xf7ffca9f113e2524 0x03801e003c000081 0x0103801e003c0000

def z987 : W := mkw 0x242402aa3778380f 0x21242402aa377838 0xc40000003ff838e8 0x03c40000003ff838

def z988 : W := mkw 0xad2ce89e5139c922 0xbdad2ce89e5139c9 0x800ce01e0039c020 0x48800ce01e0039c0

def z989 : W := mkw 0x3beebd9d48054520 0x053beebd9d480545 0x3bffffffc007c717 0xfc3bffffffc007c7

def z990 : W := mkw 0xbf6cd99811318000 0xa1bf6cd998113180 0x9bfcfffe0039c023 0xf89bfcfffe0039c0

def z991 : W := mkw 0x52c217212e443411 0x4252c217212e4434 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z992 : W := mkw 0x08003bbe4448794f 0x0908003bbe444879 0x48001ffe00003808 0x3848001ffe000038

def z993 : W := mkw 0xfbfffdddc0014120 0x1ffbfffdddc00141 0x1bffffffc001c003 0xfc1bffffffc001c0

def z994 : W := mkw 0xf7ffd1883bb78000 0xe1f7ffd1883bb780 0x97ffe1e03fffc0f3 0xd397ffe1e03fffc0

def z995 : W := mkw 0xf7fff5cdfbb78000 0xeaf7fff5cdfbb780 0x9fffffffffffc0f3 0xff9fffffffffffc0

def z996 : W := mkw 0xffffff9f7fbfed22 0xe5ffffff9f7fbfed 0xffffffffffffffff 0xffffffffffffffff

def z997 : W := mkw 0xfbfffddde3100000 0x3ffbfffddde31000 0x1bffffffc3c00043 0xfc1bffffffc3c000

def z998 : W := mkw 0x058a80003aa70000 0x40058a80003aa700 0x978fe0003fffc0f3 0x43978fe0003fffc0

def z999 : W := mkw 0x0082a6074c0d6d20 0x040082a6074c0d6d 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z1000 : W := mkw 0x3b7d599800000000 0x013b7d5998000000 0x1bfffffe00000003 0xf81bfffffe000000

def z1001 : W := mkw 0xfffffdddfb350000 0x3ffffffdddfb3500 0x9fffffffffffc0f3 0xff9fffffffffffc0

def z1002 : W := mkw 0x0882bdddc0000000 0x1f0882bdddc00000 0x0803ffffc0000000 0x7c0803ffffc00000

def z1003 : W := mkw 0xfbfffdddc000c140 0x1ffbfffdddc000c1 0x1bffffffc001c003 0xfc1bffffffc001c0

def z1004 : W := mkw 0x52e6778f6f1ced55 0x4a52e6778f6f1ced 0x838cfe1e3c39c0a1 0x49838cfe1e3c39c0

def z1005 : W := mkw 0x52d31561aac61200 0x4252d31561aac612 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z1006 : W := mkw 0xbb6cfdddc0000000 0x1fbb6cfdddc00000 0x1bfcffffc0000003 0xfc1bfcffffc00000

def z1007 : W := mkw 0xa53dc0003bb78000 0xe0a53dc0003bb780 0x947fe0003fffc0f2 0xc3947fe0003fffc0

def z1008 : W := mkw 0x00002066c0485b44 0x0800002066c0485b 0x60000001c0003f0c 0x0460000001c0003f

def z1009 : W := mkw 0x1a403dddc0000000 0x1f1a403dddc00000 0x1bf01fffc0000003 0xbc1bf01fffc00000

def z1010 : W := mkw 0x48933dddc0000000 0x1f48933dddc00000 0x08031fffc0000000 0x3c08031fffc00000

def z1011 : W := mkw 0x0093a445c8874720 0x040093a445c88747 0x2003e001c007c714 0x442003e001c007c7

def z1012 : W := mkw 0xa03560eec1dadb44 0x19a03560eec1dadb 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z1013 : W := mkw 0x1275400023928000 0x0012754000239280 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1014 : W := mkw 0xf275518823928000 0xe1f2755188239280 0x007001e003c00040 0x90007001e003c000

def z1015 : W := mkw 0x32e6b5ad6b55552d 0x2532e6b5ad6b5555 0x2073e1e1c3c7c754 0xd42073e1e1c3c7c7

def z1016 : W := mkw 0x52d35761aec6b651 0x4a52d35761aec6b6 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z1017 : W := mkw 0x3f6c9bba3779382f 0x253f6c9bba377938 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z1018 : W := mkw 0x3f6c1bba37787b4f 0x213f6c1bba37787b 0xfffc1ffe3ff83fef 0xbbfffc1ffe3ff83f

def z1019 : W := mkw 0x08002e3744487f66 0x0408002e3744487f 0x68001e1fc0003f0c 0x2c68001e1fc0003f

def z1020 : W := mkw 0x000022eec4487f55 0x08000022eec4487f 0x680001ffc0003f0c 0x3c680001ffc0003f

def z1021 : W := mkw 0xf7ffd1003bb78009 0xe1f7ffd1003bb780 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1022 : W := mkw 0xfffffdddd0200000 0x1ffffffdddd02000 0x9ffffffffc3800a3 0xff9ffffffffc3800

def z1023 : W := mkw 0x3f6c199810200000 0x013f6c1998102000 0x9ffc1ffe3c3800a3 0xbb9ffc1ffe3c3800

def z1024 : W := mkw 0xf7ffc00033318000 0xa0f7ffc000333180 0x97ffe0003ff9c0e3 0xc397ffe0003ff9c0

def z1025 : W := mkw 0xf7ffd140bbb78000 0xe2f7ffd140bbb780 0x97ffe1e03fffc0f3 0xd397ffe1e03fffc0

def z1026 : W := mkw 0xa92cf99c40000000 0x1da92cf99c400000 0x080cfffe00000000 0x78080cfffe000000

def z1027 : W := mkw 0x52d31761aec63611 0x4252d31761aec636 0x6bf01fe1ffc03fcd 0xb56bf01fe1ffc03f

def z1028 : W := mkw 0xf7ffc2223ffffb4f 0xe0f7ffc2223ffffb 0xf7ffe0003fffffff 0xc3f7ffe0003fffff

def z1029 : W := mkw 0x059b800018a70000 0x00059b800018a700 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1030 : W := mkw 0x040002223668380f 0x2004000222366838 0x400000003c003888 0x01400000003c0038

def z1031 : W := mkw 0xfb7d599800000000 0x01fb7d5998000000 0x1bfc1ffe00000003 0xb81bfc1ffe000000

def z1032 : W := mkw 0x48933dddc8860610 0x5f48933dddc88606 0x28031fffc0060714 0x3c28031fffc00607

def z1033 : W := mkw 0xf7ffc0883bb78000 0xf9f7ffc0883bb780 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1034 : W := mkw 0xfbfffdddc887c520 0xdffbfffdddc887c5 0x3bffffffc007c717 0xfc3bffffffc007c7

def z1035 : W := mkw 0x08003dddc0004340 0x1f08003dddc00043 0x28001fffc0000704 0x3c28001fffc00007

def z1036 : W := mkw 0x3f6c1bba3779792f 0x213f6c1bba377979 0xdffc1ffe3ff9f8eb 0xbbdffc1ffe3ff9f8

def z1037 : W := mkw 0x0d8a881018250000 0x000d8a8810182500 0x9f8ffe1e3c3fc0b3 0x6b9f8ffe1e3c3fc0

def z1038 : W := mkw 0xf27551e8a3d2921d 0xe3f27551e8a3d292 0x007001e003c00040 0x90007001e003c000

def z1039 : W := mkw 0xfffffdddfb350000 0xfffffffdddfb3500 0x9ffffffffff800e3 0xff9ffffffffff800

def z1040 : W := mkw 0x040002221cef7f22 0x00040002221cef7f 0xe40000003ffffffc 0x03e40000003fffff

def z1041 : W := mkw 0x3f481b323668380b 0x213f481b32366838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z1042 : W := mkw 0x0d08aa1654296922 0x040d08aa16542969 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z1043 : W := mkw 0x52d31761a6c23201 0x0252d31761a6c232 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z1044 : W := mkw 0x12511360aec63611 0x4012511360aec636 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z1045 : W := mkw 0xffffc8103bb78000 0xf5ffffc8103bb780 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1046 : W := mkw 0x1a401b3226483803 0x001a401b32264838 0x5ff01ffe3fc038cb 0xbb5ff01ffe3fc038

def z1047 : W := mkw 0x7bff3dddc0000000 0x1f7bff3dddc00000 0x1bff1fffc0000003 0xbc1bff1fffc00000

def z1048 : W := mkw 0x5fdbbd55faa70000 0x465fdbbd55faa700 0x9fffffffffffc0f3 0xff9fffffffffffc0

def z1049 : W := mkw 0xd6d3c0003bb78000 0xe0d6d3c0003bb780 0x97f3e0003fffc0f3 0xc397f3e0003fffc0

def z1050 : W := mkw 0xfffffdddfbb7c340 0xfffffffdddfbb7c3 0xbfffffffffffc7f7 0xffbfffffffffffc7

def z1051 : W := mkw 0x003520eec1da5b04 0x00003520eec1da5b 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z1052 : W := mkw 0x0000022227583805 0x0000000222275838 0xc40000003ff838e8 0x03c40000003ff838

def z1053 : W := mkw 0x09aeac9d40000000 0x0409aeac9d400000 0x1bffffffc0000003 0xfc1bffffffc00000

def z1054 : W := mkw 0x002460ae4158d944 0x08002460ae4158d9 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z1055 : W := mkw 0x52d35761aec6b611 0x4252d35761aec6b6 0x7ff3ffe1ffc7ffdf 0xf77ff3ffe1ffc7ff

def z1056 : W := mkw 0x0000022227dafb45 0x000000022227dafb 0xe40000003ffffffc 0x03e40000003fffff

def z1057 : W := mkw 0x00112066c1dadb44 0x0000112066c1dadb 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z1058 : W := mkw 0xf27551e8a3d2924d 0xe9f27551e8a3d292 0x007001e003c00040 0x90007001e003c000

def z1059 : W := mkw 0xf7ffc040bbb78000 0xfaf7ffc040bbb780 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1060 : W := mkw 0x3264118823100000 0x2132641188231000 0x007001e003c00040 0x90007001e003c000

def z1061 : W := mkw 0x08003fffc4487b4f 0x1f08003fffc4487b 0x68001fffc0003f0c 0x3c68001fffc0003f

def z1062 : W := mkw 0xfbffddd980000000 0x03fbffddd9800000 0x1bffffffc0000003 0xfc1bffffffc00000

def z1063 : W := mkw 0x000002222ece3e1f 0x40000002222ece3e 0x640000003fc63fdc 0x03640000003fc63f

def z1064 : W := mkw 0x4d8aae175c2d6d32 0x464d8aae175c2d6d 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z1065 : W := mkw 0xf7ffd541bbb78610 0xe2f7ffd541bbb786 0xbfffffe1ffffc7f7 0xf7bfffffe1ffffc7

def z1066 : W := mkw 0x5bfffdddc0000000 0x0e5bfffdddc00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z1067 : W := mkw 0xfffffdddfaa70000 0xfffffffdddfaa700 0x1fffffffffc600d3 0xff1fffffffffc600

def z1068 : W := mkw 0xffca9f113e25242b 0x37ffca9f113e2524 0x03801e003c000081 0x0103801e003c0000

def z1069 : W := mkw 0xfbfffdddc8874730 0x5ffbfffdddc88747 0x3bffffffc007c717 0xfc3bffffffc007c7

def z1070 : W := mkw 0x3a64199800000000 0x013a641998000000 0x08701ffe00000000 0xb808701ffe000000

def z1071 : W := mkw 0x3f6c19983bb78000 0xe13f6c19983bb780 0x9ffc1ffe3fffc0f3 0xbb9ffc1ffe3fffc0

def z1072 : W := mkw 0x098abd55c0000000 0x06098abd55c00000 0x1b8fffffc0000003 0x7c1b8fffffc00000

def z1073 : W := mkw 0x0000022204487d2f 0x000000022204487d 0x6000000000003f0c 0x006000000000003f

def z1074 : W := mkw 0x040002221578380f 0x2004000222157838 0xc000000000383828 0x00c0000000003838

def z1075 : W := mkw 0x252c02223778380f 0x20252c0222377838 0xc40c00003ff838e8 0x03c40c00003ff838

def z1076 : W := mkw 0xad2cfdddd1318000 0xbfad2cfdddd13180 0x880cffffc039c020 0x7c880cffffc039c0

def z1077 : W := mkw 0x0082a6074c0d6d22 0x040082a6074c0d6d 0x6003e001c007ff1c 0x446003e001c007ff

def z1078 : W := mkw 0x09bffdddc0000000 0x1f09bffdddc00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z1079 : W := mkw 0xd2d35761aec63611 0x5ad2d35761aec636 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z1080 : W := mkw 0xbf6cdbba3778380f 0x21bf6cdbba377838 0xdffcfffe3ff838eb 0xfbdffcfffe3ff838

def z1081 : W := mkw 0x3b6c1bb82750300d 0x213b6c1bb8275030 0x5ffc1ffe3fc038cb 0xbb5ffc1ffe3fc038

def z1082 : W := mkw 0x058a800019b78000 0x00058a800019b780 0x978fe0003fffc0f3 0x43978fe0003fffc0

def z1083 : W := mkw 0xf27551e8a3d29255 0xeaf27551e8a3d292 0x007001e003c00040 0x90007001e003c000

def z1084 : W := mkw 0x3f6c19b83370100d 0x213f6c19b8337010 0x9ffc1ffe3ff800e3 0xbb9ffc1ffe3ff800

def z1085 : W := mkw 0x7bff1dd988860610 0x437bff1dd9888606 0x3bff1fffc0060717 0xbc3bff1fffc00607

def z1086 : W := mkw 0xdad3fdddc0000000 0x1fdad3fdddc00000 0x1bf3ffffc0000003 0xfc1bf3ffffc00000

def z1087 : W := mkw 0x040002223778790f 0x2004000222377879 0xe40000003ffffffc 0x03e40000003fffff

def z1088 : W := mkw 0x37ffc0003bb78000 0x2037ffc0003bb780 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1089 : W := mkw 0x57ffc0003bb78000 0x4057ffc0003bb780 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1090 : W := mkw 0x0000022204487b4f 0x000000022204487b 0x6000000000003f0c 0x006000000000003f

def z1091 : W := mkw 0x3f7d79fef3fadb44 0x293f7d79fef3fadb 0xffffffffffffffff 0xffffffffffffffff

def z1092 : W := mkw 0xf7ffc4013bb78000 0xf6f7ffc4013bb780 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1093 : W := mkw 0x7fca9f113e25243b 0x677fca9f113e2524 0x03801e003c000081 0x0103801e003c0000

def z1094 : W := mkw 0xf7ee80003b350000 0xe0f7ee80003b3500 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1095 : W := mkw 0xf7ffc040bbb78000 0xe0f7ffc040bbb780 0x9fffe1e1ffffc0f3 0xf79fffe1e1ffffc0

def z1096 : W := mkw 0xf7ffd1003bb78011 0xe2f7ffd1003bb780 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1097 : W := mkw 0xffca9f113e252433 0x57ffca9f113e2524 0x03801e003c000081 0x0103801e003c0000

def z1098 : W := mkw 0x1a641bba2758380f 0x011a641bba275838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z1099 : W := mkw 0xc093e445c886c750 0x5ec093e445c886c7 0x2003e001c007c714 0x442003e001c007c7

def z1100 : W := mkw 0x164002223778380f 0x2016400222377838 0xd7f000003ff838eb 0x83d7f000003ff838

def z1101 : W := mkw 0x08003fffc4487f66 0x1f08003fffc4487f 0x68001fffc0003f0c 0x3c68001fffc0003f

def z1102 : W := mkw 0xf7ffc0c8bbb78000 0xe8f7ffc0c8bbb780 0x97ffe1e03fffc0f3 0xd397ffe1e03fffc0

def z1103 : W := mkw 0x048226075c2d6d22 0x00048226075c2d6d 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z1104 : W := mkw 0xff7d59d8b3b28000 0xfbff7d59d8b3b280 0x9ffc1ffe3ff800e3 0xbb9ffc1ffe3ff800

def z1105 : W := mkw 0x3b6c199822000000 0x013b6c1998220000 0x1ffc1ffe3fc000c3 0xbb1ffc1ffe3fc000

def z1106 : W := mkw 0x7f6c1bba3778381f 0x637f6c1bba377838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z1107 : W := mkw 0xfbfffdddc8050000 0xdffbfffdddc80500 0x1bffffffc0000003 0xfc1bffffffc00000

def z1108 : W := mkw 0x3f6c1bba3779b80f 0xa13f6c1bba3779b8 0xdffc1ffe3ff9f8eb 0xbbdffc1ffe3ff9f8

def z1109 : W := mkw 0x00003767c4487f11 0x0200003767c4487f 0x68001fffc0003f0c 0x3c68001fffc0003f

def z1110 : W := mkw 0x3feebd9d7b350000 0x253feebd9d7b3500 0x9fffffffffffc0f3 0xff9fffffffffffc0

def z1111 : W := mkw 0x050880003bb78000 0xe0050880003bb780 0x840ce0003fffc0f0 0x43840ce0003fffc0

def z1112 : W := mkw 0xf7ffc0883bb7800c 0xe1f7ffc0883bb780 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1113 : W := mkw 0x0493e667ddffff66 0x0c0493e667ddffff 0xe403e001fffffffc 0x47e403e001ffffff

def z1114 : W := mkw 0xfa757dddc0000000 0x1ffa757dddc00000 0x187fffffc0000002 0xfc187fffffc00000

def z1115 : W := mkw 0x08243dddc0000000 0x1f08243dddc00000 0x187c1fffc0000002 0xbc187c1fffc00000

def z1116 : W := mkw 0x099bac55c0000000 0x04099bac55c00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z1117 : W := mkw 0x058a80003b350000 0x20058a80003b3500 0x978fe0003fffc0f3 0x43978fe0003fffc0

def z1118 : W := mkw 0xfbfffd55c0000000 0x06fbfffd55c00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z1119 : W := mkw 0x2d2c289e5138490e 0x212d2c289e513849 0x800ce01e0039c020 0x48800ce01e0039c0

def z1120 : W := mkw 0xfbfffdddc887c340 0xdffbfffdddc887c3 0x3bffffffc007c717 0xfc3bffffffc007c7

def z1121 : W := mkw 0x77ff80003bb70000 0x6077ff80003bb700 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1122 : W := mkw 0xf7ffc040bbb78210 0xe2f7ffc040bbb782 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1123 : W := mkw 0x3b7d19d880000000 0x013b7d19d8800000 0x1bff1fffc0000003 0xbc1bff1fffc00000

def z1124 : W := mkw 0xf7ffc4013bb78410 0xe2f7ffc4013bb784 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1125 : W := mkw 0x080039dcc0000000 0x09080039dcc00000 0x08001fffc0000000 0x3c08001fffc00000

def z1126 : W := mkw 0x1f481bba3668380f 0x011f481bba366838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z1127 : W := mkw 0x40932445c8864730 0x4640932445c88647 0x20030001c0060714 0x0420030001c00607

def z1128 : W := mkw 0x3f6c1bba3778790f 0x213f6c1bba377879 0xfffc1ffe3fffffff 0xbbfffc1ffe3fffff

def z1129 : W := mkw 0x52d31761aec7b611 0xc252d31761aec7b6 0x7ff31fe1ffc7ffdf 0xb77ff31fe1ffc7ff

def z1130 : W := mkw 0xfffff9fefbffdb44 0xe9fffff9fefbffdb 0xffffffffffffffff 0xffffffffffffffff

def z1131 : W := mkw 0xc093e445c887c730 0xc6c093e445c887c7 0x2003e001c007c714 0x442003e001c007c7

def z1132 : W := mkw 0xc99bfdddc0000000 0x1fc99bfdddc00000 0x1b8fffffc0000003 0x7c1b8fffffc00000

def z1133 : W := mkw 0xfbfffdddc0000610 0x1ffbfffdddc00006 0x3bffffffc0000707 0xfc3bffffffc00007

def z1134 : W := mkw 0x0d8aae155c252400 0x040d8aae155c2524 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z1135 : W := mkw 0xbf6c9bba3778380f 0x35bf6c9bba377838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z1136 : W := mkw 0x37ee82223f7d7d2f 0x2037ee82223f7d7d 0xf7ffe0003fffffff 0xc3f7ffe0003fffff

def z1137 : W := mkw 0x08001dd980000000 0x0308001dd9800000 0x08001fffc0000000 0x3c08001fffc00000

def z1138 : W := mkw 0x003540002b968000 0x40003540002b9680 0x947fe0003fffc0f2 0xc3947fe0003fffc0

def z1139 : W := mkw 0x3b6c199822000009 0x213b6c1998220000 0x1bfc1ffe00000003 0xb81bfc1ffe000000

def z1140 : W := mkw 0xf7ca82223f7d380f 0xe0f7ca82223f7d38 0xc78000003ff838e9 0x03c78000003ff838

def z1141 : W := mkw 0xfb7d79dcc0000000 0x1bfb7d79dcc00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z1142 : W := mkw 0x12c21761ae443611 0x0212c21761ae4436 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z1143 : W := mkw 0xad8aae175c2d6d22 0x15ad8aae175c2d6d 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z1144 : W := mkw 0x3b6c3d9d40000000 0x053b6c3d9d400000 0x1bfc1fffc0000003 0xbc1bfc1fffc00000

def z1145 : W := mkw 0xfbfffdddeb978000 0xfffbfffdddeb9780 0x1bffffffc3c7c053 0xfc1bffffffc3c7c0

def z1146 : W := mkw 0x080019d880000000 0x1b080019d8800000 0x08001ffe00000000 0x3808001ffe000000

def z1147 : W := mkw 0xf27551e8a3d2924d 0x3bf27551e8a3d292 0x007001e003c00040 0x90007001e003c000

def z1148 : W := mkw 0x000002222648380f 0x0000000222264838 0x440000003fc038c8 0x03440000003fc038

def z1149 : W := mkw 0xc8b7fdddc0000000 0x1fc8b7fdddc00000 0x187fffffc0000002 0xfc187fffffc00000

def z1150 : W := mkw 0x5bdb1d5180000000 0x025bdb1d51800000 0x1bff1fffc0000003 0xbc1bff1fffc00000

def z1151 : W := mkw 0x000002222758380f 0x2000000222275838 0x4000000003c03848 0x004000000003c038

def z1152 : W := mkw 0x52f775cdeb968000 0x4a52f775cdeb9680 0x9fffffffffffc0f3 0xff9fffffffffffc0

def z1153 : W := mkw 0xffffddd9bbb78000 0xffffffddd9bbb780 0x97ffffe03fffc0f3 0xd397ffffe03fffc0

def z1154 : W := mkw 0x0dbfecddd9b78000 0x0c0dbfecddd9b780 0x9fffffffffffc0f3 0xff9fffffffffffc0

def z1155 : W := mkw 0x040002223ffffb4f 0xe0040002223ffffb 0xe40000003ffffffc 0x03e40000003fffff

def z1156 : W := mkw 0xbf6c9bba3779380f 0xa1bf6c9bba377938 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z1157 : W := mkw 0x3b6c199801100000 0x013b6c1998011000 0x9ffc1ffe03f80063 0xba9ffc1ffe03f800

def z1158 : W := mkw 0xad2ce89e5139c966 0x1dad2ce89e5139c9 0x800ce01e0039c020 0x48800ce01e0039c0

def z1159 : W := mkw 0x377d422237fafb4f 0x20377d422237fafb 0xf7ffe0003fffffff 0xc3f7ffe0003fffff

def z1160 : W := mkw 0x12511761a6c23611 0x0212511761a6c236 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z1161 : W := mkw 0x0400022237fab80f 0x200400022237fab8 0xc40000003ffff8f8 0x03c40000003ffff8

def z1162 : W := mkw 0x053d400011b28000 0x00053d400011b280 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1163 : W := mkw 0xc093e445c887c760 0xccc093e445c887c7 0x2003e001c007c714 0x442003e001c007c7

def z1164 : W := mkw 0x3bee9d9900000000 0x053bee9d99000000 0x1bfc1ffe00000003 0xb81bfc1ffe000000

def z1165 : W := mkw 0x3b48199800000000 0x013b481998000000 0x0b801ffe00000001 0x380b801ffe000000

def z1166 : W := mkw 0x52d33545c0000000 0x0252d33545c00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z1167 : W := mkw 0xf3ffc0002b968000 0x40f3ffc0002b9680 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1168 : W := mkw 0xfffffdddd8a78000 0xdffffffdddd8a780 0x9ffffffffc3fc0b3 0xff9ffffffffc3fc0

def z1169 : W := mkw 0x098abd9d40000000 0x05098abd9d400000 0x1b8fffffc0000003 0x7c1b8fffffc00000

def z1170 : W := mkw 0x0d8a2e175c2c6d02 0x000d8a2e175c2c6d 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z1171 : W := mkw 0xfbfffdddc110000c 0x3ffbfffdddc11000 0x1bffffffc0000003 0xfc1bffffffc00000

def z1172 : W := mkw 0x098aae174c0c6d00 0x04098aae174c0c6d 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z1173 : W := mkw 0x403560eec1dadb54 0x4a403560eec1dadb 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z1174 : W := mkw 0x0400022237fa3a1f 0x600400022237fa3a 0xc40000003ff838e8 0x03c40000003ff838

def z1175 : W := mkw 0x08356cddc0000000 0x0c08356cddc00000 0x187fffffc0000002 0xfc187fffffc00000

def z1176 : W := mkw 0x040002223f7d380f 0xe0040002223f7d38 0xc40000003ff838e8 0x03c40000003ff838

def z1177 : W := mkw 0xfbfffdddc0820210 0x5ffbfffdddc08202 0x1bffffffc0000003 0xfc1bffffffc00000

def z1178 : W := mkw 0x5a513dddc0000000 0x1f5a513dddc00000 0x08701fffc0000000 0xbc08701fffc00000

def z1179 : W := mkw 0x52d300002a860000 0x4052d300002a8600 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1180 : W := mkw 0x376c400033308000 0x20376c4000333080 0x97fce0003ff9c0e3 0xc397fce0003ff9c0

def z1181 : W := mkw 0x0400022237783e1f 0x200400022237783e 0xe40000003ff83fec 0x03e40000003ff83f

def z1182 : W := mkw 0x3f6c199a3338080e 0x213f6c199a333808 0x9ffc1ffe3ff800e3 0xbb9ffc1ffe3ff800

def z1183 : W := mkw 0x2d2c089811300000 0x212d2c0898113000 0x800c001e00380020 0x08800c001e003800

def z1184 : W := mkw 0xfbfffddde2000009 0x3ffbfffddde20000 0x1bffffffc0000003 0xfc1bffffffc00000

def z1185 : W := mkw 0x0000022204483e1f 0x000000022204483e 0x6000000000003f0c 0x006000000000003f

def z1186 : W := mkw 0x5af77dddc0000000 0x1f5af77dddc00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z1187 : W := mkw 0x003560ecc1d29200 0x08003560ecc1d292 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z1188 : W := mkw 0x040002221c6d7f66 0x00040002221c6d7f 0xe40000003c3fffbc 0x03e40000003c3fff

def z1189 : W := mkw 0xa9aefdddc0000000 0x1fa9aefdddc00000 0x1b8fffffc0000003 0x7c1b8fffffc00000

def z1190 : W := mkw 0x3b6c19980110000c 0x213b6c1998011000 0x1bfc1ffe00000003 0xb81bfc1ffe000000

def z1191 : W := mkw 0xf67540003bb78000 0xe0f67540003bb780 0x947fe0003fffc0f2 0xc3947fe0003fffc0

def z1192 : W := mkw 0xf7ffc2223fffbe1f 0xe0f7ffc2223fffbe 0xf7ffe0003fffffff 0xc3f7ffe0003fffff

def z1193 : W := mkw 0x3b6c1d9900000000 0x173b6c1d99000000 0x1bfc1ffe00000003 0xb81bfc1ffe000000

def z1194 : W := mkw 0x0035408801928000 0x0000354088019280 0x9c7fe1fe03ffc072 0xfa9c7fe1fe03ffc0

def z1195 : W := mkw 0x040002223fffff66 0xe0040002223fffff 0xe40000003ffffffc 0x03e40000003fffff

def z1196 : W := mkw 0x376c13aa37783805 0x20376c13aa377838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z1197 : W := mkw 0x040002223fffff77 0x40040002223fffff 0xe40000003ffffffc 0x03e40000003fffff

def z1198 : W := mkw 0xfffffd55fbb78000 0xe6fffffd55fbb780 0x9fffffffffffc0f3 0xff9fffffffffffc0

def z1199 : W := mkw 0x0000202640485900 0x0000002026404859 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z1200 : W := mkw 0x05ae800019350000 0x0005ae8000193500 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1201 : W := mkw 0xfbee999800000000 0x01fbee9998000000 0x1bfc1ffe00000003 0xb81bfc1ffe000000

def z1202 : W := mkw 0x08003bbe4448792f 0x0508003bbe444879 0x48001ffe00003808 0x3848001ffe000038

def z1203 : W := mkw 0x040002223fffff6f 0x20040002223fffff 0xe40000003ffffffc 0x03e40000003fffff

def z1204 : W := mkw 0xad2ce89e5139492e 0x3dad2ce89e513949 0x800ce01e0039c020 0x48800ce01e0039c0

def z1205 : W := mkw 0xfbfffdddc1108000 0x1ffbfffdddc11080 0x9bffffffc039c023 0xfc9bffffffc039c0

def z1206 : W := mkw 0xf2d31761aec63611 0xe2f2d31761aec636 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z1207 : W := mkw 0x040002223ffeff5f 0x60040002223ffeff 0xe40000003ffffffc 0x03e40000003fffff

def z1208 : W := mkw 0xfbfffdddc0820200 0x1ffbfffdddc08202 0x3bffffffc0060717 0xfc3bffffffc00607

def z1209 : W := mkw 0x0908199800000000 0x0109081998000000 0x1b8c1ffe00000003 0x381b8c1ffe000000

def z1210 : W := mkw 0xf7ffc0003aa70000 0x40f7ffc0003aa700 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1211 : W := mkw 0xfbfffdddea860610 0x5ffbfffdddea8606 0x3fffffffffc607d7 0xff3fffffffffc607

def z1212 : W := mkw 0x52d31761aec63611 0x4252d31761aec636 0xffffffe1ffffffff 0xf7ffffffe1ffffff

def z1213 : W := mkw 0xfbfffddde2000011 0x5ffbfffddde20000 0x1bffffffc0000003 0xfc1bffffffc00000

def z1214 : W := mkw 0xfbfffdddc1108000 0xbffbfffdddc11080 0x1bffffffc0000003 0xfc1bffffffc00000

def z1215 : W := mkw 0x56d302223ffe380f 0x6056d302223ffe38 0xd7f300003ffe38fb 0x83d7f300003ffe38

def z1216 : W := mkw 0xf7eec0003bb78000 0xe0f7eec0003bb780 0x878ce0003fffc0f1 0x43878ce0003fffc0

def z1217 : W := mkw 0x8800fdddc0000000 0x1f8800fdddc00000 0x0800ffffc0000000 0x7c0800ffffc00000

def z1218 : W := mkw 0xffffdd51bbb78000 0xf7ffffdd51bbb780 0x9fffffe1ffffc0f3 0xf79fffffe1ffffc0

def z1219 : W := mkw 0xbf6c5bba3778380f 0x39bf6c5bba377838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z1220 : W := mkw 0x003540ea81da9a04 0x00003540ea81da9a 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z1221 : W := mkw 0x3f6c1bba3778380f 0x213f6c1bba377838 0x4bf01ffe3fc038c9 0xb94bf01ffe3fc038

def z1222 : W := mkw 0x040002223f7d3c2f 0x20040002223f7d3c 0xc40000003ff838e8 0x03c40000003ff838

def z1223 : W := mkw 0xc093e445c887c750 0xcac093e445c887c7 0x2003e001c007c714 0x442003e001c007c7

def z1224 : W := mkw 0xfbeefd9d40000000 0x1ffbeefd9d400000 0x1bfcfffe00000003 0xf81bfcfffe000000

def z1225 : W := mkw 0x040002223f7c3c1f 0x60040002223f7c3c 0xc40000003ff838e8 0x03c40000003ff838

def z1226 : W := mkw 0xf7ffc040bbb78240 0xe8f7ffc040bbb782 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1227 : W := mkw 0xfbfffdddc0828000 0x1ffbfffdddc08280 0x1bffffffc007c013 0xfc1bffffffc007c0

def z1228 : W := mkw 0x040002221d7d7d26 0x00040002221d7d7d 0xe40000003ffffffc 0x03e40000003fffff

def z1229 : W := mkw 0x376c000033300000 0x20376c0000333000 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1230 : W := mkw 0x4093e445c887c770 0x4e4093e445c887c7 0x2003e001c007c714 0x442003e001c007c7

def z1231 : W := mkw 0x040002223778f94f 0x20040002223778f9 0xc40000003ff9f8e8 0x03c40000003ff9f8

def z1232 : W := mkw 0xad2ce89e5139c944 0xbdad2ce89e5139c9 0x800ce01e0039c020 0x48800ce01e0039c0

def z1233 : W := mkw 0xfb7df9dcc0000000 0x1ffb7df9dcc00000 0x1bfcfffe00000003 0xf81bfcfffe000000

def z1234 : W := mkw 0x00b7400009968000 0x0000b74000099680 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1235 : W := mkw 0x00b764cdc0000000 0x0800b764cdc00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z1236 : W := mkw 0xb76cc0003bb78000 0xe0b76cc0003bb780 0x97fce0003fffc0f3 0xc397fce0003fffc0

def z1237 : W := mkw 0xfffffdddd1300000 0x3ffffffdddd13000 0x9bffffffc0380023 0xfc9bffffffc03800

def z1238 : W := mkw 0x040000003bb78000 0xe0040000003bb780 0x940fe0003fffc0f2 0x43940fe0003fffc0

def z1239 : W := mkw 0x08003bbe4448790f 0x0108003bbe444879 0x68001fffc0003f0c 0x3c68001fffc0003f

def z1240 : W := mkw 0x08117dddc082c340 0x1f08117dddc082c3 0x2803ffffc007c714 0x7c2803ffffc007c7

def z1241 : W := mkw 0x12401360a6403201 0x0012401360a64032 0x7ff01fe1ffc03fcf 0xb77ff01fe1ffc03f

def z1242 : W := mkw 0x08003dddc0004520 0x1f08003dddc00045 0x28001fffc0000704 0x3c28001fffc00007

def z1243 : W := mkw 0x7fff1dd9bbb60000 0x637fff1dd9bbb600 0x9fff1ffffffe00f3 0xbf9fff1ffffffe00

def z1244 : W := mkw 0x0d2ca89e51394926 0x040d2ca89e513949 0x800ce01e0039c020 0x48800ce01e0039c0

def z1245 : W := mkw 0xfbff5dd980000000 0x1bfbff5dd9800000 0x1bff1fffc0000003 0xbc1bff1fffc00000

def z1246 : W := mkw 0x1240132226483801 0x0012401322264838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z1247 : W := mkw 0xc093e445c887c760 0x1ec093e445c887c7 0x2003e001c007c714 0x442003e001c007c7

def z1248 : W := mkw 0xfbdbbdddc0000000 0x1ffbdbbdddc00000 0x1bf31fffc0000003 0xbc1bf31fffc00000

def z1249 : W := mkw 0x040002221c6d7d2f 0x00040002221c6d7d 0xe40000003c3fffbc 0x03e40000003c3fff

def z1250 : W := mkw 0x0d2c0aba3778380f 0x200d2c0aba377838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z1251 : W := mkw 0x008206210c443400 0x00008206210c4434 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z1252 : W := mkw 0xffffc8103bb7800a 0xe1ffffc8103bb780 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1253 : W := mkw 0x000002220ddeff44 0x00000002220ddeff 0xe40000003ffffffc 0x03e40000003fffff

def z1254 : W := mkw 0xffffcc113bb78000 0xe4ffffcc113bb780 0x97fffe003fffc0f3 0xc397fffe003fffc0

def z1255 : W := mkw 0x127571ccc0000000 0x08127571ccc00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z1256 : W := mkw 0x0d2c689e5138c946 0x080d2c689e5138c9 0x800ce01e0039c020 0x48800ce01e0039c0

def z1257 : W := mkw 0x0400022236683803 0x0004000222366838 0xc40000003ff838e8 0x03c40000003ff838

def z1258 : W := mkw 0xffffc8983bb78000 0xe1ffffc8983bb780 0x97ffe01e3fffc0f3 0xcb97ffe01e3fffc0

def z1259 : W := mkw 0x2d2c0aba1578380e 0x212d2c0aba157838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z1260 : W := mkw 0xbf6cf99c73318000 0xbdbf6cf99c733180 0x9ffcfffe3ff9c0e3 0xfb9ffcfffe3ff9c0

def z1261 : W := mkw 0x08002e3744487f33 0x0408002e3744487f 0x68001e1fc0003f0c 0x2c68001e1fc0003f

def z1262 : W := mkw 0xfbfff99c40000000 0x1dfbfff99c400000 0x1bfffffe00000003 0xf81bfffffe000000

def z1263 : W := mkw 0x52d31360aec63201 0x4052d31360aec632 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z1264 : W := mkw 0x08117dddc0000000 0x1f08117dddc00000 0x0803ffffc0000000 0x7c0803ffffc00000

def z1265 : W := mkw 0xf27551e8a3d29244 0xfbf27551e8a3d292 0x007001e003c00040 0x90007001e003c000

def z1266 : W := mkw 0xfffffdddd8254520 0x1ffffffdddd82545 0xbffffffffc3fc7b7 0xffbffffffffc3fc7

def z1267 : W := mkw 0xf7ffc2223fffff33 0xe0f7ffc2223fffff 0xf7ffe0003fffffff 0xc3f7ffe0003fffff

def z1268 : W := mkw 0x003560eec0ca5b00 0x08003560eec0ca5b 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z1269 : W := mkw 0x0000022205daff66 0x000000022205daff 0xe400000003ffff7c 0x02e400000003ffff

def z1270 : W := mkw 0x08003fffc4487d2f 0x1f08003fffc4487d 0x68001fffc0003f0c 0x3c68001fffc0003f

def z1271 : W := mkw 0x8400c0003bb78000 0xe08400c0003bb780 0x8400e0003fffc0f0 0x438400e0003fffc0

def z1272 : W := mkw 0x003575cdc0000000 0x0a003575cdc00000 0x187fffffc0000002 0xfc187fffffc00000

def z1273 : W := mkw 0x3b7d79dcc082c340 0x093b7d79dcc082c3 0x3bffffffc007c717 0xfc3bffffffc007c7

def z1274 : W := mkw 0x409306618cc63611 0x42409306618cc636 0x60030001c0063f1c 0x0460030001c0063f

def z1275 : W := mkw 0x0d2c1bba1578380f 0x010d2c1bba157838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z1276 : W := mkw 0xfbcabdddc0000000 0x1ffbcabdddc00000 0x1b8fffffc0000003 0x7c1b8fffffc00000

def z1277 : W := mkw 0x00116066c0cadb40 0x0800116066c0cadb 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z1278 : W := mkw 0xfbeebd9d40000000 0x17fbeebd9d400000 0x1bffffffc0000003 0xfc1bffffffc00000

def z1279 : W := mkw 0xf3fff5cdc0000000 0x0af3fff5cdc00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z1280 : W := mkw 0x3b6c799c40000000 0x093b6c799c400000 0x1bfcfffe00000003 0xf81bfcfffe000000

def z1281 : W := mkw 0x52d31761ae443401 0x0252d31761ae4434 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z1282 : W := mkw 0x0908bdddc0000000 0x1f0908bdddc00000 0x080cffffc0000000 0x7c080cffffc00000

def z1283 : W := mkw 0x77ff40003bb68000 0x6077ff40003bb680 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1284 : W := mkw 0xfbfffdddc8878610 0xdffbfffdddc88786 0x3bffffffc007c717 0xfc3bffffffc007c7

def z1285 : W := mkw 0xfbfffdddeb968000 0xfffbfffdddeb9680 0x1fffffffffc600d3 0xff1fffffffffc600

def z1286 : W := mkw 0xfa7559d880000000 0x1bfa7559d8800000 0x08701ffe00000000 0xb808701ffe000000

def z1287 : W := mkw 0x292c199800000000 0x01292c1998000000 0x080c1ffe00000000 0x38080c1ffe000000

def z1288 : W := mkw 0x003560ae41dad904 0x00003560ae41dad9 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z1289 : W := mkw 0x57db82223eef7f33 0x4057db82223eef7f 0xf7ffe0003fffffff 0xc3f7ffe0003fffff

def z1290 : W := mkw 0x3b6c1bba2648380f 0x013b6c1bba264838 0x5ffc1ffe3fc038cb 0xbb5ffc1ffe3fc038

def z1291 : W := mkw 0xd2f7c0002b978000 0xc0d2f7c0002b9780 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1292 : W := mkw 0xffca9f113e252433 0xe6ffca9f113e2524 0x03801e003c000081 0x0103801e003c0000

def z1293 : W := mkw 0x3b6c39dcc0000000 0x093b6c39dcc00000 0x1bfc1fffc0000003 0xbc1bfc1fffc00000

def z1294 : W := mkw 0x7bff199800000000 0x017bff1998000000 0x1bff1ffe00000003 0xb81bff1ffe000000

def z1295 : W := mkw 0x098abdddc0000000 0x1f098abdddc00000 0x0b801fffc0000001 0x3c0b801fffc00000

def z1296 : W := mkw 0xf27551e8a3d29211 0xfbf27551e8a3d292 0x007001e003c00040 0x90007001e003c000

def z1297 : W := mkw 0x3f48191032200000 0x213f481910322000 0x03801e003c000081 0x0103801e003c0000

def z1298 : W := mkw 0x52f715c980000000 0x0252f715c9800000 0x1bff1fffc0000003 0xbc1bff1fffc00000

def z1299 : W := mkw 0x0435400033b28000 0x200435400033b280 0x947fe0003fffc0f2 0xc3947fe0003fffc0

def z1300 : W := mkw 0x0000022205daff55 0x000000022205daff 0xe400000003ffff7c 0x02e400000003ffff

def z1301 : W := mkw 0xfffffdddfbb60000 0x7ffffffdddfbb600 0x9ffffffffffe00f3 0xff9ffffffffffe00

def z1302 : W := mkw 0xf77d400033b28000 0xe0f77d400033b280 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1303 : W := mkw 0x3f6c19ba33781804 0x213f6c19ba337818 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z1304 : W := mkw 0xfbca9d9900000000 0x17fbca9d99000000 0x0b801ffe00000001 0x380b801ffe000000

def z1305 : W := mkw 0x1a401bb826403001 0x011a401bb8264030 0x5ff01ffe3fc038cb 0xbb5ff01ffe3fc038

def z1306 : W := mkw 0xffffc8103bb78022 0xe4ffffc8103bb780 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1307 : W := mkw 0xfbfffdddc8040410 0x5ffbfffdddc80404 0x1bffffffc0000003 0xfc1bffffffc00000

def z1308 : W := mkw 0xfbeefdddc0000000 0x1ffbeefdddc00000 0x0b8cffffc0000001 0x7c0b8cffffc00000

def z1309 : W := mkw 0x52d317618cc63600 0x0252d317618cc636 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z1310 : W := mkw 0x3feebf9f7f3d6d22 0x253feebf9f7f3d6d 0xffffffffffffffff 0xffffffffffffffff

def z1311 : W := mkw 0x3f6c1bba3778380f 0x213f6c1bba377838 0xffff1ffffffe3fff 0xbfffff1ffffffe3f

def z1312 : W := mkw 0xa03560eec1dadb44 0xa8a03560eec1dadb 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z1313 : W := mkw 0xfbffddd980000000 0x1ffbffddd9800000 0x1bfc1ffe00000003 0xb81bfc1ffe000000

def z1314 : W := mkw 0xfbfffdddc1100000 0x1ffbfffdddc11000 0x9fffffffc3f80063 0xfe9fffffffc3f800

def z1315 : W := mkw 0x40932445c8864750 0x4a40932445c88647 0x20030001c0060714 0x0420030001c00607

def z1316 : W := mkw 0xfffff99c7bb78000 0xfdfffff99c7bb780 0x9ffffffe3fffc0f3 0xfb9ffffffe3fffc0

def z1317 : W := mkw 0xffca99103a250000 0xe1ffca99103a2500 0x03801e003c000081 0x0103801e003c0000

def z1318 : W := mkw 0x52d39761aec73631 0x4652d39761aec736 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z1319 : W := mkw 0x52f742222fdeff55 0x4052f742222fdeff 0xf7ffe0003fffffff 0xc3f7ffe0003fffff

def z1320 : W := mkw 0x08003fffc4487f77 0x0e08003fffc4487f 0x68001fffc0003f0c 0x3c68001fffc0003f

def z1321 : W := mkw 0x002402aa05583804 0x00002402aa055838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z1322 : W := mkw 0xf7ffc0883bb78000 0xe0f7ffc0883bb780 0x9fffe1fe3fffc0f3 0xfb9fffe1fe3fffc0

def z1323 : W := mkw 0xffca9f113e25241b 0xe3ffca9f113e2524 0x03801e003c000081 0x0103801e003c0000

def z1324 : W := mkw 0xf7ffc2223fffff66 0xe0f7ffc2223fffff 0xf7ffe0003fffffff 0xc3f7ffe0003fffff

def z1325 : W := mkw 0x040002223eee3e13 0x40040002223eee3e 0xe40000003ffe3ffc 0x03e40000003ffe3f

def z1326 : W := mkw 0xf7ffd5c9bbb78000 0xfbf7ffd5c9bbb780 0x9fffffe1ffffc0f3 0xf79fffffe1ffffc0

def z1327 : W := mkw 0xfbfffdddc192c340 0x1ffbfffdddc192c3 0xbfffffffc3ffc777 0xfebfffffffc3ffc7

def z1328 : W := mkw 0x08003fffc4487f33 0x1f08003fffc4487f 0x68001fffc0003f0c 0x3c68001fffc0003f

def z1329 : W := mkw 0x3b6c19d880000000 0x1b3b6c19d8800000 0x1bfc1ffe00000003 0xb81bfc1ffe000000

def z1330 : W := mkw 0x058aa6075c2d6d00 0x00058aa6075c2d6d 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z1331 : W := mkw 0x040002223f7d380f 0x20040002223f7d38 0xc40000003ffff8f8 0x03c40000003ffff8

def z1332 : W := mkw 0x08003dddc0000610 0x1f08003dddc00006 0x28001fffc0000704 0x3c28001fffc00007

def z1333 : W := mkw 0xff6c1bba3778380f 0xe1ff6c1bba377838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z1334 : W := mkw 0x17ca80003a250000 0x0017ca80003a2500 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1335 : W := mkw 0xf7ffc2223778380f 0x20f7ffc222377838 0xd7ffe0003ff838eb 0xc3d7ffe0003ff838

def z1336 : W := mkw 0x040002223ffffd2f 0xe0040002223ffffd 0xe40000003ffffffc 0x03e40000003fffff

def z1337 : W := mkw 0x3f6c1bba37783e1f 0x213f6c1bba37783e 0xfffc1ffe3ff83fef 0xbbfffc1ffe3ff83f

def z1338 : W := mkw 0x0d082a165c2d6d22 0x000d082a165c2d6d 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z1339 : W := mkw 0xfbfffdddc0820000 0x1ffbfffdddc08200 0x1fffffffc3c60053 0xfe1fffffffc3c600

def z1340 : W := mkw 0xfffffdddd1b38000 0xbffffffdddd1b380 0x9fffffffc3ffc073 0xfe9fffffffc3ffc0

def z1341 : W := mkw 0x1e401bba3778380f 0x211e401bba377838 0xdff01ffe3ff838eb 0xbbdff01ffe3ff838

def z1342 : W := mkw 0xc59bc0003bb78000 0xe0c59bc0003bb780 0x978fe0003fffc0f3 0x43978fe0003fffc0

def z1343 : W := mkw 0xf675422237fab80f 0xe0f675422237fab8 0xc47000003ff838e8 0x83c47000003ff838

def z1344 : W := mkw 0x1f6c1bba37783807 0x001f6c1bba377838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z1345 : W := mkw 0xfbfffddde3928000 0xfffbfffddde39280 0x9fffffffc3ffc073 0xfe9fffffffc3ffc0

def z1346 : W := mkw 0x0882bdddc8054520 0x1f0882bdddc80545 0x2803ffffc007c714 0x7c2803ffffc007c7

def z1347 : W := mkw 0x5ad33dddea860000 0x5f5ad33dddea8600 0x1ff31fffffc600d3 0xbf1ff31fffffc600

def z1348 : W := mkw 0x40936445c8860610 0x4a40936445c88606 0x2003e001c0060714 0x442003e001c00607

def z1349 : W := mkw 0xf7ffc4013bb78000 0xe0f7ffc4013bb780 0x9ffffe01ffffc0f3 0xe79ffffe01ffffc0

def z1350 : W := mkw 0xfffffdddfa250000 0xfffffffdddfa2500 0x9ffffffffc3fc0b3 0xff9ffffffffc3fc0

def z1351 : W := mkw 0x7bee1d9900000000 0x037bee1d99000000 0x1bfc1ffe00000003 0xb81bfc1ffe000000

def z1352 : W := mkw 0x003560eec1585904 0x08003560eec15859 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z1353 : W := mkw 0xfbffecddc0000000 0x0cfbffecddc00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z1354 : W := mkw 0xfbfffdddc8860000 0x5ffbfffdddc88600 0x1bffffffc0060013 0xfc1bffffffc00600

def z1355 : W := mkw 0x52d30661aec63600 0x4052d30661aec636 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z1356 : W := mkw 0xf2f740002b968000 0xe0f2f740002b9680 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1357 : W := mkw 0xc4b7c0003bb78000 0xe0c4b7c0003bb780 0x947fe0003fffc0f2 0xc3947fe0003fffc0

def z1358 : W := mkw 0x5bdbbdddc0000000 0x1f5bdbbdddc00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z1359 : W := mkw 0xfffffdddd9b78000 0xfffffffdddd9b780 0x9bffffffc03fc033 0xfc9bffffffc03fc0

def z1360 : W := mkw 0x3f6c1bba37787d2f 0x213f6c1bba37787d 0xfffc1ffe3ff83fef 0xbbfffc1ffe3ff83f

def z1361 : W := mkw 0x7fff1ff9bff63611 0x637fff1ff9bff636 0xffff1ffffffe3fff 0xbfffff1ffffffe3f

def z1362 : W := mkw 0xfffffdddf3b38000 0xfffffffdddf3b380 0x9bffffffc3f9c063 0xfc9bffffffc3f9c0

def z1363 : W := mkw 0x3f6c1b3237783803 0x203f6c1b32377838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z1364 : W := mkw 0xfbfffdddc0000000 0x1ffbfffdddc00000 0x0bf01fffc0000001 0xbc0bf01fffc00000

def z1365 : W := mkw 0xfbff9dd980000000 0x17fbff9dd9800000 0x1bff1fffc0000003 0xbc1bff1fffc00000

def z1366 : W := mkw 0x08003fffc4487f6f 0x0d08003fffc4487f 0x68001fffc0003f0c 0x3c68001fffc0003f

def z1367 : W := mkw 0xf2f775cdc0000000 0x1bf2f775cdc00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z1368 : W := mkw 0x3fee999818250000 0x013fee9998182500 0x9ffffffe3c3fc0b3 0xfb9ffffffe3c3fc0

def z1369 : W := mkw 0x12c217212ec63611 0x4012c217212ec636 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z1370 : W := mkw 0x203560eec1dadb4c 0x29203560eec1dadb 0xfc7fe1ffc3ffff7e 0xfefc7fe1ffc3ffff

def z1371 : W := mkw 0xf7ffc040bbb78200 0xe0f7ffc040bbb782 0xb7ffe001ffffc7f7 0xc7b7ffe001ffffc7

def z1372 : W := mkw 0xb7eec0003b358000 0xa0b7eec0003b3580 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1373 : W := mkw 0xf7ffc4013bb78400 0xe0f7ffc4013bb784 0xb7ffe001ffffc7f7 0xc7b7ffe001ffffc7

def z1374 : W := mkw 0x08003dddc0000000 0x1f08003dddc00000 0x180fffffc0000002 0x7c180fffffc00000

def z1375 : W := mkw 0xfffffdddfbb78000 0xfffffffdddfbb780 0x1bffffffffc000c3 0xfd1bffffffffc000

def z1376 : W := mkw 0x1b481b3026403001 0x001b481b30264030 0x5ffc1ffe3fc038cb 0xbb5ffc1ffe3fc038

def z1377 : W := mkw 0x3b6c1bba27583805 0x013b6c1bba275838 0xdffc1ffe3ff838eb 0xbbdffc1ffe3ff838

def z1378 : W := mkw 0x3f6c1bb83770300f 0x213f6c1bb8377030 0x1bfc1ffe3fc000c3 0xb91bfc1ffe3fc000

def z1379 : W := mkw 0xf7ffd5013bb78000 0xe2f7ffd5013bb780 0x97fffe003fffc0f3 0xc397fffe003fffc0

def z1380 : W := mkw 0xf7ffc0883bb78044 0xe8f7ffc0883bb780 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1381 : W := mkw 0x042440003bb78000 0xe0042440003bb780 0x840ce0003fffc0f0 0x43840ce0003fffc0

def z1382 : W := mkw 0x3b6cb99c40000000 0x053b6cb99c400000 0x1bfcfffe00000003 0xf81bfcfffe000000

def z1383 : W := mkw 0x3f6c9bba3779380f 0x213f6c9bba377938 0xdffcfffe3ff9f8eb 0xfbdffcfffe3ff9f8

def z1384 : W := mkw 0x56f740003bb78000 0xe056f740003bb780 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1385 : W := mkw 0x0000260744086d22 0x040000260744086d 0x60000001c0003f0c 0x0460000001c0003f

def z1386 : W := mkw 0xd2d35761aec6b611 0xc2d2d35761aec6b6 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z1387 : W := mkw 0xa5aec0003bb78000 0xe0a5aec0003bb780 0x978fe0003fffc0f3 0x43978fe0003fffc0

def z1388 : W := mkw 0x3b6c399c40000000 0x1d3b6c399c400000 0x1bfc1ffe00000003 0xb81bfc1ffe000000

def z1389 : W := mkw 0x3f6c1bba3778380f 0x213f6c1bba377838 0x83fc1ffe3ff800e1 0x9983fc1ffe3ff800

def z1390 : W := mkw 0x0824199800000000 0x0108241998000000 0x187c1ffe00000002 0xb8187c1ffe000000

def z1391 : W := mkw 0x08823dddc0000000 0x1f08823dddc00000 0x1b831fffc0000003 0x3c1b831fffc00000

def z1392 : W := mkw 0x050802223778380f 0x2005080222377838 0xd78c00003ff838eb 0x03d78c00003ff838

def z1393 : W := mkw 0x1240110022000000 0x0012401100220000 0x1ff01fe03fc000c3 0xb31ff01fe03fc000

def z1394 : W := mkw 0x040002221c6d7f33 0x00040002221c6d7f 0xe40000003c3fffbc 0x03e40000003c3fff

def z1395 : W := mkw 0x5ad33d55c0000000 0x065ad33d55c00000 0x1bf31fffc0000003 0xbc1bf31fffc00000

def z1396 : W := mkw 0x3beebdddc0000000 0x1f3beebdddc00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z1397 : W := mkw 0x040002223fffff33 0xe0040002223fffff 0xe40000003ffffffc 0x03e40000003fffff

def z1398 : W := mkw 0x3f6c19981020000a 0x213f6c1998102000 0x1bfc1ffe00000003 0xb81bfc1ffe000000

def z1399 : W := mkw 0x727551e8a3d2925d 0x6b727551e8a3d292 0x007001e003c00040 0x90007001e003c000

def z1400 : W := mkw 0x3f6c1bb83660300b 0x213f6c1bb8366030 0x5ffc1ffe3fc038cb 0xbb5ffc1ffe3fc038

def z1401 : W := mkw 0xfffffdddd020000a 0x3ffffffdddd02000 0x1bffffffc0000003 0xfc1bffffffc00000

def z1402 : W := mkw 0x52d317212ec63401 0x4052d317212ec634 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z1403 : W := mkw 0xfbfffdddc8040400 0x1ffbfffdddc80404 0x3bffffffc0060717 0xfc3bffffffc00607

def z1404 : W := mkw 0xfbfffd9d40000000 0x05fbfffd9d400000 0x1bffffffc0000003 0xfc1bffffffc00000

def z1405 : W := mkw 0x08003fffc4487f55 0x1f08003fffc4487f 0x68001fffc0003f0c 0x3c68001fffc0003f

def z1406 : W := mkw 0xffffecddfbb78000 0xecffffecddfbb780 0x9fffffffffffc0f3 0xff9fffffffffffc0

def z1407 : W := mkw 0xb77dc00033b38000 0xa0b77dc00033b380 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1408 : W := mkw 0x77ff02223ffe3e1f 0x6077ff02223ffe3e 0xf7ff00003ffe3fff 0x83f7ff00003ffe3f

def z1409 : W := mkw 0x09bfecddc887c760 0x0c09bfecddc887c7 0x3bffffffc007c717 0xfc3bffffffc007c7

def z1410 : W := mkw 0x7bffbdddc0000000 0x077bffbdddc00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z1411 : W := mkw 0x0435400019b78000 0x000435400019b780 0x947fe0003fffc0f2 0xc3947fe0003fffc0

def z1412 : W := mkw 0x0d8aaa165c2d6902 0x000d8aaa165c2d69 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z1413 : W := mkw 0xf27551e8a3d29255 0x5bf27551e8a3d292 0x007001e003c00040 0x90007001e003c000

def z1414 : W := mkw 0xbbeefd9d40000000 0x1dbbeefd9d400000 0x1bffffffc0000003 0xfc1bffffffc00000

def z1415 : W := mkw 0x52d39761aec73611 0x4252d39761aec736 0x7ff3ffe1ffc7ffdf 0xf77ff3ffe1ffc7ff

def z1416 : W := mkw 0x040002223fffbe1f 0xe0040002223fffbe 0xe40000003ffffffc 0x03e40000003fffff

def z1417 : W := mkw 0xc5bfc00019b78000 0xc0c5bfc00019b780 0x97ffe0003fffc0f3 0xc397ffe0003fffc0

def z1418 : W := mkw 0xad2cc89811318000 0xa1ad2cc898113180 0x800ce01e0039c020 0x48800ce01e0039c0

def z1419 : W := mkw 0xad2ce89e5139c966 0xacad2ce89e5139c9 0x800ce01e0039c020 0x48800ce01e0039c0

def z1420 : W := mkw 0xfbfffdddc0828240 0x1ffbfffdddc08282 0x1bffffffc0000003 0xfc1bffffffc00000

def z1421 : W := mkw 0x3bee1d9900000000 0x013bee1d99000000 0x1bff1fffc0000003 0xbc1bff1fffc00000

def z1422 : W := mkw 0xfbfffdddc9978000 0xdffbfffdddc99780 0x9fffffffc3ffc073 0xfe9fffffffc3ffc0

def z1423 : W := mkw 0xfbfff9dcc0000000 0x09fbfff9dcc00000 0x1bffffffc0000003 0xfc1bffffffc00000

def z1424 : W := mkw 0x1240132026403001 0x0012401320264030 0x7ff31fe1ffc63fdf 0xb77ff31fe1ffc63f

def z1425 : W := mkw 0x3b7d59d880000000 0x093b7d59d8800000 0x1bfc1ffe00000003 0xb81bfc1ffe000000

def z1426 : W := mkw 0x5ac23dddc0000000 0x1f5ac23dddc00000 0x0b801fffc0000001 0x3c0b801fffc00000

def z1427 : W := mkw 0x0d8a8e131c2d2c02 0x000d8a8e131c2d2c 0xff8ffe1ffc3fffbf 0x6fff8ffe1ffc3fff

def z1428 : W := mkw 0x000002222ece7f55 0x40000002222ece7f 0x640000003fc63fdc 0x03640000003fc63f

def z1429 : W := mkw 0xfbfffdddc0000000 0x1ffbfffdddc00000 0x03fcfffe00000001 0xd803fcfffe000000

def z1430 : W := mkw 0x08003fffc4487f5f 0x0b08003fffc4487f 0x68001fffc0003f0c 0x3c68001fffc0003f

def z1431 : W := mkw 0x0400022237fa3a0f 0x200400022237fa3a 0xe40000003ffe3ffc 0x03e40000003ffe3f

def z1432 : W := mkw 0xfbfffddde2820000 0x5ffbfffddde28200 0x1bffffffc3c00043 0xfc1bffffffc3c000

def z1433 : W := mkw 0x000002220558380f 0x0000000222055838 0xc400000003f83868 0x02c400000003f838

def z1434 : W := mkw 0x1bcabd1540000000 0x041bcabd15400000 0x1bffffffc0000003 0xfc1bffffffc00000

def z1435 : W := mkw 0x5ad31dd980000000 0x035ad31dd9800000 0x1bf31fffc0000003 0xbc1bf31fffc00000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(1,[z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z6,z3,z4,z5]),(0,[z0,z1,z2,z3,z7,z4,z5])],[(0,[z0,z1,z2,z3,z8,z4,z5]),(0,[z9,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z10]),(0,[z0,z1,z2,z3,z11,z4,z5]),(0,[z0,z12,z1,z13,z3,z4,z5]),(0,[z0,z14,z1,z2,z3,z4,z15]),(0,[z0,z16,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z4,z17]),(0,[z0,z1,z2,z3,z18,z4,z5])],[(0,[z0,z19,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z20,z4,z5])],[(0,[z0,z1,z21,z2,z3,z4,z5]),(0,[z0,z22,z1,z13,z3,z4,z5]),(1,[z0,z1,z2,z23,z24,z5]),(0,[z0,z25,z1,z2,z3,z4,z5]),(0,[z26,z0,z1,z2,z3,z27,z4]),(0,[z0,z1,z2,z3,z28,z4,z5])],[(0,[z0,z1,z29,z30,z2,z3,z4]),(0,[z0,z12,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z31,z4,z32])],[(0,[z33,z0,z1,z2,z3,z4,z5]),(0,[z0,z34,z1,z2,z3,z4,z32]),(0,[z35,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z36]),(0,[z0,z37,z1,z29,z2,z3,z4]),(0,[z0,z1,z2,z3,z38,z4,z5]),(0,[z0,z1,z39,z2,z3,z4,z5])],[(0,[z40,z0,z41,z2,z3,z4,z5]),(0,[z42,z1,z2,z3,z43,z4,z5]),(0,[z0,z1,z2,z44,z3,z4,z32]),(0,[z0,z22,z1,z2,z3,z4,z5]),(0,[z0,z45,z1,z2,z3,z4,z32]),(0,[z0,z46,z1,z2,z3,z47,z4])],[(1,[z0,z1,z2,z3,z4,z48]),(0,[z0,z49,z1,z2,z3,z4,z5]),(0,[z0,z50,z51,z1,z2,z3,z4])]],
   [[(1,[z0,z52,z2,z3,z4,z5]),(0,[z0,z1,z53,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z54]),(0,[z0,z1,z2,z3,z55,z4,z5]),(0,[z0,z56,z1,z2,z3,z4,z5])],[(1,[z0,z57,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z5,z58]),(0,[z0,z51,z1,z2,z44,z3,z4]),(0,[z0,z59,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z60,z5]),(1,[z0,z61,z2,z3,z4,z5]),(0,[z62,z0,z1,z2,z3,z4,z32]),(0,[z0,z1,z2,z3,z4,z5,z63]),(0,[z0,z1,z2,z3,z4,z64,z5]),(0,[z0,z1,z65,z2,z3,z4,z5]),(0,[z26,z0,z1,z2,z3,z4,z5])],[],[(0,[z66,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z67]),(0,[z0,z1,z2,z3,z4,z5,z68]),(0,[z0,z46,z1,z29,z2,z3,z4]),(0,[z0,z1,z2,z69,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z70]),(0,[z0,z71,z2,z3,z43,z4,z5]),(0,[z0,z37,z72,z1,z2,z3,z4])],[(0,[z0,z51,z1,z2,z3,z4,z73]),(1,[z0,z1,z2,z3,z74,z5])],[(0,[z40,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z75,z3,z4,z5]),(0,[z76,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z4,z77]),(0,[z0,z1,z2,z3,z78,z4,z5]),(0,[z0,z1,z2,z3,z79,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z80])]],
   [[(0,[z81,z0,z51,z1,z2,z3,z4]),(0,[z82,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z83,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z84,z5]),(0,[z85,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z86,z4,z5]),(0,[z0,z1,z2,z3,z87,z4,z5]),(0,[z0,z1,z2,z3,z4,z88,z5]),(0,[z0,z89,z1,z2,z3,z47,z4]),(0,[z0,z1,z2,z3,z90,z4,z5]),(0,[z0,z72,z1,z2,z3,z38,z5])],[(0,[z0,z91,z1,z2,z3,z4,z5])],[(0,[z92,z0,z1,z2,z3,z4,z5]),(0,[z1,z30,z2,z93,z3,z4,z5]),(0,[z0,z1,z2,z94,z3,z4,z5]),(0,[z0,z1,z95,z3,z38,z4,z5]),(0,[z0,z1,z2,z3,z96,z4,z5]),(0,[z0,z97,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z98,z3,z4,z5]),(0,[z99,z0,z1,z2,z3,z4,z5]),(0,[z0,z100,z1,z2,z3,z4,z5]),(0,[z0,z46,z1,z2,z3,z101,z4]),(0,[z0,z1,z2,z3,z4,z5,z102]),(0,[z0,z1,z2,z3,z103,z4,z5]),(0,[z0,z1,z104,z2,z3,z4,z5]),(0,[z105,z0,z1,z2,z3,z4,z32]),(0,[z0,z51,z106,z1,z2,z3,z4])],[(0,[z0,z1,z107,z2,z3,z4,z5]),(0,[z108,z0,z1,z2,z3,z4,z32]),(0,[z0,z109,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z110,z4,z5]),(0,[z111,z0,z1,z2,z23,z4,z5])],[(1,[z112,z1,z2,z3,z113,z5]),(0,[z0,z114,z1,z29,z2,z3,z4]),(0,[z0,z51,z114,z1,z2,z3,z4]),(0,[z0,z1,z2,z115,z3,z4,z5]),(0,[z116,z0,z1,z2,z3,z4,z5]),(0,[z117,z0,z46,z1,z2,z3,z4])],[(0,[z0,z118,z1,z2,z3,z4,z5]),(0,[z0,z119,z1,z2,z3,z4,z5]),(0,[z0,z89,z1,z29,z2,z3,z4]),(0,[z0,z46,z1,z3,z120,z4,z5]),(0,[z0,z1,z2,z3,z4,z32,z121])],[(0,[z0,z1,z122,z2,z3,z5,z36]),(0,[z123,z0,z1,z2,z3,z4,z5]),(0,[z124,z0,z1,z2,z3,z4,z5]),(0,[z0,z51,z1,z2,z3,z28,z4]),(0,[z0,z1,z2,z3,z125,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z126,z4,z5]),(0,[z0,z127,z1,z2,z3,z4,z5])],[(1,[z0,z128,z1,z3,z4,z5]),(0,[z0,z1,z2,z129,z3,z4,z5]),(0,[z0,z1,z2,z3,z130,z4,z5]),(0,[z131,z0,z46,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z132,z133,z4]),(0,[z0,z134,z1,z2,z3,z4,z5]),(0,[z0,z51,z1,z2,z3,z135,z4]),(0,[z0,z46,z89,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z5,z136]),(0,[z0,z1,z2,z3,z137,z4,z5]),(0,[z0,z138,z46,z1,z2,z3,z4]),(1,[z0,z1,z2,z3,z38,z32]),(0,[z139,z0,z51,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z140,z5]),(0,[z141,z0,z1,z2,z3,z4,z5]),(0,[z0,z34,z1,z2,z3,z4,z136]),(1,[z0,z1,z2,z142,z4,z143])],[(0,[z0,z1,z2,z3,z4,z144,z5]),(0,[z0,z1,z145,z29,z2,z3,z4]),(1,[z0,z1,z146,z2,z4,z5]),(0,[z0,z147,z1,z2,z3,z4,z5]),(0,[z148,z0,z1,z2,z3,z4,z5]),(0,[z0,z51,z1,z2,z142,z3,z4]),(0,[z0,z1,z2,z3,z4,z149,z32])],[(0,[z150,z0,z1,z2,z3,z4,z5]),(0,[z0,z151,z1,z2,z3,z4,z5]),(1,[z0,z152,z1,z2,z3,z4]),(0,[z0,z1,z153,z2,z3,z4,z5]),(1,[z0,z51,z1,z2,z3,z32])],[(0,[z112,z0,z1,z2,z3,z5,z32]),(0,[z0,z41,z2,z13,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z154,z5]),(0,[z0,z51,z1,z155,z2,z3,z4]),(0,[z0,z46,z1,z122,z2,z3,z4]),(0,[z0,z1,z2,z142,z3,z27,z4])],[(0,[z0,z156,z1,z2,z3,z4,z5]),(0,[z0,z46,z1,z41,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z24,z5])],[(0,[z0,z1,z157,z2,z13,z3,z5]),(0,[z0,z1,z145,z3,z101,z4,z5]),(0,[z111,z0,z1,z2,z3,z24,z5])]],
   [[(0,[z0,z1,z1,z2,z3,z4,z5]),(0,[z0,z1,z158,z2,z3,z4,z5]),(0,[z0,z1,z2,z159,z3,z4,z5]),(0,[z160,z0,z1,z2,z3,z4,z5]),(0,[z0,z46,z22,z1,z2,z3,z4]),(1,[z0,z1,z161,z3,z4,z5]),(0,[z0,z114,z1,z2,z162,z4,z5]),(0,[z0,z1,z2,z163,z3,z4,z5]),(0,[z0,z1,z2,z3,z135,z4,z164]),(0,[z0,z46,z1,z2,z3,z4,z24]),(0,[z0,z1,z2,z23,z3,z24,z5])],[(0,[z81,z0,z22,z2,z3,z4,z5]),(0,[z165,z0,z1,z29,z2,z3,z4]),(0,[z166,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z167,z4,z5]),(0,[z0,z168,z1,z2,z3,z4,z5])],[(0,[z169,z0,z1,z2,z3,z4,z5]),(0,[z170,z0,z1,z2,z3,z43,z4]),(0,[z131,z1,z2,z44,z3,z4,z5]),(0,[z112,z0,z1,z2,z3,z4,z32]),(0,[z0,z1,z2,z3,z4,z171,z5]),(0,[z0,z1,z2,z3,z4,z5,z172]),(1,[z0,z37,z1,z2,z3,z4]),(0,[z0,z1,z29,z2,z3,z4,z173]),(0,[z0,z1,z29,z2,z3,z4,z102]),(0,[z0,z174,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z175,z4,z5]),(0,[z176,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z177,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z178]),(0,[z0,z1,z2,z3,z179,z4,z5]),(0,[z0,z1,z29,z2,z3,z4,z180]),(0,[z0,z12,z1,z181,z3,z4,z5]),(0,[z0,z46,z1,z2,z3,z55,z4]),(0,[z117,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z73,z5,z182]),(0,[z0,z183,z1,z2,z3,z4,z5]),(0,[z0,z184,z1,z2,z3,z4,z5]),(0,[z0,z51,z1,z2,z3,z4,z185]),(0,[z0,z1,z186,z29,z2,z3,z4]),(0,[z187,z0,z46,z1,z2,z3,z4]),(0,[z0,z188,z1,z2,z3,z4,z5])],[(0,[z0,z189,z1,z2,z3,z4,z5]),(0,[z0,z1,z30,z2,z3,z4,z32]),(0,[z0,z22,z1,z181,z3,z4,z5]),(0,[z0,z190,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z191,z4,z5]),(0,[z0,z1,z3,z55,z120,z4,z5]),(0,[z0,z1,z2,z3,z192,z4,z5])],[(0,[z0,z193,z1,z2,z3,z4,z5]),(0,[z0,z51,z1,z2,z3,z113,z4]),(0,[z0,z194,z1,z2,z3,z4,z32]),(0,[z0,z72,z1,z2,z3,z4,z5]),(1,[z0,z1,z95,z3,z4,z5])],[(0,[z0,z195,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z196,z3,z4,z5]),(0,[z0,z1,z2,z93,z3,z4,z32]),(0,[z112,z0,z14,z1,z2,z3,z5]),(1,[z0,z1,z2,z3,z191,z5]),(0,[z0,z197,z1,z2,z3,z38,z5])]],
   [[(0,[z198,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z29,z2,z3,z4,z199]),(0,[z112,z0,z72,z1,z2,z3,z5]),(0,[z200,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z162,z3,z4,z32]),(0,[z0,z1,z29,z2,z3,z110,z5])],[(1,[z0,z1,z2,z3,z4,z201])],[(0,[z202,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z61,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z203,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z204]),(1,[z0,z1,z2,z3,z205,z4]),(0,[z0,z46,z1,z2,z3,z4,z5]),(0,[z0,z197,z51,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z4,z5,z206]),(1,[z0,z1,z29,z181,z3,z4])],[(0,[z0,z1,z207,z2,z3,z4,z5]),(0,[z208,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z209,z2,z3,z4,z5]),(0,[z0,z1,z2,z142,z3,z210,z5])],[(0,[z0,z22,z2,z13,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z211,z5]),(0,[z0,z1,z2,z3,z4,z5,z212]),(0,[z0,z1,z29,z2,z162,z3,z4]),(0,[z0,z1,z2,z3,z4,z5,z213]),(0,[z0,z89,z2,z3,z4,z5,z136]),(0,[z0,z214,z1,z2,z3,z4,z36]),(0,[z0,z1,z2,z3,z215,z4,z5]),(0,[z0,z1,z2,z3,z28,z5,z32]),(0,[z0,z1,z2,z3,z4,z32,z216])],[(0,[z217,z0,z22,z1,z3,z4,z5]),(0,[z0,z218,z1,z2,z3,z4,z5]),(0,[z219,z0,z1,z2,z3,z4,z5]),(0,[z0,z220,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z4,z221]),(0,[z222,z0,z51,z1,z2,z3,z4]),(0,[z0,z1,z223,z2,z3,z4,z5])],[(0,[z224,z0,z1,z2,z3,z4,z5]),(0,[z131,z0,z1,z2,z44,z4,z5]),(0,[z0,z1,z2,z225,z3,z4,z5]),(0,[z0,z1,z145,z2,z101,z4,z5]),(0,[z0,z46,z1,z145,z2,z3,z4]),(0,[z0,z1,z2,z3,z38,z5,z32]),(1,[z0,z1,z2,z3,z4,z32])]],
   [[(0,[z81,z0,z226,z2,z3,z4,z5]),(0,[z0,z1,z2,z227,z3,z4,z5]),(0,[z0,z228,z1,z226,z3,z4,z5]),(0,[z0,z229,z1,z226,z2,z3,z5]),(0,[z0,z46,z230,z1,z2,z3,z4]),(0,[z217,z0,z46,z1,z2,z3,z4]),(0,[z0,z1,z231,z2,z3,z4,z5]),(0,[z0,z14,z194,z2,z3,z4,z5]),(0,[z0,z1,z122,z2,z3,z55,z5]),(0,[z0,z1,z122,z2,z3,z24,z5]),(0,[z0,z1,z2,z3,z18,z4,z32])],[(0,[z165,z0,z46,z1,z2,z3,z4]),(1,[z0,z71,z2,z3,z4,z5]),(0,[z111,z112,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z232,z4,z5]),(0,[z0,z12,z22,z2,z3,z4,z5])],[(0,[z0,z233,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z234,z4,z5]),(0,[z0,z235,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z28,z4,z32])],[(0,[z0,z1,z236,z2,z3,z4,z5]),(0,[z0,z1,z2,z237,z3,z4,z5]),(0,[z0,z12,z1,z2,z3,z4,z32]),(0,[z0,z114,z1,z2,z3,z4,z5])],[(0,[z42,z230,z1,z2,z3,z4,z5]),(0,[z0,z46,z1,z2,z93,z3,z4]),(0,[z0,z1,z29,z2,z13,z3,z4]),(0,[z0,z89,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z238,z4,z5]),(0,[z0,z1,z2,z3,z38,z4,z32])],[(0,[z0,z2,z83,z3,z43,z4,z5]),(0,[z0,z22,z1,z2,z3,z4,z32]),(0,[z0,z109,z1,z2,z13,z3,z5]),(0,[z0,z239,z1,z2,z3,z4,z5]),(0,[z0,z34,z51,z1,z2,z3,z4]),(0,[z0,z1,z2,z240,z3,z4,z5])],[(0,[z241,z0,z1,z2,z3,z4,z5]),(0,[z0,z242,z1,z2,z3,z4,z5]),(0,[z243,z0,z1,z2,z3,z4,z5]),(0,[z0,z45,z51,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z244,z5]),(0,[z0,z1,z2,z3,z120,z4,z5])],[(0,[z0,z1,z2,z3,z245,z4,z5]),(0,[z246,z0,z1,z2,z3,z4,z5]),(0,[z247,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z248,z2,z3,z4,z5]),(0,[z0,z51,z1,z2,z181,z3,z4]),(0,[z0,z1,z2,z3,z55,z4,z32]),(0,[z0,z1,z2,z3,z249,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z250,z5]),(0,[z42,z0,z1,z29,z2,z3,z4])],[(0,[z251,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z29,z2,z3,z43,z4]),(0,[z85,z0,z1,z2,z3,z4,z201]),(0,[z0,z1,z145,z2,z3,z4,z5]),(0,[z0,z1,z29,z2,z3,z120,z4]),(0,[z0,z1,z2,z252,z3,z4,z5]),(0,[z26,z0,z1,z2,z3,z4,z32])],[(0,[z0,z1,z2,z3,z253,z4,z5]),(0,[z85,z0,z1,z2,z3,z5,z32]),(0,[z62,z0,z51,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z5,z254])],[(0,[z0,z255,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z203,z4]),(0,[z131,z0,z114,z1,z2,z4,z5]),(0,[z0,z1,z256,z2,z3,z4,z5]),(0,[z0,z1,z161,z3,z133,z4,z5]),(0,[z0,z1,z2,z257,z3,z4,z5]),(0,[z0,z34,z2,z3,z47,z4,z5]),(1,[z0,z46,z1,z29,z3,z4])],[(0,[z81,z42,z1,z2,z3,z4,z5]),(0,[z40,z0,z22,z2,z3,z4,z5]),(0,[z0,z258,z1,z2,z3,z4,z5]),(0,[z0,z1,z41,z29,z2,z3,z4])],[(0,[z0,z1,z259,z3,z43,z4,z5]),(0,[z1,z2,z260,z13,z3,z4,z5]),(0,[z261,z0,z1,z2,z3,z4,z5]),(0,[z0,z14,z1,z2,z3,z5,z32]),(0,[z0,z51,z1,z2,z3,z120,z4]),(0,[z0,z197,z1,z2,z3,z4,z5])],[(0,[z40,z0,z1,z2,z3,z4,z32]),(1,[z0,z1,z262,z3,z4,z5]),(0,[z0,z1,z263,z2,z13,z4,z5]),(0,[z0,z152,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z264,z4,z5]),(0,[z0,z51,z1,z2,z3,z47,z4])],[(0,[z165,z0,z1,z2,z3,z4,z5]),(0,[z85,z0,z1,z2,z3,z4,z32]),(0,[z265,z0,z1,z2,z3,z4,z5]),(0,[z0,z266,z1,z2,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z267,z4,z5]),(0,[z141,z0,z1,z2,z3,z43,z5]),(0,[z0,z268,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z181,z3,z20,z4]),(0,[z0,z1,z2,z3,z4,z5,z269]),(0,[z0,z270,z46,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z271,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z272]),(1,[z111,z0,z1,z2,z38,z5]),(0,[z0,z97,z1,z2,z3,z4,z32])],[(0,[z0,z1,z273,z2,z3,z4,z5]),(0,[z0,z1,z2,z274,z3,z4,z5]),(0,[z0,z1,z2,z275,z3,z4,z5])],[(0,[z0,z1,z276,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z277,z5]),(0,[z131,z0,z1,z155,z2,z4,z5]),(0,[z0,z1,z2,z3,z278,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z279]),(0,[z0,z1,z2,z3,z280,z4,z5]),(0,[z105,z0,z51,z1,z2,z3,z4])],[(0,[z0,z1,z281,z2,z3,z4,z5]),(0,[z85,z0,z14,z1,z2,z3,z5]),(0,[z108,z0,z51,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z5,z182]),(0,[z0,z1,z2,z3,z282,z4,z5]),(0,[z0,z51,z1,z29,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z5,z283])],[(1,[z0,z1,z284,z2,z4,z5]),(0,[z85,z0,z72,z1,z2,z3,z5]),(0,[z112,z0,z1,z2,z3,z113,z5]),(1,[z0,z1,z2,z3,z4,z285]),(0,[z0,z1,z286,z2,z3,z4,z5]),(0,[z287,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z288,z2,z3,z4,z5]),(0,[z0,z72,z1,z181,z3,z4,z5]),(0,[z289,z0,z1,z2,z3,z4,z5]),(0,[z0,z46,z1,z2,z23,z3,z4]),(0,[z0,z1,z2,z3,z24,z5,z32]),(0,[z0,z1,z2,z142,z4,z5,z143]),(0,[z0,z1,z2,z3,z290,z4,z5])],[(0,[z0,z1,z2,z3,z291,z4,z5]),(0,[z0,z1,z2,z3,z4,z199,z5]),(0,[z0,z1,z2,z292,z3,z4,z5]),(0,[z0,z1,z181,z3,z120,z4,z5])],[(0,[z81,z0,z45,z2,z3,z4,z5]),(0,[z81,z0,z2,z162,z3,z4,z5]),(0,[z170,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z13,z3,z4,z5]),(0,[z0,z14,z2,z3,z4,z5,z185]),(0,[z0,z1,z2,z3,z4,z36,z32]),(0,[z111,z0,z46,z1,z2,z3,z4])]],
   [[(0,[z42,z0,z46,z1,z2,z3,z4]),(1,[z0,z1,z259,z3,z4,z5]),(0,[z0,z1,z29,z2,z44,z3,z4]),(0,[z293,z0,z1,z2,z3,z4,z5]),(0,[z0,z114,z1,z2,z133,z4,z5]),(0,[z0,z14,z72,z1,z2,z3,z5]),(0,[z294,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z295,z2,z3,z4,z5]),(0,[z0,z296,z51,z1,z2,z3,z4])],[(0,[z297,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z2,z3,z4,z5])],[(0,[z81,z40,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z4,z298]),(0,[z0,z1,z2,z299,z3,z4,z5]),(0,[z300,z0,z1,z2,z3,z4,z5]),(0,[z62,z26,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z301,z3,z4,z5]),(0,[z0,z302,z1,z2,z3,z4,z5]),(0,[z0,z51,z1,z2,z3,z101,z4]),(0,[z0,z46,z1,z2,z3,z4,z303]),(0,[z0,z304,z1,z2,z3,z4,z5])],[(0,[z40,z0,z230,z2,z3,z4,z5]),(0,[z0,z305,z1,z2,z93,z3,z5]),(0,[z131,z0,z1,z29,z2,z3,z4]),(0,[z306,z0,z1,z2,z3,z4,z5]),(0,[z0,z34,z1,z2,z142,z3,z4]),(0,[z307,z0,z46,z1,z2,z3,z4]),(0,[z308,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z309,z4,z5])],[(0,[z0,z1,z29,z2,z3,z4,z73]),(0,[z0,z1,z2,z3,z4,z24,z32]),(0,[z26,z0,z1,z2,z3,z4,z143])],[(0,[z310,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z311,z5]),(0,[z0,z1,z312,z2,z3,z4,z5]),(1,[z0,z1,z145,z29,z3,z4]),(0,[z0,z1,z2,z313,z3,z4,z5])],[(0,[z0,z1,z2,z3,z314,z4,z5]),(0,[z0,z1,z2,z315,z3,z4,z5]),(0,[z0,z1,z2,z3,z133,z4,z5]),(0,[z0,z114,z1,z155,z2,z4,z5]),(0,[z111,z0,z194,z1,z2,z3,z5]),(1,[z0,z1,z29,z3,z55,z4]),(1,[z0,z1,z3,z316,z4,z5])]],
   [[(0,[z0,z1,z317,z2,z3,z4,z5]),(1,[z85,z0,z1,z2,z3,z32]),(0,[z0,z318,z1,z2,z3,z4,z5]),(0,[z0,z1,z319,z2,z3,z4,z5]),(0,[z0,z1,z155,z29,z2,z3,z4])],[(0,[z0,z1,z2,z3,z320,z4,z5]),(0,[z0,z1,z2,z3,z135,z4,z32]),(0,[z0,z51,z89,z1,z2,z3,z4]),(0,[z0,z72,z1,z2,z3,z5,z36]),(0,[z321,z0,z72,z1,z2,z3,z4]),(0,[z0,z1,z3,z120,z4,z5,z102]),(0,[z0,z1,z2,z3,z322,z4,z5])],[(0,[z0,z1,z284,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z201,z5]),(0,[z112,z0,z51,z1,z2,z3,z4]),(0,[z0,z323,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z324,z3,z4,z5]),(1,[z0,z1,z2,z3,z4,z244])],[(1,[z0,z325,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z326,z4,z5]),(0,[z0,z327,z1,z2,z3,z4,z5]),(0,[z0,z46,z194,z1,z2,z3,z4])],[(0,[z0,z1,z2,z328,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z185])],[(0,[z0,z51,z1,z122,z2,z3,z4]),(0,[z0,z72,z1,z2,z3,z4,z32])],[(0,[z42,z0,z1,z2,z3,z4,z5]),(0,[z26,z108,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z329,z3,z4,z5]),(0,[z0,z194,z51,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z5,z173]),(0,[z0,z1,z29,z2,z3,z28,z4]),(0,[z0,z1,z2,z3,z4,z5,z330]),(0,[z0,z1,z2,z3,z331,z4,z5])],[(0,[z0,z1,z262,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z180]),(0,[z0,z1,z29,z2,z3,z27,z4]),(0,[z0,z1,z2,z23,z3,z332,z4]),(0,[z0,z1,z95,z2,z3,z4,z5])]],
   [[(0,[z0,z333,z1,z2,z3,z4,z5]),(0,[z0,z51,z22,z1,z2,z3,z4]),(0,[z0,z14,z1,z2,z3,z135,z5]),(0,[z0,z1,z29,z2,z3,z135,z4]),(0,[z0,z1,z334,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z335]),(0,[z165,z0,z1,z30,z3,z4,z5]),(0,[z165,z1,z30,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z336,z4,z5]),(0,[z62,z1,z2,z3,z4,z73,z5]),(0,[z321,z0,z46,z1,z2,z3,z4]),(0,[z0,z46,z1,z2,z3,z4,z32]),(0,[z0,z1,z3,z290,z4,z5,z143]),(0,[z0,z1,z2,z3,z4,z337,z5]),(1,[z0,z1,z223,z2,z3,z4])],[(0,[z217,z1,z2,z93,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z338]),(0,[z0,z1,z2,z3,z4,z73,z5]),(0,[z0,z339,z1,z2,z3,z4,z5]),(0,[z0,z1,z41,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z340]),(0,[z0,z46,z1,z2,z3,z4,z36]),(0,[z0,z1,z29,z2,z142,z3,z4])],[(0,[z0,z1,z341,z2,z3,z4,z5]),(0,[z0,z342,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z343,z4,z5]),(0,[z0,z51,z1,z2,z3,z55,z4]),(0,[z0,z51,z1,z2,z3,z27,z4])],[(0,[z344,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z345,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z346,z5]),(0,[z0,z1,z2,z3,z4,z210,z5])],[(0,[z0,z128,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z347]),(0,[z0,z1,z348,z2,z3,z4,z5]),(0,[z62,z0,z1,z2,z3,z4,z180]),(0,[z0,z349,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z4,z350])],[(0,[z165,z0,z1,z181,z3,z4,z5]),(0,[z42,z0,z1,z2,z44,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z351]),(0,[z0,z1,z352,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z353,z4,z5])],[(0,[z354,z0,z1,z2,z3,z4,z5]),(0,[z217,z230,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z355,z4,z5]),(0,[z112,z0,z1,z2,z3,z199,z5]),(0,[z0,z1,z2,z3,z101,z4,z32]),(0,[z0,z1,z2,z3,z356,z4,z5]),(0,[z0,z1,z29,z3,z55,z4,z5]),(1,[z0,z51,z1,z2,z3,z4])]],
   [[(1,[z0,z228,z1,z3,z4,z5]),(0,[z108,z1,z2,z3,z4,z5,z180]),(0,[z357,z0,z1,z2,z3,z4,z5]),(0,[z0,z2,z3,z47,z4,z5,z136]),(0,[z0,z1,z145,z2,z4,z24,z5]),(0,[z0,z1,z29,z358,z2,z3,z4]),(0,[z0,z1,z29,z2,z3,z5,z173])],[(1,[z0,z229,z1,z2,z3,z5]),(0,[z359,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z360,z3,z4,z5])],[(0,[z0,z1,z361,z2,z3,z4,z5]),(0,[z40,z0,z45,z2,z3,z4,z5]),(0,[z85,z0,z1,z2,z3,z113,z5]),(0,[z0,z342,z1,z2,z3,z113,z4]),(1,[z0,z1,z362,z2,z4,z5]),(0,[z0,z114,z1,z2,z3,z4,z32]),(0,[z0,z1,z363,z2,z3,z4,z5]),(0,[z0,z1,z364,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z365,z4,z5]),(0,[z0,z51,z1,z2,z3,z4,z5])],[(0,[z217,z0,z1,z29,z2,z3,z4]),(0,[z0,z52,z2,z93,z3,z4,z5]),(0,[z0,z12,z51,z1,z2,z3,z4]),(1,[z0,z14,z1,z2,z3,z32]),(0,[z0,z1,z29,z2,z3,z4,z185]),(0,[z0,z89,z1,z2,z3,z4,z32]),(0,[z111,z0,z1,z2,z38,z4,z5])],[(0,[z0,z1,z2,z3,z4,z298,z5]),(0,[z1,z2,z3,z366,z133,z4,z5]),(0,[z367,z0,z1,z2,z3,z4,z5]),(0,[z0,z194,z1,z2,z3,z5,z32]),(0,[z0,z1,z155,z2,z101,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z368]),(0,[z0,z1,z122,z3,z4,z5,z36]),(1,[z0,z1,z29,z2,z3,z110]),(0,[z0,z46,z1,z369,z2,z3,z4])],[(0,[z0,z325,z1,z226,z2,z3,z4]),(0,[z0,z50,z1,z2,z3,z4,z5]),(0,[z0,z1,z29,z2,z3,z113,z4]),(1,[z0,z1,z155,z181,z4,z5]),(0,[z0,z1,z2,z370,z3,z4,z5]),(0,[z0,z1,z2,z3,z55,z4,z350]),(0,[z371,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z120,z4,z32]),(0,[z26,z0,z1,z2,z27,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z372]),(0,[z0,z1,z2,z3,z373,z4,z5]),(0,[z0,z374,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z375,z4,z5]),(0,[z0,z37,z1,z2,z3,z4,z5]),(0,[z0,z376,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z377,z4,z5])],[(0,[z112,z0,z194,z1,z2,z3,z5]),(0,[z108,z0,z1,z2,z3,z4,z180]),(0,[z378,z1,z2,z13,z3,z4,z5]),(0,[z0,z51,z1,z145,z2,z3,z4]),(0,[z0,z1,z2,z142,z3,z4,z5]),(0,[z0,z1,z379,z2,z3,z4,z5])]],
   [[(0,[z0,z51,z230,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z380,z5]),(1,[z0,z45,z2,z133,z4,z5]),(0,[z381,z1,z2,z3,z133,z4,z5]),(0,[z0,z1,z145,z3,z120,z4,z5]),(0,[z0,z197,z1,z2,z3,z5,z36])],[(0,[z0,z1,z2,z181,z3,z4,z5]),(0,[z0,z1,z382,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z383,z4,z5]),(0,[z26,z0,z51,z1,z2,z3,z4])],[(0,[z230,z1,z2,z44,z3,z4,z5]),(0,[z131,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z384,z4,z5]),(0,[z42,z0,z114,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z385,z4,z5]),(0,[z0,z386,z1,z2,z3,z4,z5]),(1,[z0,z242,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z5,z387]),(0,[z0,z1,z2,z161,z3,z4,z5]),(1,[z0,z89,z2,z3,z4,z136]),(0,[z0,z138,z1,z2,z3,z4,z5]),(0,[z0,z72,z1,z2,z3,z24,z5]),(0,[z0,z1,z29,z3,z4,z5,z102]),(1,[z0,z197,z51,z1,z2,z3])],[(0,[z0,z1,z2,z3,z4,z5,z388]),(0,[z0,z1,z2,z3,z389,z4,z5]),(0,[z0,z1,z2,z390,z3,z4,z5]),(0,[z0,z1,z2,z3,z391,z4,z5])],[(0,[z0,z51,z1,z2,z93,z3,z4]),(0,[z0,z1,z2,z3,z392,z4,z5]),(0,[z0,z197,z1,z2,z3,z4,z32])],[(0,[z393,z0,z1,z2,z3,z4,z5]),(1,[z0,z22,z13,z3,z4,z5]),(0,[z0,z1,z2,z394,z3,z4,z5]),(0,[z0,z46,z1,z2,z3,z4,z143])],[(0,[z40,z0,z51,z1,z2,z3,z4]),(0,[z165,z0,z1,z2,z3,z4,z32]),(0,[z0,z46,z1,z2,z3,z4,z136]),(0,[z0,z1,z155,z2,z3,z4,z5])],[(0,[z85,z0,z51,z1,z2,z3,z4]),(0,[z0,z395,z1,z2,z3,z4,z5]),(0,[z0,z396,z1,z2,z3,z4,z5]),(0,[z0,z1,z145,z2,z181,z4,z5]),(1,[z0,z1,z145,z101,z4,z5])]],
   [[(0,[z0,z1,z2,z397,z3,z4,z5]),(1,[z0,z109,z1,z2,z3,z5]),(0,[z0,z398,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z216])],[(0,[z0,z305,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z399]),(0,[z0,z197,z14,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z47,z400,z5]),(0,[z111,z0,z1,z155,z2,z4,z5]),(0,[z0,z46,z188,z1,z2,z3,z4]),(0,[z0,z1,z401,z3,z4,z5,z143])],[(0,[z42,z0,z1,z155,z2,z4,z5]),(0,[z0,z1,z2,z3,z402,z4,z5]),(0,[z0,z14,z51,z1,z2,z3,z4]),(1,[z0,z1,z2,z3,z28,z32])],[(0,[z0,z1,z2,z403,z3,z4,z5]),(0,[z0,z1,z2,z3,z404,z4,z5]),(0,[z0,z1,z2,z3,z405,z4,z5]),(0,[z0,z1,z146,z2,z3,z4,z5]),(0,[z0,z46,z1,z2,z2,z3,z4])],[(0,[z81,z1,z226,z2,z3,z4,z5]),(0,[z0,z1,z406,z2,z3,z4,z5]),(0,[z407,z0,z1,z2,z3,z4,z5]),(0,[z112,z0,z1,z122,z2,z3,z5])],[(0,[z230,z1,z226,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z199,z32]),(0,[z0,z34,z1,z29,z2,z3,z4]),(0,[z187,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z36,z32]),(0,[z0,z1,z2,z3,z55,z5,z32]),(0,[z408,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z409,z3,z4,z5]),(0,[z0,z45,z1,z29,z2,z3,z4]),(0,[z0,z1,z2,z3,z410,z4,z5]),(0,[z0,z1,z29,z2,z181,z3,z4])],[(0,[z411,z0,z1,z2,z3,z4,z5])]],
   [[(0,[z412,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z413,z3,z4,z5]),(0,[z0,z1,z2,z181,z3,z4,z77])],[(0,[z0,z414,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z415,z3,z4,z5]),(0,[z0,z416,z1,z226,z2,z3,z4]),(0,[z85,z1,z2,z3,z4,z199,z5]),(0,[z0,z46,z1,z2,z13,z3,z4]),(0,[z111,z0,z1,z29,z2,z3,z4])],[(0,[z417,z0,z1,z2,z3,z4,z5]),(0,[z0,z218,z1,z2,z93,z3,z4]),(0,[z0,z1,z418,z2,z3,z4,z5]),(1,[z0,z419,z1,z2,z3,z5]),(0,[z0,z1,z122,z2,z3,z4,z368]),(1,[z0,z1,z2,z3,z332,z4]),(0,[z0,z1,z2,z3,z420,z4,z5]),(0,[z308,z0,z1,z2,z3,z4,z32])],[(0,[z0,z1,z2,z3,z421,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z422]),(1,[z0,z1,z2,z3,z5,z173]),(0,[z0,z1,z2,z38,z4,z24,z5])],[(0,[z0,z423,z1,z2,z3,z4,z5]),(0,[z0,z61,z2,z93,z3,z4,z5]),(0,[z0,z1,z29,z2,z3,z47,z4]),(0,[z0,z1,z2,z181,z3,z424,z5])],[(0,[z0,z1,z2,z3,z425,z4,z5]),(1,[z170,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z113,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z426]),(0,[z427,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z133,z4,z32]),(0,[z0,z1,z2,z3,z4,z32,z32])],[(0,[z0,z428,z1,z226,z2,z4,z5]),(0,[z0,z1,z429,z2,z3,z4,z5]),(0,[z430,z0,z1,z2,z3,z4,z5]),(0,[z0,z194,z1,z2,z3,z135,z5]),(1,[z0,z1,z122,z29,z3,z4]),(0,[z0,z1,z431,z3,z4,z5,z32]),(0,[z160,z0,z51,z1,z2,z3,z4])]],
   [[(0,[z0,z1,z2,z3,z432,z4,z5]),(0,[z0,z46,z1,z29,z3,z4,z5]),(0,[z0,z197,z1,z2,z3,z28,z5]),(0,[z0,z168,z51,z1,z2,z3,z4])],[(0,[z0,z1,z226,z29,z2,z3,z4]),(0,[z217,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z433,z4,z5]),(0,[z0,z1,z434,z29,z2,z3,z4]),(1,[z0,z1,z2,z3,z4,z173]),(0,[z0,z197,z1,z2,z3,z24,z5])],[(0,[z0,z1,z2,z435,z3,z4,z5]),(0,[z0,z436,z1,z2,z3,z4,z5]),(1,[z0,z1,z437,z2,z3,z5]),(0,[z0,z1,z2,z438,z3,z4,z5]),(0,[z111,z0,z1,z2,z3,z38,z5])],[(0,[z439,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z440,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z400,z5]),(0,[z0,z1,z29,z29,z2,z3,z4]),(0,[z0,z1,z2,z23,z3,z38,z5]),(0,[z0,z1,z2,z3,z4,z5,z149])],[(0,[z0,z1,z441,z2,z3,z4,z5]),(0,[z0,z1,z146,z2,z55,z4,z5]),(0,[z0,z442,z51,z1,z2,z3,z4]),(0,[z0,z1,z2,z443,z3,z4,z5])],[(0,[z165,z217,z1,z2,z3,z4,z5]),(0,[z42,z0,z1,z2,z3,z4,z32]),(0,[z0,z1,z2,z3,z355,z43,z5]),(0,[z0,z444,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z47,z4,z5]),(0,[z0,z34,z46,z1,z2,z3,z4]),(0,[z0,z1,z186,z2,z3,z4,z5]),(0,[z0,z72,z51,z1,z2,z3,z4]),(0,[z0,z445,z1,z2,z3,z4,z5])],[(1,[z108,z1,z2,z3,z4,z180]),(0,[z0,z45,z46,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z446,z4,z5]),(0,[z0,z46,z1,z2,z3,z38,z4]),(0,[z0,z447,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z448]),(0,[z0,z1,z2,z3,z449,z4,z5]),(0,[z62,z0,z1,z2,z3,z4,z73]),(0,[z0,z46,z1,z2,z3,z133,z4]),(0,[z450,z0,z1,z2,z3,z4,z5]),(0,[z0,z451,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z110,z5]),(1,[z26,z0,z1,z2,z27,z4])]],
   [[(0,[z0,z419,z1,z2,z3,z4,z5])],[(0,[z230,z1,z30,z2,z3,z4,z5]),(0,[z165,z0,z1,z2,z3,z4,z48]),(0,[z0,z1,z2,z3,z4,z73,z32]),(0,[z0,z1,z41,z2,z3,z4,z32]),(0,[z0,z46,z51,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z452,z4,z5]),(0,[z0,z1,z2,z3,z125,z4,z32])],[(0,[z165,z0,z1,z2,z3,z4,z298]),(0,[z0,z1,z2,z453,z3,z4,z5]),(0,[z1,z2,z44,z3,z43,z4,z5]),(0,[z0,z454,z1,z2,z3,z4,z5]),(0,[z62,z0,z46,z1,z2,z3,z4]),(0,[z455,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z456,z4,z5]),(0,[z0,z1,z29,z2,z3,z101,z4]),(0,[z0,z457,z46,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z5,z458]),(0,[z0,z1,z122,z29,z2,z3,z4])],[(0,[z0,z1,z459,z2,z3,z4,z5]),(0,[z0,z1,z2,z460,z3,z4,z5]),(0,[z0,z1,z2,z3,z43,z4,z5]),(1,[z0,z1,z2,z3,z461,z5]),(0,[z0,z1,z2,z3,z462,z4,z5]),(0,[z0,z51,z1,z2,z3,z5,z32])],[(0,[z0,z46,z1,z30,z2,z3,z4]),(0,[z0,z463,z1,z2,z3,z4,z5]),(0,[z0,z1,z263,z2,z3,z4,z5]),(0,[z0,z1,z155,z181,z3,z4,z5]),(0,[z0,z464,z1,z29,z2,z3,z4])],[(0,[z40,z0,z226,z2,z3,z4,z5]),(0,[z1,z2,z3,z113,z4,z199,z5]),(0,[z0,z1,z2,z3,z465,z4,z5])],[(0,[z0,z1,z2,z3,z4,z466,z5]),(0,[z0,z1,z467,z2,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z5,z468]),(0,[z0,z1,z2,z181,z3,z191,z5]),(0,[z0,z1,z29,z2,z469,z3,z4]),(0,[z0,z1,z2,z470,z3,z4,z5])],[(0,[z85,z0,z1,z122,z2,z3,z5]),(0,[z108,z0,z1,z2,z3,z4,z73]),(0,[z0,z270,z1,z2,z3,z4,z5]),(0,[z471,z0,z1,z2,z3,z4,z5]),(0,[z0,z51,z1,z2,z3,z4,z32])],[(0,[z112,z0,z1,z29,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z5,z5]),(0,[z0,z472,z1,z2,z3,z133,z5]),(0,[z0,z1,z473,z2,z3,z4,z5]),(0,[z474,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z475,z5])],[(0,[z81,z0,z1,z29,z2,z3,z4]),(0,[z476,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z477,z5]),(0,[z0,z1,z122,z2,z3,z38,z5]),(0,[z0,z1,z2,z3,z4,z5,z17]),(0,[z0,z1,z2,z3,z4,z32,z478])],[(0,[z0,z1,z2,z44,z3,z4,z5]),(0,[z108,z0,z46,z1,z2,z3,z4]),(0,[z62,z0,z1,z2,z142,z3,z4]),(0,[z0,z14,z1,z122,z2,z3,z5])],[(1,[z0,z479,z1,z2,z4,z5]),(0,[z112,z1,z2,z3,z113,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z480]),(0,[z0,z1,z155,z2,z4,z24,z5]),(0,[z0,z1,z122,z3,z120,z4,z5]),(0,[z0,z1,z2,z3,z27,z4,z5])],[(0,[z481,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z205,z101,z4]),(0,[z0,z1,z482,z29,z2,z3,z4]),(0,[z0,z1,z2,z142,z3,z4,z32])],[(0,[z0,z1,z2,z3,z4,z4,z5]),(0,[z0,z1,z29,z2,z3,z4,z24]),(0,[z0,z1,z2,z483,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z5,z484]),(1,[z381,z1,z2,z3,z4,z5]),(0,[z485,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z181,z3,z4,z32]),(0,[z111,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z262,z3,z43,z4,z5]),(0,[z131,z0,z1,z2,z3,z4,z32]),(0,[z0,z51,z1,z41,z2,z3,z4]),(0,[z0,z114,z1,z145,z2,z4,z5]),(0,[z0,z1,z2,z23,z3,z4,z5]),(0,[z0,z1,z2,z3,z316,z4,z5])],[(0,[z0,z1,z2,z3,z4,z486,z5]),(1,[z42,z1,z2,z43,z4,z5]),(0,[z0,z1,z2,z3,z4,z487,z5]),(1,[z0,z14,z2,z3,z5,z185]),(0,[z0,z1,z2,z3,z4,z185,z32]),(0,[z0,z1,z488,z2,z3,z4,z5]),(0,[z0,z1,z29,z2,z3,z55,z4]),(0,[z0,z1,z29,z2,z3,z110,z4]),(1,[z0,z1,z431,z3,z4,z5]),(0,[z0,z106,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z489,z4,z5]),(0,[z0,z428,z1,z2,z3,z4,z5]),(0,[z217,z0,z1,z30,z3,z4,z5]),(0,[z0,z1,z2,z3,z490,z4,z5]),(1,[z0,z395,z1,z2,z3,z4]),(1,[z0,z1,z2,z3,z4,z212]),(0,[z0,z152,z1,z2,z3,z133,z4]),(0,[z0,z1,z2,z3,z491,z4,z5]),(0,[z0,z1,z492,z2,z3,z4,z5]),(0,[z0,z51,z1,z2,z3,z4,z24])],[(0,[z0,z479,z1,z226,z2,z4,z5]),(0,[z0,z230,z1,z29,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z5,z121]),(0,[z112,z0,z1,z2,z23,z3,z5]),(0,[z62,z108,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z260,z3,z4,z5]),(0,[z0,z1,z2,z3,z493,z4,z5]),(1,[z0,z494,z1,z2,z3,z4]),(2,[z0,z1,z2,z3,z173]),(0,[z0,z46,z1,z2,z3,z495,z4]),(0,[z0,z197,z51,z1,z2,z3,z4])],[(0,[z307,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z155,z2,z3,z4,z32]),(0,[z0,z1,z122,z2,z3,z496,z4])],[(0,[z165,z0,z51,z1,z2,z3,z4]),(0,[z497,z0,z1,z2,z3,z4,z5]),(0,[z108,z0,z1,z2,z142,z3,z4]),(0,[z498,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z226,z2,z3,z4,z5]),(0,[z0,z325,z1,z2,z3,z4,z5]),(1,[z165,z1,z30,z3,z4,z5]),(0,[z0,z12,z1,z2,z3,z4,z212]),(0,[z0,z1,z434,z2,z3,z4,z5]),(0,[z0,z499,z1,z2,z3,z4,z5]),(0,[z0,z72,z1,z145,z3,z4,z5]),(1,[z0,z1,z29,z2,z3,z4]),(0,[z500,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z501,z2,z3,z4,z5])]],
   [[(0,[z217,z0,z1,z181,z3,z4,z5]),(1,[z0,z218,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z502,z4,z5]),(0,[z0,z1,z503,z2,z3,z4,z5]),(0,[z0,z504,z1,z2,z3,z4,z5]),(0,[z0,z1,z3,z38,z316,z4,z5]),(1,[z0,z1,z401,z3,z4,z5]),(0,[z505,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z506,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z77]),(0,[z0,z1,z29,z2,z3,z4,z5])],[(1,[z0,z305,z1,z2,z3,z5]),(0,[z0,z507,z1,z2,z3,z4,z5]),(0,[z112,z0,z46,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z508,z4,z5]),(0,[z0,z46,z1,z2,z3,z322,z4]),(0,[z0,z509,z1,z2,z3,z4,z5])],[(0,[z81,z0,z46,z1,z2,z3,z4]),(0,[z0,z1,z510,z2,z3,z4,z5]),(0,[z0,z511,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z27,z4,z5,z143])],[(1,[z0,z1,z341,z2,z3,z4]),(0,[z0,z1,z512,z2,z3,z4,z5]),(0,[z0,z513,z1,z2,z3,z4,z5]),(0,[z0,z514,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z515,z4,z5]),(0,[z0,z1,z2,z3,z516,z4,z5]),(0,[z0,z1,z155,z2,z181,z4,z5]),(0,[z517,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z518,z2,z3,z4,z5]),(0,[z0,z51,z1,z2,z443,z3,z4])],[(0,[z40,z0,z2,z162,z3,z4,z5]),(0,[z519,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z520,z4,z5]),(1,[z0,z194,z2,z3,z135,z5]),(0,[z0,z1,z2,z3,z521,z4,z5]),(0,[z0,z51,z1,z2,z3,z4,z143])],[(0,[z112,z0,z197,z1,z2,z3,z5]),(0,[z0,z522,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z523,z4,z5]),(0,[z0,z524,z1,z2,z3,z4,z5])],[(0,[z0,z472,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z525,z3,z4,z5]),(0,[z0,z526,z1,z2,z3,z135,z4]),(0,[z0,z1,z2,z3,z4,z5,z527])]],
   [[(1,[z0,z1,z276,z2,z4,z5]),(0,[z0,z1,z341,z2,z93,z3,z4]),(0,[z42,z0,z1,z2,z43,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z528])],[(0,[z0,z1,z2,z3,z529,z4,z5]),(0,[z530,z0,z1,z2,z3,z4,z5]),(0,[z531,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z400,z5]),(0,[z0,z1,z122,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z244,z36])],[(1,[z0,z472,z1,z2,z3,z5]),(0,[z0,z532,z1,z2,z3,z4,z5]),(1,[z0,z214,z1,z2,z3,z4]),(0,[z321,z0,z1,z2,z3,z4,z5]),(0,[z533,z0,z1,z29,z2,z3,z4]),(0,[z0,z1,z2,z142,z3,z4,z143])],[(0,[z0,z1,z2,z3,z534,z4,z5]),(0,[z0,z1,z29,z2,z93,z3,z4]),(0,[z0,z1,z2,z3,z535,z4,z5]),(0,[z536,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z145,z155,z3,z4,z5]),(0,[z0,z1,z145,z2,z3,z4,z32]),(0,[z0,z1,z2,z3,z4,z424,z5]),(0,[z0,z464,z1,z2,z3,z4,z5]),(0,[z0,z46,z1,z2,z3,z4,z102])],[(0,[z81,z1,z2,z44,z3,z4,z5]),(0,[z0,z1,z2,z3,z537,z4,z5]),(0,[z0,z46,z1,z2,z3,z4,z180]),(0,[z0,z1,z2,z3,z538,z4,z5]),(0,[z0,z1,z2,z3,z539,z4,z5]),(1,[z0,z1,z2,z3,z377,z4])],[(0,[z0,z46,z1,z226,z2,z3,z4]),(1,[z0,z2,z83,z3,z4,z5]),(0,[z0,z1,z2,z3,z113,z4,z32]),(1,[z0,z1,z2,z3,z5,z182]),(0,[z0,z526,z1,z2,z3,z4,z5]),(0,[z540,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z205,z4,z5]),(0,[z0,z72,z1,z2,z3,z55,z5]),(0,[z0,z1,z2,z541,z3,z4,z5]),(0,[z0,z51,z1,z334,z2,z3,z4])],[(0,[z0,z1,z276,z2,z93,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z542]),(0,[z543,z0,z1,z2,z3,z4,z5]),(0,[z0,z544,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z545,z4,z5])],[(0,[z85,z0,z1,z29,z2,z3,z4]),(0,[z0,z12,z1,z41,z3,z4,z5]),(1,[z0,z46,z1,z2,z3,z4]),(0,[z0,z46,z1,z2,z541,z3,z4])]],
   [[(0,[z217,z0,z1,z2,z3,z4,z32]),(0,[z112,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z546,z4,z5]),(0,[z0,z45,z1,z155,z2,z4,z5]),(0,[z0,z547,z1,z2,z3,z4,z5]),(0,[z548,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z36,z32])],[(0,[z81,z0,z1,z2,z3,z4,z5]),(1,[z217,z1,z93,z3,z4,z5]),(0,[z0,z46,z1,z2,z3,z4,z199]),(0,[z0,z22,z1,z41,z3,z4,z5]),(0,[z0,z197,z194,z1,z2,z3,z5]),(0,[z549,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z3,z55,z4,z5,z36]),(0,[z0,z1,z2,z550,z3,z4,z5]),(0,[z0,z551,z1,z2,z3,z4,z5])],[(0,[z0,z14,z1,z29,z2,z3,z4]),(0,[z0,z34,z1,z2,z3,z47,z4])],[(0,[z0,z12,z46,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z366,z4,z5]),(0,[z0,z552,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z469,z3,z4,z5]),(0,[z0,z1,z553,z2,z3,z4,z5])],[(0,[z0,z416,z1,z2,z3,z4,z5]),(0,[z0,z1,z482,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z554]),(0,[z0,z1,z2,z555,z3,z4,z5]),(0,[z556,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z93,z3,z4,z5]),(0,[z0,z1,z2,z557,z3,z4,z5]),(0,[z42,z0,z51,z1,z2,z3,z4]),(1,[z0,z1,z2,z558,z4,z5])],[(0,[z0,z1,z2,z3,z559,z4,z5]),(1,[z62,z1,z2,z3,z4,z73]),(0,[z0,z560,z1,z2,z3,z4,z5]),(0,[z0,z46,z1,z2,z162,z3,z4]),(0,[z0,z1,z2,z3,z561,z4,z5]),(0,[z0,z194,z2,z3,z135,z4,z5]),(0,[z0,z1,z562,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z55,z32]),(1,[z0,z1,z2,z3,z24,z32])],[(1,[z85,z1,z2,z3,z199,z5]),(0,[z0,z1,z2,z3,z4,z5,z563]),(0,[z0,z564,z1,z2,z3,z4,z5]),(1,[z0,z1,z3,z18,z4,z5])]],
   [[(0,[z0,z479,z1,z2,z3,z4,z5]),(0,[z0,z565,z1,z2,z3,z4,z5]),(0,[z566,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z142,z3,z74,z5]),(1,[z0,z1,z3,z290,z4,z5])],[(0,[z85,z0,z1,z2,z23,z3,z5]),(0,[z111,z85,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z13,z3,z4,z32]),(0,[z26,z0,z46,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z567,z4,z5])],[(0,[z0,z230,z1,z2,z3,z4,z5]),(0,[z0,z57,z1,z2,z3,z4,z5]),(0,[z139,z0,z1,z2,z3,z4,z5])],[(0,[z568,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z43,z4,z32]),(0,[z62,z0,z34,z1,z2,z3,z4]),(0,[z0,z194,z1,z122,z2,z3,z5]),(0,[z0,z89,z1,z2,z3,z4,z136]),(0,[z0,z51,z1,z223,z2,z3,z4])],[(0,[z0,z569,z1,z2,z3,z4,z5]),(0,[z42,z0,z1,z145,z2,z4,z5]),(0,[z131,z0,z1,z2,z43,z4,z5]),(0,[z0,z1,z2,z3,z132,z4,z5]),(0,[z0,z1,z570,z2,z3,z4,z5]),(0,[z0,z14,z1,z2,z23,z3,z5]),(0,[z571,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z29,z2,z23,z3,z4]),(0,[z0,z1,z2,z3,z572,z4,z5])],[(0,[z0,z1,z284,z2,z93,z4,z5]),(0,[z62,z0,z1,z29,z2,z3,z4])],[(0,[z40,z0,z46,z1,z2,z3,z4]),(0,[z0,z51,z1,z2,z3,z38,z4]),(0,[z306,z0,z1,z2,z3,z4,z32])],[(0,[z85,z0,z1,z2,z3,z199,z5]),(0,[z85,z0,z46,z1,z2,z3,z4]),(0,[z0,z395,z1,z2,z13,z3,z4]),(0,[z0,z573,z1,z2,z3,z4,z5]),(0,[z0,z51,z1,z2,z3,z133,z4]),(0,[z0,z1,z2,z574,z3,z4,z5]),(0,[z575,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z332,z4,z5]),(0,[z357,z0,z51,z1,z2,z3,z4])]],
   [[(0,[z576,z0,z1,z2,z3,z4,z5]),(1,[z1,z2,z260,z3,z4,z5]),(0,[z0,z12,z1,z145,z3,z4,z5]),(0,[z0,z1,z29,z181,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z221]),(0,[z0,z1,z2,z23,z4,z24,z5]),(0,[z0,z51,z1,z2,z23,z3,z4])],[(0,[z0,z1,z577,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z578,z4,z5]),(0,[z0,z45,z114,z2,z3,z4,z5]),(0,[z0,z1,z2,z579,z3,z4,z5]),(0,[z0,z1,z2,z3,z580,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z32]),(0,[z0,z51,z51,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z5,z581]),(0,[z0,z1,z437,z2,z93,z3,z5]),(0,[z0,z46,z1,z2,z3,z43,z4]),(0,[z0,z1,z2,z3,z203,z43,z4]),(0,[z0,z22,z1,z145,z3,z4,z5]),(0,[z0,z46,z414,z1,z2,z3,z4]),(0,[z0,z46,z1,z2,z3,z120,z4]),(0,[z582,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z377,z38,z4])],[(0,[z0,z1,z2,z3,z4,z583,z5]),(0,[z85,z0,z197,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z113,z4,z285]),(0,[z0,z1,z2,z3,z4,z584,z5]),(0,[z0,z45,z2,z3,z133,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z15]),(0,[z585,z0,z1,z2,z3,z4,z5]),(0,[z0,z586,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z38,z4,z17])],[(0,[z587,z0,z1,z2,z3,z4,z5]),(0,[z0,z45,z1,z2,z162,z4,z5]),(1,[z0,z1,z2,z3,z4,z88]),(0,[z0,z2,z3,z135,z4,z5,z185]),(0,[z0,z197,z1,z2,z3,z55,z5]),(0,[z0,z1,z2,z3,z27,z4,z32])],[(0,[z0,z51,z1,z30,z2,z3,z4]),(0,[z108,z0,z34,z1,z2,z3,z4]),(0,[z0,z72,z1,z29,z2,z3,z4]),(1,[z0,z1,z2,z3,z210,z5]),(0,[z0,z588,z1,z2,z3,z4,z5]),(0,[z0,z1,z431,z2,z3,z4,z5]),(0,[z0,z37,z51,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z5,z589]),(0,[z0,z1,z2,z590,z3,z4,z5]),(0,[z0,z1,z2,z3,z591,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z592]),(0,[z105,z0,z1,z29,z2,z3,z4]),(0,[z0,z1,z2,z3,z593,z4,z5]),(0,[z0,z1,z2,z3,z4,z4,z32])],[(0,[z0,z594,z1,z2,z3,z4,z5]),(0,[z85,z0,z194,z1,z2,z3,z5]),(0,[z108,z0,z1,z29,z2,z3,z4]),(0,[z0,z1,z595,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z596,z4,z5]),(0,[z0,z1,z2,z23,z3,z4,z221]),(0,[z0,z1,z597,z2,z3,z4,z5]),(0,[z111,z0,z1,z2,z3,z4,z32]),(0,[z0,z1,z2,z598,z3,z4,z5])]],
   [[(0,[z533,z0,z1,z2,z3,z4,z5]),(1,[z112,z0,z1,z2,z3,z32]),(0,[z599,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z23,z3,z4,z32]),(0,[z0,z1,z2,z3,z600,z4,z5])],[(0,[z601,z0,z1,z2,z3,z4,z5]),(0,[z131,z0,z51,z1,z2,z3,z4]),(0,[z0,z114,z2,z162,z3,z4,z5]),(1,[z0,z1,z431,z3,z4,z32])],[(0,[z0,z1,z2,z3,z4,z602,z5]),(0,[z0,z1,z603,z2,z3,z4,z5]),(0,[z62,z0,z89,z1,z2,z3,z4]),(0,[z604,z0,z1,z2,z3,z4,z5])],[(0,[z81,z1,z30,z2,z3,z4,z5]),(0,[z0,z57,z1,z226,z2,z3,z5]),(0,[z605,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z606,z5]),(1,[z378,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z607,z4,z5]),(1,[z0,z1,z595,z3,z4,z5]),(0,[z0,z1,z595,z3,z133,z4,z5]),(0,[z111,z0,z14,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z4,z5,z608]),(0,[z0,z1,z2,z3,z609,z4,z5]),(0,[z0,z1,z2,z3,z4,z610,z5])],[(0,[z0,z1,z226,z2,z3,z4,z32]),(0,[z217,z0,z12,z1,z3,z4,z5]),(0,[z0,z52,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z611,z3,z4,z5]),(0,[z0,z1,z2,z3,z612,z4,z5]),(0,[z0,z1,z2,z3,z495,z4,z5])],[(0,[z0,z1,z2,z3,z613,z4,z5]),(0,[z165,z0,z12,z1,z3,z4,z5]),(0,[z0,z614,z1,z2,z3,z4,z5]),(0,[z222,z0,z1,z2,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z615,z4,z5]),(0,[z131,z0,z1,z145,z2,z4,z5]),(1,[z0,z1,z157,z2,z3,z5]),(0,[z0,z1,z616,z2,z3,z4,z5]),(0,[z0,z14,z1,z2,z3,z4,z5]),(0,[z0,z14,z1,z2,z3,z5,z185]),(0,[z0,z46,z14,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z617,z4,z5]),(0,[z0,z72,z1,z122,z3,z4,z5]),(0,[z0,z1,z29,z2,z3,z4,z32]),(0,[z0,z1,z2,z3,z4,z32,z102])],[(0,[z0,z46,z1,z2,z44,z3,z4]),(0,[z0,z1,z2,z3,z4,z5,z618]),(1,[z0,z1,z2,z3,z424,z5]),(0,[z0,z1,z29,z2,z3,z4,z36]),(0,[z0,z46,z72,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z619,z4,z5]),(0,[z0,z1,z2,z3,z620,z4,z5]),(0,[z0,z1,z145,z29,z3,z4,z5]),(0,[z0,z1,z181,z3,z4,z5,z36]),(1,[z0,z1,z2,z3,z4,z368]),(0,[z0,z1,z2,z3,z621,z4,z5])],[(0,[z42,z0,z45,z1,z2,z4,z5]),(0,[z0,z1,z2,z622,z3,z4,z5]),(1,[z0,z342,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z5,z164]),(1,[z321,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z623,z4,z5])],[(0,[z108,z0,z89,z1,z2,z3,z4]),(0,[z0,z2,z162,z3,z133,z4,z5]),(0,[z0,z1,z2,z3,z74,z4,z5]),(0,[z0,z1,z2,z3,z4,z32,z340]),(0,[z0,z51,z1,z2,z3,z4,z4])],[(0,[z0,z1,z2,z259,z3,z4,z5]),(1,[z0,z1,z122,z3,z5,z36]),(0,[z0,z51,z1,z2,z3,z4,z36]),(0,[z0,z1,z2,z3,z4,z5,z143]),(0,[z0,z624,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z31,z4,z5])],[(0,[z0,z46,z1,z2,z3,z4,z73]),(0,[z0,z34,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z32,z136]),(0,[z0,z1,z248,z29,z2,z3,z4]),(0,[z0,z1,z2,z625,z3,z4,z5]),(0,[z0,z1,z2,z3,z626,z4,z5]),(0,[z105,z0,z46,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z5,z478]),(0,[z627,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z285]),(0,[z0,z1,z2,z3,z628,z4,z5]),(1,[z0,z1,z286,z2,z3,z4]),(0,[z0,z1,z629,z2,z3,z4,z5]),(0,[z0,z45,z1,z2,z3,z4,z5]),(1,[z1,z2,z3,z366,z4,z5]),(0,[z0,z1,z2,z3,z630,z4,z5]),(1,[z0,z114,z2,z162,z4,z5]),(0,[z0,z14,z1,z2,z3,z4,z88]),(1,[z0,z1,z2,z3,z20,z4]),(0,[z0,z1,z492,z2,z3,z55,z4]),(1,[z0,z1,z29,z3,z4,z102]),(0,[z200,z0,z46,z1,z2,z3,z4]),(0,[z0,z51,z1,z2,z69,z3,z4])]],
   [[(1,[z141,z0,z1,z2,z3,z5]),(0,[z0,z631,z1,z2,z3,z4,z5]),(0,[z0,z1,z286,z2,z13,z3,z4]),(0,[z0,z1,z122,z2,z3,z4,z32])],[(0,[z42,z131,z1,z2,z3,z4,z5]),(0,[z0,z194,z1,z29,z2,z3,z4]),(0,[z0,z1,z2,z3,z632,z4,z5]),(1,[z0,z1,z492,z2,z3,z4]),(0,[z0,z46,z46,z1,z2,z3,z4]),(0,[z321,z0,z1,z2,z3,z4,z32])],[(0,[z0,z128,z1,z226,z3,z4,z5]),(0,[z0,z1,z2,z3,z633,z4,z5]),(1,[z0,z1,z263,z2,z4,z5]),(0,[z634,z0,z1,z29,z2,z3,z4])],[(0,[z62,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z635,z3,z4,z5]),(0,[z0,z1,z2,z636,z3,z4,z5]),(0,[z0,z457,z1,z2,z3,z4,z5]),(0,[z0,z637,z1,z2,z3,z4,z5]),(0,[z0,z1,z369,z2,z3,z4,z5])],[(0,[z0,z0,z1,z2,z3,z4,z5]),(0,[z0,z229,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z48]),(0,[z0,z1,z2,z3,z4,z638,z5]),(0,[z0,z197,z1,z29,z2,z3,z4]),(0,[z0,z1,z2,z3,z639,z4,z5])],[(0,[z0,z1,z2,z3,z461,z133,z5]),(1,[z0,z1,z2,z3,z132,z4]),(0,[z0,z46,z114,z1,z2,z3,z4]),(0,[z0,z72,z194,z1,z2,z3,z5]),(0,[z0,z1,z29,z2,z625,z3,z4])],[(0,[z0,z1,z640,z2,z3,z4,z5]),(0,[z0,z641,z1,z2,z3,z4,z5]),(0,[z0,z494,z1,z2,z3,z101,z4]),(1,[z0,z1,z2,z3,z4,z303])],[(0,[z642,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z135,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z643]),(0,[z0,z46,z1,z2,z3,z28,z4])]],
   [[(0,[z81,z0,z1,z2,z3,z4,z32]),(0,[z217,z0,z51,z1,z2,z3,z4]),(0,[z0,z1,z644,z2,z3,z4,z5]),(0,[z0,z645,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z646,z3,z4,z5]),(0,[z0,z46,z1,z2,z3,z27,z4]),(0,[z0,z1,z647,z2,z3,z4,z5]),(0,[z648,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z362,z2,z13,z4,z5]),(0,[z0,z46,z1,z2,z3,z135,z4]),(0,[z0,z233,z46,z1,z2,z3,z4]),(0,[z649,z0,z1,z2,z3,z4,z5]),(0,[z26,z0,z1,z2,z142,z4,z5])],[(0,[z0,z1,z2,z3,z4,z650,z5]),(0,[z0,z1,z2,z3,z4,z5,z651]),(0,[z0,z1,z2,z3,z652,z4,z5]),(0,[z0,z442,z1,z2,z3,z4,z5]),(2,[z0,z1,z431,z3,z4])],[(0,[z0,z1,z2,z3,z653,z4,z5]),(0,[z0,z654,z1,z2,z3,z4,z5]),(0,[z0,z194,z1,z2,z23,z3,z5]),(0,[z0,z51,z1,z2,z3,z4,z102]),(0,[z0,z46,z1,z2,z142,z3,z4]),(1,[z0,z1,z431,z2,z3,z4]),(0,[z0,z1,z655,z2,z3,z4,z5])],[(0,[z105,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z656]),(0,[z0,z71,z1,z2,z3,z4,z5]),(0,[z0,z51,z1,z2,z3,z4,z180]),(1,[z0,z526,z1,z2,z3,z4]),(0,[z0,z72,z1,z3,z55,z4,z5]),(0,[z0,z1,z29,z2,z3,z4,z143])],[(0,[z0,z51,z1,z226,z2,z3,z4]),(0,[z108,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z29,z2,z3,z4,z136]),(0,[z0,z46,z1,z155,z2,z3,z4]),(1,[z0,z72,z1,z3,z55,z5])],[(0,[z0,z1,z2,z3,z4,z180,z32]),(0,[z0,z12,z1,z29,z2,z3,z4]),(1,[z0,z194,z1,z2,z3,z32]),(0,[z0,z1,z2,z3,z657,z4,z5]),(0,[z0,z658,z1,z2,z3,z4,z5]),(0,[z0,z1,z401,z2,z3,z4,z5]),(0,[z407,z0,z1,z2,z3,z4,z32]),(1,[z0,z1,z3,z18,z4,z32])],[(0,[z0,z1,z437,z2,z3,z4,z5]),(0,[z131,z0,z45,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z659,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z660,z4,z5]),(0,[z0,z1,z2,z3,z4,z661,z5]),(0,[z0,z22,z1,z29,z2,z3,z4]),(0,[z0,z1,z662,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z663]),(0,[z0,z230,z1,z2,z3,z4,z32]),(0,[z0,z51,z1,z2,z3,z4,z199]),(0,[z0,z1,z2,z3,z4,z664,z5]),(0,[z0,z296,z1,z2,z3,z4,z5]),(0,[z0,z51,z1,z2,z3,z4,z136])],[(0,[z665,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z4,z422]),(0,[z0,z1,z2,z3,z666,z4,z5]),(0,[z26,z0,z34,z1,z2,z3,z4]),(0,[z0,z1,z29,z2,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z143,z32]),(0,[z0,z1,z3,z18,z4,z5,z32])],[(0,[z81,z0,z41,z2,z3,z4,z5]),(0,[z0,z667,z1,z2,z3,z4,z5])],[(0,[z0,z668,z1,z2,z3,z4,z5]),(0,[z217,z0,z1,z93,z3,z4,z5]),(0,[z165,z0,z22,z1,z3,z4,z5]),(0,[z0,z45,z1,z2,z133,z4,z5]),(0,[z0,z46,z1,z2,z3,z4,z185]),(0,[z0,z1,z65,z29,z2,z3,z4]),(0,[z26,z0,z1,z29,z2,z3,z4]),(0,[z0,z197,z46,z1,z2,z3,z4])],[(0,[z40,z230,z1,z2,z3,z4,z5]),(0,[z165,z0,z1,z93,z3,z4,z5]),(0,[z0,z1,z362,z2,z3,z4,z5]),(0,[z0,z89,z1,z2,z142,z3,z4]),(0,[z0,z1,z2,z3,z101,z4,z5]),(0,[z0,z669,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z670,z4,z5])],[(0,[z81,z0,z230,z2,z3,z4,z5]),(0,[z0,z1,z671,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z672,z4,z5]),(0,[z0,z46,z1,z2,z3,z113,z4]),(0,[z0,z51,z1,z2,z162,z3,z4]),(1,[z0,z1,z2,z3,z4,z15])],[(0,[z0,z1,z2,z3,z673,z4,z5]),(0,[z0,z1,z2,z3,z558,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z350])]],
   [[(0,[z0,z1,z2,z674,z3,z4,z5]),(0,[z675,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z676])],[(0,[z40,z0,z1,z29,z2,z3,z4]),(1,[z0,z1,z29,z2,z3,z173]),(0,[z0,z1,z677,z2,z3,z4,z5]),(0,[z582,z0,z1,z2,z3,z4,z32])],[(0,[z0,z1,z2,z3,z678,z4,z5]),(0,[z0,z1,z2,z3,z461,z4,z5]),(0,[z0,z419,z1,z2,z3,z47,z5]),(0,[z0,z1,z2,z55,z558,z4,z5])],[(1,[z81,z226,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z355,z5]),(0,[z0,z1,z2,z679,z3,z4,z5]),(0,[z0,z1,z2,z680,z3,z4,z5]),(1,[z0,z34,z2,z3,z47,z4]),(0,[z0,z1,z2,z3,z4,z681,z5])],[(0,[z0,z682,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z73,z5,z180]),(0,[z0,z1,z145,z3,z4,z5,z36]),(1,[z0,z1,z2,z3,z496,z4]),(0,[z0,z683,z1,z2,z3,z4,z5]),(0,[z0,z1,z29,z2,z3,z626,z4]),(0,[z0,z684,z1,z2,z3,z4,z5]),(0,[z0,z1,z431,z2,z3,z4,z32]),(0,[z0,z51,z1,z2,z3,z309,z4])],[(1,[z0,z428,z1,z2,z4,z5]),(0,[z0,z1,z685,z2,z3,z4,z5]),(0,[z0,z686,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z687,z3,z4,z5]),(0,[z0,z51,z1,z2,z13,z3,z4]),(1,[z0,z1,z2,z3,z4,z584]),(0,[z381,z0,z1,z2,z3,z4,z5]),(0,[z0,z494,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z688,z4,z5])],[(0,[z0,z228,z1,z2,z3,z4,z5]),(0,[z689,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z30,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z690,z5]),(0,[z0,z1,z358,z2,z3,z4,z5]),(0,[z0,z1,z2,z598,z3,z4,z32])],[(0,[z81,z217,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z3,z4,z5]),(0,[z0,z1,z2,z691,z3,z4,z5]),(0,[z0,z1,z2,z3,z692,z4,z5]),(0,[z0,z194,z1,z2,z3,z4,z5]),(0,[z0,z194,z1,z2,z3,z5,z185]),(0,[z693,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z47,z4,z32]),(0,[z111,z0,z51,z1,z2,z3,z4])]],
   [[(0,[z694,z0,z1,z2,z3,z4,z5]),(0,[z634,z0,z1,z2,z3,z4,z5])],[(0,[z0,z695,z1,z2,z3,z4,z5]),(0,[z0,z242,z1,z2,z3,z73,z5]),(0,[z0,z12,z1,z2,z3,z4,z584]),(0,[z0,z1,z2,z162,z3,z4,z5]),(0,[z26,z0,z89,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z696,z4,z5])],[(0,[z217,z0,z1,z145,z3,z4,z5]),(0,[z0,z51,z1,z2,z3,z43,z4]),(0,[z85,z0,z1,z2,z3,z4,z422]),(0,[z0,z1,z2,z3,z697,z4,z5]),(0,[z0,z45,z1,z145,z2,z4,z5])],[(1,[z0,z416,z1,z2,z3,z4]),(0,[z165,z0,z1,z145,z3,z4,z5]),(0,[z112,z85,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z698,z3,z4,z5]),(0,[z0,z12,z41,z2,z3,z4,z5])],[(0,[z378,z0,z1,z2,z3,z4,z5]),(0,[z0,z34,z89,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z699,z4,z5])],[(0,[z0,z1,z2,z3,z700,z4,z5]),(0,[z701,z0,z1,z2,z3,z4,z5]),(0,[z702,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z181,z3,z101,z4,z5]),(0,[z0,z214,z1,z2,z3,z4,z5]),(0,[z0,z1,z29,z2,z3,z38,z4])],[(0,[z0,z1,z157,z2,z3,z4,z5]),(0,[z0,z1,z29,z2,z3,z133,z4]),(1,[z0,z1,z2,z3,z4,z164]),(0,[z0,z1,z2,z3,z4,z5,z703]),(0,[z111,z0,z1,z145,z2,z4,z5]),(0,[z0,z151,z1,z29,z2,z3,z4]),(1,[z0,z46,z1,z3,z120,z4])],[(0,[z0,z1,z704,z2,z3,z4,z5]),(0,[z0,z14,z1,z2,z3,z4,z32]),(0,[z0,z1,z2,z3,z705,z4,z5]),(0,[z0,z46,z1,z2,z181,z3,z4]),(0,[z0,z1,z2,z3,z496,z4,z5]),(0,[z0,z1,z122,z29,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z303,z5]),(0,[z0,z1,z2,z706,z3,z4,z5]),(0,[z505,z0,z51,z1,z2,z3,z4])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z2,z3,z707,z4,z5]),(0,[z0,z49,z1,z2,z3,z32]),(0,[z0,z1,z145,z2,z24,z32]),(0,[z0,z1,z29,z2,z3,z708])],[(0,[z0,z479,z57,z1,z2,z5]),(0,[z0,z57,z325,z1,z2,z3]),(0,[z0,z709,z1,z2,z3,z4]),(0,[z0,z1,z263,z2,z4,z5]),(0,[z0,z442,z1,z2,z3,z210])],[(0,[z0,z1,z710,z2,z3,z4]),(0,[z0,z1,z29,z438,z3,z4]),(0,[z0,z552,z1,z2,z3,z32])],[(0,[z0,z51,z1,z2,z3,z466])],[(0,[z81,z46,z226,z2,z3,z4]),(0,[z0,z711,z1,z2,z3,z4])],[(0,[z0,z1,z2,z712,z4,z5]),(0,[z165,z1,z29,z30,z3,z4]),(0,[z42,z1,z288,z2,z4,z5]),(0,[z108,z1,z2,z3,z383,z4]),(0,[z0,z242,z51,z1,z2,z3]),(0,[z0,z72,z1,z3,z238,z5]),(0,[z0,z1,z2,z3,z4,z303]),(0,[z0,z46,z1,z2,z3,z713])],[(0,[z0,z1,z29,z361,z3,z4]),(0,[z81,z479,z2,z3,z4,z5]),(0,[z0,z1,z29,z2,z3,z182]),(0,[z0,z51,z1,z2,z3,z400]),(0,[z0,z1,z29,z2,z23,z24]),(0,[z0,z1,z2,z142,z210,z143]),(0,[z321,z0,z1,z3,z18,z4])],[(0,[z0,z1,z2,z3,z714,z5]),(0,[z85,z1,z2,z3,z199,z201]),(0,[z1,z2,z3,z715,z4,z5]),(0,[z0,z1,z2,z3,z424,z77])],[(0,[z0,z716,z1,z2,z3,z4]),(0,[z381,z1,z2,z3,z461,z5])],[(0,[z1,z263,z2,z260,z4,z5]),(0,[z0,z1,z431,z3,z173,z32])],[(0,[z0,z1,z717,z2,z3,z4]),(0,[z0,z1,z718,z3,z4,z5]),(0,[z0,z1,z431,z2,z3,z4])],[(0,[z0,z296,z1,z2,z3,z32]),(0,[z0,z1,z2,z3,z191,z5]),(0,[z0,z1,z2,z181,z3,z173]),(0,[z0,z1,z2,z558,z4,z32])],[(1,[z0,z1,z2,z3,z719]),(0,[z0,z1,z209,z29,z3,z4])],[(0,[z0,z720,z1,z2,z3,z298]),(0,[z0,z1,z3,z721,z4,z5]),(0,[z0,z1,z145,z3,z205,z4])],[(0,[z0,z51,z1,z276,z2,z4]),(0,[z0,z1,z2,z3,z468,z32]),(0,[z0,z1,z2,z142,z626,z4])],[(0,[z0,z1,z2,z3,z4,z722]),(0,[z0,z1,z2,z723,z4,z5]),(0,[z0,z2,z83,z3,z203,z4]),(0,[z0,z12,z1,z2,z3,z724]),(0,[z0,z12,z1,z2,z3,z173]),(0,[z0,z1,z2,z3,z477,z32])]],
   [[(0,[z0,z1,z2,z725,z4,z5])],[(0,[z0,z52,z29,z2,z3,z4]),(0,[z165,z1,z30,z3,z4,z298]),(0,[z0,z1,z2,z3,z10,z32]),(0,[z0,z1,z2,z3,z201,z32]),(0,[z0,z1,z362,z29,z2,z4]),(0,[z0,z296,z1,z2,z3,z400]),(0,[z0,z1,z2,z3,z120,z173])],[(0,[z112,z134,z1,z2,z3,z5]),(0,[z0,z12,z1,z431,z3,z4]),(0,[z381,z2,z162,z3,z4,z5]),(0,[z0,z46,z1,z2,z3,z461]),(0,[z0,z1,z2,z3,z4,z221])],[(0,[z0,z1,z2,z3,z4,z32]),(0,[z0,z1,z2,z726,z4,z5]),(0,[z0,z1,z2,z3,z4,z727]),(0,[z0,z2,z3,z728,z5,z185]),(0,[z0,z51,z1,z122,z3,z36]),(0,[z0,z1,z2,z3,z495,z32]),(0,[z0,z1,z3,z120,z729,z4])],[(0,[z81,z730,z2,z3,z4,z5]),(0,[z0,z1,z2,z731,z3,z4]),(0,[z0,z1,z2,z3,z4,z732]),(1,[z0,z1,z2,z733,z5]),(0,[z0,z51,z1,z3,z316,z4])],[(0,[z0,z71,z2,z3,z4,z5]),(0,[z0,z325,z428,z1,z2,z4]),(0,[z0,z734,z1,z2,z4,z5]),(0,[z1,z2,z3,z735,z4,z5]),(0,[z0,z1,z2,z23,z24,z221])],[(0,[z0,z1,z736,z2,z4,z5]),(0,[z108,z1,z2,z3,z4,z737]),(0,[z0,z46,z1,z2,z3,z182]),(0,[z0,z1,z738,z3,z4,z5]),(0,[z0,z34,z1,z2,z3,z173]),(0,[z0,z1,z29,z3,z191,z4]),(0,[z0,z1,z3,z739,z4,z5]),(0,[z0,z46,z1,z2,z23,z24]),(0,[z0,z1,z2,z23,z24,z32]),(0,[z0,z684,z1,z2,z3,z32]),(0,[z0,z1,z431,z3,z18,z4])],[(0,[z0,z1,z740,z3,z4,z5]),(0,[z0,z741,z2,z3,z4,z5]),(0,[z0,z46,z1,z146,z2,z4]),(0,[z742,z0,z1,z431,z3,z4])],[(0,[z0,z1,z743,z3,z4,z5]),(0,[z0,z1,z744,z2,z4,z5]),(0,[z0,z1,z29,z2,z3,z173])],[(0,[z367,z0,z1,z2,z3,z32]),(0,[z0,z46,z1,z155,z181,z4])],[(0,[z0,z1,z745,z2,z4,z5]),(0,[z0,z1,z2,z746,z4,z5]),(0,[z0,z1,z2,z3,z4,z747]),(0,[z0,z1,z2,z3,z391,z32])],[(0,[z0,z1,z2,z3,z4,z748]),(0,[z0,z1,z2,z3,z5,z719]),(0,[z0,z1,z29,z431,z3,z4]),(0,[z0,z1,z29,z2,z3,z749])],[(0,[z0,z428,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z750,z4]),(0,[z0,z1,z29,z597,z3,z4])],[(0,[z0,z45,z2,z461,z133,z5]),(0,[z0,z1,z2,z3,z90,z32]),(0,[z0,z1,z145,z4,z5,z563]),(0,[z0,z1,z29,z181,z3,z191]),(0,[z0,z1,z2,z751,z3,z173])],[(0,[z0,z752,z1,z2,z3,z5]),(0,[z753,z1,z2,z3,z4,z5]),(0,[z0,z754,z1,z2,z3,z424]),(0,[z0,z1,z2,z27,z755,z4])],[(0,[z0,z756,z1,z2,z4,z5]),(0,[z0,z757,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z546,z32]),(0,[z0,z194,z1,z431,z3,z32]),(0,[z1,z758,z2,z3,z4,z5]),(0,[z187,z0,z1,z2,z322,z4])]],
   [[(0,[z0,z1,z2,z759,z4,z5]),(0,[z0,z1,z2,z3,z4,z760]),(0,[z0,z1,z2,z3,z432,z32]),(0,[z0,z1,z2,z38,z733,z5])],[(0,[z0,z51,z428,z1,z2,z4]),(0,[z378,z1,z2,z3,z4,z32]),(0,[z0,z761,z1,z2,z3,z4]),(0,[z0,z762,z1,z2,z3,z4]),(0,[z0,z45,z152,z2,z133,z4]),(0,[z0,z1,z2,z3,z763,z4])],[(0,[z1,z29,z2,z3,z366,z4]),(0,[z0,z1,z3,z120,z4,z77])],[(0,[z0,z229,z428,z1,z2,z5]),(0,[z0,z1,z764,z2,z4,z5]),(0,[z0,z72,z1,z431,z3,z4])],[(0,[z0,z765,z2,z3,z4,z5]),(0,[z0,z1,z161,z3,z132,z4]),(0,[z0,z1,z145,z706,z4,z5]),(0,[z0,z1,z122,z3,z36,z368]),(0,[z0,z1,z29,z2,z3,z766])],[(1,[z0,z14,z1,z431,z3]),(0,[z0,z1,z2,z469,z3,z173])],[(0,[z0,z1,z2,z767,z4,z5]),(0,[z0,z1,z2,z3,z4,z768]),(0,[z381,z472,z1,z2,z3,z5]),(0,[z0,z1,z3,z769,z4,z5]),(0,[z0,z72,z1,z3,z55,z350])],[(0,[z479,z230,z1,z2,z4,z5]),(0,[z0,z1,z770,z2,z3,z4]),(0,[z0,z51,z1,z771,z3,z4])],[(0,[z0,z1,z2,z3,z4,z772]),(0,[z0,z1,z2,z3,z773,z5]),(0,[z0,z1,z774,z3,z4,z5]),(0,[z0,z1,z562,z2,z24,z5]),(0,[z321,z0,z1,z2,z3,z495]),(0,[z0,z1,z775,z2,z3,z4])],[(0,[z0,z57,z128,z1,z3,z5]),(0,[z0,z1,z2,z3,z776,z4]),(0,[z0,z1,z777,z3,z4,z5]),(0,[z778,z1,z2,z3,z4,z5]),(0,[z0,z1,z779,z3,z4,z5])],[(0,[z0,z228,z325,z1,z3,z4]),(0,[z0,z1,z780,z2,z3,z4]),(0,[z0,z1,z2,z3,z781,z4]),(0,[z0,z1,z122,z29,z3,z24]),(0,[z0,z1,z146,z29,z3,z4]),(0,[z0,z1,z29,z2,z3,z782])],[(0,[z0,z1,z2,z3,z4,z783]),(0,[z0,z51,z1,z157,z2,z3]),(0,[z381,z46,z1,z2,z3,z4]),(0,[z0,z784,z1,z2,z3,z4]),(0,[z0,z46,z1,z431,z3,z4])],[(0,[z0,z128,z1,z3,z4,z32]),(0,[z0,z1,z2,z785,z4,z5]),(0,[z0,z1,z2,z3,z4,z786]),(0,[z0,z197,z1,z2,z3,z244]),(0,[z0,z1,z29,z3,z4,z787])],[(0,[z788,z0,z1,z2,z3,z4]),(0,[z0,z14,z1,z2,z3,z368]),(0,[z0,z1,z2,z3,z789,z5])],[(0,[z0,z1,z2,z3,z790,z5]),(0,[z0,z1,z2,z3,z4,z48]),(0,[z321,z85,z0,z1,z2,z3]),(0,[z0,z791,z1,z2,z3,z4])],[(0,[z0,z52,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z502,z32]),(0,[z0,z1,z792,z2,z3,z4]),(0,[z793,z0,z1,z2,z3,z4]),(0,[z0,z1,z181,z725,z4,z5]),(0,[z0,z1,z2,z3,z739,z5]),(0,[z794,z0,z1,z2,z3,z173]),(0,[z0,z1,z2,z3,z24,z173]),(0,[z505,z0,z1,z2,z3,z32])]],
   [[(0,[z81,z479,z1,z2,z4,z5]),(0,[z217,z1,z284,z93,z4,z5]),(0,[z0,z1,z263,z2,z4,z32]),(0,[z0,z1,z677,z2,z24,z5])],[(0,[z217,z339,z1,z3,z4,z5]),(0,[z307,z188,z1,z2,z3,z4]),(0,[z0,z1,z95,z4,z24,z5])],[(0,[z795,z0,z1,z2,z3,z4]),(0,[z0,z2,z3,z796,z4,z5])],[(0,[z0,z1,z797,z2,z3,z4]),(0,[z85,z0,z1,z2,z3,z221]),(0,[z0,z1,z3,z316,z4,z5]),(0,[z0,z1,z29,z3,z55,z32])],[(0,[z81,z128,z2,z3,z4,z5]),(0,[z85,z0,z1,z2,z3,z32]),(0,[z0,z798,z1,z2,z3,z4]),(0,[z0,z1,z3,z316,z4,z17])],[(0,[z0,z799,z1,z2,z3,z5]),(0,[z0,z800,z1,z2,z3,z4]),(0,[z0,z1,z145,z3,z4,z244]),(0,[z0,z1,z2,z3,z74,z5])],[(0,[z0,z1,z3,z4,z5,z801])],[(0,[z0,z325,z1,z2,z3,z4]),(0,[z0,z1,z437,z341,z2,z3]),(0,[z0,z1,z2,z3,z802,z4]),(0,[z803,z1,z2,z3,z4,z5]),(0,[z0,z1,z3,z55,z4,z244])],[(0,[z0,z46,z109,z1,z2,z3]),(0,[z0,z1,z2,z804,z3,z32])],[(0,[z805,z0,z1,z2,z3,z5]),(0,[z0,z1,z122,z29,z3,z38])],[(0,[z0,z1,z2,z806,z4,z5]),(0,[z0,z1,z262,z29,z3,z4])],[(0,[z0,z1,z2,z3,z4,z807]),(0,[z0,z1,z2,z3,z4,z808]),(0,[z0,z1,z145,z2,z3,z173])],[(0,[z0,z1,z809,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z810]),(0,[z112,z1,z2,z3,z113,z5]),(0,[z0,z1,z2,z3,z4,z811]),(0,[z111,z0,z1,z95,z38,z5]),(0,[z0,z1,z3,z721,z4,z32]),(0,[z812,z0,z1,z431,z3,z4])],[(0,[z0,z22,z29,z13,z3,z4]),(0,[z0,z51,z1,z2,z3,z703]),(0,[z0,z1,z2,z3,z4,z813]),(0,[z0,z1,z725,z101,z4,z5])],[(1,[z1,z2,z3,z773,z5]),(0,[z0,z119,z1,z2,z3,z32]),(0,[z0,z1,z145,z431,z3,z4]),(0,[z0,z1,z2,z3,z4,z814]),(0,[z634,z0,z1,z2,z3,z173])],[(0,[z0,z1,z2,z3,z815,z4]),(0,[z1,z2,z3,z4,z5,z816]),(0,[z0,z1,z145,z205,z101,z4]),(0,[z0,z1,z155,z725,z4,z5])]],
   [[(0,[z0,z1,z2,z93,z3,z173]),(0,[z85,z0,z1,z3,z18,z32])],[(0,[z0,z1,z155,z192,z4,z5]),(0,[z0,z1,z2,z3,z4,z350])],[(0,[z0,z1,z2,z3,z4,z817]),(0,[z0,z1,z2,z3,z4,z818]),(0,[z0,z1,z2,z3,z4,z819]),(0,[z427,z0,z1,z145,z4,z5]),(0,[z0,z45,z1,z145,z29,z4]),(0,[z0,z1,z431,z3,z4,z173])],[(0,[z0,z51,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z820]),(0,[z0,z152,z1,z2,z3,z4]),(0,[z0,z51,z1,z2,z3,z32]),(0,[z0,z97,z1,z431,z3,z4])],[(0,[z0,z479,z1,z29,z2,z4]),(0,[z0,z821,z229,z1,z2,z3]),(0,[z0,z71,z2,z3,z4,z32]),(0,[z822,z0,z1,z2,z3,z5]),(1,[z0,z1,z3,z55,z173]),(0,[z0,z1,z2,z3,z331,z32])],[(0,[z0,z229,z1,z2,z3,z5]),(0,[z112,z51,z1,z2,z3,z113]),(0,[z46,z1,z2,z260,z3,z4]),(0,[z0,z1,z29,z2,z3,z461]),(0,[z0,z1,z2,z3,z461,z132]),(0,[z321,z0,z14,z1,z2,z3]),(0,[z0,z1,z2,z3,z823,z4]),(0,[z0,z197,z1,z29,z3,z55]),(0,[z0,z46,z1,z2,z3,z210])],[(0,[z824,z0,z1,z2,z3,z4]),(0,[z0,z1,z29,z348,z3,z4]),(0,[z0,z1,z362,z2,z4,z5]),(0,[z0,z89,z2,z625,z3,z4]),(0,[z825,z0,z1,z2,z3,z4]),(0,[z0,z1,z431,z3,z4,z340]),(0,[z0,z1,z3,z826,z4,z32])],[(0,[z0,z1,z2,z3,z4,z827]),(0,[z0,z828,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z244,z173]),(1,[z0,z1,z431,z3,z55]),(0,[z0,z1,z743,z3,z4,z32])],[(0,[z0,z229,z1,z29,z2,z3]),(0,[z0,z1,z2,z3,z4,z829]),(0,[z0,z1,z431,z3,z4,z199]),(0,[z0,z1,z2,z3,z4,z830]),(0,[z0,z1,z431,z3,z55,z5]),(0,[z0,z1,z29,z2,z3,z110])],[(0,[z0,z1,z2,z831,z4,z5]),(0,[z0,z1,z29,z3,z4,z351]),(0,[z0,z1,z3,z832,z4,z5]),(0,[z0,z1,z155,z181,z4,z5]),(0,[z0,z168,z1,z2,z3,z32])],[(0,[z81,z428,z226,z2,z4,z5]),(0,[z0,z1,z2,z3,z833,z5]),(0,[z85,z1,z364,z2,z3,z5]),(0,[z0,z46,z1,z3,z729,z4])],[(0,[z0,z428,z1,z2,z4,z32]),(0,[z0,z51,z1,z2,z3,z355])],[(0,[z0,z218,z52,z2,z3,z4]),(0,[z321,z0,z1,z2,z3,z173])],[(0,[z0,z228,z46,z1,z3,z4]),(0,[z0,z834,z1,z2,z3,z4]),(0,[z0,z51,z22,z13,z3,z4]),(0,[z0,z1,z362,z286,z2,z4]),(0,[z381,z114,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z835,z5]),(0,[z0,z1,z122,z3,z5,z173]),(0,[z0,z1,z2,z3,z377,z32]),(0,[z582,z0,z1,z2,z125,z4])],[(0,[z0,z305,z52,z2,z3,z5]),(0,[z0,z1,z2,z3,z462,z32]),(0,[z0,z1,z2,z3,z173,z836])],[(0,[z321,z0,z1,z431,z3,z4]),(0,[z0,z1,z142,z290,z4,z143]),(0,[z0,z51,z1,z3,z18,z4]),(0,[z0,z51,z1,z3,z18,z32])]],
   [[(0,[z81,z416,z226,z2,z3,z4]),(0,[z634,z1,z2,z3,z4,z73]),(0,[z0,z837,z1,z2,z3,z5]),(0,[z0,z1,z771,z3,z4,z5])],[(0,[z40,z0,z128,z3,z4,z5]),(1,[z85,z0,z1,z431,z3]),(0,[z0,z1,z29,z315,z3,z4]),(0,[z0,z22,z13,z3,z4,z5]),(0,[z378,z51,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z205,z4]),(0,[z0,z1,z2,z838,z4,z5]),(0,[z26,z0,z1,z2,z755,z4])],[(0,[z0,z1,z145,z529,z4,z5]),(0,[z0,z1,z2,z3,z4,z839])],[(0,[z0,z1,z840,z2,z3,z4]),(0,[z0,z1,z2,z3,z841,z5]),(0,[z0,z842,z2,z3,z4,z5]),(0,[z0,z1,z248,z2,z626,z4])],[(0,[z0,z284,z61,z2,z4,z5]),(0,[z0,z1,z2,z3,z843,z4]),(0,[z378,z1,z362,z2,z4,z5]),(0,[z0,z1,z145,z29,z469,z4]),(0,[z0,z25,z1,z2,z3,z32])],[(0,[z0,z72,z1,z691,z3,z5]),(0,[z844,z1,z2,z3,z4,z5]),(0,[z0,z89,z334,z2,z3,z4]),(0,[z0,z1,z29,z2,z3,z845]),(0,[z0,z1,z2,z3,z733,z5])],[(0,[z0,z1,z846,z2,z3,z4]),(0,[z108,z106,z1,z2,z3,z4]),(0,[z371,z0,z1,z29,z3,z4]),(0,[z505,z50,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z199,z173]),(0,[z111,z0,z1,z2,z502,z5])],[(0,[z0,z1,z3,z847,z4,z5]),(0,[z0,z46,z1,z2,z3,z110]),(0,[z0,z1,z779,z3,z4,z32])],[(0,[z0,z45,z2,z132,z133,z4])],[(0,[z0,z848,z1,z2,z3,z4]),(0,[z85,z0,z1,z431,z3,z5]),(0,[z0,z14,z194,z2,z3,z32])],[(0,[z0,z46,z52,z2,z3,z4]),(0,[z0,z1,z2,z3,z617,z32]),(0,[z0,z197,z1,z2,z3,z173])],[(0,[z0,z34,z1,z431,z3,z4]),(0,[z0,z1,z431,z2,z3,z173])],[(0,[z0,z194,z2,z3,z728,z5]),(0,[z1,z2,z3,z4,z816,z32])],[(0,[z0,z52,z2,z3,z4,z32]),(0,[z0,z2,z3,z849,z4,z5]),(0,[z381,z1,z29,z2,z3,z4]),(0,[z0,z214,z1,z122,z3,z36]),(1,[z0,z1,z146,z29,z4]),(0,[z0,z46,z1,z240,z3,z4]),(0,[z0,z1,z2,z3,z215,z32])],[(0,[z378,z22,z13,z3,z4,z5]),(0,[z0,z850,z1,z2,z3,z5]),(0,[z0,z419,z1,z2,z3,z5]),(0,[z0,z194,z1,z2,z3,z173]),(0,[z0,z151,z2,z625,z3,z4]),(0,[z0,z1,z431,z431,z3,z4])]],
   [[(0,[z165,z220,z1,z3,z4,z5]),(0,[z71,z2,z44,z3,z4,z5]),(0,[z0,z1,z2,z3,z839,z32]),(0,[z0,z851,z1,z2,z3,z4]),(0,[z0,z14,z1,z2,z3,z786]),(0,[z0,z852,z1,z2,z3,z4])],[(0,[z0,z1,z853,z2,z3,z4]),(0,[z0,z1,z2,z3,z424,z854]),(0,[z0,z51,z1,z2,z558,z4]),(0,[z0,z1,z482,z2,z3,z173])],[(0,[z0,z855,z1,z2,z3,z4]),(0,[z0,z1,z856,z3,z4,z5]),(0,[z0,z194,z1,z431,z3,z4]),(0,[z0,z1,z3,z316,z4,z32])],[(0,[z0,z1,z2,z3,z857,z4]),(0,[z0,z218,z1,z437,z2,z3]),(0,[z0,z1,z259,z3,z4,z858]),(0,[z62,z1,z2,z3,z73,z182]),(0,[z0,z472,z1,z2,z3,z132]),(0,[z0,z1,z155,z181,z20,z4]),(0,[z0,z1,z122,z29,z3,z4]),(0,[z0,z1,z3,z859,z4,z5])],[(0,[z0,z1,z2,z3,z661,z32]),(0,[z0,z1,z2,z3,z4,z860]),(0,[z0,z1,z145,z3,z4,z173]),(0,[z0,z1,z122,z29,z3,z36]),(0,[z0,z1,z2,z3,z74,z32])],[(0,[z0,z1,z262,z3,z4,z5]),(0,[z0,z861,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z862]),(0,[z0,z1,z2,z3,z191,z814]),(0,[z0,z1,z863,z95,z3,z4]),(0,[z306,z0,z2,z3,z31,z4])],[(0,[z0,z1,z2,z3,z864,z5]),(0,[z0,z1,z29,z403,z3,z4]),(0,[z0,z865,z1,z2,z3,z4]),(0,[z0,z1,z3,z55,z4,z173]),(0,[z0,z1,z95,z3,z38,z32]),(0,[z0,z866,z2,z3,z4,z32])],[(1,[z42,z71,z2,z4,z5]),(0,[z0,z1,z867,z3,z4,z5]),(0,[z0,z395,z1,z157,z2,z3]),(0,[z0,z194,z526,z2,z3,z135])],[(0,[z0,z1,z2,z3,z868,z5]),(0,[z0,z1,z2,z3,z355,z869]),(0,[z0,z870,z1,z2,z3,z4]),(0,[z0,z51,z1,z2,z3,z420])],[(0,[z0,z1,z871,z2,z3,z4]),(0,[z1,z362,z2,z260,z4,z5])],[(0,[z170,z0,z1,z2,z3,z355]),(0,[z108,z1,z2,z3,z4,z180]),(0,[z0,z1,z2,z3,z872,z4]),(0,[z0,z1,z145,z580,z4,z5]),(0,[z0,z1,z655,z3,z55,z5])],[(0,[z0,z2,z162,z660,z4,z5]),(0,[z170,z0,z71,z2,z3,z4]),(0,[z112,z1,z2,z3,z113,z32]),(0,[z0,z1,z2,z3,z73,z173]),(0,[z0,z1,z155,z301,z4,z5]),(0,[z26,z0,z1,z2,z27,z4])],[(0,[z81,z217,z22,z3,z4,z5]),(0,[z0,z2,z3,z873,z4,z5]),(0,[z0,z1,z2,z3,z4,z874]),(0,[z0,z754,z1,z2,z3,z4]),(0,[z0,z1,z29,z3,z290,z4])],[(0,[z0,z1,z2,z3,z4,z875]),(0,[z217,z1,z437,z93,z3,z5]),(0,[z0,z1,z2,z3,z876,z5]),(0,[z0,z1,z41,z2,z3,z173]),(0,[z0,z1,z29,z431,z3,z173])],[(0,[z81,z128,z226,z3,z4,z5]),(0,[z81,z0,z128,z3,z4,z5]),(0,[z0,z1,z259,z3,z877,z4]),(0,[z0,z1,z878,z2,z3,z5])],[(0,[z0,z879,z1,z2,z3,z4]),(0,[z0,z1,z259,z3,z4,z5]),(0,[z0,z51,z1,z259,z3,z4]),(0,[z0,z1,z2,z3,z880,z5]),(0,[z0,z1,z2,z3,z173,z32]),(0,[z111,z0,z1,z2,z3,z173]),(0,[z0,z1,z431,z3,z4,z149])]],
   [[(0,[z85,z396,z1,z2,z3,z5]),(0,[z108,z0,z1,z2,z3,z182]),(0,[z0,z1,z41,z431,z3,z4]),(0,[z0,z46,z1,z3,z282,z4]),(0,[z0,z1,z181,z3,z205,z4]),(0,[z0,z1,z2,z881,z3,z4]),(0,[z0,z1,z2,z3,z173,z36])],[(0,[z0,z882,z1,z2,z3,z4]),(0,[z0,z883,z1,z2,z3,z4]),(0,[z884,z1,z2,z3,z4,z32])],[(0,[z0,z1,z2,z3,z4,z885]),(0,[z0,z46,z1,z437,z2,z3]),(0,[z0,z1,z886,z2,z3,z4]),(0,[z111,z0,z1,z431,z3,z4])],[(0,[z85,z0,z1,z2,z3,z839])],[(0,[z0,z229,z1,z2,z3,z32]),(0,[z165,z1,z887,z3,z4,z5]),(0,[z112,z85,z1,z2,z3,z32]),(0,[z0,z51,z114,z2,z162,z4]),(0,[z0,z2,z3,z4,z728,z5]),(0,[z0,z2,z3,z888,z4,z5])],[(0,[z0,z22,z286,z13,z3,z4]),(0,[z0,z1,z553,z29,z3,z4])],[(0,[z40,z0,z479,z2,z4,z5]),(0,[z0,z889,z1,z2,z3,z4]),(0,[z0,z34,z1,z2,z3,z210]),(0,[z0,z1,z2,z3,z191,z20]),(0,[z0,z1,z29,z3,z55,z4]),(0,[z0,z1,z2,z3,z309,z32])],[(0,[z890,z141,z0,z1,z2,z3]),(0,[z0,z242,z1,z2,z3,z201]),(0,[z0,z891,z1,z2,z3,z4]),(0,[z0,z1,z431,z3,z55,z32]),(0,[z0,z1,z431,z3,z27,z4])],[(0,[z0,z454,z1,z2,z3,z32]),(0,[z62,z188,z1,z2,z3,z4]),(0,[z0,z22,z263,z13,z4,z5]),(0,[z0,z1,z2,z3,z461,z892]),(0,[z0,z1,z2,z3,z893,z4]),(0,[z894,z0,z1,z2,z3,z4]),(0,[z0,z34,z369,z2,z3,z4]),(0,[z0,z1,z29,z2,z3,z210])],[(0,[z1,z30,z435,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z895]),(0,[z0,z1,z122,z329,z3,z5]),(0,[z0,z1,z122,z3,z316,z5]),(0,[z0,z1,z2,z3,z4,z244])],[(0,[z0,z57,z1,z2,z3,z896])],[(0,[z1,z595,z3,z366,z4,z5]),(0,[z0,z34,z501,z2,z3,z4]),(0,[z0,z1,z155,z29,z181,z4]),(0,[z0,z1,z2,z804,z3,z4]),(0,[z0,z72,z51,z1,z3,z55])],[(0,[z381,z1,z2,z3,z4,z5]),(0,[z0,z45,z2,z707,z4,z5]),(0,[z0,z46,z1,z3,z290,z4])],[(0,[z0,z194,z153,z2,z3,z5]),(0,[z0,z1,z2,z3,z191,z32]),(0,[z0,z1,z29,z3,z729,z4])],[(0,[z0,z1,z2,z3,z897,z5]),(0,[z0,z898,z1,z2,z3,z5])],[(0,[z0,z1,z899,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z212]),(0,[z0,z395,z1,z2,z3,z4]),(0,[z0,z1,z595,z3,z461,z5]),(0,[z0,z1,z2,z2,z3,z173])]],
   [[(0,[z165,z0,z1,z276,z4,z5]),(0,[z0,z305,z51,z1,z2,z3]),(0,[z0,z22,z13,z3,z4,z32]),(0,[z0,z1,z2,z3,z4,z900]),(0,[z0,z1,z2,z3,z55,z368]),(0,[z0,z37,z1,z223,z3,z4]),(0,[z0,z1,z146,z492,z2,z4])],[(0,[z0,z1,z2,z3,z901,z5]),(0,[z0,z902,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z903,z5]),(0,[z0,z1,z2,z904,z3,z4]),(0,[z0,z1,z122,z3,z36,z32]),(0,[z905,z0,z46,z1,z2,z3])],[(0,[z165,z51,z1,z30,z3,z4]),(0,[z141,z0,z71,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z906]),(0,[z108,z0,z1,z2,z3,z173]),(1,[z0,z1,z2,z755,z4])],[(0,[z0,z907,z128,z1,z3,z4]),(0,[z0,z1,z2,z3,z4,z908]),(0,[z0,z1,z2,z909,z3,z4]),(0,[z0,z51,z1,z2,z3,z182]),(0,[z0,z14,z2,z3,z185,z15]),(0,[z0,z1,z431,z3,z4,z185]),(0,[z111,z0,z1,z2,z617,z5]),(0,[z0,z1,z122,z2,z558,z5]),(0,[z0,z1,z122,z3,z496,z36]),(0,[z0,z51,z1,z2,z23,z24])],[(0,[z0,z1,z2,z3,z910,z5]),(0,[z0,z51,z1,z263,z2,z4])],[(0,[z0,z1,z2,z911,z4,z5]),(0,[z0,z259,z83,z3,z4,z5]),(0,[z0,z194,z1,z2,z3,z422]),(0,[z0,z1,z431,z3,z113,z4]),(0,[z108,z0,z1,z431,z3,z4]),(0,[z0,z1,z595,z29,z3,z4]),(0,[z0,z472,z1,z161,z3,z5]),(0,[z0,z174,z1,z2,z3,z32])],[(0,[z0,z1,z2,z3,z912,z5]),(0,[z0,z1,z2,z3,z4,z913]),(0,[z0,z914,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z64,z32]),(0,[z0,z1,z122,z2,z3,z303])],[(0,[z0,z1,z2,z3,z4,z915]),(0,[z0,z1,z2,z3,z4,z916]),(0,[z0,z1,z3,z847,z4,z32])],[(0,[z0,z1,z431,z3,z4,z121])],[(0,[z0,z1,z917,z3,z4,z5]),(0,[z85,z0,z1,z431,z3,z32]),(0,[z0,z1,z2,z3,z4,z918]),(0,[z0,z395,z22,z13,z3,z4]),(0,[z0,z51,z1,z362,z2,z4]),(0,[z0,z14,z1,z2,z3,z221]),(0,[z0,z46,z419,z1,z2,z3]),(0,[z0,z1,z2,z3,z626,z173])],[(0,[z0,z1,z2,z3,z919,z4]),(0,[z0,z46,z2,z83,z3,z4]),(0,[z0,z46,z1,z161,z3,z4]),(0,[z0,z14,z1,z2,z3,z32]),(0,[z0,z51,z1,z2,z3,z74]),(0,[z407,z0,z1,z431,z3,z4]),(0,[z0,z442,z1,z2,z69,z4])],[(0,[z0,z1,z2,z3,z4,z920]),(0,[z0,z1,z146,z29,z4,z5])],[(0,[z0,z1,z2,z3,z4,z921]),(0,[z0,z1,z2,z3,z922,z5]),(0,[z0,z1,z2,z3,z88,z32]),(0,[z0,z1,z29,z312,z3,z4]),(0,[z0,z1,z29,z3,z4,z77]),(0,[z105,z0,z1,z2,z3,z173]),(0,[z0,z923,z1,z431,z3,z4])],[(0,[z0,z1,z2,z3,z653,z32]),(0,[z924,z0,z1,z2,z4,z5]),(0,[z378,z395,z1,z2,z3,z4])],[(0,[z0,z1,z29,z429,z3,z4]),(0,[z0,z34,z256,z2,z3,z4]),(0,[z0,z419,z1,z2,z3,z32]),(0,[z0,z214,z1,z2,z3,z4])],[(0,[z0,z1,z2,z925,z4,z5]),(0,[z0,z45,z2,z133,z4,z5]),(0,[z926,z0,z2,z3,z4,z5]),(0,[z0,z927,z1,z2,z3,z4]),(0,[z105,z0,z1,z431,z3,z4])]],
   [[(0,[z62,z532,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z377,z4]),(0,[z111,z0,z51,z1,z2,z38]),(0,[z0,z1,z2,z142,z309,z4])],[(0,[z0,z928,z1,z3,z4,z5]),(0,[z0,z1,z929,z2,z3,z5]),(0,[z0,z89,z2,z3,z4,z136]),(0,[z0,z1,z29,z2,z3,z191]),(0,[z0,z1,z65,z2,z3,z173]),(0,[z0,z197,z51,z1,z2,z3])],[(0,[z0,z1,z2,z3,z4,z930]),(0,[z0,z931,z1,z2,z3,z5]),(0,[z0,z46,z1,z262,z3,z4]),(0,[z112,z0,z1,z2,z3,z368]),(0,[z0,z72,z1,z257,z3,z5]),(0,[z0,z37,z1,z181,z3,z4])],[(0,[z81,z0,z479,z2,z4,z5]),(0,[z217,z1,z276,z93,z4,z5]),(0,[z0,z1,z2,z3,z4,z932]),(0,[z505,z1,z2,z3,z4,z73]),(0,[z0,z1,z2,z3,z133,z173]),(0,[z0,z46,z933,z1,z2,z3])],[(0,[z0,z934,z1,z3,z4,z5]),(0,[z0,z1,z262,z3,z4,z32]),(0,[z0,z1,z3,z55,z4,z787]),(0,[z0,z1,z2,z23,z3,z173]),(0,[z0,z1,z2,z3,z377,z74])],[(0,[z0,z1,z935,z2,z3,z5]),(0,[z0,z1,z145,z3,z4,z584]),(0,[z0,z1,z2,z3,z936,z4]),(0,[z0,z51,z1,z2,z3,z173])],[(0,[z0,z479,z416,z1,z2,z4]),(0,[z0,z71,z262,z3,z4,z5]),(0,[z22,z260,z13,z3,z4,z5]),(0,[z0,z45,z51,z2,z133,z4]),(0,[z0,z14,z1,z3,z18,z32]),(0,[z0,z89,z1,z2,z3,z400])],[(0,[z0,z937,z1,z2,z3,z4]),(0,[z0,z1,z938,z3,z4,z5]),(0,[z0,z1,z2,z3,z144,z32])],[(0,[z0,z1,z939,z3,z4,z5]),(0,[z0,z1,z940,z2,z4,z5]),(0,[z0,z1,z181,z462,z4,z5]),(0,[z0,z1,z181,z3,z4,z244]),(0,[z0,z51,z1,z431,z3,z4]),(0,[z0,z51,z1,z431,z3,z32])],[],[(0,[z217,z46,z1,z93,z3,z4]),(0,[z0,z51,z61,z2,z3,z4]),(0,[z0,z305,z1,z341,z2,z3]),(0,[z0,z1,z2,z3,z4,z941]),(0,[z0,z72,z1,z146,z55,z5]),(0,[z0,z1,z2,z142,z755,z4])],[(0,[z0,z46,z229,z1,z2,z3])],[(0,[z0,z1,z2,z3,z942,z4])],[(0,[z0,z1,z2,z3,z355,z943]),(0,[z0,z1,z944,z3,z4,z5]),(0,[z0,z1,z431,z3,z47,z4])],[(0,[z0,z1,z259,z3,z4,z32]),(0,[z0,z1,z2,z3,z782,z5]),(0,[z0,z197,z1,z2,z3,z88]),(0,[z0,z72,z1,z55,z558,z5])],[(0,[z0,z1,z2,z3,z4,z945]),(0,[z0,z1,z2,z3,z946,z4]),(0,[z321,z112,z0,z1,z2,z3]),(0,[z378,z22,z1,z3,z4,z5])]],
   [[(0,[z0,z730,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z947,z4]),(0,[z0,z71,z259,z3,z4,z5]),(0,[z0,z948,z1,z2,z3,z4]),(0,[z0,z1,z122,z3,z244,z36])],[(0,[z0,z1,z2,z3,z4,z949]),(0,[z0,z1,z950,z2,z3,z4]),(0,[z0,z89,z2,z3,z888,z4]),(0,[z0,z46,z1,z324,z3,z4]),(0,[z0,z951,z1,z2,z3,z4]),(0,[z0,z46,z1,z2,z3,z191]),(0,[z0,z1,z3,z952,z316,z4]),(0,[z0,z197,z1,z431,z3,z4])],[(0,[z0,z1,z29,z3,z11,z4]),(0,[z45,z2,z366,z133,z4,z5])],[(0,[z587,z0,z22,z3,z4,z5]),(0,[z0,z1,z181,z633,z4,z5])],[(0,[z0,z416,z229,z1,z2,z3]),(0,[z0,z1,z2,z953,z4,z5])],[(0,[z42,z193,z1,z2,z4,z5]),(0,[z170,z0,z1,z2,z3,z4]),(0,[z0,z419,z1,z29,z2,z3])],[(0,[z0,z1,z954,z2,z3,z4])],[(0,[z0,z1,z955,z2,z3,z4]),(0,[z1,z161,z3,z366,z4,z5]),(0,[z0,z1,z956,z3,z4,z5]),(0,[z0,z957,z1,z2,z3,z5])],[(0,[z81,z325,z226,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z724]),(0,[z0,z1,z2,z3,z563,z32]),(0,[z0,z1,z2,z3,z4,z173])],[(0,[z1,z2,z3,z773,z199,z5]),(0,[z0,z1,z570,z29,z3,z4]),(0,[z0,z1,z2,z3,z210,z5])],[(0,[z0,z194,z1,z431,z2,z3]),(0,[z0,z1,z431,z3,z101,z4]),(0,[z321,z0,z1,z2,z3,z55]),(0,[z0,z1,z2,z3,z958,z4]),(0,[z0,z46,z1,z95,z3,z4]),(0,[z0,z97,z2,z3,z4,z340])],[(0,[z0,z1,z959,z3,z4,z5]),(0,[z381,z1,z2,z3,z4,z32]),(0,[z46,z1,z2,z3,z366,z4]),(0,[z26,z0,z1,z2,z516,z4]),(0,[z0,z1,z431,z3,z38,z5]),(0,[z0,z1,z2,z755,z4,z143])],[(0,[z0,z1,z887,z3,z4,z5]),(0,[z52,z30,z2,z3,z4,z5]),(0,[z112,z0,z1,z2,z3,z32]),(0,[z111,z0,z1,z2,z733,z5])],[],[(0,[z217,z0,z52,z3,z4,z5]),(0,[z0,z1,z437,z2,z3,z960]),(0,[z0,z1,z2,z94,z38,z5]),(0,[z0,z1,z2,z3,z110,z5])],[(0,[z0,z1,z2,z3,z4,z961]),(0,[z0,z1,z2,z3,z4,z962]),(0,[z0,z1,z2,z3,z4,z963]),(0,[z0,z1,z2,z3,z4,z964]),(0,[z0,z1,z965,z3,z4,z5]),(0,[z0,z966,z1,z2,z3,z4]),(0,[z0,z1,z967,z2,z3,z4]),(0,[z0,z1,z2,z3,z968,z5])]],
   [[(0,[z0,z1,z595,z3,z4,z5]),(0,[z0,z14,z1,z431,z3,z5]),(0,[z222,z0,z1,z223,z3,z4])],[(0,[z117,z1,z2,z3,z4,z180])],[(0,[z217,z52,z1,z3,z4,z5]),(0,[z0,z1,z29,z3,z238,z4])],[(0,[z81,z418,z2,z3,z4,z5]),(0,[z0,z61,z437,z2,z3,z5]),(0,[z0,z1,z437,z2,z3,z969]),(0,[z0,z1,z2,z970,z4,z5]),(0,[z0,z1,z155,z181,z191,z5]),(0,[z0,z1,z971,z2,z3,z4])],[(0,[z81,z51,z226,z2,z3,z4]),(0,[z0,z1,z157,z2,z3,z5])],[(0,[z972,z0,z1,z2,z3,z4]),(0,[z0,z1,z122,z29,z3,z173])],[(0,[z81,z229,z226,z2,z3,z5]),(0,[z0,z71,z51,z2,z3,z4]),(0,[z0,z1,z155,z2,z24,z32]),(1,[z0,z973,z1,z2,z3])],[(0,[z0,z1,z2,z3,z974,z4]),(0,[z0,z1,z157,z29,z2,z3]),(0,[z0,z1,z975,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z976]),(0,[z0,z1,z977,z3,z4,z5]),(0,[z0,z1,z362,z2,z4,z32]),(0,[z978,z0,z1,z2,z3,z5])],[(0,[z81,z226,z29,z2,z3,z4]),(0,[z0,z1,z226,z2,z3,z173]),(0,[z0,z46,z242,z1,z2,z3]),(0,[z0,z1,z29,z94,z3,z4])],[(0,[z0,z1,z979,z2,z3,z4]),(0,[z0,z1,z431,z2,z3,z55]),(0,[z0,z1,z431,z3,z55,z4]),(0,[z0,z1,z2,z733,z24,z5]),(0,[z0,z1,z2,z125,z24,z32])],[(0,[z1,z2,z3,z366,z4,z5]),(0,[z0,z980,z2,z3,z4,z5]),(0,[z0,z1,z155,z181,z4,z32])],[(0,[z0,z479,z1,z2,z4,z5]),(0,[z141,z0,z1,z2,z3,z5]),(0,[z0,z194,z1,z122,z29,z3]),(0,[z0,z1,z29,z3,z567,z4])],[(0,[z0,z22,z362,z13,z4,z5]),(0,[z0,z1,z29,z161,z3,z4]),(0,[z0,z1,z2,z3,z981,z5]),(0,[z0,z1,z492,z2,z3,z32]),(0,[z111,z0,z1,z2,z377,z38]),(0,[z0,z1,z2,z3,z621,z32])],[(1,[z0,z2,z707,z4,z5]),(0,[z0,z45,z2,z133,z4,z32]),(0,[z0,z1,z2,z3,z4,z982]),(0,[z0,z983,z1,z2,z3,z4]),(0,[z0,z464,z2,z3,z47,z4]),(0,[z0,z1,z2,z3,z984,z4])],[(0,[z0,z1,z29,z691,z3,z4]),(0,[z152,z1,z2,z3,z366,z4]),(0,[z0,z2,z162,z707,z4,z5]),(0,[z0,z1,z145,z29,z101,z4])]],
   [[(0,[z0,z395,z1,z263,z2,z4]),(0,[z0,z1,z985,z2,z4,z5]),(0,[z1,z2,z3,z4,z986,z32])],[(0,[z42,z1,z2,z43,z4,z5]),(0,[z0,z1,z987,z2,z3,z4]),(0,[z0,z14,z2,z3,z5,z185]),(0,[z0,z46,z14,z2,z3,z185]),(0,[z0,z1,z2,z142,z508,z4]),(0,[z0,z1,z431,z3,z4,z143])],[(1,[z1,z887,z3,z4,z5]),(0,[z0,z720,z1,z2,z3,z5]),(1,[z112,z0,z1,z431,z3]),(0,[z378,z1,z157,z2,z3,z5]),(0,[z0,z152,z1,z2,z3,z461]),(0,[z0,z51,z1,z2,z3,z461]),(0,[z0,z1,z2,z988,z4,z5]),(0,[z0,z1,z431,z3,z4,z478])],[(0,[z0,z1,z989,z2,z3,z4]),(0,[z0,z1,z2,z3,z990,z4]),(0,[z0,z1,z2,z3,z755,z4])],[(0,[z81,z459,z2,z3,z4,z5]),(0,[z0,z1,z2,z991,z4,z5]),(0,[z217,z0,z1,z2,z3,z173]),(0,[z0,z992,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z993]),(0,[z0,z1,z2,z3,z994,z5])],[(0,[z0,z1,z2,z3,z4,z995]),(0,[z0,z395,z1,z362,z2,z4]),(0,[z0,z1,z2,z3,z173,z996]),(0,[z0,z51,z1,z2,z3,z110])],[(0,[z165,z1,z30,z3,z4,z5])],[(0,[z217,z0,z1,z431,z3,z4]),(0,[z99,z0,z1,z145,z4,z5]),(0,[z0,z1,z2,z3,z4,z997]),(0,[z0,z1,z181,z3,z4,z173]),(0,[z0,z51,z1,z146,z2,z4]),(0,[z0,z998,z1,z2,z3,z5])],[(0,[z0,z999,z2,z3,z4,z5]),(0,[z0,z1,z1000,z2,z3,z4]),(0,[z0,z1,z157,z2,z3,z1001]),(0,[z0,z1002,z1,z2,z3,z4]),(0,[z0,z1,z29,z3,z55,z173])],[(0,[z0,z1,z2,z3,z4,z1003]),(0,[z42,z1,z2,z1004,z4,z5]),(0,[z85,z0,z1,z2,z3,z173]),(0,[z0,z1,z2,z1005,z4,z5]),(0,[z0,z46,z1,z680,z3,z4]),(0,[z0,z51,z1,z155,z181,z4]),(0,[z0,z1,z2,z3,z1006,z4]),(0,[z0,z1,z223,z29,z3,z4])],[(0,[z0,z1,z2,z3,z1007,z5]),(0,[z1,z2,z3,z113,z773,z5]),(0,[z0,z870,z109,z1,z2,z3]),(0,[z0,z194,z2,z3,z135,z164]),(0,[z0,z1,z146,z29,z2,z4]),(0,[z1008,z0,z1,z2,z3,z173]),(0,[z0,z46,z1,z655,z3,z4])],[(0,[z0,z57,z428,z1,z2,z5]),(0,[z0,z1,z341,z2,z3,z4]),(0,[z0,z1,z1009,z2,z3,z4]),(0,[z0,z1,z2,z1010,z3,z4])],[(0,[z0,z1011,z1,z3,z4,z5]),(0,[z85,z0,z1,z431,z3,z4]),(0,[z1,z2,z3,z1012,z4,z5])],[(0,[z730,z226,z2,z3,z4,z5]),(0,[z217,z1,z29,z93,z3,z4]),(0,[z0,z1,z1013,z2,z3,z5]),(0,[z0,z1,z2,z3,z1014,z173]),(0,[z111,z0,z46,z1,z2,z38])],[(0,[z217,z218,z1,z93,z3,z4]),(0,[z0,z1,z2,z3,z4,z422])],[(0,[z0,z1,z1015,z3,z4,z5]),(0,[z634,z1,z482,z2,z3,z4]),(0,[z0,z1,z223,z3,z120,z4])]],
   [[(0,[z217,z305,z1,z93,z3,z5]),(0,[z0,z61,z29,z2,z3,z4]),(0,[z0,z114,z2,z707,z4,z5]),(1,[z0,z1,z3,z316,z32])],[(0,[z0,z1,z2,z1016,z4,z5]),(0,[z0,z1,z1017,z3,z4,z5]),(0,[z170,z0,z1,z259,z3,z4]),(0,[z85,z667,z1,z2,z3,z5]),(0,[z0,z1,z1018,z3,z4,z5]),(0,[z0,z1019,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z673,z32]),(0,[z0,z1,z2,z23,z733,z5]),(0,[z1020,z0,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z1021,z5])],[(1,[z217,z52,z3,z4,z5]),(0,[z0,z52,z341,z2,z3,z4]),(0,[z1,z2,z3,z4,z73,z737]),(0,[z0,z1,z2,z3,z4,z1022]),(0,[z0,z45,z46,z2,z133,z4]),(0,[z0,z1,z161,z3,z461,z5])],[(0,[z0,z2,z83,z3,z4,z5]),(0,[z0,z1,z3,z859,z4,z221])],[(0,[z0,z1,z2,z3,z326,z32]),(0,[z0,z37,z1,z122,z3,z4]),(0,[z0,z1,z2,z3,z337,z32])],[(0,[z0,z228,z57,z1,z3,z5]),(0,[z131,z0,z71,z2,z4,z5]),(0,[z108,z641,z1,z2,z3,z4]),(0,[z0,z1,z1023,z2,z3,z4]),(0,[z0,z1,z2,z3,z238,z32]),(0,[z0,z1,z2,z3,z1024,z5]),(0,[z0,z1,z2,z3,z4,z787]),(0,[z0,z1,z956,z3,z4,z32])],[(0,[z81,z226,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z355,z5]),(0,[z0,z1,z2,z3,z1025,z5]),(0,[z0,z1,z2,z3,z1026,z4])],[(0,[z217,z1,z93,z3,z4,z5]),(0,[z0,z1,z2,z3,z766,z5]),(0,[z0,z1,z2,z3,z346,z32]),(0,[z0,z1,z2,z3,z210,z32])],[(0,[z0,z1,z2,z1027,z4,z5]),(0,[z0,z1,z2,z3,z4,z1028]),(0,[z0,z1029,z1,z2,z3,z5]),(0,[z0,z1030,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z584]),(0,[z0,z114,z1,z145,z29,z4]),(0,[z0,z1,z2,z3,z4,z1031]),(0,[z0,z1,z122,z3,z739,z5]),(0,[z1,z2,z3,z4,z5,z986])],[(0,[z0,z14,z2,z3,z728,z5]),(0,[z0,z1,z2,z1032,z3,z4]),(0,[z0,z1,z431,z3,z38,z32])],[(0,[z381,z51,z1,z2,z3,z4]),(0,[z381,z152,z1,z2,z3,z4]),(0,[z0,z1,z492,z2,z558,z4])],[(0,[z0,z14,z1,z2,z3,z173]),(0,[z0,z194,z1,z2,z3,z164])],[(0,[z0,z1,z2,z3,z1033,z5]),(0,[z0,z1,z2,z3,z4,z1034]),(0,[z0,z34,z2,z3,z47,z400]),(0,[z0,z1,z2,z3,z55,z32]),(0,[z0,z138,z1,z29,z3,z4]),(0,[z0,z72,z1,z3,z192,z5]),(0,[z0,z1,z2,z3,z110,z32])],[(0,[z0,z1035,z1,z2,z3,z4]),(0,[z42,z0,z71,z2,z4,z5]),(0,[z85,z1,z2,z3,z199,z5]),(0,[z0,z1,z1036,z3,z4,z5]),(0,[z0,z1037,z1,z2,z3,z173])],[(0,[z62,z1,z2,z3,z4,z149]),(0,[z0,z1,z595,z3,z4,z32]),(0,[z0,z14,z1,z431,z3,z32]),(0,[z0,z2,z3,z1038,z4,z5]),(0,[z0,z1,z3,z290,z4,z5])]],
   [[(0,[z217,z52,z93,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z1039]),(0,[z0,z1040,z1,z2,z3,z4]),(0,[z0,z194,z603,z2,z3,z5]),(0,[z306,z0,z1,z431,z3,z4])],[(0,[z0,z262,z83,z3,z4,z5]),(0,[z0,z1,z401,z142,z4,z143])],[(0,[z0,z1,z1041,z3,z4,z5]),(0,[z0,z1042,z2,z3,z4,z5]),(0,[z0,z1,z2,z1043,z4,z5]),(0,[z0,z1,z1044,z2,z4,z5]),(0,[z0,z29,z2,z83,z3,z4]),(0,[z0,z1,z2,z3,z5,z1045]),(0,[z108,z0,z1,z2,z3,z210]),(0,[z0,z1,z1046,z3,z4,z5]),(0,[z0,z1,z2,z3,z1047,z4]),(0,[z0,z51,z1,z518,z2,z3]),(0,[z0,z1,z2,z970,z4,z32])],[(0,[z0,z1,z157,z2,z3,z32]),(0,[z0,z2,z707,z133,z4,z5]),(0,[z0,z1,z2,z3,z38,z368])],[(0,[z0,z1,z2,z3,z1048,z4]),(0,[z0,z1,z29,z2,z3,z1049]),(0,[z0,z1,z2,z3,z729,z4])],[(0,[z0,z89,z2,z3,z659,z4]),(0,[z0,z1,z3,z120,z4,z368]),(0,[z0,z1,z122,z29,z3,z110]),(0,[z0,z624,z1,z2,z3,z32])],[(0,[z0,z1,z2,z707,z4,z5])],[(0,[z1,z2,z260,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z1050])],[(0,[z141,z0,z1,z259,z3,z5]),(0,[z0,z51,z109,z1,z2,z3])],[(0,[z378,z41,z2,z3,z4,z5]),(0,[z1051,z1,z2,z3,z4,z5])],[(0,[z81,z479,z226,z2,z4,z5]),(0,[z1052,z0,z1,z2,z3,z4]),(0,[z112,z147,z1,z2,z3,z5]),(0,[z1,z2,z3,z366,z4,z32])],[(0,[z0,z479,z1,z2,z4,z32]),(0,[z0,z1053,z1,z2,z3,z4]),(0,[z0,z1,z145,z3,z4,z298]),(0,[z0,z1,z2,z3,z4,z88]),(0,[z0,z14,z2,z370,z3,z5])],[(0,[z0,z46,z472,z1,z2,z3]),(0,[z0,z1,z2,z3,z4,z892]),(0,[z0,z1,z431,z3,z5,z36])],[(0,[z0,z57,z1,z2,z3,z5]),(0,[z1054,z1,z2,z3,z4,z5])],[(0,[z0,z61,z2,z3,z4,z5]),(0,[z0,z1,z2,z1055,z4,z5]),(0,[z112,z0,z1,z2,z3,z221]),(0,[z0,z1015,z13,z3,z4,z5]),(0,[z1056,z0,z1,z2,z3,z4])],[(0,[z217,z1,z75,z3,z4,z5]),(0,[z1057,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z600,z32])]],
   [[(0,[z0,z2,z3,z1058,z4,z5]),(0,[z42,z1,z2,z43,z4,z32]),(0,[z531,z0,z1,z2,z3,z32]),(0,[z0,z1,z2,z3,z1059,z5]),(0,[z0,z1,z1060,z431,z3,z4])],[(0,[z0,z1061,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z1062]),(0,[z0,z1,z155,z2,z3,z173]),(0,[z1063,z0,z1,z2,z3,z4]),(0,[z533,z1,z358,z2,z3,z4]),(0,[z0,z1,z2,z988,z4,z32])],[(0,[z81,z0,z1,z2,z3,z173]),(0,[z788,z0,z229,z1,z2,z3]),(0,[z0,z2,z1064,z3,z4,z5]),(0,[z42,z71,z2,z43,z4,z5]),(0,[z0,z1,z2,z3,z1065,z5])],[(0,[z0,z1,z2,z3,z1066,z4]),(0,[z0,z1,z2,z3,z4,z1067]),(0,[z85,z0,z1,z2,z3,z15]),(0,[z0,z1,z157,z286,z2,z3]),(0,[z1,z2,z3,z4,z5,z1068]),(0,[z0,z1,z161,z3,z4,z1069]),(0,[z0,z1,z2,z3,z4,z77]),(0,[z308,z1,z2,z3,z4,z121])],[(0,[z0,z1,z284,z29,z2,z4]),(0,[z160,z0,z1,z2,z3,z32]),(0,[z0,z1,z155,z431,z3,z4])],[(0,[z165,z1,z30,z3,z4,z32]),(0,[z0,z1,z2,z299,z3,z32]),(0,[z0,z45,z472,z2,z133,z5]),(0,[z0,z1,z1070,z2,z3,z4]),(0,[z0,z1,z358,z2,z3,z173]),(0,[z0,z1,z1071,z2,z3,z4]),(0,[z0,z51,z1,z2,z3,z210])],[(0,[z0,z1072,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z943,z4]),(0,[z1073,z0,z1,z2,z3,z4]),(0,[z0,z1074,z1,z2,z3,z4]),(0,[z0,z1,z1075,z2,z3,z4])],[(0,[z0,z479,z51,z1,z2,z4]),(0,[z0,z1,z181,z3,z4,z584]),(0,[z0,z1,z2,z3,z424,z5]),(0,[z0,z1,z29,z3,z55,z110]),(0,[z0,z1,z2,z3,z1076,z4]),(0,[z0,z1,z2,z1005,z4,z32]),(0,[z0,z1077,z1,z431,z3,z4])],[(0,[z472,z1,z2,z3,z366,z5]),(0,[z0,z268,z1,z145,z4,z5])],[(0,[z0,z218,z1,z284,z2,z4]),(0,[z0,z1,z2,z3,z336,z32]),(0,[z1,z2,z3,z773,z4,z5]),(0,[z0,z1,z2,z3,z113,z173]),(0,[z26,z0,z1,z401,z3,z4])],[(0,[z0,z1078,z1,z2,z3,z4]),(0,[z112,z0,z1,z3,z18,z32]),(0,[z0,z1,z2,z1079,z4,z5]),(0,[z0,z1,z3,z1080,z4,z5])],[(0,[z0,z229,z51,z1,z2,z3]),(0,[z0,z305,z1,z284,z2,z5]),(0,[z0,z1,z1081,z3,z4,z5]),(0,[z0,z1,z29,z257,z3,z4])],[(0,[z0,z1082,z1,z2,z3,z5])],[(0,[z0,z2,z3,z1083,z4,z5]),(0,[z0,z1,z1084,z3,z4,z5]),(0,[z111,z0,z1,z2,z238,z5]),(0,[z0,z1,z29,z3,z1085,z4]),(0,[z0,z1,z29,z3,z4,z102])],[(0,[z0,z1,z226,z431,z3,z4]),(0,[z0,z51,z1,z262,z3,z4]),(0,[z0,z1,z146,z2,z4,z5]),(0,[z0,z1,z2,z3,z1086,z4]),(0,[z0,z1,z431,z3,z4,z102]),(0,[z0,z1,z2,z483,z38,z5]),(0,[z0,z37,z1,z443,z3,z4])]],
   [[(0,[z0,z1087,z1,z2,z3,z4]),(0,[z0,z1,z492,z2,z3,z4]),(0,[z0,z138,z1,z2,z3,z303]),(0,[z0,z1,z1018,z3,z4,z32])],[(0,[z0,z1,z1088,z2,z3,z5]),(0,[z0,z1,z2,z3,z1089,z5]),(0,[z131,z0,z1,z2,z3,z173]),(1,[z0,z1,z3,z739,z5])],[(0,[z1090,z0,z1,z2,z3,z4]),(0,[z141,z0,z1,z29,z2,z3]),(0,[z0,z1,z2,z3,z173,z185]),(0,[z0,z1,z29,z541,z3,z4]),(0,[z0,z457,z1,z2,z541,z4]),(0,[z0,z1,z431,z1091,z3,z4])],[(0,[z0,z1,z2,z3,z1092,z5]),(0,[z0,z2,z83,z3,z4,z32]),(0,[z0,z197,z1,z2,z3,z201]),(0,[z1,z2,z3,z1093,z4,z5])],[(0,[z0,z907,z1,z2,z3,z4]),(0,[z0,z45,z418,z2,z4,z5]),(0,[z131,z0,z1,z431,z3,z4]),(0,[z62,z242,z1,z2,z3,z73]),(0,[z0,z1,z161,z3,z4,z5]),(0,[z0,z1,z2,z3,z132,z4]),(0,[z0,z1,z2,z3,z632,z32]),(0,[z0,z1,z29,z181,z3,z424]),(0,[z0,z1,z2,z3,z173,z173])],[(0,[z0,z1,z2,z3,z1094,z5]),(0,[z0,z1,z2,z3,z1095,z5]),(0,[z0,z1,z431,z3,z4,z136]),(0,[z0,z72,z1,z223,z3,z4]),(0,[z0,z1,z431,z3,z24,z5])],[(0,[z81,z226,z2,z3,z4,z32]),(0,[z0,z479,z229,z1,z2,z5]),(0,[z0,z1,z2,z3,z1096,z5]),(0,[z42,z398,z1,z2,z4,z5]),(0,[z0,z89,z441,z2,z3,z4]),(0,[z1,z2,z3,z4,z5,z1097]),(0,[z0,z14,z379,z2,z3,z5]),(0,[z0,z1,z2,z558,z5,z32]),(0,[z0,z1,z431,z598,z3,z4])],[(0,[z217,z1,z93,z3,z4,z32]),(0,[z42,z1,z29,z2,z43,z4])],[(0,[z81,z398,z2,z3,z4,z5]),(0,[z0,z1,z1098,z3,z4,z5]),(0,[z0,z1,z3,z1099,z4,z5]),(0,[z0,z1,z29,z55,z558,z4]),(0,[z0,z1,z3,z729,z4,z102]),(0,[z0,z1,z1100,z2,z3,z4])],[(0,[z0,z1101,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1102,z5]),(0,[z0,z46,z1,z284,z2,z4]),(0,[z42,z0,z1,z2,z3,z173]),(0,[z0,z1103,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z737,z180]),(0,[z0,z1,z2,z3,z4,z1104])],[(0,[z344,z0,z1,z2,z3,z32]),(1,[z0,z1,z1105,z3,z4])],[(0,[z0,z51,z52,z2,z3,z4]),(0,[z0,z526,z1,z2,z3,z4]),(0,[z357,z0,z168,z2,z3,z4])],[(0,[z42,z0,z1,z431,z3,z4]),(0,[z0,z386,z1,z29,z3,z4]),(0,[z0,z1,z29,z3,z433,z4]),(0,[z0,z588,z1,z2,z3,z32])],[(0,[z0,z1,z2,z3,z4,z201]),(0,[z85,z1,z2,z3,z199,z32]),(0,[z0,z1,z2,z541,z4,z143]),(0,[z0,z1,z3,z18,z28,z32])],[(0,[z0,z1,z3,z1106,z4,z5]),(0,[z0,z1,z2,z3,z4,z1107]),(0,[z0,z1,z1108,z3,z4,z5]),(0,[z0,z1,z3,z290,z4,z32])],[(0,[z1109,z0,z1,z2,z3,z5]),(0,[z0,z114,z281,z2,z4,z5]),(0,[z0,z1,z2,z1110,z3,z4]),(0,[z0,z1,z29,z3,z167,z4]),(0,[z111,z0,z1,z95,z4,z5])]],
   [[(0,[z165,z1,z30,z3,z4,z48]),(0,[z0,z1111,z1,z2,z3,z5]),(0,[z0,z1,z2,z598,z4,z143])],[(0,[z0,z1,z431,z13,z3,z4]),(0,[z0,z1,z2,z3,z1112,z5]),(0,[z0,z1,z2,z598,z24,z5]),(0,[z0,z1,z2,z598,z4,z478])],[(0,[z0,z46,z128,z1,z3,z4]),(0,[z0,z1113,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1114]),(0,[z0,z1115,z1,z2,z3,z4]),(0,[z0,z1116,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z737]),(0,[z0,z1,z2,z3,z47,z173]),(0,[z0,z46,z1117,z1,z2,z3])],[(0,[z0,z1,z2,z3,z4,z1118]),(0,[z0,z1,z122,z29,z3,z55])],[(0,[z0,z1,z1119,z2,z4,z5]),(0,[z0,z1,z29,z207,z3,z4]),(0,[z85,z0,z1,z431,z2,z3])],[(0,[z0,z1,z2,z3,z4,z1120]),(0,[z112,z0,z1,z431,z3,z5]),(0,[z0,z45,z1,z595,z4,z5]),(0,[z0,z1,z2,z3,z4,z15]),(0,[z187,z0,z1,z29,z3,z4]),(0,[z0,z683,z1,z2,z3,z32])],[(0,[z217,z1,z288,z3,z4,z5]),(0,[z0,z1,z2,z3,z486,z32]),(0,[z0,z1,z2,z3,z487,z32]),(0,[z1,z2,z260,z3,z4,z32]),(0,[z0,z1,z2,z3,z1121,z5]),(0,[z0,z1,z2,z3,z1122,z5]),(0,[z0,z419,z51,z1,z2,z3])],[(0,[z42,z46,z1,z2,z43,z4]),(0,[z0,z494,z1,z145,z101,z4]),(0,[z0,z1,z29,z3,z173,z102]),(0,[z0,z51,z1,z95,z3,z4])],[(0,[z40,z0,z1,z2,z3,z173]),(0,[z0,z1,z1123,z2,z3,z4])],[(0,[z0,z22,z75,z3,z4,z5]),(0,[z0,z228,z1,z29,z3,z4]),(0,[z0,z1,z2,z3,z1124,z5])],[(0,[z0,z34,z2,z3,z47,z4]),(0,[z0,z1,z2,z3,z191,z77]),(0,[z0,z1,z3,z377,z316,z4]),(0,[z0,z1,z2,z3,z528,z32])],[(0,[z0,z416,z128,z1,z3,z4]),(0,[z40,z0,z1,z431,z3,z4]),(0,[z0,z1125,z1,z2,z3,z4]),(0,[z0,z1,z1126,z3,z4,z5]),(0,[z0,z1,z1127,z3,z4,z5]),(0,[z0,z1,z2,z3,z205,z719]),(0,[z0,z1,z181,z79,z4,z5])],[(0,[z0,z1,z1128,z3,z4,z5]),(0,[z0,z57,z1,z2,z3,z32]),(0,[z0,z1,z2,z1129,z4,z5]),(0,[z0,z1,z2,z3,z173,z1130]),(0,[z0,z1,z1105,z3,z4,z5])],[(0,[z0,z61,z2,z3,z4,z32]),(0,[z165,z1,z413,z3,z4,z5]),(0,[z0,z1,z853,z262,z3,z4]),(0,[z0,z1,z2,z23,z653,z5]),(0,[z0,z22,z488,z3,z4,z5]),(0,[z0,z1,z3,z1131,z4,z5]),(1,[z0,z1,z2,z558,z32]),(0,[z0,z1,z431,z3,z38,z4])],[(0,[z0,z1,z2,z3,z1132,z4]),(0,[z0,z1,z2,z3,z4,z1133]),(0,[z0,z1134,z2,z3,z4,z5])],[(0,[z1,z2,z1004,z43,z4,z5]),(0,[z0,z1,z3,z1135,z4,z5]),(0,[z0,z1,z2,z142,z87,z4]),(0,[z378,z22,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z101,z173]),(0,[z0,z46,z1,z29,z3,z4])]],
   [[(0,[z1090,z0,z305,z1,z2,z3]),(0,[z0,z1,z1136,z2,z3,z4]),(0,[z0,z1137,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z719]),(1,[z0,z1,z181,z3,z173]),(0,[z0,z1,z146,z4,z5,z36]),(0,[z1138,z0,z1,z2,z3,z5])],[(0,[z0,z1,z1139,z2,z3,z4]),(0,[z0,z1,z2,z3,z1140,z4]),(0,[z0,z14,z2,z3,z521,z5]),(0,[z0,z499,z1,z29,z3,z4]),(0,[z0,z1,z431,z3,z31,z4])],[(0,[z81,z339,z2,z3,z4,z5]),(0,[z128,z230,z1,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z1141]),(0,[z0,z51,z1,z437,z2,z3]),(0,[z890,z0,z1,z2,z3,z4]),(0,[z0,z1,z1142,z2,z4,z5]),(0,[z0,z114,z29,z2,z162,z4]),(0,[z0,z14,z1,z431,z3,z4]),(0,[z0,z37,z72,z1,z3,z55]),(0,[z0,z1,z95,z29,z3,z4])],[(0,[z0,z2,z3,z1143,z4,z5]),(0,[z0,z1,z1144,z2,z3,z4]),(0,[z0,z2,z3,z47,z888,z4]),(0,[z0,z1,z122,z3,z4,z244])],[(0,[z0,z1,z2,z3,z4,z1145]),(0,[z0,z22,z1,z362,z4,z5]),(0,[z0,z395,z109,z1,z2,z3]),(0,[z0,z1146,z1,z2,z3,z4])],[(0,[z0,z2,z3,z1147,z4,z5]),(0,[z0,z1,z431,z44,z3,z4]),(0,[z0,z1,z2,z3,z4,z164]),(0,[z0,z89,z1,z2,z3,z173]),(1,[z0,z1,z725,z4,z5]),(0,[z0,z46,z1,z3,z120,z4])],[(0,[z81,z671,z2,z3,z4,z5]),(0,[z85,z1,z29,z2,z3,z199]),(0,[z85,z0,z1,z122,z29,z3]),(0,[z0,z1,z2,z691,z3,z32]),(0,[z0,z1,z2,z3,z410,z32]),(0,[z1148,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z1149,z4]),(0,[z0,z1,z2,z3,z1150,z4]),(0,[z381,z45,z2,z133,z4,z5]),(0,[z1151,z0,z1,z2,z3,z4]),(0,[z0,z14,z1,z431,z2,z3]),(0,[z0,z1,z2,z3,z424,z32]),(0,[z0,z1,z2,z3,z713,z5])],[(0,[z0,z1,z2,z3,z1152,z4]),(1,[z1,z2,z3,z4,z737]),(0,[z0,z89,z1,z431,z3,z4]),(0,[z0,z1,z3,z191,z120,z5]),(0,[z0,z1,z186,z2,z3,z173])],[(0,[z0,z1,z2,z3,z5,z1153]),(0,[z0,z1,z1154,z2,z3,z4]),(0,[z0,z1,z284,z2,z4,z5]),(0,[z0,z1155,z1,z2,z3,z4]),(0,[z0,z1,z3,z1156,z4,z5]),(0,[z0,z1,z2,z3,z4,z285]),(0,[z0,z1,z1157,z2,z3,z4]),(0,[z0,z1,z122,z2,z3,z173])],[(0,[z0,z1,z2,z1158,z4,z5]),(0,[z0,z1,z431,z3,z4,z73]),(0,[z0,z46,z1,z145,z101,z4]),(0,[z0,z1,z29,z2,z3,z981]),(0,[z0,z1,z2,z3,z952,z4])],[(0,[z0,z1,z1159,z2,z3,z4]),(0,[z0,z22,z157,z13,z3,z5]),(0,[z0,z1,z263,z157,z2,z5]),(1,[z381,z45,z2,z4,z5]),(0,[z0,z1,z2,z804,z3,z55])],[(0,[z0,z228,z428,z1,z4,z5]),(0,[z0,z1,z2,z3,z4,z960]),(0,[z0,z1,z1160,z2,z4,z5]),(0,[z0,z1161,z1,z2,z3,z4]),(0,[z0,z22,z1,z2,z3,z173]),(0,[z0,z114,z510,z2,z4,z5]),(0,[z0,z51,z1,z3,z290,z4])],[(0,[z0,z1162,z1,z2,z3,z5]),(0,[z0,z1,z3,z191,z5,z36]),(0,[z0,z72,z1,z3,z316,z5]),(0,[z0,z1,z2,z469,z27,z4]),(0,[z0,z1,z1084,z3,z4,z32])],[(0,[z0,z1,z3,z1163,z4,z5]),(0,[z0,z1,z1164,z2,z3,z4]),(0,[z141,z0,z1,z2,z3,z32]),(0,[z0,z1,z146,z2,z4,z32])],[(0,[z0,z1,z2,z3,z4,z298]),(0,[z0,z1,z1165,z2,z3,z4]),(0,[z0,z235,z1,z2,z3,z32]),(0,[z0,z1,z2,z3,z55,z173]),(0,[z0,z1,z2,z3,z110,z173]),(0,[z0,z1,z2,z3,z27,z173]),(0,[z187,z0,z1,z401,z3,z4])]],
   [[(0,[z0,z1,z2,z3,z1166,z4]),(0,[z165,z0,z52,z3,z4,z5]),(0,[z0,z1,z2,z3,z1167,z5]),(0,[z85,z1,z2,z3,z773,z5]),(0,[z0,z1,z2,z3,z4,z1168]),(0,[z0,z522,z1,z145,z4,z5]),(0,[z0,z1169,z1,z2,z3,z4])],[(0,[z0,z1170,z2,z3,z4,z5]),(0,[z165,z0,z1,z2,z3,z932]),(0,[z0,z1,z29,z301,z3,z4]),(0,[z0,z194,z104,z2,z3,z5])],[(0,[z217,z52,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z1171]),(0,[z540,z0,z1,z145,z4,z5]),(0,[z0,z1,z29,z3,z78,z4])],[(0,[z0,z57,z1,z29,z2,z3]),(0,[z0,z1172,z2,z3,z4,z5]),(0,[z0,z1,z161,z3,z4,z32]),(0,[z0,z1,z2,z733,z4,z5]),(0,[z0,z1,z431,z3,z28,z32]),(0,[z0,z973,z1,z2,z3,z28]),(0,[z0,z1,z431,z3,z28,z4]),(0,[z0,z973,z1,z2,z3,z5])],[(0,[z160,z0,z1,z2,z3,z182]),(0,[z117,z233,z1,z2,z3,z4]),(0,[z0,z1,z431,z3,z24,z32])],[(0,[z1,z2,z1173,z3,z4,z5]),(0,[z0,z1174,z1,z2,z3,z4])],[(0,[z0,z71,z46,z2,z3,z4]),(0,[z85,z46,z1,z2,z3,z199]),(0,[z0,z14,z29,z2,z3,z185]),(0,[z0,z1175,z1,z2,z3,z4]),(0,[z222,z0,z1,z2,z3,z32])],[(0,[z0,z72,z1,z2,z558,z5]),(0,[z0,z1,z431,z142,z3,z4])],[(0,[z81,z0,z1,z431,z3,z4]),(0,[z0,z1176,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1177]),(0,[z0,z1,z2,z3,z1178,z4])],[(0,[z0,z1,z2,z1179,z3,z5]),(0,[z0,z1125,z305,z1,z2,z3]),(0,[z0,z1,z1180,z2,z3,z5]),(0,[z0,z14,z1,z122,z29,z3]),(0,[z0,z1181,z1,z2,z3,z4]),(0,[z0,z1,z1182,z3,z4,z5]),(0,[z0,z1,z1183,z431,z3,z4])],[(0,[z0,z1,z2,z3,z4,z1184]),(0,[z0,z51,z2,z83,z3,z4]),(0,[z0,z51,z1,z161,z3,z4]),(0,[z0,z152,z1,z161,z3,z4]),(0,[z1185,z0,z1,z2,z3,z4]),(0,[z0,z72,z1,z2,z3,z303]),(0,[z0,z1,z3,z55,z120,z32]),(0,[z0,z933,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z1186,z4]),(0,[z1187,z1,z2,z3,z4,z5])],[(0,[z0,z230,z1,z2,z3,z173]),(0,[z0,z1,z145,z626,z4,z5])],[(0,[z0,z1188,z1,z2,z3,z4]),(0,[z1,z2,z3,z132,z366,z4]),(0,[z0,z1,z2,z3,z1189,z4]),(0,[z0,z1,z2,z3,z24,z368]),(0,[z0,z1,z223,z2,z3,z4]),(0,[z0,z1,z431,z3,z5,z173])],[(0,[z0,z1,z2,z1004,z4,z5]),(0,[z0,z1,z2,z3,z353,z32]),(0,[z0,z1,z1190,z2,z3,z4]),(0,[z0,z151,z1,z2,z3,z173])],[(0,[z0,z1,z2,z3,z1191,z5]),(0,[z0,z230,z1,z431,z3,z4]),(0,[z378,z12,z1,z3,z4,z5]),(0,[z0,z118,z1,z2,z3,z32]),(0,[z0,z1,z2,z3,z4,z1192]),(0,[z0,z1,z2,z3,z38,z221])]],
   [[(0,[z0,z1,z1193,z2,z3,z4]),(0,[z1194,z0,z1,z2,z3,z173]),(0,[z0,z1,z2,z3,z38,z32])],[(0,[z0,z1195,z1,z2,z3,z4]),(0,[z0,z1,z1196,z3,z4,z5]),(0,[z112,z0,z1,z2,z3,z173]),(0,[z0,z1,z161,z3,z763,z4]),(0,[z0,z1,z3,z55,z681,z5]),(0,[z0,z1,z2,z142,z4,z143])],[(0,[z0,z1197,z1,z2,z3,z4]),(0,[z42,z1,z262,z43,z4,z5]),(0,[z62,z56,z1,z2,z3,z4]),(0,[z0,z472,z1,z595,z3,z5]),(0,[z0,z1,z2,z3,z4,z1198]),(0,[z0,z1,z2,z3,z561,z32]),(0,[z1199,z1,z2,z3,z4,z5]),(0,[z222,z0,z1,z3,z18,z32])],[(0,[z0,z1,z431,z3,z4,z180])],[(0,[z0,z228,z1,z3,z4,z5]),(0,[z0,z57,z1,z2,z3,z807]),(0,[z0,z1200,z1,z2,z3,z5]),(0,[z112,z0,z1,z431,z3,z32]),(0,[z112,z0,z1,z431,z3,z4]),(0,[z0,z1,z2,z3,z4,z1201]),(0,[z1,z2,z3,z461,z366,z5]),(0,[z0,z791,z472,z1,z2,z3]),(0,[z0,z1202,z1,z2,z3,z5])],[(0,[z0,z276,z61,z2,z4,z5]),(0,[z0,z14,z1,z2,z3,z422])],[(0,[z0,z1203,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z608,z32]),(0,[z165,z0,z1,z2,z3,z173]),(0,[z0,z1,z2,z1204,z4,z5])],[(0,[z0,z1,z2,z3,z4,z1205]),(0,[z111,z0,z1,z38,z316,z5])],[(0,[z381,z1,z595,z3,z4,z5])],[(0,[z0,z1,z2,z1206,z4,z5]),(0,[z0,z1207,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1208]),(0,[z165,z0,z1,z431,z3,z4]),(0,[z0,z1,z2,z3,z355,z32]),(0,[z0,z1209,z1,z2,z3,z4]),(0,[z0,z37,z1,z2,z3,z4])],[(0,[z217,z51,z1,z93,z3,z4]),(0,[z85,z0,z1,z2,z3,z285]),(0,[z0,z1,z145,z506,z4,z5]),(0,[z0,z1,z2,z3,z1210,z5]),(0,[z0,z51,z1,z2,z3,z373]),(0,[z0,z1,z1105,z3,z4,z221])],[(0,[z81,z2,z98,z3,z4,z5]),(0,[z0,z71,z2,z3,z355,z5]),(0,[z530,z0,z1,z2,z3,z32]),(0,[z0,z1,z3,z18,z36,z32])],[(0,[z42,z1,z259,z43,z4,z5]),(0,[z0,z1,z2,z3,z456,z32]),(0,[z0,z1,z2,z3,z4,z1211])],[(0,[z0,z1,z2,z1212,z4,z5]),(0,[z0,z1,z2,z3,z4,z1213]),(0,[z0,z1,z431,z162,z3,z4]),(0,[z0,z1,z95,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z854]),(0,[z0,z1134,z2,z3,z4,z32])],[(0,[z0,z1,z181,z3,z4,z298]),(0,[z0,z242,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z1214]),(0,[z0,z1,z2,z3,z1215,z4]),(0,[z0,z1,z95,z3,z4,z17])],[(0,[z0,z218,z1,z276,z2,z4]),(0,[z0,z1,z2,z3,z1216,z5]),(0,[z0,z1,z406,z29,z3,z4]),(0,[z0,z1,z29,z3,z4,z368]),(0,[z0,z442,z1,z2,z3,z32]),(0,[z0,z1,z2,z142,z74,z143])]],
   [[(0,[z0,z194,z97,z2,z3,z32]),(0,[z0,z1,z145,z3,z36,z32]),(0,[z0,z1,z2,z3,z1217,z4]),(0,[z0,z1,z29,z550,z3,z4]),(0,[z0,z1,z29,z3,z4,z528])],[(0,[z0,z305,z1,z276,z2,z5]),(0,[z0,z1,z2,z3,z5,z1218]),(0,[z0,z242,z1,z29,z2,z3]),(0,[z0,z51,z1,z2,z3,z191]),(0,[z0,z1,z3,z18,z24,z32])],[(0,[z0,z45,z1,z2,z3,z173]),(0,[z0,z1,z3,z1219,z4,z5]),(0,[z0,z1,z29,z181,z3,z4]),(0,[z0,z1,z122,z3,z4,z173])],[(0,[z112,z544,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z786,z32]),(1,[z0,z2,z3,z888,z4]),(0,[z0,z37,z1,z145,z3,z4]),(0,[z1220,z1,z2,z3,z4,z5])],[(0,[z0,z850,z1,z2,z3,z584])],[(0,[z0,z1,z1221,z3,z4,z5]),(0,[z0,z479,z325,z1,z2,z4]),(0,[z0,z1222,z1,z2,z3,z4]),(0,[z0,z1,z3,z1223,z4,z5])],[(0,[z0,z1,z2,z3,z4,z1224]),(0,[z0,z1,z2,z3,z28,z32])],[(0,[z1,z887,z93,z3,z4,z5]),(0,[z0,z1,z276,z29,z2,z4])],[(0,[z0,z1,z284,z2,z4,z32]),(0,[z0,z1,z262,z3,z355,z5]),(0,[z0,z1225,z1,z2,z3,z4]),(0,[z0,z1,z155,z181,z4,z77])],[(0,[z0,z229,z325,z1,z2,z3]),(0,[z1,z2,z3,z1004,z4,z5]),(0,[z170,z0,z2,z83,z3,z4]),(0,[z0,z1,z431,z3,z43,z4]),(0,[z1073,z0,z109,z1,z2,z3]),(0,[z381,z1,z2,z3,z132,z4]),(0,[z0,z152,z472,z1,z2,z3]),(0,[z0,z51,z472,z1,z2,z3]),(0,[z0,z14,z1,z2,z3,z164]),(0,[z0,z1,z431,z3,z120,z4])],[(0,[z0,z1,z2,z3,z1226,z5]),(0,[z0,z1,z2,z3,z4,z1227])],[(0,[z0,z1228,z1,z2,z3,z4]),(0,[z519,z0,z1,z2,z3,z32]),(0,[z0,z45,z595,z133,z4,z5])],[(0,[z0,z1,z1229,z2,z3,z5]),(0,[z0,z1,z1230,z3,z4,z5]),(0,[z0,z1231,z1,z2,z3,z4]),(0,[z0,z1,z2,z1232,z4,z5]),(0,[z0,z1,z2,z3,z4,z1233]),(0,[z0,z1234,z1,z2,z3,z5]),(0,[z0,z1235,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z1236,z5]),(0,[z0,z1,z146,z2,z4,z350]),(0,[z0,z1,z431,z3,z4,z216])],[(0,[z0,z1,z2,z3,z4,z1237]),(0,[z0,z1,z155,z181,z424,z5]),(0,[z0,z1,z3,z316,z5,z32]),(0,[z160,z106,z1,z2,z3,z4])],[(0,[z0,z1238,z1,z2,z3,z5]),(0,[z81,z57,z226,z2,z3,z5]),(0,[z0,z46,z1,z276,z2,z4]),(0,[z0,z1,z2,z3,z234,z32]),(0,[z0,z1,z145,z2,z424,z5]),(0,[z0,z1,z2,z3,z558,z32]),(1,[z0,z1,z431,z3,z24])],[(0,[z0,z1239,z1,z2,z3,z5]),(0,[z0,z1240,z1,z2,z3,z4]),(0,[z0,z1,z1241,z2,z4,z5]),(0,[z62,z1,z2,z3,z4,z737]),(0,[z0,z1242,z1,z2,z3,z4]),(0,[z111,z0,z1,z145,z29,z4]),(0,[z0,z1,z145,z3,z5,z173]),(0,[z0,z1,z2,z3,z1243,z4]),(0,[z0,z138,z1,z29,z3,z110])]],
   [[(0,[z0,z1,z2,z3,z298,z932])],[(0,[z0,z1244,z1,z2,z4,z5]),(0,[z170,z0,z1,z262,z3,z4]),(0,[z0,z1,z2,z3,z4,z1245]),(0,[z0,z1,z3,z55,z5,z173]),(0,[z0,z1,z65,z2,z469,z4])],[(0,[z0,z1,z2,z3,z203,z4]),(0,[z0,z1,z259,z3,z355,z5]),(0,[z378,z109,z1,z2,z3,z5]),(0,[z0,z973,z1,z2,z3,z32]),(0,[z0,z973,z1,z2,z3,z4])],[(0,[z0,z1,z1246,z3,z4,z5]),(0,[z0,z1,z3,z1247,z4,z5]),(0,[z0,z1,z2,z3,z4,z1248]),(0,[z0,z1,z2,z257,z3,z32]),(0,[z0,z46,z1,z122,z3,z36]),(1,[z0,z1,z122,z3,z173]),(0,[z0,z1249,z1,z2,z3,z4])],[(0,[z0,z1250,z1,z3,z4,z5]),(0,[z0,z1251,z1,z2,z4,z5]),(0,[z112,z308,z1,z2,z3,z32]),(0,[z0,z1,z2,z3,z676,z32])],[(0,[z0,z1,z2,z3,z5,z1252]),(0,[z1253,z0,z1,z2,z3,z4]),(0,[z0,z1,z1105,z2,z3,z4]),(0,[z0,z1,z2,z38,z24,z32])],[(0,[z0,z1,z2,z3,z5,z1254]),(0,[z0,z1,z437,z2,z3,z5]),(0,[z536,z0,z1,z2,z3,z32]),(0,[z0,z419,z1,z2,z3,z88]),(0,[z0,z1,z1255,z2,z3,z4])],[(0,[z0,z1,z223,z3,z4,z36])],[(0,[z111,z0,z1,z2,z38,z5]),(0,[z0,z1,z2,z755,z4,z5]),(0,[z0,z1,z1182,z3,z4,z32])],[(0,[z0,z1256,z1,z2,z4,z5]),(0,[z0,z12,z574,z3,z4,z5]),(0,[z0,z1257,z1,z595,z3,z4]),(0,[z0,z97,z2,z3,z4,z136]),(0,[z0,z1,z2,z3,z5,z1258]),(0,[z0,z72,z1,z3,z191,z5]),(0,[z111,z0,z1,z2,z38,z17])],[(0,[z0,z1,z1259,z3,z4,z5]),(0,[z0,z1,z2,z3,z1260,z4]),(0,[z1187,z1,z2,z3,z4,z32]),(0,[z139,z0,z1,z2,z309,z4])],[(0,[z0,z228,z416,z1,z3,z4]),(0,[z0,z1,z145,z460,z4,z5]),(0,[z0,z46,z1,z53,z3,z4]),(0,[z0,z1261,z1,z2,z3,z5])],[(0,[z0,z51,z1,z2,z3,z537]),(0,[z0,z1,z29,z401,z3,z4]),(0,[z0,z1,z2,z3,z4,z1262])],[(0,[z0,z1,z2,z1263,z4,z5]),(0,[z0,z194,z1,z2,z3,z368]),(1,[z0,z1,z431,z3,z38])],[(0,[z0,z1264,z1,z2,z3,z4]),(0,[z42,z2,z83,z43,z4,z5]),(0,[z0,z2,z3,z1265,z4,z5]),(0,[z0,z1,z181,z520,z4,z5]),(0,[z0,z1,z2,z3,z4,z1266])],[(0,[z0,z239,z1,z2,z3,z32]),(0,[z0,z1,z122,z431,z3,z4]),(0,[z0,z1,z2,z55,z558,z32])]],
   [[(0,[z0,z1,z122,z299,z3,z5]),(0,[z0,z1,z2,z3,z4,z1267]),(0,[z0,z1,z3,z120,z4,z350]),(0,[z0,z1,z2,z69,z27,z4])],[(0,[z81,z128,z1,z3,z4,z5]),(0,[z0,z46,z428,z1,z2,z4]),(0,[z0,z1,z2,z3,z4,z896]),(0,[z1268,z1,z2,z3,z4,z5]),(0,[z1269,z0,z1,z2,z3,z4]),(0,[z0,z1,z431,z3,z36,z32]),(0,[z0,z46,z1,z29,z3,z173])],[(0,[z0,z22,z1,z431,z3,z4]),(0,[z0,z1270,z1,z2,z3,z5]),(0,[z0,z1,z2,z625,z3,z173])],[(0,[z0,z325,z128,z1,z3,z4]),(0,[z0,z228,z1,z3,z4,z32]),(0,[z0,z1,z2,z3,z205,z1271]),(0,[z0,z1272,z1,z2,z3,z4])],[(0,[z0,z52,z284,z2,z4,z5]),(0,[z0,z1,z1273,z2,z3,z4]),(0,[z0,z12,z41,z29,z3,z4]),(0,[z0,z1,z431,z1274,z3,z4])],[(0,[z0,z479,z228,z1,z4,z5]),(0,[z0,z1,z2,z3,z4,z869]),(0,[z0,z194,z2,z3,z31,z5]),(0,[z0,z1,z145,z29,z3,z4])],[(0,[z0,z1275,z1,z3,z4,z5]),(0,[z62,z0,z1,z2,z3,z182]),(0,[z0,z46,z1,z345,z3,z4]),(0,[z0,z1,z3,z38,z316,z32])],[(0,[z0,z1,z2,z3,z4,z1276]),(0,[z1277,z1,z2,z3,z4,z5]),(0,[z0,z1117,z1,z2,z3,z5])],[(0,[z0,z479,z46,z1,z2,z4]),(0,[z0,z1,z2,z3,z4,z1278]),(0,[z141,z0,z1,z262,z3,z5]),(0,[z0,z1,z2,z3,z1279,z4]),(0,[z0,z1,z431,z3,z135,z4]),(0,[z0,z1,z29,z555,z3,z4]),(0,[z0,z1,z29,z2,z3,z424])],[(0,[z0,z1,z1280,z2,z3,z4]),(0,[z0,z1,z2,z1281,z4,z5]),(0,[z0,z1282,z1,z2,z3,z4]),(0,[z0,z46,z1,z39,z3,z4])],[(0,[z0,z1,z2,z3,z1283,z5]),(0,[z321,z0,z194,z1,z2,z3]),(0,[z0,z1,z2,z3,z36,z368]),(0,[z0,z1,z1105,z23,z3,z4])],[(0,[z0,z46,z1,z157,z2,z3]),(0,[z0,z1,z2,z3,z888,z4]),(0,[z0,z1,z2,z3,z303,z32]),(0,[z0,z1,z2,z3,z4,z1284])],[(0,[z0,z1,z2,z3,z4,z1285]),(0,[z0,z46,z194,z2,z3,z135]),(0,[z0,z1,z29,z443,z3,z4]),(0,[z0,z46,z1,z401,z3,z4]),(0,[z0,z1,z95,z3,z4,z32])],[(0,[z0,z242,z1,z2,z3,z32]),(0,[z51,z1,z2,z260,z3,z4]),(0,[z0,z414,z2,z3,z4,z136]),(0,[z0,z72,z1,z145,z24,z5])],[(0,[z0,z1,z431,z3,z4,z5]),(0,[z0,z524,z1,z29,z3,z4])],[(0,[z0,z821,z1,z2,z3,z4]),(0,[z0,z1,z284,z341,z2,z4]),(0,[z0,z46,z1,z467,z3,z4]),(0,[z0,z46,z1,z2,z3,z1065])]],
   [[(0,[z0,z1,z2,z3,z4,z1286]),(0,[z0,z1,z1287,z2,z3,z4]),(0,[z0,z1,z401,z142,z3,z4])],[(0,[z0,z229,z128,z1,z3,z5]),(0,[z112,z1,z2,z3,z113,z285]),(0,[z1288,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z1289,z4]),(0,[z0,z1,z492,z2,z3,z110]),(0,[z0,z1,z1290,z3,z4,z5])],[(0,[z0,z1,z2,z598,z24,z32])],[(0,[z0,z1,z2,z3,z1291,z5]),(0,[z0,z1,z3,z739,z5,z36]),(0,[z0,z1,z146,z29,z55,z4])],[(0,[z568,z0,z1,z2,z3,z32]),(0,[z0,z1,z2,z3,z180,z173]),(0,[z1,z2,z3,z4,z5,z1292]),(0,[z0,z89,z1,z2,z3,z210]),(0,[z0,z1,z29,z3,z110,z102])],[(0,[z0,z1,z1293,z2,z3,z4]),(0,[z0,z1,z2,z3,z1294,z4])],[(0,[z0,z1295,z1,z2,z3,z4]),(0,[z1,z2,z3,z4,z737,z5]),(0,[z0,z1,z3,z729,z4,z5]),(0,[z0,z2,z3,z1296,z4,z5])],[(0,[z26,z0,z1,z2,z404,z4]),(0,[z62,z0,z1,z2,z3,z173]),(0,[z0,z1,z363,z29,z3,z4]),(0,[z0,z46,z1,z2,z3,z424]),(0,[z222,z0,z1,z2,z3,z173]),(0,[z0,z1,z1297,z431,z3,z4])],[(0,[z0,z1,z263,z29,z2,z4]),(0,[z0,z1,z29,z2,z3,z400]),(0,[z0,z1,z29,z2,z3,z994]),(0,[z0,z1,z2,z3,z143,z173])],[(0,[z0,z1,z2,z3,z1298,z4]),(0,[z0,z46,z1,z503,z3,z4]),(0,[z395,z1,z2,z260,z3,z4]),(0,[z0,z46,z1,z595,z3,z4]),(0,[z0,z1,z29,z3,z192,z4]),(0,[z0,z46,z1299,z1,z2,z3]),(0,[z1300,z0,z1,z2,z3,z4])],[(0,[z0,z1,z29,z2,z3,z355]),(0,[z0,z349,z1,z2,z3,z32]),(0,[z0,z1,z2,z3,z4,z1301]),(0,[z0,z1,z2,z1232,z4,z32])],[(0,[z0,z1,z2,z3,z1302,z5]),(0,[z0,z1,z276,z2,z4,z5]),(0,[z112,z0,z1,z431,z2,z3]),(0,[z0,z270,z369,z2,z3,z4])],[(0,[z251,z0,z1,z2,z3,z32]),(0,[z0,z1,z284,z437,z2,z5]),(0,[z0,z1,z1303,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z1304]),(0,[z0,z72,z1,z3,z739,z5]),(0,[z905,z0,z1,z2,z3,z5]),(0,[z0,z296,z334,z2,z3,z4]),(0,[z0,z51,z1,z1305,z3,z4])],[(0,[z0,z1,z2,z3,z5,z1306]),(0,[z0,z1,z2,z3,z4,z1307]),(0,[z0,z1,z2,z3,z5,z932]),(0,[z0,z1,z2,z3,z4,z1308]),(0,[z0,z472,z1,z2,z3,z5]),(0,[z894,z0,z472,z1,z2,z3])],[(0,[z0,z1,z2,z3,z27,z210])]],
   [[(0,[z0,z1,z2,z1309,z4,z5]),(0,[z0,z1,z431,z1310,z3,z4])],[(1,[z81,z128,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z182]),(0,[z0,z472,z1,z29,z2,z3]),(0,[z571,z0,z1,z29,z3,z4]),(0,[z0,z1,z863,z2,z3,z4]),(0,[z0,z51,z1,z2,z3,z80])],[(1,[z0,z2,z3,z728,z5]),(0,[z0,z1,z2,z3,z1049,z5]),(0,[z0,z1,z647,z29,z3,z4]),(0,[z0,z1,z2,z3,z38,z173]),(0,[z0,z1,z1305,z3,z4,z5])],[(0,[z0,z71,z2,z3,z203,z4]),(0,[z112,z1,z2,z3,z5,z149]),(0,[z0,z1,z431,z3,z4,z368])],[(1,[z0,z1,z2,z3,z724]),(0,[z0,z1,z2,z3,z36,z32]),(1,[z0,z1,z2,z3,z173]),(0,[z0,z1,z146,z120,z4,z5])],[(0,[z0,z1,z1311,z3,z4,z5]),(0,[z0,z1,z437,z2,z3,z32]),(0,[z112,z46,z1,z2,z3,z113]),(0,[z0,z109,z1,z263,z2,z5]),(0,[z0,z1,z3,z55,z36,z32])],[(0,[z0,z46,z57,z1,z2,z3]),(0,[z450,z0,z1,z2,z3,z32]),(0,[z0,z1,z145,z101,z4,z5]),(0,[z0,z1,z431,z181,z3,z4])],[(0,[z0,z109,z1,z2,z3,z5]),(0,[z0,z51,z1,z145,z101,z4]),(0,[z0,z1,z2,z3,z101,z719]),(1,[z0,z1,z431,z3,z4]),(0,[z0,z1,z29,z3,z316,z4]),(0,[z111,z0,z1,z2,z38,z32])],[(0,[z0,z45,z1,z431,z3,z4]),(0,[z1,z2,z3,z1312,z4,z5]),(1,[z0,z1,z431,z3,z36])],[(0,[z0,z1,z30,z2,z3,z173]),(0,[z0,z1,z2,z3,z154,z32]),(0,[z0,z46,z1,z2,z3,z400]),(0,[z0,z1,z2,z558,z4,z5]),(1,[z0,z1,z29,z3,z191]),(0,[z0,z1,z2,z3,z78,z32]),(0,[z0,z1,z2,z3,z24,z221])],[(0,[z62,z1,z2,z3,z4,z73]),(0,[z0,z109,z1,z29,z2,z3]),(0,[z0,z109,z1,z362,z2,z5]),(0,[z200,z0,z414,z2,z3,z4]),(0,[z0,z1,z2,z3,z24,z32])],[(0,[z0,z1,z2,z3,z4,z1313]),(0,[z0,z1,z2,z3,z4,z1314]),(0,[z0,z46,z1,z2,z3,z355]),(0,[z824,z141,z0,z1,z2,z3]),(0,[z0,z1,z1315,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z1316]),(0,[z0,z1,z3,z18,z4,z5]),(0,[z0,z37,z1,z2,z3,z173]),(0,[z0,z1,z2,z3,z1317,z173]),(0,[z407,z1,z2,z3,z4,z149])],[(0,[z217,z258,z1,z3,z4,z5]),(0,[z0,z1,z2,z1318,z4,z5]),(0,[z170,z42,z1,z2,z43,z4]),(0,[z381,z1,z161,z3,z4,z5])],[(0,[z0,z1,z2,z3,z1319,z4]),(0,[z0,z46,z22,z13,z3,z4]),(1,[z0,z194,z1,z431,z3]),(0,[z0,z1,z295,z29,z3,z4]),(0,[z0,z2,z3,z1265,z4,z32])],[(0,[z0,z1320,z1,z2,z3,z5]),(0,[z112,z0,z1,z122,z29,z3]),(0,[z1321,z0,z1,z3,z4,z5]),(0,[z0,z1,z2,z3,z171,z32]),(1,[z0,z1,z145,z3,z173]),(0,[z35,z0,z1,z2,z3,z32]),(0,[z0,z37,z1,z431,z3,z4])],[(0,[z0,z416,z57,z1,z2,z3]),(0,[z0,z1,z2,z3,z1322,z5]),(0,[z0,z168,z2,z3,z47,z4]),(0,[z1,z2,z3,z4,z5,z1323])]],
   [[(0,[z42,z71,z2,z3,z4,z5]),(0,[z0,z1,z262,z3,z203,z4]),(0,[z0,z1,z155,z403,z4,z5]),(0,[z0,z1,z29,z706,z3,z4])],[(0,[z0,z109,z22,z13,z3,z5]),(0,[z378,z46,z1,z2,z3,z4]),(0,[z0,z1,z29,z2,z558,z4]),(0,[z0,z46,z1,z29,z3,z110])],[(0,[z0,z1,z2,z3,z4,z1324]),(0,[z0,z1325,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z1326,z5]),(0,[z0,z1,z2,z3,z4,z1327]),(0,[z0,z46,z1,z470,z3,z4]),(0,[z0,z1,z2,z3,z332,z4])],[(0,[z85,z51,z1,z2,z3,z199]),(0,[z1,z286,z2,z260,z3,z4]),(0,[z0,z1,z2,z3,z5,z724]),(0,[z0,z1328,z1,z2,z3,z5]),(0,[z0,z1,z1329,z2,z3,z4]),(0,[z0,z1,z2,z3,z5,z173])],[(0,[z0,z428,z1,z29,z2,z4]),(0,[z0,z57,z51,z1,z2,z3]),(0,[z0,z194,z2,z3,z31,z32]),(0,[z0,z1,z29,z181,z3,z173]),(0,[z0,z1,z29,z3,z191,z5])],[(0,[z0,z22,z459,z3,z4,z5])],[(0,[z0,z1,z2,z3,z5,z749]),(0,[z1052,z0,z1,z262,z3,z4]),(0,[z0,z1330,z2,z3,z4,z5]),(0,[z0,z1331,z1,z2,z3,z4]),(0,[z0,z1332,z1,z2,z3,z4]),(0,[z26,z0,z1,z2,z3,z173]),(0,[z0,z138,z1,z431,z3,z4])],[(0,[z108,z1,z358,z2,z3,z4]),(0,[z0,z46,z1,z3,z316,z4]),(0,[z0,z1,z2,z3,z271,z32])],[(0,[z0,z1,z3,z4,z5,z1333]),(0,[z0,z1,z1334,z2,z3,z5]),(0,[z0,z1,z2,z3,z1085,z4]),(0,[z0,z464,z434,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1335])],[(0,[z321,z0,z1,z2,z3,z303]),(0,[z26,z0,z1,z431,z3,z4])],[(0,[z0,z1,z259,z3,z203,z4]),(0,[z0,z1336,z1,z2,z3,z4]),(0,[z0,z1,z3,z191,z316,z5])],[(0,[z0,z879,z128,z1,z3,z4]),(0,[z0,z197,z1,z3,z316,z5])],[(0,[z0,z1,z437,z29,z2,z3]),(0,[z0,z114,z1,z595,z4,z5]),(0,[z0,z1,z29,z3,z495,z4]),(0,[z0,z1,z1337,z3,z4,z5])],[],[(0,[z0,z1338,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z1339]),(0,[z112,z0,z1,z2,z3,z15]),(0,[z308,z1,z2,z3,z4,z180]),(0,[z0,z1015,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z192,z32])],[(0,[z605,z0,z45,z2,z4,z5]),(0,[z0,z1,z2,z3,z4,z1340]),(0,[z0,z45,z161,z133,z4,z5]),(0,[z0,z46,z72,z1,z3,z55]),(0,[z0,z1,z1341,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z20,z424])],[(0,[z0,z52,z437,z2,z3,z5]),(0,[z378,z0,z22,z3,z4,z5]),(0,[z0,z1,z2,z3,z1342,z5]),(0,[z0,z1,z2,z3,z1343,z4]),(0,[z0,z1,z29,z3,z4,z592]),(0,[z0,z46,z1,z2,z558,z4]),(0,[z0,z1,z3,z38,z18,z32])],[(0,[z0,z1,z1344,z3,z4,z5]),(0,[z0,z1,z2,z3,z384,z32]),(0,[z0,z1,z2,z3,z244,z32])],[(0,[z0,z1,z2,z3,z4,z1345]),(0,[z0,z1,z2,z3,z291,z32]),(0,[z141,z42,z1,z2,z43,z5]),(0,[z141,z0,z2,z83,z3,z5]),(0,[z0,z1,z362,z157,z2,z5]),(0,[z0,z1,z2,z3,z461,z5])],[(0,[z0,z1346,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z1347,z32])],[(0,[z81,z228,z226,z3,z4,z5]),(0,[z0,z1257,z1,z2,z3,z4]),(0,[z0,z197,z1,z2,z558,z5]),(0,[z0,z1,z146,z2,z55,z32])],[(1,[z81,z479,z2,z4,z5]),(0,[z141,z0,z51,z1,z2,z3]),(0,[z0,z1,z1348,z3,z4,z5]),(0,[z0,z1,z2,z3,z1349,z5]),(0,[z0,z1,z2,z23,z410,z5]),(0,[z0,z1,z2,z3,z4,z368]),(0,[z0,z2,z3,z1296,z4,z32])],[(0,[z0,z1,z2,z3,z4,z1350]),(0,[z170,z141,z0,z1,z2,z3]),(0,[z0,z1,z431,z3,z4,z24]),(0,[z0,z51,z973,z1,z2,z3])],[(0,[z0,z1,z2,z3,z1351,z4]),(0,[z1352,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z1353]),(0,[z0,z51,z1,z284,z2,z4]),(0,[z0,z1,z2,z3,z4,z1354]),(0,[z0,z1,z434,z2,z3,z173])],[(0,[z0,z1,z2,z1355,z4,z5]),(0,[z0,z1,z2,z3,z1356,z5]),(0,[z0,z1,z2,z3,z1357,z5]),(0,[z0,z1,z2,z3,z1358,z4]),(0,[z0,z1,z2,z3,z4,z1359])],[(0,[z0,z1,z276,z2,z4,z32]),(0,[z0,z114,z2,z162,z4,z5]),(0,[z0,z1,z1360,z3,z4,z5]),(0,[z0,z1,z431,z3,z1361,z4])],[(0,[z1,z29,z2,z260,z3,z4]),(0,[z0,z1,z2,z3,z4,z1362]),(0,[z0,z1,z1363,z3,z4,z5]),(0,[z0,z2,z3,z135,z728,z5]),(0,[z0,z197,z1,z2,z3,z377]),(0,[z0,z1,z1303,z3,z4,z32])],[(0,[z0,z1,z29,z75,z3,z4]),(0,[z0,z1,z2,z3,z4,z1364]),(0,[z0,z416,z428,z1,z2,z4]),(0,[z0,z1,z2,z3,z4,z1365]),(0,[z109,z1,z2,z260,z3,z5]),(0,[z0,z472,z1,z2,z3,z32]),(0,[z0,z1,z3,z725,z4,z5]),(0,[z116,z0,z1,z2,z3,z32])],[(0,[z0,z1366,z1,z2,z3,z5]),(0,[z0,z1,z717,z595,z3,z4])],[(0,[z0,z46,z1,z259,z3,z4])]],
   [[(0,[z0,z1,z2,z3,z1367,z4]),(0,[z0,z1,z2,z1368,z3,z4]),(0,[z0,z72,z1,z492,z3,z55]),(0,[z0,z197,z973,z1,z2,z3])],[(0,[z0,z1,z1369,z2,z4,z5]),(0,[z1,z1370,z2,z3,z4,z5]),(0,[z0,z1,z2,z313,z24,z5]),(0,[z321,z0,z1,z2,z3,z24]),(0,[z0,z1,z2,z3,z173,z102]),(0,[z26,z0,z1,z2,z125,z4])],[(0,[z0,z51,z128,z1,z3,z4]),(1,[z0,z1,z2,z3,z932]),(0,[z112,z0,z1,z2,z3,z285]),(0,[z0,z1,z2,z162,z3,z173]),(0,[z0,z1,z181,z3,z5,z173])],[(0,[z0,z1,z2,z3,z1371,z5]),(0,[z0,z494,z1,z2,z3,z4]),(0,[z0,z1,z29,z2,z3,z1322])],[(0,[z0,z1,z2,z3,z232,z32]),(0,[z0,z12,z1,z362,z4,z5]),(0,[z0,z46,z114,z2,z162,z4]),(0,[z0,z14,z2,z3,z185,z32])],[(0,[z0,z1,z263,z286,z2,z4]),(0,[z0,z1,z2,z3,z1372,z5]),(0,[z0,z1,z145,z29,z181,z4]),(0,[z0,z1,z145,z101,z4,z32])],[(0,[z0,z1,z29,z2,z3,z4]),(0,[z1,z30,z887,z3,z4,z5]),(0,[z0,z109,z1,z2,z3,z32]),(0,[z0,z1,z2,z3,z1373,z5])],[(0,[z0,z1374,z1,z2,z3,z4]),(0,[z0,z218,z1,z2,z3,z4]),(0,[z42,z51,z1,z2,z43,z4]),(0,[z0,z2,z83,z3,z355,z5]),(0,[z0,z1,z2,z3,z173,z136]),(0,[z0,z1,z401,z3,z4,z5]),(0,[z0,z1,z145,z29,z3,z173]),(0,[z0,z1,z181,z3,z1085,z4]),(0,[z0,z72,z1,z29,z3,z55])],[(0,[z0,z1,z2,z3,z4,z1375]),(0,[z85,z1,z2,z3,z199,z422]),(0,[z112,z1,z29,z2,z3,z113]),(0,[z0,z1,z1376,z3,z4,z5]),(0,[z0,z1,z431,z2,z3,z36]),(0,[z148,z0,z1,z2,z3,z32])],[(0,[z0,z305,z1,z2,z3,z5]),(0,[z378,z1,z286,z2,z3,z4]),(0,[z0,z1,z2,z13,z3,z173]),(0,[z0,z194,z1,z2,z3,z221]),(0,[z0,z72,z1,z3,z55,z5]),(0,[z308,z0,z1,z431,z3,z4])],[(0,[z42,z71,z1,z2,z4,z5]),(0,[z0,z1,z1377,z3,z4,z5]),(0,[z0,z1,z2,z3,z311,z32]),(0,[z0,z194,z1,z2,z3,z32]),(0,[z0,z34,z1,z2,z3,z400]),(0,[z0,z1,z29,z2,z3,z74]),(0,[z0,z1,z3,z18,z4,z32])],[(0,[z0,z1,z1378,z3,z4,z5]),(0,[z0,z1,z431,z93,z3,z4]),(0,[z0,z1,z2,z3,z1379,z5]),(0,[z0,z37,z1,z2,z3,z110])],[(0,[z0,z1,z2,z3,z1380,z5]),(0,[z0,z305,z1,z29,z2,z3]),(0,[z131,z0,z1,z262,z4,z5]),(0,[z0,z1381,z1,z2,z3,z5]),(0,[z378,z1,z263,z2,z4,z5]),(0,[z0,z194,z2,z3,z135,z5]),(0,[z0,z1,z562,z29,z3,z4]),(0,[z0,z1,z145,z725,z4,z5]),(0,[z0,z1,z145,z29,z4,z24]),(0,[z533,z0,z1,z2,z3,z173])],[(0,[z0,z228,z1,z3,z4,z875]),(0,[z0,z228,z51,z1,z3,z4]),(0,[z0,z1,z1382,z2,z3,z4]),(0,[z0,z1,z1383,z3,z4,z5]),(0,[z0,z1,z2,z3,z1347,z38]),(0,[z0,z1,z431,z3,z125,z4])],[(0,[z0,z1,z2,z3,z43,z173]),(0,[z0,z1,z2,z3,z1384,z5]),(0,[z62,z0,z1,z431,z3,z4]),(0,[z1385,z0,z1,z2,z3,z173])],[(0,[z0,z1,z2,z1386,z4,z5]),(0,[z381,z45,z2,z3,z4,z5])]],
   [[(0,[z42,z1,z2,z489,z4,z5]),(0,[z0,z14,z685,z2,z3,z5]),(0,[z0,z1,z595,z3,z132,z4]),(0,[z0,z1,z2,z3,z1387,z5]),(0,[z0,z1,z2,z3,z400,z5]),(0,[z321,z0,z1,z2,z3,z38]),(0,[z0,z72,z1,z146,z4,z5]),(0,[z0,z1,z1388,z2,z3,z4])],[(0,[z141,z0,z1,z2,z3,z203]),(0,[z85,z1,z2,z3,z623,z5]),(0,[z381,z0,z45,z2,z4,z5]),(0,[z0,z1,z155,z2,z424,z5]),(0,[z0,z1,z431,z2,z3,z24])],[(0,[z0,z128,z1,z29,z3,z4]),(0,[z217,z1,z341,z93,z3,z4]),(0,[z165,z46,z1,z30,z3,z4]),(0,[z0,z1,z2,z3,z264,z32]),(0,[z0,z1,z29,z3,z18,z4])],[(0,[z0,z1,z2,z3,z182,z32]),(0,[z0,z1,z2,z3,z4,z1069]),(0,[z321,z0,z72,z1,z3,z55])],[(0,[z42,z0,z1,z262,z4,z5]),(0,[z378,z1,z29,z2,z3,z4]),(0,[z0,z46,z1,z263,z2,z4]),(0,[z0,z1,z2,z3,z584,z724]),(0,[z0,z1,z29,z181,z3,z110]),(0,[z0,z1,z3,z826,z4,z5])],[(0,[z0,z1,z1389,z3,z4,z5]),(0,[z0,z61,z341,z2,z3,z4]),(0,[z0,z1390,z1,z2,z3,z4]),(0,[z0,z1391,z1,z2,z3,z4]),(0,[z0,z34,z2,z3,z888,z4]),(0,[z0,z711,z1,z3,z316,z4])],[(0,[z0,z46,z1,z2,z3,z4]),(0,[z0,z109,z1,z286,z2,z3]),(0,[z0,z1392,z1,z2,z3,z4]),(0,[z0,z194,z1,z3,z18,z32]),(0,[z0,z197,z1,z492,z2,z3]),(0,[z0,z1,z1393,z431,z3,z4])],[(0,[z0,z52,z276,z2,z4,z5]),(0,[z85,z0,z1,z2,z3,z368]),(0,[z0,z45,z29,z2,z133,z4]),(0,[z0,z1394,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z858]),(0,[z0,z1,z2,z3,z496,z4]),(0,[z123,z0,z1,z2,z3,z32])],[(0,[z0,z1,z2,z3,z140,z32]),(0,[z0,z46,z1,z362,z2,z4]),(0,[z0,z1,z157,z2,z3,z942]),(0,[z0,z1,z2,z1010,z3,z191])],[(0,[z0,z1,z2,z3,z1395,z4]),(0,[z0,z1,z29,z3,z4,z350]),(0,[z0,z46,z1,z2,z3,z74])],[(0,[z0,z45,z2,z489,z4,z5]),(0,[z0,z228,z229,z1,z3,z5]),(0,[z0,z218,z61,z2,z3,z4]),(0,[z0,z1,z1396,z2,z3,z4]),(0,[z0,z1397,z1,z2,z3,z4]),(0,[z0,z1,z431,z3,z133,z4]),(0,[z0,z1,z1337,z3,z4,z32])],[(0,[z0,z318,z1,z2,z3,z32]),(0,[z111,z0,z1,z29,z2,z38]),(0,[z0,z1,z431,z23,z3,z4])],[(0,[z0,z305,z61,z2,z3,z5]),(0,[z0,z1,z2,z44,z3,z173]),(0,[z0,z72,z1,z2,z3,z173])],[(0,[z0,z1,z2,z3,z708,z5]),(0,[z0,z1,z29,z2,z3,z1258])],[(0,[z0,z416,z1,z2,z3,z4]),(0,[z0,z1,z30,z431,z3,z4]),(0,[z0,z1,z2,z391,z24,z5])]],
   [[(0,[z0,z1,z1398,z2,z3,z4]),(0,[z0,z1,z2,z3,z5,z845]),(0,[z0,z1,z431,z2,z3,z38])],[(0,[z0,z2,z3,z1399,z4,z5]),(0,[z0,z1,z1400,z3,z4,z5]),(0,[z0,z34,z2,z3,z31,z4])],[(0,[z0,z1,z2,z3,z678,z32]),(0,[z217,z61,z93,z3,z4,z5]),(0,[z0,z1,z276,z341,z2,z4]),(0,[z0,z1,z2,z3,z4,z1401]),(0,[z0,z1,z2,z1402,z4,z5]),(0,[z0,z1,z2,z3,z4,z1403]),(0,[z0,z1,z2,z3,z461,z32]),(0,[z0,z46,z1,z3,z18,z4])],[(0,[z0,z1,z2,z3,z877,z4]),(0,[z51,z1,z2,z3,z366,z4]),(0,[z0,z1,z2,z3,z1271,z5]),(0,[z0,z1,z2,z443,z3,z32])],[(0,[z0,z1,z2,z3,z4,z5]),(0,[z1,z730,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z1404]),(0,[z0,z1,z29,z2,z3,z1342])],[(0,[z0,z128,z428,z1,z4,z5]),(0,[z0,z218,z305,z1,z2,z3]),(0,[z293,z0,z1,z2,z3,z32]),(0,[z0,z46,z1,z2,z3,z173]),(0,[z0,z1,z2,z3,z4,z17]),(0,[z0,z1,z2,z23,z332,z24])],[(0,[z0,z1,z145,z292,z4,z5]),(0,[z0,z1,z145,z29,z626,z4])],[(0,[z0,z1,z2,z3,z969,z4]),(0,[z0,z1405,z1,z2,z3,z5]),(0,[z0,z1,z2,z23,z24,z5])],[(0,[z0,z1,z2,z3,z4,z1406]),(0,[z0,z1,z2,z3,z1407,z5]),(0,[z112,z1,z2,z3,z149,z32]),(0,[z0,z1,z2,z3,z538,z32]),(0,[z62,z0,z1,z2,z3,z210]),(0,[z0,z34,z419,z2,z3,z47])],[(1,[z378,z22,z3,z4,z5]),(0,[z0,z114,z1,z2,z3,z173]),(0,[z0,z1,z2,z3,z1408,z4]),(1,[z0,z1,z431,z3,z173]),(0,[z0,z51,z1,z401,z3,z4])],[(0,[z0,z1409,z1,z2,z3,z4]),(0,[z0,z46,z61,z2,z3,z4]),(0,[z1,z157,z2,z260,z3,z5]),(0,[z0,z114,z2,z162,z4,z32]),(0,[z0,z1,z29,z2,z3,z1357]),(0,[z26,z0,z1,z2,z322,z4]),(0,[z0,z1,z1360,z3,z4,z32])],[(0,[z112,z1,z2,z3,z773,z5]),(0,[z0,z46,z1,z3,z392,z4]),(0,[z0,z1,z2,z3,z1410,z4]),(0,[z0,z1,z2,z3,z28,z173])],[(0,[z1,z887,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z355,z203]),(0,[z0,z114,z1,z431,z3,z4]),(0,[z0,z1411,z1,z2,z3,z5]),(0,[z0,z1299,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z210,z143])],[(0,[z0,z45,z488,z2,z4,z5]),(0,[z0,z1,z2,z3,z135,z173]),(0,[z0,z1,z3,z55,z739,z5])],[(0,[z81,z42,z45,z2,z4,z5]),(0,[z0,z1,z3,z290,z4,z77])],[(0,[z0,z1412,z2,z3,z4,z5]),(0,[z0,z2,z3,z1413,z4,z5]),(0,[z0,z1,z2,z142,z3,z173])]],
   [[(0,[z0,z1,z276,z437,z2,z5]),(0,[z0,z1,z2,z3,z1414,z4]),(0,[z0,z194,z1,z431,z3,z5]),(0,[z124,z0,z1,z2,z3,z32]),(0,[z0,z1,z431,z3,z4,z32]),(0,[z0,z1,z431,z3,z4,z4])],[(0,[z131,z0,z1,z145,z29,z4]),(0,[z0,z1,z2,z1415,z4,z5]),(0,[z0,z1416,z1,z2,z3,z4]),(0,[z0,z1,z431,z3,z4,z36]),(0,[z0,z1,z248,z2,z3,z173]),(0,[z0,z51,z1,z2,z3,z681])],[(0,[z378,z1,z2,z3,z4,z5]),(0,[z0,z228,z1,z3,z4,z930]),(0,[z217,z1,z887,z3,z4,z5]),(0,[z0,z1,z29,z259,z3,z4]),(0,[z582,z0,z1,z431,z3,z4])],[(0,[z141,z0,z46,z1,z2,z3]),(0,[z0,z1,z2,z3,z461,z893]),(0,[z0,z1,z29,z3,z4,z54])],[(0,[z0,z1,z2,z3,z1417,z5]),(0,[z0,z46,z305,z1,z2,z3]),(0,[z0,z866,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z1418,z173])],[(0,[z0,z14,z51,z2,z3,z185]),(0,[z0,z51,z1,z2,z3,z424])],[(0,[z0,z1,z2,z1419,z4,z5]),(0,[z0,z1,z181,z3,z36,z32]),(0,[z0,z1,z2,z558,z4,z350]),(0,[z0,z1,z401,z3,z4,z32])],[(0,[z0,z1,z2,z3,z4,z1420]),(0,[z42,z1,z2,z203,z43,z4]),(0,[z0,z71,z29,z2,z3,z4]),(0,[z0,z1,z1421,z2,z3,z4]),(0,[z0,z51,z1,z595,z3,z4]),(0,[z0,z152,z1,z595,z3,z4]),(0,[z0,z1,z145,z29,z3,z110]),(0,[z0,z1,z3,z55,z18,z32]),(0,[z0,z1,z2,z3,z1347,z4])],[(0,[z0,z479,z128,z1,z4,z5]),(0,[z0,z305,z1,z2,z3,z32]),(0,[z0,z1,z2,z3,z4,z1422]),(0,[z0,z1,z2,z3,z4,z1001]),(0,[z0,z72,z1,z3,z55,z32]),(0,[z0,z1,z3,z18,z4,z350])],[(0,[z0,z1,z2,z3,z4,z1423]),(0,[z42,z0,z1,z145,z29,z4]),(0,[z381,z45,z1,z2,z4,z5]),(0,[z0,z37,z1,z3,z55,z4]),(1,[z0,z1,z3,z729,z4]),(0,[z0,z1,z95,z3,z377,z4])],[(0,[z0,z342,z1,z2,z3,z4]),(0,[z321,z0,z1,z2,z3,z4]),(0,[z1148,z0,z1,z95,z3,z4])],[(0,[z0,z1,z1424,z2,z4,z5]),(0,[z0,z1,z1425,z2,z3,z4]),(0,[z0,z1,z2,z3,z1426,z4]),(0,[z0,z194,z2,z3,z135,z32]),(0,[z0,z2,z3,z888,z4,z136]),(0,[z321,z0,z1,z2,z3,z36]),(0,[z0,z197,z1,z2,z3,z303])],[(0,[z112,z342,z1,z2,z3,z113]),(0,[z0,z22,z1015,z3,z4,z5]),(0,[z0,z14,z2,z3,z88,z185]),(0,[z0,z194,z29,z2,z3,z135]),(0,[z0,z1427,z2,z3,z4,z5]),(0,[z0,z1,z122,z3,z5,z36])],[(0,[z0,z128,z1,z3,z4,z5]),(0,[z42,z1,z2,z355,z43,z5]),(0,[z1428,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z728,z5]),(0,[z0,z464,z1,z2,z3,z173])],[(0,[z0,z1,z2,z3,z4,z1429]),(0,[z217,z0,z1,z276,z4,z5]),(0,[z0,z1430,z1,z2,z3,z5]),(0,[z0,z1431,z1,z2,z3,z4]),(0,[z0,z1,z286,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1432]),(0,[z0,z1,z2,z329,z3,z32]),(0,[z0,z1,z2,z3,z20,z4]),(0,[z0,z1,z2,z3,z316,z32])],[(0,[z1433,z0,z1,z2,z3,z4]),(0,[z884,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z400,z32]),(0,[z0,z1,z1434,z2,z3,z4]),(0,[z0,z1,z2,z3,z1435,z4])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 482) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 482).take 477) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 959).take 480) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1439).take 22) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1461)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [482, 477, 480, 22] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_nil pbend))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 68).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 68).take 58).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 126).take 68).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 194).take 66).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 260).take 53).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc5 : chunkOK 5 ((bkB.flatten.drop 313).take 67).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc6 : chunkOK 5 ((bkB.flatten.drop 380).take 65).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc7 : chunkOK 5 ((bkB.flatten.drop 445).take 62).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc8 : chunkOK 5 ((bkB.flatten.drop 507).take 5).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [68, 58, 68, 66, 53, 67, 65, 62, 5] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_cons pc5 (windowsF_cons pc6 (windowsF_cons pc7 (windowsF_cons pc8 (windowsF_nil pcend)))))))))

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

end PEqualNP.Outside.L_meta_91490

theorem PEqualNP.Outside.L_meta_91490 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3901286528 * 2 ^ 32 + 3901259904) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3901286528 * 2 ^ 32 + 3901259904) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_91490.solve