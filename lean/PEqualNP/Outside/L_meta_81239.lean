import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81239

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
  Nat.testBit (3936938152 * 2 ^ 32 + 3903375360) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x0007286ad86ade1a#64 ++ 0x0000e50d5b0d5bc3#64 ++ 0xde3ff8fff8fffe3f#64 ++ 0xdbc7ff1fff1fffc7#64 : BitVec 256),
   (0x02d093162b162ae9#64 ++ 0x005a1262c562c55d#64 ++ 0xbfd09f1e3f1e3ffe#64 ++ 0xf7fa13e3c7e3c7ff#64 : BitVec 256),
   (0x0560c5a745a74740#64 ++ 0x80ac18b4e8b4e8e8#64 ++ 0xefe0e7e7c7e7c7c3#64 ++ 0x7dfc1cfcf8fcf8f8#64 : BitVec 256),
   (0xafbb06f806f805b0#64 ++ 0x55f760df00df00b6#64 ++ 0x3fff07f807f807fc#64 ++ 0x67ffe0ff00ff00ff#64 : BitVec 256),
   (0x99fdf80007ddb000#64 ++ 0x333fbf0000fbb600#64 ++ 0xcbfff80007fff800#64 ++ 0x797fff0000ffff00#64 : BitVec 256),
   (0x79feffddb0000000#64 ++ 0x0f3fdffbb6000000#64 ++ 0x0dfffffff8000007#64 ++ 0x81bfffffff000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [13, 6]⟩, ⟨.and, [14, 11]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0000000208020a08 0x0000000041004141 0x9e10981e381e3e3e 0xd3c21303c703c7c7

def z1 : W := mkw 0x0002006ad8224e1a 0x0000400d5b0449c3 0x140000fff800063f 0x8280001fff0000c7

def z2 : W := mkw 0x0007286ad86ade1a 0x0000e50d5b0d5bc3 0xde3ff8fff8fffe3f 0xdbc7ff1fff1fffc7

def z3 : W := mkw 0x02d093162b162ae9 0x005a1262c562c55d 0xbfd09f1e3f1e3ffe 0xf7fa13e3c7e3c7ff

def z4 : W := mkw 0x0560c5a745a74740 0x80ac18b4e8b4e8e8 0xefe0e7e7c7e7c7c3 0x7dfc1cfcf8fcf8f8

def z5 : W := mkw 0x79feffddb0000000 0x0f3fdffbb6000000 0x0dfffffff8000007 0x81bfffffff000000

def z6 : W := mkw 0xafbb06f806f805b0 0x55f760df00df00b6 0x3fff07f807f807fc 0x67ffe0ff00ff00ff

def z7 : W := mkw 0x0040812641264640 0x00081024c824c8c8 0xefe0e7e7c7e7c7c3 0x7dfc1cfcf8fcf8f8

def z8 : W := mkw 0x02d7bb7efb7efefb 0x005af76fdf6fdfdf 0xffffffffffffffff 0xffffffffffffffff

def z9 : W := mkw 0x99fdf80007ddb000 0x333fbf0000fbb600 0xcbfff80007fff800 0x797fff0000ffff00

def z10 : W := mkw 0x0560c58505850140 0x80ac18b0a0b0a028 0x21c00700070001c0 0x243800e000e00038

def z11 : W := mkw 0x0567edefddefdf5a 0x80acfdbdfbbdfbeb 0xffffffffffffffff 0xffffffffffffffff

def z12 : W := mkw 0x00010022486ade1a 0x00002004490d5bc3 0xd200000000fffe38 0x5a400000001fffc7

def z13 : W := mkw 0x89b9000006d80000 0x1137200000db0000 0x0bff000007f80000 0x617fe00000ff0000

def z14 : W := mkw 0x00d0931420000000 0x001a126284000000 0x0dd09f1e38000006 0x81ba13e3c7000000

def z15 : W := mkw 0x0005280000489000 0x0000a50000091200 0xca3ff80000fff800 0x5947ff00001fff00

def z16 : W := mkw 0x07f0d7b76fb76fe9 0x80fe1af6edf6edfd 0xfff0ffffffffffff 0xfffe1fffffffffff

def z17 : W := mkw 0xbffdfe9007ddb1a0 0x77ffbfd200fbb634 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z18 : W := mkw 0x0760c5a74fb76fe9 0x80ec18b4e9f6edfd 0xffe0e7e7c7fffffb 0x7ffc1cfcf8ffffff

def z19 : W := mkw 0x792e6cc990000000 0x0f25cd9932000000 0x002f60e1c0000001 0x0005ec1c38000000

def z20 : W := mkw 0xfffffffdb6f805b0 0x5fffffffb6df00b6 0x3ffffffffff807ff 0xe7ffffffffff00ff

def z21 : W := mkw 0x0002006ad8224e1a 0x0000400d5b0449c3 0x9e1098fff81e3e3f 0xd3c2131fff03c7c7

def z22 : W := mkw 0x052044a144a14500 0x80a40894289428a0 0x6fe067e1c7e1c7c1 0x6dfc0cfc38fc38f8

def z23 : W := mkw 0x0000000000000000 0x0000000000000000 0x0c10981e38000006 0x81821303c7000000

def z24 : W := mkw 0x0006284890000000 0x0000c50912000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z25 : W := mkw 0xd9fdf905b7ddb000 0x3b3fbf20b6fbb600 0xcbfff807fffff803 0xf97fff00ffffff00

def z26 : W := mkw 0x86000000069001a0 0x50c0000000d20034 0x20000000070001c0 0x2400000000e00038

def z27 : W := mkw 0x0040810601060240 0x00081020c020c048 0xafc08706070607c2 0x75f810e0c0e0c0f8

def z28 : W := mkw 0x02d5bb162b5ebae9 0x005ab762c56bd75d 0xffffff1e3ffffffe 0xffffffe3c7ffffff

def z29 : W := mkw 0x0090021000000000 0x0012004200000000 0x0dd0071800000004 0x01ba00e300000000

def z30 : W := mkw 0x0160c58701060240 0x002c18b0e020c048 0xafe0e7e7c70607c3 0x75fc1cfcf8e0c0f8

def z31 : W := mkw 0x7dfeffddb5850140 0x8fbfdffbb6b0a028 0x2dffffffff0001c7 0xa5bfffffffe00038

def z32 : W := mkw 0x79fcff9520000000 0x0f3f9ff2a4000000 0x09ffff0000000000 0x013fffe000000000

def z33 : W := mkw 0x020000020b162ae9 0x004000004162c55d 0xb2000000071e3ff8 0x7640000000e3c7ff

def z34 : W := mkw 0x7bfeffdfbb162ae9 0x0f7fdffbf762c55d 0xbfffffffff1e3fff 0xf7ffffffffe3c7ff

def z35 : W := mkw 0x00072868d068d412 0x0000e50d1a0d1a82 0x5e3f60f9c0f9c63d 0x4bc7ec1f381f38c7

def z36 : W := mkw 0x040005a740224740 0x808000b4e80448e8 0x240007e7c00007c3 0x048000fcf80000f8

def z37 : W := mkw 0x029012102a1028a9 0x0052024205420515 0x101018183818383c 0x8202030307030707

def z38 : W := mkw 0x00d0900003142000 0x001a120000628400 0x8bd09800071e3800 0x717a130000e3c700

def z39 : W := mkw 0x992d680004c99000 0x3325ad0000993200 0x402f600000e1c000 0x0805ec00001c3800

def z40 : W := mkw 0x0003006800680410 0x0000600d000d0082 0x1e3f00f800f8063c 0x43c7e01f001f00c7

def z41 : W := mkw 0x052004a004a00500 0x00a40094009400a0 0x2fe007e007e007c0 0x65fc00fc00fc00f8

def z42 : W := mkw 0xabbb025806d800b0 0x5577604b00db0016 0x1bff001807f8003c 0x637fe00300ff0007

def z43 : W := mkw 0x02d09210031420a0 0x005a124200628414 0xbfd09f18071e3ffc 0x77fa13e300e3c7ff

def z44 : W := mkw 0x052304e804e80510 0x00a4609d009d00a2 0x3fff07f807f807fc 0x67ffe0ff00ff00ff

def z45 : W := mkw 0x0044e907d907da4a 0x80089d20fb20fb49 0xc000f807f807f803 0x98001f00ff00ff00

def z46 : W := mkw 0x0006284890000000 0x0000c50912000000 0x001f181838000004 0x8003e30307000000

def z47 : W := mkw 0x0160c00005850000 0x002c180000b0a000 0xcbe0e00007e7c000 0x797c1c0000fcf800

def z48 : W := mkw 0xbd2f6ce804e99510 0x77a5ed9d009d32a2 0x402f60e000e1c000 0x0805ec1c001c3800

def z49 : W := mkw 0x0560c5a74da74f48 0x80ac18b4e9b4e9e9 0xfff0ffffffffffff 0xfffe1fffffffffff

def z50 : W := mkw 0x02d09314231420e1 0x005a12628462841c 0x21c00700070001c0 0x243800e000e00038

def z51 : W := mkw 0x0440812645a74740 0x80881024c8b4e8e8 0xefc0870607e7c7c2 0x7df810e0c0fcf8f8

def z52 : W := mkw 0x29be2ed890000000 0x0537c5db12000000 0x0dfffffff8000007 0x81bfffffff000000

def z53 : W := mkw 0x0090100002102000 0x0012020000420400 0x0010180000183800 0x0002030000030700

def z54 : W := mkw 0x99fdfb1427ddb000 0x333fbf6284fbb600 0xcfffff1e3ffff806 0xf9ffffe3c7ffff00

def z55 : W := mkw 0x0200031628020ae9 0x00400062c500415d 0x3400071e380007fe 0x868000e3c70000ff

def z56 : W := mkw 0x99fdf8000258b000 0x333fbf00004b1600 0x09fff80000183800 0x013fff0000030700

def z57 : W := mkw 0xf9ffffddb6d80000 0x1f3ffffbb6db0000 0x0ffffffffff80007 0xe1ffffffffff0000

def z58 : W := mkw 0x69ba07ddb0000000 0x0d3740fbb6000000 0x0dff07fff8000007 0x81bfe0ffff000000

def z59 : W := mkw 0x00042802d802da0a 0x000085005b005b41 0xc000f807f807f803 0x98001f00ff00ff00

def z60 : W := mkw 0xafb80690069001a0 0x55f700d200d20034 0x21c00700070001c0 0x243800e000e00038

def z61 : W := mkw 0x000728489848981a 0x0000e50913091303 0x101f18183818383c 0x8203e30307030707

def z62 : W := mkw 0x0560c5a745a74740 0x80ac18b4e8b4e8e8 0xe3c0070007e7c7c0 0x7c7800e000fcf8f8

def z63 : W := mkw 0x79f8d79520000000 0x0f3f1af2a4000000 0x01c0070000000000 0x003800e000000000

def z64 : W := mkw 0x8005280007ddb000 0x3000a50000fbb600 0xca3ff80007fff800 0x7947ff0000ffff00

def z65 : W := mkw 0x19fcf80000000000 0x033f9f0000000000 0x09fff80000000000 0x013fff0000000000

def z66 : W := mkw 0x000000000105b000 0x200000000020b600 0xc00000000007f800 0x180000000000ff00

def z67 : W := mkw 0x0120448100000000 0x0024089020000000 0x002060e1c0000001 0x00040c1c38000000

def z68 : W := mkw 0x0240931629062ae9 0x00481262c520c55d 0xb4009f1e38063ffe 0x968013e3c700c7ff

def z69 : W := mkw 0x9bfdfb1427ddb0e1 0x337fbf6284fbb61c 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z70 : W := mkw 0x1044f8000105b000 0x22089f000020b600 0xc000f8000007f800 0x18001f000000ff00

def z71 : W := mkw 0xbffbd6f807fd25b0 0x77ff7adf00ffa4b6 0x3fff07f807f807fc 0x67ffe0ff00ff00ff

def z72 : W := mkw 0xaffb96f807fc25b0 0x55ff72df00ff84b6 0xbfff9ff807fe3ffc 0x77fff3ff00ffc7ff

def z73 : W := mkw 0x0160c58500000000 0x002c18b0a0000000 0x0de0e7e7c0000003 0x01bc1cfcf8000000

def z74 : W := mkw 0x789e3a58b0000000 0x0f13c74b16000000 0x001f181838000004 0x8003e30307000000

def z75 : W := mkw 0x989d38000258b000 0x3313a700004b1600 0x001f180000183800 0x0003e30000030700

def z76 : W := mkw 0x0004280090000000 0x0000850012000000 0x0000f807f8000003 0x80001f00ff000000

def z77 : W := mkw 0xad2b04e804e80510 0x55a5609d009d00a2 0x002f00e000e00000 0x0005e01c001c0000

def z78 : W := mkw 0x8db904a006f80500 0x11b7209400df00a0 0x2fff07e007f807c0 0x65ffe0fc00ff00f8

def z79 : W := mkw 0x07f0d7b767b767e1 0x80fe1af6ecf6ecfc 0xefe0e7e7c7e7c7c3 0x7dfc1cfcf8fcf8f8

def z80 : W := mkw 0xaf2b04e806f805b0 0x55e5609d00df00b6 0x322f00e007f807f8 0x6645e01c00ff00ff

def z81 : W := mkw 0xadbb06f804e80510 0x55b760df009d00a2 0x0dff07f800e00004 0x01bfe0ff001c0000

def z82 : W := mkw 0x0047e96fd96fde5a 0x8008fd2dfb2dfbcb 0xde3ff8fff8fffe3f 0xdbc7ff1fff1fffc7

def z83 : W := mkw 0xfffffffdb7fdb5b0 0x7fffffffb6ffb6b6 0xffffffffffffffff 0xffffffffffffffff

def z84 : W := mkw 0x0040910629062a49 0x00081220c520c549 0x8000980638063802 0x90001300c700c700

def z85 : W := mkw 0x0400002245a74740 0x8080000448b4e8e8 0xe200000007e7c7c0 0x7c40000000fcf8f8

def z86 : W := mkw 0x800100224ffffe1a 0x3000200449ffffc3 0xd200000007fffe38 0x7a40000000ffffc7

def z87 : W := mkw 0x99fff86adffffe1a 0x333fff0d5bffffc3 0xdffff8fffffffe3f 0xfbffff1fffffffc7

def z88 : W := mkw 0xafbb06fadefa4fba 0x55f760df5bdf49f7 0x3fff07fffff807ff 0xe7ffe0ffffff00ff

def z89 : W := mkw 0x5044f905b0000000 0x0a089f20b6000000 0x0000f807f8000003 0x80001f00ff000000

def z90 : W := mkw 0x0040c10741074240 0x80081820e820e848 0xc000e007c007c003 0x18001c00f800f800

def z91 : W := mkw 0xaa9b0258025800b0 0x5553604b004b0016 0x101f00180018003c 0x0203e00300030007

def z92 : W := mkw 0x02d6bb5ebb162ae9 0x005ad76bd762c55d 0xbfffffffff1e3fff 0xf7ffffffffe3c7ff

def z93 : W := mkw 0x8401002004e80510 0x50802004009d00a2 0x0000000000e00000 0x00000000001c0000

def z94 : W := mkw 0x50d4fb15b0000000 0x0a1a9f62b6000000 0x0dd0ff1ff8000007 0x81ba1fe3ff000000

def z95 : W := mkw 0x0160c00000000000 0x002c180000000000 0x09e0e00000000000 0x013c1c0000000000

def z96 : W := mkw 0xf9fffa58b7ddb000 0x3f3fff4b16fbb600 0xcbfff8183ffff804 0xf97fff0307ffff00

def z97 : W := mkw 0x8001000007ddb000 0x3000200000fbb600 0xc200000007fff800 0x7840000000ffff00

def z98 : W := mkw 0x260206f8002005b0 0x44c040df000400b6 0x340007f8000007fc 0x068000ff000000ff

def z99 : W := mkw 0xf9ffffddb7ddb000 0x3f3ffffbb6fbb600 0xcffffffffffff807 0xf9ffffffffffff00

def z100 : W := mkw 0x60062fddb0000000 0x0c00c5fbb6000000 0x0c3ffffff8000007 0x8187ffffff000000

def z101 : W := mkw 0x99f8d00007952000 0x333f1a0000f2a400 0x01c0000007000000 0x2038000000e00000

def z102 : W := mkw 0x99fcf8000795b000 0x333f9f0000f2b600 0xc1c0f8000707f800 0x38381f0000e0ff00

def z103 : W := mkw 0x02900210021000a0 0x0052004200420014 0x3fd00718071807fc 0x67fa00e300e300ff

def z104 : W := mkw 0x056085a605a60740 0x00ac10b4c0b4c0e8 0xafe087e607e607c2 0x75fc10fcc0fcc0f8

def z105 : W := mkw 0x0040c00001050000 0x000818000020a000 0xc000e0000007c000 0x18001c000000f800

def z106 : W := mkw 0x0002004800000000 0x0000400900000000 0x0c3f00f800000004 0x0187e01f00000000

def z107 : W := mkw 0xafbb06fa4efadfba 0x55f760df49df5bf7 0xffff07f807fffffc 0x7fffe0ff00ffffff

def z108 : W := mkw 0x0005280000489000 0x0000a50000091200 0x001f180000183800 0x0003e30000030700

def z109 : W := mkw 0x5044f907f802da0a 0x0a089f20ff005b41 0xc000f807f807f803 0x98001f00ff00ff00

def z110 : W := mkw 0x00000002d8024a0a 0x000000005b004941 0x00000007f8000003 0x80000000ff000000

def z111 : W := mkw 0x7bfeffdfb8020ae9 0x0f7fdffbf700415d 0x3dfffffff80007ff 0x87bfffffff0000ff

def z112 : W := mkw 0x99fdfd8507ddb000 0x333fbfb0a0fbb600 0xcfffffe7c7fff803 0x79fffffcf8ffff00

def z113 : W := mkw 0x29ba06d800000000 0x053740db00000000 0x0dff07f800000004 0x01bfe0ff00000000

def z114 : W := mkw 0x8601002006f805b0 0x50c0200400df00b6 0x3200000007f807f8 0x6640000000ff00ff

def z115 : W := mkw 0x06d093366fb76fe9 0x80da1266cdf6edfd 0xffd09f1e3ffffffe 0xfffa13e3c7ffffff

def z116 : W := mkw 0x07f0d7972f972be9 0x80fe1af2e5f2e57d 0xbfd09f1e3f1e3ffe 0xf7fa13e3c7e3c7ff

def z117 : W := mkw 0x260206fad8224fba 0x44c040df5b0449f7 0x340007fff80007ff 0x868000ffff0000ff

def z118 : W := mkw 0x0000031420000000 0x0000006284000000 0x0400071e38000006 0x808000e3c7000000

def z119 : W := mkw 0x7dfefffff5a74740 0x8fbfdffffeb4e8e8 0xefffffffffe7c7c7 0xfdfffffffffcf8f8

def z120 : W := mkw 0x02d09314221000a0 0x005a126284420014 0x3fd09f1e3f1807fe 0xe7fa13e3c7e300ff

def z121 : W := mkw 0x0202037ef8224efb 0x0040406fdf0449df 0x340007fff80007ff 0x868000ffff0000ff

def z122 : W := mkw 0xafbf2ef8d6f8d5b2 0x55f7e5df1adf1ab6 0x7fff67f9c7f9c7fd 0x6fffecff38ff38ff

def z123 : W := mkw 0x0040c12741274640 0x80081824e824e8c8 0xce20e0e7c0e7c603 0x59c41c1cf81cf8c0

def z124 : W := mkw 0x8001000004c99000 0x3000200000993200 0x4000000000e1c000 0x08000000001c3800

def z125 : W := mkw 0x0160c10605870240 0x002c1820c0b0e048 0xefe0e70607e7c7c2 0x7dfc1ce0c0fcf8f8

def z126 : W := mkw 0x39fefed800000000 0x073fdfdb00000000 0x0dfffff800000004 0x01bfffff00000000

def z127 : W := mkw 0x07f7fffffffffffb 0x80feffffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z128 : W := mkw 0x00d5b800035cb000 0x001ab700006b9600 0xcbfff80007fff800 0x797fff0000ffff00

def z129 : W := mkw 0x7898121020000000 0x0f13024204000000 0x0000000000000000 0x0000000000000000

def z130 : W := mkw 0x992f686adcebde1a 0x3325ed0d5b9d7bc3 0xde3ff8fff8fffe3f 0xdbc7ff1fff1fffc7

def z131 : W := mkw 0x00072868d068d412 0x0000e50d1a0d1a82 0x402f60e1c0e1c001 0x0805ec1c381c3800

def z132 : W := mkw 0xaffbc7ff47ff47f0 0xd5ff78ffe8ffe8fe 0xffffe7ffc7ffc7ff 0x7ffffcfff8fff8ff

def z133 : W := mkw 0x0565eda745efd740 0x80acbdb4e8bdfae8 0xefffffe7c7ffffc3 0x7dfffffcf8fffff8

def z134 : W := mkw 0x0560c58505850140 0x80ac18b0a0b0a028 0xebe0e70007e7c1c0 0x7d7c1ce000fcf838

def z135 : W := mkw 0x029002120a120aa8 0x0052004241424155 0xbfd09f1e3f1e3ffe 0xf7fa13e3c7e3c7ff

def z136 : W := mkw 0x0000000209062a49 0x000000004120c549 0x8000000000063800 0x100000000000c700

def z137 : W := mkw 0x7bfeffddb21000a0 0x0f7fdffbb6420014 0x3fffffffff1807ff 0xe7ffffffffe300ff

def z138 : W := mkw 0xbffffef807fdb5b0 0x77ffffdf00ffb6b6 0xfffffff807fffffc 0x7fffffff00ffffff

def z139 : W := mkw 0xafbb06fa0ffe2ff9 0x55f760df41ffc5ff 0xbfff07f807fe3ffc 0x77ffe0ff00ffc7ff

def z140 : W := mkw 0x07f0c7b747b747e0 0x80fe18f6e8f6e8fc 0xfff0e7ffc7ffc7ff 0x7ffe1cfff8fff8ff

def z141 : W := mkw 0x50043800b0000000 0x0a00870016000000 0x0000180038000000 0x8000030007000000

def z142 : W := mkw 0x0007286800689410 0x0000e50d000d1282 0xde3ff8f800fffe3c 0x5bc7ff1f001fffc7

def z143 : W := mkw 0x79ffffddb0489000 0x0f3ffffbb6091200 0xcffffffff8fff807 0xd9ffffffff1fff00

def z144 : W := mkw 0x0000002240224600 0x00000004480448c0 0xce20e0e7c0e7c603 0x59c41c1cf81cf8c0

def z145 : W := mkw 0x0001000000489000 0x0000200000091200 0xc200000000fff800 0x58400000001fff00

def z146 : W := mkw 0x0002006800200410 0x0000400d00040082 0x140000f80000063c 0x0280001f000000c7

def z147 : W := mkw 0x7a9e3a58ba1028a9 0x0f53c74b17420515 0x101f18183818383c 0x8203e30307030707

def z148 : W := mkw 0x8bb9021006d800a0 0x1177204200db0014 0x3fff071807f807fc 0x67ffe0e300ff00ff

def z149 : W := mkw 0xaffb97fe2ffe2ff9 0x55ff72ffc5ffc5ff 0xbfff9ffe3ffe3ffe 0xf7fff3ffc7ffc7ff

def z150 : W := mkw 0xafbf2ef806f895b0 0x55f7e5df00df12b6 0xfffffff807fffffc 0x7fffffff00ffffff

def z151 : W := mkw 0xbfbf6ef806f995b0 0x77f7eddf00df32b6 0x7fff67f807f9c7fc 0x6fffecff00ff38ff

def z152 : W := mkw 0xad2f2ceadceadf1a 0x55a5e59d5b9d5be3 0xde3ff8fff8fffe3f 0xdbc7ff1fff1fffc7

def z153 : W := mkw 0x8601002007fdb5b0 0x70c0200400ffb6b6 0xf200000007fffff8 0x7e40000000ffffff

def z154 : W := mkw 0x7bfffffffb7efefb 0x0f7fffffff6fdfdf 0xffffffffffffffff 0xffffffffffffffff

def z155 : W := mkw 0x860100224efadfba 0x50c0200449df5bf7 0xf200000007fffff8 0x7e40000000ffffff

def z156 : W := mkw 0xafbf2efadefadfba 0x55f7e5df5bdf5bf7 0xffffffffffffffff 0xffffffffffffffff

def z157 : W := mkw 0x99f9d00007dd2000 0x333f3a0000fba400 0x0bff000007f80000 0x617fe00000ff0000

def z158 : W := mkw 0x9bfdfb162fdfbae9 0x337fbf62c5fbf75d 0xffffff1e3ffffffe 0xffffffe3c7ffffff

def z159 : W := mkw 0x000100204068d412 0x00002004080d1a82 0x4000000000e1c000 0x08000000001c3800

def z160 : W := mkw 0x0200031628020ae9 0x00400062c500415d 0xbe109f1e381e3ffe 0xd7c213e3c703c7ff

def z161 : W := mkw 0x79feffdff1074240 0x8f3fdffbfe20e848 0xcdfffffff807c007 0x99bfffffff00f800

def z162 : W := mkw 0x040205efd8224f5a 0x808040bdfb0449eb 0x340007fff80007ff 0x868000ffff0000ff

def z163 : W := mkw 0x8000000007952000 0x3000000000f2a400 0x0000000007000000 0x2000000000e00000

def z164 : W := mkw 0x9dfdfda747fff740 0xb3bfbfb4e8fffee8 0xefffffe7c7ffffc3 0x7dfffffcf8fffff8

def z165 : W := mkw 0x0000000005850000 0x0000000000b0a000 0xc200000007e7c000 0x7840000000fcf800

def z166 : W := mkw 0x789e3fddb0000000 0x0f13c7fbb6000000 0x041f1ffff8000007 0x8083e3ffff000000

def z167 : W := mkw 0x0003006ad86ade1a 0x0000600d5b0d5bc3 0xd60000fff8fffe3f 0xdac0001fff1fffc7

def z168 : W := mkw 0x0000002040204400 0x0000000408040880 0x402060e1c0e1c001 0x08040c1c381c3800

def z169 : W := mkw 0x02d193366b7efefb 0x005a3266cd6fdfdf 0xffd09f1e3ffffffe 0xfffa13e3c7ffffff

def z170 : W := mkw 0xaa9f2a589a5898ba 0x5553e54b134b1317 0x101f18183818383c 0x8203e30307030707

def z171 : W := mkw 0x02d093142a1028a9 0x005a126285420515 0x1dd09f1e3818383e 0x83ba13e3c7030707

def z172 : W := mkw 0xaadb935e2b5e2af9 0x555b726bc56bc55f 0xbfdf9f1e3f1e3ffe 0xf7fbf3e3c7e3c7ff

def z173 : W := mkw 0x0520448104810100 0x80a4089020902020 0x0000000000000000 0x0000000000000000

def z174 : W := mkw 0x789f3a58b848981a 0x0f13e74b17091303 0x101f18183818383c 0x8203e30307030707

def z175 : W := mkw 0xafba06d8069001a0 0x55f740db00d20034 0x2dff07f8070001c4 0x25bfe0ff00e00038

def z176 : W := mkw 0x0044b906f906fa4b 0x00089720df20df49 0xc000f807f807f803 0x98001f00ff00ff00

def z177 : W := mkw 0xad2f2ce8d4e8d512 0x55a5e59d1a9d1aa2 0x402f60e1c0e1c001 0x0805ec1c381c3800

def z178 : W := mkw 0x600207fff8224e1a 0x0c0040ffff0449c3 0x140007fff800063f 0x828000ffff0000c7

def z179 : W := mkw 0x02000000021000a0 0x0040000000420014 0x32000000071807f8 0x6640000000e300ff

def z180 : W := mkw 0x79feffddb3142000 0x0f3fdffbb6628400 0x8fffffffff1e3807 0xf1ffffffffe3c700

def z181 : W := mkw 0x19fcf80005850000 0x033f9f0000b0a000 0xcbfff80007e7c000 0x797fff0000fcf800

def z182 : W := mkw 0x0000000208020a08 0x0000000041004141 0x92000000001e3e38 0x524000000003c7c7

def z183 : W := mkw 0x00042800d000d002 0x000085001a001a00 0x40006001c001c001 0x08000c0038003800

def z184 : W := mkw 0x79fffffff86ade1a 0x0f3fffffff0d5bc3 0xdffffffff8fffe3f 0xdbffffffff1fffc7

def z185 : W := mkw 0x00d0900000000000 0x001a120000000000 0x09d0980000000000 0x013a130000000000

def z186 : W := mkw 0x7df8d79525850140 0x8fbf1af2a4b0a028 0x21c00700070001c0 0x243800e000e00038

def z187 : W := mkw 0x99fcf80007952000 0x333f9f0000f2a400 0x09fff80007000000 0x213fff0000e00000

def z188 : W := mkw 0xbdfffce807fdb510 0x77bfff9d00ffb6a2 0xcbfff8e007fff800 0x797fff1c00ffff00

def z189 : W := mkw 0x02d08316031602e0 0x005a1062c062c05c 0xbfd0871e071e07fe 0x77fa10e3c0e3c0ff

def z190 : W := mkw 0x0160c10745874240 0x802c1820e8b0e848 0xcbe0e007c7e7c003 0x797c1c00f8fcf800

def z191 : W := mkw 0x000000024802da0a 0x0000000049005b41 0xc00000000007f800 0x180000000000ff00

def z192 : W := mkw 0x19fef84890000000 0x033fdf0912000000 0x0dfff8fff8000007 0x81bfff1fff000000

def z193 : W := mkw 0x269206f8023005b0 0x44d240df004600b6 0x3fd007f8071807fc 0x67fa00ff00e300ff

def z194 : W := mkw 0x02072b7ef86adefb 0x0040e56fdf0d5bdf 0xfe3ffffff8ffffff 0xdfc7ffffff1fffff

def z195 : W := mkw 0x5044f907f1074240 0x8a089f20fe20e848 0xc000f807f807c003 0x98001f00ff00f800

def z196 : W := mkw 0x0000000208020a08 0x0000000041004141 0x8000980638063802 0x90001300c700c700

def z197 : W := mkw 0xafbb16f82ef82db9 0x55f762df05df05b7 0x3fff1ff83ff83ffc 0xe7ffe3ff07ff07ff

def z198 : W := mkw 0xf9ffffddb258b000 0x3f3ffffbb64b1600 0x0dfffffff8183807 0x81bfffffff030700

def z199 : W := mkw 0x7dfefffdb4a00500 0x0fbfdfffb69400a0 0x2fffffffffe007c7 0xe5fffffffffc00f8

def z200 : W := mkw 0x9928400004810000 0x3325080000902000 0x0000000000000000 0x0000000000000000

def z201 : W := mkw 0x99fdf802dfdffa0a 0x333fbf005bfbff41 0xcbfff807fffff803 0xf97fff00ffffff00

def z202 : W := mkw 0x0560c5a544a14500 0x80ac18b4a89428a0 0x4de0e7e7c0e1c003 0x09bc1cfcf81c3800

def z203 : W := mkw 0x796efdcdb0000000 0x0f2ddfb9b6000000 0x002ff8e7f8000003 0x8005ff1cff000000

def z204 : W := mkw 0x0167e86addefde1a 0x002cfd0d5bbdfbc3 0xdffff8fffffffe3f 0xfbffff1fffffffc7

def z205 : W := mkw 0x8bf993162fde2ae9 0x117f3262c5fbc55d 0xbfff9f1e3ffe3ffe 0xf7fff3e3c7ffc7ff

def z206 : W := mkw 0x02d7bb5ebb5ebafb 0x005af76bd76bd75f 0xbfdf9f1e3f1e3ffe 0xf7fbf3e3c7e3c7ff

def z207 : W := mkw 0x89bb006806f80410 0x1137600d00df0082 0x1fff00f807f8063c 0x63ffe01f00ff00c7

def z208 : W := mkw 0x19fff86ad86ade1a 0x033fff0d5b0d5bc3 0xdffff8fff8fffe3f 0xdbffff1fff1fffc7

def z209 : W := mkw 0x79be6ed990000000 0x0f37cddb32000000 0x0dff67f9c0000005 0x01bfecff38000000

def z210 : W := mkw 0x0560c4a005a50500 0x00ac189400b4a0a0 0xefe0e7e007e7c7c0 0x7dfc1cfc00fcf8f8

def z211 : W := mkw 0x0005280000489000 0x0000a50000091200 0x402f600000e1c000 0x0805ec00001c3800

def z212 : W := mkw 0x79fad7ddb0000000 0x0f3f5afbb6000000 0x05c007fff8000007 0x80b800ffff000000

def z213 : W := mkw 0x9df8d5a747b76740 0xb3bf1ab4e8f6ece8 0xefe0e7e7c7e7c7c3 0x7dfc1cfcf8fcf8f8

def z214 : W := mkw 0x000728489848981a 0x0000e50913091303 0x1c3ff8fff818383f 0x8387ff1fff030707

def z215 : W := mkw 0x2fba06f8002005b0 0x45f740df000400b6 0x3dff07f8000007fc 0x07bfe0ff000000ff

def z216 : W := mkw 0x052044a144a14500 0x80a40894289428a0 0x402060e1c0e1c001 0x08040c1c381c3800

def z217 : W := mkw 0xfffbd7fd26f805b0 0x5fff7affa4df00b6 0x3fff07f807f807fc 0x67ffe0ff00ff00ff

def z218 : W := mkw 0x0400002044a14500 0x80800004089428a0 0x4000000000e1c000 0x08000000001c3800

def z219 : W := mkw 0x600207ddb0000000 0x0c0040fbb6000000 0x040007fff8000007 0x808000ffff000000

def z220 : W := mkw 0x5044f905b105b000 0x2a089f20b620b600 0xc000f807f807f803 0x98001f00ff00ff00

def z221 : W := mkw 0x989d38000258b000 0x3313a700004b1600 0xca3ff80000fff800 0x5947ff00001fff00

def z222 : W := mkw 0x0004280000009000 0x0000850000001200 0xc000f8000007f800 0x18001f000000ff00

def z223 : W := mkw 0x79fcff95b0000000 0x0f3f9ff2b6000000 0x01c0ff07f8000003 0x80381fe0ff000000

def z224 : W := mkw 0xafb906b006f805b0 0x55f720d600df00b6 0x33c0070007f807f8 0x667800e000ff00ff

def z225 : W := mkw 0x260306f8006805b0 0x44c060df000d00b6 0x3e3f07f800f807fc 0x47c7e0ff001f00ff

def z226 : W := mkw 0xaffbd7ff6fff6ff9 0xd5ff7affedffedff 0xffffffffffffffff 0xffffffffffffffff

def z227 : W := mkw 0x020000000a1028a9 0x0040000001420515 0x1000000000183838 0x0200000000030707

def z228 : W := mkw 0x052045a744a34740 0x80a408b4e89468e8 0x642067e7c0e1c7c3 0x0c840cfcf81c38f8

def z229 : W := mkw 0x7adebb5ebb162ae9 0x0f5bd76bd762c55d 0xbfdf9f1e3f1e3ffe 0xf7fbf3e3c7e3c7ff

def z230 : W := mkw 0xafba06f806b005b0 0x55f740df00d600b6 0x35c007f8070007fc 0x26b800ff00e000ff

def z231 : W := mkw 0xaffb87fe07fe07f0 0x55ff70ffc0ffc0fe 0xbfff87fe07fe07fe 0x77fff0ffc0ffc0ff

def z232 : W := mkw 0xaa9b0258025800b0 0x5553604b004b0016 0x3fdf0718071807fc 0x67fbe0e300e300ff

def z233 : W := mkw 0x8401002247fff740 0xb080200448fffee8 0xe200000007ffffc0 0x7c40000000fffff8

def z234 : W := mkw 0xaa980210021000a0 0x5553004200420014 0x0000000000000000 0x0000000000000000

def z235 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z236 : W := mkw 0x0001000000480000 0x0000200000090000 0x0a3f000000f80000 0x4147e000001f0000

def z237 : W := mkw 0x0160c02245a74600 0x002c180448b4e8c0 0xcfe0e0e7c7e7c603 0x79fc1c1cf8fcf8c0

def z238 : W := mkw 0x0560c5a505a50540 0x80ac18b4a0b4a0a8 0x2fe007e007e007c0 0x65fc00fc00fc00f8

def z239 : W := mkw 0x2bba06d8021000a0 0x057740db00420014 0x3fff07f8071807fc 0x67ffe0ff00e300ff

def z240 : W := mkw 0x8607286adefadfba 0x50c0e50d5bdf5bf7 0xfe3ff8ffffffffff 0xffc7ff1fffffffff

def z241 : W := mkw 0x60d297ddb0000000 0x0c1a52fbb6000000 0x0dd09ffff8000007 0x81ba13ffff000000

def z242 : W := mkw 0x0040c10741074240 0x80081820e820e848 0xefc0e707c707c7c3 0x7df81ce0f8e0f8f8

def z243 : W := mkw 0x789e3a58b0000000 0x0f13c74b16000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z244 : W := mkw 0x00d0931628020a08 0x001a1262c5004141 0x9fd09f1e381e3e3e 0xd3fa13e3c703c7c7

def z245 : W := mkw 0x00072868d868dc1a 0x0000e50d1b0d1b83 0x503f78f9f8f9f83d 0x8a07ef1f3f1f3f07

def z246 : W := mkw 0x5044f907b9062a49 0x0a089f20f720c549 0x8000f807f8063803 0x90001f00ff00c700

def z247 : W := mkw 0x19fcfd8500000000 0x033f9fb0a0000000 0x0dffffe7c0000003 0x01bffffcf8000000

def z248 : W := mkw 0x00d7b86adb7efe1a 0x001af70d5b6fdfc3 0xdffff8fffffffe3f 0xfbffff1fffffffc7

def z249 : W := mkw 0x9dfdf82247fff740 0xb3bfbf0448fffee8 0xebfff80007ffffc0 0x7d7fff0000fffff8

def z250 : W := mkw 0xae9b06f8027805b0 0x55d360df004f00b6 0x341f07f8001807fc 0x0683e0ff000300ff

def z251 : W := mkw 0x99fdf8224ffffe1a 0x333fbf0449ffffc3 0xdbfff80007fffe38 0x7b7fff0000ffffc7

def z252 : W := mkw 0x052004a004a00500 0x00a40094009400a0 0x002000e000e00000 0x0004001c001c0000

def z253 : W := mkw 0xbbfffa5807ddb0b0 0x777fff4b00fbb616 0xdbfff81807fff83c 0x7b7fff0300ffff07

def z254 : W := mkw 0xf9fdff9527ddb000 0x3f3fbff2a4fbb600 0xcbffff0007fff800 0x797fffe000ffff00

def z255 : W := mkw 0xad6bc5ef45ef4750 0xd5ad78bde8bde8ea 0xefefe7e7c7e7c7c3 0x7dfdfcfcf8fcf8f8

def z256 : W := mkw 0xafbb06fa46fa47b0 0x55f760df48df48f6 0xffffe7ffc7ffc7ff 0x7ffffcfff8fff8ff

def z257 : W := mkw 0x0000002000200400 0x0000000400040080 0x0e2000e000e00600 0x41c4001c001c00c0

def z258 : W := mkw 0x02d093162b162ae9 0x005a1262c562c55d 0x35c0071e3f0007fe 0xa6b800e3c7e000ff

def z259 : W := mkw 0x02d09314231420e1 0x005a12628462841c 0x3fd00718071807fc 0x67fa00e300e300ff

def z260 : W := mkw 0x79feffddb105b000 0x2f3fdffbb620b600 0xcdfffffff807f807 0x99bfffffff00ff00

def z261 : W := mkw 0x99fff84897ddb000 0x333fff0912fbb600 0xcffff8fffffff807 0xf9ffff1fffffff00

def z262 : W := mkw 0x029013162a122ae9 0x00520262c542455d 0x34101f1e38183ffe 0x868203e3c70307ff

def z263 : W := mkw 0xaa9f2a7ada7adeba 0x5553e54f5b4f5bd7 0xde3ff8fff8fffe3f 0xdbc7ff1fff1fffc7

def z264 : W := mkw 0xafbb06f807fdb5b0 0x75f760df00ffb6b6 0xffff07f807fffffc 0x7fffe0ff00ffffff

def z265 : W := mkw 0x0560d5a76da76f49 0x80ac1ab4edb4ede9 0xefe0ffe7ffe7ffc3 0xfdfc1ffcfffcfff8

def z266 : W := mkw 0x1045f800014db000 0x2208bf000029b600 0xca3ff80000fff800 0x5947ff00001fff00

def z267 : W := mkw 0x9ffdffb76fffffe9 0xb3ffbff6edfffffd 0xffffffffffffffff 0xffffffffffffffff

def z268 : W := mkw 0xfffeffddb69001a0 0x5fffdffbb6d20034 0x2dffffffff0001c7 0xa5bfffffffe00038

def z269 : W := mkw 0x1dfcfda745a74740 0x83bf9fb4e8b4e8e8 0xefffffe7c7e7c7c3 0x7dfffffcf8fcf8f8

def z270 : W := mkw 0x029002120b162ae9 0x005200424162c55d 0xbfd00718071e3ffc 0x77fa00e300e3c7ff

def z271 : W := mkw 0xf9fffffffffffe1a 0x3f3fffffffffffc3 0xdffffffffffffe3f 0xfbffffffffffffc7

def z272 : W := mkw 0x0040c10500000000 0x00081820a0000000 0x0000e007c0000003 0x00001c00f8000000

def z273 : W := mkw 0x0000000000000000 0x0000000000000000 0x1e1000180018063c 0x43c20003000300c7

def z274 : W := mkw 0x0407286addefdf5a 0x8080e50d5bbdfbeb 0xfe3ff8ffffffffff 0xffc7ff1fffffffff

def z275 : W := mkw 0x00d0910603162240 0x001a1220c062c448 0xafd09f06071e3fc2 0x75fa13e0c0e3c7f8

def z276 : W := mkw 0x052004a245a74740 0x80a4009448b4e8e8 0xefe007e007e7c7c0 0x7dfc00fc00fcf8f8

def z277 : W := mkw 0x9dfffdefdfffff5a 0xb3bfffbdfbffffeb 0xffffffffffffffff 0xffffffffffffffff

def z278 : W := mkw 0xafbb46f946f945b0 0xd5f768df28df28b6 0x7fff67f9c7f9c7fd 0x6fffecff38ff38ff

def z279 : W := mkw 0x82010000025800b0 0x50402000004b0016 0x1000000000180038 0x0200000000030007

def z280 : W := mkw 0x99f8d00007952000 0x333f1a0000f2a400 0x8bd09800071e3800 0x717a130000e3c700

def z281 : W := mkw 0x0001002000680410 0x00002004000d0082 0x1200000000f80638 0x42400000001f00c7

def z282 : W := mkw 0x89b8000006900000 0x1137000000d20000 0x01c0000007000000 0x2038000000e00000

def z283 : W := mkw 0x0563c5ef45ef4750 0x80ac78bde8bde8ea 0xffffe7ffc7ffc7ff 0x7ffffcfff8fff8ff

def z284 : W := mkw 0x200206d800000000 0x040040db00000000 0x040007f800000004 0x008000ff00000000

def z285 : W := mkw 0x19fdf80000489000 0x033fbf0000091200 0xcbfff80000fff800 0x597fff00001fff00

def z286 : W := mkw 0x0560c5a545a54540 0x80ac18b4a8b4a8a8 0x61e067e1c7e1c1c1 0x2c3c0cfc38fc3838

def z287 : W := mkw 0x99f9d00007ddb000 0x333f3a0000fbb600 0xc3c0000007fff800 0x7878000000ffff00

def z288 : W := mkw 0x040005a740224740 0x808000b4e80448e8 0xee20e7e7c0e7c7c3 0x5dc41cfcf81cf8f8

def z289 : W := mkw 0x79fefa58b0000000 0x0f3fdf4b16000000 0x09fff81838000004 0x813fff0307000000

def z290 : W := mkw 0x040100224defdf5a 0x8080200449bdfbeb 0xf200000007fffff8 0x7e40000000ffffff

def z291 : W := mkw 0xaffbc6f807fd05b0 0x55ff78df00ffa0b6 0xffffe7f807ffc7fc 0x7ffffcff00fff8ff

def z292 : W := mkw 0x99fff86807fdb410 0x333fff0d00ffb682 0xdffff8f807fffe3c 0x7bffff1f00ffffc7

def z293 : W := mkw 0xaffbc7fd06f805b0 0x55ff78ffa0df00b6 0x3fffe7ffc7f807ff 0x67fffcfff8ff00ff

def z294 : W := mkw 0x0440c12745a74740 0x80881824e8b4e8e8 0xe200e007c7e7c7c3 0x7c401c00f8fcf8f8

def z295 : W := mkw 0xafbb07fe2efa0ff9 0x55f760ffc5df41ff 0x3fff07fe3ff807fe 0xe7ffe0ffc7ff00ff

def z296 : W := mkw 0x052004a244a24700 0x00a40094489448e0 0xefe0e7e7c7e7c7c3 0x7dfc1cfcf8fcf8f8

def z297 : W := mkw 0x02000210000000a0 0x0040004200000014 0x34000718000007fc 0x068000e3000000ff

def z298 : W := mkw 0x00052822486ade1a 0x0000a504490d5bc3 0xda3ff80000fffe38 0x5b47ff00001fffc7

def z299 : W := mkw 0x0000000000000000 0x0000000000000000 0xca20e00000e7c000 0x59441c00001cf800

def z300 : W := mkw 0x0007286898689c1a 0x0000e50d130d1383 0x1e3f18f838f83e3c 0xc3c7e31f071f07c7

def z301 : W := mkw 0x029003162a120ae9 0x00520062c542415d 0x3fd0071e3f1807fe 0xe7fa00e3c7e300ff

def z302 : W := mkw 0x00d0931420000000 0x001a126284000000 0x01c0070000000000 0x003800e000000000

def z303 : W := mkw 0x0000002248224e1a 0x00000004490449c3 0x1000000000000638 0x02000000000000c7

def z304 : W := mkw 0x00072868d068d412 0x0000e50d1a0d1a82 0xca3ff8e1c0fff801 0x5947ff1c381fff00

def z305 : W := mkw 0x8007286adffffe1a 0x3000e50d5bffffc3 0xde3ff8fffffffe3f 0xfbc7ff1fffffffc7

def z306 : W := mkw 0x02d0d3176b176ae9 0x805a1a62ed62ed5d 0xffd0ff1fff1fffff 0xfffa1fe3ffe3ffff

def z307 : W := mkw 0x89b9000007ddb000 0x3137200000fbb600 0xcbff000007fff800 0x797fe00000ffff00

def z308 : W := mkw 0x00020068d0204412 0x0000400d1a040882 0x000000e1c0000001 0x0000001c38000000

def z309 : W := mkw 0x9dfdfca147fdf500 0xb3bfbf9428ffbea0 0xcbfff8e1c7fff801 0x797fff1c38ffff00

def z310 : W := mkw 0x02930278027804b0 0x0052604f004f0096 0x3fff07f807f807fc 0x67ffe0ff00ff00ff

def z311 : W := mkw 0x996df80005cdb000 0x332dbf0000b9b600 0xc02ff80000e7f800 0x1805ff00001cff00

def z312 : W := mkw 0xad28048004800100 0x55a5009000900020 0x0000000000000000 0x0000000000000000

def z313 : W := mkw 0x0002004890000000 0x0000400912000000 0x040000fff8000007 0x8080001fff000000

def z314 : W := mkw 0xf92f6cc994c99000 0x3f25ed9932993200 0x402f60e1c0e1c001 0x0805ec1c381c3800

def z315 : W := mkw 0x0040810401040040 0x0008102080208008 0x21c00700070001c0 0x243800e000e00038

def z316 : W := mkw 0x7dfffffffdefdf5a 0x8fbfffffffbdfbeb 0xffffffffffffffff 0xffffffffffffffff

def z317 : W := mkw 0x989d380007ddb000 0x3313a70000fbb600 0xc21f180007fff800 0x7843e30000ffff00

def z318 : W := mkw 0x289a025800000000 0x0513404b00000000 0x001f001800000004 0x0003e00300000000

def z319 : W := mkw 0xafbf2ef896f805b0 0x55f7e5df12df00b6 0x3ffffffffff807ff 0xe7ffffffffff00ff

def z320 : W := mkw 0x02d2937efb366efb 0x005a526fdf66cddf 0xbfd09fffff1e3fff 0xf7fa13ffffe3c7ff

def z321 : W := mkw 0x5164fd85b0000000 0x0a2c9fb0b6000000 0x0de0ffe7f8000003 0x81bc1ffcff000000

def z322 : W := mkw 0x99fdf80006d80000 0x133fbf0000db0000 0x0bfff80007f80000 0x617fff0000ff0000

def z323 : W := mkw 0x79fad7dd20000000 0x0f3f5afba4000000 0x0dff07f800000004 0x01bfe0ff00000000

def z324 : W := mkw 0x9bfdf8020fdfbae9 0x337fbf0041fbf75d 0xfbfff80007fffff8 0x7f7fff0000ffffff

def z325 : W := mkw 0x0007286ad86ade1a 0x0000e50d5b0d5bc3 0x542f60fff8e1c63f 0x8a85ec1fff1c38c7

def z326 : W := mkw 0xad2b44e944e94510 0xd5a5689d289d28a2 0x402f60e1c0e1c001 0x0805ec1c381c3800

def z327 : W := mkw 0x02d0931628020ae9 0x005a1262c500415d 0x3dd09f1e380007fe 0x87ba13e3c70000ff

def z328 : W := mkw 0x1564fda745a7f740 0xa2ac9fb4e8b4fee8 0xefe0ffe7c7e7ffc3 0x7dfc1ffcf8fcfff8

def z329 : W := mkw 0x0003006800680410 0x0000600d000d0082 0x002f00e000e00000 0x0005e01c001c0000

def z330 : W := mkw 0x99f8d00007952000 0x333f1a0000f2a400 0xcbe0e00007e7c000 0x797c1c0000fcf800

def z331 : W := mkw 0x860100220ffe2ff9 0x50c0200441ffc5ff 0xb200000007fe3ff8 0x7640000000ffc7ff

def z332 : W := mkw 0x020100224b7efefb 0x00402004496fdfdf 0xf200000007fffff8 0x7e40000000ffffff

def z333 : W := mkw 0x0000000000000000 0x0000000000000000 0x0c20e0e7c0000003 0x01841c1cf8000000

def z334 : W := mkw 0x1044f802d907fa0a 0x22089f005b20ff41 0xc000f807f807f803 0x98001f00ff00ff00

def z335 : W := mkw 0xb9fffed807ddb000 0x373fffdb00fbb600 0xcffffff807fff804 0x79ffffff00ffff00

def z336 : W := mkw 0x02973a58ba58b8bb 0x0052e74b174b1717 0x101f18183818383c 0x8203e30307030707

def z337 : W := mkw 0xba9f3a580258b0b0 0x7753e74b004b1616 0x101f18180018383c 0x0203e30300030707

def z338 : W := mkw 0x0007284890489012 0x0000e50912091202 0x000f000000000000 0x0001e00000000000

def z339 : W := mkw 0xafbb06fa0efa0fb8 0x55f760df41df41f7 0xbfff9ffe3ffe3ffe 0xf7fff3ffc7ffc7ff

def z340 : W := mkw 0x0040810609060a48 0x00081020c120c149 0xbfd09f1e3f1e3ffe 0xf7fa13e3c7e3c7ff

def z341 : W := mkw 0xfdfffffdb4e80510 0x5fbfffffb69d00a2 0x0dfffffff8e00007 0x81bfffffff1c0000

def z342 : W := mkw 0x0006284890000000 0x0000c50912000000 0x002f60e1c0000001 0x0005ec1c38000000

def z343 : W := mkw 0x99fdf82247fff600 0x333fbf0448fffec0 0xcffff8e7c7fffe03 0x79ffff1cf8ffffc0

def z344 : W := mkw 0x05276ce9d4e9d512 0x80a4ed9d3a9d3aa2 0x402f60e1c0e1c001 0x0805ec1c381c3800

def z345 : W := mkw 0x0400002245a74740 0x8080000448b4e8e8 0xee20e0e7c7e7c7c3 0x7dc41c1cf8fcf8f8

def z346 : W := mkw 0xaff89794279421e1 0x55ff12f284f2843c 0x21c00700070001c0 0x243800e000e00038

def z347 : W := mkw 0x0003004800480010 0x0000600900090002 0x101f00180018003c 0x0203e00300030007

def z348 : W := mkw 0x820100020fdfbae9 0x3040200041fbf75d 0xf200000007fffff8 0x7e40000000ffffff

def z349 : W := mkw 0x02d090020b162ae9 0x005a12004162c55d 0xbbd09800071e3ff8 0x777a130000e3c7ff

def z350 : W := mkw 0x0006286ad0224600 0x0000c50d5a0448c0 0xce3ff8fff8e7c607 0xd9c7ff1fff1cf8c0

def z351 : W := mkw 0x5564fda7f5a74740 0x8aac9fb4feb4e8e8 0xefe0ffe7ffe7c7c3 0xfdfc1ffcfffcf8f8

def z352 : W := mkw 0x992d680004c99000 0x3325ad0000993200 0xca3ff80000fff800 0x5947ff00001fff00

def z353 : W := mkw 0x02972a7ada7adeba 0x0052e54f5b4f5bd7 0xffffffffffffffff 0xffffffffffffffff

def z354 : W := mkw 0x1044f80000000000 0x02089f0000000000 0x0000f80000000000 0x00001f0000000000

def z355 : W := mkw 0x02901210221020a1 0x0052024204420414 0x0000000000000000 0x0000000000000000

def z356 : W := mkw 0x792f6ce9d068d412 0x0f25ed9d3a0d1a82 0x402f60e1c0e1c001 0x0805ec1c381c3800

def z357 : W := mkw 0x05276cebdcebdf1a 0x80a4ed9d7b9d7be3 0xde3ff8fff8fffe3f 0xdbc7ff1fff1fffc7

def z358 : W := mkw 0x02d09314231420e1 0x005a12628462841c 0xabd09f00071e39c0 0x757a13e000e3c738

def z359 : W := mkw 0x9bfffb7efffffefb 0x337fff6fdfffffdf 0xffffffffffffffff 0xffffffffffffffff

def z360 : W := mkw 0x0006286ad822de1a 0x0000c50d5b045bc3 0xd400f8fff807fe3f 0x9a801f1fff00ffc7

def z361 : W := mkw 0x7bf8d7972b162ae9 0x0f7f1af2e562c55d 0xbfd09f1e3f1e3ffe 0xf7fa13e3c7e3c7ff

def z362 : W := mkw 0x0562c5efdda74f5a 0x80ac58bdfbb4e9eb 0xffe0e7ffffe7c7ff 0xfffc1cfffffcf8ff

def z363 : W := mkw 0x0200000208020ae9 0x004000004100415d 0x30000000000007f8 0x06000000000000ff

def z364 : W := mkw 0x03f0d7972b162ae9 0x007e1af2e562c55d 0xbff0ffffff1e3fff 0xf7fe1fffffe3c7ff

def z365 : W := mkw 0x789f3a7af86ade1a 0x0f13e74f5f0d5bc3 0xde3ff8fff8fffe3f 0xdbc7ff1fff1fffc7

def z366 : W := mkw 0x59fcf905b0000000 0x0b3f9f20b6000000 0x09fff807f8000003 0x813fff00ff000000

def z367 : W := mkw 0x79feffdfb1060240 0x0f3fdffbf620c048 0xafffffffff0607c7 0xf5ffffffffe0c0f8

def z368 : W := mkw 0x8161c00007ddb000 0x302c380000fbb600 0xcbe0e00007fff800 0x797c1c0000ffff00

def z369 : W := mkw 0x040004a000200500 0x00800094000400a0 0x240007e0000007c0 0x048000fc000000f8

def z370 : W := mkw 0x79feffdfb8020a08 0x0f3fdffbf7004141 0x9ffffffff81e3e3f 0xd3ffffffff03c7c7

def z371 : W := mkw 0x00d6bb5cb0000000 0x001ad76b96000000 0x0dfffffff8000007 0x81bfffffff000000

def z372 : W := mkw 0x024081060b162ae9 0x00481020c162c55d 0xbfc08706071e3ffa 0x77f810e0c0e3c7ff

def z373 : W := mkw 0xafffbffefffefffb 0x55fff7ffdfffdfff 0xffffffffffffffff 0xffffffffffffffff

def z374 : W := mkw 0x79fffffdb0680410 0x0f3fffffb60d0082 0x1ffffffff8f8063f 0xc3ffffffff1f00c7

def z375 : W := mkw 0x7ffeffffffb76fe9 0x8fffdffffff6edfd 0xffffffffffffffff 0xffffffffffffffff

def z376 : W := mkw 0x02d093162b162ae9 0x005a1262c562c55d 0xb3c00700071e3ff8 0x767800e000e3c7ff

def z377 : W := mkw 0x0560c58505850140 0x80ac18b0a0b0a028 0x2de0e7e7c70001c3 0x25bc1cfcf8e00038

def z378 : W := mkw 0x992d680007ddb000 0x3325ad0000fbb600 0xc22f600007fff800 0x7845ec0000ffff00

def z379 : W := mkw 0x260207fe28220ff9 0x44c040ffc50441ff 0x340007fe380007fe 0x868000ffc70000ff

def z380 : W := mkw 0x10d4f8000315b000 0x221a9f000062b600 0xcbd0f800071ff800 0x797a1f0000e3ff00

def z381 : W := mkw 0x0160c58500000000 0x002c18b0a0000000 0x01c0070000000000 0x003800e000000000

def z382 : W := mkw 0x0560c5a745a74740 0x80ac18b4e8b4e8e8 0xc020e0e7c0e7c003 0x18041c1cf81cf800

def z383 : W := mkw 0x000728489848981a 0x0000e50913091303 0xda3ff81838fff83c 0xdb47ff03071fff07

def z384 : W := mkw 0x0165e80005cd9000 0x002cbd0000b9b200 0xcbfff80007fff800 0x797fff0000ffff00

def z385 : W := mkw 0x000428009800980a 0x0000850013001301 0x0000180038003800 0x8000030007000700

def z386 : W := mkw 0x0040810601060240 0x00081020c020c048 0x8000800600060002 0x10001000c000c000

def z387 : W := mkw 0x0120000004800000 0x0024000000900000 0x0be0000007e00000 0x617c000000fc0000

def z388 : W := mkw 0x989f386ada7afe1a 0x3313e70d5b4f5fc3 0xde3ff8fff8fffe3f 0xdbc7ff1fff1fffc7

def z389 : W := mkw 0x029012102a1028a9 0x0052024205420515 0x3fd01f183f183ffc 0xe7fa03e307e307ff

def z390 : W := mkw 0x0560c02245a74740 0x80ac180448b4e8e8 0xebe0e00007e7c7c0 0x7d7c1c0000fcf8f8

def z391 : W := mkw 0x6000079520000000 0x0c0000f2a4000000 0x0000070000000000 0x000000e000000000

def z392 : W := mkw 0xbffffffe2fffbff9 0x77ffffffc5fff7ff 0xfffffffe3ffffffe 0xffffffffc7ffffff

def z393 : W := mkw 0x99fdf90747dff240 0xb33fbf20e8fbfe48 0xcbfff807c7fff803 0x797fff00f8ffff00

def z394 : W := mkw 0x52d4fb17bb162ae9 0x0a5a9f62f762c55d 0xbfd0ff1fff1e3fff 0xf7fa1fe3ffe3c7ff

def z395 : W := mkw 0x19fcf8000105b000 0x233f9f000020b600 0xc9fff8000007f800 0x193fff000000ff00

def z396 : W := mkw 0x02d093366b366ee9 0x005a1266cd66cddd 0xfff0ffffffffffff 0xfffe1fffffffffff

def z397 : W := mkw 0xf9fffcc997ddb000 0x3f3fff9932fbb600 0xcbfff8e1c7fff801 0x797fff1c38ffff00

def z398 : W := mkw 0x0007286ad06ad612 0x0000e50d5a0d5ac2 0xce2fe0e7c0e7c603 0x59c5fc1cf81cf8c0

def z399 : W := mkw 0x80d1900007ddb000 0x301a320000fbb600 0xcbd0980007fff800 0x797a130000ffff00

def z400 : W := mkw 0x1bfcfb162b162ae9 0x037f9f62c562c55d 0xbfffff1e3f1e3ffe 0xf7ffffe3c7e3c7ff

def z401 : W := mkw 0x89bf286adefade1a 0x1137e50d5bdf5bc3 0xdffff8fffffffe3f 0xfbffff1fffffffc7

def z402 : W := mkw 0x02d09314231420e1 0x005a12628462841c 0x2dd09f1e3f0001c6 0xa5ba13e3c7e00038

def z403 : W := mkw 0x00052822406ad600 0x0000a504480d5ac0 0xce3ff8e7c0fffe03 0x59c7ff1cf81fffc0

def z404 : W := mkw 0x22020258000000b0 0x4440404b00000016 0x100000180000003c 0x0200000300000007

def z405 : W := mkw 0x0003006a406a4610 0x0000600d480d48c2 0xde3fe0ffc0ffc63f 0x5bc7fc1ff81ff8c7

def z406 : W := mkw 0x792e6cc990000000 0x0f25cd9932000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z407 : W := mkw 0x0000002240224600 0x00000004480448c0 0x040000e7c0000603 0x0080001cf80000c0

def z408 : W := mkw 0x5004680190000000 0x0a008d0032000000 0x00006001c0000001 0x00000c0038000000

def z409 : W := mkw 0xae9b027806f805b0 0x55d3604f00df00b6 0x321f001807f807fc 0x6643e00300ff00ff

def z410 : W := mkw 0x60020258b0000000 0x0c00404b16000000 0x0000001838000004 0x8000000307000000

def z411 : W := mkw 0xaff8c795079501e0 0xd5ff18f2a0f2a03c 0x21c00700070001c0 0x243800e000e00038

def z412 : W := mkw 0x00d0931423142000 0x001a126284628400 0x8fd09f1e3f1e3806 0xf1fa13e3c7e3c700

def z413 : W := mkw 0x0004280000000000 0x0000850000000000 0x083ff80000000000 0x0107ff0000000000

def z414 : W := mkw 0x0520048004800100 0x00a4009000900020 0x21c00700070001c0 0x243800e000e00038

def z415 : W := mkw 0x780e284890000000 0x0f01c50912000000 0x000f000000000000 0x0001e00000000000

def z416 : W := mkw 0x060007b768224fe9 0x80c000f6ed0449fd 0x340007fff80007ff 0x868000ffff0000ff

def z417 : W := mkw 0x192c680000000000 0x03258d0000000000 0x002f600000000000 0x0005ec0000000000

def z418 : W := mkw 0xaf2b06f804e805b0 0x55e560df009d00b6 0x342f07f800e007fc 0x0685e0ff001c00ff

def z419 : W := mkw 0x79feffddb5850000 0x0f3fdffbb6b0a000 0xcfffffffffe7c007 0xf9fffffffffcf800

def z420 : W := mkw 0x9df8d58507952140 0xb3bf1ab0a0f2a428 0x21c00700070001c0 0x243800e000e00038

def z421 : W := mkw 0xafbf2ef89ef89dba 0x55f7e5df13df13b7 0x3fff1ff83ff83ffc 0xe7ffe3ff07ff07ff

def z422 : W := mkw 0xfbffffdfbfdfbae9 0x3f7ffffbf7fbf75d 0xffffffffffffffff 0xffffffffffffffff

def z423 : W := mkw 0xabbb06d8025800b0 0x557760db004b0016 0x1dff07f80018003c 0x03bfe0ff00030007

def z424 : W := mkw 0x0560c5a745a74740 0x80ac18b4e8b4e8e8 0x25c007e7c70007c3 0x24b800fcf8e000f8

def z425 : W := mkw 0x89bd280006d89000 0x1137a50000db1200 0xcbfff80007fff800 0x797fff0000ffff00

def z426 : W := mkw 0x1044f9062907ba49 0x22089f20c520f749 0xc000f8063807f802 0x98001f00c700ff00

def z427 : W := mkw 0x00d7bb7ef86ade1a 0x001af76fdf0d5bc3 0xdffffffff8fffe3f 0xdbffffffff1fffc7

def z428 : W := mkw 0x05f0d7b765a74740 0x80be1af6ecb4e8e8 0xeff0ffffffe7c7c7 0xfdfe1ffffffcf8f8

def z429 : W := mkw 0x60072ffff86ade1a 0x0c00e5ffff0d5bc3 0xde3ffffff8fffe3f 0xdbc7ffffff1fffc7

def z430 : W := mkw 0x9898100002102000 0x3313020000420400 0x0000000000000000 0x0000000000000000

def z431 : W := mkw 0x0560c4a145a54500 0x80ac189428b4a8a0 0xcbe0e0e1c7e7c001 0x797c1c1c38fcf800

def z432 : W := mkw 0x052044a344a34700 0x80a40894689468e0 0xce20e0e7c0e7c603 0x59c41c1cf81cf8c0

def z433 : W := mkw 0x0000000000000000 0x0000000000000000 0x8a109800001e3800 0x514213000003c700

def z434 : W := mkw 0xafffefffdfffdffa 0xd5fffdfffbfffbff 0xffffffffffffffff 0xffffffffffffffff

def z435 : W := mkw 0x0000400140014000 0x8000080028002800 0x40006001c001c001 0x08000c0038003800

def z436 : W := mkw 0xaa9b12582a5828b9 0x5553624b054b0517 0x101f18183818383c 0x8203e30307030707

def z437 : W := mkw 0x07f097b62fb62fe9 0x00fe12f6c5f6c5fd 0xbff09ffe3ffe3ffe 0xf7fe13ffc7ffc7ff

def z438 : W := mkw 0x0047a96ed96ede5a 0x0008f52ddb2ddbcb 0xffffffffffffffff 0xffffffffffffffff

def z439 : W := mkw 0x79fefffff0224600 0x0f3fdffffe0448c0 0xcffffffff8e7c607 0xd9ffffffff1cf8c0

def z440 : W := mkw 0x000100000848981a 0x0000200001091303 0x1000000000183838 0x0200000000030707

def z441 : W := mkw 0x9dfdfd8507ddb140 0xb3bfbfb0a0fbb628 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z442 : W := mkw 0x0000000003142000 0x0000000000628400 0x82000000071e3800 0x7040000000e3c700

def z443 : W := mkw 0x99fdf9062fdfba49 0x333fbf20c5fbf749 0xcbfff8063ffff802 0xf97fff00c7ffff00

def z444 : W := mkw 0xffbf3ef8b6f805b0 0x5ff7e7df16df00b6 0x3fff1ff83ff807fc 0xe7ffe3ff07ff00ff

def z445 : W := mkw 0x00042822d822de0a 0x000085045b045bc1 0xce20f8e7f8e7fe03 0xd9c41f1cff1cffc0

def z446 : W := mkw 0x052044a345a74740 0x80a4089468b4e8e8 0xe22060e1c7e7c7c1 0x7c440c1c38fcf8f8

def z447 : W := mkw 0x9d6deda745efd740 0xb3adbdb4e8bdfae8 0xefefe7e7c7e7c7c3 0x7dfdfcfcf8fcf8f8

def z448 : W := mkw 0x79be3ed8b0000000 0x0f37c7db16000000 0x0dff1ff838000004 0x81bfe3ff07000000

def z449 : W := mkw 0x29bb06f800680410 0x053760df000d0082 0x1fff07f800f8063c 0x43ffe0ff001f00c7

def z450 : W := mkw 0x7ffefffdb02005b0 0x4fffdfffb60400b6 0x3dfffffff80007ff 0x87bfffffff0000ff

def z451 : W := mkw 0x02d093142b1428e9 0x005a12628562851d 0x31d01f183f1839fc 0xa63a03e307e3073f

def z452 : W := mkw 0x029012122a122aa9 0x0052024245424555 0x9e10981e381e3e3e 0xd3c21303c703c7c7

def z453 : W := mkw 0x26000690000001a0 0x44c000d200000034 0x20000700000001c0 0x040000e000000038

def z454 : W := mkw 0x9bf8d3162f972ae9 0x337f1a62c5f2e55d 0xbfd09f1e3f1e3ffe 0xf7fa13e3c7e3c7ff

def z455 : W := mkw 0x99fdf80004c99000 0x333fbf0000993200 0x49fff80000e1c000 0x093fff00001c3800

def z456 : W := mkw 0x9bfdfa1007ddb0a0 0x337fbf4200fbb614 0xffffff1807fffffc 0x7fffffe300ffffff

def z457 : W := mkw 0xaff897962f962be9 0x55ff12f2c5f2c57d 0xbfd09f1e3f1e3ffe 0xf7fa13e3c7e3c7ff

def z458 : W := mkw 0x0007286ad86ade1a 0x0000e50d5b0d5bc3 0x141f18fff8183e3f 0x8283e31fff0307c7

def z459 : W := mkw 0x79feffdff802da0a 0x0f3fdffbff005b41 0xcdfffffff807f807 0x99bfffffff00ff00

def z460 : W := mkw 0xfffffffff7ff47f0 0xdffffffffeffe8fe 0xffffffffffffc7ff 0xfffffffffffff8ff

def z461 : W := mkw 0x79feffddb0000000 0x0f3fdffbb6000000 0x01ef67e1c0000001 0x003decfc38000000

def z462 : W := mkw 0x7d2e6ce9d4a14500 0x8fa5cd9d3a9428a0 0x402f60e1c0e1c001 0x0805ec1c381c3800

def z463 : W := mkw 0x020000020b162ae9 0x004000004162c55d 0xbe10981e3f1e3ffe 0xf7c21303c7e3c7ff

def z464 : W := mkw 0x8929000004c80000 0x1125200000990000 0x002f000000e00000 0x0005e000001c0000

def z465 : W := mkw 0x800100000258b000 0x30002000004b1600 0x0000000000183800 0x0000000000030700

def z466 : W := mkw 0x2dba06f804a00500 0x05b740df009400a0 0x2fff07f807e007c4 0x65ffe0ff00fc00f8

def z467 : W := mkw 0x00052822d86ade1a 0x0000a5045b0d5bc3 0xd200f807f8fffe3b 0xda401f00ff1fffc7

def z468 : W := mkw 0x0040900001042000 0x0008120000208400 0x8000980000063800 0x100013000000c700

def z469 : W := mkw 0xaa9b0278027804b0 0x5553604f004f0096 0x1e3f00f800f8063c 0x43c7e01f001f00c7

def z470 : W := mkw 0x99fdf90607dfb240 0x333fbf20c0fbf648 0xefffff0607ffffc2 0x7dffffe0c0fffff8

def z471 : W := mkw 0xffbf6ef996f805b0 0x5ff7eddf32df00b6 0x3fff67f9c7f807fd 0x67ffecff38ff00ff

def z472 : W := mkw 0x05f0d5a747b76740 0x80be1ab4e8f6ece8 0xeff0ffe7c7ffffc3 0x7dfe1ffcf8fffff8

def z473 : W := mkw 0x260207ff402247f0 0xc4c040ffe80448fe 0x340007ffc00007ff 0x068000fff80000ff

def z474 : W := mkw 0xfff8d795269001a0 0x5fff1af2a4d20034 0x21c00700070001c0 0x243800e000e00038

def z475 : W := mkw 0x8761c5a747ff47f0 0xd0ec38b4e8ffe8fe 0xffe0e7e7c7ffc7fb 0x7ffc1cfcf8fff8ff

def z476 : W := mkw 0x79feffdfb9062a49 0x0f3fdffbf720c549 0x8dfffffff8063807 0x91bfffffff00c700

def z477 : W := mkw 0x640207fff0224740 0x8c8040fffe0448e8 0x240007fff80007c7 0x848000ffff0000f8

def z478 : W := mkw 0x29fac7dd00000000 0x053f58fba0000000 0x0dffe7ffc0000007 0x01bffcfff8000000

def z479 : W := mkw 0xad2b04e804e80510 0x55a5609d009d00a2 0x2fef07e007e007c0 0x65fde0fc00fc00f8

def z480 : W := mkw 0x00052802084a9a08 0x0000a50041095341 0xde3ff81e38fffe3e 0xdbc7ff03c71fffc7

def z481 : W := mkw 0x0000000208020a08 0x0000000041004141 0x1400001e3800063e 0x82800003c70000c7

def z482 : W := mkw 0x02d092102b1428a9 0x005a124205628515 0x9bd098183f1e383c 0xf37a130307e3c707

def z483 : W := mkw 0x0007284890489000 0x0000e50912091200 0xce3ff8fff8fff807 0xd9c7ff1fff1fff00

def z484 : W := mkw 0x40000105b0000000 0x08000020b6000000 0x00000007f8000003 0x80000000ff000000

def z485 : W := mkw 0x79f8d79520000000 0x0f3f1af2a4000000 0x0de0e7e7c0000003 0x01bc1cfcf8000000

def z486 : W := mkw 0x044085a741264740 0x808810b4e824c8e8 0xafc087e7c70607c3 0x75f810fcf8e0c0f8

def z487 : W := mkw 0x2bfa97de2b162ae9 0x057f52fbc562c55d 0xbfff9ffe3f1e3ffe 0xf7fff3ffc7e3c7ff

def z488 : W := mkw 0x79be7ed9b0000000 0x0f37cfdb36000000 0x003f78f9f8000005 0x8007ef1f3f000000

def z489 : W := mkw 0x26072efad86adfba 0x44c0e5df5b0d5bf7 0xfe3ffffff8ffffff 0xdfc7ffffff1fffff

def z490 : W := mkw 0xaff8c7b747b747e0 0xd5ff18f6e8f6e8fc 0xefe0e7e7c7e7c7c3 0x7dfc1cfcf8fcf8f8

def z491 : W := mkw 0xf9feffddb7952000 0x3f3fdffbb6f2a400 0x0dffffffff000007 0xa1bfffffffe00000

def z492 : W := mkw 0x99bd780006d9b000 0x3337af0000db3600 0x403f780000f9f800 0x0807ef00001f3f00

def z493 : W := mkw 0x7dfefffff0224740 0x8fbfdffffe0448e8 0x2dfffffff80007c7 0x85bfffffff0000f8

def z494 : W := mkw 0x8561c5a747fff740 0xb0ac38b4e8fffee8 0xefe0e7e7c7ffffc3 0x7dfc1cfcf8fffff8

def z495 : W := mkw 0x980d280000489000 0x3301a50000091200 0x000f000000000000 0x0001e00000000000

def z496 : W := mkw 0x02000210280008a9 0x0040004205000115 0x100000183800003c 0x8200000307000007

def z497 : W := mkw 0x292a04c800000000 0x0525409900000000 0x002f00e000000000 0x0005e01c00000000

def z498 : W := mkw 0x9bf8d314279520e1 0x337f1a6284f2a41c 0x21c00700070001c0 0x243800e000e00038

def z499 : W := mkw 0x98ddf800035db000 0x331bbf00006bb600 0xc01ff800001ff800 0x1803ff000003ff00

def z500 : W := mkw 0x2dfac7ff45a74740 0x85bf58ffe8b4e8e8 0xefffe7ffc7e7c7c7 0x7dfffcfff8fcf8f8

def z501 : W := mkw 0x02d09316231622e1 0x005a1262c462c45c 0xafc08706070607c2 0x75f810e0c0e0c0f8

def z502 : W := mkw 0x0566edefd5a74740 0x80acddbdfab4e8e8 0xefffffffffe7c7c7 0xfdfffffffffcf8f8

def z503 : W := mkw 0x0440c5a741274740 0x808818b4e824e8e8 0xe400e7e7c007c7c3 0x1c801cfcf800f8f8

def z504 : W := mkw 0x0040910420000000 0x0008122084000000 0x0000980638000002 0x80001300c7000000

def z505 : W := mkw 0x0400058500000140 0x808000b0a0000028 0x20000700000001c0 0x040000e000000038

def z506 : W := mkw 0x29b8069000000000 0x053700d200000000 0x01c0070000000000 0x003800e000000000

def z507 : W := mkw 0x7d6eedefd5a74740 0x8fadddbdfab4e8e8 0xefefe7e7c7e7c7c3 0x7dfdfcfcf8fcf8f8

def z508 : W := mkw 0x792e6fddb0000000 0x0f25cdfbb6000000 0x042f67fff8000007 0x8085ecffff000000

def z509 : W := mkw 0x7928448100000000 0x0f25089020000000 0x0000000000000000 0x0000000000000000

def z510 : W := mkw 0x0040800001040000 0x0008100000208000 0x8bc0800007060000 0x7178100000e0c000

def z511 : W := mkw 0xafbb06f806f805b0 0x55f760df00df00b6 0x21ef07e007e001c0 0x243de0fc00fc0038

def z512 : W := mkw 0xafbb06d806d801b0 0x55f760db00db0036 0x31df0718071801fc 0x263be0e300e3003f

def z513 : W := mkw 0x0007286ad86ade1a 0x0000e50d5b0d5bc3 0xc02ff8e7f8e7f803 0x9805ff1cff1cff00

def z514 : W := mkw 0x02d093162b162ae9 0x005a1262c562c55d 0x9010981e381e383e 0x92021303c703c707

def z515 : W := mkw 0x5040d10520000000 0x0a081a20a4000000 0x0000000000000000 0x0000000000000000

def z516 : W := mkw 0x86d193362ffe2ff9 0x50da3266c5ffc5ff 0xbfd09f1e3ffe3ffe 0xf7fa13e3c7ffc7ff

def z517 : W := mkw 0x620207dfb8020ae9 0x0c4040fbf700415d 0x340007fff80007ff 0x868000ffff0000ff

def z518 : W := mkw 0x0560c5a740224740 0x80ac18b4e80448e8 0x2de0e7e7c00007c3 0x05bc1cfcf80000f8

def z519 : W := mkw 0x0160c58741074240 0x802c18b0e820e848 0xcde0e7e7c007c003 0x19bc1cfcf800f800

def z520 : W := mkw 0x02000000031420e1 0x004000000062841c 0x20000000070001c0 0x2400000000e00038

def z521 : W := mkw 0x79fefffff8224e1a 0x0f3fdfffff0449c3 0x1dfffffff800063f 0x83bfffffff0000c7

def z522 : W := mkw 0x02d093162b162ae9 0x005a1262c562c55d 0xa1c09f063f0639c2 0xb43813e0c7e0c738

def z523 : W := mkw 0x19fcf80003142000 0x033f9f0000628400 0x8bfff800071e3800 0x717fff0000e3c700

def z524 : W := mkw 0x9045f80007ddb000 0x3208bf0000fbb600 0xc200f80007fff800 0x78401f0000ffff00

def z525 : W := mkw 0x82d193162fdfbae9 0x305a3262c5fbf75d 0xffd09f1e3ffffffe 0xfffa13e3c7ffffff

def z526 : W := mkw 0x0003006ad86a4e1a 0x0000600d5b0d49c3 0x1e3f00fff8f8063f 0xc3c7e01fff1f00c7

def z527 : W := mkw 0x0400002240224740 0x80800004480448e8 0x20000000000007c0 0x04000000000000f8

def z528 : W := mkw 0x0561c5a74defdf5a 0x80ac38b4e9bdfbeb 0xffe0e7e7c7fffffb 0x7ffc1cfcf8ffffff

def z529 : W := mkw 0x79fefcc990000000 0x0f3fdf9932000000 0x09fff8e1c0000001 0x013fff1c38000000

def z530 : W := mkw 0x0000058500000000 0x000000b0a0000000 0x040007e7c0000003 0x008000fcf8000000

def z531 : W := mkw 0xafb9069006d801a0 0x55f720d200db0034 0x2bff070007f801c0 0x657fe0e000ff0038

def z532 : W := mkw 0x00d0931621060240 0x001a1262c420c048 0xafd09f1e3f0607c6 0xf5fa13e3c7e0c0f8

def z533 : W := mkw 0x0160c58505850000 0x002c18b0a0b0a000 0xcfe0e7e7c7e7c003 0x79fc1cfcf8fcf800

def z534 : W := mkw 0x0560c58745874340 0x80ac18b0e8b0e868 0xe1c0e707c707c1c3 0x3c381ce0f8e0f838

def z535 : W := mkw 0x5046f94db0000000 0x0a08df29b6000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z536 : W := mkw 0x792f6cebd86ade1a 0x0f25ed9d7b0d5bc3 0xde3ff8fff8fffe3f 0xdbc7ff1fff1fffc7

def z537 : W := mkw 0x9addbb162b5ebae9 0x335bb762c56bd75d 0xbfdf9f1e3f1e3ffe 0xf7fbf3e3c7e3c7ff

def z538 : W := mkw 0x272206f804a005b0 0x44e440df009400b6 0x3fe007f807e007fc 0x67fc00ff00fc00ff

def z539 : W := mkw 0x0000000200020200 0x0000000040004040 0x8e00800600060602 0x51c01000c000c0c0

def z540 : W := mkw 0x000200489800081a 0x0000400913000103 0x100000183800003c 0x8200000307000007

def z541 : W := mkw 0x0040d10769076a49 0x80081a20ed20ed49 0xc000f807f807f803 0x98001f00ff00ff00

def z542 : W := mkw 0x8691023006f805b0 0x50d2204600df00b6 0x3fd0071807f807fc 0x67fa00e300ff00ff

def z543 : W := mkw 0x0120048000000000 0x0024009000000000 0x0de007e000000000 0x01bc00fc00000000

def z544 : W := mkw 0x5047f96ff86ade1a 0x0a08ff2dff0d5bc3 0xde3ff8fff8fffe3f 0xdbc7ff1fff1fffc7

def z545 : W := mkw 0xbff8d690079521a0 0x77ff1ad200f2a434 0x21c00700070001c0 0x243800e000e00038

def z546 : W := mkw 0x0000000008000808 0x0000000001000101 0x101018183818383c 0x8202030307030707

def z547 : W := mkw 0xaffb97fc27fc25f1 0x55ff72ff84ff84be 0x3fff07f807f807fc 0x67ffe0ff00ff00ff

def z548 : W := mkw 0x79ffffddb848981a 0x0f3ffffbb7091303 0x1dfffffff818383f 0x83bfffffff030707

def z549 : W := mkw 0x99fdf8020fdfba08 0x333fbf0041fbf741 0xdffff81e3ffffe3e 0xfbffff03c7ffffc7

def z550 : W := mkw 0xad2b04e804e80510 0x55a5609d009d00a2 0x1e3f00f800f8063c 0x43c7e01f001f00c7

def z551 : W := mkw 0x7df8d7b765a74740 0x8fbf1af6ecb4e8e8 0xefe0e7e7c7e7c7c3 0x7dfc1cfcf8fcf8f8

def z552 : W := mkw 0x9dfdfca007fdb500 0x33bfbf9400ffb6a0 0xefffffe007ffffc0 0x7dfffffc00fffff8

def z553 : W := mkw 0x01f0d79520000000 0x003e1af2a4000000 0x0df0fffff8000007 0x81be1fffff000000

def z554 : W := mkw 0x6162c7ddb0000000 0x0c2c58fbb6000000 0x0de0e7fff8000007 0x81bc1cffff000000

def z555 : W := mkw 0x0000010628020a49 0x00000020c5004149 0x0000000638000002 0x80000000c7000000

def z556 : W := mkw 0x99bd680006d99000 0x3337ad0000db3200 0x4bff600007f9c000 0x697fec0000ff3800

def z557 : W := mkw 0x0090121020000000 0x0012024204000000 0x0010181838000004 0x8002030307000000

def z558 : W := mkw 0x796eedcd90000000 0x0f2dddb9b2000000 0x0defe7e7c0000003 0x01bdfcfcf8000000

def z559 : W := mkw 0x996de80005cd9000 0x332dbd0000b9b200 0xcbefe00007e7c000 0x797dfc0000fcf800

def z560 : W := mkw 0xfdfffffff7fff740 0xbfbffffffefffee8 0xefffffffffffffc7 0xfdfffffffffffff8

def z561 : W := mkw 0x0000002240224600 0x00000004480448c0 0xc200000000e7c600 0x58400000001cf8c0

def z562 : W := mkw 0x02d4bb16fb16faeb 0x005a9762df62df5d 0xffd0ff1fff1fffff 0xfffa1fe3ffe3ffff

def z563 : W := mkw 0xafbb06fa47ff47f0 0xd5f760df48ffe8fe 0xffff07f807ffc7fc 0x7fffe0ff00fff8ff

def z564 : W := mkw 0x020003162b162ae9 0x00400062c562c55d 0xb600071e3f1e3ffe 0xf6c000e3c7e3c7ff

def z565 : W := mkw 0x06000020002005b0 0x40c00004000400b6 0x30000000000007f8 0x06000000000000ff

def z566 : W := mkw 0x99fff868d7fdf412 0x333fff0d1affbe82 0xcbfff8e1c7fff801 0x797fff1c38ffff00

def z567 : W := mkw 0xafbb07ff46fa47f0 0xd5f760ffe8df48fe 0x3fff07ffc7f807ff 0x67ffe0fff8ff00ff

def z568 : W := mkw 0x00d0931629062a49 0x001a1262c520c549 0x8dd09f1e38063806 0x91ba13e3c700c700

def z569 : W := mkw 0x872104a006f805b0 0x50e4209400df00b6 0x3fe007e007f807f8 0x67fc00fc00ff00ff

def z570 : W := mkw 0x05272ceadceadf1a 0x00a4e59d5b9d5be3 0xffffffffffffffff 0xffffffffffffffff

def z571 : W := mkw 0xbffffefadfffffba 0x77ffffdf5bfffff7 0xffffffffffffffff 0xffffffffffffffff

def z572 : W := mkw 0x060000224fb76fe9 0x80c0000449f6edfd 0xf200000007fffff8 0x7e40000000ffffff

def z573 : W := mkw 0x040004a140204500 0x80800094280408a0 0x000000e1c0000001 0x0000001c38000000

def z574 : W := mkw 0xfd2f6ce994e80510 0x5fa5ed9d329d00a2 0x002f60e1c0e00001 0x0005ec1c381c0000

def z575 : W := mkw 0x2762c7ff45a747f0 0xc4ec58ffe8b4e8fe 0xffe0e7ffc7e7c7ff 0x7ffc1cfff8fcf8ff

def z576 : W := mkw 0x6562c7fff5a74740 0x8cac58fffeb4e8e8 0xefe0e7ffffe7c7c7 0xfdfc1cfffffcf8f8

def z577 : W := mkw 0x00d0900003142000 0x001a120000628400 0x01c0000007000000 0x2038000000e00000

def z578 : W := mkw 0x00072868d068d412 0x0000e50d1a0d1a82 0x4c3ff8fff8e1c007 0x8987ff1fff1c3800

def z579 : W := mkw 0x0003006a086a0e18 0x0000600d410d41c3 0x9e3f98fe38fe3e3e 0xd3c7f31fc71fc7c7

def z580 : W := mkw 0xfa9f3a58b25800b0 0x5f53e74b164b0016 0x101f18183818003c 0x8203e30307030007

def z581 : W := mkw 0x0000000000000000 0x0000000000000000 0x2fc00700070007c0 0x65f800e000e000f8

def z582 : W := mkw 0x07f0d795279521e1 0x80fe1af2a4f2a43c 0x21c00700070001c0 0x243800e000e00038

def z583 : W := mkw 0xafbb06f806f805b0 0x55f760df00df00b6 0x103f00f800f8003c 0x0207e01f001f0007

def z584 : W := mkw 0x8fb9002006f805b0 0x51f7200400df00b6 0x3bff000007f807f8 0x677fe00000ff00ff

def z585 : W := mkw 0x0564eda7dda7df4a 0x80ac9db4fbb4fbe9 0xefe0ffe7ffe7ffc3 0xfdfc1ffcfffcfff8

def z586 : W := mkw 0x07b006b006b005a0 0x00f600d600d600b4 0x3ff007f807f807fc 0x67fe00ff00ff00ff

def z587 : W := mkw 0x0007284a984a9a1a 0x0000e50953095343 0x9e1f981e381e3e3e 0xd3c3f303c703c7c7

def z588 : W := mkw 0x0040910421042041 0x0008122084208408 0x0000000000000000 0x0000000000000000

def z589 : W := mkw 0x0006284a98020a08 0x0000c50953004141 0x9e3ff8fff81e3e3f 0xd3c7ff1fff03c7c7

def z590 : W := mkw 0x7bfeffddb31420e1 0x0f7fdffbb662841c 0x2dffffffff0001c7 0xa5bfffffffe00038

def z591 : W := mkw 0x00010022486ade1a 0x00002004490d5bc3 0xde10981e38fffe3e 0xdbc21303c71fffc7

def z592 : W := mkw 0x0002006ad8224e1a 0x0000400d5b0449c3 0xde20e0fff8e7c63f 0xdbc41c1fff1cf8c7

def z593 : W := mkw 0x7bfeffddba1028a9 0x0f7fdffbb7420515 0x1dfffffff818383f 0x83bfffffff030707

def z594 : W := mkw 0x9bfdfa102fddb8a9 0x337fbf4205fbb715 0xdbfff8183ffff83c 0xfb7fff0307ffff07

def z595 : W := mkw 0x0000002248224e08 0x00000004490449c1 0xde30f8fff8fffe3f 0xdbc61f1fff1fffc7

def z596 : W := mkw 0x100438000000b000 0x2200870000001600 0x0000180000003800 0x0000030000000700

def z597 : W := mkw 0x0560c5a504a00500 0x00ac18b4a09400a0 0x2fe0e7e7c7e007c3 0x65fc1cfcf8fc00f8

def z598 : W := mkw 0x00052802d84ada0a 0x0000a5005b095b41 0xca3ff807f8fff803 0xd947ff00ff1fff00

def z599 : W := mkw 0xa80b004800480010 0x5501600900090002 0x000f000000000000 0x0001e00000000000

def z600 : W := mkw 0x78debb5cb0000000 0x0f1bd76b96000000 0x0ddf9f1e38000006 0x81bbf3e3c7000000

def z601 : W := mkw 0x19fcfb1420000000 0x033f9f6284000000 0x0dffff1e38000006 0x81bfffe3c7000000

def z602 : W := mkw 0x0000010740024240 0x80000020e8004848 0x00000007c0000003 0x00000000f8000000

def z603 : W := mkw 0xaffbc7fd07fd05f0 0xd5ff78ffa0ffa0be 0x3fff07f807f807fc 0x67ffe0ff00ff00ff

def z604 : W := mkw 0x0007286ad86ade1a 0x0000e50d5b0d5bc3 0xd21f181838fffe3c 0xda43e303071fffc7

def z605 : W := mkw 0x7046ffddb0000000 0x0e08dffbb6000000 0x0400fffff8000007 0x80801fffff000000

def z606 : W := mkw 0x00042802d802da0a 0x000085005b005b41 0xde10f81ff81ffe3f 0xdbc21f03ff03ffc7

def z607 : W := mkw 0x0400002004a00500 0x00800004009400a0 0x2200000007e007c0 0x6440000000fc00f8

def z608 : W := mkw 0x79fffffdf068d412 0x0f3fffffbe0d1a82 0x4dfffffff8e1c007 0x89bfffffff1c3800

def z609 : W := mkw 0x99fff8489fddb81a 0x333fff0913fbb703 0xdbfff8183ffff83c 0xfb7fff0307ffff07

def z610 : W := mkw 0x99fdf80007ddb000 0x333fbf0000fbb600 0x01df180007183800 0x203be30000e30700

def z611 : W := mkw 0x01f0d00007952000 0x003e1a0000f2a400 0xcbf0f80007fff800 0x797e1f0000ffff00

def z612 : W := mkw 0x9a9d3a102a58b8a9 0x3353a742054b1715 0x101f18183818383c 0x8203e30307030707

def z613 : W := mkw 0x8899000002580000 0x11132000004b0000 0x001f000000180000 0x0003e00000030000

def z614 : W := mkw 0x03f0d3162f972ae9 0x007e1a62c5f2e55d 0xfff0ff1e3ffffffe 0xfffe1fe3c7ffffff

def z615 : W := mkw 0x00d091062b162a49 0x001a1220c562c549 0x8bd098063f1e3802 0xf17a1300c7e3c700

def z616 : W := mkw 0x0090000002100000 0x0012000000420000 0x0bd0000007180000 0x617a000000e30000

def z617 : W := mkw 0x02973a7afa7afebb 0x0052e74f5f4f5fd7 0xde3ff8fff8fffe3f 0xdbc7ff1fff1fffc7

def z618 : W := mkw 0x19f8d00000000000 0x033f1a0000000000 0x01c0000000000000 0x0038000000000000

def z619 : W := mkw 0x0000010600020240 0x00000020c0004048 0x24000706000007c2 0x048000e0c00000f8

def z620 : W := mkw 0x0166edcd90000000 0x002cddb9b2000000 0x0dfffffff8000007 0x81bfffffff000000

def z621 : W := mkw 0x0240831629060ae9 0x00481062c520c15d 0xbfc0871e3f0607fe 0xf7f810e3c7e0c0ff

def z622 : W := mkw 0x040005a745a74740 0x808000b4e8b4e8e8 0xe60007e7c7e7c7c3 0x7cc000fcf8fcf8f8

def z623 : W := mkw 0xa9bb06d806d80000 0x153760db00db0000 0x0fff07f807f80004 0x61ffe0ff00ff0000

def z624 : W := mkw 0x62d297dfbb162ae9 0x0c5a52fbf762c55d 0xbfd09fffff1e3fff 0xf7fa13ffffe3c7ff

def z625 : W := mkw 0x0120400004810000 0x0024080000902000 0x4020600000e1c000 0x08040c00001c3800

def z626 : W := mkw 0x1044f9074107f240 0xa2089f20e820fe48 0xc000f807c007f803 0x18001f00f800ff00

def z627 : W := mkw 0x0000000240024200 0x0000000048004840 0xc000e007c007c003 0x18001c00f800f800

def z628 : W := mkw 0xbfbf3ef806f8b5b0 0x77f7e7df00df16b6 0x3fff1ff807f83ffc 0x67ffe3ff00ff07ff

def z629 : W := mkw 0x0003006a486ade1a 0x0000600d490d5bc3 0xde3f00f800fffe3c 0x5bc7e01f001fffc7

def z630 : W := mkw 0x0040c10501050040 0x80081820a020a008 0x0000000000000000 0x0000000000000000

def z631 : W := mkw 0x989f38489a58b81a 0x3313e709134b1703 0x101f18183818383c 0x8203e30307030707

def z632 : W := mkw 0x7dfefffdf4a14500 0x8fbfdfffbe9428a0 0x4dfffffff8e1c007 0x89bfffffff1c3800

def z633 : W := mkw 0x0207286adb7efefb 0x0040e50d5b6fdfdf 0xfe3ff8ffffffffff 0xffc7ff1fffffffff

def z634 : W := mkw 0x992f6868d4e9d412 0x3325ed0d1a9d3a82 0x402f60e1c0e1c001 0x0805ec1c381c3800

def z635 : W := mkw 0x09b8000000000000 0x0137000000000000 0x09ff000000000000 0x013fe00000000000

def z636 : W := mkw 0xa60306f806f805b0 0x54c060df00df00b6 0x360007f807f807fc 0x66c000ff00ff00ff

def z637 : W := mkw 0x0567edefd5efd752 0x80acfdbdfabdfaea 0xefefe7e7c7e7c7c3 0x7dfdfcfcf8fcf8f8

def z638 : W := mkw 0x024091062b162ae9 0x00481220c562c55d 0xb20098063f1e3ffa 0xf6401300c7e3c7ff

def z639 : W := mkw 0x0000000201060240 0x000000004020c048 0xa2000000070607c0 0x7440000000e0c0f8

def z640 : W := mkw 0x600204c990000000 0x0c00409932000000 0x000000e1c0000001 0x0000001c38000000

def z641 : W := mkw 0x00010022486ade1a 0x00002004490d5bc3 0xde20e0e7c0fffe3b 0x5bc41c1cf81fffc7

def z642 : W := mkw 0x78defb5db0000000 0x0f1bdf6bb6000000 0x001ff81ff8000007 0x8003ff03ff000000

def z643 : W := mkw 0x0167edefd86ade1a 0x002cfdbdfb0d5bc3 0xdffffffff8fffe3f 0xdbffffffff1fffc7

def z644 : W := mkw 0x9ffdf82007fdb5b0 0x73ffbf0400ffb6b6 0xfbfff80007fffff8 0x7f7fff0000ffffff

def z645 : W := mkw 0x8df9c5a747ff4740 0x91bf38b4e8ffe8e8 0xefffe7e7c7ffc7c3 0x7dfffcfcf8fff8f8

def z646 : W := mkw 0xfffffffffefadfba 0x5fffffffffdf5bf7 0xffffffffffffffff 0xffffffffffffffff

def z647 : W := mkw 0x02d3937e2b7e2ef9 0x005a726fc56fc5df 0xbfff9ffe3ffe3ffe 0xf7fff3ffc7ffc7ff

def z648 : W := mkw 0xadbb04e806f80510 0x55b7609d00df00a2 0x0bff00e007f80000 0x617fe01c00ff0000

def z649 : W := mkw 0x8001000006d80000 0x1000200000db0000 0x0200000007f80000 0x6040000000ff0000

def z650 : W := mkw 0x26d297fe2b362ff9 0x44da52ffc566c5ff 0xbfd09ffe3f1e3ffe 0xf7fa13ffc7e3c7ff

def z651 : W := mkw 0xbfffffff47fff7f0 0xf7ffffffe8fffefe 0xffffffffc7ffffff 0x7ffffffff8ffffff

def z652 : W := mkw 0x8601002247ff47f0 0xd0c0200448ffe8fe 0xf200000007ffc7f8 0x7e40000000fff8ff

def z653 : W := mkw 0x052005a744a24740 0x80a400b4e89448e8 0x2fe007e7c7e007c3 0x65fc00fcf8fc00f8

def z654 : W := mkw 0x0007286ad86ade1a 0x0000e50d5b0d5bc3 0xd22f60e1c0fffe39 0x5a45ec1c381fffc7

def z655 : W := mkw 0x8603006806f805b0 0x50c0600d00df00b6 0x3e3f00f807f807fc 0x67c7e01f00ff00ff

def z656 : W := mkw 0x660207fdb02005b0 0x4cc040ffb60400b6 0x340007fff80007ff 0x868000ffff0000ff

def z657 : W := mkw 0x0006284ad802da0a 0x0000c5095b005b41 0xcc3ff8fff807f807 0x9987ff1fff00ff00

def z658 : W := mkw 0x99fdf80007ddb000 0x333fbf0000fbb600 0x41ef600007e1c000 0x283dec0000fc3800

def z659 : W := mkw 0x240204e800200510 0x4480409d000400a2 0x000000e000000000 0x0000001c00000000

def z660 : W := mkw 0x04072defd86adf5a 0x8080e5bdfb0d5beb 0xfe3ffffff8ffffff 0xdfc7ffffff1fffff

def z661 : W := mkw 0xefbb07fdb6f805b0 0x5df760ffb6df00b6 0x3fff07fffff807ff 0xe7ffe0ffffff00ff

def z662 : W := mkw 0x0160c5a740224600 0x002c18b4e80448c0 0xcfe0e7e7c0e7c603 0x59fc1cfcf81cf8c0

def z663 : W := mkw 0x00d090020b162a08 0x001a12004162c541 0x9fd0981e3f1e3e3e 0xf3fa1303c7e3c7c7

def z664 : W := mkw 0x0040810400000000 0x0008102080000000 0x0dc0870600000002 0x01b810e0c0000000

def z665 : W := mkw 0x02900210021000a0 0x0052004200420014 0x101000180018003c 0x0202000300030007

def z666 : W := mkw 0xffffffffbffe2ff9 0x5ffffffff7ffc5ff 0xbffffffffffe3fff 0xf7ffffffffffc7ff

def z667 : W := mkw 0x0760c7b76da74fe9 0x80ec18f6edb4e9fd 0xffe0e7ffffe7c7ff 0xfffc1cfffffcf8ff

def z668 : W := mkw 0x0000000241074240 0x800000004820e848 0xc00000000007c000 0x180000000000f800

def z669 : W := mkw 0xbffffef806f805b0 0x57ffffdf00df00b6 0x3ffffff807f807fc 0x67ffffff00ff00ff

def z670 : W := mkw 0x0007286890680410 0x0000e50d120d0082 0x1e3ff8fff8f8063f 0xc3c7ff1fff1f00c7

def z671 : W := mkw 0x7bf8d795231420e1 0x0f7f1af2a462841c 0x21c00700070001c0 0x243800e000e00038

def z672 : W := mkw 0x9d2d6ca144e9d500 0xb3a5ad94289d3aa0 0x402f60e1c0e1c001 0x0805ec1c381c3800

def z673 : W := mkw 0x79feffddb0000000 0x0f3fdffbb6000000 0x01df1f1838000004 0x803be3e307000000

def z674 : W := mkw 0x89f9c00007dd0000 0x113f380000fba000 0xcbffe00007ffc000 0x797ffc0000fff800

def z675 : W := mkw 0x1040d00001052000 0x22081a000020a400 0x0000000000000000 0x0000000000000000

def z676 : W := mkw 0x0040910629062a49 0x00081220c520c549 0x9e10981e381e3e3e 0xd3c21303c703c7c7

def z677 : W := mkw 0x89f9900007dc2000 0x113f320000fb8400 0x8bff980007fe3800 0x717ff30000ffc700

def z678 : W := mkw 0x06d097b76b366fe9 0x80da12f6ed66cdfd 0xbfd09fffff1e3fff 0xf7fa13ffffe3c7ff

def z679 : W := mkw 0x0007284ad84ada1a 0x0000e5095b095b43 0xd01ff81ff81ff83f 0x9a03ff03ff03ff07

def z680 : W := mkw 0x02900210021000a0 0x0052004200420014 0x21c00700070001c0 0x243800e000e00038

def z681 : W := mkw 0xf89f3a58b258b000 0x3f13e74b164b1600 0x001f181838183804 0x8003e30307030700

def z682 : W := mkw 0x29fa97dc20000000 0x053f52fb84000000 0x0dff9ffe38000006 0x81bff3ffc7000000

def z683 : W := mkw 0xf9f8d79527952000 0x3f3f1af2a4f2a400 0x01c0070007000000 0x203800e000e00000

def z684 : W := mkw 0x12d4fb162b17bae9 0x225a9f62c562f75d 0xffd0ff1e3f1ffffe 0xfffa1fe3c7e3ffff

def z685 : W := mkw 0xf9ffffddb4c99000 0x3f3ffffbb6993200 0x4dfffffff8e1c007 0x89bfffffff1c3800

def z686 : W := mkw 0x29bf2efad86ade1a 0x0537e5df5b0d5bc3 0xdffffffff8fffe3f 0xdbffffffff1fffc7

def z687 : W := mkw 0x0000100028002809 0x0000020005000501 0x0000180038003800 0x8000030007000700

def z688 : W := mkw 0x189c380000000000 0x0313870000000000 0x001f180000000000 0x0003e30000000000

def z689 : W := mkw 0x0006286ad8224e1a 0x0000c50d5b0449c3 0x1c3ff8fff800063f 0x8387ff1fff0000c7

def z690 : W := mkw 0x02000314200000e1 0x004000628400001c 0x20000700000001c0 0x040000e000000038

def z691 : W := mkw 0x029012122b162ae9 0x005202424562c55d 0xb21018183f1e3ffc 0xf642030307e3c7ff

def z692 : W := mkw 0x0040910629062a49 0x00081220c520c549 0xafc09f063f063fc2 0xf5f813e0c7e0c7f8

def z693 : W := mkw 0x79f8d79520000000 0x0f3f1af2a4000000 0x0dd09f1e38000006 0x81ba13e3c7000000

def z694 : W := mkw 0x1004680000019000 0x22008d0000003200 0x400060000001c000 0x08000c0000003800

def z695 : W := mkw 0xafb80690069001a0 0x55f700d200d20034 0x3fd00718071807fc 0x67fa00e300e300ff

def z696 : W := mkw 0xafb806b006b005a0 0x55f700d600d600b4 0x2fe007e007e007c0 0x65fc00fc00fc00f8

def z697 : W := mkw 0x0160c00005850000 0x002c180000b0a000 0x01c0000007000000 0x2038000000e00000

def z698 : W := mkw 0x0047b96ef96efe5b 0x0008f72ddf2ddfcb 0xde3ff8fff8fffe3f 0xdbc7ff1fff1fffc7

def z699 : W := mkw 0x0560c58705870340 0x80ac18b0e0b0e068 0xafc08706070607c2 0x75f810e0c0e0c0f8

def z700 : W := mkw 0x1164f8000585b000 0x222c9f0000b0b600 0xcbe0f80007e7f800 0x797c1f0000fcff00

def z701 : W := mkw 0xfbffffddb25800b0 0x5f7ffffbb64b0016 0x1dfffffff818003f 0x83bfffffff030007

def z702 : W := mkw 0xaffb97fc26f805b0 0x55ff72ff84df00b6 0x3fff9ffe3ff807fe 0xe7fff3ffc7ff00ff

def z703 : W := mkw 0x99bd380006d8b000 0x3337a70000db1600 0x0bff180007f83800 0x617fe30000ff0700

def z704 : W := mkw 0x0400000005850140 0x8080000000b0a028 0x20000000070001c0 0x2400000000e00038

def z705 : W := mkw 0x98ddb800035cb000 0x331bb700006b9600 0x8bdf9800071e3800 0x717bf30000e3c700

def z706 : W := mkw 0x1047f86ad96ffe1a 0x2208ff0d5b2dffc3 0xde3ff8fff8fffe3f 0xdbc7ff1fff1fffc7

def z707 : W := mkw 0x044085a741264740 0x808810b4e824c8e8 0xefe0e7e7c7e7c7c3 0x7dfc1cfcf8fcf8f8

def z708 : W := mkw 0xd645f925b6f805b0 0x5ac8bf24b6df00b6 0x3200f807fff807fb 0xe6401f00ffff00ff

def z709 : W := mkw 0x99bd380006d8b000 0x3337a70000db1600 0xcbfff80007fff800 0x797fff0000ffff00

def z710 : W := mkw 0x0560c5a745a74740 0x80ac18b4e8b4e8e8 0xeff0ffffffe7c7c7 0xfdfe1ffffffcf8f8

def z711 : W := mkw 0x0002016ed8224e5a 0x0000402ddb0449cb 0x340007fff80007ff 0x868000ffff0000ff

def z712 : W := mkw 0x800100224a7afe1a 0x30002004494f5fc3 0xd200000000fffe38 0x5a400000001fffc7

def z713 : W := mkw 0xafbb06f806f805b0 0x55f760df00df00b6 0x35df07f8071807fc 0x26bbe0ff00e300ff

def z714 : W := mkw 0x02d093166b176ae9 0x805a1262cd62ed5d 0xffd09f1e3f1ffffe 0xfffa13e3c7e3ffff

def z715 : W := mkw 0xafbb06f896f805b0 0x55f760df12df00b6 0x3fff07fffff807ff 0xe7ffe0ffffff00ff

def z716 : W := mkw 0x0002037ef8224e1a 0x0000406fdf0449c3 0x140007fff800063f 0x828000ffff0000c7

def z717 : W := mkw 0x7bfeffddb31420e1 0x0f7fdffbb662841c 0xafffffffff1e39c7 0xf5ffffffffe3c738

def z718 : W := mkw 0x0002006ad8224e1a 0x0000400d5b0449c3 0x1c20e0fff800063f 0x83841c1fff0000c7

def z719 : W := mkw 0x0560c5a545a54540 0x80ac18b4a8b4a8a8 0xebe0e7e1c7e7c1c1 0x7d7c1cfc38fcf838

def z720 : W := mkw 0xfa9f3a58ba5898ba 0x5f53e74b174b1317 0x101f18183818383c 0x8203e30307030707

def z721 : W := mkw 0x0002006ad8224e1a 0x0000400d5b0449c3 0x1e1000fff818063f 0xc3c2001fff0300c7

def z722 : W := mkw 0xfffdff9527ddb1a0 0x7fffbff2a4fbb634 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z723 : W := mkw 0x0567edcd9dcd995a 0x80acfdb9b3b9b32b 0x31df1f183f1839fc 0xa63be3e307e3073f

def z724 : W := mkw 0x99bd780007ddb000 0x3337af0000fbb600 0xc23f780007fff800 0x7847ef0000ffff00

def z725 : W := mkw 0x0160c12645a74640 0x002c1824c8b4e8c8 0xefe0e7e7c7e7c7c3 0x7dfc1cfcf8fcf8f8

def z726 : W := mkw 0x89bd280007ddb000 0x3137a50000fbb600 0xcbfff80007fff800 0x797fff0000ffff00

def z727 : W := mkw 0x59fcfd85b0000000 0x0b3f9fb0b6000000 0x0dffffe7f8000003 0x81bffffcff000000

def z728 : W := mkw 0x0044b906b9062a49 0x00089720d720c549 0x8000f807f8063803 0x90001f00ff00c700

def z729 : W := mkw 0x0002006ad8224e1a 0x0000400d5b0449c3 0x000000e7f8000003 0x8000001cff000000

def z730 : W := mkw 0x0045b800014cb000 0x0008b70000299600 0xca3ff80000fff800 0x5947ff00001fff00

def z731 : W := mkw 0x7bfeffddb00000a0 0x0f7fdffbb6000014 0x3dfffffff80007ff 0x87bfffffff0000ff

def z732 : W := mkw 0x052005a744a24740 0x80a400b4e89448e8 0xefe0e7e7c7e7c7c3 0x7dfc1cfcf8fcf8f8

def z733 : W := mkw 0xad68c5a745a74740 0xd5ad18b4e8b4e8e8 0xefe0e7e7c7e7c7c3 0x7dfc1cfcf8fcf8f8

def z734 : W := mkw 0xbffdff9507ddb1e0 0xf7ffbff2a0fbb63c 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z735 : W := mkw 0x9bfdf80007ddb0b0 0x737fbf0000fbb616 0xdbfff80007fff838 0x7b7fff0000ffff07

def z736 : W := mkw 0xad6b95ee2dee2f59 0x55ad72bdc5bdc5eb 0x802f98e638e63802 0x9005f31cc71cc700

def z737 : W := mkw 0x6002027af8224e1a 0x0c00404f5f0449c3 0x140000fff800063f 0x8280001fff0000c7

def z738 : W := mkw 0xafbb06f806f805b0 0x55f760df00df00b6 0xbfff9ff807fe3ffc 0x77fff3ff00ffc7ff

def z739 : W := mkw 0xbfbb46f806f905b0 0x77f768df00df20b6 0x3fff07f807f807fc 0x67ffe0ff00ff00ff

def z740 : W := mkw 0x9bfdfb1427ddb0e1 0x337fbf6284fbb61c 0xefffff1e3ffff9c6 0xfdffffe3c7ffff38

def z741 : W := mkw 0x79feffddb4800000 0x0f3fdffbb6900000 0x0fffffffffe00007 0xe1fffffffffc0000

def z742 : W := mkw 0xafbb06f806f805b0 0x55f760df00df00b6 0x33ef07e007f807f8 0x667de0fc00ff00ff

def z743 : W := mkw 0x02d093162b162ae9 0x005a1262c562c55d 0xb3d01f183f1e3ffc 0xf67a03e307e3c7ff

def z744 : W := mkw 0x7bfeffddb31420e1 0x0f7fdffbb662841c 0x3fffffffff1807ff 0xe7ffffffffe300ff

def z745 : W := mkw 0x0000002240224600 0x00000004480448c0 0xefe0e7e7c7e7c7c3 0x7dfc1cfcf8fcf8f8

def z746 : W := mkw 0x0bb80210021000a0 0x0177004200420014 0x3fff0718071807fc 0x67ffe0e300e300ff

def z747 : W := mkw 0x292e2cc890000000 0x0525c59912000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z748 : W := mkw 0x99fdf80007ddb000 0x333fbf0000fbb600 0xc1eff80007e7f800 0x383dff0000fcff00

def z749 : W := mkw 0x02920258021000a0 0x0052404b00420014 0x3fff07f8071807fc 0x67ffe0ff00e300ff

def z750 : W := mkw 0x02d093162a120aa8 0x005a1262c5424155 0xbfd09f1e3f1e3ffe 0xf7fa13e3c7e3c7ff

def z751 : W := mkw 0x79feffddb2100000 0x0f3fdffbb6420000 0x0fffffffff180007 0xe1ffffffffe30000

def z752 : W := mkw 0x19fdf800035cb000 0x033fbf00006b9600 0xcbfff80007fff800 0x797fff0000ffff00

def z753 : W := mkw 0x0003006a486a4e18 0x0000600d490d49c3 0xde3ff8fff8fffe3f 0xdbc7ff1fff1fffc7

def z754 : W := mkw 0x7c9e3a7af5a74740 0x8f93c74f5eb4e8e8 0xe21f18183fe7c7c4 0xfc43e30307fcf8f8

def z755 : W := mkw 0x0165ed8500489000 0x002cbdb0a0091200 0xcfffffe7c0fff803 0x59fffffcf81fff00

def z756 : W := mkw 0x29febfdcb0000000 0x053fd7fb96000000 0x0dfffffff8000007 0x81bfffffff000000

def z757 : W := mkw 0x0161c0224defde1a 0x002c380449bdfbc3 0xdbe0e00007fffe38 0x7b7c1c0000ffffc7

def z758 : W := mkw 0x0006284890000000 0x0000c50912000000 0x8e3ff8fff81e3807 0xd1c7ff1fff03c700

def z759 : W := mkw 0x98ddf80007ddb000 0x331bbf0000fbb600 0xc21ff80007fff800 0x7843ff0000ffff00

def z760 : W := mkw 0x02d5bb14235cb0e1 0x005ab762846b961c 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z761 : W := mkw 0x7dfeffddb4810100 0x8fbfdffbb6902020 0x0dfffffff8000007 0x81bfffffff000000

def z762 : W := mkw 0x3646fef80125b5b0 0x66c8dfdf0024b6b6 0xf400fff80007fffc 0x1e801fff0000ffff

def z763 : W := mkw 0x0006284890009000 0x0000c50912001200 0xcc3ff8fff807f807 0x9987ff1fff00ff00

def z764 : W := mkw 0xae9b027806f805b0 0x55d3604f00df00b6 0x3fdf071807f807fc 0x67fbe0e300ff00ff

def z765 : W := mkw 0x060100224ffffffb 0x80c0200449ffffff 0xf200000007fffff8 0x7e40000000ffffff

def z766 : W := mkw 0x0045a800014c9000 0x0008b50000299200 0xcbfff80007fff800 0x797fff0000ffff00

def z767 : W := mkw 0x02d6bb5cb31420e1 0x005ad76b9662841c 0x2dffffffff0001c7 0xa5bfffffffe00038

def z768 : W := mkw 0x0044b9062906ba49 0x00089720c520d749 0xc000f8063807f802 0x98001f00c700ff00

def z769 : W := mkw 0xafbb06f806f895b0 0x55f760df00df12b6 0xffff07f807fffffc 0x7fffe0ff00ffffff

def z770 : W := mkw 0xe00307ddb7ddb000 0x3c0060fbb6fbb600 0xc60007fffffff807 0xf8c000ffffffff00

def z771 : W := mkw 0x029012122b162ae9 0x005202424562c55d 0xbfd01f183f1e3ffc 0xf7fa03e307e3c7ff

def z772 : W := mkw 0x79feffddb0000000 0x0f3fdffbb6000000 0x05ef67fff8000007 0x80bdecffff000000

def z773 : W := mkw 0x0565ed8505cd9140 0x80acbdb0a0b9b228 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z774 : W := mkw 0x9dfdf80007ddb140 0xb3bfbf0000fbb628 0xebfff80007fff9c0 0x7d7fff0000ffff38

def z775 : W := mkw 0x80d5b80007ddb000 0x301ab70000fbb600 0xcbfff80007fff800 0x797fff0000ffff00

def z776 : W := mkw 0x1046f8489105b000 0x2208df091220b600 0xcc3ff8fff807f807 0x9987ff1fff00ff00

def z777 : W := mkw 0x260207fef8224ffb 0x44c040ffdf0449ff 0x340007fff80007ff 0x868000ffff0000ff

def z778 : W := mkw 0x02962a58921000a0 0x0052c54b12420014 0x3fffffffff1807ff 0xe7ffffffffe300ff

def z779 : W := mkw 0xafba06d8069001a0 0x55f740db00d20034 0x3fff07f8071807fc 0x67ffe0ff00e300ff

def z780 : W := mkw 0x79feffddb0000000 0x0f3fdffbb6000000 0xcffffffff8e7c007 0xd9ffffffff1cf800

def z781 : W := mkw 0x02d093162b162ae9 0x005a1262c562c55d 0x35d01f1e3f183ffe 0xa6ba03e3c7e307ff

def z782 : W := mkw 0xfdfeffddb4800100 0x5fbfdffbb6900020 0x0dfffffff8000007 0x81bfffffff000000

def z783 : W := mkw 0x0560c58505850140 0x80ac18b0a0b0a028 0xefe0e7e7c7e7c1c3 0x7dfc1cfcf8fcf838

def z784 : W := mkw 0x796eefddb0000000 0x0f2dddfbb6000000 0x0defe7fff8000007 0x81bdfcffff000000

def z785 : W := mkw 0x796effddb0000000 0x0f2ddffbb6000000 0x042ffffff8000007 0x8085ffffff000000

def z786 : W := mkw 0x0560c5a74da74f48 0x80ac18b4e9b4e9e9 0xefe0ffe7ffe7ffc3 0xfdfc1ffcfffcfff8

def z787 : W := mkw 0x029102324a7adeba 0x00522046494f5bd7 0xffd0071807fffffc 0x7ffa00e300ffffff

def z788 : W := mkw 0xfa9f3a58b258b0b0 0x7f53e74b164b1616 0x101f18183818383c 0x8203e30307030707

def z789 : W := mkw 0xafbb06f806f8b5b0 0x75f760df00df16b6 0x3fff07f807f83ffc 0x67ffe0ff00ff07ff

def z790 : W := mkw 0x00010022496fde5a 0x80002004492dfbcb 0xd200000000fffe38 0x5a400000001fffc7

def z791 : W := mkw 0xf9feffddb4810000 0x3f3fdffbb6902000 0x0dfffffff8000007 0x81bfffffff000000

def z792 : W := mkw 0x19fefdcd90000000 0x033fdfb9b2000000 0x0dfffffff8000007 0x81bfffffff000000

def z793 : W := mkw 0x0160c58705870240 0x002c18b0e0b0e048 0xefe0e7e7c7e7c7c3 0x7dfc1cfcf8fcf8f8

def z794 : W := mkw 0x99fdf80004c99000 0x333fbf0000993200 0xcbfff80000fff800 0x597fff00001fff00

def z795 : W := mkw 0x9bfdf80007ddb0e1 0x337fbf0000fbb61c 0xebfff80007fff9c0 0x7d7fff0000ffff38

def z796 : W := mkw 0x79fefdcdb0000000 0x0f3fdfb9b6000000 0x09fff8e7f8000003 0x813fff1cff000000

def z797 : W := mkw 0x79feffddb0000000 0x0f3fdffbb6000000 0x2fffffffff0007c7 0xe5ffffffffe000f8

def z798 : W := mkw 0x792e6fddb0000000 0x0f25cdfbb6000000 0x0c3ffffff8000007 0x8187ffffff000000

def z799 : W := mkw 0xaa9f3a58ba58b8bb 0x5553e74b174b1717 0x101f18183818383c 0x8203e30307030707

def z800 : W := mkw 0x9ffdf80007ddb1a0 0x73ffbf0000fbb634 0xebfff80007fff9c0 0x7d7fff0000ffff38

def z801 : W := mkw 0x029003162a120ae9 0x00520062c542415d 0xbfd09f1e3f1e3ffe 0xf7fa13e3c7e3c7ff

def z802 : W := mkw 0x9ff8d795279521e1 0xb3ff1af2a4f2a43c 0x21c00700070001c0 0x243800e000e00038

def z803 : W := mkw 0x689a07ddb0000000 0x0d1340fbb6000000 0x041f07fff8000007 0x8083e0ffff000000

def z804 : W := mkw 0xfffeffddb79521a0 0x7fffdffbb6f2a434 0x2dffffffff0001c7 0xa5bfffffffe00038

def z805 : W := mkw 0x02d093142a1028a9 0x005a126285420515 0x3fd09f1e3f183ffe 0xe7fa13e3c7e307ff

def z806 : W := mkw 0x99f9d0224ffffe1a 0x333f3a0449ffffc3 0xd3c0000007fffe38 0x7a78000000ffffc7

def z807 : W := mkw 0x2fba06f804a005b0 0x45f740df009400b6 0x3fff07f807e007fc 0x67ffe0ff00fc00ff

def z808 : W := mkw 0x0560d5a76da76f49 0x80ac1ab4edb4ede9 0xfff0ffffffffffff 0xfffe1fffffffffff

def z809 : W := mkw 0x189d380000489000 0x0313a70000091200 0xca3ff80000fff800 0x5947ff00001fff00

def z810 : W := mkw 0x989d38000258b000 0x3313a700004b1600 0xc21f180000fff800 0x5843e300001fff00

def z811 : W := mkw 0xafbc2e92de92dbaa 0x55f785d25bd25b75 0xe1c0ff07ff07f9c3 0xbc381fe0ffe0ff38

def z812 : W := mkw 0xafbb06f806f805b0 0x55f760df00df00b6 0x35ef07f807e007fc 0x26bde0ff00fc00ff

def z813 : W := mkw 0x5044f907f906fa4b 0x0a089f20ff20df49 0xc000f807f807f803 0x98001f00ff00ff00

def z814 : W := mkw 0x860100224efa4fba 0x50c0200449df49f7 0x3200000007f807f8 0x6640000000ff00ff

def z815 : W := mkw 0x860100224fffffe9 0xb0c0200449fffffd 0xf200000007fffff8 0x7e40000000ffffff

def z816 : W := mkw 0x192d680000489000 0x0325ad0000091200 0xca3ff80000fff800 0x5947ff00001fff00

def z817 : W := mkw 0x9b2d6b162ccb9ae9 0x3365ad62c599735d 0x742f671e38e1c7fe 0x8e85ece3c71c38ff

def z818 : W := mkw 0x0000000208020a08 0x0000000041004141 0xbfd09f1e3f1e3ffe 0xf7fa13e3c7e3c7ff

def z819 : W := mkw 0x9d68c5a745a74740 0xb3ad18b4e8b4e8e8 0xefe0e7e7c7e7c7c3 0x7dfc1cfcf8fcf8f8

def z820 : W := mkw 0x79feffddb3142000 0x0f3fdffbb6628400 0x0dffffffff000007 0xa1bfffffffe00000

def z821 : W := mkw 0xafba06f806b005b0 0x55f740df00d600b6 0x3dff07f8070007fc 0x27bfe0ff00e000ff

def z822 : W := mkw 0x04010022486adf5a 0x80802004490d5beb 0xf200000000fffff8 0x5e400000001fffff

def z823 : W := mkw 0x0560c5a745a74740 0x80ac18b4e8b4e8e8 0x65e067e7c7e1c7c3 0x2cbc0cfcf8fc38f8

def z824 : W := mkw 0x00052800035cb000 0x0000a500006b9600 0xca3ff80007fff800 0x7947ff0000ffff00

def z825 : W := mkw 0x79feffddb0000000 0x0f3fdffbb6000000 0x8ffffffff81e3807 0xd1ffffffff03c700

def z826 : W := mkw 0x9dfdfc8107ddb100 0xb3bfbf9020fbb620 0xcbfff80007fff800 0x797fff0000ffff00

def z827 : W := mkw 0x5166fdcdb0000000 0x0a2cdfb9b6000000 0x0dfffffff8000007 0x81bfffffff000000

def z828 : W := mkw 0x2fba06f8023005b0 0x45f740df004600b6 0x3fff07f8071807fc 0x67ffe0ff00e300ff

def z829 : W := mkw 0x02d093162b162ae9 0x005a1262c562c55d 0xbff0ffffff1e3fff 0xf7fe1fffffe3c7ff

def z830 : W := mkw 0x5046f96ff8224e1a 0x0a08df2dff0449c3 0x1400f8fff800063f 0x82801f1fff0000c7

def z831 : W := mkw 0x0560c5a745a74740 0x80ac18b4e8b4e8e8 0xe3e067e1c7e7c7c1 0x7c7c0cfc38fcf8f8

def z832 : W := mkw 0x0560c5a545a54540 0x80ac18b4a8b4a8a8 0x6de0e7e7c7e1c1c3 0x2dbc1cfcf8fc3838

def z833 : W := mkw 0x01f5f80007ddb000 0x003ebf0000fbb600 0xcbfff80007fff800 0x797fff0000ffff00

def z834 : W := mkw 0x1044f9076907fa49 0xa2089f20ed20ff49 0xc000f807f807f803 0x98001f00ff00ff00

def z835 : W := mkw 0xabbb06d8025800b0 0x557760db004b0016 0x3fff07f8071807fc 0x67ffe0ff00e300ff

def z836 : W := mkw 0xbffdff9427ddb1e1 0x77ffbff284fbb63c 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z837 : W := mkw 0xfbfeffddb21000a0 0x5f7fdffbb6420014 0x0dfffffff8000007 0x81bfffffff000000

def z838 : W := mkw 0x8fb9023006f805b0 0x51f7204600df00b6 0x3fff071807f807fc 0x67ffe0e300ff00ff

def z839 : W := mkw 0x1165f80005cdb000 0x222cbf0000b9b600 0xcbfff80007fff800 0x797fff0000ffff00

def z840 : W := mkw 0x7bfeffddb21000a0 0x0f7fdffbb6420014 0x2dffffffff0001c7 0xa5bfffffffe00038

def z841 : W := mkw 0x99fdf80007ddb000 0x333fbf0000fbb600 0xefffff0007ffffc0 0x7dffffe000fffff8

def z842 : W := mkw 0x5044f907f9076a49 0x8a089f20ff20ed49 0xc000f807f807f803 0x98001f00ff00ff00

def z843 : W := mkw 0x996df80007ddb000 0x332dbf0000fbb600 0xc22ff80007fff800 0x7845ff0000ffff00

def z844 : W := mkw 0xfff8d795279521a0 0x7fff1af2a4f2a434 0x21c00700070001c0 0x243800e000e00038

def z845 : W := mkw 0x98ddb80007ddb000 0x331bb70000fbb600 0xcbdf980007fff800 0x797bf30000ffff00

def z846 : W := mkw 0x269306f8027805b0 0x44d260df004f00b6 0x3fff07f807f807fc 0x67ffe0ff00ff00ff

def z847 : W := mkw 0x8dbb04e806f80510 0x11b7609d00df00a2 0x3fff07f807f807fc 0x67ffe0ff00ff00ff

def z848 : W := mkw 0x992d680004c99000 0x3325ad0000993200 0xc22f600000fff800 0x5845ec00001fff00

def z849 : W := mkw 0x99fad06adfb76e1a 0x333f5a0d5bf6edc3 0x15c000ffff00063f 0xa2b8001fffe000c7

def z850 : W := mkw 0xafbb46f806f905b0 0x55f768df00df20b6 0x7fff67f807f9c7fc 0x6fffecff00ff38ff

def z851 : W := mkw 0x09bd280000489000 0x0137a50000091200 0xcbfff80000fff800 0x597fff00001fff00

def z852 : W := mkw 0x79feffddb0000000 0x0f3fdffbb6000000 0x003ff8fff8000007 0x8007ff1fff000000

def z853 : W := mkw 0x2202027ad8224eba 0x4440404f5b0449d7 0x140000fff800063f 0x8280001fff0000c7

def z854 : W := mkw 0xafbb16f806f825b0 0x55f762df00df04b6 0x3fff1ff807f83ffc 0x67ffe3ff00ff07ff

def z855 : W := mkw 0x00010022496ffe1a 0x20002004492dffc3 0xd200000000fffe38 0x5a400000001fffc7

def z856 : W := mkw 0x00d6b84893142000 0x001ad70912628400 0x8ffff8ffff1e3807 0xf1ffff1fffe3c700

def z857 : W := mkw 0x8005280007ddb000 0x3000a50000fbb600 0xc22f600007fff800 0x7845ec0000ffff00

def z858 : W := mkw 0x7bfeffddb00000b0 0x4f7fdffbb6000016 0x1dfffffff800003f 0x83bfffffff000007

def z859 : W := mkw 0x7ffeffddb79521e1 0x8fffdffbb6f2a43c 0x2dffffffff0001c7 0xa5bfffffffe00038

def z860 : W := mkw 0xffbb46f906f805b0 0x5ff768df20df00b6 0x3fff07f807f807fc 0x67ffe0ff00ff00ff

def z861 : W := mkw 0x1044f907d907fa4a 0xa2089f20fb20ff49 0xc000f807f807f803 0x98001f00ff00ff00

def z862 : W := mkw 0x99fdf80007ddb000 0x333fbf0000fbb600 0xc3df180007fff800 0x787be30000ffff00

def z863 : W := mkw 0x00010022486a4e1a 0x00002004490d49c3 0x1200000000f80638 0x42400000001f00c7

def z864 : W := mkw 0x9bfdfa1027ddb0a1 0x337fbf4204fbb614 0xcbfff80007fff800 0x797fff0000ffff00

def z865 : W := mkw 0x00010022496efe5b 0x00002004492ddfcb 0xd200000000fffe38 0x5a400000001fffc7

def z866 : W := mkw 0x5044f907b907ba49 0x2a089f20f720f749 0xc000f807f807f803 0x98001f00ff00ff00

def z867 : W := mkw 0x00010022486ade1a 0x00002004490d5bc3 0x5000000000e1c638 0x0a000000001c38c7

def z868 : W := mkw 0x00962a5890000000 0x0012c54b12000000 0x0dfffffff8000007 0x81bfffffff000000

def z869 : W := mkw 0x79feffddb000b000 0x2f3fdffbb6001600 0x0dfffffff8003807 0x81bfffffff000700

def z870 : W := mkw 0x0560c5a745a74740 0x80ac18b4e8b4e8e8 0xeff0ffe7c7ffffc3 0x7dfe1ffcf8fffff8

def z871 : W := mkw 0xb9fdfe9007ddb000 0x373fbfd200fbb600 0xcbffff0007fff800 0x797fffe000ffff00

def z872 : W := mkw 0x02d093176b166ae9 0x805a1262ed62cd5d 0xbfd09f1fff1e3fff 0xf7fa13e3ffe3c7ff

def z873 : W := mkw 0x7046ffddb0000000 0x0e08dffbb6000000 0x0c3ffffff8000007 0x8187ffffff000000

def z874 : W := mkw 0x1560d5a745a76740 0xa2ac1ab4e8b4ece8 0xefe0e7e7c7e7c7c3 0x7dfc1cfcf8fcf8f8

def z875 : W := mkw 0xaff8d795279521e1 0xd5ff1af2a4f2a43c 0x21c00700070001c0 0x243800e000e00038

def z876 : W := mkw 0x789e3fddb0000000 0x0f13c7fbb6000000 0x0c3ffffff8000007 0x8187ffffff000000

def z877 : W := mkw 0x79feffddb0009000 0x0f3fdffbb6001200 0xcdfffffff807f807 0x99bfffffff00ff00

def z878 : W := mkw 0x29feefdd90000000 0x053fddfbb2000000 0x0dfffffff8000007 0x81bfffffff000000

def z879 : W := mkw 0x0005280005cd9000 0x0000a50000b9b200 0xca3ff80007fff800 0x7947ff0000ffff00

def z880 : W := mkw 0x9bfdfb1427ddb0a0 0x337fbf6284fbb614 0xffffff1e3ffffffe 0xffffffe3c7ffffff

def z881 : W := mkw 0x0602006ad8224fba 0x40c0400d5b0449f7 0x340000fff80007ff 0x8680001fff0000ff

def z882 : W := mkw 0xfbfdff9527ddb0e1 0x3f7fbff2a4fbb61c 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z883 : W := mkw 0x99fdf80005cdb000 0x333fbf0000b9b600 0xc9fff80000e7f800 0x193fff00001cff00

def z884 : W := mkw 0x1045f80000489000 0x0208bf0000091200 0xca3ff80000fff800 0x5947ff00001fff00

def z885 : W := mkw 0x01f6ffddb0000000 0x003edffbb6000000 0x0dfffffff8000007 0x81bfffffff000000

def z886 : W := mkw 0x992d680005cdb000 0x3325ad0000b9b600 0xc02f600000e7f800 0x1805ec00001cff00

def z887 : W := mkw 0x840100224fffff5a 0xb080200449ffffeb 0xf200000007fffff8 0x7e40000000ffffff

def z888 : W := mkw 0x98ddf800035db000 0x331bbf00006bb600 0xca3ff80000fff800 0x5947ff00001fff00

def z889 : W := mkw 0x0560c5a545a54540 0x80ac18b4a8b4a8a8 0x6fe067e1c7e1c7c1 0x6dfc0cfc38fc38f8

def z890 : W := mkw 0x79feffddb1042000 0x0f3fdffbb6208400 0x8dfffffff8063807 0x91bfffffff00c700

def z891 : W := mkw 0x0560c5a74da76f49 0x80ac18b4e9b4ede9 0xefe0e7e7c7e7ffc3 0x7dfc1cfcf8fcfff8

def z892 : W := mkw 0x07b056b16eb16da9 0x80f60ad62dd62db5 0x503078f9f8f9f83d 0x8a060f1f3f1f3f07

def z893 : W := mkw 0x7dfeffddb0000140 0x8fbfdffbb6000028 0x2dfffffff80001c7 0x85bfffffff000038

def z894 : W := mkw 0x0560c5a76da74f49 0x80ac18b4edb4e9e9 0xefe0e7e7ffe7c7c3 0xfdfc1cfcfffcf8f8

def z895 : W := mkw 0xafbb06f846f945b0 0xd5f760df08df28b6 0x7fff07f807f9c7fc 0x6fffe0ff00ff38ff

def z896 : W := mkw 0x792e6dcdb0000000 0x0f25cdb9b6000000 0x002f60e7f8000003 0x8005ec1cff000000

def z897 : W := mkw 0x99fdf8000258b000 0x333fbf00004b1600 0xcbfff80000fff800 0x597fff00001fff00

def z898 : W := mkw 0x99bd380007ddb000 0x3337a70000fbb600 0xcbff180007fff800 0x797fe30000ffff00

def z899 : W := mkw 0x79fad7ddb0000000 0x0f3f5afbb6000000 0x0dff07fff8000007 0x81bfe0ffff000000

def z900 : W := mkw 0x99fdfa1007ddb000 0x333fbf4200fbb600 0xcfffff1807fff804 0x79ffffe300ffff00

def z901 : W := mkw 0x5560d5a765a74740 0x8aac1ab4ecb4e8e8 0xefe0e7e7c7e7c7c3 0x7dfc1cfcf8fcf8f8

def z902 : W := mkw 0x60d6bfddb0000000 0x0c1ad7fbb6000000 0x0dfffffff8000007 0x81bfffffff000000

def z903 : W := mkw 0x7b2e6ccb9b162ae9 0x0f65cd997362c55d 0xb22f60e1c71e3ff9 0x7645ec1c38e3c7ff

def z904 : W := mkw 0xd9fdf90527ddb000 0x3b3fbf20a4fbb600 0xcbfff80007fff800 0x797fff0000ffff00

def z905 : W := mkw 0x00d2937ef8224e1a 0x001a526fdf0449c3 0x1dd09ffff800063f 0x83ba13ffff0000c7

def z906 : W := mkw 0xabbb06d806d800a0 0x157760db00db0014 0x3fff07f807f807fc 0x67ffe0ff00ff00ff

def z907 : W := mkw 0x6166efddb0000000 0x0c2cddfbb6000000 0x0dfffffff8000007 0x81bfffffff000000

def z908 : W := mkw 0x789e3a58b0000000 0x0f13c74b16000000 0x041f18fff8000007 0x8083e31fff000000

def z909 : W := mkw 0xf9feffddb795b000 0x3f3fdffbb6f2b600 0xcdffffffff07f807 0xb9bfffffffe0ff00

def z910 : W := mkw 0x0560c5a505a50500 0x00ac18b4a0b4a0a0 0xefe0e7e7c7e7c7c3 0x7dfc1cfcf8fcf8f8

def z911 : W := mkw 0x06010022486adfba 0x40c02004490d5bf7 0xf200000000fffff8 0x5e400000001fffff

def z912 : W := mkw 0x800100224cebde1a 0x30002004499d7bc3 0xd200000000fffe38 0x5a400000001fffc7

def z913 : W := mkw 0x7ff8d795279521e1 0x8fff1af2a4f2a43c 0x21c00700070001c0 0x243800e000e00038

def z914 : W := mkw 0x052004a044a04500 0x00a40094089408a0 0x6fe067e1c7e1c7c1 0x6dfc0cfc38fc38f8

def z915 : W := mkw 0xafbb06f806f805b0 0x55f760df00df00b6 0x3fffe7ffc7f807ff 0x67fffcfff8ff00ff

def z916 : W := mkw 0x69be2fddb0000000 0x0d37c5fbb6000000 0x0dfffffff8000007 0x81bfffffff000000

def z917 : W := mkw 0xefbb06f8b6f805b0 0x5df760df16df00b6 0x3fff07f83ff807fc 0xe7ffe0ff07ff00ff

def z918 : W := mkw 0x0005280000489000 0x0000a50000091200 0xc22f600000fff800 0x5845ec00001fff00

def z919 : W := mkw 0xd9fdf80197ddb000 0x3b3fbf0032fbb600 0xcbfff801c7fff801 0x797fff0038ffff00

def z920 : W := mkw 0xfdfdff9527ddb140 0xbfbfbff2a4fbb628 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z921 : W := mkw 0x9bfdfa1007ddb0a0 0x337fbf4200fbb614 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z922 : W := mkw 0xbd2f6ce8d4e9d512 0x77a5ed9d1a9d3aa2 0x402f60e1c0e1c001 0x0805ec1c381c3800

def z923 : W := mkw 0x0005280090489000 0x0000a50012091200 0xca3ff807f8fff803 0xd947ff00ff1fff00

def z924 : W := mkw 0x79fefcc990000000 0x0f3fdf9932000000 0x0dfff8fff8000007 0x81bfff1fff000000

def z925 : W := mkw 0x02d092120b162aa8 0x005a12424162c555 0xbfd09f1e3f1e3ffe 0xf7fa13e3c7e3c7ff

def z926 : W := mkw 0x0560c4a145a54500 0x80ac189428b4a8a0 0xefe0e7e1c7e7c7c1 0x7dfc1cfc38fcf8f8

def z927 : W := mkw 0x8fb904a006f805b0 0x51f7209400df00b6 0x3fff07e007f807f8 0x67ffe0fc00ff00ff

def z928 : W := mkw 0x980d280007ddb000 0x3301a50000fbb600 0xc20f000007fff800 0x7841e00000ffff00

def z929 : W := mkw 0x9c9d3da7427af740 0xb393a7b4e84f5ee8 0x241f1fe7c0183fc3 0x0483e3fcf80307f8

def z930 : W := mkw 0x052044a144a14500 0x80a40894289428a0 0x61e067e1c7e1c1c1 0x2c3c0cfc38fc3838

def z931 : W := mkw 0xafbb16f826f825b1 0x55f762df04df04b6 0x3fff07f807f807fc 0x67ffe0ff00ff00ff

def z932 : W := mkw 0x0001000000489000 0x0000200000091200 0xca3f000000fff800 0x5947e000001fff00

def z933 : W := mkw 0x840100224ceadf1a 0x50802004499d5be3 0xd200000000fffe38 0x5a400000001fffc7

def z934 : W := mkw 0x98ddb800035cb000 0x331bb700006b9600 0xcbfff80007fff800 0x797fff0000ffff00

def z935 : W := mkw 0x89fdb80007dcb000 0x113fb70000fb9600 0xcbfff80007fff800 0x797fff0000ffff00

def z936 : W := mkw 0x02d093162b162ae9 0x005a1262c562c55d 0xfff0ff1e3ffffffe 0xfffe1fe3c7ffffff

def z937 : W := mkw 0x0044f907f907fa4b 0x80089f20ff20ff49 0xc000f807f807f803 0x98001f00ff00ff00

def z938 : W := mkw 0xad2f2ce894e89512 0x55a5e59d129d12a2 0x002f00e000e00000 0x0005e01c001c0000

def z939 : W := mkw 0x79feffddb2102000 0x0f3fdffbb6420400 0x0dfffffff8183807 0x81bfffffff030700

def z940 : W := mkw 0x9bfdf80007ddb0a0 0x337fbf0000fbb614 0xfbfff80007fffff8 0x7f7fff0000ffffff

def z941 : W := mkw 0x02d093166b166ae9 0x005a1262cd62cd5d 0xffd0ff1fff1fffff 0xfffa1fe3ffe3ffff

def z942 : W := mkw 0x19fdf80005cd9000 0x033fbf0000b9b200 0xcbfff80007fff800 0x797fff0000ffff00

def z943 : W := mkw 0xafbb46f906f805b0 0x55f768df20df00b6 0x3fff67f9c7f807fd 0x67ffecff38ff00ff

def z944 : W := mkw 0xfffeffddb79501e0 0xdfffdffbb6f2a03c 0x2dffffffff0001c7 0xa5bfffffffe00038

def z945 : W := mkw 0x99fdf90427ddb041 0x333fbf2084fbb608 0xcbfff80007fff800 0x797fff0000ffff00

def z946 : W := mkw 0x02910210025800a0 0x00522042004b0014 0x3fff071807f807fc 0x67ffe0e300ff00ff

def z947 : W := mkw 0xaadbc35f435f42f0 0xd55b786be86be85e 0xd01fe01fc01fc03f 0x1a03fc03f803f807

def z948 : W := mkw 0x0006284890000000 0x0000c50912000000 0x1e3ff8fff818063f 0xc3c7ff1fff0300c7

def z949 : W := mkw 0x0005280000489000 0x0000a50000091200 0xce3ff81e38fff806 0xd9c7ff03c71fff00

def z950 : W := mkw 0x9ffdff9527ddb1e1 0xb3ffbff2a4fbb63c 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z951 : W := mkw 0x0006284890000000 0x0000c50912000000 0x041f18fff8000007 0x8083e31fff000000

def z952 : W := mkw 0x1044b9062906ba49 0x22089720c520d749 0x8000980638063802 0x90001300c700c700

def z953 : W := mkw 0x02d7bb7cf37cf4f3 0x005af76f9e6f9e9e 0x61ef67e1c7e1c1c1 0x2c3decfc38fc3838

def z954 : W := mkw 0x79f9d7b7686ade1a 0x0f3f3af6ed0d5bc3 0xd3c0070000fffe38 0x5a7800e0001fffc7

def z955 : W := mkw 0x00010022486ade1a 0x00002004490d5bc3 0x1000000000183e38 0x02000000000307c7

def z956 : W := mkw 0x89b9000006d89000 0x1137200000db1200 0xcbff000007fff800 0x797fe00000ffff00

def z957 : W := mkw 0x99fdf90407ddb000 0x333fbf2080fbb600 0xcfffff0607fff802 0x79ffffe0c0ffff00

def z958 : W := mkw 0x8005280006d89000 0x1000a50000db1200 0xca3ff80007fff800 0x7947ff0000ffff00

def z959 : W := mkw 0x78defb5db0000000 0x0f1bdf6bb6000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z960 : W := mkw 0x9a9f3a58ba58b8bb 0x3353e74b174b1717 0x101f18183818383c 0x8203e30307030707

def z961 : W := mkw 0xf9feffddb2102000 0x3f3fdffbb6420400 0x0dfffffff8000007 0x81bfffffff000000

def z962 : W := mkw 0x5044b906b9062a49 0x0a089720d720c549 0x8000980638063802 0x90001300c700c700

def z963 : W := mkw 0x0002006a48224e1a 0x0000400d490449c3 0x140000f80000063c 0x0280001f000000c7

def z964 : W := mkw 0x99bd680007ddb000 0x3337ad0000fbb600 0xcbff600007fff800 0x797fec0000ffff00

def z965 : W := mkw 0x0002006ad8224e1a 0x0000400d5b0449c3 0x1c1098fff800063f 0x8382131fff0000c7

def z966 : W := mkw 0x60062cc990000000 0x0c00c59932000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z967 : W := mkw 0x79fad7fff8224e1a 0x0f3f5affff0449c3 0x15c007fff800063f 0x82b800ffff0000c7

def z968 : W := mkw 0x660207fff8224fe9 0x8cc040ffff0449fd 0x340007fff80007ff 0x868000ffff0000ff

def z969 : W := mkw 0x8001000007ddb000 0x3000200000fbb600 0xca3f000007fff800 0x7947e00000ffff00

def z970 : W := mkw 0x996df80005cdb000 0x332dbf0000b9b600 0xca3ff80000fff800 0x5947ff00001fff00

def z971 : W := mkw 0x39fefed890000000 0x073fdfdb12000000 0x0dfffffff8000007 0x81bfffffff000000

def z972 : W := mkw 0x860100224fff6ff9 0xd0c0200449ffedff 0xf200000007fffff8 0x7e40000000ffffff

def z973 : W := mkw 0x009538000258b000 0x0012a700004b1600 0xca3ff80000fff800 0x5947ff00001fff00

def z974 : W := mkw 0x79be3fddb0000000 0x0f37c7fbb6000000 0x0dff1ffff8000007 0x81bfe3ffff000000

def z975 : W := mkw 0x2dbb06f804e80510 0x05b760df009d00a2 0x3fff07f807f807fc 0x67ffe0ff00ff00ff

def z976 : W := mkw 0xafbb06f806f805b0 0x55f760df00df00b6 0xffffe7f807ffc7fc 0x7ffffcff00fff8ff

def z977 : W := mkw 0x00d5bb1420489000 0x001ab76284091200 0xcfffff1e38fff806 0xd9ffffe3c71fff00

def z978 : W := mkw 0xafbb06f946f845b0 0xd5f760df28df08b6 0x3fff07f9c7f807fd 0x67ffe0ff38ff00ff

def z979 : W := mkw 0x02d092102b1428a9 0x005a124205628515 0xbfd09f183f1e3ffc 0xf7fa13e307e3c7ff

def z980 : W := mkw 0xf9feffddb6900000 0x1f3fdffbb6d20000 0x0dffffffff000007 0xa1bfffffffe00000

def z981 : W := mkw 0xf9fdff95b7ddb000 0x3f3fbff2b6fbb600 0xcbffff07fffff803 0xf97fffe0ffffff00

def z982 : W := mkw 0x0560c5a74da74f48 0x80ac18b4e9b4e9e9 0xffe0e7ffffe7c7ff 0xfffc1cfffffcf8ff

def z983 : W := mkw 0xbfbb16f806f825b0 0x77f762df00df04b6 0x3fff07f807f807fc 0x67ffe0ff00ff00ff

def z984 : W := mkw 0x12d0d3162b172ae9 0x225a1a62c562e55d 0xbfd09f1e3f1e3ffe 0xf7fa13e3c7e3c7ff

def z985 : W := mkw 0x02d093142b1428e9 0x005a12628562851d 0x3fd01f183f183ffc 0xe7fa03e307e307ff

def z986 : W := mkw 0x0560c5a74da74f5a 0x80ac18b4e9b4e9eb 0xffe0e7e7c7e7c7fb 0x7ffc1cfcf8fcf8ff

def z987 : W := mkw 0x040100224cebdf1a 0x80802004499d7be3 0xd200000000fffe38 0x5a400000001fffc7

def z988 : W := mkw 0x59fef94db0000000 0x0b3fdf29b6000000 0x0dfff8fff8000007 0x81bfff1fff000000

def z989 : W := mkw 0x79feffddb1042041 0x0f3fdffbb6208408 0x0dfffffff8000007 0x81bfffffff000000

def z990 : W := mkw 0x00010022486ade1a 0x00002004490d5bc3 0xda10980000fffe38 0x5b421300001fffc7

def z991 : W := mkw 0x1044f906f907fa4b 0x22089f20df20ff49 0xc000f807f807f803 0x98001f00ff00ff00

def z992 : W := mkw 0x792e6cc990000000 0x0f25cd9932000000 0x002ff8e7f8000003 0x8005ff1cff000000

def z993 : W := mkw 0x02d0d3162b172ae9 0x005a1a62c562e55d 0xffd0ff1e3f1ffffe 0xfffa1fe3c7e3ffff

def z994 : W := mkw 0xbbfdfa1007ddb0a0 0x777fbf4200fbb614 0xcbfff80007fff800 0x797fff0000ffff00

def z995 : W := mkw 0x79feffddb7952000 0x0f3fdffbb6f2a400 0xcffffffffffff807 0xf9ffffffffffff00

def z996 : W := mkw 0xafbb06d806d801b0 0x55f760db00db0036 0x3fdf0718071807fc 0x67fbe0e300e300ff

def z997 : W := mkw 0x0566edcd95850140 0x80acddb9b2b0a028 0x2dffffffff0001c7 0xa5bfffffffe00038

def z998 : W := mkw 0x99fdf80007ddb000 0x333fbf0000fbb600 0xdffff81807fffe3c 0x7bffff0300ffffc7

def z999 : W := mkw 0x99fdf90407ddb040 0x333fbf2080fbb608 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z1000 : W := mkw 0x02d0d3172b172ae9 0x805a1a62e562e55d 0xbfd09f1e3f1e3ffe 0xf7fa13e3c7e3c7ff

def z1001 : W := mkw 0x99fdf80007ddb000 0x333fbf0000fbb600 0xc3ef600007fff800 0x787dec0000ffff00

def z1002 : W := mkw 0x79feffddb585b000 0x2f3fdffbb6b0b600 0xcfffffffffe7f807 0xf9fffffffffcff00

def z1003 : W := mkw 0x02d193366b7efefb 0x005a3266cd6fdfdf 0xf3c0070007fffff8 0x7e7800e000ffffff

def z1004 : W := mkw 0x996de80007ddb000 0x332dbd0000fbb600 0xcbefe00007fff800 0x797dfc0000ffff00

def z1005 : W := mkw 0x79feffddb0000000 0x0f3fdffbb6000000 0x01efffe7f8000003 0x803dfffcff000000

def z1006 : W := mkw 0x8693027806f805b0 0x50d2604f00df00b6 0x3fff07f807f807fc 0x67ffe0ff00ff00ff

def z1007 : W := mkw 0x79feffddb5850000 0x0f3fdffbb6b0a000 0x0dffffffff000007 0xa1bfffffffe00000

def z1008 : W := mkw 0x00052800014db000 0x2000a5000029b600 0xca3ff80000fff800 0x5947ff00001fff00

def z1009 : W := mkw 0x792e6cc990000000 0x0f25cd9932000000 0x042f60fff8000007 0x8085ec1fff000000

def z1010 : W := mkw 0x7d2f6ce9d4e9d512 0x8fa5ed9d3a9d3aa2 0x402f60e1c0e1c001 0x0805ec1c381c3800

def z1011 : W := mkw 0x79be3ed8b0000000 0x0f37c7db16000000 0x0dfffffff8000007 0x81bfffffff000000

def z1012 : W := mkw 0x79feffddb315b000 0x2f3fdffbb662b600 0xcfffffffff1ff807 0xf9ffffffffe3ff00

def z1013 : W := mkw 0x7bfeffddb00000e1 0x0f7fdffbb600001c 0x2dfffffff80001c7 0x85bfffffff000038

def z1014 : W := mkw 0xafbb06f806f805b0 0x55f760df00df00b6 0x33df071807f807fc 0x667be0e300ff00ff

def z1015 : W := mkw 0x0002006ad8224e1a 0x0000400d5b0449c3 0x100000e1c0000639 0x0200001c380000c7

def z1016 : W := mkw 0x89f9d00007dd2000 0x113f3a0000fba400 0xcbfff80007fff800 0x797fff0000ffff00

def z1017 : W := mkw 0xafbb06f806f805b0 0x55f760df00df00b6 0x3fff9ffe3ff807fe 0xe7fff3ffc7ff00ff

def z1018 : W := mkw 0x02972a589a5898ba 0x0052e54b134b1317 0x101f18183818383c 0x8203e30307030707

def z1019 : W := mkw 0x0125680004c99000 0x0024ad0000993200 0xca3ff80000fff800 0x5947ff00001fff00

def z1020 : W := mkw 0xbffdfe9007ddb1a0 0x77ffbfd200fbb634 0xffffff1807fffffc 0x7fffffe300ffffff

def z1021 : W := mkw 0x020100224a7adeba 0x00402004494f5bd7 0xf200000007fffff8 0x7e40000000ffffff

def z1022 : W := mkw 0x69fa97ddb0000000 0x0d3f52fbb6000000 0x0dff9ffff8000007 0x81bff3ffff000000

def z1023 : W := mkw 0x0560c4a245a74700 0x00ac189448b4e8e0 0xefe0e7e7c7e7c7c3 0x7dfc1cfcf8fcf8f8

def z1024 : W := mkw 0x19fcff9520000000 0x033f9ff2a4000000 0x0dfffffff8000007 0x81bfffffff000000

def z1025 : W := mkw 0x78debfddb0000000 0x0f1bd7fbb6000000 0x0ddf9ffff8000007 0x81bbf3ffff000000

def z1026 : W := mkw 0x052044a345a74740 0x80a4089468b4e8e8 0xefe067e1c7e7c7c1 0x7dfc0cfc38fcf8f8

def z1027 : W := mkw 0xfd2f6ce994e99510 0x7fa5ed9d329d32a2 0x402f60e1c0e1c001 0x0805ec1c381c3800

def z1028 : W := mkw 0x5045f905b0489000 0x0a08bf20b6091200 0xca3ff807f8fff803 0xd947ff00ff1fff00

def z1029 : W := mkw 0x7dfeffddb5850140 0x8fbfdffbb6b0a028 0xefffffffffe7c1c7 0xfdfffffffffcf838

def z1030 : W := mkw 0x00062dcd90000000 0x0000c5b9b2000000 0x0c3ffffff8000007 0x8187ffffff000000

def z1031 : W := mkw 0x0006284890000000 0x0000c50912000000 0x002ff8e7f8000003 0x8005ff1cff000000

def z1032 : W := mkw 0x0560d5a745a76740 0x80ac1ab4e8b4ece8 0xefe0ffe7c7e7ffc3 0x7dfc1ffcf8fcfff8

def z1033 : W := mkw 0x7d68c5a745a74740 0x8fad18b4e8b4e8e8 0xefe0e7e7c7e7c7c3 0x7dfc1cfcf8fcf8f8

def z1034 : W := mkw 0x860100224ffefffb 0x50c0200449ffdfff 0xf200000007fffff8 0x7e40000000ffffff

def z1035 : W := mkw 0x0007286ad86ade1a 0x0000e50d5b0d5bc3 0xd03ff8fff8fff83f 0x9a07ff1fff1fff07

def z1036 : W := mkw 0x0165e80000489000 0x002cbd0000091200 0xcbfff80000fff800 0x597fff00001fff00

def z1037 : W := mkw 0x20062ed890000000 0x0400c5db12000000 0x0c3ffffff8000007 0x8187ffffff000000

def z1038 : W := mkw 0x0046a94c90000000 0x0008d52992000000 0x0dfffffff8000007 0x81bfffffff000000

def z1039 : W := mkw 0x0560d5a765a74740 0x80ac1ab4ecb4e8e8 0xefe0ffe7ffe7c7c3 0xfdfc1ffcfffcf8f8

def z1040 : W := mkw 0x0006286ad8224e1a 0x0000c50d5b0449c3 0x1400f8fff800063f 0x82801f1fff0000c7

def z1041 : W := mkw 0x79be7fddb0000000 0x0f37cffbb6000000 0x043f7ffff8000007 0x8087efffff000000

def z1042 : W := mkw 0x0007286ad86ade1a 0x0000e50d5b0d5bc3 0xffffffffffffffff 0xffffffffffffffff

def z1043 : W := mkw 0x79be6fddb0000000 0x0f37cdfbb6000000 0x0dff67fff8000007 0x81bfecffff000000

def z1044 : W := mkw 0xfffeffddb79421e1 0x5fffdffbb6f2843c 0x2dffffffff0001c7 0xa5bfffffffe00038

def z1045 : W := mkw 0xf9feffddb7952000 0x3f3fdffbb6f2a400 0x8fffffffff1e3807 0xf1ffffffffe3c700

def z1046 : W := mkw 0x00d190224b7efe1a 0x001a3204496fdfc3 0xdbd0980007fffe38 0x7b7a130000ffffc7

def z1047 : W := mkw 0x99fdf80097ddb000 0x333fbf0012fbb600 0xcbfff807fffff803 0xf97fff00ffffff00

def z1048 : W := mkw 0xfd2f6ce9d4e8d512 0x5fa5ed9d3a9d1aa2 0x402f60e1c0e1c001 0x0805ec1c381c3800

def z1049 : W := mkw 0xffbb16f826f805b0 0x5ff762df04df00b6 0x3fff07f807f807fc 0x67ffe0ff00ff00ff

def z1050 : W := mkw 0xaad893162b162ae9 0x555b1262c562c55d 0xbfd09f1e3f1e3ffe 0xf7fa13e3c7e3c7ff

def z1051 : W := mkw 0x79feffddb1052000 0x2f3fdffbb620a400 0x0dfffffff8000007 0x81bfffffff000000

def z1052 : W := mkw 0x99fdf80007ddb000 0x333fbf0000fbb600 0xcffff8e7c7fff803 0x79ffff1cf8ffff00

def z1053 : W := mkw 0x19fcf80007952000 0x033f9f0000f2a400 0xcbfff80007fff800 0x797fff0000ffff00

def z1054 : W := mkw 0xfbfeffddb79520e1 0x3f7fdffbb6f2a41c 0x2dffffffff0001c7 0xa5bfffffffe00038

def z1055 : W := mkw 0x192e684890000000 0x0325cd0912000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z1056 : W := mkw 0x820100224a7adeba 0x50402004494f5bd7 0xd200000000fffe38 0x5a400000001fffc7

def z1057 : W := mkw 0x2a9a0258021000a0 0x0553404b00420014 0x3fdf0718071807fc 0x67fbe0e300e300ff

def z1058 : W := mkw 0x4006294db0000000 0x0800c529b6000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z1059 : W := mkw 0x00d5b80000489000 0x001ab70000091200 0xcbfff80000fff800 0x597fff00001fff00

def z1060 : W := mkw 0x19fcf8000585b000 0x233f9f0000b0b600 0xcbfff80007e7f800 0x797fff0000fcff00

def z1061 : W := mkw 0xafb906b006f805b0 0x55f720d600df00b6 0x3bff070007f807f8 0x677fe0e000ff00ff

def z1062 : W := mkw 0x796eedcd90000000 0x0f2dddb9b2000000 0x0dfffffff8000007 0x81bfffffff000000

def z1063 : W := mkw 0x99fdfd8507ddb000 0x333fbfb0a0fbb600 0xcbffff0007fff800 0x797fffe000ffff00

def z1064 : W := mkw 0x040204ebd8224f1a 0x8080409d7b0449e3 0x140000fff800063f 0x8280001fff0000c7

def z1065 : W := mkw 0x0046e94d90000000 0x0008dd29b2000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z1066 : W := mkw 0x52d0d3172b162ae9 0x0a5a1a62e562c55d 0xbfd09f1e3f1e3ffe 0xf7fa13e3c7e3c7ff

def z1067 : W := mkw 0x19fefb5cb0000000 0x033fdf6b96000000 0x0dfffffff8000007 0x81bfffffff000000

def z1068 : W := mkw 0x19fdf800014db000 0x233fbf000029b600 0xcbfff80000fff800 0x597fff00001fff00

def z1069 : W := mkw 0x029002120b162ae9 0x005200424162c55d 0xbfd09f1e3f1e3ffe 0xf7fa13e3c7e3c7ff

def z1070 : W := mkw 0x0560c5a544a14500 0x80ac18b4a89428a0 0x6fe0e7e7c7e1c7c3 0x6dfc1cfcf8fc38f8

def z1071 : W := mkw 0xafba06fadeb24fba 0x55f740df5bd649f7 0x35c007ffff0007ff 0xa6b800ffffe000ff

def z1072 : W := mkw 0x992d680004c99000 0x3325ad0000993200 0xc02ff80000e7f800 0x1805ff00001cff00

def z1073 : W := mkw 0x00052822486ade1a 0x0000a504490d5bc3 0xd200f80000fffe38 0x5a401f00001fffc7

def z1074 : W := mkw 0x99fdfb1427ddb000 0x333fbf6284fbb600 0xcbffff0007fff800 0x797fffe000ffff00

def z1075 : W := mkw 0x99bd680006d99000 0x3337ad0000db3200 0xcbfff80007fff800 0x797fff0000ffff00

def z1076 : W := mkw 0x99fdfc8007ddb000 0x333fbf9000fbb600 0xcfffffe007fff800 0x79fffffc00ffff00

def z1077 : W := mkw 0xaf2b04e806f805b0 0x55e5609d00df00b6 0x3fef07e007f807f8 0x67fde0fc00ff00ff

def z1078 : W := mkw 0xae9b06f8027805b0 0x55d360df004f00b6 0x3fdf07f8071807fc 0x67fbe0ff00e300ff

def z1079 : W := mkw 0x5044f907f907da4a 0x8a089f20ff20fb49 0xc000f807f807f803 0x98001f00ff00ff00

def z1080 : W := mkw 0xfffeffddb69001a0 0x5fffdffbb6d20034 0x3fffffffff1807ff 0xe7ffffffffe300ff

def z1081 : W := mkw 0x052004a245a74740 0x80a4009448b4e8e8 0xefe0e7e7c7e7c7c3 0x7dfc1cfcf8fcf8f8

def z1082 : W := mkw 0x60062fddb0000000 0x0c00c5fbb6000000 0x042f67fff8000007 0x8085ecffff000000

def z1083 : W := mkw 0xfdfeffddb7952140 0xbfbfdffbb6f2a428 0x2dffffffff0001c7 0xa5bfffffffe00038

def z1084 : W := mkw 0x860100224fffffba 0x70c0200449fffff7 0xf200000007fffff8 0x7e40000000ffffff

def z1085 : W := mkw 0x9bfdfa1007ddb0a0 0x337fbf4200fbb614 0xdbfff81807fff83c 0x7b7fff0300ffff07

def z1086 : W := mkw 0xfbf8d795279520e1 0x3f7f1af2a4f2a41c 0x21c00700070001c0 0x243800e000e00038

def z1087 : W := mkw 0x600204ebd8224e1a 0x0c00409d7b0449c3 0x140000fff800063f 0x8280001fff0000c7

def z1088 : W := mkw 0x69fac7ddb0000000 0x0d3f58fbb6000000 0x0dffe7fff8000007 0x81bffcffff000000

def z1089 : W := mkw 0x052045a744a34740 0x80a408b4e89468e8 0x6fe067e7c7e1c7c3 0x6dfc0cfcf8fc38f8

def z1090 : W := mkw 0x78deffddb0000000 0x0f1bdffbb6000000 0x041ffffff8000007 0x8083ffffff000000

def z1091 : W := mkw 0x10d5f800035db000 0x221abf00006bb600 0xcbfff80007fff800 0x797fff0000ffff00

def z1092 : W := mkw 0x0202006ad8224efb 0x0040400d5b0449df 0x340000fff80007ff 0x8680001fff0000ff

def z1093 : W := mkw 0x7ffeffddb00001a0 0x4fffdffbb6000034 0x2dfffffff80001c7 0x85bfffffff000038

def z1094 : W := mkw 0xfa9f3a58ba58b8a9 0x3f53e74b174b1715 0x101f18183818383c 0x8203e30307030707

def z1095 : W := mkw 0xd9fdfb15b7ddb000 0x3b3fbf62b6fbb600 0xcfffff1ffffff807 0xf9ffffe3ffffff00

def z1096 : W := mkw 0x8005280004c99000 0x3000a50000993200 0xca3ff80000fff800 0x5947ff00001fff00

def z1097 : W := mkw 0x0440812645a74740 0x80881024c8b4e8e8 0xefe0e7e7c7e7c7c3 0x7dfc1cfcf8fcf8f8

def z1098 : W := mkw 0x820100224ffffefb 0x3040200449ffffdf 0xf200000007fffff8 0x7e40000000ffffff

def z1099 : W := mkw 0xf9fdff9527ddb000 0x3f3fbff2a4fbb600 0xcfffffe7c7fff803 0x79fffffcf8ffff00

def z1100 : W := mkw 0x0402006ad8224f5a 0x8080400d5b0449eb 0x340000fff80007ff 0x8680001fff0000ff

def z1101 : W := mkw 0x0095280002589000 0x0012a500004b1200 0xcbfff80007fff800 0x797fff0000ffff00

def z1102 : W := mkw 0x260206fa48224fba 0x44c040df490449f7 0x340007f8000007fc 0x068000ff000000ff

def z1103 : W := mkw 0x79feffddb4810000 0x0f3fdffbb6902000 0x4dfffffff8e1c007 0x89bfffffff1c3800

def z1104 : W := mkw 0x0002016fd8224e5a 0x8000402dfb0449cb 0x140000fff800063f 0x8280001fff0000c7

def z1105 : W := mkw 0x0202027af8224ebb 0x0040404f5f0449d7 0x140000fff800063f 0x8280001fff0000c7

def z1106 : W := mkw 0x996df80005cdb000 0x332dbf0000b9b600 0xcbeff80007e7f800 0x797dff0000fcff00

def z1107 : W := mkw 0x01266cc990000000 0x0024cd9932000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z1108 : W := mkw 0xafbb06f8d6f845b2 0x55f760df1adf08b6 0x3fff07f9c7f807fd 0x67ffe0ff38ff00ff

def z1109 : W := mkw 0x029012122a122aa9 0x0052024245424555 0xbfd09f1e3f1e3ffe 0xf7fa13e3c7e3c7ff

def z1110 : W := mkw 0x1046f84890000000 0x0208df0912000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z1111 : W := mkw 0x79feffddb0019000 0x2f3fdffbb6003200 0x4dfffffff801c007 0x89bfffffff003800

def z1112 : W := mkw 0x0560c5a74da74f48 0x80ac18b4e9b4e9e9 0xffe0e7e7c7fffffb 0x7ffc1cfcf8ffffff

def z1113 : W := mkw 0x029013162a122ae9 0x00520262c542455d 0x3fd01f1e3f183ffe 0xe7fa03e3c7e307ff

def z1114 : W := mkw 0x052044a344a34700 0x80a40894689468e0 0xefe0e7e7c7e7c7c3 0x7dfc1cfcf8fcf8f8

def z1115 : W := mkw 0x0040910629062a49 0x00081220c520c549 0xbfd09f1e3f1e3ffe 0xf7fa13e3c7e3c7ff

def z1116 : W := mkw 0x692a07ddb0000000 0x0d2540fbb6000000 0x042f07fff8000007 0x8085e0ffff000000

def z1117 : W := mkw 0x189e384890000000 0x0313c70912000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z1118 : W := mkw 0x780e2fddb0000000 0x0f01c5fbb6000000 0x040f07fff8000007 0x8081e0ffff000000

def z1119 : W := mkw 0x8899000007ddb000 0x3113200000fbb600 0xc21f000007fff800 0x7843e00000ffff00

def z1120 : W := mkw 0xafbd2e9006d891a0 0x55f7a5d200db1234 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z1121 : W := mkw 0x1045f800014db000 0x2208bf000029b600 0xc02ff80000e7f800 0x1805ff00001cff00

def z1122 : W := mkw 0xabbb025806d800b0 0x5577604b00db0016 0x3fff071807f807fc 0x67ffe0e300ff00ff

def z1123 : W := mkw 0x89f9c00007ddb000 0x313f380000fbb600 0xcbffe00007fff800 0x797ffc0000ffff00

def z1124 : W := mkw 0x02d09314231420a0 0x005a126284628414 0xbfd09f1e3f1e3ffe 0xf7fa13e3c7e3c7ff

def z1125 : W := mkw 0x07b306f806f805b0 0x00f660df00df00b6 0x3fff07f807f807fc 0x67ffe0ff00ff00ff

def z1126 : W := mkw 0x289e2a5890000000 0x0513c54b12000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z1127 : W := mkw 0x640207fff8224f5a 0x8c8040ffff0449eb 0x340007fff80007ff 0x868000ffff0000ff

def z1128 : W := mkw 0x89f9900007ddb000 0x313f320000fbb600 0xcbff980007fff800 0x797ff30000ffff00

def z1129 : W := mkw 0x99fdf80007ddb000 0x333fbf0000fbb600 0xcffff81e3ffff806 0xf9ffff03c7ffff00

def z1130 : W := mkw 0x8929000007ddb000 0x3125200000fbb600 0xc22f000007fff800 0x7845e00000ffff00

def z1131 : W := mkw 0x260207ff68224ff9 0xc4c040ffed0449ff 0x340007fff80007ff 0x868000ffff0000ff

def z1132 : W := mkw 0x79feffddb1050000 0x0f3fdffbb620a000 0xcdfffffff807c007 0x99bfffffff00f800

def z1133 : W := mkw 0x9bfdfb1427ddb0e1 0x337fbf6284fbb61c 0xffffff1807fffffc 0x7fffffe300ffffff

def z1134 : W := mkw 0x000205efd8224e1a 0x000040bdfb0449c3 0x140007fff800063f 0x828000ffff0000c7

def z1135 : W := mkw 0x060207fff8224ffb 0x80c040ffff0449ff 0x340007fff80007ff 0x868000ffff0000ff

def z1136 : W := mkw 0x5046f94db0000000 0x0a08df29b6000000 0x002ff8e7f8000003 0x8005ff1cff000000

def z1137 : W := mkw 0x200206fad8224e1a 0x040040df5b0449c3 0x140007fff800063f 0x828000ffff0000c7

def z1138 : W := mkw 0x79be6ed990000000 0x0f37cddb32000000 0x0dfffffff8000007 0x81bfffffff000000

def z1139 : W := mkw 0x029002100a1008a8 0x0052004201420115 0x3fd01f183f183ffc 0xe7fa03e307e307ff

def z1140 : W := mkw 0xefbb06f996f805b0 0x5df760df32df00b6 0x3fff07f9c7f807fd 0x67ffe0ff38ff00ff

def z1141 : W := mkw 0x79feffddb1040040 0x0f3fdffbb6208008 0x2dffffffff0001c7 0xa5bfffffffe00038

def z1142 : W := mkw 0x0560c5a745a74740 0x80ac18b4e8b4e8e8 0xfff0e7ffc7ffc7ff 0x7ffe1cfff8fff8ff

def z1143 : W := mkw 0x00963a58b0000000 0x0012c74b16000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z1144 : W := mkw 0x50063848b0000000 0x0a00c70916000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z1145 : W := mkw 0x7a9f3a58ba58b8bb 0x0f53e74b174b1717 0x101f18183818383c 0x8203e30307030707

def z1146 : W := mkw 0x1005680000499000 0x2200ad0000093200 0xca3ff80000fff800 0x5947ff00001fff00

def z1147 : W := mkw 0xf9feffddb7952000 0x3f3fdffbb6f2a400 0xcfffffffffe7c007 0xf9fffffffffcf800

def z1148 : W := mkw 0x02d0d3172b162ae9 0x005a1a62e562c55d 0xbfd0ff1fff1e3fff 0xf7fa1fe3ffe3c7ff

def z1149 : W := mkw 0x0007286890689410 0x0000e50d120d1282 0xde3ff8fff8fffe3f 0xdbc7ff1fff1fffc7

def z1150 : W := mkw 0x79feffddb0000000 0x0f3fdffbb6000000 0x05df1ffff8000007 0x80bbe3ffff000000

def z1151 : W := mkw 0x4002016ff8224e1a 0x0800402dff0449c3 0x140000fff800063f 0x8280001fff0000c7

def z1152 : W := mkw 0x889d280002589000 0x1113a500004b1200 0xca3ff80000fff800 0x5947ff00001fff00

def z1153 : W := mkw 0x0044a906d906da4a 0x00089520db20db49 0xc000f807f807f803 0x98001f00ff00ff00

def z1154 : W := mkw 0x0240831629060ae9 0x00481062c520c15d 0xbfd09f1e3f1e3ffe 0xf7fa13e3c7e3c7ff

def z1155 : W := mkw 0x09be284890000000 0x0137c50912000000 0x0dfff8fff8000007 0x81bfff1fff000000

def z1156 : W := mkw 0x029012326a326ea9 0x005202464d464dd5 0xde30f8fff8fffe3f 0xdbc61f1fff1fffc7

def z1157 : W := mkw 0x0005280000489000 0x0000a50000091200 0xde3ff81800fffe3c 0x5bc7ff03001fffc7

def z1158 : W := mkw 0x79fdff9520489000 0x0f3fbff2a4091200 0xcbffff0000fff800 0x597fffe0001fff00

def z1159 : W := mkw 0x9dfdfc8007ddb100 0x33bfbf9000fbb620 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z1160 : W := mkw 0x0002004890000000 0x0000400912000000 0x0c3f00fff8000007 0x8187e01fff000000

def z1161 : W := mkw 0xad2f6ce9d4e9d512 0xd5a5ed9d3a9d3aa2 0x402f60e1c0e1c001 0x0805ec1c381c3800

def z1162 : W := mkw 0xafb906b24efadfba 0x55f720d649df5bf7 0xf3c0070007fffff8 0x7e7800e000ffffff

def z1163 : W := mkw 0x872304e806f805b0 0x50e4609d00df00b6 0x3fff07f807f807fc 0x67ffe0ff00ff00ff

def z1164 : W := mkw 0x01262cc890000000 0x0024c59912000000 0x0dfffffff8000007 0x81bfffffff000000

def z1165 : W := mkw 0x79feffddb1050040 0x8f3fdffbb620a008 0x0dfffffff8000007 0x81bfffffff000000

def z1166 : W := mkw 0xbdfdfc8007ddb100 0x77bfbf9000fbb620 0xcbfff80007fff800 0x797fff0000ffff00

def z1167 : W := mkw 0x0002016ef8224e5b 0x0000402ddf0449cb 0x140000fff800063f 0x8280001fff0000c7

def z1168 : W := mkw 0x2bbb06f8027804b0 0x057760df004f0096 0x3fff07f807f807fc 0x67ffe0ff00ff00ff

def z1169 : W := mkw 0xafbb06f846f845b0 0x55f760df08df08b6 0x7fff67f9c7f9c7fd 0x6fffecff38ff38ff

def z1170 : W := mkw 0x0560c5a745a74740 0x80ac18b4e8b4e8e8 0xe1e0e7e7c7e7c1c3 0x3c3c1cfcf8fcf838

def z1171 : W := mkw 0x79fefa58b0000000 0x0f3fdf4b16000000 0x0dfff8fff8000007 0x81bfff1fff000000

def z1172 : W := mkw 0xf9fdfa1027ddb000 0x3f3fbf4204fbb600 0xcbfff80007fff800 0x797fff0000ffff00

def z1173 : W := mkw 0x796efdcdb0000000 0x0f2ddfb9b6000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z1174 : W := mkw 0x99fdf90507ddb000 0x333fbf20a0fbb600 0xcbfff807c7fff803 0x797fff00f8ffff00

def z1175 : W := mkw 0x800528000258b000 0x3000a500004b1600 0xca3ff80000fff800 0x5947ff00001fff00

def z1176 : W := mkw 0x0562c5efdda74f5a 0x80ac58bdfbb4e9eb 0x35c007ffff0007ff 0xa6b800ffffe000ff

def z1177 : W := mkw 0x02010022486adefb 0x00402004490d5bdf 0xf200000000fffff8 0x5e400000001fffff

def z1178 : W := mkw 0xaa9b0278027804b0 0x5553604f004f0096 0x3fff07f807f807fc 0x67ffe0ff00ff00ff

def z1179 : W := mkw 0x00d0931629060a48 0x001a1262c520c149 0xbfd09f1e3f1e3ffe 0xf7fa13e3c7e3c7ff

def z1180 : W := mkw 0x00010022486ade1a 0x00002004490d5bc3 0xde10001800fffe3c 0x5bc20003001fffc7

def z1181 : W := mkw 0x0040c12741274640 0x80081824e824e8c8 0xefe0e7e7c7e7c7c3 0x7dfc1cfcf8fcf8f8

def z1182 : W := mkw 0xafb9069006d801a0 0x55f720d200db0034 0x3fff071807f807fc 0x67ffe0e300ff00ff

def z1183 : W := mkw 0x600207ddb0000000 0x0c0040fbb6000000 0x0c3f07fff8000007 0x8187e0ffff000000

def z1184 : W := mkw 0x9ad893162b162ae9 0x335b1262c562c55d 0xbfd09f1e3f1e3ffe 0xf7fa13e3c7e3c7ff

def z1185 : W := mkw 0xd9fdfd85b7ddb000 0x3b3fbfb0b6fbb600 0xcfffffe7fffff803 0xf9fffffcffffff00

def z1186 : W := mkw 0x8bbb027806f804b0 0x1177604f00df0096 0x3fff07f807f807fc 0x67ffe0ff00ff00ff

def z1187 : W := mkw 0x240204ead8224f1a 0x4480409d5b0449e3 0x140000fff800063f 0x8280001fff0000c7

def z1188 : W := mkw 0x0045e800014d9000 0x0008bd000029b200 0xca3ff80000fff800 0x5947ff00001fff00

def z1189 : W := mkw 0x272306f804e805b0 0x44e460df009d00b6 0x3fff07f807f807fc 0x67ffe0ff00ff00ff

def z1190 : W := mkw 0x99f9d00007ddb000 0x333f3a0000fbb600 0xcbff000007fff800 0x797fe00000ffff00

def z1191 : W := mkw 0x0560d5a765a76741 0x80ac1ab4ecb4ece8 0xefe0e7e7c7e7c7c3 0x7dfc1cfcf8fcf8f8

def z1192 : W := mkw 0x860100224fffdffa 0xd0c0200449fffbff 0xf200000007fffff8 0x7e40000000ffffff

def z1193 : W := mkw 0x0560c5a744a24700 0x00ac18b4e89448e0 0xefe0e7e7c7e7c7c3 0x7dfc1cfcf8fcf8f8

def z1194 : W := mkw 0x0007284a984a9a08 0x0000e50953095341 0xde3ff8fff8fffe3f 0xdbc7ff1fff1fffc7

def z1195 : W := mkw 0x800100224efade1a 0x1000200449df5bc3 0xd200000007fffe38 0x7a40000000ffffc7

def z1196 : W := mkw 0x9dfdfd8507ddb140 0xb3bfbfb0a0fbb628 0xefffffe7c7fff9c3 0x7dfffffcf8ffff38

def z1197 : W := mkw 0x0561c5a74defdf5a 0x80ac38b4e9bdfbeb 0xf3c0070007fffff8 0x7e7800e000ffffff

def z1198 : W := mkw 0x0166e84895850000 0x002cdd0912b0a000 0xcffff8ffffe7c007 0xf9ffff1ffffcf800

def z1199 : W := mkw 0x9045f80007ddb000 0x3208bf0000fbb600 0xca3ff80007fff800 0x7947ff0000ffff00

def z1200 : W := mkw 0x00062b5cb0000000 0x0000c56b96000000 0x0c3ffffff8000007 0x8187ffffff000000

def z1201 : W := mkw 0x1045f822496ffe1a 0x2208bf04492dffc3 0xd200f80000fffe38 0x5a401f00001fffc7

def z1202 : W := mkw 0x99fef84897952000 0x333fdf0912f2a400 0x0dfff8ffff000007 0xa1bfff1fffe00000

def z1203 : W := mkw 0x0202027ad8224eba 0x0040404f5b0449d7 0x340007fff80007ff 0x868000ffff0000ff

def z1204 : W := mkw 0xf9fdfc8107ddb000 0x3f3fbf9020fbb600 0xcbfff80007fff800 0x797fff0000ffff00

def z1205 : W := mkw 0x024081060b162ae9 0x00481020c162c55d 0xbfd09f1e3f1e3ffe 0xf7fa13e3c7e3c7ff

def z1206 : W := mkw 0x99fdf80007ddb000 0x333fbf0000fbb600 0xc03ff80000fff800 0x1807ff00001fff00

def z1207 : W := mkw 0x0162c5efd8224e1a 0x002c58bdfb0449c3 0x1de0e7fff800063f 0x83bc1cffff0000c7

def z1208 : W := mkw 0x0006286ad8224e08 0x0000c50d5b0449c1 0xde3ff8fff8fffe3f 0xdbc7ff1fff1fffc7

def z1209 : W := mkw 0x0006284890000000 0x0000c50912000000 0x042f60fff8000007 0x8085ec1fff000000

def z1210 : W := mkw 0x7ad893162b162ae9 0x0f5b1262c562c55d 0xbfd09f1e3f1e3ffe 0xf7fa13e3c7e3c7ff

def z1211 : W := mkw 0xafbb16f826f805b0 0x55f762df04df00b6 0x3fff1ff83ff807fc 0xe7ffe3ff07ff00ff

def z1212 : W := mkw 0x99fdff9527ddb000 0x333fbff2a4fbb600 0xcffffffffffff807 0xf9ffffffffffff00

def z1213 : W := mkw 0x8005280007ddb000 0x3000a50000fbb600 0xc21f180007fff800 0x7843e30000ffff00

def z1214 : W := mkw 0x60062a58b0000000 0x0c00c54b16000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z1215 : W := mkw 0x0002006ad8224e1a 0x0000400d5b0449c3 0x100000183800063c 0x82000003070000c7

def z1216 : W := mkw 0x040100224ceadf1a 0x00802004499d5be3 0xf200000007fffff8 0x7e40000000ffffff

def z1217 : W := mkw 0x00052822486ade08 0x0000a504490d5bc1 0xde3ff8fff8fffe3f 0xdbc7ff1fff1fffc7

def z1218 : W := mkw 0x7bfeffddb31420a0 0x0f7fdffbb6628414 0xbfffffffff1e3fff 0xf7ffffffffe3c7ff

def z1219 : W := mkw 0x2fba06f806b005a0 0x05f740df00d600b4 0x3fff07f807f807fc 0x67ffe0ff00ff00ff

def z1220 : W := mkw 0x0005280000489000 0x0000a50000091200 0xc02ff80000e7f800 0x1805ff00001cff00

def z1221 : W := mkw 0x260207ffd8224ffa 0xc4c040fffb0449ff 0x340007fff80007ff 0x868000ffff0000ff

def z1222 : W := mkw 0x660207fff8224fba 0x4cc040ffff0449f7 0x340007fff80007ff 0x868000ffff0000ff

def z1223 : W := mkw 0x0005280000489000 0x0000a50000091200 0xc21f180000fff800 0x5843e300001fff00

def z1224 : W := mkw 0x79feffddb0000000 0x0f3fdffbb6000000 0x1ffffffff818063f 0xc3ffffffff0300c7

def z1225 : W := mkw 0x000100224defde1a 0x0000200449bdfbc3 0xd200000007fffe38 0x7a40000000ffffc7

def z1226 : W := mkw 0x056085a645a64740 0x00ac10b4c8b4c8e8 0xefe0e7e7c7e7c7c3 0x7dfc1cfcf8fcf8f8

def z1227 : W := mkw 0xaa9f2a58925890b2 0x5553e54b124b1216 0x101f00180018003c 0x0203e00300030007

def z1228 : W := mkw 0x980d280000489000 0x3301a50000091200 0xca3ff80000fff800 0x5947ff00001fff00

def z1229 : W := mkw 0x9d2f6ce9d4e9d512 0xb3a5ed9d3a9d3aa2 0x402f60e1c0e1c001 0x0805ec1c381c3800

def z1230 : W := mkw 0x29fad7dd20000000 0x053f5afba4000000 0x0dfffffff8000007 0x81bfffffff000000

def z1231 : W := mkw 0x892d280004c89000 0x1125a50000991200 0xca3ff80000fff800 0x5947ff00001fff00

def z1232 : W := mkw 0x992d680007ddb000 0x3325ad0000fbb600 0xca3ff80007fff800 0x7947ff0000ffff00

def z1233 : W := mkw 0x0044b906b906ba4b 0x00089720d720d749 0x8000980638063802 0x90001300c700c700

def z1234 : W := mkw 0x8a990210025800a0 0x11532042004b0014 0x3fdf0718071807fc 0x67fbe0e300e300ff

def z1235 : W := mkw 0x7dfeffddb4800100 0x0fbfdffbb6900020 0x2dffffffff0001c7 0xa5bfffffffe00038

def z1236 : W := mkw 0x620207fff8224efb 0x0c4040ffff0449df 0x340007fff80007ff 0x868000ffff0000ff

def z1237 : W := mkw 0x02952a10025890a0 0x0052a542004b1214 0xffffff1807fffffc 0x7fffffe300ffffff

def z1238 : W := mkw 0x0005280000489000 0x0000a50000091200 0xce3ff8e7c0fff803 0x59c7ff1cf81fff00

def z1239 : W := mkw 0x00d091060b162a48 0x001a1220c162c549 0xbfd09f1e3f1e3ffe 0xf7fa13e3c7e3c7ff

def z1240 : W := mkw 0x02930258025800b0 0x0052604b004b0016 0x3fdf0718071807fc 0x67fbe0e300e300ff

def z1241 : W := mkw 0x040204ead8224f1a 0x0080409d5b0449e3 0x340007fff80007ff 0x868000ffff0000ff

def z1242 : W := mkw 0x99fdf90507ddb040 0xb33fbf20a0fbb608 0xcbfff80007fff800 0x797fff0000ffff00

def z1243 : W := mkw 0x0003006800680410 0x0000600d000d0082 0x3fff07f807f807fc 0x67ffe0ff00ff00ff

def z1244 : W := mkw 0x000100224b7efe1a 0x00002004496fdfc3 0xd200000007fffe38 0x7a40000000ffffc7

def z1245 : W := mkw 0x05272ce8d4e8d512 0x00a4e59d1a9d1aa2 0x402f60e1c0e1c001 0x0805ec1c381c3800

def z1246 : W := mkw 0xafbb46f906f905b0 0xd5f768df20df20b6 0x3fff07f807f807fc 0x67ffe0ff00ff00ff

def z1247 : W := mkw 0x0160c5a741264640 0x002c18b4e824c8c8 0xefe0e7e7c7e7c7c3 0x7dfc1cfcf8fcf8f8

def z1248 : W := mkw 0x796efdcdb0000000 0x0f2ddfb9b6000000 0x0defffe7f8000003 0x81bdfffcff000000

def z1249 : W := mkw 0x0125280004c89000 0x0024a50000991200 0xcbfff80007fff800 0x797fff0000ffff00

def z1250 : W := mkw 0x0292027ada324eba 0x0052404f5b4649d7 0x3fd007ffff1807ff 0xe7fa00ffffe300ff

def z1251 : W := mkw 0x0407286ad86adf5a 0x8080e50d5b0d5beb 0xfe3ff8fff8ffffff 0xdfc7ff1fff1fffff

def z1252 : W := mkw 0x0166e84890000000 0x002cdd0912000000 0x0dfff8fff8000007 0x81bfff1fff000000

def z1253 : W := mkw 0x8fb906b006f805a0 0x11f720d600df00b4 0x3fff07f807f807fc 0x67ffe0ff00ff00ff

def z1254 : W := mkw 0x0006284890000000 0x0000c50912000000 0xce3ff8fff8e7c007 0xd9c7ff1fff1cf800

def z1255 : W := mkw 0x1044f90629062a49 0x02089f20c520c549 0x8000f80638063802 0x90001f00c700c700

def z1256 : W := mkw 0x00010022486ade1a 0x00002004490d5bc3 0xda20e00000fffe38 0x5b441c00001fffc7

def z1257 : W := mkw 0x5006684990000000 0x0a00cd0932000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z1258 : W := mkw 0x99bd780006d9b000 0x3337af0000db3600 0xca3ff80000fff800 0x5947ff00001fff00

def z1259 : W := mkw 0x99fdf80006d89000 0x133fbf0000db1200 0xcbfff80007fff800 0x797fff0000ffff00

def z1260 : W := mkw 0x00010022496ede5a 0x00002004492ddbcb 0xf200000007fffff8 0x7e40000000ffffff

def z1261 : W := mkw 0x00010022486ade1a 0x00002004490d5bc3 0xc000000000e7f800 0x18000000001cff00

def z1262 : W := mkw 0x79be7ed9b0000000 0x0f37cfdb36000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z1263 : W := mkw 0x020100224a7afebb 0x00402004494f5fd7 0xd200000000fffe38 0x5a400000001fffc7

def z1264 : W := mkw 0x00d6b84890000000 0x001ad70912000000 0x0dfff8fff8000007 0x81bfff1fff000000

def z1265 : W := mkw 0xba9f3a589a58b8ba 0x7753e74b134b1717 0x101f18183818383c 0x8203e30307030707

def z1266 : W := mkw 0x50d6fb5db0000000 0x0a1adf6bb6000000 0x0dfffffff8000007 0x81bfffffff000000

def z1267 : W := mkw 0x89fde80007dd9000 0x113fbd0000fbb200 0xcbfff80007fff800 0x797fff0000ffff00

def z1268 : W := mkw 0xafbe2ed8969001a0 0x55f7c5db12d20034 0x2dffffffff0001c7 0xa5bfffffffe00038

def z1269 : W := mkw 0xafbb06f846f8d5b2 0x55f760df08df1ab6 0x7fff07f807f9c7fc 0x6fffe0ff00ff38ff

def z1270 : W := mkw 0x02d2937efb366efb 0x005a526fdf66cddf 0x35c007ffff0007ff 0xa6b800ffffe000ff

def z1271 : W := mkw 0xad2b04e804e80510 0x55a5609d009d00a2 0x3fff07f807f807fc 0x67ffe0ff00ff00ff

def z1272 : W := mkw 0x7bfeffddb21000a0 0x0f7fdffbb6420014 0x1dfffffff818003f 0x83bfffffff030007

def z1273 : W := mkw 0x29ba06d890000000 0x053740db12000000 0x0dff07fff8000007 0x81bfe0ffff000000

def z1274 : W := mkw 0x99fdfc8107ddb000 0x333fbf9020fbb600 0xcbfff8e1c7fff801 0x797fff1c38ffff00

def z1275 : W := mkw 0xd9fdf800b7ddb000 0x3b3fbf0016fbb600 0xcbfff8003ffff800 0xf97fff0007ffff00

def z1276 : W := mkw 0xaf2b06f804e805b0 0x55e560df009d00b6 0x3fef07f807e007fc 0x67fde0ff00fc00ff

def z1277 : W := mkw 0x7bfeffddb21020a1 0x0f7fdffbb6420414 0x0dfffffff8000007 0x81bfffffff000000

def z1278 : W := mkw 0x780e284890000000 0x0f01c50912000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z1279 : W := mkw 0x02d083160b160ae8 0x005a1062c162c15d 0xbfd09f1e3f1e3ffe 0xf7fa13e3c7e3c7ff

def z1280 : W := mkw 0x99fdf90427ddb000 0x333fbf2084fbb600 0xcbfff8063ffff802 0xf97fff00c7ffff00

def z1281 : W := mkw 0x000728489848981a 0x0000e50913091303 0xde3ff8fff8fff83f 0xdbc7ff1fff1fff07

def z1282 : W := mkw 0x996de80005cd9000 0x332dbd0000b9b200 0xcbfff80007fff800 0x797fff0000ffff00

def z1283 : W := mkw 0x79feffddb1040000 0x0f3fdffbb6208000 0x8fffffffff060007 0xf1ffffffffe0c000

def z1284 : W := mkw 0xafbb06f806f995b0 0x75f760df00df32b6 0x7fff07f807f9c7fc 0x6fffe0ff00ff38ff

def z1285 : W := mkw 0x78debb5cb0000000 0x0f1bd76b96000000 0x0dfffffff8000007 0x81bfffffff000000

def z1286 : W := mkw 0x0047a94e994e9a5a 0x0008f529d329d34b 0xbfdf9f1e3f1e3ffe 0xf7fbf3e3c7e3c7ff

def z1287 : W := mkw 0x100538000048b000 0x2200a70000091600 0xca3ff80000fff800 0x5947ff00001fff00

def z1288 : W := mkw 0x989d380007ddb000 0x3313a70000fbb600 0xca3ff80007fff800 0x7947ff0000ffff00

def z1289 : W := mkw 0xf9fdff9527ddb000 0x3f3fbff2a4fbb600 0xcfffff1e3ffff806 0xf9ffffe3c7ffff00

def z1290 : W := mkw 0x0046b94cb0000000 0x0008d72996000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z1291 : W := mkw 0x8165e80007ddb000 0x302cbd0000fbb600 0xcbfff80007fff800 0x797fff0000ffff00

def z1292 : W := mkw 0x99fdfa1027ddb000 0x333fbf4204fbb600 0xcbfff8183ffff804 0xf97fff0307ffff00

def z1293 : W := mkw 0x60062fddb0000000 0x0c00c5fbb6000000 0x041f1ffff8000007 0x8083e3ffff000000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z2,z7,z3,z8,z5,z9,z6]),(0,[z3,z10,z4,z11,z5,z9,z6]),(0,[z12,z2,z3,z4,z13,z9,z6]),(0,[z12,z2,z14,z3,z4,z9,z6]),(0,[z15,z2,z3,z4,z16,z5,z6]),(1,[z2,z3,z4,z5,z6,z17]),(0,[z2,z3,z4,z18,z5,z9,z6]),(0,[z2,z3,z4,z19,z9,z6,z20]),(0,[z21,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z22,z4,z5,z9,z6])],[(0,[z23,z24,z2,z3,z4,z9,z6]),(1,[z2,z3,z4,z5,z6,z25])],[(0,[z2,z3,z4,z5,z26,z9,z6])],[(0,[z12,z2,z27,z3,z4,z9,z6]),(0,[z15,z2,z3,z28,z4,z5,z6]),(0,[z2,z29,z3,z4,z5,z9,z6]),(0,[z2,z30,z3,z4,z5,z9,z6])],[(0,[z2,z3,z4,z5,z31,z9,z6]),(0,[z24,z2,z3,z4,z9,z6,z20]),(0,[z1,z2,z3,z4,z32,z5,z6]),(0,[z2,z33,z3,z4,z34,z9,z6]),(0,[z35,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z36,z4,z5,z9,z6])],[(0,[z12,z2,z37,z3,z4,z9,z6]),(0,[z2,z3,z28,z4,z5,z9,z6]),(0,[z1,z2,z38,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z39,z6]),(0,[z40,z2,z3,z41,z4,z5,z9]),(0,[z2,z3,z4,z5,z9,z42,z6]),(0,[z2,z43,z3,z4,z5,z9,z6])],[(0,[z1,z2,z3,z4,z11,z5,z6]),(1,[z2,z3,z44,z4,z5,z9]),(1,[z2,z45,z3,z4,z5,z9]),(0,[z46,z24,z2,z3,z4,z9,z6]),(0,[z12,z2,z3,z4,z5,z9,z6]),(0,[z2,z47,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z48])],[(1,[z2,z3,z49,z5,z9,z6]),(0,[z24,z2,z50,z3,z4,z9,z6]),(0,[z2,z3,z51,z4,z5,z9,z6])]],
   [[(0,[z12,z2,z33,z3,z4,z9,z6]),(0,[z2,z3,z4,z52,z5,z9,z6]),(0,[z2,z53,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z54,z6]),(0,[z2,z55,z3,z4,z5,z39,z6]),(0,[z2,z3,z4,z5,z56,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z57]),(0,[z2,z3,z4,z58,z5,z9,z6])],[(1,[z59,z3,z4,z5,z9,z60])],[(0,[z61,z3,z10,z4,z5,z9,z6]),(0,[z24,z2,z3,z62,z4,z9,z6]),(0,[z2,z3,z4,z63,z5,z64,z6]),(0,[z1,z2,z3,z4,z5,z34,z6]),(0,[z2,z3,z4,z65,z5,z9,z6]),(0,[z66,z2,z3,z4,z5,z9,z6])],[(0,[z61,z2,z3,z10,z5,z9,z6]),(0,[z2,z67,z3,z4,z5,z9,z6]),(0,[z2,z68,z3,z4,z5,z9,z6])],[(1,[z2,z3,z4,z5,z69,z6]),(0,[z24,z2,z3,z4,z70,z9,z6]),(0,[z15,z2,z3,z36,z4,z5,z6]),(0,[z2,z3,z4,z5,z9,z6,z71]),(0,[z2,z3,z4,z5,z9,z6,z72]),(0,[z2,z73,z3,z4,z74,z9,z6]),(0,[z2,z3,z36,z4,z5,z75,z6])],[(0,[z24,z2,z47,z3,z4,z9,z6]),(0,[z76,z2,z3,z4,z5,z9,z6]),(0,[z1,z2,z3,z4,z5,z77,z6]),(0,[z2,z3,z4,z5,z78,z9,z6])],[(0,[z2,z3,z4,z79,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z80,z6]),(0,[z2,z3,z4,z5,z9,z81,z6]),(0,[z2,z82,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z83])],[(0,[z24,z2,z84,z3,z4,z9,z6]),(0,[z24,z2,z3,z85,z4,z9,z6]),(1,[z1,z15,z3,z4,z5,z6]),(0,[z15,z2,z27,z3,z4,z5,z6]),(0,[z2,z3,z4,z86,z9,z87,z6]),(0,[z1,z2,z3,z4,z5,z6,z88]),(0,[z2,z3,z4,z89,z34,z9,z6]),(1,[z2,z90,z3,z5,z9,z91])]],
   [[(0,[z0,z2,z27,z4,z5,z9,z6]),(0,[z2,z3,z92,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z93,z9,z6]),(0,[z2,z3,z4,z94,z5,z9,z6]),(0,[z2,z95,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z96]),(0,[z2,z3,z4,z5,z97,z75,z6]),(0,[z2,z3,z4,z98,z5,z6,z99])],[(0,[z40,z15,z2,z3,z4,z5,z6]),(0,[z15,z2,z37,z3,z4,z5,z6]),(0,[z2,z3,z4,z100,z101,z9,z6]),(0,[z2,z3,z4,z5,z102,z9,z6]),(0,[z2,z103,z3,z4,z5,z13,z9]),(0,[z2,z3,z104,z4,z5,z9,z6]),(0,[z2,z105,z3,z4,z5,z9,z6])],[(0,[z106,z24,z2,z3,z4,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z107]),(0,[z108,z15,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z70,z5,z9,z6])],[(0,[z2,z45,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z63,z5,z9,z6]),(0,[z2,z3,z4,z109,z5,z9,z6]),(0,[z110,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z111,z9,z6]),(1,[z2,z3,z4,z5,z112,z6]),(0,[z2,z3,z4,z113,z5,z114,z9])],[(0,[z0,z12,z2,z3,z4,z9,z6]),(1,[z24,z2,z3,z4,z9,z6]),(0,[z24,z2,z3,z4,z75,z9,z6]),(0,[z15,z2,z33,z3,z4,z5,z6]),(0,[z2,z3,z4,z115,z5,z9,z6])],[(0,[z2,z3,z4,z116,z5,z9,z6]),(0,[z24,z2,z3,z4,z16,z9,z6]),(0,[z12,z24,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z117,z5,z9,z6]),(0,[z2,z103,z37,z4,z5,z9,z6]),(0,[z118,z2,z3,z4,z5,z9,z6]),(0,[z2,z103,z3,z4,z113,z5,z9]),(0,[z2,z3,z4,z5,z119,z9,z6]),(0,[z2,z120,z3,z4,z5,z9,z6])],[(1,[z2,z121,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z9,z6,z122])],[(0,[z2,z123,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z124,z9,z6]),(0,[z2,z125,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z126,z5,z9,z6])]],
   [[(0,[z2,z3,z4,z127,z5,z9,z6]),(0,[z2,z128,z3,z8,z4,z5,z6]),(0,[z2,z3,z4,z129,z5,z9,z6]),(0,[z2,z3,z4,z5,z130,z9,z6]),(0,[z2,z84,z3,z4,z5,z13,z9])],[(0,[z131,z50,z3,z4,z5,z9,z6]),(0,[z12,z2,z3,z4,z9,z6,z132]),(0,[z15,z2,z3,z4,z133,z5,z6]),(0,[z1,z2,z3,z134,z4,z5,z6]),(0,[z2,z135,z3,z4,z5,z9,z6]),(0,[z136,z2,z3,z4,z5,z9,z6]),(0,[z2,z103,z3,z4,z137,z9,z6]),(0,[z2,z73,z3,z4,z119,z9,z6]),(0,[z2,z3,z85,z4,z74,z9,z6])],[(0,[z12,z2,z103,z3,z4,z9,z6]),(0,[z1,z2,z3,z4,z5,z6,z138]),(0,[z2,z3,z4,z5,z9,z6,z139]),(0,[z2,z3,z4,z140,z5,z9,z6]),(0,[z2,z3,z4,z141,z5,z9,z6]),(0,[z142,z2,z3,z4,z5,z9,z6])],[(0,[z2,z3,z4,z5,z143,z9,z6])],[(0,[z144,z61,z3,z4,z5,z9,z6]),(0,[z145,z12,z2,z3,z4,z9,z6]),(0,[z146,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z147,z9,z6]),(1,[z2,z3,z4,z5,z148,z9]),(0,[z2,z3,z4,z5,z97,z39,z6]),(0,[z2,z103,z4,z5,z9,z6,z149]),(0,[z2,z84,z3,z4,z113,z5,z9])],[(0,[z2,z3,z4,z5,z9,z6,z150]),(0,[z40,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z151]),(0,[z2,z84,z3,z22,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z152,z6]),(0,[z2,z3,z4,z5,z153,z9,z6])],[(0,[z0,z2,z4,z5,z9,z77,z6]),(0,[z2,z3,z4,z5,z154,z9,z6]),(0,[z15,z2,z3,z4,z5,z6,z150]),(0,[z2,z3,z4,z155,z9,z6,z156]),(0,[z2,z3,z4,z5,z157,z9,z6]),(0,[z2,z38,z3,z4,z5,z158,z6])],[(0,[z159,z2,z3,z4,z5,z9,z6]),(0,[z2,z160,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z60,z6]),(0,[z2,z3,z4,z5,z161,z9,z6])]],
   [[(1,[z2,z3,z162,z4,z5,z6]),(0,[z2,z3,z4,z5,z163,z9,z6]),(0,[z15,z2,z3,z4,z5,z60,z6]),(0,[z1,z2,z3,z4,z5,z164,z6]),(0,[z165,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z166,z5,z9,z6]),(0,[z2,z3,z4,z5,z75,z9,z6]),(0,[z167,z2,z3,z4,z5,z9,z6])],[(0,[z168,z2,z3,z4,z5,z9,z6]),(0,[z1,z2,z50,z3,z4,z5,z6]),(0,[z2,z3,z10,z4,z5,z9,z6]),(0,[z24,z2,z3,z36,z4,z9,z6]),(0,[z24,z2,z3,z4,z13,z9,z6]),(0,[z24,z2,z14,z3,z4,z9,z6]),(0,[z12,z2,z3,z169,z4,z9,z6]),(1,[z2,z3,z5,z9,z170,z6]),(0,[z2,z84,z3,z4,z5,z9,z77]),(0,[z2,z171,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z172,z6])],[(0,[z2,z3,z173,z4,z5,z9,z6]),(0,[z2,z3,z4,z174,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z175,z6]),(0,[z40,z59,z3,z4,z5,z9,z6])],[(0,[z2,z176,z3,z8,z4,z5,z9]),(1,[z2,z4,z5,z9,z177,z6]),(0,[z2,z3,z4,z19,z5,z9,z6]),(0,[z2,z3,z4,z5,z158,z6,z138]),(0,[z2,z90,z3,z41,z5,z9,z6])],[(1,[z2,z176,z3,z4,z5,z9]),(0,[z131,z2,z27,z4,z5,z9,z6]),(0,[z24,z2,z27,z3,z4,z9,z6]),(1,[z2,z3,z4,z178,z5,z6]),(0,[z12,z15,z2,z3,z4,z9,z6]),(0,[z2,z179,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z180,z9,z6]),(0,[z2,z3,z4,z181,z5,z9,z6])],[(0,[z182,z2,z3,z4,z5,z9,z6]),(0,[z183,z2,z3,z4,z5,z9,z6]),(0,[z15,z2,z3,z4,z5,z184,z6]),(0,[z2,z185,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z186,z9,z6]),(0,[z2,z90,z3,z5,z9,z91,z6])],[(0,[z24,z2,z37,z3,z4,z9,z6]),(0,[z12,z2,z3,z4,z187,z9,z6]),(0,[z12,z2,z73,z3,z4,z9,z6]),(0,[z1,z2,z3,z4,z70,z5,z6]),(0,[z2,z3,z4,z5,z9,z6,z188]),(0,[z2,z189,z3,z4,z5,z9,z6]),(0,[z2,z190,z3,z4,z5,z9,z6])],[(0,[z0,z2,z103,z4,z5,z9,z6]),(0,[z24,z2,z3,z4,z5,z9,z6]),(0,[z191,z12,z2,z3,z4,z9,z6]),(0,[z12,z2,z3,z4,z63,z9,z6]),(1,[z2,z3,z4,z192,z9,z6]),(1,[z1,z3,z4,z5,z101,z6]),(0,[z1,z2,z47,z3,z4,z5,z6]),(1,[z2,z3,z4,z5,z54,z6]),(0,[z2,z3,z4,z5,z9,z158,z6]),(0,[z2,z3,z4,z193,z5,z9,z6])]],
   [[(0,[z61,z2,z27,z3,z5,z9,z6]),(0,[z15,z2,z3,z4,z5,z158,z6]),(0,[z2,z194,z3,z4,z5,z9,z6]),(0,[z2,z84,z4,z5,z9,z77,z6]),(0,[z2,z3,z4,z195,z5,z9,z6])],[(0,[z196,z2,z3,z4,z5,z9,z6]),(0,[z12,z2,z3,z10,z4,z9,z6]),(0,[z24,z2,z33,z3,z4,z9,z6]),(0,[z12,z2,z3,z4,z98,z9,z6]),(0,[z1,z2,z84,z3,z4,z5,z6]),(0,[z1,z2,z3,z85,z4,z5,z6]),(0,[z2,z3,z4,z5,z9,z6,z197]),(0,[z2,z3,z4,z5,z9,z6,z198]),(0,[z2,z3,z4,z5,z199,z9,z6]),(0,[z2,z3,z4,z70,z58,z9,z6])],[(0,[z2,z3,z4,z5,z200,z9,z6]),(0,[z61,z2,z37,z3,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z201,z6]),(0,[z2,z14,z3,z4,z5,z9,z6]),(0,[z2,z3,z202,z4,z5,z9,z6]),(0,[z2,z3,z4,z203,z5,z9,z6]),(0,[z2,z204,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z205,z9,z6])],[(0,[z144,z2,z27,z3,z5,z9,z6]),(0,[z2,z3,z206,z4,z5,z9,z6]),(1,[z2,z3,z4,z31,z9,z6]),(0,[z15,z2,z3,z41,z4,z5,z6]),(0,[z2,z3,z4,z5,z207,z9,z6]),(0,[z2,z103,z3,z4,z5,z9,z91]),(0,[z2,z3,z4,z208,z5,z9,z6])],[(0,[z2,z3,z4,z209,z5,z9,z6]),(0,[z2,z3,z210,z4,z5,z9,z6])],[(0,[z211,z2,z3,z4,z5,z9,z6]),(0,[z144,z2,z37,z3,z5,z9,z6]),(0,[z15,z2,z3,z4,z212,z5,z6]),(0,[z1,z2,z3,z4,z5,z91,z6]),(0,[z2,z3,z4,z5,z9,z213,z6]),(0,[z214,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z215,z5,z9,z6])],[(0,[z0,z2,z216,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z217]),(0,[z2,z3,z218,z4,z5,z9,z6]),(0,[z2,z4,z5,z39,z9,z158,z6]),(0,[z2,z3,z4,z219,z5,z6,z99]),(0,[z2,z3,z4,z220,z5,z9,z6])],[(1,[z2,z3,z4,z5,z221,z6]),(0,[z222,z15,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z16,z5,z6]),(0,[z2,z3,z4,z223,z5,z9,z6])]],
   [[(0,[z24,z2,z3,z4,z9,z224,z6]),(0,[z15,z15,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z225,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z177,z6]),(0,[z2,z3,z4,z5,z9,z6,z226]),(0,[z2,z227,z3,z4,z5,z9,z6]),(0,[z2,z3,z228,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z229,z9,z6]),(0,[z2,z47,z3,z5,z9,z164,z6])],[(0,[z2,z3,z4,z5,z9,z230,z6]),(0,[z146,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z9,z6,z231]),(0,[z2,z3,z216,z4,z5,z9,z232]),(0,[z2,z84,z103,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z233,z9,z6]),(0,[z2,z90,z3,z4,z5,z9,z6])],[(0,[z131,z2,z4,z5,z9,z77,z6]),(0,[z2,z3,z4,z5,z9,z234,z6]),(0,[z235,z15,z2,z3,z4,z5,z6]),(0,[z15,z2,z3,z4,z5,z230,z6]),(0,[z15,z2,z73,z3,z4,z5,z6]),(0,[z15,z2,z3,z4,z5,z101,z6]),(0,[z2,z33,z4,z19,z5,z9,z6]),(0,[z2,z38,z3,z4,z5,z9,z6]),(1,[z2,z38,z4,z5,z158,z6])],[(0,[z15,z2,z3,z4,z63,z5,z6]),(0,[z236,z15,z2,z3,z4,z5,z6]),(0,[z2,z237,z3,z4,z5,z9,z6]),(0,[z2,z3,z238,z4,z5,z9,z6]),(0,[z2,z3,z4,z239,z5,z34,z9]),(0,[z2,z73,z3,z4,z5,z112,z6]),(0,[z2,z3,z4,z5,z240,z9,z6])],[(0,[z2,z3,z4,z241,z5,z9,z6]),(0,[z2,z242,z3,z4,z5,z9,z6])],[(0,[z12,z61,z2,z3,z4,z9,z6]),(0,[z2,z3,z10,z4,z243,z9,z6]),(0,[z2,z244,z3,z4,z5,z9,z6]),(0,[z15,z2,z3,z4,z98,z5,z6]),(0,[z245,z2,z3,z4,z5,z9,z6])],[(0,[z0,z2,z50,z4,z5,z9,z6]),(0,[z1,z2,z3,z4,z5,z6,z99]),(0,[z2,z3,z4,z246,z5,z9,z6]),(0,[z2,z3,z4,z247,z5,z9,z6])],[(0,[z0,z2,z8,z4,z5,z9,z6]),(1,[z12,z24,z3,z4,z9,z6]),(0,[z12,z2,z3,z4,z9,z6,z138]),(0,[z2,z3,z4,z5,z9,z6,z156]),(0,[z2,z248,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z148,z9,z6]),(0,[z2,z3,z4,z5,z9,z249,z6]),(0,[z2,z3,z4,z5,z9,z250,z6]),(0,[z2,z3,z4,z70,z5,z9,z138]),(0,[z2,z3,z4,z98,z5,z6,z138])]],
   [[(0,[z12,z2,z3,z4,z9,z251,z6]),(0,[z15,z2,z3,z4,z5,z6,z156]),(0,[z2,z3,z252,z4,z5,z9,z6]),(0,[z2,z90,z3,z4,z5,z9,z132]),(0,[z2,z3,z4,z5,z9,z6,z253])],[(0,[z12,z40,z2,z3,z4,z9,z6]),(0,[z2,z3,z4,z63,z5,z6,z254]),(0,[z2,z3,z4,z5,z9,z255,z6]),(0,[z2,z3,z4,z113,z9,z6,z99]),(0,[z2,z3,z4,z219,z5,z97,z6])],[(0,[z24,z2,z3,z4,z9,z6,z132]),(0,[z2,z3,z4,z5,z60,z6,z17])],[(0,[z131,z2,z103,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z256]),(0,[z235,z24,z2,z3,z4,z9,z6]),(0,[z24,z2,z103,z3,z4,z9,z6]),(0,[z2,z3,z4,z5,z9,z9,z6]),(0,[z222,z2,z3,z4,z5,z9,z6]),(0,[z1,z2,z14,z3,z4,z5,z6]),(0,[z2,z73,z3,z85,z5,z9,z6]),(0,[z2,z3,z4,z5,z114,z9,z6])],[(0,[z257,z2,z3,z4,z5,z9,z6]),(1,[z12,z3,z4,z63,z9,z6]),(0,[z15,z2,z3,z4,z5,z9,z6]),(0,[z2,z258,z3,z4,z5,z9,z6]),(0,[z2,z259,z3,z4,z5,z9,z6]),(1,[z2,z3,z4,z260,z9,z6])],[(0,[z24,z2,z3,z4,z9,z261,z6]),(0,[z2,z3,z4,z192,z5,z9,z6]),(0,[z2,z262,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z263,z6]),(0,[z2,z3,z4,z5,z9,z6,z264])],[(0,[z12,z2,z55,z3,z4,z9,z6]),(0,[z1,z2,z27,z3,z4,z5,z6]),(1,[z2,z3,z265,z5,z9,z6])],[(1,[z2,z3,z4,z117,z5,z6]),(1,[z2,z3,z4,z266,z5,z6]),(0,[z2,z3,z4,z5,z9,z267,z6]),(0,[z2,z84,z3,z4,z5,z9,z132])]],
   [[(0,[z1,z2,z37,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z9,z6,z268]),(0,[z2,z3,z4,z269,z5,z9,z6]),(0,[z2,z270,z3,z4,z5,z9,z6])],[(0,[z2,z3,z4,z5,z9,z6,z271]),(0,[z191,z2,z3,z4,z5,z9,z6]),(0,[z1,z2,z3,z4,z5,z97,z6]),(0,[z2,z14,z4,z5,z34,z9,z6]),(0,[z2,z272,z3,z4,z5,z9,z6])],[(0,[z2,z121,z3,z4,z5,z9,z6]),(0,[z131,z2,z216,z4,z5,z9,z6])],[(0,[z273,z2,z3,z4,z5,z9,z6]),(0,[z24,z3,z4,z5,z184,z9,z6]),(0,[z12,z2,z3,z36,z4,z9,z6]),(0,[z2,z3,z4,z32,z5,z9,z6]),(0,[z2,z84,z3,z4,z89,z5,z9]),(0,[z2,z3,z274,z4,z5,z9,z6]),(0,[z2,z275,z3,z4,z5,z9,z6]),(0,[z2,z3,z276,z4,z5,z9,z6]),(1,[z2,z3,z4,z89,z114,z9])],[(0,[z61,z2,z3,z41,z5,z9,z6]),(0,[z2,z103,z3,z4,z5,z9,z149])],[(0,[z2,z3,z4,z5,z9,z277,z6]),(0,[z2,z3,z216,z4,z5,z9,z278]),(0,[z2,z3,z4,z219,z119,z9,z6]),(0,[z2,z3,z4,z5,z279,z9,z6])],[(0,[z2,z3,z4,z5,z280,z9,z6]),(0,[z281,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z212,z5,z9,z6]),(0,[z2,z3,z4,z5,z282,z9,z6])],[(0,[z23,z2,z3,z4,z5,z9,z6]),(0,[z12,z131,z2,z3,z4,z9,z6]),(0,[z24,z2,z73,z3,z4,z9,z6]),(0,[z2,z3,z4,z283,z5,z9,z6]),(0,[z2,z3,z4,z284,z5,z9,z6])]],
   [[(0,[z2,z3,z162,z4,z5,z9,z6]),(0,[z24,z2,z3,z4,z63,z9,z6]),(0,[z159,z12,z2,z3,z4,z9,z6]),(0,[z40,z2,z90,z3,z4,z5,z9]),(0,[z2,z3,z4,z5,z39,z6,z138])],[(0,[z144,z15,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z285,z5,z184,z6])],[(0,[z0,z2,z3,z286,z5,z9,z6]),(0,[z131,z2,z50,z4,z5,z9,z6]),(0,[z24,z2,z3,z10,z4,z9,z6]),(0,[z24,z2,z3,z4,z287,z9,z6]),(0,[z24,z2,z3,z4,z98,z9,z6]),(0,[z12,z2,z3,z4,z9,z91,z6]),(0,[z15,z2,z55,z3,z4,z5,z6]),(0,[z2,z3,z288,z4,z5,z9,z6]),(0,[z2,z3,z4,z289,z5,z9,z6])],[(0,[z2,z3,z290,z4,z5,z9,z6]),(0,[z1,z2,z3,z4,z5,z6,z149]),(1,[z2,z3,z4,z180,z9,z6]),(0,[z2,z84,z3,z4,z5,z9,z149]),(0,[z2,z3,z41,z4,z5,z9,z6])],[(0,[z46,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z291])],[(0,[z2,z3,z4,z5,z9,z292,z6]),(0,[z2,z3,z4,z5,z9,z6,z293]),(0,[z2,z3,z294,z4,z5,z9,z6])],[(0,[z182,z12,z2,z3,z4,z9,z6]),(1,[z15,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z9,z6,z295])],[(1,[z2,z128,z3,z4,z5,z6]),(0,[z2,z3,z296,z5,z9,z6,z156]),(0,[z2,z297,z3,z4,z5,z9,z6]),(0,[z298,z2,z3,z4,z5,z9,z6])]],
   [[(0,[z299,z15,z2,z3,z4,z5,z6]),(0,[z300,z2,z3,z4,z5,z9,z6]),(0,[z2,z301,z3,z4,z5,z9,z6])],[(0,[z2,z302,z3,z4,z5,z9,z6]),(0,[z144,z2,z3,z10,z5,z9,z6]),(0,[z303,z2,z3,z4,z5,z9,z6]),(0,[z12,z2,z3,z4,z34,z9,z6]),(1,[z2,z3,z4,z5,z64,z6]),(0,[z304,z2,z3,z4,z5,z9,z6]),(0,[z2,z47,z3,z4,z5,z75,z6]),(0,[z2,z3,z41,z5,z9,z6,z132]),(0,[z2,z3,z4,z5,z305,z9,z6])],[(0,[z144,z24,z2,z3,z4,z9,z6]),(0,[z2,z3,z41,z4,z5,z9,z132]),(1,[z2,z306,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z307,z9,z6])],[(0,[z308,z2,z3,z4,z5,z9,z6]),(0,[z15,z131,z2,z3,z4,z5,z6]),(0,[z2,z3,z290,z4,z11,z9,z6]),(0,[z12,z2,z3,z4,z9,z6,z99]),(0,[z2,z3,z4,z5,z9,z309,z6]),(1,[z2,z3,z41,z5,z9,z132]),(0,[z2,z3,z4,z5,z9,z6,z20]),(1,[z2,z3,z4,z70,z98,z5])],[(0,[z2,z310,z3,z8,z4,z5,z9]),(0,[z15,z2,z3,z4,z5,z6,z20]),(0,[z2,z3,z4,z5,z155,z9,z6]),(1,[z2,z55,z4,z5,z39,z6]),(1,[z2,z3,z4,z5,z311,z6])],[(0,[z2,z3,z4,z5,z9,z312,z6]),(0,[z313,z24,z2,z3,z4,z9,z6]),(0,[z12,z2,z3,z4,z74,z9,z6]),(0,[z12,z2,z3,z4,z97,z9,z6]),(0,[z1,z2,z103,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z9,z6,z314])],[(0,[z2,z315,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z316,z9,z6]),(0,[z24,z61,z2,z3,z4,z9,z6])],[(1,[z2,z3,z4,z5,z317,z6]),(0,[z2,z3,z4,z318,z5,z9,z6]),(0,[z2,z3,z4,z65,z9,z6,z99])]],
   [[(0,[z24,z2,z3,z4,z9,z6,z319]),(0,[z24,z2,z3,z4,z9,z6,z138]),(0,[z106,z2,z3,z4,z5,z9,z6]),(0,[z12,z2,z3,z4,z184,z9,z6]),(0,[z2,z3,z320,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z260,z9,z6])],[(0,[z2,z3,z10,z16,z5,z9,z6]),(0,[z15,z2,z3,z4,z219,z5,z6]),(0,[z2,z3,z4,z219,z19,z9,z6]),(0,[z2,z3,z4,z321,z5,z9,z6]),(0,[z2,z3,z4,z5,z322,z9,z6])],[(1,[z2,z3,z4,z5,z9,z6]),(0,[z50,z3,z8,z4,z5,z9,z6]),(0,[z2,z3,z4,z323,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z324,z6]),(0,[z325,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z326,z6]),(0,[z2,z327,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z328,z5,z9,z6])],[(0,[z329,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z330,z9,z6]),(0,[z2,z3,z4,z266,z5,z60,z6]),(0,[z2,z3,z4,z5,z331,z9,z6])],[(0,[z2,z332,z3,z4,z5,z9,z6]),(0,[z333,z2,z3,z4,z5,z9,z6]),(0,[z61,z2,z3,z11,z5,z9,z6]),(0,[z2,z3,z4,z334,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z335])],[(0,[z2,z336,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z311,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z337])],[(0,[z2,z3,z36,z5,z75,z9,z6]),(0,[z2,z3,z4,z98,z5,z97,z6])],[(0,[z338,z2,z3,z4,z5,z9,z6]),(0,[z144,z2,z3,z11,z5,z9,z6]),(0,[z24,z2,z55,z3,z4,z9,z6]),(0,[z1,z15,z2,z3,z4,z5,z6]),(0,[z2,z103,z3,z4,z70,z5,z9]),(0,[z2,z3,z306,z4,z5,z9,z6])]],
   [[(0,[z2,z3,z4,z5,z9,z6,z339]),(0,[z2,z340,z4,z11,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z341])],[(0,[z342,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z343,z6]),(1,[z2,z344,z4,z5,z9,z6]),(0,[z2,z344,z4,z11,z5,z9,z6]),(0,[z108,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z345,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z254]),(0,[z15,z2,z3,z4,z74,z5,z6]),(0,[z1,z2,z73,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z101,z6]),(0,[z2,z3,z4,z5,z9,z6,z346]),(0,[z2,z47,z3,z4,z166,z9,z6])],[(0,[z347,z2,z3,z4,z5,z9,z6]),(0,[z12,z2,z3,z41,z4,z9,z6]),(0,[z1,z2,z3,z4,z63,z5,z6]),(0,[z2,z3,z4,z5,z348,z9,z6]),(0,[z2,z349,z3,z4,z5,z9,z6])],[(0,[z350,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z351,z5,z9,z6])],[(1,[z2,z3,z4,z5,z352,z6]),(0,[z1,z2,z3,z10,z4,z5,z6]),(0,[z1,z15,z3,z4,z5,z9,z6]),(0,[z1,z2,z3,z4,z98,z5,z6]),(0,[z2,z37,z3,z16,z5,z9,z6]),(0,[z2,z3,z4,z5,z39,z6,z99])],[(1,[z2,z3,z4,z285,z5,z6]),(0,[z2,z353,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z354,z5,z9,z6])],[(0,[z2,z355,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z356,z5,z9,z6]),(0,[z15,z2,z3,z4,z5,z13,z6]),(0,[z303,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z357,z4,z5,z9,z6])],[(0,[z235,z12,z2,z3,z4,z9,z6]),(0,[z2,z3,z4,z5,z64,z9,z6]),(0,[z1,z2,z358,z3,z4,z5,z6]),(1,[z2,z3,z4,z9,z6,z268]),(0,[z2,z3,z4,z265,z5,z9,z6])]],
   [[(0,[z2,z3,z4,z5,z9,z359,z6]),(0,[z24,z131,z2,z3,z4,z9,z6]),(0,[z1,z24,z2,z3,z4,z9,z6]),(0,[z12,z2,z3,z4,z9,z6,z149]),(0,[z308,z1,z2,z3,z4,z5,z6]),(0,[z360,z2,z3,z4,z5,z9,z6])],[(0,[z2,z3,z4,z5,z361,z9,z6]),(0,[z1,z2,z3,z4,z362,z5,z6]),(0,[z2,z363,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z70,z5,z39,z6]),(0,[z2,z3,z364,z4,z5,z9,z6]),(0,[z2,z3,z85,z4,z119,z9,z6]),(0,[z2,z3,z4,z365,z5,z9,z6]),(0,[z2,z3,z4,z366,z5,z9,z6])],[(0,[z15,z2,z3,z4,z113,z5,z6]),(0,[z15,z2,z3,z4,z5,z114,z6]),(0,[z2,z3,z4,z5,z367,z9,z6]),(0,[z2,z3,z4,z34,z9,z6,z99]),(0,[z2,z3,z4,z5,z368,z9,z6]),(0,[z2,z3,z369,z4,z5,z9,z6])],[(0,[z2,z3,z4,z5,z370,z9,z6]),(0,[z2,z371,z3,z8,z4,z9,z6]),(0,[z24,z2,z3,z4,z9,z91,z6]),(0,[z12,z2,z3,z216,z4,z9,z6]),(0,[z2,z372,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z219,z114,z9,z6]),(0,[z2,z3,z4,z113,z89,z9,z6]),(0,[z2,z3,z4,z89,z5,z6,z25])],[(0,[z2,z3,z4,z5,z9,z6,z373]),(1,[z15,z24,z2,z3,z4,z6]),(0,[z12,z2,z3,z4,z39,z9,z6]),(0,[z1,z2,z3,z4,z5,z87,z6]),(0,[z2,z3,z4,z5,z374,z9,z6]),(0,[z2,z3,z4,z5,z375,z9,z6]),(0,[z2,z33,z3,z4,z19,z9,z6])],[(0,[z2,z121,z3,z8,z4,z5,z6]),(1,[z144,z3,z11,z5,z9,z6]),(0,[z24,z2,z376,z3,z4,z9,z6]),(0,[z12,z2,z3,z377,z4,z9,z6]),(0,[z12,z2,z3,z4,z9,z77,z6]),(0,[z59,z2,z103,z3,z4,z5,z9]),(0,[z2,z3,z4,z9,z60,z6,z268])],[(0,[z2,z3,z344,z4,z5,z9,z6]),(1,[z2,z3,z4,z243,z9,z6]),(0,[z12,z2,z2,z3,z4,z9,z6]),(0,[z15,z2,z90,z3,z4,z5,z6]),(0,[z2,z14,z3,z4,z5,z378,z6]),(0,[z2,z3,z4,z379,z5,z9,z6]),(0,[z2,z3,z4,z380,z5,z9,z6]),(0,[z2,z90,z3,z4,z5,z9,z91])],[(0,[z2,z381,z3,z4,z5,z9,z6]),(0,[z281,z12,z2,z3,z4,z9,z6]),(1,[z1,z2,z3,z4,z5,z6]),(0,[z2,z37,z3,z4,z5,z9,z6])]],
   [[(1,[z2,z3,z290,z4,z9,z6]),(0,[z1,z61,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z19,z9,z6,z99]),(0,[z2,z3,z382,z4,z5,z9,z6]),(0,[z383,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z13,z9,z6])],[(0,[z2,z3,z4,z5,z352,z9,z6]),(1,[z2,z384,z3,z4,z5,z6]),(0,[z385,z2,z3,z4,z5,z9,z6]),(0,[z2,z386,z3,z4,z5,z9,z6]),(0,[z2,z387,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z388,z9,z6]),(1,[z2,z3,z4,z58,z9,z6])],[(0,[z24,z2,z3,z4,z34,z9,z6]),(0,[z2,z3,z4,z5,z86,z9,z6]),(0,[z2,z389,z3,z4,z5,z9,z6]),(0,[z2,z3,z390,z4,z5,z9,z6])],[(0,[z2,z3,z4,z49,z5,z9,z6]),(0,[z12,z59,z2,z3,z4,z9,z6]),(0,[z2,z3,z4,z391,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z392]),(0,[z2,z3,z4,z5,z9,z393,z6])],[(0,[z24,z2,z3,z4,z9,z6,z99]),(0,[z1,z40,z2,z3,z4,z5,z6]),(0,[z2,z27,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z232,z6]),(0,[z2,z103,z3,z4,z203,z9,z6]),(0,[z2,z3,z4,z394,z5,z9,z6]),(0,[z2,z3,z4,z395,z5,z9,z6])],[(0,[z2,z3,z396,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z397]),(0,[z2,z84,z3,z4,z5,z9,z91])],[(1,[z2,z310,z3,z4,z5,z9]),(0,[z2,z3,z4,z5,z5,z9,z6]),(0,[z24,z2,z3,z4,z74,z9,z6]),(0,[z24,z2,z3,z4,z97,z9,z6]),(0,[z398,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z399,z9,z6]),(0,[z2,z3,z36,z4,z5,z164,z6]),(0,[z2,z3,z4,z400,z5,z9,z6]),(0,[z2,z3,z4,z113,z219,z9,z6])],[(0,[z15,z2,z3,z216,z4,z5,z6]),(0,[z59,z2,z3,z4,z5,z9,z60]),(0,[z2,z3,z4,z266,z5,z9,z6]),(0,[z2,z3,z4,z89,z19,z9,z6]),(0,[z2,z73,z3,z4,z5,z317,z6]),(1,[z2,z3,z4,z219,z97,z6]),(0,[z2,z3,z4,z5,z401,z9,z6])]],
   [[(0,[z0,z3,z8,z4,z5,z9,z6]),(0,[z12,z2,z402,z3,z4,z9,z6]),(0,[z403,z2,z3,z4,z5,z9,z6]),(1,[z2,z3,z36,z5,z75,z6])],[(0,[z144,z3,z4,z11,z5,z9,z6]),(0,[z24,z2,z3,z4,z184,z9,z6]),(0,[z1,z2,z55,z3,z4,z5,z6]),(0,[z2,z3,z4,z404,z5,z9,z6]),(0,[z405,z2,z3,z4,z5,z9,z6])],[(0,[z2,z50,z3,z4,z406,z9,z6]),(0,[z407,z2,z3,z4,z5,z9,z6]),(0,[z303,z12,z2,z3,z4,z9,z6]),(0,[z15,z2,z2,z3,z4,z5,z6]),(0,[z3,z4,z5,z101,z9,z87,z6]),(1,[z2,z33,z4,z19,z9,z6]),(0,[z2,z3,z4,z408,z5,z9,z6]),(0,[z2,z73,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z409,z6]),(0,[z2,z3,z4,z410,z5,z9,z6]),(0,[z2,z3,z4,z5,z97,z164,z6]),(0,[z2,z3,z4,z5,z9,z6,z411]),(0,[z2,z412,z3,z4,z5,z9,z6])],[(0,[z2,z384,z3,z4,z11,z5,z6]),(0,[z2,z3,z4,z243,z5,z9,z6]),(0,[z413,z15,z2,z3,z4,z5,z6]),(1,[z2,z3,z4,z155,z9,z6])],[(0,[z2,z3,z414,z4,z5,z9,z6]),(0,[z24,z2,z3,z92,z4,z9,z6]),(0,[z2,z3,z4,z415,z5,z9,z6]),(0,[z2,z3,z4,z416,z5,z9,z6]),(0,[z2,z3,z4,z417,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z418,z6]),(0,[z2,z47,z3,z4,z419,z9,z6])],[(0,[z2,z340,z3,z4,z5,z9,z6]),(0,[z15,z2,z3,z4,z5,z119,z6]),(0,[z1,z2,z3,z320,z4,z5,z6]),(0,[z2,z3,z4,z5,z148,z9,z158]),(0,[z2,z3,z4,z5,z9,z420,z6])],[(1,[z131,z50,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z421]),(0,[z59,z15,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z36,z4,z5,z6])],[(0,[z2,z3,z4,z5,z9,z224,z6]),(0,[z2,z3,z4,z5,z9,z6,z422]),(0,[z2,z3,z4,z5,z9,z423,z6])]],
   [[(0,[z12,z2,z3,z4,z9,z164,z6]),(1,[z2,z3,z4,z5,z6,z254]),(0,[z2,z3,z424,z4,z5,z9,z6]),(1,[z2,z3,z4,z5,z425,z6]),(1,[z2,z3,z4,z426,z5,z9])],[(0,[z235,z2,z3,z4,z5,z9,z6]),(0,[z2,z427,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z428,z5,z9,z6]),(0,[z2,z3,z4,z429,z5,z9,z6])],[(0,[z1,z131,z2,z3,z4,z5,z6]),(0,[z15,z2,z3,z4,z19,z5,z6]),(0,[z236,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z6]),(0,[z59,z2,z3,z4,z5,z9,z156]),(1,[z2,z3,z22,z5,z9,z6])],[(0,[z2,z50,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z430,z9,z6]),(1,[z12,z2,z3,z4,z9,z6]),(0,[z24,z2,z3,z41,z4,z9,z6]),(0,[z59,z3,z4,z5,z9,z60,z6]),(0,[z2,z3,z41,z16,z5,z9,z6]),(0,[z2,z3,z431,z4,z5,z9,z6])],[(0,[z2,z3,z432,z4,z5,z9,z6]),(0,[z413,z24,z2,z3,z4,z9,z6]),(0,[z12,z2,z3,z4,z101,z9,z6]),(0,[z433,z15,z2,z3,z4,z5,z6]),(0,[z15,z2,z3,z424,z4,z5,z6]),(0,[z59,z2,z84,z3,z4,z5,z9]),(0,[z2,z3,z4,z74,z9,z6,z99]),(0,[z2,z3,z4,z97,z9,z6,z99])],[(1,[z2,z332,z3,z4,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z434]),(0,[z12,z2,z3,z4,z89,z9,z6]),(0,[z435,z2,z3,z4,z5,z9,z6]),(1,[z2,z3,z4,z137,z9,z6]),(0,[z2,z3,z4,z5,z9,z436,z6]),(0,[z2,z3,z4,z437,z5,z9,z6])],[(0,[z1,z2,z33,z3,z4,z5,z6]),(1,[z2,z3,z4,z100,z9,z6]),(0,[z2,z438,z3,z4,z5,z9,z6])],[(0,[z2,z3,z4,z5,z439,z9,z6]),(0,[z440,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z441,z6]),(0,[z59,z24,z2,z3,z4,z9,z6]),(0,[z15,z2,z3,z4,z5,z75,z6]),(0,[z442,z2,z3,z4,z5,z9,z6])]],
   [[(0,[z12,z1,z2,z3,z4,z9,z6]),(0,[z2,z3,z4,z5,z9,z443,z6]),(0,[z2,z3,z4,z5,z9,z6,z444]),(0,[z2,z3,z41,z4,z5,z9,z91]),(0,[z445,z2,z3,z4,z5,z9,z6])],[(0,[z61,z2,z3,z5,z9,z91,z6]),(0,[z24,z2,z3,z4,z9,z6,z149]),(0,[z15,z24,z2,z3,z4,z5,z6]),(0,[z3,z4,z63,z5,z184,z9,z6]),(0,[z12,z2,z3,z4,z9,z87,z6]),(0,[z2,z3,z4,z5,z425,z6,z156]),(0,[z2,z3,z41,z216,z5,z9,z6]),(0,[z2,z3,z446,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z447,z6]),(0,[z2,z3,z4,z5,z9,z6,z132]),(0,[z2,z3,z4,z448,z5,z9,z6]),(0,[z2,z3,z4,z89,z114,z9,z6])],[(0,[z144,z2,z3,z41,z5,z9,z6]),(0,[z15,z2,z3,z4,z5,z6,z132])],[(0,[z2,z336,z3,z8,z5,z9,z6]),(0,[z2,z3,z4,z449,z5,z9,z6]),(0,[z2,z3,z4,z246,z5,z34,z9]),(1,[z2,z47,z3,z5,z164,z6]),(0,[z2,z3,z4,z5,z450,z9,z6])],[(0,[z2,z451,z3,z4,z5,z9,z6]),(0,[z144,z2,z3,z5,z9,z91,z6]),(0,[z24,z2,z3,z216,z4,z9,z6]),(0,[z2,z3,z4,z5,z9,z261,z6])],[(0,[z2,z50,z3,z4,z5,z352,z6]),(0,[z2,z3,z4,z11,z5,z9,z6]),(0,[z2,z452,z3,z4,z5,z9,z6]),(1,[z1,z24,z2,z3,z4,z6]),(0,[z24,z2,z3,z4,z39,z9,z6]),(0,[z2,z3,z4,z453,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z454,z6]),(0,[z2,z3,z4,z5,z9,z170,z6]),(0,[z2,z3,z4,z5,z455,z9,z6]),(0,[z2,z103,z3,z4,z5,z456,z6])],[(0,[z131,z2,z8,z4,z5,z9,z6]),(0,[z24,z2,z3,z4,z9,z77,z6]),(0,[z2,z376,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z457]),(0,[z458,z2,z3,z4,z5,z9,z6])],[(0,[z24,z2,z2,z3,z4,z9,z6]),(0,[z407,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z459,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z460])]],
   [[(0,[z2,z3,z4,z461,z5,z9,z6]),(0,[z2,z371,z3,z4,z5,z9,z6]),(0,[z2,z3,z169,z4,z5,z9,z6]),(0,[z12,z2,z3,z4,z219,z9,z6]),(0,[z1,z2,z3,z4,z74,z5,z6]),(1,[z2,z3,z4,z5,z307,z6])],[(0,[z15,z2,z3,z4,z89,z5,z6]),(0,[z2,z3,z4,z5,z462,z9,z6])],[(0,[z2,z463,z3,z4,z5,z9,z6]),(0,[z1,z2,z3,z4,z5,z60,z6]),(0,[z2,z3,z4,z5,z464,z9,z6]),(0,[z2,z3,z4,z5,z465,z9,z6]),(0,[z2,z3,z4,z466,z5,z9,z6]),(0,[z2,z3,z4,z65,z5,z6,z99]),(0,[z467,z2,z3,z4,z5,z9,z6])],[(0,[z15,z2,z38,z3,z4,z5,z6]),(0,[z2,z3,z4,z100,z5,z9,z6]),(0,[z2,z3,z5,z9,z170,z6,z156]),(0,[z2,z468,z3,z4,z5,z9,z6])],[(1,[z2,z3,z4,z406,z9,z6]),(0,[z2,z3,z4,z65,z219,z9,z6])],[(0,[z61,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z469,z6]),(0,[z2,z3,z4,z5,z9,z470,z6]),(0,[z2,z3,z16,z5,z9,z91,z6]),(0,[z2,z3,z4,z5,z9,z6,z471]),(0,[z2,z3,z4,z472,z5,z9,z6]),(0,[z2,z3,z4,z473,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z474]),(0,[z2,z3,z4,z89,z5,z9,z20]),(0,[z2,z3,z4,z5,z475,z9,z6])],[(0,[z2,z3,z4,z5,z187,z9,z6]),(0,[z12,z2,z3,z4,z65,z9,z6]),(0,[z235,z1,z2,z3,z4,z5,z6]),(0,[z2,z4,z16,z5,z9,z77,z6]),(0,[z2,z3,z4,z5,z476,z9,z6]),(1,[z2,z84,z4,z5,z9,z77]),(0,[z2,z3,z4,z5,z317,z9,z6]),(0,[z2,z3,z4,z477,z5,z9,z6]),(0,[z2,z3,z4,z478,z5,z9,z6])],[(0,[z1,z2,z3,z4,z5,z184,z6]),(0,[z2,z3,z4,z133,z5,z9,z6]),(1,[z2,z135,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z479,z6]),(0,[z2,z14,z33,z4,z5,z9,z6]),(0,[z480,z2,z3,z4,z5,z9,z6])]],
   [[(0,[z0,z2,z3,z49,z5,z9,z6]),(0,[z144,z2,z3,z4,z5,z9,z6]),(0,[z15,z2,z3,z4,z5,z34,z6])],[(0,[z481,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z287,z9,z6]),(1,[z2,z3,z4,z86,z9,z6]),(0,[z2,z482,z3,z4,z5,z9,z6]),(0,[z483,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z484,z5,z9,z6])],[(0,[z2,z3,z4,z485,z5,z9,z6]),(0,[z1,z2,z3,z4,z5,z158,z6]),(0,[z2,z3,z486,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z77,z6]),(0,[z2,z3,z4,z487,z5,z9,z6])],[(0,[z313,z2,z3,z4,z5,z9,z6]),(0,[z2,z27,z37,z4,z5,z9,z6]),(0,[z2,z3,z4,z488,z5,z9,z6]),(0,[z2,z3,z4,z489,z5,z9,z6])],[(0,[z0,z15,z2,z3,z4,z5,z6]),(1,[z12,z1,z2,z3,z4,z6]),(0,[z2,z3,z4,z5,z9,z6,z88]),(0,[z2,z3,z4,z5,z9,z6,z490])],[(1,[z0,z8,z4,z5,z9,z6]),(0,[z2,z3,z11,z16,z5,z9,z6]),(0,[z1,z2,z3,z41,z4,z5,z6]),(0,[z2,z55,z3,z4,z5,z158,z6]),(0,[z2,z3,z4,z65,z5,z97,z6])],[(0,[z12,z2,z3,z8,z4,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z491]),(1,[z2,z3,z4,z5,z378,z6]),(0,[z2,z3,z4,z114,z9,z6,z99])],[(0,[z299,z2,z3,z4,z5,z9,z6]),(0,[z2,z402,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z492,z9,z6]),(0,[z2,z3,z4,z5,z493,z9,z6]),(0,[z2,z3,z4,z5,z494,z9,z6])]],
   [[(0,[z2,z3,z162,z4,z11,z5,z6]),(0,[z2,z3,z4,z5,z495,z9,z6]),(0,[z2,z496,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z497,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z498,z6]),(0,[z2,z3,z4,z5,z499,z9,z6]),(0,[z2,z3,z4,z500,z5,z9,z6])],[(0,[z2,z501,z3,z4,z5,z9,z6]),(0,[z24,z2,z3,z4,z9,z164,z6]),(0,[z2,z3,z4,z178,z5,z184,z6]),(0,[z12,z2,z3,z4,z113,z9,z6]),(0,[z2,z216,z4,z16,z5,z9,z6]),(0,[z2,z3,z4,z5,z137,z9,z6])],[(0,[z2,z3,z4,z502,z5,z9,z6]),(0,[z12,z2,z3,z4,z9,z6,z107]),(0,[z15,z2,z3,z4,z65,z5,z6]),(0,[z2,z37,z4,z5,z9,z77,z6]),(0,[z2,z3,z503,z4,z5,z9,z6])],[(0,[z2,z3,z4,z285,z5,z9,z6]),(0,[z2,z504,z3,z4,z5,z9,z6])],[(0,[z15,z2,z258,z3,z4,z5,z6]),(0,[z145,z15,z2,z3,z4,z5,z6])],[(0,[z0,z24,z2,z3,z4,z9,z6]),(0,[z2,z3,z505,z4,z5,z9,z6]),(0,[z24,z2,z3,z4,z101,z9,z6]),(0,[z12,z2,z90,z3,z4,z9,z6]),(0,[z12,z2,z3,z4,z119,z9,z6]),(0,[z2,z3,z4,z506,z5,z9,z6]),(0,[z2,z3,z4,z5,z507,z9,z6]),(0,[z2,z3,z4,z508,z5,z9,z6]),(0,[z2,z103,z3,z4,z5,z311,z6])],[(0,[z2,z3,z4,z509,z5,z9,z6]),(0,[z2,z3,z216,z10,z5,z9,z6]),(0,[z24,z2,z3,z4,z89,z9,z6]),(0,[z1,z2,z3,z216,z4,z5,z6]),(0,[z2,z135,z4,z5,z9,z6,z156]),(0,[z2,z510,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z219,z5,z9,z6])],[(0,[z2,z3,z4,z5,z9,z511,z6]),(0,[z2,z3,z4,z5,z9,z512,z6]),(0,[z2,z45,z3,z4,z11,z5,z9]),(0,[z2,z3,z4,z5,z9,z6,z319]),(0,[z513,z2,z3,z4,z5,z9,z6]),(0,[z2,z514,z3,z4,z5,z9,z6]),(0,[z2,z3,z5,z9,z91,z6,z132]),(0,[z2,z3,z4,z5,z9,z6,z138])]],
   [[(0,[z2,z3,z4,z5,z9,z251,z6]),(0,[z2,z3,z4,z515,z5,z9,z6]),(0,[z15,z2,z3,z4,z5,z6,z138]),(0,[z2,z3,z4,z5,z75,z6,z99]),(0,[z2,z3,z4,z5,z516,z9,z6])],[(0,[z1,z2,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z101,z9,z6,z491]),(0,[z2,z3,z4,z517,z5,z9,z6]),(0,[z2,z84,z3,z4,z70,z5,z9]),(0,[z2,z3,z4,z5,z419,z9,z6]),(1,[z2,z3,z4,z5,z13,z138])],[(0,[z2,z3,z3,z4,z5,z9,z6]),(0,[z15,z2,z3,z8,z4,z5,z6]),(0,[z24,z2,z3,z4,z9,z87,z6]),(0,[z1,z2,z3,z4,z5,z6,z156]),(0,[z2,z3,z134,z4,z5,z9,z6]),(0,[z2,z4,z5,z9,z77,z6,z149])],[(0,[z24,z2,z3,z4,z502,z9,z6]),(0,[z2,z3,z4,z98,z5,z13,z9])],[(0,[z2,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z44,z4,z5,z9,z6]),(0,[z1,z2,z3,z4,z5,z119,z6]),(0,[z2,z27,z3,z16,z5,z9,z6]),(1,[z2,z3,z4,z239,z5,z9]),(0,[z2,z3,z518,z4,z5,z9,z6])],[(0,[z144,z1,z2,z3,z4,z5,z6]),(0,[z2,z37,z3,z216,z5,z9,z6]),(1,[z2,z3,z85,z74,z9,z6]),(0,[z2,z519,z3,z4,z5,z9,z6])],[(0,[z2,z520,z3,z4,z5,z9,z6]),(0,[z1,z2,z3,z4,z5,z9,z6]),(0,[z481,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z521,z6]),(0,[z1,z59,z2,z3,z4,z5,z6]),(0,[z2,z522,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z523,z5,z9,z6]),(0,[z2,z90,z389,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z524,z9,z6])],[(0,[z12,z2,z3,z4,z9,z60,z6]),(0,[z2,z38,z4,z5,z9,z158,z6]),(0,[z2,z3,z4,z5,z525,z9,z6]),(0,[z526,z2,z3,z4,z5,z9,z6])]],
   [[(0,[z2,z3,z10,z4,z5,z441,z6]),(0,[z440,z12,z2,z3,z4,z9,z6]),(0,[z12,z3,z4,z63,z5,z9,z6]),(0,[z313,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z527,z4,z5,z9,z6])],[(0,[z24,z2,z3,z4,z219,z9,z6]),(0,[z12,z2,z3,z4,z528,z9,z6]),(0,[z2,z3,z4,z528,z5,z9,z6]),(0,[z2,z55,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z97,z158,z6]),(0,[z2,z3,z4,z529,z5,z9,z6])],[(0,[z12,z2,z3,z4,z9,z175,z6]),(0,[z2,z27,z3,z216,z5,z9,z6]),(0,[z2,z37,z216,z4,z5,z9,z6]),(0,[z530,z2,z3,z4,z5,z9,z6])],[(1,[z2,z336,z3,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z531,z6]),(0,[z2,z532,z3,z4,z5,z9,z6]),(0,[z2,z533,z3,z4,z5,z9,z6])],[(0,[z2,z3,z216,z11,z5,z9,z6]),(0,[z2,z3,z534,z4,z5,z9,z6]),(1,[z2,z3,z296,z5,z9,z6]),(0,[z2,z3,z4,z535,z9,z60,z6]),(0,[z2,z3,z4,z536,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z537,z6]),(0,[z2,z3,z4,z538,z5,z9,z6])],[(0,[z539,z2,z3,z4,z5,z9,z6]),(0,[z540,z2,z3,z4,z5,z9,z6]),(0,[z59,z2,z3,z41,z4,z5,z9]),(0,[z2,z541,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z542,z9,z6]),(0,[z2,z3,z4,z426,z5,z9,z6]),(0,[z2,z543,z3,z4,z5,z9,z6]),(1,[z2,z3,z4,z166,z9,z6]),(1,[z2,z3,z4,z65,z6,z99])],[(0,[z1,z2,z3,z4,z5,z75,z6]),(0,[z2,z3,z4,z544,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z545])],[(0,[z546,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z547]),(0,[z2,z3,z4,z5,z548,z9,z6]),(0,[z24,z2,z3,z4,z65,z9,z6]),(0,[z12,z2,z3,z4,z9,z158,z6]),(0,[z12,z15,z2,z3,z4,z5,z6]),(1,[z2,z27,z16,z5,z9,z6])]],
   [[(0,[z2,z3,z4,z5,z9,z549,z6]),(0,[z2,z3,z4,z5,z9,z550,z6]),(0,[z2,z3,z4,z5,z551,z9,z6]),(0,[z15,z2,z3,z4,z5,z143,z6]),(0,[z2,z14,z3,z4,z34,z9,z6]),(0,[z2,z3,z4,z5,z9,z552,z6])],[(1,[z2,z3,z286,z5,z9,z6]),(0,[z12,z2,z3,z4,z19,z9,z6]),(0,[z2,z553,z3,z4,z5,z9,z6]),(0,[z2,z33,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z554,z5,z9,z6])],[(1,[z2,z371,z3,z4,z9,z6]),(0,[z555,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z556,z9,z6]),(0,[z2,z3,z4,z5,z9,z91,z6])],[(0,[z15,z2,z3,z4,z5,z91,z6]),(0,[z2,z3,z4,z16,z5,z9,z6]),(0,[z2,z557,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z558,z5,z9,z6]),(0,[z2,z3,z4,z5,z559,z9,z6]),(0,[z2,z3,z4,z70,z5,z158,z6]),(0,[z2,z47,z3,z4,z5,z164,z6])],[(0,[z2,z3,z4,z362,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z560])],[(0,[z561,z2,z3,z4,z5,z9,z6]),(0,[z40,z2,z103,z3,z4,z5,z9]),(0,[z2,z3,z562,z4,z5,z9,z6]),(0,[z2,z3,z4,z113,z5,z9,z20])],[(0,[z2,z3,z4,z5,z9,z6,z563]),(0,[z2,z564,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z565,z5,z9,z6])],[(0,[z24,z2,z3,z8,z4,z9,z6]),(0,[z2,z3,z4,z5,z9,z566,z6]),(1,[z2,z37,z216,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z567]),(0,[z2,z568,z3,z4,z5,z9,z6])]],
   [[(0,[z12,z24,z2,z3,z4,z9,z6]),(0,[z2,z3,z4,z192,z9,z87,z6]),(0,[z1,z2,z3,z4,z89,z5,z6]),(0,[z2,z3,z4,z5,z569,z9,z6]),(0,[z2,z3,z570,z4,z5,z9,z6])],[(0,[z144,z12,z2,z3,z4,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z571]),(0,[z2,z3,z4,z572,z5,z9,z6]),(0,[z2,z3,z573,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z34,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z574]),(0,[z2,z3,z4,z70,z98,z5,z9])],[(0,[z24,z2,z3,z4,z113,z9,z6]),(0,[z2,z3,z4,z575,z5,z9,z6])],[(0,[z1,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z9,z6,z99]),(0,[z2,z3,z4,z576,z5,z9,z6])],[(0,[z0,z131,z3,z4,z5,z9,z6]),(0,[z2,z577,z3,z4,z5,z9,z6]),(0,[z15,z2,z3,z4,z5,z6,z99]),(0,[z2,z38,z3,z4,z508,z9,z6]),(0,[z2,z3,z4,z89,z5,z9,z6])],[(1,[z2,z3,z4,z9,z6,z491]),(0,[z578,z2,z3,z4,z5,z9,z6]),(0,[z579,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z97,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z580])],[(0,[z2,z3,z4,z406,z5,z9,z6]),(0,[z2,z3,z4,z4,z5,z9,z6]),(0,[z24,z2,z90,z3,z4,z9,z6]),(0,[z24,z2,z3,z4,z119,z9,z6]),(0,[z1,z2,z3,z4,z5,z6,z20]),(0,[z581,z2,z3,z4,z5,z9,z6]),(1,[z2,z3,z4,z113,z9,z20])],[(0,[z76,z24,z2,z3,z4,z9,z6]),(0,[z12,z2,z3,z4,z9,z6,z156]),(0,[z40,z2,z3,z4,z5,z9,z60]),(0,[z2,z3,z4,z582,z5,z9,z6]),(1,[z2,z14,z4,z34,z9,z6])]],
   [[(0,[z2,z3,z4,z5,z184,z9,z6]),(1,[z2,z3,z4,z535,z9,z6]),(0,[z2,z3,z4,z535,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z583,z6]),(0,[z2,z27,z4,z16,z5,z9,z6]),(1,[z2,z3,z4,z246,z5,z9]),(0,[z2,z3,z4,z5,z584,z9,z6]),(0,[z2,z3,z4,z70,z98,z5,z6])],[(0,[z15,z2,z14,z3,z4,z5,z6]),(0,[z2,z3,z4,z52,z9,z6,z156]),(0,[z2,z3,z4,z585,z5,z9,z6]),(0,[z2,z3,z4,z586,z5,z9,z6]),(0,[z587,z2,z3,z4,z5,z9,z6]),(0,[z2,z73,z3,z5,z119,z9,z6]),(0,[z2,z3,z4,z113,z9,z6,z20])],[(0,[z2,z588,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z221,z9,z6]),(0,[z413,z2,z3,z4,z5,z9,z6]),(0,[z12,z2,z38,z3,z4,z9,z6]),(0,[z540,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z85,z4,z5,z9,z6])],[(0,[z12,z2,z3,z4,z11,z9,z6]),(0,[z12,z2,z3,z4,z114,z9,z6]),(0,[z1,z2,z3,z4,z219,z5,z6]),(0,[z589,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z98,z5,z9,z6])],[(0,[z2,z3,z4,z5,z590,z9,z6]),(0,[z15,z3,z4,z5,z9,z87,z6]),(0,[z591,z2,z3,z4,z5,z9,z6]),(0,[z2,z38,z3,z4,z5,z39,z6]),(0,[z592,z2,z3,z4,z5,z9,z6])],[(0,[z59,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z593,z9,z6]),(0,[z2,z3,z4,z5,z9,z594,z6]),(0,[z2,z3,z4,z5,z378,z9,z6]),(0,[z2,z3,z4,z119,z9,z6,z99])],[(1,[z15,z3,z4,z5,z87,z6]),(0,[z2,z3,z4,z117,z5,z6,z156]),(0,[z595,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z596,z5,z9,z6]),(0,[z2,z3,z597,z4,z5,z9,z6]),(0,[z598,z2,z3,z4,z5,z9,z6])],[(0,[z15,z2,z3,z4,z5,z97,z6]),(0,[z2,z3,z4,z5,z9,z599,z6]),(0,[z2,z3,z4,z600,z5,z9,z6]),(0,[z2,z3,z4,z601,z5,z9,z6]),(0,[z602,z2,z3,z4,z5,z9,z6])]],
   [[(0,[z2,z3,z4,z5,z9,z6,z603]),(0,[z24,z2,z3,z4,z9,z60,z6]),(0,[z2,z3,z4,z5,z425,z9,z6]),(1,[z2,z3,z4,z419,z9,z6])],[(0,[z1,z2,z3,z4,z65,z5,z6]),(0,[z604,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z605,z5,z9,z6])],[(0,[z2,z7,z3,z4,z5,z9,z6]),(0,[z40,z2,z3,z4,z5,z9,z156]),(0,[z606,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z607,z4,z5,z9,z6])],[(0,[z433,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z608,z9,z6]),(0,[z2,z3,z4,z5,z9,z609,z6]),(0,[z333,z24,z2,z3,z4,z9,z6])],[(0,[z2,z3,z4,z5,z610,z9,z6]),(0,[z40,z2,z84,z3,z4,z5,z9])],[(0,[z2,z611,z3,z4,z5,z9,z6]),(0,[z2,z38,z55,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z612,z6]),(0,[z2,z3,z4,z5,z613,z9,z6])],[(0,[z15,z2,z3,z4,z5,z39,z6]),(0,[z2,z4,z19,z5,z34,z9,z6]),(0,[z2,z3,z614,z4,z5,z9,z6])],[(0,[z15,z2,z3,z4,z11,z5,z6]),(0,[z40,z24,z2,z3,z4,z9,z6]),(0,[z2,z103,z3,z4,z5,z9,z77]),(1,[z2,z389,z4,z5,z9,z6]),(0,[z2,z615,z3,z4,z5,z9,z6])]],
   [[(0,[z342,z24,z2,z3,z4,z9,z6]),(0,[z24,z2,z3,z4,z9,z158,z6]),(0,[z12,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z13,z6]),(0,[z2,z616,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z149]),(0,[z2,z3,z4,z5,z13,z9,z138])],[(0,[z1,z2,z3,z8,z4,z5,z6]),(0,[z2,z50,z3,z4,z590,z9,z6]),(0,[z15,z2,z3,z4,z5,z6,z149]),(0,[z2,z617,z3,z4,z5,z9,z6]),(0,[z2,z84,z3,z265,z5,z9,z6]),(0,[z2,z47,z3,z36,z5,z9,z6])],[(1,[z61,z3,z10,z5,z9,z6]),(0,[z24,z2,z3,z4,z19,z9,z6]),(0,[z2,z3,z4,z618,z5,z9,z6]),(1,[z40,z3,z4,z5,z9,z156]),(0,[z3,z4,z5,z9,z60,z6,z156]),(0,[z619,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z278]),(0,[z2,z3,z4,z5,z9,z456,z6])],[(1,[z2,z620,z3,z4,z9,z6]),(0,[z2,z3,z5,z75,z9,z164,z6]),(0,[z2,z621,z3,z4,z5,z9,z6]),(0,[z2,z3,z622,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z623,z6]),(0,[z2,z3,z4,z624,z5,z9,z6])],[(0,[z1,z2,z3,z4,z113,z5,z6]),(0,[z1,z2,z3,z4,z5,z114,z6]),(0,[z2,z625,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z39,z9,z6]),(0,[z2,z3,z4,z626,z5,z9,z6]),(0,[z2,z3,z4,z5,z13,z6,z138])],[(0,[z627,z2,z3,z4,z5,z9,z6]),(1,[z12,z15,z2,z3,z4,z6]),(0,[z2,z14,z3,z4,z19,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z628]),(0,[z629,z2,z3,z4,z5,z9,z6])],[(0,[z2,z630,z3,z4,z5,z9,z6]),(0,[z211,z15,z2,z3,z4,z5,z6]),(0,[z15,z2,z3,z4,z5,z77,z6]),(0,[z2,z3,z4,z5,z631,z9,z6]),(0,[z2,z3,z296,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z632,z9,z6]),(0,[z2,z3,z4,z239,z5,z9,z6]),(0,[z2,z633,z3,z4,z5,z9,z6])],[(0,[z2,z3,z4,z5,z634,z9,z6]),(0,[z2,z3,z4,z635,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z636,z6])]],
   [[(0,[z2,z3,z4,z637,z5,z9,z6]),(1,[z2,z340,z4,z5,z9,z6]),(0,[z2,z384,z3,z4,z5,z9,z6]),(0,[z1,z2,z90,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z521,z9,z6]),(0,[z2,z38,z3,z4,z180,z9,z6]),(1,[z2,z3,z4,z203,z9,z6]),(0,[z2,z638,z3,z4,z5,z9,z6])],[(0,[z24,z24,z2,z3,z4,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z17]),(0,[z639,z2,z3,z4,z5,z9,z6]),(1,[z2,z3,z4,z5,z9,z232]),(0,[z2,z3,z216,z5,z9,z91,z6]),(0,[z2,z3,z4,z640,z5,z9,z6]),(0,[z641,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z642,z5,z9,z6])],[(0,[z2,z643,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z25]),(0,[z2,z3,z4,z5,z9,z644,z6]),(0,[z2,z3,z4,z5,z645,z9,z6])],[(0,[z2,z3,z4,z5,z9,z6,z646]),(0,[z12,z2,z3,z4,z9,z6,z20]),(0,[z15,z2,z103,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z531,z6]),(0,[z2,z3,z647,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z648,z6]),(0,[z2,z55,z4,z5,z39,z9,z6]),(0,[z2,z3,z74,z5,z119,z9,z6]),(0,[z2,z3,z4,z5,z649,z9,z6]),(0,[z2,z3,z4,z650,z5,z9,z6])],[(0,[z2,z4,z5,z9,z177,z6,z156]),(0,[z2,z3,z4,z5,z9,z6,z651]),(0,[z2,z3,z4,z5,z652,z9,z6])],[(0,[z110,z1,z2,z3,z4,z5,z6]),(1,[z2,z3,z4,z52,z9,z6]),(0,[z2,z3,z653,z4,z5,z9,z6])],[(0,[z12,z2,z50,z3,z4,z9,z6]),(0,[z561,z12,z2,z3,z4,z9,z6]),(0,[z654,z2,z3,z4,z5,z9,z6]),(0,[z2,z90,z306,z4,z5,z9,z6])],[(0,[z2,z3,z4,z5,z655,z9,z6]),(0,[z2,z3,z4,z656,z5,z9,z6]),(0,[z657,z2,z3,z4,z5,z9,z6])]],
   [[(0,[z24,z2,z3,z4,z9,z6,z156])],[(0,[z2,z3,z4,z5,z658,z9,z6]),(1,[z2,z3,z4,z5,z441,z6]),(0,[z2,z3,z4,z659,z5,z9,z6]),(0,[z2,z3,z660,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z661])],[],[(0,[z0,z2,z3,z4,z5,z9,z6]),(0,[z24,z2,z38,z3,z4,z9,z6]),(0,[z2,z662,z3,z4,z5,z9,z6]),(0,[z12,z2,z3,z4,z70,z9,z6]),(0,[z2,z663,z3,z4,z5,z9,z6]),(0,[z40,z3,z4,z5,z9,z6,z156]),(0,[z2,z664,z3,z4,z5,z9,z6]),(0,[z2,z665,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z666]),(0,[z2,z3,z4,z114,z9,z6,z20]),(0,[z2,z3,z4,z89,z5,z114,z9])],[(0,[z2,z3,z286,z4,z5,z9,z6]),(0,[z24,z2,z3,z4,z11,z9,z6]),(0,[z2,z3,z62,z4,z5,z9,z6]),(0,[z24,z2,z3,z4,z114,z9,z6]),(0,[z12,z12,z2,z3,z4,z9,z6]),(0,[z12,z2,z47,z3,z4,z9,z6]),(1,[z2,z3,z4,z508,z9,z6]),(0,[z2,z3,z4,z667,z5,z9,z6]),(1,[z2,z103,z4,z5,z9,z149]),(0,[z668,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z669]),(0,[z2,z3,z4,z113,z5,z9,z6]),(0,[z670,z2,z3,z4,z5,z9,z6])],[(0,[z2,z128,z3,z4,z5,z9,z6]),(0,[z2,z310,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z69,z6]),(0,[z2,z3,z216,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z671,z9,z6]),(0,[z2,z3,z4,z5,z9,z672,z6])],[(0,[z12,z2,z84,z3,z4,z9,z6]),(0,[z12,z2,z3,z85,z4,z9,z6]),(0,[z2,z103,z3,z4,z5,z9,z6])],[(0,[z2,z3,z4,z673,z5,z9,z6]),(0,[z2,z3,z4,z5,z97,z13,z6])]],
   [[(0,[z2,z3,z4,z5,z9,z164,z6]),(0,[z2,z3,z4,z5,z674,z9,z6])],[(0,[z2,z620,z3,z4,z5,z9,z6]),(0,[z15,z2,z3,z4,z5,z164,z6]),(0,[z2,z358,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z675,z5,z9,z6]),(0,[z2,z676,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z219,z34,z9,z6]),(0,[z2,z3,z4,z5,z677,z9,z6]),(0,[z2,z3,z4,z678,z5,z9,z6]),(0,[z679,z2,z3,z4,z5,z9,z6])],[(0,[z15,z2,z50,z3,z4,z5,z6]),(0,[z2,z50,z3,z4,z5,z69,z6]),(0,[z2,z680,z3,z4,z5,z9,z6]),(0,[z15,z2,z3,z10,z4,z5,z6]),(0,[z2,z3,z10,z4,z31,z9,z6]),(1,[z2,z73,z3,z119,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z681])],[(1,[z2,z3,z4,z590,z9,z6]),(0,[z12,z2,z3,z4,z75,z9,z6]),(0,[z145,z2,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z682,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z6,z683]),(0,[z2,z3,z4,z684,z5,z9,z6])],[(0,[z2,z332,z3,z8,z4,z9,z6]),(0,[z12,z2,z3,z4,z16,z9,z6]),(0,[z2,z3,z4,z5,z101,z9,z6]),(0,[z1,z2,z3,z4,z19,z5,z6]),(0,[z2,z3,z4,z5,z9,z6,z685]),(0,[z2,z3,z4,z74,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z112,z6]),(0,[z2,z3,z4,z70,z260,z9,z6])],[(1,[z2,z3,z4,z5,z9,z278]),(0,[z2,z84,z3,z4,z5,z9,z6]),(0,[z2,z103,z3,z4,z5,z9,z132]),(0,[z2,z3,z4,z219,z74,z9,z6]),(0,[z2,z3,z4,z219,z97,z9,z6])],[(0,[z2,z3,z8,z4,z5,z9,z6]),(0,[z2,z3,z10,z4,z5,z221,z6]),(0,[z15,z24,z2,z3,z4,z9,z6]),(0,[z1,z3,z4,z5,z101,z9,z6]),(0,[z2,z3,z4,z686,z5,z9,z6])],[(0,[z15,z2,z3,z4,z70,z5,z6]),(0,[z687,z2,z3,z4,z5,z9,z6]),(0,[z2,z14,z3,z4,z5,z54,z6]),(0,[z2,z3,z4,z688,z5,z9,z6]),(0,[z689,z2,z3,z4,z5,z9,z6])]],
   [[(0,[z2,z690,z3,z4,z5,z9,z6]),(0,[z15,z2,z47,z3,z4,z5,z6]),(0,[z59,z2,z90,z3,z4,z5,z9]),(0,[z2,z691,z3,z4,z5,z9,z6]),(0,[z2,z3,z85,z74,z5,z9,z6]),(0,[z2,z3,z4,z5,z164,z6,z99]),(0,[z2,z692,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z13,z6,z99])],[(0,[z2,z3,z4,z693,z5,z9,z6]),(0,[z2,z620,z3,z4,z11,z9,z6]),(0,[z2,z3,z4,z5,z9,z87,z6]),(0,[z2,z3,z4,z694,z5,z9,z6]),(1,[z2,z3,z4,z5,z456,z6]),(0,[z2,z103,z3,z4,z89,z5,z9]),(0,[z2,z3,z4,z70,z5,z13,z6])],[(0,[z2,z3,z4,z5,z9,z695,z6]),(0,[z2,z3,z4,z5,z9,z696,z6]),(0,[z2,z697,z3,z4,z5,z9,z6]),(0,[z15,z2,z84,z3,z4,z5,z6]),(0,[z15,z2,z3,z85,z4,z5,z6]),(0,[z15,z2,z3,z4,z5,z87,z6]),(0,[z2,z3,z4,z34,z9,z6,z20]),(0,[z2,z698,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z89,z5,z307,z6])],[(1,[z2,z7,z3,z5,z9,z6]),(0,[z2,z3,z699,z4,z5,z9,z6]),(0,[z1,z24,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z178,z5,z9,z6]),(0,[z2,z3,z377,z4,z5,z9,z6]),(0,[z2,z3,z4,z426,z5,z9,z158]),(0,[z2,z3,z4,z700,z5,z9,z6])],[(0,[z1,z2,z3,z4,z5,z6,z132]),(0,[z2,z3,z4,z5,z158,z6,z99]),(0,[z2,z3,z4,z5,z9,z6,z701])],[(0,[z2,z3,z44,z4,z11,z5,z9]),(0,[z2,z3,z4,z5,z9,z6,z702])],[(0,[z15,z61,z2,z3,z4,z5,z6]),(1,[z24,z3,z4,z184,z9,z6]),(0,[z2,z3,z4,z5,z703,z9,z6])],[(0,[z131,z2,z3,z4,z5,z9,z6]),(0,[z2,z176,z3,z4,z5,z9,z6]),(0,[z2,z3,z704,z4,z5,z9,z6]),(0,[z2,z103,z4,z16,z5,z9,z6]),(0,[z2,z3,z4,z5,z705,z9,z6]),(0,[z2,z3,z4,z706,z5,z9,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z2,z3,z707,z5,z9,z6]),(0,[z2,z3,z4,z89,z137,z9])],[(0,[z0,z353,z4,z5,z9,z6]),(0,[z12,z2,z103,z4,z9,z149]),(0,[z2,z3,z22,z5,z9,z278]),(0,[z2,z3,z4,z19,z54,z6]),(0,[z2,z3,z4,z269,z6,z99]),(0,[z2,z3,z4,z5,z9,z708])],[(0,[z2,z340,z216,z5,z9,z6]),(0,[z24,z142,z3,z4,z9,z6]),(0,[z15,z2,z3,z4,z6,z491])],[(0,[z2,z3,z4,z5,z709,z6]),(0,[z24,z2,z3,z710,z9,z6]),(0,[z24,z2,z3,z4,z246,z9]),(0,[z2,z3,z4,z5,z13,z150]),(0,[z711,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z712,z9,z6])],[(0,[z12,z15,z2,z3,z4,z6]),(0,[z15,z2,z3,z4,z5,z713]),(0,[z2,z714,z4,z5,z9,z6])],[(0,[z1,z2,z3,z4,z419,z6]),(0,[z2,z389,z4,z5,z9,z132])],[(0,[z2,z3,z4,z5,z9,z715]),(0,[z716,z2,z3,z4,z5,z6])],[(0,[z0,z438,z4,z5,z9,z6]),(0,[z2,z4,z5,z9,z177,z6]),(0,[z182,z2,z169,z4,z9,z6]),(0,[z1,z2,z3,z4,z717,z6]),(0,[z2,z3,z4,z203,z9,z6]),(0,[z718,z2,z3,z4,z5,z6])],[(0,[z2,z176,z3,z4,z5,z9]),(0,[z24,z2,z3,z4,z54,z6])],[(0,[z2,z3,z719,z5,z9,z6]),(0,[z131,z2,z7,z5,z9,z6]),(0,[z15,z24,z61,z3,z4,z6]),(0,[z2,z3,z5,z9,z6,z720]),(0,[z721,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z220,z114,z9]),(0,[z2,z3,z4,z5,z6,z722])],[(0,[z12,z2,z176,z3,z4,z9]),(0,[z144,z3,z723,z5,z9,z6]),(0,[z2,z3,z4,z5,z724,z6])],[(0,[z2,z725,z3,z5,z9,z6]),(0,[z2,z3,z4,z5,z726,z6]),(0,[z15,z2,z3,z4,z89,z114]),(0,[z2,z3,z4,z727,z9,z6])],[(0,[z15,z24,z3,z4,z11,z6]),(0,[z24,z2,z728,z3,z4,z9]),(0,[z2,z3,z4,z241,z97,z6])],[(0,[z1,z2,z620,z3,z4,z6]),(0,[z729,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z266,z535,z6]),(0,[z2,z730,z3,z4,z5,z6])],[(0,[z12,z2,z3,z4,z6,z25])],[(0,[z1,z403,z3,z4,z5,z6]),(0,[z2,z3,z4,z731,z9,z6])]],
   [[(0,[z131,z4,z5,z9,z152,z6]),(0,[z1,z3,z4,z5,z6,z683]),(0,[z2,z3,z732,z5,z9,z6])],[(0,[z0,z310,z8,z4,z5,z9]),(0,[z2,z3,z5,z9,z733,z6]),(0,[z15,z2,z3,z4,z243,z6]),(0,[z2,z3,z4,z5,z6,z734])],[(0,[z110,z2,z3,z4,z5,z531]),(0,[z2,z3,z4,z5,z735,z6])],[(0,[z24,z2,z121,z3,z4,z6]),(0,[z2,z3,z4,z5,z221,z6]),(0,[z15,z2,z33,z4,z19,z6]),(0,[z2,z103,z4,z5,z9,z149]),(0,[z2,z84,z4,z5,z9,z736]),(0,[z2,z3,z4,z737,z5,z6])],[(0,[z2,z3,z4,z5,z9,z738]),(0,[z2,z3,z4,z5,z9,z739]),(0,[z2,z103,z3,z4,z58,z9])],[(0,[z2,z3,z4,z5,z740,z6]),(0,[z2,z3,z4,z741,z9,z6])],[(0,[z131,z357,z4,z5,z9,z6]),(0,[z12,z15,z24,z3,z4,z6]),(0,[z433,z2,z28,z4,z5,z6])],[(0,[z2,z3,z4,z5,z9,z742]),(0,[z2,z45,z344,z4,z5,z9]),(0,[z24,z2,z90,z3,z9,z91]),(0,[z12,z3,z4,z63,z64,z6]),(0,[z15,z3,z4,z5,z671,z6])],[(0,[z24,z2,z743,z4,z9,z6]),(0,[z40,z3,z296,z5,z9,z156]),(0,[z2,z3,z4,z744,z9,z6]),(0,[z2,z3,z4,z239,z9,z20]),(0,[z745,z2,z3,z5,z9,z6]),(0,[z2,z3,z4,z746,z5,z9])],[(0,[z2,z3,z4,z747,z9,z6])],[(0,[z2,z3,z4,z5,z748,z6])],[(0,[z3,z4,z723,z5,z9,z6]),(0,[z2,z749,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z715])],[(0,[z15,z2,z3,z4,z535,z6])],[(0,[z40,z24,z3,z4,z9,z156]),(0,[z24,z2,z4,z9,z177,z6]),(0,[z2,z3,z377,z119,z9,z6])],[(0,[z2,z750,z4,z5,z9,z6]),(0,[z2,z3,z4,z751,z9,z6])],[(0,[z2,z3,z4,z752,z5,z6]),(0,[z753,z3,z4,z5,z9,z6]),(0,[z2,z3,z5,z754,z9,z6])]],
   [[(0,[z40,z15,z24,z3,z4,z6]),(0,[z12,z2,z3,z4,z112,z6]),(0,[z2,z755,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z177,z6])],[(0,[z333,z2,z3,z502,z9,z6])],[(0,[z2,z3,z4,z756,z9,z6]),(0,[z2,z757,z3,z4,z9,z6]),(0,[z222,z2,z3,z4,z5,z230]),(0,[z1,z2,z3,z4,z203,z6]),(0,[z758,z2,z3,z4,z9,z6])],[(0,[z2,z3,z4,z117,z5,z6]),(0,[z2,z3,z4,z5,z759,z6])],[(0,[z2,z3,z760,z4,z5,z6]),(0,[z2,z3,z4,z761,z9,z6]),(0,[z236,z2,z3,z4,z5,z150]),(0,[z2,z3,z4,z89,z476,z9])],[(0,[z15,z2,z3,z4,z58,z6]),(0,[z1,z2,z27,z16,z5,z6]),(0,[z2,z103,z647,z4,z5,z9]),(0,[z40,z2,z389,z4,z5,z9])],[],[(0,[z106,z2,z3,z4,z9,z319]),(0,[z1,z2,z3,z4,z155,z6]),(0,[z2,z3,z4,z762,z5,z138]),(0,[z763,z2,z3,z4,z9,z6])],[(0,[z24,z2,z384,z3,z4,z6]),(0,[z440,z2,z3,z377,z9,z6]),(0,[z2,z3,z4,z5,z9,z764]),(0,[z2,z306,z41,z5,z9,z6]),(0,[z2,z3,z4,z5,z6,z25])],[(0,[z2,z3,z4,z765,z9,z6]),(0,[z12,z2,z3,z4,z148,z9]),(0,[z15,z2,z3,z4,z100,z6]),(0,[z2,z766,z3,z4,z5,z6]),(0,[z2,z90,z306,z5,z9,z91])],[(0,[z2,z306,z5,z9,z91,z6])],[(0,[z2,z3,z767,z4,z9,z6])],[(0,[z2,z103,z4,z5,z205,z9])],[(0,[z2,z45,z3,z4,z5,z9]),(0,[z15,z2,z768,z3,z4,z5]),(0,[z15,z2,z3,z4,z5,z769])],[(0,[z0,z8,z49,z5,z9,z6]),(0,[z24,z2,z306,z4,z9,z6]),(0,[z15,z2,z3,z4,z246,z5])],[(0,[z2,z37,z4,z5,z9,z232]),(0,[z2,z3,z4,z180,z9,z6]),(0,[z2,z3,z4,z5,z6,z770])]],
   [[(0,[z2,z37,z206,z5,z9,z6]),(0,[z1,z2,z103,z4,z5,z149]),(0,[z2,z771,z4,z5,z9,z6])],[(0,[z15,z2,z3,z4,z772,z6]),(0,[z2,z4,z155,z9,z177,z6])],[(0,[z2,z3,z4,z773,z5,z6]),(0,[z2,z3,z4,z5,z774,z6])],[(0,[z2,z3,z4,z5,z775,z6]),(0,[z2,z3,z4,z776,z9,z6])],[(0,[z24,z2,z7,z3,z9,z6]),(0,[z2,z3,z4,z777,z5,z6])],[(0,[z12,z3,z274,z4,z9,z6]),(0,[z2,z3,z4,z70,z98,z260])],[(0,[z1,z2,z336,z3,z5,z6]),(0,[z2,z778,z3,z4,z9,z6])],[(0,[z15,z24,z3,z4,z60,z6]),(0,[z407,z2,z3,z362,z5,z6]),(0,[z2,z3,z4,z70,z98,z5])],[(0,[z299,z2,z3,z133,z5,z6]),(0,[z2,z3,z4,z5,z311,z6])],[(0,[z12,z2,z3,z4,z9,z779]),(0,[z12,z2,z27,z16,z9,z6])],[(0,[z2,z3,z4,z780,z9,z6]),(0,[z2,z3,z4,z5,z112,z6])],[(0,[z24,z2,z3,z4,z9,z6]),(0,[z2,z781,z4,z5,z9,z6]),(0,[z59,z2,z3,z22,z5,z9]),(0,[z2,z3,z4,z5,z317,z6]),(0,[z2,z389,z4,z5,z9,z91])],[(0,[z12,z2,z3,z4,z221,z6]),(0,[z15,z24,z3,z4,z184,z6]),(0,[z24,z2,z3,z4,z378,z6])],[(0,[z2,z310,z336,z3,z5,z9]),(0,[z2,z3,z4,z9,z6,z782]),(0,[z1,z2,z344,z4,z5,z6]),(0,[z15,z61,z3,z10,z5,z6]),(0,[z2,z3,z4,z97,z251,z6]),(0,[z59,z698,z3,z4,z5,z9])],[(0,[z12,z2,z3,z4,z740,z6]),(0,[z15,z2,z3,z4,z260,z6]),(0,[z1,z2,z3,z783,z5,z6]),(0,[z40,z135,z4,z5,z9,z156]),(0,[z2,z37,z216,z5,z9,z278])],[(0,[z2,z327,z4,z5,z39,z6])]],
   [[(0,[z144,z2,z340,z5,z9,z6]),(0,[z2,z3,z216,z44,z5,z9]),(0,[z1,z2,z3,z4,z180,z6]),(0,[z2,z3,z4,z784,z9,z6]),(0,[z2,z3,z4,z785,z9,z6])],[(0,[z2,z3,z786,z5,z9,z6]),(0,[z2,z787,z3,z4,z9,z6]),(0,[z1,z2,z84,z4,z5,z77]),(0,[z2,z3,z5,z9,z6,z788])],[(0,[z592,z15,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z9,z789]),(0,[z790,z2,z3,z4,z9,z6])],[(0,[z2,z3,z4,z9,z6,z791]),(0,[z2,z3,z4,z792,z9,z6]),(0,[z2,z3,z4,z5,z148,z9]),(0,[z2,z3,z4,z98,z260,z6])],[(0,[z2,z3,z710,z5,z9,z6]),(0,[z12,z578,z3,z4,z9,z6])],[(0,[z2,z344,z4,z5,z9,z6]),(0,[z2,z793,z3,z5,z9,z6])],[(0,[z2,z3,z4,z5,z794,z6]),(0,[z12,z3,z4,z63,z6,z254]),(0,[z1,z2,z135,z4,z5,z6])],[(0,[z2,z3,z4,z523,z6,z99])],[(0,[z338,z2,z27,z5,z9,z6]),(0,[z2,z3,z4,z5,z795,z6]),(0,[z2,z3,z4,z796,z9,z6])],[(0,[z2,z3,z4,z285,z5,z6]),(0,[z40,z3,z4,z52,z9,z156]),(0,[z2,z3,z4,z797,z9,z6])],[(0,[z12,z2,z336,z3,z9,z6]),(0,[z2,z3,z4,z798,z9,z6]),(0,[z1,z2,z3,z265,z5,z6])],[(0,[z24,z2,z3,z4,z426,z9]),(0,[z2,z3,z4,z137,z456,z6])],[(0,[z1,z2,z7,z3,z5,z6]),(0,[z2,z3,z5,z9,z799,z6]),(0,[z144,z2,z3,z44,z5,z9]),(0,[z2,z3,z4,z5,z800,z6]),(0,[z15,z589,z3,z4,z5,z6])],[(0,[z2,z801,z4,z5,z9,z6]),(0,[z3,z4,z5,z9,z802,z6])],[(0,[z2,z176,z332,z3,z4,z9]),(0,[z1,z3,z4,z5,z101,z6]),(0,[z2,z3,z4,z5,z54,z6]),(0,[z2,z3,z4,z70,z5,z148]),(0,[z2,z3,z4,z803,z9,z6]),(0,[z2,z3,z4,z9,z6,z804])],[(0,[z0,z1,z8,z4,z5,z6]),(0,[z2,z3,z4,z117,z52,z6]),(0,[z2,z3,z4,z260,z158,z6]),(0,[z2,z805,z4,z5,z9,z6])]],
   [[(0,[z1,z131,z50,z4,z5,z6]),(0,[z1,z2,z3,z4,z166,z6]),(0,[z2,z3,z4,z70,z762,z5])],[(0,[z12,z2,z344,z4,z9,z6]),(0,[z2,z3,z4,z806,z9,z6]),(0,[z2,z3,z4,z98,z5,z88]),(0,[z2,z3,z4,z807,z5,z9])],[(0,[z23,z2,z92,z4,z9,z6]),(0,[z12,z2,z3,z783,z9,z6]),(0,[z2,z3,z808,z5,z9,z6]),(0,[z2,z3,z4,z809,z5,z6])],[(0,[z2,z27,z49,z5,z9,z6]),(0,[z2,z3,z4,z5,z9,z779]),(0,[z298,z24,z3,z4,z9,z6]),(0,[z2,z3,z4,z5,z810,z6]),(0,[z3,z4,z5,z9,z60,z811])],[(0,[z2,z3,z4,z5,z9,z812]),(0,[z0,z24,z8,z4,z9,z6]),(0,[z2,z3,z4,z813,z5,z9]),(0,[z15,z2,z14,z4,z34,z6]),(0,[z2,z3,z4,z814,z9,z6]),(0,[z2,z3,z4,z815,z9,z6])],[(0,[z12,z2,z84,z4,z9,z77]),(0,[z2,z3,z4,z816,z5,z6]),(0,[z2,z4,z5,z9,z817,z6]),(0,[z818,z2,z4,z5,z9,z6])],[(0,[z2,z3,z5,z9,z819,z6])],[(0,[z2,z3,z4,z820,z9,z6]),(0,[z2,z3,z4,z5,z9,z821]),(0,[z1,z2,z3,z22,z5,z6]),(0,[z2,z3,z822,z4,z9,z6])],[(0,[z2,z3,z823,z5,z9,z6]),(0,[z824,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z825,z9,z6]),(0,[z2,z3,z4,z5,z826,z6])],[(0,[z2,z310,z3,z4,z5,z9]),(0,[z2,z3,z4,z827,z9,z6]),(0,[z12,z2,z135,z4,z9,z6]),(0,[z15,z2,z389,z4,z5,z6]),(0,[z2,z3,z4,z828,z5,z9]),(0,[z2,z3,z4,z219,z399,z6])],[],[(0,[z24,z2,z829,z4,z9,z6]),(0,[z15,z2,z37,z216,z5,z6]),(0,[z2,z3,z4,z830,z5,z6]),(0,[z2,z3,z36,z5,z75,z6])],[(0,[z1,z142,z3,z4,z5,z6])],[(0,[z2,z3,z831,z5,z9,z6]),(0,[z15,z2,z371,z3,z4,z6]),(0,[z12,z2,z3,z832,z9,z6]),(0,[z12,z2,z3,z265,z9,z6]),(0,[z2,z33,z4,z19,z9,z6])],[(0,[z2,z833,z3,z4,z5,z6]),(0,[z2,z128,z371,z3,z4,z6])]],
   [[(0,[z12,z2,z7,z3,z9,z6]),(0,[z2,z3,z4,z834,z5,z9])],[(0,[z12,z2,z3,z4,z311,z6]),(0,[z12,z3,z4,z9,z6,z474]),(0,[z2,z3,z4,z5,z9,z835]),(0,[z2,z4,z5,z9,z736,z6])],[(0,[z131,z50,z4,z5,z9,z6]),(0,[z2,z45,z3,z162,z4,z5]),(0,[z2,z296,z5,z9,z177,z6]),(0,[z59,z82,z3,z4,z5,z9])],[(0,[z2,z5,z9,z170,z177,z6])],[(0,[z629,z24,z3,z4,z9,z6]),(0,[z12,z2,z3,z4,z317,z6]),(0,[z2,z103,z4,z5,z9,z197]),(0,[z2,z3,z4,z426,z5,z9])],[(0,[z2,z349,z4,z19,z9,z6]),(0,[z2,z3,z4,z5,z6,z836])],[(0,[z144,z620,z3,z11,z9,z6]),(0,[z2,z3,z4,z9,z6,z837]),(0,[z2,z3,z4,z239,z219,z9]),(0,[z2,z3,z4,z5,z13,z264])],[(0,[z12,z2,z3,z4,z9,z6]),(0,[z12,z2,z3,z4,z117,z6])],[(0,[z40,z3,z4,z5,z9,z811]),(0,[z2,z3,z4,z5,z838,z9])],[(0,[z2,z3,z4,z70,z5,z230]),(0,[z2,z514,z216,z5,z9,z6])],[(0,[z2,z3,z4,z839,z5,z6]),(0,[z1,z24,z3,z4,z101,z6])],[(0,[z2,z3,z4,z840,z9,z6]),(0,[z12,z2,z3,z22,z9,z6]),(0,[z2,z3,z4,z5,z841,z6]),(0,[z2,z103,z4,z5,z9,z226]),(1,[z2,z4,z5,z9,z736])],[(0,[z15,z360,z3,z4,z5,z6]),(0,[z2,z3,z4,z842,z5,z9])],[(0,[z24,z2,z3,z41,z9,z132]),(0,[z59,z2,z135,z4,z5,z9]),(0,[z2,z3,z4,z5,z843,z6]),(0,[z3,z4,z5,z9,z6,z844])],[(0,[z24,z2,z749,z3,z4,z9])],[(0,[z1,z15,z24,z3,z4,z6]),(0,[z2,z3,z4,z5,z845,z6]),(0,[z2,z3,z4,z5,z148,z138]),(0,[z2,z3,z518,z5,z75,z6])]],
   [[(0,[z2,z3,z4,z846,z5,z9]),(0,[z2,z340,z44,z4,z5,z9]),(0,[z2,z3,z4,z5,z847,z9]),(0,[z12,z2,z3,z4,z848,z6]),(0,[z3,z4,z5,z849,z9,z6])],[(0,[z2,z216,z49,z5,z9,z6]),(0,[z131,z2,z4,z5,z9,z232]),(0,[z2,z3,z5,z9,z91,z421])],[(0,[z12,z2,z3,z4,z246,z9]),(0,[z2,z3,z4,z212,z97,z6]),(0,[z1,z2,z90,z3,z5,z91]),(0,[z2,z3,z4,z5,z9,z850]),(0,[z2,z3,z4,z851,z5,z6])],[],[(0,[z2,z162,z344,z4,z5,z6]),(0,[z2,z3,z4,z852,z9,z6]),(0,[z2,z3,z4,z853,z5,z6])],[(0,[z2,z3,z4,z5,z9,z854]),(0,[z855,z2,z3,z4,z9,z6])],[(0,[z2,z856,z3,z4,z9,z6]),(0,[z15,z2,z3,z4,z426,z5])],[(0,[z2,z3,z4,z5,z857,z6]),(0,[z12,z2,z3,z4,z54,z6]),(0,[z2,z3,z4,z858,z9,z6])],[(0,[z2,z3,z4,z406,z9,z6])],[(0,[z12,z1,z3,z4,z101,z6]),(0,[z40,z2,z3,z296,z5,z9])],[(0,[z24,z3,z4,z582,z9,z6]),(0,[z1,z3,z4,z100,z101,z6]),(0,[z2,z3,z4,z859,z9,z6])],[(0,[z2,z3,z4,z5,z9,z860]),(0,[z2,z3,z4,z861,z5,z9]),(0,[z24,z2,z3,z4,z862,z6]),(0,[z863,z2,z3,z4,z9,z6]),(0,[z2,z14,z4,z239,z34,z9]),(0,[z2,z55,z4,z5,z39,z6])],[(0,[z2,z3,z4,z5,z864,z6]),(0,[z61,z3,z5,z9,z263,z6]),(0,[z342,z2,z376,z4,z9,z6]),(0,[z12,z2,z3,z4,z810,z6]),(0,[z865,z2,z3,z4,z9,z6]),(0,[z167,z2,z3,z4,z6,z99])],[(0,[z2,z3,z4,z86,z9,z6]),(0,[z2,z3,z296,z117,z5,z6]),(0,[z2,z3,z4,z866,z5,z9])],[],[(0,[z1,z2,z3,z4,z52,z6]),(0,[z2,z3,z4,z636,z6,z99])]],
   [[(0,[z144,z15,z3,z11,z5,z6]),(0,[z12,z2,z3,z4,z9,z821]),(0,[z867,z2,z3,z4,z9,z6]),(0,[z2,z3,z4,z70,z193,z5])],[(0,[z2,z3,z4,z5,z9,z6]),(0,[z2,z868,z3,z4,z9,z6]),(0,[z2,z3,z4,z869,z9,z6])],[(0,[z2,z3,z870,z5,z9,z6]),(0,[z12,z2,z121,z3,z4,z6]),(0,[z2,z340,z45,z4,z5,z9]),(0,[z2,z3,z4,z5,z6,z871]),(0,[z2,z3,z4,z5,z378,z6]),(0,[z2,z872,z4,z5,z9,z6])],[],[(0,[z2,z3,z4,z873,z9,z6]),(0,[z2,z3,z874,z5,z9,z6])],[(0,[z61,z3,z723,z5,z9,z6]),(0,[z40,z3,z5,z9,z170,z156])],[(0,[z12,z2,z90,z3,z9,z91]),(0,[z3,z4,z5,z9,z6,z875]),(0,[z2,z3,z4,z180,z39,z6])],[(0,[z24,z2,z3,z4,z441,z6]),(0,[z15,z2,z3,z4,z5,z148]),(0,[z15,z3,z4,z5,z388,z6])],[(0,[z15,z2,z3,z4,z31,z6]),(0,[z59,z15,z3,z4,z5,z60])],[(0,[z1,z2,z306,z4,z5,z6]),(0,[z2,z3,z4,z74,z112,z6])],[(0,[z2,z3,z4,z876,z9,z6]),(0,[z2,z3,z4,z5,z848,z6]),(0,[z2,z3,z4,z6,z770,z99])],[(0,[z2,z3,z4,z5,z148,z99]),(0,[z2,z84,z3,z4,z5,z307])],[(0,[z2,z3,z62,z74,z9,z6]),(0,[z12,z2,z4,z9,z177,z6]),(0,[z2,z3,z4,z877,z9,z6]),(0,[z15,z248,z3,z4,z5,z6])],[(0,[z2,z3,z4,z878,z9,z6]),(0,[z2,z3,z4,z65,z143,z6]),(0,[z879,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z880,z6])],[(0,[z2,z3,z4,z881,z5,z6]),(0,[z2,z3,z4,z98,z762,z5])],[(0,[z2,z3,z4,z5,z6,z882]),(0,[z2,z3,z4,z5,z883,z6]),(0,[z2,z73,z3,z119,z112,z6]),(0,[z2,z3,z4,z884,z5,z6])]],
   [[(0,[z2,z885,z3,z4,z9,z6]),(0,[z2,z3,z4,z5,z886,z6])],[(0,[z144,z3,z44,z11,z5,z9]),(0,[z2,z3,z4,z887,z9,z6]),(0,[z2,z3,z4,z5,z888,z6]),(0,[z15,z3,z4,z5,z6,z474]),(0,[z2,z3,z85,z74,z9,z6])],[(0,[z2,z3,z889,z5,z9,z6]),(0,[z2,z3,z4,z890,z9,z6])],[(0,[z2,z332,z310,z3,z4,z9]),(0,[z61,z3,z10,z5,z221,z6]),(0,[z24,z2,z3,z4,z9,z278]),(0,[z2,z242,z16,z5,z9,z6]),(0,[z2,z3,z891,z5,z9,z6])],[(0,[z2,z892,z16,z5,z9,z6])],[(0,[z2,z3,z4,z893,z9,z6])],[(0,[z1,z2,z3,z4,z5,z6]),(0,[z0,z7,z8,z5,z9,z6]),(0,[z131,z2,z310,z4,z5,z9]),(0,[z313,z2,z3,z4,z97,z6]),(0,[z2,z3,z894,z5,z9,z6])],[(0,[z2,z3,z290,z4,z9,z6]),(0,[z12,z2,z384,z3,z4,z6]),(0,[z1,z2,z3,z4,z508,z6]),(0,[z2,z3,z4,z5,z9,z895]),(0,[z2,z3,z4,z896,z9,z6])],[(0,[z1,z2,z3,z4,z590,z6]),(0,[z2,z3,z296,z5,z9,z6])],[(0,[z1,z2,z332,z3,z4,z6]),(0,[z2,z7,z121,z3,z5,z6]),(0,[z2,z3,z4,z5,z897,z6]),(0,[z12,z2,z3,z41,z9,z132]),(0,[z2,z4,z52,z9,z177,z6]),(0,[z2,z3,z4,z5,z898,z6]),(0,[z2,z3,z4,z65,z6,z99])],[(0,[z211,z2,z258,z4,z5,z6]),(0,[z1,z3,z4,z5,z420,z6]),(0,[z2,z3,z5,z425,z170,z6])],[(0,[z2,z103,z4,z5,z9,z339]),(0,[z15,z2,z3,z4,z899,z6])],[(0,[z131,z50,z4,z406,z9,z6]),(0,[z2,z3,z4,z113,z9,z708])],[(0,[z12,z2,z306,z4,z9,z6])],[(0,[z24,z2,z3,z4,z6,z17]),(0,[z2,z3,z4,z5,z900,z6]),(0,[z2,z3,z4,z219,z97,z6])],[(0,[z3,z723,z11,z5,z9,z6]),(0,[z2,z3,z901,z5,z9,z6]),(0,[z2,z301,z4,z5,z39,z6])]],
   [[],[(0,[z2,z3,z4,z902,z9,z6]),(0,[z2,z3,z4,z31,z221,z6]),(0,[z15,z2,z3,z4,z825,z6]),(0,[z2,z14,z4,z903,z9,z6]),(0,[z2,z103,z4,z5,z9,z436])],[(0,[z2,z3,z4,z155,z9,z6])],[(0,[z2,z3,z4,z5,z6,z904]),(0,[z2,z905,z3,z4,z5,z6]),(0,[z2,z135,z4,z117,z5,z6]),(0,[z2,z120,z4,z34,z9,z6]),(0,[z2,z3,z4,z5,z9,z906])],[(0,[z2,z3,z4,z907,z9,z6]),(0,[z2,z3,z4,z908,z9,z6]),(0,[z2,z3,z4,z9,z6,z909]),(0,[z2,z84,z4,z394,z5,z9]),(0,[z2,z3,z390,z74,z9,z6])],[(0,[z1,z480,z3,z4,z5,z6])],[(0,[z2,z3,z4,z203,z456,z6]),(0,[z2,z3,z910,z5,z9,z6]),(0,[z2,z3,z4,z911,z9,z6])],[(0,[z2,z90,z3,z585,z5,z9]),(0,[z2,z3,z4,z912,z9,z6])],[(0,[z0,z12,z8,z4,z9,z6]),(0,[z1,z2,z3,z5,z170,z6]),(0,[z3,z4,z5,z913,z9,z6])],[(0,[z2,z3,z914,z5,z9,z6]),(0,[z15,z2,z620,z3,z4,z6])],[(0,[z24,z2,z3,z4,z69,z6]),(0,[z24,z2,z3,z4,z9,z915]),(0,[z2,z3,z4,z916,z9,z6]),(0,[z2,z3,z4,z5,z9,z917])],[(0,[z12,z2,z3,z4,z378,z6]),(0,[z918,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z919]),(0,[z2,z3,z4,z5,z6,z920]),(1,[z2,z3,z4,z762,z5])],[(0,[z2,z3,z4,z5,z921,z6]),(0,[z1,z2,z3,z44,z4,z5]),(0,[z2,z4,z5,z9,z6,z922])],[(0,[z15,z2,z3,z286,z5,z6]),(0,[z2,z3,z4,z100,z9,z6])],[(0,[z15,z2,z3,z296,z5,z6]),(0,[z15,z204,z3,z4,z5,z6]),(0,[z923,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z924,z9,z6]),(0,[z2,z925,z4,z5,z9,z6]),(0,[z579,z2,z103,z4,z5,z9])]],
   [[(0,[z24,z2,z340,z4,z9,z6]),(0,[z15,z2,z73,z3,z119,z6]),(0,[z2,z3,z926,z5,z9,z6])],[(0,[z1,z2,z310,z3,z4,z5]),(0,[z2,z84,z562,z4,z5,z9])],[(0,[z2,z103,z4,z5,z456,z149]),(0,[z2,z3,z4,z5,z927,z9])],[(0,[z2,z3,z4,z5,z928,z6]),(0,[z2,z3,z5,z9,z929,z6])],[(0,[z1,z24,z2,z3,z4,z6]),(0,[z2,z3,z930,z5,z9,z6]),(0,[z2,z3,z4,z419,z9,z6])],[(0,[z1,z2,z3,z4,z192,z6])],[(0,[z3,z4,z5,z9,z6,z811])],[(0,[z2,z743,z4,z5,z9,z6]),(0,[z15,z689,z3,z4,z5,z6])],[(0,[z24,z2,z128,z3,z4,z6]),(0,[z2,z3,z4,z5,z9,z931]),(0,[z932,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z933,z9,z6])],[(0,[z15,z2,z3,z4,z5,z232]),(0,[z308,z2,z358,z4,z5,z6]),(0,[z2,z3,z296,z155,z9,z6]),(0,[z2,z3,z4,z219,z6,z770])],[(0,[z2,z3,z4,z5,z934,z6]),(0,[z2,z27,z396,z5,z9,z6]),(0,[z24,z3,z4,z9,z498,z6]),(0,[z12,z2,z3,z4,z426,z9])],[(0,[z2,z3,z4,z5,z935,z6]),(0,[z61,z2,z340,z5,z9,z6]),(0,[z2,z14,z4,z34,z54,z6])],[(0,[z12,z3,z4,z240,z9,z6]),(0,[z15,z2,z4,z5,z177,z6])],[(0,[z1,z3,z4,z5,z498,z6]),(0,[z2,z84,z4,z5,z9,z77])],[(0,[z2,z135,z4,z5,z9,z6]),(0,[z61,z3,z10,z5,z9,z6]),(0,[z15,z2,z936,z4,z5,z6]),(0,[z15,z2,z3,z4,z203,z6]),(0,[z2,z37,z382,z5,z9,z6]),(0,[z405,z2,z3,z41,z5,z9])],[(0,[z12,z3,z4,z9,z6,z683])]],
   [[(0,[z2,z937,z3,z4,z5,z9]),(0,[z2,z4,z5,z9,z938,z6]),(0,[z2,z3,z4,z939,z9,z6]),(0,[z2,z3,z4,z5,z940,z6]),(0,[z2,z3,z4,z5,z9,z736])],[(0,[z2,z3,z4,z5,z862,z6]),(0,[z2,z941,z4,z5,z9,z6]),(0,[z15,z2,z27,z16,z5,z6])],[],[(0,[z1,z2,z45,z3,z4,z5]),(0,[z2,z3,z4,z942,z5,z6]),(0,[z12,z1,z2,z3,z4,z6]),(0,[z15,z2,z3,z4,z155,z6]),(0,[z2,z3,z4,z5,z9,z943]),(0,[z2,z533,z3,z5,z164,z6]),(0,[z2,z3,z4,z9,z6,z944]),(0,[z2,z3,z4,z400,z6,z99]),(0,[z2,z3,z4,z113,z6,z25]),(0,[z2,z3,z4,z89,z9,z708])],[(0,[z2,z340,z4,z5,z9,z6]),(0,[z2,z7,z332,z3,z9,z6])],[(0,[z2,z3,z4,z5,z945,z6]),(0,[z15,z2,z946,z3,z4,z5]),(0,[z2,z3,z5,z929,z164,z6]),(0,[z2,z3,z4,z5,z9,z947])],[(0,[z948,z2,z3,z4,z9,z6])],[(0,[z61,z2,z3,z44,z5,z9]),(0,[z1,z2,z3,z4,z137,z6]),(0,[z1,z3,z4,z489,z5,z6]),(0,[z949,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z41,z5,z132]),(0,[z2,z3,z4,z219,z521,z6]),(0,[z2,z3,z4,z5,z950,z6])],[(0,[z1,z3,z4,z5,z849,z6]),(0,[z59,z3,z4,z5,z60,z17])],[(0,[z951,z2,z3,z4,z9,z6]),(0,[z2,z3,z4,z952,z5,z9])],[(0,[z2,z45,z3,z290,z4,z9]),(0,[z12,z657,z3,z4,z9,z6])],[(0,[z0,z953,z4,z5,z9,z6]),(1,[z3,z4,z954,z9,z6]),(0,[z955,z2,z3,z4,z9,z6]),(0,[z15,z2,z103,z4,z5,z149])],[(0,[z2,z3,z4,z5,z441,z6]),(0,[z2,z3,z4,z5,z956,z6]),(0,[z1,z59,z3,z4,z5,z60])],[],[]],
   [[(0,[z303,z2,z3,z4,z187,z6]),(0,[z2,z4,z892,z5,z9,z6]),(0,[z2,z3,z4,z508,z9,z6])],[(0,[z2,z3,z4,z5,z957,z6]),(0,[z2,z3,z4,z5,z958,z6])],[],[(0,[z2,z3,z4,z959,z9,z6]),(0,[z2,z3,z4,z239,z5,z9]),(0,[z2,z73,z3,z119,z317,z6])],[(0,[z2,z3,z5,z9,z960,z6]),(0,[z144,z45,z3,z11,z5,z9]),(0,[z2,z3,z424,z5,z75,z6]),(0,[z2,z3,z382,z5,z9,z91])],[(0,[z2,z953,z4,z5,z9,z6]),(0,[z12,z1,z24,z3,z4,z6]),(0,[z2,z135,z296,z5,z9,z6])],[(0,[z2,z3,z4,z9,z6,z961]),(0,[z2,z3,z4,z114,z9,z107]),(0,[z2,z73,z3,z119,z9,z6]),(0,[z2,z3,z4,z962,z5,z9]),(0,[z2,z3,z4,z762,z5,z13])],[(0,[z2,z3,z4,z590,z9,z6]),(0,[z963,z2,z3,z4,z5,z6])],[],[(1,[z3,z723,z5,z9,z6]),(0,[z145,z2,z3,z4,z212,z6]),(0,[z2,z3,z4,z5,z9,z278]),(0,[z581,z2,z16,z5,z9,z6]),(0,[z2,z27,z892,z5,z9,z6]),(0,[z2,z3,z4,z5,z964,z6]),(0,[z2,z3,z4,z119,z112,z6])],[(0,[z2,z340,z290,z4,z9,z6]),(0,[z24,z2,z3,z4,z456,z6]),(0,[z12,z3,z4,z305,z9,z6]),(0,[z2,z47,z3,z133,z5,z6]),(0,[z965,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z966,z9,z6])],[(0,[z2,z3,z4,z967,z5,z6]),(0,[z15,z2,z3,z4,z180,z6]),(0,[z2,z692,z16,z5,z9,z6])],[(0,[z2,z121,z336,z3,z5,z6])],[(0,[z2,z216,z637,z5,z9,z6]),(1,[z2,z3,z5,z9,z947])],[(0,[z2,z7,z3,z5,z9,z6]),(0,[z12,z214,z3,z4,z9,z6]),(0,[z2,z135,z4,z155,z9,z6]),(0,[z2,z3,z117,z5,z170,z6]),(0,[z2,z3,z4,z968,z5,z6])]],
   [[(0,[z0,z8,z286,z5,z9,z6])],[(0,[z12,z59,z3,z4,z9,z60]),(0,[z146,z2,z3,z4,z5,z88]),(0,[z1,z2,z3,z4,z113,z20]),(0,[z2,z3,z4,z5,z969,z6])],[(0,[z2,z3,z4,z5,z970,z6]),(0,[z24,z3,z4,z184,z9,z6])],[(0,[z2,z3,z4,z971,z9,z6]),(0,[z2,z3,z4,z972,z9,z6]),(0,[z2,z973,z3,z4,z5,z6]),(0,[z2,z3,z4,z974,z9,z6])],[(0,[z0,z2,z7,z5,z9,z6]),(0,[z12,z2,z128,z3,z4,z6]),(0,[z2,z290,z344,z4,z9,z6]),(0,[z2,z620,z3,z44,z4,z9]),(0,[z167,z15,z3,z4,z5,z6]),(0,[z15,z2,z3,z4,z419,z6]),(0,[z1,z304,z3,z4,z5,z6]),(0,[z40,z3,z4,z5,z425,z156]),(0,[z2,z3,z4,z219,z368,z6])],[(0,[z12,z15,z3,z4,z63,z6]),(0,[z2,z412,z4,z5,z158,z6])],[(0,[z2,z3,z4,z975,z5,z9]),(0,[z12,z350,z3,z4,z9,z6]),(0,[z15,z2,z3,z265,z5,z6])],[(0,[z2,z3,z4,z5,z9,z976]),(1,[z2,z4,z903,z9,z6])],[(0,[z24,z2,z3,z9,z170,z6]),(0,[z2,z977,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z9,z978]),(0,[z2,z3,z4,z417,z6,z99]),(0,[z2,z979,z4,z5,z9,z6])],[(0,[z2,z946,z3,z4,z5,z9]),(0,[z15,z3,z4,z208,z5,z6]),(0,[z2,z3,z4,z9,z6,z980]),(0,[z2,z3,z4,z5,z6,z981])],[(0,[z2,z3,z982,z5,z9,z6]),(0,[z0,z128,z8,z4,z5,z6]),(0,[z2,z3,z4,z5,z9,z983]),(0,[z2,z4,z984,z5,z9,z6]),(0,[z2,z3,z4,z98,z220,z5])],[(0,[z2,z985,z4,z5,z9,z6]),(0,[z595,z15,z3,z4,z5,z6]),(0,[z1,z2,z3,z986,z5,z6]),(0,[z2,z3,z987,z4,z9,z6])],[(0,[z15,z131,z50,z4,z5,z6]),(0,[z15,z2,z3,z4,z166,z6]),(0,[z2,z3,z4,z988,z9,z6])],[(0,[z2,z3,z4,z989,z9,z6]),(0,[z59,z3,z4,z5,z9,z60]),(0,[z2,z3,z4,z113,z9,z20])],[(0,[z1,z2,z3,z4,z5,z278]),(0,[z2,z14,z4,z34,z9,z6]),(0,[z990,z2,z3,z4,z9,z6])],[(0,[z24,z2,z3,z49,z9,z6]),(0,[z2,z3,z4,z991,z5,z9]),(0,[z2,z3,z4,z535,z9,z6]),(0,[z2,z14,z4,z34,z378,z6])]],
   [[(0,[z2,z3,z4,z5,z69,z6]),(1,[z953,z4,z5,z9,z6]),(0,[z953,z8,z4,z5,z9,z6]),(0,[z1,z2,z3,z4,z406,z6]),(0,[z2,z3,z4,z5,z9,z915]),(0,[z40,z2,z135,z4,z5,z9]),(0,[z2,z533,z3,z119,z9,z6])],[(0,[z1,z2,z3,z290,z4,z6]),(0,[z24,z3,z4,z285,z184,z6]),(0,[z15,z3,z4,z86,z87,z6]),(0,[z2,z3,z4,z992,z9,z6])],[(0,[z2,z3,z4,z717,z9,z6]),(0,[z2,z993,z4,z5,z9,z6])],[(0,[z2,z3,z4,z5,z6,z994]),(0,[z1,z15,z3,z4,z5,z6]),(0,[z15,z2,z3,z22,z5,z6]),(0,[z2,z3,z4,z995,z9,z6]),(0,[z2,z4,z5,z9,z77,z736])],[(0,[z0,z121,z8,z4,z5,z6]),(0,[z2,z3,z4,z5,z9,z996]),(0,[z2,z3,z4,z997,z9,z6]),(0,[z2,z3,z4,z954,z9,z6]),(0,[z1,z40,z3,z4,z5,z156])],[(0,[z2,z3,z4,z5,z998,z6]),(0,[z2,z3,z4,z5,z999,z6]),(0,[z15,z3,z4,z5,z87,z6])],[(0,[z12,z2,z3,z4,z441,z6]),(0,[z2,z1000,z4,z5,z9,z6]),(0,[z12,z2,z3,z4,z956,z6]),(0,[z2,z4,z5,z39,z817,z6])],[(0,[z24,z2,z3,z4,z1001,z6]),(0,[z2,z216,z892,z5,z9,z6]),(0,[z2,z3,z4,z1002,z9,z6])],[(0,[z2,z14,z92,z4,z9,z6]),(0,[z1,z194,z3,z4,z5,z6])],[(0,[z2,z3,z1003,z4,z9,z6]),(0,[z2,z3,z4,z5,z1004,z6])],[(0,[z2,z3,z4,z1005,z9,z6]),(0,[z2,z3,z4,z5,z1006,z9]),(0,[z12,z670,z3,z4,z9,z6])],[(0,[z2,z7,z128,z3,z5,z6]),(0,[z131,z50,z4,z590,z9,z6]),(0,[z2,z3,z4,z1007,z9,z6])],[(0,[z2,z340,z16,z5,z9,z6]),(0,[z15,z2,z3,z4,z780,z6]),(0,[z2,z103,z4,z5,z9,z736])],[(0,[z1008,z2,z3,z4,z5,z6])],[(0,[z2,z73,z3,z502,z9,z6]),(0,[z2,z3,z4,z9,z175,z20]),(0,[z2,z3,z4,z1009,z9,z6])],[(0,[z12,z2,z3,z986,z9,z6]),(0,[z2,z3,z4,z419,z75,z6])]],
   [[(0,[z2,z340,z620,z4,z9,z6]),(0,[z2,z4,z5,z1010,z9,z6]),(0,[z2,z3,z4,z1011,z9,z6]),(0,[z15,z3,z274,z4,z5,z6]),(0,[z2,z3,z4,z1012,z9,z6])],[(0,[z2,z3,z4,z1013,z9,z6]),(0,[z2,z3,z723,z5,z9,z6]),(0,[z24,z2,z3,z4,z9,z1014]),(0,[z1015,z2,z3,z4,z5,z6]),(0,[z40,z2,z3,z22,z5,z9])],[(0,[z12,z2,z3,z4,z9,z278]),(0,[z2,z103,z4,z487,z5,z9]),(0,[z2,z3,z4,z65,z6,z770]),(0,[z2,z3,z4,z762,z5,z6])],[(0,[z2,z620,z3,z162,z4,z6]),(0,[z24,z61,z3,z10,z9,z6]),(0,[z1,z2,z3,z4,z86,z6]),(0,[z313,z2,z3,z4,z521,z6]),(0,[z2,z3,z4,z5,z1016,z6])],[(0,[z2,z3,z162,z4,z5,z6]),(0,[z24,z2,z3,z4,z9,z1017]),(0,[z2,z3,z4,z239,z137,z9]),(0,[z2,z1018,z3,z5,z9,z6])],[(0,[z15,z2,z3,z4,z5,z812]),(0,[z2,z1019,z3,z4,z5,z6])],[(0,[z2,z3,z4,z5,z6,z1020]),(0,[z12,z2,z3,z4,z456,z6]),(0,[z2,z1021,z3,z4,z9,z6])],[(0,[z2,z3,z4,z772,z9,z6]),(0,[z2,z38,z4,z180,z158,z6])],[(0,[z2,z3,z4,z178,z5,z6]),(0,[z12,z40,z3,z4,z9,z156]),(0,[z15,z2,z3,z4,z5,z738]),(0,[z15,z2,z3,z4,z5,z821]),(0,[z1,z2,z3,z4,z6,z268]),(0,[z2,z3,z4,z1022,z9,z6])],[(0,[z2,z33,z169,z4,z9,z6]),(0,[z15,z2,z781,z4,z5,z6]),(0,[z2,z3,z1023,z5,z9,z6]),(0,[z2,z3,z4,z1024,z9,z6]),(0,[z2,z3,z4,z1025,z9,z6]),(0,[z2,z3,z1026,z5,z9,z6])],[(0,[z61,z3,z10,z5,z441,z6]),(0,[z2,z4,z5,z9,z6,z1027])],[(0,[z2,z371,z310,z3,z4,z9]),(0,[z1,z2,z340,z4,z5,z6]),(0,[z2,z3,z4,z1028,z5,z6]),(0,[z2,z3,z4,z1029,z9,z6]),(0,[z1030,z2,z3,z4,z9,z6])],[(0,[z480,z24,z3,z4,z9,z6]),(0,[z2,z3,z4,z52,z9,z6])],[(0,[z1031,z2,z3,z4,z9,z6]),(0,[z12,z2,z3,z4,z6,z17]),(0,[z2,z3,z1032,z5,z9,z6]),(0,[z2,z47,z3,z166,z164,z6])],[(0,[z2,z3,z5,z1033,z9,z6]),(0,[z2,z3,z4,z1034,z9,z6]),(0,[z24,z3,z4,z429,z9,z6]),(0,[z15,z2,z90,z3,z5,z91]),(0,[z1035,z3,z4,z5,z9,z6])],[(0,[z2,z3,z4,z31,z9,z6]),(0,[z2,z384,z620,z3,z4,z6]),(0,[z2,z1036,z3,z4,z5,z6]),(0,[z2,z3,z4,z181,z6,z99]),(0,[z2,z3,z4,z1037,z9,z6])]],
   [[(0,[z2,z1038,z3,z4,z9,z6]),(0,[z2,z3,z1039,z5,z9,z6]),(0,[z1040,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z70,z98,z58])],[(0,[z15,z24,z3,z4,z87,z6]),(0,[z2,z3,z4,z1041,z9,z6]),(0,[z1042,z3,z4,z5,z9,z6]),(0,[z2,z3,z4,z1043,z9,z6]),(0,[z2,z3,z4,z9,z6,z1044]),(0,[z2,z3,z36,z5,z929,z6])],[(0,[z2,z3,z4,z9,z6,z1045]),(0,[z24,z2,z3,z4,z70,z98]),(0,[z2,z1046,z3,z4,z9,z6])],[(0,[z24,z2,z3,z4,z1047,z6]),(0,[z2,z4,z5,z9,z6,z1048])],[(0,[z131,z50,z4,z5,z69,z6]),(0,[z2,z3,z4,z5,z9,z1049]),(1,[z2,z3,z5,z929,z6])],[(0,[z15,z2,z336,z3,z5,z6]),(0,[z144,z344,z11,z5,z9,z6]),(0,[z2,z4,z5,z9,z1050,z6]),(0,[z2,z3,z4,z1051,z9,z6]),(0,[z2,z84,z4,z5,z9,z326]),(0,[z2,z3,z4,z366,z6,z99])],[(0,[z3,z953,z4,z5,z9,z6]),(0,[z2,z128,z336,z3,z5,z6]),(0,[z24,z2,z3,z4,z1052,z6]),(0,[z2,z3,z4,z1053,z5,z6]),(0,[z2,z38,z4,z5,z158,z6])],[(0,[z145,z2,z3,z4,z251,z6]),(0,[z2,z3,z4,z9,z6,z1054]),(0,[z2,z3,z4,z1055,z9,z6]),(0,[z2,z3,z5,z9,z947,z6]),(0,[z2,z3,z4,z1056,z9,z6])],[(0,[z2,z3,z4,z1057,z5,z9]),(0,[z2,z3,z4,z1058,z9,z6])],[(0,[z12,z2,z3,z4,z69,z6]),(0,[z3,z4,z954,z5,z9,z6]),(0,[z2,z4,z16,z5,z9,z232]),(0,[z2,z1059,z3,z4,z5,z6])],[(0,[z2,z3,z4,z1060,z5,z6])],[(0,[z12,z24,z3,z4,z9,z6]),(0,[z24,z2,z3,z4,z9,z1061]),(0,[z2,z3,z4,z180,z158,z6]),(0,[z2,z4,z5,z817,z158,z6]),(0,[z2,z90,z389,z5,z9,z91])],[(0,[z2,z3,z4,z1062,z9,z6]),(0,[z15,z2,z344,z4,z5,z6]),(0,[z2,z3,z4,z5,z1063,z6]),(0,[z24,z3,z4,z536,z9,z6]),(1,[z2,z892,z5,z9,z6])],[(0,[z24,z2,z3,z44,z4,z9]),(0,[z2,z3,z1064,z4,z5,z6]),(0,[z2,z1065,z3,z4,z9,z6])],[(0,[z24,z2,z3,z4,z425,z6]),(0,[z24,z2,z3,z4,z6,z254]),(0,[z2,z4,z1066,z5,z9,z6]),(0,[z2,z3,z5,z9,z947,z132]),(0,[z689,z2,z3,z4,z219,z6])],[(0,[z12,z2,z340,z4,z9,z6]),(0,[z24,z383,z3,z4,z9,z6])]],
   [[(0,[z0,z332,z8,z4,z9,z6]),(0,[z2,z3,z4,z1067,z9,z6]),(0,[z24,z2,z389,z4,z9,z6]),(0,[z12,z3,z4,z63,z9,z6]),(0,[z2,z3,z4,z1068,z5,z6]),(0,[z15,z2,z84,z4,z5,z77]),(0,[z40,z3,z570,z4,z5,z9]),(0,[z2,z3,z4,z5,z456,z6])],[(0,[z2,z1069,z4,z5,z9,z6]),(0,[z2,z3,z1070,z5,z9,z6])],[(0,[z24,z2,z310,z3,z4,z9]),(0,[z12,z633,z3,z4,z9,z6])],[(0,[z2,z3,z4,z5,z1071,z6]),(0,[z2,z3,z4,z266,z5,z6]),(0,[z2,z3,z296,z52,z9,z6])],[(0,[z2,z3,z4,z5,z1072,z6]),(0,[z2,z55,z4,z5,z817,z6]),(0,[z1073,z2,z3,z4,z9,z6])],[(0,[z15,z2,z135,z4,z5,z6]),(0,[z2,z3,z4,z5,z13,z456])],[],[(0,[z2,z3,z4,z243,z221,z6]),(0,[z2,z3,z4,z5,z6,z17]),(0,[z2,z3,z4,z89,z114,z9])],[(0,[z24,z2,z3,z36,z75,z6]),(0,[z561,z2,z3,z528,z9,z6]),(0,[z15,z2,z3,z870,z5,z6])],[(0,[z2,z3,z4,z5,z1074,z6]),(0,[z76,z2,z3,z4,z9,z224]),(0,[z2,z3,z4,z187,z6,z99]),(0,[z1,z2,z3,z85,z74,z6])],[(0,[z1,z2,z176,z3,z4,z5]),(0,[z2,z3,z4,z406,z69,z6]),(0,[z2,z3,z4,z5,z1075,z6]),(0,[z413,z2,z3,z4,z143,z6]),(0,[z2,z37,z216,z5,z9,z232])],[(0,[z15,z2,z7,z3,z5,z6]),(0,[z2,z84,z3,z4,z58,z9]),(0,[z2,z3,z4,z5,z1076,z6])],[(0,[z2,z3,z41,z5,z9,z256]),(0,[z1,z598,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z89,z114]),(1,[z2,z4,z5,z817,z6])],[(0,[z2,z3,z4,z5,z9,z1077]),(0,[z2,z3,z4,z5,z9,z1078])],[(0,[z2,z3,z49,z5,z9,z6]),(0,[z2,z3,z4,z1079,z5,z9]),(0,[z24,z2,z3,z4,z307,z6]),(0,[z3,z4,z5,z849,z87,z6])],[(0,[z2,z3,z155,z9,z170,z6])]],
   [[(0,[z2,z3,z4,z9,z6,z1080]),(0,[z526,z15,z3,z4,z5,z6]),(0,[z59,z3,z4,z9,z60,z268]),(0,[z2,z3,z85,z754,z9,z6])],[(0,[z2,z3,z1081,z5,z9,z6])],[(0,[z15,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z243,z6]),(0,[z24,z2,z3,z4,z64,z6]),(0,[z2,z103,z16,z5,z9,z91]),(0,[z298,z2,z3,z4,z97,z6])],[(0,[z2,z128,z3,z4,z5,z6]),(0,[z2,z3,z4,z1082,z9,z6]),(0,[z2,z3,z4,z9,z6,z1083])],[(0,[z2,z176,z371,z3,z4,z9]),(0,[z15,z2,z3,z4,z590,z6]),(0,[z24,z2,z45,z3,z4,z9]),(0,[z2,z38,z28,z4,z5,z6]),(0,[z2,z541,z3,z5,z9,z91])],[(0,[z2,z3,z4,z601,z6,z99])],[(0,[z413,z2,z3,z4,z6,z99]),(0,[z2,z3,z4,z1084,z9,z6]),(0,[z2,z306,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z1085,z6]),(0,[z3,z4,z5,z9,z6,z1086]),(0,[z2,z3,z4,z1087,z5,z6]),(0,[z2,z3,z4,z1088,z9,z6])],[(0,[z591,z24,z3,z4,z9,z6]),(0,[z1,z383,z3,z4,z5,z6]),(0,[z2,z3,z1089,z5,z9,z6]),(0,[z2,z3,z4,z1090,z9,z6]),(0,[z2,z3,z4,z9,z6,z770])],[],[(0,[z2,z3,z4,z1091,z5,z6]),(0,[z40,z353,z3,z4,z5,z9]),(0,[z2,z1092,z3,z4,z5,z6]),(0,[z2,z38,z4,z5,z148,z158])],[(0,[z2,z3,z4,z1093,z9,z6]),(0,[z3,z4,z5,z101,z849,z6])],[(0,[z12,z1,z15,z3,z4,z6]),(0,[z2,z3,z5,z9,z6,z1094])],[(0,[z24,z2,z3,z162,z4,z6]),(0,[z24,z427,z3,z4,z9,z6]),(0,[z2,z3,z4,z5,z6,z1095])],[(0,[z2,z121,z3,z4,z5,z6]),(0,[z540,z2,z3,z134,z5,z6]),(0,[z2,z3,z4,z5,z1096,z6])],[(0,[z2,z3,z1097,z5,z9,z6]),(0,[z144,z3,z290,z11,z9,z6]),(0,[z2,z103,z4,z137,z9,z149]),(0,[z2,z3,z4,z5,z929,z6])],[(0,[z144,z1,z3,z11,z5,z6]),(0,[z2,z384,z344,z4,z5,z6])]],
   [[(0,[z2,z3,z4,z1098,z9,z6]),(0,[z2,z3,z4,z5,z6,z1099])],[(0,[z2,z3,z4,z113,z9,z319]),(0,[z2,z3,z1100,z4,z5,z6])],[(0,[z2,z1101,z3,z4,z5,z6])],[(0,[z2,z3,z4,z554,z97,z6])],[(0,[z144,z24,z3,z11,z9,z6]),(0,[z1,z2,z3,z4,z239,z5])],[(0,[z24,z2,z3,z4,z352,z6]),(0,[z2,z3,z4,z1102,z5,z6]),(0,[z2,z3,z4,z1103,z9,z6])],[(0,[z2,z3,z4,z590,z69,z6]),(0,[z24,z3,z4,z954,z9,z6]),(0,[z1104,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z5,z9,z1014])],[(0,[z2,z4,z5,z9,z77,z122]),(0,[z2,z3,z5,z9,z170,z6])],[(0,[z24,z3,z660,z4,z9,z6]),(0,[z2,z135,z4,z52,z9,z6])],[(0,[z1,z2,z3,z49,z5,z6]),(0,[z2,z3,z4,z5,z9,z1017])],[(0,[z2,z1105,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z1106,z6]),(0,[z2,z4,z5,z903,z9,z6])],[(0,[z0,z15,z24,z3,z4,z6]),(0,[z0,z2,z4,z5,z9,z232]),(0,[z2,z332,z336,z3,z9,z6]),(0,[z61,z3,z10,z31,z9,z6]),(0,[z59,z24,z3,z4,z9,z60]),(0,[z12,z2,z3,z4,z1102,z6]),(0,[z2,z1107,z3,z4,z9,z6])],[],[(0,[z0,z336,z8,z5,z9,z6]),(0,[z2,z829,z4,z5,z9,z6]),(0,[z2,z45,z384,z3,z4,z5]),(0,[z2,z3,z4,z192,z9,z6])],[]],
   [[(0,[z2,z3,z4,z5,z9,z1108]),(0,[z15,z24,z2,z3,z4,z6]),(0,[z24,z3,z4,z544,z9,z6]),(0,[z2,z3,z4,z9,z6,z708])],[(0,[z144,z3,z11,z5,z9,z6]),(0,[z2,z1109,z4,z5,z9,z6]),(0,[z15,z2,z3,z4,z192,z6]),(0,[z3,z4,z5,z9,z811,z156]),(0,[z2,z3,z4,z1110,z9,z6])],[(0,[z2,z3,z4,z243,z9,z6]),(0,[z385,z2,z3,z41,z5,z9]),(0,[z2,z3,z4,z1111,z9,z6])],[(0,[z2,z3,z4,z5,z9,z713]),(0,[z12,z2,z3,z1112,z9,z6])],[(0,[z467,z24,z3,z4,z9,z6]),(0,[z1,z2,z3,z982,z5,z6]),(0,[z2,z1113,z4,z5,z9,z6])],[(0,[z0,z371,z8,z4,z9,z6]),(0,[z2,z3,z1114,z5,z9,z6]),(0,[z2,z384,z3,z4,z5,z6])],[(0,[z24,z2,z3,z4,z266,z6])],[(0,[z2,z176,z121,z3,z4,z5]),(0,[z2,z1115,z4,z5,z9,z6]),(0,[z12,z2,z3,z9,z170,z6]),(0,[z2,z103,z4,z5,z9,z172]),(0,[z2,z3,z4,z1116,z9,z6]),(0,[z2,z3,z4,z1117,z9,z6])],[(0,[z2,z3,z783,z5,z9,z6]),(0,[z2,z3,z4,z1118,z9,z6])],[(0,[z2,z3,z4,z5,z1047,z6]),(0,[z40,z15,z3,z4,z5,z156]),(0,[z2,z3,z4,z5,z1119,z6])],[(0,[z595,z3,z11,z5,z9,z6]),(0,[z2,z3,z4,z5,z6,z1120])],[(0,[z2,z3,z4,z1121,z5,z6]),(0,[z2,z3,z4,z31,z441,z6]),(0,[z59,z3,z4,z535,z9,z60])],[(0,[z2,z3,z4,z5,z1052,z6]),(0,[z2,z3,z4,z5,z9,z1122]),(0,[z2,z84,z4,z684,z5,z9]),(0,[z2,z3,z4,z5,z1123,z6]),(0,[z2,z1124,z4,z5,z9,z6])],[(0,[z2,z3,z4,z1125,z5,z9]),(0,[z2,z3,z162,z44,z4,z5]),(0,[z1,z24,z3,z4,z184,z6]),(0,[z24,z643,z3,z4,z9,z6])],[(0,[z12,z2,z3,z49,z9,z6]),(0,[z12,z2,z3,z4,z64,z6]),(0,[z15,z2,z3,z4,z52,z6]),(0,[z2,z84,z265,z5,z9,z77]),(0,[z2,z3,z4,z1126,z9,z6])],[(0,[z2,z3,z4,z1127,z5,z6]),(0,[z24,z2,z38,z4,z158,z6]),(0,[z1,z2,z3,z4,z260,z6]),(0,[z2,z3,z4,z5,z1128,z6])]],
   [[(0,[z24,z2,z3,z4,z1129,z6]),(0,[z24,z2,z55,z4,z39,z6]),(0,[z2,z3,z4,z5,z1130,z6])],[(0,[z24,z604,z3,z4,z9,z6]),(0,[z2,z728,z3,z4,z5,z9]),(0,[z2,z3,z4,z5,z9,z1061]),(0,[z21,z15,z3,z4,z5,z6]),(0,[z2,z3,z134,z5,z164,z6])],[(0,[z2,z3,z4,z65,z261,z6]),(0,[z12,z2,z3,z4,z9,z769]),(0,[z2,z3,z4,z1131,z5,z6]),(0,[z2,z3,z4,z247,z6,z99])],[(0,[z2,z3,z4,z137,z311,z6]),(0,[z2,z3,z4,z1132,z9,z6]),(0,[z2,z3,z4,z260,z9,z6])],[(0,[z2,z3,z4,z5,z6,z254]),(0,[z15,z2,z3,z41,z5,z132]),(0,[z2,z3,z4,z5,z425,z6]),(0,[z2,z3,z4,z5,z1133,z6])],[(0,[z1,z2,z3,z4,z5,z1108]),(0,[z2,z3,z265,z5,z9,z6])],[(0,[z2,z402,z4,z34,z9,z6]),(0,[z1,z2,z3,z4,z6,z491]),(0,[z1134,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z1135,z5,z6]),(0,[z15,z214,z3,z4,z5,z6])],[(0,[z2,z3,z4,z1136,z9,z6]),(0,[z144,z3,z570,z5,z9,z6]),(0,[z15,z2,z306,z4,z5,z6]),(0,[z2,z73,z3,z754,z9,z6]),(0,[z2,z3,z4,z219,z524,z6])],[(0,[z641,z24,z3,z4,z9,z6]),(0,[z481,z2,z320,z4,z5,z6]),(0,[z1,z3,z4,z429,z5,z6]),(0,[z2,z3,z4,z5,z97,z148]),(0,[z2,z3,z4,z419,z164,z6])],[(0,[z2,z103,z49,z5,z9,z6]),(0,[z2,z3,z4,z1137,z5,z6])],[(0,[z2,z3,z1112,z5,z9,z6]),(0,[z2,z3,z4,z1138,z9,z6]),(0,[z2,z1139,z4,z5,z9,z6]),(0,[z46,z2,z3,z62,z9,z6]),(0,[z24,z2,z47,z3,z164,z6]),(0,[z3,z4,z954,z184,z9,z6]),(0,[z2,z3,z4,z5,z9,z1140])],[(0,[z131,z50,z4,z5,z352,z6]),(0,[z2,z3,z4,z1141,z9,z6])],[(0,[z24,z3,z4,z178,z184,z6]),(0,[z24,z3,z4,z686,z9,z6]),(0,[z1,z2,z3,z719,z5,z6])],[(0,[z2,z3,z1142,z5,z9,z6]),(0,[z2,z1143,z3,z4,z9,z6]),(0,[z2,z3,z4,z1144,z9,z6])],[(0,[z2,z3,z5,z1145,z9,z6]),(0,[z2,z3,z4,z899,z9,z6]),(0,[z2,z3,z4,z1146,z5,z6]),(0,[z2,z3,z4,z754,z9,z6])]],
   [[(0,[z2,z3,z4,z9,z6,z1147]),(0,[z2,z1148,z4,z5,z9,z6])],[(0,[z2,z340,z49,z5,z9,z6]),(0,[z12,z2,z3,z4,z352,z6]),(0,[z15,z3,z4,z582,z5,z6]),(0,[z1149,z3,z4,z5,z9,z6])],[(0,[z12,z61,z3,z10,z9,z6]),(0,[z24,z2,z3,z4,z239,z9]),(0,[z12,z3,z4,z954,z9,z6]),(0,[z15,z2,z3,z4,z1150,z6]),(0,[z1,z2,z3,z4,z908,z6]),(0,[z2,z541,z4,z5,z9,z77])],[(0,[z2,z3,z4,z34,z6,z25]),(0,[z2,z3,z4,z70,z5,z456]),(0,[z2,z3,z4,z1151,z5,z6])],[(0,[z24,z2,z3,z296,z9,z6]),(0,[z2,z3,z4,z5,z1152,z6]),(0,[z2,z3,z4,z5,z307,z6])],[(1,[z3,z4,z5,z9,z811]),(0,[z2,z1153,z3,z4,z5,z9])],[(0,[z2,z340,z384,z4,z5,z6]),(0,[z15,z2,z3,z4,z508,z6]),(0,[z1,z2,z3,z4,z5,z1061])],[(0,[z2,z1154,z4,z5,z9,z6]),(0,[z1,z2,z33,z4,z19,z6]),(0,[z2,z3,z4,z1155,z9,z6])],[(0,[z15,z2,z332,z3,z4,z6]),(0,[z2,z1156,z3,z5,z9,z6]),(0,[z2,z3,z4,z5,z64,z6]),(0,[z1157,z2,z3,z4,z5,z6])],[(0,[z2,z128,z332,z3,z4,z6]),(0,[z2,z3,z290,z44,z4,z9])],[(0,[z2,z3,z4,z89,z9,z224]),(0,[z2,z16,z5,z9,z583,z6]),(0,[z2,z3,z41,z5,z9,z132])],[(0,[z1,z2,z389,z4,z5,z6]),(0,[z2,z3,z296,z5,z425,z6]),(0,[z2,z3,z4,z395,z6,z99])],[(0,[z2,z3,z4,z1158,z5,z6]),(0,[z2,z3,z4,z5,z9,z769]),(0,[z108,z2,z3,z424,z5,z6]),(0,[z1,z3,z4,z101,z6,z491])],[(0,[z2,z452,z216,z5,z9,z6]),(0,[z15,z2,z3,z4,z113,z20])],[(0,[z2,z3,z4,z5,z1159,z6]),(0,[z1160,z2,z3,z4,z9,z6])],[(0,[z24,z2,z3,z4,z9,z232]),(0,[z2,z3,z4,z903,z9,z6])]],
   [[(0,[z2,z3,z4,z5,z1001,z6]),(0,[z2,z4,z5,z9,z1161,z6]),(0,[z2,z3,z4,z9,z1162,z6]),(0,[z15,z3,z4,z706,z5,z6]),(0,[z1,z2,z3,z4,z535,z6])],[(0,[z2,z371,z336,z3,z9,z6]),(0,[z2,z936,z4,z5,z9,z6]),(0,[z12,z589,z3,z4,z9,z6]),(0,[z12,z2,z3,z4,z70,z98])],[(0,[z2,z3,z4,z406,z352,z6]),(0,[z2,z3,z4,z5,z1163,z9]),(0,[z2,z1164,z3,z4,z9,z6])],[(0,[z2,z3,z4,z113,z9,z661])],[(0,[z2,z332,z121,z3,z4,z6]),(0,[z2,z3,z4,z1165,z9,z6]),(1,[z2,z3,z4,z9,z708])],[(0,[z2,z3,z4,z5,z6,z1166]),(0,[z24,z2,z3,z4,z285,z6]),(0,[z2,z135,z5,z9,z170,z6]),(0,[z2,z3,z4,z155,z425,z6]),(0,[z1167,z2,z3,z4,z5,z6])],[],[(0,[z15,z2,z3,z5,z170,z6]),(0,[z40,z4,z5,z9,z177,z156]),(0,[z2,z412,z4,z34,z9,z6]),(0,[z2,z3,z4,z605,z97,z6])],[(0,[z2,z3,z4,z1168,z5,z9]),(0,[z2,z3,z4,z239,z9,z99]),(1,[z2,z3,z754,z9,z6])],[(0,[z2,z3,z4,z5,z9,z1169]),(0,[z1,z2,z3,z4,z58,z6])],[(0,[z2,z340,z162,z4,z5,z6]),(0,[z24,z2,z3,z4,z13,z138]),(0,[z15,z2,z3,z4,z5,z278])],[(0,[z2,z3,z4,z5,z352,z6]),(0,[z15,z2,z3,z44,z4,z5]),(0,[z24,z2,z3,z4,z178,z6])],[(0,[z2,z3,z1170,z5,z9,z6]),(0,[z12,z2,z3,z44,z4,z9]),(0,[z2,z3,z4,z1171,z9,z6]),(0,[z12,z2,z55,z4,z39,z6])],[(0,[z2,z3,z4,z5,z6,z1172]),(0,[z12,z2,z3,z4,z425,z6]),(0,[z12,z2,z3,z4,z6,z254]),(0,[z1,z2,z3,z4,z100,z6]),(0,[z483,z2,z3,z4,z65,z6]),(0,[z2,z3,z4,z260,z13,z6])],[(0,[z2,z3,z4,z1173,z9,z6]),(0,[z24,z2,z3,z4,z9,z742]),(0,[z2,z3,z4,z9,z6,z268]),(0,[z2,z3,z4,z89,z114,z25])],[(0,[z12,z2,z389,z4,z9,z6])]],
   [[(0,[z0,z15,z8,z4,z5,z6]),(0,[z15,z2,z310,z3,z4,z5]),(0,[z2,z3,z4,z6,z17,z268]),(0,[z2,z3,z4,z5,z1174,z6]),(0,[z2,z3,z4,z5,z1175,z6])],[(0,[z12,z2,z310,z3,z4,z9]),(0,[z2,z128,z310,z3,z4,z5])],[(0,[z2,z3,z4,z1176,z5,z6]),(0,[z2,z258,z4,z5,z39,z6]),(0,[z1,z2,z3,z4,z246,z5]),(0,[z2,z1177,z3,z4,z9,z6])],[(0,[z183,z2,z103,z4,z5,z9]),(0,[z15,z2,z3,z823,z5,z6])],[],[(0,[z2,z3,z4,z5,z9,z1178]),(0,[z2,z1179,z4,z5,z9,z6]),(0,[z2,z3,z4,z266,z6,z268]),(0,[z2,z3,z4,z535,z6,z17]),(0,[z1180,z2,z3,z4,z9,z6])],[],[(0,[z2,z336,z3,z5,z9,z6]),(0,[z2,z1181,z3,z5,z9,z6]),(0,[z12,z2,z3,z36,z75,z6]),(0,[z15,z2,z3,z4,z877,z6]),(0,[z2,z14,z4,z246,z34,z9])],[(0,[z144,z12,z3,z11,z9,z6]),(0,[z2,z3,z290,z162,z4,z6]),(0,[z15,z2,z3,z4,z5,z976]),(0,[z2,z3,z4,z58,z9,z6])],[(0,[z2,z3,z4,z34,z54,z6]),(0,[z2,z270,z4,z19,z9,z6]),(0,[z2,z103,z4,z203,z9,z149])],[(0,[z2,z3,z4,z5,z9,z1182])],[(0,[z24,z2,z176,z3,z4,z9]),(0,[z2,z121,z310,z3,z4,z5]),(0,[z2,z3,z4,z1183,z9,z6]),(0,[z2,z3,z4,z89,z542,z9]),(0,[z2,z3,z754,z119,z9,z6])],[(0,[z2,z4,z5,z425,z177,z6]),(0,[z595,z2,z27,z5,z9,z6])],[(0,[z2,z4,z5,z9,z1184,z6]),(0,[z12,z2,z3,z4,z307,z6]),(0,[z2,z3,z4,z5,z9,z811]),(0,[z2,z38,z4,z426,z5,z158]),(0,[z2,z3,z4,z5,z6,z1185])],[(0,[z2,z3,z4,z5,z1186,z9]),(0,[z3,z4,z63,z954,z9,z6])],[(0,[z313,z2,z3,z4,z287,z6]),(0,[z15,z2,z3,z4,z86,z6]),(0,[z2,z3,z4,z1187,z5,z6])]],
   [[(0,[z2,z1188,z3,z4,z5,z6])],[(0,[z2,z3,z4,z1189,z5,z9]),(0,[z2,z135,z4,z5,z425,z6]),(0,[z2,z103,z265,z5,z9,z6])],[(0,[z15,z2,z45,z3,z4,z5]),(0,[z2,z376,z4,z19,z9,z6]),(0,[z59,z3,z4,z5,z9,z811]),(0,[z59,z2,z389,z4,z5,z9]),(0,[z2,z84,z22,z5,z9,z77])],[(0,[z12,z2,z45,z3,z4,z9]),(0,[z40,z3,z4,z117,z5,z156])],[(0,[z2,z45,z620,z3,z4,z9]),(0,[z24,z2,z3,z4,z1190,z6]),(0,[z12,z1,z3,z4,z63,z6]),(0,[z15,z2,z3,z4,z6,z268]),(0,[z1,z3,z660,z4,z5,z6])],[(0,[z2,z3,z1191,z5,z9,z6]),(0,[z2,z3,z4,z1192,z9,z6]),(0,[z2,z3,z1193,z5,z9,z6]),(0,[z1194,z3,z4,z5,z9,z6])],[(0,[z2,z3,z4,z5,z1129,z6]),(0,[z15,z2,z3,z4,z137,z6]),(0,[z2,z3,z4,z1195,z9,z6])],[(0,[z15,z2,z340,z4,z5,z6]),(0,[z2,z3,z4,z219,z287,z6])],[(0,[z2,z7,z310,z3,z5,z9]),(0,[z167,z24,z3,z4,z9,z6]),(0,[z2,z3,z4,z5,z1196,z6]),(0,[z15,z3,z4,z5,z849,z6]),(0,[z1,z2,z3,z4,z5,z148]),(0,[z2,z38,z4,z508,z158,z6])],[(0,[z2,z620,z344,z4,z9,z6]),(0,[z24,z654,z3,z4,z9,z6]),(0,[z2,z3,z4,z9,z6,z491]),(0,[z2,z3,z22,z5,z9,z6])],[(0,[z2,z7,z371,z3,z9,z6]),(0,[z2,z3,z4,z1197,z9,z6]),(0,[z2,z1198,z3,z4,z9,z6])],[(0,[z144,z3,z162,z11,z5,z6]),(0,[z12,z2,z3,z162,z4,z6]),(0,[z2,z3,z4,z5,z1199,z6]),(0,[z1200,z2,z3,z4,z9,z6])],[(0,[z2,z332,z3,z4,z9,z6]),(0,[z2,z3,z4,z137,z9,z6])],[(0,[z2,z3,z4,z1201,z9,z6]),(0,[z2,z3,z986,z5,z9,z6])],[(0,[z2,z384,z3,z44,z4,z5]),(0,[z2,z3,z4,z9,z1202,z6]),(0,[z2,z1203,z3,z4,z5,z6])],[(0,[z2,z3,z4,z5,z6,z1204]),(0,[z595,z24,z3,z4,z9,z6]),(0,[z24,z3,z4,z208,z9,z6]),(0,[z1,z2,z3,z4,z5,z1182])]],
   [[(0,[z2,z1205,z4,z5,z9,z6]),(0,[z2,z55,z320,z4,z5,z6]),(0,[z2,z38,z4,z5,z817,z6]),(0,[z2,z3,z22,z5,z9,z132]),(0,[z2,z3,z4,z635,z6,z99])],[(0,[z2,z3,z44,z16,z5,z9]),(0,[z24,z2,z3,z4,z112,z6]),(0,[z12,z2,z3,z4,z285,z6]),(0,[z159,z2,z402,z4,z9,z6]),(0,[z2,z3,z4,z5,z1206,z6])],[(0,[z2,z1207,z3,z4,z5,z6]),(0,[z2,z265,z5,z9,z77,z6]),(0,[z2,z47,z3,z5,z164,z6]),(1,[z2,z3,z4,z6,z770])],[(0,[z1208,z3,z4,z5,z9,z6])],[(0,[z0,z2,z310,z4,z5,z9]),(0,[z1209,z2,z3,z4,z9,z6]),(0,[z2,z3,z892,z5,z9,z6])],[(0,[z2,z4,z5,z1210,z9,z6])],[(0,[z24,z2,z3,z286,z9,z6]),(0,[z12,z2,z3,z4,z13,z138]),(0,[z1,z2,z3,z4,z1029,z6]),(0,[z2,z3,z4,z5,z9,z1211])],[(0,[z2,z3,z4,z5,z1212,z6]),(0,[z2,z4,z5,z9,z736,z149]),(0,[z2,z103,z3,z4,z5,z307]),(0,[z2,z3,z41,z5,z9,z947])],[(0,[z2,z3,z4,z5,z1213,z6]),(0,[z303,z2,z3,z4,z32,z6]),(0,[z1,z2,z14,z4,z34,z6]),(0,[z2,z3,z4,z1214,z9,z6])],[(0,[z2,z371,z121,z3,z4,z6]),(0,[z2,z176,z128,z3,z4,z5]),(0,[z3,z10,z723,z5,z9,z6]),(0,[z12,z3,z4,z671,z9,z6]),(0,[z1215,z2,z3,z4,z5,z6]),(0,[z2,z3,z5,z9,z91,z947])],[(0,[z2,z3,z4,z239,z89,z9]),(0,[z2,z3,z4,z260,z39,z6]),(0,[z2,z47,z3,z5,z929,z6])],[(0,[z2,z358,z4,z5,z158,z6]),(0,[z2,z3,z1216,z4,z9,z6])],[(0,[z1217,z3,z4,z5,z9,z6])],[(0,[z2,z3,z4,z89,z114,z307]),(0,[z2,z3,z4,z1218,z9,z6])],[(0,[z40,z3,z4,z5,z9,z156]),(0,[z2,z3,z4,z1219,z5,z9]),(0,[z2,z3,z4,z203,z311,z6]),(0,[z2,z3,z4,z70,z5,z443])],[(0,[z0,z176,z8,z4,z5,z9]),(0,[z2,z620,z3,z4,z9,z6]),(0,[z24,z2,z3,z831,z9,z6]),(0,[z1220,z2,z3,z4,z5,z6])]],
   [[(0,[z2,z3,z832,z5,z9,z6]),(0,[z2,z3,z4,z1221,z5,z6]),(0,[z61,z617,z3,z5,z9,z6]),(0,[z24,z2,z3,z4,z9,z715]),(0,[z1,z2,z37,z216,z5,z6])],[(0,[z2,z3,z4,z1222,z5,z6]),(0,[z1223,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z97,z6,z770])],[(0,[z2,z3,z4,z1224,z9,z6]),(0,[z1,z2,z371,z3,z4,z6]),(0,[z15,z3,z4,z192,z87,z6]),(0,[z1,z2,z3,z4,z814,z6]),(0,[z1225,z2,z3,z4,z9,z6])],[],[(0,[z0,z8,z4,z5,z9,z6]),(0,[z2,z3,z1226,z5,z9,z6]),(0,[z2,z3,z5,z9,z1227,z6]),(0,[z1,z298,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z1228,z6]),(0,[z2,z3,z4,z5,z817,z6]),(0,[z2,z3,z4,z5,z148,z456])],[(0,[z2,z4,z5,z9,z1229,z6]),(0,[z12,z15,z3,z4,z87,z6]),(0,[z12,z2,z3,z4,z266,z6]),(0,[z15,z2,z3,z85,z74,z6]),(0,[z15,z670,z3,z4,z5,z6]),(0,[z1,z483,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z9,z232]),(0,[z2,z3,z4,z1230,z9,z6]),(0,[z2,z3,z4,z5,z1231,z6])],[(0,[z15,z2,z176,z3,z4,z5]),(0,[z2,z3,z4,z5,z1232,z6]),(0,[z2,z3,z4,z114,z9,z708])],[],[(0,[z2,z1233,z3,z4,z5,z9]),(0,[z2,z3,z4,z5,z1234,z9])],[(0,[z2,z3,z4,z1235,z9,z6]),(0,[z2,z3,z41,z283,z5,z9])],[(0,[z144,z438,z3,z5,z9,z6]),(0,[z24,z2,z27,z16,z9,z6]),(1,[z3,z4,z5,z849,z6]),(0,[z2,z103,z4,z5,z311,z149])],[(0,[z2,z3,z4,z1236,z5,z6]),(0,[z2,z1237,z3,z4,z5,z6]),(0,[z2,z768,z3,z4,z5,z9]),(0,[z2,z3,z41,z5,z9,z278]),(0,[z2,z3,z4,z9,z708,z20])],[(0,[z2,z3,z36,z362,z5,z6]),(0,[z2,z3,z4,z32,z6,z99]),(0,[z1238,z2,z3,z4,z5,z6])],[(0,[z24,z2,z3,z4,z221,z6]),(0,[z2,z3,z5,z9,z91,z278])],[(0,[z1,z2,z3,z286,z5,z6]),(0,[z2,z1239,z4,z5,z9,z6]),(0,[z12,z2,z38,z4,z158,z6])],[(0,[z15,z2,z3,z4,z406,z6]),(0,[z2,z1240,z3,z4,z5,z9]),(0,[z1,z2,z3,z296,z5,z6]),(0,[z2,z3,z1241,z4,z5,z6])]],
   [[(0,[z15,z2,z3,z290,z4,z6]),(0,[z2,z3,z4,z5,z1242,z6]),(0,[z24,z3,z4,z9,z6,z545]),(0,[z145,z2,z3,z4,z219,z6]),(0,[z1243,z2,z3,z4,z5,z9]),(0,[z1244,z2,z3,z4,z9,z6]),(0,[z2,z1245,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z13,z138])],[(0,[z2,z3,z4,z5,z9,z1246]),(0,[z2,z1247,z3,z5,z9,z6]),(0,[z2,z44,z344,z4,z5,z9]),(0,[z12,z2,z3,z4,z1196,z6]),(0,[z1,z2,z73,z3,z119,z6]),(0,[z2,z3,z4,z1248,z9,z6]),(0,[z2,z1249,z3,z4,z5,z6])],[(0,[z2,z49,z5,z9,z77,z6]),(0,[z61,z3,z10,z243,z9,z6]),(0,[z2,z1250,z3,z4,z5,z6]),(0,[z59,z3,z4,z266,z5,z60]),(0,[z3,z1251,z4,z5,z9,z6])],[(0,[z2,z3,z4,z1150,z9,z6]),(0,[z1,z3,z4,z5,z6,z545]),(0,[z2,z1252,z3,z4,z9,z6])],[],[(0,[z24,z2,z103,z4,z9,z149])],[(0,[z2,z3,z4,z5,z1253,z9]),(0,[z1254,z2,z3,z4,z9,z6]),(0,[z2,z3,z4,z1255,z5,z9])],[(0,[z144,z340,z11,z5,z9,z6]),(0,[z303,z2,z3,z4,z65,z6])],[(0,[z15,z3,z4,z5,z401,z6]),(0,[z1256,z2,z3,z4,z9,z6])],[(0,[z12,z483,z3,z4,z9,z6]),(0,[z2,z3,z4,z113,z137,z9]),(0,[z2,z3,z4,z1257,z9,z6])],[(0,[z2,z3,z4,z5,z1258,z6]),(0,[z2,z3,z4,z5,z1259,z6]),(0,[z12,z2,z47,z3,z164,z6]),(0,[z1,z2,z3,z4,z5,z232]),(0,[z1,z2,z3,z4,z426,z5]),(0,[z2,z3,z52,z9,z170,z6]),(0,[z1260,z2,z3,z4,z9,z6])],[(0,[z24,z2,z336,z3,z9,z6]),(0,[z2,z3,z4,z5,z531,z138]),(0,[z2,z37,z892,z5,z9,z6]),(0,[z2,z3,z4,z19,z6,z25]),(0,[z2,z3,z5,z75,z929,z6])],[(0,[z587,z3,z10,z5,z9,z6]),(0,[z1261,z2,z3,z4,z9,z6]),(0,[z2,z3,z4,z166,z9,z6])],[(0,[z2,z3,z4,z1262,z9,z6]),(0,[z2,z1263,z3,z4,z9,z6]),(0,[z2,z1264,z3,z4,z9,z6])],[(0,[z2,z7,z176,z3,z5,z9]),(0,[z2,z27,z16,z5,z9,z6])],[(0,[z2,z3,z5,z9,z6,z1265]),(0,[z40,z3,z4,z155,z9,z156])]],
   [[(0,[z2,z3,z286,z5,z9,z6]),(0,[z15,z2,z3,z4,z239,z5]),(0,[z2,z3,z74,z754,z9,z6])],[(0,[z2,z371,z3,z4,z9,z6]),(0,[z2,z3,z4,z590,z352,z6]),(0,[z2,z3,z4,z243,z441,z6]),(0,[z12,z2,z3,z4,z239,z9]),(0,[z2,z4,z117,z5,z177,z6])],[(0,[z12,z2,z3,z286,z9,z6]),(0,[z2,z3,z4,z1266,z9,z6]),(0,[z24,z2,z344,z4,z9,z6]),(0,[z2,z3,z4,z5,z1267,z6]),(0,[z2,z3,z4,z9,z6,z1268]),(0,[z24,z2,z3,z4,z6,z25]),(0,[z12,z2,z3,z4,z9,z1269]),(0,[z2,z43,z4,z5,z158,z6])],[(0,[z2,z3,z1270,z4,z5,z6]),(0,[z12,z2,z3,z296,z9,z6])],[(0,[z2,z3,z4,z5,z9,z1271]),(0,[z2,z3,z4,z1272,z9,z6])],[(0,[z191,z2,z3,z4,z9,z175]),(0,[z2,z47,z3,z419,z164,z6])],[(0,[z15,z2,z3,z49,z5,z6]),(0,[z24,z2,z84,z4,z9,z77]),(0,[z2,z37,z216,z5,z9,z6]),(0,[z2,z3,z22,z5,z9,z91])],[],[(0,[z1,z2,z3,z4,z1273,z6])],[],[(0,[z2,z3,z44,z4,z5,z9]),(0,[z2,z3,z4,z5,z1190,z6]),(0,[z2,z3,z4,z5,z1274,z6]),(0,[z2,z3,z4,z5,z6,z1275])],[(0,[z2,z176,z336,z3,z5,z9]),(0,[z24,z2,z135,z4,z9,z6]),(0,[z2,z3,z4,z5,z9,z1276])],[(0,[z2,z3,z4,z1277,z9,z6]),(0,[z1,z2,z3,z4,z31,z6]),(0,[z12,z689,z3,z4,z9,z6]),(0,[z15,z325,z3,z4,z5,z6]),(0,[z15,z458,z3,z4,z5,z6]),(0,[z15,z3,z4,z5,z305,z6]),(0,[z2,z4,z903,z34,z9,z6]),(0,[z2,z33,z4,z903,z9,z6])],[(0,[z2,z3,z85,z528,z9,z6]),(0,[z2,z3,z4,z1278,z9,z6]),(0,[z2,z3,z4,z114,z6,z25])],[(0,[z15,z24,z50,z3,z4,z6]),(0,[z2,z1279,z4,z5,z9,z6]),(0,[z12,z2,z3,z4,z9,z232]),(0,[z2,z3,z4,z5,z1280,z6]),(0,[z1281,z3,z4,z5,z9,z6])],[(0,[z50,z953,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z1282,z6]),(0,[z24,z2,z3,z265,z9,z6]),(0,[z1,z2,z3,z4,z1009,z6]),(0,[z2,z3,z4,z52,z425,z6]),(0,[z2,z3,z4,z246,z5,z9])]],
   [[(0,[z2,z3,z4,z1283,z9,z6])],[(0,[z131,z953,z4,z5,z9,z6]),(0,[z12,z3,z4,z186,z9,z6])],[(0,[z24,z2,z3,z4,z311,z6]),(0,[z2,z3,z4,z5,z849,z6])],[(0,[z2,z384,z3,z290,z4,z6]),(0,[z2,z3,z4,z5,z9,z1284]),(0,[z2,z90,z3,z5,z9,z91])],[(0,[z2,z3,z4,z688,z6,z99])],[(0,[z24,z131,z50,z4,z9,z6]),(0,[z24,z2,z3,z4,z317,z6])],[(0,[z2,z3,z4,z1285,z9,z6]),(0,[z2,z1286,z3,z5,z9,z6]),(0,[z24,z3,z4,z365,z9,z6]),(0,[z59,z2,z3,z296,z5,z9])],[(0,[z2,z3,z4,z117,z155,z6])],[(0,[z24,z2,z3,z4,z117,z6]),(0,[z2,z4,z19,z903,z9,z6])],[(0,[z2,z3,z4,z1287,z5,z6])],[(0,[z12,z2,z3,z4,z178,z6]),(0,[z2,z3,z4,z1273,z9,z6]),(0,[z2,z90,z3,z5,z9,z947])],[(0,[z2,z3,z4,z5,z1288,z6]),(0,[z281,z2,z3,z4,z9,z107]),(0,[z2,z3,z4,z762,z5,z9])],[(0,[z2,z3,z4,z5,z9,z1269]),(0,[z144,z384,z3,z11,z5,z6]),(0,[z24,z2,z3,z22,z9,z6])],[(0,[z2,z3,z4,z5,z6,z1289]),(0,[z24,z2,z3,z4,z148,z9]),(0,[z2,z1290,z3,z4,z9,z6])],[(0,[z2,z3,z4,z5,z1291,z6]),(0,[z2,z389,z4,z5,z9,z6]),(0,[z2,z3,z4,z5,z1292,z6])],[(0,[z2,z3,z4,z1293,z9,z6]),(0,[z413,z2,z3,z4,z261,z6]),(0,[z15,z3,z4,z5,z130,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 513) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 513).take 507) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1020).take 374) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1394)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [513, 507, 374] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 186).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 186).take 164).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 350).take 162).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [186, 164, 162] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_nil pcend)))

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

end PEqualNP.Outside.L_meta_81239

theorem PEqualNP.Outside.L_meta_81239 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3936938152 * 2 ^ 32 + 3903375360) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3936938152 * 2 ^ 32 + 3903375360) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_81239.solve