import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_92085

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
  Nat.testBit (4008241832 * 2 ^ 32 + 4008239104) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x204282d6c870de18#64 ++ 0x0408505ad90e1bc3#64 ++ 0xe8c78fffd8f1fe3b#64 ++ 0x7d18f1fffb1e3fc7#64 : BitVec 256),
   (0x031936314b162ec0#64 ++ 0x206326c62962c5d8#64 ++ 0xf739f631ef1e3fc5#64 ++ 0xfee73ec63de3c7f8#64 : BitVec 256),
   (0x582c583a301b4368#64 ++ 0x8b058b074603686d#64 ++ 0xd83e783e301fc7ff#64 ++ 0xbb07cf07c603f8ff#64 : BitVec 256),
   (0x1d806f403da005b0#64 ++ 0x43b00de807b400b6#64 ++ 0x7fc07fc03fe007ff#64 ++ 0xeff80ff807fc00ff#64 : BitVec 256),
   (0x9ef7800036cdb001#64 ++ 0x13def00006d9b600#64 ++ 0xbfff80003ffff801#64 ++ 0xf7fff00007ffff00#64 : BitVec 256),
   (0xdffffdad80000002#64 ++ 0x1bffffb5b0000000#64 ++ 0xdfffffffc0000001#64 ++ 0xdbfffffff8000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [13, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0211000002042000 0x0042200000408400 0xb73980002f1e3801 0xf6e7300005e3c700

def z1 : W := mkw 0x1d806f403da005b0 0x43b00de807b400b6 0x7fc07fc03fe007ff 0xeff80ff807fc00ff

def z2 : W := mkw 0x204282d6c870de18 0x0408505ad90e1bc3 0xe8c78fffd8f1fe3b 0x7d18f1fffb1e3fc7

def z3 : W := mkw 0x582c583a301b4368 0x8b058b074603686d 0xd83e783e301fc7ff 0xbb07cf07c603f8ff

def z4 : W := mkw 0x9fffb6317fdfbec1 0x33fff6c62ffbf7d8 0xfffff631ffffffc5 0xfffffec63ffffff8

def z5 : W := mkw 0xdffffdad80000002 0x1bffffb5b0000000 0xdfffffffc0000001 0xdbfffffff8000000

def z6 : W := mkw 0x031936314b162ec0 0x206326c62962c5d8 0xf739f631ef1e3fc5 0xfee73ec63de3c7f8

def z7 : W := mkw 0x825380000244b001 0x104a700000489600 0x0001800000003800 0x0000300000000700

def z8 : W := mkw 0x9ef7800036cdb001 0x13def00006d9b600 0xbfff80003ffff801 0xf7fff00007ffff00

def z9 : W := mkw 0x1c80000034800000 0x0390000006900000 0x3fc000003fe00001 0xe7f8000007fc0000

def z10 : W := mkw 0x9ff7ef403fedb5b1 0x53fefde807fdb6b6 0xffffffc03fffffff 0xfffffff807ffffff

def z11 : W := mkw 0x402c103a301b4368 0x880582074603686d 0x803e003e301fc7fe 0x3007c007c603f8ff

def z12 : W := mkw 0xdffffdbf8010420a 0x1bffffb7f0020841 0xdfffffffd011c63b 0xfbfffffffa0238c7

def z13 : W := mkw 0x1824000030090000 0x0304800006012000 0x10380000200e0000 0x820700000401c000

def z14 : W := mkw 0x200002524870de18 0x0400004a490e1bc3 0x2000000018f1fe3a 0x24000000031e3fc7

def z15 : W := mkw 0xbef782527efdfe19 0x17def04a4fdfbfc3 0xbfff80003ffffe3b 0xf7fff00007ffffc7

def z16 : W := mkw 0x1824000030090000 0x0304800006012000 0x983e0000301fc001 0xb307c0000603f800

def z17 : W := mkw 0xc7dbfdad80000002 0x18fb7fb5b0000000 0x47c1ffffc0000000 0x48f83ffff8000000

def z18 : W := mkw 0xdffffdbfb01b436a 0x9bffffb7f603686d 0xdffffffff01fc7ff 0xfbfffffffe03f8ff

def z19 : W := mkw 0xa7d3a7d7c870de1a 0x14fa74faf90e1bc3 0xefc78fffd8f1fe3b 0x7df8f1fffb1e3fc7

def z20 : W := mkw 0x0000001042162a40 0x200000020842c548 0x00000000001e3800 0x000000000003c700

def z21 : W := mkw 0x01006f40092005b0 0x40200de8012400b6 0x40007fc0000007fe 0x08000ff8000000ff

def z22 : W := mkw 0x0000001200104208 0x0000000240020841 0xc806083e1011c63b 0x3900c107c20238c7

def z23 : W := mkw 0x2000024048609c10 0x04000048090c1382 0x2000000008e03800 0x04000000011c0700

def z24 : W := mkw 0x4008583a00124368 0x88010b074002486d 0x4000783e000007fe 0x08000f07c00000ff

def z25 : W := mkw 0x87d3a58586c4b003 0x10fa74b0b0d89600 0x27c187c1cfe03800 0x44f830f839fc0700

def z26 : W := mkw 0xdffffdadb6cdb003 0x1bffffb5b6d9b600 0xfffffffffffff801 0xffffffffffffff00

def z27 : W := mkw 0x0008103140120a40 0x2001020628024148 0x00000031c0000000 0x0000000638000000

def z28 : W := mkw 0x03193421030620c0 0x206326842060c418 0x17387000270e01c4 0x82e70e0004e1c038

def z29 : W := mkw 0x5b3d7e3b7b1f6fe8 0xab67afc76f63edfd 0xff3ffe3fff1fffff 0xffe7ffc7ffe3ffff

def z30 : W := mkw 0x0042808480000000 0x0008501090000000 0xc8c78fffc0000001 0x5918f1fff8000000

def z31 : W := mkw 0xdce6c98c80000002 0x1b9cd93190000000 0x08c609ce00000000 0x0118c139c0000000

def z32 : W := mkw 0x402c583a001b4368 0x88058b074003686d 0xc03e783e001fc7fe 0x1807cf07c003f8ff

def z33 : W := mkw 0x0042800000409000 0x0008500000081200 0xa8c7800018f1f801 0x7518f000031e3f00

def z34 : W := mkw 0x1d806f403da005b0 0x43b00de807b400b6 0x370070003fe007fe 0xa6e00e0007fc00ff

def z35 : W := mkw 0x1d806f507db00fb0 0x43b00dea0fb601f6 0xffc1fff1fff03fff 0xfff83ffe3ffe07ff

def z36 : W := mkw 0x0008102000020040 0x0001020400004008 0x10387000200e01c4 0x82070e000401c038

def z37 : W := mkw 0xdeff90ad80000002 0x1bdff215b0000000 0x9fff803fc0000001 0xd3fff007f8000000

def z38 : W := mkw 0x9ef7808480000000 0x13def01090000000 0xdfff8fffc0000001 0xdbfff1fff8000000

def z39 : W := mkw 0x200002527efdfe19 0x0400004a4fdfbfc3 0x200000003ffffe3a 0x2400000007ffffc7

def z40 : W := mkw 0xbef782d6fefdfe19 0x17def05adfdfbfc3 0xffff8ffffffffe3b 0xfffff1ffffffffc7

def z41 : W := mkw 0xdfbd7d2900000002 0x1bf7afa520000000 0x1738700000000000 0x82e70e0000000000

def z42 : W := mkw 0x000002107fdfbec1 0x200000420ffbf7d8 0x200000003fffffc4 0x2400000007fffff8

def z43 : W := mkw 0x0211000036cdb001 0x0042200006d9b600 0xb73980003ffff801 0xf6e7300007ffff00

def z44 : W := mkw 0x20428096c050da08 0x04085012d80a1b41 0xa8c7803fd8f1f801 0x7518f007fb1e3f00

def z45 : W := mkw 0x786edafef87bdf78 0x8f0ddb5fdf0f7bef 0xf8fffffff8ffffff 0xff1fffffff1fffff

def z46 : W := mkw 0x1c80494034a00130 0x4390092806940026 0x08c009c010e0003a 0x01180138021c0007

def z47 : W := mkw 0x1f997f717fb62ff0 0x63f32fee2ff6c5fe 0xfff9fff1fffe3fff 0xffff3ffe3fffc7ff

def z48 : W := mkw 0x1d806d00358001a0 0x43b00da006b00034 0x17007000270001c4 0x82e00e0004e00038

def z49 : W := mkw 0x5b3d7e397b1f2fe0 0xab67afc72f63e5fc 0xf739f631ef1e3fc5 0xfee73ec63de3c7f8

def z50 : W := mkw 0x41087dad80000002 0x08210fb5b0000000 0x40007fffc0000000 0x08000ffff8000000

def z51 : W := mkw 0x1c8002403da005b0 0x4390004807b400b6 0x3fc000003fe007ff 0xe7f8000007fc00ff

def z52 : W := mkw 0x03193431031622c0 0x206326862062c458 0xd7387030271e07c5 0xbae70e0604e3c0f8

def z53 : W := mkw 0x614affffc870de1a 0x0c295ffff90e1bc3 0xe8c7ffffd8f1fe3b 0x7d18fffffb1e3fc7

def z54 : W := mkw 0x3d806f527df0dfb8 0x47b00dea4fbe1bf7 0x7fc07fc03ff1ffff 0xeff80ff807fe3fff

def z55 : W := mkw 0x0000000030090000 0x0000000006012000 0x00000000301fc000 0x200000000603f800

def z56 : W := mkw 0xc27f90bf801b424a 0x984ff217f0036849 0x803f803fc01fc000 0x1007f007f803f800

def z57 : W := mkw 0x00000012301b4368 0x800000024603686d 0x00000000301fc7fe 0x200000000603f8ff

def z58 : W := mkw 0x87dbb5a580000002 0x10fb76b4b0000000 0xd7f9f7f1c0000001 0xdaff3efe38000000

def z59 : W := mkw 0x86d3800006c4b001 0x10da700000d89600 0x27c180000fe03800 0x44f8300001fc0700

def z60 : W := mkw 0x5cac597a34bb4378 0xcb958b2f4697686f 0xd8fe79fe30ffc7ff 0xbb1fcf3fc61ff8ff

def z61 : W := mkw 0x225b90b7c256fa48 0x244b7216f84adf49 0x803f803fc01ff800 0x1007f007f803ff00

def z62 : W := mkw 0x235bb6f7cb76fed8 0x246b76def96edfdb 0xffffffffffffffff 0xffffffffffffffff

def z63 : W := mkw 0x210836f7c9324ed8 0x242106def92649db 0x40007fffc00007fe 0x08000ffff80000ff

def z64 : W := mkw 0x0008103000120240 0x0001020600024048 0xd0387030201e07c5 0xba070e060403c0f8

def z65 : W := mkw 0x204282c4c8609c10 0x04085058990c1382 0x20c187c1c8e03800 0x441830f8391c0700

def z66 : W := mkw 0x000002104b162ec0 0x200000420962c5d8 0x200000002f1e3fc4 0x2400000005e3c7f8

def z67 : W := mkw 0xdfffffffbdbb47fa 0xdbfffffff7b768ff 0xffffffffffffc7ff 0xfffffffffffff8ff

def z68 : W := mkw 0x582c5828300b0160 0x8b058b050601602c 0xd83e783e200e01c5 0x9b07cf07c401c038

def z69 : W := mkw 0x0319342100000000 0x0063268420000000 0xd739f631c0000001 0xdae73ec638000000

def z70 : W := mkw 0xdfffffbdcb162ec2 0x3bfffff7b962c5d8 0xffffffffef1e3fc5 0xfffffffffde3c7f8

def z71 : W := mkw 0xdef7c80a36cdf129 0x9bdef90146d9be25 0xbfff880e3ffff83b 0xf7fff101c7ffff07

def z72 : W := mkw 0x200002527df0dfb8 0x4400004a4fbe1bf7 0x200000003ff1fffe 0x2400000007fe3fff

def z73 : W := mkw 0x3dc2efd6fdf0dfb8 0x47b85dfadfbe1bf7 0xffc7fffffff1ffff 0xfff8fffffffe3fff

def z74 : W := mkw 0x5dac7f7a3dbb47f8 0xcbb58fef47b768ff 0xfffe7ffe3fffc7ff 0xffffcfffc7fff8ff

def z75 : W := mkw 0x200002d6c8304e18 0x0400005ad90609c3 0x40000fffc000063a 0x080001fff80000c7

def z76 : W := mkw 0xdeffd83a36dff369 0x9bdffb0746dbfe6d 0xfffff83e3fffffff 0xffffff07c7ffffff

def z77 : W := mkw 0x9ed3800036c4b001 0x13da700006d89600 0x3fc180003fe03801 0xe7f8300007fc0700

def z78 : W := mkw 0x5cac583a349b4368 0x8b958b074693686d 0xfffe783e3fffc7ff 0xffffcf07c7fff8ff

def z79 : W := mkw 0x00000240092005b0 0x40000048012400b6 0x00000000000007fe 0x00000000000000ff

def z80 : W := mkw 0x0319363149120ec0 0x206326c6292241d8 0xd739f631c00007c5 0xdae73ec6380000f8

def z81 : W := mkw 0x60085afec8324f78 0x8c010b5fd90649ef 0x40007fffc00007fe 0x08000ffff80000ff

def z82 : W := mkw 0x1d806d00358001a0 0x43b00da006b00034 0x5fc07fc0270001c5 0xcbf80ff804e00038

def z83 : W := mkw 0x058027400da00490 0x40b004e801b40092 0x27c007c00fe00000 0x44f800f801fc0000

def z84 : W := mkw 0x9ce6c94034e99131 0x539cd928069d3226 0x08c609c010e1c03a 0x0118c138021c3807

def z85 : W := mkw 0xbce680c6b4e9d019 0x179cd018d69d3a03 0x08c609ce10e1c03a 0x0118c139c21c3807

def z86 : W := mkw 0x204280d6c070da18 0x0408501ad80e1b43 0x88c789ffd0f1f83a 0x1118f13ffa1e3f07

def z87 : W := mkw 0x5824480a30094128 0x8b04890146012825 0x0806080e1001c03a 0x0100c101c2003807

def z88 : W := mkw 0x0000000000000000 0x0000000000000000 0x28c0000018e00001 0x65180000031c0000

def z89 : W := mkw 0xbff7efd6fffdffb9 0x57fefdfadfffbff7 0xffffffffffffffff 0xffffffffffffffff

def z90 : W := mkw 0x18004812301b4368 0x830009024603686d 0x58007800301fc7ff 0xab000f000603f8ff

def z91 : W := mkw 0x0219103142162a40 0x204322062842c548 0x80398031c01e3800 0x100730063803c700

def z92 : W := mkw 0x0100240000000000 0x0020048000000000 0x5700760000000001 0xcae00ec000000000

def z93 : W := mkw 0x20428096c050da08 0x04085012d80a1b41 0x8007803fc011f800 0x1000f007f8023f00

def z94 : W := mkw 0x8253808580000002 0x104a7010b0000000 0x00018001c0000000 0x0000300038000000

def z95 : W := mkw 0x0000021048100e00 0x00000042090201c0 0xe0018631c8103e01 0x7c0030c6390207c0

def z96 : W := mkw 0x1800480030000120 0x0300090006000024 0x10007000200001c4 0x82000e0004000038

def z97 : W := mkw 0x402c103a001b4248 0x8805820740036849 0x803e003e001fc000 0x1007c007c003f800

def z98 : W := mkw 0x0000021049120ec0 0x20000042092241d8 0x00000000000007c4 0x00000000000000f8

def z99 : W := mkw 0x82778000024db001 0x104ef0000049b600 0x803f8000001ff800 0x1007f0000003ff00

def z100 : W := mkw 0x4008582800000000 0x08010b0500000000 0x4000783e00000000 0x08000f07c0000000

def z101 : W := mkw 0x0000001000100200 0x0000000200020040 0xc000003000100601 0x38000006000200c0

def z102 : W := mkw 0x204a92f6c872de58 0x0409525ed90e5bcb 0xf8fffffff8ffffff 0xff1fffffff1fffff

def z103 : W := mkw 0x0108363149120ec0 0x202106c6292241d8 0x40007631c00007c4 0x08000ec6380000f8

def z104 : W := mkw 0xfffffdbfc050da0a 0x1fffffb7f80a1b41 0xdfffffffc011f801 0xdbfffffff8023f00

def z105 : W := mkw 0x9fb56d00378d21a1 0x53f6ada006f1a434 0x17387000270e01c4 0x82e70e0004e1c038

def z106 : W := mkw 0x031936214b062cc0 0x206326c42960c598 0x3739f601ef0e39c4 0xc6e73ec03de1c738

def z107 : W := mkw 0x582c582800000000 0x0b058b0500000000 0xd83e783e00000001 0x9b07cf07c0000000

def z108 : W := mkw 0x204282d6fefdfe19 0x0408505adfdfbfc3 0xe8c78ffffffffe3b 0x7d18f1ffffffffc7

def z109 : W := mkw 0x204282c6c860dc18 0x04085058d90c1b83 0x28c78fcfd8e1f83a 0x4518f1f9fb1c3f07

def z110 : W := mkw 0xda7fd8ad80000002 0x1b4ffb15b0000000 0xd83ff83fc0000001 0x9b07ff07f8000000

def z111 : W := mkw 0x031126014b042c80 0x206224c029608590 0x27018601cf003800 0x44e030c039e00700

def z112 : W := mkw 0x86d3800006c4b001 0x10da700000d89600 0xb7f980002ffe3801 0xf6ff300005ffc700

def z113 : W := mkw 0xdffffdad82042002 0x1bffffb5b0408400 0xffffffffef1e3801 0xfffffffffde3c700

def z114 : W := mkw 0x204280c68060d018 0x04085018d00c1a03 0xa8c789ce18f1f83b 0x7518f139c31e3f07

def z115 : W := mkw 0xda7fd83a325ff369 0x9b4ffb07464bfe6d 0xd83ff83e301fffff 0xbb07ff07c603ffff

def z116 : W := mkw 0x0319342102042000 0x0063268420408400 0xf739f631ef1e3801 0xfee73ec63de3c700

def z117 : W := mkw 0xc066808c80000002 0x180cd01190000000 0x0006000e00000000 0x0000c001c0000000

def z118 : W := mkw 0x035bb4a580000000 0x006b7694b0000000 0xdfffffffc0000001 0xdbfffffff8000000

def z119 : W := mkw 0x0042800000409000 0x0008500000081200 0x800780000011f800 0x1000f00000023f00

def z120 : W := mkw 0xdfffffed8da00492 0x5bfffffdb1b40092 0xffffffffcfe00001 0xdffffffff9fc0000

def z121 : W := mkw 0x582c5828300b0160 0x8b058b050601602c 0x10387000200e01c4 0x82070e000401c038

def z122 : W := mkw 0x0100260009000480 0x002004c001200090 0x770076002f0007c5 0xeee00ec005e000f8

def z123 : W := mkw 0x021912314b162ec0 0x204322462962c5d8 0xa0398031ef1e3fc4 0x340730063de3c7f8

def z124 : W := mkw 0x0000024008200410 0x0000004801040082 0x68c00fc018e0063b 0x6d1801f8031c00c7

def z125 : W := mkw 0x0319343143162ac0 0x206326862862c558 0x9739f031e71e39c4 0x92e73e063ce3c738

def z126 : W := mkw 0x0000024008200410 0x0000004801040082 0x2000000018e0063a 0x24000000031c00c7

def z127 : W := mkw 0xdeffd9ad80000002 0x1bdffb35b0000000 0x88ff89ffc0000000 0x111ff13ff8000000

def z128 : W := mkw 0xdffffe3b7fdfffe9 0xbbffffc76ffbfffd 0xfffffe3fffffffff 0xffffffc7ffffffff

def z129 : W := mkw 0x0480014004a00010 0x4090002800940002 0x00c001c000e00000 0x00180038001c0000

def z130 : W := mkw 0x031936714b362ed0 0x206326ce2966c5da 0xfff9fff1fffe3fff 0xffff3ffe3fffc7ff

def z131 : W := mkw 0x7deefffefdfbdff8 0xcfbddfffdfbf7bff 0xffffffffffffffff 0xffffffffffffffff

def z132 : W := mkw 0xa27782d6ca7dfe19 0x144ef05ad94fbfc3 0xe8ff8fffd8fffe3b 0x7d1ff1fffb1fffc7

def z133 : W := mkw 0xa7d3a7c5c8609c12 0x14fa74f8b90c1382 0x27c187c1c8e03800 0x44f830f8391c0700

def z134 : W := mkw 0x9ef7800000000000 0x13def00000000000 0x9fff800000000001 0xd3fff00000000000

def z135 : W := mkw 0x5a3d583b721f6b68 0xab47ab076e43ed6d 0xd83ff83ff01fffff 0xbb07ff07fe03ffff

def z136 : W := mkw 0x1d806f400da00490 0x43b00de801b40092 0x7fc07fc00fe00001 0xcff80ff801fc0000

def z137 : W := mkw 0xdde6ed8c80000002 0x1bbcddb190000000 0x5fc67fce00000001 0xcbf8cff9c0000000

def z138 : W := mkw 0x9ef7800036cdb001 0x13def00006d9b600 0x1ffe000037efc000 0x83ffc00006fdf800

def z139 : W := mkw 0x5824481a30194328 0x8b04890346032865 0xc806083e1011c63b 0x3900c107c20238c7

def z140 : W := mkw 0x204282d6c870de18 0x0408505ad90e1bc3 0x48c60fffd0e1c63a 0x0918c1fffa1c38c7

def z141 : W := mkw 0xdffffdad80409002 0x1bffffb5b0081200 0xffffffffd8f1f801 0xfffffffffb1e3f00

def z142 : W := mkw 0x3cc282d6fcf0de18 0x0798505adf9e1bc3 0xffc78ffffff1fe3b 0xfff8f1fffffe3fc7

def z143 : W := mkw 0xc27f90ad824db003 0x184ff215b049b600 0x803f803fc01ff800 0x1007f007f803ff00

def z144 : W := mkw 0x204280d68070d218 0x0408501ad00e1a43 0xc8c609fe10f1c63b 0x3918c13fc21e38c7

def z145 : W := mkw 0x0000000034c99001 0x0000000006993200 0x0000000010e1c000 0x00000000021c3800

def z146 : W := mkw 0x0100258580000002 0x002004b0b0000000 0x000007c1c0000000 0x000000f838000000

def z147 : W := mkw 0x1d806f403fedb5b1 0x43b00de807fdb6b6 0x7fc07fc03fffffff 0xeff80ff807ffffff

def z148 : W := mkw 0x235bb6b7cb56fec8 0x246b76d6f96adfd9 0xf73ff63fef1fffc5 0xfee7fec7fde3fff8

def z149 : W := mkw 0x204282d6fdf0dfb8 0x4408505adfbe1bf7 0xe8c78ffffff1ffff 0x7d18f1fffffe3fff

def z150 : W := mkw 0x1d806f40092005b0 0x43b00de8012400b6 0x5fc07fc0000007ff 0xcbf80ff8000000ff

def z151 : W := mkw 0x582c5a3a781b4f68 0x8b058b474f0369ed 0xf83ffe3ff81fffff 0xff07ffc7ff03ffff

def z152 : W := mkw 0x5824480800000000 0x0b04890100000000 0x0806080e00000000 0x0100c101c0000000

def z153 : W := mkw 0x0580250000000000 0x00b004a000000000 0x07c007c000000000 0x40f800f800000000

def z154 : W := mkw 0x8277800000000000 0x104ef00000000000 0x803f800000000000 0x1007f00000000000

def z155 : W := mkw 0xe27f92ffc870de1a 0x1c4ff25ff90e1bc3 0xe8ff8fffd8f1fe3b 0x7d1ff1fffb1e3fc7

def z156 : W := mkw 0x9eb50000368d2001 0x13d6a00006d1a400 0x17380000270e0000 0x82e7000004e1c000

def z157 : W := mkw 0xdce6c98cb4c99003 0x1b9cd93196993200 0x08c609ce10e1c000 0x0118c139c21c3800

def z158 : W := mkw 0x1f997d2100000000 0x03f32fa420000000 0xdff9fff1c0000001 0xdbff3ffe38000000

def z159 : W := mkw 0x3cc2cbd6fcf0df38 0x4798597adf9e1be7 0xe8c78fffd8f1fe3b 0x7d18f1fffb1e3fc7

def z160 : W := mkw 0x0000020048000c00 0x0000004009000180 0x20018601c8003800 0x440030c039000700

def z161 : W := mkw 0x9ca4000034890001 0x1394800006912000 0x0000000000000000 0x0000000000000000

def z162 : W := mkw 0x235bb6f7c870de18 0x046b76def90e1bc3 0xffffffffd8f1fe3b 0xfffffffffb1e3fc7

def z163 : W := mkw 0xdde6efccbda005b2 0x5bbcddf997b400b6 0x7fc67fce3fe007ff 0xeff8cff9c7fc00ff

def z164 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z165 : W := mkw 0x000002507fb62ff0 0x6000004a0ff6c5fe 0x200000003ffe3ffe 0x2400000007ffc7ff

def z166 : W := mkw 0x204282c68860d418 0x04085058d10c1a83 0x68c60fce18e1c63b 0x6d18c1f9c31c38c7

def z167 : W := mkw 0x200002d6c8304e18 0x0400005ad90609c3 0xe0018fffc8103e3b 0x7c0031fff90207c7

def z168 : W := mkw 0x1c80000034800000 0x0390000006900000 0x1700000027000000 0x82e0000004e00000

def z169 : W := mkw 0xdfffffedbda005b2 0x5bfffffdb7b400b6 0xffffffffffe007ff 0xfffffffffffc00ff

def z170 : W := mkw 0x1da46f403da905b0 0x43b48de807b520b6 0xfffe7fc03fffc7ff 0xffffcff807fff8ff

def z171 : W := mkw 0x031126114b142e80 0x206224c2296285d0 0xe7018631cf103e01 0x7ce030c639e207c0

def z172 : W := mkw 0x18004a403da005b0 0x4300094807b400b6 0x780078003fe007ff 0xaf000f0007fc00ff

def z173 : W := mkw 0x9ef7800036cdb001 0x13def00006d9b600 0x88ff800010fff800 0x111ff000021fff00

def z174 : W := mkw 0x5b3d7c3b331f63e8 0xab67af876663ec7d 0xdf3e783e371fc7ff 0xbbe7cf07c6e3f8ff

def z175 : W := mkw 0x00428294c8100e00 0x00085052990201c0 0xe8c78fffc8103e01 0x7d18f1fff90207c0

def z176 : W := mkw 0x031126000b042480 0x006224c001608490 0xf739f6002f1e3fc5 0xfee73ec005e3c7f8

def z177 : W := mkw 0x582c103a301b4248 0x8b05820746036849 0x983e003e301fc001 0xb307c007c603f800

def z178 : W := mkw 0x000002403da005b0 0x4000004807b400b6 0x200000003fe007fe 0x2400000007fc00ff

def z179 : W := mkw 0xc27f90ad80000002 0x184ff215b0000000 0x803f803fc0000000 0x1007f007f8000000

def z180 : W := mkw 0x9ef7800036cdb001 0x13def00006d9b600 0x37f980002fee3800 0xc6ff300005fdc700

def z181 : W := mkw 0xffffffffc870de1a 0x1ffffffff90e1bc3 0xffffffffd8f1fe3b 0xfffffffffb1e3fc7

def z182 : W := mkw 0x87d3a58580000002 0x10fa74b0b0000000 0x07c187c1c0000000 0x40f830f838000000

def z183 : W := mkw 0x2353a6c5cb64bc90 0x246a74d8b96c9792 0x27c187c1cfe03800 0x44f830f839fc0700

def z184 : W := mkw 0x0319362109000480 0x006326c421200090 0xf739f631ef0007c5 0xfee73ec63de000f8

def z185 : W := mkw 0x586ed8ac80000000 0x0b0ddb1590000000 0xd8ffffffc0000001 0xdb1ffffff8000000

def z186 : W := mkw 0xdffffdad86c4b003 0x1bffffb5b0d89600 0xffffffffcfe03801 0xdffffffff9fc0700

def z187 : W := mkw 0xdca4490800000002 0x1b94892100000000 0x0000000000000000 0x0000000000000000

def z188 : W := mkw 0x9ef7800030090000 0x13def00006012000 0x9fff8000301fc001 0xf3fff0000603f800

def z189 : W := mkw 0x079937714fb62ed0 0x60f326ee29f6c5da 0xf7f9f7f1effe3fc5 0xfeff3efe3dffc7f8

def z190 : W := mkw 0x402c102800000000 0x0805820500000000 0x803e003e00000000 0x1007c007c0000000

def z191 : W := mkw 0x1f997f314b162ec0 0x23f32fe62962c5d8 0xfff9fff1ef1e3fc5 0xffff3ffe3de3c7f8

def z192 : W := mkw 0x4000498c80000002 0x0800093190000000 0x000009ce00000000 0x00000139c0000000

def z193 : W := mkw 0xda7fd8bfb01b436a 0x9b4ffb17f603686d 0xd83ff83ff01fc7ff 0xbb07ff07fe03f8ff

def z194 : W := mkw 0x82778000024db001 0x104ef0000049b600 0xb73f80002f1ff801 0xf6e7f00005e3ff00

def z195 : W := mkw 0x19006e00390005a0 0x03200dc0072000b4 0x7f007e003f0007ff 0xefe00fc007e000ff

def z196 : W := mkw 0x0100261049100e80 0x002004c2092201d0 0xf701f631ef103fc5 0xfee03ec63de207f8

def z197 : W := mkw 0x400810ad80000002 0x08010215b0000000 0x0000003fc0000000 0x00000007f8000000

def z198 : W := mkw 0x0042808480409000 0x0008501090081200 0xe8c78fffd8f1f801 0x7d18f1fffb1e3f00

def z199 : W := mkw 0x204280c68060d018 0x04085018d00c1a03 0x08c609ce10e1c03a 0x0118c139c21c3807

def z200 : W := mkw 0x84c2800004c09001 0x1098500000981200 0x00c0000000e00000 0x00180000001c0000

def z201 : W := mkw 0x43197dad80000002 0x08632fb5b0000000 0xd739ffffc0000001 0xdae73ffff8000000

def z202 : W := mkw 0x414afdad80000002 0x08295fb5b0000000 0xc8c7ffffc0000001 0x5918fffff8000000

def z203 : W := mkw 0x0000020009000480 0x0000004001200090 0x200000002f0007c4 0x2400000005e000f8

def z204 : W := mkw 0x031936314b162ec0 0x206326c62962c5d8 0xc039f631c01e3fc4 0x18073ec63803c7f8

def z205 : W := mkw 0x2000025248304e18 0x0400004a490609c3 0x000000000000063a 0x00000000000000c7

def z206 : W := mkw 0x87dbb6314fd6bec1 0x30fb76c629fad7d8 0xf7f9f631effe3fc5 0xfeff3ec63dffc7f8

def z207 : W := mkw 0x031936314b162ec0 0x206326c62962c5d8 0x373870002f1e3fc4 0xa6e70e0005e3c7f8

def z208 : W := mkw 0x000002104b162ec0 0x200000420962c5d8 0xe0018631ef1e3fc5 0x7c0030c63de3c7f8

def z209 : W := mkw 0xdffffdadb0090002 0x1bffffb5b6012000 0xdffffffff01fc001 0xfbfffffffe03f800

def z210 : W := mkw 0x1d806f403da005b0 0x43b00de807b400b6 0x2fc00fc01fe0003a 0x45f801f803fc0007

def z211 : W := mkw 0x5b3d7c29330f21e0 0xab67af852661e43c 0x17387000270e01c4 0x82e70e0004e1c038

def z212 : W := mkw 0xdfbd7d2900000002 0x1bf7afa520000000 0x5ff87fc000000001 0xcbff0ff800000000

def z213 : W := mkw 0x200000420060d018 0x04000008400c1a03 0x0000000010e1c03a 0x00000000021c3807

def z214 : W := mkw 0x84c2818480000002 0x1098503090000000 0x00c001c000000000 0x0018003800000000

def z215 : W := mkw 0x9ef78084b6cdb001 0x13def01096d9b600 0xffff8ffffffff801 0xfffff1ffffffff00

def z216 : W := mkw 0x41087f7a093247f8 0xc8210fef412648ff 0x40007ffe000007fe 0x08000fffc00000ff

def z217 : W := mkw 0x582c583a301b4368 0x8b058b074603686d 0x10387000301fc7fe 0xa2070e000603f8ff

def z218 : W := mkw 0x43197fbdcb162ec2 0x28632ff7b962c5d8 0xf739ffffef1e3fc5 0xfee73ffffde3c7f8

def z219 : W := mkw 0x0024000000090000 0x0004800000012000 0x803e0000001fc000 0x1007c0000003f800

def z220 : W := mkw 0x0211000002042000 0x0042200000408400 0x80398000001e3800 0x100730000003c700

def z221 : W := mkw 0x200002d6c8304e18 0x0400005ad90609c3 0x68c00fffd8e0063b 0x6d1801fffb1c00c7

def z222 : W := mkw 0xdffffdadb68d2003 0x1bffffb5b6d1a400 0xdfffffffe70e0001 0xdbfffffffce1c000

def z223 : W := mkw 0x0000001200124368 0x800000024002486d 0x00000000000007fe 0x00000000000000ff

def z224 : W := mkw 0x1824000036cdb001 0x0304800006d9b600 0xb83e00003ffff801 0xb707c00007ffff00

def z225 : W := mkw 0x1f997d21378621e0 0x63f32fa426f0c43c 0x17387000270e01c4 0x82e70e0004e1c038

def z226 : W := mkw 0x0219102100000000 0x0043220420000000 0x80398031c0000000 0x1007300638000000

def z227 : W := mkw 0x0008103200124248 0x0001020640024849 0xd83e783e301fc7ff 0xbb07cf07c603f8ff

def z228 : W := mkw 0x423d103b421f6a48 0xa847a2076843ed49 0x803f803fc01ff800 0x1007f007f803ff00

def z229 : W := mkw 0x9ce6800034c99001 0x139cd00006993200 0x08c6000010e1c000 0x0118c000021c3800

def z230 : W := mkw 0x1d806d4034a00130 0x43b00da806940026 0x5fc07fc010e0003b 0xcbf80ff8021c0007

def z231 : W := mkw 0x010026403da005b0 0x402004c807b400b6 0x770076003fe007ff 0xeee00ec007fc00ff

def z232 : W := mkw 0x1d806f403da005b0 0x43b00de807b400b6 0x37c077c02fe001c4 0xc6f80ef805fc0038

def z233 : W := mkw 0x0000000000000000 0x0000000000000000 0xc806083e00000001 0x1900c107c0000000

def z234 : W := mkw 0x86d3800036cdb001 0x10da700006d9b600 0x27c180003ffff800 0x64f8300007ffff00

def z235 : W := mkw 0xdffffdedb4a00132 0x5bffffbdb6940026 0xdfffffffd0e0003b 0xdbfffffffa1c0007

def z236 : W := mkw 0x9ef7800002042000 0x13def00000408400 0xbfff80002f1e3801 0xf7fff00005e3c700

def z237 : W := mkw 0x87d3a58580000002 0x10fa74b0b0000000 0xcfc78fffc0000001 0x59f8f1fff8000000

def z238 : W := mkw 0x592c7dad80000002 0x0b258fb5b0000000 0xd83e7fffc0000001 0x9b07cffff8000000

def z239 : W := mkw 0x214ab6f7c972ded8 0x242956def92e5bdb 0xe8c7ffffd8f1ffff 0x7d18fffffb1e3fff

def z240 : W := mkw 0x058027400da00490 0x40b004e801b40092 0x6fc00fc01fe0063b 0x6df801f803fc00c7

def z241 : W := mkw 0x0042800000000000 0x0008500000000000 0x88c7800000000001 0x5118f00000000000

def z242 : W := mkw 0xdfbd7f693da005b2 0x5bf7afed27b400b6 0x7ff87fc03fe007ff 0xefff0ff807fc00ff

def z243 : W := mkw 0x2142a6d6c970de98 0x042854dad92e1bd3 0xffc7fffffff1ffff 0xfff8fffffffe3fff

def z244 : W := mkw 0x25c2a7c4cde09c90 0x44b854f899bc1392 0x27c187c1cfe03800 0x44f830f839fc0700

def z245 : W := mkw 0xdffffdadb4800002 0x1bffffb5b6900000 0xffffffffffe00001 0xfffffffffffc0000

def z246 : W := mkw 0x0000001040100a00 0x0000000208020140 0x80018031c0103800 0x1000300638020700

def z247 : W := mkw 0x1d806d0000000000 0x03b00da000000000 0x5fc07fc000000001 0xcbf80ff800000000

def z248 : W := mkw 0x031936334b166ec8 0x206326c66962cdd9 0xff3ffe3fff1fffff 0xffe7ffc7ffe3ffff

def z249 : W := mkw 0x0000008480000000 0x0000001090000000 0x40000fffc0000000 0x080001fff8000000

def z250 : W := mkw 0x4024000a00094008 0x8804800140012801 0x0006000e0001c000 0x0000c001c0003800

def z251 : W := mkw 0x1800480000000000 0x0300090000000000 0x5800780000000001 0x8b000f0000000000

def z252 : W := mkw 0x8691000006842001 0x10d2200000d08400 0x0700000007000000 0x00e0000000e00000

def z253 : W := mkw 0x0311240103042080 0x2062248020608410 0x0700000007000000 0x00e0000000e00000

def z254 : W := mkw 0x1824000030090000 0x0304800006012000 0x080600001001c000 0x0100c00002003800

def z255 : W := mkw 0x3dc2efd6c870de18 0x07b85dfad90e1bc3 0xffc7ffffd8f1fe3b 0xfff8fffffb1e3fc7

def z256 : W := mkw 0x204282c4c8609c10 0x04085058990c1382 0xa8c787c1d8f1f801 0x7518f0f83b1e3f00

def z257 : W := mkw 0x058027400da00490 0x40b004e801b40092 0x77c077c02fe007c5 0xeef80ef805fc00f8

def z258 : W := mkw 0x1d887f717db20ff0 0x63b10fee2fb641fe 0x7fc07ff1ffe007ff 0xeff80ffe3ffc00ff

def z259 : W := mkw 0x200002524870de18 0x0400004a490e1bc3 0xe0018631d8f1fe3b 0x7c0030c63b1e3fc7

def z260 : W := mkw 0xdfffffbdc8100e02 0x1bfffff7b90201c0 0xffffffffc8103e01 0xfffffffff90207c0

def z261 : W := mkw 0x786ed8feb07bd378 0x8f0ddb1fd60f7a6f 0xd8fe79fe30ffc7ff 0xbb1fcf3fc61ff8ff

def z262 : W := mkw 0xa6d382d6cef4fe19 0x14da705ad9de9fc3 0xefc78fffdff1fe3b 0x7df8f1fffbfe3fc7

def z263 : W := mkw 0xdfffffad89000482 0x1bfffff5b1200090 0xffffffffef0007c5 0xfffffffffde000f8

def z264 : W := mkw 0x025380000244b000 0x004a700000489600 0xbfff80003ffff801 0xf7fff00007ffff00

def z265 : W := mkw 0x3cc2c9c6b4e0d138 0x47985938d69c1a27 0x08c609ce10e1c03a 0x0118c139c21c3807

def z266 : W := mkw 0xdce6c98eb009412a 0x9b9cd931d6012825 0x08c609ce1001c03a 0x0118c139c2003807

def z267 : W := mkw 0x0100240001000080 0x0020048000200010 0x17007000270001c4 0x82e00e0004e00038

def z268 : W := mkw 0xddeefdad80000002 0x1bbddfb5b0000000 0x48c67fffc0000000 0x0918cffff8000000

def z269 : W := mkw 0x82778000024db001 0x104ef0000049b600 0xa8ff800018fff801 0x751ff000031fff00

def z270 : W := mkw 0xdffffdadb00b0162 0x9bffffb5b601602c 0xdfffffffe00e01c5 0xdbfffffffc01c038

def z271 : W := mkw 0x786edafec870de18 0x0f0ddb5fd90e1bc3 0xf8ffffffd8f1fe3b 0xff1ffffffb1e3fc7

def z272 : W := mkw 0x0000004034a00130 0x4000000806940026 0x0000000010e0003a 0x00000000021c0007

def z273 : W := mkw 0xdfffffbffb1f6fea 0xbbfffff7ff63edfd 0xffffffffff1fffff 0xffffffffffe3ffff

def z274 : W := mkw 0x9fffb42137cfb0c1 0x33fff68426f9f618 0xbffff0003ffff9c5 0xf7fffe0007ffff38

def z275 : W := mkw 0x9eff903036dfb241 0x13dff20606dbf648 0xfffff0303fffffc5 0xfffffe0607fffff8

def z276 : W := mkw 0x01006d0000000000 0x00200da000000000 0x40007fc000000000 0x08000ff800000000

def z277 : W := mkw 0x0100260009000480 0x002004c001200090 0x40007600000007c4 0x08000ec0000000f8

def z278 : W := mkw 0x9ef782403eedb411 0x13def04807ddb682 0xffff8fc03ffffe3b 0xfffff1f807ffffc7

def z279 : W := mkw 0x200000124050da08 0x04000002480a1b41 0x000000000011f800 0x0000000000023f00

def z280 : W := mkw 0xa2778096c25dfa09 0x144ef012d84bbf41 0x803f803fc01ff800 0x1007f007f803ff00

def z281 : W := mkw 0x0000000036cdb001 0x0000000006d9b600 0x200000003ffff800 0x2400000007ffff00

def z282 : W := mkw 0x0042808480000000 0x0008501090000000 0x8007803fc0000000 0x1000f007f8000000

def z283 : W := mkw 0x204282c4c8609c10 0x04085058990c1382 0x68c18fc1d8e03e3b 0x6d1831f83b1c07c7

def z284 : W := mkw 0x837fb6314b5fbec1 0x306ff6c6296bf7d8 0xf73ff631ef1fffc5 0xfee7fec63de3fff8

def z285 : W := mkw 0x9eb5000036cdb001 0x13d6a00006d9b600 0x373800003ffff800 0xa6e7000007ffff00

def z286 : W := mkw 0x0042821048509e00 0x00085042090a13c0 0xe8c78631d8f1fe01 0x7d18f0c63b1e3fc0

def z287 : W := mkw 0x0000001200104208 0x0000000240020841 0x000000001011c63a 0x20000000020238c7

def z288 : W := mkw 0x582c5828300b0160 0x8b058b050601602c 0x983e7000301fc1c5 0xb307ce000603f838

def z289 : W := mkw 0xdce6c98c80000002 0x1b9cd93190000000 0xc8c78fffc0000001 0x5918f1fff8000000

def z290 : W := mkw 0x1d806f403da005b0 0x43b00de807b400b6 0x48c07fc010e007fe 0x09180ff8021c00ff

def z291 : W := mkw 0x1b3d36317b1f2ec0 0x2367a6c62f63e5d8 0xff3ff631ff1fffc5 0xffe7fec63fe3fff8

def z292 : W := mkw 0xdffffdadb4c99003 0x1bffffb5b6993200 0xdfffffffd0e1c001 0xdbfffffffa1c3800

def z293 : W := mkw 0x1c80000036cdb001 0x0390000006d9b600 0x3fc000003ffff801 0xe7f8000007ffff00

def z294 : W := mkw 0x18004a4038200530 0x03000948070400a6 0x78c07fc038e007ff 0xef180ff8071c00ff

def z295 : W := mkw 0x0000000000000000 0x0000000000000000 0xc0018631c0000001 0x580030c638000000

def z296 : W := mkw 0xc7ffb5ad80000002 0x18fff6b5b0000000 0x87ff87ffc0000000 0x50fff0fff8000000

def z297 : W := mkw 0x200002d6c870de18 0x0400005ad90e1bc3 0x60000fffd8f1fe3a 0x2c0001fffb1e3fc7

def z298 : W := mkw 0x582c583a00104208 0x0b058b0740020841 0xd83e783e1011c63b 0xbb07cf07c20238c7

def z299 : W := mkw 0x0000021048100e00 0x00000042090201c0 0x2000000008103e00 0x24000000010207c0

def z300 : W := mkw 0x1800480030000120 0x0300090006000024 0x080008001000003a 0x0100010002000007

def z301 : W := mkw 0x582c582a300b4168 0x8b058b054601682d 0x183e780e300fc1fe 0x8307cf01c601f83f

def z302 : W := mkw 0x9ce6800000000000 0x139cd00000000000 0x08c6000000000000 0x0118c00000000000

def z303 : W := mkw 0x1dc2efc4bda005b0 0x43b85df897b400b6 0xffc7ffffffe007ff 0xfff8fffffffc00ff

def z304 : W := mkw 0xdffffdadb0000122 0x1bffffb5b6000024 0xdffffffff00007ff 0xfbfffffffe0000ff

def z305 : W := mkw 0x021102104a142e00 0x00422042094285c0 0xf7398631ef1e3e01 0xfee730c63de3c7c0

def z306 : W := mkw 0x035bb6b5cb162ec0 0x206b76d6b962c5d8 0xffffffffef1e3fc5 0xfffffffffde3c7f8

def z307 : W := mkw 0x058027403da005b0 0x40b004e807b400b6 0x27c007c03fe007fe 0x64f800f807fc00ff

def z308 : W := mkw 0x9ce6800034c99001 0x139cd00006993200 0x3fc600003fe1c001 0xe7f8c00007fc3800

def z309 : W := mkw 0xdfffffadcb042c82 0x3bfffff5b9608590 0xffffffffcf003801 0xdffffffff9e00700

def z310 : W := mkw 0x21006fd6c9304fb8 0x44200dfad92609f7 0x40007fffc00007fe 0x08000ffff80000ff

def z311 : W := mkw 0x0000000000409000 0x0000000000081200 0x2000000018f1f800 0x24000000031e3f00

def z312 : W := mkw 0x0042808480000000 0x0008501090000000 0x00c187c1c0000000 0x401830f838000000

def z313 : W := mkw 0x86f7800006cdb001 0x10def00000d9b600 0xa7ff80000ffff800 0x54fff00001ffff00

def z314 : W := mkw 0x9ef7800036cdb001 0x13def00006d9b600 0x973f8000271ff800 0x92e7f00004e3ff00

def z315 : W := mkw 0x9fd3ef403fe4b5b1 0x53fa7de807fc96b6 0x7fc1ffc03fe03fff 0xeff83ff807fc07ff

def z316 : W := mkw 0x592c7dbfb01b436a 0x8b258fb7f603686d 0xd83e7ffff01fc7ff 0xbb07cffffe03f8ff

def z317 : W := mkw 0x1d887f703db207f0 0x43b10fee07b640fe 0xfff87ff03ffe07ff 0xffff0ffe07ffc0ff

def z318 : W := mkw 0x0000021248104e08 0x00000042490209c1 0xe8078e3fd811fe3b 0x7d00f1c7fb023fc7

def z319 : W := mkw 0x1c80494034a00130 0x4390092806940026 0x58c079c030e007ff 0xab180f38061c00ff

def z320 : W := mkw 0x00000000358001a0 0x4000000006b00034 0x00000000270001c4 0x0000000004e00038

def z321 : W := mkw 0x0042800000409000 0x0008500000081200 0x20c1800008e03800 0x44183000011c0700

def z322 : W := mkw 0x204282d6c870de18 0x0408505ad90e1bc3 0x20c187c1d8f1fe3a 0x641830f83b1e3fc7

def z323 : W := mkw 0xdfffffedbfedb5b3 0x5bfffffdb7fdb6b6 0xffffffffffffffff 0xffffffffffffffff

def z324 : W := mkw 0x1c80490034800120 0x4390092006900024 0x0000000000000000 0x0000000000000000

def z325 : W := mkw 0x010836314b162ec0 0x202106c62962c5d8 0x60007631ef1e3fc4 0x2c000ec63de3c7f8

def z326 : W := mkw 0x9ce6800034c99001 0x139cd00006993200 0xa8c7800018f1f801 0x7518f000031e3f00

def z327 : W := mkw 0x7866cadef879df38 0x8f0cd95bdf0f3be7 0xe8c78fffd8f1fe3b 0x7d18f1fffb1e3fc7

def z328 : W := mkw 0xa6d382c4cee4bc11 0x14da705899dc9782 0x27c187c1cfe03800 0x44f830f839fc0700

def z329 : W := mkw 0x582c5828300b0160 0x8b058b050601602c 0x58387800300e07ff 0xab070f000601c0ff

def z330 : W := mkw 0x5808583a30124368 0x8b010b074602486d 0x5800783e300007ff 0xab000f07c60000ff

def z331 : W := mkw 0xdffffffdffb62ff2 0x7bffffffbff6c5fe 0xfffffffffffe3fff 0xffffffffffffc7ff

def z332 : W := mkw 0x0042800000409000 0x0008500000081200 0x08c6000010e1c000 0x0118c000021c3800

def z333 : W := mkw 0x0008102000000000 0x0001020400000000 0xd038703000000001 0x9a070e0600000000

def z334 : W := mkw 0x204280c68060d018 0x04085018d00c1a03 0xc8c78fffd0e1c03b 0x5918f1fffa1c3807

def z335 : W := mkw 0x1b197e317b162fe0 0x23632fc62f62c5fc 0xff39fe31ff1e3fff 0xffe73fc63fe3c7ff

def z336 : W := mkw 0x43197e3b4b166fe8 0xa8632fc76962cdfd 0xf739fe3fef1e3fff 0xfee73fc7fde3c7ff

def z337 : W := mkw 0xbfffb6f7fffffed9 0x37fff6deffffffdb 0xffffffffffffffff 0xffffffffffffffff

def z338 : W := mkw 0x200002524b76fed8 0x2400004a496edfdb 0x200000003ffffffe 0x2400000007ffffff

def z339 : W := mkw 0x0000000002042000 0x0000000000408400 0x200000002f1e3800 0x2400000005e3c700

def z340 : W := mkw 0x204282d6c870de18 0x0408505ad90e1bc3 0xa0c787ffc8f1f800 0x5418f0fff91e3f00

def z341 : W := mkw 0xdfbd7d29358001a2 0x5bf7afa526b00034 0x17387000270001c4 0x82e70e0004e00038

def z342 : W := mkw 0x1c8002403ca00410 0x0390004807940082 0x7fc00fc03fe0063b 0xeff801f807fc00c7

def z343 : W := mkw 0x9eff903176dfba41 0x33dff2062edbf748 0xbfff8031fffff801 0xf7fff0063fffff00

def z344 : W := mkw 0x41087d2900000002 0x08210fa520000000 0x0000700000000000 0x00000e0000000000

def z345 : W := mkw 0x204280c480609010 0x04085018900c1202 0x00c001c000e00000 0x00180038001c0000

def z346 : W := mkw 0xdffffdad824db003 0x1bffffb5b049b600 0xdfffffffc01ff801 0xdbfffffff803ff00

def z347 : W := mkw 0xdffffdbf8012436a 0x9bffffb7f002486d 0xdfffffffc00007ff 0xdbfffffff80000ff

def z348 : W := mkw 0x0100264009200490 0x002004c801240092 0x7fc07fc03fe007ff 0xeff80ff807fc00ff

def z349 : W := mkw 0x1f997f317f962fe0 0x63f32fe62ff2c5fc 0xf739f631ef1e3fc5 0xfee73ec63de3c7f8

def z350 : W := mkw 0xffffffffc8304e1a 0x1ffffffff90609c3 0xdfffffffc000063b 0xdbfffffff80000c7

def z351 : W := mkw 0x9fbd3421378f20c1 0x33f7a68426f1e418 0x17387000270e01c4 0x82e70e0004e1c038

def z352 : W := mkw 0x582c583a36dff369 0x8b058b0746dbfe6d 0xf83e783e3fffffff 0xbf07cf07c7ffffff

def z353 : W := mkw 0x0211000002042000 0x0042200000408400 0x17380000270e0000 0x82e7000004e1c000

def z354 : W := mkw 0x0000000034800000 0x0000000006900000 0x200000003fe00000 0x2400000007fc0000

def z355 : W := mkw 0x5da46f4a3da945b8 0xcbb48de947b528b7 0x7fc67fce3fe1c7ff 0xeff8cff9c7fc38ff

def z356 : W := mkw 0x00000012301b4368 0x800000024603686d 0xc806083e301fc7ff 0x3900c107c603f8ff

def z357 : W := mkw 0x0000001236dff369 0x8000000246dbfe6d 0x200000003ffffffe 0x2400000007ffffff

def z358 : W := mkw 0xdfffffbdc9120ec2 0x3bfffff7b92241d8 0xdfffffffc00007c5 0xdbfffffff80000f8

def z359 : W := mkw 0x0480000004800000 0x0090000000900000 0x27c000000fe00000 0x44f8000001fc0000

def z360 : W := mkw 0xc37fb6bdcb162ec2 0x386ff6d7b962c5d8 0xf73ff63fef1e3fc5 0xfee7fec7fde3c7f8

def z361 : W := mkw 0x01006f403da005b0 0x40200de807b400b6 0x60007fc03fe007fe 0x2c000ff807fc00ff

def z362 : W := mkw 0x9fd3efc5bda005b2 0x53fa7df8b7b400b6 0x7fc1ffc1ffe007ff 0xeff83ff83ffc00ff

def z363 : W := mkw 0x0219103142162a40 0x204322062842c548 0xd039f031e01e3fc5 0xba073e063c03c7f8

def z364 : W := mkw 0x0042800036cdb001 0x0008500006d9b600 0xa8c780003ffff801 0x7518f00007ffff00

def z365 : W := mkw 0x592c7e3b791b4fe8 0xab258fc76f2369fd 0xd83e7e3ff01fc7ff 0xbb07cfc7fe03f8ff

def z366 : W := mkw 0x433d363b4b1f6ec8 0xa867a6c76963edd9 0xf73ff63fef1fffc5 0xfee7fec7fde3fff8

def z367 : W := mkw 0x0042824008609410 0x00085048010c1282 0xe8c78fc018f1fe3b 0x7d18f1f8031e3fc7

def z368 : W := mkw 0x592c7f7a393b47f8 0xcb258fef472768ff 0xd83e7ffe301fc7ff 0xbb07cfffc603f8ff

def z369 : W := mkw 0x582c583a001b4248 0x8b058b0740036849 0xd83e783e001fc001 0x9b07cf07c003f800

def z370 : W := mkw 0x0108363149120ec0 0x202106c6292241d8 0xd0387631e01e07c5 0xba070ec63c03c0f8

def z371 : W := mkw 0x0000021048100e00 0x00000042090201c0 0x40000631c0000600 0x080000c6380000c0

def z372 : W := mkw 0xc23d102900000002 0x1847a20520000000 0x0038000000000000 0x0007000000000000

def z373 : W := mkw 0x4000480a00004128 0x8800090140000825 0x0000080e0000003a 0x00000101c0000007

def z374 : W := mkw 0x20428096c050da08 0x04085012d80a1b41 0xc807883fd011fe3b 0x3900f107fa023fc7

def z375 : W := mkw 0x592c7e3a391b47e8 0x8b258fc7472368fd 0xff3e7e3e3f1fc7ff 0xffe7cfc7c7e3f8ff

def z376 : W := mkw 0x582c582830090000 0x0b058b0506012000 0xd83e783e301fc001 0xbb07cf07c603f800

def z377 : W := mkw 0x3d806fd6fdb04fb8 0x47b00dfadfb609f7 0x7fc07fffffe007ff 0xeff80ffffffc00ff

def z378 : W := mkw 0x031936214b042c80 0x206326c429608590 0xf739f631cf003801 0xdee73ec639e00700

def z379 : W := mkw 0x3fdbfff7fff6fff8 0x67fb7ffefffedfff 0xffffffffffffffff 0xffffffffffffffff

def z380 : W := mkw 0x0000000000000000 0x0000000000000000 0x90380000201e0001 0xb20700000403c000

def z381 : W := mkw 0x1800480030000120 0x0300090006000024 0x58007800300007ff 0xab000f00060000ff

def z382 : W := mkw 0x1f916f417fa42db0 0x63f22de82ff485b6 0x7fc1ffc1ffe03fff 0xeff83ff83ffc07ff

def z383 : W := mkw 0x1d806f403da005b0 0x43b00de807b400b6 0x57007fc0270007fe 0x8ae00ff804e000ff

def z384 : W := mkw 0x1e91000036842000 0x03d2200006d08400 0xbff980003ffe3801 0xf7ff300007ffc700

def z385 : W := mkw 0x1d806d0000000000 0x03b00da000000000 0x1700700000000000 0x82e00e0000000000

def z386 : W := mkw 0x9ff7ef403da005b0 0x53fefde807b400b6 0xffffffc03fe007ff 0xfffffff807fc00ff

def z387 : W := mkw 0xdffffdbd80120242 0x1bffffb7b0024048 0xdfffffffe01e07c5 0xfbfffffffc03c0f8

def z388 : W := mkw 0x0108342100000000 0x0021068420000000 0x40007631c0000000 0x08000ec638000000

def z389 : W := mkw 0x582c582a30094128 0x8b058b0546012825 0xd83e783e1001c03b 0x9b07cf07c2003807

def z390 : W := mkw 0x5dac7d3a359b43e8 0xcbb58fa746b3687d 0xdf3e783e371fc7ff 0xbbe7cf07c6e3f8ff

def z391 : W := mkw 0x3dc2efc6bde0d5b8 0x47b85df8d7bc1ab7 0x7fc67fce3fe1c7ff 0xeff8cff9c7fc38ff

def z392 : W := mkw 0x235bb6f5cb76bed0 0x246b76deb96ed7da 0xf7f9f7f1effe3fc5 0xfeff3efe3dffc7f8

def z393 : W := mkw 0xdfbd7d2900000002 0x1bf7afa520000000 0xdf3e783e00000001 0x9be7cf07c0000000

def z394 : W := mkw 0x582c583a00124368 0x8b058b074002486d 0xd83e783e000007ff 0x9b07cf07c00000ff

def z395 : W := mkw 0x225b92f7ca76fe58 0x244b725ef94edfcb 0xe8ff8fffd8fffe3b 0x7d1ff1fffb1fffc7

def z396 : W := mkw 0x225382d6ca74fe18 0x044a705ad94e9fc3 0xffff8ffffffffe3b 0xfffff1ffffffffc7

def z397 : W := mkw 0xc27f90ad80000002 0x184ff215b0000000 0xc8ff8fffc0000001 0x591ff1fff8000000

def z398 : W := mkw 0x9ef78000368d2001 0x13def00006d1a400 0x9fff8000270e0001 0xd3fff00004e1c000

def z399 : W := mkw 0x0000000006c4b001 0x0000000000d89600 0x200000000fe03800 0x0400000001fc0700

def z400 : W := mkw 0x9fffff717fffbff1 0x73ffffee2ffff7fe 0xfffffff1ffffffff 0xfffffffe3fffffff

def z401 : W := mkw 0xdffffdad830620c2 0x3bffffb5b060c418 0xdfffffffe70e01c5 0xdbfffffffce1c038

def z402 : W := mkw 0x1d806f003d8005a0 0x43b00de007b000b4 0x770076002f0007c5 0xeee00ec005e000f8

def z403 : W := mkw 0x01006d00010001a0 0x40200da000200034 0x00007000000001c4 0x00000e0000000038

def z404 : W := mkw 0x9ef7c80036cdb121 0x13def90006d9b624 0xfffff8003fffffff 0xffffff0007ffffff

def z405 : W := mkw 0x8791250100000002 0x10f224a020000000 0x0700000000000000 0x00e0000000000000

def z406 : W := mkw 0x1d806d00358001a0 0x43b00da006b00034 0x5f007800370007ff 0xabe00f0006e000ff

def z407 : W := mkw 0xdfbd7f394b162ec2 0x3bf7afe72962c5d8 0xf739f631ef1e3fc5 0xfee73ec63de3c7f8

def z408 : W := mkw 0x03197f714b362ff0 0x60632fee2966c5fe 0xf739fff1ef1e3fff 0xfee73ffe3de3c7ff

def z409 : W := mkw 0xdffffdadb58001a2 0x5bffffb5b6b00034 0xdfffffffe70001c5 0xdbfffffffce00038

def z410 : W := mkw 0x0042808480000000 0x0008501090000000 0x08c609ce00000000 0x0118c139c0000000

def z411 : W := mkw 0x582c5a3a7b1f6fe8 0xab058b474f63edfd 0xf83e783e3f1fffff 0xbf07cf07c7e3ffff

def z412 : W := mkw 0x9ff7ed0036cdb001 0x13fefda006d9b600 0xffffffc03ffff801 0xfffffff807ffff00

def z413 : W := mkw 0xdffffd2936cdb003 0x1bffffa526d9b600 0xbffff0003ffff801 0xf7fffe0007ffff00

def z414 : W := mkw 0xc37fb4ad80000002 0x186ff695b0000000 0xd73ff63fc0000001 0xdae7fec7f8000000

def z415 : W := mkw 0x1c80494034a00130 0x4390092806940026 0x3fc009c03fe0003b 0xe7f8013807fc0007

def z416 : W := mkw 0x2142efd6c970dfb8 0x44285dfad92e1bf7 0xe8c7ffffd8f1ffff 0x7d18fffffb1e3fff

def z417 : W := mkw 0x5d887dad80000002 0x0bb10fb5b0000000 0x5fc07fffc0000001 0xcbf80ffff8000000

def z418 : W := mkw 0x586ed8beb01b4368 0x8b0ddb17d603686d 0xd8fffffff01fc7ff 0xfb1ffffffe03f8ff

def z419 : W := mkw 0x0000000000000000 0x0000000000000000 0x50007000200007c5 0xaa000e00040000f8

def z420 : W := mkw 0x41087e3b49124fe8 0xa8210fc7692249fd 0x40007e3fc00007fe 0x08000fc7f80000ff

def z421 : W := mkw 0x41087fbdc9120ec2 0x28210ff7b92241d8 0x40007fffc00007c4 0x08000ffff80000f8

def z422 : W := mkw 0x0100274009200490 0x402004e801240092 0x000007c000000000 0x000000f800000000

def z423 : W := mkw 0x03193421030620c0 0x206326842060c418 0xd739f631e70e01c5 0xdae73ec63ce1c038

def z424 : W := mkw 0x402c103a001b4248 0x8805820740036849 0xc83e083e101fc63b 0x3907c107c203f8c7

def z425 : W := mkw 0x9a778000324db001 0x134ef0000649b600 0x983f8000301ff801 0xb307f0000603ff00

def z426 : W := mkw 0xdfbd7dad80000002 0x1bf7afb5b0000000 0x57387fffc0000000 0x8ae70ffff8000000

def z427 : W := mkw 0x9ef7801236ddf209 0x13def00246dbbe41 0xffff883e3ffffe3b 0xfffff107c7ffffc7

def z428 : W := mkw 0x000812304b162ec0 0x200102460962c5d8 0xf03870302f1e3fc5 0xbe070e0605e3c7f8

def z429 : W := mkw 0x0219103002162240 0x004322060042c448 0xf739f0302f1e3fc5 0xfee73e0605e3c7f8

def z430 : W := mkw 0x0000000000000000 0x0000000000000000 0xa001800008103801 0x7400300001020700

def z431 : W := mkw 0xdceed9beb01b436a 0x9b9ddb37d603686d 0xd8fe79fe301fc7ff 0xbb1fcf3fc603f8ff

def z432 : W := mkw 0x01083630091206c0 0x002106c6012240d8 0xf73876302f1e07c5 0xfee70ec605e3c0f8

def z433 : W := mkw 0xdff7ed8d80000002 0x1bfefdb1b0000000 0x0fc78fcfc0000000 0x41f8f1f9f8000000

def z434 : W := mkw 0x9ef782107fdfbec1 0x33def0420ffbf7d8 0xbfff80003fffffc5 0xf7fff00007fffff8

def z435 : W := mkw 0x0000000000000000 0x0000000000000000 0x48c00fc000000001 0x491801f800000000

def z436 : W := mkw 0x031126014b042c80 0x206224c029608590 0xb7398601ef1e3801 0xf6e730c03de3c700

def z437 : W := mkw 0x8066800000499001 0x100cd00000093200 0x000600000001c000 0x0000c00000003800

def z438 : W := mkw 0x9ef7c94036edb131 0x53def92806ddb626 0xbfff89c03ffff83b 0xf7fff13807ffff07

def z439 : W := mkw 0x00000000030620c0 0x200000000060c418 0x00000000270e01c4 0x0000000004e1c038

def z440 : W := mkw 0x604adafec872df78 0x8c095b5fd90e5bef 0xe8c7ffffd8f1ffff 0x7d18fffffb1e3fff

def z441 : W := mkw 0xdffffdbdc2162a42 0x3bffffb7b842c548 0xdfffffffc01e3801 0xdbfffffff803c700

def z442 : W := mkw 0x7b7ffefffb7ffff8 0xaf6fffdfff6fffff 0xffffffffffffffff 0xffffffffffffffff

def z443 : W := mkw 0x9fffb42136cdb001 0x13fff68426d9b600 0xfffff631fffff801 0xfffffec63fffff00

def z444 : W := mkw 0x0000480000000120 0x0000090000000024 0x40007800000007fe 0x08000f00000000ff

def z445 : W := mkw 0xdce6c9ccb4a00132 0x5b9cd93996940026 0x08c609ce10e0003a 0x0118c139c21c0007

def z446 : W := mkw 0x004280120050d208 0x00085002400a1a41 0xe8c7883e18f1fe3b 0x7d18f107c31e3fc7

def z447 : W := mkw 0xdffffdbfb6dff36b 0x9bffffb7f6dbfe6d 0xffffffffffffffff 0xffffffffffffffff

def z448 : W := mkw 0x204282d6cb76fed8 0x2408505ad96edfdb 0xe8c78fffffffffff 0x7d18f1ffffffffff

def z449 : W := mkw 0x031936717fb62ff0 0x606326ce2ff6c5fe 0xf739f631fffe3fff 0xfee73ec63fffc7ff

def z450 : W := mkw 0x582c5a7a3dbb47f8 0xcb058b4f47b768ff 0xf83e783e3fffc7ff 0xbf07cf07c7fff8ff

def z451 : W := mkw 0x386682d6f879de18 0x070cd05adf0f3bc3 0xf8ff8ffff8fffe3b 0xff1ff1ffff1fffc7

def z452 : W := mkw 0x5dac7f683da005b0 0x4bb58fed07b400b6 0xfffe7ffe3fe007ff 0xffffcfffc7fc00ff

def z453 : W := mkw 0x0000025048300e10 0x0000004a090601c2 0xe8c18ff1d8f03e3b 0x7d1831fe3b1e07c7

def z454 : W := mkw 0x1f916f403fa425b0 0x43f22de807f484b6 0xfff9ffc03ffe3fff 0xffff3ff807ffc7ff

def z455 : W := mkw 0xdfbd7d3b301b436a 0x9bf7afa76603686d 0xdf3e783e301fc7ff 0xbbe7cf07c603f8ff

def z456 : W := mkw 0x18240012301b4368 0x830480024603686d 0x983e0000301fc7ff 0xb307c0000603f8ff

def z457 : W := mkw 0x00081032301b4368 0x800102064603686d 0xd0387030301fc7ff 0xba070e060603f8ff

def z458 : W := mkw 0x1800000030000000 0x0300000006000000 0x1800000030000001 0xa300000006000000

def z459 : W := mkw 0x782c5afef83b4f78 0x8f058b5fdf0769ef 0xd83e7ffff01fc7ff 0xbb07cffffe03f8ff

def z460 : W := mkw 0x00000000368d2001 0x0000000006d1a400 0x00000000270e0000 0x0000000004e1c000

def z461 : W := mkw 0x204282c4c8609c10 0x04085058990c1382 0xe8c78fffc8e03801 0x5d18f1fff91c0700

def z462 : W := mkw 0x204280868040d008 0x04085010d0081a01 0x0006000e0001c000 0x0000c001c0003800

def z463 : W := mkw 0x0008103000120240 0x0001020600024048 0x80380030001e0000 0x100700060003c000

def z464 : W := mkw 0xdfbd7d2900000002 0x1bf7afa520000000 0xd739f631c0000001 0xdae73ec638000000

def z465 : W := mkw 0xdef7c98cb6cdb003 0x1bdef93196d9b600 0xbfff89ce3ffff801 0xf7fff139c7ffff00

def z466 : W := mkw 0x0000001200104208 0x0000000240020841 0x8006003e0011c000 0x1000c007c0023800

def z467 : W := mkw 0xdfffffbdffdfbec3 0x3bfffff7bffbf7d8 0xffffffffffffffc5 0xfffffffffffffff8

def z468 : W := mkw 0xfffffdef8060d01a 0x1fffffbdf00c1a03 0xdfffffffd0e1c03b 0xdbfffffffa1c3807

def z469 : W := mkw 0xbce682d6fcf9de19 0x179cd05adf9f3bc3 0xe8c78fffd8f1fe3b 0x7d18f1fffb1e3fc7

def z470 : W := mkw 0x1ca4000034890000 0x0394800006912000 0xbffe00003fffc001 0xf7ffc00007fff800

def z471 : W := mkw 0x1c804b403da005b0 0x4390096807b400b6 0x28c009c03fe007fe 0x2518013807fc00ff

def z472 : W := mkw 0x031126014b042c80 0x206224c029608590 0x7701f601ef003fc5 0xeee03ec03de007f8

def z473 : W := mkw 0x41087fed892005b2 0x48210ffdb12400b6 0x40007fffc00007fe 0x08000ffff80000ff

def z474 : W := mkw 0x1d806f523dbb47f8 0xc3b00dea47b768ff 0x7fc07fc03fffc7ff 0xeff80ff807fff8ff

def z475 : W := mkw 0x9ef7801236dff369 0x93def00246dbfe6d 0xbfff80003fffffff 0xf7fff00007ffffff

def z476 : W := mkw 0x5fbd7f7b7fbf6ff8 0xebf7afef6ff7edff 0xffffffffffffffff 0xffffffffffffffff

def z477 : W := mkw 0x05806f400da005b0 0x40b00de801b400b6 0x67c07fc00fe007fe 0x4cf80ff801fc00ff

def z478 : W := mkw 0x200002d6c8304e18 0x0400005ad90609c3 0xc8060fffd011c63b 0x3900c1fffa0238c7

def z479 : W := mkw 0x9ff7a585b6cdb003 0x13fef4b0b6d9b600 0xbfff87c1fffff801 0xf7fff0f83fffff00

def z480 : W := mkw 0xc37ffdad80000002 0x186fffb5b0000000 0xc03fffffc0000000 0x1807fffff8000000

def z481 : W := mkw 0x1a350000320d2000 0x0346a0000641a400 0xbf3f80003f1ff801 0xf7e7f00007e3ff00

def z482 : W := mkw 0x9ef7800034c99001 0x13def00006993200 0x9fff800010e1c001 0xd3fff000021c3800

def z483 : W := mkw 0x004282c488200410 0x0008505891040082 0xe8c78fffd8e0063b 0x7d18f1fffb1c00c7

def z484 : W := mkw 0x1d806d0034800000 0x03b00da006900000 0x7fc07fc03fe00001 0xeff80ff807fc0000

def z485 : W := mkw 0x582c583a301b4368 0x8b058b074603686d 0x883e083e101fc03a 0x1107c107c203f807

def z486 : W := mkw 0x2353a6d7cb74fe98 0x246a74daf96e9fd3 0xefc78fffdff1fe3b 0x7df8f1fffbfe3fc7

def z487 : W := mkw 0x582c583a301b4368 0x8b058b074603686d 0x4806783e1001c7fe 0x0900cf07c20038ff

def z488 : W := mkw 0x20000096c0104a08 0x04000012d8020941 0x0000003fc0000000 0x00000007f8000000

def z489 : W := mkw 0x0319363148100e00 0x006326c6290201c0 0xf739f631c8103e01 0xfee73ec6390207c0

def z490 : W := mkw 0x1d806d0030000120 0x03b00da006000024 0x5fc07fc0300007ff 0xebf80ff8060000ff

def z491 : W := mkw 0x41087dbf8012436a 0x88210fb7f002486d 0x40007fffc00007fe 0x08000ffff80000ff

def z492 : W := mkw 0xdfbd7d29368d2003 0x1bf7afa526d1a400 0x17387000270e0000 0x82e70e0004e1c000

def z493 : W := mkw 0x786ed8bef05bdb68 0x8f0ddb17de0b7b6d 0xd83ff83ff01fffff 0xbb07ff07fe03ffff

def z494 : W := mkw 0xdeff903a36dff249 0x9bdff20746dbfe49 0xbfff803e3ffff801 0xf7fff007c7ffff00

def z495 : W := mkw 0x0211000142042800 0x2042200028408500 0x00018001c0003800 0x0000300038000700

def z496 : W := mkw 0x031936314b162ec0 0x206326c62962c5d8 0x57387631e70e07c4 0x8ae70ec63ce1c0f8

def z497 : W := mkw 0x0100260149000c80 0x202004c029200190 0x00000601c0000000 0x000000c038000000

def z498 : W := mkw 0x1dc2ed8480000000 0x03b85db090000000 0xdfc7ffffc0000001 0xdbf8fffff8000000

def z499 : W := mkw 0x4008583a00124368 0x88010b074002486d 0xc806783e1011c7ff 0x3900cf07c20238ff

def z500 : W := mkw 0x0311240100000000 0x0062248020000000 0x07018601c0000000 0x40e030c038000000

def z501 : W := mkw 0x582c583a301b4368 0x8b058b074603686d 0x903e703e201fc1c4 0x9207ce07c403f838

def z502 : W := mkw 0x782c5a7a787bdf78 0x8f058b4f4f0f7bef 0xf83e783e38ffffff 0xbf07cf07c71fffff

def z503 : W := mkw 0x1c80480034800120 0x0390090006900024 0x7fc078003fe007ff 0xeff80f0007fc00ff

def z504 : W := mkw 0x86d3800000000000 0x10da700000000000 0x07c1800000000000 0x40f8300000000000

def z505 : W := mkw 0x9fffb6314b162ec0 0x33fff6c62962c5d8 0xfffff631ef1e3fc5 0xfffffec63de3c7f8

def z506 : W := mkw 0x204282524870de18 0x0408504a490e1bc3 0xa8c7800018f1fe3b 0x7518f000031e3fc7

def z507 : W := mkw 0x031936314b162ec0 0x206326c62962c5d8 0xa7398631cf1e3800 0x54e730c639e3c700

def z508 : W := mkw 0x9fd3ed8580000002 0x13fa7db0b0000000 0x5fc1ffc1c0000001 0xcbf83ff838000000

def z509 : W := mkw 0x5824480830090120 0x8b04890106012024 0x0000000000000000 0x0000000000000000

def z510 : W := mkw 0xdfffff7a3ffff7f9 0xdbffffef47fffeff 0xfffffffe3fffffff 0xffffffffc7ffffff

def z511 : W := mkw 0xdeffd82800000000 0x1bdffb0500000000 0xdffff83e00000001 0xdbffff07c0000000

def z512 : W := mkw 0x9ef7800006c4b001 0x13def00000d89600 0xbfff80000fe03801 0xd7fff00001fc0700

def z513 : W := mkw 0x1c80490000000000 0x0390092000000000 0x08c009c000000000 0x0118013800000000

def z514 : W := mkw 0x000002127b1f6fe8 0xa00000424f63edfd 0x200000003f1ffffe 0x2400000007e3ffff

def z515 : W := mkw 0x0000000030000120 0x0000000006000024 0x00000000300007fe 0x20000000060000ff

def z516 : W := mkw 0x20000252787bdf78 0x8400004a4f0f7bef 0x2000000038fffffe 0x24000000071fffff

def z517 : W := mkw 0xe27f90bfc050da0a 0x1c4ff217f80a1b41 0x803f803fc011f800 0x1007f007f8023f00

def z518 : W := mkw 0xdce6c80a34c9d129 0x9b9cd90146993a25 0x08c6080e10e1c03a 0x0118c101c21c3807

def z519 : W := mkw 0xdfbd7d29300b0162 0x9bf7afa52601602c 0x17387000200e01c4 0x82e70e000401c038

def z520 : W := mkw 0x000002403da005b0 0x4000004807b400b6 0x68c00fc03fe007ff 0x6d1801f807fc00ff

def z521 : W := mkw 0x204282d6c870de18 0x0408505ad90e1bc3 0x60c18fffc8e03e3a 0x4c1831fff91c07c7

def z522 : W := mkw 0x3842cad6f870df38 0x0708595adf0e1be7 0xf8c7fffff8f1ffff 0xff18ffffff1e3fff

def z523 : W := mkw 0xbef782d6c870de18 0x17def05ad90e1bc3 0xffff8fffd8f1fe3b 0xfffff1fffb1e3fc7

def z524 : W := mkw 0x0000000200004008 0x0000000040000801 0x0806080e1001c03a 0x0100c101c2003807

def z525 : W := mkw 0x9ff7a6003fcdb481 0x13fef4c007f9b690 0xfffff6003fffffc5 0xfffffec007fffff8

def z526 : W := mkw 0xbef780c6b6edf019 0x17def018d6ddbe03 0xbfff89ce3ffff83b 0xf7fff139c7ffff07

def z527 : W := mkw 0x1f9936317f962ec0 0x23f326c62ff2c5d8 0xfff9f631fffe3fc5 0xffff3ec63fffc7f8

def z528 : W := mkw 0x0000001200104208 0x0000000240020841 0x4000083e0000063a 0x08000107c00000c7

def z529 : W := mkw 0x0319343100120240 0x0063268620024048 0xd739f631e01e07c5 0xfae73ec63c03c0f8

def z530 : W := mkw 0x031936317fdfbec1 0x206326c62ffbf7d8 0xf739f631ffffffc5 0xfee73ec63ffffff8

def z531 : W := mkw 0x9ce6800034c99001 0x139cd00006993200 0x98fe000030ffc001 0xb31fc000061ff800

def z532 : W := mkw 0xdceed9ac80000002 0x1b9ddb3590000000 0xd8fe79fe00000001 0x9b1fcf3fc0000000

def z533 : W := mkw 0x20428084c0409800 0x0408501098081300 0x00018001c0003800 0x0000300038000700

def z534 : W := mkw 0x9ff7ed0000000000 0x13fefda000000000 0xdfffffc000000001 0xdbfffff800000000

def z535 : W := mkw 0x8277800036cdb001 0x104ef00006d9b600 0xa03f80003ffff800 0x3407f00007ffff00

def z536 : W := mkw 0xdffffd2900000002 0x1bffffa520000000 0x9ffff00000000001 0xd3fffe0000000000

def z537 : W := mkw 0x021102104b162ec0 0x204220420962c5d8 0xb73980002f1e3fc5 0xf6e7300005e3c7f8

def z538 : W := mkw 0x035bb6314b56bec0 0x206b76c6296ad7d8 0xfffff631ffffffc5 0xfffffec63ffffff8

def z539 : W := mkw 0xdef7c98c80000002 0x1bdef93190000000 0x9fff89ce00000001 0xd3fff139c0000000

def z540 : W := mkw 0x582c583800120240 0x0b058b0700024048 0xd83e783e201e07c5 0xbb07cf07c403c0f8

def z541 : W := mkw 0x200000c680204018 0x04000018d0040803 0x000009ce0000003a 0x00000139c0000007

def z542 : W := mkw 0x0000024008200410 0x0000004801040082 0x20c007c008e00000 0x441800f8011c0000

def z543 : W := mkw 0x231936734b76fed8 0x246326ce696edfdb 0xf739f631ffffffff 0xfee73ec63fffffff

def z544 : W := mkw 0x1d8027403da00490 0x43b004e807b40092 0x3fc007c03fe00001 0xe7f800f807fc0000

def z545 : W := mkw 0x079127414fa42c90 0x60f224e829f48592 0x27c187c1cfe03800 0x44f830f839fc0700

def z546 : W := mkw 0x86d3800006c4b001 0x10da700000d89600 0xafc780001ff1f801 0x75f8f00003fe3f00

def z547 : W := mkw 0x0000001000120240 0x0000000200024048 0x00000000201e07c4 0x200000000403c0f8

def z548 : W := mkw 0xfeffdafefeffff79 0x9fdffb5fdfdfffef 0xffffffffffffffff 0xffffffffffffffff

def z549 : W := mkw 0xbef782c4feedbc11 0x17def0589fddb782 0xbfff87c1fffff801 0xf7fff0f83fffff00

def z550 : W := mkw 0x827f9031425fba41 0x304ff206284bf748 0x803f8031c01ff800 0x1007f0063803ff00

def z551 : W := mkw 0x9eb5000000000000 0x13d6a00000000000 0x1738000000000000 0x82e7000000000000

def z552 : W := mkw 0x1c80000034800000 0x0390000006900000 0x08c0000010e00000 0x01180000021c0000

def z553 : W := mkw 0xdeffd82836cdb001 0x1bdffb0506d9b600 0xfffff83e3ffff801 0xffffff07c7ffff00

def z554 : W := mkw 0x0000020008000400 0x0000004001000080 0x6000060008000601 0x6c0000c0010000c0

def z555 : W := mkw 0x000002004b042c80 0x2000004009608590 0x200000000f003800 0x0400000001e00700

def z556 : W := mkw 0x01006f40092005b0 0x40200de8012400b6 0x77007fc02f0007ff 0xeee00ff805e000ff

def z557 : W := mkw 0x03193421030620c0 0x206326842060c418 0xb739f0002f1e39c5 0xf6e73e0005e3c738

def z558 : W := mkw 0x1824000000000000 0x0304800000000000 0x983e000000000001 0x9307c00000000000

def z559 : W := mkw 0xffffffffcb76feda 0x3ffffffff96edfdb 0xffffffffffffffff 0xffffffffffffffff

def z560 : W := mkw 0x0211000002042000 0x0042200000408400 0x270180000f003800 0x44e0300001e00700

def z561 : W := mkw 0x87d3a6014fc4bc81 0x30fa74c029f89790 0x27c18601cfe03800 0x44f830c039fc0700

def z562 : W := mkw 0x87d3a7400fe4b491 0x50fa74e801fc9692 0x27c187c00fe03800 0x44f830f801fc0700

def z563 : W := mkw 0x0100260009000480 0x002004c001200090 0x270006000f000000 0x44e000c001e00000

def z564 : W := mkw 0x9fffb42100000000 0x13fff68420000000 0xdffff631c0000001 0xdbfffec638000000

def z565 : W := mkw 0x200002524870de18 0x0400004a490e1bc3 0xe806083e18f1fe3b 0x3d00c107c31e3fc7

def z566 : W := mkw 0x4008583a00124368 0x88010b074002486d 0xd038783e201e07ff 0xba070f07c403c0ff

def z567 : W := mkw 0x582c582830000120 0x0b058b0506000024 0xd83e783e300007ff 0xbb07cf07c60000ff

def z568 : W := mkw 0x582c5a7a383b4778 0x8b058b4f470768ef 0xf8fe7ffe38ffc7ff 0xff1fcfffc71ff8ff

def z569 : W := mkw 0x1824480030090120 0x0304890006012024 0xd83e7800301fc7ff 0xbb07cf000603f8ff

def z570 : W := mkw 0x9eb50000368d2001 0x13d6a00006d1a400 0x9f3e0000371fc001 0xb3e7c00006e3f800

def z571 : W := mkw 0xfffffffffefdfe1b 0x1fffffffffdfbfc3 0xfffffffffffffe3b 0xffffffffffffffc7

def z572 : W := mkw 0xdeffd83a301b4368 0x9bdffb074603686d 0xdffff83e301fc7ff 0xfbffff07c603f8ff

def z573 : W := mkw 0x5d887fedbda005b2 0x4bb10ffdb7b400b6 0x7fc07fffffe007ff 0xeff80ffffffc00ff

def z574 : W := mkw 0x20428296c850de08 0x04085052d90a1bc1 0xe007863fc811fe01 0x7c00f0c7f9023fc0

def z575 : W := mkw 0xdffffdad80000002 0x1bffffb5b0000000 0x1ffe79ce00000000 0x83ffcf39c0000000

def z576 : W := mkw 0x87d3a785cb042c82 0x30fa74f0b9608590 0x27c187c1cf003800 0x44f830f839e00700

def z577 : W := mkw 0xdfffffed88200412 0x1bfffffdb1040082 0xffffffffd8e0063b 0xfffffffffb1c00c7

def z578 : W := mkw 0x01087f7149320ff0 0x60210fee292641fe 0x40007ff1c00007fe 0x08000ffe380000ff

def z579 : W := mkw 0x5dac7d28358b01e0 0xcbb58fa506b1603c 0x17387000270e01c4 0x82e70e0004e1c038

def z580 : W := mkw 0x0108363149120ec0 0x202106c6292241d8 0xe001f631c8103fc5 0x7c003ec6390207f8

def z581 : W := mkw 0x1808583030120360 0x03010b060602406c 0xd8387830301e07ff 0xbb070f060603c0ff

def z582 : W := mkw 0x606e90bec05bda48 0x8c0dd217d80b7b49 0x803f803fc01ff800 0x1007f007f803ff00

def z583 : W := mkw 0x1866800030499000 0x030cd00006093200 0xb8ff800038fff801 0xf71ff000071fff00

def z584 : W := mkw 0xfffffffff87bdf7a 0x9fffffffff0f7bef 0xfffffffff8ffffff 0xffffffffff1fffff

def z585 : W := mkw 0x0000000230094128 0x8000000046012825 0x000000001001c03a 0x0000000002003807

def z586 : W := mkw 0x82350000020d2001 0x1046a0000041a400 0x00380000000e0000 0x000700000001c000

def z587 : W := mkw 0x000002400da00490 0x4000004801b40092 0x200000000fe00000 0x0400000001fc0000

def z588 : W := mkw 0x0000494000200130 0x4000092800040026 0x000009c00000003a 0x0000013800000007

def z589 : W := mkw 0x9ef7800036cdb001 0x13def00006d9b600 0x2fc780001fe1f800 0x45f8f00003fc3f00

def z590 : W := mkw 0x9eb50000368d2001 0x13d6a00006d1a400 0xb73980002f1e3801 0xf6e7300005e3c700

def z591 : W := mkw 0x9ff7a58580000002 0x13fef4b0b0000000 0x9fff87c1c0000001 0xd3fff0f838000000

def z592 : W := mkw 0x1f997f613fa625f0 0x63f32fec27f4c4be 0x7ff87fc03fee07ff 0xefff0ff807fdc0ff

def z593 : W := mkw 0x5b3d7c3b301b4368 0x8b67af876603686d 0xdf3ffe3ff01fc7ff 0xfbe7ffc7fe03f8ff

def z594 : W := mkw 0x402c1028000b0040 0x8805820500016008 0x00380000000e0000 0x000700000001c000

def z595 : W := mkw 0x4008103a00124248 0x8801020740024849 0x0000003e00000000 0x00000007c0000000

def z596 : W := mkw 0x0042809680104208 0x00085012d0020841 0xc8c78fffd011c63b 0x7918f1fffa0238c7

def z597 : W := mkw 0x1d806f0009000480 0x03b00de001200090 0x7fc07fc02f0007c5 0xeff80ff805e000f8

def z598 : W := mkw 0xdeffd82836cfb161 0x9bdffb0506d9f62c 0xbffff0003ffff9c5 0xf7fffe0007ffff38

def z599 : W := mkw 0x031126114b162ec0 0x206224c22962c5d8 0x27018601ef1e3fc4 0x64e030c03de3c7f8

def z600 : W := mkw 0x204282d6c870de18 0x0408505ad90e1bc3 0xc0078fffc011fe3a 0x1800f1fff8023fc7

def z601 : W := mkw 0x7866c8ceb069d138 0x8f0cd919d60d3a27 0x08c609ce10e1c03a 0x0118c139c21c3807

def z602 : W := mkw 0x3dc2efc4fde09db0 0x47b85df89fbc13b6 0x7fc1ffc1ffe03fff 0xeff83ff83ffc07ff

def z603 : W := mkw 0x402c103a001b4248 0x8805820740036849 0xd03e703e201fc7c5 0xba07ce07c403f8f8

def z604 : W := mkw 0x5824480a30094128 0x8b04890146012825 0x983e080e301fc03b 0xb307c101c603f807

def z605 : W := mkw 0x5dac7d2800000000 0x0bb58fa500000000 0xdffe7ffe00000001 0xdbffcfffc0000000

def z606 : W := mkw 0x87d3a7c58da00492 0x50fa74f8b1b40092 0x27c187c1cfe00000 0x44f830f839fc0000

def z607 : W := mkw 0x61087fffc8304e1a 0x0c210ffff90609c3 0x40007fffc000063a 0x08000ffff80000c7

def z608 : W := mkw 0x5824480a30094128 0x8b04890146012825 0x5806780e3001c7ff 0xab00cf01c60038ff

def z609 : W := mkw 0x9ef782107eddbe01 0x13def0420fdbb7c0 0xffff8631fffffe01 0xfffff0c63fffffc0

def z610 : W := mkw 0x9ff7a6017fcdbc81 0x33fef4c02ff9b790 0xbfff8601fffff801 0xf7fff0c03fffff00

def z611 : W := mkw 0x9ff7a7403fedb491 0x53fef4e807fdb692 0xbfff87c03ffff801 0xf7fff0f807ffff00

def z612 : W := mkw 0x0211000000000000 0x0042200000000000 0x9739800000000001 0xd2e7300000000000

def z613 : W := mkw 0x1f997f613da005b0 0x43f32fec27b400b6 0xfff9fff1ffe007ff 0xffff3ffe3ffc00ff

def z614 : W := mkw 0xfce6cbdec870de1a 0x1f9cd97bd90e1bc3 0xe8c78fffd8f1fe3b 0x7d18f1fffb1e3fc7

def z615 : W := mkw 0x0000000000000000 0x0000000000000000 0x880600001011c001 0x3100c00002023800

def z616 : W := mkw 0xdebd583a369f6369 0x9bd7ab0746d3ec6d 0xdf3e783e371fc7ff 0xbbe7cf07c6e3f8ff

def z617 : W := mkw 0xc27f90bdc2162a42 0x384ff217b842c548 0x803f803fc01e3800 0x1007f007f803c700

def z618 : W := mkw 0xdeff90adb6cdb003 0x1bdff215b6d9b600 0xbfff803ffffff801 0xf7fff007ffffff00

def z619 : W := mkw 0x586ed83a305bd368 0x8b0ddb07460b7a6d 0xf8fff83e38ffffff 0xff1fff07c71fffff

def z620 : W := mkw 0x01006f40092005b0 0x40200de8012400b6 0x68c07fc018e007ff 0x6d180ff8031c00ff

def z621 : W := mkw 0x1c80000000000000 0x0390000000000000 0x1fc0000000000001 0xc3f8000000000000

def z622 : W := mkw 0x00000012001b4248 0x8000000240036849 0x00000000001fc000 0x000000000003f800

def z623 : W := mkw 0x204282d4c8709e10 0x0408505a990e13c2 0xe0c187f1c8f03e01 0x7c1830fe391e07c0

def z624 : W := mkw 0x9eb50000368d2001 0x13d6a00006d1a400 0x3ff800003fee0001 0xe7ff000007fdc000

def z625 : W := mkw 0x0000024008200410 0x0000004801040082 0x40000fc00000063a 0x080001f8000000c7

def z626 : W := mkw 0xffffffedc8609c12 0x1ffffffdb90c1382 0xffffffffc8e03801 0xdffffffff91c0700

def z627 : W := mkw 0x20428096c050da08 0x04085012d80a1b41 0xc8c78fffc011f801 0x5918f1fff8023f00

def z628 : W := mkw 0x5b3d7e394b162ec0 0x2b67afc72962c5d8 0xff3ffe3fef1e3fc5 0xffe7ffc7fde3c7f8

def z629 : W := mkw 0x204282d6c870de18 0x0408505ad90e1bc3 0x28c609ce18f1fe3a 0x2518c139c31e3fc7

def z630 : W := mkw 0x00000000024db001 0x000000000049b600 0x00000000001ff800 0x000000000003ff00

def z631 : W := mkw 0x1c804b403ca00530 0x43900968079400a6 0x68c00fc018e0063b 0x6d1801f8031c00c7

def z632 : W := mkw 0x01083421010200c0 0x2021068420204018 0x00007000000001c4 0x00000e0000000038

def z633 : W := mkw 0x582c582800000000 0x0b058b0500000000 0x1038700000000000 0x82070e0000000000

def z634 : W := mkw 0xdffffdafb009412a 0x9bffffb5f6012825 0xdfffffffd001c03b 0xdbfffffffa003807

def z635 : W := mkw 0x5ca4494a34a94138 0xcb94892946952827 0x08c609ce10e1c03a 0x0118c139c21c3807

def z636 : W := mkw 0x200002524870de18 0x0400004a490e1bc3 0x68c00fc018f1fe3b 0x6d1801f8031e3fc7

def z637 : W := mkw 0x1d8026003d800480 0x03b004c007b00090 0x7fc076003fe007c5 0xeff80ec007fc00f8

def z638 : W := mkw 0x200002c4c8200c10 0x0400005899040182 0x000007c1c0000000 0x000000f838000000

def z639 : W := mkw 0xdffffdad80000002 0x1bffffb5b0000000 0x17f9f7c1c0000000 0xc2ff3ef838000000

def z640 : W := mkw 0x5a3d583a321f6368 0x8b47ab074643ec6d 0xff3ff83e3f1fffff 0xffe7ff07c7e3ffff

def z641 : W := mkw 0x9de6ef403de995b1 0x53bcdde807bd32b6 0x7fc67fc03fe1c7ff 0xeff8cff807fc38ff

def z642 : W := mkw 0x9ce6800036cdb001 0x139cd00006d9b600 0x28c600003ffff800 0x2518c00007ffff00

def z643 : W := mkw 0xdffffdad80000002 0x1bffffb5b0000000 0x973ff03fc0000000 0x92e7fe07f8000000

def z644 : W := mkw 0x19006f40392005b0 0x43200de8072400b6 0x58007fc0300007ff 0xab000ff8060000ff

def z645 : W := mkw 0x1d806f523db047b8 0x43b00dea47b608f7 0xffc67ffe3ff1c7ff 0xfff8cfffc7fe38ff

def z646 : W := mkw 0x1824001230194208 0x0304800246032841 0xd83e083e301fc63b 0xbb07c107c603f8c7

def z647 : W := mkw 0x204282d6f87bdf78 0x8408505adf0f7bef 0xe8c78ffff8ffffff 0x7d18f1ffff1fffff

def z648 : W := mkw 0x0219103142162a40 0x204322062842c548 0xb7398031ef1e3801 0xf6e730063de3c700

def z649 : W := mkw 0x031936337b1f6fe8 0xa06326c66f63edfd 0xf739f631ff1fffff 0xfee73ec63fe3ffff

def z650 : W := mkw 0x0008103000120240 0x0001020600024048 0x40007030000007c4 0x08000e06000000f8

def z651 : W := mkw 0x231936f7cb366ed8 0x246326def966cddb 0xf739ffffef1e3fff 0xfee73ffffde3c7ff

def z652 : W := mkw 0x9ef78000024db001 0x13def0000049b600 0x9fff8000001ff801 0xd3fff0000003ff00

def z653 : W := mkw 0x4008583a301b4368 0x88010b074603686d 0x4000783e301fc7fe 0x28000f07c603f8ff

def z654 : W := mkw 0x0000004000200010 0x0000000800040002 0x08c009c010e0003a 0x01180138021c0007

def z655 : W := mkw 0x021912314a162e40 0x204322462942c5c8 0xe0398631c81e3e01 0x7c0730c63903c7c0

def z656 : W := mkw 0xfffffffffdf0dfba 0x5fffffffffbe1bf7 0xfffffffffff1ffff 0xfffffffffffe3fff

def z657 : W := mkw 0x0000025208304618 0x0000004a410608c3 0xe8c60ffe18f1c63b 0x7d18c1ffc31e38c7

def z658 : W := mkw 0x4008582800020160 0x88010b050000402c 0x00007000000001c4 0x00000e0000000038

def z659 : W := mkw 0x9fb56f403fad25b1 0x53f6ade807f5a4b6 0x7ff87fc03fee07ff 0xefff0ff807fdc0ff

def z660 : W := mkw 0x0000000000000000 0x0000000000000000 0x480008001000063b 0x29000100020000c7

def z661 : W := mkw 0x1cc2800034c09000 0x0398500006981200 0xbfc780003ff1f801 0xf7f8f00007fe3f00

def z662 : W := mkw 0xdfffffed892005b2 0x5bfffffdb12400b6 0xdfffffffc00007ff 0xdbfffffff80000ff

def z663 : W := mkw 0x5dac7d3a301b4368 0x8bb58fa74603686d 0xdffe7ffe301fc7ff 0xfbffcfffc603f8ff

def z664 : W := mkw 0x9ef7800034800000 0x13def00006900000 0xbfff80003fe00001 0xf7fff00007fc0000

def z665 : W := mkw 0x9fbd36317f9f2ec1 0x33f7a6c62ff3e5d8 0xf739f631ef1e3fc5 0xfee73ec63de3c7f8

def z666 : W := mkw 0xdebd5828368f2161 0x9bd7ab0506d1e42c 0x17387000270e01c4 0x82e70e0004e1c038

def z667 : W := mkw 0x0008123048120e40 0x00010246090241c8 0xf039f631e81e3fc5 0xfe073ec63d03c7f8

def z668 : W := mkw 0x5b3d7c2900000000 0x0b67af8520000000 0xdf3ffe3fc0000001 0xdbe7ffc7f8000000

def z669 : W := mkw 0x031936210b0624c0 0x206326c42160c498 0x773876002f0e07c5 0xeee70ec005e1c0f8

def z670 : W := mkw 0xfce6c9ce8060d01a 0x1f9cd939d00c1a03 0x08c609ce10e1c03a 0x0118c139c21c3807

def z671 : W := mkw 0x9ef7800000409000 0x13def00000081200 0xbfff800018f1f801 0xf7fff000031e3f00

def z672 : W := mkw 0x87dbb7b5cb162ec2 0x30fb76f6b962c5d8 0xf7f9f7f1ef1e3fc5 0xfeff3efe3de3c7f8

def z673 : W := mkw 0xdceed83a34dbd369 0x9b9ddb07469b7a6d 0xd8fe783e30ffc7ff 0xbb1fcf07c61ff8ff

def z674 : W := mkw 0xdffffdbf801b424a 0x9bffffb7f0036849 0xdfffffffc01fc001 0xdbfffffff803f800

def z675 : W := mkw 0xc27f903a025ff249 0x984ff207404bfe49 0x803f803e001ff800 0x1007f007c003ff00

def z676 : W := mkw 0x25c2a7d6cdf0de98 0x44b854fad9be1bd3 0xefc78fffdff1fe3b 0x7df8f1fffbfe3fc7

def z677 : W := mkw 0x00000000300b0160 0x800000000601602c 0x00000000200e01c4 0x000000000401c038

def z678 : W := mkw 0x9ff7ed0037cdb1a1 0x53fefda006f9b634 0xbffff0003ffff9c5 0xf7fffe0007ffff38

def z679 : W := mkw 0x010026104b162ec0 0x202004c20962c5d8 0x770076002f1e3fc5 0xeee00ec005e3c7f8

def z680 : W := mkw 0x1dc2ef403de095b0 0x43b85de807bc12b6 0xffc7ffc03ff1ffff 0xfff8fff807fe3fff

def z681 : W := mkw 0x1d806d4035a001b0 0x43b00da806b40036 0x1fc079c037e001fe 0x83f80f3806fc003f

def z682 : W := mkw 0x182c1030301b0240 0x0305820606036048 0xd83e7030301fc7c5 0xbb07ce060603f8f8

def z683 : W := mkw 0x1800481230104328 0x0300090246020865 0xd806783e3011c7ff 0xbb00cf07c60238ff

def z684 : W := mkw 0x0108363149120ec0 0x202106c6292241d8 0x77007631ef0007c5 0xeee00ec63de000f8

def z685 : W := mkw 0x1d806f4008200410 0x03b00de801040082 0x7fc07fc018e0063b 0xeff80ff8031c00c7

def z686 : W := mkw 0xdfbd7d29030620c2 0x3bf7afa52060c418 0x17387000270e01c4 0x82e70e0004e1c038

def z687 : W := mkw 0x5824481a301b4368 0x8b0489034603686d 0x0806080e301fc7fe 0x2100c101c603f8ff

def z688 : W := mkw 0xbef78096f6ddfa09 0x17def012dedbbf41 0xbfff803ffffff801 0xf7fff007ffffff00

def z689 : W := mkw 0x5d887f7a3db247f8 0xcbb10fef47b648ff 0x7fc07ffe3fe007ff 0xeff80fffc7fc00ff

def z690 : W := mkw 0x582c5838301b0360 0x8b058b070603606c 0xd0387030201e07c5 0xba070e060403c0f8

def z691 : W := mkw 0x5dac7f683dab05f0 0xcbb58fed07b560be 0x7ff87fc03fee07ff 0xefff0ff807fdc0ff

def z692 : W := mkw 0x204282d6c8304e18 0x0408505ad90609c3 0xc8c78fffc000063b 0x5918f1fff80000c7

def z693 : W := mkw 0x0319342100000000 0x0063268420000000 0x1738700000000000 0x82e70e0000000000

def z694 : W := mkw 0x000002523dbb47f8 0xc000004a47b768ff 0x200000003fffc7fe 0x2400000007fff8ff

def z695 : W := mkw 0x606e92fec87bde58 0x8c0dd25fd90f7bcb 0xe8ff8fffd8fffe3b 0x7d1ff1fffb1fffc7

def z696 : W := mkw 0x204282d6c870de18 0x0408505ad90e1bc3 0xa007803fd8f1fe3a 0x3400f007fb1e3fc7

def z697 : W := mkw 0x031936314b162ec0 0x206326c62962c5d8 0x6701f631cf003fc4 0x4ce03ec639e007f8

def z698 : W := mkw 0x0000000000000000 0x0000000000000000 0x370000002f000001 0xe6e0000005e00000

def z699 : W := mkw 0x0319343142162a40 0x206326862842c548 0xd739f631c01e3801 0xdae73ec63803c700

def z700 : W := mkw 0x1d806d00358001a0 0x43b00da006b00034 0x3fc070003fe001c5 0xe7f80e0007fc0038

def z701 : W := mkw 0x9ef782403fedb5b1 0x53def04807fdb6b6 0xbfff80003fffffff 0xf7fff00007ffffff

def z702 : W := mkw 0x0219102102062040 0x204322042040c408 0x00380000000e0000 0x000700000001c000

def z703 : W := mkw 0x1d806f507fb62ff0 0x63b00dea0ff6c5fe 0x7fc07fc03ffe3fff 0xeff80ff807ffc7ff

def z704 : W := mkw 0x0580250005800080 0x40b004a000b00010 0x0700000007000000 0x00e0000000e00000

def z705 : W := mkw 0x000002403fedb5b1 0x4000004807fdb6b6 0x200000003ffffffe 0x2400000007ffffff

def z706 : W := mkw 0x582c583a301b4368 0x8b058b074603686d 0x5038783e200e07fe 0x8a070f07c401c0ff

def z707 : W := mkw 0x4000498c80000002 0x0800093190000000 0x40000fffc0000000 0x080001fff8000000

def z708 : W := mkw 0xdffffdadb0090002 0x1bffffb5b6012000 0xdfffffffd001c001 0xdbfffffffa003800

def z709 : W := mkw 0xc37ffdad80000002 0x186fffb5b0000000 0xc8ffffffc0000001 0x591ffffff8000000

def z710 : W := mkw 0x410835ad80000002 0x082106b5b0000000 0x000007ffc0000000 0x000000fff8000000

def z711 : W := mkw 0xdffffdad80409002 0x1bffffb5b0081200 0xffffffffc8e03801 0xdffffffff91c0700

def z712 : W := mkw 0x231936734b366ed8 0x246326ce6966cddb 0xf739f631ef1e3fff 0xfee73ec63de3c7ff

def z713 : W := mkw 0x1d806f403da005b0 0x43b00de807b400b6 0xffc1fff1ffe007ff 0xfff83ffe3ffc00ff

def z714 : W := mkw 0x031936714b362ed0 0x206326ce2966c5da 0xf739f631fffe3fff 0xfee73ec63fffc7ff

def z715 : W := mkw 0x0042808480409000 0x0008501090081200 0xc8c78fffd0e1c001 0x5918f1fffa1c3800

def z716 : W := mkw 0x400858ac80000000 0x08010b1590000000 0x40007fffc0000000 0x08000ffff8000000

def z717 : W := mkw 0x0042808480000000 0x0008501090000000 0x40c18fffc0000000 0x481831fff8000000

def z718 : W := mkw 0x05806f400da005b0 0x40b00de801b400b6 0x77c07fc02fe007ff 0xeef80ff805fc00ff

def z719 : W := mkw 0xdffffdad810001a2 0x5bffffb5b0200034 0xdfffffffc00001c5 0xdbfffffff8000038

def z720 : W := mkw 0x582c583a301b4368 0x8b058b074603686d 0x183e780e301fc7fe 0xa307cf01c603f8ff

def z721 : W := mkw 0x204282524870de18 0x0408504a490e1bc3 0xa007800018f1fe3a 0x3400f000031e3fc7

def z722 : W := mkw 0x414afdad80000002 0x08295fb5b0000000 0x40c1ffffc0000000 0x48183ffff8000000

def z723 : W := mkw 0x592c7dadb00b0162 0x8b258fb5b601602c 0x50387fffe00e01c4 0x8a070ffffc01c038

def z724 : W := mkw 0x03193421030620c0 0x206326842060c418 0xf739f631ef1e39c5 0xfee73ec63de3c738

def z725 : W := mkw 0x9ef7800036cdb001 0x13def00006d9b600 0xffff8631fffff801 0xfffff0c63fffff00

def z726 : W := mkw 0x05806f400da005b0 0x40b00de801b400b6 0x6fc07fc01fe007ff 0x6df80ff803fc00ff

def z727 : W := mkw 0x582c583a301b4368 0x8b058b074603686d 0xd03e783e201fc7fe 0x9a07cf07c403f8ff

def z728 : W := mkw 0x1d806f403da005b0 0x43b00de807b400b6 0x77c07fc02fe007fe 0xcef80ff805fc00ff

def z729 : W := mkw 0x9ef7800036cdb001 0x13def00006d9b600 0xffff8fc03ffff801 0xfffff1f807ffff00

def z730 : W := mkw 0x45ac377a0dbb46d8 0xc8b586ef41b768db 0xa7fe07fe0fffc000 0x54ffc0ffc1fff800

def z731 : W := mkw 0xdfbd7d29378d21a3 0x5bf7afa526f1a434 0x17387000270e01c4 0x82e70e0004e1c038

def z732 : W := mkw 0xc6dbd83a06d6f369 0x98db7b0740dade6d 0x67c1f83e0fe03ffe 0x4cf83f07c1fc07ff

def z733 : W := mkw 0x9ef7c90036cdb001 0x13def92006d9b600 0xbfff89c03ffff801 0xf7fff13807ffff00

def z734 : W := mkw 0xdef7c98cb6cdb003 0x1bdef93196d9b600 0xffff8ffffffff801 0xfffff1ffffffff00

def z735 : W := mkw 0xc7dbb5ad80000002 0x18fb76b5b0000000 0x07c187ffc0000000 0x40f830fff8000000

def z736 : W := mkw 0x9ff7a58580000002 0x13fef4b0b0000000 0xdfff8fffc0000001 0xdbfff1fff8000000

def z737 : W := mkw 0x1e99597176b62b70 0x63d32b2e2ed6c56e 0x88f989f1d0fe383a 0x111f313e3a1fc707

def z738 : W := mkw 0xdffffdadb78621e2 0x7bffffb5b6f0c43c 0xdfffffffe70e01c5 0xdbfffffffce1c038

def z739 : W := mkw 0x582c583a701b4b68 0x8b058b074e03696d 0xd83ff83ff01fffff 0xbb07ff07fe03ffff

def z740 : W := mkw 0xa27f90b7c25ffa49 0x344ff216f84bff49 0x803f803fc01ff800 0x1007f007f803ff00

def z741 : W := mkw 0x9ef7800036cdb001 0x13def00006d9b600 0xb7ff80002ffff800 0xd6fff00005ffff00

def z742 : W := mkw 0x596efdad80000002 0x0b2ddfb5b0000000 0xd8ffffffc0000001 0xdb1ffffff8000000

def z743 : W := mkw 0xdffffdadb4800122 0x1bffffb5b6900024 0xffffffffffe007ff 0xfffffffffffc00ff

def z744 : W := mkw 0xdeffd9ad80000002 0x1bdffb35b0000000 0xc8ff8fffc0000001 0x591ff1fff8000000

def z745 : W := mkw 0x5cac583a301b4368 0x8b958b074603686d 0xdffe783e301fc7ff 0xfbffcf07c603f8ff

def z746 : W := mkw 0x9ef7c90036cdb121 0x53def92006d9b624 0xbfff80003ffff801 0xf7fff00007ffff00

def z747 : W := mkw 0x9ef7800036cdb121 0x13def00006d9b624 0xbfff80003fffffff 0xf7fff00007ffffff

def z748 : W := mkw 0x225382524b76fed8 0x244a704a496edfdb 0xbfff80003fffffff 0xf7fff00007ffffff

def z749 : W := mkw 0xdffffdad86842003 0x1bffffb5b0d08400 0xdfffffffc7000001 0xdbfffffff8e00000

def z750 : W := mkw 0xdffffdadb68f2163 0x9bffffb5b6d1e42c 0xdfffffffe70e01c5 0xdbfffffffce1c038

def z751 : W := mkw 0xdffffdadb20d2002 0x1bffffb5b641a400 0xffffffffff1ff801 0xffffffffffe3ff00

def z752 : W := mkw 0x45887dad80000002 0x08b10fb5b0000000 0x47c07fffc0000000 0x48f80ffff8000000

def z753 : W := mkw 0x031936214b062cc0 0x206326c42960c598 0xb739f601ef1e39c5 0xf6e73ec03de3c738

def z754 : W := mkw 0x9ef7800036cdb001 0x13def00006d9b600 0xffff883e3ffff801 0xfffff107c7ffff00

def z755 : W := mkw 0x031936314b162ec0 0x206326c62962c5d8 0x3739f601ef1e3fc4 0xe6e73ec03de3c7f8

def z756 : W := mkw 0x3dc2ed96f5d0dba8 0x47b85db2deba1b75 0x9707f03fe711f9c4 0x92e0fe07fce23f38

def z757 : W := mkw 0x200002527870df38 0x0400004a4f0e1be7 0x2000000038f1fffe 0x24000000071e3fff

def z758 : W := mkw 0xddeefdadb4c99003 0x1bbddfb5b6993200 0x48c67fffd0e1c000 0x0918cffffa1c3800

def z759 : W := mkw 0x9ce68084b4c99001 0x139cd01096993200 0xc8c78fffd0e1c001 0x5918f1fffa1c3800

def z760 : W := mkw 0xdffffdad8244b003 0x1bffffb5b0489600 0xdfffffffc0003801 0xdbfffffff8000700

def z761 : W := mkw 0x2000025248324f78 0x8400004a490649ef 0x00000000000007fe 0x00000000000000ff

def z762 : W := mkw 0x582c583a00124248 0x0b058b0740024849 0xd83e783e301fc7ff 0xbb07cf07c603f8ff

def z763 : W := mkw 0x43197dad82042002 0x08632fb5b0408400 0xf739ffffef1e3801 0xfee73ffffde3c700

def z764 : W := mkw 0x9ef7800036cdb001 0x13def00006d9b600 0x3ffe00003ffff800 0xa7ffc00007ffff00

def z765 : W := mkw 0xbef782527ffffed9 0x37def04a4fffffdb 0xbfff80003fffffff 0xf7fff00007ffffff

def z766 : W := mkw 0xdffffdadb6cdb003 0x1bffffb5b6d9b600 0xdfffffffe71ff801 0xdbfffffffce3ff00

def z767 : W := mkw 0xdffffdadb68d2003 0x1bffffb5b6d1a400 0xffffffffffee0001 0xfffffffffffdc000

def z768 : W := mkw 0x031936334b166ec8 0x206326c66962cdd9 0xf739fe3fef1e3fff 0xfee73fc7fde3c7ff

def z769 : W := mkw 0x782c5a7a787bdf78 0x8f058b4f4f0f7bef 0x3038700038fffffe 0xa6070e00071fffff

def z770 : W := mkw 0x1ed3800036c4b000 0x03da700006d89600 0xbfff80003ffff801 0xf7fff00007ffff00

def z771 : W := mkw 0xddeefdad80000002 0x1bbddfb5b0000000 0x5fc67fffc0000001 0xcbf8cffff8000000

def z772 : W := mkw 0x20000252487bde58 0x8400004a490f7bcb 0x2000000018fffe3a 0x24000000031fffc7

def z773 : W := mkw 0x3c8002527cf0de18 0x0790004a4f9e1bc3 0x3fc000003ff1fe3b 0xe7f8000007fe3fc7

def z774 : W := mkw 0xdffffdadb6842002 0x1bffffb5b6d08400 0xfffffffffffe3801 0xffffffffffffc700

def z775 : W := mkw 0x235bb4e78366f0d8 0x246b769cf06cde1b 0x1ffe79ce37efc1fe 0x83ffcf39c6fdf83f

def z776 : W := mkw 0xbce6c9c6b4e9d139 0x579cd938d69d3a27 0x08c609ce10e1c03a 0x0118c139c21c3807

def z777 : W := mkw 0x9ef78085b6cdb003 0x13def010b6d9b600 0xbfff8001fffff801 0xf7fff0003fffff00

def z778 : W := mkw 0xbeb502d6febd6e19 0x17d6a05adfd7adc3 0x57380fffe70e063a 0x8ae701fffce1c0c7

def z779 : W := mkw 0x9deeb6317ddb9ec1 0x33bdd6c62fbb73d8 0x48c67631d0e1c7c4 0x0918cec63a1c38f8

def z780 : W := mkw 0x0042808480000000 0x0008501090000000 0x80c787ffc0000000 0x5018f0fff8000000

def z781 : W := mkw 0x41087dad80020162 0x88210fb5b000402c 0x40007fffc00001c4 0x08000ffff8000038

def z782 : W := mkw 0xdffffdadb0000122 0x1bffffb5b6000024 0xdfffffffd000003b 0xdbfffffffa000007

def z783 : W := mkw 0x7ce6c9ceb4e9d138 0xcf9cd939d69d3a27 0x08c609ce10e1c03a 0x0118c139c21c3807

def z784 : W := mkw 0x5cac583a349b4368 0x8b958b074693686d 0xdf3e783e371fc7ff 0xbbe7cf07c6e3f8ff

def z785 : W := mkw 0x031936314b162ec0 0x206326c62962c5d8 0xff3ff631ff1fffc5 0xffe7fec63fe3fff8

def z786 : W := mkw 0x87d3a58586c4b003 0x10fa74b0b0d89600 0xefc78fffdff1f801 0x7df8f1fffbfe3f00

def z787 : W := mkw 0x41087dad80000002 0x08210fb5b0000000 0xc001ffffc0000001 0x58003ffff8000000

def z788 : W := mkw 0xdce6cb9ccb162ec2 0x3b9cd9739962c5d8 0x28c609ce2f1e3fc4 0x2518c139c5e3c7f8

def z789 : W := mkw 0xffbd7f7b4870de1a 0x1ff7afef690e1bc3 0x3738700018f1fe3a 0xa6e70e00031e3fc7

def z790 : W := mkw 0x1dc2ed84b58001a0 0x43b85db096b00034 0xdfc7ffffe70001c5 0xdbf8fffffce00038

def z791 : W := mkw 0x5b356e0b7b0d6da8 0xab66adc16f61adb5 0x2f078e0fdf01f83a 0x45e0f1c1fbe03f07

def z792 : W := mkw 0x031126014b042c80 0x206224c029608590 0xf739f601ef1e3fc5 0xfee73ec03de3c7f8

def z793 : W := mkw 0x200002524a74fe18 0x0400004a494e9fc3 0x200000003ffffe3a 0x2400000007ffffc7

def z794 : W := mkw 0x200002524870de18 0x0400004a490e1bc3 0x2000000008f1f800 0x04000000011e3f00

def z795 : W := mkw 0x0219103142162a40 0x204322062842c548 0xf739f031ef1e3fc5 0xfee73e063de3c7f8

def z796 : W := mkw 0x1866808480000000 0x030cd01090000000 0xd8ff8fffc0000001 0xdb1ff1fff8000000

def z797 : W := mkw 0x0042808480000000 0x0008501090000000 0xc8c78fffd011c001 0x7918f1fffa023800

def z798 : W := mkw 0x031936314b162ec0 0x206326c62962c5d8 0xb739f631ef1e39c4 0xd6e73ec63de3c738

def z799 : W := mkw 0xdce6c98eb4c9d12b 0x9b9cd931d6993a25 0x08c609ce10e1c03a 0x0118c139c21c3807

def z800 : W := mkw 0x86d3800006c4b001 0x10da700000d89600 0xbfff80003ffff801 0xf7fff00007ffff00

def z801 : W := mkw 0x1d8026403da00490 0x03b004c807b40092 0x7fc07fc03fe007ff 0xeff80ff807fc00ff

def z802 : W := mkw 0xc37ffdad824db003 0x186fffb5b049b600 0xc03fffffc01ff800 0x1807fffff803ff00

def z803 : W := mkw 0x01006f40092005b0 0x40200de8012400b6 0x00007000000007fe 0x00000e00000000ff

def z804 : W := mkw 0xc27f92edbda005b2 0x584ff25db7b400b6 0xa03f803fffe007fe 0x3407f007fffc00ff

def z805 : W := mkw 0xdffffdad81000082 0x1bffffb5b0200010 0xdfffffffe70001c5 0xdbfffffffce00038

def z806 : W := mkw 0x1d806f403da005b0 0x43b00de807b400b6 0xffc1ffc03ff03fff 0xfff83ff807fe07ff

def z807 : W := mkw 0x9fffb4a5b6cdb001 0x13fff694b6d9b600 0xfffffffffffff801 0xffffffffffffff00

def z808 : W := mkw 0xdef7c80836cdb001 0x1bdef90106d9b600 0xbfff880e3ffff801 0xf7fff101c7ffff00

def z809 : W := mkw 0x0319343143162ac0 0x206326862862c558 0xb739f031ef1e39c5 0xf6e73e063de3c738

def z810 : W := mkw 0x1fdbfda580000000 0x03fb7fb4b0000000 0xdfffffffc0000001 0xdbfffffff8000000

def z811 : W := mkw 0xdef7c90836cdb003 0x1bdef92106d9b600 0xbfff80003ffff801 0xf7fff00007ffff00

def z812 : W := mkw 0xbce682527cf9de19 0x179cd04a4f9f3bc3 0x28c6000018f1fe3a 0x2518c000031e3fc7

def z813 : W := mkw 0xc7ffb5ad86cdb003 0x18fff6b5b0d9b600 0xa7ff87ffcffff800 0x54fff0fff9ffff00

def z814 : W := mkw 0xdfbd7dadb68d2003 0x1bf7afb5b6d1a400 0x57387fffe70e0000 0x8ae70ffffce1c000

def z815 : W := mkw 0x0000025248304e18 0x0000004a490609c3 0xe8c78fffd8f1fe3b 0x7d18f1fffb1e3fc7

def z816 : W := mkw 0xdfffb5ad80000002 0x1bfff6b5b0000000 0x9fff87ffc0000001 0xd3fff0fff8000000

def z817 : W := mkw 0x200002527879de18 0x0400004a4f0f3bc3 0x2000000038fffe3a 0x24000000071fffc7

def z818 : W := mkw 0xdffffdadb6cdb003 0x1bffffb5b6d9b600 0xdfffffffd0fff801 0xdbfffffffa1fff00

def z819 : W := mkw 0x035bb4a58244b000 0x006b7694b0489600 0xfffffffffffff801 0xffffffffffffff00

def z820 : W := mkw 0x204282d6c870de18 0x0408505ad90e1bc3 0xf8ff8ffff8fffe3b 0xff1ff1ffff1fffc7

def z821 : W := mkw 0xdffffdad80000002 0x1bffffb5b0000000 0xffffffffc8103801 0xfffffffff9020700

def z822 : W := mkw 0xdffffdadb6cdb123 0x1bffffb5b6d9b624 0xffffffffffffffff 0xffffffffffffffff

def z823 : W := mkw 0xa6d382524ef4fe19 0x14da704a49de9fc3 0x27c180001ff1fe3a 0x64f8300003fe3fc7

def z824 : W := mkw 0x402c583a001b4368 0x88058b074003686d 0xc83e783e101fc7ff 0x3907cf07c203f8ff

def z825 : W := mkw 0x1d806f403da005b0 0x43b00de807b400b6 0xffc67fc03ff1c7ff 0xfff8cff807fe38ff

def z826 : W := mkw 0xdffffdadb6cfb163 0x9bffffb5b6d9f62c 0xfffffffffffff9c5 0xffffffffffffff38

def z827 : W := mkw 0xdffffdad86c4b003 0x1bffffb5b0d89600 0xffffffffdff1f801 0xfffffffffbfe3f00

def z828 : W := mkw 0xdffffdad80000002 0x1bffffb5b0000000 0xdfffffffe01e0001 0xfbfffffffc03c000

def z829 : W := mkw 0x1d806f403da005b0 0x43b00de807b400b6 0xffc67ffe3fe007ff 0xfff8cfffc7fc00ff

def z830 : W := mkw 0x1d806d0034800120 0x03b00da006900024 0x7fc07fc03fe007ff 0xeff80ff807fc00ff

def z831 : W := mkw 0xc066808c80000002 0x180cd01190000000 0xc8c78fffc0000001 0x5918f1fff8000000

def z832 : W := mkw 0x43197dad830620c2 0x28632fb5b060c418 0x57387fffe70e01c4 0x8ae70ffffce1c038

def z833 : W := mkw 0x200002524b74fe98 0x2400004a496e9fd3 0x200000001ff1fe3a 0x2400000003fe3fc7

def z834 : W := mkw 0xdffffdad800b0042 0x9bffffb5b0016008 0xdfffffffc00e0001 0xdbfffffff801c000

def z835 : W := mkw 0xdffffdad82042002 0x1bffffb5b0408400 0xffffffffcf003801 0xdffffffff9e00700

def z836 : W := mkw 0x9ff7ed84b6cdb001 0x13fefdb096d9b600 0xfffffffffffff801 0xffffffffffffff00

def z837 : W := mkw 0x627f90bfc25ffa48 0xac4ff217f84bff49 0x803f803fc01ff800 0x1007f007f803ff00

def z838 : W := mkw 0xdffffdad86cdb003 0x1bffffb5b0d9b600 0xffffffffcffff801 0xdffffffff9ffff00

def z839 : W := mkw 0x2108367349324ed8 0x242106ce692649db 0x40007631c00007fe 0x08000ec6380000ff

def z840 : W := mkw 0x4008583a00124368 0x88010b074002486d 0xd83e783e301fc7ff 0xbb07cf07c603f8ff

def z841 : W := mkw 0x87d3a597b01b436a 0x90fa74b2f603686d 0x07c187c1f01fc7fe 0x60f830f83e03f8ff

def z842 : W := mkw 0x8377ef400b6db5b1 0x506efde8016db6b6 0xc03fffc0001ffffe 0x1807fff80003ffff

def z843 : W := mkw 0xa7d3a7c5cb64bc92 0x34fa74f8b96c9792 0x27c187c1cfe03800 0x44f830f839fc0700

def z844 : W := mkw 0xdff7ed8d80000002 0x1bfefdb1b0000000 0xcfc78fffc0000001 0x59f8f1fff8000000

def z845 : W := mkw 0x200002527cf0de18 0x0400004a4f9e1bc3 0x200000003ff1fe3a 0x2400000007fe3fc7

def z846 : W := mkw 0x200002527ffffed9 0x2400004a4fffffdb 0x200000003ffffffe 0x2400000007ffffff

def z847 : W := mkw 0x5d887dadb58001a2 0x4bb10fb5b6b00034 0x57007fffe70001c4 0x8ae00ffffce00038

def z848 : W := mkw 0x9eb5000036cdb001 0x13d6a00006d9b600 0xb73980003ffff801 0xf6e7300007ffff00

def z849 : W := mkw 0x582c583a301b4368 0x8b058b074603686d 0xc83e783e101fc7fe 0x1907cf07c203f8ff

def z850 : W := mkw 0x402c103a001b4248 0x8805820740036849 0xd83e783e301fc7ff 0xbb07cf07c603f8ff

def z851 : W := mkw 0x1d806f403da005b0 0x43b00de807b400b6 0x37c077c03fe007fe 0xe6f80ef807fc00ff

def z852 : W := mkw 0x8277800036cdb001 0x104ef00006d9b600 0xb73f80003ffff801 0xf6e7f00007ffff00

def z853 : W := mkw 0xc5cafdad80000002 0x18b95fb5b0000000 0x40c07fffc0000000 0x08180ffff8000000

def z854 : W := mkw 0x200002527db04fb8 0x4400004a4fb609f7 0x200000003fe007fe 0x2400000007fc00ff

def z855 : W := mkw 0x010834a580000000 0x00210694b0000000 0x40007fffc0000000 0x08000ffff8000000

def z856 : W := mkw 0x035bb4a5830620c0 0x206b7694b060c418 0xdfffffffe70e01c5 0xdbfffffffce1c038

def z857 : W := mkw 0x5da46f483da905b0 0xcbb48de907b520b6 0x7fc07fc03fe007ff 0xeff80ff807fc00ff

def z858 : W := mkw 0x87dbb5a580000002 0x10fb76b4b0000000 0xdfffffffc0000001 0xdbfffffff8000000

def z859 : W := mkw 0xdffffdad80000002 0x1bffffb5b0000000 0xdfffffffd000063b 0xfbfffffffa0000c7

def z860 : W := mkw 0xdffffdadb00b0162 0x9bffffb5b601602c 0xdffffffff00e07ff 0xfbfffffffe01c0ff

def z861 : W := mkw 0xdffffdadb6cdb003 0x1bffffb5b6d9b600 0xffffffffefee3801 0xdffffffffdfdc700

def z862 : W := mkw 0xdfbd7d29368f2163 0x9bf7afa526d1e42c 0x17387000270e01c4 0x82e70e0004e1c038

def z863 : W := mkw 0x582c583b701b4b68 0xab058b076e03696d 0xd83e783ff01fc7ff 0xbb07cf07fe03f8ff

def z864 : W := mkw 0x43197dad80000002 0x08632fb5b0000000 0xc039ffffc0000000 0x18073ffff8000000

def z865 : W := mkw 0xdffffdadb58001a2 0x5bffffb5b6b00034 0xffffffffffe001c5 0xfffffffffffc0038

def z866 : W := mkw 0x18668084b0090000 0x030cd01096012000 0xd8ff8ffff01fc001 0xfb1ff1fffe03f800

def z867 : W := mkw 0x200002527b7ffff8 0xa400004a4f6fffff 0x200000003ffffffe 0x2400000007ffffff

def z868 : W := mkw 0x0211000036cdb001 0x0042200006d9b600 0x373800003ffff800 0xa6e7000007ffff00

def z869 : W := mkw 0x204282d6c872de58 0x0408505ad90e5bcb 0xe8c78ffff8ffffff 0x7d18f1ffff1fffff

def z870 : W := mkw 0x59087dadb0000122 0x0b210fb5b6000024 0x58007ffff00007ff 0xab000ffffe0000ff

def z871 : W := mkw 0xdffffdadb78d21a3 0x5bffffb5b6f1a434 0xdfffffffe70e01c5 0xdbfffffffce1c038

def z872 : W := mkw 0x0100258580000002 0x002004b0b0000000 0x40000fffc0000000 0x080001fff8000000

def z873 : W := mkw 0x021100000244b000 0x0042200000489600 0xb73980003ffff801 0xf6e7300007ffff00

def z874 : W := mkw 0x1d806f403da905b0 0x43b00de807b520b6 0x7fc07fc03fffc7ff 0xeff80ff807fff8ff

def z875 : W := mkw 0x61087effc9324ff8 0xac210fdff92649ff 0x40007fffc00007fe 0x08000ffff80000ff

def z876 : W := mkw 0xdda46f483da005b2 0x5bb48de907b400b6 0x7fc07fc03fe007ff 0xeff80ff807fc00ff

def z877 : W := mkw 0x200002524872df78 0x8400004a490e5bef 0x2000000018f1fffe 0x24000000031e3fff

def z878 : W := mkw 0x582c582830090120 0x0b058b0506012024 0xd83e783e301fc7ff 0xbb07cf07c603f8ff

def z879 : W := mkw 0xdffffdad80409002 0x1bffffb5b0081200 0xdfffffffd0e1c001 0xdbfffffffa1c3800

def z880 : W := mkw 0xdffffdad80000002 0x1bffffb5b0000000 0x4fc7ffffc0000000 0x49f8fffff8000000

def z881 : W := mkw 0x582c582a300b4168 0x8b058b054601682d 0x583e780e300fc7ff 0xab07cf01c601f8ff

def z882 : W := mkw 0x582c583a301b4368 0x8b058b074603686d 0x583e783e300fc7fe 0x8b07cf07c601f8ff

def z883 : W := mkw 0x5dcafdad80000002 0x0bb95fb5b0000000 0xdfc7ffffc0000001 0xdbf8fffff8000000

def z884 : W := mkw 0x87d3a58580000002 0x10fa74b0b0000000 0x87c787ffc0000000 0x50f8f0fff8000000

def z885 : W := mkw 0xdffffdad80000002 0x1bffffb5b0000000 0x57f9ffffc0000000 0xcaff3ffff8000000

def z886 : W := mkw 0x9ef7800036cdb001 0x13def00006d9b600 0xb73f80003ffff800 0xb6e7f00007ffff00

def z887 : W := mkw 0x200002524870de18 0x0400004a490e1bc3 0x2000000008e03e3a 0x04000000011c07c7

def z888 : W := mkw 0xdce6c98c80000002 0x1b9cd93190000000 0x48c60fffc0000000 0x0918c1fff8000000

def z889 : W := mkw 0x82778084824db001 0x104ef0109049b600 0x803f803fc01ff800 0x1007f007f803ff00

def z890 : W := mkw 0x0319343102162240 0x006326862042c448 0xf739f631ef1e3fc5 0xfee73ec63de3c7f8

def z891 : W := mkw 0x86f7800006cdb001 0x10def00000d9b600 0xb7ff80002ffff801 0xf6fff00005ffff00

def z892 : W := mkw 0x582c583a301b4368 0x8b058b074603686d 0xd8fe7ffe301fc7ff 0xfb1fcfffc603f8ff

def z893 : W := mkw 0x204280d6c070da18 0x0408501ad80e1b43 0xc8c78fffd0f1f83b 0x5918f1fffa1e3f07

def z894 : W := mkw 0x031936334b166ec8 0x206326c66962cdd9 0xf739f631ff1fffff 0xfee73ec63fe3ffff

def z895 : W := mkw 0x9eb5000036cdb001 0x13d6a00006d9b600 0x3ff800003ffff801 0xe7ff000007ffff00

def z896 : W := mkw 0x204282d6c870de18 0x0408505ad90e1bc3 0xf8c7fffff8f1ffff 0xff18ffffff1e3fff

def z897 : W := mkw 0xdeff90adb6cdb003 0x1bdff215b6d9b600 0xffff8ffffffff801 0xfffff1ffffffff00

def z898 : W := mkw 0x0042808480409000 0x0008501090081200 0xe8c78fffc8e03801 0x5d18f1fff91c0700

def z899 : W := mkw 0x9ef7800036cdb001 0x13def00006d9b600 0xfffff0003fffffc5 0xfffffe0007fffff8

def z900 : W := mkw 0x402c583a301b4368 0x88058b074603686d 0xc03e783e301fc7fe 0x3807cf07c603f8ff

def z901 : W := mkw 0xdffffdad80000002 0x1bffffb5b0000000 0x97fff7ffc0000000 0xd2fffefff8000000

def z902 : W := mkw 0xdffffdadb6c4b003 0x1bffffb5b6d89600 0xffffffffffe03801 0xfffffffffffc0700

def z903 : W := mkw 0x414afdad80409002 0x08295fb5b0081200 0xe8c7ffffd8f1f801 0x7d18fffffb1e3f00

def z904 : W := mkw 0x1824000030090000 0x0304800006012000 0xd83e083e301fc001 0xbb07c107c603f800

def z905 : W := mkw 0x592c7dadb0090002 0x0b258fb5b6012000 0xd83e7ffff01fc001 0xbb07cffffe03f800

def z906 : W := mkw 0x9da46f403da905b1 0x53b48de807b520b6 0x7fc07fc03fe007ff 0xeff80ff807fc00ff

def z907 : W := mkw 0x82778084824db001 0x104ef0109049b600 0xc8ff8fffc01ff801 0x591ff1fff803ff00

def z908 : W := mkw 0xdffffdad8244b002 0x1bffffb5b0489600 0xfffffffffffff801 0xffffffffffffff00

def z909 : W := mkw 0x404a90ad80000002 0x08095215b0000000 0xc8c78fffc0000001 0x5918f1fff8000000

def z910 : W := mkw 0x0000008480000000 0x0000001090000000 0xc0018fffc0000001 0x580031fff8000000

def z911 : W := mkw 0x031936210b042480 0x006326c421608490 0xf739f631ef1e3fc5 0xfee73ec63de3c7f8

def z912 : W := mkw 0x5cac593a349b4368 0xcb958b274693686d 0xd83e783e301fc7ff 0xbb07cf07c603f8ff

def z913 : W := mkw 0x0042808480000000 0x0008501090000000 0x48c60fffc0000000 0x0918c1fff8000000

def z914 : W := mkw 0xc7ffb5ad80000002 0x18fff6b5b0000000 0xcfff8fffc0000001 0x59fff1fff8000000

def z915 : W := mkw 0x1ca4000036cdb001 0x0394800006d9b600 0xbffe00003ffff801 0xf7ffc00007ffff00

def z916 : W := mkw 0x031936314b162ec0 0x206326c62962c5d8 0xfff9fff1ef1e3fc5 0xffff3ffe3de3c7f8

def z917 : W := mkw 0x41087dadb6cdb003 0x08210fb5b6d9b600 0x60007ffffffff800 0x2c000fffffffff00

def z918 : W := mkw 0x0319343143162ac0 0x206326862862c558 0xd739f631e71e39c5 0xdae73ec63ce3c738

def z919 : W := mkw 0xfce6c8ceb4e9d139 0x9f9cd919d69d3a27 0x08c609ce10e1c03a 0x0118c139c21c3807

def z920 : W := mkw 0xa7d3a6c5cfe4bc91 0x34fa74d8b9fc9792 0x27c187c1cfe03800 0x44f830f839fc0700

def z921 : W := mkw 0xc27f90ad824db003 0x184ff215b049b600 0xe8ff8fffd8fff801 0x7d1ff1fffb1fff00

def z922 : W := mkw 0x200002524870de18 0x0400004a490e1bc3 0x28c0000018f1fe3b 0x65180000031e3fc7

def z923 : W := mkw 0x582c583a301b4368 0x8b058b074603686d 0xf83ff83e381fffff 0xff07ff07c703ffff

def z924 : W := mkw 0xdffffdad810200c2 0x3bffffb5b0204018 0xdfffffffc00001c5 0xdbfffffff8000038

def z925 : W := mkw 0x86d3808486c4b001 0x10da701090d89600 0xefc78fffcfe03801 0x5df8f1fff9fc0700

def z926 : W := mkw 0x204282c6c860dc18 0x04085058d90c1b83 0xe8c78fffd8e1f83b 0x5d18f1fffb1c3f07

def z927 : W := mkw 0x41087dad810001a2 0x48210fb5b0200034 0x40007fffc00001c4 0x08000ffff8000038

def z928 : W := mkw 0x1eb50000368d2000 0x03d6a00006d1a400 0xbfff80003ffff801 0xf7fff00007ffff00

def z929 : W := mkw 0xdffffdadb4890003 0x1bffffb5b6912000 0xdfffffffc0000001 0xdbfffffff8000000

def z930 : W := mkw 0x41087dad810200c2 0x28210fb5b0204018 0x40007fffc00001c4 0x08000ffff8000038

def z931 : W := mkw 0xddeefdad80000002 0x1bbddfb5b0000000 0xd8fe7fffc0000001 0x9b1fcffff8000000

def z932 : W := mkw 0x1da46f403da005b0 0x43b48de807b400b6 0xfffe7fc03fe007ff 0xffffcff807fc00ff

def z933 : W := mkw 0x592c7dad80000002 0x0b258fb5b0000000 0x50387fffc0000000 0x8a070ffff8000000

def z934 : W := mkw 0xdce6c9ccb4e99133 0x5b9cd939969d3226 0x08c609ce10e1c03a 0x0118c139c21c3807

def z935 : W := mkw 0x1d806f407da00db0 0x43b00de80fb401b6 0x7fc1ffc1ffe03fff 0xeff83ff83ffc07ff

def z936 : W := mkw 0x1824481230194328 0x0304890246032865 0xd83e783e301fc7ff 0xbb07cf07c603f8ff

def z937 : W := mkw 0x9ef7800036cdb001 0x13def00006d9b600 0xafff80001ffff800 0x55fff00003ffff00

def z938 : W := mkw 0xdffffdadb7cdb1a3 0x5bffffb5b6f9b634 0xfffffffffffff9c5 0xffffffffffffff38

def z939 : W := mkw 0xdffffdad80090002 0x1bffffb5b0012000 0xdfffffffc01fc001 0xdbfffffff803f800

def z940 : W := mkw 0x031936314b162ec0 0x206326c62962c5d8 0xff3ffe3fef1e3fc5 0xffe7ffc7fde3c7f8

def z941 : W := mkw 0x031936214b062cc0 0x206326c42960c598 0xf739f631ef0e39c5 0xdee73ec63de1c738

def z942 : W := mkw 0x1d806f403da005b0 0x43b00de807b400b6 0x3fc079c03fe007fe 0xa7f80f3807fc00ff

def z943 : W := mkw 0x786edaecf86b9d70 0x8f0ddb5d9f0d73ae 0x30f9f7c1e8ee39c4 0xc61f3ef83d1dc738

def z944 : W := mkw 0x204280c68060d018 0x04085018d00c1a03 0xe8c78fffd8f1f83b 0x7d18f1fffb1e3f07

def z945 : W := mkw 0x0253800036cdb001 0x004a700006d9b600 0xbfff80003ffff801 0xf7fff00007ffff00

def z946 : W := mkw 0xc37ffdad80000002 0x186fffb5b0000000 0xd73fffffc0000001 0xdae7fffff8000000

def z947 : W := mkw 0xdffffdadb0090122 0x9bffffb5b6012024 0xdfffffffc0000001 0xdbfffffff8000000

def z948 : W := mkw 0x0142a58580000002 0x002854b0b0000000 0xc8c78fffc0000001 0x5918f1fff8000000

def z949 : W := mkw 0x5dac7dad80000002 0x0bb58fb5b0000000 0xdffe7fffc0000001 0xdbffcffff8000000

def z950 : W := mkw 0xdffffdadb0000122 0x1bffffb5b6000024 0xdfffffffe00001c5 0xdbfffffffc000038

def z951 : W := mkw 0x84c2818480000002 0x1098503090000000 0xc8c78fffc0000001 0x5918f1fff8000000

def z952 : W := mkw 0x9ef7800036cdb001 0x13def00006d9b600 0xffff88003ffffe3b 0xfffff10007ffffc7

def z953 : W := mkw 0x1dc2ed84b4c09000 0x03b85db096981200 0xffc7fffffff1f801 0xfff8fffffffe3f00

def z954 : W := mkw 0x9ff7a585b6cdb003 0x13fef4b0b6d9b600 0xffff8ffffffff801 0xfffff1ffffffff00

def z955 : W := mkw 0xdffffdad830620c2 0x3bffffb5b060c418 0xffffffffef1e39c5 0xfffffffffde3c738

def z956 : W := mkw 0x0108363149120ec0 0x202106c6292241d8 0x00007000000007c4 0x00000e00000000f8

def z957 : W := mkw 0xdceed9ac80000002 0x1b9ddb3590000000 0xd8ffffffc0000001 0xdb1ffffff8000000

def z958 : W := mkw 0x9ef7c80036cdb121 0x13def90006d9b624 0xbffff0003ffff9c5 0xf7fffe0007ffff38

def z959 : W := mkw 0x200002524a7dfe19 0x0400004a494fbfc3 0x2000000018fffe3a 0x24000000031fffc7

def z960 : W := mkw 0xbeb502527efdfe19 0x17d6a04a4fdfbfc3 0x373800003ffffe3a 0xa6e7000007ffffc7

def z961 : W := mkw 0xdffffdadb68d2003 0x1bffffb5b6d1a400 0xffffffffef1e3801 0xfffffffffde3c700

def z962 : W := mkw 0x014ab4a580000000 0x00295694b0000000 0xc8c7ffffc0000001 0x5918fffff8000000

def z963 : W := mkw 0x400810ad80000002 0x08010215b0000000 0x40000fffc0000000 0x080001fff8000000

def z964 : W := mkw 0xddac7dad80000002 0x1bb58fb5b0000000 0x40007fffc0000000 0x08000ffff8000000

def z965 : W := mkw 0x5b3d7dad80000002 0x0b67afb5b0000000 0xdf3fffffc0000001 0xdbe7fffff8000000

def z966 : W := mkw 0x3cc282527df0dfb8 0x4798504a4fbe1bf7 0xbfc780003ff1ffff 0xf7f8f00007fe3fff

def z967 : W := mkw 0xe27f90bec25ffa49 0x9c4ff217d84bff49 0x803f803fc01ff800 0x1007f007f803ff00

def z968 : W := mkw 0x200002524b366ed8 0x2400004a4966cddb 0x200000002f1e3ffe 0x2400000005e3c7ff

def z969 : W := mkw 0x200002527ff6fff8 0x6400004a4ffedfff 0x200000003ffffffe 0x2400000007ffffff

def z970 : W := mkw 0x9ef78084b6cdb001 0x13def01096d9b600 0xbfff803ffffff801 0xf7fff007ffffff00

def z971 : W := mkw 0x204282d6c870de18 0x0408505ad90e1bc3 0x68c78fffd8e1fe3a 0x4d18f1fffb1c3fc7

def z972 : W := mkw 0x1da46f403da905b0 0x43b48de807b520b6 0x7ff87fc03fee07ff 0xefff0ff807fdc0ff

def z973 : W := mkw 0xdffffdad80000002 0x1bffffb5b0000000 0xdfffffffd011c001 0xfbfffffffa023800

def z974 : W := mkw 0xc7997dad80000002 0x18f32fb5b0000000 0x47007fffc0000000 0x08e00ffff8000000

def z975 : W := mkw 0x87d3a58580000002 0x10fa74b0b0000000 0x47c18fffc0000000 0x48f831fff8000000

def z976 : W := mkw 0x1d806f403da005b0 0x43b00de807b400b6 0x5fc07fc037e007fe 0x8bf80ff806fc00ff

def z977 : W := mkw 0x1842c88480000000 0x0308591090000000 0xd8c7ffffc0000001 0xdb18fffff8000000

def z978 : W := mkw 0x004282c488609410 0x00085058910c1282 0xe8c78fffd8f1fe3b 0x7d18f1fffb1e3fc7

def z979 : W := mkw 0xc27f90bf825ff24b 0x984ff217f04bfe49 0x803f803fc01ff800 0x1007f007f803ff00

def z980 : W := mkw 0x200002524ef4fe19 0x0400004a49de9fc3 0x200000001ff1fe3a 0x2400000003fe3fc7

def z981 : W := mkw 0x204282524870de18 0x0408504a490e1bc3 0x20c1800018f1fe3a 0x64183000031e3fc7

def z982 : W := mkw 0xc7fffdad80000002 0x18ffffb5b0000000 0xc7ffffffc0000000 0x58fffffff8000000

def z983 : W := mkw 0x200002524970dfb8 0x4400004a492e1bf7 0x2000000018f1fffe 0x24000000031e3fff

def z984 : W := mkw 0x382402527879de18 0x0704804a4f0f3bc3 0xb83e000038fffe3b 0xb707c000071fffc7

def z985 : W := mkw 0x9ef780000244b000 0x13def00000489600 0xbfff80003ffff801 0xf7fff00007ffff00

def z986 : W := mkw 0xdffffdad82042002 0x1bffffb5b0408400 0xdfffffffe70e0001 0xdbfffffffce1c000

def z987 : W := mkw 0x1c80494034a00130 0x4390092806940026 0x7fc079c03fe007ff 0xeff80f3807fc00ff

def z988 : W := mkw 0x1cc28084b4800000 0x0398501096900000 0xffc78fffffe00001 0xfff8f1fffffc0000

def z989 : W := mkw 0xdeffd8ac80000000 0x1bdffb1590000000 0xdfffffffc0000001 0xdbfffffff8000000

def z990 : W := mkw 0x19006e40392005b0 0x03200dc8072400b6 0x7fc07fc03fe007ff 0xeff80ff807fc00ff

def z991 : W := mkw 0xdffffdadb4c99003 0x1bffffb5b6993200 0xffffffffd8f1f801 0xfffffffffb1e3f00

def z992 : W := mkw 0x9ef78084b6cdb001 0x13def01096d9b600 0xbfff89ce3ffff801 0xf7fff139c7ffff00

def z993 : W := mkw 0x8253808580000002 0x104a7010b0000000 0xc8c78fffc0000001 0x5918f1fff8000000

def z994 : W := mkw 0xdffffdadb4c99003 0x1bffffb5b6993200 0xdffffffff0ffc001 0xfbfffffffe1ff800

def z995 : W := mkw 0x200002524870de18 0x0400004a490e1bc3 0x0000000010e1c63a 0x00000000021c38c7

def z996 : W := mkw 0x200002527cf9de19 0x0400004a4f9f3bc3 0x2000000018f1fe3a 0x24000000031e3fc7

def z997 : W := mkw 0x0042808480000000 0x0008501090000000 0xc8c78fffd000063b 0x7918f1fffa0000c7

def z998 : W := mkw 0xdffffdadb6cdb003 0x1bffffb5b6d9b600 0xffffffffdfe1f801 0xdffffffffbfc3f00

def z999 : W := mkw 0x86d3800036cdb001 0x10da700006d9b600 0xb7f980003ffff801 0xf6ff300007ffff00

def z1000 : W := mkw 0xdffffdadb6cdb003 0x1bffffb5b6d9b600 0xdffffffff7efc001 0xdbfffffffefdf800

def z1001 : W := mkw 0x582c583a301b4368 0x8b058b074603686d 0xd83ffe3ff01fc7ff 0xfb07ffc7fe03f8ff

def z1002 : W := mkw 0x41087dad80000122 0x08210fb5b0000024 0x40007fffc00007fe 0x08000ffff80000ff

def z1003 : W := mkw 0xdffffdad80000002 0x1bffffb5b0000000 0xffffffffef000001 0xfffffffffde00000

def z1004 : W := mkw 0x9ef7c80036cdb121 0x13def90006d9b624 0xbfff88003ffff83b 0xf7fff10007ffff07

def z1005 : W := mkw 0xdce6c98cb4c99003 0x1b9cd93196993200 0xe8c78fffd8f1f801 0x7d18f1fffb1e3f00

def z1006 : W := mkw 0x200002524870de18 0x0400004a490e1bc3 0x000000000011fe3a 0x0000000000023fc7

def z1007 : W := mkw 0x200002527effff79 0x8400004a4fdfffef 0x200000003ffffffe 0x2400000007ffffff

def z1008 : W := mkw 0xdeffd8beb6dff369 0x9bdffb17d6dbfe6d 0xffffffffffffffff 0xffffffffffffffff

def z1009 : W := mkw 0xc33d7dad80000002 0x1867afb5b0000000 0x40387fffc0000000 0x08070ffff8000000

def z1010 : W := mkw 0xc7dbfdad86c4b003 0x18fb7fb5b0d89600 0x67c1ffffcfe03800 0x4cf83ffff9fc0700

def z1011 : W := mkw 0x200002527879df38 0x8400004a4f0f3be7 0x2000000018f1fe3a 0x24000000031e3fc7

def z1012 : W := mkw 0x031936314b162ec0 0x206326c62962c5d8 0xff39fe31ff1e3fff 0xffe73fc63fe3c7ff

def z1013 : W := mkw 0xdfffb5adb6cdb003 0x1bfff6b5b6d9b600 0xbfff87fffffff801 0xf7fff0ffffffff00

def z1014 : W := mkw 0xdffffdad80000002 0x1bffffb5b0000000 0xdfffffffe00007c5 0xfbfffffffc0000f8

def z1015 : W := mkw 0xdffffdad80000002 0x1bffffb5b0000000 0xc8ffffffc0000000 0x191ffffff8000000

def z1016 : W := mkw 0x031936734b366ed8 0x206326ce6966cddb 0xffffffffffffffff 0xffffffffffffffff

def z1017 : W := mkw 0x1cc2808480000000 0x0398501090000000 0xdfc78fffc0000001 0xdbf8f1fff8000000

def z1018 : W := mkw 0xc27f90ad80000002 0x184ff215b0000000 0xc03f8fffc0000000 0x1807f1fff8000000

def z1019 : W := mkw 0x41087f7b49324ff8 0xe8210fef692649ff 0x40007fffc00007fe 0x08000ffff80000ff

def z1020 : W := mkw 0x3d806f527df0dfb8 0x47b00dea4fbe1bf7 0x370070003ff1fffe 0xa6e00e0007fe3fff

def z1021 : W := mkw 0x59087dad80000002 0x0b210fb5b0000000 0x58007fffc0000001 0x8b000ffff8000000

def z1022 : W := mkw 0x03193421430628c0 0x206326842860c518 0x1739f001e70e39c4 0x82e73e003ce1c738

def z1023 : W := mkw 0x5fbd7d2900000000 0x0bf7afa520000000 0xdfffffffc0000001 0xdbfffffff8000000

def z1024 : W := mkw 0x2000025249304fb8 0x4400004a492609f7 0x00000000000007fe 0x00000000000000ff

def z1025 : W := mkw 0x0211000002042000 0x0042200000408400 0xf7398631ef1e3801 0xfee730c63de3c700

def z1026 : W := mkw 0x5deefdac80000000 0x0bbddfb590000000 0xdfffffffc0000001 0xdbfffffff8000000

def z1027 : W := mkw 0x204282d6c870de18 0x0408505ad90e1bc3 0xa8c78fffd8f1f83a 0x5518f1fffb1e3f07

def z1028 : W := mkw 0x058027400da00490 0x40b004e801b40092 0x7fc07fc03fe007ff 0xeff80ff807fc00ff

def z1029 : W := mkw 0x412c7dad80000002 0x08258fb5b0000000 0xc03e7fffc0000000 0x1807cffff8000000

def z1030 : W := mkw 0x031937714b362ed0 0x606326ee2966c5da 0xf739f7f1ef1e3fc5 0xfee73efe3de3c7f8

def z1031 : W := mkw 0xdffffdad80000002 0x1bffffb5b0000000 0x8fff8fffc0000000 0x51fff1fff8000000

def z1032 : W := mkw 0xdfbd7dad80000002 0x1bf7afb5b0000000 0xdf3e7fffc0000001 0x9be7cffff8000000

def z1033 : W := mkw 0xbef782527effff79 0x97def04a4fdfffef 0xbfff80003fffffff 0xf7fff00007ffffff

def z1034 : W := mkw 0xdde6ed8c80000002 0x1bbcddb190000000 0xdfc7ffffc0000001 0xdbf8fffff8000000

def z1035 : W := mkw 0x204282d6c972ded8 0x2408505ad92e5bdb 0xe8c78fffd8f1ffff 0x7d18f1fffb1e3fff

def z1036 : W := mkw 0x87d3a7c58fe4b493 0x50fa74f8b1fc9692 0x27c187c1cfe03800 0x44f830f839fc0700

def z1037 : W := mkw 0x231936734b76fed8 0x246326ce696edfdb 0x373870003ffffffe 0xa6e70e0007ffffff

def z1038 : W := mkw 0xdffffdad80499003 0x1bffffb5b0093200 0xdfffffffc001c001 0xdbfffffff8003800

def z1039 : W := mkw 0xdffffdadb78f20c3 0x3bffffb5b6f1e418 0xdfffffffe70e01c5 0xdbfffffffce1c038

def z1040 : W := mkw 0x204282d6c970de98 0x0408505ad92e1bd3 0xe8c78ffffff1ffff 0x7d18f1fffffe3fff

def z1041 : W := mkw 0xdffffdad85800082 0x5bffffb5b0b00010 0xdfffffffc7000001 0xdbfffffff8e00000

def z1042 : W := mkw 0x5d887dad80000002 0x0bb10fb5b0000000 0x57007fffc0000000 0x8ae00ffff8000000

def z1043 : W := mkw 0xdffffdadb58b01e2 0xdbffffb5b6b1603c 0xdfffffffe70e01c5 0xdbfffffffce1c038

def z1044 : W := mkw 0x406e90ac80000000 0x080dd21590000000 0xc8ff8fffc0000001 0x591ff1fff8000000

def z1045 : W := mkw 0x200002524870de18 0x0400004a490e1bc3 0x6800080018f1fe3b 0x2d000100031e3fc7

def z1046 : W := mkw 0x4319363b4b166ec8 0xa86326c76962cdd9 0xf739f63fef1e3fc5 0xfee73ec7fde3c7f8

def z1047 : W := mkw 0xdffffdad80000002 0x1bffffb5b0000000 0xffffffffd8e00001 0xfffffffffb1c0000

def z1048 : W := mkw 0xc35bfdad80000002 0x186b7fb5b0000000 0x4001ffffc0000000 0x08003ffff8000000

def z1049 : W := mkw 0x025b90a580000000 0x004b7214b0000000 0xc8ff8fffc0000001 0x591ff1fff8000000

def z1050 : W := mkw 0x200002524df0de98 0x4400004a49be1bd3 0x200000001ff1fe3a 0x2400000003fe3fc7

def z1051 : W := mkw 0xdffffdadb4890002 0x1bffffb5b6912000 0xffffffffffffc001 0xfffffffffffff800

def z1052 : W := mkw 0x031936314b162ec0 0x206326c62962c5d8 0xb739f031ef1e3fc4 0xb6e73e063de3c7f8

def z1053 : W := mkw 0xdffffdad83042082 0x3bffffb5b0608410 0xdfffffffc7000001 0xdbfffffff8e00000

def z1054 : W := mkw 0xdffffdadb30f21e2 0xbbffffb5b661e43c 0xdfffffffe70e01c5 0xdbfffffffce1c038

def z1055 : W := mkw 0x86f7800006cdb001 0x10def00000d9b600 0xafff80001ffff801 0x75fff00003ffff00

def z1056 : W := mkw 0xdffffdad84c09003 0x1bffffb5b0981200 0xdfffffffc0e00001 0xdbfffffff81c0000

def z1057 : W := mkw 0xda7fd8ad80000002 0x1b4ffb15b0000000 0xd8ffffffc0000001 0xdb1ffffff8000000

def z1058 : W := mkw 0x01006d8480000000 0x00200db090000000 0x40007fffc0000000 0x08000ffff8000000

def z1059 : W := mkw 0xdffffdadb0499002 0x1bffffb5b6093200 0xfffffffff8fff801 0xffffffffff1fff00

def z1060 : W := mkw 0x5d887dad80000002 0x0bb10fb5b0000000 0x48c07fffc0000000 0x09180ffff8000000

def z1061 : W := mkw 0x5b7ffcad80000000 0x0b6fff95b0000000 0xdfffffffc0000001 0xdbfffffff8000000

def z1062 : W := mkw 0x592c7dad80000002 0x0b258fb5b0000000 0x48067fffc0000000 0x0900cffff8000000

def z1063 : W := mkw 0x004280968050d208 0x00085012d00a1a41 0xe8c78fffd8f1fe3b 0x7d18f1fffb1e3fc7

def z1064 : W := mkw 0x204282d6c870de18 0x0408505ad90e1bc3 0xffc78ffffff1fe3b 0xfff8f1fffffe3fc7

def z1065 : W := mkw 0x402c103a301b4368 0x880582074603686d 0xd03e703e301fc7ff 0xba07ce07c603f8ff

def z1066 : W := mkw 0x0108363049120ec0 0x002106c6092241d8 0xf739f631ef1e3fc5 0xfee73ec63de3c7f8

def z1067 : W := mkw 0x182c1032301b4248 0x0305820646036849 0xd83e783e301fc7ff 0xbb07cf07c603f8ff

def z1068 : W := mkw 0x9ef7800036cdb001 0x13def00006d9b600 0x37f980003ffff800 0xe6ff300007ffff00

def z1069 : W := mkw 0xdffffdadb58001a2 0x5bffffb5b6b00034 0xdffffffff70007ff 0xfbfffffffee000ff

def z1070 : W := mkw 0x200002524872de58 0x0400004a490e5bcb 0x2000000038fffffe 0x24000000071fffff

def z1071 : W := mkw 0x9fd3ed8580000002 0x13fa7db0b0000000 0xdfc7ffffc0000001 0xdbf8fffff8000000

def z1072 : W := mkw 0x0000008480000000 0x0000001090000000 0xc8060fffc0000001 0x1900c1fff8000000

def z1073 : W := mkw 0x5d887dadb4800002 0x0bb10fb5b6900000 0x7fc07fffffe00001 0xeff80ffffffc0000

def z1074 : W := mkw 0x200002524870de18 0x0400004a490e1bc3 0xa806000018f1fe3b 0x3500c000031e3fc7

def z1075 : W := mkw 0xdffffdad82062042 0x3bffffb5b040c408 0xdfffffffc00e0001 0xdbfffffff801c000

def z1076 : W := mkw 0x582c583a001b4368 0x8b058b074003686d 0xd83e783e001fc7ff 0x9b07cf07c003f8ff

def z1077 : W := mkw 0xc27f90ad80000002 0x184ff215b0000000 0x80ff87ffc0000000 0x501ff0fff8000000

def z1078 : W := mkw 0x414afdad80000002 0x08295fb5b0000000 0x48c67fffc0000000 0x0918cffff8000000

def z1079 : W := mkw 0x031936314b162ec0 0x206326c62962c5d8 0xfff9f631fffe3fc5 0xffff3ec63fffc7f8

def z1080 : W := mkw 0x200002527dfbdff8 0xc400004a4fbf7bff 0x200000003ffffffe 0x2400000007ffffff

def z1081 : W := mkw 0x9eb5000036cdb001 0x13d6a00006d9b600 0xbf3e00003ffff801 0xb7e7c00007ffff00

def z1082 : W := mkw 0xa7d3a7c4cfe4bc91 0x54fa74f899fc9792 0x27c187c1cfe03800 0x44f830f839fc0700

def z1083 : W := mkw 0xbef782524870de18 0x17def04a490e1bc3 0xbfff800018f1fe3b 0xf7fff000031e3fc7

def z1084 : W := mkw 0xdffffdad86c4b003 0x1bffffb5b0d89600 0xffffffffeffe3801 0xfffffffffdffc700

def z1085 : W := mkw 0x204282524870de18 0x0408504a490e1bc3 0x28c6000018f1fe3a 0x2518c000031e3fc7

def z1086 : W := mkw 0x2000025248304e18 0x0400004a490609c3 0x2000000018e0063a 0x24000000031c00c7

def z1087 : W := mkw 0x004a90a480000000 0x0009521490000000 0xd8ffffffc0000001 0xdb1ffffff8000000

def z1088 : W := mkw 0x0042808480000000 0x0008501090000000 0xe8c78fffc8103801 0x7d18f1fff9020700

def z1089 : W := mkw 0x031936334b166ec8 0x206326c66962cdd9 0xf73ff63fef1fffc5 0xfee7fec7fde3fff8

def z1090 : W := mkw 0x41087dad80000002 0x08210fb5b0000000 0x57007fffc0000001 0xcae00ffff8000000

def z1091 : W := mkw 0x5f997dad80000002 0x0bf32fb5b0000000 0xdff9ffffc0000001 0xdbff3ffff8000000

def z1092 : W := mkw 0x9ff7efc4bfedb5b1 0x53fefdf897fdb6b6 0xffffffffffffffff 0xffffffffffffffff

def z1093 : W := mkw 0x1d806f417da00db0 0x63b00de82fb401b6 0x7fc07fc1ffe007ff 0xeff80ff83ffc00ff

def z1094 : W := mkw 0x05c2a58480000000 0x00b854b090000000 0xcfc78fffc0000001 0x59f8f1fff8000000

def z1095 : W := mkw 0x2000025248304e18 0x0400004a490609c3 0x2000000008103e3a 0x24000000010207c7

def z1096 : W := mkw 0xdffffdadb0090122 0x1bffffb5b6012024 0xdffffffff01fc7ff 0xfbfffffffe03f8ff

def z1097 : W := mkw 0x5fbd7d29378f21e0 0xebf7afa526f1e43c 0x17387000270e01c4 0x82e70e0004e1c038

def z1098 : W := mkw 0x200002527cf0df38 0x4400004a4f9e1be7 0x2000000018f1fe3a 0x24000000031e3fc7

def z1099 : W := mkw 0x200002524870de18 0x0400004a490e1bc3 0xa001800018f1fe3b 0x74003000031e3fc7

def z1100 : W := mkw 0x9ef7800006cdb001 0x13def00000d9b600 0xbfff80000ffff801 0xd7fff00001ffff00

def z1101 : W := mkw 0xdffffdadb00b0162 0x9bffffb5b601602c 0xdffffffff01fc1c5 0xfbfffffffe03f838

def z1102 : W := mkw 0x000002527fbf6ff8 0xe000004a4ff7edff 0x200000003ffffffe 0x2400000007ffffff

def z1103 : W := mkw 0xdffffdadb7cfb0c3 0x3bffffb5b6f9f618 0xfffffffffffff9c5 0xffffffffffffff38

def z1104 : W := mkw 0x0253808482042000 0x004a701090408400 0xffff8fffef1e3801 0xfffff1fffde3c700

def z1105 : W := mkw 0x01006f40092005b0 0x40200de8012400b6 0x7fc07fc03fe007ff 0xeff80ff807fc00ff

def z1106 : W := mkw 0x0353a48580000000 0x006a7490b0000000 0xcfc78fffc0000001 0x59f8f1fff8000000

def z1107 : W := mkw 0xdef7c98c80000002 0x1bdef93190000000 0xdfff8fffc0000001 0xdbfff1fff8000000

def z1108 : W := mkw 0x200002527ffdffb9 0x4400004a4fffbff7 0x200000003ffffffe 0x2400000007ffffff

def z1109 : W := mkw 0x86d3808480000000 0x10da701090000000 0xcfc78fffc0000001 0x59f8f1fff8000000

def z1110 : W := mkw 0x0142a48480000000 0x0028549090000000 0xdfc7ffffc0000001 0xdbf8fffff8000000

def z1111 : W := mkw 0x435bfdad80000002 0x086b7fb5b0000000 0xdfffffffc0000001 0xdbfffffff8000000

def z1112 : W := mkw 0xdb7ffdad80000002 0x1b6fffb5b0000000 0xd83fffffc0000001 0x9b07fffff8000000

def z1113 : W := mkw 0x38668252787bdf78 0x870cd04a4f0f7bef 0xb8ff800038ffffff 0xf71ff000071fffff

def z1114 : W := mkw 0x38004a527870df38 0x0700094a4f0e1be7 0x7800780038f1ffff 0xaf000f00071e3fff

def z1115 : W := mkw 0x031936314b162ec0 0x206326c62962c5d8 0x7739f631ef0e3fc4 0xcee73ec63de1c7f8

def z1116 : W := mkw 0x586ed8acb00b0160 0x8b0ddb159601602c 0xd8ffffffe00e01c5 0xdb1ffffffc01c038

def z1117 : W := mkw 0x5da46f483da005b0 0x4bb48de907b400b6 0x7fc67fce3fe007ff 0xeff8cff9c7fc00ff

def z1118 : W := mkw 0xdffffdad84800002 0x1bffffb5b0900000 0xffffffffcfe00001 0xdffffffff9fc0000

def z1119 : W := mkw 0x1d806d8480000000 0x03b00db090000000 0x5fc07fffc0000001 0xcbf80ffff8000000

def z1120 : W := mkw 0x1cc2c98480000000 0x0398593090000000 0xc8c78fffc0000001 0x5918f1fff8000000

def z1121 : W := mkw 0x2000025249324ed8 0x2400004a492649db 0x00000000000007fe 0x00000000000000ff

def z1122 : W := mkw 0xdfdbfdad80000002 0x1bfb7fb5b0000000 0x5fc1ffffc0000001 0xcbf83ffff8000000

def z1123 : W := mkw 0x00428084b6cdb001 0x0008501096d9b600 0xe8c78ffffffff801 0x7d18f1ffffffff00

def z1124 : W := mkw 0x00081032301b4368 0x800102064603686d 0xd83e783e301fc7ff 0xbb07cf07c603f8ff

def z1125 : W := mkw 0x9ef78184b6cdb003 0x13def03096d9b600 0xbfff81c03ffff801 0xf7fff03807ffff00

def z1126 : W := mkw 0x9ef7c80036cdb001 0x13def90006d9b600 0xfffff8003ffff801 0xffffff0007ffff00

def z1127 : W := mkw 0x0142ed8480000000 0x00285db090000000 0xc8c7ffffc0000001 0x5918fffff8000000

def z1128 : W := mkw 0x8277808480000000 0x104ef01090000000 0xc8ff8fffc0000001 0x591ff1fff8000000

def z1129 : W := mkw 0x41087dad80000002 0x08210fb5b0000000 0xc8067fffc0000001 0x1900cffff8000000

def z1130 : W := mkw 0xbef782527ffdffb9 0x57def04a4fffbff7 0xbfff80003fffffff 0xf7fff00007ffffff

def z1131 : W := mkw 0xdffffdadb0090002 0x1bffffb5b6012000 0xdfffffffe00e0001 0xdbfffffffc01c000

def z1132 : W := mkw 0x86d3808486c4b001 0x10da701090d89600 0x27c187c1cfe03800 0x44f830f839fc0700

def z1133 : W := mkw 0xc37fb5ad80000002 0x186ff6b5b0000000 0x803f87ffc0000000 0x1007f0fff8000000

def z1134 : W := mkw 0x5cac593a301b4368 0x8b958b274603686d 0xd8fe79fe301fc7ff 0xbb1fcf3fc603f8ff

def z1135 : W := mkw 0x031936714b362ed0 0x206326ce2966c5da 0xf739fff1ef1e3fff 0xfee73ffe3de3c7ff

def z1136 : W := mkw 0x1d806f403da005b0 0x43b00de807b400b6 0x6fc07fc01fe007fe 0x4df80ff803fc00ff

def z1137 : W := mkw 0x5866c88c80000000 0x0b0cd91190000000 0xc8c78fffc0000001 0x5918f1fff8000000

def z1138 : W := mkw 0xdffffdadb4800002 0x1bffffb5b6900000 0xdfffffffd0e00001 0xdbfffffffa1c0000

def z1139 : W := mkw 0x1d806f403da005b0 0x43b00de807b400b6 0xfff87fc03ffe07ff 0xffff0ff807ffc0ff

def z1140 : W := mkw 0x031936314b162ec0 0x206326c62962c5d8 0xd739f631e71e3fc4 0x9ae73ec63ce3c7f8

def z1141 : W := mkw 0xdcac593a301b436a 0x9b958b274603686d 0xd83e783e301fc7ff 0xbb07cf07c603f8ff

def z1142 : W := mkw 0x9fffb4a580000000 0x13fff694b0000000 0xdfffffffc0000001 0xdbfffffff8000000

def z1143 : W := mkw 0x0319343143162ac0 0x206326862862c558 0xd739f031e71e3fc5 0xbae73e063ce3c7f8

def z1144 : W := mkw 0xdffffdadb4c99003 0x1bffffb5b6993200 0xffffffffffe1c001 0xfffffffffffc3800

def z1145 : W := mkw 0x61087fffc9324eda 0x2c210ffff92649db 0x40007fffc00007fe 0x08000ffff80000ff

def z1146 : W := mkw 0xc7ffb5ad80000002 0x18fff6b5b0000000 0xd7fff7ffc0000001 0xdafffefff8000000

def z1147 : W := mkw 0x43197dad80000002 0x08632fb5b0000000 0x57387fffc0000000 0x8ae70ffff8000000

def z1148 : W := mkw 0x0042808480000000 0x0008501090000000 0xe8c78fffd8e00001 0x7d18f1fffb1c0000

def z1149 : W := mkw 0xdffffdadb4c09002 0x1bffffb5b6981200 0xfffffffffff1f801 0xfffffffffffe3f00

def z1150 : W := mkw 0xdffffdadb0000002 0x1bffffb5b6000000 0xdffffffff0000001 0xfbfffffffe000000

def z1151 : W := mkw 0xdffffdad80000122 0x1bffffb5b0000024 0xdfffffffc00007ff 0xdbfffffff80000ff

def z1152 : W := mkw 0xdeffd8acb6cdb001 0x1bdffb1596d9b600 0xfffffffffffff801 0xffffffffffffff00

def z1153 : W := mkw 0xdffffdadb4800122 0x5bffffb5b6900024 0xdfffffffc0000001 0xdbfffffff8000000

def z1154 : W := mkw 0x1da46f403da905b0 0x43b48de807b520b6 0x7fc67fc03fe1c7ff 0xeff8cff807fc38ff

def z1155 : W := mkw 0xdffffdad80020162 0x9bffffb5b000402c 0xdfffffffc00001c5 0xdbfffffff8000038

def z1156 : W := mkw 0x021912304a162e40 0x004322460942c5c8 0xf739f631ef1e3fc5 0xfee73ec63de3c7f8

def z1157 : W := mkw 0x1c804a403ca00530 0x03900948079400a6 0x7fc07fc03fe007ff 0xeff80ff807fc00ff

def z1158 : W := mkw 0x9ff7ed8480000000 0x13fefdb090000000 0xdfffffffc0000001 0xdbfffffff8000000

def z1159 : W := mkw 0x9ef78084b6cdb001 0x13def01096d9b600 0xbfff87c1fffff801 0xf7fff0f83fffff00

def z1160 : W := mkw 0x582c583a301b4368 0x8b058b074603686d 0x903e703e301fc7fe 0xb207ce07c603f8ff

def z1161 : W := mkw 0x414afdad80000002 0x08295fb5b0000000 0xc007ffffc0000000 0x1800fffff8000000

def z1162 : W := mkw 0x204282d6c870de18 0x0408505ad90e1bc3 0xc8c78fffd0f1fe3a 0x1918f1fffa1e3fc7

def z1163 : W := mkw 0x9ce6808480000000 0x139cd01090000000 0xc8c78fffc0000001 0x5918f1fff8000000

def z1164 : W := mkw 0x61087ffec9324ff8 0xcc210fffd92649ff 0x40007fffc00007fe 0x08000ffff80000ff

def z1165 : W := mkw 0x9ef78084b68d2001 0x13def01096d1a400 0xdfff8fffe70e0001 0xdbfff1fffce1c000

def z1166 : W := mkw 0xdfbd7dad80000002 0x1bf7afb5b0000000 0xd739ffffc0000001 0xdae73ffff8000000

def z1167 : W := mkw 0xdffffdad80409002 0x1bffffb5b0081200 0xdfffffffc011f801 0xdbfffffff8023f00

def z1168 : W := mkw 0x031934a580000000 0x00632694b0000000 0xd739ffffc0000001 0xdae73ffff8000000

def z1169 : W := mkw 0xdef7808cb6cdb003 0x1bdef01196d9b600 0xbfff800e3ffff801 0xf7fff001c7ffff00

def z1170 : W := mkw 0x200002524a76fe58 0x2400004a494edfcb 0x2000000018fffe3a 0x24000000031fffc7

def z1171 : W := mkw 0xdffffdad820d2003 0x1bffffb5b041a400 0xdfffffffc00e0001 0xdbfffffff801c000

def z1172 : W := mkw 0x1842c884b0000120 0x0308591096000024 0xd8c7fffff00007ff 0xfb18fffffe0000ff

def z1173 : W := mkw 0x1d806f4009200490 0x03b00de801240092 0x7fc07fc03fe007ff 0xeff80ff807fc00ff

def z1174 : W := mkw 0xdffffdad82042002 0x1bffffb5b0408400 0xdfffffffc01e3801 0xdbfffffff803c700

def z1175 : W := mkw 0x9fffb6b5ffdfbec1 0x33fff6d6bffbf7d8 0xffffffffffffffc5 0xfffffffffffffff8

def z1176 : W := mkw 0xdef7c80836cdb121 0x9bdef90106d9b624 0xbfff80003ffff801 0xf7fff00007ffff00

def z1177 : W := mkw 0x0042808480409000 0x0008501090081200 0xc8c78fffc011f801 0x5918f1fff8023f00

def z1178 : W := mkw 0x1d806f400da005b0 0x43b00de801b400b6 0x7fc07fc00fe007ff 0xcff80ff801fc00ff

def z1179 : W := mkw 0x582c583a301b4368 0x8b058b074603686d 0xf8fe783e38ffc7ff 0xff1fcf07c71ff8ff

def z1180 : W := mkw 0xc37fb4ad80000002 0x186ff695b0000000 0xdfffffffc0000001 0xdbfffffff8000000

def z1181 : W := mkw 0x582c58ac80000000 0x0b058b1590000000 0xd83e7fffc0000001 0x9b07cffff8000000

def z1182 : W := mkw 0x1c80000034800000 0x0390000006900000 0x7fc00fc03fe00001 0xeff801f807fc0000

def z1183 : W := mkw 0xdffffdad824db003 0x1bffffb5b049b600 0xffffffffef1ff801 0xfffffffffde3ff00

def z1184 : W := mkw 0x586ed8acb0499000 0x0b0ddb1596093200 0xf8fffffff8fff801 0xff1fffffff1fff00

def z1185 : W := mkw 0x1808583230124368 0x03010b064602486d 0xd83e783e301fc7ff 0xbb07cf07c603f8ff

def z1186 : W := mkw 0x0253808480000000 0x004a701090000000 0xdfff8fffc0000001 0xdbfff1fff8000000

def z1187 : W := mkw 0xddeefdad80000002 0x1bbddfb5b0000000 0xc8c7ffffc0000001 0x5918fffff8000000

def z1188 : W := mkw 0x058027403da005b0 0x40b004e807b400b6 0x77c077c03fe007ff 0xeef80ef807fc00ff

def z1189 : W := mkw 0xdffffdad80000002 0x1bffffb5b0000000 0xd73fffffc0000000 0x9ae7fffff8000000

def z1190 : W := mkw 0x221102524a74fe18 0x0442204a494e9fc3 0xb73980003ffffe3b 0xf6e7300007ffffc7

def z1191 : W := mkw 0x031936714b362ed0 0x206326ce2966c5da 0xf7f9f7f1effe3fc5 0xfeff3efe3dffc7f8

def z1192 : W := mkw 0x031936214b062cc0 0x206326c42960c598 0x7739f601ef0e3fc5 0xeee73ec03de1c7f8

def z1193 : W := mkw 0x9ce68084b4c99001 0x139cd01096993200 0x08c609ce10e1c000 0x0118c139c21c3800

def z1194 : W := mkw 0x2000025248304e18 0x0400004a490609c3 0x000000001011c63a 0x20000000020238c7

def z1195 : W := mkw 0x4008583a00124368 0x88010b074002486d 0x00007000000007fe 0x00000e00000000ff

def z1196 : W := mkw 0x010026403da005b0 0x402004c807b400b6 0x7fc07fc03fe007ff 0xeff80ff807fc00ff

def z1197 : W := mkw 0x4042c98c80000002 0x0808593190000000 0xc8c78fffc0000001 0x5918f1fff8000000

def z1198 : W := mkw 0x05806f403da005b0 0x40b00de807b400b6 0x67c07fc03fe007fe 0x6cf80ff807fc00ff

def z1199 : W := mkw 0xdcac583a349b4369 0x9b958b074693686d 0xd83e783e301fc7ff 0xbb07cf07c603f8ff

def z1200 : W := mkw 0x41087dad80000002 0x08210fb5b0000000 0xd0387fffc0000001 0x9a070ffff8000000

def z1201 : W := mkw 0x031126104b142e80 0x006224c2096285d0 0xf739f631ef1e3fc5 0xfee73ec63de3c7f8

def z1202 : W := mkw 0xdfbd7dad80000002 0x1bf7afb5b0000000 0x5ff87fffc0000001 0xcbff0ffff8000000

def z1203 : W := mkw 0x404ad8ac80000000 0x08095b1590000000 0xc8c7ffffc0000001 0x5918fffff8000000

def z1204 : W := mkw 0xc7dbfdad80000002 0x18fb7fb5b0000000 0xcfc7ffffc0000001 0x59f8fffff8000000

def z1205 : W := mkw 0x5824480a30094128 0x8b04890146012825 0xd83e780e301fc7ff 0xbb07cf01c603f8ff

def z1206 : W := mkw 0x1d806d4035a001b0 0x43b00da806b40036 0x5fc079c037e007ff 0xabf80f3806fc00ff

def z1207 : W := mkw 0xc7dbfdad80000002 0x18fb7fb5b0000000 0xd7f9ffffc0000001 0xdaff3ffff8000000

def z1208 : W := mkw 0xdffffdadb68d2003 0x1bffffb5b6d1a400 0xdffffffff71fc001 0xfbfffffffee3f800

def z1209 : W := mkw 0xdffffdad80020042 0x1bffffb5b0004008 0xdfffffffe00e01c5 0xdbfffffffc01c038

def z1210 : W := mkw 0xdeff90ad80000002 0x1bdff215b0000000 0xdfff8fffc0000001 0xdbfff1fff8000000

def z1211 : W := mkw 0x41087dad80000002 0x08210fb5b0000000 0x48c07fffc0000001 0x49180ffff8000000

def z1212 : W := mkw 0x0042808480000000 0x0008501090000000 0xc0078fffc0000000 0x1800f1fff8000000

def z1213 : W := mkw 0xdffffdadb24db003 0x1bffffb5b649b600 0xdffffffff01ff801 0xfbfffffffe03ff00

def z1214 : W := mkw 0xc16efdad80000002 0x182ddfb5b0000000 0x40067fffc0000000 0x0800cffff8000000

def z1215 : W := mkw 0x582c583a349b4368 0x8b058b074693686d 0xf83e783e3fffc7ff 0xbf07cf07c7fff8ff

def z1216 : W := mkw 0x1e91000036cdb001 0x03d2200006d9b600 0xbff980003ffff801 0xf7ff300007ffff00

def z1217 : W := mkw 0xdffffdadb4800002 0x1bffffb5b6900000 0xdfffffffe7000001 0xdbfffffffce00000

def z1218 : W := mkw 0xa27782524a7dfe19 0x144ef04a494fbfc3 0xa03f800018fffe3a 0x3407f000031fffc7

def z1219 : W := mkw 0x200002524972ded8 0x2400004a492e5bdb 0x2000000018f1fffe 0x24000000031e3fff

def z1220 : W := mkw 0x86f7800036cdb001 0x10def00006d9b600 0xa7ff80003ffff800 0x74fff00007ffff00

def z1221 : W := mkw 0x1ce6800034c99000 0x039cd00006993200 0xbfff80003ffff801 0xf7fff00007ffff00

def z1222 : W := mkw 0x21087ff7c9324ff8 0x64210ffef92649ff 0x40007fffc00007fe 0x08000ffff80000ff

def z1223 : W := mkw 0x200002524970de98 0x0400004a492e1bd3 0x200000003ff1fffe 0x2400000007fe3fff

def z1224 : W := mkw 0x20000252783b4f78 0x8400004a4f0769ef 0x00000000301fc7fe 0x200000000603f8ff

def z1225 : W := mkw 0x27d3a7c5cfe4bc90 0x64fa74f8b9fc9792 0x27c187c1cfe03800 0x44f830f839fc0700

def z1226 : W := mkw 0xdffffdad80000002 0x1bffffb5b0000000 0x5ffe7fffc0000000 0x8bffcffff8000000

def z1227 : W := mkw 0x0000008480000000 0x0000001090000000 0x48c00fffc0000001 0x491801fff8000000

def z1228 : W := mkw 0xdffffdad824db003 0x1bffffb5b049b600 0xffffffffd8fff801 0xfffffffffb1fff00

def z1229 : W := mkw 0x402c583a001b4368 0x88058b074003686d 0xd03e783e201fc7ff 0xba07cf07c403f8ff

def z1230 : W := mkw 0x1a778000324db000 0x034ef0000649b600 0xbfff80003ffff801 0xf7fff00007ffff00

def z1231 : W := mkw 0x82778000024db001 0x104ef0000049b600 0xbfff80003ffff801 0xf7fff00007ffff00

def z1232 : W := mkw 0xe27f90bfc256fa4a 0x3c4ff217f84adf49 0x803f803fc01ff800 0x1007f007f803ff00

def z1233 : W := mkw 0x582c583a301b4368 0x8b058b074603686d 0xff3e783e3f1fc7ff 0xffe7cf07c7e3f8ff

def z1234 : W := mkw 0x1a35000036cdb001 0x0346a00006d9b600 0xbf3f80003ffff801 0xf7e7f00007ffff00

def z1235 : W := mkw 0x5cac583a349b4368 0x8b958b074693686d 0xd8fe783e30ffc7ff 0xbb1fcf07c61ff8ff

def z1236 : W := mkw 0x43197dad80000002 0x08632fb5b0000000 0x4701ffffc0000000 0x48e03ffff8000000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(1,[z0,z1,z2,z3,z4,z5]),(0,[z6,z1,z2,z3,z7,z8,z5]),(1,[z6,z9,z2,z3,z10,z5]),(0,[z6,z1,z2,z11,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z5,z12]),(0,[z6,z13,z1,z2,z3,z8,z5]),(0,[z6,z1,z14,z2,z3,z8,z15]),(0,[z6,z16,z1,z2,z3,z8,z17]),(0,[z6,z1,z2,z3,z8,z5,z18]),(0,[z6,z1,z2,z3,z8,z19,z5])],[(0,[z20,z6,z1,z2,z3,z8,z5]),(0,[z21,z6,z1,z2,z3,z10,z5]),(0,[z22,z6,z1,z14,z2,z3,z8]),(0,[z6,z1,z23,z2,z3,z8,z5]),(0,[z6,z1,z2,z24,z3,z8,z5]),(0,[z6,z1,z2,z3,z25,z8,z26])],[(0,[z27,z6,z1,z2,z3,z8,z5]),(0,[z28,z1,z2,z3,z29,z8,z5]),(0,[z30,z6,z1,z2,z3,z8,z31]),(0,[z6,z1,z2,z32,z3,z8,z5]),(0,[z33,z6,z1,z2,z3,z8,z5]),(0,[z30,z6,z34,z1,z2,z3,z8])],[(0,[z6,z1,z35,z2,z3,z8,z5]),(0,[z36,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z37,z5]),(0,[z6,z1,z2,z3,z8,z38,z5]),(0,[z6,z1,z39,z2,z3,z8,z40]),(0,[z6,z1,z2,z3,z8,z41,z5]),(0,[z30,z6,z1,z2,z3,z8,z26])],[(0,[z6,z6,z1,z2,z3,z8,z5]),(0,[z42,z6,z1,z2,z3,z8,z5]),(0,[z43,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z44,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z45,z8,z5])],[(0,[z46,z1,z47,z2,z3,z8,z5]),(0,[z30,z6,z48,z1,z2,z3,z8]),(0,[z6,z1,z2,z3,z49,z8,z5]),(0,[z33,z6,z1,z2,z50,z3,z8]),(0,[z6,z51,z1,z2,z50,z3,z8])],[(0,[z52,z6,z1,z2,z3,z8,z5]),(0,[z30,z6,z1,z2,z3,z8,z41]),(0,[z6,z1,z2,z3,z53,z8,z5])],[(0,[z6,z9,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z54,z3,z8,z5]),(0,[z55,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z56,z5]),(0,[z57,z6,z1,z2,z3,z8,z18])]],
   [[(0,[z30,z6,z46,z1,z2,z3,z8])],[(0,[z6,z1,z2,z3,z58,z8,z5]),(0,[z6,z1,z2,z3,z59,z8,z26])],[(0,[z6,z1,z2,z3,z60,z8,z5]),(0,[z6,z2,z61,z62,z3,z8,z5]),(0,[z6,z1,z2,z63,z3,z8,z5]),(0,[z64,z6,z1,z65,z2,z8,z5]),(0,[z0,z6,z1,z2,z3,z8,z5]),(0,[z66,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z5,z67]),(0,[z6,z1,z14,z2,z68,z3,z8])],[(1,[z69,z1,z2,z3,z8,z70])],[(0,[z6,z1,z2,z3,z8,z71,z5]),(0,[z6,z1,z72,z2,z73,z3,z8]),(0,[z6,z1,z14,z2,z3,z74,z8]),(0,[z6,z1,z14,z75,z2,z3,z8]),(0,[z30,z6,z1,z14,z2,z3,z8]),(0,[z30,z6,z1,z2,z3,z8,z76])],[(0,[z0,z6,z1,z2,z50,z3,z8]),(0,[z6,z1,z2,z3,z77,z8,z5]),(0,[z6,z1,z2,z3,z78,z8,z5]),(0,[z79,z6,z1,z2,z3,z8,z5]),(1,[z6,z1,z14,z3,z8,z41]),(0,[z6,z16,z1,z2,z3,z76,z5]),(0,[z80,z6,z1,z2,z3,z8,z5])],[(0,[z6,z1,z2,z50,z3,z8,z31]),(0,[z6,z1,z2,z3,z81,z8,z5]),(0,[z6,z82,z1,z2,z3,z8,z5])],[(0,[z30,z6,z83,z1,z2,z3,z8]),(0,[z6,z1,z2,z3,z84,z8,z5]),(0,[z6,z1,z2,z3,z8,z85,z5]),(0,[z6,z1,z2,z50,z3,z8,z26])]],
   [[(0,[z6,z1,z86,z2,z3,z8,z5]),(0,[z6,z1,z2,z87,z3,z8,z5]),(0,[z88,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z89,z5]),(0,[z6,z90,z1,z2,z3,z8,z5])],[(0,[z91,z6,z1,z2,z3,z8,z5]),(0,[z92,z6,z1,z2,z3,z8,z5]),(0,[z30,z6,z1,z93,z2,z3,z8]),(0,[z6,z1,z2,z3,z94,z8,z5]),(0,[z6,z1,z2,z3,z8,z26,z18])],[(0,[z95,z6,z1,z2,z3,z8,z5]),(0,[z6,z96,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z97,z50,z3,z8]),(0,[z6,z1,z2,z50,z3,z8,z41])],[(0,[z98,z6,z1,z2,z3,z8,z5]),(0,[z6,z9,z1,z2,z3,z99,z5]),(0,[z6,z1,z2,z100,z3,z8,z5])],[(0,[z101,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z102,z3,z8,z5]),(0,[z103,z6,z1,z2,z3,z4,z5]),(0,[z6,z1,z2,z73,z50,z3,z8]),(0,[z6,z1,z2,z3,z8,z5,z104]),(0,[z30,z6,z1,z14,z3,z8,z5])],[(0,[z95,z6,z1,z2,z50,z3,z8]),(0,[z6,z48,z1,z73,z3,z8,z5]),(0,[z6,z1,z2,z74,z8,z76,z5]),(0,[z6,z1,z2,z3,z8,z105,z5]),(0,[z22,z106,z1,z2,z3,z8,z5]),(1,[z6,z1,z2,z107,z8,z18]),(0,[z6,z1,z2,z108,z3,z8,z5])],[(0,[z6,z1,z109,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z110,z5]),(0,[z57,z6,z1,z2,z3,z8,z5])],[(0,[z111,z1,z2,z62,z3,z8,z5]),(0,[z6,z1,z2,z3,z112,z8,z5]),(0,[z106,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z65,z2,z3,z8,z5])]],
   [[(0,[z0,z6,z1,z2,z3,z8,z113]),(0,[z6,z1,z114,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z115,z5]),(0,[z6,z1,z2,z50,z3,z8,z76]),(0,[z116,z6,z1,z2,z3,z8,z5])],[(0,[z6,z1,z2,z3,z8,z117,z5]),(0,[z95,z28,z1,z2,z3,z8,z5]),(0,[z6,z118,z1,z2,z62,z3,z8]),(0,[z119,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z5,z120]),(0,[z30,z6,z1,z2,z121,z3,z8])],[(0,[z122,z6,z1,z2,z3,z8,z5]),(0,[z6,z83,z1,z2,z3,z8,z5]),(0,[z123,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z65,z2,z50,z3,z8])],[(0,[z124,z125,z1,z2,z3,z8,z5]),(0,[z6,z48,z1,z2,z3,z8,z5]),(0,[z126,z6,z1,z2,z3,z8,z5])],[(0,[z6,z1,z2,z3,z8,z127,z5]),(0,[z124,z91,z6,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z5,z128]),(0,[z6,z1,z2,z3,z74,z8,z5]),(0,[z33,z30,z6,z1,z2,z3,z8])],[(0,[z6,z129,z1,z2,z3,z8,z5]),(1,[z130,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z131,z8,z5]),(0,[z6,z83,z1,z2,z50,z3,z8]),(0,[z6,z1,z2,z3,z8,z132,z5]),(0,[z6,z1,z2,z3,z8,z133,z5]),(0,[z6,z1,z2,z3,z134,z5,z26])],[(0,[z6,z1,z2,z3,z135,z8,z5]),(0,[z95,z6,z1,z62,z3,z8,z5]),(0,[z6,z1,z2,z50,z3,z8,z70]),(0,[z6,z136,z1,z2,z3,z8,z5])],[(0,[z6,z1,z2,z3,z8,z137,z5]),(0,[z6,z1,z2,z3,z138,z8,z5]),(0,[z6,z1,z2,z139,z3,z8,z5]),(0,[z6,z1,z140,z2,z3,z8,z5]),(1,[z6,z1,z2,z3,z8,z141]),(0,[z6,z1,z2,z3,z8,z76,z5])]],
   [[(0,[z6,z1,z2,z142,z3,z8,z5]),(0,[z6,z9,z1,z2,z3,z10,z5]),(0,[z6,z1,z65,z2,z121,z8,z5]),(0,[z6,z16,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z143,z5])],[(0,[z6,z1,z144,z2,z3,z8,z5]),(0,[z103,z6,z1,z2,z3,z8,z5]),(0,[z145,z6,z1,z2,z3,z8,z5]),(0,[z69,z6,z1,z2,z3,z8,z5]),(0,[z146,z6,z1,z2,z3,z8,z5]),(1,[z6,z1,z2,z24,z59,z5]),(0,[z6,z1,z147,z2,z3,z8,z5])],[(0,[z6,z1,z2,z148,z3,z8,z5]),(0,[z6,z1,z2,z149,z3,z8,z5]),(0,[z6,z1,z39,z2,z3,z8,z5]),(0,[z6,z150,z1,z2,z3,z8,z5])],[(0,[z6,z1,z2,z3,z151,z8,z5]),(0,[z6,z1,z2,z62,z3,z8,z5]),(0,[z6,z1,z2,z152,z3,z8,z5]),(0,[z6,z153,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z154,z8,z5]),(0,[z6,z1,z2,z3,z8,z5,z155]),(0,[z33,z6,z1,z2,z3,z156,z5]),(0,[z6,z1,z2,z3,z8,z17,z5]),(0,[z6,z16,z1,z2,z50,z3,z8])],[(0,[z6,z1,z14,z2,z3,z8,z40]),(0,[z6,z1,z2,z3,z8,z157,z5])],[(0,[z6,z1,z158,z2,z3,z8,z5]),(0,[z6,z1,z2,z159,z3,z8,z5]),(0,[z160,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z161,z8,z5]),(0,[z6,z1,z2,z3,z99,z8,z5]),(0,[z6,z2,z3,z99,z8,z10,z5]),(0,[z6,z1,z2,z50,z121,z3,z8])],[(0,[z6,z1,z2,z62,z50,z3,z8]),(0,[z6,z1,z2,z162,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z163,z5])],[(0,[z164,z6,z1,z2,z3,z8,z5]),(0,[z165,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z166,z2,z3,z8,z5]),(0,[z6,z1,z167,z2,z3,z8,z5]),(0,[z6,z168,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z97,z3,z8,z26]),(0,[z6,z1,z2,z3,z8,z5,z169]),(0,[z6,z16,z170,z2,z3,z8,z5])]],
   [[(0,[z171,z6,z1,z2,z3,z8,z5]),(0,[z6,z172,z1,z2,z3,z8,z5])],[(0,[z6,z1,z2,z3,z173,z8,z5]),(0,[z6,z1,z2,z3,z174,z8,z5]),(0,[z0,z6,z1,z75,z2,z3,z5]),(0,[z175,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z73,z3,z8,z26]),(0,[z176,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z177,z3,z8,z5]),(0,[z178,z6,z1,z2,z3,z8,z179]),(0,[z6,z1,z2,z3,z180,z8,z5]),(0,[z6,z1,z2,z50,z3,z8,z181]),(0,[z57,z6,z1,z2,z3,z182,z8])],[(0,[z6,z1,z2,z183,z3,z8,z5]),(1,[z124,z6,z73,z3,z8,z5]),(0,[z184,z6,z1,z2,z3,z8,z5]),(1,[z6,z1,z2,z3,z185,z8]),(0,[z6,z1,z2,z3,z59,z8,z186])],[(0,[z6,z1,z2,z183,z62,z8,z5]),(0,[z6,z1,z2,z3,z8,z187,z5]),(0,[z6,z1,z2,z3,z188,z8,z5])],[(0,[z95,z30,z6,z1,z2,z3,z8]),(0,[z6,z189,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z190,z3,z8,z5]),(0,[z6,z1,z191,z2,z3,z8,z5]),(0,[z6,z1,z65,z121,z3,z8,z5]),(0,[z6,z1,z2,z107,z8,z5,z18])],[(0,[z6,z1,z2,z192,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z193,z5])],[(0,[z6,z1,z2,z3,z194,z8,z5]),(0,[z6,z195,z1,z2,z3,z8,z5]),(0,[z196,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z197,z3,z8,z5]),(0,[z21,z6,z1,z2,z50,z3,z8]),(0,[z198,z6,z1,z2,z3,z8,z5])],[(0,[z95,z6,z1,z199,z3,z8,z5]),(0,[z6,z1,z2,z3,z200,z8,z5]),(0,[z6,z1,z2,z201,z3,z8,z5]),(1,[z6,z1,z2,z202,z3,z8]),(0,[z6,z1,z2,z50,z3,z5,z26])]],
   [[(0,[z203,z6,z1,z2,z3,z8,z5]),(0,[z91,z1,z2,z62,z3,z8,z5]),(0,[z204,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z205,z75,z2,z3,z8]),(0,[z30,z6,z1,z2,z3,z156,z8]),(0,[z6,z1,z2,z3,z206,z8,z5])],[(0,[z30,z207,z6,z1,z2,z3,z8]),(0,[z208,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z5,z209]),(0,[z6,z1,z2,z24,z3,z76,z5])],[(0,[z6,z210,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z211,z8,z5]),(0,[z6,z1,z14,z2,z3,z29,z8]),(0,[z6,z1,z2,z3,z8,z8,z5]),(0,[z6,z1,z2,z3,z8,z212,z5]),(0,[z6,z1,z2,z3,z156,z5,z26]),(0,[z6,z1,z213,z14,z2,z3,z8])],[(0,[z91,z6,z47,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z214,z8,z5]),(0,[z30,z6,z1,z2,z97,z3,z8]),(0,[z30,z6,z1,z2,z3,z8,z215])],[(1,[z122,z47,z2,z3,z8,z5]),(0,[z6,z1,z2,z216,z3,z8,z5]),(0,[z30,z6,z1,z2,z217,z3,z8]),(0,[z6,z1,z14,z2,z54,z3,z8]),(0,[z6,z1,z14,z2,z3,z8,z18]),(0,[z6,z1,z2,z50,z218,z3,z8])],[(0,[z6,z46,z1,z2,z3,z8,z5]),(0,[z219,z6,z1,z2,z3,z8,z5]),(1,[z6,z1,z75,z3,z156,z5])],[(0,[z220,z6,z1,z2,z3,z8,z5]),(0,[z1,z199,z2,z62,z3,z8,z5]),(0,[z64,z6,z1,z2,z50,z3,z8]),(0,[z6,z1,z221,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z156,z8,z222]),(0,[z223,z6,z1,z2,z3,z8,z5]),(0,[z6,z224,z1,z2,z3,z8,z5])],[(0,[z6,z1,z225,z2,z3,z8,z5]),(0,[z226,z6,z1,z2,z3,z8,z5]),(0,[z227,z6,z1,z2,z62,z8,z5]),(1,[z64,z1,z2,z29,z8,z5]),(0,[z6,z1,z2,z228,z3,z8,z5]),(0,[z6,z1,z2,z201,z3,z229,z8]),(0,[z6,z230,z1,z2,z3,z8,z5]),(0,[z231,z6,z1,z2,z3,z8,z5]),(0,[z21,z6,z1,z2,z3,z99,z5]),(0,[z6,z232,z1,z2,z3,z8,z5]),(0,[z233,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z234,z8,z5])]],
   [[(0,[z6,z1,z2,z3,z8,z5,z235]),(0,[z6,z1,z2,z3,z236,z8,z5]),(0,[z6,z1,z2,z3,z8,z26,z169]),(0,[z6,z1,z2,z3,z182,z8,z179]),(0,[z6,z1,z2,z3,z237,z8,z5]),(0,[z6,z1,z2,z3,z238,z8,z5])],[(0,[z30,z91,z6,z1,z2,z3,z8]),(1,[z95,z1,z62,z3,z8,z5]),(0,[z6,z1,z2,z239,z3,z8,z5]),(0,[z6,z240,z1,z2,z3,z8,z5]),(0,[z241,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z242,z5])],[(0,[z6,z1,z2,z243,z3,z8,z5]),(0,[z6,z1,z2,z244,z3,z8,z5]),(1,[z6,z1,z2,z3,z8,z245]),(0,[z57,z6,z1,z2,z107,z8,z5]),(1,[z6,z1,z2,z50,z3,z26])],[(0,[z246,z6,z1,z2,z3,z8,z5]),(0,[z1,z2,z62,z3,z29,z8,z5]),(0,[z111,z6,z1,z2,z3,z8,z5]),(0,[z6,z247,z2,z3,z8,z5,z169]),(0,[z22,z248,z1,z2,z3,z8,z5]),(1,[z249,z6,z1,z2,z3,z8]),(0,[z6,z1,z14,z2,z2,z3,z8])],[(0,[z6,z1,z2,z250,z3,z8,z5]),(0,[z6,z251,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z252,z8,z5])],[(0,[z253,z6,z1,z2,z3,z8,z5]),(0,[z6,z254,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z4,z26]),(0,[z6,z83,z1,z2,z97,z8,z5]),(0,[z30,z6,z9,z1,z2,z3,z8]),(0,[z6,z1,z2,z255,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z179,z18]),(0,[z6,z1,z256,z2,z3,z8,z5])],[(0,[z6,z257,z1,z2,z3,z8,z5]),(0,[z6,z1,z258,z2,z3,z8,z5]),(0,[z30,z103,z6,z1,z2,z3,z8]),(0,[z30,z69,z6,z1,z2,z3,z8]),(0,[z6,z1,z2,z3,z8,z18,z169])],[(0,[z6,z1,z259,z2,z3,z8,z5])]],
   [[(0,[z6,z1,z2,z3,z8,z5,z260]),(0,[z6,z1,z2,z3,z261,z8,z5]),(0,[z6,z1,z2,z3,z8,z262,z5])],[(0,[z6,z1,z2,z3,z8,z5,z263]),(0,[z6,z9,z1,z2,z3,z8,z245]),(0,[z30,z6,z1,z2,z3,z8,z179]),(2,[z6,z1,z2,z3,z215]),(0,[z30,z6,z1,z2,z3,z134,z8])],[(0,[z91,z46,z1,z2,z3,z8,z5]),(0,[z264,z6,z1,z2,z3,z8,z5]),(1,[z103,z1,z2,z3,z229,z5]),(0,[z6,z1,z2,z265,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z266,z5])],[(1,[z6,z1,z2,z3,z8,z5]),(0,[z267,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z268,z5]),(0,[z6,z1,z2,z3,z269,z8,z5]),(0,[z6,z1,z93,z2,z50,z3,z8]),(0,[z21,z6,z1,z2,z3,z8,z26]),(0,[z178,z6,z2,z3,z8,z179,z5]),(1,[z6,z1,z2,z3,z8,z270]),(0,[z6,z1,z14,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z271,z8,z5])],[(0,[z272,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z5,z273]),(0,[z6,z1,z2,z3,z8,z31,z26]),(0,[z6,z1,z2,z121,z3,z8,z26]),(0,[z6,z1,z2,z3,z238,z59,z8]),(1,[z198,z6,z1,z2,z3,z8])],[(0,[z6,z1,z2,z3,z8,z274,z5]),(0,[z6,z1,z2,z3,z8,z275,z5]),(0,[z276,z6,z1,z2,z3,z8,z5])],[(0,[z277,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z278,z5]),(0,[z6,z1,z279,z2,z3,z8,z5]),(0,[z6,z247,z1,z2,z3,z8,z179]),(0,[z6,z1,z2,z3,z8,z280,z5]),(1,[z6,z1,z2,z50,z3,z8])],[(0,[z111,z1,z2,z87,z3,z8,z5]),(0,[z281,z103,z6,z1,z2,z3,z5]),(0,[z282,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z283,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z284,z8,z5]),(0,[z30,z6,z1,z2,z3,z215,z5]),(0,[z6,z1,z2,z24,z50,z3,z8])]],
   [[(0,[z6,z1,z2,z3,z29,z8,z26]),(0,[z69,z6,z1,z2,z3,z8,z70]),(0,[z276,z6,z1,z2,z50,z3,z8])],[(1,[z43,z6,z1,z2,z3,z5]),(0,[z30,z6,z1,z2,z24,z3,z8]),(0,[z6,z1,z2,z3,z285,z8,z5])],[(0,[z6,z1,z2,z3,z229,z8,z5]),(0,[z286,z6,z1,z2,z3,z8,z5]),(0,[z287,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z288,z3,z8,z5]),(1,[z6,z170,z2,z3,z8,z5]),(0,[z281,z6,z1,z2,z3,z134,z5])],[(1,[z264,z6,z1,z2,z3,z5]),(0,[z64,z6,z1,z2,z3,z8,z26]),(0,[z6,z1,z14,z2,z3,z229,z8]),(0,[z6,z1,z2,z3,z8,z10,z5])],[(1,[z6,z1,z2,z3,z8,z289]),(0,[z6,z290,z1,z2,z3,z8,z5]),(0,[z6,z2,z3,z74,z8,z10,z5]),(0,[z21,z6,z1,z14,z2,z3,z8]),(0,[z6,z1,z2,z3,z8,z179,z5]),(0,[z6,z291,z1,z2,z3,z8,z5])],[(0,[z64,z30,z6,z1,z2,z3,z8]),(1,[z6,z1,z2,z3,z8,z292]),(0,[z6,z9,z1,z2,z50,z3,z8]),(0,[z178,z6,z1,z2,z3,z8,z5]),(0,[z6,z293,z1,z2,z3,z8,z5]),(0,[z6,z294,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z50,z3,z134,z8])],[(1,[z91,z46,z2,z3,z8,z5]),(0,[z295,z6,z1,z2,z3,z8,z5]),(1,[z6,z1,z2,z3,z8,z296]),(0,[z6,z1,z2,z3,z8,z40,z5]),(0,[z6,z1,z297,z2,z3,z8,z5])],[(0,[z124,z122,z6,z2,z3,z8,z5]),(0,[z6,z1,z2,z298,z3,z8,z5]),(0,[z299,z6,z1,z14,z2,z3,z8]),(0,[z6,z1,z14,z2,z3,z59,z8])]],
   [[(0,[z6,z300,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z301,z3,z8,z5]),(0,[z6,z1,z2,z3,z302,z8,z5]),(0,[z66,z6,z1,z2,z50,z3,z8]),(0,[z6,z1,z303,z2,z3,z8,z5]),(0,[z6,z1,z2,z24,z59,z8,z5])],[(1,[z6,z1,z2,z3,z8,z113]),(1,[z6,z1,z2,z3,z8,z304])],[(0,[z6,z1,z2,z3,z8,z5,z5]),(0,[z6,z1,z2,z3,z8,z5,z270]),(0,[z305,z6,z1,z2,z3,z8,z5]),(0,[z6,z306,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z26,z181]),(0,[z6,z307,z1,z2,z3,z8,z5])],[(0,[z6,z1,z2,z3,z308,z8,z5]),(0,[z6,z1,z2,z3,z8,z5,z309]),(0,[z6,z1,z2,z310,z3,z8,z5])],[(0,[z64,z6,z1,z14,z2,z3,z8]),(0,[z311,z6,z1,z14,z2,z3,z8])],[(0,[z111,z6,z1,z65,z2,z8,z5]),(0,[z6,z1,z2,z3,z99,z76,z5]),(0,[z312,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z156,z8,z26])],[(0,[z6,z1,z1,z2,z3,z8,z5]),(0,[z124,z130,z1,z2,z3,z8,z5]),(1,[z6,z1,z2,z3,z313,z5]),(0,[z6,z1,z14,z2,z3,z182,z8]),(0,[z57,z6,z1,z2,z182,z8,z5])],[(0,[z91,z6,z1,z2,z50,z3,z8]),(0,[z0,z6,z1,z2,z3,z8,z268]),(0,[z6,z1,z2,z3,z314,z8,z5]),(0,[z6,z1,z2,z3,z8,z315,z5]),(0,[z6,z1,z2,z3,z316,z8,z5])]],
   [[(0,[z6,z1,z14,z199,z2,z3,z8]),(0,[z6,z1,z317,z2,z3,z8,z5]),(0,[z318,z6,z1,z2,z3,z8,z5]),(0,[z30,z6,z1,z3,z8,z5,z181])],[(0,[z6,z319,z1,z2,z3,z8,z5]),(0,[z320,z6,z1,z2,z3,z8,z5]),(0,[z321,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z322,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z26,z323]),(0,[z6,z1,z2,z100,z50,z3,z8])],[(0,[z30,z6,z1,z2,z87,z3,z8]),(0,[z33,z0,z6,z1,z2,z3,z5]),(0,[z22,z6,z1,z2,z3,z8,z5])],[(0,[z91,z28,z1,z2,z3,z8,z5]),(0,[z6,z324,z1,z2,z3,z8,z5]),(1,[z111,z1,z2,z87,z8,z5]),(0,[z6,z1,z14,z2,z3,z8,z169]),(0,[z325,z6,z1,z2,z3,z8,z5]),(0,[z281,z6,z1,z2,z3,z8,z5])],[(0,[z28,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z5,z292]),(0,[z6,z1,z2,z24,z3,z8,z26]),(0,[z57,z6,z1,z2,z50,z3,z8])],[(0,[z6,z1,z2,z3,z326,z8,z5]),(0,[z6,z1,z2,z3,z327,z8,z5]),(0,[z33,z6,z1,z2,z3,z8,z26]),(0,[z6,z1,z2,z3,z8,z328,z5]),(1,[z30,z6,z1,z2,z3,z8])],[(0,[z30,z6,z1,z2,z3,z8,z4]),(0,[z6,z1,z14,z2,z73,z3,z8]),(0,[z6,z1,z2,z329,z3,z8,z5]),(0,[z21,z6,z83,z2,z3,z8,z5]),(0,[z30,z6,z1,z2,z3,z99,z8]),(0,[z6,z1,z2,z330,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z41,z26]),(0,[z281,z6,z1,z2,z50,z3,z8]),(0,[z6,z1,z2,z50,z3,z8,z8])],[(0,[z6,z1,z2,z3,z8,z5,z331]),(0,[z28,z6,z1,z2,z50,z3,z8]),(0,[z332,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z3,z8,z5]),(0,[z333,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z334,z2,z3,z8,z5]),(0,[z6,z335,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z45,z8,z26]),(0,[z249,z6,z1,z75,z2,z3,z8]),(0,[z6,z1,z2,z336,z3,z8,z5]),(0,[z6,z1,z2,z218,z3,z8,z5])]],
   [[(0,[z122,z6,z1,z2,z50,z3,z8]),(0,[z6,z1,z2,z3,z8,z5,z113]),(0,[z6,z1,z2,z3,z8,z5,z304]),(0,[z30,z6,z1,z303,z2,z3,z8])],[(0,[z6,z1,z2,z3,z8,z337,z5]),(1,[z6,z1,z338,z2,z3,z8]),(0,[z339,z6,z1,z2,z3,z8,z5]),(0,[z6,z48,z1,z2,z50,z3,z8]),(0,[z6,z1,z340,z2,z3,z8,z5]),(0,[z282,z30,z6,z1,z2,z3,z8])],[(0,[z6,z9,z1,z2,z3,z8,z26]),(0,[z6,z1,z2,z3,z8,z341,z5]),(0,[z6,z342,z1,z2,z3,z8,z5])],[(0,[z6,z1,z2,z3,z8,z343,z5]),(0,[z6,z1,z199,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z185,z8,z5]),(0,[z6,z1,z2,z344,z3,z8,z5]),(0,[z6,z34,z1,z2,z3,z8,z5])],[(0,[z6,z1,z345,z2,z3,z8,z5]),(0,[z66,z6,z1,z2,z3,z8,z31]),(1,[z6,z1,z2,z3,z8,z346]),(0,[z6,z1,z2,z3,z8,z5,z347])],[(0,[z348,z6,z2,z62,z3,z8,z5]),(0,[z28,z6,z1,z2,z3,z8,z289]),(0,[z0,z6,z1,z2,z3,z8,z26]),(0,[z66,z6,z1,z2,z3,z8,z26]),(0,[z6,z1,z349,z2,z3,z8,z5]),(0,[z178,z6,z1,z2,z3,z8,z169]),(0,[z6,z1,z2,z3,z8,z5,z350]),(0,[z6,z1,z23,z14,z2,z3,z8])],[(0,[z6,z1,z2,z3,z8,z351,z5]),(0,[z33,z6,z1,z14,z2,z3,z8]),(0,[z6,z1,z2,z3,z352,z8,z5]),(0,[z6,z1,z2,z344,z50,z3,z8])],[(0,[z353,z6,z1,z2,z3,z8,z5]),(1,[z28,z1,z199,z3,z8,z5]),(0,[z103,z6,z1,z2,z50,z3,z8]),(0,[z69,z6,z1,z2,z50,z3,z8]),(0,[z66,z30,z6,z1,z2,z3,z8]),(0,[z6,z1,z2,z24,z97,z8,z5]),(0,[z354,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z205,z2,z3,z8,z5]),(0,[z146,z6,z1,z2,z50,z3,z8])]],
   [[(0,[z28,z6,z1,z62,z3,z8,z5]),(0,[z6,z1,z2,z3,z355,z8,z5]),(0,[z0,z6,z1,z2,z3,z229,z5]),(0,[z79,z6,z1,z2,z3,z8,z26])],[(0,[z6,z1,z14,z2,z62,z3,z8]),(0,[z356,z6,z1,z2,z3,z8,z5])],[(0,[z6,z1,z2,z50,z3,z8,z4]),(0,[z6,z1,z14,z2,z3,z8,z70]),(0,[z6,z1,z2,z50,z3,z99,z8]),(0,[z6,z247,z1,z2,z3,z8,z5]),(0,[z357,z6,z1,z2,z3,z8,z5])],[(0,[z6,z1,z2,z87,z3,z8,z26]),(0,[z6,z1,z2,z3,z8,z5,z358]),(0,[z6,z359,z1,z2,z3,z8,z5]),(0,[z6,z9,z1,z14,z2,z3,z8]),(0,[z6,z1,z2,z3,z8,z360,z5]),(0,[z361,z6,z1,z2,z3,z8,z5])],[(0,[z30,z122,z6,z1,z2,z3,z8]),(0,[z91,z6,z1,z2,z3,z8,z26]),(0,[z6,z1,z2,z3,z8,z362,z5])],[(0,[z95,z6,z1,z2,z3,z8,z26]),(0,[z363,z6,z1,z2,z3,z8,z5]),(1,[z6,z247,z2,z3,z8,z169]),(0,[z364,z6,z1,z2,z3,z8,z5]),(0,[z164,z6,z1,z2,z50,z3,z8])],[(0,[z0,z6,z1,z14,z2,z3,z8]),(0,[z6,z1,z2,z3,z365,z8,z5]),(0,[z66,z6,z1,z14,z2,z3,z8]),(0,[z6,z1,z2,z366,z3,z8,z5]),(0,[z367,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z368,z8,z5]),(0,[z6,z1,z2,z369,z3,z8,z5]),(0,[z370,z6,z1,z2,z3,z8,z5]),(0,[z98,z6,z1,z2,z3,z8,z26])],[(0,[z371,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z372,z5])]],
   [[(0,[z6,z1,z2,z373,z3,z8,z5]),(0,[z125,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z374,z2,z3,z8,z5])],[(0,[z6,z1,z2,z3,z375,z8,z5]),(0,[z103,z0,z1,z2,z3,z8,z5]),(0,[z30,z6,z1,z2,z3,z74,z8]),(0,[z6,z1,z2,z3,z8,z5,z141]),(0,[z30,z6,z1,z75,z2,z3,z8]),(0,[z57,z6,z1,z2,z3,z8,z26]),(0,[z6,z1,z2,z376,z3,z8,z5])],[(0,[z22,z111,z6,z1,z2,z8,z5]),(0,[z6,z1,z65,z2,z3,z8,z26]),(0,[z6,z1,z2,z121,z3,z237,z8]),(0,[z6,z1,z75,z2,z3,z8,z5]),(0,[z6,z82,z1,z14,z2,z3,z8]),(0,[z6,z1,z14,z3,z8,z41,z5])],[(0,[z6,z1,z2,z3,z8,z5,z346]),(1,[z6,z1,z2,z3,z8,z38]),(0,[z6,z1,z2,z377,z3,z8,z5]),(0,[z57,z30,z6,z1,z2,z3,z8]),(0,[z378,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z192,z50,z3,z8])],[(0,[z6,z1,z2,z379,z3,z8,z5]),(0,[z380,z6,z1,z2,z3,z8,z5]),(0,[z1,z2,z87,z3,z29,z8,z5]),(0,[z66,z6,z1,z2,z3,z8,z70]),(0,[z6,z381,z1,z2,z3,z8,z5]),(0,[z30,z6,z381,z1,z2,z3,z8]),(0,[z6,z1,z2,z197,z50,z3,z8])],[(0,[z122,z6,z1,z2,z3,z8,z26]),(0,[z91,z6,z1,z14,z2,z3,z8]),(0,[z6,z83,z1,z2,z3,z8,z26]),(0,[z281,z30,z6,z1,z2,z3,z8]),(0,[z6,z1,z14,z2,z3,z8,z181])],[(0,[z95,z6,z1,z14,z2,z3,z8]),(0,[z6,z1,z382,z2,z3,z8,z5]),(0,[z124,z6,z1,z73,z3,z8,z5]),(0,[z6,z48,z1,z2,z3,z8,z26]),(1,[z22,z6,z1,z45,z8,z5]),(0,[z6,z383,z1,z2,z3,z8,z5])],[(0,[z6,z1,z384,z2,z3,z8,z5]),(0,[z1,z2,z3,z8,z31,z5,z70]),(0,[z6,z385,z1,z2,z3,z8,z5]),(0,[z6,z381,z1,z2,z50,z3,z8]),(0,[z6,z1,z2,z3,z74,z8,z26]),(0,[z281,z6,z1,z2,z3,z40,z5]),(0,[z30,z6,z16,z1,z2,z3,z8]),(0,[z6,z1,z2,z3,z8,z386,z5])]],
   [[(0,[z6,z1,z47,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z5,z387]),(0,[z388,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z389,z3,z8,z5]),(0,[z6,z1,z2,z3,z390,z8,z5]),(1,[z6,z1,z205,z2,z3,z8])],[(0,[z227,z6,z1,z2,z3,z8,z5]),(0,[z28,z6,z1,z199,z3,z8,z5]),(0,[z6,z1,z2,z391,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z5,z70]),(0,[z6,z1,z65,z2,z45,z8,z5]),(0,[z6,z1,z2,z392,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z393,z5]),(0,[z6,z1,z2,z394,z3,z8,z5])],[(0,[z6,z1,z2,z395,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z289,z5]),(1,[z178,z6,z2,z3,z8,z179]),(0,[z6,z1,z2,z3,z8,z76,z26])],[(0,[z6,z46,z1,z2,z50,z3,z8]),(0,[z64,z111,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z396,z3,z8,z5]),(0,[z69,z6,z1,z2,z3,z8,z31]),(0,[z6,z1,z2,z3,z8,z397,z5]),(0,[z6,z1,z14,z2,z3,z398,z8]),(0,[z6,z16,z1,z2,z3,z8,z26]),(0,[z399,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z143,z26]),(0,[z6,z1,z2,z3,z8,z26,z26])],[(0,[z6,z1,z2,z3,z8,z400,z5]),(1,[z6,z1,z2,z3,z8,z401]),(0,[z6,z402,z1,z2,z3,z8,z5]),(0,[z69,z6,z1,z2,z3,z8,z26]),(0,[z124,z6,z1,z2,z3,z8,z5]),(0,[z403,z6,z1,z2,z3,z8,z5]),(1,[z6,z1,z2,z3,z404,z5]),(0,[z6,z1,z2,z3,z405,z8,z5]),(0,[z33,z6,z1,z3,z8,z40,z5]),(0,[z281,z6,z1,z2,z3,z156,z5]),(0,[z6,z1,z2,z107,z3,z8,z18])],[(0,[z64,z6,z1,z2,z87,z8,z5]),(0,[z30,z6,z1,z2,z3,z8,z169]),(0,[z6,z406,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z407,z5])],[(0,[z122,z6,z1,z14,z2,z3,z8]),(0,[z6,z1,z2,z62,z3,z8,z26]),(0,[z64,z6,z1,z2,z29,z8,z5]),(0,[z6,z83,z1,z14,z2,z3,z8])],[(0,[z6,z48,z1,z14,z2,z3,z8]),(0,[z6,z381,z1,z2,z3,z8,z296]),(0,[z6,z408,z1,z2,z3,z8,z5]),(1,[z6,z1,z2,z3,z8,z222]),(0,[z6,z1,z2,z202,z3,z156,z8]),(0,[z6,z1,z2,z50,z3,z156,z8]),(0,[z126,z6,z1,z14,z2,z3,z8]),(0,[z6,z1,z2,z3,z8,z157,z26])]],
   [[(0,[z91,z6,z46,z2,z3,z8,z5]),(0,[z1,z2,z3,z229,z8,z4,z5]),(0,[z6,z48,z1,z2,z3,z8,z409]),(0,[z6,z1,z2,z3,z99,z8,z26]),(0,[z6,z1,z14,z2,z3,z45,z8])],[(0,[z410,z6,z1,z2,z3,z8,z5]),(0,[z111,z6,z1,z2,z50,z3,z8]),(0,[z6,z1,z2,z3,z411,z8,z5]),(0,[z6,z1,z2,z3,z8,z412,z5]),(1,[z30,z6,z1,z2,z3,z215]),(0,[z6,z1,z2,z3,z8,z413,z5])],[(0,[z6,z1,z2,z3,z8,z414,z5]),(0,[z6,z415,z1,z2,z3,z8,z5]),(0,[z6,z381,z1,z2,z3,z8,z304]),(0,[z6,z1,z2,z416,z3,z8,z5]),(1,[z6,z1,z2,z3,z417,z8]),(0,[z6,z247,z1,z2,z3,z8,z169]),(0,[z6,z1,z14,z65,z2,z3,z8]),(0,[z6,z1,z2,z3,z418,z8,z5]),(0,[z6,z16,z1,z2,z3,z59,z5]),(0,[z164,z6,z1,z2,z3,z8,z26]),(0,[z6,z1,z2,z50,z3,z316,z8])],[(0,[z419,z6,z1,z2,z3,z8,z5]),(1,[z6,z118,z1,z2,z3,z8]),(0,[z6,z1,z2,z420,z3,z8,z5]),(0,[z103,z6,z1,z75,z2,z3,z5]),(0,[z6,z1,z2,z421,z3,z8,z5]),(0,[z422,z6,z1,z2,z3,z8,z5]),(0,[z423,z6,z1,z2,z3,z8,z5])],[(0,[z6,z1,z2,z424,z3,z8,z5]),(0,[z6,z1,z2,z3,z425,z8,z5]),(0,[z33,z6,z1,z2,z3,z8,z426]),(0,[z164,z30,z6,z1,z2,z3,z8]),(0,[z6,z1,z2,z3,z8,z5,z181]),(0,[z6,z16,z1,z14,z2,z3,z8])],[(0,[z111,z28,z1,z2,z3,z8,z5]),(0,[z0,z6,z1,z2,z3,z5,z26]),(0,[z69,z6,z1,z14,z2,z3,z8]),(0,[z6,z1,z2,z3,z8,z427,z5]),(0,[z428,z6,z1,z2,z3,z8,z5])],[(0,[z6,z1,z2,z63,z62,z3,z5]),(0,[z429,z6,z1,z2,z3,z8,z5])],[(0,[z430,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z431,z5]),(0,[z6,z381,z1,z2,z3,z313,z5]),(0,[z432,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z14,z2,z3,z8,z10])]],
   [[(0,[z6,z1,z2,z3,z8,z433,z5]),(0,[z6,z1,z2,z3,z8,z434,z5]),(0,[z435,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z296,z5]),(0,[z436,z6,z1,z2,z3,z8,z5])],[(0,[z122,z6,z46,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z437,z8,z5]),(0,[z6,z1,z2,z3,z8,z438,z5]),(0,[z439,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z99,z8,z346]),(0,[z30,z6,z1,z2,z3,z8,z40]),(0,[z6,z1,z14,z2,z50,z3,z8]),(0,[z6,z1,z2,z3,z440,z8,z5]),(0,[z198,z6,z1,z2,z3,z8,z26])],[(0,[z6,z1,z2,z3,z8,z5,z441]),(1,[z103,z6,z1,z2,z3,z26]),(0,[z6,z1,z2,z3,z8,z26,z70]),(0,[z22,z6,z1,z3,z45,z8,z5])],[(0,[z6,z1,z2,z3,z442,z8,z5]),(0,[z6,z1,z2,z3,z8,z5,z401]),(0,[z6,z1,z2,z3,z8,z5,z323]),(0,[z164,z6,z1,z14,z2,z3,z8]),(0,[z6,z1,z2,z107,z3,z8,z5])],[(0,[z6,z1,z2,z3,z8,z443,z5]),(0,[z6,z48,z1,z93,z3,z8,z5]),(0,[z444,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z97,z8,z76,z5]),(0,[z21,z6,z9,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z5,z245]),(0,[z6,z1,z2,z3,z8,z445,z5]),(0,[z6,z1,z14,z2,z107,z3,z8]),(0,[z446,z6,z1,z2,z3,z8,z5])],[(0,[z28,z1,z47,z2,z3,z8,z5]),(1,[z6,z1,z2,z3,z134,z26]),(0,[z6,z1,z2,z3,z8,z26,z447]),(0,[z6,z1,z2,z3,z8,z8,z26])],[(0,[z122,z1,z47,z2,z3,z8,z5]),(0,[z6,z1,z2,z448,z3,z8,z5]),(0,[z6,z449,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z450,z8,z5]),(0,[z6,z1,z75,z2,z3,z40,z5]),(0,[z6,z1,z2,z3,z8,z5,z222]),(0,[z6,z1,z2,z451,z3,z8,z5])],[(0,[z6,z1,z2,z3,z452,z8,z5])]],
   [[(0,[z453,z6,z1,z2,z3,z8,z5]),(0,[z22,z64,z6,z1,z2,z8,z5]),(0,[z6,z1,z454,z2,z3,z8,z5]),(1,[z6,z1,z2,z3,z8,z268]),(0,[z6,z83,z2,z97,z3,z8,z5]),(0,[z6,z1,z2,z50,z3,z8,z179]),(0,[z6,z1,z2,z3,z8,z455,z5]),(0,[z6,z456,z1,z2,z3,z8,z5])],[(0,[z1,z47,z2,z62,z3,z8,z5]),(0,[z457,z6,z1,z2,z3,z8,z5]),(0,[z6,z458,z1,z2,z3,z8,z5]),(0,[z223,z6,z1,z2,z3,z8,z26])],[(0,[z6,z1,z2,z3,z459,z8,z5]),(0,[z460,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z461,z2,z3,z8,z5])],[(0,[z6,z1,z462,z2,z3,z8,z5]),(1,[z21,z6,z2,z3,z99,z5]),(0,[z178,z6,z1,z2,z50,z3,z8]),(0,[z6,z1,z75,z2,z3,z156,z5]),(1,[z6,z1,z2,z3,z285,z5])],[(0,[z30,z6,z1,z47,z2,z3,z8]),(0,[z463,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z464,z5]),(1,[z6,z1,z2,z3,z465,z5]),(0,[z466,z6,z1,z2,z3,z8,z5]),(0,[z6,z83,z1,z2,z74,z8,z5]),(0,[z233,z30,z6,z1,z2,z3,z8]),(0,[z6,z1,z2,z3,z8,z26,z467])],[(1,[z6,z2,z61,z3,z8,z5]),(0,[z28,z6,z1,z2,z3,z8,z401]),(0,[z6,z1,z2,z50,z3,z8,z40])],[(0,[z6,z1,z2,z3,z8,z5,z468]),(0,[z111,z6,z1,z2,z3,z8,z26]),(0,[z6,z1,z2,z3,z8,z469,z5]),(0,[z69,z1,z2,z3,z8,z5,z70]),(0,[z6,z470,z1,z2,z3,z8,z5]),(0,[z249,z6,z1,z2,z3,z8,z5]),(0,[z241,z30,z6,z1,z2,z3,z8])],[(0,[z30,z6,z1,z2,z3,z29,z8]),(0,[z6,z1,z2,z3,z229,z8,z292]),(0,[z6,z471,z1,z2,z3,z8,z5]),(0,[z6,z381,z1,z2,z97,z8,z5]),(0,[z472,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z473,z3,z8,z5]),(1,[z30,z6,z1,z3,z8,z181]),(1,[z6,z16,z1,z2,z76,z5]),(0,[z6,z1,z474,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z475,z5])]],
   [[(0,[z6,z1,z2,z3,z476,z8,z5]),(1,[z6,z1,z2,z201,z3,z8]),(1,[z6,z381,z2,z74,z8,z5]),(0,[z6,z1,z75,z3,z156,z8,z5]),(0,[z6,z477,z16,z2,z3,z8,z5]),(0,[z6,z1,z478,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z479,z5])],[(0,[z30,z6,z1,z2,z3,z8,z18]),(0,[z249,z6,z1,z2,z50,z3,z8])],[],[(0,[z6,z1,z93,z2,z3,z8,z26]),(0,[z6,z1,z2,z3,z8,z480,z5]),(0,[z410,z30,z6,z1,z2,z3,z8]),(0,[z6,z1,z2,z68,z3,z8,z5])],[(0,[z6,z481,z1,z2,z3,z8,z5]),(0,[z103,z6,z1,z2,z3,z5,z26]),(0,[z6,z1,z2,z3,z482,z8,z5]),(0,[z483,z6,z1,z2,z3,z8,z5]),(0,[z6,z16,z1,z2,z24,z8,z5])],[(0,[z6,z1,z14,z2,z3,z8,z31]),(0,[z6,z2,z97,z3,z74,z8,z5])],[(0,[z6,z1,z14,z2,z3,z8,z26]),(0,[z6,z1,z2,z107,z3,z182,z8]),(1,[z6,z1,z2,z3,z8,z26]),(0,[z6,z484,z1,z2,z3,z8,z5])],[(0,[z111,z6,z1,z14,z2,z3,z8]),(1,[z125,z1,z2,z3,z8,z5]),(1,[z6,z1,z2,z3,z8,z397]),(0,[z6,z9,z1,z2,z3,z8,z480]),(0,[z6,z1,z2,z3,z182,z8,z5])]],
   [[(0,[z6,z1,z2,z485,z3,z8,z5]),(0,[z6,z1,z2,z486,z3,z8,z5]),(0,[z22,z6,z1,z2,z50,z3,z8]),(0,[z6,z1,z2,z3,z185,z45,z8]),(0,[z30,z6,z1,z2,z2,z3,z8]),(0,[z6,z1,z170,z2,z3,z8,z5])],[(0,[z6,z1,z2,z487,z3,z8,z5]),(0,[z6,z1,z14,z2,z3,z8,z41])],[(0,[z6,z1,z488,z2,z3,z8,z5]),(0,[z178,z6,z247,z2,z3,z8,z5]),(0,[z6,z248,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z426,z5]),(0,[z435,z30,z6,z1,z2,z3,z8]),(0,[z30,z6,z1,z2,z3,z285,z8]),(0,[z489,z6,z1,z2,z3,z8,z5]),(0,[z6,z490,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z491,z3,z8,z5]),(0,[z6,z1,z2,z3,z134,z8,z5]),(0,[z6,z1,z2,z3,z8,z492,z5])],[(0,[z6,z1,z2,z3,z493,z8,z5]),(0,[z6,z1,z2,z3,z8,z494,z5])],[(0,[z495,z6,z1,z2,z3,z8,z5]),(0,[z30,z28,z6,z1,z2,z3,z8]),(0,[z496,z6,z1,z2,z3,z8,z5])],[(0,[z497,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z498,z2,z3,z8,z5]),(0,[z6,z1,z2,z499,z3,z8,z5]),(0,[z6,z1,z2,z50,z3,z8,z18])],[(1,[z6,z1,z2,z183,z8,z5]),(0,[z500,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z10,z26]),(0,[z22,z6,z1,z2,z121,z8,z5]),(0,[z30,z6,z1,z2,z3,z418,z8]),(0,[z6,z1,z2,z24,z3,z59,z5]),(0,[z6,z1,z2,z3,z25,z8,z5])],[(0,[z6,z1,z2,z501,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z179,z26]),(1,[z6,z1,z14,z2,z3,z8]),(0,[z6,z1,z14,z14,z2,z3,z8]),(0,[z6,z1,z14,z2,z3,z502,z8]),(0,[z6,z1,z14,z2,z3,z8,z76]),(0,[z6,z503,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z504,z8,z5]),(0,[z6,z1,z2,z3,z8,z505,z5]),(1,[z6,z1,z506,z2,z3,z8])]],
   [[(0,[z299,z6,z1,z2,z3,z8,z5]),(1,[z6,z1,z498,z2,z3,z8]),(1,[z6,z1,z2,z3,z8,z409]),(0,[z507,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z508,z5]),(0,[z6,z9,z1,z2,z32,z8,z5]),(0,[z178,z6,z1,z2,z3,z8,z26]),(0,[z30,z6,z1,z2,z3,z8,z5]),(1,[z57,z6,z1,z2,z182,z8])],[(0,[z6,z1,z2,z509,z3,z8,z5]),(0,[z6,z1,z199,z2,z50,z3,z8]),(0,[z6,z1,z2,z50,z87,z3,z8]),(0,[z6,z1,z2,z3,z8,z5,z510]),(0,[z6,z1,z2,z3,z8,z40,z26]),(0,[z6,z1,z2,z3,z8,z511,z5]),(0,[z6,z1,z2,z3,z512,z8,z5])],[(0,[z30,z0,z6,z1,z2,z3,z8]),(0,[z103,z1,z2,z3,z229,z8,z5]),(1,[z66,z1,z2,z3,z8,z31]),(0,[z178,z30,z6,z1,z2,z3,z8]),(0,[z6,z1,z279,z14,z2,z3,z8])],[(0,[z6,z513,z1,z2,z3,z8,z5]),(0,[z514,z6,z1,z2,z3,z8,z5]),(0,[z295,z30,z6,z1,z2,z3,z8])],[(0,[z6,z1,z14,z93,z2,z3,z8]),(0,[z515,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z10,z76,z5])],[(0,[z6,z381,z1,z2,z3,z404,z5]),(0,[z6,z1,z516,z2,z3,z8,z5]),(0,[z311,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z217,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z5,z517]),(0,[z6,z1,z2,z3,z8,z518,z5]),(0,[z6,z1,z2,z3,z8,z519,z5]),(0,[z6,z1,z2,z3,z8,z5,z26])],[(0,[z6,z1,z2,z3,z8,z404,z5]),(0,[z21,z6,z2,z3,z74,z8,z5]),(1,[z6,z1,z2,z78,z8,z5]),(0,[z30,z6,z1,z2,z107,z3,z8]),(0,[z287,z6,z1,z14,z2,z3,z8]),(0,[z520,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z521,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z59,z8,z5])],[(0,[z6,z1,z2,z522,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z15,z5]),(0,[z6,z1,z2,z3,z8,z523,z5])]],
   [[(0,[z524,z6,z1,z2,z3,z8,z5]),(0,[z30,z6,z1,z2,z3,z229,z8]),(0,[z6,z247,z1,z2,z50,z3,z8]),(0,[z249,z30,z6,z1,z2,z3,z8])],[(0,[z6,z1,z2,z3,z8,z525,z5]),(0,[z6,z1,z2,z3,z8,z526,z5]),(0,[z6,z1,z527,z2,z3,z8,z5]),(0,[z178,z6,z1,z14,z2,z3,z8]),(0,[z528,z6,z1,z2,z3,z8,z5])],[(1,[z6,z1,z2,z63,z3,z5]),(0,[z6,z83,z381,z2,z3,z8,z5]),(0,[z312,z30,z6,z1,z2,z3,z8]),(0,[z529,z6,z1,z2,z3,z8,z5]),(0,[z6,z530,z1,z2,z3,z8,z5])],[(0,[z6,z1,z2,z3,z531,z8,z5]),(0,[z6,z1,z2,z3,z8,z532,z5]),(0,[z281,z0,z6,z1,z2,z3,z5]),(0,[z6,z1,z533,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z534,z5]),(0,[z6,z1,z2,z3,z535,z8,z5]),(0,[z6,z1,z2,z3,z8,z536,z5]),(0,[z537,z6,z1,z2,z3,z8,z5])],[(0,[z6,z1,z14,z2,z121,z3,z8]),(0,[z6,z538,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z202,z3,z8,z5]),(0,[z30,z6,z1,z2,z3,z59,z8]),(0,[z6,z1,z2,z50,z3,z8,z5])],[(0,[z6,z1,z2,z3,z8,z539,z5]),(0,[z6,z1,z2,z540,z3,z8,z5]),(0,[z6,z9,z1,z2,z78,z8,z5]),(0,[z6,z1,z2,z3,z417,z99,z8]),(0,[z22,z6,z1,z2,z3,z8,z26])],[(0,[z6,z1,z541,z2,z3,z8,z5]),(0,[z542,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z14,z2,z543,z3,z8]),(0,[z6,z544,z1,z2,z3,z8,z5]),(0,[z116,z6,z1,z2,z3,z8,z26]),(0,[z281,z6,z1,z2,z3,z8,z26])],[(0,[z6,z545,z1,z2,z3,z8,z5]),(0,[z28,z6,z1,z2,z3,z8,z26]),(0,[z6,z1,z2,z3,z8,z5,z409]),(0,[z21,z6,z2,z3,z99,z8,z5]),(0,[z6,z1,z2,z3,z182,z8,z169]),(0,[z22,z30,z6,z1,z2,z3,z8]),(1,[z6,z1,z516,z2,z3,z8]),(0,[z6,z1,z2,z3,z546,z8,z5]),(0,[z6,z1,z2,z3,z156,z8,z5])]],
   [[(0,[z91,z6,z93,z2,z3,z8,z5]),(0,[z547,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z5,z548]),(0,[z6,z1,z2,z3,z8,z549,z5]),(0,[z6,z1,z75,z2,z50,z3,z8])],[(0,[z6,z1,z2,z3,z550,z8,z5]),(0,[z6,z9,z2,z3,z8,z10,z5]),(0,[z6,z1,z2,z3,z551,z8,z5])],[(0,[z6,z552,z1,z2,z3,z8,z5]),(0,[z0,z6,z1,z2,z3,z4,z5]),(0,[z6,z48,z1,z2,z3,z8,z397]),(1,[z6,z1,z2,z3,z40,z26]),(0,[z6,z477,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z553,z5])],[(0,[z554,z6,z1,z2,z3,z8,z5]),(0,[z28,z1,z199,z2,z3,z8,z5]),(0,[z43,z6,z1,z2,z3,z31,z5]),(1,[z106,z1,z2,z3,z8,z5]),(0,[z30,z6,z1,z2,z3,z182,z8])],[(0,[z555,z6,z1,z2,z3,z8,z5]),(0,[z556,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z50,z3,z229,z8]),(0,[z557,z6,z1,z2,z3,z8,z5]),(0,[z6,z558,z1,z2,z3,z8,z5])],[(0,[z6,z1,z2,z3,z8,z5,z559]),(0,[z30,z6,z1,z199,z2,z3,z8]),(0,[z560,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z561,z8,z5]),(0,[z6,z1,z2,z3,z562,z8,z5]),(1,[z6,z1,z2,z3,z8,z15]),(0,[z57,z6,z1,z14,z2,z3,z8]),(1,[z6,z477,z2,z3,z8,z5])],[(0,[z563,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z47,z2,z50,z3,z8]),(0,[z264,z6,z1,z2,z62,z3,z5]),(0,[z6,z1,z199,z2,z3,z8,z26]),(0,[z6,z1,z2,z3,z8,z564,z5]),(0,[z6,z1,z2,z24,z74,z8,z5]),(0,[z6,z1,z565,z2,z3,z8,z5]),(0,[z388,z6,z1,z2,z50,z3,z8])],[(0,[z103,z6,z1,z2,z3,z8,z26]),(0,[z6,z1,z2,z566,z3,z8,z5]),(0,[z6,z1,z2,z567,z3,z8,z5]),(1,[z6,z1,z2,z3,z156,z26]),(0,[z281,z6,z1,z14,z2,z3,z8]),(0,[z6,z1,z2,z3,z8,z5,z447]),(1,[z6,z1,z2,z3,z8,z186]),(0,[z6,z51,z1,z2,z3,z8,z5])]],
   [[(0,[z28,z6,z1,z14,z2,z3,z8]),(0,[z6,z1,z2,z3,z568,z8,z5]),(0,[z6,z1,z498,z2,z73,z3,z8]),(0,[z6,z1,z2,z50,z3,z74,z8]),(0,[z6,z569,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z570,z8,z5]),(0,[z6,z1,z2,z3,z8,z5,z571]),(0,[z6,z1,z2,z50,z3,z59,z8]),(0,[z6,z1,z2,z3,z8,z572,z5]),(0,[z6,z1,z2,z3,z573,z8,z5])],[(0,[z122,z6,z93,z2,z3,z8,z5]),(0,[z6,z1,z574,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z575,z5]),(0,[z6,z1,z2,z3,z576,z8,z5])],[(0,[z103,z6,z1,z2,z3,z229,z5]),(0,[z6,z1,z2,z3,z8,z5,z577]),(0,[z124,z6,z1,z2,z50,z3,z8]),(0,[z6,z48,z93,z2,z3,z8,z5]),(0,[z30,z30,z6,z1,z2,z3,z8]),(0,[z6,z1,z205,z2,z3,z8,z26])],[(0,[z578,z6,z1,z2,z3,z8,z5]),(0,[z30,z6,z1,z2,z73,z3,z8])],[(0,[z6,z1,z2,z3,z31,z465,z5]),(0,[z6,z1,z2,z3,z579,z8,z5]),(0,[z580,z6,z1,z2,z3,z8,z5])],[(0,[z6,z581,z1,z2,z3,z8,z5]),(0,[z6,z247,z1,z2,z3,z8,z26]),(1,[z6,z1,z2,z3,z8,z426])],[(0,[z6,z1,z2,z3,z8,z5,z467]),(0,[z6,z1,z2,z3,z8,z465,z5]),(0,[z6,z1,z2,z3,z582,z8,z5]),(0,[z6,z1,z121,z3,z45,z8,z5]),(0,[z6,z583,z1,z2,z3,z8,z5])],[(0,[z6,z1,z2,z3,z59,z10,z5]),(0,[z6,z1,z2,z3,z8,z5,z584]),(0,[z6,z1,z2,z50,z3,z182,z8])]],
   [[(0,[z111,z6,z1,z2,z87,z8,z5]),(0,[z585,z6,z1,z2,z3,z8,z5]),(0,[z103,z6,z1,z14,z2,z3,z8]),(0,[z6,z1,z2,z3,z586,z8,z5]),(0,[z587,z6,z1,z2,z3,z8,z5])],[(0,[z588,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z589,z8,z5]),(0,[z111,z6,z1,z2,z29,z8,z5]),(0,[z6,z1,z506,z2,z3,z8,z5])],[(0,[z6,z1,z2,z3,z590,z8,z5]),(0,[z6,z1,z2,z3,z99,z59,z5]),(0,[z6,z1,z2,z3,z8,z591,z5])],[(0,[z6,z1,z592,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z593,z8,z5]),(0,[z6,z1,z2,z594,z3,z8,z5]),(0,[z6,z1,z2,z595,z3,z8,z5]),(0,[z6,z1,z14,z2,z3,z156,z8]),(0,[z6,z1,z205,z14,z2,z3,z8]),(0,[z596,z6,z1,z2,z3,z8,z5])],[(0,[z6,z597,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z97,z3,z8,z5]),(0,[z6,z83,z2,z3,z8,z10,z5]),(0,[z6,z1,z2,z50,z3,z8,z169]),(0,[z6,z1,z2,z3,z8,z598,z5]),(1,[z6,z1,z2,z3,z237,z8]),(0,[z599,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z376,z3,z8,z26]),(0,[z6,z1,z506,z2,z50,z3,z8])],[(0,[z6,z1,z600,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z601,z8,z5]),(0,[z6,z1,z2,z602,z3,z8,z5]),(0,[z6,z1,z75,z2,z3,z8,z26])],[(0,[z6,z1,z2,z603,z3,z8,z5]),(0,[z30,z6,z1,z2,z62,z3,z8]),(0,[z6,z1,z213,z2,z3,z8,z5]),(0,[z6,z1,z2,z604,z3,z8,z5]),(0,[z6,z1,z2,z73,z3,z8,z5]),(0,[z6,z1,z2,z3,z605,z8,z5]),(0,[z6,z1,z14,z2,z97,z3,z8]),(0,[z6,z247,z1,z14,z2,z3,z8]),(0,[z6,z1,z2,z3,z606,z8,z5]),(0,[z6,z1,z2,z3,z40,z5,z26]),(1,[z6,z1,z2,z3,z8,z215]),(0,[z6,z1,z2,z3,z607,z8,z5]),(0,[z6,z1,z2,z3,z8,z5,z186])],[(0,[z6,z1,z2,z608,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z609,z5]),(0,[z6,z1,z2,z3,z8,z610,z5]),(0,[z30,z6,z1,z2,z3,z8,z70]),(0,[z6,z381,z1,z2,z3,z8,z26]),(0,[z6,z1,z2,z3,z8,z611,z5])]],
   [[(0,[z612,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z613,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z5,z614]),(0,[z615,z6,z1,z2,z3,z8,z5]),(1,[z33,z6,z1,z3,z40,z5]),(0,[z6,z1,z3,z156,z8,z40,z5]),(0,[z6,z1,z2,z3,z8,z616,z5])],[(0,[z6,z1,z2,z3,z8,z617,z5]),(0,[z6,z1,z2,z3,z8,z618,z5]),(0,[z6,z1,z2,z3,z619,z8,z5]),(0,[z620,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z215,z5]),(0,[z6,z1,z2,z3,z8,z26,z571])],[(1,[z281,z6,z1,z2,z50,z3])],[(0,[z6,z1,z47,z2,z3,z8,z26]),(0,[z6,z46,z1,z2,z3,z8,z26]),(0,[z6,z1,z2,z3,z313,z8,z5]),(0,[z6,z621,z1,z2,z3,z8,z5]),(0,[z33,z6,z1,z75,z3,z8,z5]),(0,[z6,z1,z3,z8,z41,z5,z181])],[(0,[z6,z1,z2,z2,z3,z8,z5]),(1,[z227,z6,z1,z2,z8,z5]),(0,[z622,z6,z1,z2,z3,z8,z5])],[(0,[z6,z1,z338,z2,z3,z8,z5]),(0,[z6,z1,z623,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z624,z8,z5])],[(0,[z625,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z5,z626]),(1,[z6,z1,z65,z121,z8,z5]),(0,[z6,z456,z1,z2,z50,z3,z8])],[(0,[z124,z6,z1,z2,z3,z8,z26]),(0,[z6,z1,z627,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z628,z8,z5])]],
   [[(0,[z6,z1,z629,z2,z3,z8,z5]),(0,[z6,z381,z1,z14,z2,z3,z8]),(0,[z630,z6,z1,z2,z3,z8,z5])],[(0,[z6,z631,z1,z2,z3,z8,z5]),(0,[z632,z6,z1,z2,z3,z8,z5]),(0,[z64,z1,z2,z3,z29,z8,z5]),(0,[z124,z30,z6,z1,z2,z3,z8]),(0,[z6,z1,z2,z633,z3,z8,z5])],[(0,[z6,z1,z2,z3,z8,z5,z634]),(0,[z6,z1,z2,z3,z635,z8,z5]),(0,[z6,z1,z636,z2,z3,z8,z5]),(0,[z30,z6,z1,z2,z3,z8,z181])],[(0,[z348,z6,z1,z2,z3,z8,z5]),(0,[z6,z637,z1,z2,z3,z8,z5]),(1,[z6,z1,z2,z3,z8,z480]),(0,[z6,z1,z638,z2,z3,z8,z5]),(0,[z33,z6,z1,z2,z3,z40,z5]),(0,[z6,z1,z2,z50,z3,z53,z8])],[(0,[z6,z1,z47,z14,z2,z3,z8]),(0,[z6,z46,z1,z14,z2,z3,z8]),(0,[z6,z93,z2,z73,z3,z8,z5]),(1,[z6,z83,z2,z97,z8,z5]),(0,[z6,z1,z14,z2,z3,z8,z179]),(0,[z6,z1,z2,z3,z8,z639,z5]),(0,[z6,z1,z14,z2,z3,z134,z8])],[(1,[z6,z48,z93,z3,z8,z5]),(0,[z30,z21,z6,z1,z2,z3,z8]),(0,[z207,z6,z1,z2,z3,z8,z5])],[(0,[z6,z1,z2,z3,z640,z8,z5]),(0,[z6,z130,z1,z2,z3,z8,z5]),(0,[z33,z6,z1,z2,z3,z8,z141])],[(1,[z30,z6,z1,z2,z3,z285]),(1,[z6,z1,z2,z3,z8,z209])]],
   [[(0,[z6,z1,z2,z3,z641,z8,z5]),(0,[z6,z1,z2,z3,z642,z8,z5]),(0,[z6,z1,z2,z3,z8,z643,z5]),(0,[z124,z6,z1,z14,z2,z3,z8]),(1,[z6,z1,z2,z3,z8,z17]),(0,[z6,z16,z1,z2,z8,z76,z5]),(0,[z6,z644,z1,z2,z3,z8,z5])],[(1,[z248,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z502,z8,z5])],[(0,[z6,z1,z2,z3,z8,z4,z5]),(1,[z6,z1,z2,z3,z215,z5])],[(0,[z6,z1,z645,z2,z3,z8,z5]),(0,[z6,z646,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z398,z8,z5])],[(1,[z6,z1,z2,z32,z8,z5]),(0,[z22,z6,z1,z65,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z38,z40]),(1,[z30,z6,z1,z14,z3,z8]),(0,[z6,z1,z14,z2,z24,z3,z8]),(0,[z6,z1,z2,z647,z3,z8,z5])],[(0,[z30,z111,z6,z1,z2,z3,z8]),(0,[z648,z6,z1,z2,z3,z8,z5]),(0,[z6,z2,z3,z8,z179,z5,z169]),(0,[z30,z6,z1,z2,z3,z45,z8]),(0,[z6,z649,z1,z2,z3,z8,z5])],[(0,[z650,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z50,z3,z29,z8]),(0,[z6,z1,z2,z651,z3,z8,z5]),(0,[z6,z1,z2,z107,z3,z8,z26])],[(0,[z6,z1,z2,z3,z652,z8,z5]),(0,[z30,z6,z1,z65,z2,z3,z8]),(0,[z423,z6,z1,z14,z2,z3,z8]),(0,[z6,z1,z2,z653,z3,z8,z5])]],
   [[(0,[z654,z6,z1,z2,z3,z8,z5]),(0,[z0,z1,z2,z3,z8,z4,z5]),(0,[z6,z1,z2,z3,z229,z8,z26]),(0,[z124,z6,z48,z2,z3,z8,z5]),(0,[z655,z6,z1,z2,z3,z8,z5]),(0,[z21,z6,z1,z2,z3,z8,z5]),(1,[z6,z1,z39,z2,z3,z8])],[(0,[z6,z1,z2,z3,z8,z31,z5]),(0,[z6,z1,z2,z3,z8,z5,z656]),(0,[z657,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z121,z3,z8,z5]),(0,[z6,z1,z2,z121,z3,z8,z270])],[(0,[z6,z1,z516,z2,z3,z45,z8])],[(0,[z6,z1,z2,z61,z3,z8,z5]),(0,[z6,z1,z2,z182,z8,z5,z18])],[(0,[z30,z6,z1,z2,z3,z8,z10]),(0,[z6,z1,z2,z658,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z659,z5])],[(0,[z6,z1,z2,z3,z29,z8,z5]),(0,[z124,z6,z1,z93,z3,z8,z5]),(0,[z660,z6,z1,z2,z3,z8,z5]),(0,[z6,z661,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z5,z662]),(0,[z6,z1,z2,z3,z663,z8,z5]),(0,[z6,z1,z2,z3,z664,z8,z5]),(0,[z6,z1,z2,z3,z8,z665,z5]),(0,[z6,z1,z2,z3,z8,z666,z5])],[(0,[z95,z1,z2,z62,z3,z8,z5]),(0,[z33,z103,z6,z1,z2,z3,z5]),(0,[z66,z69,z1,z2,z3,z8,z5]),(0,[z6,z381,z1,z2,z74,z8,z5]),(0,[z30,z6,z247,z1,z2,z3,z8]),(0,[z667,z6,z1,z2,z3,z8,z5]),(0,[z30,z6,z1,z2,z50,z3,z8])],[(0,[z6,z1,z2,z3,z668,z8,z5]),(0,[z66,z1,z2,z3,z8,z31,z5]),(0,[z30,z6,z306,z1,z2,z3,z8])]],
   [[(1,[z348,z6,z2,z3,z8,z5]),(0,[z64,z6,z1,z2,z3,z8,z5]),(0,[z669,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z5,z670])],[(0,[z6,z1,z72,z2,z3,z8,z5]),(0,[z6,z1,z2,z50,z3,z45,z8]),(0,[z6,z1,z2,z3,z671,z8,z5]),(0,[z6,z1,z2,z3,z672,z8,z5])],[(0,[z6,z1,z2,z3,z8,z673,z5]),(0,[z6,z1,z2,z3,z8,z5,z674]),(0,[z6,z1,z2,z3,z8,z675,z5])],[(0,[z6,z118,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z676,z3,z8,z5]),(0,[z677,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z59,z8,z76,z5])],[(0,[z124,z6,z2,z73,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z678,z5]),(0,[z679,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z680,z2,z3,z8,z5])],[(0,[z6,z681,z1,z2,z3,z8,z5]),(0,[z6,z1,z14,z2,z87,z3,z8]),(0,[z6,z682,z1,z2,z3,z8,z5]),(0,[z6,z683,z1,z2,z3,z8,z5]),(1,[z6,z1,z72,z2,z3,z8]),(0,[z684,z6,z1,z2,z3,z8,z5]),(0,[z6,z685,z1,z2,z3,z8,z5])],[(1,[z0,z6,z1,z2,z3,z26]),(0,[z6,z1,z2,z3,z8,z686,z5])],[(0,[z6,z1,z2,z687,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z688,z5]),(0,[z6,z381,z2,z3,z74,z8,z5]),(0,[z6,z1,z2,z3,z689,z8,z5]),(0,[z281,z6,z1,z2,z50,z3,z5])]],
   [[(0,[z6,z1,z2,z690,z3,z8,z5]),(0,[z6,z1,z2,z50,z3,z8,z10]),(0,[z6,z1,z2,z3,z691,z8,z5]),(0,[z30,z6,z1,z2,z3,z285,z5]),(0,[z6,z1,z692,z2,z3,z8,z5])],[(0,[z122,z91,z1,z2,z3,z8,z5]),(0,[z122,z6,z47,z2,z3,z8,z5]),(0,[z6,z1,z14,z2,z3,z8,z4]),(0,[z6,z1,z14,z2,z3,z99,z8]),(0,[z6,z484,z1,z2,z3,z8,z26]),(0,[z537,z6,z1,z2,z50,z3,z8])],[(0,[z693,z6,z1,z2,z3,z8,z5]),(0,[z694,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z695,z8,z5]),(0,[z6,z1,z696,z2,z3,z8,z5]),(0,[z697,z6,z1,z2,z3,z8,z5]),(1,[z6,z1,z2,z3,z238,z8]),(0,[z6,z1,z2,z3,z182,z8,z26]),(0,[z6,z1,z2,z50,z3,z573,z8]),(0,[z6,z1,z2,z50,z50,z3,z8])],[(0,[z698,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z338,z2,z62,z3,z8]),(0,[z699,z6,z1,z2,z3,z8,z5]),(0,[z6,z700,z1,z2,z3,z8,z5])],[(0,[z6,z1,z2,z3,z8,z701,z5]),(0,[z6,z1,z2,z543,z3,z8,z5])],[(0,[z702,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z93,z2,z3,z8,z5]),(0,[z6,z1,z2,z50,z107,z3,z8]),(0,[z6,z1,z2,z3,z134,z8,z26]),(0,[z6,z1,z2,z3,z8,z492,z26])],[(0,[z6,z1,z703,z2,z3,z8,z5]),(0,[z6,z704,z1,z2,z3,z8,z5]),(0,[z705,z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z706,z3,z8,z5])],[(0,[z6,z1,z2,z3,z417,z8,z5]),(0,[z22,z6,z1,z2,z45,z8,z5]),(0,[z6,z16,z1,z2,z3,z8,z209])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z6,z1,z2,z707,z3,z8]),(0,[z6,z1,z2,z3,z8,z708]),(0,[z6,z1,z2,z3,z8,z709]),(0,[z6,z1,z2,z710,z3,z8]),(0,[z6,z1,z2,z3,z8,z711]),(0,[z1,z2,z712,z3,z8,z5]),(0,[z30,z6,z713,z2,z3,z8]),(0,[z714,z1,z14,z2,z3,z8])],[(0,[z130,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z63,z183,z5]),(0,[z6,z1,z2,z3,z526,z26]),(0,[z715,z6,z1,z2,z3,z8]),(0,[z6,z1,z2,z3,z99,z215]),(0,[z6,z1,z2,z716,z3,z8]),(0,[z717,z6,z1,z2,z3,z8])],[(0,[z28,z1,z14,z199,z3,z8]),(0,[z6,z1,z2,z3,z314,z26]),(0,[z6,z1,z2,z32,z8,z245]),(0,[z6,z1,z205,z2,z3,z156])],[(0,[z6,z718,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z719]),(0,[z30,z6,z1,z2,z720,z8])],[(0,[z423,z1,z2,z3,z8,z70]),(0,[z6,z48,z93,z3,z8,z5]),(0,[z6,z1,z721,z2,z3,z8]),(0,[z6,z1,z2,z722,z3,z8]),(0,[z6,z1,z2,z3,z723,z8]),(0,[z724,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z551,z26]),(0,[z30,z6,z1,z2,z3,z725])],[(0,[z30,z43,z6,z1,z2,z3]),(0,[z6,z1,z2,z50,z3,z535]),(0,[z6,z726,z2,z3,z8,z5])],[(0,[z6,z1,z2,z727,z8,z5]),(0,[z6,z728,z2,z3,z8,z5]),(0,[z30,z6,z1,z2,z3,z729]),(0,[z30,z6,z1,z2,z3,z285]),(0,[z6,z1,z2,z107,z418,z8]),(0,[z6,z1,z2,z3,z8,z209])],[(0,[z6,z1,z2,z730,z8,z5]),(0,[z6,z1,z3,z8,z731,z5]),(0,[z6,z1,z2,z3,z8,z17])]],
   [[(0,[z21,z6,z2,z3,z417,z99]),(0,[z6,z1,z2,z59,z732,z5])],[(0,[z6,z1,z2,z3,z733,z5]),(0,[z6,z1,z2,z3,z734,z5]),(0,[z6,z1,z2,z3,z8,z735]),(0,[z6,z1,z2,z3,z8,z736])],[(0,[z1,z737,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z738]),(0,[z6,z1,z2,z739,z8,z5]),(0,[z6,z2,z3,z8,z740,z5]),(0,[z30,z6,z1,z3,z8,z614]),(0,[z6,z1,z2,z3,z741,z5]),(0,[z6,z381,z14,z2,z74,z8]),(0,[z6,z1,z2,z3,z215,z10]),(0,[z6,z1,z2,z3,z742,z8]),(0,[z6,z1,z2,z3,z8,z743])],[(0,[z6,z1,z2,z3,z8,z744]),(0,[z111,z1,z2,z139,z8,z5]),(0,[z6,z1,z65,z486,z8,z5]),(0,[z6,z1,z2,z745,z8,z5]),(0,[z248,z1,z2,z50,z3,z8])],[(0,[z6,z1,z2,z3,z746,z5]),(0,[z125,z1,z2,z50,z3,z8]),(0,[z6,z1,z2,z3,z747,z5]),(0,[z6,z9,z14,z2,z3,z10])],[(0,[z6,z1,z2,z748,z3,z8]),(0,[z22,z6,z1,z516,z45,z8]),(0,[z6,z1,z2,z3,z8,z749]),(0,[z281,z6,z1,z2,z3,z38]),(0,[z6,z1,z14,z2,z3,z285]),(0,[z6,z170,z2,z3,z8,z209]),(0,[z6,z1,z2,z3,z8,z750])],[(0,[z6,z1,z2,z3,z8,z751]),(0,[z6,z1,z2,z752,z3,z8]),(0,[z753,z1,z2,z3,z8,z5]),(0,[z22,z198,z6,z1,z3,z8]),(0,[z6,z1,z2,z3,z185,z8]),(0,[z30,z6,z1,z2,z3,z754]),(0,[z30,z6,z1,z3,z285,z181]),(0,[z6,z170,z2,z3,z8,z17])],[(0,[z122,z6,z1,z2,z3,z215]),(0,[z6,z1,z2,z3,z8,z734]),(0,[z6,z1,z2,z78,z8,z245]),(0,[z21,z6,z2,z50,z3,z99]),(0,[z755,z1,z2,z3,z8,z5]),(0,[z98,z1,z2,z3,z8,z157])]],
   [[(0,[z6,z2,z756,z3,z8,z5]),(0,[z6,z1,z757,z2,z3,z8]),(0,[z241,z6,z1,z2,z3,z215])],[(0,[z632,z6,z1,z2,z3,z26]),(0,[z6,z1,z2,z3,z758,z26]),(0,[z6,z1,z2,z3,z759,z8]),(0,[z6,z1,z2,z50,z3,z313]),(0,[z6,z1,z2,z3,z8,z760]),(0,[z6,z1,z761,z2,z3,z8]),(0,[z198,z6,z1,z3,z8,z40])],[(0,[z6,z1,z2,z762,z8,z5]),(0,[z6,z1,z2,z763,z3,z8]),(0,[z30,z6,z1,z2,z3,z764])],[(0,[z6,z1,z2,z3,z8,z765]),(0,[z6,z1,z2,z3,z512,z26])],[(0,[z6,z1,z2,z3,z8,z766]),(0,[z6,z1,z2,z3,z8,z767]),(0,[z6,z1,z2,z50,z3,z404]),(0,[z768,z1,z2,z3,z8,z5]),(0,[z22,z6,z1,z2,z3,z215]),(0,[z6,z1,z75,z2,z3,z215])],[(0,[z207,z1,z2,z3,z8,z31]),(0,[z6,z1,z2,z3,z769,z8]),(0,[z6,z1,z65,z121,z8,z26]),(0,[z6,z1,z2,z3,z285,z26]),(0,[z596,z6,z1,z14,z3,z8]),(0,[z6,z1,z2,z50,z3,z553])],[(0,[z6,z1,z770,z2,z3,z5]),(0,[z6,z1,z2,z3,z8,z771]),(0,[z6,z1,z2,z3,z465,z26]),(0,[z6,z1,z772,z2,z3,z8]),(0,[z6,z1,z2,z773,z3,z8]),(0,[z6,z1,z2,z3,z156,z215])],[(0,[z6,z1,z2,z3,z8,z774]),(0,[z1,z775,z62,z3,z8,z5]),(0,[z6,z2,z61,z3,z8,z26]),(0,[z227,z6,z1,z14,z2,z8]),(0,[z1,z2,z3,z8,z776,z5]),(0,[z6,z381,z1,z2,z3,z215])]],
   [[(0,[z122,z47,z2,z3,z8,z5]),(0,[z198,z103,z6,z1,z2,z3]),(0,[z6,z1,z2,z3,z777,z5]),(0,[z6,z1,z2,z3,z427,z26]),(0,[z33,z6,z1,z3,z778,z5]),(0,[z299,z1,z2,z543,z3,z8])],[(0,[z64,z248,z1,z2,z8,z5]),(0,[z103,z1,z2,z3,z779,z5]),(0,[z6,z83,z2,z3,z404,z5]),(0,[z780,z6,z1,z2,z3,z8]),(0,[z6,z1,z2,z781,z3,z8]),(0,[z6,z1,z75,z3,z156,z5]),(0,[z6,z1,z692,z3,z156,z5]),(0,[z6,z16,z1,z2,z76,z26])],[(0,[z6,z1,z2,z3,z8,z782]),(0,[z348,z6,z2,z50,z3,z8]),(1,[z6,z2,z74,z404,z5]),(0,[z6,z16,z1,z2,z3,z215])],[(0,[z6,z2,z63,z61,z3,z5]),(0,[z64,z1,z2,z29,z8,z5]),(0,[z1,z2,z3,z783,z8,z5]),(0,[z6,z1,z2,z784,z8,z5]),(0,[z785,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z786,z8]),(0,[z446,z30,z6,z1,z3,z8]),(0,[z364,z6,z1,z2,z50,z3])],[(0,[z28,z1,z166,z3,z8,z5]),(0,[z6,z1,z2,z3,z438,z26]),(0,[z6,z1,z2,z787,z3,z8]),(0,[z95,z227,z1,z62,z8,z5]),(0,[z1,z2,z3,z8,z788,z70]),(0,[z6,z1,z72,z2,z3,z8]),(0,[z410,z207,z1,z2,z3,z8]),(0,[z30,z6,z1,z3,z8,z789])],[(0,[z95,z1,z62,z3,z8,z5]),(0,[z0,z6,z1,z2,z3,z26]),(0,[z6,z1,z790,z2,z3,z8]),(0,[z6,z1,z2,z74,z404,z5]),(0,[z178,z6,z1,z2,z3,z215]),(0,[z198,z6,z1,z205,z3,z8])],[(0,[z1,z2,z791,z29,z8,z5]),(0,[z6,z481,z1,z2,z3,z26]),(0,[z388,z6,z1,z2,z3,z26]),(0,[z792,z1,z2,z3,z8,z5]),(0,[z6,z9,z2,z3,z10,z245]),(0,[z30,z6,z1,z3,z8,z666]),(0,[z6,z1,z2,z50,z3,z26]),(0,[z6,z1,z2,z100,z316,z8])],[(0,[z91,z6,z1,z2,z3,z215]),(0,[z6,z1,z2,z3,z609,z26]),(0,[z6,z1,z793,z2,z3,z8]),(0,[z103,z1,z2,z651,z3,z5]),(0,[z6,z1,z794,z2,z3,z8]),(0,[z795,z1,z2,z3,z8,z5]),(0,[z6,z83,z2,z177,z8,z5]),(0,[z6,z51,z2,z3,z8,z179]),(0,[z30,z6,z1,z3,z271,z8])]],
   [[(0,[z6,z1,z2,z3,z215,z31]),(0,[z6,z1,z2,z3,z607,z26]),(0,[z57,z6,z1,z2,z502,z8]),(0,[z6,z796,z1,z2,z3,z8]),(0,[z6,z16,z1,z2,z732,z5])],[(0,[z537,z1,z2,z3,z8,z31]),(0,[z124,z130,z73,z3,z8,z5]),(0,[z125,z1,z2,z3,z8,z26]),(0,[z21,z6,z2,z3,z425,z5]),(0,[z219,z6,z1,z2,z76,z5]),(0,[z6,z1,z2,z3,z215,z26]),(0,[z797,z6,z1,z2,z3,z8])],[(0,[z798,z1,z2,z3,z8,z5]),(0,[z6,z90,z1,z2,z182,z8]),(0,[z1,z2,z3,z8,z799,z5])],[(0,[z6,z1,z2,z3,z800,z5]),(0,[z6,z801,z2,z3,z8,z5]),(0,[z6,z9,z1,z2,z3,z215]),(0,[z6,z1,z2,z3,z8,z802]),(0,[z803,z6,z1,z2,z3,z215]),(0,[z6,z1,z2,z3,z188,z26])],[(0,[z6,z1,z2,z78,z99,z5]),(0,[z6,z2,z3,z8,z804,z5]),(0,[z6,z1,z2,z3,z215,z41])],[(0,[z6,z1,z2,z3,z8,z805]),(0,[z6,z806,z2,z3,z8,z5]),(0,[z95,z1,z183,z62,z8,z5]),(0,[z6,z1,z2,z3,z8,z807])],[(0,[z6,z1,z2,z3,z808,z5]),(0,[z809,z1,z2,z3,z8,z5]),(0,[z6,z756,z73,z3,z8,z5]),(0,[z6,z2,z3,z74,z404,z5]),(0,[z6,z16,z1,z2,z17,z76])],[(0,[z6,z1,z2,z3,z8,z5]),(0,[z6,z1,z810,z2,z3,z8]),(0,[z6,z1,z2,z3,z811,z5]),(0,[z0,z1,z2,z3,z4,z5]),(0,[z6,z1,z2,z3,z8,z812]),(0,[z6,z1,z2,z3,z8,z270]),(0,[z30,z6,z477,z2,z3,z8])]],
   [[(0,[z264,z6,z2,z61,z3,z5]),(0,[z6,z1,z2,z183,z8,z26]),(0,[z6,z1,z2,z3,z8,z813]),(0,[z106,z1,z2,z50,z3,z8]),(0,[z198,z6,z1,z2,z3,z8]),(0,[z6,z1,z2,z3,z8,z814])],[(0,[z815,z6,z1,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z816]),(0,[z6,z34,z2,z3,z8,z179]),(0,[z6,z1,z3,z8,z41,z789]),(0,[z6,z1,z817,z2,z3,z8])],[(0,[z6,z1,z2,z3,z8,z818]),(0,[z6,z819,z1,z2,z3,z8]),(0,[z6,z1,z820,z3,z8,z5]),(0,[z64,z30,z1,z2,z29,z8]),(0,[z281,z6,z1,z2,z3,z268]),(0,[z125,z1,z14,z2,z3,z8]),(0,[z6,z1,z2,z3,z215,z76])],[(0,[z6,z1,z2,z3,z8,z821]),(0,[z6,z1,z2,z50,z3,z465]),(0,[z30,z6,z1,z2,z3,z404]),(0,[z6,z1,z2,z3,z8,z822]),(0,[z6,z503,z2,z3,z10,z5]),(0,[z6,z1,z2,z3,z8,z823])],[(0,[z124,z6,z72,z73,z3,z8]),(0,[z6,z1,z2,z824,z8,z5]),(0,[z6,z825,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z826]),(0,[z6,z1,z2,z3,z8,z827])],[(0,[z6,z1,z2,z3,z8,z828]),(0,[z43,z6,z1,z2,z3,z5]),(0,[z21,z6,z14,z2,z3,z99]),(0,[z6,z247,z2,z3,z8,z804]),(0,[z30,z6,z829,z2,z3,z8]),(0,[z6,z830,z2,z3,z8,z26])],[(0,[z6,z1,z2,z3,z8,z831]),(0,[z6,z1,z2,z832,z3,z8]),(0,[z6,z1,z833,z2,z3,z8]),(0,[z6,z1,z2,z3,z8,z834]),(0,[z6,z470,z2,z3,z10,z5])],[(0,[z264,z6,z1,z2,z3,z5]),(0,[z348,z6,z2,z3,z8,z26]),(0,[z22,z6,z1,z102,z8,z5]),(0,[z6,z1,z2,z3,z8,z835]),(0,[z6,z1,z2,z3,z8,z836]),(0,[z6,z1,z14,z2,z3,z313]),(0,[z6,z1,z2,z24,z3,z215]),(0,[z6,z477,z16,z2,z76,z5])]],
   [[(0,[z6,z2,z3,z837,z8,z5]),(0,[z6,z1,z2,z3,z215,z70]),(0,[z6,z1,z2,z3,z313,z838]),(0,[z6,z1,z2,z78,z8,z26]),(0,[z6,z1,z14,z2,z839,z3]),(0,[z6,z456,z1,z2,z182,z8])],[(0,[z6,z1,z2,z840,z8,z5]),(0,[z103,z6,z1,z205,z2,z3]),(0,[z6,z1,z14,z2,z24,z59])],[(0,[z103,z6,z1,z2,z3,z141]),(0,[z69,z1,z2,z3,z8,z70]),(0,[z6,z1,z2,z3,z8,z296]),(0,[z6,z1,z14,z2,z3,z404]),(0,[z30,z6,z381,z2,z74,z8]),(0,[z6,z1,z2,z107,z841,z8])],[(0,[z6,z9,z2,z3,z842,z5]),(0,[z6,z1,z2,z3,z570,z26])],[(0,[z6,z1,z2,z63,z3,z26]),(0,[z6,z1,z2,z8,z843,z5]),(0,[z6,z1,z2,z3,z8,z844]),(0,[z103,z0,z1,z2,z3,z26]),(0,[z6,z1,z845,z2,z3,z8]),(0,[z30,z21,z6,z2,z3,z99]),(0,[z6,z1,z14,z3,z8,z41]),(0,[z6,z1,z14,z3,z8,z519]),(0,[z6,z1,z506,z3,z8,z41]),(0,[z6,z1,z2,z841,z8,z18])],[(0,[z348,z47,z2,z3,z8,z5]),(0,[z348,z6,z338,z2,z3,z8]),(0,[z227,z6,z1,z338,z2,z8]),(0,[z6,z1,z846,z2,z3,z8]),(0,[z6,z1,z2,z3,z8,z113]),(0,[z0,z1,z2,z3,z4,z113]),(0,[z6,z1,z2,z3,z847,z8]),(0,[z6,z1,z2,z3,z8,z304]),(0,[z6,z1,z2,z3,z180,z26]),(0,[z6,z1,z75,z3,z778,z5]),(0,[z30,z6,z1,z2,z3,z848]),(0,[z6,z1,z2,z24,z732,z5])],[(0,[z444,z6,z2,z74,z8,z5])],[(0,[z6,z1,z2,z849,z8,z5]),(0,[z6,z1,z47,z2,z3,z215]),(0,[z6,z1,z2,z850,z8,z5]),(0,[z348,z264,z6,z2,z3,z5]),(0,[z30,z6,z1,z2,z63,z3])]],
   [[(0,[z348,z6,z14,z2,z3,z8]),(0,[z30,z6,z851,z2,z3,z8])],[(0,[z91,z631,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z852,z5]),(0,[z95,z61,z62,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z853]),(0,[z6,z93,z756,z3,z8,z5]),(0,[z22,z6,z1,z185,z45,z8]),(1,[z6,z1,z2,z3,z215]),(0,[z724,z1,z205,z2,z3,z8])],[(0,[z95,z1,z775,z3,z8,z5]),(0,[z30,z6,z2,z61,z3,z8]),(0,[z6,z1,z854,z2,z3,z8])],[(0,[z855,z6,z1,z2,z63,z3]),(0,[z6,z1,z338,z2,z63,z3]),(1,[z1,z2,z791,z8,z5]),(0,[z6,z1,z2,z3,z215,z181])],[(0,[z6,z856,z1,z2,z3,z8]),(0,[z6,z2,z3,z857,z8,z5]),(0,[z6,z1,z2,z3,z858,z8]),(0,[z6,z1,z2,z3,z8,z859]),(0,[z6,z1,z2,z3,z8,z860]),(0,[z6,z293,z1,z2,z50,z3]),(0,[z6,z1,z2,z3,z8,z861]),(0,[z410,z6,z1,z2,z3,z215]),(0,[z6,z1,z14,z692,z3,z8]),(0,[z6,z1,z3,z8,z862,z5])],[(0,[z6,z1,z2,z863,z8,z5]),(0,[z6,z1,z2,z864,z3,z8]),(0,[z106,z1,z2,z3,z8,z26]),(0,[z6,z1,z2,z3,z8,z865]),(0,[z6,z866,z1,z2,z3,z8])],[(0,[z6,z1,z867,z2,z3,z8]),(0,[z868,z6,z1,z2,z3,z5]),(0,[z6,z1,z869,z3,z8,z5]),(0,[z111,z248,z1,z2,z8,z5]),(0,[z6,z1,z2,z3,z870,z8]),(0,[z30,z6,z16,z1,z2,z76])],[(0,[z111,z1,z2,z87,z8,z5]),(0,[z6,z9,z2,z3,z10,z26]),(0,[z6,z1,z2,z3,z8,z871]),(0,[z872,z6,z1,z2,z3,z8]),(0,[z873,z6,z1,z2,z3,z5]),(0,[z6,z874,z2,z3,z8,z5]),(1,[z6,z1,z2,z732,z5])]],
   [[(0,[z6,z1,z2,z3,z875,z5]),(0,[z6,z2,z3,z8,z876,z5]),(0,[z6,z1,z2,z87,z3,z215]),(0,[z6,z1,z877,z2,z3,z8]),(0,[z6,z1,z2,z878,z8,z26])],[(0,[z6,z1,z205,z3,z8,z492]),(0,[z6,z1,z2,z376,z8,z447])],[(0,[z6,z1,z2,z3,z8,z879]),(0,[z6,z1,z2,z3,z8,z880]),(0,[z6,z1,z2,z791,z8,z5]),(0,[z30,z6,z1,z2,z3,z465]),(0,[z6,z82,z2,z3,z8,z169]),(0,[z30,z6,z170,z2,z3,z8])],[(0,[z6,z1,z2,z881,z8,z5]),(0,[z348,z91,z2,z3,z8,z5]),(0,[z6,z1,z2,z882,z8,z5]),(0,[z6,z1,z2,z3,z883,z8]),(0,[z6,z1,z2,z3,z884,z8]),(0,[z6,z1,z2,z3,z8,z885]),(0,[z6,z1,z65,z121,z237,z8]),(0,[z30,z6,z1,z2,z3,z886]),(0,[z6,z1,z2,z2,z3,z215]),(0,[z6,z1,z887,z2,z3,z8]),(0,[z6,z1,z2,z841,z8,z5])],[(0,[z6,z1,z2,z3,z8,z888]),(0,[z6,z1,z2,z3,z889,z215])],[(0,[z6,z1,z338,z2,z3,z8]),(0,[z855,z6,z1,z2,z3,z8]),(0,[z6,z1,z2,z3,z652,z26]),(0,[z6,z1,z2,z3,z285,z215]),(0,[z890,z1,z2,z3,z8,z26])],[(0,[z6,z1,z2,z3,z891,z5]),(0,[z6,z544,z2,z97,z8,z5]),(0,[z106,z1,z14,z2,z3,z8]),(0,[z6,z1,z2,z3,z8,z141]),(0,[z6,z1,z75,z2,z3,z15]),(0,[z30,z6,z1,z2,z892,z8]),(0,[z6,z1,z303,z2,z3,z215]),(0,[z537,z1,z2,z192,z3,z8])],[(0,[z6,z1,z893,z3,z8,z5]),(0,[z28,z6,z1,z2,z3,z215]),(0,[z6,z1,z2,z3,z236,z26]),(0,[z130,z1,z2,z50,z3,z8]),(0,[z894,z1,z2,z3,z8,z5]),(0,[z6,z1,z3,z778,z40,z5]),(0,[z30,z6,z1,z2,z3,z895])]],
   [[(0,[z6,z1,z896,z3,z8,z5]),(0,[z6,z1,z2,z3,z539,z26]),(0,[z69,z1,z2,z218,z3,z8]),(0,[z6,z1,z2,z3,z8,z897]),(0,[z6,z1,z2,z3,z8,z346]),(0,[z6,z477,z14,z2,z3,z8]),(0,[z6,z1,z2,z24,z59,z5]),(0,[z898,z6,z1,z2,z3,z8])],[(0,[z30,z6,z1,z243,z3,z8]),(0,[z6,z1,z2,z3,z899,z5]),(0,[z6,z1,z14,z2,z3,z465]),(0,[z6,z1,z2,z900,z8,z5]),(1,[z6,z2,z3,z842,z5]),(0,[z6,z1,z2,z3,z418,z215]),(0,[z6,z1,z2,z8,z732,z5]),(0,[z6,z224,z1,z2,z50,z3]),(0,[z6,z1,z506,z344,z3,z8])],[(0,[z30,z103,z1,z2,z3,z229]),(0,[z6,z1,z2,z3,z8,z901]),(0,[z6,z48,z93,z50,z3,z8]),(0,[z6,z1,z2,z3,z895,z5]),(0,[z22,z30,z6,z1,z45,z8]),(0,[z6,z1,z2,z202,z3,z26]),(0,[z30,z6,z1,z14,z3,z285])],[(0,[z6,z1,z2,z3,z8,z902]),(0,[z6,z1,z2,z3,z549,z26]),(0,[z6,z1,z2,z903,z3,z156]),(0,[z6,z904,z1,z2,z3,z215]),(0,[z116,z1,z2,z3,z8,z467])],[(0,[z6,z1,z2,z3,z701,z26]),(0,[z22,z6,z1,z14,z45,z8]),(0,[z198,z6,z1,z3,z40,z5]),(0,[z198,z6,z1,z2,z3,z215]),(0,[z6,z1,z14,z647,z3,z8])],[(0,[z0,z6,z1,z2,z3,z215]),(0,[z103,z1,z2,z50,z3,z229]),(0,[z66,z6,z1,z2,z3,z215]),(0,[z6,z1,z2,z3,z905,z8]),(0,[z6,z1,z2,z50,z3,z234])],[(0,[z1,z2,z87,z791,z8,z5]),(0,[z6,z1,z2,z182,z841,z8]),(0,[z249,z6,z1,z3,z53,z8])],[(0,[z6,z2,z3,z906,z8,z5]),(0,[z6,z1,z2,z3,z907,z8])]],
   [[(0,[z6,z1,z2,z3,z8,z908]),(0,[z6,z2,z730,z74,z8,z5]),(0,[z6,z1,z2,z909,z3,z8])],[(0,[z612,z6,z1,z2,z3,z26]),(0,[z910,z6,z1,z2,z3,z8]),(0,[z30,z6,z1,z162,z3,z8]),(0,[z124,z6,z73,z3,z8,z5]),(0,[z911,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z841,z8])],[(0,[z6,z1,z2,z912,z8,z5]),(0,[z227,z348,z6,z2,z8,z5]),(0,[z913,z6,z1,z2,z3,z8]),(0,[z69,z306,z1,z2,z3,z8]),(0,[z6,z1,z2,z3,z8,z914]),(0,[z6,z915,z1,z2,z3,z5]),(0,[z33,z6,z1,z3,z40,z26])],[(0,[z6,z1,z2,z3,z229,z215]),(0,[z66,z1,z2,z3,z31,z465]),(0,[z483,z6,z1,z14,z3,z8]),(0,[z6,z1,z2,z3,z38,z26]),(0,[z30,z916,z1,z2,z3,z8]),(0,[z6,z1,z2,z3,z398,z26]),(0,[z6,z1,z2,z917,z3,z5])],[(0,[z91,z737,z2,z3,z8,z5]),(0,[z30,z130,z1,z2,z3,z8]),(0,[z6,z1,z2,z3,z886,z5]),(0,[z918,z1,z2,z3,z8,z5]),(0,[z1,z2,z3,z8,z5,z919])],[(0,[z6,z1,z2,z183,z50,z8]),(0,[z6,z1,z2,z8,z920,z5]),(0,[z198,z6,z1,z199,z3,z8]),(0,[z175,z6,z1,z14,z3,z8]),(0,[z6,z1,z2,z3,z8,z921]),(0,[z6,z1,z922,z2,z3,z8]),(0,[z126,z6,z2,z54,z3,z8])],[(0,[z6,z1,z2,z923,z8,z5]),(0,[z227,z6,z1,z2,z8,z26]),(0,[z198,z6,z1,z62,z3,z8]),(0,[z6,z1,z2,z3,z8,z924]),(0,[z30,z0,z1,z2,z3,z4]),(0,[z22,z6,z1,z50,z45,z8]),(0,[z6,z1,z2,z202,z3,z8]),(0,[z6,z1,z2,z3,z925,z8]),(0,[z287,z6,z1,z2,z502,z8]),(0,[z6,z16,z1,z2,z50,z76])],[(0,[z6,z1,z926,z3,z8,z5]),(0,[z6,z1,z2,z3,z74,z215]),(0,[z6,z1,z2,z3,z8,z38]),(0,[z6,z1,z2,z3,z59,z215])]],
   [[(0,[z103,z1,z2,z3,z157,z26]),(0,[z6,z1,z2,z927,z3,z8]),(0,[z33,z6,z1,z50,z3,z40]),(0,[z30,z6,z1,z297,z3,z8])],[(0,[z6,z1,z928,z2,z3,z5]),(0,[z6,z1,z2,z3,z8,z929]),(0,[z6,z1,z2,z930,z3,z8]),(0,[z6,z1,z2,z3,z8,z931]),(0,[z6,z1,z2,z3,z112,z26]),(0,[z6,z932,z2,z3,z8,z5])],[(0,[z30,z6,z1,z636,z3,z8]),(0,[z6,z1,z2,z3,z933,z8]),(1,[z6,z1,z3,z778,z5]),(0,[z295,z6,z1,z2,z3,z215]),(0,[z6,z1,z23,z2,z68,z8]),(0,[z1,z2,z3,z8,z934,z26])],[(0,[z6,z713,z2,z3,z8,z5]),(0,[z6,z1,z2,z24,z238,z59]),(0,[z1,z2,z712,z3,z8,z26])],[(0,[z6,z935,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z71,z26]),(0,[z0,z6,z1,z2,z3,z758]),(0,[z130,z1,z2,z3,z8,z26]),(0,[z6,z1,z2,z3,z754,z5]),(0,[z6,z1,z205,z2,z3,z8])],[(0,[z30,z122,z47,z2,z3,z8]),(0,[z95,z1,z338,z62,z3,z8]),(0,[z227,z6,z1,z2,z63,z5]),(0,[z6,z118,z1,z2,z63,z3]),(0,[z6,z936,z1,z2,z8,z5]),(0,[z30,z6,z1,z3,z8,z155]),(0,[z30,z6,z1,z3,z215,z181])],[(0,[z6,z1,z2,z3,z937,z5]),(0,[z122,z47,z2,z50,z3,z8]),(0,[z6,z1,z2,z3,z8,z938]),(0,[z6,z83,z2,z97,z8,z26]),(0,[z6,z1,z2,z3,z8,z939]),(0,[z6,z2,z3,z99,z842,z5]),(0,[z30,z940,z1,z2,z3,z8]),(0,[z6,z1,z2,z3,z182,z215]),(0,[z941,z1,z14,z2,z3,z8]),(0,[z6,z170,z2,z3,z76,z5])],[(0,[z6,z942,z2,z3,z8,z5]),(0,[z6,z48,z93,z3,z8,z26]),(0,[z6,z1,z65,z943,z8,z5]),(0,[z6,z1,z944,z3,z8,z26]),(0,[z724,z1,z2,z3,z8,z26])]],
   [[(0,[z6,z1,z2,z3,z8,z401]),(0,[z95,z1,z14,z62,z3,z8]),(0,[z6,z118,z2,z61,z3,z8]),(0,[z945,z6,z1,z2,z3,z5]),(0,[z6,z1,z199,z2,z3,z215]),(0,[z103,z6,z1,z2,z3,z292]),(0,[z6,z1,z2,z50,z3,z443]),(0,[z6,z1,z75,z506,z3,z8]),(0,[z6,z1,z2,z839,z3,z5])],[(0,[z6,z1,z2,z3,z8,z946]),(0,[z6,z1,z2,z3,z8,z947]),(0,[z6,z1,z2,z3,z8,z245]),(0,[z30,z6,z1,z565,z3,z8]),(0,[z948,z6,z1,z2,z3,z8])],[(0,[z6,z2,z61,z183,z8,z5]),(0,[z6,z1,z2,z3,z949,z8]),(0,[z6,z1,z2,z50,z3,z618]),(0,[z249,z6,z1,z2,z3,z8]),(0,[z6,z1,z2,z3,z40,z141]),(0,[z198,z6,z1,z3,z8,z181]),(0,[z6,z1,z3,z8,z731,z26])],[(0,[z95,z1,z62,z50,z3,z8]),(0,[z1,z2,z775,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z950]),(0,[z248,z1,z2,z3,z8,z26]),(0,[z6,z1,z2,z3,z8,z222])],[(0,[z6,z1,z2,z3,z951,z8]),(0,[z6,z1,z2,z3,z952,z5]),(0,[z6,z1,z953,z2,z3,z8]),(0,[z6,z1,z2,z330,z59,z5]),(0,[z6,z1,z2,z3,z8,z954]),(0,[z6,z1,z2,z3,z778,z5]),(0,[z6,z1,z2,z3,z8,z955]),(0,[z956,z6,z1,z2,z3,z215]),(0,[z30,z6,z1,z3,z8,z19])],[(0,[z348,z6,z118,z2,z3,z8])],[(0,[z6,z1,z2,z3,z8,z957]),(0,[z124,z198,z6,z1,z3,z8]),(0,[z6,z1,z2,z73,z3,z215]),(0,[z6,z1,z2,z3,z958,z5]),(0,[z6,z1,z2,z3,z624,z26]),(0,[z6,z1,z2,z32,z8,z26]),(0,[z6,z1,z2,z3,z417,z8]),(0,[z6,z1,z959,z2,z3,z8]),(0,[z6,z644,z2,z3,z99,z5]),(0,[z6,z1,z2,z3,z8,z960]),(0,[z6,z1,z14,z3,z8,z789])],[(0,[z6,z118,z1,z2,z3,z8]),(0,[z6,z1,z2,z3,z8,z961]),(0,[z962,z6,z1,z2,z3,z8]),(0,[z6,z1,z2,z963,z3,z8]),(0,[z30,z367,z6,z1,z3,z8]),(0,[z6,z1,z2,z3,z156,z141])]],
   [[(0,[z737,z47,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z964]),(0,[z281,z6,z1,z2,z3,z215]),(0,[z724,z1,z14,z2,z3,z8])],[(0,[z6,z1,z2,z3,z965,z8]),(0,[z103,z1,z2,z3,z229,z5]),(0,[z6,z1,z2,z966,z3,z8]),(0,[z6,z48,z93,z3,z8,z409]),(0,[z6,z2,z3,z8,z5,z967]),(0,[z6,z1,z968,z2,z3,z8])],[(0,[z6,z1,z969,z2,z3,z8]),(0,[z6,z1,z2,z3,z970,z5])],[],[(0,[z6,z1,z971,z3,z8,z5]),(0,[z6,z1,z2,z239,z3,z26]),(0,[z124,z6,z1,z2,z3,z215]),(0,[z6,z1,z2,z50,z3,z412]),(0,[z248,z1,z14,z2,z3,z8]),(0,[z6,z972,z2,z3,z8,z5])],[(0,[z6,z1,z2,z50,z3,z8]),(0,[z6,z1,z14,z3,z8,z686]),(0,[z6,z1,z2,z78,z8,z480]),(0,[z6,z1,z2,z3,z8,z973]),(0,[z6,z1,z2,z3,z8,z974]),(0,[z537,z6,z1,z2,z3,z26])],[(0,[z103,z6,z1,z2,z3,z26]),(0,[z6,z1,z2,z892,z8,z5])],[(0,[z0,z538,z1,z2,z3,z5]),(0,[z6,z1,z2,z3,z975,z8]),(0,[z6,z1,z2,z24,z50,z59])]],
   [[(0,[z6,z976,z2,z3,z8,z5]),(0,[z264,z6,z1,z2,z3,z964]),(0,[z111,z1,z2,z50,z87,z8]),(0,[z6,z977,z1,z2,z3,z8]),(0,[z30,z6,z1,z3,z53,z8]),(0,[z6,z1,z14,z461,z3,z8]),(0,[z6,z1,z14,z3,z8,z492])],[(0,[z6,z1,z2,z62,z3,z215]),(1,[z1,z2,z3,z779,z5]),(0,[z6,z170,z2,z3,z8,z5]),(0,[z978,z6,z1,z3,z8,z5]),(0,[z6,z1,z3,z40,z492,z26]),(0,[z6,z2,z3,z8,z979,z5]),(0,[z6,z1,z980,z2,z3,z8])],[(0,[z6,z1,z981,z2,z3,z8])],[(0,[z122,z47,z2,z3,z8,z26]),(0,[z6,z1,z2,z3,z8,z289]),(0,[z6,z1,z2,z3,z8,z982]),(0,[z6,z2,z74,z10,z76,z5]),(0,[z6,z1,z983,z2,z3,z8]),(0,[z6,z1,z2,z984,z3,z8])],[(0,[z6,z1,z2,z3,z985,z5]),(0,[z6,z1,z2,z3,z8,z986]),(0,[z6,z1,z2,z3,z8,z268]),(0,[z6,z1,z2,z3,z8,z292]),(0,[z0,z1,z2,z3,z4,z268]),(0,[z6,z1,z2,z50,z78,z8]),(0,[z6,z1,z506,z3,z8,z40]),(0,[z6,z1,z75,z3,z156,z26]),(0,[z6,z170,z2,z50,z3,z8])],[(0,[z91,z46,z2,z3,z8,z5]),(0,[z6,z737,z2,z3,z8,z5]),(0,[z6,z1,z2,z720,z8,z5]),(0,[z6,z1,z2,z3,z725,z5]),(0,[z30,z6,z1,z109,z3,z8]),(0,[z6,z987,z2,z3,z8,z5]),(0,[z6,z2,z74,z8,z404,z5]),(0,[z6,z988,z1,z2,z3,z8]),(0,[z6,z1,z2,z3,z8,z989])],[(0,[z64,z1,z2,z29,z8,z26]),(0,[z178,z6,z2,z3,z8,z804]),(0,[z6,z1,z2,z50,z3,z479])],[(0,[z6,z990,z2,z3,z8,z5]),(0,[z66,z43,z1,z2,z3,z31]),(0,[z21,z6,z2,z3,z99,z5]),(0,[z6,z247,z303,z2,z3,z8]),(0,[z6,z1,z2,z3,z285,z5]),(0,[z6,z1,z3,z8,z789,z181])]],
   [[(0,[z95,z1,z62,z3,z8,z26]),(0,[z6,z1,z2,z3,z8,z991]),(0,[z6,z1,z2,z3,z992,z5]),(0,[z6,z1,z2,z3,z779,z5]),(0,[z6,z1,z3,z8,z5,z789])],[(0,[z1,z2,z3,z779,z4,z5]),(0,[z6,z1,z2,z3,z993,z8]),(0,[z33,z6,z1,z3,z40,z426])],[(0,[z348,z6,z2,z183,z8,z5]),(0,[z6,z1,z2,z3,z8,z994]),(0,[z305,z6,z1,z2,z3,z26])],[(0,[z6,z1,z995,z2,z3,z8]),(0,[z6,z1,z996,z2,z3,z8]),(0,[z30,z6,z1,z629,z3,z8]),(0,[z69,z6,z1,z2,z3,z465]),(0,[z997,z6,z1,z2,z3,z8])],[(0,[z6,z1,z2,z3,z8,z998]),(0,[z6,z1,z2,z3,z999,z5]),(0,[z6,z1,z2,z201,z3,z8]),(0,[z6,z1,z2,z3,z215,z4]),(0,[z6,z381,z2,z74,z8,z5]),(0,[z233,z6,z1,z2,z418,z8])],[(0,[z6,z1,z2,z3,z29,z215]),(0,[z6,z1,z2,z3,z313,z5]),(0,[z6,z83,z2,z730,z8,z5]),(0,[z6,z2,z97,z730,z8,z5]),(0,[z325,z6,z1,z2,z3,z26]),(0,[z1,z2,z3,z8,z799,z26])],[(0,[z6,z1,z2,z3,z8,z1000]),(0,[z6,z1,z2,z1001,z8,z5]),(0,[z30,z6,z48,z93,z3,z8]),(0,[z6,z1,z2,z1002,z3,z8]),(0,[z6,z851,z2,z3,z8,z5])],[(0,[z6,z1,z2,z3,z8,z1003]),(0,[z95,z118,z1,z62,z3,z8])]],
   [[(0,[z21,z6,z1,z2,z3,z215]),(0,[z6,z1,z205,z2,z3,z398]),(0,[z6,z477,z2,z3,z8,z209])],[(0,[z6,z1,z2,z3,z1004,z5]),(0,[z6,z1,z14,z2,z63,z3]),(0,[z6,z1,z2,z3,z8,z1005]),(0,[z6,z1,z1006,z2,z3,z8]),(0,[z6,z1,z1007,z2,z3,z8]),(0,[z6,z1,z2,z3,z215,z1008]),(0,[z6,z477,z2,z3,z8,z17])],[(0,[z6,z1,z2,z3,z8,z26]),(0,[z0,z1,z2,z3,z4,z26]),(0,[z6,z1,z2,z3,z8,z1009]),(0,[z6,z1,z2,z376,z8,z18])],[(0,[z227,z6,z1,z2,z50,z8]),(0,[z30,z28,z1,z199,z3,z8]),(0,[z6,z2,z3,z842,z8,z5]),(0,[z30,z248,z1,z2,z3,z8]),(0,[z6,z1,z2,z3,z38,z215]),(0,[z6,z1,z2,z3,z8,z1010])],[(0,[z30,z6,z1,z2,z3,z8]),(0,[z6,z1,z1011,z2,z3,z8]),(0,[z1012,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z1013]),(0,[z6,z484,z2,z3,z8,z169])],[(0,[z6,z1,z2,z3,z8,z1014]),(0,[z6,z1,z2,z3,z8,z1015]),(0,[z0,z1,z2,z3,z779,z5]),(0,[z1016,z1,z2,z3,z8,z5]),(0,[z6,z1017,z1,z2,z3,z8]),(0,[z6,z1,z2,z3,z8,z1018])],[(0,[z6,z1,z2,z1019,z3,z5]),(0,[z348,z6,z2,z63,z3,z5]),(0,[z6,z1,z2,z1020,z3,z8]),(0,[z6,z1,z2,z3,z1021,z313]),(0,[z1022,z1,z2,z3,z8,z5]),(0,[z249,z6,z1,z2,z3,z215])],[(0,[z122,z737,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z1023,z8]),(0,[z6,z1,z1024,z2,z3,z8]),(0,[z6,z381,z2,z74,z8,z296]),(0,[z6,z1,z205,z75,z3,z156]),(0,[z1025,z6,z1,z2,z3,z215])]],
   [[(0,[z111,z1,z2,z392,z8,z5]),(0,[z111,z6,z1,z2,z3,z215]),(0,[z43,z6,z1,z2,z3,z26]),(0,[z6,z1,z2,z3,z1026,z8]),(0,[z6,z1,z2,z3,z313,z296]),(0,[z30,z6,z1,z255,z3,z8]),(0,[z6,z1,z2,z3,z45,z215])],[(0,[z6,z1,z1027,z3,z8,z5]),(0,[z6,z1028,z2,z3,z8,z5])],[(0,[z264,z6,z1,z2,z3,z26]),(0,[z868,z6,z1,z2,z3,z289]),(0,[z6,z1,z2,z3,z688,z26]),(0,[z6,z1,z2,z1029,z3,z8]),(0,[z6,z1,z65,z2,z3,z215]),(0,[z6,z1,z3,z156,z778,z5]),(0,[z6,z1,z75,z202,z3,z156])],[(0,[z6,z1,z14,z2,z3,z8]),(0,[z6,z1,z2,z3,z313,z304]),(0,[z1030,z1,z2,z3,z8,z5]),(0,[z6,z83,z2,z97,z50,z8]),(0,[z30,z6,z1,z2,z78,z8]),(0,[z6,z1,z2,z567,z8,z18]),(0,[z6,z1,z506,z2,z3,z8]),(0,[z198,z6,z1,z2,z3,z156])],[(0,[z6,z1,z2,z3,z8,z1031]),(1,[z1,z775,z3,z8,z5]),(0,[z69,z1,z2,z3,z8,z788]),(0,[z43,z6,z1,z2,z50,z3]),(0,[z6,z1,z2,z3,z8,z409]),(0,[z916,z1,z2,z3,z8,z5]),(0,[z6,z1,z498,z2,z3,z8]),(0,[z6,z503,z2,z74,z8,z5]),(0,[z312,z6,z1,z2,z3,z215]),(0,[z57,z6,z1,z2,z182,z8])],[(0,[z6,z1,z2,z3,z590,z26]),(0,[z103,z116,z1,z2,z3,z26]),(0,[z1,z2,z3,z8,z31,z788]),(0,[z124,z125,z73,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z1032]),(0,[z33,z6,z1,z3,z38,z40]),(0,[z249,z6,z1,z75,z3,z156])],[(0,[z28,z1,z199,z3,z8,z5]),(0,[z264,z6,z1,z2,z50,z3]),(0,[z66,z1,z2,z3,z8,z31]),(0,[z6,z1,z2,z3,z8,z1033]),(0,[z6,z1,z2,z344,z3,z26]),(0,[z79,z6,z2,z3,z8,z143])],[(0,[z6,z1,z2,z3,z8,z1034]),(1,[z6,z756,z3,z8,z5]),(0,[z6,z1,z2,z3,z842,z5]),(0,[z33,z6,z1,z39,z3,z40]),(0,[z33,z30,z6,z1,z3,z40]),(0,[z249,z6,z1,z506,z3,z8])]],
   [[(0,[z6,z338,z2,z61,z3,z8]),(0,[z6,z1,z1035,z3,z8,z5]),(0,[z6,z1,z2,z1036,z8,z5]),(0,[z21,z6,z2,z3,z842,z5])],[(0,[z6,z1,z2,z1037,z3,z8]),(0,[z6,z247,z1,z2,z3,z215]),(0,[z33,z6,z1,z14,z3,z40]),(0,[z6,z1,z2,z50,z3,z215])],[(0,[z6,z1,z2,z3,z8,z1038]),(0,[z6,z1,z2,z3,z8,z1039]),(0,[z6,z1,z756,z3,z8,z5]),(0,[z6,z1,z14,z2,z78,z8]),(0,[z6,z9,z2,z78,z10,z5]),(0,[z6,z306,z1,z2,z3,z215])],[(0,[z6,z1,z1040,z3,z8,z5]),(0,[z6,z1,z775,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z1041]),(0,[z6,z1,z2,z3,z1042,z8]),(0,[z6,z2,z730,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z1043]),(0,[z6,z1,z2,z1044,z3,z8]),(0,[z6,z1,z2,z32,z50,z8]),(0,[z30,z6,z942,z2,z3,z8])],[(0,[z6,z1,z1045,z2,z3,z8]),(0,[z1,z2,z1046,z3,z8,z5]),(0,[z6,z247,z2,z3,z8,z169]),(0,[z6,z1,z2,z473,z3,z26]),(0,[z30,z6,z1,z2,z1001,z8]),(0,[z6,z1,z2,z3,z215,z215]),(0,[z6,z1,z2,z107,z3,z215]),(0,[z146,z6,z456,z1,z2,z8])],[(0,[z6,z1,z2,z3,z8,z1047])],[(0,[z6,z1,z2,z63,z3,z5]),(1,[z6,z1,z2,z3,z734]),(0,[z6,z1,z2,z3,z8,z1048])],[(0,[z1049,z6,z1,z2,z3,z8]),(0,[z124,z6,z73,z50,z3,z8]),(0,[z198,z6,z48,z1,z3,z8]),(0,[z6,z1,z1050,z2,z3,z8]),(0,[z30,z6,z1,z2,z32,z8]),(0,[z6,z1,z3,z8,z862,z26])]],
   [[(0,[z6,z1,z2,z3,z138,z26]),(0,[z6,z1,z2,z3,z8,z1051]),(0,[z21,z6,z2,z3,z99,z346]),(0,[z6,z1,z75,z3,z156,z222]),(1,[z6,z1,z2,z917,z3])],[(0,[z1052,z1,z2,z3,z8,z5]),(0,[z6,z1,z14,z3,z8,z341]),(0,[z6,z1,z2,z903,z3,z26])],[(0,[z264,z6,z1,z2,z183,z5]),(0,[z6,z1,z2,z3,z8,z1053]),(0,[z6,z1,z2,z3,z289,z734]),(0,[z6,z1,z2,z3,z8,z1054]),(0,[z111,z1,z2,z87,z8,z26]),(0,[z0,z530,z1,z2,z3,z5]),(0,[z6,z1,z2,z3,z1055,z5]),(0,[z281,z6,z1,z2,z3,z15])],[(0,[z264,z6,z1,z2,z3,z908]),(0,[z6,z1,z2,z3,z8,z1056]),(0,[z6,z1,z2,z3,z8,z1057]),(0,[z6,z1,z516,z2,z3,z8]),(1,[z6,z170,z2,z76,z5])],[(0,[z714,z1,z2,z3,z8,z5]),(0,[z1058,z6,z1,z2,z3,z8]),(0,[z6,z2,z3,z842,z10,z5]),(0,[z22,z248,z1,z45,z8,z5]),(0,[z6,z1,z2,z3,z8,z1059])],[(0,[z6,z1,z2,z3,z1060,z8]),(0,[z6,z1,z2,z3,z1061,z8]),(0,[z28,z1,z144,z3,z8,z5]),(0,[z64,z1,z2,z50,z29,z8]),(0,[z1,z2,z3,z791,z8,z5]),(0,[z6,z1,z2,z3,z1062,z8]),(0,[z22,z6,z1,z45,z8,z5]),(0,[z6,z16,z1,z2,z76,z209]),(0,[z1063,z6,z1,z3,z8,z5])],[(0,[z6,z1,z1064,z3,z8,z5]),(0,[z0,z6,z1,z2,z3,z141]),(0,[z6,z1,z2,z3,z40,z26])],[(0,[z6,z1,z2,z1065,z8,z5]),(0,[z103,z1,z2,z201,z3,z229]),(0,[z1066,z1,z2,z3,z8,z5])]],
   [[(0,[z6,z1067,z1,z2,z8,z5]),(0,[z30,z6,z1,z2,z3,z1068])],[(0,[z6,z477,z2,z3,z8,z5]),(0,[z6,z359,z2,z3,z10,z5]),(0,[z178,z6,z2,z3,z8,z179]),(0,[z6,z1,z2,z3,z8,z1069]),(0,[z198,z6,z1,z121,z3,z8]),(0,[z6,z1,z75,z50,z3,z156]),(0,[z6,z1,z2,z217,z182,z8])],[(0,[z6,z1,z1070,z2,z3,z8]),(0,[z6,z1,z2,z3,z8,z1071]),(0,[z6,z1,z2,z3,z215,z179]),(0,[z198,z6,z1,z2,z3,z40]),(0,[z1072,z6,z1,z2,z3,z8]),(0,[z6,z1,z2,z917,z3,z134])],[(0,[z6,z48,z93,z3,z8,z397]),(0,[z6,z1,z2,z3,z404,z5]),(0,[z6,z1,z2,z32,z8,z480]),(0,[z6,z1,z2,z3,z1073,z8]),(0,[z6,z1,z2,z3,z1068,z5]),(0,[z6,z1,z3,z943,z8,z5]),(0,[z6,z1,z2,z3,z156,z26]),(0,[z6,z1,z2,z3,z8,z186]),(0,[z6,z1,z2,z24,z59,z26]),(0,[z57,z6,z1,z2,z841,z8])],[(0,[z28,z6,z1,z2,z3,z734]),(0,[z6,z1,z1074,z2,z3,z8])],[(0,[z6,z1,z2,z3,z8,z1075]),(0,[z6,z1,z2,z396,z3,z26]),(0,[z6,z1,z2,z903,z3,z8]),(0,[z6,z34,z1,z2,z3,z215]),(0,[z6,z484,z2,z3,z8,z323])],[(0,[z64,z6,z1,z2,z3,z215]),(0,[z6,z1,z2,z1076,z8,z5]),(0,[z22,z6,z1,z943,z8,z5]),(0,[z6,z1,z2,z3,z8,z1077])],[(0,[z6,z1,z2,z1078,z3,z8]),(0,[z1079,z1,z2,z3,z8,z5]),(0,[z6,z1,z1080,z2,z3,z8]),(0,[z6,z1,z2,z3,z404,z822]),(0,[z6,z1,z2,z710,z3,z404]),(0,[z6,z1,z2,z3,z215,z40]),(0,[z198,z6,z1,z3,z40,z26]),(0,[z30,z6,z1,z2,z3,z1081]),(0,[z6,z16,z1,z14,z2,z76])]],
   [[(0,[z64,z1,z2,z791,z8,z5]),(0,[z6,z1,z2,z3,z8,z788]),(0,[z130,z1,z14,z2,z3,z8]),(0,[z6,z1,z2,z8,z1082,z5]),(0,[z6,z48,z1,z2,z3,z215]),(1,[z6,z2,z78,z10,z5]),(0,[z30,z6,z1,z2,z3,z215]),(0,[z6,z1,z2,z3,z8,z1083]),(0,[z6,z1,z2,z732,z76,z5])],[(0,[z6,z1,z2,z3,z194,z26]),(0,[z6,z1,z2,z3,z8,z1084]),(0,[z6,z1,z1085,z2,z3,z8]),(0,[z6,z1,z1086,z2,z3,z8]),(0,[z6,z1,z2,z3,z8,z426]),(0,[z281,z6,z1,z2,z202,z3])],[(0,[z6,z1,z14,z149,z3,z8]),(0,[z30,z6,z1,z65,z121,z8])],[(0,[z6,z46,z1,z2,z3,z215]),(0,[z1087,z6,z1,z2,z3,z8]),(0,[z1088,z6,z1,z2,z3,z8]),(0,[z1089,z1,z2,z3,z8,z5]),(0,[z894,z1,z14,z2,z3,z8]),(0,[z1,z14,z2,z712,z3,z8])],[(0,[z6,z1,z2,z1090,z3,z8]),(0,[z6,z1,z2,z3,z1091,z8]),(0,[z30,z6,z1,z2,z183,z8]),(0,[z124,z6,z73,z3,z8,z26]),(0,[z6,z1,z2,z3,z215,z1092]),(0,[z873,z6,z1,z14,z2,z3]),(0,[z911,z1,z2,z3,z8,z26])],[(0,[z6,z1093,z2,z3,z8,z5]),(1,[z198,z6,z1,z3,z40]),(1,[z6,z1,z3,z8,z789])],[(0,[z103,z1,z14,z2,z3,z229]),(0,[z6,z1,z2,z3,z404,z296]),(0,[z6,z1094,z1,z2,z3,z8]),(0,[z6,z1,z2,z917,z3,z26])],[(0,[z6,z1,z1095,z2,z3,z8]),(0,[z124,z30,z6,z73,z3,z8]),(0,[z30,z6,z1,z3,z8,z105]),(0,[z6,z1,z2,z3,z8,z1096]),(0,[z30,z6,z1,z75,z3,z156]),(0,[z6,z1,z14,z2,z3,z215]),(0,[z198,z6,z1,z14,z3,z8])]],
   [[(0,[z6,z1,z3,z1097,z8,z5]),(0,[z6,z1,z1098,z2,z3,z8]),(0,[z6,z1,z338,z2,z183,z8]),(0,[z6,z1,z1099,z2,z3,z8]),(0,[z6,z1,z2,z3,z1100,z5]),(0,[z6,z1,z2,z3,z237,z8]),(0,[z6,z1,z2,z3,z8,z1101])],[(1,[z737,z2,z3,z8,z5]),(0,[z1102,z6,z1,z2,z3,z8]),(0,[z6,z1,z2,z3,z8,z1103]),(0,[z1104,z6,z1,z2,z3,z8]),(0,[z6,z1,z2,z3,z404,z304]),(0,[z30,z6,z1,z506,z3,z8])],[(0,[z1105,z6,z2,z3,z8,z5]),(0,[z6,z83,z1,z2,z3,z215]),(0,[z6,z1,z205,z2,z3,z15])],[(0,[z264,z6,z118,z1,z2,z3]),(0,[z6,z1106,z1,z2,z3,z8]),(0,[z6,z1,z2,z421,z3,z26])],[(0,[z227,z111,z1,z2,z8,z5]),(0,[z6,z1,z2,z3,z8,z1107]),(0,[z6,z1,z1108,z2,z3,z8]),(0,[z6,z1,z93,z2,z3,z215]),(0,[z6,z1,z2,z3,z1109,z8]),(0,[z6,z1,z2,z491,z3,z26]),(0,[z6,z1,z2,z3,z134,z26])],[(0,[z1110,z6,z1,z2,z3,z8]),(0,[z30,z6,z9,z2,z3,z10]),(0,[z282,z6,z1,z2,z3,z215]),(0,[z388,z1,z2,z218,z3,z8]),(0,[z6,z51,z2,z197,z3,z8])],[(0,[z6,z1,z2,z1111,z3,z8]),(0,[z103,z1,z2,z3,z229,z292]),(0,[z6,z1,z2,z3,z8,z1112]),(0,[z178,z6,z2,z54,z3,z8]),(0,[z6,z1,z2,z1113,z3,z8]),(0,[z6,z1,z14,z75,z3,z156]),(0,[z276,z6,z2,z3,z573,z8])],[(0,[z6,z93,z395,z3,z8,z5]),(0,[z6,z1,z2,z3,z215,z18])]],
   [[(0,[z6,z1,z2,z1114,z3,z8]),(0,[z1115,z1,z2,z3,z8,z5]),(0,[z6,z1,z943,z45,z8,z5]),(0,[z6,z1,z2,z3,z1116,z8]),(0,[z918,z1,z14,z2,z3,z8])],[(0,[z227,z1,z2,z29,z8,z5]),(0,[z6,z2,z3,z1117,z8,z5]),(0,[z6,z1,z2,z3,z8,z1118]),(0,[z6,z1119,z1,z2,z3,z8]),(0,[z6,z1,z2,z3,z732,z5])],[(0,[z6,z1120,z1,z2,z3,z8]),(0,[z95,z264,z1,z62,z3,z5]),(0,[z6,z1,z2,z50,z3,z642]),(0,[z6,z1,z65,z121,z8,z5]),(0,[z6,z1,z65,z121,z8,z270]),(0,[z6,z1,z2,z68,z8,z18])],[(0,[z30,z6,z1,z86,z3,z8]),(0,[z91,z46,z2,z50,z3,z8]),(0,[z6,z1,z1121,z2,z63,z3]),(0,[z6,z1,z2,z3,z465,z5]),(0,[z6,z1,z2,z3,z8,z1122]),(0,[z1123,z6,z1,z2,z3,z8])],[(0,[z6,z2,z61,z3,z8,z5]),(0,[z30,z91,z46,z2,z3,z8]),(0,[z1124,z6,z1,z2,z8,z5]),(0,[z6,z1,z2,z3,z1125,z5]),(0,[z6,z1,z2,z121,z3,z215]),(0,[z30,z1052,z1,z2,z3,z8])],[(0,[z124,z6,z243,z3,z8,z5]),(0,[z227,z264,z6,z1,z2,z5]),(0,[z43,z6,z1,z2,z3,z268])],[(0,[z1,z2,z3,z229,z779,z5]),(0,[z6,z1,z2,z3,z1126,z5]),(0,[z1127,z6,z1,z2,z3,z8]),(0,[z6,z1,z2,z3,z1128,z8]),(0,[z30,z6,z1,z3,z8,z181]),(0,[z6,z1,z2,z344,z3,z215]),(0,[z6,z16,z1,z2,z76,z5])],[(0,[z122,z47,z14,z2,z3,z8]),(0,[z6,z2,z61,z50,z3,z8]),(0,[z6,z1,z2,z3,z8,z480]),(0,[z6,z9,z2,z3,z10,z480]),(0,[z6,z1,z2,z1129,z3,z8]),(0,[z6,z16,z170,z2,z76,z5])]],
   [[(0,[z30,z125,z1,z2,z3,z8]),(0,[z6,z1,z2,z3,z8,z1130]),(0,[z6,z83,z2,z97,z8,z5]),(0,[z6,z1,z2,z3,z8,z1131])],[(0,[z6,z1,z2,z3,z8,z758]),(0,[z6,z1,z944,z3,z8,z5]),(0,[z6,z1,z14,z334,z3,z8]),(1,[z6,z2,z730,z8,z5]),(0,[z6,z1,z2,z3,z1132,z215]),(0,[z6,z1,z2,z3,z8,z1133])],[(0,[z124,z6,z756,z3,z8,z5]),(0,[z6,z569,z1,z2,z76,z5]),(0,[z6,z247,z2,z3,z573,z8]),(0,[z178,z6,z2,z3,z8,z143]),(0,[z6,z1,z3,z8,z778,z5]),(0,[z57,z6,z1,z2,z3,z215])],[(0,[z6,z1,z2,z1134,z8,z5]),(0,[z95,z1,z63,z62,z3,z5]),(0,[z6,z48,z14,z93,z3,z8]),(0,[z6,z1,z205,z2,z3,z215])],[(0,[z353,z6,z1,z2,z3,z26]),(0,[z30,z6,z1,z114,z3,z8]),(0,[z103,z1,z2,z3,z229,z26]),(0,[z1135,z1,z2,z3,z8,z5]),(0,[z6,z1,z3,z156,z40,z26]),(0,[z282,z6,z34,z2,z3,z8]),(0,[z311,z6,z1,z2,z3,z15]),(0,[z6,z1,z2,z24,z59,z186])],[(0,[z248,z1,z2,z3,z8,z5]),(0,[z6,z1,z1121,z2,z3,z8]),(0,[z6,z1136,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z1137,z8])],[(0,[z125,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z1138]),(0,[z6,z1,z2,z3,z8,z397]),(0,[z6,z1,z2,z3,z729,z5]),(0,[z6,z1,z2,z97,z404,z5]),(0,[z6,z569,z2,z74,z8,z5]),(0,[z30,z106,z1,z2,z3,z8]),(0,[z6,z1,z2,z3,z215,z5])],[(0,[z28,z1,z199,z3,z8,z401]),(0,[z6,z1139,z2,z3,z8,z5]),(0,[z1140,z1,z2,z3,z8,z5]),(0,[z580,z6,z1,z2,z3,z26]),(0,[z435,z6,z303,z2,z3,z8]),(0,[z233,z6,z1,z2,z3,z215]),(0,[z281,z6,z1,z2,z917,z3])]],
   [[(0,[z6,z1,z2,z32,z8,z5]),(0,[z6,z9,z2,z32,z10,z5]),(0,[z30,z6,z1,z14,z3,z8])],[(0,[z6,z1,z2,z8,z1141,z5]),(0,[z1,z2,z3,z779,z8,z5]),(0,[z0,z1,z2,z50,z3,z4])],[(0,[z122,z130,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z1142]),(0,[z223,z6,z1,z2,z25,z8])],[(0,[z6,z1,z2,z420,z3,z26]),(0,[z1143,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z216,z3,z26]),(0,[z30,z6,z83,z2,z97,z8]),(1,[z6,z1,z943,z8,z5]),(0,[z295,z306,z1,z2,z3,z8]),(0,[z423,z1,z213,z2,z3,z8])],[(0,[z6,z1,z2,z3,z8,z1144]),(0,[z6,z1,z2,z3,z1145,z5]),(0,[z0,z6,z1,z2,z3,z292]),(0,[z6,z1,z39,z2,z3,z8]),(0,[z6,z82,z279,z2,z3,z8]),(0,[z6,z1,z14,z108,z3,z8]),(0,[z6,z170,z2,z3,z8,z26]),(0,[z978,z6,z1,z3,z8,z26]),(0,[z6,z2,z3,z8,z979,z26])],[(0,[z6,z1,z2,z3,z8,z1146]),(0,[z6,z1,z2,z183,z8,z5]),(0,[z6,z1,z2,z1147,z3,z8]),(0,[z111,z1,z2,z791,z8,z5]),(0,[z6,z381,z2,z74,z8,z304])],[(0,[z6,z470,z1,z2,z76,z5]),(0,[z1148,z6,z1,z2,z3,z8]),(0,[z6,z2,z3,z8,z179,z804])],[(0,[z95,z348,z62,z3,z8,z5]),(0,[z95,z30,z1,z62,z3,z8]),(0,[z6,z1,z2,z3,z8,z1149]),(0,[z6,z1,z2,z3,z8,z1150]),(0,[z1,z205,z2,z712,z3,z8])]],
   [[(0,[z91,z46,z2,z3,z8,z26]),(0,[z6,z1,z2,z3,z8,z1151]),(0,[z6,z1,z2,z3,z8,z1152])],[(0,[z6,z1,z2,z3,z8,z1153]),(0,[z111,z1,z14,z2,z87,z8]),(0,[z6,z1154,z2,z3,z8,z5]),(0,[z198,z0,z6,z1,z2,z3]),(0,[z30,z6,z1,z259,z3,z8]),(0,[z6,z1,z65,z50,z121,z8]),(0,[z6,z1,z2,z3,z8,z1155])],[(0,[z91,z2,z148,z3,z8,z5]),(0,[z227,z30,z6,z1,z2,z8]),(0,[z6,z118,z1,z2,z183,z8]),(0,[z6,z381,z2,z74,z313,z5]),(0,[z21,z6,z2,z3,z99,z26]),(0,[z6,z830,z2,z3,z8,z5])],[(0,[z1156,z1,z2,z3,z8,z5]),(0,[z6,z1157,z2,z3,z8,z5]),(0,[z33,z6,z1,z3,z40,z141]),(0,[z6,z170,z2,z3,z59,z5])],[(0,[z348,z6,z2,z3,z8,z5]),(0,[z28,z1,z199,z50,z3,z8]),(0,[z6,z1,z2,z3,z8,z1158]),(0,[z6,z1,z2,z3,z1159,z5]),(0,[z207,z6,z1,z2,z3,z215]),(0,[z30,z6,z1,z2,z1160,z8])],[(0,[z6,z1,z2,z1161,z3,z8]),(0,[z6,z1,z2,z78,z8,z5]),(1,[z6,z2,z3,z8,z804]),(0,[z6,z1,z2,z943,z8,z5]),(0,[z6,z170,z14,z2,z3,z8])],[(0,[z6,z1,z1162,z3,z8,z5]),(0,[z6,z1,z2,z3,z268,z26]),(0,[z6,z1,z2,z3,z1163,z8]),(0,[z6,z1,z2,z3,z1164,z5]),(0,[z6,z1,z2,z97,z3,z215]),(0,[z21,z6,z2,z78,z8,z5]),(0,[z6,z1,z205,z2,z3,z40]),(0,[z6,z1,z2,z3,z8,z1165]),(0,[z6,z1,z2,z107,z316,z8])],[(0,[z6,z381,z2,z74,z8,z26]),(0,[z6,z1,z2,z217,z3,z215]),(1,[z6,z1,z2,z841,z8])]],
   [[(0,[z6,z1,z2,z3,z8,z1166]),(0,[z6,z1,z2,z3,z434,z26]),(0,[z6,z1,z2,z3,z8,z1167]),(0,[z6,z1,z2,z3,z313,z26]),(0,[z6,z1,z2,z3,z8,z804]),(0,[z1168,z6,z1,z2,z3,z8]),(0,[z6,z1,z2,z202,z3,z285])],[(0,[z6,z1,z2,z3,z1169,z5]),(0,[z6,z1,z1170,z2,z3,z8]),(0,[z91,z46,z14,z2,z3,z8]),(0,[z6,z1,z2,z3,z278,z26])],[(0,[z91,z130,z2,z3,z8,z5]),(0,[z30,z264,z6,z1,z2,z3]),(0,[z28,z1,z199,z3,z8,z289]),(0,[z6,z1,z2,z3,z8,z1171]),(0,[z6,z1,z2,z3,z8,z838])],[(0,[z30,z348,z6,z2,z3,z8]),(0,[z66,z1,z2,z3,z8,z157]),(0,[z6,z1172,z1,z2,z3,z8]),(0,[z6,z83,z14,z2,z97,z8]),(0,[z6,z172,z2,z3,z8,z179]),(0,[z30,z6,z1,z2,z3,z1159])],[(0,[z6,z1173,z2,z3,z8,z5]),(0,[z6,z1,z2,z1160,z8,z5])],[(0,[z6,z1,z2,z3,z8,z1174]),(0,[z28,z1,z775,z3,z8,z5]),(0,[z30,z6,z1,z239,z3,z8]),(0,[z43,z6,z1,z14,z2,z3]),(0,[z6,z1,z2,z3,z215,z1175])],[(0,[z6,z1,z2,z3,z1176,z5]),(0,[z124,z6,z14,z73,z3,z8]),(0,[z1177,z6,z1,z2,z3,z8]),(0,[z6,z1,z2,z3,z215,z169]),(0,[z6,z1,z2,z3,z238,z8])],[(0,[z264,z6,z1,z14,z2,z3]),(0,[z124,z6,z498,z73,z3,z8]),(0,[z6,z2,z78,z8,z10,z5]),(0,[z22,z106,z1,z45,z8,z5]),(0,[z6,z1178,z2,z3,z8,z5])]],
   [[(0,[z0,z6,z1,z205,z2,z3])],[(0,[z103,z6,z1,z2,z3,z215]),(0,[z69,z6,z1,z2,z3,z215]),(0,[z6,z1,z2,z1179,z8,z5]),(0,[z6,z1,z14,z2,z32,z8]),(0,[z435,z6,z1,z2,z3,z215]),(0,[z6,z1,z170,z2,z76,z5]),(0,[z198,z6,z1,z3,z8,z571])],[(0,[z6,z1,z2,z3,z8,z1180]),(0,[z106,z1,z2,z3,z8,z5]),(0,[z6,z1,z75,z239,z3,z5]),(0,[z6,z1,z2,z3,z1021,z8]),(0,[z6,z381,z2,z730,z8,z5]),(0,[z6,z1,z2,z3,z1181,z8]),(0,[z6,z1182,z1,z2,z3,z215])],[(0,[z6,z1,z2,z3,z8,z1183]),(0,[z6,z1,z2,z3,z1184,z8]),(0,[z30,z6,z1,z2,z3,z970]),(0,[z30,z755,z1,z2,z3,z8]),(0,[z6,z1,z2,z3,z671,z26])],[(0,[z6,z1,z2,z3,z764,z5]),(1,[z1,z2,z3,z8,z788]),(0,[z6,z9,z2,z3,z10,z5]),(0,[z6,z1,z2,z3,z8,z15]),(0,[z249,z6,z1,z2,z3,z285]),(0,[z6,z1,z2,z3,z134,z215])],[(0,[z6,z1185,z1,z2,z8,z5]),(0,[z1186,z6,z1,z2,z3,z8]),(0,[z30,z6,z1,z2,z3,z313]),(0,[z6,z1,z2,z878,z8,z5]),(0,[z30,z6,z1,z2,z3,z992])],[(0,[z6,z1,z2,z3,z8,z1187]),(0,[z6,z1188,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z1189]),(0,[z33,z6,z1,z2,z3,z15])],[(0,[z95,z6,z1,z2,z3,z215]),(0,[z348,z130,z2,z3,z8,z5]),(0,[z0,z1,z14,z2,z3,z4]),(0,[z6,z1,z2,z1190,z3,z8]),(0,[z66,z6,z1,z2,z3,z465]),(0,[z1191,z1,z2,z3,z8,z5]),(0,[z1192,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z1193,z215]),(0,[z30,z6,z1,z2,z24,z59]),(0,[z6,z1,z1194,z2,z3,z8]),(0,[z6,z477,z2,z50,z3,z8]),(0,[z6,z1,z2,z3,z475,z26])]],
   [[(0,[z30,z6,z1,z102,z3,z8]),(0,[z388,z6,z1,z2,z3,z465]),(0,[z940,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z1195,z3,z215])],[(0,[z578,z6,z1,z2,z3,z26]),(0,[z46,z737,z2,z3,z8,z5]),(0,[z1196,z6,z2,z3,z8,z5]),(0,[z28,z1,z199,z3,z8,z26]),(0,[z6,z1,z2,z1197,z3,z8]),(0,[z6,z1,z14,z627,z3,z8]),(0,[z6,z1198,z2,z3,z8,z5])],[(0,[z6,z1,z2,z8,z1199,z5]),(0,[z6,z1,z2,z1200,z3,z8]),(0,[z66,z1,z2,z543,z3,z8]),(0,[z1201,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z1202]),(0,[z6,z1,z121,z943,z8,z5]),(0,[z890,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z1203,z3,z8])],[(0,[z227,z6,z118,z1,z2,z8]),(0,[z6,z1,z2,z3,z8,z1204]),(0,[z30,z6,z1,z322,z3,z8]),(0,[z57,z6,z1,z2,z25,z8]),(0,[z6,z1,z1035,z3,z8,z26]),(0,[z6,z1,z2,z1036,z8,z26])],[(0,[z6,z1,z2,z1205,z8,z5]),(0,[z6,z1206,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z1207]),(0,[z6,z1,z14,z448,z3,z8]),(0,[z6,z381,z2,z50,z74,z8]),(0,[z6,z1,z2,z3,z8,z1208]),(0,[z30,z6,z1,z14,z3,z215])],[(0,[z6,z1,z2,z3,z8,z1209]),(0,[z6,z1,z2,z3,z8,z1210]),(0,[z6,z170,z2,z24,z8,z5])],[(0,[z6,z1,z2,z1211,z3,z8]),(0,[z1212,z6,z1,z2,z3,z8]),(0,[z6,z1,z2,z78,z10,z5]),(0,[z6,z9,z2,z50,z3,z10]),(0,[z164,z6,z1,z2,z3,z215]),(0,[z30,z6,z1,z3,z8,z523]),(0,[z6,z170,z2,z8,z76,z5])],[(0,[z6,z1,z2,z3,z482,z26]),(0,[z6,z1,z2,z50,z3,z285])]],
   [[(0,[z6,z1,z2,z3,z8,z1213]),(0,[z198,z6,z1,z75,z3,z8]),(0,[z6,z1,z2,z50,z917,z3])],[(0,[z6,z1,z2,z3,z8,z1214]),(0,[z6,z1,z2,z1215,z8,z5]),(0,[z6,z1,z2,z3,z664,z26])],[(0,[z6,z1,z1216,z2,z3,z5]),(0,[z1,z199,z775,z3,z8,z5]),(0,[z6,z1,z2,z24,z77,z5]),(0,[z30,z6,z1,z696,z3,z8]),(0,[z312,z6,z1,z2,z217,z8])],[(0,[z6,z1,z2,z3,z8,z1217]),(0,[z6,z1,z2,z3,z8,z1218])],[(0,[z227,z6,z2,z61,z8,z5]),(0,[z6,z1,z1219,z2,z3,z8]),(0,[z6,z1,z2,z3,z1220,z5]),(0,[z6,z1,z14,z65,z121,z8])],[(0,[z6,z1,z2,z63,z50,z3]),(0,[z1,z2,z3,z8,z788,z5]),(0,[z6,z1221,z1,z2,z3,z5]),(0,[z6,z1,z2,z3,z8,z215])],[(0,[z6,z1,z2,z1222,z3,z5]),(0,[z6,z1,z14,z2,z183,z8])],[(0,[z6,z1,z1223,z2,z3,z8]),(0,[z453,z1,z62,z3,z8,z5]),(0,[z6,z2,z3,z78,z10,z5]),(0,[z33,z6,z1,z3,z40,z5]),(0,[z33,z6,z1,z2,z3,z215]),(0,[z6,z1,z1224,z2,z3,z8])]],
   [[(0,[z6,z1,z2,z1225,z8,z5]),(0,[z6,z1,z2,z3,z8,z1226]),(0,[z30,z111,z1,z2,z87,z8]),(0,[z66,z1,z2,z3,z8,z788]),(0,[z6,z381,z2,z74,z404,z5]),(0,[z1227,z6,z1,z2,z3,z8]),(0,[z22,z6,z1,z45,z8,z26]),(0,[z1063,z6,z1,z3,z8,z26])],[(0,[z6,z1,z2,z3,z8,z1228]),(0,[z6,z2,z3,z8,z804,z169]),(0,[z6,z829,z2,z3,z8,z5]),(0,[z6,z1,z2,z107,z8,z18]),(0,[z281,z6,z1,z2,z50,z3])],[(0,[z6,z1,z384,z2,z3,z26]),(0,[z227,z248,z1,z2,z8,z5]),(0,[z6,z470,z1,z2,z3,z26]),(0,[z941,z1,z2,z3,z8,z5]),(0,[z6,z1,z2,z3,z8,z789]),(0,[z6,z1,z2,z50,z3,z413])],[(0,[z6,z1,z2,z1229,z8,z5]),(0,[z227,z6,z1,z2,z8,z5]),(0,[z6,z1230,z1,z2,z3,z5]),(0,[z6,z1,z2,z3,z1081,z5])],[(0,[z6,z1,z2,z3,z1231,z5]),(0,[z6,z2,z3,z8,z5,z1232]),(0,[z6,z477,z2,z3,z8,z26])],[(0,[z6,z1,z2,z1233,z8,z5]),(0,[z264,z6,z1,z338,z2,z3]),(0,[z6,z1,z2,z3,z848,z5]),(0,[z6,z1234,z1,z2,z3,z5]),(0,[z103,z1,z2,z3,z157,z5]),(0,[z6,z1,z2,z917,z3,z8])],[(0,[z318,z1,z62,z3,z8,z5]),(0,[z6,z14,z2,z61,z3,z8]),(0,[z64,z1,z14,z2,z29,z8]),(0,[z33,z6,z1,z396,z3,z5]),(0,[z116,z1,z2,z3,z8,z70]),(0,[z6,z48,z756,z3,z8,z5]),(0,[z6,z1,z2,z3,z404,z26])],[(0,[z6,z1,z2,z1235,z8,z5]),(0,[z6,z1,z2,z1236,z3,z8]),(0,[z1,z2,z3,z8,z934,z5]),(0,[z6,z490,z2,z3,z8,z169]),(0,[z6,z1,z2,z3,z15,z26]),(0,[z6,z1,z2,z3,z523,z26]),(0,[z6,z1,z2,z3,z53,z26])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 512) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 512).take 505) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1017).take 308) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1325)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [512, 505, 308] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 72).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 72).take 73).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 145).take 73).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 218).take 38).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [72, 73, 73, 38] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_nil pcend))))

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

end PEqualNP.Outside.L_meta_92085

theorem PEqualNP.Outside.L_meta_92085 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241832 * 2 ^ 32 + 4008239104) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241832 * 2 ^ 32 + 4008239104) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_92085.solve