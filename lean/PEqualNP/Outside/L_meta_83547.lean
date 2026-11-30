import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83547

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
  Nat.testBit (3939033216 * 2 ^ 32 + 3901284480) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x4215e0e1b0dae1b4#64 ++ 0x04215e0e1b0dae1b#64 ++ 0x7f3fe1e3f1ffe3ff#64 ++ 0x77f3fe1e3f1ffe3f#64 : BitVec 256),
   (0x214c0f6c562d6c52#64 ++ 0x0214c0f6c562d6c5#64 ++ 0xbfcc3ffc7e3ffc75#64 ++ 0xfbfcc3ffc7e3ffc7#64 : BitVec 256),
   (0x10b03616eb4616e1#64 ++ 0x210b03616eb4616e#64 ++ 0xd7f03e3fffc63ff9#64 ++ 0xfd7f03e3fffc63ff#64 : BitVec 256),
   (0x09eec03b0db83b00#64 ++ 0x909eec03b0db83b0#64 ++ 0xe7ffc03f8ff83f8e#64 ++ 0x5e7ffc03f8ff83f8#64 : BitVec 256),
   (0x06fb7b800ff78000#64 ++ 0x706fb7b800ff7800#64 ++ 0xfbffffc00fffc00f#64 ++ 0x9fbffffc00fffc00#64 : BitVec 256),
   (0xfeffbdfff0000000#64 ++ 0x0feffbdfff000000#64 ++ 0x02fffffff000000f#64 ++ 0xe02fffffff000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [11, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x06fb398000000000 0x006fb39800000000 0x02ffffc00000000f 0x802ffffc00000000

def z1 : W := mkw 0x06fb7b800ff78000 0x706fb7b800ff7800 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z2 : W := mkw 0x09eec03b0db83b00 0x909eec03b0db83b0 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z3 : W := mkw 0x10000416e00016e1 0x010000416e00016e 0x0400003ff0003ff0 0x60400003ff0003ff

def z4 : W := mkw 0x10b03616eb4616e1 0x210b03616eb4616e 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z5 : W := mkw 0x214c0f6c562d6c52 0x0214c0f6c562d6c5 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z6 : W := mkw 0x4215e0e1b0dae1b4 0x04215e0e1b0dae1b 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z7 : W := mkw 0x425debe1b6ffe1b4 0x0425debe1b6ffe1b 0xffffffe3ffffe3ff 0xfffffffe3ffffe3f

def z8 : W := mkw 0xfeffbdfff0000000 0x0feffbdfff000000 0x02fffffff000000f 0xe02fffffff000000

def z9 : W := mkw 0x4215e0e1b0dae1b4 0x04215e0e1b0dae1b 0x4433c023f1c023fa 0x64433c023f1c023f

def z10 : W := mkw 0x0000400000d28000 0x00000400000d2800 0x7900000001ffc000 0x17900000001ffc00

def z11 : W := mkw 0x000042000ff78000 0x7000042000ff7800 0xf90000000fffc000 0x1f90000000fffc00

def z12 : W := mkw 0x0004c02100982100 0x00004c0210098210 0x673fc02381f8238e 0x5673fc02381f8238

def z13 : W := mkw 0x094ec02904b82900 0x9094ec02904b8290 0x200fc00000380006 0x0200fc0000038000

def z14 : W := mkw 0x08ee803b00000000 0x008ee803b0000000 0x02ffc03f8000000e 0x402ffc03f8000000

def z15 : W := mkw 0x204c0d6c50000000 0x0204c0d6c5000000 0x02cc3ffc70000005 0xe02cc3ffc7000000

def z16 : W := mkw 0x50048477f00877f5 0x050048477f00877f 0x0400003ff0003ff0 0x60400003ff0003ff

def z17 : W := mkw 0x52b5f6f7fbdef7f5 0x252b5f6f7fbdef7f 0xffffffffffffffff 0xffffffffffffffff

def z18 : W := mkw 0x0000400000dae1b4 0x00000400000dae1b 0x7d00000001ffe3f0 0x17d00000001ffe3f

def z19 : W := mkw 0x10b03416e0000000 0x010b03416e000000 0x02f03e3ff0000009 0xe02f03e3ff000000

def z20 : W := mkw 0x08ee803b09001200 0x008ee803b0900120 0xc7ffc03f8fc03f8e 0x5c7ffc03f8fc03f8

def z21 : W := mkw 0x10b03616e2040440 0x010b03616e204044 0x97f03e3ffe063c79 0xf97f03e3ffe063c7

def z22 : W := mkw 0xbcea1d1e40000000 0x0bcea1d1e4000000 0x00c01e1c00000000 0x800c01e1c0000000

def z23 : W := mkw 0x14ea1f164f251641 0x714ea1f164f25164 0x80c01e1c0e001c00 0x880c01e1c0e001c0

def z24 : W := mkw 0x27ff3fec562d6c52 0x027ff3fec562d6c5 0xbffffffc7e3ffc7f 0xfbffffffc7e3ffc7

def z25 : W := mkw 0x00ea40000db00000 0x100ea40000db0000 0xe3ffc0000ff8000e 0x1e3ffc0000ff8000

def z26 : W := mkw 0x00480b0006250000 0x000480b000625000 0xbbcc3fc00e3fc005 0x9bbcc3fc00e3fc00

def z27 : W := mkw 0x0904803b00083b00 0x80904803b00083b0 0x0400003f80003f80 0x40400003f80003f8

def z28 : W := mkw 0x46ffb9e1b0000000 0x046ffb9e1b000000 0x02ffffe3f000000f 0xe02ffffe3f000000

def z29 : W := mkw 0x04ea190000000000 0x004ea19000000000 0x00c01e0000000000 0x800c01e000000000

def z30 : W := mkw 0xf615bde5f0000000 0x0f615bde5f000000 0x023fffe3f000000f 0xe023fffe3f000000

def z31 : W := mkw 0x2104046c50086c52 0x02104046c50086c5 0x3f0c21fc703ffc75 0x73f0c21fc703ffc7

def z32 : W := mkw 0x0904c03b0db83b00 0x90904c03b0db83b0 0xe500003f8ff83f80 0x5e500003f8ff83f8

def z33 : W := mkw 0xfeffbffffb4616e1 0x2feffbffffb4616e 0xd7ffffffffc63fff 0xfd7ffffffffc63ff

def z34 : W := mkw 0x09eec63f4fbc3f40 0x909eec63f4fbc3f4 0xf7fffe3ffffe3fff 0xff7fffe3ffffe3ff

def z35 : W := mkw 0x0000060442040440 0x0000006044204044 0x97c03e3c7e063c71 0xf97c03e3c7e063c7

def z36 : W := mkw 0x09ea001a0d201a00 0x909ea001a0d201a0 0x80c0001c0e001c00 0x080c0001c0e001c0

def z37 : W := mkw 0x421120c0b042c0b4 0x0421120c0b042c0b 0x180021c07007c071 0x2180021c07007c07

def z38 : W := mkw 0xee4f89e910000000 0x0ee4f89e91000000 0x000fc1c000000006 0x0000fc1c00000000

def z39 : W := mkw 0xfffffdfffdb83b00 0x9fffffdfffdb83b0 0xe7fffffffff83f8f 0xfe7fffffffff83f8

def z40 : W := mkw 0x214c0d6c54282800 0x0214c0d6c5428280 0xa7cc3ffc7e383c05 0xfa7cc3ffc7e383c0

def z41 : W := mkw 0x0603408000908000 0x5060340800090800 0x0003c00000000002 0x00003c0000000000

def z42 : W := mkw 0x044a090004210000 0x5044a09000421000 0x0000000000000000 0x0000000000000000

def z43 : W := mkw 0x00102000a04200a0 0x000102000a04200a 0x57302023f1c623f9 0x757302023f1c623f

def z44 : W := mkw 0x10a016164b041641 0x210a016164b04164 0x80c01e1c0e001c00 0x880c01e1c0e001c0

def z45 : W := mkw 0x4205c0e11098e114 0x04205c0e11098e11 0x280fc1c00039c006 0x0280fc1c00039c00

def z46 : W := mkw 0x094ec0290db83b00 0x9094ec0290db83b0 0xe50fc0000ff83f86 0x1e50fc0000ff83f8

def z47 : W := mkw 0x214c0d6c54296c52 0x0214c0d6c54296c5 0x2c0c01fc7039fc74 0x62c0c01fc7039fc7

def z48 : W := mkw 0xfefbbd9fe0000000 0x0fefbbd9fe000000 0x00f3de1f8000000a 0x800f3de1f8000000

def z49 : W := mkw 0x16fb3d96e0000000 0x016fb3d96e000000 0x02fffffff000000f 0xe02fffffff000000

def z50 : W := mkw 0x06fb3b800f678000 0x706fb3b800f67800 0x98c03fc00e07c001 0x898c03fc00e07c00

def z51 : W := mkw 0x06fb798000d28000 0x006fb798000d2800 0x7bffffc001ffc00f 0x97bffffc001ffc00

def z52 : W := mkw 0x0004006010086010 0x0000400601008601 0x3f0c21e0703fe075 0x73f0c21e0703fe07

def z53 : W := mkw 0x21480f0c46250c42 0x021480f0c46250c4 0x80c01e1c0e001c00 0x880c01e1c0e001c0

def z54 : W := mkw 0xce03808100000000 0x0ce0380810000000 0x0003c00000000002 0x00003c0000000000

def z55 : W := mkw 0x00040664520c6450 0x000040664520c645 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z56 : W := mkw 0x0000400004b18000 0x50000400004b1800 0x280000000039c000 0x0280000000039c00

def z57 : W := mkw 0x09eec0290db82900 0x909eec0290db8290 0xe3ffc0000ff8000e 0x1e3ffc0000ff8000

def z58 : W := mkw 0x010042000fffec52 0x7010042000fffec5 0xfd0000000ffffc70 0x1fd0000000ffffc7

def z59 : W := mkw 0x0000400009d28000 0x70000400009d2800 0x4000000001c00000 0x04000000001c0000

def z60 : W := mkw 0x10b03012a94212a1 0x210b03012a94212a 0x4030000381c00388 0x04030000381c0038

def z61 : W := mkw 0x00102000a0000000 0x000102000a000000 0x02302023f0000009 0x602302023f000000

def z62 : W := mkw 0x04001b0002050000 0x604001b000205000 0x00001e0000000000 0x800001e000000000

def z63 : W := mkw 0x20480f4456254452 0x020480f445625445 0xbbcc3fc07e3fc075 0xbbbcc3fc07e3fc07

def z64 : W := mkw 0x02116080a0d280a0 0x002116080a0d280a 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z65 : W := mkw 0x16fb7f96eff796e1 0x716fb7f96eff796e 0xffffffffffffffff 0xffffffffffffffff

def z66 : W := mkw 0x064b498004b18000 0x5064b498004b1800 0x280fc1c00039c006 0x0280fc1c00039c00

def z67 : W := mkw 0x2104046c50086c52 0x02104046c50086c5 0x0400003c70003c70 0x60400003c70003c7

def z68 : W := mkw 0x06b372800bd68000 0x706b372800bd6800 0xd3f3fe000fc6000b 0x9d3f3fe000fc6000

def z69 : W := mkw 0x06fb7b80aff780a0 0x706fb7b80aff780a 0xffffffe3ffffe3ff 0xfffffffe3ffffe3f

def z70 : W := mkw 0x04fa3b000f670000 0x704fa3b000f67000 0xd3f03e000fc60009 0x9d3f03e000fc6000

def z71 : W := mkw 0xdeb3f093a0d281a4 0x0deb3f093a0d281a 0x4033c00381c0038a 0x04033c00381c0038

def z72 : W := mkw 0x0104c0210db83b00 0x90104c0210db83b0 0xe73fc0238ff83f8e 0x5e73fc0238ff83f8

def z73 : W := mkw 0x40048061b00861b4 0x040048061b00861b 0x04000023f00023f0 0x604000023f00023f

def z74 : W := mkw 0x00ea42000ff78000 0x700ea42000ff7800 0xfbffc0000fffc00e 0x1fbffc0000fffc00

def z75 : W := mkw 0x06fb3b8006250000 0x006fb3b800625000 0xbbffffc00e3fc00f 0x9bbffffc00e3fc00

def z76 : W := mkw 0x16113f84e24784e1 0x616113f84e24784e 0x18003fc07007c071 0xa18003fc07007c07

def z77 : W := mkw 0x06b3308000000000 0x006b330800000000 0x0033c0000000000a 0x00033c0000000000

def z78 : W := mkw 0x4211e081a0d281a4 0x04211e081a0d281a 0x4033c00381c0038a 0x04033c00381c0038

def z79 : W := mkw 0x010040000db83b00 0x9010040000db83b0 0xe50000000ff83f80 0x1e50000000ff83f8

def z80 : W := mkw 0x634dc9e914b9e916 0x0634dc9e914b9e91 0x280fc1c00039c006 0x0280fc1c00039c00

def z81 : W := mkw 0x635defedf6ffedf6 0x0635defedf6ffedf 0xffffffffffffffff 0xffffffffffffffff

def z82 : W := mkw 0x01000200062d6c52 0x001000200062d6c5 0xbd0000000e3ffc70 0x1bd0000000e3ffc7

def z83 : W := mkw 0xf804847ff00861b4 0x0f804847ff00861b 0x0400003ff00023f0 0x60400003ff00023f

def z84 : W := mkw 0x00a0001209001200 0x000a000120900120 0xc7f0003f8fc03f88 0x5c7f0003f8fc03f8

def z85 : W := mkw 0x10b03616e24604e1 0x210b03616e24604e 0x12f03e3ff0060079 0xe12f03e3ff006007

def z86 : W := mkw 0x4315e0e1bdfafbb4 0x94315e0e1bdfafbb 0xff3fe1e3ffffffff 0x7ff3fe1e3fffffff

def z87 : W := mkw 0x0104002800082800 0x0010400280008280 0x0400003c00003c00 0x40400003c00003c0

def z88 : W := mkw 0xdeb3b093a0000000 0x0deb3b093a000000 0x0033c0038000000a 0x00033c0038000000

def z89 : W := mkw 0x4215e2e1bfffe1b4 0x74215e2e1bfffe1b 0xff3fe1e3ffffe3ff 0x7ff3fe1e3ffffe3f

def z90 : W := mkw 0x08a2c01309901300 0x908a2c0130990130 0x4033c00381c0038a 0x04033c00381c0038

def z91 : W := mkw 0x10103604e24604e1 0x210103604e24604e 0x10003e0070060071 0xa10003e007006007

def z92 : W := mkw 0x4215a0e1b0000000 0x04215a0e1b000000 0x023fe1e3f000000f 0x6023fe1e3f000000

def z93 : W := mkw 0x00b072000ff78000 0x700b072000ff7800 0xfbf03e000fffc009 0x9fbf03e000fffc00

def z94 : W := mkw 0x02596b8006f78000 0x002596b8006f7800 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z95 : W := mkw 0x000042000fffe1b4 0x7000042000fffe1b 0xfd0000000fffe3f0 0x1fd0000000fffe3f

def z96 : W := mkw 0x46fffbe1bfffe1b4 0x746fffbe1bfffe1b 0xffffffe3ffffe3ff 0xfffffffe3ffffe3f

def z97 : W := mkw 0xfeffbdfff94212a1 0x2feffbdfff94212a 0x42fffffff1c0038f 0xe42fffffff1c0038

def z98 : W := mkw 0xfeffbdfff0086010 0x0feffbdfff008601 0x3ffffffff03fe07f 0xf3ffffffff03fe07

def z99 : W := mkw 0x00b0300009420000 0x200b030000942000 0x4030000001c00008 0x04030000001c0000

def z100 : W := mkw 0x00480f0446250440 0x000480f044625044 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z101 : W := mkw 0x0000060442040440 0x0000006044204044 0x80c01e1c0e001c00 0x880c01e1c0e001c0

def z102 : W := mkw 0x10b43676fb4e76f1 0x210b43676fb4e76f 0xfffc3ffffffffffd 0xffffc3ffffffffff

def z103 : W := mkw 0xfefffdfff0dae1b4 0x0fefffdfff0dae1b 0x7ffffffff1ffe3ff 0xf7ffffffff1ffe3f

def z104 : W := mkw 0x0ffffbbb0fffbb00 0xf0ffffbbb0fffbb0 0xffffffff8fffff8f 0xdffffffff8fffff8

def z105 : W := mkw 0x2004046c50000000 0x02004046c5000000 0x0000003c70000000 0x60000003c7000000

def z106 : W := mkw 0x28ee8d7f50000000 0x028ee8d7f5000000 0x02fffffff000000f 0xe02fffffff000000

def z107 : W := mkw 0x20000f4452054452 0x020000f445205445 0x18003fc07007c071 0xa18003fc07007c07

def z108 : W := mkw 0x204c0f6c52040440 0x0204c0f6c5204044 0x97cc3ffc7e063c75 0xf97cc3ffc7e063c7

def z109 : W := mkw 0x0000040440000000 0x0000004044000000 0x02c03e3c70000001 0xe02c03e3c7000000

def z110 : W := mkw 0xdeb3f093a9d28000 0x7deb3f093a9d2800 0x4033c00381c0000a 0x04033c00381c0000

def z111 : W := mkw 0x02b172800bd68000 0x202b172800bd6800 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z112 : W := mkw 0x0eb3f09309d29300 0xf0eb3f09309d2930 0x4033c00381c0038a 0x04033c00381c0038

def z113 : W := mkw 0x214c4f6c5fffec52 0x7214c4f6c5fffec5 0xffcc3ffc7ffffc75 0xfffcc3ffc7ffffc7

def z114 : W := mkw 0x00a0001209001200 0x000a000120900120 0x80c0001c0e001c00 0x080c0001c0e001c0

def z115 : W := mkw 0x0004c02100dae1b4 0x00004c02100dae1b 0x7f3fc02381ffe3fe 0x57f3fc02381ffe3f

def z116 : W := mkw 0x635de9e9b4fbe9b6 0x0635de9e9b4fbe9b 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z117 : W := mkw 0x2104006810086812 0x0210400681008681 0x0000000000000000 0x0000000000000000

def z118 : W := mkw 0x435de0e9b4fae9b4 0x0435de0e9b4fae9b 0xffffe1ffffffffff 0x7ffffe1fffffffff

def z119 : W := mkw 0x20480d0c40000000 0x020480d0c4000000 0x00c01e1c00000000 0x800c01e1c0000000

def z120 : W := mkw 0x010042000fffbb00 0xf010042000fffbb0 0xfd0000000fffff80 0x1fd0000000fffff8

def z121 : W := mkw 0x37ff7ffefffffef3 0x737ff7ffefffffef 0xffffffffffffffff 0xffffffffffffffff

def z122 : W := mkw 0x09a6c03b09983b00 0x909a6c03b09983b0 0x4433c03f81c03f8a 0x44433c03f81c03f8

def z123 : W := mkw 0x0000060442040440 0x0000006044204044 0x10003e0070060071 0xa10003e007006007

def z124 : W := mkw 0xfefffdfff9901300 0x9fefffdfff990130 0x42fffffff1c0038f 0xe42fffffff1c0038

def z125 : W := mkw 0x06117b8002d78000 0x606117b8002d7800 0x7b3fffc001ffc00f 0x97b3fffc001ffc00

def z126 : W := mkw 0x09fee03badfa3ba0 0x909fee03badfa3ba 0xf7ffe03ffffe3fff 0x7f7ffe03ffffe3ff

def z127 : W := mkw 0x00ea40120db01200 0x100ea40120db0120 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z128 : W := mkw 0x08a2801300000000 0x008a280130000000 0x0033c0038000000a 0x00033c0038000000

def z129 : W := mkw 0x0ffb7b9a0ff79a00 0xf0ffb7b9a0ff79a0 0xfbffffdc0fffdc0f 0x9fbffffdc0fffdc0

def z130 : W := mkw 0x19eed63f4fbc3f41 0xb19eed63f4fbc3f4 0xe7ffde3f8ff83f8e 0xde7ffde3f8ff83f8

def z131 : W := mkw 0x26113fc45247c452 0x626113fc45247c45 0x18003fc07007c071 0xa18003fc07007c07

def z132 : W := mkw 0xfe5fbdedf0000000 0x0fe5fbdedf000000 0x000fffc070000007 0xa000fffc07000000

def z133 : W := mkw 0xf615fde5f0dae1b4 0x0f615fde5f0dae1b 0x7f3fffe3f1ffe3ff 0xf7f3fffe3f1ffe3f

def z134 : W := mkw 0x4004806110086114 0x0400480611008611 0x0000000000000000 0x0000000000000000

def z135 : W := mkw 0xf804847ff0000000 0x0f804847ff000000 0x0000003ff0000000 0x60000003ff000000

def z136 : W := mkw 0x014c006814286810 0x0014c00681428681 0xbfcc21fc7e3ffc75 0x7bfcc21fc7e3ffc7

def z137 : W := mkw 0xfeffbdfff042c0b4 0x0feffbdfff042c0b 0x1afffffff007c07f 0xe1afffffff007c07

def z138 : W := mkw 0x2148090804210802 0x0214809080421080 0x0000000000000000 0x0000000000000000

def z139 : W := mkw 0x00102200ab4616e1 0x200102200ab4616e 0xd7302023ffc63ff9 0x7d7302023ffc63ff

def z140 : W := mkw 0x214c096814296812 0x0214c09681429681 0x280c01c00039c004 0x0280c01c00039c00

def z141 : W := mkw 0x4affa0fbb0000000 0x04affa0fbb000000 0x02ffe1fff000000f 0x602ffe1fff000000

def z142 : W := mkw 0xbcee9d3f40000000 0x0bcee9d3f4000000 0x02ffde3f8000000e 0xc02ffde3f8000000

def z143 : W := mkw 0x065b698004f38000 0x5065b698004f3800 0x7b3fe1c001ffc00f 0x17b3fe1c001ffc00

def z144 : W := mkw 0x4205c0e11098e114 0x04205c0e11098e11 0x6f3fc1e381f9e38e 0x56f3fc1e381f9e38

def z145 : W := mkw 0x08a6c03309983300 0x908a6c0330998330 0x673fc02381f8238e 0x5673fc02381f8238

def z146 : W := mkw 0x00ea00000d200000 0x100ea00000d20000 0x80c000000e000000 0x080c000000e00000

def z147 : W := mkw 0x014c002804282800 0x0014c00280428280 0xa7cc003c0e383c04 0x5a7cc003c0e383c0

def z148 : W := mkw 0x09eac01b0db01b00 0x909eac01b0db01b0 0xc0f3c01f8fc01f8a 0x0c0f3c01f8fc01f8

def z149 : W := mkw 0x00000b0002050000 0x000000b000205000 0x18003fc00007c001 0x818003fc00007c00

def z150 : W := mkw 0xfefffdfff4b18000 0x5fefffdfff4b1800 0x2afffffff039c00f 0xe2afffffff039c00

def z151 : W := mkw 0x19eec43fedb83fe1 0x919eec43fedb83fe 0xe7ffc03ffff83ffe 0x7e7ffc03ffff83ff

def z152 : W := mkw 0x10b03616eb4616e1 0x210b03616eb4616e 0x50303e03f1c603f9 0xa50303e03f1c603f

def z153 : W := mkw 0x29eecf7f5fbd7f52 0x929eecf7f5fbd7f5 0xffffffffffffffff 0xffffffffffffffff

def z154 : W := mkw 0xf6fb7fc4fff78000 0x7f6fb7fc4fff7800 0xfbffffc07fffc00f 0xbfbffffc07fffc00

def z155 : W := mkw 0x31fc3f7eff6f7ef3 0x231fc3f7eff6f7ef 0xfffc3ffffffffffd 0xffffc3ffffffffff

def z156 : W := mkw 0x52b1f093a9d293a5 0x252b1f093a9d293a 0x4033c00381c0038a 0x04033c00381c0038

def z157 : W := mkw 0x0211608000d28000 0x00211608000d2800 0x7b3fe1c001ffc00f 0x17b3fe1c001ffc00

def z158 : W := mkw 0x614c8f6df62d6df6 0x0614c8f6df62d6df 0xbfcc3ffffe3ffff5 0xfbfcc3ffffe3ffff

def z159 : W := mkw 0x29eecf3f4fbd3f42 0x929eecf3f4fbd3f4 0xe7ffde3f8ff83f8e 0xde7ffde3f8ff83f8

def z160 : W := mkw 0xffffbffff62d6c52 0x0ffffbffff62d6c5 0xbffffffffe3ffc7f 0xfbffffffffe3ffc7

def z161 : W := mkw 0x49eec07bbdb87bb4 0x949eec07bbdb87bb 0xe7ffc03ffff83ffe 0x7e7ffc03ffff83ff

def z162 : W := mkw 0x214c0d6c50086c52 0x0214c0d6c50086c5 0x06cc3ffc70003c75 0xe06cc3ffc70003c7

def z163 : W := mkw 0x19fef63feffe3fe1 0xb19fef63feffe3fe 0xf7fffe3ffffe3fff 0xff7fffe3ffffe3ff

def z164 : W := mkw 0xdeb3f093a9901300 0x9deb3f093a990130 0x4033c00381c0038a 0x04033c00381c0038

def z165 : W := mkw 0x014cc02904b82900 0x0014cc02904b8290 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z166 : W := mkw 0x094c803b04283b00 0x8094c803b04283b0 0xa7cc003f8e383f84 0x5a7cc003f8e383f8

def z167 : W := mkw 0x4215e0e1b0982100 0x04215e0e1b098210 0x673fe1e3f1f8238f 0x7673fe1e3f1f8238

def z168 : W := mkw 0xf75d3fecf62d6c52 0x0f75d3fecf62d6c5 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z169 : W := mkw 0x31fc3f7ef62d6c52 0x031fc3f7ef62d6c5 0xbffc3ffffe3ffc7d 0xfbffc3ffffe3ffc7

def z170 : W := mkw 0x04ea1b000f250000 0x704ea1b000f25000 0x80c01e000e000000 0x880c01e000e00000

def z171 : W := mkw 0x46fffbe11fffe114 0x746fffbe11fffe11 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z172 : W := mkw 0x06b3708009d28000 0x706b3708009d2800 0x4033c00001c0000a 0x04033c00001c0000

def z173 : W := mkw 0x06eb49800db18000 0x506eb49800db1800 0xebffc1c00ff9c00e 0x1ebffc1c00ff9c00

def z174 : W := mkw 0xffffbdfffd201a00 0x9ffffbdfffd201a0 0x82fffffffe001c0f 0xe82fffffffe001c0

def z175 : W := mkw 0x000042000bdef7f5 0x2000042000bdef7f 0xfd0000000ffffff0 0x1fd0000000ffffff

def z176 : W := mkw 0x000002000b4616e1 0x2000002000b4616e 0xd50000000fc63ff0 0x1d50000000fc63ff

def z177 : W := mkw 0x6104846df0086df6 0x06104846df0086df 0x0400003ff0003ff0 0x60400003ff0003ff

def z178 : W := mkw 0x0effb9bb00000000 0x00effb9bb0000000 0x02ffffff8000000f 0xc02ffffff8000000

def z179 : W := mkw 0x4004c061b09861b4 0x04004c061b09861b 0x673fc023f1f823fe 0x7673fc023f1f823f

def z180 : W := mkw 0x46fff9e1b0dae1b4 0x046fff9e1b0dae1b 0x7fffffe3f1ffe3ff 0xf7fffffe3f1ffe3f

def z181 : W := mkw 0x10b03416e00016e1 0x010b03416e00016e 0x06f03e3ff0003ff9 0xe06f03e3ff0003ff

def z182 : W := mkw 0x214c0f6c562d6c52 0x0214c0f6c562d6c5 0xa8cc1fdc0e39dc04 0x8a8cc1fdc0e39dc0

def z183 : W := mkw 0x0100420006ffedf6 0x00100420006ffedf 0xfd0000000ffffff0 0x1fd0000000ffffff

def z184 : W := mkw 0x12b17696ebd696e1 0x212b17696ebd696e 0xffffffffffffffff 0xffffffffffffffff

def z185 : W := mkw 0x1000160442040441 0x2100016044204044 0x00001e0000000000 0x800001e000000000

def z186 : W := mkw 0x00000200024604e1 0x200000200024604e 0x1000000000060070 0x0100000000006007

def z187 : W := mkw 0x29eec97b1db97b12 0x929eec97b1db97b1 0xefffc1ff8ff9ff8e 0x5efffc1ff8ff9ff8

def z188 : W := mkw 0x62112fc4f247c4f6 0x062112fc4f247c4f 0x18003fc07007c071 0xa18003fc07007c07

def z189 : W := mkw 0x04a2100009000000 0x704a210000900000 0x0000000000000000 0x0000000000000000

def z190 : W := mkw 0x07fb7b800fffbb00 0xf07fb7b800fffbb0 0xffffffc00fffff8f 0x9ffffffc00fffff8

def z191 : W := mkw 0x4bffe0fbbdb83b00 0x94bffe0fbbdb83b0 0xe7ffe1fffff83f8f 0x7e7ffe1fffff83f8

def z192 : W := mkw 0x06113b8002478000 0x606113b800247800 0x18003fc00007c001 0x818003fc00007c00

def z193 : W := mkw 0x0100000000086c52 0x00100000000086c5 0x0400000000003c70 0x00400000000003c7

def z194 : W := mkw 0x4215e0e1b0dae1b4 0x04215e0e1b0dae1b 0x683fc1c381f9c38e 0x0683fc1c381f9c38

def z195 : W := mkw 0xfeffbdfff04200a0 0x0feffbdfff04200a 0x57fffffff1c623ff 0xf57fffffff1c623f

def z196 : W := mkw 0x19fef43fedb83b00 0x919fef43fedb83b0 0xe7fffe3ffff83f8f 0xfe7fffe3ffff83f8

def z197 : W := mkw 0x09a2c0130db83b00 0x909a2c0130db83b0 0xe533c0038ff83f8a 0x1e533c0038ff83f8

def z198 : W := mkw 0x18b2f013a9d213a1 0xb18b2f013a9d213a 0x4033c00381c0038a 0x04033c00381c0038

def z199 : W := mkw 0x004c002800000000 0x0004c00280000000 0x02cc003c00000004 0x402cc003c0000000

def z200 : W := mkw 0x014c0228062d6c52 0x0014c0228062d6c5 0xbfcc003c0e3ffc74 0x5bfcc003c0e3ffc7

def z201 : W := mkw 0x00ea000000000000 0x000ea00000000000 0x02ffc0000000000e 0x002ffc0000000000

def z202 : W := mkw 0x27ff7fec5fffec52 0x727ff7fec5fffec5 0xfffffffc7ffffc7f 0xffffffffc7ffffc7

def z203 : W := mkw 0x4211e0c1b0d2c1b4 0x04211e0c1b0d2c1b 0x5833e1c3f1c7c3fb 0x25833e1c3f1c7c3f

def z204 : W := mkw 0x4bffe0fbbdfafbb4 0x94bffe0fbbdfafbb 0xffffe1ffffffffff 0x7ffffe1fffffffff

def z205 : W := mkw 0x275d3fec566fec52 0x6275d3fec566fec5 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z206 : W := mkw 0x000042000ff796e1 0x7000042000ff796e 0xfd0000000ffffff0 0x1fd0000000ffffff

def z207 : W := mkw 0x0000020006250000 0x0000002000625000 0xb90000000e3fc000 0x1b90000000e3fc00

def z208 : W := mkw 0x421120c0b042c0b4 0x0421120c0b042c0b 0x5f3021e3f1c7e3f9 0x75f3021e3f1c7e3f

def z209 : W := mkw 0xffffbffff6250c42 0x0ffffbffff6250c4 0x82fffffffe001c0f 0xe82fffffffe001c0

def z210 : W := mkw 0x09eec03b0dfafbb4 0x909eec03b0dfafbb 0xffffc03f8ffffffe 0x5ffffc03f8ffffff

def z211 : W := mkw 0x00b0300000000000 0x000b030000000000 0x02f03e0000000009 0x802f03e000000000

def z212 : W := mkw 0x10000416e0000000 0x010000416e000000 0x0000003ff0000000 0x60000003ff000000

def z213 : W := mkw 0x065b7b8006f78000 0x7065b7b8006f7800 0x380fffc0003fc007 0x8380fffc0003fc00

def z214 : W := mkw 0x30fc3f7efb4616e1 0x230fc3f7efb4616e 0xd7fc3fffffc63ffd 0xfd7fc3fffffc63ff

def z215 : W := mkw 0x10b03416e9001200 0x010b03416e900120 0xc7f03e3fffc03f89 0xfc7f03e3fffc03f8

def z216 : W := mkw 0xdeb3b497e0000000 0x0deb3b497e000000 0x02f3fe3ff000000b 0xe02f3fe3ff000000

def z217 : W := mkw 0x0004006010000000 0x0000400601000000 0x020c21e070000005 0x6020c21e07000000

def z218 : W := mkw 0xbcfa3f1eeb4616e1 0x2bcfa3f1eeb4616e 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z219 : W := mkw 0x56fffff7fffff7f5 0x756fffff7fffff7f 0xffffffffffffffff 0xffffffffffffffff

def z220 : W := mkw 0xeeffb9e910000000 0x0eeffb9e91000000 0x02ffffc00000000f 0x802ffffc00000000

def z221 : W := mkw 0x14fa3f16ef6716e1 0x714fa3f16ef6716e 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z222 : W := mkw 0x0000000000000000 0x0000000000000000 0x87c0003c0e003c00 0x587c0003c0e003c0

def z223 : W := mkw 0x0802c00100900100 0x90802c0010090010 0x0003c00000000002 0x00003c0000000000

def z224 : W := mkw 0xfe15bdfff0000000 0x0fe15bdfff000000 0x00003ffff0000001 0xe00003ffff000000

def z225 : W := mkw 0xfa15e4fff0dae1b4 0x0fa15e4fff0dae1b 0x7f3fe1fff1ffe3ff 0x77f3fe1fff1ffe3f

def z226 : W := mkw 0xe60109c010000000 0x0e60109c01000000 0x000001c000000000 0x0000001c00000000

def z227 : W := mkw 0xfefffffffff78000 0x7fefffffffff7800 0xfbffffffffffc00f 0xffbffffffffffc00

def z228 : W := mkw 0x00142060b04a60b0 0x000142060b04a60b 0x7f3c21e3f1ffe3fd 0x77f3c21e3f1ffe3f

def z229 : W := mkw 0x00102604e24604e0 0x000102604e24604e 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z230 : W := mkw 0x0211608000d28000 0x00211608000d2800 0x4033c00001c0000a 0x04033c00001c0000

def z231 : W := mkw 0x10a01616eb0416e1 0x210a01616eb0416e 0x84c01e3ffe003ff0 0xe84c01e3ffe003ff

def z232 : W := mkw 0x2104066c562d6c52 0x02104066c562d6c5 0xbd00003c7e3ffc70 0x7bd00003c7e3ffc7

def z233 : W := mkw 0x5bfff6fffffefff5 0xb5bfff6fffffefff 0xffffffffffffffff 0xffffffffffffffff

def z234 : W := mkw 0x2904847f50087f52 0x82904847f50087f5 0x0400003ff0003ff0 0x60400003ff0003ff

def z235 : W := mkw 0x0000020002040440 0x0000002000204044 0x950000000e063c70 0x1950000000e063c7

def z236 : W := mkw 0x06fb798004b18000 0x506fb798004b1800 0x2affffc00039c00f 0x82affffc00039c00

def z237 : W := mkw 0xf6113dc4f0000000 0x0f6113dc4f000000 0x00003fc070000001 0xa00003fc07000000

def z238 : W := mkw 0x10103616e24616e1 0x210103616e24616e 0x14003e3ff0063ff1 0xe14003e3ff0063ff

def z239 : W := mkw 0x014c0b28062d2800 0x0014c0b28062d280 0xbfcc3ffc0e3ffc05 0xdbfcc3ffc0e3ffc0

def z240 : W := mkw 0x09ee803b00083b00 0x809ee803b00083b0 0x06ffc03f80003f8e 0x406ffc03f80003f8

def z241 : W := mkw 0x294ec96914b96912 0x9294ec96914b9691 0x280fc1c00039c006 0x0280fc1c00039c00

def z242 : W := mkw 0x0000000000000000 0x0000000000000000 0x1700202070062071 0x7170020207006207

def z243 : W := mkw 0x625dadedf0000000 0x0625dadedf000000 0x02fffffff000000f 0xe02fffffff000000

def z244 : W := mkw 0x21ee4f6c5fbd6c52 0x121ee4f6c5fbd6c5 0xfffffffc7ffffc7f 0xffffffffc7ffffc7

def z245 : W := mkw 0x4211e081a0d281a4 0x04211e081a0d281a 0x7b3fe1c381ffc38f 0x17b3fe1c381ffc38

def z246 : W := mkw 0x00b02012a94212a0 0x000b02012a94212a 0xd7f0203fffc63ff9 0x7d7f0203fffc63ff

def z247 : W := mkw 0x06eb5b800fb58000 0x706eb5b800fb5800 0xa8cfdfc00e39c006 0x8a8cfdfc00e39c00

def z248 : W := mkw 0x18feb43fe0000000 0x018feb43fe000000 0x02fffe3ff000000f 0xe02fffe3ff000000

def z249 : W := mkw 0x00000000000016e1 0x000000000000016e 0x0400000000003ff0 0x00400000000003ff

def z250 : W := mkw 0xf94c8f7ff62d6c52 0x0f94c8f7ff62d6c5 0xbfcc3ffffe3ffc75 0xfbfcc3ffffe3ffc7

def z251 : W := mkw 0x094ec02904b82900 0x9094ec02904b8290 0x673fc02381f8238e 0x5673fc02381f8238

def z252 : W := mkw 0x0601098000018000 0x4060109800001800 0x080001c00001c000 0x0080001c00001c00

def z253 : W := mkw 0x0000001200001200 0x0000000120000120 0x0400003f80003f80 0x40400003f80003f8

def z254 : W := mkw 0xfeffffffffffe1b4 0x7feffffffffffe1b 0xffffffffffffe3ff 0xfffffffffffffe3f

def z255 : W := mkw 0x04ea5b000fb50000 0x704ea5b000fb5000 0xe3ffde000ff8000e 0x9e3ffde000ff8000

def z256 : W := mkw 0xee5fa9e9b0000000 0x0ee5fa9e9b000000 0x023fe1e3f000000f 0x6023fe1e3f000000

def z257 : W := mkw 0x10a016164b041641 0x210a016164b04164 0x97c03e3c7e063c71 0xf97c03e3c7e063c7

def z258 : W := mkw 0x11b03616ef6f7ef3 0x211b03616ef6f7ef 0xfff03e3ffffffff9 0xffff03e3ffffffff

def z259 : W := mkw 0x0148000804200800 0x0014800080420080 0x80c0001c0e001c00 0x080c0001c0e001c0

def z260 : W := mkw 0x21480f0c46250c42 0x021480f0c46250c4 0x97c03e3c7e063c71 0xf97c03e3c7e063c7

def z261 : W := mkw 0x52b1f697ebd697e5 0x252b1f697ebd697e 0xd7f3fe3fffc63ffb 0xfd7f3fe3fffc63ff

def z262 : W := mkw 0x10b03416e94212a1 0x210b03416e94212a 0x42f03e3ff1c00389 0xe42f03e3ff1c0038

def z263 : W := mkw 0xfeffbffff2040440 0x0feffbffff204044 0x97fffffffe063c7f 0xf97fffffffe063c7

def z264 : W := mkw 0x4215a0e1b0086010 0x04215a0e1b008601 0x3f3fe1e3f03fe07f 0x73f3fe1e3f03fe07

def z265 : W := mkw 0x16b37092a9d292a1 0x716b37092a9d292a 0x4033c00381c0038a 0x04033c00381c0038

def z266 : W := mkw 0x00b032000b4616e1 0x200b032000b4616e 0xd7f03e000fc63ff9 0x9d7f03e000fc63ff

def z267 : W := mkw 0x1904843fe0083fe1 0x81904843fe0083fe 0x0400003ff0003ff0 0x60400003ff0003ff

def z268 : W := mkw 0x52b5b4f7f0000000 0x052b5b4f7f000000 0x02fffffff000000f 0xe02fffffff000000

def z269 : W := mkw 0x52b5f4f7f0dae1b4 0x052b5f4f7f0dae1b 0x7ffffffff1ffe3ff 0xf7ffffffff1ffe3f

def z270 : W := mkw 0x00b032120b461200 0x200b032120b46120 0xd7f03e3f8fc63f89 0xdd7f03e3f8fc63f8

def z271 : W := mkw 0x06b13b800b478000 0x606b13b800b47800 0xdbf03fc00fc7c009 0x9dbf03fc00fc7c00

def z272 : W := mkw 0x4215e0e1b098e114 0x04215e0e1b098e11 0x2a3fe1e3f039c00f 0x62a3fe1e3f039c00

def z273 : W := mkw 0x214c0d6c54296812 0x0214c0d6c5429681 0x2acc3ffc7039c005 0xe2acc3ffc7039c00

def z274 : W := mkw 0x214c0f2c462d2c42 0x0214c0f2c462d2c4 0xa7cc1e3c0e383c04 0xda7cc1e3c0e383c0

def z275 : W := mkw 0x10b03212ab4616e1 0x210b03212ab4616e 0xd53000038fc63ff8 0x1d53000038fc63ff

def z276 : W := mkw 0x10b03616eb041641 0x210b03616eb04164 0x82f03e3ffe001c09 0xe82f03e3ffe001c0

def z277 : W := mkw 0xf6fb3dc4f0000000 0x0f6fb3dc4f000000 0x02ffffc07000000f 0xa02ffffc07000000

def z278 : W := mkw 0x06fb798009d28000 0x706fb798009d2800 0x42ffffc001c0000f 0x842ffffc001c0000

def z279 : W := mkw 0x46b7f0e1b9dae1b4 0x746b7f0e1b9dae1b 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z280 : W := mkw 0x4215e0e1b0d28000 0x04215e0e1b0d2800 0x7b3fe1e3f1ffc00f 0x77b3fe1e3f1ffc00

def z281 : W := mkw 0x10a0101209001201 0x210a010120900120 0x0000000000000000 0x0000000000000000

def z282 : W := mkw 0xe804806910000000 0x0e80480691000000 0x0000000000000000 0x0000000000000000

def z283 : W := mkw 0x4215e0e110dae114 0x04215e0e110dae11 0x7b3fe1c001ffc00f 0x17b3fe1c001ffc00

def z284 : W := mkw 0x00480b0006250000 0x000480b000625000 0x80c01e000e000000 0x880c01e000e00000

def z285 : W := mkw 0x4ab7e0f3b9daf3b4 0x94ab7e0f3b9daf3b 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z286 : W := mkw 0xf65d3decf0000000 0x0f65d3decf000000 0x02cc3ffc70000005 0xe02cc3ffc7000000

def z287 : W := mkw 0x4205c0e1b098e1b4 0x04205c0e1b098e1b 0x2c0fc1e3f039e3f6 0x62c0fc1e3f039e3f

def z288 : W := mkw 0xfffffffffffe3fe1 0xbfffffffffffe3fe 0xf7fffffffffe3fff 0xff7fffffffffe3ff

def z289 : W := mkw 0x010042000fbd7f52 0x9010042000fbd7f5 0xfd0000000ffffff0 0x1fd0000000ffffff

def z290 : W := mkw 0x00b032000b460000 0x200b032000b46000 0xd3f03e000fc60009 0x9d3f03e000fc6000

def z291 : W := mkw 0x00a4c03309983300 0x000a4c0330998330 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z292 : W := mkw 0x0211208000428000 0x0021120800042800 0x180021c00007c001 0x0180021c00007c00

def z293 : W := mkw 0x09eec07b1db87b10 0x909eec07b1db87b1 0xffffe1ffffffffff 0x7ffffe1fffffffff

def z294 : W := mkw 0x08eec03b09901300 0x908eec03b0990130 0x42ffc03f81c0038e 0x442ffc03f81c0038

def z295 : W := mkw 0x00a006164b041640 0x000a006164b04164 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z296 : W := mkw 0x0000400000d281a4 0x00000400000d281a 0x4000000001c00380 0x04000000001c0038

def z297 : W := mkw 0x09fef23b0ffe3b00 0xb09fef23b0ffe3b0 0xf7fffe3f8ffe3f8f 0xdf7fffe3f8ffe3f8

def z298 : W := mkw 0xfeffbffff6250000 0x0feffbffff625000 0xbbfffffffe3fc00f 0xfbbfffffffe3fc00

def z299 : W := mkw 0xbdea1f1e46250c42 0x0bdea1f1e46250c4 0x80c01e1c0e001c00 0x880c01e1c0e001c0

def z300 : W := mkw 0xffffbdfff0083b00 0x8ffffbdfff0083b0 0x06fffffff0003f8f 0xe06fffffff0003f8

def z301 : W := mkw 0x4205c0e110dae1b4 0x04205c0e110dae1b 0x7d0fc1c001ffe3f6 0x17d0fc1c001ffe3f

def z302 : W := mkw 0x5215f6e5f2dee5f5 0x25215f6e5f2dee5f 0x7f3fffe3f1ffe3ff 0xf7f3fffe3f1ffe3f

def z303 : W := mkw 0x00ea4b000fb50000 0x100ea4b000fb5000 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z304 : W := mkw 0x4affe0fbb0dae1b4 0x04affe0fbb0dae1b 0x7fffe1fff1ffe3ff 0x77fffe1fff1ffe3f

def z305 : W := mkw 0x10b03012a0000000 0x010b03012a000000 0x0030000380000008 0x0003000038000000

def z306 : W := mkw 0xfcee9d7ff0000000 0x0fcee9d7ff000000 0x00c01e3ff0000000 0xe00c01e3ff000000

def z307 : W := mkw 0xfeffbdfff00861b4 0x0feffbdfff00861b 0x06fffffff00023ff 0xe06fffffff00023f

def z308 : W := mkw 0xffffbfffff6f7ef3 0x2ffffbfffff6f7ef 0xffffffffffffffff 0xffffffffffffffff

def z309 : W := mkw 0x20000f0442050442 0x020000f044205044 0x00001e0000000000 0x800001e000000000

def z310 : W := mkw 0x421160c0b0dae1b4 0x0421160c0b0dae1b 0x7d0021c071ffe3f1 0x37d0021c071ffe3f

def z311 : W := mkw 0x0100020006250c42 0x00100020006250c4 0x800000000e001c00 0x0800000000e001c0

def z312 : W := mkw 0x46fffbe1bff78000 0x746fffbe1bff7800 0xfbffffe3ffffc00f 0xffbffffe3ffffc00

def z313 : W := mkw 0x4215e0a1a0daa1a4 0x04215e0a1a0daa1a 0x673fc02381f8238e 0x5673fc02381f8238

def z314 : W := mkw 0x4bffe0bbadfabba4 0x94bffe0bbadfabba 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z315 : W := mkw 0x214c096814296812 0x0214c09681429681 0xafcc01fc0e39fc04 0x5afcc01fc0e39fc0

def z316 : W := mkw 0x4211e081a0d281a4 0x04211e081a0d281a 0x5733e023f1c623fb 0x75733e023f1c623f

def z317 : W := mkw 0x00a0000009000000 0x000a000000900000 0xc3f000000fc00008 0x1c3f000000fc0000

def z318 : W := mkw 0x064b4b800ff78000 0x7064b4b800ff7800 0xf90fc1c00fffc006 0x1f90fc1c00fffc00

def z319 : W := mkw 0x10b03616eb460000 0x210b03616eb46000 0xd3f03e3fffc60009 0xfd3f03e3fffc6000

def z320 : W := mkw 0x00102000a04200a0 0x000102000a04200a 0x1000200070060071 0x2100020007006007

def z321 : W := mkw 0x0004006010086010 0x0000400601008601 0x280c01c00039c004 0x0280c01c00039c00

def z322 : W := mkw 0xfefffdfff0d28000 0x0fefffdfff0d2800 0x7bfffffff1ffc00f 0xf7bfffffff1ffc00

def z323 : W := mkw 0x0000c00100900100 0x00000c0010090010 0x4033c00381c0038a 0x04033c00381c0038

def z324 : W := mkw 0x06117b800ff78000 0x706117b800ff7800 0xf9003fc00fffc001 0x9f9003fc00fffc00

def z325 : W := mkw 0x0fefc9bb0db9bb00 0xd0fefc9bb0db9bb0 0xefffc1ff8ff9ff8e 0x5efffc1ff8ff9ff8

def z326 : W := mkw 0xee4fc9e914b18000 0x5ee4fc9e914b1800 0x280fc1c00039c006 0x0280fc1c00039c00

def z327 : W := mkw 0x31f83f1eef671ee3 0x231f83f1eef671ee 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z328 : W := mkw 0xf904847ff0086c52 0x0f904847ff0086c5 0x0400003ff0003c70 0x60400003ff0003c7

def z329 : W := mkw 0x08eac0130db01300 0x908eac0130db0130 0xe3ffc0038ff8038e 0x1e3ffc0038ff8038

def z330 : W := mkw 0x39feff7fffff7ff3 0xb39feff7fffff7ff 0xffffffffffffffff 0xffffffffffffffff

def z331 : W := mkw 0x10a00416e90016e1 0x010a00416e90016e 0xc7f0003fffc03ff8 0x7c7f0003fffc03ff

def z332 : W := mkw 0xf84c8d7ff0000000 0x0f84c8d7ff000000 0x02cc3ffff0000005 0xe02cc3ffff000000

def z333 : W := mkw 0x0000000000086010 0x0000000000008601 0x3d000000003fe070 0x13d000000003fe07

def z334 : W := mkw 0x42ffe0e1bdfae1b4 0x142ffe0e1bdfae1b 0xffffe1e3ffffe3ff 0x7ffffe1e3ffffe3f

def z335 : W := mkw 0x0010320002460000 0x2001032000246000 0x10003e0000060001 0x810003e000006000

def z336 : W := mkw 0x10102416e04216e1 0x010102416e04216e 0x5730203ff1c63ff9 0x75730203ff1c63ff

def z337 : W := mkw 0x26fb7fc45ff7c452 0x726fb7fc45ff7c45 0xfbffffc07fffc07f 0xbfbffffc07fffc07

def z338 : W := mkw 0xf6113fc4f24604e1 0x2f6113fc4f24604e 0x10003fc070060071 0xa10003fc07006007

def z339 : W := mkw 0x00a0001209001200 0x000a000120900120 0x4030000381c00388 0x04030000381c0038

def z340 : W := mkw 0x521136c4f246c4f5 0x2521136c4f246c4f 0x18003fc07007c071 0xa18003fc07007c07

def z341 : W := mkw 0xfeffbffffb041641 0x2feffbffffb04164 0x82fffffffe001c0f 0xe82fffffffe001c0

def z342 : W := mkw 0x25ea1f0c4f250c42 0x725ea1f0c4f250c4 0x80c01e1c0e001c00 0x880c01e1c0e001c0

def z343 : W := mkw 0xfeffbfffff250000 0x7feffbfffff25000 0x82fffffffe00000f 0xe82fffffffe00000

def z344 : W := mkw 0x07ff7ba80fffa800 0x707ff7ba80fffa80 0xfffffffc0ffffc0f 0xdfffffffc0ffffc0

def z345 : W := mkw 0x0004802100000000 0x0000480210000000 0x023fc0238000000e 0x4023fc0238000000

def z346 : W := mkw 0x19fef03badfa3ba1 0xb19fef03badfa3ba 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z347 : W := mkw 0xf8ee847ff0000000 0x0f8ee847ff000000 0x02ffc03ff000000e 0x602ffc03ff000000

def z348 : W := mkw 0x5215e4f7f0daf7f5 0x05215e4f7f0daf7f 0x7f3fe1fff1ffffff 0x77f3fe1fff1fffff

def z349 : W := mkw 0x50b4b677fb4e77f5 0x250b4b677fb4e77f 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z350 : W := mkw 0xdeb3b093a94212a1 0x2deb3b093a94212a 0x4033c00381c0038a 0x04033c00381c0038

def z351 : W := mkw 0x0900001a00001a00 0x80900001a00001a0 0x0000001c00001c00 0x00000001c00001c0

def z352 : W := mkw 0x2000094010014012 0x0200009401001401 0x080001c00001c000 0x0080001c00001c00

def z353 : W := mkw 0x08ea001a00000000 0x008ea001a0000000 0x00c0001c00000000 0x000c0001c0000000

def z354 : W := mkw 0x21000f44562d6c52 0x021000f44562d6c5 0xbd003fc07e3ffc71 0xbbd003fc07e3ffc7

def z355 : W := mkw 0x29ee8f7f562d6c52 0x029ee8f7f562d6c5 0xbffffffffe3ffc7f 0xfbffffffffe3ffc7

def z356 : W := mkw 0x0004802100082100 0x0000480210008210 0x0400002380002380 0x4040000238000238

def z357 : W := mkw 0xdeb7b0f3b0000000 0x0deb7b0f3b000000 0x023fe1e3f000000f 0x6023fe1e3f000000

def z358 : W := mkw 0x10000616eb4616e1 0x210000616eb4616e 0xd500003fffc63ff0 0x7d500003fffc63ff

def z359 : W := mkw 0x0004c02100982100 0x00004c0210098210 0x200fc00000380006 0x0200fc0000038000

def z360 : W := mkw 0xfeb3bdd7f0000000 0x0feb3bdd7f000000 0x0033ffc3f000000b 0xa0033ffc3f000000

def z361 : W := mkw 0x00a012000b040000 0x200a012000b04000 0x80c01e000e000000 0x880c01e000e00000

def z362 : W := mkw 0x67ffffedffffedf6 0x767ffffedffffedf 0xffffffffffffffff 0xffffffffffffffff

def z363 : W := mkw 0x000002000f250000 0x7000002000f25000 0x800000000e000000 0x0800000000e00000

def z364 : W := mkw 0xfefffdfff098e114 0x0fefffdfff098e11 0x2afffffff039c00f 0xe2afffffff039c00

def z365 : W := mkw 0x294c8f7f562d7f52 0x8294c8f7f562d7f5 0xbfcc3ffffe3ffff5 0xfbfcc3ffffe3ffff

def z366 : W := mkw 0xdefbb993a0000000 0x0defbb993a000000 0x02ffffc38000000f 0x802ffffc38000000

def z367 : W := mkw 0xeeef89fb10000000 0x0eeef89fb1000000 0x02ffc1ff8000000e 0x402ffc1ff8000000

def z368 : W := mkw 0x10b03616eb4616e1 0x210b03616eb4616e 0x90c03e1c7e061c71 0xa90c03e1c7e061c7

def z369 : W := mkw 0x31b4367efb4e7ef3 0x231b4367efb4e7ef 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z370 : W := mkw 0x46fbfb81aff781a4 0x746fbfb81aff781a 0xfbffffc38fffc38f 0x9fbffffc38fffc38

def z371 : W := mkw 0xfefffdfff9d28000 0x7fefffdfff9d2800 0x42fffffff1c0000f 0xe42fffffff1c0000

def z372 : W := mkw 0xb4001d0440000000 0x0b4001d044000000 0x00001e0000000000 0x800001e000000000

def z373 : W := mkw 0x274f4fec56bdec52 0x5274f4fec56bdec5 0xbfcffffc7e3ffc77 0xfbfcffffc7e3ffc7

def z374 : W := mkw 0x06fb7b920ff79200 0x706fb7b920ff7920 0xffffffff8fffff8f 0xdffffffff8fffff8

def z375 : W := mkw 0x0dea1b1a0f251a00 0xf0dea1b1a0f251a0 0x80c01e1c0e001c00 0x880c01e1c0e001c0

def z376 : W := mkw 0xf9eec47ffdb83b00 0x9f9eec47ffdb83b0 0xe7ffc03ffff83f8e 0x7e7ffc03ffff83f8

def z377 : W := mkw 0xee5fe9e9b0dae1b4 0x0ee5fe9e9b0dae1b 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z378 : W := mkw 0xbefb3d9e40000000 0x0befb3d9e4000000 0x02ffffdc0000000f 0x802ffffdc0000000

def z379 : W := mkw 0x06fb3b800f250000 0x706fb3b800f25000 0x82ffffc00e00000f 0x882ffffc00e00000

def z380 : W := mkw 0x26ff3dec50000000 0x026ff3dec5000000 0x02fffffc7000000f 0xe02fffffc7000000

def z381 : W := mkw 0xffffffffffffec52 0x7ffffffffffffec5 0xfffffffffffffc7f 0xffffffffffffffc7

def z382 : W := mkw 0x4215a0e1b00861b4 0x04215a0e1b00861b 0x063fe1e3f00023ff 0x6063fe1e3f00023f

def z383 : W := mkw 0x19ea161e4f241e41 0xb19ea161e4f241e4 0x80c01e1c0e001c00 0x880c01e1c0e001c0

def z384 : W := mkw 0x214c0f6c5f6f7ef3 0x2214c0f6c5f6f7ef 0xffcc3ffc7ffffff5 0xfffcc3ffc7ffffff

def z385 : W := mkw 0x09ee803b0d283b00 0x909ee803b0d283b0 0x84c0003f8e003f80 0x484c0003f8e003f8

def z386 : W := mkw 0x000002000b460000 0x2000002000b46000 0xd10000000fc60000 0x1d10000000fc6000

def z387 : W := mkw 0x214c0f6c562d6c52 0x0214c0f6c562d6c5 0x380c3fc0703fc075 0xa380c3fc0703fc07

def z388 : W := mkw 0x08a2001209001200 0x908a200120900120 0x0000000000000000 0x0000000000000000

def z389 : W := mkw 0x064b4b8006b58000 0x5064b4b8006b5800 0xbbcfffc00e3fc007 0x9bbcfffc00e3fc00

def z390 : W := mkw 0xbcea1f1e4b041641 0x2bcea1f1e4b04164 0x80c01e1c0e001c00 0x880c01e1c0e001c0

def z391 : W := mkw 0x014c062c462c2c40 0x0014c062c462c2c4 0xb7cc3e3c7e3e3c75 0xfb7cc3e3c7e3e3c7

def z392 : W := mkw 0x4215a0e1b04200a0 0x04215a0e1b04200a 0x573fe1e3f1c623ff 0x7573fe1e3f1c623f

def z393 : W := mkw 0x09ea401a0db83b00 0x909ea401a0db83b0 0xe5c0001c0ff83f80 0x1e5c0001c0ff83f8

def z394 : W := mkw 0xffffffffffffbb00 0xfffffffffffffbb0 0xffffffffffffff8f 0xfffffffffffffff8

def z395 : W := mkw 0xefefc9fb1db83b00 0x9efefc9fb1db83b0 0xe7ffc1ff8ff83f8e 0x5e7ffc1ff8ff83f8

def z396 : W := mkw 0x204c0f6c56250000 0x0204c0f6c5625000 0xbbcc3ffc7e3fc005 0xfbbcc3ffc7e3fc00

def z397 : W := mkw 0x29ea0f1e4f251e42 0x929ea0f1e4f251e4 0x80c01e1c0e001c00 0x880c01e1c0e001c0

def z398 : W := mkw 0x4215e0e1b0d281a4 0x04215e0e1b0d281a 0x423fe1e3f1c0038f 0x6423fe1e3f1c0038

def z399 : W := mkw 0x00484b000ff78000 0x700484b000ff7800 0xfbcc3fc00fffc005 0x9fbcc3fc00fffc00

def z400 : W := mkw 0x634dcfed56bded56 0x0634dcfed56bded5 0xbfcffffc7e3ffc77 0xfbfcffffc7e3ffc7

def z401 : W := mkw 0xbcfa3d1ee0000000 0x0bcfa3d1ee000000 0x02f03e3ff0000009 0xe02f03e3ff000000

def z402 : W := mkw 0x0048090004210000 0x0004809000421000 0x280c01c00039c004 0x0280c01c00039c00

def z403 : W := mkw 0x02fb60800df28000 0x102fb60800df2800 0xfbffe1c00fffc00f 0x1fbffe1c00fffc00

def z404 : W := mkw 0xd6113080a0000000 0x0d6113080a000000 0x0000000000000000 0x0000000000000000

def z405 : W := mkw 0x09eec23b0ffe3fe1 0xb09eec23b0ffe3fe 0xf7ffc03f8ffe3ffe 0x5f7ffc03f8ffe3ff

def z406 : W := mkw 0x0611308000428000 0x6061130800042800 0x0000000000000000 0x0000000000000000

def z407 : W := mkw 0x214c0b68162d6812 0x0214c0b68162d681 0xbbcc3fc00e3fc005 0x9bbcc3fc00e3fc00

def z408 : W := mkw 0x0004006010086010 0x0000400601008601 0x0400002070002070 0x6040000207000207

def z409 : W := mkw 0x0000000000000000 0x0000000000000000 0x4730002381c02388 0x54730002381c0238

def z410 : W := mkw 0x0100000004296812 0x0010000000429681 0x280000000039c000 0x0280000000039c00

def z411 : W := mkw 0x09eec03b0db83b00 0x909eec03b0db83b0 0x603fc00381f8038e 0x0603fc00381f8038

def z412 : W := mkw 0x09a4803b09083b00 0x809a4803b09083b0 0xc7f0003f8fc03f88 0x5c7f0003f8fc03f8

def z413 : W := mkw 0xfeffbffff2054452 0x0feffbffff205445 0x1afffffff007c07f 0xe1afffffff007c07

def z414 : W := mkw 0x06fb7b800fffe1b4 0x706fb7b800fffe1b 0xffffffc00fffe3ff 0x9ffffffc00fffe3f

def z415 : W := mkw 0x2104066c520c6c52 0x02104066c520c6c5 0x97c03e3c7e063c71 0xf97c03e3c7e063c7

def z416 : W := mkw 0x465fe9e1b4fbe1b4 0x5465fe9e1b4fbe1b 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z417 : W := mkw 0x00f83b000f670000 0x200f83b000f67000 0xfbfc3fc00fffc00d 0x9fbfc3fc00fffc00

def z418 : W := mkw 0xeefffbe91ff78000 0x7eefffbe91ff7800 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z419 : W := mkw 0xdeb3b697eb4616e1 0x2deb3b697eb4616e 0xd7f3fe3fffc63ffb 0xfd7f3fe3fffc63ff

def z420 : W := mkw 0x214c0f6c562d6c52 0x0214c0f6c562d6c5 0x84c01e3c7e003c70 0xe84c01e3c7e003c7

def z421 : W := mkw 0xfeffbdfff9001200 0x0feffbdfff900120 0xc7ffffffffc03f8f 0xfc7ffffffffc03f8

def z422 : W := mkw 0x10a0141640000000 0x010a014164000000 0x00c01e1c00000000 0x800c01e1c0000000

def z423 : W := mkw 0x09ee803b04282800 0x009ee803b0428280 0xa7ffc03f8e383c0e 0x5a7ffc03f8e383c0

def z424 : W := mkw 0x16fb3f96eb4616e1 0x216fb3f96eb4616e 0xd7ffffffffc63fff 0xfd7ffffffffc63ff

def z425 : W := mkw 0x4b5fe0e9b4fae9b4 0x94b5fe0e9b4fae9b 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z426 : W := mkw 0x635dafedf62d6c52 0x0635dafedf62d6c5 0xbffffffffe3ffc7f 0xfbffffffffe3ffc7

def z427 : W := mkw 0x08a2c01309901300 0x908a2c0130990130 0xc7f3c03f8fc03f8a 0x5c7f3c03f8fc03f8

def z428 : W := mkw 0x06b3708009d28000 0x706b3708009d2800 0x7b3fe1c001ffc00f 0x17b3fe1c001ffc00

def z429 : W := mkw 0x6215efe5f2dfe5f6 0x06215efe5f2dfe5f 0x7f3fffe3f1ffe3ff 0xf7f3fffe3f1ffe3f

def z430 : W := mkw 0x00000000a00000a0 0x000000000a00000a 0x04000023f00023f0 0x604000023f00023f

def z431 : W := mkw 0x20000f4452054452 0x020000f445205445 0x9fc03ffc7e07fc71 0xf9fc03ffc7e07fc7

def z432 : W := mkw 0x4215e6e5f2dee5f4 0x04215e6e5f2dee5f 0xffffffffffffffff 0xffffffffffffffff

def z433 : W := mkw 0x16fb7f96eff78000 0x716fb7f96eff7800 0xfbffffffffffc00f 0xffbffffffffffc00

def z434 : W := mkw 0x2100040c40000c42 0x02100040c40000c4 0x0000001c00001c00 0x00000001c00001c0

def z435 : W := mkw 0x29ee0f7e5f2d7e52 0x929ee0f7e5f2d7e5 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z436 : W := mkw 0x214c0b68162d6c52 0x0214c0b68162d6c5 0xbd0c01c00e3ffc74 0x1bd0c01c00e3ffc7

def z437 : W := mkw 0x4315e2e1b6ffedf6 0x04315e2e1b6ffedf 0xff3fe1e3ffffffff 0x7ff3fe1e3fffffff

def z438 : W := mkw 0x06ff7be01fffe010 0x706ff7be01fffe01 0xffffffe07fffe07f 0xfffffffe07fffe07

def z439 : W := mkw 0xffffbdfff0086c52 0x0ffffbdfff0086c5 0x06fffffff0003c7f 0xe06fffffff0003c7

def z440 : W := mkw 0xee4f8ded50000000 0x0ee4f8ded5000000 0x02cffffc70000007 0xe02cffffc7000000

def z441 : W := mkw 0x004a400004b00000 0x1004a400004b0000 0x200fc00000380006 0x0200fc0000038000

def z442 : W := mkw 0x0014e021a0da21a0 0x00014e021a0da21a 0x773fe023f1fe23ff 0x7773fe023f1fe23f

def z443 : W := mkw 0x420100c01000c014 0x0420100c01000c01 0x080001c00001c000 0x0080001c00001c00

def z444 : W := mkw 0x42b5f2e1bbdee1b4 0x242b5f2e1bbdee1b 0xffffffe3ffffe3ff 0xfffffffe3ffffe3f

def z445 : W := mkw 0x00b03200ab4600a0 0x200b03200ab4600a 0xd7f03e23ffc623f9 0xfd7f03e23ffc623f

def z446 : W := mkw 0x0004002000082000 0x0000400200008200 0x270c002000382004 0x5270c00200038200

def z447 : W := mkw 0x010002000f6f7ef3 0x2010002000f6f7ef 0xfd0000000ffffff0 0x1fd0000000ffffff

def z448 : W := mkw 0x00000000094212a1 0x200000000094212a 0x4000000001c00380 0x04000000001c0038

def z449 : W := mkw 0xef4fc9e914b82900 0x9ef4fc9e914b8290 0x200fc1c000380006 0x0200fc1c00038000

def z450 : W := mkw 0xfeef9dff50000000 0x0feef9dff5000000 0x00cfdfdc00000006 0x800cfdfdc0000000

def z451 : W := mkw 0x00fa72000ff60000 0x300fa72000ff6000 0xf3fffe000ffe000f 0x9f3fffe000ffe000

def z452 : W := mkw 0x06fb7b800ff796e1 0x706fb7b800ff796e 0xffffffc00fffffff 0x9ffffffc00ffffff

def z453 : W := mkw 0x29eec47f5db87f52 0x929eec47f5db87f5 0xe7ffc03ffff83ffe 0x7e7ffc03ffff83ff

def z454 : W := mkw 0x06b37b800bd78000 0x706b37b800bd7800 0x5833ffc001c7c00b 0x85833ffc001c7c00

def z455 : W := mkw 0xfefffdfff0982100 0x0fefffdfff098210 0x67fffffff1f8238f 0xf67fffffff1f8238

def z456 : W := mkw 0x1fffffbfefffbfe1 0xf1fffffbfefffbfe 0xffffffffffffffff 0xffffffffffffffff

def z457 : W := mkw 0xd8008013a0000000 0x0d8008013a000000 0x0000000380000000 0x0000000038000000

def z458 : W := mkw 0xf6113fc4f2054452 0x0f6113fc4f205445 0x18003fc07007c071 0xa18003fc07007c07

def z459 : W := mkw 0x0010200000420000 0x0001020000042000 0x5330200001c60009 0x15330200001c6000

def z460 : W := mkw 0x46113bc0b247c0b4 0x646113bc0b247c0b 0x18003fc07007c071 0xa18003fc07007c07

def z461 : W := mkw 0x18b2f617ebd617e1 0xb18b2f617ebd617e 0xd7f3fe3fffc63ffb 0xfd7f3fe3fffc63ff

def z462 : W := mkw 0x10a016164b041641 0x210a016164b04164 0xc7f01e3f8fc03f88 0xdc7f01e3f8fc03f8

def z463 : W := mkw 0x4215a0e1b042c0b4 0x04215a0e1b042c0b 0x1a3fe1e3f007c07f 0x61a3fe1e3f007c07

def z464 : W := mkw 0x204c0f6c52054452 0x0204c0f6c5205445 0x1acc3ffc7007c075 0xe1acc3ffc7007c07

def z465 : W := mkw 0x06fb7f844ff78440 0x706fb7f844ff7844 0xfffffffc7ffffc7f 0xffffffffc7ffffc7

def z466 : W := mkw 0x00000000000861b4 0x000000000000861b 0x04000000000023f0 0x004000000000023f

def z467 : W := mkw 0x08eec03b0db00000 0x108eec03b0db0000 0xe3ffc03f8ff8000e 0x5e3ffc03f8ff8000

def z468 : W := mkw 0x04ea1b000f250000 0x704ea1b000f25000 0xbbcc3fc00e3fc005 0x9bbcc3fc00e3fc00

def z469 : W := mkw 0x214c4f6c56ffedf6 0x0214c4f6c56ffedf 0xffcc3ffc7ffffff5 0xfffcc3ffc7ffffff

def z470 : W := mkw 0xbdee1f7e562d6c52 0x0bdee1f7e562d6c5 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z471 : W := mkw 0x0048090000000000 0x0004809000000000 0x02cc3fc000000005 0x802cc3fc00000000

def z472 : W := mkw 0x00eec0210db82100 0x100eec0210db8210 0xe7ffc0238ff8238e 0x5e7ffc0238ff8238

def z473 : W := mkw 0x01480b00062d6c52 0x001480b00062d6c5 0xbfcc3fc00e3ffc75 0x9bfcc3fc00e3ffc7

def z474 : W := mkw 0x010040000dfafbb4 0x9010040000dfafbb 0xfd0000000ffffff0 0x1fd0000000ffffff

def z475 : W := mkw 0xffffbdfff4296812 0x0ffffbdfff429681 0x2afffffff039c00f 0xe2afffffff039c00

def z476 : W := mkw 0x09eec03b0db83b00 0x909eec03b0db83b0 0xa0cfc01c0e381c06 0x0a0cfc01c0e381c0

def z477 : W := mkw 0x04ea5b000ff78000 0x704ea5b000ff7800 0xf9c01e000fffc000 0x9f9c01e000fffc00

def z478 : W := mkw 0xfe4f8dfff0000000 0x0fe4f8dfff000000 0x000fc1fff0000006 0x6000fc1fff000000

def z479 : W := mkw 0xbdea1d1e4d201a00 0x9bdea1d1e4d201a0 0x80c01e1c0e001c00 0x880c01e1c0e001c0

def z480 : W := mkw 0xf804847ff00016e1 0x0f804847ff00016e 0x0400003ff0003ff0 0x60400003ff0003ff

def z481 : W := mkw 0xf6113fc4f2478000 0x6f6113fc4f247800 0x18003fc07007c001 0xa18003fc07007c00

def z482 : W := mkw 0xbcea1f1e4f250000 0x7bcea1f1e4f25000 0x80c01e1c0e000000 0x880c01e1c0e00000

def z483 : W := mkw 0xdeb7f0f3b0dae1b4 0x0deb7f0f3b0dae1b 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z484 : W := mkw 0xfeffbffffb460000 0x2feffbffffb46000 0xd3ffffffffc6000f 0xfd3ffffffffc6000

def z485 : W := mkw 0x6315e4edf0daedf6 0x06315e4edf0daedf 0x7f3fe1fff1ffffff 0x77f3fe1fff1fffff

def z486 : W := mkw 0x094ec02904b82900 0x9094ec02904b8290 0xa7cfc03c0e383c06 0x5a7cfc03c0e383c0

def z487 : W := mkw 0x10b07616eff796e1 0x710b07616eff796e 0xfff03e3ffffffff9 0xffff03e3ffffffff

def z488 : W := mkw 0x00102000a04200a0 0x000102000a04200a 0x4030000381c00388 0x04030000381c0038

def z489 : W := mkw 0x10b03416e94216e1 0x210b03416e94216e 0x4430003ff1c03ff8 0x64430003ff1c03ff

def z490 : W := mkw 0x314c0f7ef62d7ef3 0x0314c0f7ef62d7ef 0xbfcc3ffffe3ffff5 0xfbfcc3ffffe3ffff

def z491 : W := mkw 0xffffbdfff4282800 0x0ffffbdfff428280 0xa7fffffffe383c0f 0xfa7fffffffe383c0

def z492 : W := mkw 0xef4f89e914296812 0x0ef4f89e91429681 0x280fc1c00039c006 0x0280fc1c00039c00

def z493 : W := mkw 0x4004c061b0dae1b4 0x04004c061b0dae1b 0x7d000023f1ffe3f0 0x77d000023f1ffe3f

def z494 : W := mkw 0x30b03f56fb4756f3 0x230b03f56fb4756f 0xdff03fffffc7fff9 0xfdff03fffffc7fff

def z495 : W := mkw 0x25ee1f6c5f2d6c52 0x725ee1f6c5f2d6c5 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z496 : W := mkw 0x19fa361eef661ee1 0xb19fa361eef661ee 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z497 : W := mkw 0x000040000db00000 0x1000040000db0000 0xe10000000ff80000 0x1e10000000ff8000

def z498 : W := mkw 0x214c046c54286c52 0x0214c046c54286c5 0xa7cc003c7e383c74 0x7a7cc003c7e383c7

def z499 : W := mkw 0x0004c06110986110 0x00004c0611098611 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z500 : W := mkw 0x214c096814296812 0x0214c09681429681 0x3f0c21e0703fe075 0x73f0c21e0703fe07

def z501 : W := mkw 0x4215a0e1b04ae1b4 0x04215a0e1b04ae1b 0x1c0021e3f007e3f1 0x61c0021e3f007e3f

def z502 : W := mkw 0x0000020002040000 0x0000002000204000 0x93c03e000e060001 0x993c03e000e06000

def z503 : W := mkw 0x27ff7be81fffe812 0x727ff7be81fffe81 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z504 : W := mkw 0x10b03012a94212a1 0x210b03012a94212a 0xc7f0003f8fc03f88 0x5c7f0003f8fc03f8

def z505 : W := mkw 0x2fffffff5fffff52 0xf2fffffff5fffff5 0xffffffffffffffff 0xffffffffffffffff

def z506 : W := mkw 0xfeffbffff24604e1 0x2feffbffff24604e 0x12fffffff006007f 0xe12fffffff006007

def z507 : W := mkw 0x16fb7f964ff79641 0x716fb7f964ff7964 0xfbffffdc0fffdc0f 0x9fbffffdc0fffdc0

def z508 : W := mkw 0xf6b13fd6fb4616e1 0x2f6b13fd6fb4616e 0xd7f03fffffc63ff9 0xfd7f03fffffc63ff

def z509 : W := mkw 0x4205c0e11098e114 0x04205c0e11098e11 0x3f0fe1e0703fe077 0x73f0fe1e0703fe07

def z510 : W := mkw 0x06fb70800df28000 0x706fb70800df2800 0xe3ffc0000ff8000e 0x1e3ffc0000ff8000

def z511 : W := mkw 0x10103604e24604e1 0x210103604e24604e 0x57303e23f1c623f9 0xf57303e23f1c623f

def z512 : W := mkw 0x01a040120db83b00 0x901a040120db83b0 0xe7f0003f8ff83f88 0x5e7f0003f8ff83f8

def z513 : W := mkw 0xf6b13dd6f0000000 0x0f6b13dd6f000000 0x02f03ffff0000009 0xe02f03ffff000000

def z514 : W := mkw 0x52b5f0f3b9daf3b5 0x252b5f0f3b9daf3b 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z515 : W := mkw 0x21480f0c462d6c52 0x021480f0c462d6c5 0xbdc01e1c0e3ffc70 0x9bdc01e1c0e3ffc7

def z516 : W := mkw 0x0000040440000440 0x0000004044000044 0x0400003c70003c70 0x60400003c70003c7

def z517 : W := mkw 0xfeffb9fbb0000000 0x0feffb9fbb000000 0x003fc1c38000000e 0x0003fc1c38000000

def z518 : W := mkw 0x2000044450004452 0x0200004445000445 0x0000000070000070 0x2000000007000007

def z519 : W := mkw 0x19b4b63feb4e3fe1 0xa19b4b63feb4e3fe 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z520 : W := mkw 0x6bffeffffffffff6 0x96bffeffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z521 : W := mkw 0x18feb63feb4616e1 0x218feb63feb4616e 0xd7fffe3fffc63fff 0xfd7fffe3fffc63ff

def z522 : W := mkw 0x31ec1f7e5f2d7e53 0x231ec1f7e5f2d7e5 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z523 : W := mkw 0x0deedb3b0fbd3b00 0xf0deedb3b0fbd3b0 0xe7ffde3f8ff83f8e 0xde7ffde3f8ff83f8

def z524 : W := mkw 0xdeffb0bba0000000 0x0deffb0bba000000 0x02ffc03f8000000e 0x402ffc03f8000000

def z525 : W := mkw 0x4201c08100908104 0x04201c0810090810 0x0003c00000000002 0x00003c0000000000

def z526 : W := mkw 0x294ecf6d56bd6d52 0x9294ecf6d56bd6d5 0xbfcffffc7e3ffc77 0xfbfcffffc7e3ffc7

def z527 : W := mkw 0x00b036044b460440 0x200b036044b46044 0xd7f03e3c7fc63c79 0xfd7f03e3c7fc63c7

def z528 : W := mkw 0xee4fc9e91098e114 0x0ee4fc9e91098e11 0x280fc1c00039c006 0x0280fc1c00039c00

def z529 : W := mkw 0x10fa7616eff616e1 0x310fa7616eff616e 0xf7fffe3ffffe3fff 0xff7fffe3ffffe3ff

def z530 : W := mkw 0xfefffffffff796e1 0x7fefffffffff796e 0xffffffffffffffff 0xffffffffffffffff

def z531 : W := mkw 0x11b07616effe3fe1 0xb11b07616effe3fe 0xf7f03e3ffffe3ff9 0xff7f03e3ffffe3ff

def z532 : W := mkw 0x10000404e00004e1 0x010000404e00004e 0x0000000070000070 0x2000000007000007

def z533 : W := mkw 0x4215e0e1b0dae1b4 0x04215e0e1b0dae1b 0x380fe1c0703fc077 0x2380fe1c0703fc07

def z534 : W := mkw 0x0904802900082900 0x8090480290008290 0x0000000000000000 0x0000000000000000

def z535 : W := mkw 0x31e81f1e4f251e43 0x231e81f1e4f251e4 0x80c01e1c0e001c00 0x880c01e1c0e001c0

def z536 : W := mkw 0x06fb7b800ff78000 0x706fb7b800ff7800 0xc0f3de000fc0000a 0x8c0f3de000fc0000

def z537 : W := mkw 0x421520e0b04ae0b4 0x0421520e0b04ae0b 0x3f0c21e0703fe075 0x73f0c21e0703fe07

def z538 : W := mkw 0xbcee1d7e50000000 0x0bcee1d7e5000000 0x02cc3ffc70000005 0xe02cc3ffc7000000

def z539 : W := mkw 0x064b098000000000 0x0064b09800000000 0x000fc1c000000006 0x0000fc1c00000000

def z540 : W := mkw 0x10a016164b4616e1 0x210a016164b4616e 0xd5c01e1c0fc63ff0 0x9d5c01e1c0fc63ff

def z541 : W := mkw 0x00a0001200000000 0x000a000120000000 0x02f0003f80000008 0x402f0003f8000000

def z542 : W := mkw 0xfffffdfff4b82900 0x9fffffdfff4b8290 0x22fffffff038000f 0xe22fffffff038000

def z543 : W := mkw 0xef4f8fed562d6c52 0x0ef4f8fed562d6c5 0xbfcffffc7e3ffc77 0xfbfcffffc7e3ffc7

def z544 : W := mkw 0x0611398000000000 0x0061139800000000 0x00003fc000000001 0x800003fc00000000

def z545 : W := mkw 0xf8b4b67ffb4616e1 0x2f8b4b67ffb4616e 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z546 : W := mkw 0x16fb7f84eff784e1 0x716fb7f84eff784e 0xfbffffc07fffc07f 0xbfbffffc07fffc07

def z547 : W := mkw 0x01ec003a0d283a00 0x001ec003a0d283a0 0xe7fc003f8ff83f8c 0x5e7fc003f8ff83f8

def z548 : W := mkw 0xdffff0bbadb83b00 0x9dffff0bbadb83b0 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z549 : W := mkw 0x09ee803b0d201a00 0x909ee803b0d201a0 0x82ffc03f8e001c0e 0x482ffc03f8e001c0

def z550 : W := mkw 0x0201408000908000 0x0020140800090800 0x280fc1c00039c006 0x0280fc1c00039c00

def z551 : W := mkw 0xbefb7f9e4ff78000 0x7befb7f9e4ff7800 0xfbffffdc0fffc00f 0x9fbffffdc0fffc00

def z552 : W := mkw 0x46b3f081a9d281a4 0x746b3f081a9d281a 0x4033c00381c0038a 0x04033c00381c0038

def z553 : W := mkw 0x09ea401a0db01a00 0x909ea401a0db01a0 0xe3ffc01c0ff81c0e 0x1e3ffc01c0ff81c0

def z554 : W := mkw 0x42112080a04280a4 0x042112080a04280a 0x0000000000000000 0x0000000000000000

def z555 : W := mkw 0x06fb3b800b460000 0x206fb3b800b46000 0xd3ffffc00fc6000f 0x9d3ffffc00fc6000

def z556 : W := mkw 0x214c0f6c56250c42 0x0214c0f6c56250c4 0x82cc3ffc7e001c05 0xe82cc3ffc7e001c0

def z557 : W := mkw 0x10b03616eb4616e1 0x210b03616eb4616e 0xc0f01e1f8fc01f88 0x8c0f01e1f8fc01f8

def z558 : W := mkw 0x0000400000900000 0x0000040000090000 0x633fc00001f8000e 0x1633fc00001f8000

def z559 : W := mkw 0x0215e0a100daa100 0x00215e0a100daa10 0x7f3fe1e381ffe38f 0x57f3fe1e381ffe38

def z560 : W := mkw 0xac4a090800000000 0x0ac4a09080000000 0x0000000000000000 0x0000000000000000

def z561 : W := mkw 0x464fc9e114b9e114 0x5464fc9e114b9e11 0x280fc1c00039c006 0x0280fc1c00039c00

def z562 : W := mkw 0x635d2fecf66fecf6 0x0635d2fecf66fecf 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z563 : W := mkw 0x0800801300001300 0x8080080130000130 0x0000000380000380 0x0000000038000038

def z564 : W := mkw 0x10b4f637ebde37e1 0x210b4f637ebde37e 0xf7fffe3ffffe3fff 0xff7fffe3ffffe3ff

def z565 : W := mkw 0x09eecb3b0fbd3b00 0x909eecb3b0fbd3b0 0xffffffff8fffff8f 0xdffffffff8fffff8

def z566 : W := mkw 0x0000400009901300 0x9000040000990130 0x4000000001c00380 0x04000000001c0038

def z567 : W := mkw 0xf6113dc4f042c0b4 0x0f6113dc4f042c0b 0x18003fc07007c071 0xa18003fc07007c07

def z568 : W := mkw 0x094ec03b04b83b00 0x9094ec03b04b83b0 0x240fc03f80383f86 0x4240fc03f80383f8

def z569 : W := mkw 0x0000004010004010 0x0000000401000401 0x180021c07007c071 0x2180021c07007c07

def z570 : W := mkw 0x0000400000982100 0x0000040000098210 0x6500000001f82380 0x16500000001f8238

def z571 : W := mkw 0x4b4fc0e914b8e914 0x94b4fc0e914b8e91 0x280fc1c00039c006 0x0280fc1c00039c00

def z572 : W := mkw 0xfefffdfff0d281a4 0x0fefffdfff0d281a 0x42fffffff1c0038f 0xe42fffffff1c0038

def z573 : W := mkw 0x4014a061b04a61b4 0x04014a061b04a61b 0x57302023f1c623f9 0x757302023f1c623f

def z574 : W := mkw 0x10b036164b461641 0x210b036164b46164 0xd3f03e1c0fc61c09 0x9d3f03e1c0fc61c0

def z575 : W := mkw 0x00000000004200a0 0x000000000004200a 0x5500000001c623f0 0x15500000001c623f

def z576 : W := mkw 0x00106000a0dae1b4 0x000106000a0dae1b 0x7f302023f1ffe3f9 0x77f302023f1ffe3f

def z577 : W := mkw 0x10b03012a94212a1 0x210b03012a94212a 0x57302023f1c623f9 0x757302023f1c623f

def z578 : W := mkw 0x40048061b00861b4 0x040048061b00861b 0x3f0c21e3f03fe3f5 0x73f0c21e3f03fe3f

def z579 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z580 : W := mkw 0x0100400004b82900 0x90100400004b8290 0x2000000000380000 0x0200000000038000

def z581 : W := mkw 0x16fb7b92aff792a1 0x716fb7b92aff792a 0xfbffffc38fffc38f 0x9fbffffc38fffc38

def z582 : W := mkw 0xdefbfb93aff78000 0x7defbfb93aff7800 0xfbffffc38fffc00f 0x9fbffffc38fffc00

def z583 : W := mkw 0xb800041e40000000 0x0b800041e4000000 0x0000001c00000000 0x00000001c0000000

def z584 : W := mkw 0x09eec03b04b82900 0x909eec03b04b8290 0x22ffc03f8038000e 0x422ffc03f8038000

def z585 : W := mkw 0xfffffffff6ffedf6 0x0fffffffff6ffedf 0xffffffffffffffff 0xffffffffffffffff

def z586 : W := mkw 0x4211e081a0dae1b4 0x04211e081a0dae1b 0x7d33c00381ffe3fa 0x17d33c00381ffe3f

def z587 : W := mkw 0xfeffbdfff00016e1 0x0feffbdfff00016e 0x06fffffff0003fff 0xe06fffffff0003ff

def z588 : W := mkw 0x00a002120b4616e1 0x200a002120b4616e 0xd7f0003f8fc63ff8 0x5d7f0003f8fc63ff

def z589 : W := mkw 0x16b37696ebd696e1 0x716b37696ebd696e 0xd7f3fe3fffc63ffb 0xfd7f3fe3fffc63ff

def z590 : W := mkw 0x52b5b6f7fb4616e1 0x252b5b6f7fb4616e 0xd7ffffffffc63fff 0xfd7ffffffffc63ff

def z591 : W := mkw 0x235d6fec56ffec52 0x0235d6fec56ffec5 0xfffffffc7ffffc7f 0xffffffffc7ffffc7

def z592 : W := mkw 0x10103404e0000000 0x010103404e000000 0x00003e0070000001 0xa00003e007000000

def z593 : W := mkw 0x26ff7fec5ff78000 0x726ff7fec5ff7800 0xfbfffffc7fffc00f 0xffbfffffc7fffc00

def z594 : W := mkw 0x40008001a00001a4 0x040008001a00001a 0x0000000380000380 0x0000000038000038

def z595 : W := mkw 0x0904c03b00983b00 0x80904c03b00983b0 0x673fc03f81f83f8e 0x5673fc03f81f83f8

def z596 : W := mkw 0x73fdfffffffffff7 0x273fdfffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z597 : W := mkw 0x420580e110000000 0x0420580e11000000 0x000fc1c000000006 0x0000fc1c00000000

def z598 : W := mkw 0x0000020002478000 0x6000002000247800 0x180000000007c000 0x0180000000007c00

def z599 : W := mkw 0x11fc363eef6e3ee1 0x211fc363eef6e3ee 0xf7fc3e3ffffe3ffd 0xff7fc3e3ffffe3ff

def z600 : W := mkw 0x27fb7f8c4ff78c42 0x727fb7f8c4ff78c4 0xfbffffdc0fffdc0f 0x9fbffffdc0fffdc0

def z601 : W := mkw 0x08eec03b00982100 0x008eec03b0098210 0x67ffc03f81f8238e 0x567ffc03f81f8238

def z602 : W := mkw 0x4ffffbfbbffffbb4 0xf4ffffbfbbffffbb 0xffffffffffffffff 0xffffffffffffffff

def z603 : W := mkw 0x0ffff9bb0db83b00 0x90ffff9bb0db83b0 0xe7ffffff8ff83f8f 0xde7ffffff8ff83f8

def z604 : W := mkw 0x094a000804200800 0x9094a00080420080 0x0000000000000000 0x0000000000000000

def z605 : W := mkw 0x421120c0b0000000 0x0421120c0b000000 0x000021c070000001 0x2000021c07000000

def z606 : W := mkw 0x0000000000000000 0x0000000000000000 0x3b0c21c0003fc005 0x13b0c21c0003fc00

def z607 : W := mkw 0x021560e010dae010 0x0021560e010dae01 0x7f3fe1e071ffe07f 0x77f3fe1e071ffe07

def z608 : W := mkw 0x0000020002054452 0x0000002000205445 0x180000000007c070 0x0180000000007c07

def z609 : W := mkw 0xfeffbffff2478000 0x6feffbffff247800 0x1afffffff007c00f 0xe1afffffff007c00

def z610 : W := mkw 0x20000d4450000000 0x020000d445000000 0x00003fc070000001 0xa00003fc07000000

def z611 : W := mkw 0x20040f64520d6452 0x020040f64520d645 0x3f0c3fe0703fe075 0xf3f0c3fe0703fe07

def z612 : W := mkw 0x30103f44f24744f3 0x230103f44f24744f 0x18003fc07007c071 0xa18003fc07007c07

def z613 : W := mkw 0x01000604462d6c52 0x001000604462d6c5 0xbfc03e3c7e3ffc71 0xfbfc03e3c7e3ffc7

def z614 : W := mkw 0x021162800ff78000 0x7021162800ff7800 0xfb3fe1c00fffc00f 0x1fb3fe1c00fffc00

def z615 : W := mkw 0x40000040b00040b4 0x040000040b00040b 0x0000000070000070 0x2000000007000007

def z616 : W := mkw 0x625dededf0dae1b4 0x0625dededf0dae1b 0x7ffffffff1ffe3ff 0xf7ffffffff1ffe3f

def z617 : W := mkw 0x10f83f16ef6716e1 0x210f83f16ef6716e 0xfffc3ffffffffffd 0xffffc3ffffffffff

def z618 : W := mkw 0x06fb3b8002478000 0x606fb3b800247800 0x1affffc00007c00f 0x81affffc00007c00

def z619 : W := mkw 0x30fc3d7ef0000000 0x030fc3d7ef000000 0x02fc3ffff000000d 0xe02fc3ffff000000

def z620 : W := mkw 0x09eec23b0fffbb00 0xf09eec23b0fffbb0 0xffffc03f8fffff8e 0x5ffffc03f8fffff8

def z621 : W := mkw 0x010042000ffe3fe1 0xb010042000ffe3fe 0xf50000000ffe3ff0 0x1f50000000ffe3ff

def z622 : W := mkw 0x0ffffba90fffa900 0xf0ffffba90fffa90 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z623 : W := mkw 0x0efbfb930ff79300 0xf0efbfb930ff7930 0xfbffffc38fffc38f 0x9fbffffc38fffc38

def z624 : W := mkw 0x46fb7bc0bff7c0b4 0x746fb7bc0bff7c0b 0xfbffffc07fffc07f 0xbfbffffc07fffc07

def z625 : W := mkw 0x09ee003a0d283a00 0x909ee003a0d283a0 0xa7cc003c0e383c04 0x5a7cc003c0e383c0

def z626 : W := mkw 0x40048061b0000000 0x040048061b000000 0x00000023f0000000 0x600000023f000000

def z627 : W := mkw 0x014c002804282800 0x0014c00280428280 0x200c000000380004 0x0200c00000038000

def z628 : W := mkw 0x09eec23b0fbd7f52 0x909eec23b0fbd7f5 0xffffc03f8ffffffe 0x5ffffc03f8ffffff

def z629 : W := mkw 0x014c40280db83b00 0x9014c40280db83b0 0xe7cc003c0ff83f84 0x5e7cc003c0ff83f8

def z630 : W := mkw 0x10b07616ebdef7f5 0x210b07616ebdef7f 0xfff03e3ffffffff9 0xffff03e3ffffffff

def z631 : W := mkw 0x10b03604eb4604e1 0x210b03604eb4604e 0xd3f03e007fc60079 0xbd3f03e007fc6007

def z632 : W := mkw 0x01ea40000db83b00 0x901ea40000db83b0 0xe7ffc0000ff83f8e 0x1e7ffc0000ff83f8

def z633 : W := mkw 0x0000000009001200 0x0000000000900120 0xc50000000fc03f80 0x1c50000000fc03f8

def z634 : W := mkw 0x214ccf6d56bd6d52 0x0214ccf6d56bd6d5 0xffffffffffffffff 0xffffffffffffffff

def z635 : W := mkw 0xffffffffffbd7f52 0x9ffffffffffbd7f5 0xffffffffffffffff 0xffffffffffffffff

def z636 : W := mkw 0xfefb3ddef0000000 0x0fefb3ddef000000 0x00c03fdc70000001 0xa00c03fdc7000000

def z637 : W := mkw 0x09ea001a0d201a00 0x909ea001a0d201a0 0xc7f0003f8fc03f88 0x5c7f0003f8fc03f8

def z638 : W := mkw 0x4904807bb0087bb4 0x84904807bb0087bb 0x0400003ff0003ff0 0x60400003ff0003ff

def z639 : W := mkw 0x010000000d201a00 0x9010000000d201a0 0x800000000e001c00 0x0800000000e001c0

def z640 : W := mkw 0x0100000004282800 0x0010000000428280 0xa50000000e383c00 0x1a50000000e383c0

def z641 : W := mkw 0x204c0d6c50086010 0x0204c0d6c5008601 0x3fcc3ffc703fe075 0xf3fcc3ffc703fe07

def z642 : W := mkw 0x42b5e0f3b9daf3b4 0x042b5e0f3b9daf3b 0xffffe1ffffffffff 0x7ffffe1fffffffff

def z643 : W := mkw 0x52b136d6fb46d6f5 0x252b136d6fb46d6f 0xdff03fffffc7fff9 0xfdff03fffffc7fff

def z644 : W := mkw 0x1000041640001641 0x0100004164000164 0x0000001c00001c00 0x00000001c00001c0

def z645 : W := mkw 0x21480f4c56254c52 0x021480f4c56254c5 0x98c03fdc7e07dc71 0xa98c03fdc7e07dc7

def z646 : W := mkw 0x004c0b60162d6010 0x0004c0b60162d601 0xbfcc3fe07e3fe075 0xfbfcc3fe07e3fe07

def z647 : W := mkw 0x06593b8006678000 0x606593b800667800 0xbbcc3fc00e3fc005 0x9bbcc3fc00e3fc00

def z648 : W := mkw 0x000006044b4616e1 0x2000006044b4616e 0xd7c03e3c7fc63ff1 0xfd7c03e3c7fc63ff

def z649 : W := mkw 0xf904847ff0083b00 0x8f904847ff0083b0 0x0400003ff0003f80 0x60400003ff0003f8

def z650 : W := mkw 0x07fb7b800fffec52 0x707fb7b800fffec5 0xffffffc00ffffc7f 0x9ffffffc00ffffc7

def z651 : W := mkw 0x0ffff0bb0dfabb00 0xf0ffff0bb0dfabb0 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z652 : W := mkw 0x315c3f6cf66f6cf3 0x2315c3f6cf66f6cf 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z653 : W := mkw 0x06fb79800df38000 0x706fb79800df3800 0x683fc1c001f9c00e 0x0683fc1c001f9c00

def z654 : W := mkw 0x00a2400009900000 0x100a240000990000 0x4033c00001c0000a 0x04033c00001c0000

def z655 : W := mkw 0xfefffdfffdb00000 0x1fefffdfffdb0000 0xe3fffffffff8000f 0xfe3fffffffff8000

def z656 : W := mkw 0x21480f0c46250c42 0x021480f0c46250c4 0xbbcc3fdc0e3fdc05 0x9bbcc3fdc0e3fdc0

def z657 : W := mkw 0x000040000098e114 0x0000040000098e11 0x280000000039c000 0x0280000000039c00

def z658 : W := mkw 0x10b03212ab4612a1 0x210b03212ab4612a 0xd3f03e038fc60389 0x9d3f03e038fc6038

def z659 : W := mkw 0x000000000042c0b4 0x0000000000042c0b 0x180000000007c070 0x0180000000007c07

def z660 : W := mkw 0x9ca2101200000000 0x09ca210120000000 0x0000000000000000 0x0000000000000000

def z661 : W := mkw 0x21040f6c520d6c52 0x021040f6c520d6c5 0x1c003ffc7007fc71 0xe1c003ffc7007fc7

def z662 : W := mkw 0x06fb79800db00000 0x106fb79800db0000 0xe3ffffc00ff8000f 0x9e3ffffc00ff8000

def z663 : W := mkw 0x215c2f6cf66f6cf2 0x0215c2f6cf66f6cf 0xfffc3ffffffffffd 0xffffc3ffffffffff

def z664 : W := mkw 0x0004406010dae1b4 0x00004406010dae1b 0x7f0c21e071ffe3f5 0x77f0c21e071ffe3f

def z665 : W := mkw 0xf0000444f0000000 0x0f0000444f000000 0x0000000070000000 0x2000000007000000

def z666 : W := mkw 0x4615fbe1b2dfe1b4 0x64615fbe1b2dfe1b 0x7f3fffe3f1ffe3ff 0xf7f3fffe3f1ffe3f

def z667 : W := mkw 0xfffffdfffdfafbb4 0x9fffffdfffdfafbb 0xffffffffffffffff 0xffffffffffffffff

def z668 : W := mkw 0x0211608000dae1b4 0x00211608000dae1b 0x7f3fe1c001ffe3ff 0x17f3fe1c001ffe3f

def z669 : W := mkw 0x16b13f96eb4796e1 0x616b13f96eb4796e 0xdff03fffffc7fff9 0xfdff03fffffc7fff

def z670 : W := mkw 0x4215e2e1bbdef7f5 0x24215e2e1bbdef7f 0xff3fe1e3ffffffff 0x7ff3fe1e3fffffff

def z671 : W := mkw 0x01040260162d6c52 0x001040260162d6c5 0xbf0c21e07e3ffc75 0x7bf0c21e07e3ffc7

def z672 : W := mkw 0x0100000000083b00 0x80100000000083b0 0x0400000000003f80 0x00400000000003f8

def z673 : W := mkw 0x0efffbbb0ff78000 0x70efffbbb0ff7800 0xfbffffff8fffc00f 0xdfbffffff8fffc00

def z674 : W := mkw 0x4befc0fb1db8fb14 0x94befc0fb1db8fb1 0xefffc1ff8ff9ff8e 0x5efffc1ff8ff9ff8

def z675 : W := mkw 0xbdeedd3f4db83b00 0x9bdeedd3f4db83b0 0xe7ffde3f8ff83f8e 0xde7ffde3f8ff83f8

def z676 : W := mkw 0x0211208000000000 0x0021120800000000 0x023fe1c00000000f 0x0023fe1c00000000

def z677 : W := mkw 0x10103604e24604e1 0x210103604e24604e 0x97c03e3c7e063c71 0xf97c03e3c7e063c7

def z678 : W := mkw 0x06b372800ff78000 0x706b372800ff7800 0xf933c0000fffc00a 0x1f933c0000fffc00

def z679 : W := mkw 0x0f4fc9a904b9a900 0xd0f4fc9a904b9a90 0x280fc1c00039c006 0x0280fc1c00039c00

def z680 : W := mkw 0x21ec0f7e5f2d7e52 0x021ec0f7e5f2d7e5 0xfffc3ffffffffffd 0xffffc3ffffffffff

def z681 : W := mkw 0x204c096810000000 0x0204c09681000000 0x000c01c000000004 0x0000c01c00000000

def z682 : W := mkw 0xfeb7b4fff0000000 0x0feb7b4fff000000 0x0033c03ff000000a 0x60033c03ff000000

def z683 : W := mkw 0x274f49e814b9e812 0x5274f49e814b9e81 0x280fc1c00039c006 0x0280fc1c00039c00

def z684 : W := mkw 0x0804803b00000000 0x00804803b0000000 0x0000003f80000000 0x40000003f8000000

def z685 : W := mkw 0x0048000004200000 0x0004800000420000 0xa3cc00000e380004 0x1a3cc00000e38000

def z686 : W := mkw 0xfefffffffbdef7f5 0x2fefffffffbdef7f 0xffffffffffffffff 0xffffffffffffffff

def z687 : W := mkw 0x0bffe0bb0dfabb00 0x90bffe0bb0dfabb0 0xffffe1ff8fffff8f 0x5ffffe1ff8fffff8

def z688 : W := mkw 0x084e802900000000 0x0084e80290000000 0x000fc00000000006 0x0000fc0000000000

def z689 : W := mkw 0x10103000a04200a1 0x210103000a04200a 0x0000000000000000 0x0000000000000000

def z690 : W := mkw 0x21fc3f6c5f6f6c52 0x221fc3f6c5f6f6c5 0xfffc3ffc7ffffc7d 0xffffc3ffc7ffffc7

def z691 : W := mkw 0x214c4f6c5fbd7f52 0x9214c4f6c5fbd7f5 0xffcc3ffc7ffffff5 0xfffcc3ffc7ffffff

def z692 : W := mkw 0x10000616e20416e1 0x010000616e20416e 0x97c03e3ffe063ff1 0xf97c03e3ffe063ff

def z693 : W := mkw 0x000002000b041641 0x2000002000b04164 0x800000000e001c00 0x0800000000e001c0

def z694 : W := mkw 0x01ee40280db82800 0x101ee40280db8280 0xe7ffc03c0ff83c0e 0x5e7ffc03c0ff83c0

def z695 : W := mkw 0x421160c0b0d2c0b4 0x0421160c0b0d2c0b 0x7b3fe1c071ffc07f 0x37b3fe1c071ffc07

def z696 : W := mkw 0x10b03416e04200a0 0x010b03416e04200a 0x57f03e3ff1c623f9 0xf57f03e3ff1c623f

def z697 : W := mkw 0xf8b4b47ff0000000 0x0f8b4b47ff000000 0x02f03e3ff0000009 0xe02f03e3ff000000

def z698 : W := mkw 0x4b15e0fbb0dafbb4 0x84b15e0fbb0dafbb 0x7f3fe1fff1ffffff 0x77f3fe1fff1fffff

def z699 : W := mkw 0x06fffba10fffa100 0x706fffba10fffa10 0xffffffe38fffe38f 0xdffffffe38fffe38

def z700 : W := mkw 0x4ab3e093a9d293a4 0x94ab3e093a9d293a 0x4033c00381c0038a 0x04033c00381c0038

def z701 : W := mkw 0x10103604eb4616e1 0x210103604eb4616e 0xd5003e007fc63ff1 0xbd5003e007fc63ff

def z702 : W := mkw 0x10000012a00012a1 0x010000012a00012a 0x0000000380000380 0x0000000038000038

def z703 : W := mkw 0xfa15a4fff0000000 0x0fa15a4fff000000 0x023fe1fff000000f 0x6023fe1fff000000

def z704 : W := mkw 0x3104047ef0087ef3 0x03104047ef0087ef 0x0400003ff0003ff0 0x60400003ff0003ff

def z705 : W := mkw 0x4211a081a0000000 0x04211a081a000000 0x0033c0038000000a 0x00033c0038000000

def z706 : W := mkw 0x29eecd7f5db83b00 0x929eecd7f5db83b0 0xe7fffffffff83f8f 0xfe7fffffffff83f8

def z707 : W := mkw 0x2dea1f1e4f251e42 0xf2dea1f1e4f251e4 0x80c01e1c0e001c00 0x880c01e1c0e001c0

def z708 : W := mkw 0x4004c061b09861b4 0x04004c061b09861b 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z709 : W := mkw 0x60048465f00865f6 0x060048465f00865f 0x04000023f00023f0 0x604000023f00023f

def z710 : W := mkw 0x06fb7b8006f78000 0x706fb7b8006f7800 0x3affffc0003fc00f 0x83affffc0003fc00

def z711 : W := mkw 0xee4f89e910000000 0x0ee4f89e91000000 0x02cfffc000000007 0x802cfffc00000000

def z712 : W := mkw 0x0f15bbbb024fbb00 0xe0f15bbbb024fbb0 0x1c003fff8007ff81 0xc1c003fff8007ff8

def z713 : W := mkw 0x09ee803b0d283a00 0x009ee803b0d283a0 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z714 : W := mkw 0x000042000ff79641 0x7000042000ff7964 0xf90000000fffdc00 0x1f90000000fffdc0

def z715 : W := mkw 0x0000060442040440 0x0000006044204044 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z716 : W := mkw 0x0ffb399a0d201a00 0x90ffb399a0d201a0 0x82ffffdc0e001c0f 0x882ffffdc0e001c0

def z717 : W := mkw 0x2104846d50086d52 0x02104846d50086d5 0x0400003ff0003ff0 0x60400003ff0003ff

def z718 : W := mkw 0xfeffbdfff00877f5 0x0feffbdfff00877f 0x06fffffff0003fff 0xe06fffffff0003ff

def z719 : W := mkw 0xffffbdfff0086df6 0x0ffffbdfff0086df 0x06fffffff0003fff 0xe06fffffff0003ff

def z720 : W := mkw 0x00484b000ff78000 0x700484b000ff7800 0xf90c01c00fffc004 0x1f90c01c00fffc00

def z721 : W := mkw 0xf804847ff0086010 0x0f804847ff008601 0x0400003ff0002070 0x60400003ff000207

def z722 : W := mkw 0x27ff3dec50086c52 0x027ff3dec50086c5 0x06fffffc70003c7f 0xe06fffffc70003c7

def z723 : W := mkw 0x195ef62de6fe2de1 0xb195ef62de6fe2de 0x300ffe00703e0077 0xa300ffe00703e007

def z724 : W := mkw 0x02116080a0dae1b4 0x002116080a0dae1b 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z725 : W := mkw 0x0004c06110dae1b4 0x00004c06110dae1b 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z726 : W := mkw 0x52a5d6f75b9cf755 0x252a5d6f75b9cf75 0xa8cfdfdc0e39dc06 0x8a8cfdfdc0e39dc0

def z727 : W := mkw 0x06fb398009000000 0x706fb39800900000 0x02ffffc00000000f 0x802ffffc00000000

def z728 : W := mkw 0x9cb23616eb4616e1 0x29cb23616eb4616e 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z729 : W := mkw 0x214c0d6c54286810 0x0214c0d6c5428681 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z730 : W := mkw 0x10b4b437e0000000 0x010b4b437e000000 0x02fffe3ff000000f 0xe02fffe3ff000000

def z731 : W := mkw 0xbdea1f1e4f251e43 0x2bdea1f1e4f251e4 0x80c01e1c0e001c00 0x880c01e1c0e001c0

def z732 : W := mkw 0x06fb398004210000 0x006fb39800421000 0x2affffc00039c00f 0x82affffc00039c00

def z733 : W := mkw 0xf904847ff0086812 0x0f904847ff008681 0x0000003ff0000000 0x60000003ff000000

def z734 : W := mkw 0xfeffbdfff04200a1 0x2feffbdfff04200a 0x02fffffff000000f 0xe02fffffff000000

def z735 : W := mkw 0xf0048465f00861b4 0x0f0048465f00861b 0x04000023f00023f0 0x604000023f00023f

def z736 : W := mkw 0x19eed03b0db83b01 0xb19eed03b0db83b0 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z737 : W := mkw 0x064b4b8006b58000 0x5064b4b8006b5800 0xa8cfdfc00e39c006 0x8a8cfdfc00e39c00

def z738 : W := mkw 0x421126c4f246c4f4 0x0421126c4f246c4f 0x18003fc07007c071 0xa18003fc07007c07

def z739 : W := mkw 0x09a6c03b0db83b00 0x909a6c03b0db83b0 0xe533c03f8ff83f8a 0x5e533c03f8ff83f8

def z740 : W := mkw 0x14b23616eb4616e1 0x714b23616eb4616e 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z741 : W := mkw 0x09eec93b0db83b00 0x909eec93b0db83b0 0xe7ffffff8ff83f8f 0xde7ffffff8ff83f8

def z742 : W := mkw 0x06fb7b800ff79641 0x706fb7b800ff7964 0xfbffffc00fffdc0f 0x9fbffffc00fffdc0

def z743 : W := mkw 0xeeffb9e9b0000000 0x0eeffb9e9b000000 0x02ffffe3f000000f 0xe02ffffe3f000000

def z744 : W := mkw 0xfefbbd9fe0000000 0x0fefbbd9fe000000 0x02ffffdf8000000f 0x802ffffdf8000000

def z745 : W := mkw 0xf904847ff0087f52 0x8f904847ff0087f5 0x0400003ff0003ff0 0x60400003ff0003ff

def z746 : W := mkw 0x06fb3b800f250000 0x706fb3b800f25000 0xbbffffc00e3fc00f 0x9bbffffc00e3fc00

def z747 : W := mkw 0x9efb399200000000 0x09efb39920000000 0x02ffffc00000000f 0x802ffffc00000000

def z748 : W := mkw 0xf6113fc4f24784e1 0x6f6113fc4f24784e 0x18003fc07007c071 0xa18003fc07007c07

def z749 : W := mkw 0xbcea5d1e40dae1b4 0x0bcea5d1e40dae1b 0x7dc01e1c01ffe3f0 0x97dc01e1c01ffe3f

def z750 : W := mkw 0x9deed03b0db83b00 0x99deed03b0db83b0 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z751 : W := mkw 0x4615f0e1b0dae1b4 0x64615f0e1b0dae1b 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z752 : W := mkw 0xfeffbdfff9001200 0x0feffbdfff900120 0x82fffffffe001c0f 0xe82fffffffe001c0

def z753 : W := mkw 0x000042000fb58000 0x7000042000fb5800 0xa80000000e39c000 0x0a80000000e39c00

def z754 : W := mkw 0xfeffb9fbb0000000 0x0feffb9fbb000000 0x02ffffc38000000f 0x802ffffc38000000

def z755 : W := mkw 0x094cc03b04b83b00 0x8094cc03b04b83b0 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z756 : W := mkw 0x10000616eb4616e1 0x210000616eb4616e 0xd7c03e3fffc63ff1 0xfd7c03e3fffc63ff

def z757 : W := mkw 0x39ea1f1e4f251e43 0xb39ea1f1e4f251e4 0x80c01e1c0e001c00 0x880c01e1c0e001c0

def z758 : W := mkw 0x00484b0006b50000 0x000484b0006b5000 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z759 : W := mkw 0x12b13696eb4616e1 0x212b13696eb4616e 0xd7ffffffffc63fff 0xfd7ffffffffc63ff

def z760 : W := mkw 0xbeff3dfe50000000 0x0beff3dfe5000000 0x02fffffc7000000f 0xe02fffffc7000000

def z761 : W := mkw 0x28a2cf575b955752 0x928a2cf575b95575 0x5833ffc3f1c7c3fb 0xa5833ffc3f1c7c3f

def z762 : W := mkw 0x21480f4c562d6c52 0x021480f4c562d6c5 0xbdc03fdc7e3ffc71 0xbbdc03fdc7e3ffc7

def z763 : W := mkw 0x16fb3992a0000000 0x016fb3992a000000 0x02ffffc38000000f 0x802ffffc38000000

def z764 : W := mkw 0xfeffbdfff00040b4 0x0feffbdfff00040b 0x02fffffff000007f 0xe02fffffff000007

def z765 : W := mkw 0x31fc397abd6b7ab3 0x231fc397abd6b7ab 0x683c01c381f9c38c 0x0683c01c381f9c38

def z766 : W := mkw 0x16b13696eb4696e1 0x616b13696eb4696e 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z767 : W := mkw 0x000042000ff60000 0x3000042000ff6000 0xf10000000ffe0000 0x1f10000000ffe000

def z768 : W := mkw 0x06597b8006f78000 0x606597b8006f7800 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z769 : W := mkw 0xadeec93b0db83b00 0x9adeec93b0db83b0 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z770 : W := mkw 0x06fb7b800ff78000 0x706fb7b800ff7800 0xe8ffdfc00ff9c00e 0x8e8ffdfc00ff9c00

def z771 : W := mkw 0x0000420002dee5f4 0x00000420002dee5f 0xfd0000000ffffff0 0x1fd0000000ffffff

def z772 : W := mkw 0xbeffbdbf40000000 0x0beffbdbf4000000 0x02ffffff8000000f 0xc02ffffff8000000

def z773 : W := mkw 0x2104466c5fffec52 0x72104466c5fffec5 0xfd00003c7ffffc70 0x7fd00003c7ffffc7

def z774 : W := mkw 0xffffbdfff4296812 0x0ffffbdfff429681 0x3ffffffff03fe07f 0xf3ffffffff03fe07

def z775 : W := mkw 0x29eec07b1db87b12 0x929eec07b1db87b1 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z776 : W := mkw 0xf65dbdedf0000000 0x0f65dbdedf000000 0x02fffffff000000f 0xe02fffffff000000

def z777 : W := mkw 0x09eec03b0db83b00 0x909eec03b0db83b0 0xe0ffc01f8ff81f8e 0x0e0ffc01f8ff81f8

def z778 : W := mkw 0xfeffbdfff0004010 0x0feffbdfff000401 0x1afffffff007c07f 0xe1afffffff007c07

def z779 : W := mkw 0x00b03212ab4612a0 0x200b03212ab4612a 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z780 : W := mkw 0x6104c66df6ffedf6 0x06104c66df6ffedf 0xfd00003ffffffff0 0x7fd00003ffffffff

def z781 : W := mkw 0x19feb43fe0083fe1 0x819feb43fe0083fe 0x06fffe3ff0003fff 0xe06fffe3ff0003ff

def z782 : W := mkw 0x06fb398000000000 0x006fb39800000000 0x3bffffc0003fc00f 0x93bffffc0003fc00

def z783 : W := mkw 0x06fb7b80aff796e1 0x706fb7b80aff796e 0xffffffe3ffffffff 0xfffffffe3fffffff

def z784 : W := mkw 0x204c8d6d50000000 0x0204c8d6d5000000 0x02fffffff000000f 0xe02fffffff000000

def z785 : W := mkw 0x12116496e0d296e1 0x012116496e0d296e 0x7f3fe1fff1ffffff 0x77f3fe1fff1fffff

def z786 : W := mkw 0x07ff39a804282800 0x007ff39a80428280 0xa7fffffc0e383c0f 0xda7fffffc0e383c0

def z787 : W := mkw 0x06fb79800db18000 0x506fb79800db1800 0xebffffc00ff9c00f 0x9ebffffc00ff9c00

def z788 : W := mkw 0x010042000fffe812 0x7010042000fffe81 0xf90000000fffc000 0x1f90000000fffc00

def z789 : W := mkw 0x44ee9b61bf2d61b4 0x744ee9b61bf2d61b 0x84c01e23fe0023f0 0xe84c01e23fe0023f

def z790 : W := mkw 0x16fb7b92aff78000 0x716fb7b92aff7800 0xfbffffc38fffc00f 0x9fbffffc38fffc00

def z791 : W := mkw 0x27b774ec59daec52 0x727b774ec59daec5 0x4433c03c71c03c7a 0x64433c03c71c03c7

def z792 : W := mkw 0x5215f0e1b0dae1b5 0x25215f0e1b0dae1b 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z793 : W := mkw 0x07fb7b800ff79a00 0xf07fb7b800ff79a0 0xfbffffc00fffdc0f 0x9fbffffc00fffdc0

def z794 : W := mkw 0x001062000ff78000 0x7001062000ff7800 0xfb3020000fffc009 0x1fb3020000fffc00

def z795 : W := mkw 0x09eec03b0db8fb14 0x909eec03b0db8fb1 0xefffc03f8ff9ff8e 0x5efffc03f8ff9ff8

def z796 : W := mkw 0x08eac0130db01300 0x908eac0130db0130 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z797 : W := mkw 0xdefbbd97e0000000 0x0defbbd97e000000 0x02fffffff000000f 0xe02fffffff000000

def z798 : W := mkw 0x06fb7b920ff796e1 0x706fb7b920ff796e 0xffffffff8fffffff 0xdffffffff8ffffff

def z799 : W := mkw 0xfeffbdfff04a61b4 0x0feffbdfff04a61b 0x57fffffff1c623ff 0xf57fffffff1c623f

def z800 : W := mkw 0x6affadfff0000000 0x06affadfff000000 0x02fffffff000000f 0xe02fffffff000000

def z801 : W := mkw 0x000042000ff792a1 0x7000042000ff792a 0xf90000000fffc380 0x1f90000000fffc38

def z802 : W := mkw 0xfeffbdfff0000000 0x0feffbdfff000000 0x3bfffffff03fc00f 0xf3bfffffff03fc00

def z803 : W := mkw 0xdeffb9f3b0000000 0x0deffb9f3b000000 0x02ffffe3f000000f 0xe02ffffe3f000000

def z804 : W := mkw 0x08eec03b0db01200 0x108eec03b0db0120 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z805 : W := mkw 0x0fffb9bb00083b00 0x80fffb9bb00083b0 0x06ffffff80003f8f 0xc06ffffff80003f8

def z806 : W := mkw 0xfe4f9ded50000000 0x0fe4f9ded5000000 0x000fdfc000000006 0x8000fdfc00000000

def z807 : W := mkw 0xfeffbdfff0000000 0x0feffbdfff000000 0x17fffffff006207f 0xf17fffffff006207

def z808 : W := mkw 0x164b4d96e4b196e1 0x5164b4d96e4b196e 0x2c0fc1fff039fff6 0x62c0fc1fff039fff

def z809 : W := mkw 0x10a00616eb0416e1 0x010a00616eb0416e 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z810 : W := mkw 0x2104066c520c6c52 0x02104066c520c6c5 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z811 : W := mkw 0x065b398000000000 0x0065b39800000000 0x000fffc000000007 0x8000fffc00000000

def z812 : W := mkw 0xfeffbdfff0000000 0x0feffbdfff000000 0x00cfffdc70000007 0xa00cfffdc7000000

def z813 : W := mkw 0x06eb5b800fb58000 0x706eb5b800fb5800 0xbbcfffc00e3fc007 0x9bbcfffc00e3fc00

def z814 : W := mkw 0xdfb3b293a62d6c52 0x0dfb3b293a62d6c5 0xbd33c0038e3ffc7a 0x1bd33c0038e3ffc7

def z815 : W := mkw 0x225d2dec50000000 0x0225d2dec5000000 0x02fffffc7000000f 0xe02fffffc7000000

def z816 : W := mkw 0x0000420006b58000 0x50000420006b5800 0xb90000000e3fc000 0x1b90000000e3fc00

def z817 : W := mkw 0xfeffbdfff0000000 0x0feffbdfff000000 0x47fffffff1c0238f 0xf47fffffff1c0238

def z818 : W := mkw 0x06fb398000428000 0x006fb39800042800 0x1affffc00007c00f 0x81affffc00007c00

def z819 : W := mkw 0xee4f8be91b4616e1 0x2ee4f8be91b4616e 0xd50fc1c00fc63ff6 0x1d50fc1c00fc63ff

def z820 : W := mkw 0xbefb3d9ee0000000 0x0befb3d9ee000000 0x02fffffff000000f 0xe02fffffff000000

def z821 : W := mkw 0x2904847f50086c52 0x02904847f50086c5 0x0400003ff0003c70 0x60400003ff0003c7

def z822 : W := mkw 0xf7117dc4fdb83b00 0x9f7117dc4fdb83b0 0xe5003fc07ff83f81 0xbe5003fc07ff83f8

def z823 : W := mkw 0x000042000fffe010 0x7000042000fffe01 0xfd0000000fffe070 0x1fd0000000fffe07

def z824 : W := mkw 0xfeffbdfff0086010 0x0feffbdfff008601 0x2afffffff039c00f 0xe2afffffff039c00

def z825 : W := mkw 0x014c066c562c6c50 0x0014c066c562c6c5 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z826 : W := mkw 0xfeb3bd97e0000000 0x0feb3bd97e000000 0x0033de038000000a 0x80033de038000000

def z827 : W := mkw 0x014c42280fffa800 0x7014c42280fffa80 0xffcc003c0ffffc04 0x5ffcc003c0ffffc0

def z828 : W := mkw 0xf6113fc4f247c4f6 0x0f6113fc4f247c4f 0x18003fc07007c071 0xa18003fc07007c07

def z829 : W := mkw 0x0904c03b0db83b00 0x90904c03b0db83b0 0xe73fc03f8ff83f8e 0x5e73fc03f8ff83f8

def z830 : W := mkw 0x00106200aff780a0 0x700106200aff780a 0xff302023ffffe3f9 0x7ff302023ffffe3f

def z831 : W := mkw 0xcefbb98100000000 0x0cefbb9810000000 0x02ffffc00000000f 0x802ffffc00000000

def z832 : W := mkw 0xfeffbdfff9000000 0x7feffbdfff900000 0x02fffffff000000f 0xe02fffffff000000

def z833 : W := mkw 0x46fb7b80aff780a4 0x746fb7b80aff780a 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z834 : W := mkw 0x08ee823b0b4616e1 0x208ee823b0b4616e 0xd7ffc03f8fc63ffe 0x5d7ffc03f8fc63ff

def z835 : W := mkw 0x000042000ff780a0 0x7000042000ff780a 0xfd0000000fffe3f0 0x1fd0000000fffe3f

def z836 : W := mkw 0x06fb798009d28000 0x706fb798009d2800 0x7bffffc001ffc00f 0x97bffffc001ffc00

def z837 : W := mkw 0xdeffb4bfe0000000 0x0deffb4bfe000000 0x02fffe3ff000000f 0xe02fffe3ff000000

def z838 : W := mkw 0x064b098000000000 0x0064b09800000000 0x02cfffc000000007 0x802cfffc00000000

def z839 : W := mkw 0x6359ef8de6f78de6 0x06359ef8de6f78de 0xc0f3de1f8fc01f8a 0x8c0f3de1f8fc01f8

def z840 : W := mkw 0x010042000ffe3b00 0xb010042000ffe3b0 0xf50000000ffe3f80 0x1f50000000ffe3f8

def z841 : W := mkw 0x254e0f6c562d6c52 0x5254e0f6c562d6c5 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z842 : W := mkw 0xfeffbdfff04a60b0 0x0feffbdfff04a60b 0x7ffffffff1ffe3ff 0xf7ffffffff1ffe3f

def z843 : W := mkw 0x06fb7b8006b58000 0x506fb7b8006b5800 0xbbffffc00e3fc00f 0x9bbffffc00e3fc00

def z844 : W := mkw 0x000042000bdee1b4 0x2000042000bdee1b 0xfd0000000fffe3f0 0x1fd0000000fffe3f

def z845 : W := mkw 0x00b072000ff78000 0x700b072000ff7800 0xf93000000fffc008 0x1f93000000fffc00

def z846 : W := mkw 0xf804c67ffff78000 0x7f804c67ffff7800 0xf900003fffffc000 0x7f900003fffffc00

def z847 : W := mkw 0x4bfb20dabd62dab4 0x94bfb20dabd62dab 0x98c021dc7e07dc71 0x298c021dc7e07dc7

def z848 : W := mkw 0x421160c0b0d2c0b4 0x0421160c0b0d2c0b 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z849 : W := mkw 0x10b03616eb041640 0x010b03616eb04164 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z850 : W := mkw 0xdeb3b293ab4616e1 0x2deb3b293ab4616e 0xd533c0038fc63ffa 0x1d533c0038fc63ff

def z851 : W := mkw 0x4eb3f093a9d293a4 0xf4eb3f093a9d293a 0x4033c00381c0038a 0x04033c00381c0038

def z852 : W := mkw 0x0efb399a00000000 0x00efb399a0000000 0x02ffffdc0000000f 0x802ffffdc0000000

def z853 : W := mkw 0x06117b800ff78000 0x706117b800ff7800 0xfb3fffc00fffc00f 0x9fb3fffc00fffc00

def z854 : W := mkw 0x06fb7b920ff79200 0x706fb7b920ff7920 0xfbffffdc0fffdc0f 0x9fbffffdc0fffdc0

def z855 : W := mkw 0x0000420002d78000 0x60000420002d7800 0x7900000001ffc000 0x17900000001ffc00

def z856 : W := mkw 0xaefb398800000000 0x0aefb39880000000 0x02ffffc00000000f 0x802ffffc00000000

def z857 : W := mkw 0xfeffbdfff000c014 0x0feffbdfff000c01 0x0afffffff001c00f 0xe0afffffff001c00

def z858 : W := mkw 0xfeffbdfff0082000 0x0feffbdfff008200 0x27fffffff038200f 0xf27fffffff038200

def z859 : W := mkw 0xfeffbdfff94212a0 0x0feffbdfff94212a 0xd7ffffffffc63fff 0xfd7ffffffffc63ff

def z860 : W := mkw 0x12b13496e0000000 0x012b13496e000000 0x02fffffff000000f 0xe02fffffff000000

def z861 : W := mkw 0xef4fc9e914b8e914 0x9ef4fc9e914b8e91 0x280fc1c00039c006 0x0280fc1c00039c00

def z862 : W := mkw 0x06fb7b800ff780a0 0x706fb7b800ff780a 0xffffffc00fffe3ff 0x9ffffffc00fffe3f

def z863 : W := mkw 0x000042000bd68000 0x2000042000bd6800 0xf90000000fffc000 0x1f90000000fffc00

def z864 : W := mkw 0x044a4b000ff78000 0x7044a4b000ff7800 0xf90000000fffc000 0x1f90000000fffc00

def z865 : W := mkw 0x000042000bd696e1 0x7000042000bd696e 0xd50000000fc63ff0 0x1d50000000fc63ff

def z866 : W := mkw 0x4215e0e1b0dae1b4 0x04215e0e1b0dae1b 0xffffe1ffffffffff 0x7ffffe1fffffffff

def z867 : W := mkw 0xfe13bdc5f0000000 0x0fe13bdc5f000000 0x0003ffc070000003 0xa0003ffc07000000

def z868 : W := mkw 0x50048477f00861b4 0x050048477f00861b 0x0400003ff00023f0 0x60400003ff00023f

def z869 : W := mkw 0x06fb399209001200 0x006fb39920900120 0xc7ffffff8fc03f8f 0xdc7ffffff8fc03f8

def z870 : W := mkw 0xd6113684e24604e1 0x2d6113684e24604e 0x10003e0070060071 0xa10003e007006007

def z871 : W := mkw 0x421162c0bff7c0b4 0x7421162c0bff7c0b 0xf90021c07fffc071 0x3f90021c07fffc07

def z872 : W := mkw 0x04a252000ff78000 0x704a252000ff7800 0xf90000000fffc000 0x1f90000000fffc00

def z873 : W := mkw 0x0611398000000000 0x0061139800000000 0x023fffc00000000f 0x8023fffc00000000

def z874 : W := mkw 0x294c8f6d562d6d52 0x8294c8f6d562d6d5 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z875 : W := mkw 0x08ee893b00000000 0x008ee893b0000000 0x02ffffff8000000f 0xc02ffffff8000000

def z876 : W := mkw 0xee5fadedf0000000 0x0ee5fadedf000000 0x02fffffff000000f 0xe02fffffff000000

def z877 : W := mkw 0x0004c02100982100 0x00004c0210098210 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z878 : W := mkw 0xfeffbdfffd200000 0x1feffbdfffd20000 0x82fffffffe00000f 0xe82fffffffe00000

def z879 : W := mkw 0x00a0c01309901300 0x000a0c0130990130 0xc7f3c03f8fc03f8a 0x5c7f3c03f8fc03f8

def z880 : W := mkw 0x294e0f6c562d6c52 0x9294e0f6c562d6c5 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z881 : W := mkw 0x0100420006bdec52 0x50100420006bdec5 0xbd0000000e3ffc70 0x1bd0000000e3ffc7

def z882 : W := mkw 0x010042000ff79a00 0xf010042000ff79a0 0xf90000000fffdc00 0x1f90000000fffdc0

def z883 : W := mkw 0x09ee803b09083b00 0x809ee803b09083b0 0xc7ffc03f8fc03f8e 0x5c7ffc03f8fc03f8

def z884 : W := mkw 0x06fb7b92aff792a0 0x706fb7b92aff792a 0xffffffffffffffff 0xffffffffffffffff

def z885 : W := mkw 0xf6ff3decf0000000 0x0f6ff3decf000000 0x02fffffc7000000f 0xe02fffffc7000000

def z886 : W := mkw 0x614c8f6d562d6d56 0x0614c8f6d562d6d5 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z887 : W := mkw 0xef4fc9e914b96912 0x9ef4fc9e914b9691 0x280fc1c00039c006 0x0280fc1c00039c00

def z888 : W := mkw 0x16b33496e0000000 0x016b33496e000000 0x02f3fe3ff000000b 0xe02f3fe3ff000000

def z889 : W := mkw 0x5ab3f093a9d293a5 0xb5ab3f093a9d293a 0x4033c00381c0038a 0x04033c00381c0038

def z890 : W := mkw 0x0000060442040440 0x0000006044204044 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z891 : W := mkw 0x52113684e24684e5 0x252113684e24684e 0x10003e0070060071 0xa10003e007006007

def z892 : W := mkw 0xef4fc9e914b9e916 0x0ef4fc9e914b9e91 0x280fc1c00039c006 0x0280fc1c00039c00

def z893 : W := mkw 0xfeffbdfff0428000 0x6feffbdfff042800 0x02fffffff000000f 0xe02fffffff000000

def z894 : W := mkw 0xffffbdfff0082800 0x0ffffbdfff008280 0x06fffffff0003c0f 0xe06fffffff0003c0

def z895 : W := mkw 0xd6fb7b80aff78000 0x7d6fb7b80aff7800 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z896 : W := mkw 0x06b372800bd68000 0x706b372800bd6800 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z897 : W := mkw 0x26fb3d8c40000000 0x026fb3d8c4000000 0x02ffffdc0000000f 0x802ffffdc0000000

def z898 : W := mkw 0x1effbdbfe0000000 0x01effbdbfe000000 0x02fffffff000000f 0xe02fffffff000000

def z899 : W := mkw 0x5004c677fbdef7f5 0x25004c677fbdef7f 0xfd00003ffffffff0 0x7fd00003ffffffff

def z900 : W := mkw 0x021560e0b0dae0b0 0x0021560e0b0dae0b 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z901 : W := mkw 0x10b03416e90016e1 0x010b03416e90016e 0xc7f03e3fffc03ff9 0xfc7f03e3fffc03ff

def z902 : W := mkw 0xd6b13696eb4616e1 0x2d6b13696eb4616e 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z903 : W := mkw 0x0efbb99300000000 0x00efbb9930000000 0x02ffffc38000000f 0x802ffffc38000000

def z904 : W := mkw 0xe94c8f6d562d6c52 0x0e94c8f6d562d6c5 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z905 : W := mkw 0x0000420002dee5f5 0x20000420002dee5f 0x7d00000001ffe3f0 0x17d00000001ffe3f

def z906 : W := mkw 0xea15e0e9b0dae1b4 0x0ea15e0e9b0dae1b 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z907 : W := mkw 0xfeeb9d9f40000000 0x0feeb9d9f4000000 0x00c3de1c00000002 0x800c3de1c0000000

def z908 : W := mkw 0x4004c261bfffe1b4 0x74004c261bfffe1b 0xfd000023ffffe3f0 0x7fd000023ffffe3f

def z909 : W := mkw 0xffffbdfff4286c52 0x0ffffbdfff4286c5 0xa7fffffffe383c7f 0xfa7fffffffe383c7

def z910 : W := mkw 0xfeffbdfff0086010 0x0feffbdfff008601 0x06fffffff000207f 0xe06fffffff000207

def z911 : W := mkw 0x6b4fc9e914b9e916 0x96b4fc9e914b9e91 0x280fc1c00039c006 0x0280fc1c00039c00

def z912 : W := mkw 0x065b7b800ff78000 0x7065b7b800ff7800 0xf90fffc00fffc007 0x9f90fffc00fffc00

def z913 : W := mkw 0xfeef9dff50000000 0x0feef9dff5000000 0x02ffdfff8000000e 0xc02ffdfff8000000

def z914 : W := mkw 0x02fb6b800ff78000 0x102fb6b800ff7800 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z915 : W := mkw 0x0000420006f78000 0x00000420006f7800 0xf90000000fffc000 0x1f90000000fffc00

def z916 : W := mkw 0x02116b8002d78000 0x002116b8002d7800 0x7b3fffc001ffc00f 0x97b3fffc001ffc00

def z917 : W := mkw 0xffffbdfffd283a00 0x9ffffbdfffd283a0 0xa7fffffffe383c0f 0xfa7fffffffe383c0

def z918 : W := mkw 0xf611bdc5f0000000 0x0f611bdc5f000000 0x0033ffc3f000000b 0xa0033ffc3f000000

def z919 : W := mkw 0x29eec93b0db93b02 0x929eec93b0db93b0 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z920 : W := mkw 0xfeffbdedf0000000 0x0feffbdedf000000 0x02ffffc07000000f 0xa02ffffc07000000

def z921 : W := mkw 0xbcfebd3fe0000000 0x0bcfebd3fe000000 0x02fffe3ff000000f 0xe02fffe3ff000000

def z922 : W := mkw 0x004a4b0006b50000 0x1004a4b0006b5000 0xbbcfffc00e3fc007 0x9bbcfffc00e3fc00

def z923 : W := mkw 0x021162800ff78000 0x7021162800ff7800 0xf90021c00fffc001 0x1f90021c00fffc00

def z924 : W := mkw 0xfeb7b4fff0000000 0x0feb7b4fff000000 0x02f3fe3ff000000b 0xe02f3fe3ff000000

def z925 : W := mkw 0x52b13696eb4696e5 0x252b13696eb4696e 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z926 : W := mkw 0x09eac01b0db01b00 0x909eac01b0db01b0 0xc7f3c03f8fc03f8a 0x5c7f3c03f8fc03f8

def z927 : W := mkw 0x06fb7b800bd68000 0x206fb7b800bd6800 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z928 : W := mkw 0xfeffbdfff0001641 0x0feffbdfff000164 0x02fffffff0001c0f 0xe02fffffff0001c0

def z929 : W := mkw 0x00ea4b000ff78000 0x700ea4b000ff7800 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z930 : W := mkw 0x065b7b8006f78000 0x7065b7b8006f7800 0xbbcfffc00e3fc007 0x9bbcfffc00e3fc00

def z931 : W := mkw 0x214c0f6c562d6c52 0x0214c0f6c562d6c5 0xfffc3ffffffffffd 0xffffc3ffffffffff

def z932 : W := mkw 0xffffbdfffd283a00 0x0ffffbdfffd283a0 0xe7fffffffff83f8f 0xfe7fffffffff83f8

def z933 : W := mkw 0x20040f64520d6452 0x020040f64520d645 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z934 : W := mkw 0x06eb5b800fb58000 0x706eb5b800fb5800 0xebffdfc00ff9c00e 0x9ebffdfc00ff9c00

def z935 : W := mkw 0x26ff39e810000000 0x026ff39e81000000 0x02ffffc00000000f 0x802ffffc00000000

def z936 : W := mkw 0xfeffbdfff00001a4 0x0feffbdfff00001a 0x02fffffff000038f 0xe02fffffff000038

def z937 : W := mkw 0xad4e0f6c562d6c52 0x0ad4e0f6c562d6c5 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z938 : W := mkw 0x094ec02904b82900 0x9094ec02904b8290 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z939 : W := mkw 0xfeffbdfff04216e1 0x0feffbdfff04216e 0x57fffffff1c63fff 0xf57fffffff1c63ff

def z940 : W := mkw 0x010042000fffa800 0x7010042000fffa80 0xfd0000000ffffc00 0x1fd0000000ffffc0

def z941 : W := mkw 0x0000420002dfe1b4 0x60000420002dfe1b 0x7d00000001ffe3f0 0x17d00000001ffe3f

def z942 : W := mkw 0x10b07212aff792a1 0x710b07212aff792a 0xf93000038fffc388 0x1f93000038fffc38

def z943 : W := mkw 0x16fb3d84e0000000 0x016fb3d84e000000 0x02ffffc07000000f 0xa02ffffc07000000

def z944 : W := mkw 0x10b03616eb4616e1 0x210b03616eb4616e 0xfffc3ffffffffffd 0xffffc3ffffffffff

def z945 : W := mkw 0x00ea090000000000 0x000ea09000000000 0x02ffffc00000000f 0x802ffffc00000000

def z946 : W := mkw 0x00fa7b000ff70000 0x300fa7b000ff7000 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z947 : W := mkw 0xfeffbdfff042c0b4 0x0feffbdfff042c0b 0x5ffffffff1c7e3ff 0xf5ffffffff1c7e3f

def z948 : W := mkw 0x0efb7b9a0ff78000 0x70efb7b9a0ff7800 0xfbffffdc0fffc00f 0x9fbffffdc0fffc00

def z949 : W := mkw 0x06fb39800d200000 0x106fb39800d20000 0x82ffffc00e00000f 0x882ffffc00e00000

def z950 : W := mkw 0x56113fc4f247c4f5 0x656113fc4f247c4f 0x18003fc07007c071 0xa18003fc07007c07

def z951 : W := mkw 0x09ea401a0db01a00 0x909ea401a0db01a0 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z952 : W := mkw 0xdeb3f093a9d293a5 0x2deb3f093a9d293a 0x4033c00381c0038a 0x04033c00381c0038

def z953 : W := mkw 0x00fa300000000000 0x000fa30000000000 0x02fffe000000000f 0x802fffe000000000

def z954 : W := mkw 0x10a016164b041641 0x210a016164b04164 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z955 : W := mkw 0xffffbdfff0082900 0x8ffffbdfff008290 0x02fffffff000000f 0xe02fffffff000000

def z956 : W := mkw 0x06fb398000428000 0x606fb39800042800 0x02ffffc00000000f 0x802ffffc00000000

def z957 : W := mkw 0x000042000ff616e1 0x3000042000ff616e 0xf50000000ffe3ff0 0x1f50000000ffe3ff

def z958 : W := mkw 0xfeffbdfff4200000 0x0feffbdfff420000 0xa3fffffffe38000f 0xfa3fffffffe38000

def z959 : W := mkw 0x0215e0a1a0daa1a0 0x00215e0a1a0daa1a 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z960 : W := mkw 0xf65b3dc4f0000000 0x0f65b3dc4f000000 0x000fffc070000007 0xa000fffc07000000

def z961 : W := mkw 0x01eec0290db82900 0x101eec0290db8290 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z962 : W := mkw 0x0cee993b00000000 0x00cee993b0000000 0x02ffde3f8000000e 0xc02ffde3f8000000

def z963 : W := mkw 0x000442601fffe010 0x7000442601fffe01 0xff0c21e07fffe075 0x7ff0c21e07fffe07

def z964 : W := mkw 0x00ea0b0006250000 0x000ea0b000625000 0xbbffffc00e3fc00f 0x9bbffffc00e3fc00

def z965 : W := mkw 0xffffbdfffd201a00 0x9ffffbdfffd201a0 0xc7ffffffffc03f8f 0xfc7ffffffffc03f8

def z966 : W := mkw 0xf804847ff0086114 0x0f804847ff008611 0x0000003ff0000000 0x60000003ff000000

def z967 : W := mkw 0x1eb3f093a9d293a1 0xf1eb3f093a9d293a 0x4033c00381c0038a 0x04033c00381c0038

def z968 : W := mkw 0x12b13696eb4696e1 0x212b13696eb4696e 0xdff03fffffc7fff9 0xfdff03fffffc7fff

def z969 : W := mkw 0x10b03616eb4616e1 0x210b03616eb4616e 0xc4f01e3fffc03ff8 0xec4f01e3fffc03ff

def z970 : W := mkw 0xee5fb9e910000000 0x0ee5fb9e91000000 0x000fffc000000007 0x8000fffc00000000

def z971 : W := mkw 0x06fb79800df28000 0x106fb79800df2800 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z972 : W := mkw 0x08eec03b09901300 0x908eec03b0990130 0xc7ffc03f8fc03f8e 0x5c7ffc03f8fc03f8

def z973 : W := mkw 0x010042000fffa900 0xf010042000fffa90 0xf90000000fffc000 0x1f90000000fffc00

def z974 : W := mkw 0x0611798000d28000 0x00611798000d2800 0x7b3fffc001ffc00f 0x97b3fffc001ffc00

def z975 : W := mkw 0xfeb3bdd7f0000000 0x0feb3bdd7f000000 0x02f3fffff000000b 0xe02f3fffff000000

def z976 : W := mkw 0x06fb3b8006678000 0x606fb3b800667800 0xbbffffc00e3fc00f 0x9bbffffc00e3fc00

def z977 : W := mkw 0x425da9e1b0000000 0x0425da9e1b000000 0x02ffffe3f000000f 0xe02ffffe3f000000

def z978 : W := mkw 0x0efb7b920ff79200 0xf0efb7b920ff7920 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z979 : W := mkw 0x00a0401209901200 0x000a040120990120 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z980 : W := mkw 0x06b17b800bd78000 0x606b17b800bd7800 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z981 : W := mkw 0xfeb7bdf7f0000000 0x0feb7bdf7f000000 0x023fffe3f000000f 0xe023fffe3f000000

def z982 : W := mkw 0x16fb3d96e00016e1 0x016fb3d96e00016e 0x06fffffff0003fff 0xe06fffffff0003ff

def z983 : W := mkw 0x09a2c0130db83b00 0x909a2c0130db83b0 0xe7f3c03f8ff83f8a 0x5e7f3c03f8ff83f8

def z984 : W := mkw 0xdeb3b497e0000000 0x0deb3b497e000000 0x0033fe03f000000b 0xa0033fe03f000000

def z985 : W := mkw 0x2f4fc9e914b9e912 0xd2f4fc9e914b9e91 0x280fc1c00039c006 0x0280fc1c00039c00

def z986 : W := mkw 0x4615b9e1b0000000 0x04615b9e1b000000 0x023fffe3f000000f 0xe023fffe3f000000

def z987 : W := mkw 0x10102616e24616e1 0x010102616e24616e 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z988 : W := mkw 0xffffbdfff0083fe1 0x8ffffbdfff0083fe 0x06fffffff0003fff 0xe06fffffff0003ff

def z989 : W := mkw 0xfeffbdfff04ae0b4 0x0feffbdfff04ae0b 0x3ffffffff03fe07f 0xf3ffffffff03fe07

def z990 : W := mkw 0x065b7b8006f78000 0x7065b7b8006f7800 0x7b3fffc001ffc00f 0x97b3fffc001ffc00

def z991 : W := mkw 0x06fb7b800fb58000 0x706fb7b800fb5800 0xaaffffc00e39c00f 0x8aaffffc00e39c00

def z992 : W := mkw 0xd6fb3980a0000000 0x0d6fb3980a000000 0x02ffffc00000000f 0x802ffffc00000000

def z993 : W := mkw 0xbdea1f1e4f251e42 0x9bdea1f1e4f251e4 0x80c01e1c0e001c00 0x880c01e1c0e001c0

def z994 : W := mkw 0x000042000bde37e1 0x2000042000bde37e 0xf50000000ffe3ff0 0x1f50000000ffe3ff

def z995 : W := mkw 0x40048465f00865f4 0x040048465f00865f 0x0400003ff0003ff0 0x60400003ff0003ff

def z996 : W := mkw 0x014c0b68162d6810 0x0014c0b68162d681 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z997 : W := mkw 0x06fb398000420000 0x006fb39800042000 0x53ffffc001c6000f 0x953ffffc001c6000

def z998 : W := mkw 0x01040664562d6c52 0x001040664562d6c5 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z999 : W := mkw 0x06fb7b920ff79200 0x706fb7b920ff7920 0xfbffffc38fffc38f 0x9fbffffc38fffc38

def z1000 : W := mkw 0x10b03616e24604e0 0x010b03616e24604e 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z1001 : W := mkw 0xfeffbdfff0420000 0x0feffbdfff042000 0x53fffffff1c6000f 0xf53fffffff1c6000

def z1002 : W := mkw 0xffffbdfff4200800 0x0ffffbdfff420080 0x82fffffffe001c0f 0xe82fffffffe001c0

def z1003 : W := mkw 0xf6113dc4f0000000 0x0f6113dc4f000000 0x023fffc07000000f 0xa023fffc07000000

def z1004 : W := mkw 0x000042000fb50000 0x1000042000fb5000 0xf90000000fffc000 0x1f90000000fffc00

def z1005 : W := mkw 0x5904847ff0087ff5 0x85904847ff0087ff 0x0400003ff0003ff0 0x60400003ff0003ff

def z1006 : W := mkw 0x5215b4e5f0000000 0x05215b4e5f000000 0x023fffe3f000000f 0xe023fffe3f000000

def z1007 : W := mkw 0x06014b800ff78000 0x706014b800ff7800 0xf90001c00fffc000 0x1f90001c00fffc00

def z1008 : W := mkw 0xbcea9d1f40000000 0x0bcea9d1f4000000 0x00f3de1f8000000a 0x800f3de1f8000000

def z1009 : W := mkw 0x06eb4b800fb58000 0x506eb4b800fb5800 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z1010 : W := mkw 0x004842000ff78000 0x7004842000ff7800 0xfbcc00000fffc004 0x1fbcc00000fffc00

def z1011 : W := mkw 0x061172800ff78000 0x7061172800ff7800 0xf90000000fffc000 0x1f90000000fffc00

def z1012 : W := mkw 0x065b798004b18000 0x5065b798004b1800 0x280fffc00039c007 0x8280fffc00039c00

def z1013 : W := mkw 0x214c8f6d562d6c52 0x0214c8f6d562d6c5 0xbffffffffe3ffc7f 0xfbffffffffe3ffc7

def z1014 : W := mkw 0xe6fb39c010000000 0x0e6fb39c01000000 0x02ffffc00000000f 0x802ffffc00000000

def z1015 : W := mkw 0xfeffbdfff9000000 0x0feffbdfff900000 0xc3ffffffffc0000f 0xfc3ffffffffc0000

def z1016 : W := mkw 0x0000420002dfe5f6 0x00000420002dfe5f 0x7d00000001ffe3f0 0x17d00000001ffe3f

def z1017 : W := mkw 0x52b1b497e0000000 0x052b1b497e000000 0x02f3fe3ff000000b 0xe02f3fe3ff000000

def z1018 : W := mkw 0xfe5fbdfff0000000 0x0fe5fbdfff000000 0x000ffffff0000007 0xe000ffffff000000

def z1019 : W := mkw 0xfeffbdfff0004452 0x0feffbdfff000445 0x02fffffff000007f 0xe02fffffff000007

def z1020 : W := mkw 0x08a6c03309983300 0x908a6c0330998330 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z1021 : W := mkw 0x000042000ff79200 0x7000042000ff7920 0xfd0000000fffff80 0x1fd0000000fffff8

def z1022 : W := mkw 0x000042000bd617e1 0xb000042000bd617e 0xd50000000fc63ff0 0x1d50000000fc63ff

def z1023 : W := mkw 0x000042000fffe114 0x7000042000fffe11 0xf90000000fffc000 0x1f90000000fffc00

def z1024 : W := mkw 0x46ffb9e1b00861b4 0x046ffb9e1b00861b 0x06ffffe3f00023ff 0xe06ffffe3f00023f

def z1025 : W := mkw 0x00a042000ff78000 0x700a042000ff7800 0xfbf000000fffc008 0x1fbf000000fffc00

def z1026 : W := mkw 0x06fb7b800fb50000 0x106fb7b800fb5000 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z1027 : W := mkw 0x06fb7b800ff78000 0x706fb7b800ff7800 0xffffffe07fffe07f 0xfffffffe07fffe07

def z1028 : W := mkw 0x284e8d6d50000000 0x0284e8d6d5000000 0x02cffffc70000007 0xe02cffffc7000000

def z1029 : W := mkw 0x06fb7b800ff792a1 0x706fb7b800ff792a 0xfbffffc00fffc38f 0x9fbffffc00fffc38

def z1030 : W := mkw 0xfeffbdfff9420000 0x2feffbdfff942000 0x42fffffff1c0000f 0xe42fffffff1c0000

def z1031 : W := mkw 0x10004616eff796e1 0x710004616eff796e 0xfd00003ffffffff0 0x7fd00003ffffffff

def z1032 : W := mkw 0xf6b33dc4f0000000 0x0f6b33dc4f000000 0x0033ffc07000000b 0xa0033ffc07000000

def z1033 : W := mkw 0x10a01616eb4616e1 0x210a01616eb4616e 0xd5c01e3fffc63ff0 0xfd5c01e3fffc63ff

def z1034 : W := mkw 0x18b23616eb4616e1 0xb18b23616eb4616e 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z1035 : W := mkw 0x4215a2e1bb4616e1 0x24215a2e1bb4616e 0xd73fe1e3ffc63fff 0x7d73fe1e3ffc63ff

def z1036 : W := mkw 0x38febd7ff0000000 0x038febd7ff000000 0x02fffffff000000f 0xe02fffffff000000

def z1037 : W := mkw 0xd615f0e1b0dae1b4 0x0d615f0e1b0dae1b 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z1038 : W := mkw 0x4205c0e11098e114 0x04205c0e11098e11 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z1039 : W := mkw 0x000042000ff781a4 0x7000042000ff781a 0xf90000000fffc380 0x1f90000000fffc38

def z1040 : W := mkw 0x09eac01b0db01b00 0x909eac01b0db01b0 0xe3ffc01f8ff81f8e 0x1e3ffc01f8ff81f8

def z1041 : W := mkw 0x50048465f00865f5 0x050048465f00865f 0x04000023f00023f0 0x604000023f00023f

def z1042 : W := mkw 0x9efb7b920ff78000 0x79efb7b920ff7800 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z1043 : W := mkw 0xffffbdfff0087bb4 0x8ffffbdfff0087bb 0x06fffffff0003fff 0xe06fffffff0003ff

def z1044 : W := mkw 0x29eec97b1db83b00 0x929eec97b1db83b0 0xe7ffc1ff8ff83f8e 0x5e7ffc1ff8ff83f8

def z1045 : W := mkw 0x6004846df00861b4 0x06004846df00861b 0x0400003ff00023f0 0x60400003ff00023f

def z1046 : W := mkw 0x06b3398000000000 0x006b339800000000 0x0033ffc00000000b 0x80033ffc00000000

def z1047 : W := mkw 0x04ea190000000000 0x004ea19000000000 0x02ffde000000000e 0x802ffde000000000

def z1048 : W := mkw 0x00a2401209901200 0x100a240120990120 0xc7f3c03f8fc03f8a 0x5c7f3c03f8fc03f8

def z1049 : W := mkw 0x04ea5b000fb50000 0x704ea5b000fb5000 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z1050 : W := mkw 0x000042000ff7c452 0x7000042000ff7c45 0xf90000000fffc070 0x1f90000000fffc07

def z1051 : W := mkw 0x06eb198000000000 0x006eb19800000000 0x00cfdfc000000006 0x800cfdfc00000000

def z1052 : W := mkw 0x0100420006bd6d52 0x90100420006bd6d5 0xbd0000000e3ffc70 0x1bd0000000e3ffc7

def z1053 : W := mkw 0xfeffbdfff90016e1 0x0feffbdfff90016e 0xc7ffffffffc03fff 0xfc7ffffffffc03ff

def z1054 : W := mkw 0xfeffbdfff9001200 0x0feffbdfff900120 0x42fffffff1c0038f 0xe42fffffff1c0038

def z1055 : W := mkw 0x06fb7b800ff79200 0x706fb7b800ff7920 0xffffffc00fffff8f 0x9ffffffc00fffff8

def z1056 : W := mkw 0x214cc96914b96912 0x0214cc96914b9691 0x280fc1c00039c006 0x0280fc1c00039c00

def z1057 : W := mkw 0x00b02616eb4616e0 0x000b02616eb4616e 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z1058 : W := mkw 0xfa5dadfff0000000 0x0fa5dadfff000000 0x02fffffff000000f 0xe02fffffff000000

def z1059 : W := mkw 0x09eec03b0db83b00 0x909eec03b0db83b0 0xf7ffe03ffffe3fff 0x7f7ffe03ffffe3ff

def z1060 : W := mkw 0x635dadedf0086df6 0x0635dadedf0086df 0x06fffffff0003fff 0xe06fffffff0003ff

def z1061 : W := mkw 0x06fb3d8440000000 0x006fb3d844000000 0x02fffffc7000000f 0xe02fffffc7000000

def z1062 : W := mkw 0x06fb7b80aff780a0 0x706fb7b80aff780a 0xfbffffc38fffc38f 0x9fbffffc38fffc38

def z1063 : W := mkw 0x000042000ff78000 0x7000042000ff7800 0xc00000000fc00000 0x0c00000000fc0000

def z1064 : W := mkw 0x521136c4f24604e1 0x2521136c4f24604e 0x10003fc070060071 0xa10003fc07006007

def z1065 : W := mkw 0xfeffbdfff94216e1 0x2feffbdfff94216e 0x46fffffff1c03fff 0xe46fffffff1c03ff

def z1066 : W := mkw 0x16fb7b920ff79201 0x716fb7b920ff7920 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z1067 : W := mkw 0x06fb398004210000 0x506fb39800421000 0x02ffffc00000000f 0x802ffffc00000000

def z1068 : W := mkw 0x06fb7b800ff781a4 0x706fb7b800ff781a 0xfbffffc00fffc38f 0x9fbffffc00fffc38

def z1069 : W := mkw 0x10b03616eb4796e1 0x610b03616eb4796e 0xdff03e3fffc7fff9 0xfdff03e3fffc7fff

def z1070 : W := mkw 0xfeef9dff50000000 0x0feef9dff5000000 0x02cffffc70000007 0xe02cffffc7000000

def z1071 : W := mkw 0xfe15bdfff0000000 0x0fe15bdfff000000 0x023ffffff000000f 0xe023ffffff000000

def z1072 : W := mkw 0x010042000fbc3f40 0x9010042000fbc3f4 0xf50000000ffe3ff0 0x1f50000000ffe3ff

def z1073 : W := mkw 0x00ea001209001200 0x000ea00120900120 0xc7ffc03f8fc03f8e 0x5c7ffc03f8fc03f8

def z1074 : W := mkw 0x28ee8d3f40000000 0x028ee8d3f4000000 0x02ffde3f8000000e 0xc02ffde3f8000000

def z1075 : W := mkw 0x0deec93b0db93b00 0xd0deec93b0db93b0 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z1076 : W := mkw 0x4215e0e1b0986110 0x04215e0e1b098611 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z1077 : W := mkw 0xfeffbdfff00000a0 0x0feffbdfff00000a 0x06fffffff00023ff 0xe06fffffff00023f

def z1078 : W := mkw 0xdeb3b497e0000000 0x0deb3b497e000000 0x00f3de1f8000000a 0x800f3de1f8000000

def z1079 : W := mkw 0x0deed03b0db83b00 0xf0deed03b0db83b0 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z1080 : W := mkw 0xfcee9d7ff0000000 0x0fcee9d7ff000000 0x02ffde3ff000000e 0xe02ffde3ff000000

def z1081 : W := mkw 0xf6fb3dd6f0000000 0x0f6fb3dd6f000000 0x02fffffff000000f 0xe02fffffff000000

def z1082 : W := mkw 0x010042000fbd6c52 0x1010042000fbd6c5 0xfd0000000ffffc70 0x1fd0000000ffffc7

def z1083 : W := mkw 0x09eec03b0db87b10 0x909eec03b0db87b1 0xffffc03f8ffffffe 0x5ffffc03f8ffffff

def z1084 : W := mkw 0x010042000ffffef3 0x7010042000ffffef 0xfd0000000ffffff0 0x1fd0000000ffffff

def z1085 : W := mkw 0xfeffbdfff94212a1 0x2feffbdfff94212a 0xc7ffffffffc03f8f 0xfc7ffffffffc03f8

def z1086 : W := mkw 0xeeffb9fb10000000 0x0eeffb9fb1000000 0x02ffffff8000000f 0xc02ffffff8000000

def z1087 : W := mkw 0x010042000fbd3b00 0x9010042000fbd3b0 0xfd0000000fffff80 0x1fd0000000fffff8

def z1088 : W := mkw 0x214c4b681fffe812 0x7214c4b681fffe81 0xf90c01c00fffc004 0x1f90c01c00fffc00

def z1089 : W := mkw 0x4215a0e1b04a60b0 0x04215a0e1b04a60b 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z1090 : W := mkw 0x02596b800ff78000 0x702596b800ff7800 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z1091 : W := mkw 0x01ea40120db83b00 0x901ea40120db83b0 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z1092 : W := mkw 0x10b03416e94212a0 0x010b03416e94212a 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z1093 : W := mkw 0x16fb3992a94212a1 0x216fb3992a94212a 0x42ffffc381c0038f 0x842ffffc381c0038

def z1094 : W := mkw 0x000042000bd697e5 0x2000042000bd697e 0xd50000000fc63ff0 0x1d50000000fc63ff

def z1095 : W := mkw 0x02b172800ff78000 0x702b172800ff7800 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z1096 : W := mkw 0xf8ee8d7ff0000000 0x0f8ee8d7ff000000 0x02fffffff000000f 0xe02fffffff000000

def z1097 : W := mkw 0x7104847ff0087ff7 0x07104847ff0087ff 0x0400003ff0003ff0 0x60400003ff0003ff

def z1098 : W := mkw 0xfeffbdfff0082100 0x0feffbdfff008210 0x06fffffff000238f 0xe06fffffff000238

def z1099 : W := mkw 0x16113684e24684e1 0x616113684e24684e 0x10003e0070060071 0xa10003e007006007

def z1100 : W := mkw 0x66ffbdedf0000000 0x066ffbdedf000000 0x02fffffff000000f 0xe02fffffff000000

def z1101 : W := mkw 0x29ee8d7f50087f52 0x829ee8d7f50087f5 0x06fffffff0003fff 0xe06fffffff0003ff

def z1102 : W := mkw 0xffffbdfff0000c42 0x0ffffbdfff0000c4 0x02fffffff0001c0f 0xe02fffffff0001c0

def z1103 : W := mkw 0x1904c63feffe3fe1 0xb1904c63feffe3fe 0xf500003ffffe3ff0 0x7f500003ffffe3ff

def z1104 : W := mkw 0xfeb7bdfff0000000 0x0feb7bdfff000000 0x0033fffff000000b 0xe0033fffff000000

def z1105 : W := mkw 0x20480f4456254452 0x020480f445625445 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z1106 : W := mkw 0xdeffb9bba0000000 0x0deffb9bba000000 0x02ffffff8000000f 0xc02ffffff8000000

def z1107 : W := mkw 0x16fb7b92aff792a1 0x716fb7b92aff792a 0xffffffe3ffffe3ff 0xfffffffe3ffffe3f

def z1108 : W := mkw 0x09eec03b0db83b00 0x909eec03b0db83b0 0xffffe1ff8fffff8f 0x5ffffe1ff8fffff8

def z1109 : W := mkw 0x000042000ff784e1 0x7000042000ff784e 0xf90000000fffc070 0x1f90000000fffc07

def z1110 : W := mkw 0x00ea42000ff78000 0x700ea42000ff7800 0xf9c000000fffc000 0x1f9c000000fffc00

def z1111 : W := mkw 0x0259298000000000 0x0025929800000000 0x02ffffc00000000f 0x802ffffc00000000

def z1112 : W := mkw 0x07fb7b880ff78800 0x707fb7b880ff7880 0xfbffffdc0fffdc0f 0x9fbffffdc0fffdc0

def z1113 : W := mkw 0xf904847ff0087ef3 0x0f904847ff0087ef 0x0400003ff0003ff0 0x60400003ff0003ff

def z1114 : W := mkw 0x09a4c03b09983b00 0x809a4c03b09983b0 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z1115 : W := mkw 0x064b4b800ff78000 0x7064b4b800ff7800 0xfbcfffc00fffc007 0x9fbcfffc00fffc00

def z1116 : W := mkw 0x0100420006bded56 0x00100420006bded5 0xbd0000000e3ffc70 0x1bd0000000e3ffc7

def z1117 : W := mkw 0x010042000fffedf6 0x7010042000fffedf 0xfd0000000ffffff0 0x1fd0000000ffffff

def z1118 : W := mkw 0x02b1308000000000 0x002b130800000000 0x02ffffc00000000f 0x802ffffc00000000

def z1119 : W := mkw 0x2004cf65529d6552 0x02004cf65529d655 0x7f3fffe3f1ffe3ff 0xf7f3fffe3f1ffe3f

def z1120 : W := mkw 0xfefbbdd7f0000000 0x0fefbbdd7f000000 0x02ffffc3f000000f 0xa02ffffc3f000000

def z1121 : W := mkw 0x204c0f6c56250440 0x0204c0f6c5625044 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z1122 : W := mkw 0xffffbdfff4210802 0x0ffffbdfff421080 0x02fffffff000000f 0xe02fffffff000000

def z1123 : W := mkw 0x02592b8006250000 0x002592b800625000 0xbbffffc00e3fc00f 0x9bbffffc00e3fc00

def z1124 : W := mkw 0x06fb798000908000 0x006fb79800090800 0x2affffc00039c00f 0x82affffc00039c00

def z1125 : W := mkw 0x4211e0c1b0d2c1b4 0x04211e0c1b0d2c1b 0x7b3fe1c3f1ffc3ff 0x37b3fe1c3f1ffc3f

def z1126 : W := mkw 0x21480f0c46250c42 0x021480f0c46250c4 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z1127 : W := mkw 0x06fb3980a04200a0 0x006fb3980a04200a 0x57ffffe3f1c623ff 0xf57ffffe3f1c623f

def z1128 : W := mkw 0xfeffbdfff9001200 0x9feffbdfff900120 0x02fffffff000000f 0xe02fffffff000000

def z1129 : W := mkw 0x10fa3416e0000000 0x010fa3416e000000 0x02fffe3ff000000f 0xe02fffe3ff000000

def z1130 : W := mkw 0x35ea1f1e4f251e43 0x735ea1f1e4f251e4 0x80c01e1c0e001c00 0x880c01e1c0e001c0

def z1131 : W := mkw 0x36113fc4f247c4f3 0x636113fc4f247c4f 0x18003fc07007c071 0xa18003fc07007c07

def z1132 : W := mkw 0x02fb72800ff68000 0x302fb72800ff6800 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z1133 : W := mkw 0x0211728002d68000 0x20211728002d6800 0x7b3fffc001ffc00f 0x97b3fffc001ffc00

def z1134 : W := mkw 0x06fb7b8002d78000 0x606fb7b8002d7800 0x7bffffc001ffc00f 0x97bffffc001ffc00

def z1135 : W := mkw 0xfeef9dfff0000000 0x0feef9dfff000000 0x00cfdffff0000006 0xe00cfdffff000000

def z1136 : W := mkw 0x004c0f64562d6450 0x0004c0f64562d645 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z1137 : W := mkw 0xdeb3f093a9d293a4 0x9deb3f093a9d293a 0x4033c00381c0038a 0x04033c00381c0038

def z1138 : W := mkw 0x214c0f6c562d6c52 0x0214c0f6c562d6c5 0xb8cc3fdc7e3fdc75 0xab8cc3fdc7e3fdc7

def z1139 : W := mkw 0x18b2b417e0000000 0x018b2b417e000000 0x02f3fe3ff000000b 0xe02f3fe3ff000000

def z1140 : W := mkw 0x0014e061b0da61b0 0x00014e061b0da61b 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z1141 : W := mkw 0x000042000ff79300 0xf000042000ff7930 0xf90000000fffc380 0x1f90000000fffc38

def z1142 : W := mkw 0xfe5fbdedf0000000 0x0fe5fbdedf000000 0x023fffe3f000000f 0xe023fffe3f000000

def z1143 : W := mkw 0x014c0f2c462d2c40 0x0014c0f2c462d2c4 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z1144 : W := mkw 0x16fb3d9640000000 0x016fb3d964000000 0x02ffffdc0000000f 0x802ffffdc0000000

def z1145 : W := mkw 0x00102604eb4616e1 0x200102604eb4616e 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z1146 : W := mkw 0x064b0b8006250000 0x0064b0b800625000 0xbbcfffc00e3fc007 0x9bbcfffc00e3fc00

def z1147 : W := mkw 0xfeffbdfff04ae1b4 0x0feffbdfff04ae1b 0x1efffffff007e3ff 0xe1efffffff007e3f

def z1148 : W := mkw 0x09ea421a0ff79a00 0xf09ea421a0ff79a0 0xf9c0001c0fffdc00 0x1f9c0001c0fffdc0

def z1149 : W := mkw 0x01ecc03b0db83b00 0x001ecc03b0db83b0 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z1150 : W := mkw 0x56ffbdf7f0000000 0x056ffbdf7f000000 0x02fffffff000000f 0xe02fffffff000000

def z1151 : W := mkw 0x06fb7b80aff78000 0x706fb7b80aff7800 0xfbffffe3ffffc00f 0xffbffffe3ffffc00

def z1152 : W := mkw 0x09ee803b0d201a00 0x909ee803b0d201a0 0xc7ffc03f8fc03f8e 0x5c7ffc03f8fc03f8

def z1153 : W := mkw 0x09eec03b0db01b00 0x909eec03b0db01b0 0xc2ffc03f8fc01f8e 0x4c2ffc03f8fc01f8

def z1154 : W := mkw 0x09eec07b1db87b10 0x909eec07b1db87b1 0xe7ffc03ffff83ffe 0x7e7ffc03ffff83ff

def z1155 : W := mkw 0x000042000fb50000 0x7000042000fb5000 0xe10000000ff80000 0x1e10000000ff8000

def z1156 : W := mkw 0x6215ade5f0000000 0x06215ade5f000000 0x023fffe3f000000f 0xe023fffe3f000000

def z1157 : W := mkw 0xfefbbd9fe0000000 0x0fefbbd9fe000000 0x02f3fe3ff000000b 0xe02f3fe3ff000000

def z1158 : W := mkw 0x264f0dec50000000 0x0264f0dec5000000 0x02cffffc70000007 0xe02cffffc7000000

def z1159 : W := mkw 0xfeffbdfff0000000 0x0feffbdfff000000 0x00f3de3ff000000a 0xe00f3de3ff000000

def z1160 : W := mkw 0x06eb5b800ff78000 0x706eb5b800ff7800 0xf9cfdfc00fffc006 0x9f9cfdfc00fffc00

def z1161 : W := mkw 0xffffbdfffd283b00 0x9ffffbdfffd283b0 0x86fffffffe003f8f 0xe86fffffffe003f8

def z1162 : W := mkw 0x06fb398009420000 0x206fb39800942000 0x42ffffc001c0000f 0x842ffffc001c0000

def z1163 : W := mkw 0x09a6c03b09983b00 0x909a6c03b09983b0 0xc7f3c03f8fc03f8a 0x5c7f3c03f8fc03f8

def z1164 : W := mkw 0x010042000fff7ff3 0xb010042000fff7ff 0xfd0000000ffffff0 0x1fd0000000ffffff

def z1165 : W := mkw 0xeeef99e910000000 0x0eeef99e91000000 0x00cfdfc000000006 0x800cfdfc00000000

def z1166 : W := mkw 0x00b03604eb4604e0 0x200b03604eb4604e 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z1167 : W := mkw 0x4215e0e1b0dae1b4 0x04215e0e1b0dae1b 0x783fe1c3f1ffc3ff 0x2783fe1c3f1ffc3f

def z1168 : W := mkw 0x06fb7b800ff79300 0xf06fb7b800ff7930 0xfbffffc00fffc38f 0x9fbffffc00fffc38

def z1169 : W := mkw 0xdeb3b093a0000000 0x0deb3b093a000000 0x02f3fe038000000b 0x802f3fe038000000

def z1170 : W := mkw 0xf615bde5f0000000 0x0f615bde5f000000 0x000fffc070000007 0xa000fffc07000000

def z1171 : W := mkw 0xffffbdfff0001a00 0x8ffffbdfff0001a0 0x02fffffff0001c0f 0xe02fffffff0001c0

def z1172 : W := mkw 0x4211e081a0d281a4 0x04211e081a0d281a 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z1173 : W := mkw 0x435d20e8b46ae8b4 0x0435d20e8b46ae8b 0xbfcc21fc7e3ffc75 0x7bfcc21fc7e3ffc7

def z1174 : W := mkw 0x06fb798004f38000 0x506fb798004f3800 0x7bffffc001ffc00f 0x97bffffc001ffc00

def z1175 : W := mkw 0x06fb7b920ff78000 0x706fb7b920ff7800 0xfbffffff8fffc00f 0xdfbffffff8fffc00

def z1176 : W := mkw 0x08feb03b00000000 0x008feb03b0000000 0x02fffe3f8000000f 0xc02fffe3f8000000

def z1177 : W := mkw 0x064b5b8006b58000 0x7064b5b8006b5800 0x280fdfc00039c006 0x8280fdfc00039c00

def z1178 : W := mkw 0x06fb3b800f670000 0x206fb3b800f67000 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z1179 : W := mkw 0x06fb3980a0000000 0x006fb3980a000000 0x02ffffe3f000000f 0xe02ffffe3f000000

def z1180 : W := mkw 0x0000420006ffe1b4 0x00000420006ffe1b 0xfd0000000fffe3f0 0x1fd0000000fffe3f

def z1181 : W := mkw 0x10a01616eb0416e1 0x210a01616eb0416e 0xc7f01e3fffc03ff8 0xfc7f01e3fffc03ff

def z1182 : W := mkw 0x26fb3dc450000000 0x026fb3dc45000000 0x02ffffc07000000f 0xa02ffffc07000000

def z1183 : W := mkw 0x09eec07b1db83b00 0x909eec07b1db83b0 0xe7ffe1fffff83f8f 0x7e7ffe1fffff83f8

def z1184 : W := mkw 0x010042000ff78c42 0x7010042000ff78c4 0xf90000000fffdc00 0x1f90000000fffdc0

def z1185 : W := mkw 0xbefb3d9e40000000 0x0befb3d9e4000000 0x00f3de1c0000000a 0x800f3de1c0000000

def z1186 : W := mkw 0xe904846d50086c52 0x0e904846d50086c5 0x0400003c70003c70 0x60400003c70003c7

def z1187 : W := mkw 0xfeffbdfff9001201 0x2feffbdfff900120 0x02fffffff000000f 0xe02fffffff000000

def z1188 : W := mkw 0x29eec97b1db97b12 0x929eec97b1db97b1 0xffffe1ffffffffff 0x7ffffe1fffffffff

def z1189 : W := mkw 0x02494b8006b58000 0x002494b8006b5800 0xbbcfffc00e3fc007 0x9bbcfffc00e3fc00

def z1190 : W := mkw 0xbcea1d1e40000000 0x0bcea1d1e4000000 0x02ffde1c0000000e 0x802ffde1c0000000

def z1191 : W := mkw 0x46ffb9e110000000 0x046ffb9e11000000 0x02ffffc00000000f 0x802ffffc00000000

def z1192 : W := mkw 0xe9eec07b1db83b00 0x9e9eec07b1db83b0 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z1193 : W := mkw 0xfeffbdfff0018000 0x4feffbdfff001800 0x0afffffff001c00f 0xe0afffffff001c00

def z1194 : W := mkw 0x4315e0e9b0dae9b4 0x04315e0e9b0dae9b 0x7f3fe1fff1ffffff 0x77f3fe1fff1fffff

def z1195 : W := mkw 0x0effb9a900000000 0x00effb9a90000000 0x02ffffc00000000f 0x802ffffc00000000

def z1196 : W := mkw 0x00b036164b461640 0x200b036164b46164 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z1197 : W := mkw 0xf6113fc4f246c4f5 0x2f6113fc4f246c4f 0x18003fc07007c071 0xa18003fc07007c07

def z1198 : W := mkw 0x06fb399200000000 0x006fb39920000000 0x02ffffff8000000f 0xc02ffffff8000000

def z1199 : W := mkw 0x09eec07b1db87b10 0x909eec07b1db87b1 0xefffc1ff8ff9ff8e 0x5efffc1ff8ff9ff8

def z1200 : W := mkw 0x000042000bd696e1 0x2000042000bd696e 0xfd0000000ffffff0 0x1fd0000000ffffff

def z1201 : W := mkw 0x07fb7b800ff78c42 0x707fb7b800ff78c4 0xfbffffc00fffdc0f 0x9fbffffc00fffdc0

def z1202 : W := mkw 0x0deed93b0db83b00 0x90deed93b0db83b0 0xe7ffde3f8ff83f8e 0xde7ffde3f8ff83f8

def z1203 : W := mkw 0xee4f8ded50000000 0x0ee4f8ded5000000 0x000fffc070000007 0xa000fffc07000000

def z1204 : W := mkw 0x08eec03b09983300 0x008eec03b0998330 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z1205 : W := mkw 0x16fb7b92aff796e1 0x716fb7b92aff796e 0xffffffc38fffffff 0x9ffffffc38ffffff

def z1206 : W := mkw 0x21000f44562d6c52 0x021000f44562d6c5 0xbfc03ffc7e3ffc71 0xfbfc03ffc7e3ffc7

def z1207 : W := mkw 0x66113fc4f247c4f6 0x666113fc4f247c4f 0x18003fc07007c071 0xa18003fc07007c07

def z1208 : W := mkw 0x000042000ff78440 0x7000042000ff7844 0xfd0000000ffffc70 0x1fd0000000ffffc7

def z1209 : W := mkw 0x0259698000d28000 0x00259698000d2800 0x7bffffc001ffc00f 0x97bffffc001ffc00

def z1210 : W := mkw 0x6104846df0086c52 0x06104846df0086c5 0x0400003ff0003c70 0x60400003ff0003c7

def z1211 : W := mkw 0x00a006164b4616e1 0x200a006164b4616e 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z1212 : W := mkw 0x000042000ff7c0b4 0x7000042000ff7c0b 0xf90000000fffc070 0x1f90000000fffc07

def z1213 : W := mkw 0x010042000fffff52 0xf010042000fffff5 0xfd0000000ffffff0 0x1fd0000000ffffff

def z1214 : W := mkw 0x06fb398000018000 0x406fb39800001800 0x0affffc00001c00f 0x80affffc00001c00

def z1215 : W := mkw 0x40b4b261bb4e61b4 0x240b4b261bb4e61b 0xd7f03e23ffc623f9 0xfd7f03e23ffc623f

def z1216 : W := mkw 0x02f97b800ff78000 0x202f97b800ff7800 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z1217 : W := mkw 0x064b498004b18000 0x5064b498004b1800 0x2acfffc00039c007 0x82acfffc00039c00

def z1218 : W := mkw 0x4effb9fbb0000000 0x04effb9fbb000000 0x02fffffff000000f 0xe02fffffff000000

def z1219 : W := mkw 0x06fb7b800ff784e1 0x706fb7b800ff784e 0xfbffffc00fffc07f 0x9fbffffc00fffc07

def z1220 : W := mkw 0x09eac01b0db83b00 0x909eac01b0db83b0 0xe5f3c01f8ff83f8a 0x1e5f3c01f8ff83f8

def z1221 : W := mkw 0x06b37b800bd78000 0x706b37b800bd7800 0x7b3fffc001ffc00f 0x97b3fffc001ffc00

def z1222 : W := mkw 0x08ee843f40000000 0x008ee843f4000000 0x02fffe3ff000000f 0xe02fffe3ff000000

def z1223 : W := mkw 0x02b1708000d28000 0x002b1708000d2800 0x7bffffc001ffc00f 0x97bffffc001ffc00

def z1224 : W := mkw 0xef4f8be9162d6c52 0x0ef4f8be9162d6c5 0xbd0fc1c00e3ffc76 0x1bd0fc1c00e3ffc7

def z1225 : W := mkw 0x06117b8002d78000 0x606117b8002d7800 0x380fffc0003fc007 0x8380fffc0003fc00

def z1226 : W := mkw 0xffffbdfff4296c52 0x0ffffbdfff4296c5 0x2efffffff039fc7f 0xe2efffffff039fc7

def z1227 : W := mkw 0x010042000ffffff7 0x2010042000ffffff 0xfd0000000ffffff0 0x1fd0000000ffffff

def z1228 : W := mkw 0xf6113fc4f24744f3 0x2f6113fc4f24744f 0x18003fc07007c071 0xa18003fc07007c07

def z1229 : W := mkw 0x06fb7b800ff78000 0x706fb7b800ff7800 0xfffffffc0ffffc0f 0xdfffffffc0ffffc0

def z1230 : W := mkw 0x065b6b8006f78000 0x5065b6b8006f7800 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z1231 : W := mkw 0x0000420006f78000 0x70000420006f7800 0x38000000003fc000 0x038000000003fc00

def z1232 : W := mkw 0xaefb7b880ff78000 0x7aefb7b880ff7800 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z1233 : W := mkw 0xf904847ff0086df6 0x0f904847ff0086df 0x0400003ff0003ff0 0x60400003ff0003ff

def z1234 : W := mkw 0xffffbdfff4296812 0x0ffffbdfff429681 0xaffffffffe39fc0f 0xfaffffffffe39fc0

def z1235 : W := mkw 0xfefbbddff0000000 0x0fefbbddff000000 0x00f3ffdff000000b 0xa00f3ffdff000000

def z1236 : W := mkw 0x06fb7b800ff78440 0x706fb7b800ff7844 0xffffffc00ffffc7f 0x9ffffffc00ffffc7

def z1237 : W := mkw 0xdeb7b4f7f0000000 0x0deb7b4f7f000000 0x02fffffff000000f 0xe02fffffff000000

def z1238 : W := mkw 0x5affb4fff0000000 0x05affb4fff000000 0x02fffffff000000f 0xe02fffffff000000

def z1239 : W := mkw 0x16b33696eb4616e1 0x216b33696eb4616e 0xd7f3fe3fffc63ffb 0xfd7f3fe3fffc63ff

def z1240 : W := mkw 0x0215e0e110dae110 0x00215e0e110dae11 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z1241 : W := mkw 0xbeeb1d9e40000000 0x0beeb1d9e4000000 0x00cfdfdc00000006 0x800cfdfdc0000000

def z1242 : W := mkw 0x12b17092a9d292a1 0x212b17092a9d292a 0x4033c00381c0038a 0x04033c00381c0038

def z1243 : W := mkw 0x010042000ffefff5 0xb010042000ffefff 0xfd0000000ffffff0 0x1fd0000000ffffff

def z1244 : W := mkw 0xfeffbdfff0000000 0x0feffbdfff000000 0x003fffc3f000000f 0xa003fffc3f000000

def z1245 : W := mkw 0x46fb39c0b0000000 0x046fb39c0b000000 0x02ffffc07000000f 0xa02ffffc07000000

def z1246 : W := mkw 0x06fb79800df38000 0x706fb79800df3800 0x6affffc001f9c00f 0x86affffc001f9c00

def z1247 : W := mkw 0x4b15e0e9b0dae9b4 0x84b15e0e9b0dae9b 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z1248 : W := mkw 0x16fb7b80aff780a1 0x716fb7b80aff780a 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z1249 : W := mkw 0x0904c23b0fffbb00 0xf0904c23b0fffbb0 0xfd00003f8fffff80 0x5fd00003f8fffff8

def z1250 : W := mkw 0x624d8ded50000000 0x0624d8ded5000000 0x02cffffc70000007 0xe02cffffc7000000

def z1251 : W := mkw 0x06b3308000000000 0x006b330800000000 0x02f3fe000000000b 0x802f3fe000000000

def z1252 : W := mkw 0x72113fc4f247c4f7 0x272113fc4f247c4f 0x18003fc07007c071 0xa18003fc07007c07

def z1253 : W := mkw 0x46fbb981a0000000 0x046fbb981a000000 0x02ffffc38000000f 0x802ffffc38000000

def z1254 : W := mkw 0x36ff3dfef0000000 0x036ff3dfef000000 0x02fffffff000000f 0xe02fffffff000000

def z1255 : W := mkw 0xf6117dc4f0dae1b4 0x0f6117dc4f0dae1b 0x7d003fc071ffe3f1 0xb7d003fc071ffe3f

def z1256 : W := mkw 0xdeb3b993a0000000 0x0deb3b993a000000 0x0033ffc38000000b 0x80033ffc38000000

def z1257 : W := mkw 0x09eec03b0db9bb00 0xd09eec03b0db9bb0 0xefffc03f8ff9ff8e 0x5efffc03f8ff9ff8

def z1258 : W := mkw 0x16fb7b92aff792a1 0x716fb7b92aff792a 0xffffffff8fffff8f 0xdffffffff8fffff8

def z1259 : W := mkw 0x6104846d50086d56 0x06104846d50086d5 0x0400003c70003c70 0x60400003c70003c7

def z1260 : W := mkw 0xffffbdfff4283b00 0x8ffffbdfff4283b0 0xa7fffffffe383f8f 0xfa7fffffffe383f8

def z1261 : W := mkw 0x09eec03b04b82900 0x009eec03b04b8290 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z1262 : W := mkw 0xfeffbdbfe0000000 0x0feffbdbfe000000 0x02ffde3f8000000e 0xc02ffde3f8000000

def z1263 : W := mkw 0x10b07416e0dae1b4 0x010b07416e0dae1b 0x7ff03e3ff1ffe3f9 0xf7ff03e3ff1ffe3f

def z1264 : W := mkw 0xeeffbded50000000 0x0eeffbded5000000 0x02fffffc7000000f 0xe02fffffc7000000

def z1265 : W := mkw 0xbcee9d7f50000000 0x0bcee9d7f5000000 0x02fffffff000000f 0xe02fffffff000000

def z1266 : W := mkw 0xfeffbdfff00861b4 0x0feffbdfff00861b 0x3ffffffff03fe3ff 0xf3ffffffff03fe3f

def z1267 : W := mkw 0x52b5b4f7f00877f5 0x052b5b4f7f00877f 0x06fffffff0003fff 0xe06fffffff0003ff

def z1268 : W := mkw 0xffffbdfff4282800 0x0ffffbdfff428280 0x22fffffff038000f 0xe22fffffff038000

def z1269 : W := mkw 0x010042000fffbfe1 0xf010042000fffbfe 0xfd0000000ffffff0 0x1fd0000000ffffff

def z1270 : W := mkw 0xf8feb47ff0000000 0x0f8feb47ff000000 0x02fffe3ff000000f 0xe02fffe3ff000000

def z1271 : W := mkw 0xfeffbdff50000000 0x0feffbdff5000000 0x02ffffdc0000000f 0x802ffffdc0000000

def z1272 : W := mkw 0x2904846d50086d52 0x82904846d50086d5 0x0400003c70003c70 0x60400003c70003c7

def z1273 : W := mkw 0xfeffbdfff04200a0 0x0feffbdfff04200a 0x12fffffff006007f 0xe12fffffff006007

def z1274 : W := mkw 0x06ff39a800000000 0x006ff39a80000000 0x02fffffc0000000f 0xc02fffffc0000000

def z1275 : W := mkw 0xfeffbdfff4210000 0x5feffbdfff421000 0x02fffffff000000f 0xe02fffffff000000

def z1276 : W := mkw 0xfeffbdfff0000000 0x0feffbdfff000000 0x87fffffffe003c0f 0xf87fffffffe003c0

def z1277 : W := mkw 0x4215e0e1b0d280a0 0x04215e0e1b0d280a 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z1278 : W := mkw 0x0211628002d68000 0x00211628002d6800 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z1279 : W := mkw 0xffffbdfff0087f52 0x8ffffbdfff0087f5 0x06fffffff0003fff 0xe06fffffff0003ff

def z1280 : W := mkw 0x2effbdff50000000 0x02effbdff5000000 0x02fffffff000000f 0xe02fffffff000000

def z1281 : W := mkw 0xfeffbdfff04200a0 0x0feffbdfff04200a 0x42fffffff1c0038f 0xe42fffffff1c0038

def z1282 : W := mkw 0x010042000fbc3f41 0xb010042000fbc3f4 0xe50000000ff83f80 0x1e50000000ff83f8

def z1283 : W := mkw 0xffffbdfff0087ef3 0x0ffffbdfff0087ef 0x06fffffff0003fff 0xe06fffffff0003ff

def z1284 : W := mkw 0xf6b5bdf7f0000000 0x0f6b5bdf7f000000 0x02fffffff000000f 0xe02fffffff000000

def z1285 : W := mkw 0x06fb398004200000 0x006fb39800420000 0xa3ffffc00e38000f 0x9a3ffffc00e38000

def z1286 : W := mkw 0x42b5b0e1b0000000 0x042b5b0e1b000000 0x02ffffe3f000000f 0xe02ffffe3f000000

def z1287 : W := mkw 0x72fdbdfff0000000 0x072fdbdfff000000 0x02fffffff000000f 0xe02fffffff000000

def z1288 : W := mkw 0x010042000ffffbb4 0xf010042000ffffbb 0xfd0000000ffffff0 0x1fd0000000ffffff

def z1289 : W := mkw 0x00a042120ff79200 0x700a042120ff7920 0xfff0003f8fffff88 0x5fff0003f8fffff8

def z1290 : W := mkw 0x06fb398009000000 0x006fb39800900000 0xc3ffffc00fc0000f 0x9c3ffffc00fc0000

def z1291 : W := mkw 0x16113f84e24604e1 0x216113f84e24604e 0x10003fc070060071 0xa10003fc07006007

def z1292 : W := mkw 0x2904c67f5fbd7f52 0x92904c67f5fbd7f5 0xfd00003ffffffff0 0x7fd00003ffffffff

def z1293 : W := mkw 0xfeffbdfff94212a1 0x2feffbdfff94212a 0x57fffffff1c623ff 0xf57fffffff1c623f

def z1294 : W := mkw 0x06fb398000000000 0x006fb39800000000 0x00f3de000000000a 0x800f3de000000000

def z1295 : W := mkw 0x4f4fc9e914b9e914 0xd4f4fc9e914b9e91 0x280fc1c00039c006 0x0280fc1c00039c00

def z1296 : W := mkw 0x20ee0d6c50000000 0x020ee0d6c5000000 0x02fffffc7000000f 0xe02fffffc7000000

def z1297 : W := mkw 0x06ff39e010086010 0x006ff39e01008601 0x3fffffe0703fe07f 0xf3fffffe0703fe07

def z1298 : W := mkw 0xffffbdfff4200800 0x9ffffbdfff420080 0x02fffffff000000f 0xe02fffffff000000

def z1299 : W := mkw 0x0100420006bd6d52 0x00100420006bd6d5 0xfd0000000ffffff0 0x1fd0000000ffffff

def z1300 : W := mkw 0xee4f8ded50000000 0x0ee4f8ded5000000 0x00cfdfdc00000006 0x800cfdfdc0000000

def z1301 : W := mkw 0xfe5fbdedf0000000 0x0fe5fbdedf000000 0x02cffffc70000007 0xe02cffffc7000000

def z1302 : W := mkw 0x46fb39c0b042c0b4 0x046fb39c0b042c0b 0x1affffc07007c07f 0xa1affffc07007c07

def z1303 : W := mkw 0x09ee823b062d6c52 0x009ee823b062d6c5 0xbfffc03f8e3ffc7e 0x5bfffc03f8e3ffc7

def z1304 : W := mkw 0xfeffbdfff0001200 0x0feffbdfff000120 0x06fffffff0003f8f 0xe06fffffff0003f8

def z1305 : W := mkw 0x09eec03b0db97b12 0x909eec03b0db97b1 0xefffc03f8ff9ff8e 0x5efffc03f8ff9ff8

def z1306 : W := mkw 0x12113684e24684e1 0x212113684e24684e 0x18003fc07007c071 0xa18003fc07007c07

def z1307 : W := mkw 0x06fb7b800ff78000 0x706fb7b800ff7800 0xb8cfffc00e3fc007 0x8b8cfffc00e3fc00

def z1308 : W := mkw 0x010042000fbd3f42 0x9010042000fbd3f4 0xe50000000ff83f80 0x1e50000000ff83f8

def z1309 : W := mkw 0x06fb7b80aff780a0 0x706fb7b80aff780a 0xfbffffc07fffc07f 0xbfbffffc07fffc07

def z1310 : W := mkw 0x01480f04462d6c52 0x001480f04462d6c5 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z1311 : W := mkw 0x06ffb9a100000000 0x006ffb9a10000000 0x02ffffe38000000f 0xc02ffffe38000000

def z1312 : W := mkw 0x49eec07b1db87b14 0x949eec07b1db87b1 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z1313 : W := mkw 0x11b07416edb83b00 0x911b07416edb83b0 0xe7f03e3ffff83f89 0xfe7f03e3ffff83f8

def z1314 : W := mkw 0xffffbdfff9083b00 0x8ffffbdfff9083b0 0xc7ffffffffc03f8f 0xfc7ffffffffc03f8

def z1315 : W := mkw 0x0100420006ffec52 0x00100420006ffec5 0xfd0000000ffffc70 0x1fd0000000ffffc7

def z1316 : W := mkw 0xdefbb993a0000000 0x0defbb993a000000 0x00f3de038000000a 0x800f3de038000000

def z1317 : W := mkw 0x21480f4c56254c52 0x021480f4c56254c5 0xbbcc3fdc7e3fdc75 0xbbbcc3fdc7e3fdc7

def z1318 : W := mkw 0x3904847ff0087ff3 0x83904847ff0087ff 0x0400003ff0003ff0 0x60400003ff0003ff

def z1319 : W := mkw 0xeeef8dff50000000 0x0eeef8dff5000000 0x02fffffff000000f 0xe02fffffff000000

def z1320 : W := mkw 0xfefb3ddef0000000 0x0fefb3ddef000000 0x02ffffdc7000000f 0xa02ffffdc7000000

def z1321 : W := mkw 0x010042000fbd3b00 0xf010042000fbd3b0 0xe50000000ff83f80 0x1e50000000ff83f8

def z1322 : W := mkw 0x10103604e24604e1 0x210103604e24604e 0xd7f03e3fffc63ff9 0xfd7f03e3fffc63ff

def z1323 : W := mkw 0x01ee403a0db83a00 0x101ee403a0db83a0 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z1324 : W := mkw 0x000042000ffff7f5 0x7000042000ffff7f 0xfd0000000ffffff0 0x1fd0000000ffffff

def z1325 : W := mkw 0x000042000fffa100 0x7000042000fffa10 0xfd0000000fffe380 0x1fd0000000fffe38

def z1326 : W := mkw 0x09eec93b0db93b00 0x909eec93b0db93b0 0xefffc1ff8ff9ff8e 0x5efffc1ff8ff9ff8

def z1327 : W := mkw 0x09eec03b0db83b00 0x909eec03b0db83b0 0xc4f3c03f8fc03f8a 0x4c4f3c03f8fc03f8

def z1328 : W := mkw 0xffffbdfff4286810 0x0ffffbdfff428681 0xbffffffffe3ffc7f 0xfbffffffffe3ffc7

def z1329 : W := mkw 0x6315e0e9b0dae9b6 0x06315e0e9b0dae9b 0x7f3fe1e3f1ffe3ff 0x77f3fe1e3f1ffe3f

def z1330 : W := mkw 0x000042000bd68000 0x7000042000bd6800 0xd10000000fc60000 0x1d10000000fc6000

def z1331 : W := mkw 0xffffbdfff0086c52 0x0ffffbdfff0086c5 0x3ffffffff03ffc7f 0xf3ffffffff03ffc7

def z1332 : W := mkw 0xfeffbdfff0000000 0x0feffbdfff000000 0x00ffdfdf8000000e 0x800ffdfdf8000000

def z1333 : W := mkw 0x08a2c01309901300 0x908a2c0130990130 0xc0f3c01f8fc01f8a 0x0c0f3c01f8fc01f8

def z1334 : W := mkw 0x1dea1f1e4f251e41 0xf1dea1f1e4f251e4 0x80c01e1c0e001c00 0x880c01e1c0e001c0

def z1335 : W := mkw 0xfeffbdfff00012a1 0x0feffbdfff00012a 0x02fffffff000038f 0xe02fffffff000038

def z1336 : W := mkw 0x4315a2e1b62d6c52 0x04315a2e1b62d6c5 0xbf3fe1e3fe3ffc7f 0x7bf3fe1e3fe3ffc7

def z1337 : W := mkw 0x00a4803309001200 0x000a480330900120 0xc7ffc03f8fc03f8e 0x5c7ffc03f8fc03f8

def z1338 : W := mkw 0x214c4d6c5db83b00 0x9214c4d6c5db83b0 0xe7cc3ffc7ff83f85 0xfe7cc3ffc7ff83f8

def z1339 : W := mkw 0xffffbdfff0086812 0x0ffffbdfff008681 0x02fffffff000000f 0xe02fffffff000000

def z1340 : W := mkw 0x064b4b8006b58000 0x5064b4b8006b5800 0x380fffc0003fc007 0x8380fffc0003fc00

def z1341 : W := mkw 0x4215a4e5f0000000 0x04215a4e5f000000 0x02fffffff000000f 0xe02fffffff000000

def z1342 : W := mkw 0x204c4d6c50dae1b4 0x0204c4d6c50dae1b 0x7fcc3ffc71ffe3f5 0xf7fcc3ffc71ffe3f

def z1343 : W := mkw 0xfeffbdfff0000440 0x0feffbdfff000044 0x06fffffff0003c7f 0xe06fffffff0003c7

def z1344 : W := mkw 0x27ff39e814296812 0x027ff39e81429681 0x2affffc00039c00f 0x82affffc00039c00

def z1345 : W := mkw 0xf804847ff00877f5 0x0f804847ff00877f 0x0400003ff0003ff0 0x60400003ff0003ff

def z1346 : W := mkw 0x0ffb7b880ff78800 0xf0ffb7b880ff7880 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z1347 : W := mkw 0xbcee9d3f40000000 0x0bcee9d3f4000000 0x00cfde1c00000006 0x800cfde1c0000000

def z1348 : W := mkw 0xfeffbdfff04280a4 0x0feffbdfff04280a 0x02fffffff000000f 0xe02fffffff000000

def z1349 : W := mkw 0x6904847ff0087ff6 0x86904847ff0087ff 0x0400003ff0003ff0 0x60400003ff0003ff

def z1350 : W := mkw 0x01a4c0330db83b00 0x901a4c0330db83b0 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z1351 : W := mkw 0xfeffbdfff0014012 0x0feffbdfff001401 0x0afffffff001c00f 0xe0afffffff001c00

def z1352 : W := mkw 0x06eb598004b18000 0x506eb598004b1800 0x28cfdfc00039c006 0x828cfdfc00039c00

def z1353 : W := mkw 0x56b3f093a9d293a5 0x756b3f093a9d293a 0x4033c00381c0038a 0x04033c00381c0038

def z1354 : W := mkw 0x0ffb7b9a0ff79a00 0xf0ffb7b9a0ff79a0 0xffffffff8fffff8f 0xdffffffff8fffff8

def z1355 : W := mkw 0x214c8f6d562d6d52 0x0214c8f6d562d6d5 0xbfcc3ffffe3ffff5 0xfbfcc3ffffe3ffff

def z1356 : W := mkw 0xf6ffbde5f0000000 0x0f6ffbde5f000000 0x02ffffe3f000000f 0xe02ffffe3f000000

def z1357 : W := mkw 0xbdea5d1e4db83b00 0x9bdea5d1e4db83b0 0xe5c01e1c0ff83f80 0x9e5c01e1c0ff83f8

def z1358 : W := mkw 0x27fb7b880ff78802 0x727fb7b880ff7880 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z1359 : W := mkw 0x18ee943f40000000 0x018ee943f4000000 0x02ffde3f8000000e 0xc02ffde3f8000000

def z1360 : W := mkw 0xfe4f8dfff0000000 0x0fe4f8dfff000000 0x02cffffff0000007 0xe02cffffff000000

def z1361 : W := mkw 0x000042000ff78000 0x7000042000ff7800 0xfb0c21c00fffc005 0x1fb0c21c00fffc00

def z1362 : W := mkw 0x06fb7b8006f78000 0x006fb7b8006f7800 0xfbffffc00fffc00f 0x9fbffffc00fffc00

def z1363 : W := mkw 0x010042000ffffff6 0x9010042000ffffff 0xfd0000000ffffff0 0x1fd0000000ffffff

def z1364 : W := mkw 0xfeffbdfff0428000 0x0feffbdfff042800 0x1afffffff007c00f 0xe1afffffff007c00

def z1365 : W := mkw 0xfab5b4fff0000000 0x0fab5b4fff000000 0x02fffffff000000f 0xe02fffffff000000

def z1366 : W := mkw 0xfeffbdfff4210000 0x0feffbdfff421000 0x2afffffff039c00f 0xe2afffffff039c00

def z1367 : W := mkw 0xfeffbdfff0086114 0x0feffbdfff008611 0x02fffffff000000f 0xe02fffffff000000

def z1368 : W := mkw 0x000042000bd78000 0x7000042000bd7800 0x5800000001c7c000 0x05800000001c7c00

def z1369 : W := mkw 0x06fb7b800ff78000 0x706fb7b800ff7800 0x783fffc001ffc00f 0x8783fffc001ffc00

def z1370 : W := mkw 0xdeb3f093a9d292a1 0x7deb3f093a9d292a 0x4033c00381c0038a 0x04033c00381c0038

def z1371 : W := mkw 0x06ff39e010000000 0x006ff39e01000000 0x02ffffe07000000f 0xe02ffffe07000000

def z1372 : W := mkw 0x08a2801309001200 0x008a280130900120 0xc7f3c03f8fc03f8a 0x5c7f3c03f8fc03f8

def z1373 : W := mkw 0xfeffbdfff0001300 0x8feffbdfff000130 0x02fffffff000038f 0xe02fffffff000038

def z1374 : W := mkw 0xf904847ff0087bb4 0x8f904847ff0087bb 0x0400003ff0003ff0 0x60400003ff0003ff

def z1375 : W := mkw 0xb6fb3d8440000000 0x0b6fb3d844000000 0x02ffffc00000000f 0x802ffffc00000000

def z1376 : W := mkw 0x204c0f6c520c6450 0x0204c0f6c520c645 0xbfcc3ffc7e3ffc75 0xfbfcc3ffc7e3ffc7

def z1377 : W := mkw 0x674fc9e914b9e916 0x5674fc9e914b9e91 0x280fc1c00039c006 0x0280fc1c00039c00

def z1378 : W := mkw 0x294e8f6d562d6c52 0x0294e8f6d562d6c5 0xbfcffffc7e3ffc77 0xfbfcffffc7e3ffc7

def z1379 : W := mkw 0x014cc0290db83b00 0x9014cc0290db83b0 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

def z1380 : W := mkw 0x06fb7b800ff78000 0x706fb7b800ff7800 0xffffffe38fffe38f 0xdffffffe38fffe38

def z1381 : W := mkw 0xfeffbdfff00004e1 0x0feffbdfff00004e 0x02fffffff000007f 0xe02fffffff000007

def z1382 : W := mkw 0xbcea1f1e4f251641 0x7bcea1f1e4f25164 0x80c01e1c0e001c00 0x880c01e1c0e001c0

def z1383 : W := mkw 0x00eec0330db83300 0x100eec0330db8330 0xe7ffc03f8ff83f8e 0x5e7ffc03f8ff83f8

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z7,z8]),(0,[z1,z2,z4,z5,z9,z6,z8]),(1,[z0,z1,z2,z4,z5,z6]),(0,[z10,z11,z1,z2,z4,z5,z6]),(0,[z11,z12,z1,z2,z4,z5,z6]),(0,[z1,z13,z2,z4,z5,z6,z8]),(0,[z1,z14,z2,z4,z15,z5,z6]),(0,[z2,z4,z5,z6,z16,z17,z8]),(0,[z18,z1,z2,z19,z4,z5,z6]),(0,[z1,z20,z2,z4,z5,z6,z8]),(0,[z1,z2,z21,z4,z5,z6,z8]),(0,[z18,z1,z2,z4,z5,z6,z22])],[(0,[z1,z2,z4,z23,z5,z6,z8]),(0,[z1,z2,z4,z5,z24,z6,z8])],[(0,[z25,z1,z2,z4,z5,z6,z8]),(0,[z26,z27,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z28,z8]),(0,[z29,z0,z1,z2,z4,z5,z6]),(1,[z1,z2,z4,z5,z6,z30])],[(0,[z1,z2,z4,z31,z5,z6,z8]),(0,[z1,z32,z2,z4,z5,z6,z8]),(0,[z11,z1,z2,z4,z5,z6,z33]),(0,[z1,z2,z34,z4,z5,z6,z8])],[(0,[z35,z26,z1,z2,z4,z6,z8]),(0,[z11,z1,z13,z2,z4,z5,z6]),(0,[z1,z36,z2,z4,z5,z37,z8]),(0,[z1,z2,z4,z5,z6,z38,z39]),(0,[z1,z2,z4,z40,z5,z6,z8])],[(0,[z41,z1,z2,z4,z5,z6,z8]),(0,[z42,z1,z2,z4,z5,z6,z8]),(0,[z43,z0,z1,z2,z4,z5,z6]),(0,[z11,z1,z14,z2,z4,z5,z6]),(0,[z12,z1,z2,z4,z5,z6,z8]),(1,[z1,z2,z44,z5,z45,z8]),(0,[z1,z46,z2,z4,z5,z6,z8])],[(0,[z25,z1,z27,z4,z5,z6,z8]),(0,[z1,z2,z4,z47,z5,z6,z8]),(0,[z35,z1,z2,z5,z45,z6,z8]),(0,[z1,z2,z4,z5,z6,z48,z8])],[(1,[z1,z2,z4,z49,z5,z6]),(0,[z50,z1,z2,z4,z5,z6,z8]),(0,[z51,z1,z2,z4,z5,z6,z8])]],
   [[(0,[z11,z52,z1,z2,z4,z5,z6]),(0,[z12,z1,z2,z4,z53,z5,z8]),(0,[z1,z2,z4,z5,z6,z54,z8]),(0,[z55,z1,z2,z4,z6,z17,z8])],[(0,[z56,z1,z2,z4,z5,z6,z8]),(0,[z1,z57,z2,z4,z5,z6,z8]),(0,[z58,z1,z2,z4,z5,z6,z8]),(0,[z59,z1,z2,z4,z5,z6,z8]),(0,[z0,z1,z2,z60,z4,z5,z6]),(0,[z61,z1,z2,z4,z5,z6,z8])],[(0,[z62,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z63,z5,z6,z8]),(0,[z64,z1,z2,z4,z65,z5,z8]),(0,[z66,z2,z4,z67,z5,z6,z8]),(0,[z68,z1,z2,z4,z5,z6,z8]),(1,[z69,z2,z4,z5,z6,z8]),(0,[z70,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z71,z8]),(0,[z72,z1,z2,z4,z5,z6,z8])],[(0,[z0,z2,z4,z5,z73,z6,z8]),(0,[z74,z1,z2,z4,z5,z6,z8]),(1,[z75,z2,z4,z5,z6,z8])],[(0,[z26,z2,z4,z65,z5,z6,z8]),(0,[z1,z4,z76,z65,z5,z6,z8]),(0,[z77,z1,z2,z4,z5,z6,z8]),(0,[z11,z1,z2,z4,z5,z78,z6]),(0,[z79,z1,z2,z4,z15,z5,z6]),(0,[z35,z1,z2,z60,z5,z6,z8]),(0,[z1,z2,z5,z6,z80,z81,z8]),(0,[z18,z82,z1,z2,z4,z5,z6]),(1,[z51,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z83,z8])],[(0,[z84,z1,z14,z4,z5,z6,z8]),(0,[z1,z2,z85,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z86,z8]),(1,[z1,z2,z19,z5,z6,z33])],[(0,[z87,z1,z2,z4,z5,z6,z8]),(0,[z0,z1,z2,z4,z5,z6,z88]),(0,[z1,z2,z4,z5,z6,z89,z8]),(0,[z1,z90,z91,z4,z5,z6,z8]),(0,[z1,z2,z19,z4,z5,z92,z6]),(0,[z93,z1,z2,z4,z5,z6,z8]),(1,[z94,z2,z4,z5,z6,z8])],[(0,[z1,z2,z4,z67,z5,z6,z8]),(0,[z95,z1,z2,z4,z5,z6,z96]),(0,[z1,z2,z60,z4,z5,z6,z97]),(0,[z43,z69,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z8,z98]),(1,[z2,z4,z5,z6,z83,z8])]],
   [[(0,[z99,z1,z2,z4,z5,z6,z8]),(0,[z100,z1,z2,z4,z5,z6,z8]),(0,[z101,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z102,z5,z6,z8]),(0,[z51,z2,z4,z5,z6,z8,z103])],[(0,[z25,z1,z104,z4,z5,z6,z8]),(0,[z1,z2,z4,z105,z5,z6,z8]),(0,[z1,z2,z4,z5,z106,z6,z8]),(1,[z1,z90,z4,z107,z6,z8]),(0,[z1,z2,z4,z108,z5,z6,z8]),(0,[z1,z2,z4,z53,z5,z81,z8]),(0,[z1,z2,z4,z5,z22,z8,z103])],[(0,[z25,z0,z1,z2,z4,z5,z6]),(1,[z66,z2,z3,z5,z6,z8]),(0,[z109,z1,z2,z4,z5,z6,z8])],[(1,[z58,z1,z2,z4,z5,z6]),(0,[z10,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z110,z8]),(1,[z1,z36,z4,z5,z37,z8]),(1,[z111,z2,z4,z5,z6,z8])],[(0,[z1,z2,z112,z4,z5,z6,z8]),(0,[z11,z1,z2,z4,z5,z113,z6]),(0,[z114,z1,z2,z4,z5,z6,z8]),(0,[z115,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z116,z8])],[(0,[z1,z2,z4,z117,z5,z6,z8]),(0,[z12,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z118,z8]),(0,[z1,z2,z4,z119,z5,z6,z8])],[(1,[z120,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z121,z6,z8]),(0,[z1,z122,z2,z4,z5,z6,z8]),(0,[z123,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z8,z124]),(0,[z125,z36,z2,z4,z5,z6,z8]),(0,[z1,z36,z4,z5,z37,z6,z8]),(0,[z1,z2,z126,z4,z5,z6,z8]),(0,[z18,z1,z2,z4,z15,z5,z6])],[(0,[z127,z1,z4,z65,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z6,z8]),(0,[z1,z128,z2,z4,z5,z6,z8]),(1,[z2,z129,z4,z5,z6,z8]),(0,[z1,z2,z4,z130,z5,z6,z8])]],
   [[(0,[z1,z2,z4,z5,z131,z6,z8]),(1,[z0,z2,z4,z5,z73,z6]),(0,[z1,z2,z4,z5,z6,z132,z8]),(0,[z1,z2,z4,z5,z6,z133,z8]),(0,[z1,z2,z44,z4,z5,z6,z8])],[(0,[z1,z2,z4,z5,z134,z6,z8]),(0,[z11,z1,z2,z4,z5,z6,z135]),(0,[z1,z90,z4,z107,z5,z6,z8]),(0,[z136,z1,z2,z4,z5,z6,z8]),(1,[z1,z2,z4,z5,z6,z137]),(0,[z52,z1,z2,z60,z4,z6,z8]),(0,[z1,z2,z4,z138,z5,z6,z8]),(0,[z139,z1,z2,z4,z5,z6,z8])],[(0,[z35,z11,z1,z2,z4,z5,z6]),(0,[z11,z1,z2,z4,z140,z5,z6]),(0,[z1,z2,z4,z5,z6,z141,z8]),(0,[z1,z2,z4,z5,z37,z6,z142]),(0,[z143,z1,z2,z4,z5,z6,z8])],[(0,[z1,z2,z4,z5,z6,z8,z8]),(0,[z1,z2,z4,z5,z144,z6,z8]),(0,[z79,z1,z14,z4,z5,z6,z8]),(0,[z1,z145,z2,z4,z5,z6,z8])],[(0,[z146,z1,z2,z4,z5,z6,z8]),(0,[z11,z1,z2,z104,z4,z5,z6]),(0,[z0,z1,z2,z4,z65,z5,z6]),(0,[z77,z0,z1,z2,z4,z5,z6]),(0,[z147,z1,z2,z4,z107,z6,z8]),(1,[z1,z148,z4,z5,z6,z8])],[(0,[z149,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z8,z150]),(0,[z1,z2,z4,z151,z5,z6,z8]),(0,[z1,z2,z152,z4,z5,z6,z8]),(0,[z1,z90,z2,z4,z153,z6,z8]),(0,[z1,z2,z4,z5,z6,z154,z8]),(0,[z35,z1,z2,z4,z155,z6,z8]),(0,[z1,z2,z4,z5,z155,z6,z8]),(1,[z1,z2,z4,z5,z6,z97]),(0,[z1,z2,z4,z5,z6,z156,z8])],[(0,[z0,z1,z2,z4,z5,z78,z6]),(0,[z52,z12,z1,z2,z4,z5,z8]),(0,[z1,z2,z4,z5,z78,z6,z8])],[(0,[z157,z0,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z158,z8]),(0,[z1,z2,z4,z5,z159,z6,z8]),(0,[z1,z2,z4,z5,z6,z8,z160])]],
   [[(0,[z1,z2,z4,z5,z6,z161,z8]),(0,[z1,z2,z4,z162,z5,z6,z8]),(0,[z1,z91,z4,z163,z5,z6,z8]),(0,[z1,z14,z91,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z164,z8]),(0,[z165,z1,z4,z5,z6,z81,z8])],[(0,[z1,z166,z2,z4,z5,z6,z8]),(0,[z11,z1,z2,z4,z5,z92,z6]),(0,[z1,z2,z4,z5,z167,z6,z8]),(0,[z1,z2,z4,z5,z6,z168,z8]),(0,[z1,z2,z4,z5,z169,z6,z8]),(0,[z82,z1,z2,z4,z5,z6,z33])],[(0,[z170,z1,z2,z4,z5,z96,z8]),(0,[z0,z1,z2,z4,z5,z24,z6]),(0,[z1,z2,z4,z5,z6,z171,z8])],[(0,[z127,z1,z2,z4,z5,z6,z8]),(0,[z35,z172,z1,z2,z4,z6,z8]),(1,[z11,z2,z4,z5,z6,z135]),(0,[z173,z1,z2,z4,z5,z6,z8]),(0,[z1,z90,z36,z4,z5,z6,z8]),(1,[z1,z2,z4,z5,z6,z174]),(0,[z82,z1,z14,z2,z4,z5,z6]),(0,[z79,z1,z2,z4,z5,z6,z39]),(0,[z175,z1,z2,z4,z5,z6,z17]),(1,[z176,z1,z2,z5,z6,z38]),(0,[z2,z4,z5,z6,z177,z81,z8])],[(0,[z1,z2,z178,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z179,z6,z8]),(1,[z1,z2,z4,z23,z5,z8]),(0,[z170,z66,z2,z4,z5,z6,z8]),(0,[z0,z1,z2,z4,z5,z6,z180]),(0,[z11,z1,z2,z181,z4,z5,z6]),(0,[z1,z2,z4,z182,z5,z6,z8]),(1,[z183,z1,z2,z4,z5,z6])],[(0,[z11,z26,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z184,z5,z6,z8]),(0,[z1,z2,z185,z4,z5,z6,z8]),(0,[z186,z1,z2,z4,z5,z6,z8]),(1,[z1,z4,z5,z187,z6,z8]),(0,[z1,z2,z4,z5,z6,z188,z8])],[(0,[z189,z1,z2,z4,z5,z6,z8]),(0,[z1,z190,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z191,z8])],[(0,[z192,z1,z91,z4,z5,z6,z8]),(0,[z193,z1,z2,z4,z5,z6,z8]),(0,[z11,z43,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z194,z6,z8]),(0,[z1,z2,z4,z5,z6,z8,z195]),(0,[z1,z2,z4,z196,z5,z6,z8]),(0,[z1,z197,z2,z4,z5,z6,z8])]],
   [[(0,[z2,z4,z65,z5,z6,z96,z8]),(0,[z0,z1,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z198,z5,z6,z8]),(0,[z199,z1,z2,z4,z5,z6,z8]),(0,[z200,z1,z2,z4,z5,z6,z8])],[(0,[z201,z1,z2,z4,z5,z6,z8]),(0,[z58,z1,z2,z4,z5,z202,z6]),(0,[z1,z2,z4,z5,z203,z6,z8]),(1,[z12,z1,z4,z5,z204,z8])],[(0,[z1,z2,z4,z5,z205,z6,z8]),(0,[z206,z1,z2,z4,z65,z5,z6]),(0,[z11,z170,z1,z2,z4,z5,z6]),(0,[z11,z1,z2,z4,z5,z6,z17]),(0,[z1,z2,z181,z4,z5,z6,z8]),(0,[z35,z52,z1,z2,z4,z6,z8]),(0,[z43,z1,z2,z5,z6,z17,z8]),(0,[z52,z1,z2,z4,z5,z78,z8])],[(0,[z66,z2,z4,z5,z6,z135,z8]),(0,[z207,z11,z1,z2,z4,z5,z6]),(0,[z11,z1,z36,z2,z4,z5,z6]),(0,[z84,z1,z2,z140,z5,z6,z8]),(0,[z1,z2,z4,z5,z208,z6,z8]),(0,[z94,z2,z4,z5,z6,z81,z8]),(0,[z1,z2,z4,z5,z6,z8,z209]),(0,[z1,z2,z210,z4,z5,z6,z8])],[(0,[z211,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z212,z4,z5,z6,z8]),(0,[z157,z1,z2,z4,z5,z6,z8]),(0,[z213,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z22,z33]),(0,[z1,z2,z4,z5,z214,z6,z8]),(0,[z1,z2,z4,z6,z88,z8,z160])],[(0,[z0,z1,z2,z4,z163,z5,z6]),(0,[z1,z14,z2,z4,z5,z6,z22]),(0,[z1,z2,z215,z4,z5,z6,z8]),(0,[z18,z1,z2,z4,z5,z6,z39]),(1,[z1,z2,z4,z5,z6,z216]),(0,[z217,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z177,z8]),(0,[z1,z2,z4,z5,z6,z218,z8])],[(0,[z0,z1,z2,z104,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z219,z8]),(0,[z1,z2,z4,z5,z6,z220,z8]),(0,[z1,z2,z4,z221,z5,z6,z8]),(0,[z170,z1,z2,z4,z5,z73,z8]),(0,[z222,z1,z2,z4,z5,z6,z8]),(0,[z147,z1,z2,z4,z5,z6,z8]),(0,[z1,z4,z5,z6,z188,z81,z8]),(0,[z1,z2,z4,z5,z92,z6,z103])],[(0,[z25,z2,z104,z4,z5,z6,z8]),(0,[z1,z223,z2,z4,z5,z6,z8]),(0,[z1,z13,z2,z91,z5,z6,z8]),(0,[z12,z1,z2,z4,z5,z204,z8])]],
   [[(0,[z1,z2,z4,z5,z6,z224,z8]),(0,[z26,z0,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z135,z8]),(0,[z1,z2,z4,z5,z6,z225,z8]),(0,[z1,z2,z91,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z226,z8])],[(0,[z11,z1,z2,z4,z5,z6,z227]),(0,[z228,z1,z2,z4,z5,z6,z8]),(0,[z176,z1,z2,z4,z5,z6,z33]),(0,[z229,z1,z2,z4,z5,z6,z8])],[(0,[z230,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z231,z4,z5,z6,z8]),(0,[z0,z1,z2,z4,z232,z5,z6]),(0,[z1,z2,z4,z5,z6,z233,z8]),(0,[z2,z4,z5,z234,z153,z6,z8]),(0,[z235,z1,z2,z4,z5,z6,z8]),(0,[z176,z236,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z92,z8,z103])],[(0,[z1,z2,z4,z5,z6,z180,z8]),(0,[z176,z1,z14,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z237,z33])],[(0,[z1,z2,z238,z4,z5,z6,z8]),(0,[z239,z1,z2,z4,z5,z6,z8]),(0,[z1,z240,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z241,z6,z8]),(0,[z242,z1,z2,z4,z5,z6,z8]),(1,[z1,z2,z4,z5,z6,z243])],[(0,[z1,z2,z4,z5,z244,z6,z8]),(0,[z157,z2,z3,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z245,z6,z8]),(0,[z246,z1,z2,z4,z5,z6,z8]),(0,[z247,z1,z2,z4,z5,z6,z8])],[(0,[z1,z2,z4,z248,z5,z6,z8])],[(0,[z249,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z250,z8]),(0,[z43,z1,z2,z4,z5,z45,z8]),(0,[z1,z251,z2,z4,z5,z6,z8])]],
   [[(0,[z252,z1,z2,z4,z5,z6,z8]),(0,[z253,z1,z2,z4,z5,z6,z8]),(0,[z66,z1,z2,z3,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z8,z254]),(0,[z255,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z92,z6,z39])],[(0,[z201,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z256,z8]),(0,[z1,z2,z257,z4,z5,z6,z8]),(0,[z1,z2,z4,z258,z5,z6,z8])],[(0,[z259,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z88,z237]),(0,[z1,z2,z4,z5,z6,z16,z8]),(0,[z1,z2,z4,z260,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z261,z8]),(0,[z1,z2,z262,z4,z5,z6,z8])],[(0,[z1,z2,z4,z5,z6,z8,z263]),(0,[z1,z2,z4,z5,z264,z6,z8])],[(1,[z1,z2,z4,z265,z6,z8]),(0,[z157,z0,z1,z2,z4,z5,z6]),(0,[z211,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z17]),(0,[z11,z1,z2,z4,z5,z153,z6]),(0,[z11,z2,z4,z5,z6,z135,z8]),(0,[z266,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z267,z5,z6,z8]),(0,[z35,z43,z1,z2,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z268,z17]),(0,[z1,z2,z4,z5,z6,z269,z8])],[(0,[z270,z1,z2,z4,z5,z6,z8]),(0,[z26,z1,z2,z4,z5,z6,z8]),(0,[z26,z2,z4,z5,z73,z6,z8]),(0,[z0,z1,z2,z4,z5,z6,z22]),(0,[z271,z1,z2,z4,z5,z6,z8]),(1,[z2,z4,z5,z6,z16,z8]),(0,[z1,z2,z4,z5,z272,z6,z8])],[(0,[z147,z0,z1,z2,z4,z5,z6]),(1,[z236,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z273,z5,z6,z8])],[(0,[z26,z2,z4,z5,z202,z6,z8]),(0,[z11,z157,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z274,z5,z6,z8]),(0,[z1,z2,z275,z4,z5,z6,z8]),(0,[z82,z1,z2,z4,z5,z92,z6]),(0,[z1,z2,z276,z4,z5,z6,z8])]],
   [[(0,[z1,z27,z2,z4,z5,z6,z277]),(0,[z0,z1,z2,z4,z5,z73,z6]),(0,[z0,z1,z2,z44,z4,z5,z6]),(0,[z278,z1,z2,z4,z5,z6,z8])],[(0,[z192,z27,z2,z4,z5,z6,z8]),(0,[z172,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z279,z8]),(0,[z1,z2,z4,z5,z280,z6,z8]),(0,[z1,z2,z4,z5,z6,z204,z8]),(0,[z1,z2,z281,z4,z5,z6,z8]),(0,[z82,z1,z2,z4,z15,z6,z8])],[(1,[z84,z1,z163,z5,z6,z8])],[(0,[z1,z2,z4,z5,z6,z282,z8]),(0,[z1,z2,z4,z5,z283,z6,z8]),(0,[z284,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z285,z8]),(0,[z1,z2,z4,z5,z6,z286,z8])],[(0,[z1,z2,z4,z5,z287,z6,z8]),(0,[z11,z172,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z8,z288]),(0,[z289,z1,z2,z4,z5,z153,z6]),(0,[z1,z2,z4,z5,z6,z8,z137]),(0,[z43,z1,z2,z4,z5,z6,z195])],[(0,[z290,z157,z2,z4,z5,z6,z8]),(0,[z291,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z6,z156,z17,z8])],[(0,[z292,z1,z2,z4,z5,z6,z8]),(0,[z100,z1,z2,z4,z65,z6,z8]),(0,[z1,z2,z4,z5,z6,z22,z38])],[(0,[z11,z1,z2,z91,z4,z5,z6]),(0,[z1,z91,z4,z5,z6,z237,z8]),(1,[z1,z2,z4,z5,z6,z142]),(0,[z52,z1,z293,z4,z5,z6,z8]),(0,[z1,z294,z2,z4,z5,z6,z8])]],
   [[(0,[z2,z4,z5,z73,z6,z135,z8]),(0,[z295,z1,z2,z5,z153,z6,z8]),(0,[z1,z2,z140,z5,z155,z6,z8]),(0,[z1,z2,z4,z5,z6,z8,z97]),(1,[z1,z2,z4,z5,z6,z268]),(0,[z183,z1,z2,z4,z5,z6,z8]),(0,[z296,z1,z2,z4,z5,z6,z8])],[(0,[z1,z2,z297,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z8,z298]),(0,[z52,z1,z36,z2,z4,z5,z8]),(0,[z291,z1,z4,z5,z6,z17,z8]),(0,[z1,z2,z4,z5,z6,z299,z8])],[(0,[z1,z27,z2,z4,z5,z6,z300]),(0,[z1,z2,z4,z5,z301,z6,z8]),(0,[z1,z2,z4,z15,z5,z92,z6])],[(0,[z1,z2,z4,z5,z6,z302,z8]),(0,[z303,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z304,z8]),(0,[z1,z2,z305,z4,z5,z6,z8]),(0,[z1,z2,z4,z15,z6,z8,z160])],[(0,[z1,z2,z4,z5,z6,z306,z8]),(0,[z1,z2,z4,z5,z73,z6,z307]),(0,[z1,z2,z4,z5,z6,z8,z308])],[(0,[z26,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z37,z6]),(0,[z147,z1,z4,z5,z153,z6,z8]),(0,[z1,z2,z4,z309,z5,z6,z8]),(0,[z1,z2,z60,z4,z78,z6,z8]),(0,[z1,z2,z19,z4,z5,z6,z38]),(1,[z1,z4,z5,z6,z188,z8]),(0,[z1,z2,z4,z5,z6,z88,z8])],[(0,[z2,z104,z4,z65,z5,z6,z8]),(0,[z192,z66,z2,z4,z5,z6,z8]),(0,[z11,z1,z2,z4,z5,z6,z103]),(0,[z36,z2,z129,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z8,z174]),(0,[z1,z2,z4,z5,z310,z6,z8]),(0,[z311,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z312,z8])],[(1,[z1,z2,z4,z5,z6,z307]),(0,[z84,z1,z13,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z313,z6,z8]),(0,[z1,z2,z4,z5,z6,z38,z237]),(0,[z1,z2,z4,z140,z5,z6,z8]),(0,[z176,z1,z2,z4,z5,z92,z6])]],
   [[(0,[z2,z4,z65,z67,z5,z6,z8]),(0,[z1,z14,z2,z4,z5,z6,z103]),(0,[z1,z2,z4,z5,z6,z314,z8]),(0,[z1,z2,z4,z5,z6,z103,z160])],[(0,[z172,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z315,z5,z6,z8]),(0,[z1,z4,z5,z153,z6,z204,z8]),(0,[z1,z2,z4,z5,z316,z6,z8])],[(0,[z317,z1,z2,z4,z5,z6,z8]),(0,[z12,z147,z1,z4,z5,z6,z8]),(0,[z318,z1,z2,z4,z5,z6,z8])],[(0,[z0,z1,z2,z4,z15,z5,z6]),(0,[z1,z2,z319,z4,z5,z6,z8]),(0,[z320,z1,z2,z4,z5,z6,z8]),(0,[z321,z1,z2,z4,z5,z6,z8]),(0,[z1,z148,z2,z4,z5,z6,z8]),(0,[z18,z1,z2,z4,z5,z22,z8])],[(1,[z26,z0,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z8,z322]),(0,[z11,z1,z2,z4,z5,z6,z96]),(0,[z323,z1,z2,z4,z5,z6,z8])],[(0,[z11,z1,z2,z4,z53,z5,z6]),(0,[z324,z1,z2,z4,z5,z6,z8])],[(0,[z1,z2,z325,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z326,z8]),(0,[z1,z2,z4,z5,z6,z80,z8]),(1,[z82,z1,z2,z4,z6,z88])],[(0,[z27,z2,z104,z4,z5,z6,z8]),(0,[z1,z2,z60,z140,z5,z6,z8]),(0,[z1,z2,z4,z5,z327,z6,z8]),(0,[z2,z4,z5,z6,z328,z8,z160]),(1,[z1,z2,z4,z5,z92,z103])]],
   [[(1,[z192,z27,z4,z5,z6,z8]),(0,[z1,z329,z2,z4,z5,z6,z8]),(0,[z0,z1,z2,z4,z5,z6,z33]),(0,[z11,z1,z2,z4,z5,z6,z39]),(0,[z84,z1,z2,z163,z5,z6,z8]),(0,[z1,z2,z4,z5,z330,z6,z8]),(0,[z1,z2,z4,z248,z163,z5,z6]),(1,[z1,z2,z60,z140,z6,z8]),(0,[z94,z1,z2,z4,z5,z6,z8])],[(0,[z26,z25,z2,z4,z5,z6,z8]),(0,[z157,z2,z104,z4,z5,z6,z8]),(0,[z1,z2,z331,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z332,z8]),(0,[z0,z1,z13,z2,z4,z5,z6]),(0,[z1,z2,z4,z53,z78,z6,z8])],[(0,[z0,z1,z14,z2,z4,z5,z6]),(0,[z1,z14,z2,z4,z5,z6,z39]),(0,[z1,z2,z44,z4,z5,z45,z8]),(0,[z333,z1,z2,z4,z5,z6,z8]),(0,[z18,z1,z2,z4,z5,z92,z8])],[(0,[z1,z2,z4,z5,z6,z334,z8]),(0,[z335,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z336,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z337,z6,z8]),(1,[z1,z4,z5,z6,z338,z8])],[(0,[z339,z1,z2,z4,z5,z6,z8]),(0,[z35,z1,z13,z2,z5,z6,z8]),(0,[z79,z1,z2,z4,z5,z6,z103]),(0,[z1,z4,z5,z6,z340,z17,z8]),(0,[z1,z2,z4,z5,z6,z8,z341])],[(0,[z1,z2,z4,z5,z342,z6,z8]),(0,[z1,z2,z4,z5,z6,z8,z343]),(0,[z1,z344,z2,z4,z5,z6,z8]),(0,[z345,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z346,z5,z6,z8]),(1,[z18,z1,z2,z4,z5,z22])],[(0,[z1,z2,z4,z5,z6,z347,z8]),(0,[z1,z2,z4,z5,z6,z348,z8]),(0,[z1,z2,z4,z5,z6,z349,z8]),(1,[z0,z2,z4,z5,z6,z227]),(0,[z11,z84,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z113,z6,z8]),(0,[z1,z36,z2,z4,z5,z6,z8]),(0,[z1,z4,z5,z37,z6,z204,z8]),(0,[z1,z2,z4,z5,z6,z350,z8])],[(0,[z1,z351,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z352,z5,z6,z8])]],
   [[(0,[z11,z1,z2,z4,z5,z6,z38]),(0,[z84,z1,z2,z4,z5,z6,z132]),(0,[z1,z353,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z354,z5,z6,z8])],[(0,[z1,z2,z4,z265,z5,z6,z8]),(0,[z147,z1,z90,z4,z5,z6,z8]),(0,[z1,z36,z2,z4,z53,z5,z8]),(0,[z1,z2,z4,z5,z355,z6,z8]),(1,[z1,z2,z4,z15,z6,z160])],[(0,[z356,z1,z2,z4,z5,z6,z8]),(0,[z26,z1,z2,z4,z67,z6,z8]),(0,[z170,z0,z1,z2,z4,z5,z6]),(0,[z125,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z38,z8]),(0,[z1,z2,z4,z5,z6,z357,z8])],[(0,[z1,z2,z358,z4,z5,z6,z8]),(0,[z11,z79,z1,z2,z4,z5,z6]),(0,[z359,z1,z2,z4,z5,z6,z8]),(1,[z1,z2,z4,z5,z6,z360])],[(0,[z361,z1,z2,z4,z5,z6,z8]),(0,[z170,z2,z4,z65,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z362,z8]),(0,[z363,z11,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z8,z364]),(0,[z52,z1,z2,z4,z5,z6,z98])],[(0,[z1,z2,z4,z5,z365,z6,z8]),(1,[z1,z2,z4,z5,z6,z366]),(0,[z1,z2,z4,z5,z6,z367,z8]),(0,[z1,z2,z4,z53,z5,z78,z8])],[(0,[z1,z2,z368,z4,z5,z6,z8]),(0,[z18,z1,z2,z4,z5,z6,z103])],[(0,[z25,z2,z4,z67,z5,z6,z8]),(0,[z1,z2,z4,z5,z369,z6,z8]),(0,[z1,z91,z4,z5,z37,z6,z8]),(0,[z1,z2,z4,z5,z6,z370,z8])]],
   [[(1,[z100,z1,z2,z4,z6,z8]),(0,[z1,z2,z4,z5,z6,z8,z371]),(0,[z1,z13,z91,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z372,z8]),(0,[z1,z2,z4,z5,z6,z8,z33])],[(0,[z1,z2,z4,z5,z373,z6,z8]),(0,[z157,z2,z4,z5,z6,z96,z8]),(0,[z1,z374,z2,z4,z5,z6,z8])],[(0,[z25,z1,z91,z4,z5,z6,z8]),(0,[z1,z2,z375,z4,z5,z6,z8]),(0,[z0,z1,z2,z4,z5,z6,z39]),(0,[z1,z2,z4,z5,z6,z376,z8]),(0,[z84,z213,z2,z4,z5,z6,z8]),(0,[z84,z1,z4,z163,z5,z6,z8]),(0,[z43,z1,z2,z140,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z377,z8])],[(0,[z2,z4,z67,z5,z73,z6,z8]),(0,[z1,z2,z4,z5,z6,z378,z8]),(0,[z379,z1,z2,z4,z5,z6,z8])],[(0,[z290,z1,z2,z3,z5,z6,z8]),(1,[z1,z2,z4,z5,z380,z6]),(0,[z1,z2,z4,z5,z6,z8,z381]),(0,[z1,z2,z4,z5,z382,z6,z8]),(0,[z1,z2,z4,z383,z5,z6,z8]),(0,[z1,z2,z4,z5,z384,z6,z8])],[(0,[z2,z4,z67,z5,z202,z6,z8]),(0,[z1,z2,z4,z5,z6,z33,z103])],[(0,[z1,z385,z2,z4,z5,z6,z8]),(1,[z157,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z135]),(0,[z386,z11,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z387,z5,z6,z8]),(0,[z84,z1,z4,z5,z37,z6,z8]),(0,[z1,z388,z2,z4,z5,z6,z8]),(0,[z389,z1,z2,z4,z5,z6,z8]),(1,[z1,z2,z4,z53,z78,z8]),(0,[z82,z1,z2,z4,z6,z88,z8])],[(0,[z1,z27,z2,z4,z5,z6,z8]),(0,[z11,z1,z27,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z140,z5,z6]),(0,[z1,z2,z4,z15,z5,z6,z33]),(0,[z1,z2,z4,z5,z6,z390,z8])]],
   [[(0,[z1,z2,z4,z5,z5,z6,z8]),(0,[z0,z2,z4,z67,z5,z6,z8]),(0,[z391,z1,z2,z4,z5,z6,z8]),(0,[z1,z36,z2,z4,z5,z6,z30]),(0,[z35,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z45,z6,z8]),(0,[z1,z2,z4,z5,z392,z6,z8]),(0,[z52,z1,z2,z4,z5,z6,z8]),(0,[z1,z393,z2,z4,z5,z6,z8])],[(0,[z1,z2,z4,z5,z6,z8,z394]),(0,[z2,z4,z65,z5,z6,z135,z8]),(1,[z1,z2,z4,z5,z6,z28]),(0,[z95,z1,z2,z4,z5,z6,z8]),(1,[z147,z1,z4,z153,z6,z8]),(1,[z43,z1,z2,z5,z17,z8]),(0,[z1,z2,z4,z5,z6,z395,z8])],[(0,[z0,z1,z2,z4,z5,z6,z38]),(0,[z1,z2,z4,z396,z5,z6,z8]),(0,[z1,z2,z4,z5,z397,z153,z8]),(0,[z1,z2,z4,z5,z398,z6,z8]),(0,[z399,z1,z2,z4,z5,z6,z8])],[(0,[z11,z1,z2,z4,z5,z6,z204]),(0,[z35,z84,z1,z2,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z400,z8]),(0,[z1,z2,z4,z5,z6,z401,z8]),(1,[z2,z4,z5,z6,z177,z8])],[(0,[z402,z1,z2,z4,z5,z6,z8]),(0,[z403,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z19,z5,z6,z8,z33])],[(0,[z84,z374,z2,z4,z5,z6,z8]),(1,[z1,z13,z91,z5,z6,z8]),(0,[z1,z13,z2,z140,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z404,z8]),(0,[z1,z2,z405,z4,z5,z6,z8]),(0,[z75,z1,z2,z4,z5,z6,z8])],[(0,[z406,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z23,z65,z5,z8]),(0,[z1,z2,z4,z407,z5,z6,z8]),(0,[z408,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z366,z8]),(0,[z0,z1,z2,z4,z5,z92,z6]),(0,[z409,z1,z2,z4,z5,z6,z8]),(0,[z410,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z338,z8]),(1,[z1,z2,z4,z5,z6,z48])],[(0,[z363,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z33,z39]),(0,[z1,z411,z2,z4,z5,z6,z8]),(0,[z52,z1,z2,z4,z53,z6,z8]),(0,[z183,z1,z2,z4,z5,z6,z81])]],
   [[(0,[z1,z412,z2,z4,z5,z6,z8]),(0,[z18,z11,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z8,z413]),(0,[z1,z414,z2,z4,z5,z6,z8])],[(1,[z206,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z415,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z416,z8]),(0,[z26,z1,z2,z4,z202,z6,z8]),(0,[z417,z1,z2,z4,z5,z6,z8]),(1,[z247,z2,z4,z5,z6,z8])],[(0,[z11,z192,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z8,z307]),(1,[z289,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z418,z8])],[(0,[z1,z2,z4,z5,z6,z360,z8]),(0,[z289,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z419,z8])],[(0,[z192,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z420,z5,z6,z8]),(0,[z84,z1,z2,z4,z5,z6,z421]),(0,[z1,z2,z4,z163,z5,z6,z8]),(0,[z1,z2,z422,z4,z5,z6,z8]),(0,[z1,z423,z2,z4,z5,z6,z8])],[(0,[z0,z1,z2,z4,z424,z5,z6]),(0,[z1,z2,z4,z5,z6,z425,z8]),(0,[z1,z36,z4,z5,z153,z6,z8]),(0,[z52,z1,z2,z4,z6,z81,z8]),(0,[z1,z2,z4,z5,z6,z81,z8]),(0,[z1,z2,z4,z5,z6,z426,z8])],[(1,[z26,z2,z4,z202,z6,z8]),(0,[z1,z2,z4,z107,z5,z6,z8]),(0,[z12,z1,z4,z5,z6,z204,z8]),(0,[z1,z427,z4,z140,z5,z6,z8]),(0,[z43,z247,z2,z4,z5,z6,z8]),(0,[z82,z1,z2,z4,z5,z6,z38]),(0,[z428,z1,z2,z4,z5,z6,z8])],[(0,[z2,z104,z4,z5,z73,z6,z8]),(0,[z11,z1,z2,z4,z107,z5,z6]),(0,[z1,z2,z4,z5,z6,z429,z8])]],
   [[(0,[z192,z1,z27,z4,z5,z6,z8]),(0,[z430,z1,z2,z4,z5,z6,z8]),(0,[z0,z1,z36,z2,z4,z5,z6]),(0,[z35,z0,z1,z2,z4,z5,z6]),(0,[z52,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z431,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z432,z8]),(1,[z175,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z433,z5,z6,z8])],[(0,[z386,z1,z2,z4,z5,z6,z8]),(0,[z207,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z434,z5,z6,z8]),(0,[z1,z2,z4,z5,z435,z6,z8]),(0,[z82,z79,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z436,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z437,z8])],[(0,[z84,z192,z1,z4,z5,z6,z8]),(0,[z0,z1,z32,z2,z4,z5,z6]),(1,[z1,z2,z4,z5,z106,z6]),(0,[z1,z438,z2,z4,z5,z6,z8])],[(1,[z1,z2,z4,z5,z6,z439]),(0,[z157,z170,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z92,z6,z237]),(0,[z1,z2,z60,z4,z5,z6,z440])],[(0,[z441,z1,z2,z4,z5,z6,z8]),(0,[z442,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z443,z6,z8])],[(0,[z1,z2,z4,z5,z6,z444,z8]),(0,[z445,z1,z2,z4,z5,z6,z8]),(0,[z446,z1,z2,z4,z5,z6,z8]),(0,[z1,z4,z107,z5,z37,z6,z8]),(0,[z1,z4,z5,z6,z237,z8,z39])],[(1,[z172,z2,z4,z67,z6,z8]),(0,[z0,z1,z2,z4,z5,z6,z227]),(0,[z447,z1,z2,z4,z5,z6,z8]),(0,[z448,z1,z2,z4,z5,z6,z8])],[(0,[z66,z1,z2,z65,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z449,z8]),(0,[z1,z2,z4,z5,z6,z450,z8])]],
   [[(1,[z1,z2,z4,z5,z6,z300]),(0,[z303,z2,z4,z5,z153,z6,z8]),(0,[z1,z2,z4,z5,z397,z6,z8]),(0,[z1,z36,z2,z4,z5,z204,z8]),(0,[z1,z2,z4,z5,z6,z328,z8])],[(0,[z451,z1,z2,z4,z5,z6,z8]),(0,[z1,z452,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z15,z5,z6,z38])],[(0,[z1,z2,z178,z104,z4,z5,z6]),(0,[z120,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z453,z6,z8]),(0,[z43,z170,z1,z2,z4,z5,z8]),(0,[z454,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z234,z6,z8]),(0,[z1,z2,z4,z5,z6,z8,z455])],[(0,[z192,z1,z104,z4,z5,z6,z8]),(0,[z1,z2,z4,z456,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z457,z8]),(1,[z2,z4,z5,z6,z328,z8]),(0,[z1,z2,z4,z5,z6,z458,z8])],[(0,[z192,z0,z1,z2,z4,z5,z6]),(0,[z459,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z460,z8]),(0,[z1,z2,z4,z461,z5,z6,z8]),(0,[z1,z2,z462,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z463,z6,z8]),(0,[z1,z2,z4,z140,z5,z6,z216]),(1,[z452,z2,z4,z5,z6,z8])],[(1,[z2,z4,z5,z234,z6,z8]),(1,[z1,z2,z5,z241,z6,z8])],[(0,[z192,z2,z4,z65,z5,z6,z8]),(0,[z1,z2,z4,z49,z5,z6,z8]),(0,[z1,z2,z4,z464,z5,z6,z8]),(0,[z1,z465,z2,z4,z5,z6,z8]),(0,[z176,z1,z2,z4,z5,z6,z38])],[(0,[z27,z2,z4,z67,z5,z6,z8]),(0,[z466,z1,z2,z4,z5,z6,z8]),(0,[z1,z467,z2,z4,z5,z6,z8]),(1,[z1,z2,z4,z5,z397,z8]),(0,[z1,z2,z60,z4,z155,z6,z8]),(0,[z468,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z469,z6,z8]),(0,[z1,z2,z4,z5,z6,z470,z8])]],
   [[(0,[z157,z192,z2,z4,z5,z6,z8]),(0,[z471,z1,z2,z4,z5,z6,z8]),(0,[z472,z1,z2,z4,z5,z6,z8]),(0,[z473,z1,z2,z4,z5,z6,z8]),(0,[z474,z1,z2,z4,z5,z6,z8])],[(0,[z157,z2,z4,z67,z5,z6,z8]),(0,[z0,z1,z2,z4,z5,z153,z6]),(0,[z84,z1,z4,z5,z6,z237,z8]),(0,[z1,z36,z2,z4,z5,z6,z174]),(1,[z1,z2,z4,z5,z6,z440]),(1,[z1,z2,z4,z5,z6,z475]),(0,[z1,z476,z2,z4,z5,z6,z8]),(0,[z477,z1,z2,z4,z5,z6,z8])],[(0,[z1,z2,z4,z5,z6,z478,z8]),(0,[z1,z2,z4,z5,z6,z479,z8]),(0,[z1,z2,z4,z5,z6,z480,z8])],[(0,[z1,z2,z4,z5,z6,z481,z8]),(0,[z1,z2,z4,z5,z6,z482,z8]),(0,[z1,z2,z4,z5,z6,z483,z8])],[(0,[z1,z2,z4,z5,z6,z8,z484]),(0,[z1,z2,z4,z5,z6,z485,z8]),(0,[z11,z1,z2,z4,z5,z45,z6]),(0,[z1,z90,z2,z4,z107,z6,z8]),(0,[z1,z486,z2,z4,z5,z6,z8])],[(0,[z64,z1,z2,z4,z5,z6,z8]),(0,[z170,z1,z2,z4,z5,z6,z8]),(0,[z170,z2,z4,z5,z73,z6,z8]),(0,[z1,z2,z4,z487,z5,z6,z8]),(0,[z488,z1,z2,z4,z5,z6,z8]),(0,[z82,z1,z2,z4,z5,z6,z160])],[(0,[z2,z3,z4,z5,z73,z6,z8]),(0,[z1,z2,z489,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z8,z227]),(0,[z1,z2,z4,z5,z92,z6,z8])],[(0,[z1,z2,z4,z5,z490,z6,z8]),(1,[z1,z2,z4,z5,z6,z491]),(0,[z1,z2,z4,z5,z106,z153,z6]),(0,[z1,z2,z4,z5,z6,z492,z8])]],
   [[(0,[z66,z0,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z493,z6,z8]),(0,[z1,z2,z4,z5,z494,z6,z8])],[(0,[z1,z2,z4,z5,z495,z6,z8]),(0,[z1,z2,z4,z496,z5,z6,z8])],[(1,[z11,z1,z2,z4,z5,z6]),(0,[z497,z11,z1,z2,z4,z5,z6]),(1,[z1,z2,z4,z5,z6,z132])],[(0,[z1,z2,z4,z498,z5,z6,z8]),(0,[z1,z2,z5,z241,z153,z6,z8]),(1,[z499,z1,z2,z4,z5,z8]),(0,[z1,z2,z4,z5,z6,z160,z39]),(0,[z1,z2,z140,z5,z45,z6,z8]),(0,[z1,z2,z4,z500,z5,z6,z8])],[(0,[z0,z1,z2,z91,z4,z5,z6]),(0,[z52,z1,z148,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z22,z8])],[(0,[z1,z2,z4,z5,z501,z6,z8]),(0,[z502,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z503,z6,z8]),(1,[z1,z427,z4,z5,z6,z8]),(1,[z1,z2,z4,z6,z156,z8])],[(0,[z11,z1,z90,z2,z4,z5,z6]),(1,[z295,z1,z2,z5,z6,z8])],[(0,[z1,z2,z4,z49,z65,z5,z6]),(0,[z1,z2,z504,z4,z5,z6,z8]),(0,[z79,z1,z4,z5,z6,z237,z8]),(0,[z1,z2,z293,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z243,z8]),(0,[z1,z2,z4,z5,z6,z22,z88])]],
   [[(1,[z0,z2,z4,z67,z5,z6]),(0,[z1,z2,z4,z5,z6,z28,z96]),(0,[z471,z0,z1,z2,z4,z5,z6]),(0,[z1,z20,z4,z5,z6,z8,z33]),(0,[z1,z2,z4,z5,z6,z22,z160])],[(0,[z1,z2,z4,z5,z505,z6,z8]),(0,[z147,z1,z2,z4,z5,z6,z360]),(1,[z1,z2,z4,z5,z6,z98])],[(0,[z1,z2,z4,z232,z5,z6,z8]),(0,[z1,z13,z2,z163,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z8,z506]),(0,[z1,z2,z4,z507,z5,z6,z8])],[(0,[z26,z1,z2,z60,z4,z6,z8]),(0,[z0,z1,z2,z4,z5,z6,z103]),(0,[z11,z11,z1,z2,z4,z5,z6]),(0,[z11,z1,z2,z4,z5,z6,z237]),(0,[z1,z2,z4,z5,z6,z237,z8]),(0,[z1,z2,z4,z5,z6,z508,z8]),(0,[z1,z2,z4,z5,z509,z6,z8]),(0,[z1,z2,z19,z4,z5,z6,z8])],[(0,[z11,z1,z2,z4,z5,z155,z6]),(1,[z213,z2,z4,z5,z6,z8]),(0,[z510,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z511,z4,z5,z6,z8]),(0,[z512,z1,z2,z4,z5,z6,z8])],[(0,[z66,z1,z2,z4,z5,z6,z8]),(0,[z11,z66,z1,z2,z4,z5,z6]),(0,[z147,z1,z2,z4,z153,z6,z8])],[(0,[z1,z2,z4,z5,z6,z513,z8]),(0,[z1,z90,z2,z4,z5,z6,z8]),(0,[z389,z2,z60,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z514,z8]),(0,[z1,z2,z19,z4,z5,z6,z88]),(0,[z1,z2,z4,z515,z5,z6,z8])],[(0,[z516,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z237,z160]),(0,[z1,z2,z4,z5,z6,z517,z8]),(0,[z1,z2,z19,z4,z5,z6,z160]),(0,[z75,z2,z4,z5,z6,z8,z160])]],
   [[(0,[z2,z3,z4,z65,z5,z6,z8])],[(0,[z25,z192,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z518,z5,z6,z8]),(0,[z1,z2,z4,z519,z5,z6,z8]),(0,[z26,z157,z2,z4,z5,z6,z8]),(0,[z172,z1,z2,z4,z67,z6,z8]),(0,[z0,z1,z2,z4,z5,z6,z96]),(0,[z11,z0,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z520,z8]),(0,[z1,z2,z4,z521,z5,z6,z8]),(0,[z1,z2,z4,z5,z522,z6,z8])],[(0,[z1,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z73,z6,z8]),(0,[z1,z2,z523,z4,z5,z6,z8]),(0,[z0,z1,z2,z4,z53,z5,z6]),(0,[z1,z2,z4,z5,z6,z524,z8]),(0,[z1,z2,z4,z5,z525,z6,z8]),(0,[z43,z1,z2,z4,z5,z17,z8])],[(0,[z290,z66,z2,z4,z5,z6,z8]),(0,[z11,z1,z2,z3,z4,z5,z6]),(1,[z95,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z526,z6,z8])],[(0,[z527,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z88,z39]),(0,[z55,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z528,z8])],[(0,[z1,z2,z4,z529,z5,z6,z8]),(0,[z497,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z8,z530]),(0,[z11,z1,z240,z2,z4,z5,z6]),(0,[z1,z14,z4,z5,z6,z8,z39]),(0,[z1,z2,z4,z531,z5,z6,z8])],[(0,[z66,z2,z3,z4,z5,z6,z8]),(0,[z26,z172,z2,z4,z5,z6,z8]),(1,[z125,z2,z4,z5,z6,z8]),(0,[z1,z2,z60,z4,z140,z6,z8]),(0,[z165,z1,z2,z4,z5,z6,z8])],[(0,[z1,z2,z532,z4,z5,z6,z8]),(1,[z374,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z533,z6,z8]),(0,[z176,z1,z2,z5,z6,z38,z8]),(1,[z1,z2,z5,z6,z80,z8])]],
   [[(0,[z1,z534,z2,z4,z5,z6,z8]),(0,[z12,z1,z91,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z535,z6,z8]),(0,[z536,z1,z2,z4,z5,z6,z8])],[(0,[z1,z2,z4,z5,z380,z6,z8]),(0,[z1,z2,z4,z5,z537,z6,z8]),(0,[z79,z1,z2,z4,z5,z6,z237]),(0,[z1,z2,z4,z5,z6,z538,z8])],[(0,[z157,z2,z4,z5,z6,z135,z8])],[(0,[z1,z2,z3,z4,z5,z6,z8]),(0,[z539,z1,z2,z4,z5,z6,z8]),(0,[z56,z11,z1,z2,z4,z5,z6]),(0,[z35,z1,z2,z5,z155,z6,z8]),(0,[z1,z2,z540,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z8,z103])],[(1,[z64,z1,z2,z4,z5,z8]),(0,[z541,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z8,z542]),(0,[z176,z1,z2,z19,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z543,z8])],[(0,[z66,z0,z1,z2,z4,z5,z6])],[(0,[z544,z1,z2,z4,z5,z6,z8]),(0,[z11,z1,z2,z4,z67,z5,z6]),(0,[z11,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z545,z8]),(0,[z84,z1,z2,z4,z5,z6,z8]),(1,[z1,z2,z4,z5,z6,z421]),(0,[z1,z2,z4,z546,z5,z6,z8]),(0,[z547,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z548,z8]),(0,[z1,z549,z2,z4,z5,z6,z8])],[(0,[z550,z1,z2,z4,z5,z6,z8]),(0,[z11,z1,z2,z4,z487,z5,z6]),(0,[z1,z2,z4,z5,z6,z551,z8])]],
   [[(0,[z1,z2,z4,z5,z6,z552,z8]),(0,[z1,z553,z2,z4,z5,z6,z8]),(0,[z11,z147,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z554,z6,z8]),(0,[z1,z14,z2,z4,z5,z6,z8]),(0,[z555,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z556,z5,z6,z8])],[(0,[z11,z1,z2,z4,z5,z6,z88]),(0,[z1,z2,z557,z4,z5,z6,z8])],[(0,[z558,z1,z2,z4,z5,z6,z8]),(0,[z559,z1,z2,z4,z5,z6,z8]),(0,[z11,z1,z2,z4,z5,z382,z6]),(0,[z11,z1,z2,z4,z5,z6,z160]),(0,[z1,z2,z4,z5,z6,z560,z8])],[(0,[z290,z1,z2,z65,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z561,z8]),(1,[z1,z2,z4,z248,z5,z6]),(0,[z12,z1,z4,z107,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z562,z8]),(0,[z18,z1,z2,z4,z5,z6,z237]),(0,[z176,z18,z1,z2,z4,z5,z6])],[(0,[z1,z563,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z65,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z8,z475]),(0,[z111,z1,z2,z4,z5,z6,z8])],[(0,[z1,z2,z4,z564,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z8,z39])],[(0,[z1,z2,z565,z4,z5,z6,z8]),(0,[z1,z2,z4,z424,z5,z6,z8]),(0,[z566,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z567,z8])],[(0,[z192,z2,z4,z5,z73,z6,z8]),(0,[z1,z568,z2,z4,z5,z6,z8]),(0,[z569,z1,z2,z4,z5,z6,z8]),(0,[z570,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z571,z8]),(0,[z1,z2,z4,z5,z6,z8,z572])]],
   [[(0,[z1,z2,z4,z5,z573,z6,z8]),(0,[z172,z1,z2,z4,z202,z6,z8]),(0,[z1,z2,z574,z4,z5,z6,z8]),(0,[z575,z1,z2,z4,z5,z6,z8]),(0,[z576,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z577,z4,z5,z6,z8])],[(1,[z1,z2,z4,z5,z6,z277]),(0,[z1,z2,z4,z5,z578,z6,z8]),(0,[z579,z11,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z216,z8])],[(0,[z580,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z8,z491]),(0,[z1,z2,z4,z581,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z582,z8])],[(1,[z290,z2,z65,z5,z6,z8]),(0,[z26,z2,z4,z5,z6,z135,z8]),(0,[z1,z2,z4,z5,z6,z583,z8]),(0,[z539,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z37,z6,z8]),(0,[z176,z452,z2,z4,z5,z6,z8]),(0,[z1,z584,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z8,z585]),(0,[z1,z2,z4,z5,z586,z6,z8])],[(0,[z0,z1,z27,z2,z4,z5,z6]),(0,[z11,z290,z1,z2,z4,z5,z6]),(1,[z1,z2,z4,z5,z6,z587]),(0,[z79,z1,z2,z4,z5,z6,z8]),(0,[z588,z1,z2,z4,z5,z6,z8]),(0,[z1,z69,z2,z4,z5,z6,z8])],[(1,[z1,z2,z4,z5,z6,z220]),(0,[z1,z2,z4,z589,z5,z6,z8]),(0,[z157,z1,z2,z4,z5,z73,z8]),(0,[z157,z1,z2,z44,z4,z5,z8]),(0,[z12,z1,z36,z4,z5,z6,z8]),(1,[z2,z4,z581,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z590,z8])],[(0,[z1,z2,z4,z5,z591,z6,z8]),(0,[z11,z0,z1,z2,z4,z5,z6]),(0,[z544,z0,z1,z2,z4,z5,z6]),(0,[z84,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z592,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z593,z6,z8])],[(0,[z11,z1,z2,z4,z65,z5,z6]),(0,[z1,z2,z4,z67,z5,z6,z366]),(1,[z1,z293,z4,z5,z6,z8])]],
   [[(0,[z1,z2,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z594,z6,z8]),(0,[z0,z1,z2,z4,z67,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z204]),(0,[z0,z1,z2,z4,z5,z6,z8]),(0,[z43,z1,z2,z44,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z268,z8]),(0,[z1,z2,z4,z5,z92,z6,z22])],[(0,[z1,z595,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z596,z8]),(0,[z1,z2,z4,z5,z597,z6,z8])],[(0,[z1,z2,z3,z4,z5,z6,z587]),(0,[z598,z11,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z599,z5,z6,z8]),(0,[z1,z2,z4,z5,z600,z6,z8]),(0,[z1,z601,z2,z4,z5,z6,z8])],[(0,[z1,z2,z3,z4,z5,z6,z220])],[(0,[z26,z66,z2,z4,z5,z6,z8]),(0,[z0,z1,z2,z4,z5,z6,z160]),(0,[z1,z2,z4,z5,z6,z17,z8])],[(0,[z1,z2,z4,z5,z6,z602,z8]),(0,[z1,z2,z603,z4,z5,z6,z8]),(0,[z1,z604,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z605,z6,z8]),(0,[z1,z2,z44,z4,z5,z17,z8]),(1,[z52,z1,z2,z4,z81,z8])],[(0,[z606,z1,z2,z4,z5,z6,z8]),(0,[z607,z1,z2,z4,z5,z6,z8]),(0,[z1,z91,z4,z5,z153,z6,z8]),(0,[z608,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z243,z81]),(0,[z18,z1,z2,z4,z5,z6,z8])],[(0,[z1,z2,z4,z5,z6,z8,z609]),(0,[z1,z2,z4,z610,z5,z6,z8]),(0,[z1,z2,z4,z611,z5,z6,z8]),(0,[z1,z2,z4,z5,z612,z6,z8]),(0,[z613,z1,z2,z4,z5,z6,z8]),(0,[z614,z1,z2,z4,z5,z6,z8])]],
   [[(0,[z1,z2,z4,z5,z615,z6,z8]),(0,[z1,z2,z4,z5,z6,z616,z8])],[(0,[z1,z2,z4,z5,z6,z277,z8]),(0,[z1,z2,z4,z617,z5,z6,z8]),(0,[z1,z2,z4,z5,z380,z202,z6]),(0,[z176,z11,z1,z2,z4,z5,z6]),(0,[z1,z2,z129,z4,z5,z6,z8]),(0,[z618,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z619,z6,z8]),(1,[z1,z20,z4,z5,z6,z8])],[(0,[z66,z2,z104,z4,z5,z6,z8]),(1,[z11,z0,z2,z4,z5,z6]),(0,[z1,z2,z620,z4,z5,z6,z8]),(0,[z621,z1,z2,z4,z5,z6,z8])],[(0,[z11,z1,z1,z2,z4,z5,z6]),(0,[z1,z2,z622,z4,z5,z6,z8]),(0,[z1,z2,z623,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z624,z8]),(1,[z291,z1,z4,z5,z6,z8]),(0,[z1,z625,z2,z4,z5,z6,z8])],[(0,[z579,z1,z2,z4,z5,z6,z8]),(1,[z66,z0,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z626,z6,z8]),(0,[z0,z1,z2,z4,z107,z5,z6]),(0,[z79,z0,z1,z2,z4,z5,z6]),(0,[z627,z1,z2,z4,z5,z6,z8]),(0,[z176,z79,z1,z2,z4,z5,z6]),(1,[z35,z1,z2,z155,z6,z8]),(0,[z229,z1,z2,z5,z6,z81,z8]),(0,[z82,z1,z2,z4,z5,z6,z8])],[(0,[z1,z2,z4,z76,z5,z6,z8]),(0,[z84,z1,z4,z5,z153,z6,z8]),(0,[z147,z1,z2,z4,z5,z6,z491]),(1,[z79,z1,z4,z5,z6,z237]),(0,[z1,z2,z628,z4,z5,z6,z8]),(0,[z629,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z630,z5,z6,z8])],[(0,[z1,z2,z631,z4,z5,z6,z8]),(0,[z206,z1,z2,z4,z5,z6,z8]),(0,[z11,z1,z2,z4,z5,z202,z6]),(0,[z632,z1,z2,z4,z5,z6,z8]),(0,[z633,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z634,z6,z8]),(0,[z1,z2,z4,z5,z6,z440,z8]),(1,[z1,z4,z5,z6,z340,z8]),(0,[z52,z1,z2,z4,z5,z81,z8])],[(0,[z1,z2,z104,z4,z5,z6,z8]),(0,[z11,z1,z2,z4,z5,z6,z89]),(0,[z1,z2,z4,z5,z6,z8,z635]),(0,[z1,z2,z4,z5,z6,z636,z8]),(0,[z1,z4,z140,z5,z187,z6,z8]),(1,[z55,z1,z2,z4,z6,z8]),(0,[z82,z1,z2,z4,z5,z6,z88])]],
   [[(1,[z25,z104,z4,z5,z6,z8]),(0,[z0,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z493,z6]),(0,[z11,z1,z2,z4,z163,z5,z6]),(0,[z1,z637,z2,z4,z5,z6,z8])],[(0,[z290,z1,z2,z4,z5,z6,z8]),(0,[z290,z2,z4,z5,z73,z6,z8]),(0,[z1,z2,z4,z5,z6,z638,z8]),(0,[z639,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z5,z6,z38,z8,z33])],[(0,[z1,z2,z4,z4,z5,z6,z8]),(0,[z0,z2,z4,z65,z5,z6,z8]),(0,[z1,z2,z4,z265,z65,z6,z8]),(0,[z640,z1,z2,z4,z5,z6,z8]),(0,[z499,z1,z2,z4,z5,z153,z8]),(1,[z389,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z641,z5,z6,z8])],[(0,[z1,z2,z4,z5,z6,z642,z8]),(0,[z1,z2,z4,z5,z6,z643,z8]),(0,[z35,z1,z2,z4,z78,z6,z8]),(0,[z2,z4,z5,z6,z83,z8,z103])],[(0,[z1,z2,z644,z4,z5,z6,z8]),(0,[z1,z90,z4,z5,z6,z204,z8]),(0,[z1,z2,z4,z645,z5,z6,z8]),(0,[z1,z4,z5,z6,z338,z8,z33])],[(0,[z598,z1,z2,z4,z5,z6,z8])],[(0,[z18,z0,z1,z2,z4,z5,z6]),(0,[z111,z2,z4,z5,z6,z17,z8])],[(0,[z646,z1,z2,z4,z5,z6,z8]),(0,[z647,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z15,z5,z6,z8]),(0,[z648,z1,z2,z4,z5,z6,z8])]],
   [[(1,[z1,z2,z178,z4,z5,z6]),(1,[z170,z2,z4,z5,z73,z8]),(0,[z1,z2,z4,z5,z6,z142,z8]),(0,[z1,z2,z4,z5,z6,z649,z8]),(0,[z2,z60,z4,z581,z5,z6,z8]),(0,[z1,z650,z2,z4,z5,z6,z8])],[(0,[z1,z2,z651,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z8,z421]),(0,[z1,z2,z4,z5,z652,z6,z8]),(0,[z653,z1,z2,z4,z5,z6,z8])],[(0,[z654,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z8,z655]),(0,[z66,z2,z4,z5,z6,z96,z8]),(0,[z43,z157,z1,z2,z4,z5,z8]),(0,[z1,z2,z4,z656,z5,z6,z8]),(0,[z1,z2,z60,z4,z5,z6,z8]),(0,[z657,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z15,z5,z6,z88])],[(0,[z1,z2,z658,z4,z5,z6,z8]),(0,[z659,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z660,z8]),(0,[z1,z2,z4,z15,z5,z6,z160])],[(0,[z1,z2,z4,z661,z5,z6,z8]),(0,[z579,z0,z1,z2,z4,z5,z6]),(0,[z82,z0,z1,z2,z4,z5,z6]),(0,[z11,z1,z2,z4,z162,z5,z6]),(0,[z662,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z663,z6,z8]),(0,[z176,z1,z2,z4,z5,z6,z8]),(0,[z664,z1,z2,z4,z5,z6,z8])],[(0,[z1,z2,z4,z67,z5,z6,z439]),(0,[z11,z1,z2,z4,z5,z6,z81]),(0,[z84,z1,z2,z91,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z88,z103])],[(0,[z1,z2,z4,z5,z6,z665,z8]),(0,[z1,z2,z4,z5,z6,z666,z8]),(1,[z621,z1,z2,z4,z5,z6]),(0,[z147,z1,z4,z5,z37,z6,z8]),(0,[z1,z2,z4,z5,z6,z8,z667])],[(0,[z1,z2,z4,z5,z6,z96,z8]),(0,[z668,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z153,z6,z8]),(0,[z1,z2,z4,z5,z6,z30,z8]),(0,[z176,z1,z2,z4,z5,z6,z88])]],
   [[(0,[z0,z1,z2,z4,z5,z202,z6]),(0,[z2,z4,z5,z6,z135,z8,z227]),(0,[z11,z1,z2,z19,z4,z5,z6]),(0,[z11,z1,z2,z4,z5,z6,z22]),(0,[z1,z14,z2,z4,z5,z6,z237]),(0,[z176,z1,z2,z4,z5,z6,z160])],[(0,[z1,z2,z4,z669,z5,z6,z8]),(0,[z290,z0,z1,z2,z4,z5,z6]),(0,[z172,z2,z4,z67,z5,z6,z8]),(1,[z157,z2,z4,z5,z96,z8]),(0,[z0,z1,z2,z4,z5,z45,z6]),(0,[z84,z1,z90,z4,z5,z6,z8]),(1,[z303,z2,z4,z5,z6,z8]),(1,[z1,z14,z4,z5,z6,z39]),(1,[z229,z1,z2,z5,z6,z8])],[(0,[z172,z1,z2,z60,z4,z6,z8]),(0,[z1,z14,z2,z19,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z670,z8]),(0,[z671,z1,z2,z4,z5,z6,z8])],[(0,[z672,z1,z2,z4,z5,z6,z8]),(0,[z290,z2,z4,z65,z5,z6,z8]),(0,[z170,z1,z2,z44,z4,z5,z8]),(0,[z11,z1,z2,z4,z5,z73,z6]),(0,[z11,z1,z2,z44,z4,z5,z6])],[(0,[z0,z1,z2,z603,z4,z5,z6]),(0,[z1,z4,z107,z5,z153,z6,z8]),(0,[z1,z2,z4,z5,z37,z6,z137]),(0,[z1,z2,z673,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z674,z8]),(0,[z1,z2,z4,z5,z6,z675,z8])],[(0,[z676,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z677,z4,z5,z6,z8])],[(0,[z12,z1,z2,z4,z5,z37,z8]),(1,[z1,z2,z4,z5,z6,z450]),(0,[z1,z2,z4,z53,z5,z6,z8]),(0,[z678,z1,z2,z4,z5,z6,z8])],[(0,[z11,z25,z1,z2,z4,z5,z6]),(0,[z1,z2,z679,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z8,z587]),(0,[z1,z2,z4,z5,z202,z6,z8]),(0,[z1,z2,z4,z5,z680,z6,z8]),(1,[z165,z1,z4,z5,z6,z8])]],
   [[(1,[z1,z2,z4,z5,z6,z8]),(0,[z120,z1,z2,z104,z4,z5,z6]),(1,[z127,z1,z4,z5,z6,z8]),(0,[z11,z1,z2,z620,z4,z5,z6]),(0,[z499,z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z681,z5,z6,z8]),(0,[z1,z2,z4,z140,z5,z6,z475]),(0,[z1,z2,z19,z4,z5,z6,z33])],[(0,[z2,z4,z67,z5,z6,z135,z8]),(0,[z1,z2,z4,z5,z6,z8,z439]),(0,[z1,z2,z4,z5,z6,z340,z8]),(0,[z1,z2,z44,z5,z45,z6,z8]),(0,[z1,z2,z4,z78,z6,z81,z8])],[(0,[z1,z2,z4,z5,z6,z682,z8]),(0,[z1,z2,z4,z5,z683,z6,z8]),(0,[z29,z1,z2,z4,z5,z6,z8]),(0,[z175,z1,z2,z4,z5,z6,z8])],[(0,[z1,z684,z2,z4,z5,z6,z8]),(0,[z0,z1,z90,z2,z4,z5,z6]),(0,[z43,z1,z2,z4,z5,z6,z450])],[(0,[z685,z1,z2,z4,z5,z6,z8]),(1,[z0,z2,z4,z65,z5,z6]),(0,[z0,z1,z2,z358,z4,z5,z6]),(0,[z176,z0,z1,z2,z4,z5,z6]),(0,[z11,z82,z1,z2,z4,z5,z6]),(0,[z621,z1,z2,z4,z163,z5,z6]),(0,[z1,z2,z4,z5,z6,z8,z686])],[(0,[z1,z2,z687,z4,z5,z6,z8]),(0,[z1,z688,z2,z4,z5,z6,z8]),(0,[z1,z2,z689,z4,z5,z6,z8]),(0,[z43,z1,z2,z4,z5,z6,z8])],[(0,[z1,z2,z4,z5,z6,z8,z300]),(0,[z1,z2,z4,z5,z690,z6,z8]),(0,[z59,z11,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z691,z6,z8]),(0,[z79,z1,z2,z19,z4,z5,z6]),(0,[z79,z1,z2,z4,z5,z6,z22]),(0,[z52,z1,z2,z4,z5,z6,z48])],[(0,[z84,z25,z1,z4,z5,z6,z8]),(0,[z1,z2,z692,z4,z5,z6,z8]),(0,[z0,z1,z2,z4,z5,z6,z81]),(0,[z0,z2,z4,z5,z6,z8,z227]),(0,[z11,z1,z2,z60,z4,z5,z6]),(0,[z1,z427,z2,z4,z5,z6,z8])]],
   [[(0,[z0,z1,z2,z4,z5,z6,z237]),(0,[z11,z1,z2,z4,z5,z37,z6]),(0,[z12,z84,z1,z4,z5,z6,z8]),(0,[z295,z1,z2,z4,z5,z6,z8]),(0,[z693,z1,z2,z4,z5,z6,z8])],[(0,[z694,z1,z2,z4,z5,z6,z8]),(0,[z0,z1,z2,z4,z5,z155,z6]),(0,[z35,z1,z2,z4,z140,z6,z8])],[(0,[z1,z2,z4,z5,z695,z6,z8]),(0,[z0,z1,z2,z19,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z38,z103])],[(0,[z1,z2,z5,z45,z6,z17,z8]),(0,[z1,z2,z696,z4,z5,z6,z8])],[(0,[z1,z2,z4,z5,z6,z697,z8]),(0,[z157,z1,z2,z4,z5,z96,z8]),(0,[z1,z2,z4,z5,z73,z6,z378]),(1,[z1,z2,z4,z5,z6,z195])],[(0,[z1,z2,z4,z5,z6,z698,z8]),(1,[z1,z4,z76,z5,z6,z8]),(0,[z676,z0,z1,z2,z4,z5,z6]),(0,[z1,z699,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z700,z8]),(0,[z1,z2,z701,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z187,z6,z8]),(0,[z236,z1,z2,z4,z5,z6,z8])],[(0,[z11,z1,z2,z4,z15,z5,z6])],[(0,[z1,z2,z702,z4,z5,z6,z8]),(0,[z2,z4,z5,z73,z6,z96,z8]),(0,[z1,z2,z4,z5,z6,z703,z8]),(1,[z1,z2,z4,z5,z6,z378]),(0,[z1,z2,z4,z5,z704,z6,z8]),(0,[z1,z2,z4,z5,z705,z6,z8]),(0,[z1,z2,z4,z5,z706,z6,z8])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z1,z2,z4,z5,z707,z8]),(0,[z1,z2,z4,z5,z708,z8]),(0,[z2,z4,z67,z6,z250,z8]),(0,[z43,z1,z2,z184,z5,z8]),(0,[z0,z2,z4,z5,z6,z328]),(0,[z1,z148,z4,z5,z6,z8]),(0,[z2,z4,z5,z6,z709,z8])],[(0,[z710,z2,z4,z5,z6,z8]),(0,[z1,z427,z4,z5,z6,z216])],[(0,[z55,z291,z1,z4,z6,z8]),(0,[z1,z2,z4,z436,z6,z88])],[(0,[z11,z618,z2,z4,z5,z6])],[(0,[z290,z127,z65,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z711]),(0,[z173,z0,z2,z4,z5,z6]),(0,[z35,z11,z1,z2,z155,z6]),(0,[z52,z1,z2,z80,z81,z8])],[(0,[z2,z712,z4,z5,z6,z8]),(0,[z1,z91,z5,z6,z508,z8]),(0,[z1,z713,z4,z5,z6,z8]),(0,[z714,z1,z2,z4,z5,z6])],[(0,[z715,z1,z2,z4,z6,z8]),(0,[z0,z2,z4,z5,z6,z312])],[(0,[z11,z2,z4,z5,z6,z135])],[(0,[z0,z1,z4,z76,z5,z6]),(0,[z229,z1,z5,z6,z188,z8])],[(0,[z100,z64,z1,z2,z4,z8]),(0,[z66,z0,z2,z358,z5,z6]),(0,[z1,z2,z716,z4,z5,z6]),(0,[z1,z4,z5,z187,z6,z8]),(0,[z2,z4,z717,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z718]),(0,[z2,z4,z5,z6,z177,z719])],[(0,[z11,z147,z1,z4,z153,z6]),(0,[z2,z4,z5,z92,z83,z103])],[(0,[z720,z1,z2,z4,z5,z6])],[(0,[z0,z2,z4,z5,z6,z150]),(0,[z11,z1,z2,z44,z5,z45]),(0,[z2,z4,z5,z6,z721,z98]),(0,[z2,z5,z6,z177,z80,z8])],[(0,[z66,z2,z3,z5,z6,z587]),(0,[z2,z4,z67,z5,z722,z6]),(0,[z84,z0,z1,z163,z5,z6]),(0,[z1,z91,z723,z5,z6,z8]),(0,[z588,z1,z2,z5,z6,z38])],[(0,[z724,z1,z2,z4,z5,z8]),(0,[z725,z1,z2,z4,z5,z8]),(0,[z1,z2,z4,z5,z726,z8])],[(0,[z1,z2,z215,z5,z6,z33]),(0,[z727,z1,z2,z4,z5,z6]),(0,[z1,z2,z5,z6,z728,z8])]],
   [[(0,[z157,z2,z4,z5,z96,z8]),(0,[z12,z0,z1,z4,z5,z204]),(0,[z1,z2,z4,z729,z6,z8]),(0,[z229,z1,z2,z5,z6,z8])],[(0,[z0,z1,z20,z4,z5,z6]),(0,[z1,z2,z4,z730,z5,z6]),(0,[z1,z2,z4,z5,z6,z216]),(0,[z1,z2,z4,z5,z731,z8]),(0,[z1,z2,z4,z78,z514,z8]),(0,[z732,z1,z2,z4,z5,z6]),(0,[z2,z4,z5,z6,z733,z8])],[(0,[z1,z2,z4,z5,z6,z734]),(0,[z499,z2,z4,z5,z234,z8]),(0,[z2,z4,z5,z6,z735,z8]),(0,[z1,z4,z736,z5,z6,z8]),(0,[z737,z2,z4,z5,z6,z8]),(0,[z82,z1,z2,z4,z469,z6])],[(0,[z389,z0,z2,z4,z5,z6]),(0,[z1,z2,z5,z6,z243,z80])],[(0,[z207,z0,z2,z4,z5,z6]),(0,[z79,z236,z2,z4,z5,z6])],[(0,[z10,z0,z2,z4,z5,z6]),(0,[z0,z1,z293,z4,z5,z6]),(0,[z1,z4,z5,z738,z6,z8]),(0,[z1,z2,z4,z5,z6,z450])],[(0,[z1,z739,z4,z5,z6,z8]),(0,[z1,z2,z19,z424,z5,z6]),(0,[z165,z1,z4,z5,z6,z8])],[(0,[z192,z27,z4,z5,z6,z300]),(0,[z100,z290,z2,z65,z6,z8]),(0,[z1,z2,z740,z5,z6,z8])],[(0,[z0,z1,z741,z4,z5,z6]),(0,[z742,z2,z4,z5,z6,z8])],[(0,[z1,z2,z4,z5,z6,z743]),(0,[z11,z247,z2,z4,z5,z6]),(0,[z2,z4,z581,z5,z6,z97]),(0,[z165,z1,z4,z53,z5,z8])],[(0,[z1,z2,z4,z5,z6,z744]),(0,[z2,z4,z5,z6,z745,z8]),(0,[z746,z2,z4,z5,z6,z8])],[(0,[z66,z2,z4,z5,z6,z366]),(0,[z2,z4,z5,z6,z177,z747])],[(0,[z1,z4,z5,z6,z748,z8]),(0,[z363,z1,z2,z4,z5,z382]),(0,[z18,z1,z2,z4,z5,z749])],[(0,[z26,z64,z2,z4,z5,z8]),(0,[z1,z4,z5,z6,z750,z8])],[(0,[z1,z2,z4,z5,z751,z8]),(0,[z11,z2,z4,z5,z6,z480]),(0,[z84,z1,z4,z5,z6,z142])],[(0,[z0,z1,z2,z4,z5,z397]),(0,[z1,z2,z4,z5,z6,z752]),(0,[z75,z2,z4,z5,z6,z237]),(0,[z753,z247,z2,z4,z5,z6]),(0,[z55,z1,z4,z6,z340,z8])]],
   [[(0,[z11,z25,z104,z4,z5,z6]),(0,[z402,z0,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z754]),(0,[z1,z755,z4,z5,z6,z8]),(0,[z1,z2,z756,z5,z6,z8]),(0,[z1,z2,z4,z5,z757,z8]),(0,[z758,z2,z4,z5,z6,z8]),(0,[z1,z2,z60,z140,z6,z440]),(0,[z1,z2,z60,z140,z6,z475])],[(0,[z84,z1,z5,z241,z6,z8])],[(0,[z193,z0,z2,z4,z5,z6]),(0,[z1,z2,z759,z5,z6,z8]),(0,[z303,z0,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z392,z103])],[(0,[z25,z120,z104,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z760]),(0,[z170,z2,z4,z5,z73,z307]),(0,[z147,z1,z4,z397,z153,z8])],[(0,[z11,z1,z2,z4,z265,z6]),(0,[z1,z4,z5,z761,z6,z8]),(0,[z1,z2,z4,z762,z6,z8]),(0,[z1,z2,z4,z763,z5,z6])],[(0,[z1,z2,z4,z5,z6,z764])],[(0,[z0,z2,z4,z5,z6,z307]),(0,[z499,z289,z1,z2,z4,z5]),(0,[z1,z90,z4,z611,z6,z8]),(0,[z1,z2,z5,z765,z6,z8]),(0,[z389,z2,z60,z140,z6,z8]),(0,[z175,z55,z1,z2,z4,z6]),(0,[z236,z2,z4,z5,z6,z160])],[(0,[z1,z2,z766,z5,z6,z8]),(0,[z206,z452,z2,z4,z5,z6]),(0,[z767,z1,z2,z4,z5,z6]),(0,[z11,z1,z13,z91,z5,z6]),(0,[z768,z2,z4,z5,z6,z8]),(0,[z1,z4,z5,z6,z769,z8])],[(0,[z770,z2,z4,z5,z6,z8]),(0,[z771,z1,z2,z4,z5,z6])],[(0,[z1,z2,z4,z5,z6,z772]),(0,[z1,z2,z4,z5,z6,z30]),(0,[z1,z2,z4,z15,z6,z543])],[(0,[z64,z2,z4,z5,z96,z8]),(0,[z125,z0,z2,z4,z5,z6]),(0,[z1,z4,z6,z340,z156,z8]),(0,[z1,z20,z19,z4,z5,z6])],[],[(0,[z1,z2,z4,z773,z5,z6]),(0,[z1,z427,z60,z140,z6,z8]),(0,[z1,z2,z4,z5,z6,z774])],[(0,[z1,z4,z5,z775,z6,z8]),(0,[z66,z2,z358,z5,z6,z8]),(0,[z1,z2,z4,z641,z6,z160])],[(0,[z2,z4,z67,z365,z6,z8]),(0,[z206,z127,z1,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z177]),(0,[z1,z2,z4,z5,z6,z776]),(0,[z1,z777,z4,z5,z6,z8])],[(0,[z0,z1,z2,z44,z5,z45]),(0,[z84,z1,z163,z5,z6,z421]),(0,[z1,z2,z4,z5,z6,z778]),(0,[z69,z2,z4,z5,z6,z450]),(0,[z176,z1,z20,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z53,z78]),(0,[z18,z1,z2,z4,z5,z89])],[(0,[z779,z1,z2,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z780]),(0,[z1,z2,z4,z781,z5,z6]),(0,[z1,z4,z5,z6,z188,z8]),(1,[z782,z2,z4,z5,z6])],[(0,[z783,z2,z4,z5,z6,z8])],[(0,[z1,z2,z4,z5,z6,z307])],[(0,[z55,z1,z2,z45,z6,z8])],[(0,[z1,z2,z4,z784,z5,z6])],[(0,[z2,z4,z5,z6,z83,z8]),(0,[z614,z0,z2,z4,z5,z6]),(0,[z0,z2,z4,z433,z5,z6]),(0,[z1,z4,z5,z6,z237,z506]),(0,[z51,z2,z4,z5,z6,z88])],[(0,[z0,z2,z4,z5,z134,z6]),(0,[z36,z129,z4,z5,z37,z8]),(0,[z75,z2,z4,z15,z5,z6])],[(0,[z2,z4,z785,z5,z6,z8]),(0,[z0,z2,z4,z162,z5,z6]),(0,[z1,z786,z2,z4,z5,z6]),(0,[z787,z2,z4,z5,z6,z8]),(0,[z1,z90,z4,z107,z6,z8])],[(0,[z66,z2,z3,z5,z6,z8])],[],[(0,[z1,z2,z4,z5,z92,z103])],[(0,[z66,z2,z489,z5,z6,z8]),(0,[z1,z2,z60,z140,z6,z8]),(0,[z788,z1,z2,z4,z5,z6])],[(0,[z26,z2,z4,z49,z5,z6]),(0,[z1,z2,z4,z5,z789,z8]),(0,[z2,z4,z790,z5,z6,z8])],[(0,[z2,z4,z5,z791,z6,z8]),(0,[z1,z2,z4,z5,z792,z8]),(0,[z793,z2,z4,z5,z6,z8]),(0,[z794,z1,z2,z4,z5,z6]),(0,[z1,z795,z4,z5,z6,z8])],[(0,[z1,z796,z4,z5,z6,z8]),(0,[z147,z1,z4,z153,z6,z491]),(0,[z82,z1,z20,z4,z5,z6])]],
   [[(0,[z1,z2,z4,z5,z6,z797]),(0,[z172,z2,z4,z67,z6,z439]),(0,[z798,z2,z4,z5,z6,z8])],[(0,[z1,z2,z4,z5,z6,z799]),(0,[z79,z51,z2,z4,z5,z6])],[(0,[z0,z2,z4,z5,z6,z227]),(0,[z11,z125,z2,z4,z5,z6])],[],[(0,[z1,z2,z4,z5,z6,z800]),(0,[z1,z2,z4,z5,z6,z97]),(0,[z801,z2,z4,z581,z5,z6])],[(0,[z1,z2,z4,z5,z6,z802]),(0,[z52,z1,z2,z4,z243,z81])],[(0,[z1,z2,z4,z5,z6,z803])],[(0,[z66,z2,z331,z5,z6,z8]),(0,[z0,z1,z2,z4,z265,z6]),(0,[z1,z804,z4,z5,z6,z8]),(0,[z56,z0,z2,z4,z5,z6])],[(0,[z1,z2,z805,z4,z5,z6]),(0,[z147,z1,z4,z106,z153,z6]),(0,[z1,z2,z4,z5,z6,z806]),(0,[z1,z2,z4,z5,z6,z807])],[(0,[z1,z2,z808,z5,z6,z8]),(0,[z11,z290,z2,z65,z5,z6])],[(0,[z1,z4,z23,z76,z5,z8]),(0,[z0,z1,z739,z4,z5,z6]),(0,[z0,z1,z13,z91,z5,z6])],[(0,[z1,z91,z669,z5,z6,z8]),(0,[z1,z2,z809,z5,z6,z8]),(0,[z192,z712,z4,z5,z6,z8]),(0,[z1,z2,z4,z810,z6,z8]),(0,[z811,z213,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z812]),(0,[z1,z2,z5,z6,z726,z8]),(0,[z183,z1,z2,z4,z5,z6])],[(0,[z100,z1,z2,z4,z6,z8]),(0,[z66,z2,z336,z5,z6,z8]),(0,[z111,z0,z2,z4,z5,z6]),(0,[z52,z1,z2,z4,z634,z8]),(0,[z1,z36,z4,z5,z37,z30]),(0,[z813,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z6,z814,z8])],[(0,[z1,z2,z4,z5,z815,z6]),(0,[z816,z1,z2,z4,z5,z6])],[(0,[z11,z43,z1,z2,z5,z17])],[(0,[z1,z2,z4,z5,z6,z817])]],
   [[(0,[z1,z2,z4,z5,z380,z6]),(0,[z2,z129,z4,z5,z6,z30]),(0,[z818,z1,z2,z4,z5,z6])],[(0,[z66,z2,z3,z5,z6,z220]),(1,[z1,z2,z5,z6,z819])],[(0,[z26,z0,z2,z4,z232,z6]),(0,[z1,z2,z4,z53,z78,z8])],[(0,[z1,z2,z4,z5,z6,z820]),(0,[z2,z4,z5,z234,z397,z8]),(0,[z1,z2,z5,z241,z397,z8]),(0,[z2,z4,z5,z821,z6,z8]),(1,[z1,z4,z5,z6,z822]),(0,[z1,z549,z4,z5,z6,z39]),(0,[z823,z1,z2,z4,z5,z6])],[(0,[z77,z1,z2,z4,z232,z6]),(0,[z1,z2,z4,z5,z6,z824])],[(0,[z157,z0,z2,z4,z5,z180]),(0,[z825,z1,z2,z4,z6,z8]),(0,[z1,z2,z4,z5,z6,z826])],[(0,[z0,z2,z4,z5,z6,z154]),(0,[z1,z2,z4,z5,z463,z103]),(0,[z55,z1,z2,z4,z6,z268])],[(0,[z2,z4,z5,z6,z177,z8]),(0,[z827,z1,z2,z4,z5,z6]),(0,[z35,z228,z1,z2,z6,z8]),(0,[z1,z4,z5,z6,z828,z8])],[(0,[z1,z829,z4,z5,z6,z8]),(0,[z830,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z831])],[(0,[z0,z2,z4,z5,z6,z530]),(0,[z1,z2,z4,z5,z6,z832]),(0,[z84,z1,z4,z5,z106,z6]),(0,[z2,z4,z5,z6,z833,z8]),(0,[z1,z2,z5,z6,z819,z8])],[(0,[z0,z2,z4,z5,z9,z6]),(0,[z0,z2,z4,z5,z6,z418]),(0,[z1,z834,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z48])],[(0,[z27,z4,z5,z453,z6,z8]),(0,[z79,z1,z4,z5,z6,z822])],[(0,[z25,z374,z4,z5,z6,z8]),(0,[z157,z2,z4,z5,z180,z8]),(0,[z835,z1,z2,z4,z5,z6])],[(0,[z295,z0,z1,z2,z5,z6]),(0,[z468,z0,z2,z4,z5,z6]),(0,[z1,z723,z163,z5,z6,z8]),(0,[z52,z229,z1,z2,z6,z8])],[(0,[z11,z213,z2,z4,z5,z6]),(0,[z175,z2,z4,z5,z6,z16]),(0,[z836,z2,z4,z5,z6,z8])],[(0,[z2,z178,z4,z65,z5,z6]),(0,[z100,z0,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z837]),(0,[z838,z389,z2,z4,z5,z6]),(0,[z1,z2,z4,z78,z839,z8])]],
   [[(0,[z840,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z841,z6,z8]),(0,[z1,z2,z4,z5,z6,z842]),(0,[z843,z2,z4,z5,z6,z8]),(0,[z52,z1,z148,z4,z81,z8])],[],[(0,[z26,z2,z4,z202,z6,z8]),(0,[z10,z1,z2,z4,z5,z89])],[(0,[z844,z1,z2,z4,z5,z6]),(0,[z11,z2,z4,z581,z5,z6]),(0,[z845,z1,z2,z4,z5,z6])],[(0,[z2,z4,z5,z6,z16,z8]),(0,[z2,z4,z5,z6,z846,z227]),(0,[z1,z36,z4,z5,z847,z8]),(0,[z291,z1,z4,z6,z156,z8]),(0,[z75,z2,z4,z5,z6,z22])],[(0,[z1,z2,z4,z5,z848,z8]),(0,[z1,z427,z4,z5,z6,z475]),(0,[z1,z2,z4,z5,z749,z103])],[(0,[z1,z2,z849,z5,z6,z8])],[(0,[z66,z0,z2,z65,z5,z6]),(0,[z2,z4,z65,z5,z6,z28]),(0,[z1,z2,z4,z5,z6,z850])],[(0,[z1,z2,z4,z6,z851,z8]),(0,[z2,z852,z129,z4,z5,z6]),(0,[z236,z2,z4,z5,z6,z88])],[(0,[z27,z712,z4,z5,z6,z8]),(0,[z11,z190,z2,z4,z5,z6]),(0,[z295,z303,z2,z5,z6,z8]),(0,[z853,z2,z4,z5,z6,z8])],[(0,[z172,z2,z4,z67,z6,z8]),(0,[z170,z0,z2,z4,z5,z73]),(0,[z318,z0,z2,z4,z5,z6]),(0,[z303,z2,z5,z241,z6,z8])],[(0,[z1,z2,z4,z23,z49,z5]),(0,[z854,z2,z4,z5,z6,z8]),(0,[z855,z125,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z856]),(0,[z52,z1,z2,z4,z839,z8])],[(0,[z172,z2,z4,z581,z6,z8]),(0,[z1,z2,z4,z5,z6,z857])],[(0,[z1,z2,z4,z5,z6,z858])],[(0,[z1,z2,z4,z162,z6,z160]),(0,[z303,z147,z4,z153,z6,z8]),(0,[z1,z2,z4,z5,z6,z142]),(0,[z1,z2,z4,z5,z6,z859])],[(1,[z712,z4,z5,z6,z8]),(0,[z2,z4,z265,z581,z6,z8]),(0,[z1,z2,z4,z860,z5,z6]),(0,[z1,z2,z5,z6,z861,z8]),(0,[z862,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z268])]],
   [[(0,[z11,z1,z2,z60,z140,z6]),(0,[z863,z111,z2,z4,z5,z6])],[(0,[z1,z2,z5,z241,z6,z8])],[(0,[z26,z2,z4,z265,z6,z8]),(0,[z143,z0,z2,z4,z5,z6]),(0,[z864,z1,z2,z4,z5,z6])],[(0,[z64,z2,z4,z5,z135,z8]),(0,[z865,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z866,z8]),(0,[z1,z2,z4,z5,z6,z867]),(0,[z2,z4,z5,z6,z868,z8])],[],[(0,[z11,z66,z2,z3,z5,z6])],[(0,[z539,z1,z2,z358,z5,z6]),(0,[z869,z1,z2,z4,z5,z6]),(0,[z11,z84,z1,z163,z5,z6]),(0,[z835,z69,z2,z4,z5,z6]),(0,[z1,z4,z5,z6,z870,z8])],[(0,[z175,z1,z4,z5,z6,z340])],[(0,[z1,z2,z4,z791,z6,z8]),(0,[z26,z2,z4,z5,z6,z378]),(0,[z1,z2,z4,z5,z871,z6]),(0,[z872,z1,z2,z4,z5,z6])],[(0,[z873,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z273,z6,z160]),(0,[z782,z2,z4,z5,z6,z8]),(0,[z94,z2,z4,z5,z6,z243])],[(0,[z1,z2,z4,z874,z6,z8]),(0,[z35,z26,z0,z2,z4,z6]),(0,[z0,z2,z4,z5,z704,z6]),(0,[z1,z2,z4,z5,z493,z22])],[(0,[z1,z875,z2,z4,z5,z6]),(0,[z2,z4,z5,z6,z135,z846]),(0,[z1,z2,z4,z5,z6,z491]),(0,[z1,z14,z215,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z876]),(0,[z229,z1,z2,z78,z6,z8])],[(0,[z1,z2,z4,z761,z6,z8]),(0,[z877,z1,z4,z5,z6,z8])],[(0,[z1,z2,z4,z5,z6,z878]),(0,[z598,z1,z240,z4,z5,z6])],[],[]],
   [[(0,[z291,z0,z1,z4,z5,z6]),(0,[z576,z1,z2,z4,z5,z22]),(0,[z52,z229,z1,z2,z81,z8]),(0,[z879,z1,z4,z5,z6,z8])],[(0,[z206,z1,z4,z76,z5,z6]),(0,[z82,z1,z2,z4,z6,z814])],[(0,[z127,z64,z1,z4,z5,z8]),(0,[z1,z2,z44,z221,z5,z8]),(0,[z0,z2,z4,z5,z6,z349]),(0,[z1,z2,z4,z880,z6,z8]),(0,[z1,z4,z761,z153,z6,z8]),(0,[z51,z14,z2,z4,z5,z6])],[(0,[z881,z1,z2,z4,z5,z6]),(0,[z1,z32,z4,z5,z6,z237]),(0,[z882,z2,z129,z4,z5,z6])],[(0,[z0,z2,z623,z4,z5,z6]),(0,[z1,z2,z140,z526,z6,z8]),(0,[z43,z111,z2,z4,z5,z8]),(0,[z18,z1,z2,z4,z5,z22])],[(0,[z0,z2,z4,z265,z65,z6]),(0,[z1,z883,z4,z5,z6,z8]),(0,[z884,z2,z4,z5,z6,z8])],[(0,[z1,z2,z4,z5,z6,z885]),(0,[z1,z2,z4,z6,z886,z8]),(0,[z606,z0,z2,z4,z5,z6]),(0,[z0,z2,z4,z581,z5,z6]),(0,[z1,z2,z5,z6,z887,z8]),(0,[z1,z2,z4,z5,z6,z719])],[(0,[z75,z2,z4,z5,z6,z103])],[(0,[z1,z2,z4,z888,z5,z6]),(0,[z2,z4,z5,z6,z328,z439]),(0,[z1,z2,z4,z6,z889,z8]),(0,[z1,z2,z4,z15,z6,z160])],[(0,[z26,z0,z2,z4,z67,z6])],[(0,[z497,z1,z620,z4,z5,z6]),(0,[z35,z1,z2,z680,z6,z8]),(0,[z890,z1,z2,z5,z6,z8]),(0,[z1,z4,z5,z6,z891,z8]),(0,[z1,z2,z4,z5,z749,z8])],[(0,[z0,z2,z4,z420,z5,z6]),(0,[z12,z1,z4,z309,z5,z8]),(0,[z1,z2,z5,z6,z892,z8])],[(0,[z1,z2,z4,z5,z6,z893]),(0,[z1,z2,z4,z5,z6,z894]),(0,[z2,z4,z5,z73,z6,z366])],[(0,[z2,z4,z5,z6,z895,z8])],[(0,[z896,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z897,z6])],[(0,[z1,z2,z4,z898,z5,z6]),(0,[z95,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z899]),(0,[z1,z2,z275,z5,z6,z38])]],
   [[(0,[z900,z1,z2,z4,z5,z8]),(0,[z499,z1,z4,z5,z204,z8]),(0,[z111,z2,z44,z4,z5,z8])],[(0,[z1,z2,z901,z5,z6,z8]),(0,[z213,z2,z4,z5,z6,z421]),(0,[z1,z2,z5,z6,z902,z8]),(0,[z1,z2,z903,z4,z5,z6]),(0,[z75,z2,z4,z5,z6,z39])],[(0,[z1,z2,z4,z6,z904,z8]),(0,[z84,z1,z4,z248,z5,z6]),(0,[z111,z2,z4,z5,z6,z268])],[(0,[z0,z1,z2,z60,z140,z6]),(0,[z499,z1,z4,z107,z5,z8])],[(0,[z403,z0,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z551])],[(0,[z206,z0,z2,z4,z5,z6]),(0,[z2,z3,z808,z5,z6,z8]),(0,[z157,z0,z2,z4,z5,z6]),(0,[z863,z1,z2,z4,z5,z6])],[(0,[z84,z1,z521,z5,z6,z8]),(0,[z905,z1,z2,z4,z5,z6]),(0,[z43,z1,z2,z5,z17,z450]),(0,[z782,z1,z2,z4,z5,z6])],[(0,[z1,z2,z4,z5,z906,z8]),(0,[z295,z147,z1,z153,z6,z8]),(0,[z1,z2,z4,z5,z6,z907]),(0,[z229,z1,z2,z5,z6,z243])],[(0,[z1,z2,z4,z5,z6,z28]),(0,[z1,z2,z4,z5,z908,z6]),(0,[z0,z465,z2,z4,z5,z6]),(0,[z147,z1,z4,z153,z6,z8]),(0,[z1,z4,z5,z6,z340,z268]),(0,[z1,z2,z4,z5,z6,z747])],[(0,[z1,z2,z4,z5,z6,z909]),(0,[z56,z1,z2,z181,z5,z6])],[(0,[z84,z1,z529,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z910]),(0,[z499,z295,z1,z2,z5,z8]),(0,[z1,z2,z5,z6,z911,z8]),(0,[z51,z2,z4,z5,z92,z103])],[],[(0,[z11,z111,z2,z4,z5,z6]),(0,[z374,z2,z4,z5,z6,z421]),(0,[z1,z13,z91,z5,z6,z8]),(0,[z43,z291,z1,z5,z17,z8])],[(0,[z0,z2,z4,z5,z6,z439]),(0,[z629,z1,z4,z5,z6,z237]),(0,[z165,z1,z4,z5,z6,z243])],[(0,[z0,z2,z4,z5,z369,z6]),(0,[z912,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z913]),(0,[z1,z423,z4,z5,z6,z39]),(0,[z247,z2,z4,z5,z6,z450]),(0,[z51,z2,z4,z5,z92,z6])],[(0,[z1,z2,z4,z248,z5,z6]),(0,[z914,z2,z4,z5,z6,z8]),(0,[z1,z293,z4,z5,z6,z98]),(0,[z915,z94,z2,z4,z5,z6])]],
   [[(0,[z916,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z917])],[(0,[z1,z2,z4,z5,z6,z918])],[(0,[z207,z1,z2,z4,z113,z6]),(0,[z303,z2,z4,z5,z106,z6]),(0,[z389,z2,z4,z5,z6,z440]),(0,[z1,z4,z5,z919,z6,z8])],[(0,[z1,z2,z4,z5,z6,z920]),(0,[z75,z2,z4,z15,z6,z160])],[(0,[z290,z2,z23,z65,z5,z8]),(0,[z1,z2,z4,z5,z6,z921]),(0,[z922,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z847,z8]),(0,[z923,z1,z2,z4,z5,z6]),(0,[z1,z2,z5,z45,z726,z8])],[(0,[z1,z2,z4,z5,z6,z924]),(0,[z201,z1,z603,z4,z5,z6]),(0,[z1,z2,z5,z6,z925,z8]),(0,[z52,z1,z2,z4,z81,z98])],[(0,[z2,z4,z791,z202,z6,z8]),(0,[z1,z926,z4,z5,z6,z8]),(0,[z1,z2,z5,z6,z819,z33])],[(0,[z290,z2,z65,z5,z6,z8])],[(0,[z229,z0,z1,z2,z5,z6]),(0,[z927,z2,z4,z5,z6,z8])],[(0,[z0,z2,z4,z415,z5,z6]),(0,[z157,z2,z4,z5,z789,z8]),(0,[z1,z2,z4,z232,z6,z88]),(0,[z499,z303,z2,z4,z5,z8]),(0,[z1,z2,z4,z5,z106,z6])],[(0,[z1,z2,z4,z5,z6,z928]),(0,[z1,z2,z4,z5,z6,z439]),(0,[z84,z1,z564,z5,z6,z8]),(0,[z929,z2,z4,z5,z6,z8]),(0,[z82,z1,z2,z4,z6,z350])],[(0,[z930,z2,z4,z5,z6,z8]),(0,[z175,z291,z1,z4,z5,z6])],[],[(0,[z1,z2,z4,z931,z6,z8]),(0,[z1,z2,z4,z40,z6,z160]),(0,[z1,z2,z4,z5,z6,z932])],[(0,[z157,z2,z4,z5,z444,z8]),(0,[z1,z2,z4,z23,z265,z8]),(0,[z811,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z933,z6,z8])],[(0,[z64,z0,z2,z4,z5,z6]),(0,[z934,z2,z4,z5,z6,z8]),(0,[z303,z2,z4,z5,z397,z8]),(0,[z1,z2,z4,z5,z935,z6])]],
   [[(0,[z2,z4,z265,z67,z6,z8]),(0,[z1,z2,z4,z5,z6,z936]),(0,[z499,z1,z293,z4,z5,z8])],[(0,[z676,z1,z2,z4,z5,z180]),(0,[z94,z2,z5,z6,z80,z8])],[(0,[z25,z178,z104,z4,z5,z6]),(0,[z2,z4,z5,z6,z328,z8]),(0,[z0,z1,z829,z4,z5,z6]),(0,[z247,z0,z2,z4,z5,z6]),(0,[z1,z2,z4,z6,z937,z8])],[(0,[z11,z1,z2,z5,z241,z6]),(0,[z11,z650,z2,z4,z5,z6]),(0,[z55,z43,z1,z2,z6,z8])],[(0,[z2,z4,z5,z234,z6,z8]),(0,[z12,z136,z1,z4,z5,z8]),(0,[z236,z14,z2,z4,z5,z6])],[(0,[z2,z4,z67,z5,z380,z6]),(0,[z1,z938,z4,z5,z6,z8])],[(0,[z1,z2,z4,z5,z6,z939]),(0,[z52,z0,z1,z2,z4,z81]),(0,[z940,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z397,z8])],[(0,[z26,z2,z4,z24,z6,z8]),(0,[z11,z662,z2,z4,z5,z6]),(0,[z1,z4,z723,z5,z6,z8]),(0,[z499,z84,z1,z4,z5,z8]),(0,[z18,z1,z2,z4,z5,z479])],[(0,[z941,z1,z2,z4,z5,z6]),(0,[z2,z4,z49,z67,z5,z6]),(0,[z1,z2,z4,z942,z5,z6]),(0,[z1,z2,z4,z943,z5,z6]),(0,[z1,z2,z4,z5,z6,z440]),(0,[z1,z2,z4,z5,z6,z475]),(0,[z1,z4,z5,z6,z188,z243]),(0,[z1,z2,z4,z53,z839,z8])],[(0,[z11,z52,z1,z2,z4,z81]),(0,[z79,z1,z4,z5,z6,z237])],[(0,[z1,z2,z944,z5,z6,z8]),(0,[z945,z1,z2,z4,z5,z6]),(0,[z946,z2,z4,z5,z6,z8]),(0,[z52,z94,z2,z4,z81,z8])],[(0,[z2,z4,z65,z5,z6,z220]),(0,[z1,z2,z4,z5,z6,z947]),(0,[z2,z948,z4,z5,z6,z8]),(0,[z949,z1,z2,z4,z5,z6]),(0,[z55,z1,z2,z4,z6,z8])],[(0,[z1,z4,z5,z6,z950,z8]),(0,[z1,z951,z4,z5,z6,z8]),(0,[z1,z2,z4,z6,z952,z8])],[(0,[z1,z90,z4,z387,z6,z8]),(0,[z1,z5,z241,z187,z6,z8])],[(0,[z389,z2,z4,z5,z6,z8]),(0,[z74,z0,z2,z4,z5,z6]),(0,[z1,z20,z4,z5,z6,z421])],[(0,[z953,z1,z2,z4,z5,z6]),(0,[z147,z1,z241,z153,z6,z8])]],
   [[(0,[z25,z712,z4,z5,z6,z8]),(0,[z26,z0,z2,z4,z202,z6]),(1,[z2,z4,z5,z6,z846]),(0,[z1,z2,z954,z5,z6,z8])],[(0,[z11,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z955]),(0,[z445,z2,z65,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z132]),(0,[z956,z1,z2,z4,z5,z6]),(0,[z291,z4,z5,z6,z16,z8])],[(0,[z678,z0,z2,z4,z5,z6]),(0,[z386,z1,z2,z487,z5,z6]),(0,[z11,z1,z883,z4,z5,z6]),(0,[z1,z2,z140,z765,z6,z8]),(0,[z1,z2,z4,z5,z92,z616])],[(0,[z957,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z958]),(0,[z959,z1,z2,z4,z5,z8]),(0,[z1,z2,z4,z5,z6,z960]),(0,[z961,z1,z4,z5,z6,z8]),(0,[z1,z2,z4,z839,z81,z8])],[(0,[z408,z0,z2,z4,z5,z6]),(0,[z170,z2,z4,z5,z73,z8]),(0,[z1,z2,z962,z4,z5,z6]),(0,[z963,z1,z2,z4,z5,z6]),(0,[z1,z427,z4,z5,z6,z8])],[(0,[z11,z374,z2,z4,z5,z6]),(0,[z964,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z965]),(0,[z2,z4,z5,z6,z966,z8])],[(0,[z1,z2,z4,z967,z6,z8]),(0,[z1,z2,z968,z5,z6,z8]),(0,[z1,z2,z969,z5,z6,z8]),(0,[z170,z69,z2,z4,z5,z8])],[(0,[z1,z2,z4,z5,z6,z970]),(0,[z11,z1,z2,z4,z23,z5]),(0,[z0,z2,z4,z67,z5,z6]),(0,[z753,z1,z2,z4,z5,z6]),(0,[z971,z2,z4,z5,z6,z8]),(0,[z1,z972,z4,z5,z6,z8])],[(0,[z0,z2,z4,z487,z5,z6]),(0,[z973,z1,z2,z4,z5,z6]),(0,[z974,z2,z4,z5,z6,z8])],[(0,[z290,z0,z2,z65,z5,z6]),(0,[z157,z2,z4,z5,z28,z96]),(0,[z1,z2,z4,z5,z6,z975]),(0,[z147,z1,z4,z761,z6,z8])],[],[(0,[z26,z0,z2,z60,z4,z6]),(0,[z0,z2,z4,z5,z382,z6]),(0,[z1,z2,z4,z5,z6,z819])],[(0,[z170,z2,z4,z507,z5,z8]),(0,[z976,z2,z4,z5,z6,z8]),(0,[z236,z2,z4,z5,z6,z38]),(0,[z1,z2,z4,z15,z6,z426])],[(0,[z303,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z977]),(0,[z2,z978,z4,z5,z6,z8])],[(0,[z35,z1,z2,z617,z6,z8])],[(0,[z979,z1,z4,z5,z6,z8]),(0,[z980,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z981])]],
   [[(0,[z1,z2,z4,z982,z5,z6]),(0,[z59,z1,z2,z4,z162,z6]),(0,[z2,z4,z581,z5,z6,z440]),(0,[z236,z2,z4,z5,z92,z6])],[(0,[z11,z1,z427,z4,z5,z6]),(0,[z1,z983,z4,z5,z6,z8])],[(0,[z1,z2,z4,z5,z6,z984]),(0,[z1,z36,z4,z5,z537,z8])],[(0,[z1,z13,z5,z187,z6,z8]),(1,[z1,z2,z765,z6,z8])],[(0,[z1,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z382,z103]),(0,[z1,z36,z4,z5,z37,z142])],[(0,[z125,z2,z4,z5,z6,z8]),(0,[z1,z2,z5,z985,z6,z8]),(0,[z165,z1,z5,z6,z80,z8])],[(0,[z1,z2,z4,z5,z6,z986]),(0,[z1,z2,z987,z5,z6,z8]),(0,[z0,z1,z2,z5,z241,z6]),(0,[z1,z91,z4,z5,z6,z142]),(0,[z79,z1,z405,z4,z5,z6]),(0,[z229,z94,z2,z5,z6,z8])],[],[(0,[z127,z192,z4,z5,z6,z8]),(0,[z82,z1,z2,z4,z113,z6]),(1,[z1,z723,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z988])],[(0,[z1,z91,z5,z241,z6,z8]),(0,[z1,z2,z4,z5,z6,z989]),(0,[z55,z111,z2,z4,z6,z8])],[(0,[z11,z64,z1,z2,z4,z5]),(0,[z990,z2,z4,z5,z6,z8]),(0,[z1,z2,z852,z4,z5,z6]),(0,[z991,z2,z4,z5,z6,z8])],[(0,[z11,z69,z2,z4,z5,z6]),(0,[z2,z4,z5,z234,z6,z992]),(0,[z183,z1,z4,z5,z6,z188]),(0,[z1,z2,z4,z5,z6,z814])],[(0,[z26,z2,z4,z373,z6,z8]),(0,[z289,z1,z2,z4,z5,z397]),(0,[z1,z2,z4,z5,z993,z8]),(0,[z165,z94,z4,z5,z6,z8])],[(0,[z2,z4,z67,z791,z6,z8]),(0,[z994,z1,z2,z4,z5,z6]),(0,[z2,z4,z5,z995,z6,z8]),(0,[z51,z2,z4,z5,z6,z38]),(0,[z183,z1,z2,z5,z6,z80])],[(0,[z996,z1,z2,z4,z6,z8]),(0,[z997,z1,z2,z4,z5,z6]),(0,[z998,z1,z2,z4,z6,z8]),(0,[z52,z782,z2,z4,z5,z6]),(0,[z2,z4,z5,z6,z177,z243])],[(0,[z165,z0,z1,z4,z5,z6]),(0,[z999,z2,z4,z5,z6,z8]),(0,[z1,z2,z1000,z5,z6,z8])]],
   [[],[(0,[z1,z4,z76,z5,z6,z8]),(0,[z64,z0,z2,z4,z65,z5])],[(0,[z1,z2,z4,z5,z6,z1001]),(0,[z11,z2,z4,z5,z6,z649]),(0,[z1,z2,z4,z5,z6,z1002]),(0,[z52,z1,z293,z4,z81,z8])],[(1,[z64,z0,z2,z4,z5]),(0,[z1,z2,z4,z5,z6,z1003]),(0,[z0,z2,z4,z546,z5,z6]),(0,[z0,z653,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6]),(0,[z11,z192,z27,z4,z5,z6]),(0,[z1004,z1,z2,z4,z5,z6]),(0,[z2,z4,z5,z6,z1005,z8])],[(0,[z1,z2,z4,z5,z6,z1006]),(0,[z1,z20,z4,z5,z6,z237]),(0,[z801,z1,z2,z4,z5,z6])],[(0,[z206,z2,z4,z5,z6,z135]),(0,[z1007,z1,z2,z4,z5,z6]),(0,[z147,z4,z234,z153,z6,z8]),(0,[z1,z2,z4,z5,z6,z1008])],[(0,[z1009,z2,z4,z5,z6,z8]),(0,[z1010,z1,z2,z4,z5,z6])],[(0,[z1,z2,z4,z5,z6,z277]),(0,[z0,z374,z2,z4,z5,z6])],[(0,[z172,z2,z4,z791,z6,z8]),(0,[z2,z4,z5,z6,z846,z8]),(0,[z1,z2,z44,z5,z45,z8])],[(0,[z0,z1,z2,z4,z23,z5]),(0,[z855,z1,z2,z4,z5,z6]),(0,[z12,z1,z4,z5,z642,z8]),(0,[z84,z1,z5,z187,z6,z8]),(0,[z289,z147,z1,z4,z153,z6])],[(0,[z26,z2,z4,z244,z6,z8]),(0,[z1,z2,z4,z5,z6,z587]),(0,[z1011,z1,z2,z4,z5,z6]),(0,[z176,z1,z2,z5,z6,z492])],[(0,[z1,z2,z4,z5,z6,z220]),(0,[z2,z4,z581,z5,z6,z8]),(0,[z1012,z2,z4,z5,z6,z8]),(0,[z176,z1,z2,z630,z5,z6])],[(0,[z1,z2,z4,z1013,z6,z8])],[(0,[z69,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z1014])],[(0,[z1,z2,z4,z5,z6,z1015]),(0,[z192,z0,z27,z4,z5,z6]),(0,[z2,z658,z65,z5,z6,z8]),(0,[z75,z2,z4,z5,z6,z8]),(0,[z1,z4,z107,z761,z6,z8]),(0,[z1016,z1,z2,z4,z5,z6])]],
   [[(0,[z1,z60,z140,z187,z6,z8]),(0,[z43,z247,z2,z5,z17,z8])],[(0,[z175,z43,z1,z2,z5,z17]),(0,[z1,z2,z4,z5,z6,z1017])],[(0,[z1,z2,z4,z5,z6,z1018]),(0,[z1,z2,z4,z5,z6,z1019]),(0,[z1,z1020,z4,z5,z6,z8])],[(0,[z11,z12,z1,z4,z5,z204]),(0,[z1021,z1,z2,z4,z5,z6])],[(0,[z0,z1,z427,z4,z5,z6]),(0,[z1022,z1,z2,z4,z5,z6]),(0,[z1,z4,z5,z37,z429,z8]),(0,[z1023,z1,z2,z4,z5,z6]),(0,[z1,z148,z4,z5,z6,z98])],[(0,[z1,z2,z765,z155,z6,z8]),(0,[z664,z1,z2,z4,z5,z22])],[(0,[z127,z4,z67,z5,z6,z8]),(0,[z100,z0,z2,z4,z65,z6]),(0,[z499,z0,z1,z2,z4,z5])],[(0,[z111,z2,z4,z5,z6,z8]),(0,[z58,z1,z2,z4,z5,z6]),(0,[z2,z4,z5,z73,z6,z1024]),(0,[z1021,z374,z2,z4,z5,z6]),(0,[z1025,z1,z2,z4,z5,z6]),(0,[z1026,z2,z4,z5,z6,z8]),(0,[z1027,z2,z4,z5,z6,z8])],[(0,[z1,z2,z4,z5,z1028,z6]),(0,[z125,z36,z4,z5,z37,z8]),(0,[z1029,z2,z4,z5,z6,z8]),(1,[z732,z2,z4,z5,z6])],[(0,[z1,z2,z4,z5,z6,z1030]),(0,[z2,z1031,z4,z65,z5,z6]),(0,[z1,z2,z4,z5,z6,z1032]),(0,[z0,z1,z2,z1033,z5,z6]),(0,[z1,z2,z1034,z5,z6,z8]),(0,[z1,z2,z4,z5,z1035,z6])],[(0,[z120,z1,z2,z4,z5,z6]),(0,[z26,z0,z2,z4,z24,z6]),(0,[z0,z2,z4,z5,z6,z582]),(0,[z1,z2,z4,z5,z1036,z6]),(0,[z1,z2,z4,z5,z1037,z8])],[(0,[z2,z129,z4,z5,z6,z8]),(0,[z66,z0,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z992]),(0,[z35,z1,z2,z155,z6,z8]),(0,[z2,z4,z6,z16,z156,z8])],[(0,[z0,z2,z4,z5,z73,z6]),(0,[z2,z4,z5,z6,z135,z307])],[(0,[z1,z4,z5,z6,z340,z8]),(0,[z1,z2,z4,z5,z1038,z8]),(0,[z1,z14,z4,z5,z6,z822]),(0,[z1039,z1,z2,z4,z5,z6])],[(0,[z1,z1040,z4,z5,z6,z8]),(0,[z0,z69,z2,z4,z5,z6]),(0,[z2,z4,z5,z6,z1041,z8]),(0,[z176,z1,z2,z531,z5,z6]),(0,[z52,z165,z1,z4,z81,z8]),(0,[z2,z4,z5,z6,z1042,z8]),(0,[z18,z1,z2,z4,z5,z437])],[(0,[z25,z104,z4,z5,z6,z8]),(0,[z64,z1,z4,z76,z5,z8])]],
   [[(0,[z0,z2,z4,z5,z6,z322]),(0,[z0,z1,z2,z756,z5,z6]),(0,[z1,z2,z4,z5,z6,z1043]),(0,[z1,z4,z5,z1044,z6,z8]),(0,[z55,z2,z4,z6,z16,z8]),(0,[z2,z4,z5,z6,z1045,z8])],[(0,[z11,z170,z2,z4,z5,z73]),(0,[z1046,z1,z2,z4,z5,z6]),(0,[z1047,z1,z2,z4,z5,z6])],[(0,[z1048,z1,z4,z5,z6,z8]),(0,[z1049,z2,z4,z5,z6,z8]),(0,[z1050,z1,z2,z4,z5,z6]),(0,[z1051,z247,z2,z4,z5,z6]),(0,[z229,z183,z1,z2,z5,z6])],[(0,[z206,z1,z2,z4,z265,z6]),(0,[z0,z2,z4,z5,z6,z638]),(0,[z1,z2,z4,z53,z435,z8]),(0,[z139,z1,z2,z5,z6,z38]),(0,[z52,z2,z4,z177,z81,z8])],[(0,[z157,z2,z4,z5,z6,z28]),(0,[z0,z2,z4,z507,z5,z6]),(0,[z1052,z1,z2,z4,z5,z6])],[(0,[z1,z2,z4,z5,z310,z22])],[(0,[z1,z2,z4,z5,z6,z1053]),(0,[z79,z1,z620,z4,z5,z6]),(0,[z84,z213,z163,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z1054]),(0,[z1055,z2,z4,z5,z6,z8]),(0,[z1,z2,z5,z1056,z6,z8])],[(0,[z1,z2,z178,z4,z5,z6]),(0,[z1,z91,z4,z248,z5,z6]),(0,[z1,z2,z4,z5,z6,z174]),(0,[z43,z1,z5,z340,z17,z8])],[(1,[z2,z4,z5,z789,z8]),(0,[z1057,z1,z2,z5,z6,z8]),(0,[z125,z2,z4,z5,z6,z174])],[(0,[z1,z2,z4,z5,z6,z1058]),(0,[z43,z1,z2,z5,z432,z8])],[(0,[z26,z2,z4,z581,z6,z8]),(0,[z2,z4,z763,z581,z5,z6])],[(0,[z499,z147,z1,z4,z153,z8])],[(0,[z0,z2,z4,z23,z65,z5]),(0,[z186,z1,z14,z4,z5,z6]),(0,[z1,z14,z4,z5,z706,z6]),(0,[z1,z1059,z4,z5,z6,z8])],[(0,[z1,z2,z4,z5,z6,z1060]),(0,[z621,z1,z2,z4,z5,z6]),(0,[z1061,z1,z2,z4,z5,z6])],[(0,[z1062,z2,z4,z5,z6,z8])],[(0,[z157,z2,z4,z5,z666,z8]),(0,[z64,z0,z1,z2,z4,z5]),(0,[z1063,z1,z2,z4,z5,z6]),(0,[z1,z4,z5,z6,z1064,z8])]],
   [[(0,[z1,z2,z4,z5,z6,z1065]),(0,[z2,z4,z1066,z5,z6,z8]),(0,[z1067,z1,z2,z4,z5,z6]),(0,[z52,z183,z1,z2,z4,z81]),(0,[z1068,z2,z4,z5,z6,z8])],[(0,[z11,z1,z2,z1069,z5,z6]),(0,[z11,z236,z2,z4,z5,z6]),(0,[z11,z2,z4,z5,z234,z6]),(0,[z1,z91,z4,z5,z106,z6]),(0,[z1,z2,z4,z5,z6,z1070]),(0,[z183,z94,z2,z4,z5,z6])],[(0,[z1,z2,z4,z5,z6,z1071]),(0,[z1072,z1,z2,z4,z5,z6])],[(0,[z64,z0,z2,z4,z5,z8]),(0,[z1073,z1,z4,z5,z6,z8]),(0,[z84,z1,z163,z5,z6,z132]),(0,[z165,z4,z5,z6,z177,z8]),(0,[z1,z2,z4,z5,z1074,z6])],[(1,[z2,z808,z5,z6,z8]),(0,[z1,z1075,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z1076,z8])],[(0,[z1,z2,z4,z5,z6,z1077]),(0,[z1,z2,z4,z5,z6,z1078]),(0,[z1,z20,z19,z5,z6,z33])],[(0,[z170,z2,z4,z5,z73,z378])],[(0,[z127,z1,z4,z5,z6,z8]),(0,[z1,z1079,z4,z5,z6,z8])],[(0,[z11,z278,z2,z4,z5,z6]),(0,[z2,z4,z5,z6,z721,z8])],[(0,[z1,z2,z4,z5,z6,z1080]),(0,[z1,z2,z4,z5,z6,z1081])],[(0,[z1082,z1,z2,z4,z5,z6]),(0,[z1,z1083,z4,z5,z6,z8]),(0,[z229,z165,z1,z5,z6,z8])],[(0,[z127,z374,z4,z5,z6,z8]),(0,[z1084,z1,z2,z4,z5,z6]),(0,[z66,z2,z808,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z1085])],[(0,[z1,z2,z4,z6,z156,z268])],[(0,[z1,z2,z4,z5,z6,z1086]),(0,[z127,z0,z4,z65,z5,z6]),(0,[z100,z127,z1,z4,z6,z8]),(0,[z1087,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z1088,z6]),(0,[z499,z147,z1,z4,z5,z8]),(0,[z1,z2,z4,z5,z1089,z8]),(0,[z1090,z2,z4,z5,z6,z8])],[(0,[z1091,z1,z4,z5,z6,z8]),(0,[z550,z0,z2,z4,z5,z6]),(0,[z200,z1,z2,z4,z6,z88])],[(0,[z1,z2,z1092,z5,z6,z8])]],
   [[(0,[z1,z2,z4,z265,z6,z8]),(0,[z127,z1,z4,z265,z6,z8]),(0,[z213,z0,z2,z4,z5,z6]),(0,[z1,z2,z4,z1093,z5,z6]),(0,[z84,z621,z1,z163,z5,z6]),(0,[z111,z4,z5,z6,z340,z8])],[(0,[z75,z2,z19,z4,z5,z6])],[(0,[z0,z2,z4,z617,z5,z6]),(0,[z172,z2,z4,z67,z6,z366]),(0,[z1094,z1,z2,z4,z5,z6])],[(0,[z1,z2,z4,z5,z6,z195]),(0,[z1095,z2,z4,z5,z6,z8])],[(0,[z1,z2,z4,z5,z6,z1096]),(0,[z100,z0,z1,z2,z4,z6]),(0,[z12,z1,z4,z5,z118,z8]),(0,[z2,z4,z5,z6,z1097,z8]),(0,[z52,z1,z4,z188,z81,z8])],[(0,[z1,z2,z4,z5,z6,z1098]),(0,[z1,z4,z1099,z5,z6,z8]),(0,[z79,z1,z4,z5,z6,z567])],[(0,[z1,z2,z4,z5,z6,z1100]),(0,[z0,z2,z4,z5,z245,z6]),(0,[z1,z2,z4,z5,z6,z378]),(0,[z1,z2,z4,z5,z1101,z6])],[(0,[z66,z2,z4,z5,z6,z28]),(0,[z1,z2,z4,z5,z6,z1102]),(0,[z1,z2,z4,z1103,z5,z6])],[(0,[z1,z2,z4,z5,z6,z1104]),(0,[z206,z290,z2,z65,z5,z6]),(0,[z0,z2,z4,z5,z6,z370]),(0,[z82,z1,z2,z4,z691,z6])],[(0,[z1,z2,z4,z1105,z6,z8])],[(0,[z1,z2,z4,z5,z6,z1106]),(0,[z1,z20,z4,z5,z6,z22]),(0,[z782,z2,z4,z5,z6,z98]),(0,[z2,z4,z1107,z5,z6,z8])],[(0,[z1,z1108,z4,z5,z6,z8]),(0,[z1109,z1,z2,z4,z5,z6]),(1,[z1,z2,z4,z6,z814])],[(0,[z1,z741,z4,z5,z6,z8]),(0,[z1110,z1,z2,z4,z5,z6])],[(0,[z2,z375,z4,z5,z73,z8]),(0,[z1,z4,z76,z265,z6,z8]),(0,[z1111,z1,z2,z4,z5,z6]),(0,[z11,z1,z148,z4,z5,z6]),(0,[z1,z2,z181,z5,z6,z33]),(1,[z1,z2,z4,z5,z749])],[(0,[z1,z2,z4,z49,z5,z6]),(0,[z127,z1,z4,z49,z5,z6]),(0,[z2,z129,z4,z5,z6,z174]),(0,[z1,z2,z19,z5,z6,z419])],[(0,[z1112,z2,z4,z5,z6,z8]),(0,[z18,z1,z2,z4,z5,z670])]],
   [[(0,[z2,z4,z5,z6,z135,z439]),(0,[z95,z157,z2,z4,z5,z96]),(0,[z2,z4,z5,z73,z225,z8]),(0,[z79,z1,z628,z4,z5,z6]),(0,[z2,z4,z5,z6,z1113,z8])],[(0,[z64,z170,z2,z4,z5,z8]),(0,[z11,z100,z1,z2,z4,z6]),(0,[z1,z293,z4,z5,z6,z48])],[(0,[z1,z1114,z4,z5,z6,z8]),(0,[z1115,z2,z4,z5,z6,z8]),(0,[z1116,z1,z2,z4,z5,z6])],[(0,[z1117,z1,z2,z4,z5,z6]),(0,[z1,z2,z60,z589,z6,z8]),(0,[z51,z2,z4,z5,z6,z8]),(0,[z1118,z1,z2,z4,z5,z6])],[(0,[z1,z14,z4,z5,z6,z421])],[(0,[z303,z91,z4,z5,z6,z8]),(0,[z1,z4,z1119,z5,z6,z8])],[(0,[z1,z2,z4,z5,z6,z1120]),(0,[z1,z2,z4,z1121,z6,z8])],[(0,[z52,z1,z2,z4,z81,z48])],[(0,[z1,z2,z4,z5,z6,z1122]),(0,[z1123,z2,z4,z5,z6,z8])],[(0,[z11,z379,z2,z4,z5,z6]),(0,[z11,z1,z90,z4,z107,z6]),(0,[z84,z1,z34,z5,z6,z8]),(0,[z1124,z2,z4,z5,z6,z8])],[(0,[z290,z2,z808,z5,z6,z8]),(1,[z100,z0,z2,z4,z6]),(0,[z1,z36,z4,z5,z37,z8])],[(0,[z1,z2,z4,z5,z1125,z8]),(0,[z1,z4,z76,z49,z5,z6]),(0,[z1,z2,z4,z1126,z6,z8]),(0,[z1127,z1,z2,z4,z5,z6])],[(0,[z35,z0,z1,z2,z155,z6]),(0,[z1,z2,z4,z5,z6,z1128]),(0,[z43,z1,z2,z156,z17,z8])],[(0,[z11,z1,z4,z5,z6,z338]),(0,[z69,z2,z4,z5,z6,z195])],[(0,[z1,z2,z4,z1129,z5,z6]),(0,[z1,z2,z4,z5,z1130,z8]),(0,[z64,z1,z2,z4,z265,z8]),(0,[z64,z1,z2,z4,z49,z5]),(0,[z1,z13,z723,z5,z6,z8]),(0,[z1,z4,z5,z6,z237,z822]),(0,[z18,z236,z2,z4,z5,z6])],[(0,[z1,z4,z5,z1131,z6,z8]),(0,[z11,z1,z36,z4,z5,z37]),(0,[z1132,z2,z4,z5,z6,z8])]],
   [[(0,[z11,z55,z1,z2,z4,z6]),(0,[z1133,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z137]),(0,[z1134,z2,z4,z5,z6,z8]),(0,[z1,z20,z4,z15,z5,z6])],[],[(0,[z1,z2,z4,z5,z6,z1135]),(0,[z838,z1,z2,z4,z5,z6])],[(1,[z2,z4,z791,z6,z8])],[(0,[z1136,z1,z2,z4,z6,z8]),(0,[z26,z2,z4,z380,z202,z6]),(0,[z1,z2,z4,z6,z1137,z8])],[(0,[z11,z1,z2,z4,z6,z156]),(0,[z1,z2,z4,z1138,z6,z8]),(0,[z84,z1,z248,z163,z5,z6]),(0,[z1,z2,z4,z1139,z5,z6]),(0,[z35,z1,z2,z525,z6,z8])],[(0,[z1,z4,z5,z187,z6,z216])],[(0,[z94,z0,z2,z4,z5,z6]),(0,[z4,z5,z6,z177,z188,z8])],[(0,[z1,z2,z358,z5,z6,z38]),(0,[z11,z452,z2,z4,z5,z6]),(0,[z1140,z1,z2,z4,z5,z8]),(0,[z1141,z1,z2,z4,z5,z6])],[],[(0,[z11,z1,z4,z5,z187,z6]),(0,[z1,z2,z4,z5,z6,z1142]),(0,[z176,z1,z2,z5,z6,z38])],[(0,[z1143,z1,z2,z4,z6,z8]),(0,[z1,z2,z4,z23,z5,z8]),(0,[z127,z1,z4,z23,z5,z8])],[(0,[z1,z2,z140,z6,z400,z8]),(0,[z1,z2,z4,z1144,z5,z6]),(0,[z1145,z1,z2,z5,z6,z8])],[(0,[z2,z4,z67,z5,z6,z277]),(0,[z1,z2,z4,z5,z92,z133]),(0,[z1,z2,z4,z765,z6,z8]),(0,[z1146,z2,z4,z5,z6,z8])],[(0,[z1,z2,z4,z5,z6,z1147]),(0,[z147,z1,z4,z153,z6,z360])],[(0,[z1,z14,z603,z4,z5,z6]),(0,[z94,z4,z5,z6,z188,z8])]],
   [[(0,[z192,z27,z4,z5,z6,z277]),(0,[z66,z0,z2,z3,z5,z6]),(0,[z157,z0,z2,z44,z4,z5]),(0,[z0,z1,z148,z4,z5,z6]),(0,[z12,z1,z4,z5,z204,z8]),(0,[z1,z2,z4,z6,z814,z160])],[(0,[z2,z4,z5,z73,z485,z8]),(0,[z1,z1148,z2,z4,z5,z6]),(0,[z11,z1,z4,z5,z6,z188]),(0,[z1149,z1,z4,z5,z6,z8]),(1,[z1,z2,z5,z726,z8]),(0,[z1118,z111,z2,z4,z5,z6])],[(0,[z43,z157,z0,z2,z4,z5]),(0,[z291,z1,z4,z5,z6,z268]),(0,[z183,z2,z4,z5,z6,z177])],[(0,[z290,z2,z184,z5,z6,z8]),(0,[z100,z1,z2,z4,z49,z6]),(0,[z1,z2,z4,z5,z6,z1150]),(0,[z11,z172,z2,z4,z67,z6]),(0,[z43,z0,z1,z2,z5,z17]),(0,[z1151,z2,z4,z5,z6,z8]),(0,[z1,z1152,z4,z5,z6,z8]),(0,[z1,z1153,z4,z5,z6,z8])],[(0,[z1,z1154,z4,z5,z6,z8])],[(0,[z1155,z1,z2,z4,z5,z6]),(0,[z183,z165,z1,z4,z5,z6])],[(0,[z1,z2,z4,z5,z6,z1156]),(0,[z1,z2,z4,z5,z6,z1157]),(0,[z2,z4,z5,z6,z16,z718])],[(0,[z1,z2,z4,z5,z1158,z6]),(0,[z1,z2,z4,z5,z6,z1159]),(0,[z295,z1,z2,z5,z106,z6]),(0,[z1160,z2,z4,z5,z6,z8])],[(0,[z157,z2,z4,z5,z6,z220]),(0,[z1,z2,z4,z5,z6,z1161]),(0,[z1162,z1,z2,z4,z5,z6]),(0,[z732,z2,z4,z140,z5,z6]),(0,[z1,z2,z4,z6,z839,z8])],[(0,[z1,z1163,z4,z5,z6,z8]),(0,[z1164,z1,z2,z4,z5,z6])],[(0,[z1,z2,z4,z5,z6,z1165])],[(0,[z2,z4,z65,z5,z6,z366]),(0,[z1166,z1,z2,z5,z6,z8]),(0,[z1,z2,z4,z5,z1167,z8]),(0,[z499,z1,z91,z4,z5,z8]),(0,[z1168,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z243])],[(0,[z0,z1,z90,z4,z107,z6]),(0,[z11,z2,z129,z4,z5,z6]),(0,[z1,z4,z5,z37,z847,z8])],[(0,[z1,z2,z4,z5,z6,z1169]),(0,[z247,z2,z4,z5,z6,z8]),(0,[z1,z4,z5,z6,z822,z39]),(0,[z1,z2,z4,z5,z6,z1170])],[(0,[z1,z2,z4,z5,z6,z1171]),(0,[z2,z4,z5,z73,z348,z8]),(0,[z4,z5,z6,z16,z340,z8])],[(0,[z1,z2,z4,z5,z1172,z8]),(0,[z26,z465,z2,z4,z6,z8]),(0,[z1,z4,z5,z6,z1173,z8]),(0,[z1174,z2,z4,z5,z6,z8])]],
   [[(0,[z399,z0,z2,z4,z5,z6])],[(0,[z2,z3,z5,z6,z349,z8]),(0,[z1175,z2,z4,z5,z6,z8])],[(0,[z11,z157,z2,z4,z5,z96])],[(0,[z1,z1176,z2,z4,z5,z6]),(0,[z1177,z2,z4,z5,z6,z8]),(0,[z1,z36,z4,z5,z37,z137]),(0,[z1,z2,z4,z5,z6,z822]),(0,[z1178,z2,z4,z5,z6,z8]),(0,[z1179,z1,z2,z4,z5,z6])],[(0,[z1180,z1,z2,z4,z5,z6]),(0,[z324,z0,z2,z4,z5,z6]),(0,[z295,z1,z2,z5,z397,z8])],[(0,[z1,z2,z1181,z5,z6,z8]),(0,[z236,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z1182,z6]),(0,[z1,z1183,z4,z5,z6,z8]),(0,[z1184,z1,z2,z4,z5,z6])],[(0,[z270,z2,z65,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z1185]),(0,[z11,z555,z2,z4,z5,z6]),(0,[z11,z2,z4,z5,z6,z83]),(0,[z2,z4,z5,z6,z1186,z8]),(0,[z1,z2,z4,z5,z22,z749])],[(0,[z1051,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z600,z6]),(0,[z1,z14,z4,z5,z6,z675])],[(0,[z0,z1,z2,z4,z6,z156]),(0,[z55,z43,z1,z2,z17,z8])],[(0,[z192,z4,z546,z5,z6,z8]),(0,[z84,z1,z163,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z1187])],[(0,[z1,z4,z5,z1188,z6,z8]),(0,[z1189,z2,z4,z5,z6,z8])],[(0,[z1,z2,z4,z5,z6,z1190]),(0,[z0,z452,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1191]),(0,[z18,z51,z2,z4,z5,z6])],[(0,[z1,z4,z5,z6,z1192,z8]),(1,[z1,z4,z761,z6,z8])],[(0,[z1,z2,z4,z5,z6,z1193]),(0,[z84,z374,z163,z5,z6,z8]),(0,[z1,z36,z4,z5,z37,z174])],[(0,[z1,z2,z4,z5,z1194,z8]),(0,[z1,z2,z1195,z4,z5,z6])],[(0,[z1196,z1,z2,z5,z6,z8])]],
   [[(0,[z100,z1,z4,z76,z6,z8]),(0,[z11,z499,z1,z2,z4,z5]),(0,[z1,z4,z5,z6,z1197,z8])],[(0,[z1198,z1,z2,z4,z5,z6])],[],[(0,[z157,z2,z178,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z326]),(0,[z1,z1199,z4,z5,z6,z8]),(0,[z43,z111,z2,z5,z17,z8])],[(0,[z1200,z1,z2,z4,z5,z6])],[(0,[z0,z2,z4,z117,z5,z6]),(0,[z1198,z374,z2,z4,z5,z6]),(0,[z213,z2,z4,z5,z6,z132])],[],[(0,[z0,z236,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z234,z6]),(0,[z428,z0,z2,z4,z5,z6])],[(0,[z0,z1,z2,z759,z5,z6]),(0,[z11,z2,z4,z5,z6,z16]),(0,[z1201,z2,z4,z5,z6,z8])],[(0,[z2,z4,z808,z5,z6,z8]),(0,[z1,z1202,z4,z5,z6,z8]),(0,[z0,z2,z4,z396,z5,z6]),(0,[z84,z1,z461,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z1203]),(0,[z1,z2,z60,z140,z6,z216]),(0,[z1,z1204,z4,z5,z6,z8]),(0,[z2,z4,z1205,z5,z6,z8])],[(0,[z170,z2,z4,z5,z573,z8]),(0,[z26,z58,z2,z4,z202,z6]),(0,[z1,z2,z4,z1206,z6,z8])],[(0,[z66,z2,z4,z5,z6,z220]),(0,[z26,z0,z2,z4,z5,z6]),(0,[z1,z4,z5,z6,z1207,z8]),(0,[z11,z1,z2,z901,z5,z6]),(0,[z499,z1,z2,z4,z5,z106])],[(0,[z26,z2,z4,z591,z6,z8]),(0,[z512,z1,z4,z5,z6,z237]),(0,[z1208,z1,z2,z4,z5,z6]),(0,[z1209,z2,z4,z5,z6,z8]),(0,[z2,z4,z5,z6,z1210,z8])],[(0,[z0,z2,z4,z656,z5,z6]),(0,[z1211,z1,z2,z5,z6,z8]),(0,[z1212,z1,z2,z4,z5,z6]),(0,[z1,z2,z60,z6,z261,z8]),(0,[z1179,z69,z2,z4,z5,z6]),(0,[z82,z1,z2,z4,z6,z88])],[(0,[z1213,z1,z2,z4,z5,z6]),(0,[z1214,z1,z2,z4,z5,z6])],[(0,[z192,z27,z4,z5,z6,z8]),(0,[z2,z4,z5,z1215,z6,z8]),(0,[z157,z2,z644,z4,z5,z8]),(0,[z157,z0,z2,z4,z5,z73]),(0,[z0,z2,z129,z4,z5,z6])]],
   [[(0,[z2,z4,z5,z73,z789,z8]),(0,[z374,z2,z4,z5,z6,z132]),(0,[z1,z91,z5,z6,z643,z8]),(0,[z1216,z2,z4,z5,z6,z8]),(0,[z51,z2,z4,z5,z6,z33]),(0,[z1217,z2,z4,z5,z6,z8])],[(0,[z1,z2,z4,z5,z6,z1218]),(0,[z11,z51,z2,z4,z5,z6]),(0,[z1219,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z6,z156,z8]),(0,[z1,z1220,z4,z5,z6,z8])],[(0,[z647,z0,z2,z4,z5,z6]),(0,[z295,z1,z2,z5,z6,z8]),(0,[z1,z4,z5,z6,z338,z8]),(0,[z1221,z2,z4,z5,z6,z8]),(0,[z1,z1222,z2,z4,z5,z6]),(0,[z175,z111,z2,z4,z5,z6]),(0,[z1223,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z1224]),(0,[z1,z2,z696,z5,z6,z33])],[(0,[z26,z127,z4,z5,z6,z8]),(0,[z211,z1,z2,z424,z5,z6]),(0,[z1225,z2,z4,z5,z6,z8])],[(0,[z1,z2,z4,z5,z6,z1226]),(0,[z100,z0,z2,z4,z6,z8])],[],[(0,[z266,z2,z65,z5,z6,z8]),(0,[z1,z148,z4,z5,z6,z48])],[(0,[z29,z1,z2,z4,z5,z493]),(0,[z11,z94,z2,z4,z5,z6]),(0,[z147,z1,z4,z634,z6,z8]),(0,[z1227,z1,z2,z4,z5,z6]),(0,[z1,z4,z5,z6,z1228,z8])],[(0,[z1229,z2,z4,z5,z6,z8])],[(0,[z1230,z2,z4,z5,z6,z8])],[(0,[z1,z2,z4,z5,z6,z360])],[(0,[z2,z4,z67,z5,z6,z378]),(0,[z1231,z213,z2,z4,z5,z6]),(0,[z2,z4,z5,z6,z1232,z8]),(0,[z1,z2,z4,z15,z6,z814])],[(0,[z712,z104,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z366]),(0,[z1,z2,z19,z5,z6,z590])],[(0,[z1,z36,z4,z5,z159,z8]),(0,[z2,z4,z5,z6,z1233,z8])],[],[(0,[z1,z2,z4,z5,z6,z1234]),(0,[z1,z2,z4,z5,z6,z1235]),(0,[z2,z5,z234,z241,z6,z8]),(0,[z1236,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z1237])]],
   [[(0,[z11,z229,z1,z2,z5,z6]),(0,[z1,z2,z4,z5,z6,z1238]),(0,[z1,z20,z4,z5,z6,z103])],[(0,[z2,z4,z5,z789,z96,z8]),(0,[z0,z1,z2,z1239,z5,z6]),(0,[z417,z0,z2,z4,z5,z6])],[(0,[z11,z127,z1,z4,z5,z6]),(0,[z1,z4,z107,z6,z562,z8])],[(0,[z374,z2,z4,z5,z6,z8]),(0,[z55,z0,z1,z2,z4,z6]),(0,[z289,z1,z2,z5,z241,z6]),(0,[z1,z2,z5,z6,z80,z8])],[(0,[z1240,z1,z2,z4,z5,z8]),(0,[z1,z2,z4,z5,z6,z1241]),(0,[z1,z2,z4,z1242,z6,z8]),(0,[z170,z2,z4,z5,z789,z8]),(0,[z1243,z1,z2,z4,z5,z6]),(1,[z1,z4,z5,z847,z8]),(0,[z52,z165,z1,z4,z5,z8])],[(0,[z2,z4,z5,z6,z83,z307]),(0,[z147,z0,z1,z4,z153,z6]),(0,[z1,z2,z4,z5,z6,z1244]),(0,[z303,z289,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1245]),(0,[z732,z2,z4,z5,z6,z475]),(0,[z43,z2,z5,z16,z17,z8])],[(0,[z66,z2,z178,z4,z5,z6]),(0,[z915,z1,z2,z4,z5,z6]),(0,[z11,z1,z2,z5,z6,z80]),(0,[z1246,z2,z4,z5,z6,z8]),(0,[z1,z2,z5,z6,z38,z819])],[(0,[z1,z2,z4,z5,z1247,z8]),(0,[z157,z0,z2,z4,z5,z96]),(0,[z2,z4,z1248,z5,z6,z8]),(0,[z176,z1,z2,z5,z6,z819])],[(0,[z1,z1249,z2,z4,z5,z6]),(0,[z2,z4,z5,z73,z6,z28]),(0,[z84,z1,z723,z5,z6,z8]),(0,[z43,z1,z2,z5,z17,z8]),(0,[z1,z2,z4,z5,z6,z1250])],[(0,[z11,z295,z1,z2,z5,z6])],[(0,[z471,z1,z2,z4,z24,z6]),(0,[z1251,z1,z2,z4,z5,z6]),(0,[z1,z20,z4,z5,z6,z39]),(0,[z176,z236,z2,z5,z6,z38])],[(0,[z0,z2,z4,z5,z722,z6]),(0,[z1,z4,z5,z6,z1252,z8]),(0,[z1,z2,z19,z5,z6,z819]),(0,[z1,z2,z4,z5,z6,z1253])],[(0,[z1,z2,z4,z5,z1254,z6]),(0,[z1,z2,z4,z5,z6,z1255])],[(0,[z1,z2,z4,z5,z6,z1256]),(0,[z290,z76,z65,z5,z6,z8]),(0,[z127,z0,z1,z4,z5,z6]),(0,[z1,z1257,z4,z5,z6,z8]),(0,[z2,z4,z1258,z5,z6,z8]),(0,[z2,z4,z5,z6,z1259,z8]),(0,[z10,z51,z2,z4,z5,z6])],[(0,[z1,z2,z4,z5,z6,z1260]),(0,[z1,z1261,z4,z5,z6,z8])],[(0,[z1,z2,z4,z5,z6,z1262]),(0,[z1,z2,z4,z1263,z5,z6])]],
   [[(0,[z206,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1264])],[(0,[z176,z1,z2,z487,z5,z6]),(0,[z945,z303,z2,z4,z5,z6]),(0,[z289,z1,z2,z4,z5,z6])],[(0,[z26,z2,z4,z5,z380,z6]),(0,[z11,z75,z2,z4,z5,z6]),(0,[z1,z2,z5,z106,z241,z6]),(0,[z56,z236,z2,z4,z5,z6])],[(0,[z0,z1,z4,z5,z6,z338]),(0,[z1,z2,z4,z5,z6,z1265])],[(0,[z1,z712,z4,z5,z6,z8]),(0,[z192,z374,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z1266]),(0,[z0,z51,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1267]),(0,[z1,z2,z4,z5,z6,z1268]),(0,[z1,z393,z4,z5,z6,z237]),(0,[z43,z1,z2,z5,z17,z195]),(0,[z111,z2,z4,z6,z156,z8])],[(0,[z0,z1,z36,z4,z5,z37]),(0,[z1,z2,z723,z5,z6,z8])],[(0,[z206,z1,z2,z4,z23,z5])],[(0,[z1269,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1270]),(0,[z1,z2,z4,z5,z6,z1271]),(0,[z175,z1,z2,z4,z5,z6]),(0,[z1,z5,z6,z188,z80,z8])],[(0,[z1,z2,z4,z5,z722,z6]),(0,[z172,z0,z2,z4,z67,z6]),(0,[z11,z303,z2,z4,z5,z6]),(0,[z2,z4,z5,z1272,z6,z8]),(0,[z1,z2,z4,z5,z6,z1273]),(0,[z1,z4,z5,z847,z204,z8])],[],[(0,[z2,z4,z5,z6,z789,z8]),(0,[z1,z1274,z2,z4,z5,z6]),(0,[z1,z2,z5,z45,z116,z8])],[(0,[z1,z2,z4,z5,z6,z1275]),(0,[z1,z2,z4,z5,z6,z1276]),(0,[z1,z293,z4,z5,z6,z8])],[(0,[z1,z2,z4,z5,z1277,z8]),(0,[z1278,z2,z4,z5,z6,z8]),(0,[z1,z2,z60,z140,z6,z97]),(0,[z247,z2,z4,z5,z6,z195])],[(0,[z2,z4,z5,z234,z6,z1279]),(0,[z816,z389,z2,z4,z5,z6])],[(0,[z290,z64,z2,z65,z5,z8]),(0,[z84,z303,z4,z5,z6,z8])],[(0,[z1,z2,z4,z5,z6,z300]),(0,[z1,z2,z4,z5,z1280,z6]),(0,[z1,z2,z1239,z5,z6,z8]),(0,[z1,z90,z4,z761,z6,z8]),(0,[z1,z2,z4,z5,z6,z1281]),(0,[z1282,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z264,z103])]],
   [[(0,[z0,z1,z4,z5,z187,z6]),(0,[z1,z2,z4,z5,z92,z749])],[(0,[z732,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z839,z8])],[(0,[z1,z2,z4,z5,z6,z1283]),(0,[z2,z4,z5,z6,z733,z475]),(0,[z43,z69,z2,z5,z17,z8]),(0,[z236,z2,z4,z5,z6,z33])],[(0,[z25,z0,z104,z4,z5,z6]),(0,[z64,z2,z3,z4,z5,z8]),(0,[z452,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z1284]),(0,[z1285,z1,z2,z4,z5,z6]),(0,[z12,z1,z293,z4,z5,z8])],[(0,[z1,z2,z4,z5,z6,z1286]),(0,[z499,z1,z2,z5,z241,z8]),(0,[z1,z2,z4,z5,z6,z1287])],[],[(0,[z1288,z1,z2,z4,z5,z6]),(0,[z1289,z1,z2,z4,z5,z6])],[(0,[z0,z1,z4,z5,z6,z188]),(0,[z291,z1,z4,z5,z6,z8]),(0,[z1290,z1,z2,z4,z5,z6])],[(0,[z157,z0,z2,z4,z5,z493]),(0,[z0,z1,z4,z1291,z5,z6]),(0,[z93,z0,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z1292,z6]),(0,[z1,z240,z4,z5,z6,z39]),(0,[z1,z4,z5,z6,z237,z421]),(0,[z2,z4,z5,z6,z16,z856]),(0,[z1,z2,z4,z5,z6,z1293]),(0,[z1,z2,z4,z6,z88,z814])],[(0,[z206,z64,z1,z2,z4,z5]),(0,[z1294,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z6,z80])],[(0,[z11,z26,z2,z4,z202,z6]),(0,[z466,z0,z2,z4,z5,z6]),(0,[z295,z2,z5,z234,z6,z8])],[(0,[z1,z2,z5,z6,z1295,z8]),(0,[z1,z4,z5,z6,z822,z8])],[(0,[z1,z2,z4,z1296,z5,z6]),(0,[z1,z1297,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1298]),(0,[z1299,z1,z2,z4,z5,z6]),(0,[z2,z4,z5,z6,z16,z268]),(0,[z1,z2,z4,z5,z6,z1300])],[(0,[z1,z2,z4,z5,z6,z1301]),(0,[z207,z75,z2,z4,z5,z6])],[(0,[z127,z104,z4,z5,z6,z8]),(0,[z64,z2,z4,z67,z5,z8]),(0,[z1,z2,z4,z5,z6,z1302]),(0,[z1,z1303,z2,z4,z5,z6]),(1,[z1,z2,z4,z839,z8])],[(0,[z11,z414,z2,z4,z5,z6])]],
   [[(0,[z11,z1,z1257,z4,z5,z6]),(0,[z1,z4,z5,z37,z302,z8]),(0,[z2,z60,z581,z140,z6,z8])],[],[(0,[z1,z2,z4,z5,z6,z1304]),(0,[z499,z1,z2,z4,z5,z8]),(0,[z35,z1,z2,z663,z6,z8]),(0,[z1,z1305,z4,z5,z6,z8])],[(0,[z0,z2,z4,z184,z5,z6])],[(0,[z1,z4,z1306,z5,z6,z8])],[(0,[z290,z2,z265,z65,z6,z8]),(0,[z0,z75,z2,z4,z5,z6]),(0,[z11,z291,z1,z4,z5,z6]),(0,[z11,z2,z4,z5,z6,z846]),(0,[z1307,z2,z4,z5,z6,z8]),(0,[z43,z1,z2,z5,z268,z17]),(0,[z1308,z1,z2,z4,z5,z6])],[(0,[z2,z178,z4,z5,z73,z6]),(0,[z1309,z2,z4,z5,z6,z8])],[(0,[z1310,z1,z2,z4,z6,z8]),(0,[z1,z1311,z2,z4,z5,z6]),(0,[z35,z1,z2,z765,z6,z8])],[(0,[z66,z0,z2,z424,z5,z6]),(0,[z11,z2,z4,z5,z6,z177]),(0,[z1,z2,z4,z5,z6,z98])],[(0,[z1,z4,z5,z6,z1312,z8]),(0,[z1,z2,z4,z1313,z5,z6])],[(0,[z100,z2,z4,z6,z135,z8]),(0,[z1,z2,z4,z5,z6,z1314]),(0,[z26,z2,z4,z791,z6,z8]),(0,[z0,z2,z4,z5,z280,z6]),(0,[z11,z1,z2,z4,z53,z78]),(0,[z1,z2,z19,z521,z5,z6])],[(0,[z213,z2,z4,z5,z6,z8]),(0,[z11,z165,z1,z4,z5,z6]),(0,[z1004,z303,z2,z4,z5,z6])],[(0,[z1315,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1316]),(0,[z0,z2,z4,z5,z6,z83])],[(0,[z290,z2,z49,z65,z5,z6]),(0,[z206,z100,z1,z2,z4,z6]),(0,[z0,z1,z1202,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1279]),(0,[z1,z14,z4,z5,z6,z39])],[(0,[z1,z2,z4,z1317,z6,z8])],[(0,[z2,z4,z5,z1318,z6,z8]),(0,[z1,z2,z4,z5,z6,z1319])]],
   [[(0,[z295,z289,z1,z2,z5,z6])],[(0,[z1,z2,z4,z5,z6,z1320]),(0,[z1321,z1,z2,z4,z5,z6]),(0,[z176,z452,z2,z5,z6,z38])],[(0,[z0,z2,z4,z5,z593,z6]),(0,[z1,z2,z1322,z5,z6,z8])],[(0,[z1,z2,z1069,z5,z6,z8]),(0,[z1323,z1,z4,z5,z6,z8]),(0,[z1324,z1,z2,z4,z5,z6]),(0,[z1325,z1,z2,z4,z5,z6])],[(0,[z1,z1326,z4,z5,z6,z8]),(0,[z11,z1,z4,z5,z6,z340]),(0,[z1,z4,z315,z153,z6,z8]),(0,[z499,z1,z36,z4,z5,z8])],[(0,[z291,z111,z4,z5,z6,z8])],[(0,[z1,z1327,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z1328]),(0,[z1,z2,z4,z5,z92,z269])],[(0,[z1,z2,z4,z5,z1329,z8]),(0,[z1330,z1,z2,z4,z5,z6])],[(0,[z0,z2,z4,z65,z5,z6]),(0,[z1,z2,z4,z5,z6,z1331]),(0,[z136,z1,z4,z153,z6,z8]),(0,[z1,z2,z4,z5,z6,z1332])],[],[(0,[z43,z1,z2,z5,z726,z8])],[(0,[z64,z1,z2,z4,z5,z8]),(0,[z157,z69,z2,z4,z5,z8]),(0,[z1,z1333,z4,z5,z6,z8]),(0,[z1,z19,z5,z6,z338,z33])],[(0,[z1,z2,z4,z1334,z5,z8]),(0,[z1,z2,z4,z5,z6,z1335]),(0,[z1073,z0,z1,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1336]),(0,[z1337,z1,z4,z5,z6,z8])],[(0,[z11,z2,z4,z5,z6,z328]),(0,[z1,z2,z4,z5,z6,z421]),(0,[z1,z2,z4,z5,z1338,z6])],[(0,[z1,z2,z4,z5,z6,z1339]),(0,[z0,z2,z4,z5,z6,z16]),(0,[z1,z2,z4,z15,z24,z6]),(0,[z11,z389,z2,z4,z5,z6]),(0,[z1340,z2,z4,z5,z6,z8]),(0,[z1,z36,z293,z4,z5,z8]),(0,[z35,z1,z2,z102,z6,z8])],[(0,[z64,z192,z2,z4,z5,z8]),(0,[z1,z2,z5,z726,z17,z8])]],
   [[(0,[z1,z2,z1033,z5,z6,z8]),(0,[z1,z2,z4,z5,z1341,z6]),(0,[z1,z2,z4,z1342,z5,z6])],[(0,[z64,z2,z104,z4,z5,z8]),(0,[z1,z2,z44,z5,z726,z8]),(0,[z1,z2,z4,z5,z6,z749])],[(0,[z192,z412,z4,z5,z6,z8]),(0,[z1,z4,z1291,z5,z6,z8]),(0,[z2,z4,z15,z6,z328,z160])],[(0,[z1,z2,z4,z5,z6,z1343]),(0,[z176,z75,z2,z4,z5,z6])],[(0,[z1,z2,z4,z265,z49,z6]),(0,[z1,z2,z4,z5,z1344,z6]),(0,[z1,z2,z4,z5,z106,z397]),(0,[z1,z14,z4,z196,z5,z6]),(0,[z2,z4,z5,z6,z1345,z8])],[(0,[z0,z4,z76,z65,z5,z6]),(0,[z11,z1,z4,z76,z5,z6]),(0,[z2,z1346,z4,z5,z6,z8]),(0,[z1,z2,z4,z5,z6,z1347]),(0,[z1,z2,z4,z5,z6,z1348])],[(0,[z25,z565,z4,z5,z6,z8]),(0,[z2,z808,z65,z5,z6,z8]),(0,[z157,z2,z4,z5,z7,z8]),(0,[z2,z4,z5,z6,z1349,z8])],[(0,[z125,z2,z4,z5,z6,z30]),(0,[z1350,z1,z4,z5,z6,z8])],[(0,[z2,z4,z67,z6,z158,z8]),(0,[z0,z2,z4,z5,z6,z846]),(0,[z1,z2,z4,z5,z6,z1351]),(0,[z882,z1,z2,z4,z5,z6]),(0,[z175,z1,z2,z4,z6,z156]),(0,[z1352,z2,z4,z5,z6,z8])],[(0,[z1,z2,z4,z6,z1353,z8]),(0,[z1,z2,z60,z765,z6,z8]),(0,[z2,z1354,z4,z5,z6,z8])],[(0,[z0,z2,z4,z5,z6,z1024])],[(0,[z1,z2,z4,z1355,z6,z8]),(0,[z1,z2,z4,z5,z6,z1356]),(0,[z2,z4,z5,z106,z234,z6]),(0,[z1,z2,z4,z5,z6,z1357]),(0,[z389,z2,z4,z5,z6,z97]),(0,[z2,z4,z5,z1358,z6,z8]),(0,[z1,z2,z4,z1359,z5,z6]),(0,[z229,z2,z5,z6,z177,z8])],[(0,[z1,z2,z4,z5,z6,z1360]),(0,[z2,z4,z5,z73,z6,z220]),(0,[z477,z0,z2,z4,z5,z6]),(0,[z0,z2,z673,z4,z5,z6]),(0,[z1361,z1,z2,z4,z5,z6]),(0,[z1362,z2,z4,z5,z6,z8])],[(0,[z1363,z1,z2,z4,z5,z6]),(0,[z1,z4,z5,z187,z6,z475])],[(0,[z544,z1,z32,z4,z5,z6]),(0,[z1231,z1,z2,z4,z5,z6]),(0,[z11,z1,z20,z4,z5,z6]),(0,[z671,z1,z2,z4,z6,z88])],[(0,[z1,z2,z4,z5,z6,z1364]),(0,[z1,z2,z262,z5,z6,z33])]],
   [[(0,[z1,z2,z4,z5,z6,z1365])],[(0,[z553,z104,z4,z5,z6,z8]),(0,[z0,z2,z1031,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1366]),(0,[z289,z2,z4,z5,z234,z6]),(0,[z1,z2,z19,z5,z6,z33])],[(0,[z1,z2,z4,z5,z6,z1367]),(0,[z94,z2,z4,z5,z6,z8]),(0,[z1368,z1,z2,z4,z5,z6]),(0,[z11,z1,z293,z4,z5,z6])],[(0,[z1,z4,z5,z6,z847,z8]),(0,[z1111,z94,z2,z4,z5,z6]),(0,[z82,z75,z2,z4,z5,z6])],[(0,[z1369,z2,z4,z5,z6,z8]),(0,[z1,z2,z4,z15,z355,z6]),(0,[z52,z1,z2,z4,z81,z8]),(0,[z51,z2,z4,z5,z6,z160])],[(0,[z64,z69,z2,z4,z5,z8]),(0,[z1,z2,z4,z6,z1370,z8]),(0,[z0,z2,z4,z5,z573,z6]),(0,[z0,z2,z4,z5,z6,z298]),(0,[z1,z2,z4,z5,z6,z846]),(0,[z1,z1371,z2,z4,z5,z6]),(0,[z1,z1372,z4,z5,z6,z8])],[(0,[z100,z1,z2,z4,z23,z8]),(0,[z12,z1,z4,z5,z847,z8])],[(0,[z26,z2,z4,z5,z6,z277]),(0,[z1,z2,z4,z5,z6,z1373]),(0,[z1,z2,z4,z5,z6,z1024]),(0,[z0,z1,z4,z5,z6,z340]),(0,[z52,z1,z2,z4,z432,z8])],[(0,[z157,z2,z4,z5,z6,z366]),(0,[z1,z20,z4,z5,z6,z8]),(0,[z2,z4,z5,z6,z1374,z8])],[(0,[z11,z0,z2,z4,z5,z6])],[(0,[z1,z2,z4,z5,z6,z1375]),(0,[z873,z125,z2,z4,z5,z6]),(0,[z1,z2,z4,z1376,z6,z8])],[(0,[z1,z2,z5,z6,z1377,z8]),(0,[z1,z2,z4,z1378,z6,z8]),(0,[z1379,z1,z4,z5,z6,z8])],[(0,[z11,z1,z2,z4,z5,z397]),(0,[z1380,z2,z4,z5,z6,z8])],[(0,[z1,z2,z4,z5,z6,z1381])],[(0,[z192,z385,z4,z5,z6,z8]),(0,[z1,z2,z1031,z4,z5,z6]),(0,[z1,z2,z4,z5,z1382,z8])],[(0,[z290,z64,z2,z4,z5,z8]),(0,[z1383,z1,z4,z5,z6,z8]),(0,[z445,z157,z2,z4,z5,z8]),(0,[z1,z2,z4,z5,z92,z180])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 511) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 511).take 514) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1025).take 297) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1322)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [511, 514, 297] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 162).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 162).take 156).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 318).take 160).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 478).take 34).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [162, 156, 160, 34] = true :=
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

end PEqualNP.Outside.L_meta_83547

theorem PEqualNP.Outside.L_meta_83547 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3939033216 * 2 ^ 32 + 3901284480) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3939033216 * 2 ^ 32 + 3901284480) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_83547.solve