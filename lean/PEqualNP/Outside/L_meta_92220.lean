import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_92220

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
  Nat.testBit (4008372928 * 2 ^ 32 + 4003520640) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x000b62de061ae1b0#64 ++ 0x2000b62de061ae1b#64 ++ 0xd11fe7fe0e3fe3fb#64 ++ 0xbd11fe7fe0e3fe3f#64 : BitVec 256),
   (0x066709c2d6c62c50#64 ++ 0x4066709c2d6c62c5#64 ++ 0xeee719c7f7c63c7d#64 ++ 0xfeee719c7f7c63c7#64 : BitVec 256),
   (0x70b81605780556e0#64 ++ 0x870b81605780556e#64 ++ 0xf0f81e07f807ffff#64 ++ 0xef0f81e07f807fff#64 : BitVec 256),
   (0x3b001d682b683b04#64 ++ 0x13b001d682b683b0#64 ++ 0x7f001ff83ff83f8e#64 ++ 0xf7f001ff83ff83f8#64 : BitVec 256),
   (0xbdf5a0003db78002#64 ++ 0x0bdf5a0003db7800#64 ++ 0xbfffe0003fffc000#64 ++ 0xfbfffe0003fffc00#64 : BitVec 256),
   (0xffdedfb780000001#64 ++ 0x1ffdedfb78000000#64 ++ 0xffffffffc0000000#64 ++ 0xdffffffffc000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [12, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x000b62de061ae1b0 0x2000b62de061ae1b 0xd11fe7fe0e3fe3fb 0xbd11fe7fe0e3fe3f

def z1 : W := mkw 0x04670082d4860450 0x404670082d486045 0x80e70007c0060071 0x080e70007c006007

def z2 : W := mkw 0x066709c2d6c62c50 0x4066709c2d6c62c5 0xeee719c7f7c63c7d 0xfeee719c7f7c63c7

def z3 : W := mkw 0x3f671deaffee3f54 0x53f671deaffee3f5 0xffe71ffffffe3fff 0xfffe71ffffffe3ff

def z4 : W := mkw 0x70b81605780556e0 0x870b81605780556e 0xf0f81e07f807ffff 0xef0f81e07f807fff

def z5 : W := mkw 0xbdf5a0003db78002 0x0bdf5a0003db7800 0xbfffe0003fffc000 0xfbfffe0003fffc00

def z6 : W := mkw 0xffdedfb780000001 0x1ffdedfb78000000 0xffffffffc0000000 0xdffffffffc000000

def z7 : W := mkw 0x3b001d682b683b04 0x13b001d682b683b0 0x7f001ff83ff83f8e 0xf7f001ff83ff83f8

def z8 : W := mkw 0x84f5a0003db78002 0x084f5a0003db7800 0x80ffe0003fffc000 0x280ffe0003fffc00

def z9 : W := mkw 0x020a5ffe02487bb4 0x3020a5ffe02487bb 0x40001ffe00003fff 0x040001ffe00003ff

def z10 : W := mkw 0x0000004042402c50 0x40000004042402c5 0x0000000000003c7d 0x00000000000003c7

def z11 : W := mkw 0xbdf5a0407ff7ac52 0x4bdf5a0407ff7ac5 0xbfffe0003ffffc7d 0xfbfffe0003ffffc7

def z12 : W := mkw 0xbff5bd683fffbb06 0x1bff5bd683fffbb0 0xfffffff83fffff8e 0xffffffff83fffff8

def z13 : W := mkw 0xfdfdb6057db7d6e2 0x8fdfdb6057db7d6e 0xfffffe07ffffffff 0xffffffe07fffffff

def z14 : W := mkw 0x3b213d683fffbb06 0x13b213d683fffbb0 0x7f001ff83fffff8e 0xf7f001ff83fffff8

def z15 : W := mkw 0xffd69da380000001 0x1ffd69da38000000 0xeee719c7c0000000 0xdeee719c7c000000

def z16 : W := mkw 0xfffedfb7d0c40c41 0x5fffedfb7d0c40c4 0xfffffffff1c01c04 0xdfffffffff1c01c0

def z17 : W := mkw 0x7b981f6d2b697ba4 0x97b981f6d2b697ba 0x7f181ff83ff9ff8e 0xf7f181ff83ff9ff8

def z18 : W := mkw 0x0200094802482900 0x0020009480248290 0x7f001ff83ff83f8e 0xf7f001ff83ff83f8

def z19 : W := mkw 0xcfdecbb780000001 0x1cfdecbb78000000 0x8fffe1ffc0000000 0x18fffe1ffc000000

def z20 : W := mkw 0x30b0000038050000 0x030b000003805000 0xb0f800003807c000 0xeb0f800003807c00

def z21 : W := mkw 0x7090140128011200 0x8709014012801120 0x0000000000000000 0x0000000000000000

def z22 : W := mkw 0x3b001d2029601a04 0x13b001d2029601a0 0x2e00180031c01c04 0x42e00180031c01c0

def z23 : W := mkw 0x3b0b7ffe2f7afbb4 0x33b0b7ffe2f7afbb 0xff1ffffe3fffffff 0xfff1ffffe3ffffff

def z24 : W := mkw 0x3b001d2029601a04 0x13b001d2029601a0 0x7e001e0039c03f8e 0xe7e001e0039c03f8

def z25 : W := mkw 0x79b8162d792d57e4 0x979b8162d792d57e 0xf1f81e3ff83fffff 0xef1f81e3ff83ffff

def z26 : W := mkw 0xfffedfb7d0040441 0x1fffedfb7d004044 0xfffffffff0063c7d 0xffffffffff0063c7

def z27 : W := mkw 0x70bb76977c17d6f0 0xa70bb76977c17d6f 0xf0fffe07f807ffff 0xef0fffe07f807fff

def z28 : W := mkw 0x70b0140178051640 0x870b014017805164 0x20e01801f0001c04 0x420e01801f0001c0

def z29 : W := mkw 0x70bb76df7e1ff7f0 0xa70bb76df7e1ff7f 0xf1fffffffe3fffff 0xff1fffffffe3ffff

def z30 : W := mkw 0x70981605280152a0 0x870981605280152a 0x101806000801c382 0x0101806000801c38

def z31 : W := mkw 0xfddc960500000000 0x0fddc96050000000 0xfffffe07c0000000 0xdfffffe07c000000

def z32 : W := mkw 0xfff79de3d6c62c51 0x5fff79de3d6c62c5 0xeee719c7f7c63c7d 0xfeee719c7f7c63c7

def z33 : W := mkw 0xc4fec297d00544e1 0x8c4fec297d00544e 0x80ffe007c007c071 0x080ffe007c007c07

def z34 : W := mkw 0x064709c286c22810 0x4064709c286c2281 0xce0701c607c62079 0xbce0701c607c6207

def z35 : W := mkw 0xffdedfff820861b1 0x3ffdedfff820861b 0xffffffffc00023fb 0xdffffffffc00023f

def z36 : W := mkw 0x3b001d6803682904 0x13b001d680368290 0x7f001ff807f80000 0xd7f001ff807f8000

def z37 : W := mkw 0x8f67a9c2d7f6ac52 0x48f67a9c2d7f6ac5 0xefe7f9c7f7fe3c7d 0xfefe7f9c7f7fe3c7

def z38 : W := mkw 0x000360da061ae1b0 0x2000360da061ae1b 0x0107e1f80e3fe3fb 0x30107e1f80e3fe3f

def z39 : W := mkw 0x0000000000000000 0x0000000000000000 0x901800000807c000 0xa901800000807c00

def z40 : W := mkw 0x066729c2d6d6ac50 0x4066729c2d6d6ac5 0xfffff9c7fffffc7d 0xffffff9c7fffffc7

def z41 : W := mkw 0x8f46c9b280000001 0x18f46c9b28000000 0xefe7f9ffc0000000 0xdefe7f9ffc000000

def z42 : W := mkw 0xc4dfe2df861ae1b1 0x2c4dfe2df861ae1b 0xd1ffe7ffce3fe3fb 0xbd1ffe7ffce3fe3f

def z43 : W := mkw 0x00080204000040a0 0x000080204000040a 0xd01806060807e3fb 0xad01806060807e3f

def z44 : W := mkw 0x000360da061aa110 0x2000360da061aa11 0x0107e1f806380000 0x10107e1f80638000

def z45 : W := mkw 0x7090140100000000 0x0709014010000000 0x20e01801c0000000 0x420e01801c000000

def z46 : W := mkw 0xbdffe2de3fbfe1b2 0x2bdffe2de3fbfe1b 0xffffe7fe3fffe3fb 0xfffffe7fe3fffe3f

def z47 : W := mkw 0x000a629e0018c1a0 0x2000a629e0018c1a 0xd11fe7fe0839c382 0x9d11fe7fe0839c38

def z48 : W := mkw 0x40bb62df561fe5f0 0xa40bb62df561fe5f 0xd1ffe7ffce3fe3fb 0xbd1ffe7ffce3fe3f

def z49 : W := mkw 0x84ffe2de169fe1b2 0x284ffe2de169fe1b 0xd1ffe7fe0e3fe3fb 0xbd1ffe7fe0e3fe3f

def z50 : W := mkw 0x066709cad6ce2d50 0x4066709cad6ce2d5 0xffe71ffffffe3fff 0xfffe71ffffffe3ff

def z51 : W := mkw 0x0000004803682904 0x0000000480368290 0x0000000007f80000 0x00000000007f8000

def z52 : W := mkw 0x000a42de02082100 0x0000a42de0208210 0xd11fe7fe0e38238a 0xbd11fe7fe0e38238

def z53 : W := mkw 0x3900142829281304 0x1390014282928130 0x71001e3838383f8e 0xe71001e3838383f8

def z54 : W := mkw 0x020209c2c2402c50 0x4020209c2c2402c5 0x400019c7c0003c7d 0x0400019c7c0003c7

def z55 : W := mkw 0x0000601800188100 0x2000060180018810 0x0100e03800380000 0x00100e0380038000

def z56 : W := mkw 0xbf46ddb280000001 0x1bf46ddb28000000 0x7f07fff800000000 0xd7f07fff80000000

def z57 : W := mkw 0xbdd5a00005b28002 0x0bdd5a00005b2800 0xbfffe00007f80000 0xdbfffe00007f8000

def z58 : W := mkw 0x000862140010c0a0 0x2000862140010c0a 0x0018e0000001c000 0x00018e0000001c00

def z59 : W := mkw 0x0020000078051640 0x8002000007805164 0x0000000030001c04 0x00000000030001c0

def z60 : W := mkw 0x3b001d682b683b04 0x13b001d682b683b0 0x1f0007f80ff80382 0x11f0007f80ff8038

def z61 : W := mkw 0x0000000040000440 0x0000000004000044 0x40001807c0003c7d 0x040001807c0003c7

def z62 : W := mkw 0x02001d2000000000 0x102001d200000000 0x40001ff800000000 0x040001ff80000000

def z63 : W := mkw 0xbdf4800038050000 0x0bdf480003805000 0xbfffe0003807c000 0xfbfffe0003807c00

def z64 : W := mkw 0x70bb16c77e0776f0 0x870bb16c77e0776f 0xf0ff1fc7fe07ffff 0xff0ff1fc7fe07fff

def z65 : W := mkw 0x0644090080c00800 0x40644090080c0080 0x0e00000001c00000 0x00e00000001c0000

def z66 : W := mkw 0x8d45a00005b28002 0x08d45a00005b2800 0x9f1fe0000fffc000 0xb9f1fe0000fffc00

def z67 : W := mkw 0x0446008280000000 0x0044600828000000 0x80e70007c0000000 0x080e70007c000000

def z68 : W := mkw 0x00200000780556e0 0x800200000780556e 0xe0e01807f807ffff 0xee0e01807f807fff

def z69 : W := mkw 0x8445a00004928002 0x08445a0000492800 0x0007e00000000000 0x00007e0000000000

def z70 : W := mkw 0x84f5a00014978002 0x084f5a0001497800 0x80ffe0000007c000 0x080ffe0000007c00

def z71 : W := mkw 0x392120003db78002 0x0392120003db7800 0x3f0000003fffc000 0xf3f0000003fffc00

def z72 : W := mkw 0xbf45bd682ffabb06 0x1bf45bd682ffabb0 0x7f07fff83ff83f8e 0xf7f07fff83ff83f8

def z73 : W := mkw 0x000a42de020861b0 0x2000a42de020861b 0x400007fe000023fb 0x0400007fe000023f

def z74 : W := mkw 0xbdf4800039a50002 0x0bdf4800039a5000 0x2ee0000031c00000 0x42ee0000031c0000

def z75 : W := mkw 0x70b8761d781dd7e0 0xa70b8761d781dd7e 0xf1f8fe3ff83fffff 0xef1f8fe3ff83ffff

def z76 : W := mkw 0xbdf5b4283dbf9306 0x1bdf5b4283dbf930 0xbfffe6383fffc382 0xfbfffe6383fffc38

def z77 : W := mkw 0x3b021deaeb683f54 0x53b021deaeb683f5 0x7f001ffffff83fff 0xf7f001ffffff83ff

def z78 : W := mkw 0x40b80205500544e0 0x840b80205500544e 0x80f80007c007c071 0x080f80007c007c07

def z79 : W := mkw 0x39b0000039250000 0x039b000003925000 0xbff800003fffc000 0xfbff800003fffc00

def z80 : W := mkw 0x70b936057db7d6e2 0x870b936057db7d6e 0xf0f81e07ffffffff 0xef0f81e07fffffff

def z81 : W := mkw 0x70b8160578051640 0x870b816057805164 0xf0f81e07f0001c04 0xcf0f81e07f0001c0

def z82 : W := mkw 0xffdedfbfa9281305 0x1ffdedfbfa928130 0xffffffffc8380382 0xdffffffffc838038

def z83 : W := mkw 0x74fd16057c8756e0 0x874fd16057c8756e 0xfeff1e07ffc7ffff 0xffeff1e07ffc7fff

def z84 : W := mkw 0x0021004056c62c50 0x40021004056c62c5 0x0000000037c63c7d 0x20000000037c63c7

def z85 : W := mkw 0xfffedfb7f80556e1 0x9fffedfb7f80556e 0xfffffffff807ffff 0xffffffffff807fff

def z86 : W := mkw 0x000300c206022010 0x0000300c20602201 0xc00701c606062079 0xbc00701c60606207

def z87 : W := mkw 0x0001200004128000 0x0000120000412800 0x911fe0000e3fc000 0xb911fe0000e3fc00

def z88 : W := mkw 0x000a429600000000 0x0000a42960000000 0xd11fe7fe00000000 0x9d11fe7fe0000000

def z89 : W := mkw 0xffd49d2180000001 0x1ffd49d218000000 0x2ee01801c0000000 0x42ee01801c000000

def z90 : W := mkw 0x0200094002402800 0x0020009400240280 0x0e0001c007c00000 0x10e0001c007c0000

def z91 : W := mkw 0xfb9adfb780000001 0x1fb9adfb78000000 0x5118ffffc0000000 0x05118ffffc000000

def z92 : W := mkw 0x420a5fb780000001 0x1420a5fb78000000 0x40001fffc0000000 0x040001fffc000000

def z93 : W := mkw 0xffdedfffab683b05 0x1ffdedfffab683b0 0xfffffffffff83f8e 0xffffffffffff83f8

def z94 : W := mkw 0x3b001d2028001200 0x13b001d202800120 0x7f001ff838003f8e 0xf7f001ff838003f8

def z95 : W := mkw 0x84f4800010850002 0x084f480001085000 0x00e0000000000000 0x000e000000000000

def z96 : W := mkw 0x00012048061ae1b0 0x200012048061ae1b 0x000000000e3fe3fb 0x2000000000e3fe3f

def z97 : W := mkw 0xffdedfb7800040a1 0x1ffdedfb7800040a 0xffffffffc807e3fb 0xfffffffffc807e3f

def z98 : W := mkw 0x3900142829281304 0x1390014282928130 0x1100063808380382 0x0110006380838038

def z99 : W := mkw 0x7098761d2819d3a0 0xa7098761d2819d3a 0x1118e6380839c382 0x01118e6380839c38

def z100 : W := mkw 0x066769dad6dead50 0x6066769dad6dead5 0xefe7f9fff7fe3c7d 0xfefe7f9fff7fe3c7

def z101 : W := mkw 0x0001200004128000 0x0000120000412800 0x0107e00006380000 0x10107e0000638000

def z102 : W := mkw 0x0200090000000000 0x0020009000000000 0x6e0019c000000000 0xd6e0019c00000000

def z103 : W := mkw 0x0020000050040440 0x0002000005004044 0xe0e01807f0063c7d 0xee0e01807f0063c7

def z104 : W := mkw 0x00200000780556e0 0x800200000780556e 0x000000003807ffff 0x2000000003807fff

def z105 : W := mkw 0x000320c20612a010 0x0000320c20612a01 0xd11fe1c60e3fe079 0xbd11fe1c60e3fe07

def z106 : W := mkw 0xffdeffb7a9318003 0x1ffdeffb7a931800 0xffffffffc839c000 0xdffffffffc839c00

def z107 : W := mkw 0xbdf5b4003db79202 0x0bdf5b4003db7920 0xfffffe003fffff8e 0xffffffe003fffff8

def z108 : W := mkw 0xfdfda2057db7c4e2 0x8fdfda2057db7c4e 0xbfffe007ffffc071 0xfbfffe007ffffc07

def z109 : W := mkw 0x020209c2c2402c50 0x4020209c2c2402c5 0x6e0019c7f7c03c7d 0xf6e0019c7f7c03c7

def z110 : W := mkw 0x000a4296000040a0 0x0000a4296000040a 0xd11fe7fe0807e3fb 0xbd11fe7fe0807e3f

def z111 : W := mkw 0xbdd4800000000000 0x0bdd480000000000 0xbfffe00000000000 0xdbfffe0000000000

def z112 : W := mkw 0xffffffb7bdb78003 0x1ffffffb7bdb7800 0xffffffffffffc000 0xfffffffffffffc00

def z113 : W := mkw 0x3090000000000000 0x0309000000000000 0xb0f8000000000000 0xcb0f800000000000

def z114 : W := mkw 0x40081605400056e0 0x840081605400056e 0x40001e07c0003fff 0x040001e07c0003ff

def z115 : W := mkw 0x8d45a00005b28002 0x08d45a00005b2800 0x0f07e00007f80000 0x10f07e00007f8000

def z116 : W := mkw 0xbddfe2de061ae1b0 0x2bddfe2de061ae1b 0xffffe7fe0e3fe3fb 0xfffffe7fe0e3fe3f

def z117 : W := mkw 0x000b629604128000 0x0000b62960412800 0xd11fe7fe0e3fc000 0xbd11fe7fe0e3fc00

def z118 : W := mkw 0x02001d6802483b04 0x102001d6802483b0 0x40001ff800003f8e 0x040001ff800003f8

def z119 : W := mkw 0x0465000014860000 0x0046500001486000 0xaee7000037c60000 0xfaee7000037c6000

def z120 : W := mkw 0x0b00096803682904 0x10b0009680368290 0x0f0001f807f80000 0x10f0001f807f8000

def z121 : W := mkw 0x3000140028001200 0x0300014002800120 0x70001e0038003f8e 0xe70001e0038003f8

def z122 : W := mkw 0x3900000029200000 0x0390000002920000 0x3f0000003ff80000 0xf3f0000003ff8000

def z123 : W := mkw 0x70b8164d7a0d77e0 0x870b8164d7a0d77e 0xf1f81ffffe3fffff 0xff1f81ffffe3ffff

def z124 : W := mkw 0x0646098280000000 0x0064609828000000 0xeee719c7c0000000 0xdeee719c7c000000

def z125 : W := mkw 0x3b0009402b602800 0x03b0009402b60280 0x7f0019c03ff83c0c 0xf7f0019c03ff83c0

def z126 : W := mkw 0xfdffe297bdb78003 0x0fdffe297bdb7800 0xbfffe007ffffc000 0xfbfffe007ffffc00

def z127 : W := mkw 0xc4fda2055497c4e2 0x8c4fda2055497c4e 0x80ffe007c007c071 0x080ffe007c007c07

def z128 : W := mkw 0x0008621c0018c1a0 0x20008621c0018c1a 0x1118e6380839c382 0x01118e6380839c38

def z129 : W := mkw 0x06640900d0c40c40 0x406640900d0c40c4 0x2ee01801f1c01c04 0x42ee01801f1c01c0

def z130 : W := mkw 0xbff7a9c2fff7ac52 0x4bff7a9c2fff7ac5 0xfffff9c7fffffc7d 0xffffff9c7fffffc7

def z131 : W := mkw 0x3908763c2938d3a4 0x33908763c2938d3a 0x1118e6380839c382 0x01118e6380839c38

def z132 : W := mkw 0x8f46c9b280000001 0x18f46c9b28000000 0x0f07e1f800000000 0x10f07e1f80000000

def z133 : W := mkw 0xffdfffff861ae1b1 0x3ffdfffff861ae1b 0xffffffffce3fe3fb 0xfffffffffce3fe3f

def z134 : W := mkw 0x44ff0287d48744f0 0xc44ff0287d48744f 0x80ff0007c007c071 0x080ff0007c007c07

def z135 : W := mkw 0xffdedfb7a80152a1 0x9ffdedfb7a80152a 0xffffffffc801c382 0xdffffffffc801c38

def z136 : W := mkw 0x064f6bde861ae1b0 0x2064f6bde861ae1b 0xffffffffce3fe3fb 0xfffffffffce3fe3f

def z137 : W := mkw 0xcf4edfb780000001 0x1cf4edfb78000000 0x4f07ffffc0000000 0x14f07ffffc000000

def z138 : W := mkw 0x066f6bded6deedf0 0x6066f6bded6deedf 0xffffffffffffffff 0xffffffffffffffff

def z139 : W := mkw 0x0465200014968000 0x0046520001496800 0xbfffe0003fffc000 0xfbfffe0003fffc00

def z140 : W := mkw 0xffffdff7fec77ef1 0xdffffdff7fec77ef 0xffffffffffc7ffff 0xfffffffffffc7fff

def z141 : W := mkw 0x0b001d6803683b04 0x10b001d6803683b0 0x4f001ff807f83f8e 0x14f001ff807f83f8

def z142 : W := mkw 0xffdfdff786c22811 0x5ffdfdff786c2281 0xffffffffc7c00000 0xdffffffffc7c0000

def z143 : W := mkw 0xc6dedfb780000001 0x1c6dedfb78000000 0xc0ffffffc0000000 0x0c0ffffffc000000

def z144 : W := mkw 0x3b0009682b682904 0x13b0009682b68290 0x3f0001f83ff80000 0xf3f0001f83ff8000

def z145 : W := mkw 0x00000048020861b0 0x200000048020861b 0x00000000000023fb 0x000000000000023f

def z146 : W := mkw 0xf99bf6ff061ae1b1 0x3f99bf6ff061ae1b 0xd11fe7fe0e3fe3fb 0xbd11fe7fe0e3fe3f

def z147 : W := mkw 0x0008421c000841a0 0x20008421c000841a 0x0000063800000382 0x0000006380000038

def z148 : W := mkw 0x0000004802082100 0x0000000480208210 0x400007f80000238a 0x0400007f80000238

def z149 : W := mkw 0xffdedfb7a9601a05 0x1ffdedfb7a9601a0 0xfffffffff1c01c04 0xdfffffffff1c01c0

def z150 : W := mkw 0x00012048061aa110 0x200012048061aa11 0x0000000006380000 0x0000000000638000

def z151 : W := mkw 0x709b76df2e1bf3b0 0xa709b76df2e1bf3b 0xd11fe7fe0e3fe3fb 0xbd11fe7fe0e3fe3f

def z152 : W := mkw 0x40081605000052a0 0x840081605000052a 0x0000060000000382 0x0000006000000038

def z153 : W := mkw 0x000a42de020861b0 0x2000a42de020861b 0xd01807fe0807e3fb 0xad01807fe0807e3f

def z154 : W := mkw 0x02001d2000401a04 0x102001d2000401a0 0x0000180000001c04 0x00000180000001c0

def z155 : W := mkw 0xbdd4800000000000 0x0bdd480000000000 0x2ee0000000000000 0x42ee000000000000

def z156 : W := mkw 0x002b62de3fbfe1b2 0x2002b62de3fbfe1b 0xd11fe7fe3fffe3fb 0xbd11fe7fe3fffe3f

def z157 : W := mkw 0x0000004802082100 0x0000000480208210 0x510007f80e38238a 0xb510007f80e38238

def z158 : W := mkw 0xbdd4a00029318002 0x0bdd4a0002931800 0xbfffe0000839c000 0xdbfffe0000839c00

def z159 : W := mkw 0x0465000054860440 0x0046500005486044 0xeee71807f7c63c7d 0xfeee71807f7c63c7

def z160 : W := mkw 0xfff49d21b9a50003 0x1fff49d21b9a5000 0x2ee01801f1c00000 0x42ee01801f1c0000

def z161 : W := mkw 0x420a5fb780000001 0x1420a5fb78000000 0xd11fffffc0000000 0x9d11fffffc000000

def z162 : W := mkw 0x3b001d682b683b04 0x13b001d682b683b0 0x2e0018003ff83f8e 0x62e0018003ff83f8

def z163 : W := mkw 0xbfffebdeffffedf2 0x6bfffebdeffffedf 0xffffffffffffffff 0xffffffffffffffff

def z164 : W := mkw 0xc4dec29780000001 0x0c4dec2978000000 0x80ffe007c0000000 0x080ffe007c000000

def z165 : W := mkw 0xf998d63500000001 0x1f998d6350000000 0x1118e63800000000 0x01118e6380000000

def z166 : W := mkw 0xffffdff7d6c62c51 0x5ffffdff7d6c62c5 0xfffffffff7c63c7d 0xffffffffff7c63c7

def z167 : W := mkw 0xbdd5a0002db38002 0x0bdd5a0002db3800 0x1f1fe0000ff9c000 0x11f1fe0000ff9c00

def z168 : W := mkw 0x066709caffee3f54 0x4066709caffee3f5 0xeee719c7fffe3fff 0xfeee719c7fffe3ff

def z169 : W := mkw 0xffdedff782402801 0x1ffdedff78240280 0xfffffffff7c03c0c 0xffffffffff7c03c0

def z170 : W := mkw 0x002b62de56deedf0 0x6002b62de56deedf 0xd11fe7fe3fffffff 0xbd11fe7fe3ffffff

def z171 : W := mkw 0x300b76de2e1af3b0 0x2300b76de2e1af3b 0xf11ffffe3e3fffff 0xff11ffffe3e3ffff

def z172 : W := mkw 0x709b76df061ae1b0 0x2709b76df061ae1b 0xf1ffffffce3fe3fb 0xff1ffffffce3fe3f

def z173 : W := mkw 0x002120003db78002 0x0002120003db7800 0x000000003fffc000 0x2000000003fffc00

def z174 : W := mkw 0xf9b8d635780556e1 0x9f9b8d635780556e 0xf1f8fe3ff807ffff 0xef1f8fe3ff807fff

def z175 : W := mkw 0x064709c2c6c22c50 0x4064709c2c6c22c5 0x4e0719c7c7c03c7d 0x14e0719c7c7c03c7

def z176 : W := mkw 0x046f6296d496c4f0 0x6046f6296d496c4f 0x80ffe007c007c071 0x080ffe007c007c07

def z177 : W := mkw 0x30b120003c178000 0x030b120003c17800 0xb1ffe0003e3fc000 0xfb1ffe0003e3fc00

def z178 : W := mkw 0x0021000014860000 0x0002100001486000 0x0000000037c60000 0x20000000037c6000

def z179 : W := mkw 0x0667098294860000 0x0066709829486000 0xeee719c7f7c60000 0xfeee719c7f7c6000

def z180 : W := mkw 0x0200094002402800 0x0020009400240280 0x6e0019c037c03c0c 0xf6e0019c037c03c0

def z181 : W := mkw 0x000300ca060a2110 0x0000300ca060a211 0xd10707fe0e3e23fb 0xbd10707fe0e3e23f

def z182 : W := mkw 0x04670082d4860450 0x404670082d486045 0xaee70007f7c60071 0xfaee70007f7c6007

def z183 : W := mkw 0xfffedfb7b9a50003 0x1fffedfb7b9a5000 0xfffffffff1c00000 0xdfffffffff1c0000

def z184 : W := mkw 0xf998d635280152a1 0x9f998d635280152a 0x1118e6380801c382 0x01118e6380801c38

def z185 : W := mkw 0x000000482b683b04 0x0000000482b683b0 0x000000003ff83f8e 0x2000000003ff83f8

def z186 : W := mkw 0x000120000412c0b0 0x2000120000412c0b 0x000000000007c071 0x0000000000007c07

def z187 : W := mkw 0x064709c286c22810 0x4064709c286c2281 0x0e0701c007c00000 0x10e0701c007c0000

def z188 : W := mkw 0x3f671de2d6c62c50 0x53f671de2d6c62c5 0xffe71ffff7c63c7d 0xfffe71ffff7c63c7

def z189 : W := mkw 0x0001004006022010 0x0000100400602201 0x0000000006062079 0x2000000000606207

def z190 : W := mkw 0x3f641d68fbec3f44 0x53f641d68fbec3f4 0x7fe01ff9fff83f8e 0xf7fe01ff9fff83f8

def z191 : W := mkw 0xbb90bd682b79bb06 0x1bb90bd682b79bb0 0x7f18fff83ff9ff8e 0xf7f18fff83ff9ff8

def z192 : W := mkw 0x0447008284820010 0x4044700828482001 0x0007000000000000 0x0000700000000000

def z193 : W := mkw 0x0b00096803682904 0x10b0009680368290 0x6f0019f837f83c0c 0xf6f0019f837f83c0

def z194 : W := mkw 0x42081f6d42487fe4 0x942081f6d42487fe 0x40001fffc0003fff 0x040001fffc0003ff

def z195 : W := mkw 0x0008020400000000 0x0000802040000000 0xd018060600000000 0x8d01806060000000

def z196 : W := mkw 0x70b936057c17d6e0 0x870b936057c17d6e 0xf1fffe07fe3fffff 0xff1fffe07fe3ffff

def z197 : W := mkw 0x8900c03000000001 0x18900c0300000000 0x0100e03800000000 0x00100e0380000000

def z198 : W := mkw 0xffffffffbfbfe1b3 0x3ffffffffbfbfe1b 0xffffffffffffe3fb 0xfffffffffffffe3f

def z199 : W := mkw 0xffd49d69ab683b05 0x1ffd49d69ab683b0 0x7fe01ff9fff83f8e 0xf7fe01ff9fff83f8

def z200 : W := mkw 0xbfd6c9b280000001 0x1bfd6c9b28000000 0xbfffe1f800000000 0xdbfffe1f80000000

def z201 : W := mkw 0x000a4296000040b0 0x2000a4296000040b 0x0000000600000071 0x0000000060000007

def z202 : W := mkw 0x0000000029601a04 0x00000000029601a0 0x0000000031c01c04 0x00000000031c01c0

def z203 : W := mkw 0x40b81605500556e0 0x840b81605500556e 0xc0f81e07c007ffff 0x0c0f81e07c007fff

def z204 : W := mkw 0x06670982d4c60c50 0x406670982d4c60c5 0xaee71807f1c61c75 0x4aee71807f1c61c7

def z205 : W := mkw 0x40bb62975417c4f0 0xa40bb62975417c4f 0x80ffe007c007c071 0x080ffe007c007c07

def z206 : W := mkw 0x06640900d0c40c40 0x406640900d0c40c4 0xeee01807f1c63c7d 0xeeee01807f1c63c7

def z207 : W := mkw 0x30b0140038051200 0x030b014003805120 0xf0f81e003807ff8e 0xef0f81e003807ff8

def z208 : W := mkw 0x066f4bd6d6c62c50 0x4066f4bd6d6c62c5 0xfffffffff7c63c7d 0xffffffffff7c63c7

def z209 : W := mkw 0x3090000028010000 0x0309000002801000 0x101800000801c000 0x0101800000801c00

def z210 : W := mkw 0x0900000001200000 0x0090000000120000 0x0f00000007f80000 0x10f00000007f8000

def z211 : W := mkw 0x0b0009682b683b04 0x10b0009682b683b0 0x0f0001f83ff83f8e 0x30f0001f83ff83f8

def z212 : W := mkw 0x066609c2d2c42c50 0x4066609c2d2c42c5 0x6ee019c7f1c03c7d 0x46ee019c7f1c03c7

def z213 : W := mkw 0x0000004002402800 0x0000000400240280 0x0000000037c03c0c 0x20000000037c03c0

def z214 : W := mkw 0x8f47e9b285b28003 0x18f47e9b285b2800 0x0f07e1f807f80000 0x10f07e1f807f8000

def z215 : W := mkw 0x76de1f8780000000 0x076de1f878000000 0xfeff1fc7c0000000 0xdfeff1fc7c000000

def z216 : W := mkw 0x020309c2c6422c50 0x4020309c2c6422c5 0xc00719c7c6063c7d 0xbc00719c7c6063c7

def z217 : W := mkw 0xffdedfb7a8001201 0x1ffdedfb7a800120 0xfffffffff8003f8e 0xffffffffff8003f8

def z218 : W := mkw 0xffdedfff82483b05 0x1ffdedfff82483b0 0xffffffffc0003f8e 0xdffffffffc0003f8

def z219 : W := mkw 0x0f4709ea87ea2914 0x50f4709ea87ea291 0x0f0701f807f80000 0x10f0701f807f8000

def z220 : W := mkw 0x70b8160550040440 0x070b816055004044 0xf0f81e07f0063c7d 0xef0f81e07f0063c7

def z221 : W := mkw 0xf998b6052931d2a2 0x8f998b6052931d2a 0x1118e6000839c382 0x01118e6000839c38

def z222 : W := mkw 0x0001000004020000 0x0000100000402000 0x8007000006060000 0xb800700000606000

def z223 : W := mkw 0x8d47e0da07baa112 0x28d47e0da07baa11 0x0f07e1f807f80000 0x10f07e1f807f8000

def z224 : W := mkw 0x70081605680056e0 0x870081605680056e 0x70001e07f8003fff 0xe70001e07f8003ff

def z225 : W := mkw 0x76ff1fc7d6c62c50 0x476ff1fc7d6c62c5 0xfeff1fc7f7c63c7d 0xffeff1fc7f7c63c7

def z226 : W := mkw 0x8090a00000118002 0x08090a0000011800 0x0018e0000001c000 0x00018e0000001c00

def z227 : W := mkw 0xffffdfb7d4860451 0x5ffffdfb7d486045 0xffffffffc0060071 0xdffffffffc006007

def z228 : W := mkw 0xbff5a9683fffa906 0x1bff5a9683fffa90 0xbfffe1f83fffc000 0xfbfffe1f83fffc00

def z229 : W := mkw 0x000b62de061ae1b0 0x2000b62de061ae1b 0x801fe0060e3fe3fb 0x2801fe0060e3fe3f

def z230 : W := mkw 0x064709c286c22810 0x4064709c286c2281 0xeee719c7c7c00000 0xdeee719c7c7c0000

def z231 : W := mkw 0xbdf5a0007db7d6e2 0x8bdf5a0007db7d6e 0xbfffe0003fffffff 0xfbfffe0003ffffff

def z232 : W := mkw 0x8d44800001a00002 0x08d44800001a0000 0x0e00000001c00000 0x00e00000001c0000

def z233 : W := mkw 0x066729cad6deedf0 0x6066729cad6deedf 0xeee719c7ffffffff 0xfeee719c7fffffff

def z234 : W := mkw 0x390014682b683b04 0x1390014682b683b0 0x110006383ff83f8e 0x2110006383ff83f8

def z235 : W := mkw 0x466f5ff7d6c62c51 0x5466f5ff7d6c62c5 0xeee71ffff7c63c7d 0xfeee71ffff7c63c7

def z236 : W := mkw 0x0002008200000000 0x0000200820000000 0xc00701c600000000 0x9c00701c60000000

def z237 : W := mkw 0x0020000050040440 0x0002000005004044 0x80e00007c0060071 0x080e00007c006007

def z238 : W := mkw 0x3b001d6002402800 0x13b001d600240280 0x7f001ff837c03c0c 0xf7f001ff837c03c0

def z239 : W := mkw 0x420a5fff82483b05 0x1420a5fff82483b0 0x40001fffc0003f8e 0x040001fffc0003f8

def z240 : W := mkw 0x3b201d687b6d7fe4 0x93b201d687b6d7fe 0x7f001ff83fffffff 0xf7f001ff83ffffff

def z241 : W := mkw 0x02000900c0400c40 0x402000900c0400c4 0x00001801c0001c04 0x000001801c0001c0

def z242 : W := mkw 0x7098160500000000 0x0709816050000000 0xf0f81e07c0000000 0xcf0f81e07c000000

def z243 : W := mkw 0x8d65a00015b68002 0x08d65a00015b6800 0xafe7e00037fe0000 0xfafe7e00037fe000

def z244 : W := mkw 0x3000140000000000 0x0300014000000000 0x70001e0000000000 0xc70001e000000000

def z245 : W := mkw 0xfb98df7d2b683b05 0x1fb98df7d2b683b0 0x7f18fff83ff83f8e 0xf7f18fff83ff83f8

def z246 : W := mkw 0x32001d682a483b04 0x132001d682a483b0 0x70001ff838003f8e 0xe70001ff838003f8

def z247 : W := mkw 0x40281605780556e0 0x840281605780556e 0x40001e07f807ffff 0x240001e07f807fff

def z248 : W := mkw 0x70b8160538050000 0x070b816053805000 0xf0f81e07f807c000 0xef0f81e07f807c00

def z249 : W := mkw 0x064769da86daa910 0x6064769da86daa91 0x0f07e1f807f80000 0x10f07e1f807f8000

def z250 : W := mkw 0xfffffffffe1ff7f1 0xbfffffffffe1ff7f 0xfffffffffe3fffff 0xffffffffffe3ffff

def z251 : W := mkw 0x3f461deaab683b04 0x13f461deaab683b0 0xffe71ffffff83f8e 0xfffe71ffffff83f8

def z252 : W := mkw 0x390000482b683b04 0x0390000482b683b0 0x3f0000003ff83f8e 0xf3f0000003ff83f8

def z253 : W := mkw 0x30081604280052a0 0x030081604280052a 0xf0181e063807ffff 0xef0181e063807fff

def z254 : W := mkw 0xffdfffff861aa111 0x3ffdfffff861aa11 0xffffffffc6380000 0xdffffffffc638000

def z255 : W := mkw 0xc4dfe2978412c0b1 0x2c4dfe2978412c0b 0x80ffe007c007c071 0x080ffe007c007c07

def z256 : W := mkw 0x0000000829281304 0x0000000082928130 0x0000000008380382 0x0000000000838038

def z257 : W := mkw 0x34f500003c870000 0x034f500003c87000 0xbeff00003fc7c000 0xfbeff00003fc7c00

def z258 : W := mkw 0x7098160528001200 0x0709816052800120 0xf0f81e07f8003f8e 0xef0f81e07f8003f8

def z259 : W := mkw 0x709a569700000000 0x0709a56970000000 0xf1ffffffc0000000 0xdf1ffffffc000000

def z260 : W := mkw 0x020b6bde065ae9b0 0x2020b6bde065ae9b 0xff1ffffe3fffffff 0xfff1ffffe3ffffff

def z261 : W := mkw 0x0444000000000000 0x0044400000000000 0xaee7000000000000 0xdaee700000000000

def z262 : W := mkw 0x72b81f6d7a4d7fe4 0x972b81f6d7a4d7fe 0xf0f81ffff807ffff 0xef0f81ffff807fff

def z263 : W := mkw 0x3b0a5ffe2b687bb4 0x33b0a5ffe2b687bb 0x7f001ffe3ff83fff 0xf7f001ffe3ff83ff

def z264 : W := mkw 0x3b001d2029601a04 0x13b001d2029601a0 0x7f001ff831c01c04 0xd7f001ff831c01c0

def z265 : W := mkw 0x002000487b6d7fe4 0x8002000487b6d7fe 0x000000003fffffff 0x2000000003ffffff

def z266 : W := mkw 0xc6ffcbd7d6c62c51 0x4c6ffcbd7d6c62c5 0xeefff9c7f7c63c7d 0xfeefff9c7f7c63c7

def z267 : W := mkw 0x00012048061ae1b0 0x200012048061ae1b 0x911fe0000e3fe3fb 0xb911fe0000e3fe3f

def z268 : W := mkw 0xbdf580003da70002 0x0bdf580003da7000 0xaee7000037c60000 0xfaee7000037c6000

def z269 : W := mkw 0x000020080018c1a0 0x2000020080018c1a 0x000000000839c382 0x0000000000839c38

def z270 : W := mkw 0x40081605400056e0 0x840081605400056e 0xd0181e07c807ffff 0xad0181e07c807fff

def z271 : W := mkw 0x0646098280000000 0x0064609828000000 0x0e0701c000000000 0x10e0701c00000000

def z272 : W := mkw 0x0009621c041ac1a0 0x20009621c041ac1a 0x911fe6380e3fc382 0xb911fe6380e3fc38

def z273 : W := mkw 0x00012048061aa100 0x000012048061aa10 0xd11fe7f80e3fe38a 0xbd11fe7f80e3fe38

def z274 : W := mkw 0x70b8164d7b6d7fe4 0x870b8164d7b6d7fe 0xf0f81e07ffffffff 0xef0f81e07fffffff

def z275 : W := mkw 0x3bb01d683b6d3b04 0x13bb01d683b6d3b0 0xfff81ff83fffff8e 0xffff81ff83fffff8

def z276 : W := mkw 0x0000004802082100 0x0000000480208210 0x000000000e38238a 0x2000000000e38238

def z277 : W := mkw 0x06650900d4c60c40 0x406650900d4c60c4 0xaee71801f7c61c04 0xfaee71801f7c61c0

def z278 : W := mkw 0x3000140028001200 0x0300014002800120 0x1000060008000382 0x0100006000800038

def z279 : W := mkw 0xbff5a900fdf78c42 0x4bff5a900fdf78c4 0xbffff801ffffdc04 0xfbffff801ffffdc0

def z280 : W := mkw 0x0021200014978002 0x0002120001497800 0x000000000007c000 0x0000000000007c00

def z281 : W := mkw 0x0020000038050000 0x0002000003805000 0x000000003807c000 0x2000000003807c00

def z282 : W := mkw 0x06671dead6ce3f54 0x506671dead6ce3f5 0xeee71ffff7c63fff 0xfeee71ffff7c63ff

def z283 : W := mkw 0x00280204500444e0 0x000280204500444e 0xf0f81e07f807ffff 0xef0f81e07f807fff

def z284 : W := mkw 0xbffffffe3ffffbb6 0x3bffffffe3ffffbb 0xfffffffe3fffffff 0xffffffffe3ffffff

def z285 : W := mkw 0xfdfdb6053db7d2a2 0x8fdfdb6053db7d2a 0xbfffe6003fffc382 0xfbfffe6003fffc38

def z286 : W := mkw 0x7998162d292953a4 0x97998162d292953a 0x111806380839c382 0x0111806380839c38

def z287 : W := mkw 0x064e4b9680000000 0x0064e4b968000000 0xffffffffc0000000 0xdffffffffc000000

def z288 : W := mkw 0x000b62960412c0b0 0x2000b62960412c0b 0x801fe0060007c071 0x0801fe0060007c07

def z289 : W := mkw 0x76ff1fc7fec77ef0 0xc76ff1fc7fec77ef 0xfeff1fc7ffc7ffff 0xffeff1fc7ffc7fff

def z290 : W := mkw 0xb9b0a00039358002 0x0b9b0a0003935800 0xb1f8e000383fc000 0xeb1f8e000383fc00

def z291 : W := mkw 0x7098160500000000 0x0709816050000000 0x1018060000000000 0x0101806000000000

def z292 : W := mkw 0x40281605500456e0 0x840281605500456e 0xe0e01e07f0063fff 0xee0e01e07f0063ff

def z293 : W := mkw 0x7bb81f6d7b6d7fe4 0x97bb81f6d7b6d7fe 0xfff81fffffffffff 0xffff81ffffffffff

def z294 : W := mkw 0xbdf4800039a50002 0x0bdf4800039a5000 0xbfffe00031c00000 0xdbfffe00031c0000

def z295 : W := mkw 0x70b81605780556e0 0x870b81605780556e 0x30f81e01f801df86 0x430f81e01f801df8

def z296 : W := mkw 0xfffc9f25f80556e1 0x9fffc9f25f80556e 0xfef81e07f807ffff 0xefef81e07f807fff

def z297 : W := mkw 0x8f47a9c287f2a812 0x48f47a9c287f2a81 0x0f07e1c007f80000 0x10f07e1c007f8000

def z298 : W := mkw 0x06650940d6c62c50 0x406650940d6c62c5 0x2ee01801f7c63c7d 0x62ee01801f7c63c7

def z299 : W := mkw 0x390b76fe2f3af3b4 0x3390b76fe2f3af3b 0xd11fe7fe0e3fe3fb 0xbd11fe7fe0e3fe3f

def z300 : W := mkw 0x3b001d2829681b04 0x13b001d2829681b0 0x3f001e3839f81f86 0x43f001e3839f81f8

def z301 : W := mkw 0xb990a00029318002 0x0b990a0002931800 0x1118e0000839c000 0x01118e0000839c00

def z302 : W := mkw 0xffdfffb784128001 0x1ffdfffb78412800 0xffffffffce3fc000 0xfffffffffce3fc00

def z303 : W := mkw 0x00000000000040a0 0x000000000000040a 0x000000000807e3fb 0x2000000000807e3f

def z304 : W := mkw 0xf4ded69780000001 0x0f4ded6978000000 0xf0fffe07c0000000 0xcf0fffe07c000000

def z305 : W := mkw 0x8f67c9f2d6c62c51 0x58f67c9f2d6c62c5 0xefe7f9fff7c63c7d 0xfefe7f9fff7c63c7

def z306 : W := mkw 0x066f0bc6d6c66cf0 0x4066f0bc6d6c66cf 0xfeff1fc7ffc7ffff 0xffeff1fc7ffc7fff

def z307 : W := mkw 0x0001200004128000 0x0000120000412800 0x000000000e3fc000 0x2000000000e3fc00

def z308 : W := mkw 0xbfd6898280000000 0x0bfd689828000000 0xfffff9c7c0000000 0xdfffff9c7c000000

def z309 : W := mkw 0x00000000280152a0 0x800000000280152a 0x000000000801c382 0x0000000000801c38

def z310 : W := mkw 0x0b00092001600804 0x10b0009200160080 0x0e00000001c00000 0x00e00000001c0000

def z311 : W := mkw 0x002b62de7e1ff7f0 0xa002b62de7e1ff7f 0xd11fe7fe3e3fffff 0xbd11fe7fe3e3ffff

def z312 : W := mkw 0x3f641d20f9e41e44 0x53f641d20f9e41e4 0x2ee01801f1c01c04 0x42ee01801f1c01c0

def z313 : W := mkw 0x064f6bde86dae9b0 0x6064f6bde86dae9b 0xdf1fe7fe0fffe3fb 0xbdf1fe7fe0fffe3f

def z314 : W := mkw 0x390b62de2f3ae1b0 0x2390b62de2f3ae1b 0xff1fe7fe3fffe3fb 0xfff1fe7fe3fffe3f

def z315 : W := mkw 0x000b62960412c0b0 0x2000b62960412c0b 0x911fe0060e3fc071 0xb911fe0060e3fc07

def z316 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z317 : W := mkw 0x3b001d602b603a04 0x13b001d602b603a0 0x6e0019c037c03c0c 0xf6e0019c037c03c0

def z318 : W := mkw 0x3b0a5ffe2b683b04 0x13b0a5ffe2b683b0 0xff1ffffe3ff83f8e 0xfff1ffffe3ff83f8

def z319 : W := mkw 0x76fe1f87f80556e0 0x876fe1f87f80556e 0xfeff1fc7f807ffff 0xffeff1fc7f807fff

def z320 : W := mkw 0x3000000028000000 0x0300000002800000 0x3000000038000000 0xe300000003800000

def z321 : W := mkw 0xffdcdf3580000001 0x1ffdcdf358000000 0x3ff8fe39c0000000 0x43ff8fe39c000000

def z322 : W := mkw 0x02001d682b683b04 0x102001d682b683b0 0x40001ff83ff83f8e 0x240001ff83ff83f8

def z323 : W := mkw 0x70b81605780556e0 0x870b81605780556e 0x90f80607c807c3f3 0x090f80607c807c3f

def z324 : W := mkw 0x066709c2d6c62c50 0x4066709c2d6c62c5 0x8ee701c7c7c60071 0x18ee701c7c7c6007

def z325 : W := mkw 0x0220094052442c40 0x00220094052442c4 0xeee019c7f7c63c7d 0xfeee019c7f7c63c7

def z326 : W := mkw 0x40080205400044e0 0x840080205400044e 0x00000007c0000071 0x000000007c000007

def z327 : W := mkw 0x00020082c0000450 0x400020082c000045 0x00000007c0000071 0x000000007c000007

def z328 : W := mkw 0x3f471deaafea3b14 0x53f471deaafea3b1 0x7f071ff83ff83f8e 0xf7f071ff83ff83f8

def z329 : W := mkw 0x8d44800000000000 0x08d4480000000000 0x0f07e00000000000 0x10f07e0000000000

def z330 : W := mkw 0x8df5a00015b78002 0x08df5a00015b7800 0x8fffe00007ffc000 0x18fffe00007ffc00

def z331 : W := mkw 0x000360da061aa110 0x2000360da061aa11 0x5107e7f80e38238a 0xb5107e7f80e38238

def z332 : W := mkw 0x3b0b7ffe061ae1b0 0x33b0b7ffe061ae1b 0xff1ffffe0e3fe3fb 0xfff1ffffe0e3fe3f

def z333 : W := mkw 0x022309c2d6c62c50 0x4022309c2d6c62c5 0x400019c7f7c63c7d 0x2400019c7f7c63c7

def z334 : W := mkw 0x0021000054860450 0x4002100005486045 0x0000000000060071 0x0000000000006007

def z335 : W := mkw 0x0900002801280104 0x1090000280128010 0x0100003800380000 0x0010000380038000

def z336 : W := mkw 0x3b001d2000000000 0x13b001d200000000 0x7f001ff800000000 0xd7f001ff80000000

def z337 : W := mkw 0x06670982d4860450 0x406670982d486045 0xeee719c7c0060071 0xdeee719c7c006007

def z338 : W := mkw 0xfdfff6df7fbff7f2 0xafdfff6df7fbff7f 0xffffffffffffffff 0xffffffffffffffff

def z339 : W := mkw 0xbff7a9c2bff7a812 0x4bff7a9c2bff7a81 0xbfffe1c03fffc000 0xfbfffe1c03fffc00

def z340 : W := mkw 0xbff5bd203db78002 0x1bff5bd203db7800 0xfffffff83fffc000 0xffffffff83fffc00

def z341 : W := mkw 0x420a5fb7c00056e1 0x9420a5fb7c00056e 0x40001fffc0003fff 0x040001fffc0003ff

def z342 : W := mkw 0x8f4ecbb680000001 0x18f4ecbb68000000 0xdf1fe7fe00000000 0x9df1fe7fe0000000

def z343 : W := mkw 0xbdd4800029200000 0x0bdd480002920000 0xbfffe0003ff80000 0xfbfffe0003ff8000

def z344 : W := mkw 0xffdfdff786022011 0x1ffdfdff78602201 0xffffffffc6062079 0xfffffffffc606207

def z345 : W := mkw 0x390120002d328000 0x0390120002d32800 0xbf1fe0003fffc000 0xfbf1fe0003fffc00

def z346 : W := mkw 0x046700c216862010 0x0046700c21686201 0xeee701c637c62079 0xfeee701c637c6207

def z347 : W := mkw 0xffffffffbfffbb07 0x1ffffffffbfffbb0 0xffffffffffffff8e 0xfffffffffffffff8

def z348 : W := mkw 0x0000000000000000 0x0000000000000000 0x110000000e380000 0xb110000000e38000

def z349 : W := mkw 0x84ffe2961497c0b2 0x284ffe2961497c0b 0x80ffe0060007c071 0x080ffe0060007c07

def z350 : W := mkw 0xbdf5a0003db78002 0x0bdf5a0003db7800 0x2ee000003fffc000 0x62ee000003fffc00

def z351 : W := mkw 0x0001004006c22810 0x40001004006c2281 0x0000000007c00000 0x00000000007c0000

def z352 : W := mkw 0x020009482b683b04 0x0020009482b683b0 0x6e0019c03ff83f8e 0xf6e0019c03ff83f8

def z353 : W := mkw 0x0200096802482904 0x1020009680248290 0x000001f800000000 0x0000001f80000000

def z354 : W := mkw 0x36f709c2fec72c50 0x436f709c2fec72c5 0xfeff19c7ffc7fc7d 0xffeff19c7ffc7fc7

def z355 : W := mkw 0xc4dec29780000001 0x0c4dec2978000000 0xd1ffe7ffc0000000 0x9d1ffe7ffc000000

def z356 : W := mkw 0x4000140140001640 0x8400014014000164 0x00001801c0001c04 0x000001801c0001c0

def z357 : W := mkw 0x064709c286c22810 0x4064709c286c2281 0x6e0719c037c03c0c 0xf6e0719c037c03c0

def z358 : W := mkw 0x4098020500000000 0x0409802050000000 0x80f80007c0000000 0x080f80007c000000

def z359 : W := mkw 0x000b62de061ae1b0 0x2000b62de061ae1b 0x111fe7f80e39c382 0x1111fe7f80e39c38

def z360 : W := mkw 0x0008024c020861a0 0x00008024c020861a 0xd11807fe0e3fe3fb 0xbd11807fe0e3fe3f

def z361 : W := mkw 0x3b001d682b683b04 0x13b001d682b683b0 0x2f0019f837f81c04 0x52f0019f837f81c0

def z362 : W := mkw 0x3b201d687b6c3f44 0x13b201d687b6c3f4 0xffe01ffffffe3fff 0xfffe01ffffffe3ff

def z363 : W := mkw 0x066f6bd6d6d6ecf0 0x6066f6bd6d6d6ecf 0xeefff9c7f7c7fc7d 0xfeefff9c7f7c7fc7

def z364 : W := mkw 0xffffdfb794860001 0x1ffffdfb79486000 0xfffffffff7c60000 0xffffffffff7c6000

def z365 : W := mkw 0x002120487e1ff7f0 0xa002120487e1ff7f 0x000000003e3fffff 0x2000000003e3ffff

def z366 : W := mkw 0x02001d6802483b04 0x102001d6802483b0 0x51001ff80e383f8e 0xb51001ff80e383f8

def z367 : W := mkw 0xbdffe2963db78002 0x0bdffe2963db7800 0xffffe7fe3fffc000 0xfffffe7fe3fffc00

def z368 : W := mkw 0xfdfc9605780556e0 0x8fdfc9605780556e 0xfffffe07f807ffff 0xffffffe07f807fff

def z369 : W := mkw 0x30b120003db78002 0x030b120003db7800 0xb0f800003fffc000 0xeb0f800003fffc00

def z370 : W := mkw 0xbdf4a00039b58002 0x0bdf4a00039b5800 0x3ff8e00039f9c000 0x43ff8e00039f9c00

def z371 : W := mkw 0xffd49d2180000001 0x1ffd49d218000000 0xbffff801c0000000 0xdbffff801c000000

def z372 : W := mkw 0x046520003db78002 0x0046520003db7800 0xaee700003fffc000 0xfaee700003fffc00

def z373 : W := mkw 0x400a429780000001 0x0400a42978000000 0x00000007c0000000 0x000000007c000000

def z374 : W := mkw 0x020b7ffe065afbb4 0x3020b7ffe065afbb 0xd11ffffe0e3fffff 0xbd11ffffe0e3ffff

def z375 : W := mkw 0x000b02c6060260b0 0x0000b02c6060260b 0xd01f07c60e07e3fb 0xbd01f07c60e07e3f

def z376 : W := mkw 0x4008563500000001 0x1400856350000000 0x0000063800000000 0x0000006380000000

def z377 : W := mkw 0x8f46c9fa83682905 0x18f46c9fa8368290 0x0f07e1f807f80000 0x10f07e1f807f8000

def z378 : W := mkw 0x70b81605780556e0 0x870b81605780556e 0x60e01e07f0003fff 0x460e01e07f0003ff

def z379 : W := mkw 0x70b01401780556e0 0x870b01401780556e 0x20e01801f807ffff 0x620e01801f807fff

def z380 : W := mkw 0xbff5bd203df79a06 0x1bff5bd203df79a0 0xbffff8003fffdc04 0xfbffff8003fffdc0

def z381 : W := mkw 0x0000000028001200 0x0000000002800120 0x0000000038003f8e 0x20000000038003f8

def z382 : W := mkw 0x000b62de061ae1b0 0x2000b62de061ae1b 0x4107e7fe063823fb 0x14107e7fe063823f

def z383 : W := mkw 0x70b81605500544e0 0x870b81605500544e 0xf0f81e07c007c071 0xcf0f81e07c007c07

def z384 : W := mkw 0x70b81605780556e0 0x870b81605780556e 0xa0f81807f007dc75 0x4a0f81807f007dc7

def z385 : W := mkw 0xffdfffffaf7afbb5 0x3ffdfffffaf7afbb 0xffffffffffffffff 0xffffffffffffffff

def z386 : W := mkw 0x002100407ec77ef0 0xc002100407ec77ef 0x000000003fc7ffff 0x2000000003fc7fff

def z387 : W := mkw 0x0001200004128000 0x0000120000412800 0x801fe0000007c000 0x0801fe0000007c00

def z388 : W := mkw 0x3b037dfa2f7abb14 0x33b037dfa2f7abb1 0x7f07fff83ff83f8e 0xf7f07fff83ff83f8

def z389 : W := mkw 0x3b001d682b683b04 0x13b001d682b683b0 0x51001ff808383f8e 0x051001ff808383f8

def z390 : W := mkw 0x8d4fe2de07bae1b2 0x28d4fe2de07bae1b 0xdf1fe7fe0fffe3fb 0xbdf1fe7fe0fffe3f

def z391 : W := mkw 0xfddec29780000001 0x0fddec2978000000 0xbfffe007c0000000 0xdbfffe007c000000

def z392 : W := mkw 0x70b916457ec77ef0 0xc70b916457ec77ef 0xf0f81e07ffc7ffff 0xef0f81e07ffc7fff

def z393 : W := mkw 0x3b001d2029200000 0x13b001d202920000 0x7f001ff83ff80000 0xf7f001ff83ff8000

def z394 : W := mkw 0x0008421400000000 0x0000842140000000 0x1118e63800000000 0x01118e6380000000

def z395 : W := mkw 0x0000142800081304 0x1000014280008130 0x0000063800000382 0x0000006380000038

def z396 : W := mkw 0x36671dc2fec63e50 0x436671dc2fec63e5 0xfee71fc7ffc63fff 0xffee71fc7ffc63ff

def z397 : W := mkw 0xfff49d21f8051641 0x9fff49d21f805164 0x2ee01801f0001c04 0x42ee01801f0001c0

def z398 : W := mkw 0x000a429600000000 0x0000a42960000000 0x801fe00600000000 0x0801fe0060000000

def z399 : W := mkw 0xffd6ddb380000001 0x1ffd6ddb38000000 0x2fe7f9f9c0000000 0x52fe7f9f9c000000

def z400 : W := mkw 0x7bb01d697b6d3f44 0x97bb01d697b6d3f4 0x7fe01ff9fff83f8e 0xf7fe01ff9fff83f8

def z401 : W := mkw 0xb990b42829399306 0x1b990b4282939930 0x1118e6380839c382 0x01118e6380839c38

def z402 : W := mkw 0xffdedfb7a9200001 0x1ffdedfb7a920000 0xfffffffffff80000 0xffffffffffff8000

def z403 : W := mkw 0x002120007db7d6e2 0x8002120007db7d6e 0x000000003fffffff 0x2000000003ffffff

def z404 : W := mkw 0x064609c2c2402c50 0x4064609c2c2402c5 0xeee719c7c0003c7d 0xdeee719c7c0003c7

def z405 : W := mkw 0x0b0369fa077aa914 0x30b0369fa077aa91 0x0f07e1f807f80000 0x10f07e1f807f8000

def z406 : W := mkw 0x0020000010040000 0x0002000001004000 0xa0e0000030060000 0xea0e000003006000

def z407 : W := mkw 0xf998d63500000001 0x1f998d6350000000 0xf1f8fe3fc0000000 0xcf1f8fe3fc000000

def z408 : W := mkw 0x42001d2180000001 0x142001d218000000 0x00001801c0000000 0x000001801c000000

def z409 : W := mkw 0x7b981f2500000000 0x17b981f250000000 0xfff81fffc0000000 0xdfff81fffc000000

def z410 : W := mkw 0xfffedfb7f8051641 0x9fffedfb7f805164 0xfffffffff0001c04 0xdfffffffff0001c0

def z411 : W := mkw 0x000360da061aa110 0x2000360da061aa11 0xc107e1fe063e2079 0xbc107e1fe063e207

def z412 : W := mkw 0x3b211d687fee3f54 0x53b211d687fee3f5 0x7f001ff83ffe3fff 0xf7f001ff83ffe3ff

def z413 : W := mkw 0xfdfdf6353db78003 0x1fdfdf6353db7800 0xbfffe6383fffc000 0xfbfffe6383fffc00

def z414 : W := mkw 0x7b081f6d6b687fe4 0x97b081f6d6b687fe 0x7f001ffffff83fff 0xf7f001ffffff83ff

def z415 : W := mkw 0x000b62d60612e0b0 0x2000b62d60612e0b 0xc01fe1c60607e079 0xbc01fe1c60607e07

def z416 : W := mkw 0x400b76df461af7f0 0xa400b76df461af7f 0xd11fffffce3fffff 0xbd11fffffce3ffff

def z417 : W := mkw 0xffdedfff82082101 0x1ffdedfff8208210 0xffffffffce38238a 0xfffffffffce38238

def z418 : W := mkw 0xc4d4800180000001 0x0c4d480018000000 0x00e00001c0000000 0x000e00001c000000

def z419 : W := mkw 0xfdf5b4017db79642 0x8fdf5b4017db7964 0xbffff801ffffdc04 0xfbffff801ffffdc0

def z420 : W := mkw 0xffd49d2180000001 0x1ffd49d218000000 0x7fe01ff9c0000000 0xd7fe01ff9c000000

def z421 : W := mkw 0x70b9364d7e1ff7f0 0xa70b9364d7e1ff7f 0xf0f81e07fe3fffff 0xef0f81e07fe3ffff

def z422 : W := mkw 0xfffedffffb6d7fe5 0x9fffedffffb6d7fe 0xffffffffffffffff 0xffffffffffffffff

def z423 : W := mkw 0x020a4bdec2486df0 0x6020a4bdec2486df 0x40001fffc0003fff 0x040001fffc0003ff

def z424 : W := mkw 0x0002409200000000 0x0000240920000000 0x0107e1f800000000 0x10107e1f80000000

def z425 : W := mkw 0x002120003db78002 0x0002120003db7800 0x911fe0003fffc000 0xb911fe0003fffc00

def z426 : W := mkw 0xffdedfff83682905 0x1ffdedfff8368290 0xffffffffc7f80000 0xdffffffffc7f8000

def z427 : W := mkw 0x064609c282402800 0x0064609c28240280 0xeee719c7f7c03c0c 0xfeee719c7f7c03c0

def z428 : W := mkw 0xbdfde21c3dbfc1a2 0x2bdfde21c3dbfc1a 0xbfffe6383fffc382 0xfbfffe6383fffc38

def z429 : W := mkw 0x70b81605380552a0 0x870b81605380552a 0xb0f806003807c382 0xeb0f806003807c38

def z430 : W := mkw 0xc4ffc297d4860451 0x4c4ffc297d486045 0x80ffe007c0060071 0x080ffe007c006007

def z431 : W := mkw 0x066709c2fec77ef0 0xc066709c2fec77ef 0xeee719c7ffc7ffff 0xfeee719c7ffc7fff

def z432 : W := mkw 0x76f41d01f8c51e40 0xc76f41d01f8c51e4 0x2ee01801f1c01c04 0x42ee01801f1c01c0

def z433 : W := mkw 0x000b62de061ae1b0 0x2000b62de061ae1b 0x811fe1fe063fc071 0x1811fe1fe063fc07

def z434 : W := mkw 0xffffbfc7fff7fef2 0xcffffbfc7fff7fef 0xffffffc7ffffffff 0xfffffffc7fffffff

def z435 : W := mkw 0x7b0a5fffab683b05 0x17b0a5fffab683b0 0x7f001ffffff83f8e 0xf7f001ffffff83f8

def z436 : W := mkw 0x020b6bdec65aedf0 0x6020b6bdec65aedf 0xd11fffffce3fffff 0xbd11fffffce3ffff

def z437 : W := mkw 0x3f461da280000000 0x13f461da28000000 0xffe71fffc0000000 0xdffe71fffc000000

def z438 : W := mkw 0x00b0000010050000 0x000b000001005000 0x80f800000007c000 0x080f800000007c00

def z439 : W := mkw 0xbff49d683bed3b06 0x1bff49d683bed3b0 0x7fe01ff83ff83f8e 0xf7fe01ff83ff83f8

def z440 : W := mkw 0x3900000029200000 0x0390000002920000 0x1100000008380000 0x0110000000838000

def z441 : W := mkw 0x0000004002002000 0x0000000400200200 0x400001c006002008 0xb400001c00600200

def z442 : W := mkw 0xb991a0002d338002 0x0b991a0002d33800 0x911fe0000e3fc000 0xb911fe0000e3fc00

def z443 : W := mkw 0x0465000014860000 0x0046500001486000 0x80e7000000060000 0x080e700000006000

def z444 : W := mkw 0x0f6709ead7ee2d54 0x50f6709ead7ee2d5 0xefe719fff7fe3c7d 0xfefe719fff7fe3c7

def z445 : W := mkw 0x0b00096803682904 0x10b0009680368290 0x5f0007f80ff8238a 0xb5f0007f80ff8238

def z446 : W := mkw 0x020249b280000001 0x1020249b28000000 0x000001f800000000 0x0000001f80000000

def z447 : W := mkw 0x3b013d682f7afbb4 0x33b013d682f7afbb 0x7f001ff83fffffff 0xf7f001ff83ffffff

def z448 : W := mkw 0x04670082d4860450 0x404670082d486045 0xe0e71807f0063c7d 0xee0e71807f0063c7

def z449 : W := mkw 0x000240da02082110 0x2000240da0208211 0x000001f800000000 0x0000001f80000000

def z450 : W := mkw 0x020209c282402810 0x4020209c28240281 0x000001c000000000 0x0000001c00000000

def z451 : W := mkw 0x76f71dc3fec73e50 0xc76f71dc3fec73e5 0xeee719c7f7c63c7d 0xfeee719c7f7c63c7

def z452 : W := mkw 0x7bb01d2179651e44 0x97bb01d2179651e4 0x2ee01801f1c01c04 0x42ee01801f1c01c0

def z453 : W := mkw 0x3f6709c2ffe62c50 0x43f6709c2ffe62c5 0xffe719c7fffe3c7d 0xfffe719c7fffe3c7

def z454 : W := mkw 0xf99ad6b700000001 0x1f99ad6b70000000 0xd11fe7fe00000000 0x9d11fe7fe0000000

def z455 : W := mkw 0x0000004802082100 0x0000000480208210 0x010001f806380000 0x1010001f80638000

def z456 : W := mkw 0xbdf7e0da3fbfa112 0x2bdf7e0da3fbfa11 0xbfffe1f83fffc000 0xfbfffe1f83fffc00

def z457 : W := mkw 0xb990800000000000 0x0b99080000000000 0x1118e00000000000 0x01118e0000000000

def z458 : W := mkw 0x002300c256062450 0x0002300c25606245 0xe0e719c7f6063c7d 0xfe0e719c7f6063c7

def z459 : W := mkw 0x70ba5697780556e0 0x870ba5697780556e 0xf1fffffff807ffff 0xff1fffffff807fff

def z460 : W := mkw 0x000b42de060a61b0 0x2000b42de060a61b 0xc00707fe060623fb 0xbc00707fe060623f

def z461 : W := mkw 0x0221094056c62c50 0x40221094056c62c5 0x6e0019c037c63c7d 0xf6e0019c037c63c7

def z462 : W := mkw 0x30201400780556e0 0x830201400780556e 0x70001e003807ffff 0xe70001e003807fff

def z463 : W := mkw 0x3b031dea2f6a3b14 0x13b031dea2f6a3b1 0xff071ffe3ffe3fff 0xfff071ffe3ffe3ff

def z464 : W := mkw 0x3b087f7c2b78fba4 0x33b087f7c2b78fba 0x7f18fff83ff9ff8e 0xf7f18fff83ff9ff8

def z465 : W := mkw 0xc098c21500000001 0x0c098c2150000000 0x0018e00000000000 0x00018e0000000000

def z466 : W := mkw 0xfffedfb7b8050001 0x1fffedfb7b805000 0xfffffffff807c000 0xffffffffff807c00

def z467 : W := mkw 0xbdf5a0483fbfa102 0x0bdf5a0483fbfa10 0xffffe7f83fffe38a 0xfffffe7f83fffe38

def z468 : W := mkw 0x3b001d2000000000 0x13b001d200000000 0x2e00180000000000 0x42e0018000000000

def z469 : W := mkw 0xfb98df3500000001 0x1fb98df350000000 0x7f18fff800000000 0xd7f18fff80000000

def z470 : W := mkw 0x002120483fffbb06 0x0002120483fffbb0 0x000000003fffff8e 0x2000000003fffff8

def z471 : W := mkw 0x0000004802483b04 0x00000004802483b0 0x0000000000003f8e 0x00000000000003f8

def z472 : W := mkw 0x0008621c0018c1a0 0x20008621c0018c1a 0xd118e63e083fe3fb 0xad118e63e083fe3f

def z473 : W := mkw 0x0003008204020010 0x0000300820402001 0x8007000600060071 0x0800700060006007

def z474 : W := mkw 0x30b0000038050000 0x030b000003805000 0x20e0000030000000 0x420e000003000000

def z475 : W := mkw 0x0000000000000000 0x0000000000000000 0x6000180030003c0c 0xe6000180030003c0

def z476 : W := mkw 0xffffdfffffee3f55 0x5ffffdfffffee3f5 0xfffffffffffe3fff 0xffffffffffffe3ff

def z477 : W := mkw 0x066709c296c62810 0x4066709c296c6281 0xaee701c037c60000 0xfaee701c037c6000

def z478 : W := mkw 0xfdded6b780000001 0x1fdded6b78000000 0x91ffe63fc0000000 0x091ffe63fc000000

def z479 : W := mkw 0x0008625c0218e1a0 0x20008625c0218e1a 0x5118e7f80e39e38a 0xb5118e7f80e39e38

def z480 : W := mkw 0x000300c206022010 0x0000300c20602201 0x000701c006000000 0x1000701c00600000

def z481 : W := mkw 0x3900140029201200 0x0390014002920120 0x7f001e003ff83f8e 0xf7f001e003ff83f8

def z482 : W := mkw 0xf990942100000001 0x1f99094210000000 0x0000000000000000 0x0000000000000000

def z483 : W := mkw 0xbdffe2963db7c0b2 0x2bdffe2963db7c0b 0xbfffe0063fffc071 0xfbfffe0063fffc07

def z484 : W := mkw 0x464e5fb780000001 0x1464e5fb78000000 0xeee71fffc0000000 0xdeee71fffc000000

def z485 : W := mkw 0x0020000050040440 0x0002000005004044 0x20e01801f0001c04 0x420e01801f0001c0

def z486 : W := mkw 0x3020140078041640 0x0302014007804164 0xf0e01e07f8063fff 0xef0e01e07f8063ff

def z487 : W := mkw 0x8900a00001308002 0x08900a0000130800 0x0100e00000380000 0x00100e0000038000

def z488 : W := mkw 0x8f47c9f286c22811 0x58f47c9f286c2281 0x0f07e1f807c00000 0x10f07e1f807c0000

def z489 : W := mkw 0x7b981f6d2b683b04 0x17b981f6d2b683b0 0xfff81ffffff83f8e 0xffff81ffffff83f8

def z490 : W := mkw 0x0000200000108000 0x0000020000010800 0x1118e0000839c000 0x01118e0000839c00

def z491 : W := mkw 0x0021004056c62c50 0x40021004056c62c5 0xe0e01807f7c63c7d 0xee0e01807f7c63c7

def z492 : W := mkw 0xbdfda2043db7c0a2 0x0bdfda2043db7c0a 0xffffe6063fffe3fb 0xfffffe6063fffe3f

def z493 : W := mkw 0xbdf5a0007db78442 0x0bdf5a0007db7844 0xfffff807fffffc7d 0xffffff807fffffc7

def z494 : W := mkw 0x000b62960412c0b0 0x2000b62960412c0b 0xd01fe6060807e3fb 0xad01fe6060807e3f

def z495 : W := mkw 0x7bb81f25780556e0 0x97bb81f25780556e 0xfff81ffff807ffff 0xffff81ffff807fff

def z496 : W := mkw 0x8d65a0003db78002 0x08d65a0003db7800 0x0f07e0003fffc000 0x30f07e0003fffc00

def z497 : W := mkw 0x3b001d6802483b04 0x13b001d6802483b0 0x7f001ff800003f8e 0xd7f001ff800003f8

def z498 : W := mkw 0x3900142829281304 0x1390014282928130 0x3f0006383ff80382 0xf3f0006383ff8038

def z499 : W := mkw 0xbff48900f9e50c42 0x4bff48900f9e50c4 0x2ee01801f1c01c04 0x42ee01801f1c01c0

def z500 : W := mkw 0x79b81605792556e0 0x879b81605792556e 0xfff81e07ffffffff 0xffff81e07fffffff

def z501 : W := mkw 0xbff789c2d6c62c50 0x4bff789c2d6c62c5 0xfffff9c7f7c63c7d 0xffffff9c7f7c63c7

def z502 : W := mkw 0x3000140028001200 0x0300014002800120 0x2000180030001c04 0x42000180030001c0

def z503 : W := mkw 0xfffdbf6d7fffffe6 0x9fffdbf6d7fffffe 0xffffffffffffffff 0xffffffffffffffff

def z504 : W := mkw 0x002120483fbfe1b2 0x2002120483fbfe1b 0x000000003fffe3fb 0x2000000003fffe3f

def z505 : W := mkw 0x86f7a9c2d6d7ac52 0x486f7a9c2d6d7ac5 0xeefff9c7f7c7fc7d 0xfeefff9c7f7c7fc7

def z506 : W := mkw 0x3f671de2ffe63e54 0x53f671de2ffe63e5 0xeee719c7f7c63c7d 0xfeee719c7f7c63c7

def z507 : W := mkw 0x8446c09280000001 0x08446c0928000000 0x0007e00000000000 0x00007e0000000000

def z508 : W := mkw 0xfdfdb6053db78002 0x0fdfdb6053db7800 0xfffffe07ffffc000 0xffffffe07ffffc00

def z509 : W := mkw 0x000b629e041ac1b0 0x2000b629e041ac1b 0x911fe63e083fc3f3 0x0911fe63e083fc3f

def z510 : W := mkw 0x0000000000000000 0x0000000000000000 0x2e00000037c00000 0xf2e00000037c0000

def z511 : W := mkw 0x0021204856deedf0 0x60021204856deedf 0x000000003fffffff 0x2000000003ffffff

def z512 : W := mkw 0x046700c2d6862450 0x4046700c2d686245 0xc0e701c7c6062079 0xbc0e701c7c606207

def z513 : W := mkw 0xbdf5a0483fffbb06 0x0bdf5a0483fffbb0 0xbfffe0003fffff8e 0xfbfffe0003fffff8

def z514 : W := mkw 0x0020000050040440 0x0002000005004044 0x0000000030063c7d 0x20000000030063c7

def z515 : W := mkw 0x0b00092000000000 0x10b0009200000000 0x0f0001f800000000 0x10f0001f80000000

def z516 : W := mkw 0x06660982d0040440 0x006660982d004044 0xeee719c7f0063c7d 0xfeee719c7f0063c7

def z517 : W := mkw 0xbfd49d682b683b04 0x1bfd49d682b683b0 0xfffffff83ff83f8e 0xffffffff83ff83f8

def z518 : W := mkw 0xbff7bdeaffffbf56 0x5bff7bdeaffffbf5 0xffffffffffffffff 0xffffffffffffffff

def z519 : W := mkw 0x0000000000000000 0x0000000000000000 0x500006000800238a 0xa500006000800238

def z520 : W := mkw 0x70981605680156e0 0x870981605680156e 0x50181e07c801ffff 0x050181e07c801fff

def z521 : W := mkw 0x7b0a5fb780000001 0x17b0a5fb78000000 0x7f001fffc0000000 0xd7f001fffc000000

def z522 : W := mkw 0xbdf7a0c23fb7a012 0x0bdf7a0c23fb7a01 0xffffe1c63fffe079 0xfffffe1c63fffe07

def z523 : W := mkw 0x8f47e9fa861aa111 0x38f47e9fa861aa11 0x0f07e1f806380000 0x10f07e1f80638000

def z524 : W := mkw 0x0464000010840000 0x0046400001084000 0x2ee0000031c00000 0x42ee0000031c0000

def z525 : W := mkw 0x002100487fee3f54 0x4002100487fee3f5 0x000000003ffe3fff 0x2000000003ffe3ff

def z526 : W := mkw 0x30b00000780556e0 0x830b00000780556e 0xb0f800003807ffff 0xeb0f800003807fff

def z527 : W := mkw 0x8f44892080000001 0x18f4489208000000 0x0e00000000000000 0x00e0000000000000

def z528 : W := mkw 0xffd49d21a9601a05 0x1ffd49d21a9601a0 0x2ee01801f1c01c04 0x42ee01801f1c01c0

def z529 : W := mkw 0x04640000d0840440 0x404640000d084044 0x00e00001c0000000 0x000e00001c000000

def z530 : W := mkw 0x000120482f7afbb4 0x2000120482f7afbb 0x000000003fffffff 0x2000000003ffffff

def z531 : W := mkw 0x000b62de061ae1b0 0x2000b62de061ae1b 0x400007fe0e3fe3fb 0x2400007fe0e3fe3f

def z532 : W := mkw 0xf998f63529318003 0x1f998f6352931800 0x1118e6380839c000 0x01118e6380839c00

def z533 : W := mkw 0x3900142000000000 0x1390014200000000 0x1100063800000000 0x0110006380000000

def z534 : W := mkw 0x0000000800080100 0x0000000080008010 0x1100063808380382 0x0110006380838038

def z535 : W := mkw 0x00080204000040a0 0x000080204000040a 0x101806000801c382 0x0101806000801c38

def z536 : W := mkw 0x7fff1fefffef7ff4 0xd7fff1fefffef7ff 0xffff1fffffffffff 0xfffff1ffffffffff

def z537 : W := mkw 0x3f651d683fee3b04 0x13f651d683fee3b0 0xffe71ff83ffe3f8e 0xfffe71ff83ffe3f8

def z538 : W := mkw 0xbd45a0002db28002 0x0bd45a0002db2800 0x3f07e0003ff80000 0xf3f07e0003ff8000

def z539 : W := mkw 0xbdf5a00014978002 0x0bdf5a0001497800 0xbfffe0000007c000 0xdbfffe0000007c00

def z540 : W := mkw 0x046f62de169ee1b0 0x2046f62de169ee1b 0xffffe7fe3fffe3fb 0xfffffe7fe3fffe3f

def z541 : W := mkw 0x70b81605780556e0 0x870b81605780556e 0x101806003807ffff 0x2101806003807fff

def z542 : W := mkw 0xffdedfb780000001 0x1ffdedfb78000000 0x1f1fe7f800000000 0x11f1fe7f80000000

def z543 : W := mkw 0xffdedff7c2402c51 0x5ffdedff7c2402c5 0xffffffffc0003c7d 0xdffffffffc0003c7

def z544 : W := mkw 0x3900000000000000 0x0390000000000000 0x3f00000000000000 0xd3f0000000000000

def z545 : W := mkw 0x70981605400056e0 0x870981605400056e 0xf0f81e07c0003fff 0xcf0f81e07c0003ff

def z546 : W := mkw 0x3f6f7ffefffefff4 0x73f6f7ffefffefff 0xffffffffffffffff 0xffffffffffffffff

def z547 : W := mkw 0x3b081f6c2b687ba4 0x13b081f6c2b687ba 0xff181ffe3fffffff 0xfff181ffe3ffffff

def z548 : W := mkw 0x000360da061aa110 0x2000360da061aa11 0x911fe1f80e3fc000 0xb911fe1f80e3fc00

def z549 : W := mkw 0x84f5a00014978002 0x084f5a0001497800 0x91ffe0000e3fc000 0xb91ffe0000e3fc00

def z550 : W := mkw 0x84d4800000000000 0x084d480000000000 0x80ffe00000000000 0x080ffe0000000000

def z551 : W := mkw 0xffdedfb7c00056e1 0x9ffdedfb7c00056e 0xffffffffc0003fff 0xdffffffffc0003ff

def z552 : W := mkw 0xbdf4800039a50002 0x0bdf4800039a5000 0x3fe000003ff80000 0xf3fe000003ff8000

def z553 : W := mkw 0x00012048061ae1b0 0x200012048061ae1b 0x510007f80e3fe3fb 0xb510007f80e3fe3f

def z554 : W := mkw 0xf4fed697f80556e1 0x8f4fed697f80556e 0xf0fffe07f807ffff 0xef0fffe07f807fff

def z555 : W := mkw 0x066709c2d6c62c50 0x4066709c2d6c62c5 0x2ee719c1f7c01c04 0x52ee719c1f7c01c0

def z556 : W := mkw 0xb4f5a0003c978002 0x0b4f5a0003c97800 0xb0ffe0003807c000 0xeb0ffe0003807c00

def z557 : W := mkw 0x3b001d682b683b04 0x13b001d682b683b0 0x6e001ff831c03f8e 0x46e001ff831c03f8

def z558 : W := mkw 0x0200094002402800 0x0020009400240280 0x400019c000003c0c 0x0400019c000003c0

def z559 : W := mkw 0x000320ca061ae1b0 0x2000320ca061ae1b 0xc00701c60e3fe3fb 0xbc00701c60e3fe3f

def z560 : W := mkw 0xbfd49d2000000000 0x1bfd49d200000000 0xfffffff800000000 0xdfffffff80000000

def z561 : W := mkw 0x00080204000040a0 0x000080204000040a 0x40000606000023fb 0x040000606000023f

def z562 : W := mkw 0x72ba1fc7fa457ef0 0xc72ba1fc7fa457ef 0xf0f81fc7f807ffff 0xef0f81fc7f807fff

def z563 : W := mkw 0x000a42de020861b0 0x2000a42de020861b 0x510007fe0e3823fb 0xb510007fe0e3823f

def z564 : W := mkw 0x76ff7fdffedffff0 0xe76ff7fdffedffff 0xffffffffffffffff 0xffffffffffffffff

def z565 : W := mkw 0x000000482b683b04 0x0000000482b683b0 0x510007f83ff83f8e 0xb510007f83ff83f8

def z566 : W := mkw 0x70981605280152a0 0x870981605280152a 0xf0f81e07c801c382 0xcf0f81e07c801c38

def z567 : W := mkw 0xffffffffd6deedf1 0x7ffffffffd6deedf 0xffffffffffffffff 0xffffffffffffffff

def z568 : W := mkw 0x0000200029318002 0x0000020002931800 0x000000000839c000 0x0000000000839c00

def z569 : W := mkw 0xffffffb794978003 0x1ffffffb79497800 0xffffffffc007c000 0xdffffffffc007c00

def z570 : W := mkw 0x390014682b283304 0x1390014682b28330 0x510007f80e38238a 0xb510007f80e38238

def z571 : W := mkw 0x76fc1f05f8c55ee0 0xc76fc1f05f8c55ee 0xfef81e07f9c7ffff 0xefef81e07f9c7fff

def z572 : W := mkw 0x066709c2d6c62c50 0x4066709c2d6c62c5 0xc0e719c7c0063c7d 0x0c0e719c7c0063c7

def z573 : W := mkw 0x70b80205780544e0 0x870b80205780544e 0xb0f80007f807c071 0xeb0f80007f807c07

def z574 : W := mkw 0x0665094016c62800 0x00665094016c6280 0xeee719c037c63c0c 0xfeee719c037c63c0

def z575 : W := mkw 0x729a5fb780000001 0x1729a5fb78000000 0xf0f81fffc0000000 0xcf0f81fffc000000

def z576 : W := mkw 0x0465004056c62c50 0x40465004056c62c5 0xaee7000037c63c7d 0xfaee7000037c63c7

def z577 : W := mkw 0xbdf5a0003db78002 0x0bdf5a0003db7800 0x2fe7e00037f80000 0x52fe7e00037f8000

def z578 : W := mkw 0x0000000000000000 0x0000000000000000 0x911fe00000000000 0x9911fe0000000000

def z579 : W := mkw 0xf998d63d29281305 0x1f998d63d2928130 0x1118e63808380382 0x01118e6380838038

def z580 : W := mkw 0x064709c286022010 0x0064709c28602201 0xeee719c7c6062079 0xfeee719c7c606207

def z581 : W := mkw 0xbdd5a00004128000 0x0bdd5a0000412800 0xbfffe0000e3fc000 0xfbfffe0000e3fc00

def z582 : W := mkw 0x46ff0bc7d6c76cf0 0xc46ff0bc7d6c76cf 0xeeff19c7f7c7fc7d 0xfeeff19c7f7c7fc7

def z583 : W := mkw 0x066709c2d6c62c50 0x4066709c2d6c62c5 0x0e0701c037c63c7d 0x30e0701c037c63c7

def z584 : W := mkw 0x70b0140178051640 0x870b014017805164 0x70e01e01f8003f8e 0xe70e01e01f8003f8

def z585 : W := mkw 0xfff5bd21bdb78003 0x1fff5bd21bdb7800 0xbffff801ffffc000 0xfbffff801ffffc00

def z586 : W := mkw 0xbff49d2039e51a06 0x1bff49d2039e51a0 0x2ee0180031c01c04 0x42ee0180031c01c0

def z587 : W := mkw 0x7bbb7fff7f7ffff4 0xb7bbb7fff7f7ffff 0xffffffffffffffff 0xffffffffffffffff

def z588 : W := mkw 0x390000482b282100 0x0390000482b28210 0x7f0007f83ff8238a 0xf7f0007f83ff8238

def z589 : W := mkw 0xbdf5a0483fbfe1b2 0x2bdf5a0483fbfe1b 0xbfffe0003fffe3fb 0xfbfffe0003fffe3f

def z590 : W := mkw 0x40b80205500544e0 0x840b80205500544e 0xd0f80607c807e3fb 0xad0f80607c807e3f

def z591 : W := mkw 0xbff789c2ffe72c52 0x4bff789c2ffe72c5 0xeee719c7f7c63c7d 0xfeee719c7f7c63c7

def z592 : W := mkw 0x300014482b683b04 0x0300014482b683b0 0x70001e003ff83f8e 0xe70001e003ff83f8

def z593 : W := mkw 0x066f4bded6ce6df0 0x6066f4bded6ce6df 0xeee71ffff7c63fff 0xfeee71ffff7c63ff

def z594 : W := mkw 0x70b0140178051640 0x870b014017805164 0xb0f81801f807dc04 0xeb0f81801f807dc0

def z595 : W := mkw 0x30b0000078050440 0x030b000007805044 0xf0f81807f807fc7d 0xef0f81807f807fc7

def z596 : W := mkw 0x40b80205780556e0 0x840b80205780556e 0x80f80007f807ffff 0x280f80007f807fff

def z597 : W := mkw 0x00000000400056e0 0x800000000400056e 0x0000000000003fff 0x00000000000003ff

def z598 : W := mkw 0x3900142029201204 0x1390014202920120 0x0000000000000000 0x0000000000000000

def z599 : W := mkw 0x7bb81f2579655ee4 0x97bb81f2579655ee 0xfef81e07f9c7ffff 0xefef81e07f9c7fff

def z600 : W := mkw 0x0000000000000000 0x0000000000000000 0xc000000600062079 0xac00000060006207

def z601 : W := mkw 0x0003609204128010 0x2000360920412801 0x0007e00000000000 0x00007e0000000000

def z602 : W := mkw 0xfdfc960579a556e2 0x8fdfc960579a556e 0xfef81e07f9c7ffff 0xefef81e07f9c7fff

def z603 : W := mkw 0x0644090080000000 0x0064409008000000 0x2ee01801c0000000 0x42ee01801c000000

def z604 : W := mkw 0x400a56df420877f0 0xa400a56df420877f 0x40001fffc0003fff 0x040001fffc0003ff

def z605 : W := mkw 0x420a1fc7c2407ef0 0xc420a1fc7c2407ef 0x40001fc7c0003fff 0x040001fc7c0003ff

def z606 : W := mkw 0xf4fdb6057c97d6e2 0x8f4fdb6057c97d6e 0xf0fffe07f807ffff 0xef0fffe07f807fff

def z607 : W := mkw 0x3b001d6802082100 0x13b001d680208210 0x7f001ff80e38238a 0xf7f001ff80e38238

def z608 : W := mkw 0x000b62de061ae1b0 0x2000b62de061ae1b 0xc01fe7fe0007e3fb 0x0c01fe7fe0007e3f

def z609 : W := mkw 0x046700c2d6c62c50 0x4046700c2d6c62c5 0x80e70007f7c63c7d 0x280e70007f7c63c7

def z610 : W := mkw 0xb998e21c2939c1a2 0x2b998e21c2939c1a 0x1118e6380839c382 0x01118e6380839c38

def z611 : W := mkw 0xffdfffb78412c0b1 0x3ffdfffb78412c0b 0xffffffffc007c071 0xdffffffffc007c07

def z612 : W := mkw 0xbddec29600000000 0x0bddec2960000000 0xffffe7fe00000000 0xdffffe7fe0000000

def z613 : W := mkw 0x002300c256c62c50 0x4002300c256c62c5 0xc00701c637c63c7d 0xbc00701c637c63c7

def z614 : W := mkw 0xbdf5a0003db78002 0x0bdf5a0003db7800 0x91ffe000083fc000 0x091ffe000083fc00

def z615 : W := mkw 0xbff7e9b2bdb78003 0x1bff7e9b2bdb7800 0xbfffe1f83fffc000 0xfbfffe1f83fffc00

def z616 : W := mkw 0xffdedfb780000001 0x1ffdedfb78000000 0xaefff807c0000000 0x4aefff807c000000

def z617 : W := mkw 0x32001d402a403a00 0x032001d402a403a0 0x7e001fc03fc03f8e 0xf7e001fc03fc03f8

def z618 : W := mkw 0x3900000029200000 0x0390000002920000 0x2e00000031c00000 0x42e00000031c0000

def z619 : W := mkw 0x8f45a96807faa906 0x18f45a96807faa90 0x0f07e1f807f80000 0x10f07e1f807f8000

def z620 : W := mkw 0x0020000039a50002 0x00020000039a5000 0x0000000031c00000 0x00000000031c0000

def z621 : W := mkw 0x00080204000040a0 0x000080204000040a 0x801800060007c071 0x0801800060007c07

def z622 : W := mkw 0x70981605280152a0 0x870981605280152a 0x70181e003801ff8e 0xe70181e003801ff8

def z623 : W := mkw 0xb9b1a0003db78002 0x0b9b1a0003db7800 0x1118e0003fffc000 0x21118e0003fffc00

def z624 : W := mkw 0x3b001d2829281304 0x13b001d282928130 0x7f001ff808380382 0xd7f001ff80838038

def z625 : W := mkw 0x0b0b6bfe077ae9b4 0x30b0b6bfe077ae9b 0xdf1fe7fe0fffe3fb 0xbdf1fe7fe0fffe3f

def z626 : W := mkw 0x30bb62de3e1fe1b0 0x230bb62de3e1fe1b 0xf1ffe7fe3e3fe3fb 0xff1ffe7fe3e3fe3f

def z627 : W := mkw 0x4008160500000000 0x0400816050000000 0x40001e07c0000000 0x040001e07c000000

def z628 : W := mkw 0xc4ffe29794978003 0x0c4ffe2979497800 0x80ffe007c007c000 0x080ffe007c007c00

def z629 : W := mkw 0x0020000050c40c40 0x40020000050c40c4 0x0000000031c01c04 0x00000000031c01c0

def z630 : W := mkw 0x06660982d0c40c40 0x406660982d0c40c4 0xeee719c7f1c01c04 0xdeee719c7f1c01c0

def z631 : W := mkw 0x420a5ff7c2402c51 0x5420a5ff7c2402c5 0x40001fffc0003c7d 0x040001fffc0003c7

def z632 : W := mkw 0x300014482a083300 0x0300014482a08330 0x71001ff83e383f8e 0xf71001ff83e383f8

def z633 : W := mkw 0xb99be2de2f3be1b2 0x2b99be2de2f3be1b 0xd11fe7fe0e3fe3fb 0xbd11fe7fe0e3fe3f

def z634 : W := mkw 0xffdc9f2580000001 0x1ffdc9f258000000 0xfef81e07c0000000 0xcfef81e07c000000

def z635 : W := mkw 0x0202098280000000 0x0020209828000000 0x400019c7c0000000 0x0400019c7c000000

def z636 : W := mkw 0xfddcd63500000001 0x1fddcd6350000000 0xbfffe63800000000 0xdbfffe6380000000

def z637 : W := mkw 0xfdf4940179a51642 0x8fdf4940179a5164 0x2ee01801f1c01c04 0x42ee01801f1c01c0

def z638 : W := mkw 0x420b7fff861ae1b1 0x3420b7fff861ae1b 0xd11fffffce3fe3fb 0xbd11fffffce3fe3f

def z639 : W := mkw 0x84f5a00014978002 0x084f5a0001497800 0xaeffe00037c7c000 0xfaeffe00037c7c00

def z640 : W := mkw 0x000a42de020861b0 0x2000a42de020861b 0xd11fe7fe000023fb 0x9d11fe7fe000023f

def z641 : W := mkw 0x000b62de061aa110 0x2000b62de061aa11 0xd11fe7fe06380000 0x9d11fe7fe0638000

def z642 : W := mkw 0xfffffff7fff7ac53 0x5fffffff7fff7ac5 0xfffffffffffffc7d 0xffffffffffffffc7

def z643 : W := mkw 0x0000000029200000 0x0000000002920000 0x000000003ff80000 0x2000000003ff8000

def z644 : W := mkw 0x000b62de2f7afbb4 0x2000b62de2f7afbb 0xd11fe7fe3fffffff 0xbd11fe7fe3ffffff

def z645 : W := mkw 0x0001200005b28002 0x00001200005b2800 0x0000000007f80000 0x00000000007f8000

def z646 : W := mkw 0x3d6500003da60000 0x03d6500003da6000 0xbfe700003ffe0000 0xfbfe700003ffe000

def z647 : W := mkw 0x70981605280152a0 0x870981605280152a 0xd01806060807e3fb 0xad01806060807e3f

def z648 : W := mkw 0xb990a00029318002 0x0b990a0002931800 0x3f18e0003ff9c000 0xf3f18e0003ff9c00

def z649 : W := mkw 0x40b80205500544e0 0x840b80205500544e 0xe0f81807f007fc7d 0xee0f81807f007fc7

def z650 : W := mkw 0x72b81f457a457ee0 0x872b81f457a457ee 0xfef81fc7ffc7ffff 0xffef81fc7ffc7fff

def z651 : W := mkw 0x002120407ff7ac52 0x4002120407ff7ac5 0x000000003ffffc7d 0x2000000003ffffc7

def z652 : W := mkw 0xfffedfb7d00544e1 0x9fffedfb7d00544e 0xffffffffc007c071 0xdffffffffc007c07

def z653 : W := mkw 0xffffffb7fdb7d6e3 0x9ffffffb7fdb7d6e 0xffffffffffffffff 0xffffffffffffffff

def z654 : W := mkw 0x3b0a5fb600000000 0x13b0a5fb60000000 0xff1ffffe00000000 0xdff1ffffe0000000

def z655 : W := mkw 0x000922040412c0a0 0x0000922040412c0a 0xd11fe6060e3fe3fb 0xbd11fe6060e3fe3f

def z656 : W := mkw 0xffdfffb785b28003 0x1ffdfffb785b2800 0xffffffffc7f80000 0xdffffffffc7f8000

def z657 : W := mkw 0xb990800029210002 0x0b99080002921000 0x0000000000000000 0x0000000000000000

def z658 : W := mkw 0x06640940d2c42c40 0x406640940d2c42c4 0x6ee019c1f7c03c0c 0xf6ee019c1f7c03c0

def z659 : W := mkw 0x3b013d682f7abb04 0x13b013d682f7abb0 0xff1ffff83fffff8e 0xfff1ffff83fffff8

def z660 : W := mkw 0x420a5fff820861b1 0x3420a5fff820861b 0x40001fffc00023fb 0x040001fffc00023f

def z661 : W := mkw 0x8f4febfe861ae1b1 0x38f4febfe861ae1b 0xdf1fe7fe0e3fe3fb 0xbdf1fe7fe0e3fe3f

def z662 : W := mkw 0x002b62de561ee5f0 0x2002b62de561ee5f 0xf1fffffffe3fffff 0xff1fffffffe3ffff

def z663 : W := mkw 0x72ba5fb7f80556e1 0x972ba5fb7f80556e 0xf0f81ffff807ffff 0xef0f81ffff807fff

def z664 : W := mkw 0x40b0000150050440 0x840b000015005044 0x00e00001c0000000 0x000e00001c000000

def z665 : W := mkw 0x70981605000040a0 0x070981605000040a 0xf0f81e07c807e3fb 0xef0f81e07c807e3f

def z666 : W := mkw 0xbdf4800039a50002 0x0bdf4800039a5000 0xbef8000039c7c000 0xebef8000039c7c00

def z667 : W := mkw 0x74ff1687fc8756f0 0xc74ff1687fc8756f 0xf0ff1e07f807ffff 0xef0ff1e07f807fff

def z668 : W := mkw 0x70b0140178051640 0x870b014017805164 0xe0e01807f0063c7d 0xee0e01807f0063c7

def z669 : W := mkw 0x70ba56df7a0d77f0 0xa70ba56df7a0d77f 0xf0f81ffff807ffff 0xef0f81ffff807fff

def z670 : W := mkw 0x00280204780556e0 0x800280204780556e 0xd01806063807ffff 0xad01806063807fff

def z671 : W := mkw 0x000b62960412c0b0 0x2000b62960412c0b 0xd11fe7fe0007c071 0x9d11fe7fe0007c07

def z672 : W := mkw 0x000200c202002010 0x0000200c20200201 0x400001c600002079 0x0400001c60000207

def z673 : W := mkw 0xffdedfb780000001 0x1ffdedfb78000000 0x6ee01fffc0000000 0x46ee01fffc000000

def z674 : W := mkw 0x000b42d606022010 0x0000b42d60602201 0xd11fe7fe06062079 0xbd11fe7fe0606207

def z675 : W := mkw 0x3b001d2029601a04 0x13b001d2029601a0 0x3f0018003ff81c04 0xf3f0018003ff81c0

def z676 : W := mkw 0x000a429600000000 0x0000a42960000000 0x400007fe00000000 0x0400007fe0000000

def z677 : W := mkw 0x466f1fc7d6c67ef0 0xc466f1fc7d6c67ef 0xeee71fc7f7c63fff 0xfeee71fc7f7c63ff

def z678 : W := mkw 0x0445000004820000 0x0044500000482000 0x0e07000007c00000 0x10e07000007c0000

def z679 : W := mkw 0x84f7a082d4978452 0x484f7a082d497845 0x80ffe007c007c071 0x080ffe007c007c07

def z680 : W := mkw 0x0009224c061ae1b0 0x20009224c061ae1b 0xd01806060e3fe3fb 0xad01806060e3fe3f

def z681 : W := mkw 0x020309c206422810 0x0020309c20642281 0xee0719c637c63c7d 0xfee0719c637c63c7

def z682 : W := mkw 0xf9b8b6057935d6e2 0x8f9b8b6057935d6e 0xf1f8fe07f83fffff 0xef1f8fe07f83ffff

def z683 : W := mkw 0xffdeffbf8018c1a1 0x3ffdeffbf8018c1a 0xffffffffc839c382 0xdffffffffc839c38

def z684 : W := mkw 0xf998f63d0018c1a1 0x3f998f63d0018c1a 0x1118e6380839c382 0x01118e6380839c38

def z685 : W := mkw 0xbdf5800014860000 0x0bdf580001486000 0xbfffe00037c60000 0xfbfffe00037c6000

def z686 : W := mkw 0x022209c2d2442c50 0x4022209c2d2442c5 0xe0e019c7f0063c7d 0xee0e019c7f0063c7

def z687 : W := mkw 0x066729c2fff7ac52 0x4066729c2fff7ac5 0xeee719c7fffffc7d 0xfeee719c7fffffc7

def z688 : W := mkw 0x02021deac2483f54 0x502021deac2483f5 0x40001fffc0003fff 0x040001fffc0003ff

def z689 : W := mkw 0x02001d6802483b04 0x102001d6802483b0 0x6e001ff837c03f8e 0xf6e001ff837c03f8

def z690 : W := mkw 0x0009625c061ae1b0 0x20009625c061ae1b 0x1118e6380e3fe3fb 0x21118e6380e3fe3f

def z691 : W := mkw 0xfff49d21d0c40c41 0x5fff49d21d0c40c4 0x2ee01801f1c01c04 0x42ee01801f1c01c0

def z692 : W := mkw 0x00200000500544e0 0x800200000500544e 0x000000000007c071 0x0000000000007c07

def z693 : W := mkw 0xbdf5a0003db78002 0x0bdf5a0003db7800 0xaeffe00031c7c000 0x4aeffe00031c7c00

def z694 : W := mkw 0x30b80204380540a0 0x030b80204380540a 0xf0f806063807e3fb 0xef0f806063807e3f

def z695 : W := mkw 0xbff7a982bdb78002 0x0bff7a982bdb7800 0xfffff9c7ffffc000 0xffffff9c7ffffc00

def z696 : W := mkw 0xbf46ddfaab683b05 0x1bf46ddfaab683b0 0x7f07fff83ff83f8e 0xf7f07fff83ff83f8

def z697 : W := mkw 0x0000000000000000 0x0000000000000000 0x510007f800000000 0x9510007f80000000

def z698 : W := mkw 0x40980205000140a0 0x840980205000140a 0x001800000001c000 0x0001800000001c00

def z699 : W := mkw 0xc6decb9780000001 0x0c6decb978000000 0xeefff9c7c0000000 0xdeefff9c7c000000

def z700 : W := mkw 0x0000000000000000 0x0000000000000000 0xe0e01807c0000000 0xce0e01807c000000

def z701 : W := mkw 0x0200090000400800 0x0020009000040080 0x2e00180031c01c04 0x42e00180031c01c0

def z702 : W := mkw 0xbff5a9403ff7a802 0x0bff5a9403ff7a80 0xfffff9c03ffffc0c 0xffffff9c03ffffc0

def z703 : W := mkw 0x000a62de0218e1b0 0x2000a62de0218e1b 0x5118e7fe0839e3fb 0x05118e7fe0839e3f

def z704 : W := mkw 0x046f62ded69ee5f0 0x6046f62ded69ee5f 0xd1ffe7ffce3fe3fb 0xbd1ffe7ffce3fe3f

def z705 : W := mkw 0xbdf7a082fdb78452 0x4bdf7a082fdb7845 0xbfffe007ffffc071 0xfbfffe007ffffc07

def z706 : W := mkw 0x0000140000001200 0x0000014000000120 0x40001e0000003f8e 0x040001e0000003f8

def z707 : W := mkw 0x064709c286422810 0x0064709c28642281 0xeee719c7f7c63c7d 0xfeee719c7f7c63c7

def z708 : W := mkw 0xffdedfb780000001 0x1ffdedfb78000000 0xffffffffc807c000 0xfffffffffc807c00

def z709 : W := mkw 0xc6decbb780000001 0x1c6decbb78000000 0x80ffe1ffc0000000 0x080ffe1ffc000000

def z710 : W := mkw 0x8f4ecbb680000001 0x18f4ecbb68000000 0xffffffffc0000000 0xdffffffffc000000

def z711 : W := mkw 0x8d45a00005b28002 0x08d45a00005b2800 0x8f1fe00007ffc000 0x18f1fe00007ffc00

def z712 : W := mkw 0x000a629e0018c1a0 0x2000a629e0018c1a 0xd11fe7fe083fe3fb 0xbd11fe7fe083fe3f

def z713 : W := mkw 0x86f5bd6816dfbb06 0x186f5bd6816dfbb0 0xc0fffff80007ff8e 0x0c0fffff80007ff8

def z714 : W := mkw 0x000b62960412c0a0 0x0000b62960412c0a 0xd11fe7fe0e3fe3fb 0xbd11fe7fe0e3fe3f

def z715 : W := mkw 0x0465004056c62c50 0x40465004056c62c5 0xeee71807f7c63c7d 0xfeee71807f7c63c7

def z716 : W := mkw 0xf0b8d615780556e1 0x8f0b8d615780556e 0xf0f8fe07f807ffff 0xef0f8fe07f807fff

def z717 : W := mkw 0x70b81605500444e0 0x070b81605500444e 0xf0f81e07f807ffff 0xef0f81e07f807fff

def z718 : W := mkw 0xf9b89625780556e1 0x9f9b89625780556e 0xf0f81e07f807ffff 0xef0f81e07f807fff

def z719 : W := mkw 0x422b7fb7bdb78003 0x1422b7fb7bdb7800 0x40001fffffffc000 0x240001fffffffc00

def z720 : W := mkw 0x06670982d4c60c50 0x406670982d4c60c5 0xaee71807f7c61c75 0xfaee71807f7c61c7

def z721 : W := mkw 0x8df5a00015b78002 0x08df5a00015b7800 0xafffe00037ffc000 0xfafffe00037ffc00

def z722 : W := mkw 0xc4dec2dfab683b05 0x0c4dec2dfab683b0 0x80ffe007fff83f8e 0x280ffe007fff83f8

def z723 : W := mkw 0x066769dad6dead50 0x6066769dad6dead5 0xfffff9fffffffc7d 0xffffff9fffffffc7

def z724 : W := mkw 0x3b0b7fb62d72dab4 0x33b0b7fb62d72dab 0xae1ff80631c7dc75 0x4ae1ff80631c7dc7

def z725 : W := mkw 0x70b374db7e1fb750 0xa70b374db7e1fb75 0x21e7f9f9f6381c04 0x521e7f9f9f6381c0

def z726 : W := mkw 0x3d6714aafdae1754 0x53d6714aafdae175 0x91e7063fc83e03f3 0x091e7063fc83e03f

def z727 : W := mkw 0xbdf5a0003db79202 0x0bdf5a0003db7920 0xbfffe0003fffff8e 0xfbfffe0003fffff8

def z728 : W := mkw 0xbdf5a0007db78442 0x0bdf5a0007db7844 0xbfffe007ffffc071 0xfbfffe007ffffc07

def z729 : W := mkw 0xcfdedfb780000001 0x1cfdedfb78000000 0xcfffffffc0000000 0x1cfffffffc000000

def z730 : W := mkw 0x0009224c061ae1a0 0x00009224c061ae1a 0xd11fe7fe0e3fe3fb 0xbd11fe7fe0e3fe3f

def z731 : W := mkw 0x002120487fffedf2 0x6002120487fffedf 0x000000003fffffff 0x2000000003ffffff

def z732 : W := mkw 0x066609c2d2c42c50 0x4066609c2d2c42c5 0x6ee019c7f7c03c7d 0xf6ee019c7f7c03c7

def z733 : W := mkw 0x06660982d0c40c40 0x406660982d0c40c4 0xeee719c7f1c63c7d 0xfeee719c7f1c63c7

def z734 : W := mkw 0x7099364d061ae1b0 0x27099364d061ae1b 0xf0f81e07ce3fe3fb 0xef0f81e07ce3fe3f

def z735 : W := mkw 0xcd4db60545b2d6e2 0x8cd4db60545b2d6e 0x4f07fe07c7f83fff 0x14f07fe07c7f83ff

def z736 : W := mkw 0xfdded6b780000001 0x1fdded6b78000000 0xd1ffe7ffc0000000 0x9d1ffe7ffc000000

def z737 : W := mkw 0x70b81605780556e0 0x870b81605780556e 0xf1fffe07f807ffff 0xff1fffe07f807fff

def z738 : W := mkw 0x06660982d0c40c50 0x406660982d0c40c5 0x2ee01807f1c01c75 0x42ee01807f1c01c7

def z739 : W := mkw 0xc4ffe297d497c4e3 0x8c4ffe297d497c4e 0x80ffe007c007c071 0x080ffe007c007c07

def z740 : W := mkw 0x8d45a00005b28002 0x08d45a00005b2800 0x1f1fe0000ff9c000 0x11f1fe0000ff9c00

def z741 : W := mkw 0x066709c2d6c62c50 0x4066709c2d6c62c5 0xffe71ffff7c63c7d 0xfffe71ffff7c63c7

def z742 : W := mkw 0xffd5bd69861ae1b1 0x3ffd5bd69861ae1b 0x2ee01801ce3fe3fb 0x62ee01801ce3fe3f

def z743 : W := mkw 0x066749f2d6c62c51 0x5066749f2d6c62c5 0xeee719fff7c63c7d 0xfeee719fff7c63c7

def z744 : W := mkw 0xffdedfb7800040a1 0x1ffdedfb7800040a 0xffffffffc007c071 0xdffffffffc007c07

def z745 : W := mkw 0x30201400780556e0 0x830201400780556e 0xf0e01e07f807ffff 0xef0e01e07f807fff

def z746 : W := mkw 0xf998f6352931d2a3 0x9f998f6352931d2a 0x1118e6380839c382 0x01118e6380839c38

def z747 : W := mkw 0x066729c2d6d6ac50 0x4066729c2d6d6ac5 0xefe7f9c7f7fe3c7d 0xfefe7f9c7f7fe3c7

def z748 : W := mkw 0xbdfec2de3bad61b2 0x2bdfec2de3bad61b 0x6ee007fe31c023fb 0x46ee007fe31c023f

def z749 : W := mkw 0x3b001d682b683b04 0x13b001d682b683b0 0xff001ffe3ffe3fff 0xfff001ffe3ffe3ff

def z750 : W := mkw 0xffdedfb780400801 0x1ffdedfb78040080 0xfffffffff1c01c04 0xdfffffffff1c01c0

def z751 : W := mkw 0xffdedfb780000001 0x1ffdedfb78000000 0xfffffffff0003c0c 0xffffffffff0003c0

def z752 : W := mkw 0xffdedfb7a8000001 0x1ffdedfb7a800000 0xfffffffff8000000 0xffffffffff800000

def z753 : W := mkw 0x8f46c9b280000001 0x18f46c9b28000000 0x2fe7f9f9c0000000 0x52fe7f9f9c000000

def z754 : W := mkw 0x0220090050440c40 0x00220090050440c4 0xeee01807f1c63c7d 0xeeee01807f1c63c7

def z755 : W := mkw 0x3b901d682b693b04 0x13b901d682b693b0 0x7f181ff83ff9ff8e 0xf7f181ff83ff9ff8

def z756 : W := mkw 0x392120003db78002 0x0392120003db7800 0xbf1fe0003fffc000 0xfbf1fe0003fffc00

def z757 : W := mkw 0x066729cad6dead50 0x6066729cad6dead5 0xeee719c7f7fe3c7d 0xfeee719c7f7fe3c7

def z758 : W := mkw 0xf9b9d67556c62c51 0x5f9b9d67556c62c5 0x1118e63837c63c7d 0x21118e63837c63c7

def z759 : W := mkw 0xffdedfb780000001 0x1ffdedfb78000000 0xffffffffc800238a 0xfffffffffc800238

def z760 : W := mkw 0x0464000050840440 0x0046400005084044 0xeee01807f1c63c7d 0xeeee01807f1c63c7

def z761 : W := mkw 0x002120487fffbf56 0x4002120487fffbf5 0x000000003fffffff 0x2000000003ffffff

def z762 : W := mkw 0xbdf5a0007db78452 0x4bdf5a0007db7845 0xbfffe0003fffc071 0xfbfffe0003fffc07

def z763 : W := mkw 0x76df1fc7aec37ab0 0xc76df1fc7aec37ab 0x1e1f07c00fc1c382 0x11e1f07c00fc1c38

def z764 : W := mkw 0xfdf5a0017db78442 0x8fdf5a0017db7844 0xbfffe001ffffc000 0xfbfffe001ffffc00

def z765 : W := mkw 0xffdedfb781600805 0x1ffdedfb78160080 0xffffffffc1c00000 0xdffffffffc1c0000

def z766 : W := mkw 0x420a5fff42487ff4 0xb420a5fff42487ff 0x40001fffc0003fff 0x040001fffc0003ff

def z767 : W := mkw 0xbd45a0002db28002 0x0bd45a0002db2800 0xbf1fe0003fffc000 0xfbf1fe0003fffc00

def z768 : W := mkw 0xbb92a9c2eb71ac52 0x4bb92a9c2eb71ac5 0x5118f9c7c839fc7d 0x05118f9c7c839fc7

def z769 : W := mkw 0xffdedfb780000001 0x1ffdedfb78000000 0x6fe7ffffc0000000 0x56fe7ffffc000000

def z770 : W := mkw 0x06650940d6c62c50 0x406650940d6c62c5 0xeee01807f7c63c7d 0xeeee01807f7c63c7

def z771 : W := mkw 0x34f520003c978000 0x034f520003c97800 0xbfffe0003fffc000 0xfbfffe0003fffc00

def z772 : W := mkw 0x020009482b683b04 0x0020009482b683b0 0x7f001ff83ff83f8e 0xf7f001ff83ff83f8

def z773 : W := mkw 0x8f47e9fa877aa915 0x38f47e9fa877aa91 0x0f07e1f807f80000 0x10f07e1f807f8000

def z774 : W := mkw 0xbdf5a0007db78442 0x0bdf5a0007db7844 0xbfffe0003ffffc7d 0xfbfffe0003ffffc7

def z775 : W := mkw 0x000a42de020861a0 0x0000a42de020861a 0xd11fe7fe0e3fe3fb 0xbd11fe7fe0e3fe3f

def z776 : W := mkw 0x066709ead6ce2d54 0x5066709ead6ce2d5 0xeee719fff7c63c7d 0xfeee719fff7c63c7

def z777 : W := mkw 0x70981605280052a0 0x070981605280052a 0xf0f81e07f807ffff 0xef0f81e07f807fff

def z778 : W := mkw 0x0001200004128000 0x0000120000412800 0xbf1fe0003fffc000 0xfbf1fe0003fffc00

def z779 : W := mkw 0x4bb80b6d536d6de4 0x94bb80b6d536d6de 0x8ff801ffc7ffc071 0x18ff801ffc7ffc07

def z780 : W := mkw 0xbdf5a0003db78002 0x0bdf5a0003db7800 0xffffe0063fffe079 0xfffffe0063fffe07

def z781 : W := mkw 0xf99ad6b700000001 0x1f99ad6b70000000 0xf1ffffffc0000000 0xdf1ffffffc000000

def z782 : W := mkw 0xbdf5b4203db78002 0x1bdf5b4203db7800 0xbfffe6383fffc000 0xfbfffe6383fffc00

def z783 : W := mkw 0xf998d63d292953a5 0x9f998d63d292953a 0x1118e6380839c382 0x01118e6380839c38

def z784 : W := mkw 0x8f66c9b2f80556e1 0x98f66c9b2f80556e 0x0f07e1f83807ffff 0x30f07e1f83807fff

def z785 : W := mkw 0xbdd5a0002d328000 0x0bdd5a0002d32800 0xbfffe0003fffc000 0xfbfffe0003fffc00

def z786 : W := mkw 0x3b001d682b683b04 0x13b001d682b683b0 0xff181ff83fffff8e 0xfff181ff83fffff8

def z787 : W := mkw 0xcfdecbb780000001 0x1cfdecbb78000000 0xeffff9ffc0000000 0xdeffff9ffc000000

def z788 : W := mkw 0x066c6b1cd0dccde0 0x6066c6b1cd0dccde 0x3ff8fe39f9f9df86 0x43ff8fe39f9f9df8

def z789 : W := mkw 0x0b00096803682904 0x10b0009680368290 0x7f001ff83ff83f8e 0xf7f001ff83ff83f8

def z790 : W := mkw 0xffdedfb7a9210003 0x1ffdedfb7a921000 0xffffffffc0000000 0xdffffffffc000000

def z791 : W := mkw 0x464e5fb780000001 0x1464e5fb78000000 0xffffffffc0000000 0xdffffffffc000000

def z792 : W := mkw 0x70b85635780556e1 0x970b85635780556e 0xf0f81e3ff807ffff 0xef0f81e3ff807fff

def z793 : W := mkw 0x3b001d682b683b04 0x13b001d682b683b0 0x6f001ff837f83f8e 0x56f001ff837f83f8

def z794 : W := mkw 0x30b00000780556e0 0x830b00000780556e 0xf0f81807f807ffff 0xef0f81807f807fff

def z795 : W := mkw 0x020a4bfe024869b4 0x3020a4bfe024869b 0x400007fe000023fb 0x0400007fe000023f

def z796 : W := mkw 0x046520003db78002 0x0046520003db7800 0xbfffe0003fffc000 0xfbfffe0003fffc00

def z797 : W := mkw 0xbdf5a0003db78002 0x0bdf5a0003db7800 0xffffe6003fffe38a 0xfffffe6003fffe38

def z798 : W := mkw 0xc6dedfb780000001 0x1c6dedfb78000000 0xd1ffffffc0000000 0x9d1ffffffc000000

def z799 : W := mkw 0x40b80205500544e0 0x840b80205500544e 0xf0f81e07f807ffff 0xef0f81e07f807fff

def z800 : W := mkw 0xcfdecbb780000001 0x1cfdecbb78000000 0xdfffe7ffc0000000 0x9dfffe7ffc000000

def z801 : W := mkw 0xffdedfb7800040a1 0x1ffdedfb7800040a 0xffffffffc00023fb 0xdffffffffc00023f

def z802 : W := mkw 0xfdded69700000000 0x0fdded6970000000 0xffffffffc0000000 0xdffffffffc000000

def z803 : W := mkw 0x000b62de061ae1b0 0x2000b62de061ae1b 0x911fe7fe0e3fc3f3 0x1911fe7fe0e3fc3f

def z804 : W := mkw 0xbdf4800039250000 0x0bdf480003925000 0xbfffe0003fffc000 0xfbfffe0003fffc00

def z805 : W := mkw 0x066729c2d6d7ac52 0x4066729c2d6d7ac5 0xeee719c7f7c7fc7d 0xfeee719c7f7c7fc7

def z806 : W := mkw 0xffdedfb7a80152a1 0x9ffdedfb7a80152a 0xffffffffc807e3fb 0xfffffffffc807e3f

def z807 : W := mkw 0x32001d482a483b00 0x032001d482a483b0 0x7f001ff83ff83f8e 0xf7f001ff83ff83f8

def z808 : W := mkw 0xfdf5b4213db78003 0x1fdf5b4213db7800 0xbfffe0003fffc000 0xfbfffe0003fffc00

def z809 : W := mkw 0xffdedfb7800040a1 0x1ffdedfb7800040a 0xffffffffc801c382 0xdffffffffc801c38

def z810 : W := mkw 0x002120487fbff7f2 0xa002120487fbff7f 0x000000003fffffff 0x2000000003ffffff

def z811 : W := mkw 0x022209c2d2442c50 0x4022209c2d2442c5 0xeee019c7f7c63c7d 0xfeee019c7f7c63c7

def z812 : W := mkw 0x066609c2d2442c40 0x0066609c2d2442c4 0xeee719c7f7c63c7d 0xfeee719c7f7c63c7

def z813 : W := mkw 0xffdedfb780000001 0x1ffdedfb78000000 0xd1ffffffc0000000 0x0d1ffffffc000000

def z814 : W := mkw 0x06670982d4860440 0x006670982d486044 0xeee719c7f7c63c7d 0xfeee719c7f7c63c7

def z815 : W := mkw 0x0b0009682b683b04 0x10b0009682b683b0 0x5f0007f83ff83f8e 0xb5f0007f83ff83f8

def z816 : W := mkw 0x8f47e9fa86daa911 0x78f47e9fa86daa91 0x0f07e1f807f80000 0x10f07e1f807f8000

def z817 : W := mkw 0xffdedfb7a8001201 0x1ffdedfb7a800120 0xfffffffff0001c04 0xdfffffffff0001c0

def z818 : W := mkw 0x420a5fdfc2487ff0 0xe420a5fdfc2487ff 0x40001fffc0003fff 0x040001fffc0003ff

def z819 : W := mkw 0x70b81605780556e0 0x870b81605780556e 0xf1f81e07fe3fffff 0xff1f81e07fe3ffff

def z820 : W := mkw 0x420a5fff82487bb5 0x3420a5fff82487bb 0x40001fffc0003fff 0x040001fffc0003ff

def z821 : W := mkw 0x002a4296780556e0 0x8002a4296780556e 0xd11fe7fe3807ffff 0xbd11fe7fe3807fff

def z822 : W := mkw 0x02001d682b683b04 0x102001d682b683b0 0x6e001ff83ff83f8e 0xf6e001ff83ff83f8

def z823 : W := mkw 0xf998f61d2939d3a2 0xaf998f61d2939d3a 0x1118e6380839c382 0x01118e6380839c38

def z824 : W := mkw 0x000b62de061ae1b0 0x2000b62de061ae1b 0xf1ffffffce3fe3fb 0xff1ffffffce3fe3f

def z825 : W := mkw 0x000b62de06dae9b0 0x6000b62de06dae9b 0xd11fe7fe0fffe3fb 0xbd11fe7fe0fffe3f

def z826 : W := mkw 0x3b001d682b683b04 0x13b001d682b683b0 0xff1ffff83ff83f8e 0xfff1ffff83ff83f8

def z827 : W := mkw 0xffdedfb7a8001201 0x1ffdedfb7a800120 0xffffffffc8000382 0xdffffffffc800038

def z828 : W := mkw 0x0646499280000000 0x0064649928000000 0xefe7f9ffc0000000 0xdefe7f9ffc000000

def z829 : W := mkw 0x000b62de061ae1b0 0x2000b62de061ae1b 0xd11fe7fe083fe3fb 0x0d11fe7fe083fe3f

def z830 : W := mkw 0xffdedfb7a9201205 0x1ffdedfb7a920120 0xffffffffc0000000 0xdffffffffc000000

def z831 : W := mkw 0x0021204856dead50 0x60021204856dead5 0x0000000037fe3c7d 0x20000000037fe3c7

def z832 : W := mkw 0x0b001d6803683b04 0x10b001d6803683b0 0x6f001ff837f83f8e 0xf6f001ff837f83f8

def z833 : W := mkw 0x70b81605792556e0 0x870b81605792556e 0xf0f81e07ffffffff 0xef0f81e07fffffff

def z834 : W := mkw 0xfff49d21f9a51643 0x9fff49d21f9a5164 0x2ee01801f1c01c04 0x42ee01801f1c01c0

def z835 : W := mkw 0x3b001d682b683b04 0x13b001d682b683b0 0x3f001ff83ff81f86 0x53f001ff83ff81f8

def z836 : W := mkw 0x8f47a9ea87faa916 0x58f47a9ea87faa91 0x0f07e1f807f80000 0x10f07e1f807f8000

def z837 : W := mkw 0x30281604780456e0 0x030281604780456e 0xf0f81e07f807ffff 0xef0f81e07f807fff

def z838 : W := mkw 0x066709cad6ce2d50 0x4066709cad6ce2d5 0xefe719fff7fe3c7d 0xfefe719fff7fe3c7

def z839 : W := mkw 0xffdedfb7800040b1 0x3ffdedfb7800040b 0xffffffffc0000071 0xdffffffffc000007

def z840 : W := mkw 0x70b81605780556e0 0x870b81605780556e 0xfef81e07ffc7ffff 0xffef81e07ffc7fff

def z841 : W := mkw 0xfb909d692b683b05 0x1fb909d692b683b0 0x7f001ff83ff83f8e 0xf7f001ff83ff83f8

def z842 : W := mkw 0xb991a0002d338002 0x0b991a0002d33800 0xbf1fe0003fffc000 0xfbf1fe0003fffc00

def z843 : W := mkw 0x066709c2d6c62c50 0x4066709c2d6c62c5 0xeee719c7f1c63c7d 0x4eee719c7f1c63c7

def z844 : W := mkw 0xffd6ddb380000001 0x1ffd6ddb38000000 0xbffff9f9c0000000 0xdbffff9f9c000000

def z845 : W := mkw 0xf6dedfb780000001 0x1f6dedfb78000000 0xf0ffffffc0000000 0xcf0ffffffc000000

def z846 : W := mkw 0x3b001d6802482900 0x13b001d680248290 0x7f001ff83ff83f8e 0xf7f001ff83ff83f8

def z847 : W := mkw 0x064729ca86daa910 0x6064729ca86daa91 0x0e0701c007f80000 0x10e0701c007f8000

def z848 : W := mkw 0x000b62de065ae9b0 0x2000b62de065ae9b 0xd11fe7fe3fffffff 0xbd11fe7fe3ffffff

def z849 : W := mkw 0xfff49d21f9651e45 0x9fff49d21f9651e4 0x2ee01801f1c01c04 0x42ee01801f1c01c0

def z850 : W := mkw 0x84f5a00014978002 0x084f5a0001497800 0xbfffe0003fffc000 0xfbfffe0003fffc00

def z851 : W := mkw 0x30b0140078051640 0x030b014007805164 0xf0f81e07f807ffff 0xef0f81e07f807fff

def z852 : W := mkw 0x8667a9c2d6d6ac52 0x48667a9c2d6d6ac5 0xeee7f9c7f7c63c7d 0xfeee7f9c7f7c63c7

def z853 : W := mkw 0x79981605292152a0 0x879981605292152a 0x111806000839c382 0x0111806000839c38

def z854 : W := mkw 0x8f47e9da87faa912 0x68f47e9da87faa91 0x0f07e1f807f80000 0x10f07e1f807f8000

def z855 : W := mkw 0x066709c2d6c62c50 0x4066709c2d6c62c5 0xfffff9c7f7c63c7d 0xffffff9c7f7c63c7

def z856 : W := mkw 0xfff49d2179e51e46 0x9fff49d2179e51e4 0x2ee01801f1c01c04 0x42ee01801f1c01c0

def z857 : W := mkw 0xcfd6c9b380000001 0x1cfd6c9b38000000 0x0fe7e1f9c0000000 0x10fe7e1f9c000000

def z858 : W := mkw 0xbdd5a0002db38002 0x0bdd5a0002db3800 0x9f1fe0000fffc000 0xb9f1fe0000fffc00

def z859 : W := mkw 0x8dd5a00005b38002 0x08dd5a00005b3800 0x0f1fe00007f9c000 0x10f1fe00007f9c00

def z860 : W := mkw 0xffdedfb7a80152a1 0x9ffdedfb7a80152a 0xfffffffff801ff8e 0xffffffffff801ff8

def z861 : W := mkw 0x70b81605500556e0 0x870b81605500556e 0xf0f81e07c007ffff 0xcf0f81e07c007fff

def z862 : W := mkw 0x00012048061ae1b0 0x200012048061ae1b 0xd11fe7f80e3fe3fb 0xbd11fe7f80e3fe3f

def z863 : W := mkw 0x79b81625792556e4 0x979b81625792556e 0xf0f81e07f807ffff 0xef0f81e07f807fff

def z864 : W := mkw 0x0901200005328000 0x0090120000532800 0x9f1fe0000fffc000 0xb9f1fe0000fffc00

def z865 : W := mkw 0x44ff6297d497c4f0 0xe44ff6297d497c4f 0x80ffe007c007c071 0x080ffe007c007c07

def z866 : W := mkw 0x76de5f9780000000 0x076de5f978000000 0xffffffffc0000000 0xdffffffffc000000

def z867 : W := mkw 0xfdf5b4013db78002 0x0fdf5b4013db7800 0xbffff801ffffc000 0xfbffff801ffffc00

def z868 : W := mkw 0xffdedfb781200001 0x1ffdedfb78120000 0xffffffffc7f80000 0xdffffffffc7f8000

def z869 : W := mkw 0x020a4bde824869b0 0x6020a4bde824869b 0x400007fe000023fb 0x0400007fe000023f

def z870 : W := mkw 0x06650900d4c60c40 0x406650900d4c60c4 0xeee71807f7c63c7d 0xfeee71807f7c63c7

def z871 : W := mkw 0x02001d6802483b04 0x102001d6802483b0 0x7f001ff83ff83f8e 0xf7f001ff83ff83f8

def z872 : W := mkw 0x000b629e041ac1b0 0x2000b629e041ac1b 0xd11fe7fe083fc3f3 0x9d11fe7fe083fc3f

def z873 : W := mkw 0x79b81605780556e0 0x879b81605780556e 0xfff81e07f807ffff 0xffff81e07f807fff

def z874 : W := mkw 0x3d6520003db68000 0x03d6520003db6800 0xbfffe0003fffc000 0xfbfffe0003fffc00

def z875 : W := mkw 0x066729cad6dead50 0x4066729cad6dead5 0xffffffffffffffff 0xffffffffffffffff

def z876 : W := mkw 0xffdedfb7a9200001 0x1ffdedfb7a920000 0xffffffffc8380000 0xdffffffffc838000

def z877 : W := mkw 0x06640900d0c40c40 0x406640900d0c40c4 0x6ee01807f1c03c7d 0x46ee01807f1c03c7

def z878 : W := mkw 0xbdf5b4003db79202 0x0bdf5b4003db7920 0xbfffe6003fffc382 0xfbfffe6003fffc38

def z879 : W := mkw 0xbdf5a000fdb78442 0x4bdf5a000fdb7844 0xbfffe001ffffc000 0xfbfffe001ffffc00

def z880 : W := mkw 0x066709c2d6c62c50 0x4066709c2d6c62c5 0xfee71fc7ffc63fff 0xffee71fc7ffc63ff

def z881 : W := mkw 0x79b81605792556e0 0x879b81605792556e 0xfef81e07f9c7ffff 0xefef81e07f9c7fff

def z882 : W := mkw 0x064609c2c2402c50 0x4064609c2c2402c5 0xeee719c7f7c03c7d 0xfeee719c7f7c03c7

def z883 : W := mkw 0x00280204780556e0 0x800280204780556e 0xf0f81e07f807ffff 0xef0f81e07f807fff

def z884 : W := mkw 0x70981605400056e0 0x870981605400056e 0xf0f81e07c807ffff 0xef0f81e07c807fff

def z885 : W := mkw 0xffdedfb7a8010001 0x1ffdedfb7a801000 0xffffffffc801c000 0xdffffffffc801c00

def z886 : W := mkw 0x0665094056c62c40 0x00665094056c62c4 0xeee719c7f7c63c7d 0xfeee719c7f7c63c7

def z887 : W := mkw 0x0221094056c62c50 0x40221094056c62c5 0xeee019c7f7c63c7d 0xfeee019c7f7c63c7

def z888 : W := mkw 0x0020000050040440 0x0002000005004044 0xeee01807f7c63c7d 0xfeee01807f7c63c7

def z889 : W := mkw 0x7b901d692b683b04 0x17b901d692b683b0 0x7fe01ff9fff83f8e 0xf7fe01ff9fff83f8

def z890 : W := mkw 0xf998b62d2939d3a6 0x9f998b62d2939d3a 0x1118e6380839c382 0x01118e6380839c38

def z891 : W := mkw 0xf9b89605780556e0 0x8f9b89605780556e 0xf1f8fe07f807ffff 0xef1f8fe07f807fff

def z892 : W := mkw 0x30b80204780544e0 0x030b80204780544e 0xf0f81e07f807ffff 0xef0f81e07f807fff

def z893 : W := mkw 0x066709c2d6c62c50 0x4066709c2d6c62c5 0xffe719c7fffe3c7d 0xfffe719c7fffe3c7

def z894 : W := mkw 0xbdf5a0007db78442 0x0bdf5a0007db7844 0xbffff801ffffdc04 0xfbffff801ffffdc0

def z895 : W := mkw 0x066729c2d6d6ac50 0x4066729c2d6d6ac5 0xeefff9c7f7c7fc7d 0xfeefff9c7f7c7fc7

def z896 : W := mkw 0x79b81625780556e0 0x979b81625780556e 0xf1f81e3ff807ffff 0xef1f81e3ff807fff

def z897 : W := mkw 0xfdf5b4013db79202 0x8fdf5b4013db7920 0xbfffe0003fffc000 0xfbfffe0003fffc00

def z898 : W := mkw 0xbdf5a0003db78002 0x0bdf5a0003db7800 0xfffff807ffffc000 0xffffff807ffffc00

def z899 : W := mkw 0x002120487fffffe6 0x8002120487fffffe 0x000000003fffffff 0x2000000003ffffff

def z900 : W := mkw 0x40b81605780556e0 0x840b81605780556e 0xc0f81e07f807ffff 0x2c0f81e07f807fff

def z901 : W := mkw 0xbb909d682b683b04 0x1bb909d682b683b0 0x7f18fff83ff83f8e 0xf7f18fff83ff83f8

def z902 : W := mkw 0x066769dad6dead50 0x6066769dad6dead5 0xffe7fffffffe3fff 0xfffe7fffffffe3ff

def z903 : W := mkw 0x066609c2d2c42c50 0x4066609c2d2c42c5 0xeee719c7f1c03c7d 0xdeee719c7f1c03c7

def z904 : W := mkw 0x40b81605500556e0 0x840b81605500556e 0xd0f81e07c807ffff 0xad0f81e07c807fff

def z905 : W := mkw 0xffdedfb780000001 0x1ffdedfb78000000 0xfffffffff7c00000 0xffffffffff7c0000

def z906 : W := mkw 0xbdd5a0002db38002 0x0bdd5a0002db3800 0x3f1fe0003ff9c000 0xf3f1fe0003ff9c00

def z907 : W := mkw 0x00212048561ee5f0 0x200212048561ee5f 0x000000003e3fffff 0x2000000003e3ffff

def z908 : W := mkw 0xbdf5a00014968000 0x0bdf5a0001496800 0xbfffe0003fffc000 0xfbfffe0003fffc00

def z909 : W := mkw 0xbdf5a0003db78002 0x0bdf5a0003db7800 0xffffe7f83fffc000 0xfffffe7f83fffc00

def z910 : W := mkw 0x390000482b683b04 0x0390000482b683b0 0x7f0007f83ff83f8e 0xf7f0007f83ff83f8

def z911 : W := mkw 0xbdf5b4003db78002 0x0bdf5b4003db7800 0xfffffe003fffc000 0xffffffe003fffc00

def z912 : W := mkw 0xffdedfb7a80052a1 0x1ffdedfb7a80052a 0xfffffffff807ffff 0xffffffffff807fff

def z913 : W := mkw 0x7b9a5fb700000000 0x17b9a5fb70000000 0xffffffffc0000000 0xdffffffffc000000

def z914 : W := mkw 0xffd49d2180000001 0x1ffd49d218000000 0xfffffff9c0000000 0xdfffffff9c000000

def z915 : W := mkw 0x400b62df861ae1b1 0x2400b62df861ae1b 0xd11fe7ffce3fe3fb 0xbd11fe7ffce3fe3f

def z916 : W := mkw 0x3b001d2029201200 0x13b001d202920120 0x7f001ff83ff83f8e 0xf7f001ff83ff83f8

def z917 : W := mkw 0xf998f63d2938d3a5 0x3f998f63d2938d3a 0x1118e6380839c382 0x01118e6380839c38

def z918 : W := mkw 0xbdd5a0002db38002 0x0bdd5a0002db3800 0xbfffe0000ff9c000 0xdbfffe0000ff9c00

def z919 : W := mkw 0x066769d2d6d6ac50 0x6066769d2d6d6ac5 0xeee7f9c7f7c63c7d 0xfeee7f9c7f7c63c7

def z920 : W := mkw 0x066709c2d6c62c50 0x4066709c2d6c62c5 0x6ee719c7f7c03c7d 0x56ee719c7f7c03c7

def z921 : W := mkw 0x729a5fb780000001 0x1729a5fb78000000 0xf1ffffffc0000000 0xdf1ffffffc000000

def z922 : W := mkw 0x3b901d682b683b04 0x13b901d682b683b0 0xfff81ff83ff83f8e 0xffff81ff83ff83f8

def z923 : W := mkw 0xc4ffe297d496c4f1 0x6c4ffe297d496c4f 0x80ffe007c007c071 0x080ffe007c007c07

def z924 : W := mkw 0xffd6ddb380000001 0x1ffd6ddb38000000 0xefe7f9ffc0000000 0xdefe7f9ffc000000

def z925 : W := mkw 0xffdedfb781a00003 0x1ffdedfb781a0000 0xffffffffc1c00000 0xdffffffffc1c0000

def z926 : W := mkw 0x066709c2d6c62c50 0x4066709c2d6c62c5 0xaee719c7f7c61c75 0x5aee719c7f7c61c7

def z927 : W := mkw 0xbdf5a0007db79642 0x8bdf5a0007db7964 0xbfffe0003fffdc04 0xfbfffe0003fffdc0

def z928 : W := mkw 0x70b81605780556e0 0x870b81605780556e 0xd0f81e07c807ffff 0x0d0f81e07c807fff

def z929 : W := mkw 0x066729c2d6d6ac50 0x4066729c2d6d6ac5 0xeee719c7fffffc7d 0xfeee719c7fffffc7

def z930 : W := mkw 0xc6dedfb780000001 0x1c6dedfb78000000 0xeeffffffc0000000 0xdeeffffffc000000

def z931 : W := mkw 0x3b001d682b683b04 0x13b001d682b683b0 0xffe01ffffff83f8e 0xfffe01ffffff83f8

def z932 : W := mkw 0xbdf5a0003db78002 0x0bdf5a0003db7800 0x1f1fe0003fffc000 0x31f1fe0003fffc00

def z933 : W := mkw 0x000b62de061ae1b0 0x2000b62de061ae1b 0xf11ffffe3e3fffff 0xff11ffffe3e3ffff

def z934 : W := mkw 0x3f4e5fb680000000 0x13f4e5fb68000000 0xffffffffc0000000 0xdffffffffc000000

def z935 : W := mkw 0xffdedfb7a9601a05 0x1ffdedfb7a9601a0 0xfffffffff9c03f8e 0xffffffffff9c03f8

def z936 : W := mkw 0x8f46c9b280000001 0x18f46c9b28000000 0x8fe7e1ffc0000000 0x18fe7e1ffc000000

def z937 : W := mkw 0x06670982d4c60c50 0x406670982d4c60c5 0xeee719c7f1c61c75 0xdeee719c7f1c61c7

def z938 : W := mkw 0xbdf5a0003db78002 0x0bdf5a0003db7800 0xfffff8003ffffc0c 0xffffff8003ffffc0

def z939 : W := mkw 0xbfd69da280000000 0x1bfd69da28000000 0xffffffffc0000000 0xdffffffffc000000

def z940 : W := mkw 0x020a5ffec2487ff4 0x7020a5ffec2487ff 0x40001fffc0003fff 0x040001fffc0003ff

def z941 : W := mkw 0x8d65a00015b68002 0x08d65a00015b6800 0xbfffe0003fffc000 0xfbfffe0003fffc00

def z942 : W := mkw 0xffdedfb780000001 0x1ffdedfb78000000 0xeeffffffc0000000 0x4eeffffffc000000

def z943 : W := mkw 0xffdedfb7a9200001 0x1ffdedfb7a920000 0xfffffffff1c00000 0xdfffffffff1c0000

def z944 : W := mkw 0xffdc9f2500000000 0x1ffdc9f250000000 0xffffffffc0000000 0xdffffffffc000000

def z945 : W := mkw 0x420a5fffc2487fe5 0x9420a5fffc2487fe 0x40001fffc0003fff 0x040001fffc0003ff

def z946 : W := mkw 0x70b01401780556e0 0x870b01401780556e 0xe0e01807f807ffff 0xee0e01807f807fff

def z947 : W := mkw 0xbdf5a0003db78002 0x0bdf5a0003db7800 0x9fffe0000fffc000 0x19fffe0000fffc00

def z948 : W := mkw 0x3b001d682b683b04 0x13b001d682b683b0 0x1f0007f83ff83f8e 0x31f0007f83ff83f8

def z949 : W := mkw 0xbfd6c9b280000001 0x1bfd6c9b28000000 0xfffff9ffc0000000 0xdfffff9ffc000000

def z950 : W := mkw 0x066709c2d6c62c50 0x4066709c2d6c62c5 0xaee71807f7c63c7d 0x6aee71807f7c63c7

def z951 : W := mkw 0x79981625292152a4 0x979981625292152a 0x101806000801c382 0x0101806000801c38

def z952 : W := mkw 0x8d65a0003db78002 0x08d65a0003db7800 0x9f1fe0003fffc000 0xb9f1fe0003fffc00

def z953 : W := mkw 0xffdedfb7800052a1 0x9ffdedfb7800052a 0xffffffffc0000382 0xdffffffffc000038

def z954 : W := mkw 0x39b120003d378000 0x039b120003d37800 0xbfffe0003fffc000 0xfbfffe0003fffc00

def z955 : W := mkw 0xf9989605292152a2 0x8f9989605292152a 0x101806000801c382 0x0101806000801c38

def z956 : W := mkw 0x70b85615780556e0 0x870b85615780556e 0xf1f8fe3ff807ffff 0xef1f8fe3ff807fff

def z957 : W := mkw 0x40b80205780556e0 0x840b80205780556e 0xe0f81807f807ffff 0xee0f81807f807fff

def z958 : W := mkw 0xbb909d682b693b06 0x1bb909d682b693b0 0x7f001ff83ff83f8e 0xf7f001ff83ff83f8

def z959 : W := mkw 0x06670982d4c60c50 0x406670982d4c60c5 0xeee71807f1c63c7d 0xeeee71807f1c63c7

def z960 : W := mkw 0x002120487f7ffff4 0xa002120487f7ffff 0x000000003fffffff 0x2000000003ffffff

def z961 : W := mkw 0xf4ded69780000001 0x0f4ded6978000000 0xf1ffffffc0000000 0xdf1ffffffc000000

def z962 : W := mkw 0x000b62de061ae1b0 0x2000b62de061ae1b 0x111fe7f80e3fe3fb 0x3111fe7f80e3fe3f

def z963 : W := mkw 0x00212048561fe5f0 0xa00212048561fe5f 0x000000000e3fe3fb 0x2000000000e3fe3f

def z964 : W := mkw 0xffdedfb780000001 0x1ffdedfb78000000 0xaffff9ffc0000000 0x5affff9ffc000000

def z965 : W := mkw 0xfddec29780000001 0x0fddec2978000000 0xffffe7ffc0000000 0xdffffe7ffc000000

def z966 : W := mkw 0x7b001d69ab683b05 0x17b001d69ab683b0 0x7f001ff9fff83f8e 0xf7f001ff9fff83f8

def z967 : W := mkw 0x020a4bde024869b0 0x2020a4bde024869b 0x40001ffe00003fff 0x040001ffe00003ff

def z968 : W := mkw 0xffdedfb780401a05 0x1ffdedfb780401a0 0xffffffffc0001c04 0xdffffffffc0001c0

def z969 : W := mkw 0xbf46ddb280000001 0x1bf46ddb28000000 0xffe7ffffc0000000 0xdffe7ffffc000000

def z970 : W := mkw 0x04670082d4860450 0x404670082d486045 0xeee71807f7c63c7d 0xfeee71807f7c63c7

def z971 : W := mkw 0x0b001d682b683b04 0x10b001d682b683b0 0x4f001ff83ff83f8e 0x34f001ff83ff83f8

def z972 : W := mkw 0x066709cad6ce2d50 0x4066709cad6ce2d5 0xeee719c7fffe3fff 0xfeee719c7fffe3ff

def z973 : W := mkw 0xc4dec29780000001 0x0c4dec2978000000 0xc0ffe7ffc0000000 0x0c0ffe7ffc000000

def z974 : W := mkw 0xc4ffe2975497c4f2 0xac4ffe2975497c4f 0x80ffe007c007c071 0x080ffe007c007c07

def z975 : W := mkw 0xffdedfb780000001 0x1ffdedfb78000000 0x9fffe7ffc0000000 0x19fffe7ffc000000

def z976 : W := mkw 0x044e429680000000 0x0044e42968000000 0xd1ffe7ffc0000000 0x9d1ffe7ffc000000

def z977 : W := mkw 0x8df5a0003db78002 0x08df5a0003db7800 0x8fffe0003fffc000 0x38fffe0003fffc00

def z978 : W := mkw 0x002120487edffff0 0xe002120487edffff 0x000000003fffffff 0x2000000003ffffff

def z979 : W := mkw 0xffd6ddb380000001 0x1ffd6ddb38000000 0x7fe7fff9c0000000 0xd7fe7fff9c000000

def z980 : W := mkw 0x066609c2d2c42c50 0x4066609c2d2c42c5 0xeee019c7f1c63c7d 0xeeee019c7f1c63c7

def z981 : W := mkw 0xbdf5b4203db79206 0x1bdf5b4203db7920 0xbfffe0003fffc000 0xfbfffe0003fffc00

def z982 : W := mkw 0xbdf5a0003db78002 0x0bdf5a0003db7800 0xafffe00037ffc000 0x5afffe00037ffc00

def z983 : W := mkw 0x066709cad6ce2d50 0x4066709cad6ce2d5 0xeee71ffff7c63fff 0xfeee71ffff7c63ff

def z984 : W := mkw 0x022309c256462c50 0x0022309c256462c5 0xeee719c7f7c63c7d 0xfeee719c7f7c63c7

def z985 : W := mkw 0xcf4edfb780000001 0x1cf4edfb78000000 0xefe7ffffc0000000 0xdefe7ffffc000000

def z986 : W := mkw 0xffdedfb780001201 0x1ffdedfb78000120 0xffffffffc0003f8e 0xdffffffffc0003f8

def z987 : W := mkw 0x70b8160579a556e2 0x870b8160579a556e 0xf0f81e07f9c7ffff 0xef0f81e07f9c7fff

def z988 : W := mkw 0x420a5fffc2486df1 0x7420a5fffc2486df 0x40001fffc0003fff 0x040001fffc0003ff

def z989 : W := mkw 0xbdf5b4007db79642 0x0bdf5b4007db7964 0xfffffe07ffffffff 0xffffffe07fffffff

def z990 : W := mkw 0x84ffe296d497c4f2 0x684ffe296d497c4f 0x80ffe007c007c071 0x080ffe007c007c07

def z991 : W := mkw 0x046700c256862450 0x0046700c25686245 0xeee719c7f7c63c7d 0xfeee719c7f7c63c7

def z992 : W := mkw 0xc4dec29780000001 0x0c4dec2978000000 0x81ffe1ffc0000000 0x181ffe1ffc000000

def z993 : W := mkw 0x40b81605500556e0 0x840b81605500556e 0xe0f81e07f007ffff 0xee0f81e07f007fff

def z994 : W := mkw 0x84f5a0003db78002 0x084f5a0003db7800 0xaeffe0003fffc000 0xfaeffe0003fffc00

def z995 : W := mkw 0x7b901d692b693b04 0x97b901d692b693b0 0x7f001ff83ff83f8e 0xf7f001ff83ff83f8

def z996 : W := mkw 0xffdedfb780000001 0x1ffdedfb78000000 0xffffffffce380000 0xfffffffffce38000

def z997 : W := mkw 0x002120487ffefff4 0x6002120487ffefff 0x000000003fffffff 0x2000000003ffffff

def z998 : W := mkw 0x40281605500456e0 0x840281605500456e 0xf0f81e07f807ffff 0xef0f81e07f807fff

def z999 : W := mkw 0x00212048569ee5f0 0x600212048569ee5f 0x000000000e3fe3fb 0x2000000000e3fe3f

def z1000 : W := mkw 0x70b81605780556e0 0x870b81605780556e 0xf1f81ffff807ffff 0xff1f81ffff807fff

def z1001 : W := mkw 0x066709c2d6c62c50 0x4066709c2d6c62c5 0x6ee019c7f7c63c7d 0x66ee019c7f7c63c7

def z1002 : W := mkw 0x390014482b283300 0x0390014482b28330 0x7f001ff83ff83f8e 0xf7f001ff83ff83f8

def z1003 : W := mkw 0x3b0009482b682900 0x03b0009482b68290 0x7f001ff83ff83f8e 0xf7f001ff83ff83f8

def z1004 : W := mkw 0x066749d2d6c62c50 0x4066749d2d6c62c5 0xefe7f9fff7c63c7d 0xfefe7f9fff7c63c7

def z1005 : W := mkw 0xbdd5a00005b28002 0x0bdd5a00005b2800 0xbfffe0000fffc000 0xfbfffe0000fffc00

def z1006 : W := mkw 0x00200000500444e0 0x000200000500444e 0xe0e01807f807ffff 0xee0e01807f807fff

def z1007 : W := mkw 0xbff49d20f9e51e46 0x5bff49d20f9e51e4 0x2ee01801f1c01c04 0x42ee01801f1c01c0

def z1008 : W := mkw 0x0f4769fa87faa914 0x70f4769fa87faa91 0x0f07e1f807f80000 0x10f07e1f807f8000

def z1009 : W := mkw 0xbdf5a0003db78002 0x0bdf5a0003db7800 0x3fffe0003ff9c000 0x53fffe0003ff9c00

def z1010 : W := mkw 0xbfdecb9680000000 0x0bfdecb968000000 0xffffffffc0000000 0xdffffffffc000000

def z1011 : W := mkw 0x70b81605780556e0 0x870b81605780556e 0xa0f81807f807ffff 0x6a0f81807f807fff

def z1012 : W := mkw 0xffdedfb7800140a1 0x9ffdedfb7800140a 0xffffffffc001c000 0xdffffffffc001c00

def z1013 : W := mkw 0x000320ca061aa110 0x0000320ca061aa11 0xd11fe7fe0e3fe3fb 0xbd11fe7fe0e3fe3f

def z1014 : W := mkw 0xffdedfb780000001 0x1ffdedfb78000000 0x3ffffff9c0000000 0x53ffffff9c000000

def z1015 : W := mkw 0xfdf5b4017db79642 0x8fdf5b4017db7964 0xfffff807fffffc7d 0xffffff807fffffc7

def z1016 : W := mkw 0x066749dad6ce2d50 0x6066749dad6ce2d5 0xeee719fff7c63c7d 0xfeee719fff7c63c7

def z1017 : W := mkw 0x40281605780556e0 0x840281605780556e 0xe0e01e07f807ffff 0xee0e01e07f807fff

def z1018 : W := mkw 0x8667c9d2d6c62c51 0x48667c9d2d6c62c5 0xeee7f9c7f7c63c7d 0xfeee7f9c7f7c63c7

def z1019 : W := mkw 0x70b81605780556e0 0x870b81605780556e 0xe0f81e07f007ffff 0x4e0f81e07f007fff

def z1020 : W := mkw 0xffdedfb7a9601a05 0x1ffdedfb7a9601a0 0xfffffffffff81c04 0xffffffffffff81c0

def z1021 : W := mkw 0x409a429700000000 0x0409a42970000000 0xd1ffe7ffc0000000 0x9d1ffe7ffc000000

def z1022 : W := mkw 0x0445200004928000 0x0044520000492800 0x9f1fe0000fffc000 0xb9f1fe0000fffc00

def z1023 : W := mkw 0xbdd4a00029318002 0x0bdd4a0002931800 0xbfffe0003ff9c000 0xfbfffe0003ff9c00

def z1024 : W := mkw 0x79b81605792556e0 0x879b81605792556e 0xf1f81e07f83fffff 0xef1f81e07f83ffff

def z1025 : W := mkw 0x000a429600000000 0x0000a42960000000 0xf1ffffffc0000000 0xdf1ffffffc000000

def z1026 : W := mkw 0xf9b89605792556e2 0x8f9b89605792556e 0xf0f81e07f807ffff 0xef0f81e07f807fff

def z1027 : W := mkw 0xbdf5b4003db79202 0x0bdf5b4003db7920 0xbffff8003fffdc04 0xfbffff8003fffdc0

def z1028 : W := mkw 0xc6decb9780000001 0x0c6decb978000000 0xffffffffc0000000 0xdffffffffc000000

def z1029 : W := mkw 0xfdf5b4017db79642 0x8fdf5b4017db7964 0xfffffe01ffffff8e 0xffffffe01ffffff8

def z1030 : W := mkw 0xffdedfb780c00801 0x5ffdedfb780c0080 0xffffffffc1c00000 0xdffffffffc1c0000

def z1031 : W := mkw 0xbdf5a0003db78002 0x0bdf5a0003db7800 0xaeffe0003fffc000 0x6aeffe0003fffc00

def z1032 : W := mkw 0x8df5a00015b78002 0x08df5a00015b7800 0x9fffe0000fffc000 0xb9fffe0000fffc00

def z1033 : W := mkw 0x3b001d682b683b04 0x13b001d682b683b0 0x6e001ff83ff83f8e 0x66e001ff83ff83f8

def z1034 : W := mkw 0xffdedfb7a8011201 0x9ffdedfb7a801120 0xffffffffc0000000 0xdffffffffc000000

def z1035 : W := mkw 0x000b62de061ae1b0 0x2000b62de061ae1b 0xff1fe7fe3fffe3fb 0xfff1fe7fe3fffe3f

def z1036 : W := mkw 0xffdedfb7a9201201 0x1ffdedfb7a920120 0xfffffffffff83f8e 0xffffffffffff83f8

def z1037 : W := mkw 0x066709c2d6c62c50 0x4066709c2d6c62c5 0xfeff19c7ffc7fc7d 0xffeff19c7ffc7fc7

def z1038 : W := mkw 0xffdecbb780000001 0x1ffdecbb78000000 0xbfffe1ffc0000000 0xdbfffe1ffc000000

def z1039 : W := mkw 0xbdf5a00015b78002 0x0bdf5a00015b7800 0xbfffe00007ffc000 0xdbfffe00007ffc00

def z1040 : W := mkw 0xffdedfb780000001 0x1ffdedfb78000000 0xffffffffc0062079 0xfffffffffc006207

def z1041 : W := mkw 0x06640940d2c42c40 0x406640940d2c42c4 0xeee019c7f7c63c7d 0xfeee019c7f7c63c7

def z1042 : W := mkw 0x7998763d2939d3a4 0xb7998763d2939d3a 0x1118e6380839c382 0x01118e6380839c38

def z1043 : W := mkw 0xfdf5a001bdb78003 0x0fdf5a001bdb7800 0xbfffe001ffffc000 0xfbfffe001ffffc00

def z1044 : W := mkw 0x70b81605780556e0 0x870b81605780556e 0x60e01e07f807ffff 0x660e01e07f807fff

def z1045 : W := mkw 0x06640900d0c40c40 0x406640900d0c40c4 0xaee01807f1c61c75 0x4aee01807f1c61c7

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z2,z7,z4,z8,z5,z6])],[(0,[z0,z9,z2,z7,z4,z5,z6]),(0,[z10,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z11,z6]),(0,[z0,z2,z7,z4,z12,z13,z6]),(0,[z0,z2,z7,z14,z4,z5,z6])],[(0,[z0,z2,z7,z4,z5,z15,z6]),(0,[z0,z2,z7,z4,z5,z6,z16]),(0,[z0,z2,z7,z4,z17,z5,z6])],[(0,[z0,z18,z2,z7,z4,z5,z6]),(1,[z0,z2,z7,z4,z5,z19]),(0,[z0,z2,z20,z7,z4,z5,z6])],[],[(0,[z0,z2,z7,z21,z4,z5,z6]),(0,[z2,z22,z7,z23,z4,z5,z6]),(0,[z0,z2,z24,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z25,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z26])],[(0,[z0,z2,z7,z4,z27,z5,z6]),(0,[z2,z7,z28,z4,z29,z5,z6]),(0,[z0,z2,z7,z30,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z31,z6])],[(0,[z0,z2,z7,z4,z5,z6,z32]),(0,[z0,z2,z7,z4,z5,z33,z6])]],
   [[(0,[z0,z34,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z35]),(0,[z0,z2,z36,z7,z4,z5,z6])],[(0,[z0,z2,z7,z4,z37,z5,z6]),(0,[z38,z0,z2,z7,z4,z5,z6])],[(0,[z39,z0,z2,z7,z4,z5,z6]),(1,[z0,z40,z7,z4,z5,z6]),(0,[z0,z2,z7,z30,z4,z41,z5]),(0,[z0,z2,z7,z4,z5,z42,z6])],[(1,[z43,z2,z7,z29,z5,z6]),(0,[z44,z0,z2,z7,z29,z5,z6]),(0,[z0,z2,z7,z45,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z46,z6]),(0,[z47,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z48,z4,z5,z6]),(0,[z0,z2,z7,z4,z49,z5,z6])],[(0,[z0,z2,z50,z7,z4,z5,z6]),(0,[z51,z0,z2,z7,z4,z5,z6]),(0,[z52,z0,z2,z7,z4,z5,z6])],[(0,[z0,z2,z53,z7,z4,z5,z6]),(0,[z0,z54,z2,z7,z4,z5,z6])],[(0,[z55,z0,z2,z7,z4,z5,z6]),(0,[z44,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z56,z6]),(0,[z0,z2,z7,z4,z57,z5,z6])],[(0,[z58,z0,z2,z7,z4,z5,z6]),(0,[z0,z59,z2,z7,z4,z5,z6]),(0,[z0,z2,z60,z7,z4,z5,z6]),(0,[z61,z0,z2,z7,z4,z5,z6]),(0,[z0,z62,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z63,z5,z6])]],
   [[(0,[z0,z2,z7,z4,z64,z5,z6]),(0,[z0,z65,z2,z7,z4,z5,z6]),(1,[z0,z2,z7,z4,z66,z6]),(0,[z0,z67,z2,z7,z4,z5,z6]),(1,[z0,z68,z2,z7,z5,z6]),(0,[z0,z2,z7,z4,z69,z5,z6]),(0,[z0,z2,z7,z4,z70,z13,z6]),(0,[z0,z2,z71,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z72,z6])],[(0,[z73,z0,z2,z7,z4,z74,z6])],[(0,[z0,z2,z7,z4,z75,z5,z6]),(0,[z0,z2,z7,z4,z5,z76,z6]),(0,[z0,z2,z7,z77,z4,z5,z6]),(0,[z0,z2,z7,z78,z4,z5,z6]),(0,[z0,z2,z79,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z80,z5,z6])],[(0,[z0,z2,z7,z81,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z82])],[(0,[z0,z2,z7,z4,z83,z5,z6]),(0,[z0,z84,z2,z7,z4,z5,z85])],[(0,[z86,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z2,z7,z4,z5,z6]),(0,[z87,z73,z2,z7,z4,z5,z6]),(0,[z87,z0,z40,z7,z4,z5,z6]),(0,[z88,z0,z2,z7,z4,z5,z89]),(0,[z0,z90,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z91,z6]),(0,[z0,z84,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z92,z4,z5,z93]),(0,[z0,z2,z94,z7,z4,z5,z6])],[(0,[z0,z2,z7,z4,z95,z5,z6]),(0,[z96,z0,z2,z7,z4,z5,z89])],[(0,[z0,z2,z7,z4,z5,z6,z97]),(0,[z0,z98,z7,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z7,z99,z4,z5,z6]),(0,[z44,z0,z100,z7,z4,z5,z6]),(0,[z101,z0,z2,z7,z4,z5,z6]),(0,[z0,z102,z2,z7,z4,z5,z6]),(0,[z0,z103,z104,z2,z7,z5,z6]),(0,[z105,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z106]),(1,[z0,z2,z7,z4,z107,z6]),(0,[z0,z2,z7,z4,z5,z108,z6]),(0,[z0,z109,z2,z7,z4,z5,z6]),(0,[z110,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z111,z5,z112])],[(0,[z0,z2,z113,z7,z4,z5,z6]),(0,[z0,z2,z7,z114,z115,z5,z6]),(0,[z0,z2,z7,z4,z116,z5,z6]),(0,[z117,z0,z2,z7,z4,z5,z6])],[(0,[z73,z0,z118,z2,z7,z4,z6]),(0,[z0,z103,z119,z7,z4,z5,z6])],[(0,[z0,z2,z22,z7,z4,z5,z6]),(0,[z0,z2,z120,z121,z4,z5,z6]),(0,[z0,z2,z122,z7,z4,z12,z6])],[(0,[z0,z2,z7,z4,z123,z5,z6]),(0,[z88,z0,z124,z2,z7,z4,z5]),(0,[z0,z2,z125,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z126,z6]),(0,[z0,z2,z7,z4,z5,z127,z6])],[(0,[z86,z128,z2,z7,z4,z5,z6]),(0,[z0,z129,z2,z7,z4,z5,z6]),(0,[z87,z0,z54,z2,z7,z4,z6]),(0,[z88,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z115,z130,z6]),(0,[z0,z118,z2,z122,z4,z5,z6]),(0,[z0,z2,z20,z7,z4,z115,z6])],[(0,[z0,z2,z131,z7,z4,z5,z6]),(0,[z96,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z132,z5,z133]),(0,[z0,z2,z7,z134,z4,z5,z6]),(1,[z0,z2,z7,z4,z5,z135]),(0,[z0,z136,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z137,z6])],[(0,[z0,z138,z7,z4,z5,z130,z6]),(0,[z0,z139,z2,z7,z4,z5,z6]),(0,[z0,z2,z100,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z140]),(0,[z0,z2,z4,z70,z5,z12,z6]),(0,[z0,z2,z141,z7,z4,z5,z6])]],
   [[(0,[z0,z2,z7,z4,z5,z6,z142])],[(0,[z0,z2,z7,z4,z5,z143,z6]),(0,[z0,z2,z144,z7,z4,z5,z6])],[(0,[z145,z0,z2,z7,z4,z5,z6]),(0,[z2,z7,z4,z5,z89,z6,z133]),(0,[z0,z2,z7,z4,z5,z146,z6])],[(0,[z147,z0,z2,z7,z4,z5,z6]),(0,[z148,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z22,z7,z4,z5,z149]),(0,[z150,z0,z2,z7,z4,z5,z6]),(0,[z88,z0,z2,z7,z4,z5,z133]),(0,[z0,z2,z7,z151,z4,z5,z6]),(0,[z0,z2,z7,z152,z4,z5,z6]),(0,[z0,z2,z7,z115,z5,z13,z6]),(0,[z153,z0,z2,z7,z4,z5,z6])],[(0,[z0,z154,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z155,z5,z6]),(0,[z0,z156,z2,z7,z4,z5,z6])],[(0,[z157,z0,z50,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z158,z5,z6]),(1,[z0,z159,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z160])],[(0,[z0,z2,z7,z161,z4,z5,z6]),(0,[z0,z2,z162,z7,z4,z5,z6])],[(0,[z0,z2,z7,z4,z5,z163,z6]),(0,[z88,z0,z2,z7,z4,z5,z164]),(0,[z0,z7,z4,z5,z165,z6,z166]),(0,[z0,z84,z2,z7,z4,z132,z5])]],
   [[(0,[z87,z0,z118,z2,z7,z4,z6]),(0,[z96,z0,z2,z7,z4,z5,z164]),(1,[z0,z2,z7,z4,z167,z6]),(0,[z0,z2,z168,z7,z4,z5,z6])],[(0,[z0,z2,z7,z4,z5,z6,z169]),(0,[z0,z170,z2,z7,z4,z5,z6]),(0,[z0,z2,z171,z7,z4,z5,z6]),(0,[z0,z2,z7,z172,z4,z5,z6]),(0,[z0,z173,z2,z7,z4,z5,z112])],[(1,[z0,z9,z2,z7,z4,z6]),(0,[z43,z0,z2,z7,z29,z5,z6]),(1,[z0,z2,z7,z5,z174,z6]),(0,[z0,z175,z2,z7,z4,z5,z6])],[(0,[z0,z1,z138,z7,z4,z5,z6]),(0,[z0,z176,z2,z138,z4,z5,z6]),(0,[z0,z2,z177,z7,z4,z5,z6]),(0,[z0,z178,z2,z7,z4,z5,z6]),(0,[z0,z179,z2,z7,z4,z5,z6])],[(0,[z0,z180,z7,z3,z4,z5,z6]),(0,[z181,z0,z2,z7,z4,z5,z6]),(0,[z0,z84,z2,z7,z4,z5,z165]),(0,[z0,z182,z2,z7,z4,z5,z6])],[(0,[z43,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z183]),(0,[z0,z2,z7,z4,z5,z184,z6])],[(0,[z185,z0,z2,z7,z4,z5,z164])],[(0,[z186,z0,z2,z7,z4,z5,z6]),(0,[z0,z104,z187,z2,z7,z5,z6]),(0,[z0,z2,z7,z188,z4,z5,z6])]],
   [[(0,[z189,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z190,z4,z5,z6]),(0,[z44,z0,z103,z2,z7,z5,z6]),(0,[z0,z2,z7,z4,z5,z5,z6]),(0,[z0,z2,z7,z4,z191,z5,z6]),(0,[z0,z2,z121,z7,z4,z107,z6]),(0,[z0,z2,z7,z4,z115,z12,z6])],[(0,[z0,z192,z2,z7,z4,z5,z6]),(0,[z0,z1,z2,z98,z4,z5,z6]),(0,[z0,z2,z193,z7,z4,z5,z6]),(0,[z0,z2,z7,z194,z4,z5,z6])],[(0,[z195,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z196,z5,z6]),(0,[z0,z2,z7,z4,z197,z5,z6])],[(0,[z128,z0,z129,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z198]),(0,[z0,z2,z7,z4,z5,z199,z6]),(0,[z0,z2,z7,z4,z5,z200,z6])],[(0,[z201,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z4,z5,z6])],[(0,[z0,z18,z2,z138,z4,z5,z6]),(0,[z202,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z133,z85]),(0,[z0,z2,z122,z7,z203,z5,z6])],[(1,[z0,z204,z7,z4,z5,z6]),(0,[z0,z2,z7,z205,z4,z5,z6]),(0,[z44,z0,z206,z7,z4,z5,z6]),(0,[z0,z2,z207,z7,z4,z5,z6])],[(0,[z0,z2,z208,z7,z4,z5,z6]),(0,[z0,z2,z209,z7,z4,z5,z6]),(1,[z0,z119,z7,z4,z130,z6]),(0,[z0,z2,z210,z7,z4,z5,z6])]],
   [[(0,[z0,z2,z211,z7,z4,z5,z6])],[(1,[z0,z212,z7,z4,z5,z6]),(0,[z213,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z214,z5,z6])],[(0,[z0,z2,z7,z4,z215,z5,z6]),(0,[z0,z173,z2,z7,z92,z4,z6])],[(0,[z0,z216,z2,z7,z4,z5,z6]),(1,[z0,z2,z7,z4,z5,z217]),(0,[z0,z2,z7,z4,z5,z6,z218])],[(0,[z43,z2,z7,z4,z29,z5,z6]),(0,[z87,z0,z2,z122,z7,z4,z6]),(0,[z0,z2,z219,z7,z4,z5,z6]),(0,[z0,z2,z7,z220,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z221,z6])],[(0,[z222,z0,z2,z7,z4,z5,z6]),(1,[z0,z2,z7,z4,z5,z149]),(0,[z0,z2,z7,z4,z223,z5,z6])],[(0,[z0,z2,z7,z224,z4,z5,z6]),(0,[z0,z2,z7,z4,z225,z5,z6])],[(0,[z129,z2,z138,z7,z4,z5,z6]),(0,[z0,z180,z1,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z226,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z227]),(1,[z0,z1,z98,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z228,z6]),(0,[z229,z0,z2,z7,z4,z5,z6]),(0,[z0,z230,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z231,z6])]],
   [[(0,[z0,z2,z7,z4,z232,z5,z6]),(0,[z0,z2,z233,z7,z4,z5,z6]),(0,[z0,z2,z234,z7,z4,z5,z6]),(0,[z0,z2,z7,z235,z4,z5,z6])],[(0,[z236,z0,z2,z7,z4,z5,z6]),(0,[z0,z237,z2,z7,z4,z5,z6]),(0,[z0,z103,z2,z7,z30,z5,z6]),(0,[z0,z2,z238,z7,z4,z5,z6]),(1,[z0,z2,z7,z203,z5,z6]),(0,[z0,z2,z7,z239,z4,z5,z6]),(0,[z0,z2,z7,z240,z4,z5,z6])],[],[(0,[z0,z241,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z19,z6]),(0,[z0,z2,z7,z242,z5,z6,z85]),(1,[z0,z173,z2,z7,z92,z4])],[(0,[z0,z103,z138,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z243,z5,z6]),(0,[z0,z2,z244,z7,z4,z5,z6])],[(0,[z0,z2,z7,z4,z5,z245,z6]),(0,[z0,z2,z246,z7,z4,z5,z6]),(0,[z0,z2,z7,z247,z4,z5,z6]),(0,[z0,z2,z7,z248,z4,z5,z6])],[(0,[z0,z249,z2,z138,z7,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z250]),(0,[z0,z2,z7,z251,z4,z5,z6]),(0,[z0,z2,z252,z7,z4,z5,z6])],[(0,[z0,z204,z2,z7,z4,z5,z6]),(0,[z0,z2,z253,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z254]),(0,[z0,z2,z7,z4,z5,z255,z6]),(0,[z256,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z257,z7,z4,z5,z6]),(0,[z0,z2,z7,z258,z4,z5,z6])]],
   [[(1,[z0,z2,z7,z259,z4,z5]),(0,[z0,z260,z2,z7,z4,z5,z6]),(0,[z0,z261,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z262,z5,z6])],[(0,[z0,z2,z7,z263,z4,z5,z6]),(0,[z0,z2,z264,z7,z4,z5,z6]),(0,[z0,z265,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z266,z6]),(0,[z267,z0,z2,z7,z4,z5,z6])],[(0,[z0,z2,z7,z4,z268,z5,z6]),(0,[z269,z0,z2,z7,z4,z5,z6]),(1,[z128,z129,z7,z4,z5,z6]),(0,[z0,z2,z7,z270,z4,z5,z6]),(0,[z0,z271,z2,z7,z4,z5,z6]),(0,[z272,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z165,z6]),(0,[z0,z84,z7,z4,z5,z165,z6]),(0,[z273,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z274,z5,z6]),(0,[z0,z2,z7,z275,z4,z5,z6])],[(0,[z276,z0,z2,z7,z4,z5,z6]),(0,[z0,z277,z2,z7,z4,z5,z6]),(0,[z0,z2,z278,z7,z4,z5,z6])],[(0,[z0,z2,z7,z4,z5,z279,z6]),(0,[z0,z280,z2,z7,z4,z5,z6]),(0,[z0,z281,z2,z7,z4,z5,z6])],[(0,[z43,z0,z187,z2,z7,z5,z6]),(0,[z0,z2,z282,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z93])],[(0,[z0,z283,z2,z138,z7,z5,z6]),(0,[z87,z0,z2,z7,z4,z13,z6])],[(0,[z0,z2,z7,z4,z5,z284,z6]),(0,[z43,z0,z103,z2,z7,z5,z6]),(0,[z0,z2,z7,z4,z5,z285,z6]),(0,[z0,z2,z7,z4,z286,z5,z6])]],
   [[(0,[z0,z287,z2,z7,z4,z5,z6]),(0,[z288,z0,z2,z7,z4,z5,z6]),(0,[z87,z0,z119,z2,z7,z4,z6]),(0,[z96,z88,z2,z7,z4,z5,z6]),(1,[z0,z103,z7,z289,z5,z6]),(0,[z0,z2,z7,z4,z290,z5,z6])],[(0,[z0,z129,z7,z30,z4,z5,z6]),(0,[z0,z2,z7,z291,z4,z5,z6]),(0,[z0,z2,z7,z292,z4,z5,z6]),(0,[z0,z2,z7,z114,z293,z5,z6])],[(0,[z0,z2,z7,z28,z4,z5,z6]),(0,[z73,z0,z54,z2,z7,z4,z6]),(0,[z0,z2,z7,z4,z294,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z135])],[(0,[z0,z2,z7,z295,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z296]),(0,[z0,z2,z7,z4,z132,z5,z89]),(0,[z0,z103,z180,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z41,z5,z6]),(0,[z0,z2,z7,z4,z297,z5,z6]),(0,[z0,z2,z121,z7,z4,z5,z217]),(1,[z0,z118,z2,z4,z70,z6])],[(0,[z0,z2,z7,z7,z4,z5,z6]),(0,[z0,z298,z2,z7,z4,z5,z6]),(0,[z0,z2,z299,z7,z4,z5,z6]),(0,[z0,z2,z20,z7,z114,z5,z6]),(0,[z0,z2,z7,z114,z4,z13,z6]),(1,[z0,z2,z7,z242,z5,z85])],[(0,[z0,z2,z300,z7,z4,z5,z6]),(0,[z43,z0,z2,z7,z4,z5,z97]),(1,[z0,z54,z7,z4,z301,z6]),(1,[z0,z2,z122,z4,z12,z6])],[(1,[z0,z287,z2,z7,z4,z5]),(0,[z0,z2,z7,z4,z5,z6,z302])],[(0,[z303,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z304,z6]),(0,[z0,z159,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z305,z5,z6])]],
   [[(0,[z0,z2,z306,z7,z4,z5,z6]),(0,[z307,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z308,z6]),(0,[z0,z2,z7,z4,z301,z13,z6]),(0,[z0,z2,z121,z7,z293,z5,z6])],[(0,[z0,z138,z7,z30,z4,z5,z6]),(0,[z157,z0,z2,z22,z4,z5,z6]),(0,[z309,z0,z2,z7,z4,z5,z6]),(0,[z0,z68,z2,z7,z4,z5,z6])],[(0,[z0,z54,z138,z7,z4,z5,z6]),(0,[z0,z2,z310,z7,z4,z5,z6]),(0,[z0,z7,z30,z4,z301,z5,z6]),(0,[z0,z311,z2,z7,z4,z5,z6])],[(0,[z0,z2,z7,z312,z4,z5,z6]),(0,[z0,z313,z2,z7,z4,z5,z6]),(0,[z0,z2,z314,z7,z4,z5,z6]),(0,[z315,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z132,z5,z6]),(0,[z0,z173,z2,z7,z4,z111,z6])],[(0,[z316,z0,z2,z7,z4,z5,z6]),(1,[z44,z2,z7,z28,z5,z6])],[(0,[z0,z2,z317,z7,z4,z5,z6]),(0,[z0,z2,z7,z318,z4,z5,z6]),(0,[z0,z2,z7,z4,z319,z5,z6]),(0,[z0,z2,z320,z7,z4,z5,z6])],[(0,[z0,z2,z7,z4,z5,z321,z6]),(0,[z87,z0,z2,z7,z4,z46,z6]),(0,[z2,z7,z4,z74,z5,z46,z6]),(0,[z0,z2,z121,z7,z4,z5,z19]),(0,[z0,z322,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z92,z4,z6,z112])],[(0,[z0,z2,z7,z323,z4,z5,z6]),(0,[z0,z324,z2,z7,z4,z5,z6]),(0,[z0,z325,z7,z4,z293,z5,z6]),(0,[z0,z2,z7,z326,z4,z5,z6])]],
   [[(0,[z327,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z328,z4,z5,z6]),(0,[z0,z2,z7,z4,z329,z5,z6])],[(1,[z0,z176,z2,z4,z5,z6]),(0,[z0,z180,z2,z98,z4,z5,z6]),(0,[z0,z124,z2,z7,z4,z5,z166]),(1,[z0,z2,z7,z4,z330,z6]),(0,[z331,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z332,z4,z5,z6]),(0,[z0,z333,z2,z7,z4,z5,z6])],[(0,[z86,z0,z138,z7,z4,z5,z6]),(0,[z0,z2,z138,z7,z4,z5,z6]),(0,[z73,z2,z7,z4,z74,z5,z6]),(0,[z0,z334,z2,z7,z4,z5,z6]),(0,[z0,z2,z335,z7,z4,z5,z6]),(1,[z0,z2,z336,z4,z5,z93]),(0,[z0,z337,z2,z7,z4,z5,z6])],[(0,[z0,z2,z7,z4,z5,z338,z6]),(1,[z73,z2,z7,z4,z74,z6]),(0,[z0,z2,z7,z4,z5,z339,z6]),(0,[z0,z124,z2,z7,z4,z132,z5]),(0,[z0,z2,z7,z4,z5,z340,z6]),(0,[z0,z2,z7,z341,z4,z5,z6])],[(0,[z0,z187,z2,z7,z289,z5,z6])],[(0,[z0,z2,z7,z4,z342,z5,z6]),(0,[z0,z2,z7,z4,z343,z5,z6]),(0,[z0,z2,z7,z4,z132,z5,z164])],[(0,[z0,z2,z7,z4,z5,z6,z344]),(0,[z0,z2,z345,z7,z4,z5,z6]),(0,[z0,z346,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z347])],[(0,[z348,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z349,z5,z6]),(0,[z0,z2,z7,z4,z350,z5,z6]),(0,[z351,z0,z2,z7,z4,z5,z6]),(0,[z0,z352,z2,z7,z4,z5,z6]),(0,[z0,z2,z121,z7,z78,z5,z6]),(0,[z0,z353,z2,z7,z4,z5,z6]),(0,[z0,z2,z354,z7,z4,z5,z6])]],
   [[(0,[z0,z2,z22,z7,z4,z5,z355]),(0,[z0,z2,z7,z356,z4,z5,z6]),(0,[z0,z357,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z358,z4,z5,z6]),(1,[z0,z104,z2,z7,z132,z5])],[(0,[z128,z0,z2,z7,z4,z5,z6]),(0,[z359,z0,z2,z7,z4,z5,z6]),(0,[z360,z0,z2,z7,z4,z5,z6])],[(0,[z0,z2,z361,z7,z4,z5,z6]),(0,[z0,z2,z7,z362,z4,z5,z6]),(0,[z0,z2,z336,z7,z4,z5,z93])],[(0,[z0,z2,z363,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z364])],[(0,[z0,z187,z2,z7,z5,z6,z85]),(0,[z0,z2,z122,z7,z4,z5,z6])],[(1,[z0,z365,z2,z7,z4,z5]),(0,[z0,z366,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z367,z6]),(0,[z0,z2,z7,z4,z167,z5,z6]),(0,[z185,z0,z2,z336,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z368,z6])],[(0,[z0,z2,z7,z4,z115,z301,z6]),(0,[z0,z2,z369,z7,z4,z5,z6]),(0,[z0,z2,z7,z92,z4,z111,z5])],[(0,[z0,z2,z7,z4,z370,z5,z6]),(1,[z0,z50,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z371,z6]),(0,[z0,z103,z7,z4,z301,z5,z6]),(0,[z0,z68,z2,z7,z5,z165,z6]),(0,[z0,z372,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z217]),(1,[z0,z2,z121,z293,z5,z6]),(1,[z0,z7,z4,z286,z5,z6]),(0,[z0,z2,z122,z7,z4,z5,z143]),(0,[z0,z2,z7,z373,z4,z5,z6]),(0,[z0,z374,z2,z7,z4,z5,z6])]],
   [[(0,[z375,z0,z2,z7,z4,z5,z6]),(0,[z0,z7,z30,z4,z289,z5,z6]),(1,[z0,z2,z120,z78,z5,z6]),(0,[z0,z2,z122,z7,z4,z70,z6])],[(0,[z44,z0,z187,z2,z7,z5,z6]),(0,[z73,z0,z2,z122,z7,z4,z6]),(0,[z0,z2,z7,z376,z4,z5,z6]),(0,[z0,z2,z7,z5,z165,z174,z6]),(0,[z0,z2,z120,z7,z293,z5,z6]),(0,[z0,z2,z7,z4,z377,z5,z6])],[(1,[z86,z138,z7,z4,z5,z6])],[(0,[z0,z206,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z378,z4,z5,z6]),(0,[z0,z2,z7,z379,z4,z5,z6])],[(0,[z0,z2,z7,z4,z5,z380,z6]),(0,[z381,z0,z2,z7,z4,z5,z6]),(0,[z382,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z92,z4,z5,z6])],[],[(1,[z87,z2,z7,z4,z46,z6]),(0,[z0,z2,z7,z3,z4,z5,z6]),(0,[z0,z2,z7,z383,z4,z5,z6])],[(0,[z0,z2,z7,z384,z4,z5,z6]),(0,[z157,z0,z2,z23,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z385]),(0,[z0,z386,z2,z7,z4,z5,z6])]],
   [[(1,[z0,z2,z7,z4,z5,z6]),(0,[z387,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z388,z4,z5,z6]),(0,[z0,z2,z389,z7,z4,z5,z6]),(0,[z0,z325,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z390,z5,z6])],[(0,[z0,z2,z7,z4,z5,z6,z166]),(0,[z0,z2,z121,z7,z4,z330,z6]),(0,[z0,z2,z7,z4,z5,z391,z6])],[(0,[z0,z249,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z392,z5,z6]),(0,[z0,z2,z393,z7,z4,z5,z6])],[(0,[z394,z0,z2,z7,z4,z5,z6]),(0,[z288,z0,z2,z22,z4,z5,z6]),(0,[z395,z0,z2,z7,z4,z5,z6]),(0,[z0,z119,z2,z7,z4,z130,z6]),(0,[z0,z2,z396,z7,z4,z5,z6]),(1,[z0,z2,z7,z4,z5,z143]),(0,[z185,z0,z2,z4,z5,z164,z6]),(0,[z0,z2,z7,z4,z5,z6,z397])],[(0,[z88,z0,z84,z2,z7,z4,z5]),(1,[z0,z2,z7,z4,z41,z5])],[(0,[z398,z0,z2,z7,z4,z5,z6]),(0,[z43,z0,z2,z7,z4,z5,z399]),(0,[z0,z2,z7,z4,z400,z5,z6]),(0,[z96,z0,z84,z2,z7,z4,z5]),(0,[z0,z2,z7,z4,z401,z5,z6]),(0,[z0,z7,z4,z5,z221,z13,z6])],[(0,[z0,z129,z7,z3,z4,z5,z6]),(0,[z157,z0,z1,z2,z4,z5,z6]),(0,[z0,z2,z122,z7,z4,z5,z402]),(0,[z0,z403,z2,z7,z4,z5,z6]),(0,[z0,z404,z2,z7,z4,z5,z6])],[(0,[z0,z2,z405,z7,z4,z5,z6]),(0,[z0,z406,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z407,z6]),(0,[z0,z2,z7,z203,z4,z5,z6])]],
   [[(0,[z0,z2,z7,z4,z5,z355,z6]),(0,[z0,z2,z7,z4,z5,z399,z6]),(0,[z0,z2,z7,z408,z4,z5,z6]),(0,[z0,z2,z7,z4,z409,z5,z6]),(0,[z0,z2,z120,z7,z78,z5,z6])],[(0,[z44,z2,z7,z28,z4,z5,z6]),(0,[z0,z2,z7,z4,z115,z5,z6])],[(0,[z0,z283,z2,z7,z4,z5,z6]),(1,[z0,z2,z7,z4,z5,z355]),(1,[z0,z100,z7,z4,z5,z6]),(0,[z185,z0,z2,z7,z4,z5,z93])],[(0,[z0,z2,z7,z4,z5,z6,z410]),(0,[z87,z0,z2,z7,z4,z5,z6]),(0,[z73,z0,z2,z7,z4,z13,z6])],[(0,[z411,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z412,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z413,z6]),(0,[z0,z2,z7,z4,z414,z5,z6])],[(0,[z0,z2,z345,z7,z23,z4,z6]),(0,[z73,z0,z119,z2,z7,z4,z6]),(0,[z415,z0,z2,z7,z4,z5,z6]),(0,[z0,z103,z7,z4,z289,z5,z6]),(0,[z0,z54,z7,z4,z301,z5,z6])],[(0,[z0,z2,z7,z416,z4,z5,z6])],[(0,[z87,z0,z212,z7,z4,z5,z6])]],
   [[(0,[z0,z2,z7,z4,z5,z6,z417]),(0,[z0,z2,z7,z4,z5,z418,z6]),(0,[z0,z2,z7,z4,z5,z419,z6]),(0,[z88,z0,z2,z7,z242,z4,z5]),(0,[z0,z2,z7,z4,z70,z5,z6])],[(0,[z0,z2,z7,z4,z5,z420,z6]),(0,[z0,z2,z7,z4,z74,z5,z6]),(0,[z88,z0,z104,z2,z7,z4,z5]),(0,[z0,z2,z7,z4,z421,z5,z6]),(0,[z96,z0,z2,z7,z242,z4,z5]),(0,[z0,z2,z7,z293,z5,z13,z6]),(0,[z0,z2,z7,z4,z5,z6,z422])],[(1,[z0,z423,z2,z7,z4,z6]),(0,[z424,z0,z2,z7,z4,z5,z6]),(0,[z96,z0,z104,z2,z7,z4,z5]),(0,[z0,z425,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z426]),(1,[z0,z2,z7,z4,z5,z402]),(0,[z0,z427,z2,z7,z4,z5,z6])],[(0,[z0,z2,z7,z4,z5,z428,z6]),(0,[z0,z2,z7,z429,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z430,z6]),(0,[z0,z2,z431,z7,z4,z5,z6])],[(0,[z288,z2,z22,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z432,z5,z6]),(0,[z433,z0,z2,z7,z4,z5,z6])],[(0,[z0,z2,z7,z259,z4,z29,z5]),(0,[z0,z2,z7,z4,z5,z6,z434]),(0,[z0,z2,z7,z4,z301,z5,z6]),(0,[z0,z2,z7,z4,z435,z5,z6])],[(0,[z0,z436,z2,z7,z4,z5,z6])],[(0,[z0,z2,z7,z437,z4,z5,z6]),(0,[z0,z438,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z132,z5,z6,z85])]],
   [[(0,[z0,z2,z7,z4,z5,z439,z6]),(0,[z0,z2,z440,z7,z4,z5,z6]),(0,[z0,z2,z121,z7,z4,z5,z6])],[(0,[z441,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z442,z5,z6]),(0,[z0,z443,z2,z7,z4,z5,z6]),(0,[z0,z1,z98,z7,z4,z5,z6])],[(0,[z0,z2,z444,z7,z4,z5,z6])],[(0,[z0,z2,z445,z7,z4,z5,z6]),(0,[z73,z0,z2,z7,z4,z46,z6]),(0,[z0,z124,z2,z7,z4,z5,z85]),(0,[z0,z446,z2,z7,z4,z5,z6])],[(0,[z0,z2,z7,z447,z4,z5,z6]),(0,[z0,z124,z2,z7,z4,z5,z6]),(0,[z0,z448,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z111,z6,z112]),(0,[z0,z173,z2,z7,z92,z4,z5])],[(0,[z449,z0,z2,z7,z4,z5,z6]),(0,[z0,z450,z2,z7,z4,z5,z6]),(1,[z0,z2,z20,z7,z13,z6])],[(0,[z0,z2,z7,z4,z451,z5,z6]),(0,[z0,z119,z7,z4,z5,z130,z6]),(0,[z0,z2,z7,z4,z452,z5,z6]),(0,[z0,z2,z7,z453,z4,z5,z6])],[]],
   [[(0,[z86,z2,z138,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z454,z6]),(0,[z455,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z456,z6]),(0,[z0,z2,z7,z4,z457,z5,z6]),(0,[z0,z2,z7,z4,z5,z93,z85])],[(0,[z288,z0,z2,z23,z4,z5,z6]),(0,[z0,z458,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z459,z5,z6]),(0,[z460,z0,z2,z7,z4,z5,z6]),(0,[z0,z461,z2,z7,z4,z5,z6]),(0,[z0,z2,z462,z7,z4,z5,z6])],[(0,[z0,z2,z7,z463,z4,z5,z6]),(1,[z0,z283,z2,z7,z5,z6]),(0,[z0,z2,z7,z464,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z465,z6]),(0,[z0,z2,z7,z4,z5,z6,z466])],[(0,[z0,z2,z7,z4,z5,z467,z6]),(0,[z0,z2,z468,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z469,z6]),(0,[z0,z470,z2,z7,z4,z5,z6]),(0,[z471,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z242,z4,z132,z5])],[(0,[z472,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z78,z4,z293,z5,z6])],[(0,[z473,z0,z2,z7,z4,z5,z6]),(1,[z288,z2,z22,z4,z5,z6]),(0,[z0,z2,z474,z7,z4,z5,z6]),(0,[z87,z0,z2,z7,z4,z115,z6]),(0,[z475,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z476]),(0,[z0,z477,z2,z7,z4,z5,z6])],[(0,[z0,z2,z7,z4,z5,z478,z6]),(0,[z479,z0,z2,z7,z4,z5,z6]),(0,[z0,z118,z2,z7,z4,z12,z6])],[(0,[z480,z0,z2,z7,z4,z5,z6]),(1,[z0,z7,z4,z5,z221,z6]),(0,[z0,z2,z481,z7,z4,z5,z6])]],
   [[(0,[z0,z2,z7,z4,z5,z482,z6]),(0,[z0,z2,z7,z4,z5,z483,z6]),(1,[z0,z2,z7,z4,z5,z97]),(1,[z0,z206,z7,z4,z5,z6]),(0,[z0,z2,z7,z484,z4,z5,z6])],[(0,[z0,z485,z2,z7,z4,z5,z6]),(0,[z0,z2,z486,z7,z4,z5,z6]),(0,[z0,z103,z187,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z487,z5,z6]),(0,[z0,z2,z7,z4,z488,z5,z6]),(0,[z0,z2,z7,z4,z489,z5,z6])],[(1,[z0,z249,z2,z7,z5,z6]),(0,[z490,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z70,z115,z6]),(0,[z0,z491,z2,z7,z4,z5,z6])],[(0,[z0,z2,z7,z4,z5,z492,z6]),(0,[z0,z103,z2,z7,z4,z493,z6]),(0,[z0,z2,z7,z4,z289,z5,z6]),(0,[z0,z187,z7,z30,z4,z5,z6]),(0,[z0,z7,z4,z301,z5,z130,z6]),(0,[z494,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z114,z78,z5,z6]),(0,[z0,z2,z7,z4,z495,z5,z6]),(0,[z0,z2,z7,z114,z4,z115,z6]),(0,[z0,z2,z7,z4,z496,z5,z6]),(0,[z0,z2,z497,z7,z4,z5,z6])],[(0,[z0,z2,z498,z7,z4,z5,z6])],[(0,[z0,z2,z7,z4,z5,z499,z6]),(0,[z0,z2,z7,z4,z500,z5,z6]),(0,[z0,z2,z7,z4,z5,z501,z6])],[(0,[z0,z2,z502,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z503])],[(0,[z128,z129,z2,z7,z4,z5,z6]),(0,[z0,z2,z40,z7,z4,z5,z6]),(0,[z0,z504,z2,z7,z4,z5,z6]),(0,[z0,z98,z7,z30,z4,z5,z6]),(1,[z0,z84,z7,z4,z5,z165]),(0,[z0,z2,z7,z4,z505,z5,z6])]],
   [[(0,[z0,z1,z129,z7,z4,z5,z6])],[(0,[z157,z0,z180,z2,z4,z5,z6]),(0,[z0,z2,z7,z506,z4,z5,z6]),(0,[z0,z103,z2,z7,z289,z5,z6]),(0,[z0,z54,z2,z7,z4,z130,z6]),(0,[z0,z2,z120,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z507,z5,z6]),(0,[z0,z2,z7,z4,z5,z508,z6])],[(0,[z0,z287,z2,z138,z7,z4,z5]),(0,[z0,z2,z7,z28,z4,z419,z6]),(0,[z509,z0,z2,z7,z4,z5,z6]),(0,[z510,z0,z2,z7,z4,z5,z6]),(0,[z0,z103,z98,z7,z4,z5,z6]),(0,[z0,z2,z120,z78,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z164,z85])],[(0,[z0,z124,z2,z7,z4,z5,z165]),(0,[z0,z2,z7,z4,z5,z164,z6]),(0,[z0,z2,z7,z4,z5,z6,z85])],[(0,[z0,z511,z2,z7,z4,z5,z6]),(0,[z0,z512,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z6]),(0,[z0,z2,z7,z30,z4,z5,z135]),(0,[z0,z118,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z513,z6])],[(0,[z0,z514,z2,z7,z4,z5,z6]),(0,[z0,z2,z515,z7,z4,z5,z6]),(0,[z0,z516,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z517,z6])],[(0,[z0,z2,z7,z4,z5,z518,z6])],[(0,[z519,z0,z2,z7,z4,z5,z6]),(0,[z87,z2,z7,z4,z5,z46,z6]),(0,[z0,z2,z7,z520,z4,z5,z6]),(0,[z0,z2,z7,z4,z521,z5,z6])]],
   [[(0,[z0,z2,z7,z4,z5,z522,z6]),(1,[z88,z2,z7,z4,z5,z133]),(0,[z0,z2,z7,z4,z523,z5,z6]),(1,[z96,z2,z7,z4,z5,z89]),(0,[z0,z118,z2,z7,z4,z70,z6])],[(0,[z0,z524,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z259,z4,z5,z6]),(0,[z0,z525,z2,z7,z4,z5,z6]),(0,[z0,z103,z2,z7,z5,z6,z85]),(0,[z0,z2,z526,z7,z4,z5,z6])],[(0,[z0,z2,z7,z4,z5,z6,z133]),(0,[z0,z187,z2,z7,z4,z5,z6])],[(0,[z0,z2,z7,z4,z527,z5,z6]),(0,[z0,z2,z7,z4,z5,z89,z85]),(0,[z0,z2,z7,z4,z5,z528,z6])],[(0,[z0,z529,z2,z7,z4,z5,z6]),(0,[z530,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z149]),(0,[z0,z2,z7,z4,z5,z89,z6]),(0,[z531,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z532,z6])],[(0,[z0,z2,z533,z7,z4,z5,z6])],[(0,[z128,z0,z138,z7,z4,z5,z6]),(0,[z534,z0,z2,z7,z4,z5,z6])],[(0,[z535,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z536,z5,z6]),(0,[z0,z2,z4,z5,z164,z6,z93])]],
   [[(0,[z73,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z537,z4,z5,z6]),(0,[z0,z2,z7,z4,z538,z5,z6]),(0,[z0,z2,z7,z4,z539,z5,z6]),(0,[z0,z2,z7,z4,z5,z13,z6])],[(0,[z0,z365,z2,z7,z4,z29,z5]),(0,[z0,z540,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z541,z4,z5,z6]),(0,[z0,z2,z7,z4,z293,z5,z6]),(0,[z0,z2,z7,z4,z132,z5,z93])],[(0,[z0,z2,z7,z4,z5,z542,z6]),(0,[z0,z2,z7,z4,z5,z6,z543])],[(0,[z0,z2,z544,z7,z4,z5,z6]),(0,[z0,z2,z7,z545,z4,z5,z6])],[(0,[z0,z2,z7,z546,z4,z5,z6]),(0,[z0,z2,z7,z547,z4,z5,z6]),(0,[z548,z0,z2,z7,z4,z5,z6])],[(0,[z0,z2,z7,z4,z549,z5,z6]),(0,[z0,z2,z7,z4,z550,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z551]),(1,[z0,z2,z7,z4,z111,z112])],[(0,[z0,z2,z7,z4,z552,z5,z6]),(0,[z88,z0,z2,z7,z4,z5,z93]),(0,[z0,z2,z7,z4,z5,z6,z402]),(0,[z553,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z554,z6])],[(1,[z0,z511,z2,z7,z4,z5]),(1,[z157,z2,z23,z4,z5,z6]),(0,[z0,z555,z2,z7,z4,z5,z6]),(0,[z96,z0,z2,z7,z4,z5,z93]),(0,[z0,z2,z7,z4,z556,z5,z6])]],
   [[(0,[z0,z2,z557,z7,z4,z5,z6]),(0,[z0,z558,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z130,z13,z6]),(0,[z559,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z560,z6])],[(0,[z0,z103,z129,z7,z4,z5,z6]),(0,[z0,z2,z7,z92,z4,z5,z164])],[(0,[z561,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z336,z4,z5,z6,z93])],[(0,[z0,z511,z2,z138,z7,z4,z5]),(0,[z0,z2,z7,z4,z562,z5,z6]),(0,[z563,z0,z2,z7,z4,z5,z6])],[(0,[z0,z2,z7,z4,z564,z5,z6]),(0,[z565,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z566,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z93,z112])],[(0,[z0,z2,z7,z4,z5,z6,z567]),(0,[z568,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z569])],[],[(0,[z0,z2,z570,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z571,z5,z6]),(0,[z0,z572,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z573,z4,z5,z6])]],
   [[(1,[z0,z2,z345,z7,z4,z6]),(1,[z0,z2,z7,z4,z5,z399]),(0,[z0,z2,z98,z7,z4,z5,z6]),(0,[z0,z574,z2,z7,z4,z5,z6])],[(0,[z0,z138,z7,z3,z4,z5,z6]),(0,[z0,z2,z336,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z575,z5,z6]),(0,[z0,z576,z2,z7,z4,z5,z6])],[(0,[z0,z2,z7,z4,z577,z5,z6]),(0,[z578,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z579,z6]),(0,[z0,z2,z20,z7,z5,z13,z6])],[(0,[z288,z0,z180,z2,z4,z5,z6]),(0,[z0,z580,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z581,z5,z6]),(0,[z0,z180,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z582,z4,z5,z6]),(0,[z0,z583,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z242,z4,z5,z85]),(0,[z0,z104,z2,z7,z4,z5,z85])],[(0,[z0,z2,z7,z584,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z585]),(0,[z0,z119,z2,z7,z4,z301,z6]),(0,[z0,z2,z7,z4,z5,z130,z6]),(0,[z0,z2,z7,z114,z4,z5,z6]),(0,[z0,z2,z7,z242,z4,z5,z6]),(0,[z0,z104,z2,z7,z4,z5,z6])],[(0,[z0,z84,z124,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z586,z6])],[(0,[z0,z2,z7,z4,z587,z5,z6]),(0,[z0,z2,z588,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z589,z6]),(0,[z0,z2,z20,z7,z4,z13,z6])],[(0,[z0,z2,z7,z590,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z591,z6]),(0,[z0,z2,z592,z7,z4,z5,z6])]],
   [[(1,[z0,z2,z7,z4,z419,z6]),(0,[z0,z2,z593,z7,z4,z5,z6]),(0,[z0,z2,z7,z594,z4,z5,z6]),(0,[z0,z119,z7,z30,z4,z5,z6]),(0,[z0,z2,z595,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z107,z6]),(0,[z0,z2,z7,z596,z4,z5,z6]),(0,[z597,z0,z2,z7,z4,z5,z6])],[(0,[z0,z2,z598,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z599,z5,z6])],[(0,[z600,z0,z2,z7,z4,z5,z6]),(0,[z601,z0,z2,z7,z4,z5,z6]),(0,[z73,z0,z2,z7,z4,z115,z6]),(0,[z0,z2,z7,z4,z5,z602,z6])],[(0,[z0,z603,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z604,z4,z5,z6]),(0,[z44,z0,z2,z7,z28,z5,z6]),(0,[z0,z2,z7,z605,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z606,z6]),(0,[z0,z2,z336,z7,z4,z5,z164])],[(0,[z0,z129,z7,z4,z5,z130,z6]),(0,[z0,z2,z607,z7,z4,z5,z6]),(0,[z608,z0,z2,z7,z4,z5,z6]),(0,[z0,z609,z2,z7,z4,z5,z6])],[(0,[z0,z2,z7,z4,z610,z5,z6])],[(0,[z0,z2,z7,z4,z5,z6,z611]),(0,[z0,z2,z7,z4,z612,z5,z6]),(0,[z0,z613,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z614,z5,z6]),(0,[z0,z2,z7,z4,z5,z164,z112]),(0,[z0,z2,z7,z4,z5,z615,z6])],[(1,[z0,z139,z2,z7,z4,z6]),(0,[z0,z54,z129,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z616,z6]),(0,[z0,z2,z617,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z112])]],
   [[(0,[z0,z2,z618,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z619,z5,z6])],[(0,[z0,z620,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z78,z5,z13,z6])],[(0,[z621,z0,z2,z7,z4,z5,z6]),(0,[z96,z0,z124,z2,z7,z4,z5])],[(0,[z0,z2,z7,z622,z4,z5,z6]),(0,[z0,z2,z7,z4,z623,z5,z6])],[(0,[z0,z139,z2,z138,z7,z4,z6]),(0,[z87,z0,z2,z7,z4,z74,z6]),(0,[z0,z2,z7,z4,z5,z493,z6]),(0,[z0,z2,z624,z7,z4,z5,z6])],[(0,[z0,z423,z2,z138,z7,z4,z6]),(0,[z0,z423,z2,z7,z4,z5,z6]),(0,[z0,z9,z2,z7,z23,z4,z6]),(0,[z0,z365,z2,z7,z4,z5,z6]),(0,[z0,z2,z625,z7,z4,z5,z6]),(0,[z0,z2,z122,z7,z500,z5,z6]),(0,[z0,z2,z626,z7,z4,z5,z6]),(0,[z0,z2,z7,z627,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z628,z6])],[(0,[z0,z629,z2,z7,z4,z5,z6]),(0,[z0,z630,z2,z7,z4,z5,z6]),(0,[z0,z1,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z631,z4,z5,z6]),(0,[z0,z104,z2,z7,z4,z132,z5])],[(0,[z0,z0,z2,z7,z4,z5,z6]),(0,[z86,z0,z129,z7,z4,z5,z6]),(0,[z0,z2,z632,z7,z4,z5,z6]),(0,[z0,z119,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z633,z5,z6]),(0,[z0,z2,z7,z4,z5,z12,z6])]],
   [[(0,[z0,z2,z7,z23,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z634,z6]),(0,[z0,z635,z2,z7,z4,z5,z6]),(0,[z0,z118,z2,z4,z70,z5,z6])],[(0,[z96,z0,z2,z7,z4,z5,z133]),(1,[z0,z2,z7,z4,z493,z6]),(0,[z0,z2,z7,z4,z5,z636,z6]),(0,[z185,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z637,z6]),(0,[z0,z2,z7,z638,z4,z5,z6])],[(0,[z0,z2,z7,z4,z639,z5,z6]),(0,[z0,z84,z2,z7,z4,z5,z166])],[(0,[z288,z0,z1,z2,z4,z5,z6]),(1,[z0,z2,z7,z114,z115,z6]),(0,[z640,z0,z2,z7,z4,z5,z6])],[(0,[z641,z0,z2,z7,z4,z5,z6])],[(0,[z157,z288,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z642]),(1,[z0,z325,z7,z4,z5,z6]),(0,[z643,z0,z2,z7,z4,z5,z6]),(0,[z0,z644,z2,z7,z4,z5,z6]),(0,[z645,z0,z2,z7,z4,z5,z6])],[(0,[z0,z2,z7,z646,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z174,z6])],[(0,[z0,z2,z7,z647,z4,z5,z6]),(0,[z44,z43,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z66,z5,z6]),(0,[z0,z212,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z648,z5,z6]),(0,[z0,z2,z7,z649,z4,z5,z6])]],
   [[(0,[z0,z2,z7,z4,z650,z5,z6]),(0,[z0,z651,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z652]),(0,[z0,z2,z7,z4,z5,z6,z653])],[(0,[z0,z2,z7,z654,z4,z5,z6]),(1,[z0,z2,z7,z500,z5,z6]),(0,[z655,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z656])],[(1,[z0,z18,z2,z4,z5,z6]),(0,[z0,z2,z7,z4,z657,z5,z6]),(0,[z0,z2,z7,z28,z4,z66,z6]),(0,[z0,z103,z2,z7,z4,z167,z6]),(0,[z0,z7,z4,z286,z293,z5,z6])],[(0,[z157,z0,z2,z7,z4,z5,z6]),(0,[z0,z658,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z659,z4,z5,z6]),(0,[z0,z2,z7,z660,z4,z5,z6]),(0,[z0,z2,z7,z4,z661,z5,z6])],[(0,[z157,z0,z204,z7,z4,z5,z6]),(0,[z157,z2,z7,z23,z4,z5,z6]),(0,[z0,z662,z2,z7,z4,z5,z6]),(0,[z0,z104,z2,z7,z242,z5,z6]),(0,[z0,z2,z7,z4,z663,z5,z6])],[(0,[z0,z2,z7,z664,z4,z5,z6]),(0,[z0,z2,z7,z665,z4,z5,z6]),(0,[z0,z180,z2,z3,z4,z5,z6]),(0,[z0,z54,z119,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z111,z5,z6])],[(0,[z0,z2,z7,z4,z29,z5,z6])],[(0,[z0,z2,z7,z4,z666,z5,z6]),(0,[z0,z2,z7,z4,z667,z5,z6])]],
   [[(0,[z0,z2,z7,z668,z4,z5,z6]),(0,[z0,z2,z7,z4,z669,z5,z6]),(0,[z88,z2,z7,z4,z5,z6,z133]),(0,[z0,z670,z2,z7,z4,z5,z6]),(0,[z671,z0,z2,z7,z4,z5,z6])],[(0,[z672,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z673,z6]),(0,[z674,z0,z2,z7,z4,z5,z6])],[(0,[z43,z0,z2,z7,z28,z5,z6]),(0,[z0,z2,z675,z7,z4,z5,z6]),(0,[z676,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z677,z4,z5,z6])],[(0,[z96,z2,z7,z4,z5,z89,z6]),(0,[z0,z104,z2,z7,z132,z5,z6])],[(0,[z0,z678,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z679,z5,z6]),(0,[z680,z0,z2,z7,z4,z5,z6])],[(0,[z0,z681,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z682,z6]),(0,[z0,z2,z121,z4,z293,z5,z6])],[(1,[z0,z180,z3,z4,z5,z6])],[(0,[z0,z103,z2,z7,z4,z5,z6]),(0,[z0,z2,z122,z4,z5,z12,z6])]],
   [[(0,[z0,z2,z7,z4,z5,z6,z683]),(0,[z0,z2,z7,z4,z5,z684,z6]),(0,[z0,z124,z7,z4,z5,z6,z166]),(0,[z0,z2,z7,z4,z685,z5,z6]),(1,[z185,z0,z2,z4,z5,z164]),(0,[z0,z686,z2,z7,z4,z5,z6]),(0,[z0,z2,z687,z7,z4,z5,z6])],[(0,[z0,z176,z2,z7,z4,z5,z6]),(0,[z0,z688,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z330,z5,z6])],[(0,[z0,z54,z2,z7,z4,z301,z6]),(0,[z0,z689,z2,z7,z4,z5,z6]),(0,[z690,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z6,z691]),(0,[z0,z692,z2,z7,z4,z5,z6]),(0,[z0,z159,z7,z4,z5,z13,z6])],[(0,[z0,z2,z7,z4,z693,z5,z6]),(0,[z0,z2,z694,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z695,z6]),(0,[z0,z2,z7,z4,z5,z696,z6])],[(0,[z697,z0,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z698,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z699,z6]),(0,[z700,z0,z2,z7,z4,z5,z6]),(0,[z0,z187,z2,z7,z30,z5,z6])],[(0,[z0,z701,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z702,z6]),(1,[z0,z124,z7,z4,z5,z166])],[(0,[z703,z0,z2,z7,z4,z5,z6]),(0,[z0,z173,z2,z7,z4,z5,z6])],[(0,[z0,z180,z7,z30,z4,z5,z6]),(0,[z0,z704,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z705,z6]),(0,[z706,z0,z2,z7,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z707,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z708]),(0,[z0,z7,z4,z301,z493,z6]),(0,[z0,z2,z7,z4,z5,z709])],[(0,[z86,z283,z138,z7,z5,z6]),(0,[z0,z2,z7,z4,z710,z5]),(0,[z288,z2,z22,z4,z5,z6]),(0,[z0,z2,z7,z4,z711,z6]),(0,[z712,z2,z7,z4,z5,z6]),(1,[z0,z2,z4,z713,z6]),(0,[z0,z2,z71,z7,z92,z4]),(0,[z714,z2,z7,z4,z5,z6])],[(0,[z43,z2,z7,z29,z5,z399]),(0,[z0,z2,z7,z4,z5,z135]),(0,[z0,z104,z2,z7,z5,z542]),(0,[z0,z2,z122,z203,z12,z6]),(0,[z0,z715,z7,z4,z5,z6])],[(0,[z0,z7,z4,z5,z221,z6]),(0,[z0,z325,z121,z293,z5,z6])]],
   [[(0,[z0,z206,z7,z4,z5,z6]),(0,[z0,z423,z176,z2,z4,z6]),(0,[z0,z2,z7,z5,z716,z6]),(0,[z0,z2,z94,z4,z5,z93])],[(0,[z86,z176,z138,z4,z5,z6]),(0,[z0,z2,z7,z717,z5,z6]),(0,[z0,z2,z7,z5,z718,z6]),(0,[z0,z686,z7,z4,z301,z6])],[(0,[z0,z18,z249,z2,z5,z6]),(0,[z0,z2,z7,z719,z4,z112])],[(0,[z0,z720,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z721,z6]),(0,[z0,z2,z7,z4,z5,z722]),(0,[z0,z723,z7,z4,z5,z6])]],
   [[(0,[z2,z7,z724,z4,z5,z6]),(0,[z2,z7,z725,z29,z5,z6]),(0,[z0,z40,z7,z4,z115,z6]),(0,[z0,z1,z726,z4,z5,z6]),(0,[z0,z2,z7,z4,z493,z6]),(0,[z0,z2,z7,z4,z330,z217]),(0,[z0,z2,z7,z4,z727,z6]),(0,[z0,z2,z4,z713,z12,z6])],[(0,[z86,z249,z138,z7,z5,z6]),(0,[z288,z2,z22,z4,z5,z149]),(0,[z96,z170,z2,z7,z4,z5]),(0,[z0,z2,z7,z4,z728,z6]),(0,[z0,z159,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z729]),(0,[z730,z2,z7,z4,z5,z6])],[(0,[z0,z731,z2,z7,z4,z5]),(0,[z0,z732,z7,z4,z5,z6]),(0,[z0,z733,z7,z4,z5,z6]),(0,[z0,z2,z7,z734,z4,z5]),(0,[z0,z2,z7,z292,z115,z6]),(1,[z0,z2,z7,z735,z6])],[(0,[z0,z2,z7,z4,z5,z736]),(0,[z2,z7,z725,z4,z5,z6]),(0,[z0,z2,z7,z737,z5,z6]),(0,[z0,z738,z7,z4,z5,z6]),(0,[z0,z2,z4,z5,z739,z6])]],
   [[(0,[z0,z423,z249,z2,z7,z6]),(0,[z0,z2,z7,z4,z740,z6]),(0,[z0,z741,z7,z4,z5,z6]),(0,[z0,z2,z162,z4,z5,z164]),(0,[z88,z2,z7,z4,z5,z742]),(0,[z0,z325,z7,z4,z5,z6])],[(0,[z288,z2,z724,z4,z5,z6]),(0,[z0,z104,z2,z7,z421,z5]),(0,[z0,z743,z7,z4,z5,z6]),(0,[z0,z173,z2,z7,z719,z4])],[(0,[z181,z138,z7,z4,z5,z6]),(0,[z0,z139,z176,z2,z4,z6]),(0,[z0,z9,z2,z7,z4,z6]),(0,[z0,z2,z7,z4,z5,z744]),(0,[z0,z187,z100,z7,z5,z6]),(0,[z0,z2,z745,z7,z5,z6]),(0,[z0,z2,z122,z4,z12,z402]),(0,[z0,z2,z7,z115,z735,z6])],[(0,[z0,z103,z18,z4,z5,z6]),(0,[z0,z2,z7,z4,z713,z6]),(0,[z0,z7,z4,z5,z746,z6])]],
   [[(0,[z0,z103,z100,z7,z5,z6]),(0,[z0,z747,z7,z4,z5,z6]),(0,[z0,z2,z7,z378,z115,z6]),(1,[z2,z7,z4,z748,z6])],[(0,[z0,z2,z749,z4,z5,z6]),(0,[z0,z18,z2,z4,z5,z6]),(0,[z0,z511,z139,z2,z7,z4]),(0,[z0,z2,z7,z4,z5,z750]),(0,[z2,z7,z28,z725,z5,z6]),(0,[z0,z2,z7,z4,z5,z751]),(0,[z0,z180,z362,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z752])],[(0,[z0,z2,z7,z4,z753,z5]),(0,[z0,z754,z7,z4,z5,z6]),(0,[z0,z2,z755,z4,z5,z6]),(0,[z0,z2,z7,z114,z735,z6])],[(1,[z2,z724,z4,z5,z6]),(0,[z0,z2,z724,z4,z5,z6]),(0,[z0,z2,z756,z7,z4,z6]),(0,[z0,z757,z7,z4,z5,z6]),(0,[z73,z0,z2,z7,z500,z6]),(0,[z0,z2,z7,z242,z459,z5]),(1,[z0,z7,z4,z5,z758]),(0,[z0,z2,z7,z4,z330,z19]),(0,[z0,z2,z20,z7,z735,z6])]],
   [[(0,[z0,z18,z3,z4,z5,z6]),(0,[z0,z18,z423,z2,z4,z6]),(0,[z88,z2,z7,z4,z5,z133]),(0,[z110,z2,z7,z4,z5,z133]),(0,[z0,z2,z726,z4,z5,z6])],[(0,[z0,z2,z7,z4,z5,z759]),(0,[z0,z760,z7,z4,z5,z6]),(0,[z0,z761,z2,z7,z4,z5]),(0,[z0,z2,z7,z4,z762,z6]),(0,[z0,z2,z7,z763,z5,z6])],[(0,[z105,z138,z7,z4,z5,z6]),(0,[z0,z139,z249,z2,z7,z6]),(0,[z157,z260,z2,z4,z5,z6]),(0,[z43,z2,z7,z259,z29,z5]),(0,[z0,z54,z593,z7,z4,z6]),(0,[z0,z7,z4,z286,z5,z6]),(0,[z0,z2,z121,z293,z5,z6]),(0,[z0,z2,z7,z78,z107,z6]),(0,[z0,z2,z121,z293,z5,z217]),(0,[z0,z2,z4,z713,z5,z6])],[(0,[z0,z2,z7,z4,z764,z6]),(0,[z0,z2,z7,z4,z5,z765]),(1,[z2,z7,z4,z5,z742])]],
   [[(0,[z0,z249,z100,z7,z5,z6]),(0,[z0,z2,z7,z766,z4,z6]),(0,[z0,z2,z7,z4,z767,z6]),(0,[z44,z2,z7,z28,z419,z6]),(0,[z0,z54,z7,z4,z768,z6])],[(0,[z0,z18,z139,z2,z4,z6]),(0,[z0,z2,z7,z4,z5,z769]),(0,[z0,z770,z7,z4,z5,z6])],[(0,[z0,z2,z771,z7,z4,z6]),(0,[z0,z772,z2,z4,z5,z6]),(0,[z157,z50,z23,z4,z5,z6]),(0,[z0,z2,z7,z773,z5,z6]),(0,[z96,z2,z7,z4,z5,z742]),(0,[z0,z2,z7,z4,z774,z6]),(0,[z775,z2,z7,z4,z5,z6]),(0,[z0,z776,z7,z4,z5,z6])],[(0,[z0,z176,z287,z2,z4,z5]),(0,[z0,z2,z7,z777,z5,z6]),(0,[z0,z119,z7,z4,z130,z6]),(0,[z0,z84,z7,z4,z5,z758])]],
   [[(0,[z0,z119,z40,z7,z4,z6]),(0,[z96,z2,z7,z4,z5,z528]),(0,[z778,z0,z2,z7,z4,z6]),(0,[z0,z2,z120,z779,z5,z6])],[(0,[z0,z2,z7,z4,z780,z6]),(0,[z0,z2,z7,z4,z5,z781]),(0,[z87,z2,z7,z4,z46,z6]),(0,[z0,z118,z2,z263,z4,z6]),(0,[z0,z180,z3,z4,z5,z6]),(0,[z0,z2,z7,z4,z782,z6]),(0,[z0,z583,z2,z7,z5,z85])],[(0,[z411,z138,z7,z4,z5,z6]),(0,[z0,z2,z7,z725,z5,z6]),(0,[z0,z7,z4,z5,z783,z6]),(1,[z0,z2,z7,z784,z5])],[(0,[z272,z129,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z785,z6]),(0,[z0,z2,z786,z4,z5,z6]),(0,[z73,z2,z7,z4,z637,z6]),(0,[z0,z2,z7,z4,z5,z787]),(0,[z0,z68,z84,z7,z5,z165]),(0,[z0,z2,z7,z4,z5,z217])]],
   [[(0,[z86,z788,z7,z4,z5,z6]),(0,[z0,z2,z789,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z790]),(0,[z0,z2,z7,z791,z4,z5]),(0,[z0,z7,z763,z289,z5,z6]),(0,[z0,z2,z7,z792,z5,z6]),(0,[z0,z7,z4,z301,z768,z6]),(0,[z0,z2,z4,z5,z722,z6])],[(0,[z0,z2,z793,z4,z5,z6]),(0,[z0,z2,z794,z7,z5,z6]),(0,[z0,z2,z121,z293,z5,z19]),(0,[z0,z795,z2,z7,z4,z6])],[(0,[z0,z796,z2,z7,z4,z6]),(0,[z0,z2,z7,z4,z797,z6]),(0,[z0,z2,z7,z4,z5,z798]),(0,[z73,z2,z7,z4,z748,z6]),(0,[z0,z2,z595,z7,z13,z6]),(0,[z0,z2,z79,z7,z13,z6])],[(0,[z0,z2,z7,z799,z5,z6]),(0,[z157,z2,z23,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z800]),(0,[z0,z2,z7,z4,z5,z801]),(0,[z0,z2,z7,z4,z5,z802]),(0,[z803,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z804,z6]),(0,[z0,z805,z7,z4,z5,z6])]],
   [[(0,[z0,z18,z30,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z806]),(0,[z157,z204,z23,z4,z5,z6]),(0,[z87,z0,z2,z7,z500,z6]),(1,[z0,z726,z4,z5,z6]),(0,[z0,z103,z2,z7,z5,z135]),(0,[z0,z2,z462,z7,z132,z5])],[(0,[z0,z2,z807,z4,z5,z6]),(0,[z0,z2,z7,z4,z808,z6]),(0,[z0,z2,z7,z4,z5,z809]),(0,[z0,z810,z2,z7,z4,z5]),(0,[z0,z103,z7,z83,z5,z6]),(0,[z0,z2,z7,z203,z5,z6]),(0,[z0,z811,z7,z4,z5,z6]),(0,[z0,z812,z7,z4,z5,z6]),(0,[z0,z2,z7,z784,z5,z85])],[(0,[z86,z511,z138,z7,z4,z5]),(0,[z0,z283,z18,z2,z5,z6]),(0,[z0,z103,z2,z7,z5,z97]),(0,[z0,z2,z7,z4,z5,z813]),(0,[z0,z2,z7,z5,z407,z85]),(0,[z0,z159,z20,z7,z13,z6]),(0,[z0,z814,z7,z4,z5,z6]),(0,[z0,z2,z7,z784,z5,z6])],[(0,[z0,z103,z7,z289,z167,z6])]],
   [[(0,[z0,z2,z815,z4,z5,z6]),(0,[z0,z2,z7,z4,z768,z6]),(0,[z0,z2,z7,z203,z5,z143])],[(0,[z0,z2,z7,z816,z5,z6]),(0,[z0,z2,z7,z4,z5,z355]),(0,[z0,z2,z7,z4,z5,z817]),(0,[z700,z0,z2,z7,z5,z85])],[(0,[z0,z283,z423,z2,z7,z6]),(0,[z0,z2,z7,z818,z4,z6]),(0,[z0,z423,z287,z2,z7,z4]),(0,[z0,z2,z7,z4,z5,z19]),(0,[z0,z2,z122,z500,z12,z6])],[(0,[z0,z1,z570,z4,z5,z6]),(0,[z0,z2,z7,z819,z5,z6]),(0,[z0,z2,z7,z820,z4,z6]),(0,[z0,z821,z2,z7,z4,z5]),(0,[z0,z822,z2,z4,z5,z6]),(0,[z0,z7,z4,z5,z758,z166])]],
   [[(0,[z0,z2,z345,z7,z4,z6]),(0,[z0,z2,z7,z259,z4,z5]),(0,[z0,z7,z4,z5,z823,z6]),(0,[z824,z2,z7,z4,z5,z6]),(0,[z825,z2,z7,z4,z5,z6])],[(0,[z0,z139,z7,z4,z130,z6]),(0,[z0,z2,z826,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z827])],[(0,[z0,z139,z40,z7,z4,z6]),(0,[z0,z828,z2,z7,z4,z5]),(0,[z829,z2,z7,z4,z5,z6])],[(0,[z0,z2,z7,z4,z5,z830]),(0,[z0,z831,z2,z7,z4,z5]),(0,[z87,z40,z7,z4,z46,z6]),(0,[z0,z2,z832,z4,z5,z6]),(0,[z0,z2,z7,z833,z5,z6]),(0,[z2,z7,z4,z5,z6,z834])]],
   [[(0,[z0,z2,z835,z4,z5,z6]),(0,[z0,z2,z7,z836,z5,z6])],[(0,[z0,z423,z2,z7,z4,z6]),(0,[z0,z2,z837,z7,z5,z6]),(0,[z0,z838,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z839]),(0,[z0,z2,z7,z840,z5,z6])],[(0,[z0,z103,z139,z7,z4,z6]),(0,[z0,z2,z4,z5,z841,z6]),(0,[z0,z2,z7,z4,z842,z6]),(0,[z0,z843,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z844]),(0,[z0,z2,z7,z4,z5,z845]),(0,[z0,z2,z7,z242,z784,z5])],[(0,[z0,z2,z846,z4,z5,z6]),(0,[z0,z847,z2,z7,z5,z6]),(0,[z848,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z541,z132,z5]),(0,[z2,z7,z4,z5,z6,z849])]],
   [[(0,[z0,z2,z7,z4,z850,z6]),(0,[z0,z139,z287,z2,z7,z4]),(0,[z0,z2,z7,z4,z419,z6]),(0,[z43,z2,z7,z725,z5,z6]),(0,[z0,z2,z851,z7,z5,z6]),(0,[z0,z7,z4,z763,z5,z6]),(0,[z0,z7,z4,z852,z5,z6]),(0,[z0,z7,z853,z500,z5,z6])],[(0,[z0,z2,z7,z854,z5,z6]),(0,[z0,z1,z363,z4,z5,z6]),(0,[z288,z704,z2,z4,z5,z6]),(0,[z0,z855,z7,z4,z5,z6]),(0,[z87,z2,z7,z4,z390,z6]),(0,[z0,z159,z7,z4,z493,z6]),(0,[z2,z7,z4,z5,z6,z856])],[(0,[z0,z2,z7,z4,z5,z857]),(0,[z0,z2,z121,z293,z107,z6])],[(0,[z0,z2,z7,z4,z858,z6]),(0,[z96,z311,z2,z7,z4,z5]),(0,[z0,z2,z7,z4,z859,z6]),(0,[z0,z2,z7,z4,z5,z860]),(0,[z0,z118,z2,z4,z70,z6]),(0,[z0,z2,z7,z203,z5,z402]),(0,[z0,z2,z7,z861,z5,z6]),(0,[z862,z2,z7,z4,z5,z6]),(0,[z0,z2,z246,z4,z70,z6])]],
   [[(0,[z0,z2,z7,z863,z5,z6]),(0,[z87,z0,z159,z7,z4,z6]),(0,[z0,z2,z864,z7,z4,z6])],[(0,[z0,z54,z139,z7,z4,z6]),(0,[z0,z2,z865,z4,z5,z6]),(0,[z0,z2,z7,z4,z866,z5]),(0,[z43,z662,z2,z7,z5,z6]),(0,[z0,z2,z7,z4,z867,z6]),(0,[z0,z40,z7,z4,z13,z6]),(0,[z0,z54,z7,z4,z301,z6]),(0,[z0,z159,z7,z4,z301,z6]),(0,[z0,z2,z7,z4,z5,z868]),(0,[z0,z2,z78,z779,z5,z6])],[(0,[z0,z283,z287,z2,z7,z5]),(0,[z0,z869,z2,z7,z4,z6])],[(0,[z0,z139,z2,z7,z4,z6]),(0,[z0,z870,z7,z4,z5,z6]),(1,[z0,z2,z7,z719,z4])]],
   [[(0,[z0,z871,z2,z4,z5,z6])],[(0,[z86,z287,z138,z7,z4,z5]),(0,[z44,z2,z7,z725,z5,z6]),(0,[z872,z2,z7,z4,z5,z6]),(0,[z0,z98,z4,z17,z5,z6]),(0,[z0,z2,z7,z873,z5,z6]),(0,[z0,z2,z122,z4,z713,z6]),(0,[z0,z2,z7,z5,z735,z6])],[(0,[z0,z2,z7,z874,z4,z6]),(0,[z128,z788,z7,z4,z5,z6]),(0,[z0,z84,z2,z7,z5,z174]),(0,[z0,z875,z7,z4,z5,z6])],[(0,[z479,z129,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z876]),(0,[z0,z2,z7,z4,z107,z217]),(0,[z0,z2,z481,z293,z5,z6]),(0,[z0,z877,z7,z4,z5,z6])]],
   [[(0,[z44,z2,z7,z28,z5,z6]),(0,[z0,z828,z100,z7,z4,z5]),(0,[z0,z2,z7,z4,z878,z6]),(0,[z0,z2,z7,z4,z5,z758])],[(0,[z0,z283,z2,z7,z5,z6]),(0,[z0,z2,z7,z4,z879,z6]),(0,[z0,z880,z7,z4,z5,z6]),(0,[z0,z2,z7,z881,z5,z6]),(0,[z0,z831,z100,z7,z4,z5]),(0,[z0,z2,z4,z5,z722,z93]),(0,[z0,z2,z7,z4,z735,z6])],[(0,[z0,z249,z287,z2,z7,z5]),(0,[z0,z882,z7,z4,z5,z6])],[(0,[z0,z883,z2,z7,z5,z6]),(0,[z0,z2,z7,z884,z5,z6]),(0,[z0,z2,z7,z4,z5,z885]),(0,[z0,z886,z7,z4,z5,z6]),(0,[z0,z887,z7,z4,z5,z6]),(0,[z0,z888,z7,z500,z5,z6]),(0,[z0,z2,z4,z70,z713,z6]),(0,[z0,z2,z7,z258,z5,z85])]],
   [[(0,[z0,z2,z4,z889,z5,z6]),(0,[z0,z2,z7,z293,z107,z6]),(0,[z0,z7,z4,z5,z890,z6])],[(0,[z0,z176,z2,z4,z5,z6]),(0,[z0,z2,z264,z4,z5,z93]),(0,[z0,z2,z7,z5,z891,z6]),(0,[z0,z2,z7,z4,z330,z6])],[(0,[z0,z2,z892,z7,z5,z6]),(0,[z0,z893,z7,z4,z5,z6]),(0,[z44,z313,z2,z7,z5,z6]),(0,[z0,z2,z144,z78,z5,z6]),(0,[z0,z2,z336,z4,z5,z93])],[(0,[z0,z2,z7,z4,z894,z6]),(0,[z0,z895,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z97]),(0,[z73,z2,z7,z4,z74,z6]),(0,[z0,z98,z726,z4,z5,z6]),(0,[z0,z2,z7,z114,z115,z6])]],
   [[(0,[z0,z2,z7,z896,z5,z6])],[(0,[z0,z249,z2,z7,z5,z6]),(0,[z0,z2,z7,z4,z897,z6])],[(0,[z44,z100,z7,z28,z5,z6]),(0,[z0,z2,z122,z659,z4,z6]),(0,[z0,z2,z7,z4,z898,z6]),(0,[z0,z2,z7,z4,z107,z19]),(0,[z0,z121,z286,z293,z5,z6]),(0,[z0,z899,z2,z7,z4,z5]),(0,[z0,z2,z7,z900,z5,z6])],[(0,[z0,z511,z18,z2,z4,z5]),(0,[z0,z119,z7,z4,z768,z6]),(0,[z0,z2,z4,z901,z5,z6]),(0,[z0,z902,z7,z4,z5,z6])]],
   [[(0,[z0,z139,z7,z30,z4,z6]),(0,[z0,z903,z7,z4,z5,z6]),(0,[z0,z104,z2,z7,z132,z5])],[(0,[z0,z2,z7,z500,z5,z6]),(0,[z0,z2,z7,z719,z4,z111])],[(0,[z157,z2,z724,z4,z5,z6]),(0,[z288,z2,z22,z4,z5,z355]),(0,[z0,z2,z7,z904,z5,z6]),(0,[z0,z2,z7,z4,z5,z905]),(0,[z0,z2,z7,z4,z906,z6]),(0,[z0,z84,z7,z4,z5,z165])],[(0,[z0,z511,z423,z2,z7,z4]),(0,[z2,z22,z724,z4,z5,z6]),(0,[z88,z136,z2,z7,z4,z5]),(0,[z0,z907,z2,z7,z4,z5]),(0,[z0,z2,z7,z4,z167,z6])]],
   [[(0,[z0,z2,z7,z4,z908,z6]),(0,[z359,z129,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z909,z6]),(0,[z0,z2,z910,z4,z5,z6]),(0,[z0,z2,z7,z4,z911,z6]),(0,[z0,z2,z7,z500,z5,z143]),(0,[z0,z2,z336,z4,z5,z722])],[(0,[z86,z18,z138,z4,z5,z6]),(0,[z0,z283,z176,z2,z5,z6]),(0,[z0,z2,z7,z4,z5,z912]),(0,[z0,z2,z7,z4,z913,z5]),(0,[z0,z2,z7,z4,z5,z914]),(0,[z0,z365,z2,z7,z4,z5]),(0,[z73,z436,z2,z7,z4,z6]),(0,[z0,z2,z7,z5,z174,z6]),(0,[z0,z7,z30,z5,z682,z6]),(0,[z0,z2,z7,z500,z70,z6]),(0,[z0,z2,z592,z4,z5,z164])],[(0,[z0,z129,z7,z4,z493,z6]),(0,[z0,z2,z7,z594,z13,z6]),(0,[z0,z888,z7,z4,z5,z6]),(0,[z2,z7,z915,z4,z5,z6]),(0,[z0,z2,z916,z4,z5,z6])],[(0,[z0,z50,z7,z4,z5,z6]),(0,[z0,z7,z4,z5,z917,z6]),(0,[z0,z2,z7,z4,z748,z6]),(0,[z87,z540,z2,z7,z4,z6]),(0,[z0,z7,z726,z4,z5,z6]),(0,[z0,z2,z7,z4,z918,z6])]],
   [[(0,[z0,z919,z7,z4,z5,z6]),(0,[z0,z920,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z921,z5]),(0,[z0,z2,z120,z78,z5,z6]),(0,[z0,z2,z922,z4,z5,z6])],[(0,[z0,z138,z7,z4,z493,z6]),(0,[z0,z2,z4,z5,z923,z6]),(0,[z0,z726,z3,z4,z5,z6]),(0,[z0,z2,z7,z4,z343,z112]),(0,[z0,z2,z7,z4,z784,z5])],[(0,[z86,z138,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z924]),(0,[z0,z2,z7,z4,z5,z925]),(0,[z0,z670,z2,z7,z132,z5]),(0,[z0,z438,z2,z7,z13,z6])],[(0,[z0,z926,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z927,z6]),(0,[z96,z2,z7,z4,z5,z89]),(0,[z0,z2,z7,z928,z5,z6])]],
   [[(0,[z0,z103,z7,z571,z5,z6]),(0,[z44,z2,z7,z28,z66,z6]),(0,[z0,z929,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z930]),(0,[z0,z2,z931,z4,z5,z6]),(0,[z0,z2,z7,z4,z932,z6])],[(0,[z933,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z735,z13,z6])],[(0,[z0,z2,z7,z934,z4,z5]),(0,[z43,z2,z7,z29,z5,z97]),(0,[z0,z2,z7,z4,z5,z935]),(0,[z0,z2,z7,z4,z5,z742]),(0,[z0,z2,z7,z4,z936,z5])],[(0,[z0,z937,z7,z4,z5,z6]),(1,[z2,z7,z725,z5,z6]),(0,[z0,z2,z7,z4,z938,z6]),(0,[z0,z2,z7,z4,z5,z939]),(0,[z0,z2,z7,z719,z4,z6])]],
   [[(0,[z0,z2,z7,z4,z5,z6]),(0,[z0,z940,z2,z7,z4,z6]),(0,[z0,z2,z7,z4,z941,z6]),(0,[z0,z2,z7,z4,z5,z942]),(0,[z0,z2,z7,z4,z5,z943]),(0,[z0,z7,z4,z768,z5,z6]),(0,[z0,z2,z7,z4,z5,z944]),(0,[z0,z2,z7,z945,z4,z6]),(0,[z185,z0,z2,z4,z5,z164])],[(0,[z0,z204,z7,z4,z5,z6]),(0,[z0,z2,z7,z946,z5,z6]),(0,[z157,z9,z2,z23,z4,z6]),(0,[z0,z2,z7,z4,z947,z6]),(0,[z0,z2,z948,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z949])],[(0,[z0,z18,z50,z4,z5,z6]),(0,[z0,z950,z7,z4,z5,z6]),(0,[z0,z7,z4,z951,z5,z6]),(0,[z0,z2,z7,z4,z952,z6]),(0,[z87,z212,z7,z4,z46,z6]),(0,[z0,z2,z7,z4,z5,z953]),(0,[z0,z124,z2,z7,z5,z174]),(0,[z0,z7,z4,z5,z758,z6]),(0,[z0,z84,z7,z5,z165,z174]),(0,[z0,z2,z7,z114,z538,z6]),(0,[z0,z2,z4,z5,z164,z722])],[(0,[z0,z2,z954,z7,z4,z6]),(0,[z0,z7,z4,z5,z955,z6]),(0,[z0,z2,z7,z4,z5,z143]),(0,[z0,z2,z7,z500,z5,z402])]],
   [[(0,[z0,z212,z7,z4,z5,z6]),(0,[z0,z2,z7,z956,z5,z6]),(0,[z0,z2,z7,z957,z5,z6]),(0,[z0,z2,z7,z4,z41,z5]),(0,[z0,z103,z7,z289,z493,z6]),(0,[z0,z2,z7,z566,z5,z85]),(0,[z0,z20,z7,z221,z13,z6])],[(0,[z0,z2,z4,z958,z5,z6]),(0,[z2,z7,z4,z5,z748,z6]),(0,[z88,z2,z7,z4,z5,z42]),(0,[z0,z124,z7,z4,z5,z166]),(0,[z0,z7,z4,z853,z5,z6]),(0,[z0,z2,z252,z4,z5,z164])],[(0,[z0,z103,z249,z7,z5,z6]),(0,[z0,z959,z7,z4,z5,z6]),(0,[z0,z960,z2,z7,z4,z5]),(0,[z0,z2,z7,z4,z5,z961]),(0,[z962,z2,z7,z4,z5,z6]),(0,[z0,z963,z2,z7,z4,z5])],[(0,[z0,z54,z7,z4,z442,z6]),(0,[z0,z2,z7,z4,z5,z964]),(0,[z0,z2,z7,z4,z5,z965]),(0,[z0,z2,z4,z966,z5,z6]),(0,[z0,z967,z2,z7,z4,z6])]],
   [[(0,[z0,z18,z1,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z149]),(0,[z0,z2,z7,z4,z5,z968]),(0,[z73,z0,z159,z7,z4,z6]),(0,[z88,z2,z7,z172,z4,z5]),(0,[z0,z2,z7,z4,z111,z112])],[(0,[z0,z2,z7,z4,z5,z969]),(0,[z0,z187,z2,z7,z5,z135]),(0,[z0,z124,z7,z4,z305,z5]),(0,[z0,z970,z7,z4,z5,z6]),(0,[z0,z2,z971,z4,z5,z6])],[(0,[z0,z511,z2,z7,z4,z5]),(0,[z0,z100,z7,z4,z5,z6]),(0,[z0,z972,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z973]),(0,[z0,z1,z98,z4,z5,z6]),(0,[z0,z2,z207,z7,z13,z6]),(0,[z0,z118,z2,z4,z713,z6])],[(0,[z0,z18,z287,z2,z4,z5]),(0,[z0,z180,z50,z4,z5,z6]),(0,[z0,z187,z2,z7,z5,z97]),(0,[z0,z2,z4,z5,z974,z6]),(0,[z0,z2,z7,z4,z5,z975]),(0,[z0,z976,z2,z7,z4,z5]),(0,[z0,z2,z7,z4,z977,z6])]],
   [[(0,[z0,z978,z2,z7,z4,z5]),(0,[z0,z2,z7,z4,z5,z979]),(0,[z44,z206,z7,z28,z5,z6]),(0,[z0,z980,z7,z4,z5,z6]),(0,[z0,z119,z7,z4,z493,z6]),(0,[z0,z159,z7,z4,z130,z6])],[(0,[z0,z2,z7,z4,z981,z6]),(0,[z0,z2,z7,z4,z982,z6]),(0,[z0,z983,z7,z4,z5,z6]),(0,[z0,z54,z40,z7,z4,z6]),(0,[z0,z2,z7,z665,z5,z85]),(0,[z0,z2,z481,z4,z12,z6])],[(0,[z0,z984,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z985]),(0,[z0,z2,z7,z4,z5,z986]),(0,[z0,z173,z2,z7,z92,z4])],[(0,[z0,z2,z7,z987,z5,z6]),(0,[z0,z2,z779,z4,z5,z6])]],
   [[(0,[z2,z788,z7,z4,z5,z6]),(0,[z0,z283,z139,z2,z7,z6]),(0,[z0,z2,z7,z988,z4,z6]),(0,[z2,z7,z4,z5,z89,z742]),(0,[z0,z2,z7,z4,z989,z6])],[(0,[z0,z2,z4,z990,z5,z6]),(0,[z0,z991,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z992]),(0,[z0,z2,z7,z993,z5,z6]),(0,[z0,z2,z7,z4,z994,z6]),(1,[z0,z2,z779,z5,z6]),(0,[z0,z2,z121,z779,z5,z6])],[(0,[z0,z40,z7,z4,z5,z6]),(0,[z0,z2,z4,z995,z5,z6]),(0,[z0,z2,z7,z4,z5,z996]),(0,[z2,z724,z23,z4,z5,z6]),(0,[z0,z2,z7,z4,z5,z402])],[(0,[z0,z997,z2,z7,z4,z5]),(0,[z0,z2,z7,z998,z5,z6]),(0,[z0,z2,z7,z4,z5,z399]),(0,[z43,z2,z7,z29,z5,z6]),(0,[z0,z124,z208,z7,z4,z5]),(0,[z0,z999,z2,z7,z4,z5])]],
   [[(0,[z0,z2,z7,z1000,z5,z6]),(0,[z0,z1001,z7,z4,z5,z6]),(0,[z0,z180,z726,z4,z5,z6]),(0,[z0,z2,z779,z293,z5,z6])],[(0,[z128,z129,z7,z4,z5,z6]),(0,[z86,z423,z138,z7,z4,z6]),(0,[z0,z2,z1002,z4,z5,z6]),(0,[z73,z374,z2,z7,z4,z6])],[(0,[z0,z2,z1003,z4,z5,z6]),(0,[z0,z1004,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z1005,z6]),(0,[z2,z7,z4,z748,z46,z6]),(0,[z0,z1006,z2,z7,z5,z6]),(0,[z2,z7,z4,z5,z1007,z6])],[(1,[z788,z7,z4,z5,z6]),(0,[z0,z788,z7,z4,z5,z6]),(0,[z0,z2,z1008,z7,z5,z6]),(0,[z0,z7,z4,z301,z285,z6]),(0,[z0,z2,z393,z4,z5,z93])]],
   [[(0,[z0,z2,z7,z4,z1009,z6]),(0,[z0,z2,z7,z4,z5,z1010]),(0,[z129,z788,z7,z4,z5,z6]),(0,[z0,z2,z7,z1011,z5,z6]),(0,[z0,z2,z7,z4,z66,z6]),(0,[z0,z2,z7,z4,z5,z1012]),(0,[z1013,z2,z7,z4,z5,z6]),(0,[z0,z68,z2,z7,z5,z6]),(0,[z0,z84,z7,z4,z5,z184])],[(0,[z0,z2,z7,z4,z5,z1014]),(0,[z0,z2,z7,z4,z1015,z6]),(0,[z0,z1016,z7,z4,z5,z6]),(0,[z0,z2,z7,z1017,z5,z6]),(0,[z0,z7,z4,z5,z165,z758]),(0,[z0,z7,z4,z1018,z5,z6])],[(0,[z0,z511,z176,z2,z4,z5]),(0,[z0,z2,z7,z1019,z5,z6]),(0,[z87,z2,z7,z4,z748,z6]),(0,[z0,z2,z7,z4,z5,z1020]),(0,[z0,z103,z431,z7,z5,z6]),(0,[z0,z2,z7,z1021,z4,z5]),(0,[z0,z2,z7,z275,z13,z6]),(0,[z0,z104,z2,z7,z784,z5])],[(0,[z0,z84,z233,z7,z4,z5]),(0,[z0,z103,z7,z289,z5,z6]),(0,[z0,z1022,z2,z7,z4,z6])]],
   [[(0,[z43,z365,z2,z7,z29,z5]),(0,[z2,z7,z4,z5,z742,z6]),(0,[z0,z2,z7,z4,z1023,z6]),(0,[z0,z2,z7,z1024,z5,z6]),(0,[z1025,z0,z2,z7,z4,z5]),(0,[z0,z7,z4,z768,z130,z6]),(0,[z0,z124,z7,z4,z5,z758]),(0,[z0,z2,z7,z719,z4,z5])],[(0,[z0,z2,z7,z5,z1026,z6]),(0,[z0,z2,z7,z4,z1027,z6]),(0,[z0,z103,z7,z650,z5,z6]),(1,[z0,z2,z4,z5,z722]),(0,[z0,z2,z20,z7,z13,z6])],[(0,[z0,z2,z7,z4,z5,z1028]),(0,[z0,z511,z283,z2,z7,z5]),(0,[z0,z2,z7,z4,z1029,z6]),(0,[z0,z2,z7,z92,z719,z4])],[(0,[z86,z139,z138,z7,z4,z6]),(0,[z0,z2,z7,z4,z5,z1030]),(0,[z0,z2,z7,z4,z1031,z6]),(0,[z157,z2,z345,z23,z4,z6]),(0,[z0,z2,z7,z4,z1032,z6]),(0,[z0,z2,z1033,z4,z5,z6]),(0,[z680,z2,z7,z4,z5,z89]),(1,[z0,z7,z4,z768,z6]),(0,[z0,z2,z7,z779,z5,z6]),(0,[z0,z2,z7,z242,z5,z85])]],
   [[(0,[z0,z2,z7,z4,z5,z1034]),(0,[z1035,z2,z7,z4,z5,z6]),(0,[z0,z2,z7,z4,z107,z6]),(0,[z0,z2,z122,z4,z12,z6]),(0,[z0,z2,z7,z500,z12,z6]),(0,[z0,z2,z7,z4,z5,z1036]),(0,[z0,z2,z7,z132,z784,z5])],[(0,[z788,z138,z7,z4,z5,z6]),(0,[z0,z287,z2,z7,z4,z5]),(0,[z0,z176,z249,z2,z5,z6]),(0,[z0,z1037,z7,z4,z5,z6]),(0,[z87,z2,z314,z7,z4,z6]),(0,[z2,z7,z4,z74,z748,z6]),(0,[z0,z2,z7,z4,z5,z1038]),(0,[z0,z2,z7,z4,z1039,z6]),(0,[z185,z0,z2,z4,z5,z722])],[(0,[z0,z2,z7,z4,z5,z1040]),(0,[z0,z511,z249,z2,z7,z5]),(0,[z0,z1041,z7,z4,z5,z6]),(0,[z2,z7,z4,z5,z742,z133]),(0,[z0,z103,z7,z763,z5,z6]),(0,[z0,z2,z7,z224,z115,z6])],[(0,[z0,z1,z50,z4,z5,z6]),(0,[z0,z7,z4,z1042,z5,z6]),(0,[z0,z2,z7,z4,z1043,z6]),(0,[z0,z103,z306,z7,z5,z6]),(0,[z0,z2,z7,z1044,z5,z6]),(0,[z0,z2,z121,z293,z330,z6]),(0,[z0,z1045,z7,z4,z5,z6]),(0,[z0,z2,z122,z4,z12,z143])]]]

def SA : ℕ × List W → Bool := fun c => !inB2 8 256 bkA c

def SB : ℕ × List W → Bool := fun c => !inB2 4 128 bkB c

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 562) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 562).take 463) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1025)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [562, 463] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_nil pbend))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 109).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 109).take 19).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 128)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [109, 19] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_nil pcend))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 8) (nb1 := 256) (g2 := 4) (nb2 := 128) (by norm_num) gf windowsC windowsB windowsA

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

end PEqualNP.Outside.L_meta_92220

theorem PEqualNP.Outside.L_meta_92220 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008372928 * 2 ^ 32 + 4003520640) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008372928 * 2 ^ 32 + 4003520640) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_92220.solve