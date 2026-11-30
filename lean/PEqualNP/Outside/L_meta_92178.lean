import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_92178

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
  Nat.testBit (4008241896 * 2 ^ 32 + 4008230912) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x20228ae1b30e1be0#64 ++ 0x0808a2b86cc386f8#64 ++ 0xf4679fe3f71e3fe2#64 ++ 0xbd19e7f8fdc78ff8#64 : BitVec 256),
   (0x4189262c5162c56c#64 ++ 0x1062498b1458b15b#64 ++ 0xfb99e63c79e3c7ff#64 ++ 0xfee6798f1e78f1ff#64 : BitVec 256),
   (0x0c1458368e0368b4#64 ++ 0x4305160da380da2d#64 ++ 0x7c1e783f8e03f8ff#64 ++ 0xdf079e0fe380fe3f#64 : BitVec 256),
   (0x8ec07f400fb400d8#64 ++ 0x23b01fd003ed0036#64 ++ 0xefe07fc00ffc00ff#64 ++ 0xfbf81ff003ff003f#64 : BitVec 256),
   (0x1f7f80000cd9b600#64 ++ 0x87dfe00003366d80#64 ++ 0xbfff80000fffff00#64 ++ 0xefffe00003ffffc0#64 : BitVec 256),
   (0x1ffff59b60000001#64 ++ 0x07fffd66d8000000#64 ++ 0xdffffffff0000000#64 ++ 0xf7fffffffc000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [13, 3]⟩, ⟨.and, [12, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0c1400000c012000 0x0305000003004800 0x3c1e00000e03f800 0xcf0780000380fe00

def z1 : W := mkw 0x0c1458368e0368b4 0x4305160da380da2d 0x7c1e783f8e03f8ff 0xdf079e0fe380fe3f

def z2 : W := mkw 0x13ebf59b60000001 0x04fafd66d8000000 0xc3e1fffff0000000 0x30f87ffffc000000

def z3 : W := mkw 0x1f7f80000cd9b600 0x87dfe00003366d80 0xbfff80000fffff00 0xefffe00003ffffc0

def z4 : W := mkw 0x20228ae1b30e1be0 0x0808a2b86cc386f8 0xf4679fe3f71e3fe2 0xbd19e7f8fdc78ff8

def z5 : W := mkw 0x4189262c5162c56c 0x1062498b1458b15b 0xfb99e63c79e3c7ff 0xfee6798f1e78f1ff

def z6 : W := mkw 0x8ec07f400fb400d8 0x23b01fd003ed0036 0xefe07fc00ffc00ff 0xfbf81ff003ff003f

def z7 : W := mkw 0x0080759b60000001 0x00201d66d8000000 0x40007ffff0000000 0x10001ffffc000000

def z8 : W := mkw 0x418977bf7162c56d 0x10625defdc58b15b 0xfb99fffff9e3c7ff 0xfee67ffffe78f1ff

def z9 : W := mkw 0x1f5d58368ed3ecb4 0xc7d7560da3b4fb2d 0x7f9e783f8ee3f8ff 0xdfe79e0fe3b8fe3f

def z10 : W := mkw 0x1ffff59b60000001 0x07fffd66d8000000 0xdffffffff0000000 0xf7fffffffc000000

def z11 : W := mkw 0x0e4000000c900000 0x0390000003240000 0x0b80000008e00000 0x42e0000002380000

def z12 : W := mkw 0x1fdd751a40000001 0x07f75d4690000000 0x0b98601c00000000 0x42e6180700000000

def z13 : W := mkw 0x20000a60930e1be0 0x0800029824c386f8 0x20000000071e3fe2 0x0800000001c78ff8

def z14 : W := mkw 0x00140836820368a4 0x4005020da080da29 0x741e183f8603f8e2 0x9d07860fe180fe38

def z15 : W := mkw 0x136b800000d89600 0x84dae00000362580 0x83e1800001fc0700 0x20f86000007f01c0

def z16 : W := mkw 0x1ffff59b6cd9b601 0x87fffd66db366d80 0xffffffffffffff00 0xffffffffffffffc0

def z17 : W := mkw 0x1f7f80240cdbf624 0x87dfe0090336fd89 0xffffe03c0fffffff 0xfffff80f03ffffff

def z18 : W := mkw 0x0080260001200048 0x0020098000480012 0x8380060001e00000 0x20e0018000780000

def z19 : W := mkw 0x00000a40030400c0 0x0000029000c10030 0xe4601fc0071c00e2 0xb91807f001c70038

def z20 : W := mkw 0x0e5458368e9368b4 0x4395160da3a4da2d 0xfffe783f8ffff8ff 0xffff9e0fe3fffe3f

def z21 : W := mkw 0x4d9d7c3ece63ecbc 0x53675f0fb398fb2f 0x7f9e783f8ee3f8ff 0xdfe79e0fe3b8fe3f

def z22 : W := mkw 0x13eba58960000001 0x04fae96258000000 0x83e187c070000000 0x20f861f01c000000

def z23 : W := mkw 0x0c36d09320000000 0x030db424c8000000 0xdc7ffffff0000000 0xf71ffffffc000000

def z24 : W := mkw 0x0ec075000c900000 0x03b01d4003240000 0xefe07fc00ffc0000 0xfbf81ff003ff0000

def z25 : W := mkw 0x0022800000081200 0x0008a00000020480 0xb4678000071e3f00 0xad19e00001c78fc0

def z26 : W := mkw 0x1ffff59b60081201 0x07fffd66d8020480 0xfffffffff71e3f00 0xfffffffffdc78fc0

def z27 : W := mkw 0x1e7680000c993200 0x879da00003264c80 0x04660000061c3800 0x0119800001870e00

def z28 : W := mkw 0x4080262c5122416c 0x1020098b1448905b 0x4000663c700000ff 0x1000198f1c00003f

def z29 : W := mkw 0x1ffff59b6c900001 0x07fffd66db240000 0xfffffffffffc0000 0xffffffffffff0000

def z30 : W := mkw 0x202280a1b00a1b20 0x0808a0286c0286c8 0xd4679fe3f0023f00 0xb519e7f8fc008fc0

def z31 : W := mkw 0x0000009b60000001 0x00000026d8000000 0x0000003ff0000000 0x0000000ffc000000

def z32 : W := mkw 0x1f7fd1932cd9b601 0x87dff464cb366d80 0xbfff99c38fffff00 0xefffe670e3ffffc0

def z33 : W := mkw 0x0e5400000c912000 0x0395000003244800 0xbffe00000ffff800 0xefff800003fffe00

def z34 : W := mkw 0x20a2fffbf30e1be1 0x0828bffefcc386f8 0xf467fffff71e3fe2 0xbd19fffffdc78ff8

def z35 : W := mkw 0x8ec07f400fb400d8 0x23b01fd003ed0036 0x44607fc0061c00ff 0x11181ff00187003f

def z36 : W := mkw 0x0189240840000000 0x0062490210000000 0xdb99e63c70000000 0xf6e6798f1c000000

def z37 : W := mkw 0x5ffff7bf7162c56d 0x17fffdefdc58b15b 0xfffffffff9e3c7ff 0xfffffffffe78f1ff

def z38 : W := mkw 0x1f7f800000408400 0x07dfe00000102100 0xbfff800009e3c700 0xefffe0000278f1c0

def z39 : W := mkw 0x8e4051000c900010 0x2390144003240004 0x0000000000000000 0x0000000000000000

def z40 : W := mkw 0x202280a1b00a1b20 0x0808a0286c0286c8 0x10078023f0023f00 0x0401e008fc008fc0

def z41 : W := mkw 0x8ec075000cb00018 0x23b01d40032c0006 0x0b80600008e0001d 0x42e0180002380007

def z42 : W := mkw 0x8ed47f768fb768fc 0x63b51fdda3edda3f 0xfffe7fff8ffff8ff 0xffff9fffe3fffe3f

def z43 : W := mkw 0x113f80000049b600 0x844fe00000126d80 0x101f80000003ff00 0x0407e0000000ffc0

def z44 : W := mkw 0x0c0058000e000090 0x0300160003800024 0x6c0078000e0000ff 0xdb001e000380003f

def z45 : W := mkw 0x1d3f80000c49b600 0x874fe00003126d80 0x3c1f80000e03ff00 0xcf07e0000380ffc0

def z46 : W := mkw 0x2ee2ffe1b30e1be0 0x0bb8bff86cc386f8 0xffe7ffe3f71e3fe2 0xfff9fff8fdc78ff8

def z47 : W := mkw 0x20228ae1b30e1be0 0x0808a2b86cc386f8 0xa06187c0771e3fe2 0x281861f01dc78ff8

def z48 : W := mkw 0x0000002400024024 0x0000000900009009 0x200000000803c0ff 0x080000000200f03f

def z49 : W := mkw 0x0000000000000000 0x0000000000000000 0x68006000080000ff 0xda0018000200003f

def z50 : W := mkw 0x0080260001200048 0x0020098000480012 0xeb80660009e000ff 0xfae019800278003f

def z51 : W := mkw 0x4109002c5042c524 0x1042400b1410b149 0x1019803c7003c700 0x0406600f1c00f1c0

def z52 : W := mkw 0x0c14501200000000 0x0305140480000000 0x0406180380000000 0x01018600e0000000

def z53 : W := mkw 0x4080262c5122416c 0x1020098b1448905b 0xeb80663c79e000ff 0xfae0198f1e78003f

def z54 : W := mkw 0x20228ae5bf0f7bf4 0x4808a2b96fc3defd 0xf4679fe3ff1fffff 0xbd19e7f8ffc7ffff

def z55 : W := mkw 0x0022808120081200 0x0008a02048020480 0xf4679fe3f71e3f00 0xbd19e7f8fdc78fc0

def z56 : W := mkw 0x9fffffdb6fb400d9 0x27fffff6dbed0036 0xfffffffffffc00ff 0xffffffffffff003f

def z57 : W := mkw 0x3ffff5bbf00a1b21 0x0ffffd6efc0286c8 0xdffffffff0023f00 0xf7fffffffc008fc0

def z58 : W := mkw 0x0c1450160c016014 0x4305140583005805 0x0818601c0801c01d 0x4206180702007007

def z59 : W := mkw 0x2c36daf7bf0f7bf4 0x4b0db6bdefc3defd 0xfc7fffffff1fffff 0xff1fffffffc7ffff

def z60 : W := mkw 0x136b800000d89600 0x84dae00000362580 0xbbf9800009ffc700 0xeefe6000027ff1c0

def z61 : W := mkw 0x419d263ed163ed6c 0x5067498fb458fb5b 0xfb9fe63ff9e3ffff 0xfee7f98ffe78ffff

def z62 : W := mkw 0x4189260851608548 0x1062498214582152 0xeb81e60079e007ff 0xfae079801e7801ff

def z63 : W := mkw 0x000000000cd9b600 0x8000000003366d80 0x200000000fffff00 0x0800000003ffffc0

def z64 : W := mkw 0x0000501200000000 0x0000140480000000 0x4000783f80000000 0x10001e0fe0000000

def z65 : W := mkw 0x61abaeedf36edfec 0x186aebbb7cdbb7fb 0xffffffffffffffff 0xffffffffffffffff

def z66 : W := mkw 0x1ffff50000000000 0x07fffd4000000000 0xdfffffc000000000 0xf7fffff000000000

def z67 : W := mkw 0x0000000000000000 0x0000000000000000 0xc4601fc000000000 0xb11807f000000000

def z68 : W := mkw 0x00000a60130601e0 0x0000029804c18078 0xf4619fe0771e07e2 0xbd1867f81dc781f8

def z69 : W := mkw 0x0c1408248e0368b4 0x430502092380da2d 0x3c1e00000e03f8ff 0xcf0780000380fe3f

def z70 : W := mkw 0x0e4000000c900000 0x0390000003240000 0xafe000000ffc0000 0xebf8000003ff0000

def z71 : W := mkw 0x400002241162c56c 0x100000890458b15b 0xf001862079e3c7ff 0xbc0061881e78f1ff

def z72 : W := mkw 0x000008008e012890 0x4000020023804a24 0x0000000006003800 0x0000000001800e00

def z73 : W := mkw 0x20000ae1b30609e0 0x080002b86cc18278 0x74061fe3f60238e2 0x9d0187f8fd808e38

def z74 : W := mkw 0x00000820820208a0 0x0000020820808228 0x74061823860238e2 0x9d018608e1808e38

def z75 : W := mkw 0x4189260851608548 0x1062498214582152 0x8381860071e00700 0x20e061801c7801c0

def z76 : W := mkw 0x202288e1a20e1aa0 0x0808a238688386a8 0x746619e3861e38e2 0x9d198678e1878e38

def z77 : W := mkw 0x8e4059400e940090 0x2390165003a50024 0x046019c0061c0000 0x0118067001870000

def z78 : W := mkw 0x202282c1310c1340 0x0808a0b04c4304d0 0x806187c0711c0700 0x201861f01c4701c0

def z79 : W := mkw 0x5ffff7bf7dfbf76d 0x97fffdefdf7efddb 0xffffffffffffffff 0xffffffffffffffff

def z80 : W := mkw 0x0109000000408400 0x0042400000102100 0xbb99800009e3c700 0xeee660000278f1c0

def z81 : W := mkw 0x20000ae1b30609e0 0x080002b86cc18278 0x40001fe3f00000e2 0x100007f8fc000038

def z82 : W := mkw 0x400002241162c56c 0x100000890458b15b 0x2000000009e3c7ff 0x080000000278f1ff

def z83 : W := mkw 0x1f7fd8368edbfeb4 0xc7dff60da3b6ffad 0xfffff83f8fffffff 0xfffffe0fe3ffffff

def z84 : W := mkw 0x5ffff79b71608549 0x17fffde6dc582152 0xdffffffff1e00700 0xf7fffffffc7801c0

def z85 : W := mkw 0x80807f40032400d8 0x20201fd000c90036 0x40007fc0000000ff 0x10001ff00000003f

def z86 : W := mkw 0x82c0274001b40048 0x20b009d0006d0012 0x83e007c001fc0000 0x20f801f0007f0000

def z87 : W := mkw 0x80000a400fb400d8 0x2000029003ed0036 0x200000000ffc00ff 0x0800000003ff003f

def z88 : W := mkw 0xbfffffe1bfffbff8 0xaffffff86fffeffe 0xffffffe3ffffffff 0xfffffff8ffffffff

def z89 : W := mkw 0x0c0058208e0208b0 0x030016082380822c 0x7c0678238e0238ff 0xdf019e08e3808e3f

def z90 : W := mkw 0x60000a64936edfec 0x1800029924dbb7fb 0x200000000fffffff 0x0800000003ffffff

def z91 : W := mkw 0x4189262c5162c56c 0x1062498b1458b15b 0xc381e63c71e007ff 0x30e0798f1c7801ff

def z92 : W := mkw 0x20000a649f0f7bf4 0x4800029927c3defd 0x200000000f1fffff 0x0800000003c7ffff

def z93 : W := mkw 0x0e40510000000000 0x0390144000000000 0x046019c000000000 0x0118067000000000

def z94 : W := mkw 0x0ec0750000000000 0x03b01d4000000000 0xcfe07fc000000000 0xf3f81ff000000000

def z95 : W := mkw 0x113f809b60000001 0x044fe026d8000000 0x101f803ff0000000 0x0407e00ffc000000

def z96 : W := mkw 0x0014003680036824 0x4005000da000da09 0x101e003f8003f800 0x0407800fe000fe00

def z97 : W := mkw 0xaee2ffe1bfbe1bf8 0x2bb8bff86fef86fe 0xffe7ffe3fffe3fff 0xfff9fff8ffff8fff

def z98 : W := mkw 0x0109000000408400 0x0042400000102100 0x8381800001e00700 0x20e06000007801c0

def z99 : W := mkw 0x000008248e0368b4 0x400002092380da2d 0x200000000e03f8ff 0x080000000380fe3f

def z100 : W := mkw 0xcfc97f6c5ff6c5fc 0x33f25fdb17fdb17f 0xfff9fffc7fffc7ff 0xfffe7fff1ffff1ff

def z101 : W := mkw 0x0000000000408400 0x0000000000102100 0x2000000009e3c700 0x080000000278f1c0

def z102 : W := mkw 0x4c145a369f63edfc 0x5305168da7d8fb7f 0x7c1e783f8fe3ffff 0xdf079e0fe3f8ffff

def z103 : W := mkw 0x13c9250840000001 0x04f2494210000000 0x0380000000000000 0x00e0000000000000

def z104 : W := mkw 0x1ffff59b6049b601 0x87fffd66d8126d80 0xdffffffff003ff00 0xf7fffffffc00ffc0

def z105 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z106 : W := mkw 0x00005836820248b4 0x4000160da080922d 0x4000783f800000ff 0x10001e0fe000003f

def z107 : W := mkw 0x000000000c900000 0x0000000003240000 0x200000000ffc0000 0x0800000003ff0000

def z108 : W := mkw 0x1f5d00000cd1a400 0x87d7400003346900 0x0b98000008e1c000 0x42e6000002387000

def z109 : W := mkw 0x202288c1a20c1a80 0x0808a230688306a0 0xb46799c3871e3f00 0xad19e670e1c78fc0

def z110 : W := mkw 0x8ec075000cb00018 0x23b01d40032c0006 0xcfe07fc008e0001d 0xf3f81ff002380007

def z111 : W := mkw 0x9ef6ffd32fb400d9 0x27bdbff4cbed0036 0xefe67fc38ffc00ff 0xfbf99ff0e3ff003f

def z112 : W := mkw 0x5fffffbfff63edfd 0x57ffffefffd8fb7f 0xffffffffffe3ffff 0xfffffffffff8ffff

def z113 : W := mkw 0x1e76d993ae012891 0x479db664eb804a24 0x046619c386003800 0x01198670e1800e00

def z114 : W := mkw 0x0000002400024024 0x0000000900009009 0x7818603c0803c0ff 0xde06180f0200f03f

def z115 : W := mkw 0x1e76800000000000 0x079da00000000000 0x0466000000000000 0x0119800000000000

def z116 : W := mkw 0x00a2f59b60000001 0x0028bd66d8000000 0xd467fffff0000000 0xb519fffffc000000

def z117 : W := mkw 0x9fffff400ffdb6d8 0xa7ffffd003ff6db6 0xffffffc00fffffff 0xfffffff003ffffff

def z118 : W := mkw 0x1f7fd8000ed9b690 0x87dff60003b66da4 0xfffff8000fffffff 0xfffffe0003ffffff

def z119 : W := mkw 0x1fdd751a4cd1a401 0x87f75d4693346900 0x0b98601c08e1c000 0x42e6180702387000

def z120 : W := mkw 0x8ec07f40032400d8 0x23b01fd000c90036 0xcfe07fc0000000ff 0xf3f81ff00000003f

def z121 : W := mkw 0x1ffff59f6c016015 0x47fffd67db005805 0xdffffffff801c01d 0xf7fffffffe007007

def z122 : W := mkw 0x0022808120000000 0x0008a02048000000 0xd4679fe3f0000000 0xb519e7f8fc000000

def z123 : W := mkw 0x3ffffffbf30e1be1 0x0ffffffefcc386f8 0xfffffffff71e3fe2 0xfffffffffdc78ff8

def z124 : W := mkw 0x4109022c5162c56c 0x1042408b1458b15b 0x3019803c79e3c7ff 0x0c06600f1e78f1ff

def z125 : W := mkw 0x00145836820368b4 0x4005160da080da2d 0x501e783f8003f8ff 0x14079e0fe000fe3f

def z126 : W := mkw 0x0c145832820208a0 0x0305160ca0808228 0x7c1e783f860238e2 0xdf079e0fe1808e38

def z127 : W := mkw 0x4d9d763e5d63e57c 0x53675d8f9758f95f 0xfb99e63c79e3c7ff 0xfee6798f1e78f1ff

def z128 : W := mkw 0x20228ac1b30c1bc0 0x0808a2b06cc306f0 0x84679fc3f71c3f00 0x2119e7f0fdc70fc0

def z129 : W := mkw 0x5fffa62c5162c56c 0x17ffe98b1458b15b 0xffffe63c79e3c7ff 0xfffff98f1e78f1ff

def z130 : W := mkw 0x4189240c4060c40c 0x1062490310183103 0x0b98601c08e1c01d 0x42e6180702387007

def z131 : W := mkw 0x53eba78971608549 0x14fae9e25c582152 0x83e187c071e00700 0x20f861f01c7801c0

def z132 : W := mkw 0xa0000a609fbe1bf8 0x2800029827ef86fe 0x200000000ffe3fff 0x0800000003ff8fff

def z133 : W := mkw 0x9ffffddb6e940091 0x27ffff76dba50024 0xdffffffff61c0000 0xf7fffffffd870000

def z134 : W := mkw 0x0c94759b60000001 0x03251d66d8000000 0x5c1e7ffff0000000 0xd7079ffffc000000

def z135 : W := mkw 0x203680b7b00b7b24 0x480da02dec02dec9 0x101f803ff003ff00 0x0407e00ffc00ffc0

def z136 : W := mkw 0x113f800000000000 0x044fe00000000000 0x101f800000000000 0x0407e00000000000

def z137 : W := mkw 0x0080240840000000 0x0020090210000000 0x4000663c70000000 0x1000198f1c000000

def z138 : W := mkw 0x3f7f8ae1bfdfbfe0 0x8fdfe2b86ff7eff8 0xffff9fe3ffffffe2 0xffffe7f8fffffff8

def z139 : W := mkw 0x51bfa62c516bf76c 0x946fe98b145afddb 0xfb9fe63c79e3ffff 0xfee7f98f1e78ffff

def z140 : W := mkw 0x1f7f809b6cd9b601 0x87dfe026db366d80 0xbfff803fffffff00 0xefffe00fffffffc0

def z141 : W := mkw 0x1ffff59b6c012001 0x07fffd66db004800 0xfffffffffe03f800 0xffffffffff80fe00

def z142 : W := mkw 0x1262800000981200 0x8498a00000260480 0x00600000001c0000 0x0018000000070000

def z143 : W := mkw 0x0c14501200000000 0x0305140480000000 0x5c1e783f80000000 0xd7079e0fe0000000

def z144 : W := mkw 0x4109000850408500 0x1042400214102140 0x0001800070000700 0x000060001c0001c0

def z145 : W := mkw 0x0ec07f40030400c0 0x03b01fd000c10030 0xefe07fc0071c00e2 0xfbf81ff001c70038

def z146 : W := mkw 0x0c1458160e016094 0x4305160583805825 0x6c18781c0e01c0ff 0xdb061e070380703f

def z147 : W := mkw 0x20228ae5b30e5be4 0x0808a2b96cc396f9 0xfc7fffffff1fffff 0xff1fffffffc7ffff

def z148 : W := mkw 0x411d003ed043ed24 0x5047400fb410fb49 0x101f803ff003ff00 0x0407e00ffc00ffc0

def z149 : W := mkw 0x0080751a40000001 0x00201d4690000000 0x0000601c00000000 0x0000180700000000

def z150 : W := mkw 0x7ffffffff36edfed 0x1ffffffffcdbb7fb 0xffffffffffffffff 0xffffffffffffffff

def z151 : W := mkw 0x202288e1b20e1ba0 0x0808a2386c8386e8 0x146799e3f61e3f00 0x0519e678fd878fc0

def z152 : W := mkw 0x1f7fd0120cd9b600 0x87dff40483366d80 0xfffff83f8fffff00 0xfffffe0fe3ffffc0

def z153 : W := mkw 0xbffffffbffbe1bf9 0x2ffffffeffef86fe 0xfffffffffffe3fff 0xffffffffffff8fff

def z154 : W := mkw 0x8ed47d368eb368bc 0x63b51f4da3acda2f 0x7f9e783f8ee3f8ff 0xdfe79e0fe3b8fe3f

def z155 : W := mkw 0x8ec07f400fb400d8 0x23b01fd003ed0036 0x87e01fc007fc0000 0x21f807f001ff0000

def z156 : W := mkw 0x0000008120000000 0x0000002048000000 0x40001fe3f0000000 0x100007f8fc000000

def z157 : W := mkw 0x80000a400fb400d8 0x2000029003ed0036 0xe4601fc00ffc00ff 0xb91807f003ff003f

def z158 : W := mkw 0x60802eedf32649ec 0x18200bbb7cc9927b 0x40007ffff00000ff 0x10001ffffc00003f

def z159 : W := mkw 0x5ffff59f6060c40d 0x17fffd67d8183103 0xdffffffff8e1c01d 0xf7fffffffe387007

def z160 : W := mkw 0x202282a1b10a1b60 0x0808a0a86c4286d8 0xf0078623f1023fe2 0xbc01e188fc408ff8

def z161 : W := mkw 0x1f7f800000000000 0x07dfe00000000000 0x9fff800000000000 0xe7ffe00000000000

def z162 : W := mkw 0x4109002c5042c524 0x1042400b1410b149 0xbb99803c79e3c700 0xeee6600f1e78f1c0

def z163 : W := mkw 0x113f8036804bfe24 0xc44fe00da012ff89 0x101f803f8003ff00 0x0407e00fe000ffc0

def z164 : W := mkw 0x4189262c5162c56c 0x1062498b1458b15b 0xa381860079e3c7ff 0x28e061801e78f1ff

def z165 : W := mkw 0x0000519320000001 0x00001464c8000000 0x000019c380000000 0x00000670e0000000

def z166 : W := mkw 0x1f7f82201ddbb760 0x87dfe0880776edd8 0xffff86207fffffe2 0xffffe1881ffffff8

def z167 : W := mkw 0x012b800000489600 0x004ae00000122580 0xbfff80000fffff00 0xefffe00003ffffc0

def z168 : W := mkw 0x8ed47f400fb520d8 0x23b51fd003ed4836 0xfffe7fc00ffff8ff 0xffff9ff003fffe3f

def z169 : W := mkw 0x4189262c5122416c 0x1062498b1448905b 0xdb99e63c700000ff 0xf6e6798f1c00003f

def z170 : W := mkw 0x9fdd75000cf1a418 0xa7f75d40033c6906 0x0b98600008e1c01d 0x42e6180002387007

def z171 : W := mkw 0x1ffff59b60000001 0x07fffd66d8000000 0x0ffe79df80000000 0x43ff9e77e0000000

def z172 : W := mkw 0x1ffff59b60408401 0x07fffd66d8102100 0xfffffffff9e3c700 0xfffffffffe78f1c0

def z173 : W := mkw 0x1ffff59b6c993201 0x87fffd66db264c80 0xdffffffff61c3800 0xf7fffffffd870e00

def z174 : W := mkw 0x0c145836820248b4 0x4305160da080922d 0x5c1e783f800000ff 0xd7079e0fe000003f

def z175 : W := mkw 0x5fffa62c5dfbf76c 0x97ffe98b177efddb 0xffffe63c7fffffff 0xfffff98f1fffffff

def z176 : W := mkw 0x93eba7c961b40049 0x24fae9f2586d0012 0x83e187c071fc0000 0x20f861f01c7f0000

def z177 : W := mkw 0x1ffffdbfe20248b5 0x47ffff6ff880922d 0xdffffffff00000ff 0xf7fffffffc00003f

def z178 : W := mkw 0xc3c9276c51f6c56c 0x30f249db147db15b 0xfbf9e7fc79ffc7ff 0xfefe79ff1e7ff1ff

def z179 : W := mkw 0x0e4000000cd9b600 0x8390000003366d80 0xafe000000fffff00 0xebf8000003ffffc0

def z180 : W := mkw 0x0189240840408400 0x0062490210102100 0xfb99e63c79e3c700 0xfee6798f1e78f1c0

def z181 : W := mkw 0x1f7f80812cd9b600 0x87dfe0204b366d80 0xffff9fe3ffffff00 0xffffe7f8ffffffc0

def z182 : W := mkw 0x0c005a400f0400d0 0x0300169003c10034 0xec607fc00f1c00ff 0xfb181ff003c7003f

def z183 : W := mkw 0x80802e400fb400d8 0x20200b9003ed0036 0xeb8066000ffc00ff 0xfae0198003ff003f

def z184 : W := mkw 0xaee2ffc13fbc13d8 0x2bb8bff04fef04f6 0xefe1ffc07ffc07ff 0xfbf87ff01fff01ff

def z185 : W := mkw 0x010900000cd9b600 0x8042400003366d80 0xbb9980000fffff00 0xeee6600003ffffc0

def z186 : W := mkw 0x8ec07d400e940090 0x23b01f5003a50024 0xcfe07fc0061c0000 0xf3f81ff001870000

def z187 : W := mkw 0x00802e40032400c8 0x00200b9000c90032 0xefe07fc00ffc00ff 0xfbf81ff003ff003f

def z188 : W := mkw 0xaee2ffc1afbc1ad8 0x2bb8bff06bef06b6 0xefe67fc38ffc38ff 0xfbf99ff0e3ff0e3f

def z189 : W := mkw 0x0c1450160c016014 0x4305140583005805 0x5c1e783f8801c01d 0xd7079e0fe2007007

def z190 : W := mkw 0x2c36daf3bf0f3bf0 0x4b0db6bcefc3cefc 0xf4679fe3f71e3fe2 0xbd19e7f8fdc78ff8

def z191 : W := mkw 0x1f7f80000c900000 0x07dfe00003240000 0xbfff80000ffc0000 0xefffe00003ff0000

def z192 : W := mkw 0x3f7f80a1bcdbbf20 0x8fdfe0286f36efc8 0xbfff8023ffffff00 0xefffe008ffffffc0

def z193 : W := mkw 0x00228820820a1aa0 0x0008a208208286a8 0xf4679823871e3fe2 0xbd19e608e1c78ff8

def z194 : W := mkw 0x82c02f400fb400d8 0x20b00bd003ed0036 0xa3e007c00ffc00ff 0x28f801f003ff003f

def z195 : W := mkw 0x202282e1310e1360 0x0808a0b84c4384d8 0xf06187e0711e07e2 0xbc1861f81c4781f8

def z196 : W := mkw 0x00000a20930209e0 0x0000028824c08278 0xf4079e23f7023fe2 0xbd01e788fdc08ff8

def z197 : W := mkw 0x202288c1a20c1a80 0x0808a230688306a0 0x046619c3861c3800 0x01198670e1870e00

def z198 : W := mkw 0x1fdd751a40000001 0x07f75d4690000000 0xcff87fdc00000000 0xf3fe1ff700000000

def z199 : W := mkw 0x136b80000cd9b600 0x84dae00003366d80 0xa3e180000fffff00 0x28f8600003ffffc0

def z200 : W := mkw 0x20000a60930e1be0 0x0800029824c386f8 0x74061823871e3fe2 0x9d018608e1c78ff8

def z201 : W := mkw 0x8ee2ff400fbc12d8 0x23b8bfd003ef04b6 0xffe7ffc00ffe3fff 0xfff9fff003ff8fff

def z202 : W := mkw 0x41aba6ad7162c56c 0x106ae9ab5c58b15b 0xfffffffff9e3c7ff 0xfffffffffe78f1ff

def z203 : W := mkw 0x4189240c4060c40c 0x1062490310183103 0xdb99e63c78e1c01d 0xf6e6798f1e387007

def z204 : W := mkw 0x8e5459768e9768b4 0x6395165da3a5da2d 0x7c7e79ff8e1ff8ff 0xdf1f9e7fe387fe3f

def z205 : W := mkw 0x4d897e2c5f62c5fc 0x13625f8b17d8b17f 0xff99fe3c7fe3c7ff 0xffe67f8f1ff8f1ff

def z206 : W := mkw 0x8ed47f528fb528d8 0x63b51fd4a3ed4a36 0xefe67fc38ffc38ff 0xfbf99ff0e3ff0e3f

def z207 : W := mkw 0x20228ac1330c13c0 0x0808a2b04cc304f0 0xe4619fc0771c07e2 0xb91867f01dc701f8

def z208 : W := mkw 0x0109000000000000 0x0042400000000000 0x9b99800000000000 0xe6e6600000000000

def z209 : W := mkw 0x4189262c5162c56c 0x1062498b1458b15b 0x4b98663c78e1c0ff 0x52e6198f1e38703f

def z210 : W := mkw 0x9fdd751a4cb00019 0x27f75d46932c0006 0x0b98601c08e0001d 0x42e6180702380007

def z211 : W := mkw 0x0c1400000c012000 0x0305000003004800 0x0406000006003800 0x0101800001800e00

def z212 : W := mkw 0x1ffff59b60d89601 0x87fffd66d8362580 0xdffffffff1fc0700 0xf7fffffffc7f01c0

def z213 : W := mkw 0x313f80a1b04bbf20 0x8c4fe0286c12efc8 0x101f8023f003ff00 0x0407e008fc00ffc0

def z214 : W := mkw 0x0c1458368e0368b4 0x4305160da380da2d 0x4406783f860038ff 0x11019e0fe1800e3f

def z215 : W := mkw 0x8c947f768f2768fc 0x63251fdda3c9da3f 0x7c1e7fff8e03f8ff 0xdf079fffe380fe3f

def z216 : W := mkw 0x0e6280000c981200 0x0398a00003260480 0xbfe780000ffe3f00 0xeff9e00003ff8fc0

def z217 : W := mkw 0x8240014000940000 0x2090005000250000 0x006001c0001c0000 0x0018007000070000

def z218 : W := mkw 0x20000ae1b30609e0 0x080002b86cc18278 0xf0019fe3f10207e2 0xbc0067f8fc4081f8

def z219 : W := mkw 0x0080258960000001 0x0020096258000000 0x000007c070000000 0x000001f01c000000

def z220 : W := mkw 0x00807dbfe20248b5 0x40201f6ff880922d 0x40007ffff00000ff 0x10001ffffc00003f

def z221 : W := mkw 0x0c1450120c012010 0x4305140483004804 0x0000000000000000 0x0000000000000000

def z222 : W := mkw 0x1f7fd19b60000001 0x07dff466d8000000 0x147f99fff0000000 0x051fe67ffc000000

def z223 : W := mkw 0x41897e3ed362cdfc 0x50625f8fb4d8b37f 0xfb99fe3ff9e3c7ff 0xfee67f8ffe78f1ff

def z224 : W := mkw 0x8080274001240048 0x202009d000490012 0x000007c000000000 0x000001f000000000

def z225 : W := mkw 0x4d9d7e3edf63edfc 0x53675f8fb7d8fb7f 0xff9ffe3fffe3ffff 0xffe7ff8ffff8ffff

def z226 : W := mkw 0x400002241122416c 0x100000890448905b 0x00000000000000ff 0x000000000000003f

def z227 : W := mkw 0x0022808120000000 0x0008a02048000000 0x046619c380000000 0x01198670e0000000

def z228 : W := mkw 0x00000824820248a4 0x0000020920809229 0x7c1e783f8e03f8ff 0xdf079e0fe380fe3f

def z229 : W := mkw 0x8e405b400f9400d0 0x239016d003e50034 0xe4601fc0071c00e2 0xb91807f001c70038

def z230 : W := mkw 0x8ec07f400fb400d8 0x23b01fd003ed0036 0x2b8060000ffc00ff 0x4ae0180003ff003f

def z231 : W := mkw 0x001408368e0368b4 0x4005020da380da2d 0x301e003f8e03f8ff 0x0c07800fe380fe3f

def z232 : W := mkw 0x0c1458168e016894 0x43051605a3805a25 0x0c1e781f8e01f81d 0x43079e07e3807e07

def z233 : W := mkw 0x612b80adf04adf24 0x184ae02b7c12b7c9 0x101f803ff003ff00 0x0407e00ffc00ffc0

def z234 : W := mkw 0x0c1458128e012890 0x43051604a3804a24 0x0406180386003800 0x01018600e1800e00

def z235 : W := mkw 0x82c0274001b40048 0x20b009d0006d0012 0xebe067c009fc00ff 0xfaf819f0027f003f

def z236 : W := mkw 0x8e4059400e940090 0x2390165003a50024 0x6c6079c00e1c00ff 0xdb181e700387003f

def z237 : W := mkw 0x9ffff7db61b40049 0x27fffdf6d86d0012 0xdffffffff1fc0000 0xf7fffffffc7f0000

def z238 : W := mkw 0x1f7f808120000000 0x07dfe02048000000 0xdfff9fe3f0000000 0xf7ffe7f8fc000000

def z239 : W := mkw 0x0000020001200048 0x0000008000480012 0x2000000009e000ff 0x080000000278003f

def z240 : W := mkw 0x1e76d19320000001 0x079db464c8000000 0x5c7e79ff80000000 0xd71f9e7fe0000000

def z241 : W := mkw 0x8c807f400f2400d8 0x23201fd003c90036 0x6c007fc00e0000ff 0xdb001ff00380003f

def z242 : W := mkw 0x0ec07d000e000090 0x03b01f4003800024 0xefe07fc00e0000ff 0xfbf81ff00380003f

def z243 : W := mkw 0x0022800000081200 0x0008a00000020480 0x04660000061c3800 0x0119800001870e00

def z244 : W := mkw 0x410902241162c56c 0x104240890458b15b 0xbb99800009e3c7ff 0xeee660000278f1ff

def z245 : W := mkw 0x0c1400000c012000 0x0305000003004800 0x081800000801c000 0x4206000002007000

def z246 : W := mkw 0x8ec027400db40048 0x23b009d0036d0012 0xafe007c00ffc0000 0xebf801f003ff0000

def z247 : W := mkw 0x0c1458368e0368b4 0x4305160da380da2d 0x4818783f8801c0ff 0x52061e0fe200703f

def z248 : W := mkw 0x20228ae1b30e1be0 0x0808a2b86cc386f8 0x30078023f71e3fe2 0x0c01e008fdc78ff8

def z249 : W := mkw 0x0000022011020160 0x0000008804408058 0xf0018620710207e2 0xbc0061881c4081f8

def z250 : W := mkw 0x20000840820c1a80 0x08000210208306a0 0x00000000061c3800 0x0000000001870e00

def z251 : W := mkw 0x112b800000489600 0x844ae00000122580 0x0001800000000700 0x00006000000001c0

def z252 : W := mkw 0x4189262851628568 0x1062498a1458a15a 0xf381862071e207e2 0xbce061881c7881f8

def z253 : W := mkw 0x20000a60930609e0 0x0800029824c18278 0x00000000000000e2 0x0000000000000038

def z254 : W := mkw 0x8ed47f520fb400d8 0x23b51fd483ed0036 0xfffe7fff8ffc00ff 0xffff9fffe3ff003f

def z255 : W := mkw 0x4189242c4062c42c 0x1062490b1018b10b 0x7b98603c08e3c0ff 0xdee6180f0238f03f

def z256 : W := mkw 0x1fffa40840000000 0x07ffe90210000000 0xdfffe63c70000000 0xf7fff98f1c000000

def z257 : W := mkw 0x0c0058240e0240b4 0x030016090380902d 0x7c18783c0e03c0ff 0xdf061e0f0380f03f

def z258 : W := mkw 0x82c07f4003b400d8 0x20b01fd000ed0036 0xc3e07fc001fc00ff 0x30f81ff0007f003f

def z259 : W := mkw 0x20368af7b30f7be4 0x480da2bdecc3def9 0xf47f9ffff71fffe2 0xbd1fe7fffdc7fff8

def z260 : W := mkw 0xa2e2a7c131bc1348 0x28b8a9f04c6f04d2 0x83e187c071fc0700 0x20f861f01c7f01c0

def z261 : W := mkw 0x0014003680036824 0x4005000da000da09 0x781e603f8803f8ff 0xde07980fe200fe3f

def z262 : W := mkw 0x6dbffeffff6ffffc 0x5b6fffbfffdbffff 0xffffffffffffffff 0xffffffffffffffff

def z263 : W := mkw 0x1ffffdbfeedbfeb5 0xc7ffff6ffbb6ffad 0xffffffffffffffff 0xffffffffffffffff

def z264 : W := mkw 0x0000022011020160 0x0000008804408058 0x40000620700000e2 0x100001881c000038

def z265 : W := mkw 0x2e628ae1bf9e1be0 0x0b98a2b86fe786f8 0xffe79fe3fffe3fe2 0xfff9e7f8ffff8ff8

def z266 : W := mkw 0x400000040060c40c 0x1000000100183103 0x0000000008e1c01d 0x0000000002387007

def z267 : W := mkw 0x113f80000049b600 0x844fe00000126d80 0xb47f8000071fff00 0xad1fe00001c7ffc0

def z268 : W := mkw 0x20000ae1b30e1be0 0x080002b86cc386f8 0x60001fe3f71e3fe2 0x180007f8fdc78ff8

def z269 : W := mkw 0x1f5d00000cd9b600 0x87d7400003366d80 0x2b9800000fffff00 0x4ae6000003ffffc0

def z270 : W := mkw 0x00000824820248b4 0x400002092080922d 0x00000000000000ff 0x000000000000003f

def z271 : W := mkw 0xcfc97f485ff485d8 0x33f25fd217fd2176 0xefe1ffc07ffc07ff 0xfbf87ff01fff01ff

def z272 : W := mkw 0x8ec07fdb6fb400d9 0x23b01ff6dbed0036 0xefe07ffffffc00ff 0xfbf81fffffff003f

def z273 : W := mkw 0x0ec0759b60000001 0x03b01d66d8000000 0xcfe07ffff0000000 0xf3f81ffffc000000

def z274 : W := mkw 0x61aba6c9716c9748 0x186ae9b25c5b25d2 0x83e187c071fc0700 0x20f861f01c7f01c0

def z275 : W := mkw 0x20807ffbf30609e1 0x08201ffefcc18278 0x40007ffff00000e2 0x10001ffffc000038

def z276 : W := mkw 0x0d9d7c3ece0368b4 0x43675f0fb380da2d 0xff9ffe3ffe03f8ff 0xffe7ff8fff80fe3f

def z277 : W := mkw 0x1e54511200000001 0x0795144480000000 0x0000000000000000 0x0000000000000000

def z278 : W := mkw 0x0000501600004014 0x4000140580001005 0x0000601c0000001d 0x0000180700000007

def z279 : W := mkw 0x9fffffdb6ffdb6d9 0xa7fffff6dbff6db6 0xffffffffffffffff 0xffffffffffffffff

def z280 : W := mkw 0x0c36d8368e0b7ab4 0x430db60da382dead 0xfc7ff83f8f1fffff 0xff1ffe0fe3c7ffff

def z281 : W := mkw 0x1fdd759b60000001 0x07f75d66d8000000 0x4b987ffff0000000 0x52e61ffffc000000

def z282 : W := mkw 0x1fdd7d3ece0368b5 0x47f75f4fb380da2d 0x7f9e783f8e03f8ff 0xdfe79e0fe380fe3f

def z283 : W := mkw 0x02c0250000000000 0x00b0094000000000 0x83e007c000000000 0x20f801f000000000

def z284 : W := mkw 0x212b8ae1b34e9fe0 0x084ae2b86cd3a7f8 0xffff9fe3ffffffe2 0xffffe7f8fffffff8

def z285 : W := mkw 0x60a2aeedf32e5bec 0x1828abbb7ccb96fb 0xf467fffff71e3fff 0xbd19fffffdc78fff

def z286 : W := mkw 0x20228ae1bfdfbfe0 0x8808a2b86ff7eff8 0xf4679fe3ffffffe2 0xbd19e7f8fffffff8

def z287 : W := mkw 0x20228ae1b30e1be0 0x0808a2b86cc386f8 0x50079fe3f0023fe2 0x1401e7f8fc008ff8

def z288 : W := mkw 0x0000002400024024 0x0000000900009009 0x4000603c000000ff 0x1000180f0000003f

def z289 : W := mkw 0x1ffffdbfee0368b5 0x47ffff6ffb80da2d 0xfffffffffe03f8ff 0xffffffffff80fe3f

def z290 : W := mkw 0x0000003680024824 0x4000000da0009209 0x0000003f80000000 0x0000000fe0000000

def z291 : W := mkw 0x8000594002040090 0x2000165000810024 0x000019c000000000 0x0000067000000000

def z292 : W := mkw 0x1d3fd8bfee0368b5 0x474ff62ffb80da2d 0x7c1ff83ffe03f8ff 0xdf07fe0fff80fe3f

def z293 : W := mkw 0x1f6b80000cd89600 0x87dae00003362580 0xafe180000ffc0700 0xebf8600003ff01c0

def z294 : W := mkw 0x3f7f8ae1b30e1be0 0x0fdfe2b86cc386f8 0xffff9fe3f71e3fe2 0xffffe7f8fdc78ff8

def z295 : W := mkw 0x111d00000041a400 0x8447400000106900 0x001800000001c000 0x0006000000007000

def z296 : W := mkw 0x1e76d19320000001 0x079db464c8000000 0x046619c380000000 0x01198670e0000000

def z297 : W := mkw 0xc0000a641ff6c5fc 0x3000029907fdb17f 0x200000000fffc7ff 0x0800000003fff1ff

def z298 : W := mkw 0x3e768ae1bf9f3be0 0x8f9da2b86fe7cef8 0xf4679fe3f71e3fe2 0xbd19e7f8fdc78ff8

def z299 : W := mkw 0x0c0058248e0368b4 0x430016092380da2d 0x6c0078000e03f8ff 0xdb001e000380fe3f

def z300 : W := mkw 0x3f7f88c1aeddbe80 0x8fdfe2306bb76fa0 0xbfff99c38fffff00 0xefffe670e3ffffc0

def z301 : W := mkw 0x11bfa49b60000001 0x046fe926d8000000 0xdb9fe63ff0000000 0xf6e7f98ffc000000

def z302 : W := mkw 0x1fffa5896cd9b601 0x87ffe9625b366d80 0xbfff87c07fffff00 0xefffe1f01fffffc0

def z303 : W := mkw 0x82c0250000b00008 0x20b00940002c0002 0x0380000000e00000 0x00e0000000380000

def z304 : W := mkw 0x0000000400004004 0x0000000100001001 0x0818601c0801c01d 0x4206180702007007

def z305 : W := mkw 0x13eba58960000001 0x04fae96258000000 0xdbf9e7fc70000000 0xf6fe79ff1c000000

def z306 : W := mkw 0x0080260001200048 0x0020098000480012 0x40006600000000ff 0x100019800000003f

def z307 : W := mkw 0x0000022011020160 0x0000008804408058 0x20000000010207e2 0x08000000004081f8

def z308 : W := mkw 0x0c1458328e0328b0 0x4305160ca380ca2c 0x74061823860238e2 0x9d018608e1808e38

def z309 : W := mkw 0x1f7f8a400fddb6c0 0x87dfe29003f76db0 0xffff9fc00fffffe2 0xffffe7f003fffff8

def z310 : W := mkw 0x0014001200000000 0x0005000480000000 0x101e003f80000000 0x0407800fe0000000

def z311 : W := mkw 0x0022808120000000 0x0008a02048000000 0x806187c070000000 0x201861f01c000000

def z312 : W := mkw 0xdfffffff7ff6c5fd 0x37ffffffdffdb17f 0xffffffffffffc7ff 0xfffffffffffff1ff

def z313 : W := mkw 0x3ffffffbffdfbfe1 0x8ffffffefff7eff8 0xffffffffffffffe2 0xfffffffffffffff8

def z314 : W := mkw 0x202288c1a20c1a80 0x0808a230688306a0 0xd4679fe3f61c3800 0xb519e7f8fd870e00

def z315 : W := mkw 0x113f809b60000001 0x044fe026d8000000 0xd47f9ffff0000000 0xb51fe7fffc000000

def z316 : W := mkw 0x8e4059400e940090 0x2390165003a50024 0xafe019c00ffc0000 0xebf8067003ff0000

def z317 : W := mkw 0x1f7f80000c012000 0x07dfe00003004800 0xbfff80000e03f800 0xefffe0000380fe00

def z318 : W := mkw 0x0c1458000e012090 0x0305160003804824 0x7c1e78000e03f8ff 0xdf079e000380fe3f

def z319 : W := mkw 0x9e76d9400e9d3290 0xa79db65003a74ca4 0x046619c0061c3800 0x0119867001870e00

def z320 : W := mkw 0x1f7f80000049b600 0x87dfe00000126d80 0x9fff80000003ff00 0xe7ffe0000000ffc0

def z321 : W := mkw 0x8ec07d000eb00098 0x23b01f4003ac0026 0x6f8078000ee000ff 0xdbe01e0003b8003f

def z322 : W := mkw 0x0022800000081200 0x0008a00000020480 0x1007800000023f00 0x0401e00000008fc0

def z323 : W := mkw 0x0c1458128e012890 0x43051604a3804a24 0x3c1e18038e03f800 0xcf078600e380fe00

def z324 : W := mkw 0x20a2aee1b32e1be8 0x0828abb86ccb86fa 0xffe7ffe3fffe3fff 0xfff9fff8ffff8fff

def z325 : W := mkw 0x1f5d00000cd1a400 0x87d7400003346900 0x3f9e00000ee3f800 0xcfe7800003b8fe00

def z326 : W := mkw 0x80000a40032400d8 0x2000029000c90036 0x00000000000000ff 0x000000000000003f

def z327 : W := mkw 0x41aba62c516ad76c 0x106ae98b145ab5db 0xffffe63c7fffffff 0xfffff98f1fffffff

def z328 : W := mkw 0x4189242c5062c52c 0x1062490b1418b14b 0x1b99e03c78e3c71d 0x46e6780f1e38f1c7

def z329 : W := mkw 0x1f7f80000cd9b600 0x87dfe00003366d80 0x87e7800007fc3f00 0x21f9e00001ff0fc0

def z330 : W := mkw 0x1febf58960000001 0x07fafd6258000000 0xcfe1ffc070000000 0xf3f87ff01c000000

def z331 : W := mkw 0x000000000c993200 0x8000000003264c80 0x00000000061c3800 0x0000000001870e00

def z332 : W := mkw 0x20228a60930e1be0 0x0808a29824c386f8 0xb4678000071e3fe2 0xad19e00001c78ff8

def z333 : W := mkw 0x313f8ae1b34fbfe0 0x8c4fe2b86cd3eff8 0xf47f9fe3f71fffe2 0xbd1fe7f8fdc7fff8

def z334 : W := mkw 0x2c36d8b7be0b7bb4 0x4b0db62def82deed 0x7c1ff83ffe03ffff 0xdf07fe0fff80ffff

def z335 : W := mkw 0x3fffffffff0f7bf5 0x4fffffffffc3defd 0xffffffffff1fffff 0xffffffffffc7ffff

def z336 : W := mkw 0x0022808120000000 0x0008a02048000000 0x10078023f0000000 0x0401e008fc000000

def z337 : W := mkw 0x00000a40030400c0 0x0000029000c10030 0x20000000071c00e2 0x0800000001c70038

def z338 : W := mkw 0x2c145af7bf0769f4 0x4b0516bdefc1da7d 0x7c1e7ffffe03f8ff 0xdf079fffff80fe3f

def z339 : W := mkw 0x4000002c50024124 0x1000000b14009049 0x0000003c70000000 0x0000000f1c000000

def z340 : W := mkw 0x1f7fd8128ed9be90 0xc7dff604a3b66fa4 0xbfff98038fffff00 0xefffe600e3ffffc0

def z341 : W := mkw 0xcec07f641ff6c5fc 0x33b01fd907fdb17f 0xefe07fc00fffc7ff 0xfbf81ff003fff1ff

def z342 : W := mkw 0x13eba58960000001 0x04fae96258000000 0xd7e79fe3f0000000 0xb5f9e7f8fc000000

def z343 : W := mkw 0x8e400a400fb400d8 0x2390029003ed0036 0xafe000000ffc00ff 0xebf8000003ff003f

def z344 : W := mkw 0x1f7f80000cd9b600 0x87dfe00003366d80 0x0ffe00000efdf800 0x43ff800003bf7e00

def z345 : W := mkw 0x9ffff59b6cb00019 0x27fffd66db2c0006 0xdffffffff8e0001d 0xf7fffffffe380007

def z346 : W := mkw 0x3ffffffbf30609e1 0x0ffffffefcc18278 0xdffffffff00000e2 0xf7fffffffc000038

def z347 : W := mkw 0x1fdd751a40000001 0x07f75d4690000000 0xdb99e63c70000000 0xf6e6798f1c000000

def z348 : W := mkw 0x0c1450120c012000 0x0305140483004800 0x7c1e783f8e03f800 0xdf079e0fe380fe00

def z349 : W := mkw 0x8fc97f400ff484d8 0x23f25fd003fd2136 0xfff9ffc00fffc7ff 0xfffe7ff003fff1ff

def z350 : W := mkw 0x11bff59b60000001 0x046ffd66d8000000 0x501ffffff0000000 0x1407fffffc000000

def z351 : W := mkw 0x1f5d00000cd1a400 0x87d7400003346900 0xaff800000ffdc000 0xebfe000003ff7000

def z352 : W := mkw 0x9fffff768ffffefc 0xe7ffffdda3ffffbf 0xffffffff8fffffff 0xffffffffe3ffffff

def z353 : W := mkw 0xcec07f6c5fb641fc 0x33b01fdb17ed907f 0xefe07ffc7ffc00ff 0xfbf81fff1fff003f

def z354 : W := mkw 0xc3c9274851f48548 0x30f249d2147d2152 0x83e187c071fc0700 0x20f861f01c7f01c0

def z355 : W := mkw 0x1ef6f59b60000001 0x07bdbd66d8000000 0x44667ffff0000000 0x11199ffffc000000

def z356 : W := mkw 0x0ec026000db00048 0x03b00980036c0012 0xefe066000ffc00ff 0xfbf8198003ff003f

def z357 : W := mkw 0x0189759b60000001 0x00625d66d8000000 0xdb99fffff0000000 0xf6e67ffffc000000

def z358 : W := mkw 0x61aba6adf16adf6c 0x186ae9ab7c5ab7db 0xfb9fe63ff9e3ffff 0xfee7f98ffe78ffff

def z359 : W := mkw 0x0189240840000000 0x0062490210000000 0x0b98601c00000000 0x42e6180700000000

def z360 : W := mkw 0x41892e6c5366c5ec 0x10624b9b14d9b17b 0xfff9fffc7fffc7ff 0xfffe7fff1ffff1ff

def z361 : W := mkw 0x4d9d763e5162c56c 0x13675d8f9458b15b 0xff9ffe3ff9e3c7ff 0xffe7ff8ffe78f1ff

def z362 : W := mkw 0x0c0058000e000090 0x0300160003800024 0x0400180006000000 0x0100060001800000

def z363 : W := mkw 0x13ffa59b60000001 0x04ffe966d8000000 0x93ff87fff0000000 0x24ffe1fffc000000

def z364 : W := mkw 0x4080262c5122416c 0x1020098b1448905b 0xf001e63c710207ff 0xbc00798f1c4081ff

def z365 : W := mkw 0x2022808130081300 0x0808a0204c0204c0 0x0001800070000700 0x000060001c0001c0

def z366 : W := mkw 0x80807fdb632400d9 0x20201ff6d8c90036 0x40007ffff00000ff 0x10001ffffc00003f

def z367 : W := mkw 0x0c1400000cd9b600 0x8305000003366d80 0x3c1e00000fffff00 0xcf07800003ffffc0

def z368 : W := mkw 0x2c36d8d3ae0d3a90 0x4b0db634eb834ea4 0x046619c3861c3800 0x01198670e1870e00

def z369 : W := mkw 0x0d1d00000c41a400 0x0347400003106900 0xbf9f80000fe3ff00 0xefe7e00003f8ffc0

def z370 : W := mkw 0x0022800000000000 0x0008a00000000000 0x9467800000000000 0xa519e00000000000

def z371 : W := mkw 0x4fc9772c5162c56c 0x13f25dcb1458b15b 0xfff9fffc79e3c7ff 0xfffe7fff1e78f1ff

def z372 : W := mkw 0x0000000000000000 0x0000000000000000 0x3406000006023800 0x8d01800001808e00

def z373 : W := mkw 0x0189242c40024024 0x0062490b10009009 0xfb99e63c7803c0ff 0xfee6798f1e00f03f

def z374 : W := mkw 0x00005836820248b4 0x4000160da080922d 0x7406783f860238ff 0x9d019e0fe1808e3f

def z375 : W := mkw 0x1ffff5bf60024025 0x07fffd6fd8009009 0xfffffffff803c0ff 0xfffffffffe00f03f

def z376 : W := mkw 0x1e76d1932c993201 0x879db464cb264c80 0x046619c3861c3800 0x01198670e1870e00

def z377 : W := mkw 0x61892eedf366cdec 0x18624bbb7cd9b37b 0xfb99fffff9e3c7ff 0xfee67ffffe78f1ff

def z378 : W := mkw 0x9fffffdb632400d9 0x27fffff6d8c90036 0xdffffffff00000ff 0xf7fffffffc00003f

def z379 : W := mkw 0x1f7f800000d89600 0x87dfe00000362580 0x9fff800001fc0700 0xe7ffe000007f01c0

def z380 : W := mkw 0x612b8aedf34edfe4 0x184ae2bb7cd3b7f9 0xf47f9ffff71fffe2 0xbd1fe7fffdc7fff8

def z381 : W := mkw 0x80000a400ffdb6d8 0xa000029003ff6db6 0x200000000fffffff 0x0800000003ffffff

def z382 : W := mkw 0x8ec077000db00058 0x23b01dc0036c0016 0xeb80660009e000ff 0xfae019800278003f

def z383 : W := mkw 0x0c00500000000000 0x0300140000000000 0x4c00780000000000 0xd3001e0000000000

def z384 : W := mkw 0x0000002000020020 0x0000000800008008 0x70000020000200e2 0x9c00000800008038

def z385 : W := mkw 0x1f7fd8368e0368b4 0x47dff60da380da2d 0xfffff83f8e03f8ff 0xfffffe0fe380fe3f

def z386 : W := mkw 0x1f7fd19320000001 0x07dff464c8000000 0x9fff99c380000000 0xe7ffe670e0000000

def z387 : W := mkw 0x113f809b6049b601 0x844fe026d8126d80 0x101f803ff003ff00 0x0407e00ffc00ffc0

def z388 : W := mkw 0x0c947dbfee0368b5 0x43251f6ffb80da2d 0x7c1e7ffffe03f8ff 0xdf079fffff80fe3f

def z389 : W := mkw 0x1e76d8128e993a90 0xc79db604a3a64ea4 0x04661803861c3800 0x01198600e1870e00

def z390 : W := mkw 0xcfc9772c5df2c57c 0x33f25dcb177cb15f 0xfb99e63c79e3c7ff 0xfee6798f1e78f1ff

def z391 : W := mkw 0x1ffff5bfe0036825 0x47fffd6ff800da09 0xdffffffff003f800 0xf7fffffffc00fe00

def z392 : W := mkw 0x0e400a400f9400c0 0x0390029003e50030 0xefe01fc00ffc00e2 0xfbf807f003ff0038

def z393 : W := mkw 0x111d001a40000001 0x0447400690000000 0x0018001c00000000 0x0006000700000000

def z394 : W := mkw 0x9e76d9d32e940091 0x279db674cba50024 0x046619c3861c0000 0x01198670e1870000

def z395 : W := mkw 0x0000000000000000 0x0000000000000000 0x381800000803c000 0xce0600000200f000

def z396 : W := mkw 0x4080262c5162c56c 0x1020098b1458b15b 0x6000663c79e3c7ff 0x1800198f1e78f1ff

def z397 : W := mkw 0x9fffff400fb400d8 0x27ffffd003ed0036 0xffffffc00ffc00ff 0xfffffff003ff003f

def z398 : W := mkw 0x00005836820248b4 0x4000160da080922d 0x7818783f8803c0ff 0xde061e0fe200f03f

def z399 : W := mkw 0x313f80bbf00a1b21 0x0c4fe02efc0286c8 0x101f803ff0023f00 0x0407e00ffc008fc0

def z400 : W := mkw 0x0ed4751200000000 0x03b51d4480000000 0xdffe7fff80000000 0xf7ff9fffe0000000

def z401 : W := mkw 0x20228ae1b30e1be0 0x0808a2b86cc386f8 0x246619c3871e3fe2 0x09198670e1c78ff8

def z402 : W := mkw 0x1ffff51a40000001 0x07fffd4690000000 0x9fffe01c00000000 0xe7fff80700000000

def z403 : W := mkw 0xaec07fe1bfb609f8 0x2bb01ff86fed827e 0xefe07fe3fffc00ff 0xfbf81ff8ffff003f

def z404 : W := mkw 0x20000a60930e1be0 0x0800029824c386f8 0xf0018620771e3fe2 0xbc0061881dc78ff8

def z405 : W := mkw 0x8080750000200018 0x20201d4000080006 0x000060000000001d 0x0000180000000007

def z406 : W := mkw 0x1f7f80000cd9b600 0x87dfe00003366d80 0x147f8000061fff00 0x051fe0000187ffc0

def z407 : W := mkw 0x1262818120000001 0x0498a06048000000 0x006001c000000000 0x0018007000000000

def z408 : W := mkw 0x202282e1b10e1b60 0x0808a0b86c4386d8 0x906787e3f11e3f00 0x2419e1f8fc478fc0

def z409 : W := mkw 0x01aba48960000000 0x006ae92258000000 0xdffffffff0000000 0xf7fffffffc000000

def z410 : W := mkw 0x1fdd751e4c016015 0x47f75d4793005805 0x0b98601c0801c01d 0x42e6180702007007

def z411 : W := mkw 0x40000a249f63edfc 0x5000028927d8fb7f 0x200000000fe3ffff 0x0800000003f8ffff

def z412 : W := mkw 0x00000820820208a0 0x0000020820808228 0x20000000060238e2 0x0800000001808e38

def z413 : W := mkw 0x4189240840608408 0x1062490210182102 0x0380000000e00000 0x00e0000000380000

def z414 : W := mkw 0xae62dbe1bf9e1bf0 0x2b98b6f86fe786fc 0xf4679fe3f71e3fe2 0xbd19e7f8fdc78ff8

def z415 : W := mkw 0x3f7fdaf7bfdffff4 0xcfdff6bdeff7fffd 0xffffffffffffffff 0xffffffffffffffff

def z416 : W := mkw 0x0080750000000000 0x00201d4000000000 0x40007fc000000000 0x10001ff000000000

def z417 : W := mkw 0x1e76d8368e9b7ab4 0xc79db60da3a6dead 0x7c7e783f8e1ff8ff 0xdf1f9e0fe387fe3f

def z418 : W := mkw 0x4189260c4160c44c 0x1062498310583113 0xeb98661c09e1c0ff 0xfae619870278703f

def z419 : W := mkw 0x8ec07f608fb608f8 0x23b01fd823ed823e 0xffe67fe38ffe38ff 0xfff99ff8e3ff8e3f

def z420 : W := mkw 0x1ffff7bb71020161 0x07fffdeedc408058 0xfffffffff10207e2 0xfffffffffc4081f8

def z421 : W := mkw 0x8ec07f601fb601f8 0x23b01fd807ed807e 0xffe1ffe07ffe07ff 0xfff87ff81fff81ff

def z422 : W := mkw 0x8ec075000cb00018 0x23b01d40032c0006 0xafe060000ffc001d 0xebf8180003ff0007

def z423 : W := mkw 0x1f7f80000c993200 0x87dfe00003264c80 0x9fff8000061c3800 0xe7ffe00001870e00

def z424 : W := mkw 0x000000000c012000 0x0000000003004800 0x200000000e03f800 0x080000000380fe00

def z425 : W := mkw 0x8ee2ffc12fb400d8 0x23b8bff04bed0036 0xffe7ffe3fffc00ff 0xfff9fff8ffff003f

def z426 : W := mkw 0xa2e2afe1b3be1be8 0x28b8abf86cef86fa 0xf7e79fe3f7fe3fe2 0xbdf9e7f8fdff8ff8

def z427 : W := mkw 0x0109000840000000 0x0042400210000000 0x1019803c70000000 0x0406600f1c000000

def z428 : W := mkw 0xcfc97f4c4ff4c4dc 0x33f25fd313fd3137 0xeff87fdc0ffdc0ff 0xfbfe1ff703ff703f

def z429 : W := mkw 0x5ffffe3edffbfffc 0xd7ffff8fb7feffff 0xfffffe3fffffffff 0xffffff8fffffffff

def z430 : W := mkw 0x4080262c5122416c 0x1020098b1448905b 0x7818663c7803c0ff 0xde06198f1e00f03f

def z431 : W := mkw 0x1f7f80368cdbfe24 0xc7dfe00da336ff89 0xbfff803f8fffff00 0xefffe00fe3ffffc0

def z432 : W := mkw 0x00000a40030400c0 0x0000029000c10030 0x40001fc0000000e2 0x100007f000000038

def z433 : W := mkw 0x0ec0770001200048 0x03b01dc000480012 0xefe07fc009e000ff 0xfbf81ff00278003f

def z434 : W := mkw 0x5fdd751e4060c40d 0x17f75d4790183103 0x0b98601c08e1c01d 0x42e6180702387007

def z435 : W := mkw 0x82c02f4003b400c8 0x20b00bd000ed0032 0xe7e01fc007fc00e2 0xb9f807f001ff0038

def z436 : W := mkw 0x53eba60851f89748 0x94fae982147e25d2 0x83e1860071fc0700 0x20f861801c7f01c0

def z437 : W := mkw 0xc1897f6c5366c5fc 0x30625fdb14d9b17f 0xfb99fffc79e3c7ff 0xfee67fff1e78f1ff

def z438 : W := mkw 0x9f7f8a400ffdb6d8 0xa7dfe29003ff6db6 0xbfff80000fffffff 0xefffe00003ffffff

def z439 : W := mkw 0x0000002010020120 0x0000000804008048 0x1001802070020700 0x040060081c0081c0

def z440 : W := mkw 0x0000002080020820 0x0000000820008208 0x1006002380023800 0x04018008e0008e00

def z441 : W := mkw 0x8e5459528e952890 0x63951654a3a54a24 0x046619c3861c3800 0x01198670e1870e00

def z442 : W := mkw 0x1f7f80000cd9b600 0x87dfe00003366d80 0x1b9f800008e3ff00 0x46e7e0000238ffc0

def z443 : W := mkw 0x0189240840000000 0x0062490210000000 0x8381860070000000 0x20e061801c000000

def z444 : W := mkw 0x80807f76832648fc 0x60201fdda0c9923f 0x40007fff800000ff 0x10001fffe000003f

def z445 : W := mkw 0x002282a131020160 0x0008a0a84c408058 0xf4679fe3f10207e2 0xbd19e7f8fc4081f8

def z446 : W := mkw 0x1ffffd9b6e000091 0x07ffff66db800024 0xfffffffffe0000ff 0xffffffffff80003f

def z447 : W := mkw 0x0109000000408400 0x0042400000102100 0x0b98000008e1c000 0x42e6000002387000

def z448 : W := mkw 0x1f5d00000cd1a400 0x87d7400003346900 0xbb99800009e3c700 0xeee660000278f1c0

def z449 : W := mkw 0x0c0000000c000000 0x0300000003000000 0x2c0000000e000000 0xcb00000003800000

def z450 : W := mkw 0x000000040c016014 0x4000000103005805 0x000000000801c01d 0x0000000002007007

def z451 : W := mkw 0x41892e2cdf63edfc 0x50624b8b37d8fb7f 0xfb99e63c7fe3ffff 0xfee6798f1ff8ffff

def z452 : W := mkw 0x0c1458368edbfeb4 0xc305160da3b6ffad 0x7c1e783f8fffffff 0xdf079e0fe3ffffff

def z453 : W := mkw 0x3e7688c1ae9d3a80 0x8f9da2306ba74ea0 0x046619c3861c3800 0x01198670e1870e00

def z454 : W := mkw 0x513f80bf7042c525 0x144fe02fdc10b149 0x101f803ff003c700 0x0407e00ffc00f1c0

def z455 : W := mkw 0x1ef6f59320000001 0x07bdbd64c8000000 0xcfe67fc380000000 0xf3f99ff0e0000000

def z456 : W := mkw 0x400002241162c56c 0x100000890458b15b 0x7818603c09e3c7ff 0xde06180f0278f1ff

def z457 : W := mkw 0x00228220110a1360 0x0008a088044284d8 0xf4678620771e3fe2 0xbd19e1881dc78ff8

def z458 : W := mkw 0x4189262c5162c56c 0x1062498b1458b15b 0x5019e63c7003c7ff 0x1406798f1c00f1ff

def z459 : W := mkw 0x00228a40030c12c0 0x0008a29000c304b0 0xf4679fc0071e3fe2 0xbd19e7f001c78ff8

def z460 : W := mkw 0x0080240000200008 0x0020090000080002 0x0b80600008e0001d 0x42e0180002380007

def z461 : W := mkw 0x1f7f80000cd9b600 0x87dfe00003366d80 0x8bf9800009fdc700 0x62fe6000027f71c0

def z462 : W := mkw 0x1f7fd0160cd9f614 0xc7dff40583367d85 0xbfffe01c0fffff1d 0xeffff80703ffffc7

def z463 : W := mkw 0x5fdd262c5df3e56c 0x97f7498b177cf95b 0xfb99e63c79e3c7ff 0xfee6798f1e78f1ff

def z464 : W := mkw 0x0f4900000cd08400 0x03d2400003342100 0xbff980000fffc700 0xeffe600003fff1c0

def z465 : W := mkw 0x408077bf7122416d 0x10201defdc48905b 0x40007ffff00000ff 0x10001ffffc00003f

def z466 : W := mkw 0x0c145a369f0369f4 0x4305168da7c0da7d 0xfc1ffe3fff03ffff 0xff07ff8fffc0ffff

def z467 : W := mkw 0x00228ac1230400c0 0x0008a2b048c10030 0xf4679fe3f71c00e2 0xbd19e7f8fdc70038

def z468 : W := mkw 0x1e76d19320000001 0x079db464c8000000 0xd4679fe3f0000000 0xb519e7f8fc000000

def z469 : W := mkw 0x4109000c4040c404 0x1042400310103101 0x0018001c0001c000 0x0006000700007000

def z470 : W := mkw 0x136b800000000000 0x04dae00000000000 0x83e1800000000000 0x20f8600000000000

def z471 : W := mkw 0xa0a2ffe1b32e1bf8 0x2828bff86ccb86fe 0xf467ffe3f71e3fff 0xbd19fff8fdc78fff

def z472 : W := mkw 0x1ffff59b60000001 0x07fffd66d8000000 0x1b9fe03ff0000000 0x46e7f80ffc000000

def z473 : W := mkw 0x1ffffd9bee012891 0x47ffff66fb804a24 0xdffffffff6003800 0xf7fffffffd800e00

def z474 : W := mkw 0x0109000000408400 0x0042400000102100 0x101980000003c700 0x040660000000f1c0

def z475 : W := mkw 0x61892e6cd36edfec 0x18624b9b34dbb7fb 0xfb99e63c7fffffff 0xfee6798f1fffffff

def z476 : W := mkw 0x1349000000d08400 0x84d2400000342100 0x0380000000e00000 0x00e0000000380000

def z477 : W := mkw 0x4189260c5160c54c 0x1062498314583153 0x8b99e61c79e1c71d 0x62e679871e7871c7

def z478 : W := mkw 0x113f80000049b600 0x844fe00000126d80 0xbb9f800009e3ff00 0xeee7e0000278ffc0

def z479 : W := mkw 0x408026241162c56c 0x102009890458b15b 0xeb80660009e3c7ff 0xfae019800278f1ff

def z480 : W := mkw 0x4189242c5042c524 0x1062490b1410b149 0xdb99e63c7003c700 0xf6e6798f1c00f1c0

def z481 : W := mkw 0x2c22dae1bf0e1bf0 0x0b08b6b86fc386fc 0xfc67ffe3ff1e3fff 0xff19fff8ffc78fff

def z482 : W := mkw 0x13eba58960d89601 0x84fae96258362580 0x83e187c071fc0700 0x20f861f01c7f01c0

def z483 : W := mkw 0x000000000049b600 0x8000000000126d80 0x000000000003ff00 0x000000000000ffc0

def z484 : W := mkw 0x5f7f82241dfbf76c 0x97dfe089077efddb 0xbfff80000fffffff 0xefffe00003ffffff

def z485 : W := mkw 0x4109022c5142c564 0x1042408b1450b159 0xf019863c7103c7e2 0xbc06618f1c40f1f8

def z486 : W := mkw 0x1f7f80000cd1a400 0x87dfe00003346900 0x9fff800008e1c000 0xe7ffe00002387000

def z487 : W := mkw 0x20000ae1b30609e0 0x080002b86cc18278 0xe4601fe3f71c00e2 0xb91807f8fdc70038

def z488 : W := mkw 0x313f8afbf30e1be1 0x0c4fe2befcc386f8 0xf47f9ffff71e3fe2 0xbd1fe7fffdc78ff8

def z489 : W := mkw 0x4d1d583ede43edb4 0x5347560fb790fb6d 0x7c1ff83ffe03ffff 0xdf07fe0fff80ffff

def z490 : W := mkw 0x0c14503600024024 0x0305140d80009009 0x7c1e783f8803c0ff 0xdf079e0fe200f03f

def z491 : W := mkw 0x000000000cd1a400 0x8000000003346900 0x0000000008e1c000 0x0000000002387000

def z492 : W := mkw 0x0c1408208e0328a0 0x030502082380ca28 0x7c1e18238e03f8e2 0xdf078608e380fe38

def z493 : W := mkw 0x8ed47f560fb560dc 0x63b51fd583ed5837 0xeff87fdc0ffdc0ff 0xfbfe1ff703ff703f

def z494 : W := mkw 0x4080240c4020400c 0x1020090310081003 0x0000601c0000001d 0x0000180700000007

def z495 : W := mkw 0x8c145a768fb768fc 0x6305169da3edda3f 0x7c1e783f8ffff8ff 0xdf079e0fe3fffe3f

def z496 : W := mkw 0x1e5400000c912000 0x8795000003244800 0x0000000000000000 0x0000000000000000

def z497 : W := mkw 0x0ec0750000000000 0x03b01d4000000000 0x0b80600000000000 0x42e0180000000000

def z498 : W := mkw 0x0c1458128e012890 0x43051604a3804a24 0x5c1e783f86003800 0xd7079e0fe1800e00

def z499 : W := mkw 0x0c1458368e0368b4 0x4305160da380da2d 0x141e183f8603f800 0x0507860fe180fe00

def z500 : W := mkw 0x1d3fd8368e4bfeb4 0xc74ff60da392ffad 0x7c1ff83f8e03ffff 0xdf07fe0fe380ffff

def z501 : W := mkw 0x0fc9750840000000 0x03f25d4210000000 0xdff9fffc70000000 0xf7fe7fff1c000000

def z502 : W := mkw 0x8000024001b40048 0x20000090006d0012 0x0000000001fc0000 0x00000000007f0000

def z503 : W := mkw 0x0000024001040040 0x0000009000410010 0x806007c0011c0000 0x201801f000470000

def z504 : W := mkw 0x20228ae1b30609e0 0x0808a2b86cc18278 0xd4679fe3f00000e2 0xb519e7f8fc000038

def z505 : W := mkw 0x800000000cb00018 0x20000000032c0006 0x0000000008e0001d 0x0000000002380007

def z506 : W := mkw 0x80807f400fb400d8 0x20201fd003ed0036 0x60007fc00ffc00ff 0x18001ff003ff003f

def z507 : W := mkw 0x4189240c4060c40c 0x1062490310183103 0xbb99e01c09e3c71d 0xeee678070278f1c7

def z508 : W := mkw 0x0e4000000c900000 0x0390000003240000 0x04600000061c0000 0x0118000001870000

def z509 : W := mkw 0x8fc97f484fb400d8 0x23f25fd213ed0036 0xfff9fffc7ffc00ff 0xfffe7fff1fff003f

def z510 : W := mkw 0x0014001280012800 0x40050004a0004a00 0x0006000380003800 0x00018000e0000e00

def z511 : W := mkw 0x21abaee9f30e1be0 0x086aebba7cc386f8 0xfffffffff71e3fe2 0xfffffffffdc78ff8

def z512 : W := mkw 0x9fffffffefb768fd 0x67fffffffbedda3f 0xfffffffffffff8ff 0xfffffffffffffe3f

def z513 : W := mkw 0x0000022411024164 0x0000008904409059 0xf819e63c7903c7ff 0xfe06798f1e40f1ff

def z514 : W := mkw 0x4189262c5162c56c 0x1062498b1458b15b 0x2b98601c09e3c7ff 0x4ae618070278f1ff

def z515 : W := mkw 0x8c005a400fb400d8 0x2300169003ed0036 0x6c0078000ffc00ff 0xdb001e0003ff003f

def z516 : W := mkw 0x1d3fd09b60000001 0x074ff426d8000000 0x5c1ff83ff0000000 0xd707fe0ffc000000

def z517 : W := mkw 0x010900240042c424 0x004240090010b109 0xfb99e03c09e3c7ff 0xfee6780f0278f1ff

def z518 : W := mkw 0x0c0050000c000010 0x0300140003000004 0x080060000800001d 0x4200180002000007

def z519 : W := mkw 0x3ffff7db710c1341 0x0ffffdf6dc4304d0 0xdffffffff11c0700 0xf7fffffffc4701c0

def z520 : W := mkw 0x1ffff59b6cd1a401 0x87fffd66db346900 0xdffffffff8e1c000 0xf7fffffffe387000

def z521 : W := mkw 0x1f7f809b60000001 0x07dfe026d8000000 0x9fff803ff0000000 0xe7ffe00ffc000000

def z522 : W := mkw 0xa0228ae1bfbe1bf8 0x2808a2b86fef86fe 0xf4679fe3fffe3fff 0xbd19e7f8ffff8fff

def z523 : W := mkw 0xefebffedfffedffc 0x3bfafffb7fffb7ff 0xffffffffffffffff 0xffffffffffffffff

def z524 : W := mkw 0x513f802c504bf724 0x944fe00b1412fdc9 0x101f803c7003ff00 0x0407e00f1c00ffc0

def z525 : W := mkw 0x1036800000093200 0x840da00000024c80 0x0006000000003800 0x0001800000000e00

def z526 : W := mkw 0x400000241042c524 0x100000090410b149 0x000000000003c700 0x000000000000f1c0

def z527 : W := mkw 0x0c14503680036824 0x4305140da000da09 0x5c1e783f8003f800 0xd7079e0fe000fe00

def z528 : W := mkw 0x4d9d741e4c61e41c 0x53675d0793187907 0x0b98601c08e1c01d 0x42e6180702387007

def z529 : W := mkw 0x80000a648fb768fc 0x6000029923edda3f 0x200000000ffff8ff 0x0800000003fffe3f

def z530 : W := mkw 0x20228ac1a30c1ac0 0x0808a2b068c306b0 0xe4661fc3871c38e2 0xb91987f0e1c70e38

def z531 : W := mkw 0x80807f40032400d8 0x20201fd000c90036 0xe4607fc0071c00ff 0xb9181ff001c7003f

def z532 : W := mkw 0x0189260001608448 0x0062498000582112 0xfb99e60009e3c7ff 0xfee679800278f1ff

def z533 : W := mkw 0x1fffa4084cd9b600 0x87ffe90213366d80 0xffffe63c7fffff00 0xfffff98f1fffffc0

def z534 : W := mkw 0x0000084002040080 0x0000021000810020 0x046019c0061c0000 0x0118067001870000

def z535 : W := mkw 0x0000020001000040 0x0000008000400010 0xe0000600010000e2 0xb800018000400038

def z536 : W := mkw 0x2c368ae1bf0f3be0 0x0b0da2b86fc3cef8 0xfc7f9fe3ff1fffe2 0xff1fe7f8ffc7fff8

def z537 : W := mkw 0x8ec07f648fb768fc 0x63b01fd923edda3f 0xefe07fc00ffff8ff 0xfbf81ff003fffe3f

def z538 : W := mkw 0x20000a60930e1be0 0x0800029824c386f8 0xe4601fc0071e3fe2 0xb91807f001c78ff8

def z539 : W := mkw 0x5f7f802c5cdbf724 0x97dfe00b1736fdc9 0xbfff803c7fffff00 0xefffe00f1fffffc0

def z540 : W := mkw 0x1f5d50160cd1e414 0xc7d7540583347905 0x0b98601c08e1c01d 0x42e6180702387007

def z541 : W := mkw 0x9ef6ff400fbd32d8 0xa7bdbfd003ef4cb6 0xefe67fc00ffc38ff 0xfbf99ff003ff0e3f

def z542 : W := mkw 0x002288a1a20208a0 0x0008a22868808228 0xf4679fe3f60238e2 0xbd19e7f8fd808e38

def z543 : W := mkw 0x1e7680000cd9b600 0x879da00003366d80 0x246600000fffff00 0x0919800003ffffc0

def z544 : W := mkw 0x4189260851608548 0x1062498214582152 0xdb99e63c71e00700 0xf6e6798f1c7801c0

def z545 : W := mkw 0x20228ae1b30e1be0 0x0808a2b86cc386f8 0x44661fe3f61c38e2 0x111987f8fd870e38

def z546 : W := mkw 0x5fffa40c4cf9f60c 0x97ffe903133e7d83 0xbfffe01c0fffff1d 0xeffff80703ffffc7

def z547 : W := mkw 0x1ffff5000cd9b600 0x87fffd4003366d80 0xffffffc00fffff00 0xfffffff003ffffc0

def z548 : W := mkw 0x3f7f82c13dddb740 0x8fdfe0b04f776dd0 0xbfff87c07fffff00 0xefffe1f01fffffc0

def z549 : W := mkw 0x0189262851020160 0x0062498a14408058 0xfb99e63c710207e2 0xfee6798f1c4081f8

def z550 : W := mkw 0x800008400e940090 0x2000021003a50024 0x00000000061c0000 0x0000000001870000

def z551 : W := mkw 0x51bfa6bf7162c56d 0x146fe9afdc58b15b 0xfb9fe63ff9e3c7ff 0xfee7f98ffe78f1ff

def z552 : W := mkw 0x9fffa7400dfdb648 0xa7ffe9d0037f6d92 0xbfff87c00fffff00 0xefffe1f003ffffc0

def z553 : W := mkw 0x2c145a769f0f7bf4 0x4b05169da7c3defd 0x7c1e783f8f1fffff 0xdf079e0fe3c7ffff

def z554 : W := mkw 0x113f80000cd9b600 0x844fe00003366d80 0x301f80000fffff00 0x0c07e00003ffffc0

def z555 : W := mkw 0x5ffff5bf7042c525 0x17fffd6fdc10b149 0xdffffffff003c700 0xf7fffffffc00f1c0

def z556 : W := mkw 0x0000080002000080 0x0000020000800020 0x64001800060000e2 0x9900060001800038

def z557 : W := mkw 0x7fffaeedffffffec 0x9fffebbb7ffffffb 0xffffffffffffffff 0xffffffffffffffff

def z558 : W := mkw 0x60228ae5b36edfec 0x1808a2b96cdbb7fb 0xf4679fe3ffffffff 0xbd19e7f8ffffffff

def z559 : W := mkw 0x53eba7ad7162c56d 0x14fae9eb5c58b15b 0xfbf9e7fc79e3c7ff 0xfefe79ff1e78f1ff

def z560 : W := mkw 0x8ec07f640fb640fc 0x23b01fd903ed903f 0xfff87ffc0fffc0ff 0xfffe1fff03fff03f

def z561 : W := mkw 0x400002241dfbf76c 0x90000089077efddb 0x200000000fffffff 0x0800000003ffffff

def z562 : W := mkw 0x80807f40032400d8 0x20201fd000c90036 0xeb807fc009e000ff 0xfae01ff00278003f

def z563 : W := mkw 0x1036809320000001 0x040da024c8000000 0x0006000380000000 0x00018000e0000000

def z564 : W := mkw 0x1e7680000c993200 0x879da00003264c80 0xafe600000ffc3800 0xebf9800003ff0e00

def z565 : W := mkw 0x4d9d262c5d63e56c 0x1367498b1758f95b 0xff9fe63c7fe3ffff 0xffe7f98f1ff8ffff

def z566 : W := mkw 0x0000000000000000 0x0000000000000000 0x5818603c00000000 0xd606180f00000000

def z567 : W := mkw 0x0000002400024024 0x0000000900009009 0x1018003c0003c000 0x0406000f0000f000

def z568 : W := mkw 0x202288a1b20a1ba0 0x0808a2286c8286e8 0x74079823f6023fe2 0x9d01e608fd808ff8

def z569 : W := mkw 0xcfc9750c4cf0c41c 0x33f25d43133c3107 0x0b98601c08e1c01d 0x42e6180702387007

def z570 : W := mkw 0x0e4058000e900090 0x0390160003a40024 0xefe078000ffc00ff 0xfbf81e0003ff003f

def z571 : W := mkw 0x0240000000900000 0x0090000000240000 0x83e0000001fc0000 0x20f80000007f0000

def z572 : W := mkw 0x4080260851200148 0x1020098214480052 0x0000060070000000 0x000001801c000000

def z573 : W := mkw 0x9febff400ffc96d8 0xa7faffd003ff25b6 0xefe1ffc00ffc07ff 0xfbf87ff003ff01ff

def z574 : W := mkw 0x00000a60830608e0 0x0000029820c18238 0xf4661fe3871e38e2 0xbd1987f8e1c78e38

def z575 : W := mkw 0x000058368e0368b4 0x4000160da380da2d 0x6000783f8e03f8ff 0x18001e0fe380fe3f

def z576 : W := mkw 0x20005af7b30649f4 0x480016bdecc1927d 0x40007ffff00000ff 0x10001ffffc00003f

def z577 : W := mkw 0x0d1d58368e43ecb4 0x4347560da390fb2d 0xff9ff83f8fe3ffff 0xffe7fe0fe3f8ffff

def z578 : W := mkw 0x9febffc96fb400d9 0x27fafff25bed0036 0xefe1ffc07ffc00ff 0xfbf87ff01fff003f

def z579 : W := mkw 0x1f7f88208edbbea0 0x87dfe20823b6efa8 0xffff98238fffffe2 0xffffe608e3fffff8

def z580 : W := mkw 0xaef6fff7bfbf7bfc 0x6bbdbffdefefdeff 0xffffffffffffffff 0xffffffffffffffff

def z581 : W := mkw 0x0e40000000000000 0x0390000000000000 0x8fe0000000000000 0xe3f8000000000000

def z582 : W := mkw 0x0080240000000000 0x0020090000000000 0xcb80660000000000 0xf2e0198000000000

def z583 : W := mkw 0x4189260851608548 0x1062498214582152 0xbb99860079e3c700 0xeee661801e78f1c0

def z584 : W := mkw 0x33ebafe9f30e1be1 0x0cfaebfa7cc386f8 0xf7e79fe3f71e3fe2 0xbdf9e7f8fdc78ff8

def z585 : W := mkw 0x0c1450160c016014 0x4305140583005805 0x3c1e601c0e03f81d 0xcf0798070380fe07

def z586 : W := mkw 0x1ffff79b61200049 0x07fffde6d8480012 0xfffffffff9e000ff 0xfffffffffe78003f

def z587 : W := mkw 0x9f7fd9400eddb690 0xa7dff65003b76da4 0xbfff99c00fffff00 0xefffe67003ffffc0

def z588 : W := mkw 0x0022800000081200 0x0008a00000020480 0x80618000011c0700 0x20186000004701c0

def z589 : W := mkw 0x0000000000000000 0x0000000000000000 0x5406182380000000 0x95018608e0000000

def z590 : W := mkw 0x40807e3ed32249fc 0x50201f8fb4c8927f 0x40007e3ff00000ff 0x10001f8ffc00003f

def z591 : W := mkw 0x8ec07f400fb400d8 0x23b01fd003ed0036 0x4b807fc008e000ff 0x52e01ff00238003f

def z592 : W := mkw 0xae62d9c1ae9c1a90 0x2b98b6706ba706a4 0x046619c3861c3800 0x01198670e1870e00

def z593 : W := mkw 0x9ffff5000cf9b618 0xa7fffd40033e6d86 0xbfffe0000fffff1d 0xeffff80003ffffc7

def z594 : W := mkw 0x1fffa6000df9b648 0x87ffe980037e6d92 0xffffe6000fffffff 0xfffff98003ffffff

def z595 : W := mkw 0x202282c1310c1340 0x0808a0b04c4304d0 0xb46787c0771e3f00 0xad19e1f01dc78fc0

def z596 : W := mkw 0x113f80bfe0036825 0x444fe02ff800da09 0x101f803ff003f800 0x0407e00ffc00fe00

def z597 : W := mkw 0x000008248edbfeb4 0xc000020923b6ffad 0x200000000fffffff 0x0800000003ffffff

def z598 : W := mkw 0x4000020011608548 0x1000008004582152 0x0000000001e00700 0x00000000007801c0

def z599 : W := mkw 0x0000020011000140 0x0000008004400050 0x8001860071000700 0x200061801c4001c0

def z600 : W := mkw 0x0000000000081200 0x0000000000020480 0x20000000071e3f00 0x0800000001c78fc0

def z601 : W := mkw 0x0c1400240c036024 0x030500090300d809 0x7c1e603c0e03f8ff 0xdf07980f0380fe3f

def z602 : W := mkw 0x3f7f8a609fdfbfe0 0x8fdfe29827f7eff8 0xbfff80000fffffe2 0xefffe00003fffff8

def z603 : W := mkw 0x1f7fd01200000000 0x07dff40480000000 0xdffff83f80000000 0xf7fffe0fe0000000

def z604 : W := mkw 0x8ec07f768fb648fc 0x63b01fdda3ed923f 0xefe07fff8ffc00ff 0xfbf81fffe3ff003f

def z605 : W := mkw 0x137f800000d9b600 0x84dfe00000366d80 0x93ff800001ffff00 0x24ffe000007fffc0

def z606 : W := mkw 0x0c1400368c036824 0x4305000da300da09 0x3c1e003f8e03f800 0xcf07800fe380fe00

def z607 : W := mkw 0x136b800000d89600 0x84dae00000362580 0xb7e7800007fe3f00 0xadf9e00001ff8fc0

def z608 : W := mkw 0x0c1450360c036034 0x4305140d8300d80d 0x7818603c0803c0ff 0xde06180f0200f03f

def z609 : W := mkw 0x0000002480036824 0x400000092000da09 0x000000000003f800 0x000000000000fe00

def z610 : W := mkw 0x8ec0774001b40048 0x23b01dd0006d0012 0xcfe07fc001fc0000 0xf3f81ff0007f0000

def z611 : W := mkw 0x4189262c5162c56c 0x1062498b1458b15b 0x9399863c71e3c700 0x24e6618f1c78f1c0

def z612 : W := mkw 0x200000a1b0020920 0x080000286c008248 0x00000023f0000000 0x00000008fc000000

def z613 : W := mkw 0x4fc9262c5df2c56c 0x13f2498b177cb15b 0xfff9e63c7fffc7ff 0xfffe798f1ffff1ff

def z614 : W := mkw 0x0c0058368e0248b4 0x4300160da380922d 0x6c00783f8e0000ff 0xdb001e0fe380003f

def z615 : W := mkw 0x4189262c5dfbf76c 0x9062498b177efddb 0xfb99e63c7fffffff 0xfee6798f1fffffff

def z616 : W := mkw 0x5ffff7bf7122416d 0x17fffdefdc48905b 0xdffffffff00000ff 0xf7fffffffc00003f

def z617 : W := mkw 0xc0807f6c532641fc 0x30201fdb14c9907f 0x40007ffc700000ff 0x10001fff1c00003f

def z618 : W := mkw 0x0014000000012000 0x0005000000004800 0x101e00000003f800 0x040780000000fe00

def z619 : W := mkw 0x20000240110c1340 0x08000090044304d0 0x00000000011c0700 0x00000000004701c0

def z620 : W := mkw 0x0c1458120e000090 0x0305160483800024 0x7c1e783f8e0000ff 0xdf079e0fe380003f

def z621 : W := mkw 0x0c947e368f2368fc 0x43251f8da3c8da3f 0xff9e7e3f8fe3f8ff 0xffe79f8fe3f8fe3f

def z622 : W := mkw 0x2c36daf3b30e1be0 0x0b0db6bcecc386f8 0xfc7ffffff71e3fe2 0xff1ffffffdc78ff8

def z623 : W := mkw 0x61abaee9f36e9fe8 0x186aebba7cdba7fa 0xf7e79fe3f7fe3fe2 0xbdf9e7f8fdff8ff8

def z624 : W := mkw 0x33eba7c9710c1341 0x0cfae9f25c4304d0 0x83e187c0711c0700 0x20f861f01c4701c0

def z625 : W := mkw 0x0000080082000880 0x0000020020800220 0x0406180386003800 0x01018600e1800e00

def z626 : W := mkw 0x0ed47d368e0368b4 0x43b51f4da380da2d 0xfffe7fff8e03f8ff 0xffff9fffe380fe3f

def z627 : W := mkw 0x1fffffdb630400c1 0x07fffff6d8c10030 0xfffffffff71c00e2 0xfffffffffdc70038

def z628 : W := mkw 0x0000580002000090 0x0000160000800024 0x40007800000000ff 0x10001e000000003f

def z629 : W := mkw 0x1ffff59b60000001 0x07fffd66d8000000 0x8bf9e7dc70000000 0x62fe79f71c000000

def z630 : W := mkw 0x008026240122406c 0x002009890048901b 0xfb98663c09e3c0ff 0xfee6198f0278f03f

def z631 : W := mkw 0x1e7680000c993200 0x879da00003264c80 0xb4678000071e3f00 0xad19e00001c78fc0

def z632 : W := mkw 0x0000581282000890 0x40001604a0800224 0x0000180380000000 0x00000600e0000000

def z633 : W := mkw 0x1f7f88248edbfeb4 0xc7dfe20923b6ffad 0xbfff80000fffffff 0xefffe00003ffffff

def z634 : W := mkw 0x41892e2cd362cdec 0x10624b8b34d8b37b 0xff9ffe3fffe3ffff 0xffe7ff8ffff8ffff

def z635 : W := mkw 0x8ed475160cb1601c 0x63b51d45832c5807 0x0b98601c08e1c01d 0x42e6180702387007

def z636 : W := mkw 0x0000000000000000 0x0000000000000000 0xa4600000071c0000 0xa918000001c70000

def z637 : W := mkw 0x0014001600016004 0x4005000580005801 0x0018001c0001c000 0x0006000700007000

def z638 : W := mkw 0x93eba74001fc9648 0xa4fae9d0007f2592 0x83e187c001fc0700 0x20f861f0007f01c0

def z639 : W := mkw 0x0c1458368e0368b4 0x4305160da380da2d 0x2818601c0e03f8ff 0x4a0618070380fe3f

def z640 : W := mkw 0x3ffffddbe20c1a81 0x0fffff76f88306a0 0xdffffffff61c3800 0xf7fffffffd870e00

def z641 : W := mkw 0x1e7680000c993200 0x879da00003264c80 0x3c7e00000e1ff800 0xcf1f80000387fe00

def z642 : W := mkw 0x8ec07d400eb40098 0x23b01f5003ad0026 0x0fe079c00efc001d 0x43f81e7003bf0007

def z643 : W := mkw 0x00000820820208a0 0x0000020820808228 0x40001823800000e2 0x10000608e0000038

def z644 : W := mkw 0x4109002c5042c524 0x1042400b1410b149 0x7819e03c7803c7ff 0xde06780f1e00f1ff

def z645 : W := mkw 0x1e76d9b7ae0368b5 0x479db66deb80da2d 0x7c7e79ff8e03f8ff 0xdf1f9e7fe380fe3f

def z646 : W := mkw 0x0c14000000000000 0x0305000000000000 0x1c1e000000000000 0xc707800000000000

def z647 : W := mkw 0x20228ae1b30e1be0 0x0808a2b86cc386f8 0xc0619fe3f11c07e2 0x301867f8fc4701f8

def z648 : W := mkw 0x0189260841200048 0x0062498210480012 0xfb99e63c79e000ff 0xfee6798f1e78003f

def z649 : W := mkw 0x0109022011428560 0x004240880450a158 0xfb99862079e3c7e2 0xfee661881e78f1f8

def z650 : W := mkw 0xaec07f609fbe1bf8 0x2bb01fd827ef86fe 0xefe07fc00ffe3fff 0xfbf81ff003ff8fff

def z651 : W := mkw 0x20228081a0081a00 0x0808a02068020680 0x0006000380003800 0x00018000e0000e00

def z652 : W := mkw 0x1fffa58960000001 0x07ffe96258000000 0x9fff87c070000000 0xe7ffe1f01c000000

def z653 : W := mkw 0x8ec07f400ffdb6d8 0xa3b01fd003ff6db6 0xefe07fc00fffffff 0xfbf81ff003ffffff

def z654 : W := mkw 0x5fdd240c4cf1e40c 0x97f74903133c7903 0x0b98601c08e1c01d 0x42e6180702387007

def z655 : W := mkw 0x000008248e0368b4 0x400002092380da2d 0x7818603c0e03f8ff 0xde06180f0380fe3f

def z656 : W := mkw 0x0d9d741a40000000 0x03675d0690000000 0xdf9ffe3ff0000000 0xf7e7ff8ffc000000

def z657 : W := mkw 0xcfdd7f7edff7edfc 0x73f75fdfb7fdfb7f 0xffffffffffffffff 0xffffffffffffffff

def z658 : W := mkw 0x9fdd7f400ff5a4d8 0xa7f75fd003fd6936 0xeff87fc00ffdc0ff 0xfbfe1ff003ff703f

def z659 : W := mkw 0x1f7f800000081200 0x07dfe00000020480 0xbfff8000071e3f00 0xefffe00001c78fc0

def z660 : W := mkw 0x20000020900a1b20 0x08000008240286c8 0x0000000000023f00 0x0000000000008fc0

def z661 : W := mkw 0x2022daf7b30e5bf4 0x4808b6bdecc396fd 0xf467fffff71e3fff 0xbd19fffffdc78fff

def z662 : W := mkw 0x0c1458368e0368b4 0x4305160da380da2d 0x240618038e03f8ff 0x09018600e380fe3f

def z663 : W := mkw 0x0080262011220168 0x002009880448805a 0xfb81e62079e207ff 0xfee079881e7881ff

def z664 : W := mkw 0x0c1458128e012890 0x43051604a3804a24 0x6c0678038e0038ff 0xdb019e00e3800e3f

def z665 : W := mkw 0x0000000000000000 0x0000000000000000 0xd001862070000000 0xb40061881c000000

def z666 : W := mkw 0x1ffff51a4cd9b601 0x87fffd4693366d80 0xbfffe01c0fffff00 0xeffff80703ffffc0

def z667 : W := mkw 0x2c36d8f7ae0f7ab4 0x4b0db63deb83dead 0x7c7e79ff8e1ff8ff 0xdf1f9e7fe387fe3f

def z668 : W := mkw 0x0000000000d89600 0x8000000000362580 0x0000000001fc0700 0x00000000007f01c0

def z669 : W := mkw 0x1ffffdbbe20208a1 0x07ffff6ef8808228 0xfffffffff60238e2 0xfffffffffd808e38

def z670 : W := mkw 0x4c947e3edf2369fc 0x53251f8fb7c8da7f 0x7c1e7e3ffe03f8ff 0xdf079f8fff80fe3f

def z671 : W := mkw 0x53eba62c51fad76c 0x94fae98b147eb5db 0xfbf9e63c79ffc7ff 0xfefe798f1e7ff1ff

def z672 : W := mkw 0x1fdd751a40000001 0x07f75d4690000000 0x5f9e783f80000000 0xd7e79e0fe0000000

def z673 : W := mkw 0x0c1450368c036834 0x4305140da300da0d 0x181e603f8803f81d 0x4607980fe200fe07

def z674 : W := mkw 0x336b8ae1b3de9fe0 0x8cdae2b86cf7a7f8 0xf7e79fe3f7fe3fe2 0xbdf9e7f8fdff8ff8

def z675 : W := mkw 0x112b808960000001 0x044ae02258000000 0x0001800070000000 0x000060001c000000

def z676 : W := mkw 0x0c3680000c093200 0x030da00003024c80 0xbc7f80000f1fff00 0xef1fe00003c7ffc0

def z677 : W := mkw 0x61aba6ed716ed76c 0x186ae9bb5c5bb5db 0xfbf9e7fc79ffc7ff 0xfefe79ff1e7ff1ff

def z678 : W := mkw 0x8e405b400fb400d8 0x239016d003ed0036 0x246019c00ffc00ff 0x0918067003ff003f

def z679 : W := mkw 0x202282c1310c1340 0x0808a0b04c4304d0 0xd4679fe3f11c0700 0xb519e7f8fc4701c0

def z680 : W := mkw 0x5fffa6085df9b748 0x97ffe982177e6dd2 0xbfff86007fffff00 0xefffe1801fffffc0

def z681 : W := mkw 0xa0807fe1b32609f8 0x28201ff86cc9827e 0x40007fe3f00000ff 0x10001ff8fc00003f

def z682 : W := mkw 0x202280a1b00a1b20 0x0808a0286c0286c8 0xb4678023f71e3f00 0xad19e008fdc78fc0

def z683 : W := mkw 0x002280000cd9b600 0x8008a00003366d80 0xb46780000fffff00 0xad19e00003ffffc0

def z684 : W := mkw 0x0ee2f58120000000 0x03b8bd6048000000 0xdfe7ffe3f0000000 0xf7f9fff8fc000000

def z685 : W := mkw 0x0000000000000000 0x0000000000000000 0xab80000009e00000 0xeae0000002780000

def z686 : W := mkw 0x000008248e0368b4 0x400002092380da2d 0x740618238e03f8ff 0x9d018608e380fe3f

def z687 : W := mkw 0x3e76d9d3a20c1a81 0x0f9db674e88306a0 0x046619c3861c3800 0x01198670e1870e00

def z688 : W := mkw 0x200002c131040140 0x080000b04c410050 0x000007c070000000 0x000001f01c000000

def z689 : W := mkw 0x202280c1200c1200 0x0808a03048030480 0x006001c0001c0000 0x0018007000070000

def z690 : W := mkw 0x1f5d000000000000 0x07d7400000000000 0x0b98000000000000 0x42e6000000000000

def z691 : W := mkw 0x5fdd773e5162c56d 0x17f75dcf9458b15b 0xfb99e63c79e3c7ff 0xfee6798f1e78f1ff

def z692 : W := mkw 0x8ec077400db40058 0x23b01dd0036d0016 0x8be067c009fc001d 0x62f819f0027f0007

def z693 : W := mkw 0x0c36d8b7ae0368b4 0x430db62deb80da2d 0xfc7ffffffe03f8ff 0xff1fffffff80fe3f

def z694 : W := mkw 0xdfffff6c5ffff7fc 0xb7ffffdb17fffdff 0xfffffffc7fffffff 0xffffffff1fffffff

def z695 : W := mkw 0x0c807e000f2000d8 0x03201f8003c80036 0xef807e000fe000ff 0xfbe01f8003f8003f

def z696 : W := mkw 0x9fdd7f5a4fb400d9 0x27f75fd693ed0036 0xeff87fdc0ffc00ff 0xfbfe1ff703ff003f

def z697 : W := mkw 0xc1892e6c5ff6c5fc 0x30624b9b17fdb17f 0xfb99e63c7fffc7ff 0xfee6798f1ffff1ff

def z698 : W := mkw 0x0c145a768f0768f4 0x4305169da3c1da3d 0xfc7e7fff8f1ff8ff 0xff1f9fffe3c7fe3f

def z699 : W := mkw 0x3e76dbf3b30e1be1 0x0f9db6fcecc386f8 0xf4679fe3f71e3fe2 0xbd19e7f8fdc78ff8

def z700 : W := mkw 0x000008000e000090 0x0000020003800024 0x200000000e0000ff 0x080000000380003f

def z701 : W := mkw 0x0000000000000000 0x0000000000000000 0xb001800001020700 0xac006000004081c0

def z702 : W := mkw 0x200008c1a2040880 0x0800023068810220 0x000019c380000000 0x00000670e0000000

def z703 : W := mkw 0x0c14501200000000 0x0305140480000000 0x0818601c00000000 0x4206180700000000

def z704 : W := mkw 0x1ffff59b60000001 0x07fffd66d8000000 0x87e79fc3f0000000 0x21f9e7f0fc000000

def z705 : W := mkw 0x336b82c131dc9740 0x8cdae0b04c7725d0 0x83e187c071fc0700 0x20f861f01c7f01c0

def z706 : W := mkw 0x20000a609fdfbfe0 0x8800029827f7eff8 0x200000000fffffe2 0x0800000003fffff8

def z707 : W := mkw 0x1ffff59b6cd9b601 0x87fffd66db366d80 0xdffffffff9fdc700 0xf7fffffffe7f71c0

def z708 : W := mkw 0x0f5d00000cd1a400 0x03d7400003346900 0xbfff80000fffff00 0xefffe00003ffffc0

def z709 : W := mkw 0x0189242c4042c424 0x0062490b1010b109 0xfb99e63c79e3c7ff 0xfee6798f1e78f1ff

def z710 : W := mkw 0x0ec07f40032400c8 0x03b01fd000c90032 0xefe07fc00ffc00ff 0xfbf81ff003ff003f

def z711 : W := mkw 0xcf49596c5ed6c5b4 0x33d2565b17b5b16d 0x147999fc761fc700 0x051e667f1d87f1c0

def z712 : W := mkw 0x113f809b6049b601 0x844fe026d8126d80 0xf47f9ffff71fff00 0xbd1fe7fffdc7ffc0

def z713 : W := mkw 0x9fdd751a4cf1a419 0xa7f75d46933c6906 0x0b98601c08e1c01d 0x42e6180702387007

def z714 : W := mkw 0x0c1458369e0369b4 0x4305160da780da6d 0x7c1ff83ffe03ffff 0xdf07fe0fff80ffff

def z715 : W := mkw 0x61aba68971689748 0x186ae9a25c5a25d2 0x8381860071e00700 0x20e061801c7801c0

def z716 : W := mkw 0x8ec07f4003b400d8 0x23b01fd000ed0036 0xcfe07fc001fc00ff 0xf3f81ff0007f003f

def z717 : W := mkw 0x60807efff32649fc 0x58201fbffcc9927f 0x40007ffff00000ff 0x10001ffffc00003f

def z718 : W := mkw 0x1f7f80000cd9b600 0x87dfe00003366d80 0x97ff800007ffff00 0x25ffe00001ffffc0

def z719 : W := mkw 0x4d9d7e1adf61add8 0x53675f86b7d86b76 0x87879e03f7e03f00 0x21e1e780fdf80fc0

def z720 : W := mkw 0x9ffff59b6cb00019 0x27fffd66db2c0006 0xfffffffffffc001d 0xffffffffffff0007

def z721 : W := mkw 0x80802e400fb400d8 0x20200b9003ed0036 0xefe07fc00ffc00ff 0xfbf81ff003ff003f

def z722 : W := mkw 0x913f8adb6fb400d9 0x244fe2b6dbed0036 0x301f803ffffc00ff 0x0c07e00fffff003f

def z723 : W := mkw 0x0c94759b6c012001 0x03251d66db004800 0x7c1e7ffffe03f800 0xdf079fffff80fe00

def z724 : W := mkw 0x136b80000cd9b600 0x84dae00003366d80 0xb7e780000fffff00 0xadf9e00003ffffc0

def z725 : W := mkw 0x20228ae1b30e1be0 0x0808a2b86cc386f8 0xfc67ffe3ff1e3fff 0xff19fff8ffc78fff

def z726 : W := mkw 0xaee2f5a1bcba1b38 0x2bb8bd686f2e86ce 0x1b87e023f8e23f1d 0x46e1f808fe388fc7

def z727 : W := mkw 0x4189262c5162c56c 0x1062498b1458b15b 0xab99e61c79e3c7ff 0x6ae679871e78f1ff

def z728 : W := mkw 0x2c368a649f0f7bf4 0x4b0da29927c3defd 0xbc7f80000f1fffff 0xef1fe00003c7ffff

def z729 : W := mkw 0x0c1458368e0368b4 0x4305160da380da2d 0x2c1e781f8e03f8ff 0x4b079e07e380fe3f

def z730 : W := mkw 0x0c1458368e0368b4 0x4305160da380da2d 0xfc7e7fff8e03f8ff 0xff1f9fffe380fe3f

def z731 : W := mkw 0x1ffff59b6049b601 0x87fffd66d8126d80 0xfffffffff9e3ff00 0xfffffffffe78ffc0

def z732 : W := mkw 0x11abf59b60000001 0x046afd66d8000000 0x4001fffff0000000 0x10007ffffc000000

def z733 : W := mkw 0x1f7f809b6cd9b601 0x87dfe026db366d80 0xffff9fffffffff00 0xffffe7ffffffffc0

def z734 : W := mkw 0x13fff59b60000001 0x04fffd66d8000000 0xd3fffffff0000000 0x34fffffffc000000

def z735 : W := mkw 0x0c1450360c036024 0x0305140d8300d809 0x7c1e783f8e03f8ff 0xdf079e0fe380fe3f

def z736 : W := mkw 0x1ffff59b6c900001 0x07fffd66db240000 0xdffffffff8e00000 0xf7fffffffe380000

def z737 : W := mkw 0x3fdd7f7ad30e1be1 0x0ff75fdeb4c386f8 0x2b98601c071e3fe2 0x4ae6180701c78ff8

def z738 : W := mkw 0x5e76d3b73162c56d 0x179db4edcc58b15b 0x246619c389e3c7ff 0x09198670e278f1ff

def z739 : W := mkw 0x5ffff59b60608409 0x17fffd66d8182102 0xdffffffff0e00000 0xf7fffffffc380000

def z740 : W := mkw 0x1ffff59b60000001 0x07fffd66d8000000 0xfffffffff1020700 0xfffffffffc4081c0

def z741 : W := mkw 0x3f5d0ae1bfd7ade0 0x8fd742b86ff5eb78 0x4b981fe3f8e1c0e2 0x52e607f8fe387038

def z742 : W := mkw 0x60807ffff32649ed 0x18201ffffcc9927b 0x40007ffff00000ff 0x10001ffffc00003f

def z743 : W := mkw 0x7f7f8a649fffffec 0x9fdfe29927fffffb 0xbfff80000fffffff 0xefffe00003ffffff

def z744 : W := mkw 0x60000a64932649ec 0x1800029924c9927b 0x00000000000000ff 0x000000000000003f

def z745 : W := mkw 0x60000a649f6ffffc 0x5800029927dbffff 0x200000000fffffff 0x0800000003ffffff

def z746 : W := mkw 0x1f7fd19b60000001 0x07dff466d8000000 0xd47f9ffff0000000 0xb51fe7fffc000000

def z747 : W := mkw 0x8080759b60200019 0x20201d66d8080006 0x40007ffff000001d 0x10001ffffc000007

def z748 : W := mkw 0x0189248960000000 0x0062492258000000 0xdb99fffff0000000 0xf6e67ffffc000000

def z749 : W := mkw 0x13ebadadee0368b5 0x44faeb6b7b80da2d 0xa3e187c07e03f8ff 0x28f861f01f80fe3f

def z750 : W := mkw 0x0c1458368e0368b4 0x4305160da380da2d 0x4c1e783f8e01f8ff 0x53079e0fe3807e3f

def z751 : W := mkw 0x1f7f800000489600 0x07dfe00000122580 0xbfff80000fffff00 0xefffe00003ffffc0

def z752 : W := mkw 0x0ec07d000e900090 0x03b01f4003a40024 0xefe07fc00ffc00ff 0xfbf81ff003ff003f

def z753 : W := mkw 0x1fdd759b60000001 0x07f75d66d8000000 0xcff87ffff0000000 0xf3fe1ffffc000000

def z754 : W := mkw 0x8ec07f408fb528d8 0x63b01fd023ed4a36 0xefe07fc00ffc38ff 0xfbf81ff003ff0e3f

def z755 : W := mkw 0x8ed47f520fb520d8 0x23b51fd483ed4836 0xfffe7fff8ffff8ff 0xffff9fffe3fffe3f

def z756 : W := mkw 0x1f7fd0000cd9b600 0x87dff40003366d80 0xfffff8000fffff00 0xfffffe0003ffffc0

def z757 : W := mkw 0x82d4277681b7686c 0x60b509dda06dda1b 0x93fe07ff81fff800 0x24ff81ffe07ffe00

def z758 : W := mkw 0x0094759b60000001 0x00251d66d8000000 0x501e7ffff0000000 0x14079ffffc000000

def z759 : W := mkw 0x00228ac1230c12c0 0x0008a2b048c304b0 0xf4679fe3f71e3fe2 0xbd19e7f8fdc78ff8

def z760 : W := mkw 0x1f7fd1000cd9b600 0x87dff44003366d80 0xbfff99c00fffff00 0xefffe67003ffffc0

def z761 : W := mkw 0xe0000a649ffedffc 0x3800029927ffb7ff 0x200000000fffffff 0x0800000003ffffff

def z762 : W := mkw 0x1ffff59b6cd9b601 0x87fffd66db366d80 0xdffffffff61fff00 0xf7fffffffd87ffc0

def z763 : W := mkw 0x8ec07d400eb40098 0x23b01f5003ad0026 0x6fe079c00efc00ff 0xdbf81e7003bf003f

def z764 : W := mkw 0x0c1458368e9368b4 0x4305160da3a4da2d 0x7c1e783f8ffff8ff 0xdf079e0fe3fffe3f

def z765 : W := mkw 0x1ffff59b60000001 0x07fffd66d8000000 0x547ffffff0000000 0x151ffffffc000000

def z766 : W := mkw 0x113f80000cd9b600 0x844fe00003366d80 0xbb9f80000fffff00 0xeee7e00003ffffc0

def z767 : W := mkw 0x1ffff59b60408401 0x07fffd66d8102100 0xdffffffff8e1c000 0xf7fffffffe387000

def z768 : W := mkw 0x20228ae5b30e5be4 0x0808a2b96cc396f9 0xf47f9ffff71fffe2 0xbd1fe7fffdc7fff8

def z769 : W := mkw 0x1f7f80000cd9b600 0x87dfe00003366d80 0x2ffe00000fffff00 0x4bff800003ffffc0

def z770 : W := mkw 0x1e7680000cd9b600 0x879da00003366d80 0xafe600000fffff00 0xebf9800003ffffc0

def z771 : W := mkw 0x119d759b60000001 0x04675d66d8000000 0x40187ffff0000000 0x10061ffffc000000

def z772 : W := mkw 0x0000509320000000 0x00001424c8000000 0x40007ffff0000000 0x10001ffffc000000

def z773 : W := mkw 0x1ffff59b6c012001 0x07fffd66db004800 0xdffffffff801c000 0xf7fffffffe007000

def z774 : W := mkw 0x1ffff59b60981201 0x87fffd66d8260480 0xdffffffff01c0000 0xf7fffffffc070000

def z775 : W := mkw 0x0189759b60000001 0x00625d66d8000000 0xc381fffff0000000 0x30e07ffffc000000

def z776 : W := mkw 0x8ed47f520fb400d8 0x23b51fd483ed0036 0xefe67fc38ffc00ff 0xfbf99ff0e3ff003f

def z777 : W := mkw 0x137f80000cd9b600 0x84dfe00003366d80 0xb3ff80000fffff00 0x2cffe00003ffffc0

def z778 : W := mkw 0x1f7f80000cd9b600 0x87dfe00003366d80 0xffffe0000fffffff 0xfffff80003ffffff

def z779 : W := mkw 0x002282a1310a1360 0x0008a0a84c4284d8 0xf4679fe3f71e3fe2 0xbd19e7f8fdc78ff8

def z780 : W := mkw 0x91bfff40036db6d8 0xa46fffd000db6db6 0x501fffc00003ffff 0x1407fff00000ffff

def z781 : W := mkw 0x0ec0759b60000001 0x03b01d66d8000000 0x4b807ffff0000000 0x52e01ffffc000000

def z782 : W := mkw 0x0fdd751a40000000 0x03f75d4690000000 0xdffffffff0000000 0xf7fffffffc000000

def z783 : W := mkw 0x8e400a400fb400d8 0x2390029003ed0036 0xefe01fc00ffc00ff 0xfbf807f003ff003f

def z784 : W := mkw 0x8c1459768e0768b4 0x6305165da381da2d 0x7c1e79ff8e03f8ff 0xdf079e7fe380fe3f

def z785 : W := mkw 0x0febf58960000000 0x03fafd6258000000 0xdffffffff0000000 0xf7fffffffc000000

def z786 : W := mkw 0x00a2f59b60000001 0x0028bd66d8000000 0xc061fffff0000000 0x30187ffffc000000

def z787 : W := mkw 0x9e76d9d32e9d3291 0xa79db674cba74ca4 0x046619c3861c3800 0x01198670e1870e00

def z788 : W := mkw 0x0c1450368c036834 0x4305140da300da0d 0x781e603f8803f8ff 0xde07980fe200fe3f

def z789 : W := mkw 0x1e76d993ae993a91 0xc79db664eba64ea4 0x046619c3861c3800 0x01198670e1870e00

def z790 : W := mkw 0x1f7f80812cd9b600 0x87dfe0204b366d80 0xbfff87c07fffff00 0xefffe1f01fffffc0

def z791 : W := mkw 0x8ec027400db40048 0x23b009d0036d0012 0xefe067c00ffc00ff 0xfbf819f003ff003f

def z792 : W := mkw 0x13c9759b60000001 0x04f25d66d8000000 0x43807ffff0000000 0x10e01ffffc000000

def z793 : W := mkw 0x0189759b60408401 0x00625d66d8102100 0xfb99fffff9e3c700 0xfee67ffffe78f1c0

def z794 : W := mkw 0x513f80bf704bf725 0x944fe02fdc12fdc9 0x101f803ff003ff00 0x0407e00ffc00ffc0

def z795 : W := mkw 0x0ee2f59b60000001 0x03b8bd66d8000000 0xdfe7fffff0000000 0xf7f9fffffc000000

def z796 : W := mkw 0x0f6b80000cd89600 0x03dae00003362580 0xbfff80000fffff00 0xefffe00003ffffc0

def z797 : W := mkw 0xe0807fedf32649fc 0x38201ffb7cc9927f 0x40007ffff00000ff 0x10001ffffc00003f

def z798 : W := mkw 0x0c1458368e0368b4 0x4305160da380da2d 0xff9e783f8fe3f8ff 0xffe79e0fe3f8fe3f

def z799 : W := mkw 0x1e5459368e0368b5 0x4795164da380da2d 0x7c1e783f8e03f8ff 0xdf079e0fe380fe3f

def z800 : W := mkw 0x82c02f400fb400d8 0x20b00bd003ed0036 0xe7e01fc00ffc00ff 0xb9f807f003ff003f

def z801 : W := mkw 0x1f7f80000cd9b600 0x87dfe00003366d80 0xffffe03c0fffff00 0xfffff80f03ffffc0

def z802 : W := mkw 0x0c1458368e0368b4 0x4305160da380da2d 0x581e783f8803f8ff 0x56079e0fe200fe3f

def z803 : W := mkw 0x1ffff59b6cd1a401 0x87fffd66db346900 0xfffffffffee3f800 0xffffffffffb8fe00

def z804 : W := mkw 0x11bff59b6049b601 0x846ffd66d8126d80 0x501ffffff003ff00 0x1407fffffc00ffc0

def z805 : W := mkw 0x1ffff59b6cd9b601 0x87fffd66db366d80 0xdffffffff7fc3f00 0xf7fffffffdff0fc0

def z806 : W := mkw 0x0189260841608448 0x0062498210582112 0xfb99e63c79e3c7ff 0xfee6798f1e78f1ff

def z807 : W := mkw 0x60000a649366cdec 0x1800029924d9b37b 0x2000000009e3c7ff 0x080000000278f1ff

def z808 : W := mkw 0x1ffff59b60081201 0x07fffd66d8020480 0xdffffffff11c0700 0xf7fffffffc4701c0

def z809 : W := mkw 0x13ebf59b60000001 0x04fafd66d8000000 0xd7e7fffff0000000 0xb5f9fffffc000000

def z810 : W := mkw 0x8ec07f400fb400d8 0x23b01fd003ed0036 0xa7e01fc00ffc00ff 0x29f807f003ff003f

def z811 : W := mkw 0x9ffff59b60b00009 0x27fffd66d82c0002 0xdffffffff0e00000 0xf7fffffffc380000

def z812 : W := mkw 0x1ef6f59b6c993201 0x87bdbd66db264c80 0x44667ffff61c3800 0x11199ffffd870e00

def z813 : W := mkw 0x60802e6cd32649ec 0x18200b9b34c9927b 0x4000663c700000ff 0x1000198f1c00003f

def z814 : W := mkw 0x0d9d759b60000001 0x03675d66d8000000 0xdf9ffffff0000000 0xf7e7fffffc000000

def z815 : W := mkw 0x8ec07f408fb408d8 0x23b01fd023ed0236 0xefe67fc38ffc38ff 0xfbf99ff0e3ff0e3f

def z816 : W := mkw 0x136bd83682dadeb4 0xc4daf60da0b6b7ad 0xc3e1f83f81fc07ff 0x30f87e0fe07f01ff

def z817 : W := mkw 0x0080759b6cd9b601 0x80201d66db366d80 0x60007fffffffff00 0x18001fffffffffc0

def z818 : W := mkw 0x5ef6a62c5dbb736c 0x97bda98b176edcdb 0x4466663c761c38ff 0x1119998f1d870e3f

def z819 : W := mkw 0x0080248960000000 0x0020092258000000 0x40007ffff0000000 0x10001ffffc000000

def z820 : W := mkw 0x0080759b60000001 0x00201d66d8000000 0xcb807ffff0000000 0xf2e01ffffc000000

def z821 : W := mkw 0x20000a64930e5be4 0x0800029924c396f9 0x200000000f1fffff 0x0800000003c7ffff

def z822 : W := mkw 0x0e4000000cd9b600 0x8390000003366d80 0x2b8000000fffff00 0x4ae0000003ffffc0

def z823 : W := mkw 0x1f7fd0932cd9b600 0x87dff424cb366d80 0xffffffffffffff00 0xffffffffffffffc0

def z824 : W := mkw 0x13ffa59b60000001 0x04ffe966d8000000 0xd7ff9ffff0000000 0xb5ffe7fffc000000

def z825 : W := mkw 0x00a2f59b60081201 0x0028bd66d8020480 0xf467fffff71e3f00 0xbd19fffffdc78fc0

def z826 : W := mkw 0x0c14509320000000 0x03051424c8000000 0x5c1e7ffff0000000 0xd7079ffffc000000

def z827 : W := mkw 0x4189260c5160c54c 0x1062498314583153 0xeb99e61c79e1c7ff 0xfae679871e7871ff

def z828 : W := mkw 0x8ec07f400fb400d8 0x23b01fd003ed0036 0xc7e07fc007fc00ff 0x31f81ff001ff003f

def z829 : W := mkw 0x0080759b60000001 0x00201d66d8000000 0x58187ffff0000000 0xd6061ffffc000000

def z830 : W := mkw 0x60228ae5b32e5bec 0x1808a2b96ccb96fb 0xf4679fe3f71e3fff 0xbd19e7f8fdc78fff

def z831 : W := mkw 0xcfdd751e4cf1e41c 0x73f75d47933c7907 0x0b98601c08e1c01d 0x42e6180702387007

def z832 : W := mkw 0x82c02f4003b400d8 0x20b00bd000ed0036 0x83e007c001fc00ff 0x20f801f0007f003f

def z833 : W := mkw 0x93eba7c961fc9649 0xa4fae9f2587f2592 0x83e187c071fc0700 0x20f861f01c7f01c0

def z834 : W := mkw 0x0c1458368e0368b4 0x4305160da380da2d 0xfc1ffe3ffe03f8ff 0xff07ff8fff80fe3f

def z835 : W := mkw 0xa0807ff7b32649fc 0x68201ffdecc9927f 0x40007ffff00000ff 0x10001ffffc00003f

def z836 : W := mkw 0x0e6280000cd9b600 0x8398a00003366d80 0xbfe780000fffff00 0xeff9e00003ffffc0

def z837 : W := mkw 0x61abaccde26cde8c 0x186aeb33789b37a3 0x0ffe79df8efdf81d 0x43ff9e77e3bf7e07

def z838 : W := mkw 0x1ffff59b60000001 0x07fffd66d8000000 0x4ffe7ffff0000000 0x53ff9ffffc000000

def z839 : W := mkw 0x1f7f80000cd9b600 0x87dfe00003366d80 0x3b9f80000fffff00 0x4ee7e00003ffffc0

def z840 : W := mkw 0x0ec0759b60000001 0x03b01d66d8000000 0x44607ffff0000000 0x11181ffffc000000

def z841 : W := mkw 0xc189276c5166c56c 0x306249db1459b15b 0xfb99e7fc79e3c7ff 0xfee679ff1e78f1ff

def z842 : W := mkw 0x73eba6c971fc9748 0x9cfae9b25c7f25d2 0x83e187c071fc0700 0x20f861f01c7f01c0

def z843 : W := mkw 0x1ed4759b60000001 0x07b51d66d8000000 0x40007ffff0000000 0x10001ffffc000000

def z844 : W := mkw 0x0014003680036824 0x4005000da000da09 0x501e603f8003f8ff 0x1407980fe000fe3f

def z845 : W := mkw 0x8c1458768e9768b4 0x6305161da3a5da2d 0x7c1e783f8e1ff8ff 0xdf079e0fe387fe3f

def z846 : W := mkw 0x1ffff59b60000001 0x07fffd66d8000000 0xfffffffff9e00000 0xfffffffffe780000

def z847 : W := mkw 0x11bff59b60000001 0x046ffd66d8000000 0xdb9ffffff0000000 0xf6e7fffffc000000

def z848 : W := mkw 0x113f80000049b600 0x844fe00000126d80 0xbfff80000fffff00 0xefffe00003ffffc0

def z849 : W := mkw 0x4189262c5162c56c 0x1062498b1458b15b 0xcb99e63c79e1c7ff 0x72e6798f1e7871ff

def z850 : W := mkw 0x8ed47f520fb520d8 0x63b51fd483ed4836 0xefe07fc00ffc00ff 0xfbf81ff003ff003f

def z851 : W := mkw 0x0022808120000000 0x0008a02048000000 0xdc7ffffff0000000 0xf71ffffffc000000

def z852 : W := mkw 0x8ec07f484fb400d8 0x23b01fd213ed0036 0xefe07ffc7ffc00ff 0xfbf81fff1fff003f

def z853 : W := mkw 0x1ef6f59b60000001 0x07bdbd66d8000000 0xcfe67ffff0000000 0xf3f99ffffc000000

def z854 : W := mkw 0x9f7fd1000cd9b610 0xa7dff44003366d84 0xbfff80000fffff00 0xefffe00003ffffc0

def z855 : W := mkw 0x9ffff59b6c900011 0x27fffd66db240004 0xdffffffff0000000 0xf7fffffffc000000

def z856 : W := mkw 0x20228ae1b30e1be0 0x0808a2b86cc386f8 0xfc7f9fe3ff1fffe2 0xff1fe7f8ffc7fff8

def z857 : W := mkw 0x8ec07f520fb400d8 0x23b01fd483ed0036 0xefe07fff8ffc00ff 0xfbf81fffe3ff003f

def z858 : W := mkw 0x1f7f80120cd9b600 0x87dfe00483366d80 0xbfff803f8fffff00 0xefffe00fe3ffffc0

def z859 : W := mkw 0x0d1d00000cd9b600 0x8347400003366d80 0xbf9f80000fffff00 0xefe7e00003ffffc0

def z860 : W := mkw 0x0ec02e400fb400c8 0x03b00b9003ed0032 0xefe07fc00ffc00ff 0xfbf81ff003ff003f

def z861 : W := mkw 0x8e5459768e9768b4 0x6395165da3a5da2d 0xfffe79ff8ffff8ff 0xffff9e7fe3fffe3f

def z862 : W := mkw 0x82c07f4003b400d8 0x20b01fd000ed0036 0xebe07fc009fc00ff 0xfaf81ff0027f003f

def z863 : W := mkw 0x1ef6f59b60000001 0x07bdbd66d8000000 0xd467fffff0000000 0xb519fffffc000000

def z864 : W := mkw 0x1ffff59b6c012001 0x07fffd66db004800 0xdffffffff6003800 0xf7fffffffd800e00

def z865 : W := mkw 0x1f7f80000cd9b600 0x87dfe00003366d80 0xffff86207fffff00 0xffffe1881fffffc0

def z866 : W := mkw 0x8ec07f400fb400d8 0x23b01fd003ed0036 0xfff87fc00fffc0ff 0xfffe1ff003fff03f

def z867 : W := mkw 0x02c0759b60000001 0x00b01d66d8000000 0xc3e07ffff0000000 0x30f81ffffc000000

def z868 : W := mkw 0x8ed47f400fb520d8 0x23b51fd003ed4836 0xeff87fc00ffdc0ff 0xfbfe1ff003ff703f

def z869 : W := mkw 0x1ffff59b60000001 0x07fffd66d8000000 0xc7e7fffff0000000 0x31f9fffffc000000

def z870 : W := mkw 0x1ffff59b6cd9b601 0x87fffd66db366d80 0xdffffffffefdf800 0xf7ffffffffbf7e00

def z871 : W := mkw 0x1f6b80000cd9b600 0x87dae00003366d80 0xafe180000fffff00 0xebf8600003ffffc0

def z872 : W := mkw 0x8ec02f400fb400d8 0x23b00bd003ed0036 0xafe007c00ffc00ff 0xebf801f003ff003f

def z873 : W := mkw 0x4189262c5162c56c 0x1062498b1458b15b 0xfff9e63c7fffc7ff 0xfffe798f1ffff1ff

def z874 : W := mkw 0x713f80adf04bff24 0x9c4fe02b7c12ffc9 0x101f803ff003ff00 0x0407e00ffc00ffc0

def z875 : W := mkw 0x0c1458368e0368b4 0x4305160da380da2d 0x541e783f8603f8ff 0x15079e0fe180fe3f

def z876 : W := mkw 0x2c36d2d73d0d7354 0x4b0db4b5cf435cd5 0x8879e7dc791dc71d 0x621e79f71e4771c7

def z877 : W := mkw 0x000008248e0368b4 0x400002092380da2d 0x7c1e783f8e03f8ff 0xdf079e0fe380fe3f

def z878 : W := mkw 0x1f7f80084cd9b600 0x87dfe00213366d80 0xbfff803c7fffff00 0xefffe00f1fffffc0

def z879 : W := mkw 0x8ec07f400fb400d8 0x23b01fd003ed0036 0xcbe07fc009fc00ff 0x72f81ff0027f003f

def z880 : W := mkw 0x1ffff59b60d89601 0x87fffd66d8362580 0xfffffffff9ffc700 0xfffffffffe7ff1c0

def z881 : W := mkw 0xe3eba7c971fc9748 0x38fae9f25c7f25d2 0x83e187c071fc0700 0x20f861f01c7f01c0

def z882 : W := mkw 0x136b800000d89600 0x84dae00000362580 0xbfff80000fffff00 0xefffe00003ffffc0

def z883 : W := mkw 0x12e2f59b60000001 0x04b8bd66d8000000 0x40607ffff0000000 0x10181ffffc000000

def z884 : W := mkw 0x010900000cd9b600 0x8042400003366d80 0xa38180000fffff00 0x28e0600003ffffc0

def z885 : W := mkw 0x53eba78971f89749 0x94fae9e25c7e25d2 0x83e187c071fc0700 0x20f861f01c7f01c0

def z886 : W := mkw 0x0c94759b60000001 0x03251d66d8000000 0x48187ffff0000000 0x52061ffffc000000

def z887 : W := mkw 0xc0000a649ff7edfc 0x7000029927fdfb7f 0x200000000fffffff 0x0800000003ffffff

def z888 : W := mkw 0x0c1458120e012090 0x0305160483804824 0x7c1e783f8e03f8ff 0xdf079e0fe380fe3f

def z889 : W := mkw 0x1ffff59b6c900001 0x07fffd66db240000 0xdffffffff61c0000 0xf7fffffffd870000

def z890 : W := mkw 0x002288a1a20a1aa0 0x0008a228688286a8 0xf4679fe3f71e3fe2 0xbd19e7f8fdc78ff8

def z891 : W := mkw 0x20000a64930649f4 0x4800029924c1927d 0x00000000000000ff 0x000000000000003f

def z892 : W := mkw 0x9ffff59b60200019 0x27fffd66d8080006 0xdffffffff000001d 0xf7fffffffc000007

def z893 : W := mkw 0x13ebf59b60d89601 0x84fafd66d8362580 0xc3e1fffff1fc0700 0x30f87ffffc7f01c0

def z894 : W := mkw 0x0000002480024824 0x0000000920009209 0x781e603f8803f8ff 0xde07980fe200fe3f

def z895 : W := mkw 0x0080759b60000001 0x00201d66d8000000 0x54067ffff0000000 0x95019ffffc000000

def z896 : W := mkw 0x8e405b400fb400d8 0x239016d003ed0036 0xafe019c00ffc00ff 0xebf8067003ff003f

def z897 : W := mkw 0x313f80b7b04bff24 0xcc4fe02dec12ffc9 0x101f803ff003ff00 0x0407e00ffc00ffc0

def z898 : W := mkw 0x8ec07f528fb408d8 0x63b01fd4a3ed0236 0xefe07fc38ffc00ff 0xfbf81ff0e3ff003f

def z899 : W := mkw 0x4189262cd162cd6c 0x1062498b3458b35b 0xfb9fe63ff9e3ffff 0xfee7f98ffe78ffff

def z900 : W := mkw 0x1f7fd1932cd9b601 0x87dff464cb366d80 0xffff9fe3ffffff00 0xffffe7f8ffffffc0

def z901 : W := mkw 0x0cb6f59b60000001 0x032dbd66d8000000 0xdc7ffffff0000000 0xf71ffffffc000000

def z902 : W := mkw 0x0ec077000db00048 0x03b01dc0036c0012 0xefe07fc00ffc00ff 0xfbf81ff003ff003f

def z903 : W := mkw 0x0c145836820368b4 0x4305160da080da2d 0x5c1e783f8003f8ff 0xd7079e0fe000fe3f

def z904 : W := mkw 0x612b80ad704ad724 0x184ae02b5c12b5c9 0x1019803c7003c700 0x0406600f1c00f1c0

def z905 : W := mkw 0x20228ae5b30e5bf4 0x4808a2b96cc396fd 0xf4679fe3f71e3fff 0xbd19e7f8fdc78fff

def z906 : W := mkw 0x20228ae5b30e5be4 0x0808a2b96cc396f9 0xf4679fe3ff1fffff 0xbd19e7f8ffc7ffff

def z907 : W := mkw 0x0080264001240048 0x0020099000490012 0xebe067c009fc00ff 0xfaf819f0027f003f

def z908 : W := mkw 0x4189262c5162c56c 0x1062498b1458b15b 0xfff9fffc79e3c7ff 0xfffe7fff1e78f1ff

def z909 : W := mkw 0x1ffff59b6c912001 0x07fffd66db244800 0xfffffffffffff800 0xfffffffffffffe00

def z910 : W := mkw 0x1f7fd09b6cd9b601 0x87dff426db366d80 0xfffff83fffffff00 0xfffffe0fffffffc0

def z911 : W := mkw 0x8ec07f400fb400d8 0x23b01fd003ed0036 0xfff87ffc0ffc00ff 0xfffe1fff03ff003f

def z912 : W := mkw 0x0e7680000c993200 0x039da00003264c80 0xbfff80000fffff00 0xefffe00003ffffc0

def z913 : W := mkw 0x13eba58960000001 0x04fae96258000000 0xdffffffff0000000 0xf7fffffffc000000

def z914 : W := mkw 0xc0807f7ed32649fc 0x70201fdfb4c9927f 0x40007ffff00000ff 0x10001ffffc00003f

def z915 : W := mkw 0x1ffff59b60489601 0x07fffd66d8122580 0xffffffffffffff00 0xffffffffffffffc0

def z916 : W := mkw 0x1ffff59b6cd1a401 0x87fffd66db346900 0xfffffffffffdc000 0xffffffffffff7000

def z917 : W := mkw 0x8ec07f5a4fb400d9 0x23b01fd693ed0036 0xefe07fdc0ffc00ff 0xfbf81ff703ff003f

def z918 : W := mkw 0x713f80bff04adf25 0x1c4fe02ffc12b7c9 0x101f803ff003ff00 0x0407e00ffc00ffc0

def z919 : W := mkw 0x1f7fd19b6cd9b601 0x87dff466db366d80 0xbfff99ffffffff00 0xefffe67fffffffc0

def z920 : W := mkw 0x202282c1310c1340 0x0808a0b04c4304d0 0xf4679fe3f71e3f00 0xbd19e7f8fdc78fc0

def z921 : W := mkw 0x11bff59b60000001 0x046ffd66d8000000 0xd47ffffff0000000 0xb51ffffffc000000

def z922 : W := mkw 0x0c1458368e0368b4 0x4305160da380da2d 0x381e603f8e03f8ff 0x4e07980fe380fe3f

def z923 : W := mkw 0x0c1458768e0768b4 0x4305161da381da2d 0x7c7e79ff8e1ff8ff 0xdf1f9e7fe387fe3f

def z924 : W := mkw 0x20228ae1b30e1be0 0x0808a2b86cc386f8 0x94679fe3f71e3f00 0x2519e7f8fdc78fc0

def z925 : W := mkw 0x202288c1a20c1a80 0x0808a230688306a0 0xf4679fe3f71e3f00 0xbd19e7f8fdc78fc0

def z926 : W := mkw 0x0c0058248e0248b4 0x030016092380922d 0x7c1e783f8e03f8ff 0xdf079e0fe380fe3f

def z927 : W := mkw 0x20228ae1b30e1be0 0x0808a2b86cc386f8 0xffe79fe3fffe3fe2 0xfff9e7f8ffff8ff8

def z928 : W := mkw 0x1fdd759b6cd1a401 0x87f75d66db346900 0x4b987ffff8e1c000 0x52e61ffffe387000

def z929 : W := mkw 0x1f7f80000cd9b600 0x87dfe00003366d80 0xabf980000fffff00 0x6afe600003ffffc0

def z930 : W := mkw 0x202280a1b00a1b20 0x0808a0286c0286c8 0xf4679fe3f71e3f00 0xbd19e7f8fdc78fc0

def z931 : W := mkw 0x1d3fd09b60000001 0x074ff426d8000000 0xdc7ffffff0000000 0xf71ffffffc000000

def z932 : W := mkw 0x8ec07f400fb400d8 0x23b01fd003ed0036 0xffe1ffc00ffe07ff 0xfff87ff003ff81ff

def z933 : W := mkw 0x60000a64932e5bec 0x1800029924cb96fb 0x20000000071e3fff 0x0800000001c78fff

def z934 : W := mkw 0x3f7f8a649fdffff4 0xcfdfe29927f7fffd 0xbfff80000fffffff 0xefffe00003ffffff

def z935 : W := mkw 0x0c1458368e0368b4 0x4305160da380da2d 0xfc7e783f8f1ff8ff 0xff1f9e0fe3c7fe3f

def z936 : W := mkw 0x20228ae1b30e1be0 0x0808a2b86cc386f8 0xa4679fc3f71e3fe2 0x2919e7f0fdc78ff8

def z937 : W := mkw 0x1ffff59b60000001 0x07fffd66d8000000 0xfffffffff803c000 0xfffffffffe00f000

def z938 : W := mkw 0x1f7f801a4cd9b601 0x87dfe00693366d80 0xbfff801c0fffff00 0xefffe00703ffffc0

def z939 : W := mkw 0x00000a60930609e0 0x0000029824c18278 0xf4679fe3f71e3fe2 0xbd19e7f8fdc78ff8

def z940 : W := mkw 0x5fdd751e4cf1e40d 0x97f75d47933c7903 0x0b98601c08e1c01d 0x42e6180702387007

def z941 : W := mkw 0x1fdd759b60000001 0x07f75d66d8000000 0xdb99fffff0000000 0xf6e67ffffc000000

def z942 : W := mkw 0x01abf59b60000001 0x006afd66d8000000 0xdffffffff0000000 0xf7fffffffc000000

def z943 : W := mkw 0x1fdd751e4cd1e415 0xc7f75d4793347905 0x0b98601c08e1c01d 0x42e6180702387007

def z944 : W := mkw 0x20228ac1b30c1bc0 0x0808a2b06cc306f0 0xb4679fc3f71e3f00 0xad19e7f0fdc78fc0

def z945 : W := mkw 0x8ec07f400fb400d8 0x23b01fd003ed0036 0xffe1ffe07ffc00ff 0xfff87ff81fff003f

def z946 : W := mkw 0x113f80bfe04bfe25 0xc44fe02ff812ff89 0x101f803ff003ff00 0x0407e00ffc00ffc0

def z947 : W := mkw 0x1f7fd0120cd9b600 0x87dff40483366d80 0xbfff98038fffff00 0xefffe600e3ffffc0

def z948 : W := mkw 0x00a2a48960000000 0x0028a92258000000 0xd467fffff0000000 0xb519fffffc000000

def z949 : W := mkw 0x8ec0774001b40048 0x23b01dd0006d0012 0xefe07fc009fc00ff 0xfbf81ff0027f003f

def z950 : W := mkw 0x4189262c5162c56c 0x1062498b1458b15b 0x3b99e03c79e3c7ff 0x4ee6780f1e78f1ff

def z951 : W := mkw 0x8e4059400e940090 0x2390165003a50024 0xefe079c00ffc00ff 0xfbf81e7003ff003f

def z952 : W := mkw 0x0dbff49b60000000 0x036ffd26d8000000 0xdffffffff0000000 0xf7fffffffc000000

def z953 : W := mkw 0x20228ae1b30e1be0 0x0808a2b86cc386f8 0xfc7ffffff71e3fe2 0xff1ffffffdc78ff8

def z954 : W := mkw 0xa0228ae1b32e1bf8 0x2808a2b86ccb86fe 0xf4679fe3f71e3fff 0xbd19e7f8fdc78fff

def z955 : W := mkw 0x0c80759b60000001 0x03201d66d8000000 0x4c007ffff0000000 0xd3001ffffc000000

def z956 : W := mkw 0x1fffa48960000000 0x07ffe92258000000 0xdffffffff0000000 0xf7fffffffc000000

def z957 : W := mkw 0x0ed4759b60000001 0x03b51d66d8000000 0xdffe7ffff0000000 0xf7ff9ffffc000000

def z958 : W := mkw 0x8ec0759b6cb00019 0x23b01d66db2c0006 0x4b807ffff8e0001d 0x52e01ffffe380007

def z959 : W := mkw 0x1ffff59b60d89601 0x87fffd66d8362580 0xfffffffff7fe3f00 0xfffffffffdff8fc0

def z960 : W := mkw 0x1ffff59b6c41a401 0x07fffd66db106900 0xffffffffffe3ff00 0xfffffffffff8ffc0

def z961 : W := mkw 0x8ec07f400fb520d8 0x23b01fd003ed4836 0xefe07fc00ffff8ff 0xfbf81ff003fffe3f

def z962 : W := mkw 0x4109002c5042c524 0x1042400b1410b149 0xfb99e03c79e3c7ff 0xfee6780f1e78f1ff

def z963 : W := mkw 0x1ffff59b6c49b601 0x87fffd66db126d80 0xfffffffffe03ff00 0xffffffffff80ffc0

def z964 : W := mkw 0x024000000cd9b600 0x8090000003366d80 0xa3e000000fffff00 0x28f8000003ffffc0

def z965 : W := mkw 0x1f7fd1120cd9b601 0x87dff44483366d80 0xbfff80000fffff00 0xefffe00003ffffc0

def z966 : W := mkw 0x82c07f400fb400d8 0x20b01fd003ed0036 0xe3e07fc00ffc00ff 0x38f81ff003ff003f

def z967 : W := mkw 0x4189262c5162c56c 0x1062498b1458b15b 0xff9ffe3ff9e3c7ff 0xffe7ff8ffe78f1ff

def z968 : W := mkw 0x9ffff59b6cf9b619 0xa7fffd66db3e6d86 0xffffffffffffff1d 0xffffffffffffffc7

def z969 : W := mkw 0x0022809b60000001 0x0008a026d8000000 0xd4679ffff0000000 0xb519e7fffc000000

def z970 : W := mkw 0x1ffff59b6c993201 0x87fffd66db264c80 0xfffffffff71e3f00 0xfffffffffdc78fc0

def z971 : W := mkw 0x1dbff59b60000001 0x076ffd66d8000000 0x5c1ffffff0000000 0xd707fffffc000000

def z972 : W := mkw 0x00005836820248b4 0x4000160da080922d 0x7c1e783f8e03f8ff 0xdf079e0fe380fe3f

def z973 : W := mkw 0x0c1400368c036824 0x4305000da300da09 0x7c1e603f8e03f8ff 0xdf07980fe380fe3f

def z974 : W := mkw 0x20000a64930f7be4 0x4800029924c3def9 0x20000000071fffe2 0x0800000001c7fff8

def z975 : W := mkw 0x1f7fd09320000000 0x07dff424c8000000 0xdffffffff0000000 0xf7fffffffc000000

def z976 : W := mkw 0x8ec077400db40058 0x23b01dd0036d0016 0xebe067c009fc00ff 0xfaf819f0027f003f

def z977 : W := mkw 0x1ffff59b6c000011 0x07fffd66db000004 0xdffffffff800001d 0xf7fffffffe000007

def z978 : W := mkw 0x1f7f81812cd9b601 0x87dfe0604b366d80 0xbfff81c00fffff00 0xefffe07003ffffc0

def z979 : W := mkw 0x1ffff59b6cd08401 0x07fffd66db342100 0xffffffffffffc700 0xfffffffffffff1c0

def z980 : W := mkw 0x8ed47f520fb400d8 0x23b51fd483ed0036 0xeff87fdc0ffc00ff 0xfbfe1ff703ff003f

def z981 : W := mkw 0x0c145836820248a4 0x0305160da0809229 0x7c1e783f8e03f8ff 0xdf079e0fe380fe3f

def z982 : W := mkw 0x001458368e0368b4 0x4005160da380da2d 0x701e783f8e03f8ff 0x1c079e0fe380fe3f

def z983 : W := mkw 0x0e5458368e9368b4 0x4395160da3a4da2d 0x7f9e783f8ee3f8ff 0xdfe79e0fe3b8fe3f

def z984 : W := mkw 0x8ed47f528fb528d8 0x63b51fd4a3ed4a36 0xfffe7fc38ffff8ff 0xffff9ff0e3fffe3f

def z985 : W := mkw 0x0c14503680036824 0x4305140da000da09 0x7c1e783f8803f8ff 0xdf079e0fe200fe3f

def z986 : W := mkw 0x3e76d8d3ae9d3a90 0xcf9db634eba74ea4 0x046619c3861c3800 0x01198670e1870e00

def z987 : W := mkw 0x001408368e0368b4 0x4005020da380da2d 0x781e603f8e03f8ff 0xde07980fe380fe3f

def z988 : W := mkw 0x1ffff59b6049b601 0x87fffd66d8126d80 0xfffffffff71fff00 0xfffffffffdc7ffc0

def z989 : W := mkw 0x0e5400000cd9b600 0x8395000003366d80 0xbffe00000fffff00 0xefff800003ffffc0

def z990 : W := mkw 0x60000a64934edfe4 0x1800029924d3b7f9 0x20000000071fffe2 0x0800000001c7fff8

def z991 : W := mkw 0x4189242c5062c52c 0x1062490b1418b14b 0x7b99e03c78e3c7ff 0xdee6780f1e38f1ff

def z992 : W := mkw 0x1f7f809b60000001 0x07dfe026d8000000 0xdfff9ffff0000000 0xf7ffe7fffc000000

def z993 : W := mkw 0x136b80000cd9b600 0x84dae00003366d80 0xbbf980000fffff00 0xeefe600003ffffc0

def z994 : W := mkw 0x008026241122416c 0x002009890448905b 0xfb99e63c79e3c7ff 0xfee6798f1e78f1ff

def z995 : W := mkw 0x1f7fd0120cd9b610 0xc7dff40483366d84 0xbfff80000fffff00 0xefffe00003ffffc0

def z996 : W := mkw 0x1ffff59b60000001 0x07fffd66d8000000 0xfffffffff6023800 0xfffffffffd808e00

def z997 : W := mkw 0x1ffff59b60000001 0x07fffd66d8000000 0x5b9ffffff0000000 0x56e7fffffc000000

def z998 : W := mkw 0x0c1408248e0368a4 0x030502092380da29 0x7c1e783f8e03f8ff 0xdf079e0fe380fe3f

def z999 : W := mkw 0x00145836820368b4 0x4005160da080da2d 0x781e783f8803f8ff 0xde079e0fe200fe3f

def z1000 : W := mkw 0xae76d9d3ae9d3a90 0x6b9db674eba74ea4 0x046619c3861c3800 0x01198670e1870e00

def z1001 : W := mkw 0x8ed47f400fb400d8 0x23b51fd003ed0036 0xfffe7fc00ffc00ff 0xffff9ff003ff003f

def z1002 : W := mkw 0x4189266c5166c56c 0x1062499b1459b15b 0xfbf9e7fc79ffc7ff 0xfefe79ff1e7ff1ff

def z1003 : W := mkw 0x1ffff59b60d08401 0x87fffd66d8342100 0xdffffffff0e00000 0xf7fffffffc380000

def z1004 : W := mkw 0x613f80bff04bff24 0x584fe02ffc12ffc9 0x101f803ff003ff00 0x0407e00ffc00ffc0

def z1005 : W := mkw 0x1ffff59b6c981201 0x07fffd66db260480 0xfffffffffffe3f00 0xffffffffffff8fc0

def z1006 : W := mkw 0x00a2f59b60000001 0x0028bd66d8000000 0x5007fffff0000000 0x1401fffffc000000

def z1007 : W := mkw 0x1ffff59b6cd89601 0x87fffd66db362580 0xfffffffffffc0700 0xffffffffffff01c0

def z1008 : W := mkw 0x80807f40032400d8 0x20201fd000c90036 0xefe07fc00ffc00ff 0xfbf81ff003ff003f

def z1009 : W := mkw 0x1ffff59b6c993201 0x87fffd66db264c80 0xfffffffffe1ff800 0xffffffffff87fe00

def z1010 : W := mkw 0x8ed47f528fb528d8 0x63b51fd4a3ed4a36 0xfffe7fff8ffc38ff 0xffff9fffe3ff0e3f

def z1011 : W := mkw 0x1febf59b60000001 0x07fafd66d8000000 0xcfe1fffff0000000 0xf3f87ffffc000000

def z1012 : W := mkw 0x1ffff59b6c912001 0x87fffd66db244800 0xdffffffff0000000 0xf7fffffffc000000

def z1013 : W := mkw 0x1f5d00000cd9b600 0x87d7400003366d80 0xaff800000fffff00 0xebfe000003ffffc0

def z1014 : W := mkw 0x012b80000cd9b600 0x804ae00003366d80 0xbfff80000fffff00 0xefffe00003ffffc0

def z1015 : W := mkw 0x8e5459368e9368b4 0x6395164da3a4da2d 0x7c1e783f8e03f8ff 0xdf079e0fe380fe3f

def z1016 : W := mkw 0x0080759b60000001 0x00201d66d8000000 0xd001fffff0000000 0xb4007ffffc000000

def z1017 : W := mkw 0x000000000cd9b600 0x8000000003366d80 0xab8000000fffff00 0xeae0000003ffffc0

def z1018 : W := mkw 0x0189759b60000001 0x00625d66d8000000 0x4b987ffff0000000 0x52e61ffffc000000

def z1019 : W := mkw 0x20228ac1b30c1bc0 0x0808a2b06cc306f0 0xe4679fc3f71c3fe2 0xb919e7f0fdc70ff8

def z1020 : W := mkw 0x1e76d19320000001 0x079db464c8000000 0xdc7ffffff0000000 0xf71ffffffc000000

def z1021 : W := mkw 0x82c0274001b40048 0x20b009d0006d0012 0xa3e007c009fc00ff 0x28f801f0027f003f

def z1022 : W := mkw 0x1fdd759b60000001 0x07f75d66d8000000 0x5f9e7ffff0000000 0xd7e79ffffc000000

def z1023 : W := mkw 0x0fc9759b60000001 0x03f25d66d8000000 0xdff9fffff0000000 0xf7fe7ffffc000000

def z1024 : W := mkw 0x1ffff59b60012001 0x07fffd66d8004800 0xdffffffff003f800 0xf7fffffffc00fe00

def z1025 : W := mkw 0x1e5458368e9368b4 0xc795160da3a4da2d 0x7c1e783f8e03f8ff 0xdf079e0fe380fe3f

def z1026 : W := mkw 0x1ffff59b6041a401 0x87fffd66d8106900 0xdffffffff001c000 0xf7fffffffc007000

def z1027 : W := mkw 0x1ffff59b6c093201 0x07fffd66db024c80 0xffffffffff1fff00 0xffffffffffc7ffc0

def z1028 : W := mkw 0x134900000cd9b600 0x84d2400003366d80 0x238000000fffff00 0x08e0000003ffffc0

def z1029 : W := mkw 0x4189262c5162c56c 0x1062498b1458b15b 0x5b99e63c78e3c7ff 0x56e6798f1e38f1ff

def z1030 : W := mkw 0x11bfa49b60000001 0x046fe926d8000000 0xdffffffff0000000 0xf7fffffffc000000

def z1031 : W := mkw 0x0ec0759b6c900001 0x03b01d66db240000 0xefe07ffffffc0000 0xfbf81fffffff0000

def z1032 : W := mkw 0x1f7fd0120cd9b600 0x87dff40483366d80 0xbfffe01c0fffff00 0xeffff80703ffffc0

def z1033 : W := mkw 0x0e405a400f9400d0 0x0390169003e50034 0xefe07fc00ffc00ff 0xfbf81ff003ff003f

def z1034 : W := mkw 0x0c94759b60000001 0x03251d66d8000000 0x44067ffff0000000 0x11019ffffc000000

def z1035 : W := mkw 0x00140836820368a4 0x4005020da080da29 0x7c1e783f8e03f8ff 0xdf079e0fe380fe3f

def z1036 : W := mkw 0x1ffff59b6c993201 0x87fffd66db264c80 0xfffffffffffc3800 0xffffffffffff0e00

def z1037 : W := mkw 0x1f5d00000cd9b600 0x87d7400003366d80 0x3f9e00000fffff00 0xcfe7800003ffffc0

def z1038 : W := mkw 0x0ef6f59320000000 0x03bdbd64c8000000 0xdffffffff0000000 0xf7fffffffc000000

def z1039 : W := mkw 0x82c0274001b40048 0x20b009d0006d0012 0xc3e067c001fc00ff 0x30f819f0007f003f

def z1040 : W := mkw 0x1f7f80812cd9b600 0x87dfe0204b366d80 0xbfff99c38fffff00 0xefffe670e3ffffc0

def z1041 : W := mkw 0x1ffff59b60081201 0x07fffd66d8020480 0xdffffffff61c3800 0xf7fffffffd870e00

def z1042 : W := mkw 0x1ffff59b6c000001 0x07fffd66db000000 0xfffffffffe000000 0xffffffffff800000

def z1043 : W := mkw 0x0036809320000000 0x000da024c8000000 0xd47f9ffff0000000 0xb51fe7fffc000000

def z1044 : W := mkw 0x9ed47f520fb400d9 0x27b51fd483ed0036 0xefe07fc00ffc00ff 0xfbf81ff003ff003f

def z1045 : W := mkw 0x0c1458168e016894 0x43051605a3805a25 0x6c1e781f8e01f8ff 0xdb079e07e3807e3f

def z1046 : W := mkw 0x00145836820368b4 0x4005160da080da2d 0x741e783f8603f8ff 0x9d079e0fe180fe3f

def z1047 : W := mkw 0x8ec07f400fb400d8 0x23b01fd003ed0036 0x2fe079c00ffc00ff 0x4bf81e7003ff003f

def z1048 : W := mkw 0x0000009b60000001 0x00000026d8000000 0x40001ffff0000000 0x100007fffc000000

def z1049 : W := mkw 0x9ffff59b6cf1a419 0xa7fffd66db3c6906 0xdffffffff8e1c01d 0xf7fffffffe387007

def z1050 : W := mkw 0x20000a649fdffff4 0xc800029927f7fffd 0x200000000fffffff 0x0800000003ffffff

def z1051 : W := mkw 0x0c1458368e0368b4 0x4305160da380da2d 0xfc1ff83f8f03ffff 0xff07fe0fe3c0ffff

def z1052 : W := mkw 0x1ffff59b6c012011 0x47fffd66db004804 0xdffffffff0000000 0xf7fffffffc000000

def z1053 : W := mkw 0x13ebf59b60000001 0x04fafd66d8000000 0xdbf9fffff0000000 0xf6fe7ffffc000000

def z1054 : W := mkw 0x73eba7c9716c9749 0x1cfae9f25c5b25d2 0x83e187c071fc0700 0x20f861f01c7f01c0

def z1055 : W := mkw 0x113f809b60000001 0x044fe026d8000000 0x501f9ffff0000000 0x1407e7fffc000000

def z1056 : W := mkw 0x1ffff59b6cd9b601 0x87fffd66db366d80 0xdffffffff8e3ff00 0xf7fffffffe38ffc0

def z1057 : W := mkw 0x1f7f80812cd9b600 0x87dfe0204b366d80 0xbfff8023ffffff00 0xefffe008ffffffc0

def z1058 : W := mkw 0x0f4900000cd9b600 0x83d2400003366d80 0xbff980000fffff00 0xeffe600003ffffc0

def z1059 : W := mkw 0x20228ae1b30e1be0 0x0808a2b86cc386f8 0x54679fe3f61e3fe2 0x1519e7f8fd878ff8

def z1060 : W := mkw 0x1f5d00000cd9b600 0x87d7400003366d80 0xbb9980000fffff00 0xeee6600003ffffc0

def z1061 : W := mkw 0x1ffff59b60093201 0x87fffd66d8024c80 0xdffffffff0003800 0xf7fffffffc000e00

def z1062 : W := mkw 0x1ffff59b60200009 0x07fffd66d8080002 0xdffffffff8e0001d 0xf7fffffffe380007

def z1063 : W := mkw 0x10b6f59b60000001 0x042dbd66d8000000 0x40067ffff0000000 0x10019ffffc000000

def z1064 : W := mkw 0x137f800000d9b600 0x84dfe00000366d80 0xb7ff800007ffff00 0xadffe00001ffffc0

def z1065 : W := mkw 0x20228ae1b32e1be8 0x0808a2b86ccb86fa 0xf4679fe3fffe3fff 0xbd19e7f8ffff8fff

def z1066 : W := mkw 0x1f7f80000cd9b600 0x87dfe00003366d80 0xa7e780000fffff00 0x29f9e00003ffffc0

def z1067 : W := mkw 0x00a2f59b60000001 0x0028bd66d8000000 0x44667ffff0000000 0x11199ffffc000000

def z1068 : W := mkw 0x8ec07f400fb400d8 0x23b01fd003ed0036 0xffe67fc00ffe38ff 0xfff99ff003ff8e3f

def z1069 : W := mkw 0x1ef6f59b60000001 0x07bdbd66d8000000 0x5c7e7ffff0000000 0xd71f9ffffc000000

def z1070 : W := mkw 0x1ffff59b60000001 0x07fffd66d8000000 0xfffffffff71c0000 0xfffffffffdc70000

def z1071 : W := mkw 0x60000a649fffffec 0x9800029927fffffb 0x200000000fffffff 0x0800000003ffffff

def z1072 : W := mkw 0x0e5458368e9368b4 0x4395160da3a4da2d 0x7c7e783f8e1ff8ff 0xdf1f9e0fe387fe3f

def z1073 : W := mkw 0x0d3f80000c49b600 0x034fe00003126d80 0xbfff80000fffff00 0xefffe00003ffffc0

def z1074 : W := mkw 0x1ffff59b60000001 0x07fffd66d8000000 0xfffffffff80000ff 0xfffffffffe00003f

def z1075 : W := mkw 0x8ed47f400fb520d8 0x23b51fd003ed4836 0xefe67fc00ffc38ff 0xfbf99ff003ff0e3f

def z1076 : W := mkw 0x20228ae5b30e5be4 0x0808a2b96cc396f9 0xf467fffff71e3fff 0xbd19fffffdc78fff

def z1077 : W := mkw 0x1ffff59b60900001 0x07fffd66d8240000 0xdffffffff1fc0000 0xf7fffffffc7f0000

def z1078 : W := mkw 0x0080759b60000001 0x00201d66d8000000 0xc4607ffff0000000 0xb1181ffffc000000

def z1079 : W := mkw 0x1ffff59b60d9b601 0x87fffd66d8366d80 0xdffffffff1ffff00 0xf7fffffffc7fffc0

def z1080 : W := mkw 0x0022d09320000000 0x0008b424c8000000 0xd467fffff0000000 0xb519fffffc000000

def z1081 : W := mkw 0x0c36d0932c093200 0x030db424cb024c80 0xfc7fffffff1fff00 0xff1fffffffc7ffc0

def z1082 : W := mkw 0x0c807e400f2400d8 0x03201f9003c90036 0xefe07fc00ffc00ff 0xfbf81ff003ff003f

def z1083 : W := mkw 0x1ffff59b6cd1a401 0x87fffd66db346900 0xfffffffff9e3c700 0xfffffffffe78f1c0

def z1084 : W := mkw 0x1ffff59b60408401 0x07fffd66d8102100 0xdffffffff003c700 0xf7fffffffc00f1c0

def z1085 : W := mkw 0x01aba48960489600 0x006ae92258122580 0xffffffffffffff00 0xffffffffffffffc0

def z1086 : W := mkw 0x8ec07f400fb400d8 0x23b01fd003ed0036 0x4fe07fc00efc00ff 0x53f81ff003bf003f

def z1087 : W := mkw 0x20000a649f0769f4 0x4800029927c1da7d 0x200000000e03f8ff 0x080000000380fe3f

def z1088 : W := mkw 0x0189759b60000001 0x00625d66d8000000 0x5019fffff0000000 0x14067ffffc000000

def z1089 : W := mkw 0x1f7f80000cd9b600 0x87dfe00003366d80 0xffff98238fffff00 0xffffe608e3ffffc0

def z1090 : W := mkw 0x0e5458368e0368b4 0x4395160da380da2d 0xfffe783f8e03f8ff 0xffff9e0fe380fe3f

def z1091 : W := mkw 0x010900000cd9b600 0x8042400003366d80 0x2b9800000fffff00 0x4ae6000003ffffc0

def z1092 : W := mkw 0x20228ae1b30e1be0 0x0808a2b86cc386f8 0xc4679fe3f71c3fe2 0x3119e7f8fdc70ff8

def z1093 : W := mkw 0x82c02f4003b400c8 0x20b00bd000ed0032 0xefe07fc00ffc00ff 0xfbf81ff003ff003f

def z1094 : W := mkw 0x612b8a64936edfec 0x184ae29924dbb7fb 0xbfff80000fffffff 0xefffe00003ffffff

def z1095 : W := mkw 0x1f7f80932cd9b601 0x87dfe024cb366d80 0xbfff80038fffff00 0xefffe000e3ffffc0

def z1096 : W := mkw 0x1fffa4896cd9b600 0x87ffe9225b366d80 0xffffffffffffff00 0xffffffffffffffc0

def z1097 : W := mkw 0x20228ac1b30c1bc0 0x0808a2b06cc306f0 0xd4679fe3f71c3f00 0xb519e7f8fdc70fc0

def z1098 : W := mkw 0xa0000a649fbf7bfc 0x6800029927efdeff 0x200000000fffffff 0x0800000003ffffff

def z1099 : W := mkw 0x1f7fd0000cd9b610 0x87dff40003366d84 0xbfffe0000fffff1d 0xeffff80003ffffc7

def z1100 : W := mkw 0x8ec07f401fb401d8 0x23b01fd007ed0076 0xefe1ffc07ffc07ff 0xfbf87ff01fff01ff

def z1101 : W := mkw 0x0109000000489600 0x0042400000122580 0xbb9980000fffff00 0xeee6600003ffffc0

def z1102 : W := mkw 0x1ffff59b60000001 0x07fffd66d8000000 0x97ff9ffff0000000 0x25ffe7fffc000000

def z1103 : W := mkw 0xcec07f485fb401d8 0x33b01fd217ed0076 0xefe07fc07ffc00ff 0xfbf81ff01fff003f

def z1104 : W := mkw 0x0e5459368e0368b4 0x4395164da380da2d 0x7c7e79ff8e03f8ff 0xdf1f9e7fe380fe3f

def z1105 : W := mkw 0x82c07f4003b400d8 0x20b01fd000ed0036 0xe7e07fc007fc00ff 0xb9f81ff001ff003f

def z1106 : W := mkw 0x9ed47f400fb520d8 0xa7b51fd003ed4836 0xefe07fc00ffc00ff 0xfbf81ff003ff003f

def z1107 : W := mkw 0x8ec07f400fb400d8 0x23b01fd003ed0036 0xffe67fe38ffc00ff 0xfff99ff8e3ff003f

def z1108 : W := mkw 0x1f7f80896cd9b601 0x87dfe0225b366d80 0xbfff80007fffff00 0xefffe0001fffffc0

def z1109 : W := mkw 0x20000a64930e5bf4 0x4800029924c396fd 0x20000000071e3fff 0x0800000001c78fff

def z1110 : W := mkw 0x012b808960000000 0x004ae02258000000 0xd47f9ffff0000000 0xb51fe7fffc000000

def z1111 : W := mkw 0x1ffff59b60408401 0x07fffd66d8102100 0xdffffffff1e00700 0xf7fffffffc7801c0

def z1112 : W := mkw 0x010902241142c564 0x004240890450b159 0xfb99e63c79e3c7ff 0xfee6798f1e78f1ff

def z1113 : W := mkw 0x1f7fd1932cd9b601 0x87dff464cb366d80 0xfffff9ff8fffff00 0xfffffe7fe3ffffc0

def z1114 : W := mkw 0x1ffff59b60081201 0x07fffd66d8020480 0xdffffffff0023f00 0xf7fffffffc008fc0

def z1115 : W := mkw 0x1ffff59b60489601 0x87fffd66d8122580 0xdffffffff0000700 0xf7fffffffc0001c0

def z1116 : W := mkw 0x82c02f400fb400d8 0x20b00bd003ed0036 0xebe067c00ffc00ff 0xfaf819f003ff003f

def z1117 : W := mkw 0x1ffff59b60000001 0x07fffd66d8000000 0xcbf9fffff0000000 0x72fe7ffffc000000

def z1118 : W := mkw 0x4189262c5162c56c 0x1062498b1458b15b 0xff9fe63c7fe3ffff 0xffe7f98f1ff8ffff

def z1119 : W := mkw 0x202288e1b20e1ba0 0x0808a2386c8386e8 0xd4679fe3f61e3f00 0xb519e7f8fd878fc0

def z1120 : W := mkw 0x1f7f80000cd9b600 0x87dfe00003366d80 0xffff9fc00fffff00 0xffffe7f003ffffc0

def z1121 : W := mkw 0x8ec07f400fb400d8 0x23b01fd003ed0036 0xabe067c00ffc00ff 0x6af819f003ff003f

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z8,z6]),(0,[z1,z9,z3,z10,z4,z5,z6]),(0,[z1,z11,z3,z10,z4,z5,z6]),(1,[z1,z3,z12,z13,z5,z6]),(0,[z14,z1,z3,z10,z4,z5,z6])],[(0,[z1,z15,z10,z16,z4,z5,z6]),(0,[z1,z3,z17,z10,z4,z5,z6]),(0,[z18,z1,z3,z10,z4,z5,z6]),(0,[z19,z1,z3,z16,z4,z5,z6]),(1,[z20,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z21,z6])],[(0,[z7,z1,z22,z3,z4,z5,z6]),(1,[z1,z23,z3,z4,z5,z6]),(0,[z1,z24,z3,z10,z4,z5,z6]),(0,[z25,z1,z3,z26,z4,z5,z6]),(1,[z1,z27,z10,z4,z28,z6]),(0,[z1,z3,z10,z29,z4,z5,z6]),(0,[z1,z3,z10,z30,z4,z5,z6])],[(0,[z0,z1,z3,z16,z4,z5,z6]),(0,[z31,z7,z1,z3,z4,z5,z6]),(1,[z1,z32,z10,z4,z5,z6])],[(0,[z1,z33,z3,z10,z4,z5,z6]),(0,[z7,z1,z3,z4,z34,z5,z6])],[(0,[z1,z3,z10,z4,z5,z35,z6]),(0,[z36,z1,z3,z10,z4,z37,z6]),(0,[z1,z38,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z39,z6]),(1,[z1,z3,z10,z40,z5,z41])],[(0,[z1,z3,z10,z4,z5,z6,z42]),(0,[z1,z43,z3,z10,z4,z5,z6])],[(0,[z44,z1,z3,z16,z4,z5,z6]),(0,[z1,z45,z3,z10,z4,z5,z6]),(0,[z7,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z46,z5,z6])]],
   [[(0,[z1,z3,z10,z47,z4,z5,z6]),(0,[z48,z1,z3,z10,z4,z5,z6]),(0,[z49,z1,z3,z10,z4,z5,z6]),(0,[z50,z1,z3,z10,z4,z51,z6])],[(0,[z52,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z53,z5,z6])],[(0,[z1,z3,z10,z4,z54,z5,z6]),(0,[z55,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z13,z4,z5,z6,z56]),(0,[z1,z3,z10,z4,z57,z5,z6])],[(0,[z58,z1,z3,z10,z59,z5,z6]),(0,[z1,z60,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z61,z6]),(0,[z1,z3,z10,z4,z62,z5,z6]),(0,[z63,z1,z3,z16,z4,z5,z6]),(0,[z64,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z65,z6]),(0,[z1,z3,z66,z10,z4,z5,z6]),(0,[z67,z1,z3,z10,z4,z5,z6]),(0,[z68,z1,z3,z10,z4,z5,z6])],[(0,[z7,z58,z1,z3,z4,z5,z6]),(0,[z69,z1,z3,z10,z4,z5,z6]),(0,[z1,z70,z43,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z71,z5,z6])],[(0,[z72,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z16,z4,z5,z65,z6])],[(0,[z1,z3,z10,z73,z4,z5,z6]),(0,[z74,z3,z10,z4,z75,z5,z6]),(0,[z1,z3,z10,z76,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z56]),(0,[z1,z3,z10,z4,z51,z77,z6])],[(0,[z58,z3,z10,z78,z4,z5,z6]),(0,[z1,z3,z16,z4,z5,z79,z6]),(0,[z80,z1,z10,z81,z4,z5,z6]),(0,[z36,z1,z3,z10,z4,z82,z6])]],
   [[(0,[z3,z83,z10,z4,z5,z6,z42]),(0,[z1,z3,z10,z4,z5,z84,z6]),(0,[z7,z1,z3,z4,z5,z85,z6])],[(0,[z0,z1,z83,z10,z4,z5,z6])],[(0,[z7,z1,z3,z4,z5,z86,z6]),(0,[z1,z3,z10,z4,z5,z87,z86]),(0,[z1,z3,z10,z4,z5,z6,z88]),(0,[z89,z1,z3,z10,z4,z5,z6])],[(0,[z1,z3,z4,z5,z90,z65,z6])],[(0,[z1,z3,z10,z4,z91,z5,z6]),(1,[z1,z3,z92,z4,z5,z6]),(0,[z1,z93,z3,z10,z4,z5,z6]),(0,[z1,z94,z95,z3,z4,z5,z6])],[(0,[z96,z1,z3,z10,z4,z5,z6]),(0,[z50,z1,z3,z10,z4,z5,z42]),(0,[z19,z1,z3,z10,z5,z6,z97])],[(0,[z1,z3,z3,z10,z4,z5,z6]),(0,[z98,z1,z3,z10,z4,z5,z6]),(0,[z99,z1,z3,z13,z4,z5,z6]),(0,[z1,z3,z16,z4,z5,z6,z100]),(0,[z101,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z102,z6]),(0,[z1,z95,z3,z10,z4,z5,z87])],[(0,[z1,z23,z3,z4,z59,z5,z6])]],
   [[(0,[z1,z103,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z104,z4,z5,z6])],[(0,[z105,z1,z3,z10,z4,z5,z6]),(0,[z106,z1,z3,z10,z4,z5,z6]),(1,[z106,z15,z10,z4,z5,z6]),(0,[z107,z1,z3,z10,z4,z5,z6]),(1,[z1,z108,z10,z81,z5,z6]),(0,[z1,z3,z10,z109,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z110,z6]),(0,[z1,z3,z10,z4,z5,z6,z111])],[(0,[z1,z3,z10,z4,z5,z112,z6]),(0,[z1,z113,z3,z10,z4,z5,z6]),(0,[z114,z7,z1,z3,z4,z5,z6]),(0,[z1,z115,z3,z10,z4,z5,z6]),(1,[z116,z1,z3,z4,z5,z6]),(0,[z1,z70,z3,z10,z4,z5,z117]),(0,[z1,z95,z3,z10,z4,z5,z56])],[(0,[z1,z3,z10,z4,z59,z5,z6]),(0,[z1,z3,z118,z10,z4,z5,z6]),(0,[z1,z3,z119,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z120,z6]),(0,[z63,z7,z1,z10,z4,z5,z6])],[(0,[z1,z3,z10,z121,z4,z5,z6]),(0,[z7,z1,z3,z81,z4,z5,z6]),(0,[z122,z1,z3,z4,z123,z5,z6]),(0,[z1,z3,z10,z4,z124,z5,z6])],[(1,[z7,z1,z16,z4,z5,z6]),(0,[z25,z1,z3,z10,z81,z5,z6]),(0,[z125,z1,z3,z10,z4,z5,z6]),(0,[z126,z1,z3,z10,z4,z5,z6]),(0,[z19,z1,z3,z10,z4,z51,z5])],[(0,[z1,z3,z10,z4,z5,z127,z6]),(0,[z114,z1,z3,z10,z128,z5,z6]),(0,[z1,z3,z10,z4,z5,z129,z6]),(0,[z1,z3,z16,z81,z4,z5,z6]),(0,[z7,z1,z3,z4,z28,z5,z6]),(0,[z7,z1,z3,z4,z130,z5,z6]),(0,[z122,z1,z95,z3,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z131,z6]),(0,[z1,z3,z10,z4,z5,z6,z132]),(0,[z1,z3,z10,z4,z5,z6,z133])],[(1,[z1,z134,z3,z4,z5,z6]),(0,[z1,z3,z10,z4,z135,z5,z6]),(0,[z1,z3,z16,z4,z75,z5,z6]),(0,[z1,z136,z3,z10,z4,z5,z6]),(0,[z137,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z138,z5,z6]),(0,[z1,z3,z10,z4,z5,z139,z6]),(0,[z1,z3,z140,z10,z4,z5,z6])]],
   [[(0,[z0,z1,z3,z141,z4,z5,z6]),(0,[z1,z142,z3,z10,z4,z5,z6]),(0,[z143,z1,z3,z16,z4,z5,z6]),(0,[z1,z3,z10,z4,z144,z5,z6]),(0,[z1,z3,z16,z4,z130,z5,z6]),(0,[z1,z145,z3,z10,z4,z5,z6]),(0,[z146,z1,z3,z10,z4,z5,z6])],[(0,[z3,z10,z78,z4,z59,z5,z6]),(1,[z1,z3,z10,z147,z5,z6]),(0,[z1,z3,z10,z4,z148,z5,z6]),(0,[z149,z1,z3,z10,z4,z5,z6]),(0,[z7,z1,z3,z13,z4,z5,z6]),(0,[z1,z3,z10,z4,z123,z5,z6]),(0,[z1,z3,z10,z4,z5,z150,z6]),(0,[z1,z3,z10,z151,z4,z5,z6])],[(0,[z143,z1,z152,z10,z4,z5,z6]),(0,[z114,z3,z10,z4,z5,z6,z42]),(0,[z1,z3,z10,z4,z5,z6,z153]),(0,[z36,z1,z3,z4,z5,z37,z6]),(0,[z1,z3,z10,z40,z5,z41,z6]),(0,[z1,z3,z10,z4,z5,z6,z154])],[(0,[z1,z3,z10,z4,z5,z155,z6]),(0,[z80,z1,z10,z16,z4,z5,z6]),(0,[z156,z7,z1,z3,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z157,z6]),(0,[z1,z95,z3,z10,z4,z5,z6]),(0,[z1,z10,z4,z5,z158,z65,z6]),(0,[z1,z3,z10,z4,z5,z159,z6]),(0,[z1,z3,z10,z160,z4,z5,z6])],[(0,[z1,z161,z3,z16,z4,z5,z6]),(0,[z25,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z162,z5,z6])],[(0,[z1,z163,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z164,z5,z6]),(0,[z165,z7,z1,z3,z4,z5,z6]),(0,[z1,z3,z166,z10,z4,z5,z6]),(0,[z167,z1,z10,z4,z5,z65,z6])],[(1,[z1,z3,z10,z4,z5,z168]),(0,[z1,z3,z10,z4,z169,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z170]),(0,[z1,z3,z171,z10,z4,z5,z6]),(1,[z1,z3,z10,z4,z51,z77])],[(0,[z1,z3,z32,z10,z4,z5,z6])]],
   [[(0,[z1,z3,z10,z4,z51,z5,z42]),(1,[z1,z3,z172,z4,z5,z6]),(1,[z1,z3,z173,z4,z5,z6])],[(0,[z174,z1,z3,z10,z4,z5,z6]),(1,[z80,z1,z10,z4,z175,z6]),(0,[z1,z3,z10,z4,z5,z6,z176])],[(0,[z1,z3,z10,z177,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z178]),(0,[z1,z179,z3,z10,z4,z5,z6]),(0,[z19,z1,z3,z10,z40,z5,z6])],[(0,[z180,z1,z3,z16,z4,z5,z6]),(0,[z1,z3,z16,z40,z4,z5,z6]),(0,[z1,z27,z3,z10,z4,z5,z6]),(0,[z122,z1,z181,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z90,z6]),(0,[z1,z3,z10,z4,z51,z5,z77])],[(0,[z182,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z183,z6]),(0,[z1,z95,z140,z10,z4,z5,z6])],[(0,[z1,z3,z10,z4,z5,z6,z184]),(0,[z25,z1,z10,z4,z138,z5,z6]),(1,[z185,z1,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z186,z6]),(1,[z187,z1,z3,z10,z4,z5]),(0,[z1,z3,z10,z4,z5,z6,z188])],[(1,[z99,z22,z3,z4,z5,z6]),(0,[z99,z122,z1,z3,z4,z5,z6]),(0,[z1,z3,z10,z78,z4,z5,z6]),(0,[z96,z3,z10,z4,z75,z5,z6]),(1,[z1,z43,z10,z4,z5,z85]),(0,[z189,z1,z3,z10,z4,z5,z6])],[(0,[z114,z96,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z190,z5,z6]),(0,[z1,z191,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z192,z5,z6])]],
   [[],[(0,[z193,z1,z3,z10,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z175,z6]),(0,[z1,z70,z3,z29,z4,z5,z6])],[(0,[z143,z1,z3,z10,z4,z5,z194]),(0,[z1,z3,z10,z195,z4,z5,z6])],[(0,[z196,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z16,z4,z5,z175,z6]),(0,[z1,z70,z10,z16,z4,z5,z6]),(0,[z1,z3,z10,z197,z130,z5,z6]),(0,[z1,z3,z198,z10,z4,z5,z6]),(0,[z50,z1,z3,z10,z4,z5,z6])],[(0,[z143,z1,z199,z10,z4,z5,z6]),(0,[z1,z3,z10,z200,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z201]),(0,[z1,z3,z10,z4,z5,z202,z6]),(0,[z1,z3,z10,z4,z203,z5,z6]),(0,[z1,z3,z10,z4,z5,z204,z6])],[(0,[z74,z58,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z205,z6]),(0,[z1,z3,z10,z26,z4,z5,z6]),(0,[z80,z1,z27,z10,z4,z5,z6]),(0,[z1,z3,z13,z4,z82,z5,z6])],[(0,[z1,z22,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z92,z4,z5,z6]),(1,[z1,z3,z10,z4,z5,z206]),(0,[z1,z3,z10,z207,z4,z5,z6]),(0,[z208,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z209,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z210])],[(0,[z211,z1,z3,z10,z4,z5,z6]),(0,[z15,z3,z83,z10,z4,z5,z6]),(0,[z1,z15,z3,z212,z4,z5,z6]),(0,[z1,z3,z10,z4,z213,z5,z6]),(0,[z214,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z215,z6]),(1,[z36,z1,z3,z4,z37,z6]),(0,[z1,z216,z3,z10,z4,z5,z6])]],
   [[(0,[z74,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z217,z6]),(0,[z1,z3,z10,z218,z4,z5,z6])],[(0,[z219,z1,z3,z10,z4,z5,z6]),(0,[z220,z1,z3,z10,z4,z5,z6]),(0,[z221,z1,z3,z10,z4,z5,z6]),(0,[z7,z1,z3,z4,z51,z5,z6]),(0,[z7,z1,z3,z4,z82,z5,z6]),(0,[z1,z3,z222,z10,z4,z5,z6])],[(0,[z1,z3,z10,z4,z5,z223,z6]),(0,[z1,z3,z10,z212,z4,z5,z6]),(0,[z44,z1,z3,z10,z4,z5,z42])],[(0,[z1,z3,z10,z4,z5,z224,z6]),(0,[z1,z3,z16,z4,z5,z225,z6]),(0,[z1,z3,z10,z4,z226,z5,z6]),(0,[z227,z1,z3,z10,z4,z5,z6]),(0,[z228,z3,z10,z4,z5,z65,z6]),(0,[z1,z3,z10,z4,z5,z229,z6])],[(0,[z1,z3,z10,z4,z5,z230,z6]),(0,[z231,z1,z3,z10,z4,z5,z6]),(0,[z232,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z233,z6])],[(0,[z0,z1,z15,z10,z4,z5,z6]),(0,[z234,z1,z3,z10,z4,z5,z235]),(0,[z1,z3,z10,z4,z5,z236,z6]),(0,[z1,z3,z10,z4,z5,z6,z237]),(0,[z1,z3,z238,z10,z4,z5,z6]),(0,[z1,z95,z3,z13,z4,z5,z6]),(0,[z239,z1,z3,z10,z4,z5,z6])],[(1,[z1,z140,z10,z4,z5,z6])],[(0,[z1,z240,z3,z10,z4,z5,z6]),(0,[z1,z94,z3,z10,z4,z5,z56])]],
   [[(0,[z1,z3,z10,z4,z5,z241,z6]),(0,[z1,z242,z3,z10,z4,z5,z6]),(0,[z7,z1,z161,z3,z4,z5,z6]),(0,[z243,z1,z3,z10,z4,z5,z6])],[(0,[z234,z1,z3,z10,z4,z5,z206]),(0,[z1,z3,z10,z4,z244,z5,z6]),(0,[z187,z1,z3,z10,z4,z5,z65])],[(0,[z245,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z246,z6]),(0,[z1,z3,z10,z4,z5,z85,z42]),(0,[z247,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z248,z4,z5,z6]),(0,[z249,z1,z3,z10,z5,z65,z6])],[(0,[z1,z3,z10,z250,z4,z5,z6])],[(0,[z1,z3,z10,z78,z5,z65,z6]),(0,[z1,z3,z10,z40,z4,z51,z5])],[(0,[z1,z251,z3,z10,z4,z5,z6]),(0,[z63,z1,z15,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z252,z5,z6]),(0,[z7,z234,z1,z3,z4,z5,z6]),(0,[z1,z3,z16,z253,z4,z5,z6])],[(0,[z143,z1,z3,z10,z4,z5,z254]),(0,[z1,z3,z10,z4,z255,z5,z6]),(0,[z1,z3,z256,z10,z4,z5,z6]),(0,[z257,z1,z3,z10,z4,z5,z6])],[(1,[z1,z3,z10,z4,z5,z258]),(1,[z1,z15,z16,z4,z5,z6]),(0,[z1,z3,z10,z4,z259,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z260]),(0,[z261,z1,z3,z10,z4,z5,z6])]],
   [[(0,[z1,z3,z10,z4,z5,z262,z6]),(0,[z1,z3,z16,z263,z4,z5,z6]),(0,[z264,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z265,z5,z6]),(0,[z1,z94,z3,z10,z4,z5,z6])],[(0,[z122,z1,z108,z3,z10,z5,z6]),(0,[z1,z3,z10,z4,z266,z5,z6]),(0,[z1,z267,z3,z10,z4,z5,z6])],[(0,[z114,z3,z10,z78,z4,z5,z6]),(0,[z1,z3,z10,z268,z4,z5,z6]),(0,[z122,z1,z269,z10,z4,z5,z6])],[(0,[z270,z1,z3,z10,z4,z5,z6]),(0,[z1,z108,z3,z16,z4,z5,z6]),(0,[z1,z10,z81,z4,z28,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z97])],[(0,[z1,z3,z10,z4,z5,z6,z271]),(0,[z1,z3,z10,z4,z5,z6,z272]),(0,[z1,z273,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z274,z6])],[(0,[z0,z3,z83,z10,z4,z5,z6]),(0,[z1,z3,z83,z10,z4,z5,z6]),(0,[z50,z1,z3,z10,z4,z5,z86]),(0,[z1,z3,z10,z4,z275,z5,z6]),(0,[z1,z276,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z197,z4,z5,z6])],[(0,[z114,z1,z3,z10,z4,z225,z6]),(0,[z25,z80,z1,z10,z4,z5,z6]),(0,[z1,z277,z3,z10,z4,z5,z6]),(0,[z1,z179,z95,z10,z4,z5,z6])],[(0,[z278,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z16,z4,z5,z6,z279]),(0,[z1,z280,z3,z10,z4,z5,z6]),(0,[z1,z3,z281,z10,z4,z5,z6]),(0,[z70,z20,z3,z10,z4,z5,z6]),(0,[z1,z3,z282,z10,z4,z5,z6]),(0,[z1,z94,z3,z4,z5,z6,z56])]],
   [[(0,[z283,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z8,z6]),(0,[z1,z3,z10,z4,z284,z5,z6]),(0,[z1,z43,z10,z4,z5,z85,z6])],[(0,[z1,z3,z10,z4,z5,z285,z6])],[(0,[z114,z1,z3,z10,z4,z75,z6]),(0,[z1,z3,z10,z4,z286,z5,z6]),(0,[z25,z1,z108,z10,z4,z5,z6]),(0,[z1,z3,z10,z287,z4,z5,z6]),(0,[z122,z1,z3,z10,z4,z5,z6]),(0,[z19,z1,z3,z10,z4,z5,z6])],[(0,[z288,z1,z3,z10,z4,z5,z6]),(0,[z143,z1,z3,z289,z4,z5,z6]),(0,[z1,z23,z3,z10,z4,z5,z6])],[(0,[z1,z15,z3,z10,z4,z5,z6]),(0,[z290,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z34,z5,z6]),(0,[z1,z3,z10,z4,z5,z291,z6]),(0,[z1,z292,z3,z10,z4,z5,z6])],[(0,[z234,z1,z3,z10,z4,z225,z6]),(0,[z1,z3,z10,z4,z5,z42,z56]),(0,[z1,z293,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z294,z5,z6]),(0,[z1,z295,z3,z10,z4,z5,z6]),(0,[z1,z269,z3,z10,z4,z5,z6]),(0,[z36,z1,z296,z3,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z297])],[(1,[z19,z1,z3,z10,z5,z97])],[(0,[z99,z143,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z10,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z100]),(0,[z1,z3,z10,z4,z298,z5,z6]),(0,[z299,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z300,z5,z6]),(0,[z1,z301,z3,z10,z4,z5,z6])]],
   [[(0,[z1,z3,z10,z4,z5,z6,z168]),(0,[z1,z3,z302,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z303,z6]),(0,[z304,z1,z3,z10,z4,z5,z6]),(0,[z1,z305,z3,z10,z4,z5,z6]),(0,[z306,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z12,z10,z13,z5,z6]),(0,[z307,z1,z3,z10,z4,z5,z6]),(1,[z1,z296,z3,z4,z82,z6]),(0,[z308,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z309,z10,z4,z5,z6])],[(0,[z310,z1,z3,z10,z4,z5,z6]),(0,[z311,z1,z3,z10,z4,z5,z6]),(0,[z234,z1,z3,z10,z4,z75,z6]),(0,[z1,z3,z10,z4,z5,z86,z56]),(1,[z7,z1,z3,z4,z5,z6]),(0,[z122,z1,z3,z4,z5,z6,z56]),(0,[z1,z3,z10,z4,z5,z6,z312])],[(0,[z1,z3,z16,z4,z313,z5,z6]),(0,[z116,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z314,z4,z5,z6]),(0,[z1,z315,z3,z4,z5,z41,z6])],[(1,[z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z316,z6]),(0,[z1,z3,z10,z4,z5,z65,z6])],[(0,[z1,z317,z3,z10,z4,z5,z6]),(0,[z63,z1,z3,z10,z4,z5,z6]),(0,[z318,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z319]),(0,[z1,z320,z3,z10,z4,z5,z6])],[(0,[z1,z3,z10,z4,z5,z321,z6]),(1,[z1,z3,z10,z128,z5,z6]),(0,[z1,z3,z10,z4,z5,z79,z6]),(0,[z322,z1,z3,z10,z4,z5,z6]),(0,[z323,z1,z3,z10,z4,z5,z6]),(1,[z167,z1,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z324,z5,z6])],[(0,[z1,z325,z3,z10,z4,z5,z6]),(1,[z1,z3,z16,z4,z5,z6]),(0,[z1,z3,z16,z4,z5,z326,z6]),(0,[z1,z3,z10,z4,z5,z327,z6]),(0,[z1,z3,z10,z4,z5,z6,z56]),(0,[z1,z3,z10,z4,z328,z5,z6])],[(0,[z1,z329,z3,z10,z4,z5,z6]),(0,[z1,z3,z330,z10,z4,z5,z6]),(0,[z331,z1,z3,z10,z4,z5,z6]),(0,[z7,z1,z3,z332,z4,z5,z6]),(0,[z1,z3,z10,z4,z333,z5,z6]),(0,[z1,z3,z10,z4,z334,z5,z6])]],
   [[(1,[z1,z152,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z335,z5,z6]),(0,[z7,z1,z3,z4,z75,z5,z6]),(0,[z1,z3,z10,z4,z5,z85,z6]),(0,[z336,z1,z3,z10,z4,z5,z6]),(0,[z337,z1,z3,z10,z4,z5,z6]),(0,[z1,z296,z3,z10,z4,z5,z6])],[(0,[z1,z3,z10,z4,z338,z5,z6]),(0,[z1,z27,z3,z173,z4,z5,z6]),(0,[z1,z3,z10,z4,z339,z5,z6])],[(0,[z1,z134,z15,z3,z4,z5,z6]),(0,[z114,z1,z3,z16,z4,z5,z6]),(0,[z1,z3,z340,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z86,z6]),(0,[z1,z3,z10,z4,z5,z6,z341])],[(0,[z7,z1,z3,z289,z4,z5,z6]),(0,[z99,z7,z1,z3,z4,z5,z6]),(0,[z1,z342,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z235,z6]),(0,[z7,z1,z3,z4,z5,z343,z6]),(0,[z1,z344,z3,z10,z4,z5,z6]),(1,[z1,z3,z4,z5,z6,z345])],[(0,[z1,z3,z10,z4,z346,z5,z6]),(0,[z1,z3,z347,z10,z4,z5,z6])],[(0,[z1,z83,z10,z16,z4,z5,z6]),(0,[z1,z3,z16,z289,z4,z5,z6]),(0,[z1,z161,z10,z16,z4,z5,z6]),(0,[z348,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z349]),(1,[z1,z350,z3,z4,z5,z6]),(0,[z1,z351,z3,z10,z4,z5,z6])],[(0,[z1,z3,z10,z4,z5,z6,z352]),(0,[z1,z3,z10,z4,z5,z6,z353]),(0,[z1,z3,z10,z4,z5,z6,z354])],[(1,[z74,z3,z10,z59,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z6]),(0,[z1,z3,z16,z4,z5,z87,z6]),(1,[z63,z7,z1,z4,z5,z6]),(1,[z1,z355,z3,z4,z5,z6]),(0,[z1,z356,z3,z10,z4,z5,z6]),(0,[z357,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z358,z6])]],
   [[(0,[z99,z1,z3,z16,z4,z5,z6]),(0,[z1,z3,z16,z4,z5,z77,z6]),(0,[z359,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z360,z6]),(0,[z3,z10,z4,z5,z77,z204,z6])],[(0,[z1,z3,z10,z4,z5,z361,z6]),(0,[z362,z1,z3,z10,z4,z5,z6]),(0,[z234,z1,z3,z16,z4,z5,z6]),(0,[z1,z363,z3,z10,z4,z5,z6]),(0,[z1,z3,z16,z4,z5,z37,z6]),(0,[z1,z3,z10,z4,z364,z5,z6]),(0,[z249,z1,z3,z10,z197,z5,z6])],[(0,[z1,z3,z10,z365,z4,z5,z6]),(0,[z1,z3,z16,z4,z5,z6,z117]),(0,[z1,z3,z10,z4,z5,z366,z6])],[(0,[z1,z3,z10,z78,z197,z5,z6]),(0,[z1,z70,z10,z4,z5,z6,z117]),(0,[z1,z3,z10,z4,z5,z233,z65])],[(0,[z367,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z368,z5,z6]),(0,[z1,z369,z3,z10,z4,z5,z6]),(0,[z370,z1,z3,z10,z4,z5,z6]),(0,[z7,z1,z3,z40,z4,z5,z6]),(0,[z1,z3,z10,z81,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z371,z6])],[],[(0,[z372,z1,z3,z10,z4,z5,z6]),(0,[z373,z1,z3,z10,z4,z5,z6]),(0,[z1,z24,z3,z16,z4,z5,z6]),(0,[z7,z69,z1,z3,z4,z5,z6]),(0,[z7,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z27,z3,z4,z5,z6]),(0,[z374,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z28,z5,z6]),(0,[z1,z3,z10,z4,z130,z5,z6]),(0,[z1,z3,z10,z5,z41,z6,z97])],[(0,[z1,z3,z10,z375,z4,z5,z6]),(0,[z55,z1,z3,z10,z16,z5,z6]),(0,[z249,z1,z3,z10,z4,z5,z6])]],
   [[(1,[z1,z3,z10,z4,z5,z194])],[(0,[z1,z376,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z377,z6]),(0,[z1,z3,z10,z4,z5,z6,z378]),(0,[z1,z3,z10,z13,z4,z5,z6]),(0,[z1,z296,z32,z10,z4,z5,z6])],[(1,[z1,z199,z10,z4,z5,z6]),(0,[z1,z379,z3,z10,z4,z5,z6]),(0,[z7,z44,z1,z3,z4,z5,z6]),(0,[z96,z1,z3,z10,z4,z5,z86]),(0,[z1,z43,z3,z16,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z380,z6])],[(0,[z3,z10,z78,z4,z75,z5,z6]),(0,[z7,z1,z3,z16,z4,z5,z6]),(0,[z116,z1,z108,z3,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z381,z6]),(0,[z1,z3,z10,z4,z5,z382,z6])],[(0,[z383,z1,z3,z10,z4,z5,z6]),(0,[z384,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z5,z6])],[(1,[z1,z3,z10,z4,z5,z235]),(0,[z1,z3,z385,z10,z4,z5,z6]),(0,[z1,z161,z3,z10,z4,z5,z6]),(0,[z1,z3,z16,z16,z4,z5,z6]),(0,[z1,z3,z386,z10,z4,z5,z6])],[(0,[z55,z1,z3,z16,z4,z5,z6]),(0,[z1,z387,z3,z16,z4,z5,z6]),(0,[z1,z388,z3,z10,z4,z5,z6]),(0,[z1,z108,z3,z10,z138,z5,z6]),(0,[z80,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z12,z10,z4,z5,z6])],[(0,[z106,z0,z3,z10,z4,z5,z6]),(0,[z1,z389,z3,z10,z4,z5,z6]),(0,[z25,z122,z1,z3,z10,z5,z6]),(0,[z122,z1,z3,z10,z13,z5,z6]),(0,[z228,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z197,z4,z65,z6]),(0,[z1,z3,z10,z4,z5,z6,z390])]],
   [[(0,[z58,z1,z3,z10,z4,z5,z6]),(0,[z96,z44,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z391,z4,z5,z6]),(0,[z7,z1,z43,z3,z4,z5,z6]),(0,[z1,z392,z3,z10,z4,z5,z6]),(0,[z1,z108,z10,z81,z4,z5,z6]),(0,[z1,z393,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z394]),(0,[z1,z3,z10,z130,z5,z65,z6]),(0,[z1,z3,z4,z5,z41,z6,z345])],[(0,[z395,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z396,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z397]),(0,[z398,z1,z3,z10,z4,z5,z6]),(0,[z1,z43,z3,z10,z4,z5,z85]),(0,[z19,z1,z3,z10,z4,z5,z97])],[(0,[z1,z3,z10,z4,z5,z85,z86]),(0,[z1,z3,z10,z4,z399,z5,z6]),(1,[z50,z1,z3,z10,z4,z100])],[(1,[z1,z3,z141,z4,z5,z6]),(0,[z1,z400,z3,z10,z4,z5,z6]),(0,[z1,z27,z3,z10,z4,z175,z6]),(0,[z1,z3,z10,z401,z4,z5,z6]),(1,[z1,z315,z3,z4,z5,z6])],[(0,[z7,z1,z3,z4,z5,z225,z6]),(0,[z96,z7,z1,z3,z4,z5,z6]),(0,[z25,z1,z10,z4,z28,z5,z6]),(0,[z1,z27,z3,z10,z4,z28,z6])],[(0,[z3,z10,z4,z5,z274,z65,z6])],[(0,[z1,z3,z402,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z403]),(0,[z1,z3,z10,z404,z4,z5,z6]),(0,[z1,z94,z3,z10,z4,z5,z87])],[(0,[z1,z3,z10,z4,z5,z405,z6]),(0,[z36,z1,z3,z10,z4,z5,z6]),(0,[z1,z406,z3,z10,z4,z5,z6])]],
   [[(0,[z106,z7,z1,z3,z4,z5,z6]),(0,[z1,z407,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z408,z4,z5,z6]),(0,[z1,z3,z119,z10,z16,z5,z6]),(0,[z105,z7,z1,z3,z4,z5,z6]),(1,[z409,z1,z3,z4,z5,z6])],[(0,[z1,z3,z410,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z411,z5,z6]),(0,[z1,z3,z10,z4,z5,z175,z6])],[(0,[z412,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z413,z5,z6]),(0,[z1,z3,z3,z16,z4,z5,z6]),(1,[z1,z3,z10,z197,z130,z6]),(0,[z1,z3,z10,z4,z5,z6,z414])],[(0,[z1,z3,z10,z4,z415,z5,z6]),(0,[z7,z36,z1,z3,z4,z5,z6]),(0,[z1,z27,z10,z4,z28,z5,z6])],[(0,[z1,z3,z152,z10,z4,z5,z6]),(1,[z1,z3,z10,z4,z5,z254]),(1,[z234,z3,z10,z4,z75,z6]),(0,[z416,z1,z3,z10,z4,z5,z6]),(0,[z1,z417,z3,z10,z4,z5,z6]),(0,[z122,z1,z3,z4,z82,z5,z6]),(0,[z1,z3,z10,z4,z418,z5,z6])],[(0,[z106,z1,z3,z16,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z419]),(0,[z105,z1,z3,z16,z4,z5,z6]),(0,[z1,z3,z10,z420,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z421])],[(0,[z63,z80,z1,z10,z4,z5,z6]),(0,[z137,z7,z1,z3,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z422,z6]),(0,[z1,z70,z3,z10,z4,z5,z6]),(0,[z1,z423,z3,z10,z4,z5,z6])],[(0,[z424,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z258,z6]),(0,[z58,z1,z3,z10,z78,z5,z6]),(0,[z1,z3,z119,z16,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z425])]],
   [[(0,[z106,z3,z10,z4,z5,z6,z42]),(0,[z1,z3,z10,z4,z4,z5,z6]),(1,[z96,z3,z10,z4,z5,z86]),(1,[z80,z1,z16,z4,z5,z6]),(0,[z149,z7,z1,z3,z4,z5,z6])],[(0,[z1,z3,z10,z4,z5,z6,z426]),(0,[z1,z3,z10,z4,z82,z5,z6]),(0,[z427,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z428]),(0,[z1,z3,z10,z4,z51,z5,z6])],[(0,[z1,z3,z10,z4,z5,z429,z6]),(0,[z74,z1,z3,z10,z78,z5,z6]),(1,[z1,z3,z119,z10,z5,z6]),(0,[z63,z1,z108,z10,z4,z5,z6])],[(0,[z1,z3,z10,z4,z430,z5,z6]),(0,[z1,z3,z431,z10,z4,z5,z6]),(0,[z25,z7,z1,z3,z4,z5,z6]),(0,[z432,z1,z3,z10,z4,z5,z6])],[(1,[z1,z108,z16,z4,z5,z6]),(0,[z1,z108,z10,z16,z4,z5,z6]),(0,[z1,z433,z3,z10,z4,z5,z6])],[(0,[z1,z3,z10,z172,z4,z5,z6]),(0,[z1,z3,z10,z173,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z434,z6]),(0,[z19,z1,z3,z10,z4,z5,z41])],[(0,[z1,z3,z10,z4,z5,z435,z6]),(0,[z1,z3,z10,z4,z5,z436,z6]),(0,[z1,z3,z10,z4,z5,z6,z437]),(0,[z1,z3,z10,z4,z5,z6,z438])],[(0,[z1,z95,z3,z16,z4,z5,z6]),(0,[z439,z1,z3,z10,z4,z5,z6]),(1,[z3,z10,z4,z5,z204,z6])]],
   [[(0,[z440,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z441,z6]),(0,[z25,z1,z3,z16,z4,z5,z6]),(0,[z1,z3,z16,z4,z123,z5,z6]),(0,[z1,z3,z12,z13,z4,z5,z6]),(0,[z1,z442,z3,z10,z4,z5,z6]),(0,[z19,z50,z1,z3,z10,z4,z5])],[(0,[z443,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z444,z6]),(0,[z445,z1,z3,z10,z4,z5,z6])],[(0,[z1,z3,z10,z446,z4,z5,z6]),(0,[z447,z1,z3,z10,z4,z5,z6]),(0,[z1,z296,z3,z4,z82,z5,z6]),(0,[z1,z448,z3,z10,z4,z5,z6])],[(0,[z449,z1,z3,z10,z4,z5,z6]),(0,[z106,z1,z83,z10,z4,z5,z6]),(0,[z106,z15,z3,z10,z4,z5,z6]),(0,[z450,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z253,z4,z5,z6]),(0,[z249,z7,z1,z3,z4,z5,z6]),(1,[z1,z3,z10,z4,z5,z233])],[(0,[z1,z3,z10,z4,z5,z451,z6]),(0,[z1,z452,z3,z10,z4,z5,z6]),(0,[z7,z1,z388,z3,z4,z5,z6]),(0,[z1,z3,z10,z4,z453,z5,z6]),(0,[z1,z3,z10,z4,z5,z454,z6]),(0,[z1,z455,z3,z10,z4,z5,z6])],[(0,[z106,z96,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z456,z5,z6]),(0,[z114,z74,z3,z10,z4,z5,z6])],[(0,[z457,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z458,z5,z6]),(0,[z459,z1,z3,z10,z4,z5,z6]),(0,[z460,z1,z3,z10,z4,z5,z6])],[(0,[z0,z1,z3,z10,z4,z5,z6]),(0,[z1,z1,z3,z10,z4,z5,z6]),(0,[z1,z461,z3,z10,z4,z5,z6]),(0,[z1,z3,z462,z10,z4,z5,z6]),(0,[z1,z27,z3,z16,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z463,z6]),(0,[z1,z464,z3,z10,z4,z5,z6])]],
   [[(0,[z7,z1,z15,z3,z4,z5,z6]),(0,[z1,z3,z10,z4,z465,z5,z6]),(0,[z1,z466,z3,z10,z4,z5,z6])],[(0,[z36,z1,z3,z13,z4,z5,z6]),(0,[z467,z1,z3,z10,z4,z5,z6]),(0,[z249,z1,z3,z10,z4,z65,z6]),(0,[z1,z468,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z469,z5,z6])],[(0,[z1,z470,z3,z10,z4,z5,z6]),(0,[z50,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z296,z3,z4,z5,z6]),(0,[z1,z355,z3,z10,z4,z5,z6]),(0,[z1,z43,z3,z10,z4,z5,z117]),(0,[z1,z3,z10,z4,z5,z6,z471]),(0,[z1,z3,z472,z10,z4,z5,z6])],[(0,[z99,z1,z3,z289,z4,z5,z6]),(0,[z99,z22,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z473,z4,z5,z6]),(0,[z44,z1,z3,z10,z4,z5,z6]),(0,[z474,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z475,z6])],[(0,[z1,z476,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z477,z5,z6]),(0,[z31,z1,z3,z10,z4,z5,z6])],[(1,[z1,z3,z29,z4,z5,z6]),(0,[z167,z1,z3,z10,z4,z5,z6]),(0,[z1,z478,z3,z10,z4,z5,z6])],[(0,[z7,z1,z3,z4,z5,z41,z6]),(0,[z1,z3,z10,z4,z479,z5,z6]),(0,[z1,z3,z10,z4,z480,z5,z6]),(1,[z1,z10,z4,z5,z158,z6])],[(0,[z74,z7,z1,z3,z4,z5,z6]),(0,[z1,z3,z10,z4,z481,z5,z6]),(0,[z1,z482,z3,z16,z4,z5,z6]),(0,[z50,z1,z3,z16,z4,z5,z6]),(0,[z483,z1,z3,z10,z4,z5,z6]),(0,[z1,z350,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z484,z6]),(0,[z1,z3,z10,z4,z485,z5,z6])]],
   [[(0,[z1,z3,z16,z4,z5,z41,z6]),(0,[z219,z7,z1,z3,z4,z5,z6]),(0,[z1,z486,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z197,z4,z130,z6])],[],[(0,[z1,z3,z10,z487,z4,z5,z6]),(0,[z1,z3,z10,z4,z488,z5,z6]),(0,[z1,z3,z10,z4,z5,z489,z6])],[(0,[z1,z3,z10,z4,z51,z5,z86]),(0,[z490,z1,z3,z10,z4,z5,z6])],[(0,[z64,z1,z3,z10,z4,z5,z6]),(0,[z491,z1,z3,z10,z4,z5,z6]),(0,[z492,z1,z3,z10,z4,z5,z6])],[(0,[z1,z3,z10,z4,z5,z6,z493]),(0,[z63,z1,z70,z10,z4,z5,z6])],[(0,[z63,z1,z10,z4,z5,z85,z6]),(0,[z1,z3,z10,z4,z494,z5,z6]),(0,[z1,z108,z3,z12,z10,z5,z6]),(0,[z1,z20,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z495,z6])],[(1,[z1,z70,z16,z4,z5,z6]),(0,[z1,z496,z3,z10,z4,z5,z6]),(0,[z185,z1,z296,z10,z4,z5,z6]),(1,[z3,z10,z4,z5,z274,z6]),(0,[z1,z3,z10,z4,z5,z6,z100])]],
   [[(0,[z63,z1,z10,z4,z138,z5,z6]),(0,[z416,z7,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z87,z6]),(0,[z122,z1,z3,z10,z123,z5,z6]),(0,[z1,z497,z3,z10,z4,z5,z6]),(0,[z498,z1,z3,z10,z4,z5,z6]),(0,[z499,z1,z3,z10,z4,z5,z6])],[(0,[z7,z1,z3,z4,z5,z77,z6]),(0,[z1,z500,z3,z10,z4,z5,z6]),(0,[z50,z1,z3,z10,z4,z6,z100]),(0,[z1,z501,z3,z10,z4,z5,z6]),(0,[z261,z3,z10,z4,z5,z77,z6])],[(0,[z1,z3,z10,z4,z5,z502,z6]),(0,[z503,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z504,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z37,z6]),(0,[z1,z3,z10,z4,z5,z505,z6])],[(0,[z1,z3,z10,z4,z5,z6,z206]),(0,[z7,z1,z3,z4,z5,z6,z117])],[(0,[z1,z3,z10,z4,z5,z506,z6]),(0,[z1,z3,z10,z4,z5,z326,z6]),(0,[z1,z3,z10,z4,z507,z5,z6]),(0,[z80,z1,z3,z172,z4,z5,z6]),(0,[z1,z508,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z509])],[(0,[z7,z143,z1,z3,z4,z5,z6]),(0,[z510,z1,z3,z10,z4,z5,z6]),(1,[z1,z16,z4,z138,z5,z6]),(0,[z1,z3,z10,z4,z511,z5,z6])],[(0,[z1,z3,z10,z4,z5,z6,z512]),(0,[z513,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z514,z5,z6])],[(0,[z143,z1,z22,z3,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z515,z6]),(0,[z1,z516,z3,z10,z4,z5,z6]),(0,[z7,z1,z3,z3,z4,z5,z6]),(0,[z1,z3,z10,z332,z4,z5,z6]),(0,[z1,z3,z10,z4,z77,z6,z100])]],
   [[(0,[z7,z0,z1,z3,z4,z5,z6]),(0,[z517,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z194,z6]),(0,[z518,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z519,z5,z6]),(0,[z1,z3,z10,z4,z75,z5,z6]),(0,[z1,z10,z16,z4,z138,z5,z6]),(0,[z1,z108,z3,z520,z4,z5,z6]),(0,[z1,z3,z521,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z522]),(0,[z1,z3,z10,z4,z5,z6,z523])],[(0,[z1,z3,z10,z4,z5,z524,z6])],[(0,[z1,z525,z3,z10,z4,z5,z6])],[(0,[z1,z3,z10,z289,z4,z5,z6]),(0,[z114,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z343,z6]),(1,[z1,z3,z104,z4,z5,z6]),(0,[z1,z3,z10,z4,z526,z5,z6]),(0,[z527,z1,z3,z10,z4,z5,z6])],[(0,[z143,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z528,z6]),(0,[z1,z3,z10,z4,z5,z529,z6]),(0,[z7,z1,z10,z16,z4,z5,z6]),(0,[z1,z94,z3,z16,z4,z5,z6]),(1,[z1,z3,z281,z4,z5,z6]),(1,[z357,z1,z3,z4,z5,z6]),(0,[z1,z3,z10,z530,z4,z5,z6])],[(0,[z44,z1,z3,z10,z4,z5,z86]),(0,[z1,z3,z10,z4,z5,z531,z6]),(0,[z532,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z533,z10,z4,z5,z6]),(0,[z534,z1,z3,z10,z4,z5,z6])],[(0,[z1,z3,z10,z4,z5,z6,z254]),(0,[z7,z1,z3,z4,z5,z6,z42]),(0,[z535,z1,z3,z10,z4,z5,z6]),(0,[z50,z1,z3,z10,z4,z5,z100])],[(0,[z1,z3,z10,z4,z536,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z537]),(0,[z1,z3,z10,z4,z147,z5,z6]),(0,[z270,z1,z3,z16,z4,z5,z6]),(0,[z1,z3,z10,z538,z4,z5,z6])]],
   [[(0,[z1,z3,z16,z4,z5,z6,z42]),(0,[z1,z3,z10,z4,z5,z539,z6])],[(0,[z19,z7,z1,z3,z4,z5,z6]),(0,[z122,z7,z1,z3,z4,z5,z6])],[(0,[z1,z540,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z541])],[(0,[z542,z1,z3,z10,z4,z5,z6]),(1,[z55,z1,z3,z10,z5,z6]),(0,[z25,z1,z3,z10,z138,z5,z6]),(0,[z1,z10,z4,z28,z5,z175,z6]),(0,[z1,z543,z3,z10,z4,z5,z6])],[(0,[z1,z3,z10,z4,z544,z5,z6]),(0,[z74,z3,z10,z4,z59,z5,z6]),(0,[z1,z3,z16,z197,z4,z5,z6]),(0,[z156,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z545,z4,z5,z6]),(0,[z185,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z546,z6]),(0,[z1,z3,z10,z40,z4,z5,z6])],[(0,[z1,z273,z43,z3,z4,z5,z6]),(1,[z122,z1,z3,z123,z5,z6]),(0,[z1,z3,z547,z10,z4,z5,z6])],[(0,[z1,z3,z10,z4,z548,z5,z6]),(0,[z122,z1,z3,z16,z4,z5,z6]),(0,[z165,z1,z3,z10,z4,z5,z6]),(0,[z549,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z550,z6])],[(0,[z106,z1,z15,z10,z4,z5,z6]),(0,[z180,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z551,z6])]],
   [[(0,[z1,z15,z3,z16,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z552]),(0,[z1,z3,z10,z4,z553,z5,z6]),(0,[z1,z554,z3,z10,z4,z5,z6]),(1,[z1,z94,z3,z4,z5,z56]),(0,[z1,z3,z10,z4,z5,z555,z6])],[(0,[z556,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z557,z6]),(0,[z1,z3,z10,z4,z5,z558,z6])],[(0,[z1,z3,z10,z4,z5,z559,z6]),(0,[z1,z3,z10,z4,z5,z6,z560]),(0,[z3,z10,z4,z75,z5,z225,z6]),(0,[z1,z3,z10,z4,z561,z5,z6]),(0,[z1,z3,z10,z4,z5,z562,z6]),(0,[z1,z563,z3,z10,z4,z5,z6]),(0,[z249,z1,z3,z10,z4,z130,z6]),(0,[z1,z3,z10,z4,z5,z158,z6]),(0,[z1,z564,z3,z10,z4,z5,z6])],[(0,[z1,z3,z10,z4,z5,z565,z6]),(0,[z1,z3,z10,z16,z4,z5,z6]),(0,[z63,z7,z1,z3,z4,z5,z6]),(1,[z1,z3,z520,z4,z5,z6]),(0,[z1,z315,z3,z10,z4,z5,z6])],[(0,[z566,z1,z3,z10,z4,z5,z6]),(0,[z567,z1,z3,z10,z4,z5,z6]),(0,[z96,z1,z3,z16,z4,z5,z6]),(0,[z1,z3,z10,z568,z4,z5,z6]),(0,[z1,z95,z3,z4,z5,z87,z6]),(0,[z1,z3,z10,z4,z5,z6,z569])],[(0,[z1,z3,z4,z82,z5,z37,z6])],[(0,[z7,z1,z3,z83,z4,z5,z6]),(0,[z1,z570,z3,z10,z4,z5,z6]),(0,[z571,z1,z3,z10,z4,z5,z6]),(0,[z80,z1,z3,z10,z4,z175,z6]),(1,[z1,z3,z4,z5,z90,z6])],[(0,[z1,z3,z10,z4,z572,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z573]),(0,[z1,z3,z10,z128,z4,z5,z6]),(0,[z44,z3,z10,z4,z5,z6,z42]),(0,[z1,z387,z3,z10,z4,z5,z6]),(0,[z80,z1,z3,z10,z4,z28,z6]),(0,[z1,z43,z3,z104,z4,z5,z6])]],
   [[(0,[z1,z3,z10,z4,z5,z6,z345])],[(0,[z574,z1,z3,z10,z4,z5,z6]),(0,[z125,z70,z3,z10,z4,z5,z6]),(0,[z50,z1,z3,z10,z40,z4,z5]),(0,[z1,z3,z10,z4,z51,z5,z100])],[(1,[z0,z83,z10,z4,z5,z6]),(0,[z575,z1,z3,z10,z4,z5,z6])],[(0,[z0,z1,z3,z10,z4,z5,z168]),(0,[z96,z3,z83,z10,z4,z5,z6]),(0,[z74,z1,z3,z10,z59,z5,z6]),(0,[z7,z1,z3,z4,z59,z5,z6]),(0,[z1,z3,z10,z576,z4,z5,z6]),(0,[z1,z577,z3,z10,z4,z5,z6]),(1,[z1,z181,z10,z4,z5,z6])],[(0,[z1,z3,z10,z4,z5,z6,z578]),(0,[z1,z3,z579,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z580]),(0,[z1,z3,z10,z4,z5,z225,z6]),(0,[z1,z581,z3,z10,z4,z5,z6]),(0,[z1,z296,z3,z16,z4,z5,z6]),(0,[z1,z3,z12,z10,z123,z5,z6]),(0,[z582,z1,z3,z10,z4,z5,z6])],[(0,[z1,z3,z10,z4,z583,z5,z6]),(0,[z1,z3,z10,z4,z584,z5,z6]),(0,[z1,z3,z16,z4,z59,z5,z6]),(0,[z1,z3,z16,z4,z5,z6,z56]),(0,[z585,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z13,z4,z123,z5,z6])],[(0,[z143,z1,z3,z13,z4,z5,z6]),(1,[z1,z3,z119,z16,z5,z6]),(0,[z357,z1,z27,z3,z4,z5,z6]),(0,[z122,z36,z1,z3,z4,z5,z6]),(0,[z1,z3,z10,z586,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z587])],[(0,[z588,z1,z3,z10,z4,z5,z6]),(0,[z589,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z590,z5,z6]),(0,[z1,z3,z16,z4,z5,z85,z6]),(0,[z7,z1,z3,z4,z138,z5,z6]),(0,[z1,z3,z10,z4,z5,z591,z6]),(1,[z1,z70,z10,z4,z5,z117]),(0,[z187,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z592]),(0,[z1,z3,z10,z4,z5,z6,z593]),(0,[z1,z3,z594,z10,z4,z5,z6])]],
   [[(0,[z1,z3,z10,z595,z4,z5,z6]),(0,[z143,z3,z10,z289,z4,z5,z6]),(0,[z1,z596,z3,z10,z4,z5,z6]),(1,[z1,z3,z26,z4,z5,z6])],[(0,[z597,z1,z3,z10,z4,z5,z6]),(0,[z1,z134,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z598,z5,z6]),(0,[z599,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z16,z4,z5,z86,z6]),(0,[z348,z1,z3,z16,z4,z5,z6]),(0,[z1,z3,z16,z4,z138,z5,z6]),(0,[z600,z1,z3,z10,z4,z5,z6]),(0,[z7,z1,z3,z4,z123,z5,z6]),(0,[z601,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z602,z5,z6])],[(0,[z1,z3,z603,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z604]),(0,[z1,z3,z92,z4,z59,z5,z6]),(0,[z1,z605,z3,z10,z4,z5,z6]),(1,[z1,z273,z3,z4,z5,z6]),(0,[z606,z1,z3,z10,z4,z5,z6])],[(0,[z1,z607,z3,z10,z4,z5,z6]),(0,[z234,z3,z10,z4,z75,z5,z6]),(0,[z7,z1,z95,z3,z4,z5,z6]),(0,[z608,z1,z3,z10,z4,z5,z6])],[],[(1,[z1,z3,z212,z4,z5,z6]),(0,[z609,z1,z3,z10,z4,z5,z6]),(0,[z50,z1,z3,z10,z4,z5,z77])],[(0,[z63,z1,z83,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z610,z6]),(0,[z1,z3,z10,z4,z611,z5,z6]),(0,[z1,z3,z10,z612,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z613,z6]),(0,[z614,z1,z3,z10,z4,z5,z6])],[(0,[z1,z2,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z615,z6])]],
   [[(1,[z1,z83,z16,z4,z5,z6]),(0,[z1,z108,z3,z10,z81,z5,z6])],[(0,[z1,z3,z10,z263,z4,z5,z6]),(0,[z7,z80,z1,z3,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z616,z6]),(0,[z1,z3,z10,z4,z5,z6,z617])],[(0,[z618,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z619,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z87,z42])],[(0,[z249,z1,z3,z16,z4,z5,z6]),(0,[z620,z1,z3,z10,z4,z5,z6]),(0,[z1,z621,z3,z10,z4,z5,z6])],[(0,[z1,z3,z10,z4,z622,z5,z6]),(0,[z1,z3,z10,z4,z5,z623,z6]),(0,[z1,z3,z10,z4,z624,z5,z6])],[(0,[z625,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z16,z4,z28,z5,z6]),(0,[z1,z376,z3,z16,z4,z5,z6]),(0,[z7,z1,z108,z3,z4,z5,z6]),(0,[z1,z626,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z627,z4,z5,z6])],[(0,[z628,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z629,z10,z4,z5,z6]),(0,[z7,z1,z3,z78,z4,z5,z6]),(0,[z630,z1,z3,z10,z4,z5,z6]),(0,[z7,z1,z94,z3,z4,z5,z6]),(0,[z1,z631,z3,z10,z4,z5,z6])],[(0,[z632,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z633,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z634,z6]),(0,[z1,z108,z3,z10,z4,z5,z6]),(1,[z249,z1,z3,z10,z65,z6])]],
   [[(0,[z1,z3,z10,z141,z4,z5,z6]),(0,[z1,z3,z10,z197,z59,z5,z6]),(0,[z1,z3,z16,z78,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z635]),(0,[z96,z3,z10,z4,z5,z86,z6]),(0,[z1,z3,z16,z13,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z279]),(0,[z636,z1,z3,z10,z4,z5,z6])],[(0,[z637,z1,z3,z10,z4,z5,z6]),(0,[z80,z1,z10,z4,z5,z175,z6]),(0,[z1,z3,z10,z4,z5,z6,z638]),(0,[z639,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z640,z5,z6])],[(0,[z114,z1,z3,z10,z147,z5,z6]),(0,[z1,z641,z3,z10,z4,z5,z6]),(0,[z80,z1,z3,z16,z4,z5,z6]),(0,[z1,z3,z12,z16,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z642,z6])],[(0,[z643,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z40,z4,z5,z97])],[(0,[z58,z1,z3,z16,z4,z5,z6]),(0,[z1,z3,z10,z4,z644,z5,z6]),(0,[z1,z645,z3,z10,z4,z5,z6]),(1,[z228,z3,z10,z4,z5,z6]),(0,[z409,z1,z3,z10,z4,z5,z6])],[(0,[z1,z22,z3,z16,z4,z5,z6]),(0,[z3,z10,z4,z5,z86,z6,z42]),(0,[z1,z3,z10,z520,z4,z5,z6]),(1,[z261,z3,z10,z4,z5,z6])],[(0,[z646,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z647,z4,z5,z6]),(0,[z25,z1,z3,z281,z4,z5,z6]),(0,[z1,z296,z3,z10,z4,z37,z6]),(0,[z648,z1,z3,z10,z4,z5,z6])],[(0,[z74,z1,z3,z16,z4,z5,z6])]],
   [[(0,[z22,z3,z10,z289,z4,z5,z6]),(0,[z114,z3,z10,z4,z5,z225,z6]),(0,[z649,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z650]),(0,[z409,z1,z3,z4,z5,z65,z6]),(0,[z1,z3,z10,z651,z4,z5,z6])],[(0,[z1,z3,z652,z10,z4,z5,z6]),(0,[z114,z234,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z653]),(0,[z1,z3,z4,z5,z87,z6,z56]),(1,[z1,z179,z10,z4,z5,z6])],[(0,[z1,z3,z10,z4,z5,z654,z6]),(1,[z1,z269,z10,z4,z5,z6]),(0,[z655,z1,z3,z10,z4,z5,z6])],[(0,[z1,z656,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z657]),(0,[z36,z1,z3,z16,z4,z5,z6]),(0,[z1,z3,z10,z4,z313,z5,z6]),(0,[z25,z1,z3,z12,z10,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z658]),(0,[z80,z1,z355,z3,z4,z5,z6]),(0,[z1,z659,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z660,z4,z5,z6])],[(0,[z0,z1,z3,z10,z4,z5,z258]),(0,[z1,z3,z10,z4,z661,z5,z6]),(1,[z143,z3,z289,z4,z5,z6]),(0,[z662,z1,z3,z10,z4,z5,z6]),(0,[z663,z1,z3,z10,z4,z5,z6]),(0,[z664,z1,z3,z10,z4,z5,z6])],[(0,[z63,z1,z161,z10,z4,z5,z6]),(0,[z1,z3,z16,z4,z226,z5,z6]),(0,[z665,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z666,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z667,z5,z6])],[(0,[z668,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z669,z4,z5,z6]),(1,[z1,z16,z4,z5,z85,z6]),(0,[z1,z3,z10,z4,z5,z670,z6]),(0,[z1,z3,z10,z4,z5,z41,z6])],[(0,[z1,z3,z10,z4,z5,z671,z6]),(0,[z1,z3,z672,z10,z4,z5,z6]),(1,[z1,z161,z16,z4,z5,z6]),(0,[z1,z3,z181,z10,z4,z5,z6]),(0,[z673,z1,z3,z10,z4,z5,z6])]],
   [[(0,[z1,z3,z10,z4,z674,z5,z6]),(0,[z1,z675,z3,z10,z4,z5,z6]),(0,[z1,z676,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z677,z6]),(0,[z1,z482,z3,z10,z4,z5,z6]),(0,[z7,z1,z3,z12,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z678,z6]),(0,[z1,z296,z3,z10,z4,z82,z6])],[(0,[z1,z3,z10,z679,z4,z5,z6]),(0,[z1,z3,z10,z59,z5,z65,z6]),(0,[z1,z3,z10,z4,z5,z680,z6]),(0,[z1,z10,z16,z4,z5,z85,z6]),(0,[z7,z1,z3,z4,z244,z5,z6]),(1,[z125,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z6,z681])],[(1,[z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z42,z117]),(0,[z1,z70,z3,z16,z4,z5,z6]),(0,[z1,z3,z10,z682,z4,z5,z6]),(0,[z683,z1,z3,z10,z4,z5,z6])],[(1,[z114,z3,z10,z4,z225,z6]),(0,[z1,z684,z3,z10,z4,z5,z6])],[(1,[z44,z3,z10,z4,z5,z42]),(0,[z685,z1,z3,z10,z4,z5,z6]),(1,[z1,z95,z3,z4,z5,z87])],[(0,[z686,z1,z3,z10,z4,z5,z6])],[(0,[z1,z3,z10,z4,z5,z86,z117]),(0,[z1,z3,z10,z4,z687,z5,z6])],[(0,[z1,z3,z10,z688,z4,z5,z6]),(0,[z99,z1,z22,z3,z4,z5,z6]),(0,[z1,z3,z10,z689,z4,z5,z6]),(0,[z96,z1,z3,z10,z4,z5,z42]),(0,[z1,z690,z3,z10,z4,z5,z6]),(0,[z63,z1,z10,z4,z28,z5,z6]),(0,[z1,z3,z10,z4,z5,z691,z6]),(0,[z1,z3,z10,z40,z4,z5,z41])]],
   [[(0,[z1,z199,z3,z10,z4,z5,z6]),(0,[z122,z143,z1,z3,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z692,z6]),(0,[z1,z3,z16,z4,z51,z5,z6]),(0,[z1,z3,z16,z4,z82,z5,z6]),(0,[z7,z1,z70,z3,z4,z5,z6]),(0,[z1,z693,z3,z10,z4,z5,z6]),(0,[z122,z1,z3,z12,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z87,z6])],[(0,[z1,z70,z350,z3,z4,z5,z6]),(0,[z1,z70,z3,z10,z4,z5,z85]),(0,[z1,z3,z10,z4,z5,z77,z6])],[(0,[z1,z3,z10,z4,z5,z6,z694]),(0,[z1,z3,z10,z4,z5,z37,z6])],[(0,[z1,z695,z3,z10,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z97]),(0,[z1,z3,z10,z4,z5,z6,z117]),(0,[z1,z3,z10,z4,z5,z6,z696]),(0,[z1,z3,z10,z4,z5,z6,z697]),(0,[z1,z698,z3,z10,z4,z5,z6])],[(0,[z1,z3,z83,z16,z4,z5,z6]),(0,[z99,z1,z3,z10,z4,z5,z6]),(0,[z3,z10,z4,z75,z5,z6,z42]),(1,[z1,z16,z4,z28,z5,z6]),(0,[z7,z1,z3,z4,z5,z6,z272]),(0,[z1,z10,z81,z4,z138,z5,z6]),(0,[z1,z3,z10,z4,z699,z5,z6])],[(0,[z700,z1,z3,z10,z4,z5,z6]),(0,[z234,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z16,z4,z5,z6,z97]),(0,[z7,z1,z3,z197,z4,z5,z6]),(0,[z701,z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z702,z4,z5,z6]),(0,[z1,z10,z4,z5,z85,z6,z117])],[(0,[z703,z1,z3,z10,z4,z5,z6]),(1,[z58,z3,z10,z78,z5,z6])],[(0,[z1,z3,z704,z10,z4,z5,z6]),(1,[z55,z1,z3,z16,z5,z6]),(0,[z1,z10,z16,z4,z28,z5,z6]),(1,[z25,z1,z10,z138,z5,z6]),(0,[z1,z3,z10,z4,z705,z5,z6]),(0,[z1,z3,z10,z706,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z7,z1,z302,z4,z5,z6]),(0,[z1,z3,z707,z4,z5,z6]),(0,[z1,z708,z10,z4,z5,z6]),(0,[z709,z1,z3,z16,z4,z6]),(0,[z7,z1,z4,z5,z158,z6]),(0,[z1,z70,z350,z4,z5,z117]),(0,[z1,z710,z3,z10,z4,z5]),(0,[z50,z1,z3,z10,z4,z711])],[(0,[z143,z388,z3,z4,z5,z6]),(0,[z7,z1,z16,z4,z5,z6]),(0,[z1,z712,z3,z4,z5,z6]),(0,[z1,z3,z10,z5,z6,z713])],[(0,[z220,z1,z16,z4,z5,z6]),(0,[z714,z3,z10,z4,z5,z6]),(0,[z3,z10,z4,z5,z715,z6])],[(0,[z1,z134,z3,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z716]),(0,[z3,z83,z10,z4,z5,z168]),(0,[z1,z10,z4,z5,z717,z6]),(0,[z1,z718,z10,z4,z5,z6]),(0,[z234,z3,z10,z4,z719,z6]),(0,[z63,z1,z350,z4,z5,z6]),(0,[z7,z1,z533,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z720]),(0,[z1,z3,z10,z4,z5,z721]),(0,[z1,z3,z10,z4,z5,z722])],[(0,[z1,z723,z15,z4,z5,z6]),(0,[z1,z724,z10,z4,z5,z6]),(0,[z1,z3,z10,z725,z5,z6]),(0,[z7,z1,z27,z4,z28,z6]),(0,[z1,z3,z10,z5,z726,z97])],[(0,[z1,z199,z16,z4,z5,z6]),(0,[z1,z3,z10,z4,z727,z6]),(0,[z1,z3,z4,z728,z5,z6]),(0,[z1,z3,z10,z147,z5,z6]),(0,[z1,z16,z4,z284,z5,z6]),(0,[z729,z3,z10,z4,z5,z6]),(0,[z730,z3,z10,z4,z5,z6]),(0,[z1,z3,z731,z4,z5,z6])],[(0,[z114,z3,z10,z4,z5,z206]),(0,[z114,z3,z10,z147,z225,z6]),(0,[z1,z60,z16,z4,z5,z6]),(0,[z1,z732,z3,z4,z5,z6]),(0,[z1,z16,z4,z5,z285,z6]),(0,[z1,z179,z95,z4,z5,z87]),(0,[z1,z3,z733,z4,z5,z6])],[(0,[z3,z10,z4,z719,z225,z6])]],
   [[(0,[z1,z734,z3,z4,z5,z6]),(0,[z1,z3,z16,z4,z5,z235]),(0,[z1,z16,z4,z458,z5,z6])],[(0,[z735,z3,z10,z4,z5,z6]),(0,[z1,z3,z736,z4,z5,z6]),(0,[z122,z1,z3,z737,z5,z6]),(0,[z1,z3,z4,z5,z738,z6])],[(0,[z55,z1,z108,z16,z5,z6]),(0,[z1,z16,z4,z465,z5,z6])],[(0,[z228,z3,z10,z4,z5,z6]),(0,[z3,z10,z4,z75,z441,z6]),(0,[z620,z3,z10,z4,z5,z42]),(0,[z7,z80,z1,z4,z175,z6])],[(0,[z1,z3,z4,z5,z739,z6]),(0,[z261,z3,z10,z4,z5,z6]),(0,[z1,z16,z4,z300,z5,z6]),(0,[z683,z7,z1,z4,z5,z6]),(0,[z1,z3,z740,z4,z5,z6]),(0,[z1,z10,z741,z138,z5,z6]),(0,[z1,z10,z4,z5,z742,z6]),(0,[z1,z3,z4,z5,z743,z6])],[(0,[z1,z20,z16,z4,z5,z6]),(0,[z1,z3,z4,z5,z744,z6])],[(0,[z1,z3,z4,z5,z745,z6]),(0,[z1,z325,z16,z4,z5,z6]),(0,[z49,z3,z10,z4,z5,z42]),(0,[z180,z1,z3,z4,z79,z6]),(0,[z1,z273,z43,z4,z5,z85])],[]],
   [[(0,[z7,z1,z3,z197,z130,z6]),(0,[z1,z3,z746,z4,z5,z6]),(0,[z1,z3,z10,z40,z5,z726]),(0,[z1,z3,z4,z5,z747,z6])],[(0,[z1,z516,z3,z4,z5,z87]),(0,[z1,z269,z10,z4,z5,z6]),(0,[z185,z1,z10,z4,z5,z6]),(0,[z1,z16,z4,z5,z484,z6]),(0,[z748,z1,z3,z4,z5,z6]),(0,[z1,z104,z4,z5,z85,z6])],[(0,[z143,z749,z3,z4,z5,z6]),(0,[z7,z3,z4,z5,z204,z6]),(0,[z750,z3,z10,z4,z5,z6]),(0,[z1,z43,z10,z4,z5,z85]),(0,[z1,z751,z10,z4,z5,z6]),(0,[z1,z95,z3,z4,z5,z722])],[(0,[z1,z752,z3,z10,z4,z5]),(0,[z143,z3,z289,z4,z5,z6]),(0,[z22,z749,z3,z4,z5,z6]),(0,[z55,z7,z1,z16,z5,z6]),(0,[z1,z3,z753,z4,z5,z6]),(0,[z1,z173,z4,z28,z5,z6]),(0,[z1,z3,z4,z5,z6,z722])],[(0,[z1,z3,z10,z4,z5,z754]),(0,[z1,z3,z10,z4,z5,z755]),(0,[z25,z1,z10,z284,z5,z6])],[(0,[z1,z22,z152,z4,z5,z6]),(0,[z1,z756,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z757]),(0,[z758,z1,z3,z4,z5,z6]),(0,[z759,z1,z3,z16,z5,z6]),(0,[z1,z3,z16,z197,z130,z6])],[(0,[z7,z234,z3,z4,z75,z6]),(0,[z1,z216,z16,z4,z5,z6]),(0,[z137,z1,z3,z4,z8,z6]),(0,[z1,z43,z104,z4,z5,z85])],[(0,[z234,z3,z16,z4,z75,z6]),(0,[z122,z1,z3,z34,z5,z6]),(0,[z1,z760,z10,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z761]),(0,[z1,z3,z10,z5,z6,z726]),(0,[z1,z3,z762,z4,z5,z6])]],
   [[(0,[z1,z3,z10,z4,z5,z763]),(0,[z1,z16,z4,z494,z5,z6]),(0,[z764,z3,z10,z4,z5,z6]),(0,[z1,z3,z765,z4,z5,z6]),(0,[z1,z766,z10,z4,z5,z6])],[(0,[z1,z3,z10,z4,z5,z6]),(0,[z96,z7,z3,z4,z5,z86]),(0,[z55,z1,z3,z5,z6,z279]),(0,[z1,z3,z767,z4,z5,z6])],[(0,[z749,z3,z10,z4,z5,z6]),(0,[z228,z3,z10,z78,z5,z6]),(0,[z114,z3,z10,z4,z225,z6]),(0,[z1,z3,z10,z768,z5,z6]),(0,[z1,z179,z350,z4,z5,z6]),(0,[z1,z769,z10,z4,z5,z6]),(0,[z1,z770,z10,z4,z5,z6]),(0,[z1,z771,z3,z4,z5,z6])],[(0,[z174,z15,z10,z4,z5,z6]),(0,[z3,z10,z4,z5,z236,z42]),(0,[z44,z3,z10,z4,z5,z42]),(0,[z96,z3,z16,z4,z5,z86]),(0,[z1,z10,z4,z741,z5,z6]),(0,[z36,z1,z3,z4,z37,z6])],[(0,[z772,z1,z3,z4,z5,z6]),(0,[z55,z1,z16,z138,z5,z6])],[(0,[z1,z3,z773,z4,z5,z6]),(0,[z7,z0,z83,z4,z5,z6]),(0,[z1,z3,z774,z4,z5,z6]),(0,[z55,z80,z1,z10,z5,z6])],[(0,[z775,z1,z3,z4,z5,z6]),(0,[z1,z16,z4,z5,z506,z6]),(0,[z1,z16,z4,z364,z5,z6]),(0,[z116,z1,z108,z81,z5,z6]),(1,[z1,z3,z4,z738,z6])],[(0,[z1,z3,z10,z4,z5,z776]),(0,[z1,z777,z10,z4,z5,z6]),(0,[z208,z1,z16,z4,z5,z6]),(0,[z1,z16,z4,z5,z366,z6]),(0,[z1,z521,z16,z4,z5,z6]),(0,[z63,z1,z355,z4,z5,z6])]],
   [[(0,[z1,z778,z10,z4,z5,z6]),(0,[z779,z1,z3,z16,z5,z6]),(0,[z1,z3,z10,z4,z5,z780]),(0,[z1,z781,z3,z4,z5,z6])],[(0,[z1,z782,z3,z4,z5,z6]),(0,[z1,z119,z16,z138,z5,z6]),(0,[z1,z376,z3,z4,z82,z6]),(0,[z165,z1,z3,z4,z244,z6])],[(0,[z1,z140,z10,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z783]),(0,[z3,z10,z4,z5,z784,z6]),(0,[z1,z785,z3,z4,z5,z6])],[(0,[z786,z1,z3,z4,z5,z6]),(0,[z1,z108,z119,z16,z5,z6]),(0,[z1,z10,z4,z5,z158,z233])],[(0,[z55,z1,z3,z313,z5,z6]),(0,[z55,z1,z95,z3,z5,z6]),(0,[z1,z181,z4,z82,z5,z6])],[(0,[z0,z83,z10,z4,z5,z168]),(0,[z1,z16,z4,z5,z343,z6]),(0,[z1,z3,z16,z4,z6,z787]),(0,[z3,z16,z4,z5,z204,z6]),(0,[z788,z3,z10,z4,z5,z6])],[(0,[z1,z152,z289,z4,z5,z6]),(0,[z55,z1,z3,z16,z5,z6]),(0,[z1,z3,z16,z4,z5,z233])],[(0,[z1,z789,z3,z10,z4,z6]),(0,[z143,z693,z3,z4,z5,z6]),(0,[z1,z790,z10,z4,z5,z6]),(0,[z1,z94,z140,z4,z5,z6]),(0,[z409,z1,z4,z5,z158,z6])]],
   [[(0,[z1,z3,z10,z4,z5,z791]),(0,[z1,z792,z3,z4,z5,z6]),(0,[z793,z1,z3,z4,z5,z6]),(0,[z1,z3,z16,z4,z5,z794]),(0,[z7,z1,z666,z4,z5,z6]),(0,[z1,z795,z3,z4,z5,z6]),(0,[z187,z1,z10,z4,z5,z158]),(0,[z1,z796,z10,z4,z5,z6]),(0,[z1,z10,z4,z5,z6,z797])],[(0,[z1,z23,z3,z4,z5,z6]),(0,[z55,z180,z1,z3,z5,z6]),(0,[z1,z464,z16,z4,z5,z6]),(0,[z1,z3,z13,z5,z558,z6])],[(0,[z1,z461,z16,z4,z5,z6]),(0,[z1,z24,z3,z4,z5,z279]),(0,[z1,z16,z4,z5,z539,z6]),(0,[z1,z564,z16,z4,z5,z6]),(0,[z1,z32,z10,z4,z5,z6]),(0,[z7,z3,z4,z5,z274,z6]),(0,[z798,z3,z10,z4,z5,z6]),(0,[z799,z3,z10,z4,z5,z6])],[(0,[z1,z15,z16,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z800]),(0,[z1,z801,z10,z4,z5,z6]),(0,[z802,z3,z10,z4,z5,z6])],[(0,[z1,z3,z803,z4,z5,z6]),(0,[z96,z3,z10,z4,z5,z155]),(0,[z1,z3,z10,z40,z5,z41])],[(0,[z99,z482,z3,z4,z5,z6]),(0,[z114,z3,z10,z4,z634,z6]),(0,[z1,z70,z804,z4,z5,z6]),(0,[z80,z1,z10,z4,z327,z6])],[(0,[z1,z3,z805,z4,z5,z6]),(0,[z1,z16,z4,z396,z5,z6]),(0,[z806,z1,z3,z10,z4,z6]),(0,[z219,z69,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z807,z6])],[(0,[z1,z3,z808,z4,z5,z6]),(0,[z1,z16,z4,z5,z85,z86]),(0,[z1,z3,z10,z4,z738,z6])]],
   [[(0,[z1,z809,z3,z4,z5,z6]),(0,[z7,z1,z199,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z810]),(0,[z69,z22,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z811]),(0,[z1,z16,z4,z548,z5,z6]),(0,[z1,z812,z3,z4,z5,z6]),(0,[z1,z10,z4,z5,z813,z6]),(0,[z249,z409,z1,z3,z65,z6])],[(0,[z1,z814,z3,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z815])],[],[(0,[z3,z10,z4,z75,z5,z206]),(0,[z1,z605,z16,z4,z5,z6])],[(0,[z1,z16,z4,z5,z158,z6]),(0,[z1,z478,z16,z4,z5,z6])],[(0,[z816,z3,z10,z4,z5,z6]),(0,[z44,z3,z10,z4,z5,z757]),(1,[z1,z3,z4,z5,z722])],[(0,[z817,z1,z10,z4,z5,z6]),(0,[z122,z1,z3,z520,z5,z6]),(0,[z80,z1,z173,z4,z5,z6]),(0,[z1,z27,z10,z4,z818,z6]),(0,[z819,z1,z4,z5,z158,z6]),(0,[z820,z1,z3,z4,z5,z6])],[(0,[z55,z143,z1,z3,z5,z6]),(0,[z1,z3,z821,z147,z5,z6]),(0,[z1,z822,z10,z4,z5,z6])]],
   [[(0,[z1,z16,z4,z415,z5,z6]),(0,[z1,z3,z823,z4,z5,z6]),(0,[z1,z824,z3,z4,z5,z6]),(0,[z825,z1,z16,z4,z5,z6]),(0,[z1,z10,z81,z5,z285,z6]),(0,[z137,z1,z32,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z726])],[(0,[z1,z816,z10,z4,z5,z6])],[(0,[z1,z804,z3,z4,z5,z6]),(0,[z826,z1,z3,z4,z5,z6]),(0,[z1,z296,z32,z4,z82,z6]),(0,[z1,z4,z5,z90,z158,z6])],[(0,[z1,z579,z16,z4,z5,z6]),(0,[z1,z3,z10,z4,z827,z6]),(0,[z527,z3,z10,z4,z5,z86]),(0,[z1,z3,z119,z253,z5,z6]),(0,[z1,z26,z4,z28,z5,z6])],[(0,[z1,z140,z13,z4,z5,z6]),(0,[z1,z296,z3,z4,z82,z6])],[(0,[z1,z3,z10,z4,z5,z828]),(0,[z55,z1,z83,z16,z5,z6]),(0,[z829,z1,z3,z4,z5,z6]),(0,[z1,z3,z16,z5,z830,z6]),(0,[z3,z16,z4,z5,z274,z6])],[(0,[z1,z3,z10,z5,z6,z831]),(0,[z1,z70,z119,z16,z5,z6]),(0,[z1,z442,z16,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z832]),(0,[z3,z10,z4,z5,z6,z833]),(0,[z834,z3,z10,z4,z5,z6])],[(0,[z1,z10,z4,z5,z6,z835]),(0,[z125,z7,z3,z4,z5,z6]),(0,[z1,z836,z10,z4,z5,z6]),(0,[z1,z3,z10,z5,z837,z6])]],
   [[(0,[z1,z16,z4,z430,z5,z6]),(0,[z416,z1,z16,z4,z5,z6]),(0,[z1,z108,z10,z81,z5,z6]),(0,[z1,z3,z838,z4,z5,z6]),(0,[z1,z839,z10,z4,z5,z6]),(0,[z261,z3,z10,z4,z51,z77])],[(0,[z1,z3,z10,z128,z5,z6]),(0,[z1,z16,z4,z590,z5,z6]),(0,[z1,z70,z16,z4,z5,z85]),(0,[z1,z840,z3,z4,z5,z6])],[(0,[z1,z3,z10,z4,z6,z841]),(0,[z114,z3,z10,z128,z225,z6]),(0,[z7,z1,z269,z4,z5,z6]),(0,[z3,z10,z4,z5,z842,z6]),(0,[z1,z843,z3,z4,z5,z6])],[(0,[z1,z161,z119,z16,z5,z6]),(0,[z1,z16,z4,z602,z5,z6]),(0,[z1,z16,z4,z5,z6,z438]),(0,[z844,z3,z10,z4,z5,z6]),(0,[z3,z10,z4,z5,z845,z6]),(0,[z3,z4,z5,z90,z274,z6])],[(0,[z1,z11,z16,z4,z5,z6]),(0,[z1,z3,z846,z4,z5,z6]),(0,[z1,z847,z3,z4,z5,z6]),(0,[z185,z1,z296,z4,z82,z6]),(0,[z1,z848,z10,z4,z5,z6])],[(0,[z1,z3,z10,z4,z849,z6]),(0,[z1,z3,z10,z4,z5,z850]),(0,[z851,z1,z3,z147,z5,z6]),(0,[z1,z9,z16,z4,z5,z6]),(0,[z228,z167,z10,z4,z5,z6]),(0,[z167,z1,z843,z4,z5,z6]),(0,[z1,z3,z40,z5,z41,z345])],[(0,[z0,z83,z10,z4,z5,z258]),(0,[z1,z16,z4,z5,z444,z6]),(0,[z1,z3,z10,z4,z5,z852]),(0,[z1,z853,z3,z4,z5,z6]),(0,[z1,z10,z4,z5,z6,z854]),(0,[z1,z3,z4,z5,z6,z855])],[(0,[z1,z3,z10,z856,z5,z6]),(0,[z7,z1,z3,z4,z5,z857]),(0,[z1,z3,z4,z5,z6,z345])]],
   [[(0,[z1,z15,z141,z4,z5,z6]),(0,[z1,z858,z10,z4,z5,z6]),(0,[z1,z859,z10,z4,z5,z6]),(0,[z409,z1,z3,z4,z5,z233]),(1,[z1,z3,z10,z5,z726])],[(0,[z1,z462,z16,z4,z5,z6]),(0,[z1,z860,z3,z10,z4,z5]),(0,[z3,z10,z4,z5,z861,z6]),(0,[z1,z733,z10,z4,z5,z6])],[(0,[z1,z3,z10,z4,z5,z862]),(0,[z1,z108,z16,z138,z5,z6]),(0,[z249,z1,z3,z16,z65,z6]),(0,[z1,z863,z3,z4,z5,z6])],[(0,[z1,z3,z864,z4,z5,z6]),(0,[z1,z3,z821,z4,z5,z6]),(0,[z63,z7,z1,z4,z5,z6]),(0,[z1,z865,z10,z4,z5,z6]),(0,[z1,z3,z4,z5,z90,z233])],[(0,[z1,z3,z10,z4,z5,z866]),(0,[z122,z1,z152,z4,z5,z6])],[(0,[z1,z3,z10,z4,z5,z168]),(0,[z55,z1,z15,z16,z5,z6]),(0,[z867,z1,z3,z4,z5,z6]),(0,[z7,z1,z3,z119,z5,z6]),(1,[z1,z733,z4,z5,z6]),(0,[z1,z3,z10,z4,z51,z77])],[(0,[z143,z3,z289,z4,z5,z194]),(0,[z1,z633,z16,z4,z5,z6]),(0,[z58,z3,z16,z78,z5,z6]),(0,[z96,z3,z10,z4,z5,z757])],[(0,[z1,z3,z10,z4,z5,z868]),(0,[z1,z3,z869,z4,z5,z6]),(0,[z106,z293,z10,z4,z5,z6]),(0,[z25,z1,z16,z138,z5,z6]),(0,[z1,z16,z4,z5,z6,z471]),(0,[z1,z3,z172,z4,z5,z6]),(0,[z1,z3,z173,z4,z5,z6]),(0,[z1,z3,z870,z4,z5,z6])]],
   [[(0,[z63,z1,z134,z4,z5,z6]),(0,[z143,z199,z289,z4,z5,z6]),(0,[z1,z871,z10,z4,z5,z6]),(0,[z1,z350,z16,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z872]),(0,[z7,z1,z70,z4,z5,z117]),(0,[z7,z1,z3,z40,z5,z41]),(0,[z1,z3,z10,z4,z873,z6]),(0,[z1,z3,z10,z4,z5,z874]),(0,[z80,z1,z10,z4,z175,z6]),(0,[z875,z3,z10,z4,z5,z6])],[],[(0,[z3,z10,z78,z876,z5,z6]),(0,[z1,z108,z12,z16,z5,z6]),(0,[z1,z355,z16,z4,z5,z6]),(0,[z7,z1,z43,z4,z5,z85]),(0,[z877,z3,z10,z4,z5,z6]),(0,[z1,z878,z10,z4,z5,z6]),(0,[z1,z95,z140,z4,z5,z87])],[(0,[z1,z3,z10,z4,z5,z879]),(0,[z1,z470,z16,z4,z5,z6]),(0,[z1,z3,z880,z4,z5,z6]),(0,[z63,z116,z1,z4,z5,z6]),(0,[z10,z4,z5,z158,z274,z6]),(0,[z3,z10,z4,z5,z6,z881])],[(0,[z1,z3,z10,z4,z5,z194]),(0,[z1,z882,z10,z4,z5,z6]),(0,[z1,z883,z3,z4,z5,z6]),(0,[z884,z1,z10,z4,z5,z6]),(0,[z3,z16,z4,z5,z885,z6]),(0,[z187,z1,z3,z10,z4,z5])],[(0,[z99,z22,z3,z4,z5,z6]),(0,[z1,z886,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z887]),(0,[z888,z3,z10,z4,z5,z6]),(0,[z36,z1,z3,z4,z202,z6])],[(0,[z1,z199,z10,z4,z5,z6]),(0,[z156,z1,z3,z34,z5,z6]),(0,[z1,z3,z889,z4,z5,z6])],[(0,[z890,z1,z3,z10,z5,z6]),(0,[z1,z369,z16,z4,z5,z6]),(0,[z1,z752,z3,z16,z4,z5]),(0,[z1,z3,z10,z40,z5,z380])]],
   [[(0,[z482,z83,z16,z4,z5,z6]),(0,[z825,z1,z108,z4,z5,z6]),(0,[z20,z3,z10,z4,z5,z85]),(0,[z167,z1,z4,z5,z90,z6])],[(0,[z1,z3,z891,z4,z5,z6]),(0,[z1,z823,z4,z59,z5,z6]),(0,[z1,z3,z10,z4,z5,z235]),(0,[z851,z1,z3,z4,z5,z6]),(0,[z114,z3,z10,z4,z61,z6]),(0,[z7,z1,z181,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z892]),(0,[z1,z10,z4,z818,z175,z6]),(0,[z249,z1,z3,z10,z837,z6])],[(0,[z1,z893,z3,z4,z5,z6]),(0,[z96,z3,z10,z4,z5,z246]),(0,[z55,z1,z3,z123,z5,z6]),(0,[z1,z3,z12,z26,z5,z6]),(0,[z1,z3,z4,z738,z37,z6]),(0,[z167,z10,z4,z5,z274,z6]),(0,[z894,z3,z10,z4,z5,z6])],[(1,[z749,z3,z4,z5,z6]),(0,[z895,z1,z3,z4,z5,z6]),(0,[z685,z1,z16,z4,z5,z6]),(0,[z1,z448,z16,z4,z5,z6]),(0,[z122,z1,z3,z119,z5,z6]),(0,[z7,z1,z3,z4,z5,z896])],[(0,[z1,z3,z10,z4,z897,z5]),(0,[z1,z3,z10,z4,z5,z898]),(0,[z1,z3,z10,z4,z899,z6]),(0,[z55,z36,z1,z3,z5,z6]),(0,[z55,z1,z3,z26,z5,z6]),(0,[z1,z32,z4,z82,z5,z6]),(0,[z1,z900,z10,z4,z5,z6])],[(0,[z0,z83,z16,z4,z5,z6]),(0,[z1,z901,z3,z4,z5,z6]),(0,[z1,z23,z823,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z206]),(0,[z55,z1,z16,z5,z85,z6]),(0,[z1,z902,z3,z10,z4,z5]),(0,[z7,z1,z108,z81,z5,z6])],[(0,[z1,z723,z16,z4,z5,z6]),(0,[z1,z181,z16,z4,z5,z6]),(0,[z1,z387,z10,z4,z5,z85]),(0,[z903,z3,z10,z4,z5,z6]),(0,[z50,z1,z3,z10,z4,z100])],[(0,[z1,z3,z10,z4,z5,z904]),(0,[z1,z3,z16,z905,z5,z6]),(0,[z1,z27,z173,z4,z28,z6]),(0,[z357,z1,z27,z4,z28,z6]),(0,[z187,z1,z3,z4,z5,z90])]],
   [[(0,[z219,z1,z16,z4,z5,z6]),(0,[z1,z3,z10,z906,z5,z6]),(0,[z907,z1,z3,z10,z4,z5]),(0,[z1,z3,z10,z4,z908,z6])],[(0,[z1,z3,z909,z4,z5,z6]),(0,[z1,z910,z10,z4,z5,z6]),(0,[z416,z1,z3,z4,z5,z272]),(0,[z1,z3,z4,z82,z738,z6])],[(0,[z1,z16,z4,z674,z5,z6]),(0,[z1,z3,z10,z4,z5,z911]),(0,[z143,z3,z289,z4,z5,z254]),(0,[z1,z912,z10,z4,z5,z6]),(0,[z1,z913,z3,z4,z5,z6]),(0,[z1,z10,z4,z5,z6,z914]),(0,[z1,z70,z16,z4,z5,z117]),(0,[z1,z119,z16,z5,z85,z6]),(0,[z167,z1,z915,z4,z5,z6]),(0,[z1,z3,z916,z4,z5,z6])],[(0,[z1,z16,z4,z5,z6,z681]),(0,[z1,z3,z10,z4,z5,z917]),(0,[z1,z3,z10,z4,z5,z918]),(0,[z1,z919,z10,z4,z5,z6])],[(0,[z1,z45,z10,z4,z5,z85]),(0,[z1,z3,z16,z920,z5,z6]),(0,[z249,z1,z10,z158,z65,z6])],[(0,[z664,z3,z10,z4,z5,z42]),(0,[z149,z1,z3,z332,z5,z6]),(0,[z7,z20,z3,z4,z5,z6]),(0,[z1,z921,z3,z4,z5,z6]),(0,[z922,z3,z10,z4,z5,z6]),(0,[z122,z1,z3,z488,z5,z6]),(0,[z923,z3,z10,z4,z5,z6])],[(0,[z1,z3,z10,z924,z5,z6])],[(0,[z3,z10,z4,z5,z719,z6]),(0,[z1,z3,z16,z925,z5,z6]),(1,[z1,z10,z4,z5,z780]),(0,[z926,z3,z10,z4,z5,z6])]],
   [[(0,[z1,z3,z10,z4,z5,z254]),(0,[z1,z3,z10,z927,z5,z6])],[(0,[z106,z15,z16,z4,z5,z6]),(0,[z1,z3,z928,z4,z5,z6]),(0,[z1,z70,z10,z4,z5,z780]),(0,[z228,z3,z10,z4,z5,z233])],[(0,[z1,z388,z16,z4,z5,z6]),(0,[z1,z16,z4,z5,z531,z6]),(0,[z1,z10,z4,z5,z85,z780])],[(0,[z1,z929,z10,z4,z5,z6]),(0,[z3,z10,z4,z75,z677,z6]),(0,[z1,z789,z3,z16,z4,z6]),(0,[z55,z1,z16,z28,z5,z6]),(0,[z1,z3,z16,z930,z5,z6]),(0,[z187,z7,z1,z3,z4,z5]),(0,[z249,z167,z1,z10,z65,z6])],[(0,[z816,z83,z10,z4,z5,z6]),(0,[z1,z931,z3,z4,z5,z6]),(0,[z7,z1,z3,z147,z5,z6]),(0,[z80,z1,z16,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z932]),(0,[z1,z3,z4,z5,z933,z6])],[(0,[z74,z3,z92,z59,z5,z6]),(0,[z1,z3,z4,z934,z5,z6]),(0,[z1,z3,z16,z5,z6,z713])],[(0,[z1,z3,z10,z4,z5,z258]),(0,[z1,z3,z119,z10,z5,z6]),(0,[z935,z3,z10,z4,z5,z6]),(0,[z1,z10,z4,z28,z377,z6]),(0,[z36,z1,z181,z4,z5,z6])],[(0,[z1,z83,z119,z16,z5,z6]),(0,[z1,z3,z10,z936,z5,z6]),(0,[z167,z409,z1,z4,z5,z6])]],
   [[(0,[z1,z3,z937,z4,z5,z6]),(0,[z1,z17,z16,z4,z5,z6]),(0,[z1,z119,z16,z28,z5,z6]),(0,[z122,z1,z3,z511,z5,z6]),(0,[z1,z938,z10,z4,z5,z6])],[(0,[z1,z3,z16,z147,z5,z6]),(0,[z939,z1,z3,z10,z5,z6]),(0,[z7,z1,z119,z16,z5,z6]),(0,[z1,z3,z16,z5,z940,z6]),(0,[z1,z3,z12,z332,z5,z6]),(0,[z36,z1,z3,z4,z8,z6]),(0,[z1,z3,z941,z4,z5,z6]),(0,[z942,z1,z3,z4,z5,z6]),(0,[z1,z10,z4,z5,z6,z780])],[(0,[z1,z3,z943,z10,z5,z6]),(0,[z1,z3,z13,z54,z5,z6]),(0,[z817,z1,z161,z4,z5,z6]),(0,[z1,z3,z4,z82,z475,z6]),(0,[z3,z10,z4,z51,z5,z204])],[(0,[z1,z3,z10,z944,z5,z6]),(0,[z3,z10,z4,z5,z204,z6]),(0,[z1,z3,z10,z4,z5,z945]),(0,[z187,z3,z10,z4,z5,z274])],[(0,[z1,z749,z3,z4,z5,z6]),(0,[z649,z1,z16,z4,z5,z6]),(0,[z825,z1,z3,z4,z5,z6]),(0,[z55,z1,z3,z226,z5,z6])],[(0,[z1,z946,z3,z10,z4,z5]),(0,[z1,z947,z10,z4,z5,z6]),(0,[z58,z3,z10,z876,z5,z6]),(0,[z228,z7,z3,z4,z5,z6])],[(0,[z114,z3,z10,z4,z719,z6]),(0,[z261,z7,z3,z4,z5,z6])],[(0,[z1,z540,z16,z4,z5,z6]),(0,[z106,z816,z10,z4,z5,z6]),(0,[z149,z1,z16,z4,z5,z6]),(0,[z1,z16,z4,z5,z35,z6]),(0,[z228,z3,z16,z4,z5,z6]),(0,[z1,z3,z10,z4,z818,z6]),(0,[z948,z1,z3,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z233])]],
   [[(0,[z1,z3,z10,z4,z5,z949]),(0,[z261,z3,z16,z4,z5,z6]),(0,[z1,z3,z10,z4,z950,z6])],[(0,[z15,z83,z16,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z951]),(0,[z1,z952,z3,z4,z5,z6]),(0,[z20,z3,z10,z4,z5,z117])],[(0,[z0,z83,z141,z4,z5,z6]),(0,[z3,z10,z4,z5,z757,z42]),(0,[z185,z1,z355,z4,z5,z6]),(0,[z249,z228,z3,z10,z65,z6])],[(0,[z96,z83,z16,z4,z5,z6]),(0,[z1,z3,z10,z953,z5,z6]),(0,[z1,z3,z119,z520,z5,z6]),(0,[z1,z3,z4,z5,z722,z56])],[(0,[z1,z16,z4,z572,z5,z6]),(0,[z1,z3,z16,z5,z6,z954]),(0,[z1,z179,z16,z4,z5,z6]),(0,[z1,z3,z10,z130,z837,z6])],[(0,[z1,z955,z3,z4,z5,z6]),(0,[z1,z293,z16,z4,z5,z6]),(0,[z1,z269,z16,z4,z5,z6]),(0,[z185,z1,z16,z4,z5,z6]),(0,[z7,z1,z179,z4,z5,z6]),(0,[z1,z3,z956,z4,z5,z6]),(0,[z1,z3,z12,z737,z5,z6]),(0,[z19,z1,z3,z10,z5,z97])],[(0,[z99,z1,z181,z4,z5,z6]),(0,[z7,z58,z3,z78,z5,z6]),(0,[z7,z1,z32,z4,z5,z6])],[(0,[z1,z957,z3,z4,z5,z6]),(1,[z1,z823,z4,z5,z6]),(0,[z1,z3,z4,z5,z958,z6])]],
   [[(0,[z7,z1,z3,z4,z5,z6]),(0,[z1,z3,z16,z4,z5,z755]),(0,[z1,z822,z315,z4,z5,z6]),(0,[z1,z3,z10,z4,z77,z711])],[(0,[z143,z152,z289,z4,z5,z6]),(0,[z7,z1,z152,z4,z5,z6]),(0,[z1,z3,z959,z4,z5,z6]),(0,[z1,z3,z960,z4,z5,z6]),(0,[z3,z10,z4,z5,z233,z274])],[(0,[z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z961]),(0,[z1,z3,z10,z4,z962,z6]),(0,[z1,z3,z13,z4,z5,z254])],[(0,[z1,z3,z963,z4,z5,z6]),(0,[z964,z1,z10,z4,z5,z6]),(0,[z1,z16,z4,z5,z6,z587]),(0,[z1,z965,z10,z4,z5,z6])],[(0,[z1,z3,z10,z4,z5,z966]),(0,[z1,z603,z16,z4,z5,z6]),(0,[z114,z7,z3,z4,z225,z6]),(0,[z125,z3,z16,z4,z5,z6]),(0,[z167,z1,z10,z4,z5,z6])],[(0,[z1,z3,z16,z4,z5,z6]),(0,[z1,z3,z10,z4,z967,z6]),(0,[z1,z3,z4,z5,z6,z968]),(0,[z969,z1,z3,z4,z5,z6]),(0,[z1,z3,z970,z4,z5,z6])],[(0,[z1,z971,z3,z4,z5,z6]),(0,[z1,z607,z16,z4,z5,z6]),(0,[z114,z3,z16,z4,z225,z6]),(0,[z972,z3,z10,z4,z5,z6]),(0,[z80,z1,z172,z4,z175,z6])],[(0,[z1,z152,z10,z4,z5,z6]),(0,[z44,z3,z16,z4,z5,z42]),(0,[z7,z1,z547,z4,z5,z6]),(0,[z973,z3,z10,z4,z5,z6]),(0,[z50,z1,z3,z10,z4,z360])]],
   [[(0,[z1,z3,z974,z4,z5,z6])],[(0,[z1,z3,z975,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z976]),(0,[z1,z3,z977,z4,z5,z6]),(0,[z270,z482,z3,z4,z5,z6])],[(0,[z1,z118,z16,z4,z5,z6]),(0,[z125,z70,z16,z4,z5,z6]),(0,[z1,z108,z10,z504,z5,z6]),(0,[z7,z1,z554,z4,z5,z6])],[(0,[z106,z3,z10,z4,z5,z168]),(0,[z1,z978,z10,z4,z5,z6]),(0,[z1,z3,z10,z197,z255,z6]),(0,[z125,z350,z3,z4,z5,z6])],[(0,[z1,z350,z3,z4,z5,z6]),(0,[z149,z1,z181,z4,z5,z6]),(0,[z1,z3,z979,z4,z5,z6])],[(0,[z1,z3,z10,z4,z51,z711])],[(0,[z1,z3,z10,z4,z5,z980]),(0,[z74,z3,z10,z59,z5,z6]),(0,[z1,z355,z3,z4,z5,z6]),(0,[z1,z577,z16,z4,z5,z6]),(0,[z1,z140,z16,z4,z5,z6]),(0,[z1,z16,z4,z5,z6,z617])],[(0,[z981,z3,z10,z4,z5,z6])]],
   [[(0,[z1,z570,z16,z4,z5,z6]),(0,[z571,z1,z16,z4,z5,z6]),(0,[z982,z3,z10,z4,z5,z6]),(0,[z983,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z984]),(0,[z20,z3,z29,z4,z5,z6]),(0,[z985,z3,z10,z4,z5,z6]),(0,[z249,z1,z3,z10,z233,z65]),(1,[z1,z3,z10,z4,z711])],[(0,[z1,z3,z10,z4,z51,z441]),(0,[z1,z16,z4,z138,z5,z6])],[(0,[z348,z83,z10,z4,z5,z6])],[(0,[z36,z1,z32,z4,z5,z6])],[(0,[z20,z3,z16,z4,z5,z6]),(0,[z1,z166,z16,z4,z5,z6]),(0,[z122,z1,z108,z16,z5,z6]),(0,[z19,z7,z1,z3,z5,z97]),(0,[z1,z3,z10,z737,z5,z6]),(0,[z409,z3,z4,z5,z274,z6]),(0,[z1,z4,z5,z744,z158,z6])],[(0,[z1,z3,z10,z4,z986,z6]),(0,[z99,z55,z1,z3,z5,z6]),(0,[z1,z823,z10,z4,z5,z6]),(0,[z1,z27,z16,z4,z28,z6]),(0,[z987,z3,z10,z4,z5,z6]),(0,[z1,z3,z988,z4,z5,z6])],[(0,[z1,z989,z10,z4,z5,z6]),(0,[z3,z10,z876,z59,z5,z6]),(0,[z1,z32,z16,z4,z5,z6]),(0,[z1,z16,z4,z162,z5,z6]),(0,[z1,z3,z10,z4,z837,z6])],[(0,[z0,z816,z10,z4,z5,z6]),(0,[z55,z1,z3,z5,z6,z56]),(0,[z31,z1,z3,z4,z5,z343]),(0,[z1,z3,z4,z5,z990,z6])]],
   [[(0,[z143,z1,z181,z4,z5,z6]),(0,[z1,z3,z10,z4,z991,z6]),(0,[z3,z10,z4,z5,z757,z6]),(0,[z187,z1,z3,z16,z4,z5]),(0,[z1,z3,z16,z40,z5,z41]),(0,[z1,z181,z12,z4,z5,z6])],[(0,[z83,z16,z4,z5,z6,z42]),(0,[z318,z3,z10,z4,z5,z42]),(0,[z779,z1,z3,z10,z5,z6])],[(0,[z1,z723,z3,z4,z5,z6]),(0,[z348,z3,z263,z4,z5,z6]),(0,[z1,z3,z992,z4,z5,z6])],[(0,[z1,z15,z119,z16,z5,z6]),(0,[z890,z1,z3,z16,z5,z6]),(0,[z20,z350,z3,z4,z5,z6])],[(0,[z1,z993,z10,z4,z5,z6]),(0,[z3,z10,z78,z147,z5,z6]),(0,[z608,z3,z10,z78,z5,z6])],[(0,[z74,z3,z10,z876,z5,z6]),(0,[z994,z1,z3,z10,z4,z6]),(0,[z1,z995,z10,z4,z5,z6]),(0,[z3,z10,z4,z5,z86,z757]),(0,[z1,z659,z16,z4,z5,z6])],[(0,[z1,z3,z996,z4,z5,z6]),(0,[z74,z23,z3,z59,z5,z6]),(0,[z228,z3,z10,z59,z5,z6]),(0,[z1,z3,z997,z4,z5,z6]),(0,[z998,z3,z10,z4,z5,z6]),(0,[z999,z3,z10,z4,z5,z6]),(0,[z1,z3,z13,z5,z6,z210]),(0,[z1,z3,z10,z5,z41,z726])],[(0,[z122,z1,z3,z622,z5,z6]),(0,[z55,z1,z3,z10,z5,z6])]],
   [[(0,[z1,z3,z10,z4,z6,z1000]),(0,[z1,z38,z16,z4,z5,z6]),(0,[z7,z185,z1,z4,z5,z6])],[(0,[z1,z3,z10,z4,z5,z1001]),(0,[z1,z152,z13,z4,z5,z6]),(0,[z1,z16,z4,z192,z5,z6]),(0,[z1,z70,z10,z4,z5,z653]),(0,[z80,z1,z10,z4,z818,z6]),(0,[z1,z70,z29,z4,z5,z117]),(0,[z249,z187,z1,z3,z10,z65])],[(0,[z1,z3,z141,z4,z5,z6]),(1,[z3,z10,z876,z5,z6]),(0,[z1,z3,z10,z4,z1002,z6]),(0,[z7,z44,z3,z4,z5,z42]),(0,[z817,z1,z16,z4,z5,z6]),(0,[z1,z315,z3,z4,z5,z6])],[(0,[z1,z3,z1003,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z1004]),(0,[z3,z10,z4,z75,z719,z6]),(0,[z1,z16,z4,z5,z670,z6])],[(0,[z55,z80,z1,z16,z5,z6]),(0,[z1,z3,z1005,z4,z5,z6]),(0,[z1006,z1,z3,z4,z5,z6])],[(0,[z1,z3,z1007,z4,z5,z6]),(0,[z306,z1,z16,z4,z5,z6]),(0,[z55,z1,z70,z16,z5,z6]),(0,[z25,z1,z281,z138,z5,z6]),(0,[z1,z3,z10,z4,z5,z1008])],[(0,[z1,z3,z1009,z4,z5,z6]),(0,[z1,z376,z16,z4,z28,z6]),(0,[z80,z1,z10,z4,z615,z6]),(0,[z122,z1,z269,z123,z5,z6]),(0,[z1,z3,z10,z4,z5,z1010]),(1,[z1,z3,z10,z837,z6])],[(0,[z1,z3,z1011,z4,z5,z6]),(1,[z817,z1,z4,z5,z6]),(0,[z1,z3,z520,z4,z5,z6]),(0,[z1,z3,z1012,z4,z5,z6]),(0,[z409,z1,z3,z4,z5,z6]),(0,[z1,z1013,z10,z4,z5,z6]),(0,[z1014,z1,z10,z4,z5,z6]),(0,[z3,z10,z4,z5,z1015,z6])]],
   [[(0,[z7,z1,z3,z128,z5,z6]),(0,[z1,z24,z3,z4,z5,z56])],[(0,[z1,z3,z10,z741,z5,z6]),(0,[z1,z3,z737,z123,z5,z6]),(0,[z1,z3,z10,z197,z130,z6]),(0,[z228,z187,z3,z10,z4,z5])],[(0,[z1,z3,z12,z520,z5,z6]),(0,[z1,z3,z10,z4,z51,z358])],[(0,[z106,z134,z15,z4,z5,z6]),(0,[z234,z3,z10,z4,z75,z6]),(0,[z180,z1,z3,z4,z37,z6]),(0,[z36,z1,z3,z4,z738,z6]),(0,[z1016,z1,z3,z4,z5,z6])],[(0,[z7,z367,z1,z4,z5,z6]),(0,[z3,z10,z4,z876,z5,z6]),(0,[z1,z108,z16,z81,z5,z6])],[(0,[z1,z317,z16,z4,z5,z6]),(0,[z1,z3,z16,z128,z5,z6]),(0,[z7,z1,z3,z4,z5,z852])],[(0,[z1,z3,z13,z737,z5,z6])],[(0,[z96,z3,z10,z4,z5,z86]),(0,[z1017,z1,z10,z4,z5,z6])]],
   [[(0,[z606,z3,z10,z4,z5,z86]),(0,[z55,z1,z10,z138,z5,z6]),(0,[z1018,z1,z3,z4,z5,z6])],[(0,[z1,z3,z10,z1019,z5,z6])],[(0,[z1,z16,z4,z5,z241,z6]),(0,[z1,z1020,z3,z4,z5,z6]),(0,[z125,z70,z10,z4,z5,z117])],[(0,[z15,z816,z10,z4,z5,z6]),(0,[z1,z108,z16,z4,z5,z6]),(0,[z1,z16,z4,z244,z5,z6]),(0,[z1,z70,z10,z4,z5,z117]),(0,[z1,z3,z10,z4,z5,z1021])],[(0,[z7,z1,z3,z4,z5,z168]),(0,[z1,z476,z16,z4,z5,z6]),(1,[z3,z10,z4,z719,z6]),(0,[z1,z16,z4,z5,z85,z42]),(0,[z1,z16,z4,z705,z5,z6]),(0,[z1,z3,z26,z4,z5,z6]),(0,[z7,z1,z3,z4,z51,z77])],[(0,[z1,z3,z1022,z4,z5,z6]),(0,[z98,z1,z16,z4,z5,z6]),(0,[z99,z749,z3,z4,z5,z6]),(0,[z806,z1,z3,z16,z4,z6]),(0,[z1,z3,z119,z13,z5,z6]),(0,[z1,z1023,z3,z4,z5,z6]),(0,[z1,z315,z3,z40,z5,z41])],[(0,[z1,z2,z3,z4,z5,z168]),(0,[z1,z3,z1024,z4,z5,z6]),(0,[z819,z1,z3,z4,z5,z6]),(0,[z1,z95,z3,z4,z5,z230])],[(0,[z348,z3,z289,z4,z5,z6]),(0,[z1025,z3,z10,z4,z5,z6]),(0,[z1,z3,z1026,z4,z5,z6]),(0,[z228,z10,z4,z5,z158,z6])]],
   [[(0,[z1,z3,z1027,z4,z5,z6]),(0,[z1,z23,z1028,z4,z5,z6]),(0,[z735,z3,z16,z4,z5,z6]),(0,[z1,z423,z16,z4,z5,z6]),(0,[z50,z7,z1,z3,z4,z100]),(0,[z1,z3,z10,z4,z1029,z6]),(0,[z1,z108,z666,z10,z5,z6]),(0,[z19,z1,z3,z10,z5,z726])],[(0,[z1,z3,z16,z4,z5,z168]),(0,[z749,z3,z289,z4,z5,z6]),(1,[z3,z10,z4,z5,z757]),(0,[z1,z946,z3,z16,z4,z5]),(0,[z447,z1,z16,z4,z5,z6]),(0,[z70,z20,z16,z4,z5,z6]),(0,[z1,z3,z16,z4,z51,z77]),(0,[z1,z3,z10,z4,z6,z787]),(0,[z80,z1,z355,z4,z175,z6]),(0,[z1,z3,z10,z837,z65,z6]),(0,[z187,z167,z1,z10,z4,z5]),(0,[z1,z1030,z3,z4,z5,z6])],[(0,[z55,z1,z161,z16,z5,z6]),(0,[z1,z16,z4,z265,z5,z6]),(0,[z1,z1031,z3,z4,z5,z6])],[(0,[z7,z1,z3,z4,z5,z194]),(0,[z1,z3,z10,z876,z5,z6]),(0,[z1,z33,z10,z4,z5,z117]),(0,[z1,z486,z16,z4,z5,z6]),(0,[z55,z1,z181,z10,z5,z6]),(0,[z25,z7,z1,z138,z5,z6]),(0,[z1,z3,z10,z4,z5,z783]),(0,[z1,z95,z3,z4,z5,z343])],[(0,[z709,z1,z3,z10,z4,z6]),(0,[z1,z1032,z10,z4,z5,z6]),(0,[z499,z3,z10,z4,z5,z86]),(0,[z80,z1,z16,z4,z175,z6]),(0,[z55,z1,z10,z28,z5,z6]),(0,[z1,z3,z10,z4,z5,z794]),(0,[z1,z181,z4,z123,z5,z6])],[(0,[z33,z83,z10,z4,z5,z6]),(0,[z1,z1033,z3,z10,z4,z5]),(0,[z1,z1034,z3,z4,z5,z6]),(0,[z80,z1,z16,z4,z28,z6]),(0,[z1,z376,z3,z4,z226,z6]),(0,[z122,z1,z181,z123,z5,z6]),(0,[z1035,z3,z10,z4,z5,z6]),(0,[z1,z3,z1036,z4,z5,z6])],[(1,[z1,z10,z4,z818,z6]),(0,[z1,z95,z181,z4,z5,z6])],[(0,[z1,z1037,z10,z4,z5,z6]),(0,[z1,z1038,z3,z4,z5,z6]),(0,[z1,z16,z4,z275,z5,z6])]],
   [[(0,[z1,z3,z16,z4,z5,z194]),(0,[z7,z1,z3,z4,z5,z235]),(0,[z116,z1,z269,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z1039]),(0,[z1,z1040,z10,z4,z5,z6])],[(0,[z3,z10,z78,z5,z623,z6]),(0,[z1,z43,z16,z4,z5,z85]),(0,[z888,z3,z16,z4,z5,z6]),(0,[z19,z1,z3,z16,z5,z97]),(0,[z25,z1,z26,z138,z5,z6]),(0,[z1,z3,z1041,z4,z5,z6]),(0,[z187,z409,z1,z3,z4,z5])],[(0,[z1,z3,z1042,z4,z5,z6]),(0,[z517,z1,z16,z4,z5,z6]),(0,[z1,z152,z10,z4,z5,z194]),(0,[z1043,z1,z3,z4,z5,z6]),(0,[z116,z1,z16,z4,z5,z6]),(0,[z55,z1,z3,z82,z5,z6]),(0,[z1,z3,z10,z5,z940,z6]),(0,[z1,z3,z10,z4,z5,z1044]),(0,[z1,z296,z3,z4,z738,z6]),(0,[z1045,z3,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z711,z100])],[(0,[z99,z3,z4,z553,z5,z6]),(0,[z1046,z3,z10,z4,z5,z6]),(0,[z125,z3,z29,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z1047]),(0,[z1,z140,z4,z5,z87,z6]),(0,[z249,z1,z3,z10,z65,z6])],[(0,[z7,z1,z3,z4,z5,z206]),(0,[z55,z1,z3,z12,z5,z6]),(0,[z1,z3,z29,z4,z5,z6]),(0,[z1,z320,z16,z4,z5,z6]),(0,[z1048,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1049])],[(0,[z1,z3,z1050,z4,z5,z6]),(0,[z1051,z3,z10,z4,z5,z6]),(0,[z1,z10,z4,z5,z158,z6]),(0,[z1,z3,z4,z737,z5,z6]),(0,[z122,z1,z140,z4,z5,z6])],[(0,[z1,z3,z1052,z4,z5,z6]),(0,[z1,z16,z4,z34,z5,z6]),(0,[z55,z1,z108,z10,z5,z6]),(1,[z1,z3,z737,z5,z6])],[(0,[z1,z134,z16,z4,z5,z6]),(0,[z1,z16,z4,z294,z5,z6]),(0,[z1,z309,z16,z4,z5,z6])]],
   [[(0,[z1,z1053,z3,z4,z5,z6]),(0,[z3,z10,z4,z5,z1054,z6])],[(0,[z1,z3,z16,z4,z5,z206]),(0,[z1,z387,z3,z4,z5,z87]),(0,[z1,z1055,z3,z4,z5,z6])],[(0,[z1,z581,z16,z4,z5,z6]),(0,[z1,z387,z16,z4,z5,z85]),(0,[z7,z1,z3,z4,z5,z917]),(0,[z1,z296,z3,z4,z244,z6]),(0,[z1,z3,z1056,z4,z5,z6])],[(0,[z1,z690,z16,z4,z5,z6]),(0,[z1,z1057,z10,z4,z5,z6]),(0,[z228,z409,z3,z4,z5,z6])],[(0,[z1,z1058,z10,z4,z5,z6])],[(0,[z1,z3,z10,z4,z719,z6]),(0,[z1,z179,z10,z4,z5,z6]),(0,[z1,z392,z16,z4,z5,z6]),(0,[z1,z16,z4,z5,z316,z6]),(0,[z1,z3,z10,z5,z6,z954]),(0,[z1,z3,z10,z1059,z5,z6]),(0,[z1,z1060,z10,z4,z5,z6])],[(0,[z3,z10,z4,z5,z274,z6]),(0,[z55,z348,z1,z3,z5,z6]),(0,[z1,z70,z16,z4,z5,z6]),(0,[z1,z108,z520,z81,z5,z6])],[(0,[z7,z1,z3,z4,z5,z254]),(0,[z1,z3,z1061,z4,z5,z6]),(0,[z1,z10,z4,z28,z818,z6]),(0,[z1,z3,z1062,z4,z5,z6])]],
   [[(0,[z1,z1063,z3,z4,z5,z6])],[(0,[z1,z340,z16,z4,z5,z6]),(0,[z55,z1,z3,z119,z5,z6]),(0,[z1,z3,z10,z5,z830,z6]),(0,[z759,z1,z3,z10,z5,z6])],[(0,[z1,z1064,z10,z4,z5,z6]),(0,[z1,z16,z4,z5,z85,z6]),(0,[z1,z3,z4,z5,z110,z56]),(0,[z1,z3,z10,z1065,z5,z6])],[(0,[z1,z1066,z10,z4,z5,z6]),(0,[z513,z1,z3,z10,z65,z6]),(0,[z1,z161,z16,z4,z5,z6]),(0,[z1067,z1,z3,z4,z5,z6]),(0,[z1,z3,z10,z197,z837,z6])],[(0,[z1,z3,z10,z4,z5,z1068]),(0,[z1,z1069,z3,z4,z5,z6]),(0,[z1,z199,z10,z4,z5,z194]),(0,[z1,z3,z16,z4,z5,z254]),(0,[z1,z3,z1070,z4,z5,z6]),(0,[z1,z3,z4,z5,z1071,z6]),(0,[z1072,z3,z10,z4,z5,z6])],[(0,[z125,z3,z10,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z258]),(0,[z1,z1073,z10,z4,z5,z6]),(0,[z1,z3,z1074,z4,z5,z6]),(0,[z20,z10,z16,z4,z5,z6]),(0,[z1,z94,z3,z4,z5,z272]),(0,[z1,z10,z4,z5,z818,z6])],[(0,[z1,z3,z141,z4,z5,z168]),(0,[z1,z152,z10,z4,z5,z254]),(0,[z1,z33,z16,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z258]),(0,[z1,z3,z10,z4,z5,z1075]),(0,[z1,z3,z10,z1076,z5,z6]),(0,[z628,z3,z10,z4,z5,z42]),(0,[z1,z191,z16,z4,z5,z6]),(0,[z1,z108,z10,z741,z5,z6]),(0,[z50,z3,z10,z4,z5,z204])]],
   [[(0,[z1,z3,z1077,z4,z5,z6]),(0,[z1,z95,z3,z4,z5,z87])],[(0,[z1,z83,z141,z4,z5,z6])],[(0,[z1,z3,z16,z4,z5,z258]),(0,[z1,z3,z104,z4,z5,z6]),(0,[z249,z7,z1,z3,z65,z6]),(0,[z1,z94,z3,z4,z5,z722]),(0,[z1078,z1,z3,z4,z5,z6])],[(0,[z1,z3,z281,z4,z5,z6]),(0,[z357,z1,z3,z4,z5,z6]),(0,[z249,z1,z3,z90,z65,z6])],[(0,[z1,z3,z1079,z4,z5,z6]),(0,[z80,z1,z119,z16,z5,z6]),(0,[z1,z387,z3,z4,z5,z326]),(0,[z7,z817,z1,z4,z5,z6]),(0,[z25,z1,z10,z741,z5,z6])],[(1,[z816,z10,z4,z5,z6]),(0,[z1080,z1,z3,z4,z5,z6]),(0,[z122,z1,z3,z4,z5,z254]),(0,[z1,z1081,z3,z4,z5,z6]),(0,[z1,z1082,z3,z10,z4,z5]),(0,[z1,z344,z16,z4,z5,z6]),(0,[z1,z3,z1083,z4,z5,z6])],[(0,[z817,z1,z3,z4,z5,z6]),(0,[z63,z20,z10,z4,z5,z6]),(0,[z7,z1,z3,z4,z5,z233]),(0,[z80,z1,z26,z4,z5,z6])],[(0,[z1,z400,z3,z4,z5,z56]),(0,[z228,z3,z4,z5,z90,z6])]],
   [[(0,[z1,z3,z10,z4,z5,z857]),(0,[z106,z15,z212,z4,z5,z6]),(0,[z219,z1,z152,z4,z5,z6]),(0,[z1,z16,z4,z28,z5,z6]),(0,[z1,z70,z104,z4,z5,z6]),(0,[z1,z733,z4,z5,z41,z6])],[(0,[z50,z1,z3,z10,z4,z178]),(0,[z1,z3,z1084,z4,z5,z6]),(0,[z70,z20,z10,z4,z5,z117])],[(0,[z58,z3,z10,z78,z5,z6]),(0,[z80,z1,z812,z4,z5,z6]),(0,[z1085,z1,z3,z4,z5,z6]),(0,[z1,z108,z26,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z1086]),(0,[z1,z3,z1087,z4,z5,z6]),(0,[z167,z1,z10,z4,z5,z233]),(0,[z1088,z1,z3,z4,z5,z6])],[(0,[z64,z388,z3,z4,z5,z6]),(0,[z25,z1,z10,z138,z5,z6])],[(0,[z1,z1089,z10,z4,z5,z6]),(0,[z1,z385,z16,z4,z5,z6]),(0,[z1,z902,z3,z16,z4,z5]),(0,[z1,z386,z16,z4,z5,z6]),(0,[z122,z1,z3,z123,z5,z6]),(0,[z1,z3,z12,z13,z5,z6])],[(0,[z20,z3,z10,z4,z5,z6]),(0,[z55,z1,z387,z3,z5,z6]),(0,[z50,z1,z3,z16,z4,z100]),(0,[z3,z10,z4,z5,z885,z6]),(0,[z7,z167,z1,z4,z5,z6])],[(0,[z1090,z3,z10,z4,z5,z6]),(0,[z122,z1,z3,z26,z5,z6]),(0,[z1,z27,z10,z4,z28,z6]),(0,[z1091,z1,z10,z4,z5,z6])],[(0,[z1,z3,z10,z1092,z5,z6]),(0,[z570,z3,z10,z4,z5,z42]),(0,[z74,z3,z10,z147,z5,z6]),(0,[z149,z1,z119,z16,z5,z6]),(0,[z1,z94,z3,z4,z5,z56]),(0,[z1,z3,z4,z5,z87,z722]),(0,[z1,z315,z733,z4,z5,z6])]],
   [[(0,[z106,z7,z15,z4,z5,z6]),(0,[z1,z199,z10,z4,z5,z254]),(0,[z1,z24,z16,z4,z5,z85])],[(0,[z1,z3,z10,z4,z5,z872]),(0,[z1,z3,z10,z4,z5,z1093]),(0,[z1,z3,z4,z5,z1094,z6]),(0,[z7,z1,z543,z4,z5,z6]),(0,[z1,z108,z181,z10,z5,z6]),(0,[z1,z43,z10,z4,z5,z780]),(0,[z1,z1095,z10,z4,z5,z6]),(0,[z1,z3,z1096,z4,z5,z6])],[],[(0,[z1,z3,z10,z1097,z5,z6]),(0,[z234,z3,z10,z4,z75,z235])],[(0,[z1,z3,z4,z5,z6,z1098]),(0,[z1,z16,z4,z5,z215,z6]),(0,[z1,z26,z4,z138,z5,z6])],[(0,[z1,z329,z16,z4,z5,z6]),(0,[z1,z3,z16,z4,z5,z832]),(0,[z1,z3,z4,z5,z90,z6])],[(0,[z1,z379,z16,z4,z5,z6]),(0,[z1,z1099,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z1100]),(0,[z25,z1,z181,z10,z5,z6]),(0,[z1101,z1,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z6,z711])],[(0,[z1,z3,z1102,z4,z5,z6]),(0,[z234,z3,z10,z4,z75,z206]),(0,[z1,z238,z16,z4,z5,z6]),(0,[z1,z10,z4,z5,z780,z117])]],
   [[(0,[z1,z16,z4,z5,z224,z6]),(0,[z1,z3,z10,z4,z5,z1103]),(0,[z3,z16,z4,z5,z6,z833]),(0,[z167,z1,z16,z4,z5,z6]),(1,[z1,z10,z741,z5,z6]),(0,[z1104,z3,z10,z4,z5,z6])],[(0,[z0,z83,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z1105]),(0,[z270,z55,z1,z3,z5,z6]),(0,[z1,z16,z4,z5,z405,z6])],[(0,[z1,z181,z10,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z1106])],[(0,[z1,z152,z16,z4,z5,z6]),(0,[z1,z3,z10,z905,z5,z6]),(0,[z1,z3,z10,z4,z5,z1107]),(0,[z1,z1108,z10,z4,z5,z6])],[(0,[z1,z3,z1109,z4,z5,z6]),(0,[z1,z812,z16,z4,z5,z6]),(1,[z20,z16,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z896])],[(0,[z1,z3,z119,z16,z5,z6])],[(0,[z1,z134,z199,z4,z5,z6]),(0,[z416,z1,z140,z4,z5,z6]),(0,[z249,z3,z10,z274,z65,z6]),(0,[z1110,z1,z3,z4,z5,z6])],[(0,[z1,z3,z141,z4,z5,z258]),(0,[z0,z2,z83,z4,z5,z6]),(0,[z228,z3,z10,z147,z5,z6]),(0,[z3,z10,z4,z611,z5,z42]),(0,[z180,z1,z16,z4,z28,z6]),(0,[z1,z376,z10,z4,z28,z6]),(0,[z1,z3,z915,z4,z5,z6]),(0,[z3,z10,z4,z51,z77,z204])]],
   [[(0,[z1,z3,z10,z920,z5,z6]),(0,[z1,z3,z1111,z4,z5,z6]),(0,[z1,z3,z92,z4,z5,z6]),(0,[z74,z7,z3,z59,z5,z6])],[(0,[z1112,z1,z3,z10,z4,z6]),(0,[z1,z1113,z10,z4,z5,z6]),(0,[z3,z118,z10,z4,z5,z42]),(0,[z1,z273,z3,z4,z5,z6]),(0,[z1,z3,z943,z16,z5,z6]),(0,[z55,z7,z1,z3,z5,z6]),(0,[z1,z3,z1114,z4,z5,z6]),(0,[z1,z181,z4,z5,z6,z56])],[(0,[z1,z3,z1115,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z1116]),(0,[z74,z3,z16,z59,z5,z6]),(0,[z1,z431,z16,z4,z5,z6]),(0,[z1,z351,z16,z4,z5,z6]),(0,[z7,z1,z140,z4,z5,z6])],[(0,[z1,z3,z10,z925,z5,z6]),(0,[z1,z3,z10,z4,z5,z711])],[(0,[z1,z3,z212,z4,z5,z6]),(0,[z1,z3,z1117,z4,z5,z6]),(0,[z1,z3,z10,z4,z1118,z6]),(0,[z1,z1028,z10,z4,z5,z6]),(0,[z1,z3,z10,z1119,z5,z6])],[(0,[z106,z15,z10,z4,z5,z6]),(0,[z63,z817,z1,z4,z5,z6]),(0,[z1,z1120,z10,z4,z5,z6]),(0,[z19,z1,z3,z10,z324,z5])],[(0,[z348,z83,z16,z4,z5,z6]),(0,[z116,z1,z3,z4,z5,z6]),(0,[z137,z1,z16,z4,z5,z6]),(0,[z1,z804,z16,z4,z5,z6])],[(0,[z1,z83,z16,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z1121]),(0,[z55,z1,z181,z16,z5,z6]),(0,[z1,z3,z10,z930,z5,z6]),(0,[z1,z10,z81,z741,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 525) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 525).take 524) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1049).take 141) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1190)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [525, 524, 141] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 107).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 107).take 107).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 214).take 42).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [107, 107, 42] = true :=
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

end PEqualNP.Outside.L_meta_92178

theorem PEqualNP.Outside.L_meta_92178 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241896 * 2 ^ 32 + 4008230912) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241896 * 2 ^ 32 + 4008230912) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_92178.solve