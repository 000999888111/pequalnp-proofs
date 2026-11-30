import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_92131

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
  Nat.testBit (4008241864 * 2 ^ 32 + 4007714816) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x408d8af0cc3c3c30#64 ++ 0x2408d8af0cc3c3c3#64 ++ 0xd19f9ff1dc7c7c7d#64 ++ 0xbd19f9ff1dc7c7c7#64 : BitVec 256),
   (0x0622a6174d8d8d80#64 ++ 0x40622a6174d8d8d8#64 ++ 0xee63e63fef8f8f86#64 ++ 0xfee63e63fef8f8f8#64 : BitVec 256),
   (0xb054583a3006d6d0#64 ++ 0x8b054583a3006d6d#64 ++ 0xf07c783e300fffff#64 ++ 0xef07c783e300ffff#64 : BitVec 256),
   (0x3b00774036d00b64#64 ++ 0x03b00774036d00b6#64 ++ 0x7f807fc03ff00ff7#64 ++ 0xf7f807fc03ff00ff#64 : BitVec 256),
   (0x3dfb80003b6b6002#64 ++ 0x13dfb80003b6b600#64 ++ 0xbfff80003ffff008#64 ++ 0xfbfff80003ffff00#64 : BitVec 256),
   (0xffff7dad80000001#64 ++ 0x1ffff7dad8000000#64 ++ 0xffffffffc0000000#64 ++ 0xdffffffffc000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [11, 4]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [6, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0622a6174d8d8d80 0x40622a6174d8d8d8 0xee63e63fef8f8f86 0xfee63e63fef8f8f8

def z1 : W := mkw 0x3900510000000000 0x0390051000000000 0x118019c000000000 0x0118019c00000000

def z2 : W := mkw 0x3b00774036d00b64 0x03b00774036d00b6 0x7f807fc03ff00ff7 0xf7f807fc03ff00ff

def z3 : W := mkw 0x3dfb80003b6b6002 0x13dfb80003b6b600 0xbfff80003ffff008 0xfbfff80003ffff00

def z4 : W := mkw 0x408d8af0cc3c3c30 0x2408d8af0cc3c3c3 0xd19f9ff1dc7c7c7d 0xbd19f9ff1dc7c7c7

def z5 : W := mkw 0xb054583a3006d6d0 0x8b054583a3006d6d 0xf07c783e300fffff 0xef07c783e300ffff

def z6 : W := mkw 0xffff7dad80000001 0x1ffff7dad8000000 0xffffffffc0000000 0xdffffffffc000000

def z7 : W := mkw 0x0000024004100820 0x0000002400410082 0x40001fc000000c75 0x040001fc000000c7

def z8 : W := mkw 0x0f22a7574fdd8da4 0x40f22a7574fdd8da 0xefe3e7ffefff8f86 0xfefe3e7ffefff8f8

def z9 : W := mkw 0x84ff883a092ff492 0x984ff883a092ff49 0x807f803e000ff008 0x0807f803e000ff00

def z10 : W := mkw 0x3b00754032500264 0x03b0075403250026 0x7f807fc010700071 0xd7f807fc01070007

def z11 : W := mkw 0x3672a6177d8fcd80 0x43672a6177d8fcd8 0xfe7fe63fff8fff8e 0xffe7fe63fff8fff8

def z12 : W := mkw 0x000000023002c2c0 0x8000000023002c2c 0x0000000020038382 0x0000000002003838

def z13 : W := mkw 0xbdff883a3b6ff492 0x9bdff883a3b6ff49 0xbfff803e3ffff008 0xfbfff803e3ffff00

def z14 : W := mkw 0x8054083a0006d490 0x88054083a0006d49 0x807c003e000ff008 0x0807c003e000ff00

def z15 : W := mkw 0xbdffd83a3b6ff6d2 0x9bdffd83a3b6ff6d 0xfffff83e3fffffff 0xffffff83e3ffffff

def z16 : W := mkw 0x79dd08e0b2727032 0x379dd08e0b272703 0x119c19c010707079 0x0119c19c01070707

def z17 : W := mkw 0x0000024004100820 0x0000002400410082 0x51801fc01c700c75 0xb51801fc01c700c7

def z18 : W := mkw 0x0200260004800900 0x0020026000480090 0x6e0066002f800f86 0xf6e0066002f800f8

def z19 : W := mkw 0x3ffba4053b6b6002 0x13ffba4053b6b600 0xffffe63ffffff008 0xfffffe63ffffff00

def z20 : W := mkw 0x04fb8000092b6002 0x104fb8000092b600 0x807f8000000ff008 0x0807f8000000ff00

def z21 : W := mkw 0x3900000032400000 0x0390000003240000 0x3f8000003ff00000 0xf3f8000003ff0000

def z22 : W := mkw 0xb672f61f7d8fcfc0 0xcb672f61f7d8fcfc 0xee63e63fef8f8f86 0xfee63e63fef8f8f8

def z23 : W := mkw 0x0422800009090000 0x0042280000909000 0xae6380002f8f8000 0xfae6380002f8f800

def z24 : W := mkw 0x0622f7574d9d8fe4 0x40622f7574d9d8fe 0xee63ffffef8f8ff7 0xfee63ffffef8f8ff

def z25 : W := mkw 0x3950000032424000 0x0395000003242400 0xbffc00003ffff008 0xfbffc00003ffff00

def z26 : W := mkw 0xbb547f7a36d6dff4 0x8bb547f7a36d6dff 0xfffc7ffe3fffffff 0xffffc7ffe3ffffff

def z27 : W := mkw 0x000082504c3c3c30 0x2000082504c3c3c3 0x000000001c7c7c7d 0x2000000001c7c7c7

def z28 : W := mkw 0xffff7fedb6d00b65 0x1ffff7fedb6d00b6 0xfffffffffff00ff7 0xffffffffffff00ff

def z29 : W := mkw 0x42042ef7c4949db0 0x642042ef7c4949db 0x40007fffc0000ff7 0x040007fffc0000ff

def z30 : W := mkw 0x46afaef7cdbdbdb0 0x646afaef7cdbdbdb 0xffffffffffffffff 0xffffffffffffffff

def z31 : W := mkw 0xb950510800000001 0x1b95051080000000 0x0000000000000000 0x0000000000000000

def z32 : W := mkw 0x000082504c3c3c30 0x2000082504c3c3c3 0xc0038631dc7c7c7d 0xbc0038631dc7c7c7

def z33 : W := mkw 0xc4ff08ad80000001 0x1c4ff08ad8000000 0x807f803fc0000000 0x0807f803fc000000

def z34 : W := mkw 0x3900024036d00b64 0x03900024036d00b6 0x3f8000003ff00ff7 0xf3f8000003ff00ff

def z35 : W := mkw 0xf0dddaf8cc3c3c30 0x2f0dddaf8cc3c3c3 0xf1ffffffdc7c7c7d 0xff1ffffffdc7c7c7

def z36 : W := mkw 0x0200775744948fe4 0x40200775744948fe 0x40007fffc0000ff7 0x040007fffc0000ff

def z37 : W := mkw 0xb2547f7a3496dff4 0x8b2547f7a3496dff 0xf07c7ffe300fffff 0xef07c7ffe300ffff

def z38 : W := mkw 0xbf72750d00000001 0x1bf72750d0000000 0x7fe07fce00000000 0xd7fe07fce0000000

def z39 : W := mkw 0xbd76583a3347d6d2 0x9bd76583a3347d6d 0xfe7c783e338fffff 0xefe7c783e338ffff

def z40 : W := mkw 0xfb047dad80000001 0x0fb047dad8000000 0x7f807fffc0000000 0xd7f807fffc000000

def z41 : W := mkw 0x3b00750032c00344 0x03b00750032c0034 0x2e00600023800382 0x42e0060002380038

def z42 : W := mkw 0x000080000b692002 0x0000080000b69200 0x000000000ff00000 0x0000000000ff0000

def z43 : W := mkw 0x3b00775776d48fe4 0x43b00775776d48fe 0x7f807ffffff00ff7 0xf7f807ffffff00ff

def z44 : W := mkw 0x3ffbf7403ffb6b66 0x13ffbf7403ffb6b6 0xffffffc03fffffff 0xfffffffc03ffffff

def z45 : W := mkw 0x0000024004900b64 0x00000024004900b6 0x0000000000000ff7 0x00000000000000ff

def z46 : W := mkw 0x3b00750000000000 0x03b0075000000000 0x2e00600000000000 0x42e0060000000000

def z47 : W := mkw 0xfffffdad88282001 0x1fffffdad8828200 0xffffffffdc7c7008 0xfffffffffdc7c700

def z48 : W := mkw 0x000080003b6b6002 0x0000080003b6b600 0x000000003ffff008 0x2000000003ffff00

def z49 : W := mkw 0xfffffdadbb6b6003 0x1fffffdadbb6b600 0xfffffffffffff008 0xffffffffffffff00

def z50 : W := mkw 0xb2547e3a3486dfd0 0x8b2547e3a3486dfd 0xfe7c7e3e3f8fffff 0xffe7c7e3e3f8ffff

def z51 : W := mkw 0xb2547e3f7486dfd0 0xcb2547e3f7486dfd 0xf07c7e3ff00fffff 0xef07c7e3ff00ffff

def z52 : W := mkw 0xb054582830000240 0x0b05458283000024 0xf07c783e30000ff7 0xef07c783e30000ff

def z53 : W := mkw 0xc2047dad80000001 0x0c2047dad8000000 0x40007fffc0000000 0x040007fffc000000

def z54 : W := mkw 0x40040af0c4141c30 0x240040af0c4141c3 0x40001ff1c0000c75 0x040001ff1c0000c7

def z55 : W := mkw 0x0000001200048480 0x0000000120004848 0x4000603e00000f86 0x04000603e00000f8

def z56 : W := mkw 0x39d9000032626002 0x139d900003262600 0x119c000010707008 0x0119c00001070700

def z57 : W := mkw 0xffff7dadb2626003 0x1ffff7dadb262600 0xffffffffd0707008 0xdffffffffd070700

def z58 : W := mkw 0xffff7dad80000001 0x1ffff7dad8000000 0x1f9f9fc1c0000000 0x11f9f9fc1c000000

def z59 : W := mkw 0x39d980003b6b6002 0x139d980003b6b600 0x119c00003ffff008 0x2119c00003ffff00

def z60 : W := mkw 0xbf72750d00000001 0x1bf72750d0000000 0x2e60600e00000000 0x42e60600e0000000

def z61 : W := mkw 0x008982104c2c2c00 0x0008982104c2c2c0 0xd19f8631dc7c7c0c 0xbd19f8631dc7c7c0

def z62 : W := mkw 0x0200264036d00b64 0x00200264036d00b6 0x6e0066003ff00ff7 0xf6e0066003ff00ff

def z63 : W := mkw 0x7b8d7da080000000 0x07b8d7da08000000 0xff9ffff1c0000000 0xdff9ffff1c000000

def z64 : W := mkw 0x408982c0cc382820 0x2408982c0cc38282 0x919f87c1dc7c7008 0xb919f87c1dc7c700

def z65 : W := mkw 0xffffffedcc382821 0x3ffffffedcc38282 0xffffffffcc700000 0xdffffffffcc70000

def z66 : W := mkw 0xb054583a3006d6d0 0x8b054583a3006d6d 0x501c783e10007fff 0x0501c783e10007ff

def z67 : W := mkw 0x3dfb82107f6f6c02 0x13dfb82107f6f6c0 0xffff8631fffffc0c 0xfffff8631fffffc0

def z68 : W := mkw 0x408d08a080000000 0x0408d08a08000000 0xd19f9ff1c0000000 0x9d19f9ff1c000000

def z69 : W := mkw 0x000082124d8d8d80 0x4000082124d8d8d8 0x000000002f8f8f86 0x2000000002f8f8f8

def z70 : W := mkw 0xf9dd59a880000001 0x1f9dd59a88000000 0x119c19c000000000 0x0119c19c00000000

def z71 : W := mkw 0x408d8ae0cc383830 0x2408d8ae0cc38383 0x119f9fc1dc707079 0x1119f9fc1dc70707

def z72 : W := mkw 0xb054083a3006d490 0x8b054083a3006d49 0xb07c003e300ff008 0xeb07c003e300ff00

def z73 : W := mkw 0x7b8dfff0fefc3f74 0x27b8dfff0fefc3f7 0xff9ffff1fffc7fff 0xfff9ffff1fffc7ff

def z74 : W := mkw 0x3f22750733c183c4 0x43f22750733c183c 0x2e60600e23838382 0x42e60600e2383838

def z75 : W := mkw 0x0200774004900b64 0x00200774004900b6 0x6e007fc02f800ff7 0xf6e007fc02f800ff

def z76 : W := mkw 0x0000001200048480 0x0000000120004848 0x8060003e000f8000 0x08060003e000f800

def z77 : W := mkw 0x3b00f7403ffb6b66 0x03b00f7403ffb6b6 0x7f807fc03fffffff 0xf7f807fc03ffffff

def z78 : W := mkw 0x06aba6174dadad80 0x406aba6174dadad8 0xffffe63fffffff8e 0xfffffe63fffffff8

def z79 : W := mkw 0xc28d7dad80000001 0x0c28d7dad8000000 0xd19fffffc0000000 0x9d19fffffc000000

def z80 : W := mkw 0x400002c0c4100820 0x2400002c0c410082 0x000007c1c0000000 0x0000007c1c000000

def z81 : W := mkw 0xbb547d2800000000 0x0bb547d280000000 0xfffc7ffe00000000 0xdfffc7ffe0000000

def z82 : W := mkw 0x44ab008580000001 0x144ab00858000000 0x00038001c0000000 0x000038001c000000

def z83 : W := mkw 0xfdff88adbb6b6003 0x1fdff88adbb6b600 0xbfff803ffffff008 0xfbfff803ffffff00

def z84 : W := mkw 0x0089800008282000 0x0008980000828200 0x919f80001c7c7008 0xb919f80001c7c700

def z85 : W := mkw 0x7dff8af0ff7f7c32 0x37dff8af0ff7f7c3 0xffff9ff1fffffc7d 0xfffff9ff1fffffc7

def z86 : W := mkw 0xf9dd59a8b0025251 0x9f9dd59a8b002525 0x119c19c010007079 0x0119c19c01000707

def z87 : W := mkw 0x0200260004800900 0x0020026000480090 0x4000660000000f86 0x04000660000000f8

def z88 : W := mkw 0x0000001740048480 0x4000000174004848 0x0000003fc0000000 0x00000003fc000000

def z89 : W := mkw 0x0000001200048480 0x0000000120004848 0xe060603e200f8f86 0xee060603e200f8f8

def z90 : W := mkw 0x0622a6054d890900 0x40622a6054d89090 0x0e038601cf800000 0x10e038601cf80000

def z91 : W := mkw 0x0622a6074d898980 0x40622a6074d89898 0x2e63e60fef838382 0x52e63e60fef83838

def z92 : W := mkw 0x408d08e080303030 0x2408d08e08030303 0xd19f9ff1d0707079 0x9d19f9ff1d070707

def z93 : W := mkw 0x000000123006d6d0 0x8000000123006d6d 0xe060603e300fffff 0xee060603e300ffff

def z94 : W := mkw 0x0622a6174d8d8d80 0x40622a6174d8d8d8 0xc063e63fc00f8f86 0x0c063e63fc00f8f8

def z95 : W := mkw 0xffff7dadb0000241 0x1ffff7dadb000024 0xfffffffff0000ff7 0xffffffffff0000ff

def z96 : W := mkw 0xbf72750d32c00345 0x1bf72750d32c0034 0x2e60600e23800382 0x42e60600e2380038

def z97 : W := mkw 0xbf72750d00000001 0x1bf72750d0000000 0xee63e63fc0000000 0xdee63e63fc000000

def z98 : W := mkw 0x0000000000000000 0x0000000000000000 0x118000001c700000 0xb118000001c70000

def z99 : W := mkw 0x3004583030041650 0x0300458303004165 0xf01c7830300c7fff 0xef01c7830300c7ff

def z100 : W := mkw 0x44ff88b0c92f7412 0x344ff88b0c92f741 0x807f8031c00ff008 0x0807f8031c00ff00

def z101 : W := mkw 0x04228012090d8480 0x004228012090d848 0xee63e03e2f8f8f86 0xfee63e03e2f8f8f8

def z102 : W := mkw 0x3b00750032c00344 0x03b00750032c0034 0x7f807fc023800382 0xd7f807fc02380038

def z103 : W := mkw 0x0000024036d00b64 0x00000024036d00b6 0x000000003ff00ff7 0x2000000003ff00ff

def z104 : W := mkw 0x3dfb80003b6b6002 0x13dfb80003b6b600 0xae7f8000238ff008 0x4ae7f8000238ff00

def z105 : W := mkw 0x3b00750000000000 0x03b0075000000000 0x7f807fc000000000 0xd7f807fc00000000

def z106 : W := mkw 0x3fabf7403ff92b66 0x13fabf7403ff92b6 0x7f83ffc03ff00ff7 0xf7f83ffc03ff00ff

def z107 : W := mkw 0x40040af0c4141c30 0x240040af0c4141c3 0xd01c1ff1d00c7c7d 0xad01c1ff1d00c7c7

def z108 : W := mkw 0x408982c0cc382820 0x2408982c0cc38282 0x018387c1cc700000 0x1018387c1cc70000

def z109 : W := mkw 0xb050500a3002c2c0 0x8b050500a3002c2c 0x2060600e20038382 0x42060600e2003838

def z110 : W := mkw 0x3ffba6177fefed82 0x53ffba6177fefed8 0xffffe63fffffff8e 0xfffffe63fffffff8

def z111 : W := mkw 0x3ffba4073bebe182 0x53ffba4073bebe18 0xbfffe00e3ffff38a 0xfbfffe00e3ffff38

def z112 : W := mkw 0x408d08e080303030 0x2408d08e08030303 0x119c19c010707079 0x0119c19c01070707

def z113 : W := mkw 0xf0dddafafc3efef0 0xaf0dddafafc3efef 0xf1fffffffc7fffff 0xff1fffffffc7ffff

def z114 : W := mkw 0xb054582830025250 0x8b05458283002525 0x101c180010007079 0x0101c18001000707

def z115 : W := mkw 0xc4ff88bfc90d8481 0x5c4ff88bfc90d848 0x807f803fc00f8000 0x0807f803fc00f800

def z116 : W := mkw 0x3000500030000240 0x0300050003000024 0x7000780030000ff7 0xe7000780030000ff

def z117 : W := mkw 0xc2047fed84900b65 0x0c2047fed84900b6 0x40007fffc0000ff7 0x040007fffc0000ff

def z118 : W := mkw 0x3b00754032d00364 0x03b00754032d0036 0x3f8079c033f003f3 0x43f8079c033f003f

def z119 : W := mkw 0x300050123006d6d0 0x8300050123006d6d 0x70007800300fffff 0xe70007800300ffff

def z120 : W := mkw 0x408d0af0c4141c30 0x2408d0af0c4141c3 0xd19f9ff1c0000c75 0x9d19f9ff1c0000c7

def z121 : W := mkw 0x000082124d8d8d80 0x4000082124d8d8d8 0xe060603e2f8f8f86 0xee060603e2f8f8f8

def z122 : W := mkw 0x000082527fdd8fe4 0x4000082527fdd8fe 0x000000003fff8ff7 0x2000000003fff8ff

def z123 : W := mkw 0x0622240701818180 0x4062224070181818 0x2e60600e23838382 0x42e60600e2383838

def z124 : W := mkw 0x0200774004900b64 0x00200774004900b6 0x40007fc000000ff7 0x040007fc000000ff

def z125 : W := mkw 0x3050000030024000 0x0305000003002400 0xb07c0000300ff008 0xeb07c0000300ff00

def z126 : W := mkw 0x40048af0cc1c1c30 0x240048af0cc1c1c3 0xc0039ff1cc0c0c75 0xbc0039ff1cc0c0c7

def z127 : W := mkw 0xb9dd583a3266f6d2 0x9b9dd583a3266f6d 0xf1fc783e307fffff 0xef1fc783e307ffff

def z128 : W := mkw 0x39d9000000000000 0x139d900000000000 0x119c000000000000 0x0119c00000000000

def z129 : W := mkw 0xc6267dad80000001 0x0c6267dad8000000 0xee63ffffc0000000 0xdee63ffffc000000

def z130 : W := mkw 0x408d88b0c82c3410 0x2408d88b0c82c341 0x801f8031c00c7008 0x0801f8031c00c700

def z131 : W := mkw 0x7b047ff0f6d41f74 0x27b047ff0f6d41f7 0x7f807ff1fff00ff7 0xf7f807ff1fff00ff

def z132 : W := mkw 0x7dff8af0cc3c3c30 0x37dff8af0cc3c3c3 0xffff9ff1dc7c7c7d 0xfffff9ff1dc7c7c7

def z133 : W := mkw 0x408982d0cc3c3c30 0x2408982d0cc3c3c3 0x018387c1dc7c7c7d 0x3018387c1dc7c7c7

def z134 : W := mkw 0x0200260544800900 0x4020026054480090 0x00000601c0000000 0x000000601c000000

def z135 : W := mkw 0xb054583a3006d6d0 0x8b054583a3006d6d 0x101c1800300fffff 0x2101c1800300ffff

def z136 : W := mkw 0xffff7dadb2400001 0x1ffff7dadb240000 0xfffffffffff00000 0xffffffffffff0000

def z137 : W := mkw 0xcfff2dad80000001 0x1cfff2dad8000000 0x8fff87ffc0000000 0x18fff87ffc000000

def z138 : W := mkw 0x3b00750032c00344 0x03b00750032c0034 0x7e00780033800ff7 0xe7e00780033800ff

def z139 : W := mkw 0x0000000000000000 0x0000000000000000 0x2e0000002f800000 0xf2e0000002f80000

def z140 : W := mkw 0x3f72240733c3c182 0x53f72240733c3c18 0x2e60600e23838382 0x42e60600e2383838

def z141 : W := mkw 0x3ffb240500000000 0x13ffb24050000000 0xffffe63fc0000000 0xdffffe63fc000000

def z142 : W := mkw 0x408d8af2cc3cbcb0 0x2408d8af2cc3cbcb 0xf1fffffffc7fffff 0xff1fffffffc7ffff

def z143 : W := mkw 0x0000000030024000 0x0000000003002400 0x00000000300ff008 0x200000000300ff00

def z144 : W := mkw 0x00000012000496d0 0x800000012000496d 0x0000000000000ff7 0x00000000000000ff

def z145 : W := mkw 0x3900000032400000 0x0390000003240000 0x1180000010700000 0x0118000001070000

def z146 : W := mkw 0x0000001000040400 0x0000000100004040 0xc0000030000c0c04 0xac0000030000c0c0

def z147 : W := mkw 0x0622a6000d890900 0x00622a6000d89090 0xee63e6002f8f8f86 0xfee63e6002f8f8f8

def z148 : W := mkw 0x04228017490d8480 0x404228017490d848 0xae63803fef8f8000 0xfae63803fef8f800

def z149 : W := mkw 0xb954596832525274 0x8b95459683252527 0x119c19c010707079 0x0119c19c01070707

def z150 : W := mkw 0xffff7dafb002c2c1 0x9ffff7dafb002c2c 0xffffffffe0038382 0xdffffffffe003838

def z151 : W := mkw 0xfffffdad892b6003 0x1fffffdad892b600 0xffffffffc00ff008 0xdffffffffc00ff00

def z152 : W := mkw 0x0622240701818180 0x4062224070181818 0xee63e63fe3838382 0xdee63e63fe383838

def z153 : W := mkw 0x46af2ca580000000 0x046af2ca58000000 0xffffffffc0000000 0xdffffffffc000000

def z154 : W := mkw 0x3ffbf5003beb6346 0x13ffbf5003beb634 0xbfffe0003ffff38a 0xfbfffe0003ffff38

def z155 : W := mkw 0x0b00250002c00104 0x00b00250002c0010 0x0e00000003800000 0x00e0000000380000

def z156 : W := mkw 0x7ffb258580000001 0x17ffb25858000000 0xbfff87c1c0000000 0xdbfff87c1c000000

def z157 : W := mkw 0x0622a6154c0c0c00 0x00622a6154c0c0c0 0xee63e63fcc0c0c04 0xfee63e63fcc0c0c0

def z158 : W := mkw 0x798ddbf0fe7c3e74 0x2798ddbf0fe7c3e7 0xd19f9ff1dc7c7c7d 0xbd19f9ff1dc7c7c7

def z159 : W := mkw 0x0622a6054d890900 0x40622a6054d89090 0x6e03e601ef800f86 0xf6e03e601ef800f8

def z160 : W := mkw 0x0000000000000000 0x0000000000000000 0x901c0000100c7008 0xa901c0000100c700

def z161 : W := mkw 0x0000800008282000 0x0000080000828200 0x000000001c7c7008 0x2000000001c7c700

def z162 : W := mkw 0x3200774034900b64 0x03200774034900b6 0x70007fc030000ff7 0xe70007fc030000ff

def z163 : W := mkw 0x3ffb774036d00b64 0x13ffb774036d00b6 0xffffffc03ff00ff7 0xfffffffc03ff00ff

def z164 : W := mkw 0x3dfb82127fefed82 0x53dfb82127fefed8 0xbfff80003fffff8e 0xfbfff80003fffff8

def z165 : W := mkw 0x0622a6577fdd8fe4 0x40622a6577fdd8fe 0xee63e63fffff8ff7 0xfee63e63fffff8ff

def z166 : W := mkw 0x0422800009090000 0x0042280000909000 0x0e0380000f800000 0x10e0380000f80000

def z167 : W := mkw 0x8050000a0002c080 0x88050000a0002c08 0x0060000e00038000 0x00060000e0003800

def z168 : W := mkw 0x000000123006d6d0 0x8000000123006d6d 0x00000000300fffff 0x200000000300ffff

def z169 : W := mkw 0xb676fe3f7d8fdfd0 0xcb676fe3f7d8fdfd 0xfe7ffe3fff8fffff 0xffe7ffe3fff8ffff

def z170 : W := mkw 0x34fb8000392b6002 0x134fb8000392b600 0xb07f8000300ff008 0xeb07f8000300ff00

def z171 : W := mkw 0x8054082800000000 0x0805408280000000 0x807c003e00000000 0x0807c003e0000000

def z172 : W := mkw 0xb054d83a3b6ff6d2 0x8b054d83a3b6ff6d 0xf07c783e3fffffff 0xef07c783e3ffffff

def z173 : W := mkw 0xf0dd58a880000000 0x0f0dd58a88000000 0xf1ffffffc0000000 0xdf1ffffffc000000

def z174 : W := mkw 0xb6767c3f3187d7d0 0xcb6767c3f3187d7d 0xfe7c783e338fffff 0xefe7c783e338ffff

def z175 : W := mkw 0x3900534036d00b64 0x03900534036d00b6 0x118019c03ff00ff7 0x2118019c03ff00ff

def z176 : W := mkw 0x3f72750033c34346 0x13f72750033c3434 0x2e60600023838382 0x42e6060002383838

def z177 : W := mkw 0x3050000030024000 0x0305000003002400 0x2060000020038000 0x4206000002003800

def z178 : W := mkw 0xffff7fad84800901 0x1ffff7fad8480090 0xffffffffef800f86 0xfffffffffef800f8

def z179 : W := mkw 0x3f22750500000000 0x03f2275050000000 0xffe3ffffc0000000 0xdffe3ffffc000000

def z180 : W := mkw 0x3f22f7577fdd8fe4 0x43f22f7577fdd8fe 0xffe3ffffffff8ff7 0xfffe3ffffffff8ff

def z181 : W := mkw 0x0200264004900920 0x0020026400490092 0x7f807fc03ff00ff7 0xf7f807fc03ff00ff

def z182 : W := mkw 0x39d9514032726266 0x139d951403272626 0x119c19c010707079 0x0119c19c01070707

def z183 : W := mkw 0xfffffdbdc82c3411 0x3fffffdbdc82c341 0xffffffffc00c7008 0xdffffffffc00c700

def z184 : W := mkw 0x0622a6054d890900 0x40622a6054d89090 0xae638601ef8f8000 0xfae638601ef8f800

def z185 : W := mkw 0x798d8af0fe7c3c30 0x2798d8af0fe7c3c3 0xff9f9ff1fffc7c7d 0xfff9f9ff1fffc7c7

def z186 : W := mkw 0x408d88b0c82c3410 0x2408d88b0c82c341 0x919f8031dc7c7008 0xb919f8031dc7c700

def z187 : W := mkw 0x0000000000000000 0x0000000000000000 0x51801fc000000000 0x951801fc00000000

def z188 : W := mkw 0x408d88a088282000 0x0408d88a08828200 0xd19f9ff1dc7c7008 0xbd19f9ff1dc7c700

def z189 : W := mkw 0x0622a6574dbdbdb0 0x60622a6574dbdbdb 0xee63e63fffffffff 0xfee63e63ffffffff

def z190 : W := mkw 0x7fab77c5b6d00b65 0x17fab77c5b6d00b6 0x7f83ffc1fff00ff7 0xf7f83ffc1fff00ff

def z191 : W := mkw 0xbf72750f01818181 0x5bf72750f0181818 0x2e60600e23838382 0x42e60600e2383838

def z192 : W := mkw 0x0622a6574d9d8da0 0x40622a6574d9d8da 0xffe3ffffffff8ff7 0xfffe3ffffffff8ff

def z193 : W := mkw 0x46afaeb7cdadbd90 0x646afaeb7cdadbd9 0xee7fe63fef8fff8e 0xfee7fe63fef8fff8

def z194 : W := mkw 0x7dff88a0bb6b6002 0x17dff88a0bb6b600 0xffff9ff1fffff008 0xfffff9ff1fffff00

def z195 : W := mkw 0x000082524dbdbdb0 0x6000082524dbdbdb 0x000000003fffffff 0x2000000003ffffff

def z196 : W := mkw 0x408d8af0cc3c3c30 0x2408d8af0cc3c3c3 0x801f8031dc7c7c7d 0x2801f8031dc7c7c7

def z197 : W := mkw 0x000082527c3efef0 0xa000082527c3efef 0x000000003c7fffff 0x2000000003c7ffff

def z198 : W := mkw 0xbb50774a36d2cbe4 0x8bb50774a36d2cbe 0x7fe07fce3ff38ff7 0xf7fe07fce3ff38ff

def z199 : W := mkw 0xbf767d3f3006d6d1 0x9bf767d3f3006d6d 0xfe7c783e300fffff 0xefe7c783e300ffff

def z200 : W := mkw 0x0000004000303030 0x2000000400030303 0x0000000010707079 0x0000000001070707

def z201 : W := mkw 0x7ffffff0ffff7f76 0x37ffffff0ffff7f7 0xfffffff1ffffffff 0xffffffff1fffffff

def z202 : W := mkw 0xb4ffd83a392ff6d2 0x9b4ffd83a392ff6d 0xf07ff83e300fffff 0xef07ff83e300ffff

def z203 : W := mkw 0xff767dad80000001 0x1ff767dad8000000 0x6e607fffc0000000 0x46e607fffc000000

def z204 : W := mkw 0xfdff59ad80000001 0x1fdff59ad8000000 0x91ff99ffc0000000 0x091ff99ffc000000

def z205 : W := mkw 0x46aba6c5cdb92920 0x646aba6c5cdb9292 0x0f8387c1cff00000 0x10f8387c1cff0000

def z206 : W := mkw 0xfb047fedb6d00b65 0x0fb047fedb6d00b6 0x7f807ffffff00ff7 0xf7f807ffffff00ff

def z207 : W := mkw 0x0000020004000800 0x0000002000400080 0x400006000c000c04 0xb400006000c000c0

def z208 : W := mkw 0xb054582830025250 0x8b05458283002525 0x701c780030007fff 0xe701c780030007ff

def z209 : W := mkw 0x000082104c0c0c00 0x0000082104c0c0c0 0x000000000c0c0c04 0x2000000000c0c0c0

def z210 : W := mkw 0x408900c080302020 0x2408900c08030202 0x018001c000700000 0x0018001c00070000

def z211 : W := mkw 0x400408b0c0041410 0x2400408b0c004141 0x00000031c0000000 0x000000031c000000

def z212 : W := mkw 0xc4ff8afdcc3c3c31 0x3c4ff8afdcc3c3c3 0xd1ff9fffdc7c7c7d 0xbd1ff9fffdc7c7c7

def z213 : W := mkw 0x0dab80000b692002 0x10dab80000b69200 0x0f8380000ff00000 0x10f8380000ff0000

def z214 : W := mkw 0x8004583a000496d0 0x88004583a000496d 0x4000783e00000ff7 0x04000783e00000ff

def z215 : W := mkw 0x0422000500000000 0x0042200050000000 0x8063803fc0000000 0x08063803fc000000

def z216 : W := mkw 0x0200261744848d80 0x40200261744848d8 0x4000663fc0000f86 0x04000663fc0000f8

def z217 : W := mkw 0x04ab800009292000 0x004ab80000929200 0xbfff80003ffff008 0xfbfff80003ffff00

def z218 : W := mkw 0x3b00774036d00b64 0x03b00774036d00b6 0x2e0060003ff00ff7 0x62e0060003ff00ff

def z219 : W := mkw 0x3dfb000033434002 0x13dfb00003343400 0xbfff800023838000 0xdbfff80002383800

def z220 : W := mkw 0x3200760034800b40 0x03200760034800b4 0x7e007e003f800ff7 0xf7e007e003f800ff

def z221 : W := mkw 0xffff7dbfb006d6d1 0x9ffff7dbfb006d6d 0xfffffffff00fffff 0xffffffffff00ffff

def z222 : W := mkw 0x0622240500000000 0x0062224050000000 0xee63e63fc0000000 0xdee63e63fc000000

def z223 : W := mkw 0xffff7dadb2c00345 0x1ffff7dadb2c0034 0xffffffffe3800382 0xdffffffffe380038

def z224 : W := mkw 0x8676ae3f4d8fdd90 0xc8676ae3f4d8fdd9 0xee7fe63fef8fff8e 0xfee7fe63fef8fff8

def z225 : W := mkw 0xb054583a0006d490 0x8b054583a0006d49 0xf07c783e000ff008 0xcf07c783e000ff00

def z226 : W := mkw 0x3b50774036d24b64 0x03b50774036d24b6 0xfffc7fc03fffffff 0xffffc7fc03ffffff

def z227 : W := mkw 0x4fab258580000001 0x14fab25858000000 0x0f8387c1c0000000 0x10f8387c1c000000

def z228 : W := mkw 0x4fafaff5cc3c3c31 0x34fafaff5cc3c3c3 0xdf9f9ff1dc7c7c7d 0xbdf9f9ff1dc7c7c7

def z229 : W := mkw 0x3dfb80003b6b6002 0x13dfb80003b6b600 0x91ff8000107ff008 0x091ff8000107ff00

def z230 : W := mkw 0x0089000000202000 0x0008900000020200 0x119c000010707008 0x0119c00001070700

def z231 : W := mkw 0x3f22f7174d8d8d80 0x43f22f7174d8d8d8 0xffe3ffffef8f8f86 0xfffe3ffffef8f8f8

def z232 : W := mkw 0x0dab80003b6b6002 0x10dab80003b6b600 0x0f8380003ffff008 0x30f8380003ffff00

def z233 : W := mkw 0xffff7dadb3434003 0x1ffff7dadb343400 0xffffffffe3838000 0xdffffffffe383800

def z234 : W := mkw 0xfffffdbfc90d8481 0x5fffffdbfc90d848 0xffffffffc00f8000 0xdffffffffc00f800

def z235 : W := mkw 0xc6ff7dad80000001 0x1c6ff7dad8000000 0xc07fffffc0000000 0x0c07fffffc000000

def z236 : W := mkw 0x82047e3f44849fd0 0xc82047e3f44849fd 0x40007e3fc0000ff7 0x040007e3fc0000ff

def z237 : W := mkw 0xc6ffaebfcd8d8d81 0x5c6ffaebfcd8d8d8 0xee7fe63fef8f8f86 0xfee7fe63fef8f8f8

def z238 : W := mkw 0xc2047ffdc4141c31 0x2c2047ffdc4141c3 0x40007fffc0000c75 0x040007fffc0000c7

def z239 : W := mkw 0x3900514032500264 0x0390051403250026 0x118019c010700071 0x0118019c01070007

def z240 : W := mkw 0x000082104c0c0c00 0x0000082104c0c0c0 0xc0038631cc0c0c04 0xbc0038631cc0c0c0

def z241 : W := mkw 0xffff7dbf8006d491 0x9ffff7dbf8006d49 0xffffffffc00ff008 0xdffffffffc00ff00

def z242 : W := mkw 0xbb547f6836d00b64 0x0bb547f6836d00b6 0xfffc7ffe3ff00ff7 0xffffc7ffe3ff00ff

def z243 : W := mkw 0x408d08a080203010 0x2408d08a08020301 0x001c000000007008 0x0001c00000000700

def z244 : W := mkw 0x0b00274006d00924 0x00b00274006d0092 0x6f8067c02ff00f86 0xf6f8067c02ff00f8

def z245 : W := mkw 0x3d72000033434002 0x13d7200003343400 0x2e60000023838000 0x42e6000002383800

def z246 : W := mkw 0x8004583a3006d6d0 0x88004583a3006d6d 0x4000783e300fffff 0x24000783e300ffff

def z247 : W := mkw 0x0000001000041410 0x0000000100004141 0x00000000100c7c7d 0x200000000100c7c7

def z248 : W := mkw 0xffffffbfcd8d8d81 0x5ffffffbfcd8d8d8 0xffffffffef8f8f86 0xfffffffffef8f8f8

def z249 : W := mkw 0xf4ff58bfb006d6d1 0x9f4ff58bfb006d6d 0xf07ff83ff00fffff 0xef07ff83ff00ffff

def z250 : W := mkw 0xbb547f6836d25b74 0x8bb547f6836d25b7 0x7f9c7fc03ff07fff 0xf7f9c7fc03ff07ff

def z251 : W := mkw 0x3622f6177d8d8fc0 0x43622f6177d8d8fc 0xfe63fe3fff8f8ff7 0xffe63fe3fff8f8ff

def z252 : W := mkw 0x000000120006d490 0x8000000120006d49 0x00000000000ff008 0x000000000000ff00

def z253 : W := mkw 0x3b00774004100820 0x03b0077400410082 0x7f807fc01c700c75 0xf7f807fc01c700c7

def z254 : W := mkw 0x00048a704c3c3c30 0x200048a704c3c3c3 0xd01c18301c7c7c7d 0xad01c18301c7c7c7

def z255 : W := mkw 0x305000123006c480 0x0305000123006c48 0xf07c603e300fff8e 0xef07c603e300fff8

def z256 : W := mkw 0x0622a417498d8580 0x40622a417498d858 0xae63e03fe38f8382 0x4ae63e03fe38f838

def z257 : W := mkw 0xb676fe3f4d8d8d80 0x4b676fe3f4d8d8d8 0xfe7ffe3fef8f8f86 0xffe7ffe3fef8f8f8

def z258 : W := mkw 0x44af88b7c92db490 0x644af88b7c92db49 0x807f803fc00ff008 0x0807f803fc00ff00

def z259 : W := mkw 0x4fab258580000001 0x14fab25858000000 0xefe3e7ffc0000000 0xdefe3e7ffc000000

def z260 : W := mkw 0x4fab27c586d00925 0x14fab27c586d0092 0x0f8387c1cff00000 0x10f8387c1cff0000

def z261 : W := mkw 0x0dab000000000000 0x10dab00000000000 0x0f83800000000000 0x10f8380000000000

def z262 : W := mkw 0xb054582800000000 0x0b05458280000000 0xf07c783e00000000 0xcf07c783e0000000

def z263 : W := mkw 0x8054083a0006d490 0x88054083a0006d49 0xe07c603e200fff8e 0xee07c603e200fff8

def z264 : W := mkw 0x40898080c8282000 0x240898080c828200 0x00038001c0000000 0x000038001c000000

def z265 : W := mkw 0x0089000000000000 0x0008900000000000 0x919f800000000000 0x9919f80000000000

def z266 : W := mkw 0x3b00774036d00b64 0x03b00774036d00b6 0x1f801fc01ff00071 0x11f801fc01ff0007

def z267 : W := mkw 0x3b00774036d00b64 0x03b00774036d00b6 0x6e007fc023800ff7 0x46e007fc023800ff

def z268 : W := mkw 0x8054082800025010 0x8805408280002501 0x001c000000007008 0x0001c00000000700

def z269 : W := mkw 0x0422000000000000 0x0042200000000000 0xae63800000000000 0xdae6380000000000

def z270 : W := mkw 0x3dfb82403ffb6b66 0x13dfb82403ffb6b6 0xbfff80003fffffff 0xfbfff80003ffffff

def z271 : W := mkw 0xb054da3a7d8fdfd0 0xcb054da3a7d8fdfd 0xf07c783e3f8fffff 0xef07c783e3f8ffff

def z272 : W := mkw 0x30d98000382a6000 0x030d98000382a600 0xb1ff80003c7ff008 0xfb1ff80003c7ff00

def z273 : W := mkw 0xc2047dbf800496d1 0x8c2047dbf800496d 0x40007fffc0000ff7 0x040007fffc0000ff

def z274 : W := mkw 0xbffb750d00000001 0x1bffb750d0000000 0xbfffe00e00000000 0xdbfffe00e0000000

def z275 : W := mkw 0x0b00774006d00b64 0x00b00774006d00b6 0x4f807fc00ff00ff7 0x14f807fc00ff00ff

def z276 : W := mkw 0x3b00775236d48fe4 0x03b00775236d48fe 0xffe07ffe3fff8ff7 0xfffe07ffe3fff8ff

def z277 : W := mkw 0xc4ff08ad80000001 0x1c4ff08ad8000000 0xd1ff9fffc0000000 0x9d1ff9fffc000000

def z278 : W := mkw 0x3dfb8000092b6002 0x13dfb8000092b600 0xbfff8000000ff008 0xdbfff8000000ff00

def z279 : W := mkw 0x408d88b0c82c3410 0x2408d88b0c82c341 0xd19f9ff1c00c7008 0x9d19f9ff1c00c700

def z280 : W := mkw 0x3dfb80177b6fe482 0x53dfb80177b6fe48 0xbfff803ffffff008 0xfbfff803ffffff00

def z281 : W := mkw 0x82047f7a04949ff4 0x882047f7a04949ff 0x40007ffe00000ff7 0x040007ffe00000ff

def z282 : W := mkw 0x00048a304c0c1c10 0x000048a304c0c1c1 0xd01f9e31dc0c7c7d 0xbd01f9e31dc0c7c7

def z283 : W := mkw 0x408d8af0cc3c3c30 0x2408d8af0cc3c3c3 0xc01f9ff1c00c7c7d 0x0c01f9ff1c00c7c7

def z284 : W := mkw 0x0200261204848d80 0x00200261204848d8 0xee60663e2f8f8f86 0xfee60663e2f8f8f8

def z285 : W := mkw 0x0200774004900b64 0x00200774004900b6 0x51807fc01c700ff7 0xb51807fc01c700ff

def z286 : W := mkw 0x000080123b6ff6d2 0x8000080123b6ff6d 0x000000003fffffff 0x2000000003ffffff

def z287 : W := mkw 0x0089800008282000 0x0008980000828200 0x801f8000000c7008 0x0801f8000000c700

def z288 : W := mkw 0x4200258580000001 0x0420025858000000 0x000007c1c0000000 0x0000007c1c000000

def z289 : W := mkw 0xc626ffbfcd8d8d81 0x4c626ffbfcd8d8d8 0xee63ffffef8f8f86 0xfee63ffffef8f8f8

def z290 : W := mkw 0x0004083000041410 0x0000408300004141 0xd01c1830100c7c7d 0xad01c1830100c7c7

def z291 : W := mkw 0xbdfbd00a3b6be2c2 0x9bdfbd00a3b6be2c 0xbfffe00e3ffff38a 0xfbfffe00e3ffff38

def z292 : W := mkw 0x39d9000032626002 0x139d900003262600 0xb1fc0000307ff008 0xeb1fc0000307ff00

def z293 : W := mkw 0x0200261744848d80 0x40200261744848d8 0x6e00663fef800f86 0xf6e00663fef800f8

def z294 : W := mkw 0x3ffba6174d8d8d80 0x53ffba6174d8d8d8 0xffffe63fef8f8f86 0xfffffe63fef8f8f8

def z295 : W := mkw 0x3ffba6057feb6902 0x53ffba6057feb690 0xbfff8601fffff008 0xfbfff8601fffff00

def z296 : W := mkw 0x3b00770004800900 0x03b0077000480090 0x7f807fc02f800f86 0xf7f807fc02f800f8

def z297 : W := mkw 0xffff7dedb2500265 0x1ffff7dedb250026 0xffffffffd0700071 0xdffffffffd070007

def z298 : W := mkw 0x7b8d7fe0b6d00b64 0x07b8d7fe0b6d00b6 0xff9ffff1fff00ff7 0xfff9ffff1fff00ff

def z299 : W := mkw 0x0faba6054fe92902 0x50faba6054fe9290 0x0f838601cff00000 0x10f838601cff0000

def z300 : W := mkw 0x7b8d7fe0b6f03b74 0x27b8d7fe0b6f03b7 0x7f9c7fc03ff07fff 0xf7f9c7fc03ff07ff

def z301 : W := mkw 0x8054583a0006d6d0 0x88054583a0006d6d 0xc07c783e000fffff 0x0c07c783e000ffff

def z302 : W := mkw 0x0b00274006d00924 0x00b00274006d0092 0x0f8007c00ff00000 0x10f8007c00ff0000

def z303 : W := mkw 0x7b8dfff0cc3c3c30 0x27b8dfff0cc3c3c3 0xff9ffff1dc7c7c7d 0xfff9ffff1dc7c7c7

def z304 : W := mkw 0x3dfb000000000000 0x13dfb00000000000 0xbfff800000000000 0xdbfff80000000000

def z305 : W := mkw 0x0b00274006d00924 0x00b00274006d0092 0x5f801fc01ff00c75 0xb5f801fc01ff00c7

def z306 : W := mkw 0x408d8af0fefc3f74 0x2408d8af0fefc3f7 0xd19f9ff1fffc7fff 0xbd19f9ff1fffc7ff

def z307 : W := mkw 0x0000000032c00344 0x00000000032c0034 0x0000000023800382 0x0000000002380038

def z308 : W := mkw 0xfbdd7dad80000001 0x1fbdd7dad8000000 0x519c7fffc0000000 0x0519c7fffc000000

def z309 : W := mkw 0xbb50750a32c2c3c4 0x8bb50750a32c2c3c 0x2e60600e23838382 0x42e60600e2383838

def z310 : W := mkw 0x04228017490d8480 0x404228017490d848 0x8063803fc00f8000 0x08063803fc00f800

def z311 : W := mkw 0xbdffd8283b6b6002 0x1bdffd8283b6b600 0xfffff83e3ffff008 0xffffff83e3ffff00

def z312 : W := mkw 0x0200260004800900 0x0020026000480090 0x0e0006000f800000 0x10e0006000f80000

def z313 : W := mkw 0xb6767c3f3006d6d0 0x8b6767c3f3006d6d 0xfe7ffe3ff00fffff 0xffe7ffe3ff00ffff

def z314 : W := mkw 0x0622a6174d8d8d80 0x40622a6174d8d8d8 0x8e63863fcf8f8000 0x18e63863fcf8f800

def z315 : W := mkw 0xc4ff88bdc82c3411 0x3c4ff88bdc82c341 0x807f803fc00c7008 0x0807f803fc00c700

def z316 : W := mkw 0xffff7dad80000001 0x1ffff7dad8000000 0x3ffc79ce00000000 0x43ffc79ce0000000

def z317 : W := mkw 0x00040a7004141c30 0x000040a7004141c3 0xd19c1ff01c7c7c7d 0xbd19c1ff01c7c7c7

def z318 : W := mkw 0x00d9000000226002 0x100d900000022600 0x001c000000007008 0x0001c00000000700

def z319 : W := mkw 0x3b00775236d6dff4 0x83b00775236d6dff 0x7f807fc03fffffff 0xf7f807fc03ffffff

def z320 : W := mkw 0x04fb8017492fe482 0x504fb8017492fe48 0x807f803fc00ff008 0x0807f803fc00ff00

def z321 : W := mkw 0x8476883f490fd490 0xc8476883f490fd49 0x807f803fc00ff008 0x0807f803fc00ff00

def z322 : W := mkw 0x0622a6054d890900 0x40622a6054d89090 0xee63e63fcf800000 0xdee63e63fcf80000

def z323 : W := mkw 0x408d8af2cdbdbdb0 0x6408d8af2cdbdbdb 0xd19f9ff1ffffffff 0xbd19f9ff1fffffff

def z324 : W := mkw 0xffffffffcdbdbdb1 0x7ffffffffcdbdbdb 0xffffffffffffffff 0xffffffffffffffff

def z325 : W := mkw 0x0200274004900924 0x0020027400490092 0x000007c000000000 0x0000007c00000000

def z326 : W := mkw 0x04fb8000092b6002 0x104fb8000092b600 0x91ff80001c7ff008 0xb91ff80001c7ff00

def z327 : W := mkw 0x3dfb000032400000 0x13dfb00003240000 0xbfff80003ff00000 0xfbfff80003ff0000

def z328 : W := mkw 0xb050500800000000 0x0b05050080000000 0x2060600e00000000 0x42060600e0000000

def z329 : W := mkw 0x000082404c382820 0x2000082404c38282 0x000000000c700000 0x0000000000c70000

def z330 : W := mkw 0x0622a6174d8d8d80 0x40622a6174d8d8d8 0x0e038601ef8f8f86 0x30e038601ef8f8f8

def z331 : W := mkw 0x0200240500000000 0x0020024050000000 0x4000663fc0000000 0x04000663fc000000

def z332 : W := mkw 0x00008010480c0400 0x000008010480c040 0x80038031c00c0000 0x080038031c00c000

def z333 : W := mkw 0x0000000000000000 0x0000000000000000 0xc0038631c0000000 0x9c0038631c000000

def z334 : W := mkw 0x0004083200049490 0x0000408320004949 0xf07c783e300fffff 0xef07c783e300ffff

def z335 : W := mkw 0xbf767d2d00000001 0x1bf767d2d0000000 0xfe7c783e00000000 0xcfe7c783e0000000

def z336 : W := mkw 0x0200a6174c8c8d80 0x40200a6174c8c8d8 0xc003e63fcc0c0f86 0xbc003e63fcc0c0f8

def z337 : W := mkw 0x000082124c0c8c80 0x0000082124c0c8c8 0xe063e63fec0f8f86 0xfe063e63fec0f8f8

def z338 : W := mkw 0x46afaef5cdbd3d30 0x646afaef5cdbd3d3 0xdf9f9ff1dffc7c7d 0xbdf9f9ff1dffc7c7

def z339 : W := mkw 0x0000000030025250 0x8000000003002525 0x0000000010007079 0x0000000001000707

def z340 : W := mkw 0x3ffbf5003b6b6002 0x13ffbf5003b6b600 0xffffffc03ffff008 0xfffffffc03ffff00

def z341 : W := mkw 0x4089008080000000 0x0408900808000000 0x018387c1c0000000 0x1018387c1c000000

def z342 : W := mkw 0x04fb8000092b6002 0x104fb8000092b600 0xae7f80002f8ff008 0xfae7f80002f8ff00

def z343 : W := mkw 0xfdff59a880000001 0x1fdff59a88000000 0xbfff99c000000000 0xdbfff99c00000000

def z344 : W := mkw 0xb054583830065650 0x8b05458383006565 0xd01c1830100c7c7d 0xad01c1830100c7c7

def z345 : W := mkw 0x3f22f7457fd90b64 0x43f22f7457fd90b6 0x7f83ffc1fff00ff7 0xf7f83ffc1fff00ff

def z346 : W := mkw 0xb954583a3246d6d0 0x8b954583a3246d6d 0xfffc783e3fffffff 0xffffc783e3ffffff

def z347 : W := mkw 0x00008010482c3410 0x200008010482c341 0x00000000000c7008 0x000000000000c700

def z348 : W := mkw 0xfffffffdcc3c3c31 0x3fffffffdcc3c3c3 0xffffffffdc7c7c7d 0xfffffffffdc7c7c7

def z349 : W := mkw 0xb050500a3002c2c0 0x8b050500a3002c2c 0xb07c600e300ff38a 0xeb07c600e300ff38

def z350 : W := mkw 0xfffffdbfbb6ff6d3 0x9fffffdbfbb6ff6d 0xffffffffffffffff 0xffffffffffffffff

def z351 : W := mkw 0x0626ae374d8d9d90 0x40626ae374d8d9d9 0xfe7ffe3fff8fffff 0xffe7ffe3fff8ffff

def z352 : W := mkw 0x8054083a0006d490 0x88054083a0006d49 0xd07c183e100ffc7d 0xad07c183e100ffc7

def z353 : W := mkw 0x0622260504800900 0x0062226050480090 0xee63e63fef800f86 0xfee63e63fef800f8

def z354 : W := mkw 0xc08ddafacc3cbef0 0xac08ddafacc3cbef 0xd19fffffdc7c7fff 0xbd19fffffdc7c7ff

def z355 : W := mkw 0x000082004d890900 0x4000082004d89090 0x000000000f800000 0x0000000000f80000

def z356 : W := mkw 0x46afaeb7cd8d8d80 0x446afaeb7cd8d8d8 0xffffffffef8f8f86 0xfffffffffef8f8f8

def z357 : W := mkw 0x7faffff7fffdbff4 0x67faffff7fffdbff 0xffffffffffffffff 0xffffffffffffffff

def z358 : W := mkw 0x0f22a7454fd90924 0x40f22a7454fd9092 0x0f8387c1cff00000 0x10f8387c1cff0000

def z359 : W := mkw 0x0000000032626002 0x0000000003262600 0x0000000010707008 0x0000000001070700

def z360 : W := mkw 0xb054582a3002d2d0 0x8b054582a3002d2d 0x307c780e3003f3fb 0x4307c780e3003f3f

def z361 : W := mkw 0xffff7dad80000001 0x1ffff7dad8000000 0xae7fe03fc0000000 0x4ae7fe03fc000000

def z362 : W := mkw 0xcfaf7dad80000001 0x1cfaf7dad8000000 0x4f83ffffc0000000 0x14f83ffffc000000

def z363 : W := mkw 0x0622a40509090000 0x00622a4050909000 0xee63e63fef8f8000 0xfee63e63fef8f800

def z364 : W := mkw 0x3b00260036c00900 0x03b00260036c0090 0x7f8066003ff00f86 0xf7f8066003ff00f8

def z365 : W := mkw 0x0004083000041410 0x0000408300004141 0x4000183000000c75 0x04000183000000c7

def z366 : W := mkw 0x0dfb80000b6b6002 0x10dfb80000b6b600 0x8fff80000ffff008 0x18fff80000ffff00

def z367 : W := mkw 0xc0dd8afacc3efcb0 0xac0dd8afacc3efcb 0xd1ff9fffdc7ffc7d 0xbd1ff9fffdc7ffc7

def z368 : W := mkw 0x70dd8af0fc3e7c30 0x270dd8af0fc3e7c3 0xf1ff9ff1fc7ffc7d 0xff1ff9ff1fc7ffc7

def z369 : W := mkw 0xffff7dadb0025251 0x9ffff7dadb002525 0xffffffffd0007079 0xdffffffffd000707

def z370 : W := mkw 0x7dff88b0fb6f7412 0x37dff88b0fb6f741 0xbfff8031fffff008 0xfbfff8031fffff00

def z371 : W := mkw 0x3b00750030000240 0x03b0075003000024 0x7f807fc030000ff7 0xf7f807fc030000ff

def z372 : W := mkw 0x3dfb80123b6ff6d2 0x93dfb80123b6ff6d 0xbfff80003fffffff 0xfbfff80003ffffff

def z373 : W := mkw 0x3b00774036d00b64 0x03b00774036d00b6 0x51807fc010700ff7 0x051807fc010700ff

def z374 : W := mkw 0x0004082000001010 0x0000408200000101 0x101c180010007079 0x0101c18001000707

def z375 : W := mkw 0x042282174d0d8c80 0x4042282174d0d8c8 0xc063863fcc0f8c04 0xbc063863fcc0f8c0

def z376 : W := mkw 0x000082004c080800 0x0000082004c08080 0x00038601cc000000 0x100038601cc00000

def z377 : W := mkw 0x06fba6174dafed82 0x506fba6174dafed8 0xee7fe63fef8fff8e 0xfee7fe63fef8fff8

def z378 : W := mkw 0x008980003b6b6002 0x0008980003b6b600 0x919f80003ffff008 0xb919f80003ffff00

def z379 : W := mkw 0xf0dd58e8b0327270 0xaf0dd58e8b032727 0x119c19c010707079 0x0119c19c01070707

def z380 : W := mkw 0x7b89f7c0fef82b64 0x27b89f7c0fef82b6 0x7f83ffc1fff00ff7 0xf7f83ffc1fff00ff

def z381 : W := mkw 0x408d08a080000000 0x0408d08a08000000 0x801f8031c0000000 0x0801f8031c000000

def z382 : W := mkw 0x0b00250000000000 0x00b0025000000000 0x0f8007c000000000 0x10f8007c00000000

def z383 : W := mkw 0x0200774036d00b64 0x00200774036d00b6 0x40007fc03ff00ff7 0x240007fc03ff00ff

def z384 : W := mkw 0x0000020004800900 0x0000002000480090 0x000000002f800f86 0x2000000002f800f8

def z385 : W := mkw 0x3900514032500264 0x0390051403250026 0x3f8019c03ff00071 0xf3f8019c03ff0007

def z386 : W := mkw 0x408d08f080343430 0x2408d08f08034343 0xd19c19f0107c7c7d 0xad19c19f0107c7c7

def z387 : W := mkw 0x042280003b6b6002 0x0042280003b6b600 0xae6380003ffff008 0xfae6380003ffff00

def z388 : W := mkw 0xf4ff58ad80000001 0x1f4ff58ad8000000 0xf07ff83fc0000000 0xcf07ff83fc000000

def z389 : W := mkw 0xb9dd582832627252 0x9b9dd58283262725 0x119c180010707079 0x0119c18001070707

def z390 : W := mkw 0x0622a6177fefed82 0x40622a6177fefed8 0xee63e63fffffff8e 0xfee63e63fffffff8

def z391 : W := mkw 0x44af8af7cd3dbcb0 0x644af8af7cd3dbcb 0xd1ff9fffdc7ffc7d 0xbd1ff9fffdc7ffc7

def z392 : W := mkw 0x8200750d00000001 0x08200750d0000000 0x0000600e00000000 0x00000600e0000000

def z393 : W := mkw 0x30005012300486c0 0x030005012300486c 0xf060783e300f8ff7 0xef060783e300f8ff

def z394 : W := mkw 0xf9dd59bab006d6d1 0x9f9dd59bab006d6d 0xf1fc79fe300fffff 0xef1fc79fe300ffff

def z395 : W := mkw 0xffff7dadb0024001 0x1ffff7dadb002400 0xfffffffff00ff008 0xffffffffff00ff00

def z396 : W := mkw 0x0622261744848d80 0x40622261744848d8 0xee63e63fc0000f86 0xdee63e63fc0000f8

def z397 : W := mkw 0x3b00774004900b64 0x03b00774004900b6 0x7f807fc000000ff7 0xd7f807fc000000ff

def z398 : W := mkw 0x0000800009090000 0x0000080000909000 0x000000002f8f8000 0x2000000002f8f800

def z399 : W := mkw 0x44ff8af0cd3f7c32 0x344ff8af0cd3f7c3 0xd1ff9ff1dc7ffc7d 0xbd1ff9ff1dc7ffc7

def z400 : W := mkw 0x0000025044141c30 0x20000025044141c3 0x0000000000000c75 0x00000000000000c7

def z401 : W := mkw 0xfffffdad8b692003 0x1fffffdad8b69200 0xffffffffcff00000 0xdffffffffcff0000

def z402 : W := mkw 0xffffffbffd8fdfd1 0xdffffffbffd8fdfd 0xffffffffff8fffff 0xfffffffffff8ffff

def z403 : W := mkw 0xb054583a000496d0 0x8b054583a000496d 0xf07c783e00000ff7 0xcf07c783e00000ff

def z404 : W := mkw 0x0200240000000000 0x0020024000000000 0x6e00660000000000 0xd6e0066000000000

def z405 : W := mkw 0x3d72000000000000 0x13d7200000000000 0x2e60000000000000 0x42e6000000000000

def z406 : W := mkw 0x0622a417490d8480 0x40622a417490d848 0xee63e63fc00f8000 0xdee63e63fc00f800

def z407 : W := mkw 0x3950000032424002 0x1395000003242400 0x0000000000000000 0x0000000000000000

def z408 : W := mkw 0x3dfb800008282000 0x13dfb80000828200 0xbfff80001c7c7008 0xfbfff80001c7c700

def z409 : W := mkw 0x3ffb750000000000 0x13ffb75000000000 0xffffffc000000000 0xdffffffc00000000

def z410 : W := mkw 0xb054583a3006d6d0 0x8b054583a3006d6d 0xa07c603e200ff38a 0x4a07c603e200ff38

def z411 : W := mkw 0x0622241701858580 0x4062224170185858 0xee60603e238f8f86 0xeee60603e238f8f8

def z412 : W := mkw 0x3000500000000000 0x0300050000000000 0x7000780000000000 0xc700078000000000

def z413 : W := mkw 0x3d7280003b6b6002 0x13d7280003b6b600 0x2e6000003ffff008 0x62e6000003ffff00

def z414 : W := mkw 0xbf72f71f4d8d8d81 0x5bf72f71f4d8d8d8 0xee63e63fef8f8f86 0xfee63e63fef8f8f8

def z415 : W := mkw 0x0000000032400000 0x0000000003240000 0x000000003ff00000 0x2000000003ff0000

def z416 : W := mkw 0xfdff08ad80000001 0x1fdff08ad8000000 0xbfff803fc0000000 0xdbfff803fc000000

def z417 : W := mkw 0x0000024004100820 0x0000002400410082 0x018007c00c700000 0x1018007c00c70000

def z418 : W := mkw 0x798d59e0b2703274 0x2798d59e0b270327 0x119c19c010707079 0x0119c19c01070707

def z419 : W := mkw 0x3000500030000240 0x0300050003000024 0x2000600020000382 0x4200060002000038

def z420 : W := mkw 0xffff7daf81818181 0x5ffff7daf8181818 0xffffffffe3838382 0xdffffffffe383838

def z421 : W := mkw 0xfffffffdff7f7c33 0x3fffffffdff7f7c3 0xfffffffffffffc7d 0xffffffffffffffc7

def z422 : W := mkw 0xb954597a3256d6f4 0x8b954597a3256d6f 0xf1fc79fe307fffff 0xef1fc79fe307ffff

def z423 : W := mkw 0x3f22f7403fd90b64 0x03f22f7403fd90b6 0xffe3ffc03fff8ff7 0xfffe3ffc03fff8ff

def z424 : W := mkw 0x0000021244848d80 0x40000021244848d8 0x0000000000000f86 0x00000000000000f8

def z425 : W := mkw 0x7dfb82c0ff7b6822 0x37dfb82c0ff7b682 0xbfff87c1fffff008 0xfbfff87c1fffff00

def z426 : W := mkw 0x408d8af0ff7f7c32 0x2408d8af0ff7f7c3 0xd19f9ff1fffffc7d 0xbd19f9ff1fffffc7

def z427 : W := mkw 0xffffffbfffefed83 0x5ffffffbfffefed8 0xffffffffffffff8e 0xfffffffffffffff8

def z428 : W := mkw 0xb054583a00048480 0x0b054583a0004848 0xf07c783e200f8f86 0xef07c783e200f8f8

def z429 : W := mkw 0x00008012490d8480 0x400008012490d848 0x00000000000f8000 0x000000000000f800

def z430 : W := mkw 0x428daef7ccbcbdb0 0x6428daef7ccbcbdb 0xd19fffffdc7c7fff 0xbd19fffffdc7c7ff

def z431 : W := mkw 0x0622240500000000 0x0062224050000000 0x2e60600e00000000 0x42e60600e0000000

def z432 : W := mkw 0xf9dddbf8cc3c3c31 0x3f9dddbf8cc3c3c3 0xd19f9ff1dc7c7c7d 0xbd19f9ff1dc7c7c7

def z433 : W := mkw 0x0200240700808180 0x4020024070080818 0x0000600e00000382 0x00000600e0000038

def z434 : W := mkw 0x0000000200008080 0x0000000020000808 0x2060600e20038382 0x42060600e2003838

def z435 : W := mkw 0xffff7dbf800496d1 0x9ffff7dbf800496d 0xffffffffc0000ff7 0xdffffffffc0000ff

def z436 : W := mkw 0xf2547dbfb006d6d1 0x8f2547dbfb006d6d 0xf07c7ffff00fffff 0xef07c7ffff00ffff

def z437 : W := mkw 0x3ffbf7577fffefe6 0x53ffbf7577fffefe 0xffffffffffffffff 0xffffffffffffffff

def z438 : W := mkw 0xb054582800000000 0x0b05458280000000 0x101c180000000000 0x0101c18000000000

def z439 : W := mkw 0xffffffadcd890901 0x5ffffffadcd89090 0xffffffffcf800000 0xdffffffffcf80000

def z440 : W := mkw 0x0000500000000240 0x0000050000000024 0x4000780000000ff7 0x04000780000000ff

def z441 : W := mkw 0x3dfb82403f7b6822 0x13dfb82403f7b682 0xffff9fc03ffffc7d 0xfffff9fc03ffffc7

def z442 : W := mkw 0x408d88b0c82c3410 0x2408d88b0c82c341 0xd01f9831d00c7c7d 0xad01f9831d00c7c7

def z443 : W := mkw 0x3b00f7527fdd8fe4 0x43b00f7527fdd8fe 0x7f807fc03fff8ff7 0xf7f807fc03fff8ff

def z444 : W := mkw 0x4b89a7c0cef82924 0x24b89a7c0cef8292 0x0f8387c1cff00000 0x10f8387c1cff0000

def z445 : W := mkw 0x0000024006d00924 0x00000024006d0092 0x000000000ff00000 0x0000000000ff0000

def z446 : W := mkw 0xbdff583a3006d6d0 0x9bdff583a3006d6d 0xfffff83e300fffff 0xffffff83e300ffff

def z447 : W := mkw 0x34728000390b4000 0x034728000390b400 0xbe7f80003f8ff008 0xfbe7f80003f8ff00

def z448 : W := mkw 0x3000000030000000 0x0300000003000000 0x3000000030000000 0xe300000003000000

def z449 : W := mkw 0x0989000002602002 0x1098900000260200 0x0180000000700000 0x0018000000070000

def z450 : W := mkw 0xfffffffdfefc3f75 0x3fffffffdfefc3f7 0xfffffffffffc7fff 0xffffffffffffc7ff

def z451 : W := mkw 0x8000500a000082c0 0x88000500a000082c 0x0000600e00000382 0x00000600e0000038

def z452 : W := mkw 0x042282124d8d8d80 0x4042282124d8d8d8 0xae6380002f8f8f86 0xfae6380002f8f8f8

def z453 : W := mkw 0xbd72500a3343c2c2 0x9bd72500a3343c2c 0x2e60600e23838382 0x42e60600e2383838

def z454 : W := mkw 0x0050000000024000 0x0005000000002400 0x807c0000000ff008 0x0807c0000000ff00

def z455 : W := mkw 0x3f72a6177fcfcd82 0x53f72a6177fcfcd8 0xee63e63fef8f8f86 0xfee63e63fef8f8f8

def z456 : W := mkw 0x7dff08a080000000 0x17dff08a08000000 0xffff9ff1c0000000 0xdffff9ff1c000000

def z457 : W := mkw 0x0622a40709898180 0x40622a4070989818 0xae63e00e2f8f8382 0xfae63e00e2f8f838

def z458 : W := mkw 0x3b00f7507edc0f64 0x03b00f7507edc0f6 0xff83fff1fffc0ff7 0xfff83fff1fffc0ff

def z459 : W := mkw 0x3f22774737d18be4 0x43f22774737d18be 0x7fe07fce3ff38ff7 0xf7fe07fce3ff38ff

def z460 : W := mkw 0xf9dd59a8b2626003 0x1f9dd59a8b262600 0x119c19c010707008 0x0119c19c01070700

def z461 : W := mkw 0x408d8ae0cc382820 0x2408d8ae0cc38282 0xd19f9ff1cc700000 0x9d19f9ff1cc70000

def z462 : W := mkw 0x0422000701018080 0x4042200070101808 0x0060000e00038000 0x00060000e0003800

def z463 : W := mkw 0xb476d83a390fd6d0 0x8b476d83a390fd6d 0xfe7ff83e3f8fffff 0xffe7ff83e3f8ffff

def z464 : W := mkw 0x3dfbd0003b6b6242 0x13dfbd0003b6b624 0xfffff8003fffffff 0xffffff8003ffffff

def z465 : W := mkw 0x0000000000000000 0x0000000000000000 0x6000600020000f86 0xe6000600020000f8

def z466 : W := mkw 0xb476d83f790fd6d0 0xcb476d83f790fd6d 0xf07ff83ff00fffff 0xef07ff83ff00ffff

def z467 : W := mkw 0xfbddfffafefefff4 0xafbddfffafefefff 0xffffffffffffffff 0xffffffffffffffff

def z468 : W := mkw 0x3d72000033434002 0x13d7200003343400 0x3fe000003ff38000 0xf3fe000003ff3800

def z469 : W := mkw 0xb054582a3002c2c0 0x8b054582a3002c2c 0xf07c783e20038382 0xcf07c783e2003838

def z470 : W := mkw 0x04228017490d8480 0x404228017490d848 0xe063e03fe00f8f86 0xee063e03fe00f8f8

def z471 : W := mkw 0xbf76ff7f7fdfdff4 0xcbf76ff7f7fdfdff 0xffffffffffffffff 0xffffffffffffffff

def z472 : W := mkw 0x0000000000000000 0x0000000000000000 0x5000180010000c75 0xa5000180010000c7

def z473 : W := mkw 0x0b00274036d00b64 0x00b00274036d00b6 0x0f8007c03ff00ff7 0x30f8007c03ff00ff

def z474 : W := mkw 0x3900510032400244 0x0390051003240024 0x0000000000000000 0x0000000000000000

def z475 : W := mkw 0xf9dd59e8b2500265 0x1f9dd59e8b250026 0x119c19c010700071 0x0119c19c01070007

def z476 : W := mkw 0x0622a6174d8d8d80 0x40622a6174d8d8d8 0x4e03e63fcf800f86 0x14e03e63fcf800f8

def z477 : W := mkw 0x3d2280003b490000 0x03d2280003b49000 0xbfe380003fff8000 0xfbfe380003fff800

def z478 : W := mkw 0x0004082000000000 0x0000408200000000 0xd01c183000000000 0x8d01c18300000000

def z479 : W := mkw 0x0000000000000000 0x0000000000000000 0xa0600000200f8000 0xea0600000200f800

def z480 : W := mkw 0x408d8af0cc3c3c30 0x2408d8af0cc3c3c3 0x119c19c01c7c7c7d 0x2119c19c01c7c7c7

def z481 : W := mkw 0x408d8ab0cc0c0c00 0x0408d8ab0cc0c0c0 0xd19f9ff1cc0c0c04 0xbd19f9ff1cc0c0c0

def z482 : W := mkw 0x04fb000000000000 0x104fb00000000000 0x807f800000000000 0x0807f80000000000

def z483 : W := mkw 0xffffffffffdd8fe5 0x5ffffffffffdd8fe 0xffffffffffff8ff7 0xfffffffffffff8ff

def z484 : W := mkw 0x408d8af2fc3efef0 0xa408d8af2fc3efef 0xd19f9ff1fc7fffff 0xbd19f9ff1fc7ffff

def z485 : W := mkw 0xc0dd88bac82ef490 0xac0dd88bac82ef49 0x807f803fc00ff008 0x0807f803fc00ff00

def z486 : W := mkw 0x39d980003a6a6002 0x139d980003a6a600 0x919f80001c7c7008 0xb919f80001c7c700

def z487 : W := mkw 0x0200a6104c8c0d00 0x00200a6104c8c0d0 0xee03e631ef8c0f86 0xfee03e631ef8c0f8

def z488 : W := mkw 0x408982d0cc3c2c20 0x2408982d0cc3c2c2 0xc18387f1cc7c0c04 0xbc18387f1cc7c0c0

def z489 : W := mkw 0x3dfb800009090000 0x13dfb80000909000 0xbfff80002f8f8000 0xfbfff80002f8f800

def z490 : W := mkw 0x0000021044040c00 0x00000021044040c0 0x40000631c0000c04 0x040000631c0000c0

def z491 : W := mkw 0x7dff88e0bb7b7032 0x37dff88e0bb7b703 0xbfff99c03ffff079 0xfbfff99c03ffff07

def z492 : W := mkw 0x3f22774536d00b64 0x03f22774536d00b6 0xffe3fffffff00ff7 0xfffe3fffffff00ff

def z493 : W := mkw 0xffff7ffdc4141c31 0x3ffff7ffdc4141c3 0xffffffffc0000c75 0xdffffffffc0000c7

def z494 : W := mkw 0x408d88e088383030 0x2408d88e08838303 0x919f99c01c7c7079 0xb919f99c01c7c707

def z495 : W := mkw 0x3000524036d00b64 0x03000524036d00b6 0x700078003ff00ff7 0xe700078003ff00ff

def z496 : W := mkw 0xb054583a3006d6d0 0x8b054583a3006d6d 0x907c183e100ff079 0x0907c183e100ff07

def z497 : W := mkw 0x79dd8af0fe7e7c32 0x379dd8af0fe7e7c3 0xd19f9ff1dc7c7c7d 0xbd19f9ff1dc7c7c7

def z498 : W := mkw 0x3dff88303b6f7412 0x13dff88303b6f741 0xffff98303ffffc7d 0xfffff98303ffffc7

def z499 : W := mkw 0x0900014002500024 0x0090001400250002 0x018001c000700000 0x0018001c00070000

def z500 : W := mkw 0xf9dd59a880000001 0x1f9dd59a88000000 0xd19f9ff1c0000000 0x9d19f9ff1c000000

def z501 : W := mkw 0x00008000092b6002 0x000008000092b600 0x00000000000ff008 0x000000000000ff00

def z502 : W := mkw 0xb054583800041410 0x0b05458380004141 0xf07c783e100c7c7d 0xef07c783e100c7c7

def z503 : W := mkw 0x3050000030024000 0x0305000003002400 0x101c000010007008 0x0101c00001000700

def z504 : W := mkw 0xffff7fbfc4848d81 0x5ffff7fbfc4848d8 0xffffffffc0000f86 0xdffffffffc0000f8

def z505 : W := mkw 0x000082507f7f7c32 0x2000082507f7f7c3 0x000000003ffffc7d 0x2000000003ffffc7

def z506 : W := mkw 0x4faf2da580000001 0x14faf2da58000000 0xdf9f9ff1c0000000 0x9df9f9ff1c000000

def z507 : W := mkw 0x400408e080101030 0x2400408e08010103 0x000019c000000071 0x0000019c00000007

def z508 : W := mkw 0x3f72774037d34b66 0x13f72774037d34b6 0x7fe07fc03ff38ff7 0xf7fe07fc03ff38ff

def z509 : W := mkw 0xf0545afaf416def0 0xaf0545afaf416def 0xf07c7ffff00fffff 0xef07c7ffff00ffff

def z510 : W := mkw 0x46afaef5cc3c3c30 0x246afaef5cc3c3c3 0xffffffffdc7c7c7d 0xfffffffffdc7c7c7

def z511 : W := mkw 0x4dab82c0cf792822 0x34dab82c0cf79282 0x0f8387c1cff00000 0x10f8387c1cff0000

def z512 : W := mkw 0xc0045afac4149ef0 0xac0045afac4149ef 0x40007fffc0000ff7 0x040007fffc0000ff

def z513 : W := mkw 0xb054da7a7c3efef0 0xab054da7a7c3efef 0xf07c783e3c7fffff 0xef07c783e3c7ffff

def z514 : W := mkw 0x408d8ab0cc2c3c10 0x2408d8ab0cc2c3c1 0xc01f8631cc0c7c0c 0xbc01f8631cc0c7c0

def z515 : W := mkw 0x042282104d0d0c00 0x0042282104d0d0c0 0xee638631ef8f8c04 0xfee638631ef8f8c0

def z516 : W := mkw 0x0200a6174d8d8d80 0x40200a6174d8d8d8 0x4000663fef8f8f86 0x24000663fef8f8f8

def z517 : W := mkw 0x0622a6154d8d0d00 0x40622a6154d8d0d0 0xce038631cf8c0c04 0xbce038631cf8c0c0

def z518 : W := mkw 0x000082124d8d8d80 0x4000082124d8d8d8 0xc0038631ef8f8f86 0xbc0038631ef8f8f8

def z519 : W := mkw 0xb672740f3183c3c0 0xcb672740f3183c3c 0x2e60600e23838382 0x42e60600e2383838

def z520 : W := mkw 0x000082127d8fdfd0 0xc000082127d8fdfd 0x000000003f8fffff 0x2000000003f8ffff

def z521 : W := mkw 0x408d08b080041410 0x0408d08b08004141 0xd19f9ff1d00c7c7d 0xbd19f9ff1d00c7c7

def z522 : W := mkw 0x40040af0c4141c30 0x240040af0c4141c3 0x51801ff1dc700c75 0xb51801ff1dc700c7

def z523 : W := mkw 0x04ab800009292002 0x104ab80000929200 0x0003800000000000 0x0000380000000000

def z524 : W := mkw 0xb050501a3006d6d0 0x8b050501a3006d6d 0x2060600e300fffff 0x62060600e300ffff

def z525 : W := mkw 0x008982400c382820 0x0008982400c38282 0xd19f9fc01c7c7c7d 0xbd19f9fc01c7c7c7

def z526 : W := mkw 0xbf72750f3002c2c1 0x9bf72750f3002c2c 0x2e60600e20038382 0x42e60600e2003838

def z527 : W := mkw 0x000082127fefed82 0x4000082127fefed8 0x000000003fffff8e 0x2000000003fffff8

def z528 : W := mkw 0xfffffdad89090001 0x1fffffdad8909000 0xffffffffef8f8000 0xfffffffffef8f800

def z529 : W := mkw 0xb0545a7a36d6dff4 0x8b0545a7a36d6dff 0xf07c783e3fffffff 0xef07c783e3ffffff

def z530 : W := mkw 0x3000524034100a60 0x03000524034100a6 0x71807fc03c700ff7 0xf71807fc03c700ff

def z531 : W := mkw 0xb054582830025250 0x8b05458283002525 0xf07c783e10007079 0xcf07c783e1000707

def z532 : W := mkw 0xfbdd7fe8b6d00b65 0x1fbdd7fe8b6d00b6 0x7f9c7fc03ff00ff7 0xf7f9c7fc03ff00ff

def z533 : W := mkw 0x0dab80000b692002 0x10dab80000b69200 0xafe380002fff8000 0xfafe380002fff800

def z534 : W := mkw 0x7ffba585bb6b6003 0x17ffba585bb6b600 0xbfff87c1fffff008 0xfbfff87c1fffff00

def z535 : W := mkw 0x8054083a3006d6d0 0x88054083a3006d6d 0x807c003e300fffff 0x2807c003e300ffff

def z536 : W := mkw 0x44af8af0cd3d3c30 0x244af8af0cd3d3c3 0xffff9ff1fffffc7d 0xfffff9ff1fffffc7

def z537 : W := mkw 0x042282174d8d8d80 0x4042282174d8d8d8 0x8063803fef8f8f86 0x28063803fef8f8f8

def z538 : W := mkw 0x3d72000033434002 0x13d7200003343400 0xbe7c0000338ff008 0xebe7c0000338ff00

def z539 : W := mkw 0x3dfb80000b692002 0x13dfb80000b69200 0xbfff80000ff00000 0xdbfff80000ff0000

def z540 : W := mkw 0x408d0ae084303830 0x2408d0ae08430383 0x519c1fc01c707c7d 0xb519c1fc01c707c7

def z541 : W := mkw 0x0000024036d00b64 0x00000024036d00b6 0x51801fc03ff00ff7 0xb51801fc03ff00ff

def z542 : W := mkw 0x0000000030000240 0x0000000003000024 0x0000000030000ff7 0x20000000030000ff

def z543 : W := mkw 0x3054083030065410 0x0305408303006541 0xf07c1830300ffc7d 0xef07c1830300ffc7

def z544 : W := mkw 0xc0dd08a880000001 0x1c0dd08a88000000 0x001c000000000000 0x0001c00000000000

def z545 : W := mkw 0xb054da3a7c0eded0 0x8b054da3a7c0eded 0xf07ffe3ffc0fffff 0xff07ffe3ffc0ffff

def z546 : W := mkw 0xb0545a7a3416def0 0x8b0545a7a3416def 0xf1fc7ffe3c7fffff 0xff1fc7ffe3c7ffff

def z547 : W := mkw 0x3b00750032c00344 0x03b00750032c0034 0x3f8060003ff00382 0xf3f8060003ff0038

def z548 : W := mkw 0xc4ff08bf8006d491 0x9c4ff08bf8006d49 0x807f803fc00ff008 0x0807f803fc00ff00

def z549 : W := mkw 0x3b047f7036d41f74 0x03b047f7036d41f7 0xff9c7ff03ffc7fff 0xfff9c7ff03ffc7ff

def z550 : W := mkw 0x0000000033434002 0x0000000003343400 0x0000000023838000 0x0000000002383800

def z551 : W := mkw 0xb054582830024000 0x0b05458283002400 0xf07c783e300ff008 0xef07c783e300ff00

def z552 : W := mkw 0x0200240000800100 0x0020024000080010 0x2e00600023800382 0x42e0060002380038

def z553 : W := mkw 0xb054582830025250 0x8b05458283002525 0xb07c1800300ff079 0xeb07c1800300ff07

def z554 : W := mkw 0x42047ff0c4941f74 0x242047ff0c4941f7 0x40007ff1c0000ff7 0x040007ff1c0000ff

def z555 : W := mkw 0x0200a6124d8d8d80 0x40200a6124d8d8d8 0x6e0066002f8f8f86 0xf6e0066002f8f8f8

def z556 : W := mkw 0xf2547dad80000001 0x0f2547dad8000000 0xf07c7fffc0000000 0xcf07c7fffc000000

def z557 : W := mkw 0x428dfff0ccbc3f74 0x2428dfff0ccbc3f7 0xd19ffff1dc7c7fff 0xbd19ffff1dc7c7ff

def z558 : W := mkw 0x408982c0cc382820 0x2408982c0cc38282 0x51839fc1dc700c75 0xb51839fc1dc700c7

def z559 : W := mkw 0xbdff582800000000 0x1bdff58280000000 0xfffff83e00000000 0xdfffff83e0000000

def z560 : W := mkw 0x305000123006d6d0 0x8305000123006d6d 0xb07c0000300fffff 0xeb07c0000300ffff

def z561 : W := mkw 0x0faba7400ff92926 0x10faba7400ff9292 0x0f8387c00ff00000 0x10f8387c00ff0000

def z562 : W := mkw 0x3f22f7177fcd8fc4 0x43f22f7177fcd8fc 0xee63e63fef8f8f86 0xfee63e63fef8f8f8

def z563 : W := mkw 0x000082504c1c0c20 0x0000082504c1c0c2 0xd1839ff1dc7c0c75 0xbd1839ff1dc7c0c7

def z564 : W := mkw 0x3dfb000033636002 0x13dfb00003363600 0x3ffc000033f3f008 0x43ffc000033f3f00

def z565 : W := mkw 0xb050500a3002c2c0 0x8b050500a3002c2c 0x7060780e30038ff7 0xe7060780e30038ff

def z566 : W := mkw 0x4faba797cd8d8d81 0x54faba797cd8d8d8 0xefe3e7ffef8f8f86 0xfefe3e7ffef8f8f8

def z567 : W := mkw 0x3dfb000032626002 0x13dfb00003262600 0xbfff800010707008 0xdbfff80001070700

def z568 : W := mkw 0xffff7fed84100821 0x1ffff7fed8410082 0xffffffffdc700c75 0xfffffffffdc700c7

def z569 : W := mkw 0x408d88f0c83c3430 0x2408d88f0c83c343 0x919f99f1d07c7079 0x0919f99f1d07c707

def z570 : W := mkw 0xf0dddaf8fc3e7e70 0xaf0dddaf8fc3e7e7 0xd19f9ff1dc7c7c7d 0xbd19f9ff1dc7c7c7

def z571 : W := mkw 0xffffffedbffb6b67 0x1ffffffedbffb6b6 0xffffffffffffffff 0xffffffffffffffff

def z572 : W := mkw 0x04fb80003b6b6002 0x104fb80003b6b600 0x807f80003ffff008 0x2807f80003ffff00

def z573 : W := mkw 0x0f22250500000001 0x10f2225050000000 0x0e00000000000000 0x00e0000000000000

def z574 : W := mkw 0x3b00f7507efc3f74 0x23b00f7507efc3f7 0x7f807fc03ffc7fff 0xf7f807fc03ffc7ff

def z575 : W := mkw 0x0622241700048480 0x0062224170004848 0xee63e63fe00f8f86 0xfee63e63fe00f8f8

def z576 : W := mkw 0x428daef0ccbc3d30 0x2428daef0ccbc3d3 0xff9ffff1fffc7fff 0xfff9ffff1fffc7ff

def z577 : W := mkw 0x4faba785cd890901 0x54faba785cd89090 0x0f8387c1cf800000 0x10f8387c1cf80000

def z578 : W := mkw 0x000082504c3c3c30 0x2000082504c3c3c3 0x51801fc01c7c7c7d 0xb51801fc01c7c7c7

def z579 : W := mkw 0x3900534036500a64 0x03900534036500a6 0x51801fc01c700c75 0xb51801fc01c700c7

def z580 : W := mkw 0xfffb758d80000001 0x1fffb758d8000000 0x2fe3e7cfc0000000 0x52fe3e7cfc000000

def z581 : W := mkw 0xc6ff2cad80000001 0x1c6ff2cad8000000 0xee7fe63fc0000000 0xdee7fe63fc000000

def z582 : W := mkw 0x0200261744848d80 0x40200261744848d8 0xe060663fe00f8f86 0xee060663fe00f8f8

def z583 : W := mkw 0xfdffdafaff7ffef2 0xbfdffdafaff7ffef 0xffffffffffffffff 0xffffffffffffffff

def z584 : W := mkw 0x3dfb82507f7f7c32 0x33dfb82507f7f7c3 0xbfff80003ffffc7d 0xfbfff80003ffffc7

def z585 : W := mkw 0x0422000001010000 0x0042200000101000 0x2e60000023838000 0x42e6000002383800

def z586 : W := mkw 0x0622240501810100 0x4062224050181010 0x0e00000003800000 0x00e0000000380000

def z587 : W := mkw 0x3dfbd1403b7b6266 0x13dfbd1403b7b626 0xbfff99c03ffff079 0xfbfff99c03ffff07

def z588 : W := mkw 0x0000000201818180 0x4000000020181818 0x0000000023838382 0x0000000002383838

def z589 : W := mkw 0x398980003a682000 0x0398980003a68200 0xbf9f80003ffc7008 0xfbf9f80003ffc700

def z590 : W := mkw 0xbb547d3a32c6d7d4 0x8bb547d3a32c6d7d 0xfe7c783e338fffff 0xefe7c783e338ffff

def z591 : W := mkw 0x0622260705818980 0x4062226070581898 0x6e60660e2f838f86 0xf6e60660e2f838f8

def z592 : W := mkw 0x0000025236d6dff4 0x80000025236d6dff 0x000000003fffffff 0x2000000003ffffff

def z593 : W := mkw 0x0622a6174d8d8d80 0x40622a6174d8d8d8 0x2e60600e2f8f8f86 0x62e60600e2f8f8f8

def z594 : W := mkw 0xffff7dbf80048481 0x1ffff7dbf8004848 0xffffffffe00f8f86 0xfffffffffe00f8f8

def z595 : W := mkw 0x4b8daff0cefc3d34 0x24b8daff0cefc3d3 0xdf9f9ff1dffc7c7d 0xbdf9f9ff1dffc7c7

def z596 : W := mkw 0x0000000000000000 0x0000000000000000 0xe060603e00000000 0xce060603e0000000

def z597 : W := mkw 0x0000004032500264 0x0000000403250026 0x0000000010700071 0x0000000001070007

def z598 : W := mkw 0xffff7ded80303031 0x3ffff7ded8030303 0xffffffffd0707079 0xdffffffffd070707

def z599 : W := mkw 0x8004583a000496d0 0x88004583a000496d 0xd01c783e100c7fff 0xad01c783e100c7ff

def z600 : W := mkw 0x8626fe3f4d8d9fd0 0xc8626fe3f4d8d9fd 0xee63fe3fef8f8ff7 0xfee63fe3fef8f8ff

def z601 : W := mkw 0x390080003b6b6002 0x0390080003b6b600 0x3f8000003ffff008 0xf3f8000003ffff00

def z602 : W := mkw 0x0d22000003410002 0x10d2200000341000 0x0e00000003800000 0x00e0000000380000

def z603 : W := mkw 0x0622a6177d8fdfd0 0xc0622a6177d8fdfd 0xee63e63fff8fffff 0xfee63e63fff8ffff

def z604 : W := mkw 0xfbdd7da880000001 0x1fbdd7da88000000 0x7f9c7fc000000000 0xd7f9c7fc00000000

def z605 : W := mkw 0x0000514000100264 0x0000051400010026 0x000019c000000071 0x0000019c00000007

def z606 : W := mkw 0xc00459a880000001 0x0c00459a88000000 0x000019c000000000 0x0000019c00000000

def z607 : W := mkw 0x0000001200048480 0x0000000120004848 0x00000000200f8f86 0x200000000200f8f8

def z608 : W := mkw 0xf0dd58fab036f6f0 0xaf0dd58fab036f6f 0xf1fc79fe307fffff 0xef1fc79fe307ffff

def z609 : W := mkw 0x3dfb80123b6fe482 0x13dfb80123b6fe48 0xffffe03e3fffff8e 0xfffffe03e3fffff8

def z610 : W := mkw 0xb6767c2d00000000 0x0b6767c2d0000000 0xfe7ffe3fc0000000 0xdfe7ffe3fc000000

def z611 : W := mkw 0x0622240500000000 0x0062224050000000 0x0e038601c0000000 0x10e038601c000000

def z612 : W := mkw 0xf0ddd8baf82ef6d0 0xaf0ddd8baf82ef6d 0xf07ff83ff00fffff 0xef07ff83ff00ffff

def z613 : W := mkw 0x3bd9774036f26b66 0x13bd9774036f26b6 0x7f9c7fc03ff07fff 0xf7f9c7fc03ff07ff

def z614 : W := mkw 0x708ddaf0fc3c3e70 0x2708ddaf0fc3c3e7 0xf19ffff1fc7c7fff 0xff19ffff1fc7c7ff

def z615 : W := mkw 0xbb047f7a36d49ff4 0x8bb047f7a36d49ff 0x7f807ffe3ff00ff7 0xf7f807ffe3ff00ff

def z616 : W := mkw 0xbf72750d33434003 0x1bf72750d3343400 0x2e60600e23838000 0x42e60600e2383800

def z617 : W := mkw 0xffffffbdcc0c0c01 0x1ffffffbdcc0c0c0 0xffffffffcc0c0c04 0xfffffffffcc0c0c0

def z618 : W := mkw 0xb004583a300496d0 0x8b004583a300496d 0x7000783e30000ff7 0xe7000783e30000ff

def z619 : W := mkw 0xbb547d3a3006d6d0 0x8bb547d3a3006d6d 0xfffc7ffe300fffff 0xffffc7ffe300ffff

def z620 : W := mkw 0x305080003b6b6002 0x0305080003b6b600 0xb07c00003ffff008 0xeb07c00003ffff00

def z621 : W := mkw 0xbdffd8283b6b7252 0x9bdffd8283b6b725 0xbfff98003ffff079 0xfbfff98003ffff07

def z622 : W := mkw 0x008d8830082c3410 0x0008d8830082c341 0xd19f98301c7c7c7d 0xbd19f98301c7c7c7

def z623 : W := mkw 0x46aba6d7cdbdada0 0x646aba6d7cdbdada 0xefe3e7ffefff8f86 0xfefe3e7ffefff8f8

def z624 : W := mkw 0xbffbf50d3b6b6003 0x1bffbf50d3b6b600 0xbfffe00e3ffff008 0xfbfffe00e3ffff00

def z625 : W := mkw 0x3ffba6003feb6902 0x13ffba6003feb690 0xffffe6003fffff8e 0xfffffe6003fffff8

def z626 : W := mkw 0xb050501a3006c6c0 0x8b050501a3006c6c 0xe060603e200f8f86 0xee060603e200f8f8

def z627 : W := mkw 0x3dab80003b692002 0x13dab80003b69200 0x3f8380003ff00000 0xf3f8380003ff0000

def z628 : W := mkw 0x3b00750032400000 0x03b0075003240000 0x7f807fc03ff00000 0xf7f807fc03ff0000

def z629 : W := mkw 0x3b89f7403ef82b64 0x03b89f7403ef82b6 0xff9fffc03ffc7fff 0xfff9fffc03ffc7ff

def z630 : W := mkw 0x4faba5858b692003 0x14faba5858b69200 0x0f8387c1cff00000 0x10f8387c1cff0000

def z631 : W := mkw 0x3dfb80003b6b6002 0x13dfb80003b6b600 0x1f9f80001ff07008 0x11f9f80001ff0700

def z632 : W := mkw 0x4989018080000001 0x1498901808000000 0x018001c000000000 0x0018001c00000000

def z633 : W := mkw 0x000408323006d6d0 0x8000408323006d6d 0xd01c1830300fffff 0xad01c1830300ffff

def z634 : W := mkw 0xb050500830024240 0x8b05050083002424 0x0000000000000000 0x0000000000000000

def z635 : W := mkw 0xb054583a3006d6d0 0x8b054583a3006d6d 0x6060783e20038ff7 0x46060783e20038ff

def z636 : W := mkw 0x3000500030000240 0x0300050003000024 0x1000180010000071 0x0100018001000007

def z637 : W := mkw 0x4626aef7cd9d9db0 0x64626aef7cd9d9db 0xee63ffffef8f8ff7 0xfee63ffffef8f8ff

def z638 : W := mkw 0x39d9000032626002 0x139d900003262600 0x3f9c00003ff07008 0xf3f9c00003ff0700

def z639 : W := mkw 0x408d0af0c4343c30 0x2408d0af0c4343c3 0x519c1ff1d0707c7d 0x0519c1ff1d0707c7

def z640 : W := mkw 0x0200750000000000 0x0020075000000000 0x40007fc000000000 0x040007fc00000000

def z641 : W := mkw 0xffff7fffb6d6dff5 0x9ffff7fffb6d6dff 0xffffffffffffffff 0xffffffffffffffff

def z642 : W := mkw 0x3900024036500820 0x0390002403650082 0x7f801fc03ff00c75 0xf7f801fc03ff00c7

def z643 : W := mkw 0xffff7dbd80041411 0x1ffff7dbd8004141 0xffffffffd00c7c7d 0xfffffffffd00c7c7

def z644 : W := mkw 0x3900000000000000 0x0390000000000000 0x3f80000000000000 0xd3f8000000000000

def z645 : W := mkw 0x40048af0cc3c3c30 0x240048af0cc3c3c3 0x40001ff1dc7c7c7d 0x240001ff1dc7c7c7

def z646 : W := mkw 0x0422800009090000 0x0042280000909000 0x80638000000f8000 0x080638000000f800

def z647 : W := mkw 0x7fab758580000001 0x17fab75858000000 0x7f83ffc1c0000000 0xd7f83ffc1c000000

def z648 : W := mkw 0x3b00774006d00924 0x03b00774006d0092 0x7f807fc00ff00000 0xd7f807fc00ff0000

def z649 : W := mkw 0x408d08a080000000 0x0408d08a08000000 0x119c19c000000000 0x0119c19c00000000

def z650 : W := mkw 0x3900514032500264 0x0390051403250026 0x718079c030700ff7 0xe718079c030700ff

def z651 : W := mkw 0x408d8af0cc3c3c30 0x2408d8af0cc3c3c3 0x41839ff1cc700c75 0x141839ff1cc700c7

def z652 : W := mkw 0x3b00774036d00b64 0x03b00774036d00b6 0x2f8067c02ff00382 0x52f8067c02ff0038

def z653 : W := mkw 0x8004583a000496d0 0x88004583a000496d 0xe060783e200f8ff7 0xee060783e200f8ff

def z654 : W := mkw 0x3d7280003b4b4002 0x13d7280003b4b400 0xae6380002f8f8000 0xfae6380002f8f800

def z655 : W := mkw 0x008982504c3c3c30 0x2008982504c3c3c3 0x919f80001c7c7c7d 0xb919f80001c7c7c7

def z656 : W := mkw 0x0422800549090000 0x4042280054909000 0x00038001c0000000 0x000038001c000000

def z657 : W := mkw 0x3b00770036c00b44 0x03b00770036c00b4 0x6e0066002f800f86 0xf6e0066002f800f8

def z658 : W := mkw 0x8004582800000000 0x0800458280000000 0x4000783e00000000 0x04000783e0000000

def z659 : W := mkw 0xbf72774d36d00b65 0x1bf72774d36d00b6 0x7fe07fce3ff00ff7 0xf7fe07fce3ff00ff

def z660 : W := mkw 0x8004582800001250 0x8800458280000125 0x0000180000000071 0x0000018000000007

def z661 : W := mkw 0xc2047fbfc4848d81 0x4c2047fbfc4848d8 0x40007fffc0000f86 0x040007fffc0000f8

def z662 : W := mkw 0x3050500030024240 0x0305050003002424 0xf07c7800300fffff 0xef07c7800300ffff

def z663 : W := mkw 0x0200750000800344 0x0020075000080034 0x0000600000000382 0x0000060000000038

def z664 : W := mkw 0x3050000000000000 0x0305000000000000 0xb07c000000000000 0xcb07c00000000000

def z665 : W := mkw 0xbfffff7a3ffffff6 0x9bfffff7a3ffffff 0xfffffffe3fffffff 0xffffffffe3ffffff

def z666 : W := mkw 0x408d8af0cc3c3c30 0x2408d8af0cc3c3c3 0x819f87f1cc7c7008 0x1819f87f1cc7c700

def z667 : W := mkw 0x400408a080000000 0x0400408a08000000 0x40001ff1c0000000 0x040001ff1c000000

def z668 : W := mkw 0x0faba6174fedad82 0x50faba6174fedad8 0xefe3e63fefff8f86 0xfefe3e63fefff8f8

def z669 : W := mkw 0xffff7fed84900b65 0x1ffff7fed84900b6 0xffffffffc0000ff7 0xdffffffffc0000ff

def z670 : W := mkw 0xf0dd58bab006d6d0 0x8f0dd58bab006d6d 0xf1fffffff00fffff 0xff1fffffff00ffff

def z671 : W := mkw 0x0000004000100020 0x0000000400010002 0x118019c010700071 0x0118019c01070007

def z672 : W := mkw 0xf6fffefffdbffff0 0xef6fffefffdbffff 0xffffffffffffffff 0xffffffffffffffff

def z673 : W := mkw 0xb0ddd83a382ef6d0 0x8b0ddd83a382ef6d 0xf1fff83e3c7fffff 0xff1fff83e3c7ffff

def z674 : W := mkw 0x4faba7c5cc382821 0x34faba7c5cc38282 0x0f8387c1cc700000 0x10f8387c1cc70000

def z675 : W := mkw 0x7fffaef7fffffdb2 0x77fffaef7fffffdb 0xffffffffffffffff 0xffffffffffffffff

def z676 : W := mkw 0xbffffe3f7fefffd2 0xdbffffe3f7fefffd 0xfffffe3fffffffff 0xffffffe3ffffffff

def z677 : W := mkw 0xf9dd59e880303031 0x3f9dd59e88030303 0x119c19c010707079 0x0119c19c01070707

def z678 : W := mkw 0x4daf8af0cf7d3c32 0x34daf8af0cf7d3c3 0xdf9f9ff1dffc7c7d 0xbdf9f9ff1dffc7c7

def z679 : W := mkw 0x0000800008080000 0x0000080000808000 0x800380000c0c0000 0xb800380000c0c000

def z680 : W := mkw 0xc00408ad80000001 0x0c00408ad8000000 0x0000003fc0000000 0x00000003fc000000

def z681 : W := mkw 0x0000024004100820 0x0000002400410082 0x000000001c700c75 0x2000000001c700c7

def z682 : W := mkw 0x3b00274036d00924 0x03b00274036d0092 0x3f8007c03ff00000 0xf3f8007c03ff0000

def z683 : W := mkw 0x3900000032400000 0x0390000003240000 0x2e00000023800000 0x42e0000002380000

def z684 : W := mkw 0xffff7fed86d00925 0x1ffff7fed86d0092 0xffffffffcff00000 0xdffffffffcff0000

def z685 : W := mkw 0x3900500032400240 0x0390050003240024 0x7f8078003ff00ff7 0xf7f8078003ff00ff

def z686 : W := mkw 0x8004083a00049490 0x88004083a0004949 0x0000003e00000000 0x00000003e0000000

def z687 : W := mkw 0x0472000001034002 0x1047200000103400 0x0060000000038000 0x0006000000003800

def z688 : W := mkw 0x3dfb000030024000 0x13dfb00003002400 0xbfff8000300ff008 0xfbfff8000300ff00

def z689 : W := mkw 0xf9dd59a880000001 0x1f9dd59a88000000 0xf1fc79fe00000000 0xcf1fc79fe0000000

def z690 : W := mkw 0xc28dfffdcc3c3c31 0x2c28dfffdcc3c3c3 0xd19fffffdc7c7c7d 0xbd19fffffdc7c7c7

def z691 : W := mkw 0x3dfb80003b6b6002 0x13dfb80003b6b600 0x2fe380002ff38000 0x52fe380002ff3800

def z692 : W := mkw 0x0dab80000b692002 0x10dab80000b69200 0x9f9f80001ffc7008 0xb9f9f80001ffc700

def z693 : W := mkw 0x0900000002400000 0x0090000000240000 0x0f8000000ff00000 0x10f8000000ff0000

def z694 : W := mkw 0x000082403ffb6b66 0x0000082403ffb6b6 0x000000003fffffff 0x2000000003ffffff

def z695 : W := mkw 0x408d0ae084100820 0x0408d0ae08410082 0xd19f9ff1dc700c75 0xbd19f9ff1dc700c7

def z696 : W := mkw 0x0004083000041410 0x0000408300004141 0x801c0030000c7008 0x0801c0030000c700

def z697 : W := mkw 0x3ffba7403ffb6926 0x13ffba7403ffb692 0xbfff87c03ffff008 0xfbfff87c03ffff00

def z698 : W := mkw 0xfdffd9a8bb6b6003 0x1fdffd9a8bb6b600 0xbfff99c03ffff008 0xfbfff99c03ffff00

def z699 : W := mkw 0x000082507efc3f74 0x2000082507efc3f7 0x000000003ffc7fff 0x2000000003ffc7ff

def z700 : W := mkw 0x8472000d00000001 0x18472000d0000000 0x0060000e00000000 0x00060000e0000000

def z701 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z702 : W := mkw 0xfffffffffc3efef1 0xbfffffffffc3efef 0xfffffffffc7fffff 0xffffffffffc7ffff

def z703 : W := mkw 0x3f22a6177fcd8d80 0x43f22a6177fcd8d8 0xffe3e63fffff8f86 0xfffe3e63fffff8f8

def z704 : W := mkw 0x0089800008282000 0x0008980000828200 0x018380000c700000 0x1018380000c70000

def z705 : W := mkw 0x0622261745858d80 0x40622261745858d8 0x6e60663fe3838f86 0x46e60663fe3838f8

def z706 : W := mkw 0xc4ff88ad892b6003 0x1c4ff88ad892b600 0x807f803fc00ff008 0x0807f803fc00ff00

def z707 : W := mkw 0x000082524cbcbdb0 0x6000082524cbcbdb 0x000000001c7c7fff 0x2000000001c7c7ff

def z708 : W := mkw 0xffff7dadb0024001 0x1ffff7dadb002400 0xffffffffd0007008 0xdffffffffd000700

def z709 : W := mkw 0xc08d08ad80000001 0x0c08d08ad8000000 0xd19f9fffc0000000 0x9d19f9fffc000000

def z710 : W := mkw 0xffff7dad82c00105 0x1ffff7dad82c0010 0xffffffffc3800000 0xdffffffffc380000

def z711 : W := mkw 0xc08d58a880000000 0x0c08d58a88000000 0xd19fffffc0000000 0x9d19fffffc000000

def z712 : W := mkw 0xc204fdadbb6b6003 0x0c204fdadbb6b600 0x40007ffffffff008 0x240007ffffffff00

def z713 : W := mkw 0x4fab2597b006d6d1 0x94fab2597b006d6d 0x0f8387c1f00fffff 0x30f8387c1f00ffff

def z714 : W := mkw 0x3dfb80003b6b6002 0x13dfb80003b6b600 0x3ffc00003ffff008 0x63ffc00003ffff00

def z715 : W := mkw 0xffff7dadb2424001 0x1ffff7dadb242400 0xfffffffffffff008 0xffffffffffffff00

def z716 : W := mkw 0xf0d9d2cafc3aeae0 0xaf0d9d2cafc3aeae 0x21e3e7cfec738382 0x521e3e7cfec73838

def z717 : W := mkw 0x42047ff7c4949ff4 0x642047ff7c4949ff 0x40007fffc0000ff7 0x040007fffc0000ff

def z718 : W := mkw 0xbf767d2d00000000 0x0bf767d2d0000000 0xffffffffc0000000 0xdffffffffc000000

def z719 : W := mkw 0xc6af7dad80000001 0x0c6af7dad8000000 0xffffffffc0000000 0xdffffffffc000000

def z720 : W := mkw 0xfdff08ad80000001 0x1fdff08ad8000000 0xffff9fffc0000000 0xdffff9fffc000000

def z721 : W := mkw 0xfdff58a880000000 0x1fdff58a88000000 0xffffffffc0000000 0xdffffffffc000000

def z722 : W := mkw 0x3b50774036d24b64 0x03b50774036d24b6 0x7fe07fc03ff38ff7 0xf7fe07fc03ff38ff

def z723 : W := mkw 0xb054583a3006d6d0 0x8b054583a3006d6d 0x307c780e300fffff 0x6307c780e300ffff

def z724 : W := mkw 0xc4ff88bac92ff492 0xbc4ff88bac92ff49 0x807f803fc00ff008 0x0807f803fc00ff00

def z725 : W := mkw 0x3b00774036d00b64 0x03b00774036d00b6 0x1f801fc03ff00ff7 0x31f801fc03ff00ff

def z726 : W := mkw 0xb954593a3246d6d4 0x8b954593a3246d6d 0xf07c783e300fffff 0xef07c783e300ffff

def z727 : W := mkw 0xc4ff08ad80000001 0x1c4ff08ad8000000 0xc07f9fffc0000000 0x0c07f9fffc000000

def z728 : W := mkw 0x408d0ae084303830 0x2408d0ae08430383 0xd19f9ff1dc707c7d 0xbd19f9ff1dc707c7

def z729 : W := mkw 0xffff7dadb3636003 0x1ffff7dadb363600 0xfffffffff3f3f008 0xdfffffffff3f3f00

def z730 : W := mkw 0xbb50774836d00b64 0x0bb50774836d00b6 0x7fe07fce3ff00ff7 0xf7fe07fce3ff00ff

def z731 : W := mkw 0x398980003b6b6002 0x0398980003b6b600 0xbf9f80003ffff008 0xfbf9f80003ffff00

def z732 : W := mkw 0xcfff2dad80000001 0x1cfff2dad8000000 0xdfff9fffc0000000 0x9dfff9fffc000000

def z733 : W := mkw 0xbf72f75d4c3c3c31 0x3bf72f75d4c3c3c3 0x2e60600e1c7c7c7d 0x62e60600e1c7c7c7

def z734 : W := mkw 0xc6ff2cad80000001 0x1c6ff2cad8000000 0xffffffffc0000000 0xdffffffffc000000

def z735 : W := mkw 0xbdfbd0083b6b6242 0x9bdfbd0083b6b624 0xbfff80003ffff008 0xfbfff80003ffff00

def z736 : W := mkw 0xbf72750d33c34347 0x1bf72750d33c3434 0x2e60600e23838382 0x42e60600e2383838

def z737 : W := mkw 0x0622240500000000 0x0062224050000000 0xffe3ffffc0000000 0xdffe3ffffc000000

def z738 : W := mkw 0x3d72000033434002 0x13d7200003343400 0xbffc00003ffff008 0xfbffc00003ffff00

def z739 : W := mkw 0x3b00750032400240 0x03b0075003240024 0x7f807fc03ff00ff7 0xf7f807fc03ff00ff

def z740 : W := mkw 0x46af2ce781b1b1b0 0x646af2ce781b1b1b 0x3ffc79ce33f3f3fb 0x43ffc79ce33f3f3f

def z741 : W := mkw 0xffff7dad80000001 0x1ffff7dad8000000 0xffffffffdc700000 0xfffffffffdc70000

def z742 : W := mkw 0xffff7dadb3c34347 0x1ffff7dadb3c3434 0xffffffffe3838382 0xdffffffffe383838

def z743 : W := mkw 0x395080003b6b6002 0x0395080003b6b600 0xbffc00003ffff008 0xfbffc00003ffff00

def z744 : W := mkw 0x408d8ae0cc383830 0x2408d8ae0cc38383 0x519f9fc1dc707c7d 0xb519f9fc1dc707c7

def z745 : W := mkw 0xbdfbd1083b6b6003 0x1bdfbd1083b6b600 0xbfff80003ffff008 0xfbfff80003ffff00

def z746 : W := mkw 0xbdfb800d3b6b6003 0x1bdfb800d3b6b600 0xbfff800e3ffff008 0xfbfff800e3ffff00

def z747 : W := mkw 0x3b00774036d00b64 0x03b00774036d00b6 0xff9c7fc03ffc7fff 0xfff9c7fc03ffc7ff

def z748 : W := mkw 0xffff7dadb3434003 0x1ffff7dadb343400 0xfffffffff38ff008 0xffffffffff38ff00

def z749 : W := mkw 0xbdfbd0083b6b6002 0x1bdfbd0083b6b600 0xbfffe00e3ffff008 0xfbfffe00e3ffff00

def z750 : W := mkw 0x3f72750733c3c3c6 0x53f72750733c3c3c 0x2e60600e23838382 0x42e60600e2383838

def z751 : W := mkw 0xcfaf7dad80000001 0x1cfaf7dad8000000 0xefe3ffffc0000000 0xdefe3ffffc000000

def z752 : W := mkw 0x0b00774036d00b64 0x00b00774036d00b6 0x4f807fc03ff00ff7 0x34f807fc03ff00ff

def z753 : W := mkw 0x347280003b6b6002 0x0347280003b6b600 0xbe7f80003ffff008 0xfbe7f80003ffff00

def z754 : W := mkw 0x000082524d9d8da0 0x4000082524d9d8da 0x000000003fff8ff7 0x2000000003fff8ff

def z755 : W := mkw 0x3dfb80003b6b6242 0x13dfb80003b6b624 0xbfff80003fffffff 0xfbfff80003ffffff

def z756 : W := mkw 0xffff7dadb2627253 0x9ffff7dadb262725 0xffffffffd0707079 0xdffffffffd070707

def z757 : W := mkw 0x3b00264036d00920 0x03b00264036d0092 0x7f807fc03ff00ff7 0xf7f807fc03ff00ff

def z758 : W := mkw 0x3dfb80003b6b6002 0x13dfb80003b6b600 0xffffe03e3ffff008 0xfffffe03e3ffff00

def z759 : W := mkw 0xb676fe2d7d8b5b50 0xcb676fe2d7d8b5b5 0x1e1f9e01df807079 0x11e1f9e01df80707

def z760 : W := mkw 0x0622a6174dadad80 0x40622a6174dadad8 0xee63e63fffffff8e 0xfee63e63fffffff8

def z761 : W := mkw 0x3900524036500a60 0x03900524036500a6 0x7f807fc03ff00ff7 0xf7f807fc03ff00ff

def z762 : W := mkw 0xc28d7dad80000001 0x0c28d7dad8000000 0x4183ffffc0000000 0x14183ffffc000000

def z763 : W := mkw 0xffff7dad80000001 0x1ffff7dad8000000 0xffffffffe0000f86 0xfffffffffe0000f8

def z764 : W := mkw 0x3dfb80057b6b6002 0x53dfb80057b6b600 0xbfff8001fffff008 0xfbfff8001fffff00

def z765 : W := mkw 0xffff7dad80001011 0x1ffff7dad8000101 0xffffffffd0007079 0xdffffffffd000707

def z766 : W := mkw 0xb954583a3246d6d0 0x8b954583a3246d6d 0xfe7c783e338fffff 0xefe7c783e338ffff

def z767 : W := mkw 0xc4ff0aedb6d00b65 0x1c4ff0aedb6d00b6 0x807f803ffff00ff7 0x2807f803ffff00ff

def z768 : W := mkw 0x8004583a000496d0 0x88004583a000496d 0xf07c783e300fffff 0xef07c783e300ffff

def z769 : W := mkw 0x0622a6174d8d8d80 0x40622a6174d8d8d8 0xfe7fe63fff8fff8e 0xffe7fe63fff8fff8

def z770 : W := mkw 0x3d22d1577b5d86e4 0x43d22d1577b5d86e 0x91e399ffd07f8071 0x091e399ffd07f807

def z771 : W := mkw 0xf6ff7cad80000000 0x0f6ff7cad8000000 0xffffffffc0000000 0xdffffffffc000000

def z772 : W := mkw 0x0622a7574d9d8da4 0x40622a7574d9d8da 0xee63e7ffef8f8f86 0xfee63e7ffef8f8f8

def z773 : W := mkw 0xffff7dad80000001 0x1ffff7dad8000000 0x9fff9fffc0000000 0x19fff9fffc000000

def z774 : W := mkw 0x3ffb750500000000 0x13ffb75050000000 0xffffffffc0000000 0xdffffffffc000000

def z775 : W := mkw 0xc4ff88bfc92db491 0x7c4ff88bfc92db49 0x807f803fc00ff008 0x0807f803fc00ff00

def z776 : W := mkw 0x3dfb000032424000 0x13dfb00003242400 0xbfff80003ffff008 0xfbfff80003ffff00

def z777 : W := mkw 0x3bd9261776e6ed82 0x53bd9261776e6ed8 0x519c663fd0707f8e 0x0519c663fd0707f8

def z778 : W := mkw 0x44ff88b7c92ff492 0x744ff88b7c92ff49 0x807f803fc00ff008 0x0807f803fc00ff00

def z779 : W := mkw 0x4faba7c58ff92927 0x14faba7c58ff9292 0x0f8387c1cff00000 0x10f8387c1cff0000

def z780 : W := mkw 0x0622a6574d9d9db0 0x60622a6574d9d9db 0xee63e63fef8f8ff7 0xfee63e63fef8f8ff

def z781 : W := mkw 0x408d8af0cc3c3c30 0x2408d8af0cc3c3c3 0xf1ffffffdc7c7c7d 0xff1ffffffdc7c7c7

def z782 : W := mkw 0x408d88b0882c3410 0x0408d88b0882c341 0xd19f9ff1dc7c7c7d 0xbd19f9ff1dc7c7c7

def z783 : W := mkw 0xbf72750d00000001 0x1bf72750d0000000 0xffe3ffffc0000000 0xdffe3ffffc000000

def z784 : W := mkw 0xb954583a3006d6d0 0x8b954583a3006d6d 0xfffc783e300fffff 0xffffc783e300ffff

def z785 : W := mkw 0x0622a417498d8580 0x40622a417498d858 0xae63e03fef8f8382 0xfae63e03fef8f838

def z786 : W := mkw 0xffff7dadb2626003 0x1ffff7dadb262600 0xfffffffff07ff008 0xffffffffff07ff00

def z787 : W := mkw 0x82047f7f44949ff4 0xc82047f7f44949ff 0x40007fffc0000ff7 0x040007fffc0000ff

def z788 : W := mkw 0x0622a6174d8d8d80 0x40622a6174d8d8d8 0x6e63e63fef838f86 0x56e63e63fef838f8

def z789 : W := mkw 0xc6ff2dad80000001 0x1c6ff2dad8000000 0x807f87ffc0000000 0x0807f87ffc000000

def z790 : W := mkw 0xb054583a3006d6d0 0x8b054583a3006d6d 0xd07c783e100fffff 0x0d07c783e100ffff

def z791 : W := mkw 0x3dfb80003b6b6002 0x13dfb80003b6b600 0xffffe0003fffff8e 0xfffffe0003fffff8

def z792 : W := mkw 0x000082527fffefe6 0x4000082527fffefe 0x000000003fffffff 0x2000000003ffffff

def z793 : W := mkw 0x000082524d3dbcb0 0x6000082524d3dbcb 0x000000001c7ffc7d 0x2000000001c7ffc7

def z794 : W := mkw 0x408d08f080343430 0x2408d08f08034343 0xd19f9ff1d07c7c7d 0xbd19f9ff1d07c7c7

def z795 : W := mkw 0x000082524d9d8fe4 0x4000082524d9d8fe 0x000000002f8f8ff7 0x2000000002f8f8ff

def z796 : W := mkw 0x8054083a0006d490 0x88054083a0006d49 0xf07c783e300fffff 0xef07c783e300ffff

def z797 : W := mkw 0x8b542f7a06d6ddb4 0x88b542f7a06d6ddb 0x8ffc07fe0ffff008 0x18ffc07fe0ffff00

def z798 : W := mkw 0x0622241701858580 0x4062224170185858 0xee63e63fe38f8f86 0xfee63e63fe38f8f8

def z799 : W := mkw 0x0622a417498d8580 0x40622a417498d858 0xee63e63fe38f8382 0xdee63e63fe38f838

def z800 : W := mkw 0x0dfb80000b6b6002 0x10dfb80000b6b600 0x9fff80001ffff008 0xb9fff80001ffff00

def z801 : W := mkw 0xffff7dadb0000241 0x1ffff7dadb000024 0xffffffffe0000382 0xdffffffffe000038

def z802 : W := mkw 0xffff7dad83410003 0x1ffff7dad8341000 0xffffffffc3800000 0xdffffffffc380000

def z803 : W := mkw 0x3dfbd1003b6b6002 0x13dfbd1003b6b600 0xbfff99c03ffff008 0xfbfff99c03ffff00

def z804 : W := mkw 0xb054583a0006d6d0 0x8b054583a0006d6d 0xf07c783e000fffff 0xcf07c783e000ffff

def z805 : W := mkw 0xffff7dadb0024241 0x1ffff7dadb002424 0xfffffffff00fffff 0xffffffffff00ffff

def z806 : W := mkw 0xbf72750f3343c2c3 0x9bf72750f3343c2c 0x2e60600e23838382 0x42e60600e2383838

def z807 : W := mkw 0x0faba7454ff92926 0x50faba7454ff9292 0x0f8387c1cff00000 0x10f8387c1cff0000

def z808 : W := mkw 0x000082527ffffdb2 0x6000082527ffffdb 0x000000003fffffff 0x2000000003ffffff

def z809 : W := mkw 0xbb00774d36d00b65 0x0bb00774d36d00b6 0x7f807fce3ff00ff7 0xf7f807fce3ff00ff

def z810 : W := mkw 0x3d7280003b6b6002 0x13d7280003b6b600 0xbe7c00003ffff008 0xebe7c00003ffff00

def z811 : W := mkw 0xffff7dad80024001 0x1ffff7dad8002400 0xffffffffc00ff008 0xdffffffffc00ff00

def z812 : W := mkw 0xc6af7dad80000001 0x1c6af7dad8000000 0x4003ffffc0000000 0x04003ffffc000000

def z813 : W := mkw 0x408d0af084141c30 0x0408d0af084141c3 0xd19f9ff1dc7c7c7d 0xbd19f9ff1dc7c7c7

def z814 : W := mkw 0x8054083a3006d6d0 0x88054083a3006d6d 0xe07c603e300fffff 0xee07c603e300ffff

def z815 : W := mkw 0x3b00774036d00b64 0x03b00774036d00b6 0x3f8079c03ff00ff7 0x63f8079c03ff00ff

def z816 : W := mkw 0xffff7dad81034003 0x1ffff7dad8103400 0xffffffffc0038000 0xdffffffffc003800

def z817 : W := mkw 0x8dafd83a0b6db6d2 0x98dafd83a0b6db6d 0x4f83f83e0ff00ff7 0x14f83f83e0ff00ff

def z818 : W := mkw 0x3b00774036d00b64 0x03b00774036d00b6 0xffe07fc03fff8ff7 0xfffe07fc03fff8ff

def z819 : W := mkw 0xffff7dad80000001 0x1ffff7dad8000000 0xffffffffe00f8000 0xfffffffffe00f800

def z820 : W := mkw 0x3b00774036d00b64 0x03b00774036d00b6 0xff83fff1fff00ff7 0xfff83fff1fff00ff

def z821 : W := mkw 0x0622a6050d890900 0x00622a6050d89090 0xee63e63fef8f8f86 0xfee63e63fef8f8f8

def z822 : W := mkw 0x0b00774006d00b64 0x00b00774006d00b6 0x5f807fc01ff00ff7 0xb5f807fc01ff00ff

def z823 : W := mkw 0x0b00774006d00b64 0x00b00774006d00b6 0x6f807fc02ff00ff7 0xf6f807fc02ff00ff

def z824 : W := mkw 0x34fb8000392b6000 0x034fb8000392b600 0xbfff80003ffff008 0xfbfff80003ffff00

def z825 : W := mkw 0x3250774034924b64 0x03250774034924b6 0xf07c7fc0300fffff 0xef07c7fc0300ffff

def z826 : W := mkw 0x3dfbd0003b6b6242 0x13dfbd0003b6b624 0xbfffe0003ffff38a 0xfbfffe0003ffff38

def z827 : W := mkw 0xffff7dad80800101 0x1ffff7dad8080010 0xffffffffe3800382 0xdffffffffe380038

def z828 : W := mkw 0x408d8af2cc3cbcb0 0x2408d8af2cc3cbcb 0xd1ff9fffdc7ffc7d 0xbd1ff9fffdc7ffc7

def z829 : W := mkw 0x0622a417498d8580 0x40622a417498d858 0xee63e03fe38f8f86 0xeee63e03fe38f8f8

def z830 : W := mkw 0x7d760af0f7575c32 0x37d760af0f7575c3 0x6e601ff1e3838c75 0x46e601ff1e3838c7

def z831 : W := mkw 0x408d0af0c4343c30 0x2408d0af0c4343c3 0xd19f9ff1d0707c7d 0x9d19f9ff1d0707c7

def z832 : W := mkw 0xf9dddbbacd8d8d81 0x5f9dddbbacd8d8d8 0x119c19c02f8f8f86 0x2119c19c02f8f8f8

def z833 : W := mkw 0xbb50774836d24b64 0x8bb50774836d24b6 0x7f807fc03ff00ff7 0xf7f807fc03ff00ff

def z834 : W := mkw 0x408d08a080000000 0x0408d08a08000000 0xf1ffffffc0000000 0xdf1ffffffc000000

def z835 : W := mkw 0x39d980003a6a6000 0x039d980003a6a600 0xbfff80003ffff008 0xfbfff80003ffff00

def z836 : W := mkw 0xf9dd58e8b2727272 0xbf9dd58e8b272727 0x119c19c010707079 0x0119c19c01070707

def z837 : W := mkw 0xcfff7dad80000001 0x1cfff7dad8000000 0xcfffffffc0000000 0x1cfffffffc000000

def z838 : W := mkw 0x408d8ae08c382820 0x0408d8ae08c38282 0xd19f9ff1dc7c7c7d 0xbd19f9ff1dc7c7c7

def z839 : W := mkw 0xffff7dad82602003 0x1ffff7dad8260200 0xffffffffc0700000 0xdffffffffc070000

def z840 : W := mkw 0x7b8dfdb0faec3754 0x27b8dfdb0faec375 0xae1fe031e38c738a 0x4ae1fe031e38c738

def z841 : W := mkw 0x3dfbd1003b6b6246 0x13dfbd1003b6b624 0xbfff80003ffff008 0xfbfff80003ffff00

def z842 : W := mkw 0x04fb8000092b6002 0x104fb8000092b600 0xbfff80003ffff008 0xfbfff80003ffff00

def z843 : W := mkw 0x3dfb80003b6b6002 0x13dfb80003b6b600 0x1f9f80003ffff008 0x31f9f80003ffff00

def z844 : W := mkw 0xf05458bab006d6d0 0x8f05458bab006d6d 0xf07c7ffff00fffff 0xef07c7ffff00ffff

def z845 : W := mkw 0xcfff2dad80000001 0x1cfff2dad8000000 0xefffe7ffc0000000 0xdefffe7ffc000000

def z846 : W := mkw 0x000082524dbdada0 0x6000082524dbdada 0x000000002fff8f86 0x2000000002fff8f8

def z847 : W := mkw 0x7fab758580000001 0x17fab75858000000 0xffe3ffffc0000000 0xdffe3ffffc000000

def z848 : W := mkw 0xffff7dad80800345 0x1ffff7dad8080034 0xffffffffc0000382 0xdffffffffc000038

def z849 : W := mkw 0x0200a6124c8c8d80 0x00200a6124c8c8d8 0xee63e63fef8f8f86 0xfee63e63fef8f8f8

def z850 : W := mkw 0x8054583a0006d6d0 0x88054583a0006d6d 0xd07c783e100fffff 0xad07c783e100ffff

def z851 : W := mkw 0xb054583a3006d6d0 0x8b054583a3006d6d 0xa07c603e300fffff 0x6a07c603e300ffff

def z852 : W := mkw 0xffff7dad81810101 0x5ffff7dad8181010 0xffffffffc3800000 0xdffffffffc380000

def z853 : W := mkw 0xffff7dad80000241 0x1ffff7dad8000024 0xffffffffc0000ff7 0xdffffffffc0000ff

def z854 : W := mkw 0x0622a6174d8d8d80 0x40622a6174d8d8d8 0xae63e63fef8f8382 0x5ae63e63fef8f838

def z855 : W := mkw 0x408d8af0cc3c3c30 0x2408d8af0cc3c3c3 0xf19ffff1fc7c7fff 0xff19ffff1fc7c7ff

def z856 : W := mkw 0xb054583a3006d6d0 0x8b054583a3006d6d 0xf07ffe3ff00fffff 0xff07ffe3ff00ffff

def z857 : W := mkw 0xf9dd59a880000001 0x1f9dd59a88000000 0xf1ffffffc0000000 0xdf1ffffffc000000

def z858 : W := mkw 0x3dfb80003b6b6002 0x13dfb80003b6b600 0xae7f80003ffff008 0x6ae7f80003ffff00

def z859 : W := mkw 0x3b50774036d00b64 0x03b50774036d00b6 0xfffc7fc03ff00ff7 0xffffc7fc03ff00ff

def z860 : W := mkw 0xffff7dadb2626003 0x1ffff7dadb262600 0xfffffffffff07008 0xffffffffffff0700

def z861 : W := mkw 0x0622750500000000 0x0062275050000000 0xee63ffffc0000000 0xdee63ffffc000000

def z862 : W := mkw 0x06fbf7400dbb6b66 0x106fbf7400dbb6b6 0xc07fffc0000fffff 0x0c07fffc0000ffff

def z863 : W := mkw 0x7dfb8080fb6b6002 0x37dfb8080fb6b600 0xbfff8001fffff008 0xfbfff8001fffff00

def z864 : W := mkw 0xc6ff7dad80000001 0x1c6ff7dad8000000 0xee7fffffc0000000 0xdee7fffffc000000

def z865 : W := mkw 0xb050500a3002c2c0 0x8b050500a3002c2c 0xf07c780e300fffff 0xef07c780e300ffff

def z866 : W := mkw 0xbf72750f32c2c3c5 0x9bf72750f32c2c3c 0x2e60600e23838382 0x42e60600e2383838

def z867 : W := mkw 0xcfaf7dad80000001 0x1cfaf7dad8000000 0xdf9fffffc0000000 0x9df9fffffc000000

def z868 : W := mkw 0x0622a6174d8d8d80 0x40622a6174d8d8d8 0xffe3e63fffff8f86 0xfffe3e63fffff8f8

def z869 : W := mkw 0xffff7dad82400001 0x1ffff7dad8240000 0xffffffffcff00000 0xdffffffffcff0000

def z870 : W := mkw 0x3d7280003b4b4000 0x03d7280003b4b400 0xbfff80003ffff008 0xfbfff80003ffff00

def z871 : W := mkw 0xffff7dadb0025251 0x9ffff7dadb002525 0xfffffffff0007fff 0xffffffffff0007ff

def z872 : W := mkw 0x0622a6574dbdbdb0 0x60622a6574dbdbdb 0xffe3ffffffffffff 0xfffe3fffffffffff

def z873 : W := mkw 0xbf72750f33c3c3c4 0xcbf72750f33c3c3c 0x2e60600e23838382 0x42e60600e2383838

def z874 : W := mkw 0xffff7dad80025011 0x9ffff7dad8002501 0xffffffffc0007008 0xdffffffffc000700

def z875 : W := mkw 0xffff7dad80000001 0x1ffff7dad8000000 0xee7fffffc0000000 0x4ee7fffffc000000

def z876 : W := mkw 0x0622a6174d8d8d80 0x40622a6174d8d8d8 0xae63e03fef8f8f86 0x6ae63e03fef8f8f8

def z877 : W := mkw 0x408d8af2ccbcbdb0 0x6408d8af2ccbcbdb 0xd19f9ff1dc7c7fff 0xbd19f9ff1dc7c7ff

def z878 : W := mkw 0x0622261745858d80 0x40622261745858d8 0xee63e63fe3838f86 0xdee63e63fe3838f8

def z879 : W := mkw 0x000082524c3cbef0 0xa000082524c3cbef 0x000000001c7c7fff 0x2000000001c7c7ff

def z880 : W := mkw 0xffff7dad80000001 0x1ffff7dad8000000 0xffffffffef800000 0xfffffffffef80000

def z881 : W := mkw 0x04ab80003b6b6002 0x004ab80003b6b600 0xbfff80003ffff008 0xfbfff80003ffff00

def z882 : W := mkw 0x3dfb80053b6b6002 0x13dfb80053b6b600 0xbfff803ffffff008 0xfbfff803ffffff00

def z883 : W := mkw 0xc6267dad80000001 0x0c6267dad8000000 0x4e03ffffc0000000 0x14e03ffffc000000

def z884 : W := mkw 0xffff7dad80203011 0x3ffff7dad8020301 0xffffffffc0007008 0xdffffffffc000700

def z885 : W := mkw 0x000082527fdfdff4 0xc000082527fdfdff 0x000000003fffffff 0x2000000003ffffff

def z886 : W := mkw 0x4faba6c5cff92922 0x74faba6c5cff9292 0x0f8387c1cff00000 0x10f8387c1cff0000

def z887 : W := mkw 0x3900534036d00b64 0x03900534036d00b6 0x3f8019c03ff00ff7 0xf3f8019c03ff00ff

def z888 : W := mkw 0x3200764034900b60 0x03200764034900b6 0x7f807fc03ff00ff7 0xf7f807fc03ff00ff

def z889 : W := mkw 0xc4ff88bfc92ff490 0xec4ff88bfc92ff49 0x807f803fc00ff008 0x0807f803fc00ff00

def z890 : W := mkw 0x000082524c3cbcb0 0x2000082524c3cbcb 0x000000003c7fffff 0x2000000003c7ffff

def z891 : W := mkw 0x0622a6174d8d8d80 0x40622a6174d8d8d8 0xee63e63fe38f8f86 0x4ee63e63fe38f8f8

def z892 : W := mkw 0x0622a40709898180 0x40622a4070989818 0xee63e63fef8f8382 0xfee63e63fef8f838

def z893 : W := mkw 0xffff7dadb2424003 0x1ffff7dadb242400 0xffffffffc0000000 0xdffffffffc000000

def z894 : W := mkw 0xb954593a3006d6d1 0x9b954593a3006d6d 0xf07c783e300fffff 0xef07c783e300ffff

def z895 : W := mkw 0x3dfb80003b6b6002 0x13dfb80003b6b600 0xafff80002ffff008 0x5afff80002ffff00

def z896 : W := mkw 0x4622258580000001 0x0462225858000000 0xee63e7ffc0000000 0xdee63e7ffc000000

def z897 : W := mkw 0x3dab80003b692000 0x03dab80003b69200 0xbfff80003ffff008 0xfbfff80003ffff00

def z898 : W := mkw 0x408d08e080303030 0x2408d08e08030303 0x119f9fc1d0707079 0x1119f9fc1d070707

def z899 : W := mkw 0xb054582830024240 0x0b05458283002424 0xf07c783e300fffff 0xef07c783e300ffff

def z900 : W := mkw 0xf2dd7dad80000001 0x0f2dd7dad8000000 0xf1ffffffc0000000 0xdf1ffffffc000000

def z901 : W := mkw 0x39d9000032626002 0x139d900003262600 0xbffc00003ffff008 0xfbffc00003ffff00

def z902 : W := mkw 0x0622a6574d9d8da0 0x40622a6574d9d8da 0xee63e63fffff8ff7 0xfee63e63fffff8ff

def z903 : W := mkw 0xf9dd59e8b2727274 0xaf9dd59e8b272727 0x119c19c010707079 0x0119c19c01070707

def z904 : W := mkw 0x7dfb8085bb6b6003 0x17dfb8085bb6b600 0xbfff8001fffff008 0xfbfff8001fffff00

def z905 : W := mkw 0xc4ff08ad80000001 0x1c4ff08ad8000000 0x81ff87ffc0000000 0x181ff87ffc000000

def z906 : W := mkw 0x8054583a3006d6d0 0x88054583a3006d6d 0xc07c783e300fffff 0x2c07c783e300ffff

def z907 : W := mkw 0x408d8af0ccbc3d30 0x2408d8af0ccbc3d3 0xd19f9ff1fffc7fff 0xbd19f9ff1fffc7ff

def z908 : W := mkw 0x0622a6174d8d8d80 0x40622a6174d8d8d8 0xfe63fe3fff8f8ff7 0xffe63fe3fff8f8ff

def z909 : W := mkw 0x0622a6174d8d9d90 0x40622a6174d8d9d9 0xee63e63fff8fffff 0xfee63e63fff8ffff

def z910 : W := mkw 0xffff7dad80000001 0x1ffff7dad8000000 0xd1ffffffc0000000 0x0d1ffffffc000000

def z911 : W := mkw 0x39d980003b6b6002 0x139d980003b6b600 0x3f9c00003ffff008 0xf3f9c00003ffff00

def z912 : W := mkw 0x04fb80003b6b6002 0x104fb80003b6b600 0xae7f80003ffff008 0xfae7f80003ffff00

def z913 : W := mkw 0x3dfb80000b6b6002 0x13dfb80000b6b600 0xbfff80000ffff008 0xdbfff80000ffff00

def z914 : W := mkw 0xff267dad80000001 0x0ff267dad8000000 0xffe3ffffc0000000 0xdffe3ffffc000000

def z915 : W := mkw 0x8054583a0006d6d0 0x88054583a0006d6d 0xe07c783e200fffff 0xee07c783e200ffff

def z916 : W := mkw 0xffff7dadb0000001 0x1ffff7dadb000000 0xfffffffff0000000 0xffffffffff000000

def z917 : W := mkw 0x0622a6174d8d8d80 0x40622a6174d8d8d8 0xffe3ffffef8f8f86 0xfffe3ffffef8f8f8

def z918 : W := mkw 0x3dfb80003b6b6002 0x13dfb80003b6b600 0xffff9fc03ffff008 0xfffff9fc03ffff00

def z919 : W := mkw 0x3b00774036d00b64 0x03b00774036d00b6 0x5f807fc01ff00ff7 0x15f807fc01ff00ff

def z920 : W := mkw 0xffff7dadb0025251 0x9ffff7dadb002525 0xfffffffff00ff079 0xffffffffff00ff07

def z921 : W := mkw 0x000082527dbffff0 0xe000082527dbffff 0x000000003fffffff 0x2000000003ffffff

def z922 : W := mkw 0xfffb758d80000001 0x1fffb758d8000000 0xefe3e7ffc0000000 0xdefe3e7ffc000000

def z923 : W := mkw 0x04228017490d8480 0x404228017490d848 0xee63e03fef8f8f86 0xfee63e03fef8f8f8

def z924 : W := mkw 0xc6267dad80000001 0x0c6267dad8000000 0xc063ffffc0000000 0x0c063ffffc000000

def z925 : W := mkw 0x0dab80000b692002 0x10dab80000b69200 0xbfff80003ffff008 0xfbfff80003ffff00

def z926 : W := mkw 0x0dfb80003b6b6002 0x10dfb80003b6b600 0x8fff80003ffff008 0x38fff80003ffff00

def z927 : W := mkw 0x3b00774036d00b64 0x03b00774036d00b6 0x6f807fc02ff00ff7 0x56f807fc02ff00ff

def z928 : W := mkw 0x0622a417090d8480 0x00622a417090d848 0xee63e63fef8f8f86 0xfee63e63fef8f8f8

def z929 : W := mkw 0xfbdd7da880000000 0x0fbdd7da88000000 0xffffffffc0000000 0xdffffffffc000000

def z930 : W := mkw 0xffff7dadb0024241 0x9ffff7dadb002424 0xffffffffc0000000 0xdffffffffc000000

def z931 : W := mkw 0x3b00774004900920 0x03b0077400490092 0x7f807fc03ff00ff7 0xf7f807fc03ff00ff

def z932 : W := mkw 0xb054583a3006d6d0 0x8b054583a3006d6d 0xf1fc7ffe300fffff 0xff1fc7ffe300ffff

def z933 : W := mkw 0x46ab248580000000 0x046ab24858000000 0xefe3e7ffc0000000 0xdefe3e7ffc000000

def z934 : W := mkw 0x408d8af0cc3c3c30 0x2408d8af0cc3c3c3 0x919f9ff1dc7c7079 0x1919f9ff1dc7c707

def z935 : W := mkw 0x408d8af2cd3dbcb0 0x6408d8af2cd3dbcb 0xd19f9ff1dc7ffc7d 0xbd19f9ff1dc7ffc7

def z936 : W := mkw 0xffff7dad80000001 0x1ffff7dad8000000 0x6fe3ffffc0000000 0x56fe3ffffc000000

def z937 : W := mkw 0x0f22250500000000 0x00f2225050000000 0xefe3e7ffc0000000 0xdefe3e7ffc000000

def z938 : W := mkw 0xf05458baf006d6d0 0xaf05458baf006d6d 0xf07c783ff00fffff 0xef07c783ff00ffff

def z939 : W := mkw 0x3dfb80003b6b6002 0x13dfb80003b6b600 0xffff98003ffffc7d 0xfffff98003ffffc7

def z940 : W := mkw 0xf6ff7dad80000001 0x1f6ff7dad8000000 0xf07fffffc0000000 0xcf07fffffc000000

def z941 : W := mkw 0x4faba7c5cdb92921 0x74faba7c5cdb9292 0x0f8387c1cff00000 0x10f8387c1cff0000

def z942 : W := mkw 0x408d8af0cdbd3d30 0x6408d8af0cdbd3d3 0xd19f9ff1dffc7c7d 0xbd19f9ff1dffc7c7

def z943 : W := mkw 0x0622a6574d9d8da0 0x40622a6574d9d8da 0xee63ffffef8f8ff7 0xfee63ffffef8f8ff

def z944 : W := mkw 0x46262ca580000000 0x046262ca58000000 0xee63ffffc0000000 0xdee63ffffc000000

def z945 : W := mkw 0x7faf7da580000000 0x07faf7da58000000 0xffffffffc0000000 0xdffffffffc000000

def z946 : W := mkw 0xffff7dad81010001 0x1ffff7dad8101000 0xffffffffe3838000 0xdffffffffe383800

def z947 : W := mkw 0x4fab258580000001 0x14fab25858000000 0x4f83e7ffc0000000 0x14f83e7ffc000000

def z948 : W := mkw 0xffff2dad80000001 0x1ffff2dad8000000 0xbfff87ffc0000000 0xdbfff87ffc000000

def z949 : W := mkw 0x3900024036d00b64 0x03900024036d00b6 0x7f801fc03ff00ff7 0xf7f801fc03ff00ff

def z950 : W := mkw 0x4faf2da580000001 0x14faf2da58000000 0xffffffffc0000000 0xdffffffffc000000

def z951 : W := mkw 0x305000123006d6d0 0x8305000123006d6d 0xf07c603e300fffff 0xef07c603e300ffff

def z952 : W := mkw 0xc2047fff84949ff5 0x8c2047fff84949ff 0x40007fffc0000ff7 0x040007fffc0000ff

def z953 : W := mkw 0xc0dd08a880000000 0x0c0dd08a88000000 0xd1ff9fffc0000000 0x9d1ff9fffc000000

def z954 : W := mkw 0x305050123006c6c0 0x0305050123006c6c 0xf07c783e300fffff 0xef07c783e300ffff

def z955 : W := mkw 0x000082527ffdbff4 0x6000082527ffdbff 0x000000003fffffff 0x2000000003ffffff

def z956 : W := mkw 0x0200264036d00b64 0x00200264036d00b6 0x7f807fc03ff00ff7 0xf7f807fc03ff00ff

def z957 : W := mkw 0xc08d8afacc3cbcb0 0xac08d8afacc3cbcb 0xd19f9fffdc7c7c7d 0xbd19f9fffdc7c7c7

def z958 : W := mkw 0x4faba7c5cff92924 0x64faba7c5cff9292 0x0f8387c1cff00000 0x10f8387c1cff0000

def z959 : W := mkw 0xf05459bab006d6d1 0x8f05459bab006d6d 0xf07c79fe300fffff 0xef07c79fe300ffff

def z960 : W := mkw 0x3dfb800009292000 0x13dfb80000929200 0xbfff80003ffff008 0xfbfff80003ffff00

def z961 : W := mkw 0x0622261704848d80 0x00622261704848d8 0xee63e63fef8f8f86 0xfee63e63fef8f8f8

def z962 : W := mkw 0x000082527f7ffef2 0xa000082527f7ffef 0x000000003fffffff 0x2000000003ffffff

def z963 : W := mkw 0xf9dd59a8b2627253 0x9f9dd59a8b262725 0x119c19c010707079 0x0119c19c01070707

def z964 : W := mkw 0x44af08a580000000 0x044af08a58000000 0xd1ff9fffc0000000 0x9d1ff9fffc000000

def z965 : W := mkw 0x408d8af0cd3d3c30 0x2408d8af0cd3d3c3 0xd19f9ff1fffffc7d 0xbd19f9ff1fffffc7

def z966 : W := mkw 0xffff7dad80000001 0x1ffff7dad8000000 0xffffffffd0000c75 0xfffffffffd0000c7

def z967 : W := mkw 0x3dfbd0003b6b6242 0x13dfbd0003b6b624 0xbfff98003ffff079 0xfbfff98003ffff07

def z968 : W := mkw 0xffff7dad80001251 0x9ffff7dad8000125 0xffffffffc0000071 0xdffffffffc000007

def z969 : W := mkw 0xffaf7dad80000001 0x1ffaf7dad8000000 0x7f83ffffc0000000 0xd7f83ffffc000000

def z970 : W := mkw 0xb904583a324496d0 0x8b904583a324496d 0x7f80783e3ff00ff7 0xf7f80783e3ff00ff

def z971 : W := mkw 0x0622260705818980 0x4062226070581898 0xee63e63fef838f86 0xfee63e63fef838f8

def z972 : W := mkw 0xb954593a3006d6d0 0x8b954593a3006d6d 0xf1fc79fe300fffff 0xef1fc79fe300ffff

def z973 : W := mkw 0xb054583a3246d6d0 0x8b054583a3246d6d 0xf07c783e3fffffff 0xef07c783e3ffffff

def z974 : W := mkw 0x0622a6074d898980 0x40622a6074d89898 0xee63e63fef838382 0xdee63e63fef83838

def z975 : W := mkw 0x000082524fdd8da4 0x4000082524fdd8da 0x000000002fff8f86 0x2000000002fff8f8

def z976 : W := mkw 0x3b00774036d24b64 0x03b00774036d24b6 0x7f807fc03fffffff 0xf7f807fc03ffffff

def z977 : W := mkw 0xc2047ffac4949ff4 0xac2047ffac4949ff 0x40007fffc0000ff7 0x040007fffc0000ff

def z978 : W := mkw 0x408d8ae0cc383830 0x2408d8ae0cc38383 0x919f9fc1dc7c7079 0xb919f9fc1dc7c707

def z979 : W := mkw 0x3b00774006d00b64 0x03b00774006d00b6 0x7f807fc00ff00ff7 0xd7f807fc00ff00ff

def z980 : W := mkw 0x0622a6574dbdada0 0x60622a6574dbdada 0xee63e63fefff8f86 0xfee63e63fefff8f8

def z981 : W := mkw 0x0dfb80000b6b6002 0x10dfb80000b6b600 0xafff80002ffff008 0xfafff80002ffff00

def z982 : W := mkw 0x408d88e088383030 0x2408d88e08838303 0xd19f9ff1dc7c7079 0xbd19f9ff1dc7c707

def z983 : W := mkw 0x7ffb258580000001 0x17ffb25858000000 0xffffe7ffc0000000 0xdffffe7ffc000000

def z984 : W := mkw 0x3b00774576d00b64 0x43b00774576d00b6 0x7f807fc1fff00ff7 0xf7f807fc1fff00ff

def z985 : W := mkw 0x000082524d9d9db0 0x6000082524d9d9db 0x000000002f8f8ff7 0x2000000002f8f8ff

def z986 : W := mkw 0x408d8af2cc3cbcb0 0x2408d8af2cc3cbcb 0xd19fffffdc7c7fff 0xbd19fffffdc7c7ff

def z987 : W := mkw 0x0622a6174dadbd90 0x60622a6174dadbd9 0xee63e63fef8fff8e 0xfee63e63fef8fff8

def z988 : W := mkw 0x3dfb80003b6b6002 0x13dfb80003b6b600 0xffff8631fffff008 0xfffff8631fffff00

def z989 : W := mkw 0x000082527efefff4 0xa000082527efefff 0x000000003fffffff 0x2000000003ffffff

def z990 : W := mkw 0x7dfb8080bb6b6002 0x17dfb8080bb6b600 0xbfff87c1fffff008 0xfbfff87c1fffff00

def z991 : W := mkw 0x4fab258580000001 0x14fab25858000000 0x8fe387ffc0000000 0x18fe387ffc000000

def z992 : W := mkw 0xb054583a3006d6d0 0x8b054583a3006d6d 0xf1fc783e3c7fffff 0xff1fc783e3c7ffff

def z993 : W := mkw 0xcfaf2dad80000001 0x1cfaf2dad8000000 0x0f8387ffc0000000 0x10f8387ffc000000

def z994 : W := mkw 0x000082524c3efcb0 0xa000082524c3efcb 0x000000001c7ffc7d 0x2000000001c7ffc7

def z995 : W := mkw 0xffff7dadb0000241 0x1ffff7dadb000024 0xffffffffd0000071 0xdffffffffd000007

def z996 : W := mkw 0x0200774004900b64 0x00200774004900b6 0x7f807fc03ff00ff7 0xf7f807fc03ff00ff

def z997 : W := mkw 0x000408323006d6d0 0x8000408323006d6d 0xf07c783e300fffff 0xef07c783e300ffff

def z998 : W := mkw 0x3b00774536d00b64 0x03b00774536d00b6 0x7f807ffffff00ff7 0xf7f807ffffff00ff

def z999 : W := mkw 0x3dfbd0003b6b6002 0x13dfbd0003b6b600 0xfffff8003ffff008 0xffffff8003ffff00

def z1000 : W := mkw 0xffff7dadb3434003 0x1ffff7dadb343400 0xfffffffffff38000 0xffffffffffff3800

def z1001 : W := mkw 0x008982504c3c2c20 0x0008982504c3c2c2 0xd19f9ff1dc7c7c7d 0xbd19f9ff1dc7c7c7

def z1002 : W := mkw 0xb050501a3006d6d0 0x8b050501a3006d6d 0xb07c600e300fffff 0xeb07c600e300ffff

def z1003 : W := mkw 0xffff7dad80226003 0x1ffff7dad8022600 0xffffffffc0007008 0xdffffffffc000700

def z1004 : W := mkw 0x408d8ae0cc383830 0x2408d8ae0cc38383 0xd19f9ff1dc707079 0x9d19f9ff1dc70707

def z1005 : W := mkw 0x00048a704c1c1c30 0x000048a704c1c1c3 0xd19f9ff1dc7c7c7d 0xbd19f9ff1dc7c7c7

def z1006 : W := mkw 0xffff7dad80202001 0x1ffff7dad8020200 0xffffffffd0707008 0xdffffffffd070700

def z1007 : W := mkw 0xb954583a3246d6d2 0x9b954583a3246d6d 0xf07c783e300fffff 0xef07c783e300ffff

def z1008 : W := mkw 0x3b50774036d24b64 0x03b50774036d24b6 0x7f9c7fc03ff07fff 0xf7f9c7fc03ff07ff

def z1009 : W := mkw 0x408d8af0cc3c3c30 0x2408d8af0cc3c3c3 0x119f9fc1dc7c7c7d 0x3119f9fc1dc7c7c7

def z1010 : W := mkw 0xf6767dad80000001 0x0f6767dad8000000 0xfe7fffffc0000000 0xdfe7fffffc000000

def z1011 : W := mkw 0x305408323006d490 0x0305408323006d49 0xf07c783e300fffff 0xef07c783e300ffff

def z1012 : W := mkw 0x3b50774036d24b66 0x13b50774036d24b6 0x7f807fc03ff00ff7 0xf7f807fc03ff00ff

def z1013 : W := mkw 0xb054583a00049490 0x0b054583a0004949 0xf07c783e300fffff 0xef07c783e300ffff

def z1014 : W := mkw 0x3b00774036d00b64 0x03b00774036d00b6 0xffe07ffe3ff00ff7 0xfffe07ffe3ff00ff

def z1015 : W := mkw 0xf9dd59e8b2525275 0x9f9dd59e8b252527 0x119c19c010707079 0x0119c19c01070707

def z1016 : W := mkw 0xffff7dad80000001 0x1ffff7dad8000000 0xffffffffd00c7008 0xfffffffffd00c700

def z1017 : W := mkw 0xfbdd7dad80000001 0x1fbdd7dad8000000 0xd19fffffc0000000 0x9d19fffffc000000

def z1018 : W := mkw 0xffff7dadb2400001 0x1ffff7dadb240000 0xffffffffe3800000 0xdffffffffe380000

def z1019 : W := mkw 0x408d8af0cc3c3c30 0x2408d8af0cc3c3c3 0xd19f9ff1d07c7c7d 0x0d19f9ff1d07c7c7

def z1020 : W := mkw 0x408d8af0cc3c3c30 0x2408d8af0cc3c3c3 0xf1ff9ff1fc7ffc7d 0xff1ff9ff1fc7ffc7

def z1021 : W := mkw 0xffff7dad80000001 0x1ffff7dad8000000 0xafffe7ffc0000000 0x5afffe7ffc000000

def z1022 : W := mkw 0x7dfb8180bb6b6003 0x17dfb8180bb6b600 0xbfff81c03ffff008 0xfbfff81c03ffff00

def z1023 : W := mkw 0x042282124d0d8c80 0x0042282124d0d8c8 0xee63e63fef8f8f86 0xfee63e63fef8f8f8

def z1024 : W := mkw 0xffff7dadb2c00345 0x1ffff7dadb2c0034 0xfffffffffff00382 0xffffffffffff0038

def z1025 : W := mkw 0x0dab80003b6b6002 0x10dab80003b6b600 0x9f9f80003ffff008 0xb9f9f80003ffff00

def z1026 : W := mkw 0x408d8af2cdbdbdb0 0x6408d8af2cdbdbdb 0xf1ffffffffffffff 0xff1fffffffffffff

def z1027 : W := mkw 0xb054583a3006d6d0 0x8b054583a3006d6d 0xfe7c783e3f8fffff 0xffe7c783e3f8ffff

def z1028 : W := mkw 0xffff7dad80000001 0x1ffff7dad8000000 0x5f9fffffc0000000 0x15f9fffffc000000

def z1029 : W := mkw 0x7fff2ca580000000 0x17fff2ca58000000 0xffffffffc0000000 0xdffffffffc000000

def z1030 : W := mkw 0xc2047dad80000001 0x0c2047dad8000000 0xc003ffffc0000000 0x9c003ffffc000000

def z1031 : W := mkw 0xffff7dadb0024001 0x1ffff7dadb002400 0xffffffffe0038000 0xdffffffffe003800

def z1032 : W := mkw 0x0b00274036d00b64 0x00b00274036d00b6 0x5f801fc03ff00ff7 0xb5f801fc03ff00ff

def z1033 : W := mkw 0xb054583a3006d6d0 0x8b054583a3006d6d 0xe07c783e200fffff 0x4e07c783e200ffff

def z1034 : W := mkw 0xfb8d7dad80000001 0x0fb8d7dad8000000 0xff9fffffc0000000 0xdff9fffffc000000

def z1035 : W := mkw 0xffff7dadb2400241 0x1ffff7dadb240024 0xfffffffffff00ff7 0xffffffffffff00ff

def z1036 : W := mkw 0x3dfb80003b6b6002 0x13dfb80003b6b600 0x9fff80001ffff008 0x19fff80001ffff00

def z1037 : W := mkw 0xff767dad80000001 0x1ff767dad8000000 0xee63ffffc0000000 0xdee63ffffc000000

def z1038 : W := mkw 0xf9dd59e8b2726267 0x1f9dd59e8b272626 0x119c19c010707079 0x0119c19c01070707

def z1039 : W := mkw 0xfdff59ad80000001 0x1fdff59ad8000000 0xd1ff9fffc0000000 0x9d1ff9fffc000000

def z1040 : W := mkw 0x3900514032500264 0x0390051403250026 0x7f8079c03ff00ff7 0xf7f8079c03ff00ff

def z1041 : W := mkw 0xffff7dadb2400245 0x1ffff7dadb240024 0xffffffffc0000000 0xdffffffffc000000

def z1042 : W := mkw 0x408d8af0cc3c3c30 0x2408d8af0cc3c3c3 0x519f9ff1dc707c7d 0x1519f9ff1dc707c7

def z1043 : W := mkw 0xf4ff58ad80000001 0x1f4ff58ad8000000 0xf1ffffffc0000000 0xdf1ffffffc000000

def z1044 : W := mkw 0xc28d7dad80000001 0x0c28d7dad8000000 0xc01fffffc0000000 0x0c01fffffc000000

def z1045 : W := mkw 0x408982c0cc382820 0x2408982c0cc38282 0xd19f9fc1dc7c7c7d 0xbd19f9fc1dc7c7c7

def z1046 : W := mkw 0x30045832300496d0 0x030045832300496d 0xf07c783e300fffff 0xef07c783e300ffff

def z1047 : W := mkw 0xc4ff88bf892ff493 0x9c4ff88bf892ff49 0x807f803fc00ff008 0x0807f803fc00ff00

def z1048 : W := mkw 0x408d8af2cc3cbcb0 0x2408d8af2cc3cbcb 0xd19f9ff1fc7fffff 0xbd19f9ff1fc7ffff

def z1049 : W := mkw 0x0622240701818180 0x4062224070181818 0xae63e03fe3838382 0x4ae63e03fe383838

def z1050 : W := mkw 0x408d8af0cc3c3c30 0x2408d8af0cc3c3c3 0xff9f9ff1fffc7c7d 0xfff9f9ff1fffc7c7

def z1051 : W := mkw 0xffff7dadb2400001 0x1ffff7dadb240000 0xffffffffd0700000 0xdffffffffd070000

def z1052 : W := mkw 0xc2047effc4949ff0 0xec2047effc4949ff 0x40007fffc0000ff7 0x040007fffc0000ff

def z1053 : W := mkw 0xbb50774836d00b65 0x1bb50774836d00b6 0x7f807fc03ff00ff7 0xf7f807fc03ff00ff

def z1054 : W := mkw 0x408d88f0c83c3430 0x2408d88f0c83c343 0xd19f9ff1d07c7079 0x9d19f9ff1d07c707

def z1055 : W := mkw 0xb954583a3246d6d0 0x8b954583a3246d6d 0xf1fc783e307fffff 0xef1fc783e307ffff

def z1056 : W := mkw 0xc6ff7dad80000001 0x1c6ff7dad8000000 0xd1ffffffc0000000 0x9d1ffffffc000000

def z1057 : W := mkw 0x428d2ca580000000 0x0428d2ca58000000 0xd19fffffc0000000 0x9d19fffffc000000

def z1058 : W := mkw 0xc2047fffc4949db1 0x6c2047fffc4949db 0x40007fffc0000ff7 0x040007fffc0000ff

def z1059 : W := mkw 0xffff7dadb2c00345 0x1ffff7dadb2c0034 0xfffffffff3800ff7 0xffffffffff3800ff

def z1060 : W := mkw 0x0b00274006d00924 0x00b00274006d0092 0x7f807fc03ff00ff7 0xf7f807fc03ff00ff

def z1061 : W := mkw 0x0622a6574d9d8da0 0x40622a6574d9d8da 0xefe3e7ffefff8f86 0xfefe3e7ffefff8f8

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z0,z2,z3,z4,z5,z6]),(0,[z0,z8,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z9,z5,z6])],[(0,[z0,z10,z2,z3,z4,z5,z6]),(0,[z0,z11,z2,z3,z4,z5,z6]),(0,[z12,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z13,z6]),(0,[z0,z2,z3,z4,z14,z15,z6]),(0,[z0,z2,z3,z4,z16,z5,z6])],[(0,[z17,z18,z0,z3,z4,z5,z6]),(0,[z0,z2,z3,z19,z4,z5,z6]),(0,[z20,z0,z21,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z22,z6])],[(0,[z23,z0,z2,z3,z4,z5,z6]),(0,[z0,z24,z2,z3,z4,z5,z6]),(0,[z0,z25,z2,z4,z5,z26,z6]),(0,[z27,z0,z2,z3,z4,z5,z28])],[(0,[z0,z2,z4,z29,z30,z5,z6]),(0,[z0,z2,z3,z4,z5,z31,z6]),(0,[z32,z0,z2,z3,z4,z5,z6]),(0,[z27,z0,z2,z3,z4,z5,z33]),(0,[z0,z34,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z35,z6])],[(0,[z36,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z37,z6]),(0,[z0,z2,z3,z4,z5,z38,z6]),(0,[z0,z2,z3,z4,z5,z39,z6])],[(0,[z0,z2,z3,z4,z5,z40,z6]),(0,[z0,z41,z2,z3,z4,z5,z6]),(0,[z42,z0,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z43,z3,z4,z5,z6]),(0,[z0,z3,z44,z4,z5,z26,z6]),(0,[z45,z0,z2,z3,z4,z5,z6]),(0,[z0,z46,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z47]),(0,[z48,z0,z2,z3,z4,z5,z49])],[(0,[z0,z2,z3,z4,z5,z50,z6])],[(0,[z0,z2,z3,z4,z5,z51,z6]),(0,[z0,z2,z3,z4,z52,z5,z6]),(0,[z48,z0,z2,z3,z4,z5,z53])],[(0,[z23,z0,z2,z54,z4,z5,z6]),(0,[z55,z0,z2,z3,z4,z5,z6]),(0,[z0,z56,z2,z3,z4,z5,z57]),(0,[z0,z2,z3,z4,z5,z58,z6]),(0,[z0,z59,z2,z3,z4,z5,z6]),(0,[z27,z0,z2,z3,z5,z60,z6])],[(0,[z61,z0,z2,z3,z4,z5,z6]),(0,[z62,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z63,z5,z6]),(0,[z0,z2,z3,z64,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z65])],[(0,[z0,z2,z3,z4,z66,z5,z6]),(0,[z0,z2,z3,z67,z4,z5,z6]),(0,[z0,z2,z3,z68,z30,z5,z6]),(0,[z69,z0,z2,z3,z4,z5,z70])],[(0,[z0,z2,z3,z71,z4,z5,z6]),(0,[z0,z2,z3,z4,z72,z5,z6]),(1,[z17,z0,z3,z73,z5,z6])],[(0,[z0,z2,z3,z74,z4,z5,z6]),(0,[z75,z0,z2,z3,z4,z5,z6])]],
   [[(0,[z76,z0,z2,z3,z4,z5,z6]),(0,[z17,z0,z2,z3,z73,z5,z6]),(0,[z0,z2,z77,z3,z4,z5,z6])],[(0,[z0,z78,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z79,z6]),(0,[z0,z2,z3,z80,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z81,z6]),(0,[z0,z2,z3,z4,z82,z5,z6]),(0,[z0,z2,z3,z4,z5,z83,z6]),(0,[z84,z0,z2,z4,z85,z5,z6]),(0,[z0,z2,z3,z4,z5,z86,z6])],[(0,[z87,z0,z2,z3,z4,z5,z6]),(0,[z88,z0,z2,z3,z4,z5,z6]),(0,[z89,z90,z2,z3,z4,z5,z6]),(0,[z91,z0,z2,z3,z4,z5,z6])],[(0,[z69,z0,z2,z3,z92,z5,z6]),(0,[z93,z0,z2,z3,z4,z5,z6]),(0,[z94,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z5,z95]),(0,[z0,z2,z3,z4,z5,z96,z6]),(0,[z27,z0,z2,z3,z68,z5,z6]),(1,[z27,z0,z2,z3,z5,z60])],[(0,[z0,z2,z3,z4,z5,z97,z6]),(0,[z98,z0,z2,z3,z4,z5,z6]),(0,[z0,z99,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z100,z5,z6]),(0,[z101,z0,z2,z3,z4,z5,z6]),(0,[z0,z102,z2,z3,z4,z5,z6])],[(0,[z103,z69,z0,z2,z3,z4,z5]),(0,[z0,z2,z104,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z26,z15,z6]),(0,[z0,z105,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z106,z4,z5,z6]),(0,[z0,z2,z3,z107,z4,z5,z6]),(1,[z0,z2,z3,z108,z109,z6])],[(1,[z23,z2,z110,z4,z5,z6]),(0,[z0,z2,z3,z111,z4,z5,z6]),(0,[z0,z2,z3,z112,z5,z113,z6]),(0,[z90,z2,z3,z4,z114,z5,z6]),(0,[z0,z2,z3,z4,z5,z115,z6]),(0,[z0,z116,z2,z3,z4,z5,z95]),(0,[z0,z2,z3,z4,z5,z117,z6])]],
   [[(0,[z0,z118,z2,z3,z4,z5,z6]),(0,[z0,z119,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z120,z4,z5,z6]),(0,[z121,z0,z2,z3,z4,z5,z6])],[(0,[z122,z0,z2,z3,z4,z5,z6]),(1,[z123,z2,z3,z112,z5,z6]),(0,[z124,z0,z125,z2,z4,z5,z6])],[(0,[z0,z2,z3,z126,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z127,z6]),(0,[z0,z128,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z5,z129]),(1,[z0,z41,z3,z130,z5,z6]),(0,[z0,z2,z3,z4,z131,z5,z6]),(0,[z0,z2,z3,z4,z132,z5,z6]),(0,[z0,z2,z3,z133,z4,z5,z6])],[(0,[z134,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z135,z5,z6]),(1,[z0,z2,z3,z4,z5,z136]),(1,[z0,z2,z3,z4,z5,z137]),(0,[z0,z138,z2,z3,z4,z5,z6])],[(0,[z139,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z140,z4,z5,z6]),(0,[z0,z2,z3,z141,z4,z5,z6]),(0,[z0,z2,z3,z4,z142,z5,z6]),(0,[z143,z0,z2,z3,z4,z5,z6]),(0,[z144,z0,z2,z3,z4,z5,z6])],[(0,[z0,z145,z2,z3,z4,z5,z6]),(0,[z146,z0,z2,z3,z4,z5,z6]),(0,[z147,z0,z2,z3,z4,z5,z6]),(0,[z148,z0,z2,z3,z4,z5,z6]),(0,[z124,z20,z0,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z149,z6]),(0,[z0,z2,z3,z4,z5,z6,z150])],[(0,[z0,z2,z3,z30,z5,z113,z6]),(0,[z0,z2,z3,z4,z5,z6,z151]),(0,[z0,z116,z2,z3,z4,z5,z137]),(0,[z27,z152,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z153,z5,z6]),(0,[z0,z2,z3,z154,z4,z5,z6]),(0,[z0,z155,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z156,z5,z6]),(0,[z157,z0,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z158,z5,z6]),(0,[z159,z0,z2,z3,z4,z5,z6]),(0,[z160,z0,z2,z3,z4,z5,z6]),(0,[z161,z0,z2,z3,z4,z5,z6]),(0,[z0,z162,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z163,z4,z5,z6])],[(0,[z0,z2,z3,z164,z4,z5,z6]),(0,[z69,z0,z2,z3,z4,z5,z49]),(0,[z0,z165,z2,z3,z4,z5,z6])],[(0,[z166,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z4,z29,z5,z6]),(0,[z0,z2,z3,z4,z167,z5,z6]),(0,[z168,z27,z0,z2,z3,z4,z5])],[(0,[z0,z2,z3,z68,z112,z5,z6]),(1,[z89,z2,z3,z4,z169,z6]),(0,[z69,z0,z2,z3,z4,z5,z53]),(0,[z0,z170,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z171,z5,z6]),(0,[z0,z2,z3,z4,z5,z172,z6]),(0,[z0,z2,z3,z4,z5,z173,z6])],[(0,[z0,z2,z3,z4,z5,z174,z6]),(0,[z0,z175,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z176,z4,z5,z6]),(0,[z0,z177,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z178]),(0,[z0,z2,z3,z179,z180,z4,z5]),(0,[z181,z0,z2,z3,z4,z5,z6]),(0,[z0,z182,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z183]),(0,[z184,z0,z2,z3,z4,z5,z6])],[(0,[z69,z27,z0,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z185,z5,z6]),(0,[z0,z2,z3,z186,z4,z5,z6]),(0,[z187,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z188,z4,z5,z6]),(0,[z0,z189,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z190,z5,z6])],[(0,[z0,z2,z3,z4,z5,z191,z6]),(1,[z124,z20,z0,z4,z5,z6]),(1,[z192,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z193,z5,z6]),(0,[z0,z2,z3,z4,z194,z5,z6])]],
   [[(0,[z195,z0,z2,z3,z4,z30,z5]),(0,[z0,z2,z44,z4,z5,z15,z6]),(0,[z0,z2,z3,z196,z4,z5,z6]),(0,[z197,z0,z2,z3,z4,z5,z113]),(0,[z0,z2,z3,z4,z5,z198,z6]),(0,[z0,z2,z3,z4,z5,z199,z6])],[(0,[z200,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z201,z5,z6]),(0,[z0,z2,z3,z4,z5,z202,z6]),(0,[z0,z2,z3,z4,z5,z203,z6])],[(0,[z0,z2,z3,z4,z5,z204,z6]),(0,[z0,z2,z3,z4,z205,z30,z6]),(0,[z90,z0,z2,z3,z108,z4,z6]),(0,[z0,z2,z3,z4,z5,z206,z6])],[(0,[z207,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z208,z5,z6]),(0,[z209,z0,z2,z3,z4,z5,z6]),(0,[z123,z2,z3,z112,z4,z5,z6]),(0,[z0,z2,z3,z210,z4,z5,z6]),(0,[z124,z0,z2,z44,z4,z5,z6]),(0,[z0,z2,z3,z211,z4,z5,z6]),(0,[z0,z2,z3,z68,z4,z5,z28]),(0,[z0,z2,z3,z4,z5,z212,z6]),(1,[z0,z213,z2,z4,z214,z6])],[(0,[z215,z0,z2,z3,z4,z5,z6]),(0,[z216,z0,z2,z3,z4,z5,z6]),(1,[z217,z0,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z73,z5,z6]),(0,[z0,z2,z3,z68,z4,z5,z33]),(1,[z197,z0,z2,z3,z4,z5]),(0,[z0,z218,z2,z3,z4,z5,z6]),(0,[z0,z2,z219,z3,z4,z5,z6])],[(0,[z0,z220,z2,z3,z4,z5,z6]),(0,[z168,z0,z2,z3,z4,z5,z221])],[(0,[z69,z222,z2,z3,z4,z5,z6]),(0,[z0,z41,z2,z3,z4,z5,z223]),(0,[z0,z2,z3,z4,z224,z5,z6]),(0,[z0,z2,z3,z4,z225,z5,z6]),(1,[z0,z226,z3,z4,z5,z6])],[(0,[z168,z0,z2,z3,z4,z227,z6]),(0,[z0,z2,z3,z4,z228,z5,z6])]],
   [[(0,[z0,z2,z229,z3,z4,z5,z6]),(0,[z230,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z231,z4,z5,z6]),(0,[z0,z213,z2,z4,z214,z5,z6]),(0,[z0,z232,z2,z3,z4,z5,z6])],[(0,[z69,z0,z2,z3,z4,z5,z221]),(1,[z0,z25,z2,z4,z5,z6]),(1,[z0,z2,z3,z4,z5,z233])],[(0,[z84,z216,z0,z2,z4,z5,z6]),(0,[z0,z2,z3,z112,z5,z60,z6]),(0,[z0,z2,z3,z108,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z234]),(0,[z0,z2,z3,z4,z5,z235,z6])],[(0,[z0,z2,z3,z4,z236,z5,z6]),(0,[z0,z2,z3,z4,z5,z237,z6]),(0,[z0,z2,z3,z4,z5,z238,z6])],[(0,[z18,z0,z2,z3,z4,z5,z6]),(0,[z18,z0,z239,z3,z4,z5,z6]),(0,[z0,z2,z3,z3,z4,z5,z6]),(0,[z240,z0,z2,z3,z112,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z241]),(0,[z0,z2,z3,z4,z5,z242,z6])],[(0,[z0,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z243,z4,z5,z6]),(0,[z0,z244,z2,z3,z4,z5,z6]),(0,[z0,z2,z245,z3,z4,z5,z79]),(0,[z0,z2,z3,z4,z246,z5,z6])],[(0,[z247,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z108,z109,z5,z6])]],
   [[(0,[z222,z0,z2,z3,z4,z5,z248])],[(0,[z0,z2,z3,z4,z5,z249,z6]),(0,[z0,z213,z2,z3,z4,z214,z6])],[(0,[z0,z2,z2,z3,z4,z5,z6]),(0,[z217,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z250,z6]),(0,[z0,z251,z2,z3,z4,z5,z6]),(1,[z0,z105,z3,z4,z5,z28])],[(0,[z0,z2,z3,z4,z5,z6,z57]),(0,[z252,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z227,z5,z28]),(0,[z0,z2,z3,z108,z4,z113,z6]),(0,[z0,z253,z2,z3,z4,z5,z6]),(0,[z254,z0,z2,z3,z4,z5,z6])],[(0,[z0,z255,z2,z3,z4,z5,z6]),(0,[z17,z256,z2,z3,z4,z5,z6])],[(1,[z0,z2,z3,z4,z5,z223]),(1,[z48,z0,z2,z4,z5,z53])],[(0,[z0,z2,z3,z4,z5,z257,z6]),(0,[z168,z0,z2,z3,z4,z5,z6])],[(0,[z0,z3,z4,z258,z30,z5,z6]),(0,[z0,z2,z3,z4,z259,z114,z5]),(0,[z0,z2,z3,z4,z5,z137,z6]),(0,[z0,z2,z3,z4,z260,z5,z6]),(0,[z0,z261,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z262,z221])]],
   [[(0,[z122,z0,z2,z3,z180,z4,z5]),(0,[z27,z0,z2,z3,z4,z262,z5])],[(0,[z0,z2,z3,z4,z263,z5,z6]),(0,[z0,z2,z3,z264,z4,z5,z6]),(0,[z265,z0,z2,z3,z4,z5,z6])],[(0,[z0,z266,z2,z3,z4,z5,z6]),(0,[z69,z0,z2,z3,z4,z5,z6]),(0,[z0,z267,z2,z3,z4,z5,z6])],[(0,[z90,z0,z2,z3,z4,z5,z6]),(0,[z20,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z227,z6,z221])],[(0,[z0,z2,z3,z4,z268,z5,z6]),(0,[z269,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z270,z4,z5,z6])],[(1,[z216,z56,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z271,z6]),(0,[z0,z272,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z273,z6])],[(0,[z89,z0,z2,z3,z4,z114,z6]),(0,[z0,z2,z3,z4,z5,z28,z49]),(0,[z0,z2,z3,z4,z5,z274,z6]),(0,[z0,z275,z2,z3,z4,z5,z6])],[(1,[z122,z0,z2,z3,z4,z5]),(0,[z0,z192,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z276,z3,z4,z5,z6]),(0,[z222,z0,z2,z3,z4,z227,z5])],[(0,[z0,z2,z3,z4,z5,z277,z6]),(0,[z0,z2,z278,z3,z4,z5,z6]),(0,[z0,z2,z3,z279,z4,z5,z6])],[(0,[z0,z2,z3,z280,z4,z5,z6]),(1,[z0,z2,z4,z281,z5,z6]),(0,[z103,z0,z105,z3,z4,z5,z6]),(0,[z103,z0,z2,z3,z4,z5,z6]),(0,[z168,z0,z2,z3,z68,z4,z5])],[(0,[z282,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z283,z4,z5,z6]),(0,[z284,z0,z2,z3,z4,z5,z6]),(0,[z285,z0,z2,z3,z4,z5,z6]),(0,[z286,z0,z2,z3,z4,z5,z6])],[(1,[z195,z0,z2,z3,z4,z5]),(0,[z89,z0,z2,z3,z142,z5,z6]),(1,[z222,z2,z3,z4,z5,z248]),(0,[z287,z0,z2,z3,z4,z5,z6]),(0,[z27,z0,z2,z3,z4,z5,z60])],[(0,[z216,z56,z2,z3,z4,z5,z6]),(0,[z89,z2,z3,z4,z5,z169,z6]),(0,[z0,z2,z3,z4,z5,z33,z49]),(0,[z0,z2,z3,z4,z288,z5,z6]),(0,[z0,z2,z3,z4,z5,z289,z6]),(0,[z290,z0,z2,z3,z108,z5,z6]),(0,[z0,z2,z3,z4,z5,z291,z6])],[(0,[z89,z0,z2,z3,z108,z4,z6]),(0,[z0,z292,z2,z3,z4,z5,z6]),(0,[z69,z0,z2,z3,z68,z4,z5]),(0,[z293,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z294,z4,z5,z6])],[(0,[z89,z0,z2,z3,z71,z5,z6]),(0,[z0,z2,z3,z295,z4,z5,z6]),(0,[z0,z296,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z6,z297]),(0,[z222,z0,z105,z2,z3,z4,z5]),(0,[z17,z0,z3,z4,z73,z5,z6]),(0,[z0,z125,z2,z4,z5,z15,z6]),(0,[z0,z2,z3,z4,z298,z5,z6])],[(0,[z0,z299,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z300,z5,z6])],[(0,[z0,z21,z2,z3,z4,z301,z6]),(0,[z124,z0,z302,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z303,z5,z6]),(0,[z0,z2,z304,z3,z4,z5,z49]),(0,[z0,z2,z4,z5,z53,z6,z49]),(1,[z290,z0,z2,z3,z113,z6]),(0,[z0,z305,z2,z3,z4,z5,z6])],[],[(0,[z0,z2,z3,z4,z306,z5,z6]),(0,[z0,z2,z304,z3,z4,z5,z53])],[(0,[z0,z2,z3,z4,z258,z5,z6]),(0,[z307,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z308,z6]),(1,[z69,z2,z3,z4,z5,z70]),(0,[z0,z2,z3,z4,z5,z309,z6])],[(0,[z310,z0,z3,z180,z4,z5,z6]),(0,[z0,z56,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z311,z6])]],
   [[(0,[z312,z0,z2,z3,z4,z5,z6]),(0,[z90,z0,z2,z3,z4,z169,z6]),(0,[z0,z2,z3,z4,z5,z313,z6])],[(0,[z314,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z315,z6])],[(0,[z123,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z316,z6]),(0,[z0,z21,z2,z4,z214,z5,z6]),(0,[z0,z2,z4,z281,z5,z26,z6]),(0,[z317,z0,z2,z3,z4,z5,z6])],[(0,[z318,z0,z2,z3,z4,z5,z6]),(0,[z0,z56,z2,z3,z4,z5,z129]),(0,[z0,z2,z319,z3,z4,z5,z6])],[(0,[z23,z0,z56,z2,z4,z5,z6]),(0,[z320,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z321,z5,z6]),(0,[z322,z0,z2,z3,z4,z5,z6])],[(0,[z69,z0,z2,z3,z323,z5,z6]),(0,[z0,z2,z3,z4,z5,z53,z28]),(0,[z0,z2,z3,z4,z5,z33,z221]),(0,[z0,z213,z2,z3,z4,z15,z6]),(0,[z290,z0,z2,z3,z4,z109,z6])],[(0,[z0,z2,z3,z4,z5,z6,z324]),(0,[z325,z0,z2,z3,z4,z5,z6]),(0,[z17,z0,z2,z3,z4,z5,z6]),(0,[z326,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z53,z33])],[(0,[z0,z2,z327,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z328,z5,z6])]],
   [[(0,[z329,z0,z2,z3,z4,z5,z6]),(0,[z330,z0,z2,z3,z4,z5,z6])],[(0,[z331,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z304,z4,z5,z6,z49])],[(0,[z332,z0,z2,z3,z4,z5,z6]),(0,[z333,z0,z2,z3,z4,z5,z6]),(0,[z334,z0,z2,z3,z4,z5,z6]),(0,[z0,z116,z3,z4,z5,z26,z6]),(0,[z0,z2,z3,z4,z5,z335,z6])],[(0,[z240,z2,z3,z4,z30,z5,z6]),(0,[z336,z0,z2,z3,z4,z5,z6]),(0,[z337,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z262,z5,z221])],[(0,[z0,z2,z3,z4,z338,z5,z6]),(0,[z339,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z340,z4,z5,z6]),(0,[z0,z213,z125,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z173,z113]),(0,[z0,z2,z3,z341,z4,z5,z6])],[(1,[z18,z3,z180,z4,z5,z6]),(0,[z342,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z343,z6]),(0,[z0,z2,z3,z4,z344,z5,z6]),(0,[z0,z2,z3,z345,z4,z5,z6]),(0,[z0,z21,z2,z3,z4,z346,z6]),(0,[z347,z0,z2,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z33,z6,z28]),(0,[z84,z0,z2,z3,z54,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z348])],[(0,[z0,z2,z3,z4,z349,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z350]),(0,[z0,z2,z3,z4,z5,z6,z49]),(0,[z0,z351,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z352,z5,z6]),(0,[z353,z0,z2,z3,z4,z5,z6]),(0,[z84,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z354,z6]),(0,[z0,z2,z3,z68,z4,z262,z5])]],
   [[(0,[z56,z2,z3,z110,z4,z5,z6]),(0,[z355,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z356,z5,z6])],[(0,[z0,z2,z3,z4,z357,z5,z6]),(0,[z0,z358,z2,z3,z4,z5,z6]),(0,[z359,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z360,z5,z6]),(1,[z0,z2,z3,z4,z153,z5]),(0,[z0,z2,z3,z4,z5,z361,z6])],[(0,[z0,z125,z2,z3,z4,z5,z362])],[(0,[z363,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z68,z5,z348])],[(0,[z0,z364,z2,z3,z4,z5,z6]),(0,[z84,z0,z2,z245,z4,z5,z6]),(0,[z365,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z68,z5,z6,z348])],[(0,[z310,z239,z2,z3,z4,z5,z6]),(0,[z334,z0,z2,z3,z4,z30,z6]),(0,[z0,z366,z116,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z367,z6]),(0,[z0,z2,z3,z4,z368,z5,z6])],[(0,[z0,z2,z3,z4,z114,z5,z369]),(0,[z0,z2,z3,z4,z370,z5,z6]),(0,[z0,z2,z3,z4,z5,z33,z6]),(0,[z0,z371,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z372,z4,z5,z6])],[(0,[z0,z373,z2,z3,z4,z5,z6]),(0,[z374,z0,z2,z3,z4,z5,z6]),(0,[z17,z192,z2,z3,z4,z5,z6]),(0,[z375,z0,z2,z3,z4,z5,z6])]],
   [[(0,[z376,z0,z2,z3,z4,z5,z6]),(0,[z0,z377,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z227,z5,z49]),(0,[z378,z0,z2,z3,z4,z5,z6])],[(0,[z195,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z379,z6]),(0,[z0,z2,z3,z4,z380,z5,z6])],[(0,[z0,z2,z3,z381,z4,z5,z6]),(0,[z0,z382,z2,z3,z4,z5,z6]),(0,[z383,z0,z2,z3,z4,z5,z6])],[(0,[z384,z0,z2,z3,z4,z5,z6]),(0,[z0,z385,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z386,z4,z5,z6]),(0,[z387,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z44,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z388,z6]),(0,[z0,z2,z245,z3,z54,z5,z6]),(0,[z0,z275,z125,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z389,z6]),(0,[z0,z2,z304,z3,z4,z5,z6]),(0,[z0,z390,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z68,z4,z5,z60])],[(0,[z0,z2,z3,z4,z391,z5,z6]),(1,[z0,z116,z3,z4,z26,z6]),(0,[z0,z2,z3,z4,z392,z5,z6]),(0,[z0,z2,z3,z4,z262,z5,z6])],[(0,[z0,z393,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z142,z5,z6]),(0,[z0,z2,z245,z3,z4,z5,z6])],[(0,[z216,z0,z2,z54,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z394,z6]),(0,[z0,z3,z130,z4,z73,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z395]),(0,[z396,z0,z2,z3,z4,z5,z6]),(0,[z0,z397,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z221])],[(0,[z398,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z70,z6]),(0,[z0,z302,z3,z44,z4,z5,z6]),(0,[z0,z2,z3,z4,z399,z5,z6]),(0,[z400,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z401]),(0,[z0,z2,z3,z4,z227,z262,z5])]],
   [[(1,[z0,z2,z3,z71,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z402]),(0,[z0,z2,z3,z4,z403,z5,z6]),(0,[z168,z0,z2,z3,z4,z262,z6])],[(0,[z404,z0,z2,z3,z4,z5,z6]),(0,[z124,z0,z3,z4,z5,z26,z6]),(0,[z0,z2,z405,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z362,z6])],[(0,[z240,z123,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z4,z5,z6]),(1,[z0,z2,z3,z4,z5,z369]),(0,[z406,z0,z2,z3,z4,z5,z6])],[(0,[z222,z2,z3,z4,z30,z5,z6]),(0,[z0,z2,z3,z108,z30,z5,z6]),(0,[z0,z2,z54,z4,z85,z5,z6]),(0,[z0,z213,z2,z3,z4,z5,z6]),(0,[z27,z0,z2,z3,z4,z5,z348])],[(0,[z0,z407,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z30,z5,z60,z6]),(0,[z20,z0,z3,z44,z4,z5,z6]),(0,[z0,z3,z4,z14,z5,z26,z6]),(0,[z27,z0,z2,z3,z4,z5,z49]),(0,[z0,z2,z408,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z259,z5,z6]),(0,[z0,z2,z3,z409,z4,z5,z6]),(0,[z0,z2,z3,z4,z410,z5,z6]),(0,[z0,z105,z2,z3,z4,z5,z28]),(0,[z411,z0,z2,z3,z4,z5,z6])],[(0,[z17,z310,z0,z3,z4,z5,z6]),(0,[z0,z412,z2,z3,z4,z5,z6]),(0,[z0,z105,z2,z3,z4,z5,z33]),(0,[z103,z0,z3,z4,z5,z33,z6]),(0,[z27,z0,z2,z3,z4,z5,z53]),(0,[z0,z2,z413,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z414,z6])],[(0,[z415,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z416,z6]),(0,[z417,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z418,z5,z6]),(0,[z0,z419,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z54,z4,z5,z6]),(0,[z0,z2,z3,z4,z109,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z6,z420]),(1,[z0,z2,z3,z4,z301,z6]),(0,[z0,z2,z3,z4,z5,z6,z421])],[(0,[z0,z2,z3,z4,z5,z422,z6]),(0,[z0,z2,z3,z423,z4,z5,z6])],[(0,[z424,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z425,z5,z6])],[(0,[z69,z2,z3,z4,z5,z70,z6]),(0,[z0,z2,z3,z4,z5,z26,z6]),(0,[z0,z2,z3,z4,z426,z5,z6])],[(1,[z310,z239,z3,z4,z5,z6]),(0,[z216,z0,z56,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z29,z5,z6]),(0,[z0,z2,z3,z4,z5,z346,z6])],[(0,[z0,z2,z3,z4,z5,z6,z427]),(0,[z0,z2,z3,z4,z428,z5,z6]),(1,[z0,z366,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z95])],[(0,[z429,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z430,z5,z6]),(0,[z431,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z432,z6])],[(0,[z433,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z5,z57]),(0,[z434,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z6]),(0,[z0,z2,z3,z4,z5,z6,z435]),(0,[z0,z2,z3,z4,z5,z436,z6]),(0,[z0,z2,z3,z109,z5,z113,z6])]],
   [[(0,[z239,z2,z3,z180,z4,z5,z6]),(0,[z0,z2,z3,z437,z4,z5,z6]),(0,[z310,z2,z3,z4,z30,z5,z6]),(0,[z0,z2,z3,z4,z438,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z439]),(0,[z222,z2,z3,z4,z5,z6,z248]),(0,[z440,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z441,z4,z5,z6]),(0,[z0,z2,z3,z442,z4,z5,z6])],[(0,[z0,z2,z443,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z444,z5,z6]),(0,[z445,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z446,z6])],[(0,[z0,z447,z2,z3,z4,z5,z6]),(0,[z0,z448,z2,z3,z4,z5,z6]),(1,[z0,z275,z3,z4,z5,z6]),(0,[z0,z125,z2,z3,z4,z5,z395])],[(0,[z0,z449,z2,z3,z4,z5,z6]),(0,[z69,z0,z2,z3,z4,z5,z248]),(0,[z0,z2,z3,z4,z5,z6,z136]),(0,[z0,z2,z3,z4,z5,z6,z450]),(0,[z0,z366,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z451,z5,z6]),(0,[z452,z0,z2,z3,z4,z5,z6])],[(0,[z103,z222,z0,z2,z3,z4,z5]),(0,[z27,z189,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z453,z6])],[(0,[z89,z290,z0,z2,z3,z4,z6]),(0,[z454,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z455,z4,z5,z6])]],
   [[(0,[z0,z2,z245,z3,z4,z5,z233])],[(0,[z18,z0,z3,z180,z4,z5,z6]),(0,[z0,z2,z3,z108,z112,z5,z6]),(0,[z0,z2,z3,z4,z456,z5,z6]),(0,[z457,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z227,z5,z6])],[(0,[z0,z2,z458,z3,z4,z5,z6]),(0,[z0,z2,z3,z459,z4,z5,z6]),(0,[z0,z41,z2,z3,z4,z5,z277]),(0,[z0,z2,z3,z4,z5,z460,z6]),(0,[z0,z2,z3,z461,z4,z5,z6])],[(0,[z462,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z463,z6]),(0,[z240,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z346,z6]),(1,[z0,z2,z464,z4,z5,z6])],[(0,[z465,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z466,z6]),(0,[z0,z2,z3,z4,z5,z467,z6]),(0,[z0,z2,z468,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z5,z79]),(0,[z0,z2,z3,z4,z469,z5,z6])],[(0,[z18,z2,z3,z180,z4,z5,z6]),(1,[z90,z2,z3,z4,z114,z6]),(0,[z0,z2,z3,z4,z323,z5,z6]),(0,[z0,z116,z2,z3,z4,z26,z6]),(0,[z470,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z226,z3,z4,z5,z6])],[(0,[z0,z2,z3,z180,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z471,z6]),(0,[z2,z3,z4,z30,z5,z70,z6]),(0,[z472,z0,z2,z3,z4,z5,z6]),(0,[z0,z116,z2,z464,z4,z5,z6]),(0,[z0,z473,z2,z3,z4,z5,z6])],[(0,[z0,z474,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z475,z6]),(0,[z476,z0,z2,z3,z4,z5,z6]),(1,[z152,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z477,z3,z4,z5,z6]),(0,[z2,z3,z4,z114,z5,z169,z6]),(0,[z478,z0,z2,z3,z4,z5,z6]),(0,[z168,z0,z2,z3,z4,z227,z5])],[(0,[z479,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z480,z4,z5,z6]),(0,[z0,z2,z3,z481,z4,z5,z6]),(0,[z482,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z483]),(0,[z20,z0,z213,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z484,z5,z6])],[(0,[z123,z2,z3,z4,z5,z70,z6]),(0,[z290,z0,z2,z3,z4,z113,z6]),(0,[z0,z2,z3,z4,z5,z485,z6])],[(0,[z69,z0,z2,z3,z4,z227,z5]),(0,[z0,z116,z2,z3,z4,z14,z6]),(0,[z0,z125,z2,z3,z4,z5,z6])],[(0,[z0,z486,z2,z3,z4,z5,z6]),(0,[z27,z222,z0,z2,z3,z4,z5]),(0,[z487,z0,z2,z3,z4,z5,z6]),(0,[z0,z125,z2,z3,z4,z214,z6]),(0,[z27,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z488,z4,z5,z6]),(0,[z0,z2,z489,z3,z4,z5,z6])],[(0,[z490,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z491,z5,z6]),(0,[z0,z125,z21,z2,z4,z5,z6])]],
   [[(1,[z0,z2,z3,z4,z5,z173])],[(0,[z0,z2,z3,z492,z4,z5,z6]),(1,[z0,z2,z3,z4,z5,z277]),(0,[z0,z2,z3,z4,z5,z6,z493]),(1,[z0,z2,z3,z4,z5,z362])],[(0,[z84,z23,z0,z2,z4,z5,z6]),(0,[z0,z2,z3,z494,z4,z5,z6]),(0,[z124,z0,z2,z4,z214,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z233]),(0,[z0,z2,z3,z68,z4,z5,z348]),(0,[z0,z495,z2,z3,z4,z5,z6])],[(0,[z18,z310,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z496,z5,z6]),(0,[z0,z2,z3,z4,z497,z5,z6]),(0,[z123,z0,z2,z3,z30,z5,z6]),(0,[z0,z2,z3,z68,z4,z5,z49]),(0,[z0,z2,z3,z498,z4,z5,z6])],[(0,[z0,z499,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z205,z6]),(0,[z0,z2,z3,z4,z5,z500,z6]),(0,[z2,z3,z4,z5,z70,z6,z248]),(0,[z69,z0,z105,z2,z3,z4,z5]),(0,[z501,z0,z2,z3,z4,z5,z6]),(0,[z197,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z502,z5,z6])],[(0,[z0,z503,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z92,z5,z6]),(0,[z0,z2,z3,z92,z4,z5,z6]),(0,[z0,z21,z2,z3,z4,z5,z6]),(0,[z0,z41,z2,z3,z130,z5,z6]),(0,[z0,z2,z3,z68,z4,z5,z53])],[(0,[z2,z3,z180,z4,z30,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z504]),(0,[z290,z90,z0,z2,z3,z4,z6]),(0,[z505,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z506,z5,z6])],[(0,[z0,z2,z3,z507,z4,z5,z6]),(0,[z0,z2,z3,z508,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z509,z6]),(0,[z48,z0,z2,z4,z5,z53,z6])]],
   [[(0,[z0,z239,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z510,z5,z6]),(0,[z0,z21,z2,z3,z4,z5,z235]),(0,[z0,z2,z3,z4,z511,z5,z6]),(0,[z0,z2,z3,z4,z5,z512,z6]),(0,[z0,z2,z3,z4,z5,z513,z6])],[(0,[z0,z2,z3,z514,z4,z5,z6]),(1,[z0,z2,z3,z4,z259,z5]),(0,[z0,z2,z3,z4,z214,z26,z6]),(0,[z515,z0,z2,z3,z4,z5,z6]),(0,[z516,z0,z2,z3,z4,z5,z6]),(0,[z517,z0,z2,z3,z4,z5,z6])],[(0,[z89,z0,z2,z3,z4,z5,z6]),(0,[z0,z21,z2,z3,z4,z5,z136]),(0,[z518,z0,z2,z3,z4,z5,z6])],[],[(0,[z0,z2,z3,z4,z5,z519,z6]),(0,[z520,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z281,z5,z6]),(0,[z0,z2,z3,z521,z4,z5,z6])],[],[(0,[z181,z0,z3,z4,z30,z5,z6]),(0,[z124,z0,z21,z3,z4,z5,z6]),(0,[z0,z2,z3,z522,z4,z5,z6]),(0,[z523,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z223])],[(1,[z84,z0,z2,z85,z5,z6]),(0,[z0,z2,z3,z4,z524,z5,z6])]],
   [[(0,[z525,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z214,z14,z6]),(0,[z0,z2,z3,z4,z5,z526,z6])],[(0,[z527,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z528]),(0,[z0,z2,z3,z4,z5,z529,z6]),(0,[z0,z530,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z531,z5,z6])],[(0,[z0,z2,z3,z4,z5,z532,z6]),(0,[z0,z2,z3,z4,z5,z221,z28])],[(0,[z0,z533,z2,z3,z4,z5,z6]),(1,[z103,z0,z3,z4,z5,z33]),(0,[z0,z2,z3,z4,z227,z5,z53]),(0,[z0,z2,z3,z4,z534,z5,z6])],[(0,[z216,z23,z2,z3,z4,z5,z6]),(0,[z0,z25,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z535,z5,z6])],[(0,[z0,z2,z3,z4,z536,z5,z6]),(0,[z537,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z538,z3,z4,z5,z6]),(0,[z0,z2,z3,z5,z60,z6,z348]),(0,[z0,z2,z539,z3,z4,z5,z6])]],
   [[(0,[z310,z0,z3,z130,z4,z5,z6])],[(0,[z0,z2,z3,z540,z4,z5,z6]),(0,[z123,z0,z2,z3,z112,z5,z6]),(0,[z222,z0,z2,z3,z4,z5,z70]),(0,[z0,z213,z2,z44,z4,z5,z6]),(0,[z0,z41,z2,z3,z73,z5,z6]),(0,[z541,z0,z2,z3,z4,z5,z6])],[(0,[z123,z2,z3,z180,z4,z5,z6]),(0,[z542,z0,z2,z3,z4,z5,z6]),(0,[z0,z543,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z108,z4,z109,z6])],[(0,[z0,z2,z3,z4,z5,z544,z6])],[(0,[z0,z2,z3,z4,z5,z545,z6]),(0,[z0,z2,z3,z4,z5,z546,z6]),(0,[z0,z547,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z214,z5,z15,z6]),(0,[z0,z2,z3,z4,z5,z548,z6])],[(0,[z23,z2,z3,z110,z4,z5,z6])],[(0,[z23,z0,z2,z110,z4,z5,z6]),(0,[z0,z2,z549,z3,z4,z5,z6])],[(0,[z89,z0,z2,z3,z4,z169,z6]),(0,[z0,z2,z245,z54,z4,z5,z6])]],
   [[(0,[z550,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z551,z5,z6])],[(0,[z552,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z553,z5,z6]),(0,[z0,z2,z3,z4,z554,z5,z6]),(0,[z0,z302,z2,z3,z4,z14,z6]),(0,[z555,z0,z2,z3,z4,z5,z6]),(0,[z0,z125,z2,z3,z4,z15,z6]),(0,[z0,z2,z3,z4,z5,z556,z6])],[(0,[z256,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z5,z395]),(0,[z152,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z30,z5,z6]),(0,[z0,z2,z3,z4,z557,z5,z6]),(1,[z189,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z112,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z5,z6]),(0,[z17,z0,z41,z3,z4,z5,z6]),(0,[z0,z41,z3,z130,z4,z5,z6]),(0,[z0,z2,z3,z558,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z559,z6]),(0,[z0,z560,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z68,z4,z5,z6])],[(0,[z0,z561,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z562,z4,z5,z6])],[(0,[z563,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z564,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z565,z5,z6]),(0,[z0,z2,z3,z4,z566,z5,z6])],[(0,[z0,z2,z3,z4,z114,z5,z6]),(0,[z0,z2,z567,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z568])]],
   [[(0,[z0,z2,z3,z569,z4,z5,z6]),(0,[z217,z0,z2,z4,z30,z5,z6]),(0,[z0,z2,z3,z4,z5,z570,z6]),(0,[z0,z2,z3,z4,z5,z6,z571]),(0,[z572,z0,z2,z3,z4,z5,z6]),(0,[z0,z573,z2,z3,z4,z5,z6]),(0,[z0,z2,z574,z3,z4,z5,z6]),(0,[z575,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z576,z5,z6]),(0,[z0,z2,z3,z4,z577,z5,z6]),(0,[z578,z0,z2,z3,z4,z5,z6])],[(0,[z0,z579,z2,z3,z4,z5,z6]),(0,[z0,z105,z3,z4,z5,z6,z28]),(0,[z0,z2,z3,z4,z5,z580,z6])],[(0,[z0,z2,z3,z4,z5,z581,z6]),(0,[z582,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z304,z4,z5,z49])],[(1,[z181,z0,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z583,z6]),(0,[z0,z2,z3,z584,z4,z5,z6])],[(0,[z585,z0,z2,z3,z4,z5,z6]),(0,[z586,z0,z2,z3,z4,z5,z6]),(0,[z222,z0,z2,z3,z4,z5,z49]),(0,[z84,z0,z2,z3,z85,z5,z6]),(0,[z0,z2,z3,z4,z5,z113,z6])],[(0,[z0,z2,z3,z587,z4,z5,z6]),(0,[z588,z0,z2,z3,z4,z5,z6]),(0,[z0,z589,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z590,z6]),(0,[z591,z0,z2,z3,z4,z5,z6]),(0,[z592,z0,z2,z3,z4,z5,z6]),(0,[z593,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z594]),(0,[z222,z0,z2,z3,z4,z5,z53]),(0,[z0,z2,z3,z4,z595,z5,z6])]],
   [[(0,[z596,z0,z2,z3,z4,z5,z6])],[(0,[z597,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z598]),(0,[z0,z2,z3,z4,z5,z6,z248]),(0,[z0,z2,z3,z4,z599,z5,z6]),(0,[z0,z2,z3,z4,z600,z5,z6])],[(1,[z0,z21,z44,z4,z5,z6]),(0,[z0,z601,z2,z3,z4,z5,z6]),(0,[z0,z602,z2,z3,z4,z5,z6])],[(1,[z0,z2,z3,z4,z5,z6]),(0,[z0,z603,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z604,z6]),(0,[z605,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z606,z6]),(0,[z607,z0,z2,z3,z4,z5,z6])],[(0,[z222,z123,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z608,z6]),(0,[z0,z2,z3,z609,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z610,z6]),(0,[z611,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z612,z6]),(0,[z290,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z153,z30,z5]),(0,[z0,z2,z3,z4,z301,z5,z6]),(1,[z0,z2,z3,z4,z5,z235]),(0,[z0,z116,z2,z3,z4,z5,z6]),(1,[z0,z2,z245,z54,z5,z6])],[(0,[z0,z2,z613,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z614,z5,z6]),(0,[z0,z2,z3,z4,z5,z615,z6]),(0,[z0,z2,z3,z4,z5,z616,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z6,z617]),(0,[z0,z2,z3,z4,z618,z5,z6]),(0,[z0,z2,z3,z4,z5,z619,z6]),(0,[z0,z620,z2,z3,z4,z5,z6])],[(1,[z240,z2,z3,z30,z5,z6]),(0,[z0,z2,z3,z4,z5,z169,z6]),(0,[z0,z2,z3,z4,z5,z621,z6]),(0,[z622,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z623,z5,z6]),(0,[z0,z2,z3,z4,z5,z624,z6])],[(0,[z0,z2,z3,z625,z4,z5,z6]),(0,[z0,z2,z3,z4,z626,z5,z6]),(0,[z0,z2,z627,z3,z4,z5,z6]),(0,[z0,z628,z2,z3,z4,z5,z6])],[(0,[z124,z20,z0,z3,z4,z5,z6]),(0,[z0,z2,z629,z3,z4,z5,z6]),(0,[z0,z2,z245,z3,z85,z5,z6]),(0,[z0,z2,z3,z4,z630,z5,z6])],[(0,[z240,z0,z2,z3,z30,z5,z6]),(0,[z0,z2,z3,z4,z205,z5,z6]),(0,[z0,z2,z631,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z632,z5,z6]),(0,[z633,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z634,z5,z6]),(0,[z222,z0,z2,z3,z4,z5,z221]),(0,[z0,z302,z116,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z14,z5,z6]),(0,[z0,z2,z3,z4,z635,z5,z6])],[(0,[z0,z636,z2,z3,z4,z5,z6]),(0,[z0,z21,z3,z44,z4,z5,z6]),(0,[z0,z2,z3,z4,z637,z5,z6])],[(0,[z0,z638,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z639,z4,z5,z6]),(0,[z90,z0,z2,z3,z4,z114,z6]),(0,[z640,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z641])]],
   [[(0,[z0,z642,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z85,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z643])],[(0,[z0,z644,z2,z3,z4,z5,z6]),(0,[z0,z302,z3,z4,z14,z5,z6]),(1,[z0,z125,z2,z4,z15,z6]),(0,[z0,z2,z3,z645,z4,z5,z6])],[(0,[z646,z0,z2,z3,z4,z5,z6]),(0,[z310,z123,z2,z3,z4,z5,z6]),(0,[z2,z3,z112,z4,z30,z5,z6]),(0,[z0,z2,z3,z4,z647,z5,z6]),(0,[z0,z648,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z649,z4,z5,z6]),(0,[z0,z650,z2,z3,z4,z5,z6]),(0,[z0,z21,z2,z44,z4,z5,z6]),(0,[z0,z2,z3,z651,z4,z5,z6]),(0,[z0,z652,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z262,z6,z221])],[(0,[z0,z2,z3,z4,z653,z5,z6]),(0,[z0,z2,z3,z4,z5,z129,z6]),(0,[z0,z2,z654,z3,z4,z5,z6]),(0,[z655,z0,z2,z3,z4,z5,z6])],[(0,[z656,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z53,z221]),(0,[z290,z0,z2,z3,z5,z113,z6])],[(0,[z216,z0,z2,z110,z4,z5,z6]),(0,[z0,z657,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z658,z5,z6]),(0,[z48,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z659,z6])],[(0,[z0,z2,z3,z4,z660,z5,z6]),(0,[z0,z2,z3,z4,z5,z661,z6]),(0,[z0,z662,z2,z3,z4,z5,z6]),(0,[z663,z0,z2,z3,z4,z5,z6]),(0,[z0,z664,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z665,z6]),(0,[z0,z2,z3,z666,z4,z5,z6]),(0,[z0,z2,z3,z667,z4,z5,z6]),(0,[z0,z668,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z60,z6])],[(1,[z334,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z6,z669]),(0,[z0,z2,z3,z4,z5,z15,z6]),(0,[z0,z2,z3,z4,z5,z221,z49]),(0,[z0,z2,z3,z4,z5,z670,z6])],[(0,[z671,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z672,z6]),(0,[z0,z2,z3,z4,z5,z673,z6]),(0,[z0,z2,z3,z4,z214,z5,z6]),(0,[z0,z2,z3,z4,z674,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z369])],[(0,[z0,z2,z3,z4,z675,z5,z6]),(0,[z0,z2,z3,z4,z5,z676,z6]),(0,[z0,z2,z3,z4,z5,z677,z6])],[(0,[z124,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z678,z5,z6])],[(0,[z679,z0,z2,z3,z4,z5,z6]),(1,[z0,z3,z4,z258,z5,z6]),(0,[z222,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z323,z5,z6]),(0,[z0,z2,z3,z4,z5,z680,z6]),(0,[z0,z2,z3,z4,z5,z6,z28])],[(0,[z0,z2,z3,z110,z4,z5,z6]),(0,[z681,z0,z2,z3,z4,z5,z6]),(0,[z0,z682,z2,z3,z4,z5,z6])]],
   [[(1,[z0,z2,z3,z179,z4,z5]),(0,[z0,z683,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z684]),(0,[z0,z685,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z686,z5,z6]),(0,[z687,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z688,z3,z4,z5,z6])],[(0,[z18,z0,z3,z130,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z689,z6]),(0,[z0,z2,z3,z4,z5,z690,z6]),(0,[z0,z2,z691,z3,z4,z5,z6]),(0,[z0,z692,z2,z3,z4,z5,z6])],[(0,[z0,z693,z2,z3,z4,z5,z6]),(0,[z694,z0,z2,z3,z4,z5,z6]),(1,[z256,z2,z3,z4,z5,z6]),(0,[z103,z0,z2,z3,z4,z5,z28])],[(0,[z0,z2,z3,z464,z4,z5,z6]),(0,[z0,z2,z3,z695,z4,z5,z6]),(0,[z103,z0,z2,z3,z4,z5,z33])],[(0,[z696,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z697,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z53,z6])],[(0,[z20,z0,z2,z4,z5,z15,z6]),(0,[z0,z2,z3,z130,z4,z5,z6]),(0,[z0,z125,z226,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z698,z6]),(0,[z699,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z700,z5,z6]),(0,[z0,z2,z3,z4,z227,z5,z33])],[(0,[z701,z0,z2,z3,z4,z5,z6]),(0,[z222,z0,z2,z3,z68,z4,z5])],[(0,[z310,z0,z2,z3,z4,z5,z6]),(0,[z310,z0,z239,z3,z4,z5,z6]),(0,[z0,z302,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z702])],[(0,[z17,z0,z2,z3,z130,z5,z6]),(1,[z168,z0,z2,z3,z4,z227])],[(0,[z0,z2,z3,z703,z4,z5,z6]),(0,[z0,z302,z2,z3,z4,z26,z6])],[(0,[z0,z2,z3,z179,z4,z5,z6]),(1,[z0,z302,z3,z4,z14,z6]),(0,[z704,z0,z2,z3,z4,z5,z6])],[(0,[z705,z0,z2,z3,z4,z5,z6]),(0,[z48,z0,z2,z304,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z706,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z707,z0,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z708]),(0,[z240,z2,z3,z30,z5,z6]),(0,[z0,z2,z3,z4,z5,z709]),(0,[z0,z2,z3,z4,z5,z710]),(0,[z0,z2,z3,z4,z5,z711]),(0,[z48,z0,z2,z4,z5,z712]),(1,[z0,z2,z3,z4,z713])],[(0,[z0,z2,z714,z4,z5,z6]),(0,[z333,z2,z3,z30,z5,z6]),(0,[z181,z0,z3,z4,z205,z6]),(0,[z222,z2,z3,z323,z5,z6]),(0,[z0,z25,z2,z4,z5,z715]),(0,[z290,z0,z2,z3,z716,z6])],[(0,[z0,z2,z4,z717,z5,z6]),(0,[z0,z2,z3,z4,z5,z718]),(0,[z0,z2,z3,z4,z5,z719]),(0,[z0,z2,z3,z4,z5,z720]),(0,[z0,z2,z3,z4,z5,z721]),(0,[z0,z722,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z723,z6]),(0,[z334,z181,z0,z3,z4,z6]),(0,[z0,z44,z4,z5,z346,z6]),(0,[z124,z0,z25,z4,z5,z6]),(0,[z0,z3,z4,z5,z724,z6]),(0,[z0,z2,z3,z108,z716,z6])]],
   [[(0,[z0,z725,z3,z4,z5,z6])],[(0,[z122,z18,z3,z180,z4,z5]),(0,[z0,z2,z3,z4,z726,z6]),(0,[z195,z217,z0,z2,z4,z5]),(0,[z0,z2,z3,z4,z5,z277]),(0,[z0,z2,z3,z4,z5,z727])],[(0,[z0,z2,z3,z728,z5,z6]),(0,[z23,z78,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z729]),(0,[z0,z2,z327,z4,z5,z49]),(0,[z0,z495,z3,z4,z5,z33]),(0,[z0,z3,z4,z5,z730,z6])],[(0,[z0,z731,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z732]),(0,[z0,z2,z3,z4,z5,z733]),(0,[z0,z2,z3,z5,z733,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z734]),(0,[z0,z2,z4,z5,z735,z6]),(0,[z103,z0,z443,z3,z4,z5]),(0,[z69,z165,z2,z3,z4,z5]),(0,[z0,z2,z3,z5,z736,z6]),(0,[z737,z192,z2,z3,z4,z5]),(0,[z737,z0,z2,z3,z4,z5]),(0,[z0,z2,z738,z4,z5,z6]),(0,[z0,z125,z2,z4,z15,z6]),(0,[z0,z739,z3,z4,z5,z6])],[(0,[z123,z2,z3,z740,z5,z6]),(0,[z0,z2,z3,z4,z5,z741]),(0,[z0,z685,z44,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z742]),(0,[z0,z743,z2,z4,z5,z6]),(0,[z0,z226,z4,z5,z15,z6])],[(0,[z0,z2,z3,z744,z5,z6]),(0,[z0,z2,z4,z5,z745,z6]),(0,[z0,z2,z4,z5,z746,z6]),(0,[z0,z685,z3,z4,z26,z6]),(0,[z0,z747,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z748]),(0,[z0,z2,z4,z5,z749,z6])],[(0,[z192,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z750,z5,z6]),(0,[z0,z2,z3,z4,z5,z751]),(0,[z0,z752,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z712,z6])]],
   [[(0,[z0,z753,z2,z4,z5,z6]),(0,[z69,z2,z3,z92,z5,z70]),(0,[z754,z192,z2,z3,z4,z5]),(0,[z0,z2,z755,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z756])],[(0,[z0,z757,z3,z4,z5,z6]),(0,[z0,z2,z54,z430,z5,z6]),(0,[z0,z2,z758,z4,z5,z6]),(0,[z2,z3,z4,z759,z169,z6]),(0,[z760,z2,z3,z4,z5,z6]),(0,[z0,z761,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z762])],[(0,[z0,z2,z3,z4,z5,z763]),(0,[z0,z2,z764,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z765]),(0,[z0,z2,z3,z4,z766,z6]),(0,[z0,z3,z4,z5,z767,z6])],[(0,[z17,z0,z3,z576,z5,z6]),(0,[z0,z2,z3,z4,z768,z6]),(0,[z0,z213,z2,z4,z214,z6])]],
   [[(0,[z217,z0,z2,z4,z5,z6]),(0,[z334,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z153,z5]),(0,[z0,z2,z3,z30,z5,z173]),(0,[z769,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z68,z5,z690]),(0,[z197,z0,z2,z3,z4,z5])],[(1,[z770,z3,z4,z5,z6]),(0,[z563,z2,z3,z30,z5,z6]),(0,[z195,z0,z2,z3,z68,z5]),(0,[z0,z2,z3,z4,z5,z771]),(0,[z772,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z773]),(0,[z0,z2,z3,z774,z4,z5]),(0,[z0,z3,z4,z5,z775,z6]),(0,[z0,z2,z776,z4,z5,z6]),(0,[z0,z2,z3,z5,z716,z6]),(0,[z168,z0,z2,z3,z4,z713])],[(1,[z2,z777,z4,z5,z6]),(0,[z0,z2,z567,z4,z5,z49]),(1,[z0,z44,z4,z346,z6]),(0,[z0,z226,z3,z4,z214,z6]),(0,[z0,z2,z688,z4,z5,z49])]],
   [[(0,[z0,z3,z4,z778,z5,z6]),(0,[z222,z2,z3,z68,z30,z5]),(1,[z2,z3,z4,z759,z6]),(0,[z0,z2,z3,z4,z779,z6]),(1,[z0,z464,z4,z26,z6]),(0,[z780,z2,z3,z4,z5,z6])],[(0,[z0,z3,z4,z258,z5,z6]),(0,[z181,z217,z0,z4,z5,z6]),(0,[z518,z2,z3,z30,z5,z6]),(0,[z0,z2,z3,z323,z5,z6]),(0,[z0,z2,z3,z781,z5,z6]),(0,[z0,z25,z2,z4,z5,z6]),(0,[z0,z44,z4,z26,z15,z6]),(0,[z0,z2,z3,z4,z5,z233]),(0,[z0,z2,z3,z782,z5,z6]),(0,[z189,z2,z3,z5,z60,z6])],[(0,[z0,z2,z3,z4,z5,z783]),(0,[z0,z2,z3,z4,z784,z6]),(0,[z785,z2,z3,z4,z5,z6]),(0,[z124,z0,z4,z214,z26,z6]),(0,[z0,z464,z4,z5,z26,z6]),(0,[z0,z25,z2,z4,z214,z6])],[(0,[z0,z2,z3,z179,z4,z5]),(0,[z2,z777,z110,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z786]),(0,[z0,z21,z226,z4,z5,z6]),(0,[z440,z0,z3,z4,z26,z6])]],
   [[(0,[z0,z2,z4,z787,z5,z6]),(0,[z334,z0,z2,z3,z108,z6]),(0,[z90,z2,z3,z4,z623,z6]),(0,[z2,z3,z323,z5,z70,z6]),(0,[z69,z2,z3,z323,z5,z70]),(0,[z0,z662,z2,z4,z15,z6]),(0,[z0,z116,z464,z4,z26,z6]),(0,[z788,z2,z3,z4,z5,z6]),(0,[z0,z2,z245,z54,z5,z233]),(0,[z0,z2,z3,z4,z5,z789])],[(0,[z0,z2,z3,z4,z790,z6]),(0,[z0,z2,z791,z4,z5,z6]),(0,[z792,z0,z2,z3,z4,z5]),(0,[z793,z0,z2,z3,z4,z5]),(0,[z195,z0,z2,z3,z4,z205]),(0,[z0,z2,z3,z794,z5,z6]),(0,[z795,z0,z2,z3,z4,z5]),(0,[z0,z116,z3,z4,z26,z95]),(0,[z103,z0,z3,z4,z5,z33]),(0,[z0,z218,z3,z4,z5,z33]),(0,[z197,z290,z0,z2,z3,z113])],[(0,[z0,z2,z3,z4,z796,z6]),(0,[z0,z2,z4,z29,z205,z6]),(1,[z0,z3,z4,z797,z6]),(0,[z798,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z713,z5]),(0,[z0,z2,z3,z4,z227,z713])],[(0,[z240,z3,z258,z30,z5,z6]),(0,[z799,z2,z3,z4,z5,z6]),(0,[z0,z800,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z801]),(0,[z0,z2,z3,z4,z5,z802])]],
   [[(0,[z0,z2,z803,z4,z5,z6]),(0,[z334,z0,z2,z4,z29,z6]),(0,[z0,z2,z4,z29,z153,z5]),(0,[z0,z2,z3,z108,z626,z6]),(0,[z0,z2,z3,z4,z804,z6]),(0,[z0,z2,z3,z4,z5,z805]),(0,[z0,z2,z3,z5,z806,z6]),(0,[z0,z2,z3,z68,z5,z35])],[(0,[z0,z807,z2,z3,z4,z6]),(0,[z808,z0,z2,z3,z4,z5]),(0,[z27,z0,z2,z3,z323,z5]),(0,[z0,z2,z3,z68,z5,z212]),(0,[z0,z3,z4,z5,z809,z6]),(0,[z0,z2,z810,z4,z5,z6])],[(0,[z90,z2,z3,z4,z259,z114]),(0,[z0,z2,z3,z4,z5,z811]),(0,[z0,z116,z3,z4,z797,z6]),(0,[z0,z2,z3,z4,z5,z812]),(0,[z0,z2,z3,z813,z5,z6])],[(0,[z0,z2,z3,z4,z814,z6]),(0,[z0,z815,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z816]),(0,[z0,z2,z4,z817,z15,z6]),(0,[z152,z2,z3,z4,z5,z53])]],
   [[(0,[z0,z818,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z819]),(0,[z0,z116,z3,z4,z26,z137]),(0,[z0,z2,z3,z4,z713,z221])],[(0,[z0,z820,z3,z4,z5,z6]),(0,[z290,z0,z2,z3,z142,z6]),(0,[z0,z59,z2,z4,z5,z53]),(0,[z821,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z223]),(0,[z0,z822,z3,z4,z5,z6]),(0,[z48,z0,z2,z4,z5,z53])],[(0,[z0,z823,z3,z4,z5,z6]),(0,[z0,z2,z3,z740,z5,z6]),(0,[z0,z824,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z205,z153]),(0,[z0,z825,z2,z4,z5,z6]),(0,[z0,z2,z826,z4,z5,z6]),(0,[z0,z3,z4,z14,z797,z6])],[(0,[z0,z2,z3,z4,z5,z827]),(0,[z0,z2,z3,z828,z5,z6]),(0,[z89,z2,z3,z4,z759,z6]),(0,[z0,z125,z2,z4,z346,z6]),(0,[z829,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z715]),(0,[z0,z2,z4,z830,z5,z6]),(0,[z0,z226,z3,z4,z5,z362]),(0,[z0,z2,z3,z4,z262,z221]),(0,[z168,z0,z2,z3,z4,z227])]],
   [[(0,[z0,z2,z3,z831,z5,z6]),(0,[z240,z2,z3,z205,z30,z6]),(0,[z2,z3,z4,z5,z832,z6])],[(0,[z222,z2,z3,z4,z566,z5])],[(0,[z217,z0,z2,z4,z153,z5]),(0,[z0,z3,z4,z5,z833,z6]),(0,[z0,z2,z3,z112,z5,z173]),(0,[z411,z2,z3,z112,z5,z6]),(0,[z0,z2,z3,z834,z142,z5]),(0,[z0,z835,z2,z4,z5,z6]),(0,[z2,z3,z4,z5,z836,z6])],[(0,[z189,z2,z3,z4,z5,z6]),(0,[z20,z0,z2,z4,z346,z6]),(0,[z0,z2,z3,z4,z5,z837]),(0,[z0,z2,z3,z838,z5,z6]),(1,[z0,z3,z4,z5,z767])]],
   [[(0,[z0,z2,z3,z4,z5,z839]),(1,[z0,z3,z840,z5,z6]),(0,[z0,z2,z54,z830,z5,z6])],[(0,[z0,z2,z841,z4,z5,z6]),(0,[z842,z0,z2,z4,z5,z6]),(0,[z216,z56,z2,z4,z5,z6]),(0,[z89,z2,z3,z142,z169,z6]),(0,[z0,z2,z843,z4,z5,z6]),(0,[z0,z2,z3,z4,z844,z6])],[(0,[z0,z2,z3,z4,z5,z845]),(0,[z195,z2,z3,z4,z5,z70]),(0,[z334,z0,z2,z3,z113,z6]),(0,[z0,z2,z3,z4,z301,z235]),(0,[z0,z366,z2,z4,z5,z95]),(0,[z846,z0,z2,z3,z4,z5]),(0,[z27,z189,z2,z3,z5,z60])],[(0,[z0,z2,z3,z4,z847,z5]),(0,[z0,z2,z3,z92,z5,z49]),(0,[z0,z2,z3,z4,z5,z848]),(0,[z849,z2,z3,z4,z5,z6])]],
   [[(0,[z89,z2,z3,z71,z169,z6]),(0,[z222,z189,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z850,z6]),(0,[z0,z366,z2,z4,z5,z6]),(0,[z0,z2,z4,z214,z346,z6]),(0,[z0,z2,z3,z4,z301,z136]),(0,[z0,z2,z3,z4,z851,z6])],[(0,[z84,z0,z2,z536,z5,z6]),(0,[z216,z56,z2,z4,z5,z129]),(0,[z32,z2,z3,z30,z5,z6]),(0,[z0,z2,z3,z4,z5,z852]),(0,[z0,z2,z3,z92,z5,z53]),(0,[z0,z2,z3,z4,z5,z853])],[(0,[z0,z2,z3,z4,z5,z57]),(0,[z0,z2,z4,z281,z5,z6]),(0,[z0,z2,z4,z214,z37,z6]),(0,[z0,z213,z226,z4,z5,z6])],[(0,[z854,z2,z3,z4,z5,z6])]],
   [[(0,[z181,z0,z3,z4,z5,z6]),(0,[z0,z2,z3,z855,z5,z6]),(0,[z181,z310,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z856,z6]),(0,[z0,z2,z3,z4,z5,z857]),(0,[z2,z3,z112,z740,z5,z6]),(0,[z0,z2,z858,z4,z5,z6]),(0,[z0,z859,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z860]),(0,[z0,z3,z130,z391,z5,z6]),(0,[z337,z2,z3,z30,z5,z6]),(0,[z69,z2,z3,z4,z5,z460]),(0,[z0,z2,z3,z4,z713,z6])],[(0,[z195,z0,z2,z3,z323,z5]),(0,[z861,z0,z2,z3,z4,z5]),(0,[z124,z0,z862,z4,z5,z6]),(0,[z0,z2,z4,z863,z5,z6])],[(0,[z0,z2,z3,z4,z5,z864]),(0,[z0,z662,z3,z4,z26,z6]),(0,[z0,z2,z3,z4,z865,z6]),(0,[z0,z2,z3,z5,z866,z6]),(0,[z0,z2,z3,z4,z5,z867])]],
   [[(0,[z195,z0,z3,z4,z258,z5]),(0,[z868,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z869]),(0,[z0,z601,z2,z4,z5,z53]),(0,[z0,z213,z2,z4,z817,z6])],[(0,[z0,z2,z870,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z871]),(0,[z69,z189,z2,z3,z4,z5]),(0,[z0,z2,z44,z4,z346,z6]),(0,[z0,z862,z44,z4,z5,z6]),(0,[z17,z192,z3,z73,z5,z6]),(0,[z0,z25,z226,z4,z5,z6]),(0,[z872,z2,z3,z4,z5,z6])],[(0,[z0,z2,z464,z4,z26,z6])],[(0,[z0,z2,z3,z5,z873,z6]),(0,[z0,z2,z3,z4,z5,z874]),(0,[z0,z2,z3,z4,z5,z875]),(0,[z876,z2,z3,z4,z5,z6]),(0,[z0,z34,z3,z4,z5,z33]),(0,[z0,z226,z3,z4,z15,z6])]],
   [[(0,[z0,z2,z3,z877,z5,z6]),(0,[z0,z2,z464,z4,z5,z95])],[(0,[z240,z217,z2,z30,z5,z6]),(0,[z0,z21,z44,z4,z346,z6]),(0,[z0,z862,z2,z4,z5,z6]),(0,[z0,z116,z25,z4,z26,z6]),(0,[z0,z25,z2,z4,z5,z812]),(0,[z878,z2,z3,z4,z5,z6]),(0,[z879,z0,z2,z3,z4,z5])],[(0,[z0,z2,z3,z4,z5,z880]),(0,[z881,z0,z2,z4,z5,z6]),(0,[z69,z2,z3,z4,z5,z70]),(0,[z0,z25,z2,z4,z15,z6]),(0,[z0,z2,z245,z54,z5,z6]),(1,[z0,z2,z4,z817,z6]),(0,[z0,z2,z3,z4,z5,z712])],[(0,[z123,z2,z3,z179,z4,z5]),(0,[z0,z2,z882,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z883]),(0,[z0,z2,z3,z108,z338,z6]),(0,[z0,z2,z3,z4,z5,z79]),(1,[z0,z2,z830,z5,z6]),(0,[z0,z560,z2,z3,z4,z227])]],
   [[(0,[z0,z2,z3,z4,z5,z884]),(0,[z885,z0,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z886,z6]),(0,[z0,z887,z3,z4,z5,z6]),(0,[z240,z195,z2,z3,z30,z5]),(0,[z0,z888,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z889,z6]),(0,[z90,z2,z3,z4,z114,z6]),(0,[z890,z0,z2,z3,z4,z5]),(0,[z2,z3,z4,z114,z759,z6]),(0,[z891,z2,z3,z4,z5,z6]),(0,[z892,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z893]),(0,[z0,z2,z3,z4,z894,z6]),(0,[z0,z2,z3,z4,z346,z235]),(0,[z0,z2,z895,z4,z5,z6]),(0,[z0,z2,z464,z4,z14,z6]),(0,[z0,z275,z3,z4,z5,z362]),(0,[z0,z2,z3,z4,z896,z5])],[(0,[z0,z2,z897,z4,z5,z6]),(0,[z23,z2,z110,z4,z5,z6]),(0,[z216,z2,z777,z4,z5,z6]),(0,[z222,z2,z3,z4,z5,z832]),(0,[z0,z2,z3,z4,z531,z221]),(0,[z0,z2,z3,z898,z5,z6])],[(0,[z310,z579,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z346,z136]),(0,[z0,z2,z3,z4,z899,z6]),(0,[z0,z2,z464,z4,z5,z137]),(0,[z0,z2,z3,z4,z5,z900])]],
   [[(0,[z0,z901,z2,z4,z5,z6]),(0,[z123,z2,z3,z112,z5,z6]),(0,[z902,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z903,z6]),(0,[z0,z2,z4,z904,z5,z6]),(0,[z0,z2,z3,z4,z5,z905])],[(0,[z124,z0,z226,z4,z5,z6]),(0,[z0,z41,z3,z130,z5,z6]),(0,[z0,z2,z3,z68,z5,z733])],[(0,[z0,z2,z3,z4,z906,z6]),(0,[z454,z0,z2,z4,z15,z6]),(0,[z0,z2,z3,z4,z5,z137]),(0,[z0,z2,z413,z4,z5,z53])],[(0,[z0,z2,z3,z907,z5,z6]),(0,[z123,z2,z3,z540,z5,z6]),(0,[z908,z2,z3,z4,z5,z6]),(0,[z103,z0,z3,z4,z5,z767]),(0,[z909,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z910]),(0,[z0,z911,z2,z4,z5,z6]),(0,[z912,z0,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z227,z135]),(0,[z124,z0,z4,z5,z615,z6]),(0,[z0,z2,z913,z4,z5,z6]),(0,[z0,z226,z3,z4,z5,z395])],[(0,[z0,z2,z3,z4,z5,z914]),(0,[z0,z2,z3,z4,z915,z6]),(0,[z56,z2,z777,z4,z5,z6]),(0,[z0,z2,z3,z68,z323,z5]),(0,[z0,z2,z3,z4,z5,z916]),(0,[z917,z2,z3,z4,z5,z6]),(0,[z0,z2,z918,z4,z5,z6])],[(0,[z181,z0,z3,z4,z153,z5]),(0,[z0,z125,z2,z4,z817,z6])],[(0,[z0,z919,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z920]),(0,[z240,z181,z3,z30,z5,z6]),(0,[z921,z0,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z922]),(0,[z69,z2,z3,z4,z5,z832]),(0,[z923,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z173])]],
   [[(0,[z0,z2,z3,z4,z5,z924]),(0,[z0,z925,z2,z4,z5,z6]),(0,[z0,z926,z2,z4,z5,z6]),(0,[z0,z927,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z362]),(0,[z928,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z716,z6])],[(0,[z18,z3,z180,z4,z5,z6]),(0,[z0,z2,z4,z29,z5,z6]),(0,[z754,z0,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z929]),(0,[z0,z105,z3,z4,z5,z767]),(0,[z0,z2,z3,z4,z5,z767])],[(0,[z0,z2,z3,z4,z5,z930]),(0,[z0,z931,z3,z4,z5,z6]),(0,[z89,z2,z3,z4,z169,z6]),(0,[z0,z2,z3,z4,z932,z6]),(0,[z0,z2,z3,z840,z5,z6]),(0,[z0,z3,z130,z840,z5,z6]),(0,[z0,z3,z4,z797,z5,z6]),(0,[z0,z2,z3,z4,z933,z5])],[(0,[z0,z2,z3,z4,z205,z6]),(0,[z0,z620,z2,z4,z5,z53]),(0,[z27,z152,z2,z3,z5,z60])]],
   [[(0,[z0,z2,z3,z934,z5,z6]),(0,[z0,z2,z3,z935,z5,z6]),(0,[z0,z2,z3,z92,z5,z6]),(0,[z222,z2,z3,z231,z4,z5]),(0,[z0,z41,z3,z130,z5,z277]),(0,[z0,z3,z4,z797,z26,z6]),(0,[z0,z2,z3,z4,z5,z936])],[(0,[z0,z3,z4,z840,z5,z6]),(0,[z0,z937,z2,z3,z4,z5]),(0,[z0,z628,z3,z4,z5,z28]),(0,[z0,z2,z3,z109,z716,z6])],[(1,[z2,z3,z740,z5,z6]),(0,[z124,z20,z0,z4,z5,z6]),(0,[z0,z2,z3,z4,z938,z6])],[(0,[z0,z2,z939,z4,z5,z6]),(0,[z0,z116,z4,z281,z26,z6]),(0,[z0,z2,z4,z214,z817,z6]),(0,[z0,z2,z3,z68,z5,z348])]],
   [[(0,[z240,z2,z3,z153,z30,z5]),(0,[z195,z0,z2,z3,z5,z60]),(0,[z0,z2,z3,z4,z259,z5]),(0,[z2,z3,z4,z5,z70,z832]),(0,[z0,z2,z3,z4,z5,z940])],[(0,[z334,z0,z3,z4,z258,z6]),(0,[z0,z2,z3,z4,z941,z6]),(0,[z0,z2,z3,z942,z5,z6]),(0,[z90,z2,z3,z4,z759,z6]),(0,[z943,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z944,z5]),(0,[z168,z0,z2,z3,z4,z513])],[(0,[z0,z2,z3,z4,z945,z5]),(0,[z0,z2,z3,z4,z5,z946]),(0,[z0,z2,z3,z4,z947,z5]),(0,[z334,z0,z2,z3,z142,z6]),(0,[z0,z2,z3,z4,z5,z832]),(0,[z0,z2,z3,z4,z5,z948]),(0,[z0,z3,z840,z73,z5,z6]),(0,[z0,z949,z3,z4,z5,z6])],[(0,[z310,z770,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z950,z5]),(0,[z17,z0,z3,z840,z5,z6]),(0,[z0,z102,z3,z4,z5,z28]),(0,[z0,z2,z304,z4,z5,z712]),(0,[z290,z0,z2,z3,z173,z113])]],
   [[(0,[z0,z951,z2,z3,z4,z6]),(0,[z0,z25,z44,z4,z5,z6]),(0,[z0,z2,z4,z5,z952,z6]),(0,[z0,z2,z3,z4,z5,z953]),(0,[z84,z0,z2,z830,z5,z6])],[(0,[z770,z3,z180,z4,z5,z6]),(0,[z0,z954,z2,z3,z4,z6]),(0,[z955,z0,z2,z3,z4,z5]),(0,[z310,z3,z4,z193,z5,z6]),(0,[z956,z0,z3,z4,z5,z6]),(0,[z0,z25,z2,z4,z346,z6]),(0,[z0,z226,z3,z4,z5,z6]),(0,[z0,z2,z3,z5,z957,z6])],[(0,[z0,z2,z3,z4,z958,z6]),(0,[z0,z2,z3,z4,z959,z6]),(0,[z0,z2,z960,z4,z5,z6]),(0,[z961,z2,z3,z4,z5,z6]),(0,[z84,z0,z2,z85,z5,z6]),(0,[z962,z0,z2,z3,z4,z5]),(0,[z0,z125,z2,z4,z15,z362]),(0,[z2,z3,z4,z5,z963,z6]),(0,[z27,z0,z2,z3,z5,z616]),(0,[z27,z0,z2,z3,z5,z733])],[(0,[z0,z2,z3,z4,z964,z5]),(0,[z239,z770,z3,z4,z5,z6]),(0,[z0,z2,z3,z965,z5,z6]),(0,[z0,z4,z29,z258,z5,z6]),(0,[z0,z2,z3,z4,z5,z966]),(0,[z0,z2,z3,z4,z551,z221]),(0,[z0,z2,z3,z716,z113,z6])]],
   [[(0,[z256,z2,z3,z4,z5,z6]),(0,[z18,z770,z3,z4,z5,z6]),(0,[z18,z3,z179,z180,z4,z5]),(0,[z0,z2,z967,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z968]),(0,[z0,z2,z3,z4,z5,z969]),(0,[z0,z116,z3,z4,z26,z6]),(0,[z0,z2,z3,z4,z52,z221])],[(0,[z0,z2,z3,z142,z5,z6]),(0,[z0,z2,z830,z85,z5,z6]),(1,[z0,z226,z4,z15,z6])],[(0,[z181,z3,z180,z4,z5,z6]),(0,[z0,z2,z4,z5,z970,z6]),(0,[z971,z2,z3,z4,z5,z6]),(1,[z0,z2,z4,z5,z712]),(0,[z152,z2,z3,z4,z5,z49])],[(0,[z0,z2,z3,z4,z972,z6]),(0,[z0,z105,z3,z492,z4,z5]),(0,[z0,z2,z3,z4,z973,z6]),(0,[z0,z2,z627,z4,z214,z6]),(0,[z974,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z71,z5,z6]),(0,[z0,z302,z464,z4,z5,z6]),(0,[z975,z0,z2,z3,z4,z5]),(0,[z0,z371,z3,z4,z5,z28]),(0,[z0,z976,z3,z4,z5,z6])],[(0,[z310,z192,z3,z4,z5,z6]),(0,[z2,z777,z3,z4,z5,z6]),(0,[z216,z56,z2,z4,z5,z57]),(0,[z0,z2,z4,z5,z977,z6]),(0,[z0,z2,z3,z4,z817,z6])],[(0,[z0,z2,z3,z978,z5,z6]),(0,[z240,z334,z2,z3,z30,z6]),(0,[z0,z2,z3,z4,z5,z369]),(0,[z17,z256,z3,z73,z5,z6]),(0,[z0,z2,z3,z830,z5,z6]),(0,[z0,z275,z3,z4,z5,z395]),(0,[z0,z979,z3,z4,z5,z6]),(0,[z980,z2,z3,z4,z5,z6])],[(0,[z0,z981,z2,z4,z5,z6]),(0,[z0,z2,z3,z982,z5,z6]),(0,[z240,z2,z3,z740,z5,z6]),(0,[z334,z217,z0,z2,z4,z6]),(0,[z222,z2,z3,z4,z5,z420])]],
   [[(0,[z0,z2,z3,z4,z983,z5]),(0,[z0,z984,z3,z4,z5,z6]),(0,[z0,z2,z3,z108,z142,z6]),(0,[z985,z0,z2,z3,z4,z5])],[(0,[z0,z2,z3,z986,z5,z6]),(0,[z217,z0,z2,z4,z205,z6]),(0,[z69,z2,z3,z4,z5,z86]),(0,[z987,z2,z3,z4,z5,z6]),(0,[z0,z105,z3,z4,z5,z28]),(0,[z189,z2,z3,z68,z5,z6])],[(0,[z18,z192,z3,z4,z5,z6]),(0,[z0,z2,z988,z4,z5,z6]),(0,[z195,z189,z2,z3,z4,z5]),(0,[z124,z0,z3,z4,z346,z6]),(0,[z0,z213,z2,z4,z618,z6]),(0,[z989,z0,z2,z3,z4,z5]),(0,[z0,z302,z3,z4,z14,z6]),(0,[z27,z0,z2,z3,z5,z96]),(0,[z0,z2,z4,z990,z5,z6])],[(0,[z0,z2,z3,z4,z991,z5]),(0,[z90,z2,z3,z4,z114,z369]),(0,[z0,z2,z3,z4,z992,z6]),(0,[z0,z21,z44,z4,z301,z6]),(0,[z0,z2,z3,z4,z5,z993]),(0,[z994,z0,z2,z3,z4,z5]),(0,[z0,z2,z245,z830,z5,z6]),(0,[z27,z0,z2,z3,z484,z5])]],
   [[(0,[z0,z2,z3,z4,z5,z995]),(0,[z996,z0,z3,z4,z5,z6]),(0,[z997,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z834,z4,z5]),(0,[z0,z2,z3,z4,z301,z6]),(0,[z124,z0,z170,z4,z5,z6]),(0,[z0,z302,z3,z4,z797,z6])],[(0,[z0,z770,z3,z4,z5,z6]),(0,[z0,z998,z3,z4,z5,z6]),(0,[z2,z3,z740,z30,z5,z6]),(0,[z195,z222,z2,z3,z4,z5]),(0,[z222,z2,z3,z4,z356,z5]),(0,[z0,z2,z999,z4,z5,z6]),(0,[z0,z125,z226,z4,z15,z6]),(0,[z0,z2,z3,z5,z733,z348])],[(0,[z2,z3,z4,z740,z5,z6]),(0,[z195,z181,z0,z3,z4,z5]),(0,[z0,z3,z4,z258,z205,z6]),(0,[z20,z0,z162,z4,z5,z6])],[(0,[z0,z2,z777,z4,z5,z6]),(0,[z334,z0,z2,z3,z4,z153]),(0,[z0,z2,z3,z4,z5,z1000])]],
   [[(0,[z310,z239,z3,z4,z5,z6]),(0,[z1001,z0,z2,z3,z5,z6]),(0,[z0,z3,z4,z258,z153,z5]),(0,[z0,z2,z3,z4,z759,z6]),(1,[z0,z862,z4,z5,z6]),(0,[z0,z41,z3,z130,z5,z223]),(0,[z0,z2,z3,z4,z1002,z6]),(0,[z0,z2,z3,z4,z713,z262])],[(0,[z2,z770,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1003]),(0,[z240,z2,z29,z30,z5,z6]),(0,[z0,z2,z3,z68,z510,z5]),(0,[z0,z2,z3,z4,z5,z395])],[(0,[z0,z2,z3,z1004,z5,z6]),(0,[z0,z2,z4,z5,z712,z49])],[(0,[z1005,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z1006]),(0,[z0,z2,z3,z4,z1007,z6])]],
   [[(0,[z0,z1008,z3,z4,z5,z6]),(0,[z0,z2,z3,z1009,z5,z6]),(0,[z89,z351,z2,z3,z4,z6]),(0,[z0,z366,z116,z4,z26,z6])],[(0,[z0,z2,z3,z4,z5,z1010]),(0,[z0,z682,z3,z4,z14,z6])],[(0,[z122,z0,z2,z3,z4,z5]),(0,[z0,z1011,z2,z3,z4,z6]),(0,[z217,z0,z4,z258,z5,z6]),(0,[z123,z2,z3,z480,z5,z6]),(0,[z2,z3,z4,z5,z832,z248]),(0,[z0,z693,z44,z4,z5,z6])],[(0,[z0,z1012,z3,z4,z5,z6]),(0,[z2,z3,z30,z5,z316,z6]),(0,[z0,z2,z3,z4,z1013,z6]),(0,[z0,z1014,z3,z4,z5,z6]),(0,[z0,z275,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z1015,z6]),(0,[z0,z2,z3,z4,z5,z1016])]],
   [[(0,[z0,z2,z3,z4,z5,z1017]),(0,[z0,z2,z3,z4,z5,z1018]),(0,[z0,z2,z3,z4,z262,z670])],[(0,[z0,z2,z3,z1019,z5,z6]),(0,[z23,z2,z777,z4,z5,z6])],[(0,[z0,z2,z3,z1020,z5,z6]),(0,[z17,z0,z3,z73,z5,z6]),(0,[z0,z2,z3,z4,z5,z1021]),(0,[z0,z2,z304,z4,z5,z49])],[(0,[z195,z0,z2,z3,z4,z5]),(0,[z181,z192,z3,z4,z5,z6]),(0,[z0,z2,z4,z1022,z5,z6]),(0,[z222,z2,z3,z4,z5,z248]),(0,[z0,z3,z44,z4,z346,z6]),(0,[z0,z41,z3,z840,z5,z6]),(0,[z0,z119,z2,z3,z4,z227]),(0,[z1023,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1024]),(1,[z0,z2,z3,z716,z6]),(0,[z0,z1025,z2,z4,z5,z6]),(0,[z0,z2,z3,z1026,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z1027,z6]),(0,[z0,z2,z3,z4,z5,z1028]),(0,[z0,z2,z3,z4,z1029,z5]),(0,[z0,z2,z3,z4,z5,z1030]),(0,[z0,z3,z464,z4,z26,z6]),(0,[z0,z366,z2,z4,z5,z137]),(0,[z0,z2,z3,z4,z5,z1031]),(0,[z0,z275,z125,z4,z15,z6]),(0,[z0,z1032,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z1033,z6]),(0,[z0,z2,z3,z4,z5,z1034]),(0,[z0,z3,z4,z5,z767,z28]),(0,[z0,z2,z3,z4,z5,z1035]),(1,[z0,z2,z3,z5,z733]),(0,[z0,z2,z3,z5,z60,z733])],[(0,[z0,z2,z1036,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1037]),(0,[z2,z3,z4,z5,z759,z6]),(0,[z2,z3,z4,z5,z1038,z6])],[(0,[z0,z2,z3,z4,z5,z1039]),(0,[z0,z1040,z3,z4,z5,z6]),(0,[z222,z2,z3,z4,z5,z289]),(0,[z0,z2,z3,z4,z346,z6]),(0,[z0,z862,z3,z4,z5,z6]),(0,[z0,z2,z464,z4,z5,z6]),(0,[z0,z125,z2,z4,z15,z395]),(0,[z0,z2,z219,z4,z5,z49])]],
   [[(0,[z0,z2,z3,z4,z5,z1041]),(0,[z0,z2,z3,z1042,z5,z6]),(0,[z0,z302,z3,z4,z72,z6]),(0,[z20,z0,z862,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1043]),(0,[z0,z2,z3,z4,z5,z1044]),(0,[z0,z2,z3,z4,z5,z95]),(0,[z27,z0,z2,z3,z5,z60])],[(0,[z2,z3,z179,z4,z30,z5]),(0,[z0,z21,z44,z4,z5,z6]),(0,[z0,z2,z3,z1045,z5,z6]),(0,[z290,z0,z2,z3,z113,z6])],[(0,[z0,z2,z3,z4,z5,z6]),(0,[z0,z1046,z2,z3,z4,z6]),(0,[z216,z2,z4,z637,z5,z6]),(0,[z195,z334,z0,z2,z3,z4]),(0,[z0,z2,z4,z817,z5,z6]),(0,[z0,z3,z4,z5,z1047,z6]),(0,[z0,z2,z3,z108,z109,z6])],[(0,[z152,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z1048,z5,z6]),(0,[z0,z862,z21,z4,z5,z6]),(0,[z1049,z2,z3,z4,z5,z6]),(0,[z0,z2,z245,z54,z5,z79]),(0,[z0,z2,z226,z4,z15,z6]),(0,[z0,z2,z4,z5,z53,z712])]],
   [[(0,[z0,z2,z3,z1050,z5,z6]),(0,[z0,z2,z3,z4,z5,z1051]),(0,[z0,z2,z4,z5,z1052,z6]),(0,[z0,z3,z4,z5,z1053,z6]),(0,[z593,z2,z3,z112,z5,z6]),(0,[z0,z21,z44,z4,z5,z235])],[(0,[z0,z2,z3,z1054,z5,z6]),(0,[z0,z2,z3,z4,z1055,z6]),(0,[z0,z2,z3,z4,z5,z235]),(0,[z0,z2,z3,z4,z5,z1056]),(0,[z0,z3,z4,z5,z33,z767])],[(0,[z0,z2,z3,z4,z5,z129]),(0,[z0,z2,z3,z4,z1057,z5]),(0,[z0,z2,z4,z5,z1058,z6]),(0,[z0,z2,z3,z68,z5,z598]),(0,[z890,z0,z2,z3,z142,z5]),(1,[z2,z3,z4,z5,z832]),(0,[z0,z21,z44,z4,z5,z136]),(0,[z0,z2,z3,z4,z5,z1059])],[(0,[z181,z0,z4,z29,z5,z6]),(0,[z195,z0,z2,z4,z29,z5]),(0,[z0,z1060,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z136]),(0,[z1061,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z797,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 559) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 559).take 467) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1026)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [559, 467] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_nil pbend))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 91).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 91).take 37).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 128)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [91, 37] = true :=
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

end PEqualNP.Outside.L_meta_92131

theorem PEqualNP.Outside.L_meta_92131 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241864 * 2 ^ 32 + 4007714816) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241864 * 2 ^ 32 + 4007714816) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_92131.solve