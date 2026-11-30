import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93433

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
  Nat.testBit (3907577992 * 2 ^ 32 + 3901270016) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x0283a0d6c1adada0#64 ++ 0x00050741ad835b5b#64 ++ 0xe787e1ffc3ffffbb#64 ++ 0x7fcf0fc3ff87ffff#64 : BitVec 256),
   (0xc9384e2b5c56e290#64 ++ 0x0192709c56b8adc5#64 ++ 0xf9f87e3ffc7fe3df#64 ++ 0xb7f3f0fc7ff8ffc7#64 : BitVec 256),
   (0xb45d974e2e9c7409#64 ++ 0x2368bb2e9c5d38e8#64 ++ 0xfe7f9fce3f9c7c6f#64 ++ 0xdbfcff3f9c7f38f8#64 : BitVec 256),
   (0x3f801bb037605b04#64 ++ 0x947f0037606ec0b6#64 ++ 0xbf801ff03fe07f8d#64 ++ 0xdf7f003fe07fc0ff#64 : BitVec 256),
   (0x7feee0003bfb0003#64 ++ 0x8effddc00077f600#64 ++ 0x7fffe0003fff8071#64 ++ 0xe2ffffc0007fff00#64 : BitVec 256),
   (0x5ff77dfd80000000#64 ++ 0x7ebfeefbfb000000#64 ++ 0xdfffffffc000007e#64 ++ 0x03bfffffff800000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [14, 11]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0282a00001a90000 0x0005054000035200 0x6787e00003ff8031 0x62cf0fc00007ff00

def z1 : W := mkw 0x0283a0d6c1adada0 0x00050741ad835b5b 0xe787e1ffc3ffffbb 0x7fcf0fc3ff87ffff

def z2 : W := mkw 0x3f801bb037605b04 0x947f0037606ec0b6 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z3 : W := mkw 0x5ff77dfd80000000 0x7ebfeefbfb000000 0xdfffffffc000007e 0x03bfffffff800000

def z4 : W := mkw 0x8011174e04047408 0x2100222e9c0808e8 0x80001fce00007c0e 0x1900003f9c0000f8

def z5 : W := mkw 0xb45d974e2e9c7409 0x2368bb2e9c5d38e8 0xfe7f9fce3f9c7c6f 0xdbfcff3f9c7f38f8

def z6 : W := mkw 0xc9384e2b5c56e290 0x0192709c56b8adc5 0xf9f87e3ffc7fe3df 0xb7f3f0fc7ff8ffc7

def z7 : W := mkw 0x7feee0003bfb0003 0x8effddc00077f600 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z8 : W := mkw 0x7ff77ffdb7605b04 0xfeffeefffb6ec0b6 0xffffffffffe07fff 0xdfffffffffffc0ff

def z9 : W := mkw 0xfffee40b7bffa093 0x8ffffdc816f7ff41 0x7fffe00fffff8073 0xe2ffffc01fffff00

def z10 : W := mkw 0xffffffffefbdfda9 0x7fffffffffdf7bfb 0xffffffffffffffff 0xffffffffffffffff

def z11 : W := mkw 0x000100d6c004ada0 0x00000201ad80095b 0x800001ffc0007f8a 0x1d000003ff8000ff

def z12 : W := mkw 0x7fa27bb037635b06 0x9cff44f7606ec6b6 0xbf807ff03fe3ff9d 0xff7f00ffe07fc7ff

def z13 : W := mkw 0x80111f6f4404f698 0x2100223ede8809ed 0x80001fffc0007f8e 0x1d00003fff8000ff

def z14 : W := mkw 0xfd7ddf6f7edef699 0x23fafbbedefdbded 0xffffffffffffffff 0xffffffffffffffff

def z15 : W := mkw 0x0011154c00000000 0x2000222a98000000 0x80001fce0000000e 0x0100003f9c000000

def z16 : W := mkw 0x4bb37dfd80000000 0x7c9766fbfb000000 0x81807fffc000001e 0x010300ffff800000

def z17 : W := mkw 0x5ff7fdffc08da4a0 0x7ebfeffbff811b49 0xdfffffffc01f807e 0x23bfffffff803f00

def z18 : W := mkw 0x0003a046c08da4a0 0x000007408d811b49 0x4007e00fc01f8032 0x20800fc01f803f00

def z19 : W := mkw 0x805d844e089c2409 0x2300bb089c113848 0x407f800e001c0062 0x0080ff001c003800

def z20 : W := mkw 0xcbbaee2b5dffe290 0x019775dc56bbffc5 0xfffffe3fffffe3ff 0xf7fffffc7fffffc7

def z21 : W := mkw 0x0003a0d6c08dada0 0x00000741ad811b5b 0xc007e1ffc01fffba 0x3d800fc3ff803fff

def z22 : W := mkw 0xb45d954e2a9c3409 0x2368bb2a9c553868 0x467f81ce039c1c62 0x488cff039c073838

def z23 : W := mkw 0xffffff6f7ffff69b 0xaffffffedeffffed 0xffffffffffffffff 0xffffffffffffffff

def z24 : W := mkw 0xb45c17082e105009 0x2368b82e105c20a0 0x18781e003c000044 0x8030f03c00780000

def z25 : W := mkw 0x36c6b19023a91907 0x9e6d8d6320475232 0x060781c003801c20 0x480c0f0380070038

def z26 : W := mkw 0x00000a2004004200 0x0000001440080084 0x80001e300000638c 0x1500003c600000c7

def z27 : W := mkw 0x0283a0d481a90000 0x00050741a9035200 0xe787e1ffc3ff803b 0x63cf0fc3ff87ff00

def z28 : W := mkw 0x344c80003bfb0003 0x826899000077f600 0x7e7f80003fff8061 0xe2fcff00007fff00

def z29 : W := mkw 0xdff77fff84047408 0x7fbfeeffff0808e8 0xdfffffffc0007c7e 0x1bbfffffff8000f8

def z30 : W := mkw 0x3f8019b033601b04 0x947f00336066c036 0x078001f003e01f80 0x4c0f0003e007c03f

def z31 : W := mkw 0x7d6c40003a520003 0x8efad8800074a400 0x187800003c000040 0x8030f00000780000

def z32 : W := mkw 0x805fa44ec89da4a9 0x2300bf489d913b49 0x407fe00fc01f8072 0x2080ffc01f803f00

def z33 : W := mkw 0x00001bb004005b04 0x10000037600800b6 0x80001ff000007f8c 0x1d00003fe00000ff

def z34 : W := mkw 0x3400130026005000 0x00680026004c00a0 0xbe001fc03f807c0d 0xdb7c003f807f00f8

def z35 : W := mkw 0x49776c6d80000000 0x6a92eed8db000000 0xd9fffe3fc000007e 0x03b3fffc7f800000

def z36 : W := mkw 0x00018046008c2400 0x000003008c011848 0xe60781ce039c7c2b 0x5bcc0f039c0738f8

def z37 : W := mkw 0x4920482150428290 0x0092409042a08505 0x01806031c0638390 0x240300c06380c707

def z38 : W := mkw 0x3f8880003bfb0003 0x847f11000077f600 0x3f8000003fff8001 0xe27f0000007fff00

def z39 : W := mkw 0xa00882023ffc7f0d 0x81401104047ff8fe 0x200000003ffc7f81 0xdc400000007ff8ff

def z40 : W := mkw 0x3f83bbf6f7edffa4 0x947f0777edefdbff 0xff87ffffffffffbf 0xffff0fffffffffff

def z41 : W := mkw 0x00101d2900000000 0x7000203a52000000 0x00001e0000000004 0x0000003c00000000

def z42 : W := mkw 0x16d735dc80000000 0x222dae6bb9000000 0xdfffffffc000007e 0x03bfffffff800000

def z43 : W := mkw 0xb6dfb7deefbdfda9 0x236dbf6fbddf7bfb 0xffffffffffffffff 0xffffffffffffffff

def z44 : W := mkw 0x09000a2014404200 0x0012001440288084 0xb9801e303c60638d 0x9773003c6078c0c7

def z45 : W := mkw 0xffb85fbb7f76fb94 0x95ff70bf76feedf7 0xfff87fffffffffdf 0xfffff0ffffffffff

def z46 : W := mkw 0x5fe6600000000000 0x0ebfccc000000000 0x5fffe00000000070 0x02bfffc000000000

def z47 : W := mkw 0x7fe67bb037605b04 0x9effccf7606ec0b6 0xfffffff03fe07ffd 0xdfffffffe07fc0ff

def z48 : W := mkw 0xe938ce2b7fffe293 0x81d2719c56ffffc5 0xf9f87e3fffffe3df 0xf7f3f0fc7fffffc7

def z49 : W := mkw 0x3f8019b023201904 0x947f003360464032 0x9f801ff003801c0c 0x4b3f003fe0070038

def z50 : W := mkw 0x4ba268b011630b06 0x9c9744d16022c616 0x0180603000638390 0x240300c06000c707

def z51 : W := mkw 0x7feefbb03ffb5b07 0x9effddf7607ff6b6 0xfffffff03ffffffd 0xffffffffe07fffff

def z52 : W := mkw 0x36c7b1d4a3a91d29 0x226d8f63a947523a 0x060781c003801c20 0x480c0f0380070038

def z53 : W := mkw 0x0000000011630002 0x800000000022c600 0x0000000000638000 0x200000000000c700

def z54 : W := mkw 0x6928c0003bfb0003 0x80d251800077f600 0x79f860003fff8051 0xe2f3f0c0007fff00

def z55 : W := mkw 0x4ba268b191600b04 0xdc9744d16322c016 0x01806031c0600390 0x040300c06380c007

def z56 : W := mkw 0x0283bbf6c5adffa4 0x10050777ed8b5bff 0xe787ffffc3ffffbf 0x7fcf0fffff87ffff

def z57 : W := mkw 0x5ff77dfd91630002 0xfebfeefbfb22c600 0xdfffffffc063807e 0x23bfffffff80c700

def z58 : W := mkw 0x00008002008c2400 0x0000010004011848 0x20000000039c7c01 0x58400000000738f8

def z59 : W := mkw 0xc9385fbb5c56fb94 0x119270bf76b8adf7 0xf9f87ffffc7fffdf 0xbff3f0fffff8ffff

def z60 : W := mkw 0x0003a046c08da4a0 0x000007408d811b49 0xe607e1cfc39ffc3b 0x7bcc0fc39f873ff8

def z61 : W := mkw 0x7ffffdfdbbfb0003 0xfefffffbfb77f600 0xffffffffffff807f 0xe3ffffffffffff00

def z62 : W := mkw 0xe938ce2b7edef699 0x01d2719c56fdbded 0xf9f87e3fffffffdf 0xfff3f0fc7fffffff

def z63 : W := mkw 0x8018060a0c146000 0x0100300c141828c0 0xf8781e0e3c1c604f 0x93f0f03c1c7838c0

def z64 : W := mkw 0x000000024004a080 0x0000000004800941 0xe180603fc07fe39b 0x37c300c07f80ffc7

def z65 : W := mkw 0xcbbbeeffddffefb0 0x019777ddffbbffdf 0xffffffffffffffff 0xffffffffffffffff

def z66 : W := mkw 0x3f80000033600000 0x847f00000066c000 0x3f8000003fe00001 0xc27f0000007fc000

def z67 : W := mkw 0x344c93002e985001 0x02689926005d30a0 0xfe7f9fc03f9c7c6d 0xdbfcff3f807f38f8

def z68 : W := mkw 0x028000924124a980 0x0005000124824953 0xe78061ffc3ffff9b 0x7fcf00c3ff87ffff

def z69 : W := mkw 0x4074440900000000 0x6a80e88812000000 0x0078000000000040 0x0000f00000000000

def z70 : W := mkw 0x800802025c56e290 0x0100100404b8adc5 0xe180603ffc7fe39b 0xb7c300c07ff8ffc7

def z71 : W := mkw 0x3f82bbb037e95b04 0x947f0577606fd2b6 0xff87fff03fffffbd 0xffff0fffe07fffff

def z72 : W := mkw 0x0283a0d481a90d20 0x00050741a903521a 0x060781c003801c20 0x480c0f0380070038

def z73 : W := mkw 0x2000020026005000 0x00400004004c00a0 0x200000003f807c01 0xd8400000007f00f8

def z74 : W := mkw 0x20001bb037605b04 0x90400037606ec0b6 0xa0001ff03fe07f8d 0xdd40003fe07fc0ff

def z75 : W := mkw 0x800802025c56e290 0x0100100404b8adc5 0x200000003c7fe381 0xb44000000078ffc7

def z76 : W := mkw 0x3d001b2036405204 0x947a0036406c80a4 0x18001e003c000004 0x8030003c00780000

def z77 : W := mkw 0x7d6cc0003bfb0003 0x8efad9800077f600 0x387800003fff8041 0xe070f000007fff00

def z78 : W := mkw 0x801117dec404fda8 0x2100222fbd8809fb 0x80001fffc0007f8e 0x1d00003fff8000ff

def z79 : W := mkw 0x000019b000000000 0x1000003360000000 0x80001ff00000000c 0x0100003fe0000000

def z80 : W := mkw 0xffffffffae9c7409 0x7fffffffff5d38e8 0xffffffffff9c7c7f 0xdbffffffffff38f8

def z81 : W := mkw 0xc038440b4816a090 0x0180708816902d41 0x4078600fc01f8052 0x2080f0c01f803f00

def z82 : W := mkw 0xb45d974e6e9cf489 0x2368bb2e9cdd39e9 0xffffffffffffffff 0xffffffffffffffff

def z83 : W := mkw 0x1f8019b000000000 0x143f003360000000 0x9f801ff00000000c 0x033f003fe0000000

def z84 : W := mkw 0x00100c2900000000 0x0000201852000000 0x80001e3fc000000e 0x0100003c7f800000

def z85 : W := mkw 0x80111fffc404e290 0x7100223fff8809c5 0x80001fffc000638e 0x1500003fff8000c7

def z86 : W := mkw 0x7feee0903bfb0903 0x8effddc12077f612 0xffffe1f03ffffff9 0xffffffc3e07fffff

def z87 : W := mkw 0xb40893022e9c7409 0x01681126045d38e8 0xbe001fc03f9c7c0d 0xdb7c003f807f38f8

def z88 : W := mkw 0xffb84e2b7f76e290 0x85ff709c56feedc5 0xfff87e3fffffe3df 0xf7fff0fc7fffffc7

def z89 : W := mkw 0x4bb3ecffc1adada0 0x009767d9ff835b5b 0xffffffffc3ffffff 0x7fffffffff87ffff

def z90 : W := mkw 0x3f82a00033e90000 0x847f05400067d200 0x7f87e0003fff8031 0xe2ff0fc0007fff00

def z91 : W := mkw 0x406fe046c89fa4a3 0x0a80dfc08d913f49 0x407fe00fc01f8072 0x2080ffc01f803f00

def z92 : W := mkw 0xa00882026fbdfda9 0x0140110404df7bfb 0x200000003fffff81 0xfc400000007fffff

def z93 : W := mkw 0x5ff7fdfd81a90d20 0x7ebfeffbfb03521a 0xdfffffffc3801c7e 0x4bbfffffff870038

def z94 : W := mkw 0xf47ff74fae9c7409 0x6be8ffee9f5d38e8 0xfe7fffcfff9c7c7f 0xdbfcffff9fff38f8

def z95 : W := mkw 0x406ee000089b0003 0x0a80ddc000113600 0x407fe000001f8070 0x2080ffc000003f00

def z96 : W := mkw 0x80100e2b4404e290 0x0100201c568809c5 0x80001e3fc000638e 0x1500003c7f8000c7

def z97 : W := mkw 0x3f80009033600900 0x847f00012066c012 0xbf8001f03fe07f89 0xdf7f0003e07fc0ff

def z98 : W := mkw 0x0b8008b011600b04 0x941700116022c016 0x0180003000600380 0x040300006000c007

def z99 : W := mkw 0x80101fbb4404fb94 0x1100203f768809f7 0x80001fffc0007f8e 0x1d00003fff8000ff

def z100 : W := mkw 0x36c6a00023a90003 0x8e6d8d4000475200 0x0607800003800020 0x400c0f0000070000

def z101 : W := mkw 0xbd5d9f6e3edc760d 0xb77abb3edc7db8ec 0xfe7f9fce3f9c7c6f 0xdbfcff3f9c7f38f8

def z102 : W := mkw 0x7ffefd293bfb0003 0xfefffdfa5277f600 0x7ffffe003fff8075 0xe2fffffc007fff00

def z103 : W := mkw 0xfd7c5f293e525219 0x23faf8be527ca4a4 0x18781e003c000044 0x8030f03c00780000

def z104 : W := mkw 0x7d6c5b203e525207 0x9efad8b6407ca4a4 0x18781e003c000044 0x8030f03c00780000

def z105 : W := mkw 0x4ba268b180000000 0x5c9744d163000000 0x01806031c0000010 0x000300c063800000

def z106 : W := mkw 0xa00882022e9c7409 0x01401104045d38e8 0x200000003f9c7c01 0xd8400000007f38f8

def z107 : W := mkw 0x0280009001200900 0x0005000120024012 0xa78001f003e07f89 0x5f4f0003e007c0ff

def z108 : W := mkw 0xfffff7defffffdab 0xafffffefbdfffffb 0xffffffffffffffff 0xffffffffffffffff

def z109 : W := mkw 0x344c80002a980001 0x0268990000553000 0x7e7f80003f9c0061 0xc2fcff00007f3800

def z110 : W := mkw 0x5fff7dfd98520000 0x7ebffefbfb30a400 0xfffffffffc7f807f 0xa3fffffffff8ff00

def z111 : W := mkw 0x3400130026005000 0x00680026004c00a0 0x18001e003c000004 0x8030003c00780000

def z112 : W := mkw 0xb45d974c2e985409 0x2368bb2e985d30a8 0x1e7f9fc03f801c64 0xc83cff3f807f0038

def z113 : W := mkw 0x49304c2900000000 0x0092609852000000 0xd9f87e3fc000005e 0x03b3f0fc7f800000

def z114 : W := mkw 0xdfff7fffdc56e290 0x7fbffeffffb8adc5 0xfffffffffc7fe3ff 0xb7fffffffff8ffc7

def z115 : W := mkw 0x34001bb026005b04 0x10680037604c00b6 0xbe001ff03f807f8d 0xdf7c003fe07f00ff

def z116 : W := mkw 0x4ba2600011630002 0x8c9744c00022c600 0x0180600000638010 0x200300c00000c700

def z117 : W := mkw 0xfffee60a3fff6003 0x8ffffdcc147ffec0 0xfffffe0e3fffe07f 0xf3fffffc1c7fffc0

def z118 : W := mkw 0x5d64400000000000 0x0ebac88000000000 0x1878000000000040 0x0030f00000000000

def z119 : W := mkw 0xb45d974e2e9c7409 0x2368bb2e9c5d38e8 0x587f9e0e3c1c0066 0x80b0ff3c1c783800

def z120 : W := mkw 0x40777dfd80000000 0x7a80eefbfb000000 0xc07fffffc000007e 0x0180ffffff800000

def z121 : W := mkw 0x16c731d480000000 0x7e2d8e63a9000000 0x060781c000000020 0x000c0f0380000000

def z122 : W := mkw 0xb45c860a2e9c6001 0x0368b90c145d38c0 0xfe7f9e0e3f9c606f 0xd3fcff3c1c7f38c0

def z123 : W := mkw 0xb45d9f6f6e9cf699 0x2368bb3ededd39ed 0xfe7f9fffff9c7fef 0xdffcff3fffff38ff

def z124 : W := mkw 0x00111dffc004ada0 0x7000223bff80095b 0x80001fffc0007f8e 0x1d00003fff8000ff

def z125 : W := mkw 0xc9384e291c524210 0x0192709c5238a484 0x18781e003c000044 0x8030f03c00780000

def z126 : W := mkw 0x4bb36cfd80000000 0x009766d9fb000000 0xdfffffffc000007e 0x03bfffffff800000

def z127 : W := mkw 0x4077644d80000000 0x6a80eec89b000000 0x407fe00fc0000072 0x0080ffc01f800000

def z128 : W := mkw 0xbfdd9ffe3ffc7f0d 0xb77fbb3ffc7ff8fe 0xffff9ffe3ffc7fef 0xdfffff3ffc7ff8ff

def z129 : W := mkw 0x200880003bfb0003 0x804011000077f600 0x200000003fff8001 0xe0400000007fff00

def z130 : W := mkw 0x4ba3e8f7c1adada0 0x5c9747d1ef835b5b 0xe787e1ffc3ffffbb 0x7fcf0fc3ff87ffff

def z131 : W := mkw 0x8019864e0c9c6400 0x0100330c9c1938c8 0xfe7f9fce3f9c7c6f 0xdbfcff3f9c7f38f8

def z132 : W := mkw 0x1f911dfd80000000 0x743f223bfb000000 0x9f801fffc000000e 0x033f003fff800000

def z133 : W := mkw 0x7ff77dfdb3600000 0xfeffeefbfb66c000 0xffffffffffe0007f 0xc3ffffffffffc000

def z134 : W := mkw 0x3680119023201904 0x946d002320464032 0x060001c003801c00 0x480c000380070038

def z135 : W := mkw 0x800002024404e290 0x01000004048809c5 0x0000000000006380 0x14000000000000c7

def z136 : W := mkw 0xa05d864e2e9c7409 0x2340bb0c9c5d38e8 0x607f800e3f9c7c63 0xd8c0ff001c7f38f8

def z137 : W := mkw 0x3455174c26005000 0x2268aa2e984c00a0 0xfe7f9fce3f807c6f 0xdbfcff3f9c7f00f8

def z138 : W := mkw 0xc038460b4c16e090 0x0180708c16982dc1 0xf8787e0ffc1fe05f 0xb3f0f0fc1ff83fc0

def z139 : W := mkw 0xc9395f6f5c56f698 0x219272bedeb8aded 0xf9f87ffffc7fffdf 0xbff3f0fffff8ffff

def z140 : W := mkw 0xc9384e2b1c566210 0x0192709c5638acc4 0xf8781e0e3c1c604f 0x93f0f03c1c7838c0

def z141 : W := mkw 0x3f801bb037605b04 0x947f0037606ec0b6 0x19801e303c600384 0x8433003c6078c007

def z142 : W := mkw 0x1455154c00000000 0x2228aa2a98000000 0xde7f9fce0000006e 0x03bcff3f9c000000

def z143 : W := mkw 0x200800003a520003 0x804010000074a400 0x000000003c000000 0x8000000000780000

def z144 : W := mkw 0x0000000011600b04 0x800000000022c016 0x0000000000600380 0x040000000000c007

def z145 : W := mkw 0x5477754d80000000 0x6aa8eeea9b000000 0xde7fffcfc000007e 0x03bcffff9f800000

def z146 : W := mkw 0xffffffffbfff740b 0xffffffffff7ffee8 0xfffffffffffffc7f 0xfbfffffffffffff8

def z147 : W := mkw 0x00111dfd80000000 0x7000223bfb000000 0x80001fffc000000e 0x0100003fff800000

def z148 : W := mkw 0x4928400018520000 0x009250800030a400 0x79f860003c7f8051 0xa2f3f0c00078ff00

def z149 : W := mkw 0x0000800001a90000 0x0000010000035200 0x2000000003ff8001 0x604000000007ff00

def z150 : W := mkw 0x0008000018520000 0x000010000030a400 0x200000003c7f8001 0xa04000000078ff00

def z151 : W := mkw 0xb6dfb74e2fbd740b 0xaf6dbf6e9c5f7ae8 0xfe7f9fce3f9c7c6f 0xdbfcff3f9c7f38f8

def z152 : W := mkw 0x3f80119033601904 0x947f00232066c032 0x3f8001c03fe01c01 0xca7f0003807fc038

def z153 : W := mkw 0xc9384e291c524210 0x0192709c5238a484 0xb9f81e303c6063cd 0x9773f03c6078c0c7

def z154 : W := mkw 0x5fe6600011630002 0x8ebfccc00022c600 0x5fffe00000638070 0x22bfffc00000c700

def z155 : W := mkw 0x0001004600042400 0x000002008c000848 0x800001ce00007c0a 0x190000039c0000f8

def z156 : W := mkw 0x4ba368f580000000 0x5c9746d1eb000000 0xc787e1ffc000003a 0x038f0fc3ff800000

def z157 : W := mkw 0x7fa27bb1b7605b04 0xdcff44f7636ec0b6 0xbf807ff1ffe07f9d 0xdf7f00ffe3ffc0ff

def z158 : W := mkw 0x5fee600018520000 0x0ebfdcc00030a400 0x7fffe0003c7f8071 0xa2ffffc00078ff00

def z159 : W := mkw 0x3fcc9bb03ff85b05 0x967f9937607ff0b6 0xffff9ff03ffc7fed 0xdfffff3fe07ff8ff

def z160 : W := mkw 0x5d777d6d80000000 0x7ebaeefadb000000 0x587ffe0fc0000076 0x00b0fffc1f800000

def z161 : W := mkw 0x028320d480000000 0x00050641a9000000 0x060781c000000020 0x000c0f0380000000

def z162 : W := mkw 0x02822090c12189a0 0x0005044121824313 0x01806031c0638390 0x240300c06380c707

def z163 : W := mkw 0x1400110000000000 0x0028002200000000 0x9e001fc00000000c 0x033c003f80000000

def z164 : W := mkw 0x1444000000000000 0x0228880000000000 0x5e7f800000000060 0x02bcff0000000000

def z165 : W := mkw 0x7fefe0d6fbffada3 0x8effdfc1adf7ff5b 0xffffe1fffffffffb 0xffffffc3ffffffff

def z166 : W := mkw 0x7feef1903bfb1907 0x9effdde32077f632 0x7fffe1c03fff9c71 0xeaffffc3807fff38

def z167 : W := mkw 0xb45d974e3fff740b 0xa368bb2e9c7ffee8 0xfe7f9fce3ffffc6f 0xfbfcff3f9c7ffff8

def z168 : W := mkw 0x3400130037605b04 0x80680026006ec0b6 0xbe001fc03fe07f8d 0xdf7c003f807fc0ff

def z169 : W := mkw 0xc07f644fc816a090 0x6b80fec89f902d41 0x407fe00fc01f8072 0x2080ffc01f803f00

def z170 : W := mkw 0xfffeee2b7fffe293 0x8ffffddc56ffffc5 0xfffffe3fffffe3ff 0xf7fffffc7fffffc7

def z171 : W := mkw 0x4ba2e00011eb0002 0x8c9745c00023d600 0x6787e00003ff8031 0x62cf0fc00007ff00

def z172 : W := mkw 0x4022600000030002 0x088044c000000600 0x0000600000038010 0x200000c000000700

def z173 : W := mkw 0xa00882027fffe293 0x8140110404ffffc5 0x200000003fffe381 0xf4400000007fffc7

def z174 : W := mkw 0x3445914422881409 0x22688b2288451028 0x060781c003801c20 0x480c0f0380070038

def z175 : W := mkw 0xffff7fffff76fb94 0xfffffefffffeedf7 0xffffffffffffffff 0xffffffffffffffff

def z176 : W := mkw 0x004c800008980001 0x0200990000113000 0x407f8000001c0060 0x0080ff0000003800

def z177 : W := mkw 0x36c7a0d6e3adada3 0x8e6d8f41adc75b5b 0xe787e1ffc3ffffbb 0x7fcf0fc3ff87ffff

def z178 : W := mkw 0xc938440b5856a090 0x0192708816b0ad41 0x79f8600ffc7f8053 0xa2f3f0c01ff8ff00

def z179 : W := mkw 0x4ba3e0d6d1efada2 0x8c9747c1ada3df5b 0xe787e1ffc3ffffbb 0x7fcf0fc3ff87ffff

def z180 : W := mkw 0x7ff77ffdb6405204 0xfeffeefffb6c80a4 0xdffffffffc00007e 0x83bffffffff80000

def z181 : W := mkw 0x0283a0d6c1adada0 0x00050741ad835b5b 0x4607e1cfc39f9c32 0x688c0fc39f873f38

def z182 : W := mkw 0x3f819bf637ec7f04 0x947f0337ec6fd8fe 0xff879ffe3ffc7faf 0xdfff0f3ffc7ff8ff

def z183 : W := mkw 0x028180d601ac2d00 0x00050301ac03585a 0xe78781fe03fc7fab 0x5fcf0f03fc07f8ff

def z184 : W := mkw 0xfffddfff7ffeff9d 0xb7fffbbffefffdff 0xffffffffffffffff 0xffffffffffffffff

def z185 : W := mkw 0xc038440b4816a090 0x0180708816902d41 0xe1f8603fc07fe3db 0x37c3f0c07f80ffc7

def z186 : W := mkw 0x000000024004a080 0x0000000004800941 0x8000003fc000638a 0x150000007f8000c7

def z187 : W := mkw 0x80111fff84047408 0x7100223fff0808e8 0x80001fffc0007c0e 0x1900003fff8000f8

def z188 : W := mkw 0x36c7b1d4a2881409 0x7e6d8f63a9451028 0x060781c003801c20 0x480c0f0380070038

def z189 : W := mkw 0x7feee8b03bfb0b07 0x9effddd16077f616 0x7fffe0303fff83f1 0xe6ffffc0607fff07

def z190 : W := mkw 0x3680139037605b04 0x946d0027206ec0b6 0x260001c03fe07f81 0xdc4c0003807fc0ff

def z191 : W := mkw 0x00010046c004a4a0 0x000002008d800949 0x0000000fc0000002 0x000000001f800000

def z192 : W := mkw 0x028320d481200900 0x00050641a9024012 0xe787e1ffc3e07fbb 0x5fcf0fc3ff87c0ff

def z193 : W := mkw 0xc97f6e6fdc56e290 0x6b92fedcdfb8adc5 0xf9fffe3ffc7fe3ff 0xb7f3fffc7ff8ffc7

def z194 : W := mkw 0x7feeea203ffb4203 0x8effddd4407ff684 0xfffffe303fffe3fd 0xf7fffffc607fffc7

def z195 : W := mkw 0x0282a00241adada0 0x0005054004835b5b 0x6787e00003ffffb1 0x7ecf0fc00007ffff

def z196 : W := mkw 0x3680139027205904 0x946d0027204e40b2 0xbe001fc03f807c0d 0xdb7c003f807f00f8

def z197 : W := mkw 0x7fff7dfdba520003 0xfefffefbfb74a400 0xdffffffffc00007e 0x83bffffffff80000

def z198 : W := mkw 0x4ba268b1d1638bb0 0x009744d163a2c717 0x01806031c0638390 0x240300c06380c707

def z199 : W := mkw 0x36c731d4a3201904 0xfe6d8e63a9464032 0x060781c003801c20 0x480c0f0380070038

def z200 : W := mkw 0x000180d6c1adada0 0x00000301ad835b5b 0xa00001ffc3ffff8b 0x7d400003ff87ffff

def z201 : W := mkw 0x3f8019b033600000 0x947f00336066c000 0xbf801ff03fe0000d 0xc37f003fe07fc000

def z202 : W := mkw 0x7fe6e00023a90003 0x8effcdc000475200 0x5fffe00003800070 0x42bfffc000070000

def z203 : W := mkw 0x028320d6c125ada0 0x00050641ad824b5b 0x818061ffc063ff9a 0x3d0300c3ff80c7ff

def z204 : W := mkw 0x36c7a0d4a3a90d23 0x8e6d8f41a947521a 0x060781c003801c20 0x480c0f0380070038

def z205 : W := mkw 0xdfff7ffd9c524210 0x7fbffefffb38a484 0xdffffffffc00007e 0x83bffffffff80000

def z206 : W := mkw 0x2000000023201904 0x8040000000464032 0x0000000003801c00 0x4800000000070038

def z207 : W := mkw 0x4920400000000000 0x0092408000000000 0x59f8600000000050 0x02b3f0c000000000

def z208 : W := mkw 0x8018060a5c56e290 0x0100300c14b8adc5 0xf8781e0e3c7fe3cf 0xb7f0f03c1c78ffc7

def z209 : W := mkw 0x7fa05bb17762db94 0x94ff40b762eec5b7 0xbf807ff1ffe3ff9d 0xff7f00ffe3ffc7ff

def z210 : W := mkw 0x1f8019b001200900 0x143f003360024012 0xbf801ff003e07f8d 0x5f7f003fe007c0ff

def z211 : W := mkw 0xc9384e2b5c56e290 0x0192709c56b8adc5 0x98781e3ffc0063ce 0x9530f03c7ff800c7

def z212 : W := mkw 0xfffeffbb7ffffb97 0x9ffffdff76fffff7 0xffffffffffffffff 0xffffffffffffffff

def z213 : W := mkw 0xc97dce6f5cdee699 0x2392fb9cdeb9bdcd 0xf9fffe3ffc7fe3ff 0xb7f3fffc7ff8ffc7

def z214 : W := mkw 0x1f8339f480000000 0x143f0673e9000000 0xdf87ffffc000003e 0x03bf0fffff800000

def z215 : W := mkw 0x4ba26090d16389a2 0x8c9744c121a2c713 0x01806031c0638390 0x240300c06380c707

def z216 : W := mkw 0x945d174e0c146000 0x2328ba2e9c1828c0 0xfe7f9fce3c1c606f 0x93fcff3f9c7838c0

def z217 : W := mkw 0x0b800ab015604b00 0x00170015602ac096 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z218 : W := mkw 0x000111d480000000 0x70000223a9000000 0x000001c000000000 0x0000000380000000

def z219 : W := mkw 0x5d755d6d00000000 0x22baeabada000000 0xdfffffffc000007e 0x03bfffffff800000

def z220 : W := mkw 0x0b8228b0d1618ba4 0x9417045161a2c317 0x01806031c0638390 0x240300c06380c707

def z221 : W := mkw 0x228aa0003bfb0003 0x804515400077f600 0x6787e0003fff8031 0xe2cf0fc0007fff00

def z222 : W := mkw 0xb6dfb7deafbd7d29 0x236dbf6fbd5f7afa 0xfe7f9fce3f9c7c6f 0xdbfcff3f9c7f38f8

def z223 : W := mkw 0x0011044d80000000 0x600022089b000000 0x0000000fc0000002 0x000000001f800000

def z224 : W := mkw 0x8000020204047408 0x01000004040808e8 0x0000000000007c00 0x18000000000000f8

def z225 : W := mkw 0xc938ce2b5dffefb0 0x0192719c56bbffdf 0xf9f87e3fffffffdf 0xfff3f0fc7fffffff

def z226 : W := mkw 0x2000020037605b04 0x80400004006ec0b6 0x200000003fe07f81 0xdc400000007fc0ff

def z227 : W := mkw 0x4ba2600000000000 0x0c9744c000000000 0x0180600000000010 0x000300c000000000

def z228 : W := mkw 0x0000082140008290 0x0000001042800105 0x00000031c0000380 0x0400000063800007

def z229 : W := mkw 0xb45c970a2e9c7409 0x2368b92e145d38e8 0x38781e003f9c7c45 0xd870f03c007f38f8

def z230 : W := mkw 0xc9304e2b4404e290 0x0192609c568809c5 0xd9f87e3fc00063de 0x17b3f0fc7f8000c7

def z231 : W := mkw 0xbf901fbb7764fb94 0x957f203f76eec9f7 0xbf801fffffe07f8f 0xdf7f003fffffc0ff

def z232 : W := mkw 0x1454150800000000 0x2228a82a10000000 0x18781e0000000044 0x0030f03c00000000

def z233 : W := mkw 0x000008b000000b04 0x1000001160000016 0x0000003000000380 0x0400000060000007

def z234 : W := mkw 0xc97eee2b5cdfe293 0x0b92fddc56b9bfc5 0xf9fffe3ffc7fe3ff 0xb7f3fffc7ff8ffc7

def z235 : W := mkw 0x7fa85bb03f725b04 0x94ff50b7607ee4b6 0xfff87ff03fffffdd 0xfffff0ffe07fffff

def z236 : W := mkw 0x0282200000000000 0x0005044000000000 0x4787e00000000030 0x028f0fc000000000

def z237 : W := mkw 0x0000800000880000 0x0000010000011000 0x66078000039c0021 0x42cc0f0000073800

def z238 : W := mkw 0x3680139027205900 0x006d0027204e40b2 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z239 : W := mkw 0x3400110022001000 0x0068002200440020 0x060001c003801c00 0x480c000380070038

def z240 : W := mkw 0x000100d480000000 0x00000201a9000000 0x800001ffc000000a 0x01000003ff800000

def z241 : W := mkw 0x00008002408da4a0 0x0000010004811b49 0x00000000001f8000 0x2000000000003f00

def z242 : W := mkw 0x0282a09001a90900 0x0005054120035212 0xe787e1f003ffffb9 0x7fcf0fc3e007ffff

def z243 : W := mkw 0x80180e2b5c56e290 0x0100301c56b8adc5 0xa0001e3ffc7fe38f 0xb540003c7ff8ffc7

def z244 : W := mkw 0x4928400018520000 0x009250800030a400 0x187800003c000040 0x8030f00000780000

def z245 : W := mkw 0x7ffffffdbffb5b07 0xfefffffffb7ff6b6 0xffffffffffffffff 0xffffffffffffffff

def z246 : W := mkw 0xdfff7dffc816a090 0x7fbffefbff902d41 0xdfffffffc01f807e 0x23bfffffff803f00

def z247 : W := mkw 0x7d6cc0003ada0001 0x02fad9800075b400 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z248 : W := mkw 0x00001b2004005204 0x10000036400800a4 0x00001e0000000004 0x0000003c00000000

def z249 : W := mkw 0x14551dfd80000000 0x7228aa3bfb000000 0xde7f9fffc000006e 0x03bcff3fff800000

def z250 : W := mkw 0x80180e2b4c14e290 0x0100301c569829c5 0xf8781e3ffc1c63cf 0x97f0f03c7ff838c7

def z251 : W := mkw 0x028320d480000000 0x00050641a9000000 0xc787e1ffc000003a 0x038f0fc3ff800000

def z252 : W := mkw 0x5ff7fdffc1adada0 0x7ebfeffbff835b5b 0xffffffffc3ffffff 0x7fffffffff87ffff

def z253 : W := mkw 0x7fefe0463bff2403 0x8effdfc08c77fe48 0xffffe1ce3ffffc7b 0xfbffffc39c7ffff8

def z254 : W := mkw 0x4baae00019fb0000 0x009755c00033f600 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z255 : W := mkw 0x5ff66c2900000000 0x0ebfecd852000000 0xdffffe3fc000007e 0x03bffffc7f800000

def z256 : W := mkw 0x0283a0d481a90d20 0x00050741a903521a 0x6787e1c003ff9c31 0x6acf0fc38007ff38

def z257 : W := mkw 0x00022000c00180a0 0x0000044001800301 0x00006001c0038010 0x200000c003800700

def z258 : W := mkw 0xb45d174c2e105009 0x2368ba2e985c20a0 0xde7f9fce3c00006e 0x83bcff3f9c780000

def z259 : W := mkw 0x7ffffdfffbffada3 0xfefffffbfff7ff5b 0xffffffffffffffff 0xffffffffffffffff

def z260 : W := mkw 0x0282a00001a90000 0x0005054000035200 0x0607800003800020 0x400c0f0000070000

def z261 : W := mkw 0xc939ce6f5cdee690 0x0192739cdeb9bdcd 0xffffffffffffffff 0xffffffffffffffff

def z262 : W := mkw 0x8018060a4c14e080 0x0100300c149829c1 0xf9f87e3ffc7fe3df 0xb7f3f0fc7ff8ffc7

def z263 : W := mkw 0xb45d9ffe2e9c7f0d 0x3368bb3ffc5d38fe 0xfe7f9ffe3f9c7fef 0xdffcff3ffc7f38ff

def z264 : W := mkw 0x0000000000000000 0x0000000000000000 0xa180003000606389 0x174300006000c0c7

def z265 : W := mkw 0x746ee0002a9b0003 0x0ae8ddc000553600 0x7e7fe0003f9f8071 0xe2fcffc0007f3f00

def z266 : W := mkw 0xdffe6e2b5c56e290 0x0fbffcdc56b8adc5 0xfffffe3ffc7fe3ff 0xb7fffffc7ff8ffc7

def z267 : W := mkw 0x0b80000011600000 0x841700000022c000 0x0180000000600000 0x000300000000c000

def z268 : W := mkw 0x4030440900000000 0x0080608812000000 0x4078600fc0000052 0x0080f0c01f800000

def z269 : W := mkw 0x76eee0002bbb0003 0x8eedddc000577600 0x467fe000039f8070 0x608cffc000073f00

def z270 : W := mkw 0x344d91442a981409 0x22689b2288553028 0x7e7f81c03f9c1c61 0xcafcff03807f3838

def z271 : W := mkw 0xc03be44fc89fa4b0 0x018077c89f913f49 0x407fe00fc01f8072 0x2080ffc01f803f00

def z272 : W := mkw 0x3445934426885409 0x22688b26884d10a8 0xbe079fc03f807c2d 0xdb7c0f3f807f00f8

def z273 : W := mkw 0xbf981fba3f747b04 0x957f303f747ee8f6 0xfff81ffe3ffc7fcf 0xdffff03ffc7ff8ff

def z274 : W := mkw 0xcbb84ebb5d76eb90 0x0197709d76baedd7 0xfff87fffffffffdf 0xfffff0ffffffffff

def z275 : W := mkw 0x0000800241adada0 0x0000010004835b5b 0x2000000003ffff81 0x7c4000000007ffff

def z276 : W := mkw 0x5d745d2900000000 0x7ebae8ba52000000 0x18781e0000000044 0x0030f03c00000000

def z277 : W := mkw 0xfd7c4e2b7e56e293 0x8ffaf89c56fcadc5 0xf9f87e3ffc7fe3df 0xb7f3f0fc7ff8ffc7

def z278 : W := mkw 0x0000000001200900 0x0000000000024012 0x2000000003e07f81 0x5c4000000007c0ff

def z279 : W := mkw 0x4920482100000000 0x0092409042000000 0x01806031c0000010 0x000300c063800000

def z280 : W := mkw 0x8293b7dec5adfda8 0x2105276fbd8b5bfb 0xe787ffffc3ffffbf 0x7fcf0fffff87ffff

def z281 : W := mkw 0x801806080c104000 0x0100300c10182080 0x18781e003c000044 0x8030f03c00780000

def z282 : W := mkw 0x0000800241adada0 0x0000010004835b5b 0xe180603fc3ffff9b 0x7fc300c07f87ffff

def z283 : W := mkw 0x09001bb014405b04 0x10120037602880b6 0xb9801ff03c607f8d 0x9f73003fe078c0ff

def z284 : W := mkw 0x7feee2003ffb5b07 0x8effddc4007ff6b6 0x7fffe0003ffffff1 0xfeffffc0007fffff

def z285 : W := mkw 0x0280809241adada0 0x0005010124835b5b 0xa78001f003ffff89 0x7f4f0003e007ffff

def z286 : W := mkw 0x0280009001200904 0x9405000120024012 0x0000000000000000 0x0000000000000000

def z287 : W := mkw 0xc9284a235c56e290 0x0192509446b8adc5 0x21806031fc7fe391 0xb44300c063f8ffc7

def z288 : W := mkw 0x36cea0003bfb0003 0x8e6d9d400077f600 0x260780003fff8021 0xe04c0f00007fff00

def z289 : W := mkw 0x0282a090c1a989a0 0x0005054121835313 0x6787e031c3ff83b1 0x66cf0fc06387ff07

def z290 : W := mkw 0x5ff77dfdd0428290 0x7ebfeefbfba08505 0xdfffffffc06383fe 0x27bfffffff80c707

def z291 : W := mkw 0xbfdd9ffe2e9c7409 0x377fbb3ffc5d38e8 0xffff9ffe3f9c7c6f 0xdbffff3ffc7f38f8

def z292 : W := mkw 0x4928482158528290 0x0092509042b0a505 0x79f86031fc7f83d1 0xa6f3f0c063f8ff07

def z293 : W := mkw 0xfd7c4e293e524213 0x8ffaf89c527ca484 0x18781e003c000044 0x8030f03c00780000

def z294 : W := mkw 0x4bb26cb980000000 0x5c9764d973000000 0xd9f87e3fc000005e 0x03b3f0fc7f800000

def z295 : W := mkw 0xfd7c5f2b7e56f299 0x23faf8be56fcade5 0xf9f87e3ffc7fe3df 0xb7f3f0fc7ff8ffc7

def z296 : W := mkw 0x028320d6c004ada0 0x00050641ad80095b 0xc787e1ffc0007fba 0x1f8f0fc3ff8000ff

def z297 : W := mkw 0x000180d6c08cada0 0x00000301ad81195b 0xe60781ffc39c7fab 0x5fcc0f03ff8738ff

def z298 : W := mkw 0x3f801bb036405204 0x947f0037606c80a4 0x9f801ff03c00000c 0x833f003fe0780000

def z299 : W := mkw 0x7feee0027bffa083 0x8effddc004f7ff41 0xffffe03fffffe3fb 0xf7ffffc07fffffc7

def z300 : W := mkw 0x02822090c12189a0 0x0005044121824313 0xa78061f1c3e3ff99 0x7f4f00c3e387c7ff

def z301 : W := mkw 0xa018860a2e9c7409 0x0140310c145d38e8 0xf8781e0e3f9c7c4f 0xdbf0f03c1c7f38f8

def z302 : W := mkw 0x8011974e048c7408 0x2100232e9c0918e8 0xe6079fce039c7c2f 0x5bcc0f3f9c0738f8

def z303 : W := mkw 0xffff7ffdae105009 0x7ffffefffb5c20a0 0xdffffffffc00007e 0x83bffffffff80000

def z304 : W := mkw 0x36c591d423a81d0d 0xb66d8b23a847503a 0x060781c003801c20 0x480c0f0380070038

def z305 : W := mkw 0xffffe44e3bff240b 0xafffffc89c77fe48 0x7fffe00e3fff8073 0xe2ffffc01c7fff00

def z306 : W := mkw 0x3f80020037605b04 0x847f0004006ec0b6 0x3f8000003fe07f81 0xde7f0000007fc0ff

def z307 : W := mkw 0x7fefe046fbffa4a3 0x8effdfc08df7ff49 0x7fffe00fffff8073 0xe2ffffc01fffff00

def z308 : W := mkw 0x49304c2900000000 0x0092609852000000 0x18781e0000000044 0x0030f03c00000000

def z309 : W := mkw 0x00011bf6c404ffa4 0x10000237ed8809ff 0x80001fffc0007f8e 0x1d00003fff8000ff

def z310 : W := mkw 0x344c00002a100001 0x0268980000542000 0x187800003c000040 0x8030f00000780000

def z311 : W := mkw 0x3f83a0d6f3edada0 0x847f0741ade7db5b 0xff87e1ffffffffbb 0xffff0fc3ffffffff

def z312 : W := mkw 0x16c7b1d6c1adada0 0x7e2d8f63ad835b5b 0xe787e1ffc3ffffbb 0x7fcf0fc3ff87ffff

def z313 : W := mkw 0x4ba2682151638292 0x8c9744d042a2c705 0x01806031c0638390 0x240300c06380c707

def z314 : W := mkw 0x5ff77dfd81200900 0x7ebfeefbfb024012 0xffffffffc3e07fff 0x5fffffffff87c0ff

def z315 : W := mkw 0x805c040808100009 0x2300b80810102000 0x0078000000000040 0x0000f00000000000

def z316 : W := mkw 0x3fc59bf437e85f0d 0xb67f8b37e86fd0be 0xbf879ff03fe07fad 0xdf7f0f3fe07fc0ff

def z317 : W := mkw 0x496ee00018db0003 0x0a92ddc00031b600 0x79ffe0003c7f8071 0xa2f3ffc00078ff00

def z318 : W := mkw 0x3f911ffdb7605b04 0xf47f223ffb6ec0b6 0xbf801fffffe07f8f 0xdf7f003fffffc0ff

def z319 : W := mkw 0x0283a0d6c1adada0 0x00050741ad835b5b 0x860781ffc3807faa 0x5d0c0f03ff8700ff

def z320 : W := mkw 0x36801bb027205b04 0x946d0037604e40b6 0x86001ff003807f8c 0x5d0c003fe00700ff

def z321 : W := mkw 0x7feef9b03bfb0003 0x9effddf36077f600 0xfffffff03fff807d 0xe3ffffffe07fff00

def z322 : W := mkw 0x0000000000000000 0x0000000000000000 0xc180603fc000001a 0x038300c07f800000

def z323 : W := mkw 0x5ff77ffd84005b04 0x7ebfeefffb0800b6 0xdfffffffc0007ffe 0x1fbfffffff8000ff

def z324 : W := mkw 0xa00882023fff740b 0x81401104047ffee8 0x200000003ffffc01 0xf8400000007ffff8

def z325 : W := mkw 0x80100e2904004210 0x0100201c52080084 0x00001e0000000004 0x0000003c00000000

def z326 : W := mkw 0x7fa840003b720000 0x84ff50800076e400 0x7ff860003fff8051 0xe2fff0c0007fff00

def z327 : W := mkw 0x4920482100000000 0x5c92409042000000 0x0000000000000000 0x0000000000000000

def z328 : W := mkw 0x5ff77dfd91600b04 0xfebfeefbfb22c016 0xdfffffffc06003fe 0x07bfffffff80c007

def z329 : W := mkw 0x0045804400880409 0x22008b0088011008 0x0007800000000020 0x00000f0000000000

def z330 : W := mkw 0x00111ffd84005b04 0x7000223ffb0800b6 0x80001fffc0007f8e 0x1d00003fff8000ff

def z331 : W := mkw 0x2000000033600000 0x804000000066c000 0x200000003fe00001 0xc0400000007fc000

def z332 : W := mkw 0x7feee8217bfb8293 0x8effddd042f7f705 0x7fffe031ffff83f1 0xe6ffffc063ffff07

def z333 : W := mkw 0xb45d974e3ffc7f0d 0xa368bb2e9c7ff8fe 0xfe7f9fce3ffc7fef 0xdffcff3f9c7ff8ff

def z334 : W := mkw 0x4ba268b1d0428290 0x5c9744d163a08505 0x01806031c0638390 0x240300c06380c707

def z335 : W := mkw 0xfd7dd74e3ede7409 0x23fafbae9c7dbce8 0xffffffce3ffffc7f 0xfbffffff9c7ffff8

def z336 : W := mkw 0xc07dc44f489ea499 0x2380fb889e913d49 0x407fe00fc01f8072 0x2080ffc01f803f00

def z337 : W := mkw 0xffffffffbffc7f0d 0xffffffffff7ff8fe 0xfffffffffffc7fff 0xdffffffffffff8ff

def z338 : W := mkw 0xfffff74e3fff740b 0xafffffee9c7ffee8 0xffffffce3ffffc7f 0xfbffffff9c7ffff8

def z339 : W := mkw 0x0900082010400204 0x9412001040208004 0x0000000000000000 0x0000000000000000

def z340 : W := mkw 0x16c7b1d481a90d20 0x7e2d8f63a903521a 0x060781c003801c20 0x480c0f0380070038

def z341 : W := mkw 0xfd7c5f292e105009 0x7ffaf8be525c20a0 0x18781e003c000044 0x8030f03c00780000

def z342 : W := mkw 0xc07fe44f889c2409 0x6b80ffc89f113848 0x407fe00fc01c0072 0x0080ffc01f803800

def z343 : W := mkw 0x1f83b9f6c1adada0 0x143f0773ed835b5b 0xff87ffffc3ffffbf 0x7fff0fffff87ffff

def z344 : W := mkw 0xfd385f2b7e56f290 0x01fa70be56fcade5 0xfff87fffffffffdf 0xfffff0ffffffffff

def z345 : W := mkw 0xfd7ddf6f2e9c7409 0x23fafbbede5d38e8 0xffffffffff9c7c7f 0xdbffffffffff38f8

def z346 : W := mkw 0x3d001b2037605b04 0x947a0036406ec0b6 0x38001e003fe07f85 0xdc70003c007fc0ff

def z347 : W := mkw 0x5fe679b000000000 0x1ebfccf360000000 0xdffffff00000007c 0x03bfffffe0000000

def z348 : W := mkw 0x16d7b5dec1adada0 0x222daf6bbd835b5b 0xffffffffc3ffffff 0x7fffffffff87ffff

def z349 : W := mkw 0x7fee60003a520003 0x8effdcc00074a400 0x5fffe0003c000070 0x82bfffc000780000

def z350 : W := mkw 0x0003a04480890420 0x0000074089011208 0x0007800000000020 0x00000f0000000000

def z351 : W := mkw 0xb6dfb7deae9c7409 0x236dbf6fbd5d38e8 0xffffffffff9c7c7f 0xdbffffffffff38f8

def z352 : W := mkw 0x200882003ffb5b07 0x80401104007ff6b6 0x200000003fffff81 0xfc400000007fffff

def z353 : W := mkw 0x0b83aaf6d5edefa0 0x00170755edabdbdf 0xff87ffffffffffbf 0xffff0fffffffffff

def z354 : W := mkw 0xb45d974e7edef699 0x2368bb2e9cfdbded 0xfe7f9fce3fffffef 0xfffcff3f9c7fffff

def z355 : W := mkw 0x3f800a2037604200 0x847f0014406ec084 0xbf801e303fe0638d 0xd77f003c607fc0c7

def z356 : W := mkw 0x0280009001200900 0x0005000120024012 0x0180003000600380 0x040300006000c007

def z357 : W := mkw 0x028320d4c12189a0 0x00050641a9824313 0xc787e1ffc06383ba 0x278f0fc3ff80c707

def z358 : W := mkw 0x3d001b2036405200 0x007a0036406c80a4 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z359 : W := mkw 0x0b8008b000000000 0x1417001160000000 0x0180003000000000 0x0003000060000000

def z360 : W := mkw 0xb45c17082e105009 0x2368b82e105c20a0 0xbe781fc03f807c4d 0xdb7cf03f807f00f8

def z361 : W := mkw 0x3f83bbf4b7e95f24 0x947f0777e96fd2be 0xbf879ff03fe07fad 0xdf7f0f3fe07fc0ff

def z362 : W := mkw 0x34459146228c3409 0x22688b228c451868 0xe60781ce039c7c2b 0x5bcc0f039c0738f8

def z363 : W := mkw 0xbfdd974e3ffc7409 0xa77fbb2e9c7ff8e8 0xffff9fce3ffc7c6f 0xdbffff3f9c7ff8f8

def z364 : W := mkw 0x3fcc80003bf80001 0x867f99000077f000 0x7fff80003ffc0061 0xc2ffff00007ff800

def z365 : W := mkw 0xa00882027edef699 0x0140110404fdbded 0x200000003fffff81 0xfc400000007fffff

def z366 : W := mkw 0x56f775dd80000000 0x7eadeeebbb000000 0x467fe1cfc0000072 0x008cffc39f800000

def z367 : W := mkw 0x4ba3e8f7d1efafb0 0x009747d1efa3df5f 0xe787e1ffc3ffffbb 0x7fcf0fc3ff87ffff

def z368 : W := mkw 0x0010040800000000 0x0000200810000000 0xd8781e0e0000004e 0x03b0f03c1c000000

def z369 : W := mkw 0x000000024004ada0 0x000000000480095b 0x0000000000007f80 0x1c000000000000ff

def z370 : W := mkw 0x0280000001200000 0x0005000000024000 0x2780000003e00001 0x424f00000007c000

def z371 : W := mkw 0xa019974e2e9c7409 0x2140332e9c5d38e8 0xa0001fce3f9c7c0f 0xd940003f9c7f38f8

def z372 : W := mkw 0xc92842025c56e290 0x0192508404b8adc5 0x79f860003c7fe3d1 0xb6f3f0c00078ffc7

def z373 : W := mkw 0x7ffffdfdaa980001 0x7efffffbfb553000 0xffffffffff9c007f 0xc3ffffffffff3800

def z374 : W := mkw 0x5fe779f580000000 0x7ebfcef3eb000000 0x0787e1f1c0000030 0x000f0fc3e3800000

def z375 : W := mkw 0x36cea0002bb90001 0x026d9d4000577200 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z376 : W := mkw 0x49284a201c524200 0x009250944038a484 0xf9f87e303c7fe3dd 0xb7f3f0fc6078ffc7

def z377 : W := mkw 0x7fefe0d4bbfb0003 0x8effdfc1a977f600 0xffffe1ffffff807b 0xe3ffffc3ffffff00

def z378 : W := mkw 0x7fefe0d4bbfb0d23 0x8effdfc1a977f61a 0x7fffe1c03fff9c71 0xeaffffc3807fff38

def z379 : W := mkw 0x8011044e00042408 0x210022089c000848 0x0000000e00000002 0x000000001c000000

def z380 : W := mkw 0x8019174e0c147408 0x2100322e9c1828e8 0xf8781fce3c1c7c4f 0x9bf0f03f9c7838f8

def z381 : W := mkw 0xc9384e291c524210 0x0192709c5238a484 0xd9f87e3ffc00005e 0x83b3f0fc7ff80000

def z382 : W := mkw 0x2000800022881409 0x0040010000451028 0x0000000003801c00 0x4800000000070038

def z383 : W := mkw 0x0283a0d481a90d20 0x00050741a903521a 0xa78781f003e07fa9 0x5f4f0f03e007c0ff

def z384 : W := mkw 0x7feefb203ffb5207 0x9effddf6407ff6a4 0x7ffffe003fff8075 0xe2fffffc007fff00

def z385 : W := mkw 0x3f801b2037605204 0x947f0036406ec0a4 0x3f801e003fe00005 0xc27f003c007fc000

def z386 : W := mkw 0x00018046408ca480 0x000003008c811949 0xe787e1ffc3ffffbb 0x7fcf0fc3ff87ffff

def z387 : W := mkw 0x80110effc404efb0 0x0100221dff8809df 0x80001fffc0007f8e 0x1d00003fff8000ff

def z388 : W := mkw 0xbf911ffe37647f0c 0xb57f223ffc6ec8fe 0xbf801ffe3fe07f8f 0xdf7f003ffc7fc0ff

def z389 : W := mkw 0x0b800ab015604b04 0x94170015602ac096 0xb9801e303c60638d 0x9773003c6078c0c7

def z390 : W := mkw 0xffbbffffffffffb4 0x95ff77ffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z391 : W := mkw 0x5ffffdfd889b0003 0x7ebffffbfb113600 0xdfffffffc01f807e 0x23bfffffff803f00

def z392 : W := mkw 0x49204a215442c290 0x0092409442a88585 0xb9807e31fc63e39d 0xb77300fc63f8c7c7

def z393 : W := mkw 0xfd7c57083e52500b 0xaffaf8ae107ca4a0 0x18781e003c000044 0x8030f03c00780000

def z394 : W := mkw 0xb6dfb74e2fbd7409 0x236dbf6e9c5f7ae8 0xffffffce3ffffc7f 0xfbffffff9c7ffff8

def z395 : W := mkw 0xfd7ddf6f3ede7619 0x23fafbbede7dbcec 0xfe7f9fce3f9c7c6f 0xdbfcff3f9c7f38f8

def z396 : W := mkw 0x1fd51dfc00000000 0x363faa3bf8000000 0xdfff9ffe0000006e 0x03bfff3ffc000000

def z397 : W := mkw 0x0282209080000000 0x5c05044121000000 0x0000000000000000 0x0000000000000000

def z398 : W := mkw 0xffeee2027fffe293 0x8fffddc404ffffc5 0x7fffe0003fffe3f1 0xf6ffffc0007fffc7

def z399 : W := mkw 0x3d001b2036405204 0x947a0036406c80a4 0xb9801e303c60638d 0x9773003c6078c0c7

def z400 : W := mkw 0xdffffdff889c2409 0x7fbffffbff113848 0xdfffffffc01c007e 0x03bfffffff803800

def z401 : W := mkw 0x3400110022001004 0x9468002200440020 0x0000000000000000 0x0000000000000000

def z402 : W := mkw 0x36cfa0d6ebbdada1 0x026d9f41add77b5b 0xffffe1fffffffffb 0xffffffc3ffffffff

def z403 : W := mkw 0xfd7cce2b7edee291 0x03faf99c56fdbdc5 0xfffffe3fffffe3ff 0xf7fffffc7fffffc7

def z404 : W := mkw 0x7fec5bb03f725b07 0x9effd8b7607ee4b6 0xbff81ff03fe07fcd 0xdf7ff03fe07fc0ff

def z405 : W := mkw 0x36c7b1d4a3a90003 0xfe6d8f63a9475200 0x060781c003800020 0x400c0f0380070000

def z406 : W := mkw 0xb45d9fffae9c7409 0x7368bb3fff5d38e8 0xfe7f9fffff9c7c6f 0xdbfcff3fffff38f8

def z407 : W := mkw 0x829ba6decdbdeda0 0x0105374dbd9b7bdb 0xffffffffffffffff 0xffffffffffffffff

def z408 : W := mkw 0x0000009000000900 0x0000000120000012 0x800001f000007f88 0x1d000003e00000ff

def z409 : W := mkw 0xc038460b5c56e290 0x0180708c16b8adc5 0x6078600ffc7fe3d3 0xb4c0f0c01ff8ffc7

def z410 : W := mkw 0xc93bee6fdcdfe6b0 0x019277dcdfb9bfcd 0xf9fffe3ffc7fe3ff 0xb7f3fffc7ff8ffc7

def z411 : W := mkw 0x2000020036405204 0x80400004006c80a4 0x000000003c000000 0x8000000000780000

def z412 : W := mkw 0x3f801bb037605b04 0x947f0037606ec0b6 0x1e001fc03f801c04 0xc83c003f807f0038

def z413 : W := mkw 0x49304c2950428290 0x0092609852a08505 0xd9f87e3fc06383de 0x27b3f0fc7f80c707

def z414 : W := mkw 0x406c400008120003 0x0a80d88000102400 0x0078000000000040 0x0000f00000000000

def z415 : W := mkw 0xdd7c5f2b5c56e290 0x7fbaf8be56b8adc5 0xf9f87e3ffc7fe3df 0xb7f3f0fc7ff8ffc7

def z416 : W := mkw 0x0000000200042000 0x0000000004000840 0xe000000e001c600b 0x13c000001c0038c0

def z417 : W := mkw 0x5feee000089b0003 0x0ebfddc000113600 0x5fffe000001f8070 0x22bfffc000003f00

def z418 : W := mkw 0x3683b3d6e7adfda0 0x006d0767adcf5bfb 0xff87ffffffffffbf 0xffff0fffffffffff

def z419 : W := mkw 0x000100d480000d20 0x00000201a900001a 0x000001c000001c00 0x0800000380000038

def z420 : W := mkw 0x028100d6c124ada0 0x00050201ad82495b 0xa78001ffc3e07f8b 0x5f4f0003ff87c0ff

def z421 : W := mkw 0x7d7c5d293a520003 0xfefaf8ba5274a400 0x18781e003c000044 0x8030f03c00780000

def z422 : W := mkw 0x1f801bb014404200 0x143f003760288084 0xbf801ff03c60638d 0x977f003fe078c0c7

def z423 : W := mkw 0x3455954c22881409 0x2268ab2a98451028 0xde7f9fce03801c6e 0x4bbcff3f9c070038

def z424 : W := mkw 0x7ff7fffff7edffa4 0xfeffefffffefdbff 0xffffffffffffffff 0xffffffffffffffff

def z425 : W := mkw 0xcbba6ebbdc56e290 0x5d9774dd77b8adc5 0xf9f87e3ffc7fe3df 0xb7f3f0fc7ff8ffc7

def z426 : W := mkw 0x0282200001210002 0x8c05044000024200 0x0000000000000000 0x0000000000000000

def z427 : W := mkw 0x3f8008b033600b04 0x947f00116066c016 0x3f8000303fe00381 0xc67f0000607fc007

def z428 : W := mkw 0xe9384e2b7f76fb94 0x81d2709c56feedf7 0xf9f87e3fffffffdf 0xfff3f0fc7fffffff

def z429 : W := mkw 0xb411174e26047408 0x2168222e9c4c08e8 0xbe001fce3f807c0f 0xdb7c003f9c7f00f8

def z430 : W := mkw 0x0900082010400200 0x0012001040208004 0x0180003000600380 0x040300006000c007

def z431 : W := mkw 0xcbba6ebbdd77ebb0 0x019774dd77baefd7 0xf9f87e3ffc7fe3df 0xb7f3f0fc7ff8ffc7

def z432 : W := mkw 0x0000130004005000 0x00000026000800a0 0x80001fc000007c0c 0x1900003f800000f8

def z433 : W := mkw 0x1fc739f480000000 0x7e3f8e73e9000000 0x9f879ff00000002c 0x033f0f3fe0000000

def z434 : W := mkw 0xdd7c5f291c524210 0x7fbaf8be5238a484 0x18781e003c000044 0x8030f03c00780000

def z435 : W := mkw 0x0000000000000000 0x0000000000000000 0xa60001c003807c09 0x5b4c0003800700f8

def z436 : W := mkw 0x3d001bb036405b04 0x947a0037606c80b6 0x98001ff03c007f8c 0x9d30003fe07800ff

def z437 : W := mkw 0x0900082000000000 0x0012001040000000 0x99801e300000000c 0x0333003c60000000

def z438 : W := mkw 0xfffffffe3fff7f0f 0xbffffffffc7ffefe 0xfffffffe3fffffff 0xfffffffffc7fffff

def z439 : W := mkw 0x000008b180000000 0x5000001163000000 0x00000031c0000000 0x0000000063800000

def z440 : W := mkw 0x228ba0d6fbffada3 0x80451741adf7ff5b 0xe787e1ffffffffbb 0xffcf0fc3ffffffff

def z441 : W := mkw 0x945d954e089c2409 0x2328bb2a9c113848 0xde7f9fce001c006e 0x03bcff3f9c003800

def z442 : W := mkw 0x4066600000000000 0x0a80ccc000000000 0x407fe00000000070 0x0080ffc000000000

def z443 : W := mkw 0x7fb05fb937605b04 0x94ff60bf726ec0b6 0xfff87fffffe07fdf 0xdffff0ffffffc0ff

def z444 : W := mkw 0x00000090c00089a0 0x0000000121800113 0x00000031c0000380 0x0400000063800007

def z445 : W := mkw 0x492048235046a290 0x0092409046a08d45 0xe180603fc07fe39b 0x37c300c07f80ffc7

def z446 : W := mkw 0x0001804641adada0 0x000003008c835b5b 0xe60781ce03ffffab 0x7fcc0f039c07ffff

def z447 : W := mkw 0x7feff1443bfb140b 0xaeffdfe28877f628 0x7fffe1c03fff9c71 0xeaffffc3807fff38

def z448 : W := mkw 0xc9384e2b5c56e290 0x0192709c56b8adc5 0x38781e003c7fe3c5 0xb470f03c0078ffc7

def z449 : W := mkw 0xc9384c2b4816a090 0x0192709856902d41 0xd9f87e3fc01f805e 0x23b3f0fc7f803f00

def z450 : W := mkw 0xdd7d5f6f5c56e290 0x23bafabedeb8adc5 0xfffffffffc7fe3ff 0xb7fffffffff8ffc7

def z451 : W := mkw 0x028320d6c004a080 0x00050641ad800941 0xe787e1ffc07fe3bb 0x37cf0fc3ff80ffc7

def z452 : W := mkw 0xcbbb6effdc56e290 0x019776ddffb8adc5 0xfffffffffc7fe3ff 0xb7fffffffff8ffc7

def z453 : W := mkw 0x5fe6e00001a90000 0x0ebfcdc000035200 0x7fffe00003ff8071 0x62ffffc00007ff00

def z454 : W := mkw 0x200880027bffada3 0x8040110004f7ff5b 0x200000003fffff81 0xfc400000007fffff

def z455 : W := mkw 0x7d6ee0003adb0003 0x8efaddc00075b600 0x587fe0003c1f8070 0xa0b0ffc000783f00

def z456 : W := mkw 0x42f764dd80000000 0x6a85eec9bb000000 0xc7ffe1ffc000007a 0x038fffc3ff800000

def z457 : W := mkw 0xfffff74e2e9c7409 0x2fffffee9c5d38e8 0xffffffce3f9c7c7f 0xdbffffff9c7f38f8

def z458 : W := mkw 0x02822092c125a9a0 0x0005044125824b53 0xe180603fc07fe39b 0x37c300c07f80ffc7

def z459 : W := mkw 0x5fe7e0d6c1adada0 0x0ebfcfc1ad835b5b 0xffffe1ffc3fffffb 0x7fffffc3ff87ffff

def z460 : W := mkw 0xdff77fffc404e290 0x7fbfeeffff8809c5 0xdfffffffc00063fe 0x17bfffffff8000c7

def z461 : W := mkw 0x02801bb005205b04 0x10050037600a40b6 0xa7801ff003e07f8d 0x5f4f003fe007c0ff

def z462 : W := mkw 0x7feee0003bfb0003 0x8effddc00077f600 0x1e7f80003f800060 0xc03cff00007f0000

def z463 : W := mkw 0x7ffeec293bfb0003 0x8efffdd85277f600 0xfffffe3fffff807f 0xe3fffffc7fffff00

def z464 : W := mkw 0x8010060a04046000 0x0100200c140808c0 0x80001e0e0000600e 0x1100003c1c0000c0

def z465 : W := mkw 0x7feee0027bffada3 0x8effddc004f7ff5b 0x7fffe0003ffffff1 0xfeffffc0007fffff

def z466 : W := mkw 0x0047204480000000 0x6a008e4089000000 0x0007800000000020 0x00000f0000000000

def z467 : W := mkw 0x89100e2b5444e290 0x0112201c56a889c5 0xb9801e3ffc60638f 0x9773003c7ff8c0c7

def z468 : W := mkw 0xfd7dd74e3ede740b 0xaffafbae9c7dbce8 0xfe7f9fce3f9c7c6f 0xdbfcff3f9c7f38f8

def z469 : W := mkw 0x606ee0003bfb0003 0x8ac0ddc00077f600 0x607fe0003fff8071 0xe0c0ffc0007fff00

def z470 : W := mkw 0x00088000089b0003 0x0000110000113600 0x00000000001f8000 0x2000000000003f00

def z471 : W := mkw 0x492840025856a080 0x0092508004b0ad41 0xf9f8603ffc7fe3db 0xb7f3f0c07ff8ffc7

def z472 : W := mkw 0x1f801bb004005b04 0x143f0037600800b6 0x9f801ff000007f8c 0x1f3f003fe00000ff

def z473 : W := mkw 0x0001004400000000 0x0000020088000000 0xc60781ce0000002a 0x038c0f039c000000

def z474 : W := mkw 0x5fe760d480000000 0x0ebfcec1a9000000 0xdfffe1ffc000007a 0x03bfffc3ff800000

def z475 : W := mkw 0x3fc73bf4b7605b04 0xfe7f8e77e96ec0b6 0xbf879ff03fe07fad 0xdf7f0f3fe07fc0ff

def z476 : W := mkw 0x5fe771d480000000 0x7ebfcee3a9000000 0x5fffe1c000000070 0x02bfffc380000000

def z477 : W := mkw 0x7fec40003b720003 0x8effd8800076e400 0x3ff800003fe00041 0xc27ff000007fc000

def z478 : W := mkw 0x3f823bb0f761dba4 0x947f047761eec3b7 0xbf807ff1ffe3ff9d 0xff7f00ffe3ffc7ff

def z479 : W := mkw 0xf47dd74f6e9ef499 0x23e8fbae9edd3de9 0xfe7fffcfff9ffc7f 0xfbfcffff9fff3ff8

def z480 : W := mkw 0xb6dd97de2fbc7d09 0x236dbb2fbc5f78fa 0xffff9ffe3ffc7fef 0xdfffff3ffc7ff8ff

def z481 : W := mkw 0x5ff67db980000000 0x7ebfecfb73000000 0x19f87e31c0000054 0x0033f0fc63800000

def z482 : W := mkw 0x200880002a980001 0x0040110000553000 0x200000003f9c0001 0xc0400000007f3800

def z483 : W := mkw 0x0b8008b011600b04 0x941700116022c016 0xa78001f003e07f89 0x5f4f0003e007c0ff

def z484 : W := mkw 0xc2bbe4dfc9bfadb0 0x018577c9bf937f5b 0xe7ffe1ffc3fffffb 0x7fcfffc3ff87ffff

def z485 : W := mkw 0x0900000010400000 0x0012000000208000 0x398000003c600001 0x827300000078c000

def z486 : W := mkw 0x7feee8b1bbfb0003 0xdeffddd16377f600 0x7fffe031ffff8071 0xe2ffffc063ffff00

def z487 : W := mkw 0x0280009000000000 0x0005000120000000 0x878001f000000008 0x030f0003e0000000

def z488 : W := mkw 0x4077e44fc08da4a0 0x6a80efc89f811b49 0x407fe00fc01f8072 0x2080ffc01f803f00

def z489 : W := mkw 0x5ff67d2900000000 0x7ebfecfa52000000 0x5ffffe0000000074 0x02bffffc00000000

def z490 : W := mkw 0x1445114400000000 0x22288a2288000000 0x060781c000000020 0x000c0f0380000000

def z491 : W := mkw 0x7d6cc0003ada0003 0x8efad9800075b400 0x7e7f80003f9c0061 0xc2fcff00007f3800

def z492 : W := mkw 0x3f801bb27764fb84 0x947f003764eec9f7 0xff807fffffffff9f 0xffff00ffffffffff

def z493 : W := mkw 0xb45c97082e985009 0x2368b92e105d30a0 0x7e7f9e003f9c0065 0xc2fcff3c007f3800

def z494 : W := mkw 0x5ff77dffc004a080 0x7ebfeefbff800941 0xffffffffc07fe3ff 0x37ffffffff80ffc7

def z495 : W := mkw 0x805d864e0c9c6409 0x2300bb0c9c1938c8 0xf87f9e0e3c1c606f 0x93f0ff3c1c7838c0

def z496 : W := mkw 0x5ff45db900000000 0x7ebfe8bb72000000 0x9ff81ff00000004c 0x033ff03fe0000000

def z497 : W := mkw 0x0280009001200900 0x0005000120024012 0x060001c003801c00 0x480c000380070038

def z498 : W := mkw 0x0000020014404200 0x0000000400288084 0x200000003c606381 0x944000000078c0c7

def z499 : W := mkw 0x7ff7fdfda3a90003 0xfeffeffbfb475200 0xdfffffffc380007e 0x43bfffffff870000

def z500 : W := mkw 0x800802001c524210 0x010010040038a484 0x000000003c000000 0x8000000000780000

def z501 : W := mkw 0x7feffbf6ffffffa7 0x9effdff7edffffff 0xffffffffffffffff 0xffffffffffffffff

def z502 : W := mkw 0xffb85fb93f725b14 0x95ff70bf727ee4b6 0xbff81ff03fe07fcd 0xdf7ff03fe07fc0ff

def z503 : W := mkw 0x34019346268c7400 0x006803268c4d18e8 0xfe079fce3f9c7c2f 0xdbfc0f3f9c7f38f8

def z504 : W := mkw 0x89080a225c56e290 0x0112101444b8adc5 0xb9801e303c7fe38d 0xb773003c6078ffc7

def z505 : W := mkw 0x4ba268b191630002 0xdc9744d16322c600 0x01806031c0638010 0x200300c06380c700

def z506 : W := mkw 0x36cea0002bb90003 0x8e6d9d4000577200 0x7e7f80003f9c0061 0xc2fcff00007f3800

def z507 : W := mkw 0x000000024004a080 0x0000000004800941 0x20000000007fe381 0x344000000000ffc7

def z508 : W := mkw 0x3680000023200000 0x846d000000464000 0x0600000003800000 0x400c000000070000

def z509 : W := mkw 0x7ff77ffda6005000 0x7effeefffb4c00a0 0xffffffffff807c7f 0xdbffffffffff00f8

def z510 : W := mkw 0x89180e2a1c546200 0x0112301c5438a8c4 0xf9f81e3e3c7c63cf 0x97f3f03c7c78f8c7

def z511 : W := mkw 0x2000820277edffa4 0x8040010404efdbff 0x200000003fffff81 0xfc400000007fffff

def z512 : W := mkw 0xc9384e2b0c146000 0x0192709c561828c0 0xf9f87e3ffc1c605f 0x93f3f0fc7ff838c0

def z513 : W := mkw 0x0283a0d681ad2d20 0x00050741ad035a5a 0xe60781ce039c7c2b 0x5bcc0f039c0738f8

def z514 : W := mkw 0x345d954c2a980001 0x2268bb2a98553000 0xfe7f9fce3f9c006f 0xc3fcff3f9c7f3800

def z515 : W := mkw 0x800802020c146000 0x01001004041828c0 0x200000003c1c6001 0x90400000007838c0

def z516 : W := mkw 0x0055044c00000000 0x2200aa0898000000 0x407f800e00000062 0x0080ff001c000000

def z517 : W := mkw 0x0283a0d6808c2400 0x00050741ad011848 0xe787e1ffc39c7c3b 0x5bcf0fc3ff8738f8

def z518 : W := mkw 0xffffffffffffe293 0xffffffffffffffc5 0xffffffffffffe3ff 0xf7ffffffffffffc7

def z519 : W := mkw 0x7feff1d4bbfb0003 0xfeffdfe3a977f600 0x7fffe1c03fff8071 0xe2ffffc3807fff00

def z520 : W := mkw 0xfffeee293ffb4213 0x8ffffddc527ff684 0x7ffffe003fff8075 0xe2fffffc007fff00

def z521 : W := mkw 0x7feef3003ffb5003 0x8effdde6007ff6a0 0xffffffc03ffffc7d 0xfbffffff807ffff8

def z522 : W := mkw 0x16c6200000000000 0x0e2d8c4000000000 0x0607800000000020 0x000c0f0000000000

def z523 : W := mkw 0x4920400010420002 0x8c92408000208400 0x0000000000000000 0x0000000000000000

def z524 : W := mkw 0x805d974e0c9c7409 0x2300bb2e9c1938e8 0xc07f9fce001c7c6e 0x1980ff3f9c0038f8

def z525 : W := mkw 0x407fe44d889b0003 0x6a80ffc89b113600 0x407fe00fc01f8072 0x2080ffc01f803f00

def z526 : W := mkw 0x6baae0003bfb0003 0x8cd755c00077f600 0x218060003fff8011 0xe04300c0007fff00

def z527 : W := mkw 0xfffffffffedef699 0x7ffffffffffdbded 0xffffffffffffffff 0xffffffffffffffff

def z528 : W := mkw 0x0000020004005b04 0x00000004000800b6 0x0000000000007f80 0x1c000000000000ff

def z529 : W := mkw 0x0000000050428290 0x0000000000a08505 0x0000000000638380 0x240000000000c707

def z530 : W := mkw 0x42eee00009bb0003 0x0a85ddc000137600 0x67ffe00003ff8071 0x62cfffc00007ff00

def z531 : W := mkw 0xffffffffffffffb9 0x23ffffffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z532 : W := mkw 0x3fc6bbb037e95b07 0x9e7f8d77606fd2b6 0xbf879ff03fe07fad 0xdf7f0f3fe07fc0ff

def z533 : W := mkw 0x36c7b14423a9140b 0xae6d8f6288475228 0x060781c003801c20 0x480c0f0380070038

def z534 : W := mkw 0x3fc6a00033e90003 0x8e7f8d400067d200 0x3f8780003fe00021 0xc27f0f00007fc000

def z535 : W := mkw 0x3f811bf6f764ffa4 0x947f0237edeec9ff 0xbf801fffffe07f8f 0xdf7f003fffffc0ff

def z536 : W := mkw 0x5ff77dfd80000000 0x7ebfeefbfb000000 0x1e7f9fc000000064 0x003cff3f80000000

def z537 : W := mkw 0xc07ee40b489fa093 0x0b80fdc816913f41 0x407fe00fc01f8072 0x2080ffc01f803f00

def z538 : W := mkw 0xa00802002e105009 0x01401004005c20a0 0x000000003c000000 0x8000000000780000

def z539 : W := mkw 0x2280029037605b04 0x80450005206ec0b6 0xa78001f03fe07f89 0xdf4f0003e07fc0ff

def z540 : W := mkw 0x4920400010420000 0x0092408000208400 0x0180600000638010 0x200300c00000c700

def z541 : W := mkw 0x7ff77dfda3201904 0xfeffeefbfb464032 0xdfffffffc3801c7e 0x4bbfffffff870038

def z542 : W := mkw 0x4babe0d6d9ffada0 0x009757c1adb3ff5b 0xffffe1fffffffffb 0xffffffc3ffffffff

def z543 : W := mkw 0x000000024004a080 0x0000000004800941 0x4000600fc01f8012 0x208000c01f803f00

def z544 : W := mkw 0x3400000022000000 0x0068000000440000 0x3e0000003f800001 0xc27c0000007f0000

def z545 : W := mkw 0x0000119000001904 0x1000002320000032 0x000001c000001c00 0x0800000380000038

def z546 : W := mkw 0xb6dd97de2fbc7d0d 0xb76dbb2fbc5f78fa 0xfe7f9fce3f9c7c6f 0xdbfcff3f9c7f38f8

def z547 : W := mkw 0x5fe668b180000000 0x5ebfccd163000000 0x5fffe031c0000070 0x02bfffc063800000

def z548 : W := mkw 0x7fe6e00033eb0003 0x8effcdc00067d600 0x0787e00003e38030 0x600f0fc00007c700

def z549 : W := mkw 0xb44c82022e9c7409 0x03689904045d38e8 0x7e7f80003f9c7c61 0xdafcff00007f38f8

def z550 : W := mkw 0x3444000022000003 0x8e68880000440000 0x0000000000000000 0x0000000000000000

def z551 : W := mkw 0x3f889bb03ffb5b07 0x947f1137607ff6b6 0xbf801ff03fffff8d 0xff7f003fe07fffff

def z552 : W := mkw 0x5ff7754c00000000 0x2ebfeeea98000000 0xdfffffce0000007e 0x03bfffff9c000000

def z553 : W := mkw 0x8010040b4004a090 0x0100200816800941 0x0000000fc0000002 0x000000001f800000

def z554 : W := mkw 0x2000800023a90003 0x8040010000475200 0x0000000003800000 0x4000000000070000

def z555 : W := mkw 0x7feee090fbfb89a3 0x8effddc121f7f713 0x7fffe031ffff83f1 0xe6ffffc063ffff07

def z556 : W := mkw 0x3f80130037605000 0x847f0026006ec0a0 0xbf801fc03fe07c0d 0xdb7f003f807fc0f8

def z557 : W := mkw 0xb45c170a2e147009 0x2368b82e145c28e0 0xf8781e0e3c1c604f 0x93f0f03c1c7838c0

def z558 : W := mkw 0x80111ffe04047f0c 0x3100223ffc0808fe 0x80001ffe00007f8e 0x1d00003ffc0000ff

def z559 : W := mkw 0xb455974e268c7409 0x2368ab2e9c4d18e8 0x86079fce03807c2e 0x590c0f3f9c0700f8

def z560 : W := mkw 0xc038440908120010 0x0180708812102400 0x0078000000000040 0x0000f00000000000

def z561 : W := mkw 0x0008000008100000 0x0000100000102000 0x787800003c1c0041 0x82f0f00000783800

def z562 : W := mkw 0x80100e2b4404e290 0x0100201c568809c5 0xe1807e3fc07fe39f 0x37c300fc7f80ffc7

def z563 : W := mkw 0x5d745d2900000000 0x7ebae8ba52000000 0xd9f87e3fc000005e 0x03b3f0fc7f800000

def z564 : W := mkw 0x1680119000000000 0x142d002320000000 0x060001c000000000 0x000c000380000000

def z565 : W := mkw 0x9455174e04047408 0x2328aa2e9c0808e8 0xde7f9fce00007c6e 0x1bbcff3f9c0000f8

def z566 : W := mkw 0xb6dfb7deae9c7409 0x7f6dbf6fbd5d38e8 0xfe7f9fce3f9c7c6f 0xdbfcff3f9c7f38f8

def z567 : W := mkw 0x00000000412189a0 0x0000000000824313 0x0000000000638380 0x240000000000c707

def z568 : W := mkw 0xfd7ddf6f2e9c7409 0x7ffafbbede5d38e8 0xfe7f9fce3f9c7c6f 0xdbfcff3f9c7f38f8

def z569 : W := mkw 0x5ff7fdff808c2400 0x7ebfeffbff011848 0xffffffffc39c7c7f 0x5bffffffff8738f8

def z570 : W := mkw 0x0046a00000890003 0x0a008d4000011200 0x0007800000000020 0x00000f0000000000

def z571 : W := mkw 0xb45d974e6fbdfda9 0x2368bb2e9cdf7bfb 0xfe7f9fce3fffffef 0xfffcff3f9c7fffff

def z572 : W := mkw 0xc9394effdc56efb0 0x0192729dffb8addf 0xf9f87ffffc7fffdf 0xbff3f0fffff8ffff

def z573 : W := mkw 0xc9395fffdc56e290 0x719272bfffb8adc5 0xf9f87ffffc7fe3df 0xb7f3f0fffff8ffc7

def z574 : W := mkw 0x0000000040008080 0x0000000000800101 0x01806031c0638390 0x240300c06380c707

def z575 : W := mkw 0x49384c2918520000 0x009270985230a400 0xf9f87e3ffc7f805f 0xa3f3f0fc7ff8ff00

def z576 : W := mkw 0xc9384e291c524210 0x0192709c5238a484 0x79f87e003c7f8055 0xa2f3f0fc0078ff00

def z577 : W := mkw 0x02933dfd80000000 0x7005267bfb000000 0xc787ffffc000003e 0x038f0fffff800000

def z578 : W := mkw 0x42f7e4dfc1adada0 0x6a85efc9bf835b5b 0xe7ffe1ffc3fffffb 0x7fcfffc3ff87ffff

def z579 : W := mkw 0x82dfa4dec9bdada9 0x2305bf49bd937b5b 0xe7ffe1ffc3fffffb 0x7fcfffc3ff87ffff

def z580 : W := mkw 0xbf889bb23ffc7f0d 0x957f1137647ff8fe 0xbf801ff03ffc7f8d 0xdf7f003fe07ff8ff

def z581 : W := mkw 0x0283a0d481a90d20 0x00050741a903521a 0xc787e1ffc3801c3a 0x4b8f0fc3ff870038

def z582 : W := mkw 0x0001114400001408 0x2000022288000028 0x000001c000001c00 0x0800000380000038

def z583 : W := mkw 0xbfdfbffefffdffad 0xb77fbf7ffdfffbff 0xffffffffffffffff 0xffffffffffffffff

def z584 : W := mkw 0x0b83a8f6d1edafa4 0x94170751eda3db5f 0xe787e1ffc3ffffbb 0x7fcf0fc3ff87ffff

def z585 : W := mkw 0x4baa600019730002 0x8c9754c00032e600 0x79f860003c7f8051 0xa2f3f0c00078ff00

def z586 : W := mkw 0x4beee00019fb0003 0x8e97ddc00033f600 0x41ffe000007f8070 0x2083ffc00000ff00

def z587 : W := mkw 0x0003a046c08da4a0 0x000007408d811b49 0xe187e03fc07fe3bb 0x37c30fc07f80ffc7

def z588 : W := mkw 0x1455954e008c2400 0x2228ab2a9c011848 0xfe7f9fce039c7c6f 0x5bfcff3f9c0738f8

def z589 : W := mkw 0x8293aeffc5adefb0 0x0105275dff8b5bdf 0xe787ffffc3ffffbf 0x7fcf0fffff87ffff

def z590 : W := mkw 0x3444800022880001 0x0268890000451000 0x0607800003800020 0x400c0f0000070000

def z591 : W := mkw 0x805d844e089c2409 0x2300bb089c113848 0xe67f81ce039c7c6b 0x5bccff039c0738f8

def z592 : W := mkw 0xfd385f2b7e56f294 0x95fa70be56fcade5 0xf9f87e3ffc7fe3df 0xb7f3f0fc7ff8ffc7

def z593 : W := mkw 0x5ff77dffc004ada0 0x7ebfeefbff80095b 0xdfffffffc0007ffe 0x1fbfffffff8000ff

def z594 : W := mkw 0xbf881bb27f76fb94 0x957f103764feedf7 0xbf801ff03fffff8d 0xff7f003fe07fffff

def z595 : W := mkw 0xb45fb74eee9df4a9 0x2368bf6e9ddd3be9 0xfe7fffcfff9ffc7f 0xfbfcffff9fff3ff8

def z596 : W := mkw 0x7fee60003b730003 0x8effdcc00076e600 0x19f860003c638050 0xa033f0c00078c700

def z597 : W := mkw 0x0003a046c1adada0 0x000007408d835b5b 0x6007e00fc3ffffb3 0x7cc00fc01f87ffff

def z598 : W := mkw 0x7fe6600033600000 0x8effccc00066c000 0x7fffe0003fe00071 0xc2ffffc0007fc000

def z599 : W := mkw 0x800800024816a090 0x0100100004902d41 0x00000000001f8000 0x2000000000003f00

def z600 : W := mkw 0x2b800ab037605b04 0x94570015606ec0b6 0x218000303fe07f81 0xdc430000607fc0ff

def z601 : W := mkw 0x7ff45fb937605b04 0xfeffe8bf726ec0b6 0xbff81ff03fe07fcd 0xdf7ff03fe07fc0ff

def z602 : W := mkw 0xfffef7083ffb500b 0xaffffdee107ff6a0 0x7ffffe003fff8075 0xe2fffffc007fff00

def z603 : W := mkw 0x0283a0d6c1adada0 0x00050741ad835b5b 0x260781c003ffffa1 0x7c4c0f038007ffff

def z604 : W := mkw 0xcbba6e2b5d77e292 0x8d9774dc56baefc5 0xf9f87e3ffc7fe3df 0xb7f3f0fc7ff8ffc7

def z605 : W := mkw 0x5fa279b180000000 0x5cbf44f363000000 0x9f807ff1c000001c 0x033f00ffe3800000

def z606 : W := mkw 0x8018040a08142000 0x0100300814102840 0x4078000e001c0042 0x0080f0001c003800

def z607 : W := mkw 0x828ba2d6ddffefb0 0x01051745adbbffdf 0xe787e1ffffffffbb 0xffcf0fc3ffffffff

def z608 : W := mkw 0x3f833bf4b7605b04 0x947f0677e96ec0b6 0xff87ffffffe07fbf 0xdfff0fffffffc0ff

def z609 : W := mkw 0x5ff7644d80000000 0x6ebfeec89b000000 0x5fffe00fc0000072 0x02bfffc01f800000

def z610 : W := mkw 0xfd385f293e525214 0x95fa70be527ca4a4 0x18781e003c000044 0x8030f03c00780000

def z611 : W := mkw 0x3d00000032400000 0x847a000000648000 0x180000003c000000 0x8030000000780000

def z612 : W := mkw 0x0000000000000000 0x0000000000000000 0x61806000007f8011 0x22c300c00000ff00

def z613 : W := mkw 0x3444110022001009 0x2268882200440020 0x0000000000000000 0x0000000000000000

def z614 : W := mkw 0x0282a092c1adada0 0x0005054125835b5b 0x21806031c3ffff91 0x7c4300c06387ffff

def z615 : W := mkw 0xdfff7fff8c146000 0x7fbffeffff1828c0 0xfffffffffc1c607f 0x93fffffffff838c0

def z616 : W := mkw 0x36c6a00023a90003 0x8e6d8d4000475200 0x6787e00003ff8031 0x62cf0fc00007ff00

def z617 : W := mkw 0x4028400008120000 0x0080508000102400 0x40786000001f8050 0x2080f0c000003f00

def z618 : W := mkw 0x8010170804005008 0x2100202e100800a0 0x00001e0000000004 0x0000003c00000000

def z619 : W := mkw 0x3d001b2036405204 0x947a0036406c80a4 0xbe001fc03f807c0d 0xdb7c003f807f00f8

def z620 : W := mkw 0xa00802027f76fb94 0x8140100404feedf7 0x200000003fffff81 0xfc400000007fffff

def z621 : W := mkw 0xb44d93462e9c7409 0x23689b268c5d38e8 0x260781c03f9c7c21 0xd84c0f03807f38f8

def z622 : W := mkw 0xc9384e2b5c56e290 0x0192709c56b8adc5 0x58787e0ffc1f8056 0xa0b0f0fc1ff83f00

def z623 : W := mkw 0x00018046008c2400 0x000003008c011848 0x4007800e001c0022 0x00800f001c003800

def z624 : W := mkw 0xdfb85fbb5c56e290 0x15bf70bf76b8adc5 0xfff87ffffc7fe3df 0xb7fff0fffff8ffc7

def z625 : W := mkw 0x7d745f2936405204 0xfefae8be526c80a4 0x18781e003c000044 0x8030f03c00780000

def z626 : W := mkw 0x0282200001210000 0x0005044000024200 0x0180600000638010 0x200300c00000c700

def z627 : W := mkw 0xbfdc1fb83f705b0d 0xb77fb83f707ee0b6 0xbff81ff03fe07fcd 0xdf7ff03fe07fc0ff

def z628 : W := mkw 0x5d755dfd80000000 0x7ebaeabbfb000000 0x98781fffc000004e 0x0130f03fff800000

def z629 : W := mkw 0xb45d174e2e147409 0x2368ba2e9c5c28e8 0x98781fce3c007c4e 0x9930f03f9c7800f8

def z630 : W := mkw 0x7d6c40003a520003 0x8efad8800074a400 0x79f860003c7f8051 0xa2f3f0c00078ff00

def z631 : W := mkw 0x49304e2914404200 0x0092609c52288084 0xf9f87e3ffc6063df 0x97f3f0fc7ff8c0c7

def z632 : W := mkw 0x4020400140028090 0x0080408002800501 0x00006001c0038010 0x200000c003800700

def z633 : W := mkw 0x5fb05db900000000 0x14bf60bb72000000 0xdff87fffc000005e 0x03bff0ffff800000

def z634 : W := mkw 0x16d73dfd80000000 0x7e2dae7bfb000000 0x86079fffc000002e 0x010c0f3fff800000

def z635 : W := mkw 0x0003204480000000 0x0000064089000000 0x4007e00fc0000032 0x00800fc01f800000

def z636 : W := mkw 0xc9384e295c52c290 0x0192709c52b8a585 0x19f87e31fc6383d4 0xa433f0fc63f8c707

def z637 : W := mkw 0xc0384e2b4c16e290 0x0180709c56982dc5 0xc0787e3fc01fe3de 0x3580f0fc7f803fc7

def z638 : W := mkw 0xdfffffffddffefb0 0x7fbfffffffbbffdf 0xffffffffffffffff 0xffffffffffffffff

def z639 : W := mkw 0x5d755d6d00000000 0x7ebaeabada000000 0xde7f9fce0000006e 0x03bcff3f9c000000

def z640 : W := mkw 0x3f801bb026005000 0x147f0037604c00a0 0xbf801ff03f807c0d 0xdb7f003fe07f00f8

def z641 : W := mkw 0x0001804400880400 0x0000030088011008 0x060781c003801c20 0x480c0f0380070038

def z642 : W := mkw 0x0283a0d6c08da4a0 0x00050741ad811b49 0xc787e1ffc01f803a 0x238f0fc3ff803f00

def z643 : W := mkw 0x4ba268b1c12189a0 0x5c9744d163824313 0x01806031c0638390 0x240300c06380c707

def z644 : W := mkw 0x5ff7fdfd81a90000 0x7ebfeffbfb035200 0xffffffffc3ff807f 0x63ffffffff87ff00

def z645 : W := mkw 0x0282209081210920 0x0005044121024212 0x0000000000000000 0x0000000000000000

def z646 : W := mkw 0x3683b1d6e3adbda4 0x946d0763adc75b7b 0xe787e1ffc3ffffbb 0x7fcf0fc3ff87ffff

def z647 : W := mkw 0x7feee0002a980001 0x0effddc000553000 0x7fffe0003f9c0071 0xc2ffffc0007f3800

def z648 : W := mkw 0x16d735dc80000000 0x7e2dae6bb9000000 0xde7f9fce0000006e 0x03bcff3f9c000000

def z649 : W := mkw 0x0000800001a90d20 0x000001000003521a 0x0000000003801c00 0x4800000000070038

def z650 : W := mkw 0x5ff77ffd94404200 0x7ebfeefffb288084 0xfffffffffc6063ff 0x97fffffffff8c0c7

def z651 : W := mkw 0x7ffff54c3bfb0003 0xaeffffea9877f600 0xffffffce3fff807f 0xe3ffffff9c7fff00

def z652 : W := mkw 0x0282209080000000 0x0005044121000000 0x01806031c0000010 0x000300c063800000

def z653 : W := mkw 0x344d80462a9c2401 0x02689b008c553848 0xfe7f81ce3f9c7c6b 0xdbfcff039c7f38f8

def z654 : W := mkw 0x800882025dffefb0 0x0100110404bbffdf 0x200000003fffff81 0xfc400000007fffff

def z655 : W := mkw 0xb418170a2e147000 0x0168302e145c28e0 0xfe781fce3f9c7c4f 0xdbfcf03f9c7f38f8

def z656 : W := mkw 0x0283a04601ad2400 0x000507408c035a48 0xe787e1ce03fffc3b 0x7bcf0fc39c07fff8

def z657 : W := mkw 0x16c731d480000000 0x7e2d8e63a9000000 0xc787e1ffc000003a 0x038f0fc3ff800000

def z658 : W := mkw 0x2283a2d6f7edffa4 0x80450745adefdbff 0xe787e1ffffffffbb 0xffcf0fc3ffffffff

def z659 : W := mkw 0x3fd51ffc37605b04 0xb67faa3ff86ec0b6 0xffff9ffe3fe07fef 0xdfffff3ffc7fc0ff

def z660 : W := mkw 0x000100d6c004ada0 0x00000201ad80095b 0xe18061ffc07fff9b 0x3fc300c3ff80ffff

def z661 : W := mkw 0x1f80000000000000 0x043f000000000000 0x1f80000000000000 0x023f000000000000

def z662 : W := mkw 0xa28ba2d6efbdfda9 0x01451745addf7bfb 0xe787e1ffffffffbb 0xffcf0fc3ffffffff

def z663 : W := mkw 0x1f8019b011600b04 0x943f00336022c016 0x9f801ff00060038c 0x073f003fe000c007

def z664 : W := mkw 0xffeee2023fff740b 0x8fffddc4047ffee8 0x7fffe0003ffffc71 0xfaffffc0007ffff8

def z665 : W := mkw 0x4bf76cfd80000000 0x7e97eed9fb000000 0x41ffe03fc0000072 0x0083ffc07f800000

def z666 : W := mkw 0x0283a0d6c1adada0 0x00050741ad835b5b 0x4187e03fc07f83b2 0x24830fc07f80ff07

def z667 : W := mkw 0x49304c2b4004a080 0x0092609856800941 0xf9f87e3fc07fe3df 0x37f3f0fc7f80ffc7

def z668 : W := mkw 0x1444110000000000 0x7e28882200000000 0x0000000000000000 0x0000000000000000

def z669 : W := mkw 0xc9384c2b5856a290 0x0192709856b0ad45 0x41f8603fc07f83d2 0x2483f0c07f80ff07

def z670 : W := mkw 0x5ff77dfdc12189a0 0x7ebfeefbfb824313 0xdfffffffc06383fe 0x27bfffffff80c707

def z671 : W := mkw 0x4ba048b151628b94 0x9497409162a2c517 0x01806031c0638390 0x240300c06380c707

def z672 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z673 : W := mkw 0x3683b1d4a3a91d24 0x946d0763a947523a 0x060781c003801c20 0x480c0f0380070038

def z674 : W := mkw 0x29000a2037605b04 0x80520014406ec0b6 0xb9801e303fe07f8d 0xdf73003c607fc0ff

def z675 : W := mkw 0xa00982462e9c7409 0x014013048c5d38e8 0xe60781ce3f9c7c2b 0xdbcc0f039c7f38f8

def z676 : W := mkw 0xffffeeffffffefb3 0x8fffffddffffffdf 0xffffffffffffffff 0xffffffffffffffff

def z677 : W := mkw 0x7fffe44dbbfb0003 0xeeffffc89b77f600 0x7fffe00fffff8073 0xe2ffffc01fffff00

def z678 : W := mkw 0xbd5c1f283e50520d 0xb77ab83e507ca0a4 0x18781e003c000044 0x8030f03c00780000

def z679 : W := mkw 0xc9304e2b5446e290 0x0192609c56a88dc5 0x81807e3fc063e39e 0x350300fc7f80c7c7

def z680 : W := mkw 0x09000a225444e280 0x0012001444a889c5 0xf9807e3ffc7fe39f 0xb7f300fc7ff8ffc7

def z681 : W := mkw 0x0002a00000890000 0x0000054000011200 0x4007e000001f8030 0x20800fc000003f00

def z682 : W := mkw 0x3f809bb277edffa4 0x947f013764efdbff 0xbf801ff03fffff8d 0xff7f003fe07fffff

def z683 : W := mkw 0x7fa2600033630002 0x8cff44c00066c600 0x3f8060003fe38011 0xe27f00c0007fc700

def z684 : W := mkw 0xc07fe44e089f240b 0x2b80ffc89c113e48 0x407fe00e001f8072 0x2080ffc01c003f00

def z685 : W := mkw 0x0282a00241ada080 0x0005054004835b41 0xe787e03fc3ffe3bb 0x77cf0fc07f87ffc7

def z686 : W := mkw 0x4920482110420210 0x0092409042208404 0x0000000000000000 0x0000000000000000

def z687 : W := mkw 0x0283a0d4c1a98da0 0x00050741a983531b 0x0787e1f1c3e39fb0 0x6c0f0fc3e387c73f

def z688 : W := mkw 0xbd5d9f6e3edc7609 0x237abb3edc7db8ec 0xffff9ffe3ffc7fef 0xdfffff3ffc7ff8ff

def z689 : W := mkw 0x0283a046c1ada4a0 0x000507408d835b49 0x6787e00fc3ff8033 0x62cf0fc01f87ff00

def z690 : W := mkw 0xb45d844e2a9c2409 0x2368bb089c553848 0x7e7f800e3f9c0063 0xc2fcff001c7f3800

def z691 : W := mkw 0x0000020004004000 0x0000000400080080 0xb8001e003c00600d 0x9370003c007800c0

def z692 : W := mkw 0x0293bdffc1adada0 0x7005277bff835b5b 0xe787ffffc3ffffbf 0x7fcf0fffff87ffff

def z693 : W := mkw 0xf47ff74e2e9f740b 0x2be8ffee9c5d3ee8 0xfe7fffce3f9ffc7f 0xfbfcffff9c7f3ff8

def z694 : W := mkw 0xb45d97deee9cfda9 0x2368bb2fbddd39fb 0xfe7f9fffff9c7fef 0xdffcff3fffff38ff

def z695 : W := mkw 0x0b801bb015605b04 0x94170037602ac0b6 0x81801ff000607f8c 0x1d03003fe000c0ff

def z696 : W := mkw 0xc938460a1c566000 0x0192708c1438acc0 0xf9f87e0e3c7fe05f 0xb3f3f0fc1c78ffc0

def z697 : W := mkw 0x42efe0d6c9bfada3 0x0a85dfc1ad937f5b 0xe7ffe1ffc3fffffb 0x7fcfffc3ff87ffff

def z698 : W := mkw 0x1d00192000000000 0x143a003240000000 0x18001e0000000004 0x0030003c00000000

def z699 : W := mkw 0x3680119023201904 0x946d002320464032 0xa78001f003e07f89 0x5f4f0003e007c0ff

def z700 : W := mkw 0x4022600180000000 0x488044c003000000 0x00006001c0000010 0x000000c003800000

def z701 : W := mkw 0x49315dfd80000000 0x709262bbfb000000 0xd9f87fffc000005e 0x03b3f0ffff800000

def z702 : W := mkw 0x09000a2014404200 0x0012001440288084 0x18001e003c000004 0x8030003c00780000

def z703 : W := mkw 0xcbb84ebb5d76eb94 0x9597709d76baedd7 0xf9f87e3ffc7fe3df 0xb7f3f0fc7ff8ffc7

def z704 : W := mkw 0x7ff7fdfda2881409 0x7effeffbfb451028 0xdfffffffc3801c7e 0x4bbfffffff870038

def z705 : W := mkw 0x80088002089c2409 0x0100110004113848 0x00000000001c0000 0x0000000000003800

def z706 : W := mkw 0x36c7b1d6e3adbda9 0x226d8f63adc75b7b 0xe787e1ffc3ffffbb 0x7fcf0fc3ff87ffff

def z707 : W := mkw 0x6077664db7605b04 0xeac0eecc9b6ec0b6 0x607fe00fffe07ff3 0xdcc0ffc01fffc0ff

def z708 : W := mkw 0x406efbb00c9b5b07 0x1a80ddf7601936b6 0xc07ffff0001ffffc 0x3d80ffffe0003fff

def z709 : W := mkw 0x8bdd8cfe19fc2f0d 0xb717bb19fc33f85e 0x41ff803e007c03e2 0x0483ff007c00f807

def z710 : W := mkw 0x96cf33d6dc56e290 0x7f2d9e67adb8adc5 0x260781c03c7fe3a1 0xb44c0f038078ffc7

def z711 : W := mkw 0x5ff775dc80000000 0x2ebfeeebb9000000 0xdfffffffc000007e 0x03bfffffff800000

def z712 : W := mkw 0x7feee8b03bfb0b07 0x9effddd16077f616 0xffffe1f03ffffff9 0xffffffc3e07fffff

def z713 : W := mkw 0x80111fffc404fda8 0x7100223fff8809fb 0x80001fffc0007f8e 0x1d00003fff8000ff

def z714 : W := mkw 0x4077754d80000000 0x6a80eeea9b000000 0xc07fffcfc000007e 0x0180ffff9f800000

def z715 : W := mkw 0x56f775dd80000000 0x6aadeeebbb000000 0xdfffffffc000007e 0x03bfffffff800000

def z716 : W := mkw 0x7feef1003bfb1007 0x9effdde20077f620 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z717 : W := mkw 0xfd7c5f293e525217 0x9ffaf8be527ca4a4 0x18781e003c000044 0x8030f03c00780000

def z718 : W := mkw 0x805d844e489ca489 0x2300bb089c913949 0x407fe00fc01f8072 0x2080ffc01f803f00

def z719 : W := mkw 0x3f801bb1b7605b04 0xd47f0037636ec0b6 0xbf801ff1ffe07f8d 0xdf7f003fe3ffc0ff

def z720 : W := mkw 0x3f801bb037605b04 0x947f0037606ec0b6 0xff807ff03fffff9d 0xffff00ffe07fffff

def z721 : W := mkw 0x7d6d40d6fa56ada3 0x8efada81adf4ad5b 0x987801fffc007fca 0x9d30f003fff800ff

def z722 : W := mkw 0xc039c44f489ea490 0x018073889e913d49 0x407fe00fc01f8072 0x2080ffc01f803f00

def z723 : W := mkw 0x7feee0003ada0001 0x0effddc00075b400 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z724 : W := mkw 0x7fecc0003bfa0001 0x86ffd9800077f400 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z725 : W := mkw 0x56f775dd80000000 0x7eadeeebbb000000 0xde7fffcfc000007e 0x03bcffff9f800000

def z726 : W := mkw 0x406ee000089b0003 0x0a80ddc000113600 0x787fe0003c1f8071 0xa2f0ffc000783f00

def z727 : W := mkw 0x5d777d6d80000000 0x7ebaeefadb000000 0xd9fffe3fc000007e 0x03b3fffc7f800000

def z728 : W := mkw 0x0280029005204900 0x00050005200a4092 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z729 : W := mkw 0x5ff76cfd80000000 0x0ebfeed9fb000000 0xdfffffffc000007e 0x03bfffffff800000

def z730 : W := mkw 0x7d6ee0003adb0003 0x0afaddc00075b600 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z731 : W := mkw 0x344c80002a9b0003 0x0268990000553600 0x7e7f80003f9f8061 0xe2fcff00007f3f00

def z732 : W := mkw 0x7d6cc0003bfb0003 0x82fad9800077f600 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z733 : W := mkw 0x76eee0002bbb0003 0x8eedddc000577600 0x7e7fe0003f9f8071 0xe2fcffc0007f3f00

def z734 : W := mkw 0x746ee0002a9b0003 0x0ae8ddc000553600 0x587fe0003c1f8070 0xa0b0ffc000783f00

def z735 : W := mkw 0xa00882026e9cfda9 0x0140110404dd39fb 0x200000003f9c7f81 0xdc400000007f38ff

def z736 : W := mkw 0x3d001b2036405204 0x947a0036406c80a4 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z737 : W := mkw 0xcbb3774e1567740a 0xad9766ee9c2acee8 0x81807fce0063fc1e 0x390300ff9c00c7f8

def z738 : W := mkw 0xc07fe44fc89fa4b0 0x6b80ffc89f913f49 0x407fe00fc01f8072 0x2080ffc01f803f00

def z739 : W := mkw 0xb45d974e2e9c7409 0x2368bb2e9c5d38e8 0x3e7f9fc03f9c7c65 0xd87cff3f807f38f8

def z740 : W := mkw 0x7feee0002bb90001 0x0effddc000577200 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z741 : W := mkw 0x7ff77dfda2000003 0xfeffeefbfb440000 0xdfffffffc000007e 0x03bfffffff800000

def z742 : W := mkw 0xc9384e2b5c56e294 0x9592709c56b8adc5 0xf9f87e3ffc7fe3df 0xb7f3f0fc7ff8ffc7

def z743 : W := mkw 0xcbbbeefd9dfb4f30 0x019777ddfb3bf69e 0x1e7f9fc03f801c64 0xc83cff3f807f0038

def z744 : W := mkw 0x80111fffc404ffb8 0x2100223fff8809ff 0x80001fffc0007f8e 0x1d00003fff8000ff

def z745 : W := mkw 0x3fcc80003bfb0003 0x867f99000077f600 0x7fff80003fff8061 0xe2ffff00007fff00

def z746 : W := mkw 0xb45d974f6e9cf499 0x2368bb2e9edd39e9 0xfe7f9fcfff9c7c6f 0xdbfcff3f9fff38f8

def z747 : W := mkw 0xa00882027fffefb3 0x8140110404ffffdf 0x200000003fffff81 0xfc400000007fffff

def z748 : W := mkw 0x7fa05bb037605b04 0x94ff40b7606ec0b6 0xfff87ff03fe07fdd 0xdffff0ffe07fc0ff

def z749 : W := mkw 0x20199dfdbbfb0003 0xf040333bfb77f600 0xa0001fffffff800f 0xe140003fffffff00

def z750 : W := mkw 0x80111fffc404f698 0x7100223fff8809ed 0x80001fffc0007f8e 0x1d00003fff8000ff

def z751 : W := mkw 0x7feee0903bfb0003 0x8effddc12077f600 0xffffe1f03fff8079 0xe3ffffc3e07fff00

def z752 : W := mkw 0x3f823bb037615b04 0x947f0477606ec2b6 0xbf807ff03fe3ff9d 0xff7f00ffe07fc7ff

def z753 : W := mkw 0x3f80139037605900 0x847f0027206ec0b2 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z754 : W := mkw 0x2000130037605b04 0x80400026006ec0b6 0xa0001fc03fe07f8d 0xdd40003f807fc0ff

def z755 : W := mkw 0xb6d6ae2b67ade293 0x8f6dad5c56cf5bc5 0x86079e3fc38063ae 0x550c0f3c7f8700c7

def z756 : W := mkw 0xb45d974c2e985409 0x2368bb2e985d30a8 0xbe7f9fc03f807c6d 0xdb7cff3f807f00f8

def z757 : W := mkw 0x805d844ec89ca4a9 0x2300bb089d913949 0x407f800fc01c0062 0x0080ff001f803800

def z758 : W := mkw 0x4ba268b011600b04 0x9c9744d16022c016 0x0180603000600390 0x040300c06000c007

def z759 : W := mkw 0x801106dec404eda0 0x0100220dbd8809db 0x80001fffc0007f8e 0x1d00003fff8000ff

def z760 : W := mkw 0x5d755d6d00000000 0x7ebaeabada000000 0xdfffffffc000007e 0x03bfffffff800000

def z761 : W := mkw 0x5fee600019730002 0x8ebfdcc00032e600 0x7fffe0003c7f8071 0xa2ffffc00078ff00

def z762 : W := mkw 0x7feee8213bfb0003 0xdeffddd04277f600 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z763 : W := mkw 0x49754c6d00000000 0x2292ea98da000000 0xd9fffe3fc000007e 0x03b3fffc7f800000

def z764 : W := mkw 0x7d6cc0003bfb0003 0x8efad9800077f600 0x7e7f80003fff8061 0xe2fcff00007fff00

def z765 : W := mkw 0xf6b8559b6b36b994 0x95ed70ab36d66d73 0x467861cfc39f9c52 0x688cf0c39f873f38

def z766 : W := mkw 0x4ba268b1d1638bb0 0x5c9744d163a2c717 0x01806031c0638390 0x240300c06380c707

def z767 : W := mkw 0x7ff77dfda2000000 0x7effeefbfb440000 0xffffffffff80007f 0xc3ffffffffff0000

def z768 : W := mkw 0x5ff77dfd80001904 0x7ebfeefbfb000032 0xdfffffffc0001c7e 0x0bbfffffff800038

def z769 : W := mkw 0x5d74dd2b41adada0 0x7ebae9ba56835b5b 0x38781e0003ffffc5 0x7c70f03c0007ffff

def z770 : W := mkw 0x1455154d80000000 0x6228aa2a9b000000 0xde7f9fcfc000006e 0x03bcff3f9f800000

def z771 : W := mkw 0x7feee0903bfb0903 0x8effddc12077f612 0x7fffe1c03fff9c71 0xeaffffc3807fff38

def z772 : W := mkw 0x7fe6e00033e90000 0x8effcdc00067d200 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z773 : W := mkw 0x3f823bb0b7605b04 0x947f0477616ec0b6 0xbf807ff1ffe07f9d 0xdf7f00ffe3ffc0ff

def z774 : W := mkw 0x5ff77dfd91630b06 0xfebfeefbfb22c616 0xdfffffffc06383fe 0x27bfffffff80c707

def z775 : W := mkw 0x4ba268b151638b96 0x9c9744d162a2c717 0x01806031c0638390 0x240300c06380c707

def z776 : W := mkw 0xebaaeab3ae9c7409 0x5dd755d5675d38e8 0x21806031ff9c7c11 0xd84300c063ff38f8

def z777 : W := mkw 0xa00882027edee291 0x0140110404fdbdc5 0x200000003fffe381 0xf4400000007fffc7

def z778 : W := mkw 0xa00882026e9cf699 0x0140110404dd39ed 0x200000003f9c7f81 0xdc400000007f38ff

def z779 : W := mkw 0x6baae0003bfb0003 0x80d755c00077f600 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z780 : W := mkw 0x7feee0002a9b0003 0x0effddc000553600 0x7fffe0003f9f8071 0xe2ffffc0007f3f00

def z781 : W := mkw 0x80110e6fc404e6b0 0x0100221cdf8809cd 0x80001e3fc000638e 0x1500003c7f8000c7

def z782 : W := mkw 0x344c80002a980001 0x0268990000553000 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z783 : W := mkw 0x36c7b1d4a3a91d24 0xfe6d8f63a947523a 0x060781c003801c20 0x480c0f0380070038

def z784 : W := mkw 0x7ff77dfda3200000 0xfeffeefbfb464000 0xdfffffffc380007e 0x43bfffffff870000

def z785 : W := mkw 0x3f801bb026005b04 0x147f0037604c00b6 0xbf801ff03f807f8d 0xdf7f003fe07f00ff

def z786 : W := mkw 0x7d6ee0003bfb0003 0x8efaddc00077f600 0x787fe0003fff8071 0xe0f0ffc0007fff00

def z787 : W := mkw 0x5d755dfd80000000 0x7ebaeabbfb000000 0xde7f9fffc000006e 0x03bcff3fff800000

def z788 : W := mkw 0xc07fe44fc89fa4b9 0x2380ffc89f913f49 0x407fe00fc01f8072 0x2080ffc01f803f00

def z789 : W := mkw 0x5477754d80000000 0x6aa8eeea9b000000 0x587ffe0fc0000076 0x00b0fffc1f800000

def z790 : W := mkw 0x5ff77dfd90420002 0xfebfeefbfb208400 0xdfffffffc000007e 0x03bfffffff800000

def z791 : W := mkw 0x7feee8b03bfb0003 0x9effddd16077f600 0x7fffe0303fff8071 0xe2ffffc0607fff00

def z792 : W := mkw 0x5d777d6d80000000 0x6abaeefadb000000 0xdfffffffc000007e 0x03bfffffff800000

def z793 : W := mkw 0x5ff77dfd90420000 0x7ebfeefbfb208400 0xdfffffffc063807e 0x23bfffffff80c700

def z794 : W := mkw 0x029324dc80000000 0x00052649b9000000 0xdfffffffc000007e 0x03bfffffff800000

def z795 : W := mkw 0x4beee00019fb0003 0x0a97ddc00033f600 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z796 : W := mkw 0x5feee00018db0003 0x0ebfddc00031b600 0x7fffe0003c7f8071 0xa2ffffc00078ff00

def z797 : W := mkw 0x7ff77dfda2001000 0x7effeefbfb440020 0xdfffffffc3801c7e 0x4bbfffffff870038

def z798 : W := mkw 0xfd7c5f293e52521b 0xaffaf8be527ca4a4 0x18781e003c000044 0x8030f03c00780000

def z799 : W := mkw 0x5d777d6d80000000 0x7ebaeefadb000000 0xde7fffcfc000007e 0x03bcffff9f800000

def z800 : W := mkw 0x7ff77dfdb2400000 0xfeffeefbfb648000 0xdffffffffc00007e 0x83bffffffff80000

def z801 : W := mkw 0x5ff77dfd81200900 0x7ebfeefbfb024012 0xdfffffffc06003fe 0x07bfffffff80c007

def z802 : W := mkw 0x3f801bb037635b06 0x947f0037606ec6b6 0xbf801ff03fe3ff8d 0xff7f003fe07fc7ff

def z803 : W := mkw 0x8011174e4404f488 0x2100222e9c8809e9 0x80001fffc0007f8e 0x1d00003fff8000ff

def z804 : W := mkw 0x14551d6d00000000 0x2228aa3ada000000 0xde7f9fffc000006e 0x03bcff3fff800000

def z805 : W := mkw 0x5ff77dfd81200904 0xfebfeefbfb024012 0xdfffffffc000007e 0x03bfffffff800000

def z806 : W := mkw 0x344d93462e9c7401 0x02689b268c5d38e8 0xfe7f9fce3f9c7c6f 0xdbfcff3f9c7f38f8

def z807 : W := mkw 0x89180e2a5c54e280 0x0112301c54b8a9c5 0xf9f87e3ffc7fe3df 0xb7f3f0fc7ff8ffc7

def z808 : W := mkw 0x7feee0003adb0003 0x8effddc00075b600 0x5fffe0003c1f8070 0xa2bfffc000783f00

def z809 : W := mkw 0x7feef9b03bfb0903 0x9effddf36077f612 0xfffffff03ffffffd 0xffffffffe07fffff

def z810 : W := mkw 0x3d001bb036405b04 0x107a0037606c80b6 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z811 : W := mkw 0xb45d974e2e9c7409 0x2368bb2e9c5d38e8 0x9e7f9fce3f807c6e 0xd93cff3f9c7f00f8

def z812 : W := mkw 0x80110e6f4404e698 0x2100221cde8809cd 0x80001e3fc000638e 0x1500003c7f8000c7

def z813 : W := mkw 0x1457354c80000000 0x2228ae6a99000000 0xde7fffcfc000007e 0x03bcffff9f800000

def z814 : W := mkw 0x7feee0003bfb0003 0x8effddc00077f600 0x3e7f80003fff8061 0xe07cff00007fff00

def z815 : W := mkw 0x800882025cdee699 0x0100110404b9bdcd 0x200000003c7fe381 0xb44000000078ffc7

def z816 : W := mkw 0x3400139026005900 0x00680027204c00b2 0xbe001ff03f807f8d 0xdf7c003fe07f00ff

def z817 : W := mkw 0x36801bb027205b04 0x106d0037604e40b6 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z818 : W := mkw 0xa00882026e9cf489 0x0140110404dd39e9 0x200000003fffff81 0xfc400000007fffff

def z819 : W := mkw 0x49777dfd80000000 0x7a92eefbfb000000 0xd9ffffffc000007e 0x03b3ffffff800000

def z820 : W := mkw 0x7feee0903bfb0907 0x9effddc12077f612 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z821 : W := mkw 0x36801bb037605b04 0x946d0037606ec0b6 0xa6001ff03fe07f8d 0xdd4c003fe07fc0ff

def z822 : W := mkw 0xb6de3798ef31d9a9 0x236dbc6f31de63b3 0x19f87e31fc6383d4 0xa433f0fc63f8c707

def z823 : W := mkw 0x5ff77dfd80000000 0x7ebfeefbfb000000 0xffffffffc07f807f 0x23ffffffff80ff00

def z824 : W := mkw 0x7d6cc0003ada0003 0x8efad9800075b400 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z825 : W := mkw 0xa00882027ffeff9d 0x8140110404fffdff 0x200000003fffff81 0xfc400000007fffff

def z826 : W := mkw 0xb419974e2e9c7400 0x0168332e9c5d38e8 0xfe7f9fce3f9c7c6f 0xdbfcff3f9c7f38f8

def z827 : W := mkw 0x7ff77dfda2001009 0x7effeefbfb440020 0xdfffffffc000007e 0x03bfffffff800000

def z828 : W := mkw 0x5d777dfd80000000 0x7ebaeefbfb000000 0xd87fffffc000007e 0x01b0ffffff800000

def z829 : W := mkw 0x829a269acd35e9a0 0x0105344d359a6bd3 0xf9f87e3ffc7fe3df 0xb7f3f0fc7ff8ffc7

def z830 : W := mkw 0x00111fffc404ffa4 0x7000223fff8809ff 0x80001fffc0007f8e 0x1d00003fff8000ff

def z831 : W := mkw 0x746cc0002a9a0001 0x02e8d98000553400 0x7e7fe0003f9f8071 0xe2fcffc0007f3f00

def z832 : W := mkw 0xb45d174c2e105009 0x2368ba2e985c20a0 0xfe7f9fce3f807c6f 0xdbfcff3f9c7f00f8

def z833 : W := mkw 0x62eee0003bfb0003 0x8ac5ddc00077f600 0x67ffe0003fff8071 0xe2cfffc0007fff00

def z834 : W := mkw 0x4ba268b191630b06 0xdc9744d16322c616 0x01806031c0638390 0x240300c06380c707

def z835 : W := mkw 0x3d001b2037605b04 0x807a0036406ec0b6 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z836 : W := mkw 0x4077644d80000000 0x6a80eec89b000000 0xd87ffe0fc000007e 0x03b0fffc1f800000

def z837 : W := mkw 0x3d03bb66f6cdf6a4 0x947a0776cded9bed 0x5807fe0ffc1f8036 0xa0b00ffc1ff83f00

def z838 : W := mkw 0xa00882027fffffb9 0x0140110404ffffff 0x200000003fffff81 0xfc400000007fffff

def z839 : W := mkw 0x344c80002bb90001 0x0268990000577200 0x7e7f80003fff8061 0xe2fcff00007fff00

def z840 : W := mkw 0x0282a09241ada980 0x0005054124835b53 0xe787e1ffc3ffffbb 0x7fcf0fc3ff87ffff

def z841 : W := mkw 0xb45d864e2e9c6401 0x0368bb0c9c5d38c8 0xfe7f9fce3f9c7c6f 0xdbfcff3f9c7f38f8

def z842 : W := mkw 0x7feef1903bfb1907 0x9effdde32077f632 0xffffe1f03ffffff9 0xffffffc3e07fffff

def z843 : W := mkw 0x80110effc404e290 0x0100221dff8809c5 0x80001fffc000638e 0x1500003fff8000c7

def z844 : W := mkw 0x5ff67d2900000000 0x7ebfecfa52000000 0xdffffe3fc000007e 0x03bffffc7f800000

def z845 : W := mkw 0x7fa05bb037625b04 0x94ff40b7606ec4b6 0xbf807ff03fe3ff9d 0xff7f00ffe07fc7ff

def z846 : W := mkw 0x5ff77dfd81200900 0x7ebfeefbfb024012 0xdfffffffc3801c7e 0x4bbfffffff870038

def z847 : W := mkw 0xc9384e2b5c56e290 0x5d92709c56b8adc5 0xf9f87e3ffc7fe3df 0xb7f3f0fc7ff8ffc7

def z848 : W := mkw 0x345d974c2e985001 0x2268bb2e985d30a0 0xfe7f9fce3f9c7c6f 0xdbfcff3f9c7f38f8

def z849 : W := mkw 0x5ff77dfd80000b04 0x7ebfeefbfb000016 0xdfffffffc00003fe 0x07bfffffff800007

def z850 : W := mkw 0x5d755dfd80000000 0x72baeabbfb000000 0xdfffffffc000007e 0x03bfffffff800000

def z851 : W := mkw 0x945d974e0c9c6400 0x2328bb2e9c1938c8 0xfe7f9fce3f9c7c6f 0xdbfcff3f9c7f38f8

def z852 : W := mkw 0x4ba268b1d1638bb2 0x8c9744d163a2c717 0x01806031c0638390 0x240300c06380c707

def z853 : W := mkw 0x200882027fffffa7 0x8040110404ffffff 0x200000003fffff81 0xfc400000007fffff

def z854 : W := mkw 0xb45d974fae9c7409 0x6368bb2e9f5d38e8 0xfe7f9fcfff9c7c6f 0xdbfcff3f9fff38f8

def z855 : W := mkw 0x36c7b1d4a3a90d23 0xfe6d8f63a947521a 0x060781c003801c20 0x480c0f0380070038

def z856 : W := mkw 0x3400130027205900 0x00680026004e40b2 0xbe001fc03fe07f8d 0xdf7c003f807fc0ff

def z857 : W := mkw 0x49284a225c56e280 0x0092509444b8adc5 0xf9f87e3ffc7fe3df 0xb7f3f0fc7ff8ffc7

def z858 : W := mkw 0x7fe45bb037605b04 0x9effc8b7606ec0b6 0xbff81ff03fe07fcd 0xdf7ff03fe07fc0ff

def z859 : W := mkw 0x1455154c00000000 0x2228aa2a98000000 0xdfffffffc000007e 0x03bfffffff800000

def z860 : W := mkw 0x4ba268b1d1628b94 0xdc9744d163a2c517 0x01806031c0638390 0x240300c06380c707

def z861 : W := mkw 0xb45d974e2e9c7409 0x2368bb2e9c5d38e8 0xffffffffff9c7c7f 0xdbffffffffff38f8

def z862 : W := mkw 0x3680139037605b04 0x806d0027206ec0b6 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z863 : W := mkw 0x7fe67bb037635b06 0x9effccf7606ec6b6 0xfffffff03fe3fffd 0xffffffffe07fc7ff

def z864 : W := mkw 0x5ff77dfd90420210 0x7ebfeefbfb208404 0xdfffffffc000007e 0x03bfffffff800000

def z865 : W := mkw 0x406ee00018db0003 0x0a80ddc00031b600 0x607fe0003c7f8071 0xa0c0ffc00078ff00

def z866 : W := mkw 0xc938460a5c56e080 0x0192708c14b8adc1 0xf9f87e3ffc7fe3df 0xb7f3f0fc7ff8ffc7

def z867 : W := mkw 0x54777dfd80000000 0x7aa8eefbfb000000 0xde7fffffc000007e 0x03bcffffff800000

def z868 : W := mkw 0x5ff66cb980000000 0x5ebfecd973000000 0xdffffe3fc000007e 0x03bffffc7f800000

def z869 : W := mkw 0x22801bb037605b04 0x90450037606ec0b6 0xa7801ff03fe07f8d 0xdf4f003fe07fc0ff

def z870 : W := mkw 0x028aa00009b90000 0x0005154000137200 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z871 : W := mkw 0xc9384e2b5c56e290 0x0192709c56b8adc5 0xfff87fffffffffdf 0xfffff0ffffffffff

def z872 : W := mkw 0x5fb37dfd80000000 0x14bf66fbfb000000 0xdfffffffc000007e 0x03bfffffff800000

def z873 : W := mkw 0x800882024dbdeda0 0x01001104049b7bdb 0x200000003fffff81 0xfc400000007fffff

def z874 : W := mkw 0x7feee0003bfb0003 0x8effddc00077f600 0x5e7fe0003f9f8070 0xe0bcffc0007f3f00

def z875 : W := mkw 0x34001b2026005200 0x00680036404c00a4 0xbe001ff03f807f8d 0xdf7c003fe07f00ff

def z876 : W := mkw 0x4bb37dfd80000000 0x709766fbfb000000 0xdfffffffc000007e 0x03bfffffff800000

def z877 : W := mkw 0x496e600018520000 0x0a92dcc00030a400 0x79ffe0003c7f8071 0xa2f3ffc00078ff00

def z878 : W := mkw 0x344d93442e985409 0x22689b26885d30a8 0xfe7f9fc03f9c7c6d 0xdbfcff3f807f38f8

def z879 : W := mkw 0x3680139027205904 0x946d0027204e40b2 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z880 : W := mkw 0x7fa05bb137605b04 0x94ff40b7626ec0b6 0xbf807ff1ffe07f9d 0xdf7f00ffe3ffc0ff

def z881 : W := mkw 0x3fc41bb037605b0d 0xb67f8837606ec0b6 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z882 : W := mkw 0x4bf77dfd80000000 0x7e97eefbfb000000 0xc1ffffffc000007e 0x0183ffffff800000

def z883 : W := mkw 0x7feee8203bfb0203 0x8effddd04077f604 0x7fffe0303fff83f1 0xe6ffffc0607fff07

def z884 : W := mkw 0x7d65d96572ca9699 0x22facbb2cae5952d 0x0787e1f1c3e39fb0 0x6c0f0fc3e387c73f

def z885 : W := mkw 0x5ff77dfd80000000 0x7ebfeefbfb000000 0x9e7f9fffc000006e 0x013cff3fff800000

def z886 : W := mkw 0x3fc41bb037605b07 0x9e7f8837606ec0b6 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z887 : W := mkw 0x7faae0003bfb0000 0x84ff55c00077f600 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z888 : W := mkw 0x800882025cdee690 0x0100110404b9bdcd 0x200000003fffff81 0xfc400000007fffff

def z889 : W := mkw 0x49384e291c524200 0x0092709c5238a484 0xf9f87e3ffc7fe3df 0xb7f3f0fc7ff8ffc7

def z890 : W := mkw 0xc07fe44f489fa49b 0x2b80ffc89e913f49 0x407fe00fc01f8072 0x2080ffc01f803f00

def z891 : W := mkw 0x80111fffc404ffb4 0x1100223fff8809ff 0x80001fffc0007f8e 0x1d00003fff8000ff

def z892 : W := mkw 0xb45d974c2e985409 0x2368bb2e985d30a8 0x7e7f9fc03f9c1c65 0xcafcff3f807f3838

def z893 : W := mkw 0x3f801bb037605b04 0x947f0037606ec0b6 0x3e001fc03fe07f85 0xdc7c003f807fc0ff

def z894 : W := mkw 0x5ff77dfd80000d20 0x7ebfeefbfb00001a 0xdfffffffc0001c7e 0x0bbfffffff800038

def z895 : W := mkw 0x0283a04641ada480 0x000507408c835b49 0xe787e1ffc3ffffbb 0x7fcf0fc3ff87ffff

def z896 : W := mkw 0xc07fe44fc89ea499 0x6b80ffc89f913d49 0x407fe00fc01f8072 0x2080ffc01f803f00

def z897 : W := mkw 0x7feee0003bfb140b 0x8effddc00077f628 0x7fffe0003fff9c71 0xeaffffc0007fff38

def z898 : W := mkw 0x4baae00019fb0002 0x8c9755c00033f600 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z899 : W := mkw 0x7feee8203bfb0003 0x8effddd04077f600 0xfffffe303fff807d 0xe3fffffc607fff00

def z900 : W := mkw 0x3f801bb036405200 0x147f0037606c80a4 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z901 : W := mkw 0x7ff77dfdb3600b04 0xfeffeefbfb66c016 0xffffffffffe003ff 0xc7ffffffffffc007

def z902 : W := mkw 0x3fcea0003bf90001 0x867f9d400077f200 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z903 : W := mkw 0x8018060a5c56e290 0x0100300c14b8adc5 0xf9f87e3ffc7fe3df 0xb7f3f0fc7ff8ffc7

def z904 : W := mkw 0x5475554d00000000 0x22a8eaaa9a000000 0xde7fffcfc000007e 0x03bcffff9f800000

def z905 : W := mkw 0xb45d974e6e9cf489 0x2368bb2e9cdd39e9 0xfe7f9fffff9c7fef 0xdffcff3fffff38ff

def z906 : W := mkw 0x3f823bb0b7615b24 0x947f0477616ec2b6 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z907 : W := mkw 0x5d6c400018520000 0x02bad8800030a400 0x7fffe0003c7f8071 0xa2ffffc00078ff00

def z908 : W := mkw 0x6beee0003bfb0003 0x8ed7ddc00077f600 0x61ffe0003fff8071 0xe0c3ffc0007fff00

def z909 : W := mkw 0x80111fffc404fb94 0x7100223fff8809f7 0x80001fffc0007f8e 0x1d00003fff8000ff

def z910 : W := mkw 0x7feee0003bfb0b07 0x8effddc00077f616 0x7fffe0003fff83f1 0xe6ffffc0007fff07

def z911 : W := mkw 0x00551dfd80000000 0x7200aa3bfb000000 0xc07f9fffc000006e 0x0180ff3fff800000

def z912 : W := mkw 0x5ff77d6d80000000 0x7ebfeefadb000000 0x5ffffe0fc0000076 0x02bffffc1f800000

def z913 : W := mkw 0x7d7c5f293e525207 0xfefaf8be527ca4a4 0x18781e003c000044 0x8030f03c00780000

def z914 : W := mkw 0x5ff67db900000000 0x1ebfecfb72000000 0xdfffffffc000007e 0x03bfffffff800000

def z915 : W := mkw 0x0001804641adada0 0x000003008c835b5b 0xe787e1ffc3ffffbb 0x7fcf0fc3ff87ffff

def z916 : W := mkw 0x7feee8213bfb0003 0x8effddd04277f600 0x7fffe031ffff8071 0xe2ffffc063ffff00

def z917 : W := mkw 0xb45d974e2e9c740b 0xaf68bb2e9c5d38e8 0xfe7f9fce3f9c7c6f 0xdbfcff3f9c7f38f8

def z918 : W := mkw 0x4bb36cfd80000000 0x5c9766d9fb000000 0xdfffffffc000007e 0x03bfffffff800000

def z919 : W := mkw 0x3d001bb036405b04 0x947a0037606c80b6 0xbe001ff03f807f8d 0xdf7c003fe07f00ff

def z920 : W := mkw 0x3f801b2037605200 0x847f0036406ec0a4 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z921 : W := mkw 0x42f77dfd80000000 0x7a85eefbfb000000 0xc7ffffffc000007e 0x038fffffff800000

def z922 : W := mkw 0x5feee00019fb0000 0x0ebfddc00033f600 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z923 : W := mkw 0x7fa27bb1b7635b06 0xdcff44f7636ec6b6 0xbf807ff1ffe3ff9d 0xff7f00ffe3ffc7ff

def z924 : W := mkw 0x3400130026005000 0x00680026004c00a0 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z925 : W := mkw 0x7ff77dfdb3630002 0xfeffeefbfb66c600 0xffffffffffe3807f 0xe3ffffffffffc700

def z926 : W := mkw 0x36801bb027205b04 0x946d0037604e40b6 0xbe001ff03f807f8d 0xdf7c003fe07f00ff

def z927 : W := mkw 0x56f77dfd80000000 0x7eadeefbfb000000 0xc67fffffc000007e 0x018cffffff800000

def z928 : W := mkw 0x36cea0003bfb0003 0x8e6d9d400077f600 0x7e7f80003fff8061 0xe2fcff00007fff00

def z929 : W := mkw 0xb45d974e6e9cf489 0x2368bb2e9cdd39e9 0xfe7fffcfff9ffc7f 0xfbfcffff9fff3ff8

def z930 : W := mkw 0x4beee00019fb0003 0x8e97ddc00033f600 0x79ffe0003c7f8071 0xa2f3ffc00078ff00

def z931 : W := mkw 0x76eee0002bbb0003 0x0aedddc000577600 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z932 : W := mkw 0xa00882026e9df4a9 0x0140110404dd3be9 0x200000003f9ffc01 0xf8400000007f3ff8

def z933 : W := mkw 0x805d844e489da4a9 0x2300bb089c913b49 0x407f800e001f8062 0x2080ff001c003f00

def z934 : W := mkw 0x5ff77dfd91600b04 0xfebfeefbfb22c016 0xffffffffc3e07fff 0x5fffffffff87c0ff

def z935 : W := mkw 0x7ff77dfdb3601904 0xfeffeefbfb66c032 0xffffffffffe01c7f 0xcbffffffffffc038

def z936 : W := mkw 0xb45d974eee9cf4a9 0x2368bb2e9ddd39e9 0xfe7f9fcfff9c7c6f 0xdbfcff3f9fff38f8

def z937 : W := mkw 0x344ea0002a990001 0x02689d4000553200 0x7e7fe0003f9f8071 0xe2fcffc0007f3f00

def z938 : W := mkw 0x4baa600018520000 0x009754c00030a400 0x7fffe0003c7f8071 0xa2ffffc00078ff00

def z939 : W := mkw 0xa00882027ffff69b 0x8140110404ffffed 0x200000003fffff81 0xfc400000007fffff

def z940 : W := mkw 0x7d6ee0003adb0003 0x8efaddc00075b600 0x7e7fe0003f9f8071 0xe2fcffc0007f3f00

def z941 : W := mkw 0x7fee60003a520003 0x8effdcc00074a400 0x7fffe0003c7f8071 0xa2ffffc00078ff00

def z942 : W := mkw 0x7feee0003bfb0003 0x8effddc00077f600 0x59ffe0003c7f8070 0xa0b3ffc00078ff00

def z943 : W := mkw 0x492ae00018db0000 0x009255c00031b600 0x79ffe0003c7f8071 0xa2f3ffc00078ff00

def z944 : W := mkw 0x4928c00018da0000 0x009251800031b400 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z945 : W := mkw 0x49384c2b5856a080 0x0092709856b0ad41 0xf9f87e3ffc7fe3df 0xb7f3f0fc7ff8ffc7

def z946 : W := mkw 0x7feee090bbfb0923 0x8effddc12177f612 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z947 : W := mkw 0xb45c970a2e9c7001 0x0368b92e145d38e0 0xfe7f9fce3f9c7c6f 0xdbfcff3f9c7f38f8

def z948 : W := mkw 0x5ff77dfd81200000 0x7ebfeefbfb024000 0xffffffffc3e0007f 0x43ffffffff87c000

def z949 : W := mkw 0xc9384e2b5c56e290 0x0192709c56b8adc5 0x59f87e3ffc7f83d6 0xa4b3f0fc7ff8ff07

def z950 : W := mkw 0x7feee0003bfb1907 0x8effddc00077f632 0x7fffe0003fff9c71 0xeaffffc0007fff38

def z951 : W := mkw 0x7feef1903bfb0003 0x9effdde32077f600 0x7fffe1c03fff8071 0xe2ffffc3807fff00

def z952 : W := mkw 0x7feee090bbfb0003 0xdeffddc12177f600 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z953 : W := mkw 0x1f801bb015604b00 0x143f0037602ac096 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z954 : W := mkw 0xb455174e26047408 0x2368aa2e9c4c08e8 0xfe7f9fce3f807c6f 0xdbfcff3f9c7f00f8

def z955 : W := mkw 0x3fc41bb037605b04 0x967f8837606ec0b6 0xffff9ff03fe07fed 0xdfffff3fe07fc0ff

def z956 : W := mkw 0x49384c2958528290 0x0092709852b0a505 0xf9f87e3ffc7f83df 0xa7f3f0fc7ff8ff07

def z957 : W := mkw 0x3f8019b033600900 0x947f00336066c012 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z958 : W := mkw 0x34001bb037605b04 0x90680037606ec0b6 0xbe001ff03fe07f8d 0xdf7c003fe07fc0ff

def z959 : W := mkw 0x3f823bb0b7605b04 0xdc7f0477616ec0b6 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z960 : W := mkw 0x5ff77dfd80000900 0x7ebfeefbfb000012 0xdfffffffc0007ffe 0x1fbfffffff8000ff

def z961 : W := mkw 0xc9384e2b4c14e080 0x0192709c569829c1 0xf9f87e3ffc7fe3df 0xb7f3f0fc7ff8ffc7

def z962 : W := mkw 0x36cea0003bfb0003 0x826d9d400077f600 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z963 : W := mkw 0xc07fe44fc89da4a9 0x6b80ffc89f913b49 0x407fe00fc01f8072 0x2080ffc01f803f00

def z964 : W := mkw 0xa019864e2e9c7409 0x0140330c9c5d38e8 0xfe7f9fce3f9c7c6f 0xdbfcff3f9c7f38f8

def z965 : W := mkw 0x7feef1003bfb0003 0x8effdde20077f600 0xffffffc03fff807d 0xe3ffffff807fff00

def z966 : W := mkw 0x5ff76c6d80000000 0x6ebfeed8db000000 0xdffffe3fc000007e 0x03bffffc7f800000

def z967 : W := mkw 0x3f800ab037604b00 0x847f0015606ec096 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z968 : W := mkw 0x3fc41bb037605b04 0xfe7f8837606ec0b6 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z969 : W := mkw 0x028320d6c124a980 0x00050641ad824953 0xe787e1ffc3ffffbb 0x7fcf0fc3ff87ffff

def z970 : W := mkw 0x3444130026005000 0x02688826004c00a0 0xfe7f9fc03f807c6d 0xdbfcff3f807f00f8

def z971 : W := mkw 0x20001bb026005b04 0x10400037604c00b6 0xa0001ff03f807f8d 0xdd40003fe07f00ff

def z972 : W := mkw 0x09000a2014404200 0x0012001440288084 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z973 : W := mkw 0x801ba44ec89da4a0 0x010037489d913b49 0x407fe00fc01f8072 0x2080ffc01f803f00

def z974 : W := mkw 0x49336c6d80000000 0x009266d8db000000 0xd9fffe3fc000007e 0x03b3fffc7f800000

def z975 : W := mkw 0x36c7b1d4a3a91d29 0x7e6d8f63a947523a 0x060781c003801c20 0x480c0f0380070038

def z976 : W := mkw 0xc9384e2b5c56e292 0x8d92709c56b8adc5 0xf9f87e3ffc7fe3df 0xb7f3f0fc7ff8ffc7

def z977 : W := mkw 0x0003a046c08da4a0 0x000007408d811b49 0xe787e1ffc3ffffbb 0x7fcf0fc3ff87ffff

def z978 : W := mkw 0x80111fffc404efb0 0x7100223fff8809df 0x80001fffc0007f8e 0x1d00003fff8000ff

def z979 : W := mkw 0xc07fe44ec89fa4ab 0x2b80ffc89d913f49 0x407fe00fc01f8072 0x2080ffc01f803f00

def z980 : W := mkw 0x76eee0003bfb0003 0x8eedddc00077f600 0x667fe0003fff8071 0xe0ccffc0007fff00

def z981 : W := mkw 0x7fa05bb137605b04 0xdcff40b7626ec0b6 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z982 : W := mkw 0x7ff77dfda3201904 0xfeffeefbfb464032 0xffffffffc3e07fff 0x5fffffffff87c0ff

def z983 : W := mkw 0x7feee001bbfb0003 0xceffddc00377f600 0x7fffe001ffff8071 0xe2ffffc003ffff00

def z984 : W := mkw 0xfd7c5f293e52521d 0xb7faf8be527ca4a4 0x18781e003c000044 0x8030f03c00780000

def z985 : W := mkw 0x3f80130037605b04 0x847f0026006ec0b6 0xbf801fc03fe07f8d 0xdf7f003f807fc0ff

def z986 : W := mkw 0x7fee60003b720000 0x8effdcc00076e400 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z987 : W := mkw 0x7feef9b03bfb0b07 0x9effddf36077f616 0xfffffff03fff83fd 0xe7ffffffe07fff07

def z988 : W := mkw 0x028180d641acad80 0x00050301ac83595b 0xe787e1ffc3ffffbb 0x7fcf0fc3ff87ffff

def z989 : W := mkw 0x0283a0d481a90900 0x00050741a9035212 0xe787e1ffc3ffffbb 0x7fcf0fc3ff87ffff

def z990 : W := mkw 0x7feee8b1bbfb0b07 0xdeffddd16377f616 0x7fffe031ffff83f1 0xe6ffffc063ffff07

def z991 : W := mkw 0x5ff77dfd90400000 0x7ebfeefbfb208000 0xfffffffffc60007f 0x83fffffffff8c000

def z992 : W := mkw 0x80180e2b4c14e290 0x0100301c569829c5 0xf9f87e3ffc7fe3df 0xb7f3f0fc7ff8ffc7

def z993 : W := mkw 0xb45d974e6e9ef499 0x2368bb2e9cdd3de9 0xfe7f9fce3f9ffc6f 0xfbfcff3f9c7f3ff8

def z994 : W := mkw 0x7fe67bb1b7605b04 0xdeffccf7636ec0b6 0xfffffff1ffe07ffd 0xdfffffffe3ffc0ff

def z995 : W := mkw 0x40777d6d80000000 0x7a80eefadb000000 0x407ffe0fc0000076 0x0080fffc1f800000

def z996 : W := mkw 0x3f801bb037605b00 0x007f0037606ec0b6 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z997 : W := mkw 0x7feef1003bfb100b 0xaeffdde20077f620 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z998 : W := mkw 0x5fe779f480000000 0x1ebfcef3e9000000 0xdfffffffc000007e 0x03bfffffff800000

def z999 : W := mkw 0x5ff77dfd81210000 0x7ebfeefbfb024200 0xdfffffffc063807e 0x23bfffffff80c700

def z1000 : W := mkw 0x3fc63bb037605b04 0x9e7f8c77606ec0b6 0xbf879ff03fe07fad 0xdf7f0f3fe07fc0ff

def z1001 : W := mkw 0x80110e6f4404e690 0x0100221cde8809cd 0x80001fffc0007f8e 0x1d00003fff8000ff

def z1002 : W := mkw 0x8011174f4404f498 0x2100222e9e8809e9 0x80001fcfc0007c0e 0x1900003f9f8000f8

def z1003 : W := mkw 0x5ff77dfd80000000 0x7ebfeefbfb000000 0x5e7fffcfc0000076 0x00bcffff9f800000

def z1004 : W := mkw 0x7feee0003bfb0003 0x8effddc00077f600 0xffffe03fffff807b 0xe3ffffc07fffff00

def z1005 : W := mkw 0x7feee0003bfb0d23 0x8effddc00077f61a 0x7fffe0003fff9c71 0xeaffffc0007fff38

def z1006 : W := mkw 0x7fa05bb037625b06 0x9cff40b7606ec4b6 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z1007 : W := mkw 0x606ee0002a9b0003 0x0ac0ddc000553600 0x607fe0003f9f8071 0xe0c0ffc0007f3f00

def z1008 : W := mkw 0x5ff77d6d00000000 0x2ebfeefada000000 0xdfffffffc000007e 0x03bfffffff800000

def z1009 : W := mkw 0x7feee8203bfb0207 0x9effddd04077f604 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z1010 : W := mkw 0xb45d974e2e9c7409 0x7f68bb2e9c5d38e8 0xfe7f9fce3f9c7c6f 0xdbfcff3f9c7f38f8

def z1011 : W := mkw 0x2b801bb037605b04 0x94570037606ec0b6 0xa1801ff03fe07f8d 0xdd43003fe07fc0ff

def z1012 : W := mkw 0x49766c2900000000 0x0a92ecd852000000 0xd9fffe3fc000007e 0x03b3fffc7f800000

def z1013 : W := mkw 0xa00882027ffffdab 0x8140110404fffffb 0x200000003fffff81 0xfc400000007fffff

def z1014 : W := mkw 0x7feef9b03bfb1907 0x9effddf36077f632 0xfffffff03fff9c7d 0xebffffffe07fff38

def z1015 : W := mkw 0x800882025dffe290 0x0100110404bbffc5 0x200000003fffe381 0xf4400000007fffc7

def z1016 : W := mkw 0x4ba268b1d1618ba4 0xdc9744d163a2c317 0x01806031c0638390 0x240300c06380c707

def z1017 : W := mkw 0x0b800ab015604b04 0x94170015602ac096 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z1018 : W := mkw 0x36c7b1d4a3a91907 0xfe6d8f63a9475232 0x060781c003801c20 0x480c0f0380070038

def z1019 : W := mkw 0xc9384e2b5c56f698 0x0192709c56b8aded 0xf9f87e3ffc7fffdf 0xbff3f0fc7ff8ffff

def z1020 : W := mkw 0xb45c97082e985009 0x2368b92e105d30a0 0xfe7f9fc03f9c7c6d 0xdbfcff3f807f38f8

def z1021 : W := mkw 0x7feee0003bfb0003 0x8effddc00077f600 0xffffe0303fffe3f9 0xf7ffffc0607fffc7

def z1022 : W := mkw 0x1fd51dfd80000000 0x763faa3bfb000000 0xdfff9fffc000006e 0x03bfff3fff800000

def z1023 : W := mkw 0x80111fff4404ff9c 0x3100223ffe8809ff 0x80001fffc0007f8e 0x1d00003fff8000ff

def z1024 : W := mkw 0x3f823bb037615b06 0x9c7f0477606ec2b6 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z1025 : W := mkw 0xc038460b4c16e090 0x0180708c16982dc1 0xf9f87e3ffc7fe3df 0xb7f3f0fc7ff8ffc7

def z1026 : W := mkw 0x7ff77dfdb3600900 0xfeffeefbfb66c012 0xffffffffffe07fff 0xdfffffffffffc0ff

def z1027 : W := mkw 0x40776c6d80000000 0x6a80eed8db000000 0xc07ffe3fc000007e 0x0180fffc7f800000

def z1028 : W := mkw 0x49304e2b5444e280 0x0092609c56a889c5 0xf9f87e3ffc7fe3df 0xb7f3f0fc7ff8ffc7

def z1029 : W := mkw 0x0283a0d6c08ca480 0x00050741ad811949 0xe787e1ffc3ffffbb 0x7fcf0fc3ff87ffff

def z1030 : W := mkw 0x3f801bb037605b04 0x947f0037606ec0b6 0x9e001ff03f807f8c 0xdd3c003fe07f00ff

def z1031 : W := mkw 0x16d73dfd80000000 0x7e2dae7bfb000000 0xde7f9fffc000006e 0x03bcff3fff800000

def z1032 : W := mkw 0xb45d974e2e9c7409 0x2368bb2e9c5d38e8 0xffff9ffe3ffc7fef 0xdfffff3ffc7ff8ff

def z1033 : W := mkw 0x606ee0003adb0003 0x8ac0ddc00075b600 0x407fe0003c1f8070 0xa080ffc000783f00

def z1034 : W := mkw 0x3400130026005b04 0x00680026004c00b6 0xbe001fc03f807f8d 0xdf7c003f807f00ff

def z1035 : W := mkw 0x7ff77dfdb3601b04 0xfeffeefbfb66c036 0xdfffffffc3e01ffe 0x4fbfffffff87c03f

def z1036 : W := mkw 0x7feee0003bfb0903 0x8effddc00077f612 0x7fffe0003ffffff1 0xfeffffc0007fffff

def z1037 : W := mkw 0x800882025cdfe6b0 0x0100110404b9bfcd 0x200000003c7fe381 0xb44000000078ffc7

def z1038 : W := mkw 0x7fa05bb137625b14 0x94ff40b7626ec4b6 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z1039 : W := mkw 0x4bf76cfd80000000 0x6a97eed9fb000000 0xdfffffffc000007e 0x03bfffffff800000

def z1040 : W := mkw 0x7ff77dfda2001004 0xfeffeefbfb440020 0xdfffffffc000007e 0x03bfffffff800000

def z1041 : W := mkw 0x8011174e4404fda8 0x2100222e9c8809fb 0x80001fce00007f8e 0x1d00003f9c0000ff

def z1042 : W := mkw 0x696ee0003bfb0003 0x8ad2ddc00077f600 0x79ffe0003fff8071 0xe2f3ffc0007fff00

def z1043 : W := mkw 0x7feef9b1bbfb0003 0xdeffddf36377f600 0xfffffff1ffff807d 0xe3ffffffe3ffff00

def z1044 : W := mkw 0x29001bb037605b04 0x90520037606ec0b6 0xb9801ff03fe07f8d 0xdf73003fe07fc0ff

def z1045 : W := mkw 0x5d744c2900000000 0x02bae89852000000 0xdffffe3fc000007e 0x03bffffc7f800000

def z1046 : W := mkw 0xb45d974e2e9c7409 0x2368bb2e9c5d38e8 0x5e7f9fce3f9c1c66 0xc8bcff3f9c7f3838

def z1047 : W := mkw 0x0b801bb015605b04 0x10170037602ac0b6 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z1048 : W := mkw 0xa00882027fffffb4 0x8140110404ffffff 0x200000003fffff81 0xfc400000007fffff

def z1049 : W := mkw 0xb45d974e6e9df4a9 0x2368bb2e9cdd3be9 0xfe7f9fce3f9ffc6f 0xfbfcff3f9c7f3ff8

def z1050 : W := mkw 0x4ba268b0d1638ba6 0x9c9744d161a2c717 0x01806031c0638390 0x240300c06380c707

def z1051 : W := mkw 0x7feee0003bfb0001 0x02ffddc00077f600 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z1052 : W := mkw 0x3400130036405200 0x00680026006c80a4 0xbe001fc03fe07f8d 0xdf7c003f807fc0ff

def z1053 : W := mkw 0x5ff77dfd80000000 0x7ebfeefbfb000000 0x59fffe3fc0000076 0x00b3fffc7f800000

def z1054 : W := mkw 0x345d954c2a981409 0x2268bb2a98553028 0xfe7f9fce3f9c1c6f 0xcbfcff3f9c7f3838

def z1055 : W := mkw 0x2b800ab037605b04 0x80570015606ec0b6 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z1056 : W := mkw 0x4921c86750cea690 0x00924390cea19d4d 0xe787e1ffc3ffffbb 0x7fcf0fc3ff87ffff

def z1057 : W := mkw 0x3455974c26885409 0x2268ab2e984d10a8 0xfe7f9fce3f807c6f 0xdbfcff3f9c7f00f8

def z1058 : W := mkw 0x5ff7754d80000000 0x6ebfeeea9b000000 0xdfffffcfc000007e 0x03bfffff9f800000

def z1059 : W := mkw 0x7fa27bb037605b04 0x9cff44f7606ec0b6 0xbf807ff03fe07f9d 0xdf7f00ffe07fc0ff

def z1060 : W := mkw 0x8011174ec404f4a8 0x2100222e9d8809e9 0x80001fcfc0007c0e 0x1900003f9f8000f8

def z1061 : W := mkw 0x3f801bb037605b04 0x947f0037606ec0b6 0xff807fffffe07f9f 0xdfff00ffffffc0ff

def z1062 : W := mkw 0xb45d974c2e985409 0x2368bb2e985d30a8 0xde7f9fce3f801c6e 0xcbbcff3f9c7f0038

def z1063 : W := mkw 0x16d73dfd80000000 0x722dae7bfb000000 0xdfffffffc000007e 0x03bfffffff800000

def z1064 : W := mkw 0x0283a0d6c1adada2 0x8c050741ad835b5b 0xe787e1ffc3ffffbb 0x7fcf0fc3ff87ffff

def z1065 : W := mkw 0x000180d6c08cada0 0x00000301ad81195b 0xe787e1ffc3ffffbb 0x7fcf0fc3ff87ffff

def z1066 : W := mkw 0xb45d974e2e9c7409 0x2368bb2e9c5d38e8 0xffffffce3ffffc7f 0xfbffffff9c7ffff8

def z1067 : W := mkw 0x5ff77dfd80000000 0x7ebfeefbfb000000 0xffffffffc06063ff 0x17ffffffff80c0c7

def z1068 : W := mkw 0x145515dc80000000 0x2228aa2bb9000000 0xde7f9fffc000006e 0x03bcff3fff800000

def z1069 : W := mkw 0x1fd73dfc80000000 0x363fae7bf9000000 0xdfffffffc000007e 0x03bfffffff800000

def z1070 : W := mkw 0x5ff77dfd91600000 0xfebfeefbfb22c000 0xdfffffffc060007e 0x03bfffffff80c000

def z1071 : W := mkw 0x5ff55dfd00000000 0x36bfeabbfa000000 0xdfffffffc000007e 0x03bfffffff800000

def z1072 : W := mkw 0x3d001b2037605b04 0x947a0036406ec0b6 0xbe001fc03fe07f8d 0xdf7c003f807fc0ff

def z1073 : W := mkw 0x4bb26c2900000000 0x009764d852000000 0xdffffe3fc000007e 0x03bffffc7f800000

def z1074 : W := mkw 0x496ee00018db0003 0x0a92ddc00031b600 0x587fe0003c1f8070 0xa0b0ffc000783f00

def z1075 : W := mkw 0xfd7c5f293e525219 0x7ffaf8be527ca4a4 0x18781e003c000044 0x8030f03c00780000

def z1076 : W := mkw 0x8011174e4404f698 0x2100222e9c8809ed 0x80001fce00007f8e 0x1d00003f9c0000ff

def z1077 : W := mkw 0xa00882027ffdffad 0x8140110404fffbff 0x200000003fffff81 0xfc400000007fffff

def z1078 : W := mkw 0x80111ffec404ffac 0x3100223ffd8809ff 0x80001fffc0007f8e 0x1d00003fff8000ff

def z1079 : W := mkw 0x8019974e0c9c7408 0x2100332e9c1938e8 0xfe7f9fce3f9c7c6f 0xdbfcff3f9c7f38f8

def z1080 : W := mkw 0x5ff77dfd80001408 0x7ebfeefbfb000028 0xdfffffffc0001c7e 0x0bbfffffff800038

def z1081 : W := mkw 0xb45d974e2e9f740b 0x2368bb2e9c5d3ee8 0xfe7f9fce3f9ffc6f 0xfbfcff3f9c7f3ff8

def z1082 : W := mkw 0x7feef1003bfb1003 0x8effdde20077f620 0x7fffe1c03fff9c71 0xeaffffc3807fff38

def z1083 : W := mkw 0x4ba268b1d1638bb4 0x949744d163a2c717 0x01806031c0638390 0x240300c06380c707

def z1084 : W := mkw 0xfd7c5f293e525214 0xfffaf8be527ca4a4 0x18781e003c000044 0x8030f03c00780000

def z1085 : W := mkw 0xb45d974e2e9c740d 0xb768bb2e9c5d38e8 0xfe7f9fce3f9c7c6f 0xdbfcff3f9c7f38f8

def z1086 : W := mkw 0x496cc00018da0001 0x0292d9800031b400 0x79ffe0003c7f8071 0xa2f3ffc00078ff00

def z1087 : W := mkw 0x407fe44fc89fa4a3 0x6a80ffc89f913f49 0x407fe00fc01f8072 0x2080ffc01f803f00

def z1088 : W := mkw 0xb44c93022e9c7409 0x03689926045d38e8 0xfe7f9fc03f9c7c6d 0xdbfcff3f807f38f8

def z1089 : W := mkw 0x7feee8213bfb0213 0x8effddd04277f604 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z1090 : W := mkw 0x800882025cdfe293 0x0100110404b9bfc5 0x200000003c7fe381 0xb44000000078ffc7

def z1091 : W := mkw 0xa00882026e9ef499 0x0140110404dd3de9 0x200000003f9ffc01 0xf8400000007f3ff8

def z1092 : W := mkw 0x805d844e489ea499 0x2300bb089c913d49 0x407f800e001f8062 0x2080ff001c003f00

def z1093 : W := mkw 0x805d864e0c9c6409 0x2300bb0c9c1938c8 0xfe7f9fce3f9c7c6f 0xdbfcff3f9c7f38f8

def z1094 : W := mkw 0x345d954e2a9c2401 0x2268bb2a9c553848 0xfe7f9fce3f9c7c6f 0xdbfcff3f9c7f38f8

def z1095 : W := mkw 0x7feee0903bfb0903 0x8effddc12077f612 0x7fffe0303fff83f1 0xe6ffffc0607fff07

def z1096 : W := mkw 0x4ba268b1d16389a2 0xdc9744d163a2c713 0x01806031c0638390 0x240300c06380c707

def z1097 : W := mkw 0x4bf76cfd80000000 0x7e97eed9fb000000 0xd9fffe3fc000007e 0x03b3fffc7f800000

def z1098 : W := mkw 0x7feef9203bfb0003 0x9effddf24077f600 0x7ffffe003fff8075 0xe2fffffc007fff00

def z1099 : W := mkw 0x3f823bb037605b04 0x947f0477606ec0b6 0xff87fff03fe07fbd 0xdfff0fffe07fc0ff

def z1100 : W := mkw 0x3d001bb037605b04 0x947a0037606ec0b6 0xb8001ff03fe07f8d 0xdd70003fe07fc0ff

def z1101 : W := mkw 0x5ff77dfd80000000 0x22bfeefbfb000000 0xdfffffffc000007e 0x03bfffffff800000

def z1102 : W := mkw 0x80110e6fc404e290 0x6100221cdf8809c5 0x80001e3fc000638e 0x1500003c7f8000c7

def z1103 : W := mkw 0xa00882027ffffb97 0x8140110404fffff7 0x200000003fffff81 0xfc400000007fffff

def z1104 : W := mkw 0x80111f6f4404e290 0x2100223ede8809c5 0x80001fffc000638e 0x1500003fff8000c7

def z1105 : W := mkw 0x49314c6d00000000 0x00926298da000000 0xdfffffffc000007e 0x03bfffffff800000

def z1106 : W := mkw 0x16d735dc80000000 0x7e2dae6bb9000000 0xdfffffffc000007e 0x03bfffffff800000

def z1107 : W := mkw 0x7feef9b03bfb1b07 0x9effddf36077f636 0x7fffe1f03fff9ff1 0xeeffffc3e07fff3f

def z1108 : W := mkw 0x7feef1003bfb0003 0xfeffdde20077f600 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z1109 : W := mkw 0x49776c6d80000000 0x6a92eed8db000000 0x587ffe0fc0000076 0x00b0fffc1f800000

def z1110 : W := mkw 0x5ff77dfd81210002 0xfebfeefbfb024200 0xdfffffffc000007e 0x03bfffffff800000

def z1111 : W := mkw 0x7feee0003bfb0003 0x8effddc00077f600 0xffffe1c03ffffc79 0xfbffffc3807ffff8

def z1112 : W := mkw 0x746ee0003bfb0003 0x8ae8ddc00077f600 0x7e7fe0003fff8071 0xe2fcffc0007fff00

def z1113 : W := mkw 0x36c7b1d4a3a91d2d 0xb66d8f63a947523a 0x060781c003801c20 0x480c0f0380070038

def z1114 : W := mkw 0xc07fe44fc89fa4b3 0x0b80ffc89f913f49 0x407fe00fc01f8072 0x2080ffc01f803f00

def z1115 : W := mkw 0x204c80003bfb0003 0x824099000077f600 0x607f80003fff8061 0xe0c0ff00007fff00

def z1116 : W := mkw 0xb45d974e6e9cf699 0x2368bb2e9cdd39ed 0xfe7f9fce3f9c7fef 0xdffcff3f9c7f38ff

def z1117 : W := mkw 0x3680139037605b04 0x946d0027206ec0b6 0xbe001fc03fe07f8d 0xdf7c003f807fc0ff

def z1118 : W := mkw 0x5ff77dfd80000000 0x7ebfeefbfb000000 0xffffffffc3807c7f 0x5bffffffff8700f8

def z1119 : W := mkw 0x7feee090bbfb0003 0x8effddc12177f600 0x7fffe031ffff8071 0xe2ffffc063ffff00

def z1120 : W := mkw 0x36c7b1d4a3a91d2b 0xae6d8f63a947523a 0x060781c003801c20 0x480c0f0380070038

def z1121 : W := mkw 0xb45d974e6e9cf489 0x2368bb2e9cdd39e9 0xfe7f9fce3fffffef 0xfffcff3f9c7fffff

def z1122 : W := mkw 0x0283a0d6c1adada0 0x5c050741ad835b5b 0xe787e1ffc3ffffbb 0x7fcf0fc3ff87ffff

def z1123 : W := mkw 0x805d844f489ca499 0x2300bb089e913949 0x407f800fc01c0062 0x0080ff001f803800

def z1124 : W := mkw 0x3455974e268c7400 0x2268ab2e9c4d18e8 0xfe7f9fce3f9c7c6f 0xdbfcff3f9c7f38f8

def z1125 : W := mkw 0x36c7b1d4a3a91d27 0x9e6d8f63a947523a 0x060781c003801c20 0x480c0f0380070038

def z1126 : W := mkw 0xb45d174e2e147000 0x2368ba2e9c5c28e0 0xfe7f9fce3f9c7c6f 0xdbfcff3f9c7f38f8

def z1127 : W := mkw 0x3f801bb027205900 0x147f0037604e40b2 0xbf801ff03fe07f8d 0xdf7f003fe07fc0ff

def z1128 : W := mkw 0x36cea0002bb90003 0x8e6d9d4000577200 0x7fffe0003fff8071 0xe2ffffc0007fff00

def z1129 : W := mkw 0x5ff77dfd81210920 0x7ebfeefbfb024212 0xdfffffffc000007e 0x03bfffffff800000

def z1130 : W := mkw 0x5ff77dfd90400200 0x7ebfeefbfb208004 0xdfffffffc06003fe 0x07bfffffff80c007

def z1131 : W := mkw 0x0283a0d6c1adada4 0x94050741ad835b5b 0xe787e1ffc3ffffbb 0x7fcf0fc3ff87ffff

def z1132 : W := mkw 0x5ff77dfd90400204 0xfebfeefbfb208004 0xdfffffffc000007e 0x03bfffffff800000

def z1133 : W := mkw 0x7d6ee0003adb0003 0x8efaddc00075b600 0x79ffe0003c7f8071 0xa2f3ffc00078ff00

def z1134 : W := mkw 0x5ff77dfd80030002 0x7ebfeefbfb000600 0xdfffffffc003807e 0x23bfffffff800700

def z1135 : W := mkw 0x344c80003ada0001 0x026899000075b400 0x7e7f80003fff8061 0xe2fcff00007fff00

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z7,z8,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z9])],[(0,[z1,z2,z3,z7,z5,z6,z10]),(0,[z11,z1,z2,z3,z7,z5,z6]),(1,[z1,z3,z12,z7,z5,z6]),(0,[z1,z2,z3,z13,z5,z6,z14])],[(0,[z15,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z16,z3,z7,z5,z6])],[(0,[z1,z2,z3,z17,z7,z5,z6]),(0,[z18,z1,z3,z7,z19,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z20]),(0,[z21,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z22,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z23])],[(0,[z1,z2,z3,z7,z24,z5,z6]),(0,[z1,z25,z2,z3,z7,z5,z6]),(0,[z26,z1,z2,z3,z7,z5,z6]),(0,[z27,z1,z2,z3,z7,z5,z6]),(1,[z1,z28,z2,z3,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z29]),(0,[z1,z30,z2,z3,z7,z5,z6])],[(0,[z11,z1,z2,z3,z31,z5,z6]),(0,[z1,z2,z3,z7,z32,z5,z6]),(0,[z33,z1,z34,z3,z7,z5,z6]),(1,[z1,z2,z35,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z14])],[(0,[z36,z1,z2,z37,z3,z7,z6]),(0,[z1,z2,z38,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z39,z5,z6])]],
   [[(0,[z18,z1,z40,z3,z7,z5,z6]),(0,[z41,z1,z2,z3,z7,z5,z6]),(0,[z1,z42,z2,z7,z5,z43,z6]),(0,[z1,z44,z3,z7,z5,z6,z45]),(0,[z1,z46,z3,z47,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z48]),(0,[z1,z49,z2,z3,z7,z5,z6])],[(0,[z1,z2,z50,z3,z7,z51,z6]),(0,[z1,z28,z2,z3,z7,z5,z6])],[(0,[z1,z52,z2,z3,z7,z5,z6]),(0,[z1,z44,z34,z3,z7,z5,z6]),(0,[z53,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z54,z7,z5,z6])],[(0,[z1,z2,z55,z3,z7,z5,z6]),(0,[z1,z56,z2,z3,z7,z5,z6]),(1,[z1,z2,z57,z7,z5,z6])],[(0,[z58,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z59]),(0,[z60,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z46,z3,z61,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z62]),(0,[z1,z2,z3,z7,z63,z5,z6])],[(0,[z64,z2,z3,z7,z5,z6,z65]),(0,[z1,z66,z3,z7,z51,z5,z6]),(0,[z1,z67,z2,z3,z7,z51,z6]),(0,[z68,z1,z2,z3,z7,z5,z6])],[(0,[z1,z2,z69,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z70,z5,z6]),(0,[z1,z2,z71,z3,z7,z5,z6]),(0,[z72,z1,z2,z3,z7,z63,z5]),(0,[z1,z73,z2,z3,z7,z5,z6]),(0,[z1,z74,z2,z3,z7,z5,z6]),(0,[z1,z2,z46,z7,z75,z5,z6])],[(0,[z18,z76,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z77,z7,z5,z6]),(0,[z1,z2,z3,z78,z5,z43,z6]),(0,[z79,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z80])]],
   [[(0,[z18,z1,z3,z7,z5,z81,z6]),(0,[z64,z1,z2,z3,z7,z82,z6]),(0,[z1,z83,z2,z7,z8,z5,z6]),(0,[z84,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z85,z5,z6])],[(1,[z1,z2,z3,z86,z5,z6]),(1,[z1,z2,z55,z3,z7,z6]),(0,[z1,z2,z3,z7,z87,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z88]),(0,[z1,z2,z89,z3,z7,z5,z6])],[(0,[z1,z2,z90,z3,z7,z5,z6]),(0,[z1,z2,z91,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z92,z5,z6]),(0,[z1,z2,z3,z93,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z94]),(0,[z1,z2,z95,z3,z96,z5,z6])],[(0,[z1,z97,z2,z3,z7,z5,z6]),(0,[z1,z98,z34,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z99,z5,z6]),(0,[z1,z100,z2,z3,z7,z5,z6])],[(0,[z1,z2,z3,z7,z5,z101,z6]),(0,[z1,z2,z3,z7,z102,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z103])],[(0,[z33,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z104,z7,z5,z6]),(1,[z1,z2,z105,z7,z106,z6])],[(0,[z107,z1,z76,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z108]),(0,[z1,z98,z109,z2,z3,z7,z6]),(0,[z1,z2,z3,z110,z7,z5,z6])],[(0,[z1,z111,z2,z3,z7,z5,z6]),(0,[z1,z3,z7,z32,z5,z43,z6]),(1,[z1,z2,z3,z7,z112,z6]),(0,[z1,z2,z113,z7,z5,z6,z114]),(0,[z1,z115,z116,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z117])]],
   [[(0,[z1,z2,z118,z3,z7,z5,z6]),(0,[z1,z2,z46,z3,z7,z5,z6])],[(0,[z1,z2,z3,z7,z119,z5,z6]),(0,[z33,z1,z66,z3,z7,z5,z6]),(0,[z1,z66,z2,z120,z7,z5,z6]),(0,[z1,z109,z2,z95,z3,z5,z6]),(0,[z1,z44,z2,z3,z7,z5,z6]),(0,[z1,z121,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z122,z5,z6]),(0,[z1,z2,z3,z7,z5,z123,z6])],[(0,[z124,z1,z2,z3,z7,z5,z6]),(0,[z64,z1,z2,z3,z7,z5,z125]),(0,[z1,z2,z126,z3,z7,z5,z6]),(0,[z1,z2,z127,z7,z106,z5,z6]),(0,[z1,z98,z2,z3,z7,z128,z6]),(0,[z1,z129,z2,z113,z7,z5,z6]),(0,[z1,z2,z130,z3,z7,z5,z6])],[(0,[z72,z1,z2,z3,z7,z5,z6]),(0,[z2,z3,z7,z5,z125,z6,z65]),(1,[z1,z2,z3,z7,z131,z6]),(0,[z1,z132,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z61,z5,z6])],[(0,[z1,z2,z3,z7,z133,z5,z6]),(0,[z1,z134,z2,z35,z7,z5,z6]),(0,[z1,z2,z3,z7,z135,z5,z6])],[(0,[z1,z2,z3,z7,z136,z5,z6]),(0,[z1,z137,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z138,z6]),(0,[z1,z2,z3,z7,z5,z6,z139]),(1,[z1,z2,z3,z7,z63,z14])],[(0,[z1,z2,z3,z7,z5,z140,z6]),(1,[z1,z2,z46,z61,z5,z6]),(0,[z1,z2,z113,z46,z7,z5,z6])],[(0,[z1,z141,z2,z3,z7,z5,z6]),(1,[z1,z66,z3,z51,z5,z6]),(0,[z1,z142,z2,z7,z75,z5,z6])]],
   [[(0,[z1,z143,z2,z3,z7,z5,z6]),(0,[z144,z1,z2,z3,z7,z5,z6]),(1,[z1,z2,z145,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z146]),(0,[z147,z1,z2,z148,z3,z5,z6])],[(0,[z149,z1,z2,z3,z7,z5,z6]),(0,[z11,z1,z2,z3,z96,z5,z6]),(0,[z147,z1,z2,z127,z7,z5,z6]),(0,[z150,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z151,z6]),(0,[z1,z152,z2,z3,z7,z5,z6])],[(0,[z1,z2,z3,z7,z5,z153,z6]),(0,[z1,z2,z3,z3,z7,z5,z6]),(1,[z1,z42,z2,z7,z5,z6]),(0,[z1,z98,z2,z3,z7,z5,z6]),(0,[z1,z2,z154,z3,z7,z5,z6])],[(0,[z155,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z156,z3,z7,z5,z6]),(0,[z1,z2,z3,z157,z7,z5,z6]),(0,[z1,z2,z158,z3,z7,z5,z6]),(0,[z1,z2,z159,z3,z7,z5,z6])],[(0,[z107,z1,z2,z160,z7,z5,z6])],[(0,[z161,z1,z2,z3,z7,z5,z6]),(0,[z36,z162,z2,z3,z7,z5,z6]),(0,[z1,z163,z2,z3,z7,z5,z6]),(0,[z1,z164,z2,z3,z7,z5,z6])],[(0,[z2,z3,z31,z7,z165,z5,z6]),(0,[z1,z2,z95,z3,z165,z5,z6]),(0,[z1,z134,z2,z3,z166,z5,z6]),(1,[z1,z3,z47,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z167,z6])],[(1,[z1,z168,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z169,z6]),(0,[z1,z2,z148,z3,z7,z5,z170])]],
   [[(0,[z1,z2,z171,z3,z7,z5,z6]),(0,[z1,z2,z172,z3,z7,z5,z6]),(1,[z1,z2,z7,z173,z5,z6])],[(0,[z1,z174,z2,z3,z7,z43,z6]),(0,[z1,z2,z3,z7,z5,z125,z6]),(0,[z1,z2,z3,z7,z5,z6,z175]),(0,[z176,z1,z2,z3,z7,z5,z6]),(0,[z1,z177,z2,z3,z7,z5,z6])],[(0,[z36,z1,z2,z3,z7,z43,z6]),(0,[z1,z2,z3,z7,z5,z178,z6]),(0,[z147,z1,z129,z2,z7,z5,z6]),(0,[z147,z1,z2,z7,z106,z5,z6]),(0,[z1,z2,z179,z3,z7,z5,z6])],[(0,[z1,z2,z3,z7,z180,z5,z6]),(0,[z181,z1,z2,z3,z7,z5,z6])],[(0,[z1,z109,z2,z148,z3,z5,z6]),(0,[z1,z2,z148,z3,z7,z96,z5])],[(0,[z1,z2,z182,z3,z7,z5,z6]),(0,[z183,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z184])],[(0,[z1,z2,z3,z7,z5,z185,z6]),(0,[z186,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z187,z5,z6]),(0,[z1,z188,z2,z3,z7,z5,z6])],[(0,[z1,z98,z2,z3,z189,z5,z6]),(0,[z1,z190,z2,z3,z7,z5,z6])]],
   [[(0,[z1,z2,z126,z7,z5,z6,z65]),(0,[z1,z2,z148,z46,z3,z5,z6])],[(0,[z107,z1,z34,z3,z7,z5,z6]),(0,[z191,z1,z2,z3,z7,z5,z6]),(0,[z1,z83,z2,z3,z7,z5,z6]),(0,[z192,z1,z2,z3,z7,z5,z6]),(0,[z1,z129,z2,z46,z3,z5,z6])],[(0,[z1,z2,z3,z7,z5,z6,z193]),(0,[z1,z2,z3,z7,z194,z5,z6]),(0,[z195,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z7,z173,z5,z6,z170]),(0,[z1,z100,z2,z3,z96,z5,z6]),(0,[z1,z196,z2,z3,z7,z5,z6])],[(0,[z18,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z197,z5,z6]),(0,[z1,z2,z198,z3,z7,z6,z65]),(0,[z1,z199,z2,z3,z7,z5,z6]),(0,[z200,z1,z2,z3,z7,z5,z6]),(0,[z1,z201,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z202,z7,z5,z6]),(0,[z203,z1,z2,z3,z7,z5,z6])],[(0,[z1,z204,z2,z3,z7,z5,z6]),(0,[z11,z1,z109,z2,z3,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z205]),(0,[z1,z206,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z189,z5,z6]),(0,[z1,z2,z3,z96,z5,z6,z170])],[(0,[z11,z1,z2,z3,z165,z5,z6]),(0,[z1,z2,z3,z7,z5,z81,z6]),(0,[z1,z2,z207,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z208,z5,z6]),(0,[z1,z121,z2,z113,z7,z5,z6]),(0,[z1,z2,z158,z3,z5,z6,z114]),(0,[z1,z2,z3,z209,z7,z5,z6])],[(0,[z1,z210,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z211,z6]),(0,[z1,z2,z3,z7,z5,z6,z212]),(0,[z1,z2,z3,z7,z5,z6,z213])],[(0,[z1,z214,z2,z3,z7,z5,z6]),(0,[z1,z2,z215,z3,z7,z5,z6]),(0,[z1,z2,z50,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z216,z5,z6])]],
   [[(0,[z0,z1,z2,z148,z3,z5,z6]),(0,[z1,z42,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z65])],[(0,[z1,z217,z2,z3,z7,z5,z6]),(0,[z218,z1,z2,z3,z7,z5,z6]),(1,[z1,z2,z219,z7,z5,z6])],[(0,[z1,z220,z2,z3,z7,z5,z6]),(0,[z1,z221,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z222,z6]),(0,[z223,z1,z2,z3,z7,z5,z6]),(0,[z1,z129,z2,z7,z61,z5,z6]),(0,[z1,z2,z3,z7,z224,z5,z6])],[(0,[z1,z2,z3,z7,z5,z5,z6])],[(0,[z1,z2,z3,z7,z5,z6,z225]),(0,[z1,z34,z3,z7,z8,z5,z6]),(0,[z33,z1,z226,z3,z7,z5,z6]),(1,[z1,z44,z3,z7,z5,z45]),(1,[z1,z74,z3,z7,z5,z6]),(0,[z1,z2,z227,z3,z7,z5,z6]),(0,[z228,z1,z2,z3,z7,z5,z6])],[(0,[z1,z2,z3,z7,z229,z5,z6]),(0,[z1,z2,z3,z7,z5,z230,z6]),(0,[z1,z28,z2,z105,z3,z5,z6]),(0,[z1,z2,z3,z7,z5,z231,z6])],[(0,[z1,z232,z2,z3,z7,z5,z6]),(0,[z1,z66,z2,z3,z51,z5,z6]),(0,[z233,z1,z2,z3,z7,z5,z6])],[(0,[z162,z2,z3,z7,z24,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z234]),(0,[z1,z3,z7,z19,z5,z128,z6]),(0,[z1,z2,z3,z235,z7,z5,z6])]],
   [[(0,[z236,z1,z2,z3,z7,z5,z6]),(0,[z237,z1,z2,z3,z7,z5,z6]),(1,[z1,z238,z3,z7,z5,z6]),(0,[z1,z239,z2,z3,z7,z5,z6]),(0,[z1,z142,z2,z3,z7,z6,z80]),(0,[z1,z2,z148,z3,z7,z5,z6])],[(0,[z240,z1,z2,z3,z7,z5,z6]),(0,[z1,z3,z7,z19,z5,z81,z6])],[(0,[z241,z1,z2,z3,z7,z5,z6]),(0,[z242,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z243,z5,z6])],[(0,[z1,z2,z244,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z245,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z246]),(1,[z1,z2,z3,z247,z5,z6])],[(0,[z248,z1,z2,z3,z7,z5,z6]),(1,[z1,z249,z2,z7,z5,z6]),(0,[z1,z2,z3,z7,z250,z5,z6])],[(0,[z107,z1,z2,z3,z86,z5,z6]),(0,[z251,z1,z2,z252,z7,z5,z6]),(0,[z1,z2,z3,z7,z253,z5,z6]),(0,[z1,z2,z254,z3,z5,z6,z65]),(1,[z1,z2,z255,z7,z5,z6]),(0,[z256,z1,z2,z3,z7,z5,z6])],[(0,[z257,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z258,z5,z6]),(0,[z1,z98,z2,z3,z7,z19,z6]),(0,[z1,z2,z7,z106,z5,z6,z80]),(0,[z1,z2,z116,z3,z7,z5,z6])],[(0,[z1,z2,z3,z7,z259,z5,z6]),(0,[z260,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z261]),(0,[z1,z2,z3,z7,z262,z5,z43]),(0,[z1,z2,z3,z7,z5,z263,z6])]],
   [[(0,[z264,z1,z2,z3,z7,z5,z6]),(1,[z1,z2,z3,z265,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z266])],[(0,[z18,z107,z2,z3,z7,z5,z6]),(0,[z1,z2,z127,z3,z7,z5,z6]),(0,[z1,z2,z7,z8,z75,z5,z6]),(0,[z1,z267,z2,z3,z7,z5,z6]),(0,[z1,z174,z2,z37,z3,z7,z6])],[(1,[z1,z137,z2,z3,z7,z6]),(0,[z1,z2,z268,z3,z7,z5,z6]),(0,[z1,z2,z3,z269,z7,z5,z6]),(0,[z1,z270,z2,z3,z7,z5,z6])],[(0,[z64,z1,z2,z3,z7,z63,z5]),(0,[z1,z3,z7,z5,z271,z6,z65]),(0,[z1,z142,z2,z7,z8,z5,z6]),(0,[z1,z272,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z273,z6])],[(0,[z1,z2,z3,z7,z5,z6,z274]),(0,[z18,z1,z76,z3,z7,z5,z6]),(1,[z275,z2,z276,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z277]),(0,[z1,z226,z2,z127,z7,z5,z6])],[(0,[z278,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z31,z7,z5,z6]),(0,[z147,z1,z2,z3,z61,z5,z6]),(0,[z1,z2,z279,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z280,z5,z6]),(1,[z1,z2,z3,z13,z5,z6])],[(0,[z1,z2,z3,z7,z281,z5,z6]),(0,[z282,z1,z2,z3,z7,z5,z6]),(0,[z1,z283,z2,z3,z7,z5,z6])],[(0,[z1,z174,z2,z3,z7,z24,z6]),(0,[z1,z2,z3,z7,z284,z5,z6]),(0,[z285,z1,z2,z3,z7,z5,z6])]],
   [[(0,[z36,z1,z2,z3,z7,z24,z6]),(0,[z1,z129,z2,z3,z51,z5,z6]),(0,[z286,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z287,z6]),(0,[z1,z288,z2,z3,z7,z5,z6]),(0,[z289,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z290,z7,z5,z6])],[(0,[z251,z1,z2,z276,z7,z5,z6]),(1,[z251,z2,z252,z7,z5,z6]),(0,[z1,z2,z3,z7,z78,z5,z6]),(0,[z162,z1,z2,z37,z3,z7,z6]),(0,[z1,z2,z3,z7,z5,z291,z6]),(1,[z1,z3,z157,z7,z5,z6]),(0,[z1,z2,z292,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z293]),(0,[z1,z2,z294,z3,z7,z5,z6])],[(0,[z1,z2,z3,z7,z5,z6,z295]),(0,[z296,z1,z2,z3,z7,z5,z6]),(0,[z297,z1,z2,z3,z7,z5,z6])],[(0,[z275,z1,z2,z252,z7,z5,z6]),(0,[z1,z298,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z299,z5,z6]),(0,[z300,z1,z2,z3,z7,z5,z6]),(1,[z1,z2,z3,z166,z5,z6]),(0,[z1,z2,z3,z7,z301,z5,z6])],[(0,[z1,z2,z3,z7,z302,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z303]),(0,[z1,z34,z2,z116,z3,z7,z6]),(0,[z1,z304,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z305]),(0,[z1,z2,z46,z7,z61,z5,z6]),(0,[z1,z306,z2,z3,z7,z5,z6])],[(0,[z1,z2,z3,z7,z307,z5,z6]),(0,[z1,z2,z308,z3,z7,z5,z6]),(0,[z1,z105,z3,z157,z7,z5,z6])],[(0,[z309,z1,z2,z3,z7,z5,z6]),(0,[z1,z310,z2,z3,z7,z5,z6]),(0,[z1,z142,z2,z3,z7,z106,z6]),(0,[z1,z249,z2,z3,z7,z5,z6])],[(0,[z1,z2,z311,z3,z7,z5,z6]),(0,[z1,z312,z2,z3,z7,z5,z6]),(0,[z1,z2,z313,z3,z7,z5,z6])]],
   [[(1,[z1,z2,z314,z7,z5,z6]),(0,[z1,z2,z3,z7,z315,z5,z6]),(0,[z64,z1,z2,z3,z7,z5,z6]),(0,[z1,z83,z226,z3,z7,z5,z6]),(0,[z1,z2,z316,z3,z7,z5,z6])],[(0,[z1,z2,z317,z3,z7,z5,z6]),(0,[z147,z1,z2,z3,z7,z5,z6]),(0,[z1,z109,z2,z3,z61,z5,z6]),(0,[z1,z2,z318,z3,z7,z5,z6]),(0,[z319,z1,z2,z3,z7,z5,z6]),(0,[z1,z320,z2,z3,z7,z5,z6])],[(0,[z1,z134,z2,z3,z7,z5,z81]),(1,[z2,z3,z7,z5,z6,z103])],[(0,[z1,z83,z2,z3,z321,z5,z6]),(0,[z1,z174,z2,z37,z3,z7,z5])],[(0,[z322,z1,z2,z3,z7,z5,z6]),(0,[z36,z2,z3,z7,z5,z125,z6]),(0,[z1,z2,z3,z323,z7,z5,z6]),(0,[z1,z2,z3,z7,z324,z5,z6])],[(0,[z1,z2,z276,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z325,z5,z6]),(1,[z1,z2,z126,z7,z5,z6]),(0,[z1,z2,z3,z326,z7,z5,z6])],[(0,[z1,z2,z327,z3,z7,z5,z6]),(1,[z1,z2,z328,z7,z5,z6]),(0,[z1,z98,z2,z3,z265,z5,z6]),(0,[z329,z1,z2,z3,z7,z5,z6])],[(0,[z1,z76,z2,z3,z7,z5,z6]),(0,[z275,z1,z2,z276,z7,z5,z6]),(0,[z330,z1,z2,z3,z7,z5,z6]),(0,[z1,z331,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z332,z5,z6])]],
   [[(0,[z1,z2,z3,z7,z5,z333,z6]),(0,[z1,z2,z334,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z335]),(0,[z1,z2,z3,z7,z5,z336,z6])],[(0,[z1,z2,z3,z7,z5,z6,z337]),(1,[z1,z109,z2,z3,z6,z338])],[(0,[z1,z339,z2,z3,z7,z5,z6]),(0,[z251,z1,z2,z7,z106,z5,z6]),(0,[z1,z340,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z341]),(0,[z1,z2,z3,z7,z5,z342,z6])],[(0,[z64,z72,z2,z3,z7,z5,z6]),(0,[z1,z343,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z344]),(0,[z1,z2,z3,z7,z5,z6,z345]),(0,[z1,z2,z113,z3,z7,z5,z114])],[(0,[z1,z346,z2,z3,z7,z5,z6]),(0,[z1,z3,z7,z8,z19,z5,z6]),(0,[z1,z2,z347,z3,z7,z5,z6]),(0,[z1,z348,z2,z3,z7,z5,z6]),(0,[z1,z109,z2,z116,z3,z5,z6]),(0,[z1,z2,z3,z57,z7,z5,z6])],[(0,[z1,z2,z3,z349,z7,z5,z6]),(0,[z1,z2,z127,z113,z7,z5,z6]),(1,[z33,z1,z95,z3,z5,z6]),(0,[z1,z142,z2,z7,z61,z5,z6]),(0,[z1,z109,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z247,z5,z6,z14])],[(0,[z350,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z351,z6]),(0,[z1,z352,z2,z3,z7,z5,z6]),(0,[z1,z353,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z354,z6]),(0,[z1,z355,z2,z3,z7,z5,z6])],[(0,[z356,z1,z2,z3,z7,z5,z6]),(0,[z18,z1,z34,z3,z7,z5,z6]),(0,[z2,z276,z3,z252,z7,z5,z6]),(1,[z1,z83,z7,z8,z5,z6]),(0,[z1,z2,z7,z8,z106,z5,z6]),(0,[z33,z1,z2,z3,z51,z5,z6]),(0,[z357,z1,z2,z3,z7,z5,z6]),(0,[z1,z358,z3,z7,z5,z6,z14])]],
   [[],[(0,[z1,z359,z2,z3,z7,z5,z6]),(0,[z1,z2,z116,z3,z7,z6,z338])],[(0,[z76,z2,z40,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z360,z5,z6]),(0,[z1,z2,z3,z7,z7,z5,z6]),(0,[z1,z2,z361,z3,z7,z5,z6]),(0,[z1,z362,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z363,z6]),(0,[z1,z2,z364,z3,z7,z5,z6])],[(0,[z1,z2,z3,z51,z96,z5,z6]),(0,[z1,z2,z7,z365,z5,z6,z14])],[(0,[z1,z2,z3,z7,z19,z5,z6]),(0,[z1,z2,z366,z3,z7,z5,z6]),(0,[z1,z142,z2,z3,z7,z5,z6]),(0,[z1,z115,z2,z3,z7,z5,z6]),(0,[z1,z2,z367,z3,z7,z5,z6])],[(0,[z33,z1,z95,z3,z7,z5,z6]),(0,[z368,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z116,z3,z7,z4,z6])],[(0,[z369,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z271,z6]),(0,[z1,z34,z3,z7,z5,z128,z6])],[(0,[z370,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z86,z5,z6]),(0,[z1,z2,z3,z7,z371,z5,z6]),(0,[z1,z2,z3,z7,z5,z372,z6]),(0,[z1,z2,z105,z7,z106,z5,z6]),(0,[z1,z2,z3,z7,z373,z5,z6]),(0,[z1,z2,z374,z3,z7,z5,z6])]],
   [[(0,[z1,z2,z40,z3,z7,z5,z6]),(0,[z275,z1,z2,z7,z106,z5,z6]),(0,[z1,z375,z2,z3,z7,z5,z6]),(0,[z1,z2,z376,z3,z7,z5,z6]),(0,[z1,z34,z3,z7,z5,z81,z6]),(0,[z1,z2,z3,z96,z4,z5,z6])],[(1,[z107,z40,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z377,z5,z6]),(0,[z0,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z378,z5,z6]),(0,[z1,z2,z3,z7,z379,z5,z6]),(0,[z1,z2,z3,z7,z380,z5,z6])],[(0,[z1,z2,z3,z7,z5,z381,z6]),(0,[z1,z2,z105,z3,z7,z6,z80]),(0,[z1,z382,z2,z3,z7,z5,z6]),(0,[z1,z2,z219,z7,z5,z6,z14])],[(0,[z275,z251,z2,z3,z7,z5,z6]),(0,[z383,z1,z2,z3,z7,z5,z6]),(0,[z1,z129,z109,z2,z3,z5,z6])],[(0,[z1,z2,z3,z7,z384,z5,z6]),(0,[z1,z385,z2,z3,z7,z5,z6]),(0,[z162,z1,z2,z3,z7,z43,z6]),(1,[z1,z2,z3,z7,z262,z5]),(0,[z72,z1,z174,z2,z3,z7,z5]),(0,[z1,z2,z3,z328,z7,z5,z6]),(1,[z386,z2,z3,z7,z5,z6])],[(1,[z1,z2,z3,z387,z5,z6]),(0,[z1,z226,z127,z3,z7,z5,z6]),(0,[z1,z2,z7,z75,z106,z5,z6]),(0,[z1,z2,z3,z7,z5,z388,z6]),(0,[z1,z389,z2,z3,z7,z5,z6])],[(0,[z1,z2,z3,z7,z5,z6,z390]),(0,[z1,z2,z3,z391,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z128,z6]),(0,[z1,z2,z392,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z393])],[(1,[z1,z3,z7,z32,z5,z6]),(0,[z1,z2,z254,z3,z7,z5,z6]),(0,[z1,z2,z3,z85,z5,z6,z114]),(1,[z1,z2,z148,z3,z5,z170])]],
   [[(0,[z1,z2,z3,z7,z5,z394,z6]),(0,[z1,z2,z3,z7,z5,z6,z395]),(0,[z1,z396,z2,z3,z7,z5,z6]),(0,[z397,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z398])],[(0,[z107,z1,z44,z3,z7,z5,z6]),(0,[z275,z2,z276,z3,z7,z5,z6]),(0,[z1,z2,z198,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z51,z5,z6]),(0,[z1,z98,z2,z145,z7,z5,z6]),(0,[z1,z134,z3,z7,z5,z81,z6])],[(0,[z1,z2,z46,z3,z96,z5,z6])],[(0,[z1,z399,z2,z3,z7,z5,z6]),(0,[z33,z1,z3,z7,z8,z5,z6]),(0,[z147,z1,z2,z7,z8,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z400])],[(0,[z1,z401,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z114]),(0,[z1,z402,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z403])],[(0,[z1,z2,z3,z404,z7,z5,z6]),(0,[z1,z2,z3,z7,z112,z5,z6]),(0,[z72,z1,z2,z3,z7,z5,z65]),(0,[z1,z405,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z406,z6]),(0,[z1,z116,z3,z12,z7,z5,z6]),(0,[z1,z2,z3,z7,z407,z5,z6])],[(0,[z408,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z409,z6]),(0,[z1,z67,z2,z3,z7,z5,z6]),(0,[z1,z2,z255,z7,z5,z6,z170])],[(0,[z1,z2,z3,z7,z5,z6,z410]),(0,[z1,z411,z2,z3,z7,z5,z6]),(0,[z1,z2,z276,z7,z8,z5,z6]),(0,[z1,z2,z3,z51,z165,z5,z6]),(0,[z1,z412,z2,z3,z7,z5,z6]),(0,[z1,z2,z413,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z63,z5,z14])]],
   [[(0,[z1,z2,z414,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z415]),(0,[z416,z1,z2,z3,z7,z5,z6]),(0,[z64,z36,z2,z3,z7,z5,z6]),(0,[z1,z2,z417,z3,z7,z5,z6]),(0,[z1,z418,z2,z3,z7,z5,z6]),(0,[z1,z2,z145,z3,z7,z5,z6])],[(0,[z419,z1,z2,z3,z7,z5,z6]),(1,[z1,z2,z3,z7,z82,z6]),(0,[z1,z2,z3,z7,z131,z6,z65]),(0,[z420,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z421,z7,z5,z6]),(0,[z1,z2,z7,z61,z106,z5,z6]),(0,[z1,z422,z2,z3,z7,z5,z6]),(0,[z1,z423,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z173,z5,z6])],[(0,[z1,z2,z3,z7,z424,z5,z6]),(0,[z1,z2,z95,z3,z4,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z425]),(0,[z426,z1,z2,z3,z7,z5,z6]),(0,[z1,z427,z2,z3,z7,z5,z6])],[(0,[z1,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z428]),(0,[z1,z2,z3,z7,z429,z5,z6]),(0,[z1,z430,z2,z3,z7,z5,z6]),(0,[z1,z44,z134,z3,z7,z5,z6]),(0,[z1,z249,z2,z116,z7,z5,z6])],[(0,[z1,z2,z3,z7,z5,z6,z431]),(0,[z1,z2,z3,z7,z131,z5,z6]),(0,[z432,z1,z2,z3,z7,z5,z6])],[(0,[z1,z2,z127,z7,z61,z5,z6]),(0,[z1,z433,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z434])],[(0,[z435,z1,z2,z3,z7,z5,z6]),(0,[z1,z436,z2,z3,z7,z5,z6]),(0,[z1,z437,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z247,z7,z5,z6])],[(0,[z251,z1,z2,z7,z75,z5,z6])]],
   [[(0,[z1,z142,z2,z113,z7,z5,z6]),(0,[z1,z2,z105,z3,z7,z106,z6]),(0,[z1,z2,z116,z57,z7,z5,z6])],[(0,[z11,z2,z3,z31,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z438]),(0,[z1,z34,z2,z105,z3,z7,z6]),(0,[z439,z1,z2,z3,z7,z5,z6]),(0,[z1,z440,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z96,z5,z6])],[(0,[z1,z2,z3,z7,z441,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z45])],[(0,[z0,z2,z3,z7,z165,z5,z6]),(0,[z1,z2,z442,z3,z7,z5,z6]),(0,[z1,z74,z46,z3,z7,z5,z6]),(0,[z1,z2,z3,z443,z7,z5,z6]),(1,[z1,z2,z113,z7,z5,z114])],[(0,[z444,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z445,z3,z7,z5,z6]),(0,[z1,z98,z142,z2,z3,z7,z6]),(0,[z446,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z447,z5,z6])],[(0,[z1,z2,z3,z7,z5,z448,z6]),(0,[z1,z2,z3,z7,z5,z449,z6]),(0,[z1,z129,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z450]),(0,[z451,z1,z2,z3,z7,z5,z6])],[(0,[z1,z2,z113,z7,z106,z5,z6]),(0,[z386,z1,z2,z3,z7,z5,z6]),(1,[z1,z3,z7,z5,z336,z6]),(0,[z1,z2,z219,z3,z7,z5,z6])],[(0,[z1,z2,z3,z7,z5,z6,z452]),(0,[z1,z2,z453,z3,z7,z5,z6]),(0,[z1,z454,z2,z3,z7,z5,z6]),(0,[z1,z168,z2,z3,z7,z5,z6])]],
   [[(1,[z1,z2,z3,z455,z5,z6]),(0,[z1,z2,z456,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z457]),(0,[z458,z1,z2,z3,z7,z5,z6])],[(0,[z251,z1,z2,z3,z7,z5,z6]),(0,[z11,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z459,z3,z7,z5,z6])],[(0,[z1,z2,z148,z3,z51,z5,z6]),(0,[z1,z168,z105,z3,z7,z5,z6])],[(0,[z1,z2,z3,z252,z7,z5,z6]),(0,[z1,z134,z2,z3,z7,z5,z45]),(0,[z1,z2,z148,z3,z5,z6,z170]),(0,[z1,z2,z3,z7,z5,z6,z460])],[(0,[z461,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z462,z7,z5,z6]),(0,[z1,z2,z3,z7,z321,z5,z6]),(0,[z1,z44,z2,z3,z7,z5,z81]),(0,[z1,z2,z3,z7,z463,z5,z6]),(0,[z1,z2,z3,z7,z464,z5,z6])],[(0,[z275,z1,z2,z7,z75,z5,z6]),(0,[z1,z2,z120,z3,z7,z5,z6]),(0,[z2,z3,z7,z5,z6,z103,z14])],[(0,[z1,z2,z3,z7,z465,z5,z6]),(0,[z1,z238,z2,z3,z7,z5,z6]),(0,[z466,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z467,z5,z6]),(0,[z1,z174,z2,z3,z7,z63,z6])],[(0,[z107,z1,z3,z7,z5,z81,z6]),(0,[z1,z2,z3,z7,z5,z6,z468]),(0,[z36,z1,z2,z3,z7,z63,z6]),(0,[z1,z2,z3,z469,z7,z5,z6]),(0,[z1,z83,z3,z7,z8,z5,z6]),(0,[z1,z2,z37,z3,z7,z6,z14])]],
   [[(0,[z1,z2,z160,z3,z7,z5,z6]),(0,[z470,z1,z2,z3,z7,z5,z6]),(0,[z1,z226,z3,z7,z19,z5,z6]),(0,[z1,z2,z3,z61,z4,z5,z6]),(0,[z1,z2,z113,z3,z7,z75,z5])],[(0,[z1,z2,z471,z3,z7,z5,z6]),(1,[z1,z217,z3,z7,z5,z6]),(0,[z1,z3,z7,z51,z8,z5,z6]),(0,[z1,z472,z2,z3,z7,z5,z6])],[(0,[z473,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z474,z3,z7,z5,z6]),(0,[z162,z1,z2,z3,z7,z24,z6]),(0,[z1,z2,z475,z3,z7,z5,z6]),(0,[z1,z2,z476,z3,z7,z5,z6])],[(0,[z1,z2,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z477,z7,z5,z6]),(0,[z1,z52,z2,z3,z7,z5,z43]),(0,[z1,z2,z478,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z479])],[(1,[z1,z3,z7,z5,z271,z6]),(0,[z1,z142,z2,z7,z5,z6,z80])],[(0,[z1,z2,z3,z7,z5,z480,z6]),(0,[z1,z2,z3,z7,z165,z5,z6]),(0,[z1,z2,z481,z3,z7,z5,z6]),(1,[z1,z2,z317,z3,z5,z6]),(0,[z1,z482,z2,z3,z7,z5,z6])],[(0,[z162,z1,z2,z3,z7,z63,z6]),(0,[z1,z483,z2,z3,z7,z5,z6]),(1,[z1,z2,z3,z469,z5,z6]),(0,[z1,z2,z3,z7,z5,z484,z6]),(0,[z1,z2,z105,z3,z7,z5,z6]),(1,[z1,z121,z2,z7,z75,z5])],[(0,[z1,z2,z3,z31,z51,z5,z6]),(0,[z1,z485,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z486,z5,z6])]],
   [[(0,[z487,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z488,z3,z7,z5,z6]),(0,[z1,z2,z489,z3,z7,z5,z6]),(0,[z1,z66,z2,z95,z3,z5,z6]),(0,[z1,z142,z34,z2,z3,z7,z6]),(0,[z1,z98,z2,z116,z3,z7,z6]),(0,[z1,z490,z2,z3,z7,z5,z6])],[(0,[z1,z2,z3,z491,z7,z5,z6]),(0,[z1,z2,z492,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z338])],[],[(0,[z1,z2,z3,z7,z493,z5,z6]),(0,[z1,z2,z3,z494,z7,z5,z6]),(0,[z1,z2,z3,z7,z495,z5,z6])],[(0,[z1,z2,z496,z3,z7,z5,z6]),(0,[z1,z2,z95,z3,z61,z5,z6])],[(0,[z497,z1,z2,z3,z7,z5,z6]),(0,[z498,z1,z2,z3,z7,z5,z6]),(0,[z1,z226,z3,z7,z51,z5,z6]),(0,[z1,z2,z3,z7,z499,z5,z6])],[(1,[z18,z76,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z500,z5,z6]),(0,[z64,z1,z2,z3,z7,z112,z6]),(0,[z1,z226,z2,z7,z8,z5,z6])],[(0,[z1,z2,z3,z7,z501,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z502]),(0,[z1,z2,z3,z265,z7,z5,z6])]],
   [[(0,[z1,z503,z2,z3,z7,z5,z6]),(1,[z36,z2,z3,z7,z43,z6]),(0,[z1,z2,z3,z7,z504,z5,z6]),(0,[z1,z2,z505,z3,z7,z5,z6]),(0,[z1,z506,z2,z3,z7,z5,z6])],[(0,[z507,z1,z2,z3,z7,z5,z6])],[(0,[z251,z1,z142,z2,z7,z5,z6]),(0,[z1,z508,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z509,z5,z6]),(0,[z1,z2,z3,z7,z510,z5,z6])],[(0,[z1,z511,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z512,z6]),(0,[z513,z1,z2,z3,z7,z5,z6])],[(0,[z1,z514,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z515,z5,z6])],[(0,[z251,z1,z2,z113,z7,z5,z6]),(0,[z516,z1,z2,z3,z7,z5,z6]),(0,[z517,z1,z2,z3,z7,z5,z6])],[(1,[z1,z134,z3,z7,z5,z81]),(0,[z1,z2,z3,z7,z5,z6,z518]),(0,[z1,z2,z3,z7,z519,z5,z6])],[(0,[z18,z1,z44,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z520]),(0,[z1,z2,z3,z7,z521,z5,z6]),(0,[z1,z522,z2,z3,z7,z5,z6])]],
   [[(0,[z1,z2,z3,z7,z106,z5,z6])],[(0,[z1,z2,z3,z314,z7,z5,z6]),(0,[z1,z2,z523,z3,z7,z5,z6]),(0,[z64,z1,z174,z2,z3,z7,z5]),(0,[z1,z127,z3,z7,z8,z5,z6]),(0,[z1,z2,z3,z7,z524,z5,z6]),(0,[z1,z2,z3,z7,z166,z5,z6]),(0,[z1,z2,z525,z3,z7,z5,z6]),(0,[z1,z2,z3,z526,z7,z5,z6])],[(0,[z1,z129,z2,z95,z3,z5,z6]),(1,[z1,z34,z3,z7,z128,z6]),(0,[z1,z2,z3,z7,z5,z6,z527]),(1,[z1,z2,z3,z85,z5,z6])],[(0,[z11,z0,z2,z3,z7,z5,z6]),(1,[z11,z2,z3,z31,z5,z6]),(0,[z528,z1,z2,z3,z7,z5,z6]),(0,[z1,z134,z2,z317,z3,z5,z6]),(0,[z529,z1,z2,z3,z7,z5,z6])],[(0,[z1,z2,z530,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z531]),(0,[z1,z34,z3,z7,z51,z5,z6]),(0,[z1,z2,z532,z3,z7,z5,z6])],[(0,[z1,z2,z3,z47,z7,z5,z6]),(0,[z147,z1,z142,z2,z7,z5,z6]),(0,[z1,z533,z2,z3,z7,z5,z6]),(0,[z1,z174,z2,z3,z7,z5,z6])],[(0,[z36,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z262,z5,z6]),(0,[z1,z83,z2,z127,z7,z5,z6]),(0,[z1,z3,z7,z5,z81,z6,z45]),(1,[z1,z142,z2,z7,z6,z80]),(0,[z1,z2,z3,z7,z4,z5,z6])],[(0,[z1,z109,z2,z3,z51,z5,z6]),(0,[z1,z98,z2,z328,z7,z5,z6])]],
   [[(0,[z0,z1,z2,z3,z31,z5,z6]),(1,[z1,z226,z127,z7,z5,z6]),(0,[z1,z226,z34,z3,z7,z5,z6]),(0,[z1,z2,z534,z3,z7,z5,z6])],[(1,[z1,z2,z7,z92,z5,z6]),(0,[z147,z1,z129,z2,z3,z5,z6])],[(0,[z1,z2,z535,z3,z7,z5,z6]),(0,[z1,z2,z536,z3,z7,z5,z6]),(0,[z64,z1,z2,z3,z7,z5,z65]),(0,[z1,z2,z95,z148,z3,z5,z6]),(0,[z147,z1,z2,z46,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z537,z6])],[(0,[z1,z2,z3,z7,z538,z5,z6]),(0,[z275,z1,z2,z113,z7,z5,z6]),(0,[z1,z539,z2,z3,z7,z5,z6]),(0,[z147,z1,z2,z3,z96,z5,z6]),(0,[z1,z2,z540,z3,z7,z5,z6])],[(0,[z2,z3,z7,z24,z5,z43,z6]),(0,[z1,z134,z2,z7,z541,z5,z6]),(0,[z1,z2,z542,z3,z7,z5,z6]),(0,[z1,z100,z2,z3,z7,z96,z5])],[(0,[z543,z1,z2,z3,z7,z5,z6]),(0,[z162,z1,z2,z3,z7,z5,z6]),(0,[z1,z544,z2,z3,z7,z5,z6]),(0,[z545,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z546,z6]),(0,[z1,z2,z113,z3,z7,z5,z6]),(0,[z1,z2,z547,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z170])],[(0,[z1,z2,z3,z548,z7,z5,z6])],[(0,[z1,z2,z3,z7,z549,z5,z6]),(0,[z1,z121,z2,z3,z7,z5,z114]),(0,[z1,z2,z37,z3,z7,z63,z5])]],
   [[(0,[z1,z550,z2,z3,z7,z5,z6]),(0,[z1,z2,z551,z3,z7,z5,z6]),(0,[z1,z2,z552,z3,z7,z5,z6])],[(0,[z72,z2,z3,z7,z5,z125,z6]),(0,[z1,z3,z7,z51,z19,z5,z6]),(0,[z1,z2,z3,z7,z553,z5,z6]),(0,[z1,z554,z2,z3,z7,z5,z6])],[(0,[z1,z2,z3,z7,z555,z5,z6]),(1,[z1,z2,z50,z3,z7,z6]),(0,[z1,z556,z2,z3,z7,z5,z6])],[(0,[z1,z2,z3,z7,z557,z5,z6]),(0,[z1,z83,z2,z3,z469,z5,z6]),(1,[z1,z2,z7,z133,z5,z6]),(0,[z1,z2,z3,z7,z558,z5,z6]),(0,[z1,z2,z3,z7,z559,z5,z6]),(1,[z1,z2,z7,z365,z5,z6])],[(0,[z107,z1,z2,z3,z455,z5,z6]),(0,[z1,z2,z3,z7,z5,z560,z6]),(0,[z561,z1,z2,z3,z7,z5,z6])],[(0,[z1,z2,z3,z7,z562,z5,z6]),(0,[z1,z2,z563,z3,z7,z5,z6]),(0,[z1,z564,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z565,z5,z6]),(0,[z1,z2,z3,z7,z5,z566,z6])],[(0,[z567,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z127,z276,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z568]),(0,[z1,z2,z3,z569,z7,z5,z6]),(0,[z570,z1,z2,z3,z7,z5,z6])],[(0,[z1,z2,z3,z7,z5,z571,z6]),(0,[z1,z2,z3,z7,z5,z6,z572]),(0,[z1,z226,z2,z3,z7,z5,z6]),(0,[z1,z137,z2,z3,z7,z8,z6]),(0,[z1,z2,z3,z7,z5,z6,z573]),(0,[z1,z109,z2,z3,z96,z5,z6])]],
   [[(0,[z574,z1,z2,z3,z7,z5,z6]),(1,[z1,z67,z2,z3,z7,z6]),(0,[z1,z2,z575,z3,z7,z5,z6])],[(1,[z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z576,z6]),(0,[z11,z1,z2,z148,z3,z5,z6]),(0,[z33,z1,z2,z95,z3,z5,z6]),(0,[z1,z3,z7,z5,z336,z6,z14])],[(0,[z1,z577,z2,z3,z7,z5,z6]),(0,[z1,z2,z578,z3,z7,z5,z6]),(0,[z1,z34,z109,z2,z3,z7,z6]),(0,[z1,z2,z3,z7,z579,z5,z6]),(0,[z1,z2,z3,z7,z5,z580,z6]),(0,[z581,z1,z2,z3,z7,z5,z6]),(0,[z582,z1,z2,z3,z7,z5,z6])],[(0,[z1,z2,z3,z7,z5,z583,z6]),(0,[z1,z584,z2,z3,z7,z5,z6]),(0,[z1,z109,z2,z3,z7,z6,z338]),(0,[z1,z2,z585,z3,z7,z5,z6])],[(0,[z1,z121,z2,z7,z75,z5,z6]),(0,[z1,z2,z37,z3,z7,z5,z6])],[(0,[z1,z44,z2,z3,z7,z5,z45])],[(0,[z107,z1,z3,z7,z19,z5,z6]),(0,[z1,z2,z586,z3,z7,z5,z6]),(0,[z1,z34,z2,z3,z7,z128,z6]),(0,[z587,z1,z2,z3,z7,z5,z6]),(0,[z1,z142,z2,z105,z7,z5,z6]),(0,[z386,z2,z3,z7,z5,z6,z14])],[(0,[z107,z1,z2,z314,z7,z5,z6]),(0,[z1,z588,z2,z3,z7,z5,z6]),(1,[z1,z52,z2,z3,z7,z5]),(0,[z1,z109,z2,z3,z7,z4,z6]),(0,[z1,z2,z148,z3,z4,z5,z6]),(0,[z1,z2,z3,z7,z589,z5,z6])]],
   [[(0,[z1,z2,z3,z7,z24,z6,z14]),(0,[z1,z2,z3,z387,z5,z6,z65]),(0,[z1,z590,z2,z3,z7,z5,z6])],[(0,[z1,z2,z3,z7,z591,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z592]),(0,[z1,z2,z3,z593,z7,z5,z6])],[(0,[z107,z1,z40,z3,z7,z5,z6]),(0,[z1,z2,z7,z8,z61,z5,z6]),(0,[z1,z2,z3,z7,z5,z594,z6])],[(0,[z1,z2,z3,z7,z5,z595,z6]),(0,[z0,z1,z2,z3,z96,z5,z6]),(0,[z1,z2,z3,z596,z7,z5,z6]),(1,[z1,z375,z2,z3,z5,z6]),(0,[z1,z2,z3,z7,z387,z5,z6]),(0,[z597,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z598,z7,z5,z6]),(0,[z1,z2,z3,z7,z599,z5,z6]),(0,[z1,z600,z2,z3,z7,z5,z6]),(0,[z1,z2,z105,z3,z486,z5,z6])],[(0,[z1,z2,z3,z7,z601,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z602]),(0,[z603,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z12,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z604])],[(0,[z1,z98,z2,z105,z3,z7,z6]),(0,[z1,z2,z605,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z606,z5,z6]),(0,[z1,z2,z3,z7,z75,z5,z6]),(0,[z1,z2,z3,z7,z607,z5,z6]),(0,[z1,z2,z116,z3,z4,z5,z6])],[(0,[z1,z2,z608,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z6]),(0,[z1,z217,z3,z7,z5,z6,z65]),(0,[z1,z2,z609,z3,z7,z5,z6]),(0,[z1,z34,z2,z3,z7,z5,z6]),(1,[z1,z2,z3,z189,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z610])],[(0,[z1,z611,z2,z3,z7,z5,z6]),(0,[z612,z1,z2,z3,z7,z5,z6]),(1,[z1,z2,z254,z3,z5,z6]),(0,[z1,z2,z3,z7,z63,z6,z14])]],
   [[],[(0,[z1,z2,z3,z455,z7,z5,z6]),(0,[z1,z613,z2,z3,z7,z5,z6]),(0,[z614,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z615]),(0,[z1,z2,z3,z7,z365,z5,z6])],[(0,[z64,z2,z3,z7,z24,z5,z6]),(0,[z1,z616,z2,z3,z7,z5,z6]),(0,[z1,z2,z617,z3,z7,z5,z6]),(0,[z1,z100,z2,z148,z3,z5,z6])],[(0,[z1,z2,z3,z7,z618,z5,z6]),(0,[z1,z619,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z51,z4,z5,z6]),(0,[z1,z2,z3,z7,z620,z5,z6]),(0,[z1,z2,z3,z7,z621,z5,z6])],[],[(0,[z1,z2,z3,z7,z5,z622,z6]),(0,[z623,z1,z2,z3,z7,z5,z6]),(0,[z72,z1,z2,z3,z7,z5,z125]),(0,[z1,z2,z3,z7,z5,z6,z624]),(0,[z1,z2,z3,z625,z7,z5,z6])],[(0,[z626,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z627,z6]),(0,[z1,z95,z3,z7,z51,z5,z6])],[(0,[z1,z2,z628,z3,z7,z5,z6]),(0,[z1,z2,z113,z7,z8,z5,z6]),(0,[z1,z134,z2,z3,z7,z5,z6]),(0,[z1,z109,z2,z3,z5,z6,z338])]],
   [[(0,[z1,z2,z3,z7,z629,z5,z6]),(0,[z1,z2,z3,z630,z7,z5,z6]),(0,[z1,z2,z631,z3,z7,z5,z6]),(0,[z1,z2,z632,z3,z7,z5,z6]),(0,[z1,z2,z633,z3,z7,z5,z6]),(0,[z1,z634,z2,z3,z7,z5,z6])],[(0,[z635,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z636,z6]),(0,[z1,z2,z3,z7,z5,z637,z6])],[(0,[z275,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z638]),(0,[z36,z2,z3,z7,z5,z43,z6]),(0,[z1,z2,z639,z3,z7,z5,z6]),(1,[z1,z98,z3,z7,z19,z6]),(0,[z1,z640,z2,z3,z7,z5,z6])],[(0,[z641,z1,z2,z3,z7,z5,z6]),(0,[z642,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z255,z3,z7,z5,z6])],[(0,[z251,z2,z3,z252,z7,z5,z6]),(0,[z1,z2,z643,z3,z7,z5,z6]),(0,[z1,z2,z3,z644,z7,z5,z6])],[(0,[z645,z1,z2,z3,z7,z5,z6]),(0,[z1,z646,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z647,z7,z5,z6]),(0,[z1,z174,z2,z3,z7,z5,z14]),(0,[z1,z648,z2,z3,z7,z5,z6])],[(0,[z649,z1,z2,z3,z7,z5,z6]),(0,[z0,z1,z109,z2,z3,z5,z6]),(0,[z1,z66,z2,z7,z133,z5,z6]),(0,[z33,z1,z3,z7,z19,z5,z6]),(0,[z1,z2,z3,z650,z7,z5,z6]),(0,[z1,z2,z3,z7,z651,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z338])],[(0,[z652,z1,z2,z3,z7,z5,z6]),(0,[z0,z1,z2,z3,z165,z5,z6]),(0,[z1,z653,z2,z3,z7,z5,z6]),(1,[z1,z2,z7,z654,z5,z6]),(0,[z1,z2,z3,z7,z655,z5,z6]),(0,[z656,z1,z2,z3,z7,z5,z6])]],
   [[(0,[z1,z657,z2,z3,z7,z5,z6]),(0,[z1,z658,z2,z3,z7,z5,z6]),(0,[z1,z2,z659,z3,z7,z5,z6])],[(1,[z1,z2,z7,z541,z5,z6]),(0,[z660,z1,z2,z3,z7,z5,z6]),(1,[z1,z358,z3,z7,z5,z6])],[(0,[z107,z2,z40,z3,z7,z5,z6]),(0,[z1,z661,z2,z3,z7,z5,z6]),(0,[z1,z44,z3,z7,z19,z5,z6]),(0,[z1,z2,z3,z7,z662,z5,z6]),(0,[z1,z663,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z664])],[(0,[z1,z2,z665,z3,z7,z5,z6])],[(0,[z1,z66,z2,z3,z7,z5,z6])],[(0,[z1,z238,z3,z7,z5,z43,z6]),(0,[z1,z2,z7,z654,z5,z6,z65]),(0,[z666,z1,z2,z3,z7,z5,z6]),(1,[z1,z100,z2,z3,z96,z5])],[(0,[z1,z2,z667,z3,z7,z5,z6]),(0,[z1,z668,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z669,z6]),(1,[z1,z115,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z13,z5,z6])],[(0,[z1,z2,z3,z670,z7,z5,z6]),(0,[z1,z2,z671,z3,z7,z5,z6]),(1,[z1,z2,z116,z3,z4,z6])]],
   [[(0,[z672,z1,z2,z3,z7,z5,z6]),(1,[z1,z2,z160,z7,z5,z6]),(0,[z1,z673,z2,z3,z7,z5,z6]),(1,[z0,z2,z3,z165,z5,z6]),(1,[z1,z2,z158,z3,z5,z6]),(0,[z1,z674,z2,z3,z7,z5,z6])],[(0,[z1,z2,z3,z7,z675,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z676]),(0,[z1,z2,z3,z7,z677,z5,z6]),(0,[z1,z142,z2,z127,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z678,z6]),(1,[z147,z1,z129,z2,z5,z6]),(0,[z1,z2,z3,z7,z5,z679,z6])],[(0,[z1,z680,z2,z3,z7,z5,z6]),(0,[z681,z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z682,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z43,z6]),(0,[z1,z2,z3,z683,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z684,z6]),(0,[z685,z1,z2,z3,z7,z5,z6])],[(1,[z1,z2,z3,z78,z5,z6]),(0,[z1,z2,z686,z3,z7,z5,z6]),(0,[z2,z3,z7,z24,z5,z125,z6]),(0,[z1,z2,z3,z7,z5,z82,z6]),(1,[z1,z2,z3,z321,z5,z6]),(0,[z1,z2,z95,z3,z7,z5,z6]),(0,[z1,z98,z3,z7,z19,z5,z6]),(0,[z687,z1,z2,z3,z7,z5,z6])],[(0,[z1,z2,z3,z7,z5,z688,z6]),(0,[z1,z129,z2,z7,z75,z5,z6]),(0,[z1,z121,z2,z3,z7,z75,z5])],[(0,[z689,z1,z2,z3,z7,z5,z6])],[(0,[z1,z2,z7,z92,z5,z43,z6]),(1,[z1,z2,z120,z7,z5,z6]),(0,[z1,z2,z3,z7,z690,z5,z6]),(0,[z691,z1,z2,z3,z7,z5,z6]),(0,[z1,z692,z2,z3,z7,z5,z6])],[(0,[z1,z2,z95,z3,z31,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z693])]],
   [[(0,[z1,z2,z252,z7,z8,z5,z6]),(0,[z1,z2,z3,z7,z5,z694,z6]),(0,[z1,z375,z2,z3,z5,z43,z6]),(0,[z1,z2,z55,z3,z7,z8,z6]),(0,[z1,z695,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z696,z6])],[(0,[z1,z2,z697,z3,z7,z5,z6])],[(0,[z1,z698,z2,z3,z7,z5,z6]),(1,[z64,z2,z3,z7,z5,z65]),(1,[z1,z2,z198,z3,z7,z6]),(0,[z1,z34,z2,z3,z7,z19,z6]),(0,[z1,z100,z2,z3,z7,z5,z170])],[(0,[z275,z1,z142,z2,z7,z5,z6]),(0,[z1,z699,z2,z3,z7,z5,z6])],[(0,[z1,z2,z700,z3,z7,z5,z6]),(0,[z1,z2,z127,z7,z75,z5,z6]),(0,[z1,z2,z701,z3,z7,z5,z6]),(0,[z1,z358,z2,z3,z7,z5,z6])],[(0,[z107,z1,z2,z3,z7,z5,z6]),(0,[z1,z702,z2,z3,z7,z5,z6]),(0,[z1,z2,z127,z252,z7,z5,z6]),(0,[z1,z2,z3,z7,z654,z5,z6]),(0,[z1,z2,z3,z51,z61,z5,z6]),(0,[z1,z2,z3,z7,z5,z6,z703]),(0,[z1,z2,z3,z7,z704,z5,z6])],[(0,[z1,z129,z2,z3,z7,z5,z6]),(1,[z1,z2,z3,z486,z5,z6]),(0,[z1,z2,z7,z75,z5,z6,z114])],[(0,[z1,z2,z3,z7,z43,z6,z14]),(0,[z1,z2,z3,z7,z705,z5,z6]),(0,[z1,z2,z3,z7,z541,z5,z6]),(0,[z1,z2,z35,z3,z7,z5,z6]),(0,[z1,z706,z2,z3,z7,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z1,z34,z3,z7,z480,z6])],[(0,[z1,z707,z7,z8,z5,z6]),(0,[z1,z708,z3,z7,z5,z6]),(0,[z1,z98,z3,z7,z709,z6]),(0,[z1,z2,z113,z7,z710,z5]),(0,[z1,z2,z3,z7,z63,z14])],[(0,[z1,z2,z254,z654,z5,z6]),(0,[z1,z2,z46,z61,z5,z6])],[(0,[z1,z2,z314,z455,z5,z6]),(0,[z1,z2,z711,z7,z5,z6]),(0,[z1,z2,z3,z712,z5,z6]),(0,[z1,z2,z46,z135,z5,z6])],[(0,[z1,z2,z3,z713,z5,z6]),(0,[z1,z2,z714,z7,z5,z6])],[(0,[z1,z2,z715,z7,z5,z6]),(0,[z1,z2,z3,z716,z5,z6])],[(0,[z2,z3,z7,z5,z6,z717]),(0,[z1,z2,z113,z158,z5,z114]),(0,[z1,z2,z247,z365,z5,z6])],[(0,[z1,z3,z7,z718,z82,z6]),(0,[z1,z34,z109,z3,z51,z6])]],
   [[(0,[z1,z7,z32,z92,z5,z6]),(0,[z1,z719,z3,z7,z5,z6])],[(0,[z1,z720,z3,z7,z5,z6]),(1,[z2,z3,z721,z5,z6]),(0,[z1,z3,z7,z5,z722,z6]),(0,[z1,z605,z7,z8,z5,z6]),(0,[z1,z2,z3,z723,z5,z6])],[(0,[z1,z2,z7,z106,z571,z6]),(0,[z1,z3,z47,z7,z5,z6]),(0,[z1,z2,z3,z724,z5,z6]),(0,[z1,z2,z725,z7,z5,z6])],[(0,[z1,z2,z726,z3,z5,z6])],[(0,[z1,z2,z727,z7,z5,z6]),(0,[z1,z2,z7,z262,z92,z5]),(0,[z1,z3,z7,z131,z271,z6]),(0,[z33,z1,z586,z3,z5,z6]),(0,[z1,z2,z3,z7,z709,z6]),(0,[z728,z1,z3,z7,z5,z6])],[(0,[z1,z2,z729,z7,z5,z6]),(0,[z11,z2,z3,z721,z5,z6]),(0,[z1,z83,z55,z7,z8,z6]),(1,[z1,z51,z133,z5,z6]),(0,[z1,z2,z3,z730,z5,z6]),(0,[z1,z109,z2,z3,z167,z6])],[(0,[z1,z731,z2,z55,z3,z6]),(0,[z1,z2,z3,z732,z5,z6])],[(0,[z107,z418,z3,z7,z5,z6]),(0,[z386,z2,z3,z7,z43,z6]),(0,[z64,z2,z198,z3,z7,z65]),(0,[z1,z2,z3,z733,z5,z6])]],
   [[(0,[z1,z2,z3,z734,z5,z6]),(0,[z386,z2,z3,z7,z82,z6]),(0,[z1,z34,z3,z157,z7,z6])],[(0,[z1,z2,z7,z735,z5,z6]),(0,[z1,z736,z3,z7,z5,z6]),(0,[z1,z2,z7,z710,z5,z6]),(0,[z1,z2,z3,z4,z6,z737])],[(0,[z1,z3,z7,z5,z738,z6]),(0,[z1,z238,z3,z7,z262,z5]),(0,[z1,z217,z3,z7,z131,z6])],[(0,[z1,z2,z3,z7,z739,z6]),(0,[z1,z2,z3,z740,z5,z6]),(0,[z1,z2,z7,z741,z5,z6]),(0,[z1,z254,z3,z5,z271,z6])],[(0,[z1,z2,z3,z7,z5,z742]),(0,[z251,z348,z2,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z743]),(0,[z1,z115,z57,z7,z5,z6]),(0,[z1,z100,z2,z3,z96,z5])],[(0,[z1,z375,z3,z32,z5,z6])],[(0,[z1,z3,z7,z19,z595,z6]),(0,[z1,z2,z3,z744,z5,z6]),(0,[z1,z2,z745,z3,z5,z6]),(0,[z1,z2,z3,z7,z746,z6]),(0,[z1,z2,z116,z3,z4,z6])],[(0,[z1,z2,z160,z7,z5,z6]),(0,[z0,z2,z3,z165,z5,z6]),(0,[z1,z2,z7,z747,z5,z6]),(0,[z1,z3,z748,z7,z5,z6]),(0,[z1,z2,z158,z3,z5,z6]),(0,[z1,z749,z2,z3,z5,z6]),(0,[z1,z2,z148,z255,z5,z170])]],
   [[(0,[z1,z52,z2,z3,z78,z5]),(0,[z1,z2,z7,z75,z5,z48]),(0,[z1,z142,z157,z7,z5,z6]),(0,[z1,z2,z3,z750,z5,z6]),(0,[z1,z28,z3,z157,z5,z6]),(1,[z1,z2,z7,z710,z5])],[(0,[z1,z2,z3,z751,z5,z6]),(0,[z1,z752,z3,z7,z5,z6]),(0,[z1,z753,z3,z7,z5,z6]),(0,[z1,z754,z3,z7,z5,z6]),(0,[z1,z2,z3,z5,z755,z170])],[(0,[z1,z2,z3,z7,z756,z6]),(0,[z1,z3,z7,z757,z5,z6]),(0,[z1,z2,z3,z321,z5,z6]),(0,[z1,z758,z3,z47,z7,z6]),(0,[z1,z2,z3,z4,z123,z6]),(0,[z1,z2,z3,z759,z5,z6])],[(0,[z0,z2,z3,z721,z5,z6]),(1,[z36,z2,z3,z7,z262])],[(0,[z1,z2,z160,z86,z5,z6]),(0,[z107,z40,z3,z455,z5,z6]),(0,[z1,z109,z2,z3,z394,z6]),(0,[z1,z2,z760,z7,z5,z6]),(0,[z33,z1,z417,z3,z5,z6]),(0,[z1,z249,z34,z2,z7,z6]),(0,[z1,z134,z3,z166,z5,z81]),(0,[z1,z2,z7,z75,z5,z62]),(0,[z1,z2,z761,z3,z5,z6])],[(0,[z1,z2,z3,z762,z5,z6]),(0,[z1,z2,z7,z654,z131,z6]),(0,[z1,z2,z120,z7,z5,z6]),(0,[z1,z2,z763,z7,z5,z6]),(0,[z1,z2,z219,z7,z5,z6]),(0,[z386,z3,z7,z5,z336,z6])],[(0,[z1,z314,z7,z19,z5,z6]),(0,[z1,z2,z3,z764,z5,z6])],[(0,[z1,z201,z7,z8,z5,z6]),(0,[z1,z2,z3,z7,z5,z765]),(0,[z1,z2,z7,z63,z365,z14])]],
   [[(0,[z1,z2,z766,z3,z7,z6]),(0,[z1,z2,z7,z767,z5,z6]),(0,[z1,z2,z768,z7,z5,z6]),(0,[z1,z2,z148,z3,z5,z234]),(0,[z1,z44,z3,z7,z5,z45])],[(0,[z1,z2,z769,z7,z5,z6]),(0,[z36,z2,z3,z7,z407,z6]),(0,[z1,z2,z198,z3,z7,z6]),(0,[z1,z770,z2,z7,z5,z6]),(0,[z1,z219,z7,z5,z336,z6])],[(0,[z1,z2,z3,z771,z5,z6]),(0,[z1,z2,z3,z772,z5,z6]),(0,[z1,z773,z3,z7,z5,z6]),(0,[z1,z2,z50,z774,z7,z6])],[(0,[z1,z749,z2,z46,z5,z6])],[(0,[z2,z3,z7,z5,z6,z743]),(0,[z1,z2,z654,z387,z5,z6]),(0,[z1,z2,z775,z3,z7,z6])],[(0,[z1,z2,z3,z486,z5,z6]),(0,[z1,z2,z7,z5,z6,z776]),(0,[z1,z2,z7,z777,z5,z6]),(0,[z1,z2,z7,z778,z5,z6])],[(0,[z1,z539,z127,z7,z5,z6]),(0,[z1,z2,z3,z779,z5,z6]),(0,[z1,z142,z2,z55,z7,z6]),(0,[z1,z199,z2,z7,z75,z5]),(0,[z1,z2,z3,z780,z5,z6]),(0,[z147,z1,z2,z38,z5,z6])],[(0,[z107,z40,z314,z7,z5,z6]),(0,[z1,z2,z3,z781,z5,z6]),(0,[z1,z168,z28,z3,z5,z6]),(0,[z1,z2,z3,z247,z5,z6])]],
   [[(0,[z36,z42,z2,z7,z43,z6]),(0,[z1,z544,z3,z51,z5,z6])],[(0,[z1,z97,z3,z51,z5,z6]),(0,[z1,z2,z3,z7,z262,z82]),(0,[z1,z782,z2,z3,z82,z6]),(0,[z1,z217,z3,z387,z5,z6]),(0,[z1,z34,z55,z3,z7,z6]),(0,[z1,z306,z127,z7,z5,z6]),(0,[z1,z3,z12,z7,z5,z6]),(0,[z1,z2,z148,z3,z5,z266])],[(0,[z1,z783,z2,z3,z7,z5]),(0,[z36,z1,z2,z3,z7,z262]),(0,[z1,z2,z7,z784,z5,z6]),(0,[z1,z785,z3,z7,z5,z6])],[(0,[z1,z2,z3,z786,z5,z6]),(0,[z1,z2,z105,z7,z6,z776]),(0,[z1,z249,z12,z7,z5,z6])],[(0,[z1,z2,z787,z7,z5,z6]),(0,[z1,z52,z3,z7,z32,z5]),(0,[z1,z3,z7,z5,z788,z6]),(0,[z1,z2,z789,z7,z5,z6]),(0,[z64,z2,z3,z7,z112,z65]),(0,[z1,z2,z3,z265,z5,z6]),(0,[z1,z28,z2,z3,z5,z6])],[(0,[z1,z2,z790,z7,z5,z6]),(0,[z1,z2,z3,z791,z5,z6]),(0,[z1,z2,z35,z7,z5,z6]),(0,[z1,z2,z792,z7,z5,z6]),(0,[z1,z3,z7,z5,z81,z213]),(0,[z1,z2,z793,z7,z5,z6])],[(0,[z1,z328,z7,z19,z5,z6]),(0,[z1,z794,z2,z7,z5,z6])],[(0,[z64,z2,z254,z3,z5,z65]),(0,[z1,z2,z254,z126,z5,z6]),(0,[z1,z2,z442,z61,z5,z6])]],
   [[(0,[z64,z2,z3,z7,z5,z261]),(0,[z1,z42,z2,z78,z5,z6]),(0,[z1,z7,z321,z8,z5,z6]),(0,[z1,z2,z7,z6,z776,z80]),(0,[z1,z2,z148,z255,z5,z6])],[(0,[z1,z2,z795,z3,z5,z6]),(0,[z1,z2,z796,z3,z5,z6]),(0,[z1,z2,z7,z797,z5,z6]),(0,[z2,z3,z7,z5,z6,z798])],[(0,[z1,z2,z799,z7,z5,z6]),(0,[z2,z769,z252,z7,z5,z6]),(0,[z1,z2,z37,z3,z7,z431]),(0,[z1,z2,z57,z7,z5,z6]),(0,[z1,z2,z3,z5,z755,z6])],[(0,[z1,z3,z7,z5,z81,z410]),(0,[z1,z2,z7,z800,z5,z6]),(0,[z72,z1,z2,z3,z7,z131]),(0,[z1,z34,z328,z7,z5,z6])],[(0,[z1,z2,z801,z7,z5,z6]),(0,[z1,z802,z3,z7,z5,z6])],[(0,[z251,z2,z252,z7,z5,z6]),(0,[z386,z2,z3,z7,z24,z6]),(0,[z1,z2,z3,z803,z5,z6]),(0,[z1,z804,z2,z7,z5,z6])],[(0,[z1,z2,z805,z7,z5,z6]),(0,[z1,z47,z7,z61,z5,z6])],[(0,[z1,z806,z2,z3,z7,z6]),(0,[z1,z2,z3,z7,z807,z5]),(0,[z1,z427,z3,z51,z5,z6]),(0,[z1,z2,z3,z166,z5,z6]),(0,[z1,z2,z116,z3,z189,z6])]],
   [[(0,[z1,z2,z55,z3,z7,z6]),(0,[z1,z2,z486,z106,z5,z6])],[(0,[z1,z2,z3,z808,z5,z6]),(0,[z1,z2,z3,z809,z5,z6]),(0,[z1,z749,z2,z61,z5,z6]),(0,[z1,z810,z3,z7,z5,z6]),(0,[z386,z2,z3,z7,z63,z6])],[(0,[z1,z2,z3,z7,z811,z6]),(0,[z36,z3,z7,z32,z43,z6]),(0,[z1,z2,z3,z812,z5,z6])],[(0,[z1,z813,z2,z7,z5,z6])],[(0,[z1,z2,z3,z814,z5,z6]),(0,[z1,z3,z189,z19,z5,z6]),(0,[z1,z2,z105,z7,z106,z6]),(0,[z1,z157,z7,z106,z5,z6])],[(0,[z1,z2,z7,z815,z5,z6]),(0,[z147,z1,z2,z526,z5,z6]),(0,[z1,z358,z219,z7,z5,z6])],[(0,[z242,z2,z3,z165,z5,z6]),(0,[z1,z816,z3,z7,z5,z6]),(0,[z1,z817,z3,z7,z5,z6]),(0,[z1,z600,z127,z7,z5,z6]),(0,[z1,z320,z95,z3,z5,z6]),(0,[z1,z142,z2,z486,z5,z6])],[(0,[z1,z2,z7,z818,z5,z6])]],
   [[(0,[z1,z2,z819,z7,z5,z6]),(0,[z1,z2,z3,z820,z5,z6]),(0,[z1,z821,z3,z7,z5,z6])],[(0,[z1,z2,z3,z7,z822,z6]),(0,[z1,z226,z3,z321,z5,z6]),(0,[z1,z129,z2,z16,z5,z6])],[(0,[z1,z2,z823,z7,z5,z6]),(0,[z1,z2,z3,z7,z131,z6]),(0,[z1,z2,z707,z7,z5,z6]),(0,[z1,z2,z328,z7,z5,z6]),(0,[z1,z7,z51,z133,z5,z6])],[(0,[z1,z2,z3,z96,z5,z572]),(0,[z1,z2,z3,z824,z5,z6]),(0,[z1,z2,z7,z825,z5,z6]),(0,[z1,z2,z3,z96,z5,z573])],[(0,[z1,z2,z3,z7,z826,z6]),(0,[z1,z2,z7,z827,z5,z6]),(0,[z1,z2,z154,z61,z5,z6]),(0,[z3,z7,z5,z336,z6,z103])],[(0,[z1,z2,z828,z7,z5,z6]),(0,[z1,z2,z3,z7,z829,z6]),(0,[z1,z226,z665,z7,z5,z6]),(0,[z1,z98,z3,z265,z19,z6]),(0,[z1,z749,z2,z7,z5,z6]),(0,[z1,z109,z2,z3,z6,z338]),(0,[z2,z3,z7,z63,z103,z14])],[(0,[z830,z1,z2,z3,z5,z6]),(0,[z36,z238,z3,z7,z43,z6]),(0,[z1,z66,z3,z51,z5,z6]),(0,[z1,z2,z3,z831,z5,z6])],[(0,[z1,z2,z3,z7,z832,z6]),(0,[z1,z2,z3,z833,z5,z6]),(0,[z1,z2,z145,z7,z5,z6]),(0,[z1,z2,z834,z3,z7,z6]),(0,[z1,z3,z7,z709,z128,z6]),(0,[z1,z835,z3,z7,z5,z6]),(0,[z1,z109,z2,z3,z6,z335]),(0,[z1,z2,z836,z7,z5,z6]),(0,[z1,z358,z3,z247,z5,z6])]],
   [[(0,[z837,z40,z3,z7,z5,z6]),(0,[z1,z238,z52,z3,z7,z5]),(0,[z1,z2,z7,z838,z5,z6])],[(0,[z1,z42,z2,z7,z5,z6]),(0,[z33,z1,z95,z3,z5,z6])],[(0,[z1,z839,z2,z3,z5,z6])],[(0,[z1,z83,z7,z8,z5,z6]),(0,[z840,z2,z3,z7,z5,z6]),(0,[z1,z142,z2,z7,z406,z6]),(0,[z386,z2,z3,z7,z63,z5])],[(0,[z1,z2,z7,z75,z5,z225])],[(0,[z1,z2,z3,z7,z841,z6]),(0,[z1,z2,z3,z842,z5,z6]),(1,[z1,z3,z7,z709,z6])],[(0,[z1,z2,z3,z843,z5,z6]),(0,[z1,z238,z3,z78,z5,z6]),(0,[z1,z168,z3,z7,z5,z6])],[(0,[z1,z2,z844,z7,z5,z6]),(0,[z1,z3,z7,z718,z5,z6]),(0,[z79,z1,z7,z8,z5,z6]),(0,[z1,z201,z3,z51,z5,z6]),(0,[z1,z3,z7,z709,z5,z6]),(0,[z1,z2,z328,z189,z5,z6]),(0,[z1,z2,z7,z173,z5,z6]),(0,[z1,z3,z845,z7,z5,z6])]],
   [[(0,[z1,z2,z846,z7,z5,z6]),(0,[z1,z42,z238,z7,z5,z6]),(0,[z1,z2,z254,z3,z131,z6]),(0,[z1,z98,z249,z2,z7,z6]),(0,[z1,z249,z2,z116,z4,z6])],[(0,[z1,z358,z3,z13,z5,z6])],[(0,[z1,z2,z3,z7,z5,z847]),(0,[z1,z2,z198,z126,z7,z6]),(0,[z1,z2,z598,z61,z5,z6]),(0,[z1,z848,z2,z3,z7,z6]),(0,[z1,z2,z849,z7,z5,z6]),(0,[z386,z2,z7,z365,z5,z6])],[(0,[z1,z2,z198,z254,z3,z6]),(0,[z1,z3,z51,z133,z5,z6]),(0,[z1,z708,z3,z51,z5,z6]),(0,[z1,z2,z166,z541,z5,z6])],[(0,[z1,z217,z126,z7,z5,z6]),(0,[z1,z2,z145,z189,z5,z6]),(0,[z1,z2,z850,z7,z5,z6])],[(0,[z1,z2,z3,z7,z851,z6]),(0,[z1,z2,z852,z3,z7,z6]),(0,[z1,z164,z2,z61,z5,z6])],[(0,[z1,z853,z2,z7,z5,z6]),(0,[z1,z67,z3,z7,z8,z6]),(0,[z1,z2,z3,z7,z854,z6]),(0,[z1,z3,z683,z51,z5,z6]),(0,[z1,z2,z46,z110,z5,z6]),(0,[z1,z2,z3,z96,z5,z139])],[(0,[z1,z238,z7,z92,z5,z6])]],
   [[(0,[z386,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z262,z5]),(0,[z1,z2,z113,z85,z5,z114])],[(0,[z1,z855,z2,z3,z7,z5]),(0,[z1,z856,z3,z7,z5,z6]),(0,[z1,z2,z3,z387,z5,z6]),(0,[z1,z137,z2,z7,z61,z6])],[(0,[z1,z2,z857,z3,z7,z5]),(0,[z1,z3,z858,z7,z5,z6]),(0,[z36,z52,z2,z3,z7,z43]),(0,[z1,z859,z2,z7,z82,z6]),(0,[z1,z2,z860,z3,z7,z6]),(0,[z1,z3,z7,z5,z6,z765])],[(0,[z1,z3,z7,z32,z5,z6]),(0,[z1,z3,z387,z5,z271,z6]),(0,[z1,z98,z328,z7,z19,z6])],[(0,[z1,z2,z3,z7,z861,z6]),(0,[z1,z862,z3,z7,z5,z6]),(0,[z1,z3,z863,z7,z5,z6]),(0,[z1,z116,z3,z12,z4,z6])],[(0,[z1,z2,z864,z7,z5,z6])],[(0,[z461,z1,z95,z3,z5,z6]),(0,[z1,z2,z865,z3,z5,z6])],[(0,[z18,z837,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z866]),(0,[z64,z613,z2,z3,z7,z5])]],
   [[(0,[z1,z2,z867,z7,z5,z6]),(0,[z1,z98,z145,z7,z19,z6]),(1,[z1,z3,z7,z5,z765]),(0,[z1,z2,z113,z158,z5,z6]),(0,[z1,z2,z3,z6,z737,z338]),(0,[z1,z2,z868,z7,z5,z6])],[(0,[z1,z67,z2,z148,z3,z6]),(0,[z1,z695,z95,z3,z5,z6])],[(0,[z1,z869,z3,z7,z5,z6]),(0,[z1,z375,z2,z3,z262,z5]),(0,[z1,z870,z2,z3,z5,z6])],[(0,[z1,z2,z3,z7,z5,z871]),(0,[z1,z2,z872,z7,z5,z6]),(0,[z1,z74,z3,z7,z5,z6]),(0,[z1,z2,z7,z873,z5,z6])],[],[(0,[z1,z2,z3,z874,z5,z6]),(0,[z1,z2,z3,z7,z82,z6])],[(0,[z33,z1,z137,z3,z7,z6]),(0,[z1,z67,z2,z3,z61,z6]),(0,[z1,z134,z317,z3,z5,z81]),(0,[z1,z875,z3,z7,z5,z6])],[(0,[z1,z238,z3,z7,z5,z6]),(0,[z285,z2,z276,z7,z5,z6]),(0,[z1,z2,z876,z7,z5,z6]),(0,[z1,z2,z877,z3,z5,z6]),(0,[z1,z878,z2,z3,z7,z6])]],
   [[(0,[z107,z353,z3,z7,z5,z6]),(0,[z1,z879,z3,z7,z5,z6]),(0,[z2,z3,z7,z5,z743,z65]),(0,[z1,z2,z113,z7,z5,z193]),(0,[z1,z3,z880,z7,z5,z6])],[(0,[z36,z2,z3,z7,z822,z6]),(0,[z1,z881,z3,z7,z5,z6]),(0,[z1,z226,z707,z7,z5,z6])],[(0,[z1,z2,z3,z721,z5,z6]),(0,[z1,z2,z882,z7,z5,z6]),(0,[z1,z2,z3,z883,z5,z6]),(0,[z1,z2,z3,z884,z7,z63])],[(0,[z1,z770,z2,z50,z7,z6]),(0,[z1,z249,z2,z7,z5,z6])],[(0,[z1,z2,z885,z7,z5,z6]),(0,[z1,z886,z3,z7,z5,z6]),(0,[z1,z3,z47,z96,z5,z6]),(0,[z1,z2,z255,z7,z5,z6])],[(0,[z1,z2,z3,z887,z5,z6]),(0,[z1,z2,z7,z888,z5,z6]),(0,[z1,z2,z889,z3,z7,z5]),(0,[z1,z3,z7,z5,z890,z6])],[(0,[z1,z2,z3,z891,z5,z6]),(0,[z1,z2,z3,z7,z892,z6]),(0,[z33,z1,z708,z3,z5,z6])],[(0,[z1,z226,z609,z7,z5,z6]),(0,[z1,z98,z28,z2,z3,z6])]],
   [[(0,[z1,z34,z314,z7,z5,z6]),(0,[z1,z893,z3,z7,z5,z6]),(0,[z1,z2,z894,z7,z5,z6]),(0,[z895,z2,z3,z7,z5,z6])],[(0,[z162,z1,z2,z3,z7,z262]),(0,[z1,z782,z2,z3,z5,z6]),(0,[z1,z2,z3,z7,z63,z82]),(0,[z1,z137,z2,z3,z7,z6]),(0,[z1,z109,z2,z50,z3,z6]),(0,[z1,z2,z105,z486,z106,z6]),(0,[z1,z2,z219,z7,z63,z14])],[(0,[z64,z2,z126,z7,z5,z65]),(0,[z1,z3,z7,z5,z336,z6]),(0,[z1,z3,z7,z5,z896,z6]),(0,[z1,z2,z3,z897,z5,z6])],[(0,[z275,z2,z276,z7,z5,z6]),(0,[z64,z2,z3,z7,z131,z65]),(0,[z1,z66,z120,z51,z5,z6])],[(0,[z1,z2,z3,z455,z5,z6]),(0,[z18,z3,z7,z5,z484,z6]),(0,[z1,z2,z35,z166,z5,z6]),(0,[z1,z2,z3,z13,z5,z6])],[(0,[z1,z2,z898,z3,z5,z6]),(0,[z1,z74,z46,z61,z5,z6]),(0,[z147,z1,z2,z5,z6,z460])],[(0,[z11,z2,z3,z280,z5,z6]),(0,[z1,z2,z3,z899,z5,z6]),(0,[z1,z900,z3,z7,z5,z6])],[(0,[z76,z837,z3,z7,z5,z6]),(0,[z1,z2,z321,z8,z5,z6]),(0,[z1,z2,z47,z61,z5,z6]),(0,[z1,z2,z7,z901,z5,z6])]],
   [[(0,[z1,z2,z902,z3,z5,z6]),(0,[z1,z7,z654,z5,z271,z6]),(0,[z1,z83,z469,z8,z5,z6]),(0,[z1,z3,z157,z7,z5,z6]),(0,[z386,z358,z3,z7,z5,z6])],[(1,[z1,z2,z3,z5,z755])],[(0,[z1,z2,z3,z7,z903,z5]),(0,[z64,z36,z2,z3,z7,z63]),(0,[z1,z3,z598,z51,z5,z6]),(0,[z1,z2,z904,z7,z5,z6])],[(0,[z1,z2,z3,z7,z905,z6]),(0,[z1,z906,z3,z7,z5,z6]),(0,[z1,z2,z46,z463,z5,z6]),(0,[z1,z2,z907,z3,z5,z6]),(0,[z1,z2,z3,z247,z63,z14])],[(0,[z36,z2,z7,z92,z43,z6]),(0,[z1,z2,z3,z908,z5,z6]),(0,[z1,z2,z3,z909,z5,z6])],[(0,[z1,z217,z3,z7,z5,z6]),(1,[z837,z3,z7,z5,z6]),(0,[z192,z2,z252,z7,z5,z6]),(0,[z1,z2,z3,z910,z5,z6]),(0,[z2,z3,z13,z5,z6,z103])],[(0,[z1,z42,z7,z32,z5,z6]),(0,[z911,z1,z2,z7,z5,z6]),(0,[z1,z2,z113,z7,z5,z266]),(0,[z1,z2,z505,z7,z106,z6]),(0,[z1,z2,z148,z3,z5,z755])],[(0,[z1,z2,z314,z7,z5,z6]),(0,[z1,z2,z912,z7,z5,z6]),(0,[z2,z3,z913,z7,z5,z6]),(0,[z1,z2,z914,z7,z5,z6]),(0,[z1,z2,z116,z57,z4,z6])]],
   [[(0,[z915,z2,z3,z7,z5,z6])],[(0,[z2,z3,z7,z5,z6,z103]),(0,[z1,z2,z3,z916,z5,z6]),(0,[z1,z2,z116,z3,z6,z737])],[(0,[z1,z2,z3,z78,z262,z5]),(0,[z1,z2,z3,z469,z5,z6]),(0,[z1,z121,z2,z7,z75,z5]),(0,[z1,z2,z3,z7,z6,z737])],[(0,[z1,z2,z3,z7,z917,z6]),(0,[z1,z2,z918,z7,z5,z6]),(1,[z1,z707,z7,z5,z6]),(0,[z1,z168,z3,z486,z5,z6])],[(0,[z1,z2,z126,z7,z5,z6]),(0,[z1,z919,z3,z7,z5,z6]),(0,[z1,z238,z375,z3,z5,z6]),(0,[z1,z55,z3,z7,z19,z6]),(0,[z1,z2,z95,z133,z5,z6]),(0,[z1,z920,z3,z7,z5,z6])],[(0,[z1,z2,z921,z7,z5,z6]),(0,[z1,z2,z3,z7,z63,z261]),(0,[z1,z2,z3,z13,z63,z14])],[(0,[z1,z3,z707,z7,z5,z6]),(0,[z147,z1,z137,z2,z7,z6]),(0,[z1,z2,z708,z3,z5,z6])],[(0,[z1,z2,z922,z3,z5,z6]),(0,[z1,z3,z923,z7,z5,z6]),(1,[z1,z2,z3,z6,z737])]],
   [[(0,[z1,z924,z3,z7,z5,z6]),(0,[z1,z2,z3,z884,z7,z6])],[(0,[z1,z2,z7,z925,z5,z6]),(0,[z1,z134,z3,z7,z5,z765]),(0,[z1,z926,z3,z7,z5,z6])],[(0,[z64,z2,z3,z387,z5,z65]),(0,[z1,z2,z198,z7,z654,z6]),(0,[z1,z2,z927,z7,z5,z6]),(0,[z1,z66,z708,z3,z5,z6]),(0,[z1,z928,z2,z3,z5,z6])],[(0,[z1,z2,z3,z7,z929,z6]),(0,[z1,z2,z930,z3,z5,z6]),(0,[z1,z28,z2,z105,z106,z6]),(0,[z1,z2,z255,z96,z5,z6])],[(0,[z1,z2,z3,z931,z5,z6]),(0,[z36,z2,z3,z7,z43,z6]),(0,[z1,z129,z2,z5,z6,z398])],[(0,[z1,z2,z7,z932,z5,z6]),(0,[z1,z3,z7,z933,z5,z6]),(0,[z1,z2,z934,z7,z5,z6]),(0,[z1,z2,z505,z3,z4,z6]),(0,[z1,z2,z7,z935,z5,z6])],[(0,[z1,z2,z3,z7,z936,z6]),(0,[z1,z937,z2,z3,z5,z6]),(0,[z1,z2,z938,z3,z5,z6]),(0,[z1,z2,z55,z7,z106,z6]),(1,[z1,z749,z2,z5,z6]),(0,[z1,z2,z7,z939,z5,z6])],[(0,[z1,z55,z3,z157,z7,z6]),(0,[z1,z2,z55,z328,z7,z6]),(0,[z33,z1,z7,z133,z5,z6])]],
   [[(0,[z1,z2,z3,z940,z5,z6]),(0,[z1,z2,z3,z941,z5,z6])],[(0,[z1,z2,z3,z942,z5,z6]),(0,[z1,z2,z943,z3,z5,z6]),(0,[z2,z3,z721,z7,z5,z6]),(0,[z1,z2,z944,z3,z5,z6]),(0,[z1,z2,z50,z3,z4,z6])],[(0,[z1,z2,z945,z3,z7,z5]),(0,[z1,z2,z3,z946,z5,z6]),(0,[z1,z2,z3,z7,z947,z6]),(0,[z1,z134,z3,z7,z5,z81])],[(0,[z1,z2,z948,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z949]),(0,[z1,z42,z52,z2,z7,z5]),(0,[z1,z2,z3,z950,z5,z6])],[(0,[z1,z2,z3,z951,z5,z6]),(0,[z1,z2,z774,z7,z5,z6]),(0,[z1,z2,z3,z952,z5,z6])],[],[(0,[z1,z953,z3,z7,z5,z6]),(0,[z36,z375,z2,z3,z43,z6]),(0,[z1,z3,z7,z262,z32,z5]),(0,[z64,z2,z3,z7,z82,z65]),(0,[z1,z83,z137,z7,z8,z6]),(0,[z1,z2,z3,z7,z954,z6]),(0,[z1,z2,z3,z85,z5,z6]),(0,[z1,z2,z3,z5,z6,z737])],[(0,[z64,z2,z3,z7,z407,z5]),(0,[z1,z2,z758,z3,z7,z6]),(0,[z1,z955,z3,z7,z5,z6]),(0,[z1,z2,z956,z3,z7,z5]),(0,[z1,z2,z219,z247,z5,z6])]],
   [[(0,[z107,z40,z3,z7,z5,z6]),(0,[z1,z957,z3,z7,z5,z6]),(0,[z1,z347,z7,z8,z5,z6]),(0,[z1,z958,z3,z7,z5,z6]),(0,[z1,z959,z3,z7,z5,z6])],[(0,[z1,z2,z960,z7,z5,z6]),(0,[z1,z2,z3,z7,z5,z961]),(0,[z1,z962,z2,z3,z5,z6])],[(0,[z1,z3,z7,z5,z963,z6]),(0,[z1,z2,z3,z7,z964,z6]),(0,[z1,z2,z3,z965,z5,z6]),(0,[z1,z2,z966,z7,z5,z6]),(0,[z1,z34,z3,z7,z688,z6]),(0,[z1,z168,z105,z7,z106,z6]),(0,[z1,z2,z7,z106,z6,z776]),(0,[z1,z2,z3,z884,z7,z5])],[(0,[z1,z2,z160,z455,z5,z6]),(0,[z1,z837,z3,z7,z5,z6]),(0,[z1,z967,z3,z7,z5,z6]),(0,[z1,z217,z7,z654,z5,z6]),(0,[z1,z44,z3,z7,z5,z765])],[(0,[z1,z968,z3,z7,z5,z6]),(0,[z1,z226,z127,z7,z5,z6]),(0,[z1,z34,z159,z3,z7,z6])],[(0,[z969,z2,z3,z7,z5,z6]),(0,[z1,z142,z2,z7,z6,z94]),(0,[z1,z25,z2,z3,z96,z5]),(0,[z1,z970,z3,z47,z7,z6]),(0,[z1,z971,z3,z7,z5,z6])],[(0,[z1,z972,z3,z7,z5,z6]),(0,[z1,z2,z148,z3,z5,z170])],[(0,[z1,z2,z127,z321,z5,z6]),(0,[z1,z3,z7,z973,z5,z6])]],
   [[(0,[z1,z2,z974,z7,z5,z6]),(0,[z18,z3,z7,z579,z5,z6]),(0,[z1,z975,z2,z3,z7,z5]),(0,[z1,z2,z3,z7,z5,z976]),(0,[z64,z2,z3,z7,z5,z743]),(0,[z977,z2,z3,z7,z5,z6]),(0,[z1,z2,z148,z3,z5,z403])],[(0,[z1,z2,z3,z978,z5,z6]),(0,[z1,z2,z219,z13,z5,z6])],[(0,[z1,z3,z7,z5,z979,z6]),(0,[z1,z859,z2,z7,z5,z6])],[(0,[z645,z1,z2,z3,z7,z63]),(0,[z1,z2,z3,z980,z5,z6]),(0,[z1,z2,z13,z365,z5,z6])],[(1,[z64,z2,z3,z7,z131])],[(0,[z1,z3,z981,z7,z5,z6]),(0,[z1,z2,z7,z982,z5,z6]),(0,[z1,z2,z3,z983,z5,z6]),(0,[z1,z50,z3,z12,z7,z6]),(0,[z2,z3,z7,z5,z6,z984]),(0,[z1,z148,z3,z47,z5,z6])],[(0,[z1,z137,z2,z7,z75,z6]),(0,[z1,z985,z3,z7,z5,z6])],[(0,[z1,z174,z2,z3,z7,z262]),(0,[z1,z2,z3,z986,z5,z6]),(0,[z1,z2,z7,z365,z5,z6]),(0,[z1,z2,z3,z987,z5,z6])]],
   [[(0,[z988,z2,z3,z7,z5,z6])],[(0,[z275,z2,z7,z607,z5,z6]),(0,[z1,z731,z2,z3,z5,z6]),(0,[z1,z2,z7,z106,z354,z6]),(1,[z386,z2,z3,z7,z63])],[(0,[z989,z2,z3,z7,z5,z6]),(0,[z1,z2,z55,z3,z990,z6]),(0,[z1,z2,z991,z7,z5,z6]),(0,[z1,z2,z347,z61,z5,z6]),(0,[z1,z34,z3,z7,z263,z6])],[(0,[z1,z2,z3,z7,z992,z5]),(0,[z1,z2,z3,z387,z131,z6]),(0,[z1,z2,z3,z7,z993,z6]),(0,[z1,z3,z994,z7,z5,z6])],[(0,[z1,z2,z995,z7,z5,z6]),(0,[z1,z996,z3,z7,z5,z6]),(0,[z1,z67,z2,z3,z7,z6]),(0,[z386,z2,z3,z7,z63,z14])],[(0,[z1,z2,z3,z997,z5,z6]),(0,[z1,z34,z659,z3,z7,z6]),(0,[z1,z3,z157,z486,z5,z6])],[(0,[z458,z2,z3,z7,z24,z6]),(0,[z64,z217,z3,z7,z5,z65]),(0,[z1,z34,z28,z2,z3,z6])],[]],
   [[(0,[z1,z2,z998,z7,z5,z6]),(0,[z1,z2,z198,z3,z387,z6]),(0,[z1,z50,z3,z7,z19,z6])],[(0,[z107,z837,z3,z7,z5,z6]),(0,[z36,z2,z3,z7,z262,z6]),(0,[z64,z3,z7,z5,z271,z65]),(0,[z1,z142,z2,z328,z7,z6]),(0,[z386,z174,z2,z3,z7,z5]),(0,[z1,z3,z13,z5,z336,z6])],[(0,[z251,z2,z769,z7,z5,z6]),(0,[z1,z2,z999,z7,z5,z6]),(0,[z1,z2,z3,z990,z5,z6]),(0,[z1,z2,z50,z3,z189,z6]),(0,[z1,z134,z7,z541,z5,z81]),(0,[z1,z2,z113,z7,z5,z114])],[(0,[z1,z1000,z3,z7,z5,z6])],[(0,[z64,z174,z2,z3,z7,z24]),(0,[z64,z1,z2,z3,z7,z131]),(0,[z1,z3,z7,z5,z765,z45])],[],[(0,[z837,z2,z3,z7,z5,z6]),(0,[z36,z2,z3,z78,z43,z6]),(0,[z1,z3,z7,z63,z336,z14])],[(0,[z1,z375,z2,z3,z5,z6]),(0,[z1,z2,z3,z1001,z5,z6]),(0,[z1,z2,z3,z1002,z5,z6]),(0,[z147,z1,z749,z2,z5,z6]),(0,[z1,z2,z7,z710,z5,z114]),(0,[z1,z2,z3,z7,z5,z755])]],
   [[(0,[z1,z2,z1003,z7,z5,z6]),(0,[z1,z2,z3,z1004,z5,z6]),(0,[z1,z2,z3,z1005,z5,z6]),(0,[z1,z3,z1006,z7,z5,z6]),(1,[z1,z321,z8,z5,z6]),(0,[z1,z142,z34,z7,z8,z6]),(0,[z1,z663,z7,z8,z5,z6]),(1,[z1,z47,z61,z5,z6]),(0,[z1,z2,z3,z1007,z5,z6]),(0,[z1,z3,z12,z4,z5,z6]),(0,[z1,z2,z3,z884,z7,z14])],[(0,[z1,z2,z3,z7,z262,z14]),(0,[z1,z331,z3,z51,z5,z6]),(0,[z1,z3,z7,z5,z81,z765]),(0,[z1,z2,z1008,z7,z5,z6])],[(0,[z1,z2,z3,z189,z5,z6])],[(0,[z1,z2,z3,z1009,z5,z6]),(0,[z1,z2,z3,z7,z1010,z6]),(0,[z1,z3,z78,z32,z5,z6]),(0,[z1,z126,z7,z5,z271,z6]),(0,[z1,z98,z3,z12,z7,z6]),(0,[z1,z1011,z3,z7,z5,z6])],[(0,[z1,z2,z1012,z7,z5,z6]),(0,[z1,z2,z547,z61,z5,z6])],[(0,[z1,z2,z7,z1013,z5,z6]),(0,[z1,z137,z3,z7,z51,z6]),(0,[z1,z2,z3,z1014,z5,z6])],[(0,[z275,z2,z7,z662,z5,z6]),(0,[z1,z198,z3,z7,z271,z6]),(0,[z1,z83,z707,z7,z5,z6])],[(0,[z107,z40,z160,z7,z5,z6]),(0,[z1,z190,z127,z7,z5,z6])]],
   [[(1,[z2,z769,z7,z5,z6]),(0,[z1,z2,z7,z1015,z5,z6]),(0,[z1,z137,z2,z113,z7,z6])],[(0,[z1,z2,z1016,z3,z7,z6]),(0,[z2,z769,z3,z7,z5,z6]),(0,[z1,z1017,z3,z7,z5,z6]),(0,[z1,z1018,z2,z3,z7,z5]),(0,[z1,z129,z67,z2,z3,z6]),(0,[z1,z2,z328,z265,z5,z6]),(0,[z1,z2,z3,z7,z5,z1019]),(0,[z1,z2,z57,z4,z5,z6])],[(0,[z1,z2,z3,z7,z1020,z6])],[(0,[z1,z2,z3,z1021,z5,z6]),(0,[z1,z3,z7,z5,z271,z6]),(0,[z36,z2,z3,z7,z262,z5]),(0,[z1,z34,z3,z7,z333,z6]),(0,[z1,z1022,z2,z7,z5,z6]),(0,[z1,z2,z113,z7,z5,z450])],[(0,[z2,z3,z721,z165,z5,z6]),(0,[z1,z52,z375,z2,z3,z5]),(0,[z1,z2,z317,z3,z5,z6]),(0,[z1,z67,z2,z3,z96,z6]),(0,[z1,z2,z3,z1023,z5,z6]),(0,[z1,z1024,z3,z7,z5,z6])],[(0,[z1,z2,z113,z7,z5,z452])],[(0,[z1,z2,z3,z7,z5,z1025]),(0,[z1,z2,z7,z1026,z5,z6]),(0,[z1,z98,z3,z7,z19,z6]),(0,[z1,z2,z145,z265,z5,z6])],[(0,[z1,z2,z314,z86,z5,z6]),(1,[z1,z708,z3,z5,z6]),(0,[z1,z2,z1027,z7,z5,z6]),(0,[z1,z358,z7,z365,z5,z6])]],
   [[(0,[z1,z2,z1028,z3,z7,z5]),(0,[z1029,z2,z3,z7,z5,z6]),(0,[z386,z2,z219,z7,z5,z6])],[(0,[z251,z2,z89,z7,z5,z6]),(0,[z1,z1030,z3,z7,z5,z6]),(0,[z0,z2,z542,z3,z5,z6]),(0,[z1,z2,z3,z7,z6,z776]),(0,[z1,z1031,z2,z7,z5,z6])],[(0,[z1,z2,z3,z7,z1032,z6]),(0,[z1,z2,z317,z541,z5,z6])],[(0,[z1,z2,z3,z1033,z5,z6]),(0,[z1,z2,z7,z654,z5,z6]),(0,[z1,z970,z2,z3,z7,z6]),(0,[z1,z1034,z3,z7,z5,z6]),(0,[z1,z2,z7,z1035,z5,z6])],[(0,[z1,z2,z3,z1036,z5,z6]),(0,[z1,z2,z51,z133,z5,z6])],[(0,[z18,z76,z3,z7,z5,z6]),(0,[z1,z2,z7,z1037,z5,z6]),(0,[z1,z3,z1038,z7,z5,z6]),(0,[z1,z2,z7,z541,z5,z6]),(0,[z1,z358,z3,z7,z5,z6])],[(0,[z1,z2,z1039,z7,z5,z6]),(0,[z64,z2,z3,z7,z131,z6]),(0,[z1,z217,z254,z3,z5,z6]),(0,[z1,z109,z2,z57,z5,z6])],[(0,[z1,z2,z7,z1040,z5,z6]),(0,[z1,z2,z3,z1041,z5,z6]),(0,[z2,z3,z7,z262,z24,z5]),(0,[z1,z42,z375,z2,z5,z6]),(0,[z1,z2,z3,z1042,z5,z6]),(0,[z1,z152,z3,z51,z5,z6]),(0,[z1,z2,z3,z1043,z5,z6]),(0,[z1,z134,z35,z7,z5,z81])]],
   [[(0,[z36,z2,z3,z7,z82,z6]),(0,[z1,z375,z2,z92,z5,z6]),(0,[z1,z66,z51,z133,z5,z6]),(0,[z1,z472,z95,z3,z5,z6]),(0,[z1,z1044,z3,z7,z5,z6]),(0,[z1,z2,z1045,z7,z5,z6])],[(0,[z1,z2,z3,z7,z1046,z6]),(0,[z1,z142,z2,z7,z509,z6]),(0,[z1,z98,z3,z157,z7,z6]),(0,[z1,z3,z247,z5,z336,z6])],[(0,[z1,z1047,z3,z7,z5,z6]),(0,[z1,z115,z3,z7,z5,z6]),(0,[z386,z2,z3,z247,z5,z6])],[(0,[z1,z2,z7,z1048,z5,z6]),(0,[z1,z2,z3,z7,z1049,z6]),(0,[z1,z98,z3,z189,z19,z6])],[(0,[z1,z2,z1050,z3,z7,z6]),(0,[z1,z2,z3,z1051,z5,z6]),(0,[z1,z1052,z3,z7,z5,z6])],[(0,[z1,z2,z1053,z7,z5,z6]),(0,[z147,z1,z129,z2,z5,z6]),(0,[z1,z1054,z2,z3,z7,z6])],[(0,[z1,z2,z126,z7,z131,z6]),(0,[z1,z2,z3,z96,z5,z755])],[(0,[z1,z1055,z3,z7,z5,z6]),(0,[z1,z2,z3,z78,z5,z6]),(0,[z1,z2,z1056,z3,z7,z6]),(0,[z1,z174,z2,z3,z7,z82]),(0,[z1,z1057,z2,z3,z7,z6]),(0,[z1,z226,z67,z3,z7,z6]),(0,[z1,z2,z1058,z7,z5,z6]),(0,[z1,z3,z1059,z7,z5,z6]),(0,[z1,z7,z365,z5,z336,z6])]],
   [[(0,[z1,z2,z3,z1060,z5,z6]),(0,[z1,z1061,z3,z7,z5,z6]),(0,[z1,z2,z3,z7,z1062,z6]),(0,[z1,z1063,z2,z7,z5,z6]),(0,[z1,z52,z2,z7,z92,z5]),(0,[z1064,z2,z3,z7,z5,z6]),(0,[z1065,z2,z3,z7,z5,z6])],[(0,[z1,z34,z3,z7,z128,z6])],[(0,[z11,z2,z3,z31,z5,z6]),(0,[z1,z2,z3,z7,z1066,z6]),(0,[z1,z67,z66,z3,z51,z6]),(0,[z1,z34,z50,z3,z7,z6])],[(0,[z1,z3,z86,z19,z5,z6]),(0,[z1,z2,z7,z75,z710,z5])],[(0,[z1,z2,z1067,z7,z5,z6]),(0,[z1,z1068,z2,z7,z5,z6]),(0,[z1,z2,z61,z371,z5,z6]),(0,[z386,z1,z2,z3,z7,z63]),(0,[z386,z2,z3,z13,z5,z6])],[(0,[z1,z1069,z2,z7,z5,z6]),(0,[z1,z3,z7,z19,z709,z6]),(0,[z1,z142,z2,z7,z6,z80])],[(0,[z64,z2,z3,z7,z5,z65]),(0,[z1,z95,z708,z3,z5,z6]),(0,[z1,z109,z2,z3,z6,z693]),(0,[z1,z3,z7,z19,z6,z479]),(0,[z1,z2,z575,z46,z5,z6]),(0,[z1,z105,z157,z7,z106,z6]),(0,[z1,z358,z3,z7,z63,z14])],[(0,[z2,z3,z7,z822,z43,z6]),(0,[z2,z3,z7,z131,z125,z6]),(0,[z1,z129,z3,z47,z5,z6]),(0,[z1,z121,z2,z7,z710,z5])]],
   [[(0,[z107,z40,z3,z86,z5,z6]),(0,[z1,z2,z7,z92,z5,z6]),(0,[z64,z2,z3,z7,z131,z5]),(0,[z1,z51,z8,z61,z5,z6]),(0,[z1,z2,z1070,z7,z5,z6]),(0,[z1,z2,z1071,z7,z5,z6]),(0,[z2,z3,z247,z5,z6,z103])],[],[(0,[z1,z44,z3,z7,z5,z274]),(0,[z1,z1072,z3,z7,z5,z6]),(0,[z1,z142,z2,z7,z6,z776]),(0,[z358,z3,z7,z5,z6,z103])],[(0,[z1,z2,z1073,z7,z5,z6]),(0,[z1,z2,z1074,z3,z5,z6]),(0,[z2,z3,z7,z5,z6,z1075]),(0,[z1,z2,z3,z1076,z5,z6]),(0,[z1,z2,z148,z173,z5,z170])],[(0,[z1,z2,z7,z1077,z5,z6]),(0,[z275,z2,z769,z7,z5,z6])],[(0,[z1,z2,z3,z1078,z5,z6]),(0,[z1,z2,z148,z3,z5,z20]),(0,[z1,z2,z3,z7,z1079,z6]),(0,[z1,z2,z3,z7,z710,z5]),(0,[z1,z2,z1080,z7,z5,z6])],[(0,[z1,z34,z3,z86,z5,z6]),(0,[z1,z7,z8,z136,z5,z6]),(0,[z1,z2,z3,z7,z1081,z6]),(0,[z2,z7,z365,z5,z6,z103])],[(0,[z2,z3,z7,z24,z82,z6]),(0,[z1,z2,z3,z1082,z5,z6])]],
   [[(0,[z1,z3,z51,z524,z5,z6]),(0,[z1,z132,z129,z2,z5,z6]),(0,[z1,z109,z2,z3,z521,z6]),(0,[z1,z113,z47,z7,z5,z6])],[(0,[z1,z2,z1083,z3,z7,z6]),(0,[z2,z3,z7,z5,z6,z1084]),(0,[z1,z2,z50,z3,z7,z6]),(0,[z1,z129,z749,z2,z5,z6])],[(0,[z1,z2,z3,z7,z1085,z6]),(0,[z1,z2,z7,z133,z5,z6]),(0,[z1,z2,z1086,z3,z5,z6])],[(0,[z1,z210,z7,z8,z5,z6]),(0,[z1,z1087,z3,z7,z5,z6]),(0,[z36,z2,z686,z3,z7,z6]),(0,[z1,z2,z3,z7,z1088,z6]),(0,[z1,z249,z115,z7,z5,z6])],[(0,[z1,z2,z3,z1089,z5,z6]),(0,[z1,z163,z7,z8,z5,z6]),(0,[z1,z2,z7,z1090,z5,z6]),(0,[z1,z2,z7,z1091,z5,z6]),(0,[z1,z3,z7,z1092,z5,z6]),(0,[z386,z2,z37,z3,z7,z6])],[(0,[z1,z2,z3,z803,z82,z6]),(0,[z1,z2,z126,z387,z5,z6]),(0,[z147,z1,z47,z7,z5,z6]),(0,[z2,z219,z7,z5,z6,z103])],[(0,[z1,z2,z3,z7,z1093,z6]),(0,[z1,z1094,z2,z3,z7,z6]),(0,[z1,z34,z3,z189,z5,z6]),(0,[z1,z142,z2,z7,z6,z345])],[(0,[z1,z2,z3,z1095,z5,z6]),(0,[z420,z2,z3,z31,z5,z6]),(0,[z1,z49,z7,z8,z5,z6]),(0,[z1,z100,z2,z3,z5,z755])]],
   [[(0,[z1,z2,z3,z7,z5,z6]),(0,[z1,z2,z1096,z3,z7,z6]),(0,[z0,z402,z2,z3,z5,z6]),(0,[z1,z127,z707,z7,z5,z6]),(0,[z1,z2,z1097,z7,z5,z6]),(0,[z1,z109,z2,z3,z189,z6]),(0,[z1,z47,z7,z75,z5,z6]),(0,[z1,z57,z12,z7,z5,z6])],[(0,[z1,z2,z3,z1098,z5,z6]),(0,[z1,z1099,z3,z7,z5,z6]),(0,[z1,z1100,z3,z7,z5,z6]),(0,[z1,z142,z2,z7,z351,z6]),(0,[z2,z3,z31,z721,z5,z6]),(0,[z1,z2,z1101,z7,z5,z6]),(0,[z1,z217,z198,z3,z7,z6])],[(0,[z1,z2,z3,z1102,z5,z6]),(0,[z1,z2,z7,z1103,z5,z6]),(0,[z1,z2,z3,z1104,z5,z6])],[(0,[z1,z2,z1105,z7,z5,z6]),(0,[z1,z1106,z2,z7,z5,z6]),(0,[z1,z83,z321,z8,z5,z6]),(0,[z1,z2,z158,z75,z5,z6])],[(0,[z1,z42,z2,z7,z262,z5]),(0,[z1,z46,z47,z61,z5,z6]),(0,[z1,z2,z3,z1107,z5,z6])],[(0,[z1,z2,z3,z86,z5,z6]),(0,[z1,z2,z3,z1108,z5,z6]),(0,[z1,z2,z1109,z7,z5,z6]),(0,[z1,z2,z1110,z7,z5,z6])],[(0,[z1,z2,z3,z1111,z5,z6]),(0,[z1,z52,z2,z3,z7,z5]),(0,[z1,z2,z3,z1112,z5,z6])],[(0,[z1,z1113,z2,z3,z7,z5]),(0,[z1,z3,z7,z5,z1114,z6]),(0,[z1,z2,z7,z818,z82,z6]),(0,[z1,z174,z2,z3,z7,z222]),(0,[z1,z1115,z2,z3,z5,z6]),(0,[z1,z2,z3,z7,z1116,z6]),(0,[z1,z1117,z3,z7,z5,z6]),(0,[z1,z109,z2,z3,z6,z737])]],
   [[(0,[z1,z2,z1118,z7,z5,z6]),(0,[z1,z2,z3,z1119,z5,z6]),(0,[z1,z1120,z2,z3,z7,z5]),(0,[z11,z2,z3,z589,z5,z6]),(0,[z1,z109,z3,z12,z5,z6]),(0,[z1,z115,z116,z3,z4,z6])],[(0,[z1,z2,z3,z7,z1121,z6]),(0,[z1,z2,z3,z4,z694,z6]),(0,[z2,z3,z7,z5,z822,z6]),(0,[z1,z44,z3,z7,z5,z344]),(0,[z1122,z2,z3,z7,z5,z6]),(0,[z1,z3,z7,z1123,z5,z6])],[(0,[z1,z1124,z2,z3,z7,z6]),(0,[z1,z1125,z2,z3,z7,z5]),(0,[z1,z2,z3,z7,z1126,z6]),(0,[z1,z34,z3,z12,z7,z6]),(0,[z1,z2,z105,z328,z7,z6])],[(0,[z1,z1127,z3,z7,z5,z6]),(0,[z2,z276,z769,z7,z5,z6]),(0,[z1,z2,z3,z7,z112,z6])],[(0,[z1,z1128,z2,z3,z5,z6]),(0,[z1,z2,z1129,z7,z5,z6]),(0,[z64,z2,z7,z654,z5,z65]),(0,[z1,z2,z1130,z7,z5,z6]),(0,[z1131,z2,z3,z7,z5,z6]),(1,[z1,z2,z7,z6,z776])],[(0,[z1,z2,z78,z92,z5,z6]),(0,[z1,z924,z3,z7,z82,z6]),(0,[z1,z66,z50,z3,z51,z6]),(0,[z1,z34,z3,z7,z709,z6])],[(0,[z1,z2,z1132,z7,z5,z6]),(0,[z1,z2,z254,z3,z5,z6]),(0,[z1,z3,z321,z8,z5,z6]),(0,[z1,z3,z47,z61,z5,z6])],[(0,[z1,z2,z3,z1133,z5,z6]),(0,[z36,z2,z3,z7,z262,z43]),(0,[z1,z2,z1134,z7,z5,z6]),(0,[z1,z2,z317,z35,z5,z6]),(0,[z1,z1135,z2,z3,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 542) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 542).take 546) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1088).take 7) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1095)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [542, 546, 7] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 132).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 132).take 124).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [132, 124] = true :=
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

end PEqualNP.Outside.L_meta_93433

theorem PEqualNP.Outside.L_meta_93433 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3907577992 * 2 ^ 32 + 3901270016) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3907577992 * 2 ^ 32 + 3901270016) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_93433.solve