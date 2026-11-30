import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_85419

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
  Nat.testBit (4008241312 * 2 ^ 32 + 3907053728) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x000e170b517085a8#64 ++ 0x0001c2e16a2e10b5#64 ++ 0xfa1e3f1ff3f18fff#64 ++ 0xff43c7e3fe7e31ff#64 : BitVec 256),
   (0x38e0cb65c4b632e0#64 ++ 0x071c196cb896c65c#64 ++ 0xfde1cfe7ccfe73e5#64 ++ 0xbfbc39fcf99fce7c#64 : BitVec 256),
   (0x460160b0aa0b5850#64 ++ 0x08c02c1615416b0a#64 ++ 0x7e01f0f8ff1ffc7e#64 ++ 0xefc03e1f1fe3ff8f#64 : BitVec 256),
   (0x877600de0fc06f02#64 ++ 0x30eec01bc1f80de0#64 ++ 0xbffe00ff0fe07f87#64 ++ 0x37ffc01fe1fc0ff0#64 : BitVec 256),
   (0xd7bbbd000ffd8001#64 ++ 0x5af777a001ffb000#64 ++ 0xd7ffff000fff8000#64 ++ 0x3affffe001fff000#64 : BitVec 256),
   (0x27ddfefff0000000#64 ++ 0xe4fbbfdffe000000#64 ++ 0xe7fffffff0000000#64 ++ 0x3cfffffffe000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [10, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x000c160b50000000 0x000182c16a000000 0xe21e3f1ff0000000 0x3c43c7e3fe000000

def z1 : W := mkw 0x000e170b517085a8 0x0001c2e16a2e10b5 0xfa1e3f1ff3f18fff 0xff43c7e3fe7e31ff

def z2 : W := mkw 0x1820010004b632e0 0x030400200096c65c 0x180000000cfe73e5 0x83000000019fce7c

def z3 : W := mkw 0x38e0cb65c4b632e0 0x071c196cb896c65c 0xfde1cfe7ccfe73e5 0xbfbc39fcf99fce7c

def z4 : W := mkw 0x460160b0aa0b5850 0x08c02c1615416b0a 0x7e01f0f8ff1ffc7e 0xefc03e1f1fe3ff8f

def z5 : W := mkw 0x877600de0fc06f02 0x30eec01bc1f80de0 0xbffe00ff0fe07f87 0x37ffc01fe1fc0ff0

def z6 : W := mkw 0xd7bbbd000ffd8001 0x5af777a001ffb000 0xd7ffff000fff8000 0x3affffe001fff000

def z7 : W := mkw 0x00000000000005a8 0x00000000000000b5 0x0800000000000fff 0xc1000000000001ff

def z8 : W := mkw 0x27ddfefff0000000 0xe4fbbfdffe000000 0xe7fffffff0000000 0x3cfffffffe000000

def z9 : W := mkw 0x075400de00000000 0x20ea801bc0000000 0xa7fe00ff00000000 0x34ffc01fe0000000

def z10 : W := mkw 0x20c0ca65c0000000 0x0418194cb8000000 0xe5e1cfe7c0000000 0x3cbc39fcf8000000

def z11 : W := mkw 0x204442fff0025850 0xa408885ffe004b0a 0x280000fff0007c7e 0xc500001ffe000f8f

def z12 : W := mkw 0x67ddfefffa094810 0xecfbbfdfff412902 0xe7fffffff3018c1a 0x7cfffffffe603183

def z13 : W := mkw 0x982201000ff67fe2 0x1304402001fecffc 0x180000000ffe7fe7 0x8300000001ffcffc

def z14 : W := mkw 0xbff6cbffcff67fe2 0x37fed97ff9fecffc 0xffffcfffcffe7fe7 0xbffff9fff9ffcffc

def z15 : W := mkw 0x0000000000000000 0x0000000000000000 0x1800000003118c7e 0xc30000000062318f

def z16 : W := mkw 0x0791a80000000000 0x40f2350000000000 0x05e1c00000000000 0x00bc380000000000

def z17 : W := mkw 0x0799bc0000000000 0x40f3378000000000 0xc7ffff0000000000 0x38ffffe000000000

def z18 : W := mkw 0x21dc9e4f50000000 0xe43b93c9ea000000 0x81fe0f0700000000 0x103fc1e0e0000000

def z19 : W := mkw 0x0000402080021040 0x0000080410004208 0x7c01c0e0cc1e7064 0xaf80381c1983ce0c

def z20 : W := mkw 0x67ddfefffa0b5850 0xecfbbfdfff416b0a 0xffffffffff1ffc7e 0xffffffffffe3ff8f

def z21 : W := mkw 0x4799bc000a090000 0x48f3378001412000 0xd7ffff000f1f8000 0x3affffe001e3f000

def z22 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z23 : W := mkw 0xf7ffbf4f5ffd8001 0xfefff7e9ebffb000 0xd7ffff070fff8000 0x3affffe0e1fff000

def z24 : W := mkw 0xc717209a2b494d12 0x38e2e413456929a2 0x021e301833018c1a 0x4043c60306603183

def z25 : W := mkw 0x004440fea0027f52 0x2008881fd4004fea 0x280000fff0007fff 0xc500001ffe000fff

def z26 : W := mkw 0xd7bfbf0b5ffd85a9 0x5af7f7e16bffb0b5 0xffffff1fffff8fff 0xffffffe3fffff1ff

def z27 : W := mkw 0xd62321000ffd8001 0x1ac4642001ffb000 0x5601f0000fff8000 0x2ac03e0001fff000

def z28 : W := mkw 0x28404265c00232e0 0x0508084cb800465c 0x280000e7c00073e5 0x8500001cf8000e7c

def z29 : W := mkw 0x071d74bab0000000 0xe0e3ae9756000000 0x661ff0f8f0000000 0x2cc3fe1f1e000000

def z30 : W := mkw 0x0060004404802200 0x000c000880900440 0xbde000e70ce07385 0x37bc001ce19c0e70

def z31 : W := mkw 0x10a0890004b40000 0x0214112000968000 0xd5e1cf000cfe0000 0x3abc39e0019fc000

def z32 : W := mkw 0x388edf2bd17695e8 0x0711dbe57a2ed2bd 0xfa1fff1ff3ff8fff 0xff43ffe3fe7ff1ff

def z33 : W := mkw 0xc77720de0fc96f02 0x38eee41bc1f92de0 0xfffff0ff0fffff87 0x3ffffe1fe1fffff0

def z34 : W := mkw 0x2089ff21f03080a8 0xc4113fe43e061015 0x4001ff00f0118078 0xc8003fe01e02300f

def z35 : W := mkw 0xd7bfbf0b5ffd85a9 0x5af7f7e16bffb0b5 0xd7ffff070fff8381 0x3affffe0e1fff070

def z36 : W := mkw 0x38e0cb65c4b422a0 0x071c196cb8968454 0xe5e1cfe7c0e00381 0x3cbc39fcf81c0070

def z37 : W := mkw 0x1860014404b632e0 0x030c00288096c65c 0xbde000e70cfe73e5 0xb7bc001ce19fce7c

def z38 : W := mkw 0x871200000b400000 0x10e2400001680000 0x021e000003000000 0x0043c00000600000

def z39 : W := mkw 0x40016020a00b1050 0x08002c041401620a 0x4001f000f01f8078 0xc8003e001e03f00f

def z40 : W := mkw 0x8176004e05c02702 0x302ec009c0b804e0 0x81fe000700e00381 0x103fc000e01c0070

def z41 : W := mkw 0x275442fff0000000 0xa4ea885ffe000000 0xa7fe00fff0000000 0x34ffc01ffe000000

def z42 : W := mkw 0x060f77bbf17085a8 0x00c1eef77e2e10b5 0xfe1ffffff3f18fff 0xffc3fffffe7e31ff

def z43 : W := mkw 0x38808b01403400a0 0x0710116028068014 0x00000f0000000000 0x000001e000000000

def z44 : W := mkw 0x38e08b4544b422a0 0x071c1168a8968454 0x81e00f0700e00381 0x103c01e0e01c0070

def z45 : W := mkw 0x460120902a094810 0x08c0241205412902 0x0200301833018c1a 0x4040060306603183

def z46 : W := mkw 0x000e160b514085a8 0x0001c2c16a2810b5 0x2a1e301ff3018fff 0xc543c603fe6031ff

def z47 : W := mkw 0x0000009000004800 0x0000001200000900 0x280000f800007c06 0x0500001f00000f80

def z48 : W := mkw 0xd7bfbd0a1ffd8509 0x5af7f7a143ffb0a1 0xd7ffff183fff8c1a 0x7affffe307fff183

def z49 : W := mkw 0x877000d40e806a02 0x30ee001a81d00d40 0x05e000e00c007000 0x00bc001c01800e00

def z50 : W := mkw 0x56a1a9000ebd0000 0x0ad4352001d7a000 0xd7e1ff000fff8000 0x3afc3fe001fff000

def z51 : W := mkw 0x000e140a11408508 0x0001c281422810a1 0xba1e301f33e18f9f 0x7743c603e67c31f3

def z52 : W := mkw 0x38e0c86484863240 0x071c190c9090c648 0x05e1c0e00c0e7000 0x00bc381c0181ce00

def z53 : W := mkw 0x7ee1ebf5eebf7af0 0x0fdc3d7ebdd7ef5e 0xffe1ffffffffffff 0xfffc3fffffffffff

def z54 : W := mkw 0xa7fffeffffc06f02 0xf4ffffdffff80de0 0xffffffffffe07f87 0x3ffffffffffc0ff0

def z55 : W := mkw 0x004400de00006f02 0x2008801bc0000de0 0x280000ff00007f87 0x0500001fe0000ff0

def z56 : W := mkw 0xd02201000ffd8001 0x1a04402001ffb000 0x100000000fff8000 0x0200000001fff000

def z57 : W := mkw 0x204442fff0000000 0xa408885ffe000000 0x200000fff0000000 0x0400001ffe000000

def z58 : W := mkw 0x2089fe21f0000000 0xc4113fc43e000000 0x4001ff00f0000000 0x08003fe01e000000

def z59 : W := mkw 0x802200000fc06f02 0x1004400001f80de0 0x180000000fe07f87 0x0300000001fc0ff0

def z60 : W := mkw 0xfffbff65cfffb2e1 0x5fff7fecb9fff65c 0xffffffe7cffff3e5 0xbffffffcf9fffe7c

def z61 : W := mkw 0x46016020aa0b1050 0x08c02c041541620a 0x5601f000ff1f8078 0xeac03e001fe3f00f

def z62 : W := mkw 0x00000301403000a0 0x0000006028060014 0xf8000f07c0f003e5 0xbf0001e0f81e007c

def z63 : W := mkw 0x38eedf6fd5f6b7e8 0x071ddbedfabed6fd 0xffffffffffffffff 0xffffffffffffffff

def z64 : W := mkw 0xd02201000ffd85a9 0x1a04402001ffb0b5 0x180000000fff8fff 0xc300000001fff1ff

def z65 : W := mkw 0xd7b1a8000e8d0001 0x5af6350001d1a000 0x05e1c0000c0e0000 0x00bc38000181c000

def z66 : W := mkw 0x7889ff21c03f90e1 0x4f113fe43807f21c 0x4001ff00c01f8060 0x88003fe01803f00c

def z67 : W := mkw 0x000c170b503000a0 0x000182e16a060014 0xfa1e3f1ff0f003e5 0xbf43c7e3fe1e007c

def z68 : W := mkw 0x5089bd00003d8001 0x4a1137a00007b000 0x4001ff00001f8000 0x08003fe00003f000

def z69 : W := mkw 0x91ba9d0005f48001 0x523753a000be9000 0x81fe0f0000e00000 0x103fc1e0001c0000

def z70 : W := mkw 0x38e0cb65c4b632e0 0x071c196cb896c65c 0x85e1cfe70cee7381 0x10bc39fce19dce70

def z71 : W := mkw 0xd7bbfdb0afffd851 0x5af77fb615fffb0a 0xfffffff8fffffc7e 0xffffffff1fffff8f

def z72 : W := mkw 0x071d349a30000000 0xe0e3a69346000000 0x021e301830000000 0x0043c60306000000

def z73 : W := mkw 0x000a150001708000 0x000142a0002e1000 0xfa1e3f18f3f18c7e 0xff43c7e31e7e318f

def z74 : W := mkw 0x27d9fcf4a0000000 0xe4fb3f9e94000000 0xc7ffffe000000000 0x38fffffc00000000

def z75 : W := mkw 0x460120000a090000 0x08c0240001412000 0x5601f0000f1f8000 0x2ac03e0001e3f000

def z76 : W := mkw 0x817600de05c06f02 0x302ec01bc0b80de0 0xa9fe00ff00e07f87 0x153fc01fe01c0ff0

def z77 : W := mkw 0x27dffffff17085a8 0xe4fbfffffe2e10b5 0xfffffffff3f18fff 0xfffffffffe7e31ff

def z78 : W := mkw 0x000e140a11408508 0x0001c281422810a1 0x021e301833018c1a 0x4043c60306603183

def z79 : W := mkw 0x0004020b500005a8 0x000080416a0000b5 0x0000000700000381 0x00000000e0000070

def z80 : W := mkw 0x2080ca21c0000000 0x0410194438000000 0x4001cf00c0000000 0x080039e018000000

def z81 : W := mkw 0x3ffdfffff4b632e0 0xe7ffbffffe96c65c 0xfffffffffcfe73e5 0xbfffffffff9fce7c

def z82 : W := mkw 0xd1ba9d000ffd8001 0x5a3753a001ffb000 0x91fe0f000fff8000 0x123fc1e001fff000

def z83 : W := mkw 0x471d349a3a094810 0xe8e3a69347412902 0x021e301833018c1a 0x4043c60306603183

def z84 : W := mkw 0x802200000fc00000 0x1004400001f80000 0x100000000fe00000 0x0200000001fc0000

def z85 : W := mkw 0xf8e2cb65cfffb2e1 0x1f1c596cb9fff65c 0xfde1cfe7cffff3e5 0xbfbc39fcf9fffe7c

def z86 : W := mkw 0xc77f34de0fc9ef03 0x78efe69bc1f93de0 0xbffe30ff0fe1ff87 0x37ffc61fe1fc3ff0

def z87 : W := mkw 0x0002000001408508 0x00004000002810a1 0x0000000003018c1a 0x4000000000603183

def z88 : W := mkw 0x460163b1ea3b58f0 0x08c02c763d476b1e 0xfe01ffffffffffff 0xffc03fffffffffff

def z89 : W := mkw 0x0000402080021040 0x0000080410004208 0x280000e0c0007064 0x8500001c18000e0c

def z90 : W := mkw 0x10e0894404b42200 0x021c112880968440 0xfde1cfe70cfe7385 0x3fbc39fce19fce70

def z91 : W := mkw 0x3888df21d03690e8 0x07111be43a06d21d 0x4001ff00f01f8078 0xc8003fe01e03f00f

def z92 : W := mkw 0xbff6c8fe8fc67f42 0x37fed91fd1f8cfe8 0xbfffc0ff0fee7f87 0x37fff81fe1fdcff0

def z93 : W := mkw 0x000040b0a0025850 0x0000081614004b0a 0x7a0030f8f311fc7e 0xef40061f1e623f8f

def z94 : W := mkw 0x873200000fc00000 0x10e6400001f80000 0x97fe00000fe00000 0x32ffc00001fc0000

def z95 : W := mkw 0x9022010005f48001 0x1204402000be9000 0x0000000000e00000 0x00000000001c0000

def z96 : W := mkw 0x77ddfffff03d8001 0xeefbbffffe07b000 0xe7fffffff01f8000 0x3cfffffffe03f000

def z97 : W := mkw 0xf7fbff65cffd8001 0x5eff7fecb9ffb000 0xf7ffffe7cfff8000 0x3efffffcf9fff000

def z98 : W := mkw 0xa7fe9edf5fc06f02 0xf4ffd3dbebf80de0 0xbffe0fff0fe07f87 0x37ffc1ffe1fc0ff0

def z99 : W := mkw 0xa77642ffffc06f02 0xb4eec85ffff80de0 0xbffe00ffffe07f87 0x37ffc01ffffc0ff0

def z100 : W := mkw 0x000040b0a0025850 0x0000081614004b0a 0x280000f8f0007c7e 0xc500001f1e000f8f

def z101 : W := mkw 0xb9fadf65c5f6b2e1 0x573f5becb8bed65c 0xfdffcfe7ccfe73e5 0xbfbff9fcf99fce7c

def z102 : W := mkw 0x060160b0a0000000 0x00c02c1614000000 0x0401c0e000000000 0x0080381c00000000

def z103 : W := mkw 0x079fbf0b517085a8 0x40f3f7e16a2e10b5 0xffffff1ff3f18fff 0xffffffe3fe7e31ff

def z104 : W := mkw 0x00000301403000a0 0x0000006028060014 0x40000f00c0100060 0x880001e01802000c

def z105 : W := mkw 0x27d1e8f4a0000000 0xe4fa3d1e94000000 0x05e1c0e000000000 0x00bc381c00000000

def z106 : W := mkw 0x877601de0ff0efaa 0x30eec03bc1fe1df5 0xbffe00ff0ff1ffff 0xf7ffc01fe1fe3fff

def z107 : W := mkw 0x0000010000300000 0x0000002000060000 0xd0000f0000f00000 0x3a0001e0001e0000

def z108 : W := mkw 0x460160b0aa0b5850 0x08c02c1615416b0a 0x7c01c0e0cc1e7064 0xaf80381c1983ce0c

def z109 : W := mkw 0xd7ffbdde0ffdef03 0x7afff7bbc1ffbde0 0xffffffff0fffff87 0x3fffffffe1fffff0

def z110 : W := mkw 0x28604265c48232e0 0x050c084cb890465c 0xbde000e7cce073e5 0xb7bc001cf99c0e7c

def z111 : W := mkw 0x460000900a0b5850 0x08c0001201416b0a 0x3e0000f80f1ffc7e 0xe7c0001f01e3ff8f

def z112 : W := mkw 0x38604365c4b632e0 0x070c086cb896c65c 0x380000e7ccfe73e5 0x8700001cf99fce7c

def z113 : W := mkw 0x28400245400022a0 0x05080048a8000454 0x0000000700000381 0x00000000e0000070

def z114 : W := mkw 0x275d76fff0000000 0xe4ebaedffe000000 0x221e30fff0000000 0x0443c61ffe000000

def z115 : W := mkw 0x460120902a094810 0x08c0241205412902 0x5601f0183f1f8c1a 0x6ac03e0307e3f183

def z116 : W := mkw 0x67d1e8f4aa0b5850 0xecfa3d1e95416b0a 0x05e1c0e00c0e7000 0x00bc381c0181ce00

def z117 : W := mkw 0x91ba9d0005f48001 0x523753a000be9000 0xd5ffcf000cfe0000 0x3abff9e0019fc000

def z118 : W := mkw 0xd7bfbf0b5ffd8001 0x5af7f7e16bffb000 0xf7ffff1fffff8000 0x3effffe3fffff000

def z119 : W := mkw 0x000a150001708000 0x000142a0002e1000 0xd21e3f0003f18000 0x3a43c7e0007e3000

def z120 : W := mkw 0x060160b0a0000000 0x00c02c1614000000 0x6601f0f8f0000000 0x2cc03e1f1e000000

def z121 : W := mkw 0x460120000a0b5850 0x08c0240001416b0a 0x5e01f0000f1ffc7e 0xebc03e0001e3ff8f

def z122 : W := mkw 0xfffbfff5effffaf1 0x5fff7ffebdffff5e 0xffffffffffffffff 0xffffffffffffffff

def z123 : W := mkw 0x8176004e05c02702 0x302ec009c0b804e0 0xbdfe00e70ce07385 0x37bfc01ce19c0e70

def z124 : W := mkw 0x0006000a01400500 0x0000c001402800a0 0xba1e001f03e00f87 0x3743c003e07c01f0

def z125 : W := mkw 0x0000402080000000 0x0000080410000000 0x6401c0e0c0000000 0x2c80381c18000000

def z126 : W := mkw 0x000e170b517085a8 0x0001c2e16a2e10b5 0xe21e3f1ff0e00381 0x3c43c7e3fe1c0070

def z127 : W := mkw 0x0799fcb0a0000000 0x40f33f9614000000 0xe7fffff8f0000000 0x3cffffff1e000000

def z128 : W := mkw 0xd7b1a8000e8d0001 0x5af6350001d1a000 0x57e1f0000f1f8000 0x2afc3e0001e3f000

def z129 : W := mkw 0x400000000a094810 0x0800000001412902 0x0000000003018c1a 0x4000000000603183

def z130 : W := mkw 0x000e170b51708000 0x0001c2e16a2e1000 0xf21e3f1ff3f18000 0x3e43c7e3fe7e3000

def z131 : W := mkw 0x877200440fc02200 0x10ee400881f80440 0xbffe00e70fe07385 0x37ffc01ce1fc0e70

def z132 : W := mkw 0x00020100017085a8 0x00004020002e10b5 0x1800000003f18fff 0xc3000000007e31ff

def z133 : W := mkw 0x000a140001408000 0x0001428000281000 0x021e300003018000 0x0043c60000603000

def z134 : W := mkw 0x460f77bbfb7bddf8 0x08c1eef77f6f7bbf 0xfe1fffffffffffff 0xffc3ffffffffffff

def z135 : W := mkw 0x21de9f4f517085a8 0xe43bd3e9ea2e10b5 0xfbfe3f1ff3f18fff 0xff7fc7e3fe7e31ff

def z136 : W := mkw 0x28c0ca65c00232e0 0x0518194cb800465c 0xede1cfe7c00073e5 0xbdbc39fcf8000e7c

def z137 : W := mkw 0x3ffdfefff4863240 0xe7ffbfdffe90c648 0xe7fffffffc0e7000 0x3cffffffff81ce00

def z138 : W := mkw 0x460120902a0b5850 0x08c0241205416b0a 0x1a0030183f1ffc7e 0xc340060307e3ff8f

def z139 : W := mkw 0x004400de00000000 0x2008801bc0000000 0x200000ff00000000 0x0400001fe0000000

def z140 : W := mkw 0x8716009a0b404d02 0x30e2c013416809a0 0x021e001803000c02 0x0043c00300600180

def z141 : W := mkw 0x264562fff0000000 0xa4c8ac5ffe000000 0x6601f0fff0000000 0x2cc03e1ffe000000

def z142 : W := mkw 0x38c0cb65c03632e0 0x0718196cb806c65c 0x6801cfe7c01e73e5 0x8d0039fcf803ce7c

def z143 : W := mkw 0x5689fdb0aa3fd851 0x4ad13fb61547fb0a 0x7e01fff8ff1ffc7e 0xefc03fff1fe3ff8f

def z144 : W := mkw 0xd7b9bc000e8d0001 0x5af7378001d1a000 0xc7ffff000c0e0000 0x38ffffe00181c000

def z145 : W := mkw 0x460160b0aa0b5850 0x08c02c1615416b0a 0x0601f0f83f0ffc1a 0x40c03e1f07e1ff83

def z146 : W := mkw 0x0000000000000000 0x0000000000000000 0x7a003018f3118c7e 0xef4006031e62318f

def z147 : W := mkw 0x27ddfefff0000000 0xe4fbbfdffe000000 0xfffffffff3118c7e 0xfffffffffe62318f

def z148 : W := mkw 0xf7fdfefffe8d0001 0xfeffbfdfffd1a000 0xe7fffffffc0e0000 0x3cffffffff81c000

def z149 : W := mkw 0x877600de0fc06f02 0x30eec01bc1f80de0 0x07fe00f80f007c02 0x00ffc01f01e00f80

def z150 : W := mkw 0xd02000000e8d0001 0x1a04000001d1a000 0x000000000c0e0000 0x000000000181c000

def z151 : W := mkw 0x000c160b50000000 0x000182c16a000000 0x801e0f0700000000 0x1003c1e0e0000000

def z152 : W := mkw 0x400040b0aa0b5850 0x0800081615416b0a 0x380000f8ff1ffc7e 0xc700001f1fe3ff8f

def z153 : W := mkw 0xfff1e8648e8f3241 0x5ffe3d0c91d1e648 0x05e1c0e00c0e7000 0x00bc381c0181ce00

def z154 : W := mkw 0x460160208a0b1040 0x08c02c0411416208 0x7e01f0e0cf1ff064 0xafc03e1c19e3fe0c

def z155 : W := mkw 0xd02201000ffdef03 0x1a04402001ffbde0 0x180000000fffff87 0x0300000001fffff0

def z156 : W := mkw 0x877000d40e806a02 0x30ee001a81d00d40 0x3fe000f80f007c06 0x27fc001f01e00f80

def z157 : W := mkw 0x0004020b500005a8 0x000080416a0000b5 0x2800001ff0000fff 0xc5000003fe0001ff

def z158 : W := mkw 0xc00200000b498001 0x1800400001693000 0x0000000003018000 0x0000000000603000

def z159 : W := mkw 0x1020010004b40000 0x0204002000968000 0x100000000cfe0000 0x02000000019fc000

def z160 : W := mkw 0x8170004404802202 0x302e000880900440 0x01e0000000000000 0x003c000000000000

def z161 : W := mkw 0x27dffefff1400500 0xe4fbffdffe2800a0 0xfffffffff3e00f87 0x3ffffffffe7c01f0

def z162 : W := mkw 0x40016020aa0b5850 0x08002c0415416b0a 0x5801f000ff1ffc7e 0xcb003e001fe3ff8f

def z163 : W := mkw 0xd7bbfd208fff9041 0x5af77fa411fff208 0xffffffe0cffff064 0xbffffffc19fffe0c

def z164 : W := mkw 0x10a0c92084b61040 0x021419241096c208 0xfde1cfe0ccfe7064 0xbfbc39fc199fce0c

def z165 : W := mkw 0xd7f1a8d40e8d6a03 0x7afe351a81d1ad40 0x05e1c0e00c0e7000 0x00bc381c0181ce00

def z166 : W := mkw 0xa7f7e8feafc06f02 0xf4fefd1fd5f80de0 0xbfffc0ff0fe07f87 0x37fff81fe1fc0ff0

def z167 : W := mkw 0x460160b0aa0b5850 0x08c02c1615416b0a 0x0401c0e00c0e7000 0x0080381c0181ce00

def z168 : W := mkw 0x38e9ff65f4b632e0 0xc71d3fecbe96c65c 0xfde1ffe7fcfe73e5 0xbfbc3ffcff9fce7c

def z169 : W := mkw 0x00000100003000a0 0x0000002000060014 0x1800000000f003e5 0x83000000001e007c

def z170 : W := mkw 0xffffff6fdfffb7e9 0x5fffffedfbfff6fd 0xffffffffffffffff 0xffffffffffffffff

def z171 : W := mkw 0x071d369b70000000 0xe0e3a6d36e000000 0xe21e3f1ff0000000 0x3c43c7e3fe000000

def z172 : W := mkw 0xc71f349a0b49cd03 0x78e3e693416939a0 0x021e301803018c02 0x0043c60300603180

def z173 : W := mkw 0x000e170b517085a8 0x0001c2e16a2e10b5 0x801e0f0700e00381 0x1003c1e0e01c0070

def z174 : W := mkw 0x38ecdf6fd4b632e0 0x071d9bedfa96c65c 0xfffffffffcfe73e5 0xbfffffffff9fce7c

def z175 : W := mkw 0xfffbfd648fffb241 0x5fff7fac91fff648 0xd7ffffe00ffff000 0x3afffffc01fffe00

def z176 : W := mkw 0xd7bbbd000ffd8001 0x5af777a001ffb000 0xffffff18ffff8c7e 0xffffffe31ffff18f

def z177 : W := mkw 0x877600de0fc06f02 0x30eec01bc1f80de0 0x83fe001f03e00f83 0x107fc003e07c01f0

def z178 : W := mkw 0xc77760feafcb7f52 0x38eeec1fd5f96fea 0xfffff0ffffffffff 0xfffffe1fffffffff

def z179 : W := mkw 0x204e57fff17085a8 0xa409cafffe2e10b5 0xfa1e3ffff3f18fff 0xff43c7fffe7e31ff

def z180 : W := mkw 0x07ddbcde00000000 0x60fbb79bc0000000 0xe7ffffff00000000 0x3cffffffe0000000

def z181 : W := mkw 0x27d9fef5f0000000 0xe4fb3fdebe000000 0x45e1ffe0f0000000 0x08bc3ffc1e000000

def z182 : W := mkw 0x802e170b5ff0efaa 0x1005c2e16bfe1df5 0xfa1e3f1ffff1ffff 0xff43c7e3fffe3fff

def z183 : W := mkw 0x1822010005f6b7e8 0x0304402000bed6fd 0x180000000fffffff 0xc300000001ffffff

def z184 : W := mkw 0xd7b1e8b0ae8f5851 0x5af63d1615d1eb0a 0x7fe1f0f8ff1ffc7e 0xeffc3e1f1fe3ff8f

def z185 : W := mkw 0x0006030b417005a0 0x0000c061682e00b4 0xfa1e0f1fc3f00fe7 0xbf43c1e3f87e01fc

def z186 : W := mkw 0x1080890000340000 0x0210112000068000 0x4001cf00001e0000 0x080039e00003c000

def z187 : W := mkw 0x20ccde6fd0000000 0x04199bcdfa000000 0xe7fffffff0000000 0x3cfffffffe000000

def z188 : W := mkw 0x284442ffc0027fe2 0x2508885ff8004ffc 0x280000ffc0007fe7 0x8500001ff8000ffc

def z189 : W := mkw 0x060000900a004800 0x00c0001201400900 0x3e0000f80f007c06 0x27c0001f01e00f80

def z190 : W := mkw 0x27ddfffff03000a0 0xe4fbbffffe060014 0xfffffffff0f003e5 0xbffffffffe1e007c

def z191 : W := mkw 0x38ee9f4f55f4a7a8 0x071dd3e9eabe94f5 0x81fe0f0700e00381 0x103fc1e0e01c0070

def z192 : W := mkw 0x877600de0fc06f02 0x30eec01bc1f80de0 0xfffe30fffff1ffff 0xffffc61ffffe3fff

def z193 : W := mkw 0x460160b0aa0b5850 0x08c02c1615416b0a 0x2c01c0f8fc0e7c7e 0xc580381f1f81cf8f

def z194 : W := mkw 0x18a0890004b632e0 0x031411200096c65c 0xdde1cf000cfe73e5 0xbbbc39e0019fce7c

def z195 : W := mkw 0x875600de0b406f02 0x30eac01bc1680de0 0x2a1e00ff03007f87 0x0543c01fe0600ff0

def z196 : W := mkw 0x67dffffffb7bddf8 0xecfbffffff6f7bbf 0xffffffffffffffff 0xffffffffffffffff

def z197 : W := mkw 0x400e170b5b7bddf8 0x0801c2e16b6f7bbf 0xfa1e3f1fffffffff 0xff43c7e3ffffffff

def z198 : W := mkw 0x400000000a0b5850 0x0800000001416b0a 0x7a003018ff1ffc7e 0xef4006031fe3ff8f

def z199 : W := mkw 0x21dc9e4f50000000 0xe43b93c9ea000000 0xe3fe3f1ff0000000 0x3c7fc7e3fe000000

def z200 : W := mkw 0xd7bbbd000ffd8001 0x5af777a001ffb000 0x85ffcf000cee0000 0x10bff9e0019dc000

def z201 : W := mkw 0x38e0c86484863240 0x071c190c9090c648 0x7de1c0e0cc1e7064 0xafbc381c1983ce0c

def z202 : W := mkw 0x460120000a090000 0x08c0240001412000 0x7e01f018ff1f8c7e 0xefc03e031fe3f18f

def z203 : W := mkw 0x0601209020000000 0x00c0241204000000 0x0200301830000000 0x0040060306000000

def z204 : W := mkw 0x6089fe21f00b1050 0xcc113fc43e01620a 0x4001ff00f01f8078 0xc8003fe01e03f00f

def z205 : W := mkw 0x3880cb21c03610e0 0x071019643806c21c 0x4001cf00c01e0060 0x880039e01803c00c

def z206 : W := mkw 0x2844426fd00237e8 0x0508884dfa0046fd 0x280000fff0007fff 0xc500001ffe000fff

def z207 : W := mkw 0x460160b0aa0b5850 0x08c02c1615416b0a 0x3e01c0f80f0e7c06 0x27c0381f01e1cf80

def z208 : W := mkw 0x400000000a0b5850 0x0800000001416b0a 0x180000000f1ffc7e 0xc300000001e3ff8f

def z209 : W := mkw 0xd62361b0afffd851 0x1ac46c3615fffb0a 0x7e01f0f8fffffc7e 0xefc03e1f1fffff8f

def z210 : W := mkw 0xd7bbbd900ffdc801 0x5af777b201ffb900 0xfffffff80ffffc06 0x3fffffff01ffff80

def z211 : W := mkw 0xc77160f4ae8b7a52 0x38ee2c1e95d16f4a 0x05e1c0e00c0e7000 0x00bc381c0181ce00

def z212 : W := mkw 0x0000020140000000 0x0000004028000000 0xe0000f07c0000000 0x3c0001e0f8000000

def z213 : W := mkw 0x26c1eaf5e0000000 0x04d83d5ebc000000 0xe7e1fffff0000000 0x3cfc3ffffe000000

def z214 : W := mkw 0x3fddfffff03610e0 0xe7fbbffffe06c21c 0xe7fffffff01e0060 0xbcfffffffe03c00c

def z215 : W := mkw 0x00020100017085a8 0x00004020002e10b5 0x0000000000e00381 0x00000000001c0070

def z216 : W := mkw 0x0002010001708000 0x00004020002e1000 0x1000000003f18000 0x02000000007e3000

def z217 : W := mkw 0x079dbe0b50000000 0x40f3b7c16a000000 0xe7ffff1ff0000000 0x3cffffe3fe000000

def z218 : W := mkw 0xc71b34000b498001 0x58e3668001693000 0x021e300003018000 0x0043c60000603000

def z219 : W := mkw 0xd1bbbd0005fd8001 0x5a3777a000bfb000 0xc1ffff0000ff8000 0x183fffe0001ff000

def z220 : W := mkw 0x204040f4a0000000 0xa408081e94000000 0x000000e000000000 0x0000001c00000000

def z221 : W := mkw 0xf7fffffffffd8001 0xfeffffffffffb000 0xf7ffffffffff8000 0x3efffffffffff000

def z222 : W := mkw 0x38e0cbf5e4b67af0 0x071c197ebc96cf5e 0xfde1cffffcfe7fff 0xffbc39ffff9fcfff

def z223 : W := mkw 0xd7f7a8de0fcd6f03 0x7afef51bc1f9ade0 0xbfffc0ff0fee7f87 0x37fff81fe1fdcff0

def z224 : W := mkw 0x806600de0fc06f02 0x300cc01bc1f80de0 0x380000ff0fe07f87 0x0700001fe1fc0ff0

def z225 : W := mkw 0x3ffffffff5f6b7e8 0xe7fffffffebed6fd 0xffffffffffffffff 0xffffffffffffffff

def z226 : W := mkw 0x67d1e8f4aa0b5850 0xecfa3d1e95416b0a 0x7fe1f0f8ff1ffc7e 0xeffc3e1f1fe3ff8f

def z227 : W := mkw 0x060e179b5b70cda8 0x00c1c2f36b6e19b5 0xfe1e3ffffff1ffff 0xffc3c7fffffe3fff

def z228 : W := mkw 0x871e179b5b70cdaa 0x30e3c2f36b6e19b5 0xfa1e3f1ff3f18fff 0xff43c7e3fe7e31ff

def z229 : W := mkw 0xc71b34902b49c811 0x58e3669205693902 0x021e301833018c1a 0x4043c60306603183

def z230 : W := mkw 0x27ddfefff0025850 0xe4fbbfdffe004b0a 0xeffffffff0007c7e 0xfdfffffffe000f8f

def z231 : W := mkw 0x00081701503080a8 0x000102e02a061015 0x40003f00f0118078 0xc80007e01e02300f

def z232 : W := mkw 0x0000402080021040 0x0000080410004208 0x7e01f0f8ff1ffc7e 0xefc03e1f1fe3ff8f

def z233 : W := mkw 0x27ddfefff00005a8 0xe4fbbfdffe0000b5 0xeffffffff0000fff 0xfdfffffffe0001ff

def z234 : W := mkw 0x279dfebbf0000000 0xe4f3bfd77e000000 0x421fff18f0000000 0x0843ffe31e000000

def z235 : W := mkw 0x0006000a01400500 0x0000c001402800a0 0x801e000700e00381 0x1003c000e01c0070

def z236 : W := mkw 0x97b289000ff40000 0x12f6512001fe8000 0xd7ffcf000ffe0000 0x3afff9e001ffc000

def z237 : W := mkw 0x38e0cb65c4b632e0 0x071c196cb896c65c 0xffe1ffffffffffff 0xfffc3fffffffffff

def z238 : W := mkw 0x18000100003610e0 0x030000200006c21c 0x00000000001e0060 0x800000000003c00c

def z239 : W := mkw 0x78e9ff65c4bfb2e1 0x4f1d3fecb897f65c 0xfde1ffe7ccfff3e5 0xbfbc3ffcf99ffe7c

def z240 : W := mkw 0x877e17df5ff0efaa 0x30efc2fbebfe1df5 0xfffe3ffffff1ffff 0xffffc7fffffe3fff

def z241 : W := mkw 0x7881eb21e03f10f0 0x0f103d643c07e21e 0x4001ff00f01f8078 0xc8003fe01e03f00f

def z242 : W := mkw 0x00000201400000a0 0x0000004028000014 0x28000007c00003e5 0x85000000f800007c

def z243 : W := mkw 0x27d9fe65c0000000 0x44fb3fccb8000000 0xe7ffffe7c0000000 0x3cfffffcf8000000

def z244 : W := mkw 0x0000000000000000 0x0000000000000000 0xb800000700e00385 0x37000000e01c0070

def z245 : W := mkw 0x8022000005c02702 0x1004400000b804e0 0x0000000000e00381 0x00000000001c0070

def z246 : W := mkw 0xd82201000fffb2e1 0x1b04402001fff65c 0x180000000ffff3e5 0x8300000001fffe7c

def z247 : W := mkw 0x21dcdefff0000000 0xe43b9bdffe000000 0xa1fe0ffff0000000 0x143fc1fffe000000

def z248 : W := mkw 0x400000000a0b5850 0x0800000001416b0a 0x000000000c0e7000 0x000000000181ce00

def z249 : W := mkw 0x10aa9d0005f48000 0x021553a000be9000 0xd7ffff000fff8000 0x3affffe001fff000

def z250 : W := mkw 0xb7fffffff5f48001 0xf6fffffffebe9000 0xe7fffffff0e00000 0x3cfffffffe1c0000

def z251 : W := mkw 0x97fe9dde0ff4ef03 0x72ffd3bbc1fe9de0 0xbffe0fff0fe07f87 0x37ffc1ffe1fc0ff0

def z252 : W := mkw 0x060000900a004800 0x00c0001201400900 0x040000e00c007000 0x0080001c01800e00

def z253 : W := mkw 0x0154004e00000000 0x202a8009c0000000 0x81fe000700000000 0x103fc000e0000000

def z254 : W := mkw 0x460160b0a00b1050 0x08c02c161401620a 0x6601f0f8f01f8078 0xecc03e1f1e03f00f

def z255 : W := mkw 0x67ddfefff00b1050 0xecfbbfdffe01620a 0xe7fffffff01f8078 0xfcfffffffe03f00f

def z256 : W := mkw 0xa7fffefff5c02702 0xf4ffffdffeb804e0 0xe7fffffff0e00381 0x3cfffffffe1c0070

def z257 : W := mkw 0xd02201000fffd851 0x1a04402001fffb0a 0x180000000ffffc7e 0xc300000001ffff8f

def z258 : W := mkw 0x27ddbe4f50000000 0xe4fbb7c9ea000000 0xc7ffff0700000000 0x38ffffe0e0000000

def z259 : W := mkw 0x5089bf01503d80a9 0x4a1137e02a07b015 0x4001ff00f01f8078 0xc8003fe01e03f00f

def z260 : W := mkw 0x20c0ca65c0021040 0x0418194cb8004208 0xfde1cfe7cc1e7064 0xbfbc39fcf983ce0c

def z261 : W := mkw 0x0004030b503005a8 0x000080616a0600b5 0xf8000f1ff0f00fff 0xff0001e3fe1e01ff

def z262 : W := mkw 0x0004000a00000500 0x00008001400000a0 0x2800001f00000f87 0x05000003e00001f0

def z263 : W := mkw 0x20c4cafff0000000 0xa418995ffe000000 0xe5e1cffff0000000 0x3cbc39fffe000000

def z264 : W := mkw 0x21ddfe6ff0000000 0xe43bbfcdfe000000 0xc1ffff07f0000000 0x183fffe0fe000000

def z265 : W := mkw 0xd7bbbf014ffd80a1 0x5af777e029ffb014 0xffffff07cfff83e5 0xbfffffe0f9fff07c

def z266 : W := mkw 0x873200000fc06f02 0x10e6400001f80de0 0x9ffe00000fe07f87 0x33ffc00001fc0ff0

def z267 : W := mkw 0x000c140a10000000 0x0001828142000000 0x021e301830000000 0x0043c60306000000

def z268 : W := mkw 0x000a150001708000 0x000142a0002e1000 0x801e0f0000e00000 0x1003c1e0001c0000

def z269 : W := mkw 0x460977b1fa3bd8f8 0x08c12ef63f477b1f 0x7e01fff8ff1ffc7e 0xefc03fff1fe3ff8f

def z270 : W := mkw 0x3ffdfffff4b422a0 0xe7ffbffffe968454 0xe7fffffff0e00381 0x3cfffffffe1c0070

def z271 : W := mkw 0x877600de0fc06f02 0x30eec01bc1f80de0 0x85fe00e70ce07381 0x10bfc01ce19c0e70

def z272 : W := mkw 0x38e08b4544b422a0 0x071c1168a8968454 0xf9e00f07c0f003e5 0xbf3c01e0f81e007c

def z273 : W := mkw 0x802201000ff0efaa 0x1004402001fe1df5 0x180000000ff1ffff 0xc300000001fe3fff

def z274 : W := mkw 0x460f370b5b7985a8 0x08c1e6e16b6f30b5 0xfe1fff1fffff8fff 0xffc3ffe3fffff1ff

def z275 : W := mkw 0x38e0c86484863240 0x071c190c9090c648 0xbde1c0e70cee7385 0x37bc381ce19dce70

def z276 : W := mkw 0x3ff1e8f4a4863240 0xe7fe3d1e9490c648 0x05e1c0e00c0e7000 0x00bc381c0181ce00

def z277 : W := mkw 0x50000100003d8001 0x0a0000200007b000 0x00000000001f8000 0x000000000003f000

def z278 : W := mkw 0x1820030144b632e0 0x030400602896c65c 0xf8000f07ccfe73e5 0xbf0001e0f99fce7c

def z279 : W := mkw 0x000040b0a0025850 0x0000081614004b0a 0x000000e000007000 0x0000001c00000e00

def z280 : W := mkw 0xfffbbf454ffda2a1 0x5fff77e8a9ffb454 0xd7ffff070fff8381 0x3affffe0e1fff070

def z281 : W := mkw 0x460160b0aa0b5850 0x08c02c1615416b0a 0x1c01c0e00f1ffc7e 0xc380381c01e3ff8f

def z282 : W := mkw 0x4799fcb0aa0b5850 0x48f33f9615416b0a 0xfffffff8ff1ffc7e 0xffffffff1fe3ff8f

def z283 : W := mkw 0x27ddbedf70000000 0xe4fbb7dbee000000 0x83fe3f1f30000000 0x107fc7e3e6000000

def z284 : W := mkw 0x075c16df50000000 0x20eb82dbea000000 0xe7fe3ffff0000000 0x3cffc7fffe000000

def z285 : W := mkw 0x00016020a0000000 0x00002c0414000000 0x4001f000f0000000 0x08003e001e000000

def z286 : W := mkw 0x8776004e0fc02702 0x30eec009c1f804e0 0x97fe00070fe00381 0x32ffc000e1fc0070

def z287 : W := mkw 0x8176004e05c02702 0x302ec009c0b804e0 0xbbfe001f03e00f87 0x377fc003e07c01f0

def z288 : W := mkw 0x38e6cb6fc5f637e0 0x071cd96df8bec6fc 0xffffcfffcffe7fe7 0xbffff9fff9ffcffc

def z289 : W := mkw 0x91be9f0b55f485a9 0x5237d3e16abe90b5 0x81fe0f0700e00381 0x103fc1e0e01c0070

def z290 : W := mkw 0x7089ff21f03d8001 0xce113fe43e07b000 0x4001ff00f01f8000 0x08003fe01e03f000

def z291 : W := mkw 0x38e08b4544b632e0 0x071c1168a896c65c 0x99e00f070cfe73e5 0x933c01e0e19fce7c

def z292 : W := mkw 0x877e17df5ff0efaa 0x30efc2fbebfe1df5 0xbffe0fff0fe07f87 0x37ffc1ffe1fc0ff0

def z293 : W := mkw 0x27d5e8fea0000000 0xe4fabd1fd4000000 0xa7ffc0ff00000000 0x34fff81fe0000000

def z294 : W := mkw 0x208fff2bf17085a8 0xc411ffe57e2e10b5 0xfa1fff1ff3f18fff 0xff43ffe3fe7e31ff

def z295 : W := mkw 0x5799bd00003d8001 0x4af337a00007b000 0xc7ffff00001f8000 0x38ffffe00003f000

def z296 : W := mkw 0x0000000000000000 0x0000000000000000 0x62003018f0000000 0x2c4006031e000000

def z297 : W := mkw 0xa7fffffffff0efaa 0xf4fffffffffe1df5 0xfffffffffff1ffff 0xfffffffffffe3fff

def z298 : W := mkw 0x7ee1e8f4ae8f7a50 0x0fdc3d1e95d1ef4a 0x7fe1f0f8ff1ffc7e 0xeffc3e1f1fe3ff8f

def z299 : W := mkw 0x460b75b0ab7bd850 0x08c16eb6156f7b0a 0xfe1ffff8fffffc7e 0xffc3ffff1fffff8f

def z300 : W := mkw 0xfff1eb65cebf32e1 0x5ffe3d6cb9d7e65c 0xfde1cfe7ccfe73e5 0xbfbc39fcf99fce7c

def z301 : W := mkw 0x862200900fc06f02 0x10c4401201f80de0 0x3e0000f80fe07f87 0x27c0001f01fc0ff0

def z302 : W := mkw 0xd02e170b5ffd85a9 0x1a05c2e16bffb0b5 0xfa1e3f1fffff8fff 0xff43c7e3fffff1ff

def z303 : W := mkw 0xd7bbbf015ffd80a9 0x5af777e02bffb015 0xd7ffff00ffff8078 0xfaffffe01ffff00f

def z304 : W := mkw 0x182e170b55f6b7e8 0x0305c2e16abed6fd 0xfa1e3f1fffffffff 0xff43c7e3ffffffff

def z305 : W := mkw 0x0710000000000000 0x00e2000000000000 0x87fe000000000000 0x30ffc00000000000

def z306 : W := mkw 0x20004221f0000000 0x840008443e000000 0x00000000f0000000 0x000000001e000000

def z307 : W := mkw 0x0008160150000000 0x000102c02a000000 0x40003f00f0000000 0x080007e01e000000

def z308 : W := mkw 0x2840406480023240 0x0508080c90004648 0x000000e000007000 0x0000001c00000e00

def z309 : W := mkw 0x508bbd00017d8001 0x4a1177a0002fb000 0xd21fff0003ff8000 0x3a43ffe0007ff000

def z310 : W := mkw 0xc77720de2fc96f12 0x38eee41bc5f92de2 0xbffe30ff3fe1ff9f 0x77ffc61fe7fc3ff3

def z311 : W := mkw 0x20cdfefff0000000 0xe419bfdffe000000 0x6001fffff0000000 0x0c003ffffe000000

def z312 : W := mkw 0x060040b08a025840 0x00c0081611404b08 0x7e01c0f8cf1e7c66 0xafc0381f19e3cf8c

def z313 : W := mkw 0x060000000a000000 0x00c0000001400000 0x160000000f000000 0x22c0000001e00000

def z314 : W := mkw 0xd7bbbd000ffd85a9 0x5af777a001ffb0b5 0xdfffff000fff8fff 0xfbffffe001fff1ff

def z315 : W := mkw 0x000000000a004800 0x0000000001400900 0x180000000f007c06 0x0300000001e00f80

def z316 : W := mkw 0x400160b0a00b5850 0x08002c1614016b0a 0x6801f0f8f01ffc7e 0xcd003e1f1e03ff8f

def z317 : W := mkw 0x400201000b7bddf8 0x08004020016f7bbf 0x180000000fffffff 0xc300000001ffffff

def z318 : W := mkw 0xf7ffffffffffd851 0xfefffffffffffb0a 0xfffffffffffffc7e 0xffffffffffffff8f

def z319 : W := mkw 0xdfbbbd000fffb2e1 0x5bf777a001fff65c 0xdfffff000ffff3e5 0xbbffffe001fffe7c

def z320 : W := mkw 0x000e170b517085a8 0x0001c2e16a2e10b5 0xf81e0f07c0f003e5 0xbf03c1e0f81e007c

def z321 : W := mkw 0x28004221c00210e0 0x050008443800421c 0x00000000c0000060 0x800000001800000c

def z322 : W := mkw 0x27dc9edf50000000 0xe4fb93dbea000000 0xa7fe0fff00000000 0x34ffc1ffe0000000

def z323 : W := mkw 0x000e140a11408508 0x0001c281422810a1 0x7a1e3018f3118c7e 0xef43c6031e62318f

def z324 : W := mkw 0x2fddfefff00232e0 0xe5fbbfdffe00465c 0xeffffffff00073e5 0xbdfffffffe000e7c

def z325 : W := mkw 0xd7bbfdb0affd8001 0x5af77fb615ffb000 0xf7fffff8ffff8000 0x3effffff1ffff000

def z326 : W := mkw 0xc62360b0afcb7f52 0x18c46c1615f96fea 0x7e01f0f8ffffffff 0xefc03e1f1fffffff

def z327 : W := mkw 0xd7bbbc000fcd8001 0x5af7778001f9b000 0x07fff0000f0f8000 0x00fffe0001e1f000

def z328 : W := mkw 0x00081701503080a8 0x000102e02a061015 0x00000f0000000000 0x000001e000000000

def z329 : W := mkw 0x400040208a0b5850 0x0800080411416b0a 0x7c01c0e0cf1ffc7e 0xef80381c19e3ff8f

def z330 : W := mkw 0x39fcdf6fd4b632e0 0xe73f9bedfa96c65c 0xfdffcfe7ccfe73e5 0xbfbff9fcf99fce7c

def z331 : W := mkw 0xf7bbff21fffd8001 0xdef77fe43fffb000 0xd7ffff00ffff8000 0x3affffe01ffff000

def z332 : W := mkw 0xd7bbbd000ffd8001 0x5af777a001ffb000 0x83fe3f0003e18000 0x107fc7e0007c3000

def z333 : W := mkw 0xd73201000ffd8001 0x1ae6402001ffb000 0x97fe00000fff8000 0x32ffc00001fff000

def z334 : W := mkw 0x000a1500017085a8 0x000142a0002e10b5 0xda1e3f0003f18fff 0xfb43c7e0007e31ff

def z335 : W := mkw 0x460562bbfa0b5df8 0x08c0ac577f416bbf 0x7e01f0ffff1fffff 0xefc03e1fffe3ffff

def z336 : W := mkw 0xbffffffffff67fe2 0xf7fffffffffecffc 0xfffffffffffe7fe7 0xbfffffffffffcffc

def z337 : W := mkw 0x284042f5e0027af0 0x0508085ebc004f5e 0x280000fff0007fff 0xc500001ffe000fff

def z338 : W := mkw 0x1820000004863240 0x030400000090c648 0x000000000c0e7000 0x000000000181ce00

def z339 : W := mkw 0x38c0cb65c03610e0 0x0718196cb806c21c 0xe5e1cfe7c01e0060 0xbcbc39fcf803c00c

def z340 : W := mkw 0x0006030b517085a8 0x0000c0616a2e10b5 0x3800001ff3f18fff 0xc7000003fe7e31ff

def z341 : W := mkw 0x0060004404802200 0x000c000880900440 0x81e0000700e00381 0x103c0000e01c0070

def z342 : W := mkw 0x0000000000000000 0x0000000000000000 0x3c0000e00c007004 0x2780001c01800e00

def z343 : W := mkw 0x004e17df5170efaa 0x2009c2fbea2e1df5 0xfa1e3ffff3f1ffff 0xff43c7fffe7e3fff

def z344 : W := mkw 0x30e0cb65c4b40000 0x061c196cb8968000 0xf5e1cfe7ccfe0000 0x3ebc39fcf99fc000

def z345 : W := mkw 0x27ddfefff0021040 0xe4fbbfdffe004208 0xfffffffffc1e7064 0xbfffffffff83ce0c

def z346 : W := mkw 0x079dbc9a30000000 0xe0f3b79346000000 0xc7ffff1830000000 0x38ffffe306000000

def z347 : W := mkw 0x000040b0a0025850 0x0000081614004b0a 0x7c01c0f8fc1e7c7e 0xef80381f1f83cf8f

def z348 : W := mkw 0x0004000a00000000 0x0000800140000000 0xa21e001f00000000 0x3443c003e0000000

def z349 : W := mkw 0x0719340000000000 0x40e3268000000000 0x021e300000000000 0x0043c60000000000

def z350 : W := mkw 0x060160b0a0000000 0x00c02c1614000000 0x7e01f0f8f3118c7e 0xefc03e1f1e62318f

def z351 : W := mkw 0x9f7601de0ff67fe2 0x33eec03bc1fecffc 0xbffe00ff0ffe7fe7 0xb7ffc01fe1ffcffc

def z352 : W := mkw 0x8116000a01400502 0x3022c001402800a0 0x001e000000000000 0x0003c00000000000

def z353 : W := mkw 0xa7dffefffb404d02 0xf4fbffdfff6809a0 0xe7fffffff3000c02 0x3cfffffffe600180

def z354 : W := mkw 0xc77160f4ae8b7a52 0x38ee2c1e95d16f4a 0x7fe1f0f8ff1ffc7e 0xeffc3e1f1fe3ff8f

def z355 : W := mkw 0x877760feafc06f02 0x30eeec1fd5f80de0 0xfffff0ffffe07f87 0x3ffffe1ffffc0ff0

def z356 : W := mkw 0x1820412084b632e0 0x030408241096c65c 0x7c01c0e0ccfe73e5 0xaf80381c199fce7c

def z357 : W := mkw 0x87ffbcde0fc06f02 0x70fff79bc1f80de0 0xffffffff0fe07f87 0x3fffffffe1fc0ff0

def z358 : W := mkw 0xd7bbfd20afff9051 0x5af77fa415fff20a 0xd7ffff00ffff8078 0xfaffffe01ffff00f

def z359 : W := mkw 0x27dffffff1708000 0xe4fbfffffe2e1000 0xf7fffffff3f18000 0x3efffffffe7e3000

def z360 : W := mkw 0x0004009a30000000 0xa000801346000000 0x0000001830000000 0x0000000306000000

def z361 : W := mkw 0x2689feb1f0000000 0xc4d13fd63e000000 0x6601fff8f0000000 0x2cc03fff1e000000

def z362 : W := mkw 0x204442fff00005a8 0xa408885ffe0000b5 0x280000fff0000fff 0xc500001ffe0001ff

def z363 : W := mkw 0xd7ffbfdf5ffdefab 0x7afff7fbebffbdf5 0xffffffffffffffff 0xffffffffffffffff

def z364 : W := mkw 0x873000000e800000 0x10e6000001d00000 0x05e000000c000000 0x00bc000001800000

def z365 : W := mkw 0x38eadf65c5f6b2e0 0x071d5becb8bed65c 0xffffffe7cffff3e5 0xbffffffcf9fffe7c

def z366 : W := mkw 0x075400de0a004800 0x20ea801bc1400900 0xbffe00ff0f007c06 0x37ffc01fe1e00f80

def z367 : W := mkw 0x0000000000025850 0x0000000000004b0a 0x0800000000007c7e 0xc100000000000f8f

def z368 : W := mkw 0xd79bbd000b7d8001 0x5af377a0016fb000 0x421fff00031f8000 0x0843ffe00063f000

def z369 : W := mkw 0x38a0cb21c4b632e0 0x071419643896c65c 0x5801cf00ccfe73e5 0x8b0039e0199fce7c

def z370 : W := mkw 0x000e160b51400500 0x0001c2c16a2800a0 0xfa1e3f1ff3e00f87 0x3f43c7e3fe7c01f0

def z371 : W := mkw 0xb9f68b4f45f427a2 0x373ed169e8be84f4 0x81fe0f0700e00381 0x103fc1e0e01c0070

def z372 : W := mkw 0x460760baab4b5d50 0x08c0ec1755696baa 0xfe1ff0ffffffffff 0xffc3fe1fffffffff

def z373 : W := mkw 0xd7fbbdd40ffdea03 0x7aff77ba81ffbd40 0xd7ffffe00ffff000 0x3afffffc01fffe00

def z374 : W := mkw 0x000c160b50000000 0x000182c16a000000 0xfa1e3f1ff3118c7e 0xff43c7e3fe62318f

def z375 : W := mkw 0x38e4cbfff4b632e0 0xa71c997ffe96c65c 0xfde1cffffcfe73e5 0xbfbc39ffff9fce7c

def z376 : W := mkw 0x000e170b517085a8 0x0001c2e16a2e10b5 0xd21e3f0703f18381 0x3a43c7e0e07e3070

def z377 : W := mkw 0x004000d400006a02 0x2008001a80000d40 0x000000e000007000 0x0000001c00000e00

def z378 : W := mkw 0x10a08b0144b400a0 0x0214116028968014 0xfde1cf07ccfe03e5 0xbfbc39e0f99fc07c

def z379 : W := mkw 0x471d74baba0b5850 0xe8e3ae9757416b0a 0x7e1ff0f8ff1ffc7e 0xefc3fe1f1fe3ff8f

def z380 : W := mkw 0x006400de04806f02 0x200c801bc0900de0 0xbde000ff0ce07f87 0x37bc001fe19c0ff0

def z381 : W := mkw 0x0040004400000000 0x0008000880000000 0xa5e000e700000000 0x34bc001ce0000000

def z382 : W := mkw 0x6689feb1fa0b5850 0xccd13fd63f416b0a 0x7e01fff8ff1ffc7e 0xefc03fff1fe3ff8f

def z383 : W := mkw 0x3ff9ff65c4b632e0 0x47ff3fecb896c65c 0xffffffe7ccfe73e5 0xbffffffcf99fce7c

def z384 : W := mkw 0x38ee9f4f55f4a7a8 0x071dd3e9eabe94f5 0xfbfe3f1ff3f18fff 0xff7fc7e3fe7e31ff

def z385 : W := mkw 0x27fdfefff4802200 0xe4ffbfdffe900440 0xfffffffffce07385 0x3fffffffff9c0e70

def z386 : W := mkw 0x000e170b517085a8 0x0001c2e16a2e10b5 0xc01e3f07f0f183f9 0xd803c7e0fe1e307f

def z387 : W := mkw 0x3ee0cbf5ceb67ae0 0x07dc197eb9d6cf5c 0xffe1cfffcffe7fe7 0xbffc39fff9ffcffc

def z388 : W := mkw 0x27ddfefff0006f02 0xe4fbbfdffe000de0 0xeffffffff0007f87 0x3dfffffffe000ff0

def z389 : W := mkw 0x20c0cb65c03000a0 0x0418196cb8060014 0xfde1cfe7c0f003e5 0xbfbc39fcf81e007c

def z390 : W := mkw 0x800200000b404d02 0x10004000016809a0 0x0000000003000c02 0x0000000000600180

def z391 : W := mkw 0x56a1e9b0aebf5850 0x0ad43d3615d7eb0a 0xffe1fff8fffffc7e 0xfffc3fff1fffff8f

def z392 : W := mkw 0x508fbf0b517d85a9 0x4a11f7e16a2fb0b5 0xfa1fff1ff3ff8fff 0xff43ffe3fe7ff1ff

def z393 : W := mkw 0xf7fffffffffdef03 0xfeffffffffffbde0 0xffffffffffffff87 0x3ffffffffffffff0

def z394 : W := mkw 0xd7bbbd000ffdef03 0x5af777a001ffbde0 0xdfffff000fffff87 0x3bffffe001fffff0

def z395 : W := mkw 0x37fdfffff4b40000 0xe6ffbffffe968000 0xf7fffffffcfe0000 0x3effffffff9fc000

def z396 : W := mkw 0x000e170b517085a8 0x0001c2e16a2e10b5 0xba1e0f1f03e00f87 0x3743c1e3e07c01f0

def z397 : W := mkw 0x0000402080021040 0x0000080410004208 0x0401c0e00c0e7000 0x0080381c0181ce00

def z398 : W := mkw 0x0060034544b022a0 0x000c0068a8960454 0xfde00fe7ccf073e5 0xbfbc01fcf99e0e7c

def z399 : W := mkw 0x011c140a10000000 0xe023828142000000 0x001e000000000000 0x0003c00000000000

def z400 : W := mkw 0x00081701503080a8 0x000102e02a061015 0xf8003f07f0f183fd 0xff0007e0fe1e307f

def z401 : W := mkw 0x071f379b717085a8 0xe0e3e6f36e2e10b5 0xfa1e3f1ff3f18fff 0xff43c7e3fe7e31ff

def z402 : W := mkw 0x811a140001408001 0x5023428000281000 0x001e000000000000 0x0003c00000000000

def z403 : W := mkw 0x875600de0b404d02 0x30eac01bc16809a0 0xa7fe00ff03000c02 0x34ffc01fe0600180

def z404 : W := mkw 0x50a9bd0004bd8001 0x4a1537a00097b000 0xd5e1ff000cff8000 0x3abc3fe0019ff000

def z405 : W := mkw 0x000e170b517085a8 0x0001c2e16a2e10b5 0xa81e0f1ff0e00fff 0xd503c1e3fe1c01ff

def z406 : W := mkw 0xbff2cb65cff632e0 0x17fe596cb9fec65c 0xffffcfe7cffe73e5 0xbffff9fcf9ffce7c

def z407 : W := mkw 0x7ee1e8f4ae8f7a50 0x0fdc3d1e95d1ef4a 0x05e1c0e00c0e7000 0x00bc381c0181ce00

def z408 : W := mkw 0xc71760baab4b5d52 0x38e2ec1755696baa 0x7e1ff0f8ff1ffc7e 0xefc3fe1f1fe3ff8f

def z409 : W := mkw 0x10ae9f0b55f485a8 0x0215d3e16abe90b5 0xffffff1fffff8fff 0xffffffe3fffff1ff

def z410 : W := mkw 0x877400de0e806a02 0x30ee801bc1d00d40 0xa7fe00ff0c007000 0x34ffc01fe1800e00

def z411 : W := mkw 0x00000201500000a8 0x000000402a000015 0x00000000f0000078 0xc00000001e00000f

def z412 : W := mkw 0x400000000a090000 0x0800000001412000 0x100000000f1f8000 0x0200000001e3f000

def z413 : W := mkw 0x460120902a094810 0x08c0241205412902 0x7a003018f3118c7e 0xef4006031e62318f

def z414 : W := mkw 0x3880cb21c03610e0 0x071019643806c21c 0x7c01cfe0cc1e7064 0xaf8039fc1983ce0c

def z415 : W := mkw 0x000c170b503085a8 0x000182e16a0610b5 0x68003f1ff0118fff 0xcd0007e3fe0231ff

def z416 : W := mkw 0x000442bbf0025df8 0x000088577e004bbf 0x280000fff0007fff 0xc500001ffe000fff

def z417 : W := mkw 0x873a15000ff08000 0x10e742a001fe1000 0xd7fe3f000ff18000 0x3affc7e001fe3000

def z418 : W := mkw 0xd7bbbd000fffd851 0x5af777a001fffb0a 0xdfffff000ffffc7e 0xfbffffe001ffff8f

def z419 : W := mkw 0x21dcde6fd0000000 0xe43b9bcdfa000000 0xe5ffcfe7c0000000 0x3cbff9fcf8000000

def z420 : W := mkw 0xd7bbbd902ffdc811 0x5af777b205ffb902 0xd7ffff183fff8c1a 0x7affffe307fff183

def z421 : W := mkw 0xd7fffdfeafffff53 0x7affffbfd5ffffea 0xffffffffffffffff 0xffffffffffffffff

def z422 : W := mkw 0x3889ff21f03610e0 0xc7113fe43e06c21c 0x4001ff00f01e0060 0x88003fe01e03c00c

def z423 : W := mkw 0xc77600de0fcb7f52 0x38eec01bc1f96fea 0xbffe00ff0fffffff 0xf7ffc01fe1ffffff

def z424 : W := mkw 0x006e174f55f0a7a8 0x000dc2e9eabe14f5 0xfffe3ffffff1ffff 0xffffc7fffffe3fff

def z425 : W := mkw 0x91fe9d4e05f4a703 0x723fd3a9c0be94e0 0x81fe0f0700e00381 0x103fc1e0e01c0070

def z426 : W := mkw 0x27d1e8f4a0000000 0xe4fa3d1e94000000 0x67e1f0f8f0000000 0x2cfc3e1f1e000000

def z427 : W := mkw 0x060160b0aa004800 0x00c02c1615400900 0x7e01f0f8ff007c06 0x2fc03e1f1fe00f80

def z428 : W := mkw 0x0004000a10000508 0x00008001420000a1 0x0000001830000c1a 0x4000000306000183

def z429 : W := mkw 0x877200d40fc06a02 0x30ee401a81f80d40 0x97fe00e00fe07000 0x32ffc01c01fc0e00

def z430 : W := mkw 0x7e81ebb1ea3f58f0 0x0fd03d763d47eb1e 0x7e01fff8ff1ffc7e 0xefc03fff1fe3ff8f

def z431 : W := mkw 0x0711209020000000 0xe0e2241204000000 0x0000000000000000 0x0000000000000000

def z432 : W := mkw 0x78e0cb65cebf7af0 0x0f1c196cb9d7ef5e 0xfde1cfe7cfffffff 0xffbc39fcf9ffffff

def z433 : W := mkw 0xbffedfffdff6ffea 0x37ffdbfffbfedffd 0xffffffffffffffff 0xffffffffffffffff

def z434 : W := mkw 0x871000900a004802 0x30e2001201400900 0x0000000000000000 0x0000000000000000

def z435 : W := mkw 0x27d1eaf5e0000000 0xe4fa3d5ebc000000 0xe5e1cfe7c0000000 0x3cbc39fcf8000000

def z436 : W := mkw 0x4009340000098001 0x4801268000013000 0x0000300000018000 0x0000060000003000

def z437 : W := mkw 0x10a0880004840000 0x0214110000908000 0x05e1c0000c0e0000 0x00bc38000181c000

def z438 : W := mkw 0x460120000a090000 0x08c0240001412000 0x0401c0000c0e0000 0x008038000181c000

def z439 : W := mkw 0x00000301403000a0 0x0000006028060014 0xfa003f1ff3f18fff 0xff4007e3fe7e31ff

def z440 : W := mkw 0x060040b0aa025850 0x00c0081615404b0a 0x3e0000f8ff007c7e 0xe7c0001f1fe00f8f

def z441 : W := mkw 0x27d5eafff0000000 0xe4fabd5ffe000000 0x25e1c0fff0000000 0x04bc381ffe000000

def z442 : W := mkw 0xc73320000fc90000 0x18e6640001f92000 0xd7fff0000fff8000 0x3afffe0001fff000

def z443 : W := mkw 0x67ddfefffa090000 0xecfbbfdfff412000 0xf7ffffffff1f8000 0x3effffffffe3f000

def z444 : W := mkw 0xa7f1e8f4ae806a02 0xf4fe3d1e95d00d40 0x05e1c0e00c007000 0x00bc381c01800e00

def z445 : W := mkw 0x000e572bd17295e8 0x0001cae57a2e52bd 0xfe1fffffffffffff 0xffc3ffffffffffff

def z446 : W := mkw 0x460361b0ab7bddf8 0x08c06c36156f7bbf 0x7e01f0f8ffffffff 0xefc03e1f1fffffff

def z447 : W := mkw 0x01989c0000000000 0x4033138000000000 0x81fe0f0000000000 0x103fc1e000000000

def z448 : W := mkw 0x000e170b517085a8 0x0001c2e16a2e10b5 0x821e3f1f33e18f9b 0x5043c7e3e67c31f3

def z449 : W := mkw 0x8132000005c00000 0x1026400000b80000 0x81fe000000e00000 0x103fc000001c0000

def z450 : W := mkw 0x91be9f0b55f485a9 0x5237d3e16abe90b5 0xfbfe3f1ff3f18fff 0xff7fc7e3fe7e31ff

def z451 : W := mkw 0xa7fffeffffc00000 0xf4ffffdffff80000 0xf7ffffffffe00000 0x3efffffffffc0000

def z452 : W := mkw 0x284442fff00232e0 0xa508885ffe00465c 0x280000fff00073e5 0x8500001ffe000e7c

def z453 : W := mkw 0xf7f1e8f4ae8d0001 0xfefe3d1e95d1a000 0x05e1c0e00c0e0000 0x00bc381c0181c000

def z454 : W := mkw 0x28404265c00232e0 0x0508084cb800465c 0x7c01c0e7cc1e73e5 0xaf80381cf983ce7c

def z455 : W := mkw 0x0060004404802200 0x000c000880900440 0x05e000e00c007000 0x00bc001c01800e00

def z456 : W := mkw 0x0009340030000000 0xc001268006000000 0x0000300030000000 0x0000060006000000

def z457 : W := mkw 0x071f349a31408508 0xe0e3e693462810a1 0x021e301833018c1a 0x4043c60306603183

def z458 : W := mkw 0xe7fffeffffcb7f52 0xfcffffdffff96fea 0xffffffffffffffff 0xffffffffffffffff

def z459 : W := mkw 0x0606009a0b404d00 0x00c0c013416809a0 0xbe1e00ff0fe07f87 0x37c3c01fe1fc0ff0

def z460 : W := mkw 0xd7ffbdde0ffd8001 0x7afff7bbc1ffb000 0xf7ffffff0fff8000 0x3effffffe1fff000

def z461 : W := mkw 0x0008150000308000 0x000102a000061000 0x40003f0000118000 0x080007e000023000

def z462 : W := mkw 0x67ddfefffa0b5850 0xecfbbfdfff416b0a 0xe7fffffffc0e7000 0x3cffffffff81ce00

def z463 : W := mkw 0x877400de0e806f02 0x30ee801bc1d00de0 0x2de000ff0c007f87 0x05bc001fe1800ff0

def z464 : W := mkw 0x3880c82080061040 0x071019041000c208 0x0001c000000e0000 0x000038000001c000

def z465 : W := mkw 0x38e0ca65c48632e0 0x071c194cb890c65c 0x2de1c0e7cc0e73e5 0x85bc381cf981ce7c

def z466 : W := mkw 0xc79bbc000b498001 0x58f3778001693000 0xc7ffff0003018000 0x38ffffe000603000

def z467 : W := mkw 0xb1fe9f4f55f48001 0xf63fd3e9eabe9000 0x81fe0f0700e00000 0x103fc1e0e01c0000

def z468 : W := mkw 0x079bbd0001708000 0x40f377a0002e1000 0xd7ffff0003f18000 0x3affffe0007e3000

def z469 : W := mkw 0x2044024f50000000 0xa4088049ea000000 0x0000000700000000 0x00000000e0000000

def z470 : W := mkw 0xa1fe9e4f55c02702 0xf43fd3c9eab804e0 0x81fe0f0700e00381 0x103fc1e0e01c0070

def z471 : W := mkw 0x27ddfefffa004800 0xe4fbbfdfff400900 0xffffffffff007c06 0x3fffffffffe00f80

def z472 : W := mkw 0x817e174f55f0a7aa 0x302fc2e9eabe14f5 0xfbfe3f1ff3f18fff 0xff7fc7e3fe7e31ff

def z473 : W := mkw 0x877602df5fc06faa 0x30eec05bebf80df5 0xbffe00ffffe07fff 0xf7ffc01ffffc0fff

def z474 : W := mkw 0x0044004e00002702 0x20088009c00004e0 0x0000000700000381 0x00000000e0000070

def z475 : W := mkw 0x38e0c96484b632e0 0x071c192c9096c65c 0x1de1c0e00cfe73e5 0x83bc381c019fce7c

def z476 : W := mkw 0x060000900a004800 0x00c0001201400900 0x7e0030f8ff11fc7e 0xefc0061f1fe23f8f

def z477 : W := mkw 0x0080880000000000 0x0010110000000000 0xc5e1cf0000000000 0x38bc39e000000000

def z478 : W := mkw 0x1820010004b422a0 0x0304002000968454 0x0000000000e00381 0x00000000001c0070

def z479 : W := mkw 0x38e0cb65c4b632e0 0x071c196cb896c65c 0xc1e1cf07c0fe03e1 0x983c39e0f81fc07c

def z480 : W := mkw 0xc73360b0afcb5850 0x18e66c1615f96b0a 0xfffff0f8fffffc7e 0xfffffe1f1fffff8f

def z481 : W := mkw 0x877200d40fc06f02 0x30ee401a81f80de0 0x1de000e00fe07f87 0x03bc001c01fc0ff0

def z482 : W := mkw 0x38e4cbffc4b67fe2 0x271c997ff896cffc 0xfde1cfffccfe7fe7 0xbfbc39fff99fcffc

def z483 : W := mkw 0x000e140a11408508 0x0001c281422810a1 0x001e000000000000 0x0003c00000000000

def z484 : W := mkw 0x27d4caffc0000000 0x24fa995ff8000000 0xe7ffcfffc0000000 0x3cfff9fff8000000

def z485 : W := mkw 0x000e57bbf172ddf8 0x0001caf77e2e5bbf 0xfa1e3ffff3f1ffff 0xff43c7fffe7e3fff

def z486 : W := mkw 0x460f349a3b49cd18 0x08c1e693476939a3 0x021e301833018c1a 0x4043c60306603183

def z487 : W := mkw 0x8736000a0fc00500 0x10e6c00141f800a0 0xbffe001f0fe00f87 0x37ffc003e1fc01f0

def z488 : W := mkw 0xc71f349a3b498001 0xf8e3e69347693000 0x021e301833018000 0x0043c60306603000

def z489 : W := mkw 0x000c170b503080a8 0x000182e16a061015 0xe21e3f1ff0118078 0xfc43c7e3fe02300f

def z490 : W := mkw 0x877e16df5fc06f02 0x30efc2dbebf80de0 0xfffe3fffffe07f87 0x3fffc7fffffc0ff0

def z491 : W := mkw 0x8736009a0fc06f02 0x30e6c01341f80de0 0x1a1e00180fe07f87 0x0343c00301fc0ff0

def z492 : W := mkw 0x7ffdfffffebf7af0 0xefffbfffffd7ef5e 0xffffffffffffffff 0xffffffffffffffff

def z493 : W := mkw 0xd7b9bd000ebd8001 0x5af737a001d7b000 0x45e1ff000c1f8000 0x08bc3fe00183f000

def z494 : W := mkw 0x17b9bd0004b40000 0x42f737a000968000 0xd7ffff000cfe0000 0x3affffe0019fc000

def z495 : W := mkw 0xc71b34000b498001 0x58e3668001693000 0x561ff0000f1f8000 0x2ac3fe0001e3f000

def z496 : W := mkw 0x075d34de30000000 0xe0eba69bc6000000 0xa7fe30ff30000000 0x34ffc61fe6000000

def z497 : W := mkw 0x000a1701417080a0 0x000142e0282e1014 0xfa1e3f07c3f183e5 0xbf43c7e0f87e307c

def z498 : W := mkw 0x8176004e0fc06f02 0x302ec009c1f80de0 0x99fe00070fe07f87 0x133fc000e1fc0ff0

def z499 : W := mkw 0x4001200020090010 0x0800240004012002 0x0000300030018018 0x4000060006003003

def z500 : W := mkw 0xb9fa9f4545f4a2a1 0x573f53e8a8be9454 0x81fe0f0700e00381 0x103fc1e0e01c0070

def z501 : W := mkw 0x20c08a4540000000 0x04181148a8000000 0x81e00f0700000000 0x103c01e0e0000000

def z502 : W := mkw 0x075e17df517085a8 0x20ebc2fbea2e10b5 0xfffe3ffff3f18fff 0xffffc7fffe7e31ff

def z503 : W := mkw 0x2081e820a0000000 0xc4103d0414000000 0x0001c00000000000 0x0000380000000000

def z504 : W := mkw 0x27ddfefff0000000 0xe4fbbfdffe000000 0x85ffcfe700000000 0x10bff9fce0000000

def z505 : W := mkw 0x28404365c03232e0 0x0508086cb806465c 0xf8000fe7c0f073e5 0xbf0001fcf81e0e7c

def z506 : W := mkw 0x877600de05c02702 0x30eec01bc0b804e0 0xa7fe00ff00e00381 0x34ffc01fe01c0070

def z507 : W := mkw 0xc71f370b5b7985a9 0x58e3e6e16b6f30b5 0xfa1e3f1ff3f18fff 0xff43c7e3fe7e31ff

def z508 : W := mkw 0x0002000001400000 0x0000400000280000 0x921e000003e00000 0x3243c000007c0000

def z509 : W := mkw 0xbff0cbf5ceb67ae2 0x37fe197eb9d6cf5c 0xfde1cfe7ccfe73e5 0xbfbc39fcf99fce7c

def z510 : W := mkw 0x000e150a01708500 0x0001c2a1402e10a0 0xfa1e3f1f03f18f87 0x3f43c7e3e07e31f0

def z511 : W := mkw 0x460f74babb4bdd58 0x08c1ee9757697bab 0x7e1ff0f8ff1ffc7e 0xefc3fe1f1fe3ff8f

def z512 : W := mkw 0x39fc9f4f54b422a0 0xe73f93e9ea968454 0x81fe0f0700e00381 0x103fc1e0e01c0070

def z513 : W := mkw 0x8736009a0fc04d02 0x30e6c01341f809a0 0x97fe00180fe00c02 0x32ffc00301fc0180

def z514 : W := mkw 0x004402df50006faa 0x2008805bea000df5 0x280000fff0007fff 0xc500001ffe000fff

def z515 : W := mkw 0x0089bc0000000000 0x4011378000000000 0x4001ff0000000000 0x08003fe000000000

def z516 : W := mkw 0x38e0ca65c4863240 0x071c194cb890c648 0xe5e1cfe7cc0e7000 0x3cbc39fcf981ce00

def z517 : W := mkw 0x0000402080021040 0x0000080410004208 0x4001c000c01e0060 0x880038001803c00c

def z518 : W := mkw 0x0006000a01400500 0x0000c001402800a0 0x021e001803000c02 0x0043c00300600180

def z519 : W := mkw 0x38e0cb65c4b632e0 0x071c196cb896c65c 0xa9e00fe7c0e073e5 0x953c01fcf81c0e7c

def z520 : W := mkw 0x0000000000000000 0x0000000000000000 0x40003000f0118078 0xc80006001e02300f

def z521 : W := mkw 0x8716009a0b404d02 0x30e2c013416809a0 0x3e1e00f80f007c06 0x27c3c01f01e00f80

def z522 : W := mkw 0x075000d400000000 0x20ea001a80000000 0x05e000e000000000 0x00bc001c00000000

def z523 : W := mkw 0x38e0c96484b63240 0x071c192c9096c648 0xd5e1cfe00cfe7000 0x3abc39fc019fce00

def z524 : W := mkw 0xc71b74b0ab4bd851 0x58e36e9615697b0a 0x7e1ff0f8ff1ffc7e 0xefc3fe1f1fe3ff8f

def z525 : W := mkw 0x0000000000000000 0x0000000000000000 0x3a00001803000c06 0x2740000300600180

def z526 : W := mkw 0xc02200000fcb7f52 0x1804400001f96fea 0x180000000fffffff 0xc300000001ffffff

def z527 : W := mkw 0x78e1eb65e4bf32f0 0x0f1c3d6cbc97e65e 0xfde1ffe7fcfff3fd 0xffbc3ffcff9ffe7f

def z528 : W := mkw 0x2799fe21f0000000 0xc4f33fc43e000000 0xc7ffff00f0000000 0x38ffffe01e000000

def z529 : W := mkw 0xd73b35000ffd8001 0x5ae766a001ffb000 0x121e30000fff8000 0x0243c60001fff000

def z530 : W := mkw 0x0601200000000000 0x00c0240000000000 0x4601f00000000000 0x28c03e0000000000

def z531 : W := mkw 0x475560feaa0b5850 0x28eaac1fd5416b0a 0xfffff0ffff1ffc7e 0xfffffe1fffe3ff8f

def z532 : W := mkw 0x38e08b4544b422a0 0x071c1168a8968454 0xd5e1cf070cfe0381 0x3abc39e0e19fc070

def z533 : W := mkw 0x66c1eaf5ea0b5850 0x0cd83d5ebd416b0a 0xffe1ffffff1ffc7e 0xfffc3fffffe3ff8f

def z534 : W := mkw 0x0000000000000000 0x0000000000000000 0x28000018f0000c7e 0xc50000031e00018f

def z535 : W := mkw 0x00000100003080a8 0x0000002000061015 0x0000000000118078 0xc00000000002300f

def z536 : W := mkw 0xd7fbbd440ffda201 0x5aff77a881ffb440 0xffffffe70ffff385 0x3ffffffce1fffe70

def z537 : W := mkw 0xd7ffbd4e0ffda703 0x7afff7a9c1ffb4e0 0xd7ffff070fff8381 0x3affffe0e1fff070

def z538 : W := mkw 0x077400de04802200 0x20ee801bc0900440 0xbffe00ff0ce07385 0x37ffc01fe19c0e70

def z539 : W := mkw 0xd77601de0ffdef03 0x3aeec03bc1ffbde0 0xbffe00ff0fffff87 0x37ffc01fe1fffff0

def z540 : W := mkw 0x0000000000006f02 0x0000000000000de0 0x0800000000007f87 0x0100000000000ff0

def z541 : W := mkw 0x4001200000090000 0x0800240000012000 0x4001f000001f8000 0x08003e000003f000

def z542 : W := mkw 0x5e2161b0aebf7af0 0x0bc42c3615d7ef5e 0x7e01f0f8ffffffff 0xefc03e1f1fffffff

def z543 : W := mkw 0xd7bfbd9a0ffdcd03 0x7af7f7b341ffb9a0 0xd7ffff180fff8c02 0x3affffe301fff180

def z544 : W := mkw 0x3ff1ebf5e4b632e0 0xe7fe3d7ebc96c65c 0xfde1cfe7ccfe73e5 0xbfbc39fcf99fce7c

def z545 : W := mkw 0x060d76bbf0000000 0x00c1aed77e000000 0xe61ffffff0000000 0x3cc3fffffe000000

def z546 : W := mkw 0x38e8df65d4b6b2e8 0x071d1becba96d65d 0xfde1ffe7fcfff3fd 0xffbc3ffcff9ffe7f

def z547 : W := mkw 0x802000000e806a02 0x1004000001d00d40 0x000000000c007000 0x0000000001800e00

def z548 : W := mkw 0x817e174f55f0a7aa 0x302fc2e9eabe14f5 0x81fe0f0700e00381 0x103fc1e0e01c0070

def z549 : W := mkw 0xc71f340a1b498509 0x58e3e681436930a1 0x021e301833018c1a 0x4043c60306603183

def z550 : W := mkw 0xbff0c8f48e867a42 0x37fe191e91d0cf48 0x05e1c0e00c0e7000 0x00bc381c0181ce00

def z551 : W := mkw 0x004600de01406f02 0x2008c01bc0280de0 0xba1e00ff03e07f87 0x3743c01fe07c0ff0

def z552 : W := mkw 0x3ff4cbffc4b632e0 0x27fe997ff896c65c 0xffffcfffccfe73e5 0xbffff9fff99fce7c

def z553 : W := mkw 0x0040004400002200 0x0008000880000440 0x280000e700007385 0x0500001ce0000e70

def z554 : W := mkw 0x0008140000000000 0x0001028000000000 0xc21e3f0000000000 0x3843c7e000000000

def z555 : W := mkw 0x7ee1ebf5eebf7af0 0x0fdc3d7ebdd7ef5e 0xfde1cfe7ccfe73e5 0xbfbc39fcf99fce7c

def z556 : W := mkw 0x877f34de3fc06f02 0xf0efe69bc7f80de0 0xbffe30ff3fe07f87 0x37ffc61fe7fc0ff0

def z557 : W := mkw 0xffbbff21cfff90e1 0x5ff77fe439fff21c 0xd7ffff00cfff8060 0xbaffffe019fff00c

def z558 : W := mkw 0x0004020b50000000 0x000080416a000000 0x2000001ff0000000 0x04000003fe000000

def z559 : W := mkw 0x91b0880004840001 0x5236110000908000 0x01e0000000000000 0x003c000000000000

def z560 : W := mkw 0xd02a15000ffd8001 0x1a0542a001ffb000 0xd21e3f000fff8000 0x3a43c7e001fff000

def z561 : W := mkw 0x20cedf6fd17085a8 0x0419dbedfa2e10b5 0xfffffffff3f18fff 0xfffffffffe7e31ff

def z562 : W := mkw 0x0714009a00000000 0x20e2801340000000 0x021e001800000000 0x0043c00300000000

def z563 : W := mkw 0x460160b0aa094810 0x08c02c1615412902 0x6601f0f8f3018c1a 0x6cc03e1f1e603183

def z564 : W := mkw 0x0006000a01400500 0x0000c001402800a0 0xfa1e301ff3f18fff 0xff43c603fe7e31ff

def z565 : W := mkw 0xa7f6caffcfc06f02 0x34fed95ff9f80de0 0xffffcfffcfe07f87 0x3ffff9fff9fc0ff0

def z566 : W := mkw 0x582001000ebf7af0 0x0b04002001d7ef5e 0x180000000fffffff 0xc300000001ffffff

def z567 : W := mkw 0x00000301403000a0 0x0000006028060014 0x80000f0700e00381 0x100001e0e01c0070

def z568 : W := mkw 0x460160b0aa0b5850 0x08c02c1615416b0a 0x4401f0e0fc1ff078 0xc8803e1c1f83fe0f

def z569 : W := mkw 0x0000000000000000 0x0000000000000000 0x0200301833018c1a 0x4040060306603183

def z570 : W := mkw 0x38e08b4544b422a0 0x071c1168a8968454 0xbde00fe70ce07385 0x37bc01fce19c0e70

def z571 : W := mkw 0xfff7ebffefff7ff2 0x3ffefd7ffdffeffe 0xffffffffffffffff 0xffffffffffffffff

def z572 : W := mkw 0x97ba9d000ff48001 0x52f753a001fe9000 0x97fe0f000fe00000 0x32ffc1e001fc0000

def z573 : W := mkw 0x464560feaa0b7f52 0x28c8ac1fd5416fea 0x7e01f0ffff1fffff 0xefc03e1fffe3ffff

def z574 : W := mkw 0x460160b0aa0b5850 0x08c02c1615416b0a 0x5601f0e00f1ff000 0x2ac03e1c01e3fe00

def z575 : W := mkw 0x460160b0aa0b5850 0x08c02c1615416b0a 0x4201f018f31f8c7a 0xc8403e031e63f18f

def z576 : W := mkw 0x460160b0aa0b5850 0x08c02c1615416b0a 0x2a0030f8f301fc7e 0xc540061f1e603f8f

def z577 : W := mkw 0x066000d40e806a00 0x00cc001a81d00d40 0xbfe000ff0fe07f87 0x37fc001fe1fc0ff0

def z578 : W := mkw 0x0002000001400500 0x00004000002800a0 0x1800000003e00f87 0x03000000007c01f0

def z579 : W := mkw 0x91ba9d0005f48001 0x523753a000be9000 0xd3fe3f0003f18000 0x3a7fc7e0007e3000

def z580 : W := mkw 0x0006010a017085a8 0x0000c021402e10b5 0xba1e001f03f18fff 0xf743c003e07e31ff

def z581 : W := mkw 0x10a0890004b40000 0x0214112000968000 0x81e00f0000e00000 0x103c01e0001c0000

def z582 : W := mkw 0x38eedf6fd5f6b7e8 0x071ddbedfabed6fd 0xfdffcfe7ccfe73e5 0xbfbff9fcf99fce7c

def z583 : W := mkw 0xa7fdfefffe806a02 0xf4ffbfdfffd00d40 0xe7fffffffc007000 0x3cffffffff800e00

def z584 : W := mkw 0x10889d0000348001 0x421113a000069000 0x00000f0000000000 0x000001e000000000

def z585 : W := mkw 0x20c0c86480000000 0x0418190c90000000 0x05e1c0e000000000 0x00bc381c00000000

def z586 : W := mkw 0x000e170b517085a8 0x0001c2e16a2e10b5 0x981e0f0703f18fff 0xd303c1e0e07e31ff

def z587 : W := mkw 0x873200900fc04800 0x10e6401201f80900 0xbffe00f80fe07c06 0x37ffc01f01fc0f80

def z588 : W := mkw 0xc77760feafcb7f52 0x38eeec1fd5f96fea 0xbfffc0ff0fee7f87 0x37fff81fe1fdcff0

def z589 : W := mkw 0x284e576fd172b7e8 0x0509caedfa2e56fd 0xfa1e3ffff3f1ffff 0xff43c7fffe7e3fff

def z590 : W := mkw 0x060160b0a0021040 0x00c02c1614004208 0x7e01f0f8fc1e7064 0xafc03e1f1f83ce0c

def z591 : W := mkw 0x075560fea0000000 0x20eaac1fd4000000 0xe7fff0fff0000000 0x3cfffe1ffe000000

def z592 : W := mkw 0x7ee1eb65cebf32e0 0x0fdc3d6cb9d7e65c 0xffe1ffe7cffff3e5 0xbffc3ffcf9fffe7c

def z593 : W := mkw 0x0020000004800000 0x0004000000900000 0x95e000000ce00000 0x32bc0000019c0000

def z594 : W := mkw 0xf7fffffffffd85a9 0xfeffffffffffb0b5 0xffffffffffff8fff 0xfffffffffffff1ff

def z595 : W := mkw 0x877603df4ff06fa2 0x30eec07be9fe0df4 0xfffe0fffcff07fe7 0xbfffc1fff9fe0ffc

def z596 : W := mkw 0x460120902a094810 0x08c0241205412902 0x0000000000000000 0x0000000000000000

def z597 : W := mkw 0x877600de0fc00000 0x30eec01bc1f80000 0xb7fe00ff0fe00000 0x36ffc01fe1fc0000

def z598 : W := mkw 0x664562fffa0b5850 0xacc8ac5fff416b0a 0x7e01f0ffff1ffc7e 0xefc03e1fffe3ff8f

def z599 : W := mkw 0xffffffffcfffffe3 0x7ffffffff9fffffc 0xffffffffcfffffe7 0xbffffffff9fffffc

def z600 : W := mkw 0x0006020b514005a8 0x0000c0416a2800b5 0xba1e001ff3e00fff 0xf743c003fe7c01ff

def z601 : W := mkw 0xd7bfffbbffffddf9 0x5af7fff77ffffbbf 0xffffffffffffffff 0xffffffffffffffff

def z602 : W := mkw 0xf7fbfdf4affd8001 0xfeff7fbe95ffb000 0xd7ffffe00fff8000 0x3afffffc01fff000

def z603 : W := mkw 0x460120902a094810 0x08c0241205412902 0x3e0030f83f01fc1e 0x67c0061f07e03f83

def z604 : W := mkw 0xc73b34000fc98001 0x58e7668001f93000 0x97fe30000fe18000 0x32ffc60001fc3000

def z605 : W := mkw 0xd7bbfdb0afffd851 0x5af77fb615fffb0a 0xd7ffffe00ffff000 0x3afffffc01fffe00

def z606 : W := mkw 0x00020301417085a8 0x00004060282e10b5 0xf8000f07c3f18fff 0xff0001e0f87e31ff

def z607 : W := mkw 0x0004020b500005a8 0x000080416a0000b5 0x7a00301ff3118fff 0xef400603fe6231ff

def z608 : W := mkw 0x0066004e05c02700 0x000cc009c0b804e0 0xbffe00ff0fe07f87 0x37ffc01fe1fc0ff0

def z609 : W := mkw 0x000040b0a0000000 0x0000081614000000 0x200000f8f0000000 0x0400001f1e000000

def z610 : W := mkw 0xc71120000a090001 0x58e2240001412000 0x0000000000000000 0x0000000000000000

def z611 : W := mkw 0x204c56fff0000000 0xa4098adffe000000 0xe21e3ffff0000000 0x3c43c7fffe000000

def z612 : W := mkw 0x0020000004802200 0x0004000000900440 0x180000000ce07385 0x03000000019c0e70

def z613 : W := mkw 0x000a1701517080a8 0x000142e02a2e1015 0xd21e3f00f3f18078 0xfa43c7e01e7e300f

def z614 : W := mkw 0x0000000000000000 0x0000000000000000 0x78000000c0100064 0xaf0000001802000c

def z615 : W := mkw 0x877e15de0ff0ef02 0x30efc2bbc1fe1de0 0xfffe3fff0ff1ff87 0x3fffc7ffe1fe3ff0

def z616 : W := mkw 0x20889e0150000000 0xc41113c02a000000 0x00000f0000000000 0x000001e000000000

def z617 : W := mkw 0x20e0ca65c4802200 0x041c194cb8900440 0xfde1cfe7cce07385 0x3fbc39fcf99c0e70

def z618 : W := mkw 0x21de9f4f517085a8 0xe43bd3e9ea2e10b5 0x81fe0f0700e00381 0x103fc1e0e01c0070

def z619 : W := mkw 0xd7bfbd9a3ffd8001 0xfaf7f7b347ffb000 0xd7ffff183fff8000 0x3affffe307fff000

def z620 : W := mkw 0x460160b0aa090000 0x08c02c1615412000 0x7601f0f8ff1f8000 0x2ec03e1f1fe3f000

def z621 : W := mkw 0x5089fd20a03f9051 0x4a113fa41407f20a 0x4001ff00f01f8078 0xc8003fe01e03f00f

def z622 : W := mkw 0x3880cb21c03610e0 0x071019643806c21c 0xf801cf07c0fe03e5 0xbf0039e0f81fc07c

def z623 : W := mkw 0x060160b0a0025850 0x00c02c1614004b0a 0x6e01f0f8f0007c7e 0xedc03e1f1e000f8f

def z624 : W := mkw 0x460f379b7b79cdb8 0x08c1e6f36f6f39b7 0xfa1e3f1ff3f18fff 0xff43c7e3fe7e31ff

def z625 : W := mkw 0x460120000a090000 0x08c0240001412000 0x0200300003018000 0x0040060000603000

def z626 : W := mkw 0x873e170b5ff085a8 0x10e7c2e16bfe10b5 0xfffe3f1ffff18fff 0xffffc7e3fffe31ff

def z627 : W := mkw 0x000e170b517085a8 0x0001c2e16a2e10b5 0x421e3f18f3118c7a 0xc843c7e31e62318f

def z628 : W := mkw 0x000e150a11708508 0x0001c2a1422e10a1 0xd21e3f1833f18c1a 0x7a43c7e3067e3183

def z629 : W := mkw 0x877e14de1fc0ef0a 0x30efc29bc3f81de1 0xbffe30ff3fe1ff9f 0x77ffc61fe7fc3ff3

def z630 : W := mkw 0x38e4cb6fd4b637e8 0x071c996dfa96c6fd 0xfde1cffffcfe7fff 0xffbc39ffff9fcfff

def z631 : W := mkw 0x38e2cb65c5f6b7e8 0x071c596cb8bed6fd 0xfde1cfe7cfffffff 0xffbc39fcf9ffffff

def z632 : W := mkw 0xc71b35000b798001 0x58e366a0016f3000 0xd21e3f0003f18000 0x3a43c7e0007e3000

def z633 : W := mkw 0xb9f6cb6fc5f637e2 0x373ed96df8bec6fc 0xfdffcfe7ccfe73e5 0xbfbff9fcf99fce7c

def z634 : W := mkw 0xd7b3a9000ffd8001 0x5af6752001ffb000 0x15e1c0000fff8000 0x02bc380001fff000

def z635 : W := mkw 0x27dffefff1408508 0xe4fbffdffe2810a1 0xe7fffffff3018c1a 0x7cfffffffe603183

def z636 : W := mkw 0x806200440fc06f02 0x100c400881f80de0 0xbde000e70fe07f87 0x37bc001ce1fc0ff0

def z637 : W := mkw 0x00081701503080a8 0x000102e02a061015 0x7a003f18f3118c7e 0xef4007e31e62318f

def z638 : W := mkw 0x40000000000b1050 0x080000000001620a 0x00000000001f8078 0xc00000000003f00f

def z639 : W := mkw 0x877640feafc27f52 0x30eec81fd5f84fea 0xbffe00ffffe07fff 0xf7ffc01ffffc0fff

def z640 : W := mkw 0x40016020a00b1050 0x08002c041401620a 0x7c01f0e0fc1ff07c 0xef803e1c1f83fe0f

def z641 : W := mkw 0x466160f4ae8b7a50 0x08cc2c1e95d16f4a 0xffe1f0ffffffffff 0xfffc3e1fffffffff

def z642 : W := mkw 0x460160b0aa0b5850 0x08c02c1615416b0a 0x6601f0f8fc0e7000 0x2cc03e1f1f81ce00

def z643 : W := mkw 0x8026000a0fc06f02 0x1004c00141f80de0 0xba1e001f0fe07f87 0x3743c003e1fc0ff0

def z644 : W := mkw 0x97bbbd0005f48001 0x52f777a000be9000 0xc7ffff0000e00000 0x38ffffe0001c0000

def z645 : W := mkw 0x400f772bf17b95f8 0x0801eee57e2f72bf 0xfa1fff1ff3ff8fff 0xff43ffe3fe7ff1ff

def z646 : W := mkw 0x40016020a00b1050 0x08002c041401620a 0x7a01f018f31f8c7e 0xef403e031e63f18f

def z647 : W := mkw 0x871f349a3b404d02 0xf0e3e693476809a0 0x021e301833000c02 0x0043c60306600180

def z648 : W := mkw 0x0004009a00004d02 0x20008013400009a0 0x0000001800000c02 0x0000000300000180

def z649 : W := mkw 0x0000000000000000 0x0000000000000000 0x5200300003118000 0x2a40060000623000

def z650 : W := mkw 0xb8e2cb65cff67fe2 0x171c596cb9fecffc 0xfde1cfe7cffe7fe7 0xbfbc39fcf9ffcffc

def z651 : W := mkw 0x460120900a094800 0x08c0241201412900 0x7e01f0f80f1ffc06 0x2fc03e1f01e3ff80

def z652 : W := mkw 0x460d76bbfa0b5850 0x08c1aed77f416b0a 0xfe1fffffff1ffc7e 0xffc3ffffffe3ff8f

def z653 : W := mkw 0x7eeffffffffffff8 0x0fddffffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z654 : W := mkw 0x87bbbc000fc00000 0x50f7778001f80000 0xd7ffff000fe00000 0x3affffe001fc0000

def z655 : W := mkw 0xd7b1a9000ebd0001 0x5af6352001d7a000 0xd5e1cf000cfe0000 0x3abc39e0019fc000

def z656 : W := mkw 0x460b35000b798000 0x08c166a0016f3000 0xd61fff000fff8000 0x3ac3ffe001fff000

def z657 : W := mkw 0x27ddfffff03080a8 0xe4fbbffffe061015 0xe7fffffff0118078 0xfcfffffffe02300f

def z658 : W := mkw 0x20404265c0000000 0x0408084cb8000000 0x200000e7c0000000 0x0400001cf8000000

def z659 : W := mkw 0x000c160b500005a8 0x000182c16a0000b5 0xea1e3f1ff0000fff 0xfd43c7e3fe0001ff

def z660 : W := mkw 0xbff68bdf4ff46fa2 0x37fed17be9fe8df4 0xbffe0fff0fe07f87 0x37ffc1ffe1fc0ff0

def z661 : W := mkw 0x000e150a117085a8 0x0001c2a1422e10b5 0x1a1e301833f18fff 0xc343c603067e31ff

def z662 : W := mkw 0x0600009000000000 0x00c0001200000000 0x260000f800000000 0x24c0001f00000000

def z663 : W := mkw 0x0000009020004810 0x0000001204000902 0x0000001830000c1a 0x4000000306000183

def z664 : W := mkw 0x27dffffff17085a8 0xe4fbfffffe2e10b5 0xe7fffffff0e00381 0x3cfffffffe1c0070

def z665 : W := mkw 0x20c9fe65f0000000 0xc4193fccbe000000 0xe5e1ffe7f0000000 0x3cbc3ffcfe000000

def z666 : W := mkw 0x21d0884400000000 0xe43a110880000000 0x01e0000000000000 0x003c000000000000

def z667 : W := mkw 0xaf7642ffcfc27fe2 0x35eec85ff9f84ffc 0xbffe00ffcfe07fe7 0xb7ffc01ff9fc0ffc

def z668 : W := mkw 0xd7b3a8000fcd0001 0x5af6750001f9a000 0x97ffc0000fee0000 0x32fff80001fdc000

def z669 : W := mkw 0x0000000000021040 0x0000000000004208 0x180000000c1e7064 0x830000000183ce0c

def z670 : W := mkw 0x00020100017085a8 0x00004020002e10b5 0x7a003018f3f18fff 0xef4006031e7e31ff

def z671 : W := mkw 0xd7b1e8b0ae8f5851 0x5af63d1615d1eb0a 0x05e1c0e00c0e7000 0x00bc381c0181ce00

def z672 : W := mkw 0x877000d40e806a02 0x30ee001a81d00d40 0xbde000e70ce07385 0x37bc001ce19c0e70

def z673 : W := mkw 0x38e0cb65c4b632e0 0x071c196cb896c65c 0x45e1cfe0cc1e7060 0x88bc39fc1983ce0c

def z674 : W := mkw 0xd0a289000ffd8001 0x1a14512001ffb000 0xd5e1cf000fff8000 0x3abc39e001fff000

def z675 : W := mkw 0x6e4162f5ea0b7af0 0x0dc82c5ebd416f5e 0x7e01f0ffff1fffff 0xefc03e1fffe3ffff

def z676 : W := mkw 0x0008140010008008 0x0001028002001001 0x0000300030018018 0x4000060006003003

def z677 : W := mkw 0x08000000000232e0 0x010000000000465c 0x08000000000073e5 0x8100000000000e7c

def z678 : W := mkw 0x38a0cb21c4b610e0 0x071419643896c21c 0xd5e1cf00ccfe0060 0xbabc39e0199fc00c

def z679 : W := mkw 0x8716009a0b404d02 0x30e2c013416809a0 0xba1e001f03e00f87 0x3743c003e07c01f0

def z680 : W := mkw 0x871e149a1b40cd0a 0x30e3c293436819a1 0x021e301833018c1a 0x4043c60306603183

def z681 : W := mkw 0x3ee1ebf5e4b632e0 0x07dc3d7ebc96c65c 0xffe1fffffcfe73e5 0xbffc3fffff9fce7c

def z682 : W := mkw 0x97f689de0ff46f02 0x32fed13bc1fe8de0 0xffffcfff0ffe7f87 0x3ffff9ffe1ffcff0

def z683 : W := mkw 0x00004321c03210e0 0x000008643806421c 0xfc01cfe7ccfe73e5 0xbf8039fcf99fce7c

def z684 : W := mkw 0xffffffffffffb2e1 0xfffffffffffff65c 0xfffffffffffff3e5 0xbffffffffffffe7c

def z685 : W := mkw 0x204442fff0006f02 0xa408885ffe000de0 0x280000fff0007f87 0x0500001ffe000ff0

def z686 : W := mkw 0x075400de00006f02 0x20ea801bc0000de0 0xaffe00ff00007f87 0x35ffc01fe0000ff0

def z687 : W := mkw 0xe7dffefffb498001 0xfcfbffdfff693000 0xe7fffffff3018000 0x3cfffffffe603000

def z688 : W := mkw 0x00004020a0021050 0x000008041400420a 0x00000000f0000078 0xc00000001e00000f

def z689 : W := mkw 0x5689bd000a3d8001 0x4ad137a00147b000 0x5601ff000f1f8000 0x2ac03fe001e3f000

def z690 : W := mkw 0x075600de01400500 0x20eac01bc02800a0 0xbffe00ff03e00f87 0x37ffc01fe07c01f0

def z691 : W := mkw 0x27ddfcfeb0000000 0xe4fbbf9fd6000000 0x07fff0f830000000 0x00fffe1f06000000

def z692 : W := mkw 0x877640fe8fc27f42 0x30eec81fd1f84fe8 0xffffc0ffcffe7fe7 0xbffff81ff9ffcffc

def z693 : W := mkw 0x40097721f03b90f8 0x08012ee43e07721f 0x4001ff00f01f8078 0xc8003fe01e03f00f

def z694 : W := mkw 0x000e160b51408508 0x0001c2c16a2810a1 0xe21e3f1ff3018c1a 0x7c43c7e3fe603183

def z695 : W := mkw 0x0000000000000000 0x0000000000000000 0x5401c0000c1e0000 0x2a8038000183c000

def z696 : W := mkw 0x064400de0a006f02 0x20c8801bc1400de0 0x3e0000ff0f007f87 0x27c0001fe1e00ff0

def z697 : W := mkw 0xc77f77fffffbfffa 0x38efeeffffff7fff 0xffffffffffffffff 0xffffffffffffffff

def z698 : W := mkw 0x40016020a00b1050 0x08002c041401620a 0x0001c000000e0000 0x000038000001c000

def z699 : W := mkw 0xd7bfbd0a0ffd8501 0x5af7f7a141ffb0a0 0xffffff1f0fff8f87 0x3fffffe3e1fff1f0

def z700 : W := mkw 0x000a1701517085a8 0x000142e02a2e10b5 0x58003f00f3f18fff 0xcb0007e01e7e31ff

def z701 : W := mkw 0xd0abbd000ffd8001 0x5a1577a001ffb000 0x5001ff000fff8000 0x0a003fe001fff000

def z702 : W := mkw 0x060000900a004800 0x00c0001201400900 0x0200001803000c02 0x0040000300600180

def z703 : W := mkw 0x38e0884404842200 0x071c110880908440 0x01e0000000000000 0x003c000000000000

def z704 : W := mkw 0x0060406484823240 0x000c080c90904648 0xfde1c0e7ccfe73e5 0xbfbc381cf99fce7c

def z705 : W := mkw 0x208dfe2bf0000000 0xc411bfc57e000000 0xe21fff1ff0000000 0x3c43ffe3fe000000

def z706 : W := mkw 0x5081a800000d0001 0x4a1035000001a000 0x0001c000000e0000 0x000038000001c000

def z707 : W := mkw 0x27d0ca65c0000000 0x04fa194cb8000000 0xe7ffcfe7c0000000 0x3cfff9fcf8000000

def z708 : W := mkw 0xfff1e8f4ae8f7a51 0x5ffe3d1e95d1ef4a 0x05e1c0e00c0e7000 0x00bc381c0181ce00

def z709 : W := mkw 0x21dc9edf50000000 0xe43b93dbea000000 0xa1fe0fff00000000 0x143fc1ffe0000000

def z710 : W := mkw 0x27ddfe6fd0000000 0x44fbbfcdfa000000 0xe7fffffff0000000 0x3cfffffffe000000

def z711 : W := mkw 0x471f349a3b49cd18 0xe8e3e693476939a3 0x021e301833018c1a 0x4043c60306603183

def z712 : W := mkw 0x4799bc000a090000 0x48f3378001412000 0xc7ffff000c0e0000 0x38ffffe00181c000

def z713 : W := mkw 0x802201000ff0efaa 0x1004402001fe1df5 0x180000000fe07f87 0x0300000001fc0ff0

def z714 : W := mkw 0x27ddfefff0004810 0xe4fbbfdffe000902 0xe7fffffff0000c1a 0x7cfffffffe000183

def z715 : W := mkw 0x877600de0fc06f02 0x30eec01bc1f80de0 0x97fe00e70fe07381 0x32ffc01ce1fc0e70

def z716 : W := mkw 0xd7bbbd900ffdc801 0x5af777b201ffb900 0xd7ffffe00ffff000 0x3afffffc01fffe00

def z717 : W := mkw 0x877600de0fc06f02 0x30eec01bc1f80de0 0xfffe30ff0ff1ff87 0x3fffc61fe1fe3ff0

def z718 : W := mkw 0x877817d55eb0eaaa 0x30ef02faabd61d55 0x45e03fe0fc11f078 0xc8bc07fc1f823e0f

def z719 : W := mkw 0x5e2361b0affffff8 0x0bc46c3615ffffff 0x7e01f0f8ffffffff 0xefc03e1f1fffffff

def z720 : W := mkw 0x9022010005f4a703 0x1204402000be94e0 0x0000000000e00381 0x00000000001c0070

def z721 : W := mkw 0x000e170b517085a8 0x0001c2e16a2e10b5 0xfe1e3ffffff1ffff 0xffc3c7fffffe3fff

def z722 : W := mkw 0xd1bbbd0005fd8001 0x5a3777a000bfb000 0xd5ffff000cff8000 0x3abfffe0019ff000

def z723 : W := mkw 0xef5b7665cb4bb2e1 0x5deb6eccb969765c 0x2a1e30e7c301f3e5 0x8543c61cf8603e7c

def z724 : W := mkw 0x29dcde6fd00232e0 0xe53b9bcdfa00465c 0xa9fe0fe7c00073e5 0x953fc1fcf8000e7c

def z725 : W := mkw 0xc77720de2fc96f12 0x38eee41bc5f92de2 0xfffff0ff3fffff9f 0x7ffffe1fe7fffff3

def z726 : W := mkw 0x61dc9e4f5a0b5850 0xec3b93c9eb416b0a 0x99fe0f070f1ffc7e 0xd33fc1e0e1e3ff8f

def z727 : W := mkw 0x07ddbcde00006f02 0x60fbb79bc0000de0 0xefffffff00007f87 0x3dffffffe0000ff0

def z728 : W := mkw 0x7ee1abd56ebd6ab0 0x0fdc357aadd7ad56 0x83e03f1f33e18f9b 0x507c07e3e67c31f3

def z729 : W := mkw 0x67ddfefff0098001 0xecfbbfdffe013000 0xe7fffffff0018000 0x3cfffffffe003000

def z730 : W := mkw 0xd7b9bd000ebd0001 0x5af737a001d7a000 0xd7ffff000cfe0000 0x3affffe0019fc000

def z731 : W := mkw 0xd7bbbd000ffd80a9 0x5af777a001ffb015 0xd7ffff000fff8078 0xfaffffe001fff00f

def z732 : W := mkw 0xd62321900ffdef03 0x1ac4643201ffbde0 0x7e01f0f80fffff87 0x2fc03e1f01fffff0

def z733 : W := mkw 0x67ddfefffa0b5850 0xecfbbfdfff416b0a 0xe7ffffffff0ffc1a 0x7cffffffffe1ff83

def z734 : W := mkw 0x27ddfefff0000000 0xe4fbbfdffe000000 0x47fffff8f0000000 0x08ffffff1e000000

def z735 : W := mkw 0xc799bc000a090001 0x58f3378001412000 0xc7ffff0000000000 0x38ffffe000000000

def z736 : W := mkw 0x97bbbd0005f48001 0x52f777a000be9000 0xd7ffff000cfe0000 0x3affffe0019fc000

def z737 : W := mkw 0x0174004e04802200 0x202e8009c0900440 0xbdfe00e70ce07385 0x37bfc01ce19c0e70

def z738 : W := mkw 0x27dcdeffd0000000 0xe4fb9bdffa000000 0xe7ffcfffc0000000 0x3cfff9fff8000000

def z739 : W := mkw 0x27d9fe65f0000000 0xc4fb3fccbe000000 0xe7ffffe7f0000000 0x3cfffffcfe000000

def z740 : W := mkw 0xd82201000ffffaf1 0x1b04402001ffff5e 0x180000000fffffff 0xc300000001ffffff

def z741 : W := mkw 0x50cdbdde003def03 0x6a19b7bbc007bde0 0x6801ffff001fff87 0x0d003fffe003fff0

def z742 : W := mkw 0x2fd9fe65c00232e0 0x45fb3fccb800465c 0xefffffe7c00073e5 0xbdfffffcf8000e7c

def z743 : W := mkw 0x27ddfefff0002200 0xe4fbbfdffe000440 0xeffffffff0007385 0x3dfffffffe000e70

def z744 : W := mkw 0x10a2890005f40000 0x0214512000be8000 0xd7ffcf000ffe0000 0x3afff9e001ffc000

def z745 : W := mkw 0x27ddfefff0000000 0xe4fbbfdffe000000 0xa5ffcffff0000000 0x14bff9fffe000000

def z746 : W := mkw 0xd026030b5ffd85a9 0x1a04c0616bffb0b5 0x3800001fffff8fff 0xc7000003fffff1ff

def z747 : W := mkw 0x079dbc0a10000000 0xe0f3b78142000000 0xc7ffff0000000000 0x38ffffe000000000

def z748 : W := mkw 0x060040b08a025840 0x00c0081611404b08 0x7e01f0f8ff1ffc7e 0xefc03e1f1fe3ff8f

def z749 : W := mkw 0x479dbe0b5a090000 0x48f3b7c16b412000 0xffffff1fff1f8c7e 0xffffffe3ffe3f18f

def z750 : W := mkw 0xa0abfe21ffc06f02 0xd4157fc43ff80de0 0x5801ff00ffe07f87 0x0b003fe01ffc0ff0

def z751 : W := mkw 0x877200d40fc06a00 0x10ee401a81f80d40 0xbffe00ff0fe07f87 0x37ffc01fe1fc0ff0

def z752 : W := mkw 0x38eedc6e95c6b748 0x071ddb8dd2b8d6e9 0x07fff0f83f0ffc1a 0x40fffe1f07e1ff83

def z753 : W := mkw 0x57b9bd000ebd0000 0x4af737a001d7a000 0xd7ffff000fff8000 0x3affffe001fff000

def z754 : W := mkw 0x1822010005f4a7a8 0x0304402000be94f5 0x1800000003f18fff 0xc3000000007e31ff

def z755 : W := mkw 0x27ddfefff00000a0 0xe4fbbfdffe000014 0xeffffffff00003e5 0xbdfffffffe00007c

def z756 : W := mkw 0x000040b0a0025850 0x0000081614004b0a 0x7e01f0f8ff1ffc7e 0xefc03e1f1fe3ff8f

def z757 : W := mkw 0x67ddfefffa094810 0xecfbbfdfff412902 0xe7fffffff0000000 0x3cfffffffe000000

def z758 : W := mkw 0x21dc9e4f50000000 0xe43b93c9ea000000 0xa5fe0fe700000000 0x34bfc1fce0000000

def z759 : W := mkw 0x27ddfeffc0000000 0x64fbbfdff8000000 0xe7ffffffc0000000 0x3cfffffff8000000

def z760 : W := mkw 0xd7bbbd000ffdc811 0x5af777a001ffb902 0xd7ffff000fff8c1a 0x7affffe001fff183

def z761 : W := mkw 0x4799fc20a00b1050 0x48f33f841401620a 0xc7ffff00f01f8078 0xf8ffffe01e03f00f

def z762 : W := mkw 0x075402df40000000 0x20ea805be8000000 0xe7fe0fffc0000000 0x3cffc1fff8000000

def z763 : W := mkw 0x27ddbedf70000000 0xe4fbb7dbee000000 0x81fe0f0700000000 0x103fc1e0e0000000

def z764 : W := mkw 0xd02241208fff9041 0x1a04482411fff208 0x7c01c0e0cffff064 0xaf80381c19fffe0c

def z765 : W := mkw 0x27d3e9f4a17085a8 0xe4fa7d3e942e10b5 0x1de1c0e003f18fff 0xc3bc381c007e31ff

def z766 : W := mkw 0x004442fff0027ffa 0x2008885ffe004fff 0x280000fff0007fff 0xc500001ffe000fff

def z767 : W := mkw 0x27ddfefff0025850 0xe4fbbfdffe004b0a 0xfffffffff311fc7e 0xfffffffffe623f8f

def z768 : W := mkw 0x4791a8000a090000 0x48f2350001412000 0x05e1c0000c0e0000 0x00bc38000181c000

def z769 : W := mkw 0x38e0cb65c4b632e0 0x071c196cb896c65c 0xffe1ffe7cffff3e5 0xbffc3ffcf9fffe7c

def z770 : W := mkw 0xd7b9bc000e8d0001 0x5af7378001d1a000 0xd7ffff000f1f8000 0x3affffe001e3f000

def z771 : W := mkw 0x877600de05c06f02 0x30eec01bc0b80de0 0xaffe00ff00e07f87 0x35ffc01fe01c0ff0

def z772 : W := mkw 0x1022010005f485a8 0x0204402000be90b5 0x180000000fff8fff 0xc300000001fff1ff

def z773 : W := mkw 0x21dc9edf50006f02 0xe43b93dbea000de0 0xa9fe0fff00007f87 0x153fc1ffe0000ff0

def z774 : W := mkw 0xd82201000fffffe3 0x1b04402001fffffc 0x180000000fffffe7 0x8300000001fffffc

def z775 : W := mkw 0x4799bc0000090000 0x48f3378000012000 0xc7ffff00001f8000 0x38ffffe00003f000

def z776 : W := mkw 0x479bbd000b798000 0x48f377a0016f3000 0xd7ffff000fff8000 0x3affffe001fff000

def z777 : W := mkw 0x28ccde6fd00237e8 0x05199bcdfa0046fd 0xeffffffff0007fff 0xfdfffffffe000fff

def z778 : W := mkw 0x0799bc0000000000 0x40f3378000000000 0x83fe3f0000000000 0x107fc7e000000000

def z779 : W := mkw 0x21ddbe4f50000000 0xe43bb7c9ea000000 0xc1ffff0700000000 0x183fffe0e0000000

def z780 : W := mkw 0x2799be0150000000 0xc4f337c02a000000 0xc7ffff0000000000 0x38ffffe000000000

def z781 : W := mkw 0x075c16df5a004800 0x20eb82dbeb400900 0xfffe3fffff11fc7e 0xffffc7ffffe23f8f

def z782 : W := mkw 0xd02201000ffd8501 0x1a04402001ffb0a0 0x180000000fff8f87 0x0300000001fff1f0

def z783 : W := mkw 0xd06601de0ffdef03 0x3a0cc03bc1ffbde0 0x380000ff0fffff87 0x0700001fe1fffff0

def z784 : W := mkw 0x075600de01406f02 0x20eac01bc0280de0 0xbffe00ff03e07f87 0x37ffc01fe07c0ff0

def z785 : W := mkw 0x204442fff0025850 0xa408885ffe004b0a 0x200000fff0007000 0x0400001ffe000e00

def z786 : W := mkw 0xd7bbbd000ffd8001 0x5af777a001ffb000 0xffffff180fff8c06 0x3fffffe301fff180

def z787 : W := mkw 0x0799bc0000000000 0x40f3378000000000 0xe7ffff18f0000000 0x3cffffe31e000000

def z788 : W := mkw 0x877600de0fc06f02 0x30eec01bc1f80de0 0xabfe00ff03e07f87 0x157fc01fe07c0ff0

def z789 : W := mkw 0x29dc9e4f500022a0 0xe53b93c9ea000454 0x81fe0f0700000381 0x103fc1e0e0000070

def z790 : W := mkw 0xc177606ea5cb3752 0x382eec0dd4b966ea 0xc1fff007f0ff83f9 0xd83ffe00fe1ff07f

def z791 : W := mkw 0x075d36df70000000 0xe0eba6dbee000000 0xe7fe3ffff0000000 0x3cffc7fffe000000

def z792 : W := mkw 0x0799bc9000000000 0x40f3379200000000 0xe7fffff800000000 0x3cffffff00000000

def z793 : W := mkw 0xc77600de0fc96f02 0x38eec01bc1f92de0 0xbffe00ff0fffff87 0x37ffc01fe1fffff0

def z794 : W := mkw 0xc77720de0fc96f02 0x38eee41bc1f92de0 0xbffe30ff0fe1ff87 0x37ffc61fe1fc3ff0

def z795 : W := mkw 0x50abbd0005fd8001 0x4a1577a000bfb000 0xd7ffff000fff8000 0x3affffe001fff000

def z796 : W := mkw 0xd02201000ffd8509 0x1a04402001ffb0a1 0x100000000fff8c1a 0x4200000001fff183

def z797 : W := mkw 0x7889ff21f03f10f0 0xcf113fe43e07e21e 0x4001ff00f01f8078 0xc8003fe01e03f00f

def z798 : W := mkw 0x10aa9d0005f48000 0x021553a000be9000 0xd5ffcf000cfe0000 0x3abff9e0019fc000

def z799 : W := mkw 0x21dc9e4f500005a8 0xe43b93c9ea0000b5 0x81fe0f0700000381 0x103fc1e0e0000070

def z800 : W := mkw 0x38e0cb65c4b632e0 0x071c196cb896c65c 0xffe1fffffcfe73e5 0xbffc3fffff9fce7c

def z801 : W := mkw 0x460160208a0b1040 0x08c02c0411416208 0x7e01f0f8ff1ffc7e 0xefc03e1f1fe3ff8f

def z802 : W := mkw 0x2fddfefff00022a0 0xe5fbbfdffe000454 0xe7fffffff0000381 0x3cfffffffe000070

def z803 : W := mkw 0xd7bbbd000ffd80a1 0x5af777a001ffb014 0xdfffff000fff83e5 0xbbffffe001fff07c

def z804 : W := mkw 0x075c14de00000000 0x20eb829bc0000000 0xe7fe3fff00000000 0x3cffc7ffe0000000

def z805 : W := mkw 0x204442fff0021050 0xa408885ffe00420a 0x200000fff0000078 0xc400001ffe00000f

def z806 : W := mkw 0x0799bc9020000000 0xe0f3379204000000 0xc7ffff0000000000 0x38ffffe000000000

def z807 : W := mkw 0x279dfe2bf0000000 0xc4f3bfc57e000000 0xe7ffff1ff0000000 0x3cffffe3fe000000

def z808 : W := mkw 0x284442fff0027fe2 0xa508885ffe004ffc 0x280000fff0007fe7 0x8500001ffe000ffc

def z809 : W := mkw 0x0799fcb0a0025850 0x40f33f9614004b0a 0xeffffff8f0007c7e 0xfdffffff1e000f8f

def z810 : W := mkw 0x38e0cb65c4b632e0 0x071c196cb896c65c 0xade1cfe7ccee73e5 0x95bc39fcf99dce7c

def z811 : W := mkw 0x8176004e0fc06f02 0x302ec009c1f80de0 0xbdfe00e70fe07f87 0x37bfc01ce1fc0ff0

def z812 : W := mkw 0x38e08b4544b422a0 0x071c1168a8968454 0xfde1cfe70cfe7385 0x3fbc39fce19fce70

def z813 : W := mkw 0x21dc9e4f50000000 0xe43b93c9ea000000 0xa3fe0f1f00000000 0x347fc1e3e0000000

def z814 : W := mkw 0x27ddfefff0025850 0xe4fbbfdffe004b0a 0xfffffffffc1e7c7e 0xffffffffff83cf8f

def z815 : W := mkw 0x000e160b51400500 0x0001c2c16a2800a0 0xfa1e3f1ff3f18fff 0xff43c7e3fe7e31ff

def z816 : W := mkw 0xf06643fffffd8001 0xbe0cc87fffffb000 0x300000ffffff8000 0x0600001ffffff000

def z817 : W := mkw 0x7889ff21f03f90f8 0x0f113fe43e07f21f 0x4001ff00f01f8078 0xc8003fe01e03f00f

def z818 : W := mkw 0x91baddb0a5f6d851 0x52375bb614bedb0a 0xa9fe0ff8f0e07c7e 0xd53fc1ff1e1c0f8f

def z819 : W := mkw 0xd7bbbd000ffdefab 0x5af777a001ffbdf5 0xdfffff000fffffff 0xfbffffe001ffffff

def z820 : W := mkw 0xd62201000ffd8001 0x1ac4402001ffb000 0x160000000fff8000 0x22c0000001fff000

def z821 : W := mkw 0x27ddfefffa004800 0xe4fbbfdfff400900 0xe7fffffffc007000 0x3cffffffff800e00

def z822 : W := mkw 0x0799bc900a004800 0x40f3379201400900 0xfffffff80f007c06 0x3fffffff01e00f80

def z823 : W := mkw 0x0799bc0000000000 0x40f3378000000000 0x85ffcf0000000000 0x10bff9e000000000

def z824 : W := mkw 0x9022010005f48001 0x1204402000be9000 0x1000000003f18000 0x02000000007e3000

def z825 : W := mkw 0xd7bbbd900ffdc801 0x5af777b201ffb900 0xfffffff8fffffc7e 0xffffffff1fffff8f

def z826 : W := mkw 0x61ddfe6ff00b1050 0xec3bbfcdfe01620a 0xc1ffff07f01f8078 0xd83fffe0fe03f00f

def z827 : W := mkw 0x21dcdefff0025850 0xe43b9bdffe004b0a 0xa9fe0ffff0007c7e 0xd53fc1fffe000f8f

def z828 : W := mkw 0x67ddfefffa0b7f52 0xecfbbfdfff416fea 0xffffffffff1fffff 0xffffffffffe3ffff

def z829 : W := mkw 0x877400de0e806a02 0x30ee801bc1d00d40 0xbffe00ff0ce07385 0x37ffc01fe19c0e70

def z830 : W := mkw 0x27dc9edf5a004800 0xe4fb93dbeb400900 0xbffe0fff0f007c06 0x37ffc1ffe1e00f80

def z831 : W := mkw 0xc77720de2fc96f12 0x38eee41bc5f92de2 0xbffe00ff0fe07f87 0x37ffc01fe1fc0ff0

def z832 : W := mkw 0x21dcdefff0000000 0xe43b9bdffe000000 0xe3fe3ffff0000000 0x3c7fc7fffe000000

def z833 : W := mkw 0x3888df21c03690e0 0x07111be43806d21c 0x4001ff00c01f8060 0x88003fe01803f00c

def z834 : W := mkw 0xd02201000fff9051 0x1a04402001fff20a 0x100000000fff8078 0xc200000001fff00f

def z835 : W := mkw 0x27ddfe6fd0000000 0xe4fbbfcdfa000000 0xe7ffffe7c0000000 0x3cfffffcf8000000

def z836 : W := mkw 0x579bbd00017d8001 0x4af377a0002fb000 0xd7ffff0003ff8000 0x3affffe0007ff000

def z837 : W := mkw 0xd7bbbd902ffd8001 0xfaf777b205ffb000 0xd7ffff000fff8000 0x3affffe001fff000

def z838 : W := mkw 0x20ccdefff0000000 0xa4199bdffe000000 0xe7fffffff0000000 0x3cfffffffe000000

def z839 : W := mkw 0xd02201000ffdc801 0x1a04402001ffb900 0x180000000ffffc06 0x0300000001ffff80

def z840 : W := mkw 0x460160b0aa0b5850 0x08c02c1615416b0a 0xfe01f0ffffffffff 0xffc03e1fffffffff

def z841 : W := mkw 0x2fddfefff0027fe2 0xe5fbbfdffe004ffc 0xeffffffff0007fe7 0xbdfffffffe000ffc

def z842 : W := mkw 0x077400de0e806a00 0x20ee801bc1d00d40 0xbffe00ff0fe07f87 0x37ffc01fe1fc0ff0

def z843 : W := mkw 0x21dcde6fd0000000 0xe43b9bcdfa000000 0xe7fffffff0000000 0x3cfffffffe000000

def z844 : W := mkw 0x5089ff21f03f90f9 0x4a113fe43e07f21f 0x4001ff00f01f8078 0xc8003fe01e03f00f

def z845 : W := mkw 0xd02201000ffd80a9 0x1a04402001ffb015 0x100000000fff8078 0xc200000001fff00f

def z846 : W := mkw 0xd02201000fffd851 0x1a04402001fffb0a 0x100000000ffff000 0x0200000001fffe00

def z847 : W := mkw 0x17b9bc0004840000 0x42f7378000908000 0xc7ffff000c0e0000 0x38ffffe00181c000

def z848 : W := mkw 0x27d9fef5f0000000 0xe4fb3fdebe000000 0xc7ffffe0f0000000 0x38fffffc1e000000

def z849 : W := mkw 0x21dc9e4f50002702 0xe43b93c9ea0004e0 0x81fe0f0700000381 0x103fc1e0e0000070

def z850 : W := mkw 0x67ddfefffa0b5850 0xecfbbfdfff416b0a 0xeffffffff301fc7e 0xfdfffffffe603f8f

def z851 : W := mkw 0x00889c0000000000 0x0011138000000000 0xc7ffff0000000000 0x38ffffe000000000

def z852 : W := mkw 0x27ddfefff0000000 0xe4fbbfdffe000000 0xa7ffcfff00000000 0x34fff9ffe0000000

def z853 : W := mkw 0xbf96cbbbcb765de2 0x37f2d977796ecbbc 0x421fcf18c31e0c62 0x8843f9e31863c18c

def z854 : W := mkw 0x1f3d359a34b632e0 0xe3e7a6b34696c65c 0x1a1e30183cfe73e5 0x8343c603079fce7c

def z855 : W := mkw 0x0799bc9020000000 0x40f3379204000000 0xc7ffff1830000000 0x38ffffe306000000

def z856 : W := mkw 0xc71f349a3b494d12 0xf8e3e693476929a2 0x021e301833018c1a 0x4043c60306603183

def z857 : W := mkw 0x27ddfefff0002702 0xe4fbbfdffe0004e0 0xe7fffffff0000381 0x3cfffffffe000070

def z858 : W := mkw 0xd7bbbd902ffd8001 0x5af777b205ffb000 0xd7ffff183fff8000 0x3affffe307fff000

def z859 : W := mkw 0x21dcde6ff0000000 0xe43b9bcdfe000000 0x81fe0f07f0000000 0x103fc1e0fe000000

def z860 : W := mkw 0x8736009a0fc04d00 0x10e6c01341f809a0 0xbffe00ff0fe07f87 0x37ffc01fe1fc0ff0

def z861 : W := mkw 0x21dcdefff0000000 0xe43b9bdffe000000 0x81fe0fe700000000 0x103fc1fce0000000

def z862 : W := mkw 0x67ddbe4f5a090000 0xecfbb7c9eb412000 0xd7ffff070f1f8000 0x3affffe0e1e3f000

def z863 : W := mkw 0x5799bd000a3d8001 0x4af337a00147b000 0xd7ffff000f1f8000 0x3affffe001e3f000

def z864 : W := mkw 0x30e0cb65c4b42200 0x061c196cb8968440 0xfde1cfe7ccfe7385 0x3fbc39fcf99fce70

def z865 : W := mkw 0x38e0cb65c4b632e0 0x071c196cb896c65c 0xe5e1cfe7ccee7381 0x3cbc39fcf99dce70

def z866 : W := mkw 0x67ddfefffa0b5850 0xecfbbfdfff416b0a 0xffffffffff0e7c06 0x3fffffffffe1cf80

def z867 : W := mkw 0x284442fff0027ff8 0x0508885ffe004fff 0x280000fff0007fff 0xc500001ffe000fff

def z868 : W := mkw 0xc71f349a2b49cd13 0x78e3e693456939a2 0x021e301833018c1a 0x4043c60306603183

def z869 : W := mkw 0x67ddfefffa0b5850 0xecfbbfdfff416b0a 0xe7fffffff31f8c7a 0xfcfffffffe63f18f

def z870 : W := mkw 0x015c164f50000000 0x202b82c9ea000000 0xe3fe3f1ff0000000 0x3c7fc7e3fe000000

def z871 : W := mkw 0x38e0cb65e4b632f0 0x071c196cbc96c65e 0xfde1cfe7fcfe73fd 0xffbc39fcff9fce7f

def z872 : W := mkw 0xc73b35000ff98000 0x18e766a001ff3000 0xd7ffff000fff8000 0x3affffe001fff000

def z873 : W := mkw 0x21dcde6fd0000000 0xe43b9bcdfa000000 0x85ffcfe700000000 0x10bff9fce0000000

def z874 : W := mkw 0x21dcdefff0000000 0xe43b9bdffe000000 0xe5ffcffff0000000 0x3cbff9fffe000000

def z875 : W := mkw 0x4799bc0000098001 0x48f3378000013000 0xc7ffff0000018000 0x38ffffe000003000

def z876 : W := mkw 0x0799bc0000000000 0x40f3378000000000 0xd7ffff000c1e0000 0x3affffe00183c000

def z877 : W := mkw 0x877200d40fc06a02 0x30ee401a81f80d40 0xbffe00e70fe07385 0x37ffc01ce1fc0e70

def z878 : W := mkw 0xc62361b0affbfffa 0x18c46c3615ff7fff 0x7e01f0f8ffffffff 0xefc03e1f1fffffff

def z879 : W := mkw 0x806603df5ff0efaa 0x300cc07bebfe1df5 0x380000fffff1ffff 0xc700001ffffe3fff

def z880 : W := mkw 0x27ddfefffa006f02 0xe4fbbfdfff400de0 0xffffffffff007f87 0x3fffffffffe00ff0

def z881 : W := mkw 0x0199bc0000000000 0x4033378000000000 0xc1ffff0000000000 0x183fffe000000000

def z882 : W := mkw 0x27ddfefff0021040 0xe4fbbfdffe004208 0xeffffffff0007064 0xbdfffffffe000e0c

def z883 : W := mkw 0x27d9fef5e0000000 0xe4fb3fdebc000000 0xe7ffffe7c0000000 0x3cfffffcf8000000

def z884 : W := mkw 0xd7bbbd000ffd8001 0x5af777a001ffb000 0xc5ffff000cff8000 0x18bfffe0019ff000

def z885 : W := mkw 0x902201000ff46f02 0x1204402001fe8de0 0x180000000ffe7f87 0x0300000001ffcff0

def z886 : W := mkw 0x2844426fd00237e8 0x0508884dfa0046fd 0x280000e7c00073e5 0x8500001cf8000e7c

def z887 : W := mkw 0x862201900ff0efaa 0x10c4403201fe1df5 0x7e0030f8fff1ffff 0xefc0061f1ffe3fff

def z888 : W := mkw 0x21dcde6fd0021040 0xe43b9bcdfa004208 0xfdffcfe7cc1e7064 0xbfbff9fcf983ce0c

def z889 : W := mkw 0x071000000a000000 0x00e2000001400000 0x97fe00000f000000 0x32ffc00001e00000

def z890 : W := mkw 0xc7bbbc000fc90000 0x58f7778001f92000 0xd7ffff000fff8000 0x3affffe001fff000

def z891 : W := mkw 0x17b0890004b40000 0x02f6112000968000 0xd7ffcf000cfe0000 0x3afff9e0019fc000

def z892 : W := mkw 0xd7bbbd000ffdcd03 0x5af777a001ffb9a0 0xd7ffff000fff8c02 0x3affffe001fff180

def z893 : W := mkw 0x204442fff0025df8 0xa408885ffe004bbf 0x280000fff0007fff 0xc500001ffe000fff

def z894 : W := mkw 0x7ff1e8f4ae8f7a50 0xeffe3d1e95d1ef4a 0x05e1c0e00c0e7000 0x00bc381c0181ce00

def z895 : W := mkw 0xd02201000ffd8001 0x1a04402001ffb000 0x000000000cee0000 0x00000000019dc000

def z896 : W := mkw 0x479dfebbfa0b5850 0x48f3bfd77f416b0a 0xffffffffff1ffc7e 0xffffffffffe3ff8f

def z897 : W := mkw 0x3866436fd5f6b7e8 0x070cc86dfabed6fd 0x380000ffffffffff 0xc700001fffffffff

def z898 : W := mkw 0x000e170b517085a8 0x0001c2e16a2e10b5 0xaa1e3f1ff3e18fff 0xd543c7e3fe7c31ff

def z899 : W := mkw 0x67ddfefffa0b1040 0xecfbbfdfff416208 0xffffffffff1ff064 0xbfffffffffe3fe0c

def z900 : W := mkw 0xc77600de0fc9ef03 0x38eec01bc1f93de0 0xbffe00ff0fe1ff87 0x37ffc01fe1fc3ff0

def z901 : W := mkw 0x004c164f50000000 0x000982c9ea000000 0xe7fe3ffff0000000 0x3cffc7fffe000000

def z902 : W := mkw 0x015c164f50000000 0x202b82c9ea000000 0x81fe0f0700000000 0x103fc1e0e0000000

def z903 : W := mkw 0x38604365c4b632e0 0x070c086cb896c65c 0x280000e7c0e073e5 0x8500001cf81c0e7c

def z904 : W := mkw 0xd7bbbd000ffd85a9 0x5af777a001ffb0b5 0xd7ffff000fff8381 0x3affffe001fff070

def z905 : W := mkw 0x38e0cb65c4b632e0 0x071c196cb896c65c 0xbde1cfe70cee7385 0x37bc39fce19dce70

def z906 : W := mkw 0x01989c0000000000 0x4033138000000000 0xc3fe3f0000000000 0x387fc7e000000000

def z907 : W := mkw 0xde2361208fffb2e1 0x1bc46c2411fff65c 0x7e01f0e0cffff3e5 0xafc03e1c19fffe7c

def z908 : W := mkw 0x460f77bbfb7bddf8 0x08c1eef77f6f7bbf 0x841fcfe70cee7381 0x1083f9fce19dce70

def z909 : W := mkw 0x075d76fff0000000 0x20ebaedffe000000 0xe7fffffff0000000 0x3cfffffffe000000

def z910 : W := mkw 0xd7b289000ffd8001 0x1af6512001ffb000 0xd7ffcf000fff8000 0x3afff9e001fff000

def z911 : W := mkw 0xd7bbbd000ffd8001 0x5af777a001ffb000 0xffffff00cfff8064 0xbfffffe019fff00c

def z912 : W := mkw 0x279dfebbf0000000 0xe4f3bfd77e000000 0xc7ffff18f0000000 0x38ffffe31e000000

def z913 : W := mkw 0xd1bbbd0005fd8001 0x5a3777a000bfb000 0x81ffcf0000ee0000 0x103ff9e0001dc000

def z914 : W := mkw 0x27d5eaffe0000000 0xe4fabd5ffc000000 0xe7ffcfffc0000000 0x3cfff9fff8000000

def z915 : W := mkw 0x5799bc00000d0001 0x4af337800001a000 0xc7ffff00000e0000 0x38ffffe00001c000

def z916 : W := mkw 0xd7b5aa0b5e8d05a9 0x5af6b5416bd1a0b5 0x2de1c01ffc0e0fff 0xc5bc3803ff81c1ff

def z917 : W := mkw 0xd7bbbd0005fd8001 0x5af777a000bfb000 0xc7ffff0000ff8000 0x38ffffe0001ff000

def z918 : W := mkw 0xd0aa9d000ffd8001 0x1a1553a001ffb000 0xd7ffff000fff8000 0x3affffe001fff000

def z919 : W := mkw 0x4799fcb0aa0b5850 0x48f33f9615416b0a 0xc7ffffe00c0e7000 0x38fffffc0181ce00

def z920 : W := mkw 0x10e08b4544b422a0 0x021c1168a8968454 0xfde1cfe7ccfe73e5 0xbfbc39fcf99fce7c

def z921 : W := mkw 0x27ddfefffa004800 0xe4fbbfdfff400900 0xe7fffffff3000c02 0x3cfffffffe600180

def z922 : W := mkw 0x6089ff21f03b90f8 0xcc113fe43e07721f 0x4001ff00f01f8078 0xc8003fe01e03f00f

def z923 : W := mkw 0xd7bbbd000ffda703 0x5af777a001ffb4e0 0xd7ffff000fff8381 0x3affffe001fff070

def z924 : W := mkw 0x21dc9e4f50000000 0xe43b93c9ea000000 0xe1fe0f07c0000000 0x3c3fc1e0f8000000

def z925 : W := mkw 0xc71f349a1b49cd0b 0x78e3e693436939a1 0x021e301833018c1a 0x4043c60306603183

def z926 : W := mkw 0x38e0cb65c4b632e0 0x071c196cb896c65c 0xfde1cfe7cfffffff 0xffbc39fcf9ffffff

def z927 : W := mkw 0x1822010005f4a7a8 0x0304402000be94f5 0x0000000000e00381 0x00000000001c0070

def z928 : W := mkw 0x38e0cb65c4b6b2e8 0x071c196cb896d65d 0xfde1cfe7ccfff3fd 0xffbc39fcf99ffe7f

def z929 : W := mkw 0x27d9bc4400000000 0xe4fb378880000000 0xc7ffff0000000000 0x38ffffe000000000

def z930 : W := mkw 0x27ddfefffa000000 0xe4fbbfdfff400000 0xf7ffffffff000000 0x3effffffffe00000

def z931 : W := mkw 0x2fddfefff0023240 0xe5fbbfdffe004648 0xe7fffffff0007000 0x3cfffffffe000e00

def z932 : W := mkw 0xd7b3a9000ffd0000 0x1af6752001ffa000 0xd7ffff000fff8000 0x3affffe001fff000

def z933 : W := mkw 0x817600de0fc06f02 0x302ec01bc1f80de0 0xb9fe00ff0fe07f87 0x173fc01fe1fc0ff0

def z934 : W := mkw 0xd02201000ffd80a1 0x1a04402001ffb014 0x180000000fff83e5 0x8300000001fff07c

def z935 : W := mkw 0x475d76fffa0b5850 0x28ebaedfff416b0a 0xffffffffff1ffc7e 0xffffffffffe3ff8f

def z936 : W := mkw 0x07ddbedf50000000 0x60fbb7dbea000000 0xe7fffffff0000000 0x3cfffffffe000000

def z937 : W := mkw 0x21dcde6fd0000000 0xe43b9bcdfa000000 0xc1ffcf07c0000000 0x183ff9e0f8000000

def z938 : W := mkw 0x0799fc20a0000000 0x40f33f8414000000 0xc7ffff00f0000000 0x38ffffe01e000000

def z939 : W := mkw 0x0799fcb0a0000000 0x40f33f9614000000 0xc7ffffe000000000 0x38fffffc00000000

def z940 : W := mkw 0x01989c0000000000 0x4033138000000000 0xc5ffcf0000000000 0x38bff9e000000000

def z941 : W := mkw 0xd82201000fff90e1 0x1b04402001fff21c 0x100000000fff8060 0x8200000001fff00c

def z942 : W := mkw 0x6799feb1fa0b5850 0xccf33fd63f416b0a 0xfffffff8ff1ffc7e 0xffffffff1fe3ff8f

def z943 : W := mkw 0xb9fe9f4f55f4a7aa 0x373fd3e9eabe94f5 0x81fe0f0700e00381 0x103fc1e0e01c0070

def z944 : W := mkw 0x27ddfefff0021040 0xe4fbbfdffe004208 0xe7fffffffc0e7000 0x3cffffffff81ce00

def z945 : W := mkw 0xd7bbbd003ffd8001 0xdaf777a007ffb000 0xd7ffff003fff8000 0x3affffe007fff000

def z946 : W := mkw 0x2844426fd00232e0 0x0508884dfa00465c 0x280000fff00073e5 0x8500001ffe000e7c

def z947 : W := mkw 0x284442fff00237e8 0xa508885ffe0046fd 0x280000fff0007fff 0xc500001ffe000fff

def z948 : W := mkw 0xd82201000ffda2a1 0x1b04402001ffb454 0x100000000fff8381 0x0200000001fff070

def z949 : W := mkw 0x3888df21d03690e8 0x07111be43a06d21d 0x4001cf00c01e0060 0x880039e01803c00c

def z950 : W := mkw 0x27ddfcfea0000000 0xe4fbbf9fd4000000 0xe7ffffff00000000 0x3cffffffe0000000

def z951 : W := mkw 0x11b89d0004b40000 0x423713a000968000 0xd5ffcf000cfe0000 0x3abff9e0019fc000

def z952 : W := mkw 0x67ddfefffa0b1050 0xecfbbfdfff41620a 0xf7ffffffff1f8078 0xfeffffffffe3f00f

def z953 : W := mkw 0xb9fe9f4f55f4a7a9 0x573fd3e9eabe94f5 0x81fe0f0700e00381 0x103fc1e0e01c0070

def z954 : W := mkw 0x38e0cb65c4b632e0 0x071c196cb896c65c 0xfde1cffffcfe7fff 0xffbc39ffff9fcfff

def z955 : W := mkw 0x877600de0fc06f02 0x30eec01bc1f80de0 0xfffe30ffffe07f87 0x3fffc61ffffc0ff0

def z956 : W := mkw 0x982201000ff46fa2 0x1304402001fe8df4 0x180000000fe07f87 0x0300000001fc0ff0

def z957 : W := mkw 0xd7bbbd000ffd8001 0x5af777a001ffb000 0xc7ffff000cee0000 0x38ffffe0019dc000

def z958 : W := mkw 0x27ddfefff0000000 0xe4fbbfdffe000000 0xe5ffcfe7c0000000 0x3cbff9fcf8000000

def z959 : W := mkw 0x27ddfefff0025df8 0xe4fbbfdffe004bbf 0xeffffffff0007fff 0xfdfffffffe000fff

def z960 : W := mkw 0x27dc9edf50000000 0xe4fb93dbea000000 0xe7fe3ffff0000000 0x3cffc7fffe000000

def z961 : W := mkw 0x3888df21d03610e0 0xc7111be43a06c21c 0x4001cf00c01e0060 0x880039e01803c00c

def z962 : W := mkw 0xd7bbbd000ffd8001 0x5af777a001ffb000 0xffffff070fff8385 0x3fffffe0e1fff070

def z963 : W := mkw 0x57b9bd0004bd8001 0x4af737a00097b000 0xd7ffff000cff8000 0x3affffe0019ff000

def z964 : W := mkw 0x2fd4caffc0027fe2 0x25fa995ff8004ffc 0xefffcfffc0007fe7 0xbdfff9fff8000ffc

def z965 : W := mkw 0xd02201000ffdc811 0x1a04402001ffb902 0x100000000fff8c1a 0x4200000001fff183

def z966 : W := mkw 0x8022010005f0a7aa 0x1004402000be14f5 0x1800000003f18fff 0xc3000000007e31ff

def z967 : W := mkw 0x27ddfefff0000000 0xe4fbbfdffe000000 0xe7fffffff3018c1a 0x7cfffffffe603183

def z968 : W := mkw 0x877600de1fc06f0a 0x30eec01bc3f80de1 0xbffe00ff3fe07f9f 0x77ffc01fe7fc0ff3

def z969 : W := mkw 0xc77720de0fc96f02 0x38eee41bc1f92de0 0xfffff0ffffffffff 0xfffffe1fffffffff

def z970 : W := mkw 0xd02201000ffd8001 0x1a04402001ffb000 0x0000000003e18000 0x00000000007c3000

def z971 : W := mkw 0x877600de0fc06f02 0x30eec01bc1f80de0 0xbffe30ff3fe1ff9f 0x77ffc61fe7fc3ff3

def z972 : W := mkw 0x39fe9f4f55f4a7a8 0xe73fd3e9eabe94f5 0x81fe0f0700e00381 0x103fc1e0e01c0070

def z973 : W := mkw 0xd02201000ffd8001 0x1a04402001ffb000 0x7a003018ffff8c7e 0xef4006031ffff18f

def z974 : W := mkw 0x460160b0aa0b5850 0x08c02c1615416b0a 0x4601f0f8ff1ffc7a 0xc8c03e1f1fe3ff8f

def z975 : W := mkw 0x075600de0b404d00 0x20eac01bc16809a0 0xbffe00ff0fe07f87 0x37ffc01fe1fc0ff0

def z976 : W := mkw 0x91ba9d0005f48001 0x523753a000be9000 0xc1ffcf0000fe0000 0x183ff9e0001fc000

def z977 : W := mkw 0x284442fff0027af0 0xa508885ffe004f5e 0x280000fff0007fff 0xc500001ffe000fff

def z978 : W := mkw 0x9822010005f4a2a1 0x1304402000be9454 0x0000000000e00381 0x00000000001c0070

def z979 : W := mkw 0x27ddfefff0006a02 0xe4fbbfdffe000d40 0xe7fffffff0007000 0x3cfffffffe000e00

def z980 : W := mkw 0x27ddfefff0021040 0xe4fbbfdffe004208 0xe7fffffff01e0060 0xbcfffffffe03c00c

def z981 : W := mkw 0x4799bc902a094810 0x48f3379205412902 0xc7ffff1833018c1a 0x78ffffe306603183

def z982 : W := mkw 0x8776004e0fc02700 0x10eec009c1f804e0 0xbffe00ff0fe07f87 0x37ffc01fe1fc0ff0

def z983 : W := mkw 0x20c8de65c0000000 0x04191bccb8000000 0xe7ffffe7c0000000 0x3cfffffcf8000000

def z984 : W := mkw 0xc79bbc000b498001 0x58f3778001693000 0xd7ffff000f1f8000 0x3affffe001e3f000

def z985 : W := mkw 0xd7bbbd000ffd85a9 0x5af777a001ffb0b5 0xffffff18ffff8fff 0xffffffe31ffff1ff

def z986 : W := mkw 0x000a1701417080a0 0x000142e0282e1014 0xfa1e3f1ff3f18fff 0xff43c7e3fe7e31ff

def z987 : W := mkw 0x902201000ff40000 0x1204402001fe8000 0x100000000ffe0000 0x0200000001ffc000

def z988 : W := mkw 0x47ddfcfeaa0b5850 0x68fbbf9fd5416b0a 0xffffffffff1ffc7e 0xffffffffffe3ff8f

def z989 : W := mkw 0x27dc9edf50000000 0xe4fb93dbea000000 0x85fe0fe700000000 0x10bfc1fce0000000

def z990 : W := mkw 0x079dfcbab0000000 0xe0f3bf9756000000 0xe7fffff8f0000000 0x3cffffff1e000000

def z991 : W := mkw 0x2fddfefff00232e0 0xe5fbbfdffe00465c 0xfffffffffc1e73e5 0xbfffffffff83ce7c

def z992 : W := mkw 0x0799bc000a000000 0x40f3378001400000 0xd7ffff000f000000 0x3affffe001e00000

def z993 : W := mkw 0x877600de0fc06f02 0x30eec01bc1f80de0 0xfffe00ffcff07fe7 0xbfffc01ff9fe0ffc

def z994 : W := mkw 0xc02201000ffbfffa 0x1804402001ff7fff 0x180000000fffffff 0xc300000001ffffff

def z995 : W := mkw 0x10e0c96484b63240 0x021c192c9096c648 0xfde1cfe7ccfe73e5 0xbfbc39fcf99fce7c

def z996 : W := mkw 0x67ddbedf7a094810 0xecfbb7dbef412902 0x83fe3f1f33018c1a 0x507fc7e3e6603183

def z997 : W := mkw 0x47ddbcde0a094800 0x68fbb79bc1412900 0xffffffff0f1ffc06 0x3fffffffe1e3ff80

def z998 : W := mkw 0xdfbbbd000ffda2a1 0x5bf777a001ffb454 0xd7ffff000fff8381 0x3affffe001fff070

def z999 : W := mkw 0x20e0ca65c4823240 0x041c194cb8904648 0xfde1cfe7ccfe73e5 0xbfbc39fcf99fce7c

def z1000 : W := mkw 0x902201000ff4ef03 0x1204402001fe9de0 0x180000000fe07f87 0x0300000001fc0ff0

def z1001 : W := mkw 0x0799bc0000000000 0x40f3378000000000 0xffffff18f3118c7e 0xffffffe31e62318f

def z1002 : W := mkw 0x982201000ff632e0 0x1304402001fec65c 0x180000000ffe73e5 0x8300000001ffce7c

def z1003 : W := mkw 0x67ddfefff00b1050 0xecfbbfdffe01620a 0xfffffffff31f8c7e 0xfffffffffe63f18f

def z1004 : W := mkw 0x27ddfefffa025840 0xe4fbbfdfff404b08 0xffffffffff1e7c66 0xbfffffffffe3cf8c

def z1005 : W := mkw 0x27ddfefff0000508 0xe4fbbfdffe0000a1 0xe7fffffff0000c1a 0x7cfffffffe000183

def z1006 : W := mkw 0x27ddfefff0000000 0xe4fbbfdffe000000 0xe7fffffff0118078 0xfcfffffffe02300f

def z1007 : W := mkw 0x817600de05c06f02 0x302ec01bc0b80de0 0xbdfe00ff0ce07f87 0x37bfc01fe19c0ff0

def z1008 : W := mkw 0x8776004e0fc02702 0x30eec009c1f804e0 0xbffe00e70fe07385 0x37ffc01ce1fc0e70

def z1009 : W := mkw 0x877600de0fc06f02 0x30eec01bc1f80de0 0xbffe00ff0ff1ffff 0xf7ffc01fe1fe3fff

def z1010 : W := mkw 0x877600de2fc06f12 0x30eec01bc5f80de2 0xbffe00ff3fe07f9f 0x77ffc01fe7fc0ff3

def z1011 : W := mkw 0x27ddfcfeb0000000 0xe4fbbf9fd6000000 0xc7fffff830000000 0x38ffffff06000000

def z1012 : W := mkw 0x9822010005f637e2 0x1304402000bec6fc 0x180000000cfe73e5 0x83000000019fce7c

def z1013 : W := mkw 0x079dbe0b50000000 0x40f3b7c16a000000 0xc7ffff0700000000 0x38ffffe0e0000000

def z1014 : W := mkw 0x21ddfefff0000000 0xe43bbfdffe000000 0xe1fffffff0000000 0x1c3ffffffe000000

def z1015 : W := mkw 0x91ba9d0005f48001 0x523753a000be9000 0x85ffcf000cee0000 0x10bff9e0019dc000

def z1016 : W := mkw 0x21d8de65c0000000 0x443b1bccb8000000 0xe5ffcfe7c0000000 0x3cbff9fcf8000000

def z1017 : W := mkw 0x2799feb1f0000000 0xc4f33fd63e000000 0xe7fffff8f0000000 0x3cffffff1e000000

def z1018 : W := mkw 0xd7bbbd000ffd8001 0x5af777a001ffb000 0xf7ffff18ffff8000 0x3effffe31ffff000

def z1019 : W := mkw 0x079dbe9b70000000 0xe0f3b7d36e000000 0xe7ffff1ff0000000 0x3cffffe3fe000000

def z1020 : W := mkw 0x27ddfefff00005a8 0xe4fbbfdffe0000b5 0xfffffffff3118fff 0xfffffffffe6231ff

def z1021 : W := mkw 0x7889ff21d03f90e9 0x4f113fe43a07f21d 0x4001ff00f01f8078 0xc8003fe01e03f00f

def z1022 : W := mkw 0x67ddfefffa090000 0xecfbbfdfff412000 0xe7fffffff3018000 0x3cfffffffe603000

def z1023 : W := mkw 0x275c56fff0000000 0xa4eb8adffe000000 0xe7fe3ffff0000000 0x3cffc7fffe000000

def z1024 : W := mkw 0xd02321000ffd8001 0x1a04642001ffb000 0x5001f0000fff8000 0x0a003e0001fff000

def z1025 : W := mkw 0x21d4ca6fc0000000 0x243a994df8000000 0xe5ffcfe7c0000000 0x3cbff9fcf8000000

def z1026 : W := mkw 0x27ddfefffa004800 0xe4fbbfdfff400900 0xffffffffff11fc7e 0xffffffffffe23f8f

def z1027 : W := mkw 0x204442fff0027f52 0xa408885ffe004fea 0x280000fff0007fff 0xc500001ffe000fff

def z1028 : W := mkw 0xd7bbbd000ffd8001 0x5af777a001ffb000 0x95ffcf000fff8000 0x12bff9e001fff000

def z1029 : W := mkw 0x67d9fcf4aa0b5850 0xecfb3f9e95416b0a 0xfffffff8ff1ffc7e 0xffffffff1fe3ff8f

def z1030 : W := mkw 0x2fddfefff00210e0 0xe5fbbfdffe00421c 0xe7fffffff0000060 0xbcfffffffe00000c

def z1031 : W := mkw 0x877600de0fc06f02 0x30eec01bc1f80de0 0xffffc0ff0ffe7f87 0x3ffff81fe1ffcff0

def z1032 : W := mkw 0xd02241b0afffd851 0x1a04483615fffb0a 0x380000f8fffffc7e 0xc700001f1fffff8f

def z1033 : W := mkw 0x27ddbedf70000000 0xe4fbb7dbee000000 0xc7ffff1f30000000 0x38ffffe3e6000000

def z1034 : W := mkw 0x27dc9edf50000000 0xe4fb93dbea000000 0x83fe0f1f00000000 0x107fc1e3e0000000

def z1035 : W := mkw 0xd02201000ffdea03 0x1a04402001ffbd40 0x100000000ffff000 0x0200000001fffe00

def z1036 : W := mkw 0x2fddfefff0027af0 0xe5fbbfdffe004f5e 0xeffffffff0007fff 0xfdfffffffe000fff

def z1037 : W := mkw 0x66cdfefffa0b5850 0x0cd9bfdfff416b0a 0xffffffffff1ffc7e 0xffffffffffe3ff8f

def z1038 : W := mkw 0x27ddfefff0000000 0xe4fbbfdffe000000 0xeffffffff0000c7e 0xfdfffffffe00018f

def z1039 : W := mkw 0x8022010005f0a7aa 0x1004402000be14f5 0x0000000000e00381 0x00000000001c0070

def z1040 : W := mkw 0x2799fe21c0000000 0x44f33fc438000000 0xc7ffff00c0000000 0x38ffffe018000000

def z1041 : W := mkw 0xd7bbbd000ffd8001 0x5af777a001ffb000 0xffffffe00ffff004 0x3ffffffc01fffe00

def z1042 : W := mkw 0xd022010005fd8001 0x1a04402000bfb000 0x0000000000ff8000 0x00000000001ff000

def z1043 : W := mkw 0x8176004e05c02702 0x302ec009c0b804e0 0x85fe00e70ce07381 0x10bfc01ce19c0e70

def z1044 : W := mkw 0x20ccde6fd0000000 0x04199bcdfa000000 0xe5ffcfe7c0000000 0x3cbff9fcf8000000

def z1045 : W := mkw 0x21ddfe6ff0000000 0xe43bbfcdfe000000 0xe5ffffe7f0000000 0x3cbffffcfe000000

def z1046 : W := mkw 0xde2361b0afff7ff2 0x1bc46c3615ffeffe 0x7e01f0f8ffffffff 0xefc03e1f1fffffff

def z1047 : W := mkw 0x67ddfefffa094800 0xecfbbfdfff412900 0xffffffffff1ffc06 0x3fffffffffe3ff80

def z1048 : W := mkw 0x1022010005f48000 0x0204402000be9000 0x100000000fff8000 0x0200000001fff000

def z1049 : W := mkw 0xd02201000ffd85a9 0x1a04402001ffb0b5 0x100000000fff8381 0x0200000001fff070

def z1050 : W := mkw 0x0064004e04802200 0x000c8009c0900440 0xbffe00ff0ce07385 0x37ffc01fe19c0e70

def z1051 : W := mkw 0xd1ba9d000ffd8001 0x5a3753a001ffb000 0xd5ffcf000fff8000 0x3abff9e001fff000

def z1052 : W := mkw 0x7889ff21e03f90f1 0x4f113fe43c07f21e 0x4001ff00f01f8078 0xc8003fe01e03f00f

def z1053 : W := mkw 0x91fe9f4f55f4a7ab 0x723fd3e9eabe94f5 0x81fe0f0700e00381 0x103fc1e0e01c0070

def z1054 : W := mkw 0x9022010005f485a9 0x1204402000be90b5 0x1800000003f18fff 0xc3000000007e31ff

def z1055 : W := mkw 0x284442ffd0027fea 0x2508885ffa004ffd 0x280000fff0007fff 0xc500001ffe000fff

def z1056 : W := mkw 0xd62361b0afffddf9 0x1ac46c3615fffbbf 0x7e01f0f8ffffffff 0xefc03e1f1fffffff

def z1057 : W := mkw 0x284442ffc00232e0 0x2508885ff800465c 0x280000ffc00073e5 0x8500001ff8000e7c

def z1058 : W := mkw 0x27d4caffca025840 0x24fa995ff9404b08 0xffffcfffcf1e7c66 0xbffff9fff9e3cf8c

def z1059 : W := mkw 0xd7bbbd900ffdef03 0x5af777b201ffbde0 0xfffffff80fffff87 0x3fffffff01fffff0

def z1060 : W := mkw 0x38e0ca65c4863240 0x071c194cb890c648 0xfde1cfe7ccee7385 0x3fbc39fcf99dce70

def z1061 : W := mkw 0x019c9c0a10000000 0xe033938142000000 0x81fe0f0000000000 0x103fc1e000000000

def z1062 : W := mkw 0x38e0cb65f4b632e0 0x871c196cbe96c65c 0xfde1cfe7fcfe73e5 0xbfbc39fcff9fce7c

def z1063 : W := mkw 0x97ba9d000ff48001 0x52f753a001fe9000 0xd7ffcf000ffe0000 0x3afff9e001ffc000

def z1064 : W := mkw 0x20cc9e4f50000000 0x041993c9ea000000 0x81fe0f0700000000 0x103fc1e0e0000000

def z1065 : W := mkw 0xd7bbbd001ffd8009 0x5af777a003ffb001 0xd7ffff003fff8018 0x7affffe007fff003

def z1066 : W := mkw 0x27dc9e4f50000000 0xe4fb93c9ea000000 0x87fe0f0700000000 0x30ffc1e0e0000000

def z1067 : W := mkw 0x27ddfefff0000500 0xe4fbbfdffe0000a0 0xeffffffff0000f87 0x3dfffffffe0001f0

def z1068 : W := mkw 0x877600de0fc02200 0x30eec01bc1f80440 0xbffe00ff0fe07385 0x37ffc01fe1fc0e70

def z1069 : W := mkw 0x9022010005f48001 0x1204402000be9000 0x100000000cfe0000 0x02000000019fc000

def z1070 : W := mkw 0xd73321000ffd8001 0x5ae6642001ffb000 0x100000000fff8000 0x0200000001fff000

def z1071 : W := mkw 0x1822412085f6b7e8 0x0304482410bed6fd 0x7e01f0f8ffffffff 0xefc03e1f1fffffff

def z1072 : W := mkw 0x07d488de00000000 0x20fa911bc0000000 0xe7ffcfff00000000 0x3cfff9ffe0000000

def z1073 : W := mkw 0x07dc9cde00000000 0x60fb939bc0000000 0xa7fe0fff00000000 0x34ffc1ffe0000000

def z1074 : W := mkw 0xd7bbbc000fcd0001 0x5af7778001f9a000 0xd7ffff000fee0000 0x3affffe001fdc000

def z1075 : W := mkw 0xd1bbbd000ffd8001 0x5a3777a001ffb000 0xd1ffff000fff8000 0x1a3fffe001fff000

def z1076 : W := mkw 0x284442fff00210e0 0xa508885ffe00421c 0x200000fff0000060 0x8400001ffe00000c

def z1077 : W := mkw 0x066600de0fc06f00 0x00ccc01bc1f80de0 0xbffe00ff0fe07f87 0x37ffc01fe1fc0ff0

def z1078 : W := mkw 0x0718140000000000 0x00e3028000000000 0xc7fe3f0000000000 0x38ffc7e000000000

def z1079 : W := mkw 0xd7b9bd000ebd8001 0x5af737a001d7b000 0xc7ffff000c1f8000 0x38ffffe00183f000

def z1080 : W := mkw 0x3888df21c03690e1 0x47111be43806d21c 0x4001cf00c01e0060 0x880039e01803c00c

def z1081 : W := mkw 0x18e0894404b632e0 0x031c11288096c65c 0xfde1cfe70cfe73e5 0xbfbc39fce19fce7c

def z1082 : W := mkw 0x97bbbd000ff40000 0x52f777a001fe8000 0xd7ffff000ffe0000 0x3affffe001ffc000

def z1083 : W := mkw 0x67ddfefffa094810 0xecfbbfdfff412902 0xffffffffff01fc1e 0x7fffffffffe03f83

def z1084 : W := mkw 0x877600de05c02702 0x30eec01bc0b804e0 0xbffe00ff0ce07385 0x37ffc01fe19c0e70

def z1085 : W := mkw 0x27ddfefff0027f52 0xe4fbbfdffe004fea 0xeffffffff0007fff 0xfdfffffffe000fff

def z1086 : W := mkw 0x006600de05c06f02 0x200cc01bc0b80de0 0xbffe00ff0fe07f87 0x37ffc01fe1fc0ff0

def z1087 : W := mkw 0x20c4ca6fc0000000 0x0418994df8000000 0xe7ffcfffc0000000 0x3cfff9fff8000000

def z1088 : W := mkw 0x4089bc0000090000 0x4811378000012000 0x4001ff00001f8000 0x08003fe00003f000

def z1089 : W := mkw 0xd7b9bc000e8d0001 0x5af7378001d1a000 0x85ffcf000c0e0000 0x10bff9e00181c000

def z1090 : W := mkw 0x21989e0150000000 0xc43313c02a000000 0x81fe0f0000000000 0x103fc1e000000000

def z1091 : W := mkw 0xd7bbbd000ffd8001 0x5af777a001ffb000 0x97ffcf000fee0000 0x32fff9e001fdc000

def z1092 : W := mkw 0x21ddfe6ff0000000 0xe43bbfcdfe000000 0xe3ffff1ff0000000 0x3c7fffe3fe000000

def z1093 : W := mkw 0x1799bd0000340000 0x42f337a000068000 0xc7ffff00001e0000 0x38ffffe00003c000

def z1094 : W := mkw 0xe7f1e8f4ae8b7a52 0xfcfe3d1e95d16f4a 0x05e1c0e00c0e7000 0x00bc381c0181ce00

def z1095 : W := mkw 0x582201000ffffff8 0x0b04402001ffffff 0x180000000fffffff 0xc300000001ffffff

def z1096 : W := mkw 0xd1bbbd0005fd8001 0x5a3777a000bfb000 0xd3ffff0003ff8000 0x3a7fffe0007ff000

def z1097 : W := mkw 0xd7bbbd000ffdc801 0x5af777a001ffb900 0xdfffff000ffffc06 0x3bffffe001ffff80

def z1098 : W := mkw 0x07ddbcde30000000 0xe0fbb79bc6000000 0xe7ffffff30000000 0x3cffffffe6000000

def z1099 : W := mkw 0xd77600de0fcd6f03 0x3aeec01bc1f9ade0 0xbffe00ff0fee7f87 0x37ffc01fe1fdcff0

def z1100 : W := mkw 0x38e0cb65c4b632e0 0x071c196cb896c65c 0xfde1ffe7fcfff3fd 0xffbc3ffcff9ffe7f

def z1101 : W := mkw 0x67d5eaffea0b5850 0x2cfabd5ffd416b0a 0xffffffffff1ffc7e 0xffffffffffe3ff8f

def z1102 : W := mkw 0x802201000ff085a8 0x1004402001fe10b5 0x180000000ff18fff 0xc300000001fe31ff

def z1103 : W := mkw 0x91ba9d0005f48001 0x523753a000be9000 0xd7ffff000fff8000 0x3affffe001fff000

def z1104 : W := mkw 0x27d48adf40000000 0x24fa915be8000000 0xa7fe0fff00000000 0x34ffc1ffe0000000

def z1105 : W := mkw 0x56abbd000ffd8000 0x0ad577a001ffb000 0xd7ffff000fff8000 0x3affffe001fff000

def z1106 : W := mkw 0xc77720de0fc96f03 0x78eee41bc1f92de0 0xbffe00ff0fe07f87 0x37ffc01fe1fc0ff0

def z1107 : W := mkw 0x0799fc2080000000 0x40f33f8410000000 0xe7ffffe0c0000000 0x3cfffffc18000000

def z1108 : W := mkw 0x20cdfe6ff0000000 0xc419bfcdfe000000 0xe7fffffff0000000 0x3cfffffffe000000

def z1109 : W := mkw 0x000c170b503000a0 0x000182e16a060014 0xfa1e3f1ff3f18fff 0xff43c7e3fe7e31ff

def z1110 : W := mkw 0x20c0cb65c03210e0 0x0418196cb806421c 0xfde1cfe7ccfe73e5 0xbfbc39fcf99fce7c

def z1111 : W := mkw 0x21ddfe6ff0000000 0xe43bbfcdfe000000 0x81ffcf0700000000 0x103ff9e0e0000000

def z1112 : W := mkw 0x079dbe0b500005a8 0x40f3b7c16a0000b5 0xefffff1ff0000fff 0xfdffffe3fe0001ff

def z1113 : W := mkw 0xc71f349a3b49cd03 0xf8e3e693476939a0 0x021e301833018c02 0x0043c60306603180

def z1114 : W := mkw 0x479fbf0b5b7985a8 0x48f3f7e16b6f30b5 0xffffff1fffff8fff 0xffffffe3fffff1ff

def z1115 : W := mkw 0x0799bc0030000000 0xc0f3378006000000 0xc7ffff0030000000 0x38ffffe006000000

def z1116 : W := mkw 0x00604365c4b232e0 0x000c086cb896465c 0xfde1cfe7ccfe73e5 0xbfbc39fcf99fce7c

def z1117 : W := mkw 0xa7ddfefffa004802 0xf4fbbfdfff400900 0xe7fffffff0000000 0x3cfffffffe000000

def z1118 : W := mkw 0x6799fe21fa0b1050 0xccf33fc43f41620a 0xd7ffff00ff1f8078 0xfaffffe01fe3f00f

def z1119 : W := mkw 0x27ddfefff0021050 0xe4fbbfdffe00420a 0xe7fffffff0000078 0xfcfffffffe00000f

def z1120 : W := mkw 0x3889ff21f03690e8 0xc7113fe43e06d21d 0x4001ff00f01f8078 0xc8003fe01e03f00f

def z1121 : W := mkw 0x21d89c4400000000 0xe43b138880000000 0x81fe0f0000000000 0x103fc1e000000000

def z1122 : W := mkw 0x27ddfefff0021040 0xe4fbbfdffe004208 0xffffffffff1ffc7e 0xffffffffffe3ff8f

def z1123 : W := mkw 0xd7bbbd000ffda201 0x5af777a001ffb440 0xdfffff000ffff385 0x3bffffe001fffe70

def z1124 : W := mkw 0x400160b0aa0b5850 0x08002c1615416b0a 0x7801f0f8ff1ffc7e 0xcf003e1f1fe3ff8f

def z1125 : W := mkw 0x10a89d0004b40000 0x021513a000968000 0xd7ffff000cfe0000 0x3affffe0019fc000

def z1126 : W := mkw 0x27d9fc6480000000 0x44fb3f8c90000000 0xc7ffffe000000000 0x38fffffc00000000

def z1127 : W := mkw 0x67ddfefffa0b5df8 0xecfbbfdfff416bbf 0xffffffffff1fffff 0xffffffffffe3ffff

def z1128 : W := mkw 0x21dcde6fd0000000 0xe43b9bcdfa000000 0xa1fe0fe7c0000000 0x143fc1fcf8000000

def z1129 : W := mkw 0x07ddbc4e00000000 0x60fbb789c0000000 0xc7ffff0700000000 0x38ffffe0e0000000

def z1130 : W := mkw 0x877600de0fc06f02 0x30eec01bc1f80de0 0xadfe00ff0ce07f87 0x15bfc01fe19c0ff0

def z1131 : W := mkw 0x77ddfefff00d0001 0xeefbbfdffe01a000 0xe7fffffff00e0000 0x3cfffffffe01c000

def z1132 : W := mkw 0x4799bc000a090000 0x48f3378001412000 0xc7ffff0003018000 0x38ffffe000603000

def z1133 : W := mkw 0xd7bbbd002ffd8011 0x5af777a005ffb002 0xd7ffff003fff8018 0x7affffe007fff003

def z1134 : W := mkw 0x27d9fcf4a0000000 0xe4fb3f9e94000000 0xe7fffff8f0000000 0x3cffffff1e000000

def z1135 : W := mkw 0x67ddfefffa0b5850 0xecfbbfdfff416b0a 0xe7fffffffc1ff078 0xfcffffffff83fe0f

def z1136 : W := mkw 0x7ff9ff65cebf32e0 0x4fff3fecb9d7e65c 0xffffffe7cffff3e5 0xbffffffcf9fffe7c

def z1137 : W := mkw 0x817600de05c06f02 0x302ec01bc0b80de0 0x81fe00e700e07381 0x103fc01ce01c0e70

def z1138 : W := mkw 0xd82201000fffb7e9 0x1b04402001fff6fd 0x180000000fffffff 0xc300000001ffffff

def z1139 : W := mkw 0x27ddbedf70000000 0xe4fbb7dbee000000 0xa7fe3fff30000000 0x34ffc7ffe6000000

def z1140 : W := mkw 0x0799be0140000000 0x40f337c028000000 0xe7ffff07c0000000 0x3cffffe0f8000000

def z1141 : W := mkw 0x27dcdeffd0000000 0x24fb9bdffa000000 0xe7fffffff0000000 0x3cfffffffe000000

def z1142 : W := mkw 0xd7bbbd902ffdc811 0x5af777b205ffb902 0xffffff18ffff8c7e 0xffffffe31ffff18f

def z1143 : W := mkw 0xd7bbbd902ffdc811 0x5af777b205ffb902 0xd7ffff000fff8000 0x3affffe001fff000

def z1144 : W := mkw 0xd62361b0afffd851 0x1ac46c3615fffb0a 0x1401c0e00ffff000 0x0280381c01fffe00

def z1145 : W := mkw 0x27ddfefffa025850 0xe4fbbfdfff404b0a 0xffffffffff007c7e 0xffffffffffe00f8f

def z1146 : W := mkw 0xd79bbd000b7d8001 0x5af377a0016fb000 0xc7ffff00031f8000 0x38ffffe00063f000

def z1147 : W := mkw 0x27ddfefff0000000 0xe4fbbfdffe000000 0x87ffffff30000000 0x10ffffffe6000000

def z1148 : W := mkw 0xd02201000ffda201 0x1a04402001ffb440 0x180000000ffff385 0x0300000001fffe70

def z1149 : W := mkw 0xd7bbbd000ffd8001 0x5af777a001ffb000 0xdfffff000fff8c7e 0xfbffffe001fff18f

def z1150 : W := mkw 0xd02201000fffddf9 0x1a04402001fffbbf 0x180000000fffffff 0xc300000001ffffff

def z1151 : W := mkw 0x27d9be4540000000 0x44fb37c8a8000000 0xc7ffff0700000000 0x38ffffe0e0000000

def z1152 : W := mkw 0xd62321000ffd85a9 0x1ac4642001ffb0b5 0x7e01f018ffff8fff 0xefc03e031ffff1ff

def z1153 : W := mkw 0x471934000a090000 0x48e3268001412000 0x021e300003018000 0x0043c60000603000

def z1154 : W := mkw 0x27d9fcf4a0000000 0xe4fb3f9e94000000 0x85ffcfe000000000 0x10bff9fc00000000

def z1155 : W := mkw 0xd82201000fffb241 0x1b04402001fff648 0x100000000ffff000 0x0200000001fffe00

def z1156 : W := mkw 0x67ddfefff00b1050 0xecfbbfdffe01620a 0xe7fffffff00e0000 0x3cfffffffe01c000

def z1157 : W := mkw 0xd82201000fff7ff2 0x1b04402001ffeffe 0x180000000fffffff 0xc300000001ffffff

def z1158 : W := mkw 0x5199bd00003d8001 0x4a3337a00007b000 0xc1ffff00001f8000 0x183fffe00003f000

def z1159 : W := mkw 0x902201000ff48001 0x1204402001fe9000 0x100000000fe00000 0x0200000001fc0000

def z1160 : W := mkw 0x1822010005f637e0 0x0304402000bec6fc 0x180000000ffe7fe7 0x8300000001ffcffc

def z1161 : W := mkw 0xd02201000ffd8001 0x1a04402001ffb000 0x520030000fff8000 0x2a40060001fff000

def z1162 : W := mkw 0xc77720de0fc96f02 0x38eee41bc1f92de0 0xbfffc0ff0fee7f87 0x37fff81fe1fdcff0

def z1163 : W := mkw 0x8066004e0fc06f02 0x100cc009c1f80de0 0xbffe00ff0fe07f87 0x37ffc01fe1fc0ff0

def z1164 : W := mkw 0x27ddfefff0004800 0xe4fbbfdffe000900 0xeffffffff0007c06 0x3dfffffffe000f80

def z1165 : W := mkw 0x019c9e0b50000000 0x403393c16a000000 0xe3fe3f1ff0000000 0x3c7fc7e3fe000000

def z1166 : W := mkw 0x0080880000000000 0x0010110000000000 0xd5e1cf000c1e0000 0x3abc39e00183c000

def z1167 : W := mkw 0x2844426fd00232e0 0xa508884dfa00465c 0x280000e7c00073e5 0x8500001cf8000e7c

def z1168 : W := mkw 0x21dc9e4f500005a8 0xe43b93c9ea0000b5 0xa9fe0f1ff0000fff 0xd53fc1e3fe0001ff

def z1169 : W := mkw 0x204442fff0021040 0xa408885ffe004208 0x280000fff0007064 0x8500001ffe000e0c

def z1170 : W := mkw 0x67ddfefffa094810 0xecfbbfdfff412902 0xf7ffffffff1f8c1a 0x7effffffffe3f183

def z1171 : W := mkw 0xd02201000ffd8001 0x1a04402001ffb000 0x5401c0000fff8000 0x2a80380001fff000

def z1172 : W := mkw 0x008c9e0b50000000 0x001193c16a000000 0xe7ffff1ff0000000 0x3cffffe3fe000000

def z1173 : W := mkw 0x27ddfefff0000000 0xe4fbbfdffe000000 0xfffffffffc007004 0x3fffffffff800e00

def z1174 : W := mkw 0x0799be0150000000 0x40f337c02a000000 0xc7ffff00f0000000 0x38ffffe01e000000

def z1175 : W := mkw 0x877720de2fc06f02 0x30eee41bc5f80de0 0xbffe30ff3fe07f87 0x37ffc61fe7fc0ff0

def z1176 : W := mkw 0x27ddbe4f50000000 0xe4fbb7c9ea000000 0x83fe3f0700000000 0x107fc7e0e0000000

def z1177 : W := mkw 0x877600de0fc06f02 0x30eec01bc1f80de0 0xa7fe00ff0ce07381 0x34ffc01fe19c0e70

def z1178 : W := mkw 0x38e0cb65c4b632e0 0x071c196cb896c65c 0xc5e1cfe7ccfe73e1 0x98bc39fcf99fce7c

def z1179 : W := mkw 0x21dc9e4f50000000 0xe43b93c9ea000000 0x83fe3f1f30000000 0x107fc7e3e6000000

def z1180 : W := mkw 0x075c16df50006faa 0x20eb82dbea000df5 0xeffe3ffff0007fff 0xfdffc7fffe000fff

def z1181 : W := mkw 0xd7f1e8f4ae8f7a53 0x7afe3d1e95d1ef4a 0x05e1c0e00c0e7000 0x00bc381c0181ce00

def z1182 : W := mkw 0x27ddfefff0000000 0xe4fbbfdffe000000 0xfffffffff0e00385 0x3ffffffffe1c0070

def z1183 : W := mkw 0x27ddbe4f50000000 0xe4fbb7c9ea000000 0xe7ffff1ff0000000 0x3cffffe3fe000000

def z1184 : W := mkw 0x877600de0fc06f02 0x30eec01bc1f80de0 0xbffe00ffffe07fff 0xf7ffc01ffffc0fff

def z1185 : W := mkw 0x0066004e05c02700 0x000cc009c0b804e0 0xbdfe00e70ce07385 0x37bfc01ce19c0e70

def z1186 : W := mkw 0x27ddfefff0008008 0xe4fbbfdffe001001 0xe7fffffff0018018 0x7cfffffffe003003

def z1187 : W := mkw 0x019c9e0b50000000 0x403393c16a000000 0x81fe0f0700000000 0x103fc1e0e0000000

def z1188 : W := mkw 0xd7bbbd900ffd8001 0x5af777b201ffb000 0xf7fffff80fff8000 0x3effffff01fff000

def z1189 : W := mkw 0x806600de05c06f02 0x300cc01bc0b80de0 0x280000ff00e07f87 0x0500001fe01c0ff0

def z1190 : W := mkw 0x27ddbedf50000000 0xe4fbb7dbea000000 0xe7ffffff00000000 0x3cffffffe0000000

def z1191 : W := mkw 0x0770004404802200 0x00ee000880900440 0xbffe00e70ce07385 0x37ffc01ce19c0e70

def z1192 : W := mkw 0x7889ff21f03f90e1 0xcf113fe43e07f21c 0x4001ff00f01f8060 0x88003fe01e03f00c

def z1193 : W := mkw 0x21dc9e4f50000000 0xe43b93c9ea000000 0xc1fe3f07f0000000 0x183fc7e0fe000000

def z1194 : W := mkw 0x3888df21d03610e0 0x07111be43a06c21c 0x4001ff00f01e0060 0x88003fe01e03c00c

def z1195 : W := mkw 0x079dfebbf0000000 0x40f3bfd77e000000 0xe7fffffff0000000 0x3cfffffffe000000

def z1196 : W := mkw 0xd02201000ffda703 0x1a04402001ffb4e0 0x100000000fff8381 0x0200000001fff070

def z1197 : W := mkw 0x877600de0fc06f02 0x30eec01bc1f80de0 0x87fe00ff0fe07f83 0x10ffc01fe1fc0ff0

def z1198 : W := mkw 0xd0a3a9000ffd8001 0x5a14752001ffb000 0x1001c0000fff8000 0x0200380001fff000

def z1199 : W := mkw 0xd7bbbd000ffd8001 0x5af777a001ffb000 0x47ffff000f1f8000 0x08ffffe001e3f000

def z1200 : W := mkw 0x982201000ff6ffea 0x1304402001fedffd 0x180000000fffffff 0xc300000001ffffff

def z1201 : W := mkw 0x10a0cb21c4b610e0 0x021419643896c21c 0xfde1cfe7ccfe73e5 0xbfbc39fcf99fce7c

def z1202 : W := mkw 0x3889ff21c03610e0 0x47113fe43806c21c 0x4001ff00c01e0060 0x88003fe01803c00c

def z1203 : W := mkw 0xde2361b0affffaf1 0x1bc46c3615ffff5e 0x7e01f0f8ffffffff 0xefc03e1f1fffffff

def z1204 : W := mkw 0xd62361b0afffff53 0x1ac46c3615ffffea 0x7e01f0f8ffffffff 0xefc03e1f1fffffff

def z1205 : W := mkw 0xe7ddfefffa090001 0xfcfbbfdfff412000 0xe7fffffff0000000 0x3cfffffffe000000

def z1206 : W := mkw 0x67d9fef5ea0b5850 0x4cfb3fdebd416b0a 0xffffffffff1ffc7e 0xffffffffffe3ff8f

def z1207 : W := mkw 0x17bbbd0005f48000 0x42f777a000be9000 0xd7ffff000fff8000 0x3affffe001fff000

def z1208 : W := mkw 0x21dc9edf70000000 0xe43b93dbee000000 0x81fe0f1f30000000 0x103fc1e3e6000000

def z1209 : W := mkw 0x27ddbe4f50000000 0xe4fbb7c9ea000000 0x85ffcf0700000000 0x10bff9e0e0000000

def z1210 : W := mkw 0x27ddfefff0000000 0xe4fbbfdffe000000 0xf7fffffff3118000 0x3efffffffe623000

def z1211 : W := mkw 0x07d9bc4400000000 0x40fb378880000000 0xe7ffffe700000000 0x3cfffffce0000000

def z1212 : W := mkw 0x2fddfefff00237e8 0xe5fbbfdffe0046fd 0xeffffffff0007fff 0xfdfffffffe000fff

def z1213 : W := mkw 0x21dc9e4f50000000 0xe43b93c9ea000000 0xfbfe3f1ff3118c7e 0xff7fc7e3fe62318f

def z1214 : W := mkw 0xd7bbbd000ffd8001 0x5af777a001ffb000 0xc3ffff0003ff8000 0x187fffe0007ff000

def z1215 : W := mkw 0xd7bbbd000ffd8509 0x5af777a001ffb0a1 0xd7ffff000fff8c1a 0x7affffe001fff183

def z1216 : W := mkw 0x67ddfefffa0b5850 0xecfbbfdfff416b0a 0xfffffffffc1e7064 0xbfffffffff83ce0c

def z1217 : W := mkw 0xd02201000fffff53 0x1a04402001ffffea 0x180000000fffffff 0xc300000001ffffff

def z1218 : W := mkw 0xd62321000ffd8001 0x1ac4642001ffb000 0x120030000fff8000 0x0240060001fff000

def z1219 : W := mkw 0x8176004e05c02702 0x302ec009c0b804e0 0xbffe00ff0fe07f87 0x37ffc01fe1fc0ff0

def z1220 : W := mkw 0x0062004405c02200 0x000c400880b80440 0xbffe00e70fe07385 0x37ffc01ce1fc0e70

def z1221 : W := mkw 0x000e170b517085a8 0x0001c2e16a2e10b5 0xc21e3f1ff3f18ffb 0xd843c7e3fe7e31ff

def z1222 : W := mkw 0x0790880000000000 0x00f2110000000000 0xc7ffcf0000000000 0x38fff9e000000000

def z1223 : W := mkw 0x38e0c96484b63240 0x071c192c9096c648 0xfde1cfe70cfe7385 0x3fbc39fce19fce70

def z1224 : W := mkw 0x877600de3fc06f02 0xb0eec01bc7f80de0 0xbffe00ff3fe07f87 0x37ffc01fe7fc0ff0

def z1225 : W := mkw 0x802201000ff06fa2 0x1004402001fe0df4 0x180000000ff07fe7 0x8300000001fe0ffc

def z1226 : W := mkw 0x27ddfefff0000000 0xe4fbbfdffe000000 0xc5ffffe7f0000000 0x18bffffcfe000000

def z1227 : W := mkw 0xd62321000ffd8001 0x1ac4642001ffb000 0x1401c0000fff8000 0x0280380001fff000

def z1228 : W := mkw 0xd02201000ffdefab 0x1a04402001ffbdf5 0x180000000fffffff 0xc300000001ffffff

def z1229 : W := mkw 0x000e170b517085a8 0x0001c2e16a2e10b5 0xfe1fff1fffff8fff 0xffc3ffe3fffff1ff

def z1230 : W := mkw 0xd7bbbd000ffd8001 0x5af777a001ffb000 0xd7ffff183fff8c1a 0x7affffe307fff183

def z1231 : W := mkw 0xd02201000fff9041 0x1a04402001fff208 0x180000000ffff064 0x8300000001fffe0c

def z1232 : W := mkw 0x67ddfefff00b1050 0xecfbbfdffe01620a 0xfffffffffc1ff07c 0xffffffffff83fe0f

def z1233 : W := mkw 0x460120900a094800 0x08c0241201412900 0x7e01f0f8ff1ffc7e 0xefc03e1f1fe3ff8f

def z1234 : W := mkw 0x67ddfefffa090000 0xecfbbfdfff412000 0xffffffffff1f8c7e 0xffffffffffe3f18f

def z1235 : W := mkw 0xd02b35000ffd8001 0x5a0566a001ffb000 0x100030000fff8000 0x0200060001fff000

def z1236 : W := mkw 0x27ddfefff0025850 0xe4fbbfdffe004b0a 0xe7fffffff0007000 0x3cfffffffe000e00

def z1237 : W := mkw 0x9822010005f6b2e1 0x1304402000bed65c 0x180000000cfe73e5 0x83000000019fce7c

def z1238 : W := mkw 0xd7bbbd900ffdc801 0x5af777b201ffb900 0xd7ffff180fff8c02 0x3affffe301fff180

def z1239 : W := mkw 0x2199fe21f0000000 0xc4333fc43e000000 0xc1ffff00f0000000 0x183fffe01e000000

def z1240 : W := mkw 0x67ddfefff00b5850 0xecfbbfdffe016b0a 0xeffffffff01ffc7e 0xfdfffffffe03ff8f

def z1241 : W := mkw 0x27ddfefff0000000 0xe4fbbfdffe000000 0xf7fffffffc1e0000 0x3effffffff83c000

def z1242 : W := mkw 0x479dfcbaba0b5850 0xe8f3bf9757416b0a 0xfffffff8ff1ffc7e 0xffffffff1fe3ff8f

def z1243 : W := mkw 0xd7bbbd000ffd8001 0x5af777a001ffb000 0xd7ffff00ffff8078 0xfaffffe01ffff00f

def z1244 : W := mkw 0x67ddfefffa0b5850 0xecfbbfdfff416b0a 0xeffffffffc0e7c7e 0xfdffffffff81cf8f

def z1245 : W := mkw 0xd7bbbd000ffd8001 0x5af777a001ffb000 0x87ffff000fef8000 0x10ffffe001fdf000

def z1246 : W := mkw 0x27ddfefff0004d02 0xe4fbbfdffe0009a0 0xe7fffffff0000c02 0x3cfffffffe000180

def z1247 : W := mkw 0xd02201000ffd8001 0x1a04402001ffb000 0x180000000fff8c7e 0xc300000001fff18f

def z1248 : W := mkw 0x27d4cafff0000000 0xa4fa995ffe000000 0xe7ffcffff0000000 0x3cfff9fffe000000

def z1249 : W := mkw 0x27dcdefff0000000 0xe4fb9bdffe000000 0xa7fe0ffff0000000 0x34ffc1fffe000000

def z1250 : W := mkw 0x38e0cb65c4b632e0 0x071c196cb896c65c 0xd5e1cfe70cfe7381 0x3abc39fce19fce70

def z1251 : W := mkw 0x67ddfefffa094810 0xecfbbfdfff412902 0xfffffffff3118c7e 0xfffffffffe62318f

def z1252 : W := mkw 0x0006030b517085a8 0x0000c0616a2e10b5 0x2800001ff0e00fff 0xc5000003fe1c01ff

def z1253 : W := mkw 0x0799fc2080021040 0x40f33f8410004208 0xffffffe0cc1e7064 0xbffffffc1983ce0c

def z1254 : W := mkw 0xfff1e8f4ae8f7a52 0x3ffe3d1e95d1ef4a 0x05e1c0e00c0e7000 0x00bc381c0181ce00

def z1255 : W := mkw 0x27ddbedf70000000 0xe4fbb7dbee000000 0xe3fe3f1ff0000000 0x3c7fc7e3fe000000

def z1256 : W := mkw 0x079dbc0a00000000 0x40f3b78140000000 0xe7ffff1f00000000 0x3cffffe3e0000000

def z1257 : W := mkw 0x284442fff0023240 0xa508885ffe004648 0x200000fff0007000 0x0400001ffe000e00

def z1258 : W := mkw 0xd7bbbd900ffdc803 0x7af777b201ffb900 0xd7ffff000fff8000 0x3affffe001fff000

def z1259 : W := mkw 0x0799bc0000000000 0x40f3378000000000 0xd7ffff0003118000 0x3affffe000623000

def z1260 : W := mkw 0x27ddfefff0000000 0xe4fbbfdffe000000 0xc3ffff1ff0000000 0x187fffe3fe000000

def z1261 : W := mkw 0x2799fc20a0000000 0xc4f33f8414000000 0xc7ffff0000000000 0x38ffffe000000000

def z1262 : W := mkw 0x077400de04806f02 0x20ee801bc0900de0 0xbffe00ff0ce07f87 0x37ffc01fe19c0ff0

def z1263 : W := mkw 0xb86643ffcff67fe2 0x370cc87ff9fecffc 0x380000ffcffe7fe7 0x8700001ff9ffcffc

def z1264 : W := mkw 0xd7bbbd000ffd8501 0x5af777a001ffb0a0 0xdfffff000fff8f87 0x3bffffe001fff1f0

def z1265 : W := mkw 0x38e0cb65d4b632e8 0x071c196cba96c65d 0xfde1cfe7fcfe73fd 0xffbc39fcff9fce7f

def z1266 : W := mkw 0x284442ffe0027ff2 0x2508885ffc004ffe 0x280000fff0007fff 0xc500001ffe000fff

def z1267 : W := mkw 0x877600de0fc0ef0a 0x30eec01bc1f81de1 0xbffe00ff0fe1ff9f 0x77ffc01fe1fc3ff3

def z1268 : W := mkw 0x471160b0aa0b5850 0xe8e22c1615416b0a 0x7e01f0f8ff1ffc7e 0xefc03e1f1fe3ff8f

def z1269 : W := mkw 0x21dc9e4f50000000 0xe43b93c9ea000000 0xc3fe3f0700000000 0x387fc7e0e0000000

def z1270 : W := mkw 0x8176004e05c02702 0x302ec009c0b804e0 0xa9fe00e700e07385 0x153fc01ce01c0e70

def z1271 : W := mkw 0x67ddfefffa0b5850 0xecfbbfdfff416b0a 0x85ffcfe70c0e7000 0x10bff9fce181ce00

def z1272 : W := mkw 0x20ccde6fd0021040 0x04199bcdfa004208 0xffffffffff1ffc7e 0xffffffffffe3ff8f

def z1273 : W := mkw 0x38e0cb65c4b632e0 0x071c196cb896c65c 0xffe1cfffcffe7fe7 0xbffc39fff9ffcffc

def z1274 : W := mkw 0x2844426fc00237e0 0x0508884df80046fc 0x280000ffc0007fe7 0x8500001ff8000ffc

def z1275 : W := mkw 0x27ddfefff0000000 0xe4fbbfdffe000000 0xfffffffff0100064 0xbffffffffe02000c

def z1276 : W := mkw 0x471160b0aa0b5850 0x08e22c1615416b0a 0xfffff0f8ff1ffc7e 0xfffffe1f1fe3ff8f

def z1277 : W := mkw 0x38e0cb65c4b632e0 0x071c196cb896c65c 0x9de1cfe70cfe73e5 0x93bc39fce19fce7c

def z1278 : W := mkw 0xc71f349a3b49cd1a 0x38e3e693476939a3 0x021e301833018c1a 0x4043c60306603183

def z1279 : W := mkw 0x0008140000000000 0x0001028000000000 0xd21e3f0003118000 0x3a43c7e000623000

def z1280 : W := mkw 0x2844426fc00237e2 0x2508884df80046fc 0x280000e7c00073e5 0x8500001cf8000e7c

def z1281 : W := mkw 0x6fddfefffa0b7af0 0xedfbbfdfff416f5e 0xffffffffff1fffff 0xffffffffffe3ffff

def z1282 : W := mkw 0x07d9bcd400000000 0x60fb379a80000000 0xc7ffffe000000000 0x38fffffc00000000

def z1283 : W := mkw 0xd7b3a9000ffd0001 0x5af6752001ffa000 0xd7ffcf000ffe0000 0x3afff9e001ffc000

def z1284 : W := mkw 0xd62361b0affd8001 0x1ac46c3615ffb000 0x7601f0f8ffff8000 0x2ec03e1f1ffff000

def z1285 : W := mkw 0x000e150a01708500 0x0001c2a1402e10a0 0xfa1e3f1ff3f18fff 0xff43c7e3fe7e31ff

def z1286 : W := mkw 0x91b2890005f40000 0x1236512000be8000 0xd5ffcf000cfe0000 0x3abff9e0019fc000

def z1287 : W := mkw 0x877600de0fc06f02 0x30eec01bc1f80de0 0xbdfe00e70ce07385 0x37bfc01ce19c0e70

def z1288 : W := mkw 0xc71f349a3b49cd19 0x58e3e693476939a3 0x021e301833018c1a 0x4043c60306603183

def z1289 : W := mkw 0xf8624365cfffb2e1 0x1f0c486cb9fff65c 0x380000e7cffff3e5 0x8700001cf9fffe7c

def z1290 : W := mkw 0xd62321902ffdc811 0x1ac4643205ffb902 0x120030183fff8c1a 0x4240060307fff183

def z1291 : W := mkw 0x400040208a0b5850 0x0800080411416b0a 0x7e01f0f8ff1ffc7e 0xefc03e1f1fe3ff8f

def z1292 : W := mkw 0x01dc9c4e00000000 0x603b9389c0000000 0x81fe0f0700000000 0x103fc1e0e0000000

def z1293 : W := mkw 0x27ddfe6ff0000000 0xe4fbbfcdfe000000 0xc7ffff07f0000000 0x38ffffe0fe000000

def z1294 : W := mkw 0x97ba9d000ff48000 0x12f753a001fe9000 0xd7ffff000fff8000 0x3affffe001fff000

def z1295 : W := mkw 0x27ddfefff0006faa 0xe4fbbfdffe000df5 0xeffffffff0007fff 0xfdfffffffe000fff

def z1296 : W := mkw 0x079dbc9a30000000 0xe0f3b79346000000 0x83fe3f1830000000 0x107fc7e306000000

def z1297 : W := mkw 0x27ddfefff0000000 0xe4fbbfdffe000000 0xc7ffffe700000000 0x38fffffce0000000

def z1298 : W := mkw 0x1822010005f6b7e8 0x0304402000bed6fd 0x180000000cfe73e5 0x83000000019fce7c

def z1299 : W := mkw 0x0022010005f0a7a8 0x0004402000be14f5 0x180000000ff1ffff 0xc300000001fe3fff

def z1300 : W := mkw 0x9022010005f485a9 0x1204402000be90b5 0x0000000000e00381 0x00000000001c0070

def z1301 : W := mkw 0x07989c0000000000 0x40f3138000000000 0x87fe0f0000000000 0x30ffc1e000000000

def z1302 : W := mkw 0x21dc9e4f50000000 0xe43b93c9ea000000 0xc5ffcf0700000000 0x38bff9e0e0000000

def z1303 : W := mkw 0x077600de05c02700 0x20eec01bc0b804e0 0xbffe00ff0fe07f87 0x37ffc01fe1fc0ff0

def z1304 : W := mkw 0x079dbc0a10000000 0x40f3b78142000000 0xc7ffff1830000000 0x38ffffe306000000

def z1305 : W := mkw 0x817600de05c06f02 0x302ec01bc0b80de0 0xbbfe00ff03e07f87 0x377fc01fe07c0ff0

def z1306 : W := mkw 0x67ddfefff0090000 0xecfbbfdffe012000 0xe7fffffff01f8000 0x3cfffffffe03f000

def z1307 : W := mkw 0x67d9fcf4aa0b5850 0xecfb3f9e95416b0a 0xd7ffffe00f1ff000 0x3afffffc01e3fe00

def z1308 : W := mkw 0x877720de0fc06f02 0x30eee41bc1f80de0 0xfffff0ff0fe07f87 0x3ffffe1fe1fc0ff0

def z1309 : W := mkw 0x877720de2fc06f02 0xf0eee41bc5f80de0 0xbffe00ff0fe07f87 0x37ffc01fe1fc0ff0

def z1310 : W := mkw 0x67ddfefffa090000 0xecfbbfdfff412000 0xe7fffffffc0e0000 0x3cffffffff81c000

def z1311 : W := mkw 0x07ddfcfea0000000 0x60fbbf9fd4000000 0xe7fffffff0000000 0x3cfffffffe000000

def z1312 : W := mkw 0x877600de0fc06f02 0x30eec01bc1f80de0 0x9dfe00e70fe07f87 0x13bfc01ce1fc0ff0

def z1313 : W := mkw 0x802201000ff0ef02 0x1004402001fe1de0 0x180000000ff1ff87 0x0300000001fe3ff0

def z1314 : W := mkw 0xd02201000ffdcd03 0x1a04402001ffb9a0 0x100000000fff8c02 0x0200000001fff180

def z1315 : W := mkw 0x8172004405c02200 0x102e400880b80440 0xbdfe00e70ce07385 0x37bfc01ce19c0e70

def z1316 : W := mkw 0x0006030b417005a0 0x0000c061682e00b4 0xfa1e3f1ff3f18fff 0xff43c7e3fe7e31ff

def z1317 : W := mkw 0x071c160b50000000 0x00e382c16a000000 0xe7fe3f1ff0000000 0x3cffc7e3fe000000

def z1318 : W := mkw 0x40016020a00b1050 0x08002c041401620a 0x7e01f0f8ff1ffc7e 0xefc03e1f1fe3ff8f

def z1319 : W := mkw 0x3fddfefff0061040 0xe7fbbfdffe00c208 0xe7fffffff00e0000 0x3cfffffffe01c000

def z1320 : W := mkw 0x27ddfefff0000000 0xe4fbbfdffe000000 0xfffffffff3000c06 0x3ffffffffe600180

def z1321 : W := mkw 0x21d89e4540000000 0x443b13c8a8000000 0x81fe0f0700000000 0x103fc1e0e0000000

def z1322 : W := mkw 0xd7bbbd902ffdc811 0x5af777b205ffb902 0xfffffff83ffffc1e 0x7fffffff07ffff83

def z1323 : W := mkw 0xc7ffbcde0fc96f02 0x78fff79bc1f92de0 0xffffffff0fffff87 0x3fffffffe1fffff0

def z1324 : W := mkw 0x877200440fc06f02 0x10ee400881f80de0 0xbffe00e70fe07f87 0x37ffc01ce1fc0ff0

def z1325 : W := mkw 0x21d48a4f40000000 0x243a9149e8000000 0x81fe0f0700000000 0x103fc1e0e0000000

def z1326 : W := mkw 0x27d9fef5e0000000 0x44fb3fdebc000000 0xe7fffffff0000000 0x3cfffffffe000000

def z1327 : W := mkw 0x20cc9e4f50000000 0x041993c9ea000000 0xe3fe3f1ff0000000 0x3c7fc7e3fe000000

def z1328 : W := mkw 0xc77600de0fc96f12 0x38eec01bc1f92de2 0xbffe00ff0fe1ff9f 0x77ffc01fe1fc3ff3

def z1329 : W := mkw 0xd7bbbd000ffd8001 0x5af777a001ffb000 0xd5ffcf000cfe0000 0x3abff9e0019fc000

def z1330 : W := mkw 0x27ddfefff00000a8 0xe4fbbfdffe000015 0xe7fffffff0000078 0xfcfffffffe00000f

def z1331 : W := mkw 0x9e2241b08ff67fe2 0x13c4483611fecffc 0x7e01c0f8cffe7fe7 0xafc0381f19ffcffc

def z1332 : W := mkw 0x4799bc000a0b5850 0x48f3378001416b0a 0xdfffff000f1ffc7e 0xfbffffe001e3ff8f

def z1333 : W := mkw 0x802201000ff08000 0x1004402001fe1000 0x100000000ff18000 0x0200000001fe3000

def z1334 : W := mkw 0x67ddfefff0090010 0xecfbbfdffe012002 0xe7fffffff0018018 0x7cfffffffe003003

def z1335 : W := mkw 0x079dbc9a00000000 0x60f3b79340000000 0xc7ffff1800000000 0x38ffffe300000000

def z1336 : W := mkw 0x27d5eaffe0000000 0x24fabd5ffc000000 0xe7fffffff0000000 0x3cfffffffe000000

def z1337 : W := mkw 0x9822010005f427a2 0x1304402000be84f4 0x0000000000e00381 0x00000000001c0070

def z1338 : W := mkw 0xc77720de2fc96f12 0x38eee41bc5f92de2 0xfffe30fffff1ffff 0xffffc61ffffe3fff

def z1339 : W := mkw 0x060160b0a0021040 0x00c02c1614004208 0x7e01f0f8ff1ffc7e 0xefc03e1f1fe3ff8f

def z1340 : W := mkw 0x1822010005f6b2e0 0x0304402000bed65c 0x180000000ffff3e5 0x8300000001fffe7c

def z1341 : W := mkw 0x67d9fe65ca0b1040 0x4cfb3fccb9416208 0xffffffe7cf1ff064 0xbffffffcf9e3fe0c

def z1342 : W := mkw 0xd62201900ffdc801 0x1ac4403201ffb900 0x3e0000f80ffffc06 0x27c0001f01ffff80

def z1343 : W := mkw 0xc71160b0aa0b5852 0x38e22c1615416b0a 0x7e01f0f8ff1ffc7e 0xefc03e1f1fe3ff8f

def z1344 : W := mkw 0xd7bbbd000ffdea03 0x5af777a001ffbd40 0xd7ffff000ffff000 0x3affffe001fffe00

def z1345 : W := mkw 0xd0236120afff9051 0x1a046c2415fff20a 0x5001f000ffff8078 0xca003e001ffff00f

def z1346 : W := mkw 0x21ddbe4f70000000 0xe43bb7c9ee000000 0x81fe3f0730000000 0x103fc7e0e6000000

def z1347 : W := mkw 0x075c16df50000000 0x20eb82dbea000000 0xa7fe0fff00000000 0x34ffc1ffe0000000

def z1348 : W := mkw 0x479dbc9a3a094810 0xe8f3b79347412902 0xd7ffff183f1f8c1a 0x7affffe307e3f183

def z1349 : W := mkw 0xd7bbbc000fcd8001 0x5af7778001f9b000 0xc7ffff000f0f8000 0x38ffffe001e1f000

def z1350 : W := mkw 0x67ddfefffa0b5850 0xecfbbfdfff416b0a 0xf7ffffffff1ff000 0x3effffffffe3fe00

def z1351 : W := mkw 0xc71160b0aa0b5851 0x58e22c1615416b0a 0x7e01f0f8ff1ffc7e 0xefc03e1f1fe3ff8f

def z1352 : W := mkw 0x26cdfefff0000000 0x04d9bfdffe000000 0xe7fffffff0000000 0x3cfffffffe000000

def z1353 : W := mkw 0x27ddfefff00005a8 0xe4fbbfdffe0000b5 0xe7fffffff0000381 0x3cfffffffe000070

def z1354 : W := mkw 0x27ddfefff0000000 0xe4fbbfdffe000000 0xa3fe3ffff0000000 0x147fc7fffe000000

def z1355 : W := mkw 0x21dc9e4f50000000 0xe43b93c9ea000000 0xa1fe0f1ff0000000 0x143fc1e3fe000000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z8,z3,z4,z5,z6]),(0,[z1,z9,z10,z3,z4,z5,z6]),(0,[z1,z11,z8,z3,z4,z5,z6]),(1,[z1,z3,z4,z12,z5,z6]),(0,[z1,z3,z4,z5,z13,z14,z6])],[(0,[z15,z1,z8,z3,z4,z5,z6]),(0,[z1,z16,z17,z3,z4,z5,z6])],[(0,[z1,z18,z8,z3,z4,z5,z6]),(0,[z19,z1,z3,z4,z20,z5,z6]),(0,[z1,z3,z4,z21,z20,z5,z6]),(0,[z1,z18,z8,z3,z20,z5,z6]),(0,[z22,z1,z18,z3,z4,z5,z6]),(0,[z1,z18,z3,z4,z5,z6,z23]),(0,[z1,z8,z3,z4,z5,z24,z6]),(0,[z1,z25,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z6,z26]),(0,[z1,z18,z3,z4,z5,z27,z6]),(1,[z1,z17,z28,z3,z4,z5]),(0,[z1,z29,z8,z3,z4,z5,z6]),(0,[z1,z30,z31,z8,z4,z5,z6]),(0,[z1,z8,z32,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z33,z6])],[(0,[z1,z34,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z35]),(0,[z1,z8,z36,z3,z4,z5,z6]),(0,[z1,z37,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z38,z5,z6]),(0,[z1,z8,z3,z39,z40,z5,z6]),(0,[z1,z41,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z6,z6]),(0,[z1,z42,z8,z3,z4,z5,z6]),(0,[z1,z8,z43,z3,z4,z5,z6]),(0,[z1,z8,z44,z3,z45,z5,z6]),(0,[z46,z1,z8,z3,z4,z5,z6]),(0,[z47,z1,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z6,z48]),(0,[z1,z18,z3,z4,z49,z5,z6]),(0,[z1,z8,z3,z4,z50,z5,z6]),(0,[z1,z30,z8,z4,z5,z14,z6]),(0,[z51,z1,z8,z3,z4,z5,z6])],[(0,[z1,z8,z52,z4,z53,z5,z6]),(0,[z1,z17,z3,z4,z5,z54,z6]),(0,[z1,z55,z3,z4,z5,z56,z6])]],
   [[(0,[z1,z9,z18,z3,z4,z5,z6]),(0,[z1,z57,z18,z3,z4,z5,z6]),(0,[z1,z58,z3,z4,z59,z5,z6]),(0,[z1,z17,z3,z4,z59,z5,z6]),(0,[z1,z8,z28,z3,z4,z5,z60]),(0,[z1,z8,z3,z61,z4,z5,z6])],[(0,[z22,z1,z8,z3,z4,z5,z6]),(0,[z62,z1,z8,z63,z4,z5,z6]),(0,[z1,z3,z4,z5,z64,z6,z26]),(1,[z1,z17,z3,z4,z5,z65]),(0,[z1,z17,z17,z3,z4,z5,z6]),(1,[z1,z8,z3,z4,z66,z6])],[(0,[z67,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z68,z5,z69])],[(0,[z1,z8,z70,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z65,z71]),(0,[z1,z72,z3,z4,z20,z5,z6]),(0,[z1,z18,z3,z39,z4,z5,z6]),(0,[z1,z18,z3,z4,z5,z56,z6]),(0,[z73,z1,z8,z3,z4,z5,z6])],[(1,[z1,z74,z3,z4,z5,z6]),(0,[z1,z8,z3,z75,z4,z76,z6])],[(0,[z1,z17,z77,z3,z4,z5,z6]),(0,[z78,z1,z8,z63,z4,z5,z6]),(0,[z1,z8,z3,z4,z4,z5,z6]),(0,[z79,z1,z8,z3,z4,z5,z6]),(0,[z1,z57,z8,z3,z4,z5,z26]),(0,[z1,z80,z8,z3,z4,z5,z6]),(0,[z1,z18,z3,z81,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z82,z6]),(0,[z1,z3,z4,z83,z20,z5,z6]),(0,[z1,z8,z3,z4,z20,z5,z6]),(0,[z1,z3,z4,z59,z5,z56,z6]),(0,[z1,z8,z3,z4,z84,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z85]),(0,[z1,z8,z3,z4,z5,z86,z6])],[(0,[z87,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z88,z5,z6]),(1,[z1,z17,z3,z4,z5,z26]),(0,[z89,z1,z8,z3,z4,z5,z6]),(1,[z1,z90,z8,z4,z5,z6])],[(0,[z1,z17,z3,z63,z4,z5,z6]),(1,[z1,z8,z91,z3,z4,z6]),(0,[z1,z8,z3,z4,z5,z92,z6]),(0,[z93,z1,z8,z3,z4,z5,z6]),(0,[z1,z18,z3,z4,z94,z5,z6]),(0,[z1,z9,z8,z3,z4,z5,z6]),(0,[z1,z57,z8,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z95,z56,z6]),(0,[z1,z8,z3,z4,z96,z5,z6])]],
   [[(0,[z1,z8,z3,z4,z5,z6,z97]),(0,[z1,z8,z3,z4,z5,z98,z6]),(1,[z1,z17,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z99,z6]),(0,[z100,z1,z8,z3,z5,z69,z6]),(0,[z1,z8,z3,z4,z5,z101,z6])],[(0,[z1,z102,z8,z3,z4,z5,z6]),(0,[z1,z17,z103,z3,z4,z5,z6])],[(0,[z104,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z71,z26]),(0,[z22,z1,z3,z4,z5,z56,z6])],[(0,[z105,z8,z77,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z106,z6]),(0,[z107,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z108,z4,z5,z6]),(0,[z1,z3,z4,z5,z56,z65,z6]),(0,[z1,z30,z9,z8,z3,z4,z6]),(0,[z1,z55,z8,z3,z4,z5,z109]),(0,[z1,z8,z110,z3,z4,z5,z6])],[(0,[z1,z8,z3,z111,z4,z5,z6]),(0,[z1,z8,z112,z3,z4,z5,z6]),(0,[z1,z8,z113,z3,z4,z5,z6]),(0,[z1,z114,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z115,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z71])],[(0,[z1,z8,z3,z4,z116,z5,z6]),(1,[z1,z8,z3,z4,z5,z117])],[(0,[z1,z8,z3,z4,z5,z6,z118]),(0,[z119,z1,z8,z28,z3,z4,z5]),(0,[z1,z120,z17,z3,z4,z5,z6]),(0,[z1,z8,z3,z121,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z122]),(0,[z1,z8,z3,z4,z123,z5,z6])],[(0,[z124,z1,z18,z3,z4,z5,z6]),(0,[z119,z8,z3,z4,z5,z6,z26]),(0,[z125,z1,z8,z3,z4,z5,z6]),(0,[z126,z1,z8,z3,z4,z5,z6]),(0,[z1,z127,z8,z3,z4,z5,z6])]],
   [[(0,[z1,z8,z3,z4,z5,z128,z6]),(0,[z1,z8,z3,z129,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z56,z6]),(0,[z1,z17,z3,z45,z4,z5,z6]),(0,[z130,z1,z8,z3,z4,z5,z6]),(0,[z1,z57,z3,z4,z5,z56,z6]),(0,[z1,z3,z4,z5,z14,z56,z6]),(0,[z1,z8,z3,z4,z131,z6,z60])],[(0,[z132,z0,z8,z3,z4,z5,z6]),(0,[z133,z1,z8,z3,z4,z5,z6]),(0,[z1,z18,z3,z4,z134,z5,z6]),(0,[z1,z18,z135,z3,z4,z5,z6]),(0,[z1,z8,z136,z3,z4,z5,z6]),(0,[z100,z1,z8,z3,z4,z5,z69])],[(0,[z0,z8,z77,z3,z4,z5,z6]),(0,[z1,z8,z3,z137,z4,z5,z6]),(0,[z1,z8,z3,z138,z4,z5,z6]),(0,[z1,z139,z8,z3,z4,z5,z6]),(0,[z1,z3,z4,z53,z5,z56,z6]),(0,[z1,z3,z4,z140,z5,z56,z6]),(0,[z1,z141,z8,z3,z4,z5,z6]),(0,[z1,z8,z142,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z109]),(0,[z1,z8,z3,z4,z143,z5,z6])],[(1,[z1,z8,z3,z4,z5,z144]),(0,[z1,z8,z3,z145,z4,z5,z6]),(0,[z146,z1,z147,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z148])],[(0,[z1,z8,z3,z4,z149,z5,z6]),(0,[z1,z8,z147,z3,z4,z5,z6]),(0,[z119,z1,z8,z3,z4,z5,z65]),(0,[z119,z1,z18,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z150,z56,z6]),(0,[z1,z3,z4,z94,z5,z56,z6])],[(0,[z151,z1,z18,z3,z4,z5,z6]),(0,[z1,z8,z3,z152,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z153]),(0,[z1,z8,z3,z154,z4,z5,z6]),(1,[z1,z3,z4,z5,z155,z6])],[(0,[z0,z1,z3,z4,z59,z5,z6]),(0,[z62,z1,z8,z52,z4,z5,z6]),(0,[z1,z8,z3,z4,z156,z5,z6]),(0,[z124,z1,z8,z3,z4,z5,z6]),(1,[z157,z8,z3,z4,z5,z65]),(0,[z1,z8,z3,z4,z5,z158,z6]),(0,[z1,z159,z8,z3,z4,z5,z6]),(1,[z1,z18,z3,z20,z5,z6]),(0,[z1,z44,z3,z4,z5,z56,z6])],[(0,[z1,z8,z3,z4,z160,z5,z6]),(0,[z1,z8,z161,z3,z4,z5,z6]),(0,[z157,z1,z74,z3,z4,z5,z6]),(0,[z1,z8,z3,z162,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z163])]],
   [[(0,[z1,z30,z18,z3,z4,z5,z6]),(0,[z1,z164,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z165])],[(0,[z1,z8,z3,z4,z5,z166,z6]),(0,[z1,z8,z3,z167,z4,z5,z6]),(0,[z119,z1,z8,z3,z4,z5,z26]),(0,[z1,z2,z3,z4,z59,z5,z6]),(0,[z1,z8,z3,z168,z4,z5,z6])],[(0,[z169,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z170]),(0,[z78,z1,z8,z52,z4,z5,z6]),(0,[z1,z171,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z172,z6])],[(0,[z173,z1,z8,z3,z134,z5,z6]),(0,[z119,z1,z8,z3,z4,z5,z6]),(0,[z157,z1,z17,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z68,z5,z6])],[(0,[z1,z8,z3,z174,z4,z5,z6]),(0,[z151,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z175]),(1,[z1,z8,z3,z4,z5,z176]),(0,[z1,z8,z3,z4,z177,z5,z6]),(0,[z1,z8,z3,z4,z5,z178,z6]),(0,[z1,z8,z3,z75,z4,z5,z6])],[(1,[z1,z17,z3,z4,z5,z109]),(0,[z1,z179,z8,z3,z4,z5,z6]),(0,[z1,z180,z3,z4,z5,z6,z109])],[(0,[z1,z181,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z182,z5,z6])],[(0,[z132,z1,z105,z3,z4,z5,z6]),(0,[z1,z183,z3,z63,z4,z5,z6]),(0,[z124,z1,z3,z4,z5,z56,z6]),(0,[z1,z8,z3,z4,z5,z184,z6]),(1,[z100,z1,z17,z3,z4,z5]),(0,[z1,z159,z3,z4,z5,z56,z6]),(0,[z1,z30,z8,z3,z4,z5,z6]),(0,[z185,z1,z8,z3,z4,z5,z6]),(0,[z1,z186,z8,z3,z4,z5,z6]),(1,[z1,z8,z3,z4,z33,z6])]],
   [[(0,[z1,z187,z8,z3,z4,z5,z6]),(1,[z1,z8,z188,z3,z4,z5]),(0,[z1,z189,z8,z3,z4,z178,z6])],[(0,[z1,z8,z190,z3,z4,z5,z6]),(0,[z1,z8,z3,z191,z63,z5,z6]),(0,[z146,z1,z8,z3,z4,z192,z6]),(0,[z1,z8,z3,z193,z4,z5,z6]),(0,[z1,z194,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z195,z5,z6]),(0,[z1,z8,z3,z4,z5,z71,z109])],[(0,[z1,z3,z4,z20,z196,z5,z6]),(0,[z1,z8,z3,z197,z4,z5,z6])],[(0,[z1,z8,z3,z198,z4,z5,z6]),(0,[z1,z199,z3,z167,z4,z5,z6]),(1,[z1,z11,z8,z3,z4,z5]),(0,[z100,z1,z18,z3,z4,z5,z6]),(0,[z1,z8,z3,z75,z5,z6,z71])],[(0,[z1,z8,z3,z4,z5,z200,z6]),(0,[z1,z8,z201,z3,z4,z5,z6]),(0,[z119,z1,z3,z4,z5,z56,z6]),(0,[z1,z8,z3,z202,z4,z5,z6]),(0,[z1,z203,z8,z3,z4,z5,z6]),(1,[z1,z72,z2,z4,z5,z6]),(0,[z1,z8,z3,z4,z204,z5,z6]),(0,[z1,z55,z17,z3,z4,z5,z6]),(0,[z1,z8,z205,z3,z4,z14,z6])],[(1,[z1,z8,z206,z3,z4,z5]),(0,[z1,z8,z3,z207,z4,z5,z6]),(0,[z1,z17,z2,z3,z4,z5,z6]),(0,[z1,z3,z208,z4,z5,z56,z6]),(0,[z1,z3,z4,z5,z56,z209,z6]),(0,[z1,z3,z4,z68,z5,z56,z6]),(0,[z1,z189,z8,z3,z4,z5,z210]),(0,[z1,z8,z3,z4,z5,z211,z6]),(0,[z1,z8,z3,z5,z69,z6,z71])],[(0,[z212,z1,z8,z3,z4,z5,z6]),(0,[z132,z1,z3,z4,z20,z5,z6]),(0,[z1,z18,z3,z4,z5,z54,z6]),(0,[z1,z213,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z214,z4,z5,z6])],[(0,[z215,z1,z8,z3,z4,z5,z6]),(0,[z1,z18,z3,z4,z59,z5,z6])]],
   [[(0,[z216,z1,z8,z3,z4,z5,z6]),(0,[z1,z3,z167,z4,z20,z5,z6]),(0,[z1,z217,z3,z4,z5,z6,z26]),(0,[z1,z8,z3,z4,z5,z95,z6]),(0,[z1,z30,z3,z4,z5,z56,z6]),(0,[z1,z3,z4,z5,z218,z56,z6]),(0,[z1,z8,z205,z3,z4,z178,z6]),(0,[z1,z8,z3,z4,z5,z219,z6])],[(0,[z1,z220,z8,z3,z4,z5,z6]),(0,[z1,z17,z3,z4,z5,z6,z221]),(0,[z1,z8,z3,z222,z4,z5,z6])],[(0,[z78,z8,z52,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z223]),(0,[z1,z8,z3,z4,z224,z5,z6]),(0,[z19,z1,z8,z3,z45,z5,z6]),(0,[z100,z1,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z225,z4,z5,z6]),(0,[z1,z8,z3,z4,z226,z5,z6]),(0,[z1,z3,z4,z134,z5,z56,z6])],[(0,[z1,z18,z77,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z218,z6]),(0,[z1,z227,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z228,z5,z6]),(0,[z1,z8,z3,z4,z5,z229,z6]),(0,[z1,z8,z230,z3,z4,z5,z6])],[(0,[z1,z18,z3,z63,z4,z5,z6]),(0,[z231,z1,z18,z3,z4,z5,z6]),(0,[z1,z31,z57,z8,z3,z4,z5])],[(0,[z232,z1,z8,z3,z4,z5,z6]),(1,[z1,z3,z4,z21,z5,z6]),(0,[z19,z1,z18,z3,z4,z5,z6]),(0,[z22,z1,z17,z3,z4,z5,z6])]],
   [[(0,[z231,z8,z3,z4,z49,z5,z6]),(0,[z1,z72,z10,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z56,z6,z60])],[(0,[z1,z8,z206,z3,z63,z4,z5]),(1,[z1,z233,z3,z4,z5,z6]),(0,[z1,z3,z45,z4,z20,z5,z6]),(0,[z216,z1,z3,z4,z5,z56,z6]),(0,[z1,z234,z8,z3,z4,z5,z6]),(0,[z1,z189,z8,z3,z4,z5,z219])],[(0,[z235,z1,z8,z3,z4,z5,z6]),(0,[z1,z17,z3,z4,z5,z69,z6]),(0,[z1,z8,z3,z4,z5,z236,z14])],[(0,[z62,z8,z3,z63,z4,z5,z6]),(0,[z1,z8,z3,z237,z4,z5,z6]),(0,[z1,z238,z8,z3,z4,z5,z6]),(0,[z1,z17,z28,z3,z4,z5,z6]),(0,[z100,z1,z3,z4,z5,z56,z6]),(0,[z1,z55,z8,z3,z4,z40,z6]),(0,[z1,z8,z3,z4,z239,z5,z6])],[(0,[z1,z17,z3,z4,z5,z240,z6]),(0,[z1,z8,z3,z4,z5,z64,z6]),(0,[z1,z9,z58,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z241,z5,z6])],[(0,[z242,z1,z8,z3,z4,z5,z6]),(0,[z146,z1,z8,z3,z4,z5,z200]),(0,[z231,z1,z8,z3,z4,z5,z6]),(1,[z1,z9,z3,z4,z54,z6]),(0,[z1,z9,z17,z3,z4,z5,z6]),(0,[z1,z8,z205,z3,z4,z68,z6]),(0,[z1,z243,z3,z4,z5,z6,z60]),(0,[z1,z189,z8,z3,z39,z5,z6])],[(0,[z244,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z206,z3,z4,z5,z6]),(1,[z231,z8,z3,z4,z49,z6]),(0,[z1,z3,z4,z20,z245,z5,z6]),(0,[z19,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z246]),(0,[z1,z8,z3,z39,z4,z178,z6]),(0,[z1,z247,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z248,z4,z5,z6]),(0,[z1,z249,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z65,z6]),(0,[z1,z18,z3,z45,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z250,z6]),(0,[z1,z8,z3,z4,z5,z251,z6])]],
   [[(0,[z1,z252,z8,z3,z4,z5,z6]),(0,[z1,z253,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z254,z4,z5,z6])],[(0,[z1,z8,z3,z3,z4,z5,z6]),(0,[z1,z17,z31,z8,z3,z4,z5]),(0,[z1,z3,z39,z4,z255,z5,z6]),(0,[z1,z8,z3,z4,z5,z256,z6]),(1,[z1,z3,z4,z5,z257,z6]),(1,[z1,z258,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z259,z5,z6]),(0,[z1,z260,z8,z3,z4,z5,z6]),(0,[z261,z1,z8,z3,z4,z5,z6])],[(0,[z1,z189,z3,z4,z20,z5,z6]),(0,[z1,z3,z4,z20,z5,z6,z221]),(0,[z1,z3,z4,z5,z158,z56,z6]),(0,[z1,z8,z3,z45,z4,z123,z6])],[(0,[z132,z105,z8,z3,z4,z5,z6]),(0,[z262,z1,z8,z3,z4,z5,z6]),(0,[z1,z18,z44,z3,z4,z5,z6]),(0,[z1,z263,z8,z3,z4,z5,z6]),(0,[z1,z189,z264,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z6,z265]),(0,[z1,z17,z52,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z266,z5,z6])],[(0,[z267,z1,z8,z3,z4,z5,z6]),(0,[z268,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z269,z5,z6]),(0,[z231,z1,z3,z4,z5,z56,z6]),(0,[z1,z8,z3,z270,z4,z5,z6]),(1,[z1,z243,z3,z4,z5,z6])],[(1,[z1,z8,z3,z4,z271,z6]),(0,[z1,z8,z3,z4,z5,z6,z176]),(0,[z1,z8,z272,z3,z4,z5,z6]),(1,[z1,z3,z4,z273,z5,z6]),(0,[z19,z1,z3,z4,z5,z56,z6]),(0,[z1,z8,z3,z4,z274,z5,z6])]],
   [[(0,[z1,z8,z275,z3,z4,z5,z6]),(0,[z1,z3,z4,z49,z5,z56,z6]),(0,[z1,z8,z3,z276,z4,z5,z6]),(0,[z1,z3,z4,z277,z5,z56,z6]),(1,[z1,z180,z3,z4,z5,z6])],[(0,[z1,z278,z8,z3,z4,z5,z6])],[(0,[z279,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z280])],[(0,[z1,z8,z3,z281,z4,z5,z6]),(0,[z1,z8,z3,z4,z282,z5,z6]),(0,[z19,z1,z283,z3,z4,z5,z6]),(0,[z1,z8,z205,z3,z4,z94,z6])],[(0,[z124,z1,z17,z3,z4,z5,z6]),(0,[z1,z284,z8,z3,z4,z5,z6]),(0,[z157,z1,z233,z3,z4,z5,z6]),(0,[z285,z1,z8,z3,z4,z5,z6]),(0,[z1,z3,z4,z20,z5,z69,z6]),(0,[z1,z9,z8,z3,z4,z54,z6]),(0,[z1,z8,z3,z4,z286,z5,z6])],[(0,[z1,z8,z3,z4,z287,z5,z6]),(0,[z1,z8,z3,z288,z4,z5,z6]),(0,[z1,z8,z3,z4,z49,z5,z6]),(0,[z124,z1,z8,z3,z4,z240,z6]),(0,[z1,z8,z3,z4,z5,z289,z6]),(0,[z1,z8,z3,z4,z290,z5,z6]),(0,[z1,z3,z4,z5,z69,z56,z6])],[(0,[z62,z1,z3,z4,z20,z5,z6]),(0,[z1,z3,z4,z20,z5,z240,z6]),(0,[z1,z8,z291,z3,z4,z5,z6]),(0,[z1,z8,z3,z75,z4,z5,z69])],[(0,[z146,z1,z3,z4,z20,z5,z6]),(0,[z1,z8,z3,z4,z5,z292,z6]),(0,[z1,z293,z8,z3,z4,z5,z6]),(0,[z1,z294,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z295,z59,z5]),(0,[z19,z1,z8,z4,z53,z5,z6]),(0,[z1,z30,z8,z205,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z13,z6])]],
   [[(0,[z296,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z297,z6]),(0,[z1,z8,z3,z4,z140,z5,z6]),(0,[z1,z258,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z298,z5,z6]),(0,[z173,z1,z3,z4,z20,z5,z6]),(0,[z119,z1,z17,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z117,z6])],[(0,[z1,z1,z8,z3,z4,z5,z6]),(0,[z78,z1,z3,z4,z20,z5,z6]),(0,[z1,z8,z3,z4,z299,z5,z6]),(0,[z1,z17,z3,z4,z5,z6,z26]),(0,[z1,z8,z3,z4,z5,z6,z300]),(0,[z1,z18,z3,z4,z301,z5,z6]),(0,[z1,z58,z8,z205,z3,z4,z6]),(0,[z1,z3,z4,z5,z56,z302,z6]),(0,[z1,z8,z3,z4,z53,z5,z6]),(0,[z1,z31,z8,z3,z4,z94,z5])],[(0,[z1,z8,z3,z4,z5,z6,z303]),(0,[z1,z304,z8,z3,z4,z5,z6]),(0,[z1,z305,z8,z3,z4,z5,z6]),(0,[z1,z306,z8,z3,z4,z5,z6])],[(0,[z307,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z308,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z309,z5,z6]),(0,[z1,z17,z3,z4,z5,z6,z6]),(1,[z1,z8,z3,z4,z310,z6]),(0,[z1,z311,z8,z3,z4,z5,z6])],[(0,[z1,z30,z17,z3,z4,z5,z6]),(0,[z1,z312,z8,z3,z4,z5,z6]),(1,[z1,z8,z28,z4,z5,z218])],[(0,[z1,z8,z44,z3,z53,z5,z6]),(0,[z1,z8,z44,z45,z4,z5,z6]),(0,[z1,z313,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z94,z5,z6])],[(0,[z132,z1,z8,z3,z4,z5,z314]),(1,[z62,z8,z63,z4,z5,z6]),(0,[z315,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z45,z4,z53,z5,z6]),(0,[z1,z8,z3,z316,z4,z5,z6])]],
   [[(0,[z1,z8,z3,z317,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z318]),(0,[z1,z18,z3,z4,z5,z6,z221])],[(0,[z1,z10,z18,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z319]),(0,[z1,z8,z3,z4,z5,z209,z6]),(0,[z320,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z321,z3,z4,z5,z6]),(1,[z1,z322,z3,z4,z5,z6])],[(0,[z1,z31,z3,z4,z20,z5,z6]),(1,[z1,z11,z3,z4,z20,z5]),(0,[z323,z1,z8,z3,z4,z5,z6]),(0,[z1,z28,z324,z3,z4,z5,z6])],[(0,[z132,z1,z10,z3,z4,z5,z6]),(0,[z157,z1,z31,z8,z3,z4,z5]),(0,[z1,z8,z3,z4,z5,z6,z325]),(0,[z1,z8,z3,z4,z5,z326,z6])],[(0,[z1,z8,z3,z4,z5,z327,z6]),(0,[z1,z8,z3,z4,z5,z192,z6]),(0,[z328,z1,z8,z3,z4,z5,z6]),(0,[z173,z8,z3,z167,z4,z5,z6]),(0,[z1,z8,z3,z329,z4,z5,z6]),(0,[z1,z3,z4,z20,z5,z54,z6]),(0,[z1,z58,z3,z4,z20,z5,z6]),(0,[z1,z17,z3,z4,z20,z5,z6]),(0,[z1,z18,z3,z330,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z331]),(0,[z1,z8,z3,z4,z5,z332,z6]),(1,[z1,z8,z3,z4,z123,z6])],[(0,[z1,z3,z4,z20,z59,z5,z6]),(0,[z1,z8,z3,z4,z5,z333,z6]),(0,[z334,z1,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z335,z5,z6]),(0,[z1,z8,z3,z4,z5,z336,z6]),(0,[z1,z8,z337,z3,z4,z5,z6])],[(0,[z1,z338,z8,z3,z4,z5,z6]),(0,[z1,z8,z339,z3,z4,z5,z6]),(0,[z340,z1,z8,z3,z4,z5,z6]),(0,[z1,z341,z8,z3,z4,z5,z6])]],
   [[(0,[z19,z173,z1,z8,z3,z5,z6]),(0,[z1,z10,z8,z3,z4,z5,z6]),(0,[z1,z3,z39,z4,z20,z5,z6]),(0,[z1,z17,z44,z3,z4,z5,z6]),(0,[z100,z1,z17,z3,z4,z5,z6]),(0,[z342,z1,z8,z3,z4,z5,z6]),(0,[z1,z343,z8,z3,z4,z5,z6])],[(0,[z1,z9,z2,z3,z4,z5,z6]),(0,[z1,z18,z3,z4,z5,z69,z6])],[(0,[z1,z3,z75,z4,z20,z5,z6]),(0,[z1,z18,z28,z3,z4,z5,z6]),(0,[z1,z8,z344,z3,z4,z5,z6]),(1,[z1,z345,z3,z4,z5,z6]),(0,[z1,z31,z8,z3,z4,z5,z71]),(0,[z1,z346,z28,z3,z4,z5,z6]),(0,[z347,z1,z8,z3,z4,z5,z6])],[(0,[z348,z1,z8,z3,z4,z5,z6]),(0,[z1,z18,z3,z4,z5,z240,z6]),(0,[z1,z349,z8,z3,z4,z5,z6]),(0,[z1,z17,z112,z3,z4,z5,z6]),(0,[z1,z17,z3,z4,z5,z6,z71]),(0,[z1,z8,z3,z4,z5,z14,z6])],[(0,[z1,z350,z8,z3,z4,z5,z6]),(0,[z146,z1,z8,z3,z134,z5,z6]),(0,[z1,z8,z3,z4,z5,z351,z6]),(0,[z1,z30,z8,z3,z4,z40,z6]),(0,[z1,z55,z31,z8,z3,z4,z5]),(0,[z1,z8,z3,z4,z5,z6,z60]),(0,[z1,z55,z8,z3,z4,z178,z6])],[(0,[z1,z8,z3,z4,z352,z5,z6]),(0,[z1,z8,z3,z4,z5,z353,z6]),(0,[z1,z243,z8,z3,z4,z5,z6]),(0,[z1,z8,z28,z3,z4,z94,z5]),(0,[z1,z3,z4,z5,z95,z69,z6])],[(0,[z1,z8,z3,z4,z5,z144,z6]),(0,[z1,z8,z3,z4,z5,z354,z6]),(0,[z1,z8,z3,z4,z5,z355,z6]),(0,[z1,z356,z18,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z357,z6]),(0,[z1,z8,z3,z4,z5,z6,z358])],[(0,[z146,z19,z1,z8,z3,z5,z6]),(0,[z1,z8,z359,z3,z4,z5,z6]),(0,[z360,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z12,z5,z6]),(0,[z1,z361,z8,z3,z4,z5,z6])]],
   [[(0,[z1,z362,z8,z3,z4,z5,z6]),(1,[z1,z187,z3,z4,z5,z6]),(0,[z1,z8,z91,z3,z4,z5,z6]),(1,[z124,z8,z3,z4,z240,z6]),(0,[z1,z8,z3,z4,z5,z6,z363]),(0,[z1,z8,z3,z4,z364,z5,z6]),(0,[z1,z8,z3,z365,z4,z5,z6]),(0,[z1,z366,z3,z4,z20,z5,z6]),(0,[z367,z1,z8,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z54,z56,z6]),(0,[z1,z8,z3,z4,z5,z368,z6])],[(0,[z1,z10,z3,z4,z5,z56,z6]),(0,[z1,z8,z3,z208,z4,z5,z6]),(0,[z1,z120,z3,z4,z20,z5,z6]),(0,[z1,z8,z369,z3,z4,z5,z6]),(0,[z370,z1,z8,z3,z4,z5,z6]),(0,[z1,z17,z3,z4,z5,z6,z109]),(0,[z1,z3,z4,z5,z56,z56,z6]),(0,[z1,z8,z3,z4,z5,z371,z6]),(0,[z1,z8,z3,z75,z4,z33,z6])],[(0,[z132,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z372,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z373]),(0,[z374,z1,z3,z4,z20,z5,z6]),(0,[z1,z8,z3,z375,z4,z5,z6]),(0,[z376,z1,z8,z3,z4,z5,z6]),(1,[z1,z55,z8,z3,z4,z68])],[(0,[z0,z1,z105,z3,z4,z5,z6]),(0,[z1,z8,z91,z3,z63,z4,z6]),(0,[z231,z1,z17,z3,z4,z5,z6]),(0,[z1,z10,z3,z81,z4,z5,z6]),(0,[z1,z205,z3,z4,z20,z5,z6]),(0,[z1,z8,z324,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z94,z5,z109])],[(0,[z1,z18,z52,z3,z4,z5,z6]),(0,[z231,z1,z8,z3,z4,z240,z6]),(0,[z1,z377,z8,z3,z4,z5,z6]),(0,[z1,z378,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z295,z5,z6]),(0,[z1,z17,z3,z152,z4,z5,z6]),(0,[z19,z1,z17,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z379,z5,z6]),(0,[z1,z356,z8,z3,z4,z5,z6]),(0,[z1,z380,z8,z3,z4,z5,z6])],[(0,[z1,z381,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z382,z5,z6]),(0,[z1,z8,z3,z383,z4,z5,z6]),(0,[z1,z8,z3,z384,z4,z5,z6]),(0,[z1,z8,z385,z3,z4,z5,z6]),(0,[z386,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z387,z4,z5,z6]),(0,[z1,z8,z388,z3,z4,z5,z6])],[(0,[z1,z389,z8,z3,z4,z5,z6])]],
   [[(0,[z1,z17,z3,z167,z4,z5,z6]),(0,[z1,z8,z3,z4,z390,z5,z6]),(0,[z1,z8,z3,z4,z391,z5,z6]),(0,[z1,z8,z3,z4,z392,z5,z6])],[(0,[z1,z8,z3,z4,z5,z6,z393]),(1,[z1,z8,z3,z4,z5,z394]),(0,[z1,z8,z395,z3,z4,z5,z6]),(0,[z396,z1,z8,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z257,z6,z71])],[(0,[z0,z1,z3,z4,z20,z5,z6]),(0,[z397,z1,z8,z3,z4,z5,z6]),(1,[z1,z147,z3,z4,z5,z6]),(0,[z1,z398,z8,z3,z4,z5,z6]),(0,[z1,z399,z18,z3,z4,z5,z6]),(0,[z1,z17,z3,z4,z68,z5,z6]),(0,[z400,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z131,z5,z6])],[(0,[z132,z1,z3,z4,z5,z56,z6]),(0,[z1,z10,z8,z81,z4,z5,z6]),(0,[z1,z401,z8,z3,z4,z5,z6]),(0,[z1,z3,z4,z59,z5,z54,z6]),(0,[z1,z17,z3,z75,z4,z5,z6]),(0,[z1,z8,z3,z4,z402,z5,z6]),(0,[z1,z8,z188,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z66,z6,z60])],[],[(0,[z1,z3,z167,z4,z5,z56,z6]),(0,[z1,z8,z3,z4,z403,z5,z6]),(0,[z1,z2,z3,z4,z20,z5,z6]),(0,[z1,z3,z4,z20,z5,z6,z71]),(0,[z1,z17,z8,z3,z4,z5,z221]),(0,[z1,z8,z3,z4,z404,z5,z6]),(0,[z405,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z406,z6])],[(0,[z1,z217,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z407,z5,z6]),(0,[z1,z8,z3,z4,z5,z408,z6]),(0,[z1,z409,z8,z3,z4,z5,z6]),(0,[z1,z31,z8,z4,z5,z6,z60])],[(0,[z1,z8,z3,z4,z410,z5,z6]),(0,[z411,z1,z8,z3,z4,z5,z6]),(1,[z1,z120,z3,z20,z5,z6]),(0,[z1,z8,z3,z412,z4,z5,z6]),(1,[z100,z1,z8,z3,z5,z69])]],
   [[(0,[z1,z8,z3,z413,z4,z5,z6]),(0,[z1,z3,z4,z5,z240,z56,z6]),(0,[z1,z8,z414,z3,z4,z5,z6]),(0,[z415,z1,z8,z3,z4,z5,z6])],[(0,[z416,z1,z8,z3,z4,z5,z6]),(0,[z1,z18,z3,z4,z5,z6,z26]),(0,[z1,z399,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z417,z5,z6])],[(0,[z146,z173,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z418]),(0,[z1,z17,z31,z3,z4,z5,z6]),(0,[z1,z419,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z45,z4,z5,z420]),(0,[z1,z8,z3,z4,z5,z6,z421])],[(0,[z1,z8,z63,z4,z53,z5,z6]),(1,[z1,z8,z422,z3,z4,z6]),(0,[z1,z253,z18,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z423,z6]),(0,[z1,z424,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z40,z5,z6]),(1,[z1,z247,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z425,z6])],[(0,[z8,z52,z3,z63,z4,z5,z6]),(0,[z1,z426,z8,z3,z4,z5,z6]),(0,[z1,z427,z8,z3,z4,z5,z6])],[(0,[z428,z1,z8,z3,z4,z5,z6]),(1,[z1,z284,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z429,z5,z6]),(0,[z1,z9,z3,z4,z5,z54,z6]),(0,[z1,z8,z3,z4,z5,z302,z6]),(0,[z1,z8,z3,z4,z430,z5,z6])],[(0,[z1,z431,z8,z3,z4,z5,z6]),(0,[z173,z1,z8,z44,z3,z5,z6]),(0,[z1,z55,z3,z4,z20,z5,z6]),(0,[z1,z189,z8,z3,z4,z5,z6]),(0,[z1,z55,z8,z3,z4,z94,z6]),(0,[z1,z8,z3,z4,z68,z6,z109])]],
   [[(1,[z1,z8,z3,z4,z192,z6]),(0,[z1,z8,z3,z4,z432,z5,z6]),(1,[z1,z8,z4,z5,z172,z6])],[(0,[z1,z8,z3,z4,z5,z433,z6]),(0,[z1,z8,z3,z4,z434,z5,z6]),(0,[z1,z435,z8,z3,z4,z5,z6]),(0,[z1,z305,z17,z3,z4,z5,z6]),(0,[z1,z17,z3,z4,z224,z5,z6]),(0,[z1,z8,z3,z436,z4,z5,z6])],[(0,[z1,z8,z3,z191,z4,z5,z6]),(0,[z1,z437,z8,z3,z4,z5,z6]),(0,[z124,z1,z8,z3,z4,z49,z6])],[(0,[z62,z1,z18,z3,z4,z5,z6]),(0,[z1,z8,z3,z438,z4,z5,z6]),(0,[z1,z72,z18,z3,z4,z5,z6]),(0,[z1,z18,z3,z4,z20,z5,z6]),(0,[z1,z18,z3,z4,z4,z5,z6]),(0,[z1,z58,z8,z3,z4,z59,z6]),(0,[z1,z17,z3,z4,z5,z218,z6]),(0,[z439,z1,z8,z3,z4,z5,z6]),(0,[z1,z440,z8,z3,z4,z5,z6])],[(0,[z146,z1,z18,z3,z4,z5,z6]),(0,[z1,z441,z8,z3,z4,z5,z6]),(0,[z1,z28,z3,z4,z5,z56,z6]),(0,[z1,z3,z412,z4,z5,z56,z6]),(0,[z1,z8,z3,z4,z5,z442,z6]),(0,[z1,z8,z3,z4,z443,z5,z6])],[(0,[z146,z1,z8,z237,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z444,z6]),(0,[z1,z445,z8,z3,z4,z5,z6]),(1,[z1,z30,z8,z4,z14,z6])],[(0,[z1,z8,z3,z4,z446,z5,z6]),(0,[z173,z1,z18,z3,z4,z5,z6]),(0,[z1,z3,z81,z4,z20,z5,z6]),(1,[z1,z3,z4,z5,z95,z6]),(0,[z1,z18,z3,z4,z5,z98,z6]),(0,[z1,z447,z18,z3,z4,z5,z6]),(0,[z448,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z449,z5,z6]),(0,[z1,z8,z3,z4,z5,z450,z6]),(0,[z1,z8,z3,z4,z5,z451,z6])],[(0,[z78,z1,z18,z3,z4,z5,z6]),(0,[z1,z8,z452,z3,z81,z4,z5]),(0,[z1,z8,z3,z4,z5,z6,z453]),(0,[z1,z8,z205,z3,z4,z5,z6]),(1,[z1,z3,z4,z255,z5,z6]),(1,[z1,z8,z3,z75,z5,z71]),(0,[z1,z8,z454,z3,z4,z5,z6])]],
   [[(0,[z1,z455,z8,z3,z4,z5,z6]),(0,[z1,z8,z452,z3,z4,z5,z6]),(0,[z456,z1,z8,z3,z4,z5,z6]),(0,[z1,z189,z3,z4,z5,z56,z6])],[(0,[z1,z457,z8,z3,z4,z5,z6]),(0,[z119,z1,z31,z8,z3,z4,z5]),(0,[z1,z17,z10,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z458]),(0,[z1,z17,z8,z3,z4,z68,z5])],[(0,[z62,z1,z8,z3,z4,z5,z6]),(0,[z1,z72,z8,z3,z4,z5,z6]),(0,[z22,z1,z3,z4,z20,z5,z6]),(0,[z1,z18,z3,z4,z5,z6,z71])],[(0,[z146,z1,z8,z3,z4,z5,z6]),(0,[z1,z459,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z460]),(0,[z1,z8,z3,z4,z59,z5,z394]),(1,[z1,z230,z3,z4,z5,z6])],[(0,[z1,z8,z8,z3,z4,z5,z6]),(1,[z78,z8,z52,z4,z5,z6]),(0,[z461,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z23])],[(0,[z1,z52,z3,z4,z20,z5,z6]),(0,[z173,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z462,z5,z6]),(0,[z1,z8,z3,z4,z463,z5,z6]),(0,[z1,z10,z3,z4,z59,z5,z6]),(0,[z1,z447,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z27,z6]),(0,[z340,z1,z17,z3,z4,z5,z6])],[(0,[z78,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z464,z3,z4,z5,z6]),(0,[z1,z8,z465,z3,z4,z5,z6]),(0,[z1,z17,z3,z4,z5,z65,z6]),(0,[z1,z8,z3,z4,z5,z466,z6]),(0,[z1,z8,z3,z4,z5,z467,z6]),(0,[z1,z322,z8,z3,z4,z5,z6])],[(0,[z1,z31,z18,z3,z4,z5,z6])]],
   [[(0,[z1,z468,z8,z3,z4,z5,z6]),(0,[z1,z8,z44,z63,z4,z5,z6]),(0,[z1,z57,z3,z4,z20,z5,z6]),(0,[z1,z18,z3,z4,z5,z6,z109]),(0,[z1,z469,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z470,z6]),(0,[z1,z189,z471,z3,z4,z5,z6]),(1,[z1,z8,z3,z4,z5,z210]),(0,[z1,z8,z3,z4,z472,z5,z6])],[(0,[z1,z17,z8,z3,z4,z5,z65]),(0,[z1,z3,z4,z20,z5,z95,z6]),(0,[z1,z58,z18,z3,z4,z5,z6]),(0,[z1,z349,z17,z3,z4,z5,z6]),(0,[z100,z1,z258,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z473,z6]),(0,[z1,z8,z4,z140,z5,z218,z6]),(0,[z1,z474,z8,z3,z4,z5,z6])],[(0,[z1,z8,z475,z3,z4,z5,z6]),(0,[z62,z1,z3,z4,z5,z56,z6]),(0,[z1,z476,z8,z3,z4,z5,z6]),(0,[z1,z477,z8,z3,z4,z5,z6]),(0,[z1,z72,z3,z4,z5,z56,z6]),(0,[z1,z478,z3,z4,z20,z5,z6]),(0,[z1,z8,z3,z4,z21,z20,z5]),(0,[z1,z3,z45,z4,z12,z5,z6]),(0,[z1,z8,z479,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z480,z6])],[(0,[z1,z8,z3,z4,z481,z5,z6]),(1,[z1,z8,z3,z4,z5,z200]),(0,[z146,z1,z3,z4,z5,z56,z6]),(1,[z1,z189,z8,z3,z178,z6]),(0,[z1,z8,z3,z482,z4,z5,z6])],[(0,[z483,z1,z8,z3,z4,z5,z6]),(0,[z1,z3,z4,z20,z5,z218,z6]),(0,[z1,z8,z3,z4,z5,z56,z6]),(0,[z1,z484,z3,z4,z5,z14,z6]),(0,[z1,z8,z3,z39,z4,z5,z6]),(0,[z1,z485,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z486,z5,z6]),(0,[z173,z1,z3,z4,z5,z56,z6]),(0,[z1,z199,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z487,z5,z6]),(0,[z1,z8,z3,z4,z5,z488,z6]),(0,[z1,z8,z205,z4,z140,z5,z6]),(0,[z1,z31,z8,z3,z4,z5,z6])],[(0,[z78,z1,z3,z4,z5,z56,z6]),(0,[z1,z18,z3,z167,z4,z5,z6]),(0,[z8,z3,z4,z5,z65,z6,z26]),(0,[z1,z8,z3,z81,z4,z5,z6]),(0,[z489,z1,z8,z3,z4,z5,z6]),(0,[z1,z180,z8,z3,z4,z5,z6])]],
   [[(0,[z1,z8,z3,z4,z5,z490,z6]),(0,[z132,z1,z17,z3,z4,z5,z6]),(0,[z1,z17,z105,z3,z4,z5,z6]),(0,[z1,z58,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z491,z5,z6]),(0,[z1,z3,z4,z20,z492,z5,z6]),(0,[z1,z18,z3,z4,z68,z5,z6])],[(0,[z1,z8,z3,z4,z5,z493,z6]),(0,[z1,z494,z8,z3,z81,z4,z5]),(0,[z1,z8,z3,z4,z245,z5,z6]),(0,[z1,z18,z3,z75,z4,z5,z6]),(0,[z1,z17,z3,z4,z282,z5,z6]),(0,[z1,z8,z3,z4,z5,z495,z6]),(0,[z1,z496,z8,z3,z4,z5,z6]),(0,[z497,z1,z8,z3,z4,z5,z6])],[(0,[z1,z2,z10,z8,z4,z5,z6]),(0,[z1,z8,z422,z3,z4,z5,z6]),(0,[z1,z494,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z498,z5,z6]),(1,[z1,z8,z3,z4,z295,z5])],[(0,[z132,z1,z77,z3,z4,z5,z6]),(0,[z1,z8,z3,z499,z4,z5,z6]),(1,[z1,z8,z3,z4,z5,z236]),(0,[z1,z8,z205,z3,z4,z140,z6]),(0,[z1,z8,z3,z4,z5,z500,z6]),(0,[z1,z8,z28,z4,z5,z218,z6]),(1,[z1,z8,z3,z4,z5,z219]),(0,[z1,z8,z3,z4,z68,z94,z5])],[(0,[z1,z72,z8,z81,z4,z5,z6]),(0,[z1,z501,z18,z3,z4,z5,z6]),(0,[z1,z502,z8,z3,z4,z5,z6]),(0,[z1,z8,z471,z3,z4,z5,z6])],[(0,[z1,z503,z8,z3,z4,z5,z6])],[(0,[z0,z1,z10,z3,z4,z5,z6]),(0,[z1,z187,z3,z63,z4,z5,z6]),(0,[z146,z1,z504,z3,z4,z5,z6]),(0,[z124,z1,z3,z4,z20,z5,z6]),(0,[z1,z8,z505,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z506,z5,z6]),(0,[z1,z17,z3,z4,z140,z5,z6]),(0,[z1,z31,z3,z4,z5,z56,z6]),(0,[z1,z8,z3,z4,z5,z507,z6]),(0,[z1,z127,z3,z4,z5,z6,z71])]],
   [[(0,[z62,z78,z8,z3,z4,z5,z6]),(0,[z508,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z509,z6]),(0,[z1,z8,z233,z3,z4,z5,z6]),(0,[z1,z3,z4,z20,z5,z65,z6])],[(0,[z1,z77,z3,z4,z20,z5,z6]),(0,[z1,z3,z63,z4,z20,z5,z6]),(0,[z231,z1,z8,z3,z4,z49,z6]),(0,[z1,z8,z3,z4,z5,z69,z65]),(0,[z1,z58,z3,z4,z5,z56,z6]),(1,[z1,z3,z4,z282,z5,z6]),(0,[z510,z1,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z511,z5,z6]),(0,[z1,z8,z3,z512,z4,z5,z6]),(0,[z1,z8,z422,z3,z81,z4,z6]),(0,[z1,z8,z3,z4,z513,z5,z6])],[(0,[z132,z1,z8,z3,z4,z5,z144]),(0,[z1,z8,z3,z4,z134,z5,z6]),(0,[z1,z514,z8,z3,z4,z5,z6]),(0,[z1,z515,z8,z3,z4,z5,z6])],[(0,[z1,z8,z516,z3,z4,z5,z6]),(0,[z1,z501,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z83,z5,z6]),(0,[z1,z366,z8,z3,z4,z5,z6]),(0,[z517,z1,z8,z3,z4,z5,z6])],[(0,[z1,z8,z44,z52,z4,z5,z6]),(0,[z1,z3,z4,z68,z20,z5,z6]),(0,[z1,z3,z208,z4,z20,z5,z6]),(0,[z1,z3,z39,z4,z5,z56,z6]),(1,[z1,z3,z4,z5,z13,z6]),(0,[z1,z31,z8,z4,z140,z5,z6])],[(0,[z132,z1,z18,z3,z4,z5,z6]),(1,[z232,z1,z8,z3,z5,z6]),(0,[z518,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z69,z26]),(1,[z1,z3,z4,z20,z5,z6]),(0,[z1,z8,z519,z3,z4,z5,z6])],[(0,[z0,z1,z18,z3,z4,z5,z6]),(0,[z520,z1,z8,z3,z4,z5,z6]),(0,[z1,z3,z4,z20,z5,z6,z26]),(0,[z1,z3,z75,z4,z5,z56,z6]),(0,[z1,z8,z3,z4,z521,z5,z6]),(1,[z1,z264,z3,z4,z5,z6])]],
   [[(0,[z1,z8,z3,z4,z5,z69,z6]),(0,[z1,z8,z3,z4,z5,z257,z6])],[(0,[z1,z522,z8,z3,z4,z5,z6]),(1,[z119,z8,z3,z4,z5,z26]),(0,[z1,z8,z523,z3,z4,z5,z6]),(0,[z1,z57,z8,z3,z4,z5,z221]),(0,[z1,z8,z3,z4,z5,z524,z6])],[(0,[z525,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z240,z178,z6]),(0,[z1,z2,z18,z3,z4,z5,z6]),(1,[z1,z447,z3,z4,z5,z6]),(0,[z1,z18,z3,z4,z5,z218,z6]),(0,[z1,z8,z3,z4,z5,z526,z6]),(0,[z1,z8,z3,z4,z527,z5,z6]),(1,[z1,z528,z3,z4,z5,z6])],[(0,[z1,z3,z4,z134,z20,z5,z6]),(0,[z1,z8,z3,z4,z40,z240,z6]),(0,[z1,z8,z3,z4,z5,z529,z6])],[(0,[z1,z530,z8,z3,z4,z5,z6]),(0,[z1,z3,z4,z4,z20,z5,z6]),(0,[z1,z8,z3,z4,z531,z5,z6]),(1,[z1,z346,z3,z4,z5,z6]),(0,[z1,z8,z532,z3,z4,z5,z6]),(0,[z1,z55,z8,z3,z4,z68,z5])],[(0,[z1,z105,z3,z4,z20,z5,z6]),(0,[z1,z284,z3,z4,z5,z240,z6]),(0,[z1,z8,z3,z4,z533,z5,z6]),(0,[z1,z189,z17,z3,z4,z5,z6])],[(0,[z0,z1,z8,z3,z4,z5,z6]),(0,[z534,z1,z8,z3,z4,z5,z6]),(0,[z124,z1,z30,z8,z3,z4,z6]),(0,[z1,z74,z8,z3,z4,z5,z6])],[(0,[z535,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z536]),(0,[z1,z8,z3,z4,z5,z6,z537])]],
   [[(0,[z146,z1,z8,z3,z167,z5,z6]),(0,[z1,z3,z167,z4,z462,z5,z6]),(1,[z1,z538,z8,z3,z4,z6]),(0,[z1,z120,z8,z3,z208,z5,z6]),(0,[z1,z3,z4,z5,z56,z539,z6])],[(0,[z1,z2,z8,z3,z4,z5,z6]),(0,[z1,z3,z4,z20,z140,z5,z6]),(0,[z1,z3,z4,z20,z20,z5,z6]),(0,[z540,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z541,z4,z5,z6]),(1,[z1,z127,z3,z4,z5,z6])],[(0,[z173,z1,z8,z3,z167,z5,z6]),(0,[z1,z8,z3,z4,z542,z5,z6]),(0,[z1,z11,z8,z3,z4,z20,z5]),(0,[z1,z17,z3,z4,z5,z14,z6]),(0,[z1,z31,z8,z3,z4,z5,z60])],[(0,[z1,z8,z3,z4,z5,z150,z6]),(0,[z1,z17,z3,z4,z5,z6,z60]),(0,[z1,z8,z3,z4,z5,z6,z543]),(0,[z1,z8,z3,z4,z5,z6,z210])],[(0,[z1,z8,z3,z544,z4,z5,z6]),(0,[z1,z545,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z546,z4,z5,z6]),(0,[z1,z55,z8,z3,z4,z68,z6])],[(0,[z1,z8,z3,z4,z547,z5,z6]),(0,[z1,z504,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z548,z5,z6]),(0,[z1,z8,z3,z4,z5,z549,z6]),(0,[z1,z18,z3,z4,z5,z65,z6]),(0,[z1,z3,z4,z116,z20,z5,z6]),(0,[z1,z17,z3,z4,z5,z357,z6])],[(0,[z1,z17,z3,z4,z5,z178,z6]),(0,[z1,z3,z4,z5,z56,z6,z221]),(0,[z1,z8,z3,z4,z5,z550,z6]),(0,[z1,z8,z3,z4,z5,z236,z6])],[(0,[z0,z1,z3,z4,z5,z56,z6]),(0,[z1,z551,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z552,z4,z5,z6])]],
   [[(0,[z62,z1,z17,z3,z4,z5,z6]),(0,[z1,z72,z17,z3,z4,z5,z6]),(0,[z1,z17,z3,z208,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z54,z6]),(0,[z1,z419,z3,z45,z4,z5,z6]),(0,[z1,z553,z8,z3,z4,z5,z6]),(0,[z1,z8,z28,z3,z4,z5,z71])],[(0,[z554,z1,z8,z3,z4,z5,z6]),(0,[z146,z1,z17,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z555,z5,z6]),(0,[z124,z8,z3,z4,z5,z240,z6]),(0,[z157,z1,z3,z4,z20,z5,z6]),(0,[z1,z8,z3,z4,z5,z556,z6]),(0,[z1,z3,z4,z20,z5,z6,z318]),(0,[z1,z8,z3,z4,z59,z5,z6]),(0,[z1,z136,z3,z4,z5,z56,z6]),(0,[z1,z8,z3,z45,z4,z5,z117])],[(0,[z1,z2,z3,z4,z5,z56,z6]),(0,[z1,z8,z3,z4,z5,z6,z557])],[(0,[z558,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z559,z6]),(0,[z173,z1,z17,z3,z4,z5,z6]),(1,[z1,z494,z8,z3,z4,z5]),(0,[z1,z189,z18,z3,z4,z5,z6]),(0,[z1,z447,z17,z3,z4,z5,z6]),(1,[z1,z8,z3,z4,z94,z109])],[(0,[z132,z1,z2,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z560,z6]),(0,[z78,z1,z17,z3,z4,z5,z6]),(0,[z1,z561,z8,z3,z4,z5,z6]),(0,[z1,z562,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z563,z4,z5,z6]),(0,[z564,z1,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z565,z6]),(0,[z1,z17,z3,z383,z4,z5,z6]),(0,[z1,z57,z8,z3,z4,z68,z5]),(0,[z1,z3,z4,z40,z5,z56,z6]),(0,[z1,z8,z3,z4,z566,z5,z6]),(0,[z1,z264,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z69,z109])],[(0,[z1,z8,z77,z3,z4,z5,z6]),(0,[z567,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z568,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z5,z6]),(0,[z231,z1,z3,z4,z20,z5,z6]),(0,[z157,z119,z8,z3,z4,z5,z6]),(0,[z1,z3,z4,z20,z5,z6,z109]),(1,[z1,z17,z3,z4,z68,z5]),(0,[z19,z1,z345,z3,z4,z5,z6]),(0,[z1,z484,z8,z3,z4,z5,z6])],[(0,[z1,z18,z105,z3,z4,z5,z6]),(0,[z569,z1,z8,z3,z4,z5,z6]),(0,[z1,z57,z8,z28,z3,z4,z5]),(0,[z1,z346,z8,z3,z4,z5,z6]),(0,[z1,z8,z570,z3,z4,z5,z6])]],
   [[(0,[z1,z8,z3,z63,z4,z5,z6]),(0,[z146,z1,z8,z44,z3,z5,z6]),(0,[z8,z3,z167,z4,z134,z5,z6]),(0,[z1,z17,z8,z3,z4,z5,z56]),(0,[z1,z8,z3,z4,z5,z6,z571]),(0,[z1,z31,z8,z3,z4,z5,z69]),(0,[z1,z8,z3,z4,z5,z572,z6]),(0,[z1,z8,z3,z4,z573,z5,z6])],[(0,[z1,z477,z17,z3,z4,z5,z6]),(0,[z1,z3,z45,z4,z5,z56,z6]),(0,[z1,z8,z4,z140,z5,z14,z6]),(1,[z1,z324,z3,z4,z5,z6])],[(0,[z1,z8,z3,z574,z4,z5,z6]),(0,[z1,z8,z3,z575,z4,z5,z6]),(0,[z1,z8,z3,z576,z4,z5,z6])],[(1,[z0,z77,z3,z4,z5,z6]),(0,[z1,z260,z3,z4,z20,z5,z6]),(0,[z1,z577,z8,z3,z4,z5,z6])],[(0,[z578,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z579,z6]),(0,[z1,z3,z4,z20,z5,z14,z6]),(0,[z1,z11,z3,z4,z20,z5,z6]),(0,[z580,z1,z8,z3,z4,z5,z6]),(1,[z1,z17,z31,z3,z4,z5]),(0,[z1,z8,z205,z3,z4,z40,z6]),(1,[z1,z388,z3,z4,z5,z6])],[(0,[z1,z57,z8,z3,z4,z5,z65]),(0,[z1,z3,z4,z20,z5,z6,z60]),(0,[z1,z17,z58,z3,z4,z5,z6]),(0,[z1,z17,z8,z3,z75,z4,z5]),(0,[z1,z581,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z582,z4,z5,z6]),(0,[z1,z18,z3,z4,z140,z5,z6]),(0,[z19,z1,z8,z3,z53,z5,z6]),(0,[z1,z55,z528,z3,z4,z5,z6])],[(1,[z1,z199,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z583,z6]),(0,[z1,z103,z8,z3,z4,z5,z6]),(0,[z1,z584,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z155,z6])]],
   [[(0,[z1,z585,z8,z3,z4,z5,z6]),(0,[z1,z538,z8,z3,z4,z5,z6]),(0,[z586,z1,z8,z3,z4,z5,z6]),(0,[z1,z3,z4,z20,z5,z178,z6]),(0,[z1,z18,z3,z4,z53,z5,z6]),(0,[z100,z1,z8,z3,z75,z5,z6]),(0,[z1,z8,z3,z4,z587,z5,z6])],[(0,[z1,z8,z3,z4,z196,z5,z6]),(1,[z1,z183,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z588,z6]),(0,[z1,z9,z8,z205,z3,z4,z6]),(0,[z1,z8,z345,z3,z4,z5,z6]),(0,[z1,z8,z3,z45,z4,z5,z6]),(0,[z1,z8,z589,z3,z4,z5,z6]),(0,[z1,z90,z8,z4,z5,z6,z109])],[(0,[z1,z590,z8,z3,z4,z5,z6]),(0,[z1,z18,z8,z3,z208,z5,z6]),(0,[z1,z591,z8,z3,z4,z5,z6]),(1,[z1,z8,z3,z4,z76,z6])],[(0,[z132,z1,z9,z3,z4,z5,z6]),(0,[z1,z3,z81,z4,z5,z56,z6]),(0,[z1,z17,z3,z4,z40,z5,z6]),(0,[z1,z3,z4,z5,z178,z56,z6])],[(0,[z0,z1,z9,z3,z4,z5,z6]),(0,[z1,z469,z18,z3,z4,z5,z6]),(0,[z1,z30,z8,z3,z4,z14,z6]),(0,[z1,z8,z3,z4,z592,z5,z6])],[(0,[z146,z1,z8,z3,z4,z5,z176]),(0,[z231,z1,z30,z8,z3,z4,z6]),(1,[z19,z1,z8,z53,z5,z6]),(0,[z1,z593,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z66,z5,z6])],[(0,[z1,z17,z8,z28,z3,z4,z5]),(0,[z1,z8,z44,z3,z4,z5,z6]),(1,[z1,z419,z3,z4,z5,z6]),(1,[z1,z484,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z6,z594]),(1,[z1,z8,z3,z4,z5,z314]),(0,[z1,z8,z3,z4,z5,z595,z6]),(0,[z1,z8,z3,z596,z4,z5,z6]),(0,[z1,z538,z8,z3,z81,z4,z6]),(0,[z1,z478,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z597,z5,z6]),(0,[z1,z8,z3,z4,z598,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z599]),(0,[z600,z1,z8,z3,z4,z5,z6])]],
   [[(0,[z1,z8,z3,z4,z5,z6,z601]),(0,[z1,z283,z8,z3,z4,z5,z6]),(0,[z1,z30,z8,z3,z4,z178,z6]),(0,[z1,z528,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z6,z602]),(0,[z1,z515,z17,z3,z4,z5,z6]),(0,[z1,z8,z3,z603,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z604,z6])],[(0,[z1,z52,z3,z4,z5,z56,z6]),(0,[z1,z8,z3,z4,z5,z6,z605]),(0,[z606,z1,z8,z3,z4,z5,z6]),(0,[z100,z1,z57,z8,z3,z4,z5]),(0,[z1,z3,z4,z84,z5,z56,z6]),(0,[z1,z8,z3,z39,z4,z40,z6]),(0,[z607,z1,z8,z3,z4,z5,z6])],[(0,[z1,z16,z8,z3,z4,z5,z6]),(0,[z1,z608,z8,z3,z4,z5,z6]),(0,[z124,z231,z8,z3,z4,z5,z6]),(0,[z609,z1,z8,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z20,z5,z6]),(0,[z1,z8,z28,z3,z4,z5,z69])],[(0,[z1,z8,z3,z4,z5,z610,z6]),(0,[z1,z611,z8,z3,z4,z5,z6]),(0,[z1,z612,z8,z3,z4,z5,z6]),(0,[z1,z17,z18,z3,z4,z5,z6]),(0,[z613,z1,z8,z3,z4,z5,z6])],[(0,[z614,z1,z8,z3,z4,z5,z6]),(1,[z1,z3,z4,z5,z64,z6]),(0,[z1,z72,z2,z8,z4,z5,z6]),(0,[z1,z58,z8,z3,z4,z54,z6]),(1,[z1,z8,z44,z45,z5,z6])],[(0,[z1,z608,z8,z3,z63,z4,z6]),(0,[z1,z8,z3,z4,z5,z615,z6]),(0,[z1,z616,z18,z3,z4,z5,z6]),(0,[z1,z617,z8,z3,z4,z5,z6]),(0,[z1,z17,z205,z3,z4,z5,z6]),(0,[z1,z247,z3,z75,z4,z5,z6])],[(0,[z1,z618,z8,z3,z4,z5,z6]),(1,[z146,z8,z3,z134,z5,z6]),(0,[z1,z3,z4,z5,z56,z6,z26]),(0,[z1,z8,z3,z4,z5,z6,z619]),(0,[z1,z8,z3,z4,z277,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z394]),(1,[z1,z8,z3,z4,z5,z420]),(0,[z1,z30,z8,z4,z5,z218,z6]),(1,[z1,z3,z4,z5,z6,z246])]],
   [[(0,[z124,z1,z8,z205,z3,z4,z6]),(0,[z1,z8,z3,z620,z4,z5,z6]),(0,[z1,z8,z4,z5,z218,z6,z60]),(0,[z1,z8,z3,z4,z40,z6,z109]),(0,[z1,z8,z3,z4,z621,z5,z6])],[(0,[z1,z8,z622,z3,z4,z5,z6]),(0,[z1,z17,z8,z3,z4,z5,z26]),(0,[z1,z44,z3,z4,z20,z5,z6]),(0,[z1,z18,z3,z4,z5,z14,z6]),(0,[z1,z3,z4,z5,z56,z6,z6]),(0,[z1,z623,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z624,z5,z6]),(0,[z1,z8,z3,z625,z4,z5,z6]),(0,[z1,z189,z8,z3,z5,z178,z6]),(0,[z1,z3,z75,z4,z443,z5,z6]),(0,[z1,z8,z3,z4,z626,z5,z6])],[(0,[z132,z1,z3,z4,z59,z5,z6]),(0,[z1,z18,z3,z4,z5,z6,z60]),(0,[z1,z530,z17,z3,z4,z5,z6]),(0,[z627,z1,z8,z3,z4,z5,z6]),(1,[z1,z31,z8,z4,z5,z60]),(0,[z1,z322,z3,z39,z4,z5,z6]),(1,[z1,z3,z4,z443,z5,z6]),(0,[z1,z8,z4,z5,z172,z6,z109])],[(1,[z1,z18,z3,z4,z5,z6]),(0,[z1,z17,z8,z3,z4,z5,z6]),(0,[z628,z1,z8,z3,z4,z5,z6]),(0,[z100,z1,z230,z3,z4,z5,z6])],[(0,[z0,z1,z17,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z629,z6]),(1,[z1,z8,z237,z4,z5,z6]),(0,[z146,z1,z8,z70,z4,z5,z6]),(0,[z146,z8,z3,z4,z134,z5,z6]),(0,[z1,z8,z3,z630,z4,z5,z6]),(0,[z1,z72,z2,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z301,z5,z6]),(0,[z1,z8,z3,z4,z5,z539,z6]),(1,[z1,z8,z205,z4,z140,z6])],[(0,[z1,z8,z3,z631,z4,z5,z6]),(1,[z1,z249,z8,z3,z4,z5]),(0,[z1,z8,z3,z4,z5,z632,z6]),(0,[z8,z3,z4,z49,z5,z240,z6]),(0,[z1,z3,z4,z20,z40,z5,z6]),(0,[z1,z18,z3,z4,z5,z178,z6]),(0,[z1,z616,z8,z3,z4,z5,z6]),(0,[z1,z30,z8,z3,z4,z68,z6]),(1,[z1,z8,z3,z39,z40,z6]),(0,[z1,z8,z3,z4,z5,z633,z6]),(0,[z1,z3,z4,z5,z155,z6,z109])],[(0,[z1,z8,z3,z4,z5,z634,z6]),(0,[z232,z1,z8,z3,z63,z5,z6]),(0,[z1,z8,z635,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z636,z5,z6]),(0,[z637,z1,z8,z3,z4,z5,z6])],[(0,[z1,z17,z3,z4,z49,z5,z6]),(0,[z1,z18,z3,z208,z4,z5,z6]),(0,[z1,z8,z3,z638,z4,z5,z6]),(0,[z1,z30,z58,z8,z3,z4,z6]),(0,[z1,z3,z4,z5,z6,z246,z60]),(0,[z1,z8,z3,z4,z5,z639,z6])]],
   [[(0,[z0,z1,z77,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z40,z49,z6]),(0,[z1,z8,z3,z640,z4,z5,z6]),(0,[z1,z55,z388,z3,z4,z5,z6])],[(0,[z1,z10,z3,z4,z20,z5,z6]),(0,[z1,z120,z18,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z21,z5,z6]),(0,[z1,z57,z8,z3,z4,z5,z109]),(0,[z1,z3,z4,z5,z56,z6,z85]),(0,[z1,z8,z3,z4,z641,z5,z6])],[(1,[z1,z8,z3,z4,z5,z6]),(0,[z157,z8,z3,z4,z5,z65,z6]),(1,[z1,z8,z3,z4,z21,z5]),(0,[z1,z8,z3,z4,z5,z6,z221]),(0,[z1,z623,z3,z4,z5,z56,z6])],[(0,[z1,z8,z3,z642,z4,z5,z6]),(0,[z1,z8,z3,z4,z643,z5,z6]),(1,[z1,z3,z4,z462,z5,z6]),(1,[z1,z3,z4,z5,z27,z6]),(0,[z1,z8,z3,z4,z5,z644,z6]),(0,[z100,z1,z17,z8,z3,z4,z5]),(0,[z1,z31,z8,z3,z4,z5,z218]),(0,[z1,z8,z3,z645,z4,z5,z6])],[(1,[z1,z8,z3,z191,z5,z6]),(0,[z1,z8,z3,z646,z4,z5,z6]),(0,[z1,z17,z3,z4,z5,z56,z6]),(0,[z1,z17,z3,z4,z53,z5,z6]),(0,[z1,z17,z3,z39,z4,z5,z6]),(1,[z1,z57,z3,z4,z5,z56])],[(2,[z1,z3,z4,z21,z5]),(0,[z1,z8,z3,z4,z647,z5,z6]),(0,[z648,z1,z8,z3,z4,z5,z6])],[(0,[z1,z77,z3,z4,z5,z56,z6]),(0,[z1,z3,z63,z4,z5,z56,z6]),(0,[z649,z1,z8,z3,z4,z5,z6]),(1,[z1,z217,z3,z4,z5,z6]),(1,[z1,z10,z81,z4,z5,z6]),(0,[z1,z17,z3,z81,z4,z5,z6]),(0,[z1,z8,z3,z330,z4,z5,z6]),(1,[z1,z18,z3,z208,z5,z6]),(0,[z1,z8,z3,z4,z5,z650,z6]),(0,[z1,z8,z3,z651,z4,z5,z6])],[(0,[z1,z8,z3,z4,z652,z5,z6]),(0,[z1,z8,z3,z4,z653,z5,z6]),(0,[z119,z1,z3,z4,z20,z5,z6]),(0,[z1,z135,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z654,z6]),(0,[z554,z1,z17,z3,z4,z5,z6])]],
   [[(0,[z1,z8,z3,z4,z5,z655,z6]),(0,[z1,z8,z3,z4,z656,z5,z6]),(0,[z1,z8,z657,z3,z4,z5,z6]),(0,[z157,z1,z8,z28,z3,z4,z5]),(0,[z1,z658,z8,z3,z4,z5,z6]),(0,[z1,z120,z8,z3,z4,z5,z6]),(0,[z1,z120,z8,z3,z20,z5,z6]),(0,[z1,z17,z3,z4,z94,z5,z6]),(0,[z1,z3,z4,z5,z56,z6,z71]),(0,[z659,z1,z8,z3,z4,z5,z6])],[(0,[z1,z105,z8,z3,z4,z5,z6]),(1,[z1,z3,z4,z21,z20,z5]),(0,[z374,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z660,z6])],[(0,[z661,z1,z8,z3,z4,z5,z6]),(0,[z1,z662,z8,z3,z4,z5,z6]),(0,[z1,z3,z4,z20,z5,z6,z458]),(0,[z663,z1,z8,z3,z4,z5,z6])],[(0,[z1,z8,z664,z3,z4,z5,z6]),(0,[z1,z30,z3,z4,z20,z5,z6]),(1,[z1,z3,z4,z5,z56,z6]),(0,[z1,z30,z8,z3,z4,z94,z6]),(0,[z1,z665,z8,z3,z4,z5,z6])],[(0,[z1,z666,z18,z3,z4,z5,z6]),(0,[z1,z8,z28,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z667,z6]),(0,[z1,z447,z3,z4,z5,z69,z6])],[(0,[z1,z8,z3,z4,z271,z5,z6]),(0,[z1,z8,z3,z4,z5,z240,z6]),(0,[z1,z8,z3,z4,z5,z668,z6]),(0,[z669,z1,z8,z3,z4,z5,z6]),(0,[z670,z1,z18,z3,z4,z5,z6]),(1,[z1,z17,z3,z4,z5,z221]),(0,[z1,z8,z3,z4,z5,z310,z6])],[(0,[z157,z1,z8,z3,z4,z5,z65]),(0,[z157,z1,z18,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z56,z6,z109]),(0,[z1,z8,z3,z4,z255,z5,z6]),(0,[z1,z8,z3,z4,z76,z5,z6]),(0,[z1,z8,z3,z4,z5,z671,z6])],[(0,[z1,z8,z3,z4,z672,z5,z6]),(0,[z1,z8,z673,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z674,z6]),(1,[z1,z283,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z675,z5,z6]),(0,[z1,z8,z3,z4,z68,z5,z71])]],
   [[(1,[z1,z8,z70,z4,z5,z6]),(0,[z146,z1,z8,z3,z4,z271,z6]),(0,[z1,z17,z8,z3,z4,z5,z109]),(0,[z1,z8,z3,z40,z5,z178,z6]),(0,[z1,z8,z3,z75,z4,z5,z71]),(0,[z1,z90,z8,z3,z4,z5,z6])],[(0,[z676,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z273,z5,z6]),(0,[z1,z3,z4,z20,z49,z5,z6]),(0,[z1,z677,z8,z3,z4,z5,z6]),(0,[z1,z120,z3,z4,z5,z56,z6]),(0,[z659,z1,z3,z4,z5,z56,z6]),(0,[z1,z55,z8,z28,z3,z4,z5]),(0,[z1,z8,z678,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z6,z314]),(0,[z1,z105,z3,z4,z5,z56,z6]),(0,[z1,z8,z3,z4,z679,z5,z6]),(0,[z1,z17,z3,z4,z134,z5,z6]),(0,[z1,z8,z3,z4,z680,z5,z6]),(0,[z1,z8,z3,z681,z4,z5,z6]),(0,[z1,z18,z3,z4,z40,z5,z6]),(1,[z1,z3,z4,z5,z209,z6]),(0,[z1,z8,z3,z4,z5,z682,z6])],[(0,[z1,z666,z8,z3,z4,z5,z6]),(0,[z1,z183,z8,z3,z4,z5,z6]),(0,[z683,z1,z8,z3,z4,z5,z6]),(0,[z157,z1,z8,z3,z4,z5,z26]),(0,[z1,z8,z3,z4,z5,z6,z684]),(0,[z215,z1,z3,z4,z20,z5,z6]),(0,[z1,z685,z8,z3,z4,z5,z6]),(0,[z1,z205,z3,z4,z5,z56,z6]),(0,[z1,z686,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z687]),(1,[z1,z471,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z178,z6,z109]),(0,[z688,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z689,z5,z6])],[(0,[z1,z690,z8,z3,z4,z5,z6]),(0,[z1,z691,z8,z3,z4,z5,z6]),(0,[z670,z1,z8,z3,z4,z5,z6]),(0,[z1,z57,z8,z3,z4,z5,z56]),(1,[z1,z8,z3,z4,z131,z6])],[(0,[z157,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z492,z5,z6]),(1,[z1,z17,z3,z4,z5,z56]),(0,[z1,z8,z3,z4,z5,z692,z6]),(0,[z1,z8,z3,z4,z94,z6,z109])],[(0,[z1,z8,z52,z3,z4,z5,z6]),(1,[z1,z504,z3,z4,z5,z6]),(0,[z1,z8,z3,z693,z4,z5,z6]),(0,[z1,z8,z3,z4,z49,z178,z6]),(0,[z694,z1,z8,z3,z4,z5,z6]),(0,[z1,z3,z4,z20,z53,z5,z6]),(0,[z100,z1,z3,z4,z20,z5,z6]),(0,[z1,z3,z4,z20,z5,z56,z6]),(0,[z695,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z28,z3,z4,z5,z218]),(0,[z1,z696,z8,z3,z4,z5,z6])],[(0,[z1,z249,z8,z3,z63,z4,z5]),(0,[z231,z1,z8,z205,z3,z4,z6]),(0,[z1,z55,z18,z3,z4,z5,z6]),(0,[z1,z8,z188,z3,z4,z5,z14])]],
   [[(0,[z1,z8,z3,z4,z5,z697,z6]),(0,[z1,z8,z3,z698,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z699]),(0,[z700,z1,z8,z3,z4,z5,z6]),(0,[z1,z17,z57,z3,z4,z5,z6]),(0,[z1,z8,z3,z45,z4,z310,z6])],[(0,[z1,z57,z8,z3,z75,z4,z5]),(0,[z1,z30,z8,z3,z4,z140,z6])],[(0,[z1,z3,z4,z20,z94,z5,z6]),(0,[z1,z9,z8,z3,z4,z59,z6]),(0,[z1,z8,z3,z4,z5,z701,z6]),(1,[z1,z58,z3,z4,z59,z6]),(1,[z1,z17,z3,z75,z4,z5]),(0,[z19,z1,z8,z44,z4,z5,z6]),(0,[z1,z702,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z420])],[(0,[z1,z18,z18,z3,z4,z5,z6])],[(1,[z132,z105,z3,z4,z5,z6]),(0,[z1,z8,z703,z3,z4,z5,z6]),(0,[z1,z28,z3,z4,z20,z5,z6]),(0,[z1,z686,z3,z4,z5,z56,z6])],[(0,[z1,z3,z4,z273,z5,z240,z6]),(0,[z1,z18,z205,z3,z4,z5,z6]),(0,[z1,z704,z8,z3,z4,z5,z6])],[(1,[z1,z608,z8,z3,z4,z6]),(0,[z1,z705,z8,z3,z4,z5,z6]),(0,[z157,z1,z3,z4,z5,z56,z6]),(1,[z1,z8,z452,z3,z4,z5]),(0,[z100,z1,z8,z3,z4,z5,z71]),(0,[z1,z55,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z706,z5,z6]),(0,[z1,z2,z3,z81,z4,z5,z6]),(0,[z1,z3,z4,z204,z20,z5,z6]),(0,[z1,z31,z8,z28,z4,z5,z6]),(0,[z1,z189,z8,z3,z4,z40,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z1,z3,z254,z20,z5,z6]),(0,[z1,z707,z3,z4,z5,z6])],[(0,[z1,z9,z3,z4,z490,z6]),(0,[z1,z494,z10,z81,z4,z5]),(0,[z1,z3,z4,z443,z5,z6]),(0,[z1,z17,z409,z3,z4,z5]),(0,[z1,z189,z3,z178,z56,z6]),(0,[z8,z3,z4,z5,z6,z708]),(0,[z1,z31,z8,z4,z5,z60]),(0,[z1,z90,z8,z4,z5,z71]),(0,[z1,z709,z3,z4,z5,z6])],[(0,[z1,z710,z3,z4,z5,z6]),(0,[z1,z8,z237,z4,z5,z176]),(0,[z100,z1,z3,z4,z21,z5]),(0,[z1,z17,z3,z4,z68,z109]),(0,[z1,z30,z4,z14,z56,z6]),(0,[z100,z1,z127,z3,z4,z5])],[(0,[z1,z8,z4,z711,z5,z6]),(0,[z1,z8,z237,z4,z5,z6]),(0,[z1,z3,z167,z4,z712,z5]),(0,[z1,z72,z356,z4,z5,z6]),(0,[z1,z3,z45,z4,z21,z5])],[(0,[z1,z18,z3,z191,z5,z6]),(0,[z1,z4,z5,z172,z155,z6])],[(0,[z1,z3,z4,z713,z5,z6]),(0,[z1,z159,z4,z5,z6,z85]),(0,[z1,z714,z3,z4,z5,z6]),(0,[z1,z8,z28,z482,z4,z5])],[(0,[z1,z8,z3,z4,z715,z6]),(0,[z1,z8,z3,z4,z5,z716])],[(0,[z1,z8,z3,z4,z717,z6])],[(0,[z1,z3,z4,z5,z56,z144]),(0,[z8,z3,z4,z5,z718,z6]),(0,[z1,z90,z4,z20,z5,z6]),(0,[z1,z349,z112,z4,z5,z6])],[(0,[z1,z3,z4,z719,z5,z6]),(0,[z1,z17,z3,z4,z5,z64]),(0,[z1,z3,z4,z5,z720,z6]),(0,[z721,z8,z3,z4,z5,z6])],[(0,[z1,z3,z4,z462,z5,z6]),(0,[z1,z17,z3,z4,z5,z148]),(0,[z1,z8,z3,z4,z5,z722])],[(0,[z157,z3,z4,z5,z56,z65]),(0,[z1,z31,z8,z4,z5,z723])],[(0,[z1,z17,z3,z4,z5,z668]),(0,[z1,z11,z18,z3,z20,z5]),(0,[z1,z724,z3,z4,z5,z6]),(0,[z1,z8,z188,z3,z4,z5]),(0,[z1,z8,z3,z4,z725,z6])],[(0,[z1,z18,z3,z726,z5,z6]),(0,[z1,z3,z4,z277,z295,z5]),(0,[z1,z623,z17,z3,z4,z5]),(1,[z1,z31,z8,z4,z131]),(0,[z1,z180,z4,z5,z172,z6])],[(0,[z1,z17,z3,z4,z5,z539]),(0,[z1,z727,z3,z4,z5,z6]),(0,[z1,z8,z4,z728,z5,z6]),(0,[z1,z3,z4,z729,z5,z6])],[(0,[z1,z8,z3,z4,z5,z730]),(0,[z1,z8,z3,z4,z5,z731]),(0,[z1,z447,z3,z282,z5,z6])]],
   [[(0,[z132,z105,z3,z4,z5,z314]),(0,[z124,z3,z4,z20,z240,z6]),(0,[z1,z72,z2,z4,z5,z6]),(0,[z1,z696,z8,z3,z4,z68])],[(0,[z1,z3,z4,z5,z56,z176]),(0,[z1,z3,z4,z5,z732,z6])],[(0,[z1,z3,z4,z5,z56,z6]),(0,[z1,z3,z39,z4,z21,z5])],[(0,[z1,z3,z4,z733,z5,z6]),(0,[z1,z734,z3,z4,z5,z6]),(0,[z124,z424,z8,z3,z4,z6])],[(0,[z1,z3,z4,z5,z735,z6]),(0,[z1,z8,z206,z91,z3,z4]),(0,[z1,z3,z4,z21,z5,z65]),(0,[z1,z3,z81,z4,z21,z5]),(0,[z1,z8,z3,z4,z5,z736]),(0,[z1,z8,z3,z726,z5,z6]),(0,[z1,z737,z18,z3,z4,z6]),(0,[z1,z18,z3,z4,z131,z6]),(0,[z1,z738,z3,z4,z5,z6]),(0,[z1,z739,z3,z4,z5,z6])],[(0,[z1,z237,z4,z5,z56,z6]),(0,[z1,z3,z4,z5,z6,z740]),(1,[z1,z8,z3,z4,z741])],[(0,[z1,z17,z437,z3,z4,z5]),(0,[z1,z8,z3,z4,z192,z200]),(0,[z1,z44,z45,z20,z5,z6]),(0,[z1,z17,z742,z3,z4,z5]),(0,[z1,z743,z3,z4,z5,z6])],[(0,[z1,z504,z237,z4,z5,z6]),(0,[z1,z744,z8,z3,z4,z5])],[(0,[z1,z17,z494,z3,z4,z5])],[],[(0,[z1,z745,z3,z4,z5,z6]),(0,[z1,z17,z3,z4,z5,z746]),(0,[z1,z747,z3,z4,z5,z6])],[(0,[z1,z748,z8,z3,z5,z6]),(0,[z231,z18,z3,z4,z49,z6]),(0,[z1,z3,z4,z749,z5,z6]),(0,[z1,z9,z385,z3,z4,z6]),(0,[z1,z58,z3,z4,z750,z6]),(0,[z1,z8,z3,z4,z751,z6]),(0,[z1,z8,z3,z4,z131,z6])],[(0,[z1,z8,z752,z4,z5,z6]),(0,[z1,z3,z4,z192,z56,z6]),(0,[z1,z8,z3,z4,z753,z5]),(0,[z1,z17,z3,z4,z5,z56]),(0,[z1,z754,z3,z4,z5,z6]),(0,[z1,z90,z8,z4,z5,z69]),(0,[z1,z180,z90,z4,z5,z6])],[(0,[z1,z233,z3,z4,z5,z6]),(0,[z1,z755,z3,z4,z5,z6]),(0,[z756,z1,z8,z3,z5,z6]),(0,[z1,z17,z31,z28,z4,z5]),(0,[z1,z243,z28,z3,z4,z5]),(0,[z1,z8,z3,z4,z178,z210])],[(0,[z1,z3,z4,z757,z5,z6]),(0,[z1,z758,z3,z4,z5,z6])],[(0,[z1,z362,z3,z4,z5,z56]),(0,[z1,z17,z3,z4,z76,z6]),(0,[z1,z759,z3,z4,z5,z6])]],
   [[(0,[z146,z8,z3,z134,z271,z6]),(0,[z1,z8,z3,z4,z5,z760]),(0,[z1,z72,z3,z4,z21,z5]),(0,[z1,z3,z4,z5,z750,z6]),(0,[z1,z17,z3,z576,z4,z5])],[(0,[z1,z17,z3,z4,z5,z223]),(0,[z1,z17,z3,z75,z4,z5]),(0,[z1,z3,z4,z761,z5,z6]),(0,[z1,z8,z321,z3,z4,z94])],[(0,[z1,z762,z3,z4,z5,z6]),(0,[z62,z183,z63,z4,z5,z6]),(0,[z232,z1,z763,z3,z5,z6]),(0,[z231,z8,z3,z4,z49,z6]),(0,[z1,z3,z4,z5,z764,z6]),(0,[z1,z8,z4,z5,z218,z723])],[(0,[z132,z105,z3,z4,z5,z6]),(0,[z765,z77,z3,z4,z5,z6]),(0,[z1,z766,z8,z3,z4,z5]),(0,[z1,z767,z3,z4,z5,z6]),(0,[z1,z3,z4,z768,z21,z5])],[(0,[z1,z8,z769,z4,z5,z6]),(0,[z1,z17,z3,z4,z5,z27]),(0,[z1,z8,z4,z140,z86,z6])],[(0,[z1,z18,z3,z198,z5,z6]),(0,[z1,z17,z3,z4,z5,z655]),(0,[z1,z30,z8,z288,z4,z6]),(0,[z1,z3,z4,z20,z5,z770]),(0,[z1,z3,z4,z5,z257,z6]),(0,[z1,z8,z3,z4,z771,z6]),(0,[z1,z772,z3,z4,z5,z6])],[(0,[z1,z28,z3,z4,z21,z5]),(0,[z1,z773,z3,z4,z5,z6]),(0,[z1,z189,z8,z3,z178,z210])],[(0,[z1,z9,z3,z4,z21,z5]),(0,[z1,z17,z3,z4,z5,z117]),(0,[z1,z623,z3,z5,z95,z6])],[(0,[z1,z18,z3,z226,z5,z6]),(0,[z62,z249,z8,z63,z4,z5]),(0,[z340,z17,z3,z4,z5,z65]),(0,[z607,z8,z3,z4,z5,z65]),(0,[z1,z3,z4,z5,z6,z774])],[(0,[z334,z8,z3,z4,z5,z26]),(0,[z1,z3,z4,z775,z5,z6])],[(0,[z1,z3,z4,z776,z20,z5]),(0,[z1,z3,z4,z21,z282,z5])],[(0,[z1,z777,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z271,z6]),(0,[z1,z3,z4,z712,z5,z6]),(0,[z1,z8,z3,z4,z712,z5]),(0,[z1,z55,z3,z4,z21,z5]),(0,[z1,z17,z31,z4,z140,z5]),(0,[z1,z17,z3,z4,z274,z5])],[(0,[z157,z74,z3,z4,z5,z65]),(0,[z1,z17,z159,z3,z4,z5]),(0,[z100,z1,z3,z20,z5,z69]),(0,[z1,z180,z3,z4,z5,z6]),(0,[z1,z778,z3,z4,z5,z6]),(0,[z1,z779,z3,z4,z5,z6])],[(0,[z1,z10,z552,z4,z5,z6])],[(0,[z1,z608,z3,z4,z56,z6])],[(0,[z1,z780,z3,z4,z5,z6])]],
   [[(0,[z1,z781,z3,z4,z5,z6]),(0,[z1,z17,z3,z4,z5,z529]),(0,[z19,z1,z3,z4,z21,z5]),(0,[z1,z3,z75,z5,z209,z6])],[(0,[z1,z17,z237,z4,z5,z6]),(0,[z1,z3,z4,z5,z782,z6]),(0,[z1,z74,z3,z4,z5,z26]),(0,[z1,z3,z4,z21,z196,z5]),(0,[z1,z18,z3,z4,z310,z6]),(0,[z1,z17,z3,z4,z5,z783])],[(0,[z1,z608,z183,z3,z4,z6]),(0,[z1,z3,z5,z69,z209,z6]),(0,[z1,z8,z205,z4,z24,z6])],[(0,[z1,z74,z3,z4,z5,z6]),(0,[z1,z784,z8,z3,z4,z6]),(0,[z1,z785,z8,z3,z4,z5]),(0,[z1,z538,z18,z3,z4,z6]),(0,[z1,z3,z4,z5,z466,z56]),(0,[z1,z3,z4,z295,z5,z54])],[(0,[z1,z17,z3,z4,z5,z265]),(0,[z1,z8,z3,z4,z5,z786]),(0,[z1,z787,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z788,z6]),(0,[z1,z789,z3,z4,z5,z6]),(0,[z1,z8,z3,z115,z5,z71]),(0,[z100,z1,z447,z3,z5,z69])],[(0,[z0,z1,z3,z4,z21,z5]),(1,[z1,z8,z3,z790,z6])],[(0,[z1,z791,z3,z4,z5,z6]),(0,[z1,z792,z3,z4,z5,z6])],[(0,[z1,z447,z3,z152,z5,z6]),(0,[z19,z1,z17,z53,z5,z6]),(0,[z1,z3,z4,z793,z56,z6]),(0,[z1,z8,z3,z4,z794,z6])],[(0,[z1,z8,z3,z4,z795,z5]),(0,[z1,z3,z4,z5,z796,z6]),(0,[z1,z3,z4,z20,z797,z6]),(0,[z1,z3,z4,z20,z5,z210]),(0,[z1,z366,z3,z4,z21,z5]),(0,[z1,z8,z3,z4,z310,z6])],[(0,[z1,z798,z8,z3,z4,z5]),(0,[z1,z57,z8,z3,z4,z33]),(0,[z1,z264,z3,z4,z5,z210])],[(0,[z1,z799,z3,z4,z5,z6]),(0,[z1,z17,z188,z3,z4,z5]),(0,[z1,z8,z205,z3,z4,z236])],[(0,[z1,z8,z800,z4,z5,z6]),(0,[z1,z8,z3,z801,z5,z6]),(0,[z231,z1,z3,z4,z21,z5]),(0,[z1,z802,z3,z4,z5,z6]),(0,[z1,z30,z8,z4,z682,z6]),(0,[z1,z484,z188,z3,z4,z5])],[(0,[z1,z8,z3,z4,z5,z803]),(0,[z1,z804,z3,z4,z5,z6]),(0,[z1,z30,z4,z20,z14,z6]),(0,[z1,z784,z3,z4,z56,z6]),(0,[z1,z805,z3,z4,z255,z5])],[(0,[z1,z3,z63,z4,z21,z5]),(0,[z1,z322,z3,z4,z5,z6])],[(0,[z1,z806,z3,z4,z5,z6]),(0,[z1,z807,z3,z4,z5,z6]),(0,[z1,z8,z808,z3,z4,z5]),(0,[z1,z253,z3,z4,z98,z6]),(0,[z1,z809,z3,z4,z5,z6])],[(0,[z1,z504,z3,z4,z271,z6]),(1,[z1,z8,z4,z5,z723])]],
   [[(0,[z1,z8,z810,z4,z5,z6]),(0,[z1,z8,z3,z4,z811,z6]),(0,[z1,z8,z812,z4,z5,z6])],[(0,[z232,z1,z249,z8,z3,z5]),(0,[z1,z3,z4,z271,z56,z6]),(0,[z1,z813,z3,z4,z5,z6]),(0,[z1,z3,z4,z21,z204,z5]),(0,[z1,z3,z4,z21,z59,z5]),(0,[z1,z8,z28,z375,z4,z5]),(0,[z1,z8,z44,z728,z5,z6])],[(0,[z1,z3,z191,z20,z5,z6]),(1,[z1,z3,z4,z712,z5]),(0,[z1,z17,z3,z4,z5,z303]),(0,[z1,z120,z11,z3,z20,z5]),(0,[z1,z814,z3,z4,z5,z6])],[(0,[z0,z502,z3,z4,z5,z6]),(0,[z659,z77,z3,z4,z5,z6])],[(0,[z815,z3,z4,z20,z5,z6]),(0,[z1,z11,z230,z3,z4,z5]),(0,[z1,z3,z4,z5,z6,z816])],[(0,[z1,z8,z3,z4,z817,z6]),(0,[z1,z3,z4,z5,z644,z56]),(1,[z1,z8,z3,z5,z818])],[(0,[z1,z3,z4,z273,z5,z819]),(0,[z1,z17,z205,z3,z4,z68]),(0,[z1,z3,z4,z5,z820,z6])],[(0,[z1,z821,z3,z4,z5,z6]),(0,[z1,z3,z4,z4,z21,z5]),(0,[z1,z18,z3,z4,z33,z6]),(0,[z1,z822,z3,z4,z5,z6])],[(0,[z1,z823,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z824,z6]),(0,[z1,z8,z3,z4,z5,z825]),(0,[z1,z3,z4,z826,z5,z6]),(0,[z1,z18,z188,z3,z4,z5]),(0,[z1,z28,z742,z3,z4,z5])],[(0,[z1,z189,z3,z20,z178,z6]),(0,[z1,z3,z4,z5,z654,z56]),(0,[z1,z58,z3,z4,z295,z59]),(0,[z1,z17,z3,z4,z131,z6])],[],[(0,[z1,z3,z4,z5,z816,z221])],[(0,[z1,z827,z3,z4,z5,z6]),(0,[z1,z3,z4,z828,z5,z6]),(0,[z1,z742,z3,z4,z5,z6]),(0,[z1,z31,z8,z4,z5,z536])],[(0,[z1,z18,z206,z3,z4,z5]),(0,[z1,z90,z4,z5,z56,z6])],[(0,[z1,z8,z3,z4,z829,z6]),(0,[z1,z187,z3,z191,z5,z6]),(0,[z1,z830,z3,z4,z5,z6]),(0,[z100,z1,z17,z3,z4,z5]),(0,[z1,z8,z28,z3,z4,z131]),(0,[z1,z8,z3,z4,z33,z6]),(0,[z1,z55,z8,z3,z4,z68])],[(0,[z1,z8,z3,z4,z831,z6]),(0,[z1,z832,z3,z4,z5,z6]),(0,[z1,z8,z833,z3,z4,z6]),(0,[z119,z1,z3,z4,z21,z5]),(0,[z1,z3,z4,z5,z834,z6])]],
   [[(0,[z231,z17,z3,z4,z49,z6]),(0,[z1,z17,z3,z4,z309,z5]),(0,[z19,z1,z18,z53,z5,z6]),(0,[z1,z835,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z836,z5]),(0,[z1,z2,z3,z4,z5,z144]),(0,[z1,z8,z3,z4,z5,z837]),(0,[z146,z445,z8,z3,z5,z6]),(0,[z231,z8,z3,z4,z718,z6]),(0,[z1,z17,z3,z541,z4,z5])],[(0,[z1,z11,z8,z3,z4,z5]),(0,[z1,z17,z3,z4,z5,z165])],[(0,[z1,z838,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z839,z210])],[(0,[z1,z8,z3,z840,z5,z6]),(0,[z1,z8,z206,z3,z4,z5]),(0,[z1,z188,z841,z3,z4,z5])],[(0,[z1,z17,z3,z4,z5,z150]),(0,[z132,z765,z3,z4,z5,z6]),(0,[z1,z17,z3,z4,z392,z5])],[(0,[z8,z752,z63,z4,z5,z6]),(0,[z1,z842,z8,z3,z4,z6]),(0,[z1,z120,z3,z282,z5,z6])],[(0,[z1,z843,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z844,z6]),(0,[z1,z17,z3,z4,z5,z363]),(0,[z1,z3,z4,z5,z845,z6])],[(0,[z1,z3,z4,z5,z846,z6]),(0,[z1,z8,z205,z168,z4,z6]),(0,[z1,z3,z39,z40,z56,z6])],[(0,[z1,z847,z8,z3,z4,z5]),(0,[z146,z8,z3,z134,z192,z6]),(0,[z1,z17,z3,z4,z271,z6]),(0,[z1,z848,z3,z4,z5,z6]),(0,[z1,z17,z3,z4,z5,z373]),(0,[z157,z233,z3,z4,z5,z65]),(0,[z1,z849,z3,z4,z5,z6])],[(0,[z62,z8,z91,z63,z4,z6]),(0,[z1,z17,z3,z4,z5,z302])],[(0,[z232,z1,z3,z20,z5,z6]),(0,[z1,z120,z3,z20,z5,z6]),(0,[z1,z44,z45,z5,z56,z6]),(0,[z1,z3,z4,z850,z5,z6])],[(0,[z132,z105,z3,z4,z5,z144]),(0,[z1,z17,z3,z4,z5,z560]),(0,[z1,z851,z249,z3,z4,z5]),(0,[z1,z852,z3,z4,z5,z6]),(0,[z1,z3,z4,z21,z5,z26]),(0,[z1,z10,z330,z4,z5,z6])],[(0,[z1,z18,z3,z4,z192,z6]),(0,[z1,z538,z17,z3,z4,z6]),(0,[z1,z159,z494,z3,z4,z5]),(0,[z1,z8,z4,z853,z14,z6])],[(0,[z1,z2,z854,z4,z5,z6]),(0,[z1,z3,z4,z21,z5,z6]),(0,[z1,z3,z4,z59,z750,z6]),(0,[z1,z8,z3,z40,z790,z6])],[(0,[z1,z855,z3,z4,z5,z420])]],
   [[(0,[z62,z232,z8,z63,z5,z6]),(0,[z1,z249,z18,z3,z4,z5]),(0,[z564,z8,z3,z4,z240,z6]),(0,[z1,z4,z20,z5,z856,z6]),(0,[z1,z857,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z858]),(0,[z1,z859,z3,z4,z5,z6])],[(0,[z1,z284,z3,z4,z5,z6]),(0,[z1,z3,z512,z20,z5,z6]),(0,[z1,z18,z3,z379,z5,z6])],[(0,[z1,z8,z3,z4,z860,z6]),(0,[z1,z861,z3,z4,z5,z6]),(0,[z1,z854,z8,z4,z5,z6]),(0,[z1,z3,z4,z862,z5,z6]),(0,[z1,z3,z4,z20,z94,z109]),(0,[z1,z8,z3,z4,z863,z5]),(0,[z1,z8,z864,z4,z5,z6]),(0,[z1,z55,z8,z3,z4,z741])],[(0,[z1,z8,z865,z4,z5,z6]),(0,[z1,z8,z3,z4,z192,z6]),(0,[z1,z3,z4,z866,z5,z6]),(0,[z1,z18,z3,z75,z5,z71]),(0,[z1,z17,z321,z3,z4,z5]),(0,[z1,z3,z4,z775,z255,z5])],[(0,[z1,z8,z867,z3,z4,z5]),(0,[z1,z8,z205,z546,z4,z6]),(0,[z1,z8,z4,z5,z868,z6])],[(0,[z1,z249,z3,z4,z5,z56]),(0,[z439,z8,z63,z4,z5,z6]),(0,[z232,z1,z8,z237,z5,z6]),(0,[z1,z17,z3,z4,z310,z6]),(0,[z1,z3,z4,z869,z5,z6]),(0,[z1,z870,z3,z4,z5,z6])],[(0,[z1,z18,z3,z4,z271,z6]),(0,[z1,z8,z871,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z872]),(0,[z1,z258,z3,z4,z5,z6])],[(0,[z1,z3,z4,z5,z150,z144]),(0,[z1,z17,z3,z4,z656,z5]),(0,[z1,z440,z17,z3,z4,z5])],[(0,[z100,z1,z8,z3,z5,z818])],[(0,[z1,z873,z3,z4,z5,z6]),(0,[z1,z3,z4,z255,z5,z6]),(0,[z1,z874,z3,z4,z5,z6]),(0,[z1,z3,z4,z875,z5,z6]),(0,[z1,z8,z3,z75,z5,z71])],[(0,[z1,z427,z3,z20,z5,z6]),(1,[z1,z876,z3,z4,z5])],[(0,[z1,z206,z3,z4,z20,z5]),(0,[z1,z8,z3,z4,z877,z6]),(0,[z1,z8,z3,z4,z271,z176]),(0,[z146,z8,z3,z134,z5,z200])],[],[(0,[z1,z3,z4,z59,z5,z144]),(0,[z1,z3,z4,z5,z878,z6]),(0,[z1,z3,z4,z879,z5,z6]),(0,[z1,z3,z4,z131,z6,z246])]],
   [[(0,[z1,z10,z3,z4,z295,z5]),(0,[z1,z44,z45,z12,z5,z6])],[(0,[z1,z18,z3,z4,z5,z200]),(0,[z374,z3,z4,z196,z5,z6]),(0,[z1,z8,z28,z4,z5,z229]),(0,[z1,z880,z3,z4,z5,z6])],[(0,[z1,z469,z3,z4,z5,z27]),(0,[z1,z881,z3,z4,z5,z219]),(0,[z1,z90,z8,z4,z40,z6])],[(0,[z1,z52,z3,z4,z21,z5]),(0,[z1,z3,z4,z21,z5,z109]),(0,[z1,z882,z3,z4,z5,z6])],[(0,[z1,z883,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z884]),(0,[z1,z30,z17,z3,z4,z68]),(0,[z1,z3,z4,z5,z885,z6])],[(0,[z1,z8,z886,z3,z4,z5]),(0,[z1,z3,z4,z887,z5,z6]),(0,[z1,z888,z3,z4,z5,z6]),(0,[z1,z889,z3,z4,z21,z5]),(0,[z1,z3,z4,z21,z5,z95]),(0,[z1,z8,z3,z4,z5,z890]),(0,[z1,z891,z8,z3,z4,z5]),(0,[z1,z31,z3,z4,z282,z5])],[(0,[z1,z787,z3,z4,z5,z176]),(0,[z173,z1,z3,z4,z21,z5]),(0,[z1,z8,z3,z4,z5,z892]),(0,[z1,z893,z3,z4,z20,z5]),(0,[z3,z4,z20,z894,z5,z6]),(0,[z1,z3,z4,z282,z68,z5])],[(0,[z1,z3,z4,z5,z895,z6]),(0,[z1,z3,z4,z896,z5,z6])],[(0,[z1,z897,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z200]),(0,[z1,z504,z3,z4,z192,z6]),(0,[z898,z8,z3,z4,z5,z6]),(0,[z1,z3,z4,z899,z5,z6])],[(0,[z1,z3,z446,z20,z5,z6]),(0,[z1,z18,z3,z4,z5,z236]),(0,[z1,z18,z3,z4,z5,z219]),(0,[z1,z3,z4,z900,z56,z6]),(0,[z1,z901,z3,z4,z5,z6])],[(0,[z1,z902,z3,z4,z5,z6]),(0,[z1,z3,z4,z21,z5,z60])],[(0,[z1,z2,z4,z83,z5,z6]),(0,[z1,z903,z3,z4,z21,z5]),(0,[z1,z17,z3,z4,z5,z23]),(1,[z1,z30,z8,z4,z236]),(0,[z1,z322,z3,z39,z40,z6])],[(0,[z1,z8,z3,z4,z5,z904]),(0,[z1,z8,z70,z4,z271,z6]),(0,[z1,z8,z905,z4,z5,z6]),(0,[z1,z18,z3,z4,z123,z6]),(0,[z1,z17,z3,z4,z33,z6])],[(0,[z1,z906,z3,z4,z5,z6]),(0,[z1,z854,z81,z4,z5,z6]),(0,[z1,z3,z4,z5,z56,z210])],[(0,[z1,z3,z4,z5,z6,z907]),(0,[z1,z30,z8,z4,z853,z6])],[(0,[z1,z3,z4,z20,z5,z420]),(0,[z1,z447,z3,z4,z68,z5]),(0,[z1,z243,z3,z4,z131,z6]),(0,[z1,z528,z3,z4,z68,z5])]],
   [[(0,[z119,z3,z4,z5,z64,z26]),(0,[z1,z8,z3,z4,z853,z6]),(0,[z1,z8,z3,z4,z5,z236]),(0,[z1,z8,z3,z4,z5,z219])],[(0,[z1,z851,z3,z4,z5,z6]),(0,[z232,z1,z8,z91,z3,z6]),(0,[z1,z8,z3,z908,z5,z6]),(0,[z1,z909,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z910])],[(0,[z1,z17,z206,z3,z4,z5]),(0,[z1,z17,z378,z3,z4,z5]),(0,[z1,z17,z3,z4,z404,z5]),(0,[z1,z57,z3,z4,z443,z5])],[(0,[z1,z105,z3,z4,z21,z5]),(0,[z1,z8,z3,z4,z5,z911]),(0,[z1,z8,z3,z4,z123,z6]),(0,[z1,z912,z3,z4,z5,z6]),(0,[z1,z30,z8,z4,z236,z14])],[(0,[z1,z8,z3,z4,z5,z913])],[(0,[z1,z447,z31,z3,z4,z5]),(0,[z1,z8,z3,z728,z5,z6]),(0,[z1,z8,z3,z576,z5,z69])],[(0,[z1,z914,z3,z4,z5,z6]),(0,[z1,z8,z70,z4,z5,z200]),(1,[z1,z3,z4,z915,z5]),(0,[z119,z8,z3,z4,z5,z916]),(0,[z1,z8,z3,z4,z5,z917]),(0,[z1,z127,z3,z4,z68,z5])],[(0,[z1,z8,z3,z4,z5,z918]),(0,[z1,z3,z191,z5,z56,z6]),(0,[z1,z3,z4,z919,z5,z6]),(0,[z1,z920,z8,z4,z5,z6]),(0,[z1,z17,z3,z412,z4,z5]),(0,[z1,z8,z3,z4,z449,z109])],[(0,[z1,z18,z3,z21,z20,z5]),(0,[z1,z8,z3,z4,z5,z816]),(0,[z1,z921,z3,z4,z5,z6]),(0,[z1,z127,z28,z3,z4,z5])],[(0,[z1,z608,z8,z3,z191,z6]),(0,[z1,z17,z3,z4,z40,z109])],[],[(0,[z1,z8,z3,z4,z922,z6]),(0,[z1,z538,z2,z3,z4,z6]),(0,[z1,z8,z3,z4,z5,z923]),(0,[z1,z247,z3,z4,z76,z6])],[(0,[z1,z924,z3,z4,z5,z6]),(0,[z1,z504,z3,z4,z5,z200]),(0,[z1,z3,z4,z21,z5,z240]),(0,[z1,z8,z4,z5,z925,z6]),(0,[z1,z494,z10,z3,z4,z5]),(0,[z1,z127,z31,z3,z4,z5])],[(0,[z1,z17,z3,z4,z5,z325])],[(0,[z1,z8,z926,z4,z5,z6]),(0,[z1,z927,z3,z191,z5,z6]),(0,[z173,z3,z167,z20,z5,z6]),(0,[z1,z447,z3,z4,z21,z5])],[(0,[z1,z8,z928,z4,z5,z6]),(0,[z105,z765,z3,z4,z5,z6]),(0,[z1,z929,z3,z4,z5,z6]),(0,[z1,z8,z28,z630,z4,z5]),(0,[z1,z930,z3,z4,z5,z6])]],
   [[(0,[z1,z8,z44,z582,z5,z6])],[(0,[z1,z249,z187,z3,z4,z5]),(0,[z1,z931,z3,z4,z5,z6]),(0,[z1,z31,z4,z20,z5,z60]),(0,[z1,z90,z18,z4,z5,z6]),(0,[z1,z18,z3,z4,z5,z394]),(0,[z1,z8,z3,z4,z5,z932]),(0,[z1,z471,z3,z4,z5,z219])],[(0,[z1,z17,z3,z4,z192,z6]),(0,[z1,z8,z3,z4,z933,z6]),(0,[z22,z1,z3,z4,z21,z5]),(0,[z1,z3,z39,z20,z40,z6]),(0,[z1,z17,z395,z3,z4,z5])],[(0,[z1,z3,z4,z5,z934,z6]),(0,[z1,z147,z237,z4,z5,z6]),(0,[z1,z3,z4,z935,z5,z6])],[(0,[z1,z3,z4,z204,z59,z6]),(0,[z1,z30,z31,z8,z4,z94])],[(0,[z1,z936,z3,z4,z5,z6]),(0,[z231,z8,z32,z3,z4,z6]),(0,[z1,z3,z4,z726,z5,z6]),(0,[z1,z188,z3,z4,z5,z13])],[(0,[z1,z17,z677,z3,z4,z5]),(0,[z1,z17,z186,z3,z4,z5]),(0,[z1,z937,z3,z4,z5,z6]),(0,[z1,z938,z3,z4,z5,z6])],[(0,[z1,z305,z3,z4,z357,z6])],[(0,[z1,z939,z3,z4,z5,z6]),(0,[z1,z478,z3,z4,z21,z5]),(0,[z1,z8,z3,z4,z5,z394])],[(0,[z1,z940,z3,z4,z5,z6]),(0,[z1,z17,z3,z75,z5,z71]),(0,[z1,z3,z4,z5,z6,z941]),(0,[z1,z3,z4,z942,z5,z6])],[(0,[z1,z8,z3,z5,z943,z6]),(0,[z1,z944,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z945]),(0,[z1,z3,z20,z5,z326,z6]),(0,[z1,z57,z3,z4,z5,z155])],[(0,[z1,z8,z946,z3,z4,z5]),(0,[z1,z8,z947,z3,z4,z5]),(0,[z1,z31,z4,z5,z246,z60])],[(0,[z1,z8,z3,z4,z718,z6]),(0,[z1,z3,z4,z20,z131,z6])],[],[(0,[z1,z17,z3,z4,z5,z537])],[(1,[z1,z3,z4,z5,z816]),(0,[z1,z3,z4,z5,z6,z948])]],
   [[(0,[z232,z1,z3,z5,z56,z6]),(0,[z1,z206,z3,z4,z5,z56]),(0,[z1,z8,z949,z3,z4,z6]),(0,[z1,z950,z3,z4,z5,z6]),(0,[z1,z189,z3,z4,z21,z5]),(0,[z1,z951,z18,z3,z4,z5]),(0,[z1,z18,z4,z5,z172,z6]),(0,[z1,z3,z4,z952,z5,z6])],[(0,[z1,z3,z75,z4,z21,z5]),(0,[z1,z18,z3,z531,z5,z6]),(0,[z1,z17,z3,z4,z5,z667])],[(0,[z146,z1,z3,z4,z21,z5]),(0,[z1,z17,z3,z4,z5,z543])],[(0,[z1,z8,z3,z5,z953,z6]),(0,[z1,z11,z3,z4,z5,z95])],[(0,[z1,z618,z3,z20,z5,z6])],[(0,[z1,z8,z954,z4,z5,z6]),(0,[z1,z419,z44,z45,z5,z6])],[(0,[z1,z8,z3,z4,z955,z6]),(0,[z1,z3,z4,z5,z64,z314]),(0,[z1,z8,z3,z4,z192,z176]),(0,[z1,z17,z3,z4,z5,z200]),(0,[z1,z3,z4,z5,z956,z6]),(0,[z1,z55,z8,z3,z4,z667])],[(0,[z0,z77,z3,z4,z5,z6]),(0,[z1,z18,z3,z281,z5,z6]),(0,[z1,z8,z3,z4,z5,z957]),(0,[z1,z958,z3,z4,z5,z6]),(0,[z1,z959,z3,z4,z5,z6]),(0,[z1,z960,z3,z4,z5,z6]),(0,[z1,z18,z961,z3,z4,z6]),(0,[z1,z205,z4,z140,z56,z6]),(0,[z1,z419,z3,z4,z5,z420]),(0,[z1,z8,z4,z5,z172,z6])],[(0,[z1,z8,z3,z4,z5,z962]),(0,[z1,z8,z3,z4,z963,z5])],[(0,[z1,z964,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z965,z6]),(0,[z1,z3,z4,z966,z5,z6])],[(0,[z1,z967,z3,z4,z5,z6]),(0,[z215,z1,z3,z4,z21,z5])],[(0,[z1,z8,z3,z4,z968,z6]),(0,[z1,z8,z3,z4,z969,z6]),(0,[z1,z3,z4,z21,z5,z218])],[(0,[z1,z58,z3,z4,z295,z5]),(0,[z1,z17,z230,z3,z4,z5]),(0,[z1,z31,z8,z4,z131,z5])],[(0,[z1,z3,z4,z5,z95,z6]),(0,[z19,z1,z53,z5,z56,z6])],[(0,[z1,z8,z961,z3,z4,z6]),(0,[z1,z17,z3,z4,z5,z236]),(0,[z1,z17,z3,z4,z5,z219]),(0,[z1,z3,z4,z5,z970,z6]),(0,[z1,z8,z44,z45,z5,z420])],[(0,[z1,z183,z3,z191,z5,z6]),(0,[z1,z8,z3,z4,z971,z6]),(0,[z1,z484,z205,z3,z4,z6]),(0,[z1,z484,z3,z4,z5,z236])]],
   [[(0,[z1,z8,z3,z972,z5,z6]),(0,[z1,z3,z4,z5,z973,z6]),(0,[z1,z3,z75,z20,z5,z71])],[(0,[z1,z608,z8,z206,z3,z4]),(0,[z374,z1,z3,z4,z21,z5]),(0,[z1,z3,z4,z21,z5,z318]),(0,[z1,z58,z3,z214,z4,z6]),(0,[z1,z17,z3,z4,z123,z6]),(0,[z1,z17,z3,z75,z4,z33]),(0,[z19,z1,z8,z53,z5,z6]),(0,[z1,z8,z3,z4,z40,z210])],[(0,[z1,z8,z3,z974,z5,z6]),(0,[z1,z8,z3,z4,z915,z5]),(0,[z1,z975,z3,z4,z20,z6]),(0,[z1,z8,z3,z4,z5,z976])],[(0,[z1,z8,z3,z4,z5,z314]),(0,[z1,z977,z3,z4,z20,z5]),(0,[z1,z3,z4,z5,z978,z6]),(0,[z1,z8,z3,z5,z818,z6])],[(0,[z1,z17,z3,z4,z5,z634]),(0,[z1,z2,z631,z4,z5,z6]),(0,[z146,z18,z3,z134,z5,z6]),(0,[z1,z979,z3,z4,z5,z6]),(0,[z1,z980,z3,z4,z5,z6]),(0,[z1,z31,z8,z4,z131,z6])],[(0,[z1,z8,z70,z4,z192,z6]),(0,[z1,z3,z4,z20,z76,z6]),(0,[z1,z3,z4,z981,z5,z6])],[(0,[z215,z3,z4,z116,z5,z6]),(0,[z1,z17,z3,z4,z5,z816])],[(0,[z1,z8,z3,z4,z982,z6]),(0,[z1,z983,z3,z4,z5,z6]),(0,[z119,z409,z8,z3,z4,z5]),(0,[z1,z10,z3,z4,z21,z5]),(0,[z1,z3,z4,z20,z5,z984]),(0,[z1,z18,z3,z4,z5,z985]),(0,[z1,z8,z3,z790,z178,z6])],[(0,[z1,z737,z8,z3,z4,z6]),(0,[z986,z8,z3,z4,z5,z6])],[(0,[z1,z3,z4,z5,z64,z6]),(1,[z1,z17,z3,z4,z33]),(0,[z1,z30,z484,z3,z4,z6]),(0,[z1,z3,z4,z5,z987,z236]),(0,[z1,z3,z4,z988,z5,z6])],[(0,[z1,z3,z4,z21,z443,z5]),(0,[z1,z17,z3,z4,z689,z5]),(0,[z1,z8,z4,z5,z853,z6])],[(0,[z146,z8,z3,z134,z5,z6]),(0,[z1,z989,z3,z4,z5,z6]),(0,[z119,z17,z3,z4,z5,z26]),(0,[z1,z3,z4,z5,z6,z246]),(0,[z1,z447,z3,z75,z4,z5]),(0,[z1,z990,z3,z4,z5,z6]),(0,[z1,z991,z3,z4,z5,z6])],[(0,[z1,z91,z3,z4,z56,z6]),(0,[z1,z8,z3,z4,z5,z818])],[(0,[z1,z8,z3,z4,z5,z916]),(0,[z1,z3,z4,z20,z5,z117]),(0,[z1,z841,z3,z4,z5,z6]),(0,[z1,z992,z3,z4,z5,z6])],[(0,[z340,z105,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z993,z6]),(0,[z1,z3,z4,z5,z994,z6]),(0,[z1,z447,z3,z4,z5,z27]),(0,[z1,z8,z3,z4,z5,z985]),(0,[z19,z1,z283,z53,z5,z6]),(0,[z1,z30,z8,z4,z406,z6]),(0,[z1,z995,z8,z4,z5,z6])],[(0,[z1,z3,z4,z94,z56,z109]),(0,[z19,z1,z876,z3,z4,z5])]],
   [[(0,[z8,z52,z752,z4,z5,z6]),(0,[z1,z17,z11,z3,z4,z5]),(0,[z1,z17,z3,z4,z933,z6])],[(0,[z232,z1,z8,z44,z5,z6]),(0,[z1,z3,z4,z996,z5,z6]),(0,[z1,z3,z4,z997,z5,z6]),(0,[z1,z30,z8,z4,z5,z236]),(0,[z1,z31,z8,z3,z4,z131])],[(0,[z1,z3,z4,z20,z5,z998]),(0,[z1,z127,z3,z75,z4,z5])],[(0,[z1,z3,z4,z915,z273,z5]),(0,[z1,z999,z8,z4,z5,z6]),(0,[z1,z17,z3,z4,z5,z682]),(0,[z1,z3,z4,z5,z1000,z6])],[(0,[z1,z249,z8,z91,z3,z4]),(0,[z1,z1001,z3,z4,z5,z6]),(0,[z93,z1,z8,z3,z5,z69]),(0,[z1,z3,z4,z753,z20,z5]),(0,[z1,z447,z28,z3,z4,z5]),(0,[z1,z18,z3,z598,z5,z6]),(0,[z1,z3,z4,z5,z56,z420]),(0,[z1,z528,z28,z3,z4,z5]),(0,[z1,z3,z4,z5,z1002,z6])],[(0,[z1,z3,z4,z1003,z5,z6]),(0,[z100,z1,z3,z5,z69,z56]),(0,[z1,z1004,z3,z4,z5,z6])],[(0,[z1,z1005,z3,z4,z5,z6]),(0,[z1,z1006,z3,z4,z5,z6]),(0,[z1,z17,z3,z4,z5,z619]),(0,[z1,z17,z3,z4,z5,z394]),(0,[z1,z8,z3,z4,z1007,z6]),(0,[z1,z8,z3,z4,z1008,z6])],[(0,[z1,z8,z3,z4,z1009,z6]),(0,[z1,z8,z3,z4,z1010,z6])],[(0,[z1,z1011,z3,z4,z5,z6])],[(0,[z146,z8,z70,z134,z5,z6]),(0,[z119,z18,z3,z4,z5,z26]),(0,[z157,z1,z3,z4,z21,z5])],[],[(0,[z1,z30,z3,z4,z21,z5])],[(0,[z1,z3,z4,z5,z13,z6]),(0,[z1,z30,z484,z4,z14,z6]),(0,[z1,z3,z4,z5,z1012,z6])],[(0,[z1,z1013,z3,z4,z5,z6]),(0,[z1,z189,z264,z3,z178,z6]),(0,[z1,z1014,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z1015]),(0,[z1,z494,z3,z4,z20,z5]),(0,[z1,z3,z4,z21,z53,z5]),(0,[z100,z1,z3,z4,z282,z5])],[(0,[z0,z135,z3,z4,z5,z6]),(0,[z1,z17,z249,z3,z4,z5]),(0,[z146,z504,z3,z134,z5,z6]),(0,[z1,z3,z4,z20,z33,z6]),(0,[z367,z1,z17,z3,z4,z5]),(0,[z1,z1016,z3,z4,z5,z6])]],
   [[(0,[z119,z8,z3,z4,z5,z26]),(0,[z1,z1017,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z1018]),(0,[z1,z1019,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z295,z5]),(0,[z1,z8,z3,z4,z266,z109]),(0,[z1,z1020,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z1021,z6]),(0,[z1,z422,z3,z4,z20,z6]),(0,[z8,z3,z4,z894,z5,z6]),(0,[z1,z4,z5,z172,z56,z6]),(0,[z1,z3,z4,z1022,z5,z6])],[(0,[z1,z346,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z155,z394])],[(0,[z1,z8,z3,z61,z40,z6])],[(0,[z1,z8,z3,z646,z40,z6]),(0,[z1,z17,z4,z5,z172,z6])],[(0,[z1,z1023,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z1024,z6]),(0,[z1,z1025,z3,z4,z5,z6])],[(0,[z1,z1026,z3,z4,z5,z6]),(0,[z1,z538,z8,z3,z4,z6]),(0,[z1,z3,z4,z21,z94,z5]),(0,[z1,z55,z8,z3,z4,z689])],[(0,[z1,z8,z452,z422,z3,z4]),(0,[z1,z1027,z3,z4,z20,z5]),(0,[z1,z17,z31,z383,z4,z5]),(0,[z1,z31,z243,z4,z5,z60])],[(0,[z1,z3,z4,z12,z5,z420])],[(0,[z1,z8,z3,z4,z5,z1028]),(0,[z1,z187,z206,z3,z4,z5])],[(0,[z323,z8,z52,z4,z5,z6]),(0,[z1,z3,z4,z1029,z5,z6]),(0,[z1,z590,z3,z20,z5,z6]),(0,[z1,z18,z452,z3,z4,z5]),(0,[z1,z1030,z3,z4,z5,z6])],[(0,[z1,z3,z4,z59,z351,z6])],[(0,[z1,z10,z174,z4,z5,z6]),(0,[z78,z52,z4,z5,z56,z6]),(0,[z124,z1,z3,z4,z21,z5]),(0,[z1,z8,z3,z4,z1031,z6])],[(0,[z1,z3,z4,z83,z21,z5]),(0,[z1,z3,z4,z5,z1032,z6]),(0,[z1,z3,z4,z66,z56,z6]),(0,[z1,z1033,z3,z4,z5,z6]),(0,[z1,z1034,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z741,z94])],[(0,[z132,z1,z3,z4,z295,z5]),(0,[z1,z18,z3,z162,z5,z6])]],
   [[(0,[z146,z8,z3,z908,z5,z6]),(1,[z1,z854,z4,z5,z6]),(0,[z1,z538,z3,z4,z56,z6]),(0,[z1,z17,z3,z4,z5,z674]),(0,[z1,z17,z3,z4,z68,z357])],[(0,[z1,z17,z3,z4,z5,z314]),(0,[z100,z1,z17,z3,z5,z69])],[(0,[z1,z3,z4,z5,z1035,z6]),(0,[z1,z8,z452,z3,z4,z5]),(0,[z1,z17,z3,z152,z75,z5])],[(0,[z132,z1,z3,z4,z21,z5]),(0,[z1,z57,z3,z4,z21,z5])],[(0,[z1,z2,z4,z5,z6,z85]),(0,[z1,z17,z90,z4,z5,z6]),(0,[z1,z1036,z3,z4,z5,z6]),(0,[z1,z792,z3,z4,z5,z210]),(0,[z1,z8,z3,z4,z442,z109])],[(0,[z1,z3,z4,z1037,z5,z6]),(0,[z1,z1038,z3,z4,z5,z6]),(0,[z1,z205,z4,z20,z140,z6]),(0,[z1,z419,z3,z4,z5,z117])],[(0,[z1,z3,z4,z1039,z5,z6]),(0,[z231,z3,z4,z20,z49,z6]),(0,[z1,z18,z3,z4,z66,z6])],[(0,[z62,z8,z191,z63,z5,z6]),(0,[z1,z1040,z3,z4,z5,z6])],[(0,[z146,z3,z134,z20,z5,z6]),(0,[z124,z284,z3,z4,z240,z6]),(0,[z1,z8,z3,z4,z5,z1041]),(0,[z1,z3,z4,z5,z1042,z219]),(0,[z1,z247,z3,z4,z33,z6])],[(0,[z1,z8,z3,z4,z1043,z6]),(0,[z146,z17,z3,z134,z5,z6]),(0,[z1,z3,z4,z443,z76,z6])],[(0,[z1,z1044,z3,z4,z5,z6]),(0,[z1,z17,z4,z5,z172,z109]),(0,[z1,z1045,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1046])],[(0,[z1,z350,z3,z20,z5,z6]),(0,[z1,z3,z726,z20,z5,z6]),(0,[z1,z388,z3,z4,z5,z6]),(0,[z1,z3,z4,z1047,z5,z6])],[(0,[z1,z1048,z249,z3,z4,z5]),(0,[z1,z3,z4,z5,z1049,z6]),(0,[z1,z17,z3,z202,z4,z5]),(0,[z1,z8,z44,z45,z5,z117])],[(0,[z1,z17,z3,z4,z5,z65]),(0,[z1,z685,z3,z4,z5,z56]),(0,[z1,z8,z3,z4,z66,z6])],[(0,[z1,z1050,z8,z3,z4,z6]),(0,[z1,z199,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z1051]),(0,[z1,z8,z3,z4,z750,z6]),(0,[z1,z8,z3,z4,z1052,z6])],[(0,[z1,z18,z3,z4,z5,z314]),(0,[z1,z3,z4,z20,z271,z6]),(0,[z1,z8,z3,z5,z1053,z6]),(0,[z1,z8,z3,z4,z790,z6]),(0,[z1,z3,z4,z5,z1054,z6])]],
   [[],[(0,[z1,z31,z8,z4,z5,z101]),(0,[z1,z28,z324,z4,z5,z218])],[],[(0,[z1,z8,z91,z3,z4,z6]),(0,[z1,z8,z1055,z3,z4,z5]),(0,[z1,z17,z3,z4,z5,z35]),(0,[z124,z8,z3,z4,z718,z6]),(0,[z1,z3,z4,z5,z1056,z6]),(0,[z1,z58,z3,z4,z21,z5]),(0,[z1,z8,z1057,z3,z4,z5]),(0,[z1,z8,z3,z4,z741,z5])],[(0,[z1,z147,z3,z4,z192,z6]),(0,[z1,z1058,z3,z4,z5,z6])],[(0,[z1,z484,z3,z4,z5,z6]),(0,[z1,z3,z75,z5,z56,z71])],[(0,[z1,z538,z10,z81,z4,z6]),(0,[z1,z3,z4,z20,z5,z890]),(0,[z1,z8,z3,z4,z5,z1059])],[(0,[z1,z468,z3,z4,z5,z56]),(0,[z1,z8,z1060,z4,z5,z6]),(0,[z1,z1061,z3,z4,z5,z6])],[(0,[z1,z57,z3,z4,z5,z64]),(0,[z151,z135,z3,z4,z5,z6]),(0,[z1,z8,z1062,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z1063]),(0,[z1,z189,z8,z3,z790,z6])],[(0,[z1,z1064,z3,z191,z5,z6]),(0,[z1,z8,z3,z4,z5,z1065]),(0,[z1,z17,z90,z4,z5,z109]),(1,[z1,z3,z4,z775,z5])],[(0,[z100,z1,z18,z3,z5,z69])],[(0,[z1,z8,z206,z3,z191,z5]),(0,[z1,z8,z44,z413,z5,z6]),(0,[z157,z18,z3,z4,z5,z65]),(0,[z1,z881,z3,z4,z5,z6]),(0,[z1,z1066,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z741,z6])],[(0,[z1,z3,z4,z20,z310,z6]),(0,[z1,z18,z205,z4,z140,z6]),(0,[z1,z17,z324,z3,z4,z5])],[(0,[z146,z8,z3,z134,z5,z176]),(0,[z1,z1067,z3,z4,z5,z6]),(0,[z1,z18,z3,z39,z40,z6]),(0,[z1,z8,z3,z603,z178,z6])],[(0,[z1,z147,z3,z4,z271,z6]),(0,[z1,z189,z17,z3,z178,z6]),(0,[z1,z28,z4,z5,z218,z56])],[(0,[z1,z8,z3,z4,z5,z144]),(0,[z1,z30,z8,z4,z236,z6])]],
   [[(0,[z132,z3,z4,z182,z5,z6]),(0,[z157,z8,z3,z4,z5,z916]),(0,[z1,z17,z31,z112,z4,z5]),(0,[z1,z485,z17,z3,z4,z5])],[(0,[z1,z18,z3,z4,z5,z176]),(0,[z1,z494,z3,z4,z5,z56]),(0,[z1,z8,z3,z4,z1068,z6]),(0,[z1,z3,z4,z5,z1069,z117])],[(0,[z1,z18,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z1070,z6]),(0,[z1,z1071,z3,z4,z5,z6]),(0,[z157,z8,z3,z4,z5,z65]),(0,[z1,z18,z3,z20,z5,z6]),(0,[z19,z1,z345,z53,z5,z6]),(0,[z1,z1072,z3,z4,z5,z6]),(0,[z1,z1073,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z1074]),(0,[z1,z8,z3,z4,z5,z1075]),(0,[z1,z366,z3,z4,z6,z458]),(0,[z1,z686,z3,z4,z54,z6]),(0,[z1,z8,z205,z4,z140,z6]),(0,[z1,z8,z1076,z3,z4,z5])],[(0,[z1,z249,z8,z3,z4,z5]),(0,[z1,z1077,z8,z3,z4,z6]),(0,[z1,z1078,z3,z4,z5,z6]),(0,[z1,z3,z4,z20,z123,z6]),(0,[z1,z205,z3,z4,z21,z5]),(0,[z1,z623,z3,z20,z5,z6]),(0,[z1,z8,z3,z39,z40,z6])],[(0,[z1,z8,z3,z4,z5,z1079]),(1,[z1,z3,z4,z750,z6]),(0,[z1,z247,z3,z75,z5,z71]),(0,[z1,z180,z3,z4,z94,z109])],[(0,[z1,z8,z1080,z3,z4,z6])],[(0,[z1,z1081,z8,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z176]),(0,[z1,z147,z3,z4,z5,z200]),(0,[z1,z8,z3,z4,z5,z1082]),(0,[z1,z30,z18,z4,z14,z6]),(0,[z1,z9,z617,z3,z4,z6]),(0,[z1,z3,z4,z1083,z5,z6])],[(0,[z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z977,z3,z4,z5]),(0,[z1,z8,z3,z4,z1084,z6]),(0,[z1,z17,z3,z4,z5,z109]),(0,[z1,z55,z3,z4,z68,z56]),(0,[z1,z1085,z3,z4,z5,z6])],[(0,[z1,z3,z4,z5,z27,z6])],[(0,[z8,z3,z752,z4,z5,z6]),(0,[z1,z1086,z8,z3,z4,z6]),(0,[z1,z57,z3,z4,z5,z56])],[(1,[z765,z3,z4,z5,z6]),(0,[z1,z1087,z3,z4,z5,z6]),(0,[z1,z3,z1088,z4,z21,z5]),(0,[z1,z3,z4,z21,z68,z5]),(0,[z1,z18,z3,z4,z5,z1089]),(0,[z1,z1090,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z1091]),(0,[z1,z1092,z3,z4,z5,z6]),(0,[z1,z10,z81,z4,z5,z6]),(0,[z1,z854,z10,z4,z5,z6]),(0,[z1,z452,z324,z3,z4,z5]),(0,[z1,z1093,z8,z3,z4,z5])],[],[]],
   [[(0,[z232,z1,z17,z3,z5,z6]),(0,[z1,z18,z70,z4,z5,z6]),(0,[z1,z17,z452,z3,z4,z5]),(0,[z1,z3,z4,z21,z20,z5]),(0,[z3,z4,z20,z5,z6,z1094]),(0,[z1,z3,z20,z5,z467,z6]),(0,[z554,z103,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z741,z109])],[(0,[z1,z1048,z3,z4,z5,z6]),(0,[z1,z608,z3,z4,z20,z6]),(0,[z1,z17,z3,z438,z4,z5])],[(0,[z62,z8,z752,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z1089]),(0,[z1,z57,z3,z4,z5,z27]),(0,[z1,z31,z8,z4,z131,z60])],[(0,[z1,z3,z4,z1095,z5,z6])],[(0,[z1,z8,z3,z4,z5,z1096]),(0,[z1,z538,z8,z452,z3,z4]),(0,[z1,z3,z20,z5,z480,z6]),(0,[z1,z447,z3,z4,z5,z23])],[(0,[z1,z8,z70,z4,z5,z176]),(0,[z1,z8,z3,z4,z5,z1097]),(0,[z1,z1098,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z1099,z6]),(0,[z1,z8,z70,z4,z5,z6]),(0,[z1,z3,z316,z20,z5,z6]),(0,[z1,z189,z18,z3,z178,z6]),(0,[z1,z17,z3,z4,z5,z701]),(0,[z1,z686,z3,z4,z277,z6]),(0,[z1,z3,z4,z12,z5,z117])],[(0,[z1,z2,z3,z4,z21,z5]),(0,[z1,z120,z3,z4,z21,z5]),(0,[z1,z17,z3,z4,z5,z368]),(0,[z1,z3,z4,z5,z236,z56])],[(0,[z1,z8,z1100,z4,z5,z6]),(0,[z1,z31,z8,z383,z4,z5]),(0,[z1,z31,z4,z5,z56,z60])],[(0,[z1,z471,z3,z4,z5,z6]),(0,[z1,z3,z4,z1101,z5,z6]),(0,[z1,z8,z3,z4,z33,z71]),(0,[z1,z3,z4,z1102,z5,z6])],[(0,[z1,z17,z3,z4,z66,z6])],[(0,[z1,z8,z3,z4,z5,z1103]),(0,[z1,z504,z3,z4,z5,z176])],[(0,[z1,z504,z3,z4,z5,z6])],[(0,[z1,z1104,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z1105,z5]),(0,[z1,z8,z3,z4,z1106,z6]),(0,[z1,z1107,z3,z4,z5,z6])]],
   [[(0,[z1,z1108,z3,z4,z5,z6]),(0,[z1109,z8,z3,z4,z5,z6])],[(0,[z1,z1110,z8,z4,z5,z6]),(0,[z1,z17,z91,z3,z4,z6]),(0,[z279,z1,z17,z3,z4,z5]),(0,[z1,z1111,z3,z4,z5,z6]),(0,[z1,z1112,z3,z4,z5,z6]),(0,[z1,z18,z3,z121,z5,z6]),(0,[z1,z9,z3,z4,z54,z6])],[],[(0,[z374,z77,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z56,z319]),(0,[z1,z120,z3,z726,z5,z6]),(0,[z1,z8,z4,z5,z1113,z6])],[(0,[z1,z3,z4,z21,z1114,z5]),(0,[z1,z419,z3,z4,z310,z6]),(0,[z1,z1115,z188,z3,z4,z5])],[(0,[z1,z8,z237,z4,z271,z6]),(0,[z1,z1116,z8,z4,z5,z6]),(0,[z1,z8,z3,z4,z775,z5])],[(0,[z1,z74,z28,z3,z4,z5]),(0,[z1,z9,z3,z4,z565,z6]),(0,[z1,z30,z8,z4,z633,z6])],[(0,[z1,z3,z4,z5,z1117,z6]),(0,[z1,z3,z4,z1118,z5,z6]),(0,[z1,z3,z4,z123,z56,z6]),(0,[z1,z1119,z3,z4,z5,z6]),(0,[z1,z3,z75,z443,z5,z71])],[(0,[z1,z3,z4,z20,z192,z6]),(0,[z1,z3,z4,z21,z140,z5])],[(0,[z1,z8,z1120,z3,z4,z6]),(0,[z232,z1,z18,z3,z5,z6]),(0,[z1,z1121,z3,z4,z5,z6]),(0,[z1,z3,z4,z21,z492,z5]),(1,[z1,z90,z8,z4,z94]),(0,[z1,z8,z3,z4,z68,z741])],[(0,[z1,z1122,z3,z4,z5,z6]),(0,[z1,z3,z4,z21,z5,z71])],[(0,[z1,z504,z70,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z1123]),(0,[z1,z8,z3,z1124,z5,z6]),(0,[z1,z8,z44,z45,z310,z6])],[(0,[z1,z1125,z8,z3,z4,z5]),(0,[z1,z1126,z3,z4,z5,z6]),(0,[z1,z3,z4,z1127,z5,z6])],[(0,[z0,z561,z3,z4,z5,z6]),(0,[z1,z17,z3,z4,z5,z144]),(0,[z146,z3,z134,z5,z56,z6]),(0,[z1,z8,z3,z4,z310,z420]),(0,[z1,z30,z4,z13,z14,z6]),(0,[z1,z1128,z3,z4,z5,z6]),(0,[z1,z1129,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z1130,z6]),(0,[z1,z3,z4,z1131,z5,z6]),(0,[z1,z8,z4,z5,z856,z6]),(0,[z1,z3,z4,z5,z1042,z6]),(0,[z1,z3,z39,z4,z775,z5])],[(0,[z1,z18,z91,z3,z4,z6]),(0,[z1,z17,z3,z4,z5,z82]),(0,[z1,z3,z4,z1132,z5,z6]),(0,[z1,z8,z3,z4,z5,z1133]),(0,[z1,z8,z3,z4,z5,z723])]],
   [[(1,[z8,z752,z4,z5,z6]),(0,[z1,z1134,z3,z4,z5,z6]),(0,[z1,z3,z4,z1135,z5,z6]),(0,[z157,z17,z3,z4,z5,z65]),(0,[z1,z18,z3,z329,z5,z6]),(0,[z1,z3,z4,z21,z1136,z5])],[(0,[z1,z8,z3,z4,z1137,z6]),(0,[z1,z17,z205,z4,z140,z6])],[(0,[z132,z3,z4,z116,z5,z6]),(0,[z1,z3,z4,z5,z6,z1138]),(0,[z78,z8,z752,z4,z5,z6]),(0,[z1,z3,z4,z922,z20,z6]),(0,[z1,z366,z3,z4,z54,z6]),(0,[z1,z399,z356,z4,z5,z6]),(0,[z1,z18,z3,z4,z5,z1059]),(0,[z1,z3,z208,z5,z209,z6]),(0,[z1,z30,z17,z4,z14,z6]),(0,[z1,z17,z3,z39,z40,z6]),(0,[z1,z1139,z3,z4,z5,z6]),(0,[z1,z189,z8,z3,z178,z219])],[(0,[z1,z8,z44,z45,z123,z6])],[],[(0,[z1,z1140,z3,z4,z5,z6]),(0,[z1,z1141,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z1142]),(0,[z1,z17,z3,z4,z5,z26]),(0,[z1,z28,z3,z4,z282,z5]),(0,[z1,z8,z3,z4,z123,z420]),(0,[z1,z90,z8,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z1143]),(0,[z1,z17,z3,z4,z5,z176])],[(0,[z1,z17,z3,z4,z5,z6]),(0,[z1,z260,z3,z4,z21,z5]),(0,[z1,z17,z3,z4,z290,z5])],[(0,[z1,z3,z4,z5,z1144,z6]),(0,[z1,z1145,z3,z4,z5,z6])],[(0,[z1,z3,z563,z20,z5,z6]),(0,[z1,z17,z3,z4,z5,z280])],[(0,[z1,z127,z3,z75,z5,z71])],[(0,[z1,z18,z3,z4,z5,z144]),(0,[z62,z8,z63,z4,z5,z6]),(0,[z1,z183,z206,z3,z4,z5]),(0,[z1,z17,z3,z4,z5,z128]),(0,[z1,z8,z3,z4,z5,z1146]),(0,[z1,z3,z4,z21,z5,z221]),(0,[z1,z17,z589,z3,z4,z5])],[(0,[z1,z1147,z3,z4,z5,z6]),(0,[z1,z3,z4,z20,z5,z200]),(0,[z8,z3,z4,z908,z5,z6]),(1,[z1,z17,z90,z4,z5]),(0,[z1,z17,z110,z3,z4,z5]),(0,[z1,z17,z344,z3,z4,z5]),(0,[z1,z3,z4,z5,z1148,z6])],[(0,[z1,z17,z3,z4,z277,z5])],[(0,[z1,z494,z18,z3,z4,z5]),(0,[z1,z11,z3,z4,z20,z5])],[(0,[z1,z28,z4,z20,z5,z218]),(0,[z100,z1,z17,z3,z75,z5])]],
   [[(0,[z1,z8,z3,z4,z5,z1149]),(0,[z1,z9,z238,z3,z4,z6]),(0,[z1,z3,z4,z20,z5,z904]),(0,[z1,z18,z3,z282,z5,z6]),(0,[z1,z3,z412,z5,z209,z6]),(0,[z1,z30,z8,z436,z4,z6])],[],[(0,[z1,z3,z4,z5,z1150,z6]),(0,[z1,z3,z4,z5,z987,z6]),(0,[z1,z1151,z3,z4,z5,z6])],[(0,[z17,z3,z4,z5,z65,z26]),(0,[z1,z3,z4,z21,z5,z56]),(0,[z1,z8,z205,z4,z239,z6])],[(0,[z1,z3,z4,z5,z1152,z6]),(0,[z1,z3,z4,z20,z5,z236]),(0,[z1,z3,z4,z20,z5,z219]),(0,[z1,z3,z4,z1153,z21,z5]),(0,[z1,z951,z8,z3,z4,z5]),(0,[z1,z3,z4,z5,z155,z6]),(0,[z1,z1154,z3,z4,z5,z6])],[(0,[z1,z3,z4,z5,z6,z1155]),(0,[z1,z17,z70,z4,z5,z6]),(0,[z1,z3,z4,z1156,z5,z6]),(0,[z1,z3,z4,z21,z5,z69]),(0,[z1,z189,z471,z3,z178,z6]),(0,[z1,z264,z3,z4,z5,z219])],[(0,[z1,z345,z3,z4,z5,z6]),(0,[z19,z1,z20,z53,z5,z6]),(0,[z1,z31,z243,z3,z4,z5]),(0,[z1,z346,z28,z4,z5,z218]),(0,[z1,z3,z4,z443,z33,z6])],[(0,[z1,z3,z4,z21,z5,z178])],[(0,[z1,z17,z3,z4,z5,z118]),(0,[z1,z10,z452,z81,z4,z5])],[(0,[z62,z608,z8,z63,z4,z6]),(0,[z1,z3,z4,z5,z6,z1157])],[(0,[z1,z17,z3,z4,z5,z495]),(0,[z1,z17,z8,z3,z4,z33]),(0,[z1,z8,z3,z4,z587,z109])],[(0,[z146,z147,z3,z134,z5,z6]),(0,[z1,z44,z3,z4,z21,z5]),(0,[z1,z8,z3,z4,z1158,z5]),(0,[z1,z3,z75,z5,z257,z71])],[(0,[z1,z187,z3,z4,z5,z6]),(0,[z1,z17,z3,z4,z96,z5]),(0,[z1,z8,z4,z140,z853,z6])],[(0,[z232,z1,z8,z206,z3,z5]),(0,[z1,z17,z3,z4,z5,z639])],[(0,[z1,z515,z3,z4,z224,z6]),(0,[z1,z3,z4,z5,z783,z6]),(0,[z1,z3,z4,z5,z1159,z6])],[(0,[z1,z1160,z3,z4,z5,z6]),(0,[z1,z3,z4,z20,z5,z923]),(0,[z1,z9,z3,z4,z750,z6]),(0,[z100,z1,z3,z5,z95,z69])]],
   [[(0,[z1,z17,z308,z3,z4,z5]),(0,[z1,z3,z4,z5,z1161,z6]),(0,[z1,z8,z3,z4,z1162,z6]),(0,[z157,z8,z589,z3,z4,z5]),(0,[z1,z3,z39,z282,z5,z6]),(0,[z1,z17,z3,z651,z4,z5])],[(0,[z1,z8,z3,z4,z1163,z6]),(0,[z119,z3,z4,z20,z5,z26]),(0,[z1,z30,z17,z31,z4,z5]),(0,[z1,z243,z3,z4,z66,z6]),(0,[z1,z1164,z3,z4,z5,z6])],[],[(0,[z1,z999,z4,z20,z5,z6]),(0,[z1,z30,z8,z3,z4,z236]),(0,[z1,z1165,z3,z4,z5,z6])],[(0,[z1,z249,z183,z3,z4,z5]),(0,[z1,z70,z4,z20,z5,z6]),(0,[z1,z1166,z3,z4,z21,z5]),(0,[z1,z3,z4,z59,z539,z6]),(0,[z1,z8,z4,z94,z172,z109])],[(0,[z1,z18,z1167,z3,z4,z5]),(0,[z1,z3,z4,z5,z69,z27]),(0,[z1,z17,z90,z8,z4,z5])],[(0,[z231,z3,z4,z49,z56,z6]),(0,[z1,z1168,z3,z4,z5,z6]),(0,[z1,z1169,z8,z3,z4,z5]),(0,[z1,z3,z4,z12,z310,z6]),(0,[z1,z3,z4,z1170,z5,z6])],[(0,[z1,z3,z4,z5,z1171,z6]),(0,[z1,z1172,z3,z4,z5,z6])],[(0,[z132,z3,z4,z5,z302,z6]),(0,[z416,z1,z17,z3,z4,z5]),(0,[z1,z1173,z3,z4,z5,z6])],[(0,[z1,z17,z3,z1124,z5,z6]),(0,[z1,z8,z3,z4,z94,z682])],[(0,[z232,z1,z187,z3,z5,z6])],[(0,[z1,z3,z167,z4,z21,z5]),(0,[z1,z3,z4,z5,z965,z420])],[(0,[z1,z3,z4,z20,z5,z394]),(0,[z1,z8,z1167,z3,z4,z5])],[(0,[z1,z1174,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z1175,z6]),(0,[z1,z31,z18,z4,z5,z60]),(0,[z1,z1176,z3,z4,z5,z6])],[(0,[z1,z8,z237,z4,z192,z6]),(0,[z1,z3,z4,z21,z21,z5]),(0,[z1,z616,z3,z4,z301,z6]),(0,[z100,z1,z447,z3,z4,z5])],[(0,[z1,z8,z3,z4,z1177,z6])]],
   [[(0,[z1,z3,z642,z20,z5,z6]),(0,[z1,z9,z3,z4,z5,z144]),(0,[z232,z1,z1122,z3,z5,z6]),(0,[z1,z8,z422,z3,z4,z6]),(0,[z1,z17,z3,z4,z5,z393])],[(0,[z1,z8,z3,z4,z5,z770]),(0,[z1,z8,z1178,z4,z5,z6]),(0,[z637,z8,z3,z4,z49,z6])],[],[(0,[z1,z18,z3,z382,z5,z6]),(0,[z1,z3,z4,z5,z783,z109])],[(0,[z0,z765,z3,z4,z5,z6]),(0,[z1,z1179,z3,z4,z5,z6]),(0,[z1,z1180,z3,z4,z5,z6]),(0,[z1,z3,z282,z5,z69,z6]),(0,[z8,z3,z4,z5,z6,z1181])],[(0,[z1,z1182,z3,z4,z5,z6]),(0,[z1,z1183,z3,z4,z5,z6]),(0,[z1,z8,z205,z4,z853,z6])],[(0,[z1,z8,z3,z4,z1184,z6]),(0,[z1,z1185,z8,z3,z4,z6]),(0,[z1,z72,z854,z4,z5,z6]),(0,[z1,z3,z4,z21,z116,z5])],[(0,[z1,z1186,z3,z4,z5,z6]),(0,[z1,z1187,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z1188]),(0,[z1,z3,z4,z21,z1189,z5]),(0,[z1,z8,z4,z5,z218,z543]),(0,[z1,z1190,z3,z4,z5,z6])],[(0,[z1,z608,z17,z3,z4,z6]),(0,[z1,z18,z3,z152,z5,z6]),(0,[z1,z1191,z17,z3,z4,z6]),(0,[z89,z1,z17,z3,z4,z5])],[(0,[z62,z17,z63,z4,z5,z6]),(0,[z1,z8,z3,z4,z1192,z6]),(0,[z1,z501,z330,z4,z5,z6])],[(0,[z1,z854,z3,z4,z5,z6])],[(0,[z1,z8,z3,z75,z282,z5]),(0,[z100,z1,z8,z3,z598,z5])],[(0,[z1,z1193,z3,z4,z5,z6])],[(0,[z1,z8,z1194,z3,z4,z6]),(0,[z8,z3,z908,z134,z5,z6]),(0,[z1,z243,z3,z4,z5,z6]),(0,[z1,z18,z3,z4,z5,z210]),(0,[z1,z3,z75,z4,z282,z5]),(0,[z1,z8,z4,z131,z218,z6])],[(0,[z1,z3,z4,z273,z5,z6]),(0,[z1,z1195,z3,z4,z5,z6]),(0,[z1,z17,z90,z3,z4,z5]),(0,[z1,z3,z4,z5,z1196,z6])],[(0,[z1,z8,z3,z4,z1197,z6]),(0,[z1,z3,z4,z5,z1198,z6]),(0,[z1,z230,z3,z4,z5,z6]),(0,[z1,z419,z3,z4,z123,z6])]],
   [[],[(0,[z1,z8,z3,z4,z5,z1199]),(0,[z1,z3,z4,z5,z1200,z6]),(0,[z1,z1201,z8,z4,z5,z6]),(0,[z1,z8,z1202,z3,z4,z6])],[(0,[z1,z8,z237,z4,z5,z200])],[(0,[z1,z136,z4,z5,z158,z6]),(0,[z1,z8,z3,z4,z123,z117]),(0,[z1,z3,z4,z5,z6,z1203]),(0,[z1,z3,z39,z255,z40,z6])],[(0,[z1,z77,z3,z4,z5,z144]),(0,[z93,z1,z17,z3,z4,z5]),(0,[z1,z8,z3,z4,z797,z6]),(0,[z1,z8,z3,z4,z68,z557]),(0,[z1,z8,z3,z4,z5,z210])],[(0,[z1,z18,z28,z4,z5,z218]),(0,[z1,z3,z4,z5,z1204,z6])],[(0,[z1,z3,z4,z5,z6,z1205]),(0,[z1,z3,z4,z915,z5,z240]),(0,[z1,z17,z519,z3,z4,z5]),(0,[z1,z17,z3,z4,z5,z453]),(0,[z1,z3,z4,z1206,z5,z6])],[(0,[z1,z1207,z8,z3,z4,z5]),(0,[z1,z3,z4,z20,z5,z314]),(0,[z62,z18,z63,z4,z5,z6])],[(0,[z62,z8,z206,z63,z4,z5]),(0,[z1,z31,z8,z4,z5,z406]),(0,[z1,z1208,z3,z4,z5,z6])],[(0,[z1,z187,z91,z3,z4,z6]),(0,[z1,z8,z3,z202,z5,z71]),(0,[z1,z1209,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z98,z6]),(0,[z1,z30,z8,z552,z4,z6]),(0,[z1,z3,z4,z310,z56,z6])],[(0,[z1,z1210,z3,z4,z5,z6]),(0,[z1,z4,z711,z20,z5,z6]),(0,[z1,z17,z3,z4,z5,z460]),(0,[z1,z1211,z3,z4,z5,z6])],[(0,[z659,z3,z4,z5,z150,z6]),(0,[z1,z8,z3,z4,z69,z33])],[(0,[z62,z1,z3,z4,z21,z5]),(0,[z1,z206,z1212,z3,z4,z5]),(0,[z1,z8,z28,z4,z5,z218])],[(0,[z1,z17,z31,z4,z5,z60]),(0,[z1,z3,z4,z56,z1099,z6])],[(0,[z19,z1,z8,z237,z5,z6]),(0,[z1,z1213,z3,z4,z5,z6]),(0,[z17,z103,z3,z4,z5,z65]),(0,[z1,z3,z4,z282,z5,z65])],[(0,[z1,z8,z3,z4,z5,z1214]),(0,[z1,z8,z3,z5,z818,z71]),(0,[z1,z90,z4,z5,z155,z6])]],
   [[(0,[z1,z8,z3,z4,z5,z1215]),(0,[z815,z8,z3,z4,z5,z6])],[(0,[z1,z608,z18,z3,z4,z6]),(0,[z1,z3,z4,z1216,z5,z6]),(0,[z1,z3,z4,z5,z56,z200]),(0,[z1,z538,z10,z3,z4,z6]),(0,[z1,z3,z4,z5,z1217,z6])],[(1,[z1,z3,z75,z282,z5]),(0,[z1,z3,z4,z5,z1218,z6])],[(0,[z1,z3,z4,z282,z5,z26])],[(0,[z1,z8,z3,z4,z1219,z6]),(0,[z1,z1220,z8,z3,z4,z6]),(0,[z1221,z8,z3,z4,z5,z6]),(0,[z1,z1222,z3,z4,z5,z236])],[(0,[z1,z8,z1223,z4,z5,z6]),(0,[z1,z8,z3,z4,z1224,z6]),(0,[z1,z842,z3,z4,z20,z6]),(0,[z1,z3,z4,z282,z5,z6]),(0,[z1,z471,z3,z4,z5,z210])],[(0,[z1,z3,z4,z1225,z5,z6])],[(0,[z1,z1226,z3,z4,z5,z6]),(0,[z1,z447,z3,z4,z5,z65]),(0,[z1,z3,z4,z21,z245,z5]),(0,[z1,z18,z3,z4,z1158,z5])],[(0,[z124,z18,z3,z4,z240,z6]),(0,[z1,z3,z4,z5,z56,z418])],[(0,[z1,z806,z206,z3,z4,z5]),(0,[z1,z3,z4,z5,z1227,z6]),(0,[z1,z3,z4,z5,z1228,z6]),(0,[z1,z3,z4,z5,z56,z219]),(0,[z1,z55,z388,z3,z4,z68])],[(0,[z1,z3,z4,z20,z5,z6]),(0,[z1,z893,z8,z3,z4,z5]),(0,[z232,z1,z8,z3,z5,z6]),(0,[z1,z17,z3,z4,z706,z5]),(0,[z1,z8,z3,z4,z793,z6])],[(0,[z1,z3,z4,z915,z5,z6]),(0,[z1,z264,z3,z4,z5,z6])],[(0,[z1,z927,z3,z4,z5,z6]),(0,[z1,z11,z3,z4,z21,z5]),(0,[z1229,z8,z3,z4,z5,z6]),(0,[z1,z55,z90,z8,z4,z5])],[(0,[z1,z260,z81,z4,z5,z6]),(0,[z1,z876,z8,z3,z4,z5])],[(0,[z1,z8,z3,z4,z5,z1230]),(0,[z1,z127,z3,z4,z5,z65]),(0,[z1,z17,z422,z3,z4,z6]),(0,[z1,z17,z3,z4,z5,z331]),(0,[z1,z3,z4,z5,z1231,z6])],[(0,[z124,z8,z3,z4,z240,z6]),(0,[z1,z8,z4,z140,z5,z236]),(0,[z1,z3,z4,z1232,z5,z6])]],
   [[(0,[z132,z304,z3,z4,z5,z6]),(0,[z1,z8,z3,z1233,z5,z6]),(1,[z1,z8,z4,z853,z6]),(0,[z100,z1,z230,z3,z5,z69])],[(0,[z119,z217,z3,z4,z5,z26]),(0,[z1,z3,z4,z1234,z5,z6]),(0,[z1,z3,z4,z5,z56,z816]),(0,[z1,z3,z4,z5,z1235,z6]),(0,[z1,z31,z528,z3,z4,z5])],[],[(0,[z1,z1236,z3,z4,z5,z6]),(0,[z1,z127,z3,z4,z5,z26]),(0,[z1,z3,z4,z21,z40,z5]),(0,[z1,z17,z3,z4,z443,z5]),(0,[z1,z3,z4,z5,z1237,z6])],[(0,[z1,z8,z4,z5,z723,z60])],[(0,[z1,z494,z8,z422,z3,z4]),(0,[z1,z127,z3,z4,z5,z6]),(1,[z1,z8,z728,z5,z6]),(0,[z1,z8,z3,z4,z5,z1238]),(0,[z1,z8,z3,z75,z5,z818]),(0,[z1,z1239,z3,z4,z5,z6])],[(0,[z119,z3,z4,z5,z56,z26]),(0,[z1,z494,z2,z3,z4,z5]),(0,[z1,z8,z3,z4,z900,z6]),(0,[z1,z3,z542,z20,z5,z6]),(0,[z1,z4,z20,z5,z172,z6]),(0,[z1,z8,z3,z75,z76,z71])],[(0,[z1,z8,z3,z4,z68,z224])],[(0,[z1,z147,z3,z4,z5,z176]),(0,[z1,z55,z3,z4,z68,z20]),(0,[z1,z3,z620,z20,z5,z6]),(0,[z1,z18,z3,z4,z94,z109]),(0,[z1,z17,z3,z75,z4,z76]),(0,[z1,z8,z28,z4,z5,z723]),(0,[z1,z3,z4,z1240,z5,z6])],[(0,[z1,z147,z3,z4,z5,z6]),(0,[z1,z70,z4,z5,z56,z6]),(0,[z1,z17,z3,z75,z282,z5]),(0,[z1,z1241,z3,z4,z5,z6]),(0,[z1,z3,z4,z1242,z5,z6])],[(0,[z1,z8,z3,z4,z5,z1243]),(0,[z1,z3,z4,z1244,z5,z6]),(0,[z1,z3,z4,z282,z5,z109]),(0,[z1,z8,z3,z5,z69,z818])],[(0,[z1,z8,z3,z4,z5,z1245]),(0,[z1,z3,z4,z295,z20,z5]),(0,[z1,z57,z230,z3,z4,z5]),(0,[z1,z30,z8,z188,z4,z14]),(0,[z1,z1246,z3,z4,z5,z6])],[(0,[z78,z1,z3,z4,z21,z5]),(0,[z1,z3,z4,z5,z1247,z6]),(0,[z1,z18,z3,z138,z5,z6]),(0,[z1,z18,z422,z3,z4,z6]),(0,[z670,z666,z3,z4,z5,z6]),(0,[z1,z1248,z3,z4,z5,z6]),(0,[z1,z1249,z3,z4,z5,z6])],[(0,[z1,z8,z1250,z4,z5,z6])],[(0,[z1,z3,z4,z1251,z5,z6]),(0,[z1,z17,z3,z4,z5,z536]),(0,[z100,z1,z8,z3,z5,z69])],[(0,[z1,z91,z3,z4,z20,z6]),(0,[z1,z3,z4,z21,z5,z458]),(0,[z1252,z1,z3,z4,z21,z5]),(0,[z1,z17,z1202,z3,z4,z6]),(0,[z1,z1253,z3,z4,z5,z6]),(0,[z8,z3,z4,z5,z6,z1254]),(0,[z1,z8,z3,z4,z94,z109])]],
   [[(0,[z1,z1255,z3,z4,z5,z6]),(0,[z1,z538,z494,z8,z3,z4]),(0,[z1,z8,z3,z5,z790,z6])],[(0,[z1109,z3,z4,z20,z5,z6]),(0,[z1,z3,z4,z5,z56,z394]),(0,[z1,z3,z4,z12,z123,z6])],[(0,[z1,z18,z3,z533,z5,z6]),(0,[z1,z188,z3,z4,z20,z5]),(0,[z1,z17,z3,z4,z5,z210])],[(0,[z1,z247,z3,z4,z5,z6]),(0,[z1,z3,z208,z4,z21,z5]),(0,[z1,z447,z3,z4,z5,z109])],[(0,[z1,z1256,z3,z4,z5,z6]),(0,[z1,z72,z112,z4,z5,z6]),(0,[z1,z17,z3,z4,z50,z5])],[(0,[z1,z608,z249,z8,z3,z4]),(0,[z1,z1212,z3,z4,z5,z6]),(0,[z1,z8,z1257,z3,z4,z5]),(0,[z1,z57,z3,z4,z5,z816])],[(0,[z1,z8,z3,z4,z5,z1258])],[(0,[z1,z147,z70,z4,z5,z6]),(0,[z1,z17,z3,z115,z4,z5]),(0,[z1,z1169,z345,z3,z4,z5]),(0,[z100,z1,z258,z3,z5,z69])],[(0,[z1,z1259,z3,z4,z5,z6]),(0,[z1,z3,z4,z21,z5,z54]),(0,[z1,z3,z4,z84,z539,z6])],[(0,[z1,z31,z3,z4,z21,z5]),(0,[z1,z1027,z8,z3,z4,z5])],[(0,[z62,z63,z4,z20,z5,z6]),(0,[z8,z3,z4,z5,z65,z916]),(0,[z1,z17,z28,z4,z5,z218]),(0,[z1,z17,z3,z4,z5,z442]),(0,[z1,z1260,z3,z4,z5,z6]),(0,[z1,z127,z3,z4,z5,z109]),(0,[z1,z90,z8,z3,z4,z94])],[(0,[z0,z103,z3,z4,z5,z6]),(0,[z1,z249,z8,z3,z191,z5]),(0,[z1,z1261,z3,z4,z5,z6]),(0,[z1,z17,z3,z4,z5,z155])],[(0,[z124,z3,z4,z240,z56,z6]),(0,[z1,z1262,z8,z3,z4,z6]),(0,[z1,z3,z4,z5,z1263,z6]),(0,[z1,z30,z8,z4,z14,z6]),(0,[z1,z8,z3,z575,z40,z6])],[(0,[z1,z183,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z1264]),(0,[z1,z8,z1265,z4,z5,z6]),(0,[z1,z8,z1266,z3,z4,z5]),(0,[z1,z855,z3,z4,z5,z6]),(0,[z1,z8,z3,z39,z790,z6])],[(0,[z1,z8,z3,z4,z1267,z6]),(0,[z1,z8,z3,z1268,z5,z6]),(0,[z1,z1269,z3,z4,z5,z6]),(0,[z1,z11,z18,z3,z4,z5]),(0,[z1,z477,z383,z4,z5,z6]),(0,[z1,z8,z3,z4,z1270,z6]),(0,[z1,z90,z8,z4,z94,z5])],[(0,[z1,z3,z4,z1271,z5,z6]),(0,[z8,z3,z4,z5,z6,z1094]),(0,[z695,z1,z17,z3,z4,z5])]],
   [[(0,[z1,z1272,z3,z4,z5,z6]),(0,[z1,z8,z1273,z4,z5,z6]),(0,[z1,z8,z1274,z3,z4,z5]),(0,[z1,z58,z3,z4,z59,z394]),(0,[z1,z8,z3,z75,z33,z71])],[(0,[z1,z3,z4,z20,z66,z6]),(0,[z1,z3,z412,z4,z21,z5])],[(0,[z1,z608,z187,z3,z4,z6]),(0,[z232,z1,z608,z8,z3,z6]),(0,[z1,z18,z44,z45,z5,z6]),(0,[z1,z17,z3,z4,z178,z109])],[(0,[z78,z8,z52,z4,z5,z6]),(0,[z1,z55,z528,z3,z4,z68])],[(0,[z1,z763,z3,z4,z5,z6]),(0,[z1,z11,z3,z4,z5,z56]),(0,[z1,z18,z3,z4,z5,z420])],[(0,[z1,z1275,z3,z4,z5,z6]),(0,[z146,z8,z237,z134,z5,z6]),(0,[z1,z530,z3,z282,z5,z6]),(0,[z1,z1262,z3,z4,z56,z6])],[(0,[z8,z3,z4,z5,z916,z26]),(0,[z648,z1,z31,z8,z4,z5]),(0,[z1,z90,z8,z4,z94,z6])],[(0,[z670,z105,z3,z4,z5,z6]),(0,[z1,z452,z3,z4,z20,z5]),(0,[z1,z8,z3,z1276,z5,z6])],[(0,[z1,z3,z4,z712,z462,z5]),(0,[z8,z3,z4,z5,z916,z6])],[(0,[z8,z3,z4,z718,z240,z6]),(0,[z1,z17,z3,z4,z259,z5]),(0,[z1,z8,z44,z45,z5,z6]),(0,[z1,z440,z8,z3,z5,z69])],[(0,[z1,z3,z4,z21,z49,z5]),(0,[z73,z8,z3,z4,z5,z26]),(0,[z1,z90,z57,z8,z4,z5]),(0,[z1,z8,z3,z651,z178,z6])],[(0,[z1,z18,z3,z4,z295,z5]),(0,[z1,z8,z3,z4,z5,z420]),(0,[z1,z189,z8,z3,z178,z6])],[(0,[z1,z8,z1277,z4,z5,z6]),(0,[z1,z3,z4,z5,z56,z314]),(0,[z1,z105,z3,z4,z5,z144]),(0,[z1,z17,z3,z4,z5,z327]),(0,[z1,z8,z4,z5,z1278,z6]),(0,[z1,z17,z505,z3,z4,z5]),(0,[z1279,z1,z3,z4,z21,z5])],[(0,[z124,z17,z3,z4,z240,z6]),(0,[z1,z2,z4,z5,z650,z6]),(0,[z1,z8,z1280,z3,z4,z5])],[(0,[z1,z17,z3,z4,z5,z594]),(0,[z1,z3,z4,z1281,z5,z6])],[(0,[z1,z1282,z3,z4,z5,z6]),(0,[z1,z18,z3,z4,z21,z5]),(0,[z1,z17,z3,z4,z5,z33]),(0,[z1,z17,z3,z620,z4,z5])]],
   [[(0,[z1,z17,z3,z4,z5,z602])],[(0,[z62,z187,z63,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z1283])],[(0,[z1,z8,z3,z4,z295,z5]),(0,[z340,z16,z3,z4,z5,z6])],[(0,[z1,z3,z4,z20,z5,z144]),(0,[z1,z538,z3,z4,z20,z6]),(0,[z1,z3,z4,z5,z1284,z6]),(0,[z1285,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z1286])],[(0,[z1,z8,z3,z4,z1287,z6]),(0,[z1,z8,z4,z5,z1288,z6]),(0,[z1,z17,z3,z4,z68,z224])],[(0,[z1,z975,z8,z3,z4,z6]),(0,[z157,z3,z4,z20,z5,z65]),(0,[z1,z10,z422,z81,z4,z6]),(0,[z1,z8,z3,z4,z21,z5]),(0,[z1,z3,z4,z5,z6,z1289]),(0,[z1,z3,z4,z5,z1290,z6]),(0,[z1,z3,z4,z131,z56,z6])],[(0,[z1,z8,z3,z1291,z5,z6]),(0,[z1,z31,z8,z365,z4,z5]),(0,[z1,z1292,z3,z4,z5,z6]),(0,[z1,z876,z3,z4,z5,z6]),(0,[z1,z1293,z3,z4,z5,z6]),(0,[z1,z805,z8,z3,z4,z5])],[(0,[z1,z8,z3,z191,z5,z6]),(0,[z1,z8,z3,z4,z5,z1294]),(0,[z1,z1295,z3,z4,z5,z6]),(0,[z1,z17,z532,z3,z4,z5]),(0,[z1,z1296,z3,z4,z5,z6])],[(0,[z1,z1297,z3,z4,z5,z6]),(0,[z1,z1298,z3,z4,z5,z6]),(0,[z1,z1299,z3,z4,z5,z6])],[(0,[z1,z217,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z776,z5]),(0,[z1,z3,z4,z5,z1300,z6]),(0,[z1,z18,z3,z208,z5,z6]),(0,[z1,z1222,z3,z4,z5,z6]),(0,[z1,z1301,z3,z4,z5,z6]),(0,[z1,z8,z45,z728,z5,z6]),(0,[z1,z1302,z3,z4,z5,z6]),(0,[z1,z3,z4,z66,z6,z246])],[(0,[z1,z1303,z8,z3,z4,z6]),(0,[z1,z8,z3,z4,z117,z310]),(0,[z1,z90,z8,z4,z94,z109])],[(0,[z1,z1304,z3,z4,z5,z6]),(0,[z1,z3,z4,z20,z5,z176]),(0,[z1,z8,z3,z4,z1305,z6]),(0,[z1,z940,z3,z4,z5,z117]),(0,[z1,z3,z4,z1306,z5,z6])],[(0,[z1,z3,z4,z1307,z5,z6]),(0,[z1,z8,z3,z4,z1308,z6]),(0,[z1,z17,z3,z4,z94,z109])],[(0,[z1,z3,z4,z59,z106,z6]),(0,[z1,z8,z3,z4,z1309,z6]),(0,[z1,z3,z4,z1310,z5,z6]),(0,[z1,z3,z4,z295,z5,z56]),(0,[z1,z3,z4,z5,z1069,z6]),(0,[z1,z1311,z3,z4,z5,z6])],[(0,[z1,z447,z3,z4,z5,z26]),(0,[z1,z3,z20,z5,z470,z6]),(0,[z1,z9,z3,z4,z357,z6])]],
   [[(0,[z1,z237,z4,z20,z5,z6]),(0,[z1,z3,z4,z863,z20,z5])],[(1,[z8,z3,z4,z5,z916]),(0,[z1,z447,z3,z4,z5,z6]),(0,[z1,z528,z3,z4,z5,z6]),(0,[z1,z17,z3,z4,z5,z221])],[(0,[z1,z3,z4,z5,z746,z26])],[(0,[z1,z283,z3,z4,z5,z6])],[(0,[z1,z3,z4,z5,z746,z6]),(0,[z1,z55,z17,z3,z4,z68])],[(0,[z1,z8,z3,z4,z1312,z6]),(0,[z1,z17,z3,z4,z5,z493]),(0,[z1,z188,z3,z4,z5,z56])],[(0,[z173,z8,z3,z384,z5,z6]),(0,[z1,z3,z4,z5,z209,z6]),(0,[z1,z3,z4,z5,z27,z71])],[(0,[z1,z8,z44,z237,z5,z6]),(0,[z1,z3,z4,z1313,z5,z6]),(0,[z1,z17,z337,z3,z4,z5]),(0,[z1,z3,z4,z5,z1314,z6])],[(0,[z1,z3,z4,z5,z236,z13]),(0,[z1,z8,z3,z4,z1315,z6])],[(0,[z1316,z8,z3,z4,z5,z6])],[(0,[z232,z1,z183,z3,z5,z6]),(0,[z1,z183,z91,z3,z4,z6]),(0,[z8,z3,z4,z49,z718,z6]),(0,[z1,z3,z4,z204,z245,z6]),(0,[z1,z1317,z3,z4,z5,z6])],[(0,[z1,z8,z3,z1318,z5,z6]),(0,[z1,z3,z20,z5,z209,z6])],[(0,[z1,z18,z3,z652,z5,z6]),(0,[z232,z1,z8,z53,z5,z6]),(0,[z1,z3,z1319,z4,z5,z6]),(0,[z1,z1320,z3,z4,z5,z6]),(0,[z1,z1321,z3,z4,z5,z6])],[(0,[z1,z8,z91,z3,z191,z6]),(0,[z1,z8,z3,z4,z271,z200]),(0,[z1,z3,z4,z134,z21,z5]),(1,[z1,z3,z4,z21,z5]),(0,[z1,z3,z4,z771,z56,z6]),(0,[z1,z8,z3,z4,z5,z1322]),(0,[z1,z8,z3,z651,z5,z71])],[(0,[z1,z3,z4,z5,z1247,z176]),(0,[z1,z58,z3,z4,z59,z6]),(0,[z1,z876,z345,z3,z4,z5]),(0,[z1,z1115,z3,z4,z5,z6]),(0,[z1,z90,z8,z4,z178,z6])],[(0,[z1,z3,z4,z21,z5,z1323]),(0,[z1,z3,z75,z282,z5,z6])]],
   [[(0,[z1,z8,z3,z4,z1324,z6]),(0,[z1,z3,z282,z5,z178,z6])],[(0,[z78,z17,z52,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z819]),(0,[z1,z120,z3,z21,z20,z5])],[(0,[z1,z608,z8,z3,z4,z6]),(0,[z1,z476,z8,z3,z178,z6]),(0,[z1,z494,z8,z3,z4,z5]),(0,[z1,z3,z4,z21,z5,z14]),(0,[z688,z1,z17,z3,z4,z5]),(0,[z1,z1191,z8,z3,z4,z6])],[(0,[z1,z1325,z3,z4,z5,z6]),(0,[z1,z1326,z3,z4,z5,z6]),(0,[z1,z1327,z3,z4,z5,z6])],[(0,[z1,z10,z383,z4,z5,z6]),(0,[z1,z3,z4,z12,z5,z6]),(0,[z1,z8,z3,z4,z1328,z6])],[(0,[z1,z17,z3,z1276,z5,z6]),(0,[z1,z17,z3,z4,z68,z5]),(0,[z1,z31,z8,z4,z66,z60])],[(0,[z1,z8,z3,z4,z5,z1329]),(0,[z1,z3,z4,z5,z895,z200]),(0,[z1,z1330,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z1331,z6]),(0,[z1,z17,z809,z3,z4,z5]),(0,[z1,z528,z3,z4,z5,z109])],[(0,[z1,z17,z3,z4,z5,z699]),(0,[z1,z3,z4,z1332,z5,z6]),(0,[z1,z58,z3,z4,z301,z6]),(0,[z1,z17,z28,z3,z4,z5]),(0,[z1,z17,z44,z45,z5,z6])],[(0,[z1,z3,z4,z1333,z5,z6]),(0,[z1,z324,z3,z4,z5,z6]),(1,[z1,z3,z726,z5,z6]),(0,[z1,z58,z3,z4,z224,z6]),(0,[z19,z1,z8,z728,z5,z6]),(0,[z1,z3,z4,z5,z839,z6])],[(0,[z1,z74,z3,z4,z5,z65]),(0,[z1,z3,z4,z750,z54,z6]),(0,[z1,z17,z136,z3,z4,z5]),(0,[z1,z17,z3,z4,z5,z420]),(0,[z1,z3,z4,z1334,z5,z6]),(0,[z1,z1335,z3,z4,z5,z6])],[(0,[z1,z452,z3,z4,z5,z56]),(0,[z1,z18,z3,z4,z76,z6]),(0,[z1,z1336,z3,z4,z5,z6])],[(0,[z1,z260,z4,z492,z5,z6]),(0,[z1,z17,z31,z3,z4,z5]),(0,[z1,z57,z324,z3,z4,z5]),(0,[z1,z90,z8,z4,z68,z6])],[(0,[z1,z136,z81,z4,z5,z6]),(0,[z1,z3,z4,z5,z1337,z6])],[(0,[z1,z8,z3,z4,z1338,z6]),(0,[z1,z55,z18,z3,z4,z68]),(0,[z1,z18,z3,z111,z5,z6])],[(0,[z0,z1,z3,z4,z295,z5]),(0,[z1,z1339,z8,z3,z5,z6])],[(0,[z62,z63,z4,z5,z56,z6]),(0,[z1,z422,z3,z4,z56,z6])]],
   [[(0,[z1,z10,z3,z4,z5,z144]),(0,[z1,z249,z3,z4,z20,z5]),(0,[z1,z1340,z3,z4,z5,z6]),(0,[z1,z31,z74,z3,z4,z5]),(0,[z1,z3,z4,z1341,z5,z6]),(0,[z1,z17,z3,z4,z295,z5])],[(0,[z765,z8,z3,z4,z5,z6]),(0,[z1,z3,z208,z726,z5,z6]),(0,[z1,z3,z4,z5,z1342,z6]),(0,[z1,z8,z3,z4,z94,z536]),(0,[z1,z8,z3,z4,z76,z6]),(0,[z1,z3,z4,z94,z155,z109])],[(0,[z1,z18,z3,z4,z5,z117])],[(0,[z1,z8,z3,z5,z1343,z6]),(1,[z8,z3,z4,z718,z6]),(0,[z1,z8,z3,z4,z5,z984]),(0,[z1,z3,z4,z33,z56,z6]),(0,[z1,z8,z4,z5,z6,z723]),(0,[z1,z8,z3,z4,z480,z109])],[(0,[z1,z8,z3,z4,z5,z1344]),(0,[z124,z3,z4,z273,z240,z6]),(0,[z1,z1110,z4,z20,z5,z6]),(0,[z1,z3,z5,z95,z209,z6]),(0,[z1,z17,z3,z4,z21,z5]),(0,[z1,z25,z17,z3,z4,z5]),(0,[z100,z1,z809,z3,z4,z5])],[(0,[z1,z17,z3,z4,z5,z48]),(0,[z1,z419,z3,z4,z5,z6])],[(0,[z1,z17,z3,z191,z5,z6]),(0,[z1,z3,z4,z5,z117,z56])],[(0,[z1,z1064,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z1345,z6]),(0,[z1,z1346,z3,z4,z5,z6])],[(0,[z1,z765,z3,z4,z5,z6]),(0,[z1,z77,z3,z4,z21,z5]),(0,[z1,z1347,z3,z4,z5,z6]),(0,[z1,z3,z4,z1348,z5,z6])],[(0,[z1,z8,z3,z4,z5,z1349]),(0,[z1,z17,z3,z4,z5,z333]),(0,[z1,z8,z3,z4,z5,z117])],[(0,[z1,z823,z3,z4,z5,z200]),(0,[z1,z785,z3,z4,z462,z5]),(0,[z1,z3,z4,z1350,z5,z6]),(0,[z340,z8,z3,z4,z5,z65])],[(0,[z1,z478,z4,z83,z5,z6]),(0,[z1,z17,z3,z4,z1308,z6])],[(0,[z1,z8,z3,z5,z1351,z6]),(0,[z1,z18,z237,z4,z5,z6])],[],[(0,[z1,z1352,z3,z4,z5,z6]),(0,[z1,z1353,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z998]),(0,[z1,z1354,z3,z4,z5,z6])],[(0,[z1,z1355,z3,z4,z5,z6]),(0,[z1,z17,z3,z4,z5,z97]),(0,[z216,z3,z4,z5,z302,z6]),(0,[z1,z3,z4,z76,z56,z6]),(0,[z1,z8,z728,z53,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 499) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 499).take 499) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 998).take 410) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1408)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [499, 499, 410] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 106).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 106).take 111).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 217).take 114).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 331).take 107).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 438).take 74).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [106, 111, 114, 107, 74] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_nil pcend)))))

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

end PEqualNP.Outside.L_meta_85419

theorem PEqualNP.Outside.L_meta_85419 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241312 * 2 ^ 32 + 3907053728) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241312 * 2 ^ 32 + 3907053728) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_85419.solve