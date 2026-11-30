import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_84445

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
  Nat.testBit (3907577992 * 2 ^ 32 + 3903381504) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x00a0d0db616b7868#64 ++ 0x00050686db0b5bc3#64 ++ 0xf9e1f1ffe3fff8f7#64 ++ 0xf7cf0f8fff1fffc7#64 : BitVec 256),
   (0x224e262dacb8bb04#64 ++ 0x011271316d65c5d8#64 ++ 0x7e7e3e3ffcf8ff1b#64 ++ 0xfbf3f1f1ffe7c7f8#64 : BitVec 256),
   (0x1d174b47161d0da2#64 ++ 0x10e8ba5a38b0e86d#64 ++ 0xff9fcfc71f1f1ffd#64 ++ 0xbffcfe7e38f8f8ff#64 : BitVec 256),
   (0x6fe00db81be016c1#64 ++ 0x4b7f006dc0df00b6#64 ++ 0xefe00ff81fe01ffe#64 ++ 0xdf7f007fc0ff00ff#64 : BitVec 256),
   (0xd7fbb0001fd6c000#64 ++ 0xc6bfdd8000feb600#64 ++ 0x77fff0001fffe000#64 ++ 0xe3bfff8000ffff00#64 : BitVec 256),
   (0xdffdfff6c0000000#64 ++ 0x3effefffb6000000#64 ++ 0x5fffffffe000001f#64 ++ 0x02ffffffff000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [10, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x00a0d0db616b7868 0x00050686db0b5bc3 0xf9e1f1ffe3fff8f7 0xf7cf0f8fff1fffc7

def z1 : W := mkw 0x1d174b47161d0da2 0x10e8ba5a38b0e86d 0xff9fcfc71f1f1ffd 0xbffcfe7e38f8f8ff

def z2 : W := mkw 0x224e262dacb8bb04 0x011271316d65c5d8 0x7e7e3e3ffcf8ff1b 0xfbf3f1f1ffe7c7f8

def z3 : W := mkw 0x6fe00db81be016c1 0x4b7f006dc0df00b6 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z4 : W := mkw 0xd7fbb0001fd6c000 0xc6bfdd8000feb600 0x77fff0001fffe000 0xe3bfff8000ffff00

def z5 : W := mkw 0xdffdfff6c0000000 0x3effefffb6000000 0x5fffffffe000001f 0x02ffffffff000000

def z6 : W := mkw 0xdffffff6d6140582 0x3effffffb6b0a02c 0x5ffffffffc00071f 0x0affffffffe00038

def z7 : W := mkw 0x28004dfb60293ee9 0x0940026fdb0149f7 0x88000fffe0001fff 0x1c40007fff0000ff

def z8 : W := mkw 0xd7fbf0d25fd6c000 0xc6bfdf8692feb600 0x7ffff1ffffffe017 0xe3ffff8fffffff00

def z9 : W := mkw 0x0d00090012000480 0x0068004800900024 0xef800fc01f001ffc 0x9f7c007e00f800ff

def z10 : W := mkw 0x3f5f6f6fbebdbfa6 0x11fafb7b7df5edfd 0xffffffffffffffff 0xffffffffffffffff

def z11 : W := mkw 0x08044b4700090da2 0x1040225a3800486d 0x88000fc700001ffd 0x1c40007e380000ff

def z12 : W := mkw 0x00a0d0d241434068 0x00050686920a1a03 0x8181c1c0030700e4 0x040c0e0e00183807

def z13 : W := mkw 0xdffdfff6c1434068 0x3effefffb60a1a03 0xdfffffffe30700ff 0x06ffffffff183807

def z14 : W := mkw 0x00a0009801601040 0x00050004c00b0082 0xe9e001f803e018f6 0xd74f000fc01f00c7

def z15 : W := mkw 0xd75b20001e948000 0xc6bad90000f4a400 0x061e00001c000000 0x0030f00000e00000

def z16 : W := mkw 0xd7fbb00016140000 0x06bfdd8000b0a000 0x77fff0001f1f0000 0xa3bfff8000f8f800

def z17 : W := mkw 0x6fea2db81ff096c1 0x4b7f516dc0ff84b6 0xfffe3ff81ff8fffe 0xfffff1ffc0ffc7ff

def z18 : W := mkw 0x024a20000c908000 0x0012510000648400 0x767e30001cf8e000 0xe3b3f18000e7c700

def z19 : W := mkw 0xf7ffb62dbffefb04 0xc7bffdb16dfff7d8 0x7ffffe3fffffff1b 0xfbfffff1fffffff8

def z20 : W := mkw 0x00a09009216a7800 0x00050480490b53c0 0x79e1f03fe3fff813 0xf3cf0f81ff1fffc0

def z21 : W := mkw 0x0a4c6ff6c0000000 0x3852637fb6000000 0x5e7e3fffe000001f 0x02f3f1ffff000000

def z22 : W := mkw 0x1d11090012040482 0x10e8884800902024 0x0000000000000000 0x0000000000000000

def z23 : W := mkw 0xd511000012040000 0xc6a8880000902000 0x0000000000000000 0x0000000000000000

def z24 : W := mkw 0x1013000004140000 0x008098000020a000 0x101fc000001f0000 0x2080fe000000f800

def z25 : W := mkw 0x00020001161d0da2 0x0000100008b0e86d 0xa00000001f1f1fe0 0xbd00000000f8f8ff

def z26 : W := mkw 0x1d154b4600000000 0x10e8aa5a30000000 0x5f9fcfc70000001d 0x02fcfe7e38000000

def z27 : W := mkw 0x000ef247e41be92c 0x000077923f20df49 0x101ff007e01fe001 0x2080ff803f00ff00

def z28 : W := mkw 0xd7f9f0d240000000 0x06bfcf8692000000 0x5ffff1ffe0000017 0x02ffff8fff000000

def z29 : W := mkw 0xd7fbf0db7ffff868 0xc6bfdf86dbffffc3 0xfffff1fffffff8f7 0xf7ffff8fffffffc7

def z30 : W := mkw 0xdffdbf2480000000 0x3effedf924000000 0x57fffe0000000008 0x02bffff000000000

def z31 : W := mkw 0x925bb0000c96c000 0x8492dd800064b600 0x767ff0001cffe000 0xe3b3ff8000e7ff00

def z32 : W := mkw 0x2006062dacb8bb04 0x010030316d65c5d8 0x28000e3ffcf8ff1b 0xf9400071ffe7c7f8

def z33 : W := mkw 0x00a0900001424000 0x00050480000a1200 0x71e1f00003ffe000 0xe38f0f80001fff00

def z34 : W := mkw 0x1513000016140000 0x00a8980000b0a000 0x779fc0001f1f0000 0xa3bcfe0000f8f800

def z35 : W := mkw 0x2004062da0283b04 0x010020316d0141d8 0x08000e3fe0001f1b 0x18400071ff0000f8

def z36 : W := mkw 0x000040db60293868 0x00000206db0149c3 0x880001ffe00018f7 0x1440000fff0000c7

def z37 : W := mkw 0x024c262480000000 0x0012613124000000 0x5e7e3e3fe000001b 0x02f3f1f1ff000000

def z38 : W := mkw 0x15174247161d0922 0x10a8ba1238b0e849 0x779fc0071f1f0001 0xa3bcfe0038f8f800

def z39 : W := mkw 0xc2e8b4b0c9c2c000 0xee1745a5864e1600 0x00603038e0e0e002 0x40030181c7070700

def z40 : W := mkw 0xdffdfffee1627048 0x3effeffff70b1382 0x5fffffffe0e0e01f 0x42ffffffff070700

def z41 : W := mkw 0x1d170b0416140582 0x10e8b85820b0a02c 0x061e0e001c000708 0x0830f07000e00038

def z42 : W := mkw 0x22482428a8a0b204 0x0112412145450590 0x00603038e0e0e002 0x40030181c7070700

def z43 : W := mkw 0x6fe82db8bbe0b6c5 0x4b7f416dc5df05b6 0xefe03ff8ffe0fffe 0xdf7f01ffc7ff07ff

def z44 : W := mkw 0xe2e8b4b809e2d241 0xcf1745a5c04f1692 0x0060303800e0e002 0x40030181c0070700

def z45 : W := mkw 0x00020009377f7dea 0x0000100049bbfbef 0xa00000001fffffe0 0xfd00000000ffffff

def z46 : W := mkw 0x1db7dbdf777f7dea 0x10edbedefbbbfbef 0xffffffffffffffff 0xffffffffffffffff

def z47 : W := mkw 0x0006020504180900 0x000030102820c048 0x7e1e0e071c181f19 0xbbf0f07038e0c0f8

def z48 : W := mkw 0x200200092cb8bb04 0x010010004965c5d8 0x200000001cf8ff00 0xf900000000e7c7f8

def z49 : W := mkw 0x000e2205a418a904 0x000071102d20c548 0x101e3007e018e001 0x2080f1803f00c700

def z50 : W := mkw 0x4da00990134004c1 0x4a6d004c809a0026 0x818001c0030000e4 0x040c000e00180007

def z51 : W := mkw 0x1d13090016140480 0x00e8984800b0a024 0xff9fcfc01f1f1ffc 0xbffcfe7e00f8f8ff

def z52 : W := mkw 0x0000d04240034028 0x0000068212001a01 0x0001c00000070000 0x00000e0000003800

def z53 : W := mkw 0x08004942000104a2 0x1040024a10000825 0x800001c0000000e4 0x0400000e00000007

def z54 : W := mkw 0x2a4e6f6facb9bfa6 0x1152737b7d65cdfd 0xfe7e3ffffcf8ffff 0xfff3f1ffffe7c7ff

def z55 : W := mkw 0x1d154b47120d0da2 0x10e8aa5a3890686d 0x8981cfc703071ffd 0x1c4c0e7e381838ff

def z56 : W := mkw 0xd5b1900013464000 0xc6ad8c80009a3200 0x0181c00003070000 0x000c0e0000183800

def z57 : W := mkw 0xdffdfff6d3464000 0xfeffefffb69a3200 0x5fffffffe307001f 0x02ffffffff183800

def z58 : W := mkw 0xfffdfffedbe016c1 0x7fffeffff6df00b6 0xffffffffffe01fff 0xdfffffffffff00ff

def z59 : W := mkw 0x6f400d201a800681 0x4b7a006900d40034 0x06000e001c000708 0x0830007000e00038

def z60 : W := mkw 0xfffdfff6da800681 0x7fffefffb6d40034 0x5ffffffffc00071f 0x0affffffffe00038

def z61 : W := mkw 0x2f400d281aa01680 0x017a006940d500b4 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z62 : W := mkw 0x0d00090000000000 0x0068004800000000 0x4f800fc00000001c 0x027c007e00000000

def z63 : W := mkw 0x00a0d043014b4820 0x00050682180a5a41 0xf9e1f1c703fff8f5 0xf7cf0f8e381fffc7

def z64 : W := mkw 0xdffdfff6c9c2c000 0xfeffefffb64e1600 0x5fffffffe0e0e01f 0x42ffffffff070700

def z65 : W := mkw 0xddb7db47175f4da2 0xd6edbeda38bafa6d 0xff9fcfc71f1f1ffd 0xbffcfe7e38f8f8ff

def z66 : W := mkw 0x224c262da0283b04 0x011261316d0141d8 0x5e7e3e3fe0001f1b 0x1af3f1f1ff0000f8

def z67 : W := mkw 0x0000000000000000 0x0000000000000000 0x5860303fe0000013 0x02c30181ff000000

def z68 : W := mkw 0x10174247041d0922 0x1080ba123820e849 0x101fc007001f0001 0x2080fe003800f800

def z69 : W := mkw 0xfffbbd201fd6c681 0xcfffdde900feb634 0x77fffe001fffe708 0xebbffff000ffff38

def z70 : W := mkw 0x2a400db808a016c1 0x0952006dc04500b6 0xee600ff81ce01ffe 0xdf73007fc0e700ff

def z71 : W := mkw 0x1d174b4704180900 0x10e8ba5a3820c048 0x7f9fcfc71c181f1d 0xbbfcfe7e38e0c0f8

def z72 : W := mkw 0x024e26248c908000 0x0012713124648400 0x7e7e3e3ffcf8e01b 0xe3f3f1f1ffe7c700

def z73 : W := mkw 0x0000900000024000 0x0000048000001200 0x1001f000001fe000 0x20800f800000ff00

def z74 : W := mkw 0x0000d04240000000 0x0000068212000000 0x1001f007e0000001 0x00800f803f000000

def z75 : W := mkw 0x08a4dff6c0000000 0x384526ffb6000000 0x59e1ffffe000001f 0x02cf0fffff000000

def z76 : W := mkw 0x1d114942120504a2 0x10e88a4a10902825 0x8181c1c0030700e4 0x040c0e0e00183807

def z77 : W := mkw 0x1017020404140102 0x1080b8102020a008 0x001e000000000000 0x0000f00000000000

def z78 : W := mkw 0x0000d04b602b7828 0x000006825b015bc1 0x7861f03fe0fff813 0xf3c30f81ff07ffc0

def z79 : W := mkw 0x47e0d0db7beb7868 0x423f0686dbdf5bc3 0xffe1f1fffffff8f7 0xf7ff0f8fffffffc7

def z80 : W := mkw 0x08044ff6c0000000 0x3840227fb6000000 0x08000fffe000001f 0x0040007fff000000

def z81 : W := mkw 0x00a0009000000000 0x0005000480000000 0x49e001f800000016 0x024f000fc0000000

def z82 : W := mkw 0x00000009216b7868 0x00000000490b5bc3 0xa000000003fff8e0 0xf5000000001fffc7

def z83 : W := mkw 0x00a0d0d240000000 0x0005068692000000 0x0181c1c000000004 0x000c0e0e00000000

def z84 : W := mkw 0x00a0d0d240000000 0x0005068692000000 0x59e1f1ffe0000017 0x02cf0f8fff000000

def z85 : W := mkw 0x7ff74fff1ffd1fe3 0x5bffba7ff8ffe8ff 0xffffcfff1fff1fff 0xfffffe7ff8fff8ff

def z86 : W := mkw 0x00a0909861627048 0x00050484c30b1382 0x00603038e0e0e002 0x40030181c7070700

def z87 : W := mkw 0x6fe09db87be276c9 0x4b7f04edc3df13b6 0xefe03ff8ffe0fffe 0xdf7f01ffc7ff07ff

def z88 : W := mkw 0x0000404360092828 0x000002021b004941 0x00000007e0000001 0x000000003f000000

def z89 : W := mkw 0x00000001200b6828 0x0000000009005b41 0x00000000001fe000 0x200000000000ff00

def z90 : W := mkw 0x200000081be016c1 0x4100000040df00b6 0xa00000001fe01fe0 0xdd00000000ff00ff

def z91 : W := mkw 0x42e004b000000000 0x0a17002580000000 0x0060003800000002 0x00030001c0000000

def z92 : W := mkw 0x000004b0c0000000 0x2800002586000000 0x00000038e0000002 0x00000001c7000000

def z93 : W := mkw 0xfffdffffe0283b04 0x3fffefffff0141d8 0x5fffffffe0001f1f 0x1affffffff0000f8

def z94 : W := mkw 0x0000000013464000 0xc0000000009a3200 0x0000000003070000 0x0000000000183800

def z95 : W := mkw 0x6fee2fbdacb8bb04 0x0b7f717ded65c5d8 0x7ffe3ffffcf8ff1f 0xfbfff1ffffe7c7f8

def z96 : W := mkw 0x6fe0ddfa5be356e9 0x4b7f06efd2df1ab7 0xefe1cff81fe71ffe 0xdf7f0e7fc0ff38ff

def z97 : W := mkw 0xd7fbf0437fdfe828 0xc6bfdf821bfeff41 0x77fff007ffffe001 0xe3bfff803fffff00

def z98 : W := mkw 0xf75f262dbebcbb04 0xc7baf9316df5e5d8 0x7e7e3e3ffcf8ff1b 0xfbf3f1f1ffe7c7f8

def z99 : W := mkw 0xdf5d2f2480000000 0x3efae97924000000 0x061e0e0000000008 0x0030f07000000000

def z100 : W := mkw 0x0000000120082800 0x0000000009004140 0x10003007e018e001 0x208001803f00c700

def z101 : W := mkw 0xd7f9b00000000000 0x06bfcd8000000000 0x57fff00000000000 0x02bfff8000000000

def z102 : W := mkw 0x4fe00db012000480 0x0a7f006d80900024 0xefe00ff81f001ffe 0x9f7f007fc0f800ff

def z103 : W := mkw 0xd5b1900013464000 0xc6ad8c80009a3200 0x71e1f00003ffe000 0xe38f0f80001fff00

def z104 : W := mkw 0x3f5f2f249e948786 0x11faf97924f4a43c 0x061e0e001c000708 0x0830f07000e00038

def z105 : W := mkw 0xc2e8b4b0c0000000 0x2e1745a586000000 0x00603038e0000002 0x00030181c7000000

def z106 : W := mkw 0xf7fbb0093ffefb04 0xc7bfdd8049fff7d8 0x77fff0001fffff00 0xfbbfff8000fffff8

def z107 : W := mkw 0x22eef6ffedfbfb6c 0x011777b7ff6fdfdb 0xffffffffffffffff 0xffffffffffffffff

def z108 : W := mkw 0x10174247041d0922 0x1080ba123820e849 0xf99fc1c7031f18f5 0xb7ccfe0e3818f8c7

def z109 : W := mkw 0xf7fbb4b81ff6d241 0xcfbfdda5c0ffb692 0x77fff0381fffe002 0xe3bfff81c0ffff00

def z110 : W := mkw 0xddb5dff6c0000000 0x3eedaeffb6000000 0x0981cfffe000001f 0x004c0e7fff000000

def z111 : W := mkw 0xd7ffb6249fd6c000 0xc6bffdb124feb600 0x7ffffe3fffffe01b 0xe3fffff1ffffff00

def z112 : W := mkw 0x901bb0000416c000 0x8480dd800020b600 0x101ff000001fe000 0x2080ff800000ff00

def z113 : W := mkw 0xdffffff6dfd6c000 0xfeffffffb6feb600 0x7fffffffffffe01f 0xe3ffffffffffff00

def z114 : W := mkw 0x62e004b809e01241 0x4b170025c04f0092 0x0060003800e00002 0x40030001c0070000

def z115 : W := mkw 0x6fee2fbdbff8bfc5 0x4b7f717dedffc5fe 0xfffe3ffffff8ffff 0xfffff1ffffffc7ff

def z116 : W := mkw 0xd7fdb62480000000 0x06bfedb124000000 0x5ffffe3fe000001b 0x02fffff1ff000000

def z117 : W := mkw 0x6fe00db808a01200 0x0b7f006dc0450090 0x6fe00ff81ce01f1e 0xdb7f007fc0e700f8

def z118 : W := mkw 0x0000d0db602b7868 0x00000686db015bc3 0x9801f1ffe01ff8f7 0x34c00f8fff00ffc7

def z119 : W := mkw 0xd7fbf0431fdfc820 0xc6bfdf8218fefe41 0xfffff1c71ffff8f5 0xf7ffff8e38ffffc7

def z120 : W := mkw 0x6fe00db93be83ec1 0x4b7f006dc9df41f6 0xffe03ffffff8ffff 0xffff01ffffffc7ff

def z121 : W := mkw 0xdf5d6ff6c0000000 0x3efaeb7fb6000000 0x0e1e0fffe000001f 0x0070f07fff000000

def z122 : W := mkw 0x28044f6fa0293fa6 0x1140227b7d0149fd 0x88000fffe0001fff 0x1c40007fff0000ff

def z123 : W := mkw 0x1015424600000000 0x1080aa1230000000 0x101fc00700000001 0x0080fe0038000000

def z124 : W := mkw 0x224a2429acb8bb04 0x011251214d65c5d8 0x20603038fcf8ff02 0xf9030181c7e7c7f8

def z125 : W := mkw 0x62e824b8a9e0b245 0x4b174125c54f0592 0x00603038e0e0e002 0x40030181c7070700

def z126 : W := mkw 0x9011900000064000 0x84808c8000003200 0x0001c00000070000 0x00000e0000003800

def z127 : W := mkw 0x000200000416c000 0x800010000020b600 0x00000000001fe000 0x200000000000ff00

def z128 : W := mkw 0x00a0009801601040 0x00050004c00b0082 0x0060003800e00002 0x40030001c0070000

def z129 : W := mkw 0xc2e8b00000000000 0x0617458000000000 0x0060300000000000 0x0003018000000000

def z130 : W := mkw 0x6f400db81aa016c1 0x4b7a006dc0d500b6 0x8e000ff81c001ffe 0x1c70007fc0e000ff

def z131 : W := mkw 0xdffdfff7c0090da2 0x3effefffbe00486d 0xdfffffffe0001fff 0x1effffffff0000ff

def z132 : W := mkw 0xd7fbb0000416c000 0x86bfdd800020b600 0x57fff000001fe000 0x22bfff800000ff00

def z133 : W := mkw 0x901ff246c416c000 0xb480ff923620b600 0x101ff007e01fe001 0x2080ff803f00ff00

def z134 : W := mkw 0x000200001fd6c000 0xc000100000feb600 0x200000001fffe000 0xe100000000ffff00

def z135 : W := mkw 0x0000404300090820 0x0000020218004841 0xf981c1c7031f18f5 0xb7cc0e0e3818f8c7

def z136 : W := mkw 0xddb1d942134744a2 0xd6ed8eca109a3a25 0x8181c1c0030700e4 0x040c0e0e00183807

def z137 : W := mkw 0x1d154b46120504a2 0x10e8aa5a30902825 0xdf9fcfc7030700fd 0x06fcfe7e38183807

def z138 : W := mkw 0x47e000001bc00000 0x423f000000de0000 0x67e000001fe00000 0xc33f000000ff0000

def z139 : W := mkw 0xdffdfff6dbc00000 0x7effefffb6de0000 0x7fffffffffe0001f 0xc3ffffffffff0000

def z140 : W := mkw 0xdffffff6c416c000 0xbeffffffb620b600 0x5fffffffe01fe01f 0x22ffffffff00ff00

def z141 : W := mkw 0xddb1d9d2534004c1 0x7eed8ece929a0026 0x8181c1c0030000e4 0x040c0e0e00180007

def z142 : W := mkw 0x0006424704190920 0x000032123820c849 0xff9fcfc71f1f1ffd 0xbffcfe7e38f8f8ff

def z143 : W := mkw 0x000200001e948000 0xc000100000f4a400 0x000000001c000000 0x0000000000e00000

def z144 : W := mkw 0x2d0009081be016c1 0x4168004840df00b6 0xef800fc01fe01ffc 0xdf7c007e00ff00ff

def z145 : W := mkw 0x200200093ffefb04 0xc100100049fff7d8 0x200000001fffff00 0xf900000000fffff8

def z146 : W := mkw 0x00a0909801625040 0x00050484c00b1282 0xf9e1f1f803fff8f6 0xf7cf0f8fc01fffc7

def z147 : W := mkw 0x00a0d0da41601040 0x00050686d20b0082 0xf9e1f1ffe3e018f7 0xd7cf0f8fff1f00c7

def z148 : W := mkw 0x2d000db8122016c1 0x0968006dc09100b6 0xef800ff81f001ffe 0x9f7c007fc0f800ff

def z149 : W := mkw 0xc2e8b00009c2c000 0xc6174580004e1600 0x0060300000e0e000 0x4003018000070700

def z150 : W := mkw 0x3d174b4f1ffd1fe3 0x51e8ba5a78ffe8ff 0xff9fcfc71fff1ffd 0xfffcfe7e38fff8ff

def z151 : W := mkw 0x0000000920283800 0x00000000490141c0 0x7860303fe0f8f813 0xf3c30181ff07c7c0

def z152 : W := mkw 0x62ee26bdadf8bb45 0x4b177135ed6fc5da 0x7e7e3e3ffcf8ff1b 0xfbf3f1f1ffe7c7f8

def z153 : W := mkw 0x224c262da8a8bb04 0x011261316d4545d8 0x08603e3fe0e0ff1b 0x584301f1ff0707f8

def z154 : W := mkw 0x15130001161d0da2 0x00a8980008b0e86d 0xf79fc0001f1f1fe0 0xbfbcfe0000f8f8ff

def z155 : W := mkw 0x0002000016140582 0x0000100000b0a02c 0x000000001c000700 0x0800000000e00038

def z156 : W := mkw 0x00a0d0d241434068 0x00050686920a1a03 0xd9e1f1ffe30700f7 0x06cf0f8fff183807

def z157 : W := mkw 0x0d00090012000480 0x0068004800900024 0x06000e001c000708 0x0830007000e00038

def z158 : W := mkw 0x951bb0001616c000 0x84a8dd8000b0b600 0x779ff0001f1fe000 0xa3bcff8000f8ff00

def z159 : W := mkw 0x00aef2dfe57bf96c 0x00057796ff2bdfcb 0xf9fff1ffe3fff8f7 0xf7cfff8fff1fffc7

def z160 : W := mkw 0x4fe00db000000000 0x0a7f006d80000000 0x4fe00ff80000001e 0x027f007fc0000000

def z161 : W := mkw 0x901df246c0000000 0x3480ef9236000000 0x101ff007e0000001 0x0080ff803f000000

def z162 : W := mkw 0x02ecf6f6c0000000 0x001767b7b6000000 0x5fffffffe000001f 0x02ffffffff000000

def z163 : W := mkw 0xcfe8bdb0c0000000 0x2e7f45ed86000000 0x4fe03ff8e000001e 0x027f01ffc7000000

def z164 : W := mkw 0x08a4dbdf616b7dea 0x104526defb0b5bef 0xf9e1ffffe3ffffff 0xffcf0fffff1fffff

def z165 : W := mkw 0x00060205161d0da2 0x0000301028b0e86d 0xfe1e0e071f1f1ff9 0xbff0f07038f8f8ff

def z166 : W := mkw 0x0000000000000000 0x0000000000000000 0x7060300000f8e000 0xe38301800007c700

def z167 : W := mkw 0x1d174b47161d0da2 0x10e8ba5a38b0e86d 0x8e1e0fc71c001ffd 0x1c70f07e38e000ff

def z168 : W := mkw 0x5db149d2134504e3 0x5aed8a4e909a2827 0x8181c1c0030700e4 0x040c0e0e00183807

def z169 : W := mkw 0x2240042808a01200 0x0112002140450090 0x6e600e381ce01f1a 0xdb730071c0e700f8

def z170 : W := mkw 0x224e26248c908304 0x0112713124648418 0x061e0e001c000708 0x0830f07000e00038

def z171 : W := mkw 0x02ecf6ffe16b7868 0x001767b7ff0b5bc3 0xffffffffe3fff8ff 0xf7ffffffff1fffc7

def z172 : W := mkw 0xfffbbdb81ff6d6c1 0xcfffddedc0ffb6b6 0xfffffff81ffffffe 0xffffffffc0ffffff

def z173 : W := mkw 0x00a0d0d3600b6828 0x000506869b005b41 0x59e1f1ffe01fe017 0x22cf0f8fff00ff00

def z174 : W := mkw 0xd75b20001e948000 0xc6bad90000f4a400 0x767e30001cf8e000 0xe3b3f18000e7c700

def z175 : W := mkw 0x901bb0001fd6c000 0xc480dd8000feb600 0x301ff0001fffe000 0xe180ff8000ffff00

def z176 : W := mkw 0x6fe00db01a800681 0x4b7f006d80d40034 0x4fe00ff81c00071e 0x0a7f007fc0e00038

def z177 : W := mkw 0xd2fdf6f6c0000000 0x3e97efb7b6000000 0x107ff03fe0000003 0x0083ff81ff000000

def z178 : W := mkw 0x28000db8002016c1 0x0940006dc00100b6 0x88000ff800001ffe 0x1c40007fc00000ff

def z179 : W := mkw 0xdffdfff6c0000000 0x3effefffb6000000 0x079fcfc00000000c 0x003cfe7e00000000

def z180 : W := mkw 0x00a290001fd6c000 0xc005148000feb600 0x71e1f0001fffe000 0xe38f0f8000ffff00

def z181 : W := mkw 0xefe8bdb81be2d6c1 0xcf7f45edc0df16b6 0xefe03ff81fe0fffe 0xdf7f01ffc0ff07ff

def z182 : W := mkw 0x2000000808a01200 0x0100000040450090 0x200000001ce01f00 0xd900000000e700f8

def z183 : W := mkw 0xddb1d9d240000000 0x3eed8ece92000000 0x0181c1c000000004 0x000c0e0e00000000

def z184 : W := mkw 0x200200092cb8bb04 0x010010004965c5d8 0x7860303ffcf8ff13 0xfbc30181ffe7c7f8

def z185 : W := mkw 0xfffffffffebdbfa6 0x3ffffffffff5edfd 0xffffffffffffffff 0xffffffffffffffff

def z186 : W := mkw 0xdffbf9421fd7c4a2 0xd6ffdfca10febe25 0xf7fff1c01fffe0e4 0xe7bfff8e00ffff07

def z187 : W := mkw 0x4da00990134004c1 0x4a6d004c809a0026 0xef800fc01f001ffc 0x9f7c007e00f800ff

def z188 : W := mkw 0xdffffff7d61d0da2 0x3effffffbeb0e86d 0xffffffffff1f1fff 0xbffffffffff8f8ff

def z189 : W := mkw 0x224204292cb8bb04 0x011210214965c5d8 0x6e600e381cf8ff1a 0xfb730071c0e7c7f8

def z190 : W := mkw 0xdf5f2f249e948000 0xfefaf97924f4a400 0x061e0e001c000008 0x0030f07000e00000

def z191 : W := mkw 0xd7ffb2051fdec900 0xc6bffd9028fef648 0x7ffffe071fffff19 0xfbfffff038fffff8

def z192 : W := mkw 0x6fec2fbc9be016c1 0x4b7f617de4df00b6 0xfffe3fffffe01fff 0xdffff1ffffff00ff

def z193 : W := mkw 0xd5b390001fd6c000 0xc6ad9c8000feb600 0x2181c0001fffe000 0xe10c0e0000ffff00

def z194 : W := mkw 0xd2fbb0000dd6c000 0xc697dd80006eb600 0x107ff00000ffe000 0x6083ff800007ff00

def z195 : W := mkw 0xd5bbb0001756c000 0xc6addd8000bab600 0x119ff000031fe000 0x208cff800018ff00

def z196 : W := mkw 0x08044bdf60293dea 0x1040225efb0149ef 0x88000fffe0001fff 0x1c40007fff0000ff

def z197 : W := mkw 0x0002000004100000 0x0000100000208000 0x761e00001c180000 0xa3b0f00000e0c000

def z198 : W := mkw 0x0d00090012000480 0x0068004800900024 0x818001c0030000e4 0x040c000e00180007

def z199 : W := mkw 0x0006020504180900 0x000030102820c048 0x101e000700180001 0x2080f0003800c000

def z200 : W := mkw 0x9d1dfb46c0000000 0x34e8efda36000000 0x5f9fffc7e000001d 0x02fcfffe3f000000

def z201 : W := mkw 0x15170205161c0900 0x00a8b81028b0e048 0x7f9fce071f1f1f19 0xbbfcfe7038f8f8f8

def z202 : W := mkw 0x000040db60293868 0x00000206db0149c3 0xf86031ffe0f8f8f7 0xf7c3018fff07c7c7

def z203 : W := mkw 0xdffdffffe16b7868 0x3effefffff0b5bc3 0xffffffffe3fff8ff 0xf7ffffffff1fffc7

def z204 : W := mkw 0x1d174b4f377f7dea 0x10e8ba5a79bbfbef 0xff9fcfc71ffffffd 0xfffcfe7e38ffffff

def z205 : W := mkw 0x375f262dbebcbb04 0x01baf9316df5e5d8 0x7ffffe3fffffff1b 0xfbfffff1fffffff8

def z206 : W := mkw 0x7ff30db81ff416c1 0x4bff986dc0ffa0b6 0xffffcff81fff1ffe 0xfffffe7fc0fff8ff

def z207 : W := mkw 0xfffbfdfb7ffffee9 0xcfffdfefdbfffff7 0xffffffffffffffff 0xffffffffffffffff

def z208 : W := mkw 0x00a0d0db616b7868 0x00050686db0b5bc3 0x1061f03fe0ffe003 0x60830f81ff07ff00

def z209 : W := mkw 0x6fe20db81ff6d6c1 0xcb7f106dc0ffb6b6 0xefe00ff81ffffffe 0xff7f007fc0ffffff

def z210 : W := mkw 0x0000000012000480 0x0000000000900024 0xa00000001f001fe0 0x9d00000000f800ff

def z211 : W := mkw 0x0800090000000480 0x0040004800000024 0x88000fc000001ffc 0x1c40007e000000ff

def z212 : W := mkw 0x6240042008800201 0x4b12002100440010 0x0000000000000000 0x0000000000000000

def z213 : W := mkw 0x7fff6fffbffdbfe7 0x5bfffb7ffdffedff 0xffffffffffffffff 0xffffffffffffffff

def z214 : W := mkw 0xfffffffedff6d6c1 0xfffffffff6ffb6b6 0xffffffffffffffff 0xffffffffffffffff

def z215 : W := mkw 0x0000d043600b6828 0x000006821b005b41 0x1001f007e01fe001 0x20800f803f00ff00

def z216 : W := mkw 0x224e262dacb8bb04 0x011271316d65c5d8 0x0e1e0e3ffc001f1b 0x1870f071ffe000f8

def z217 : W := mkw 0xc2ecb6b4c0000000 0x2e1765b5a6000000 0x5e7e3e3fe000001b 0x02f3f1f1ff000000

def z218 : W := mkw 0x0d044b4712090da2 0x1068225a3890486d 0xef800fc71f001ffd 0x9f7c007e38f800ff

def z219 : W := mkw 0x08040f2480000000 0x3840207924000000 0x00000e0000000008 0x0000007000000000

def z220 : W := mkw 0xd759200000000000 0x06bac90000000000 0x061e000000000000 0x0030f00000000000

def z221 : W := mkw 0xd7f9b00001424000 0x06bfcd80000a1200 0x77fff00003ffe000 0xe3bfff80001fff00

def z222 : W := mkw 0xdffffff7c4180900 0x3effffffbe20c048 0x7ffffffffc181f1f 0xbbffffffffe0c0f8

def z223 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z224 : W := mkw 0x0000404b216b7868 0x00000202590b5bc3 0xf981c1c703fff8f5 0xf7cc0e0e381fffc7

def z225 : W := mkw 0xdff1ddf240000000 0x3eff8eef92000000 0x4fe1cff80000001e 0x027f0e7fc0000000

def z226 : W := mkw 0x0000404200010020 0x0000020210000801 0x8181c1c0030700e4 0x040c0e0e00183807

def z227 : W := mkw 0xffffffffecb8bb04 0x3fffffffff65c5d8 0x7ffffffffcf8ff1f 0xfbffffffffe7c7f8

def z228 : W := mkw 0x224e262dacb8bb04 0x011271316d65c5d8 0x107e303fe0f8e003 0x6083f181ff07c700

def z229 : W := mkw 0x9019b00000000000 0x0480cd8000000000 0x101ff00000000000 0x0080ff8000000000

def z230 : W := mkw 0xdffdfff7e00b6828 0x3effefffbf005b41 0x5fffffffe01fe01f 0x22ffffffff00ff00

def z231 : W := mkw 0x1db7dbd7561d0da2 0x10edbedebab0e86d 0xffffffffff1f1fff 0xbffffffffff8f8ff

def z232 : W := mkw 0x8008b0000002c000 0x8400458000001600 0x000030000000e000 0x0000018000000700

def z233 : W := mkw 0x00a09009216b7868 0x00050480490b5bc3 0xf1e1f00003fff8e0 0xf78f0f80001fffc7

def z234 : W := mkw 0x0000404b20293820 0x00000202590149c1 0xf9e1f1ffe3fff8f7 0xf7cf0f8fff1fffc7

def z235 : W := mkw 0x175b20001e948000 0x00bad90000f4a400 0x77fff0001fffe000 0xe3bfff8000ffff00

def z236 : W := mkw 0xc2e8f0db69ebf868 0xc6174786db4f5fc3 0xf9e1f1ffe3fff8f7 0xf7cf0f8fff1fffc7

def z237 : W := mkw 0xdffd2fb480000000 0x3effe97da4000000 0x4ffe0ff80000001e 0x027ff07fc0000000

def z238 : W := mkw 0x8008b000c0000000 0x2400458006000000 0x00003000e0000000 0x0000018007000000

def z239 : W := mkw 0xdffffb471fdfcda2 0xd6ffffda38fefe6d 0xffffffc71ffffffd 0xfffffffe38ffffff

def z240 : W := mkw 0xd7fbf0d25fd7c068 0xc6bfdf8692febe03 0xf7fff1c01fffe0e4 0xe7bfff8e00ffff07

def z241 : W := mkw 0xff5f2f2dacb8bb04 0x3ffaf9796d65c5d8 0x7e7e3e3ffcf8ff1b 0xfbf3f1f1ffe7c7f8

def z242 : W := mkw 0x15b3d0db777f7868 0x00ad9e86dbbbfbc3 0xfffff1fffffff8f7 0xf7ffff8fffffffc7

def z243 : W := mkw 0xdffdfb4600000000 0x16ffefda30000000 0x5fffffc70000001d 0x02fffffe38000000

def z244 : W := mkw 0x62e004b81be016c1 0x4b170025c0df00b6 0xa06000381fe01fe2 0xdd030001c0ff00ff

def z245 : W := mkw 0x6da00db8136016c1 0x4b6d006dc09b00b6 0x89800ff803001ffe 0x1c4c007fc01800ff

def z246 : W := mkw 0x6da009981be016c1 0x4b6d004cc0df00b6 0xa18001c01fe01fe4 0xdd0c000e00ff00ff

def z247 : W := mkw 0xfff9bdb81be016c1 0x4fffcdedc0df00b6 0xfffffff81fe01ffe 0xdfffffffc0ff00ff

def z248 : W := mkw 0x0006020d24383900 0x000030106921c1c8 0x7e7e3e3ffcf8ff1b 0xfbf3f1f1ffe7c7f8

def z249 : W := mkw 0xefe8bdb8dbe016c1 0x6f7f45edc6df00b6 0xefe03ff8ffe01ffe 0xdf7f01ffc7ff00ff

def z250 : W := mkw 0x3f574f6f1ebd1fa2 0x11faba7b78f5e8fd 0xffffcfff1fff1fff 0xfffffe7ff8fff8ff

def z251 : W := mkw 0x20a0d0db7beb7ee9 0x41050686dbdf5bf7 0xf9e1f1fffffffff7 0xffcf0f8fffffffff

def z252 : W := mkw 0x6fe04dfb1be91ee1 0x4b7f026fd8df48f7 0xffe1cfff1fff1fff 0xffff0e7ff8fff8ff

def z253 : W := mkw 0xf7ffb6249fd6c304 0xc7bffdb124feb618 0x77fffe001fffe708 0xebbffff000ffff38

def z254 : W := mkw 0x0000000100090820 0x0000000008004841 0xa0000000031f18e0 0xb50000000018f8c7

def z255 : W := mkw 0x6fe60fbd1ff81fc1 0x4b7f307de8ffc0fe 0xfffe0fff1ff81fff 0xfffff07ff8ffc0ff

def z256 : W := mkw 0x0500000012000000 0x0028000000900000 0x678000001f000000 0x833c000000f80000

def z257 : W := mkw 0x000a200004108000 0x0000510000208400 0x101e30000018e000 0x2080f1800000c700

def z258 : W := mkw 0x0004062480000000 0x0000203124000000 0x08000e3fe000001b 0x00400071ff000000

def z259 : W := mkw 0x2244062da8a83b04 0x011220316d4541d8 0x6e600e3ffce01f1b 0xdb730071ffe700f8

def z260 : W := mkw 0x0da00998136014c0 0x006d004cc09b00a6 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z261 : W := mkw 0x0000900060026008 0x0000048003001300 0x00003000e000e000 0x0000018007000700

def z262 : W := mkw 0xdffdfffec1601040 0x3effeffff60b0082 0xffffffffe3e018ff 0xd7ffffffff1f00c7

def z263 : W := mkw 0x6fe0ddfb7beb7ee9 0x4b7f06efdbdf5bf7 0xffe1ffffffffffff 0xffff0fffffffffff

def z264 : W := mkw 0x62e004b809e01241 0x4b170025c04f0092 0x6e600e381ce01f1a 0xdb730071c0e700f8

def z265 : W := mkw 0x0da0d9db736b7ce8 0x006d06cedb9b5be7 0xffe1ffffffffffff 0xffff0fffffffffff

def z266 : W := mkw 0x224e262dbebdbfa6 0x011271316df5edfd 0xfe7e3e3ffffffffb 0xfff3f1f1ffffffff

def z267 : W := mkw 0xdffbb9901fd6c4c1 0xceffddcc80feb626 0xf7fff1c01fffe0e4 0xe7bfff8e00ffff07

def z268 : W := mkw 0x4da00998136014c1 0x4a6d004cc09b00a6 0xe9e001f803e018f6 0xd74f000fc01f00c7

def z269 : W := mkw 0x4f400d2000000000 0x0a7a006900000000 0x06000e0000000008 0x0030007000000000

def z270 : W := mkw 0x08044fffe0293868 0x3840227fff0149c3 0x88000fffe00018ff 0x1440007fff0000c7

def z271 : W := mkw 0x00a2d0db777f7dea 0x00051686dbbbfbef 0xf9e1f1fffffffff7 0xffcf0f8fffffffff

def z272 : W := mkw 0x28a00db8016016c1 0x0945006dc00b00b6 0xe9e00ff803e01ffe 0xdf4f007fc01f00ff

def z273 : W := mkw 0x2246062d0cb81b00 0x011230316865c0d8 0x7e7e0e3f1cf81f1b 0xfbf3f071f8e7c0f8

def z274 : W := mkw 0x0d060b0516180d80 0x0068305828b0c06c 0xff9e0fc71f181ffd 0xbffcf07e38f8c0ff

def z275 : W := mkw 0xddb1d9db616b7868 0x3eed8ecedb0b5bc3 0xf9e1f1ffe3fff8f7 0xf7cf0f8fff1fffc7

def z276 : W := mkw 0xdff9bdb000000000 0x0effcded80000000 0x5ffffff80000001e 0x02ffffffc0000000

def z277 : W := mkw 0x4fe009001bc00480 0x427f004800de0024 0xefe00fc01fe01ffc 0xdf7f007e00ff00ff

def z278 : W := mkw 0x200200000c908304 0x0100100000648418 0x000000001c000700 0x0800000000e00038

def z279 : W := mkw 0x0004424700090922 0x1000221238004849 0x0000000700000001 0x0000000038000000

def z280 : W := mkw 0x2240042008800200 0x0112002100440010 0x06000e001c000708 0x0830007000e00038

def z281 : W := mkw 0xdffdfff6d2000480 0x3effefffb6900024 0xffffffffff001fff 0x9ffffffffff800ff

def z282 : W := mkw 0x1db5dbd640000000 0x10edaedeb2000000 0x5fffffffe000001f 0x02ffffffff000000

def z283 : W := mkw 0x5ff74ff7161d0da2 0x1affba7fb8b0e86d 0xffffcfff1f1f1fff 0xbffffe7ff8f8f8ff

def z284 : W := mkw 0x2a4e6fffecb8bb04 0x3952737fff65c5d8 0x7e7e3ffffcf8ff1f 0xfbf3f1ffffe7c7f8

def z285 : W := mkw 0x1d170b0416140582 0x10e8b85820b0a02c 0xef9e0fc01f001ffc 0x9f7cf07e00f800ff

def z286 : W := mkw 0x325f666facbdbb26 0x1192fb337d65edd9 0x7e7ffe3ffcffff1b 0xfbf3fff1ffe7fff8

def z287 : W := mkw 0x200004b800201241 0x09000025c0010092 0x0000003800000002 0x00000001c0000000

def z288 : W := mkw 0x45a0000013400000 0x422d0000009a0000 0x0180000003000000 0x000c000000180000

def z289 : W := mkw 0x224e262dadfbfb6c 0x011271316d6fdfdb 0xfe7e3e3ffffffffb 0xfff3f1f1ffffffff

def z290 : W := mkw 0x200e220dacb8bb04 0x010071106d65c5d8 0x301e3007fcf8ff01 0xf980f1803fe7c7f8

def z291 : W := mkw 0x08064b47161d0da2 0x1040325a38b0e86d 0xa8000fc71f1f1ffd 0xbd40007e38f8f8ff

def z292 : W := mkw 0xfffdfffffbeb7ee9 0x7fffefffffdf5bf7 0xffffffffffffffff 0xffffffffffffffff

def z293 : W := mkw 0x224e262c8cb09304 0x0112713164658498 0x6e7e0e381ce01f1a 0xdb73f071c0e700f8

def z294 : W := mkw 0xfffdfffec9e01241 0x7fffeffff64f0092 0x5fffffffe0e0001f 0x42ffffffff070000

def z295 : W := mkw 0x00a0d0d3414b4868 0x000506869a0a5a43 0xf981c1c7031f18f5 0xb7cc0e0e3818f8c7

def z296 : W := mkw 0x67e004281be01200 0x433f002140df0090 0x6fe00e381fe01f1a 0xdb7f0071c0ff00f8

def z297 : W := mkw 0xd7f9b00013464000 0xc6bfcd80009a3200 0x57fff00003070000 0x02bfff8000183800

def z298 : W := mkw 0xfff1ddfa5be016c1 0x7fff8eefd2df00b6 0xefe1cff81fe01ffe 0xdf7f0e7fc0ff00ff

def z299 : W := mkw 0x1db1d9d2534744ea 0x10ed8ece929a3a27 0x8181c1c0030700e4 0x040c0e0e00183807

def z300 : W := mkw 0x6f400d201a800681 0x4b7a006900d40034 0xef800fc01f001ffc 0x9f7c007e00f800ff

def z301 : W := mkw 0x00a0909861627048 0x00050484c30b1382 0xe9e031f8e3e0f8f6 0xd74f018fc71f07c7

def z302 : W := mkw 0xffffffffdffd1fe3 0x7ffffffffeffe8ff 0xffffffffffff1fff 0xfffffffffffff8ff

def z303 : W := mkw 0x4fec2fb480000000 0x0a7f617da4000000 0x5ffe3fffe000001f 0x02fff1ffff000000

def z304 : W := mkw 0x00a0d0d340090820 0x000506869a004841 0xf9e1f1ffe31f18f7 0xb7cf0f8fff18f8c7

def z305 : W := mkw 0xd7ffb205bfdee904 0xc6bffd902dfef748 0x77fff007ffffe001 0xe3bfff803fffff00

def z306 : W := mkw 0xd7fbb0001e948000 0xc6bfdd8000f4a400 0x57fff0001c000000 0x02bfff8000e00000

def z307 : W := mkw 0x901ff247c41d0922 0x3480ff923e20e849 0x101ff007e01f0001 0x2080ff803f00f800

def z308 : W := mkw 0xfffffffffff8bfc5 0x7fffffffffffc5fe 0xfffffffffff8ffff 0xffffffffffffc7ff

def z309 : W := mkw 0x1d154b4612000480 0x10e8aa5a30900024 0xff9fcfc71f001ffd 0x9ffcfe7e38f800ff

def z310 : W := mkw 0x0000000000000000 0x0000000000000000 0xe98001c0030018f4 0x974c000e001800c7

def z311 : W := mkw 0x62e0d4fb69eb7a69 0x4b1706a7db4f5bd3 0xf9e1f1ffe3fff8f7 0xf7cf0f8fff1fffc7

def z312 : W := mkw 0xc2e8b09869e2f048 0xc6174584c34f1782 0x00603038e0e0e002 0x40030181c7070700

def z313 : W := mkw 0x1d154b4700090820 0x10e8aa5a38004841 0xff9fcfc7031f18fd 0xb7fcfe7e3818f8c7

def z314 : W := mkw 0xdffffff6d6140000 0x3effffffb6b0a000 0x7fffffffff1f001f 0xa3fffffffff8f800

def z315 : W := mkw 0x08044ff7c0090da2 0x3840227fbe00486d 0x88000fffe0001fff 0x1c40007fff0000ff

def z316 : W := mkw 0xf7fbb4281ff6d200 0xc7bfdda140ffb690 0x7ffffe381fffff1a 0xfbfffff1c0fffff8

def z317 : W := mkw 0x90bdf2d6c0000000 0x3485ef96b6000000 0x59fff1ffe0000017 0x02cfff8fff000000

def z318 : W := mkw 0xc2e8f4fbe16b7868 0x2e1747a7df0b5bc3 0xf9e1f1ffe3fff8f7 0xf7cf0f8fff1fffc7

def z319 : W := mkw 0x1db5dbdf616b7868 0x10edaedefb0b5bc3 0xffffffffe3fff8ff 0xf7ffffffff1fffc7

def z320 : W := mkw 0x2006020d2cb8bb04 0x010030106965c5d8 0x7e1e0e071cf8ff19 0xfbf0f07038e7c7f8

def z321 : W := mkw 0x00a0d0db60283800 0x00050686db0141c0 0x79e1f1ffe0f8f817 0xf3cf0f8fff07c7c0

def z322 : W := mkw 0x0248200008808000 0x0012410000440400 0x0060300000e0e000 0x4003018000070700

def z323 : W := mkw 0x7ff54ffe1be016c1 0x5bffaa7ff0df00b6 0xffffcfff1fe01fff 0xdffffe7ff8ff00ff

def z324 : W := mkw 0x1d174ff7d61d0da2 0x38e8ba7fbeb0e86d 0xff9fcfffff1f1fff 0xbffcfe7ffff8f8ff

def z325 : W := mkw 0x08000db000000000 0x0840006d80000000 0x08000ff80000001e 0x0040007fc0000000

def z326 : W := mkw 0xb25fb62dacbefb04 0x8592fdb16d65f7d8 0x7e7ffe3ffcffff1b 0xfbf3fff1ffe7fff8

def z327 : W := mkw 0xd7f9b4b0c0000000 0x2ebfcda586000000 0x57fff038e0000002 0x02bfff81c7000000

def z328 : W := mkw 0xf7fbb0081ff6d6c1 0xc7bfdd8040ffb6b6 0xf7fff0001fffffe0 0xffbfff8000ffffff

def z329 : W := mkw 0xdfffbf249fd6c000 0xfefffdf924feb600 0x77fffe001fffe008 0xe3bffff000ffff00

def z330 : W := mkw 0x47e0000000000000 0x023f000000000000 0x47e0000000000000 0x023f000000000000

def z331 : W := mkw 0x6fe44ffedbe016c1 0x7b7f227ff6df00b6 0xefe00fffffe01fff 0xdf7f007fffff00ff

def z332 : W := mkw 0x200000001a800681 0x4100000000d40034 0x000000001c000700 0x0800000000e00038

def z333 : W := mkw 0x0000000920293868 0x00000000490149c3 0x80000000000018e0 0x14000000000000c7

def z334 : W := mkw 0x00082000a000a004 0x0000410005000500 0x00003000e000e000 0x0000018007000700

def z335 : W := mkw 0x2240042928a83a00 0x01120021494541d0 0x7e603e3ffcf8ff1b 0xfbf301f1ffe7c7f8

def z336 : W := mkw 0xddb7dbd7561d0da2 0x3eedbedebab0e86d 0xff9fcfc71f1f1ffd 0xbffcfe7e38f8f8ff

def z337 : W := mkw 0x4fe0ddfb616b7868 0x0a7f06efdb0b5bc3 0xffe1ffffe3fff8ff 0xf7ff0fffff1fffc7

def z338 : W := mkw 0x1d170b0416140582 0x10e8b85820b0a02c 0x779fce001f1f0708 0xabbcfe7000f8f838

def z339 : W := mkw 0xdffbb9001fd6c480 0xc6ffddc800feb624 0xffffffc01ffffffc 0xfffffffe00ffffff

def z340 : W := mkw 0x4fe44ff6c0000000 0x3a7f227fb6000000 0x4fe00fffe000001f 0x027f007fff000000

def z341 : W := mkw 0x22e004b809e01240 0x01170025c04f0092 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z342 : W := mkw 0x22ee26bdadf8bb44 0x01177135ed6fc5da 0xfffe3ffffff8ffff 0xfffff1ffffffc7ff

def z343 : W := mkw 0xdffdfff6d34004c1 0x7effefffb69a0026 0xdfffffffe30000ff 0x06ffffffff180007

def z344 : W := mkw 0x024e2625a418a904 0x001271312d20c548 0x5e7e3e3fe018e01b 0x22f3f1f1ff00c700

def z345 : W := mkw 0x0000404200000000 0x0000020210000000 0x5981c1c700000015 0x02cc0e0e38000000

def z346 : W := mkw 0x7ff70fbc1ff417c3 0x5bffb87de0ffa0be 0xeffe0ff81fe01ffe 0xdf7ff07fc0ff00ff

def z347 : W := mkw 0x4fe00db01bc00000 0x4a7f006d80de0000 0x6fe00ff81fe0001e 0xc37f007fc0ff0000

def z348 : W := mkw 0xffffffffedfbfb6c 0x3fffffffff6fdfdb 0xffffffffffffffff 0xffffffffffffffff

def z349 : W := mkw 0x224e26248c908304 0x0112713124648418 0x5e7e3e3ffc00071b 0x0af3f1f1ffe00038

def z350 : W := mkw 0x1d11494200000000 0x10e88a4a10000000 0x0181c1c000000004 0x000c0e0e00000000

def z351 : W := mkw 0x901ff247041fc922 0x9480ff923820fe49 0x101ff007001fe001 0x2080ff803800ff00

def z352 : W := mkw 0x1f5f6f67961d0da2 0x10fafb7b3cb0e86d 0xffffffffff1f1fff 0xbffffffffff8f8ff

def z353 : W := mkw 0xdf5d2f2480000000 0x3efae97924000000 0x5e7e3e3fe000001b 0x02f3f1f1ff000000

def z354 : W := mkw 0x0002000104180900 0x000010000820c048 0x200000001c181f00 0xb900000000e0c0f8

def z355 : W := mkw 0xfffdfffee8a0b204 0x3fffeffff7450590 0x5fffffffe0e0e01f 0x42ffffffff070700

def z356 : W := mkw 0xb25ff66fecb8bb04 0x3592ffb37f65c5d8 0x7e7ffe3ffcf8ff1b 0xfbf3fff1ffe7c7f8

def z357 : W := mkw 0x224a20092cb8bb04 0x011251004965c5d8 0x767e30001cf8ff00 0xfbb3f18000e7c7f8

def z358 : W := mkw 0xc2e8f4f2c0000000 0x2e1747a796000000 0x59e1f1ffe0000017 0x02cf0f8fff000000

def z359 : W := mkw 0x200446ffe0293b6c 0x01002237ff0149db 0x88000fffe0001fff 0x1c40007fff0000ff

def z360 : W := mkw 0x00a0900000000000 0x0005048000000000 0x51e1f00000000000 0x028f0f8000000000

def z361 : W := mkw 0x1db1d9db736f7cea 0x10ed8ecedb9b7be7 0xf9e1f1ffe3fff8f7 0xf7cf0f8fff1fffc7

def z362 : W := mkw 0x22482428a8a0b204 0x0112412145450590 0x6e603e38fce0ff1a 0xdb7301f1c7e707f8

def z363 : W := mkw 0x9011d04240000000 0x34808e8212000000 0x0001c00000000000 0x00000e0000000000

def z364 : W := mkw 0xdffdfff7c0090820 0x3effefffbe004841 0xffffffffe31f18ff 0xb7ffffffff18f8c7

def z365 : W := mkw 0xd7fb20001fd48000 0xc6bfd90000fea400 0x67fe00001fe00000 0xc33ff00000ff0000

def z366 : W := mkw 0xe2e8b4b8e8a0b204 0x2f1745a5c7450590 0x00603038e0e0e002 0x40030181c7070700

def z367 : W := mkw 0x7f574f671e9d0fa3 0x5bfaba7b38f4e87d 0xff9fcfc71f1f1ffd 0xbffcfe7e38f8f8ff

def z368 : W := mkw 0x200200093ff8bfc5 0x4100100049ffc5fe 0xa00000001ff8ffe0 0xfd00000000ffc7ff

def z369 : W := mkw 0xdf5f2b041e948582 0xd6faf95820f4a42c 0x061e0e001c000708 0x0830f07000e00038

def z370 : W := mkw 0x6fe00db81be016c1 0x4b7f006dc0df00b6 0x06600e381ce0070a 0x48330071c0e70038

def z371 : W := mkw 0x02eab0000dd2c000 0x00175580006e9600 0x77fff0001fffe000 0xe3bfff8000ffff00

def z372 : W := mkw 0x5db74bd7175d0de3 0x5aedba5eb8bae86f 0xff9fcfc71f1f1ffd 0xbffcfe7e38f8f8ff

def z373 : W := mkw 0x6fe09db81be256c1 0x4b7f04edc0df12b6 0xffe1fff81ffffffe 0xffff0fffc0ffffff

def z374 : W := mkw 0xdff9fdf2c0000000 0x3effcfef96000000 0x01e1f1f8e0000006 0x000f0f8fc7000000

def z375 : W := mkw 0x0000404300090820 0x0000020218004841 0x1001c007001f0001 0x20800e003800f800

def z376 : W := mkw 0x224a24280cb09200 0x0112512140658490 0x7e7e3e381cf8ff1a 0xfbf3f1f1c0e7c7f8

def z377 : W := mkw 0x0000000100080800 0x0000000008004040 0x7800000700181811 0xb3c000003800c0c0

def z378 : W := mkw 0x101f6247a41da926 0x1080fb123d20ed49 0x101ff007e01fe001 0x2080ff803f00ff00

def z379 : W := mkw 0x0000000000000000 0x0000000000000000 0x6e000e001c001f18 0x9b70007000e000f8

def z380 : W := mkw 0x0004020400000000 0x0000201020000000 0x5e1e0e0700000019 0x02f0f07038000000

def z381 : W := mkw 0x200200093ebdbfa6 0x0100100049f5edfd 0xa00000001fffffe0 0xfd00000000ffffff

def z382 : W := mkw 0xddb5dbd640000000 0x3eedaedeb2000000 0x5f9fcfc70000001d 0x02fcfe7e38000000

def z383 : W := mkw 0xddb1d9d2520504a2 0x3eed8ece92902825 0x8181c1c0030700e4 0x040c0e0e00183807

def z384 : W := mkw 0x67ee262dbff8bb04 0x433f71316dffc5d8 0x7ffe3e3ffff8ff1b 0xfbfff1f1ffffc7f8

def z385 : W := mkw 0x200000093beb7ee9 0x4100000049df5bf7 0xa00000001fffffe0 0xfd00000000ffffff

def z386 : W := mkw 0x15134043161d0820 0x00a89a0218b0e841 0xff9fc1c71f1f18f5 0xb7fcfe0e38f8f8c7

def z387 : W := mkw 0x2000000920283b04 0x01000000490141d8 0x0000000000001f00 0x18000000000000f8

def z388 : W := mkw 0x90bdf2dfe16b7868 0x3485ef96ff0b5bc3 0xf9fff1ffe3fff8f7 0xf7cfff8fff1fffc7

def z389 : W := mkw 0xdffbbdb01fd6c000 0xceffdded80feb600 0x7ffffff81fffe01e 0xe3ffffffc0ffff00

def z390 : W := mkw 0x00a0d0db60293868 0x00050686db0149c3 0xd9e1f1ffe00018f7 0x16cf0f8fff0000c7

def z391 : W := mkw 0xc2e8b4b8e1627048 0x2e1745a5c70b1382 0x00603038e0e0e002 0x40030181c7070700

def z392 : W := mkw 0x28040fbda0283fc5 0x0940207ded0141fe 0x88000fffe0001fff 0x1c40007fff0000ff

def z393 : W := mkw 0x7ff7dfff7fff7feb 0x5bffbefffbfffbff 0xffffffffffffffff 0xffffffffffffffff

def z394 : W := mkw 0x000040db60293868 0x00000206db0149c3 0xf981c1ffe31f18f7 0xb7cc0e0fff18f8c7

def z395 : W := mkw 0x151300001fd6c000 0xc0a8980000feb600 0x779fc0001fffe000 0xe3bcfe0000ffff00

def z396 : W := mkw 0x90bbb0000556c000 0x8485dd80002ab600 0x71fff00003ffe000 0xe38fff80001fff00

def z397 : W := mkw 0x1f5d6f6680000000 0x10faeb7b34000000 0x5fffffffe000001f 0x02ffffffff000000

def z398 : W := mkw 0x0000000100090da2 0x000000000800486d 0x8000000000001fe0 0x1c000000000000ff

def z399 : W := mkw 0xdfffbb041fd6c582 0xd6fffdd820feb62c 0x77fffe001fffe708 0xebbffff000ffff38

def z400 : W := mkw 0xc7e8b0001bc2c000 0xc63f458000de1600 0x67e030001fe0e000 0xc33f018000ff0700

def z401 : W := mkw 0x2000042800201200 0x0100002140010090 0x08000e3800001f1a 0x18400071c00000f8

def z402 : W := mkw 0xd7fbb4b0dfd6c000 0xeebfdda586feb600 0x77fff038ffffe002 0xe3bfff81c7ffff00

def z403 : W := mkw 0x2000000828a0b204 0x0100000041450590 0x0000000000e0e000 0x4000000000070700

def z404 : W := mkw 0xe2e8b428a9e2f204 0xc71745a1454f1790 0x00603038e0e0e002 0x40030181c7070700

def z405 : W := mkw 0x1d154b4700090da2 0x10e8aa5a3800486d 0xdf9fcfc700001ffd 0x1efcfe7e380000ff

def z406 : W := mkw 0x00a0900001424000 0x00050480000a1200 0x0060300000e0e000 0x4003018000070700

def z407 : W := mkw 0xd75b20001e948000 0xc6bad90000f4a400 0x779fc0001f1f0000 0xa3bcfe0000f8f800

def z408 : W := mkw 0x2248242088808204 0x0112412104440410 0x0000000000000000 0x0000000000000000

def z409 : W := mkw 0x0000000001424000 0x00000000000a1200 0x2000000003ffe000 0xe1000000001fff00

def z410 : W := mkw 0x0000000920283800 0x00000000490141c0 0x2000000000f8f800 0xf10000000007c7c0

def z411 : W := mkw 0xdffdfff6c1424000 0x3effefffb60a1200 0x7fffffffe3ffe01f 0xe3ffffffff1fff00

def z412 : W := mkw 0x28000db81be016c1 0x4940006dc0df00b6 0xa8000ff81fe01ffe 0xdd40007fc0ff00ff

def z413 : W := mkw 0x1d150b0400000000 0x10e8a85820000000 0x061e0e0000000008 0x0030f07000000000

def z414 : W := mkw 0x00a0d0da61637068 0x00050686d30b1b83 0x81e1f1f8e3e7e0e6 0x440f0f8fc71f3f07

def z415 : W := mkw 0x6fe20db93ff8bfc5 0x4b7f106dc9ffc5fe 0xefe00ff81ff8fffe 0xff7f007fc0ffc7ff

def z416 : W := mkw 0x1017d247641f692a 0x1080be923b20fb49 0x101ff007e01fe001 0x2080ff803f00ff00

def z417 : W := mkw 0xfff19db81be656c1 0xcfff8cedc0df32b6 0xefe1cff81fe71ffe 0xdf7f0e7fc0ff38ff

def z418 : W := mkw 0x000000001bc00000 0x4000000000de0000 0x200000001fe00000 0xc100000000ff0000

def z419 : W := mkw 0x1d174b47161d0da2 0x10e8ba5a38b0e86d 0x161fce071c1f0709 0x28b0fe7038e0f838

def z420 : W := mkw 0x47e000981be01040 0x423f0004c0df0082 0xefe001f81fe018f6 0xd77f000fc0ff00c7

def z421 : W := mkw 0x1011404200050022 0x10808a0210002801 0x0001c00000070000 0x00000e0000003800

def z422 : W := mkw 0x224c262c88a01200 0x0112613164450090 0x7e7e3e3ffce01f1b 0xdbf3f1f1ffe700f8

def z423 : W := mkw 0x00a0d0db616b7868 0x00050686db0b5bc3 0x886031ffe0e0f8f7 0x5443018fff0707c7

def z424 : W := mkw 0x00040205a0082904 0x000020102d004148 0x00000007e0000001 0x000000003f000000

def z425 : W := mkw 0xd5b3900017564000 0xc6ad9c8000bab200 0x779fc0001f1f0000 0xa3bcfe0000f8f800

def z426 : W := mkw 0xd7fff2471fdfc922 0xd6bfff9238fefe49 0x77fff0071fffe001 0xe3bfff8038ffff00

def z427 : W := mkw 0x1511000012040000 0x00a8880000902000 0x0181c00003070000 0x000c0e0000183800

def z428 : W := mkw 0xdf5f2f2496140582 0x3efaf97924b0a02c 0x061e0e001c000708 0x0830f07000e00038

def z429 : W := mkw 0x000040db616b7868 0x00000206db0b5bc3 0xa80001ffe3fff8f7 0xf540000fff1fffc7

def z430 : W := mkw 0x08040b0400000582 0x104020582000002c 0x00000e0000000708 0x0800007000000038

def z431 : W := mkw 0xf7fff6fffffffb6c 0xc7bfffb7ffffffdb 0xffffffffffffffff 0xffffffffffffffff

def z432 : W := mkw 0xdf5f6b471e9d8da2 0xd6fafb5a38f4ec6d 0xff9fcfc71f1f1ffd 0xbffcfe7e38f8f8ff

def z433 : W := mkw 0xf7fbb428bff6f204 0xc7bfdda145ffb790 0x77fff038ffffe002 0xe3bfff81c7ffff00

def z434 : W := mkw 0x3d174fff163d1fe3 0x19e8ba7ff8b1e8ff 0xff9fcfff1f1f1fff 0xbffcfe7ff8f8f8ff

def z435 : W := mkw 0x000200000c908000 0x0000100000648400 0x200000001cf8e000 0xe100000000e7c700

def z436 : W := mkw 0x224e666facb9bb24 0x011273337d65cdd9 0xffffffffffffffff 0xffffffffffffffff

def z437 : W := mkw 0x6fe0ddfa5be016c1 0x4b7f06efd2df00b6 0xffe1ffffffe01fff 0xdfff0fffffff00ff

def z438 : W := mkw 0x22e8f4fbe9ebfa6c 0x011747a7df4f5fd3 0xf9e1f1ffe3fff8f7 0xf7cf0f8fff1fffc7

def z439 : W := mkw 0x7f570f241e940783 0x5bfab87920f4a03c 0x061e0e001c000708 0x0830f07000e00038

def z440 : W := mkw 0x00a09099616b7868 0x00050484cb0b5bc3 0xa0603038e3fff8e2 0xf5030181c71fffc7

def z441 : W := mkw 0x925df666c0000000 0x3492efb336000000 0x5e7ffe3fe000001b 0x02f3fff1ff000000

def z442 : W := mkw 0xdffffff6cc908000 0x3effffffb6648400 0x7ffffffffcf8e01f 0xe3ffffffffe7c700

def z443 : W := mkw 0x0240042000000000 0x0012002100000000 0x4e600e380000001a 0x02730071c0000000

def z444 : W := mkw 0xd7f9b0001bc6c000 0xc6bfcd8000de3600 0x01e1f00003e7e000 0x400f0f80001f3f00

def z445 : W := mkw 0x6fe20db91ffd1fe3 0x4b7f106dc8ffe8ff 0xefe00ff81fff1ffe 0xff7f007fc0fff8ff

def z446 : W := mkw 0x080049d240000000 0x3840024e92000000 0x000001c000000004 0x0000000e00000000

def z447 : W := mkw 0x200200092dfbfb6c 0x01001000496fdfdb 0xa00000001fffffe0 0xfd00000000ffffff

def z448 : W := mkw 0x224e262dacb8bb04 0x011271316d65c5d8 0x261e0e001cf8ff08 0xf930f07000e7c7f8

def z449 : W := mkw 0x4da0d9db736b7ce9 0x4a6d06cedb9b5be7 0xf9e1f1ffe3fff8f7 0xf7cf0f8fff1fffc7

def z450 : W := mkw 0x00a2d0db7ffff868 0xc0051686dbffffc3 0xf9e1f1fffffff8f7 0xf7cf0f8fffffffc7

def z451 : W := mkw 0x000e2205a418a904 0x000071102d20c548 0x7e1e3e07fc18ff19 0xbbf0f1f03fe0c7f8

def z452 : W := mkw 0x0248242080000000 0x0012412104000000 0x00603038e0000002 0x00030181c7000000

def z453 : W := mkw 0x28a0ddfb616b7ee9 0x094506efdb0b5bf7 0xf9e1ffffe3ffffff 0xffcf0fffff1fffff

def z454 : W := mkw 0xfffdfffec02016c1 0x3fffeffff60100b6 0xdfffffffe0001fff 0x1effffffff0000ff

def z455 : W := mkw 0x28044ffec02016c1 0x3940227ff60100b6 0x88000fffe0001fff 0x1c40007fff0000ff

def z456 : W := mkw 0xc248200008808000 0xc612410000440400 0x0000000000000000 0x0000000000000000

def z457 : W := mkw 0x00020001041d0922 0x000010000820e849 0x00000000001f0000 0x200000000000f800

def z458 : W := mkw 0xcaecfff6c0000000 0x3e5767ffb6000000 0x08603fffe000001f 0x004301ffff000000

def z459 : W := mkw 0x90bbf0db657ff868 0x8485df86db2bffc3 0xf9fff1ffe3fff8f7 0xf7cfff8fff1fffc7

def z460 : W := mkw 0x6fee2fbc9ff097c5 0x4b7f717de4ff84be 0xeffe0ff81fe01ffe 0xdf7ff07fc0ff00ff

def z461 : W := mkw 0xe2e8b4b8c9e01241 0x6f1745a5c64f0092 0x00603038e0e00002 0x40030181c7070000

def z462 : W := mkw 0x18174b47041d0da2 0x10c0ba5a3820e86d 0x981fcfc7001f1ffd 0x3cc0fe7e3800f8ff

def z463 : W := mkw 0x15b3900017564000 0x00ad9c8000bab200 0x77fff0001fffe000 0xe3bfff8000ffff00

def z464 : W := mkw 0x62e094b869e27249 0x4b1704a5c34f1392 0x00603038e0e0e002 0x40030181c7070700

def z465 : W := mkw 0x67e004b81be01241 0x4b3f0025c0df0092 0x67e000381fe00002 0xc33f0001c0ff0000

def z466 : W := mkw 0xd5b1900000000000 0x06ad8c8000000000 0x0181c00000000000 0x000c0e0000000000

def z467 : W := mkw 0x901df247e00b6828 0x3480ef923f005b41 0x101ff007e01fe001 0x2080ff803f00ff00

def z468 : W := mkw 0xffffbfbdbffeffc5 0xcffffdfdedfff7fe 0xffffffffffffffff 0xffffffffffffffff

def z469 : W := mkw 0x1d1f6b47b61dada6 0x10e8fb5a3db0ed6d 0xff9fffc7ff1ffffd 0xbffcfffe3ff8ffff

def z470 : W := mkw 0x6fe00db8002016c1 0x0b7f006dc00100b6 0xcfe00ff800001ffe 0x1e7f007fc00000ff

def z471 : W := mkw 0x224a2428acb0b204 0x0112512145658590 0x767e3038fcf8e002 0xe3b3f181c7e7c700

def z472 : W := mkw 0x1d134943161d0da2 0x10e89a4a18b0e86d 0xa181c1c01f1f1fe4 0xbd0c0e0e00f8f8ff

def z473 : W := mkw 0x981dfff6c0000000 0x3cc0efffb6000000 0x181fffffe000001f 0x00c0ffffff000000

def z474 : W := mkw 0xdd11090000000000 0x3ee8884800000000 0x0000000000000000 0x0000000000000000

def z475 : W := mkw 0xc0a0900001424000 0xc6050480000a1200 0x0000000000000000 0x0000000000000000

def z476 : W := mkw 0x1d154ff6c0000000 0x38e8aa7fb6000000 0x5f9fcfffe000001f 0x02fcfe7fff000000

def z477 : W := mkw 0x024e262584180900 0x001271312c20c048 0x7e7e3e3ffc181f1b 0xbbf3f1f1ffe0c0f8

def z478 : W := mkw 0xdf5dff66c0000000 0x3efaeffb36000000 0x161ffe07e0000009 0x00b0fff03f000000

def z479 : W := mkw 0x1513000016140000 0x00a8980000b0a000 0x061e00001c000000 0x0030f00000e00000

def z480 : W := mkw 0x224c262ca8a0b204 0x0112613165450590 0x5e7e3e3fe0e0e01b 0x42f3f1f1ff070700

def z481 : W := mkw 0xc2e8b00009c2c000 0xc6174580004e1600 0x71e1f00003ffe000 0xe38f0f80001fff00

def z482 : W := mkw 0x6feefffffffbffed 0x4b7f77ffffffdfff 0xffffffffffffffff 0xffffffffffffffff

def z483 : W := mkw 0xd7fdf246c0000000 0x36bfef9236000000 0x57fff007e0000001 0x02bfff803f000000

def z484 : W := mkw 0x08044b4700090da2 0x1040225a3800486d 0xf981cfc7031f1ffd 0xbfcc0e7e3818f8ff

def z485 : W := mkw 0x0000000821627048 0x00000000410b1382 0x0000000000e0e000 0x4000000000070700

def z486 : W := mkw 0xdf5f6f67961d0da2 0x3efafb7b3cb0e86d 0xff9fcfc71f1f1ffd 0xbffcfe7e38f8f8ff

def z487 : W := mkw 0x20000428a0203204 0x0100002145010190 0x00000038e0000002 0x00000001c7000000

def z488 : W := mkw 0x6ae00db809e016c1 0x4b57006dc04f00b6 0x88600ff800e01ffe 0x5c43007fc00700ff

def z489 : W := mkw 0x47ea20001fd08000 0x423f510000fe8400 0x77fe30001ff8e000 0xe3bff18000ffc700

def z490 : W := mkw 0x10174247041d0922 0x1080ba123820e849 0x7e1fce071c1f1f19 0xbbf0fe7038e0f8f8

def z491 : W := mkw 0x02eaf0db6dfbf868 0x00175786db6fdfc3 0xfffff1fffffff8f7 0xf7ffff8fffffffc7

def z492 : W := mkw 0xfffffff6cc908304 0x3fffffffb6648418 0x5ffffffffc00071f 0x0affffffffe00038

def z493 : W := mkw 0xfffdfffec8a01200 0x3fffeffff6450090 0x7ffffffffce01f1f 0xdbffffffffe700f8

def z494 : W := mkw 0x901b200004148000 0x8480d9000020a400 0x001e000000000000 0x0000f00000000000

def z495 : W := mkw 0x6fe40fbdbbe83fc5 0x4b7f207deddf41fe 0xefe00fffffe01fff 0xdf7f007fffff00ff

def z496 : W := mkw 0xd7fbb0001fd6c000 0xc6bfdd8000feb600 0x067e30001ce0e000 0x4033f18000e70700

def z497 : W := mkw 0x0000000820203000 0x0000000041010180 0x00603038e0e0e002 0x40030181c7070700

def z498 : W := mkw 0x1db74bdf177d1de2 0x10edba5ef8bbe8ef 0xffffcfff1fff1fff 0xfffffe7ff8fff8ff

def z499 : W := mkw 0x22eeb62dadfafb04 0x011775b16d6fd7d8 0x7ffffe3fffffff1b 0xfbfffff1fffffff8

def z500 : W := mkw 0x901fb205a41ee904 0x8480fd902d20f748 0x101ff007e01fe001 0x2080ff803f00ff00

def z501 : W := mkw 0x20a4d6ffe16b7b6c 0x010526b7ff0b5bdb 0xf9e1ffffe3ffffff 0xffcf0fffff1fffff

def z502 : W := mkw 0x9d1ffb47161fcda2 0x94e8ffda38b0fe6d 0xff9fffc71f1ffffd 0xbffcfffe38f8ffff

def z503 : W := mkw 0x1db7dbd7575f4dea 0x10edbedebabafa6f 0xff9fcfc71f1f1ffd 0xbffcfe7e38f8f8ff

def z504 : W := mkw 0x20a2d0db6dfbfb6c 0x01051686db6fdfdb 0xf9e1f1fffffffff7 0xffcf0f8fffffffff

def z505 : W := mkw 0x224004281be016c1 0x4112002140df00b6 0xee600e381fe01ffa 0xdf730071c0ff00ff

def z506 : W := mkw 0x6fe00db93beb7ee9 0x4b7f006dc9df5bf7 0xefe00ff81ffffffe 0xff7f007fc0ffffff

def z507 : W := mkw 0x9d1ffb47d61d0da2 0x34e8ffda3eb0e86d 0xff9fffc7ff1f1ffd 0xbffcfffe3ff8f8ff

def z508 : W := mkw 0xddb1d9d253464000 0xfeed8ece929a3200 0x0181c1c003070004 0x000c0e0e00183800

def z509 : W := mkw 0x224e2625ac98ab04 0x011271312d64c558 0x161e3e07fc18e709 0x28b0f1f03fe0c738

def z510 : W := mkw 0xdffffffffffff868 0xfeffffffffffffc3 0xfffffffffffff8ff 0xf7ffffffffffffc7

def z511 : W := mkw 0x7ff14dfa1be516e3 0x5bff8a6fd0df28b7 0xefe1cff81fe71ffe 0xdf7f0e7fc0ff38ff

def z512 : W := mkw 0x6f400d281be016c1 0x4b7a006940df00b6 0xa6000e001fe01fe8 0xdd30007000ff00ff

def z513 : W := mkw 0x00044246c0000000 0x3000221236000000 0x00000007e0000001 0x000000003f000000

def z514 : W := mkw 0x000e220484108104 0x0000711024208408 0x001e000000000000 0x0000f00000000000

def z515 : W := mkw 0x0d020901161d0da2 0x0068104808b0e86d 0xef800fc01f1f1ffc 0xbf7c007e00f8f8ff

def z516 : W := mkw 0xddbdfbd6c0000000 0x3eedefdeb6000000 0x119ff1c7e0000005 0x008cff8e3f000000

def z517 : W := mkw 0x42e0000009c00000 0x42170000004e0000 0x0060000000e00000 0x4003000000070000

def z518 : W := mkw 0xc248242080000000 0x2e12412104000000 0x0000000000000000 0x0000000000000000

def z519 : W := mkw 0x4d00090012000481 0x4a68004800900024 0x0000000000000000 0x0000000000000000

def z520 : W := mkw 0x000e220da438b904 0x000071106d21c5c8 0x787e303fe0f8f813 0xf3c3f181ff07c7c0

def z521 : W := mkw 0x00000000134004c1 0x40000000009a0026 0x80000000030000e0 0x0400000000180007

def z522 : W := mkw 0x0000000000000000 0x0000000000000000 0x7181c000031f0000 0xa38c0e000018f800

def z523 : W := mkw 0x1d170b05161d0da2 0x10e8b85828b0e86d 0xa61e0e001f1f1fe8 0xbd30f07000f8f8ff

def z524 : W := mkw 0xf7ffb62dacb8bb04 0x07bffdb16d65c5d8 0x7ffffe3ffcf8ff1b 0xfbfffff1ffe7c7f8

def z525 : W := mkw 0x28000d2000000681 0x0940006900000034 0x00000e0000000708 0x0800007000000038

def z526 : W := mkw 0x6fe04dfb7be93ee9 0x4b7f026fdbdf49f7 0xefe00fffffe01fff 0xdf7f007fffff00ff

def z527 : W := mkw 0x00a040db01691860 0x00050206d80b48c3 0xf9e1c1ff03ff18f7 0xf7cf0e0ff81ff8c7

def z528 : W := mkw 0x28044fff00291fe3 0x1940227ff80148ff 0x88000fff00001fff 0x1c40007ff80000ff

def z529 : W := mkw 0x901ff247e418a904 0x3480ff923f20c548 0x101ff007e018e001 0x2080ff803f00c700

def z530 : W := mkw 0x1d170b05161c0d82 0x10e8b85828b0e06c 0x7e1e0e071c181f19 0xbbf0f07038e0c0f8

def z531 : W := mkw 0x901bf043641fe828 0x8480df821b20ff41 0x101ff007e01fe001 0x2080ff803f00ff00

def z532 : W := mkw 0xd7fbb0000c908000 0x06bfdd8000648400 0x77fff0001cf8e000 0xe3bfff8000e7c700

def z533 : W := mkw 0x024e2205ac98a904 0x001271102d64c548 0x767e3007fcf8e001 0xe3b3f1803fe7c700

def z534 : W := mkw 0x0000000009c2c000 0xc0000000004e1600 0x0000000000e0e000 0x4000000000070700

def z535 : W := mkw 0xd5b1d0db736f7868 0xc6ad8e86db9b7bc3 0xf9e1f1ffe3fff8f7 0xf7cf0f8fff1fffc7

def z536 : W := mkw 0x6f400d281aa01681 0x4b7a006940d500b4 0x6e600e381ce01f1a 0xdb730071c0e700f8

def z537 : W := mkw 0x4da0d9d2534344e9 0x4a6d06ce929a1a27 0x8181c1c0030700e4 0x040c0e0e00183807

def z538 : W := mkw 0xdffffff7c41d0922 0x3effffffbe20e849 0x5fffffffe01f001f 0x22ffffffff00f800

def z539 : W := mkw 0x224e66ffecb9bb6c 0x01127337ff65cddb 0xfe7e3ffffcf8ffff 0xfff3f1ffffe7c7ff

def z540 : W := mkw 0x1d174b4616140000 0x10e8ba5a30b0a000 0x7f9fcfc71f1f001d 0xa3fcfe7e38f8f800

def z541 : W := mkw 0xddb1d9d241434068 0x3eed8ece920a1a03 0x8181c1c0030700e4 0x040c0e0e00183807

def z542 : W := mkw 0xc2eab0001fd6c000 0xc617558000feb600 0x206030001fffe000 0xe103018000ffff00

def z543 : W := mkw 0x00024043161d0da2 0x0000120218b0e86d 0xf981c1c71f1f1ff5 0xbfcc0e0e38f8f8ff

def z544 : W := mkw 0x08064b4704190da2 0x1040325a3820c86d 0xfe1e0fc71c181ffd 0xbff0f07e38e0c0ff

def z545 : W := mkw 0x3d174b4f3ebdbfa6 0x11e8ba5a79f5edfd 0xff9fcfc71ffffffd 0xfffcfe7e38ffffff

def z546 : W := mkw 0xddb1d9d240000000 0x3eed8ece92000000 0x59e1f1ffe0000017 0x02cf0f8fff000000

def z547 : W := mkw 0x00a0909041424048 0x00050484820a1202 0x0000000000000000 0x0000000000000000

def z548 : W := mkw 0x00a6d2df657b7968 0x00053696fb2bdbcb 0xffffffffffffffff 0xffffffffffffffff

def z549 : W := mkw 0x6fe44fff1be91fe3 0x5b7f227ff8df48ff 0xefe00fff1fe01fff 0xdf7f007ff8ff00ff

def z550 : W := mkw 0xfffffffffffefb04 0xfffffffffffff7d8 0x7fffffffffffff1f 0xfbfffffffffffff8

def z551 : W := mkw 0x000040d240000000 0x0000020692000000 0x080001ffe0000017 0x0040000fff000000

def z552 : W := mkw 0x47e090001bc24000 0x423f048000de1200 0x77e1f0001fffe000 0xe3bf0f8000ffff00

def z553 : W := mkw 0x1d114942120504a2 0x10e88a4a10902825 0xef81cfc01f071ffc 0x9f7c0e7e00f838ff

def z554 : W := mkw 0x00a09099616a7848 0x00050484cb0b53c2 0x7860303fe0f8f813 0xf3c30181ff07c7c0

def z555 : W := mkw 0xd7f9b0001bc00000 0x46bfcd8000de0000 0x77fff0001fe00000 0xc3bfff8000ff0000

def z556 : W := mkw 0x00a0909040000000 0x0005048482000000 0x00603038e0000002 0x00030181c7000000

def z557 : W := mkw 0x00a0d0db616b7868 0x00050686db0b5bc3 0xa181c1c003fff8e4 0xf50c0e0e001fffc7

def z558 : W := mkw 0x200200091ffd1fe3 0x4100100048ffe8ff 0xa00000001fff1fe0 0xfd00000000fff8ff

def z559 : W := mkw 0x1d174b4f363d3da2 0x10e8ba5a79b1e9ed 0xffffffffffffffff 0xffffffffffffffff

def z560 : W := mkw 0x10174247161d0da2 0x1080ba1238b0e86d 0xb01fc0071f1f1fe1 0xbd80fe0038f8f8ff

def z561 : W := mkw 0xdffffbdf7ffffdea 0xd6ffffdefbffffef 0xffffffffffffffff 0xffffffffffffffff

def z562 : W := mkw 0x224e26248c908304 0x0112713124648418 0x767e3e001cf8e708 0xebb3f1f000e7c738

def z563 : W := mkw 0x4fe0ddf240000000 0x0a7f06ef92000000 0x5fe1ffffe000001f 0x02ff0fffff000000

def z564 : W := mkw 0x1d17db47761f6daa 0x10e8beda3bb0fb6d 0xff9fffc7ff1ffffd 0xbffcfffe3ff8ffff

def z565 : W := mkw 0xdffdffffe0293868 0x3effefffff0149c3 0xdfffffffe00018ff 0x16ffffffff0000c7

def z566 : W := mkw 0xd5b1d0d253474068 0xc6ad8e86929a3a03 0x8181c1c0030700e4 0x040c0e0e00183807

def z567 : W := mkw 0x5ff54ff600000000 0x1affaa7fb0000000 0x5fffcfff0000001f 0x02fffe7ff8000000

def z568 : W := mkw 0x200200081ff6d6c1 0xc100100040ffb6b6 0xa00000001fffffe0 0xfd00000000ffffff

def z569 : W := mkw 0x62e004b809e01241 0x4b170025c04f0092 0xe9e001f803e018f6 0xd74f000fc01f00c7

def z570 : W := mkw 0xc0a0909040000000 0x2e05048482000000 0x0000000000000000 0x0000000000000000

def z571 : W := mkw 0x000200093ffff868 0xc000100049ffffc3 0xa00000001ffff8e0 0xf500000000ffffc7

def z572 : W := mkw 0xff5b2d201e948681 0xcffad96900f4a434 0x061e0e001c000708 0x0830f07000e00038

def z573 : W := mkw 0xdffdfff6d20504a2 0x3effefffb6902825 0xdfffffffe30700ff 0x06ffffffff183807

def z574 : W := mkw 0x57f300001fd40000 0x42bf980000fea000 0x77ffc0001fff0000 0xe3bffe0000fff800

def z575 : W := mkw 0x000200012418a904 0x000010000920c548 0x000000000018e000 0x200000000000c700

def z576 : W := mkw 0xdff9f9d240000000 0x3effcfce92000000 0x57fff1c000000004 0x02bfff8e00000000

def z577 : W := mkw 0x67e000081be016c1 0x433f000040df00b6 0xe7e000001fe01fe0 0xdf3f000000ff00ff

def z578 : W := mkw 0x22e8b4b8e9e2f24c 0x011745a5c74f1792 0x00603038e0e0e002 0x40030181c7070700

def z579 : W := mkw 0x901d220480000000 0x3480e91024000000 0x001e000000000000 0x0000f00000000000

def z580 : W := mkw 0x2004062480000304 0x0100203124000018 0x00000e0000000708 0x0800007000000038

def z581 : W := mkw 0x0000000801601040 0x00000000400b0082 0xa000000003e018e0 0xd5000000001f00c7

def z582 : W := mkw 0x1d174bdf763d3dea 0x10e8ba5efbb1e9ef 0xff9fcfffff1f1fff 0xbffcfe7ffff8f8ff

def z583 : W := mkw 0xffffffff1fffdfe3 0xdffffffff8fffeff 0xffffffff1fffffff 0xfffffffff8ffffff

def z584 : W := mkw 0x00a0d0db616b7868 0x00050686db0b5bc3 0x8981c1ffe30718f7 0x144c0e0fff1838c7

def z585 : W := mkw 0x22eef6ffecb8bb04 0x011777b7ff65c5d8 0x7ffffffffcf8ff1f 0xfbffffffffe7c7f8

def z586 : W := mkw 0x2a4e2fbdacb8bfc5 0x0952717ded65c5fe 0xfe7e3ffffcf8ffff 0xfff3f1ffffe7c7ff

def z587 : W := mkw 0xdffffffff77f7dea 0x3effffffffbbfbef 0xffffffffffffffff 0xffffffffffffffff

def z588 : W := mkw 0xd75b20001fd6c000 0xc6bad90000feb600 0x261e00001fffe000 0xe130f00000ffff00

def z589 : W := mkw 0x0004020500080900 0x0000201028004048 0x08000e0700001f19 0x18400070380000f8

def z590 : W := mkw 0xe2eeb6bdecb8bb04 0x2f1775b5ef65c5d8 0x7e7e3e3ffcf8ff1b 0xfbf3f1f1ffe7c7f8

def z591 : W := mkw 0x0006020404100100 0x0000301020208008 0x061e0e001c000708 0x0830f07000e00038

def z592 : W := mkw 0xd7fff246dfd6c000 0xf6bfff9236feb600 0x77fff007ffffe001 0xe3bfff803fffff00

def z593 : W := mkw 0x22eeb6bdedfafb4c 0x011775b5ef6fd7da 0x7e7e3e3ffcf8ff1b 0xfbf3f1f1ffe7c7f8

def z594 : W := mkw 0x024a20092cb8b800 0x001251004965c5c0 0x7e7e303ffcf8f813 0xf3f3f181ffe7c7c0

def z595 : W := mkw 0x024c262da0283800 0x001261316d0141c0 0x7e7e3e3fe0f8f81b 0xf3f3f1f1ff07c7c0

def z596 : W := mkw 0x2000000809e01241 0x41000000404f0092 0x0000000000e00000 0x4000000000070000

def z597 : W := mkw 0xd7f9b00009c2c000 0xc6bfcd80004e1600 0x57fff00000e0e000 0x42bfff8000070700

def z598 : W := mkw 0x22e0d4fb69eb7a68 0x011706a7db4f5bd3 0xffe1ffffffffffff 0xffff0fffffffffff

def z599 : W := mkw 0x3d174f6fb63d3fa6 0x11e8ba7b7db1e9fd 0xff9fcfffff1f1fff 0xbffcfe7ffff8f8ff

def z600 : W := mkw 0x08a4dfffe16b7868 0x384526ffff0b5bc3 0xf9e1ffffe3fff8ff 0xf7cf0fffff1fffc7

def z601 : W := mkw 0xd7fbb0093ffef800 0xc6bfdd8049fff7c0 0x7ffff03ffffff813 0xf3ffff81ffffffc0

def z602 : W := mkw 0x4da0099000000000 0x0a6d004c80000000 0x018001c000000004 0x000c000e00000000

def z603 : W := mkw 0x00a0d0d241424000 0x00050686920a1200 0x79e1f1ffe3ffe017 0xe3cf0f8fff1fff00

def z604 : W := mkw 0x20a000981be016c1 0x41050004c0df00b6 0xe9e001f81fe01ff6 0xdf4f000fc0ff00ff

def z605 : W := mkw 0xdffffb461fd6c000 0xd6ffffda30feb600 0x7fffffc71fffe01d 0xe3fffffe38ffff00

def z606 : W := mkw 0x4fe00db801601040 0x0a7f006dc00b0082 0xefe00ff803e018fe 0xd77f007fc01f00c7

def z607 : W := mkw 0x0000d043600b6828 0x000006821b005b41 0xf981f1c7e31ff8f5 0xb7cc0f8e3f18ffc7

def z608 : W := mkw 0x224e26258c988b04 0x011271312c64c458 0x7e1e0e071c181f19 0xbbf0f07038e0c0f8

def z609 : W := mkw 0x0248200000000000 0x0012410000000000 0x567e300000000000 0x02b3f18000000000

def z610 : W := mkw 0x4fe00db0134004c1 0x4a7f006d809a0026 0xcfe00ff8030000fe 0x067f007fc0180007

def z611 : W := mkw 0x00a0000001400000 0x00050000000a0000 0x61e0000003e00000 0xc30f0000001f0000

def z612 : W := mkw 0x1d174b46161505a2 0x10e8ba5a30b0a82d 0x879fcfc01f0707ec 0x0c3cfe7e00f8383f

def z613 : W := mkw 0x6f4e2f2dbeb8bf85 0x4b7a71796df5c5fc 0x7e7e3e3ffcf8ff1b 0xfbf3f1f1ffe7c7f8

def z614 : W := mkw 0x08044b4600000000 0x1040225a30000000 0x08000fc70000001d 0x0040007e38000000

def z615 : W := mkw 0x1d174b4616140582 0x10e8ba5a30b0a02c 0x5f9fcfc71c00071d 0x0afcfe7e38e00038

def z616 : W := mkw 0x2f4e2f2dbeb8bf84 0x017a71796df5c5fc 0xfffe3ffffff8ffff 0xfffff1ffffffc7ff

def z617 : W := mkw 0x00a0d0da41635068 0x00050686d20b1a83 0xe9e1c1f803e718f6 0xd74f0e0fc01f38c7

def z618 : W := mkw 0x000c220480000000 0x0000611024000000 0x101e3007e0000001 0x0080f1803f000000

def z619 : W := mkw 0x0000000001434068 0x00000000000a1a03 0x80000000030700e0 0x0400000000183807

def z620 : W := mkw 0xf75f26249e948304 0xc7baf93124f4a418 0x061e0e001c000708 0x0830f07000e00038

def z621 : W := mkw 0x08000990000004c1 0x0840004c80000026 0x800001c0000000e4 0x0400000e00000007

def z622 : W := mkw 0x200e262da438bb04 0x010071316d21c5d8 0x181e3e3fe018ff1b 0x38c0f1f1ff00c7f8

def z623 : W := mkw 0x224e262cacb0b304 0x0112713165658598 0x067e3e38fce0e70a 0x4833f1f1c7e70738

def z624 : W := mkw 0x22482429a8a8ba04 0x011241214d4545d0 0x7860303fe0f8f813 0xf3c30181ff07c7c0

def z625 : W := mkw 0x6fe00db01bc006c1 0x4b7f006d80de0036 0x87800fc01f0007ec 0x0c3c007e00f8003f

def z626 : W := mkw 0xe2eeb62dadfafb04 0xc71775b16d6fd7d8 0x7e7e3e3ffcf8ff1b 0xfbf3f1f1ffe7c7f8

def z627 : W := mkw 0x1d174b47041d0922 0x10e8ba5a3820e849 0x5f9fcfc7001f001d 0x22fcfe7e3800f800

def z628 : W := mkw 0x00000009216b7868 0x00000000490b5bc3 0xf860303fe3fff8f3 0xf7c30181ff1fffc7

def z629 : W := mkw 0x024a20001fd6c000 0xc012510000feb600 0x767e30001fffe000 0xe3b3f18000ffff00

def z630 : W := mkw 0xd7f9f0db616b7868 0x06bfcf86db0b5bc3 0xfffff1ffe3fff8f7 0xf7ffff8fff1fffc7

def z631 : W := mkw 0x3f5f6f679e9d8fa6 0x11fafb7b3cf4ec7d 0xff9fcfc71f1f1ffd 0xbffcfe7e38f8f8ff

def z632 : W := mkw 0x1d114943120d0ca2 0x10e88a4a18906865 0xf981c1c7031f18f5 0xb7cc0e0e3818f8c7

def z633 : W := mkw 0x20000008002016c1 0x01000000400100b6 0x8000000000001fe0 0x1c000000000000ff

def z634 : W := mkw 0x0000d04b616b7868 0x000006825b0b5bc3 0xb001f007e3fff8e1 0xf5800f803f1fffc7

def z635 : W := mkw 0x00a0009001400040 0x00050004800a0002 0x818001c0030000e4 0x040c000e00180007

def z636 : W := mkw 0x1db7db47175f4da2 0x10edbeda38bafa6d 0xffffffc71ffffffd 0xfffffffe38ffffff

def z637 : W := mkw 0x00a040db61693868 0x00050206db0b49c3 0xe9e001ffe3e018f7 0xd74f000fff1f00c7

def z638 : W := mkw 0x00a00099216b7868 0x00050004c90b5bc3 0xe9e001f803fff8f6 0xf74f000fc01fffc7

def z639 : W := mkw 0x1f5f6b471e9d8da2 0x10fafb5a38f4ec6d 0xffffffc71ffffffd 0xfffffffe38ffffff

def z640 : W := mkw 0x5ff74b471fdd0da2 0x52ffba5a38fee86d 0xffffcfc71fff1ffd 0xfffffe7e38fff8ff

def z641 : W := mkw 0x0000009860203048 0x00000004c3010182 0x00000038e0000002 0x00000001c7000000

def z642 : W := mkw 0x10b7d2df657f796a 0x1085be96fb2bfbcb 0xf9fff1ffe3fff8f7 0xf7cfff8fff1fffc7

def z643 : W := mkw 0xff5d2f249a800681 0x7ffae97924d40034 0x061e0e001c000708 0x0830f07000e00038

def z644 : W := mkw 0x00a0009921683840 0x00050004c90b41c2 0xf9e031ffe3f8f8f7 0xf7cf018fff1fc7c7

def z645 : W := mkw 0x4fe009901bc004c1 0x4a7f004c80de0026 0xe7e001c01fe000e4 0xc73f000e00ff0007

def z646 : W := mkw 0x024c262480000000 0x0012613124000000 0x061e0e0000000008 0x0030f07000000000

def z647 : W := mkw 0xdffdbfb4c0000000 0x3effedfda6000000 0x067e3e38e000000a 0x0033f1f1c7000000

def z648 : W := mkw 0xdffffff6de948000 0xfeffffffb6f4a400 0x5ffffffffc00001f 0x02ffffffffe00000

def z649 : W := mkw 0xd7f190001bc64000 0xc6bf8c8000de3200 0x67e1c0001fe70000 0xc33f0e0000ff3800

def z650 : W := mkw 0x2004062da0283b04 0x010020316d0141d8 0x78603e3fe0f8ff1b 0xfbc301f1ff07c7f8

def z651 : W := mkw 0x47e200001fd6c000 0xc23f100000feb600 0x67e000001fffe000 0xe33f000000ffff00

def z652 : W := mkw 0x000040d240010068 0x0000020692000803 0x800001c0000000e4 0x0400000e00000007

def z653 : W := mkw 0xfffb2db81ff496c1 0xcfffd96dc0ffa4b6 0xeffe0ff81fe01ffe 0xdf7ff07fc0ff00ff

def z654 : W := mkw 0x0002000016140000 0x0000100000b0a000 0x200000001f1f0000 0xa100000000f8f800

def z655 : W := mkw 0x1d134942161504a2 0x10e89a4a10b0a825 0xf79fc1c01f1f00e4 0xa7bcfe0e00f8f807

def z656 : W := mkw 0x00a0d043614b6828 0x000506821b0a5b41 0x71e1f007e3ffe001 0xe38f0f803f1fff00

def z657 : W := mkw 0x2240042808a01200 0x0112002140450090 0x0060003800e00002 0x40030001c0070000

def z658 : W := mkw 0xd7fbb0011fdfcda2 0xc6bfdd8008fefe6d 0xf7fff0001fffffe0 0xffbfff8000ffffff

def z659 : W := mkw 0x224e262dbffefb04 0xc11271316dfff7d8 0x7e7e3e3fffffff1b 0xfbf3f1f1fffffff8

def z660 : W := mkw 0x0000000920283800 0x00000000490141c0 0x0800003fe0001813 0x10400001ff0000c0

def z661 : W := mkw 0x6fe00d201bc00681 0x4b7f006900de0034 0x67e00e001fe00708 0xcb3f007000ff0038

def z662 : W := mkw 0x28044fffe0283b04 0x3940227fff0141d8 0x08000fffe0001f1f 0x1840007fff0000f8

def z663 : W := mkw 0x474000001a800000 0x423a000000d40000 0x060000001c000000 0x0030000000e00000

def z664 : W := mkw 0xdffffb47161d0da2 0x16ffffda38b0e86d 0xffffffc71f1f1ffd 0xbffffffe38f8f8ff

def z665 : W := mkw 0xd7fbb0987ff6f048 0xc6bfdd84c3ffb782 0x77fff038ffffe002 0xe3bfff81c7ffff00

def z666 : W := mkw 0xddb19990134644c1 0xceed8ccc809a3226 0x8181c1c0030700e4 0x040c0e0e00183807

def z667 : W := mkw 0xdf5d6f6680000000 0x3efaeb7b34000000 0x5f9fcfc70000001d 0x02fcfe7e38000000

def z668 : W := mkw 0x224ef66fecbbfb2c 0x011277b37f65dfd9 0x7e7ffe3ffcffff1b 0xfbf3fff1ffe7fff8

def z669 : W := mkw 0x1511000000000000 0x00a8880000000000 0x579fc00000000000 0x02bcfe0000000000

def z670 : W := mkw 0x6fe00db81be016c1 0x4b7f006dc0df00b6 0x81e001f803e000e6 0x440f000fc01f0007

def z671 : W := mkw 0x00a0d0d3614b6868 0x000506869b0a5b43 0x9181f1c7e31fe0e5 0x248c0f8e3f18ff07

def z672 : W := mkw 0x00a0d0da61627048 0x00050686d30b1382 0x59e1f1ffe0e0e017 0x42cf0f8fff070700

def z673 : W := mkw 0x0000404300090820 0x0000020218004841 0x880001c7000018f5 0x1440000e380000c7

def z674 : W := mkw 0xd7fbb0981ff6d040 0xc6bfdd84c0ffb682 0xfffff1f81ffff8f6 0xf7ffff8fc0ffffc7

def z675 : W := mkw 0xffffff6fbfffffa6 0xd7fffffb7dfffffd 0xffffffffffffffff 0xffffffffffffffff

def z676 : W := mkw 0x3f5f2f2dbebcbf86 0x11faf9796df5e5fc 0x7e7e3e3ffcf8ff1b 0xfbf3f1f1ffe7c7f8

def z677 : W := mkw 0xd75bb0001e96c000 0xc6badd8000f4b600 0x161ff0001c1fe000 0x20b0ff8000e0ff00

def z678 : W := mkw 0x00000000120504a2 0x0000000000902825 0x80000000030700e0 0x0400000000183807

def z679 : W := mkw 0x0240000008800000 0x0012000000440000 0x666000001ce00000 0xc333000000e70000

def z680 : W := mkw 0xdffbf9d25fd6c000 0xfeffdfce92feb600 0x77fff1c01fffe004 0xe3bfff8e00ffff00

def z681 : W := mkw 0xd7fbb0001fd6c000 0xc6bfdd8000feb600 0x079fc0001f070000 0x003cfe0000f83800

def z682 : W := mkw 0x0d00494312090ca0 0x0068024a18904865 0xff81cfc71f1f1ffd 0xbffc0e7e38f8f8ff

def z683 : W := mkw 0x40a0009001400041 0x4a050004800a0002 0x0000000000000000 0x0000000000000000

def z684 : W := mkw 0x2006062da4383b04 0x010030316d21c1d8 0x7e1e0e3ffc181f1b 0xbbf0f071ffe0c0f8

def z685 : W := mkw 0x6fe00db809e01241 0x4b7f006dc04f0092 0x4fe00ff800e0001e 0x427f007fc0070000

def z686 : W := mkw 0xc2eab0000dd2c000 0xc6175580006e9600 0x767e30001cf8e000 0xe3b3f18000e7c700

def z687 : W := mkw 0x00a0909861627048 0x00050484c30b1382 0x71e1f038e3ffe002 0xe38f0f81c71fff00

def z688 : W := mkw 0x1d174b471fdfcda2 0xd0e8ba5a38fefe6d 0xff9fcfc71ffffffd 0xfffcfe7e38ffffff

def z689 : W := mkw 0xdffdffffe0283800 0x3effefffff0141c0 0x7fffffffe0f8f81f 0xf3ffffffff07c7c0

def z690 : W := mkw 0x1d174b47161d0da2 0x10e8ba5a38b0e86d 0x919fc1c7031f00e5 0x248cfe0e3818f807

def z691 : W := mkw 0xdffffff7e418a904 0x3effffffbf20c548 0x5fffffffe018e01f 0x22ffffffff00c700

def z692 : W := mkw 0x3fffffffffffffee 0x11ffffffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z693 : W := mkw 0x0000000800201000 0x0000000040010080 0x6860003800e01812 0xd3430001c00700c0

def z694 : W := mkw 0x3f5f6f6facb8bb04 0x11fafb7b7d65c5d8 0x7ffffffffcf8ff1f 0xfbffffffffe7c7f8

def z695 : W := mkw 0x6f4e2f249e908785 0x4b7a717924f4843c 0x061e0e001c000708 0x0830f07000e00038

def z696 : W := mkw 0xff5f2f248c908304 0x3ffaf97924648418 0x061e0e001c000708 0x0830f07000e00038

def z697 : W := mkw 0x224e262dbff8bfc5 0x411271316dffc5fe 0xfe7e3e3ffff8fffb 0xfff3f1f1ffffc7ff

def z698 : W := mkw 0x000200011fdfcda2 0xc000100008fefe6d 0xa00000001fffffe0 0xfd00000000ffffff

def z699 : W := mkw 0x00a0d0d241434068 0x00050686920a1a03 0xf1e1f1c003ffe0e4 0xe78f0f8e001fff07

def z700 : W := mkw 0x024a20000c908000 0x0012510000648400 0x061e00001c000000 0x0030f00000e00000

def z701 : W := mkw 0x024e22050c988900 0x001271102864c448 0x7e7e3e071cf8ff19 0xfbf3f1f038e7c7f8

def z702 : W := mkw 0xdffffff7dfdfcda2 0xfeffffffbefefe6d 0xffffffffffffffff 0xffffffffffffffff

def z703 : W := mkw 0x00a0900001424000 0x00050480000a1200 0x0181c00003070000 0x000c0e0000183800

def z704 : W := mkw 0xd7fbb0093ffff868 0xc6bfdd8049ffffc3 0xf7fff0001ffff8e0 0xf7bfff8000ffffc7

def z705 : W := mkw 0xfffd2fbc9be016c1 0x7fffe97de4df00b6 0xeffe0ff81fe01ffe 0xdf7ff07fc0ff00ff

def z706 : W := mkw 0x0000009800201040 0x00000004c0010082 0x880001f8000018f6 0x1440000fc00000c7

def z707 : W := mkw 0x10b7d247055f4922 0x1085be92382afa49 0x71fff00703ffe001 0xe38fff80381fff00

def z708 : W := mkw 0x0d000db012000480 0x0868006d80900024 0xef800ff81f001ffe 0x9f7c007fc0f800ff

def z709 : W := mkw 0xdf5d2f2480000000 0x3efae97924000000 0x0e1e0e3fe000001b 0x0070f071ff000000

def z710 : W := mkw 0xd7fbb0000dd2c000 0x06bfdd80006e9600 0x77fff0001fffe000 0xe3bfff8000ffff00

def z711 : W := mkw 0x6fe00db81aa016c1 0x4b7f006dc0d500b6 0xcfe00ff81c001ffe 0x1e7f007fc0e000ff

def z712 : W := mkw 0x6fe00db81be016c1 0x4b7f006dc0df00b6 0xa7800fc01fe01fec 0xdd3c007e00ff00ff

def z713 : W := mkw 0xd7fbb0001fd6c000 0xc6bfdd8000feb600 0x7ffffe001fffff18 0xfbfffff000fffff8

def z714 : W := mkw 0xd7fbb0001fd6c000 0xc6bfdd8000feb600 0x167ff0001cffe000 0x60b3ff8000e7ff00

def z715 : W := mkw 0x20020009363d3fa6 0x0100100049b1e9fd 0xa00000001f1f1fe0 0xbd00000000f8f8ff

def z716 : W := mkw 0x101f6247841d0922 0x1080fb123c20e849 0x101ff007e01f0001 0x2080ff803f00f800

def z717 : W := mkw 0x901ff247e41f692a 0x3480ff923f20fb49 0x101ff007e01fe001 0x2080ff803f00ff00

def z718 : W := mkw 0xd2fdf6f6c0000000 0x3e97efb7b6000000 0x59fff1ffe0000017 0x02cfff8fff000000

def z719 : W := mkw 0x4dae2b95b758adc5 0x4a6d715cadbac56e 0x919e31c7e318e0e5 0x248cf18e3f18c707

def z720 : W := mkw 0x0da0990013424480 0x006d04c8009a1224 0xffe1ffc01ffffffc 0xffff0ffe00ffffff

def z721 : W := mkw 0x6da00db81be016c1 0x4b6d006dc0df00b6 0xa9800ff81fe01ffe 0xdd4c007fc0ff00ff

def z722 : W := mkw 0x00acf2d6c0000000 0x00056796b6000000 0x59fff1ffe0000017 0x02cfff8fff000000

def z723 : W := mkw 0x0d000990120004c1 0x0868004c80900026 0xef800fc01f001ffc 0x9f7c007e00f800ff

def z724 : W := mkw 0xd7fbb4209fd6c000 0xc6bfdda104feb600 0x77fff038ffffe002 0xe3bfff81c7ffff00

def z725 : W := mkw 0xdffdfff6c0000000 0x3effefffb6000000 0x7ffffffffc001f1f 0x9bffffffffe000f8

def z726 : W := mkw 0xdffdfff6c0000000 0x3effefffb6000000 0x11fff1ffe0000007 0x008fff8fff000000

def z727 : W := mkw 0xd7fbb0000556c000 0x86bfdd80002ab600 0x77fff00003ffe000 0xe3bfff80001fff00

def z728 : W := mkw 0x0004062480000000 0x0000203124000000 0x5e1e0e3fe000001b 0x02f0f071ff000000

def z729 : W := mkw 0xf5b5962db36e7b04 0xc7adacb16d9b73d8 0x0981ce3fe3071f1b 0x184c0e71ff1838f8

def z730 : W := mkw 0x00a0d0d241434068 0x00050686920a1a03 0xf9e1f1ffe3ffe0f7 0xe7cf0f8fff1fff07

def z731 : W := mkw 0x200200092df8bb44 0x01001000496fc5da 0xa00000001ff8ffe0 0xfd00000000ffc7ff

def z732 : W := mkw 0x28044fffe0293ee9 0x3940227fff0149f7 0x88000fffe0001fff 0x1c40007fff0000ff

def z733 : W := mkw 0x200200093eb8bf85 0x4100100049f5c5fc 0x200000001cf8ff00 0xf900000000e7c7f8

def z734 : W := mkw 0xefe09db85be016c1 0x6f7f04edc2df00b6 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z735 : W := mkw 0x200200092cb8bb04 0x010010004965c5d8 0x6e000e001cf8ff18 0xfb70007000e7c7f8

def z736 : W := mkw 0xdf5d2f2da16b7868 0x3efae9796d0b5bc3 0xa61e0e0003fff8e8 0xf530f070001fffc7

def z737 : W := mkw 0x101300001fd6c000 0xc080980000feb600 0x301fc0001fffe000 0xe180fe0000ffff00

def z738 : W := mkw 0xd7fbb0001fd6c000 0xc6bfdd8000feb600 0xfffff1c01ffff8f4 0xf7ffff8e00ffffc7

def z739 : W := mkw 0x00a0d0db616b7868 0x00050686db0b5bc3 0xffe1ffffffffffff 0xffff0fffffffffff

def z740 : W := mkw 0x000200092438b904 0x000010004921c5c8 0x2000000000f8f800 0xf10000000007c7c0

def z741 : W := mkw 0x901ff247e41da926 0x3480ff923f20ed49 0x101ff007e01fe001 0x2080ff803f00ff00

def z742 : W := mkw 0x151300001e948000 0x00a8980000f4a400 0x779fc0001fffe000 0xe3bcfe0000ffff00

def z743 : W := mkw 0x200200092cbefb04 0x810010004965f7d8 0x200000001cffff00 0xf900000000e7fff8

def z744 : W := mkw 0xdffdfff6c1424048 0x3effefffb60a1202 0x5fffffffe000001f 0x02ffffffff000000

def z745 : W := mkw 0xfffdfff6c0000681 0x3fffefffb6000034 0x5fffffffe000071f 0x0affffffff000038

def z746 : W := mkw 0x28044fffe0293fa6 0x3940227fff0149fd 0x88000fffe0001fff 0x1c40007fff0000ff

def z747 : W := mkw 0x57f390001fd64000 0x42bf9c8000feb200 0x77fff0001fffe000 0xe3bfff8000ffff00

def z748 : W := mkw 0xd2fdf6f6c0000000 0x3e97efb7b6000000 0x5e7ffe3fe000001b 0x02f3fff1ff000000

def z749 : W := mkw 0x6fe00db81be016c1 0x4b7f006dc0df00b6 0x8e600ff81ce01ffe 0x5c73007fc0e700ff

def z750 : W := mkw 0x1d174b46161505a2 0x10e8ba5a30b0a82d 0xef9fcfc01f071ffc 0x9f7cfe7e00f838ff

def z751 : W := mkw 0xfffdfff6dbc006c1 0x7fffefffb6de0036 0xdfffffffff0007ff 0x0efffffffff8003f

def z752 : W := mkw 0x1d154b46120504a2 0x10e8aa5a30902825 0xff9fcfc71f071ffd 0x9ffcfe7e38f838ff

def z753 : W := mkw 0x28044fff60293feb 0x1940227ffb0149ff 0x88000fffe0001fff 0x1c40007fff0000ff

def z754 : W := mkw 0x0a4c6f6680000000 0x1052637b34000000 0x5e7e3fffe000001f 0x02f3f1ffff000000

def z755 : W := mkw 0xfdb3d9db6cb8bb04 0x3fed9ecedb65c5d8 0x2181c1c01cf8ff04 0xf90c0e0e00e7c7f8

def z756 : W := mkw 0x6ae00db809e016c1 0x4b57006dc04f00b6 0xee600ff81ce01ffe 0xdf73007fc0e700ff

def z757 : W := mkw 0xd7fdb6b4c0000000 0x2ebfedb5a6000000 0x5ffffe3fe000001b 0x02fffff1ff000000

def z758 : W := mkw 0x5db1d9d2534744eb 0x5aed8ece929a3a27 0x8181c1c0030700e4 0x040c0e0e00183807

def z759 : W := mkw 0x0800090012000480 0x0040004800900024 0xa8000fc01f001ffc 0x9d40007e00f800ff

def z760 : W := mkw 0x101ff247e41fe92e 0x1080ff923f20ff49 0x101ff007e01fe001 0x2080ff803f00ff00

def z761 : W := mkw 0x10174247041d0922 0x1080ba123820e849 0xff9fcfc71f1f1ffd 0xbffcfe7e38f8f8ff

def z762 : W := mkw 0x28000db81aa016c1 0x4940006dc0d500b6 0x88000ff81c001ffe 0x1c40007fc0e000ff

def z763 : W := mkw 0xcfe8b9001bc2c480 0xc67f45c800de1624 0xefe03fc01fe0fffc 0xdf7f01fe00ff07ff

def z764 : W := mkw 0xb81bbdb80436d6c1 0x8dc0ddedc021b6b6 0x981ffff8001ffffe 0x3cc0ffffc000ffff

def z765 : W := mkw 0x224c262488800200 0x0112613124440010 0x5e7e3e3ffc00071b 0x0af3f1f1ffe00038

def z766 : W := mkw 0x02e8f0d240000000 0x0017478692000000 0x5ffff1ffe0000017 0x02ffff8fff000000

def z767 : W := mkw 0x1db5dff6c0000000 0x38edaeffb6000000 0x5fffffffe000001f 0x02ffffffff000000

def z768 : W := mkw 0x10174247241d2922 0x1080ba123920e949 0x101ff007e01fe001 0x2080ff803f00ff00

def z769 : W := mkw 0x200200092dfafb04 0x01001000496fd7d8 0x200000001fffff00 0xf900000000fffff8

def z770 : W := mkw 0x02e8b00001424000 0x00174580000a1200 0x77fff00003ffe000 0xe3bfff80001fff00

def z771 : W := mkw 0x1d130901161d0da2 0x00e8984808b0e86d 0xff9fcfc01f1f1ffc 0xbffcfe7e00f8f8ff

def z772 : W := mkw 0x4fe009981be014c0 0x427f004cc0df00a6 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z773 : W := mkw 0xfffbbd201fd6c681 0xcfffdde900feb634 0xffffffc01ffffffc 0xfffffffe00ffffff

def z774 : W := mkw 0x28000db808a016c1 0x0940006dc04500b6 0xa8000ff81ce01ffe 0xdd40007fc0e700ff

def z775 : W := mkw 0xdf5dfff6c0000000 0x3efaefffb6000000 0x1e1fffffe000001f 0x00f0ffffff000000

def z776 : W := mkw 0x6f40dd637a8b6ea9 0x4b7a06eb1bd45b75 0x1601fe07fc1fe709 0x28b00ff03fe0ff38

def z777 : W := mkw 0x901df6f6c0000000 0x3c80efb7b6000000 0x101ff03fe0000003 0x0080ff81ff000000

def z778 : W := mkw 0x0000404b216b7868 0x00000202590b5bc3 0xf9e1f1ffe3fff8f7 0xf7cf0f8fff1fffc7

def z779 : W := mkw 0x00a0d0db616b7868 0x00050686db0b5bc3 0x91e1f1ffe3ffe0e7 0x648f0f8fff1fff07

def z780 : W := mkw 0x824cb624c0000000 0x241265b126000000 0x5e7e3e3fe000001b 0x02f3f1f1ff000000

def z781 : W := mkw 0xdffdfff6c0000000 0x3effefffb6000000 0xffffffffe30018ff 0x97ffffffff1800c7

def z782 : W := mkw 0xd5bbb0001fd6c000 0xc6addd8000feb600 0x319ff0001fffe000 0xe18cff8000ffff00

def z783 : W := mkw 0xcaecfb4709cbcda2 0xd65767da384e5e6d 0x88603fc700e0fffd 0x5c4301fe380707ff

def z784 : W := mkw 0x10b7d2df657f796a 0x1085be96fb2bfbcb 0x107ff03fe0ffe003 0x6083ff81ff07ff00

def z785 : W := mkw 0x6da009981be016c1 0x4b6d004cc0df00b6 0xef800fc01fe01ffc 0xdf7c007e00ff00ff

def z786 : W := mkw 0x024c26b4c0000000 0x28126135a6000000 0x5e7e3e3fe000001b 0x02f3f1f1ff000000

def z787 : W := mkw 0x901bb0000c96c000 0x8480dd800064b600 0x301ff0001cffe000 0xe180ff8000e7ff00

def z788 : W := mkw 0xd75b60db7ebdb868 0xc6badb06dbf5edc3 0x8e1e01fffc0018f7 0x1470f00fffe000c7

def z789 : W := mkw 0xd5b3d0db7ffff868 0xc6ad9e86dbffffc3 0xa181c1c01ffff8e4 0xf50c0e0e00ffffc7

def z790 : W := mkw 0x0f4c2f2480000000 0x007a617924000000 0x5ffe3fffe000001f 0x02fff1ffff000000

def z791 : W := mkw 0x0da0090013400480 0x006d0048009a0024 0xefe00fc01fe01ffc 0xdf7f007e00ff00ff

def z792 : W := mkw 0x7ff10db81be016c1 0x4bff886dc0df00b6 0xffffcff81fe01ffe 0xdffffe7fc0ff00ff

def z793 : W := mkw 0x6fe00db81be2d6c1 0xcb7f006dc0df16b6 0xefe00ff81fe0fffe 0xdf7f007fc0ff07ff

def z794 : W := mkw 0x15174247041d0922 0x10a8ba123820e849 0x579fc007001f0001 0x22bcfe003800f800

def z795 : W := mkw 0x7f5f2f249e948787 0x5bfaf97924f4a43c 0x061e0e001c000708 0x0830f07000e00038

def z796 : W := mkw 0xdffdfff6dbc2c000 0xfeffefffb6de1600 0x7fffffffffe0e01f 0xc3ffffffffff0700

def z797 : W := mkw 0xe24e262dacb8bb04 0xc71271316d65c5d8 0x7e7e3e3ffcf8ff1b 0xfbf3f1f1ffe7c7f8

def z798 : W := mkw 0x6fe00db8dbe016c1 0x6b7f006dc6df00b6 0xefe00ff8ffe01ffe 0xdf7f007fc7ff00ff

def z799 : W := mkw 0xd7fdb62493464000 0xc6bfedb1249a3200 0x5ffffe3fe307001b 0x02fffff1ff183800

def z800 : W := mkw 0x2a400db81be016c1 0x4952006dc0df00b6 0xee600ff81fe01ffe 0xdf73007fc0ff00ff

def z801 : W := mkw 0x2f400d201a800680 0x017a006900d40034 0xef800fc01f001ffc 0x9f7c007e00f800ff

def z802 : W := mkw 0xe2e8b4b8e9e27249 0x6f1745a5c74f1392 0x00603038e0e0e002 0x40030181c7070700

def z803 : W := mkw 0x901ff247e41fe92c 0x8480ff923f20ff49 0x101ff007e01fe001 0x2080ff803f00ff00

def z804 : W := mkw 0x0d000998122014c0 0x0068004cc09100a6 0xef800ff81f001ffe 0x9f7c007fc0f800ff

def z805 : W := mkw 0x1d174b47161d0da2 0x10e8ba5a38b0e86d 0xffffffffff1f1fff 0xbffffffffff8f8ff

def z806 : W := mkw 0x1db79b9c777675ca 0x10edbcdce3bbb3ae 0x067e3e38fce0e70a 0x4833f1f1c7e70738

def z807 : W := mkw 0x90bbb0000556c000 0x8485dd80002ab600 0x107ff00000ffe000 0x6083ff800007ff00

def z808 : W := mkw 0x08064b4704190da2 0x1040325a3820c86d 0xff9fcfc71f1f1ffd 0xbffcfe7e38f8f8ff

def z809 : W := mkw 0x00a4d2d640000000 0x00052696b2000000 0x5fffffffe000001f 0x02ffffffff000000

def z810 : W := mkw 0x2f400d281be016c1 0x417a006940df00b6 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z811 : W := mkw 0xc2eab4b1d61d0da2 0x2e1755a58eb0e86d 0xa0603038ff1f1fe2 0xbd030181c7f8f8ff

def z812 : W := mkw 0x6f4c2f249a800681 0x4b7a617924d40034 0x5e7e3e3ffc00071b 0x0af3f1f1ffe00038

def z813 : W := mkw 0x200200092cb9bb6c 0x010010004965cddb 0xa00000001cf8ffe0 0xfd00000000e7c7ff

def z814 : W := mkw 0x1d174b47161d0da2 0x10e8ba5a38b0e86d 0xa79fcfc01f1f1fec 0xbd3cfe7e00f8f8ff

def z815 : W := mkw 0x6da209993ff8bfc5 0x4b6d104cc9ffc5fe 0xa18001c01ff8ffe4 0xfd0c000e00ffc7ff

def z816 : W := mkw 0xd7fbb0001fd6c4c1 0xc6bfdd8000feb626 0xf7fff0001fffe0e0 0xe7bfff8000ffff07

def z817 : W := mkw 0xd7fbb000dfd6c000 0xe6bfdd8006feb600 0x77fff000ffffe000 0xe3bfff8007ffff00

def z818 : W := mkw 0x4da0099012000480 0x0a6d004c80900024 0xef800fc01f001ffc 0x9f7c007e00f800ff

def z819 : W := mkw 0xd75b20001e948000 0xc6bad90000f4a400 0x77fff0001fffe000 0xe3bfff8000ffff00

def z820 : W := mkw 0xd5bbb0001756c000 0xc6addd8000bab600 0x71fff00003ffe000 0xe38fff80001fff00

def z821 : W := mkw 0x000200092cb8b800 0x000010004965c5c0 0x200000001cf8f800 0xf100000000e7c7c0

def z822 : W := mkw 0x1f5d6ff6c0000000 0x38faeb7fb6000000 0x5fffffffe000001f 0x02ffffffff000000

def z823 : W := mkw 0x2da00db8136016c1 0x096d006dc09b00b6 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z824 : W := mkw 0xd7fbb0901fd6c040 0xc6bfdd8480feb602 0xf7fff1c01fffe0e4 0xe7bfff8e00ffff07

def z825 : W := mkw 0x024ab0000c92c000 0x0012558000649600 0x767ff0001cffe000 0xe3b3ff8000e7ff00

def z826 : W := mkw 0xdd174b47161d0da2 0xd6e8ba5a38b0e86d 0xff9fcfc71f1f1ffd 0xbffcfe7e38f8f8ff

def z827 : W := mkw 0xdffdfff6d2000480 0x3effefffb6900024 0x5ffffffffc00071f 0x0affffffffe00038

def z828 : W := mkw 0x4fe009901bc004c1 0x4a7f004c80de0026 0xefe00fc01fe01ffc 0xdf7f007e00ff00ff

def z829 : W := mkw 0x3f596d6abaa5b6a6 0x11facb6b55d52db5 0x81e1f1f8e3e7e0e6 0x440f0f8fc71f3f07

def z830 : W := mkw 0x901df2d6c0000000 0x3480ef96b6000000 0x181ff1ffe0000017 0x00c0ff8fff000000

def z831 : W := mkw 0x224e262dacb9bb24 0x011271316d65cdd9 0xfe7e3e3ffffffffb 0xfff3f1f1ffffffff

def z832 : W := mkw 0x9dbdfbd6c0000000 0x34edefdeb6000000 0x5fffffffe000001f 0x02ffffffff000000

def z833 : W := mkw 0xddb1d9d2534744ea 0xd6ed8ece929a3a27 0x8181c1c0030700e4 0x040c0e0e00183807

def z834 : W := mkw 0x02ecb62481424000 0x001765b1240a1200 0x7ffffe3fe3ffe01b 0xe3fffff1ff1fff00

def z835 : W := mkw 0x10174247641d292a 0x1080ba123b20e949 0x101fc007e01f0001 0x2080fe003f00f800

def z836 : W := mkw 0xd5b390001fd6c000 0xc6ad9c8000feb600 0x779fc0001fffe000 0xe3bcfe0000ffff00

def z837 : W := mkw 0xfff9bdb81be6d6c1 0xcfffcdedc0df36b6 0xefe1fff81fe7fffe 0xdf7f0fffc0ff3fff

def z838 : W := mkw 0x200200093ebcbb04 0x0100100049f5e5d8 0x200000001fffff00 0xf900000000fffff8

def z839 : W := mkw 0x5ffd6ff680000000 0x1affeb7fb4000000 0x5fffffffe000001f 0x02ffffffff000000

def z840 : W := mkw 0xd75d262480000000 0x06bae93124000000 0x5e7e3e3fe000001b 0x02f3f1f1ff000000

def z841 : W := mkw 0x0248200000000000 0x0012410000000000 0x5e7e303fe0000013 0x02f3f181ff000000

def z842 : W := mkw 0x6fe82db81be096c1 0x4b7f416dc0df04b6 0xefe03ff81fe0fffe 0xdf7f01ffc0ff07ff

def z843 : W := mkw 0xdffbb9001fd6c480 0xc6ffddc800feb624 0x77fffe001fffe708 0xebbffff000ffff38

def z844 : W := mkw 0xd2fbb0000dd6c000 0xc697dd80006eb600 0x71fff00003ffe000 0xe38fff80001fff00

def z845 : W := mkw 0x200200092cbbfb2c 0x010010004965dfd9 0x200000001cffff00 0xf900000000e7fff8

def z846 : W := mkw 0xdffdfff6d34744ea 0x3effefffb69a3a27 0xdfffffffe30700ff 0x06ffffffff183807

def z847 : W := mkw 0x925df666c0000000 0x3492efb336000000 0x107ff03fe0000003 0x0083ff81ff000000

def z848 : W := mkw 0x00a0d04b216b7820 0x00050682590b5bc1 0xf9e1f1ffe3fff8f7 0xf7cf0f8fff1fffc7

def z849 : W := mkw 0xdffbbdb0dfd6c000 0xeeffdded86feb600 0x7ffffff8ffffe01e 0xe3ffffffc7ffff00

def z850 : W := mkw 0x08064ff6dfd6c000 0xf840327fb6feb600 0x28000fffffffe01f 0xe140007fffffff00

def z851 : W := mkw 0xdffdfff6c0000480 0x3effefffb6000024 0xdfffffffe0001fff 0x1effffffff0000ff

def z852 : W := mkw 0xdffdbfb480000000 0x0effedfda4000000 0x5fffffffe000001f 0x02ffffffff000000

def z853 : W := mkw 0xdffdfff6c0010020 0x3effefffb6000801 0xdfffffffe30700ff 0x06ffffffff183807

def z854 : W := mkw 0xefe82db81be096c1 0xcf7f416dc0df04b6 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z855 : W := mkw 0xd7fdf6f6c0000000 0x06bfefb7b6000000 0x5fffffffe000001f 0x02ffffffff000000

def z856 : W := mkw 0xdffdbf2480000000 0x3effedf924000000 0x5ffffe3fe000001b 0x02fffff1ff000000

def z857 : W := mkw 0x901ff247c41fc922 0xb480ff923e20fe49 0x101ff007e01fe001 0x2080ff803f00ff00

def z858 : W := mkw 0x6fe00db01a800681 0x4b7f006d80d40034 0xefe00ff81f001ffe 0x9f7f007fc0f800ff

def z859 : W := mkw 0x4d00090012000481 0x4a68004800900024 0xef800fc01f001ffc 0x9f7c007e00f800ff

def z860 : W := mkw 0xd7fdf666c0000000 0x36bfefb336000000 0x5ffffe3fe000001b 0x02fffff1ff000000

def z861 : W := mkw 0x02ec26b480000000 0x00176135a4000000 0x5ffe3fffe000001f 0x02fff1ffff000000

def z862 : W := mkw 0xd5b7d247175f4922 0xd6adbe9238bafa49 0x119fc007031f0001 0x208cfe003818f800

def z863 : W := mkw 0x4fe00db01bc00480 0x4a7f006d80de0024 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z864 : W := mkw 0x2d000908122016c1 0x01680048409100b6 0xef800fc01f001ffc 0x9f7c007e00f800ff

def z865 : W := mkw 0x6fe00db809e01240 0x0b7f006dc04f0092 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z866 : W := mkw 0x22e004b81be016c1 0x41170025c0df00b6 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z867 : W := mkw 0x18154ff6c0000000 0x38c0aa7fb6000000 0x181fcfffe000001f 0x00c0fe7fff000000

def z868 : W := mkw 0x024c262480000000 0x0012613124000000 0x107e303fe0000003 0x0083f181ff000000

def z869 : W := mkw 0x28044b4f20293fa6 0x1140225a790149fd 0x88000fc700001ffd 0x1c40007e380000ff

def z870 : W := mkw 0x10174247c41d0922 0x3080ba123e20e849 0x101fc007e01f0001 0x2080fe003f00f800

def z871 : W := mkw 0x2d0209093eb8bf84 0x0168104849f5c5fc 0xef800fc01ff8fffc 0xff7c007e00ffc7ff

def z872 : W := mkw 0xdffbb9001fd6c480 0xc6ffddc800feb624 0xf7fff1c01fffe0e4 0xe7bfff8e00ffff07

def z873 : W := mkw 0x024c6666c0000000 0x3012633336000000 0x5e7e3e3fe000001b 0x02f3f1f1ff000000

def z874 : W := mkw 0x1017d247041f4922 0x1080be923820fa49 0x101ff007001fe001 0x2080ff803800ff00

def z875 : W := mkw 0x28044fffe0293fed 0x0940227fff0149ff 0x88000fffe0001fff 0x1c40007fff0000ff

def z876 : W := mkw 0x6fe00db81aa01680 0x0b7f006dc0d500b4 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z877 : W := mkw 0x00a09099216a7840 0x00050484c90b53c2 0xf9e1f1ffe3fff8f7 0xf7cf0f8fff1fffc7

def z878 : W := mkw 0x72f746ff0dfd1b63 0x5b97ba37f86fe8db 0x107fc03f00ff0003 0x6083fe01f807f800

def z879 : W := mkw 0x901df666c0000000 0x3480efb336000000 0x181ffe3fe000001b 0x00c0fff1ff000000

def z880 : W := mkw 0x200200092438bb04 0x010010004921c5d8 0x000000000018ff00 0x380000000000c7f8

def z881 : W := mkw 0x6fe00db81be016c1 0x4b7f006dc0df00b6 0x8f800ff81f001ffe 0x1c7c007fc0f800ff

def z882 : W := mkw 0xdffbb9001fd6c000 0xc6ffddc800feb600 0x7fffffc01fffe01c 0xe3fffffe00ffff00

def z883 : W := mkw 0xdffdfff6c00004c1 0x3effefffb6000026 0xdfffffffe00000ff 0x06ffffffff000007

def z884 : W := mkw 0xfffdfff6c0000304 0x3fffefffb6000018 0x5fffffffe000071f 0x0affffffff000038

def z885 : W := mkw 0x6f400d201a800681 0x4b7a006900d40034 0x8e000fc01c001ffc 0x1c70007e00e000ff

def z886 : W := mkw 0xb01df24edbe016c1 0x7580ef9276df00b6 0xb01ff007ffe01fe1 0xdd80ff803fff00ff

def z887 : W := mkw 0x200200092dfafb04 0xc1001000496fd7d8 0x200000001cf8ff00 0xf900000000e7c7f8

def z888 : W := mkw 0x6fe82db89be016c1 0x4b7f416dc4df00b6 0xefe03ff8ffe01ffe 0xdf7f01ffc7ff00ff

def z889 : W := mkw 0xe2e8b4b8e9e2f24c 0x2f1745a5c74f1792 0x00603038e0e0e002 0x40030181c7070700

def z890 : W := mkw 0xd2fbb0000dd6c000 0xc697dd80006eb600 0x767ff0001cffe000 0xe3b3ff8000e7ff00

def z891 : W := mkw 0x6fe09db85be256c9 0x4b7f04edc2df12b6 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z892 : W := mkw 0xefe8bdb8bbe2f6c5 0xcf7f45edc5df17b6 0xefe03ff8ffe0fffe 0xdf7f01ffc7ff07ff

def z893 : W := mkw 0x15b390001fd6c000 0xc0ad9c8000feb600 0x77fff0001fffe000 0xe3bfff8000ffff00

def z894 : W := mkw 0x200200092df8bb45 0x41001000496fc5da 0x200000001cf8ff00 0xf900000000e7c7f8

def z895 : W := mkw 0x1d154f6680000000 0x10e8aa7b34000000 0x5f9fcfffe000001f 0x02fcfe7fff000000

def z896 : W := mkw 0xd7fbb0001fd6c000 0xc6bfdd8000feb600 0x7ffff03fffffe013 0xe3ffff81ffffff00

def z897 : W := mkw 0xd7fbb4209fd6c000 0xeebfdda104feb600 0x77fff0001fffe000 0xe3bfff8000ffff00

def z898 : W := mkw 0x7ff10db81be416c1 0x4bff886dc0df20b6 0xefe1cff81fe71ffe 0xdf7f0e7fc0ff38ff

def z899 : W := mkw 0x2d000d2812201680 0x01680069409100b4 0xef800ff81f001ffe 0x9f7c007fc0f800ff

def z900 : W := mkw 0x4fe00db0134004c1 0x4a7f006d809a0026 0xefe00ff81f001ffe 0x9f7f007fc0f800ff

def z901 : W := mkw 0x6fe00db01bc006c1 0x4b7f006d80de0036 0xef800fc01f001ffc 0x9f7c007e00f800ff

def z902 : W := mkw 0x4f4009001a800480 0x427a004800d40024 0xef800fc01f001ffc 0x9f7c007e00f800ff

def z903 : W := mkw 0x224a24292cb8ba00 0x011251214965c5d0 0x7e7e3e3ffcf8ff1b 0xfbf3f1f1ffe7c7f8

def z904 : W := mkw 0xfff9bdb81be256c1 0x4fffcdedc0df12b6 0xfffffff81ffffffe 0xffffffffc0ffffff

def z905 : W := mkw 0x325f666facbdbb26 0x1192fb337d65edd9 0x107ff03fe0ffe003 0x6083ff81ff07ff00

def z906 : W := mkw 0x9017d247041f4922 0x9480be923820fa49 0x101fc007001f0001 0x2080fe003800f800

def z907 : W := mkw 0xd7fbb0001fd6c000 0xc6bfdd8000feb600 0x279fc0001fffe000 0xe13cfe0000ffff00

def z908 : W := mkw 0x000442dfe0293868 0x30002216ff0149c3 0x880001ffe00018f7 0x1440000fff0000c7

def z909 : W := mkw 0x6f420d293eb8bf85 0x4b7a106949f5c5fc 0x26000e001cf8ff08 0xf930007000e7c7f8

def z910 : W := mkw 0x1513000017564000 0x00a8980000bab200 0x779fc0001fffe000 0xe3bcfe0000ffff00

def z911 : W := mkw 0x0000d04b602b7828 0x000006825b015bc1 0xf9e1f1ffe3fff8f7 0xf7cf0f8fff1fffc7

def z912 : W := mkw 0xdffdfff6d34644c1 0xfeffefffb69a3226 0xdfffffffe30700ff 0x06ffffffff183807

def z913 : W := mkw 0xd7fbb0001fd6c480 0xc6bfdd8000feb624 0xf7fff0001fffffe0 0xffbfff8000ffffff

def z914 : W := mkw 0xd7fbb0000dd6c000 0xc6bfdd80006eb600 0x57fff00000ffe000 0x62bfff800007ff00

def z915 : W := mkw 0x024c262480000000 0x0012613124000000 0x7e7e3e3fe0f8e01b 0xe3f3f1f1ff07c700

def z916 : W := mkw 0x1d174b4616140480 0x10e8ba5a30b0a024 0xff9fcfc71f1f1ffd 0xbffcfe7e38f8f8ff

def z917 : W := mkw 0x4da00998136014c1 0x4a6d004cc09b00a6 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z918 : W := mkw 0xdffdfff6dbc00480 0x7effefffb6de0024 0xffffffffffe01fff 0xdfffffffffff00ff

def z919 : W := mkw 0x200200093ffeffc5 0xc100100049fff7fe 0xa00000001fffffe0 0xfd00000000ffffff

def z920 : W := mkw 0x901df246c0000000 0x3480ef9236000000 0x587ff03fe0000013 0x02c3ff81ff000000

def z921 : W := mkw 0xdffdfff6c9c2c000 0xfeffefffb64e1600 0x7fffffffe3ffe01f 0xe3ffffffff1fff00

def z922 : W := mkw 0x00a0009801601040 0x00050004c00b0082 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z923 : W := mkw 0xd7fbb00017564000 0x06bfdd8000bab200 0x77fff0001fffe000 0xe3bfff8000ffff00

def z924 : W := mkw 0xc2ecf6f6c0000000 0x2e1767b7b6000000 0x5fffffffe000001f 0x02ffffffff000000

def z925 : W := mkw 0x2a400db808a016c1 0x0952006dc04500b6 0x8e000ff81c001ffe 0x1c70007fc0e000ff

def z926 : W := mkw 0xcfecbfb4c0000000 0x2e7f65fda6000000 0x5ffe3fffe000001f 0x02fff1ffff000000

def z927 : W := mkw 0x200200093ebcbf86 0x0100100049f5e5fc 0x200000001cf8ff00 0xf900000000e7c7f8

def z928 : W := mkw 0xddb1990013464480 0xc6ed8cc8009a3224 0xef81cfc01f071ffc 0x9f7c0e7e00f838ff

def z929 : W := mkw 0x975bb0001e96c000 0x84badd8000f4b600 0x77fff0001fffe000 0xe3bfff8000ffff00

def z930 : W := mkw 0xfffdfff6dbc00681 0x7fffefffb6de0034 0x7fffffffffe0071f 0xcbffffffffff0038

def z931 : W := mkw 0x2d000db81be016c1 0x4968006dc0df00b6 0xef800ff81fe01ffe 0xdf7c007fc0ff00ff

def z932 : W := mkw 0x10174247a41d2926 0x1080ba123d20e949 0x101fc007e01f0001 0x2080fe003f00f800

def z933 : W := mkw 0xf7fbb4209fd6c204 0xc7bfdda104feb610 0x77fff0001fffe000 0xe3bfff8000ffff00

def z934 : W := mkw 0x0d000908136014c0 0x00680048409b00a6 0xef800fc01fe01ffc 0xdf7c007e00ff00ff

def z935 : W := mkw 0x024c66f6c0000000 0x00126337b6000000 0x5e7e3fffe000001f 0x02f3f1ffff000000

def z936 : W := mkw 0x125b20000c948000 0x0092d9000064a400 0x767ff0001cffe000 0xe3b3ff8000e7ff00

def z937 : W := mkw 0x28000db8122016c1 0x0940006dc09100b6 0xa8000ff81f001ffe 0x9d40007fc0f800ff

def z938 : W := mkw 0x224c262ca8a0b204 0x0112613165450590 0x7e7e3e3ffce0ff1b 0xdbf3f1f1ffe707f8

def z939 : W := mkw 0x0004020400000000 0x0000201020000000 0x5e7e3e3fe000001b 0x02f3f1f1ff000000

def z940 : W := mkw 0xdffd2fb480000000 0x3effe97da4000000 0x5ffe3fffe000001f 0x02fff1ffff000000

def z941 : W := mkw 0x9a5dfff6c0000000 0x3cd2efffb6000000 0x5e7fffffe000001f 0x02f3ffffff000000

def z942 : W := mkw 0x0006424704190920 0x000032123820c849 0x101fc007001f0001 0x2080fe003800f800

def z943 : W := mkw 0x024e26258c988900 0x001271312c64c448 0x7e7e3e3ffcf8ff1b 0xfbf3f1f1ffe7c7f8

def z944 : W := mkw 0xdffbbdb01fd6c4c1 0xceffdded80feb626 0xfffffff81fffe0fe 0xe7ffffffc0ffff07

def z945 : W := mkw 0x0d00090812201480 0x00680048409100a4 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z946 : W := mkw 0x2d000d2012000681 0x0968006900900034 0xef800fc01f001ffc 0x9f7c007e00f800ff

def z947 : W := mkw 0x2006020d2cb8bb04 0x010030106965c5d8 0x7e7e3e3ffcf8ff1b 0xfbf3f1f1ffe7c7f8

def z948 : W := mkw 0xdffdff6680000000 0x16ffeffb34000000 0x5fffffffe000001f 0x02ffffffff000000

def z949 : W := mkw 0x200200093ebcbb04 0xc100100049f5e5d8 0x200000001cf8ff00 0xf900000000e7c7f8

def z950 : W := mkw 0x224e262dacb8bb04 0x011271316d65c5d8 0x167e3e3ffcf8e70b 0x68b3f1f1ffe7c738

def z951 : W := mkw 0xdf5f2f249e948582 0xfefaf97924f4a42c 0x061e0e001c000708 0x0830f07000e00038

def z952 : W := mkw 0x901ff247041d0922 0x1480ff923820e849 0x101ff007001f0001 0x2080ff803800f800

def z953 : W := mkw 0xddb1d9d2534644c1 0xfeed8ece929a3226 0x8181c1c0030700e4 0x040c0e0e00183807

def z954 : W := mkw 0x000c262480000000 0x0000613124000000 0x181e3e3fe000001b 0x00c0f1f1ff000000

def z955 : W := mkw 0xd2fbb0001fd6c000 0xc697dd8000feb600 0x307ff0001fffe000 0xe183ff8000ffff00

def z956 : W := mkw 0x6fe00db81be016c1 0x4b7f006dc0df00b6 0xffe03fffffe01fff 0xdfff01ffffff00ff

def z957 : W := mkw 0x00020009257b7968 0x00001000492bdbcb 0xa00000001fffffe0 0xfd00000000ffffff

def z958 : W := mkw 0xdffd6ff6c0000000 0x3effeb7fb6000000 0x4ffe0fffe000001f 0x027ff07fff000000

def z959 : W := mkw 0xdffdfff6d2000000 0x3effefffb6900000 0x7fffffffff00001f 0x83fffffffff80000

def z960 : W := mkw 0x024c262488808000 0x0012613124440400 0x5e7e3e3fe0e0e01b 0x42f3f1f1ff070700

def z961 : W := mkw 0x10174247241da926 0x1080ba123920ed49 0x101fc007001fe001 0x2080fe003800ff00

def z962 : W := mkw 0xdf5dff66c0000000 0x3efaeffb36000000 0x5e7ffe3fe000001b 0x02f3fff1ff000000

def z963 : W := mkw 0x175b20001fd6c000 0xc0bad90000feb600 0x77fff0001fffe000 0xe3bfff8000ffff00

def z964 : W := mkw 0x00020009257f796a 0x00001000492bfbcb 0xa000000003fff8e0 0xf5000000001fffc7

def z965 : W := mkw 0x00020009257ff868 0x80001000492bffc3 0xa000000003fff8e0 0xf5000000001fffc7

def z966 : W := mkw 0x000e6247e419a92c 0x000073123f20cd49 0x101e3007e018e001 0x2080f1803f00c700

def z967 : W := mkw 0xfffdfff6c8800200 0x3fffefffb6440010 0x5ffffffffc00071f 0x0affffffffe00038

def z968 : W := mkw 0x1d174b4704190920 0x10e8ba5a3820c849 0xff9fcfc71f1f1ffd 0xbffcfe7e38f8f8ff

def z969 : W := mkw 0x200200093ff8bb04 0x4100100049ffc5d8 0x200000001ff8ff00 0xf900000000ffc7f8

def z970 : W := mkw 0xefe8bdb8fbe0b6c5 0x6f7f45edc7df05b6 0xefe03ff8ffe0fffe 0xdf7f01ffc7ff07ff

def z971 : W := mkw 0x1d11090012040482 0x10e8884800902024 0xef800fc01f001ffc 0x9f7c007e00f800ff

def z972 : W := mkw 0x175d262480000000 0x00bae93124000000 0x5ffffe3fe000001b 0x02fffff1ff000000

def z973 : W := mkw 0x02ecb6b4c0000000 0x001765b5a6000000 0x5e7e3e3fe000001b 0x02f3f1f1ff000000

def z974 : W := mkw 0x024e262da4383900 0x001271316d21c1c8 0x7e7e3e3ffcf8ff1b 0xfbf3f1f1ffe7c7f8

def z975 : W := mkw 0xd7fbb0905fd6c048 0xc6bfdd8482feb602 0x77fff0001fffe000 0xe3bfff8000ffff00

def z976 : W := mkw 0x15174247161d0920 0x00a8ba1238b0e849 0xff9fcfc71f1f1ffd 0xbffcfe7e38f8f8ff

def z977 : W := mkw 0x200200092cbdbb26 0x010010004965edd9 0x200000001cffff00 0xf900000000e7fff8

def z978 : W := mkw 0xd7fdf6f6c0000000 0x3ebfefb7b6000000 0x57fff03fe0000003 0x02bfff81ff000000

def z979 : W := mkw 0xd7f9b00013464000 0xc6bfcd80009a3200 0x77fff00003ffe000 0xe3bfff80001fff00

def z980 : W := mkw 0xd7fbb0001fd6c582 0xc6bfdd8000feb62c 0x77fff0001fffe700 0xebbfff8000ffff38

def z981 : W := mkw 0xdffdfff6c0000000 0x3effefffb6000000 0x167ffe3fe000000b 0x00b3fff1ff000000

def z982 : W := mkw 0x4fecfff6c0000000 0x0a7f67ffb6000000 0x5fffffffe000001f 0x02ffffffff000000

def z983 : W := mkw 0x224e262dacbdbb26 0x011271316d65edd9 0x7e7e3e3ffcffff1b 0xfbf3f1f1ffe7fff8

def z984 : W := mkw 0x901bb0000dd6c000 0xc480dd80006eb600 0x101ff00000ffe000 0x6080ff800007ff00

def z985 : W := mkw 0x000e6247a419a924 0x000073123d20cd49 0x101ff007e01fe001 0x2080ff803f00ff00

def z986 : W := mkw 0xdffbb9001fd6c000 0xfeffddc800feb600 0x77fff0001fffe000 0xe3bfff8000ffff00

def z987 : W := mkw 0xdffdfff6c0050022 0x3effefffb6002801 0x5fffffffe007001f 0x02ffffffff003800

def z988 : W := mkw 0x6da00db8136016c1 0x4b6d006dc09b00b6 0xef800ff81f001ffe 0x9f7c007fc0f800ff

def z989 : W := mkw 0xc2ecb62489c2c000 0xc61765b1244e1600 0x5e7e3e3fe0e0e01b 0x42f3f1f1ff070700

def z990 : W := mkw 0x6fe00db83be0b6c5 0x4b7f006dc1df05b6 0xefe00ff81fe0fffe 0xdf7f007fc0ff07ff

def z991 : W := mkw 0x92fdf6f6c0000000 0x3497efb7b6000000 0x5fffffffe000001f 0x02ffffffff000000

def z992 : W := mkw 0x28044fffe0293b6c 0x3940227fff0149db 0x88000fffe0001fff 0x1c40007fff0000ff

def z993 : W := mkw 0x224e262dacb9bb6c 0x011271316d65cddb 0xfe7e3e3ffcf8fffb 0xfff3f1f1ffe7c7ff

def z994 : W := mkw 0x224200092cb8bb04 0x011210004965c5d8 0x666000001cf8ff00 0xfb33000000e7c7f8

def z995 : W := mkw 0x10b3900005564000 0x00859c80002ab200 0x71fff00003ffe000 0xe38fff80001fff00

def z996 : W := mkw 0xdd174b47161d0da2 0x3ee8ba5a38b0e86d 0xff9fcfc71f1f1ffd 0xbffcfe7e38f8f8ff

def z997 : W := mkw 0x0f4c2f2492000480 0x007a617924900024 0xfffe3fffff001fff 0x9ffff1fffff800ff

def z998 : W := mkw 0xdffdfff6c9c00000 0x7effefffb64e0000 0x5fffffffe0e0001f 0x42ffffffff070000

def z999 : W := mkw 0xf5b390093ffefb04 0xc7ad9c8049fff7d8 0x2181c0001fffff00 0xf90c0e0000fffff8

def z1000 : W := mkw 0x40a0d0db616b7869 0x4a050686db0b5bc3 0xf9e1f1ffe3fff8f7 0xf7cf0f8fff1fffc7

def z1001 : W := mkw 0x6fe8bdb8fbe2f6cd 0x4b7f45edc7df17b6 0xefe03ff8ffe0fffe 0xdf7f01ffc7ff07ff

def z1002 : W := mkw 0x6f400d281aa01681 0x4b7a006940d500b4 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z1003 : W := mkw 0x1f5d6f66920504a2 0x10faeb7b34902825 0xdfffffffe30700ff 0x06ffffffff183807

def z1004 : W := mkw 0x1d154b4600000000 0x10e8aa5a30000000 0x5fffffffe000001f 0x02ffffffff000000

def z1005 : W := mkw 0x08044bdf60293868 0x1040225efb0149c3 0x88000fffe00018ff 0x1440007fff0000c7

def z1006 : W := mkw 0x98bdfff6c0000000 0x3cc5efffb6000000 0x59ffffffe000001f 0x02cfffffff000000

def z1007 : W := mkw 0x28a00db81be016c1 0x4945006dc0df00b6 0xe9e00ff81fe01ffe 0xdf4f007fc0ff00ff

def z1008 : W := mkw 0x925bb0000c96c000 0x8492dd800064b600 0x107ff00000ffe000 0x6083ff800007ff00

def z1009 : W := mkw 0x00020009377f7868 0x0000100049bbfbc3 0xa00000001ffff8e0 0xf500000000ffffc7

def z1010 : W := mkw 0xdffdfff6c8808000 0xfeffefffb6440400 0x5fffffffe000001f 0x02ffffffff000000

def z1011 : W := mkw 0x0d064b4716190da0 0x0068325a38b0c86d 0xff9fcfc71f1f1ffd 0xbffcfe7e38f8f8ff

def z1012 : W := mkw 0xefe8bdb87be2f6c9 0xcf7f45edc3df17b6 0xefe03ff8ffe0fffe 0xdf7f01ffc7ff07ff

def z1013 : W := mkw 0x20a2d0db6dfbfb6c 0x01051686db6fdfdb 0xa181c1c01fffffe4 0xfd0c0e0e00ffffff

def z1014 : W := mkw 0x224c262480000304 0x0112613124000018 0x5e7e3e3fe000071b 0x0af3f1f1ff000038

def z1015 : W := mkw 0x20a0d0db616b7b6c 0x01050686db0b5bdb 0xf9e1f1ffe3fffff7 0xffcf0f8fff1fffff

def z1016 : W := mkw 0xfff19db81be016c1 0x4fff8cedc0df00b6 0xefe1cff81fe01ffe 0xdf7f0e7fc0ff00ff

def z1017 : W := mkw 0xf7fbb4201fd6c200 0xc7bfdda100feb610 0x77fffe001fffe708 0xebbffff000ffff38

def z1018 : W := mkw 0xfff92db81be016c1 0x4fffc96dc0df00b6 0xeffe0ff81fe01ffe 0xdf7ff07fc0ff00ff

def z1019 : W := mkw 0xdffdfff6d34344e9 0x7effefffb69a1a27 0xdfffffffe30700ff 0x06ffffffff183807

def z1020 : W := mkw 0x00064247041d0922 0x100032123820e849 0x00000007001f0001 0x200000003800f800

def z1021 : W := mkw 0xdffdfff6c0064000 0xbeffefffb6003200 0x5fffffffe007001f 0x02ffffffff003800

def z1022 : W := mkw 0x2240042808a01200 0x0112002140450090 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z1023 : W := mkw 0xdffdfff6d2040482 0x3effefffb6902024 0x5fffffffe000001f 0x02ffffffff000000

def z1024 : W := mkw 0x224e262dacb8bb04 0x011271316d65c5d8 0xfffe3ffffff8ffff 0xfffff1ffffffc7ff

def z1025 : W := mkw 0xe2e8b4b8e9e2f24c 0xc71745a5c74f1792 0x00603038e0e0e002 0x40030181c7070700

def z1026 : W := mkw 0x1017d247441f492a 0x1080be923a20fa49 0x101fc007001f0001 0x2080fe003800f800

def z1027 : W := mkw 0x4fec2fb4934004c1 0x4a7f617da49a0026 0xdffe3fffe30000ff 0x06fff1ffff180007

def z1028 : W := mkw 0x6fe00db83be036c1 0x4b7f006dc1df01b6 0xefe03ff8ffe0fffe 0xdf7f01ffc7ff07ff

def z1029 : W := mkw 0xefe8bdb81be2d6c1 0xcf7f45edc0df16b6 0xffe1fff81ffffffe 0xffff0fffc0ffffff

def z1030 : W := mkw 0x10174247041d0922 0x1080ba123820e849 0x001e000700000001 0x0000f00038000000

def z1031 : W := mkw 0x6fe09db81be016c1 0x4b7f04edc0df00b6 0xffe1fff81fe01ffe 0xdfff0fffc0ff00ff

def z1032 : W := mkw 0x125d666680000000 0x1092eb3334000000 0x5e7ffe3fe000001b 0x02f3fff1ff000000

def z1033 : W := mkw 0xdffdfff6d34004c1 0x7effefffb69a0026 0xffffffffff001fff 0x9ffffffffff800ff

def z1034 : W := mkw 0x200200092dfafb4c 0x01001000496fd7da 0x200000001cf8ff00 0xf900000000e7c7f8

def z1035 : W := mkw 0x2d000db8122016c1 0x0968006dc09100b6 0x8e000ff81c001ffe 0x1c70007fc0e000ff

def z1036 : W := mkw 0xdffbb9901fd6c4c1 0xceffddcc80feb626 0xffffffc01ffffffc 0xfffffffe00ffffff

def z1037 : W := mkw 0xdffbbdb01fd6c480 0xceffdded80feb624 0xfffffff81ffffffe 0xffffffffc0ffffff

def z1038 : W := mkw 0x67e200093ff8bb04 0x433f100049ffc5d8 0x67e000001ff8ff00 0xfb3f000000ffc7f8

def z1039 : W := mkw 0xdffdfff6c0024000 0x3effefffb6001200 0x5fffffffe01fe01f 0x22ffffffff00ff00

def z1040 : W := mkw 0x5ff54ff6c0000000 0x3affaa7fb6000000 0x5fffcfffe000001f 0x02fffe7fff000000

def z1041 : W := mkw 0x2246062d2cb83b00 0x011230316965c1d8 0x7e7e3e3ffcf8ff1b 0xfbf3f1f1ffe7c7f8

def z1042 : W := mkw 0xdf5d6ff6c0000000 0x3efaeb7fb6000000 0x5e7e3fffe000001f 0x02f3f1ffff000000

def z1043 : W := mkw 0xfffbbdb01fd6c6c1 0xcfffdded80feb636 0xf7ffffc01fffe7ec 0xefbffffe00ffff3f

def z1044 : W := mkw 0x0d00090012000480 0x0068004800900024 0x8e000fc01c001ffc 0x1c70007e00e000ff

def z1045 : W := mkw 0x1d170b0416140582 0x10e8b85820b0a02c 0xff9fcfc01f1f1ffc 0xbffcfe7e00f8f8ff

def z1046 : W := mkw 0x6f400d281be016c1 0x4b7a006940df00b6 0xef800fc01fe01ffc 0xdf7c007e00ff00ff

def z1047 : W := mkw 0x0006424704190922 0x100032123820c849 0x101e000700180001 0x2080f0003800c000

def z1048 : W := mkw 0xdffdfff6dbc004c1 0x7effefffb6de0026 0xffffffffffe000ff 0xc7ffffffffff0007

def z1049 : W := mkw 0x1db3d9db777f7dea 0x10ed9ecedbbbfbef 0xa181c1c01fffffe4 0xfd0c0e0e00ffffff

def z1050 : W := mkw 0xd7fbb0905fd6c000 0xc6bfdd8482feb600 0x77fff038ffffe002 0xe3bfff81c7ffff00

def z1051 : W := mkw 0x9017d247441d0922 0x3480be923a20e849 0x101fc007001f0001 0x2080fe003800f800

def z1052 : W := mkw 0x0f400d2012000480 0x007a006900900024 0xefe00ff81f001ffe 0x9f7f007fc0f800ff

def z1053 : W := mkw 0x080c6ff6c0000000 0x3840637fb6000000 0x181e3fffe000001f 0x00c0f1ffff000000

def z1054 : W := mkw 0x101f6247041d8922 0x1080fb123820ec49 0x101ff007001fe001 0x2080ff803800ff00

def z1055 : W := mkw 0xdffdfff6c0000582 0x3effefffb600002c 0x5fffffffe000071f 0x0affffffff000038

def z1056 : W := mkw 0x57f300001fd6c000 0xc2bf980000feb600 0x77ffc0001fffe000 0xe3bffe0000ffff00

def z1057 : W := mkw 0x224e262dacb8bb04 0x011271316d65c5d8 0x0e7e3e3ffce0ff1b 0x5873f1f1ffe707f8

def z1058 : W := mkw 0xfffdfff6da800681 0x7fffefffb6d40034 0xffffffffff001fff 0x9ffffffffff800ff

def z1059 : W := mkw 0x2f400db81aa016c1 0x097a006dc0d500b6 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z1060 : W := mkw 0x200200092cb8bb04 0x010010004965c5d8 0x0000000000f8e000 0x600000000007c700

def z1061 : W := mkw 0x1d174b47161d0da2 0x10e8ba5a38b0e86d 0xffffffc71ffffffd 0xfffffffe38ffffff

def z1062 : W := mkw 0x0000000000000000 0x0000000000000000 0xef800fc01f001ffc 0x9f7c007e00f800ff

def z1063 : W := mkw 0x1d170b05161c0d80 0x00e8b85828b0e06c 0xff9fcfc71f1f1ffd 0xbffcfe7e38f8f8ff

def z1064 : W := mkw 0x1d11090012000480 0x00e8884800900024 0xff9fcfc01f001ffc 0x9ffcfe7e00f800ff

def z1065 : W := mkw 0x28044fffe0293fee 0x1140227fff0149ff 0x88000fffe0001fff 0x1c40007fff0000ff

def z1066 : W := mkw 0xdff9f9d240000000 0x3effcfce92000000 0x5ffff1ffe0000017 0x02ffff8fff000000

def z1067 : W := mkw 0x2006062dacb8bb04 0x010030316d65c5d8 0x20000e001cf8ff08 0xf900007000e7c7f8

def z1068 : W := mkw 0x925db62480000000 0x0492edb124000000 0x5e7ffe3fe000001b 0x02f3fff1ff000000

def z1069 : W := mkw 0xc24c262480000000 0x2e12613124000000 0x5e7e3e3fe000001b 0x02f3f1f1ff000000

def z1070 : W := mkw 0x224e26248c908304 0x0112713124648418 0x7e7e3e3ffcf8e71b 0xebf3f1f1ffe7c738

def z1071 : W := mkw 0xd7fbb4201fd6c000 0xc6bfdda100feb600 0x7ffffe381fffe01a 0xe3fffff1c0ffff00

def z1072 : W := mkw 0xdffdfff6c0000000 0x3effefffb6000000 0x0e7e3fffe000001f 0x0073f1ffff000000

def z1073 : W := mkw 0x15b1d0d240000000 0x00ad8e8692000000 0x5ffff1ffe0000017 0x02ffff8fff000000

def z1074 : W := mkw 0x00064247161d0da2 0x0000321238b0e86d 0xff9fcfc71f1f1ffd 0xbffcfe7e38f8f8ff

def z1075 : W := mkw 0x1f5d2f2480000000 0x10fae97924000000 0x5e7e3e3fe000001b 0x02f3f1f1ff000000

def z1076 : W := mkw 0xd7f9b009216b7868 0x06bfcd80490b5bc3 0xf7fff00003fff8e0 0xf7bfff80001fffc7

def z1077 : W := mkw 0x224c262da8a83a00 0x011261316d4541d0 0x7e7e3e3ffcf8ff1b 0xfbf3f1f1ffe7c7f8

def z1078 : W := mkw 0x2004466fa0293b26 0x110022337d0149d9 0x08000e3fe0001f1b 0x18400071ff0000f8

def z1079 : W := mkw 0x7ff10db81be416c3 0x5bff886dc0df20b6 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z1080 : W := mkw 0xd7f9f4f2c0000000 0x2ebfcfa796000000 0x5ffff1ffe0000017 0x02ffff8fff000000

def z1081 : W := mkw 0xfff10db81be416c1 0xcfff886dc0df20b6 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z1082 : W := mkw 0x280009081be016c1 0x4140004840df00b6 0xa8000fc01fe01ffc 0xdd40007e00ff00ff

def z1083 : W := mkw 0x1d11090012040480 0x00e8884800902024 0xef81cfc01f071ffc 0x9f7c0e7e00f838ff

def z1084 : W := mkw 0xd5b3900017564000 0xc6ad9c8000bab200 0x77fff0001fffe000 0xe3bfff8000ffff00

def z1085 : W := mkw 0x901ff247e41be92c 0x3480ff923f20df49 0x101ff007e01fe001 0x2080ff803f00ff00

def z1086 : W := mkw 0x200200093ffbffed 0x4100100049ffdfff 0xa00000001fffffe0 0xfd00000000ffffff

def z1087 : W := mkw 0xdffdfbd640000000 0x16ffefdeb2000000 0x5fffffffe000001f 0x02ffffffff000000

def z1088 : W := mkw 0xddb1d9d2534744ea 0x3eed8ece929a3a27 0x8181c1c0030700e4 0x040c0e0e00183807

def z1089 : W := mkw 0xdffdfff6d2000481 0x7effefffb6900024 0x5fffffffe000001f 0x02ffffffff000000

def z1090 : W := mkw 0x0a4c6ff6c0000000 0x3852637fb6000000 0x0e1e0fffe000001f 0x0070f07fff000000

def z1091 : W := mkw 0x20a290092dfafb04 0x01051480496fd7d8 0x71e1f0001fffff00 0xfb8f0f8000fffff8

def z1092 : W := mkw 0x3d13494b3ebdbfa6 0x11e89a4a59f5edfd 0xa181c1c01fffffe4 0xfd0c0e0e00ffffff

def z1093 : W := mkw 0x90bdf2d6c0000000 0x3485ef96b6000000 0x107ff03fe0000003 0x0083ff81ff000000

def z1094 : W := mkw 0xd7f9b00009c2c000 0xc6bfcd80004e1600 0x77fff00003ffe000 0xe3bfff80001fff00

def z1095 : W := mkw 0x67e004b81be01240 0x433f0025c0df0092 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z1096 : W := mkw 0x5d174b47161d0da3 0x5ae8ba5a38b0e86d 0xff9fcfc71f1f1ffd 0xbffcfe7e38f8f8ff

def z1097 : W := mkw 0x000e6247a419a926 0x100073123d20cd49 0x101e3007e018e001 0x2080f1803f00c700

def z1098 : W := mkw 0x57fb20001fd48000 0x42bfd90000fea400 0x77fff0001fffe000 0xe3bfff8000ffff00

def z1099 : W := mkw 0x0800090000000480 0x0040004800000024 0xee000fc01c001ffc 0x9f70007e00e000ff

def z1100 : W := mkw 0xf7fbb4201fd6c201 0xcfbfdda100feb610 0x77fff0001fffe000 0xe3bfff8000ffff00

def z1101 : W := mkw 0x1db5dbd6534744ea 0x10edaedeb29a3a27 0xdfffffffe30700ff 0x06ffffffff183807

def z1102 : W := mkw 0x224004b808a01240 0x01120025c0450092 0xee600ff81ce01ffe 0xdf73007fc0e700ff

def z1103 : W := mkw 0x224e262dacb8bb04 0x011271316d65c5d8 0x7ffffe3fffffff1b 0xfbfffff1fffffff8

def z1104 : W := mkw 0xdffdfff6c8808000 0x3effefffb6440400 0x5fffffffe0e0e01f 0x42ffffffff070700

def z1105 : W := mkw 0x10b5d2d640000000 0x1085ae96b2000000 0x59fff1ffe0000017 0x02cfff8fff000000

def z1106 : W := mkw 0x2004466fa0293b24 0x010022337d0149d9 0x88000fffe0001fff 0x1c40007fff0000ff

def z1107 : W := mkw 0xdffdfff6c1434068 0x3effefffb60a1a03 0xffffffffe3ffe0ff 0xe7ffffffff1fff07

def z1108 : W := mkw 0x90bbb0001fd6c000 0xc485dd8000feb600 0x71fff0001fffe000 0xe38fff8000ffff00

def z1109 : W := mkw 0xdffdfff6c0010068 0x3effefffb6000803 0xdfffffffe00000ff 0x06ffffffff000007

def z1110 : W := mkw 0x000040db60293868 0x00000206db0149c3 0xf9e1f1ffe3fff8f7 0xf7cf0f8fff1fffc7

def z1111 : W := mkw 0x6fe00db808a016c1 0x0b7f006dc04500b6 0xefe00ff81ce01ffe 0xdf7f007fc0e700ff

def z1112 : W := mkw 0xddb1d9d2534744a2 0xfeed8ece929a3a25 0x8181c1c0030700e4 0x040c0e0e00183807

def z1113 : W := mkw 0x6fe00db8122016c1 0x0b7f006dc09100b6 0xefe00ff81f001ffe 0x9f7f007fc0f800ff

def z1114 : W := mkw 0x00aab0000552c000 0x00055580002a9600 0x71fff00003ffe000 0xe38fff80001fff00

def z1115 : W := mkw 0x92fbb0000dd6c000 0x8497dd80006eb600 0x77fff0001fffe000 0xe3bfff8000ffff00

def z1116 : W := mkw 0x000442df6029396a 0x10002216fb0149cb 0x880001ffe00018f7 0x1440000fff0000c7

def z1117 : W := mkw 0x4fe00db8136014c0 0x0a7f006dc09b00a6 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z1118 : W := mkw 0xddbdfbd6c0000000 0x3eedefdeb6000000 0x59fff1ffe0000017 0x02cfff8fff000000

def z1119 : W := mkw 0x28000db8002016c1 0x0940006dc00100b6 0xee000ff81c001ffe 0x9f70007fc0e000ff

def z1120 : W := mkw 0xdffdfff6c0034028 0x3effefffb6001a01 0x5fffffffe007001f 0x02ffffffff003800

def z1121 : W := mkw 0x00020009257bf96c 0x00001000492bdfcb 0xa000000003fff8e0 0xf5000000001fffc7

def z1122 : W := mkw 0xefe8bdb8dbe2d6c1 0xef7f45edc6df16b6 0xefe03ff8ffe0fffe 0xdf7f01ffc7ff07ff

def z1123 : W := mkw 0x62e004b809e01241 0x4b170025c04f0092 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z1124 : W := mkw 0x200200093fffffa6 0xc100100049fffffd 0xa00000001fffffe0 0xfd00000000ffffff

def z1125 : W := mkw 0xd7fbb4b01fd6c000 0xcebfdda580feb600 0x77fff0381fffe002 0xe3bfff81c0ffff00

def z1126 : W := mkw 0x925bb0001fd6c000 0xc492dd8000feb600 0x767ff0001fffe000 0xe3b3ff8000ffff00

def z1127 : W := mkw 0x2f482d28baa0b684 0x017a416945d505b4 0xefe03ff8ffe0fffe 0xdf7f01ffc7ff07ff

def z1128 : W := mkw 0xdffdfff6dbc6c000 0xfeffefffb6de3600 0x5fffffffe3e7e01f 0x42ffffffff1f3f00

def z1129 : W := mkw 0x925d262480000000 0x3492e93124000000 0x5e7e3e3fe000001b 0x02f3f1f1ff000000

def z1130 : W := mkw 0x200200093ffdbfe7 0x4100100049ffedff 0xa00000001fffffe0 0xfd00000000ffffff

def z1131 : W := mkw 0xd75bb0001fd6c000 0xc6badd8000feb600 0x361ff0001fffe000 0xe1b0ff8000ffff00

def z1132 : W := mkw 0xdff9b90012000480 0x06ffcdc800900024 0xffffffc01f001ffc 0x9ffffffe00f800ff

def z1133 : W := mkw 0x6fe82db89be096c5 0x4b7f416dc4df04b6 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z1134 : W := mkw 0x024c262480000000 0x0012613124000000 0x0e1e0e3fe000001b 0x0070f071ff000000

def z1135 : W := mkw 0xdffdfff6d3474068 0xfeffefffb69a3a03 0xdfffffffe30700ff 0x06ffffffff183807

def z1136 : W := mkw 0xc0a0d0db616b7868 0x2e050686db0b5bc3 0xf9e1f1ffe3fff8f7 0xf7cf0f8fff1fffc7

def z1137 : W := mkw 0x08044b4f20293da2 0x1040225a790149ed 0x88000fffe0001fff 0x1c40007fff0000ff

def z1138 : W := mkw 0x15174247161d0922 0x10a8ba1238b0e849 0x119fc007031f0001 0x208cfe003818f800

def z1139 : W := mkw 0x6fe09db85be016c1 0x4b7f04edc2df00b6 0xefe03ff8ffe01ffe 0xdf7f01ffc7ff00ff

def z1140 : W := mkw 0x00a040db21693860 0x00050206d90b49c3 0xf9e1f1ffe3fff8f7 0xf7cf0f8fff1fffc7

def z1141 : W := mkw 0x10174247041fc922 0x9080ba123820fe49 0x101fc007001fe001 0x2080fe003800ff00

def z1142 : W := mkw 0xdafdfff6c0000000 0x3ed7efffb6000000 0x187fffffe000001f 0x00c3ffffff000000

def z1143 : W := mkw 0x22eef6f6cdd3c36c 0x011777b7b66e9e1b 0x879fcfc01f0707ec 0x0c3cfe7e00f8383f

def z1144 : W := mkw 0xdffdfff6d2000480 0x3effefffb6900024 0xdfffffffe30000ff 0x06ffffffff180007

def z1145 : W := mkw 0xe2e8b4b8a9e2f245 0xcf1745a5c54f1792 0x00603038e0e0e002 0x40030181c7070700

def z1146 : W := mkw 0x2da009981be016c1 0x416d004cc0df00b6 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z1147 : W := mkw 0x00a0d0da41625040 0x00050686d20b1282 0xf9e1f1ffe3fff8f7 0xf7cf0f8fff1fffc7

def z1148 : W := mkw 0x1513000016140000 0x00a8980000b0a000 0x77fff0001fffe000 0xe3bfff8000ffff00

def z1149 : W := mkw 0xd2fff6f7c41d0922 0x3e97ffb7be20e849 0x107ff03fe01f0003 0x2083ff81ff00f800

def z1150 : W := mkw 0x15b1900001424000 0x00ad8c80000a1200 0x77fff00003ffe000 0xe3bfff80001fff00

def z1151 : W := mkw 0xdffdfff6c0000000 0x3effefffb6000000 0x7fffffffe31f001f 0xa3ffffffff18f800

def z1152 : W := mkw 0x2002000924383b04 0x010010004921c1d8 0x200000001c181f00 0xb900000000e0c0f8

def z1153 : W := mkw 0x200200092cb8bb04 0x010010004965c5d8 0x000000001c001f00 0x1800000000e000f8

def z1154 : W := mkw 0xfff9bdb81be656c1 0xcfffcdedc0df32b6 0xfffffff81fe71ffe 0xdfffffffc0ff38ff

def z1155 : W := mkw 0x00020009363d3dea 0x0000100049b1e9ef 0xa00000001f1f1fe0 0xbd00000000f8f8ff

def z1156 : W := mkw 0xdffdfff6c1400040 0x3effefffb60a0002 0xdfffffffe30000ff 0x06ffffffff180007

def z1157 : W := mkw 0xd7fbb0001fd6c000 0xc6bfdd8000feb600 0x11fff00003ffe000 0x608fff80001fff00

def z1158 : W := mkw 0x62e8b4b8e9e2f24d 0x4b1745a5c74f1792 0x00603038e0e0e002 0x40030181c7070700

def z1159 : W := mkw 0xcaecfff6c0000000 0x3e5767ffb6000000 0x5e7e3fffe000001f 0x02f3f1ffff000000

def z1160 : W := mkw 0xd7fbb0000c96c000 0x86bfdd800064b600 0x77fff0001cffe000 0xe3bfff8000e7ff00

def z1161 : W := mkw 0x1ffdfff6c0000000 0x10ffefffb6000000 0x5fffffffe000001f 0x02ffffffff000000

def z1162 : W := mkw 0xff5f2f249e948786 0x3ffaf97924f4a43c 0x061e0e001c000708 0x0830f07000e00038

def z1163 : W := mkw 0x2004466fe0293b2c 0x010022337f0149d9 0x08000e3fe0001f1b 0x18400071ff0000f8

def z1164 : W := mkw 0x6fe09db81be256c1 0x4b7f04edc0df12b6 0xefe1cff81fe71ffe 0xdf7f0e7fc0ff38ff

def z1165 : W := mkw 0xd75bb0001e96c000 0xc6badd8000f4b600 0x767ff0001cffe000 0xe3b3ff8000e7ff00

def z1166 : W := mkw 0x6fe09db81be256c1 0x4b7f04edc0df12b6 0xefe03ff81fe0fffe 0xdf7f01ffc0ff07ff

def z1167 : W := mkw 0x1d174b47361dada6 0x10e8ba5a39b0ed6d 0xff9fcfc71f1ffffd 0xbffcfe7e38f8ffff

def z1168 : W := mkw 0x6fe009081be016c1 0x437f004840df00b6 0xefe00fc01fe01ffc 0xdf7f007e00ff00ff

def z1169 : W := mkw 0x1d174b47361d2da2 0x10e8ba5a39b0e96d 0xff9fffc7ff1ffffd 0xbffcfffe3ff8ffff

def z1170 : W := mkw 0xd7f9f0d253474068 0xc6bfcf86929a3a03 0xdffff1ffe30700f7 0x06ffff8fff183807

def z1171 : W := mkw 0x00a2900005524000 0x00051480002a9200 0x77fff0001fffe000 0xe3bfff8000ffff00

def z1172 : W := mkw 0x024a20000c908000 0x0012510000648400 0x77fff0001fffe000 0xe3bfff8000ffff00

def z1173 : W := mkw 0xfff10db81be016c1 0x7fff886dc0df00b6 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z1174 : W := mkw 0x000446ffe0293868 0x00002237ff0149c3 0x88000fffe00018ff 0x1440007fff0000c7

def z1175 : W := mkw 0x000200093ffffdea 0xc000100049ffffef 0xa00000001fffffe0 0xfd00000000ffffff

def z1176 : W := mkw 0xdffdfff6c0000000 0x3effefffb6000000 0x7fffffffe0f8e01f 0xe3ffffffff07c700

def z1177 : W := mkw 0xe2e8b4b869e2f249 0xcf1745a5c34f1792 0x00603038e0e0e002 0x40030181c7070700

def z1178 : W := mkw 0x224e262c8cb09200 0x0112713164658490 0x7e7e3e3ffcf8ff1b 0xfbf3f1f1ffe7c7f8

def z1179 : W := mkw 0xdffdfff6c1400041 0x7effefffb60a0002 0x5fffffffe000001f 0x02ffffffff000000

def z1180 : W := mkw 0x9d1dfff6c0000000 0x3ce8efffb6000000 0x5f9fffffe000001f 0x02fcffffff000000

def z1181 : W := mkw 0x6fe82db81be016c1 0x4b7f416dc0df00b6 0xfffe3ff81fe01ffe 0xdffff1ffc0ff00ff

def z1182 : W := mkw 0x200200093ffffb6c 0xc100100049ffffdb 0xa00000001fffffe0 0xfd00000000ffffff

def z1183 : W := mkw 0x6f400db81aa016c1 0x4b7a006dc0d500b6 0xee600ff81ce01ffe 0xdf73007fc0e700ff

def z1184 : W := mkw 0xdffdfff6c1424000 0xfeffefffb60a1200 0x5fffffffe000001f 0x02ffffffff000000

def z1185 : W := mkw 0x95bbb0001756c000 0x84addd8000bab600 0x77fff0001fffe000 0xe3bfff8000ffff00

def z1186 : W := mkw 0x1017d247441d0922 0x1080be923a20e849 0x101ff007e01f0001 0x2080ff803f00f800

def z1187 : W := mkw 0xfff9bdb8dbe016c1 0x6fffcdedc6df00b6 0xfffffff8ffe01ffe 0xdfffffffc7ff00ff

def z1188 : W := mkw 0x2d0009081aa01680 0x0168004840d500b4 0xef800fc01fe01ffc 0xdf7c007e00ff00ff

def z1189 : W := mkw 0x10174247041d0922 0x1080ba123820e849 0x719fc007031f0001 0xa38cfe003818f800

def z1190 : W := mkw 0x200200092cb8bfc5 0x010010004965c5fe 0xa00000001cf8ffe0 0xfd00000000e7c7ff

def z1191 : W := mkw 0x22e8b4b8e9e2f24c 0x011745a5c74f1792 0xefe03ff8ffe0fffe 0xdf7f01ffc7ff07ff

def z1192 : W := mkw 0x101f6247841d8926 0x1080fb123c20ec49 0x101fc007001f0001 0x2080fe003800f800

def z1193 : W := mkw 0xd7fff247041d0922 0x16bfff923820e849 0x57fff007001f0001 0x22bfff803800f800

def z1194 : W := mkw 0x4f4c2f2480000000 0x0a7a617924000000 0x5e7e3e3fe000001b 0x02f3f1f1ff000000

def z1195 : W := mkw 0xdffdfff6d3464000 0xfeffefffb69a3200 0x7fffffffe3ffe01f 0xe3ffffffff1fff00

def z1196 : W := mkw 0xd7fbb0901fd6c041 0xcebfdd8480feb602 0x77fff0001fffe000 0xe3bfff8000ffff00

def z1197 : W := mkw 0x224a20092cb8bb04 0x011251004965c5d8 0x206030001cf8ff00 0xf903018000e7c7f8

def z1198 : W := mkw 0xdffdfff6d2040000 0xfeffefffb6902000 0x5fffffffe000001f 0x02ffffffff000000

def z1199 : W := mkw 0xd7f9b00000000000 0x06bfcd8000000000 0x5ffff03fe0000013 0x02ffff81ff000000

def z1200 : W := mkw 0xddb5dff6c0000000 0x3eedaeffb6000000 0x5f9fcfffe000001f 0x02fcfe7fff000000

def z1201 : W := mkw 0xefe8bdb81be016c1 0x4f7f45edc0df00b6 0xefe03ff81fe01ffe 0xdf7f01ffc0ff00ff

def z1202 : W := mkw 0xfffdfff6c8808204 0x3fffefffb6440410 0x5fffffffe000001f 0x02ffffffff000000

def z1203 : W := mkw 0xd2fff2470ddfc922 0xd697ff92386efe49 0x107ff00700ffe001 0x6083ff803807ff00

def z1204 : W := mkw 0x08044fffe0293dea 0x3840227fff0149ef 0x88000fffe0001fff 0x1c40007fff0000ff

def z1205 : W := mkw 0x6f400db81aa016c1 0x4b7a006dc0d500b6 0xef800ff81f001ffe 0x9f7c007fc0f800ff

def z1206 : W := mkw 0x0d00090012000480 0x0068004800900024 0xff81cfc01f1f1ffc 0xbffc0e7e00f8f8ff

def z1207 : W := mkw 0xd7fbb0001e948000 0x06bfdd8000f4a400 0x77fff0001fffe000 0xe3bfff8000ffff00

def z1208 : W := mkw 0xfffdfff6c8800201 0x7fffefffb6440010 0x5fffffffe000001f 0x02ffffffff000000

def z1209 : W := mkw 0x200200093eb8bf84 0x0100100049f5c5fc 0xa00000001ff8ffe0 0xfd00000000ffc7ff

def z1210 : W := mkw 0x6fe00db8bbe036c5 0x4b7f006dc5df01b6 0xefe00ff8ffe01ffe 0xdf7f007fc7ff00ff

def z1211 : W := mkw 0xefe82db89be016c1 0x6f7f416dc4df00b6 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z1212 : W := mkw 0x0aecfff6c0000000 0x385767ffb6000000 0x5fffffffe000001f 0x02ffffffff000000

def z1213 : W := mkw 0xff5f2f249e948785 0xcffaf97924f4a43c 0x061e0e001c000708 0x0830f07000e00038

def z1214 : W := mkw 0x0d0009001bc00480 0x4068004800de0024 0xef800fc01fe01ffc 0xdf7c007e00ff00ff

def z1215 : W := mkw 0x200200093ffffee9 0xc100100049fffff7 0xa00000001fffffe0 0xfd00000000ffffff

def z1216 : W := mkw 0x4f400d2012000480 0x0a7a006900900024 0xef800fc01f001ffc 0x9f7c007e00f800ff

def z1217 : W := mkw 0x0d000900134004c1 0x40680048009a0026 0xef800fc01f001ffc 0x9f7c007e00f800ff

def z1218 : W := mkw 0x200200092cb9bb24 0x010010004965cdd9 0xa00000001fffffe0 0xfd00000000ffffff

def z1219 : W := mkw 0x901f6247041d8922 0x9480fb123820ec49 0x101fc007001f0001 0x2080fe003800f800

def z1220 : W := mkw 0x000200093ffef800 0xc000100049fff7c0 0x200000001ffff800 0xf100000000ffffc0

def z1221 : W := mkw 0x024c666680000000 0x0012633334000000 0x5fffffffe000001f 0x02ffffffff000000

def z1222 : W := mkw 0x000c220480000000 0x0000611024000000 0x587e303fe0000013 0x02c3f181ff000000

def z1223 : W := mkw 0xdffdfff6c8800000 0x3effefffb6440000 0x7ffffffffce0001f 0xc3ffffffffe70000

def z1224 : W := mkw 0xf7fbb0001fd6c681 0xc7bfdd8000feb634 0x77fff0001fffe700 0xebbfff8000ffff38

def z1225 : W := mkw 0xdf5d6ff6c0000000 0x3efaeb7fb6000000 0x5f9fcfffe000001f 0x02fcfe7fff000000

def z1226 : W := mkw 0x4da0090013400480 0x426d0048009a0024 0xef800fc01f001ffc 0x9f7c007e00f800ff

def z1227 : W := mkw 0x6fe00db81be656c1 0xcb7f006dc0df32b6 0xefe00ff81fe71ffe 0xdf7f007fc0ff38ff

def z1228 : W := mkw 0xdf5d6f6680000000 0x3efaeb7b34000000 0x5fffffffe000001f 0x02ffffffff000000

def z1229 : W := mkw 0xfff19db81be656c1 0xcfff8cedc0df32b6 0xffe1fff81ffffffe 0xffff0fffc0ffffff

def z1230 : W := mkw 0x00a2d0d25fd6c000 0xc005168692feb600 0x79e1f1ffffffe017 0xe3cf0f8fffffff00

def z1231 : W := mkw 0x6fe00db81be016c1 0x4b7f006dc0df00b6 0xffe1cff81fff1ffe 0xffff0e7fc0fff8ff

def z1232 : W := mkw 0xe24e262dacb8bb04 0x2f1271316d65c5d8 0x7e7e3e3ffcf8ff1b 0xfbf3f1f1ffe7c7f8

def z1233 : W := mkw 0xd7fbb0905fd6c000 0xeebfdd8482feb600 0x77fff0001fffe000 0xe3bfff8000ffff00

def z1234 : W := mkw 0x00020009363d3da2 0x0000100049b1e9ed 0xa00000001fffffe0 0xfd00000000ffffff

def z1235 : W := mkw 0x224e262cacb0b304 0x0112713165658598 0x5e7e3e3ffce0e71b 0x4af3f1f1ffe70738

def z1236 : W := mkw 0x6fe00db81be016c1 0x4b7f006dc0df00b6 0xffe03ff81ff8fffe 0xffff01ffc0ffc7ff

def z1237 : W := mkw 0xddbdfff6c0000000 0x3eedefffb6000000 0x199fffffe000001f 0x00ccffffff000000

def z1238 : W := mkw 0x0002000924383900 0x000010004921c1c8 0x200000001cf8ff00 0xf900000000e7c7f8

def z1239 : W := mkw 0xdffdfff6c00104a2 0x3effefffb6000825 0xdfffffffe00000ff 0x06ffffffff000007

def z1240 : W := mkw 0xd7fbb0901fd6c000 0xc6bfdd8480feb600 0x7ffff1f81fffe016 0xe3ffff8fc0ffff00

def z1241 : W := mkw 0xfffbbdb01fd6c681 0xcfffdded80feb634 0x7ffffff81fffe71e 0xebffffffc0ffff38

def z1242 : W := mkw 0xefe09db81be256c1 0xcf7f04edc0df12b6 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z1243 : W := mkw 0xdffbb9001fd6c481 0xceffddc800feb624 0x77fff0001fffe000 0xe3bfff8000ffff00

def z1244 : W := mkw 0x9f5dff66c0000000 0x34faeffb36000000 0x5fffffffe000001f 0x02ffffffff000000

def z1245 : W := mkw 0x42ec26b480000000 0x0a176135a4000000 0x5e7e3e3fe000001b 0x02f3f1f1ff000000

def z1246 : W := mkw 0x6f400db81be016c1 0x4b7a006dc0df00b6 0xae000ff81fe01ffe 0xdd70007fc0ff00ff

def z1247 : W := mkw 0x02eab0001fd6c000 0xc017558000feb600 0x77fff0001fffe000 0xe3bfff8000ffff00

def z1248 : W := mkw 0xdffdfff6c1424000 0x3effefffb60a1200 0x5fffffffe307001f 0x02ffffffff183800

def z1249 : W := mkw 0x1d154b4712090ca0 0x10e8aa5a38904865 0xff9fcfc71f1f1ffd 0xbffcfe7e38f8f8ff

def z1250 : W := mkw 0x00a0d0db60293820 0x00050686db0149c1 0xf9e1f1ffe3fff8f7 0xf7cf0f8fff1fffc7

def z1251 : W := mkw 0xdffbb9901fd6c000 0xceffddcc80feb600 0x77fff1c01fffe004 0xe3bfff8e00ffff00

def z1252 : W := mkw 0x200200093fffffee 0x0100100049ffffff 0xa00000001fffffe0 0xfd00000000ffffff

def z1253 : W := mkw 0x10174247241f692a 0x1080ba123920fb49 0x101fc007001fe001 0x2080fe003800ff00

def z1254 : W := mkw 0x00a0d0d3414b4820 0x000506869a0a5a41 0xf9e1f1ffe3fff8f7 0xf7cf0f8fff1fffc7

def z1255 : W := mkw 0x1d174b47d61d0da2 0x30e8ba5a3eb0e86d 0xff9fcfc7ff1f1ffd 0xbffcfe7e3ff8f8ff

def z1256 : W := mkw 0xdffdfff6dbc64000 0xfeffefffb6de3200 0x7fffffffffe7001f 0xc3ffffffffff3800

def z1257 : W := mkw 0xd7f9b0001bc24000 0x46bfcd8000de1200 0x77fff0001fffe000 0xe3bfff8000ffff00

def z1258 : W := mkw 0x2d0009001a800681 0x4168004800d40034 0xef800fc01f001ffc 0x9f7c007e00f800ff

def z1259 : W := mkw 0x47ec262480000000 0x023f613124000000 0x5ffe3e3fe000001b 0x02fff1f1ff000000

def z1260 : W := mkw 0x1d174b47161d0da2 0x10e8ba5a38b0e86d 0x101fc007001f0001 0x2080fe003800f800

def z1261 : W := mkw 0x901f6247841d0922 0x3480fb123c20e849 0x101fc007001f0001 0x2080fe003800f800

def z1262 : W := mkw 0xc2ecb6b4c0000000 0x2e1765b5a6000000 0x107e303fe0000003 0x0083f181ff000000

def z1263 : W := mkw 0x000200092dfbf868 0x00001000496fdfc3 0xa00000001ffff8e0 0xf500000000ffffc7

def z1264 : W := mkw 0x02ecb62480000000 0x001765b124000000 0x5ffffe3fe000001b 0x02fffff1ff000000

def z1265 : W := mkw 0x024c262480000000 0x0012613124000000 0x7e7e3e3ffc001f1b 0x9bf3f1f1ffe000f8

def z1266 : W := mkw 0x17fbb0001fd6c000 0x00bfdd8000feb600 0x77fff0001fffe000 0xe3bfff8000ffff00

def z1267 : W := mkw 0x000442df60293968 0x00002216fb0149cb 0x88000fffe0001fff 0x1c40007fff0000ff

def z1268 : W := mkw 0x901ff247a41fe926 0x9480ff923d20ff49 0x101ff007e01fe001 0x2080ff803f00ff00

def z1269 : W := mkw 0x981d6ff6c0000000 0x3cc0eb7fb6000000 0x081e0fffe000001f 0x0040f07fff000000

def z1270 : W := mkw 0x1d154bd640000000 0x10e8aa5eb2000000 0x5f9fcfffe000001f 0x02fcfe7fff000000

def z1271 : W := mkw 0xdffdfff6d34504e3 0x7effefffb69a2827 0xdfffffffe30700ff 0x06ffffffff183807

def z1272 : W := mkw 0xdffdfff6c0000000 0x3effefffb6000000 0x0f9fcfffe000001f 0x007cfe7fff000000

def z1273 : W := mkw 0xdff9fdf240000000 0x0effcfef92000000 0x5fffffffe000001f 0x02ffffffff000000

def z1274 : W := mkw 0xdffdfff6d2040000 0x3effefffb6902000 0x5fffffffe307001f 0x02ffffffff183800

def z1275 : W := mkw 0xdffdfff6d34744a2 0xfeffefffb69a3a25 0xdfffffffe30700ff 0x06ffffffff183807

def z1276 : W := mkw 0x1d174b47161d0da2 0x10e8ba5a38b0e86d 0x8f9fcfc71f071ffd 0x1c7cfe7e38f838ff

def z1277 : W := mkw 0xdffdfff6dbc24000 0x7effefffb6de1200 0x7fffffffffffe01f 0xe3ffffffffffff00

def z1278 : W := mkw 0x0f4009001a800480 0x007a004800d40024 0xefe00fc01fe01ffc 0xdf7f007e00ff00ff

def z1279 : W := mkw 0xf7fbb0001fd6c304 0xc7bfdd8000feb618 0x77fff0001fffe700 0xebbfff8000ffff38

def z1280 : W := mkw 0xdffdfff6da800000 0x7effefffb6d40000 0x5ffffffffc00001f 0x02ffffffffe00000

def z1281 : W := mkw 0xdffdfff6c1424000 0x3effefffb60a1200 0x5fffffffe0e0e01f 0x42ffffffff070700

def z1282 : W := mkw 0x08044b4f20293dea 0x1040225a790149ef 0x88000fc700001ffd 0x1c40007e380000ff

def z1283 : W := mkw 0x901bb0000556c000 0x8480dd80002ab600 0x301ff00003ffe000 0xe180ff80001fff00

def z1284 : W := mkw 0x6fe09db87be276c9 0x4b7f04edc3df13b6 0xffe1fff8fffffffe 0xffff0fffc7ffffff

def z1285 : W := mkw 0x951bb0001fd6c000 0xc4a8dd8000feb600 0x779ff0001fffe000 0xe3bcff8000ffff00

def z1286 : W := mkw 0xcfe8bdb0d2000480 0x2e7f45ed86900024 0xefe03ff8ff001ffe 0x9f7f01ffc7f800ff

def z1287 : W := mkw 0x000e220da438b904 0x000071106d21c5c8 0x7e7e3e3ffcf8ff1b 0xfbf3f1f1ffe7c7f8

def z1288 : W := mkw 0x224c262488808204 0x0112613124440410 0x5e7e3e3fe000001b 0x02f3f1f1ff000000

def z1289 : W := mkw 0x0a4c2f2480000000 0x3852617924000000 0x5e7e3e3fe000001b 0x02f3f1f1ff000000

def z1290 : W := mkw 0xefe8bdb8fbe276c9 0x6f7f45edc7df13b6 0xefe03ff8ffe0fffe 0xdf7f01ffc7ff07ff

def z1291 : W := mkw 0xc2ecb62480000000 0x061765b124000000 0x5e7e3e3fe000001b 0x02f3f1f1ff000000

def z1292 : W := mkw 0x1d134942161504a2 0x10e89a4a10b0a825 0xff9fcfc01f1f1ffc 0xbffcfe7e00f8f8ff

def z1293 : W := mkw 0x6fe00d281be01680 0x437f006940df00b4 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z1294 : W := mkw 0xff5f2f249e948786 0xd7faf97924f4a43c 0x061e0e001c000708 0x0830f07000e00038

def z1295 : W := mkw 0xdffdfff6c002c000 0xbeffefffb6001600 0x5fffffffe000e01f 0x02ffffffff000700

def z1296 : W := mkw 0xd7fdf2d6c0000000 0x36bfef96b6000000 0x5ffff1ffe0000017 0x02ffff8fff000000

def z1297 : W := mkw 0xc0a0d0db616b7868 0xc6050686db0b5bc3 0xf9e1f1ffe3fff8f7 0xf7cf0f8fff1fffc7

def z1298 : W := mkw 0xdffdfff6d20504a2 0x3effefffb6902825 0xffffffffff071fff 0x9ffffffffff838ff

def z1299 : W := mkw 0xdffdbfb4c0000000 0x3effedfda6000000 0x5e7e3e3fe000001b 0x02f3f1f1ff000000

def z1300 : W := mkw 0x22eef6ffedfbfb6c 0x011777b7ff6fdfdb 0x107ff03fe0ffe003 0x6083ff81ff07ff00

def z1301 : W := mkw 0x6fe00db87be036c9 0x4b7f006dc3df01b6 0xefe00ff8ffe01ffe 0xdf7f007fc7ff00ff

def z1302 : W := mkw 0xdffbbd201fd6c000 0xceffdde900feb600 0x77fffe001fffe008 0xe3bffff000ffff00

def z1303 : W := mkw 0x6fe00db81be256c1 0x4b7f006dc0df12b6 0xefe00ff81ffffffe 0xff7f007fc0ffffff

def z1304 : W := mkw 0x2006062da4383b04 0x010030316d21c1d8 0x7e7e3e3ffcf8ff1b 0xfbf3f1f1ffe7c7f8

def z1305 : W := mkw 0x1d134943161d0ca0 0x00e89a4a18b0e865 0xff9fcfc71f1f1ffd 0xbffcfe7e38f8f8ff

def z1306 : W := mkw 0x024c262488800000 0x0012613124440000 0x7e7e3e3ffce0001b 0xc3f3f1f1ffe70000

def z1307 : W := mkw 0x1d174b47761d2daa 0x10e8ba5a3bb0e96d 0xff9fcfc7ff1f1ffd 0xbffcfe7e3ff8f8ff

def z1308 : W := mkw 0x200200092cb9bfa6 0x010010004965cdfd 0xa00000001cf8ffe0 0xfd00000000e7c7ff

def z1309 : W := mkw 0xe2eab0092dfafb04 0xc7175580496fd7d8 0x206030001cf8ff00 0xf903018000e7c7f8

def z1310 : W := mkw 0xdffdfff6c1400000 0x3effefffb60a0000 0x7fffffffe3e0001f 0xc3ffffffff1f0000

def z1311 : W := mkw 0x000442dfe029396c 0x00002216ff0149cb 0x880001ffe00018f7 0x1440000fff0000c7

def z1312 : W := mkw 0x1d174b47b61d2da6 0x10e8ba5a3db0e96d 0xff9fcfc7ff1f1ffd 0xbffcfe7e3ff8f8ff

def z1313 : W := mkw 0x224a2429acb8bb04 0x011251214d65c5d8 0x200000001cf8ff00 0xf900000000e7c7f8

def z1314 : W := mkw 0x901bb0000416c000 0x8480dd800020b600 0x707ff00000ffe000 0xe383ff800007ff00

def z1315 : W := mkw 0xff5f2f249e948681 0xfffaf97924f4a434 0x061e0e001c000708 0x0830f07000e00038

def z1316 : W := mkw 0x200200093fff7feb 0x4100100049fffbff 0xa00000001fffffe0 0xfd00000000ffffff

def z1317 : W := mkw 0x0da00990134004c0 0x006d004c809a0026 0xef800fc01f001ffc 0x9f7c007e00f800ff

def z1318 : W := mkw 0x4fec6ff6c0000000 0x3a7f637fb6000000 0x5ffe3fffe000001f 0x02fff1ffff000000

def z1319 : W := mkw 0x6ae00db81be016c1 0x4b57006dc0df00b6 0xa8600ff81fe01ffe 0xdd43007fc0ff00ff

def z1320 : W := mkw 0x90b9b00001424000 0x0485cd80000a1200 0x71fff00003ffe000 0xe38fff80001fff00

def z1321 : W := mkw 0x0006d247641b6928 0x000036923b20db49 0x101ff007e01fe001 0x2080ff803f00ff00

def z1322 : W := mkw 0x624e262dacb8bb05 0x4b1271316d65c5d8 0x7e7e3e3ffcf8ff1b 0xfbf3f1f1ffe7c7f8

def z1323 : W := mkw 0x0da0099012000480 0x006d004c80900024 0xefe00ff81f001ffe 0x9f7f007fc0f800ff

def z1324 : W := mkw 0x2a400d2808a01680 0x01520069404500b4 0xee600ff81ce01ffe 0xdf73007fc0e700ff

def z1325 : W := mkw 0x6fe00d201bc00681 0x4b7f006900de0034 0xefe00fc01fe01ffc 0xdf7f007e00ff00ff

def z1326 : W := mkw 0x6fe00db83be276c9 0x4b7f006dc1df13b6 0xefe00ff81fe0fffe 0xdf7f007fc0ff07ff

def z1327 : W := mkw 0x28044fffa0293fe7 0x1940227ffd0149ff 0x88000fffe0001fff 0x1c40007fff0000ff

def z1328 : W := mkw 0x024cf666c0000000 0x001267b336000000 0x5e7ffe3fe000001b 0x02f3fff1ff000000

def z1329 : W := mkw 0x47ec26249bc00000 0x423f613124de0000 0x7ffe3e3fffe0001b 0xc3fff1f1ffff0000

def z1330 : W := mkw 0x024e220d2cb8b900 0x001271106965c5c8 0x7e7e3e3ffcf8ff1b 0xfbf3f1f1ffe7c7f8

def z1331 : W := mkw 0x2fe00db81be016c0 0x017f006dc0df00b6 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z1332 : W := mkw 0x0a4c2fb480000000 0x0852617da4000000 0x5e7e3fffe000001f 0x02f3f1ffff000000

def z1333 : W := mkw 0xfff9bdb81be2d6c1 0xcfffcdedc0df16b6 0xfffffff81fe0fffe 0xdfffffffc0ff07ff

def z1334 : W := mkw 0xc2eab0000dd2c000 0xc6175580006e9600 0x77fff0001fffe000 0xe3bfff8000ffff00

def z1335 : W := mkw 0x224204292cb8bb04 0x011210214965c5d8 0x26000e001cf8ff08 0xf930007000e7c7f8

def z1336 : W := mkw 0x901ff247641fe92a 0x9480ff923b20ff49 0x101ff007e01fe001 0x2080ff803f00ff00

def z1337 : W := mkw 0xddb5dbd640000000 0x3eedaedeb2000000 0x5fffffffe000001f 0x02ffffffff000000

def z1338 : W := mkw 0x5ff5dff640000000 0x1affaeffb2000000 0x5fffffffe000001f 0x02ffffffff000000

def z1339 : W := mkw 0x4fe0090012000480 0x027f004800900024 0xefe00fc01f001ffc 0x9f7f007e00f800ff

def z1340 : W := mkw 0xdffbb9001fd6c482 0xd6ffddc800feb624 0x77fff0001fffe000 0xe3bfff8000ffff00

def z1341 : W := mkw 0xd75b20001fd6c000 0xc6bad90000feb600 0x779fc0001fffe000 0xe3bcfe0000ffff00

def z1342 : W := mkw 0xdffdfff6d3400000 0x7effefffb69a0000 0x5fffffffe300001f 0x02ffffffff180000

def z1343 : W := mkw 0xddb1d9d2534344e9 0x7eed8ece929a1a27 0x8181c1c0030700e4 0x040c0e0e00183807

def z1344 : W := mkw 0x47eab0001fd2c000 0x423f558000fe9600 0x77fff0001fffe000 0xe3bfff8000ffff00

def z1345 : W := mkw 0x90b9f0d240000000 0x0485cf8692000000 0x59fff1ffe0000017 0x02cfff8fff000000

def z1346 : W := mkw 0x0da09998736274c8 0x006d04ccc39b13a6 0xefe03ff8ffe0fffe 0xdf7f01ffc7ff07ff

def z1347 : W := mkw 0x02ecf6f6c1434068 0x001767b7b60a1a03 0xdfffffffe30700ff 0x06ffffffff183807

def z1348 : W := mkw 0xe2e8b4b8c9e2d241 0xef1745a5c64f1692 0x00603038e0e0e002 0x40030181c7070700

def z1349 : W := mkw 0x2ae00db809e016c1 0x0957006dc04f00b6 0xefe00ff81fe01ffe 0xdf7f007fc0ff00ff

def z1350 : W := mkw 0xddb1d9d2534744e9 0xceed8ece929a3a27 0x8181c1c0030700e4 0x040c0e0e00183807

def z1351 : W := mkw 0x1d154ff6c0000000 0x38e8aa7fb6000000 0x0e1e0fffe000001f 0x0070f07fff000000

def z1352 : W := mkw 0x200200092cb8bb04 0x010010004965c5d8 0x706030001cf8ff00 0xfb83018000e7c7f8

def z1353 : W := mkw 0x08044ff6c0000000 0x3840227fb6000000 0x5e1e0fffe000001f 0x02f0f07fff000000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z1,z2,z7,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z8,z5]),(0,[z0,z9,z1,z2,z10,z4,z5]),(0,[z0,z11,z9,z1,z2,z4,z5])],[(0,[z12,z0,z1,z2,z3,z4,z13]),(0,[z14,z0,z9,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z15,z4,z5]),(0,[z0,z1,z2,z3,z16,z4,z5]),(0,[z0,z1,z2,z3,z17,z4,z5]),(0,[z0,z18,z1,z2,z3,z5,z19]),(0,[z20,z0,z1,z2,z3,z4,z5]),(0,[z0,z21,z1,z2,z3,z4,z5])],[(0,[z0,z22,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z23,z4,z5]),(0,[z0,z24,z1,z2,z3,z4,z5]),(0,[z25,z0,z26,z2,z3,z4,z5])],[(1,[z27,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z28,z4,z29]),(0,[z0,z1,z2,z3,z4,z30,z5]),(1,[z0,z1,z2,z3,z31,z5]),(0,[z0,z1,z32,z2,z3,z4,z5])],[(0,[z33,z0,z34,z1,z2,z3,z5]),(0,[z33,z0,z1,z35,z2,z3,z5]),(0,[z36,z0,z1,z2,z3,z29,z5]),(0,[z36,z0,z37,z1,z2,z3,z4]),(0,[z0,z38,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z39,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z40]),(0,[z0,z9,z41,z1,z2,z4,z5]),(0,[z36,z33,z1,z2,z3,z4,z5]),(0,[z0,z1,z42,z2,z43,z4,z5]),(0,[z0,z37,z11,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z5,z44])],[(0,[z45,z0,z1,z46,z2,z3,z4]),(0,[z47,z0,z1,z48,z2,z3,z4]),(1,[z49,z0,z1,z50,z4,z5]),(0,[z0,z51,z1,z2,z3,z4,z5])],[(0,[z52,z0,z1,z2,z3,z4,z5]),(0,[z0,z53,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z54,z3,z4,z5]),(0,[z0,z55,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z56,z4,z57]),(0,[z0,z1,z2,z3,z4,z5,z58])]],
   [[(0,[z0,z1,z2,z59,z3,z4,z60]),(0,[z0,z1,z2,z61,z10,z4,z5]),(0,[z0,z62,z9,z1,z2,z4,z5]),(0,[z63,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z4,z64]),(0,[z0,z1,z2,z3,z4,z65,z5]),(0,[z0,z1,z66,z2,z3,z4,z5])],[(0,[z67,z0,z1,z2,z3,z4,z5]),(0,[z12,z0,z68,z1,z2,z4,z5]),(0,[z14,z0,z37,z1,z2,z3,z4]),(0,[z0,z1,z2,z59,z3,z5,z69]),(0,[z0,z34,z1,z35,z2,z3,z5]),(0,[z0,z1,z2,z70,z56,z4,z5]),(0,[z0,z71,z1,z2,z3,z4,z5]),(0,[z0,z72,z1,z2,z3,z4,z5])],[(0,[z73,z0,z1,z2,z3,z4,z5]),(0,[z74,z0,z1,z2,z3,z4,z5]),(0,[z0,z9,z1,z2,z4,z29,z5]),(0,[z0,z75,z1,z2,z3,z4,z5]),(0,[z0,z37,z76,z1,z2,z3,z4]),(0,[z0,z77,z68,z1,z2,z4,z5]),(0,[z78,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z79,z3,z4,z5]),(0,[z0,z80,z1,z2,z3,z4,z58])],[(0,[z81,z0,z1,z2,z3,z4,z5]),(0,[z0,z9,z1,z2,z59,z4,z5]),(0,[z82,z0,z37,z1,z2,z3,z4]),(0,[z0,z11,z34,z2,z3,z4,z5])],[(0,[z83,z0,z1,z2,z3,z4,z5]),(0,[z33,z0,z9,z1,z2,z4,z5]),(1,[z0,z1,z2,z3,z28,z4]),(0,[z84,z0,z1,z2,z3,z4,z58]),(0,[z0,z1,z2,z3,z85,z4,z5]),(0,[z0,z1,z2,z50,z3,z31,z5])],[(0,[z86,z0,z1,z2,z87,z4,z5]),(0,[z88,z0,z1,z2,z3,z4,z5]),(0,[z89,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z48,z2,z10,z3,z4]),(0,[z0,z9,z1,z90,z2,z4,z5]),(0,[z0,z1,z2,z91,z3,z4,z5]),(0,[z92,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z93]),(0,[z94,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z95,z4,z5])],[(0,[z0,z1,z2,z3,z96,z4,z5]),(0,[z0,z9,z1,z2,z56,z4,z5])],[(0,[z0,z1,z2,z3,z4,z97,z5]),(0,[z0,z1,z2,z3,z4,z5,z98]),(0,[z0,z80,z1,z2,z3,z4,z99]),(0,[z0,z37,z1,z42,z2,z3,z4]),(1,[z0,z9,z1,z2,z4,z5])]],
   [[(0,[z100,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z4,z5]),(0,[z82,z0,z1,z2,z3,z101,z4]),(1,[z0,z1,z2,z102,z4,z5]),(0,[z0,z18,z1,z48,z2,z3,z4])],[(0,[z0,z1,z2,z3,z103,z4,z5]),(0,[z84,z0,z1,z2,z3,z4,z99]),(1,[z1,z2,z104,z3,z4,z5]),(0,[z0,z9,z1,z2,z105,z4,z5]),(0,[z49,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z48,z2,z3,z4,z106])],[(0,[z0,z37,z1,z2,z107,z3,z4]),(0,[z12,z0,z9,z1,z2,z4,z5]),(0,[z0,z108,z1,z2,z3,z4,z5]),(0,[z0,z68,z68,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z109]),(0,[z0,z1,z2,z3,z4,z110,z5]),(0,[z0,z37,z1,z2,z3,z4,z111]),(0,[z0,z1,z2,z3,z112,z5,z113])],[(1,[z47,z0,z10,z3,z4,z5]),(0,[z0,z34,z2,z114,z3,z4,z5]),(0,[z0,z1,z2,z3,z115,z4,z5]),(0,[z0,z1,z2,z3,z4,z116,z5]),(0,[z0,z1,z2,z117,z3,z4,z5]),(0,[z118,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z119,z5]),(0,[z0,z1,z2,z3,z120,z4,z5]),(0,[z33,z0,z1,z2,z3,z4,z121]),(0,[z33,z0,z1,z2,z3,z29,z5]),(1,[z0,z1,z2,z122,z3,z5]),(0,[z0,z123,z68,z1,z2,z4,z5]),(0,[z0,z1,z124,z2,z3,z4,z5]),(0,[z0,z1,z2,z125,z3,z4,z5]),(0,[z0,z1,z2,z3,z126,z4,z5]),(0,[z127,z0,z1,z2,z3,z4,z5])],[(0,[z128,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z129,z4,z5]),(0,[z49,z0,z1,z50,z3,z4,z5])],[(0,[z33,z0,z1,z2,z130,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z131]),(0,[z0,z1,z2,z3,z132,z4,z5]),(0,[z0,z1,z2,z3,z133,z4,z5]),(0,[z134,z0,z80,z1,z2,z3,z5])],[(0,[z135,z0,z42,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z4,z121]),(0,[z0,z1,z2,z3,z4,z136,z5]),(1,[z0,z37,z1,z2,z3,z4]),(0,[z0,z137,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z138,z3,z4,z139]),(0,[z0,z1,z2,z3,z4,z5,z140]),(0,[z0,z1,z2,z3,z4,z141,z5])]],
   [[(0,[z142,z0,z1,z2,z3,z4,z5]),(0,[z143,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z144,z3,z4,z5]),(1,[z0,z1,z145,z2,z3,z4]),(0,[z146,z0,z1,z2,z3,z4,z5]),(0,[z147,z0,z1,z2,z3,z4,z5])],[(1,[z0,z1,z2,z130,z4,z5]),(0,[z0,z1,z2,z148,z149,z4,z5]),(0,[z0,z1,z2,z150,z3,z4,z5])],[(0,[z151,z47,z0,z1,z3,z4,z5]),(0,[z12,z0,z37,z1,z2,z3,z4]),(0,[z36,z0,z1,z2,z3,z112,z5]),(0,[z0,z1,z2,z152,z3,z4,z5]),(0,[z0,z1,z153,z2,z3,z4,z5]),(0,[z0,z154,z1,z2,z3,z4,z5])],[(0,[z155,z0,z1,z2,z3,z4,z5]),(0,[z156,z0,z1,z48,z2,z3,z4])],[(0,[z86,z0,z41,z2,z3,z4,z5]),(0,[z0,z157,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z158,z4,z5]),(0,[z0,z159,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z160,z3,z161,z4])],[(0,[z0,z162,z1,z2,z3,z4,z5]),(0,[z0,z9,z1,z2,z15,z4,z5]),(0,[z0,z68,z1,z2,z163,z4,z5]),(0,[z0,z164,z1,z2,z3,z4,z5]),(0,[z0,z1,z48,z2,z138,z3,z4]),(0,[z165,z0,z1,z2,z3,z4,z5])],[(0,[z166,z0,z1,z2,z3,z4,z5]),(0,[z0,z167,z1,z2,z3,z4,z5]),(0,[z82,z25,z0,z1,z2,z3,z4]),(1,[z0,z76,z42,z3,z4,z5]),(0,[z0,z68,z76,z1,z2,z4,z5]),(0,[z0,z1,z2,z168,z3,z4,z5]),(0,[z0,z1,z48,z2,z3,z85,z4]),(0,[z0,z1,z169,z2,z3,z4,z5])],[(0,[z135,z86,z1,z2,z3,z4,z5]),(0,[z12,z1,z170,z2,z3,z4,z5]),(0,[z0,z9,z1,z48,z2,z3,z4]),(0,[z0,z37,z171,z1,z2,z3,z4]),(0,[z0,z51,z2,z3,z4,z5,z172]),(0,[z0,z1,z2,z3,z4,z5,z172]),(0,[z173,z0,z1,z2,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z174,z4,z5]),(0,[z47,z0,z9,z1,z2,z4,z5]),(1,[z0,z9,z68,z2,z4,z5]),(1,[z0,z1,z2,z3,z175,z5])],[(0,[z49,z14,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z176,z3,z4,z5]),(0,[z0,z9,z1,z2,z3,z177,z4]),(0,[z0,z9,z1,z2,z178,z4,z5])],[(0,[z135,z0,z41,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z179,z5]),(0,[z0,z1,z2,z3,z4,z5,z69]),(0,[z0,z180,z1,z2,z3,z4,z5]),(0,[z0,z18,z34,z1,z2,z3,z5]),(0,[z0,z1,z2,z149,z4,z5,z181]),(0,[z0,z1,z182,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z183,z5])],[(0,[z0,z1,z184,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z185]),(0,[z0,z1,z2,z3,z4,z186,z5]),(0,[z0,z68,z1,z42,z2,z4,z5]),(0,[z0,z1,z2,z187,z3,z4,z5]),(0,[z0,z9,z1,z2,z4,z5,z58]),(0,[z0,z37,z1,z2,z3,z4,z188]),(0,[z0,z1,z189,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z190,z5])],[(0,[z86,z0,z1,z48,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z191,z5]),(0,[z0,z1,z2,z3,z149,z4,z5]),(0,[z0,z1,z2,z3,z192,z4,z5])],[(0,[z0,z1,z2,z3,z193,z4,z5])],[(0,[z0,z68,z1,z2,z107,z4,z5]),(0,[z0,z9,z1,z2,z3,z194,z5]),(0,[z0,z1,z2,z3,z195,z4,z5]),(0,[z0,z37,z1,z2,z3,z56,z4]),(0,[z0,z37,z1,z2,z3,z112,z4])],[(0,[z0,z196,z1,z2,z3,z4,z5]),(0,[z197,z0,z1,z2,z3,z4,z5]),(0,[z0,z198,z9,z1,z2,z4,z5]),(0,[z199,z0,z68,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z200,z4,z5]),(0,[z0,z201,z1,z2,z3,z4,z5]),(0,[z202,z0,z1,z2,z3,z4,z5])]],
   [[(1,[z0,z162,z1,z2,z3,z4]),(0,[z0,z37,z1,z2,z3,z4,z203]),(0,[z0,z1,z204,z2,z3,z4,z5]),(0,[z82,z0,z1,z2,z3,z161,z4]),(0,[z0,z1,z2,z205,z3,z4,z5]),(0,[z0,z1,z2,z3,z206,z4,z5]),(0,[z25,z0,z1,z48,z2,z3,z4]),(1,[z0,z18,z1,z3,z5,z19])],[(0,[z0,z1,z2,z3,z4,z5,z207]),(0,[z0,z1,z42,z2,z3,z4,z5]),(0,[z208,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z209,z4,z5]),(0,[z134,z0,z80,z1,z2,z3,z4])],[(0,[z33,z0,z1,z2,z3,z112,z5]),(0,[z210,z0,z9,z1,z2,z4,z5]),(0,[z0,z18,z9,z1,z2,z4,z5]),(0,[z0,z211,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z212,z3,z4,z5]),(0,[z47,z12,z0,z1,z3,z4,z5]),(0,[z0,z1,z2,z3,z213,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z214])],[(0,[z215,z1,z2,z59,z3,z4,z5]),(0,[z0,z1,z216,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z217,z4,z5]),(0,[z0,z68,z1,z2,z4,z5,z188]),(1,[z0,z68,z2,z114,z4,z5]),(1,[z25,z0,z2,z3,z105,z4]),(0,[z0,z37,z1,z2,z3,z4,z19]),(0,[z0,z80,z1,z48,z2,z3,z4]),(0,[z0,z1,z2,z138,z4,z5,z172]),(0,[z0,z218,z1,z2,z3,z4,z5])],[(0,[z0,z219,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z220,z4,z5]),(0,[z82,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z221,z5]),(0,[z0,z1,z2,z3,z4,z5,z222]),(0,[z223,z0,z68,z1,z2,z4,z5]),(0,[z224,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z225,z5])],[(0,[z226,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z3,z4,z183,z5,z227]),(0,[z0,z1,z48,z2,z178,z3,z4]),(0,[z134,z0,z1,z2,z3,z4,z5])],[(0,[z0,z9,z1,z228,z2,z4,z5]),(0,[z0,z9,z1,z2,z115,z4,z5]),(0,[z0,z37,z68,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z229,z4,z5])]],
   [[(0,[z151,z0,z68,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z230]),(0,[z0,z1,z231,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z232,z4,z5]),(0,[z49,z0,z1,z169,z3,z4,z5]),(0,[z233,z0,z1,z2,z3,z4,z5])],[(0,[z12,z0,z76,z1,z3,z4,z5]),(0,[z0,z68,z1,z2,z4,z5,z203]),(0,[z234,z0,z1,z2,z3,z4,z5]),(0,[z0,z235,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z236,z4,z5])],[(0,[z0,z196,z1,z46,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z237,z5]),(0,[z0,z1,z2,z3,z238,z4,z5]),(0,[z0,z68,z1,z2,z101,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z239])],[(0,[z0,z1,z2,z3,z4,z240,z5]),(0,[z0,z1,z2,z3,z4,z5,z241]),(0,[z0,z242,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z243,z5]),(0,[z0,z1,z2,z3,z149,z5,z172]),(0,[z0,z1,z2,z244,z3,z4,z5]),(1,[z0,z1,z2,z3,z101,z113])],[(0,[z0,z37,z1,z169,z2,z3,z4]),(0,[z0,z1,z2,z245,z3,z4,z5]),(0,[z0,z1,z2,z246,z3,z4,z5]),(0,[z0,z1,z2,z101,z4,z5,z247])],[(0,[z248,z0,z1,z46,z3,z4,z5]),(0,[z47,z0,z76,z2,z3,z4,z5]),(0,[z47,z0,z2,z10,z3,z4,z5]),(0,[z0,z42,z2,z10,z3,z4,z5]),(1,[z0,z1,z2,z61,z4,z5]),(0,[z0,z68,z1,z2,z4,z5,z19]),(0,[z0,z11,z1,z2,z3,z149,z5]),(1,[z0,z1,z2,z4,z5,z249]),(0,[z0,z1,z2,z250,z3,z4,z5]),(0,[z0,z1,z251,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z252,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z253]),(0,[z36,z0,z68,z1,z2,z4,z5]),(0,[z223,z0,z9,z1,z2,z4,z5])],[(0,[z254,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z255,z4,z5]),(0,[z0,z256,z9,z1,z2,z4,z5]),(0,[z257,z0,z1,z2,z3,z4,z5]),(0,[z258,z0,z37,z1,z2,z3,z4]),(1,[z0,z51,z2,z3,z4,z5]),(0,[z0,z1,z259,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z113,z58])]],
   [[(0,[z0,z9,z1,z46,z2,z4,z5])],[(0,[z0,z260,z1,z2,z3,z4,z5]),(0,[z261,z0,z1,z2,z3,z4,z5]),(0,[z151,z0,z9,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z262]),(0,[z14,z0,z1,z2,z263,z4,z5]),(0,[z36,z0,z1,z2,z3,z101,z5]),(0,[z0,z1,z2,z264,z3,z4,z5]),(0,[z0,z9,z265,z1,z2,z4,z5]),(0,[z0,z1,z2,z266,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z267,z5]),(0,[z0,z1,z2,z161,z4,z5,z58])],[(0,[z0,z1,z2,z268,z3,z4,z5]),(0,[z0,z1,z2,z59,z3,z4,z5]),(0,[z0,z1,z2,z269,z3,z4,z5]),(0,[z0,z270,z1,z2,z3,z5,z203]),(0,[z0,z11,z68,z1,z2,z4,z5]),(0,[z0,z271,z1,z2,z3,z4,z5]),(0,[z0,z80,z1,z2,z3,z5,z113])],[(0,[z0,z1,z35,z2,z3,z112,z5]),(0,[z0,z1,z48,z2,z3,z4,z58])],[(0,[z12,z0,z1,z2,z3,z4,z5]),(0,[z0,z37,z1,z170,z2,z3,z4]),(0,[z0,z1,z2,z272,z3,z4,z5]),(0,[z0,z1,z2,z3,z221,z4,z5]),(0,[z0,z1,z273,z2,z3,z4,z5]),(1,[z0,z34,z2,z3,z5,z239]),(0,[z0,z1,z2,z3,z4,z5,z64]),(0,[z0,z274,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z275,z5]),(0,[z0,z1,z2,z3,z4,z276,z5])],[(0,[z0,z77,z1,z2,z3,z4,z5]),(0,[z82,z0,z26,z1,z2,z3,z4]),(0,[z0,z1,z2,z277,z4,z5,z239]),(0,[z0,z1,z278,z48,z2,z3,z4]),(0,[z134,z0,z1,z2,z3,z5,z172])],[(1,[z215,z1,z2,z59,z4,z5]),(0,[z0,z9,z1,z2,z4,z183,z5]),(0,[z279,z0,z68,z1,z2,z4,z5]),(0,[z223,z0,z37,z1,z2,z3,z4])],[(0,[z0,z1,z280,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z4,z281]),(0,[z0,z18,z1,z35,z3,z4,z5]),(0,[z0,z1,z48,z35,z2,z3,z4]),(0,[z0,z1,z2,z178,z3,z112,z5])]],
   [[(0,[z0,z1,z282,z2,z3,z4,z5]),(0,[z0,z1,z48,z2,z3,z4,z99]),(0,[z0,z1,z2,z144,z105,z4,z5]),(0,[z0,z37,z37,z1,z2,z3,z4]),(0,[z0,z1,z2,z283,z3,z4,z5]),(0,[z0,z1,z2,z284,z3,z4,z5])],[(0,[z151,z0,z37,z1,z2,z3,z4]),(1,[z0,z1,z2,z3,z4,z13]),(0,[z0,z285,z1,z2,z3,z4,z5]),(0,[z215,z0,z68,z1,z2,z4,z5]),(0,[z0,z1,z42,z2,z187,z4,z5]),(0,[z0,z68,z1,z2,z286,z4,z5]),(0,[z0,z1,z287,z2,z3,z4,z5]),(1,[z0,z1,z2,z277,z4,z5]),(0,[z0,z1,z2,z288,z3,z4,z5])],[(1,[z248,z0,z1,z3,z4,z5]),(1,[z142,z0,z2,z3,z4,z5]),(0,[z0,z1,z2,z289,z3,z4,z5]),(0,[z0,z26,z2,z3,z4,z5,z188]),(0,[z0,z1,z290,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z249]),(0,[z0,z1,z2,z3,z4,z111,z5]),(0,[z0,z291,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z292]),(0,[z0,z1,z293,z2,z3,z4,z5]),(0,[z0,z9,z34,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z294])],[(0,[z295,z0,z1,z2,z3,z4,z5]),(0,[z0,z68,z1,z2,z3,z4,z5]),(0,[z0,z37,z1,z2,z114,z3,z4]),(1,[z0,z1,z2,z148,z4,z5]),(1,[z0,z1,z2,z3,z4,z116]),(0,[z0,z37,z1,z2,z3,z101,z4])],[(0,[z33,z0,z68,z1,z2,z4,z5]),(0,[z0,z68,z1,z2,z112,z4,z5]),(0,[z0,z34,z1,z2,z3,z149,z5]),(0,[z0,z1,z2,z296,z3,z4,z5]),(0,[z0,z37,z1,z2,z160,z3,z4]),(0,[z0,z1,z48,z2,z3,z297,z4]),(0,[z0,z1,z2,z3,z4,z5,z298])],[(0,[z0,z1,z299,z2,z3,z4,z5]),(0,[z86,z0,z1,z2,z300,z4,z5]),(0,[z0,z235,z1,z2,z10,z3,z5]),(0,[z0,z1,z228,z2,z3,z4,z5]),(0,[z301,z0,z1,z2,z3,z4,z5])]],
   [[(0,[z84,z0,z9,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z302]),(0,[z0,z68,z1,z169,z2,z4,z5]),(0,[z0,z34,z1,z2,z3,z5,z113]),(0,[z0,z1,z2,z303,z3,z4,z5]),(0,[z0,z18,z1,z2,z3,z112,z5]),(0,[z0,z1,z3,z56,z4,z5,z19]),(0,[z0,z1,z2,z138,z3,z112,z5])],[(0,[z0,z1,z1,z2,z3,z4,z5]),(0,[z33,z0,z1,z2,z3,z101,z5]),(1,[z234,z1,z2,z3,z4,z5]),(1,[z0,z68,z1,z2,z4,z5]),(0,[z304,z0,z1,z2,z3,z4,z5]),(0,[z0,z37,z1,z2,z3,z4,z113]),(0,[z0,z1,z48,z2,z3,z4,z183])],[(0,[z215,z0,z9,z1,z2,z4,z5]),(1,[z0,z1,z2,z3,z4,z60]),(0,[z0,z1,z2,z3,z4,z305,z5])],[(1,[z0,z1,z2,z3,z5,z69]),(0,[z0,z1,z2,z3,z306,z4,z5]),(0,[z0,z1,z2,z307,z4,z5,z188]),(0,[z0,z1,z2,z3,z4,z5,z308]),(0,[z0,z309,z1,z2,z3,z4,z5])],[(0,[z33,z0,z11,z1,z2,z3,z5]),(0,[z310,z0,z9,z1,z2,z4,z5]),(1,[z0,z9,z1,z2,z194,z5]),(0,[z0,z1,z2,z311,z3,z4,z5]),(0,[z0,z1,z2,z3,z105,z4,z58]),(0,[z0,z1,z2,z178,z112,z4,z5])],[(0,[z0,z37,z41,z1,z2,z3,z4]),(1,[z14,z1,z2,z263,z4,z5]),(1,[z0,z26,z2,z3,z4,z188]),(0,[z0,z137,z1,z48,z2,z3,z4])],[(0,[z0,z1,z2,z3,z312,z4,z5]),(0,[z25,z84,z0,z1,z2,z3,z4]),(0,[z0,z313,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z314]),(0,[z0,z37,z1,z2,z3,z4,z227])],[(0,[z0,z315,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z316])]],
   [[(0,[z0,z68,z1,z170,z2,z4,z5]),(0,[z0,z1,z2,z59,z3,z317,z4]),(0,[z84,z0,z37,z1,z2,z3,z4]),(0,[z0,z9,z1,z48,z2,z4,z5]),(0,[z0,z26,z1,z48,z2,z3,z4]),(0,[z0,z1,z2,z3,z318,z4,z5]),(1,[z0,z37,z1,z3,z4,z227])],[(0,[z0,z1,z319,z2,z3,z4,z5]),(0,[z0,z2,z3,z105,z4,z5,z188]),(0,[z0,z1,z320,z2,z3,z4,z5]),(0,[z0,z1,z145,z2,z3,z4,z5])],[(0,[z0,z1,z46,z2,z3,z4,z5]),(0,[z215,z0,z37,z1,z2,z3,z4]),(0,[z0,z68,z1,z2,z4,z5,z113]),(0,[z321,z0,z1,z2,z3,z4,z5])],[(0,[z0,z68,z1,z2,z263,z4,z5]),(0,[z0,z37,z1,z2,z59,z3,z4]),(0,[z0,z9,z1,z2,z138,z4,z5]),(0,[z0,z1,z2,z3,z112,z149,z5]),(0,[z0,z1,z48,z2,z3,z4,z172])],[],[(0,[z84,z0,z1,z2,z3,z101,z4]),(0,[z0,z322,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z323,z4,z5]),(0,[z0,z37,z1,z90,z2,z3,z4]),(0,[z0,z1,z324,z2,z3,z4,z5])],[(0,[z0,z325,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z326,z4,z5])],[(0,[z33,z0,z37,z1,z2,z3,z4]),(0,[z0,z68,z1,z2,z4,z5,z227]),(0,[z0,z1,z2,z3,z327,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z328])]],
   [[(0,[z151,z0,z76,z1,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z329]),(0,[z0,z76,z1,z42,z3,z4,z5]),(1,[z0,z1,z2,z43,z4,z5]),(0,[z49,z0,z1,z2,z50,z4,z5]),(0,[z0,z37,z1,z2,z2,z3,z4]),(0,[z0,z1,z182,z48,z2,z3,z4]),(0,[z0,z1,z2,z330,z3,z4,z5]),(0,[z0,z1,z2,z3,z331,z4,z5])],[(0,[z0,z1,z2,z178,z263,z4,z5]),(0,[z36,z0,z1,z2,z3,z15,z5]),(0,[z0,z68,z1,z2,z114,z4,z5])],[(0,[z1,z2,z59,z3,z263,z4,z5]),(0,[z0,z1,z332,z2,z3,z4,z5]),(0,[z333,z0,z1,z2,z3,z4,z5]),(0,[z199,z0,z1,z2,z3,z4,z5]),(0,[z47,z0,z68,z1,z2,z4,z5]),(0,[z334,z0,z1,z2,z3,z4,z5]),(0,[z0,z68,z1,z2,z160,z4,z5])],[(0,[z0,z1,z335,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z336,z5]),(0,[z0,z1,z2,z337,z3,z4,z5]),(0,[z0,z1,z90,z2,z3,z161,z4])],[(0,[z0,z338,z1,z2,z3,z4,z5]),(0,[z0,z68,z1,z2,z10,z4,z5])],[(0,[z41,z1,z46,z2,z3,z4,z5]),(0,[z0,z1,z2,z300,z3,z4,z5]),(0,[z234,z1,z2,z10,z3,z4,z5]),(0,[z0,z9,z1,z2,z3,z339,z5]),(0,[z0,z1,z2,z286,z3,z4,z5]),(0,[z0,z37,z1,z2,z246,z3,z4]),(0,[z0,z37,z1,z2,z3,z161,z4]),(0,[z0,z1,z48,z48,z2,z3,z4]),(0,[z0,z1,z2,z340,z3,z4,z5])],[(0,[z135,z47,z0,z2,z3,z4,z5]),(0,[z0,z1,z282,z46,z2,z3,z4]),(0,[z1,z2,z104,z10,z3,z4,z5]),(0,[z0,z1,z145,z2,z3,z4,z19]),(0,[z0,z1,z2,z3,z101,z4,z113])],[(0,[z0,z1,z2,z341,z107,z4,z5]),(0,[z0,z1,z2,z342,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z343]),(0,[z0,z344,z1,z2,z3,z4,z5])]],
   [[(0,[z223,z0,z1,z2,z3,z4,z5]),(0,[z345,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z346,z4,z5]),(0,[z0,z1,z90,z2,z3,z4,z5]),(0,[z0,z1,z2,z347,z3,z4,z5])],[(0,[z0,z68,z41,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z348]),(0,[z0,z1,z349,z2,z3,z4,z5]),(0,[z0,z350,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z351,z4,z5]),(0,[z0,z37,z1,z352,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z353,z5]),(0,[z354,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z355]),(0,[z0,z1,z2,z3,z163,z4,z5]),(1,[z0,z1,z2,z3,z267,z5]),(0,[z0,z37,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z356,z4,z5]),(0,[z0,z1,z357,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z358,z4,z5]),(0,[z0,z1,z359,z2,z107,z3,z5]),(0,[z12,z0,z1,z170,z3,z4,z5]),(0,[z360,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z361,z2,z3,z4,z5]),(0,[z0,z1,z362,z2,z3,z4,z5]),(1,[z0,z1,z2,z307,z4,z5]),(0,[z0,z1,z2,z3,z363,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z364]),(0,[z0,z1,z2,z3,z365,z4,z5]),(0,[z0,z18,z68,z1,z2,z4,z5]),(0,[z0,z37,z1,z2,z3,z105,z4]),(0,[z0,z1,z2,z3,z4,z5,z366]),(1,[z0,z1,z48,z3,z4,z183]),(0,[z134,z0,z1,z48,z2,z3,z4]),(0,[z0,z1,z2,z160,z3,z4,z5])],[(0,[z0,z1,z170,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z367,z4,z5]),(0,[z0,z37,z1,z2,z3,z15,z4]),(0,[z0,z1,z169,z2,z50,z4,z5]),(0,[z0,z1,z368,z2,z3,z4,z5])],[(0,[z0,z68,z1,z2,z4,z29,z5]),(0,[z0,z1,z2,z3,z4,z203,z113]),(0,[z0,z1,z2,z3,z4,z369,z5]),(0,[z0,z1,z48,z2,z3,z4,z239]),(0,[z0,z1,z48,z2,z3,z115,z4])],[(0,[z0,z1,z2,z370,z3,z4,z5]),(1,[z0,z371,z1,z2,z3,z5]),(0,[z0,z68,z1,z2,z59,z4,z5]),(0,[z0,z1,z2,z372,z3,z4,z5])]],
   [[(0,[z33,z0,z1,z2,z373,z4,z5]),(0,[z0,z1,z2,z3,z4,z374,z5]),(0,[z375,z0,z68,z1,z2,z4,z5]),(0,[z0,z1,z376,z2,z3,z4,z5])],[(0,[z377,z0,z1,z2,z3,z4,z5]),(0,[z36,z0,z1,z2,z3,z4,z5]),(0,[z33,z0,z1,z2,z3,z15,z5]),(0,[z0,z378,z1,z2,z3,z4,z5]),(0,[z379,z0,z9,z1,z2,z4,z5]),(0,[z0,z9,z1,z2,z3,z4,z281]),(0,[z0,z68,z1,z90,z2,z4,z5]),(0,[z380,z0,z37,z1,z2,z3,z4])],[(1,[z0,z1,z381,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z382,z5]),(0,[z0,z18,z11,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z383,z5]),(0,[z0,z1,z2,z384,z3,z4,z5])],[(0,[z0,z1,z385,z2,z3,z4,z5]),(1,[z0,z1,z2,z373,z4,z5]),(0,[z0,z386,z1,z2,z3,z4,z5]),(0,[z47,z0,z37,z1,z2,z3,z4]),(0,[z0,z9,z1,z2,z85,z4,z5]),(0,[z0,z1,z2,z50,z3,z267,z5]),(0,[z0,z1,z387,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z388,z4,z5])],[(1,[z0,z1,z368,z2,z3,z4]),(0,[z0,z1,z2,z3,z5,z113,z172]),(0,[z0,z1,z2,z3,z4,z389,z5]),(0,[z390,z0,z1,z2,z3,z4,z5])],[(0,[z135,z0,z1,z48,z2,z3,z4]),(0,[z0,z1,z2,z3,z391,z4,z5]),(0,[z0,z11,z1,z2,z3,z4,z5]),(0,[z0,z2,z3,z149,z4,z5,z239]),(0,[z0,z1,z2,z392,z3,z4,z5])],[(0,[z0,z1,z2,z3,z393,z4,z5]),(0,[z14,z0,z1,z2,z3,z4,z5]),(0,[z394,z0,z1,z2,z3,z4,z5]),(1,[z0,z395,z1,z2,z3,z5])],[(0,[z0,z1,z299,z46,z3,z4,z5]),(0,[z0,z1,z2,z59,z3,z396,z5]),(0,[z0,z1,z397,z2,z10,z3,z4]),(0,[z398,z0,z1,z2,z3,z4,z5])]],
   [[(0,[z41,z1,z170,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z399]),(0,[z0,z68,z1,z2,z400,z4,z5])],[(0,[z14,z0,z1,z169,z2,z4,z5]),(0,[z279,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z188]),(0,[z0,z1,z401,z2,z3,z4,z5])],[(0,[z0,z37,z26,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z105,z402,z5]),(0,[z0,z1,z403,z48,z2,z3,z4])],[(1,[z45,z0,z1,z2,z3,z4]),(0,[z0,z9,z68,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z281]),(0,[z0,z1,z2,z3,z4,z5,z404]),(0,[z0,z1,z2,z3,z4,z5,z139]),(0,[z0,z405,z1,z2,z3,z4,z5])],[(0,[z0,z41,z1,z2,z3,z4,z5]),(0,[z406,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z407,z4,z5]),(0,[z215,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z13]),(0,[z0,z9,z34,z1,z2,z4,z5]),(0,[z0,z9,z1,z35,z2,z4,z5]),(0,[z0,z62,z1,z2,z3,z4,z5]),(0,[z0,z68,z1,z2,z161,z4,z5]),(0,[z0,z1,z2,z3,z31,z4,z5]),(0,[z0,z18,z37,z1,z2,z3,z4])],[(0,[z0,z1,z408,z2,z3,z4,z5]),(0,[z409,z0,z1,z2,z3,z4,z5]),(1,[z36,z1,z2,z3,z15,z5]),(0,[z0,z265,z1,z2,z3,z4,z5]),(0,[z0,z68,z1,z1,z2,z4,z5]),(0,[z134,z0,z34,z1,z2,z3,z5]),(0,[z410,z0,z1,z48,z2,z3,z4])],[(1,[z0,z1,z282,z2,z3,z4]),(0,[z215,z0,z1,z169,z2,z4,z5]),(0,[z33,z0,z1,z2,z3,z4,z411]),(0,[z0,z1,z2,z412,z101,z4,z5]),(0,[z0,z1,z2,z3,z101,z4,z5])]],
   [[(0,[z36,z0,z1,z2,z3,z5,z172]),(0,[z0,z37,z1,z2,z50,z3,z4]),(0,[z0,z1,z2,z160,z3,z4,z58])],[(0,[z0,z413,z1,z2,z3,z4,z5]),(0,[z0,z37,z1,z2,z3,z263,z4]),(0,[z33,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z373,z4,z5]),(0,[z414,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z161,z105,z4]),(0,[z0,z1,z352,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z415,z4,z5])],[(0,[z0,z416,z1,z2,z3,z4,z5]),(0,[z215,z14,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z4,z411]),(1,[z0,z1,z2,z4,z5,z417]),(0,[z418,z0,z1,z2,z3,z4,z5])],[(0,[z84,z0,z1,z2,z3,z4,z203]),(0,[z0,z1,z2,z3,z161,z4,z188]),(1,[z0,z2,z3,z4,z5,z44])],[(1,[z0,z1,z2,z3,z4,z5]),(0,[z0,z419,z1,z2,z3,z4,z5]),(0,[z0,z37,z1,z2,z3,z4,z29]),(0,[z0,z1,z2,z420,z3,z4,z5]),(0,[z0,z9,z9,z1,z2,z4,z5]),(0,[z0,z421,z68,z1,z2,z4,z5]),(0,[z25,z0,z68,z1,z2,z4,z5]),(0,[z0,z1,z48,z2,z3,z149,z4]),(0,[z0,z1,z422,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z177,z4,z5]),(0,[z423,z0,z1,z2,z3,z4,z5]),(0,[z424,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z160,z3,z389,z5])],[(0,[z0,z1,z2,z341,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z60]),(0,[z0,z1,z2,z3,z317,z4,z5]),(0,[z0,z1,z2,z3,z425,z4,z5]),(0,[z0,z9,z1,z2,z4,z5,z172]),(0,[z0,z68,z1,z2,z4,z426,z5]),(0,[z0,z1,z35,z2,z3,z56,z5])],[(0,[z0,z427,z1,z2,z3,z4,z5]),(0,[z0,z9,z76,z1,z2,z4,z5]),(0,[z0,z1,z2,z148,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z428,z5]),(0,[z429,z0,z1,z2,z3,z4,z5])]],
   [[(0,[z0,z37,z1,z46,z2,z3,z4]),(0,[z0,z430,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z431]),(0,[z0,z1,z2,z3,z4,z432,z5]),(0,[z0,z1,z2,z3,z4,z5,z433]),(0,[z0,z2,z114,z3,z85,z4,z5]),(0,[z0,z80,z68,z1,z2,z4,z5]),(0,[z0,z1,z2,z434,z3,z4,z5])],[(0,[z86,z0,z9,z1,z2,z4,z5]),(0,[z0,z1,z2,z2,z3,z4,z5]),(0,[z0,z76,z42,z2,z3,z4,z5]),(0,[z435,z0,z1,z2,z3,z4,z5])],[(0,[z0,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z436,z3,z4,z5]),(0,[z215,z0,z1,z2,z263,z4,z5]),(0,[z0,z1,z2,z3,z437,z4,z5]),(0,[z84,z0,z68,z1,z2,z4,z5]),(0,[z0,z1,z2,z438,z3,z4,z5]),(0,[z0,z1,z2,z3,z439,z4,z5]),(0,[z440,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z441,z4]),(0,[z0,z1,z2,z3,z4,z5,z442])],[(0,[z0,z1,z359,z2,z3,z4,z5]),(1,[z0,z9,z1,z2,z339,z5]),(0,[z0,z9,z1,z2,z149,z4,z5]),(0,[z0,z443,z37,z1,z2,z3,z4])],[(0,[z12,z0,z1,z107,z3,z4,z5]),(0,[z14,z1,z2,z3,z263,z4,z5]),(0,[z82,z0,z1,z2,z3,z4,z58]),(0,[z0,z1,z2,z3,z444,z4,z5]),(0,[z0,z1,z2,z3,z445,z4,z5]),(0,[z0,z446,z1,z2,z3,z4,z5])],[(0,[z0,z1,z447,z2,z107,z3,z4]),(0,[z0,z1,z448,z2,z3,z4,z5]),(0,[z25,z0,z9,z1,z2,z4,z5]),(0,[z0,z9,z68,z2,z3,z4,z5]),(0,[z0,z1,z2,z50,z3,z4,z5]),(0,[z0,z1,z2,z449,z3,z4,z5]),(0,[z0,z1,z48,z3,z4,z183,z5])],[(1,[z0,z196,z1,z2,z3,z5]),(0,[z0,z68,z26,z1,z2,z4,z5]),(0,[z0,z450,z1,z2,z3,z4,z5])],[(0,[z135,z0,z9,z1,z2,z4,z5]),(0,[z47,z0,z1,z42,z3,z4,z5]),(0,[z451,z0,z1,z2,z3,z4,z5]),(0,[z0,z452,z37,z1,z2,z3,z4]),(0,[z0,z1,z2,z453,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z454]),(0,[z0,z1,z2,z455,z3,z4,z5])]],
   [[(0,[z0,z260,z1,z46,z2,z4,z5]),(0,[z0,z1,z2,z3,z456,z4,z5]),(0,[z0,z1,z46,z48,z2,z3,z4]),(0,[z33,z0,z1,z2,z3,z5,z172]),(0,[z1,z2,z3,z4,z99,z5,z203]),(0,[z457,z0,z68,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z458,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z417]),(0,[z0,z1,z2,z3,z459,z4,z5])],[(0,[z86,z0,z37,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z460,z4,z5]),(0,[z82,z0,z1,z2,z3,z4,z99]),(0,[z0,z1,z397,z2,z3,z4,z5]),(0,[z0,z80,z9,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z461])],[(0,[z0,z1,z2,z3,z3,z4,z5]),(0,[z134,z84,z0,z1,z2,z3,z4]),(1,[z0,z9,z1,z2,z177,z4]),(0,[z0,z123,z1,z2,z3,z4,z5]),(0,[z49,z0,z1,z48,z2,z3,z4]),(0,[z0,z1,z35,z2,z3,z4,z5]),(0,[z0,z462,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z412,z3,z4,z5])],[(0,[z0,z76,z1,z10,z3,z4,z5]),(0,[z0,z37,z1,z2,z10,z3,z4]),(0,[z0,z11,z2,z3,z149,z4,z5]),(0,[z0,z1,z2,z50,z3,z441,z4]),(0,[z0,z18,z1,z2,z3,z56,z5]),(0,[z0,z1,z2,z3,z112,z4,z5])],[(0,[z0,z463,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z464,z3,z4,z5]),(0,[z0,z68,z1,z2,z50,z4,z5]),(0,[z0,z1,z2,z465,z3,z4,z5]),(0,[z49,z0,z1,z2,z178,z4,z5]),(0,[z0,z1,z2,z3,z466,z4,z5])],[(0,[z0,z1,z2,z3,z467,z4,z5]),(0,[z47,z0,z1,z2,z3,z4,z5]),(0,[z25,z0,z37,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z402,z5]),(0,[z0,z1,z2,z3,z4,z5,z468])],[(0,[z36,z0,z18,z1,z2,z3,z5]),(1,[z0,z378,z1,z2,z4,z5]),(0,[z0,z1,z2,z105,z4,z5,z249]),(0,[z0,z1,z469,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z441,z4,z5]),(0,[z0,z1,z2,z178,z3,z4,z5]),(0,[z0,z1,z2,z470,z3,z4,z5])],[(0,[z0,z68,z1,z2,z4,z99,z5]),(0,[z0,z9,z1,z2,z4,z5,z281]),(0,[z0,z11,z1,z2,z3,z5,z239])]],
   [[(0,[z12,z0,z1,z2,z3,z4,z353]),(0,[z14,z0,z1,z2,z59,z4,z5]),(0,[z0,z1,z471,z2,z3,z4,z5]),(0,[z0,z472,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z473,z4]),(0,[z0,z1,z90,z2,z161,z4,z5])],[(0,[z0,z1,z2,z3,z4,z474,z5]),(0,[z0,z1,z48,z42,z2,z3,z4]),(0,[z0,z9,z1,z2,z4,z5,z239]),(1,[z0,z1,z2,z3,z4,z57])],[(1,[z86,z41,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z317,z4]),(0,[z82,z134,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z475,z4,z5])],[(1,[z0,z1,z2,z341,z4,z5])],[(0,[z0,z68,z1,z46,z2,z4,z5]),(0,[z0,z1,z48,z2,z107,z3,z4]),(0,[z36,z0,z80,z1,z2,z3,z5]),(0,[z0,z198,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z187,z4,z5]),(0,[z0,z476,z1,z2,z3,z149,z4]),(0,[z0,z477,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z478,z5]),(0,[z0,z1,z2,z277,z3,z4,z5]),(1,[z0,z1,z2,z3,z389,z5])],[(1,[z0,z463,z1,z2,z3,z5]),(0,[z0,z479,z1,z2,z3,z4,z5]),(1,[z0,z37,z9,z1,z2,z4]),(0,[z0,z1,z480,z2,z3,z4,z5]),(0,[z25,z0,z1,z2,z3,z4,z113]),(0,[z0,z80,z1,z2,z3,z101,z4])],[(0,[z0,z1,z2,z3,z481,z4,z5]),(0,[z0,z1,z2,z3,z482,z4,z5]),(1,[z0,z235,z1,z2,z3,z5]),(0,[z210,z0,z1,z2,z3,z4,z5]),(0,[z0,z68,z2,z114,z3,z4,z5]),(0,[z0,z18,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z138,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z483,z5]),(0,[z0,z1,z2,z3,z4,z5,z113])]],
   [[(0,[z151,z41,z1,z2,z3,z4,z5]),(0,[z142,z0,z2,z107,z3,z4,z5]),(0,[z0,z1,z2,z3,z263,z4,z5]),(0,[z0,z484,z1,z2,z3,z4,z5]),(0,[z0,z2,z114,z3,z149,z4,z5]),(1,[z0,z476,z1,z2,z3,z4]),(0,[z354,z0,z1,z48,z2,z3,z4])],[(0,[z485,z0,z1,z2,z3,z4,z5]),(0,[z27,z0,z1,z2,z107,z4,z5]),(0,[z0,z1,z2,z3,z4,z486,z5]),(0,[z0,z1,z487,z2,z3,z4,z5]),(0,[z0,z1,z2,z488,z3,z4,z5]),(0,[z0,z1,z169,z2,z178,z4,z5]),(0,[z0,z1,z2,z489,z3,z4,z5]),(0,[z0,z1,z35,z2,z3,z5,z172])],[(0,[z0,z68,z1,z2,z4,z183,z5]),(0,[z49,z0,z1,z2,z115,z4,z5]),(0,[z0,z490,z1,z2,z3,z4,z5]),(0,[z0,z491,z1,z2,z3,z4,z5]),(0,[z0,z171,z1,z2,z3,z4,z5])],[(0,[z375,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z87,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z492]),(0,[z0,z1,z2,z114,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z493]),(0,[z0,z37,z1,z2,z138,z3,z4]),(1,[z0,z1,z90,z2,z161,z4])],[(0,[z0,z1,z2,z3,z494,z4,z5]),(0,[z0,z37,z1,z2,z3,z85,z4]),(0,[z0,z1,z2,z3,z495,z4,z5]),(0,[z258,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z496,z4,z5]),(0,[z497,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z498,z2,z3,z4,z5]),(0,[z0,z1,z2,z499,z3,z4,z5]),(0,[z0,z1,z2,z3,z500,z4,z5]),(0,[z0,z1,z2,z178,z3,z5,z172])],[(0,[z33,z0,z18,z1,z2,z3,z5]),(0,[z25,z0,z2,z3,z105,z4,z5]),(0,[z0,z1,z501,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z502,z4,z5]),(0,[z0,z1,z2,z160,z4,z5,z58])],[(0,[z0,z1,z503,z2,z3,z4,z5]),(0,[z36,z0,z1,z48,z2,z3,z4]),(0,[z0,z1,z48,z504,z2,z3,z4]),(0,[z0,z1,z504,z2,z3,z4,z5]),(0,[z0,z1,z505,z2,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z506,z4,z5]),(0,[z0,z37,z80,z1,z2,z3,z4]),(0,[z0,z1,z2,z112,z4,z5,z172]),(0,[z0,z1,z2,z3,z507,z4,z5])],[(0,[z0,z76,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z161,z4,z113]),(0,[z0,z1,z2,z3,z4,z508,z5])],[(0,[z0,z1,z509,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z510]),(0,[z0,z1,z2,z3,z511,z4,z5]),(0,[z0,z1,z2,z3,z473,z4,z5])],[(0,[z0,z1,z2,z512,z3,z4,z5]),(1,[z0,z9,z2,z85,z4,z5]),(0,[z0,z11,z1,z48,z2,z3,z4]),(0,[z513,z0,z1,z2,z3,z4,z5])],[(0,[z514,z0,z1,z2,z3,z4,z5]),(0,[z14,z0,z1,z48,z2,z3,z4]),(0,[z33,z0,z80,z1,z2,z3,z5]),(0,[z0,z256,z1,z2,z3,z4,z5]),(0,[z0,z515,z1,z2,z3,z4,z5])],[(0,[z0,z1,z48,z2,z3,z4,z188]),(0,[z0,z443,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z516,z5])],[(1,[z0,z260,z1,z2,z4,z5]),(0,[z151,z0,z1,z2,z3,z4,z5]),(0,[z82,z0,z1,z48,z2,z3,z4]),(0,[z0,z1,z2,z517,z3,z4,z5]),(0,[z0,z18,z1,z2,z3,z5,z172]),(0,[z0,z1,z2,z138,z3,z5,z172])],[(0,[z0,z1,z2,z3,z518,z4,z5]),(0,[z0,z1,z2,z519,z3,z4,z5]),(0,[z520,z0,z1,z2,z3,z4,z5]),(0,[z0,z9,z1,z2,z112,z4,z5]),(0,[z0,z1,z169,z2,z115,z4,z5]),(0,[z521,z0,z1,z2,z3,z4,z5])]],
   [[(0,[z522,z0,z1,z2,z3,z4,z5]),(0,[z0,z523,z1,z2,z3,z4,z5]),(1,[z0,z37,z68,z1,z2,z4]),(0,[z0,z1,z48,z2,z3,z56,z4]),(0,[z0,z1,z48,z2,z3,z112,z4]),(1,[z0,z1,z2,z178,z112,z5]),(0,[z0,z1,z2,z3,z4,z5,z524])],[(0,[z0,z1,z2,z525,z3,z4,z5]),(0,[z0,z1,z2,z3,z526,z4,z5]),(0,[z0,z1,z2,z3,z43,z4,z5]),(0,[z527,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z528,z3,z4,z5]),(0,[z0,z1,z2,z3,z529,z4,z5])],[(0,[z0,z41,z1,z48,z2,z3,z4]),(0,[z0,z530,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z531,z4,z5]),(0,[z0,z1,z48,z2,z3,z4,z203]),(0,[z0,z34,z2,z3,z4,z5,z239]),(0,[z0,z1,z2,z3,z532,z4,z5]),(0,[z0,z533,z1,z2,z3,z4,z5])],[(0,[z151,z0,z1,z107,z3,z4,z5]),(0,[z534,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z535,z4,z5]),(0,[z0,z1,z2,z138,z3,z473,z4])],[(0,[z0,z1,z2,z536,z3,z4,z5]),(0,[z0,z1,z2,z537,z3,z4,z5]),(0,[z0,z9,z2,z3,z85,z4,z5]),(0,[z0,z68,z1,z2,z4,z5,z538]),(0,[z0,z68,z1,z48,z2,z4,z5]),(0,[z0,z37,z1,z2,z178,z3,z4])],[(0,[z0,z1,z2,z263,z4,z5,z172]),(0,[z0,z1,z2,z539,z3,z4,z5]),(0,[z0,z68,z1,z2,z56,z4,z5]),(0,[z0,z1,z2,z3,z112,z5,z239]),(0,[z0,z1,z2,z56,z4,z5,z417]),(0,[z0,z540,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z411]),(0,[z0,z1,z2,z3,z4,z541,z5]),(0,[z0,z1,z2,z10,z3,z4,z5]),(0,[z0,z1,z2,z3,z542,z4,z5]),(0,[z0,z1,z48,z2,z3,z4,z19]),(0,[z0,z80,z1,z2,z3,z161,z4])],[(0,[z543,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z122,z3,z4,z5]),(0,[z0,z157,z9,z1,z2,z4,z5]),(0,[z0,z68,z1,z2,z138,z4,z5]),(0,[z0,z544,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z545,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z546,z5]),(0,[z0,z1,z2,z178,z59,z4,z5]),(0,[z82,z84,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z5]),(0,[z84,z0,z1,z2,z3,z161,z4]),(0,[z0,z68,z1,z2,z105,z4,z5]),(0,[z0,z1,z2,z3,z149,z4,z64]),(0,[z0,z1,z169,z3,z115,z4,z5])],[(0,[z547,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z396,z5]),(0,[z0,z548,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z549,z4,z5]),(1,[z0,z1,z2,z4,z5,z181]),(0,[z25,z0,z1,z2,z3,z105,z4]),(0,[z0,z1,z2,z3,z4,z5,z550])],[(0,[z551,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z351,z4,z5]),(1,[z0,z1,z48,z2,z3,z4])],[(0,[z0,z1,z2,z552,z3,z4,z5]),(1,[z33,z1,z2,z3,z29,z5]),(0,[z25,z0,z1,z2,z3,z4,z188]),(0,[z0,z1,z169,z2,z4,z5,z172]),(0,[z0,z553,z1,z2,z3,z4,z5]),(0,[z0,z80,z1,z2,z3,z4,z5])],[(0,[z0,z9,z1,z2,z263,z4,z5]),(0,[z554,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z307,z4,z5]),(0,[z0,z37,z1,z2,z3,z192,z4]),(0,[z0,z1,z2,z3,z555,z4,z5])],[(0,[z556,z0,z1,z2,z3,z4,z5]),(0,[z12,z0,z1,z48,z2,z3,z4]),(0,[z84,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z400,z4,z5]),(0,[z0,z1,z2,z3,z4,z188,z58]),(0,[z0,z1,z2,z178,z138,z4,z5])],[(1,[z0,z1,z447,z2,z3,z4]),(0,[z0,z1,z48,z169,z2,z3,z4])],[(0,[z557,z0,z37,z1,z2,z3,z4]),(0,[z435,z0,z1,z48,z2,z3,z4]),(0,[z0,z1,z90,z2,z3,z4,z58])]],
   [[(0,[z27,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z558,z2,z3,z4,z5]),(0,[z134,z0,z68,z1,z2,z4,z5]),(0,[z0,z1,z90,z2,z160,z4,z5])],[(0,[z310,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z559,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z203]),(1,[z0,z1,z2,z3,z194,z5]),(1,[z0,z1,z2,z144,z4,z5]),(0,[z0,z37,z1,z2,z3,z4,z58]),(0,[z0,z560,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z561]),(0,[z0,z1,z562,z2,z3,z4,z5]),(0,[z47,z0,z1,z10,z3,z4,z5]),(0,[z0,z9,z1,z2,z114,z4,z5]),(0,[z0,z1,z2,z3,z161,z4,z5])],[(1,[z0,z416,z1,z2,z4,z5]),(0,[z86,z0,z68,z1,z2,z4,z5]),(0,[z0,z1,z2,z563,z3,z4,z5]),(0,[z0,z1,z564,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z565]),(0,[z0,z1,z2,z3,z4,z99,z113]),(1,[z0,z9,z2,z149,z4,z5]),(1,[z0,z68,z1,z48,z2,z4]),(0,[z457,z0,z1,z2,z3,z4,z5]),(0,[z134,z0,z1,z2,z3,z101,z5])],[(0,[z0,z1,z2,z3,z566,z4,z5]),(0,[z0,z68,z1,z2,z15,z4,z5]),(0,[z0,z80,z1,z2,z3,z4,z203]),(0,[z208,z0,z9,z1,z2,z4,z5])],[(1,[z135,z46,z2,z3,z4,z5]),(0,[z0,z211,z9,z1,z2,z4,z5]),(0,[z0,z1,z2,z567,z3,z4,z5]),(0,[z0,z37,z34,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z5,z19]),(0,[z0,z37,z1,z35,z2,z3,z4]),(0,[z0,z1,z568,z2,z3,z4,z5])],[(0,[z0,z1,z2,z569,z3,z4,z5]),(0,[z0,z1,z48,z170,z2,z3,z4]),(0,[z0,z37,z1,z2,z3,z4,z99]),(0,[z0,z1,z2,z3,z570,z4,z5]),(0,[z0,z68,z1,z48,z2,z3,z4]),(0,[z134,z0,z11,z1,z2,z3,z5]),(0,[z0,z26,z1,z2,z3,z4,z113])],[(1,[z571,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z5,z181]),(0,[z0,z1,z2,z3,z4,z5,z572])]],
   [[(0,[z82,z0,z9,z1,z2,z4,z5]),(1,[z0,z1,z2,z3,z4,z573]),(0,[z0,z1,z2,z574,z3,z4,z5]),(0,[z0,z68,z1,z2,z178,z4,z5]),(0,[z0,z395,z1,z2,z3,z105,z5]),(0,[z575,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z576,z5]),(0,[z0,z37,z1,z3,z4,z5,z227])],[(0,[z135,z0,z68,z1,z2,z4,z5]),(0,[z134,z0,z9,z1,z2,z4,z5]),(0,[z0,z68,z1,z362,z2,z4,z5]),(0,[z0,z34,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z577,z3,z4,z5])],[(0,[z0,z1,z2,z578,z3,z4,z5]),(0,[z0,z1,z2,z3,z579,z4,z5]),(0,[z82,z1,z2,z3,z4,z99,z5]),(0,[z0,z1,z2,z3,z194,z4,z5]),(0,[z0,z68,z1,z2,z4,z5,z58])],[(0,[z0,z1,z580,z2,z3,z4,z5]),(0,[z581,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z582,z2,z3,z4,z5]),(0,[z0,z378,z1,z2,z10,z4,z5]),(0,[z0,z1,z2,z3,z4,z426,z5]),(0,[z0,z1,z2,z3,z5,z239,z172]),(0,[z0,z80,z26,z1,z2,z3,z4])],[(0,[z135,z1,z46,z2,z3,z4,z5]),(0,[z0,z1,z278,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z121,z5]),(1,[z0,z9,z1,z48,z2,z4]),(0,[z0,z9,z2,z3,z149,z4,z5]),(0,[z0,z37,z9,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z5,z583]),(0,[z584,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z585,z3,z4,z5]),(1,[z84,z1,z2,z3,z4,z203]),(0,[z84,z0,z26,z1,z2,z3,z4]),(1,[z0,z270,z1,z2,z3,z5]),(0,[z0,z1,z2,z122,z10,z3,z5]),(0,[z0,z1,z2,z3,z4,z5,z57]),(0,[z0,z21,z1,z2,z3,z56,z4]),(0,[z0,z1,z2,z586,z3,z4,z5]),(0,[z0,z1,z2,z160,z3,z175,z5])],[(0,[z0,z1,z2,z3,z4,z5,z587]),(0,[z0,z1,z2,z3,z588,z4,z5]),(0,[z589,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z217,z4]),(0,[z0,z1,z2,z3,z4,z5,z590])],[(1,[z0,z1,z299,z3,z4,z5]),(0,[z591,z0,z1,z2,z3,z4,z5]),(0,[z0,z9,z1,z42,z2,z4,z5]),(0,[z0,z1,z2,z3,z4,z339,z5]),(0,[z0,z68,z1,z2,z85,z4,z5]),(0,[z0,z1,z48,z2,z114,z3,z4]),(0,[z0,z37,z1,z2,z3,z4,z183]),(0,[z0,z1,z48,z2,z3,z101,z4]),(0,[z0,z1,z2,z3,z4,z592,z5])]],
   [[(0,[z0,z1,z2,z593,z3,z4,z5]),(0,[z0,z594,z1,z2,z3,z4,z5]),(0,[z0,z595,z1,z2,z3,z4,z5]),(0,[z0,z1,z596,z2,z3,z4,z5]),(0,[z0,z1,z48,z2,z160,z3,z4]),(0,[z0,z1,z2,z178,z4,z5,z58]),(0,[z0,z1,z2,z3,z175,z4,z5])],[(0,[z0,z416,z1,z46,z2,z4,z5]),(0,[z0,z1,z2,z107,z3,z4,z5]),(0,[z0,z1,z2,z3,z597,z4,z5]),(0,[z0,z1,z2,z598,z3,z4,z5]),(0,[z0,z1,z2,z599,z3,z4,z5]),(0,[z134,z0,z37,z1,z2,z3,z4])],[(0,[z248,z0,z1,z2,z3,z4,z5]),(0,[z0,z9,z1,z2,z107,z4,z5]),(0,[z0,z1,z2,z303,z3,z115,z4]),(0,[z0,z600,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z601,z5]),(0,[z0,z1,z2,z602,z3,z4,z5]),(0,[z0,z1,z48,z2,z3,z4,z113]),(0,[z603,z0,z1,z2,z3,z4,z5])],[(0,[z1,z170,z2,z107,z3,z4,z5]),(0,[z0,z1,z604,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z605])],[(0,[z151,z0,z1,z170,z3,z4,z5]),(0,[z0,z162,z1,z2,z107,z3,z4]),(0,[z0,z1,z2,z606,z3,z4,z5]),(0,[z607,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z608,z2,z3,z4,z5]),(0,[z86,z0,z42,z2,z3,z4,z5]),(0,[z380,z0,z1,z2,z3,z4,z5]),(0,[z0,z68,z1,z2,z115,z4,z5]),(0,[z0,z1,z2,z351,z4,z5,z239]),(0,[z0,z609,z37,z1,z2,z3,z4]),(0,[z0,z1,z48,z2,z610,z3,z4])],[(0,[z611,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z59,z4,z5,z172]),(0,[z0,z1,z381,z2,z10,z3,z4]),(0,[z0,z24,z68,z1,z2,z4,z5])]],
   [[(0,[z0,z612,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z4,z353]),(0,[z0,z1,z2,z613,z3,z4,z5]),(0,[z0,z9,z1,z2,z4,z5,z188]),(0,[z0,z1,z48,z2,z3,z4,z227])],[(0,[z301,z0,z68,z1,z2,z4,z5]),(0,[z0,z68,z34,z1,z2,z4,z5]),(0,[z0,z68,z1,z35,z2,z4,z5]),(0,[z0,z614,z1,z2,z3,z4,z5]),(0,[z0,z395,z1,z2,z3,z4,z5]),(0,[z0,z37,z1,z2,z3,z4,z172])],[(0,[z135,z0,z37,z1,z2,z3,z4]),(0,[z0,z615,z1,z2,z3,z4,z5]),(1,[z0,z9,z1,z2,z4,z281]),(0,[z0,z1,z2,z616,z3,z4,z5]),(0,[z617,z0,z1,z2,z3,z4,z5]),(0,[z618,z0,z37,z1,z2,z3,z4]),(0,[z134,z0,z1,z2,z3,z4,z113])],[(0,[z0,z371,z1,z2,z107,z3,z5]),(0,[z619,z0,z1,z2,z3,z4,z5]),(0,[z0,z18,z1,z3,z4,z5,z19]),(0,[z0,z1,z2,z3,z4,z5,z620])],[(0,[z47,z86,z0,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z99,z5]),(0,[z0,z270,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z104,z3,z4,z5]),(0,[z0,z621,z1,z2,z3,z4,z5]),(0,[z0,z1,z622,z2,z3,z4,z5])],[(0,[z0,z1,z623,z2,z3,z4,z5]),(1,[z0,z1,z2,z300,z4,z5]),(0,[z0,z1,z624,z2,z3,z4,z5]),(0,[z0,z1,z2,z625,z3,z4,z5]),(0,[z0,z1,z447,z2,z3,z4,z5]),(0,[z0,z1,z48,z2,z59,z3,z4]),(0,[z1,z2,z3,z15,z4,z29,z5]),(0,[z0,z9,z1,z2,z4,z5,z203]),(0,[z0,z1,z2,z3,z4,z5,z626]),(1,[z0,z1,z35,z3,z56,z5]),(0,[z0,z627,z1,z2,z3,z4,z5])],[(0,[z379,z0,z1,z2,z3,z4,z5]),(0,[z0,z9,z1,z2,z101,z4,z5]),(0,[z0,z9,z1,z2,z161,z4,z5]),(0,[z0,z1,z48,z2,z545,z3,z4]),(0,[z628,z0,z1,z2,z3,z4,z5]),(0,[z0,z629,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z630,z4,z5])],[(0,[z135,z1,z170,z2,z3,z4,z5]),(0,[z0,z1,z2,z631,z3,z4,z5]),(0,[z0,z632,z1,z2,z3,z4,z5]),(0,[z0,z76,z1,z48,z2,z3,z4]),(0,[z0,z9,z1,z1,z2,z4,z5]),(0,[z0,z26,z1,z2,z3,z4,z5]),(0,[z0,z37,z1,z2,z3,z193,z4]),(0,[z0,z1,z633,z2,z3,z4,z5]),(0,[z634,z0,z1,z2,z3,z4,z5])]],
   [[(0,[z635,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z636,z2,z3,z4,z5]),(0,[z637,z0,z1,z2,z3,z4,z5]),(0,[z638,z0,z1,z2,z3,z4,z5])],[(0,[z215,z0,z1,z2,z59,z4,z5]),(0,[z0,z9,z1,z2,z4,z5,z19]),(0,[z0,z26,z1,z2,z3,z105,z4]),(0,[z0,z1,z639,z2,z3,z4,z5]),(0,[z557,z0,z1,z2,z3,z4,z5]),(0,[z223,z0,z1,z48,z2,z3,z4]),(0,[z0,z1,z90,z48,z2,z3,z4]),(0,[z0,z1,z2,z640,z3,z4,z5])],[(0,[z0,z463,z1,z46,z2,z3,z5]),(0,[z641,z0,z1,z2,z3,z4,z5]),(0,[z0,z642,z1,z2,z3,z4,z5]),(0,[z0,z68,z1,z2,z4,z5,z172]),(0,[z0,z1,z48,z2,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z5,z643])],[(0,[z151,z12,z1,z2,z3,z4,z5]),(0,[z0,z26,z1,z2,z3,z4,z188]),(0,[z644,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z645,z3,z4,z5]),(0,[z0,z646,z37,z1,z2,z3,z4]),(0,[z0,z37,z1,z48,z2,z3,z4]),(0,[z0,z1,z2,z610,z3,z4,z5]),(0,[z0,z1,z2,z4,z5,z172,z58]),(0,[z0,z1,z90,z2,z178,z4,z5])],[(0,[z0,z1,z2,z3,z4,z647,z5]),(0,[z151,z0,z1,z48,z2,z3,z4]),(0,[z0,z1,z2,z130,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z648]),(0,[z0,z9,z1,z2,z177,z4,z5]),(0,[z0,z1,z2,z3,z649,z4,z5]),(0,[z0,z2,z3,z4,z5,z44,z172])],[(0,[z0,z1,z2,z3,z4,z116,z19]),(0,[z0,z1,z2,z3,z4,z5,z106]),(0,[z0,z1,z2,z3,z297,z4,z5])],[(0,[z151,z135,z1,z2,z3,z4,z5]),(0,[z215,z49,z0,z1,z2,z4,z5]),(0,[z0,z9,z1,z2,z194,z4,z5]),(0,[z49,z0,z68,z1,z2,z4,z5])],[(0,[z0,z1,z650,z2,z3,z4,z5]),(0,[z0,z68,z1,z2,z149,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z227]),(0,[z0,z1,z48,z2,z3,z161,z4]),(0,[z134,z0,z1,z2,z3,z112,z5]),(0,[z0,z1,z2,z651,z3,z4,z5])]],
   [[(0,[z86,z41,z1,z2,z3,z4,z5])],[(0,[z652,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z169,z115,z4,z5]),(1,[z0,z1,z2,z70,z4,z5])],[],[(0,[z0,z1,z2,z3,z4,z5,z653]),(0,[z0,z9,z1,z2,z4,z339,z5]),(0,[z654,z0,z1,z2,z3,z4,z5]),(0,[z0,z34,z1,z2,z3,z5,z239]),(0,[z0,z1,z2,z102,z4,z5,z188]),(0,[z0,z655,z1,z2,z3,z4,z5]),(0,[z0,z1,z48,z2,z3,z415,z4]),(0,[z656,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z657,z2,z3,z4,z5]),(0,[z0,z37,z1,z2,z3,z4,z239]),(0,[z0,z1,z2,z3,z4,z658,z5]),(0,[z0,z37,z1,z2,z3,z115,z4]),(0,[z0,z1,z2,z70,z3,z4,z5]),(0,[z0,z1,z48,z2,z3,z4,z5]),(0,[z0,z1,z387,z48,z2,z3,z4])],[(0,[z33,z1,z2,z3,z4,z29,z5]),(0,[z571,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z221,z5,z203]),(0,[z0,z76,z1,z2,z3,z4,z573]),(0,[z0,z1,z50,z3,z115,z4,z5]),(0,[z0,z37,z1,z48,z3,z4,z5]),(0,[z156,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z48,z2,z3,z105,z4])],[(0,[z0,z1,z48,z2,z3,z15,z4]),(0,[z0,z9,z26,z1,z2,z4,z5]),(0,[z49,z0,z9,z1,z2,z4,z5]),(1,[z0,z11,z2,z3,z149,z5]),(0,[z0,z1,z368,z2,z3,z115,z4]),(0,[z67,z0,z37,z1,z2,z3,z4]),(0,[z0,z1,z2,z659,z3,z4,z5])]],
   [[(0,[z45,z0,z1,z2,z3,z4,z5]),(0,[z660,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z661,z3,z4,z5]),(0,[z36,z1,z2,z3,z15,z4,z5]),(0,[z0,z9,z1,z2,z616,z4,z5]),(1,[z0,z1,z2,z3,z4,z343]),(0,[z0,z1,z2,z662,z3,z4,z5]),(1,[z0,z1,z2,z160,z4,z58])],[(0,[z0,z1,z2,z663,z3,z4,z5]),(0,[z0,z1,z2,z3,z28,z4,z5]),(0,[z0,z1,z381,z2,z3,z4,z5]),(0,[z0,z9,z1,z2,z3,z4,z5]),(0,[z49,z0,z1,z2,z4,z5,z172]),(0,[z0,z1,z2,z3,z4,z5,z664])],[(0,[z0,z1,z2,z3,z4,z665,z5]),(0,[z0,z1,z2,z3,z4,z666,z5])],[(0,[z0,z1,z2,z3,z4,z667,z5]),(0,[z0,z1,z2,z668,z3,z4,z5]),(0,[z84,z0,z1,z48,z2,z3,z4]),(0,[z0,z76,z1,z2,z3,z217,z4]),(0,[z0,z669,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z87,z4,z5]),(0,[z84,z1,z2,z3,z4,z5,z203]),(0,[z0,z1,z2,z670,z3,z4,z5]),(0,[z0,z452,z1,z2,z3,z4,z5]),(0,[z0,z9,z1,z169,z2,z4,z5]),(0,[z671,z0,z1,z2,z3,z4,z5]),(1,[z0,z37,z1,z48,z3,z4])],[(0,[z151,z1,z2,z107,z3,z4,z5]),(0,[z215,z0,z1,z48,z2,z3,z4]),(0,[z0,z9,z1,z2,z50,z4,z5]),(0,[z0,z68,z1,z2,z4,z5,z239]),(0,[z25,z0,z80,z1,z2,z3,z4]),(1,[z0,z1,z2,z4,z5,z247])],[(0,[z86,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z396,z4,z5]),(0,[z0,z1,z2,z3,z4,z29,z5]),(0,[z672,z0,z1,z2,z3,z4,z5])],[(0,[z673,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z674,z5]),(0,[z0,z1,z2,z3,z4,z5,z675]),(0,[z49,z0,z37,z1,z2,z3,z4])]],
   [[(0,[z0,z1,z2,z676,z3,z4,z5]),(1,[z0,z1,z359,z2,z3,z5]),(0,[z0,z1,z2,z3,z677,z4,z5]),(0,[z0,z9,z1,z2,z4,z99,z5]),(0,[z678,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z339,z5]),(0,[z0,z679,z1,z2,z3,z4,z5]),(0,[z0,z609,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z680,z5])],[(0,[z0,z1,z2,z3,z681,z4,z5]),(0,[z0,z682,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z61,z3,z4,z5]),(0,[z0,z1,z2,z683,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z538]),(0,[z0,z1,z684,z2,z3,z4,z5]),(0,[z0,z1,z2,z50,z3,z4,z343]),(1,[z0,z1,z2,z412,z4,z5])],[(1,[z151,z1,z107,z3,z4,z5]),(0,[z33,z0,z1,z48,z2,z3,z4]),(0,[z0,z421,z1,z2,z3,z4,z5]),(0,[z25,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z685,z3,z4,z5]),(0,[z0,z1,z2,z3,z56,z4,z5])],[(0,[z0,z371,z1,z2,z3,z4,z5]),(0,[z82,z0,z1,z2,z3,z4,z203]),(0,[z0,z1,z2,z3,z686,z4,z5]),(0,[z687,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z688,z2,z3,z4,z5])],[(0,[z135,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z689]),(0,[z0,z9,z1,z170,z2,z4,z5]),(0,[z36,z0,z34,z1,z2,z3,z5]),(0,[z36,z0,z1,z35,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z5,z573]),(0,[z0,z11,z1,z2,z3,z5,z113]),(0,[z0,z690,z1,z2,z3,z4,z5]),(0,[z618,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z691]),(0,[z0,z1,z35,z2,z3,z5,z19])],[(0,[z0,z1,z2,z692,z3,z4,z5]),(1,[z0,z2,z578,z3,z4,z5]),(0,[z0,z37,z9,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z105,z4,z5]),(1,[z0,z21,z1,z2,z3,z4]),(0,[z0,z37,z472,z1,z2,z3,z4]),(1,[z0,z1,z2,z138,z5,z172]),(0,[z0,z1,z90,z2,z4,z5,z172])],[(0,[z693,z0,z1,z2,z3,z4,z5]),(0,[z0,z2,z578,z107,z3,z4,z5]),(1,[z0,z9,z34,z2,z4,z5]),(0,[z0,z9,z1,z2,z4,z5,z113]),(0,[z0,z68,z642,z1,z2,z4,z5]),(0,[z0,z1,z2,z694,z3,z4,z5]),(0,[z575,z0,z1,z48,z2,z3,z4])],[(0,[z86,z0,z46,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z177,z4]),(0,[z0,z34,z1,z48,z2,z3,z4]),(0,[z0,z1,z2,z695,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z696])]],
   [[(0,[z14,z0,z68,z1,z2,z4,z5]),(1,[z0,z1,z397,z2,z3,z4]),(0,[z0,z11,z1,z35,z2,z3,z5]),(0,[z0,z1,z2,z697,z3,z4,z5])],[(0,[z36,z0,z11,z1,z2,z3,z5]),(0,[z0,z1,z403,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z402,z5]),(1,[z134,z0,z80,z1,z2,z3])],[(0,[z82,z0,z68,z1,z2,z4,z5]),(0,[z698,z0,z1,z2,z3,z4,z5]),(0,[z0,z37,z1,z2,z3,z149,z4]),(1,[z0,z1,z2,z303,z3,z4]),(0,[z0,z1,z48,z2,z50,z3,z4]),(0,[z699,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z48,z2,z3,z263,z4]),(1,[z82,z1,z2,z3,z4,z99]),(0,[z0,z9,z1,z2,z4,z5,z227]),(0,[z0,z1,z35,z3,z56,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z247])],[(0,[z36,z0,z9,z1,z2,z4,z5]),(0,[z0,z476,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z102,z3,z4,z5]),(1,[z0,z1,z2,z3,z4,z139])],[(0,[z135,z0,z46,z2,z3,z4,z5]),(0,[z410,z0,z1,z2,z3,z4,z5]),(0,[z0,z700,z1,z2,z3,z4,z5]),(0,[z0,z646,z1,z2,z3,z4,z5]),(0,[z0,z701,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z702])],[(0,[z703,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z48,z2,z3,z4,z29]),(0,[z0,z1,z2,z3,z4,z704,z5]),(0,[z0,z1,z2,z3,z4,z5,z705]),(0,[z0,z9,z1,z2,z160,z4,z5]),(0,[z0,z37,z68,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z101,z5,z113])],[(0,[z706,z0,z1,z2,z3,z4,z5]),(0,[z571,z0,z1,z2,z3,z4,z29])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z707,z1,z2,z4,z5]),(0,[z0,z37,z1,z3,z4,z136]),(0,[z0,z708,z1,z2,z4,z5])],[(0,[z0,z1,z2,z3,z4,z709])],[(0,[z0,z9,z154,z2,z4,z5]),(0,[z0,z9,z2,z85,z177,z4]),(0,[z0,z37,z1,z2,z4,z249])],[(0,[z0,z1,z2,z3,z710,z5]),(0,[z0,z1,z2,z711,z4,z5]),(0,[z156,z1,z2,z3,z4,z203]),(0,[z0,z1,z48,z169,z115,z4]),(0,[z0,z37,z1,z2,z712,z4])],[(0,[z151,z1,z48,z107,z3,z4]),(0,[z0,z9,z1,z2,z4,z60]),(0,[z0,z1,z2,z3,z175,z5])],[(0,[z0,z1,z2,z3,z713,z5]),(0,[z0,z34,z2,z351,z5,z239]),(0,[z0,z1,z2,z178,z195,z5])],[(0,[z0,z416,z1,z282,z2,z4])],[(0,[z86,z2,z438,z3,z4,z5]),(0,[z0,z9,z1,z2,z714,z5])],[(0,[z0,z1,z715,z2,z3,z4]),(0,[z0,z37,z716,z1,z2,z4])],[(0,[z135,z45,z46,z2,z3,z4]),(0,[z0,z1,z2,z717,z4,z5]),(0,[z0,z1,z48,z2,z43,z4]),(0,[z0,z37,z1,z2,z3,z402]),(0,[z0,z1,z2,z347,z4,z58])],[(0,[z0,z180,z80,z1,z2,z3]),(0,[z0,z9,z1,z2,z122,z5]),(0,[z0,z1,z2,z160,z192,z4]),(0,[z0,z1,z2,z3,z555,z113]),(0,[z0,z80,z1,z2,z651,z3])],[(0,[z234,z37,z1,z2,z3,z4]),(0,[z0,z9,z1,z2,z718,z4])],[(0,[z0,z1,z2,z194,z339,z5]),(0,[z0,z1,z169,z719,z4,z5]),(0,[z0,z1,z182,z2,z415,z4])],[(0,[z0,z720,z1,z2,z4,z5]),(0,[z0,z68,z476,z1,z2,z4]),(0,[z0,z37,z1,z2,z721,z4])],[(0,[z0,z9,z1,z145,z2,z4]),(0,[z0,z11,z2,z3,z149,z5]),(0,[z0,z722,z1,z2,z3,z4]),(0,[z0,z723,z1,z2,z4,z5]),(0,[z0,z37,z1,z2,z3,z724])],[(0,[z0,z1,z2,z3,z112,z411]),(0,[z0,z9,z1,z2,z4,z725]),(0,[z0,z9,z1,z2,z4,z726]),(0,[z0,z1,z2,z3,z4,z343])]],
   [[(0,[z0,z37,z1,z2,z87,z4]),(0,[z0,z1,z2,z3,z727,z5]),(0,[z0,z37,z9,z1,z2,z194]),(0,[z0,z68,z2,z114,z4,z5]),(0,[z0,z68,z2,z502,z4,z5]),(0,[z728,z0,z1,z2,z3,z4]),(0,[z0,z37,z1,z32,z3,z4])],[(1,[z0,z1,z3,z5,z729])],[(0,[z0,z68,z51,z2,z4,z5]),(0,[z0,z68,z2,z507,z4,z5]),(0,[z0,z218,z2,z3,z149,z5]),(0,[z730,z1,z48,z2,z3,z4])],[(0,[z0,z1,z731,z2,z3,z4]),(0,[z0,z1,z2,z732,z3,z5]),(0,[z0,z1,z2,z3,z389,z58])],[(0,[z0,z1,z2,z112,z426,z5])],[(0,[z0,z395,z1,z2,z144,z5])],[(0,[z0,z196,z260,z1,z2,z5]),(0,[z215,z1,z48,z2,z59,z4]),(0,[z0,z1,z733,z2,z3,z4]),(0,[z0,z1,z2,z4,z5,z734]),(0,[z0,z9,z1,z735,z2,z4]),(0,[z0,z123,z1,z2,z4,z538])],[(0,[z1,z2,z3,z4,z99,z736]),(0,[z0,z9,z34,z2,z194,z5]),(0,[z0,z1,z2,z3,z339,z5]),(0,[z0,z737,z68,z1,z2,z5]),(0,[z0,z34,z688,z2,z3,z5]),(0,[z0,z37,z11,z2,z3,z149]),(0,[z0,z1,z2,z470,z112,z5]),(0,[z0,z1,z2,z3,z101,z113])],[(0,[z0,z1,z2,z3,z738,z5]),(0,[z0,z1,z2,z3,z317,z69]),(0,[z0,z1,z2,z178,z194,z5]),(0,[z0,z1,z2,z144,z177,z4]),(0,[z0,z1,z2,z412,z4,z5])],[(0,[z333,z0,z1,z2,z3,z101]),(0,[z0,z1,z2,z61,z4,z5]),(0,[z0,z1,z2,z4,z5,z249]),(0,[z0,z37,z1,z2,z307,z4])],[(0,[z135,z46,z48,z2,z3,z4]),(0,[z739,z9,z1,z2,z4,z5]),(0,[z0,z9,z2,z149,z177,z4]),(0,[z0,z1,z2,z144,z402,z5]),(1,[z0,z1,z2,z139,z172])],[(0,[z740,z0,z1,z2,z3,z4]),(0,[z82,z0,z1,z2,z4,z247]),(0,[z0,z1,z2,z741,z4,z5]),(0,[z0,z9,z51,z2,z4,z5]),(0,[z0,z9,z2,z283,z4,z5])],[(0,[z0,z2,z578,z3,z4,z5]),(0,[z0,z9,z476,z2,z149,z4]),(0,[z0,z9,z1,z2,z267,z5]),(0,[z0,z515,z2,z3,z105,z4])],[(0,[z0,z742,z1,z48,z2,z3])],[(0,[z0,z62,z1,z2,z4,z281]),(0,[z0,z1,z743,z2,z3,z4]),(0,[z0,z1,z2,z5,z113,z247])],[(0,[z0,z1,z2,z3,z4,z744]),(0,[z0,z1,z2,z3,z4,z745]),(0,[z0,z1,z397,z2,z3,z4]),(0,[z0,z1,z2,z122,z61,z5]),(0,[z0,z37,z1,z2,z178,z112])]],
   [[(0,[z0,z1,z2,z746,z3,z5]),(0,[z0,z34,z2,z3,z5,z239])],[(0,[z0,z1,z2,z747,z3,z5]),(0,[z0,z1,z2,z3,z748,z4])],[(0,[z0,z1,z2,z749,z4,z5]),(0,[z0,z750,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z751]),(0,[z571,z0,z9,z1,z2,z4]),(0,[z0,z274,z68,z2,z4,z5]),(0,[z0,z752,z2,z3,z4,z5]),(0,[z134,z0,z1,z2,z3,z106])],[(0,[z0,z1,z2,z753,z3,z5]),(0,[z0,z1,z2,z3,z4,z281]),(0,[z0,z754,z1,z2,z3,z4]),(0,[z0,z37,z51,z2,z3,z4]),(0,[z0,z1,z3,z4,z5,z755]),(0,[z0,z137,z403,z2,z3,z4])],[(0,[z0,z1,z2,z756,z4,z5]),(0,[z0,z1,z2,z3,z4,z757])],[(0,[z0,z1,z2,z3,z4,z13])],[(0,[z235,z1,z2,z104,z3,z5]),(0,[z0,z9,z24,z2,z194,z5]),(0,[z0,z1,z2,z3,z161,z402])],[(0,[z135,z248,z2,z3,z4,z5]),(0,[z0,z1,z758,z3,z4,z5]),(0,[z36,z68,z1,z2,z15,z5]),(0,[z0,z759,z1,z2,z4,z5]),(0,[z0,z37,z1,z290,z3,z4])],[(0,[z0,z760,z1,z2,z4,z5]),(0,[z0,z9,z2,z545,z4,z5]),(0,[z0,z1,z2,z160,z389,z58])],[(0,[z0,z761,z2,z3,z4,z5]),(0,[z0,z51,z2,z263,z4,z5]),(0,[z0,z1,z2,z762,z221,z5]),(0,[z0,z1,z2,z763,z4,z5]),(1,[z0,z1,z2,z764,z5])],[(0,[z27,z0,z1,z2,z4,z5]),(0,[z0,z1,z765,z2,z3,z4]),(0,[z0,z1,z2,z3,z31,z5])],[(0,[z0,z1,z2,z3,z177,z339]),(0,[z0,z766,z1,z2,z3,z4]),(0,[z0,z1,z2,z178,z132,z5])],[(0,[z0,z1,z767,z2,z3,z4]),(0,[z0,z768,z1,z2,z4,z5]),(0,[z0,z1,z769,z2,z3,z4]),(0,[z0,z1,z48,z2,z3,z194]),(0,[z0,z37,z770,z1,z2,z3]),(0,[z0,z37,z1,z376,z3,z4]),(0,[z0,z771,z2,z3,z4,z5])],[(0,[z0,z1,z2,z772,z4,z5]),(0,[z0,z1,z447,z2,z341,z4]),(0,[z36,z0,z9,z34,z2,z5]),(0,[z49,z0,z1,z50,z4,z5])],[(0,[z0,z162,z2,z578,z3,z4]),(0,[z0,z1,z2,z3,z101,z411]),(0,[z0,z1,z2,z3,z764,z5])],[(0,[z0,z1,z2,z3,z5,z773]),(0,[z0,z1,z48,z2,z774,z4])]],
   [[(0,[z0,z1,z2,z3,z4,z775]),(0,[z215,z1,z2,z776,z4,z5]),(0,[z36,z9,z1,z2,z15,z5]),(0,[z0,z1,z2,z3,z777,z4])],[(0,[z778,z1,z2,z3,z4,z5])],[(0,[z33,z1,z2,z3,z29,z121]),(0,[z779,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z780,z4])],[(0,[z0,z1,z2,z3,z4,z781]),(0,[z0,z37,z1,z2,z3,z782])],[(0,[z215,z1,z2,z59,z5,z69]),(0,[z0,z1,z35,z2,z373,z5]),(0,[z25,z0,z204,z2,z3,z4]),(0,[z0,z1,z2,z3,z402,z58])],[(0,[z45,z0,z1,z299,z3,z4]),(0,[z0,z11,z2,z3,z783,z5])],[(0,[z0,z784,z1,z2,z4,z5]),(0,[z233,z1,z2,z3,z4,z99]),(0,[z0,z68,z34,z2,z5,z239]),(0,[z0,z37,z1,z2,z785,z4])],[(0,[z0,z1,z2,z661,z5,z172]),(0,[z0,z1,z2,z4,z281,z172]),(0,[z0,z786,z1,z2,z3,z4]),(0,[z0,z1,z48,z2,z3,z787])],[(0,[z0,z1,z48,z2,z3,z69]),(0,[z36,z1,z2,z3,z788,z5]),(0,[z84,z0,z1,z2,z4,z247]),(0,[z0,z1,z2,z160,z4,z281])],[(0,[z0,z1,z2,z59,z339,z5]),(0,[z0,z1,z2,z3,z789,z4]),(0,[z0,z37,z1,z184,z3,z4])],[(0,[z0,z270,z68,z1,z2,z5]),(0,[z0,z790,z1,z2,z3,z4]),(0,[z0,z9,z2,z4,z5,z181]),(0,[z0,z1,z2,z721,z4,z5])],[(0,[z0,z791,z1,z2,z4,z5]),(0,[z0,z1,z90,z2,z339,z5]),(0,[z0,z1,z2,z792,z4,z5]),(0,[z0,z26,z1,z2,z3,z402])],[(0,[z0,z9,z1,z2,z441,z4]),(0,[z0,z1,z2,z793,z4,z5]),(0,[z0,z794,z1,z2,z4,z5])],[(0,[z47,z547,z0,z3,z4,z5]),(0,[z1,z2,z3,z795,z4,z5]),(0,[z0,z1,z2,z3,z4,z796]),(0,[z0,z1,z2,z3,z5,z729])],[(0,[z0,z1,z3,z4,z5,z797]),(1,[z1,z2,z776,z4,z5]),(0,[z0,z1,z2,z3,z4,z121]),(0,[z82,z1,z504,z2,z3,z4]),(0,[z0,z9,z1,z48,z2,z194]),(0,[z49,z0,z1,z2,z339,z5]),(0,[z0,z68,z48,z2,z114,z4]),(0,[z0,z1,z48,z2,z351,z4]),(0,[z0,z1,z2,z798,z4,z5]),(0,[z0,z1,z2,z3,z4,z799]),(0,[z0,z1,z2,z800,z4,z5])],[(0,[z0,z260,z1,z48,z2,z4]),(0,[z0,z1,z2,z801,z4,z5]),(0,[z0,z2,z3,z4,z5,z802]),(0,[z0,z18,z9,z34,z2,z5]),(0,[z0,z1,z48,z659,z3,z4])]],
   [[(0,[z0,z1,z2,z803,z4,z5]),(0,[z25,z0,z9,z2,z105,z4]),(0,[z0,z37,z1,z3,z4,z524]),(0,[z0,z1,z622,z2,z5,z172])],[(0,[z0,z68,z1,z2,z473,z4])],[(0,[z248,z86,z0,z3,z4,z5]),(0,[z0,z804,z1,z2,z4,z5]),(0,[z84,z1,z2,z3,z630,z4]),(0,[z0,z9,z395,z1,z2,z5]),(0,[z0,z37,z805,z2,z3,z4])],[(0,[z134,z0,z1,z2,z3,z458])],[(0,[z0,z68,z1,z2,z122,z5])],[(1,[z806,z2,z3,z4,z5]),(0,[z0,z1,z2,z300,z807,z5]),(0,[z0,z808,z2,z3,z4,z5]),(0,[z0,z809,z1,z2,z3,z4])],[(0,[z0,z1,z2,z810,z4,z5]),(0,[z0,z76,z48,z42,z3,z4]),(0,[z0,z2,z3,z811,z4,z188])],[(0,[z0,z1,z2,z812,z3,z4]),(0,[z0,z1,z813,z2,z3,z4])],[(0,[z234,z235,z1,z2,z3,z5]),(0,[z0,z68,z1,z145,z2,z4]),(0,[z0,z11,z2,z3,z39,z5]),(0,[z0,z37,z814,z2,z3,z4])],[(1,[z151,z142,z3,z4,z5])],[(0,[z0,z256,z1,z2,z339,z5]),(0,[z0,z9,z1,z2,z473,z4]),(0,[z0,z1,z2,z815,z3,z4]),(0,[z0,z1,z2,z3,z816,z5])],[(0,[z0,z37,z1,z2,z3,z339]),(0,[z0,z1,z2,z3,z817,z5]),(0,[z0,z1,z2,z102,z4,z58]),(0,[z0,z1,z2,z818,z4,z5])],[(0,[z0,z9,z1,z2,z317,z4])],[(0,[z0,z1,z2,z3,z819,z5]),(0,[z0,z1,z2,z3,z820,z5]),(0,[z0,z1,z2,z373,z4,z411]),(0,[z821,z0,z1,z2,z3,z4]),(0,[z0,z1,z822,z2,z3,z4])],[(0,[z0,z1,z2,z823,z4,z5]),(0,[z0,z1,z2,z3,z824,z5]),(0,[z0,z825,z1,z2,z3,z5]),(0,[z0,z34,z636,z2,z3,z5])],[(0,[z151,z578,z107,z3,z4,z5]),(0,[z0,z68,z2,z578,z4,z5]),(0,[z0,z2,z3,z4,z826,z5]),(0,[z0,z1,z2,z373,z4,z5]),(0,[z0,z1,z2,z3,z783,z5]),(0,[z0,z18,z1,z3,z5,z19])]],
   [[(0,[z0,z1,z2,z3,z4,z827]),(0,[z0,z37,z235,z1,z2,z3]),(0,[z0,z1,z2,z828,z4,z5]),(0,[z0,z1,z368,z2,z3,z4])],[(1,[z0,z829,z3,z4,z5])],[(0,[z0,z9,z1,z447,z2,z4]),(0,[z0,z37,z1,z2,z3,z396]),(0,[z0,z1,z2,z3,z830,z4])],[(0,[z0,z1,z2,z178,z396,z5]),(0,[z0,z1,z2,z161,z4,z281]),(0,[z25,z0,z2,z3,z105,z4])],[(0,[z0,z1,z831,z3,z4,z5]),(0,[z0,z416,z1,z48,z2,z4]),(0,[z0,z1,z2,z3,z832,z4])],[(0,[z0,z9,z690,z2,z4,z5]),(0,[z0,z9,z34,z2,z177,z4])],[(0,[z0,z1,z3,z4,z833,z5]),(0,[z0,z37,z1,z286,z3,z4]),(0,[z0,z68,z1,z2,z267,z5]),(0,[z0,z291,z1,z2,z3,z113])],[],[(0,[z0,z9,z2,z578,z4,z5]),(0,[z0,z834,z1,z2,z3,z4]),(0,[z0,z835,z1,z2,z4,z5]),(0,[z0,z37,z1,z2,z3,z836])],[(0,[z0,z1,z2,z4,z5,z837]),(0,[z0,z378,z1,z381,z2,z4]),(0,[z0,z1,z838,z2,z3,z4]),(0,[z0,z1,z48,z2,z144,z4])],[(0,[z0,z162,z68,z1,z2,z4]),(0,[z0,z1,z2,z839,z3,z4])],[(0,[z0,z1,z2,z3,z396,z317]),(0,[z0,z1,z2,z3,z840,z4]),(0,[z0,z9,z627,z2,z4,z5]),(0,[z0,z26,z2,z307,z4,z188]),(0,[z0,z1,z48,z2,z138,z172])],[(0,[z0,z162,z1,z2,z341,z4])],[(0,[z0,z841,z1,z2,z3,z4]),(0,[z84,z171,z1,z2,z3,z4]),(0,[z0,z1,z2,z842,z4,z5])],[(0,[z1,z806,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z411]),(0,[z0,z18,z9,z1,z5,z19]),(0,[z0,z51,z2,z3,z4,z5]),(0,[z0,z742,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z843,z5]),(0,[z0,z9,z1,z2,z844,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z5]),(0,[z0,z37,z2,z578,z3,z4]),(0,[z0,z48,z2,z578,z3,z4]),(0,[z0,z1,z447,z359,z2,z3]),(0,[z0,z1,z845,z2,z3,z4]),(0,[z0,z1,z2,z3,z194,z281])],[(0,[z0,z9,z34,z2,z5,z113])],[(0,[z0,z1,z2,z3,z139,z172])],[(0,[z0,z1,z2,z3,z4,z846]),(0,[z0,z1,z2,z3,z847,z4]),(0,[z0,z26,z2,z3,z811,z4])],[(0,[z848,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z849,z5]),(0,[z0,z37,z1,z2,z3,z31]),(0,[z0,z1,z35,z2,z5,z417]),(0,[z134,z0,z850,z1,z2,z3])],[(0,[z215,z1,z2,z59,z4,z5]),(0,[z0,z37,z1,z2,z61,z4]),(0,[z0,z9,z1,z2,z4,z851]),(0,[z0,z37,z701,z1,z3,z4]),(0,[z0,z1,z2,z3,z4,z852])],[(0,[z0,z1,z2,z3,z4,z853]),(0,[z0,z1,z2,z4,z5,z854]),(0,[z0,z1,z2,z3,z4,z855]),(0,[z0,z1,z2,z3,z4,z856]),(0,[z301,z1,z2,z263,z4,z5]),(0,[z0,z1,z2,z857,z4,z5])],[(0,[z0,z1,z2,z858,z4,z5]),(0,[z0,z2,z578,z859,z4,z5]),(0,[z0,z1,z359,z2,z341,z5]),(0,[z0,z1,z48,z2,z102,z4]),(0,[z0,z1,z2,z3,z4,z860])],[(0,[z0,z37,z196,z1,z2,z3]),(0,[z142,z0,z68,z2,z4,z5]),(0,[z0,z9,z2,z232,z4,z5]),(0,[z0,z1,z2,z101,z113,z247])],[(0,[z0,z861,z1,z2,z3,z4]),(0,[z0,z1,z2,z862,z4,z5]),(0,[z0,z770,z1,z2,z3,z5])],[(0,[z0,z21,z68,z1,z2,z4]),(0,[z0,z1,z2,z863,z4,z5]),(0,[z0,z1,z2,z864,z4,z5])],[(0,[z0,z1,z2,z865,z4,z5]),(0,[z0,z9,z137,z2,z4,z5])],[(0,[z151,z1,z341,z107,z4,z5]),(0,[z0,z1,z2,z866,z4,z5]),(0,[z0,z1,z2,z3,z69,z60]),(0,[z0,z235,z1,z381,z2,z3]),(0,[z0,z1,z2,z3,z4,z116])],[(0,[z0,z9,z1,z2,z339,z281]),(0,[z0,z867,z1,z2,z3,z4])],[(0,[z0,z868,z1,z2,z3,z4])],[(0,[z0,z1,z381,z2,z122,z3]),(0,[z0,z18,z1,z3,z116,z19]),(0,[z0,z1,z48,z2,z869,z3]),(0,[z0,z870,z1,z2,z4,z5])]],
   [[(0,[z33,z0,z1,z2,z3,z28]),(0,[z0,z9,z313,z2,z4,z5])],[(0,[z0,z1,z2,z871,z3,z4]),(0,[z134,z0,z80,z68,z1,z2])],[(0,[z0,z1,z2,z3,z5,z69]),(0,[z0,z68,z2,z464,z4,z5]),(0,[z82,z9,z1,z2,z4,z99]),(0,[z0,z378,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z872,z5])],[(0,[z0,z873,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z276,z113])],[(0,[z0,z874,z1,z2,z4,z5]),(0,[z0,z9,z26,z2,z4,z188]),(0,[z0,z37,z68,z1,z286,z4]),(0,[z0,z26,z2,z3,z4,z188])],[(0,[z0,z1,z2,z3,z4,z57])],[(0,[z0,z1,z2,z875,z3,z5]),(0,[z0,z9,z386,z2,z4,z5]),(0,[z47,z0,z48,z10,z3,z4]),(0,[z0,z1,z2,z876,z4,z5]),(0,[z0,z68,z1,z2,z441,z4]),(0,[z877,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z341,z4,z5]),(0,[z0,z34,z1,z2,z3,z64]),(0,[z0,z37,z1,z3,z4,z227])],[(0,[z0,z1,z2,z187,z4,z5]),(0,[z0,z9,z68,z2,z339,z5]),(0,[z0,z2,z878,z85,z4,z5]),(0,[z0,z1,z2,z3,z879,z4]),(0,[z0,z1,z880,z2,z3,z4])],[(0,[z0,z1,z2,z881,z4,z5]),(0,[z1,z2,z3,z788,z4,z5]),(0,[z47,z0,z397,z10,z3,z4]),(0,[z0,z137,z2,z3,z4,z188])],[(0,[z0,z9,z1,z2,z882,z5]),(0,[z0,z1,z368,z169,z115,z4]),(0,[z0,z1,z2,z3,z4,z883])],[(0,[z248,z0,z416,z1,z4,z5]),(0,[z0,z1,z2,z3,z4,z884]),(0,[z0,z1,z2,z187,z847,z4]),(0,[z0,z1,z2,z339,z5,z58]),(0,[z0,z1,z2,z885,z4,z5]),(0,[z0,z1,z2,z886,z4,z5])],[(0,[z0,z9,z1,z2,z194,z177]),(0,[z0,z68,z395,z1,z2,z5]),(0,[z0,z1,z887,z2,z3,z4]),(0,[z0,z37,z1,z2,z888,z4])],[(0,[z0,z37,z416,z1,z2,z4]),(0,[z0,z2,z3,z4,z5,z889]),(0,[z0,z1,z2,z138,z473,z172])],[(0,[z68,z1,z2,z104,z4,z5]),(0,[z0,z1,z169,z616,z4,z5]),(0,[z0,z37,z1,z2,z4,z181])],[(0,[z0,z37,z1,z2,z300,z4]),(0,[z0,z378,z1,z397,z2,z4]),(0,[z0,z9,z1,z2,z890,z5]),(0,[z0,z9,z1,z2,z4,z64]),(0,[z0,z9,z2,z39,z4,z5])]],
   [[(0,[z0,z1,z2,z891,z4,z5]),(0,[z27,z0,z37,z1,z2,z4]),(0,[z0,z51,z2,z59,z4,z5]),(0,[z36,z1,z48,z2,z3,z15]),(0,[z0,z2,z3,z149,z5,z109]),(0,[z0,z51,z2,z3,z5,z239]),(0,[z0,z1,z2,z4,z5,z892])],[(0,[z1,z2,z3,z4,z736,z5]),(0,[z0,z1,z2,z138,z339,z5])],[(0,[z0,z1,z2,z3,z101,z8]),(0,[z0,z51,z90,z2,z4,z5])],[(0,[z0,z893,z1,z2,z3,z5]),(0,[z0,z1,z48,z289,z3,z4]),(0,[z0,z1,z894,z2,z3,z4]),(0,[z0,z895,z1,z2,z3,z4]),(0,[z0,z37,z1,z2,z3,z896]),(0,[z0,z1,z90,z2,z415,z4])],[(0,[z0,z1,z2,z3,z897,z5]),(0,[z0,z1,z2,z898,z4,z5]),(0,[z0,z1,z2,z899,z4,z5]),(0,[z0,z850,z1,z2,z3,z4])],[(0,[z0,z68,z309,z2,z4,z5]),(0,[z0,z1,z48,z2,z900,z4])],[(0,[z0,z1,z2,z901,z4,z5]),(0,[z0,z68,z1,z2,z317,z4]),(0,[z33,z1,z2,z373,z29,z5]),(0,[z0,z1,z2,z902,z4,z5]),(0,[z0,z37,z9,z1,z4,z227]),(0,[z0,z737,z1,z2,z3,z5])],[(0,[z0,z1,z903,z3,z4,z5]),(0,[z0,z37,z1,z2,z373,z4]),(0,[z0,z37,z9,z1,z2,z339]),(0,[z0,z1,z2,z246,z161,z4])],[(0,[z0,z1,z2,z300,z5,z773]),(0,[z0,z1,z2,z351,z4,z5]),(0,[z49,z0,z37,z1,z50,z4])],[],[(0,[z248,z0,z68,z1,z4,z5]),(0,[z0,z1,z2,z221,z5,z904]),(0,[z0,z1,z2,z307,z4,z5])],[(0,[z0,z1,z2,z905,z4,z5]),(0,[z0,z9,z2,z112,z149,z5]),(0,[z0,z1,z2,z906,z4,z5]),(0,[z0,z37,z1,z2,z3,z907]),(0,[z908,z0,z1,z2,z3,z5])],[(0,[z151,z27,z1,z107,z4,z5]),(0,[z0,z68,z1,z447,z2,z4]),(0,[z0,z1,z2,z909,z3,z4]),(0,[z0,z910,z1,z2,z3,z5]),(0,[z0,z37,z68,z1,z2,z4]),(0,[z0,z1,z169,z2,z267,z5])],[(0,[z911,z1,z2,z3,z4,z5])],[(0,[z135,z559,z2,z3,z4,z5]),(0,[z0,z37,z1,z2,z341,z4])],[(0,[z0,z9,z34,z48,z2,z4]),(0,[z0,z9,z2,z640,z4,z5]),(0,[z0,z1,z2,z163,z4,z58]),(0,[z0,z11,z2,z149,z5,z181]),(0,[z0,z1,z2,z3,z4,z912])]],
   [[(0,[z151,z142,z2,z3,z4,z5]),(0,[z0,z1,z2,z776,z4,z5]),(0,[z0,z68,z285,z2,z4,z5]),(0,[z0,z1,z2,z3,z913,z5])],[(0,[z0,z37,z1,z585,z3,z4]),(0,[z1,z397,z2,z104,z3,z4]),(0,[z0,z1,z381,z2,z3,z4]),(0,[z0,z1,z2,z3,z914,z5])],[(0,[z0,z915,z1,z2,z3,z4]),(0,[z0,z235,z1,z397,z2,z3]),(0,[z0,z916,z2,z3,z4,z5])],[(0,[z0,z9,z2,z434,z4,z5]),(0,[z0,z37,z2,z3,z4,z44]),(0,[z0,z48,z2,z3,z4,z44])],[(0,[z0,z37,z34,z2,z3,z239]),(0,[z0,z1,z2,z3,z327,z113]),(0,[z156,z1,z278,z2,z3,z4])],[(0,[z0,z1,z2,z917,z4,z5]),(0,[z33,z1,z2,z3,z29,z411]),(0,[z0,z1,z2,z4,z5,z181]),(0,[z0,z1,z2,z3,z4,z918]),(0,[z0,z1,z919,z2,z3,z4])],[(0,[z0,z1,z2,z3,z920,z4]),(0,[z0,z80,z1,z2,z3,z565]),(0,[z25,z0,z395,z2,z3,z105]),(0,[z258,z0,z1,z2,z3,z193])],[(0,[z0,z806,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z921]),(0,[z33,z1,z2,z3,z29,z5]),(0,[z0,z1,z2,z512,z161,z4]),(0,[z922,z0,z1,z2,z4,z5]),(0,[z0,z9,z1,z2,z175,z5])],[(0,[z0,z1,z2,z3,z923,z5]),(0,[z0,z9,z1,z2,z713,z5]),(0,[z0,z1,z2,z144,z161,z4]),(0,[z0,z1,z2,z138,z764,z5])],[(0,[z0,z1,z3,z4,z755,z227])],[(0,[z45,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z924,z4]),(0,[z0,z1,z447,z2,z3,z4]),(0,[z215,z1,z2,z59,z396,z5]),(0,[z0,z9,z338,z2,z4,z5]),(0,[z557,z1,z2,z3,z4,z99])],[(0,[z0,z1,z2,z925,z4,z5]),(0,[z36,z0,z51,z2,z3,z5])],[(0,[z27,z0,z1,z48,z2,z4]),(0,[z0,z1,z2,z3,z926,z4])],[(0,[z0,z1,z927,z2,z3,z4]),(0,[z0,z1,z2,z176,z4,z58]),(0,[z0,z1,z2,z4,z928,z5]),(0,[z0,z1,z48,z2,z4,z249]),(0,[z0,z850,z1,z2,z3,z101])],[(0,[z0,z1,z2,z3,z929,z5]),(0,[z0,z37,z1,z3,z4,z666]),(0,[z0,z1,z2,z178,z4,z139])],[(0,[z142,z0,z48,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z930]),(0,[z0,z1,z2,z931,z4,z5]),(0,[z0,z1,z2,z774,z4,z5])]],
   [[(0,[z0,z932,z1,z2,z4,z5]),(0,[z0,z1,z2,z645,z5,z172])],[(0,[z45,z248,z0,z1,z3,z4]),(0,[z0,z1,z2,z3,z5,z933]),(0,[z0,z934,z1,z2,z4,z5]),(0,[z0,z68,z1,z2,z339,z5])],[(0,[z0,z935,z1,z2,z3,z4]),(0,[z36,z0,z1,z2,z5,z247]),(0,[z378,z1,z2,z104,z4,z5]),(0,[z0,z235,z1,z2,z61,z5]),(0,[z0,z9,z1,z2,z4,z343]),(0,[z0,z68,z936,z1,z2,z5]),(0,[z0,z1,z2,z937,z4,z5])],[(0,[z135,z548,z2,z3,z4,z5]),(0,[z151,z548,z1,z3,z4,z5]),(0,[z27,z0,z1,z359,z2,z5]),(0,[z0,z9,z2,z206,z4,z5]),(0,[z0,z1,z938,z3,z4,z5]),(0,[z0,z21,z1,z2,z70,z4])],[(0,[z1,z2,z122,z104,z3,z5]),(0,[z0,z1,z48,z2,z3,z402]),(0,[z49,z0,z1,z48,z50,z4])],[(0,[z939,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z940]),(0,[z82,z1,z2,z3,z4,z736]),(0,[z0,z1,z2,z3,z941,z4]),(0,[z0,z1,z35,z56,z5,z417])],[(0,[z942,z0,z1,z2,z4,z5]),(0,[z234,z1,z48,z2,z3,z4]),(0,[z0,z9,z48,z2,z85,z4]),(0,[z0,z943,z1,z3,z4,z5]),(0,[z0,z51,z35,z2,z3,z5]),(0,[z0,z1,z2,z3,z944,z5])],[(0,[z0,z945,z1,z2,z4,z5]),(0,[z27,z0,z371,z1,z2,z5]),(0,[z0,z1,z2,z946,z4,z5]),(0,[z0,z1,z2,z194,z5,z172])],[(0,[z0,z1,z947,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z948])],[(0,[z0,z1,z2,z178,z4,z60]),(0,[z0,z1,z949,z2,z3,z4]),(0,[z84,z1,z2,z3,z4,z203]),(0,[z234,z1,z397,z2,z3,z4]),(0,[z0,z37,z9,z1,z48,z4])],[(0,[z0,z9,z1,z2,z339,z5]),(0,[z0,z868,z9,z1,z2,z4]),(0,[z0,z9,z1,z2,z101,z113]),(0,[z0,z1,z2,z177,z4,z58])],[(0,[z0,z1,z299,z3,z4,z5]),(0,[z0,z1,z48,z2,z87,z4]),(0,[z0,z270,z1,z48,z2,z3]),(0,[z0,z9,z1,z950,z4,z5]),(0,[z0,z9,z1,z2,z738,z5]),(0,[z1,z2,z3,z4,z951,z5])],[(0,[z939,z248,z0,z1,z3,z4]),(0,[z82,z68,z1,z2,z4,z99]),(0,[z0,z1,z2,z952,z4,z5])],[(0,[z1,z2,z3,z15,z788,z5]),(0,[z82,z1,z2,z3,z4,z643]),(0,[z0,z18,z51,z2,z3,z5]),(0,[z0,z1,z3,z4,z953,z5])],[(0,[z0,z1,z299,z3,z4,z846]),(0,[z0,z68,z26,z2,z4,z188]),(0,[z954,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z955,z5])]],
   [[(0,[z0,z1,z2,z956,z4,z5]),(0,[z0,z371,z2,z578,z3,z5]),(0,[z957,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z958]),(0,[z0,z37,z1,z562,z3,z4]),(0,[z0,z1,z2,z3,z4,z959]),(0,[z0,z960,z1,z2,z3,z4]),(0,[z0,z961,z1,z2,z4,z5])],[(0,[z0,z1,z2,z3,z4,z962]),(0,[z0,z963,z1,z2,z3,z5]),(0,[z0,z9,z76,z42,z4,z5]),(0,[z0,z211,z1,z2,z4,z281]),(0,[z0,z11,z48,z2,z3,z149]),(0,[z0,z37,z1,z2,z148,z4]),(0,[z0,z26,z352,z2,z3,z4])],[(0,[z0,z68,z463,z1,z2,z5]),(0,[z964,z0,z68,z1,z2,z4]),(0,[z965,z0,z1,z2,z3,z4])],[(0,[z966,z0,z1,z2,z4,z5]),(0,[z0,z9,z1,z2,z748,z4]),(0,[z0,z68,z1,z2,z31,z5]),(0,[z0,z1,z48,z2,z307,z4])],[(0,[z0,z80,z1,z2,z3,z221]),(0,[z0,z1,z2,z148,z4,z64])],[(0,[z0,z1,z2,z3,z4,z967]),(0,[z14,z265,z1,z2,z4,z5]),(0,[z82,z0,z1,z2,z3,z221]),(0,[z47,z0,z235,z10,z3,z5]),(0,[z0,z9,z1,z2,z4,z281])],[(0,[z0,z968,z2,z3,z4,z5]),(0,[z0,z1,z2,z102,z4,z281]),(0,[z0,z1,z969,z2,z3,z4])],[(0,[z0,z9,z1,z2,z4,z13]),(0,[z47,z0,z378,z10,z4,z5])],[(0,[z86,z41,z2,z3,z4,z5]),(0,[z0,z68,z1,z2,z4,z64]),(0,[z0,z1,z2,z4,z5,z970])],[(0,[z0,z971,z1,z2,z4,z5]),(0,[z0,z37,z1,z2,z130,z4]),(0,[z0,z37,z1,z2,z4,z247]),(0,[z0,z1,z48,z2,z178,z112])],[(0,[z0,z972,z1,z2,z3,z4])],[(0,[z0,z9,z463,z1,z2,z5]),(0,[z0,z973,z1,z2,z3,z4]),(0,[z0,z476,z1,z2,z4,z181]),(0,[z0,z1,z2,z3,z389,z5]),(0,[z0,z1,z90,z2,z4,z483])],[(0,[z0,z378,z235,z1,z2,z5]),(0,[z0,z9,z1,z2,z31,z5])],[(0,[z0,z9,z1,z2,z177,z339])],[(0,[z33,z0,z9,z34,z2,z5]),(0,[z0,z11,z1,z2,z3,z64])]],
   [[(0,[z0,z974,z1,z3,z4,z5]),(0,[z0,z1,z2,z3,z975,z5]),(0,[z0,z976,z2,z3,z4,z5]),(1,[z0,z2,z878,z4,z5])],[(0,[z0,z1,z2,z347,z5,z172])],[(0,[z0,z1,z2,z87,z4,z5]),(0,[z248,z0,z463,z1,z3,z5]),(0,[z0,z1,z2,z5,z139,z172])],[],[(0,[z0,z9,z2,z150,z4,z5]),(0,[z0,z1,z977,z2,z3,z4])],[(0,[z151,z1,z447,z107,z3,z4]),(0,[z0,z37,z371,z1,z2,z3]),(0,[z779,z9,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z4,z978]),(0,[z0,z68,z553,z2,z4,z5]),(0,[z0,z1,z2,z70,z4,z5]),(0,[z0,z37,z1,z2,z70,z4])],[(0,[z135,z68,z46,z2,z4,z5]),(0,[z234,z47,z2,z3,z4,z5]),(0,[z0,z1,z48,z2,z3,z979])],[(0,[z0,z1,z2,z3,z980,z5]),(0,[z0,z9,z68,z2,z4,z281]),(1,[z0,z1,z2,z886,z4])],[(0,[z0,z68,z1,z299,z4,z5]),(0,[z0,z1,z2,z552,z5,z172]),(0,[z0,z68,z1,z2,z4,z121]),(0,[z84,z1,z2,z3,z388,z4]),(1,[z0,z1,z3,z4,z755]),(0,[z0,z51,z2,z138,z4,z5])],[(0,[z0,z1,z2,z3,z4,z981]),(0,[z0,z1,z2,z982,z3,z4]),(0,[z0,z68,z1,z983,z4,z5]),(0,[z0,z1,z2,z102,z984,z5])],[(0,[z985,z0,z1,z2,z4,z5]),(0,[z0,z42,z593,z3,z4,z5]),(0,[z0,z1,z2,z3,z986,z5]),(0,[z33,z1,z2,z3,z788,z5]),(0,[z0,z9,z2,z574,z4,z5]),(0,[z0,z68,z1,z2,z4,z987]),(0,[z0,z11,z68,z2,z149,z5]),(0,[z0,z11,z2,z599,z3,z5])],[(0,[z0,z37,z1,z3,z4,z241]),(0,[z0,z1,z2,z988,z4,z5]),(0,[z0,z1,z2,z3,z989,z4]),(0,[z0,z1,z48,z2,z990,z4])],[(0,[z0,z1,z2,z3,z991,z4]),(0,[z0,z1,z2,z992,z3,z5]),(0,[z0,z9,z34,z35,z2,z5]),(0,[z0,z1,z3,z4,z5,z729]),(0,[z0,z1,z2,z138,z139,z172])],[(0,[z0,z2,z149,z763,z4,z5]),(0,[z0,z9,z2,z599,z4,z5]),(0,[z0,z1,z2,z113,z172,z58])],[(0,[z0,z1,z993,z3,z4,z5]),(0,[z0,z1,z719,z115,z4,z5]),(0,[z0,z1,z994,z2,z3,z4])],[(0,[z135,z9,z46,z2,z4,z5]),(0,[z0,z68,z995,z1,z2,z5]),(0,[z0,z68,z1,z938,z4,z5])]],
   [[(0,[z0,z9,z419,z2,z4,z5]),(0,[z134,z0,z1,z2,z3,z704]),(0,[z0,z34,z639,z2,z3,z5]),(0,[z0,z37,z1,z48,z3,z4])],[(0,[z0,z9,z1,z299,z4,z5]),(0,[z0,z2,z3,z4,z996,z5]),(0,[z146,z1,z2,z263,z4,z5]),(0,[z0,z1,z2,z4,z172,z60]),(0,[z0,z9,z1,z2,z4,z121]),(0,[z0,z68,z1,z2,z175,z5]),(0,[z0,z1,z2,z4,z5,z247])],[(0,[z0,z162,z1,z359,z2,z3]),(0,[z0,z997,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z998]),(0,[z0,z1,z2,z3,z4,z999])],[(0,[z0,z1,z2,z396,z5,z172]),(0,[z1,z2,z1000,z3,z4,z5])],[(0,[z0,z9,z1,z2,z303,z4]),(0,[z0,z37,z1,z362,z3,z4]),(0,[z0,z1,z2,z3,z112,z139])],[(0,[z0,z2,z578,z1001,z4,z5]),(0,[z0,z1,z2,z112,z339,z5]),(0,[z0,z1,z48,z480,z3,z4]),(0,[z0,z344,z1,z48,z3,z4])],[(0,[z45,z0,z9,z1,z2,z4]),(0,[z0,z1,z2,z1002,z4,z5]),(0,[z33,z1,z2,z3,z28,z29])],[(0,[z135,z37,z46,z2,z3,z4]),(0,[z0,z1,z1003,z2,z3,z4]),(0,[z0,z11,z2,z148,z149,z5]),(0,[z0,z51,z2,z138,z5,z172])],[(0,[z86,z41,z2,z87,z4,z5]),(0,[z0,z1,z2,z3,z396,z5]),(0,[z0,z37,z1,z2,z277,z4])],[(0,[z0,z37,z1,z299,z3,z4]),(0,[z0,z1004,z1,z2,z3,z4]),(0,[z0,z1005,z1,z2,z3,z5]),(0,[z0,z1,z2,z138,z5,z172])],[(0,[z0,z1,z2,z3,z896,z5]),(0,[z0,z1,z2,z70,z4,z57])],[(0,[z0,z196,z1,z282,z2,z3]),(0,[z0,z1,z2,z3,z1006,z4]),(0,[z0,z1,z2,z130,z4,z121]),(0,[z0,z1,z2,z1007,z4,z5]),(0,[z0,z1,z2,z3,z1008,z5]),(0,[z134,z0,z80,z9,z1,z2]),(0,[z0,z1,z2,z3,z177,z4]),(0,[z1009,z0,z1,z2,z3,z4])],[(0,[z135,z248,z0,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z1010]),(0,[z0,z371,z68,z1,z2,z5]),(0,[z0,z1011,z2,z3,z4,z5]),(0,[z0,z1,z169,z342,z4,z5]),(1,[z1,z2,z3,z788,z5]),(0,[z0,z1,z2,z277,z339,z5]),(0,[z0,z68,z1,z2,z4,z343]),(0,[z730,z1,z2,z3,z4,z5]),(0,[z0,z37,z1,z3,z4,z755])],[(0,[z0,z1,z2,z4,z5,z1012]),(0,[z0,z1,z2,z3,z402,z5]),(0,[z557,z646,z1,z2,z3,z4])],[(0,[z0,z1,z1013,z2,z3,z4]),(0,[z0,z371,z1,z2,z341,z5]),(0,[z0,z1,z1014,z2,z3,z4]),(0,[z279,z0,z1,z2,z400,z5]),(0,[z0,z1,z2,z303,z3,z4]),(0,[z1,z1015,z2,z3,z4,z5]),(0,[z0,z1,z2,z4,z5,z1016])],[(0,[z0,z1,z2,z3,z5,z1017]),(0,[z0,z1,z2,z4,z5,z1018]),(0,[z9,z1,z2,z104,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z1019]),(0,[z0,z1,z2,z3,z194,z5]),(0,[z1020,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z4,z1021]),(0,[z0,z1,z90,z2,z389,z5])],[(0,[z0,z1,z1022,z2,z4,z5]),(0,[z0,z1,z2,z3,z4,z1023]),(0,[z33,z37,z1,z2,z3,z29])],[(0,[z0,z37,z1,z537,z3,z4]),(0,[z0,z9,z1,z1024,z4,z5]),(0,[z0,z21,z1,z2,z4,z417]),(0,[z0,z37,z1,z2,z412,z4])],[(0,[z0,z2,z3,z4,z5,z1025]),(0,[z0,z1026,z1,z2,z4,z5]),(0,[z0,z9,z1,z2,z4,z827]),(0,[z435,z0,z1,z2,z3,z106])],[(0,[z135,z46,z2,z3,z4,z5]),(0,[z0,z68,z1,z2,z101,z113]),(0,[z0,z1,z2,z1027,z3,z4]),(0,[z410,z1,z504,z2,z3,z4]),(0,[z1,z48,z1015,z2,z3,z4])],[(0,[z0,z1,z299,z282,z3,z4]),(0,[z0,z1,z2,z1028,z4,z5]),(0,[z0,z1,z2,z4,z5,z1029]),(0,[z0,z1030,z1,z2,z4,z5]),(0,[z0,z1,z35,z3,z5,z729]),(0,[z0,z51,z2,z3,z5,z113])],[(0,[z234,z1,z2,z61,z4,z5]),(0,[z0,z1,z48,z2,z3,z339]),(0,[z0,z1,z387,z2,z3,z297])],[(0,[z0,z1,z2,z1031,z4,z5]),(0,[z0,z1,z2,z3,z4,z573]),(0,[z0,z1,z2,z339,z5,z281]),(0,[z0,z1032,z1,z2,z3,z4])],[(0,[z0,z2,z341,z578,z4,z5]),(0,[z0,z9,z2,z391,z4,z5]),(0,[z0,z1,z2,z3,z4,z1033]),(0,[z0,z198,z1,z228,z4,z5])],[(0,[z0,z1,z1034,z2,z3,z4]),(0,[z0,z34,z1,z2,z3,z411])],[(0,[z33,z0,z51,z2,z3,z5]),(0,[z47,z0,z9,z10,z4,z5])],[(0,[z0,z463,z1,z282,z2,z3]),(0,[z0,z1,z2,z1035,z4,z5]),(0,[z0,z1,z2,z3,z1036,z5])],[(0,[z0,z196,z416,z1,z2,z5]),(0,[z0,z359,z2,z578,z3,z5]),(0,[z0,z270,z1,z2,z3,z5]),(0,[z0,z68,z76,z42,z4,z5]),(0,[z0,z1,z2,z3,z1037,z5]),(0,[z0,z1,z2,z3,z31,z441]),(0,[z0,z1,z2,z1038,z3,z4])],[(0,[z0,z1,z2,z3,z4,z1039]),(0,[z0,z1,z48,z2,z3,z396]),(0,[z0,z1,z2,z3,z217,z4]),(0,[z0,z1,z2,z1040,z3,z4])],[(0,[z0,z1,z2,z859,z4,z5]),(0,[z0,z716,z1,z2,z4,z5])],[]],
   [[(0,[z0,z68,z1,z2,z4,z281]),(0,[z0,z476,z1,z2,z148,z4])],[(0,[z0,z1,z1041,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z1042]),(0,[z0,z1,z2,z130,z112,z5]),(0,[z0,z9,z1,z2,z4,z411]),(0,[z33,z0,z1,z2,z5,z247]),(0,[z0,z1,z50,z719,z4,z5])],[(0,[z0,z1,z2,z3,z5,z1043]),(0,[z0,z68,z1,z2,z4,z13]),(0,[z0,z1044,z1,z2,z4,z5]),(0,[z0,z9,z1,z2,z843,z5]),(0,[z0,z2,z3,z149,z339,z5])],[(0,[z234,z47,z10,z3,z4,z5]),(0,[z0,z1,z2,z187,z1008,z5]),(0,[z0,z9,z1,z2,z194,z281])],[(0,[z0,z1045,z2,z3,z4,z5]),(0,[z215,z642,z1,z2,z4,z5]),(0,[z0,z1,z2,z144,z4,z58]),(0,[z0,z1,z2,z3,z4,z755])],[(0,[z0,z1,z2,z1046,z4,z5]),(0,[z47,z104,z10,z3,z4,z5]),(0,[z0,z9,z38,z2,z4,z5]),(0,[z0,z472,z2,z3,z105,z4]),(0,[z0,z1,z2,z3,z267,z343])],[(0,[z0,z68,z1,z2,z4,z116])],[(0,[z0,z1,z2,z3,z4,z353]),(0,[z47,z0,z10,z3,z4,z5]),(0,[z0,z1,z48,z3,z4,z141]),(0,[z0,z1,z2,z764,z4,z5])],[(0,[z0,z1,z35,z539,z3,z5]),(0,[z0,z1,z2,z3,z221,z113]),(0,[z0,z1,z2,z122,z3,z5]),(0,[z0,z9,z1,z48,z2,z339])],[(0,[z0,z1,z2,z402,z5,z249]),(0,[z0,z1,z2,z3,z787,z5])],[(0,[z1047,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z4,z1048]),(0,[z0,z80,z850,z1,z2,z3])],[(0,[z0,z196,z68,z1,z2,z5]),(0,[z0,z682,z68,z2,z4,z5]),(0,[z0,z1,z2,z130,z4,z411]),(0,[z0,z9,z2,z85,z339,z5])],[(0,[z0,z1,z2,z300,z4,z5]),(0,[z0,z1,z1049,z2,z3,z4]),(0,[z0,z1,z2,z3,z1050,z5]),(0,[z0,z1,z35,z3,z56,z5]),(0,[z0,z1,z145,z2,z3,z4]),(0,[z0,z1,z2,z1051,z4,z5]),(0,[z0,z1,z2,z161,z886,z4])],[(0,[z0,z37,z1052,z1,z2,z4])],[(0,[z0,z68,z867,z1,z2,z4]),(0,[z0,z1053,z1,z2,z3,z4])],[(0,[z210,z0,z1,z2,z177,z4]),(0,[z0,z9,z1,z2,z4,z116]),(0,[z0,z1,z90,z2,z177,z4]),(0,[z0,z1,z48,z2,z3,z31]),(0,[z0,z1054,z1,z2,z4,z5]),(0,[z0,z609,z1,z2,z3,z111])]],
   [[(0,[z0,z1,z2,z3,z4,z1055]),(0,[z0,z1,z48,z2,z61,z4]),(0,[z0,z1,z2,z187,z4,z1033]),(0,[z0,z1,z2,z1056,z3,z5]),(0,[z0,z2,z3,z783,z4,z5])],[(0,[z0,z1,z1057,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z1058]),(0,[z0,z1,z2,z1059,z4,z5]),(0,[z0,z1,z35,z54,z3,z5]),(0,[z25,z0,z2,z3,z811,z4]),(0,[z0,z1,z2,z4,z113,z247])],[(0,[z142,z12,z0,z3,z4,z5]),(0,[z0,z76,z42,z3,z4,z5]),(0,[z0,z9,z1,z1060,z2,z4]),(0,[z0,z9,z462,z2,z4,z5])],[(0,[z45,z0,z260,z1,z2,z4]),(0,[z0,z1,z2,z187,z1036,z5])],[(0,[z0,z1061,z2,z3,z4,z5]),(0,[z1062,z0,z1,z2,z4,z5]),(0,[z0,z37,z1,z359,z2,z3]),(0,[z0,z9,z68,z2,z4,z5]),(1,[z0,z1,z719,z4,z5]),(0,[z0,z1063,z2,z3,z4,z5]),(0,[z0,z37,z1,z2,z4,z417])],[(0,[z0,z9,z1,z2,z5,z69]),(0,[z84,z1,z2,z3,z4,z736]),(0,[z0,z9,z1,z2,z872,z5]),(0,[z457,z0,z1,z2,z163,z4]),(0,[z0,z1064,z1,z2,z4,z5])],[(0,[z0,z1,z2,z1065,z3,z5]),(0,[z0,z34,z2,z277,z4,z5]),(0,[z0,z37,z1,z2,z3,z389]),(0,[z0,z1,z2,z764,z5,z172])],[(0,[z27,z0,z162,z1,z2,z4]),(0,[z0,z9,z324,z2,z4,z5]),(0,[z0,z37,z1,z124,z3,z4]),(0,[z0,z37,z1,z320,z3,z4])],[(0,[z0,z1,z2,z3,z4,z1066]),(0,[z0,z1,z1067,z2,z3,z4]),(0,[z0,z26,z2,z102,z4,z188]),(0,[z0,z1,z169,z115,z4,z5]),(0,[z0,z18,z37,z1,z3,z19]),(0,[z0,z1,z2,z3,z1068,z4])],[(0,[z0,z1,z2,z3,z1069,z4]),(0,[z0,z1,z1070,z3,z4,z5]),(0,[z0,z9,z1,z2,z4,z781]),(0,[z0,z1,z228,z50,z4,z5])],[(0,[z0,z371,z1,z48,z2,z3]),(0,[z0,z68,z1,z2,z4,z796])],[(0,[z0,z1,z48,z266,z3,z4])],[(0,[z0,z162,z1,z2,z3,z4]),(0,[z0,z309,z2,z3,z4,z188])],[(0,[z0,z9,z559,z2,z4,z5]),(0,[z0,z1,z48,z3,z4,z541]),(0,[z234,z42,z2,z3,z4,z5]),(0,[z0,z37,z1,z2,z3,z1071])],[(0,[z0,z1,z2,z3,z4,z1072]),(0,[z47,z0,z122,z10,z3,z5]),(0,[z0,z9,z540,z2,z4,z5]),(0,[z0,z1,z1060,z2,z3,z4]),(0,[z0,z68,z1,z2,z303,z4])],[(0,[z0,z1,z2,z3,z221,z411]),(0,[z33,z1,z2,z3,z459,z5]),(0,[z0,z1073,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z886,z4])]],
   [[(0,[z0,z260,z463,z1,z2,z5]),(0,[z1074,z0,z2,z3,z4,z5]),(0,[z0,z9,z790,z1,z2,z4]),(0,[z0,z1,z2,z3,z811,z4])],[(0,[z0,z18,z1,z2,z373,z5]),(0,[z0,z1,z2,z3,z221,z5]),(0,[z36,z600,z1,z2,z3,z5]),(0,[z0,z1,z35,z3,z56,z57])],[(0,[z86,z41,z2,z300,z4,z5]),(0,[z0,z1,z1075,z2,z3,z4]),(0,[z0,z1,z48,z2,z130,z4]),(0,[z0,z1,z2,z3,z1076,z4])],[(0,[z135,z463,z46,z2,z3,z5]),(0,[z0,z1,z1077,z3,z4,z5]),(0,[z0,z9,z2,z149,z339,z5]),(0,[z0,z68,z1,z1078,z2,z5]),(0,[z49,z0,z1,z50,z267,z5])],[(0,[z0,z1,z2,z1079,z4,z5]),(0,[z0,z1,z2,z3,z1080,z4]),(0,[z0,z68,z1,z381,z2,z4])],[(0,[z0,z463,z1,z299,z3,z5]),(0,[z0,z1,z2,z4,z5,z1081])],[(0,[z84,z0,z1,z2,z3,z221]),(0,[z0,z1,z2,z177,z4,z281]),(0,[z0,z1,z2,z1082,z4,z5])],[(0,[z0,z1,z359,z2,z3,z5]),(0,[z0,z829,z10,z3,z4,z5]),(0,[z0,z1083,z1,z2,z4,z5])],[(1,[z135,z248,z3,z4,z5]),(0,[z0,z1,z2,z3,z1084,z5]),(0,[z0,z1,z2,z1085,z4,z5])],[(0,[z248,z0,z196,z1,z3,z5]),(0,[z36,z1,z2,z3,z5,z572]),(1,[z0,z2,z3,z783,z5]),(0,[z0,z1,z2,z277,z112,z5]),(0,[z0,z1,z48,z2,z4,z181])],[(0,[z0,z1,z48,z2,z300,z4]),(0,[z151,z22,z1,z3,z4,z5]),(0,[z0,z1,z1086,z2,z3,z4]),(0,[z0,z76,z42,z187,z4,z5]),(0,[z0,z1,z169,z2,z339,z5])],[(0,[z0,z1,z2,z3,z4,z1087]),(0,[z0,z1,z3,z4,z1088,z5]),(0,[z0,z1,z2,z3,z4,z1089]),(0,[z0,z1090,z1,z2,z3,z4]),(0,[z0,z1,z1091,z2,z3,z4]),(0,[z0,z37,z270,z1,z2,z3]),(0,[z234,z1,z381,z2,z3,z4]),(0,[z0,z1,z2,z1092,z3,z4])],[(0,[z0,z1,z2,z3,z1093,z4]),(0,[z0,z1,z2,z3,z1094,z5]),(0,[z0,z1,z2,z1095,z4,z5]),(0,[z25,z0,z1,z2,z3,z402]),(0,[z0,z21,z1,z2,z3,z4]),(0,[z0,z51,z2,z112,z4,z5])],[(0,[z0,z9,z1,z381,z2,z4]),(0,[z0,z1,z2,z4,z339,z281]),(0,[z0,z1,z2,z148,z112,z5])],[(0,[z0,z2,z1096,z3,z4,z5]),(0,[z0,z68,z564,z2,z4,z5]),(0,[z1097,z0,z1,z2,z4,z5]),(0,[z25,z0,z2,z3,z105,z402]),(0,[z0,z1,z35,z70,z56,z5])],[]],
   [[(0,[z0,z9,z137,z48,z2,z4]),(0,[z0,z1,z2,z4,z57,z417])],[(0,[z0,z1,z2,z1098,z3,z5]),(0,[z0,z1,z2,z900,z4,z5]),(0,[z0,z1099,z1,z2,z4,z5])],[(0,[z0,z1,z2,z3,z5,z1100]),(0,[z0,z1,z48,z2,z373,z4]),(0,[z0,z2,z3,z783,z5,z239])],[(0,[z806,z46,z2,z3,z4,z5]),(0,[z135,z260,z46,z2,z4,z5]),(0,[z0,z1,z1101,z2,z3,z4]),(0,[z0,z1,z1102,z2,z4,z5]),(0,[z0,z9,z1,z2,z913,z5]),(0,[z0,z1,z2,z3,z4,z139])],[(0,[z0,z9,z1,z2,z914,z5]),(0,[z0,z68,z1,z48,z4,z183]),(0,[z0,z18,z1,z48,z3,z19]),(0,[z0,z1,z2,z160,z886,z4])],[(0,[z0,z1,z1103,z3,z4,z5]),(0,[z0,z260,z1,z299,z4,z5]),(0,[z0,z37,z1,z2,z187,z4]),(0,[z0,z1,z2,z3,z4,z1104]),(0,[z0,z68,z1105,z1,z2,z4])],[(0,[z142,z170,z2,z3,z4,z5])],[(0,[z0,z1,z1106,z2,z3,z5]),(0,[z0,z9,z108,z2,z4,z5]),(0,[z0,z378,z1,z48,z2,z4]),(0,[z0,z1,z2,z3,z4,z1107])],[(0,[z0,z1,z2,z3,z1108,z5]),(0,[z0,z270,z9,z1,z2,z5]),(0,[z0,z34,z2,z277,z5,z239])],[(0,[z0,z1,z48,z2,z341,z4]),(0,[z0,z1,z2,z3,z4,z1109]),(0,[z1110,z1,z2,z3,z4,z5])],[(0,[z45,z0,z463,z1,z2,z3]),(0,[z33,z9,z1,z2,z29,z5]),(0,[z1,z2,z61,z104,z4,z5]),(0,[z0,z1,z169,z586,z4,z5]),(0,[z0,z1,z2,z1111,z4,z5])],[(0,[z0,z68,z1,z2,z4,z411]),(0,[z0,z9,z2,z149,z4,z64]),(0,[z0,z1,z3,z4,z1112,z5])],[],[(0,[z0,z68,z1,z2,z4,z5]),(0,[z234,z1,z2,z3,z4,z5]),(0,[z571,z33,z1,z2,z3,z29]),(0,[z0,z9,z1,z48,z4,z183]),(0,[z0,z1,z2,z1113,z4,z5]),(0,[z0,z1114,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z1115,z5]),(0,[z0,z1,z2,z3,z4,z60]),(0,[z0,z1,z2,z3,z788,z5]),(0,[z47,z0,z381,z10,z3,z4]),(0,[z1116,z0,z68,z1,z2,z5]),(0,[z0,z21,z1,z35,z3,z56])],[(0,[z0,z76,z829,z3,z4,z5]),(0,[z0,z68,z2,z125,z4,z5]),(0,[z0,z1,z2,z112,z764,z5])]],
   [[(0,[z0,z1,z2,z1117,z4,z5]),(0,[z0,z1,z2,z3,z4,z1118]),(1,[z1,z2,z3,z4,z736]),(0,[z0,z1,z2,z1119,z4,z5]),(0,[z0,z9,z2,z400,z4,z5]),(0,[z0,z1,z2,z719,z4,z5])],[(0,[z135,z248,z1,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z1120]),(0,[z14,z1,z2,z263,z4,z5]),(0,[z0,z11,z1,z2,z3,z411]),(0,[z0,z68,z1,z2,z849,z5]),(0,[z0,z37,z1,z2,z3,z175])],[(0,[z0,z371,z162,z1,z2,z3]),(0,[z1121,z0,z1,z2,z3,z4])],[(0,[z0,z1,z299,z48,z3,z4]),(0,[z215,z1,z2,z59,z4,z60]),(0,[z0,z1,z2,z3,z28,z4]),(0,[z49,z0,z1,z50,z441,z4]),(0,[z0,z1,z90,z2,z886,z4]),(0,[z0,z1,z2,z4,z5,z1122])],[(0,[z0,z1,z2,z1123,z4,z5]),(0,[z0,z9,z612,z2,z4,z5]),(0,[z33,z1,z2,z130,z29,z5]),(0,[z571,z0,z68,z1,z2,z4]),(0,[z0,z1,z1124,z2,z3,z4])],[(0,[z84,z270,z1,z2,z3,z203]),(0,[z0,z1,z2,z3,z1125,z5]),(0,[z0,z1,z2,z3,z1126,z5])],[(0,[z0,z9,z1,z2,z4,z5])],[(0,[z151,z162,z1,z107,z3,z4]),(0,[z942,z142,z0,z2,z4,z5]),(0,[z0,z1,z2,z102,z4,z5])],[(0,[z135,z416,z46,z2,z4,z5]),(0,[z248,z41,z1,z3,z4,z5]),(0,[z0,z1,z2,z1127,z4,z5]),(0,[z0,z1,z2,z277,z777,z4])],[(0,[z0,z463,z1,z48,z2,z3])],[(0,[z0,z1,z2,z3,z4,z1128]),(0,[z0,z68,z1,z397,z2,z4]),(0,[z0,z235,z1,z48,z2,z3]),(0,[z0,z1,z48,z2,z412,z4])],[(0,[z0,z1,z2,z3,z1129,z4]),(0,[z0,z1,z1130,z2,z3,z4]),(0,[z0,z68,z1,z977,z2,z4])],[(0,[z0,z1,z2,z3,z1131,z5]),(0,[z84,z9,z1,z2,z4,z203]),(0,[z0,z1,z2,z4,z1132,z5])],[(0,[z0,z1,z2,z1133,z4,z5]),(0,[z142,z0,z2,z341,z4,z5]),(0,[z0,z1134,z1,z2,z3,z4]),(0,[z0,z37,z1,z3,z356,z4])],[(0,[z0,z37,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1135]),(0,[z0,z9,z235,z1,z2,z5]),(0,[z0,z68,z2,z4,z5,z461])],[(0,[z0,z37,z1,z335,z3,z4]),(0,[z0,z68,z1,z2,z5,z69]),(0,[z234,z378,z1,z2,z4,z5])]],
   [[(0,[z0,z1,z2,z130,z4,z5]),(0,[z1,z2,z3,z1136,z4,z5]),(0,[z0,z9,z2,z250,z4,z5]),(0,[z0,z1,z2,z869,z3,z5])],[(0,[z0,z9,z68,z2,z194,z5]),(0,[z0,z26,z324,z2,z3,z4]),(0,[z0,z18,z1,z2,z5,z417])],[(0,[z0,z1137,z1,z2,z3,z5]),(0,[z151,z1,z359,z107,z3,z5]),(0,[z0,z9,z1,z2,z955,z5]),(0,[z0,z68,z1,z2,z4,z57]),(0,[z0,z1138,z1,z2,z4,z5])],[(0,[z0,z1,z2,z1139,z4,z5]),(0,[z0,z9,z1,z397,z2,z4]),(0,[z1140,z1,z2,z3,z4,z5]),(0,[z25,z0,z2,z545,z3,z4]),(0,[z0,z1141,z1,z2,z4,z5])],[(0,[z135,z299,z46,z3,z4,z5])],[(0,[z0,z1,z719,z3,z4,z5])],[(0,[z135,z196,z46,z2,z3,z5]),(0,[z27,z0,z1,z447,z2,z4]),(0,[z0,z1,z397,z2,z61,z4]),(0,[z0,z76,z42,z3,z4,z573]),(0,[z49,z0,z1,z4,z666,z5]),(0,[z354,z0,z2,z545,z3,z4])],[(0,[z0,z1,z2,z712,z4,z5]),(0,[z47,z0,z37,z10,z3,z4]),(0,[z0,z9,z48,z2,z149,z4]),(0,[z0,z1,z2,z3,z4,z1142])],[(0,[z0,z196,z1,z299,z3,z5]),(0,[z0,z162,z9,z1,z2,z4]),(0,[z14,z1,z2,z598,z4,z5]),(0,[z1,z2,z59,z776,z4,z5]),(0,[z33,z1,z2,z3,z630,z5]),(0,[z603,z1,z2,z3,z4,z203]),(0,[z0,z37,z378,z1,z2,z4]),(0,[z0,z2,z114,z878,z4,z5]),(0,[z0,z1,z48,z3,z4,z183])],[(0,[z14,z37,z1,z2,z263,z4]),(0,[z0,z218,z68,z2,z4,z5]),(0,[z0,z72,z1,z48,z3,z4])],[(0,[z1,z1143,z107,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z1144]),(0,[z0,z9,z2,z85,z4,z281]),(0,[z0,z2,z3,z4,z5,z1145])],[(0,[z135,z408,z2,z3,z4,z5]),(0,[z0,z1,z2,z1146,z4,z5]),(0,[z0,z371,z1,z2,z3,z5]),(0,[z0,z37,z1,z539,z3,z4]),(0,[z208,z157,z1,z2,z4,z5]),(0,[z0,z9,z1,z2,z4,z57]),(0,[z0,z1,z983,z3,z4,z5]),(0,[z1147,z1,z2,z3,z4,z5])],[(0,[z0,z1148,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z907,z5]),(0,[z27,z0,z2,z578,z4,z5]),(0,[z0,z76,z42,z3,z217,z4]),(0,[z0,z37,z68,z1,z362,z4])],[(0,[z0,z1,z2,z1149,z4,z5]),(0,[z0,z1,z48,z2,z148,z4]),(0,[z0,z1150,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z4,z1151]),(0,[z49,z0,z1,z668,z4,z5])],[(0,[z135,z248,z46,z3,z4,z5]),(0,[z0,z1,z2,z130,z5,z172]),(0,[z0,z9,z1,z2,z389,z5]),(0,[z25,z0,z2,z105,z4,z249])]],
   [[(0,[z0,z1,z1152,z2,z3,z4]),(0,[z0,z37,z1,z35,z3,z56])],[(0,[z0,z447,z2,z578,z3,z4]),(0,[z0,z1,z1153,z2,z3,z4]),(0,[z47,z0,z61,z10,z4,z5]),(0,[z0,z1105,z1,z2,z3,z4]),(0,[z0,z37,z1,z2,z3,z267]),(0,[z0,z1,z2,z4,z5,z1154])],[(0,[z1155,z0,z1,z2,z3,z4]),(0,[z25,z0,z68,z2,z105,z4]),(0,[z0,z1,z3,z4,z183,z755])],[(0,[z14,z1,z2,z776,z4,z5]),(0,[z0,z1,z48,z349,z3,z4]),(0,[z0,z452,z472,z2,z3,z4])],[(0,[z0,z1,z299,z3,z1069,z4]),(0,[z142,z0,z371,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z1156]),(0,[z0,z1,z2,z3,z1157,z5]),(0,[z0,z9,z1,z2,z871,z4]),(0,[z0,z395,z1,z48,z2,z3])],[(0,[z0,z2,z1158,z3,z4,z5]),(0,[z0,z37,z1,z2,z3,z221]),(0,[z0,z1,z2,z3,z1159,z4]),(0,[z0,z1,z2,z3,z1160,z5]),(0,[z0,z1,z48,z2,z4,z247])],[(0,[z0,z1,z1161,z2,z3,z4]),(0,[z142,z0,z9,z2,z4,z5]),(0,[z1,z2,z3,z4,z5,z1162])],[(0,[z0,z1,z1163,z2,z3,z5]),(0,[z1,z2,z3,z788,z29,z5]),(0,[z0,z11,z2,z3,z149,z64])],[(0,[z151,z68,z1,z107,z4,z5]),(0,[z0,z9,z1,z2,z4,z978]),(0,[z0,z21,z9,z1,z2,z4]),(0,[z0,z752,z48,z2,z3,z4]),(0,[z0,z850,z1,z2,z3,z113])],[],[(0,[z0,z9,z1,z282,z2,z4]),(0,[z0,z1,z2,z300,z4,z1058]),(0,[z0,z1,z2,z1164,z4,z5]),(0,[z84,z1,z2,z3,z221,z203]),(0,[z0,z1,z2,z277,z4,z918])],[(0,[z0,z1,z282,z2,z3,z4])],[(0,[z0,z1,z2,z1001,z4,z5]),(0,[z0,z1,z2,z3,z1165,z5]),(0,[z0,z9,z1,z2,z4,z981]),(0,[z0,z515,z68,z2,z4,z5])],[(0,[z0,z1,z2,z1166,z4,z5]),(0,[z0,z1,z228,z2,z339,z5]),(0,[z0,z1167,z48,z2,z3,z4]),(0,[z0,z1,z48,z3,z4,z508])],[(0,[z86,z9,z41,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z904]),(0,[z0,z1,z2,z1168,z4,z5]),(0,[z0,z37,z1,z3,z4,z590]),(0,[z0,z1,z2,z4,z5,z417])],[(0,[z0,z1169,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z1170,z4]),(0,[z0,z1171,z1,z2,z3,z5]),(0,[z0,z37,z1,z2,z122,z3]),(0,[z0,z2,z3,z4,z5,z44])]],
   [[(0,[z0,z1172,z1,z2,z3,z5]),(0,[z248,z0,z1,z282,z3,z4]),(0,[z142,z0,z447,z2,z3,z4]),(0,[z0,z9,z655,z2,z4,z5]),(0,[z0,z1,z48,z2,z70,z4]),(0,[z575,z0,z1,z2,z610,z4])],[(0,[z151,z9,z1,z107,z4,z5]),(0,[z0,z1,z2,z4,z5,z1173]),(0,[z0,z51,z169,z2,z4,z5]),(0,[z1174,z0,z37,z1,z2,z3])],[(0,[z1175,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1176]),(0,[z0,z9,z2,z149,z4,z281]),(0,[z0,z1052,z1,z2,z4,z5])],[(0,[z0,z9,z498,z2,z4,z5]),(0,[z0,z443,z1,z2,z192,z4])],[(0,[z0,z2,z3,z4,z5,z1177]),(0,[z33,z68,z1,z2,z29,z5])],[(0,[z0,z37,z9,z2,z85,z4]),(0,[z964,z0,z1,z2,z3,z4])],[(0,[z310,z265,z1,z2,z4,z5]),(0,[z25,z0,z2,z3,z39,z4]),(0,[z0,z961,z1,z48,z2,z4]),(0,[z0,z1,z1178,z3,z4,z5]),(0,[z0,z1,z2,z3,z161,z389])],[(0,[z0,z42,z829,z3,z4,z5]),(0,[z0,z265,z1,z2,z339,z5])],[(0,[z0,z416,z463,z1,z2,z5]),(0,[z0,z1,z2,z3,z4,z1179]),(0,[z0,z1,z2,z277,z4,z5]),(0,[z0,z1,z2,z3,z1180,z4]),(0,[z0,z37,z1,z169,z115,z4]),(0,[z0,z1,z2,z1181,z4,z5])],[(0,[z142,z0,z2,z3,z4,z5]),(0,[z248,z0,z1,z3,z4,z5]),(0,[z151,z37,z1,z107,z3,z4]),(0,[z0,z68,z1,z2,z926,z4]),(0,[z0,z1,z2,z4,z276,z58])],[(0,[z0,z1,z1182,z2,z3,z4]),(0,[z0,z1,z2,z1183,z4,z5]),(0,[z37,z1,z2,z104,z3,z4]),(0,[z0,z1,z2,z3,z4,z1184]),(0,[z0,z68,z1,z2,z194,z5]),(0,[z0,z1,z2,z245,z112,z5])],[(0,[z0,z9,z1,z2,z396,z5])],[(0,[z0,z1,z2,z3,z1185,z5]),(0,[z0,z196,z1,z48,z2,z3]),(0,[z0,z1,z2,z148,z4,z5])],[(0,[z0,z2,z3,z149,z783,z5]),(0,[z0,z1,z2,z3,z597,z113]),(0,[z0,z1,z169,z303,z115,z4])],[(0,[z0,z1186,z1,z2,z4,z5]),(0,[z0,z37,z1,z2,z43,z4]),(0,[z0,z9,z1,z2,z177,z4])],[(0,[z0,z211,z1,z2,z194,z5]),(0,[z0,z1,z2,z4,z5,z1187])]],
   [[(0,[z142,z0,z37,z2,z3,z4]),(0,[z0,z18,z68,z1,z5,z19]),(0,[z0,z1,z2,z1188,z4,z5]),(0,[z0,z1,z2,z160,z175,z58])],[(0,[z0,z1189,z1,z2,z4,z5]),(0,[z0,z68,z1,z2,z4,z573]),(0,[z301,z77,z1,z2,z4,z5]),(0,[z0,z37,z1,z284,z3,z4]),(0,[z0,z850,z1,z2,z3,z5])],[(0,[z0,z34,z2,z3,z339,z5]),(0,[z0,z1,z2,z3,z782,z5]),(0,[z0,z1,z1190,z2,z3,z4])],[(0,[z0,z1,z2,z1191,z4,z5]),(0,[z0,z1192,z1,z2,z4,z5]),(0,[z215,z159,z1,z2,z4,z5]),(0,[z0,z9,z1,z2,z194,z5]),(0,[z0,z1,z48,z2,z277,z4]),(0,[z49,z0,z1,z719,z4,z5]),(0,[z0,z1,z2,z577,z161,z4])],[(0,[z0,z1,z2,z3,z714,z5]),(0,[z0,z1,z2,z4,z1193,z5])],[(0,[z0,z1,z2,z300,z1093,z4]),(0,[z0,z1,z2,z130,z396,z5])],[(0,[z151,z371,z1,z107,z3,z5]),(0,[z0,z1,z2,z1194,z3,z4]),(0,[z84,z68,z1,z2,z4,z203]),(1,[z0,z1,z2,z113,z247])],[(0,[z0,z1,z2,z3,z4,z1195]),(0,[z0,z1,z2,z3,z1196,z5]),(0,[z0,z68,z1,z2,z217,z4]),(0,[z0,z1,z2,z277,z5,z172]),(0,[z0,z1,z48,z3,z4,z755])],[(0,[z248,z0,z9,z1,z4,z5]),(0,[z0,z1,z2,z3,z718,z4]),(0,[z0,z68,z235,z1,z2,z5]),(0,[z0,z1,z1197,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z1198]),(0,[z0,z1,z2,z3,z441,z267])],[(0,[z0,z463,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1199,z4]),(0,[z0,z9,z1,z2,z4,z573]),(0,[z0,z1,z2,z3,z4,z1200]),(0,[z0,z37,z9,z1,z2,z4]),(0,[z0,z2,z3,z878,z4,z5])],[(0,[z215,z37,z1,z2,z59,z4]),(0,[z215,z1,z2,z59,z317,z4]),(0,[z0,z235,z1,z2,z3,z5]),(0,[z0,z1,z2,z148,z5,z172]),(0,[z0,z1,z2,z4,z5,z1201]),(0,[z0,z1,z2,z3,z113,z247])],[(0,[z0,z1,z2,z3,z4,z1202]),(0,[z33,z1,z48,z2,z3,z29]),(0,[z0,z1,z2,z3,z4,z725]),(0,[z0,z1,z2,z3,z4,z726]),(0,[z0,z1,z2,z1203,z4,z5]),(0,[z0,z476,z1,z2,z3,z4])],[(0,[z0,z416,z1,z299,z4,z5]),(0,[z0,z1204,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1071,z5])],[(0,[z0,z1,z2,z1205,z4,z5]),(0,[z0,z1206,z1,z2,z4,z5]),(0,[z84,z1,z319,z2,z3,z4]),(0,[z0,z1,z2,z3,z1207,z5])],[(0,[z0,z1,z2,z43,z4,z5]),(0,[z0,z9,z68,z2,z177,z4]),(0,[z0,z18,z1,z3,z5,z729]),(0,[z418,z0,z1,z2,z5,z172]),(0,[z0,z1,z90,z2,z161,z4])]],
   [[(0,[z0,z9,z1,z2,z217,z4]),(0,[z379,z0,z1,z616,z4,z5]),(0,[z0,z9,z2,z4,z5,z44]),(0,[z0,z1,z2,z102,z1037,z5])],[(0,[z0,z1,z2,z3,z4,z1208]),(0,[z0,z68,z1,z2,z4,z353]),(0,[z0,z9,z1,z1209,z2,z4]),(0,[z0,z1,z362,z115,z4,z5])],[(0,[z0,z1,z2,z1210,z4,z5])],[],[(0,[z0,z1,z2,z4,z5,z1211])],[(0,[z0,z2,z3,z811,z4,z5])],[(0,[z0,z1212,z1,z2,z3,z4]),(1,[z0,z850,z1,z2,z3])],[(0,[z0,z371,z9,z1,z2,z5]),(0,[z739,z1,z2,z3,z4,z5]),(0,[z0,z1,z829,z3,z4,z5]),(0,[z0,z9,z1,z2,z4,z959]),(0,[z0,z9,z2,z85,z4,z5]),(0,[z0,z11,z476,z2,z3,z149]),(0,[z1,z2,z3,z4,z5,z1213]),(0,[z0,z1214,z1,z2,z4,z5])],[(0,[z151,z142,z0,z3,z4,z5])],[(0,[z41,z806,z2,z3,z4,z5]),(0,[z0,z1,z1215,z2,z3,z4]),(0,[z0,z80,z1,z2,z3,z411]),(0,[z0,z1,z2,z1216,z4,z5]),(0,[z0,z378,z1,z2,z122,z5]),(0,[z0,z68,z1,z2,z389,z5]),(0,[z0,z2,z277,z149,z4,z5]),(0,[z0,z1,z2,z3,z267,z5]),(0,[z0,z1217,z1,z2,z4,z5])],[(0,[z0,z1,z1218,z2,z3,z4]),(0,[z0,z260,z1,z2,z4,z5]),(0,[z0,z9,z1,z2,z4,z353]),(0,[z1,z2,z3,z4,z736,z203]),(0,[z0,z18,z1,z145,z3,z19])],[(0,[z0,z1,z2,z1219,z4,z5]),(0,[z0,z9,z2,z763,z4,z5])],[(0,[z1220,z0,z1,z2,z3,z4]),(0,[z0,z157,z1,z2,z339,z5]),(0,[z0,z1,z2,z178,z112,z5]),(0,[z0,z1,z2,z412,z101,z113])],[],[(0,[z0,z1221,z1,z2,z3,z4]),(0,[z1222,z0,z1,z2,z3,z4]),(0,[z0,z37,z9,z68,z2,z4]),(0,[z0,z1,z2,z3,z4,z1223]),(0,[z0,z679,z1,z2,z5,z172])],[(0,[z151,z1,z436,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z1224]),(0,[z36,z164,z1,z2,z3,z5]),(0,[z0,z9,z51,z2,z339,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z1225]),(0,[z25,z0,z2,z144,z105,z4]),(0,[z0,z1,z2,z1226,z4,z5]),(0,[z0,z1,z2,z1227,z4,z5])],[(0,[z0,z37,z1,z436,z3,z4]),(0,[z0,z9,z34,z2,z339,z5]),(0,[z0,z37,z1,z2,z3,z194]),(0,[z0,z37,z1,z2,z956,z4]),(0,[z618,z0,z1,z2,z246,z4])],[(0,[z248,z0,z37,z1,z3,z4]),(1,[z0,z1,z2,z339,z281]),(0,[z0,z68,z2,z878,z4,z5]),(0,[z0,z1,z48,z2,z4,z1154])],[(0,[z0,z1,z2,z3,z4,z1228]),(0,[z0,z1,z2,z3,z411,z172])],[(0,[z0,z68,z1,z282,z2,z4]),(0,[z0,z1,z2,z4,z5,z1229]),(0,[z0,z1230,z1,z2,z3,z4]),(0,[z0,z51,z48,z2,z3,z4])],[(0,[z0,z1,z2,z1231,z4,z5]),(0,[z0,z1,z3,z4,z5,z1232]),(0,[z1062,z142,z0,z2,z4,z5]),(0,[z0,z1,z2,z3,z1233,z5]),(0,[z0,z395,z1,z2,z3,z5])],[(0,[z1234,z0,z1,z2,z3,z4]),(0,[z0,z669,z1,z2,z3,z113]),(0,[z0,z1,z2,z3,z31,z343])],[(0,[z0,z1,z1235,z3,z4,z5]),(0,[z0,z1,z2,z3,z339,z281]),(0,[z0,z37,z395,z1,z2,z3]),(0,[z380,z0,z352,z2,z3,z4])],[(0,[z86,z68,z41,z2,z4,z5]),(0,[z0,z1,z2,z1236,z4,z5]),(0,[z0,z37,z68,z1,z4,z227]),(0,[z0,z1,z2,z3,z4,z1237]),(0,[z0,z51,z2,z4,z5,z58])],[(0,[z1238,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1239]),(0,[z49,z0,z1,z50,z4,z343]),(0,[z0,z1,z2,z555,z5,z172]),(0,[z0,z1,z2,z4,z389,z58])],[(0,[z0,z1,z2,z3,z1240,z5]),(0,[z0,z1,z2,z3,z5,z1241]),(0,[z0,z1,z2,z4,z5,z1242]),(0,[z0,z1,z2,z400,z5,z172]),(0,[z0,z18,z1,z3,z326,z5])],[(0,[z0,z1,z2,z3,z1243,z5]),(0,[z0,z1,z2,z3,z1244,z4]),(0,[z0,z9,z2,z878,z4,z5]),(0,[z0,z24,z1,z2,z426,z5])],[(0,[z0,z76,z503,z3,z4,z5]),(0,[z0,z1,z2,z1245,z3,z4])],[(0,[z0,z37,z1,z2,z3,z69]),(0,[z36,z1,z2,z3,z15,z5]),(0,[z0,z1,z2,z1246,z4,z5]),(0,[z0,z9,z34,z2,z4,z281]),(0,[z0,z1,z2,z144,z4,z5]),(0,[z0,z1,z2,z3,z112,z64])],[(0,[z0,z1,z2,z178,z4,z281])],[(0,[z0,z1,z48,z359,z2,z3]),(0,[z0,z1247,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z1248]),(0,[z0,z1249,z2,z3,z4,z5]),(0,[z1250,z1,z2,z3,z4,z5]),(0,[z0,z9,z2,z149,z4,z5]),(0,[z0,z9,z2,z372,z4,z5]),(0,[z0,z1,z2,z3,z1251,z5]),(0,[z0,z1,z48,z2,z4,z417])]],
   [[(0,[z1238,z248,z0,z1,z3,z4]),(0,[z82,z271,z1,z2,z3,z4]),(0,[z0,z80,z1,z2,z3,z193])],[(0,[z0,z1,z1252,z2,z3,z4]),(0,[z0,z1253,z1,z2,z4,z5]),(0,[z0,z1,z48,z2,z3,z389])],[(0,[z0,z9,z490,z2,z4,z5]),(0,[z0,z9,z34,z2,z149,z5]),(0,[z1254,z1,z2,z3,z4,z5]),(0,[z0,z1255,z2,z3,z4,z5])],[(0,[z0,z37,z1,z2,z351,z4]),(0,[z0,z1,z2,z3,z4,z1256])],[(0,[z0,z1,z2,z3,z1257,z5]),(0,[z0,z1,z2,z1258,z4,z5]),(0,[z0,z1,z2,z1259,z3,z4])],[(0,[z248,z0,z260,z1,z4,z5]),(0,[z0,z68,z1,z2,z396,z5]),(0,[z0,z1,z2,z3,z836,z5]),(0,[z0,z421,z1,z362,z4,z5])],[(0,[z1,z2,z776,z3,z4,z5]),(0,[z0,z1,z2,z3,z396,z60]),(0,[z0,z1,z1209,z2,z3,z4]),(0,[z0,z1,z2,z3,z194,z177]),(0,[z0,z1,z48,z66,z3,z4])],[(0,[z0,z37,z260,z1,z2,z4]),(0,[z0,z1260,z1,z2,z4,z5]),(0,[z33,z491,z1,z2,z3,z5]),(0,[z0,z1,z2,z1261,z4,z5]),(0,[z0,z1,z2,z3,z1262,z4]),(0,[z1263,z0,z1,z2,z3,z4])],[(0,[z0,z1264,z1,z2,z3,z4]),(0,[z36,z1,z501,z2,z3,z5]),(0,[z0,z1,z2,z3,z724,z5]),(0,[z0,z9,z1,z48,z2,z4]),(0,[z0,z68,z1,z2,z177,z4]),(0,[z0,z1265,z1,z2,z3,z4])],[(0,[z0,z1266,z1,z2,z3,z5]),(0,[z86,z37,z41,z2,z3,z4]),(0,[z1267,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z148,z194,z5]),(0,[z0,z936,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z441,z4]),(0,[z0,z1,z2,z178,z764,z5])],[(0,[z0,z1,z2,z1268,z4,z5]),(0,[z0,z68,z1,z2,z402,z5])],[(0,[z0,z37,z1,z2,z1181,z4])],[(0,[z0,z1,z2,z3,z1269,z4]),(0,[z0,z1270,z1,z2,z3,z4]),(0,[z0,z1,z735,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1271])],[(0,[z0,z196,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z1272])],[(0,[z0,z37,z1,z623,z3,z4]),(0,[z248,z0,z1,z48,z3,z4]),(0,[z0,z260,z1,z282,z2,z4]),(0,[z0,z1,z2,z3,z4,z1273]),(0,[z1,z381,z2,z104,z3,z4]),(0,[z0,z1,z2,z3,z4,z1274]),(0,[z0,z9,z2,z149,z5,z172]),(0,[z0,z9,z1,z368,z2,z4]),(0,[z0,z1,z2,z3,z4,z1275]),(0,[z0,z1,z3,z56,z5,z729])],[(0,[z0,z1276,z2,z3,z4,z5]),(0,[z0,z9,z1,z359,z2,z5]),(0,[z134,z0,z9,z34,z2,z5]),(0,[z49,z0,z51,z2,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z1277]),(0,[z0,z9,z201,z2,z4,z5]),(0,[z0,z325,z1,z2,z4,z58])],[(0,[z0,z1,z2,z3,z979,z5]),(0,[z0,z1278,z1,z2,z4,z5]),(0,[z0,z1,z48,z2,z3,z1279])],[(0,[z0,z1,z2,z3,z4,z1280])],[(0,[z0,z1,z2,z3,z4,z1281]),(0,[z0,z9,z1,z2,z402,z5])],[(0,[z142,z0,z162,z2,z3,z4]),(0,[z0,z371,z1,z447,z2,z3]),(0,[z1,z2,z776,z263,z4,z5]),(0,[z0,z1282,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1283,z5]),(0,[z0,z1,z2,z1284,z4,z5]),(0,[z49,z0,z1,z50,z31,z5])],[(0,[z0,z1,z2,z3,z1285,z5])],[(0,[z142,z27,z0,z2,z4,z5]),(0,[z0,z9,z1,z2,z4,z139])],[(0,[z0,z1,z48,z2,z122,z3]),(0,[z0,z1,z2,z785,z4,z5]),(0,[z0,z1,z2,z1286,z4,z5]),(0,[z0,z9,z48,z2,z545,z4]),(0,[z0,z68,z1032,z1,z2,z4]),(0,[z0,z1,z2,z3,z473,z4]),(0,[z603,z0,z1,z2,z3,z101])],[(0,[z1287,z0,z1,z3,z4,z5]),(0,[z0,z1,z1288,z2,z3,z4]),(0,[z0,z18,z1,z499,z3,z5]),(0,[z0,z1289,z1,z2,z3,z4]),(0,[z0,z1,z2,z4,z5,z1290]),(0,[z0,z1,z381,z2,z61,z4]),(0,[z0,z11,z9,z2,z149,z5]),(0,[z0,z1,z2,z3,z1291,z4])],[(0,[z0,z1,z2,z3,z317,z4]),(0,[z0,z9,z68,z48,z2,z4])],[(0,[z0,z995,z1,z2,z3,z5]),(0,[z0,z68,z2,z4,z5,z44]),(0,[z0,z1292,z2,z3,z4,z5])],[(0,[z0,z1,z950,z3,z4,z5]),(0,[z0,z1,z2,z762,z4,z5]),(0,[z0,z1,z2,z1293,z4,z5]),(0,[z0,z477,z1,z48,z3,z4]),(0,[z0,z1,z48,z2,z3,z944]),(0,[z0,z1,z2,z3,z229,z113])],[(0,[z1,z2,z3,z4,z5,z1294]),(0,[z0,z2,z3,z105,z811,z4])],[(0,[z0,z68,z1,z2,z28,z4]),(0,[z0,z1,z2,z3,z4,z1295])],[(0,[z234,z47,z0,z3,z4,z5]),(0,[z199,z0,z1,z286,z4,z5]),(0,[z0,z37,z1,z2,z144,z4]),(0,[z1174,z0,z1,z2,z3,z5])],[(0,[z0,z2,z829,z3,z4,z5]),(0,[z375,z642,z1,z2,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z1296]),(0,[z234,z9,z1,z2,z4,z5]),(0,[z1,z2,z3,z1297,z4,z5]),(0,[z0,z1,z48,z2,z187,z4]),(0,[z0,z68,z1,z35,z56,z5]),(0,[z0,z1,z2,z3,z4,z1298]),(0,[z0,z37,z1,z2,z138,z172])],[(0,[z151,z135,z47,z3,z4,z5]),(0,[z0,z1,z2,z649,z5,z172])],[(0,[z86,z806,z2,z3,z4,z5])],[(0,[z0,z37,z9,z2,z149,z4])],[(0,[z0,z1,z2,z3,z4,z1299]),(0,[z45,z0,z196,z1,z2,z3]),(0,[z0,z1,z2,z1300,z4,z5]),(0,[z0,z9,z2,z85,z194,z5])],[(0,[z0,z1,z2,z1301,z4,z5]),(0,[z0,z1,z2,z3,z1302,z5]),(0,[z0,z1,z2,z3,z4,z736]),(0,[z234,z1,z2,z122,z3,z5]),(0,[z0,z1,z2,z3,z64,z172]),(0,[z0,z1,z2,z389,z5,z58])],[(0,[z0,z9,z1,z2,z28,z4])],[],[(0,[z0,z1,z2,z1303,z4,z5])],[(0,[z0,z805,z2,z3,z4,z5]),(0,[z0,z9,z2,z312,z4,z5]),(0,[z0,z9,z1,z35,z56,z5]),(0,[z0,z395,z1,z2,z5,z249])],[(0,[z0,z1,z1304,z3,z4,z5]),(0,[z0,z1305,z2,z3,z4,z5])],[(0,[z47,z0,z436,z3,z4,z5]),(1,[z0,z1,z2,z389,z58])],[(0,[z0,z1,z2,z3,z844,z5]),(0,[z0,z37,z1,z2,z102,z4]),(0,[z0,z1,z48,z2,z3,z175]),(0,[z0,z1,z2,z160,z4,z58])],[(0,[z0,z814,z2,z3,z4,z5]),(0,[z0,z1306,z1,z2,z3,z4]),(0,[z0,z24,z51,z2,z4,z5])],[(0,[z0,z37,z463,z1,z2,z3]),(0,[z1,z2,z1143,z3,z4,z5]),(0,[z0,z1307,z2,z3,z4,z5]),(0,[z0,z1,z1308,z2,z3,z4])],[(0,[z135,z806,z2,z3,z4,z5]),(0,[z0,z1,z1143,z3,z4,z5]),(0,[z0,z1,z48,z3,z4,z383])]],
   [[(0,[z234,z47,z1,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z1309])],[(0,[z0,z1,z2,z3,z4,z1310]),(0,[z0,z1,z2,z161,z4,z538]),(0,[z134,z0,z1,z2,z340,z3])],[(0,[z0,z51,z2,z3,z339,z5]),(0,[z0,z1,z2,z3,z4,z851]),(0,[z0,z1,z2,z610,z4,z58]),(0,[z0,z1,z2,z886,z4,z58])],[(0,[z0,z9,z476,z1,z2,z4]),(0,[z1311,z0,z1,z2,z3,z5]),(0,[z0,z1312,z2,z3,z4,z5])],[(0,[z0,z1,z1313,z2,z3,z4]),(0,[z0,z1,z2,z3,z1314,z5])],[(0,[z0,z37,z1,z448,z3,z4]),(0,[z82,z450,z1,z2,z3,z4]),(0,[z0,z37,z68,z2,z114,z4]),(0,[z0,z37,z1,z3,z95,z4]),(0,[z1,z2,z3,z4,z5,z1315])],[(0,[z0,z1,z1316,z2,z3,z4]),(0,[z151,z1,z107,z3,z4,z5]),(0,[z0,z1317,z1,z2,z4,z5]),(0,[z33,z242,z1,z2,z3,z5])],[(0,[z0,z1,z2,z1318,z3,z4]),(0,[z0,z80,z1,z2,z4,z247])],[(0,[z151,z142,z107,z3,z4,z5])],[(0,[z0,z1,z48,z2,z3,z4]),(0,[z45,z0,z416,z1,z2,z4]),(0,[z379,z0,z1,z2,z339,z5]),(0,[z0,z1,z2,z1319,z4,z5]),(0,[z0,z1,z2,z3,z297,z113]),(0,[z0,z1,z2,z3,z1320,z5])],[(0,[z0,z9,z34,z2,z4,z5]),(0,[z0,z9,z1,z2,z4,z1142]),(1,[z0,z2,z3,z811,z4]),(0,[z134,z0,z51,z2,z3,z5])],[(0,[z1321,z0,z1,z2,z4,z5])],[(0,[z0,z1,z1322,z3,z4,z5]),(0,[z0,z1323,z1,z2,z4,z5]),(0,[z0,z9,z2,z149,z194,z5])],[(0,[z151,z142,z1,z3,z4,z5]),(0,[z142,z0,z359,z2,z3,z5]),(0,[z0,z9,z1,z2,z4,z1144]),(0,[z0,z1,z2,z1324,z4,z5]),(0,[z134,z0,z80,z1,z2,z3])],[(0,[z0,z1,z1024,z3,z4,z5]),(0,[z0,z1,z2,z1325,z4,z5]),(0,[z36,z0,z1,z2,z3,z28]),(0,[z0,z68,z1,z2,z221,z5]),(0,[z0,z76,z42,z43,z4,z5])],[(0,[z0,z1,z2,z1326,z4,z5]),(0,[z82,z1,z2,z3,z4,z99]),(0,[z234,z76,z1,z3,z4,z5]),(0,[z0,z9,z560,z2,z4,z5]),(0,[z0,z1,z48,z697,z3,z4])]],
   [[(0,[z41,z2,z631,z3,z4,z5]),(0,[z0,z9,z2,z367,z4,z5]),(0,[z0,z1,z2,z1327,z3,z5]),(0,[z1116,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z101,z111])],[(0,[z0,z1328,z1,z2,z3,z4]),(0,[z0,z1,z2,z1329,z3,z4]),(0,[z134,z0,z1,z2,z5,z247])],[(0,[z0,z416,z1,z2,z4,z5]),(0,[z0,z1,z2,z263,z339,z5]),(0,[z0,z68,z1,z48,z2,z4]),(0,[z49,z0,z1,z286,z4,z5]),(0,[z0,z1,z35,z3,z666,z5])],[(0,[z0,z51,z2,z3,z149,z5])],[(0,[z14,z1,z48,z2,z263,z4]),(0,[z0,z1265,z9,z1,z2,z4]),(0,[z0,z1167,z2,z3,z4,z5])],[(0,[z0,z1330,z1,z3,z4,z5]),(0,[z36,z37,z1,z2,z3,z15]),(0,[z0,z18,z1,z205,z3,z5]),(0,[z67,z171,z1,z2,z3,z4])],[(0,[z0,z1,z2,z1331,z4,z5]),(0,[z571,z0,z1,z2,z3,z4]),(0,[z0,z34,z48,z2,z3,z239])],[(0,[z0,z9,z1,z2,z221,z5]),(0,[z0,z9,z1,z2,z1157,z5]),(0,[z0,z1,z2,z3,z882,z5]),(0,[z0,z2,z114,z4,z5,z181]),(0,[z0,z37,z1,z189,z3,z4]),(0,[z0,z1332,z1,z2,z3,z4])],[(0,[z45,z0,z68,z1,z2,z4]),(0,[z0,z68,z1,z368,z2,z4]),(0,[z0,z1,z2,z4,z139,z172])],[(0,[z0,z196,z9,z1,z2,z5]),(0,[z0,z68,z1,z359,z2,z5]),(0,[z0,z9,z24,z2,z4,z5]),(0,[z0,z68,z469,z2,z4,z5])],[(0,[z0,z1,z2,z373,z4,z121]),(0,[z0,z1,z48,z422,z3,z4])],[(0,[z0,z1,z2,z3,z5,z1279]),(0,[z0,z9,z997,z1,z2,z4]),(0,[z0,z1,z2,z4,z64,z181]),(0,[z0,z1,z2,z4,z5,z1333]),(0,[z0,z1,z48,z35,z3,z56])],[(0,[z0,z1,z2,z3,z807,z5]),(0,[z0,z1,z2,z3,z1334,z5]),(0,[z0,z1,z1335,z2,z3,z4]),(0,[z1,z48,z2,z104,z3,z4]),(0,[z0,z1,z2,z3,z890,z5]),(0,[z0,z1,z2,z3,z4,z64]),(0,[z0,z80,z1,z2,z3,z542]),(0,[z0,z1,z48,z2,z3,z267])],[(0,[z0,z1,z2,z1336,z4,z5]),(0,[z0,z34,z2,z3,z783,z5])],[(0,[z47,z0,z559,z3,z4,z5]),(0,[z0,z11,z582,z2,z3,z5]),(0,[z0,z26,z231,z2,z3,z4]),(0,[z0,z1,z2,z888,z4,z5]),(0,[z0,z9,z2,z4,z5,z404]),(0,[z0,z2,z138,z5,z44,z172])],[(0,[z86,z41,z48,z2,z3,z4]),(0,[z0,z1,z2,z102,z161,z4])]],
   [[(0,[z135,z282,z46,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1337]),(0,[z0,z595,z1,z48,z3,z4]),(0,[z0,z1,z48,z2,z3,z221]),(0,[z0,z68,z1,z2,z4,z139])],[(0,[z0,z9,z582,z2,z4,z5]),(0,[z47,z0,z829,z3,z4,z5]),(0,[z0,z1,z2,z990,z4,z5])],[(0,[z0,z1,z2,z1338,z3,z4]),(0,[z0,z1,z2,z3,z984,z5]),(0,[z0,z1,z2,z1339,z4,z5])],[(0,[z0,z1,z2,z3,z1340,z5]),(0,[z49,z0,z1,z2,z267,z5])],[(0,[z0,z1,z2,z3,z1341,z5]),(1,[z234,z47,z3,z4,z5])],[(0,[z1,z2,z104,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z1342])],[(0,[z0,z1,z3,z4,z1343,z5]),(0,[z0,z1,z2,z878,z4,z5]),(0,[z0,z1,z1078,z2,z3,z5])],[(0,[z0,z1,z2,z1344,z3,z5])],[(0,[z208,z1,z2,z59,z4,z5]),(0,[z210,z0,z1,z2,z339,z5]),(0,[z0,z37,z9,z34,z2,z4]),(0,[z0,z1,z3,z5,z729,z19]),(0,[z0,z1,z48,z2,z1188,z4])],[],[(0,[z234,z68,z1,z2,z4,z5])],[(0,[z0,z68,z1,z2,z4,z60]),(0,[z0,z1,z2,z3,z1345,z4])],[(0,[z0,z1346,z1,z2,z4,z5]),(0,[z47,z0,z68,z10,z4,z5]),(0,[z0,z9,z34,z2,z5,z239]),(0,[z0,z37,z1,z694,z3,z4])],[(0,[z151,z1,z1143,z3,z4,z5]),(0,[z0,z1347,z1,z2,z3,z4]),(0,[z0,z1,z397,z2,z122,z3]),(0,[z0,z1,z2,z3,z4,z987]),(0,[z0,z2,z3,z4,z5,z1348])],[(0,[z0,z1,z2,z1349,z4,z5]),(0,[z0,z1,z3,z4,z1350,z5]),(0,[z656,z1,z2,z59,z4,z5]),(0,[z0,z37,z68,z1,z48,z4]),(0,[z0,z2,z4,z5,z44,z181]),(0,[z0,z37,z1,z357,z3,z4])],[(0,[z0,z1351,z1,z2,z3,z4]),(0,[z0,z1,z1352,z2,z3,z4]),(0,[z0,z1353,z1,z2,z3,z4])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 503) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 503).take 502) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1005).take 426) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1431)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [503, 502, 426] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 148).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 148).take 125).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 273).take 126).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 399).take 113).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [148, 125, 126, 113] = true :=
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

end PEqualNP.Outside.L_meta_84445

theorem PEqualNP.Outside.L_meta_84445 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3907577992 * 2 ^ 32 + 3903381504) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3907577992 * 2 ^ 32 + 3903381504) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_84445.solve