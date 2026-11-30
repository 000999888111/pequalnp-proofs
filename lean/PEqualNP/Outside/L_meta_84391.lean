import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_84391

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
  Nat.testBit (3903375496 * 2 ^ 32 + 3900752000) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x00034ee1ac3bbc34#64 ++ 0x500034ee1ac3bbc3#64 ++ 0xdbc7ffe3fc7ffc7d#64 ++ 0xbdbc7ffe3fc7ffc7#64 : BitVec 256),
   (0x8058a14ed585d5d2#64 ++ 0x08058a14ed585d5d#64 ++ 0xfff8e1ffff87ffff#64 ++ 0xefff8e1ffff87fff#64 : BitVec 256),
   (0x48ad363462d86ae1#64 ++ 0x048ad363462d86ae#64 ++ 0x6fff3e3c63f87fff#64 ++ 0xf6fff3e3c63f87ff#64 : BitVec 256),
   (0x25f7c03b836e8f00#64 ++ 0xc25f7c03b836e8f0#64 ++ 0x7cffc03f83ff8f86#64 ++ 0xc7cffc03f83ff8f8#64 : BitVec 256),
   (0xe3fefbc003f77000#64 ++ 0x3e3fefbc003f7700#64 ++ 0x8effffc003fff008#64 ++ 0xf8effffc003fff00#64 : BitVec 256),
   (0x1f3ffdbf78000000#64 ++ 0x01f3ffdbf7800000#64 ++ 0xf0bffffffc000000#64 ++ 0xff0bffffffc00000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [14, 8]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x00034ee1ac3bbc34 0x500034ee1ac3bbc3 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z1 : W := mkw 0x1f3ffdbf78000000 0x01f3ffdbf7800000 0xf0bffffffc000000 0xff0bffffffc00000

def z2 : W := mkw 0x25f7c03b836e8f00 0xc25f7c03b836e8f0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z3 : W := mkw 0x48ad363462d86ae1 0x048ad363462d86ae 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z4 : W := mkw 0x8058a10e518441c2 0x08058a10e518441c 0x2438001c03800382 0x42438001c0380038

def z5 : W := mkw 0x8058a14ed585d5d2 0x08058a14ed585d5d 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z6 : W := mkw 0xe3fefbce53f771c2 0x3e3fefbce53f771c 0xaeffffdc03fff38a 0xfaeffffdc03fff38

def z7 : W := mkw 0x00010421ac088c34 0x400010421ac088c3 0x51000023fc000c75 0x051000023fc000c7

def z8 : W := mkw 0x3ffffdbffb6e8f00 0xc3ffffdbffb6e8f0 0xfcffffffffff8f86 0xffcffffffffff8f8

def z9 : W := mkw 0x1a083d8478000000 0x01a083d847800000 0x80003fc07c000000 0x380003fc07c00000

def z10 : W := mkw 0x5fbfffbf7ad86ae1 0x05fbfffbf7ad86ae 0xfffffffffff87fff 0xffffffffffff87ff

def z11 : W := mkw 0xe3fefbc003f77000 0x3e3fefbc003f7700 0x8effffc003fff008 0xf8effffc003fff00

def z12 : W := mkw 0x1f7ffdbff9048500 0x01f7ffdbff904850 0xfcffffffff878f86 0xffcffffffff878f8

def z13 : W := mkw 0xa5ffe17fd7efdfd2 0xca5ffe17fd7efdfd 0xffffe1ffffffffff 0xeffffe1fffffffff

def z14 : W := mkw 0x42001a8000102000 0x342001a800010200 0x00001e0000000000 0x100001e000000000

def z15 : W := mkw 0x0b3ffdb460000000 0x00b3ffdb46000000 0xe0bffffc60000000 0xfe0bffffc6000000

def z16 : W := mkw 0x63a65a8002722000 0x363a65a800272200 0x00071e0000780000 0x100071e000078000

def z17 : W := mkw 0xa352c9c001271000 0x3a352c9c00127100 0x8000c1c000078000 0x08000c1c00007800

def z18 : W := mkw 0x0001062020182820 0x0000106202018282 0x4bc73e2060787c7d 0xb4bc73e2060787c7

def z19 : W := mkw 0x00034ca128000000 0x000034ca12800000 0xd087ffe3fc000000 0xbd087ffe3fc00000

def z20 : W := mkw 0x0001003000080a00 0x00001003000080a0 0x6000003c00000f86 0x06000003c00000f8

def z21 : W := mkw 0x61fef20003f66000 0x061fef20003f6600 0x0efffe0003fff008 0xf0efffe0003fff00

def z22 : W := mkw 0x6dfff63fe3feefe1 0xc6dfff63fe3feefe 0x7ffffe3fe3ffffff 0xf7ffffe3fe3fffff

def z23 : W := mkw 0x21f6c00003660000 0x021f6c0000366000 0x0cffc00003ff8000 0xc0cffc00003ff800

def z24 : W := mkw 0xe3fefbced7f7f5d2 0x3e3fefbced7f7f5d 0xffffffffffffffff 0xffffffffffffffff

def z25 : W := mkw 0x1f3ffdbf78080ae1 0x01f3ffdbf78080ae 0xf1bffffffc000ff7 0xff1bffffffc000ff

def z26 : W := mkw 0x63a75ee1ae7bbc34 0x763a75ee1ae7bbc3 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z27 : W := mkw 0x8059a76ef59dfdf2 0x08059a76ef59dfdf 0xffffffffffffffff 0xffffffffffffffff

def z28 : W := mkw 0x0018a10e50000000 0x00018a10e5000000 0xf0b8e1fffc000000 0xef0b8e1fffc00000

def z29 : W := mkw 0x9f7ffdfffd85d5d2 0x09f7ffdfffd85d5d 0xffffffffff87ffff 0xfffffffffff87fff

def z30 : W := mkw 0x00024ac0843bbc34 0x500024ac0843bbc3 0x8bc7ffc0007ffc7d 0xb8bc7ffc0007ffc7

def z31 : W := mkw 0x00034ae1803bbc00 0x500034ae1803bbc0 0xdac7ffe3807ffc0c 0xbdac7ffe3807ffc0

def z32 : W := mkw 0xffffffff7bf77000 0x3ffffffff7bf7700 0xfefffffffffff008 0xffefffffffffff00

def z33 : W := mkw 0x1712c98b18000000 0x01712c98b1800000 0x9000c1c39c000000 0x09000c1c39c00000

def z34 : W := mkw 0x4080020002d86ae1 0x04080020002d86ae 0x0f40000003f87fff 0x00f40000003f87ff

def z35 : W := mkw 0x1c00001e50000000 0x01c00001e5000000 0x2000001c00000000 0x02000001c0000000

def z36 : W := mkw 0x25f7cefbaf7fbf34 0xd25f7cefbaf7fbf3 0xffffffffffffffff 0xffffffffffffffff

def z37 : W := mkw 0x48a75eb12a7a2a25 0x548a75eb12a7a2a2 0x00071e0000780000 0x100071e000078000

def z38 : W := mkw 0x805aebc001b77000 0x1805aebc001b7700 0x8effffc003fff008 0xf8effffc003fff00

def z39 : W := mkw 0x0801043460080ae1 0x00801043460080ae 0x6100003c60000ff7 0x06100003c60000ff

def z40 : W := mkw 0x0403403b802a8f00 0xc0403403b802a8f0 0x78c7c03f807f8f86 0x878c7c03f807f8f8

def z41 : W := mkw 0x4888360462d86ae1 0x04888360462d86ae 0x0f403e0063f87fff 0x30f403e0063f87ff

def z42 : W := mkw 0x20c00000836e8f00 0xc20c00000836e8f0 0x0c40000003ff8f86 0x00c40000003ff8f8

def z43 : W := mkw 0x24c1003b836e8f00 0xc24c1003b836e8f0 0x7c40003f83ff8f86 0x07c40003f83ff8f8

def z44 : W := mkw 0x1e093dbf78000000 0x01e093dbf7800000 0xf0003ffffc000000 0x3f0003ffffc00000

def z45 : W := mkw 0x00082004408040c0 0x000082004408040c 0x6ff8203c63807fff 0xe6ff8203c63807ff

def z46 : W := mkw 0xc8fdb77ef7ddfff3 0x0c8fdb77ef7ddfff 0xffffffffffffffff 0xffffffffffffffff

def z47 : W := mkw 0x1710810a10000000 0x01710810a1000000 0x0000000000000000 0x0000000000000000

def z48 : W := mkw 0x0018a10e50000000 0x00018a10e5000000 0x2038001c00000000 0x42038001c0000000

def z49 : W := mkw 0x48093624609868e1 0x048093624609868e 0x4bc73e2060787c7d 0xb4bc73e2060787c7

def z50 : W := mkw 0x00a74031826a8e00 0x400a74031826a8e0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z51 : W := mkw 0x0053c02b812e8d00 0x40053c02b812e8d0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z52 : W := mkw 0x805befeffdbffdf6 0x5805befeffdbffdf 0xffffffffffffffff 0xffffffffffffffff

def z53 : W := mkw 0x25f7c43baf6e8f34 0xc25f7c43baf6e8f3 0x7dffc03fffff8ff7 0xc7dffc03fffff8ff

def z54 : W := mkw 0x3ffffdbf7b660000 0x03ffffdbf7b66000 0xfcffffffffff8000 0xffcffffffffff800

def z55 : W := mkw 0x00000240843bbc34 0x500000240843bbc3 0x0b400000007ffc7d 0x00b400000007ffc7

def z56 : W := mkw 0x00024ac000333000 0x100024ac00033300 0x8ac7ffc0007ff008 0xb8ac7ffc0007ff00

def z57 : W := mkw 0x40ae7ac002f37000 0x140ae7ac002f3700 0x8effffc003fff008 0xf8effffc003fff00

def z58 : W := mkw 0x48af7ef5eefbfef5 0x548af7ef5eefbfef 0xffffffffffffffff 0xffffffffffffffff

def z59 : W := mkw 0xc2083bc000917000 0x3c2083bc00091700 0x82003fc000007008 0x382003fc00000700

def z60 : W := mkw 0x23fef98003660000 0x023fef9800366000 0x8cffffc003ff8000 0xf8cffffc003ff800

def z61 : W := mkw 0x0050800ed50485d2 0x00050800ed50485d 0x7df8c03fff878ff7 0xc7df8c03fff878ff

def z62 : W := mkw 0x8058a10ed184c5c2 0x08058a10ed184c5c 0x7cf8c03f83878f86 0xc7cf8c03f83878f8

def z63 : W := mkw 0x1f3db53f78000000 0x01f3db53f7800000 0x7038003ffc000000 0x47038003ffc00000

def z64 : W := mkw 0x00a5003002480a00 0x000a5003002480a0 0x6cff003c03f80f86 0xc6cff003c03f80f8

def z65 : W := mkw 0x0050800a01040100 0x00050800a0104010 0x2438001c03800382 0x42438001c0380038

def z66 : W := mkw 0x00092624609868e0 0x000092624609868e 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z67 : W := mkw 0x20e50030836e8f00 0xc20e50030836e8f0 0x6cff003c03ff8f86 0xc6cff003c03ff8f8

def z68 : W := mkw 0xe3fcb10003c44000 0x2e3fcb10003c4400 0x0438000003800000 0x4043800000380000

def z69 : W := mkw 0x1713cdab38000000 0x01713cdab3800000 0xd087ffe3fc000000 0xbd087ffe3fc00000

def z70 : W := mkw 0x48ac301442c042c1 0x048ac301442c042c 0x2438001c03800382 0x42438001c0380038

def z71 : W := mkw 0x857fe17fd585d5d2 0x0857fe17fd585d5d 0xffffe1ffff87ffff 0xeffffe1ffff87fff

def z72 : W := mkw 0x8050814a9585d5d2 0x08050814a9585d5d 0x9f40c1c39f87ffff 0x09f40c1c39f87fff

def z73 : W := mkw 0xe0ec324003f77000 0x3e0ec324003f7700 0x0eff3e0003fff008 0xf0eff3e0003fff00

def z74 : W := mkw 0x1f275cb128000000 0x01f275cb12800000 0x00071e0000000000 0x100071e000000000

def z75 : W := mkw 0x000004002c000034 0x0000004002c00003 0x010000007c000071 0x0010000007c00007

def z76 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z77 : W := mkw 0xe0c0024003f77000 0x3e0c0024003f7700 0x0e40000003fff008 0x00e40000003fff00

def z78 : W := mkw 0x0326588000000000 0x0032658800000000 0x00071e0000000000 0x100071e000000000

def z79 : W := mkw 0x2552c00b81268500 0xc2552c00b8126850 0x1000c00380078000 0x01000c0038007800

def z80 : W := mkw 0x40ac320002d06000 0x040ac320002d0600 0x0eff3e0003f87008 0xf0eff3e0003f8700

def z81 : W := mkw 0x00f5803a834c8f00 0x000f5803a834c8f0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z82 : W := mkw 0x1f3ffdb128000000 0x01f3ffdb12800000 0x80bfffc000000000 0xf80bfffc00000000

def z83 : W := mkw 0x25f4801a836e8f00 0xc25f4801a836e8f0 0x2c78001c03ff8f86 0x42c78001c03ff8f8

def z84 : W := mkw 0x1c01043f78000000 0x01c01043f7800000 0x7000003ffc000000 0x07000003ffc00000

def z85 : W := mkw 0xebfffff463ff7ae1 0x3ebfffff463ff7ae 0xeffffffc63ffffff 0xfeffffffc63fffff

def z86 : W := mkw 0x805bedeffd85d5d2 0x0805bedeffd85d5d 0xffffffffff87ffff 0xfffffffffff87fff

def z87 : W := mkw 0x25f4801a03440300 0x825f4801a0344030 0x2438001c03800382 0x42438001c0380038

def z88 : W := mkw 0x0537c03b00000000 0x00537c03b0000000 0x70bfc03f80000000 0xc70bfc03f8000000

def z89 : W := mkw 0x082d343460000000 0x0082d34346000000 0x60bf3e3c60000000 0xf60bf3e3c6000000

def z90 : W := mkw 0x00000ec0ac11b434 0x100000ec0ac11b43 0xdbc0ffe3fc07fc7d 0xbdbc0ffe3fc07fc7

def z91 : W := mkw 0xa1fee14ed7e7d5d2 0x0a1fee14ed7e7d5d 0xffffe1ffffffffff 0xeffffe1fffffffff

def z92 : W := mkw 0x9f7ffdfffd059512 0x09f7ffdfffd05951 0xf0bffffffc078000 0xff0bffffffc07800

def z93 : W := mkw 0xa353cfe1ad3fbc34 0x7a353cfe1ad3fbc3 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z94 : W := mkw 0x48ad3674e6fbfef5 0x548ad3674e6fbfef 0x6fff3e3c63ffffff 0xf6fff3e3c63fffff

def z95 : W := mkw 0x20c34ee1af7fbf34 0xd20c34ee1af7fbf3 0xdfc7ffe3ffffffff 0xbdfc7ffe3fffffff

def z96 : W := mkw 0x9c59a57ffd85d5d2 0x09c59a57ffd85d5d 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z97 : W := mkw 0x00000000802a8c00 0x400000000802a8c0 0x08400000007f8c04 0x008400000007f8c0

def z98 : W := mkw 0xe3fefbc087f7f5d2 0x3e3fefbc087f7f5d 0x8fffffc003ffffff 0xf8fffffc003fffff

def z99 : W := mkw 0x8058a10ed584c5d2 0x08058a10ed584c5d 0x7538003fff800ff7 0x47538003fff800ff

def z100 : W := mkw 0x0050800a81048500 0x00050800a8104850 0x7cf8c03f83878f86 0xc7cf8c03f83878f8

def z101 : W := mkw 0x48083604609060e1 0x048083604609060e 0x03003e0060007079 0x303003e006000707

def z102 : W := mkw 0x08a5043462480ae1 0x008a5043462480ae 0x6dff003c63f80ff7 0xc6dff003c63f80ff

def z103 : W := mkw 0x00010660a419bc30 0x000010660a419bc3 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z104 : W := mkw 0x48ac321442d062c1 0x048ac321442d062c 0x2eff3e1c03f8738a 0xf2eff3e1c03f8738

def z105 : W := mkw 0x1200098018000000 0x0120009801800000 0x800001c01c000000 0x0800001c01c00000

def z106 : W := mkw 0x8058a14ed5059512 0x08058a14ed505951 0xf0b8e1fffc078000 0xef0b8e1fffc07800

def z107 : W := mkw 0x0c01043fe0088fe1 0xc0c01043fe0088fe 0x7100003fe0000ff7 0x07100003fe0000ff

def z108 : W := mkw 0x48ac360462d060e1 0x048ac360462d060e 0x0fff3e0063f87079 0xf0fff3e0063f8707

def z109 : W := mkw 0xebfffff023ff7a21 0x3ebfffff023ff7a2 0x8effffc003fff008 0xf8effffc003fff00

def z110 : W := mkw 0x8050814a95059512 0x08050814a9505951 0x9000c1c39c078000 0x09000c1c39c07800

def z111 : W := mkw 0x000248c000231000 0x1000248c00023100 0x8000c1c000078000 0x08000c1c00007800

def z112 : W := mkw 0x80082144548150d2 0x080082144548150d 0x830021c07c007079 0x2830021c07c00707

def z113 : W := mkw 0x00010ee1ac19bc34 0x500010ee1ac19bc3 0xd3003fe3fc007c7d 0x3d3003fe3fc007c7

def z114 : W := mkw 0x8058a14ed585d5d2 0x08058a14ed585d5d 0x2f78001c0387ffff 0x42f78001c0387fff

def z115 : W := mkw 0x0000000a80008500 0x00000000a8000850 0x7000003f80000f86 0x07000003f80000f8

def z116 : W := mkw 0x8058a14001855000 0x08058a1400185500 0x8ef8e1c00387f008 0xe8ef8e1c00387f00

def z117 : W := mkw 0x0018a10000000000 0x00018a1000000000 0x80b8e1c000000000 0xe80b8e1c00000000

def z118 : W := mkw 0xebfcb11443c442c1 0x2ebfcb11443c442c 0x2438001c03800382 0x42438001c0380038

def z119 : W := mkw 0x48af7eb56ad86ae1 0x048af7eb56ad86ae 0xfffffffffff87fff 0xffffffffffff87ff

def z120 : W := mkw 0x00034ca128000000 0x000034ca12800000 0x00071e0000000000 0x100071e000000000

def z121 : W := mkw 0x80082144d481d4d2 0x080082144d481d4d 0xdbc0e1e3fc07fc7d 0xadbc0e1e3fc07fc7

def z122 : W := mkw 0x6ba75eb0227a2a21 0x36ba75eb0227a2a2 0x00071e0000780000 0x100071e000078000

def z123 : W := mkw 0x25a74031026a0a00 0xc25a74031026a0a0 0x0007000000780000 0x0000700000078000

def z124 : W := mkw 0xe3fcb10e53c441c2 0x2e3fcb10e53c441c 0x2438001c03800382 0x42438001c0380038

def z125 : W := mkw 0x48ad363ef6d8eff3 0x048ad363ef6d8eff 0x7fff3e3ffff87fff 0xf7fff3e3ffff87ff

def z126 : W := mkw 0x00000ec02c113034 0x100000ec02c11303 0x83003fc07c007079 0x383003fc07c00707

def z127 : W := mkw 0x00034021802a8c00 0x400034021802a8c0 0x58c7c023807f8c04 0x858c7c023807f8c0

def z128 : W := mkw 0x63a65ac002733000 0x363a65ac00273300 0x8ac7ffc0007ff008 0xb8ac7ffc0007ff00

def z129 : W := mkw 0x000000018c008414 0x4000000018c00841 0x100000039c000000 0x0100000039c00000

def z130 : W := mkw 0x8059a56ffd8dddf6 0x48059a56ffd8dddf 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z131 : W := mkw 0xfffffdbf7bc44000 0x2fffffdbf7bc4400 0xf4bfffffff800000 0xff4bfffffff80000

def z132 : W := mkw 0x00010661ac3bbc34 0x500010661ac3bbc3 0x5b400023fc7ffc7d 0x05b400023fc7ffc7

def z133 : W := mkw 0x0801043ef4088ff3 0x00801043ef4088ff 0x7100003ffc000ff7 0x07100003ffc000ff

def z134 : W := mkw 0xca083fc4609170e1 0x3ca083fc4609170e 0x83003fc060007079 0x383003fc06000707

def z135 : W := mkw 0x48a5163022582a21 0x048a5163022582a2 0x00071e0000780000 0x100071e000078000

def z136 : W := mkw 0x37f7c9bb9b6e8f00 0xc37f7c9bb9b6e8f0 0xfcffc1ff9fff8f86 0xcfcffc1ff9fff8f8

def z137 : W := mkw 0x033ef98000000000 0x0033ef9800000000 0x80bfffc000000000 0xf80bfffc00000000

def z138 : W := mkw 0x8058a144418550c0 0x08058a144418550c 0xeff8e1fc6387ffff 0xeeff8e1fc6387fff

def z139 : W := mkw 0x48a5163462582ae1 0x048a5163462582ae 0x61071e3c60780ff7 0x161071e3c60780ff

def z140 : W := mkw 0x0001042128080824 0x4000104212808082 0x0000000000000000 0x0000000000000000

def z141 : W := mkw 0x1800040478000000 0x0180004047800000 0x000000007c000000 0x0000000007c00000

def z142 : W := mkw 0x48ad343462c042c1 0x048ad343462c042c 0x64bf3e3c63800382 0xf64bf3e3c6380038

def z143 : W := mkw 0x0058a10ed1048500 0x00058a10ed104850 0xfcf8e1ffff878f86 0xefcf8e1ffff878f8

def z144 : W := mkw 0x04034efbac3bbf34 0xd04034efbac3bbf3 0xfbc7fffffc7fffff 0xbfbc7fffffc7ffff

def z145 : W := mkw 0x25ffe03fc3eecfc0 0xc25ffe03fc3eecfc 0x7fffe03fe3ffffff 0xe7fffe03fe3fffff

def z146 : W := mkw 0xc8fdb77463dd7ae1 0x0c8fdb77463dd7ae 0xeffffffc63ffffff 0xfeffffffc63fffff

def z147 : W := mkw 0x0000024004113034 0x1000002400411303 0x0300000000007079 0x0030000000000707

def z148 : W := mkw 0x0000000080088f00 0xc0000000080088f0 0x0000000000000f86 0x00000000000000f8

def z149 : W := mkw 0x00a74ef1ae7bbe34 0x500a74ef1ae7bbe3 0xffffffffffffffff 0xffffffffffffffff

def z150 : W := mkw 0xc8083744749170f3 0x0c8083744749170f 0x83003fc07c007079 0x383003fc07c00707

def z151 : W := mkw 0x21f6c00a83668500 0x021f6c00a8366850 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z152 : W := mkw 0x25f6c01a03660300 0x825f6c01a0366030 0x2cffc01c03ff8382 0xc2cffc01c03ff838

def z153 : W := mkw 0x00034ca1a82a8c00 0x400034ca1a82a8c0 0xd8c7ffe3fc7f8c04 0xbd8c7ffe3fc7f8c0

def z154 : W := mkw 0xe3fefbc457f770d2 0x3e3fefbc457f770d 0x8fffffc07ffff079 0xf8fffffc07ffff07

def z155 : W := mkw 0x48ad343462c84ae1 0x048ad343462c84ae 0x6538003c63800ff7 0x46538003c63800ff

def z156 : W := mkw 0xe3ffffe1affffc34 0x7e3ffffe1affffc3 0xdfffffe3fffffc7d 0xfdfffffe3fffffc7

def z157 : W := mkw 0x00024ec1ac33b434 0x500024ec1ac33b43 0x9300ffc3fc07f079 0x39300ffc3fc07f07

def z158 : W := mkw 0x2553ceebad3fbd34 0xd2553ceebad3fbd3 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z159 : W := mkw 0x21a6400002620000 0x021a640000262000 0x0007000000780000 0x0000700000078000

def z160 : W := mkw 0x082f7cb568000000 0x0082f7cb56800000 0xf0bffffffc000000 0xff0bffffffc00000

def z161 : W := mkw 0x40ac300002c04000 0x040ac300002c0400 0x0438000003800000 0x4043800000380000

def z162 : W := mkw 0xe3ffffeffffffdf6 0x7e3ffffeffffffdf 0xffffffffffffffff 0xffffffffffffffff

def z163 : W := mkw 0x1f3cb11e50000000 0x01f3cb11e5000000 0xf0b8e1fffc000000 0xef0b8e1fffc00000

def z164 : W := mkw 0xe3ffffe12bff7824 0x7e3ffffe12bff782 0x8effffc003fff008 0xf8effffc003fff00

def z165 : W := mkw 0x0000000ed40085d2 0x00000000ed40085d 0x7100003ffc000ff7 0x07100003ffc000ff

def z166 : W := mkw 0x08ad343462480a00 0x008ad343462480a0 0x6cff3e3c63f80f86 0xf6cff3e3c63f80f8

def z167 : W := mkw 0x4bbfffb462d86ae1 0x04bbfffb462d86ae 0xeffffffc63f87fff 0xfeffffffc63f87ff

def z168 : W := mkw 0x804000408585d5d2 0x0804000408585d5d 0x0f4000000387ffff 0x00f4000000387fff

def z169 : W := mkw 0x68ed3634e3feefe1 0xc68ed3634e3feefe 0x6fff3e3c63ffffff 0xf6fff3e3c63fffff

def z170 : W := mkw 0x1f3ffdbff8088f00 0xc1f3ffdbff8088f0 0xf0bffffffc000f86 0xff0bffffffc000f8

def z171 : W := mkw 0x00082004408040c0 0x000082004408040c 0x2438001c03800382 0x42438001c0380038

def z172 : W := mkw 0x00000e8028102024 0x100000e802810202 0x00001e0000000000 0x100001e000000000

def z173 : W := mkw 0xefffffffe3ffffe1 0xfefffffffe3ffffe 0xffffffffe3ffffff 0xfffffffffe3fffff

def z174 : W := mkw 0x00024ac08433b410 0x100024ac08433b41 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z175 : W := mkw 0x40ad362022d86820 0x040ad362022d8682 0x4fff3e2063f87c7d 0xf4fff3e2063f87c7

def z176 : W := mkw 0x0025003000000000 0x0002500300000000 0x60bf003c00000000 0xc60bf003c0000000

def z177 : W := mkw 0x48ad363462582a21 0x048ad363462582a2 0x60bf3e3c60780000 0xf60bf3e3c6078000

def z178 : W := mkw 0x1f3ffffffc3bbc34 0x51f3ffffffc3bbc3 0xfbfffffffc7ffc7d 0xffbfffffffc7ffc7

def z179 : W := mkw 0x033ffda128000000 0x0033ffda12800000 0xd0bfffe3fc000000 0xfd0bfffe3fc00000

def z180 : W := mkw 0x0080000002480a00 0x00080000002480a0 0x0c40000003f80f86 0x00c40000003f80f8

def z181 : W := mkw 0x1f3cb11e50000000 0x01f3cb11e5000000 0x2038001c00000000 0x42038001c0000000

def z182 : W := mkw 0x1f3ffdbff82a8c00 0x41f3ffdbff82a8c0 0xf8fffffffc7f8c04 0xff8fffffffc7f8c0

def z183 : W := mkw 0x48083ec46c9170f5 0x148083ec46c9170f 0x83003fc07c007079 0x383003fc07c00707

def z184 : W := mkw 0xa352c9c18d279414 0x7a352c9c18d27941 0x9000c1c39c078000 0x09000c1c39c07800

def z185 : W := mkw 0x48a5163022582a21 0x048a5163022582a2 0x6cff1e3c03f80f86 0xd6cff1e3c03f80f8

def z186 : W := mkw 0x00034ee0203b3820 0x100034ee0203b382 0xcbc7ffe0607ffc7d 0xbcbc7ffe0607ffc7

def z187 : W := mkw 0x25f7c8fb8f6f9f14 0xd25f7c8fb8f6f9f1 0xfcffc1ff9fff8f86 0xcfcffc1ff9fff8f8

def z188 : W := mkw 0x8052c9cb9d279516 0x58052c9cb9d27951 0x9000c1c39c078000 0x09000c1c39c07800

def z189 : W := mkw 0x63a75ea12a7a2824 0x763a75ea12a7a282 0x00071e0000780000 0x100071e000078000

def z190 : W := mkw 0x9a58bdcefd85d5d2 0x09a58bdcefd85d5d 0xfff8ffffff87ffff 0xffff8ffffff87fff

def z191 : W := mkw 0x00034ee12c113034 0x100034ee12c11303 0xd387ffe3fc007079 0xbd387ffe3fc00707

def z192 : W := mkw 0x804000408585d5d2 0x0804000408585d5d 0xdfc0e1e3ff87ffff 0xadfc0e1e3ff87fff

def z193 : W := mkw 0x4080024086fbfef5 0x54080024086fbfef 0x0f40000003ffffff 0x00f40000003fffff

def z194 : W := mkw 0xe3d2cbc003f77000 0x3e3d2cbc003f7700 0x8e40c1c003fff008 0x08e40c1c003fff00

def z195 : W := mkw 0x20d0800a836e8f00 0xc20d0800a836e8f0 0x7cf8c03f83ff8f86 0xc7cf8c03f83ff8f8

def z196 : W := mkw 0xfffffffffbffff00 0xffffffffffbffff0 0xfeffffffffffff8e 0xffeffffffffffff8

def z197 : W := mkw 0x1a001c8028000000 0x01a001c802800000 0x00001e0000000000 0x100001e000000000

def z198 : W := mkw 0x04a5003b82488f00 0xc04a5003b82488f0 0x7cff003f83f80f86 0xc7cff003f83f80f8

def z199 : W := mkw 0x25f4801a83448700 0x825f4801a8344870 0x7cf8c03f83878f86 0xc7cf8c03f83878f8

def z200 : W := mkw 0xe0d8a34003f77000 0x3e0d8a34003f7700 0x8ef8e1c003fff008 0xe8ef8e1c003fff00

def z201 : W := mkw 0x0000000084088c34 0x40000000084088c3 0x0100000000000c75 0x00100000000000c7

def z202 : W := mkw 0x25f7c27b877fbf34 0xd25f7c27b877fbf3 0x7fffc03f83ffffff 0xc7fffc03f83fffff

def z203 : W := mkw 0x0001002000080800 0x0000100200008080 0x48c7002000780c04 0x848c7002000780c0

def z204 : W := mkw 0x00034ea1283a2824 0x500034ea1283a282 0x00071e0000780000 0x100071e000078000

def z205 : W := mkw 0xc8ed3674e7ddfff3 0x0c8ed3674e7ddfff 0x6fff3e3c63ffffff 0xf6fff3e3c63fffff

def z206 : W := mkw 0x8058a14e518551c2 0x08058a14e518551c 0xaef8e1dc0387f38a 0xeaef8e1dc0387f38

def z207 : W := mkw 0x00000ac000113000 0x100000ac00011300 0x82003fc000007008 0x382003fc00000700

def z208 : W := mkw 0xc2083bc4549170d2 0x3c2083bc4549170d 0x83003fc07c007079 0x383003fc07c00707

def z209 : W := mkw 0x25a4001002400200 0x825a400100240020 0x0000000000000000 0x0000000000000000

def z210 : W := mkw 0xc20a7bc000b37000 0x3c20a7bc000b3700 0x8ac7ffc0007ff008 0xb8ac7ffc0007ff00

def z211 : W := mkw 0x00082044c481d4d0 0x000082044c481d4d 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z212 : W := mkw 0x1f37ddbb38000000 0x01f37ddbb3800000 0x9007dfc39c000000 0x19007dfc39c00000

def z213 : W := mkw 0xe3f6dbc003773000 0x3e3f6dbc00377300 0x8007dfc0007f8000 0x18007dfc0007f800

def z214 : W := mkw 0x00034eeffc3bbdf6 0x500034eeffc3bbdf 0xfbc7fffffc7fffff 0xbfbc7fffffc7ffff

def z215 : W := mkw 0x1f3ffdfffc239414 0x51f3ffdfffc23941 0xf0bffffffc078000 0xff0bffffffc07800

def z216 : W := mkw 0xcaad3ff462d97ae1 0x3caad3ff462d97ae 0xefff3ffc63f87fff 0xfefff3ffc63f87ff

def z217 : W := mkw 0x40ac320442d060c0 0x040ac320442d060c 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z218 : W := mkw 0x3ffcb11e53440300 0x83ffcb11e5344030 0x2438001c03800382 0x42438001c0380038

def z219 : W := mkw 0x63f6da8003762000 0x363f6da800376200 0x0cffde0003ff8000 0xd0cffde0003ff800

def z220 : W := mkw 0x1a0b7fe5fc3bbc34 0x51a0b7fe5fc3bbc3 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z221 : W := mkw 0x00000000008040c0 0x000000000008040c 0x0f40000003807fff 0x00f40000003807ff

def z222 : W := mkw 0x0537ccbb28000000 0x00537ccbb2800000 0xf0bffffffc000000 0xff0bffffffc00000

def z223 : W := mkw 0x0000024000333000 0x1000002400033300 0x0a400000007ff008 0x00a400000007ff00

def z224 : W := mkw 0x0809243460884ae1 0x00809243460884ae 0x6ff8203c63807fff 0xe6ff8203c63807ff

def z225 : W := mkw 0x0002488000000000 0x0000248800000000 0x8087ffc000000000 0xb8087ffc00000000

def z226 : W := mkw 0xe3ffffe12bf77000 0x3e3ffffe12bf7700 0xdeffffe3fffff008 0xfdeffffe3fffff00

def z227 : W := mkw 0x8058a10e518441c2 0x08058a10e518441c 0xf4b8e1ffff800382 0xef4b8e1ffff80038

def z228 : W := mkw 0xe0c0024087fffc34 0x7e0c0024087fffc3 0x0f40000003fffc7d 0x00f40000003fffc7

def z229 : W := mkw 0x80000040048150d2 0x080000040048150d 0x0300000000007079 0x0030000000000707

def z230 : W := mkw 0x1f1afd8f78000000 0x01f1afd8f7800000 0x9000ffc3fc000000 0x39000ffc3fc00000

def z231 : W := mkw 0x21f7c030036e0a00 0x021f7c030036e0a0 0x6cffc03c03ff8f86 0xc6cffc03c03ff8f8

def z232 : W := mkw 0xe3fef98003c44000 0x2e3fef98003c4400 0x84bfffc003800000 0xf84bfffc00380000

def z233 : W := mkw 0x1f3fffff78333000 0x11f3fffff7833300 0xfafffffffc7ff008 0xffafffffffc7ff00

def z234 : W := mkw 0x0401003b80088f00 0xc0401003b80088f0 0x7000003f80000f86 0x07000003f80000f8

def z235 : W := mkw 0x8008214000815000 0x0800821400081500 0x820021c000007008 0x2820021c00000700

def z236 : W := mkw 0x9f7cb15ed585d5d2 0x09f7cb15ed585d5d 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z237 : W := mkw 0x8058a1408585d410 0x08058a1408585d41 0xdff8e1e3ff87fc7d 0xedff8e1e3ff87fc7

def z238 : W := mkw 0x1737c9bb18000000 0x01737c9bb1800000 0xf0bfc1ff9c000000 0xcf0bfc1ff9c00000

def z239 : W := mkw 0x63ae7a8002f26000 0x363ae7a8002f2600 0x0eff3e0003f87008 0xf0eff3e0003f8700

def z240 : W := mkw 0x0000004084019410 0x0000000408401941 0xdbc0e1e3fc07fc7d 0xadbc0e1e3fc07fc7

def z241 : W := mkw 0x0008200440000000 0x0000820044000000 0x60b8203c60000000 0xe60b8203c6000000

def z242 : W := mkw 0x6dfcb01e43c443c1 0x86dfcb01e43c443c 0x2438001c03800382 0x42438001c0380038

def z243 : W := mkw 0x2152c00001260000 0x02152c0000126000 0x0000c00000078000 0x00000c0000007800

def z244 : W := mkw 0xa3f6c9c003671000 0x3a3f6c9c00367100 0x8cffc1c003ff8000 0xc8cffc1c003ff800

def z245 : W := mkw 0x0008200ed480c5d2 0x00008200ed480c5d 0x7ff8203fff807fff 0xe7ff8203fff807ff

def z246 : W := mkw 0x0002400000220000 0x0000240000022000 0x08c7c000007f8000 0x808c7c000007f800

def z247 : W := mkw 0xedfff77ff7fffff3 0xcedfff77ff7fffff 0xffffffffffffffff 0xffffffffffffffff

def z248 : W := mkw 0x1c01043ffc088c34 0x41c01043ffc088c3 0x7100003ffc000c75 0x07100003ffc000c7

def z249 : W := mkw 0x00a5063022582a20 0x000a5063022582a2 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z250 : W := mkw 0x5fbffdbf7ac042c1 0x05fbffdbf7ac042c 0xf4bfffffff800382 0xff4bfffffff80038

def z251 : W := mkw 0x0008210450000000 0x0000821045000000 0x800021c07c000000 0x2800021c07c00000

def z252 : W := mkw 0x837ef9c001855000 0x0837ef9c00185500 0x8effffc00387f008 0xf8effffc00387f00

def z253 : W := mkw 0x00000000840085d2 0x000000000840085d 0x0100000000000ff7 0x00100000000000ff

def z254 : W := mkw 0x8058a14e51855000 0x08058a14e5185500 0xfef8e1ffff87f008 0xefef8e1ffff87f00

def z255 : W := mkw 0x00000200003a2824 0x500000200003a282 0x0000000000780000 0x0000000000078000

def z256 : W := mkw 0x25a74eb12a7a2a24 0xd25a74eb12a7a2a2 0x00071e0000780000 0x100071e000078000

def z257 : W := mkw 0xe3feffc02ff77034 0x3e3feffc02ff7703 0x8fffffc07ffff079 0xf8fffffc07ffff07

def z258 : W := mkw 0x1f3ffdbf78000000 0x01f3ffdbf7800000 0x203f1e1c00000000 0x5203f1e1c0000000

def z259 : W := mkw 0x25a74031826a8e00 0xc25a74031826a8e0 0x58c7c023807f8c04 0x858c7c023807f8c0

def z260 : W := mkw 0x48ad3674e6d9fef1 0x048ad3674e6d9fef 0xffffffffffffffff 0xffffffffffffffff

def z261 : W := mkw 0x1c034cbf78000000 0x01c034cbf7800000 0xf087fffffc000000 0xbf087fffffc00000

def z262 : W := mkw 0x8040004001855000 0x0804000400185500 0x0e4000000387f008 0x00e4000000387f00

def z263 : W := mkw 0x3fbffdbf7a6a0a00 0xc3fbffdbf7a6a0a0 0xf0bffffffc780000 0xff0bffffffc78000

def z264 : W := mkw 0xe3fefbc443f770c0 0x3e3fefbc443f770c 0xeffffffc63ffffff 0xfeffffffc63fffff

def z265 : W := mkw 0x00034021002a0800 0x400034021002a080 0x0007000000780000 0x0000700000078000

def z266 : W := mkw 0x80082104508040c2 0x080082104508040c 0x0000000000000000 0x0000000000000000

def z267 : W := mkw 0x08010435ec088ef5 0x408010435ec088ef 0x7100003ffc000ff7 0x07100003ffc000ff

def z268 : W := mkw 0xe8ed367463ff7ae1 0x3e8ed367463ff7ae 0x6fff3e3c63ffffff 0xf6fff3e3c63fffff

def z269 : W := mkw 0x0401003fd4088fd2 0xc0401003fd4088fd 0x7100003ffc000ff7 0x07100003ffc000ff

def z270 : W := mkw 0x00034421ac2a8c34 0x400034421ac2a8c3 0x59c7c023fc7f8c75 0x859c7c023fc7f8c7

def z271 : W := mkw 0x1d37c43f78000000 0x01d37c43f7800000 0x70bfc03ffc000000 0xc70bfc03ffc00000

def z272 : W := mkw 0x48ac321442d86ae1 0x048ac321442d86ae 0x2f78001c03f87fff 0x42f78001c03f87ff

def z273 : W := mkw 0x8058afcefd95f5f6 0x18058afcefd95f5f 0xfff8ffffff87ffff 0xffff8ffffff87fff

def z274 : W := mkw 0xe3ae7bc002f37000 0x3e3ae7bc002f3700 0x82073fc000787008 0x382073fc00078700

def z275 : W := mkw 0x6dfdb63e63dc6be1 0x86dfdb63e63dc6be 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z276 : W := mkw 0xe3fefbc18ff7f414 0x7e3fefbc18ff7f41 0x9effffc39ffff008 0xf9effffc39ffff00

def z277 : W := mkw 0x0825143020000000 0x0082514302000000 0x00071e0000000000 0x100071e000000000

def z278 : W := mkw 0x0000000000000000 0x0000000000000000 0x6cf8003c03800f86 0xc6cf8003c03800f8

def z279 : W := mkw 0x08000404600000e1 0x008000404600000e 0x0100000060000071 0x0010000006000007

def z280 : W := mkw 0xe7fefbda03f77300 0xbe7fefbda03f7730 0xaeffffdc03fff38a 0xfaeffffdc03fff38

def z281 : W := mkw 0x820009c000011000 0x3820009c00001100 0x800001c000000000 0x0800001c00000000

def z282 : W := mkw 0xe0c0024087f7f5d2 0x3e0c0024087f7f5d 0x0f40000003ffffff 0x00f40000003fffff

def z283 : W := mkw 0x0312c98000000000 0x00312c9800000000 0x8000c1c000000000 0x08000c1c00000000

def z284 : W := mkw 0x6da75631227a2a21 0xc6da75631227a2a2 0x00071e0000780000 0x100071e000078000

def z285 : W := mkw 0x08000014400002c1 0x008000014400002c 0x2000001c00000382 0x02000001c0000038

def z286 : W := mkw 0x5aad3fb47ad86ae1 0x05aad3fb47ad86ae 0xefff3ffc7ff87fff 0xfefff3ffc7ff87ff

def z287 : W := mkw 0x00082004408040c0 0x000082004408040c 0x0300200060007079 0x2030020006000707

def z288 : W := mkw 0x1f3fffbf783a2824 0x51f3fffbf783a282 0xf0bffffffc780000 0xff0bffffffc78000

def z289 : W := mkw 0x0040000081048500 0x0004000008104850 0x0c40000003878f86 0x00c40000003878f8

def z290 : W := mkw 0x00000004540000d2 0x000000004540000d 0x010000007c000071 0x0010000007c00007

def z291 : W := mkw 0x25f5803b834c8f00 0xc25f5803b834c8f0 0x7438003f83800f86 0x47438003f83800f8

def z292 : W := mkw 0x00034ea1283a2824 0x500034ea1283a282 0xd087ffe3fc780000 0xbd087ffe3fc78000

def z293 : W := mkw 0x171ae98f58000000 0x0171ae98f5800000 0xf0b8e1fffc000000 0xef0b8e1fffc00000

def z294 : W := mkw 0xe3fefbc087fffc34 0x7e3fefbc087fffc3 0x8fffffc003fffc7d 0xf8fffffc003fffc7

def z295 : W := mkw 0x48af7ef462fb7ae1 0x148af7ef462fb7ae 0xeffffffc63ffffff 0xfeffffffc63fffff

def z296 : W := mkw 0x173ef98b18000000 0x0173ef98b1800000 0x90bfffc39c000000 0xf90bfffc39c00000

def z297 : W := mkw 0x0001042128000000 0x0000104212800000 0x50000023fc000000 0x050000023fc00000

def z298 : W := mkw 0x25f7c03b03440300 0x825f7c03b0344030 0x74bfc03f83800382 0xc74bfc03f8380038

def z299 : W := mkw 0x0208398000000000 0x0020839800000000 0x80003fc000000000 0x380003fc00000000

def z300 : W := mkw 0x1c01043f78080ae1 0x01c01043f78080ae 0x7100003ffc000ff7 0x07100003ffc000ff

def z301 : W := mkw 0x48ad3635eed8eef5 0x448ad3635eed8eef 0x7fff3e3ffff87fff 0xf7fff3e3ffff87ff

def z302 : W := mkw 0xf7fefbcb1bf77000 0x3f7fefbcb1bf7700 0x9effffc39ffff008 0xf9effffc39ffff00

def z303 : W := mkw 0x00a5003002480a00 0x000a5003002480a0 0x0007000000780000 0x0000700000078000

def z304 : W := mkw 0xe7fcb11a03c44300 0xae7fcb11a03c4430 0x2438001c03800382 0x42438001c0380038

def z305 : W := mkw 0x25f7ccbbab6e8f00 0xc25f7ccbbab6e8f0 0xfcffffffffff8f86 0xffcffffffffff8f8

def z306 : W := mkw 0x0537c03b802a8c00 0x40537c03b802a8c0 0x78ffc03f807f8c04 0xc78ffc03f807f8c0

def z307 : W := mkw 0x082c301440000000 0x0082c30144000000 0x2038001c00000000 0x42038001c0000000

def z308 : W := mkw 0x1f24101000000000 0x01f2410100000000 0x0000000000000000 0x0000000000000000

def z309 : W := mkw 0x000248c18c239414 0x5000248c18c23941 0x9000c1c39c078000 0x09000c1c39c07800

def z310 : W := mkw 0x0801063460182ae1 0x00801063460182ae 0x6bc73e3c60787fff 0xb6bc73e3c60787ff

def z311 : W := mkw 0xa352c9ca95279512 0x3a352c9ca9527951 0x9000c1c39c078000 0x09000c1c39c07800

def z312 : W := mkw 0x033cb10000000000 0x0033cb1000000000 0x0038000000000000 0x4003800000000000

def z313 : W := mkw 0xa352cbc001373000 0x3a352cbc00137300 0x8ac7ffc0007ff008 0xb8ac7ffc0007ff00

def z314 : W := mkw 0xbffffdffffefdfd2 0xcbffffdffffefdfd 0xffffffffffffffff 0xffffffffffffffff

def z315 : W := mkw 0x40a5023002d86ae1 0x040a5023002d86ae 0x6fff003c03f87fff 0xc6fff003c03f87ff

def z316 : W := mkw 0xe3e65ac003f77000 0x3e3e65ac003f7700 0x0e471e0003fff008 0x10e471e0003fff00

def z317 : W := mkw 0x082d343460080ae1 0x0082d343460080ae 0x61bf3e3c60000ff7 0xf61bf3e3c60000ff

def z318 : W := mkw 0xc0fcb34003d57000 0x0c0fcb34003d5700 0x8effffc003fff008 0xf8effffc003fff00

def z319 : W := mkw 0xebfeffc463f770e1 0x3ebfeffc463f770e 0x8fffffc063fff079 0xf8fffffc063fff07

def z320 : W := mkw 0x20c0000003440300 0x820c000000344030 0x0400000003800382 0x0040000000380038

def z321 : W := mkw 0x0018a14ed4019410 0x00018a14ed401941 0xfbf8e1fffc07fc7d 0xefbf8e1fffc07fc7

def z322 : W := mkw 0x00024ac18c3bbc34 0x500024ac18c3bbc3 0x9b40c1c39c7ffc7d 0x09b40c1c39c7ffc7

def z323 : W := mkw 0x00a4000002400000 0x000a400000240000 0x0cff000003f80000 0xc0cff000003f8000

def z324 : W := mkw 0x1f37dcbb28000000 0x01f37dcbb2800000 0x70bfde3f80000000 0xd70bfde3f8000000

def z325 : W := mkw 0x8053cfebbd3fbd36 0x58053cfebbd3fbd3 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z326 : W := mkw 0x48ad363462d86ae1 0x048ad363462d86ae 0x243f1e1c03f80382 0x5243f1e1c03f8038

def z327 : W := mkw 0x8058a14a9585d512 0x08058a14a9585d51 0x9ef8e1c39f87f008 0xe9ef8e1c39f87f00

def z328 : W := mkw 0x0050804a85059510 0x00050804a8505951 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z329 : W := mkw 0xa5ffe13fd3eecfc2 0xca5ffe13fd3eecfc 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z330 : W := mkw 0x21f6c000836e8f00 0xc21f6c000836e8f0 0x0cffc00003ff8f86 0xc0cffc00003ff8f8

def z331 : W := mkw 0x0808340460000000 0x0080834046000000 0x00003e0060000000 0x300003e006000000

def z332 : W := mkw 0xa5fca11e53c443c2 0x8a5fca11e53c443c 0x2438001c03800382 0x42438001c0380038

def z333 : W := mkw 0x1f3ffdbffc0085d2 0x01f3ffdbffc0085d 0xf1bffffffc000ff7 0xff1bffffffc000ff

def z334 : W := mkw 0x082d363460182820 0x0082d36346018282 0x6bff3e3c60787c7d 0xf6bff3e3c60787c7

def z335 : W := mkw 0xfbfeffc47bf77000 0x3fbfeffc47bf7700 0x8effffc07ffff008 0xf8effffc07ffff00

def z336 : W := mkw 0x20c0000003660000 0x020c000000366000 0x0c40000003ff8000 0x00c40000003ff800

def z337 : W := mkw 0x3df7c43ffb6e8f00 0xc3df7c43ffb6e8f0 0x7cffc03fffff8f86 0xc7cffc03fffff8f8

def z338 : W := mkw 0xe0d8a34ed7f7f5d2 0x3e0d8a34ed7f7f5d 0xfff8e1ffffffffff 0xefff8e1fffffffff

def z339 : W := mkw 0x083db53e70000000 0x0083db53e7000000 0xf0bffffffc000000 0xff0bffffffc00000

def z340 : W := mkw 0x0000020000102000 0x0000002000010200 0x0ac73e0000787008 0xb0ac73e000078700

def z341 : W := mkw 0x1f3ef99e50000000 0x01f3ef99e5000000 0xa0bfffdc00000000 0xfa0bfffdc0000000

def z342 : W := mkw 0x8859a57ef58ddff3 0x08859a57ef58ddff 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z343 : W := mkw 0xfffffffffffffc34 0x7fffffffffffffc3 0xfffffffffffffc7d 0xffffffffffffffc7

def z344 : W := mkw 0x4088220442d86ae1 0x04088220442d86ae 0x6ff8203c63f87fff 0xe6ff8203c63f87ff

def z345 : W := mkw 0x00034ce1ac2b9c34 0x500034ce1ac2b9c3 0xd100c1e3fc078c75 0x0d100c1e3fc078c7

def z346 : W := mkw 0x8050810a11040102 0x08050810a1104010 0x0000000000000000 0x0000000000000000

def z347 : W := mkw 0x25f7c03b036e0b00 0xc25f7c03b036e0b0 0x243f001c03f80382 0x4243f001c03f8038

def z348 : W := mkw 0x0010800a00000000 0x00010800a0000000 0x70b8c03f80000000 0xc70b8c03f8000000

def z349 : W := mkw 0x8050814a95059512 0x08050814a9505951 0xfcf8c1ff9f878f86 0xcfcf8c1ff9f878f8

def z350 : W := mkw 0xe3fefbca83f7f500 0x3e3fefbca83f7f50 0xfeffffff83ffff8e 0xffeffffff83ffff8

def z351 : W := mkw 0x21f7cee1af7fbc34 0x521f7cee1af7fbc3 0xdfffffe3fffffc7d 0xfdfffffe3fffffc7

def z352 : W := mkw 0xe3fcb34003f77000 0x3e3fcb34003f7700 0x0e78000003fff008 0x40e78000003fff00

def z353 : W := mkw 0xc8fcb15ed7c5d7d3 0x0c8fcb15ed7c5d7d 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z354 : W := mkw 0x25f7cebbab7eaf24 0xd25f7cebbab7eaf2 0x7cffde3f83ff8f86 0xd7cffde3f83ff8f8

def z355 : W := mkw 0x1f3ffdbffc088c34 0x41f3ffdbffc088c3 0xf1bffffffc000c75 0xff1bffffffc000c7

def z356 : W := mkw 0x0010810a10000000 0x00010810a1000000 0x9000c1c39c000000 0x09000c1c39c00000

def z357 : W := mkw 0x40a4120002502000 0x040a412000250200 0x00071e0000780000 0x100071e000078000

def z358 : W := mkw 0x0451803b810c8f00 0xc0451803b810c8f0 0x7cf8c03f83878f86 0xc7cf8c03f83878f8

def z359 : W := mkw 0x20c34021836e8f00 0xc20c34021836e8f0 0x5cc7c02383ff8f86 0x85cc7c02383ff8f8

def z360 : W := mkw 0x40ac320002d86ae1 0x040ac320002d86ae 0x0fff3e0003f87fff 0xf0fff3e0003f87ff

def z361 : W := mkw 0x4809363460986ae1 0x04809363460986ae 0x63003e3c60007fff 0x363003e3c60007ff

def z362 : W := mkw 0x5fbfffbf7a582a21 0x05fbfffbf7a582a2 0xf0bffffffc780000 0xff0bffffffc78000

def z363 : W := mkw 0x2df7c43fe36e8fe1 0xc2df7c43fe36e8fe 0x7dffc03fe3ff8ff7 0xc7dffc03fe3ff8ff

def z364 : W := mkw 0xe7fffbfb83ffff00 0xfe7fffbfb83ffff0 0xfeffffff83ffff8e 0xffeffffff83ffff8

def z365 : W := mkw 0x1f3ef99f58000000 0x01f3ef99f5800000 0xb038c1df9c000000 0x4b038c1df9c00000

def z366 : W := mkw 0x80082fc47c9170f6 0x180082fc47c9170f 0x83003fc07c007079 0x383003fc07c00707

def z367 : W := mkw 0x0401003b00000000 0x00401003b0000000 0x7000003f80000000 0x07000003f8000000

def z368 : W := mkw 0x4008320000906000 0x0400832000090600 0x02003e0000007008 0x302003e000000700

def z369 : W := mkw 0x0000004084019410 0x0000000408401941 0x9000c1c39c078000 0x09000c1c39c07800

def z370 : W := mkw 0xe3fcb30003d46000 0x2e3fcb30003d4600 0x0eff3e0003f87008 0xf0eff3e0003f8700

def z371 : W := mkw 0x5fa75eb12a582a21 0x05fa75eb12a582a2 0x00071e0000780000 0x100071e000078000

def z372 : W := mkw 0xc8ad377476d97af3 0x0c8ad377476d97af 0xefff3ffc7ff87fff 0xfefff3ffc7ff87ff

def z373 : W := mkw 0x3f7ffdbff9268500 0xc3f7ffdbff926850 0xf0bffffffc078000 0xff0bffffffc07800

def z374 : W := mkw 0x0050800a81048500 0x00050800a8104850 0x1000c00380078000 0x01000c0038007800

def z375 : W := mkw 0x887db57ef585d5d2 0x0887db57ef585d5d 0xffffffffff87ffff 0xfffffffffff87fff

def z376 : W := mkw 0x0000000e50000000 0x00000000e5000000 0x7000003ffc000000 0x07000003ffc00000

def z377 : W := mkw 0x5f3fffbf789060e1 0x05f3fffbf789060e 0xf3bffffffc007079 0xff3bffffffc00707

def z378 : W := mkw 0x48a75ef1ae7bbe35 0x548a75ef1ae7bbe3 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z379 : W := mkw 0x2550800a01040100 0x82550800a0104010 0x0000000000000000 0x0000000000000000

def z380 : W := mkw 0xdf3fffff78917000 0x3df3fffff7891700 0xf2bffffffc007008 0xff2bffffffc00700

def z381 : W := mkw 0x0537c03b80088f00 0xc0537c03b80088f0 0x70bfc03f80000f86 0xc70bfc03f80000f8

def z382 : W := mkw 0x1f275cb128000000 0x01f275cb12800000 0xd087ffe3fc000000 0xbd087ffe3fc00000

def z383 : W := mkw 0x00034261843bbc34 0x500034261843bbc3 0x5bc7c023807ffc7d 0x85bc7c023807ffc7

def z384 : W := mkw 0x837ef9ced585d5d2 0x0837ef9ced585d5d 0xffffffffff87ffff 0xfffffffffff87fff

def z385 : W := mkw 0x65fff23b83feef00 0xc65fff23b83feef0 0x7efffe3f83ffff8e 0xf7efffe3f83ffff8

def z386 : W := mkw 0x6080020002722000 0x3608002000272200 0x0000000000780000 0x0000000000078000

def z387 : W := mkw 0xa5ffeffffffffff6 0xda5ffeffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z388 : W := mkw 0x0537cefbac3bbc34 0x50537cefbac3bbc3 0xfbfffffffc7ffc7d 0xffbfffffffc7ffc7

def z389 : W := mkw 0x0000004084239414 0x5000000408423941 0x0000000000078000 0x0000000000007800

def z390 : W := mkw 0x21f6cac003773000 0x121f6cac00377300 0x8effffc003fff008 0xf8effffc003fff00

def z391 : W := mkw 0xe3fefbce53f77000 0x3e3fefbce53f7700 0xfefffffffffff008 0xffefffffffffff00

def z392 : W := mkw 0x48ac361462d062e1 0x048ac361462d062e 0x27383e1c638073fb 0x727383e1c638073f

def z393 : W := mkw 0x0000000000000000 0x0000000000000000 0xd080e1e3fc000000 0xad080e1e3fc00000

def z394 : W := mkw 0x482d3634609060e1 0x0482d3634609060e 0x63bf3e3c60007079 0xf63bf3e3c6000707

def z395 : W := mkw 0xe7fff13b83eecf00 0xee7fff13b83eecf0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z396 : W := mkw 0x80082144548150d2 0x080082144548150d 0xeff821fc7f807fff 0xeeff821fc7f807ff

def z397 : W := mkw 0x1f3ffdbf788040c0 0x01f3ffdbf788040c 0xffffffffff807fff 0xfffffffffff807ff

def z398 : W := mkw 0x2553c02b812e8d00 0xc2553c02b812e8d0 0x58c7c023807f8c04 0x858c7c023807f8c0

def z399 : W := mkw 0x0577c03b81048500 0x00577c03b8104850 0x7cffc03f83878f86 0xc7cffc03f83878f8

def z400 : W := mkw 0xc858b74ef595f5f3 0x0c858b74ef595f5f 0xfff8ffffff87ffff 0xffff8ffffff87fff

def z401 : W := mkw 0x1b3efd8478000000 0x01b3efd847800000 0x80bfffc07c000000 0xf80bfffc07c00000

def z402 : W := mkw 0x67f7dabb837eaf00 0xf67f7dabb837eaf0 0x7cffde3f83ff8f86 0xd7cffde3f83ff8f8

def z403 : W := mkw 0x0000060020102020 0x0000006002010202 0x03003e0060007079 0x303003e006000707

def z404 : W := mkw 0xc8fdb73e73dc6be3 0x0c8fdb73e73dc6be 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z405 : W := mkw 0x3ff7dcbbab6e8f00 0xc3ff7dcbbab6e8f0 0x7cffde3f83ff8f86 0xd7cffde3f83ff8f8

def z406 : W := mkw 0xe5f7c27b83ffff00 0xfe5f7c27b83ffff0 0x7effc03f83ffff8e 0xc7effc03f83ffff8

def z407 : W := mkw 0x80482144d585d5d2 0x080482144d585d5d 0x8f4021c07f87ffff 0x28f4021c07f87fff

def z408 : W := mkw 0x6dfffeffeffffff5 0xd6dfffeffeffffff 0xffffffffffffffff 0xffffffffffffffff

def z409 : W := mkw 0x8058a1408585d5d2 0x08058a1408585d5d 0x8ff8e1c00387ffff 0xe8ff8e1c00387fff

def z410 : W := mkw 0x1f2f7cb568000000 0x01f2f7cb56800000 0x60bf3e3c60000000 0xf60bf3e3c6000000

def z411 : W := mkw 0x1a0b7da578000000 0x01a0b7da57800000 0xd087ffe3fc000000 0xbd087ffe3fc00000

def z412 : W := mkw 0x3ffffdbf7b440300 0x83ffffdbf7b44030 0xf4bfffffff800382 0xff4bfffffff80038

def z413 : W := mkw 0x0400001a00000300 0x80400001a0000030 0x2000001c00000382 0x02000001c0000038

def z414 : W := mkw 0x8018a14e548150d2 0x08018a14e548150d 0xf3b8e1fffc007079 0xef3b8e1fffc00707

def z415 : W := mkw 0x1c01043ffc0085d2 0x01c01043ffc0085d 0x7100003ffc000ff7 0x07100003ffc000ff

def z416 : W := mkw 0x1f2f7db578000000 0x01f2f7db57800000 0x80073fc07c000000 0x380073fc07c00000

def z417 : W := mkw 0x00a4001002400200 0x000a400100240020 0x2438001c03800382 0x42438001c0380038

def z418 : W := mkw 0xe3fcb14003c55000 0x2e3fcb14003c5500 0x8ef8e1c00387f008 0xe8ef8e1c00387f00

def z419 : W := mkw 0xe3fffbf003ff7a00 0x3e3fffbf003ff7a0 0xeefffffc03ffff8e 0xfeefffffc03ffff8

def z420 : W := mkw 0x4dbff63f62d86ae1 0x04dbff63f62d86ae 0x7ffffe3fe3f87fff 0xf7ffffe3fe3f87ff

def z421 : W := mkw 0x3fa75cb12a6a0a00 0xc3fa75cb12a6a0a0 0x00071e0000780000 0x100071e000078000

def z422 : W := mkw 0x000248c18c239414 0x5000248c18c23941 0xdbc0e1e3fc07fc7d 0xadbc0e1e3fc07fc7

def z423 : W := mkw 0x2552c00b81268500 0xc2552c00b8126850 0x7cf8c03f83878f86 0xc7cf8c03f83878f8

def z424 : W := mkw 0x2302488000220000 0x3230248800022000 0x0000000000000000 0x0000000000000000

def z425 : W := mkw 0x1702488108000000 0x0170248810800000 0x0000000000000000 0x0000000000000000

def z426 : W := mkw 0x40834ee1aefbfef5 0x540834ee1aefbfef 0xdfc7ffe3ffffffff 0xbdfc7ffe3fffffff

def z427 : W := mkw 0x8058a14ed585d5d2 0x08058a14ed585d5d 0x9300e1c3fc07f079 0x29300e1c3fc07f07

def z428 : W := mkw 0x48083604609060e1 0x048083604609060e 0x6ff83e3c63807fff 0xf6ff83e3c63807ff

def z429 : W := mkw 0x800b6fe5fcbbfcf6 0x5800b6fe5fcbbfcf 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z430 : W := mkw 0x0001042ffc088df6 0x40001042ffc088df 0x7100003ffc000ff7 0x07100003ffc000ff

def z431 : W := mkw 0x2502400100220000 0xc250240010022000 0x0000000000000000 0x0000000000000000

def z432 : W := mkw 0xa752c9cb81279500 0xfa752c9cb8127950 0x9000c1c380078000 0x09000c1c38007800

def z433 : W := mkw 0xe3fefbc083ffff00 0xfe3fefbc083ffff0 0x8effffc003ffff8e 0xf8effffc003ffff8

def z434 : W := mkw 0x63befb8002722000 0x363befb800272200 0x80bfffc000780000 0xf80bfffc00078000

def z435 : W := mkw 0xb752c9cb19271000 0x3b752c9cb1927100 0x9000c1c39c078000 0x09000c1c39c07800

def z436 : W := mkw 0x25f6c00b83668500 0xc25f6c00b8366850 0x1cffc00383ff8000 0xc1cffc00383ff800

def z437 : W := mkw 0x7fbfffbf7a722000 0x37fbfffbf7a72200 0xf0bffffffc780000 0xff0bffffffc78000

def z438 : W := mkw 0x00034ca1ac088c34 0x400034ca1ac088c3 0xd187ffe3fc000c75 0xbd187ffe3fc000c7

def z439 : W := mkw 0x0401003100080a00 0xc0401003100080a0 0x0000000000000000 0x0000000000000000

def z440 : W := mkw 0xe3fefbca97f7f512 0x3e3fefbca97f7f51 0x9effffc39ffff008 0xf9effffc39ffff00

def z441 : W := mkw 0xe0c24ac003f77000 0x3e0c24ac003f7700 0x8ec7ffc003fff008 0xb8ec7ffc003fff00

def z442 : W := mkw 0x0000000080008400 0x0000000008000840 0x58c0c02380078c04 0x858c0c02380078c0

def z443 : W := mkw 0x48ad303442c84ac1 0x048ad303442c84ac 0x6cff003c03f80f86 0xc6cff003c03f80f8

def z444 : W := mkw 0x9f7ffdbf798441c2 0x09f7ffdbf798441c 0xf4bfffffff800382 0xff4bfffffff80038

def z445 : W := mkw 0x8040024085bffdf6 0x58040024085bffdf 0x0f40000003ffffff 0x00f40000003fffff

def z446 : W := mkw 0x7fa75eb12a722000 0x37fa75eb12a72200 0x00071e0000780000 0x100071e000078000

def z447 : W := mkw 0x0000004000011000 0x0000000400001100 0x8ac0e1c00007f008 0xa8ac0e1c00007f00

def z448 : W := mkw 0x001bedaf78000000 0x0001bedaf7800000 0xf0bffffffc000000 0xff0bffffffc00000

def z449 : W := mkw 0x00024a8000322000 0x100024a800032200 0x00071e0000780000 0x100071e000078000

def z450 : W := mkw 0x00034ee1ac3bbc34 0x500034ee1ac3bbc3 0x9007dfc39c7f8000 0x19007dfc39c7f800

def z451 : W := mkw 0xc8fcb11e53c443c3 0x0c8fcb11e53c443c 0x2438001c03800382 0x42438001c0380038

def z452 : W := mkw 0x8050814ed50595d2 0x08050814ed50595d 0xf100c1fffc078ff7 0x0f100c1fffc078ff

def z453 : W := mkw 0xfffefbde53f77000 0x3fffefbde53f7700 0xaeffffdc03fff008 0xfaeffffdc03fff00

def z454 : W := mkw 0x25ffe13fd36e8f00 0xc25ffe13fd36e8f0 0xfcffe1ffffff8f86 0xefcffe1ffffff8f8

def z455 : W := mkw 0x8050814001051000 0x0805081400105100 0x8000c1c000078000 0x08000c1c00007800

def z456 : W := mkw 0x0001002180088c00 0x40001002180088c0 0x5000002380000c04 0x05000002380000c0

def z457 : W := mkw 0x0050800001040000 0x0005080000104000 0x0cf8c00003878000 0xc0cf8c0000387800

def z458 : W := mkw 0x8459a17fd58ddfd2 0xc8459a17fd58ddfd 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z459 : W := mkw 0x4080020002582a21 0x04080020002582a2 0x0000000000780000 0x0000000000078000

def z460 : W := mkw 0xc258bbc001957000 0x3c258bbc00195700 0x8ef8ffc00387f008 0xf8ef8ffc00387f00

def z461 : W := mkw 0x48ad3ef46ed97af5 0x148ad3ef46ed97af 0xefff3ffc7ff87fff 0xfefff3ffc7ff87ff

def z462 : W := mkw 0xa5f7c07b87efdfd2 0xca5f7c07b87efdfd 0x7fffc03f83ffffff 0xc7fffc03f83fffff

def z463 : W := mkw 0x0002488108000000 0x0000248810800000 0x9000c1c39c000000 0x09000c1c39c00000

def z464 : W := mkw 0x65f7c23b83feefe1 0xc65f7c23b83feefe 0x7fffc03f83ffffff 0xc7fffc03f83fffff

def z465 : W := mkw 0xa0d8a14ed7efdfd2 0xca0d8a14ed7efdfd 0xfff8e1ffffffffff 0xefff8e1fffffffff

def z466 : W := mkw 0x1c2d343f78000000 0x01c2d343f7800000 0x70bf3e3ffc000000 0xf70bf3e3ffc00000

def z467 : W := mkw 0xe3fef10003e64000 0x2e3fef10003e6400 0x0cffc00003ff8000 0xc0cffc00003ff800

def z468 : W := mkw 0x0136c00000000000 0x00136c0000000000 0x00bfc00000000000 0xc00bfc0000000000

def z469 : W := mkw 0xe1f6c24003f77000 0x3e1f6c24003f7700 0x0effc00003fff008 0xc0effc00003fff00

def z470 : W := mkw 0x1a08310450000000 0x01a0831045000000 0x0000000000000000 0x0000000000000000

def z471 : W := mkw 0x2040000081268500 0xc204000008126850 0x0000000000078000 0x0000000000007800

def z472 : W := mkw 0x80434ee1adbffdf6 0x580434ee1adbffdf 0xdfc7ffe3ffffffff 0xbdfc7ffe3fffffff

def z473 : W := mkw 0x1a18bd8e78000000 0x01a18bd8e7800000 0xf0b8fffffc000000 0xff0b8fffffc00000

def z474 : W := mkw 0xa35ae9c001a75000 0x3a35ae9c001a7500 0x8ef8e1c00387f008 0xe8ef8e1c00387f00

def z475 : W := mkw 0x0002488108220004 0x5000248810822000 0x0000000000000000 0x0000000000000000

def z476 : W := mkw 0x25f7c07b876f9f10 0xc25f7c07b876f9f1 0xffffe1ffffffffff 0xeffffe1fffffffff

def z477 : W := mkw 0x1400000b18000000 0x01400000b1800000 0x100000039c000000 0x0100000039c00000

def z478 : W := mkw 0x0000020000182820 0x0000002000018282 0x0b40000000787c7d 0x00b40000000787c7

def z479 : W := mkw 0x0002400180228400 0x4000240018022840 0x1000c00380078000 0x01000c0038007800

def z480 : W := mkw 0x0527403100000000 0x0052740310000000 0x0007000000000000 0x0000700000000000

def z481 : W := mkw 0x05b7c03b02480a00 0x005b7c03b02480a0 0x7cffc03f83f80f86 0xc7cffc03f83f80f8

def z482 : W := mkw 0xebfffff5effffef5 0x7ebfffff5effffef 0xffffffffffffffff 0xffffffffffffffff

def z483 : W := mkw 0x0018a10ed40085d2 0x00018a10ed40085d 0xf1b8e1fffc000ff7 0xef1b8e1fffc000ff

def z484 : W := mkw 0x2552c8cb8d279514 0xd2552c8cb8d27951 0x9000c1c39c078000 0x09000c1c39c07800

def z485 : W := mkw 0x9f3ffdff7c8150d2 0x09f3ffdff7c8150d 0xf3bffffffc007079 0xff3bffffffc00707

def z486 : W := mkw 0x25d2c00b836e8f00 0xc25d2c00b836e8f0 0x1c40c00383ff8f86 0x01c40c00383ff8f8

def z487 : W := mkw 0x25f7c03b03660000 0x025f7c03b0366000 0x7cffc03f83ff8000 0xc7cffc03f83ff800

def z488 : W := mkw 0x48ad363462d06000 0x048ad363462d0600 0x6eff3e3c63f87008 0xf6eff3e3c63f8700

def z489 : W := mkw 0x033ef98e50000000 0x0033ef98e5000000 0xf0bffffffc000000 0xff0bffffffc00000

def z490 : W := mkw 0x8058a34ed5bffdf6 0x58058a34ed5bffdf 0xfff8e1ffffffffff 0xefff8e1fffffffff

def z491 : W := mkw 0xe3fcbbc003d57000 0x3e3fcbbc003d5700 0x86383fc003807008 0x786383fc00380700

def z492 : W := mkw 0x25f5803a034c0b00 0x825f5803a034c0b0 0x6cff003c03f80f86 0xc6cff003c03f80f8

def z493 : W := mkw 0x80400000018441c2 0x080400000018441c 0x0400000003800382 0x0040000000380038

def z494 : W := mkw 0x48ac301442c042c1 0x048ac301442c042c 0x6ff8203c63807fff 0xe6ff8203c63807ff

def z495 : W := mkw 0xebfdb73463dc6ae1 0x2ebfdb73463dc6ae 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z496 : W := mkw 0x0000004ed40195d2 0x00000004ed40195d 0xfbc0e1fffc07ffff 0xafbc0e1fffc07fff

def z497 : W := mkw 0xc000024000917000 0x3c00002400091700 0x0200000000007008 0x0020000000000700

def z498 : W := mkw 0xe0c0024083ffff00 0xfe0c0024083ffff0 0x0e40000003ffff8e 0x00e40000003ffff8

def z499 : W := mkw 0xe0c0000003c44000 0x2e0c0000003c4400 0x0400000003800000 0x0040000000380000

def z500 : W := mkw 0x48af7635e2faeee1 0x448af7635e2faeee 0x7ffffe3fe3ffffff 0xf7ffffe3fe3fffff

def z501 : W := mkw 0x1fbffdbf7a480a00 0x01fbffdbf7a480a0 0xfcfffffffff80f86 0xffcfffffffff80f8

def z502 : W := mkw 0x480b7ee5ecbbfcf5 0x5480b7ee5ecbbfcf 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z503 : W := mkw 0x0003402100000000 0x0000340210000000 0x5087c02380000000 0x85087c0238000000

def z504 : W := mkw 0xe3ffffe023ff7820 0x3e3ffffe023ff782 0xcfffffe063fffc7d 0xfcfffffe063fffc7

def z505 : W := mkw 0xffffffff7bff7ae1 0x3ffffffff7bff7ae 0xffffffffffffffff 0xffffffffffffffff

def z506 : W := mkw 0x5cad363f7ad86ae1 0x05cad363f7ad86ae 0x7fff3e3ffff87fff 0xf7fff3e3ffff87ff

def z507 : W := mkw 0x25f7cafb837fbf00 0xd25f7cafb837fbf0 0xfeffffff83ffff8e 0xffeffffff83ffff8

def z508 : W := mkw 0xe0c0024003ff7ae1 0x3e0c0024003ff7ae 0x0f40000003ffffff 0x00f40000003fffff

def z509 : W := mkw 0x00024ac18c33b414 0x500024ac18c33b41 0x9ac7ffc39c7ff008 0xb9ac7ffc39c7ff00

def z510 : W := mkw 0x1712c9cb9c239414 0x51712c9cb9c23941 0x9000c1c39c078000 0x09000c1c39c07800

def z511 : W := mkw 0xc8fffffffffffff7 0x5c8fffffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z512 : W := mkw 0x00034ea128182820 0x000034ea12818282 0xdbc7ffe3fc787c7d 0xbdbc7ffe3fc787c7

def z513 : W := mkw 0x00034ea1a83aac24 0x500034ea1a83aac2 0x58c7de23807f8c04 0x958c7de23807f8c0

def z514 : W := mkw 0x21f4800003440000 0x021f480000344000 0x0438000003800000 0x4043800000380000

def z515 : W := mkw 0x5fbcb11e52c042c1 0x05fbcb11e52c042c 0x2438001c03800382 0x42438001c0380038

def z516 : W := mkw 0xc0c0024087ddfff3 0x0c0c0024087ddfff 0x0f40000003ffffff 0x00f40000003fffff

def z517 : W := mkw 0xe3fcb14ed7c5d5d2 0x2e3fcb14ed7c5d5d 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z518 : W := mkw 0x00034ee1283b3824 0x500034ee1283b382 0x8ac7ffc0007ff008 0xb8ac7ffc0007ff00

def z519 : W := mkw 0x000008c00c011014 0x1000008c00c01101 0x800001c01c000000 0x0800001c01c00000

def z520 : W := mkw 0x805aebced5b7f5d2 0x1805aebced5b7f5d 0xffffffffffffffff 0xffffffffffffffff

def z521 : W := mkw 0x0400000b80008500 0xc0400000b8000850 0x1000000380000000 0x0100000038000000

def z522 : W := mkw 0x1f275eb1283a2824 0x51f275eb1283a282 0x00071e0000780000 0x100071e000078000

def z523 : W := mkw 0x8058a10001844000 0x08058a1000184400 0x0438000003800000 0x4043800000380000

def z524 : W := mkw 0xda083fc478917000 0x3da083fc47891700 0x82003fc07c007008 0x382003fc07c00700

def z525 : W := mkw 0xa55ae14fd5a7d5d2 0xca55ae14fd5a7d5d 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z526 : W := mkw 0x4800160020102021 0x0480016002010202 0x00001e0000000000 0x100001e000000000

def z527 : W := mkw 0x053fe13f50000000 0x0053fe13f5000000 0xf0bfe1fffc000000 0xef0bfe1fffc00000

def z528 : W := mkw 0x0801043460000000 0x0080104346000000 0x6000003c60000000 0x06000003c6000000

def z529 : W := mkw 0x00034ce1ac239414 0x500034ce1ac23941 0xd087ffe3fc078000 0xbd087ffe3fc07800

def z530 : W := mkw 0x1c034efffc3bbc34 0x51c034efffc3bbc3 0xfbc7fffffc7ffc7d 0xbfbc7fffffc7ffc7

def z531 : W := mkw 0x25f7c03b836e8f00 0xc25f7c03b836e8f0 0x1007c003807f8000 0x01007c003807f800

def z532 : W := mkw 0x1a083fc47c113034 0x11a083fc47c11303 0x83003fc07c007079 0x383003fc07c00707

def z533 : W := mkw 0x1f3cbd9e78000000 0x01f3cbd9e7800000 0xa0383fdc7c000000 0x7a0383fdc7c00000

def z534 : W := mkw 0x1713cfebbc3bbc34 0x51713cfebbc3bbc3 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z535 : W := mkw 0x001befeffc3bbc34 0x5001befeffc3bbc3 0xfbfffffffc7ffc7d 0xffbfffffffc7ffc7

def z536 : W := mkw 0x80482044c585d5d2 0x080482044c585d5d 0x6ff8203c6387ffff 0xe6ff8203c6387fff

def z537 : W := mkw 0x00034621a03aac20 0x400034621a03aac2 0x5bc7fe23e07ffc7d 0xb5bc7fe23e07ffc7

def z538 : W := mkw 0x6baf7eb462fa6ae1 0x36baf7eb462fa6ae 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z539 : W := mkw 0x0000004084019410 0x0000000408401941 0x0b4000000007fc7d 0x00b4000000007fc7

def z540 : W := mkw 0x5fbdb73e72d86ae1 0x05fbdb73e72d86ae 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z541 : W := mkw 0x0000000084008410 0x0000000008400841 0x51000023fc000c75 0x051000023fc000c7

def z542 : W := mkw 0x0053ceebad3fbd34 0x50053ceebad3fbd3 0xffffffffffffffff 0xffffffffffffffff

def z543 : W := mkw 0x9f7cb11e518441c2 0x09f7cb11e518441c 0x2438001c03800382 0x42438001c0380038

def z544 : W := mkw 0xa552c14b95279512 0xca552c14b9527951 0x9000c1c39c078000 0x09000c1c39c07800

def z545 : W := mkw 0x0000004004011010 0x0000000400401101 0x830021c07c007079 0x2830021c07c00707

def z546 : W := mkw 0xe3fefb8003f66000 0x3e3fefb8003f6600 0x043f1e0003f80000 0x5043f1e0003f8000

def z547 : W := mkw 0x21f7c021836e8c00 0x421f7c021836e8c0 0x5cffc02383ff8c04 0xc5cffc02383ff8c0

def z548 : W := mkw 0xe0c34ee1affffc34 0x7e0c34ee1affffc3 0xdfc7ffe3fffffc7d 0xbdfc7ffe3fffffc7

def z549 : W := mkw 0xc2ac3bc002d17000 0x3c2ac3bc002d1700 0x8eff3fc003f87008 0xf8eff3fc003f8700

def z550 : W := mkw 0xa5ffe17b83efdf00 0xca5ffe17b83efdf0 0xfeffe1ff83ffff8e 0xefeffe1ff83ffff8

def z551 : W := mkw 0x0001042020080820 0x0000104202008082 0x4100002060000c75 0x04100002060000c7

def z552 : W := mkw 0x805befe1adbffc34 0x5805befe1adbffc3 0xdfffffe3fffffc7d 0xfdfffffe3fffffc7

def z553 : W := mkw 0x805be16fd5afddd2 0x4805be16fd5afddd 0xffffe1ffffffffff 0xeffffe1fffffffff

def z554 : W := mkw 0x4cad363fe2d8efe1 0xc4cad363fe2d8efe 0x7fff3e3fe3f87fff 0xf7fff3e3fe3f87ff

def z555 : W := mkw 0x25a74031026a0a00 0xc25a74031026a0a0 0x6cff003c03f80f86 0xc6cff003c03f80f8

def z556 : W := mkw 0x0401043bac088f34 0xc0401043bac088f3 0x7100003ffc000ff7 0x07100003ffc000ff

def z557 : W := mkw 0x00000ec0ac3bbc34 0x500000ec0ac3bbc3 0x8b403fc07c7ffc7d 0x38b403fc07c7ffc7

def z558 : W := mkw 0x4881063462d86ae1 0x04881063462d86ae 0x6f40003c63f87fff 0x06f40003c63f87ff

def z559 : W := mkw 0x5fbfffbf7ad06000 0x05fbfffbf7ad0600 0xfefffffffff87008 0xffefffffffff8700

def z560 : W := mkw 0x1c01043ff8088f00 0xc1c01043ff8088f0 0x7000003ffc000f86 0x07000003ffc000f8

def z561 : W := mkw 0xc258bbced595f5d2 0x3c258bbced595f5d 0xfff8ffffff87ffff 0xffff8ffffff87fff

def z562 : W := mkw 0x0801043020080a21 0x00801043020080a2 0x0000000000000000 0x0000000000000000

def z563 : W := mkw 0x1c01043128000000 0x01c0104312800000 0x0000000000000000 0x0000000000000000

def z564 : W := mkw 0x8058a144558550d2 0x08058a144558550d 0x8ff8e1c07f87f079 0xe8ff8e1c07f87f07

def z565 : W := mkw 0x1f3ff13f50000000 0x01f3ff13f5000000 0x70bfc03f80000000 0xc70bfc03f8000000

def z566 : W := mkw 0x5a083f84789060e1 0x05a083f84789060e 0x83003fc07c007079 0x383003fc07c00707

def z567 : W := mkw 0xbf7ffdff79271000 0x3bf7ffdff7927100 0xf0bffffffc078000 0xff0bffffffc07800

def z568 : W := mkw 0x073ff9bb00000000 0x0073ff9bb0000000 0xf0bfffff80000000 0xff0bfffff8000000

def z569 : W := mkw 0x8058a14a8185d500 0x08058a14a8185d50 0xfef8e1ff8387ff8e 0xefef8e1ff8387ff8

def z570 : W := mkw 0x25b7c03b026a0a00 0xc25b7c03b026a0a0 0x70bfc03f80780000 0xc70bfc03f8078000

def z571 : W := mkw 0x00010ee02c193834 0x100010ee02c19383 0xcbc73fe07c787c7d 0xbcbc73fe07c787c7

def z572 : W := mkw 0x0008200000804000 0x0000820000080400 0x0ef8200003807008 0xe0ef820000380700

def z573 : W := mkw 0xa35ae9ced5a7d5d2 0x3a35ae9ced5a7d5d 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z574 : W := mkw 0x033efbc000333000 0x1033efbc00033300 0x8affffc0007ff008 0xf8affffc0007ff00

def z575 : W := mkw 0x3ffff13fd36e8f00 0xc3ffff13fd36e8f0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z576 : W := mkw 0x20c00240877fbf34 0xd20c00240877fbf3 0x0f40000003ffffff 0x00f40000003fffff

def z577 : W := mkw 0xfffffffffff7f5d2 0x3fffffffffff7f5d 0xffffffffffffffff 0xffffffffffffffff

def z578 : W := mkw 0xfffffff12bf77000 0x3fffffff12bf7700 0x8effffc003fff008 0xf8effffc003fff00

def z579 : W := mkw 0x9f7ffffffdbffdf6 0x59f7ffffffdbffdf 0xffffffffffffffff 0xffffffffffffffff

def z580 : W := mkw 0x1f275cbf78000000 0x01f275cbf7800000 0x70071e3ffc000000 0x170071e3ffc00000

def z581 : W := mkw 0x6dfff03fc3eecfc1 0xc6dfff03fc3eecfc 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z582 : W := mkw 0xebfefbd443f772c1 0x3ebfefbd443f772c 0xaeffffdc03fff38a 0xfaeffffdc03fff38

def z583 : W := mkw 0xdfffffffffddfff3 0x0dfffffffffddfff 0xffffffffffffffff 0xffffffffffffffff

def z584 : W := mkw 0x48fdb63ee3dcefe1 0x048fdb63ee3dcefe 0x7ffffe3fe3ffffff 0xf7ffffe3fe3fffff

def z585 : W := mkw 0x40af7ee1aefbfc34 0x540af7ee1aefbfc3 0xdfffffe3fffffc7d 0xfdfffffe3fffffc7

def z586 : W := mkw 0xe3fefbc087f7f410 0x3e3fefbc087f7f41 0xdfffffe3fffffc7d 0xfdfffffe3fffffc7

def z587 : W := mkw 0x20800000026a0a00 0xc20800000026a0a0 0x0000000000780000 0x0000000000078000

def z588 : W := mkw 0x0d3ff43f60000000 0x00d3ff43f6000000 0x70bffe3fe0000000 0xf70bffe3fe000000

def z589 : W := mkw 0xc0fcb34ed7d5f5d2 0x0c0fcb34ed7d5f5d 0xffffffffffffffff 0xffffffffffffffff

def z590 : W := mkw 0xe3fef9c003e75000 0x3e3fef9c003e7500 0x8438c1c003878000 0x48438c1c00387800

def z591 : W := mkw 0xa7f7c9fb836f9f00 0xfa7f7c9fb836f9f0 0xfcffc1ff83ff8f86 0xcfcffc1ff83ff8f8

def z592 : W := mkw 0x3752c98b99268500 0xc3752c98b9926850 0x9000c1c39c078000 0x09000c1c39c07800

def z593 : W := mkw 0x48ad363022d86a21 0x048ad363022d86a2 0x0eff3e0003f87008 0xf0eff3e0003f8700

def z594 : W := mkw 0x0534801a00000000 0x00534801a0000000 0x2038001c00000000 0x42038001c0000000

def z595 : W := mkw 0x25f7c63ba37eaf20 0xc25f7c63ba37eaf2 0x7ffffe3fe3ffffff 0xf7ffffe3fe3fffff

def z596 : W := mkw 0x00010660a43bbc34 0x500010660a43bbc3 0x4bc73e20607ffc7d 0xb4bc73e20607ffc7

def z597 : W := mkw 0x48a4101002400201 0x048a410100240020 0x0000000000000000 0x0000000000000000

def z598 : W := mkw 0x63a4100002400000 0x263a410000240000 0x0000000000000000 0x0000000000000000

def z599 : W := mkw 0x082d3434608040c0 0x0082d3434608040c 0x6fff3e3c63807fff 0xf6fff3e3c63807ff

def z600 : W := mkw 0x1f3ffdfffc019410 0x01f3ffdfffc01941 0xfbfffffffc07fc7d 0xffbfffffffc07fc7

def z601 : W := mkw 0x0512c00b00000000 0x00512c00b0000000 0x1000c00380000000 0x01000c0038000000

def z602 : W := mkw 0x00034ee128333000 0x100034ee12833300 0xdac7ffe3fc7ff008 0xbdac7ffe3fc7ff00

def z603 : W := mkw 0x1a2d3db478000000 0x01a2d3db47800000 0xe0bf3ffc7c000000 0xfe0bf3ffc7c00000

def z604 : W := mkw 0x00024ec02c333034 0x100024ec02c33303 0x8bc7ffc07c7ff079 0xb8bc7ffc07c7ff07

def z605 : W := mkw 0x0000000a94008512 0x00000000a9400851 0x100000039c000000 0x0100000039c00000

def z606 : W := mkw 0x9f7ffdff79855000 0x09f7ffdff7985500 0xfeffffffff87f008 0xffeffffffff87f00

def z607 : W := mkw 0x1c19a53f78000000 0x01c19a53f7800000 0xf0b8e1fffc000000 0xef0b8e1fffc00000

def z608 : W := mkw 0x48bdb73e72d86ae1 0x048bdb73e72d86ae 0xfffffffffff87fff 0xffffffffffff87ff

def z609 : W := mkw 0xa0c0004087efdfd2 0xca0c0004087efdfd 0x0f40000003ffffff 0x00f40000003fffff

def z610 : W := mkw 0x6df7d63ba37eaf21 0xc6df7d63ba37eaf2 0x7cffde3f83ff8f86 0xd7cffde3f83ff8f8

def z611 : W := mkw 0x000b6ee5ecbbfcf4 0x5000b6ee5ecbbfcf 0xffffffffffffffff 0xffffffffffffffff

def z612 : W := mkw 0x25a7403b826a8f00 0xc25a7403b826a8f0 0x7007003f80780f86 0x07007003f80780f8

def z613 : W := mkw 0x0000000000000000 0x0000000000000000 0x4bc0202060007c7d 0xa4bc0202060007c7

def z614 : W := mkw 0x48a5163022582a21 0x048a5163022582a2 0x4bc73e2060787c7d 0xb4bc73e2060787c7

def z615 : W := mkw 0x00034ea1ac3aac34 0x500034ea1ac3aac3 0x51071e23fc780c75 0x151071e23fc780c7

def z616 : W := mkw 0x00010461ac099c34 0x400010461ac099c3 0xdbc0e1e3fc07fc7d 0xadbc0e1e3fc07fc7

def z617 : W := mkw 0x25f7c03fd76e8fd2 0xc25f7c03fd76e8fd 0x7dffc03fffff8ff7 0xc7dffc03fffff8ff

def z618 : W := mkw 0x2577c03b81268500 0xc2577c03b8126850 0x70bfc03f80078000 0xc70bfc03f8007800

def z619 : W := mkw 0x00034ee12c3b3834 0x500034ee12c3b383 0x83073fc07c787079 0x383073fc07c78707

def z620 : W := mkw 0xe7fffffbafffff34 0xfe7fffffbafffff3 0xffffffffffffffff 0xffffffffffffffff

def z621 : W := mkw 0x40000200009060e1 0x040000200009060e 0x0300000000007079 0x0030000000000707

def z622 : W := mkw 0x975ae9cfdd85d5d2 0x0975ae9cfdd85d5d 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z623 : W := mkw 0xebfffffef7fffff3 0x3ebfffffef7fffff 0xffffffffffffffff 0xffffffffffffffff

def z624 : W := mkw 0x25f7c031036e0a00 0xc25f7c031036e0a0 0x0cffc00003ff8000 0xc0cffc00003ff800

def z625 : W := mkw 0xe7fffbfb03f77000 0x3e7fffbfb03f7700 0xfeffffff83fff008 0xffeffffff83fff00

def z626 : W := mkw 0x8040004085059512 0x0804000408505951 0x0000000000078000 0x0000000000007800

def z627 : W := mkw 0x00ad203442c84ac0 0x000ad203442c84ac 0x6fff203c63f87fff 0xe6fff203c63f87ff

def z628 : W := mkw 0x3fffffffff7fbf34 0xd3fffffffff7fbf3 0xffffffffffffffff 0xffffffffffffffff

def z629 : W := mkw 0x0000000000080ae1 0x00000000000080ae 0x0100000000000ff7 0x00100000000000ff

def z630 : W := mkw 0x8058a14e558551d2 0x08058a14e558551d 0xa73821dc7f8073fb 0x6a73821dc7f8073f

def z631 : W := mkw 0x9752c9cb9d059512 0x09752c9cb9d05951 0x9000c1c39c078000 0x09000c1c39c07800

def z632 : W := mkw 0x0001062020182820 0x0000106202018282 0x00071e0000780000 0x100071e000078000

def z633 : W := mkw 0x9a083dc47c8150d2 0x09a083dc47c8150d 0x83003fc07c007079 0x383003fc07c00707

def z634 : W := mkw 0x002c300000000000 0x0002c30000000000 0x00bf3e0000000000 0xf00bf3e000000000

def z635 : W := mkw 0x43befb8002d06000 0x043befb8002d0600 0x8effffc003f87008 0xf8effffc003f8700

def z636 : W := mkw 0xe7fefbcb83f7f500 0xfe7fefbcb83f7f50 0x9effffc383fff008 0xf9effffc383fff00

def z637 : W := mkw 0x00000004400000c0 0x000000004400000c 0x6100003c60000ff7 0x06100003c60000ff

def z638 : W := mkw 0xc33efbc000917000 0x3c33efbc00091700 0x82bfffc000007008 0xf82bfffc00000700

def z639 : W := mkw 0xebfffff463f77000 0x3ebfffff463f7700 0xeefffffc63fff008 0xfeefffffc63fff00

def z640 : W := mkw 0xe35afbc001b77000 0x3e35afbc001b7700 0x8200ffc00007f008 0x38200ffc00007f00

def z641 : W := mkw 0x8000014014011012 0x0800001401401101 0x800001c01c000000 0x0800001c01c00000

def z642 : W := mkw 0x5fbffffffefbfef5 0x55fbffffffefbfef 0xffffffffffffffff 0xffffffffffffffff

def z643 : W := mkw 0x4080000002c042c1 0x04080000002c042c 0x0400000003800382 0x0040000000380038

def z644 : W := mkw 0xc208310000804000 0x2c20831000080400 0x0000000000000000 0x0000000000000000

def z645 : W := mkw 0xfffcb11e53c44000 0x2fffcb11e53c4400 0x2438001c03800000 0x42438001c0380000

def z646 : W := mkw 0x60c0020083feefe1 0xc60c0020083feefe 0x0f40000003ffffff 0x00f40000003fffff

def z647 : W := mkw 0x000348e18c2b9c14 0x5000348e18c2b9c1 0xd8c7c1e39c7f8c04 0x8d8c7c1e39c7f8c0

def z648 : W := mkw 0x6daf763562fa6ae1 0xc6daf763562fa6ae 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z649 : W := mkw 0x25e74031836e8f00 0xc25e74031836e8f0 0x0c47000003ff8f86 0x00c47000003ff8f8

def z650 : W := mkw 0x1f3fffbf78182820 0x01f3fffbf7818282 0xfbfffffffc787c7d 0xffbfffffffc787c7

def z651 : W := mkw 0x00034ee1ac3bbc34 0x500034ee1ac3bbc3 0x0b471e00007ffc7d 0x10b471e00007ffc7

def z652 : W := mkw 0x0018a10e508040c0 0x00018a10e508040c 0xfff8e1ffff807fff 0xefff8e1ffff807ff

def z653 : W := mkw 0x4081062022d86ae1 0x04081062022d86ae 0x4fc73e2063f87fff 0xb4fc73e2063f87ff

def z654 : W := mkw 0x27fff9bb836e8f00 0xc27fff9bb836e8f0 0xfcffffff83ff8f86 0xffcffffff83ff8f8

def z655 : W := mkw 0xa1fee14003e75000 0x0a1fee14003e7500 0x8effe1c003fff008 0xe8effe1c003fff00

def z656 : W := mkw 0xa5fca15ed7c5d7d2 0x8a5fca15ed7c5d7d 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z657 : W := mkw 0x00034061842b9c10 0x400034061842b9c1 0xdbc7e1e3fc7ffc7d 0xadbc7e1e3fc7ffc7

def z658 : W := mkw 0x40ad323002d86a00 0x040ad323002d86a0 0x6eff3e3c03f87f8e 0xf6eff3e3c03f87f8

def z659 : W := mkw 0x2553c03b812e8f00 0xc2553c03b812e8f0 0x7000c03f80078f86 0x07000c03f80078f8

def z660 : W := mkw 0x48af7eb56afa6ae5 0x548af7eb56afa6ae 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z661 : W := mkw 0x0058a00ec184c5c0 0x00058a00ec184c5c 0x7ff8e03fe387ffff 0xe7ff8e03fe387fff

def z662 : W := mkw 0x00000c8028000000 0x000000c802800000 0x80003fc07c000000 0x380003fc07c00000

def z663 : W := mkw 0xe3fffbe183fffc00 0x7e3fffbe183fffc0 0xdeffffe383fffc0c 0xfdeffffe383fffc0

def z664 : W := mkw 0x1f3fffff7c113034 0x11f3fffff7c11303 0xf3bffffffc007079 0xff3bffffffc00707

def z665 : W := mkw 0x8058a14ed585d5d2 0x08058a14ed585d5d 0xb438c1df9f878382 0x4b438c1df9f87838

def z666 : W := mkw 0xa37ef9c001271000 0x3a37ef9c00127100 0x80bfffc000078000 0xf80bfffc00007800

def z667 : W := mkw 0x00034ea1283a2824 0x500034ea1283a282 0x4bc73e2060787c7d 0xb4bc73e2060787c7

def z668 : W := mkw 0xa040004001271000 0x3a04000400127100 0x0000000000078000 0x0000000000007800

def z669 : W := mkw 0x80fda17ed7cddfd2 0x080fda17ed7cddfd 0xffffe1ffffffffff 0xeffffe1fffffffff

def z670 : W := mkw 0x25a74ef1ae7bbe34 0xd25a74ef1ae7bbe3 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z671 : W := mkw 0x69fff63463fe6ae1 0x069fff63463fe6ae 0x6ffffe3c63ffffff 0xf6ffffe3c63fffff

def z672 : W := mkw 0xc20b7fe1acbbfc34 0x7c20b7fe1acbbfc3 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z673 : W := mkw 0x08034ef5ec3bbef5 0x508034ef5ec3bbef 0xfbc7fffffc7fffff 0xbfbc7fffffc7ffff

def z674 : W := mkw 0x8050814a95059512 0x08050814a9505951 0xdbc0e1e3fc07fc7d 0xadbc0e1e3fc07fc7

def z675 : W := mkw 0xc2083fc02c917034 0x3c2083fc02c91703 0x83003fc07c007079 0x383003fc07c00707

def z676 : W := mkw 0x67a75ab1027a2a00 0xf67a75ab1027a2a0 0x00071e0000780000 0x100071e000078000

def z677 : W := mkw 0xe2c83bc003f77000 0x3e2c83bc003f7700 0x8e403fc003fff008 0x38e403fc003fff00

def z678 : W := mkw 0xe3fefbc003ff7ae1 0x3e3fefbc003ff7ae 0x8fffffc003ffffff 0xf8fffffc003fffff

def z679 : W := mkw 0x25f6c01b83668700 0xc25f6c01b8366870 0x3438c01f83878382 0x43438c01f8387838

def z680 : W := mkw 0x805ae9cfdda7d5d6 0x5805ae9cfdda7d5d 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z681 : W := mkw 0x8058a10e518441c2 0x08058a10e518441c 0x6ff8203c63807fff 0xe6ff8203c63807ff

def z682 : W := mkw 0x7fffffbffbfeefe1 0xc7fffffbffbfeefe 0xffffffffffffffff 0xffffffffffffffff

def z683 : W := mkw 0xe7fffbffd7ffffd2 0xfe7fffbffd7ffffd 0xffffffffffffffff 0xffffffffffffffff

def z684 : W := mkw 0xe7fffbf103ff7a00 0xfe7fffbf103ff7a0 0x8effffc003fff008 0xf8effffc003fff00

def z685 : W := mkw 0x8008214ed481d5d2 0x08008214ed481d5d 0xf30021fffc007fff 0x2f30021fffc007ff

def z686 : W := mkw 0xa5f7c17b976f9f12 0xca5f7c17b976f9f1 0xfcffc1ff9fff8f86 0xcfcffc1ff9fff8f8

def z687 : W := mkw 0x2dfff43fe36e8f00 0xc2dfff43fe36e8f0 0x7cfffe3fe3ff8f86 0xf7cfffe3fe3ff8f8

def z688 : W := mkw 0x0000000e500001c2 0x00000000e500001c 0x2000001c00000382 0x02000001c0000038

def z689 : W := mkw 0x082f7ef5ec3bbc34 0x5082f7ef5ec3bbc3 0xfbfffffffc7ffc7d 0xffbfffffffc7ffc7

def z690 : W := mkw 0x1f275ef1ac3bbc34 0x51f275ef1ac3bbc3 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z691 : W := mkw 0x00000240843bbc34 0x500000240843bbc3 0xdbc0e1e3fc7ffc7d 0xadbc0e1e3fc7ffc7

def z692 : W := mkw 0x4080020002d06000 0x04080020002d0600 0x0e40000003f87008 0x00e40000003f8700

def z693 : W := mkw 0x033fffe1ac3bbc34 0x5033fffe1ac3bbc3 0xdbffffe3fc7ffc7d 0xfdbffffe3fc7ffc7

def z694 : W := mkw 0x48ad363462d86ae1 0x048ad363462d86ae 0x03073e0060787079 0x303073e006078707

def z695 : W := mkw 0x5faf7eb56ad86ae1 0x05faf7eb56ad86ae 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z696 : W := mkw 0x48a5163022d86ae1 0x048a5163022d86ae 0x0f471e0003f87fff 0x10f471e0003f87ff

def z697 : W := mkw 0x00010621ac18ac34 0x400010621ac18ac3 0x5bc73e23fc787c7d 0xb5bc73e23fc787c7

def z698 : W := mkw 0xc0d8a34ed7ddfff3 0x0c0d8a34ed7ddfff 0xfff8e1ffffffffff 0xefff8e1fffffffff

def z699 : W := mkw 0x0001042020000000 0x0000104202000000 0x40873e2060000000 0xb40873e206000000

def z700 : W := mkw 0x8040004ed585d5d2 0x08040004ed585d5d 0x7f40003fff87ffff 0x07f40003fff87fff

def z701 : W := mkw 0xa350810001040000 0x2a35081000104000 0x0000000000000000 0x0000000000000000

def z702 : W := mkw 0x8050804a8585d5d2 0x08050804a8585d5d 0x7ff8c03f8387ffff 0xc7ff8c03f8387fff

def z703 : W := mkw 0x1f13cdbf78000000 0x01f13cdbf7800000 0xf000c1fffc000000 0x0f000c1fffc00000

def z704 : W := mkw 0x00034ce1ac019410 0x000034ce1ac01941 0xdbc7ffe3fc07fc7d 0xbdbc7ffe3fc07fc7

def z705 : W := mkw 0x48083004408040c1 0x048083004408040c 0x0000000000000000 0x0000000000000000

def z706 : W := mkw 0x1f3db53e70000000 0x01f3db53e7000000 0x60bf3e3c60000000 0xf60bf3e3c6000000

def z707 : W := mkw 0xe0c0024087fffef5 0x7e0c0024087fffef 0x0f40000003ffffff 0x00f40000003fffff

def z708 : W := mkw 0xfffefbde53f772c1 0x3fffefbde53f772c 0xaeffffdc03fff38a 0xfaeffffdc03fff38

def z709 : W := mkw 0xc6093bfb8099ff00 0xfc6093bfb8099ff0 0xf2003fff80007f8e 0x3f2003fff80007f8

def z710 : W := mkw 0x001ae98e50000000 0x0001ae98e5000000 0xf0bffffffc000000 0xff0bffffffc00000

def z711 : W := mkw 0x1a2f7db578000000 0x01a2f7db57800000 0xf0bffffffc000000 0xff0bffffffc00000

def z712 : W := mkw 0x40ac320442d86ae1 0x040ac320442d86ae 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z713 : W := mkw 0xe7fefbc103f77000 0xfe7fefbc103f7700 0x8effffc003fff008 0xf8effffc003fff00

def z714 : W := mkw 0xe3fefbce53f771c2 0x3e3fefbce53f771c 0xeffffffc63ffffff 0xfeffffffc63fffff

def z715 : W := mkw 0x0001042020000000 0x0000104202000000 0xd087ffe3fc000000 0xbd087ffe3fc00000

def z716 : W := mkw 0x25f7c03b8f6e8f14 0xc25f7c03b8f6e8f1 0x7cffc03f9fff8f86 0xc7cffc03f9fff8f8

def z717 : W := mkw 0x05b7c03b826a8e00 0x405b7c03b826a8e0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z718 : W := mkw 0xe3fefbc003f77000 0x3e3fefbc003f7700 0xcfffffe063fffc7d 0xfcfffffe063fffc7

def z719 : W := mkw 0x00034ca1ac088c34 0x400034ca1ac088c3 0xd100c1e3fc000c75 0x0d100c1e3fc000c7

def z720 : W := mkw 0xe3fffda12bc44000 0x2e3fffda12bc4400 0xd4bfffe3ff800000 0xfd4bfffe3ff80000

def z721 : W := mkw 0x00ad263462d86ae0 0x000ad263462d86ae 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z722 : W := mkw 0x1fbffdbf7a480a00 0x01fbffdbf7a480a0 0xf0bffffffc780000 0xff0bffffffc78000

def z723 : W := mkw 0x1f3ffdbf78884ae1 0x01f3ffdbf78884ae 0xffffffffff807fff 0xfffffffffff807ff

def z724 : W := mkw 0x08010674e43bbef5 0x508010674e43bbef 0x6b40003c607fffff 0x06b40003c607ffff

def z725 : W := mkw 0x25f7c03b036e0b00 0xc25f7c03b036e0b0 0x2cffc01c03ff8382 0xc2cffc01c03ff838

def z726 : W := mkw 0x00010421ac088ef5 0x400010421ac088ef 0x51000023fc000ff7 0x051000023fc000ff

def z727 : W := mkw 0x25f7c43ba36e8f00 0xc25f7c43ba36e8f0 0x7cfffe3fe3ff8f86 0xf7cfffe3fe3ff8f8

def z728 : W := mkw 0xe3fefbc003f77000 0x3e3fefbc003f7700 0x0e7f1e0003fff008 0x50e7f1e0003fff00

def z729 : W := mkw 0x25f7c8bb8b6e8f00 0xc25f7c8bb8b6e8f0 0xfcffc1ff9fff8f86 0xcfcffc1ff9fff8f8

def z730 : W := mkw 0x1a035ca128000000 0x01a035ca12800000 0xd087ffe3fc000000 0xbd087ffe3fc00000

def z731 : W := mkw 0xc8f5977ab75dbf33 0x0c8f5977ab75dbf3 0x9007dfc39c7f8000 0x19007dfc39c7f800

def z732 : W := mkw 0xc8fdb53e73c443c3 0x0c8fdb53e73c443c 0xf4bfffffff800382 0xff4bfffffff80038

def z733 : W := mkw 0x3ffffdbf7b4c0b00 0x83ffffdbf7b4c0b0 0xfcfffffffff80f86 0xffcfffffffff80f8

def z734 : W := mkw 0x48ad3435eec8cef5 0x448ad3435eec8cef 0x7538003fff800ff7 0x47538003fff800ff

def z735 : W := mkw 0x7fa75eb12a7a2a21 0x37fa75eb12a7a2a2 0x00071e0000780000 0x100071e000078000

def z736 : W := mkw 0x3f7ffdbf79260000 0x03f7ffdbf7926000 0xf0bffffffc078000 0xff0bffffffc07800

def z737 : W := mkw 0x1e083d8f78000000 0x01e083d8f7800000 0x90003fc3fc000000 0x390003fc3fc00000

def z738 : W := mkw 0x00000240843bbc34 0x500000240843bbc3 0x00000000007f8000 0x000000000007f800

def z739 : W := mkw 0xe3f6dbc003773000 0x3e3f6dbc00377300 0x8ac7ffc0007ff008 0xb8ac7ffc0007ff00

def z740 : W := mkw 0x800a6bc454b370d2 0x1800a6bc454b370d 0x8bc7ffc07c7ff079 0xb8bc7ffc07c7ff07

def z741 : W := mkw 0x48ad363462d060c0 0x048ad363462d060c 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z742 : W := mkw 0x00082ec46c9170f4 0x100082ec46c9170f 0x83003fc07c007079 0x383003fc07c00707

def z743 : W := mkw 0x00082204409060c0 0x000082204409060c 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z744 : W := mkw 0x27f7c9bb836e8f00 0xc27f7c9bb836e8f0 0xfcffc1ff83ff8f86 0xcfcffc1ff83ff8f8

def z745 : W := mkw 0x0002488108000000 0x0000248810800000 0x9087ffc39c000000 0xb9087ffc39c00000

def z746 : W := mkw 0x1c010cbf78000000 0x01c010cbf7800000 0xf0003ffffc000000 0x3f0003ffffc00000

def z747 : W := mkw 0x00034ee1ac3bbc34 0x500034ee1ac3bbc3 0xffffffffffffffff 0xffffffffffffffff

def z748 : W := mkw 0x08010434e4088ef5 0x408010434e4088ef 0x6100003c60000ff7 0x06100003c60000ff

def z749 : W := mkw 0x05274cb128000000 0x005274cb12800000 0xd087ffe3fc000000 0xbd087ffe3fc00000

def z750 : W := mkw 0x20c00000836e8f00 0xc20c00000836e8f0 0x6cf8003c03ff8f86 0xc6cf8003c03ff8f8

def z751 : W := mkw 0x0577c03b812e8d00 0x40577c03b812e8d0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z752 : W := mkw 0xc858b14ed585d5d3 0x0c858b14ed585d5d 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z753 : W := mkw 0x1f3ffdbf780000e1 0x01f3ffdbf780000e 0xf1bffffffc000071 0xff1bffffffc00007

def z754 : W := mkw 0x00024ac000333000 0x100024ac00033300 0xcbc7ffe0607ffc7d 0xbcbc7ffe0607ffc7

def z755 : W := mkw 0x4cad363562d86ae1 0xc4cad363562d86ae 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z756 : W := mkw 0x0000024084bbfcf4 0x50000024084bbfcf 0x0f40000003ffffff 0x00f40000003fffff

def z757 : W := mkw 0x21f6c20003762000 0x021f6c2000376200 0x0efffe0003fff008 0xf0efffe0003fff00

def z758 : W := mkw 0x001aebce50333000 0x1001aebce5033300 0xfafffffffc7ff008 0xffafffffffc7ff00

def z759 : W := mkw 0x23034ee1ac3bbc34 0x723034ee1ac3bbc3 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z760 : W := mkw 0x0000024000113000 0x0000002400011300 0x8ac7ffc0007ff008 0xb8ac7ffc0007ff00

def z761 : W := mkw 0x9758a14ed585d5d2 0x09758a14ed585d5d 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z762 : W := mkw 0x1401042bbc088c34 0x41401042bbc088c3 0x51000023fc000c75 0x051000023fc000c7

def z763 : W := mkw 0xfcc1067f7bf77000 0x3fcc1067f7bf7700 0x7e40003ffffff008 0x07e40003ffffff00

def z764 : W := mkw 0x00034ea1a83aac20 0x400034ea1a83aac2 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z765 : W := mkw 0x25f7ccbbaf6e8f34 0xc25f7ccbbaf6e8f3 0xfdffffffffff8ff7 0xffdffffffffff8ff

def z766 : W := mkw 0x1a1bfdaf78000000 0x01a1bfdaf7800000 0xf0bffffffc000000 0xff0bffffffc00000

def z767 : W := mkw 0x0136cac000333000 0x10136cac00033300 0x8affffc0007ff008 0xf8affffc0007ff00

def z768 : W := mkw 0xe3fefbd003f77200 0x3e3fefbd003f7720 0xaeffffdc03fff38a 0xfaeffffdc03fff38

def z769 : W := mkw 0xfffcb11e53c441c2 0x2fffcb11e53c441c 0x2438001c03800382 0x42438001c0380038

def z770 : W := mkw 0x3f7ffdbf79040100 0x83f7ffdbf7904010 0xf0bffffffc000000 0xff0bffffffc00000

def z771 : W := mkw 0x40ac324002d17000 0x040ac324002d1700 0x8effffc003fff008 0xf8effffc003fff00

def z772 : W := mkw 0x00024ac00c333014 0x100024ac00c33301 0x8ac7ffc01c7ff008 0xb8ac7ffc01c7ff00

def z773 : W := mkw 0xc2fcbbc003d57000 0x3c2fcbbc003d5700 0x8effffc003fff008 0xf8effffc003fff00

def z774 : W := mkw 0x25f6c01b836e8f00 0xc25f6c01b836e8f0 0x3c78c01f83ff8f86 0x43c78c01f83ff8f8

def z775 : W := mkw 0x25f6c01a836e8f00 0xc25f6c01a836e8f0 0x2cffc01c03ff8f86 0xc2cffc01c03ff8f8

def z776 : W := mkw 0x5fad363462d86ae1 0x05fad363462d86ae 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z777 : W := mkw 0x25f7c43bab6e8f24 0xc25f7c43bab6e8f2 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z778 : W := mkw 0x48ad36356ad86ae5 0x448ad36356ad86ae 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z779 : W := mkw 0x63e65a8003762000 0x363e65a800376200 0x0c471e0003ff8000 0x10c471e0003ff800

def z780 : W := mkw 0x63befbc002733000 0x363befbc00273300 0x8affffc0007ff008 0xf8affffc0007ff00

def z781 : W := mkw 0x20d0800a83668500 0x020d0800a8366850 0x7cf8c03f83ff8f86 0xc7cf8c03f83ff8f8

def z782 : W := mkw 0x63a65ac002733000 0x363a65ac00273300 0x8007dfc0007f8000 0x18007dfc0007f800

def z783 : W := mkw 0x00010421ac088c34 0x400010421ac088c3 0x0100000000000c75 0x00100000000000c7

def z784 : W := mkw 0x053fedbf78000000 0x0053fedbf7800000 0xf0bffffffc000000 0xff0bffffffc00000

def z785 : W := mkw 0x1f7ffdbf79040000 0x01f7ffdbf7904000 0xfcffffffff878000 0xffcffffffff87800

def z786 : W := mkw 0x48ac321442d86ae1 0x048ac321442d86ae 0x2fff3e1c03f87fff 0xf2fff3e1c03f87ff

def z787 : W := mkw 0x40a5063022d86ae1 0x040a5063022d86ae 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z788 : W := mkw 0x1713cdab38000000 0x01713cdab3800000 0x9007dfc39c000000 0x19007dfc39c00000

def z789 : W := mkw 0x21f6c00003660000 0x021f6c0000366000 0x6cffc03c03ff8f86 0xc6cffc03c03ff8f8

def z790 : W := mkw 0xe3fef98e53c441c2 0x2e3fef98e53c441c 0xf4bfffffff800382 0xff4bfffffff80038

def z791 : W := mkw 0x48ac321442d062c1 0x048ac321442d062c 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z792 : W := mkw 0xe3fefbca03f77000 0x3e3fefbca03f7700 0xfeffffff83fff008 0xffeffffff83fff00

def z793 : W := mkw 0x00000240843bbc34 0x500000240843bbc3 0x4bc02020607ffc7d 0xa4bc02020607ffc7

def z794 : W := mkw 0x25f4801a836e8f00 0xc25f4801a836e8f0 0x7cf8c03f83ff8f86 0xc7cf8c03f83ff8f8

def z795 : W := mkw 0x1f3dbdbf78000000 0x01f3dbdbf7800000 0xf0383ffffc000000 0x7f0383ffffc00000

def z796 : W := mkw 0xebfefbde53f773c3 0x3ebfefbde53f773c 0xaeffffdc03fff38a 0xfaeffffdc03fff38

def z797 : W := mkw 0x80400240859dfdf2 0x080400240859dfdf 0x0f40000003ffffff 0x00f40000003fffff

def z798 : W := mkw 0x21f6c01003660200 0x021f6c0100366020 0x2cffc01c03ff8382 0xc2cffc01c03ff838

def z799 : W := mkw 0x00024a8000322000 0x100024a800032200 0x08c7de00007f8000 0x908c7de00007f800

def z800 : W := mkw 0x21f6c88003660000 0x021f6c8800366000 0x8cffffc003ff8000 0xf8cffffc003ff800

def z801 : W := mkw 0xe3fdb521afcccc34 0x6e3fdb521afcccc3 0x55380023ff800c75 0x455380023ff800c7

def z802 : W := mkw 0xebfefbd003f77201 0x3ebfefbd003f7720 0x8effffc003fff008 0xf8effffc003fff00

def z803 : W := mkw 0x0513ccab28000000 0x00513ccab2800000 0xd087ffe3fc000000 0xbd087ffe3fc00000

def z804 : W := mkw 0x1736d98b18000000 0x01736d98b1800000 0x9007dfc39c000000 0x19007dfc39c00000

def z805 : W := mkw 0x1fbffdbf7a480ae1 0x01fbffdbf7a480ae 0xfdfffffffff80ff7 0xffdfffffffff80ff

def z806 : W := mkw 0xc0fcb10e53c441c2 0x0c0fcb10e53c441c 0x2438001c03800382 0x42438001c0380038

def z807 : W := mkw 0x00010421a8088c24 0x400010421a8088c2 0x5000002380000c04 0x05000002380000c0

def z808 : W := mkw 0x25f7c43bab6e8f00 0xc25f7c43bab6e8f0 0x7cffc03fffff8f86 0xc7cffc03fffff8f8

def z809 : W := mkw 0x27f7c8bb836e8f00 0xf27f7c8bb836e8f0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z810 : W := mkw 0xe3e65ac003f77000 0x3e3e65ac003f7700 0x8ec7ffc003fff008 0xb8ec7ffc003fff00

def z811 : W := mkw 0xe7fefbda03f77000 0x3e7fefbda03f7700 0xaeffffdc03fff008 0xfaeffffdc03fff00

def z812 : W := mkw 0x2df7d43ba36e8f00 0xc2df7d43ba36e8f0 0x7cffde3f83ff8f86 0xd7cffde3f83ff8f8

def z813 : W := mkw 0xfffcb11e53c442c1 0x2fffcb11e53c442c 0x2438001c03800382 0x42438001c0380038

def z814 : W := mkw 0x0018ad8e78000000 0x00018ad8e7800000 0xf0b8fffffc000000 0xff0b8fffffc00000

def z815 : W := mkw 0x00010ee0ac19bc34 0x100010ee0ac19bc3 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z816 : W := mkw 0x21f7c031836e8e00 0x421f7c031836e8e0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z817 : W := mkw 0xe3fcb34003d57000 0x2e3fcb34003d5700 0x8effffc003fff008 0xf8effffc003fff00

def z818 : W := mkw 0x00d0800a834c8f00 0x000d0800a834c8f0 0x7cf8c03f83ff8f86 0xc7cf8c03f83ff8f8

def z819 : W := mkw 0x1f275cbf78000000 0x01f275cbf7800000 0xf087fffffc000000 0xbf087fffffc00000

def z820 : W := mkw 0x48ad36356ad86ae1 0x048ad36356ad86ae 0x7fff3e3ffff87fff 0xf7fff3e3ffff87ff

def z821 : W := mkw 0x48083ec4609170e1 0x148083ec4609170e 0x83003fc060007079 0x383003fc06000707

def z822 : W := mkw 0xe3fefbc003f77000 0x3e3fefbc003f7700 0xeefffffc03ffff8e 0xfeefffffc03ffff8

def z823 : W := mkw 0x1f7ffdbf79040100 0x01f7ffdbf7904010 0xf4bfffffff800382 0xff4bfffffff80038

def z824 : W := mkw 0x00034ca128000000 0x000034ca12800000 0x9007dfc39c000000 0x19007dfc39c00000

def z825 : W := mkw 0x48ad363462d86ae1 0x048ad363462d86ae 0xfffffffffff87fff 0xffffffffffff87ff

def z826 : W := mkw 0xe3fefbc003f770e1 0x3e3fefbc003f770e 0x8fffffc003fff079 0xf8fffffc003fff07

def z827 : W := mkw 0x08010434e0088fe1 0xc08010434e0088fe 0x6100003c60000ff7 0x06100003c60000ff

def z828 : W := mkw 0xe3fefbc10bf77000 0x3e3fefbc10bf7700 0x9effffc39ffff008 0xf9effffc39ffff00

def z829 : W := mkw 0xc0ec324003d57000 0x0c0ec324003d5700 0x0eff3e0003fff008 0xf0eff3e0003fff00

def z830 : W := mkw 0x3ffffdbf7b6e0b00 0xc3ffffdbf7b6e0b0 0xf4bffffffff80382 0xff4bffffffff8038

def z831 : W := mkw 0x20e40010836e8f00 0xc20e40010836e8f0 0x2c78001c03ff8f86 0x42c78001c03ff8f8

def z832 : W := mkw 0x0312cbc000333000 0x10312cbc00033300 0x8ac7ffc0007ff008 0xb8ac7ffc0007ff00

def z833 : W := mkw 0x00034ce1ac2b9c10 0x400034ce1ac2b9c1 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z834 : W := mkw 0x00010421ac088df6 0x400010421ac088df 0x51000023fc000ff7 0x051000023fc000ff

def z835 : W := mkw 0x9f675cf1ad85d5d2 0x09f675cf1ad85d5d 0x0f471e000387ffff 0x10f471e000387fff

def z836 : W := mkw 0x63a65a8ed672a5d2 0x363a65a8ed672a5d 0x71071e3ffc780ff7 0x171071e3ffc780ff

def z837 : W := mkw 0x25f7c03b836e8f00 0xc25f7c03b836e8f0 0x2c7f001c03ff8f86 0x42c7f001c03ff8f8

def z838 : W := mkw 0xe3fefbc443f77000 0x3e3fefbc443f7700 0xeefffffc63fff008 0xfeefffffc63fff00

def z839 : W := mkw 0x8000024084bbfcf6 0x58000024084bbfcf 0x0b400000007ffc7d 0x00b400000007ffc7

def z840 : W := mkw 0x25f6c01b83668700 0xc25f6c01b8366870 0x3cffc01f83ff8382 0xc3cffc01f83ff838

def z841 : W := mkw 0x20e50030036e0a00 0x020e50030036e0a0 0x6cff003c03ff8f86 0xc6cff003c03ff8f8

def z842 : W := mkw 0x12034da138000000 0x012034da13800000 0xd087ffe3fc000000 0xbd087ffe3fc00000

def z843 : W := mkw 0x48ad373472d86ae1 0x048ad373472d86ae 0xefff3ffc7ff87fff 0xfefff3ffc7ff87ff

def z844 : W := mkw 0x3fa75eb12a7a2a24 0xd3fa75eb12a7a2a2 0x00071e0000780000 0x100071e000078000

def z845 : W := mkw 0x4098a30e52d86ae1 0x04098a30e52d86ae 0xfff8e1fffff87fff 0xefff8e1fffff87ff

def z846 : W := mkw 0x002f7ca128000000 0x0002f7ca12800000 0xd0bfffe3fc000000 0xfd0bfffe3fc00000

def z847 : W := mkw 0x3ffffdbf7b660300 0x83ffffdbf7b66030 0xfcffffffffff8382 0xffcffffffffff838

def z848 : W := mkw 0x1f37dcbb28000000 0x01f37dcbb2800000 0xf0bffffffc000000 0xff0bffffffc00000

def z849 : W := mkw 0x0019a52e70000000 0x00019a52e7000000 0xf0bffffffc000000 0xff0bffffffc00000

def z850 : W := mkw 0x25f5803b836e8f00 0xc25f5803b836e8f0 0x7c78003f83ff8f86 0x47c78003f83ff8f8

def z851 : W := mkw 0x8050804a8585d5d2 0x08050804a8585d5d 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z852 : W := mkw 0x60824ac002733000 0x360824ac00273300 0x8ac7ffc0007ff008 0xb8ac7ffc0007ff00

def z853 : W := mkw 0x21f6c240877fbc34 0x521f6c240877fbc3 0x0fffc00003fffc7d 0xc0fffc00003fffc7

def z854 : W := mkw 0xc8083fc47c9170f7 0x1c8083fc47c9170f 0x83003fc07c007079 0x383003fc07c00707

def z855 : W := mkw 0x9f7ffdbf798441c2 0x09f7ffdbf798441c 0xffffffffff807fff 0xfffffffffff807ff

def z856 : W := mkw 0x0000004084019410 0x0000000408401941 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z857 : W := mkw 0xe35afbc001b77000 0x3e35afbc001b7700 0x8ac7ffc0007ff008 0xb8ac7ffc0007ff00

def z858 : W := mkw 0x003cb10e50000000 0x0003cb10e5000000 0xf0bffffffc000000 0xff0bffffffc00000

def z859 : W := mkw 0x00010660a43bbc34 0x500010660a43bbc3 0x4b400020607ffc7d 0x04b400020607ffc7

def z860 : W := mkw 0x0401043ba8088f00 0xc0401043ba8088f0 0x7000003ffc000f86 0x07000003ffc000f8

def z861 : W := mkw 0xc0082344549170d2 0x3c0082344549170d 0x830021c07c007079 0x2830021c07c00707

def z862 : W := mkw 0x00a50030826a8e00 0x400a50030826a8e0 0x6cff003c03ff8f86 0xc6cff003c03ff8f8

def z863 : W := mkw 0x00010420a4088c30 0x000010420a4088c3 0x51000023fc000c75 0x051000023fc000c7

def z864 : W := mkw 0x25f7ccbbab6e8f00 0xc25f7ccbbab6e8f0 0x7cffde3f83ff8f86 0xd7cffde3f83ff8f8

def z865 : W := mkw 0x63ae7ac002f37000 0x363ae7ac002f3700 0x8effffc003fff008 0xf8effffc003fff00

def z866 : W := mkw 0x1f3ffdbf78220004 0x51f3ffdbf7822000 0xf0bffffffc000000 0xff0bffffffc00000

def z867 : W := mkw 0x00034ca128000000 0x000034ca12800000 0xdbc7ffe3fc007c7d 0xbdbc7ffe3fc007c7

def z868 : W := mkw 0x00f58030034c0a00 0x000f58030034c0a0 0x6cffc03c03ff8f86 0xc6cffc03c03ff8f8

def z869 : W := mkw 0x60c0024087fffff5 0xd60c0024087fffff 0x0f40000003ffffff 0x00f40000003fffff

def z870 : W := mkw 0x63f6dac003773000 0x363f6dac00377300 0x8effffc003fff008 0xf8effffc003fff00

def z871 : W := mkw 0x033ef98a10000000 0x0033ef98a1000000 0x90bfffc39c000000 0xf90bfffc39c00000

def z872 : W := mkw 0x3ff7dcbbab6e8f00 0xc3ff7dcbbab6e8f0 0xfcffffffffff8f86 0xffcffffffffff8f8

def z873 : W := mkw 0x25f7c03b876e8f10 0xc25f7c03b876e8f1 0x7dffc03fffff8ff7 0xc7dffc03fffff8ff

def z874 : W := mkw 0x6d5af60fe1b6e5e1 0xc6d5af60fe1b6e5e 0x1300fe03e007f079 0x31300fe03e007f07

def z875 : W := mkw 0x1f3cb35ed43bbc34 0x51f3cb35ed43bbc3 0x2b78001c007ffc7d 0x42b78001c007ffc7

def z876 : W := mkw 0xca083bc4409170c1 0x3ca083bc4409170c 0x82003fc000007008 0x382003fc00000700

def z877 : W := mkw 0x48093624609868e1 0x048093624609868e 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z878 : W := mkw 0xc8ad373472d86ae3 0x0c8ad373472d86ae 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z879 : W := mkw 0x00400240853fbd34 0x500400240853fbd3 0x0f40000003ffffff 0x00f40000003fffff

def z880 : W := mkw 0x3fbffdbf7a400200 0x83fbffdbf7a40020 0xf0bffffffc000000 0xff0bffffffc00000

def z881 : W := mkw 0x5fbffdbf7ac84ae1 0x05fbffdbf7ac84ae 0xf5bfffffff800ff7 0xff5bfffffff800ff

def z882 : W := mkw 0x08034ef1ac3bbe35 0x508034ef1ac3bbe3 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z883 : W := mkw 0x00034ae1843bbc10 0x500034ae1843bbc1 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z884 : W := mkw 0x05f7c03b834c8f00 0x005f7c03b834c8f0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z885 : W := mkw 0x48ac3254c6fbfef5 0x548ac3254c6fbfef 0x2f78001c03ffffff 0x42f78001c03fffff

def z886 : W := mkw 0x3ac83d84fb6e8f00 0xc3ac83d84fb6e8f0 0x8c403fc07fff8f86 0x38c403fc07fff8f8

def z887 : W := mkw 0x00024ac18c3bbc34 0x500024ac18c3bbc3 0x0b400000007ffc7d 0x00b400000007ffc7

def z888 : W := mkw 0xebfcb11e53c443c3 0x2ebfcb11e53c443c 0x2438001c03800382 0x42438001c0380038

def z889 : W := mkw 0x1fbffdbf7a400200 0x01fbffdbf7a40020 0xf4bfffffff800382 0xff4bfffffff80038

def z890 : W := mkw 0x40ad363022d86a20 0x040ad363022d86a2 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z891 : W := mkw 0x5fbffdbf7ac042c1 0x05fbffdbf7ac042c 0xffffffffff807fff 0xfffffffffff807ff

def z892 : W := mkw 0x48a5163022d86ae1 0x048a5163022d86ae 0x6fff1e3c03f87fff 0xd6fff1e3c03f87ff

def z893 : W := mkw 0x23024ac000333000 0x323024ac00033300 0x8ac7ffc0007ff008 0xb8ac7ffc0007ff00

def z894 : W := mkw 0xe3d2cbc003f77000 0x3e3d2cbc003f7700 0x8ec7ffc003fff008 0xb8ec7ffc003fff00

def z895 : W := mkw 0x25f7c8bb8b6e8f04 0xd25f7c8bb8b6e8f0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z896 : W := mkw 0xe3fcb34ed7f7f5d2 0x3e3fcb34ed7f7f5d 0x2f78001c03ffffff 0x42f78001c03fffff

def z897 : W := mkw 0x17034ee1ac3bbc34 0x517034ee1ac3bbc3 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z898 : W := mkw 0x9752c9cb9d279516 0x59752c9cb9d27951 0x9000c1c39c078000 0x09000c1c39c07800

def z899 : W := mkw 0xe3fefbc443f770c0 0x3e3fefbc443f770c 0xaeffffdc03fff38a 0xfaeffffdc03fff38

def z900 : W := mkw 0x48083644649170f1 0x048083644649170f 0x83003fc07c007079 0x383003fc07c00707

def z901 : W := mkw 0x9f7ffdbf79844000 0x09f7ffdbf7984400 0xf4bfffffff800000 0xff4bfffffff80000

def z902 : W := mkw 0xca083fc4749170f3 0x3ca083fc4749170f 0x83003fc07c007079 0x383003fc07c00707

def z903 : W := mkw 0x3ffffdbf7b6e0a00 0x03ffffdbf7b6e0a0 0xfcffffffffff8f86 0xffcffffffffff8f8

def z904 : W := mkw 0x020b7da128000000 0x0020b7da12800000 0xd087ffe3fc000000 0xbd087ffe3fc00000

def z905 : W := mkw 0x00024ac18c33b414 0x500024ac18c33b41 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z906 : W := mkw 0x0052c00a81268500 0x00052c00a8126850 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z907 : W := mkw 0xe3ee7bc003f77000 0x3e3ee7bc003f7700 0x8e473fc003fff008 0x38e473fc003fff00

def z908 : W := mkw 0xc2083bc4409170c0 0x3c2083bc4409170c 0x83003fc060007079 0x383003fc06000707

def z909 : W := mkw 0x25f7c031036e0a00 0xc25f7c031036e0a0 0x6cffc03c03ff8f86 0xc6cffc03c03ff8f8

def z910 : W := mkw 0x000002408411b434 0x1000002408411b43 0x0b4000000007fc7d 0x00b4000000007fc7

def z911 : W := mkw 0x20d3c02b836e8f00 0xc20d3c02b836e8f0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z912 : W := mkw 0xe3ae7bc002f37000 0x3e3ae7bc002f3700 0x8ac7ffc0007ff008 0xb8ac7ffc0007ff00

def z913 : W := mkw 0x25f5843baf4c8f34 0xc25f5843baf4c8f3 0x7538003fff800ff7 0x47538003fff800ff

def z914 : W := mkw 0x00034ee12c333034 0x100034ee12c33303 0xdbc7ffe3fc7ff079 0xbdbc7ffe3fc7ff07

def z915 : W := mkw 0x00010ca128000000 0x000010ca12800000 0xd0003fe3fc000000 0x3d0003fe3fc00000

def z916 : W := mkw 0x3fbffdbf7a6a0a00 0xc3fbffdbf7a6a0a0 0xfcfffffffff80f86 0xffcfffffffff80f8

def z917 : W := mkw 0x40ad323002d86ae1 0x040ad323002d86ae 0x6fff3e3c03f87fff 0xf6fff3e3c03f87ff

def z918 : W := mkw 0x21f7c030836e8f00 0xc21f7c030836e8f0 0x6cffc03c03ff8f86 0xc6cffc03c03ff8f8

def z919 : W := mkw 0xdf3ffdbf78804000 0x2df3ffdbf7880400 0xf0bffffffc000000 0xff0bffffffc00000

def z920 : W := mkw 0x1712cd8b38000000 0x01712cd8b3800000 0x9000ffc3fc000000 0x39000ffc3fc00000

def z921 : W := mkw 0x00034ee0a43bbc30 0x100034ee0a43bbc3 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z922 : W := mkw 0x1f3ffdbf780001c2 0x01f3ffdbf780001c 0xf0bffffffc000382 0xff0bffffffc00038

def z923 : W := mkw 0x00e50030834c8f00 0x000e50030834c8f0 0x6cff003c03ff8f86 0xc6cff003c03ff8f8

def z924 : W := mkw 0xc0c0024087d5f5d2 0x0c0c0024087d5f5d 0x0f40000003ffffff 0x00f40000003fffff

def z925 : W := mkw 0x08034cb568000000 0x008034cb56800000 0xf087fffffc000000 0xbf087fffffc00000

def z926 : W := mkw 0xe3fefbc10bf77004 0x7e3fefbc10bf7700 0x8effffc003fff008 0xf8effffc003fff00

def z927 : W := mkw 0xe7fefbcb03f77000 0x3e7fefbcb03f7700 0x9effffc383fff008 0xf9effffc383fff00

def z928 : W := mkw 0x000002408419bc34 0x5000002408419bc3 0x0300000000007c7d 0x00300000000007c7

def z929 : W := mkw 0x3752c9cb9d279514 0xd3752c9cb9d27951 0x9000c1c39c078000 0x09000c1c39c07800

def z930 : W := mkw 0xebfefbc443f770c1 0x3ebfefbc443f770c 0x8effffc003fff008 0xf8effffc003fff00

def z931 : W := mkw 0xca083fc46c9170f5 0x3ca083fc46c9170f 0x83003fc07c007079 0x383003fc07c00707

def z932 : W := mkw 0x1c034cb128000000 0x01c034cb12800000 0xd087ffe3fc000000 0xbd087ffe3fc00000

def z933 : W := mkw 0x6da75eb12a7a2a25 0xd6da75eb12a7a2a2 0x00071e0000780000 0x100071e000078000

def z934 : W := mkw 0xe1fef24003f77000 0x3e1fef24003f7700 0x0efffe0003fff008 0xf0efffe0003fff00

def z935 : W := mkw 0x37f7c13b936e8f00 0xc37f7c13b936e8f0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z936 : W := mkw 0xc0024ac000b37000 0x3c0024ac000b3700 0x8ac7ffc0007ff008 0xb8ac7ffc0007ff00

def z937 : W := mkw 0xe3fefbce57f770d2 0x3e3fefbce57f770d 0xfffffffffffff079 0xffffffffffffff07

def z938 : W := mkw 0x3ffef99e53660300 0x83ffef99e5366030 0xacffffdc03ff8382 0xfacffffdc03ff838

def z939 : W := mkw 0x25f7c03b976e8f12 0xc25f7c03b976e8f1 0x7cffc03f9fff8f86 0xc7cffc03f9fff8f8

def z940 : W := mkw 0x0c01043fec088ff5 0xc0c01043fec088ff 0x7100003ffc000ff7 0x07100003ffc000ff

def z941 : W := mkw 0xe3fefbc003f77000 0x3e3fefbc003f7700 0x8207ffc0007ff008 0x38207ffc0007ff00

def z942 : W := mkw 0xfffffdbf7be64000 0x2fffffdbf7be6400 0xfcffffffffff8000 0xffcffffffffff800

def z943 : W := mkw 0x1e19bdbf78000000 0x01e19bdbf7800000 0xf0b8fffffc000000 0xff0b8fffffc00000

def z944 : W := mkw 0x00024ec0ac33b434 0x100024ec0ac33b43 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z945 : W := mkw 0x1f37ddbb38000000 0x01f37ddbb3800000 0xd087ffe3fc000000 0xbd087ffe3fc00000

def z946 : W := mkw 0x40ae720002f26000 0x040ae720002f2600 0x0efffe0003fff008 0xf0efffe0003fff00

def z947 : W := mkw 0x3f3ffdbf78220000 0xc3f3ffdbf7822000 0xf0bffffffc000000 0xff0bffffffc00000

def z948 : W := mkw 0x1737cdbb38000000 0x01737cdbb3800000 0xf0bffffffc000000 0xff0bffffffc00000

def z949 : W := mkw 0x1f2f7cb568000000 0x01f2f7cb56800000 0xf0bffffffc000000 0xff0bffffffc00000

def z950 : W := mkw 0x00800240867bbe34 0x500800240867bbe3 0x0f40000003ffffff 0x00f40000003fffff

def z951 : W := mkw 0x25f48eda2f553334 0x925f48eda2f55333 0xa7383fdc7f8073fb 0x7a7383fdc7f8073f

def z952 : W := mkw 0x805befaf79be69e6 0x5805befaf79be69e 0x243f1e1c03f80382 0x5243f1e1c03f8038

def z953 : W := mkw 0x25f6c01a83668700 0x825f6c01a8366870 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z954 : W := mkw 0x25f7c03b876e8f34 0xc25f7c03b876e8f3 0x7dffc03f83ff8ff7 0xc7dffc03f83ff8ff

def z955 : W := mkw 0xe3f6dbc003773000 0x3e3f6dbc00377300 0x8cffdfc003ff8000 0xd8cffdfc003ff800

def z956 : W := mkw 0x25f5803a836e8f00 0xc25f5803a836e8f0 0x6cff003c03ff8f86 0xc6cff003c03ff8f8

def z957 : W := mkw 0x6dad363462d86ae1 0x86dad363462d86ae 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z958 : W := mkw 0x80082bc4549170d2 0x180082bc4549170d 0x83003fc07c007079 0x383003fc07c00707

def z959 : W := mkw 0xc33efbc000b37000 0x3c33efbc000b3700 0x8affffc0007ff008 0xf8affffc0007ff00

def z960 : W := mkw 0xa5af617556eb5ad2 0xca5af617556eb5ad 0x830721c07c787079 0x2830721c07c78707

def z961 : W := mkw 0xe3fefbca13f77000 0x3e3fefbca13f7700 0x9effffc39ffff008 0xf9effffc39ffff00

def z962 : W := mkw 0x1f3ef99f58000000 0x01f3ef99f5800000 0xb0bfffdf9c000000 0xfb0bfffdf9c00000

def z963 : W := mkw 0x0b3ffdb568000000 0x00b3ffdb56800000 0xf0bffffffc000000 0xff0bffffffc00000

def z964 : W := mkw 0x00024ec1ac33b434 0x500024ec1ac33b43 0x9bc7ffc3fc7ff079 0xb9bc7ffc3fc7ff07

def z965 : W := mkw 0xc000024084bbfc34 0x7c000024084bbfc3 0x0b400000007ffc7d 0x00b400000007ffc7

def z966 : W := mkw 0xe3fefbc003f77000 0x3e3fefbc003f7700 0xdeffffe3fffff008 0xfdeffffe3fffff00

def z967 : W := mkw 0x805aebce51b771c2 0x1805aebce51b771c 0xaeffffdc03fff38a 0xfaeffffdc03fff38

def z968 : W := mkw 0x03265ac000333000 0x103265ac00033300 0x8ac7ffc0007ff008 0xb8ac7ffc0007ff00

def z969 : W := mkw 0x00024ac004333010 0x100024ac00433301 0x8bc7ffc07c7ff079 0xb8bc7ffc07c7ff07

def z970 : W := mkw 0x21f7cca12b660000 0x021f7cca12b66000 0xdcffffe3ffff8000 0xfdcffffe3ffff800

def z971 : W := mkw 0x63a65ac002733000 0x363a65ac00273300 0x0a471e00007ff008 0x10a471e00007ff00

def z972 : W := mkw 0x8058a14a8585d510 0x08058a14a8585d51 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z973 : W := mkw 0x1a083d8478000000 0x01a083d847800000 0xd080ffe3fc000000 0xbd080ffe3fc00000

def z974 : W := mkw 0x04034cbb28000000 0x004034cbb2800000 0xf087fffffc000000 0xbf087fffffc00000

def z975 : W := mkw 0x00024c8128000000 0x000024c812800000 0x9000ffc3fc000000 0x39000ffc3fc00000

def z976 : W := mkw 0x25e74031836e8f00 0xc25e74031836e8f0 0x6cff003c03ff8f86 0xc6cff003c03ff8f8

def z977 : W := mkw 0x1f3ffdb128000000 0x01f3ffdb12800000 0xd0bfffe3fc000000 0xfd0bfffe3fc00000

def z978 : W := mkw 0xe3fefbc453f770c2 0x3e3fefbc453f770c 0x8effffc003fff008 0xf8effffc003fff00

def z979 : W := mkw 0x6ba75eb12a7a2a25 0x76ba75eb12a7a2a2 0x00071e0000780000 0x100071e000078000

def z980 : W := mkw 0x00010461ac099c34 0x400010461ac099c3 0xd30021e3fc007c7d 0x2d30021e3fc007c7

def z981 : W := mkw 0x804002408595f5f6 0x1804002408595f5f 0x0f4000000387ffff 0x00f4000000387fff

def z982 : W := mkw 0xc0083344549170d2 0x0c0083344549170d 0x83003fc07c007079 0x383003fc07c00707

def z983 : W := mkw 0x00a50270867bbe34 0x500a50270867bbe3 0x6fff003c03ffffff 0xc6fff003c03fffff

def z984 : W := mkw 0x5fbffdbf7a400201 0x05fbffdbf7a40020 0xf0bffffffc000000 0xff0bffffffc00000

def z985 : W := mkw 0x1a093da578000000 0x01a093da57800000 0xd0003fe3fc000000 0x3d0003fe3fc00000

def z986 : W := mkw 0x1f3ef99e50000000 0x01f3ef99e5000000 0xf0bffffffc000000 0xff0bffffffc00000

def z987 : W := mkw 0x000002408433b434 0x5000002408433b43 0x030000000007f079 0x0030000000007f07

def z988 : W := mkw 0x1c01043ffc088df6 0x41c01043ffc088df 0x7100003ffc000ff7 0x07100003ffc000ff

def z989 : W := mkw 0xe3fefb8003f66000 0x3e3fefb8003f6600 0x0cffde0003ff8000 0xd0cffde0003ff800

def z990 : W := mkw 0x20c00240877fbc34 0x520c00240877fbc3 0x0f40000003fffc7d 0x00f40000003fffc7

def z991 : W := mkw 0x00024ac000333000 0x100024ac00033300 0xdac7ffe3fc7ff008 0xbdac7ffe3fc7ff00

def z992 : W := mkw 0x5f3ffdbf788040c1 0x05f3ffdbf788040c 0xf0bffffffc000000 0xff0bffffffc00000

def z993 : W := mkw 0x1f3ffdbf788040c0 0x01f3ffdbf788040c 0xf4bfffffff800382 0xff4bfffffff80038

def z994 : W := mkw 0x8058a144c585d4d0 0x08058a144c585d4d 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z995 : W := mkw 0xa358a14ed585d5d2 0x2a358a14ed585d5d 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z996 : W := mkw 0x00010421a0088c20 0x400010421a0088c2 0x51000023e0000c75 0x051000023e0000c7

def z997 : W := mkw 0x25f7c03b83668500 0x025f7c03b8366850 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z998 : W := mkw 0x25f6c00b83668500 0xc25f6c00b8366850 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z999 : W := mkw 0xe3fcb34003f77000 0x3e3fcb34003f7700 0x0eff3e0003fff008 0xf0eff3e0003fff00

def z1000 : W := mkw 0xa0424ac001373000 0x3a0424ac00137300 0x8ac7ffc0007ff008 0xb8ac7ffc0007ff00

def z1001 : W := mkw 0xb752c9cb9d279512 0x3b752c9cb9d27951 0x9000c1c39c078000 0x09000c1c39c07800

def z1002 : W := mkw 0x8052c9ca95279512 0x18052c9ca9527951 0x9000c1c39c078000 0x09000c1c39c07800

def z1003 : W := mkw 0x20e74031836e8f00 0xc20e74031836e8f0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z1004 : W := mkw 0x1c01043ffc088ff3 0x01c01043ffc088ff 0x7100003ffc000ff7 0x07100003ffc000ff

def z1005 : W := mkw 0x00010660a43bbc34 0x500010660a43bbc3 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z1006 : W := mkw 0xbffffdbf7bc443c2 0x8bffffdbf7bc443c 0xf4bfffffff800382 0xff4bfffffff80038

def z1007 : W := mkw 0x21a64ac002733000 0x121a64ac00273300 0x8ac7ffc0007ff008 0xb8ac7ffc0007ff00

def z1008 : W := mkw 0x800a6bc000b37000 0x1800a6bc000b3700 0x8ac7ffc0007ff008 0xb8ac7ffc0007ff00

def z1009 : W := mkw 0x000002408419bc30 0x0000002408419bc3 0x0b400000007ffc7d 0x00b400000007ffc7

def z1010 : W := mkw 0x8052cbc001373000 0x18052cbc00137300 0x8ac7ffc0007ff008 0xb8ac7ffc0007ff00

def z1011 : W := mkw 0x1f12dd8b38000000 0x01f12dd8b3800000 0x9000dfc39c000000 0x19000dfc39c00000

def z1012 : W := mkw 0x1b3efd8e78000000 0x01b3efd8e7800000 0xf0bffffffc000000 0xff0bffffffc00000

def z1013 : W := mkw 0xc8fcb35e53d573c3 0x0c8fcb35e53d573c 0xaeffffdc03fff38a 0xfaeffffdc03fff38

def z1014 : W := mkw 0x073ffdbb28000000 0x0073ffdbb2800000 0xf0bffffffc000000 0xff0bffffffc00000

def z1015 : W := mkw 0xe0e4124003f77000 0x3e0e4124003f7700 0x0e471e0003fff008 0x10e471e0003fff00

def z1016 : W := mkw 0x00010421ac088c34 0x400010421ac088c3 0x100000039c000000 0x0100000039c00000

def z1017 : W := mkw 0x3ff7ddbbbb6e8f00 0xc3ff7ddbbbb6e8f0 0xfcffdfff9fff8f86 0xdfcffdfff9fff8f8

def z1018 : W := mkw 0x3df7c43bab6e8f00 0xc3df7c43bab6e8f0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z1019 : W := mkw 0x08034cb568080ae1 0x008034cb568080ae 0xf187fffffc000ff7 0xbf187fffffc000ff

def z1020 : W := mkw 0xe3f6dac003f77000 0x3e3f6dac003f7700 0x0effde0003fff008 0xd0effde0003fff00

def z1021 : W := mkw 0x9f7ffdbf79040102 0x09f7ffdbf7904010 0xf0bffffffc000000 0xff0bffffffc00000

def z1022 : W := mkw 0x0052cac001373000 0x10052cac00137300 0x8effffc003fff008 0xf8effffc003fff00

def z1023 : W := mkw 0x20400240853fbd34 0xd20400240853fbd3 0x0b400000007ffc7d 0x00b400000007ffc7

def z1024 : W := mkw 0x0137cca128000000 0x00137cca12800000 0xd0bfffe3fc000000 0xfd0bfffe3fc00000

def z1025 : W := mkw 0x000002408411b410 0x0000002408411b41 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z1026 : W := mkw 0x000b6ca5688040c0 0x0000b6ca5688040c 0xffffffffff807fff 0xfffffffffff807ff

def z1027 : W := mkw 0x1f3ffdbf78000300 0x81f3ffdbf7800030 0xf0bffffffc000382 0xff0bffffffc00038

def z1028 : W := mkw 0x35f7c03b9b6e8f00 0xc35f7c03b9b6e8f0 0x7cffc03f9fff8f86 0xc7cffc03f9fff8f8

def z1029 : W := mkw 0xa37efbc001373000 0x3a37efbc00137300 0x8affffc0007ff008 0xf8affffc0007ff00

def z1030 : W := mkw 0x1f3ffdbf78220000 0x01f3ffdbf7822000 0xf8fffffffc7f8000 0xff8fffffffc7f800

def z1031 : W := mkw 0x48083644649170f5 0x148083644649170f 0x03003e0060007079 0x303003e006000707

def z1032 : W := mkw 0x48a5163022582a21 0x048a5163022582a2 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z1033 : W := mkw 0x0019a52ffc088c34 0x40019a52ffc088c3 0xf1b8e1fffc000c75 0xef1b8e1fffc000c7

def z1034 : W := mkw 0x1f3ffdbf78080824 0x41f3ffdbf7808082 0xf0bffffffc000000 0xff0bffffffc00000

def z1035 : W := mkw 0x3ffdb53ffb4c8f00 0xc3ffdb53ffb4c8f0 0x7438003fff800f86 0x47438003fff800f8

def z1036 : W := mkw 0xc8fdb53ef7cccff3 0x0c8fdb53ef7cccff 0x7538003fff800ff7 0x47538003fff800ff

def z1037 : W := mkw 0x08010435ec088c34 0x408010435ec088c3 0x7100003ffc000c75 0x07100003ffc000c7

def z1038 : W := mkw 0x00010431ac088e34 0x400010431ac088e3 0x7100003ffc000ff7 0x07100003ffc000ff

def z1039 : W := mkw 0xf7fefbca13f77000 0x3f7fefbca13f7700 0x8effffc003fff008 0xf8effffc003fff00

def z1040 : W := mkw 0xc8083644649170f3 0x0c8083644649170f 0x03003e0060007079 0x303003e006000707

def z1041 : W := mkw 0x1f3ffdbf78080820 0x01f3ffdbf7808082 0xf1bffffffc000c75 0xff1bffffffc000c7

def z1042 : W := mkw 0x67f7d03b836e8f00 0xe67f7d03b836e8f0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z1043 : W := mkw 0x8040024085b7f5d2 0x18040024085b7f5d 0x0f40000003ffffff 0x00f40000003fffff

def z1044 : W := mkw 0x00034ee1ac19bc30 0x000034ee1ac19bc3 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z1045 : W := mkw 0x4080024086fbfc34 0x54080024086fbfc3 0x0f40000003fffc7d 0x00f40000003fffc7

def z1046 : W := mkw 0xe3fefbca03f77100 0x3e3fefbca03f7710 0xaeffffdc03fff38a 0xfaeffffdc03fff38

def z1047 : W := mkw 0x7fbffdbf7a400000 0x27fbffdbf7a40000 0xf0bffffffc000000 0xff0bffffffc00000

def z1048 : W := mkw 0x1f2f7db578000000 0x01f2f7db57800000 0xd087ffe3fc000000 0xbd087ffe3fc00000

def z1049 : W := mkw 0x1f37ddbb38000000 0x01f37ddbb3800000 0xf0bfdfff9c000000 0xdf0bfdfff9c00000

def z1050 : W := mkw 0x25f7c03b836e8f00 0xc25f7c03b836e8f0 0x343fc01f83ff8382 0x4343fc01f83ff838

def z1051 : W := mkw 0x0d3ff53f70000000 0x00d3ff53f7000000 0xf0bffffffc000000 0xff0bffffffc00000

def z1052 : W := mkw 0x25f7c43ba36e8f20 0xc25f7c43ba36e8f2 0x7dffc03fe3ff8ff7 0xc7dffc03fe3ff8ff

def z1053 : W := mkw 0x0000024000333000 0x1000002400033300 0x0ac73e00007ff008 0xb0ac73e00007ff00

def z1054 : W := mkw 0x00a64ac002733000 0x100a64ac00273300 0x8effffc003fff008 0xf8effffc003fff00

def z1055 : W := mkw 0x1f3ffdbf78080a21 0x01f3ffdbf78080a2 0xf0bffffffc000000 0xff0bffffffc00000

def z1056 : W := mkw 0xab53cdf4612f1ae1 0x3ab53cdf4612f1ae 0xe100c1fc60078ff7 0x0e100c1fc60078ff

def z1057 : W := mkw 0x0002488000000000 0x0000248800000000 0xd087ffe3fc000000 0xbd087ffe3fc00000

def z1058 : W := mkw 0xa352cbc001373000 0x3a352cbc00137300 0x8007dfc0007f8000 0x18007dfc0007f800

def z1059 : W := mkw 0x5792cb8b1ad86ae1 0x05792cb8b1ad86ae 0x9f40c1c39ff87fff 0x09f40c1c39ff87ff

def z1060 : W := mkw 0x25f7c8bb836e8f00 0xc25f7c8bb836e8f0 0xfcffffff83ff8f86 0xffcffffff83ff8f8

def z1061 : W := mkw 0xcaad373462d86ae1 0x2caad373462d86ae 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z1062 : W := mkw 0x58ad36347ad86ae1 0x058ad36347ad86ae 0x6fff3e3c7ff87fff 0xf6fff3e3c7ff87ff

def z1063 : W := mkw 0xc258b14ed585d5d2 0x2c258b14ed585d5d 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z1064 : W := mkw 0xf7fefbcf5bf77000 0x3f7fefbcf5bf7700 0xfefffffffffff008 0xffefffffffffff00

def z1065 : W := mkw 0xa0c0024087fffff6 0xda0c0024087fffff 0x0f40000003ffffff 0x00f40000003fffff

def z1066 : W := mkw 0x5cad36356ad86ae1 0x05cad36356ad86ae 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z1067 : W := mkw 0xa558a14ed585d5d2 0x8a558a14ed585d5d 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z1068 : W := mkw 0xe0c0024087fffff3 0xce0c0024087fffff 0x0f40000003ffffff 0x00f40000003fffff

def z1069 : W := mkw 0xe3fefbc007f770d2 0x3e3fefbc007f770d 0x8fffffc003fff079 0xf8fffffc003fff07

def z1070 : W := mkw 0x2df7c43ba36e8f21 0xc2df7c43ba36e8f2 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z1071 : W := mkw 0x0801043ee0088fe1 0x00801043ee0088fe 0x7100003fe0000ff7 0x07100003fe0000ff

def z1072 : W := mkw 0xa3f6cbc003773000 0x3a3f6cbc00377300 0x8effffc003fff008 0xf8effffc003fff00

def z1073 : W := mkw 0x80082744749170f2 0x080082744749170f 0x83003fc07c007079 0x383003fc07c00707

def z1074 : W := mkw 0x2553c02b812e8d00 0xc2553c02b812e8d0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z1075 : W := mkw 0x1c1bedbf78000000 0x01c1bedbf7800000 0xf0bffffffc000000 0xff0bffffffc00000

def z1076 : W := mkw 0x6df7d03b836e8f01 0xc6df7d03b836e8f0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z1077 : W := mkw 0xe3fefbc457f770d2 0x3e3fefbc457f770d 0xeffffffc7fffffff 0xfeffffffc7ffffff

def z1078 : W := mkw 0xebfefbd443f77000 0x3ebfefbd443f7700 0xaeffffdc03fff008 0xfaeffffdc03fff00

def z1079 : W := mkw 0x25f6cada03773300 0x925f6cada0377330 0xaeffffdc03fff38a 0xfaeffffdc03fff38

def z1080 : W := mkw 0x25f4825a877fbf34 0xd25f4825a877fbf3 0x2f78001c03ffffff 0x42f78001c03fffff

def z1081 : W := mkw 0x25a74271867bbe34 0xd25a74271867bbe3 0x0b470000007ffc7d 0x00b470000007ffc7

def z1082 : W := mkw 0x00000240843bbf34 0xd00000240843bbf3 0x0b400000007fffff 0x00b400000007ffff

def z1083 : W := mkw 0x17034ca128000000 0x017034ca12800000 0xd087ffe3fc000000 0xbd087ffe3fc00000

def z1084 : W := mkw 0x1712c98b18000000 0x01712c98b1800000 0x9087ffc39c000000 0xb9087ffc39c00000

def z1085 : W := mkw 0x1f3ffdbf780000c0 0x01f3ffdbf780000c 0xf1bffffffc000ff7 0xff1bffffffc000ff

def z1086 : W := mkw 0x0001042ffc088c34 0x40001042ffc088c3 0x7100003ffc000c75 0x07100003ffc000c7

def z1087 : W := mkw 0xc04002408595f5f3 0x0c04002408595f5f 0x0f4000000387ffff 0x00f4000000387fff

def z1088 : W := mkw 0xa5f7c13b936e8f02 0xca5f7c13b936e8f0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z1089 : W := mkw 0x0818b50e70000000 0x00818b50e7000000 0xf0b8fffffc000000 0xff0b8fffffc00000

def z1090 : W := mkw 0x1f3ffdbf78080800 0x01f3ffdbf7808080 0xf8fffffffc780c04 0xff8fffffffc780c0

def z1091 : W := mkw 0x20c24ac003773000 0x120c24ac00377300 0x8ec7ffc003fff008 0xb8ec7ffc003fff00

def z1092 : W := mkw 0xa35aebc001b77000 0x3a35aebc001b7700 0x8effffc003fff008 0xf8effffc003fff00

def z1093 : W := mkw 0x1f3ffdbf780002c1 0x01f3ffdbf780002c 0xf0bffffffc000382 0xff0bffffffc00038

def z1094 : W := mkw 0x0401043ba8088f24 0xc0401043ba8088f2 0x7000003f80000f86 0x07000003f80000f8

def z1095 : W := mkw 0x1f3cbd9e78000000 0x01f3cbd9e7800000 0xf0b8fffffc000000 0xff0b8fffffc00000

def z1096 : W := mkw 0x0401043bac088c34 0x40401043bac088c3 0x7100003ffc000c75 0x07100003ffc000c7

def z1097 : W := mkw 0x0058a10ed184c5c0 0x00058a10ed184c5c 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z1098 : W := mkw 0x00034021802a8c00 0x400034021802a8c0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z1099 : W := mkw 0x0050804ed50595d2 0x00050804ed50595d 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z1100 : W := mkw 0x00010420a4088c34 0x400010420a4088c3 0x4100002060000c75 0x04100002060000c7

def z1101 : W := mkw 0x80082344549170f6 0x180082344549170f 0x830021c07c007079 0x2830021c07c00707

def z1102 : W := mkw 0x0313cda128000000 0x00313cda12800000 0xd087ffe3fc000000 0xbd087ffe3fc00000

def z1103 : W := mkw 0x48ad363462d86ae1 0x048ad363462d86ae 0x2f7f1e1c03f87fff 0x52f7f1e1c03f87ff

def z1104 : W := mkw 0x40824ac002f37000 0x140824ac002f3700 0x8ec7ffc003fff008 0xb8ec7ffc003fff00

def z1105 : W := mkw 0x80092565fc89dcf6 0x480092565fc89dcf 0xd30021e3fc007c7d 0x2d30021e3fc007c7

def z1106 : W := mkw 0x5fbffdbf7ac04000 0x05fbffdbf7ac0400 0xf4bfffffff800000 0xff4bfffffff80000

def z1107 : W := mkw 0x25f7c03b836e8f00 0xc25f7c03b836e8f0 0xfcffe1ffffff8f86 0xefcffe1ffffff8f8

def z1108 : W := mkw 0x1f1bfdaf78000000 0x01f1bfdaf7800000 0xd087ffe3fc000000 0xbd087ffe3fc00000

def z1109 : W := mkw 0xe0c24ac003f77000 0x3e0c24ac003f7700 0x0e471e0003fff008 0x10e471e0003fff00

def z1110 : W := mkw 0x1713cdabbc088c34 0x41713cdabbc088c3 0xd100c1e3fc000c75 0x0d100c1e3fc000c7

def z1111 : W := mkw 0xc8083644609170e1 0x3c8083644609170e 0x03003e0060007079 0x303003e006000707

def z1112 : W := mkw 0x1c01043ffc088f34 0xc1c01043ffc088f3 0x7100003ffc000ff7 0x07100003ffc000ff

def z1113 : W := mkw 0xc2083bc4509170c2 0x3c2083bc4509170c 0x82003fc000007008 0x382003fc00000700

def z1114 : W := mkw 0x00034caf78000000 0x000034caf7800000 0xf087fffffc000000 0xbf087fffffc00000

def z1115 : W := mkw 0xe0c0024087f7f410 0x3e0c0024087f7f41 0x0f40000003fffc7d 0x00f40000003fffc7

def z1116 : W := mkw 0x00034ee1ac3bbf34 0xd00034ee1ac3bbf3 0xdbc7ffe3fc7fffff 0xbdbc7ffe3fc7ffff

def z1117 : W := mkw 0x00010421ac088c34 0x400010421ac088c3 0xd180e1e3fc000c75 0xad180e1e3fc000c7

def z1118 : W := mkw 0x20800240867bbe34 0xd20800240867bbe3 0x0b400000007ffc7d 0x00b400000007ffc7

def z1119 : W := mkw 0xe0ee7ac003f77000 0x3e0ee7ac003f7700 0x8effffc003fff008 0xf8effffc003fff00

def z1120 : W := mkw 0xbffcb11e53c443c2 0x8bffcb11e53c443c 0x2438001c03800382 0x42438001c0380038

def z1121 : W := mkw 0x171af98b18000000 0x0171af98b1800000 0x9000ffc39c000000 0x39000ffc39c00000

def z1122 : W := mkw 0x00000240843bbef5 0x500000240843bbef 0x0b400000007fffff 0x00b400000007ffff

def z1123 : W := mkw 0x40ad323442d86ac0 0x040ad323442d86ac 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z1124 : W := mkw 0x21f7c02b836e8d00 0x421f7c02b836e8d0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z1125 : W := mkw 0x00000c8028000000 0x000000c802800000 0xd080ffe3fc000000 0xbd080ffe3fc00000

def z1126 : W := mkw 0xe3fefbc453f77000 0x3e3fefbc453f7700 0x8effffc07ffff008 0xf8effffc07ffff00

def z1127 : W := mkw 0xdffffdbf7bc443c3 0x0dffffdbf7bc443c 0xf4bfffffff800382 0xff4bfffffff80038

def z1128 : W := mkw 0xe0fcb34003f77000 0x3e0fcb34003f7700 0x8effffc003fff008 0xf8effffc003fff00

def z1129 : W := mkw 0x173ef98f58000000 0x0173ef98f5800000 0xf0bffffffc000000 0xff0bffffffc00000

def z1130 : W := mkw 0xe3fefbca13f77102 0x3e3fefbca13f7710 0x8effffc003fff008 0xf8effffc003fff00

def z1131 : W := mkw 0x25034ee1ac3bbc34 0xd25034ee1ac3bbc3 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z1132 : W := mkw 0x0453c03b812e8f00 0xc0453c03b812e8f0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z1133 : W := mkw 0x48ae78d5cee3d6d5 0x548ae78d5cee3d6d 0xb438c1df9f878382 0x4b438c1df9f87838

def z1134 : W := mkw 0xe3fefbc007f77034 0x3e3fefbc007f7703 0x8fffffc003fff079 0xf8fffffc003fff07

def z1135 : W := mkw 0x00010661ac19bc34 0x400010661ac19bc3 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z1136 : W := mkw 0x3ffffdbf7b6e0a00 0xc3ffffdbf7b6e0a0 0xfcffffffffff8000 0xffcffffffffff800

def z1137 : W := mkw 0x9a58b14ed585d5d2 0x09a58b14ed585d5d 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z1138 : W := mkw 0x033ef98000220000 0x0033ef9800022000 0x88ffffc0007f8000 0xf88ffffc0007f800

def z1139 : W := mkw 0x1712cbcb18333000 0x11712cbcb1833300 0x9ac7ffc39c7ff008 0xb9ac7ffc39c7ff00

def z1140 : W := mkw 0x48ac360462d060e1 0x048ac360462d060e 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z1141 : W := mkw 0x25f7c13b936e8f00 0xc25f7c13b936e8f0 0xfcffc1ff9fff8f86 0xcfcffc1ff9fff8f8

def z1142 : W := mkw 0xda083fc47c9170f3 0x0da083fc47c9170f 0x83003fc07c007079 0x383003fc07c00707

def z1143 : W := mkw 0xc3fefbc003d57000 0x0c3fefbc003d5700 0x8effffc003fff008 0xf8effffc003fff00

def z1144 : W := mkw 0x1f3ffdbf788040c0 0x01f3ffdbf788040c 0xf3bffffffc007079 0xff3bffffffc00707

def z1145 : W := mkw 0x00f4800a83448500 0x000f4800a8344850 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z1146 : W := mkw 0x40a65ac002733000 0x140a65ac00273300 0x8ac7ffc0007ff008 0xb8ac7ffc0007ff00

def z1147 : W := mkw 0x63a65a8002722000 0x363a65a800272200 0x08c7de00007f8000 0x908c7de00007f800

def z1148 : W := mkw 0x25a74cb12a6a0a00 0xc25a74cb12a6a0a0 0xd087ffe3fc780000 0xbd087ffe3fc78000

def z1149 : W := mkw 0x5aad373472d86ae1 0x05aad373472d86ae 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z1150 : W := mkw 0x04a7403b826a8f00 0xc04a7403b826a8f0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z1151 : W := mkw 0x1c010431ac088c34 0x41c010431ac088c3 0x51000023fc000c75 0x051000023fc000c7

def z1152 : W := mkw 0x08010434e4088ef1 0x008010434e4088ef 0x7100003ffc000ff7 0x07100003ffc000ff

def z1153 : W := mkw 0x1a083d8e78000000 0x01a083d8e7800000 0xf0003ffffc000000 0x3f0003ffffc00000

def z1154 : W := mkw 0xa7f7c13b836e8f00 0xea7f7c13b836e8f0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z1155 : W := mkw 0x1c01043ffc088ef5 0x41c01043ffc088ef 0x7100003ffc000ff7 0x07100003ffc000ff

def z1156 : W := mkw 0x23f6d88003660000 0x023f6d8800366000 0x0cffde0003ff8000 0xd0cffde0003ff800

def z1157 : W := mkw 0xe3fefbc003f77000 0x3e3fefbc003f7700 0x843fdfc003ff8000 0x5843fdfc003ff800

def z1158 : W := mkw 0x00034ca128080824 0x400034ca12808082 0xd087ffe3fc000000 0xbd087ffe3fc00000

def z1159 : W := mkw 0x25f4801a03660300 0x825f4801a0366030 0x2c78001c03ff8382 0x42c78001c03ff838

def z1160 : W := mkw 0xc2083fc47c9170f6 0x3c2083fc47c9170f 0x83003fc07c007079 0x383003fc07c00707

def z1161 : W := mkw 0x00010ce1ac099c34 0x500010ce1ac099c3 0xd10001e3fc000c75 0x0d10001e3fc000c7

def z1162 : W := mkw 0x00024ac108333004 0x500024ac10833300 0x8ac7ffc0007ff008 0xb8ac7ffc0007ff00

def z1163 : W := mkw 0x000a6ac440b370c0 0x1000a6ac440b370c 0xeffffffc63ffffff 0xfeffffffc63fffff

def z1164 : W := mkw 0x1f37ddbf78000000 0x01f37ddbf7800000 0xf007dffffc000000 0x1f007dffffc00000

def z1165 : W := mkw 0xe3fcb34087fffc34 0x7e3fcb34087fffc3 0x0f78000003fffc7d 0x40f78000003fffc7

def z1166 : W := mkw 0x00010421ac088c34 0x400010421ac088c3 0x5bc02023fc007c7d 0xa5bc02023fc007c7

def z1167 : W := mkw 0x000002408433b414 0x5000002408433b41 0x0a400000007ff008 0x00a400000007ff00

def z1168 : W := mkw 0xa1feebc003f77000 0x1a1feebc003f7700 0x8effffc003fff008 0xf8effffc003fff00

def z1169 : W := mkw 0x63f6da8003762000 0x363f6da800376200 0x0007de00007f8000 0x10007de00007f800

def z1170 : W := mkw 0x00034261843bbc34 0x500034261843bbc3 0x0b470000007ffc7d 0x00b470000007ffc7

def z1171 : W := mkw 0x1f3db53ffc088c34 0x41f3db53ffc088c3 0x7138003ffc000c75 0x47138003ffc000c7

def z1172 : W := mkw 0x0058a14ed5059510 0x00058a14ed505951 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z1173 : W := mkw 0x0401043ffc088ff6 0xc0401043ffc088ff 0x7100003ffc000ff7 0x07100003ffc000ff

def z1174 : W := mkw 0x2152cac001373000 0x12152cac00137300 0x8ac7ffc0007ff008 0xb8ac7ffc0007ff00

def z1175 : W := mkw 0xf7fefbc10bf77000 0x3f7fefbc10bf7700 0x8effffc003fff008 0xf8effffc003fff00

def z1176 : W := mkw 0x1fbffdbf7ac84ac0 0x01fbffdbf7ac84ac 0xfffffffffff87fff 0xffffffffffff87ff

def z1177 : W := mkw 0x00010421a8088c00 0x400010421a8088c0 0x50000023fc000c04 0x050000023fc000c0

def z1178 : W := mkw 0xe3fefbc00ff77014 0x3e3fefbc00ff7701 0x8effffc01ffff008 0xf8effffc01ffff00

def z1179 : W := mkw 0x00010661ac19bc34 0x500010661ac19bc3 0x53000023fc007c7d 0x053000023fc007c7

def z1180 : W := mkw 0xfffefbdf5bf77000 0x3fffefbdf5bf7700 0xbeffffdf9ffff008 0xfbeffffdf9ffff00

def z1181 : W := mkw 0xeffefbde43f773c1 0xbeffefbde43f773c 0xaeffffdc03fff38a 0xfaeffffdc03fff38

def z1182 : W := mkw 0xe3fefbce57f771d2 0x3e3fefbce57f771d 0xafffffdc7ffff3fb 0xfafffffdc7ffff3f

def z1183 : W := mkw 0x08ad343462c84ac0 0x008ad343462c84ac 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z1184 : W := mkw 0xda083fc4789170e1 0x3da083fc4789170e 0x83003fc07c007079 0x383003fc07c00707

def z1185 : W := mkw 0xe0daebc003f77000 0x3e0daebc003f7700 0x8effffc003fff008 0xf8effffc003fff00

def z1186 : W := mkw 0x08a5063462582ae1 0x008a5063462582ae 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z1187 : W := mkw 0xa3fef9c003e75000 0x0a3fef9c003e7500 0x8effffc003fff008 0xf8effffc003fff00

def z1188 : W := mkw 0x1c01043ba8088f00 0xc1c01043ba8088f0 0x7000003f80000f86 0x07000003f80000f8

def z1189 : W := mkw 0x08275cb128000000 0x008275cb12800000 0xd087ffe3fc000000 0xbd087ffe3fc00000

def z1190 : W := mkw 0xe3fefbc007f77010 0x3e3fefbc007f7701 0x8fffffc07ffff079 0xf8fffffc07ffff07

def z1191 : W := mkw 0xc8083744609170e1 0x0c8083744609170e 0x83003fc060007079 0x383003fc06000707

def z1192 : W := mkw 0xa552c9cb9d279516 0xda552c9cb9d27951 0x9000c1c39c078000 0x09000c1c39c07800

def z1193 : W := mkw 0x00a5003082488e00 0x000a5003082488e0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z1194 : W := mkw 0x60ec320003f66000 0x060ec320003f6600 0x0eff3e0003fff008 0xf0eff3e0003fff00

def z1195 : W := mkw 0x21f7c03a836e8f00 0x021f7c03a836e8f0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z1196 : W := mkw 0x21f6c00a836e8f00 0xc21f6c00a836e8f0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z1197 : W := mkw 0x00274cb128000000 0x000274cb12800000 0xf0bffffffc000000 0xff0bffffffc00000

def z1198 : W := mkw 0x8050814a95059512 0x08050814a9505951 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z1199 : W := mkw 0x25d2c00b836e8f00 0xc25d2c00b836e8f0 0x7cf8c03f83ff8f86 0xc7cf8c03f83ff8f8

def z1200 : W := mkw 0x1f3efd8f78000000 0x01f3efd8f7800000 0x90bfffc3fc000000 0xf90bfffc3fc00000

def z1201 : W := mkw 0x171bedaf78000000 0x0171bedaf7800000 0xf0bffffffc000000 0xff0bffffffc00000

def z1202 : W := mkw 0x80424ac001b77000 0x180424ac001b7700 0x8ec7ffc003fff008 0xb8ec7ffc003fff00

def z1203 : W := mkw 0x400a7ac000b37000 0x1400a7ac000b3700 0x8ac7ffc0007ff008 0xb8ac7ffc0007ff00

def z1204 : W := mkw 0x1c2f7cbf78000000 0x01c2f7cbf7800000 0xf0bffffffc000000 0xff0bffffffc00000

def z1205 : W := mkw 0x21fef00003660000 0x021fef0000366000 0x0cfffe0003ff8000 0xf0cfffe0003ff800

def z1206 : W := mkw 0x00000240843bbdf6 0x500000240843bbdf 0x0b400000007fffff 0x00b400000007ffff

def z1207 : W := mkw 0x7fa75eb12a7a2a21 0xc7fa75eb12a7a2a2 0x00071e0000780000 0x100071e000078000

def z1208 : W := mkw 0x27f7d8bb836e8f00 0xc27f7d8bb836e8f0 0x7cffde3f83ff8f86 0xd7cffde3f83ff8f8

def z1209 : W := mkw 0x805bedaf798441c2 0x0805bedaf798441c 0xf4bfffffff800382 0xff4bfffffff80038

def z1210 : W := mkw 0xdffcb11e53c443c3 0x0dffcb11e53c443c 0x2438001c03800382 0x42438001c0380038

def z1211 : W := mkw 0x0001062020182820 0x0000106202018282 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z1212 : W := mkw 0x1c3db53f78000000 0x01c3db53f7800000 0xf0bffffffc000000 0xff0bffffffc00000

def z1213 : W := mkw 0x43befbc002f37000 0x143befbc002f3700 0x8effffc003fff008 0xf8effffc003fff00

def z1214 : W := mkw 0xe3fefbce53f771c2 0x3e3fefbce53f771c 0xfefffffffffff38a 0xffefffffffffff38

def z1215 : W := mkw 0x40fcb20003d46000 0x040fcb20003d4600 0x0efffe0003fff008 0xf0efffe0003fff00

def z1216 : W := mkw 0xfffffdbf7bc44300 0xafffffdbf7bc4430 0xf4bfffffff800382 0xff4bfffffff80038

def z1217 : W := mkw 0x00034ca128080820 0x000034ca12808082 0xd187ffe3fc000c75 0xbd187ffe3fc000c7

def z1218 : W := mkw 0xfffffdbf7bc441c2 0x2fffffdbf7bc441c 0xf4bfffffff800382 0xff4bfffffff80038

def z1219 : W := mkw 0xf3fefbc01bf77000 0x3f3fefbc01bf7700 0x8effffc01ffff008 0xf8effffc01ffff00

def z1220 : W := mkw 0x001aebc000333000 0x1001aebc00033300 0x8affffc0007ff008 0xf8affffc0007ff00

def z1221 : W := mkw 0x1f2f7dbf78000000 0x01f2f7dbf7800000 0xf0073ffffc000000 0x3f0073ffffc00000

def z1222 : W := mkw 0x1f3ffdbb38000000 0x01f3ffdbb3800000 0x90bfffc39c000000 0xf90bfffc39c00000

def z1223 : W := mkw 0x1f3db53e70000000 0x01f3db53e7000000 0xf0bffffffc000000 0xff0bffffffc00000

def z1224 : W := mkw 0x083ffdbf78000000 0x0083ffdbf7800000 0xf0bffffffc000000 0xff0bffffffc00000

def z1225 : W := mkw 0x1c01043ff8088fe1 0xc1c01043ff8088fe 0x7100003ffc000ff7 0x07100003ffc000ff

def z1226 : W := mkw 0x04010431ac088e34 0xc04010431ac088e3 0x51000023fc000c75 0x051000023fc000c7

def z1227 : W := mkw 0x04034ef1ac3bbe34 0xd04034ef1ac3bbe3 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z1228 : W := mkw 0x03275ca128000000 0x003275ca12800000 0xd087ffe3fc000000 0xbd087ffe3fc00000

def z1229 : W := mkw 0x9a083fc47c9170f6 0x19a083fc47c9170f 0x83003fc07c007079 0x383003fc07c00707

def z1230 : W := mkw 0x000002408433b410 0x1000002408433b41 0x0b400000007ffc7d 0x00b400000007ffc7

def z1231 : W := mkw 0x6dfef21e43f663c1 0x86dfef21e43f663c 0x2efffe1c03fff38a 0xf2efffe1c03fff38

def z1232 : W := mkw 0xe7fefbde53f773c2 0xbe7fefbde53f773c 0xaeffffdc03fff38a 0xfaeffffdc03fff38

def z1233 : W := mkw 0x67a75eb12a7a2a24 0xf67a75eb12a7a2a2 0x00071e0000780000 0x100071e000078000

def z1234 : W := mkw 0x173ff9bb18000000 0x0173ff9bb1800000 0xf0bfffff9c000000 0xff0bfffff9c00000

def z1235 : W := mkw 0x0b3ffdbe70000000 0x00b3ffdbe7000000 0xf0bffffffc000000 0xff0bffffffc00000

def z1236 : W := mkw 0xe7fefbd003f77200 0xbe7fefbd003f7720 0x8effffc003fff008 0xf8effffc003fff00

def z1237 : W := mkw 0x61fefac003f77000 0x161fefac003f7700 0x8effffc003fff008 0xf8effffc003fff00

def z1238 : W := mkw 0xa352c9cb9d279516 0x7a352c9cb9d27951 0x9000c1c39c078000 0x09000c1c39c07800

def z1239 : W := mkw 0x4080024086d9fef1 0x04080024086d9fef 0x0f40000003ffffff 0x00f40000003fffff

def z1240 : W := mkw 0xa752c9cb95279512 0xfa752c9cb9527951 0x9000c1c39c078000 0x09000c1c39c07800

def z1241 : W := mkw 0x00a74cb12a480a00 0x000a74cb12a480a0 0xfcfffffffff80f86 0xffcfffffffff80f8

def z1242 : W := mkw 0xbf7ffdbf79040000 0x2bf7ffdbf7904000 0xf0bffffffc000000 0xff0bffffffc00000

def z1243 : W := mkw 0xe3e65ac003773000 0x3e3e65ac00377300 0x00071e00007f8000 0x100071e00007f800

def z1244 : W := mkw 0x0013ccab28000000 0x00013ccab2800000 0xf0bffffffc000000 0xff0bffffffc00000

def z1245 : W := mkw 0x0018a14ed481d4d0 0x00018a14ed481d4d 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z1246 : W := mkw 0x20d0800a836e8f00 0xc20d0800a836e8f0 0x2c78001c03ff8f86 0x42c78001c03ff8f8

def z1247 : W := mkw 0x3ffffdbf7b440000 0x03ffffdbf7b44000 0xf4bfffffff800000 0xff4bfffffff80000

def z1248 : W := mkw 0x5a083fc47c9170f5 0x15a083fc47c9170f 0x83003fc07c007079 0x383003fc07c00707

def z1249 : W := mkw 0x37f7cdbbbb6e8f00 0xc37f7cdbbbb6e8f0 0xfcffffffffff8f86 0xffcffffffffff8f8

def z1250 : W := mkw 0x63fefb8003f66000 0x063fefb8003f6600 0x8effffc003fff008 0xf8effffc003fff00

def z1251 : W := mkw 0xfffffdbf7bc442c1 0x2fffffdbf7bc442c 0xf4bfffffff800382 0xff4bfffffff80038

def z1252 : W := mkw 0x63fefa8003f66000 0x363fefa8003f6600 0x0efffe0003fff008 0xf0efffe0003fff00

def z1253 : W := mkw 0x40800240867bbe35 0x540800240867bbe3 0x0b400000007ffc7d 0x00b400000007ffc7

def z1254 : W := mkw 0x48af7cb56ac042c1 0x048af7cb56ac042c 0xf4bfffffff800382 0xff4bfffffff80038

def z1255 : W := mkw 0xe0c0024003f77000 0x3e0c0024003f7700 0x0ec73e0003fff008 0xb0ec73e0003fff00

def z1256 : W := mkw 0x0058a04ec585d5d0 0x00058a04ec585d5d 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z1257 : W := mkw 0x00034ee1ac33b410 0x100034ee1ac33b41 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z1258 : W := mkw 0xc0c0024087fffff7 0x5c0c0024087fffff 0x0f40000003ffffff 0x00f40000003fffff

def z1259 : W := mkw 0xe0c0024087fffff3 0x3e0c0024087fffff 0x0f40000003ffffff 0x00f40000003fffff

def z1260 : W := mkw 0x1e0b7dbf78000000 0x01e0b7dbf7800000 0xf087fffffc000000 0xbf087fffffc00000

def z1261 : W := mkw 0x1f3ffdbf78080a00 0x01f3ffdbf78080a0 0xf0bffffffc000f86 0xff0bffffffc000f8

def z1262 : W := mkw 0x00034ca1ac2a8c34 0x500034ca1ac2a8c3 0x51000023fc000c75 0x051000023fc000c7

def z1263 : W := mkw 0x25f7c03a036e0b00 0x825f7c03a036e0b0 0x6cffc03c03ff8f86 0xc6cffc03c03ff8f8

def z1264 : W := mkw 0x61f6d20003762000 0x061f6d2000376200 0x0cffde0003ff8000 0xd0cffde0003ff800

def z1265 : W := mkw 0x1a18bd8e78000000 0x01a18bd8e7800000 0x9000ffc3fc000000 0x39000ffc3fc00000

def z1266 : W := mkw 0xa752c9cb8d279514 0xfa752c9cb8d27951 0x9000c1c39c078000 0x09000c1c39c07800

def z1267 : W := mkw 0x0051802a810c8d00 0x00051802a810c8d0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z1268 : W := mkw 0x18034ca578000000 0x018034ca57800000 0xd087ffe3fc000000 0xbd087ffe3fc00000

def z1269 : W := mkw 0xe0c0024087ffff34 0xfe0c0024087ffff3 0x0f40000003ffffff 0x00f40000003fffff

def z1270 : W := mkw 0x8059a52ffd8ccdf6 0x48059a52ffd8ccdf 0x7538003fff800ff7 0x47538003fff800ff

def z1271 : W := mkw 0xebfefbd443f772c1 0x3ebfefbd443f772c 0xeffffffc63ffffff 0xfeffffffc63fffff

def z1272 : W := mkw 0x00a74030026a0a00 0x000a74030026a0a0 0x6cffc03c03ff8f86 0xc6cffc03c03ff8f8

def z1273 : W := mkw 0x1c01043ffc088fd2 0xc1c01043ffc088fd 0x7100003ffc000ff7 0x07100003ffc000ff

def z1274 : W := mkw 0x25f7c03b036e0a00 0x025f7c03b036e0a0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z1275 : W := mkw 0x0801043ffc088ff7 0x40801043ffc088ff 0x7100003ffc000ff7 0x07100003ffc000ff

def z1276 : W := mkw 0xc0082344549170f3 0x0c0082344549170f 0x830021c07c007079 0x2830021c07c00707

def z1277 : W := mkw 0xe2ca7bc003f77000 0x3e2ca7bc003f7700 0x8ec7ffc003fff008 0xb8ec7ffc003fff00

def z1278 : W := mkw 0x82024bc000333000 0x382024bc00033300 0x8ac7ffc0007ff008 0xb8ac7ffc0007ff00

def z1279 : W := mkw 0x6bad363462d86ae1 0x26bad363462d86ae 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z1280 : W := mkw 0x3f3ffdbf78220000 0x33f3ffdbf7822000 0xf0bffffffc000000 0xff0bffffffc00000

def z1281 : W := mkw 0xfbfefbc453f77000 0x3fbfefbc453f7700 0x8effffc003fff008 0xf8effffc003fff00

def z1282 : W := mkw 0x0401043ba0088f20 0xc0401043ba0088f2 0x7100003fe0000ff7 0x07100003fe0000ff

def z1283 : W := mkw 0xa0400240853fbc34 0x7a0400240853fbc3 0x0b400000007ffc7d 0x00b400000007ffc7

def z1284 : W := mkw 0xedfcb11e53c443c3 0x8edfcb11e53c443c 0x2438001c03800382 0x42438001c0380038

def z1285 : W := mkw 0x8058a34001957000 0x08058a3400195700 0x8effffc003fff008 0xf8effffc003fff00

def z1286 : W := mkw 0x00034ee1283b3820 0x100034ee1283b382 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z1287 : W := mkw 0x08010435e0088ee1 0x408010435e0088ee 0x7100003fe0000ff7 0x07100003fe0000ff

def z1288 : W := mkw 0x0001042ef4088df2 0x00001042ef4088df 0x7100003ffc000ff7 0x07100003ffc000ff

def z1289 : W := mkw 0x7ffffdbf7bc443c1 0x87ffffdbf7bc443c 0xf4bfffffff800382 0xff4bfffffff80038

def z1290 : W := mkw 0x1f275cb128000000 0x01f275cb12800000 0x9007dfc39c000000 0x19007dfc39c00000

def z1291 : W := mkw 0x21f6c00a03660100 0x021f6c00a0366010 0x2cffc01c03ff8382 0xc2cffc01c03ff838

def z1292 : W := mkw 0xe0c0024087fffdf6 0x7e0c0024087fffdf 0x0f40000003ffffff 0x00f40000003fffff

def z1293 : W := mkw 0x000a6ac000b37000 0x1000a6ac000b3700 0x8effffc003fff008 0xf8effffc003fff00

def z1294 : W := mkw 0x42025ac000333000 0x342025ac00033300 0x8ac7ffc0007ff008 0xb8ac7ffc0007ff00

def z1295 : W := mkw 0x08ad363462582a20 0x008ad363462582a2 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z1296 : W := mkw 0x80482044c585d5d2 0x080482044c585d5d 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z1297 : W := mkw 0x0c01043ba0088f21 0xc0c01043ba0088f2 0x7000003f80000f86 0x07000003f80000f8

def z1298 : W := mkw 0xe0c0024087f7f512 0x3e0c0024087f7f51 0x0e40000003fff008 0x00e40000003fff00

def z1299 : W := mkw 0x082d3634609868e0 0x0082d3634609868e 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z1300 : W := mkw 0x23fefbc003773000 0x123fefbc00377300 0x8effffc003fff008 0xf8effffc003fff00

def z1301 : W := mkw 0x1b3ffda578000000 0x01b3ffda57800000 0xd0bfffe3fc000000 0xfd0bfffe3fc00000

def z1302 : W := mkw 0x837efbc001b77000 0x1837efbc001b7700 0x8effffc003fff008 0xf8effffc003fff00

def z1303 : W := mkw 0xe3fefbce53f77000 0x3e3fefbce53f7700 0xaeffffdc03fff008 0xfaeffffdc03fff00

def z1304 : W := mkw 0xe3f6dbc003f77000 0x3e3f6dbc003f7700 0x8e47dfc003fff008 0x18e47dfc003fff00

def z1305 : W := mkw 0x14034cab38000000 0x014034cab3800000 0xd087ffe3fc000000 0xbd087ffe3fc00000

def z1306 : W := mkw 0x63fefb8003762000 0x363fefb800376200 0x8cffffc003ff8000 0xf8cffffc003ff800

def z1307 : W := mkw 0x0401042bac088d34 0xc0401042bac088d3 0x51000023fc000c75 0x051000023fc000c7

def z1308 : W := mkw 0x00010425ec088cf4 0x400010425ec088cf 0x7100003ffc000ff7 0x07100003ffc000ff

def z1309 : W := mkw 0x80082144d481d4d2 0x080082144d481d4d 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z1310 : W := mkw 0x1f1afd8f78000000 0x01f1afd8f7800000 0xf0b8fffffc000000 0xff0b8fffffc00000

def z1311 : W := mkw 0xe7fcb11e53c443c2 0xae7fcb11e53c443c 0x2438001c03800382 0x42438001c0380038

def z1312 : W := mkw 0x1f3ffdbf78080a00 0xc1f3ffdbf78080a0 0xf0bffffffc000000 0xff0bffffffc00000

def z1313 : W := mkw 0xfffefbde53f77000 0x3fffefbde53f7700 0xfefffffffffff008 0xffefffffffffff00

def z1314 : W := mkw 0x08010425ec088cf5 0x408010425ec088cf 0x51000023fc000c75 0x051000023fc000c7

def z1315 : W := mkw 0x00010661ac3bbc34 0x500010661ac3bbc3 0x0b400000007ffc7d 0x00b400000007ffc7

def z1316 : W := mkw 0x00034661a43bbc30 0x400034661a43bbc3 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z1317 : W := mkw 0x073ff9bf50000000 0x0073ff9bf5000000 0xf0bffffffc000000 0xff0bffffffc00000

def z1318 : W := mkw 0x1f3ffdbf78000000 0x01f3ffdbf7800000 0x9007ffc3fc000000 0x39007ffc3fc00000

def z1319 : W := mkw 0x80400240853fbd36 0x580400240853fbd3 0x0b400000007ffc7d 0x00b400000007ffc7

def z1320 : W := mkw 0x00034ef1ac3bbe34 0x500034ef1ac3bbe3 0xfbc7fffffc7fffff 0xbfbc7fffffc7ffff

def z1321 : W := mkw 0x00010425fc088cf6 0x400010425fc088cf 0x51000023fc000c75 0x051000023fc000c7

def z1322 : W := mkw 0x08010431ac088e35 0x408010431ac088e3 0x51000023fc000c75 0x051000023fc000c7

def z1323 : W := mkw 0x1f3ffdbf78000000 0x01f3ffdbf7800000 0xfcffffffff800f86 0xffcffffffff800f8

def z1324 : W := mkw 0x080b7ca568000000 0x0080b7ca56800000 0xd087ffe3fc000000 0xbd087ffe3fc00000

def z1325 : W := mkw 0xe3fefbce53f770c0 0x3e3fefbce53f770c 0xffffffffffffffff 0xffffffffffffffff

def z1326 : W := mkw 0xc25afbc001b77000 0x3c25afbc001b7700 0x8effffc003fff008 0xf8effffc003fff00

def z1327 : W := mkw 0xe3fefbc003773000 0x3e3fefbc00377300 0x80bfffc0007f8000 0xf80bfffc0007f800

def z1328 : W := mkw 0x04f5803b834c8f00 0xc04f5803b834c8f0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z1329 : W := mkw 0x000b6ca568000000 0x0000b6ca56800000 0xf0bffffffc000000 0xff0bffffffc00000

def z1330 : W := mkw 0x48ae7ad442f372c1 0x148ae7ad442f372c 0xaeffffdc03fff38a 0xfaeffffdc03fff38

def z1331 : W := mkw 0x002e7ac000333000 0x1002e7ac00033300 0x8affffc0007ff008 0xf8affffc0007ff00

def z1332 : W := mkw 0xe3fefbc017f77012 0x3e3fefbc017f7701 0x8effffc01ffff008 0xf8effffc01ffff00

def z1333 : W := mkw 0x1a0a7d8578000000 0x01a0a7d857800000 0x9000ffc3fc000000 0x39000ffc3fc00000

def z1334 : W := mkw 0x033ffdaf78000000 0x0033ffdaf7800000 0xf0bffffffc000000 0xff0bffffffc00000

def z1335 : W := mkw 0x21f6ca8003762000 0x121f6ca800376200 0x0cffde0003ff8000 0xd0cffde0003ff800

def z1336 : W := mkw 0x0002488000220000 0x0000248800022000 0x88c7ffc0007f8000 0xb88c7ffc0007f800

def z1337 : W := mkw 0x1c01043ff8088c00 0x41c01043ff8088c0 0x7000003ffc000c04 0x07000003ffc000c0

def z1338 : W := mkw 0x8058a14e518550c0 0x08058a14e518550c 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z1339 : W := mkw 0x40ac324002f37000 0x140ac324002f3700 0x0eff3e0003fff008 0xf0eff3e0003fff00

def z1340 : W := mkw 0x00024ac004333034 0x100024ac00433303 0x8bc7ffc0007ff079 0xb8bc7ffc0007ff07

def z1341 : W := mkw 0x1e2d3dbf78000000 0x01e2d3dbf7800000 0xf0bf3ffffc000000 0xff0bf3ffffc00000

def z1342 : W := mkw 0x0218b98e50000000 0x00218b98e5000000 0xf0b8fffffc000000 0xff0b8fffffc00000

def z1343 : W := mkw 0xc8fcb35ed7ddfff3 0x0c8fcb35ed7ddfff 0x2f78001c03ffffff 0x42f78001c03fffff

def z1344 : W := mkw 0x6dfdb43fe3cccfe1 0xc6dfdb43fe3cccfe 0x7538003fe3800ff7 0x47538003fe3800ff

def z1345 : W := mkw 0xe3fefbc003f771c2 0x3e3fefbc003f771c 0x8effffc003fff38a 0xf8effffc003fff38

def z1346 : W := mkw 0x00082244c4bbfcf4 0x500082244c4bbfcf 0x6ff8203c63ffffff 0xe6ff8203c63fffff

def z1347 : W := mkw 0x082d343460000000 0x0082d34346000000 0xf0bffffffc000000 0xff0bffffffc00000

def z1348 : W := mkw 0xe1fef34003f77000 0x0e1fef34003f7700 0x8effffc003fff008 0xf8effffc003fff00

def z1349 : W := mkw 0x25a74031826a8e00 0xc25a74031826a8e0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z1350 : W := mkw 0x0008204ed481d5d2 0x00008204ed481d5d 0xfff8e1ffff87ffff 0xefff8e1ffff87fff

def z1351 : W := mkw 0x00a74eb12a7a2a24 0x500a74eb12a7a2a2 0x00071e0000780000 0x100071e000078000

def z1352 : W := mkw 0x1f3ffdbf782a0800 0x41f3ffdbf782a080 0xf0bffffffc780000 0xff0bffffffc78000

def z1353 : W := mkw 0x20f5803a836e8f00 0xc20f5803a836e8f0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z1354 : W := mkw 0x0052c8cb8d279514 0x50052c8cb8d27951 0x9000c1c39c078000 0x09000c1c39c07800

def z1355 : W := mkw 0x24d1803b836e8f00 0xc24d1803b836e8f0 0x7cf8c03f83ff8f86 0xc7cf8c03f83ff8f8

def z1356 : W := mkw 0x00034ca128220004 0x500034ca12822000 0xd087ffe3fc000000 0xbd087ffe3fc00000

def z1357 : W := mkw 0xe3ee7ac003f77000 0x3e3ee7ac003f7700 0x0eff3e0003fff008 0xf0eff3e0003fff00

def z1358 : W := mkw 0x033ef98108000000 0x0033ef9810800000 0x90bfffc39c000000 0xf90bfffc39c00000

def z1359 : W := mkw 0x00f7c03b836e8f00 0x400f7c03b836e8f0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z1360 : W := mkw 0x00024ac000333000 0x100024ac00033300 0x8007dfc0007f8000 0x18007dfc0007f800

def z1361 : W := mkw 0x1d37ccbf78000000 0x01d37ccbf7800000 0xf0bffffffc000000 0xff0bffffffc00000

def z1362 : W := mkw 0x5fbffdbf7ac84ac1 0x05fbffdbf7ac84ac 0xfcfffffffff80f86 0xffcfffffffff80f8

def z1363 : W := mkw 0x0002420000322000 0x0000242000032200 0x0ac7fe00007ff008 0xb0ac7fe00007ff00

def z1364 : W := mkw 0x18010425fc088c34 0x418010425fc088c3 0x51000023fc000c75 0x051000023fc000c7

def z1365 : W := mkw 0x4089262462d86ae1 0x04089262462d86ae 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z1366 : W := mkw 0xc2ae7bc002f37000 0x3c2ae7bc002f3700 0x8effffc003fff008 0xf8effffc003fff00

def z1367 : W := mkw 0x40ac320ed6d0e5d2 0x040ac320ed6d0e5d 0x7fff3e3ffff87fff 0xf7fff3e3ffff87ff

def z1368 : W := mkw 0x0c01043fe0088f00 0xc0c01043fe0088f0 0x7000003fe0000f86 0x07000003fe0000f8

def z1369 : W := mkw 0x00034ca128080800 0x000034ca12808080 0xd8c7ffe3fc780c04 0xbd8c7ffe3fc780c0

def z1370 : W := mkw 0x00092425ec88ccf4 0x400092425ec88ccf 0x7ff8203fff807fff 0xe7ff8203fff807ff

def z1371 : W := mkw 0x1a3dbdbe78000000 0x01a3dbdbe7800000 0xf0bffffffc000000 0xff0bffffffc00000

def z1372 : W := mkw 0x033ef98000000000 0x0033ef9800000000 0xd0bfffe3fc000000 0xfd0bfffe3fc00000

def z1373 : W := mkw 0xe3fef30003f66000 0x2e3fef30003f6600 0x0efffe0003fff008 0xf0efffe0003fff00

def z1374 : W := mkw 0x0c01043ff4088ff3 0xc0c01043ff4088ff 0x7100003ffc000ff7 0x07100003ffc000ff

def z1375 : W := mkw 0xe0c0024087ffffd2 0xfe0c0024087ffffd 0x0f40000003ffffff 0x00f40000003fffff

def z1376 : W := mkw 0x1f3ffdbf78804000 0x01f3ffdbf7880400 0xfeffffffff807008 0xffeffffffff80700

def z1377 : W := mkw 0x8058a34ed5bffdf6 0x58058a34ed5bffdf 0x2f78001c03ffffff 0x42f78001c03fffff

def z1378 : W := mkw 0xe7fefbca03f77100 0xbe7fefbca03f7710 0x8effffc003fff008 0xf8effffc003fff00

def z1379 : W := mkw 0xe3fefbc003f772c1 0x3e3fefbc003f772c 0x8effffc003fff38a 0xf8effffc003fff38

def z1380 : W := mkw 0x00010260843bbc34 0x500010260843bbc3 0x4bc70020007ffc7d 0x84bc70020007ffc7

def z1381 : W := mkw 0x5fa75eb12a7a2a25 0x55fa75eb12a7a2a2 0x00071e0000780000 0x100071e000078000

def z1382 : W := mkw 0x1c034ef1ac3bbc34 0x51c034ef1ac3bbc3 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z1383 : W := mkw 0x37f7c8bb8b6e8f00 0xc37f7c8bb8b6e8f0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z1384 : W := mkw 0x25f7ccbb2b440300 0x825f7ccbb2b44030 0xf4bfffffff800382 0xff4bfffffff80038

def z1385 : W := mkw 0x020a7bc000333000 0x1020a7bc00033300 0x8ac7ffc0007ff008 0xb8ac7ffc0007ff00

def z1386 : W := mkw 0xc04002408595f5d2 0x3c04002408595f5d 0x0f4000000387ffff 0x00f4000000387fff

def z1387 : W := mkw 0x25f7c03b03660300 0x825f7c03b0366030 0x7cffc03f83ff8382 0xc7cffc03f83ff838

def z1388 : W := mkw 0x00034ee1ac3bbc34 0x500034ee1ac3bbc3 0x9307ffc3fc7ff079 0x39307ffc3fc7ff07

def z1389 : W := mkw 0xc0fefbc003f77000 0x1c0fefbc003f7700 0x8effffc003fff008 0xf8effffc003fff00

def z1390 : W := mkw 0x24e5003b836e8f00 0xc24e5003b836e8f0 0x7cff003f83ff8f86 0xc7cff003f83ff8f8

def z1391 : W := mkw 0x0050800a812e8d00 0x40050800a812e8d0 0x7cf8c03f83ff8f86 0xc7cf8c03f83ff8f8

def z1392 : W := mkw 0xe0c0024087f7f414 0x7e0c0024087f7f41 0x0e40000003fff008 0x00e40000003fff00

def z1393 : W := mkw 0x00024ac0843bbc34 0x500024ac0843bbc3 0xdbc7ffe3fc7ffc7d 0xbdbc7ffe3fc7ffc7

def z1394 : W := mkw 0x25f7c03b836e8f00 0xc25f7c03b836e8f0 0x7fffe03fe3ffffff 0xe7fffe03fe3fffff

def z1395 : W := mkw 0x0001042bac088d34 0x40001042bac088d3 0x7100003ffc000ff7 0x07100003ffc000ff

def z1396 : W := mkw 0x1f3ffdbf78000000 0x01f3ffdbf7800000 0xb03fdfdf9c000000 0x5b03fdfdf9c00000

def z1397 : W := mkw 0x886d3474e585d5d2 0x0886d3474e585d5d 0x6fff3e3c6387ffff 0xf6fff3e3c6387fff

def z1398 : W := mkw 0x000b6da578000000 0x0000b6da57800000 0xd087ffe3fc000000 0xbd087ffe3fc00000

def z1399 : W := mkw 0x0013cdab38000000 0x00013cdab3800000 0xd087ffe3fc000000 0xbd087ffe3fc00000

def z1400 : W := mkw 0xe3fef98003e64000 0x2e3fef98003e6400 0x8cffffc003ff8000 0xf8cffffc003ff800

def z1401 : W := mkw 0x40ad362462d868e0 0x040ad362462d868e 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z1402 : W := mkw 0x1f13cdbf78000000 0x01f13cdbf7800000 0xf087fffffc000000 0xbf087fffffc00000

def z1403 : W := mkw 0x00024ac000333000 0x100024ac00033300 0x0a471e00007ff008 0x10a471e00007ff00

def z1404 : W := mkw 0xfffefbde53f77300 0xbfffefbde53f7730 0xaeffffdc03fff38a 0xfaeffffdc03fff38

def z1405 : W := mkw 0xfffefbde53f771c2 0x3fffefbde53f771c 0xaeffffdc03fff38a 0xfaeffffdc03fff38

def z1406 : W := mkw 0x0001042bbc088d36 0x40001042bbc088d3 0x51000023fc000c75 0x051000023fc000c7

def z1407 : W := mkw 0x0d3ffcbf68000000 0x00d3ffcbf6800000 0xf0bffffffc000000 0xff0bffffffc00000

def z1408 : W := mkw 0xfffefbd003f77000 0x3fffefbd003f7700 0x8effffc003fff008 0xf8effffc003fff00

def z1409 : W := mkw 0x0809263460986ae1 0x00809263460986ae 0x6fff3e3c63f87fff 0xf6fff3e3c63f87ff

def z1410 : W := mkw 0xe2ec3bc003f77000 0x3e2ec3bc003f7700 0x8eff3fc003fff008 0xf8eff3fc003fff00

def z1411 : W := mkw 0x00034ca128220000 0x000034ca12822000 0xd8c7ffe3fc7f8000 0xbd8c7ffe3fc7f800

def z1412 : W := mkw 0x7ffcb11e53c443c1 0x87ffcb11e53c443c 0x2438001c03800382 0x42438001c0380038

def z1413 : W := mkw 0x3fbffdbf7a620000 0x03fbffdbf7a62000 0xf0bffffffc780000 0xff0bffffffc78000

def z1414 : W := mkw 0x3ff7d03b836e8f00 0xc3ff7d03b836e8f0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z1415 : W := mkw 0x00024ac108333000 0x100024ac10833300 0x9ac7ffc39c7ff008 0xb9ac7ffc39c7ff00

def z1416 : W := mkw 0x25f5803a834c8f00 0x825f5803a834c8f0 0x7cffc03f83ff8f86 0xc7cffc03f83ff8f8

def z1417 : W := mkw 0xa3fef9c003671000 0x3a3fef9c00367100 0x8cffffc003ff8000 0xf8cffffc003ff800

def z1418 : W := mkw 0x00010421ac088f34 0xc00010421ac088f3 0x51000023fc000ff7 0x051000023fc000ff

def z1419 : W := mkw 0x1f1bfdbf78000000 0x01f1bfdbf7800000 0xf000fffffc000000 0x3f000fffffc00000

def z1420 : W := mkw 0x9f3ffdbf788040c2 0x09f3ffdbf788040c 0xf0bffffffc000000 0xff0bffffffc00000

def z1421 : W := mkw 0xe3fefbc003f770c0 0x3e3fefbc003f770c 0x8fffffc003ffffff 0xf8fffffc003fffff

def z1422 : W := mkw 0x173ffdab38000000 0x0173ffdab3800000 0xd0bfffe3fc000000 0xfd0bfffe3fc00000

def z1423 : W := mkw 0xe3fefbc003f77300 0xbe3fefbc003f7730 0x8effffc003fff38a 0xf8effffc003fff38

def z1424 : W := mkw 0xb752c9cb9d279512 0xcb752c9cb9d27951 0x9000c1c39c078000 0x09000c1c39c07800

def z1425 : W := mkw 0x00024240843bbc34 0x500024240843bbc3 0x0bc7c000007ffc7d 0x80bc7c000007ffc7

def z1426 : W := mkw 0x8859a574618d5ae1 0x08859a574618d5ae 0xeff8e1fc6387ffff 0xeeff8e1fc6387fff

def z1427 : W := mkw 0x1f3efd9f78000000 0x01f3efd9f7800000 0xb038ffdffc000000 0x7b038ffdffc00000

def z1428 : W := mkw 0x00034ca1282a0800 0x400034ca1282a080 0xd087ffe3fc780000 0xbd087ffe3fc78000

def z1429 : W := mkw 0x1f3efbde50333000 0x11f3efbde5033300 0xaaffffdc007ff008 0xfaaffffdc007ff00

def z1430 : W := mkw 0x4000024084bbfcf5 0x54000024084bbfcf 0x0b400000007ffc7d 0x00b400000007ffc7

def z1431 : W := mkw 0x001beda128000000 0x0001beda12800000 0xd0bfffe3fc000000 0xfd0bfffe3fc00000

def z1432 : W := mkw 0xda083fc47c9170d2 0x3da083fc47c9170d 0x83003fc07c007079 0x383003fc07c00707

def z1433 : W := mkw 0x1fbffdbf7a400000 0x01fbffdbf7a40000 0xfcfffffffff80000 0xffcfffffffff8000

def z1434 : W := mkw 0x8040024085bffc34 0x58040024085bffc3 0x0f40000003fffc7d 0x00f40000003fffc7

def z1435 : W := mkw 0xe1f6cac003f77000 0x3e1f6cac003f7700 0x8effffc003fff008 0xf8effffc003fff00

def z1436 : W := mkw 0x1f3ffdbf78000000 0x01f3ffdbf7800000 0xfbfffffffc007c7d 0xffbfffffffc007c7

def z1437 : W := mkw 0x08010434e4088ff3 0x008010434e4088ff 0x6100003c60000ff7 0x06100003c60000ff

def z1438 : W := mkw 0x60800240867bbc34 0x760800240867bbc3 0x0b400000007ffc7d 0x00b400000007ffc7

def z1439 : W := mkw 0xe3fefbc443f770c0 0x3e3fefbc443f770c 0x8fffffc063fff079 0xf8fffffc063fff07

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z0,z1,z2,z8,z3,z5]),(0,[z0,z9,z2,z3,z10,z5,z11]),(0,[z0,z1,z12,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z13,z11]),(0,[z0,z1,z2,z14,z3,z5,z11]),(0,[z0,z15,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z16,z5,z17])],[(0,[z18,z19,z0,z2,z3,z5,z11]),(0,[z20,z0,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z21,z22,z5]),(0,[z0,z1,z23,z2,z3,z5,z11]),(0,[z0,z1,z23,z2,z3,z5,z24]),(1,[z0,z25,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z26,z5,z11])],[(0,[z0,z1,z2,z3,z5,z27,z11]),(1,[z0,z28,z2,z3,z29,z11]),(0,[z30,z0,z1,z2,z3,z5,z11]),(0,[z31,z0,z1,z2,z3,z5,z11])],[(0,[z0,z9,z2,z3,z5,z11,z32]),(0,[z0,z33,z2,z34,z3,z5,z11])],[(0,[z0,z35,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z36,z3,z5,z11]),(1,[z0,z1,z2,z37,z3,z11]),(0,[z0,z1,z2,z3,z4,z5,z11]),(1,[z0,z1,z2,z3,z5,z38]),(0,[z7,z0,z39,z1,z2,z3,z5]),(0,[z0,z40,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z41,z3,z5,z11]),(1,[z0,z9,z42,z3,z5,z11]),(0,[z0,z1,z43,z2,z3,z5,z11]),(0,[z0,z44,z1,z2,z3,z5,z11]),(1,[z0,z45,z1,z2,z46,z11])],[(0,[z0,z47,z1,z2,z3,z5,z11]),(0,[z0,z48,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z49,z3,z5,z11]),(0,[z0,z50,z1,z2,z3,z5,z11]),(0,[z0,z51,z1,z3,z5,z52,z11]),(1,[z0,z1,z53,z3,z5,z11]),(1,[z0,z2,z54,z3,z5,z11])],[(0,[z55,z19,z1,z2,z3,z5,z11]),(1,[z55,z56,z0,z2,z3,z5]),(0,[z0,z1,z2,z57,z3,z58,z5]),(0,[z56,z0,z1,z2,z3,z5,z29]),(0,[z56,z0,z1,z2,z3,z5,z46]),(0,[z56,z0,z1,z2,z3,z5,z59]),(0,[z0,z1,z60,z2,z8,z3,z5]),(0,[z0,z61,z1,z2,z3,z5,z11])],[(0,[z0,z1,z2,z3,z62,z5,z11]),(0,[z0,z63,z1,z2,z3,z5,z11]),(0,[z7,z0,z64,z1,z2,z3,z5])]],
   [[(0,[z0,z65,z1,z2,z3,z5,z11]),(1,[z0,z66,z1,z2,z5,z11]),(0,[z7,z0,z1,z2,z3,z5,z17]),(0,[z0,z1,z67,z2,z3,z5,z11])],[(0,[z55,z0,z2,z3,z5,z68,z11]),(0,[z7,z0,z1,z2,z36,z3,z5]),(0,[z0,z69,z2,z70,z3,z5,z11])],[(0,[z19,z0,z0,z2,z3,z5,z11]),(0,[z0,z1,z42,z36,z3,z5,z11]),(0,[z56,z0,z1,z2,z3,z5,z52]),(0,[z0,z1,z2,z3,z5,z71,z11]),(0,[z0,z1,z2,z3,z72,z5,z11]),(0,[z0,z33,z1,z2,z3,z5,z73])],[(0,[z0,z33,z74,z2,z3,z5,z11])],[(0,[z75,z0,z1,z2,z3,z5,z11]),(0,[z76,z56,z0,z1,z2,z3,z5]),(0,[z7,z0,z1,z2,z3,z5,z77]),(0,[z0,z78,z1,z2,z3,z5,z11]),(0,[z0,z2,z3,z5,z77,z11,z32]),(0,[z0,z64,z1,z79,z3,z5,z11])],[(0,[z55,z0,z2,z3,z5,z11,z32]),(0,[z0,z1,z2,z37,z3,z58,z11]),(0,[z7,z0,z1,z2,z80,z3,z5]),(0,[z0,z81,z1,z3,z5,z46,z11]),(0,[z0,z82,z1,z2,z3,z5,z11])],[(0,[z19,z0,z83,z2,z3,z5,z11]),(0,[z0,z9,z84,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z59,z11]),(0,[z0,z1,z2,z3,z5,z11,z85])],[(0,[z19,z0,z2,z3,z5,z86,z11]),(0,[z7,z0,z1,z87,z2,z3,z5]),(1,[z0,z88,z8,z3,z5,z11]),(0,[z0,z64,z1,z42,z3,z5,z11]),(0,[z0,z89,z33,z2,z3,z5,z11]),(0,[z90,z0,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z91,z11]),(0,[z0,z1,z2,z3,z5,z92,z11]),(0,[z0,z1,z25,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z93,z11])]],
   [[(0,[z0,z1,z2,z3,z94,z5,z11]),(1,[z0,z69,z2,z3,z5,z11]),(0,[z0,z1,z95,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z96,z11]),(0,[z0,z39,z1,z2,z80,z5,z11]),(0,[z0,z1,z2,z80,z5,z11,z85])],[(0,[z97,z55,z0,z2,z3,z5,z11]),(1,[z18,z1,z2,z58,z5,z11]),(0,[z56,z0,z1,z2,z3,z5,z32]),(0,[z0,z1,z2,z3,z5,z11,z98])],[(0,[z56,z0,z1,z2,z3,z99,z5]),(0,[z7,z0,z45,z1,z2,z3,z5]),(0,[z0,z100,z1,z101,z3,z5,z11]),(0,[z0,z102,z1,z2,z3,z5,z11]),(1,[z103,z1,z2,z3,z5,z11])],[(0,[z56,z0,z28,z1,z2,z3,z5]),(0,[z0,z1,z2,z104,z3,z5,z11]),(0,[z0,z105,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z106,z5,z11]),(1,[z0,z107,z1,z2,z3,z5]),(0,[z0,z1,z2,z108,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z11,z109])],[(0,[z19,z0,z23,z2,z3,z5,z11]),(0,[z19,z0,z2,z3,z110,z5,z11]),(0,[z111,z0,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z112,z5,z11]),(0,[z113,z0,z1,z2,z3,z5,z11])],[(0,[z19,z0,z2,z3,z114,z5,z11]),(0,[z7,z0,z1,z79,z2,z3,z5]),(0,[z115,z0,z1,z2,z3,z5,z11]),(0,[z0,z39,z1,z2,z3,z116,z5])],[(0,[z19,z0,z2,z3,z22,z5,z11]),(0,[z0,z89,z2,z3,z10,z5,z11]),(0,[z0,z117,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z11,z118])],[(0,[z19,z0,z2,z36,z3,z5,z11]),(0,[z19,z0,z2,z3,z4,z5,z11]),(0,[z0,z1,z2,z3,z119,z5,z11]),(0,[z120,z0,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z121,z5,z11]),(0,[z0,z1,z2,z3,z122,z5,z11])]],
   [[(0,[z55,z0,z79,z2,z3,z5,z11]),(0,[z56,z0,z1,z2,z3,z16,z5]),(0,[z7,z0,z1,z42,z2,z3,z5]),(0,[z0,z1,z123,z3,z112,z5,z11]),(0,[z0,z39,z1,z23,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z124,z11]),(0,[z0,z1,z2,z3,z125,z5,z11])],[(0,[z120,z19,z0,z2,z3,z5,z11]),(0,[z55,z0,z88,z2,z3,z5,z11]),(0,[z126,z127,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z128,z5,z11]),(0,[z129,z7,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z130,z11]),(1,[z0,z2,z3,z5,z11,z131]),(0,[z132,z0,z1,z2,z3,z5,z11])],[(0,[z0,z1,z42,z3,z112,z5,z11]),(0,[z0,z1,z2,z101,z3,z5,z11]),(1,[z0,z44,z2,z3,z5,z11]),(0,[z0,z133,z1,z2,z3,z5,z46]),(0,[z0,z1,z3,z5,z134,z11,z85])],[(0,[z55,z0,z100,z2,z3,z5,z11]),(0,[z56,z0,z1,z2,z135,z3,z5]),(1,[z0,z1,z136,z3,z5,z11]),(0,[z0,z137,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z138,z5,z11]),(0,[z0,z1,z2,z139,z3,z5,z11])],[(0,[z55,z0,z2,z3,z5,z11,z24]),(0,[z0,z1,z2,z3,z5,z52,z11]),(0,[z56,z0,z63,z1,z2,z3,z5]),(0,[z140,z7,z0,z1,z2,z3,z5]),(0,[z0,z141,z1,z2,z3,z5,z11]),(1,[z0,z64,z1,z22,z5,z11])],[(0,[z55,z0,z2,z142,z3,z5,z11]),(0,[z0,z143,z1,z2,z3,z5,z11]),(0,[z0,z144,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z145,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z146,z11])],[(0,[z147,z55,z0,z2,z3,z5,z11]),(0,[z56,z0,z1,z2,z101,z3,z5]),(0,[z148,z0,z1,z2,z3,z5,z11]),(0,[z0,z149,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z150,z11]),(0,[z0,z1,z151,z2,z3,z5,z11])],[(0,[z7,z0,z1,z152,z2,z3,z5]),(0,[z153,z0,z1,z2,z3,z5,z11])]],
   [[(0,[z55,z0,z2,z3,z5,z77,z11]),(0,[z18,z1,z2,z3,z58,z5,z11]),(0,[z56,z0,z1,z2,z3,z5,z24]),(0,[z0,z1,z42,z101,z3,z5,z11]),(0,[z0,z107,z1,z2,z3,z5,z11]),(1,[z0,z100,z1,z3,z13,z11]),(0,[z0,z1,z2,z3,z5,z11,z154]),(0,[z0,z1,z23,z2,z80,z3,z5])],[(0,[z127,z19,z0,z2,z3,z5,z11]),(0,[z56,z0,z1,z2,z3,z58,z5]),(0,[z7,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z155,z3,z5,z11]),(0,[z56,z1,z2,z3,z5,z11,z156]),(0,[z157,z0,z1,z2,z3,z5,z11]),(0,[z0,z1,z79,z2,z22,z5,z11])],[(0,[z0,z1,z158,z2,z3,z5,z11]),(0,[z0,z1,z159,z2,z3,z5,z11]),(1,[z0,z1,z2,z3,z5,z154])],[(0,[z18,z56,z0,z1,z2,z3,z5]),(1,[z0,z160,z2,z3,z5,z11]),(0,[z0,z1,z2,z161,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z11,z162]),(0,[z0,z163,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z11,z164]),(0,[z165,z56,z0,z1,z2,z3,z5]),(0,[z0,z100,z1,z42,z3,z5,z11])],[(0,[z1,z2,z3,z4,z5,z52,z11]),(0,[z7,z7,z0,z1,z2,z3,z5]),(0,[z0,z166,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z167,z5,z11])],[(0,[z97,z0,z1,z2,z3,z5,z11]),(0,[z0,z2,z8,z3,z168,z5,z11])],[(0,[z7,z19,z0,z1,z2,z3,z5]),(0,[z55,z0,z2,z135,z3,z5,z11]),(0,[z0,z1,z2,z3,z169,z5,z11]),(0,[z0,z84,z1,z2,z3,z5,z32]),(0,[z0,z1,z170,z2,z3,z5,z11]),(0,[z0,z1,z2,z5,z17,z11,z85])],[(0,[z0,z171,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z11,z156]),(0,[z0,z1,z2,z3,z10,z5,z11])]],
   [[(0,[z19,z0,z2,z3,z5,z17,z11]),(0,[z55,z0,z2,z3,z5,z46,z11]),(0,[z172,z0,z1,z2,z3,z5,z11]),(1,[z56,z0,z1,z2,z3,z5]),(0,[z56,z0,z1,z2,z3,z110,z5]),(0,[z0,z9,z1,z42,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z11,z173]),(0,[z174,z0,z1,z2,z3,z5,z11])],[(0,[z0,z1,z2,z175,z3,z5,z11]),(0,[z0,z176,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z177,z3,z5,z11])],[(0,[z7,z0,z1,z178,z2,z3,z5]),(0,[z55,z0,z2,z3,z58,z5,z11]),(0,[z0,z179,z2,z3,z5,z11,z156]),(0,[z7,z0,z9,z1,z2,z3,z5]),(0,[z0,z180,z1,z2,z3,z5,z11])],[(0,[z55,z0,z181,z2,z3,z5,z11]),(0,[z0,z1,z182,z2,z3,z5,z11]),(1,[z0,z1,z183,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z184,z11]),(0,[z0,z1,z2,z185,z3,z5,z11]),(0,[z186,z0,z1,z2,z3,z5,z11])],[(1,[z56,z19,z0,z2,z3,z5]),(0,[z0,z1,z2,z187,z3,z5,z11]),(0,[z0,z1,z2,z188,z5,z52,z11]),(0,[z0,z1,z2,z3,z189,z5,z11]),(0,[z0,z1,z2,z3,z5,z190,z11]),(0,[z191,z0,z1,z2,z3,z5,z11])],[(0,[z0,z1,z2,z3,z192,z5,z11]),(0,[z0,z2,z193,z3,z58,z5,z11]),(0,[z0,z1,z2,z3,z5,z194,z11]),(1,[z0,z1,z195,z3,z5,z11]),(0,[z0,z1,z2,z135,z110,z5,z11]),(1,[z1,z2,z3,z5,z124,z11])],[(0,[z0,z88,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z11,z196]),(0,[z0,z197,z1,z2,z3,z5,z11]),(0,[z0,z198,z1,z2,z3,z5,z11])],[(0,[z19,z0,z2,z3,z5,z52,z11]),(0,[z18,z0,z1,z2,z58,z5,z11]),(0,[z0,z1,z199,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z200,z11]),(0,[z0,z39,z1,z2,z3,z5,z32]),(1,[z0,z1,z123,z3,z112,z11])]],
   [[(0,[z201,z55,z0,z2,z3,z5,z11]),(0,[z0,z1,z2,z202,z3,z5,z11]),(0,[z203,z0,z1,z2,z3,z5,z11]),(0,[z204,z0,z1,z123,z2,z3,z11]),(0,[z0,z1,z2,z3,z5,z205,z11]),(0,[z0,z81,z1,z2,z3,z5,z11])],[(0,[z7,z0,z1,z2,z3,z206,z5])],[(0,[z126,z0,z1,z2,z3,z5,z11]),(0,[z207,z56,z0,z1,z2,z3,z5]),(0,[z56,z0,z1,z2,z8,z3,z5]),(0,[z7,z0,z1,z2,z53,z3,z5]),(0,[z7,z0,z1,z53,z3,z5,z11]),(1,[z0,z1,z3,z5,z208,z11])],[(0,[z19,z0,z33,z2,z3,z5,z11]),(0,[z0,z1,z209,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z210,z11]),(0,[z0,z211,z1,z2,z3,z58,z11]),(0,[z0,z64,z1,z8,z3,z5,z11]),(0,[z0,z45,z212,z2,z3,z5,z11]),(0,[z0,z45,z1,z2,z3,z5,z213]),(0,[z0,z1,z2,z80,z3,z116,z5]),(0,[z0,z214,z1,z2,z3,z5,z11])],[(0,[z126,z19,z0,z2,z3,z5,z11]),(0,[z0,z1,z215,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z216,z11]),(0,[z0,z1,z2,z217,z3,z5,z11])],[(0,[z127,z0,z1,z36,z3,z5,z11]),(1,[z0,z211,z1,z2,z3,z11]),(0,[z7,z0,z1,z2,z34,z3,z5]),(0,[z0,z1,z2,z218,z3,z5,z11]),(0,[z0,z1,z2,z3,z219,z112,z5]),(0,[z0,z1,z2,z3,z16,z5,z85]),(1,[z0,z1,z151,z3,z5,z11])],[(1,[z55,z19,z2,z3,z5,z11]),(0,[z0,z220,z1,z2,z3,z5,z11]),(0,[z221,z0,z1,z2,z3,z5,z11]),(0,[z0,z44,z23,z2,z3,z5,z11])],[(0,[z55,z0,z2,z70,z3,z5,z11]),(0,[z0,z222,z2,z36,z3,z5,z11]),(0,[z0,z1,z87,z2,z3,z5,z210]),(0,[z223,z56,z0,z1,z2,z3,z5]),(0,[z0,z224,z1,z2,z3,z5,z11])]],
   [[(0,[z225,z0,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z11,z226]),(0,[z55,z0,z2,z3,z227,z5,z11]),(1,[z0,z2,z3,z5,z228,z11]),(0,[z0,z1,z2,z3,z229,z5,z11]),(0,[z0,z64,z230,z2,z3,z5,z11]),(0,[z0,z64,z1,z2,z22,z5,z11]),(0,[z0,z45,z1,z2,z3,z46,z11]),(1,[z0,z1,z231,z3,z5,z11])],[(0,[z55,z0,z2,z3,z5,z232,z11]),(0,[z55,z0,z2,z3,z168,z5,z11]),(0,[z204,z0,z1,z2,z3,z4,z11]),(0,[z56,z0,z1,z233,z2,z3,z5]),(0,[z0,z137,z1,z2,z3,z5,z77]),(0,[z0,z234,z84,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z235,z5,z11]),(0,[z0,z1,z2,z3,z5,z24,z85])],[(0,[z225,z19,z0,z2,z3,z5,z11]),(0,[z19,z0,z2,z3,z5,z11,z156]),(0,[z19,z0,z2,z3,z10,z5,z11]),(0,[z0,z1,z2,z3,z5,z236,z11]),(0,[z0,z1,z2,z3,z237,z5,z11]),(0,[z0,z238,z1,z2,z3,z5,z11])],[(0,[z0,z1,z2,z3,z239,z5,z11])],[(0,[z240,z204,z1,z2,z3,z5,z11]),(0,[z0,z241,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z242,z5,z11]),(0,[z0,z1,z243,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z244,z11]),(0,[z0,z39,z1,z2,z5,z17,z11]),(0,[z0,z245,z1,z2,z3,z5,z11])],[(0,[z19,z0,z2,z3,z5,z11,z32]),(0,[z246,z0,z1,z2,z3,z5,z11]),(0,[z7,z0,z1,z2,z3,z5,z85]),(0,[z0,z74,z1,z2,z3,z168,z11]),(0,[z0,z1,z2,z3,z5,z11,z247])],[(0,[z0,z248,z1,z2,z3,z5,z11]),(0,[z0,z249,z1,z2,z3,z5,z11]),(0,[z0,z2,z70,z3,z250,z5,z11]),(0,[z56,z0,z1,z2,z3,z5,z77]),(0,[z0,z251,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z252,z11]),(0,[z253,z0,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z254,z5,z11])],[(0,[z255,z55,z0,z2,z3,z5,z11]),(0,[z55,z0,z87,z2,z3,z5,z11]),(0,[z0,z1,z256,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z11,z257]),(0,[z0,z258,z1,z2,z3,z5,z11]),(0,[z240,z1,z2,z3,z5,z52,z11]),(0,[z7,z204,z0,z1,z2,z3,z5]),(0,[z0,z1,z259,z2,z3,z5,z11]),(0,[z56,z0,z1,z2,z80,z3,z5]),(1,[z7,z1,z2,z3,z5,z68])]],
   [[(0,[z0,z1,z2,z3,z260,z5,z11]),(0,[z0,z1,z152,z2,z3,z5,z11]),(0,[z0,z261,z1,z2,z3,z5,z11]),(0,[z0,z234,z1,z2,z3,z5,z59])],[(0,[z0,z69,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z262,z5,z11]),(0,[z0,z1,z2,z263,z3,z5,z11]),(0,[z0,z45,z1,z2,z3,z5,z264])],[(0,[z265,z0,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z266,z5,z11]),(0,[z0,z267,z1,z2,z3,z58,z5]),(0,[z56,z0,z1,z2,z3,z10,z5]),(0,[z75,z7,z0,z1,z2,z3,z5])],[(0,[z55,z0,z2,z3,z16,z5,z11]),(0,[z0,z1,z87,z8,z3,z5,z11]),(0,[z56,z0,z88,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z11,z268]),(0,[z0,z269,z1,z2,z3,z5,z11]),(0,[z270,z0,z1,z2,z3,z5,z11]),(0,[z0,z271,z1,z2,z3,z5,z11])],[(0,[z19,z0,z2,z272,z3,z5,z11]),(0,[z201,z0,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z273,z11]),(0,[z56,z0,z45,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z274,z11]),(0,[z0,z1,z2,z3,z110,z5,z11]),(0,[z0,z45,z1,z2,z5,z17,z11])],[(0,[z0,z1,z2,z3,z114,z5,z11]),(0,[z127,z0,z1,z3,z112,z5,z11]),(0,[z0,z222,z1,z2,z3,z5,z11]),(0,[z56,z0,z100,z1,z2,z3,z5]),(1,[z0,z84,z2,z3,z5,z77])],[(0,[z0,z1,z178,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z275,z5,z11]),(0,[z0,z1,z2,z3,z5,z11,z276]),(0,[z0,z277,z1,z2,z3,z5,z11]),(0,[z278,z0,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z22,z5,z11]),(0,[z0,z45,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z80,z110,z5,z11])],[(0,[z0,z100,z1,z8,z3,z5,z11]),(0,[z0,z279,z1,z2,z3,z5,z11])]],
   [[(0,[z19,z0,z84,z2,z3,z5,z11]),(0,[z0,z1,z87,z2,z3,z5,z280]),(0,[z0,z1,z2,z57,z3,z5,z11]),(1,[z0,z1,z152,z3,z5,z11]),(0,[z0,z1,z2,z136,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z281,z11]),(1,[z0,z2,z3,z5,z282,z11])],[(0,[z0,z283,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z284,z5,z11])],[(0,[z0,z285,z1,z2,z3,z5,z11]),(0,[z56,z0,z1,z42,z2,z3,z5]),(0,[z0,z1,z2,z3,z286,z5,z11]),(1,[z0,z234,z1,z3,z5,z59])],[(0,[z19,z0,z2,z3,z5,z11,z226]),(0,[z127,z0,z1,z101,z3,z5,z11]),(0,[z204,z0,z1,z2,z3,z52,z11]),(0,[z0,z287,z1,z2,z3,z5,z11])],[(0,[z0,z1,z288,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z128,z4,z5]),(0,[z56,z0,z1,z2,z3,z5,z68]),(0,[z0,z9,z1,z8,z3,z5,z11]),(0,[z0,z289,z1,z2,z3,z5,z11]),(0,[z290,z0,z1,z2,z3,z5,z11]),(0,[z0,z45,z1,z2,z3,z110,z11])],[(0,[z0,z1,z291,z2,z3,z5,z11]),(0,[z292,z0,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z80,z3,z5,z32]),(0,[z0,z293,z1,z2,z3,z5,z11])],[(0,[z55,z0,z2,z3,z5,z11,z294]),(0,[z55,z126,z0,z2,z3,z5,z11]),(0,[z56,z0,z1,z2,z3,z295,z5]),(0,[z0,z100,z1,z2,z3,z112,z11]),(0,[z0,z39,z296,z2,z3,z5,z11])],[(0,[z297,z0,z1,z2,z3,z5,z11]),(0,[z55,z0,z123,z2,z3,z5,z11]),(0,[z55,z0,z39,z2,z3,z5,z11]),(0,[z0,z1,z298,z2,z3,z5,z11]),(0,[z0,z1,z2,z8,z3,z5,z11]),(0,[z0,z1,z101,z3,z5,z59,z11])]],
   [[(0,[z18,z0,z45,z1,z2,z5,z11]),(0,[z0,z299,z1,z2,z3,z5,z11]),(0,[z0,z300,z1,z2,z3,z5,z11])],[(0,[z297,z19,z0,z2,z3,z5,z11]),(0,[z55,z0,z42,z2,z3,z5,z11]),(0,[z0,z1,z2,z37,z3,z5,z11]),(0,[z7,z0,z1,z2,z3,z301,z5]),(0,[z0,z1,z2,z3,z5,z11,z302]),(0,[z0,z303,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z11,z304])],[(1,[z0,z1,z305,z3,z5,z11]),(0,[z0,z306,z1,z2,z3,z5,z11]),(0,[z55,z0,z64,z2,z3,z5,z11]),(0,[z0,z307,z1,z2,z3,z5,z11]),(0,[z0,z308,z1,z2,z3,z5,z11]),(0,[z309,z0,z1,z2,z3,z5,z11]),(0,[z240,z56,z1,z2,z3,z5,z11]),(0,[z0,z310,z1,z2,z3,z5,z11]),(0,[z0,z84,z1,z23,z2,z3,z5]),(0,[z0,z1,z2,z5,z311,z11,z24])],[(0,[z255,z0,z1,z2,z3,z5,z11]),(0,[z0,z312,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z313,z11]),(0,[z0,z1,z2,z3,z5,z314,z11]),(0,[z0,z1,z2,z315,z3,z5,z11]),(1,[z0,z1,z2,z3,z5,z302]),(0,[z0,z1,z2,z3,z5,z316,z11]),(0,[z0,z317,z1,z2,z3,z5,z11]),(1,[z0,z1,z2,z3,z5,z318]),(1,[z0,z1,z2,z3,z116,z24])],[(0,[z309,z19,z0,z2,z3,z5,z11]),(0,[z7,z0,z1,z2,z3,z5,z130]),(0,[z0,z1,z2,z3,z5,z11,z319])],[(0,[z0,z1,z320,z2,z3,z5,z11]),(0,[z0,z321,z1,z2,z3,z5,z11]),(0,[z56,z0,z181,z1,z2,z3,z5]),(0,[z0,z1,z2,z70,z3,z5,z313]),(0,[z7,z56,z0,z1,z2,z3,z5]),(0,[z322,z0,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z73,z11]),(0,[z0,z323,z1,z2,z3,z5,z11]),(0,[z0,z100,z64,z1,z3,z5,z11]),(0,[z0,z1,z101,z3,z112,z5,z11]),(0,[z0,z123,z2,z263,z3,z5,z11]),(0,[z0,z324,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z325,z5,z11])],[(0,[z55,z181,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z326,z3,z5,z11]),(0,[z7,z0,z1,z2,z3,z5,z156]),(0,[z0,z74,z2,z3,z10,z5,z11]),(0,[z0,z1,z2,z54,z3,z5,z11]),(0,[z0,z1,z2,z3,z327,z5,z11]),(0,[z0,z1,z2,z217,z5,z11,z24])],[(0,[z127,z0,z100,z1,z3,z5,z11]),(0,[z18,z1,z2,z3,z4,z5,z11])]],
   [[(0,[z19,z0,z2,z3,z5,z46,z11]),(0,[z0,z328,z1,z2,z3,z5,z11]),(0,[z0,z1,z256,z2,z36,z3,z11]),(0,[z0,z1,z2,z183,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z329,z11]),(0,[z0,z28,z2,z8,z3,z5,z11]),(0,[z0,z1,z330,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z17,z11]),(0,[z0,z1,z2,z3,z5,z17,z24])],[(0,[z19,z0,z178,z2,z3,z5,z11]),(1,[z0,z1,z2,z3,z5,z210]),(0,[z0,z331,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z332,z11]),(0,[z0,z1,z333,z2,z3,z5,z11])],[(0,[z0,z334,z1,z2,z3,z5,z11]),(0,[z55,z0,z2,z34,z3,z5,z11]),(0,[z0,z1,z23,z36,z3,z5,z11]),(0,[z0,z1,z2,z3,z3,z5,z11]),(0,[z7,z0,z74,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z11,z335]),(0,[z0,z1,z336,z2,z3,z5,z11]),(0,[z0,z1,z2,z337,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z338,z11]),(0,[z0,z1,z123,z2,z3,z112,z11]),(0,[z0,z339,z1,z2,z3,z5,z11])],[(0,[z55,z55,z0,z2,z3,z5,z11]),(0,[z340,z56,z0,z1,z2,z3,z5]),(0,[z7,z0,z1,z123,z2,z3,z5]),(0,[z0,z341,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z342,z11])],[(0,[z19,z0,z28,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z11,z343]),(1,[z7,z56,z1,z2,z3,z5]),(0,[z56,z0,z9,z1,z2,z3,z5]),(0,[z0,z39,z1,z2,z3,z5,z77]),(1,[z0,z1,z2,z80,z5,z85])],[(0,[z55,z0,z2,z3,z5,z13,z11]),(0,[z55,z0,z45,z2,z3,z5,z11]),(0,[z7,z0,z341,z1,z2,z3,z5]),(0,[z0,z1,z2,z344,z3,z5,z11]),(0,[z345,z0,z1,z2,z3,z5,z11])],[(0,[z0,z1,z2,z3,z346,z5,z11]),(0,[z0,z1,z347,z2,z3,z5,z11]),(0,[z0,z348,z1,z2,z3,z5,z11]),(0,[z0,z42,z2,z8,z3,z5,z11]),(0,[z0,z1,z2,z3,z349,z5,z11]),(0,[z0,z1,z2,z3,z5,z11,z350]),(0,[z0,z1,z351,z2,z3,z5,z11])],[(0,[z19,z0,z2,z3,z5,z352,z11]),(1,[z0,z249,z1,z2,z5,z11]),(0,[z0,z1,z2,z3,z5,z353,z11]),(0,[z0,z1,z2,z354,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z208,z11])]],
   [[(0,[z204,z1,z2,z3,z4,z5,z11]),(0,[z0,z1,z355,z2,z3,z5,z11]),(0,[z0,z356,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z357,z3,z5,z11]),(0,[z0,z358,z1,z2,z3,z5,z11])],[(0,[z0,z1,z359,z2,z3,z5,z11]),(0,[z56,z0,z1,z2,z3,z168,z5]),(0,[z0,z1,z2,z360,z3,z5,z11]),(0,[z0,z1,z2,z361,z3,z5,z11]),(0,[z0,z1,z2,z3,z362,z5,z11])],[(0,[z19,z0,z2,z8,z3,z5,z11]),(0,[z0,z1,z2,z363,z3,z5,z11])],[(0,[z19,z0,z2,z3,z5,z11,z364]),(0,[z181,z1,z178,z2,z3,z5,z11]),(0,[z0,z365,z1,z2,z3,z5,z11]),(0,[z0,z1,z3,z366,z5,z52,z11]),(0,[z56,z0,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z99,z5,z11]),(0,[z0,z367,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z368,z3,z5,z11])],[(0,[z369,z0,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z370,z11]),(0,[z0,z1,z2,z3,z371,z5,z11]),(0,[z0,z1,z2,z3,z5,z372,z11])],[(0,[z56,z19,z0,z2,z3,z5,z11]),(0,[z0,z1,z183,z3,z58,z5,z11]),(0,[z0,z2,z34,z3,z10,z5,z11]),(0,[z0,z1,z2,z373,z3,z5,z11]),(0,[z0,z374,z1,z2,z3,z5,z11])],[(0,[z0,z1,z2,z3,z5,z375,z11]),(0,[z376,z0,z1,z2,z3,z5,z11]),(0,[z0,z28,z2,z3,z5,z29,z11]),(0,[z0,z1,z2,z3,z377,z5,z11]),(0,[z0,z100,z1,z123,z3,z5,z11]),(0,[z0,z1,z2,z378,z3,z5,z11])],[(0,[z19,z0,z2,z70,z3,z5,z11]),(0,[z0,z1,z379,z2,z3,z5,z11]),(0,[z56,z0,z1,z2,z34,z3,z5]),(0,[z0,z33,z1,z2,z3,z5,z302]),(0,[z0,z1,z2,z3,z5,z380,z11])]],
   [[(0,[z126,z1,z87,z2,z3,z5,z11]),(0,[z126,z7,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z11,z280]),(0,[z0,z381,z1,z2,z3,z5,z11])],[(0,[z0,z0,z1,z2,z3,z5,z11]),(1,[z0,z382,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z68,z11]),(0,[z383,z0,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z384,z11]),(0,[z0,z1,z2,z3,z385,z5,z11])],[(1,[z0,z1,z2,z3,z5,z280]),(0,[z0,z1,z2,z3,z5,z11,z131]),(0,[z0,z1,z8,z3,z112,z5,z11]),(0,[z0,z1,z2,z3,z386,z5,z11]),(0,[z0,z74,z1,z195,z3,z5,z11]),(1,[z0,z230,z2,z3,z5,z11]),(0,[z0,z1,z23,z3,z112,z5,z11])],[(0,[z55,z0,z2,z3,z5,z59,z11]),(0,[z55,z0,z2,z3,z5,z11,z85]),(0,[z0,z1,z2,z3,z5,z387,z11]),(0,[z0,z1,z42,z87,z3,z5,z11]),(0,[z0,z388,z1,z2,z3,z5,z11]),(1,[z0,z1,z2,z3,z5,z213])],[(0,[z389,z0,z1,z2,z3,z5,z11]),(0,[z240,z0,z100,z1,z2,z3,z11]),(0,[z0,z137,z33,z2,z3,z5,z11]),(0,[z0,z84,z2,z3,z5,z77,z11])],[(1,[z0,z1,z390,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z11,z391]),(0,[z0,z1,z2,z3,z5,z11,z32]),(1,[z0,z81,z1,z3,z5,z11])],[(0,[z7,z0,z137,z1,z2,z3,z5])],[(0,[z19,z0,z2,z80,z3,z5,z11]),(0,[z55,z0,z1,z2,z3,z5,z11]),(0,[z55,z7,z0,z2,z3,z5,z11]),(0,[z0,z1,z2,z392,z3,z5,z11]),(0,[z56,z0,z1,z2,z3,z5,z85]),(1,[z0,z1,z2,z3,z5,z391]),(0,[z0,z1,z231,z2,z3,z5,z11])]],
   [[(0,[z393,z0,z1,z2,z3,z5,z11]),(0,[z19,z0,z2,z3,z5,z29,z11]),(0,[z0,z1,z8,z101,z3,z5,z11]),(0,[z0,z1,z2,z394,z3,z5,z11]),(0,[z0,z1,z23,z101,z3,z5,z11]),(0,[z0,z23,z2,z54,z3,z5,z11])],[(0,[z55,z19,z0,z2,z3,z5,z11]),(0,[z0,z328,z1,z2,z36,z3,z11]),(0,[z1,z2,z3,z4,z5,z68,z11]),(0,[z0,z2,z3,z5,z228,z11,z156]),(0,[z7,z0,z1,z2,z3,z22,z5]),(0,[z0,z1,z2,z3,z5,z11,z395]),(0,[z0,z1,z2,z3,z396,z5,z11]),(0,[z0,z234,z1,z2,z3,z5,z364]),(0,[z0,z45,z397,z2,z3,z5,z11])],[(0,[z393,z19,z0,z2,z3,z5,z11]),(1,[z240,z56,z1,z2,z3,z5]),(0,[z0,z9,z2,z3,z168,z5,z11]),(0,[z0,z33,z1,z136,z3,z5,z11])],[(0,[z19,z0,z1,z305,z3,z5,z11]),(0,[z0,z1,z398,z2,z3,z5,z11]),(0,[z0,z137,z2,z3,z10,z5,z11]),(0,[z0,z399,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z400,z11]),(0,[z0,z401,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z402,z5,z11])],[(0,[z0,z1,z2,z272,z3,z5,z11]),(0,[z403,z0,z1,z2,z3,z5,z11]),(0,[z7,z0,z1,z2,z70,z3,z5]),(0,[z0,z1,z2,z3,z5,z404,z11]),(0,[z0,z1,z2,z405,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z11,z406]),(0,[z0,z45,z1,z2,z5,z46,z11])],[(0,[z55,z0,z9,z2,z3,z5,z11]),(0,[z7,z0,z33,z1,z2,z3,z5]),(0,[z7,z0,z1,z2,z3,z5,z13]),(0,[z0,z1,z2,z3,z407,z5,z11]),(0,[z0,z89,z1,z2,z34,z5,z11]),(0,[z0,z1,z2,z3,z112,z5,z154])],[(0,[z55,z0,z137,z2,z3,z5,z11]),(0,[z7,z127,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z408,z5,z11]),(1,[z0,z137,z2,z3,z5,z32]),(0,[z0,z1,z2,z3,z409,z5,z11]),(0,[z0,z410,z1,z2,z3,z5,z11])],[(0,[z127,z1,z2,z36,z3,z5,z11]),(1,[z0,z411,z2,z3,z5,z11]),(0,[z0,z211,z1,z2,z3,z5,z11]),(1,[z0,z1,z2,z57,z3,z5]),(0,[z240,z1,z2,z70,z3,z5,z11]),(0,[z0,z1,z2,z3,z295,z5,z11]),(0,[z0,z133,z1,z2,z3,z5,z11])]],
   [[(0,[z240,z55,z0,z2,z3,z5,z11]),(0,[z0,z87,z2,z412,z3,z5,z11]),(0,[z0,z413,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z414,z5,z11]),(0,[z0,z415,z1,z2,z3,z5,z11]),(0,[z0,z84,z1,z2,z3,z5,z11]),(0,[z0,z1,z79,z2,z3,z5,z11]),(0,[z0,z416,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z135,z3,z46,z11])],[(0,[z0,z417,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z418,z11]),(0,[z56,z0,z39,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z11,z419])],[(0,[z0,z248,z1,z178,z2,z3,z5]),(0,[z0,z1,z36,z3,z5,z59,z11]),(0,[z201,z7,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z206,z5,z11]),(0,[z0,z1,z2,z3,z420,z5,z11]),(0,[z0,z1,z2,z421,z3,z5,z11]),(0,[z0,z1,z2,z80,z3,z5,z77]),(0,[z422,z0,z1,z2,z3,z5,z11]),(0,[z0,z1,z423,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z16,z116,z5])],[(0,[z55,z0,z2,z3,z116,z5,z11]),(0,[z111,z56,z0,z1,z2,z3,z5]),(0,[z56,z0,z1,z2,z155,z3,z5]),(0,[z103,z0,z1,z2,z3,z5,z11]),(0,[z0,z1,z424,z2,z3,z5,z11])],[(0,[z19,z0,z2,z3,z5,z68,z11]),(0,[z56,z0,z64,z1,z2,z3,z5]),(0,[z0,z425,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z426,z3,z5,z11]),(0,[z0,z1,z2,z3,z427,z5,z11]),(0,[z0,z1,z2,z428,z3,z5,z11]),(0,[z0,z1,z2,z3,z429,z5,z11])],[(0,[z0,z1,z2,z142,z3,z5,z11]),(0,[z56,z0,z1,z2,z3,z5,z17])],[(0,[z56,z0,z1,z2,z36,z3,z5]),(0,[z1,z2,z70,z3,z58,z5,z11]),(1,[z430,z0,z1,z2,z3,z5]),(0,[z7,z0,z234,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z21,z5,z11]),(0,[z0,z1,z431,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z432,z11]),(0,[z0,z1,z2,z3,z5,z318,z46]),(0,[z174,z1,z2,z3,z5,z11,z24])],[(0,[z0,z1,z2,z305,z3,z5,z11]),(1,[z0,z1,z2,z3,z5,z313]),(0,[z240,z7,z0,z1,z2,z3,z5]),(0,[z0,z1,z3,z5,z59,z11,z364]),(1,[z174,z1,z2,z3,z5,z11])]],
   [[(0,[z309,z1,z2,z70,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z11,z433]),(1,[z0,z1,z2,z3,z5,z316]),(0,[z0,z1,z2,z3,z434,z5,z11]),(0,[z0,z1,z2,z3,z5,z435,z11]),(0,[z0,z1,z436,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z437,z5,z11])],[(0,[z19,z0,z42,z2,z3,z5,z11]),(0,[z0,z137,z84,z2,z3,z5,z11]),(0,[z438,z0,z1,z2,z3,z5,z11]),(0,[z0,z439,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z11,z440]),(0,[z0,z39,z1,z2,z3,z5,z11])],[(0,[z0,z181,z1,z2,z3,z5,z441]),(0,[z442,z0,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z443,z3,z5,z11]),(0,[z309,z0,z1,z2,z58,z5,z11]),(0,[z0,z2,z3,z4,z5,z444,z11]),(0,[z7,z0,z1,z2,z3,z116,z5]),(1,[z0,z1,z23,z3,z5,z364])],[(1,[z0,z2,z3,z445,z5,z11]),(0,[z7,z0,z89,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z446,z5,z11])],[(0,[z56,z0,z1,z87,z2,z3,z5]),(1,[z0,z50,z1,z3,z5,z11]),(0,[z0,z267,z1,z2,z3,z5,z11]),(0,[z447,z0,z1,z2,z3,z5,z11]),(0,[z0,z448,z1,z2,z3,z5,z11]),(0,[z449,z0,z1,z2,z3,z5,z11]),(0,[z450,z0,z1,z2,z3,z5,z11]),(0,[z1,z2,z3,z5,z451,z46,z11]),(0,[z0,z1,z2,z3,z452,z5,z11])],[(0,[z0,z181,z1,z2,z3,z5,z453]),(0,[z240,z0,z1,z2,z135,z3,z11]),(0,[z297,z7,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z213,z11])],[(1,[z0,z1,z2,z3,z128,z5]),(0,[z0,z1,z2,z454,z3,z5,z11]),(0,[z0,z28,z1,z2,z3,z5,z391]),(0,[z0,z1,z2,z135,z3,z5,z11]),(0,[z0,z1,z2,z3,z455,z5,z11])],[(0,[z456,z0,z1,z2,z3,z5,z11]),(0,[z7,z309,z0,z1,z2,z3,z5]),(0,[z56,z56,z0,z1,z2,z3,z5]),(0,[z0,z1,z101,z3,z22,z5,z11]),(0,[z0,z457,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z458,z11])]],
   [[(0,[z18,z0,z64,z1,z2,z5,z11]),(0,[z0,z89,z2,z3,z168,z5,z11]),(0,[z0,z1,z2,z3,z219,z5,z11]),(0,[z0,z1,z2,z3,z5,z46,z11])],[(0,[z0,z1,z2,z3,z5,z228,z11]),(0,[z0,z1,z2,z459,z3,z5,z11]),(0,[z0,z28,z2,z3,z5,z77,z11]),(0,[z0,z1,z2,z3,z5,z460,z11])],[(0,[z55,z204,z0,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z461,z5,z11]),(0,[z56,z0,z1,z79,z2,z3,z5]),(0,[z7,z0,z1,z355,z2,z3,z5]),(0,[z7,z0,z84,z1,z2,z3,z5]),(0,[z0,z9,z42,z2,z3,z5,z11]),(1,[z0,z1,z405,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z462,z11])],[(0,[z19,z0,z79,z2,z3,z5,z11]),(0,[z463,z0,z1,z2,z3,z5,z11]),(0,[z126,z0,z1,z36,z3,z5,z11]),(0,[z309,z0,z1,z2,z70,z5,z11]),(0,[z0,z89,z1,z2,z10,z5,z11]),(0,[z0,z1,z2,z3,z464,z5,z11])],[(0,[z19,z0,z88,z2,z3,z5,z11]),(0,[z0,z160,z2,z3,z58,z5,z11]),(0,[z240,z0,z1,z2,z3,z5,z11]),(0,[z240,z1,z2,z3,z5,z68,z11]),(0,[z56,z0,z74,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z465,z11]),(0,[z0,z33,z1,z2,z34,z5,z11]),(0,[z0,z1,z2,z135,z3,z110,z11])],[(0,[z463,z19,z0,z2,z3,z5,z11]),(0,[z19,z0,z45,z2,z3,z5,z11]),(0,[z0,z466,z1,z2,z3,z5,z11])],[(0,[z240,z19,z0,z2,z3,z5,z11]),(0,[z19,z0,z100,z2,z3,z5,z11]),(0,[z127,z0,z64,z1,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z467,z11]),(0,[z0,z1,z2,z3,z188,z5,z11]),(0,[z0,z382,z1,z2,z3,z5,z11])],[(0,[z19,z0,z2,z3,z5,z11,z24]),(0,[z0,z1,z2,z3,z5,z352,z11]),(0,[z7,z0,z0,z1,z2,z3,z5]),(0,[z0,z468,z1,z2,z3,z5,z11]),(0,[z0,z64,z1,z2,z3,z5,z11])]],
   [[(1,[z0,z1,z60,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z469,z11]),(0,[z0,z1,z2,z3,z5,z451,z11]),(1,[z0,z1,z2,z217,z5,z11])],[(0,[z76,z55,z0,z2,z3,z5,z11]),(0,[z0,z470,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z445,z5,z11]),(1,[z7,z0,z1,z53,z3,z5]),(0,[z7,z0,z1,z2,z3,z5,z29]),(0,[z7,z0,z1,z2,z3,z5,z46]),(0,[z7,z0,z1,z2,z3,z5,z59]),(0,[z165,z0,z1,z2,z3,z116,z11])],[(0,[z19,z0,z2,z305,z3,z5,z11]),(0,[z0,z1,z471,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z472,z5,z11]),(1,[z0,z473,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z474,z11])],[(0,[z0,z181,z1,z2,z3,z5,z11]),(0,[z19,z0,z2,z3,z5,z77,z11]),(0,[z475,z0,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z476,z3,z5,z11]),(0,[z0,z477,z1,z2,z3,z5,z11]),(0,[z0,z1,z3,z112,z5,z13,z11]),(0,[z0,z1,z2,z3,z5,z11,z364])],[(0,[z478,z55,z0,z2,z3,z5,z11]),(0,[z479,z0,z1,z2,z3,z5,z11]),(0,[z0,z51,z1,z2,z3,z5,z11]),(0,[z0,z480,z1,z2,z3,z5,z11]),(0,[z0,z481,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z16,z5,z32]),(1,[z0,z133,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z5,z11,z482]),(0,[z7,z0,z1,z2,z3,z5,z52]),(0,[z0,z483,z1,z2,z3,z5,z11]),(0,[z0,z234,z1,z2,z3,z16,z5])],[(0,[z127,z0,z1,z87,z3,z5,z11]),(1,[z0,z1,z484,z2,z5,z11]),(0,[z18,z0,z1,z79,z2,z5,z11]),(1,[z0,z2,z3,z250,z5,z11]),(0,[z56,z0,z1,z2,z3,z4,z5]),(0,[z0,z84,z1,z2,z3,z5,z77]),(0,[z0,z1,z2,z3,z5,z485,z11])],[(1,[z19,z0,z305,z3,z5,z11]),(0,[z0,z1,z2,z70,z3,z5,z11]),(0,[z0,z1,z486,z2,z3,z5,z11]),(1,[z0,z1,z67,z3,z5,z11]),(0,[z0,z28,z1,z2,z3,z5,z316]),(0,[z0,z1,z487,z2,z3,z5,z11])]],
   [[(0,[z0,z1,z2,z3,z227,z5,z11]),(0,[z0,z33,z2,z8,z3,z5,z11]),(0,[z0,z1,z2,z488,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z24,z32]),(0,[z0,z1,z2,z3,z5,z318,z11]),(1,[z0,z489,z2,z3,z5,z11])],[(0,[z19,z0,z2,z135,z3,z5,z11]),(0,[z55,z0,z2,z3,z5,z490,z11]),(0,[z0,z1,z2,z3,z5,z232,z11]),(0,[z126,z56,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z168,z5,z11]),(0,[z0,z1,z2,z3,z5,z282,z11])],[(0,[z0,z1,z2,z3,z5,z491,z11]),(0,[z0,z1,z492,z2,z3,z5,z11]),(0,[z0,z212,z1,z2,z3,z5,z11]),(0,[z103,z1,z2,z3,z5,z46,z11])],[(0,[z56,z19,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z493,z5,z11]),(0,[z389,z55,z0,z2,z3,z5,z11]),(0,[z126,z0,z1,z3,z112,z5,z11]),(0,[z0,z1,z2,z3,z5,z38,z52]),(0,[z0,z1,z2,z494,z3,z5,z11]),(0,[z7,z0,z1,z2,z3,z112,z5]),(0,[z0,z1,z2,z3,z5,z11,z495]),(0,[z496,z0,z1,z2,z3,z5,z11]),(0,[z0,z28,z9,z2,z3,z5,z11]),(0,[z0,z39,z1,z2,z3,z5,z17])],[(0,[z7,z0,z1,z2,z3,z5,z32]),(0,[z0,z1,z2,z3,z5,z497,z11]),(0,[z0,z2,z3,z168,z5,z29,z11]),(0,[z0,z1,z2,z3,z5,z498,z11])],[(0,[z19,z0,z2,z3,z58,z5,z11]),(0,[z0,z1,z2,z3,z5,z499,z11]),(0,[z0,z1,z2,z3,z500,z5,z11]),(0,[z0,z1,z484,z2,z36,z5,z11]),(1,[z0,z1,z256,z2,z3,z11]),(0,[z0,z411,z87,z2,z3,z5,z11]),(1,[z0,z501,z2,z3,z5,z11]),(0,[z0,z234,z1,z2,z3,z5,z11]),(0,[z0,z234,z1,z2,z3,z5,z24]),(0,[z0,z1,z2,z110,z5,z17,z11])],[(0,[z19,z0,z181,z2,z3,z5,z11]),(0,[z7,z0,z28,z1,z2,z3,z5]),(0,[z0,z1,z2,z502,z3,z5,z11])],[(0,[z503,z0,z1,z2,z3,z5,z11]),(0,[z56,z0,z1,z178,z2,z3,z5]),(0,[z0,z1,z87,z2,z3,z5,z11]),(0,[z225,z56,z0,z1,z2,z3,z5]),(0,[z0,z28,z1,z2,z3,z29,z11]),(0,[z0,z1,z2,z80,z3,z5,z11])]],
   [[(0,[z55,z56,z0,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z11,z504]),(0,[z56,z0,z137,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z11,z505]),(0,[z0,z1,z2,z3,z5,z29,z11]),(0,[z0,z1,z2,z3,z506,z5,z11])],[(0,[z503,z19,z0,z2,z3,z5,z11]),(0,[z55,z0,z23,z2,z3,z5,z11]),(0,[z55,z0,z2,z3,z110,z5,z11]),(0,[z126,z0,z1,z101,z3,z5,z11]),(0,[z56,z0,z1,z2,z507,z3,z5]),(0,[z0,z1,z3,z112,z5,z59,z11]),(0,[z0,z1,z2,z3,z5,z508,z11]),(0,[z509,z0,z1,z2,z3,z5,z11])],[(0,[z0,z510,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z511,z11]),(0,[z512,z0,z1,z2,z3,z5,z11]),(0,[z0,z33,z1,z2,z10,z5,z11]),(0,[z513,z0,z1,z2,z3,z5,z11])],[(0,[z55,z0,z2,z3,z22,z5,z11]),(0,[z0,z1,z514,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z515,z5,z11]),(0,[z0,z100,z1,z2,z3,z5,z11]),(0,[z0,z2,z3,z5,z516,z46,z11])],[(0,[z55,z0,z2,z36,z3,z5,z11]),(0,[z55,z0,z2,z3,z4,z5,z11]),(0,[z0,z1,z2,z3,z250,z5,z11]),(0,[z246,z56,z0,z1,z2,z3,z5]),(1,[z0,z261,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z517,z11]),(1,[z0,z39,z1,z2,z5,z17]),(0,[z518,z0,z1,z2,z3,z5,z11])],[(0,[z76,z0,z1,z2,z3,z5,z11]),(0,[z19,z0,z9,z2,z3,z5,z11]),(0,[z55,z7,z0,z1,z2,z3,z5]),(0,[z55,z0,z74,z2,z3,z5,z11]),(0,[z204,z0,z100,z1,z2,z3,z11])],[(0,[z519,z0,z1,z2,z3,z5,z11]),(0,[z18,z0,z1,z2,z110,z5,z11]),(0,[z56,z0,z1,z2,z3,z5,z520]),(0,[z0,z33,z2,z3,z5,z29,z11]),(0,[z0,z521,z1,z2,z3,z5,z11])],[(0,[z76,z19,z0,z2,z3,z5,z11]),(0,[z0,z522,z1,z2,z3,z5,z11]),(0,[z56,z0,z1,z2,z3,z5,z13])]],
   [[(0,[z165,z55,z0,z2,z3,z5,z11]),(0,[z478,z0,z1,z2,z3,z5,z11]),(0,[z56,z127,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z523,z5,z11]),(0,[z0,z9,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z524,z11]),(0,[z0,z1,z2,z3,z5,z525,z11]),(0,[z0,z1,z2,z526,z3,z5,z11]),(0,[z0,z527,z1,z2,z3,z5,z11])],[(1,[z7,z0,z1,z152,z3,z5]),(0,[z7,z0,z1,z2,z101,z3,z5]),(0,[z0,z528,z1,z2,z3,z5,z11]),(0,[z529,z0,z1,z2,z3,z5,z11]),(0,[z0,z530,z1,z2,z3,z5,z11]),(0,[z0,z1,z531,z2,z3,z5,z11])],[(0,[z0,z532,z1,z2,z3,z5,z11]),(0,[z0,z533,z1,z2,z3,z5,z11]),(1,[z0,z89,z2,z10,z5,z11]),(0,[z0,z534,z1,z2,z3,z5,z11]),(0,[z0,z535,z1,z2,z3,z5,z11])],[(0,[z19,z0,z2,z3,z116,z5,z11]),(0,[z0,z1,z2,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z536,z5,z11]),(0,[z0,z137,z234,z1,z2,z3,z5]),(0,[z537,z0,z1,z2,z3,z5,z11])],[(0,[z19,z0,z2,z3,z168,z5,z11]),(0,[z240,z18,z1,z2,z3,z5,z11]),(0,[z7,z0,z1,z2,z3,z58,z5]),(0,[z0,z1,z2,z3,z538,z5,z11])],[(1,[z55,z0,z2,z3,z5,z11]),(0,[z539,z55,z0,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z540,z5,z11]),(0,[z126,z0,z100,z1,z3,z5,z11]),(0,[z541,z0,z1,z2,z3,z5,z11]),(0,[z0,z230,z1,z2,z3,z5,z11]),(0,[z0,z542,z1,z2,z3,z5,z11])],[(0,[z0,z1,z2,z3,z5,z11,z294]),(0,[z240,z0,z45,z1,z2,z3,z11]),(0,[z0,z66,z1,z2,z5,z52,z11]),(0,[z0,z88,z1,z42,z3,z5,z11]),(0,[z0,z88,z2,z8,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z543,z11]),(0,[z0,z64,z501,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z544,z11]),(1,[z0,z212,z2,z3,z5,z11])],[(0,[z545,z0,z1,z2,z3,z5,z11]),(0,[z7,z18,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z546,z11]),(1,[z240,z1,z2,z3,z52,z11]),(0,[z0,z1,z547,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z548,z11]),(0,[z0,z64,z1,z3,z5,z59,z11]),(0,[z0,z1,z2,z3,z5,z549,z11]),(0,[z0,z1,z123,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z550,z11])]],
   [[(0,[z55,z0,z2,z3,z94,z5,z11]),(1,[z0,z1,z2,z3,z5,z441]),(0,[z551,z0,z1,z2,z3,z5,z11]),(0,[z240,z56,z0,z1,z2,z3,z5]),(0,[z56,z0,z234,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z552,z11])],[(0,[z0,z1,z2,z3,z5,z553,z11]),(0,[z0,z1,z2,z3,z5,z38,z11]),(0,[z0,z1,z42,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z554,z5,z11]),(0,[z0,z45,z1,z2,z135,z5,z11]),(0,[z0,z1,z555,z2,z3,z5,z11])],[(0,[z19,z0,z87,z2,z3,z5,z11]),(0,[z0,z556,z1,z2,z3,z5,z11]),(0,[z0,z2,z3,z445,z5,z52,z11]),(1,[z0,z1,z2,z188,z5,z11]),(0,[z557,z0,z1,z2,z3,z5,z11]),(0,[z165,z0,z1,z2,z3,z16,z11])],[(0,[z7,z0,z1,z2,z3,z110,z5]),(0,[z0,z2,z8,z3,z10,z5,z11]),(0,[z0,z1,z2,z558,z3,z5,z11]),(0,[z0,z234,z39,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z559,z5,z11])],[(0,[z55,z0,z2,z3,z112,z5,z11]),(0,[z56,z204,z0,z1,z2,z3,z5]),(1,[z7,z0,z1,z2,z3,z5]),(0,[z7,z56,z1,z2,z3,z5,z11]),(1,[z0,z560,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z561,z11]),(0,[z165,z0,z1,z2,z3,z16,z5])],[(0,[z0,z1,z233,z2,z3,z5,z11]),(0,[z0,z100,z1,z3,z5,z13,z11]),(0,[z0,z562,z1,z2,z3,z5,z11])],[(0,[z19,z0,z2,z3,z16,z5,z11]),(0,[z0,z2,z8,z3,z5,z11,z32]),(0,[z0,z563,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z564,z5,z11]),(0,[z0,z2,z3,z5,z282,z11,z24])],[]],
   [[(0,[z0,z565,z1,z2,z3,z5,z11]),(1,[z0,z51,z1,z3,z5,z11]),(0,[z7,z0,z1,z152,z3,z5,z11]),(0,[z0,z1,z2,z3,z566,z5,z11])],[(0,[z309,z56,z0,z1,z2,z3,z5]),(0,[z0,z137,z2,z3,z5,z11,z32]),(0,[z0,z1,z2,z80,z3,z5,z17]),(0,[z0,z1,z2,z3,z5,z567,z11])],[(0,[z19,z204,z0,z2,z3,z5,z11]),(0,[z55,z0,z2,z101,z3,z5,z11]),(1,[z56,z1,z2,z3,z4,z5]),(0,[z56,z0,z1,z291,z2,z3,z5]),(0,[z0,z1,z2,z34,z3,z5,z11]),(0,[z0,z568,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z11,z264])],[(0,[z0,z1,z23,z87,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z11,z6]),(0,[z0,z1,z2,z3,z569,z5,z11])],[(0,[z223,z55,z0,z2,z3,z5,z11]),(0,[z55,z0,z2,z3,z5,z52,z11]),(0,[z18,z0,z1,z2,z3,z5,z11]),(0,[z0,z234,z1,z2,z80,z3,z5]),(1,[z0,z1,z2,z3,z5,z264]),(0,[z165,z0,z1,z2,z3,z5,z11]),(0,[z165,z0,z1,z2,z3,z5,z24])],[(0,[z240,z0,z1,z2,z3,z4,z11]),(1,[z0,z1,z2,z3,z5,z6]),(0,[z456,z7,z0,z1,z2,z3,z5]),(0,[z0,z1,z570,z2,z3,z5,z11]),(0,[z571,z0,z1,z2,z3,z5,z11]),(0,[z0,z234,z1,z3,z5,z59,z11]),(0,[z0,z572,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z573,z11])],[(0,[z165,z19,z0,z2,z3,z5,z11]),(0,[z0,z574,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z575,z3,z5,z11]),(1,[z127,z1,z36,z3,z5,z11]),(1,[z0,z576,z2,z3,z5,z11]),(0,[z204,z0,z1,z2,z135,z3,z11]),(0,[z0,z89,z1,z2,z3,z5,z11])],[(0,[z19,z1,z178,z2,z3,z5,z11]),(0,[z0,z1,z87,z3,z5,z59,z11]),(0,[z0,z1,z2,z3,z5,z11,z11]),(0,[z0,z1,z2,z3,z5,z11,z577]),(0,[z0,z1,z195,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z11,z578]),(0,[z0,z2,z3,z168,z5,z77,z11]),(0,[z0,z64,z1,z23,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z11,z24])]],
   [[(0,[z0,z1,z2,z3,z5,z579,z11]),(0,[z55,z0,z33,z2,z3,z5,z11]),(1,[z0,z328,z1,z2,z3,z11]),(1,[z0,z2,z412,z3,z5,z11]),(0,[z0,z1,z2,z507,z3,z5,z11]),(0,[z0,z580,z1,z2,z3,z5,z11])],[(1,[z0,z1,z2,z3,z5,z11]),(0,[z55,z127,z0,z2,z3,z5,z11]),(0,[z539,z0,z1,z2,z3,z5,z11]),(0,[z56,z0,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z16,z5,z77]),(1,[z0,z1,z3,z5,z134,z11]),(0,[z0,z39,z25,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z116,z11,z24])],[(0,[z19,z0,z123,z2,z3,z5,z11]),(0,[z19,z0,z39,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z581,z5,z11]),(0,[z0,z1,z2,z70,z3,z5,z582]),(0,[z7,z0,z1,z2,z3,z5,z364]),(0,[z0,z1,z2,z3,z5,z583,z11]),(0,[z0,z1,z2,z3,z584,z5,z11]),(0,[z0,z1,z2,z585,z3,z5,z11])],[(1,[z19,z0,z2,z3,z5,z11]),(0,[z0,z1,z390,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z11,z586]),(0,[z0,z382,z2,z3,z4,z5,z11]),(0,[z0,z1,z587,z2,z3,z5,z11]),(0,[z0,z28,z2,z34,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z77,z11]),(0,[z0,z1,z2,z3,z5,z77,z24]),(0,[z0,z588,z1,z2,z3,z5,z11]),(0,[z0,z100,z1,z3,z5,z59,z11]),(0,[z0,z1,z2,z3,z5,z589,z11]),(0,[z0,z1,z2,z3,z5,z311,z11])],[(0,[z0,z1,z2,z3,z5,z590,z11]),(0,[z0,z560,z1,z2,z8,z3,z5]),(0,[z0,z1,z2,z3,z5,z591,z11])],[(0,[z19,z0,z64,z2,z3,z5,z11]),(0,[z1,z87,z2,z36,z3,z5,z11]),(0,[z204,z0,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z592,z3,z5,z11]),(0,[z0,z74,z1,z2,z3,z29,z11]),(0,[z0,z1,z2,z593,z3,z5,z11])],[(0,[z0,z594,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z595,z3,z5,z11]),(1,[z0,z2,z3,z5,z444,z11]),(0,[z596,z0,z1,z2,z3,z5,z11])],[(0,[z55,z0,z2,z3,z5,z11,z156]),(0,[z55,z0,z2,z3,z10,z5,z11]),(0,[z0,z1,z2,z597,z3,z5,z11]),(0,[z0,z1,z2,z3,z598,z5,z11]),(0,[z0,z74,z1,z405,z3,z5,z11])]],
   [[(0,[z7,z0,z1,z23,z2,z3,z5]),(0,[z0,z599,z1,z2,z3,z5,z11]),(0,[z0,z74,z2,z3,z168,z5,z11])],[(0,[z55,z0,z234,z2,z3,z5,z11]),(0,[z0,z249,z1,z2,z36,z5,z11]),(0,[z0,z1,z600,z2,z3,z5,z11]),(1,[z0,z1,z3,z366,z5,z11]),(0,[z0,z601,z1,z2,z3,z5,z11]),(0,[z0,z33,z2,z3,z5,z77,z11]),(0,[z0,z137,z1,z2,z3,z5,z32]),(0,[z0,z1,z3,z5,z208,z11,z24])],[(1,[z0,z448,z2,z3,z5,z11]),(0,[z602,z0,z1,z2,z3,z5,z11]),(0,[z0,z603,z1,z2,z3,z5,z11]),(0,[z0,z100,z1,z2,z3,z13,z11]),(0,[z604,z0,z1,z2,z3,z5,z11]),(0,[z605,z0,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z606,z11]),(0,[z0,z607,z1,z2,z3,z5,z11])],[(0,[z207,z0,z1,z2,z3,z5,z11]),(0,[z56,z0,z1,z2,z3,z5,z156]),(0,[z0,z28,z74,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z608,z5,z11]),(0,[z0,z1,z2,z3,z5,z609,z11]),(0,[z0,z1,z2,z3,z610,z5,z11])],[(0,[z0,z1,z576,z2,z3,z5,z11]),(0,[z0,z611,z1,z2,z3,z5,z11]),(0,[z0,z1,z612,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z16,z11,z24])],[(0,[z19,z0,z2,z34,z3,z5,z11]),(0,[z0,z556,z1,z2,z36,z3,z5]),(0,[z0,z411,z1,z2,z3,z5,z11]),(0,[z613,z0,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z58,z5,z11]),(0,[z0,z1,z2,z614,z3,z5,z11]),(0,[z56,z0,z1,z2,z3,z112,z5]),(0,[z7,z0,z1,z2,z3,z10,z5]),(0,[z0,z2,z3,z5,z68,z11,z131]),(0,[z0,z234,z1,z23,z3,z5,z11]),(0,[z0,z1,z2,z110,z5,z46,z11]),(0,[z615,z0,z1,z2,z3,z5,z11]),(0,[z0,z489,z2,z3,z5,z11,z24]),(0,[z616,z0,z1,z2,z3,z5,z11])],[(0,[z55,z0,z89,z2,z3,z5,z11]),(0,[z0,z1,z2,z412,z3,z5,z11]),(0,[z7,z0,z88,z1,z2,z3,z5]),(0,[z0,z2,z3,z10,z5,z29,z11]),(0,[z0,z1,z2,z617,z3,z5,z11])],[(0,[z0,z1,z1,z2,z3,z5,z11]),(1,[z19,z178,z2,z3,z5,z11]),(0,[z0,z1,z484,z2,z3,z5,z11]),(0,[z240,z0,z1,z2,z3,z52,z11]),(0,[z0,z1,z618,z2,z3,z5,z11]),(0,[z619,z0,z1,z2,z3,z5,z11])]],
   [[(0,[z19,z0,z2,z3,z5,z13,z11]),(0,[z55,z0,z2,z202,z3,z5,z11]),(0,[z223,z0,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z11,z620]),(0,[z56,z0,z1,z123,z2,z3,z5]),(0,[z7,z0,z100,z1,z2,z3,z5]),(0,[z0,z1,z2,z621,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z622,z11]),(0,[z0,z339,z2,z3,z5,z46,z11]),(0,[z0,z1,z2,z3,z5,z11,z623]),(0,[z0,z39,z1,z2,z3,z5,z85])],[(0,[z0,z160,z1,z2,z3,z5,z11]),(0,[z0,z448,z2,z3,z5,z52,z11]),(1,[z0,z296,z2,z3,z5,z11]),(0,[z0,z1,z624,z2,z3,z5,z11])],[(0,[z55,z309,z0,z2,z3,z5,z11]),(0,[z0,z576,z2,z36,z3,z5,z11]),(1,[z0,z179,z2,z3,z5,z11]),(0,[z0,z179,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z11,z625]),(0,[z0,z88,z1,z8,z3,z5,z11]),(0,[z0,z1,z231,z3,z5,z11,z85]),(0,[z165,z0,z39,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z626,z5,z11]),(0,[z0,z100,z1,z23,z3,z5,z11]),(0,[z0,z627,z1,z2,z3,z5,z11])],[(0,[z0,z1,z2,z628,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z444,z11]),(0,[z629,z0,z1,z2,z3,z5,z11]),(0,[z0,z28,z1,z2,z3,z168,z11])],[(0,[z19,z0,z74,z2,z3,z5,z11]),(0,[z55,z0,z84,z2,z3,z5,z11]),(1,[z0,z2,z193,z3,z5,z11]),(0,[z0,z33,z1,z2,z3,z5,z11]),(0,[z0,z1,z23,z2,z3,z5,z364]),(0,[z0,z45,z1,z2,z80,z5,z11])],[(0,[z55,z56,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z630,z5,z11]),(0,[z0,z1,z2,z3,z5,z631,z11]),(0,[z0,z1,z123,z2,z3,z13,z11])],[(0,[z632,z0,z1,z2,z3,z5,z11]),(0,[z7,z0,z1,z2,z3,z5,z68]),(0,[z0,z2,z34,z3,z168,z5,z11]),(0,[z0,z1,z2,z3,z5,z633,z11]),(1,[z0,z339,z2,z3,z5,z11])]],
   [[(0,[z0,z28,z1,z2,z3,z5,z11]),(0,[z1,z2,z3,z5,z124,z11,z24])],[(0,[z0,z1,z2,z3,z5,z5,z11]),(0,[z0,z634,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z635,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z11,z636])],[(0,[z19,z0,z1,z83,z3,z5,z11]),(0,[z55,z0,z0,z2,z3,z5,z11]),(0,[z0,z261,z2,z3,z5,z68,z11]),(0,[z637,z0,z1,z2,z3,z5,z11])],[(0,[z309,z0,z64,z1,z2,z5,z11]),(0,[z76,z7,z0,z1,z2,z3,z5]),(0,[z0,z33,z9,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z638,z11]),(0,[z0,z1,z2,z3,z5,z11,z639]),(0,[z0,z1,z2,z3,z5,z640,z11]),(0,[z165,z0,z1,z2,z80,z3,z5]),(0,[z0,z1,z2,z3,z116,z5,z11]),(0,[z0,z1,z2,z3,z116,z5,z24])],[(0,[z127,z0,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z520,z11]),(0,[z0,z1,z2,z3,z641,z5,z11]),(1,[z0,z1,z2,z3,z21,z5])],[(0,[z0,z1,z2,z3,z642,z5,z11]),(0,[z0,z1,z2,z643,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z644,z11]),(0,[z0,z1,z2,z3,z5,z11,z645]),(0,[z0,z1,z2,z3,z646,z5,z11]),(0,[z647,z0,z1,z2,z3,z5,z11]),(0,[z0,z489,z1,z2,z3,z5,z11])],[(0,[z19,z0,z2,z3,z5,z59,z11]),(0,[z19,z0,z2,z3,z5,z11,z85]),(0,[z0,z1,z390,z2,z36,z3,z5]),(0,[z0,z1,z2,z3,z648,z5,z11])],[(0,[z0,z28,z137,z2,z3,z5,z11]),(0,[z0,z473,z123,z2,z3,z5,z11])]],
   [[(0,[z7,z0,z181,z1,z2,z3,z5]),(0,[z0,z1,z649,z2,z3,z5,z11])],[(0,[z0,z1,z650,z2,z3,z5,z11]),(0,[z651,z0,z1,z2,z3,z5,z11])],[(0,[z19,z0,z1,z2,z3,z5,z11]),(0,[z0,z652,z1,z2,z3,z5,z11]),(1,[z165,z0,z1,z2,z3,z16])],[(0,[z0,z1,z2,z653,z3,z5,z11]),(0,[z0,z1,z2,z193,z3,z5,z11]),(0,[z129,z0,z1,z2,z3,z5,z11]),(0,[z541,z7,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z654,z3,z5,z11])],[(0,[z19,z19,z0,z2,z3,z5,z11]),(0,[z19,z0,z2,z3,z112,z5,z11]),(1,[z0,z574,z1,z2,z3,z5]),(0,[z126,z0,z64,z1,z3,z5,z11]),(0,[z0,z50,z1,z3,z58,z5,z11]),(0,[z1,z2,z3,z5,z68,z11,z156]),(0,[z0,z1,z2,z3,z5,z655,z11])],[(0,[z0,z1,z2,z3,z5,z656,z11]),(0,[z0,z137,z2,z3,z168,z5,z11])],[(0,[z55,z0,z178,z2,z3,z5,z11]),(0,[z309,z0,z45,z1,z2,z5,z11]),(0,[z140,z0,z1,z2,z3,z5,z11]),(0,[z56,z0,z1,z2,z3,z22,z5]),(0,[z551,z7,z0,z1,z2,z3,z5]),(0,[z7,z0,z1,z2,z3,z16,z5]),(0,[z0,z107,z1,z2,z3,z22,z5]),(0,[z0,z1,z79,z2,z101,z5,z11]),(0,[z657,z0,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z658,z3,z5,z11]),(0,[z0,z1,z659,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z16,z5,z11])],[(0,[z19,z0,z2,z3,z119,z5,z11]),(0,[z430,z0,z1,z2,z3,z5,z52]),(0,[z0,z1,z2,z3,z660,z5,z11]),(0,[z204,z0,z45,z1,z2,z3,z11]),(0,[z0,z64,z1,z3,z22,z5,z11]),(0,[z0,z661,z1,z2,z3,z5,z11]),(0,[z0,z1,z79,z101,z3,z5,z11]),(0,[z0,z1,z23,z2,z3,z5,z59]),(1,[z0,z1,z2,z5,z311,z11])]],
   [[(0,[z662,z0,z1,z2,z3,z5,z11]),(1,[z1,z2,z3,z5,z451,z11])],[(0,[z19,z0,z137,z2,z3,z5,z11]),(0,[z55,z0,z28,z2,z3,z5,z11]),(0,[z309,z0,z1,z79,z2,z5,z11]),(0,[z56,z0,z1,z2,z70,z3,z5]),(0,[z7,z0,z1,z2,z135,z3,z5]),(0,[z0,z1,z23,z3,z5,z11,z364]),(1,[z0,z2,z3,z5,z516,z11])],[(0,[z662,z19,z0,z2,z3,z5,z11]),(0,[z19,z0,z2,z101,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z11,z663]),(0,[z0,z1,z664,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z665,z5,z11]),(0,[z0,z1,z2,z3,z5,z11,z582]),(0,[z56,z0,z33,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z666,z11]),(0,[z0,z1,z3,z5,z150,z46,z11]),(0,[z0,z296,z1,z2,z3,z5,z11])],[(0,[z447,z56,z0,z1,z2,z3,z5]),(0,[z449,z56,z0,z1,z2,z3,z5])],[(0,[z126,z0,z1,z87,z3,z5,z11]),(1,[z0,z1,z2,z3,z5,z582]),(0,[z0,z66,z1,z2,z3,z5,z11]),(0,[z7,z0,z1,z2,z104,z3,z5]),(0,[z7,z0,z1,z2,z3,z168,z5]),(1,[z0,z397,z2,z3,z5,z11])],[(0,[z667,z0,z1,z2,z3,z5,z11])],[(1,[z0,z248,z1,z2,z3,z5]),(0,[z7,z0,z1,z2,z3,z5,z11]),(0,[z7,z1,z2,z3,z5,z68,z11]),(0,[z7,z0,z1,z2,z3,z5,z24]),(0,[z0,z1,z2,z3,z5,z668,z11]),(0,[z0,z33,z1,z67,z3,z5,z11]),(0,[z0,z1,z501,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z669,z11]),(0,[z0,z1,z670,z2,z3,z5,z11]),(0,[z0,z1,z2,z80,z3,z5,z85]),(0,[z0,z1,z2,z3,z5,z134,z11])],[(0,[z55,z0,z298,z2,z3,z5,z11]),(0,[z147,z0,z1,z2,z3,z5,z11]),(0,[z55,z0,z2,z8,z3,z5,z11]),(1,[z126,z1,z87,z3,z5,z11]),(1,[z56,z1,z2,z3,z5,z156]),(0,[z0,z1,z2,z53,z3,z5,z11]),(0,[z0,z1,z2,z3,z671,z5,z11]),(0,[z0,z1,z2,z3,z5,z672,z11]),(1,[z0,z1,z2,z135,z110,z11]),(0,[z0,z673,z1,z2,z3,z5,z11]),(0,[z0,z1,z151,z3,z5,z11,z24])]],
   [[(0,[z7,z19,z0,z2,z3,z5,z11]),(0,[z55,z0,z2,z3,z5,z11,z364]),(0,[z0,z1,z2,z3,z674,z5,z11]),(0,[z0,z1,z2,z3,z5,z675,z11]),(1,[z0,z2,z263,z3,z5,z11])],[(0,[z0,z88,z9,z2,z3,z5,z11]),(0,[z0,z2,z3,z10,z5,z77,z11]),(1,[z0,z1,z2,z3,z219,z5]),(0,[z0,z1,z2,z3,z676,z5,z11]),(1,[z0,z1,z3,z5,z150,z11])],[(0,[z165,z7,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z677,z11]),(0,[z0,z1,z2,z3,z5,z11,z678])],[(0,[z0,z1,z2,z3,z5,z441,z11]),(0,[z0,z1,z679,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z680,z11]),(0,[z0,z1,z2,z3,z681,z5,z11]),(0,[z0,z1,z2,z3,z301,z5,z11]),(0,[z0,z1,z2,z3,z682,z5,z11]),(1,[z0,z74,z2,z3,z168,z11])],[(0,[z0,z1,z2,z3,z5,z11,z453]),(0,[z340,z0,z1,z2,z3,z5,z11]),(0,[z56,z0,z1,z2,z3,z5,z364]),(0,[z0,z1,z60,z2,z3,z5,z11]),(0,[z0,z28,z89,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z11,z683]),(0,[z0,z1,z2,z3,z5,z11,z684]),(0,[z0,z1,z2,z3,z685,z5,z11]),(0,[z0,z1,z2,z3,z5,z686,z11])],[(0,[z18,z0,z1,z2,z70,z5,z11]),(0,[z0,z560,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z687,z3,z5,z11]),(0,[z0,z137,z1,z23,z2,z3,z5])],[(1,[z0,z1,z2,z3,z5,z453]),(0,[z0,z1,z2,z3,z366,z5,z11]),(1,[z0,z1,z2,z3,z5,z73])],[(0,[z18,z309,z1,z2,z3,z5,z11]),(0,[z240,z0,z1,z123,z2,z3,z11]),(0,[z688,z0,z1,z2,z3,z5,z11]),(0,[z56,z0,z1,z2,z3,z116,z5]),(0,[z0,z689,z1,z2,z3,z5,z11]),(0,[z0,z690,z1,z2,z3,z5,z11]),(0,[z691,z0,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z516,z11])]],
   [[(0,[z55,z0,z2,z3,z5,z17,z11]),(0,[z1,z2,z70,z3,z4,z5,z11]),(0,[z56,z0,z89,z1,z2,z3,z5]),(0,[z0,z84,z2,z8,z3,z5,z11]),(0,[z0,z1,z2,z692,z3,z5,z11]),(0,[z0,z693,z1,z2,z3,z5,z11]),(0,[z0,z64,z1,z3,z112,z5,z11]),(0,[z0,z1,z2,z694,z3,z5,z11])],[(0,[z19,z0,z234,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z490,z11]),(0,[z309,z0,z1,z2,z110,z5,z11]),(0,[z0,z1,z2,z3,z695,z5,z11]),(0,[z0,z1,z23,z2,z3,z16,z5])],[(0,[z0,z574,z1,z178,z2,z3,z5]),(0,[z55,z18,z0,z2,z3,z5,z11]),(0,[z56,z0,z1,z23,z2,z3,z5]),(0,[z0,z1,z2,z696,z3,z5,z11]),(0,[z0,z1,z397,z2,z3,z5,z11]),(0,[z697,z0,z1,z2,z3,z5,z11])],[(1,[z7,z19,z0,z2,z3,z5]),(0,[z0,z1,z83,z2,z3,z5,z11]),(1,[z55,z7,z0,z2,z3,z5]),(1,[z0,z556,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z698,z11])],[(1,[z0,z1,z83,z3,z5,z11]),(0,[z699,z0,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z86,z11]),(0,[z55,z0,z2,z80,z3,z5,z11]),(0,[z0,z1,z2,z3,z700,z5,z11])],[(0,[z55,z0,z2,z3,z5,z29,z11]),(0,[z0,z1,z2,z3,z5,z701,z11]),(0,[z430,z0,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z702,z5,z11]),(0,[z0,z64,z1,z2,z101,z5,z11]),(0,[z0,z703,z1,z2,z3,z5,z11])],[(1,[z19,z0,z83,z3,z5,z11]),(0,[z699,z19,z0,z2,z3,z5,z11]),(0,[z19,z0,z89,z2,z3,z5,z11]),(0,[z0,z1,z36,z8,z3,z5,z11]),(0,[z56,z1,z2,z3,z4,z5,z11]),(0,[z0,z74,z1,z2,z3,z5,z11]),(0,[z704,z0,z1,z2,z3,z5,z11])],[(1,[z0,z222,z2,z3,z5,z11]),(0,[z0,z1,z2,z705,z3,z5,z11]),(1,[z0,z267,z1,z2,z3,z5]),(0,[z0,z706,z1,z2,z3,z5,z11]),(0,[z56,z0,z84,z1,z2,z3,z5]),(0,[z0,z473,z1,z2,z3,z5,z11])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z55,z602,z2,z3,z5,z11]),(0,[z0,z2,z3,z5,z707,z11])],[(0,[z56,z0,z1,z152,z3,z5]),(0,[z56,z0,z1,z151,z3,z5])],[(0,[z55,z0,z2,z135,z110,z11]),(0,[z0,z222,z256,z2,z3,z11]),(0,[z309,z56,z1,z2,z70,z5]),(0,[z240,z56,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z5,z708]),(0,[z0,z234,z1,z3,z5,z709])],[(0,[z56,z690,z1,z2,z3,z5]),(0,[z0,z710,z2,z3,z5,z11]),(0,[z56,z0,z2,z3,z5,z282])],[(0,[z0,z711,z2,z3,z5,z11]),(0,[z0,z1,z2,z712,z5,z11]),(0,[z0,z1,z2,z3,z5,z713])],[(0,[z56,z0,z710,z2,z3,z5]),(0,[z56,z1,z2,z3,z5,z548])],[(0,[z0,z1,z2,z3,z5,z714])],[(0,[z19,z693,z2,z3,z5,z11]),(0,[z0,z348,z8,z3,z5,z11])],[(0,[z715,z0,z2,z3,z5,z11]),(0,[z7,z0,z1,z716,z3,z5]),(0,[z0,z33,z60,z2,z3,z5])],[(0,[z19,z2,z3,z5,z332,z11]),(0,[z0,z717,z1,z3,z5,z11]),(0,[z225,z0,z233,z2,z3,z5]),(0,[z0,z405,z3,z168,z5,z11])],[(0,[z0,z1,z2,z3,z5,z718]),(0,[z7,z0,z160,z2,z3,z5]),(0,[z0,z1,z2,z3,z16,z99]),(0,[z297,z0,z1,z152,z3,z5]),(0,[z719,z0,z1,z2,z3,z5])],[(0,[z0,z2,z3,z5,z11,z720]),(0,[z0,z721,z1,z2,z5,z11]),(0,[z0,z1,z60,z101,z3,z5]),(0,[z0,z722,z2,z3,z5,z11]),(0,[z0,z723,z2,z3,z5,z11])],[(0,[z0,z724,z2,z3,z5,z11]),(0,[z240,z0,z66,z1,z2,z11]),(0,[z7,z0,z1,z725,z3,z5]),(0,[z726,z0,z1,z2,z3,z5])],[(0,[z0,z2,z445,z188,z5,z11]),(0,[z0,z39,z2,z54,z3,z5])],[(0,[z240,z56,z19,z2,z3,z5]),(0,[z0,z1,z727,z3,z5,z11])],[(0,[z463,z0,z305,z3,z5,z11]),(0,[z19,z0,z2,z3,z5,z728]),(0,[z7,z1,z2,z3,z5,z304])]],
   [[(0,[z19,z0,z2,z5,z311,z11]),(0,[z0,z1,z729,z3,z5,z11]),(0,[z0,z730,z2,z3,z5,z11])],[(0,[z56,z127,z1,z36,z3,z5]),(0,[z56,z157,z1,z2,z3,z5]),(0,[z0,z1,z195,z3,z5,z11]),(0,[z0,z487,z8,z3,z5,z11]),(0,[z0,z652,z2,z3,z29,z11]),(0,[z174,z1,z2,z3,z5,z32]),(1,[z0,z1,z2,z731,z11])],[(0,[z0,z2,z3,z5,z732,z11]),(0,[z0,z2,z733,z3,z5,z11]),(0,[z0,z481,z8,z3,z5,z11]),(0,[z0,z234,z1,z363,z3,z5])],[(0,[z0,z1,z2,z3,z5,z582]),(0,[z0,z1,z2,z734,z3,z5]),(0,[z56,z0,z296,z2,z3,z5]),(0,[z0,z1,z2,z3,z735,z11]),(0,[z0,z2,z736,z3,z5,z11]),(0,[z0,z737,z231,z3,z5,z11])],[(0,[z120,z0,z2,z3,z114,z11]),(0,[z97,z0,z202,z3,z5,z11]),(0,[z738,z0,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z739]),(0,[z0,z1,z2,z3,z740,z5])],[(0,[z127,z1,z484,z36,z5,z11]),(0,[z0,z328,z1,z484,z2,z11]),(0,[z0,z1,z2,z741,z5,z11]),(0,[z0,z742,z1,z3,z5,z11])],[(0,[z56,z1,z2,z3,z5,z156]),(0,[z0,z743,z1,z2,z5,z11]),(0,[z7,z0,z1,z2,z217,z5]),(0,[z0,z1,z744,z3,z5,z11]),(0,[z0,z1,z2,z135,z110,z11])],[(0,[z7,z19,z2,z3,z5,z68]),(0,[z745,z0,z2,z3,z5,z11]),(0,[z55,z0,z2,z37,z3,z11]),(0,[z55,z0,z2,z3,z5,z38]),(0,[z0,z2,z263,z3,z5,z11]),(0,[z174,z1,z3,z5,z208,z11])],[(0,[z0,z746,z2,z3,z5,z11]),(0,[z0,z1,z152,z3,z5,z280]),(0,[z747,z1,z2,z3,z5,z11])],[(0,[z0,z748,z1,z2,z3,z5]),(0,[z0,z1,z23,z53,z3,z5]),(0,[z0,z749,z2,z3,z5,z11]),(0,[z0,z1,z750,z3,z5,z11])],[(0,[z55,z19,z2,z3,z5,z11]),(0,[z19,z0,z2,z3,z219,z5]),(0,[z19,z0,z3,z5,z150,z11]),(0,[z56,z0,z89,z2,z10,z5]),(0,[z0,z137,z1,z152,z3,z5]),(0,[z0,z39,z1,z2,z5,z435])],[],[(0,[z0,z751,z1,z3,z5,z11]),(0,[z0,z1,z2,z3,z752,z11]),(0,[z0,z1,z2,z188,z5,z38]),(0,[z0,z753,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z709]),(0,[z0,z1,z231,z3,z5,z24])],[(0,[z0,z328,z576,z2,z3,z11]),(0,[z240,z66,z1,z2,z52,z11]),(0,[z7,z56,z1,z53,z3,z5]),(0,[z0,z84,z60,z2,z3,z5]),(0,[z754,z0,z1,z2,z3,z5])],[(0,[z0,z1,z2,z755,z5,z11]),(0,[z756,z0,z2,z3,z5,z11])],[(0,[z0,z1,z757,z2,z3,z5]),(0,[z0,z758,z1,z2,z3,z5]),(0,[z0,z1,z2,z80,z295,z5]),(0,[z1,z759,z2,z3,z5,z11])]],
   [[(0,[z223,z0,z84,z2,z3,z5]),(0,[z0,z87,z54,z3,z5,z11]),(0,[z56,z0,z179,z2,z3,z5]),(0,[z760,z103,z1,z2,z3,z5])],[(0,[z7,z0,z69,z2,z3,z5])],[(0,[z0,z1,z2,z3,z761,z11]),(0,[z0,z762,z1,z2,z3,z5]),(0,[z0,z2,z3,z5,z77,z763])],[(0,[z764,z1,z2,z3,z5,z11])],[(0,[z201,z0,z137,z2,z3,z5]),(0,[z0,z1,z765,z3,z5,z11])],[(0,[z55,z0,z748,z2,z3,z5]),(0,[z0,z766,z2,z3,z5,z11]),(0,[z0,z767,z1,z2,z3,z5])],[(0,[z132,z56,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z5,z768]),(0,[z1,z2,z3,z5,z11,z769]),(0,[z0,z473,z123,z3,z112,z11])],[(0,[z0,z1,z60,z36,z3,z5]),(0,[z0,z2,z770,z3,z5,z11]),(0,[z0,z1,z2,z771,z3,z5]),(0,[z0,z489,z2,z5,z311,z11])],[(0,[z0,z1,z2,z3,z206,z24]),(0,[z0,z84,z2,z3,z5,z77]),(0,[z772,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z773]),(0,[z0,z224,z1,z2,z5,z17])],[(0,[z19,z0,z774,z3,z5,z11]),(0,[z0,z1,z775,z3,z5,z11]),(0,[z55,z0,z107,z2,z3,z5]),(0,[z55,z2,z3,z5,z451,z11]),(0,[z0,z1,z2,z776,z5,z11]),(0,[z0,z1,z777,z3,z5,z11]),(0,[z7,z0,z1,z2,z778,z5]),(0,[z0,z1,z2,z3,z779,z5])],[(0,[z0,z1,z2,z3,z780,z5]),(0,[z0,z1,z2,z37,z3,z11]),(0,[z0,z1,z781,z3,z5,z11]),(0,[z0,z45,z1,z2,z46,z11]),(0,[z0,z1,z151,z217,z5,z11])],[(0,[z18,z19,z2,z58,z5,z11]),(0,[z430,z0,z51,z1,z3,z5]),(0,[z0,z2,z54,z3,z5,z24])],[(0,[z0,z1,z57,z183,z3,z5]),(0,[z0,z1,z2,z3,z782,z5]),(0,[z783,z0,z1,z2,z3,z5]),(0,[z7,z0,z2,z54,z3,z5]),(0,[z0,z501,z3,z112,z5,z11])],[(0,[z55,z0,z136,z3,z5,z11]),(0,[z0,z784,z2,z3,z5,z11]),(0,[z0,z785,z2,z3,z5,z11]),(0,[z0,z339,z3,z5,z150,z11])],[(0,[z0,z66,z1,z2,z5,z11]),(0,[z7,z0,z1,z2,z786,z5]),(0,[z0,z84,z2,z3,z5,z469])]],
   [[(0,[z19,z0,z50,z3,z5,z11]),(0,[z0,z1,z2,z787,z5,z11])],[(0,[z19,z178,z83,z3,z5,z11]),(0,[z0,z328,z1,z3,z59,z11]),(0,[z0,z1,z60,z87,z3,z5]),(0,[z0,z788,z2,z3,z5,z11]),(0,[z0,z28,z60,z2,z3,z5])],[(0,[z0,z89,z2,z608,z5,z11]),(0,[z0,z1,z789,z3,z5,z264])],[(0,[z0,z2,z3,z5,z790,z11]),(0,[z0,z1,z2,z791,z5,z11]),(0,[z0,z1,z2,z3,z5,z792]),(0,[z0,z2,z3,z168,z338,z11]),(0,[z0,z64,z54,z3,z5,z11]),(0,[z793,z0,z2,z3,z5,z11]),(0,[z0,z489,z151,z3,z5,z11])],[(0,[z0,z1,z794,z3,z5,z11]),(0,[z19,z388,z2,z3,z5,z11])],[(0,[z19,z651,z2,z3,z5,z11]),(0,[z0,z795,z2,z3,z5,z11]),(0,[z0,z230,z8,z3,z5,z11])],[(0,[z0,z1,z2,z3,z5,z796])],[(0,[z0,z2,z3,z797,z5,z11]),(0,[z430,z0,z1,z2,z188,z5])],[(0,[z19,z0,z560,z2,z3,z5]),(0,[z0,z2,z3,z250,z5,z313]),(0,[z0,z1,z798,z3,z5,z582]),(0,[z430,z0,z448,z2,z3,z5]),(0,[z799,z0,z1,z2,z3,z5]),(0,[z7,z0,z212,z2,z3,z5]),(0,[z174,z1,z2,z3,z116,z24])],[(0,[z19,z0,z800,z305,z3,z5]),(0,[z19,z0,z2,z3,z5,z318]),(0,[z19,z0,z2,z3,z5,z302]),(0,[z0,z328,z1,z42,z3,z11]),(0,[z56,z0,z64,z1,z22,z5]),(0,[z0,z1,z2,z3,z5,z801]),(0,[z1,z2,z3,z5,z68,z801])],[(0,[z0,z84,z2,z3,z5,z352]),(0,[z56,z0,z1,z484,z2,z5]),(0,[z0,z1,z2,z3,z5,z802]),(0,[z447,z0,z1,z2,z3,z520]),(0,[z0,z803,z2,z3,z5,z11]),(0,[z0,z804,z2,z3,z5,z11])],[(0,[z55,z127,z36,z3,z5,z11]),(0,[z0,z805,z2,z3,z5,z11]),(0,[z1,z2,z3,z5,z806,z11])],[(0,[z126,z0,z249,z1,z5,z11]),(0,[z56,z0,z222,z2,z3,z5]),(0,[z0,z1,z3,z5,z59,z709])],[(0,[z807,z0,z1,z2,z3,z5]),(0,[z174,z1,z23,z2,z3,z5])],[(0,[z0,z1,z808,z3,z5,z11]),(0,[z55,z0,z183,z3,z5,z11]),(0,[z0,z1,z809,z3,z5,z11])],[(0,[z55,z126,z87,z3,z5,z11]),(0,[z55,z0,z2,z3,z5,z391]),(0,[z0,z1,z2,z3,z5,z810]),(0,[z0,z81,z133,z1,z3,z5])]],
   [[(0,[z0,z2,z3,z5,z11,z131]),(0,[z0,z1,z2,z3,z5,z811]),(0,[z0,z1,z812,z3,z5,z11])],[(0,[z541,z56,z1,z2,z3,z5]),(0,[z1,z2,z3,z5,z11,z813])],[(0,[z55,z0,z123,z3,z112,z11]),(0,[z0,z814,z2,z3,z5,z11]),(0,[z691,z56,z1,z2,z3,z5]),(0,[z56,z0,z100,z1,z3,z13]),(0,[z0,z483,z1,z2,z3,z16]),(0,[z815,z1,z2,z3,z5,z11])],[(0,[z0,z1,z816,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z817]),(0,[z0,z818,z1,z3,z5,z11])],[(0,[z0,z1,z101,z461,z5,z11]),(0,[z0,z819,z2,z3,z5,z11]),(0,[z56,z149,z1,z2,z3,z5]),(0,[z56,z0,z2,z263,z3,z5]),(0,[z0,z1,z101,z3,z219,z5])],[(0,[z0,z1,z2,z820,z5,z11]),(0,[z55,z0,z3,z5,z208,z11])],[(0,[z0,z63,z2,z3,z5,z77]),(0,[z0,z1,z821,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z822])],[(0,[z0,z823,z2,z3,z5,z11]),(0,[z0,z296,z2,z3,z5,z302]),(0,[z0,z2,z3,z5,z77,z391]),(0,[z0,z100,z1,z3,z13,z11])],[(0,[z824,z0,z2,z3,z5,z11]),(0,[z0,z1,z2,z825,z5,z11]),(0,[z255,z0,z2,z3,z227,z11]),(0,[z0,z1,z23,z654,z3,z5])],[(0,[z0,z382,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z826]),(0,[z0,z827,z1,z2,z3,z5])],[(0,[z19,z0,z2,z3,z5,z828]),(0,[z0,z1,z2,z3,z5,z829])],[(0,[z19,z0,z2,z3,z5,z154]),(0,[z0,z1,z2,z786,z5,z11]),(0,[z539,z0,z2,z3,z490,z11]),(0,[z0,z1,z2,z217,z116,z5])],[(0,[z55,z0,z248,z2,z3,z5]),(0,[z0,z2,z830,z3,z5,z11]),(0,[z7,z0,z2,z3,z5,z444]),(0,[z56,z1,z2,z585,z3,z5]),(0,[z0,z1,z23,z3,z5,z709])],[(0,[z0,z69,z831,z3,z5,z11]),(0,[z0,z832,z1,z2,z3,z5]),(0,[z0,z339,z2,z3,z5,z318])],[(0,[z7,z0,z2,z3,z250,z5]),(0,[z833,z1,z2,z3,z5,z11]),(0,[z834,z0,z1,z2,z3,z5])],[(0,[z55,z0,z51,z3,z5,z11]),(0,[z7,z0,z397,z2,z3,z5]),(0,[z0,z2,z3,z835,z29,z11]),(0,[z103,z339,z2,z3,z5,z11]),(1,[z0,z1,z2,z3,z836])]],
   [[(0,[z19,z0,z2,z3,z5,z280]),(0,[z0,z556,z1,z484,z2,z5]),(0,[z1,z2,z3,z5,z124,z6]),(0,[z7,z0,z2,z3,z5,z131]),(0,[z0,z1,z67,z3,z5,z302])],[(0,[z0,z1,z837,z3,z5,z11]),(0,[z126,z0,z328,z1,z3,z11]),(0,[z56,z0,z411,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z838]),(0,[z0,z2,z3,z839,z5,z11])],[(0,[z0,z556,z222,z2,z3,z5]),(0,[z0,z1,z183,z3,z5,z11]),(0,[z7,z0,z489,z2,z3,z5])],[(0,[z56,z0,z1,z256,z2,z3]),(0,[z0,z1,z840,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z391]),(0,[z0,z1,z841,z3,z5,z11]),(0,[z0,z842,z2,z3,z5,z11])],[(0,[z240,z430,z1,z2,z3,z52]),(0,[z1,z2,z3,z5,z124,z11]),(0,[z0,z1,z2,z843,z5,z11])],[(0,[z0,z1,z2,z844,z3,z11]),(0,[z0,z382,z2,z3,z128,z5]),(0,[z605,z0,z1,z2,z80,z5])],[(0,[z0,z1,z23,z507,z3,z5]),(0,[z0,z1,z123,z3,z112,z11]),(0,[z0,z100,z1,z3,z91,z11]),(0,[z1,z2,z3,z116,z124,z24])],[(0,[z56,z0,z2,z3,z5,z516]),(0,[z0,z2,z845,z3,z5,z11]),(0,[z339,z2,z3,z5,z451,z11]),(0,[z0,z846,z2,z3,z5,z11])],[(0,[z0,z556,z576,z2,z3,z5]),(0,[z0,z1,z2,z57,z37,z3])],[(0,[z7,z0,z152,z847,z3,z5]),(0,[z0,z9,z2,z3,z5,z391]),(0,[z0,z1,z3,z5,z208,z11])],[(0,[z0,z848,z2,z3,z5,z11]),(0,[z0,z849,z2,z3,z5,z11])],[(0,[z0,z42,z305,z3,z5,z11]),(0,[z0,z411,z2,z3,z5,z11]),(0,[z0,z1,z850,z3,z5,z11]),(0,[z0,z1,z3,z116,z208,z24])],[(0,[z0,z45,z397,z2,z46,z11])],[],[(0,[z19,z0,z151,z3,z5,z11]),(0,[z56,z0,z50,z1,z3,z5]),(0,[z0,z133,z1,z3,z5,z150])],[(0,[z0,z1,z2,z3,z851,z11]),(0,[z7,z0,z2,z193,z3,z5]),(0,[z7,z518,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z852,z5])]],
   [[(0,[z0,z853,z2,z3,z5,z11]),(0,[z0,z1,z3,z5,z854,z11]),(0,[z0,z2,z3,z5,z855,z11])],[(0,[z393,z0,z2,z3,z86,z11]),(0,[z19,z0,z231,z3,z5,z11])],[(0,[z0,z69,z2,z3,z5,z582]),(0,[z7,z0,z51,z1,z3,z5]),(0,[z7,z0,z28,z2,z3,z29]),(0,[z856,z0,z1,z2,z3,z11]),(0,[z489,z2,z3,z5,z124,z11])],[(0,[z0,z222,z42,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z857]),(0,[z0,z1,z2,z3,z5,z313]),(0,[z174,z1,z2,z3,z5,z11]),(0,[z56,z0,z1,z821,z3,z5]),(0,[z0,z858,z2,z3,z5,z11])],[(0,[z0,z1,z3,z5,z709,z364]),(0,[z859,z0,z2,z3,z5,z11])],[(0,[z19,z0,z860,z2,z3,z5]),(0,[z0,z100,z1,z60,z3,z5]),(0,[z0,z1,z3,z5,z861,z11]),(0,[z0,z1,z2,z5,z17,z440])],[(0,[z55,z0,z2,z3,z116,z24]),(0,[z0,z862,z1,z3,z5,z11]),(0,[z0,z45,z1,z2,z589,z11]),(0,[z863,z103,z1,z2,z3,z5])],[(0,[z0,z1,z864,z3,z5,z11]),(0,[z55,z0,z574,z2,z3,z5]),(0,[z55,z95,z2,z3,z5,z11]),(0,[z0,z267,z1,z183,z3,z5]),(0,[z0,z1,z2,z3,z865,z5]),(0,[z0,z866,z2,z3,z5,z11]),(0,[z7,z0,z1,z405,z3,z5]),(0,[z867,z0,z2,z3,z5,z11])],[(0,[z0,z137,z2,z3,z5,z226]),(0,[z55,z0,z64,z22,z5,z11]),(0,[z7,z0,z74,z2,z3,z168]),(0,[z0,z868,z1,z3,z5,z11])],[(0,[z0,z2,z3,z869,z5,z11]),(0,[z0,z556,z1,z256,z2,z3]),(0,[z0,z1,z2,z3,z870,z5]),(0,[z0,z300,z2,z3,z5,z77]),(0,[z0,z39,z1,z2,z125,z5])],[(0,[z0,z2,z847,z3,z5,z11]),(0,[z0,z871,z2,z3,z5,z11])],[(0,[z0,z382,z872,z3,z5,z11]),(0,[z7,z0,z1,z873,z3,z5]),(0,[z0,z1,z3,z874,z5,z11])],[(0,[z875,z178,z2,z3,z5,z11]),(0,[z0,z1,z3,z5,z876,z11])],[(0,[z19,z0,z81,z3,z5,z11]),(0,[z0,z1,z2,z877,z5,z11]),(0,[z7,z0,z1,z2,z188,z5]),(0,[z207,z0,z1,z291,z3,z5]),(0,[z56,z0,z261,z2,z3,z5])],[(0,[z55,z0,z39,z2,z5,z17]),(0,[z0,z1,z2,z5,z878,z11]),(0,[z0,z66,z1,z366,z5,z11]),(0,[z0,z879,z2,z3,z5,z11])],[(0,[z55,z0,z2,z80,z5,z85]),(0,[z55,z2,z3,z5,z124,z11]),(0,[z0,z2,z880,z3,z5,z11]),(0,[z56,z1,z2,z3,z5,z586]),(0,[z0,z2,z3,z881,z5,z11]),(0,[z0,z1,z152,z3,z5,z24])]],
   [[(0,[z19,z0,z405,z3,z5,z11]),(0,[z882,z1,z2,z3,z5,z11])],[(0,[z19,z0,z152,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z763]),(0,[z883,z1,z2,z3,z5,z11]),(0,[z0,z234,z1,z3,z5,z59])],[(0,[z0,z884,z1,z3,z5,z11]),(0,[z0,z64,z1,z3,z21,z5])],[(0,[z0,z2,z885,z3,z5,z11]),(0,[z0,z88,z886,z3,z5,z11]),(0,[z887,z0,z2,z3,z5,z11]),(0,[z0,z1,z2,z110,z573,z11])],[(0,[z604,z19,z2,z3,z5,z11]),(0,[z165,z0,z1,z2,z3,z342])],[(0,[z0,z2,z3,z168,z835,z11]),(0,[z1,z2,z3,z5,z11,z888])],[(0,[z240,z7,z1,z2,z3,z52])],[(0,[z0,z889,z2,z3,z5,z11])],[(0,[z0,z1,z2,z890,z5,z11]),(0,[z0,z2,z3,z891,z5,z11]),(0,[z56,z0,z473,z2,z3,z5]),(0,[z7,z0,z1,z3,z5,z208]),(0,[z0,z60,z2,z3,z5,z32]),(0,[z0,z1,z2,z892,z5,z11]),(0,[z0,z137,z2,z3,z5,z763]),(0,[z1,z893,z2,z3,z5,z451])],[(0,[z0,z1,z2,z3,z5,z894]),(0,[z240,z1,z2,z3,z27,z11]),(0,[z18,z1,z2,z37,z58,z11]),(0,[z0,z1,z895,z3,z5,z11]),(1,[z0,z2,z3,z835,z11]),(0,[z0,z3,z5,z208,z282,z11])],[(0,[z0,z2,z3,z250,z5,z11]),(0,[z0,z1,z2,z3,z116,z24])],[(0,[z19,z0,z305,z3,z5,z11]),(0,[z0,z2,z3,z5,z896,z11]),(0,[z0,z1,z291,z3,z5,z59]),(0,[z297,z0,z355,z2,z3,z5]),(0,[z897,z1,z2,z3,z5,z11])],[(0,[z56,z657,z1,z2,z3,z5]),(0,[z103,z45,z1,z2,z46,z11])],[(0,[z0,z84,z170,z2,z3,z5])],[(0,[z0,z1,z2,z5,z898,z11]),(0,[z55,z0,z2,z3,z5,z213]),(0,[z0,z1,z2,z3,z5,z899]),(0,[z0,z1,z900,z3,z5,z11]),(0,[z0,z2,z3,z5,z901,z11]),(0,[z0,z1,z3,z5,z902,z11]),(0,[z0,z231,z903,z3,z5,z11])],[(0,[z430,z0,z66,z1,z2,z5]),(0,[z7,z2,z3,z5,z68,z131]),(0,[z0,z904,z2,z3,z5,z11]),(0,[z905,z1,z2,z3,z5,z11])]],
   [[(0,[z55,z0,z390,z2,z3,z5]),(0,[z55,z0,z2,z3,z5,z441]),(0,[z0,z1,z872,z3,z5,z11]),(0,[z0,z906,z1,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z907]),(0,[z602,z0,z137,z2,z3,z5]),(0,[z0,z1,z3,z5,z908,z11]),(0,[z0,z1,z909,z3,z5,z11])],[(0,[z174,z1,z2,z3,z5,z77])],[(0,[z383,z19,z2,z3,z5,z11]),(0,[z19,z0,z2,z3,z5,z210]),(0,[z910,z0,z2,z3,z5,z11]),(0,[z0,z1,z911,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z912]),(0,[z7,z103,z1,z2,z3,z5])],[(0,[z0,z1,z913,z2,z3,z5]),(0,[z7,z56,z1,z2,z3,z5]),(0,[z111,z0,z1,z2,z155,z5]),(0,[z914,z1,z2,z3,z5,z11]),(0,[z0,z74,z2,z3,z536,z11]),(0,[z0,z1,z2,z80,z5,z85])],[(0,[z7,z0,z1,z231,z3,z5])],[(0,[z915,z0,z2,z3,z5,z11]),(0,[z56,z0,z576,z2,z3,z5]),(0,[z56,z1,z2,z3,z5,z543]),(0,[z0,z2,z916,z3,z5,z11])],[(0,[z596,z19,z2,z3,z5,z11]),(0,[z0,z1,z2,z917,z5,z11]),(0,[z0,z74,z195,z3,z168,z11]),(0,[z537,z0,z64,z1,z5,z11])],[(0,[z0,z1,z918,z3,z5,z11])],[(0,[z56,z0,z1,z83,z3,z5]),(0,[z0,z261,z2,z3,z5,z11]),(0,[z0,z2,z3,z5,z919,z11]),(0,[z0,z45,z212,z2,z46,z11])],[(0,[z56,z0,z1,z305,z3,z5]),(0,[z0,z328,z249,z1,z2,z11]),(0,[z0,z920,z2,z3,z5,z11]),(0,[z126,z411,z87,z3,z5,z11]),(0,[z921,z1,z2,z3,z5,z11])],[(0,[z55,z0,z2,z57,z3,z5]),(0,[z551,z0,z1,z152,z3,z5]),(0,[z103,z45,z1,z2,z5,z11])],[(0,[z0,z211,z1,z2,z57,z3])],[(0,[z56,z19,z0,z83,z3,z5]),(0,[z0,z922,z2,z3,z5,z11]),(0,[z0,z923,z1,z3,z5,z11]),(0,[z0,z2,z3,z5,z924,z11]),(0,[z0,z925,z2,z3,z5,z11])],[(0,[z56,z19,z0,z305,z3,z5]),(0,[z55,z0,z2,z3,z5,z6]),(0,[z0,z160,z2,z37,z3,z11]),(0,[z0,z1,z2,z3,z5,z926]),(0,[z56,z2,z3,z5,z228,z156]),(0,[z0,z1,z2,z3,z5,z927]),(0,[z0,z324,z8,z3,z5,z11])],[(0,[z0,z489,z2,z217,z5,z11])],[(0,[z928,z0,z2,z3,z5,z11]),(0,[z0,z2,z421,z3,z168,z11]),(0,[z0,z1,z23,z3,z5,z419]),(0,[z45,z1,z2,z451,z46,z11]),(0,[z0,z39,z296,z2,z5,z17])]],
   [[(0,[z0,z382,z2,z3,z5,z11]),(0,[z0,z1,z2,z929,z5,z11]),(0,[z56,z0,z1,z183,z3,z5]),(0,[z0,z1,z3,z5,z709,z11])],[(0,[z55,z0,z2,z3,z5,z11]),(0,[z0,z305,z3,z10,z5,z11]),(0,[z55,z0,z3,z5,z134,z11]),(0,[z0,z576,z390,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z930]),(0,[z0,z1,z3,z5,z931,z11]),(0,[z7,z0,z1,z195,z3,z5]),(0,[z7,z1,z2,z3,z5,z118]),(0,[z0,z230,z2,z3,z5,z11]),(0,[z0,z1,z136,z3,z5,z302]),(0,[z657,z0,z100,z1,z3,z11]),(0,[z0,z932,z2,z3,z5,z11])],[(0,[z56,z19,z2,z3,z4,z5]),(0,[z55,z0,z2,z3,z5,z313]),(0,[z0,z249,z1,z390,z2,z5]),(0,[z0,z1,z2,z3,z5,z213])],[(0,[z55,z0,z2,z3,z5,z316]),(0,[z0,z1,z2,z3,z933,z11]),(0,[z240,z1,z2,z3,z5,z38]),(0,[z56,z1,z2,z3,z5,z124]),(0,[z0,z1,z2,z3,z5,z934]),(0,[z0,z84,z2,z54,z3,z5])],[(0,[z0,z1,z2,z3,z5,z441]),(0,[z0,z1,z935,z3,z5,z11]),(0,[z0,z1,z390,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z936]),(0,[z0,z1,z2,z3,z5,z937]),(0,[z0,z28,z2,z3,z29,z391])],[(0,[z55,z0,z23,z3,z5,z364]),(0,[z0,z1,z2,z938,z3,z5]),(0,[z0,z1,z939,z3,z5,z11])],[(0,[z0,z940,z1,z2,z3,z5]),(0,[z240,z1,z2,z3,z520,z11]),(0,[z0,z2,z3,z128,z5,z444]),(0,[z0,z1,z2,z3,z5,z941])],[(0,[z0,z2,z3,z5,z11,z942]),(0,[z0,z943,z2,z3,z5,z11]),(0,[z944,z1,z2,z3,z5,z11])],[(0,[z0,z945,z2,z3,z5,z11])],[(0,[z55,z0,z2,z3,z128,z5])],[(0,[z0,z100,z1,z476,z3,z11])],[(0,[z56,z19,z178,z2,z3,z5]),(0,[z0,z1,z2,z946,z3,z5]),(0,[z0,z328,z556,z1,z2,z3]),(0,[z0,z193,z183,z3,z5,z11]),(0,[z56,z0,z81,z1,z3,z5]),(0,[z56,z0,z1,z2,z5,z311]),(0,[z0,z2,z947,z3,z5,z11])],[(0,[z0,z64,z1,z60,z3,z5])],[(0,[z0,z948,z2,z3,z5,z11]),(0,[z0,z211,z1,z183,z3,z11]),(0,[z0,z267,z1,z2,z37,z3]),(0,[z0,z949,z2,z3,z5,z11]),(0,[z0,z137,z2,z3,z5,z391]),(0,[z0,z137,z2,z3,z5,z32]),(0,[z103,z1,z2,z110,z5,z11])],[(0,[z19,z690,z2,z3,z5,z11]),(0,[z0,z1,z2,z57,z3,z5]),(0,[z240,z542,z1,z2,z3,z11]),(0,[z0,z950,z2,z3,z5,z11])],[(0,[z127,z1,z951,z3,z5,z11]),(0,[z0,z1,z2,z3,z952,z11]),(0,[z7,z0,z1,z953,z3,z5]),(0,[z7,z0,z88,z8,z3,z5]),(0,[z0,z151,z3,z5,z282,z11])]],
   [[],[(0,[z7,z18,z1,z2,z58,z5]),(0,[z0,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z68,z6]),(0,[z56,z1,z670,z2,z3,z5]),(0,[z7,z0,z1,z954,z3,z5]),(0,[z0,z1,z2,z3,z5,z955]),(0,[z0,z489,z234,z2,z3,z5])],[(0,[z0,z305,z3,z5,z11,z226]),(0,[z19,z0,z956,z3,z5,z11]),(0,[z0,z576,z2,z3,z5,z11]),(0,[z240,z18,z45,z1,z2,z11])],[(0,[z55,z0,z60,z2,z3,z5]),(0,[z0,z1,z2,z957,z5,z11]),(0,[z0,z1,z3,z958,z5,z11])],[(0,[z0,z2,z412,z3,z5,z11]),(0,[z1,z2,z3,z5,z801,z11])],[(0,[z0,z83,z305,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z959]),(0,[z0,z1,z2,z104,z5,z85]),(0,[z0,z1,z3,z5,z134,z11]),(0,[z0,z1,z3,z5,z960,z11])],[(0,[z0,z2,z3,z5,z444,z6]),(0,[z56,z0,z1,z53,z3,z5])],[(0,[z0,z1,z2,z3,z5,z961]),(0,[z0,z1,z2,z3,z5,z316]),(0,[z0,z39,z1,z231,z3,z5])],[(0,[z19,z574,z178,z2,z3,z5]),(0,[z0,z962,z2,z3,z5,z11])],[(0,[z0,z963,z2,z3,z5,z11]),(0,[z0,z1,z2,z110,z680,z11]),(0,[z0,z60,z2,z3,z10,z5]),(0,[z964,z1,z2,z3,z5,z11]),(0,[z0,z1,z23,z3,z5,z364]),(0,[z0,z2,z3,z5,z965,z11])],[(0,[z19,z0,z2,z3,z5,z966]),(0,[z0,z2,z3,z5,z444,z11]),(0,[z56,z1,z2,z3,z5,z967]),(0,[z0,z968,z1,z2,z3,z5]),(0,[z0,z64,z230,z22,z5,z11]),(0,[z969,z0,z1,z2,z3,z5])],[(0,[z0,z970,z2,z3,z5,z11]),(0,[z55,z0,z2,z3,z971,z5]),(0,[z55,z438,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z972,z11]),(0,[z0,z50,z1,z37,z3,z11]),(0,[z56,z0,z382,z2,z3,z5]),(0,[z551,z0,z1,z2,z301,z5])],[(0,[z225,z0,z2,z3,z5,z226]),(0,[z19,z220,z2,z3,z5,z11]),(0,[z0,z973,z2,z3,z5,z11]),(0,[z7,z0,z1,z3,z5,z134]),(0,[z0,z974,z2,z3,z5,z11])],[(0,[z975,z0,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z128,z5]),(0,[z7,z0,z1,z123,z3,z112]),(0,[z0,z1,z976,z3,z5,z11])],[(0,[z240,z55,z56,z2,z3,z5]),(0,[z56,z0,z249,z1,z2,z5]),(0,[z0,z211,z50,z1,z3,z11]),(0,[z0,z3,z366,z445,z5,z11]),(0,[z0,z977,z2,z3,z5,z11]),(0,[z56,z1,z2,z3,z5,z672])],[(0,[z0,z1,z2,z3,z5,z978]),(0,[z0,z1,z2,z3,z979,z11]),(0,[z7,z0,z1,z808,z3,z5]),(0,[z980,z0,z1,z2,z3,z5]),(0,[z715,z103,z2,z3,z5,z11])]],
   [[(0,[z55,z0,z256,z2,z3,z11]),(0,[z0,z2,z3,z981,z5,z11]),(0,[z0,z39,z1,z152,z3,z5]),(0,[z0,z1,z3,z5,z982,z11])],[(0,[z0,z1,z716,z3,z5,z11]),(0,[z7,z0,z448,z2,z3,z5]),(0,[z932,z2,z3,z5,z124,z11])],[(0,[z19,z248,z178,z2,z3,z5]),(0,[z0,z983,z2,z3,z5,z11]),(0,[z0,z2,z193,z57,z3,z5]),(0,[z0,z2,z3,z984,z5,z11]),(0,[z7,z0,z2,z3,z5,z228]),(0,[z0,z1,z2,z217,z5,z264]),(0,[z174,z1,z2,z3,z5,z85])],[(0,[z56,z1,z95,z2,z3,z5]),(0,[z0,z1,z152,z53,z3,z5]),(0,[z7,z186,z1,z2,z3,z5]),(0,[z0,z234,z1,z2,z217,z5])],[(0,[z0,z160,z183,z3,z5,z11])],[(0,[z389,z0,z2,z142,z5,z11]),(0,[z55,z174,z2,z3,z5,z11]),(0,[z7,z0,z66,z1,z2,z5]),(0,[z7,z0,z1,z775,z3,z5]),(0,[z0,z985,z152,z3,z5,z11])],[(0,[z19,z0,z100,z3,z13,z11]),(0,[z55,z0,z133,z2,z3,z5]),(0,[z0,z249,z222,z2,z5,z11]),(0,[z0,z66,z51,z1,z5,z11]),(0,[z56,z0,z230,z2,z3,z5])],[(0,[z0,z222,z305,z3,z5,z11]),(0,[z0,z986,z2,z3,z5,z11]),(0,[z0,z1,z60,z2,z3,z5]),(0,[z0,z1,z123,z3,z112,z154])],[(0,[z987,z0,z2,z3,z5,z11])],[(0,[z19,z0,z2,z217,z5,z11]),(0,[z0,z2,z193,z3,z5,z11]),(0,[z0,z988,z1,z2,z3,z5]),(0,[z0,z328,z1,z23,z3,z11]),(0,[z0,z1,z2,z3,z5,z989]),(0,[z56,z0,z1,z136,z3,z5]),(0,[z0,z473,z2,z3,z5,z11]),(0,[z0,z990,z2,z3,z5,z11])],[(0,[z55,z309,z2,z70,z5,z11]),(0,[z0,z1,z60,z3,z112,z5]),(0,[z991,z0,z1,z2,z3,z5]),(0,[z0,z1,z3,z5,z208,z154]),(0,[z0,z1,z23,z2,z217,z5])],[(0,[z0,z2,z3,z992,z5,z11])],[(0,[z19,z0,z800,z2,z3,z5]),(0,[z55,z7,z0,z53,z3,z5]),(0,[z0,z556,z1,z53,z3,z5]),(0,[z0,z993,z2,z3,z5,z11]),(0,[z0,z1,z2,z778,z5,z11]),(0,[z56,z0,z2,z3,z881,z5]),(0,[z0,z1,z2,z874,z5,z11])],[(0,[z662,z0,z83,z3,z5,z11]),(0,[z55,z430,z0,z2,z3,z5]),(0,[z56,z0,z1,z3,z366,z5])],[(0,[z0,z1,z2,z3,z994,z11]),(0,[z0,z1,z2,z3,z995,z11]),(0,[z204,z0,z51,z1,z3,z11]),(0,[z996,z0,z1,z2,z3,z5])],[(0,[z19,z0,z484,z2,z5,z11]),(0,[z0,z1,z2,z3,z971,z5]),(0,[z223,z0,z63,z2,z3,z5]),(0,[z0,z33,z405,z3,z5,z11]),(0,[z0,z1,z997,z3,z5,z11])]],
   [[(0,[z19,z0,z67,z3,z5,z11]),(0,[z0,z66,z2,z445,z5,z11]),(0,[z0,z1,z998,z3,z5,z11]),(0,[z174,z1,z2,z3,z5,z17])],[(0,[z19,z0,z2,z3,z5,z999]),(0,[z0,z576,z256,z2,z3,z11]),(0,[z0,z249,z1,z256,z2,z11]),(0,[z56,z0,z1,z2,z135,z110]),(0,[z7,z0,z1,z3,z5,z150]),(0,[z0,z1,z2,z3,z5,z1000]),(0,[z0,z1,z2,z5,z1001,z11])],[(0,[z19,z0,z2,z3,z21,z5]),(0,[z19,z186,z2,z3,z5,z11]),(0,[z56,z0,z795,z2,z3,z5]),(0,[z0,z1,z2,z1002,z5,z11]),(0,[z438,z0,z84,z2,z3,z5])],[(0,[z0,z1,z1003,z3,z5,z11]),(0,[z0,z1004,z1,z2,z3,z5]),(0,[z1005,z1,z2,z3,z5,z11]),(0,[z0,z2,z3,z5,z1006,z11]),(0,[z0,z1,z1007,z2,z3,z5]),(0,[z0,z1,z2,z3,z1008,z5]),(0,[z0,z133,z2,z3,z5,z516])],[(0,[z1009,z0,z2,z3,z5,z11]),(0,[z0,z1,z256,z2,z3,z11]),(0,[z0,z501,z2,z3,z5,z11])],[(0,[z19,z0,z234,z3,z5,z59]),(0,[z55,z0,z2,z188,z5,z11]),(0,[z0,z1,z2,z3,z1010,z5])],[(0,[z55,z0,z2,z3,z5,z453]),(0,[z56,z0,z1,z2,z37,z3]),(0,[z165,z0,z1,z2,z3,z16]),(0,[z0,z1,z2,z3,z836,z24])],[(0,[z19,z0,z249,z2,z5,z11]),(0,[z56,z19,z2,z3,z5,z156]),(0,[z240,z1,z2,z188,z52,z11]),(0,[z165,z0,z1,z2,z3,z130]),(0,[z0,z1011,z2,z3,z5,z11]),(0,[z0,z1012,z2,z3,z5,z11])],[(0,[z0,z1,z2,z3,z5,z1013]),(0,[z0,z60,z2,z3,z168,z5]),(0,[z0,z1,z2,z3,z836,z116])],[(0,[z0,z1014,z2,z3,z5,z11]),(0,[z18,z1,z2,z346,z5,z11]),(0,[z0,z88,z60,z8,z3,z5]),(0,[z0,z1,z886,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z1015])],[(0,[z165,z19,z0,z2,z3,z16]),(0,[z0,z33,z305,z3,z5,z11]),(0,[z1016,z0,z1,z2,z3,z5]),(0,[z7,z530,z1,z2,z3,z5]),(0,[z0,z212,z1017,z3,z5,z11]),(0,[z0,z1,z2,z731,z46,z11])],[(0,[z0,z1,z1018,z3,z5,z11]),(0,[z0,z45,z1,z2,z5,z318])],[(0,[z0,z1019,z2,z3,z5,z11]),(0,[z1,z2,z3,z5,z952,z11]),(0,[z0,z1,z2,z3,z5,z1020]),(0,[z174,z1,z2,z5,z311,z11])],[(0,[z19,z0,z556,z2,z3,z5]),(0,[z340,z0,z1,z2,z295,z5]),(0,[z0,z2,z3,z5,z516,z11])],[],[(0,[z56,z0,z328,z1,z2,z3]),(0,[z0,z2,z3,z5,z1021,z11]),(0,[z0,z9,z886,z3,z5,z11]),(0,[z0,z1,z2,z3,z254,z24]),(0,[z0,z1022,z1,z2,z3,z5])]],
   [[(0,[z688,z56,z1,z2,z3,z5]),(0,[z7,z0,z1,z152,z3,z5]),(0,[z7,z0,z1,z151,z3,z5]),(0,[z0,z1023,z2,z3,z5,z11]),(0,[z0,z1024,z2,z3,z5,z11]),(0,[z0,z1,z23,z3,z402,z5]),(0,[z0,z212,z2,z3,z5,z264]),(0,[z1025,z1,z2,z3,z5,z11])],[(0,[z132,z19,z2,z3,z5,z11]),(0,[z0,z1026,z2,z3,z5,z11]),(0,[z126,z7,z1,z87,z3,z5]),(0,[z0,z1027,z2,z3,z5,z11]),(0,[z0,z39,z1,z2,z301,z5]),(0,[z0,z89,z2,z10,z5,z11]),(0,[z0,z1,z1028,z3,z5,z11])],[(0,[z0,z248,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1029]),(0,[z56,z0,z211,z1,z2,z3]),(0,[z66,z1,z2,z4,z5,z11]),(0,[z56,z0,z1030,z2,z3,z5]),(0,[z7,z0,z2,z3,z5,z282]),(0,[z0,z234,z1,z3,z5,z208])],[(0,[z55,z0,z1031,z3,z5,z11]),(0,[z126,z1,z87,z3,z5,z11]),(0,[z0,z1,z2,z1032,z5,z11]),(0,[z0,z2,z8,z3,z5,z391]),(0,[z0,z100,z1,z3,z465,z11])],[(0,[z7,z19,z0,z152,z3,z5]),(0,[z56,z1,z351,z2,z3,z5]),(0,[z0,z1033,z1,z2,z3,z5]),(0,[z0,z9,z330,z3,z5,z11]),(0,[z0,z234,z1,z337,z3,z5])],[(0,[z55,z0,z53,z3,z5,z11]),(0,[z0,z1,z366,z188,z5,z11]),(0,[z0,z1,z152,z3,z5,z130]),(0,[z0,z1,z3,z5,z150,z11])],[(0,[z0,z1030,z2,z3,z5,z11]),(0,[z240,z1,z2,z3,z52,z11]),(0,[z0,z1034,z2,z3,z5,z11]),(0,[z0,z1,z2,z1035,z3,z5]),(0,[z0,z1,z2,z3,z5,z1036]),(0,[z7,z0,z985,z2,z3,z5]),(0,[z0,z1037,z1,z2,z3,z5]),(0,[z1038,z0,z1,z2,z3,z5])],[(0,[z126,z56,z19,z2,z3,z5]),(0,[z0,z305,z3,z5,z11,z32]),(0,[z0,z1,z2,z3,z5,z1039]),(0,[z7,z144,z1,z2,z3,z5]),(0,[z0,z1,z3,z5,z1040,z11])],[(0,[z0,z249,z1,z42,z5,z11]),(0,[z0,z1041,z2,z3,z5,z11]),(0,[z0,z1,z3,z1042,z5,z11]),(0,[z56,z0,z2,z3,z1043,z5]),(0,[z1044,z1,z2,z3,z5,z11])],[(0,[z127,z19,z36,z3,z5,z11]),(0,[z19,z530,z2,z3,z5,z11]),(0,[z55,z0,z45,z2,z46,z11]),(0,[z0,z1,z2,z188,z5,z11]),(0,[z0,z1,z2,z5,z731,z11]),(0,[z0,z3,z5,z516,z150,z11]),(0,[z0,z2,z1045,z3,z5,z11])],[(0,[z0,z1,z2,z3,z5,z453]),(0,[z0,z1,z2,z3,z5,z1046]),(0,[z240,z66,z1,z2,z5,z11]),(0,[z0,z2,z3,z1047,z5,z11])],[(0,[z0,z411,z42,z3,z5,z11]),(0,[z0,z1048,z2,z3,z5,z11]),(0,[z0,z45,z1,z2,z260,z11]),(0,[z7,z673,z1,z2,z3,z5]),(0,[z0,z1049,z2,z3,z5,z11])],[(0,[z19,z0,z328,z2,z3,z11]),(0,[z19,z0,z2,z3,z5,z73]),(0,[z0,z1,z1050,z3,z5,z11]),(0,[z0,z1051,z2,z3,z5,z11])],[(0,[z0,z249,z1,z5,z59,z11]),(0,[z0,z1,z1052,z3,z5,z11]),(0,[z1053,z0,z1,z2,z3,z5]),(0,[z0,z1054,z1,z2,z3,z5])],[(0,[z56,z0,z9,z42,z3,z5]),(0,[z0,z1,z2,z110,z5,z318])],[(0,[z19,z0,z211,z2,z3,z11]),(0,[z0,z84,z305,z3,z5,z11]),(0,[z0,z51,z1,z3,z5,z38]),(0,[z0,z45,z1,z150,z46,z11]),(0,[z0,z1,z3,z5,z318,z150])]],
   [[(0,[z7,z127,z1,z36,z3,z5]),(0,[z0,z1,z3,z112,z960,z11]),(0,[z0,z1055,z2,z3,z5,z11]),(0,[z0,z1,z2,z80,z5,z1056])],[(0,[z1057,z0,z2,z3,z5,z11]),(0,[z225,z0,z2,z3,z5,z32]),(0,[z0,z1,z2,z3,z5,z1058]),(0,[z0,z2,z1059,z10,z5,z11]),(0,[z0,z39,z1,z2,z554,z5])],[(0,[z19,z0,z83,z3,z5,z11]),(0,[z19,z0,z1060,z3,z5,z11]),(0,[z0,z1,z2,z5,z1061,z11]),(0,[z7,z0,z296,z2,z3,z5]),(0,[z0,z1,z2,z1062,z5,z11])],[(0,[z0,z1,z2,z3,z1063,z11]),(0,[z0,z267,z1,z2,z3,z5]),(0,[z7,z0,z2,z3,z5,z516]),(0,[z0,z1,z2,z3,z5,z1064])],[(0,[z0,z2,z3,z5,z1065,z11]),(0,[z56,z179,z2,z3,z5,z156]),(0,[z0,z1,z2,z1066,z5,z11])],[(0,[z56,z19,z2,z70,z3,z5]),(0,[z19,z0,z2,z3,z5,z264]),(0,[z0,z1,z774,z3,z5,z11]),(0,[z0,z1,z2,z3,z1067,z11]),(0,[z18,z1,z183,z58,z5,z11]),(0,[z7,z0,z1,z777,z3,z5]),(0,[z0,z25,z2,z3,z5,z11]),(0,[z0,z2,z3,z5,z1068,z11]),(0,[z0,z1,z2,z5,z1056,z11])],[(0,[z19,z144,z2,z3,z5,z11]),(0,[z56,z0,z2,z412,z3,z5]),(0,[z0,z1,z2,z3,z5,z1069]),(0,[z0,z28,z2,z3,z29,z11]),(0,[z0,z1,z1070,z3,z5,z11])],[(0,[z0,z1,z1031,z3,z5,z11]),(0,[z0,z328,z1,z2,z3,z11]),(0,[z0,z100,z263,z3,z5,z11]),(0,[z0,z1071,z1,z2,z3,z5]),(0,[z2,z3,z5,z516,z451,z11])],[(0,[z0,z1,z2,z3,z5,z1072]),(0,[z0,z28,z405,z3,z5,z11]),(0,[z0,z28,z2,z3,z29,z316])],[(0,[z55,z0,z66,z2,z5,z11]),(0,[z0,z1,z53,z3,z5,z11]),(0,[z0,z1,z3,z1073,z5,z11]),(0,[z0,z1,z1074,z3,z5,z11]),(0,[z0,z1075,z2,z3,z5,z11]),(0,[z7,z0,z89,z2,z10,z5]),(0,[z0,z1,z3,z112,z561,z11])],[(0,[z19,z0,z267,z2,z3,z5]),(0,[z0,z211,z267,z1,z2,z3]),(0,[z0,z1,z3,z1076,z5,z11]),(0,[z0,z64,z501,z22,z5,z11]),(0,[z0,z1,z2,z3,z5,z1077])],[(0,[z0,z1,z2,z3,z5,z1078]),(0,[z0,z1,z1079,z2,z3,z5])],[(0,[z0,z1080,z2,z3,z5,z11]),(0,[z19,z2,z3,z242,z5,z11]),(0,[z0,z1081,z2,z3,z5,z11]),(0,[z127,z1,z390,z36,z3,z5]),(0,[z1082,z0,z2,z3,z5,z11]),(0,[z0,z1083,z2,z3,z5,z11])],[(0,[z691,z19,z2,z3,z5,z11]),(0,[z0,z2,z3,z445,z5,z38]),(0,[z56,z0,z1084,z2,z3,z5]),(0,[z0,z1085,z2,z3,z5,z11])],[(0,[z55,z19,z305,z3,z5,z11]),(0,[z18,z211,z1,z2,z5,z11]),(0,[z18,z1,z2,z260,z5,z11]),(0,[z7,z31,z1,z2,z3,z5]),(0,[z0,z1,z3,z960,z13,z11]),(0,[z0,z45,z1,z2,z731,z11]),(0,[z0,z1,z151,z3,z116,z24])],[(0,[z56,z0,z339,z2,z3,z5]),(0,[z7,z0,z179,z2,z3,z5]),(0,[z1086,z0,z1,z2,z3,z5]),(0,[z0,z2,z3,z5,z1087,z11])]],
   [[(0,[z0,z1,z3,z5,z1088,z11]),(0,[z0,z166,z2,z10,z5,z11]),(0,[z0,z1089,z2,z3,z5,z11])],[],[(0,[z19,z0,z3,z366,z5,z11]),(0,[z0,z1090,z2,z3,z5,z11]),(0,[z0,z1,z1091,z2,z3,z5])],[(0,[z0,z28,z305,z3,z5,z11]),(0,[z0,z411,z2,z3,z5,z210]),(0,[z0,z1,z67,z3,z5,z73])],[(0,[z0,z1,z800,z305,z3,z5]),(0,[z0,z556,z1,z23,z3,z5]),(0,[z0,z1,z2,z3,z5,z1092]),(0,[z56,z0,z2,z3,z445,z5])],[(0,[z0,z69,z2,z3,z5,z313]),(0,[z0,z1093,z2,z3,z5,z11]),(0,[z0,z1094,z1,z2,z3,z5])],[(0,[z19,z178,z2,z3,z5,z11]),(0,[z0,z1095,z2,z3,z5,z11]),(0,[z103,z1,z2,z3,z5,z11]),(0,[z240,z56,z1,z2,z135,z3]),(0,[z0,z51,z3,z445,z5,z11]),(0,[z56,z0,z501,z2,z3,z5]),(0,[z0,z1096,z1,z2,z3,z5]),(0,[z0,z1097,z1,z2,z3,z11]),(0,[z132,z0,z2,z3,z5,z32]),(0,[z1098,z0,z1,z3,z5,z11])],[(0,[z0,z1099,z1,z2,z3,z11]),(0,[z0,z1084,z2,z3,z5,z11]),(0,[z1100,z0,z1,z2,z3,z5])],[(0,[z7,z56,z19,z2,z3,z5]),(0,[z55,z0,z3,z1101,z5,z11]),(0,[z0,z100,z1,z3,z553,z11]),(0,[z0,z1,z484,z256,z2,z11]),(0,[z0,z1102,z2,z3,z5,z11])],[(0,[z19,z0,z2,z1103,z5,z11]),(0,[z0,z448,z3,z366,z5,z11]),(0,[z7,z0,z1,z840,z3,z5]),(0,[z0,z1,z2,z1104,z3,z5])],[(0,[z55,z0,z2,z5,z311,z11]),(0,[z0,z1,z953,z3,z5,z11]),(0,[z0,z1,z2,z3,z1105,z5]),(0,[z0,z1,z231,z80,z5,z85])],[(0,[z0,z222,z484,z2,z5,z11]),(0,[z0,z2,z3,z1106,z5,z11])],[(0,[z19,z0,z1107,z3,z5,z11]),(0,[z153,z1,z36,z3,z5,z11]),(0,[z0,z1108,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z1109])],[(0,[z297,z0,z2,z3,z5,z77]),(0,[z223,z0,z2,z3,z5,z294]),(0,[z240,z55,z2,z3,z52,z11]),(0,[z541,z0,z1,z2,z3,z130]),(0,[z0,z1110,z1,z2,z3,z5]),(0,[z0,z1,z3,z5,z1111,z11])],[(0,[z0,z1112,z1,z2,z3,z5]),(0,[z127,z149,z1,z3,z5,z11]),(0,[z240,z56,z1,z123,z2,z3]),(0,[z0,z1,z3,z5,z1113,z6]),(0,[z0,z44,z2,z3,z5,z11]),(0,[z1114,z0,z2,z3,z5,z11])],[(0,[z0,z249,z576,z2,z5,z11]),(0,[z56,z1,z2,z3,z5,z801])]],
   [[(0,[z0,z160,z2,z57,z3,z5]),(0,[z0,z2,z3,z5,z1115,z11]),(0,[z1116,z1,z2,z3,z5,z11]),(0,[z1117,z0,z1,z2,z3,z5]),(0,[z0,z64,z1,z22,z5,z11]),(0,[z0,z1118,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z16,z836])],[],[(0,[z0,z1,z3,z5,z1113,z11]),(0,[z0,z44,z23,z3,z5,z364]),(0,[z0,z2,z5,z311,z282,z11])],[(0,[z0,z305,z3,z168,z5,z11]),(0,[z0,z1,z2,z3,z5,z1119]),(0,[z1,z2,z3,z5,z1120,z11]),(0,[z0,z1121,z2,z3,z5,z11])],[(0,[z55,z0,z2,z3,z219,z5]),(0,[z55,z0,z3,z5,z150,z11]),(0,[z0,z411,z2,z3,z5,z280]),(0,[z0,z703,z2,z3,z5,z77])],[(0,[z55,z2,z3,z5,z543,z11]),(0,[z0,z66,z448,z2,z5,z11]),(0,[z1122,z0,z2,z3,z5,z11]),(0,[z1057,z174,z2,z3,z5,z11])],[(0,[z240,z56,z1,z2,z3,z99]),(0,[z0,z1,z2,z3,z5,z154]),(0,[z0,z1,z2,z1123,z5,z11]),(0,[z0,z2,z217,z5,z282,z11])],[(0,[z240,z1,z2,z3,z952,z11]),(0,[z0,z1,z1124,z3,z5,z11])],[(0,[z1125,z0,z2,z3,z5,z11]),(0,[z7,z0,z64,z1,z22,z5]),(0,[z0,z1,z2,z3,z5,z1126]),(0,[z0,z2,z54,z80,z3,z5])],[(0,[z7,z0,z1,z484,z2,z5]),(0,[z0,z341,z1,z152,z3,z5]),(0,[z0,z2,z3,z5,z1127,z11])],[(0,[z0,z1,z2,z3,z5,z1128]),(0,[z0,z100,z501,z3,z5,z11]),(0,[z0,z1129,z2,z3,z5,z11])],[(0,[z0,z574,z1,z2,z3,z5]),(0,[z7,z0,z222,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1130]),(0,[z56,z0,z45,z1,z2,z46]),(0,[z1,z1131,z2,z3,z5,z11])],[(0,[z56,z0,z1,z2,z3,z5]),(0,[z0,z42,z202,z3,z5,z11]),(0,[z0,z1,z3,z1101,z5,z11]),(0,[z126,z87,z412,z3,z5,z11]),(0,[z126,z1,z502,z3,z5,z11]),(0,[z1,z2,z3,z5,z801,z156]),(0,[z0,z1,z2,z3,z116,z589]),(0,[z0,z1,z2,z5,z17,z1056])],[(0,[z0,z1,z2,z3,z5,z728]),(0,[z0,z1,z798,z3,z5,z11]),(0,[z0,z1132,z1,z3,z5,z11])],[(0,[z297,z0,z2,z3,z5,z352]),(0,[z0,z1,z2,z1133,z5,z11]),(0,[z240,z1,z2,z3,z5,z313]),(0,[z0,z397,z2,z3,z5,z264]),(0,[z0,z1,z2,z5,z311,z11])],[(0,[z0,z263,z3,z112,z5,z11])]],
   [[(0,[z56,z19,z0,z2,z3,z5]),(0,[z19,z0,z727,z3,z5,z11]),(0,[z55,z0,z2,z3,z5,z1134]),(0,[z201,z0,z341,z2,z3,z5]),(0,[z0,z1,z2,z116,z311,z24])],[(0,[z204,z0,z66,z1,z2,z11]),(0,[z56,z0,z25,z2,z3,z5]),(0,[z7,z0,z100,z1,z3,z13]),(0,[z0,z230,z42,z3,z5,z11]),(0,[z0,z317,z2,z10,z5,z11])],[(0,[z0,z267,z160,z2,z3,z5]),(0,[z240,z1,z2,z3,z38,z52]),(0,[z0,z1,z152,z3,z5,z59]),(0,[z1135,z1,z2,z3,z5,z11]),(0,[z0,z2,z1136,z3,z5,z11])],[(0,[z19,z0,z195,z3,z5,z11]),(0,[z0,z1,z2,z3,z1137,z11]),(0,[z0,z1138,z1,z2,z3,z5]),(0,[z240,z611,z1,z2,z3,z11]),(0,[z430,z0,z1,z3,z366,z5]),(0,[z0,z1139,z1,z2,z3,z5]),(0,[z7,z0,z2,z263,z3,z5]),(0,[z0,z1,z2,z1140,z5,z11]),(0,[z0,z23,z54,z3,z5,z364])],[(0,[z55,z704,z2,z3,z5,z11]),(0,[z7,z30,z1,z2,z3,z5]),(0,[z0,z1,z1141,z3,z5,z11]),(1,[z0,z1,z3,z960,z11]),(0,[z0,z1,z231,z3,z16,z5])],[(0,[z19,z0,z2,z3,z5,z582]),(0,[z0,z1,z3,z5,z1142,z11]),(0,[z0,z1,z2,z3,z5,z1143]),(0,[z0,z1,z2,z80,z5,z146])],[(0,[z55,z2,z426,z3,z5,z11]),(0,[z1083,z2,z3,z5,z451,z11])],[(0,[z0,z1144,z2,z3,z5,z11]),(0,[z0,z1145,z1,z3,z5,z11])],[(0,[z19,z0,z2,z135,z110,z11]),(0,[z0,z1,z2,z3,z219,z5]),(0,[z103,z45,z1,z2,z3,z11]),(0,[z0,z1,z2,z1146,z3,z5])],[(0,[z0,z1,z2,z3,z1147,z5]),(0,[z0,z211,z1,z2,z3,z11])],[(0,[z0,z1148,z2,z3,z5,z11]),(0,[z55,z0,z50,z3,z5,z11]),(0,[z0,z1,z725,z3,z5,z11]),(0,[z0,z74,z2,z3,z168,z11]),(0,[z174,z1,z151,z3,z5,z11])],[(0,[z0,z1,z2,z1149,z5,z11]),(1,[z1,z951,z3,z5,z11]),(0,[z0,z556,z1,z3,z5,z59]),(0,[z0,z1150,z1,z3,z5,z11])],[(0,[z55,z7,z19,z2,z3,z5]),(0,[z127,z1,z256,z36,z3,z11]),(0,[z56,z1,z2,z3,z5,z451]),(0,[z0,z1,z23,z3,z5,z208])],[(0,[z0,z2,z3,z5,z232,z32])],[(0,[z0,z1151,z1,z2,z3,z5]),(0,[z103,z2,z3,z5,z516,z11])],[(0,[z0,z1,z421,z3,z112,z11])]],
   [[(0,[z0,z2,z142,z10,z5,z11]),(0,[z7,z0,z411,z2,z3,z5]),(0,[z0,z1152,z1,z2,z3,z5]),(0,[z56,z0,z44,z2,z3,z5]),(0,[z0,z1153,z2,z3,z5,z11])],[(0,[z0,z1,z3,z5,z1154,z11]),(0,[z449,z0,z1,z2,z3,z99])],[(0,[z55,z7,z0,z2,z3,z5]),(0,[z0,z1155,z1,z2,z3,z5]),(0,[z55,z0,z560,z2,z3,z5]),(0,[z0,z556,z1,z2,z3,z5]),(0,[z7,z0,z1,z256,z2,z3]),(0,[z0,z1,z1156,z2,z3,z5]),(0,[z0,z1,z2,z217,z5,z32])],[(0,[z0,z88,z305,z3,z5,z11]),(0,[z55,z0,z2,z3,z5,z318]),(0,[z55,z0,z2,z3,z5,z302]),(0,[z127,z222,z36,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z1157]),(0,[z0,z64,z1,z169,z5,z11]),(0,[z0,z607,z2,z3,z5,z77]),(0,[z1158,z0,z2,z3,z5,z11])],[(0,[z0,z1,z2,z3,z5,z1134]),(0,[z0,z2,z54,z3,z16,z5])],[(0,[z30,z19,z2,z3,z5,z11]),(0,[z7,z0,z1,z2,z820,z5]),(0,[z0,z28,z2,z3,z835,z11]),(0,[z0,z1,z1159,z3,z5,z11])],[(0,[z56,z438,z1,z2,z3,z5]),(0,[z0,z45,z1,z2,z46,z264]),(0,[z103,z1,z3,z5,z150,z11])],[(0,[z0,z1,z3,z5,z1160,z11])],[(0,[z1161,z0,z1,z2,z3,z5]),(0,[z1162,z0,z1,z2,z3,z5])],[(0,[z55,z0,z2,z3,z5,z210]),(0,[z0,z1163,z1,z2,z3,z5]),(0,[z56,z693,z1,z2,z3,z5]),(0,[z0,z1,z2,z1059,z5,z11])],[(0,[z0,z1164,z2,z3,z5,z11])],[(0,[z0,z2,z3,z5,z1165,z11]),(0,[z1,z2,z3,z952,z52,z11]),(0,[z0,z9,z42,z3,z5,z11]),(0,[z0,z2,z3,z5,z77,z302])],[(0,[z19,z0,z775,z3,z5,z11]),(0,[z55,z512,z2,z3,z5,z11]),(0,[z126,z1,z951,z3,z5,z11]),(0,[z56,z345,z1,z2,z3,z5]),(0,[z0,z2,z54,z3,z5,z11]),(0,[z1166,z0,z1,z2,z3,z5])],[(0,[z322,z19,z2,z3,z5,z11]),(0,[z19,z0,z2,z37,z3,z11]),(0,[z19,z0,z2,z3,z5,z38]),(0,[z1167,z0,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z1168]),(0,[z7,z0,z50,z1,z3,z5]),(0,[z7,z604,z1,z2,z3,z5]),(0,[z174,z2,z3,z5,z282,z11])],[(0,[z0,z249,z556,z1,z2,z5]),(0,[z18,z1,z2,z1133,z5,z11]),(0,[z240,z1,z2,z597,z3,z11]),(0,[z7,z0,z1034,z2,z3,z5]),(0,[z1,z3,z5,z150,z451,z11])],[(0,[z537,z19,z2,z3,z5,z11]),(0,[z18,z1,z2,z57,z58,z5]),(0,[z56,z0,z1,z67,z3,z5]),(0,[z56,z1,z2,z3,z26,z5]),(0,[z0,z1,z101,z3,z21,z5]),(0,[z0,z1,z2,z3,z1169,z5]),(0,[z0,z1,z2,z80,z5,z264])]],
   [[(0,[z56,z174,z1,z2,z3,z5]),(0,[z1170,z0,z2,z3,z5,z11]),(0,[z0,z489,z3,z5,z208,z11])],[(0,[z557,z19,z2,z3,z5,z11])],[(0,[z0,z1171,z1,z2,z3,z5]),(0,[z0,z1172,z1,z2,z3,z11]),(0,[z127,z542,z1,z3,z5,z11]),(0,[z0,z1173,z1,z2,z3,z5]),(0,[z174,z1,z2,z217,z5,z11])],[(0,[z0,z1,z3,z366,z5,z38]),(0,[z7,z0,z962,z2,z3,z5])],[(0,[z0,z448,z2,z3,z5,z38]),(0,[z0,z1,z136,z3,z5,z73]),(0,[z0,z137,z2,z54,z3,z5]),(0,[z0,z1,z1174,z2,z3,z5]),(0,[z0,z81,z339,z3,z5,z11]),(0,[z0,z1,z2,z5,z1056,z85])],[(0,[z657,z19,z2,z3,z5,z11]),(0,[z55,z191,z2,z3,z5,z11]),(0,[z55,z0,z2,z3,z5,z154]),(0,[z0,z2,z3,z227,z29,z11]),(0,[z7,z56,z1,z152,z3,z5]),(0,[z0,z1,z2,z3,z5,z1175]),(0,[z0,z100,z1,z3,z669,z11])],[(0,[z19,z0,z794,z3,z5,z11]),(0,[z0,z84,z1,z152,z3,z5]),(0,[z0,z1176,z2,z3,z5,z11])],[(0,[z0,z69,z2,z3,z5,z11]),(0,[z211,z1,z2,z70,z3,z11]),(0,[z1177,z0,z1,z2,z3,z5]),(0,[z0,z570,z8,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z302]),(0,[z0,z1,z789,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z318])],[(0,[z18,z1,z2,z58,z5,z11])],[(0,[z0,z860,z1,z305,z3,z5]),(0,[z0,z1,z2,z3,z5,z1178]),(0,[z1179,z0,z1,z2,z3,z5])],[(0,[z55,z0,z2,z3,z5,z280]),(0,[z0,z1,z2,z3,z5,z1180]),(0,[z0,z1,z2,z3,z5,z1181]),(0,[z0,z107,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z138,z24]),(0,[z174,z1,z2,z3,z116,z5])],[(0,[z0,z1,z2,z3,z5,z1182]),(0,[z191,z1,z87,z3,z5,z11]),(0,[z56,z0,z160,z2,z3,z5]),(0,[z0,z1183,z1,z2,z5,z11]),(0,[z0,z1,z3,z5,z1184,z11]),(0,[z0,z1,z231,z80,z3,z5])],[(0,[z55,z0,z954,z3,z5,z11]),(0,[z7,z0,z261,z2,z3,z5]),(0,[z0,z234,z296,z2,z3,z5])],[(0,[z0,z1,z2,z3,z5,z1185]),(0,[z0,z1,z2,z3,z5,z210]),(0,[z0,z1186,z1,z2,z5,z11]),(0,[z0,z1,z2,z3,z5,z1187]),(0,[z0,z9,z2,z3,z5,z302]),(0,[z0,z1188,z1,z2,z3,z5]),(0,[z0,z1189,z2,z3,z5,z11])],[(0,[z240,z56,z1,z2,z3,z52])],[(0,[z127,z328,z1,z36,z3,z11]),(0,[z0,z1,z2,z3,z5,z1190]),(0,[z103,z56,z1,z2,z3,z5]),(1,[z0,z2,z3,z5,z763]),(0,[z0,z1,z3,z5,z1191,z11])]],
   [[(0,[z19,z0,z808,z3,z5,z11]),(0,[z19,z0,z107,z2,z3,z5]),(0,[z19,z2,z3,z5,z451,z11])],[(0,[z0,z1,z2,z5,z1192,z11]),(0,[z0,z1193,z1,z3,z5,z11]),(0,[z0,z1,z2,z3,z1194,z5]),(0,[z0,z1,z1195,z3,z5,z11])],[(0,[z7,z0,z230,z2,z3,z5]),(0,[z0,z1,z1196,z3,z5,z11]),(0,[z0,z1197,z2,z3,z5,z11])],[(0,[z0,z1,z2,z3,z1198,z11]),(0,[z309,z0,z50,z1,z5,z11]),(0,[z0,z1,z152,z3,z5,z364]),(0,[z0,z1,z1199,z3,z5,z11]),(0,[z0,z1200,z2,z3,z5,z11])],[(0,[z19,z0,z136,z3,z5,z11]),(0,[z0,z1201,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z1202,z5]),(0,[z0,z1,z2,z1203,z3,z5]),(0,[z0,z1,z2,z110,z731,z11]),(0,[z165,z174,z1,z2,z3,z5])],[(0,[z19,z534,z2,z3,z5,z11])],[(0,[z0,z1204,z2,z3,z5,z11]),(0,[z0,z1,z1205,z2,z3,z5])],[(0,[z56,z2,z3,z4,z5,z444]),(0,[z56,z0,z1,z2,z217,z5]),(0,[z7,z0,z473,z2,z3,z5]),(0,[z1206,z0,z2,z3,z5,z11])],[(0,[z0,z1,z2,z3,z5,z828]),(0,[z55,z0,z151,z3,z5,z11]),(0,[z0,z211,z160,z2,z3,z11]),(0,[z422,z56,z1,z2,z3,z5]),(0,[z0,z88,z560,z8,z3,z5]),(0,[z0,z1,z2,z3,z1207,z11]),(0,[z0,z1,z1208,z3,z5,z11])],[(0,[z0,z2,z3,z5,z1209,z11]),(0,[z7,z261,z2,z3,z5,z68]),(0,[z1,z2,z3,z5,z1210,z11]),(0,[z1211,z0,z1,z2,z5,z11]),(0,[z0,z212,z750,z3,z5,z11]),(0,[z0,z1212,z2,z3,z5,z11]),(0,[z0,z1,z2,z217,z116,z24])],[(0,[z0,z160,z2,z3,z5,z11]),(0,[z56,z270,z1,z2,z3,z5]),(0,[z7,z602,z1,z2,z3,z5])],[(0,[z0,z1,z2,z1213,z3,z5]),(0,[z55,z0,z231,z3,z5,z11])],[(0,[z18,z2,z193,z58,z5,z11])],[(0,[z19,z0,z2,z786,z5,z11]),(0,[z55,z0,z2,z3,z5,z1214]),(0,[z0,z2,z412,z3,z5,z280])],[(0,[z0,z1,z2,z3,z5,z280]),(0,[z240,z56,z45,z1,z2,z3]),(0,[z1,z2,z3,z4,z517,z11]),(0,[z0,z1,z2,z1215,z3,z5]),(0,[z0,z2,z3,z5,z11,z1216]),(0,[z1217,z0,z2,z3,z5,z11]),(0,[z0,z2,z3,z5,z11,z1218])],[(0,[z0,z328,z1,z8,z3,z11]),(0,[z56,z0,z1,z2,z1002,z5]),(0,[z0,z1,z2,z3,z5,z1219]),(0,[z0,z1220,z1,z2,z3,z5]),(0,[z0,z1221,z2,z3,z5,z11])]],
   [[(0,[z0,z1,z954,z3,z5,z11]),(0,[z0,z1222,z2,z3,z5,z11])],[(0,[z699,z0,z2,z119,z5,z11]),(0,[z18,z149,z1,z2,z5,z11]),(0,[z0,z1223,z2,z3,z5,z11]),(0,[z0,z81,z1,z3,z5,z11]),(0,[z81,z1,z3,z5,z451,z11]),(0,[z0,z1,z2,z3,z5,z1056])],[(0,[z0,z1224,z2,z3,z5,z11]),(0,[z56,z0,z69,z2,z3,z5]),(0,[z0,z1225,z1,z2,z3,z5]),(0,[z0,z60,z2,z54,z3,z5])],[(0,[z19,z0,z837,z3,z5,z11])],[(0,[z19,z0,z183,z3,z5,z11]),(0,[z7,z0,z576,z2,z3,z5]),(0,[z697,z56,z1,z2,z3,z5]),(0,[z0,z1226,z1,z2,z3,z5]),(0,[z1227,z1,z2,z3,z5,z11]),(0,[z2,z3,z5,z451,z1127,z11])],[(0,[z55,z19,z83,z3,z5,z11]),(0,[z19,z0,z729,z3,z5,z11]),(0,[z0,z1228,z2,z3,z5,z11])],[],[(0,[z174,z19,z2,z3,z5,z11]),(0,[z7,z0,z1,z83,z3,z5]),(0,[z0,z1,z3,z5,z1229,z11]),(0,[z55,z0,z81,z3,z5,z11]),(0,[z0,z64,z1,z500,z5,z11])],[(0,[z19,z0,z123,z3,z112,z11]),(0,[z7,z0,z1,z305,z3,z5]),(0,[z19,z689,z2,z3,z5,z11]),(0,[z1230,z0,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z1231,z5]),(0,[z7,z1,z2,z3,z5,z645]),(0,[z0,z1,z2,z3,z5,z1232])],[(0,[z55,z18,z2,z58,z5,z11]),(0,[z56,z1,z2,z3,z5,z552]),(0,[z0,z737,z2,z3,z5,z11])],[(0,[z55,z7,z2,z3,z5,z68]),(0,[z55,z0,z405,z3,z5,z11]),(0,[z0,z1,z2,z3,z1233,z11]),(0,[z0,z416,z42,z3,z5,z11]),(0,[z0,z1234,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z731,z11]),(0,[z0,z1235,z2,z3,z5,z11])],[(0,[z7,z19,z0,z83,z3,z5]),(0,[z19,z0,z3,z5,z208,z11]),(0,[z55,z0,z152,z3,z5,z11]),(0,[z0,z133,z339,z2,z3,z5])],[(0,[z7,z19,z0,z305,z3,z5]),(0,[z0,z1,z2,z3,z5,z1236]),(0,[z0,z1,z151,z3,z5,z11])],[(0,[z0,z1,z2,z3,z1237,z5]),(0,[z0,z1,z2,z5,z1238,z11]),(0,[z1,z2,z3,z5,z451,z796])],[(0,[z0,z2,z1239,z3,z5,z11]),(0,[z56,z0,z2,z54,z3,z5]),(0,[z1,z3,z5,z208,z124,z11])],[(0,[z0,z2,z3,z5,z228,z11]),(0,[z7,z0,z1,z183,z3,z5]),(0,[z0,z1,z231,z3,z5,z11]),(0,[z0,z1,z2,z5,z1240,z11]),(0,[z0,z2,z3,z5,z516,z318])]],
   [[(0,[z55,z0,z2,z217,z5,z11])],[(0,[z0,z1241,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z1214]),(0,[z0,z50,z1,z57,z3,z5]),(0,[z0,z2,z3,z5,z11,z763])],[(0,[z19,z0,z248,z2,z3,z5]),(0,[z0,z2,z3,z5,z1242,z11]),(0,[z7,z1,z2,z3,z5,z124]),(0,[z0,z1,z2,z3,z5,z1243]),(0,[z0,z279,z1,z23,z3,z5])],[(0,[z0,z296,z2,z3,z5,z32]),(0,[z0,z1244,z2,z3,z5,z11])],[(0,[z503,z0,z305,z3,z5,z11]),(0,[z0,z1245,z1,z2,z3,z11]),(0,[z0,z1,z873,z3,z5,z11]),(0,[z133,z1,z2,z3,z5,z451])],[(0,[z55,z0,z305,z3,z5,z11]),(0,[z19,z0,z51,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z966]),(0,[z55,z7,z56,z2,z3,z5]),(0,[z0,z382,z1246,z3,z5,z11])],[(0,[z0,z2,z1247,z3,z5,z11]),(0,[z7,z1,z2,z3,z5,z68]),(0,[z0,z2,z34,z5,z205,z11])],[(0,[z0,z2,z3,z445,z5,z11]),(0,[z56,z1,z2,z3,z5,z6]),(0,[z0,z1,z152,z3,z16,z5]),(0,[z0,z230,z67,z3,z5,z11])],[(0,[z0,z1,z3,z1248,z5,z11]),(0,[z0,z50,z1,z3,z5,z11]),(0,[z0,z1,z1249,z3,z5,z11]),(0,[z240,z66,z1,z2,z3,z11]),(0,[z75,z0,z1,z152,z3,z5]),(0,[z0,z1,z2,z3,z1250,z5]),(0,[z0,z2,z3,z5,z11,z1251])],[(0,[z19,z0,z864,z3,z5,z11]),(0,[z475,z0,z45,z1,z2,z11]),(0,[z56,z0,z212,z2,z3,z5]),(0,[z0,z1,z2,z3,z1252,z5]),(0,[z0,z1,z3,z5,z59,z154]),(0,[z0,z2,z1253,z3,z5,z11])],[(0,[z0,z2,z3,z1254,z5,z11]),(0,[z7,z19,z178,z2,z3,z5]),(0,[z7,z0,z81,z1,z3,z5]),(0,[z7,z0,z1,z2,z5,z311])],[(0,[z126,z1,z87,z3,z5,z210]),(0,[z0,z1,z2,z3,z5,z1255]),(1,[z18,z211,z1,z2,z11]),(0,[z18,z0,z50,z1,z5,z11])],[(0,[z55,z56,z2,z3,z4,z5]),(0,[z0,z1256,z1,z2,z3,z11]),(0,[z0,z1,z79,z187,z5,z11]),(0,[z0,z448,z51,z3,z5,z11]),(0,[z1257,z1,z2,z3,z5,z11])],[(0,[z0,z2,z3,z5,z1258,z11]),(0,[z0,z1,z152,z104,z3,z5]),(0,[z0,z489,z2,z3,z5,z391]),(0,[z0,z489,z2,z3,z5,z32]),(0,[z0,z2,z3,z5,z1259,z11])],[(0,[z0,z1260,z2,z3,z5,z11]),(0,[z0,z1,z3,z5,z59,z280]),(0,[z0,z1,z405,z3,z5,z11]),(0,[z0,z1261,z2,z3,z5,z11]),(0,[z0,z64,z1,z874,z5,z11]),(0,[z1262,z0,z1,z2,z3,z5])],[(0,[z0,z1,z152,z3,z5,z11]),(0,[z7,z0,z1,z1263,z3,z5]),(0,[z0,z2,z3,z5,z282,z11]),(0,[z0,z1,z2,z3,z1264,z5])]],
   [[(0,[z0,z1265,z2,z3,z5,z11])],[(0,[z0,z2,z3,z116,z282,z24])],[(0,[z0,z1,z2,z5,z1266,z11]),(0,[z519,z0,z64,z1,z5,z11]),(0,[z0,z66,z1,z2,z5,z38]),(0,[z56,z0,z1,z1060,z3,z5]),(0,[z0,z2,z3,z5,z835,z11]),(0,[z0,z1,z123,z3,z219,z112])],[(0,[z2,z3,z5,z124,z11,z1218])],[(0,[z18,z267,z1,z2,z58,z5]),(0,[z0,z50,z267,z1,z3,z5]),(0,[z240,z56,z100,z1,z2,z3]),(0,[z0,z1,z23,z3,z5,z350]),(0,[z0,z1,z2,z217,z5,z11])],[(0,[z0,z83,z8,z3,z5,z11]),(0,[z0,z1267,z1,z3,z5,z11]),(0,[z7,z0,z1,z53,z3,z5]),(0,[z0,z1268,z2,z3,z5,z11])],[(0,[z55,z153,z2,z3,z5,z11])],[(0,[z55,z2,z3,z5,z11,z645]),(0,[z0,z576,z484,z2,z5,z11]),(0,[z30,z0,z2,z3,z5,z77]),(0,[z0,z1,z2,z3,z960,z11])],[(0,[z0,z2,z3,z5,z1269,z11]),(0,[z0,z1,z2,z3,z5,z1270]),(0,[z0,z1,z2,z3,z5,z1271]),(0,[z0,z133,z1,z2,z3,z5])],[(0,[z7,z19,z0,z53,z3,z5]),(0,[z0,z1,z305,z3,z5,z11]),(0,[z0,z1,z3,z112,z273,z11]),(0,[z760,z0,z1,z2,z3,z5]),(0,[z0,z1,z23,z3,z5,z154])],[(0,[z56,z19,z2,z36,z3,z5]),(0,[z127,z556,z1,z36,z3,z5]),(0,[z7,z0,z382,z2,z3,z5]),(0,[z56,z0,z1272,z1,z3,z5]),(0,[z0,z1273,z1,z2,z3,z5])],[(0,[z55,z103,z2,z3,z5,z11]),(0,[z0,z1,z3,z5,z908,z264])],[(0,[z19,z0,z2,z3,z116,z24]),(0,[z0,z1,z2,z3,z5,z999]),(0,[z126,z1,z87,z3,z5,z280]),(0,[z18,z211,z1,z2,z3,z11]),(0,[z1230,z174,z2,z3,z5,z11])],[(0,[z19,z0,z574,z2,z3,z5]),(0,[z7,z0,z249,z1,z2,z5]),(0,[z56,z0,z2,z3,z5,z444]),(0,[z0,z1,z1274,z3,z5,z11]),(0,[z0,z1,z123,z3,z960,z11]),(0,[z174,z489,z2,z3,z5,z11])],[(0,[z19,z0,z64,z22,z5,z11]),(0,[z0,z1,z23,z3,z5,z280]),(0,[z0,z1275,z1,z2,z3,z5])],[(0,[z0,z2,z412,z3,z5,z210]),(0,[z18,z56,z1,z2,z58,z5]),(0,[z56,z0,z2,z3,z250,z5]),(0,[z1,z2,z3,z4,z5,z967]),(0,[z0,z1,z3,z5,z1276,z11]),(0,[z0,z212,z2,z3,z5,z213])]],
   [[(0,[z0,z1,z2,z3,z5,z1277]),(0,[z56,z0,z397,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1278])],[(0,[z0,z305,z3,z119,z5,z11]),(0,[z0,z1,z2,z1279,z5,z11]),(0,[z56,z0,z2,z3,z5,z131]),(0,[z0,z886,z8,z3,z5,z11]),(0,[z0,z9,z67,z3,z5,z11]),(0,[z0,z137,z2,z3,z5,z302]),(0,[z0,z2,z1280,z3,z5,z11])],[(0,[z0,z1,z2,z3,z5,z1281]),(0,[z0,z67,z8,z3,z5,z11]),(0,[z0,z1,z151,z5,z311,z11])],[(0,[z18,z56,z19,z2,z3,z5]),(0,[z19,z2,z3,z5,z11,z118]),(0,[z0,z1282,z1,z2,z3,z5]),(0,[z56,z0,z489,z2,z3,z5]),(0,[z0,z123,z263,z3,z112,z11]),(0,[z0,z2,z3,z5,z1283,z11])],[(0,[z19,z0,z39,z2,z5,z17])],[(0,[z19,z0,z2,z80,z5,z85]),(0,[z0,z28,z2,z3,z86,z11]),(0,[z56,z1,z2,z378,z3,z5]),(0,[z1,z2,z3,z5,z11,z1284]),(0,[z1,z2,z3,z5,z318,z451])],[(0,[z0,z249,z1,z2,z5,z11]),(0,[z0,z1,z2,z3,z5,z1285]),(0,[z1286,z1,z2,z3,z5,z11])],[(0,[z19,z178,z305,z3,z5,z11]),(0,[z0,z1287,z1,z2,z3,z5]),(0,[z0,z222,z8,z3,z5,z11]),(0,[z113,z56,z1,z2,z3,z5]),(0,[z0,z64,z1,z3,z219,z5])],[(0,[z0,z2,z3,z5,z77,z294]),(0,[z7,z0,z1,z136,z3,z5]),(0,[z0,z89,z2,z1059,z5,z11]),(0,[z0,z1,z23,z658,z3,z5]),(0,[z103,z1,z2,z3,z5,z318]),(0,[z0,z39,z1,z2,z5,z17])],[(0,[z1288,z0,z1,z2,z3,z5]),(0,[z204,z1,z670,z2,z3,z11]),(0,[z56,z382,z2,z3,z4,z5]),(0,[z0,z2,z3,z1289,z5,z11])],[(0,[z19,z0,z2,z820,z5,z11]),(0,[z1,z951,z2,z3,z5,z11]),(0,[z0,z1290,z2,z3,z5,z11]),(0,[z0,z1,z1291,z3,z5,z6]),(0,[z0,z1,z2,z155,z5,z17])],[(0,[z0,z2,z3,z5,z1292,z11]),(0,[z7,z0,z1,z1052,z3,z5])],[(0,[z7,z0,z1,z3,z366,z5]),(0,[z0,z341,z2,z3,z5,z32]),(0,[z0,z1293,z1,z2,z3,z5])],[(0,[z19,z0,z2,z825,z5,z11]),(0,[z430,z0,z2,z3,z445,z5]),(0,[z0,z1,z2,z1294,z3,z5]),(0,[z0,z39,z25,z2,z5,z17])],[(0,[z0,z1295,z1,z2,z5,z11]),(0,[z0,z1,z2,z3,z1296,z11]),(0,[z0,z1,z152,z80,z3,z5]),(0,[z0,z1297,z1,z2,z3,z5]),(0,[z2,z3,z5,z282,z124,z11])],[(0,[z56,z704,z1,z2,z3,z5]),(0,[z56,z1,z2,z3,z5,z332]),(0,[z0,z296,z23,z2,z3,z5]),(0,[z0,z2,z3,z5,z1298,z11])]],
   [[(0,[z0,z1299,z1,z2,z5,z11]),(0,[z56,z0,z2,z193,z3,z5]),(0,[z7,z0,z1,z2,z135,z110]),(0,[z0,z1,z2,z3,z16,z685])],[(0,[z0,z1,z1300,z2,z3,z5]),(0,[z0,z2,z3,z168,z698,z11])],[(0,[z0,z1301,z2,z3,z5,z11]),(0,[z56,z0,z743,z1,z2,z5]),(0,[z0,z212,z2,z3,z5,z11]),(0,[z0,z1,z2,z217,z5,z77])],[(0,[z0,z1,z2,z3,z5,z1302]),(0,[z0,z1,z2,z3,z5,z1303]),(0,[z56,z0,z51,z1,z3,z5]),(0,[z56,z0,z28,z2,z3,z29])],[(0,[z19,z0,z2,z3,z5,z213]),(0,[z0,z1,z2,z3,z5,z1304]),(0,[z0,z489,z2,z3,z116,z24])],[(0,[z7,z0,z1,z2,z37,z3]),(0,[z0,z1,z183,z37,z3,z11]),(0,[z7,z204,z1,z2,z3,z4]),(0,[z0,z1305,z2,z3,z5,z11])],[(0,[z19,z0,z390,z2,z3,z5]),(0,[z19,z0,z2,z3,z5,z441]),(0,[z0,z411,z83,z3,z5,z11]),(0,[z0,z1,z2,z3,z1306,z5]),(0,[z0,z1307,z1,z2,z3,z5]),(0,[z1308,z0,z1,z2,z3,z5])],[(0,[z55,z292,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z1309,z11]),(0,[z0,z50,z160,z3,z5,z11]),(1,[z0,z886,z3,z5,z11]),(0,[z0,z405,z3,z10,z5,z11]),(0,[z0,z1310,z2,z3,z5,z11]),(0,[z1,z2,z3,z5,z11,z1311]),(0,[z0,z1312,z2,z3,z5,z11])],[(0,[z19,z0,z2,z3,z5,z391]),(0,[z240,z2,z3,z445,z52,z11]),(0,[z56,z0,z1,z405,z3,z5]),(0,[z0,z560,z1,z2,z3,z5])],[(0,[z240,z56,z1,z2,z3,z5]),(0,[z56,z0,z74,z2,z3,z168]),(0,[z0,z489,z23,z2,z3,z5])],[(0,[z18,z160,z2,z58,z5,z11]),(0,[z0,z1,z2,z3,z5,z1313]),(0,[z0,z1314,z1,z2,z3,z5]),(0,[z1315,z0,z2,z3,z5,z11])],[(0,[z0,z249,z1,z23,z5,z11])],[(0,[z0,z51,z1,z3,z5,z11]),(0,[z1,z2,z1133,z58,z5,z11]),(1,[z1,z2,z3,z5,z801]),(0,[z1316,z1,z2,z3,z5,z11])],[(0,[z0,z1,z3,z5,z59,z319]),(0,[z0,z1317,z2,z3,z5,z11])],[(0,[z7,z0,z328,z1,z2,z3]),(0,[z56,z0,z1,z2,z188,z5]),(0,[z0,z1,z2,z5,z17,z264]),(0,[z165,z0,z1,z2,z217,z5])],[(0,[z19,z0,z860,z305,z3,z5]),(0,[z0,z1318,z2,z3,z5,z11]),(0,[z0,z1,z893,z2,z3,z5]),(0,[z0,z2,z3,z1319,z5,z11])]],
   [[(0,[z19,z0,z850,z3,z5,z11]),(0,[z19,z0,z2,z57,z3,z5]),(0,[z0,z1,z956,z3,z5,z11]),(0,[z55,z0,z100,z3,z13,z11]),(0,[z1320,z1,z2,z3,z5,z11]),(0,[z1321,z0,z1,z2,z3,z5]),(0,[z0,z1322,z1,z2,z3,z5])],[(0,[z7,z0,z211,z1,z2,z3]),(0,[z0,z8,z3,z407,z5,z11]),(0,[z0,z1323,z2,z3,z5,z11]),(0,[z0,z1324,z2,z3,z5,z11])],[(0,[z0,z1,z2,z3,z5,z1325]),(0,[z103,z81,z1,z3,z5,z11])],[(0,[z19,z0,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z1326]),(0,[z456,z0,z1,z53,z3,z5]),(0,[z0,z1,z2,z3,z5,z1327])],[(0,[z0,z1328,z1,z3,z5,z11])],[(0,[z0,z45,z1,z2,z27,z11]),(0,[z430,z0,z1,z2,z3,z5]),(0,[z0,z2,z886,z3,z5,z11])],[(0,[z0,z1329,z2,z3,z5,z11])],[(0,[z19,z0,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z1330,z5]),(0,[z56,z512,z1,z2,z3,z5]),(0,[z0,z84,z355,z2,z3,z5])],[(0,[z19,z0,z2,z3,z5,z313]),(0,[z0,z1,z3,z112,z400,z11])],[(0,[z430,z19,z0,z2,z3,z5]),(0,[z19,z0,z2,z3,z5,z316]),(0,[z55,z0,z484,z2,z5,z11]),(0,[z56,z0,z1,z3,z5,z208]),(0,[z0,z64,z1,z671,z5,z11])],[(0,[z55,z0,z67,z3,z5,z11]),(0,[z18,z211,z1,z2,z58,z11]),(0,[z0,z267,z2,z193,z3,z5]),(0,[z7,z1,z53,z3,z5,z68])],[(0,[z19,z0,z23,z3,z5,z364]),(0,[z309,z0,z211,z1,z2,z11]),(0,[z7,z509,z1,z2,z3,z5]),(0,[z0,z42,z886,z3,z5,z11]),(0,[z0,z1,z2,z3,z835,z11]),(0,[z0,z1,z101,z5,z216,z11])],[(0,[z55,z0,z2,z3,z21,z5]),(0,[z56,z0,z1,z3,z958,z5]),(0,[z0,z1331,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1332]),(1,[z103,z45,z1,z2,z11])],[(0,[z0,z1,z3,z366,z5,z11]),(0,[z0,z1333,z2,z3,z5,z11]),(0,[z0,z1334,z2,z3,z5,z11]),(0,[z7,z0,z9,z42,z3,z5])],[(0,[z0,z1,z1335,z2,z3,z5]),(0,[z56,z0,z1,z850,z3,z5]),(0,[z1336,z0,z1,z2,z3,z5]),(0,[z0,z1,z1156,z405,z3,z5]),(0,[z1009,z103,z2,z3,z5,z11])],[(0,[z0,z305,z3,z114,z5,z11]),(0,[z19,z0,z2,z3,z128,z5]),(0,[z55,z0,z234,z3,z5,z59]),(0,[z0,z1337,z1,z2,z3,z5]),(0,[z127,z0,z249,z1,z5,z11]),(0,[z0,z1,z2,z3,z1338,z11]),(0,[z0,z28,z2,z3,z384,z11])]],
   [[(0,[z55,z0,z2,z1339,z3,z5]),(0,[z56,z191,z1,z2,z3,z5]),(0,[z1340,z0,z1,z2,z3,z5]),(0,[z0,z1341,z2,z3,z5,z11])],[(0,[z55,z0,z249,z2,z5,z11]),(0,[z0,z1342,z2,z3,z5,z11])],[(0,[z0,z2,z3,z5,z1343,z11]),(0,[z19,z875,z2,z3,z5,z11]),(0,[z0,z64,z1,z595,z5,z11]),(0,[z0,z1,z2,z3,z1344,z5])],[(0,[z297,z0,z305,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z1345]),(0,[z0,z1346,z2,z3,z5,z11]),(0,[z0,z1347,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z1348])],[(0,[z0,z1,z2,z1103,z5,z11]),(0,[z0,z1,z1349,z3,z5,z11]),(0,[z0,z1350,z1,z2,z3,z11]),(0,[z0,z2,z3,z1059,z5,z11]),(0,[z0,z1351,z1,z2,z3,z11])],[(0,[z0,z1352,z2,z3,z5,z11]),(0,[z7,z0,z2,z412,z3,z5]),(0,[z56,z0,z1,z231,z3,z5]),(0,[z0,z28,z2,z3,z190,z11]),(0,[z0,z296,z2,z3,z5,z11])],[(0,[z0,z179,z2,z3,z5,z11]),(0,[z0,z1,z1353,z3,z5,z11]),(0,[z0,z1354,z1,z2,z5,z11])],[(0,[z0,z1,z1107,z3,z5,z11]),(0,[z55,z0,z556,z2,z3,z5]),(0,[z0,z69,z1249,z3,z5,z11]),(0,[z0,z2,z8,z3,z5,z302]),(0,[z0,z1,z1355,z3,z5,z11]),(0,[z1356,z0,z2,z3,z5,z11])],[(0,[z0,z1,z951,z3,z5,z11]),(1,[z240,z66,z1,z2,z11]),(0,[z0,z1,z2,z3,z5,z1357]),(0,[z0,z1,z2,z80,z5,z268])],[(0,[z19,z0,z60,z2,z3,z5]),(0,[z0,z1358,z2,z3,z5,z11]),(0,[z240,z0,z51,z1,z3,z11]),(0,[z7,z214,z1,z2,z3,z5]),(1,[z0,z1,z3,z5,z709])],[(0,[z0,z1,z800,z2,z3,z5]),(0,[z0,z45,z81,z1,z46,z11])],[(0,[z0,z1359,z1,z3,z5,z11]),(0,[z1360,z0,z1,z2,z3,z5]),(0,[z129,z0,z1,z2,z104,z5]),(0,[z0,z64,z1,z21,z22,z5]),(0,[z0,z1,z23,z3,z385,z5])],[(0,[z0,z860,z1,z2,z3,z5]),(0,[z0,z328,z1,z390,z2,z3])],[(0,[z0,z1,z484,z2,z5,z11]),(0,[z0,z1,z1246,z3,z5,z11]),(0,[z0,z1,z2,z3,z116,z520]),(0,[z7,z0,z1041,z2,z3,z5]),(0,[z0,z397,z2,z3,z5,z213]),(0,[z541,z174,z1,z2,z3,z5])],[(0,[z56,z1,z2,z3,z237,z5]),(0,[z7,z0,z339,z2,z3,z5]),(0,[z0,z1,z67,z3,z5,z11])],[(0,[z0,z1361,z2,z3,z5,z11]),(0,[z0,z2,z3,z1362,z5,z11]),(0,[z1363,z0,z1,z2,z3,z5]),(0,[z863,z0,z1,z2,z3,z5]),(0,[z0,z1364,z1,z2,z3,z5]),(0,[z0,z9,z649,z3,z5,z11]),(0,[z0,z489,z2,z3,z5,z11]),(0,[z0,z64,z1,z584,z5,z11])]],
   [[(0,[z0,z1,z2,z3,z21,z5])],[(0,[z0,z89,z2,z119,z5,z11]),(0,[z0,z1,z2,z1365,z5,z11]),(0,[z0,z1,z1263,z3,z5,z11])],[(0,[z55,z529,z2,z3,z5,z11]),(0,[z0,z1,z390,z484,z2,z5]),(0,[z0,z1,z2,z3,z5,z1366]),(0,[z56,z0,z1,z195,z3,z5]),(0,[z0,z1,z2,z1367,z3,z5])],[(0,[z7,z0,z2,z3,z445,z5]),(0,[z0,z1368,z1,z2,z3,z5]),(0,[z1369,z0,z2,z3,z5,z11]),(0,[z0,z1,z2,z217,z5,z85])],[(0,[z0,z1,z2,z1339,z3,z5]),(0,[z127,z0,z328,z1,z3,z11]),(0,[z0,z45,z133,z1,z2,z46])],[(0,[z0,z137,z233,z2,z3,z5]),(0,[z7,z0,z501,z2,z3,z5]),(0,[z0,z1,z2,z135,z731,z11]),(1,[z0,z1,z2,z5,z1056])],[(0,[z19,z0,z256,z2,z3,z11]),(0,[z55,z0,z328,z2,z3,z11]),(0,[z55,z0,z2,z3,z5,z73]),(0,[z1,z2,z3,z4,z5,z38]),(0,[z0,z1,z2,z3,z836,z11]),(0,[z165,z0,z1,z2,z3,z836])],[(0,[z126,z19,z87,z3,z5,z11]),(0,[z0,z1370,z1,z2,z3,z5]),(0,[z0,z1371,z2,z3,z5,z11]),(0,[z1,z151,z3,z5,z124,z11])],[(0,[z19,z2,z3,z5,z124,z11]),(0,[z0,z1372,z2,z3,z5,z11]),(0,[z0,z1,z2,z3,z836,z5])],[(0,[z55,z0,z211,z2,z3,z11]),(0,[z0,z298,z8,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z1373]),(0,[z0,z1188,z1,z405,z3,z5]),(0,[z103,z133,z1,z2,z3,z5])],[(0,[z240,z19,z2,z3,z52,z11])],[(0,[z7,z0,z985,z152,z3,z5]),(0,[z0,z1374,z1,z2,z3,z5]),(0,[z0,z2,z3,z5,z1375,z11]),(0,[z0,z1,z2,z3,z564,z24]),(0,[z0,z1376,z2,z3,z5,z11]),(0,[z0,z45,z339,z2,z46,z11]),(0,[z0,z1,z2,z80,z138,z5])],[(0,[z55,z0,z83,z3,z5,z11]),(0,[z0,z2,z3,z5,z1377,z11]),(0,[z19,z0,z133,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1378]),(0,[z1,z2,z3,z5,z451,z11])],[(0,[z0,z1,z2,z3,z5,z1379]),(0,[z240,z51,z1,z3,z52,z11])],[(0,[z7,z1,z2,z3,z5,z801]),(0,[z1380,z0,z2,z3,z5,z11]),(0,[z0,z81,z3,z5,z516,z11])],[(0,[z393,z0,z305,z3,z5,z11]),(0,[z55,z0,z2,z3,z5,z264]),(0,[z0,z234,z1,z53,z3,z5])]],
   [[(0,[z0,z1,z2,z3,z1381,z11]),(0,[z0,z51,z1,z188,z5,z11]),(0,[z56,z0,z88,z8,z3,z5]),(0,[z0,z397,z2,z3,z5,z11])],[(0,[z0,z50,z193,z3,z5,z11]),(0,[z0,z1,z1291,z3,z5,z11]),(0,[z1382,z1,z2,z3,z5,z11]),(0,[z0,z1,z2,z217,z5,z17])],[(0,[z55,z0,z862,z3,z5,z11]),(0,[z0,z2,z3,z168,z490,z11]),(0,[z0,z222,z390,z2,z3,z5]),(0,[z7,z0,z2,z847,z3,z5]),(0,[z0,z1,z874,z22,z5,z11])],[(0,[z18,z0,z211,z1,z2,z11]),(0,[z0,z1,z1383,z3,z5,z11]),(0,[z0,z2,z3,z5,z763,z32]),(0,[z0,z296,z2,z3,z5,z77])],[(0,[z0,z2,z1384,z3,z5,z11]),(0,[z55,z0,z267,z2,z3,z5]),(0,[z55,z7,z0,z152,z3,z5]),(0,[z0,z328,z222,z2,z3,z11]),(0,[z56,z1,z2,z3,z5,z93]),(0,[z0,z1385,z1,z2,z3,z5]),(0,[z0,z1,z2,z80,z671,z5])],[(0,[z0,z2,z3,z5,z1386,z11]),(0,[z0,z45,z1,z2,z46,z213])],[(0,[z55,z0,z1387,z3,z5,z11]),(0,[z55,z56,z181,z2,z3,z5]),(0,[z0,z45,z2,z516,z46,z11])],[(0,[z0,z84,z2,z3,z5,z763]),(0,[z0,z39,z1,z2,z5,z1056])],[(0,[z0,z74,z2,z3,z114,z11]),(0,[z0,z875,z2,z3,z5,z11]),(0,[z140,z0,z1,z152,z3,z5])],[(0,[z56,z615,z1,z2,z3,z5])],[(0,[z0,z1,z3,z5,z876,z582]),(0,[z240,z56,z1,z2,z3,z520]),(0,[z7,z0,z45,z1,z2,z46]),(0,[z0,z1,z2,z3,z5,z73]),(0,[z1388,z1,z2,z3,z5,z11])],[(0,[z19,z0,z2,z188,z5,z11]),(0,[z7,z0,z1,z2,z3,z5]),(0,[z0,z36,z54,z3,z5,z11]),(0,[z0,z1,z390,z256,z2,z3]),(0,[z616,z56,z1,z2,z3,z5])],[(0,[z19,z0,z2,z3,z5,z453]),(0,[z55,z0,z3,z366,z5,z11]),(0,[z126,z56,z1,z87,z3,z5]),(0,[z0,z1,z2,z3,z5,z1389]),(0,[z0,z1,z1390,z3,z5,z11])],[(0,[z56,z0,z1,z3,z5,z134]),(0,[z0,z489,z2,z3,z5,z77]),(0,[z0,z1,z1017,z3,z5,z11])],[(0,[z55,z0,z1391,z3,z5,z11]),(0,[z127,z249,z1,z36,z5,z11]),(0,[z240,z1,z3,z366,z52,z11]),(0,[z56,z0,z1,z123,z3,z112]),(0,[z0,z45,z1,z2,z318,z46])],[(0,[z7,z19,z0,z2,z3,z5]),(0,[z0,z2,z3,z5,z1392,z11]),(0,[z240,z448,z2,z3,z52,z11]),(0,[z246,z0,z1,z507,z3,z5]),(0,[z0,z1272,z1,z3,z5,z11]),(0,[z140,z0,z1,z2,z3,z206]),(0,[z1393,z1,z2,z3,z5,z11])]],
   [[(0,[z0,z1,z83,z3,z5,z11]),(0,[z0,z1,z1060,z3,z5,z11]),(0,[z0,z1,z1394,z3,z5,z11]),(0,[z0,z211,z2,z193,z3,z11]),(0,[z7,z0,z25,z2,z3,z5]),(0,[z1395,z0,z1,z2,z3,z5])],[(0,[z56,z1,z2,z3,z4,z5]),(0,[z0,z74,z2,z3,z835,z11])],[(0,[z127,z576,z36,z3,z5,z11]),(0,[z0,z1396,z2,z3,z5,z11]),(0,[z56,z0,z448,z2,z3,z5]),(0,[z0,z448,z2,z188,z5,z11])],[(0,[z0,z222,z2,z3,z5,z11]),(0,[z1,z951,z36,z3,z5,z11]),(0,[z56,z0,z2,z3,z5,z228]),(0,[z0,z74,z405,z3,z168,z11]),(0,[z0,z1,z2,z3,z5,z264]),(0,[z0,z81,z1,z3,z5,z318])],[(0,[z55,z56,z19,z2,z3,z5]),(0,[z55,z56,z2,z3,z5,z156]),(0,[z0,z1,z2,z3,z5,z967]),(0,[z0,z2,z3,z5,z1397,z11]),(0,[z0,z1398,z2,z3,z5,z11]),(0,[z0,z1399,z2,z3,z5,z11])],[(0,[z55,z0,z2,z3,z5,z1400]),(0,[z127,z1,z36,z3,z5,z11])],[(0,[z0,z9,z83,z3,z5,z11]),(0,[z56,z0,z66,z1,z2,z5]),(0,[z0,z1,z2,z1401,z5,z11])],[(0,[z0,z1402,z2,z3,z5,z11]),(0,[z1403,z0,z1,z2,z3,z5]),(0,[z1,z2,z5,z311,z124,z11])],[(0,[z0,z2,z3,z250,z5,z582]),(0,[z0,z1,z2,z3,z5,z38]),(0,[z56,z0,z906,z1,z3,z5]),(0,[z0,z1,z2,z3,z5,z1404]),(0,[z0,z1,z2,z3,z5,z1405])],[(0,[z0,z54,z3,z112,z5,z11]),(0,[z0,z245,z1,z2,z3,z16])],[(0,[z55,z56,z0,z2,z3,z5]),(0,[z103,z19,z2,z3,z5,z11]),(0,[z19,z0,z3,z5,z134,z11]),(0,[z0,z1,z1387,z3,z5,z11]),(0,[z126,z1,z3,z429,z5,z11]),(0,[z7,z0,z1,z2,z791,z5]),(0,[z1406,z0,z1,z2,z3,z5])],[(0,[z19,z0,z53,z3,z5,z11]),(0,[z201,z0,z2,z3,z5,z232]),(0,[z0,z1407,z2,z3,z5,z11]),(0,[z0,z2,z3,z1043,z5,z11]),(0,[z7,z1,z2,z3,z5,z451]),(0,[z0,z985,z2,z3,z5,z11]),(0,[z0,z2,z3,z5,z77,z98]),(0,[z1,z2,z217,z5,z124,z11])],[(0,[z147,z0,z298,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z1408]),(0,[z0,z1409,z1,z2,z5,z11]),(0,[z0,z1,z2,z3,z5,z1410]),(0,[z1411,z0,z2,z3,z5,z11]),(0,[z0,z1,z5,z311,z208,z11])],[(0,[z0,z1391,z1,z3,z5,z11]),(0,[z7,z1,z152,z3,z5,z68])],[(0,[z0,z249,z1,z8,z5,z11]),(0,[z1,z87,z951,z3,z5,z11]),(0,[z56,z1,z2,z3,z515,z5]),(0,[z1,z2,z3,z1412,z5,z11]),(0,[z0,z2,z1413,z3,z5,z11])],[(0,[z19,z0,z45,z2,z46,z11]),(0,[z0,z1,z1414,z3,z5,z11]),(0,[z7,z0,z44,z2,z3,z5]),(0,[z0,z28,z2,z3,z375,z11]),(0,[z0,z64,z107,z1,z22,z5]),(0,[z0,z54,z101,z3,z5,z11]),(0,[z103,z1,z2,z135,z3,z11])]],
   [[(0,[z1415,z0,z1,z2,z3,z5]),(0,[z0,z1,z217,z5,z208,z11])],[(0,[z0,z448,z2,z3,z5,z11]),(0,[z0,z1,z1416,z3,z5,z11]),(0,[z56,z1,z2,z3,z206,z5]),(0,[z0,z238,z8,z3,z5,z11])],[(0,[z0,z1,z123,z354,z3,z11]),(0,[z56,z0,z1,z3,z5,z150]),(0,[z0,z1,z2,z3,z5,z1417]),(0,[z0,z100,z1,z3,z960,z11])],[(0,[z0,z88,z8,z3,z5,z11]),(0,[z1418,z0,z1,z2,z3,z5]),(0,[z0,z1419,z2,z3,z5,z11]),(0,[z174,z234,z1,z2,z3,z5]),(0,[z103,z0,z45,z1,z2,z11])],[(0,[z0,z2,z3,z5,z1420,z11]),(0,[z0,z1,z2,z3,z5,z1421])],[(0,[z875,z1,z2,z3,z5,z11]),(0,[z0,z1422,z2,z3,z5,z11])],[(0,[z0,z1,z2,z3,z5,z1423]),(0,[z7,z0,z1,z1387,z3,z5]),(0,[z0,z1,z2,z5,z1424,z11]),(0,[z1425,z0,z2,z3,z5,z11]),(0,[z0,z1,z80,z5,z134,z85]),(0,[z0,z1,z2,z3,z5,z1426])],[(0,[z0,z1427,z2,z3,z5,z11]),(0,[z172,z0,z100,z1,z3,z11])],[(0,[z113,z1,z87,z3,z5,z11])],[(0,[z0,z1,z2,z3,z5,z1400]),(0,[z1428,z0,z2,z3,z5,z11])],[(0,[z0,z1429,z1,z2,z3,z5]),(0,[z270,z1,z36,z3,z5,z11]),(0,[z18,z611,z1,z2,z5,z11]),(0,[z0,z2,z1430,z3,z5,z11]),(0,[z0,z1431,z2,z3,z5,z11])],[(0,[z18,z50,z1,z58,z5,z11]),(0,[z0,z1,z2,z135,z660,z11]),(0,[z0,z1,z3,z5,z1432,z11]),(0,[z0,z1433,z2,z3,z5,z11]),(0,[z0,z2,z3,z1434,z5,z11])],[(0,[z0,z1,z2,z3,z5,z1435]),(0,[z0,z1436,z2,z3,z5,z11]),(0,[z0,z2,z193,z37,z3,z11]),(0,[z0,z599,z2,z10,z5,z11]),(0,[z0,z100,z54,z3,z5,z11])],[(0,[z165,z55,z0,z2,z3,z16]),(0,[z55,z0,z195,z3,z5,z11]),(0,[z90,z56,z1,z2,z3,z5]),(0,[z0,z1437,z1,z2,z3,z5]),(0,[z0,z2,z903,z3,z5,z11]),(0,[z0,z2,z3,z1438,z5,z11])],[(0,[z1,z2,z3,z4,z5,z313]),(0,[z0,z1,z831,z3,z5,z11]),(0,[z7,z0,z986,z2,z3,z5]),(0,[z7,z0,z1,z67,z3,z5]),(0,[z0,z339,z2,z3,z5,z11])],[(0,[z19,z0,z66,z2,z5,z11]),(0,[z19,z535,z2,z3,z5,z11]),(0,[z55,z0,z2,z3,z5,z582]),(0,[z0,z411,z8,z3,z5,z11]),(0,[z1,z2,z3,z1133,z5,z11]),(0,[z7,z174,z1,z2,z3,z5]),(0,[z0,z152,z847,z3,z5,z11]),(0,[z0,z1,z136,z3,z5,z11]),(0,[z0,z1,z2,z3,z5,z1439])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 489) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 489).take 500) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 989).take 486) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1475)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [489, 500, 486] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 143).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 143).take 125).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 268).take 137).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 405).take 107).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [143, 125, 137, 107] = true :=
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

end PEqualNP.Outside.L_meta_84391

theorem PEqualNP.Outside.L_meta_84391 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3903375496 * 2 ^ 32 + 3900752000) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3903375496 * 2 ^ 32 + 3900752000) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_84391.solve