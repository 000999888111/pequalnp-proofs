import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_92159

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
  Nat.testBit (4008241888 * 2 ^ 32 + 4008230912) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x008b16f0cc386f80#64 ++ 0x2008b16f0cc386f8#64 ++ 0xd19f3ff1dc78ff8e#64 ++ 0xbd19f3ff1dc78ff8#64 : BitVec 256),
   (0x06254e36058b15b0#64 ++ 0x406254e36058b15b#64 ++ 0xee67ce3e278f1ff7#64 ++ 0xfee67ce3e278f1ff#64 : BitVec 256),
   (0x7050b01b780da2d0#64 ++ 0x87050b01b780da2d#64 ++ 0xf078f03ff80fe3fb#64 ++ 0xef078f03ff80fe3f#64 : BitVec 256),
   (0x3b00fb403ed00364#64 ++ 0x13b00fb403ed0036#64 ++ 0x7f80ffc03ff003f3#64 ++ 0xf7f80ffc03ff003f#64 : BitVec 256),
   (0xbdfe00003366d802#64 ++ 0x0bdfe00003366d80#64 ++ 0xbfff00003ffffc0c#64 ++ 0xfbfff00003ffffc0#64 : BitVec 256),
   (0xffffedad80000001#64 ++ 0x1ffffedad8000000#64 ++ 0xffffffffc0000000#64 ++ 0xdffffffffc000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.or, [2, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [13, 3]⟩, ⟨.and, [12, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0001043000080480 0x0000104300008048 0x8007003000081c04 0x08007003000081c0

def z1 : W := mkw 0x008b16f0cc386f80 0x2008b16f0cc386f8 0xd19f3ff1dc78ff8e 0xbd19f3ff1dc78ff8

def z2 : W := mkw 0x06254e36058b15b0 0x406254e36058b15b 0xee67ce3e278f1ff7 0xfee67ce3e278f1ff

def z3 : W := mkw 0x3b00fb403ed00364 0x13b00fb403ed0036 0x7f80ffc03ff003f3 0xf7f80ffc03ff003f

def z4 : W := mkw 0x7050b01b780da2d0 0x87050b01b780da2d 0xf078f03ff80fe3fb 0xef078f03ff80fe3f

def z5 : W := mkw 0xbdfe00003366d802 0x0bdfe00003366d80 0xbfff00003ffffc0c 0xfbfff00003ffffc0

def z6 : W := mkw 0xffffedad80000001 0x1ffffedad8000000 0xffffffffc0000000 0xdffffffffc000000

def z7 : W := mkw 0x02015ef6cc9927b0 0x602015ef6cc9927b 0x4000ffffc00003f3 0x04000ffffc00003f

def z8 : W := mkw 0x06af5ef6cdbb7fb0 0x606af5ef6cdbb7fb 0xffffffffffffffff 0xffffffffffffffff

def z9 : W := mkw 0x70dba4a980000000 0x070dba4a98000000 0xf1ffffffc0000000 0xdf1ffffffc000000

def z10 : W := mkw 0xf9daa18980000001 0x1f9daa1898000000 0x119831c1c0000000 0x0119831c1c000000

def z11 : W := mkw 0xffffedadb366d803 0x1ffffedadb366d80 0xfffffffffffffc0c 0xffffffffffffffc0

def z12 : W := mkw 0x40db16fbcc3def90 0xa40db16fbcc3def9 0xd1ff3fffdc7fff8e 0xbd1ff3fffdc7fff8

def z13 : W := mkw 0xffffffedbff6db67 0x1ffffffedbff6db6 0xffffffffffffffff 0xffffffffffffffff

def z14 : W := mkw 0x7b50f91b780da2d0 0x97b50f91b780da2d 0xfff8fffff80fe3fb 0xffff8fffff80fe3f

def z15 : W := mkw 0x8faf4da483625803 0x18faf4da48362580 0x0f870fc007f01c04 0x10f870fc007f01c0

def z16 : W := mkw 0x04240212058b15b0 0x404240212058b15b 0xae670000278f1ff7 0xfae670000278f1ff

def z17 : W := mkw 0x4201edad80000001 0x14201edad8000000 0x4000ffffc0000000 0x04000ffffc000000

def z18 : W := mkw 0x008a10c0c8306a00 0x2008a10c0c8306a0 0x119831c1d870e008 0x0119831c1d870e00

def z19 : W := mkw 0x0624480601831030 0x4062448060183103 0x2e60c00e23870071 0x42e60c00e2387007

def z20 : W := mkw 0xbf74fb403fd69366 0x1bf74fb403fd6936 0x7fe0ffc03ff703f3 0xf7fe0ffc03ff703f

def z21 : W := mkw 0x3000b00038000240 0x03000b0003800024 0x7000f000380003f3 0xe7000f000380003f

def z22 : W := mkw 0x4050001b400da090 0x84050001b400da09 0x8078003fc00fe008 0x08078003fc00fe00

def z23 : W := mkw 0x7b50f91b7acda2f4 0x97b50f91b7acda2f 0xfe78f03ffb8fe3fb 0xefe78f03ffb8fe3f

def z24 : W := mkw 0xbdff16f0ff7eff82 0x2bdff16f0ff7eff8 0xffff3ff1ffffff8e 0xfffff3ff1ffffff8

def z25 : W := mkw 0x04250436010b1490 0x404250436010b149 0x8067003e000f1c04 0x08067003e000f1c0

def z26 : W := mkw 0x0b004b4006d00124 0x10b004b4006d0012 0x0f800fc007f00000 0x10f800fc007f0000

def z27 : W := mkw 0x70dbb6f9fc3cefc0 0xa70dbb6f9fc3cefc 0xd19f3ff1dc78ff8e 0xbd19f3ff1dc78ff8

def z28 : W := mkw 0xffffedad81021001 0x1ffffedad8102100 0xffffffffe78f1c04 0xfffffffffe78f1c0

def z29 : W := mkw 0x008a10c0c8306a00 0x2008a10c0c8306a0 0x919f31c1dc78fc0c 0xb919f31c1dc78fc0

def z30 : W := mkw 0xffffedadb2400001 0x1ffffedadb240000 0xfffffffffff00000 0xffffffffffff0000

def z31 : W := mkw 0x4050101b780da2d0 0x84050101b780da2d 0x8078003ff80fe3fb 0x28078003ff80fe3f

def z32 : W := mkw 0xfdfeb01b7b6ffad2 0x8fdfeb01b7b6ffad 0xfffff03fffffffff 0xffffff03ffffffff

def z33 : W := mkw 0x00001012780da2d0 0x800001012780da2d 0x00000000380fe3fb 0x200000000380fe3f

def z34 : W := mkw 0x84fe00000126d802 0x084fe00000126d80 0xae7f0000278ffc0c 0xfae7f0000278ffc0

def z35 : W := mkw 0x0b8b5ff0cef86fa4 0x30b8b5ff0cef86fa 0xdf9f3ff1dff8ff8e 0xbdf9f3ff1dff8ff8

def z36 : W := mkw 0xffffedad83625803 0x1ffffedad8362580 0xffffffffc7f01c04 0xdffffffffc7f01c0

def z37 : W := mkw 0x3faffff6fffb7ff4 0x73faffff6fffb7ff 0xffffffffffffffff 0xffffffffffffffff

def z38 : W := mkw 0xffffedadb2c00065 0x1ffffedadb2c0006 0xffffffffe3800071 0xdffffffffe380007

def z39 : W := mkw 0x008a000000204800 0x0008a00000020480 0x0187000004701c04 0x10187000004701c0

def z40 : W := mkw 0x7b50e90900000000 0x17b50e9090000000 0xfff8ffffc0000000 0xdfff8ffffc000000

def z41 : W := mkw 0x3b00e90000000000 0x13b00e9000000000 0x7f80ffc000000000 0xd7f80ffc00000000

def z42 : W := mkw 0x3050000000000000 0x0305000000000000 0xb078000000000000 0xcb07800000000000

def z43 : W := mkw 0x02005a400c900320 0x002005a400c90032 0x7f80ffc03ff003f3 0xf7f80ffc03ff003f

def z44 : W := mkw 0x0000100008000200 0x0000010000800020 0x5000300018000382 0xa500030001800038

def z45 : W := mkw 0xbdfe00003366d802 0x0bdfe00003366d80 0x2fe7000027f71c04 0x52fe7000027f71c0

def z46 : W := mkw 0x00000012010b1490 0x400000012010b149 0x00000000000f1c04 0x000000000000f1c0

def z47 : W := mkw 0x0424000001021000 0x0042400000102100 0xae670000278f1c04 0xfae670000278f1c0

def z48 : W := mkw 0x000116f0cc182780 0x2000116f0cc18278 0x40003ff1c0000382 0x040003ff1c000038

def z49 : W := mkw 0x7b50fb5b7edda3f4 0x97b50fb5b7edda3f 0xfff8ffffffffe3fb 0xffff8ffffffffe3f

def z50 : W := mkw 0xb9da00003264c802 0x0b9da00003264c80 0x919f00001c78fc0c 0xb919f00001c78fc0

def z51 : W := mkw 0x0000101048082280 0x0000010104808228 0xd0183031d808e38a 0xad0183031d808e38

def z52 : W := mkw 0x0001063204090590 0x0000106320409059 0xe067ce3e240f1ff7 0xfe067ce3e240f1ff

def z53 : W := mkw 0x0000001200090090 0x0000000120009009 0x00000000200f03f3 0x200000000200f03f

def z54 : W := mkw 0x02005a403ed00364 0x002005a403ed0036 0x6e00ce003ff003f3 0xf6e00ce003ff003f

def z55 : W := mkw 0x0200fb400c900364 0x10200fb400c90036 0x4000ffc0000003f3 0x04000ffc0000003f

def z56 : W := mkw 0x8faf4fb6858b15b1 0x58faf4fb6858b15b 0xefe7cffe278f1ff7 0xfefe7cffe278f1ff

def z57 : W := mkw 0x7050a00b30058050 0x87050a00b3005805 0xf078f03fe0070071 0xcf078f03fe007007

def z58 : W := mkw 0x008b14f0c8386e80 0x2008b14f0c8386e8 0x919f31f1d878fc0c 0x0919f31f1d878fc0

def z59 : W := mkw 0x02004a0004800120 0x002004a000480012 0x6e00ce00278003f3 0xf6e00ce00278003f

def z60 : W := mkw 0x06254c2400000000 0x006254c240000000 0xee67ce3e00000000 0xdee67ce3e0000000

def z61 : W := mkw 0xbffe4b4037f6d926 0x1bffe4b4037f6d92 0xbfff0fc03ffffc0c 0xfbfff0fc03ffffc0

def z62 : W := mkw 0xf9dab1c9ba500245 0x1f9dab1c9ba50024 0x119831c1d8700000 0x0119831c1d870000

def z63 : W := mkw 0x7050b01b780da2d0 0x87050b01b780da2d 0x2060c00e380fe3fb 0x62060c00e380fe3f

def z64 : W := mkw 0x0424000001021000 0x0042400000102100 0x80670000000f1c04 0x080670000000f1c0

def z65 : W := mkw 0x4475043f410fb490 0xc4475043f410fb49 0x807f003fc00ffc0c 0x0807f003fc00ffc0

def z66 : W := mkw 0xffffefbfb7efddb3 0x5ffffefbfb7efddb 0xffffffffffffffff 0xffffffffffffffff

def z67 : W := mkw 0xbdfe12403ff6db66 0x0bdfe12403ff6db6 0xbfff00003fffffff 0xfbfff00003ffffff

def z68 : W := mkw 0x0000000000000000 0x0000000000000000 0x118000001c700000 0xb118000001c70000

def z69 : W := mkw 0x390012403e500300 0x0390012403e50030 0x7f803fc03ff00382 0xf7f803fc03ff0038

def z70 : W := mkw 0x7675fe3f7d8fb7f0 0xc7675fe3f7d8fb7f 0xfe7ffe3fff8fffff 0xffe7ffe3fff8ffff

def z71 : W := mkw 0xfdfeb0097b66fa42 0x8fdfeb0097b66fa4 0xbfff3001fffffc0c 0xfbfff3001fffffc0

def z72 : W := mkw 0xbfff4e3637efddb2 0x4bfff4e3637efddb 0xffffce3e3fffffff 0xfffffce3e3ffffff

def z73 : W := mkw 0x000012504c182380 0x0000012504c18238 0xd1983ff1dc78e38a 0xbd1983ff1dc78e38

def z74 : W := mkw 0x0001062004000500 0x0000106200400050 0x00070e0004001c04 0x100070e0004001c0

def z75 : W := mkw 0x000012400c100300 0x0000012400c10030 0x51803fc01c700382 0xb51803fc01c70038

def z76 : W := mkw 0x008b04b0c0286c80 0x2008b04b0c0286c8 0x801f0031c008fc0c 0x0801f0031c008fc0

def z77 : W := mkw 0x06244816018b10b0 0x406244816018b10b 0xee60c03e238f03f3 0xeee60c03e238f03f

def z78 : W := mkw 0x3050000030048000 0x0305000003004800 0x2060000020070000 0x4206000002007000

def z79 : W := mkw 0x3900b1403a500244 0x13900b1403a50024 0x118031c018700000 0x0118031c01870000

def z80 : W := mkw 0xfffffdbff80da2d1 0x9fffffdbff80da2d 0xfffffffff80fe3fb 0xffffffffff80fe3f

def z81 : W := mkw 0x000000003366d802 0x0000000003366d80 0x000000003ffffc0c 0x2000000003ffffc0

def z82 : W := mkw 0x0000101248092290 0x0000010124809229 0xf078f03ff80fe3fb 0xef078f03ff80fe3f

def z83 : W := mkw 0x3f24fb463fd31374 0x53f24fb463fd3137 0x7fe0ffce3ff703f3 0xf7fe0ffce3ff703f

def z84 : W := mkw 0x000012504c386f80 0x2000012504c386f8 0x000000001c78ff8e 0x2000000001c78ff8

def z85 : W := mkw 0x008b04a080000000 0x0008b04a08000000 0xd19f3ff1c0000000 0x9d19f3ff1c000000

def z86 : W := mkw 0xbdfe12403f76db02 0x0bdfe12403f76db0 0xffff3fc03fffff8e 0xfffff3fc03fffff8

def z87 : W := mkw 0xbdfe00003366d802 0x0bdfe00003366d80 0x1f9f00001ff0fc0c 0x11f9f00001ff0fc0

def z88 : W := mkw 0x0001063004080580 0x0000106300408058 0xc0070e3004081f86 0xbc0070e3004081f8

def z89 : W := mkw 0x06254e2405821520 0x406254e240582152 0x0e070e0007801c04 0x10e070e0007801c0

def z90 : W := mkw 0xffffefbf858b15b1 0x5ffffefbf858b15b 0xffffffffe78f1ff7 0xfffffffffe78f1ff

def z91 : W := mkw 0xc6ffedad80000001 0x1c6ffedad8000000 0xc07fffffc0000000 0x0c07fffffc000000

def z92 : W := mkw 0x4000b01b480922d0 0x84000b01b480922d 0x4000f03fc00003f3 0x04000f03fc00003f

def z93 : W := mkw 0x8dae000003625802 0x08dae00000362580 0x0f87000007f01c04 0x10f87000007f01c0

def z94 : W := mkw 0xbdfe000000000000 0x0bdfe00000000000 0xbfff000000000000 0xdbfff00000000000

def z95 : W := mkw 0x7050a01b00090090 0x07050a01b0009009 0xf078f03fe00f03f3 0xef078f03fe00f03f

def z96 : W := mkw 0x3900000032400000 0x0390000003240000 0x3f8000003ff00000 0xf3f8000003ff0000

def z97 : W := mkw 0xfbdbedad80000001 0x1fbdbedad8000000 0x5198ffffc0000000 0x05198ffffc000000

def z98 : W := mkw 0x06af5ef4cc386f80 0x206af5ef4cc386f8 0xffffffffdc78ff8e 0xfffffffffdc78ff8

def z99 : W := mkw 0x06254e36058b15b0 0x406254e36058b15b 0xc067ce3e000f1ff7 0x0c067ce3e000f1ff

def z100 : W := mkw 0x02014e36058b15b0 0x402014e36058b15b 0x4000ce3e278f1ff7 0x24000ce3e278f1ff

def z101 : W := mkw 0x008b16e0cc306f00 0x2008b16e0cc306f0 0x119f3fc1dc70fc0c 0x1119f3fc1dc70fc0

def z102 : W := mkw 0x000000003264c802 0x0000000003264c80 0x000000001870e008 0x0000000001870e00

def z103 : W := mkw 0x008a12400c304b00 0x0008a12400c304b0 0xd19f3fc01c78ff8e 0xbd19f3fc01c78ff8

def z104 : W := mkw 0x3000b010780822c0 0x03000b010780822c 0xf018f031f808e3fb 0xef018f031f808e3f

def z105 : W := mkw 0x008a000000204800 0x0008a00000020480 0x919f00001c78fc0c 0xb919f00001c78fc0

def z106 : W := mkw 0xffffedad80204801 0x1ffffedad8020480 0xffffffffdc78fc0c 0xfffffffffdc78fc0

def z107 : W := mkw 0xfffffe3f7feffff2 0xcfffffe3f7feffff 0xfffffe3fffffffff 0xffffffe3ffffffff

def z108 : W := mkw 0xfffffffffedda3f5 0x9fffffffffedda3f 0xffffffffffffe3fb 0xfffffffffffffe3f

def z109 : W := mkw 0xbfff4da480000001 0x1bfff4da48000000 0xbfff0fc000000000 0xdbfff0fc00000000

def z110 : W := mkw 0x008a00c080304800 0x2008a00c08030480 0x018001c000700000 0x0018001c00070000

def z111 : W := mkw 0x7251edad80000001 0x17251edad8000000 0xf078ffffc0000000 0xcf078ffffc000000

def z112 : W := mkw 0x02004a0004800120 0x002004a000480012 0x4000ce00000003f3 0x04000ce00000003f

def z113 : W := mkw 0x3000a00000000000 0x03000a0000000000 0x7000f00000000000 0xc7000f0000000000

def z114 : W := mkw 0x8faf4da480000001 0x18faf4da48000000 0x0f870fc000000000 0x10f870fc00000000

def z115 : W := mkw 0x4050101b480da290 0x84050101b480da29 0xd078303fd80fe38a 0xad078303fd80fe38

def z116 : W := mkw 0x70dab01b782dead0 0x870dab01b782dead 0xf1fff03ffc7fffff 0xff1fff03ffc7ffff

def z117 : W := mkw 0xfffffffdcc386f81 0x3fffffffdcc386f8 0xffffffffdc78ff8e 0xfffffffffdc78ff8

def z118 : W := mkw 0xffffffffbfdb17f5 0x5ffffffffbfdb17f 0xffffffffffff1ff7 0xfffffffffffff1ff

def z119 : W := mkw 0x4000b00948002240 0x84000b0094800224 0x00003001c0000000 0x000003001c000000

def z120 : W := mkw 0x0050000000048000 0x0005000000004800 0x80780000000fe008 0x080780000000fe00

def z121 : W := mkw 0x000012400c900364 0x0000012400c90036 0x00000000000003f3 0x000000000000003f

def z122 : W := mkw 0x0b8b4fe086f04d24 0x30b8b4fe086f04d2 0x0f870fc007f01c04 0x10f870fc007f01c0

def z123 : W := mkw 0x008a000000204800 0x0008a00000020480 0x801f00000008fc0c 0x0801f00000008fc0

def z124 : W := mkw 0xffffffedbed00365 0x1ffffffedbed0036 0xfffffffffff003f3 0xffffffffffff003f

def z125 : W := mkw 0xbd74000033469002 0x0bd7400003346900 0xae670000278f1c04 0xfae670000278f1c0

def z126 : W := mkw 0x3b00e90032c00064 0x13b00e90032c0006 0x2e00c00023800071 0x42e00c0002380007

def z127 : W := mkw 0x008b06e084304d00 0x2008b06e084304d0 0x01870fc004701c04 0x101870fc004701c0

def z128 : W := mkw 0x70dbb6fbfc3defd0 0xa70dbb6fbfc3defd 0xf1fffffffc7fffff 0xff1fffffffc7ffff

def z129 : W := mkw 0xff74e90d33469003 0x1ff74e90d3346900 0x2e60c00e23870000 0x42e60c00e2387000

def z130 : W := mkw 0x3900b0003a400240 0x03900b0003a40024 0x7f80f0003ff003f3 0xf7f80f0003ff003f

def z131 : W := mkw 0x3b00eb4006d00124 0x13b00eb4006d0012 0x7f80ffc007f00000 0xd7f80ffc007f0000

def z132 : W := mkw 0x000012504c182780 0x2000012504c18278 0x0000000000000382 0x0000000000000038

def z133 : W := mkw 0x008a0080c0206800 0x2008a0080c020680 0x00180001c000e008 0x000180001c000e00

def z134 : W := mkw 0x0000000033469002 0x0000000003346900 0x0000000023870000 0x0000000002387000

def z135 : W := mkw 0x0000000000000000 0x0000000000000000 0x6000c000200003f3 0xe6000c000200003f

def z136 : W := mkw 0x02014e36048905b0 0x402014e36048905b 0x4000ce3e000003f3 0x04000ce3e000003f

def z137 : W := mkw 0x06254e36058b15b0 0x406254e36058b15b 0x8e670e3e078f1c04 0x18e670e3e078f1c0

def z138 : W := mkw 0xfd74a00b33479052 0x8fd74a00b3347905 0x2e60c00e23870071 0x42e60c00e2387007

def z139 : W := mkw 0x00000212058b15b0 0x400000212058b15b 0x00000000278f1ff7 0x200000000278f1ff

def z140 : W := mkw 0x008b04a080204800 0x0008b04a08020480 0xd19f3ff1dc78fc0c 0xbd19f3ff1dc78fc0

def z141 : W := mkw 0x000106e084100500 0x2000106e08410050 0x00000fc000000000 0x000000fc00000000

def z142 : W := mkw 0x8dae000003625802 0x08dae00000362580 0xafe7000027ff1c04 0xfafe7000027ff1c0

def z143 : W := mkw 0x84fe00000126d802 0x084fe00000126d80 0x807f0000000ffc0c 0x0807f0000000ffc0

def z144 : W := mkw 0xbffefb403ff6db66 0x1bffefb403ff6db6 0xffffffc03fffffff 0xfffffffc03ffffff

def z145 : W := mkw 0x3050000030048000 0x0305000003004800 0xb0780000380fe008 0xeb0780000380fe00

def z146 : W := mkw 0x000012524dbb7fb0 0x6000012524dbb7fb 0x000000003fffffff 0x2000000003ffffff

def z147 : W := mkw 0xc4ff04ad80000001 0x0c4ff04ad8000000 0xd1ff3fffc0000000 0x9d1ff3fffc000000

def z148 : W := mkw 0x0000000000000000 0x0000000000000000 0x901800001808e008 0xa901800001808e00

def z149 : W := mkw 0x8faf4da480000001 0x18faf4da48000000 0xdf9f3ff1c0000000 0x9df9f3ff1c000000

def z150 : W := mkw 0xfffee90d3366d803 0x1fffee90d3366d80 0xbfffc00e3ffffc0c 0xfbfffc00e3ffffc0

def z151 : W := mkw 0xb9da00003264c802 0x0b9da00003264c80 0x119800001870e008 0x0119800001870e00

def z152 : W := mkw 0xfbdafbc9bed00365 0x1fbdafbc9bed0036 0x7f98ffc1fff003f3 0xf7f98ffc1fff003f

def z153 : W := mkw 0x400104ad80000001 0x0400104ad8000000 0x0000003fc0000000 0x00000003fc000000

def z154 : W := mkw 0x3b8afbc0fef06b64 0x33b8afbc0fef06b6 0x7f98ffc1fff0e3fb 0xf7f98ffc1fff0e3f

def z155 : W := mkw 0x02004a0004800120 0x002004a000480012 0x0e000e0007800000 0x10e000e000780000

def z156 : W := mkw 0x3f25ed2400000000 0x13f25ed240000000 0xffe7fffe00000000 0xdffe7fffe0000000

def z157 : W := mkw 0x008b16f0cc386f80 0x2008b16f0cc386f8 0x801f0031dc78ff8e 0x2801f0031dc78ff8

def z158 : W := mkw 0x408bb6fbcc396fd0 0xa408bb6fbcc396fd 0xd19fffffdc78ffff 0xbd19fffffdc78fff

def z159 : W := mkw 0x7b50fb493ed00364 0x17b50fb493ed0036 0xfff8fffffff003f3 0xffff8fffffff003f

def z160 : W := mkw 0x008b06b084080580 0x0008b06b08408058 0xd19f3ff1c4081f86 0xbd19f3ff1c4081f8

def z161 : W := mkw 0xbffe4a0037e6d922 0x0bffe4a0037e6d92 0xffffce003fffffff 0xfffffce003ffffff

def z162 : W := mkw 0x7b50fb497ed4a364 0x97b50fb497ed4a36 0x7f98ffc1fff0e3fb 0xf7f98ffc1fff0e3f

def z163 : W := mkw 0x7050b0097804a240 0x87050b0097804a24 0x10183001d800e008 0x010183001d800e00

def z164 : W := mkw 0xffffedad8126d803 0x1ffffedad8126d80 0xffffffffc00ffc0c 0xdffffffffc00ffc0

def z165 : W := mkw 0x390000003366d802 0x0390000003366d80 0x3f8000003ffffc0c 0xf3f8000003ffffc0

def z166 : W := mkw 0x06255e367d8fb7f0 0xc06255e367d8fb7f 0xee67ce3e3f8fffff 0xfee67ce3e3f8ffff

def z167 : W := mkw 0x3000000030000000 0x0300000003000000 0x3000000038000000 0xe300000003800000

def z168 : W := mkw 0x84af04a480000001 0x084af04a48000000 0x0007000000000000 0x0000700000000000

def z169 : W := mkw 0x3b50fb403ed48364 0x13b50fb403ed4836 0xfff8ffc03fffe3fb 0xffff8ffc03fffe3f

def z170 : W := mkw 0xc4ff04bfc00da091 0x8c4ff04bfc00da09 0x807f003fc00fe008 0x0807f003fc00fe00

def z171 : W := mkw 0x8dae000003625802 0x08dae00000362580 0x9f9f00001ff8fc0c 0xb9f9f00001ff8fc0

def z172 : W := mkw 0x405000094004a000 0x8405000094004a00 0x00180001c000e008 0x000180001c000e00

def z173 : W := mkw 0xfffefb5b7ffffbf6 0x9fffefb5b7ffffbf 0xffffffffffffffff 0xffffffffffffffff

def z174 : W := mkw 0xc4ff04ad80000001 0x0c4ff04ad8000000 0x807f003fc0000000 0x0807f003fc000000

def z175 : W := mkw 0x06244a16058b15b0 0x406244a16058b15b 0x2e60c00e278f1ff7 0x62e60c00e278f1ff

def z176 : W := mkw 0x86ff4e3605afddb2 0x486ff4e3605afddb 0xee7fce3e278fffff 0xfee7fce3e278ffff

def z177 : W := mkw 0x7050a00930048000 0x07050a0093004800 0xf078f03ff80fe008 0xef078f03ff80fe00

def z178 : W := mkw 0x04af16f0cd3a7f80 0x204af16f0cd3a7f8 0xffff3ff1ffffff8e 0xfffff3ff1ffffff8

def z179 : W := mkw 0x3b004b4036d00124 0x13b004b4036d0012 0x3f800fc03ff00000 0xf3f800fc03ff0000

def z180 : W := mkw 0x008b16f0cc182780 0x2008b16f0cc18278 0xd19f3ff1c0000382 0x9d19f3ff1c000038

def z181 : W := mkw 0xff74e90d00000001 0x1ff74e90d0000000 0x2e60c00e00000000 0x42e60c00e0000000

def z182 : W := mkw 0x000010127b6ffad2 0x8000010127b6ffad 0x000000003fffffff 0x2000000003ffffff

def z183 : W := mkw 0x000012527c3defd0 0xa000012527c3defd 0x000000003c7fffff 0x2000000003c7ffff

def z184 : W := mkw 0x008a000000204800 0x0008a00000020480 0x119800001870e008 0x0119800001870e00

def z185 : W := mkw 0xbdfeb1403b76da46 0x1bdfeb1403b76da4 0xbfff31c03ffffc0c 0xfbfff31c03ffffc0

def z186 : W := mkw 0x000116f0cc182780 0x2000116f0cc18278 0xc0073ff1c4081f86 0xbc0073ff1c4081f8

def z187 : W := mkw 0x70dbb6f9cc386f80 0x270dbb6f9cc386f8 0xf1ffffffdc78ff8e 0xff1ffffffdc78ff8

def z188 : W := mkw 0x7050a00b30058050 0x87050a00b3005805 0x2060c00e20070071 0x42060c00e2007007

def z189 : W := mkw 0x00001012480922d0 0x800001012480922d 0x00000000000003f3 0x000000000000003f

def z190 : W := mkw 0x7050b0097804a240 0x87050b0097804a24 0x7018f001f800e3fb 0xe7018f001f800e3f

def z191 : W := mkw 0x398bb7f0fe786fc4 0x3398bb7f0fe786fc 0xd19f3ff1dc78ff8e 0xbd19f3ff1dc78ff8

def z192 : W := mkw 0x0000000000204800 0x0000000000020480 0x000000001c78fc0c 0x2000000001c78fc0

def z193 : W := mkw 0xfdffb6fbff7fffd2 0xafdffb6fbff7fffd 0xffffffffffffffff 0xffffffffffffffff

def z194 : W := mkw 0xffffefad85821521 0x5ffffefad8582152 0xffffffffc7801c04 0xdffffffffc7801c0

def z195 : W := mkw 0x3b00eb0004800120 0x13b00eb000480012 0x7f80ffc0278003f3 0xf7f80ffc0278003f

def z196 : W := mkw 0x06254e3404080580 0x006254e340408058 0xee67ce3e04081f86 0xfee67ce3e04081f8

def z197 : W := mkw 0x7050b25b7edda3f4 0x87050b25b7edda3f 0xf078f03fffffe3fb 0xef078f03fffffe3f

def z198 : W := mkw 0xffffedadb0048001 0x1ffffedadb004800 0xfffffffff80fe008 0xffffffffff80fe00

def z199 : W := mkw 0xbdff04a080000000 0x0bdff04a08000000 0xffff3ff1c0000000 0xdffff3ff1c000000

def z200 : W := mkw 0xffffedadb264c803 0x1ffffedadb264c80 0xffffffffd870e008 0xdffffffffd870e00

def z201 : W := mkw 0x06254c3600090090 0x006254c360009009 0xee67ce3e200f03f3 0xfee67ce3e200f03f

def z202 : W := mkw 0x3b00fb527edda3f4 0x93b00fb527edda3f 0x7f80ffc03fffe3fb 0xf7f80ffc03fffe3f

def z203 : W := mkw 0x7050b01b780da2d0 0x87050b01b780da2d 0x10183001f80fe3fb 0x210183001f80fe3f

def z204 : W := mkw 0x06254e3637efddb2 0x406254e3637efddb 0xee67ce3e3fffffff 0xfee67ce3e3ffffff

def z205 : W := mkw 0x7474b01b790fb2d0 0x87474b01b790fb2d 0xfe7ff03fff8fffff 0xffe7ff03fff8ffff

def z206 : W := mkw 0x0b00fb400ed00364 0x10b00fb400ed0036 0x4f80ffc007f003f3 0x14f80ffc007f003f

def z207 : W := mkw 0x0000001200090090 0x0000000120009009 0xe060c03e200f03f3 0xee060c03e200f03f

def z208 : W := mkw 0x00001012780da2d0 0x800001012780da2d 0xe060c03e380fe3fb 0xee060c03e380fe3f

def z209 : W := mkw 0x0000104048306a00 0x20000104048306a0 0x000000001870e008 0x0000000001870e00

def z210 : W := mkw 0x7050b01b480922d0 0x87050b01b480922d 0xf078f03fc00003f3 0xcf078f03fc00003f

def z211 : W := mkw 0x0000000000000000 0x0000000000000000 0x51803fc000000000 0x951803fc00000000

def z212 : W := mkw 0x3b8bfff0fef86fe4 0x33b8bfff0fef86fe 0xff9ffff1fff8ffff 0xfff9ffff1fff8fff

def z213 : W := mkw 0xff75edad80000001 0x1ff75edad8000000 0x6e60ffffc0000000 0x46e60ffffc000000

def z214 : W := mkw 0x7f75ff7f7fdfb7f4 0xd7f75ff7f7fdfb7f 0xffffffffffffffff 0xffffffffffffffff

def z215 : W := mkw 0xbffefb403ed00364 0x1bffefb403ed0036 0xffffffc03ff003f3 0xfffffffc03ff003f

def z216 : W := mkw 0x3b00fb507ef86fe4 0x33b00fb507ef86fe 0x7f80ffc03ff8ffff 0xf7f80ffc03ff8fff

def z217 : W := mkw 0x008b16f2cc396f90 0x2008b16f2cc396f9 0xf1fffffffc7fffff 0xff1fffffffc7ffff

def z218 : W := mkw 0x0000000001021000 0x0000000000102100 0x00000000278f1c04 0x200000000278f1c0

def z219 : W := mkw 0xffffedbfc00da091 0x9ffffedbfc00da09 0xffffffffc00fe008 0xdffffffffc00fe00

def z220 : W := mkw 0x7950b01b7a4da2d0 0x87950b01b7a4da2d 0xfff8f03fffffe3fb 0xffff8f03fffffe3f

def z221 : W := mkw 0x7b01edad80000001 0x17b01edad8000000 0x7f80ffffc0000000 0xd7f80ffffc000000

def z222 : W := mkw 0x30501010780ca280 0x030501010780ca28 0xf0783031f80fe38a 0xef0783031f80fe38

def z223 : W := mkw 0x3b00e90032c00064 0x13b00e90032c0006 0x3f80c0003ff00071 0xf3f80c0003ff0007

def z224 : W := mkw 0xc4ff04ad8126d803 0x0c4ff04ad8126d80 0x807f003fc00ffc0c 0x0807f003fc00ffc0

def z225 : W := mkw 0x8faf4fe484304d01 0x38faf4fe484304d0 0x0f870fc004701c04 0x10f870fc004701c0

def z226 : W := mkw 0x008a101048286a80 0x0008a101048286a8 0xd19f3031dc78ff8e 0xbd19f3031dc78ff8

def z227 : W := mkw 0x06254e2405821520 0x406254e240582152 0xae670e00278f1c04 0xfae670e00278f1c0

def z228 : W := mkw 0xffffedbf810b1491 0x5ffffedbf810b149 0xffffffffc00f1c04 0xdffffffffc00f1c0

def z229 : W := mkw 0x3f25ff643fd21764 0x53f25ff643fd2176 0x7f87ffc03ff01ff7 0xf7f87ffc03ff01ff

def z230 : W := mkw 0x3050000030048000 0x0305000003004800 0x101800001800e008 0x0101800001800e00

def z231 : W := mkw 0x84ff0436012fdc92 0x484ff0436012fdc9 0x807f003e000ffc0c 0x0807f003e000ffc0

def z232 : W := mkw 0x06254e36058b15b0 0x406254e36058b15b 0x4e07ce3e07801ff7 0x14e07ce3e07801ff

def z233 : W := mkw 0x000116700c180780 0x0000116700c18078 0xd1873ff01c781f86 0xbd1873ff01c781f8

def z234 : W := mkw 0xfdfea0093366d802 0x0fdfea0093366d80 0xfffff03ffffffc0c 0xffffff03ffffffc0

def z235 : W := mkw 0x04ae000001225800 0x004ae00000122580 0xbfff00003ffffc0c 0xfbfff00003ffffc0

def z236 : W := mkw 0x0b00490002c00024 0x10b00490002c0002 0x0e00000003800000 0x00e0000000380000

def z237 : W := mkw 0x000116f0cc182780 0x2000116f0cc18278 0x51803ff1dc700382 0xb51803ff1dc70038

def z238 : W := mkw 0x3000b2403ed00364 0x03000b2403ed0036 0x7000f0003ff003f3 0xe7000f0003ff003f

def z239 : W := mkw 0x7050a01b700da0d0 0x87050a01b700da0d 0xa078c03fe00fe079 0x4a078c03fe00fe07

def z240 : W := mkw 0x3f25ff763fdb17f4 0x53f25ff763fdb17f 0xffe7fffe3fff1ff7 0xfffe7fffe3fff1ff

def z241 : W := mkw 0xbffee90033e6d866 0x1bffee90033e6d86 0xbfffc0003ffffc7d 0xfbfffc0003ffffc7

def z242 : W := mkw 0xbf754e3637cf95b2 0x4bf754e3637cf95b 0xee67ce3e278f1ff7 0xfee67ce3e278f1ff

def z243 : W := mkw 0x04250636058b15b0 0x404250636058b15b 0x8067003e278f1ff7 0x28067003e278f1ff

def z244 : W := mkw 0x0000001000080080 0x0000000100008008 0xc000003000080382 0xac00000300008038

def z245 : W := mkw 0xbd74000033469002 0x0bd7400003346900 0x2e60000023870000 0x42e6000002387000

def z246 : W := mkw 0x000116304c082780 0x0000116304c08278 0xd01f3e31dc08ff8e 0xbd01f3e31dc08ff8

def z247 : W := mkw 0x0624480401821020 0x4062448040182102 0x0e00000003800000 0x00e0000000380000

def z248 : W := mkw 0x0000000000000000 0x0000000000000000 0xa0600000200f0000 0xea0600000200f000

def z249 : W := mkw 0xbf74480633c79032 0x4bf74480633c7903 0x2e60c00e23870071 0x42e60c00e2387007

def z250 : W := mkw 0x8faf4e3607eb5db2 0x48faf4e3607eb5db 0xefe7ce3e27ff1ff7 0xfefe7ce3e27ff1ff

def z251 : W := mkw 0x7050a00900000000 0x07050a0090000000 0xf078f03fc0000000 0xcf078f03fc000000

def z252 : W := mkw 0x4000a18980000001 0x14000a1898000000 0x000031c1c0000000 0x0000031c1c000000

def z253 : W := mkw 0x000104b0c0082480 0x2000104b0c008248 0x00000031c0000000 0x000000031c000000

def z254 : W := mkw 0x3f25ef3637cb15f4 0x53f25ef3637cb15f 0xee67ce3e278f1ff7 0xfee67ce3e278f1ff

def z255 : W := mkw 0xbdfe10107b6efa82 0x0bdfe10107b6efa8 0xffff3031ffffff8e 0xfffff3031ffffff8

def z256 : W := mkw 0x000012403ed00364 0x0000012403ed0036 0x000000003ff003f3 0x2000000003ff003f

def z257 : W := mkw 0x3f254e3637cb15b0 0x43f254e3637cb15b 0xffe7ce3e3fff1ff7 0xfffe7ce3e3fff1ff

def z258 : W := mkw 0xbffee9003366d802 0x1bffee9003366d80 0xffffffc03ffffc0c 0xfffffffc03ffffc0

def z259 : W := mkw 0xbdfeb0003b66da42 0x0bdfeb0003b66da4 0xfffff0003fffffff 0xffffff0003ffffff

def z260 : W := mkw 0xfffffdbffb6ffad3 0x9fffffdbffb6ffad 0xffffffffffffffff 0xffffffffffffffff

def z261 : W := mkw 0x428bedad80000001 0x1428bedad8000000 0xd19fffffc0000000 0x9d19fffffc000000

def z262 : W := mkw 0x7674e80f31879070 0xc7674e80f3187907 0x2e60c00e23870071 0x42e60c00e2387007

def z263 : W := mkw 0x3000b2403c100340 0x03000b2403c10034 0x7180ffc03c7003f3 0xf7180ffc03c7003f

def z264 : W := mkw 0x0000000230058050 0x8000000023005805 0x0000000020070071 0x0000000002007007

def z265 : W := mkw 0x008b16f0ff7eff82 0x2008b16f0ff7eff8 0xd19f3ff1ffffff8e 0xbd19f3ff1ffffff8

def z266 : W := mkw 0xbdff04b0f36efc82 0x2bdff04b0f36efc8 0xbfff0031fffffc0c 0xfbfff0031fffffc0

def z267 : W := mkw 0x3200fa003c800360 0x03200fa003c80036 0x7e00fe003f8003f3 0xf7e00fe003f8003f

def z268 : W := mkw 0xbdae000033625802 0x0bdae00003362580 0x3f8700003ff01c04 0xf3f8700003ff01c0

def z269 : W := mkw 0x305000003366d802 0x0305000003366d80 0xb07800003ffffc0c 0xeb07800003ffffc0

def z270 : W := mkw 0x7050b019780ca2c0 0x87050b019780ca2c 0xd0183031d808e38a 0xad0183031d808e38

def z271 : W := mkw 0xbd74000033469002 0x0bd7400003346900 0xbe7800003b8fe008 0xebe7800003b8fe00

def z272 : W := mkw 0x008a10d0c8386a80 0x2008a10d0c8386a8 0xd19831f1d878e38a 0xad19831f1d878e38

def z273 : W := mkw 0x3625fe363d8b17f0 0x43625fe363d8b17f 0xfe67fe3e3f8f1ff7 0xffe67fe3e3f8f1ff

def z274 : W := mkw 0xfdff04adb366d803 0x0fdff04adb366d80 0xbfff003ffffffc0c 0xfbfff003ffffffc0

def z275 : W := mkw 0x3b00fb400c900364 0x13b00fb400c90036 0x7f80ffc0000003f3 0xd7f80ffc0000003f

def z276 : W := mkw 0x06af4ee485b25d20 0x606af4ee485b25d2 0x0f870fc007f01c04 0x10f870fc007f01c0

def z277 : W := mkw 0xffffffed8c100301 0x1ffffffed8c10030 0xffffffffdc700382 0xfffffffffdc70038

def z278 : W := mkw 0x008b04a080204c00 0x2008b04a080204c0 0x0007000000001c04 0x00007000000001c0

def z279 : W := mkw 0x008b16f0cc386f80 0x2008b16f0cc386f8 0xc01f3ff1c008ff8e 0x0c01f3ff1c008ff8

def z280 : W := mkw 0xbdfe00003366d802 0x0bdfe00003366d80 0x91ff0000187ffc0c 0x091ff0000187ffc0

def z281 : W := mkw 0xbdff0436336fdc92 0x4bdff0436336fdc9 0xbfff003e3ffffc0c 0xfbfff003e3ffffc0

def z282 : W := mkw 0x0000020004000100 0x0000002000400010 0x40000e0004000382 0xb40000e000400038

def z283 : W := mkw 0x4050000900000000 0x0405000090000000 0x8078003fc0000000 0x08078003fc000000

def z284 : W := mkw 0xf9daa189b264c803 0x1f9daa189b264c80 0x119831c1d870e008 0x0119831c1d870e00

def z285 : W := mkw 0x0200480600810030 0x4020048060081003 0x0000c00e00000071 0x00000c00e0000007

def z286 : W := mkw 0x8f24490400000001 0x18f2449040000000 0x0e00000000000000 0x00e0000000000000

def z287 : W := mkw 0x3900000032400000 0x0390000003240000 0x1180000018700000 0x0118000001870000

def z288 : W := mkw 0x8faf4da480000001 0x18faf4da48000000 0xefe7cffe00000000 0xdefe7cffe0000000

def z289 : W := mkw 0x008b06f0c4386d80 0x2008b06f0c4386d8 0x819f0ff1c478fc0c 0x1819f0ff1c478fc0

def z290 : W := mkw 0x04250436010b1490 0x404250436010b149 0xae67003e278f1c04 0xfae67003e278f1c0

def z291 : W := mkw 0x4200e90d00000001 0x14200e90d0000000 0x0000c00e00000000 0x00000c00e0000000

def z292 : W := mkw 0xffffefad84800121 0x1ffffefad8480012 0xffffffffe78003f3 0xfffffffffe78003f

def z293 : W := mkw 0x06254e2404800120 0x006254e240480012 0xee67ce3e278003f3 0xfee67ce3e278003f

def z294 : W := mkw 0x000116f0cc182780 0x2000116f0cc18278 0xd0183ff1d808e38a 0xad0183ff1d808e38

def z295 : W := mkw 0xffffedbdc0286c81 0x3ffffedbdc0286c8 0xffffffffc008fc0c 0xdffffffffc008fc0

def z296 : W := mkw 0x0001063004080580 0x0000106300408058 0x40000e3000000382 0x040000e300000038

def z297 : W := mkw 0x0000001200090090 0x0000000120009009 0x4000c03e000003f3 0x04000c03e000003f

def z298 : W := mkw 0x7050a01b400da090 0x87050a01b400da09 0xf078f03fc00fe008 0xcf078f03fc00fe00

def z299 : W := mkw 0x7b01ffedbed00365 0x17b01ffedbed0036 0x7f80fffffff003f3 0xf7f80fffffff003f

def z300 : W := mkw 0xbfff5ef6ffffffb2 0x6bfff5ef6ffffffb 0xffffffffffffffff 0xffffffffffffffff

def z301 : W := mkw 0x0001043600090490 0x4000104360009049 0x0000003e00000000 0x00000003e0000000

def z302 : W := mkw 0x4050b01b480da2d0 0x84050b01b480da2d 0xc078f03fc00fe3fb 0x0c078f03fc00fe3f

def z303 : W := mkw 0x7050b00938000240 0x07050b0093800024 0xf078f03ff80003f3 0xef078f03ff80003f

def z304 : W := mkw 0x7050a00900000000 0x07050a0090000000 0x2060c00e00000000 0x42060c00e0000000

def z305 : W := mkw 0x0200fb400c900364 0x10200fb400c90036 0x5180ffc01c7003f3 0xb5180ffc01c7003f

def z306 : W := mkw 0xbdfe021237efddb2 0x4bdfe021237efddb 0xbfff00003fffffff 0xfbfff00003ffffff

def z307 : W := mkw 0x008a12c0cc306b00 0x2008a12c0cc306b0 0x51983fc1dc70e38a 0xb51983fc1dc70e38

def z308 : W := mkw 0x4625edad80000001 0x14625edad8000000 0xee67ffffc0000000 0xdee67ffffc000000

def z309 : W := mkw 0x000012527edda3f4 0x8000012527edda3f 0x000000003fffe3fb 0x2000000003fffe3f

def z310 : W := mkw 0x06254e2405821520 0x406254e240582152 0x6e07ce0027801ff7 0xf6e07ce0027801ff

def z311 : W := mkw 0x4201fdbfc80922d1 0x94201fdbfc80922d 0x4000ffffc00003f3 0x04000ffffc00003f

def z312 : W := mkw 0x70dbb4bbf82deed0 0xa70dbb4bbf82deed 0xf07ff03ff80fffff 0xef07ff03ff80ffff

def z313 : W := mkw 0x04250630050a1580 0x004250630050a158 0xee670e30278f1f86 0xfee670e30278f1f8

def z314 : W := mkw 0xfffee90d00000001 0x1fffee90d0000000 0xbfffc00e00000000 0xdbfffc00e0000000

def z315 : W := mkw 0x3b00fb523ed903f4 0x13b00fb523ed903f 0xffe0fffe3fff03f3 0xfffe0fffe3fff03f

def z316 : W := mkw 0x3b00fb403ed00364 0x13b00fb403ed0036 0x6e00ffc0238003f3 0x46e00ffc0238003f

def z317 : W := mkw 0xfdffa5ad80000001 0x1fdffa5ad8000000 0x91ff31ffc0000000 0x091ff31ffc000000

def z318 : W := mkw 0xbfff4c243366d802 0x0bfff4c243366d80 0xffffce3e3ffffc0c 0xfffffce3e3ffffc0

def z319 : W := mkw 0x8dae000000000000 0x08dae00000000000 0x0f87000000000000 0x10f8700000000000

def z320 : W := mkw 0x4201fffdcc182781 0x34201fffdcc18278 0x4000ffffc0000382 0x04000ffffc000038

def z321 : W := mkw 0x0000021237efddb2 0x40000021237efddb 0x000000003fffffff 0x2000000003ffffff

def z322 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z323 : W := mkw 0xffffedbf80090091 0x1ffffedbf8009009 0xffffffffe00f03f3 0xfffffffffe00f03f

def z324 : W := mkw 0x02004b4004900124 0x102004b400490012 0x00000fc000000000 0x000000fc00000000

def z325 : W := mkw 0x84fe000000000000 0x084fe00000000000 0x807f000000000000 0x0807f00000000000

def z326 : W := mkw 0x008b06e084304d00 0x2008b06e084304d0 0xd19f3ff1c4701c04 0x9d19f3ff1c4701c0

def z327 : W := mkw 0x008a00003366d802 0x0008a00003366d80 0x919f00003ffffc0c 0xb919f00003ffffc0

def z328 : W := mkw 0x008b16f0cc386f80 0x2008b16f0cc386f8 0x51983ff1d870e38a 0x051983ff1d870e38

def z329 : W := mkw 0x4000b01b780da2d0 0x84000b01b780da2d 0x4000f03ff80fe3fb 0x24000f03ff80fe3f

def z330 : W := mkw 0x00000212048905b0 0x400000212048905b 0x00000000000003f3 0x000000000000003f

def z331 : W := mkw 0xff74e90d00000001 0x1ff74e90d0000000 0x7fe0ffce00000000 0xd7fe0ffce0000000

def z332 : W := mkw 0x008b16e08c100300 0x0008b16e08c10030 0xd19f3ff1dc700382 0xbd19f3ff1dc70038

def z333 : W := mkw 0x008b06e084304d00 0x2008b06e084304d0 0x919f0fc01c78fc0c 0xb919f0fc01c78fc0

def z334 : W := mkw 0x0000021004080580 0x0000002100408058 0x0000000004081f86 0x20000000004081f8

def z335 : W := mkw 0x06255e760d9b17b0 0x406255e760d9b17b 0xffe7fffe3fff1ff7 0xfffe7fffe3fff1ff

def z336 : W := mkw 0x06af4eb6c5ab7db0 0x606af4eb6c5ab7db 0xee7fce3fe78fffff 0xfee7fce3fe78ffff

def z337 : W := mkw 0x000116f0cc386f80 0x2000116f0cc386f8 0x40003ff1dc78ff8e 0x240003ff1dc78ff8

def z338 : W := mkw 0x76fffefffdbffff0 0xe76fffefffdbffff 0xffffffffffffffff 0xffffffffffffffff

def z339 : W := mkw 0x7251fe3f7c8da7f0 0xc7251fe3f7c8da7f 0xf078fe3ff80fe3fb 0xef078fe3ff80fe3f

def z340 : W := mkw 0x3b00f9003ac00264 0x13b00f9003ac0026 0x7e00f0003b8003f3 0xe7e00f0003b8003f

def z341 : W := mkw 0xfffffdadf804a241 0x9fffffdadf804a24 0xffffffffd800e008 0xdffffffffd800e00

def z342 : W := mkw 0x06254c36010b1490 0x406254c36010b149 0xee67ce3e000f1c04 0xdee67ce3e000f1c0

def z343 : W := mkw 0x0200fb403ed00364 0x10200fb403ed0036 0x4000ffc03ff003f3 0x24000ffc03ff003f

def z344 : W := mkw 0x008b04a080000000 0x0008b04a08000000 0x801f0031c0000000 0x0801f0031c000000

def z345 : W := mkw 0xc0da008980000001 0x0c0da00898000000 0x00180001c0000000 0x000180001c000000

def z346 : W := mkw 0x4201fe3f4c8927f0 0xc4201fe3f4c8927f 0x4000fe3fc00003f3 0x04000fe3fc00003f

def z347 : W := mkw 0x06254c2400000000 0x006254c240000000 0x0e070e0000000000 0x10e070e000000000

def z348 : W := mkw 0x00000012400da090 0x800000012400da09 0x00000000000fe008 0x000000000000fe00

def z349 : W := mkw 0x8dae00003366d802 0x08dae00003366d80 0x0f8700003ffffc0c 0x30f8700003ffffc0

def z350 : W := mkw 0x3900a10032400044 0x13900a1003240004 0x0000000000000000 0x0000000000000000

def z351 : W := mkw 0x4625fe3f4d8b37f0 0xc4625fe3f4d8b37f 0xee67fe3fe78f1ff7 0xfee67fe3fe78f1ff

def z352 : W := mkw 0xbfafffe4bed00365 0x1bfafffe4bed0036 0x7f87ffc03ff003f3 0xf7f87ffc03ff003f

def z353 : W := mkw 0x0200480000000000 0x0020048000000000 0x6e00ce0000000000 0xd6e00ce000000000

def z354 : W := mkw 0xff74e90d32c00065 0x1ff74e90d32c0006 0x2e60c00e23800071 0x42e60c00e2380007

def z355 : W := mkw 0x008a12d0cc386f80 0x2008a12d0cc386f8 0x119831c1dc78ff8e 0x2119831c1dc78ff8

def z356 : W := mkw 0x70dab0dbf83dead0 0xa70dab0dbf83dead 0xf1f8f1fff87fe3fb 0xef1f8f1fff87fe3f

def z357 : W := mkw 0x3950000032448000 0x0395000003244800 0xbff800003fffe008 0xfbff800003fffe00

def z358 : W := mkw 0xb4fe00003126d802 0x0b4fe00003126d80 0xb07f0000380ffc0c 0xeb07f0000380ffc0

def z359 : W := mkw 0x02014da480000001 0x102014da48000000 0x00000fc000000000 0x000000fc00000000

def z360 : W := mkw 0x7675ee3f058b15b0 0x47675ee3f058b15b 0xfe7ffe3fe78f1ff7 0xffe7ffe3fe78f1ff

def z361 : W := mkw 0x4201efbf848905b1 0x54201efbf848905b 0x4000ffffc00003f3 0x04000ffffc00003f

def z362 : W := mkw 0xc4fe001b412ff892 0x8c4fe001b412ff89 0x807f003fc00ffc0c 0x0807f003fc00ffc0

def z363 : W := mkw 0x8faf5ff4cc386f81 0x38faf5ff4cc386f8 0xdf9f3ff1dc78ff8e 0xbdf9f3ff1dc78ff8

def z364 : W := mkw 0x02014e30048805a0 0x002014e30048805a 0xee07ce3027881ff7 0xfee07ce3027881ff

def z365 : W := mkw 0x0b005b403ed00364 0x10b005b403ed0036 0x0f800fc03ff003f3 0x30f800fc03ff003f

def z366 : W := mkw 0x02014c2400000000 0x002014c240000000 0x4000ce3e00000000 0x04000ce3e0000000

def z367 : W := mkw 0x7050a00b30058050 0x87050a00b3005805 0xb078c00e380fe079 0xeb078c00e380fe07

def z368 : W := mkw 0x3b8bffe0bed00364 0x13b8bffe0bed0036 0xff9ffff1fff003f3 0xfff9ffff1fff003f

def z369 : W := mkw 0xb9da00003264c802 0x0b9da00003264c80 0xb1f80000387fe008 0xeb1f80000387fe00

def z370 : W := mkw 0x0b004b4006d00124 0x10b004b4006d0012 0x6f80cfc027f003f3 0xf6f80cfc027f003f

def z371 : W := mkw 0x008b04b0c0286c80 0x2008b04b0c0286c8 0xd19f3ff1c008fc0c 0x9d19f3ff1c008fc0

def z372 : W := mkw 0x7050b25b7c3defd0 0xa7050b25b7c3defd 0xf078f03ffc7fffff 0xef078f03ffc7ffff

def z373 : W := mkw 0xfffffffdff7eff83 0x3fffffffdff7eff8 0xffffffffffffff8e 0xfffffffffffffff8

def z374 : W := mkw 0x3b00fb403ed00364 0x13b00fb403ed0036 0x2e00c0003ff003f3 0x62e00c0003ff003f

def z375 : W := mkw 0x0000000032400000 0x0000000003240000 0x000000003ff00000 0x2000000003ff0000

def z376 : W := mkw 0xf9dab0097a64ea42 0x8f9dab0097a64ea4 0x11983001d870e008 0x011983001d870e00

def z377 : W := mkw 0x04af04b6c12b7c90 0x604af04b6c12b7c9 0x807f003fc00ffc0c 0x0807f003fc00ffc0

def z378 : W := mkw 0x898a018080000001 0x1898a01808000000 0x018001c000000000 0x0018001c00000000

def z379 : W := mkw 0x7675ee3f358f95f0 0xc7675ee3f358f95f 0xee67ce3e278f1ff7 0xfee67ce3e278f1ff

def z380 : W := mkw 0xfdfea189b366d803 0x1fdfea189b366d80 0xbfff31c1fffffc0c 0xfbfff31c1fffffc0

def z381 : W := mkw 0xfdfea00900000000 0x0fdfea0090000000 0xfffff03fc0000000 0xdfffff03fc000000

def z382 : W := mkw 0xbdfe00003366d802 0x0bdfe00003366d80 0x3ff800003bf7e008 0x43ff800003bf7e00

def z383 : W := mkw 0x0200e90000800064 0x10200e9000080006 0x0000c00000000071 0x00000c0000000007

def z384 : W := mkw 0x46754e3f458fb5b0 0xc46754e3f458fb5b 0xee7fce3fe78fffff 0xfee7fce3fe78ffff

def z385 : W := mkw 0x02014e36048905b0 0x402014e36048905b 0xe060ce3e200f03f3 0xee060ce3e200f03f

def z386 : W := mkw 0x0625ff760d9b17f4 0x50625ff760d9b17f 0xee67fffe278f1ff7 0xfee67fffe278f1ff

def z387 : W := mkw 0x008b16f0cc386f80 0x2008b16f0cc386f8 0x41873ff1c4701f86 0x141873ff1c4701f8

def z388 : W := mkw 0x000010007804a240 0x8000010007804a24 0x000000001800e008 0x0000000001800e00

def z389 : W := mkw 0xf4ffb4bff80da2d1 0x8f4ffb4bff80da2d 0xf07ff03ff80fe3fb 0xef07ff03ff80fe3f

def z390 : W := mkw 0x0000001200090090 0x0000000120009009 0x8060003e000f0000 0x08060003e000f000

def z391 : W := mkw 0x00001012780da2d0 0x800001012780da2d 0xd0183031f80fe3fb 0xad0183031f80fe3f

def z392 : W := mkw 0x008b16f0cc386f80 0x2008b16f0cc386f8 0x01870fc01c78ff8e 0x301870fc01c78ff8

def z393 : W := mkw 0x8fae4b4007f25926 0x18fae4b4007f2592 0x0f870fc007f01c04 0x10f870fc007f01c0

def z394 : W := mkw 0xf9dba5a980000001 0x1f9dba5a98000000 0xd19f3ff1c0000000 0x9d19f3ff1c000000

def z395 : W := mkw 0x40db04bbc02dec90 0xa40db04bbc02dec9 0x807f003fc00ffc0c 0x0807f003fc00ffc0

def z396 : W := mkw 0x30500012300d8090 0x030500012300d809 0xf078c03e380fe3fb 0xef078c03e380fe3f

def z397 : W := mkw 0xff75ef3f058b15b1 0x5ff75ef3f058b15b 0xee67ce3e278f1ff7 0xfee67ce3e278f1ff

def z398 : W := mkw 0xff74f91f780da2d1 0x9ff74f91f780da2d 0xfe78f03ff80fe3fb 0xefe78f03ff80fe3f

def z399 : W := mkw 0x028b5ef0ccb86fa0 0x2028b5ef0ccb86fa 0xff9ffff1fff8ffff 0xfff9ffff1fff8fff

def z400 : W := mkw 0x0900014002500004 0x1090001400250000 0x018001c000700000 0x0018001c00070000

def z401 : W := mkw 0x7050a00900000000 0x07050a0090000000 0x10183001c0000000 0x010183001c000000

def z402 : W := mkw 0x4625efbf858b15b1 0x54625efbf858b15b 0xee67ffffe78f1ff7 0xfee67ffffe78f1ff

def z403 : W := mkw 0x008b04a080000000 0x0008b04a08000000 0x01870fc000000000 0x101870fc00000000

def z404 : W := mkw 0xffffffbffd8fb7f1 0xdffffffbffd8fb7f 0xffffffffff8fffff 0xfffffffffff8ffff

def z405 : W := mkw 0xfdfe001b736ff892 0x8fdfe001b736ff89 0xbfff003ffffffc0c 0xfbfff003ffffffc0

def z406 : W := mkw 0x0000000030048000 0x0000000003004800 0x00000000380fe008 0x200000000380fe00

def z407 : W := mkw 0x3b00e90032400000 0x13b00e9003240000 0x7f80ffc03ff00000 0xf7f80ffc03ff0000

def z408 : W := mkw 0xfdfea00b3367d852 0x8fdfea00b3367d85 0xbfffc00e3ffffc7d 0xfbfffc00e3ffffc7

def z409 : W := mkw 0xff74e90f01831031 0x5ff74e90f0183103 0x2e60c00e23870071 0x42e60c00e2387007

def z410 : W := mkw 0x008b14b0c8286e80 0x2008b14b0c8286e8 0xd01f3031d808ff8e 0xad01f3031d808ff8

def z411 : W := mkw 0x7050b00b7805a250 0x87050b00b7805a25 0x3078f00ff807e079 0x43078f00ff807e07

def z412 : W := mkw 0x000012127d8fb7f0 0xc000012127d8fb7f 0x000000003f8fffff 0x2000000003f8ffff

def z413 : W := mkw 0x008b06f084384d80 0x2008b06f084384d8 0xc1870ff004781f86 0xbc1870ff004781f8

def z414 : W := mkw 0x0000000201831030 0x4000000020183103 0x0000000023870071 0x0000000002387007

def z415 : W := mkw 0xffffedad80000001 0x1ffffedad8000000 0x2fe7cfce00000000 0x52fe7cfce0000000

def z416 : W := mkw 0x06af5ef4cdba7fa0 0x606af5ef4cdba7fa 0xdf9f3ff1dff8ff8e 0xbdf9f3ff1dff8ff8

def z417 : W := mkw 0x04240012010b1090 0x004240012010b109 0xee67c03e278f1ff7 0xfee67c03e278f1ff

def z418 : W := mkw 0x3b00fb403ff6db66 0x13b00fb403ff6db6 0x7f80ffc03fffffff 0xf7f80ffc03ffffff

def z419 : W := mkw 0xffffefbd84080581 0x1ffffefbd8408058 0xffffffffc4081f86 0xfffffffffc4081f8

def z420 : W := mkw 0x04250636050b1590 0x404250636050b159 0xc0670e3e040f1f86 0xbc0670e3e040f1f8

def z421 : W := mkw 0xf9dab01b7a6dead2 0x8f9dab01b7a6dead 0xf1f8f03ff87fe3fb 0xef1f8f03ff87fe3f

def z422 : W := mkw 0x06254c2401021000 0x006254c240102100 0xee67ce3e278f1c04 0xfee67ce3e278f1c0

def z423 : W := mkw 0xfffee98d80000001 0x1fffee98d8000000 0x3ff8f1cfc0000000 0x43ff8f1cfc000000

def z424 : W := mkw 0xbfff4e36058b15b0 0x4bfff4e36058b15b 0xffffce3e278f1ff7 0xfffffce3e278f1ff

def z425 : W := mkw 0x3b01ff703ed807e4 0x13b01ff703ed807e 0xff87fff03ff81ff7 0xfff87fff03ff81ff

def z426 : W := mkw 0x4050000b00058010 0x84050000b0005801 0x0060000e00070000 0x00060000e0007000

def z427 : W := mkw 0x008b04b0c0286c80 0x2008b04b0c0286c8 0x919f0031dc78fc0c 0xb919f0031dc78fc0

def z428 : W := mkw 0x06254e2405821520 0x406254e240582152 0xee67ce3e07801c04 0xdee67ce3e07801c0

def z429 : W := mkw 0xffffedadb3469003 0x1ffffedadb346900 0xffffffffe3870000 0xdffffffffe387000

def z430 : W := mkw 0x06254c2601831030 0x406254c260183103 0xee67ce3e23870071 0xdee67ce3e2387007

def z431 : W := mkw 0x008b16e08c304f00 0x2008b16e08c304f0 0x51873fc01c701f86 0xb51873fc01c701f8

def z432 : W := mkw 0x0000104008100200 0x0000010400810020 0x118031c018700000 0x0118031c01870000

def z433 : W := mkw 0x0b00490000000000 0x10b0049000000000 0x0f800fc000000000 0x10f800fc00000000

def z434 : W := mkw 0xffffefed84304d01 0x3ffffefed84304d0 0xffffffffc4701c04 0xdffffffffc4701c0

def z435 : W := mkw 0x0f254f6407d21524 0x50f254f6407d2152 0x0f870fc007f01c04 0x10f870fc007f01c0

def z436 : W := mkw 0xffffedad80000001 0x1ffffedad8000000 0x1f9f3fc1c0000000 0x11f9f3fc1c000000

def z437 : W := mkw 0x04250436010b1490 0x404250436010b149 0xe067c03e200f1ff7 0xee067c03e200f1ff

def z438 : W := mkw 0x000104a080000000 0x0000104a08000000 0x40003ff1c0000000 0x040003ff1c000000

def z439 : W := mkw 0x06255ef6cd9b37b0 0x606255ef6cd9b37b 0xee67ffffe78f1ff7 0xfee67ffffe78f1ff

def z440 : W := mkw 0x3f24e90633c31074 0x53f24e90633c3107 0x2e60c00e23870071 0x42e60c00e2387007

def z441 : W := mkw 0xb9da000000000000 0x0b9da00000000000 0x1198000000000000 0x0119800000000000

def z442 : W := mkw 0xfffffdadb8000241 0x1fffffdadb800024 0xfffffffff80003f3 0xffffffffff80003f

def z443 : W := mkw 0xf4ffa4ad80000001 0x0f4ffa4ad8000000 0xf07ff03fc0000000 0xcf07ff03fc000000

def z444 : W := mkw 0x7050a01b300d80d0 0x87050a01b300d80d 0xe060c03e200f03f3 0xee060c03e200f03f

def z445 : W := mkw 0x428bfffdcc386f81 0x3428bfffdcc386f8 0xd19fffffdc78ff8e 0xbd19fffffdc78ff8

def z446 : W := mkw 0xbdfe10c0fb76fa02 0x2bdfe10c0fb76fa0 0xbfff31c1fffffc0c 0xfbfff31c1fffffc0

def z447 : W := mkw 0xff75ed2d00000001 0x1ff75ed2d0000000 0xee67ce3e00000000 0xdee67ce3e0000000

def z448 : W := mkw 0x7050b00b38058250 0x87050b00b3805825 0x7060f00e380703f3 0xe7060f00e380703f

def z449 : W := mkw 0x3b00e90000000000 0x13b00e9000000000 0x2e00c00000000000 0x42e00c0000000000

def z450 : W := mkw 0x3474000031069000 0x0347400003106900 0xbe7f00003f8ffc0c 0xfbe7f00003f8ffc0

def z451 : W := mkw 0x8474000001069002 0x0847400000106900 0x0060000000070000 0x0006000000007000

def z452 : W := mkw 0x7b50fb4b3ed58374 0x97b50fb4b3ed5837 0x7fe0ffce3ff703f3 0xf7fe0ffce3ff703f

def z453 : W := mkw 0xffffffed8c900365 0x1ffffffed8c90036 0xffffffffc00003f3 0xdffffffffc00003f

def z454 : W := mkw 0xff74e90d00000001 0x1ff74e90d0000000 0xfe78f03fc0000000 0xcfe78f03fc000000

def z455 : W := mkw 0xff74fb4d3ed00365 0x1ff74fb4d3ed0036 0x7fe0ffce3ff003f3 0xf7fe0ffce3ff003f

def z456 : W := mkw 0x30501012780da2d0 0x830501012780da2d 0xb0780000380fe3fb 0xeb0780000380fe3f

def z457 : W := mkw 0xfffffdbfc80922d1 0x9fffffdbfc80922d 0xffffffffc00003f3 0xdffffffffc00003f

def z458 : W := mkw 0x4001b6fbcc1927d0 0xa4001b6fbcc1927d 0x4000ffffc00003f3 0x04000ffffc00003f

def z459 : W := mkw 0x80da00000024c802 0x080da00000024c80 0x001800000000e008 0x0001800000000e00

def z460 : W := mkw 0xbdfe00003264c802 0x0bdfe00003264c80 0xbfff00001870e008 0xdbfff00001870e00

def z461 : W := mkw 0xbdfe00000126d802 0x0bdfe00000126d80 0xbfff0000000ffc0c 0xdbfff0000000ffc0

def z462 : W := mkw 0xbdfe000033469002 0x0bdfe00003346900 0xbfff000023870000 0xdbfff00002387000

def z463 : W := mkw 0x04af16f6cd3b7f90 0x604af16f6cd3b7f9 0xd1ff3fffdc7fff8e 0xbd1ff3fffdc7fff8

def z464 : W := mkw 0xbfff4c2400000000 0x0bfff4c240000000 0xffffce3e00000000 0xdffffce3e0000000

def z465 : W := mkw 0xbfff4da4b366d803 0x1bfff4da4b366d80 0xbfff0fc03ffffc0c 0xfbfff0fc03ffffc0

def z466 : W := mkw 0x0624480601831030 0x4062448060183103 0xae67c00e278f1c75 0xfae67c00e278f1c7

def z467 : W := mkw 0x0000000200010010 0x0000000020001001 0x2060c00e20070071 0x42060c00e2007007

def z468 : W := mkw 0x3b8beda080000000 0x13b8beda08000000 0xff9ffff1c0000000 0xdff9ffff1c000000

def z469 : W := mkw 0x008b063004284d80 0x0008b063004284d8 0xd19f0e301c78ff8e 0xbd19f0e301c78ff8

def z470 : W := mkw 0x0424000000000000 0x0042400000000000 0xae67000000000000 0xdae6700000000000

def z471 : W := mkw 0xbbdafb403ef4cb66 0x1bbdafb403ef4cb6 0x7f98ffc03ff0e3fb 0xf7f98ffc03ff0e3f

def z472 : W := mkw 0xffffefbf848905b1 0x5ffffefbf848905b 0xffffffffc00003f3 0xdffffffffc00003f

def z473 : W := mkw 0x7050b0097804a240 0x87050b0097804a24 0xf078f03fd800e008 0xcf078f03fd800e00

def z474 : W := mkw 0x06af4ef685bb5db0 0x606af4ef685bb5db 0xefe7cffe27ff1ff7 0xfefe7cffe27ff1ff

def z475 : W := mkw 0x3b004a0036c00120 0x03b004a0036c0012 0x7f80ce003ff003f3 0xf7f80ce003ff003f

def z476 : W := mkw 0x0b005b400ed00324 0x10b005b400ed0032 0x5f803fc01ff00382 0xb5f803fc01ff0038

def z477 : W := mkw 0xbd74000000000000 0x0bd7400000000000 0x2e60000000000000 0x42e6000000000000

def z478 : W := mkw 0x3900a10000000000 0x13900a1000000000 0x118031c000000000 0x0118031c00000000

def z479 : W := mkw 0x06244a0005821120 0x006244a000582112 0xee67ce00278f1ff7 0xfee67ce00278f1ff

def z480 : W := mkw 0x7050b01b780da2d0 0x87050b01b780da2d 0x6060f03fe00703f3 0x46060f03fe00703f

def z481 : W := mkw 0x7050b01b780da2d0 0x87050b01b780da2d 0x9078303fd80fe008 0x09078303fd80fe00

def z482 : W := mkw 0x4050001b400da090 0x84050001b400da09 0xe078c03fe00fe3fb 0xee078c03fe00fe3f

def z483 : W := mkw 0x0201ff760c9907f4 0x50201ff760c9907f 0x4000fffe000003f3 0x04000fffe000003f

def z484 : W := mkw 0xcfff4dad80000001 0x1cfff4dad8000000 0x8fff0fffc0000000 0x18fff0fffc000000

def z485 : W := mkw 0x000012507ef86fe4 0x2000012507ef86fe 0x000000003ff8ffff 0x2000000003ff8fff

def z486 : W := mkw 0xbdfe12507f7eff82 0x2bdfe12507f7eff8 0xbfff00003fffff8e 0xfbfff00003fffff8

def z487 : W := mkw 0x02014e36048905b0 0x402014e36048905b 0x6e00ce3e278003f3 0xf6e00ce3e278003f

def z488 : W := mkw 0x0624480400000000 0x0062448040000000 0x2e60c00e00000000 0x42e60c00e0000000

def z489 : W := mkw 0x3900b1403a500244 0x13900b1403a50024 0x3f8031c03ff00000 0xf3f8031c03ff0000

def z490 : W := mkw 0x7950b1497a54a244 0x97950b1497a54a24 0x119831c1d870e008 0x0119831c1d870e00

def z491 : W := mkw 0x06254e2605831530 0x406254e260583153 0x2e67ce0e27871c75 0x52e67ce0e27871c7

def z492 : W := mkw 0xbdff16f0cc386f80 0x2bdff16f0cc386f8 0xffff3ff1dc78ff8e 0xfffff3ff1dc78ff8

def z493 : W := mkw 0xbdfe00003366d802 0x0bdfe00003366d80 0xae7f0000238ffc0c 0x4ae7f0000238ffc0

def z494 : W := mkw 0x7475b43f790fb6d0 0xc7475b43f790fb6d 0xf07ff03ff80fffff 0xef07ff03ff80ffff

def z495 : W := mkw 0x0000b14008100244 0x10000b1400810024 0x000031c000000000 0x0000031c00000000

def z496 : W := mkw 0x4000b01b480922d0 0x84000b01b480922d 0xe060f03fe00f03f3 0xee060f03fe00f03f

def z497 : W := mkw 0x84fe00000126d802 0x084fe00000126d80 0x91ff00001c7ffc0c 0xb91ff00001c7ffc0

def z498 : W := mkw 0x3900b1403a500244 0x13900b1403a50024 0x7180f1c0387003f3 0xe7180f1c0387003f

def z499 : W := mkw 0xfdfeb01b780da2d0 0x8fdfeb01b780da2d 0xfffff03ff80fe3fb 0xffffff03ff80fe3f

def z500 : W := mkw 0xbffe480633e7d832 0x4bffe480633e7d83 0xbfffc00e3ffffc7d 0xfbfffc00e3ffffc7

def z501 : W := mkw 0x3900000032400000 0x0390000003240000 0x2e00000023800000 0x42e0000002380000

def z502 : W := mkw 0x4000a00b00010050 0x84000a00b0001005 0x0000c00e00000071 0x00000c00e0000007

def z503 : W := mkw 0x000010403a500244 0x0000010403a50024 0x0000000018700000 0x0000000001870000

def z504 : W := mkw 0xfbdae98980000001 0x1fbdae9898000000 0x7f98ffc1c0000000 0xd7f98ffc1c000000

def z505 : W := mkw 0x028b5ef6ccb96fb0 0x6028b5ef6ccb96fb 0xd19fffffdc78ffff 0xbd19fffffdc78fff

def z506 : W := mkw 0xb950000032448002 0x0b95000003244800 0x0000000000000000 0x0000000000000000

def z507 : W := mkw 0xf9dab19bf80da2d1 0x9f9dab19bf80da2d 0xf1f8f1fff80fe3fb 0xef1f8f1fff80fe3f

def z508 : W := mkw 0x0200e90000000000 0x10200e9000000000 0x4000ffc000000000 0x04000ffc00000000

def z509 : W := mkw 0xc4ff04bf810b1491 0x4c4ff04bf810b149 0x807f003fc00f1c04 0x0807f003fc00f1c0

def z510 : W := mkw 0xb9dab1403a74ca46 0x1b9dab1403a74ca4 0x119831c01870e008 0x0119831c01870e00

def z511 : W := mkw 0x008a12504c386f80 0x2008a12504c386f8 0x919f00001c78ff8e 0xb919f00001c78ff8

def z512 : W := mkw 0x7675fc3f780da2d0 0x87675fc3f780da2d 0xfe7ffe3ff80fe3fb 0xffe7ffe3ff80fe3f

def z513 : W := mkw 0x8faf4fa485821521 0x58faf4fa48582152 0x0f870fc007801c04 0x10f870fc007801c0

def z514 : W := mkw 0x84ff16f0cd3eff82 0x284ff16f0cd3eff8 0xd1ff3ff1dc7fff8e 0xbd1ff3ff1dc7fff8

def z515 : W := mkw 0x4000a00900000000 0x04000a0090000000 0x4000f03fc0000000 0x04000f03fc000000

def z516 : W := mkw 0xffffffffcdbb7fb1 0x7ffffffffcdbb7fb 0xffffffffffffffff 0xffffffffffffffff

def z517 : W := mkw 0x3b8bffe0bef04f64 0x33b8bffe0bef04f6 0x7f87ffc03ff01ff7 0xf7f87ffc03ff01ff

def z518 : W := mkw 0x398b16f0fe786f80 0x2398b16f0fe786f8 0xff9f3ff1fff8ff8e 0xfff9f3ff1fff8ff8

def z519 : W := mkw 0x000012523fdb17f4 0x4000012523fdb17f 0x000000003fff1ff7 0x2000000003fff1ff

def z520 : W := mkw 0x042400003366d802 0x0042400003366d80 0xae6700003ffffc0c 0xfae6700003ffffc0

def z521 : W := mkw 0xff74e90f30058051 0x9ff74e90f3005805 0x2e60c00e20070071 0x42e60c00e2007007

def z522 : W := mkw 0x3b00f90038000240 0x13b00f9003800024 0x7f80ffc0380003f3 0xf7f80ffc0380003f

def z523 : W := mkw 0x008a008080000000 0x0008a00808000000 0x119831c1c0000000 0x0119831c1c000000

def z524 : W := mkw 0xbdff04a0b366d802 0x0bdff04a0b366d80 0xffff3ff1fffffc0c 0xfffff3ff1fffffc0

def z525 : W := mkw 0xbfff4e2437e6dd22 0x4bfff4e2437e6dd2 0xbfff0e003ffffc0c 0xfbfff0e003ffffc0

def z526 : W := mkw 0xbfaefb403ff25b66 0x1bfaefb403ff25b6 0x7f87ffc03ff01ff7 0xf7f87ffc03ff01ff

def z527 : W := mkw 0x06af4ca480000000 0x006af4ca48000000 0xffffffffc0000000 0xdffffffffc000000

def z528 : W := mkw 0x8daf06e087725d02 0x28daf06e087725d0 0x0f870fc007f01c04 0x10f870fc007f01c0

def z529 : W := mkw 0x0000024006d00124 0x00000024006d0012 0x0000000007f00000 0x00000000007f0000

def z530 : W := mkw 0xffffedad80000001 0x1ffffedad8000000 0xae7fc03fc0000000 0x4ae7fc03fc000000

def z531 : W := mkw 0x4200fb5b4c9923f4 0x94200fb5b4c9923f 0x4000ffffc00003f3 0x04000ffffc00003f

def z532 : W := mkw 0x7050001b700da090 0x87050001b700da09 0xb078003ff80fe008 0xeb078003ff80fe00

def z533 : W := mkw 0x3b00eb0036c00164 0x13b00eb0036c0016 0x6e00ce00278003f3 0xf6e00ce00278003f

def z534 : W := mkw 0xbdfe000000204800 0x0bdfe00000020480 0xbfff00001c78fc0c 0xfbfff00001c78fc0

def z535 : W := mkw 0xbdfe000003625802 0x0bdfe00000362580 0xbfff000007f01c04 0xdbfff000007f01c0

def z536 : W := mkw 0x008b14b0c8082280 0x0008b14b0c808228 0xd19f3ff1d808e38a 0xbd19f3ff1d808e38

def z537 : W := mkw 0x7950b15b7a5da2d4 0x97950b15b7a5da2d 0xf1f8f1fff87fe3fb 0xef1f8f1fff87fe3f

def z538 : W := mkw 0x7675ec2d00000000 0x07675ec2d0000000 0xfe7ffe3fc0000000 0xdfe7ffe3fc000000

def z539 : W := mkw 0x84fe00003366d802 0x084fe00003366d80 0x807f00003ffffc0c 0x2807f00003ffffc0

def z540 : W := mkw 0x7050a00930048040 0x87050a0093004804 0x0000000000000000 0x0000000000000000

def z541 : W := mkw 0x3b00fb403ed00364 0x13b00fb403ed0036 0x1f803fc01ff00000 0x11f803fc01ff0000

def z542 : W := mkw 0xbdfe0012336fd892 0x0bdfe0012336fd89 0xffffc03e3fffffff 0xfffffc03e3ffffff

def z543 : W := mkw 0x3f24fb403fd21364 0x13f24fb403fd2136 0xffe7ffc03fff1ff7 0xfffe7ffc03fff1ff

def z544 : W := mkw 0x000010c0c8102200 0x2000010c0c810220 0x000031c1c0000000 0x0000031c1c000000

def z545 : W := mkw 0x0425042400000000 0x0042504240000000 0x8067003e00000000 0x08067003e0000000

def z546 : W := mkw 0x7251fdbff80da2d1 0x97251fdbff80da2d 0xf078fffff80fe3fb 0xef078fffff80fe3f

def z547 : W := mkw 0x7674f81f798fb2f0 0xc7674f81f798fb2f 0xfe78f03ffb8fe3fb 0xefe78f03ffb8fe3f

def z548 : W := mkw 0xf9daa18980000001 0x1f9daa1898000000 0xf1f8f1ffc0000000 0xcf1f8f1ffc000000

def z549 : W := mkw 0xcfafedad80000001 0x1cfafedad8000000 0x4f87ffffc0000000 0x14f87ffffc000000

def z550 : W := mkw 0x3b00fb403ed00364 0x13b00fb403ed0036 0x5180ffc0187003f3 0x05180ffc0187003f

def z551 : W := mkw 0x390012403ed00364 0x0390012403ed0036 0x3f8000003ff003f3 0xf3f8000003ff003f

def z552 : W := mkw 0x0425042401021400 0x4042504240102140 0x0007000000001c04 0x00007000000001c0

def z553 : W := mkw 0xffffefed86d00125 0x1ffffefed86d0012 0xffffffffc7f00000 0xdffffffffc7f0000

def z554 : W := mkw 0xbffee90000000000 0x1bffee9000000000 0xffffffc000000000 0xdffffffc00000000

def z555 : W := mkw 0x4201ffed8c900365 0x14201ffed8c90036 0x4000ffffc00003f3 0x04000ffffc00003f

def z556 : W := mkw 0xfffffffdcc182781 0x3fffffffdcc18278 0xffffffffc0000382 0xdffffffffc000038

def z557 : W := mkw 0x3000b012780da2d0 0x83000b012780da2d 0x7000f000380fe3fb 0xe7000f000380fe3f

def z558 : W := mkw 0xf4feb01b792ffad2 0x8f4feb01b792ffad 0xf07ff03ff80fffff 0xef07ff03ff80ffff

def z559 : W := mkw 0xc6ff4ebf858b15b1 0x4c6ff4ebf858b15b 0xee7fce3fe78f1ff7 0xfee7fce3fe78f1ff

def z560 : W := mkw 0xffffedaf81831031 0x5ffffedaf8183103 0xffffffffe3870071 0xdffffffffe387007

def z561 : W := mkw 0x0201fff0cc9827e4 0x30201fff0cc9827e 0x4000fff1c00003f3 0x04000fff1c00003f

def z562 : W := mkw 0x000012403ff6db66 0x0000012403ff6db6 0x000000003fffffff 0x2000000003ffffff

def z563 : W := mkw 0xbdff0630376edd82 0x0bdff0630376edd8 0xffff0e303fffff8e 0xfffff0e303fffff8

def z564 : W := mkw 0xc4ff04bdc0286c81 0x2c4ff04bdc0286c8 0x807f003fc008fc0c 0x0807f003fc008fc0

def z565 : W := mkw 0x3900b3403ed00364 0x13900b3403ed0036 0x118031c03ff003f3 0x2118031c03ff003f

def z566 : W := mkw 0x3b8bfff0cc386f80 0x33b8bfff0cc386f8 0xff9ffff1dc78ff8e 0xfff9ffff1dc78ff8

def z567 : W := mkw 0x0000000003625802 0x0000000000362580 0x0000000007f01c04 0x00000000007f01c0

def z568 : W := mkw 0xb9db16f0fe7cef82 0x2b9db16f0fe7cef8 0xd19f3ff1dc78ff8e 0xbd19f3ff1dc78ff8

def z569 : W := mkw 0xfdff04ad80000001 0x0fdff04ad8000000 0xbfff003fc0000000 0xdbfff003fc000000

def z570 : W := mkw 0x3900b3403e500344 0x13900b3403e50034 0x51803fc01c700382 0xb51803fc01c70038

def z571 : W := mkw 0x7050b01b7b6ffad2 0x87050b01b7b6ffad 0xf078f03fffffffff 0xef078f03ffffffff

def z572 : W := mkw 0x8d24000003421002 0x08d2400000342100 0x0e00000003800000 0x00e0000000380000

def z573 : W := mkw 0x008b06b0c4286d80 0x2008b06b0c4286d8 0xc01f0e31c408ff8e 0xbc01f0e31c408ff8

def z574 : W := mkw 0x7b50e90b32c58074 0x97b50e90b32c5807 0x2e60c00e23870071 0x42e60c00e2387007

def z575 : W := mkw 0x0000001040082080 0x0000000104008208 0x80180031c008e008 0x080180031c008e00

def z576 : W := mkw 0x36754e36358f95b0 0x436754e36358f95b 0xfe7fce3e3f8fffff 0xffe7fce3e3f8ffff

def z577 : W := mkw 0xbdfe10127b6ffad2 0x8bdfe10127b6ffad 0xbfff00003fffffff 0xfbfff00003ffffff

def z578 : W := mkw 0x0424000001021000 0x0042400000102100 0x2e60000023870000 0x42e6000002387000

def z579 : W := mkw 0x000012400c100300 0x0000012400c10030 0x40003fc000000382 0x040003fc00000038

def z580 : W := mkw 0xbdff06e0b776dd02 0x2bdff06e0b776dd0 0xbfff0fc03ffffc0c 0xfbfff0fc03ffffc0

def z581 : W := mkw 0x06254e34058a15a0 0x406254e34058a15a 0xce070e3007881f86 0xbce070e3007881f8

def z582 : W := mkw 0x30db16f0fc3cef80 0x230db16f0fc3cef8 0xf1ff3ff1fc7fff8e 0xff1ff3ff1fc7fff8

def z583 : W := mkw 0x0f254f7607db15b4 0x50f254f7607db15b 0xefe7cffe27ff1ff7 0xfefe7cffe27ff1ff

def z584 : W := mkw 0x70dab0c9f834ea40 0xa70dab0c9f834ea4 0x119831c1d870e008 0x0119831c1d870e00

def z585 : W := mkw 0x06244a0605831130 0x406244a060583113 0x6e60ce0e278703f3 0xf6e60ce0e278703f

def z586 : W := mkw 0xfffffdbdc8082281 0x1fffffdbdc808228 0xffffffffd808e38a 0xfffffffffd808e38

def z587 : W := mkw 0x3b01fff0fed827e4 0x33b01fff0fed827e 0x7f80fff1fff003f3 0xf7f80fff1fff003f

def z588 : W := mkw 0x70dbb4bbf80da2d0 0x870dbb4bbf80da2d 0xf1fffffff80fe3fb 0xff1fffffff80fe3f

def z589 : W := mkw 0x0000100048002200 0x0000010004800220 0x10183001d800e008 0x010183001d800e00

def z590 : W := mkw 0x06af4eb6858b15b0 0x406af4eb6858b15b 0xffffffffe78f1ff7 0xfffffffffe78f1ff

def z591 : W := mkw 0xc6ff4cad80000001 0x0c6ff4cad8000000 0xee7fce3fc0000000 0xdee7fce3fc000000

def z592 : W := mkw 0x0000000000000000 0x0000000000000000 0xe060c03e00000000 0xce060c03e0000000

def z593 : W := mkw 0x028bfff0ccb86fe4 0x3028bfff0ccb86fe 0xd19ffff1dc78ffff 0xbd19ffff1dc78fff

def z594 : W := mkw 0x7b00fb5b7ed923f4 0x97b00fb5b7ed923f 0x7f80fffffff003f3 0xf7f80fffffff003f

def z595 : W := mkw 0x0000024004100100 0x0000002400410010 0x01800fc004700000 0x101800fc00470000

def z596 : W := mkw 0x000012507f7eff82 0x2000012507f7eff8 0x000000003fffff8e 0x2000000003fffff8

def z597 : W := mkw 0x008b16f2cdbb7fb0 0x6008b16f2cdbb7fb 0xd19f3ff1ffffffff 0xbd19f3ff1fffffff

def z598 : W := mkw 0x000000000126d802 0x0000000000126d80 0x00000000000ffc0c 0x000000000000ffc0

def z599 : W := mkw 0x000012504c386f80 0x2000012504c386f8 0xd0183031dc78ff8e 0xad0183031dc78ff8

def z600 : W := mkw 0x06254e36058b15b0 0x406254e36058b15b 0x6e60ce3e238703f3 0x46e60ce3e238703f

def z601 : W := mkw 0x3b8afb403ef04b64 0x13b8afb403ef04b6 0xff9fffc03ff8ffff 0xfff9fffc03ff8fff

def z602 : W := mkw 0x3200fb403c900364 0x13200fb403c90036 0x7000ffc0380003f3 0xe7000ffc0380003f

def z603 : W := mkw 0x0000100038000240 0x0000010003800024 0x00000000380003f3 0x200000000380003f

def z604 : W := mkw 0x7051b63b7c0da7d0 0x87051b63b7c0da7d 0xf07ffe3ffc0fffff 0xff07ffe3ffc0ffff

def z605 : W := mkw 0xfffffdedc8306a01 0x3fffffdedc8306a0 0xffffffffd870e008 0xdffffffffd870e00

def z606 : W := mkw 0x3b01ff763ed907f4 0x53b01ff763ed907f 0x7f80fffe3ff003f3 0xf7f80fffe3ff003f

def z607 : W := mkw 0x3050b00038048240 0x03050b0003804824 0xf078f000380fe3fb 0xef078f000380fe3f

def z608 : W := mkw 0x398a000032604800 0x0398a00003260480 0xbf9f00003ff8fc0c 0xfbf9f00003ff8fc0

def z609 : W := mkw 0x0000000000000000 0x0000000000000000 0xd0183031c0000000 0x8d0183031c000000

def z610 : W := mkw 0xbf74e90033c69066 0x1bf74e90033c6906 0x2e60c00023870071 0x42e60c0002387007

def z611 : W := mkw 0xbdfe000030048000 0x0bdfe00003004800 0xbfff0000380fe008 0xfbfff0000380fe00

def z612 : W := mkw 0xc474000d00000001 0x0c474000d0000000 0x0060000e00000000 0x00060000e0000000

def z613 : W := mkw 0x3f25ef36058b15b0 0x53f25ef36058b15b 0xffe7fffe278f1ff7 0xfffe7fffe278f1ff

def z614 : W := mkw 0x00000212058b15b0 0x400000212058b15b 0xe060c03e278f1ff7 0xee060c03e278f1ff

def z615 : W := mkw 0xb9da10c0fa74ea02 0x2b9da10c0fa74ea0 0x119831c1d870e008 0x0119831c1d870e00

def z616 : W := mkw 0x3b00e90032c00064 0x13b00e90032c0006 0x7f80ffc023800071 0xd7f80ffc02380007

def z617 : W := mkw 0x3900000000000000 0x0390000000000000 0x3f80000000000000 0xd3f8000000000000

def z618 : W := mkw 0x3b00f9403ad00264 0x13b00f9403ad0026 0x3f80f1c03bf00071 0x43f80f1c03bf0007

def z619 : W := mkw 0xfffffffffc3defd1 0xbfffffffffc3defd 0xfffffffffc7fffff 0xffffffffffc7ffff

def z620 : W := mkw 0x02014e36048905b0 0x402014e36048905b 0xc007ce3e04081ff7 0xbc007ce3e04081ff

def z621 : W := mkw 0x06254c36018b14b0 0x406254c36018b14b 0xae67c03e238f1c75 0x4ae67c03e238f1c7

def z622 : W := mkw 0x0000000000000000 0x0000000000000000 0x2e00000027800000 0xf2e0000002780000

def z623 : W := mkw 0xf9dab189f804a241 0x9f9dab189f804a24 0x119831c1d800e008 0x0119831c1d800e00

def z624 : W := mkw 0x0000020005821520 0x4000002000582152 0x0000000007801c04 0x00000000007801c0

def z625 : W := mkw 0x7050b0097804a240 0x87050b0097804a24 0xb0783001f80fe008 0xeb0783001f80fe00

def z626 : W := mkw 0x3b00fb523fdb17f4 0x53b00fb523fdb17f 0x7f80ffc03fff1ff7 0xf7f80ffc03fff1ff

def z627 : W := mkw 0xf950a10900000001 0x1f950a1090000000 0x0000000000000000 0x0000000000000000

def z628 : W := mkw 0x3b00f9403a500244 0x13b00f9403a50024 0x7f80ffc018700000 0xd7f80ffc01870000

def z629 : W := mkw 0x008b16f2fc3defd0 0xa008b16f2fc3defd 0xd19f3ff1fc7fffff 0xbd19f3ff1fc7ffff

def z630 : W := mkw 0x0000024004304d00 0x20000024004304d0 0x0000000004701c04 0x00000000004701c0

def z631 : W := mkw 0x0000020004800120 0x0000002000480012 0x00000000278003f3 0x200000000278003f

def z632 : W := mkw 0x8dfe00000366d802 0x08dfe00000366d80 0x8fff000007fffc0c 0x18fff000007fffc0

def z633 : W := mkw 0x0200480000800020 0x0020048000080002 0x2e00c00023800071 0x42e00c0002380007

def z634 : W := mkw 0x000012403ed00364 0x0000012403ed0036 0x51803fc03ff003f3 0xb51803fc03ff003f

def z635 : W := mkw 0x000012400c100300 0x0000012400c10030 0x000000001c700382 0x2000000001c70038

def z636 : W := mkw 0x06255e364d8b37b0 0x406255e364d8b37b 0xfe7ffe3fff8fffff 0xffe7ffe3fff8ffff

def z637 : W := mkw 0x06254e36048905b0 0x406254e36048905b 0xee67ce3e000003f3 0xdee67ce3e000003f

def z638 : W := mkw 0x3000a00030000040 0x03000a0003000004 0x2000c00020000071 0x42000c0002000007

def z639 : W := mkw 0x7050b01948082280 0x07050b0194808228 0xf078f03fd808e38a 0xef078f03fd808e38

def z640 : W := mkw 0x000116704c386f80 0x2000116704c386f8 0xc0070e301c78ff8e 0xbc0070e301c78ff8

def z641 : W := mkw 0x008b16f0fef86fe4 0x2008b16f0fef86fe 0xd19f3ff1fff8ffff 0xbd19f3ff1fff8fff

def z642 : W := mkw 0x7050b21b7d8fb7f0 0xc7050b21b7d8fb7f 0xf078f03fff8fffff 0xef078f03fff8ffff

def z643 : W := mkw 0x7bdbfffbfefdeff4 0xb7bdbfffbfefdeff 0xffffffffffffffff 0xffffffffffffffff

def z644 : W := mkw 0x0000000032c00064 0x00000000032c0006 0x0000000023800071 0x0000000002380007

def z645 : W := mkw 0x84ff04b0c12efc82 0x284ff04b0c12efc8 0x807f0031c00ffc0c 0x0807f0031c00ffc0

def z646 : W := mkw 0xfd74b01b7b4fb2d2 0x8fd74b01b7b4fb2d 0xfe78f03ffb8fe3fb 0xefe78f03ffb8fe3f

def z647 : W := mkw 0x8faf4e2407e25d22 0x48faf4e2407e25d2 0x0f870e0007f01c04 0x10f870e0007f01c0

def z648 : W := mkw 0xb9da00003366d802 0x0b9da00003366d80 0x119800003ffffc0c 0x2119800003ffffc0

def z649 : W := mkw 0x02004a12048901b0 0x002004a12048901b 0xee60ce3e278f03f3 0xfee60ce3e278f03f

def z650 : W := mkw 0x06255e763fdb17f4 0x406255e763fdb17f 0xee67ce3e3fff1ff7 0xfee67ce3e3fff1ff

def z651 : W := mkw 0x8daf16f0cf7a7f82 0x28daf16f0cf7a7f8 0xdf9f3ff1dff8ff8e 0xbdf9f3ff1dff8ff8

def z652 : W := mkw 0x0001042000000000 0x0000104200000000 0xc0070e3000000000 0x9c0070e300000000

def z653 : W := mkw 0xbd74000033469002 0x0bd7400003346900 0x3fe000003ff70000 0xf3fe000003ff7000

def z654 : W := mkw 0x3b00eb4036d00164 0x13b00eb4036d0016 0x2f80cfc027f00071 0x52f80cfc027f0007

def z655 : W := mkw 0x7050b25b7c1da3d0 0x87050b25b7c1da3d 0xf1f8fffffc7fe3fb 0xff1f8fffffc7fe3f

def z656 : W := mkw 0x7051b6fbfc1da7d0 0xa7051b6fbfc1da7d 0xf078fffff80fe3fb 0xef078fffff80fe3f

def z657 : W := mkw 0x06254e36058b15b0 0x406254e36058b15b 0x0e070e00278f1ff7 0x30e070e00278f1ff

def z658 : W := mkw 0x0200fb400c900364 0x10200fb400c90036 0x6e00ffc0278003f3 0xf6e00ffc0278003f

def z659 : W := mkw 0xbffffff0fffeffe6 0x3bffffff0fffeffe 0xfffffff1ffffffff 0xffffffff1fffffff

def z660 : W := mkw 0x308bb6f0fc386fc0 0x2308bb6f0fc386fc 0xf19ffff1fc78ffff 0xff19ffff1fc78fff

def z661 : W := mkw 0x4000001b40092090 0x84000001b4009209 0x0000003fc0000000 0x00000003fc000000

def z662 : W := mkw 0xfffffffdfef86fe5 0x3fffffffdfef86fe 0xfffffffffff8ffff 0xffffffffffff8fff

def z663 : W := mkw 0xb9da00003264c802 0x0b9da00003264c80 0x3f9800003ff0e008 0xf3f9800003ff0e00

def z664 : W := mkw 0x7050b01b780da2d0 0x87050b01b780da2d 0x5018f03fd800e3fb 0x05018f03fd800e3f

def z665 : W := mkw 0xc4ff16fdcc386f81 0x2c4ff16fdcc386f8 0xd1ff3fffdc78ff8e 0xbd1ff3fffdc78ff8

def z666 : W := mkw 0x02004a12058b15b0 0x402004a12058b15b 0x6e00ce00278f1ff7 0xf6e00ce00278f1ff

def z667 : W := mkw 0x7250fa1b7c8da3f0 0x87250fa1b7c8da3f 0xfe78fe3fff8fe3fb 0xffe78fe3fff8fe3f

def z668 : W := mkw 0x0424000001021000 0x0042400000102100 0x0e07000007801c04 0x10e07000007801c0

def z669 : W := mkw 0x84ae000001225802 0x084ae00000122580 0x0007000000001c04 0x00007000000001c0

def z670 : W := mkw 0x000012504c386f80 0x2000012504c386f8 0x51803fc01c78ff8e 0xb51803fc01c78ff8

def z671 : W := mkw 0x3b00fb400c100300 0x13b00fb400c10030 0x7f80ffc01c700382 0xf7f80ffc01c70038

def z672 : W := mkw 0x398ab1c0fa706a44 0x3398ab1c0fa706a4 0x119831c1d870e008 0x0119831c1d870e00

def z673 : W := mkw 0x06255e764dbb7fb0 0x606255e764dbb7fb 0xee67ce3e3fffffff 0xfee67ce3e3ffffff

def z674 : W := mkw 0xffffedafb0058051 0x9ffffedafb005805 0xffffffffe0070071 0xdffffffffe007007

def z675 : W := mkw 0x00010632058b15b0 0x400010632058b15b 0xc0070e30278f1ff7 0xbc0070e30278f1ff

def z676 : W := mkw 0xbfffff763fffdff6 0x5bfffff763fffdff 0xfffffffe3fffffff 0xffffffffe3ffffff

def z677 : W := mkw 0x0900000002400000 0x0090000000240000 0x0f80000007f00000 0x10f80000007f0000

def z678 : W := mkw 0x898a000002604802 0x0898a00000260480 0x0180000000700000 0x0018000000070000

def z679 : W := mkw 0x02014e2404800520 0x402014e240480052 0x00000e0000000000 0x000000e000000000

def z680 : W := mkw 0x008a000000000000 0x0008a00000000000 0x919f000000000000 0x9919f00000000000

def z681 : W := mkw 0x3d24000033421000 0x03d2400003342100 0xbfe700003fff1c04 0xfbfe700003fff1c0

def z682 : W := mkw 0x008b14e0c8306a00 0x2008b14e0c8306a0 0xd19f3ff1d870e008 0x9d19f3ff1d870e00

def z683 : W := mkw 0xf9dbb7f9cc386f81 0x3f9dbb7f9cc386f8 0xd19f3ff1dc78ff8e 0xbd19f3ff1dc78ff8

def z684 : W := mkw 0x0000b00008000240 0x00000b0000800024 0x4000f000000003f3 0x04000f000000003f

def z685 : W := mkw 0x7000b01b780922d0 0x87000b01b780922d 0x7000f03ff80003f3 0xe7000f03ff80003f

def z686 : W := mkw 0x0000001040286c80 0x20000001040286c8 0x000000000008fc0c 0x0000000000008fc0

def z687 : W := mkw 0x0000101048082280 0x0000010104808228 0x40003031c0000382 0x040003031c000038

def z688 : W := mkw 0x06af4e3605ab5db0 0x406af4e3605ab5db 0xffffce3e3fffffff 0xfffffce3e3ffffff

def z689 : W := mkw 0x4000b01b480922d0 0x84000b01b480922d 0xd018f03fd808e3fb 0xad018f03fd808e3f

def z690 : W := mkw 0xfdfea18980000001 0x1fdfea1898000000 0xbfff31c1c0000000 0xdbfff31c1c000000

def z691 : W := mkw 0xf9dab1c9c8306a01 0x3f9dab1c9c8306a0 0x119831c1d870e008 0x0119831c1d870e00

def z692 : W := mkw 0xbfafeda480000001 0x1bfafeda48000000 0x7f87ffc000000000 0xd7f87ffc00000000

def z693 : W := mkw 0x8faf4fe486d00125 0x18faf4fe486d0012 0x0f870fc007f00000 0x10f870fc007f0000

def z694 : W := mkw 0x0000000000000000 0x0000000000000000 0x8007000004081c04 0xb8007000004081c0

def z695 : W := mkw 0x3b00fb507ed823e4 0x13b00fb507ed823e 0xff98fff1fff8e3fb 0xfff98fff1fff8e3f

def z696 : W := mkw 0x0000101048082280 0x0000010104808228 0x000000001808e38a 0x2000000001808e38

def z697 : W := mkw 0x30da00003024c800 0x030da00003024c80 0xb1ff00003c7ffc0c 0xfb1ff00003c7ffc0

def z698 : W := mkw 0x3f25ff643ed00364 0x13f25ff643ed0036 0xffe7fffe3ff003f3 0xfffe7fffe3ff003f

def z699 : W := mkw 0x7250fb5b7c9da3f4 0x97250fb5b7c9da3f 0xf078fffff80fe3fb 0xef078fffff80fe3f

def z700 : W := mkw 0x0424000601031010 0x4042400060103101 0x0060000e00070000 0x00060000e0007000

def z701 : W := mkw 0xbdfe000001021000 0x0bdfe00000102100 0xbfff0000278f1c04 0xfbfff0000278f1c0

def z702 : W := mkw 0xbdfe000032400000 0x0bdfe00003240000 0xbfff00003ff00000 0xfbfff00003ff0000

def z703 : W := mkw 0xbd7400003366d802 0x0bd7400003366d80 0x2e6000003ffffc0c 0x62e6000003ffffc0

def z704 : W := mkw 0x3000b00038000240 0x03000b0003800024 0x1000300018000000 0x0100030001800000

def z705 : W := mkw 0xfffffdedba500245 0x1fffffdedba50024 0xffffffffd8700000 0xdffffffffd870000

def z706 : W := mkw 0x3000b012380902d0 0x03000b012380902d 0xf060f03e380f03f3 0xef060f03e380f03f

def z707 : W := mkw 0x06244a0605831130 0x406244a060583113 0xee67ce0e278f1ff7 0xfee67ce0e278f1ff

def z708 : W := mkw 0x4201edad80800065 0x14201edad8080006 0x4000ffffc0000071 0x04000ffffc000007

def z709 : W := mkw 0x0b00fb400ed00364 0x10b00fb400ed0036 0x5f80ffc01ff003f3 0xb5f80ffc01ff003f

def z710 : W := mkw 0x7251edad80000001 0x17251edad8000000 0x5018ffffc0000000 0x05018ffffc000000

def z711 : W := mkw 0x7950b11b7a4da2d4 0x97950b11b7a4da2d 0xf078f03ff80fe3fb 0xef078f03ff80fe3f

def z712 : W := mkw 0x06254e76059b15b0 0x406254e76059b15b 0xefe7cffe27ff1ff7 0xfefe7cffe27ff1ff

def z713 : W := mkw 0x008b16e0cc306f00 0x2008b16e0cc306f0 0xd19f3ff1dc70fc0c 0x9d19f3ff1dc70fc0

def z714 : W := mkw 0x3b004b4036d00124 0x13b004b4036d0012 0x7f80cfc03ff003f3 0xf7f80cfc03ff003f

def z715 : W := mkw 0x4200e90900000000 0x14200e9090000000 0x4000ffffc0000000 0x04000ffffc000000

def z716 : W := mkw 0x86fefb400db6db66 0x186fefb400db6db6 0xc07fffc0000fffff 0x0c07fffc0000ffff

def z717 : W := mkw 0x008b06e084304d00 0x2008b06e084304d0 0xd19f3ff1dc78fc0c 0xbd19f3ff1dc78fc0

def z718 : W := mkw 0xc4ff04ad8126d803 0x0c4ff04ad8126d80 0xd1ff3fffdc7ffc0c 0xbd1ff3fffdc7ffc0

def z719 : W := mkw 0x4b504b5b46dda1b4 0x94b504b5b46dda1b 0x8ff80fffc7ffe008 0x18ff80fffc7ffe00

def z720 : W := mkw 0x7b50fb493ed48364 0x17b50fb493ed4836 0xfff8ffffffffe3fb 0xffff8ffffffffe3f

def z721 : W := mkw 0x3b005a403ed00320 0x03b005a403ed0032 0x7f80ffc03ff003f3 0xf7f80ffc03ff003f

def z722 : W := mkw 0xfdfea1093366d803 0x1fdfea1093366d80 0xbfff00003ffffc0c 0xfbfff00003ffffc0

def z723 : W := mkw 0x06254e36058b15b0 0x406254e36058b15b 0xee67ce3e238f1ff7 0x4ee67ce3e238f1ff

def z724 : W := mkw 0x4050001b400da090 0x84050001b400da09 0xc078c03fc00fe3fb 0x0c078c03fc00fe3f

def z725 : W := mkw 0x30501012780da290 0x030501012780da29 0xf078f03ff80fe3fb 0xef078f03ff80fe3f

def z726 : W := mkw 0xffffedad80204801 0x1ffffedad8020480 0xffffffffd870e008 0xdffffffffd870e00

def z727 : W := mkw 0xf9dab0c9fa74ea42 0xaf9dab0c9fa74ea4 0x119831c1d870e008 0x0119831c1d870e00

def z728 : W := mkw 0x4625edad80000001 0x14625edad8000000 0x6e60ffffc0000000 0x46e60ffffc000000

def z729 : W := mkw 0x008b14e0c8306a00 0x2008b14e0c8306a0 0xd19f3ff1dc78fc0c 0xbd19f3ff1dc78fc0

def z730 : W := mkw 0xf9daa39b858b15b1 0x5f9daa39b858b15b 0x119831c1e78f1ff7 0x2119831c1e78f1ff

def z731 : W := mkw 0xffffedadb2448003 0x1ffffedadb244800 0xffffffffc0000000 0xdffffffffc000000

def z732 : W := mkw 0x8dae00003366d802 0x08dae00003366d80 0x9f9f00003ffffc0c 0xb9f9f00003ffffc0

def z733 : W := mkw 0xffffedadb3625803 0x1ffffedadb362580 0xfffffffffff01c04 0xffffffffffff01c0

def z734 : W := mkw 0x70dba6ebb435cd50 0xa70dba6ebb435cd5 0x21e7cfce24771c75 0x521e7cfce24771c7

def z735 : W := mkw 0x4201edad80000001 0x14201edad8000000 0xe060ffffc0000000 0xce060ffffc000000

def z736 : W := mkw 0xffffedad82c00025 0x1ffffedad82c0002 0xffffffffc3800000 0xdffffffffc380000

def z737 : W := mkw 0x7b50fb497ed4a364 0x97b50fb497ed4a36 0xfff8fffffff0e3fb 0xffff8fffffff0e3f

def z738 : W := mkw 0x7050b00938048240 0x07050b0093804824 0xf078f03ff80fe3fb 0xef078f03ff80fe3f

def z739 : W := mkw 0x7050b01b480da2d0 0x87050b01b480da2d 0xf078f03fc00fe3fb 0xcf078f03fc00fe3f

def z740 : W := mkw 0x06254fb6858b15b1 0x506254fb6858b15b 0xee67cffe278f1ff7 0xfee67cffe278f1ff

def z741 : W := mkw 0xffffedad82400001 0x1ffffedad8240000 0xffffffffc7f00000 0xdffffffffc7f0000

def z742 : W := mkw 0xff74fb5d4c386f81 0x3ff74fb5d4c386f8 0x2e60c00e1c78ff8e 0x62e60c00e1c78ff8

def z743 : W := mkw 0x042400003366d802 0x0042400003366d80 0x0e0700003ffffc0c 0x30e0700003ffffc0

def z744 : W := mkw 0xffffedadb3c69067 0x1ffffedadb3c6906 0xffffffffe3870071 0xdffffffffe387007

def z745 : W := mkw 0x3b8bedb0f2e86ce4 0x33b8bedb0f2e86ce 0xae1fc031e388fc7d 0x4ae1fc031e388fc7

def z746 : W := mkw 0xbdfe00003366d802 0x0bdfe00003366d80 0xffff3031fffffc0c 0xfffff3031fffffc0

def z747 : W := mkw 0xffffedadb0048001 0x1ffffedadb004800 0xffffffffd800e008 0xdffffffffd800e00

def z748 : W := mkw 0x008b16e08c304b00 0x0008b16e08c304b0 0xd19f3ff1dc78ff8e 0xbd19f3ff1dc78ff8

def z749 : W := mkw 0x3d25b5763b5b16d4 0x53d25b5763b5b16d 0x91e731fe187f1c04 0x091e731fe187f1c0

def z750 : W := mkw 0xcf25edad80000001 0x1cf25edad8000000 0x4e00ffffc0000000 0x04e00ffffc000000

def z751 : W := mkw 0x008b16f2cc396f90 0x2008b16f2cc396f9 0xd19f3ff1fc7fffff 0xbd19f3ff1fc7ffff

def z752 : W := mkw 0x40db04a980000000 0x040db04a98000000 0xd1ff3fffc0000000 0x9d1ff3fffc000000

def z753 : W := mkw 0x06254e36058b15b0 0x406254e36058b15b 0xae67c03e278f1ff7 0x6ae67c03e278f1ff

def z754 : W := mkw 0x7950b01b7a4da2d0 0x87950b01b7a4da2d 0xfe78f03ffb8fe3fb 0xefe78f03ffb8fe3f

def z755 : W := mkw 0xffffedadb366d803 0x1ffffedadb366d80 0xffffffffe7f71c04 0xdffffffffe7f71c0

def z756 : W := mkw 0x3b50fb403ed48364 0x13b50fb403ed4836 0x7fe0ffc03ff703f3 0xf7fe0ffc03ff703f

def z757 : W := mkw 0x0424000001225800 0x0042400000122580 0xae6700003ffffc0c 0xfae6700003ffffc0

def z758 : W := mkw 0xffffedad80000001 0x1ffffedad8000000 0xffffffffe7800000 0xfffffffffe780000

def z759 : W := mkw 0x3b005b403ed00364 0x13b005b403ed0036 0x3f800fc03ff003f3 0xf3f800fc03ff003f

def z760 : W := mkw 0x7050a01b300d8090 0x07050a01b300d809 0xf078f03ff80fe3fb 0xef078f03ff80fe3f

def z761 : W := mkw 0x390012403ed00364 0x0390012403ed0036 0x7f803fc03ff003f3 0xf7f803fc03ff003f

def z762 : W := mkw 0x06254ef6859b15b0 0x606254ef6859b15b 0xee67cffe278f1ff7 0xfee67cffe278f1ff

def z763 : W := mkw 0x0b005b400ed00364 0x10b005b400ed0036 0x0f800fc007f003f3 0x10f800fc007f003f

def z764 : W := mkw 0xff74e90f33479053 0x9ff74e90f3347905 0x2e60c00e23870071 0x42e60c00e2387007

def z765 : W := mkw 0xffffedad80204c01 0x3ffffedad80204c0 0xffffffffc0001c04 0xdffffffffc0001c0

def z766 : W := mkw 0xffffedadb0000041 0x1ffffedadb000004 0xffffffffe0000071 0xdffffffffe000007

def z767 : W := mkw 0xfb51edad80000001 0x1fb51edad8000000 0x4000ffffc0000000 0x04000ffffc000000

def z768 : W := mkw 0x000012524c396f90 0x2000012524c396f9 0x000000003c7fffff 0x2000000003c7ffff

def z769 : W := mkw 0x4001a4a980000000 0x04001a4a98000000 0x4000ffffc0000000 0x04000ffffc000000

def z770 : W := mkw 0xcfffedad80000001 0x1cfffedad8000000 0xcfffffffc0000000 0x1cfffffffc000000

def z771 : W := mkw 0xbdfea1003366d802 0x1bdfea1003366d80 0xbfff31c03ffffc0c 0xfbfff31c03ffffc0

def z772 : W := mkw 0x7b01edadb2400001 0x17b01edadb240000 0x7f80fffffff00000 0xf7f80fffffff0000

def z773 : W := mkw 0x06254e2405821120 0x006254e240582112 0xee67ce3e278f1ff7 0xfee67ce3e278f1ff

def z774 : W := mkw 0x008b04b0c0286c80 0x2008b04b0c0286c8 0xd19f3ff1dc78fc0c 0xbd19f3ff1dc78fc0

def z775 : W := mkw 0xbdfe00003366d802 0x0bdfe00003366d80 0xffffc03e3ffffc0c 0xfffffc03e3ffffc0

def z776 : W := mkw 0x4251edad80000001 0x14251edad8000000 0xc078ffffc0000000 0x0c078ffffc000000

def z777 : W := mkw 0xff74e90d00000001 0x1ff74e90d0000000 0xfff8ffffc0000000 0xdfff8ffffc000000

def z778 : W := mkw 0xff75edad80000001 0x1ff75edad8000000 0xfe78ffffc0000000 0xcfe78ffffc000000

def z779 : W := mkw 0xbbdb4e3636edcdb2 0x4bbdb4e3636edcdb 0x5198ce3e1870e3fb 0x05198ce3e1870e3f

def z780 : W := mkw 0x8dfe00000366d802 0x08dfe00000366d80 0x9fff00001ffffc0c 0xb9fff00001ffffc0

def z781 : W := mkw 0x008b16f2ccb96fb0 0x6008b16f2ccb96fb 0xd19f3ff1dc78ffff 0xbd19f3ff1dc78fff

def z782 : W := mkw 0x4050101b480da290 0x84050101b480da29 0xf078f03ff80fe3fb 0xef078f03ff80fe3f

def z783 : W := mkw 0x04250436010b1490 0x404250436010b149 0xee67c03e278f1ff7 0xfee67c03e278f1ff

def z784 : W := mkw 0xf9dab189fa64ea43 0x9f9dab189fa64ea4 0x119831c1d870e008 0x0119831c1d870e00

def z785 : W := mkw 0x7b00fb493ed00364 0x17b00fb493ed0036 0x7f80fffffff003f3 0xf7f80fffffff003f

def z786 : W := mkw 0x8dae000003625802 0x08dae00000362580 0xbfff00003ffffc0c 0xfbfff00003ffffc0

def z787 : W := mkw 0xbdfe12527fffffb2 0x6bdfe12527fffffb 0xbfff00003fffffff 0xfbfff00003ffffff

def z788 : W := mkw 0x06af4ca481225800 0x006af4ca48122580 0xfffffffffffffc0c 0xffffffffffffffc0

def z789 : W := mkw 0x000012527c1da3d0 0x8000012527c1da3d 0x000000003c7fe3fb 0x2000000003c7fe3f

def z790 : W := mkw 0x000012524c396fd0 0xa000012524c396fd 0x000000001c78ffff 0x2000000001c78fff

def z791 : W := mkw 0x06254e36058b15b0 0x406254e36058b15b 0xffe7ce3e3fff1ff7 0xfffe7ce3e3fff1ff

def z792 : W := mkw 0x7950b15b7a5da2d4 0x97950b15b7a5da2d 0xfff8f1ffffffe3fb 0xffff8f1ffffffe3f

def z793 : W := mkw 0x400104ad80000001 0x0400104ad8000000 0x40003fffc0000000 0x040003fffc000000

def z794 : W := mkw 0x7f25edad80000001 0x17f25edad8000000 0xffe7ffffc0000000 0xdffe7ffffc000000

def z795 : W := mkw 0x7050b01b48092290 0x07050b01b4809229 0xf078f03ff80fe3fb 0xef078f03ff80fe3f

def z796 : W := mkw 0x7050b01b780da2d0 0x87050b01b780da2d 0xf1f8fffff80fe3fb 0xff1f8fffff80fe3f

def z797 : W := mkw 0xcfafedad80000001 0x1cfafedad8000000 0xefe7ffffc0000000 0xdefe7ffffc000000

def z798 : W := mkw 0xffffedadb0048041 0x9ffffedadb004804 0xffffffffc0000000 0xdffffffffc000000

def z799 : W := mkw 0x0b005b403ed00364 0x10b005b403ed0036 0x5f803fc03ff003f3 0xb5f803fc03ff003f

def z800 : W := mkw 0x7f75ed2d00000000 0x17f75ed2d0000000 0xffffffffc0000000 0xdffffffffc000000

def z801 : W := mkw 0x008b06b084284d80 0x0008b06b084284d8 0xd19f3ff1dc78ff8e 0xbd19f3ff1dc78ff8

def z802 : W := mkw 0x000012527c1da7d0 0xa000012527c1da7d 0x00000000380fe3fb 0x200000000380fe3f

def z803 : W := mkw 0x3fafeda480000000 0x13fafeda48000000 0xffffffffc0000000 0xdffffffffc000000

def z804 : W := mkw 0x428bedad80204801 0x1428bedad8020480 0xd19fffffdc78fc0c 0xbd19fffffdc78fc0

def z805 : W := mkw 0xffffedad80000001 0x1ffffedad8000000 0xee7fffffc0000000 0x4ee7fffffc000000

def z806 : W := mkw 0x000012524d3b7f90 0x6000012524d3b7f9 0x000000001c7fff8e 0x2000000001c7fff8

def z807 : W := mkw 0xff75edadb3469003 0x1ff75edadb346900 0x6e60ffffe3870000 0x46e60ffffe387000

def z808 : W := mkw 0x4201edadb366d803 0x14201edadb366d80 0x4000fffffffffc0c 0x24000fffffffffc0

def z809 : W := mkw 0x395012527edda3f4 0x8395012527edda3f 0xbff800003fffe3fb 0xfbff800003fffe3f

def z810 : W := mkw 0x06ae58c6c9b37a30 0x606ae58c6c9b37a3 0x3ff8f1cffbf7e079 0x43ff8f1cffbf7e07

def z811 : W := mkw 0x7050a00900000000 0x07050a0090000000 0xf1f8ffffc0000000 0xdf1f8ffffc000000

def z812 : W := mkw 0x06254c36018b14b0 0x406254c36018b14b 0xee67c03e238f1ff7 0xeee67c03e238f1ff

def z813 : W := mkw 0x04af04b6812b5c90 0x604af04b6812b5c9 0x8067003e000f1c04 0x08067003e000f1c0

def z814 : W := mkw 0x3b00fb403ed00364 0x13b00fb403ed0036 0x6f80ffc027f003f3 0x56f80ffc027f003f

def z815 : W := mkw 0x008b16f2cc396fd0 0xa008b16f2cc396fd 0xd19f3ff1dc78ffff 0xbd19f3ff1dc78fff

def z816 : W := mkw 0xfdff04adb366d803 0x0fdff04adb366d80 0xffff3ffffffffc0c 0xfffff3ffffffffc0

def z817 : W := mkw 0x8faf4fe487f25927 0x18faf4fe487f2592 0x0f870fc007f01c04 0x10f870fc007f01c0

def z818 : W := mkw 0x02014ca480000000 0x002014ca48000000 0x4000ffffc0000000 0x04000ffffc000000

def z819 : W := mkw 0x7050b05b7a5da2d4 0x87050b05b7a5da2d 0xf078f03ff87fe3fb 0xef078f03ff87fe3f

def z820 : W := mkw 0xfbdbedad80000001 0x1fbdbedad8000000 0xd19fffffc0000000 0x9d19fffffc000000

def z821 : W := mkw 0x7b01edad80000001 0x17b01edad8000000 0x6e00ffffc0000000 0x46e00ffffc000000

def z822 : W := mkw 0xfdfe00093366d802 0x0fdfe00093366d80 0xbfff003ffffffc0c 0xfbfff003ffffffc0

def z823 : W := mkw 0x7251edadb0048001 0x17251edadb004800 0xf078fffff80fe008 0xef078fffff80fe00

def z824 : W := mkw 0xffffedadb366d803 0x1ffffedadb366d80 0xffffffffd87ffc0c 0xdffffffffd87ffc0

def z825 : W := mkw 0x70dba4a9b024c800 0x070dba4a9b024c80 0xf1fffffffc7ffc0c 0xff1fffffffc7ffc0

def z826 : W := mkw 0x7050b01b780da2d0 0x87050b01b780da2d 0xfe78f03fff8fe3fb 0xffe78f03fff8fe3f

def z827 : W := mkw 0x84fe00003366d802 0x084fe00003366d80 0xae7f00003ffffc0c 0xfae7f00003ffffc0

def z828 : W := mkw 0xffffedad83625803 0x1ffffedad8362580 0xffffffffe7ff1c04 0xfffffffffe7ff1c0

def z829 : W := mkw 0x04ae00003366d802 0x004ae00003366d80 0xbfff00003ffffc0c 0xfbfff00003ffffc0

def z830 : W := mkw 0xffffedad80000001 0x1ffffedad8000000 0xd1ffffffc0000000 0x0d1ffffffc000000

def z831 : W := mkw 0x3b00fb403ed00364 0x13b00fb403ed0036 0xff87ffc03ff81ff7 0xfff87ffc03ff81ff

def z832 : W := mkw 0x428bedad80000001 0x1428bedad8000000 0x5198ffffc0000000 0x05198ffffc000000

def z833 : W := mkw 0xc4ff16edbed00365 0x0c4ff16edbed0036 0x807f003ffff003f3 0x2807f003ffff003f

def z834 : W := mkw 0x8faf5db6f80da2d1 0x98faf5db6f80da2d 0x0f870fc0380fe3fb 0x30f870fc0380fe3f

def z835 : W := mkw 0xbdfea0003366d842 0x0bdfea0003366d84 0xbfffc0003ffffc7d 0xfbfffc0003ffffc7

def z836 : W := mkw 0x7675fe2d7d86b760 0xc7675fe2d7d86b76 0x1e1f3e01df80fc0c 0x11e1f3e01df80fc0

def z837 : W := mkw 0x4625edad81021001 0x14625edad8102100 0xee67ffffe78f1c04 0xfee67ffffe78f1c0

def z838 : W := mkw 0xbb50fb403ed48366 0x1bb50fb403ed4836 0x7f80ffc03ff003f3 0xf7f80ffc03ff003f

def z839 : W := mkw 0x7050b15b781da2d4 0x97050b15b781da2d 0xf078f1fff80fe3fb 0xef078f1fff80fe3f

def z840 : W := mkw 0x7b50fb493ed00364 0x17b50fb493ed0036 0x7f98ffc1fff003f3 0xf7f98ffc1fff003f

def z841 : W := mkw 0x4201ff7f4c9927f4 0xd4201ff7f4c9927f 0x4000ffffc00003f3 0x04000ffffc00003f

def z842 : W := mkw 0xffffedad81225801 0x1ffffedad8122580 0xfffffffffffffc0c 0xffffffffffffffc0

def z843 : W := mkw 0xffffedad80000001 0x1ffffedad8000000 0xffffffffdc700000 0xfffffffffdc70000

def z844 : W := mkw 0xffffedad80000001 0x1ffffedad8000000 0xffffffffe00f0000 0xfffffffffe00f000

def z845 : W := mkw 0xff74e90b33c79076 0x9ff74e90b33c7907 0x2e60c00e23870071 0x42e60c00e2387007

def z846 : W := mkw 0x000012524d9b37b0 0x6000012524d9b37b 0x00000000278f1ff7 0x200000000278f1ff

def z847 : W := mkw 0xffffedad82604803 0x1ffffedad8260480 0xffffffffc0700000 0xdffffffffc070000

def z848 : W := mkw 0xfdfea189b366d803 0x1fdfea189b366d80 0xfffff1fffffffc0c 0xffffff1fffffffc0

def z849 : W := mkw 0xbdfe12527ffffbf6 0x8bdfe12527ffffbf 0xbfff00003fffffff 0xfbfff00003ffffff

def z850 : W := mkw 0xbdfea1003366d846 0x1bdfea1003366d84 0xbfff00003ffffc0c 0xfbfff00003ffffc0

def z851 : W := mkw 0xffffedad80800065 0x1ffffedad8080006 0xffffffffc0000071 0xdffffffffc000007

def z852 : W := mkw 0x4625edad80000001 0x14625edad8000000 0x4e07ffffc0000000 0x14e07ffffc000000

def z853 : W := mkw 0xffffedadb3469003 0x1ffffedadb346900 0xffffffffe78f1c04 0xfffffffffe78f1c0

def z854 : W := mkw 0x4201fffbcc9927f4 0xb4201fffbcc9927f 0x4000ffffc00003f3 0x04000ffffc00003f

def z855 : W := mkw 0x0b00fb400ed00364 0x10b00fb400ed0036 0x6f80ffc027f003f3 0xf6f80ffc027f003f

def z856 : W := mkw 0xbd7516f0ff5eb782 0x2bd7516f0ff5eb78 0x6e603ff1e3870382 0x46e603ff1e387038

def z857 : W := mkw 0xc4ff04bfc12ff893 0x8c4ff04bfc12ff89 0x807f003fc00ffc0c 0x0807f003fc00ffc0

def z858 : W := mkw 0x4201edad80000001 0x14201edad8000000 0xc007ffffc0000000 0x9c007ffffc000000

def z859 : W := mkw 0xffffedad80204801 0x1ffffedad8020480 0xffffffffc4701c04 0xdffffffffc4701c0

def z860 : W := mkw 0x000012527f7fffd2 0xa000012527f7fffd 0x000000003fffffff 0x2000000003ffffff

def z861 : W := mkw 0xffffedadb3469003 0x1ffffedadb346900 0xfffffffffb8fe008 0xffffffffffb8fe00

def z862 : W := mkw 0x30da12527c3defd0 0xa30da12527c3defd 0xb1ff00003c7fffff 0xfb1ff00003c7ffff

def z863 : W := mkw 0xf9dab1c9ba74ca47 0x1f9dab1c9ba74ca4 0x119831c1d870e008 0x0119831c1d870e00

def z864 : W := mkw 0x8faf4ee487f25d22 0x68faf4ee487f25d2 0x0f870fc007f01c04 0x10f870fc007f01c0

def z865 : W := mkw 0xbd7400003366d802 0x0bd7400003366d80 0xae6700003ffffc0c 0xfae6700003ffffc0

def z866 : W := mkw 0x7250e90900000000 0x17250e9090000000 0xf078ffffc0000000 0xcf078ffffc000000

def z867 : W := mkw 0x02014e32048905b0 0x002014e32048905b 0xee67ce3e278f1ff7 0xfee67ce3e278f1ff

def z868 : W := mkw 0x04af04a480000000 0x004af04a48000000 0xd1ff3fffc0000000 0x9d1ff3fffc000000

def z869 : W := mkw 0x3b00fb403ed00364 0x13b00fb403ed0036 0xffe0ffc03fff03f3 0xfffe0ffc03fff03f

def z870 : W := mkw 0xffffedadb1069001 0x1ffffedadb106900 0xffffffffff8ffc0c 0xfffffffffff8ffc0

def z871 : W := mkw 0xffffedadb366d803 0x1ffffedadb366d80 0xffffffffe38ffc0c 0xdffffffffe38ffc0

def z872 : W := mkw 0xffffedadb366d803 0x1ffffedadb366d80 0xffffffffdff0fc0c 0xdffffffffdff0fc0

def z873 : W := mkw 0x7050a01b700da0d0 0x87050a01b700da0d 0xe078c03fe00fe3fb 0xee078c03fe00fe3f

def z874 : W := mkw 0xbdfea0003366d802 0x0bdfea0003366d80 0xfffff0003ffffc0c 0xffffff0003ffffc0

def z875 : W := mkw 0x008b16f0cc386f80 0x2008b16f0cc386f8 0x919f3ff1dc78fc0c 0x1919f3ff1dc78fc0

def z876 : W := mkw 0xbdfe00003366d802 0x0bdfe00003366d80 0x9fff00001ffffc0c 0x19fff00001ffffc0

def z877 : W := mkw 0xbfff4ca4b366d802 0x0bfff4ca4b366d80 0xfffffffffffffc0c 0xffffffffffffffc0

def z878 : W := mkw 0x000012527dbffff0 0xe000012527dbffff 0x000000003fffffff 0x2000000003ffffff

def z879 : W := mkw 0xc4ff04bf812fdc93 0x4c4ff04bf812fdc9 0x807f003fc00ffc0c 0x0807f003fc00ffc0

def z880 : W := mkw 0x8faf4fa487e25d23 0x58faf4fa487e25d2 0x0f870fc007f01c04 0x10f870fc007f01c0

def z881 : W := mkw 0xfdffa5ad80000001 0x1fdffa5ad8000000 0xd1ff3fffc0000000 0x9d1ff3fffc000000

def z882 : W := mkw 0x7950b11b780da2d0 0x97950b11b780da2d 0xf1f8f1fff80fe3fb 0xef1f8f1fff80fe3f

def z883 : W := mkw 0xff75edad80000001 0x1ff75edad8000000 0xee67ffffc0000000 0xdee67ffffc000000

def z884 : W := mkw 0x02004a4004900120 0x002004a400490012 0x6f80cfc027f003f3 0xf6f80cfc027f003f

def z885 : W := mkw 0x7050b01b780da2d0 0x87050b01b780da2d 0xf07ff03ffc0fffff 0xff07ff03ffc0ffff

def z886 : W := mkw 0x000116704c182780 0x0000116704c18278 0xd19f3ff1dc78ff8e 0xbd19f3ff1dc78ff8

def z887 : W := mkw 0xc6ffedad8126d803 0x1c6ffedad8126d80 0xc07fffffc00ffc0c 0x0c07fffffc00ffc0

def z888 : W := mkw 0x0200fb400c900364 0x10200fb400c90036 0x7f80ffc03ff003f3 0xf7f80ffc03ff003f

def z889 : W := mkw 0xf9dab1497a74ea46 0x9f9dab1497a74ea4 0x119831c1d870e008 0x0119831c1d870e00

def z890 : W := mkw 0x3d2400003366d802 0x03d2400003366d80 0xbfe700003ffffc0c 0xfbfe700003ffffc0

def z891 : W := mkw 0x4050b01b780da2d0 0x84050b01b780da2d 0xc078f03ff80fe3fb 0x2c078f03ff80fe3f

def z892 : W := mkw 0x3b00eb0036c00120 0x13b00eb0036c0012 0x7f80ffc03ff003f3 0xf7f80ffc03ff003f

def z893 : W := mkw 0xf950b11b780da2d1 0x9f950b11b780da2d 0xf078f03ff80fe3fb 0xef078f03ff80fe3f

def z894 : W := mkw 0x000012527ed923f4 0x8000012527ed923f 0x000000003ff003f3 0x2000000003ff003f

def z895 : W := mkw 0xffffedad81021001 0x1ffffedad8102100 0xffffffffe3870000 0xdffffffffe387000

def z896 : W := mkw 0x008b04a080000000 0x0008b04a08000000 0xf1ffffffc0000000 0xdf1ffffffc000000

def z897 : W := mkw 0xfdfe000d3366d803 0x0fdfe000d3366d80 0xbfff000e3ffffc0c 0xfbfff000e3ffffc0

def z898 : W := mkw 0x34fe00003126d800 0x034fe00003126d80 0xbfff00003ffffc0c 0xfbfff00003ffffc0

def z899 : W := mkw 0xcdaeb01b4b6b7ad2 0x8cdaeb01b4b6b7ad 0x4f87f03fc7f01ff7 0x14f87f03fc7f01ff

def z900 : W := mkw 0xfdffa4a9b366d802 0x0fdffa4a9b366d80 0xfffffffffffffc0c 0xffffffffffffffc0

def z901 : W := mkw 0xfdfea0093366d802 0x0fdfea0093366d80 0xbfff3001fffffc0c 0xfbfff3001fffffc0

def z902 : W := mkw 0x008b16f0ccb86fe4 0x2008b16f0ccb86fe 0xd19f3ff1dc78ffff 0xbd19f3ff1dc78fff

def z903 : W := mkw 0x7bdbeda980000000 0x17bdbeda98000000 0xffffffffc0000000 0xdffffffffc000000

def z904 : W := mkw 0x3b00fb403ed00364 0x13b00fb403ed0036 0x2f80cfc03ff003f3 0x72f80cfc03ff003f

def z905 : W := mkw 0x3b50fb403ed00364 0x13b50fb403ed0036 0xfff8ffc03ff003f3 0xffff8ffc03ff003f

def z906 : W := mkw 0x7b50fb493ed00364 0x17b50fb493ed0036 0x7fe0ffce3ff003f3 0xf7fe0ffce3ff003f

def z907 : W := mkw 0x0faf4fe487f25d24 0x70faf4fe487f25d2 0x0f870fc007f01c04 0x10f870fc007f01c0

def z908 : W := mkw 0x4050b01b480da2d0 0x84050b01b480da2d 0xd078f03fd80fe3fb 0xad078f03fd80fe3f

def z909 : W := mkw 0xffffedad80800021 0x1ffffedad8080002 0xffffffffe3800071 0xdffffffffe380007

def z910 : W := mkw 0xfbdbedadb264c803 0x1fbdbedadb264c80 0x5198ffffd870e008 0x05198ffffd870e00

def z911 : W := mkw 0xc4ff04bfc12b7c91 0x6c4ff04bfc12b7c9 0x807f003fc00ffc0c 0x0807f003fc00ffc0

def z912 : W := mkw 0x3b00f9003a400240 0x13b00f9003a40024 0x7f80ffc03ff003f3 0xf7f80ffc03ff003f

def z913 : W := mkw 0x4201feffcc9927f0 0xe4201feffcc9927f 0x4000ffffc00003f3 0x04000ffffc00003f

def z914 : W := mkw 0xffffedad83625803 0x1ffffedad8362580 0xffffffffdff8fc0c 0xfffffffffdff8fc0

def z915 : W := mkw 0xfdfea0093366d802 0x0fdfea0093366d80 0xbfffc00e3ffffc0c 0xfbfffc00e3ffffc0

def z916 : W := mkw 0x06254e36058b15b0 0x406254e36058b15b 0xfe7fce3e3f8fffff 0xffe7fce3e3f8ffff

def z917 : W := mkw 0x008b16e0cc306f00 0x2008b16e0cc306f0 0x919f3fc1dc78fc0c 0xb919f3fc1dc78fc0

def z918 : W := mkw 0xcb8bedad80000001 0x1cb8bedad8000000 0x4180ffffc0000000 0x04180ffffc000000

def z919 : W := mkw 0xbdae00003366d802 0x0bdae00003366d80 0x3f8700003ffffc0c 0xf3f8700003ffffc0

def z920 : W := mkw 0x7050b01b780da2d0 0x87050b01b780da2d 0xd078f03fd80fe3fb 0x0d078f03fd80fe3f

def z921 : W := mkw 0x0b004b4006d00124 0x10b004b4006d0012 0x0f800fc027f003f3 0x30f800fc027f003f

def z922 : W := mkw 0x06254eb6858b15b0 0x406254eb6858b15b 0xee67ffffe78f1ff7 0xfee67ffffe78f1ff

def z923 : W := mkw 0xffffedad80000001 0x1ffffedad8000000 0xffffffffc4081c04 0xfffffffffc4081c0

def z924 : W := mkw 0x7b8bedad80000001 0x17b8bedad8000000 0xff9fffffc0000000 0xdff9fffffc000000

def z925 : W := mkw 0x008b16f0cc386f80 0x2008b16f0cc386f8 0x519f3ff1dc70ff8e 0x1519f3ff1dc70ff8

def z926 : W := mkw 0x3000b012780922d0 0x03000b012780922d 0xf078f03ff80fe3fb 0xef078f03ff80fe3f

def z927 : W := mkw 0x79dab1c9fa74ea44 0xb79dab1c9fa74ea4 0x119831c1d870e008 0x0119831c1d870e00

def z928 : W := mkw 0x06244a12058b11b0 0x006244a12058b11b 0xee67ce3e278f1ff7 0xfee67ce3e278f1ff

def z929 : W := mkw 0x06244a16058b15b0 0x406244a16058b15b 0xae67c00e278f1ff7 0xfae67c00e278f1ff

def z930 : W := mkw 0x04240212058b15b0 0x404240212058b15b 0xee67c03e278f1ff7 0xfee67c03e278f1ff

def z931 : W := mkw 0x0201fff6cc9927f4 0x70201fff6cc9927f 0x4000ffffc00003f3 0x04000ffffc00003f

def z932 : W := mkw 0xffffedad80000001 0x1ffffedad8000000 0xffffffffd808e008 0xfffffffffd808e00

def z933 : W := mkw 0x0b00fb403ed00364 0x10b00fb403ed0036 0x4f80ffc03ff003f3 0x34f80ffc03ff003f

def z934 : W := mkw 0x4201ffffcc9927b1 0x74201ffffcc9927b 0x4000ffffc00003f3 0x04000ffffc00003f

def z935 : W := mkw 0x7050001b700da090 0x87050001b700da09 0xf078c03ff80fe3fb 0xef078c03ff80fe3f

def z936 : W := mkw 0xffffedad8366d803 0x1ffffedad8366d80 0xffffffffc7fffc0c 0xdffffffffc7fffc0

def z937 : W := mkw 0x8dfe00003366d802 0x08dfe00003366d80 0x8fff00003ffffc0c 0x38fff00003ffffc0

def z938 : W := mkw 0x3dae000033625800 0x03dae00003362580 0xbfff00003ffffc0c 0xfbfff00003ffffc0

def z939 : W := mkw 0xfbdbedad80000001 0x1fbdbedad8000000 0xf1f8ffffc0000000 0xcf1f8ffffc000000

def z940 : W := mkw 0x008b16f0cc386f80 0x2008b16f0cc386f8 0xff9f3ff1fff8ff8e 0xfff9f3ff1fff8ff8

def z941 : W := mkw 0xfffee9093366d802 0x1fffee9093366d80 0xfffffffffffffc0c 0xffffffffffffffc0

def z942 : W := mkw 0x06af4ea485a25d20 0x606af4ea485a25d2 0x0e070e0007801c04 0x10e070e0007801c0

def z943 : W := mkw 0xffffedad80204801 0x1ffffedad8020480 0xffffffffc008fc0c 0xdffffffffc008fc0

def z944 : W := mkw 0x4201edad80000001 0x14201edad8000000 0x6e00ffffc0000000 0xd6e00ffffc000000

def z945 : W := mkw 0xffffedadb126d803 0x1ffffedadb126d80 0xfffffffff80ffc0c 0xffffffffff80ffc0

def z946 : W := mkw 0x7050b01b780da2d0 0x87050b01b780da2d 0x7078f03ff807e3fb 0x47078f03ff807e3f

def z947 : W := mkw 0x06254e36058b15b0 0x406254e36058b15b 0x2e67ce0e278f1ff7 0x72e67ce0e278f1ff

def z948 : W := mkw 0x7201edad80000001 0x17201edad8000000 0x7000ffffc0000000 0xc7000ffffc000000

def z949 : W := mkw 0x4201edad80000001 0x14201edad8000000 0x5180ffffc0000000 0x95180ffffc000000

def z950 : W := mkw 0xfdff04ad80000001 0x0fdff04ad8000000 0xffff3fffc0000000 0xdffff3fffc000000

def z951 : W := mkw 0xffffedad8126d803 0x1ffffedad8126d80 0xffffffffe78ffc0c 0xfffffffffe78ffc0

def z952 : W := mkw 0x408b04ad80000001 0x0408b04ad8000000 0xd19f3fffc0000000 0x9d19f3fffc000000

def z953 : W := mkw 0xf950b01b7a4da2d2 0x8f950b01b7a4da2d 0xf078f03ff80fe3fb 0xef078f03ff80fe3f

def z954 : W := mkw 0x7050b01b780da2d0 0x87050b01b780da2d 0xa078c03ff80fe3fb 0x6a078c03ff80fe3f

def z955 : W := mkw 0x008b14b0c8286a80 0x0008b14b0c8286a8 0xd19f3ff1dc78ff8e 0xbd19f3ff1dc78ff8

def z956 : W := mkw 0x06254e36458b35b0 0x406254e36458b35b 0xee7fce3fe78fffff 0xfee7fce3fe78ffff

def z957 : W := mkw 0xc4ff04ad80000001 0x0c4ff04ad8000000 0xc07f3fffc0000000 0x0c07f3fffc000000

def z958 : W := mkw 0x0b005b403ed00364 0x10b005b403ed0036 0x6f80cfc03ff003f3 0xf6f80cfc03ff003f

def z959 : W := mkw 0xffffedad80048001 0x1ffffedad8004800 0xffffffffc00fe008 0xdffffffffc00fe00

def z960 : W := mkw 0x06254f76059b15b4 0x506254f76059b15b 0xee67cffe278f1ff7 0xfee67cffe278f1ff

def z961 : W := mkw 0xff74e90d33c69067 0x1ff74e90d33c6906 0x2e60c00e23870071 0x42e60c00e2387007

def z962 : W := mkw 0x00001012780da2d0 0x800001012780da2d 0xf078f03ff80fe3fb 0xef078f03ff80fe3f

def z963 : W := mkw 0x7b01edadb2c00065 0x17b01edadb2c0006 0x6e00ffffe3800071 0x46e00ffffe380007

def z964 : W := mkw 0x84fe00000126d802 0x084fe00000126d80 0xbfff00003ffffc0c 0xfbfff00003ffffc0

def z965 : W := mkw 0xcfff4dad80000001 0x1cfff4dad8000000 0xdfff3fffc0000000 0x9dfff3fffc000000

def z966 : W := mkw 0x02015e764c9927b0 0x602015e764c9927b 0x4000ce3e000003f3 0x04000ce3e000003f

def z967 : W := mkw 0xffffedadb2448001 0x1ffffedadb244800 0xffffffffffffe008 0xfffffffffffffe00

def z968 : W := mkw 0x000012524c9927b0 0x6000012524c9927b 0x00000000000003f3 0x000000000000003f

def z969 : W := mkw 0xc4ff04bbc12ffc92 0xac4ff04bbc12ffc9 0x807f003fc00ffc0c 0x0807f003fc00ffc0

def z970 : W := mkw 0xffffedad8024c803 0x1ffffedad8024c80 0xffffffffc000e008 0xdffffffffc000e00

def z971 : W := mkw 0x7050b05b781da2d0 0x87050b05b781da2d 0xf1f8f1fff87fe3fb 0xef1f8f1fff87fe3f

def z972 : W := mkw 0xffffedadb2c00065 0x1ffffedadb2c0006 0xfffffffffff00071 0xffffffffffff0007

def z973 : W := mkw 0xffffedad83421003 0x1ffffedad8342100 0xffffffffc3800000 0xdffffffffc380000

def z974 : W := mkw 0x008b14f0c8386e80 0x2008b14f0c8386e8 0xd19f3ff1d878fc0c 0x9d19f3ff1d878fc0

def z975 : W := mkw 0xffffedadb264c803 0x1ffffedadb264c80 0xfffffffffff0e008 0xffffffffffff0e00

def z976 : W := mkw 0x7950b01b7a4da2d0 0x87950b01b7a4da2d 0xf1f8f03ff87fe3fb 0xef1f8f03ff87fe3f

def z977 : W := mkw 0x84ff04b6c12ffc92 0x684ff04b6c12ffc9 0x807f003fc00ffc0c 0x0807f003fc00ffc0

def z978 : W := mkw 0x428bedad80000001 0x1428bedad8000000 0x4187ffffc0000000 0x14187ffffc000000

def z979 : W := mkw 0x06254c36010b1090 0x006254c36010b109 0xee67ce3e278f1ff7 0xfee67ce3e278f1ff

def z980 : W := mkw 0x06254e36058b15b0 0x406254e36058b15b 0xfe7ffe3fe78f1ff7 0xffe7ffe3fe78f1ff

def z981 : W := mkw 0xff74e90f33c79033 0x5ff74e90f33c7903 0x2e60c00e23870071 0x42e60c00e2387007

def z982 : W := mkw 0x06254eb6c58b35b0 0x606254eb6c58b35b 0xee67ce3fe78f1ff7 0xfee67ce3fe78f1ff

def z983 : W := mkw 0xffffedad81021001 0x1ffffedad8102100 0xffffffffc7801c04 0xdffffffffc7801c0

def z984 : W := mkw 0x0b004b4006d00124 0x10b004b4006d0012 0x4f80cfc007f003f3 0x14f80cfc007f003f

def z985 : W := mkw 0x7b00fb4d3ed00365 0x17b00fb4d3ed0036 0x7f80ffce3ff003f3 0xf7f80ffce3ff003f

def z986 : W := mkw 0x008b16e0cc306f00 0x2008b16e0cc306f0 0x519f3fc1dc70ff8e 0xb519f3fc1dc70ff8

def z987 : W := mkw 0x4050101b780da2d0 0x84050101b780da2d 0xe078c03ff80fe3fb 0xee078c03ff80fe3f

def z988 : W := mkw 0x4000b01b480922d0 0x84000b01b480922d 0xf078f03ff80fe3fb 0xef078f03ff80fe3f

def z989 : W := mkw 0x008b16f0cc386f80 0x2008b16f0cc386f8 0xf1ffffffdc78ff8e 0xff1ffffffdc78ff8

def z990 : W := mkw 0xc6ff4cad80000001 0x0c6ff4cad8000000 0xffffffffc0000000 0xdffffffffc000000

def z991 : W := mkw 0x000012524c9923f4 0x8000012524c9923f 0x00000000000003f3 0x000000000000003f

def z992 : W := mkw 0xbdfe00003366d802 0x0bdfe00003366d80 0x2fe700003ffffc0c 0x72fe700003ffffc0

def z993 : W := mkw 0x0b005b400ed00324 0x10b005b400ed0032 0x7f80ffc03ff003f3 0xf7f80ffc03ff003f

def z994 : W := mkw 0xbdfe0180b366d803 0x1bdfe0180b366d80 0xbfff01c03ffffc0c 0xfbfff01c03ffffc0

def z995 : W := mkw 0x0000001240092090 0x0000000124009209 0xe078c03fe00fe3fb 0xee078c03fe00fe3f

def z996 : W := mkw 0x3b00fb400c900320 0x13b00fb400c90032 0x7f80ffc03ff003f3 0xf7f80ffc03ff003f

def z997 : W := mkw 0xbdfe00003366d802 0x0bdfe00003366d80 0xffffc0003fffffff 0xfffffc0003ffffff

def z998 : W := mkw 0x46afedad80000001 0x146afedad8000000 0xffffffffc0000000 0xdffffffffc000000

def z999 : W := mkw 0x04250632050b1590 0x004250632050b159 0xee67ce3e278f1ff7 0xfee67ce3e278f1ff

def z1000 : W := mkw 0x008b16f6cc396f90 0x6008b16f6cc396f9 0xd19f3fffdc78ff8e 0xbd19f3fffdc78ff8

def z1001 : W := mkw 0x7675edad80000001 0x17675edad8000000 0xfe7fffffc0000000 0xdfe7fffffc000000

def z1002 : W := mkw 0x000012527fffffb2 0x6000012527fffffb 0x000000003fffffff 0x2000000003ffffff

def z1003 : W := mkw 0x008a12c0cc306b00 0x2008a12c0cc306b0 0xd19f3fc1dc78ff8e 0xbd19f3fc1dc78ff8

def z1004 : W := mkw 0xc6ffedad80000001 0x1c6ffedad8000000 0xee7fffffc0000000 0xdee7fffffc000000

def z1005 : W := mkw 0x3b00fb403ed00364 0x13b00fb403ed0036 0x7f80ffc03bf003f3 0x47f80ffc03bf003f

def z1006 : W := mkw 0x44ff04bfc12ffc90 0xe44ff04bfc12ffc9 0x807f003fc00ffc0c 0x0807f003fc00ffc0

def z1007 : W := mkw 0xffffedad8126d803 0x1ffffedad8126d80 0xffffffffdc7ffc0c 0xfffffffffdc7ffc0

def z1008 : W := mkw 0x3b50fb403ed48364 0x13b50fb403ed4836 0x7f98ffc03ff0e3fb 0xf7f98ffc03ff0e3f

def z1009 : W := mkw 0x000012527ffb7ff4 0x6000012527ffb7ff 0x000000003fffffff 0x2000000003ffffff

def z1010 : W := mkw 0xfbdbedad80000001 0x1fbdbedad8000000 0x7f98ffffc0000000 0xd7f98ffffc000000

def z1011 : W := mkw 0x3b00fb407ed02364 0x13b00fb407ed0236 0x7f98ffc1fff0e3fb 0xf7f98ffc1fff0e3f

def z1012 : W := mkw 0xffffedad80000001 0x1ffffedad8000000 0x5f9fffffc0000000 0x15f9fffffc000000

def z1013 : W := mkw 0x7b00e90900000000 0x17b00e9090000000 0x7f80ffffc0000000 0xd7f80ffffc000000

def z1014 : W := mkw 0xfdfea0093366d842 0x8fdfea0093366d84 0xbfff00003ffffc0c 0xfbfff00003ffffc0

def z1015 : W := mkw 0x39da00003264c800 0x039da00003264c80 0xbfff00003ffffc0c 0xfbfff00003ffffc0

def z1016 : W := mkw 0xf4ffa4ad80000001 0x0f4ffa4ad8000000 0xf1ffffffc0000000 0xdf1ffffffc000000

def z1017 : W := mkw 0x3b00fb403ed00364 0x13b00fb403ed0036 0xff98fff1fff003f3 0xfff98fff1fff003f

def z1018 : W := mkw 0x7050b01b780da2d0 0x87050b01b780da2d 0xf1f8f03ffc7fe3fb 0xff1f8f03ffc7fe3f

def z1019 : W := mkw 0x4201edad80000001 0x14201edad8000000 0xd018ffffc0000000 0x8d018ffffc000000

def z1020 : W := mkw 0xfb50fb493ed00365 0x1fb50fb493ed0036 0x7f80ffc03ff003f3 0xf7f80ffc03ff003f

def z1021 : W := mkw 0x06244816018b10b0 0x406244816018b10b 0xee67c03e278f1ff7 0xfee67c03e278f1ff

def z1022 : W := mkw 0x008a12504c386b80 0x0008a12504c386b8 0xd19f3ff1dc78ff8e 0xbd19f3ff1dc78ff8

def z1023 : W := mkw 0x7b50e90932448000 0x17b50e9093244800 0xfff8ffffffffe008 0xffff8ffffffffe00

def z1024 : W := mkw 0x028b4ca480000000 0x0028b4ca48000000 0xd19fffffc0000000 0x9d19fffffc000000

def z1025 : W := mkw 0x06254e36058b15b0 0x406254e36058b15b 0x6e67ce3e27871ff7 0x56e67ce3e27871ff

def z1026 : W := mkw 0xc6ffedad80000001 0x1c6ffedad8000000 0xd1ffffffc0000000 0x9d1ffffffc000000

def z1027 : W := mkw 0x8dae00003366d802 0x08dae00003366d80 0xafe700003ffffc0c 0xfafe700003ffffc0

def z1028 : W := mkw 0x3b00fb400ed00364 0x13b00fb400ed0036 0x7f80ffc007f003f3 0xd7f80ffc007f003f

def z1029 : W := mkw 0xbdfe0080b366d802 0x0bdfe0080b366d80 0xbfff31c1fffffc0c 0xfbfff31c1fffffc0

def z1030 : W := mkw 0xffafedad80000001 0x1ffafedad8000000 0x7f87ffffc0000000 0xd7f87ffffc000000

def z1031 : W := mkw 0x408ba4a980000000 0x0408ba4a98000000 0xd19fffffc0000000 0x9d19fffffc000000

def z1032 : W := mkw 0x8faf4da480000001 0x18faf4da48000000 0xffffffffc0000000 0xdffffffffc000000

def z1033 : W := mkw 0xffffedadb264c803 0x1ffffedadb264c80 0xfffffffff87fe008 0xffffffffff87fe00

def z1034 : W := mkw 0x000012527ffffbf6 0x8000012527ffffbf 0x000000003fffffff 0x2000000003ffffff

def z1035 : W := mkw 0xffffedadb2400045 0x1ffffedadb240004 0xffffffffc0000000 0xdffffffffc000000

def z1036 : W := mkw 0xc6afedad80000001 0x1c6afedad8000000 0x4007ffffc0000000 0x04007ffffc000000

def z1037 : W := mkw 0xffffedad81021001 0x1ffffedad8102100 0xffffffffc00f1c04 0xdffffffffc00f1c0

def z1038 : W := mkw 0x7050b01b780da2d0 0x87050b01b780da2d 0xe078f03fe00fe3fb 0x4e078f03fe00fe3f

def z1039 : W := mkw 0x428bedad80000001 0x1428bedad8000000 0xc01fffffc0000000 0x0c01fffffc000000

def z1040 : W := mkw 0xffffedadb024c801 0x1ffffedadb024c80 0xfffffffffc7ffc0c 0xffffffffffc7ffc0

def z1041 : W := mkw 0x3b00fb407ed4a364 0x93b00fb407ed4a36 0x7f80ffc03ff0e3fb 0xf7f80ffc03ff0e3f

def z1042 : W := mkw 0x000012524c3def90 0xa000012524c3def9 0x000000001c7fff8e 0x2000000001c7fff8

def z1043 : W := mkw 0x3900b2403e500340 0x03900b2403e50034 0x7f80ffc03ff003f3 0xf7f80ffc03ff003f

def z1044 : W := mkw 0xffffedad80000001 0x1ffffedad8000000 0x9fff3fffc0000000 0x19fff3fffc000000

def z1045 : W := mkw 0x3b00eb4006d00124 0x13b00eb4006d0012 0x7f80ffc027f003f3 0xf7f80ffc027f003f

def z1046 : W := mkw 0x02005a403ed00364 0x002005a403ed0036 0x7f80ffc03ff003f3 0xf7f80ffc03ff003f

def z1047 : W := mkw 0xffffedadb3421001 0x1ffffedadb342100 0xffffffffffff1c04 0xfffffffffffff1c0

def z1048 : W := mkw 0x7b01edad80000001 0x17b01edad8000000 0x5180ffffc0000000 0x05180ffffc000000

def z1049 : W := mkw 0x000012527fdfb7f4 0xc000012527fdfb7f 0x000000003fffffff 0x2000000003ffffff

def z1050 : W := mkw 0x04ae12524dbb7fb0 0x604ae12524dbb7fb 0xbfff00003fffffff 0xfbfff00003ffffff

def z1051 : W := mkw 0x7b00fb497ed02364 0x97b00fb497ed0236 0x7f80ffc1fff003f3 0xf7f80ffc1fff003f

def z1052 : W := mkw 0xffffedad81225803 0x1ffffedad8122580 0xffffffffc0001c04 0xdffffffffc0001c0

def z1053 : W := mkw 0xbdfe00003366d802 0x0bdfe00003366d80 0xae7f00003ffffc0c 0x6ae7f00003ffffc0

def z1054 : W := mkw 0xf6ffedad80000001 0x1f6ffedad8000000 0xf07fffffc0000000 0xcf07fffffc000000

def z1055 : W := mkw 0xffffedadb2604801 0x1ffffedadb260480 0xfffffffffff8fc0c 0xffffffffffff8fc0

def z1056 : W := mkw 0x008b16f0ccb86fa0 0x2008b16f0ccb86fa 0xd19f3ff1fff8ffff 0xbd19f3ff1fff8fff

def z1057 : W := mkw 0x000012524cb96fb0 0x6000012524cb96fb 0x000000001c78ffff 0x2000000001c78fff

def z1058 : W := mkw 0xbdfe00003366d802 0x0bdfe00003366d80 0xffff3fc03ffffc0c 0xfffff3fc03ffffc0

def z1059 : W := mkw 0xffffedad81069003 0x1ffffedad8106900 0xffffffffc0070000 0xdffffffffc007000

def z1060 : W := mkw 0xffffedad81021401 0x5ffffedad8102140 0xffffffffc0001c04 0xdffffffffc0001c0

def z1061 : W := mkw 0x3b00fb403ed00364 0x13b00fb403ed0036 0x1f803fc03ff003f3 0x31f803fc03ff003f

def z1062 : W := mkw 0xfffee90900000000 0x1fffee9090000000 0xffffffffc0000000 0xdffffffffc000000

def z1063 : W := mkw 0xffffedadb2400001 0x1ffffedadb240000 0xffffffffd8700000 0xdffffffffd870000

def z1064 : W := mkw 0xffffedadb3469003 0x1ffffedadb346900 0xfffffffffff70000 0xffffffffffff7000

def z1065 : W := mkw 0x7050b01b7a4da2d0 0x87050b01b7a4da2d 0xf078f03fffffe3fb 0xef078f03fffffe3f

def z1066 : W := mkw 0x7b50fb497ed4a364 0x97b50fb497ed4a36 0xfff8ffc1ffffe3fb 0xffff8ffc1ffffe3f

def z1067 : W := mkw 0x4625edad80000001 0x14625edad8000000 0xc067ffffc0000000 0x0c067ffffc000000

def z1068 : W := mkw 0xffffedadb0000001 0x1ffffedadb000000 0xfffffffff8000000 0xffffffffff800000

def z1069 : W := mkw 0x3b00fb403ed48364 0x13b00fb403ed4836 0x7f80ffc03fffe3fb 0xf7f80ffc03fffe3f

def z1070 : W := mkw 0x008b16f0cc386f80 0x2008b16f0cc386f8 0xf19ffff1fc78ffff 0xff19ffff1fc78fff

def z1071 : W := mkw 0x3200fa403c900360 0x03200fa403c90036 0x7f80ffc03ff003f3 0xf7f80ffc03ff003f

def z1072 : W := mkw 0xbdfe000001225800 0x0bdfe00000122580 0xbfff00003ffffc0c 0xfbfff00003ffffc0

def z1073 : W := mkw 0xbdfe12527f7fffd2 0xabdfe12527f7fffd 0xbfff00003fffffff 0xfbfff00003ffffff

def z1074 : W := mkw 0x7b50fb493ed48364 0x97b50fb493ed4836 0x7f80ffc03ff003f3 0xf7f80ffc03ff003f

def z1075 : W := mkw 0x8faf4fe485b25d21 0x78faf4fe485b25d2 0x0f870fc007f01c04 0x10f870fc007f01c0

def z1076 : W := mkw 0x06254ca480000000 0x006254ca48000000 0xee67ffffc0000000 0xdee67ffffc000000

def z1077 : W := mkw 0x008b16f2cc396f90 0x2008b16f2cc396f9 0xd19fffffdc78ffff 0xbd19fffffdc78fff

def z1078 : W := mkw 0xffffedadb366d803 0x1ffffedadb366d80 0xfffffffffbf7e008 0xdfffffffffbf7e00

def z1079 : W := mkw 0x008b16f0cc386f80 0x2008b16f0cc386f8 0xf1ff3ff1fc7fff8e 0xff1ff3ff1fc7fff8

def z1080 : W := mkw 0x4b01edad80000001 0x14b01edad8000000 0x4f80ffffc0000000 0x14f80ffffc000000

def z1081 : W := mkw 0x06254e36058b15b0 0x406254e36058b15b 0xffe7fffe278f1ff7 0xfffe7fffe278f1ff

def z1082 : W := mkw 0x008b16f2cc396f90 0x2008b16f2cc396f9 0xd1ff3fffdc7fff8e 0xbd1ff3fffdc7fff8

def z1083 : W := mkw 0x7b51edad80000001 0x17b51edad8000000 0xfff8ffffc0000000 0xdfff8ffffc000000

def z1084 : W := mkw 0xcfafedad83625803 0x1cfafedad8362580 0x4f87ffffc7f01c04 0x14f87ffffc7f01c0

def z1085 : W := mkw 0xff75edad80000001 0x1ff75edad8000000 0x7fe0ffffc0000000 0xd7fe0ffffc000000

def z1086 : W := mkw 0xffffedadb0048001 0x1ffffedadb004800 0xffffffffe0070000 0xdffffffffe007000

def z1087 : W := mkw 0x7050a01b400da090 0x87050a01b400da09 0xf078f03fe00fe3fb 0xef078f03fe00fe3f

def z1088 : W := mkw 0xf9dba5a980000001 0x1f9dba5a98000000 0xf1ffffffc0000000 0xdf1ffffffc000000

def z1089 : W := mkw 0x7f74e90f33c79074 0xd7f74e90f33c7907 0x2e60c00e23870071 0x42e60c00e2387007

def z1090 : W := mkw 0x000012527c9da3f4 0x8000012527c9da3f 0x00000000380fe3fb 0x200000000380fe3f

def z1091 : W := mkw 0xc675edad80000001 0x1c675edad8000000 0x4060ffffc0000000 0x04060ffffc000000

def z1092 : W := mkw 0x3b00fb403ed00364 0x13b00fb403ed0036 0xff98ffc03ff8e3fb 0xfff98ffc03ff8e3f

def z1093 : W := mkw 0xfdfe0089b366d803 0x0fdfe0089b366d80 0xbfff0001fffffc0c 0xfbfff0001fffffc0

def z1094 : W := mkw 0x76ffecad80000000 0x076ffecad8000000 0xffffffffc0000000 0xdffffffffc000000

def z1095 : W := mkw 0xbfff4ca480000000 0x0bfff4ca48000000 0xffffffffc0000000 0xdffffffffc000000

def z1096 : W := mkw 0xffffedadb2400001 0x1ffffedadb240000 0xffffffffe3800000 0xdffffffffe380000

def z1097 : W := mkw 0x008b16f0cc386f80 0x2008b16f0cc386f8 0x119f3fc1dc78ff8e 0x3119f3fc1dc78ff8

def z1098 : W := mkw 0x398a00003366d802 0x0398a00003366d80 0xbf9f00003ffffc0c 0xfbf9f00003ffffc0

def z1099 : W := mkw 0x06254e2605831530 0x406254e260583153 0x6e67ce0e27871ff7 0xf6e67ce0e27871ff

def z1100 : W := mkw 0x000012524c1927d0 0xa000012524c1927d 0x00000000000003f3 0x000000000000003f

def z1101 : W := mkw 0xfbdae98980000001 0x1fbdae9898000000 0xfff8ffffc0000000 0xdfff8ffffc000000

def z1102 : W := mkw 0x3b00fb403ed00364 0x13b00fb403ed0036 0xffe0fffe3ff003f3 0xfffe0fffe3ff003f

def z1103 : W := mkw 0xffffedad80000001 0x1ffffedad8000000 0x6fe7ffffc0000000 0x56fe7ffffc000000

def z1104 : W := mkw 0x3b00eb4036d00164 0x13b00eb4036d0016 0x6f80cfc027f003f3 0xf6f80cfc027f003f

def z1105 : W := mkw 0x72dbedad80000001 0x172dbedad8000000 0xf1ffffffc0000000 0xdf1ffffffc000000

def z1106 : W := mkw 0xcfafedad80000001 0x1cfafedad8000000 0xdf9fffffc0000000 0x9df9fffffc000000

def z1107 : W := mkw 0x3b00fb403ed00364 0x13b00fb403ed0036 0x5f80ffc01ff003f3 0x15f80ffc01ff003f

def z1108 : W := mkw 0xffffedadb264c803 0x1ffffedadb264c80 0xffffffffdc78fc0c 0xfffffffffdc78fc0

def z1109 : W := mkw 0x7251edad80000001 0x17251edad8000000 0x6060ffffc0000000 0x46060ffffc000000

def z1110 : W := mkw 0xffffedad80000001 0x1ffffedad8000000 0xffffffffe00003f3 0xfffffffffe00003f

def z1111 : W := mkw 0x3d74000033469000 0x03d7400003346900 0xbfff00003ffffc0c 0xfbfff00003ffffc0

def z1112 : W := mkw 0x008b16f0cc386f80 0x2008b16f0cc386f8 0xd19f3ff1d878ff8e 0x0d19f3ff1d878ff8

def z1113 : W := mkw 0x347400003366d802 0x0347400003366d80 0xbe7f00003ffffc0c 0xfbe7f00003ffffc0

def z1114 : W := mkw 0xc2dbedad80000001 0x1c2dbedad8000000 0x4018ffffc0000000 0x04018ffffc000000

def z1115 : W := mkw 0xbdfe00003366d802 0x0bdfe00003366d80 0x1f9f00003ffffc0c 0x31f9f00003ffffc0

def z1116 : W := mkw 0xffffedad80000001 0x1ffffedad8000000 0x7ff8ffffc0000000 0x47ff8ffffc000000

def z1117 : W := mkw 0xffffedadb3e6d867 0x1ffffedadb3e6d86 0xfffffffffffffc7d 0xffffffffffffffc7

def z1118 : W := mkw 0x7051a4a980000000 0x07051a4a98000000 0xf078ffffc0000000 0xcf078ffffc000000

def z1119 : W := mkw 0xfdffa4a980000000 0x0fdffa4a98000000 0xffffffffc0000000 0xdffffffffc000000

def z1120 : W := mkw 0x7950b01b780da2d0 0x87950b01b780da2d 0xfff8f03ff80fe3fb 0xffff8f03ff80fe3f

def z1121 : W := mkw 0x4050b01b480da2d0 0x84050b01b480da2d 0xe078f03fe00fe3fb 0xee078f03fe00fe3f

def z1122 : W := mkw 0xffffedad81821021 0x5ffffedad8182102 0xffffffffc3800000 0xdffffffffc380000

def z1123 : W := mkw 0x000012527efdeff4 0xa000012527efdeff 0x000000003fffffff 0x2000000003ffffff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z1,z7,z2,z8,z3,z4,z6]),(1,[z1,z2,z3,z4,z9,z5]),(0,[z1,z2,z3,z4,z5,z10,z11])],[(0,[z1,z2,z3,z12,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z13]),(0,[z1,z2,z3,z4,z14,z5,z6]),(0,[z1,z2,z3,z4,z15,z5,z11]),(0,[z1,z16,z2,z3,z17,z4,z5])],[(1,[z18,z19,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z20,z6]),(0,[z1,z2,z21,z3,z22,z5,z6])],[(0,[z1,z2,z3,z4,z23,z5,z6]),(0,[z1,z2,z3,z4,z5,z24,z6]),(0,[z1,z25,z2,z26,z4,z5,z6]),(0,[z1,z2,z3,z4,z27,z5,z6]),(1,[z1,z2,z3,z4,z5,z28]),(0,[z29,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z30]),(0,[z1,z2,z3,z31,z4,z5,z6]),(0,[z1,z2,z3,z17,z4,z5,z32]),(0,[z33,z1,z2,z3,z4,z5,z11])],[(1,[z1,z7,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z34,z5,z6]),(0,[z1,z2,z35,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z36])],[(0,[z1,z2,z3,z37,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z38]),(0,[z39,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z40,z5]),(0,[z1,z2,z41,z3,z4,z5,z11]),(0,[z1,z2,z42,z3,z4,z5,z6])],[(0,[z1,z43,z2,z3,z4,z5,z6]),(0,[z44,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z45,z5,z6]),(0,[z46,z1,z2,z3,z4,z5,z6]),(0,[z1,z47,z2,z3,z4,z5,z11])],[(0,[z48,z1,z2,z3,z17,z4,z5]),(0,[z1,z2,z21,z3,z49,z5,z6]),(0,[z1,z2,z3,z4,z5,z5,z11])]],
   [[(0,[z1,z2,z3,z4,z50,z5,z6]),(0,[z1,z2,z3,z22,z4,z5,z6])],[(0,[z51,z1,z2,z3,z17,z4,z5]),(0,[z52,z1,z2,z3,z4,z5,z6]),(0,[z53,z1,z2,z3,z4,z5,z6]),(0,[z1,z54,z2,z3,z4,z5,z6]),(0,[z1,z55,z2,z4,z49,z5,z6]),(0,[z1,z2,z3,z4,z56,z5,z6])],[(0,[z1,z2,z8,z3,z17,z4,z5]),(0,[z1,z2,z3,z57,z4,z5,z6]),(0,[z58,z1,z2,z3,z4,z5,z6]),(0,[z1,z25,z2,z3,z4,z5,z6]),(0,[z1,z59,z2,z4,z49,z5,z6]),(0,[z1,z60,z2,z3,z4,z5,z10]),(0,[z1,z2,z3,z4,z5,z61,z6]),(0,[z1,z2,z3,z4,z5,z62,z6])],[(0,[z1,z2,z3,z63,z4,z5,z6]),(0,[z1,z64,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z65,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z66]),(0,[z1,z2,z3,z4,z40,z5,z6]),(0,[z1,z2,z3,z4,z5,z67,z6])],[(0,[z68,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z69,z3,z4,z5,z6]),(0,[z1,z2,z3,z17,z4,z70,z5]),(0,[z1,z2,z3,z4,z5,z71,z6]),(0,[z1,z2,z3,z17,z4,z5,z72]),(0,[z73,z1,z2,z3,z4,z5,z6])],[(0,[z74,z1,z2,z3,z4,z5,z6]),(0,[z75,z76,z2,z3,z4,z5,z6]),(0,[z1,z77,z2,z3,z4,z5,z6]),(0,[z1,z2,z78,z3,z4,z5,z6]),(1,[z1,z25,z79,z4,z5,z6]),(0,[z33,z1,z2,z41,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z80]),(0,[z81,z1,z2,z3,z4,z5,z11])],[(1,[z82,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z83,z4,z5,z6]),(0,[z84,z85,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z86,z6]),(0,[z1,z2,z3,z4,z87,z5,z6])]],
   [[(0,[z88,z1,z2,z3,z4,z5,z11]),(0,[z75,z1,z2,z3,z17,z4,z5]),(0,[z1,z89,z2,z3,z70,z5,z6]),(0,[z1,z60,z3,z4,z5,z6,z90]),(1,[z1,z2,z3,z4,z5,z91]),(0,[z1,z2,z3,z92,z93,z5,z6]),(0,[z1,z2,z3,z4,z94,z6,z11])],[(0,[z1,z2,z79,z3,z17,z4,z5]),(0,[z1,z2,z26,z3,z4,z5,z6]),(0,[z1,z2,z3,z17,z4,z5,z5])],[(0,[z1,z2,z3,z95,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z30]),(0,[z1,z2,z96,z3,z4,z5,z30]),(0,[z1,z55,z2,z3,z4,z5,z11])],[(1,[z1,z2,z3,z4,z5,z97]),(0,[z1,z2,z98,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z10,z6,z90]),(0,[z1,z99,z2,z3,z4,z5,z6]),(0,[z1,z100,z2,z3,z4,z5,z6])],[(0,[z1,z19,z2,z3,z4,z5,z6]),(1,[z101,z2,z3,z4,z5,z6]),(0,[z102,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z92,z22,z5,z6]),(0,[z103,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z104,z3,z4,z5,z6]),(0,[z1,z47,z3,z4,z5,z72,z6])],[(0,[z105,z1,z2,z3,z4,z5,z106]),(0,[z1,z2,z3,z4,z5,z6,z107]),(0,[z1,z2,z3,z4,z5,z6,z108]),(0,[z1,z2,z3,z4,z5,z109,z6])],[(0,[z110,z1,z2,z3,z4,z5,z6]),(0,[z101,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z111,z5,z6])]],
   [[(0,[z1,z112,z2,z3,z4,z5,z6]),(0,[z1,z2,z113,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z114,z5,z6]),(0,[z33,z1,z2,z3,z114,z5,z6])],[(0,[z1,z2,z3,z115,z4,z5,z6]),(0,[z1,z2,z3,z4,z116,z5,z6]),(1,[z85,z2,z3,z4,z5,z117]),(0,[z1,z2,z3,z4,z5,z6,z118]),(0,[z1,z2,z3,z119,z4,z5,z6]),(0,[z1,z2,z3,z92,z49,z5,z6]),(0,[z120,z1,z2,z3,z4,z5,z6]),(0,[z121,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z122,z3,z4,z5,z6]),(0,[z123,z1,z2,z3,z4,z5,z6]),(0,[z33,z85,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z11,z124])],[(0,[z1,z2,z3,z4,z125,z5,z6]),(0,[z1,z2,z126,z3,z4,z5,z6]),(0,[z127,z1,z2,z3,z128,z5,z6]),(1,[z1,z2,z3,z4,z111,z5]),(1,[z2,z3,z4,z5,z129,z6])],[(0,[z1,z47,z2,z3,z4,z72,z6]),(0,[z1,z2,z130,z3,z4,z5,z6]),(0,[z1,z2,z131,z3,z4,z5,z6]),(0,[z132,z1,z2,z3,z4,z5,z11])],[(0,[z133,z1,z2,z3,z4,z5,z6]),(0,[z134,z1,z2,z3,z4,z5,z6]),(0,[z135,z1,z2,z3,z4,z5,z6]),(0,[z1,z136,z47,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z72,z6]),(0,[z1,z60,z2,z3,z4,z5,z6]),(0,[z1,z137,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z138,z6])],[(0,[z85,z1,z2,z3,z4,z5,z11]),(0,[z139,z1,z2,z3,z17,z4,z5]),(1,[z140,z2,z3,z4,z5,z11])],[(0,[z141,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z142,z5,z6]),(0,[z1,z16,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z4,z143,z5,z144,z6]),(0,[z1,z2,z145,z3,z4,z93,z6])],[(1,[z146,z1,z2,z3,z4,z5]),(1,[z1,z2,z3,z4,z5,z147]),(0,[z148,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z9,z128,z5]),(0,[z1,z2,z3,z4,z149,z5,z6]),(0,[z1,z2,z3,z4,z5,z150,z6]),(0,[z1,z136,z2,z3,z4,z72,z6]),(1,[z1,z136,z3,z4,z151,z6]),(0,[z1,z2,z3,z4,z5,z152,z6]),(0,[z1,z2,z3,z153,z17,z4,z5])],[(0,[z1,z43,z2,z8,z4,z5,z6]),(0,[z1,z2,z3,z154,z4,z5,z6]),(0,[z1,z155,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z156,z4,z5,z6]),(0,[z157,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z158,z4,z5,z6]),(1,[z1,z2,z4,z159,z5,z6])],[(0,[z160,z1,z2,z3,z4,z5,z6])],[(0,[z127,z1,z89,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z161,z6]),(1,[z1,z2,z4,z162,z5,z6]),(0,[z1,z2,z3,z17,z163,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z164]),(0,[z1,z2,z165,z3,z4,z5,z6]),(0,[z1,z2,z166,z3,z4,z5,z6])],[(0,[z48,z1,z2,z3,z4,z5,z6]),(0,[z1,z55,z2,z4,z143,z5,z6]),(0,[z1,z2,z3,z4,z5,z32,z11])],[(0,[z1,z2,z167,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z168,z5,z6]),(1,[z1,z2,z169,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z170,z6])]],
   [[(0,[z1,z2,z3,z4,z171,z5,z6]),(0,[z1,z2,z3,z172,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z173,z6]),(0,[z1,z2,z3,z4,z5,z174,z11]),(0,[z1,z2,z3,z4,z5,z129,z11])],[(0,[z1,z175,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z176,z5,z6]),(0,[z1,z2,z3,z177,z4,z5,z11])],[(0,[z1,z178,z2,z3,z4,z5,z6]),(0,[z1,z2,z179,z3,z4,z5,z6]),(0,[z180,z1,z2,z3,z4,z5,z6])],[(1,[z105,z2,z3,z4,z24,z6]),(0,[z105,z2,z3,z4,z5,z181,z6]),(0,[z182,z1,z2,z3,z4,z5,z6])],[(1,[z183,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z151,z5,z6])],[(0,[z184,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z185,z6]),(0,[z1,z136,z2,z3,z4,z6,z11]),(0,[z186,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z22,z17,z4,z5]),(0,[z1,z2,z3,z4,z187,z5,z6])],[(1,[z127,z2,z3,z188,z5,z6]),(0,[z48,z1,z136,z2,z3,z4,z6]),(0,[z189,z1,z2,z3,z4,z5,z11])],[(0,[z1,z2,z79,z3,z4,z5,z6]),(0,[z1,z2,z3,z190,z4,z5,z6]),(0,[z1,z2,z191,z3,z4,z5,z6])]],
   [[(0,[z192,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z163,z4,z5,z11]),(0,[z1,z2,z145,z3,z5,z32,z6])],[(0,[z146,z1,z2,z8,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z193,z6]),(0,[z1,z2,z3,z4,z5,z6,z194]),(0,[z1,z2,z195,z3,z4,z5,z6]),(0,[z1,z2,z41,z3,z4,z5,z124]),(0,[z1,z2,z3,z17,z4,z5,z11])],[(0,[z1,z196,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z197,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z198])],[(0,[z1,z2,z3,z4,z5,z199,z6]),(0,[z1,z2,z3,z4,z5,z6,z200]),(0,[z1,z201,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z202,z4,z5,z6])],[(0,[z1,z2,z3,z203,z4,z5,z6]),(0,[z1,z2,z204,z3,z4,z5,z6])],[(0,[z105,z1,z2,z3,z4,z5,z6]),(0,[z1,z59,z2,z79,z4,z5,z6]),(0,[z1,z2,z3,z4,z205,z5,z6]),(0,[z1,z2,z206,z145,z4,z5,z6])],[(0,[z207,z1,z3,z4,z151,z5,z6]),(0,[z208,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z26,z3,z17,z4,z5])],[(0,[z209,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z210,z4,z5,z6])]],
   [[(0,[z211,z1,z2,z3,z4,z5,z6]),(0,[z2,z126,z3,z212,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z213]),(0,[z1,z2,z3,z4,z214,z5,z6]),(0,[z1,z2,z3,z4,z5,z215,z6])],[(0,[z1,z2,z3,z216,z4,z5,z6]),(0,[z1,z217,z2,z3,z4,z5,z6]),(0,[z218,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z219]),(0,[z1,z2,z3,z4,z220,z5,z6]),(1,[z1,z2,z3,z4,z221,z5]),(0,[z1,z2,z145,z3,z4,z5,z11])],[(0,[z1,z2,z222,z3,z4,z5,z6]),(0,[z1,z2,z223,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z224,z6])],[(0,[z1,z2,z3,z4,z225,z5,z6]),(0,[z33,z84,z1,z2,z3,z4,z5]),(0,[z226,z1,z2,z3,z4,z5,z6]),(0,[z1,z227,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z228]),(0,[z1,z2,z3,z229,z4,z5,z6]),(0,[z1,z2,z230,z3,z4,z5,z6]),(0,[z1,z3,z4,z151,z5,z72,z6]),(0,[z1,z2,z3,z4,z231,z5,z6]),(0,[z1,z136,z2,z3,z17,z4,z5]),(0,[z1,z232,z2,z3,z4,z5,z6])],[(0,[z233,z1,z2,z3,z4,z5,z6])],[(0,[z75,z1,z25,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z234,z6])],[(0,[z1,z235,z2,z8,z3,z4,z6])]],
   [[(0,[z1,z2,z236,z3,z4,z5,z6]),(0,[z237,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z238,z3,z4,z5,z6])],[(0,[z1,z2,z3,z239,z4,z5,z6]),(0,[z1,z2,z3,z240,z17,z4,z5])],[(0,[z1,z2,z3,z4,z5,z241,z6]),(0,[z1,z2,z3,z4,z5,z242,z6]),(0,[z1,z60,z2,z3,z17,z4,z5]),(0,[z1,z243,z2,z3,z4,z5,z6]),(0,[z1,z2,z145,z3,z4,z5,z198])],[(0,[z244,z1,z2,z3,z4,z5,z6]),(0,[z85,z2,z3,z4,z245,z5,z6]),(0,[z246,z1,z2,z3,z4,z5,z6])],[(0,[z1,z247,z2,z3,z4,z5,z6]),(1,[z84,z2,z3,z4,z5,z181]),(0,[z248,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z249,z6]),(0,[z1,z2,z3,z4,z250,z5,z6])],[(1,[z75,z2,z212,z4,z5,z6]),(0,[z183,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z251,z4,z234,z6]),(0,[z1,z2,z3,z252,z17,z4,z5])],[(0,[z253,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z254,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z255,z6]),(0,[z256,z1,z2,z4,z49,z5,z6]),(0,[z1,z2,z3,z257,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z258,z6]),(0,[z1,z2,z41,z3,z4,z5,z174])],[(0,[z48,z1,z47,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z259,z6]),(0,[z1,z2,z3,z4,z5,z6,z260])]],
   [[(0,[z1,z2,z3,z17,z188,z4,z5]),(1,[z1,z2,z3,z261,z4,z5]),(0,[z1,z2,z3,z4,z262,z5,z6]),(0,[z1,z2,z3,z4,z70,z5,z6])],[(0,[z1,z2,z263,z3,z4,z5,z6]),(0,[z264,z1,z2,z3,z4,z5,z6]),(0,[z1,z55,z2,z3,z4,z144,z6]),(0,[z1,z265,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z266,z6]),(0,[z85,z1,z2,z3,z4,z5,z124]),(0,[z1,z2,z267,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z268,z5,z6])],[(0,[z1,z2,z269,z3,z4,z5,z6])],[(0,[z1,z2,z3,z270,z4,z5,z6]),(0,[z1,z2,z3,z4,z271,z5,z6]),(0,[z2,z3,z4,z5,z181,z6,z117])],[(0,[z272,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z273,z3,z4,z5,z6]),(1,[z1,z2,z26,z22,z5,z6]),(0,[z1,z2,z3,z4,z5,z274,z6]),(0,[z1,z2,z145,z3,z92,z5,z6]),(0,[z1,z2,z275,z3,z4,z5,z6])],[(0,[z1,z2,z276,z8,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z277]),(0,[z278,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z49,z5,z144,z6]),(0,[z279,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z280,z5,z6]),(0,[z1,z2,z3,z4,z5,z281,z6]),(0,[z139,z1,z60,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z10,z6]),(0,[z1,z2,z3,z4,z49,z5,z11]),(0,[z1,z2,z3,z4,z221,z143,z5]),(0,[z256,z1,z2,z3,z4,z5,z11])]],
   [[(0,[z282,z1,z2,z3,z4,z5,z6])],[(0,[z76,z1,z2,z3,z17,z4,z5]),(0,[z207,z1,z2,z3,z163,z5,z6]),(0,[z1,z2,z3,z283,z4,z5,z6]),(0,[z1,z2,z3,z251,z4,z5,z11]),(0,[z1,z2,z3,z4,z5,z284,z11])],[(0,[z1,z2,z3,z4,z4,z5,z6]),(0,[z33,z1,z2,z3,z4,z5,z6])],[(0,[z1,z285,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z286,z5,z6]),(0,[z1,z2,z287,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z288,z5,z6]),(1,[z139,z1,z3,z4,z5,z10]),(0,[z289,z1,z2,z3,z4,z5,z6]),(0,[z1,z290,z2,z3,z4,z5,z6]),(0,[z1,z2,z41,z3,z4,z5,z6]),(0,[z1,z2,z3,z291,z17,z4,z5])],[(0,[z1,z2,z3,z212,z17,z4,z5]),(1,[z48,z2,z3,z4,z245,z6]),(0,[z1,z2,z3,z4,z5,z6,z292]),(0,[z1,z47,z2,z3,z4,z5,z6]),(0,[z1,z293,z2,z3,z4,z5,z6]),(0,[z294,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z295]),(0,[z1,z2,z3,z4,z5,z5,z6]),(0,[z1,z59,z2,z3,z4,z5,z11]),(0,[z1,z2,z3,z4,z5,z97,z6])],[(0,[z296,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z38]),(0,[z2,z3,z188,z4,z128,z5,z6]),(0,[z105,z1,z47,z2,z3,z4,z6]),(0,[z297,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z298,z4,z5,z6]),(0,[z1,z2,z3,z4,z299,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z300,z6]),(0,[z127,z1,z2,z3,z17,z4,z5]),(0,[z1,z59,z25,z3,z4,z5,z6]),(0,[z301,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z11,z90]),(0,[z1,z2,z3,z17,z4,z5,z90]),(1,[z1,z2,z3,z302,z5,z6]),(0,[z1,z2,z96,z3,z302,z5,z6]),(0,[z1,z2,z3,z303,z4,z5,z6])],[(0,[z1,z2,z276,z3,z4,z5,z6]),(0,[z1,z2,z3,z304,z4,z5,z6]),(0,[z1,z305,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z306,z6])],[(0,[z105,z1,z2,z3,z17,z4,z5]),(0,[z307,z1,z2,z3,z4,z5,z6]),(0,[z1,z136,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z308,z4,z5]),(0,[z1,z2,z21,z3,z17,z4,z5]),(0,[z309,z1,z2,z3,z4,z5,z6]),(0,[z1,z310,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z311,z4,z5,z6])],[(0,[z84,z1,z2,z3,z4,z5,z11]),(0,[z207,z1,z2,z3,z4,z5,z11]),(0,[z1,z2,z41,z3,z251,z4,z5])],[(0,[z1,z2,z3,z4,z312,z5,z6]),(0,[z1,z313,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z314,z6]),(0,[z1,z2,z3,z315,z4,z5,z6]),(0,[z81,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z316,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z317,z6]),(0,[z1,z3,z163,z4,z151,z5,z6]),(0,[z1,z2,z3,z4,z5,z318,z6]),(0,[z1,z2,z3,z17,z4,z5,z124]),(0,[z1,z2,z3,z4,z32,z6,z11]),(0,[z1,z2,z3,z4,z319,z5,z6]),(0,[z140,z1,z2,z3,z4,z5,z11])],[(0,[z1,z2,z3,z320,z4,z5,z6]),(1,[z1,z2,z206,z4,z5,z6])],[(0,[z88,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z181,z6]),(0,[z85,z1,z2,z3,z4,z5,z174]),(0,[z1,z2,z3,z240,z4,z5,z6]),(0,[z321,z1,z2,z3,z4,z5,z6]),(0,[z322,z1,z2,z3,z4,z5,z11])]],
   [[(0,[z1,z2,z3,z4,z5,z6,z323]),(0,[z1,z2,z22,z4,z49,z5,z6]),(0,[z1,z324,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z325,z5,z6]),(0,[z326,z1,z2,z3,z4,z5,z6])],[(0,[z207,z51,z1,z2,z3,z5,z6]),(0,[z327,z1,z2,z3,z4,z5,z6]),(0,[z1,z89,z2,z3,z22,z5,z6]),(0,[z328,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z329,z4,z5,z6]),(0,[z330,z1,z2,z3,z4,z5,z11])],[(0,[z1,z2,z3,z4,z5,z331,z6]),(0,[z1,z2,z3,z252,z4,z5,z6]),(0,[z1,z2,z3,z49,z5,z32,z6]),(0,[z332,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z206,z3,z4,z5,z6]),(0,[z333,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z17,z4,z299,z5])],[(0,[z334,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z335,z3,z4,z5,z6]),(0,[z1,z2,z336,z3,z4,z5,z6]),(0,[z1,z59,z3,z240,z4,z5,z6]),(0,[z337,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z338,z5,z6]),(0,[z1,z2,z126,z3,z4,z5,z38]),(0,[z1,z2,z3,z4,z339,z5,z6]),(0,[z1,z2,z26,z21,z4,z5,z6])],[(0,[z76,z1,z2,z212,z4,z5,z6]),(0,[z1,z2,z3,z4,z143,z5,z164]),(0,[z1,z2,z3,z17,z4,z93,z5])],[(0,[z1,z2,z3,z4,z5,z91,z6])]],
   [[(0,[z1,z2,z340,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z341]),(0,[z1,z342,z2,z3,z4,z5,z6]),(0,[z1,z343,z2,z3,z4,z5,z6])],[(0,[z1,z1,z2,z3,z4,z5,z6]),(0,[z18,z1,z2,z3,z4,z5,z11]),(0,[z344,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z345,z6]),(0,[z1,z2,z3,z346,z4,z5,z6]),(1,[z1,z2,z3,z251,z5,z80])],[(0,[z1,z347,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z40,z49,z5]),(0,[z348,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z251,z4,z349,z6])],[(0,[z1,z2,z350,z3,z4,z5,z6]),(0,[z75,z1,z2,z126,z4,z5,z6]),(0,[z132,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z11,z117]),(0,[z1,z2,z3,z17,z4,z5,z117]),(0,[z1,z47,z2,z3,z4,z6,z11]),(0,[z1,z2,z3,z4,z143,z5,z11])],[(1,[z76,z2,z126,z4,z5,z6]),(0,[z1,z2,z3,z351,z4,z5,z6]),(0,[z1,z2,z3,z92,z17,z4,z5]),(0,[z1,z2,z3,z4,z5,z352,z6]),(0,[z1,z2,z3,z4,z5,z6,z11])],[(1,[z1,z2,z276,z3,z5,z6]),(0,[z1,z353,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z22,z5,z32,z6]),(0,[z1,z2,z3,z4,z5,z354,z6])],[(0,[z2,z3,z4,z245,z5,z24,z6]),(0,[z355,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z356,z5,z6]),(0,[z76,z1,z2,z3,z4,z5,z6]),(0,[z1,z25,z2,z4,z49,z5,z6]),(1,[z1,z89,z3,z163,z5,z6]),(0,[z1,z2,z357,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z358,z5,z6]),(0,[z1,z2,z96,z3,z4,z144,z6]),(0,[z1,z359,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z360,z5,z6])]],
   [[(0,[z1,z2,z3,z361,z4,z5,z6]),(0,[z1,z2,z26,z4,z5,z6,z124]),(0,[z1,z2,z3,z4,z5,z362,z6]),(0,[z1,z2,z3,z4,z363,z5,z6])],[(0,[z1,z364,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z24,z11]),(0,[z1,z2,z365,z3,z4,z5,z6])],[(0,[z1,z2,z126,z3,z4,z5,z147]),(0,[z51,z2,z3,z4,z128,z5,z6]),(0,[z1,z2,z3,z291,z4,z5,z6]),(0,[z1,z2,z3,z17,z4,z5,z174]),(0,[z1,z366,z2,z3,z17,z4,z5])],[(0,[z1,z2,z3,z212,z4,z5,z6]),(0,[z1,z2,z3,z367,z4,z5,z6]),(0,[z1,z2,z3,z368,z4,z5,z6]),(0,[z1,z2,z3,z4,z369,z5,z6]),(1,[z1,z2,z370,z4,z5,z6]),(0,[z371,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z188,z4,z5,z11]),(0,[z1,z2,z3,z4,z5,z32,z6])],[(0,[z1,z2,z3,z4,z372,z5,z6])],[(0,[z127,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z373]),(0,[z1,z2,z374,z3,z4,z5,z6]),(0,[z309,z1,z2,z3,z4,z49,z5]),(0,[z375,z1,z2,z3,z4,z5,z6]),(1,[z1,z55,z2,z4,z143,z6]),(1,[z1,z2,z3,z4,z5,z164]),(0,[z1,z2,z3,z4,z5,z376,z6])],[(0,[z1,z377,z2,z3,z4,z5,z6]),(0,[z207,z1,z2,z3,z22,z5,z6]),(0,[z1,z2,z3,z4,z378,z5,z6]),(0,[z1,z47,z3,z163,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z174,z6]),(0,[z33,z1,z2,z3,z17,z4,z5]),(0,[z1,z2,z3,z4,z5,z129,z6])]],
   [[(0,[z1,z2,z3,z4,z379,z5,z6]),(0,[z1,z25,z2,z3,z4,z5,z11]),(0,[z1,z2,z21,z3,z4,z5,z6]),(0,[z1,z2,z3,z177,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z380,z6]),(0,[z1,z2,z41,z3,z17,z4,z5]),(0,[z1,z2,z3,z4,z5,z381,z6])],[(0,[z1,z2,z3,z4,z382,z5,z6]),(0,[z207,z217,z2,z3,z4,z5,z6]),(0,[z1,z47,z2,z3,z17,z4,z5]),(0,[z81,z1,z2,z3,z4,z32,z6])],[(0,[z1,z383,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z147,z6]),(0,[z1,z2,z3,z17,z4,z151,z5]),(0,[z1,z2,z3,z384,z4,z5,z6]),(0,[z1,z2,z96,z3,z4,z5,z11]),(0,[z256,z1,z2,z3,z4,z5,z124]),(0,[z1,z385,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z11])],[(0,[z18,z1,z19,z3,z4,z5,z6]),(0,[z1,z2,z3,z3,z4,z5,z6]),(0,[z207,z1,z2,z3,z49,z5,z6]),(0,[z1,z2,z386,z3,z4,z5,z6]),(0,[z387,z1,z2,z3,z4,z5,z6])],[(0,[z51,z127,z2,z3,z4,z5,z6]),(0,[z388,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z389,z6])],[(0,[z390,z1,z2,z3,z4,z5,z6]),(0,[z1,z89,z2,z3,z163,z5,z6])],[(0,[z76,z1,z25,z2,z4,z5,z6]),(0,[z391,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z163,z4,z5,z6]),(0,[z392,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z393,z5,z6]),(0,[z1,z2,z3,z17,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z394,z6]),(0,[z1,z2,z3,z395,z4,z5,z6]),(0,[z105,z1,z136,z2,z3,z4,z6]),(0,[z1,z2,z396,z3,z4,z5,z6]),(0,[z1,z136,z2,z3,z4,z151,z6]),(0,[z81,z1,z2,z3,z17,z4,z5])],[(0,[z146,z1,z2,z3,z4,z5,z6]),(0,[z1,z19,z2,z3,z4,z5,z11]),(0,[z1,z2,z3,z4,z5,z397,z6]),(0,[z1,z2,z3,z4,z5,z398,z6]),(0,[z1,z399,z2,z3,z4,z5,z6]),(0,[z1,z2,z400,z3,z4,z5,z6]),(0,[z1,z2,z3,z401,z4,z5,z6]),(0,[z1,z2,z3,z17,z402,z4,z5])],[(0,[z18,z1,z8,z3,z4,z5,z6]),(0,[z82,z1,z2,z8,z3,z5,z6]),(0,[z403,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z404]),(0,[z1,z2,z3,z4,z5,z405,z6]),(0,[z406,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z11,z13]),(0,[z1,z2,z407,z3,z4,z5,z6])],[(1,[z88,z8,z3,z4,z5,z6]),(0,[z88,z1,z2,z3,z17,z4,z5]),(0,[z1,z2,z3,z4,z5,z408,z6]),(1,[z1,z136,z2,z3,z4,z11]),(0,[z1,z2,z3,z4,z5,z409,z6]),(0,[z410,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z198])],[(0,[z1,z2,z3,z411,z4,z5,z6]),(0,[z412,z1,z2,z3,z4,z5,z6]),(0,[z413,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z200])],[(1,[z1,z235,z2,z3,z4,z6]),(0,[z414,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z415,z6]),(0,[z1,z2,z416,z3,z4,z5,z6]),(0,[z1,z55,z2,z3,z17,z4,z5]),(1,[z1,z417,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z114,z5,z11]),(0,[z1,z2,z3,z418,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z419]),(0,[z1,z420,z2,z3,z4,z5,z6]),(0,[z84,z1,z2,z3,z4,z5,z124]),(0,[z1,z59,z2,z3,z17,z4,z5]),(0,[z1,z2,z3,z4,z5,z421,z6]),(0,[z1,z2,z3,z17,z251,z4,z5]),(0,[z1,z422,z2,z3,z4,z5,z11])]],
   [[(0,[z75,z1,z59,z2,z4,z5,z6]),(0,[z183,z1,z2,z3,z4,z128,z5]),(0,[z1,z59,z2,z240,z4,z5,z6]),(0,[z1,z89,z2,z3,z4,z5,z11])],[(0,[z1,z2,z3,z4,z5,z423,z6]),(0,[z18,z2,z3,z4,z128,z5,z6]),(0,[z1,z2,z3,z4,z93,z5,z11]),(0,[z1,z2,z3,z4,z5,z424,z6]),(1,[z2,z3,z4,z5,z129,z11])],[(0,[z1,z2,z3,z425,z4,z5,z6]),(0,[z1,z2,z3,z426,z4,z5,z6]),(0,[z427,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z92,z4,z5,z6]),(0,[z1,z428,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z429]),(0,[z1,z430,z2,z3,z4,z5,z6]),(0,[z431,z1,z2,z3,z4,z5,z6])],[(0,[z432,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z433,z3,z4,z5,z6]),(0,[z1,z2,z96,z4,z5,z144,z6])],[(0,[z1,z2,z3,z4,z5,z6,z434]),(0,[z1,z2,z435,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z436,z6]),(0,[z1,z437,z2,z3,z4,z5,z6]),(0,[z438,z1,z2,z3,z17,z4,z5])],[(0,[z19,z2,z8,z3,z4,z5,z6]),(0,[z82,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z439,z3,z4,z5,z6]),(0,[z1,z2,z3,z440,z4,z5,z6]),(0,[z1,z47,z2,z3,z4,z5,z28]),(0,[z1,z3,z4,z5,z376,z32,z6])],[(0,[z48,z1,z2,z3,z4,z24,z6]),(0,[z1,z2,z3,z4,z441,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z442]),(0,[z1,z2,z3,z4,z5,z443,z6]),(0,[z1,z2,z3,z17,z4,z94,z5])]],
   [[(0,[z1,z2,z3,z444,z4,z5,z6]),(0,[z1,z366,z2,z3,z4,z5,z6]),(0,[z256,z1,z2,z3,z4,z5,z174]),(0,[z1,z2,z3,z17,z445,z4,z5])],[(0,[z1,z2,z3,z4,z5,z446,z6]),(0,[z1,z2,z3,z4,z5,z447,z6]),(0,[z1,z2,z3,z448,z4,z5,z6]),(0,[z1,z2,z449,z3,z4,z5,z6]),(0,[z1,z55,z2,z3,z4,z143,z6])],[(0,[z85,z1,z2,z3,z17,z4,z5]),(0,[z1,z2,z450,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z451,z5,z6]),(0,[z1,z2,z3,z4,z452,z5,z6]),(0,[z48,z1,z2,z3,z4,z5,z11]),(0,[z1,z2,z3,z4,z162,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z90]),(0,[z1,z2,z3,z4,z5,z6,z453]),(1,[z1,z2,z145,z3,z32,z6]),(0,[z1,z2,z3,z4,z15,z5,z6])],[(0,[z18,z127,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z454,z6]),(0,[z1,z2,z3,z17,z4,z5,z24]),(0,[z1,z2,z3,z4,z5,z455,z6]),(0,[z1,z359,z2,z3,z17,z4,z5]),(0,[z1,z2,z456,z3,z17,z4,z5])],[(0,[z51,z1,z2,z3,z4,z5,z11]),(0,[z207,z1,z3,z4,z70,z5,z6]),(0,[z1,z2,z3,z169,z4,z5,z6]),(0,[z1,z2,z365,z251,z4,z5,z6])],[(0,[z1,z2,z8,z3,z4,z5,z11]),(0,[z1,z2,z3,z4,z5,z6,z457]),(0,[z1,z2,z3,z17,z4,z6,z11])],[(0,[z1,z2,z3,z458,z4,z5,z6]),(0,[z1,z2,z3,z4,z459,z5,z6]),(1,[z1,z47,z3,z4,z72,z6]),(0,[z1,z2,z3,z4,z460,z5,z6]),(0,[z256,z1,z2,z26,z4,z5,z6]),(0,[z1,z2,z3,z4,z461,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z462,z5,z6]),(0,[z1,z79,z3,z240,z4,z5,z6]),(0,[z1,z463,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z464,z6]),(0,[z1,z2,z3,z4,z5,z6,z124]),(0,[z1,z2,z3,z4,z5,z465,z6])],[(0,[z105,z85,z2,z3,z4,z5,z6]),(0,[z1,z466,z2,z3,z4,z5,z6]),(0,[z1,z25,z79,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z32,z11])],[(1,[z1,z2,z3,z4,z5,z429]),(0,[z1,z25,z2,z79,z4,z5,z6]),(1,[z217,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z151,z5,z11])],[(0,[z467,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z468,z4,z5,z6]),(0,[z85,z1,z2,z3,z4,z5,z117]),(0,[z469,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z26,z3,z22,z5,z6]),(0,[z1,z2,z3,z93,z5,z32,z6])],[(0,[z75,z1,z2,z3,z4,z5,z11]),(0,[z1,z2,z3,z4,z5,z6,z106]),(0,[z84,z1,z2,z3,z4,z5,z174]),(0,[z1,z470,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z471,z5,z6])],[(0,[z1,z2,z79,z3,z4,z5,z11]),(1,[z1,z47,z2,z3,z4,z11]),(0,[z1,z2,z3,z4,z5,z6,z472]),(0,[z1,z2,z3,z473,z4,z5,z6]),(0,[z1,z55,z2,z26,z4,z5,z6])],[(0,[z1,z2,z474,z3,z4,z5,z6]),(0,[z1,z59,z2,z26,z4,z5,z6]),(0,[z1,z47,z2,z3,z4,z5,z97]),(0,[z256,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z251,z5,z6,z80])],[(0,[z1,z7,z2,z3,z4,z5,z6]),(0,[z139,z84,z1,z2,z3,z4,z5]),(0,[z33,z1,z2,z3,z251,z5,z6])]],
   [[(0,[z1,z2,z2,z3,z4,z5,z6]),(0,[z84,z2,z3,z4,z5,z181,z6]),(0,[z1,z2,z475,z3,z4,z5,z6]),(0,[z1,z2,z3,z251,z4,z5,z6])],[(0,[z1,z2,z476,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z477,z5,z6]),(0,[z1,z2,z478,z3,z4,z5,z6]),(0,[z1,z479,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z92,z93,z6])],[(0,[z1,z2,z3,z480,z4,z5,z6]),(0,[z1,z2,z3,z481,z4,z5,z6]),(1,[z1,z2,z3,z482,z5,z6])],[(0,[z105,z1,z2,z3,z4,z5,z213]),(0,[z1,z483,z2,z3,z4,z5,z6]),(0,[z1,z136,z3,z4,z151,z5,z6]),(0,[z1,z2,z3,z4,z5,z484,z6]),(0,[z1,z2,z3,z302,z4,z5,z6])],[(0,[z485,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z486,z6]),(0,[z1,z2,z3,z4,z151,z5,z200]),(0,[z1,z55,z2,z3,z4,z5,z6]),(0,[z1,z487,z2,z3,z4,z5,z6]),(0,[z33,z1,z2,z3,z4,z5,z80])],[(0,[z85,z1,z2,z3,z4,z5,z181]),(0,[z1,z59,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z17,z17,z4,z5])],[(0,[z18,z19,z2,z3,z4,z5,z6]),(0,[z1,z488,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z117]),(0,[z1,z2,z489,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z490,z5,z6])],[(0,[z1,z491,z2,z3,z4,z5,z6]),(1,[z1,z2,z96,z4,z144,z6]),(0,[z1,z2,z4,z5,z174,z6,z124])]],
   [[(0,[z1,z2,z3,z4,z128,z5,z11]),(0,[z207,z1,z89,z3,z4,z5,z6]),(0,[z81,z1,z136,z2,z3,z4,z6]),(0,[z139,z1,z3,z4,z5,z10,z6]),(0,[z1,z2,z3,z92,z4,z32,z6]),(0,[z1,z2,z3,z4,z5,z492,z6])],[(0,[z1,z2,z3,z4,z493,z5,z6]),(0,[z1,z2,z3,z4,z494,z5,z6]),(0,[z495,z1,z2,z3,z4,z5,z6]),(0,[z1,z89,z2,z3,z49,z5,z6]),(0,[z1,z2,z3,z496,z4,z5,z6])],[(0,[z1,z2,z3,z4,z497,z5,z6]),(0,[z1,z2,z3,z17,z4,z245,z5]),(0,[z84,z1,z2,z3,z4,z5,z6]),(1,[z1,z59,z240,z4,z5,z6]),(0,[z1,z2,z498,z3,z4,z5,z6]),(0,[z139,z1,z2,z3,z4,z5,z11]),(0,[z1,z2,z3,z4,z5,z499,z6])],[(0,[z1,z2,z3,z4,z5,z500,z6]),(0,[z1,z2,z501,z3,z4,z5,z6]),(0,[z1,z2,z3,z502,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z106]),(0,[z438,z1,z2,z3,z4,z5,z6]),(0,[z503,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z94,z5,z11])],[(0,[z76,z1,z2,z126,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z144,z11])],[(0,[z1,z2,z3,z4,z245,z5,z11]),(0,[z1,z2,z3,z4,z5,z504,z6]),(0,[z1,z505,z2,z3,z4,z5,z6]),(1,[z1,z2,z21,z49,z5,z6]),(0,[z1,z2,z145,z3,z17,z4,z5]),(0,[z81,z1,z2,z3,z17,z4,z6])],[(0,[z1,z2,z3,z4,z506,z5,z6]),(0,[z1,z2,z3,z4,z5,z507,z6]),(0,[z1,z508,z2,z3,z17,z4,z5])],[(0,[z51,z1,z2,z3,z188,z5,z6]),(0,[z1,z2,z3,z4,z5,z509,z6]),(0,[z1,z2,z3,z4,z510,z5,z6]),(0,[z140,z2,z3,z4,z5,z6,z11]),(0,[z511,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z85,z1,z2,z3,z4,z5,z6]),(0,[z207,z1,z47,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z512,z5,z6]),(0,[z1,z2,z3,z4,z513,z5,z6]),(0,[z1,z2,z3,z17,z4,z5,z10]),(0,[z1,z2,z3,z4,z514,z5,z6]),(0,[z1,z2,z3,z515,z4,z5,z6]),(0,[z33,z1,z2,z3,z4,z114,z5]),(1,[z140,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z129,z6,z11])],[(0,[z330,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z220,z5,z6]),(0,[z1,z2,z96,z3,z220,z5,z6]),(0,[z81,z1,z2,z3,z4,z93,z6])],[(0,[z1,z2,z3,z4,z5,z6,z516]),(0,[z1,z2,z3,z517,z4,z5,z6]),(0,[z1,z2,z518,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z234,z6]),(0,[z1,z2,z456,z3,z4,z5,z6])],[(0,[z85,z1,z60,z2,z3,z4,z5]),(0,[z519,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z308,z4,z151,z5]),(0,[z1,z2,z41,z4,z5,z6,z124])],[(0,[z1,z520,z2,z3,z4,z10,z6]),(0,[z1,z2,z3,z4,z5,z521,z6]),(0,[z1,z2,z522,z3,z4,z5,z6])],[(0,[z523,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z524,z6]),(0,[z1,z2,z3,z4,z5,z525,z6]),(0,[z1,z2,z3,z4,z5,z526,z6]),(1,[z33,z1,z2,z3,z114,z5])],[(1,[z1,z2,z527,z3,z4,z5]),(0,[z1,z2,z3,z4,z528,z5,z6]),(0,[z529,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z402,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z530,z6]),(0,[z85,z1,z2,z3,z251,z4,z5]),(0,[z1,z2,z3,z531,z4,z5,z6]),(0,[z1,z2,z96,z3,z4,z143,z6]),(0,[z1,z2,z3,z532,z4,z5,z6])]],
   [[(0,[z1,z2,z533,z3,z4,z5,z6]),(0,[z48,z2,z3,z4,z245,z5,z6]),(0,[z1,z2,z3,z4,z534,z5,z6]),(0,[z1,z2,z3,z17,z4,z5,z181]),(0,[z1,z2,z3,z482,z4,z5,z6]),(0,[z1,z2,z3,z308,z4,z5,z6]),(0,[z1,z2,z3,z4,z535,z5,z6])],[(0,[z1,z2,z3,z22,z4,z5,z11]),(0,[z1,z2,z3,z4,z349,z5,z6]),(0,[z536,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z261,z4,z5,z6]),(1,[z1,z2,z3,z537,z5,z6]),(0,[z1,z2,z3,z4,z538,z5,z6]),(0,[z1,z417,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z6]),(0,[z1,z520,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z251,z4,z114,z5])],[(0,[z1,z3,z163,z4,z70,z5,z6]),(0,[z1,z2,z3,z4,z539,z5,z6])],[(0,[z1,z2,z3,z540,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z213,z6]),(0,[z48,z1,z2,z3,z4,z245,z6]),(0,[z1,z2,z541,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z542,z6]),(0,[z1,z2,z3,z543,z4,z5,z6]),(1,[z1,z2,z365,z4,z5,z6])],[(0,[z544,z1,z2,z3,z4,z5,z6]),(1,[z51,z2,z3,z128,z5,z6]),(0,[z1,z545,z2,z3,z4,z5,z6]),(0,[z1,z47,z2,z3,z4,z151,z6]),(0,[z1,z2,z3,z17,z4,z546,z5])]],
   [[(0,[z1,z2,z3,z4,z547,z5,z6]),(0,[z1,z2,z3,z4,z5,z548,z6]),(1,[z1,z2,z3,z4,z5,z549]),(0,[z189,z1,z2,z3,z4,z5,z6])],[(0,[z139,z85,z1,z2,z3,z4,z5]),(0,[z81,z1,z47,z2,z3,z4,z6]),(0,[z1,z2,z145,z3,z4,z5,z549])],[(0,[z1,z2,z550,z3,z4,z5,z6]),(0,[z1,z2,z26,z3,z4,z5,z11])],[(0,[z1,z2,z3,z188,z4,z5,z6]),(0,[z1,z2,z3,z17,z4,z128,z5]),(1,[z1,z520,z2,z3,z4,z6]),(0,[z256,z1,z2,z3,z17,z4,z5]),(0,[z1,z2,z551,z3,z4,z5,z6])],[(0,[z1,z552,z2,z3,z4,z5,z6]),(0,[z1,z2,z79,z3,z482,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z553]),(0,[z1,z2,z3,z4,z5,z554,z6]),(0,[z1,z2,z3,z555,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z556]),(0,[z1,z2,z557,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z558,z6]),(0,[z256,z1,z2,z41,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z559,z6])],[(0,[z1,z2,z3,z4,z5,z6,z560]),(0,[z1,z561,z2,z3,z4,z5,z6]),(0,[z562,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z563,z6]),(0,[z1,z136,z2,z3,z4,z5,z11]),(0,[z1,z2,z3,z4,z5,z549,z6])],[(0,[z76,z1,z59,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z564,z6]),(0,[z1,z2,z565,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z11,z260])],[(1,[z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z245,z5,z181,z6]),(0,[z1,z2,z96,z3,z4,z5,z6]),(0,[z1,z2,z3,z566,z4,z5,z6]),(0,[z567,z1,z2,z3,z4,z5,z6]),(0,[z121,z1,z2,z3,z4,z5,z11]),(0,[z1,z2,z3,z4,z546,z5,z6])],[(0,[z1,z2,z3,z4,z568,z5,z6]),(0,[z1,z2,z3,z4,z5,z569,z6]),(0,[z1,z2,z145,z3,z4,z5,z6])],[(0,[z1,z2,z570,z3,z4,z5,z6]),(0,[z1,z2,z126,z3,z4,z5,z11]),(0,[z51,z1,z2,z3,z128,z5,z6]),(0,[z1,z2,z3,z4,z245,z5,z429]),(0,[z1,z508,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z17,z4,z11])],[(0,[z1,z2,z3,z4,z5,z181,z11]),(0,[z1,z2,z3,z240,z4,z5,z11]),(0,[z1,z2,z96,z3,z4,z5,z91]),(0,[z1,z2,z3,z4,z571,z5,z6])],[(0,[z1,z2,z3,z4,z572,z5,z6]),(0,[z105,z1,z2,z3,z4,z245,z6]),(0,[z573,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z72,z11]),(0,[z1,z60,z2,z3,z4,z5,z11]),(0,[z1,z2,z3,z4,z574,z5,z6]),(0,[z1,z2,z251,z4,z159,z5,z6])],[(0,[z575,z1,z2,z3,z4,z5,z6]),(0,[z105,z2,z3,z4,z5,z24,z6]),(0,[z84,z1,z2,z3,z17,z4,z5]),(0,[z207,z1,z2,z3,z17,z4,z5]),(0,[z1,z2,z370,z3,z4,z5,z6]),(1,[z1,z2,z41,z4,z5,z124]),(1,[z256,z1,z2,z4,z5,z174]),(0,[z1,z2,z576,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z93,z5,z36]),(0,[z1,z2,z3,z4,z5,z577,z6])]],
   [[(0,[z1,z578,z2,z3,z4,z5,z6]),(0,[z579,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z580,z6]),(0,[z127,z2,z3,z188,z4,z5,z6]),(0,[z1,z581,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z93,z11]),(0,[z1,z2,z3,z4,z5,z11,z66])],[(0,[z139,z1,z2,z3,z4,z5,z90]),(0,[z1,z2,z3,z4,z221,z5,z6]),(0,[z1,z2,z582,z3,z4,z5,z6]),(0,[z1,z417,z3,z4,z5,z32,z6])],[(0,[z1,z2,z370,z163,z4,z5,z6]),(0,[z1,z2,z583,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z11,z80]),(0,[z1,z2,z3,z17,z4,z5,z80])],[(0,[z88,z18,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z584,z5,z6]),(0,[z1,z2,z26,z4,z5,z144,z6]),(0,[z322,z1,z2,z3,z17,z4,z5])],[(0,[z1,z585,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z586]),(0,[z1,z2,z3,z587,z4,z5,z6]),(0,[z1,z2,z3,z4,z588,z5,z6]),(0,[z1,z2,z3,z4,z159,z5,z6]),(0,[z511,z1,z2,z3,z17,z4,z5])],[(0,[z589,z1,z2,z3,z4,z5,z6]),(0,[z51,z1,z89,z2,z3,z5,z6]),(0,[z1,z2,z590,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z591,z6]),(0,[z592,z1,z2,z3,z4,z5,z6]),(0,[z1,z593,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z594,z5,z6]),(0,[z1,z2,z3,z515,z17,z4,z5])],[(0,[z1,z377,z2,z8,z4,z5,z6]),(0,[z595,z1,z2,z3,z4,z5,z6]),(0,[z596,z1,z2,z3,z4,z5,z6]),(0,[z1,z422,z2,z3,z4,z5,z6])],[(0,[z1,z89,z2,z3,z4,z5,z6]),(0,[z1,z597,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z10,z380,z6]),(0,[z598,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z349,z6]),(0,[z599,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z600,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z601,z4,z5,z6]),(0,[z84,z1,z2,z3,z4,z5,z117]),(0,[z1,z2,z3,z4,z93,z5,z6]),(0,[z1,z2,z602,z3,z4,z5,z6])],[(0,[z48,z105,z2,z3,z4,z5,z6]),(0,[z603,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z604,z5,z6]),(0,[z1,z2,z527,z8,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z605]),(0,[z1,z2,z3,z606,z4,z5,z6]),(0,[z1,z2,z607,z3,z4,z5,z6]),(0,[z81,z1,z2,z3,z4,z94,z6])],[(0,[z88,z2,z8,z3,z4,z5,z6]),(0,[z1,z2,z608,z3,z4,z5,z6]),(0,[z609,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z610,z6]),(0,[z1,z2,z3,z4,z611,z5,z6])],[(0,[z2,z8,z3,z4,z128,z5,z6]),(0,[z1,z2,z3,z4,z5,z612,z6]),(0,[z1,z2,z79,z3,z537,z5,z6]),(0,[z1,z55,z2,z96,z4,z5,z6]),(0,[z256,z1,z2,z4,z5,z174,z6])],[(0,[z18,z1,z2,z3,z17,z4,z5]),(0,[z76,z1,z2,z3,z4,z5,z11]),(0,[z1,z2,z21,z4,z49,z5,z6]),(0,[z1,z2,z3,z613,z4,z5,z6]),(0,[z614,z1,z2,z3,z4,z5,z6])],[(0,[z1,z235,z2,z3,z4,z5,z6]),(0,[z76,z2,z126,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z9,z5,z6]),(0,[z1,z2,z3,z4,z615,z5,z6]),(0,[z1,z2,z616,z3,z4,z5,z6]),(0,[z1,z2,z617,z3,z4,z5,z6]),(0,[z1,z2,z3,z17,z4,z114,z5])],[(0,[z1,z2,z618,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z619]),(0,[z1,z620,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z17,z4,z49,z5]),(0,[z1,z2,z3,z92,z4,z93,z6])]],
   [[(0,[z88,z1,z19,z3,z4,z5,z6]),(0,[z1,z621,z2,z3,z4,z5,z6]),(0,[z622,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z26,z22,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z623,z6])],[(1,[z1,z377,z2,z4,z5,z6]),(0,[z1,z2,z3,z212,z4,z5,z11]),(0,[z624,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z625,z4,z5,z6]),(0,[z1,z2,z3,z626,z4,z5,z6]),(0,[z1,z2,z3,z4,z49,z5,z6])],[(0,[z1,z2,z3,z4,z5,z627,z6]),(0,[z75,z1,z2,z212,z4,z5,z6]),(0,[z105,z1,z2,z3,z4,z24,z6]),(0,[z84,z1,z2,z3,z4,z5,z181]),(0,[z1,z2,z628,z3,z4,z5,z6]),(0,[z1,z629,z2,z3,z4,z5,z6])],[(0,[z207,z1,z2,z3,z70,z5,z6]),(0,[z1,z2,z26,z3,z49,z5,z6]),(1,[z1,z3,z4,z5,z376,z6]),(0,[z1,z2,z3,z4,z5,z284,z6])],[(0,[z51,z1,z2,z3,z4,z5,z6]),(0,[z630,z1,z2,z3,z4,z5,z6]),(0,[z127,z1,z2,z3,z4,z5,z11]),(0,[z1,z2,z3,z261,z4,z245,z5]),(0,[z631,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z632,z5,z6]),(0,[z1,z2,z145,z169,z4,z5,z6])],[(0,[z1,z2,z8,z3,z4,z5,z6]),(0,[z1,z633,z2,z3,z4,z5,z6]),(0,[z634,z1,z2,z3,z4,z5,z6])],[(0,[z105,z1,z2,z3,z4,z5,z11]),(1,[z207,z1,z3,z70,z5,z6]),(0,[z139,z1,z2,z3,z4,z5,z10]),(0,[z1,z2,z21,z3,z4,z5,z11])],[(0,[z88,z1,z8,z3,z4,z5,z6]),(0,[z635,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z636,z3,z4,z5,z6]),(0,[z1,z637,z2,z3,z4,z5,z6])]],
   [[(1,[z1,z43,z2,z4,z5,z6]),(0,[z1,z2,z527,z3,z4,z5,z6]),(0,[z1,z2,z638,z3,z4,z5,z6]),(0,[z1,z2,z3,z639,z4,z5,z6]),(0,[z640,z1,z2,z3,z4,z5,z6]),(0,[z1,z641,z2,z3,z4,z5,z6]),(0,[z256,z1,z2,z3,z251,z4,z5]),(0,[z1,z2,z551,z3,z17,z4,z5])],[(0,[z1,z2,z145,z3,z4,z32,z6]),(0,[z1,z2,z3,z445,z4,z5,z6])],[(0,[z1,z2,z3,z4,z642,z5,z6])],[(0,[z75,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z643,z5,z6]),(0,[z644,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z645,z5,z6]),(0,[z1,z2,z3,z4,z5,z646,z6]),(0,[z1,z2,z3,z4,z647,z5,z6]),(0,[z1,z2,z3,z4,z648,z5,z6]),(0,[z1,z649,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z49,z5,z6,z124]),(0,[z1,z2,z650,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z651,z5,z6]),(0,[z1,z2,z3,z4,z5,z224,z11])],[(0,[z652,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z653,z5,z6]),(0,[z1,z2,z654,z3,z4,z5,z6]),(0,[z1,z25,z2,z3,z17,z4,z5])],[(0,[z1,z2,z3,z4,z655,z5,z6]),(0,[z207,z127,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z656,z5,z6]),(0,[z85,z2,z3,z4,z5,z6,z117]),(0,[z1,z25,z2,z240,z4,z5,z6]),(0,[z207,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z380,z6]),(0,[z1,z657,z2,z3,z4,z5,z6])],[(0,[z1,z658,z2,z3,z4,z5,z6]),(1,[z309,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z93,z6,z11]),(0,[z1,z2,z3,z4,z5,z11,z11])],[(0,[z1,z2,z3,z4,z5,z659,z6]),(0,[z1,z2,z660,z3,z4,z5,z6]),(0,[z1,z2,z3,z661,z4,z5,z6]),(0,[z1,z2,z96,z3,z17,z4,z5]),(1,[z1,z2,z3,z17,z4,z5]),(0,[z140,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z6,z662]),(0,[z84,z1,z60,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z663,z5,z6]),(0,[z1,z2,z3,z664,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z665,z6]),(0,[z1,z666,z2,z3,z4,z5,z6])],[(0,[z322,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z667,z5,z6]),(0,[z1,z668,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z669,z5,z6]),(0,[z670,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z407,z3,z4,z5,z11])],[(0,[z127,z2,z8,z3,z4,z5,z6]),(0,[z1,z2,z671,z3,z4,z5,z6]),(0,[z1,z2,z3,z251,z4,z5,z80])],[(0,[z1,z2,z672,z3,z4,z5,z6]),(0,[z1,z2,z673,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z674]),(0,[z84,z1,z2,z3,z251,z4,z5]),(0,[z675,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z676,z6]),(0,[z207,z101,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z28]),(0,[z1,z2,z677,z3,z4,z5,z6]),(1,[z81,z1,z2,z3,z17,z4])],[(0,[z75,z2,z3,z212,z4,z5,z6]),(0,[z1,z2,z3,z4,z678,z5,z6]),(0,[z1,z679,z2,z3,z4,z5,z6]),(0,[z1,z2,z163,z4,z162,z5,z6]),(0,[z1,z60,z2,z3,z4,z5,z90]),(0,[z1,z2,z3,z4,z5,z6,z36])],[(0,[z1,z19,z2,z3,z17,z4,z5]),(0,[z680,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z681,z4,z5,z6]),(0,[z682,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z683,z6]),(0,[z684,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z685,z4,z5,z6])],[(0,[z686,z1,z2,z3,z4,z5,z6]),(0,[z687,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z128,z5,z6]),(0,[z1,z2,z688,z3,z4,z5,z6]),(0,[z1,z2,z3,z689,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z690,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z691,z6]),(1,[z1,z60,z3,z4,z5,z90]),(0,[z1,z2,z3,z4,z5,z692,z6]),(0,[z1,z2,z3,z4,z693,z5,z6]),(0,[z33,z256,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z92,z4,z5,z11]),(0,[z1,z2,z3,z4,z5,z11,z373])],[(0,[z694,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z70,z5,z11]),(0,[z1,z89,z3,z163,z4,z5,z6]),(0,[z139,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z94,z11])],[(0,[z1,z2,z3,z695,z4,z5,z6]),(0,[z696,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z697,z3,z4,z5,z6]),(0,[z1,z2,z3,z698,z4,z5,z6]),(0,[z1,z2,z3,z17,z4,z5,z144]),(0,[z1,z2,z3,z4,z699,z5,z6]),(0,[z1,z2,z3,z4,z94,z5,z6])],[(0,[z18,z1,z2,z3,z4,z5,z6]),(0,[z1,z700,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z144,z6]),(0,[z1,z2,z3,z114,z5,z6,z80])],[(0,[z1,z2,z3,z4,z245,z5,z6]),(0,[z1,z89,z2,z3,z17,z4,z5]),(0,[z1,z2,z3,z4,z701,z5,z6]),(0,[z1,z2,z3,z153,z4,z5,z6]),(0,[z1,z2,z3,z4,z702,z5,z6])],[(0,[z1,z2,z126,z3,z17,z4,z5]),(0,[z1,z2,z3,z4,z703,z5,z6]),(0,[z1,z2,z704,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z143,z5,z6]),(0,[z1,z2,z3,z4,z111,z93,z5])],[(0,[z127,z1,z2,z3,z188,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z705]),(0,[z1,z2,z3,z17,z4,z143,z5])],[(0,[z1,z2,z706,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z537,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z88,z43,z8,z4,z5,z6]),(0,[z1,z707,z3,z4,z5,z6]),(0,[z1,z2,z3,z708,z4,z5]),(0,[z85,z2,z3,z4,z187,z5]),(0,[z1,z2,z3,z4,z690,z11]),(0,[z1,z2,z169,z4,z5,z549]),(0,[z1,z2,z3,z92,z111,z93])],[(0,[z76,z2,z126,z4,z5,z11]),(0,[z1,z2,z709,z4,z5,z6]),(0,[z1,z2,z3,z4,z710,z5]),(0,[z1,z2,z26,z298,z5,z6]),(0,[z1,z2,z3,z15,z32,z11])],[(0,[z1,z2,z3,z711,z5,z6]),(0,[z1,z2,z276,z3,z5,z11]),(0,[z146,z1,z2,z276,z3,z5]),(0,[z1,z712,z3,z4,z5,z6]),(0,[z713,z2,z3,z4,z5,z6]),(0,[z1,z2,z714,z4,z5,z6]),(0,[z1,z2,z3,z715,z4,z5]),(1,[z1,z2,z4,z716,z6]),(0,[z717,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z718]),(0,[z1,z2,z26,z719,z5,z6])],[(0,[z105,z2,z3,z4,z524,z6]),(0,[z1,z89,z3,z163,z5,z11]),(0,[z1,z2,z4,z143,z716,z6])],[(0,[z146,z1,z2,z3,z4,z5]),(0,[z76,z463,z2,z4,z5,z6]),(0,[z1,z136,z3,z4,z151,z6])],[(0,[z1,z60,z3,z402,z4,z5]),(0,[z1,z422,z3,z4,z5,z66])],[(0,[z1,z2,z4,z720,z5,z6])]],
   [[(0,[z82,z127,z2,z3,z5,z6]),(0,[z1,z2,z721,z4,z5,z6]),(0,[z1,z2,z3,z4,z722,z6]),(0,[z1,z2,z4,z162,z5,z6]),(0,[z1,z2,z370,z4,z5,z11]),(0,[z1,z2,z3,z311,z4,z11])],[(0,[z1,z723,z3,z4,z5,z6]),(0,[z48,z2,z3,z4,z245,z429]),(0,[z1,z2,z3,z724,z5,z6])],[(0,[z1,z2,z725,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z726]),(0,[z1,z3,z4,z5,z727,z6]),(0,[z105,z2,z3,z17,z4,z24]),(0,[z48,z505,z2,z3,z4,z6]),(0,[z1,z2,z3,z719,z5,z6]),(0,[z1,z2,z169,z4,z5,z6])],[(0,[z18,z19,z3,z17,z4,z5]),(0,[z1,z2,z3,z728,z4,z5]),(0,[z1,z55,z2,z4,z143,z11]),(0,[z1,z2,z145,z3,z549,z32]),(0,[z729,z2,z3,z4,z5,z11])],[(0,[z1,z60,z3,z4,z5,z730])],[(0,[z1,z2,z3,z4,z5,z731]),(0,[z1,z2,z3,z92,z17,z93]),(0,[z1,z2,z3,z4,z546,z11])],[(0,[z146,z1,z235,z2,z3,z4]),(0,[z1,z2,z3,z4,z732,z6]),(0,[z1,z2,z3,z4,z701,z11]),(0,[z1,z2,z3,z4,z5,z733])],[(0,[z1,z43,z2,z4,z5,z6]),(1,[z2,z3,z734,z5,z6]),(0,[z105,z2,z3,z4,z24,z6]),(0,[z1,z2,z3,z735,z4,z5])]],
   [[(0,[z1,z2,z3,z4,z5,z736]),(0,[z183,z1,z2,z3,z4,z5]),(0,[z1,z2,z4,z737,z5,z6]),(0,[z2,z3,z17,z4,z5,z129]),(0,[z1,z2,z3,z738,z5,z11])],[(0,[z1,z2,z3,z739,z5,z6]),(0,[z1,z740,z3,z17,z4,z5])],[(0,[z1,z470,z2,z3,z4,z11])],[(0,[z1,z2,z3,z4,z5,z741]),(0,[z1,z2,z4,z159,z349,z6])],[(0,[z1,z2,z3,z4,z5,z742]),(0,[z1,z2,z3,z4,z380,z6]),(0,[z1,z2,z3,z4,z67,z11])],[(0,[z1,z743,z2,z3,z4,z6]),(0,[z309,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z744])],[(1,[z2,z745,z4,z5,z6]),(0,[z1,z2,z3,z4,z746,z6]),(0,[z1,z25,z79,z17,z4,z5]),(0,[z1,z2,z3,z4,z5,z747]),(0,[z748,z2,z3,z4,z5,z11])],[(0,[z1,z25,z749,z4,z5,z6]),(0,[z1,z2,z450,z3,z4,z11])]],
   [[(0,[z1,z2,z3,z4,z86,z11]),(0,[z1,z2,z3,z4,z5,z750]),(0,[z751,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z752,z4,z5])],[(0,[z88,z8,z3,z4,z5,z11]),(0,[z1,z753,z3,z4,z5,z6]),(0,[z1,z2,z3,z754,z5,z6]),(0,[z1,z2,z3,z4,z5,z755]),(0,[z1,z2,z756,z4,z5,z6]),(0,[z1,z757,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z758]),(0,[z1,z2,z3,z4,z268,z11]),(0,[z1,z2,z3,z17,z4,z539]),(0,[z1,z2,z759,z4,z5,z6]),(0,[z1,z2,z3,z760,z5,z11]),(0,[z1,z2,z761,z17,z4,z5])],[(0,[z88,z527,z8,z3,z4,z5]),(0,[z1,z762,z3,z4,z5,z6]),(0,[z85,z2,z3,z4,z5,z129])],[(0,[z1,z235,z2,z3,z4,z11]),(0,[z2,z3,z734,z128,z5,z6]),(0,[z1,z2,z3,z681,z4,z11]),(1,[z1,z3,z4,z5,z730]),(0,[z1,z417,z3,z4,z5,z11]),(0,[z1,z359,z2,z3,z4,z234]),(0,[z81,z1,z2,z3,z17,z4]),(0,[z1,z2,z763,z4,z5,z11]),(0,[z2,z3,z4,z5,z764,z11])],[(0,[z88,z7,z8,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z765]),(0,[z1,z2,z3,z4,z5,z766]),(0,[z1,z47,z3,z4,z542,z6]),(0,[z1,z2,z3,z17,z4,z648])],[(0,[z1,z235,z2,z3,z4,z767]),(0,[z768,z217,z2,z3,z4,z5]),(0,[z101,z2,z3,z17,z4,z5])],[(0,[z1,z2,z3,z769,z4,z5]),(0,[z1,z2,z3,z4,z5,z770]),(0,[z1,z2,z4,z716,z5,z6])],[(0,[z1,z2,z3,z251,z588,z5]),(0,[z1,z2,z3,z4,z771,z6]),(0,[z1,z60,z3,z4,z5,z90]),(0,[z1,z2,z3,z4,z772,z5]),(0,[z1,z2,z3,z4,z111,z11])]],
   [[(0,[z1,z773,z3,z4,z5,z6]),(0,[z774,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z775,z6]),(0,[z1,z2,z3,z776,z4,z5])],[(0,[z1,z2,z3,z4,z5,z777]),(0,[z1,z2,z3,z4,z5,z778]),(0,[z85,z2,z3,z445,z4,z5]),(0,[z1,z2,z3,z4,z779,z6])],[(0,[z1,z2,z3,z4,z780,z6]),(0,[z1,z2,z179,z22,z5,z6]),(0,[z1,z2,z3,z4,z114,z234])],[(0,[z1,z25,z79,z537,z5,z6]),(0,[z781,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z251,z14,z5]),(0,[z1,z359,z2,z3,z4,z11])],[(0,[z1,z2,z3,z177,z5,z260])],[(0,[z1,z2,z3,z782,z5,z6]),(0,[z51,z2,z3,z17,z128,z5]),(0,[z1,z783,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z784,z11]),(0,[z1,z2,z17,z4,z785,z5])],[(0,[z1,z2,z3,z4,z786,z6]),(0,[z1,z2,z3,z4,z5,z787]),(0,[z1,z2,z788,z3,z4,z5]),(0,[z789,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z9,z5]),(0,[z1,z2,z3,z17,z4,z258]),(0,[z790,z1,z2,z3,z4,z5])]],
   [[(0,[z1,z7,z2,z276,z3,z6]),(0,[z1,z791,z3,z4,z5,z6]),(0,[z1,z2,z3,z792,z5,z6]),(0,[z1,z136,z3,z4,z284,z6]),(0,[z1,z2,z145,z3,z32,z11])],[(0,[z1,z2,z3,z793,z4,z5]),(0,[z1,z2,z3,z4,z794,z5]),(0,[z207,z217,z3,z70,z5,z6])],[(0,[z1,z2,z3,z795,z5,z6]),(0,[z1,z2,z3,z796,z5,z6]),(0,[z1,z2,z3,z4,z5,z797]),(0,[z1,z2,z3,z4,z339,z11])],[(0,[z1,z7,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z798]),(0,[z1,z2,z799,z4,z5,z6]),(0,[z1,z2,z3,z4,z800,z5]),(0,[z801,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z376,z32,z11])],[(0,[z802,z1,z2,z3,z4,z5]),(0,[z1,z47,z3,z4,z72,z11]),(0,[z1,z2,z3,z4,z40,z5])],[(0,[z1,z2,z3,z803,z4,z5]),(0,[z1,z235,z377,z2,z4,z6]),(0,[z1,z2,z3,z804,z4,z5]),(0,[z85,z2,z98,z3,z4,z5]),(0,[z1,z2,z3,z92,z268,z6])],[(0,[z1,z2,z3,z4,z5,z805]),(0,[z806,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z177,z5,z80])],[(0,[z1,z2,z3,z4,z5,z807]),(0,[z217,z2,z3,z4,z5,z11]),(0,[z1,z2,z4,z40,z159,z5]),(0,[z1,z2,z169,z17,z4,z5]),(0,[z1,z740,z3,z4,z5,z6]),(0,[z1,z2,z3,z808,z4,z5])]],
   [[(0,[z1,z2,z809,z3,z4,z5])],[(0,[z2,z810,z3,z4,z5,z6]),(0,[z1,z2,z3,z811,z4,z5]),(0,[z1,z812,z3,z4,z5,z6]),(0,[z1,z813,z2,z4,z5,z6]),(0,[z1,z2,z145,z3,z32,z198])],[(0,[z1,z2,z814,z4,z5,z6]),(0,[z2,z3,z4,z93,z129,z11]),(0,[z815,z2,z3,z4,z5,z11])],[(0,[z1,z2,z3,z4,z5,z816]),(0,[z1,z89,z163,z162,z5,z6]),(0,[z1,z3,z4,z151,z71,z6]),(0,[z1,z2,z3,z817,z5,z6]),(0,[z1,z417,z145,z3,z32,z6])],[(0,[z1,z818,z2,z3,z4,z5]),(0,[z1,z25,z79,z4,z5,z6])],[(0,[z82,z1,z2,z3,z5,z6]),(0,[z85,z2,z3,z4,z5,z742]),(0,[z1,z2,z3,z819,z5,z6]),(0,[z1,z668,z2,z3,z4,z11]),(0,[z1,z47,z3,z163,z4,z11]),(0,[z1,z2,z3,z251,z234,z80])],[(0,[z1,z2,z3,z4,z5,z820]),(0,[z1,z2,z3,z4,z821,z5]),(0,[z1,z2,z3,z4,z185,z11]),(0,[z1,z2,z3,z4,z822,z6]),(0,[z1,z2,z3,z92,z93,z11]),(0,[z1,z2,z3,z4,z823,z93])],[(0,[z1,z2,z3,z4,z5,z824]),(0,[z1,z59,z583,z4,z5,z6]),(0,[z1,z2,z3,z482,z5,z11]),(0,[z1,z417,z3,z22,z5,z6])]],
   [[(0,[z52,z8,z3,z4,z5,z6]),(0,[z2,z3,z745,z4,z5,z6]),(0,[z1,z2,z608,z3,z4,z11]),(0,[z1,z2,z3,z4,z825,z5]),(0,[z1,z2,z3,z4,z462,z11]),(0,[z1,z2,z3,z826,z5,z6]),(0,[z1,z2,z206,z4,z5,z549])],[(0,[z48,z2,z3,z4,z245,z6]),(0,[z1,z2,z3,z4,z827,z6]),(0,[z1,z520,z2,z3,z17,z4]),(0,[z1,z417,z3,z4,z32,z11])],[(0,[z1,z2,z3,z4,z5,z828]),(0,[z1,z2,z3,z251,z546,z5]),(0,[z330,z1,z3,z4,z5,z284])],[(0,[z1,z829,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z38]),(0,[z1,z59,z2,z537,z5,z6]),(0,[z1,z2,z3,z4,z5,z830]),(0,[z1,z136,z3,z308,z4,z151]),(0,[z684,z1,z2,z49,z5,z6])],[(0,[z1,z2,z831,z4,z5,z6]),(0,[z1,z2,z3,z832,z4,z5]),(0,[z1,z417,z3,z49,z5,z6]),(0,[z1,z2,z96,z4,z144,z11])],[(0,[z1,z2,z3,z4,z632,z11]),(0,[z1,z2,z4,z5,z833,z124]),(0,[z1,z2,z3,z4,z834,z5])],[(0,[z1,z2,z3,z308,z4,z5]),(0,[z1,z2,z719,z49,z5,z6])],[(0,[z1,z2,z3,z4,z835,z6]),(0,[z1,z59,z240,z4,z5,z11]),(0,[z256,z1,z2,z4,z40,z5]),(1,[z1,z2,z4,z5,z833])]],
   [[(0,[z85,z2,z3,z4,z5,z117]),(0,[z1,z3,z749,z4,z5,z6]),(0,[z1,z3,z4,z836,z5,z6]),(0,[z1,z2,z3,z837,z4,z5])],[(0,[z1,z2,z4,z838,z5,z6]),(0,[z1,z2,z3,z17,z4,z703]),(0,[z1,z2,z3,z839,z5,z6]),(0,[z1,z2,z4,z840,z5,z6]),(0,[z1,z3,z17,z4,z5,z376])],[(0,[z1,z2,z3,z841,z4,z6]),(0,[z139,z1,z2,z3,z4,z380]),(0,[z1,z2,z206,z4,z5,z6]),(0,[z1,z2,z21,z49,z5,z11])],[(0,[z1,z2,z3,z4,z5,z842]),(0,[z1,z2,z3,z4,z5,z843]),(0,[z1,z2,z3,z4,z5,z844]),(0,[z1,z89,z3,z490,z5,z6]),(0,[z2,z3,z4,z5,z845,z6])],[(0,[z846,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z847]),(0,[z1,z2,z3,z4,z848,z6]),(1,[z1,z3,z4,z779,z6]),(0,[z1,z2,z3,z4,z5,z849]),(1,[z1,z417,z3,z4,z11])],[(0,[z1,z2,z3,z4,z850,z6]),(0,[z1,z2,z3,z4,z5,z851]),(0,[z207,z1,z3,z17,z70,z5]),(0,[z1,z2,z3,z852,z4,z5]),(0,[z140,z2,z3,z4,z5,z11])],[(0,[z1,z2,z3,z4,z5,z853]),(0,[z1,z2,z3,z854,z4,z6]),(0,[z1,z2,z855,z4,z5,z6]),(0,[z1,z2,z3,z93,z32,z11])],[(0,[z76,z2,z745,z4,z5,z6]),(0,[z2,z3,z4,z856,z5,z6]),(0,[z2,z3,z4,z5,z742,z117]),(0,[z1,z2,z3,z4,z534,z11]),(0,[z1,z2,z3,z4,z234,z11]),(0,[z1,z2,z365,z4,z234,z6]),(0,[z1,z2,z3,z251,z834,z5])]],
   [[(0,[z1,z43,z235,z2,z4,z6]),(0,[z1,z2,z3,z4,z5,z147]),(0,[z1,z3,z163,z5,z421,z6]),(0,[z1,z2,z4,z5,z857,z11])],[(0,[z1,z2,z3,z858,z4,z5]),(0,[z1,z2,z3,z4,z5,z859]),(0,[z1,z2,z4,z159,z5,z6])],[(0,[z2,z3,z4,z734,z5,z6]),(0,[z860,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z861]),(0,[z1,z2,z3,z22,z32,z11])],[(0,[z82,z1,z2,z527,z3,z5]),(0,[z1,z2,z862,z3,z4,z5]),(0,[z1,z3,z4,z5,z863,z11])],[(0,[z1,z2,z3,z864,z5,z6]),(0,[z1,z2,z3,z17,z4,z524])],[(0,[z1,z2,z3,z4,z865,z6]),(0,[z1,z2,z3,z4,z866,z5]),(0,[z1,z2,z3,z251,z5,z80])],[(0,[z75,z2,z212,z17,z4,z5]),(0,[z1,z867,z3,z4,z5,z6]),(0,[z1,z868,z2,z3,z4,z5]),(0,[z140,z136,z2,z3,z4,z11]),(0,[z1,z2,z456,z3,z114,z5])],[(0,[z2,z3,z4,z245,z150,z6]),(0,[z1,z2,z3,z537,z5,z11]),(0,[z1,z2,z869,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z870]),(0,[z1,z2,z3,z49,z32,z11]),(0,[z1,z2,z3,z808,z4,z11]),(0,[z140,z2,z3,z4,z5,z373])]],
   [[(0,[z82,z1,z2,z3,z17,z5]),(0,[z76,z2,z126,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z871]),(0,[z127,z217,z2,z3,z5,z6]),(0,[z1,z47,z688,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z872])],[(0,[z1,z2,z276,z3,z5,z6]),(0,[z1,z2,z3,z873,z5,z6]),(0,[z1,z2,z3,z4,z874,z6])],[(0,[z48,z2,z3,z17,z4,z245]),(0,[z875,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z834,z5])],[(0,[z1,z2,z3,z4,z876,z6]),(0,[z1,z89,z3,z163,z5,z6]),(0,[z139,z1,z3,z4,z5,z730]),(0,[z1,z2,z130,z49,z5,z6]),(0,[z1,z2,z365,z4,z5,z11]),(0,[z438,z2,z3,z445,z4,z5])],[(0,[z51,z2,z3,z128,z5,z11]),(0,[z1,z55,z2,z220,z5,z6]),(0,[z2,z3,z4,z94,z129,z11])],[(0,[z1,z2,z3,z4,z5,z877]),(0,[z127,z2,z3,z188,z5,z6])],[(0,[z84,z2,z3,z4,z5,z742]),(0,[z1,z2,z3,z17,z808,z4])],[(0,[z878,z1,z2,z3,z4,z5]),(0,[z1,z366,z2,z3,z4,z380]),(0,[z1,z2,z3,z302,z17,z5]),(0,[z140,z2,z3,z4,z93,z11]),(0,[z1,z2,z4,z5,z879,z11]),(0,[z1,z508,z2,z4,z299,z5])]],
   [[(0,[z1,z2,z3,z4,z71,z11]),(0,[z1,z520,z2,z3,z4,z11])],[(0,[z82,z1,z7,z2,z3,z6]),(0,[z1,z2,z3,z880,z5,z6]),(0,[z140,z2,z3,z4,z5,z129])],[(0,[z1,z2,z3,z4,z5,z881]),(0,[z1,z2,z3,z882,z5,z6]),(0,[z729,z2,z3,z4,z5,z6]),(0,[z1,z55,z2,z4,z143,z6]),(0,[z1,z2,z3,z4,z5,z164]),(0,[z1,z2,z3,z251,z349,z80])],[(0,[z88,z235,z8,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z883]),(0,[z1,z136,z47,z3,z4,z11])],[(0,[z1,z884,z2,z4,z5,z6]),(0,[z2,z3,z4,z5,z742,z6]),(0,[z1,z2,z616,z4,z5,z124]),(0,[z1,z2,z96,z302,z144,z6])],[(0,[z1,z2,z3,z885,z5,z6]),(0,[z146,z1,z7,z2,z3,z4]),(0,[z886,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z142,z11]),(0,[z139,z1,z520,z3,z4,z10]),(0,[z1,z2,z21,z40,z49,z5]),(0,[z1,z2,z4,z40,z5,z124]),(0,[z1,z2,z3,z4,z5,z887]),(0,[z1,z100,z2,z3,z4,z11])],[(0,[z1,z888,z2,z4,z5,z6]),(0,[z1,z2,z21,z719,z5,z6]),(0,[z1,z3,z4,z5,z889,z6])],[(0,[z1,z2,z3,z4,z5,z11]),(0,[z51,z183,z2,z3,z128,z5]),(0,[z1,z2,z3,z4,z5,z213]),(0,[z1,z2,z3,z890,z4,z6]),(0,[z207,z1,z3,z384,z5,z6]),(0,[z1,z2,z3,z4,z97,z11]),(0,[z1,z2,z3,z891,z5,z6]),(0,[z256,z1,z2,z4,z5,z224]),(0,[z1,z2,z551,z4,z5,z174]),(0,[z1,z16,z3,z252,z4,z5])]],
   [[(0,[z1,z2,z3,z346,z4,z11]),(0,[z1,z2,z892,z4,z5,z6]),(0,[z1,z2,z3,z4,z221,z5]),(0,[z1,z2,z4,z5,z833,z6])],[(0,[z1,z2,z3,z4,z5,z767]),(0,[z1,z2,z3,z5,z893,z6]),(0,[z1,z2,z3,z734,z5,z6]),(0,[z1,z59,z749,z4,z5,z6]),(0,[z894,z1,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z895]),(0,[z896,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z306,z11]),(0,[z1,z137,z2,z49,z5,z6])],[(0,[z1,z2,z3,z4,z897,z6]),(0,[z140,z2,z3,z4,z32,z11])],[(0,[z1,z2,z898,z3,z4,z6]),(0,[z1,z59,z335,z4,z5,z6]),(0,[z1,z2,z749,z4,z5,z6]),(0,[z1,z2,z3,z4,z899,z6])],[(0,[z748,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z210,z93,z6])],[(0,[z1,z2,z3,z4,z5,z900]),(0,[z1,z749,z240,z4,z5,z6]),(0,[z1,z2,z3,z4,z901,z6]),(0,[z1,z2,z145,z3,z17,z32]),(0,[z902,z2,z3,z4,z5,z11])],[(0,[z1,z235,z2,z276,z3,z6]),(0,[z140,z47,z2,z3,z4,z11]),(0,[z1,z2,z206,z17,z4,z5])]],
   [[(0,[z88,z8,z3,z4,z5,z6]),(0,[z1,z2,z745,z4,z5,z6]),(0,[z1,z2,z3,z4,z903,z5]),(0,[z1,z2,z904,z4,z5,z6]),(0,[z1,z2,z3,z760,z5,z6]),(0,[z1,z2,z3,z4,z5,z198]),(0,[z1,z2,z3,z177,z32,z11])],[(0,[z1,z377,z2,z276,z5,z6]),(0,[z84,z597,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z200]),(0,[z1,z3,z4,z779,z72,z6]),(0,[z1,z3,z4,z5,z730,z90])],[(0,[z1,z235,z2,z3,z4,z6]),(0,[z1,z417,z3,z4,z5,z6]),(0,[z1,z2,z905,z4,z5,z6]),(0,[z1,z2,z763,z4,z5,z6]),(0,[z1,z2,z551,z153,z4,z5])],[(0,[z1,z2,z4,z906,z5,z6]),(0,[z84,z2,z3,z4,z5,z181])],[(0,[z1,z2,z907,z3,z5,z6]),(0,[z1,z2,z276,z3,z17,z5]),(0,[z75,z2,z212,z4,z5,z6]),(0,[z1,z2,z719,z4,z5,z6]),(0,[z1,z2,z365,z4,z349,z6]),(0,[z1,z2,z3,z4,z349,z11])],[(0,[z1,z2,z3,z908,z5,z6]),(0,[z1,z2,z3,z17,z537,z5])],[(0,[z18,z810,z3,z4,z5,z6]),(0,[z51,z2,z3,z734,z5,z6])],[(0,[z1,z2,z3,z4,z5,z909]),(0,[z1,z2,z3,z261,z4,z5]),(0,[z1,z2,z3,z4,z5,z910]),(0,[z1,z2,z169,z5,z32,z6]),(0,[z1,z2,z206,z145,z32,z6])]],
   [[(0,[z1,z2,z4,z5,z911,z6]),(0,[z1,z366,z2,z3,z4,z11]),(0,[z1,z2,z912,z4,z5,z6])],[(0,[z1,z2,z3,z913,z4,z6]),(0,[z1,z2,z3,z4,z5,z914]),(0,[z1,z2,z3,z4,z915,z6]),(0,[z207,z1,z3,z836,z5,z6]),(0,[z136,z2,z3,z4,z129,z11]),(0,[z1,z2,z3,z4,z460,z11]),(0,[z140,z2,z3,z4,z5,z124]),(0,[z81,z1,z2,z3,z4,z111])],[(0,[z207,z1,z2,z162,z5,z6])],[(0,[z82,z2,z3,z128,z5,z6]),(0,[z1,z916,z3,z4,z5,z6]),(0,[z917,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z918]),(0,[z1,z2,z3,z4,z919,z6])],[(0,[z2,z3,z4,z5,z181,z429]),(0,[z1,z2,z3,z920,z5,z6]),(0,[z1,z2,z921,z4,z5,z6]),(0,[z1,z2,z26,z22,z5,z6]),(0,[z1,z922,z3,z17,z4,z5])],[(0,[z1,z7,z2,z527,z3,z4]),(0,[z76,z2,z126,z17,z4,z5]),(0,[z140,z2,z3,z4,z5,z106]),(0,[z1,z3,z4,z5,z784,z6])],[(0,[z1,z2,z3,z4,z5,z923]),(0,[z1,z377,z2,z4,z5,z11]),(0,[z1,z2,z3,z4,z924,z5]),(0,[z1,z2,z190,z49,z5,z6]),(0,[z925,z2,z3,z4,z5,z6]),(0,[z140,z2,z3,z17,z4,z5])],[(0,[z1,z2,z145,z3,z32,z6])]],
   [[(0,[z1,z2,z926,z3,z5,z6]),(0,[z1,z3,z4,z927,z5,z6]),(0,[z1,z928,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z376,z11])],[(0,[z127,z2,z416,z3,z5,z6]),(0,[z1,z929,z3,z4,z5,z6]),(0,[z1,z930,z3,z4,z5,z6]),(0,[z189,z140,z2,z3,z4,z5])],[(0,[z1,z931,z2,z3,z4,z6]),(0,[z1,z7,z2,z3,z17,z4]),(0,[z1,z2,z3,z4,z5,z932]),(0,[z1,z2,z933,z4,z5,z6]),(0,[z1,z417,z2,z3,z4,z11])],[(0,[z1,z2,z3,z934,z4,z6]),(0,[z1,z2,z3,z935,z5,z6]),(0,[z207,z1,z3,z70,z5,z11]),(0,[z1,z47,z3,z4,z72,z6]),(0,[z139,z1,z3,z4,z5,z10])],[(0,[z1,z2,z370,z17,z4,z5]),(0,[z1,z2,z3,z4,z5,z936]),(0,[z1,z2,z3,z4,z937,z6]),(0,[z140,z2,z3,z177,z4,z5])],[(0,[z1,z43,z2,z4,z5,z11]),(0,[z1,z2,z3,z938,z4,z6]),(0,[z105,z2,z3,z4,z24,z213]),(0,[z1,z2,z3,z4,z5,z939]),(0,[z1,z136,z3,z4,z151,z200]),(0,[z139,z140,z2,z3,z4,z5])],[(0,[z940,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z941])],[(0,[z146,z88,z8,z3,z4,z5]),(0,[z140,z2,z3,z4,z5,z117]),(0,[z1,z2,z3,z302,z5,z6])]],
   [[(0,[z1,z2,z942,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z943]),(0,[z1,z2,z3,z944,z4,z5]),(0,[z1,z2,z3,z4,z5,z945]),(0,[z1,z2,z41,z3,z4,z234]),(0,[z1,z417,z3,z4,z6,z11]),(0,[z140,z2,z3,z4,z94,z11])],[(0,[z1,z2,z3,z946,z5,z6]),(0,[z1,z947,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z948,z5]),(0,[z1,z2,z169,z4,z5,z198]),(0,[z815,z2,z3,z4,z5,z6]),(0,[z1,z359,z2,z456,z3,z5])],[(0,[z1,z377,z2,z527,z4,z5]),(0,[z1,z2,z3,z949,z4,z5]),(0,[z1,z2,z3,z4,z5,z950]),(0,[z1,z2,z3,z4,z5,z951]),(0,[z1,z2,z3,z4,z380,z11]),(0,[z1,z2,z3,z302,z5,z91]),(0,[z1,z2,z3,z952,z4,z5]),(0,[z1,z2,z3,z4,z381,z11])],[(0,[z1,z2,z3,z5,z953,z6]),(0,[z1,z2,z3,z954,z5,z6]),(0,[z1,z2,z3,z4,z716,z6]),(0,[z1,z2,z145,z169,z32,z6]),(0,[z955,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z125,z11]),(0,[z1,z2,z3,z320,z4,z11]),(0,[z1,z2,z3,z302,z5,z30]),(0,[z1,z2,z165,z3,z17,z4]),(0,[z1,z2,z365,z17,z4,z5])],[(0,[z1,z956,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z181,z106]),(0,[z1,z2,z3,z4,z5,z957]),(0,[z1,z2,z958,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z959])],[(0,[z139,z1,z673,z3,z4,z5]),(0,[z1,z2,z3,z482,z5,z6]),(1,[z1,z749,z4,z5,z6]),(0,[z1,z960,z3,z4,z5,z6]),(0,[z140,z2,z3,z4,z5,z174]),(0,[z1,z2,z3,z4,z32,z198]),(1,[z1,z2,z3,z808,z4]),(0,[z2,z3,z4,z5,z961,z11])],[(0,[z962,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z963,z5]),(0,[z2,z3,z4,z245,z856,z6]),(0,[z1,z483,z2,z3,z4,z11])]],
   [[],[(0,[z1,z2,z3,z4,z964,z6]),(0,[z207,z1,z636,z3,z5,z6]),(0,[z1,z2,z21,z17,z49,z5]),(0,[z1,z2,z3,z220,z5,z11])],[(0,[z1,z2,z3,z4,z5,z965]),(0,[z1,z966,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z967]),(0,[z1,z2,z407,z4,z5,z124])],[(0,[z968,z1,z2,z3,z4,z5]),(0,[z1,z47,z2,z3,z4,z200])],[(0,[z1,z818,z7,z2,z3,z4]),(0,[z1,z2,z4,z5,z969,z6]),(0,[z1,z2,z3,z4,z5,z970]),(0,[z1,z89,z3,z836,z5,z6]),(0,[z1,z2,z3,z4,z405,z11]),(0,[z1,z2,z169,z92,z5,z6]),(0,[z140,z422,z2,z3,z4,z5])],[(0,[z88,z8,z3,z17,z4,z5]),(0,[z1,z2,z3,z971,z5,z6]),(0,[z1,z2,z3,z4,z408,z11]),(0,[z1,z2,z3,z4,z5,z972]),(0,[z1,z89,z2,z162,z5,z6])],[(0,[z1,z2,z3,z836,z5,z6]),(0,[z1,z422,z3,z4,z5,z90]),(0,[z774,z2,z3,z4,z5,z11])],[(0,[z1,z2,z26,z22,z17,z5]),(0,[z1,z417,z3,z17,z4,z5])]],
   [[(0,[z1,z2,z3,z4,z5,z973]),(0,[z974,z2,z3,z4,z5,z6]),(0,[z1,z55,z2,z17,z4,z143])],[(0,[z1,z2,z3,z4,z5,z975]),(0,[z1,z2,z3,z976,z5,z6]),(0,[z1,z47,z3,z17,z4,z72]),(0,[z1,z3,z4,z5,z730,z6])],[(0,[z1,z2,z4,z977,z5,z6]),(0,[z1,z2,z3,z4,z255,z11]),(0,[z1,z2,z3,z978,z4,z5]),(0,[z1,z2,z3,z4,z171,z11]),(0,[z1,z922,z3,z4,z5,z6]),(0,[z1,z2,z374,z4,z5,z174]),(0,[z781,z2,z3,z4,z5,z11])],[(0,[z1,z2,z3,z4,z259,z11]),(0,[z1,z979,z3,z4,z5,z11])],[(0,[z82,z217,z2,z3,z5,z6]),(0,[z1,z980,z3,z4,z5,z6]),(0,[z140,z2,z3,z4,z5,z6]),(0,[z207,z1,z47,z3,z4,z11]),(0,[z1,z2,z3,z4,z823,z11]),(0,[z2,z3,z4,z5,z981,z11])],[(0,[z1,z982,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z983]),(0,[z1,z2,z3,z4,z611,z11])],[(0,[z1,z2,z984,z4,z5,z6]),(0,[z1,z2,z3,z4,z234,z6]),(0,[z140,z2,z3,z17,z4,z11]),(0,[z1,z2,z17,z4,z985,z5])],[(0,[z1,z2,z527,z276,z3,z5]),(0,[z18,z19,z3,z4,z5,z11]),(0,[z85,z2,z3,z4,z5,z665]),(0,[z986,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z857,z6])]],
   [[(0,[z1,z2,z3,z987,z5,z6])],[(0,[z1,z7,z2,z3,z4,z11]),(0,[z801,z2,z3,z4,z5,z11])],[(0,[z1,z2,z3,z988,z5,z6]),(0,[z1,z2,z3,z4,z446,z11]),(0,[z33,z1,z2,z3,z372,z5]),(0,[z1,z2,z370,z4,z5,z6]),(0,[z989,z2,z3,z4,z5,z6])],[(0,[z140,z2,z3,z251,z4,z5]),(0,[z121,z1,z2,z4,z5,z224])],[(0,[z1,z2,z3,z4,z5,z990]),(0,[z1,z2,z26,z481,z5,z6]),(0,[z1,z2,z3,z4,z702,z11])],[(0,[z140,z136,z2,z3,z4,z6]),(0,[z991,z1,z2,z3,z4,z5]),(0,[z81,z1,z2,z3,z808,z4]),(0,[z1,z2,z3,z515,z546,z5])],[(0,[z1,z2,z3,z4,z992,z6]),(0,[z127,z2,z3,z17,z188,z5]),(0,[z1,z2,z3,z808,z4,z6]),(0,[z1,z929,z3,z17,z4,z5]),(0,[z1,z930,z3,z17,z4,z5])],[(0,[z1,z2,z993,z4,z5,z6]),(0,[z1,z2,z3,z4,z994,z6]),(0,[z1,z2,z303,z49,z5,z6]),(0,[z1,z2,z3,z17,z4,z274])]],
   [[(0,[z995,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z461,z11])],[(0,[z1,z2,z3,z482,z17,z5]),(0,[z2,z3,z4,z32,z129,z11]),(0,[z1,z2,z3,z817,z5,z11])],[(0,[z1,z2,z996,z4,z5,z6]),(1,[z2,z3,z4,z856,z6]),(0,[z1,z2,z3,z4,z997,z6]),(0,[z1,z25,z79,z4,z5,z11]),(0,[z1,z3,z4,z779,z5,z6]),(0,[z1,z2,z365,z4,z5,z6]),(0,[z1,z2,z3,z738,z5,z6])],[(0,[z82,z1,z2,z3,z5,z11]),(0,[z51,z2,z3,z128,z5,z6]),(0,[z217,z2,z3,z17,z4,z5])],[(0,[z256,z1,z2,z202,z4,z5]),(0,[z1,z2,z17,z4,z159,z5])],[(0,[z19,z810,z3,z4,z5,z6]),(0,[z309,z1,z2,z21,z49,z5]),(0,[z189,z1,z2,z3,z15,z5]),(0,[z1,z366,z3,z402,z4,z5])],[(0,[z1,z2,z4,z5,z879,z6]),(0,[z1,z2,z3,z361,z4,z11]),(0,[z33,z1,z2,z3,z15,z5])],[(0,[z1,z2,z3,z998,z4,z5]),(0,[z76,z2,z126,z4,z5,z147]),(0,[z327,z1,z2,z3,z17,z4]),(0,[z1,z520,z2,z3,z4,z6])]],
   [[(1,[z810,z3,z4,z5,z6]),(0,[z105,z2,z3,z4,z856,z6]),(0,[z1,z3,z4,z5,z10,z730])],[(0,[z1,z999,z3,z4,z5,z6]),(0,[z1000,z2,z3,z4,z5,z6]),(0,[z101,z2,z3,z4,z5,z11]),(0,[z1,z2,z3,z4,z1001,z5])],[(0,[z1002,z1,z2,z3,z4,z5]),(0,[z1003,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1004]),(0,[z81,z1,z417,z3,z4,z6])],[(0,[z1,z2,z1005,z4,z5,z6]),(0,[z1,z136,z2,z3,z4,z11]),(0,[z1,z2,z49,z5,z259,z6]),(0,[z1,z2,z3,z5,z899,z6])],[(0,[z1,z2,z1006,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1007]),(0,[z1,z2,z1008,z4,z5,z6])],[(0,[z1009,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z486,z11]),(0,[z1,z2,z3,z4,z5,z1010]),(0,[z2,z3,z4,z5,z764,z6]),(0,[z1,z2,z3,z834,z5,z6])],[(0,[z1,z2,z1011,z4,z5,z6]),(0,[z84,z1,z2,z3,z4,z234]),(0,[z1,z2,z3,z4,z5,z1012]),(0,[z1,z3,z4,z151,z779,z6]),(0,[z256,z1,z2,z3,z4,z234]),(0,[z1,z2,z3,z4,z1013,z5])],[(0,[z82,z88,z8,z3,z5,z6]),(0,[z1,z2,z3,z4,z1014,z6]),(0,[z1,z2,z1015,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z1016]),(0,[z1,z2,z1017,z4,z5,z6]),(0,[z47,z2,z3,z4,z129,z11])]],
   [[(0,[z1,z2,z3,z1018,z5,z6]),(0,[z1,z2,z3,z1019,z4,z5]),(0,[z1,z3,z163,z836,z5,z6]),(0,[z2,z3,z4,z5,z129,z11])],[(0,[z1,z2,z4,z5,z1020,z6]),(0,[z33,z1,z2,z3,z197,z5])],[(0,[z1,z1021,z3,z4,z5,z6]),(0,[z511,z2,z3,z291,z4,z5])],[(0,[z1,z43,z2,z276,z5,z6]),(0,[z84,z1,z2,z4,z159,z5]),(0,[z1,z59,z240,z17,z4,z5]),(0,[z1022,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1023,z5]),(0,[z256,z1,z2,z4,z159,z5]),(0,[z1,z2,z3,z4,z499,z11]),(0,[z717,z2,z3,z4,z5,z11])],[(0,[z1,z235,z2,z527,z3,z4]),(0,[z1,z47,z3,z4,z72,z28]),(0,[z1,z1024,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z93,z11])],[(0,[z82,z1,z43,z2,z5,z6]),(0,[z1,z561,z2,z3,z4,z11]),(0,[z1,z1025,z3,z4,z5,z6]),(0,[z84,z2,z3,z4,z5,z354]),(0,[z1,z136,z2,z3,z4,z200]),(0,[z1,z2,z96,z220,z144,z6])],[(0,[z88,z377,z8,z4,z5,z6]),(0,[z140,z47,z2,z3,z4,z6]),(0,[z1,z136,z3,z4,z151,z11]),(0,[z1,z2,z3,z4,z5,z730])],[(0,[z1,z2,z3,z4,z5,z1026]),(0,[z207,z1,z3,z205,z5,z6]),(0,[z1,z2,z3,z4,z823,z5]),(0,[z1,z2,z4,z159,z5,z11])]],
   [[(0,[z1,z2,z4,z720,z5,z11])],[(0,[z1,z2,z4,z162,z5,z11]),(0,[z1,z2,z3,z4,z1027,z6]),(0,[z1,z2,z206,z4,z5,z198]),(0,[z1,z2,z1028,z4,z5,z6]),(0,[z132,z2,z3,z4,z5,z129])],[(0,[z127,z2,z3,z444,z5,z6]),(0,[z1,z2,z3,z4,z1029,z6]),(0,[z1,z2,z3,z4,z5,z1030]),(0,[z1,z2,z3,z555,z4,z11]),(0,[z1,z2,z3,z1031,z4,z5])],[(0,[z1,z2,z3,z4,z1032,z5]),(0,[z2,z3,z188,z734,z5,z6]),(0,[z1,z2,z3,z4,z5,z1033]),(0,[z1,z136,z422,z3,z4,z11]),(0,[z1,z2,z96,z4,z716,z6]),(0,[z1,z2,z4,z5,z174,z833]),(0,[z1,z2,z169,z4,z5,z11]),(0,[z1,z2,z3,z4,z349,z6])],[(0,[z1,z235,z2,z3,z4,z842]),(0,[z1034,z1,z2,z3,z4,z5]),(1,[z1,z2,z3,z899,z6])],[(0,[z1,z2,z3,z4,z5,z1035]),(0,[z1,z2,z3,z17,z4,z150]),(0,[z135,z1,z2,z49,z5,z6]),(0,[z1,z2,z3,z4,z5,z1036]),(0,[z1,z2,z3,z4,z93,z198]),(0,[z33,z140,z2,z3,z4,z5])],[(0,[z768,z1,z2,z3,z4,z5])],[(0,[z1,z136,z439,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z1037]),(0,[z1,z55,z2,z4,z358,z6]),(0,[z1,z2,z3,z92,z93,z36])]],
   [[(0,[z1,z2,z3,z1038,z5,z6]),(0,[z1,z2,z3,z1039,z4,z5]),(0,[z1,z2,z3,z4,z5,z1040]),(0,[z105,z2,z3,z4,z24,z11]),(0,[z1,z2,z498,z49,z5,z6]),(0,[z1,z89,z3,z17,z163,z5]),(0,[z1,z2,z1041,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z833]),(0,[z1,z2,z3,z4,z32,z11]),(0,[z1,z2,z3,z114,z834,z5])],[(0,[z217,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z429]),(0,[z896,z217,z2,z3,z4,z5]),(0,[z1,z2,z3,z808,z4,z94])],[(1,[z2,z3,z4,z5,z742]),(0,[z1042,z1,z2,z3,z4,z5])],[(0,[z1,z2,z1043,z4,z5,z6]),(0,[z127,z2,z3,z188,z5,z11]),(0,[z1,z2,z3,z4,z5,z1044]),(0,[z1,z2,z1045,z4,z5,z6]),(0,[z1,z2,z4,z716,z144,z6]),(0,[z1,z55,z2,z4,z143,z164])],[(0,[z1,z1046,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z45,z11]),(0,[z51,z217,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z1047]),(0,[z1,z2,z3,z4,z1048,z5]),(0,[z1,z47,z2,z3,z4,z11]),(0,[z1,z47,z3,z4,z72,z97]),(0,[z1,z2,z3,z17,z220,z5]),(0,[z330,z140,z2,z3,z4,z5])],[(0,[z1,z377,z2,z4,z5,z6]),(0,[z1049,z1,z2,z3,z4,z5])],[(0,[z1,z1050,z2,z3,z4,z5]),(0,[z1,z2,z4,z1051,z5,z6]),(0,[z1,z2,z3,z4,z5,z1052])],[(0,[z82,z1,z235,z2,z3,z6]),(0,[z1,z2,z3,z4,z1053,z6]),(0,[z2,z3,z4,z5,z181,z742]),(0,[z1,z2,z3,z4,z542,z11]),(0,[z1,z3,z4,z5,z376,z6]),(0,[z1,z2,z3,z4,z5,z1054]),(0,[z1,z2,z3,z880,z5,z11])]],
   [[(0,[z146,z1,z43,z2,z4,z5]),(0,[z146,z1,z377,z2,z4,z5]),(0,[z82,z146,z1,z2,z3,z5]),(0,[z1,z2,z3,z4,z5,z1055]),(0,[z1056,z2,z3,z4,z5,z6]),(0,[z1,z2,z41,z4,z159,z5]),(0,[z1,z2,z3,z92,z93,z6])],[(0,[z1,z25,z79,z482,z5,z6]),(0,[z1,z2,z3,z899,z32,z6]),(0,[z1,z2,z3,z17,z4,z349])],[(0,[z207,z1,z3,z70,z5,z6]),(0,[z1057,z1,z2,z3,z4,z5]),(0,[z33,z1,z2,z3,z834,z5])],[(0,[z1,z2,z3,z4,z1058,z6]),(0,[z1,z2,z3,z4,z5,z1059]),(0,[z1,z2,z3,z4,z5,z1060]),(0,[z1,z2,z541,z22,z5,z6]),(0,[z1,z2,z1061,z4,z5,z6])],[(0,[z1,z43,z2,z527,z4,z5]),(0,[z18,z77,z3,z4,z5,z6]),(0,[z140,z2,z3,z4,z5,z181]),(0,[z1,z3,z836,z70,z5,z6]),(0,[z1,z136,z3,z4,z779,z6]),(1,[z1,z2,z719,z5,z6]),(0,[z1,z2,z145,z3,z899,z6])],[(0,[z51,z2,z3,z9,z128,z5]),(0,[z1,z2,z3,z4,z5,z1062])],[(0,[z1,z25,z4,z490,z5,z6]),(0,[z1,z2,z3,z4,z5,z1063]),(0,[z1,z2,z96,z4,z144,z6]),(0,[z1,z2,z892,z4,z5,z11])],[(0,[z2,z3,z4,z5,z129,z429])]],
   [[(0,[z1,z2,z3,z4,z5,z1064]),(0,[z85,z1,z2,z3,z4,z234]),(0,[z1,z136,z3,z17,z4,z151]),(0,[z1,z2,z3,z1065,z5,z6])],[(0,[z88,z276,z8,z3,z5,z6]),(0,[z1,z59,z240,z4,z5,z6]),(0,[z1,z2,z96,z4,z144,z91]),(0,[z1,z773,z3,z4,z5,z11])],[(0,[z1,z2,z3,z4,z5,z106]),(0,[z81,z1,z2,z3,z4,z97]),(0,[z1,z2,z4,z1066,z5,z6])],[(0,[z1,z2,z3,z17,z4,z5]),(0,[z1,z2,z96,z4,z144,z30]),(0,[z256,z1,z2,z4,z5,z833])],[(0,[z1,z2,z3,z1067,z4,z5]),(0,[z1,z47,z2,z3,z4,z910]),(0,[z1,z2,z21,z49,z5,z6]),(0,[z1,z2,z3,z4,z5,z1068]),(0,[z1,z2,z1069,z4,z5,z6])],[(0,[z1,z2,z4,z985,z5,z6]),(0,[z85,z1,z2,z4,z159,z5]),(0,[z1070,z2,z3,z4,z5,z6]),(0,[z1,z2,z17,z4,z162,z5]),(0,[z2,z3,z4,z5,z961,z6])],[(0,[z1,z2,z1071,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1072,z6]),(0,[z2,z126,z745,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1073])]],
   [[(0,[z1,z2,z4,z1074,z5,z6]),(0,[z1,z2,z3,z1075,z5,z6]),(0,[z1,z1076,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z34,z11]),(0,[z1077,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z220,z5,z6]),(0,[z1,z2,z3,z4,z577,z11])],[(0,[z1,z136,z3,z4,z284,z11]),(0,[z1,z2,z22,z719,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1078]),(0,[z1,z43,z7,z2,z4,z6]),(0,[z75,z2,z212,z4,z5,z11]),(0,[z1079,z2,z3,z4,z5,z6]),(0,[z140,z60,z2,z3,z4,z5]),(0,[z1,z2,z3,z17,z4,z380]),(0,[z1,z55,z2,z4,z221,z143]),(0,[z1,z2,z269,z3,z17,z4]),(0,[z140,z2,z3,z4,z5,z13]),(0,[z2,z3,z17,z4,z129,z11])],[(0,[z1,z136,z2,z3,z4,z106]),(0,[z1,z2,z3,z1080,z4,z5]),(0,[z1,z2,z3,z220,z5,z91])],[(0,[z1,z1081,z3,z4,z5,z6]),(0,[z139,z1,z3,z4,z10,z380]),(0,[z1,z16,z3,z4,z5,z10]),(0,[z33,z1,z2,z3,z114,z5]),(0,[z1,z2,z3,z17,z4,z465])],[(0,[z1,z2,z527,z3,z4,z5]),(0,[z76,z2,z126,z4,z5,z38]),(0,[z1082,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z220,z5,z30]),(0,[z1,z3,z4,z5,z863,z6]),(0,[z1,z2,z3,z4,z94,z11])],[(0,[z1,z2,z3,z4,z1083,z5]),(0,[z1,z2,z3,z4,z5,z1084]),(0,[z1,z2,z912,z4,z5,z11])],[(0,[z1,z2,z3,z4,z5,z1085]),(0,[z1,z89,z474,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z1086]),(0,[z1,z2,z3,z1087,z5,z6])]],
   [[],[(0,[z1,z2,z3,z4,z5,z1088]),(0,[z1,z2,z3,z537,z5,z6]),(0,[z2,z3,z4,z1089,z5,z6]),(0,[z1090,z1,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z1091]),(0,[z1,z2,z1092,z4,z5,z6]),(0,[z85,z2,z3,z4,z5,z429]),(0,[z1,z2,z26,z22,z5,z11]),(0,[z1,z979,z3,z4,z5,z6])],[(0,[z968,z1,z7,z2,z3,z4]),(0,[z2,z3,z4,z5,z981,z6])],[(0,[z207,z101,z3,z70,z5,z6])],[(0,[z1,z47,z3,z4,z779,z6])],[(0,[z18,z19,z3,z4,z5,z6]),(0,[z48,z2,z3,z4,z856,z6]),(0,[z1,z2,z3,z4,z1093,z6]),(0,[z1,z47,z204,z3,z4,z6]),(0,[z1,z2,z26,z532,z5,z6]),(0,[z1,z2,z3,z92,z899,z6])],[(0,[z1,z2,z3,z4,z1094,z5]),(0,[z1,z2,z3,z4,z5,z1095]),(0,[z1,z2,z3,z4,z5,z1096]),(0,[z84,z629,z2,z3,z4,z5]),(0,[z1097,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z28]),(0,[z1,z2,z357,z4,z144,z6]),(0,[z1,z2,z3,z4,z5,z549])]],
   [[(0,[z1,z2,z1098,z3,z4,z6]),(0,[z1,z1099,z3,z4,z5,z6]),(0,[z1100,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1101]),(0,[z1,z2,z41,z4,z5,z833]),(0,[z1,z2,z3,z4,z5,z36]),(0,[z1,z2,z3,z4,z234,z80])],[(0,[z88,z810,z3,z4,z5,z6]),(0,[z1,z2,z1102,z4,z5,z6]),(0,[z1,z2,z251,z159,z5,z80])],[(0,[z1,z377,z2,z17,z4,z5]),(0,[z1,z25,z336,z4,z5,z6]),(0,[z48,z2,z3,z4,z245,z11]),(0,[z1,z2,z3,z93,z899,z6]),(0,[z1,z2,z3,z4,z319,z11]),(0,[z1,z2,z3,z17,z4,z234]),(0,[z1,z2,z3,z4,z535,z11])],[(0,[z1,z2,z3,z4,z5,z1103])],[(0,[z1,z2,z1104,z4,z5,z6]),(0,[z75,z2,z745,z4,z5,z6]),(0,[z1,z2,z3,z4,z1105,z5]),(0,[z1,z2,z3,z17,z4,z318])],[(0,[z1,z2,z3,z4,z5,z1106]),(0,[z1,z2,z1107,z4,z5,z6]),(0,[z1,z2,z607,z49,z5,z6]),(0,[z1,z2,z3,z302,z5,z11])],[(0,[z1,z7,z377,z2,z4,z6]),(0,[z1,z2,z3,z4,z5,z1108]),(0,[z48,z2,z3,z261,z4,z245]),(0,[z1,z60,z590,z3,z4,z5]),(0,[z1,z2,z4,z159,z234,z6])],[(0,[z1,z2,z3,z4,z1109,z5]),(0,[z1,z2,z3,z4,z5,z1110]),(0,[z1,z2,z3,z1111,z4,z6]),(0,[z1,z2,z220,z5,z144,z6]),(0,[z140,z2,z3,z4,z5,z224])]],
   [[(0,[z105,z2,z3,z4,z24,z106]),(0,[z1,z520,z2,z3,z4,z97])],[(0,[z1,z2,z3,z4,z5,z6]),(0,[z1,z43,z2,z17,z4,z5]),(0,[z1,z2,z3,z4,z493,z11]),(0,[z1112,z2,z3,z4,z5,z6]),(0,[z1,z25,z2,z537,z5,z6]),(0,[z955,z2,z3,z4,z5,z11])],[(0,[z810,z8,z3,z4,z5,z6]),(0,[z1,z2,z1113,z3,z4,z6])],[(0,[z85,z2,z3,z4,z5,z106]),(0,[z1,z2,z3,z4,z5,z1114]),(0,[z1,z79,z749,z4,z5,z6]),(0,[z1,z2,z3,z4,z1115,z6]),(1,[z1,z3,z836,z5,z6]),(0,[z1,z2,z3,z4,z910,z11]),(0,[z139,z1,z3,z4,z5,z284]),(0,[z1,z2,z206,z4,z5,z11]),(0,[z1,z145,z3,z376,z32,z6]),(0,[z1,z2,z3,z17,z4,z11]),(0,[z1,z2,z407,z4,z5,z13])],[(0,[z1,z47,z2,z3,z4,z106]),(0,[z2,z3,z4,z856,z24,z6]),(0,[z1,z2,z3,z4,z856,z6]),(0,[z1,z2,z761,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z91]),(0,[z1,z2,z96,z17,z4,z144])],[(0,[z1,z2,z3,z4,z5,z1116]),(0,[z105,z178,z2,z3,z4,z6]),(0,[z1,z679,z2,z3,z4,z11]),(0,[z256,z1,z2,z4,z5,z443]),(0,[z1,z2,z3,z4,z111,z349])],[(0,[z75,z399,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1117]),(0,[z1,z2,z357,z3,z32,z6]),(0,[z1,z2,z3,z4,z5,z30]),(0,[z1,z2,z41,z4,z5,z124]),(0,[z256,z1,z2,z4,z5,z174])],[(0,[z1,z2,z3,z4,z1118,z5]),(0,[z511,z2,z3,z4,z5,z181]),(0,[z1,z2,z3,z4,z5,z97]),(0,[z1,z385,z2,z3,z4,z11])]],
   [[(0,[z101,z2,z3,z4,z5,z6]),(0,[z82,z1,z377,z2,z5,z6]),(0,[z1,z2,z3,z4,z5,z1119]),(0,[z84,z2,z3,z4,z5,z129]),(0,[z902,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z87,z11]),(0,[z1,z2,z3,z1120,z5,z6])],[(0,[z1,z810,z3,z4,z5,z6]),(0,[z127,z2,z3,z734,z5,z6]),(0,[z1,z2,z3,z177,z32,z6])],[(0,[z1,z2,z3,z4,z205,z11]),(0,[z1,z60,z2,z3,z4,z380]),(0,[z1,z2,z4,z785,z5,z6]),(0,[z1,z2,z759,z17,z4,z5])],[(0,[z1,z235,z2,z3,z17,z4]),(0,[z1,z2,z3,z1121,z5,z6]),(0,[z1,z89,z370,z163,z5,z6]),(0,[z1,z2,z41,z4,z299,z5])],[(0,[z2,z745,z212,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1122]),(0,[z1123,z1,z2,z3,z4,z5]),(0,[z1,z2,z365,z251,z5,z80])],[(0,[z2,z3,z4,z5,z129,z6]),(0,[z1,z55,z2,z4,z716,z6]),(0,[z1,z2,z3,z4,z111,z5]),(0,[z1,z2,z3,z834,z5,z80]),(0,[z1,z16,z2,z3,z4,z11])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 533) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 533).take 528) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1061).take 125) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1186)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [533, 528, 125] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 121).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 121).take 119).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 240).take 16).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [121, 119, 16] = true :=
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

end PEqualNP.Outside.L_meta_92159

theorem PEqualNP.Outside.L_meta_92159 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241888 * 2 ^ 32 + 4008230912) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241888 * 2 ^ 32 + 4008230912) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_92159.solve