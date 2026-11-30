import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_92254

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
  Nat.testBit (4008372970 * 2 ^ 32 + 4007716992) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x0001410a90e186dd#64 ++ 0x00002821521c30db#64 ++ 0x5a27cf1fb1e38fff#64 ++ 0xcb44f9e3f63c71ff#64 : BitVec 256),
   (0x08cb1466162c3169#64 ++ 0x8119628cc2c5862d#64 ++ 0xfddb34e65e3c71ff#64 ++ 0xffbb669ccbc78e3f#64 : BitVec 256),
   (0x261428b86016da36#64 ++ 0x04c285170c02db46#64 ++ 0x6e1c38f8603ffe3f#64 ++ 0x6dc3871f0c07ffc7#64 : BitVec 256),
   (0x17603f006b406d80#64 ++ 0x02ec07e00d680db0#64 ++ 0xbfe03f007fc07fc6#64 ++ 0xf7fc07e00ff80ff8#64 : BitVec 256),
   (0x87bfc0007dbb0000#64 ++ 0x10f7f8000fb76000#64 ++ 0xb7ffc0007fff8005#64 ++ 0xd6fff8000ffff000#64 : BitVec 256),
   (0x47febed500000000#64 ++ 0x08ffd7daa0000000#64 ++ 0xc7ffffff80000003#64 ++ 0xf8fffffff0000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [11, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0001410a90e186dd 0x00002821521c30db 0x5a27cf1fb1e38fff 0xcb44f9e3f63c71ff

def z1 : W := mkw 0x08cb1466162c3169 0x8119628cc2c5862d 0xe5db30e64e3c7039 0x3cbb661cc9c78e07

def z2 : W := mkw 0x08cb1466162c3169 0x8119628cc2c5862d 0xfddb34e65e3c71ff 0xffbb669ccbc78e3f

def z3 : W := mkw 0x17603f006b406d80 0x02ec07e00d680db0 0xbfe03f007fc07fc6 0xf7fc07e00ff80ff8

def z4 : W := mkw 0x261428b86016da36 0x04c285170c02db46 0x6e1c38f8603ffe3f 0x6dc3871f0c07ffc7

def z5 : W := mkw 0x47febed500000000 0x08ffd7daa0000000 0xc7ffffff80000003 0xf8fffffff0000000

def z6 : W := mkw 0x87bfc0007dbb0000 0x10f7f8000fb76000 0xb7ffc0007fff8005 0xd6fff8000ffff000

def z7 : W := mkw 0x00010102106004c9 0x00002020420c0099 0x5a230f0631e00fff 0xcb4461e0c63c01ff

def z8 : W := mkw 0x37342bb86956deb6 0x06e685770d2adbd6 0x6e3c3bf861fffe3f 0x6dc7877f0c3fffc7

def z9 : W := mkw 0x0000002000041020 0x0000000400008204 0x6c1830e0403c703f 0x6d83061c08078e07

def z10 : W := mkw 0x67febefd6016da36 0x0cffd7dfac02db46 0xefffffffe03ffe3f 0xfdfffffffc07ffc7

def z11 : W := mkw 0x409fc1df90e186dd 0x0813f83bf21c30db 0x5a3fcfffb1e38fff 0xcb47f9fff63c71ff

def z12 : W := mkw 0x17603f0002406d80 0x02ec07e000480db0 0x8fe03f0000007fc2 0xf1fc07e000000ff8

def z13 : W := mkw 0x008b400014a90000 0x0011680002952000 0xb7ffc0007fff8005 0xd6fff8000ffff000

def z14 : W := mkw 0x0614289000000000 0x00c2851200000000 0x041830e000000000 0x2083061c00000000

def z15 : W := mkw 0x809fc00014bb0000 0x1013f80002976000 0x001fc000003f8001 0x0003f8000007f000

def z16 : W := mkw 0xa7bfe8b87dbfda36 0x14f7fd170fb7fb46 0xfffff8f87ffffe3f 0xffffff1f0fffffc7

def z17 : W := mkw 0x47febed500000000 0x08ffd7daa0000000 0x85d830e000000000 0x30bb061c00000000

def z18 : W := mkw 0x47ffffdf90e186dd 0x08fffffbf21c30db 0xdfffffffb1e38fff 0xfbfffffff63c71ff

def z19 : W := mkw 0x0000000000000000 0x0000000000000000 0x24180000403c0005 0x4483000008078000

def z20 : W := mkw 0x200000286016da36 0x040000050c02db46 0x28000000603ffe3c 0x050000000c07ffc7

def z21 : W := mkw 0x87bfe8907dbb0000 0x10f7fd120fb76000 0xf7fff8f87fff8007 0xfeffff1f0ffff000

def z22 : W := mkw 0x17603e006b006900 0x02ec07c00d600d20 0xa5c030004e007000 0x34b8060009c00e00

def z23 : W := mkw 0x409e80d500000000 0x0813d01aa0000000 0x423fcfff80000003 0xc847f9fff0000000

def z24 : W := mkw 0x47febed500000000 0x08ffd7daa0000000 0x85fbf7e780000000 0xb0bf7efcf0000000

def z25 : W := mkw 0x0001410290e104c9 0x00002820521c2099 0x1000000011c001c0 0x0200000002380038

def z26 : W := mkw 0x87bfc10afdfb86dd 0x10f7f8215fbf70db 0xffffcf1fffff8fff 0xdffff9e3fffff1ff

def z27 : W := mkw 0x8fffd4667fbf3169 0x91fffa8ccff7e62d 0xfffff4e67ffff1ff 0xfffffe9ccffffe3f

def z28 : W := mkw 0x0040140002002100 0x0008028000400420 0xbdc034005e0071c6 0xf7b806800bc00e38

def z29 : W := mkw 0x008b000014280000 0x0011600002850000 0x001b0000003c0001 0x0003600000078000

def z30 : W := mkw 0x0600280060004800 0x00c005000c000900 0x0200080020000e00 0x00400100040001c0

def z31 : W := mkw 0x0001410010e10480 0x00002820021c2090 0x1a27cf0031e38fc7 0xc344f9e0063c71f8

def z32 : W := mkw 0x40403ed500000000 0x080807daa0000000 0x40003fff80000002 0x280007fff0000000

def z33 : W := mkw 0x800140007dbb0000 0x100028000fb76000 0x300000007fff8004 0x060000000ffff000

def z34 : W := mkw 0x87bfc0007dbb0000 0x10f7f8000fb76000 0x93e7c0003fc38000 0x927cf80007f87000

def z35 : W := mkw 0x67febefd0004da36 0x0cffd7dfa0009b46 0xcfffffff80007e3b 0xf9fffffff0000fc7

def z36 : W := mkw 0x0000000000000000 0x0000000000000000 0x4227cf1f80000003 0xc844f9e3f0000000

def z37 : W := mkw 0xa00140287dbfda36 0x140028050fb7fb46 0x380000007ffffe3c 0x070000000fffffc7

def z38 : W := mkw 0x00cb144414280000 0x0019628882850000 0xf5db34e65e3c0007 0xfebb669ccbc78000

def z39 : W := mkw 0x57febed56b006900 0x0affd7daad600d20 0xe7ffffffce007003 0xfcfffffff9c00e00

def z40 : W := mkw 0x104015006b406d80 0x020802a00d680db0 0xbdc034007fc07fc6 0xf7b806800ff80ff8

def z41 : W := mkw 0x08cb144616282149 0x81196288c2c50429 0xd5db34e61e0001c3 0xfabb669cc3c00038

def z42 : W := mkw 0x87bfc0007dbb0000 0x10f7f8000fb76000 0xb5fbc0005fdc0000 0x96bf78000bfb8000

def z43 : W := mkw 0x08cb1464162c3120 0x8119628c82c58624 0xb5db30e05e3c7005 0xf6bb661c0bc78e00

def z44 : W := mkw 0x57febfd56b406d80 0x0affd7faad680db0 0xffffffffffc07fc7 0xfffffffffff80ff8

def z45 : W := mkw 0x08cb144616282149 0x81196288c2c50429 0xb5db04065e3c01c5 0xd6bb6080cbc78038

def z46 : W := mkw 0x0000000800008214 0x0000000100001042 0x4800081800000e3a 0x09000103000001c7

def z47 : W := mkw 0x0000000800008214 0x0000000100001042 0x4a04081820238e3f 0x49408103040471c7

def z48 : W := mkw 0x261569baf0f7deff 0x04c2ad375e1efbdf 0x7e3ffffff1ffffff 0xefc7fffffe3fffff

def z49 : W := mkw 0x87bfc0007dbb0000 0x10f7f8000fb76000 0xf7ffcf1fffff8007 0xdefff9e3fffff000

def z50 : W := mkw 0xaffffcfe7fbffb7f 0x95ffff9fcff7ff6f 0xfffffcfe7fffffff 0xffffff9fcfffffff

def z51 : W := mkw 0x0840156e8244b7fd 0x810802add04896ff 0x48003fff80007ffa 0x290007fff0000fff

def z52 : W := mkw 0x08cb556e96edb7fd 0x81196aadd2ddb6ff 0xffffffffffffffff 0xffffffffffffffff

def z53 : W := mkw 0x1fea3f646f4c7da0 0x83fd47ec8de98fb4 0xbff83fe07fdc7fc6 0xf7ff07fc0ffb8ff8

def z54 : W := mkw 0x1000010069404c80 0x020000200d280990 0x0000000021c00e00 0x00000000043801c0

def z55 : W := mkw 0x08cb554e96e9a7dd 0x81196aa9d2dd34fb 0xdbe7cf1fbfe38fff 0xdb7cf9e3f7fc71ff

def z56 : W := mkw 0x26de3cfc6016da36 0x04dbc79f8c02db46 0xefdf3cfe603ffe3f 0xfdfbe79fcc07ffc7

def z57 : W := mkw 0x0001410a90e186dd 0x00002821521c30db 0x5027c71f91e381f9 0x8a04f8e3f23c703f

def z58 : W := mkw 0x0600280060004800 0x00c005000c000900 0x2e00380060007e06 0x65c007000c000fc0

def z59 : W := mkw 0x47febed560004800 0x08ffd7daac000900 0xefffffffe0007e07 0xfdfffffffc000fc0

def z60 : W := mkw 0x0615400070b30000 0x00c2a8000e166000 0x363fc00071ff8005 0xc6c7f8000e3ff000

def z61 : W := mkw 0x261429bae056deff 0x04c285375c0adbdf 0x6e1c3fffe03fffff 0x6dc387fffc07ffff

def z62 : W := mkw 0x19eb17461f6825c9 0x833d62e8c3ed04b9 0x91e307061fc001c0 0x923c60e0c3f80038

def z63 : W := mkw 0x261400b860169236 0x04c280170c02d246 0x661c00f8603f803d 0x4cc3801f0c07f007

def z64 : W := mkw 0x0801412a96edb7fd 0x8100282552ddb6ff 0x380000007ffffffc 0x070000000fffffff

def z65 : W := mkw 0x0720000069000000 0x00e400000d200000 0xb7e000007fc00004 0xd6fc00000ff80000

def z66 : W := mkw 0x100001006b406d80 0x020000200d680db0 0x380000007fc07fc4 0x070000000ff80ff8

def z67 : W := mkw 0x81abc0001da90000 0x1035780003b52000 0x91e3c0001fc00000 0x923c780003f80000

def z68 : W := mkw 0xc7fffed57dbb0000 0x18ffffdaafb76000 0xf7ffffffffff8007 0xfefffffffffff000

def z69 : W := mkw 0x08cb1566166c35e9 0x811962acc2cd86bd 0xfffb3fe67ffc7fff 0xffff67fccfff8fff

def z70 : W := mkw 0x0001410290e104c9 0x00002820521c2099 0x1023c70791c001c0 0x820478e0f2380038

def z71 : W := mkw 0x17603f006b406d80 0x02ec07e00d680db0 0x0a203f0021c07fc2 0x214407e004380ff8

def z72 : W := mkw 0x47fe964500000000 0x08ffd2c8a0000000 0x87ffc70780000001 0xd0fff8e0f0000000

def z73 : W := mkw 0x0001410a90e186dd 0x00002821521c30db 0x1800000031e38ffc 0x03000000063c71ff

def z74 : W := mkw 0x180101227f6c7de9 0x830020244fed8fbd 0x380000007ffc7ffc 0x070000000fff8fff

def z75 : W := mkw 0x0734000069120000 0x00e680000d224000 0xb7fc00007fff8005 0xd6ff80000ffff000

def z76 : W := mkw 0x0614000060120000 0x00c280000c024000 0x261c0000603f8005 0x44c380000c07f000

def z77 : W := mkw 0x200028b80004da36 0x0400051700009b46 0x480038f800007e3a 0x2900071f00000fc7

def z78 : W := mkw 0x2001412af0f7deff 0x040028255e1efbdf 0x3800000071fffffc 0x070000000e3fffff

def z79 : W := mkw 0x87be80006d1a0000 0x10f7d0000da34000 0xa7dc00006e3f8005 0x54fb80000dc7f000

def z80 : W := mkw 0x800000006d1a0000 0x100000000da34000 0x200000004e1c0000 0x0400000009c38000

def z81 : W := mkw 0x07be800000000000 0x00f7d00000000000 0xc7ffcf1f80000003 0xd8fff9e3f0000000

def z82 : W := mkw 0x261428986012ca16 0x04c285130c025942 0x0204081820038e00 0x00408103040071c0

def z83 : W := mkw 0x08010022162c3169 0x8100200442c5862d 0x380000005e3c71fc 0x070000000bc78e3f

def z84 : W := mkw 0x4fffbef7162c3169 0x89fff7dee2c5862d 0xffffffffde3c71ff 0xfffffffffbc78e3f

def z85 : W := mkw 0x0000010a804086dd 0x00000021500810db 0x5a200f1fb1c00ffe 0xcb4401e3f63801ff

def z86 : W := mkw 0x200028b80004da36 0x0400051700009b46 0x4a0438f82023fe3f 0x6940871f04047fc7

def z87 : W := mkw 0x07603e0000000000 0x00ec07c000000000 0x87e03f0000000002 0xf0fc07e000000000

def z88 : W := mkw 0x0000010a804086dd 0x00000021500810db 0x48000f1f80000ffa 0x090001e3f00001ff

def z89 : W := mkw 0x008b000014280000 0x0011600002850000 0xb5db00005e3c0005 0xd6bb60000bc78000

def z90 : W := mkw 0x0001002210241069 0x000020044204820d 0x7c1b34e6503c71ff 0xef83669cca078e3f

def z91 : W := mkw 0x9fffff667fff7de9 0x93ffffeccfffefbd 0xffffffe67fffffff 0xfffffffccfffffff

def z92 : W := mkw 0x11603f000b406d80 0x022c07e001680db0 0x99e03f001fc07fc2 0xb33c07e003f80ff8

def z93 : W := mkw 0x5774bf916b406d80 0x0aee97f22d680db0 0xbfe4ff19ffc07fc6 0xf7fc9fe33ff80ff8

def z94 : W := mkw 0x81abc0007dbb0000 0x103578000fb76000 0xb1e3c0007fff8004 0x963c78000ffff000

def z95 : W := mkw 0x17603f006b406d80 0x02ec07e00d680db0 0xb5e037005fc071c0 0xb6bc06e00bf80e38

def z96 : W := mkw 0x0840146602043169 0x8108028cc040862d 0x480034e6000071fa 0x2900069cc0000e3f

def z97 : W := mkw 0x8734c00069930000 0x10e698000d326000 0x0224c00021c38000 0x0044980004387000

def z98 : W := mkw 0x0600280000000000 0x00c0050000000000 0x0600380000000002 0x60c0070000000000

def z99 : W := mkw 0x201428b80016da36 0x040285170002db46 0x481c38f8003ffe3b 0x2903871f0007ffc7

def z100 : W := mkw 0x0001410a90e186dd 0x00002821521c30db 0x1a27c00031e38ffd 0xc344f800063c71ff

def z101 : W := mkw 0x0001400a90a1825d 0x000028015214304b 0x4007c01f80238039 0x0800f803f0047007

def z102 : W := mkw 0x17603f006b406d80 0x02ec07e00d680db0 0xbdc030007fc07fc4 0x37b806000ff80ff8

def z103 : W := mkw 0x0001400010a10000 0x0000280002142000 0x1227c00031e38005 0xc244f800063c7000

def z104 : W := mkw 0x0001000010200000 0x0000200002040000 0x1003000010200005 0xc200600002040000

def z105 : W := mkw 0x2801002a763efb7f 0x850020054ec7df6f 0x380000007e3ffffc 0x070000000fc7ffff

def z106 : W := mkw 0x2e1528ba763efb7f 0x85c2a5174ec7df6f 0x7e1c38f87e3fffff 0x6fc3871f0fc7ffff

def z107 : W := mkw 0xe7fffefd7dbfda36 0x1cffffdfafb7fb46 0xfffffffffffffe3f 0xffffffffffffffc7

def z108 : W := mkw 0x0001000210200049 0x0000200042040009 0x4003000600200039 0x08006000c0040007

def z109 : W := mkw 0x2ede3cf4661e7922 0x85dbc79e8cc3cf24 0xa5d830e04e1c7000 0x34bb061c09c38e00

def z110 : W := mkw 0x37743fb86b56ffb6 0x06ee87f70d6adff6 0xfffc3ff87fffffff 0xffff87ff0fffffff

def z111 : W := mkw 0x0000410080c10480 0x0000082010182090 0x0020c30181c00000 0x0004186030380000

def z112 : W := mkw 0x4735eb9b90e186dd 0x08e6bd73721c30db 0x5a27cf1fb1e38fff 0xcb44f9e3f63c71ff

def z113 : W := mkw 0x97ebff007fe96d80 0x12fd7fe00ffd2db0 0xbfe3ff007fc07fc6 0xf7fc7fe00ff80ff8

def z114 : W := mkw 0x0800006600041069 0x8100000cc000820d 0x400000e600000038 0x0800001cc0000007

def z115 : W := mkw 0x088b0066142c1069 0x8111600cc285820d 0x401b00e6003c0039 0x0803601cc0078007

def z116 : W := mkw 0x088b0066142c1069 0x8111600cc285820d 0x6c1b30e6403c703f 0x6d83661cc8078e07

def z117 : W := mkw 0x07603e0000000000 0x00ec07c000000000 0xc7e7ff1f80000003 0xf8fcffe3f0000000

def z118 : W := mkw 0x67febefd00169236 0x0cffd7dfa002d246 0xc7ffffff803f803b 0xf8fffffff007f007

def z119 : W := mkw 0x08411422162c3169 0x8108228442c5862d 0xbdc034005e3c71fe 0xf7b806800bc78e3f

def z120 : W := mkw 0x0feb14667f2c3169 0x81fd628ccfe5862d 0xfffb34e67ffc71ff 0xffff669ccfff8e3f

def z121 : W := mkw 0x0840146602043169 0x8108028cc040862d 0xfdc034e65e0071fe 0xffb8069ccbc00e3f

def z122 : W := mkw 0x0000410880c18694 0x00000821101830d2 0x0224cb19a1c38e00 0x00449963343871c0

def z123 : W := mkw 0x201400b800169236 0x040280170002d246 0x4a1c08f8203f8e3f 0x4943811f0407f1c7

def z124 : W := mkw 0xa734e8986993ca16 0x14e69d130d327942 0x0224c81821c38e00 0x00449903043871c0

def z125 : W := mkw 0x261428b060165822 0x04c285160c02cb04 0x2e1838e0601c7e06 0x65c3071c0c038fc0

def z126 : W := mkw 0x1f603f666b447de9 0x83ec07eccd688fbd 0xffe03fe67fc07ffe 0xfffc07fccff80fff

def z127 : W := mkw 0x1161570a9be1a7dd 0x022c2ae1537c34fb 0xdbe7cf1fbfe38fff 0xdb7cf9e3f7fc71ff

def z128 : W := mkw 0x41ea964500000000 0x083d52c8a0000000 0x81e3c70780000000 0x903c78e0f0000000

def z129 : W := mkw 0x00ca144400000000 0x0019428880000000 0xc7ffffff80000003 0xf8fffffff0000000

def z130 : W := mkw 0x261428b86016da36 0x04c285170c02db46 0x6e3fffffe03ffe3f 0xedc7fffffc07ffc7

def z131 : W := mkw 0x41fe96d500000000 0x083fd2daa0000000 0xc1ffc7ff80000001 0x983ff8fff0000000

def z132 : W := mkw 0x1040170002402580 0x020802e0004804b0 0x00000700000001c0 0x000000e000000038

def z133 : W := mkw 0x0edf3cf6162c3169 0x81dbe79ec2c5862d 0xffdf3cfe5e3c71ff 0xfffbe79fcbc78e3f

def z134 : W := mkw 0x17603f006b406d80 0x02ec07e00d680db0 0xffe7ff1fffc07fc7 0xfffcffe3fff80ff8

def z135 : W := mkw 0x07603e0069000000 0x00ec07c00d200000 0xb7e03f007fc00006 0xf6fc07e00ff80000

def z136 : W := mkw 0x87be80006d1a0000 0x10f7d0000da34000 0xa5d800004e1c0000 0x14bb000009c38000

def z137 : W := mkw 0x0040140000000000 0x0008028000000000 0x85c0340000000002 0xf0b8068000000000

def z138 : W := mkw 0x89ebd4661fad3169 0x913d7a8cc3f5a62d 0xfdfbf4e65ffc71ff 0xffbf7e9ccbff8e3f

def z139 : W := mkw 0x08ca1464060c3120 0x8119428c80c18624 0xbdd834e05e1c71c6 0xf7bb069c0bc38e38

def z140 : W := mkw 0x47febed500000000 0x08ffd7daa0000000 0x83e7cf1f80000000 0x907cf9e3f0000000

def z141 : W := mkw 0x00ca144400000000 0x0019428880000000 0xc5db34e600000003 0xf8bb669cc0000000

def z142 : W := mkw 0x809e8000041a0000 0x1013d00000834000 0x00180000001c0000 0x0003000000038000

def z143 : W := mkw 0x800140007dbb0000 0x100028000fb76000 0x3227c0007fff8005 0xc644f8000ffff000

def z144 : W := mkw 0x40403ed500000000 0x080807daa0000000 0x4227ffff80000003 0xe844fffff0000000

def z145 : W := mkw 0x400000d500000000 0x0800001aa0000000 0x400000ff80000000 0x0800001ff0000000

def z146 : W := mkw 0x0000289000000000 0x0000051200000000 0x400038f800000002 0x2800071f00000000

def z147 : W := mkw 0x0001000210200049 0x0000200042040009 0x58030406102001ff 0xcb006080c204003f

def z148 : W := mkw 0x87bec0006d9b0000 0x10f7d8000db36000 0xa7fcc0006fdf8000 0x14ff98000dfbf000

def z149 : W := mkw 0x4734aa9100000000 0x08e6955220000000 0x4227cf1f80000003 0xc844f9e3f0000000

def z150 : W := mkw 0x261428b86016da36 0x04c285170c02db46 0x2c1830e0603ffe3c 0x2583061c0c07ffc7

def z151 : W := mkw 0x17603e006b006900 0x02ec07c00d600d20 0xa7e03f004e007002 0xf4fc07e009c00e00

def z152 : W := mkw 0x37342b986952ce96 0x06e685730d2a59d2 0x02240b1821c38e00 0x00448163043871c0

def z153 : W := mkw 0x48df94f7162c3169 0x891bf29ee2c5862d 0xfddff4ffde3c71ff 0xffbbfe9ffbc78e3f

def z154 : W := mkw 0x17202b0069404c80 0x02e405600d280990 0x02200b0021c00e00 0x00440160043801c0

def z155 : W := mkw 0x30403fb80244ffb6 0x060807f700489ff6 0x48003ff800007ffa 0x290007ff00000fff

def z156 : W := mkw 0xa69fe8b874bfda36 0x14d3fd170e97fb46 0x6e1ff8f8603ffe3f 0x6dc3ff1f0c07ffc7

def z157 : W := mkw 0x0000000060120000 0x000000000c024000 0x20000000603f8004 0x040000000c07f000

def z158 : W := mkw 0xc7fffed51da90000 0x18ffffdaa3b52000 0xd7ffffff9fc00003 0xfafffffff3f80000

def z159 : W := mkw 0x07be800000000000 0x00f7d00000000000 0x87ffc00000000001 0xd0fff80000000000

def z160 : W := mkw 0x08cb1466162c3169 0x8119628cc2c5862d 0xffffffffde3c71ff 0xfffffffffbc78e3f

def z161 : W := mkw 0x40ca3ed500000000 0x081947daa0000000 0xc5db3fff80000003 0xf8bb67fff0000000

def z162 : W := mkw 0x9734eb0069d34c80 0x12e69d600d3a6990 0x0224cb0021c38e00 0x00449960043871c0

def z163 : W := mkw 0x261428b800169236 0x04c285170002d246 0x461c38f8003f803b 0x68c3871f0007f007

def z164 : W := mkw 0x116017006b406d80 0x022c02e00d680db0 0xb9e007007fc07fc4 0x973c00e00ff80ff8

def z165 : W := mkw 0x47febfd500400480 0x08ffd7faa0080090 0xdfffffffb1c00fc7 0xfbfffffff63801f8

def z166 : W := mkw 0x08cb146e162cb37d 0x8119628dc2c5966f 0xffdf3cfe7e3fffff 0xfffbe79fcfc7ffff

def z167 : W := mkw 0x67febef560165822 0x0cffd7deac02cb04 0xe7ffffffc01c7003 0xfcfffffff8038e00

def z168 : W := mkw 0x10403f0002406d80 0x020807e000480db0 0x08003f0000007fc2 0x210007e000000ff8

def z169 : W := mkw 0x47febed500000000 0x08ffd7daa0000000 0xc7dc38f800000003 0x78fb871f00000000

def z170 : W := mkw 0x08cb1466162c3169 0x8119628cc2c5862d 0xbdd830e05e3c71fc 0x37bb061c0bc78e3f

def z171 : W := mkw 0x47ffbed514280000 0x08fff7daa2850000 0xf7ffffffde3c0007 0xfefffffffbc78000

def z172 : W := mkw 0x409e80d500000000 0x0813d01aa0000000 0x401fc0ff80000001 0x0803f81ff0000000

def z173 : W := mkw 0x97ffff007ffb6d80 0x12ffffe00fff6db0 0xbfffff007fffffc7 0xf7ffffe00ffffff8

def z174 : W := mkw 0x07bfc10a90e186dd 0x00f7f821521c30db 0xdfffcf1fb1e38fff 0xdbfff9e3f63c71ff

def z175 : W := mkw 0x0000000000000000 0x0000000000000000 0x4003040600000003 0xc8006080c0000000

def z176 : W := mkw 0x47fffedf90a1825d 0x08ffffdbf214304b 0xc7ffffff8023803b 0xf8fffffff0047007

def z177 : W := mkw 0x100001006b406d80 0x020000200d680db0 0x3a200f007fc07fc6 0xc74401e00ff80ff8

def z178 : W := mkw 0x0600282060045820 0x00c005040c008b04 0x6e1838e0603c7e3f 0x6dc3071c0c078fc7

def z179 : W := mkw 0x0734800000000000 0x00e6900000000000 0x0224c00000000000 0x0044980000000000

def z180 : W := mkw 0x088b416e94ed96fd 0x8111682dd29db2df 0x5a3fcfffb1ff8fff 0xcb47f9fff63ff1ff

def z181 : W := mkw 0x200028980000ca16 0x0400051300001942 0x0000081800000e00 0x00000103000001c0

def z182 : W := mkw 0x0040142002043120 0x0008028400408624 0xfdd834e05e3c71ff 0xffbb069c0bc78e3f

def z183 : W := mkw 0x08411466162c3169 0x8108228cc2c5862d 0x780034e65e3c71fe 0x2f00069ccbc78e3f

def z184 : W := mkw 0x261428b86016da36 0x04c285170c02db46 0x641c30f8403ff039 0x2c83861f0807fe07

def z185 : W := mkw 0x4734aa9100000000 0x08e6955220000000 0x0224cb1980000000 0x0044996330000000

def z186 : W := mkw 0x808bc00014a90000 0x1011780002952000 0x0003c00000000000 0x0000780000000000

def z187 : W := mkw 0x100001000b402580 0x02000020016804b0 0x100000001fc001c0 0x0200000003f80038

def z188 : W := mkw 0xc7bfc0d57dbb0000 0x18f7f81aafb76000 0xf7ffc0ffffff8005 0xdefff81ffffff000

def z189 : W := mkw 0xa7bea8b06d1e5822 0x14f7d5160da3cb04 0xa5d830e04e1c7000 0x34bb061c09c38e00

def z190 : W := mkw 0x87bfc0027dbb0049 0x10f7f8004fb76009 0xffffc4067fff81ff 0xdffff880cffff03f

def z191 : W := mkw 0x17603f086b40ef94 0x02ec07e10d681df2 0xffe43f187fe3ffff 0xfffc87e30ffc7fff

def z192 : W := mkw 0xc7febed56d1a0000 0x18ffd7daada34000 0xe7ffffffce1c0003 0xfcfffffff9c38000

def z193 : W := mkw 0x880140227fbf3169 0x910028044ff7e62d 0x380000007ffff1fc 0x070000000ffffe3f

def z194 : W := mkw 0x10417f0a92e1efdd 0x02082fe1525c3dfb 0x5a27ff1fb1e3ffff 0xeb44ffe3f63c7fff

def z195 : W := mkw 0x01aa800000000000 0x0035500000000000 0x81e3c00000000000 0x903c780000000000

def z196 : W := mkw 0x17febf006b406d80 0x02ffd7e00d680db0 0xbfffff007fc07fc7 0xf7ffffe00ff80ff8

def z197 : W := mkw 0x200028b86016da36 0x040005170c02db46 0x680038f8603ffe3e 0x2d00071f0c07ffc7

def z198 : W := mkw 0x0000010000400480 0x0000002000080090 0x1800000031c00fc4 0x03000000063801f8

def z199 : W := mkw 0x17617f007be16d80 0x02ec2fe00f7c2db0 0xbfe7ff007fe3ffc7 0xf7fcffe00ffc7ff8

def z200 : W := mkw 0x67febef560165822 0x0cffd7deac02cb04 0xa5d830e0401c7000 0x34bb061c08038e00

def z201 : W := mkw 0xc1ebd6451da90000 0x183d7ac8a3b52000 0x91e3c7079fc00000 0x923c78e0f3f80000

def z202 : W := mkw 0x2614289060124802 0x04c285120c024900 0x0000000000000000 0x0000000000000000

def z203 : W := mkw 0x0000400000810000 0x0000080000102000 0x0224c00021c38000 0x0044980004387000

def z204 : W := mkw 0x00ca144400000000 0x0019428880000000 0x85d830e000000000 0x30bb061c00000000

def z205 : W := mkw 0x08ca1466060c3169 0x8119428cc0c1862d 0xedd834e64e1c71fa 0x3dbb069cc9c38e3f

def z206 : W := mkw 0x97febe006f1a6900 0x12ffd7c00de34d20 0xa5d830004e1c7000 0x34bb060009c38e00

def z207 : W := mkw 0x0000010000400480 0x0000002000080090 0x1a200f0031c00fc6 0xc34401e0063801f8

def z208 : W := mkw 0x17617f0afbe1efdd 0x02ec2fe15f7c3dfb 0xffe7ff1fffe3ffff 0xfffcffe3fffc7fff

def z209 : W := mkw 0x87bfc0007dbb0000 0x10f7f8000fb76000 0xb5d800007fff8004 0x16bb00000ffff000

def z210 : W := mkw 0x0041550a92e1a7dd 0x00082aa1525c34fb 0xffe7ff1fffe3ffff 0xfffcffe3fffc7fff

def z211 : W := mkw 0x0040144400000000 0x0008028880000000 0x400034e600000002 0x2800069cc0000000

def z212 : W := mkw 0x0000002800049234 0x0000000500009246 0x6e1c38f8603ffe3f 0x6dc3871f0c07ffc7

def z213 : W := mkw 0x0840146402043120 0x8108028c80408624 0x000030e000007000 0x2000061c00000e00

def z214 : W := mkw 0x3fff3ffe7f7effff 0x87ffe7ffcfefdfff 0xffff3ffe7fffffff 0xffffe7ffcfffffff

def z215 : W := mkw 0x0001410a90e186dd 0x00002821521c30db 0x5807c01fb1e38ffd 0x0b00f803f63c71ff

def z216 : W := mkw 0x0001410a90e186dd 0x00002821521c30db 0x1a200f0031e38ffe 0xc34401e0063c71ff

def z217 : W := mkw 0x0001400a90a1825d 0x000028015214304b 0x5807c41f902381ff 0xcb00f883f204703f

def z218 : W := mkw 0x200000086012ca16 0x040000010c025942 0x0000000020038e00 0x00000000040071c0

def z219 : W := mkw 0x17202b0069404c80 0x02e405600d280990 0xb7e00b007fc00e04 0xd6fc01600ff801c0

def z220 : W := mkw 0x07617f0a90e186dd 0x00ec2fe1521c30db 0xdfe7ff1fb1e38fff 0xfbfcffe3f63c71ff

def z221 : W := mkw 0x97617f007ffb6d80 0x12ec2fe00fff6db0 0xbfe03f007fffffc6 0xf7fc07e00ffffff8

def z222 : W := mkw 0x2014009800128216 0x0402801300025042 0x0004001800038000 0x0000800300007000

def z223 : W := mkw 0x0000010800408694 0x00000021000810d2 0x5a240f1831e38fff 0xcb4481e3063c71ff

def z224 : W := mkw 0x36543fb86256ffb6 0x06ca87f70c4adff6 0x6e1c3ff8603fffff 0x6dc387ff0c07ffff

def z225 : W := mkw 0x08ca1464060c3120 0x8119428c80c18624 0xa5d830e04e1c7000 0x34bb061c09c38e00

def z226 : W := mkw 0x0601690af0e1cedd 0x00c02d215e1c39db 0x7e27ff1ff1e3ffff 0xefc4ffe3fe3c7fff

def z227 : W := mkw 0x81bfc0001dbb0000 0x1037f80003b76000 0x91ffc0001fff8001 0x923ff80003fff000

def z228 : W := mkw 0x809fc0007dbb0000 0x1013f8000fb76000 0x301fc0007fff8005 0x0603f8000ffff000

def z229 : W := mkw 0x809fc00014bb0000 0x1013f80002976000 0x123fc00031ff8005 0xc247f800063ff000

def z230 : W := mkw 0x17603f0aeb40efdd 0x02ec07e15d681dfb 0xffe03f1fffc07ffe 0xfffc07e3fff80fff

def z231 : W := mkw 0x47febef500041020 0x08ffd7dea0008204 0xefffffffc03c703f 0xfdfffffff8078e07

def z232 : W := mkw 0xc7bfea917dbb0000 0x18f7fd522fb76000 0xb7ffcb19ffff8005 0xd6fff9633ffff000

def z233 : W := mkw 0x0feb3e66162c3169 0x81fd67ccc2c5862d 0xfffb3fe65e3c71ff 0xffff67fccbc78e3f

def z234 : W := mkw 0xc09fc0d514bb0000 0x1813f81aa2976000 0x401fc0ff803f8001 0x0803f81ff007f000

def z235 : W := mkw 0x116016000b002100 0x022c02c001600420 0x81c000000e000000 0x1038000001c00000

def z236 : W := mkw 0x00cb144610200049 0x00196288c2040009 0xdddb34e6102001ff 0xfbbb669cc204003f

def z237 : W := mkw 0x08ca1464060c3120 0x8119428c80c18624 0xe5db34e64e1c7003 0xfcbb669cc9c38e00

def z238 : W := mkw 0x07202a0000000000 0x00e4054000000000 0x02200b0000000000 0x0044016000000000

def z239 : W := mkw 0x57febfd502406d80 0x0affd7faa0480db0 0xcfffffff80007fc3 0xf9fffffff0000ff8

def z240 : W := mkw 0x87bfc0087dbb8214 0x10f7f8010fb77042 0xffffc8187fff8e3f 0xdffff9030ffff1c7

def z241 : W := mkw 0x87ffd4007fbb2100 0x10fffa800ff76420 0xbffff4007ffff1c7 0xf7fffe800ffffe38

def z242 : W := mkw 0x07603e0002002100 0x00ec07c000400420 0xbfe03f005e0071c6 0xf7fc07e00bc00e38

def z243 : W := mkw 0x261428986012ca16 0x04c285130c025942 0x261c0818603f8e05 0x44c381030c07f1c0

def z244 : W := mkw 0x87bfc1007dfb0480 0x10f7f8200fbf6090 0xbfffcf007fff8fc7 0xd7fff9e00ffff1f8

def z245 : W := mkw 0x201400b000161022 0x040280160002c204 0x001800e0001c0000 0x0003001c00038000

def z246 : W := mkw 0x116017000b402580 0x022c02e0016804b0 0xbde037005fc071c6 0xf7bc06e00bf80e38

def z247 : W := mkw 0x47febed500000000 0x08ffd7daa0000000 0x87fcfbf980000000 0x30ff9f7f30000000

def z248 : W := mkw 0x0000000800008214 0x0000000100001042 0x0204081820038e00 0x00408103040071c0

def z249 : W := mkw 0x8734c00069930000 0x10e698000d326000 0x263cc00061ff8005 0x44c798000c3ff000

def z250 : W := mkw 0x0120000009000000 0x0024000001200000 0x91e000001fc00000 0x923c000003f80000

def z251 : W := mkw 0x28df14fe163eb37f 0x851be29fc2c7d66f 0xfddf34fe5e3ff1ff 0xffbbe69fcbc7fe3f

def z252 : W := mkw 0x0720280069004800 0x00e405000d200900 0xbfe038007fc07e06 0xf7fc07000ff80fc0

def z253 : W := mkw 0x40403fdf804086dd 0x080807fbf00810db 0x48003fff80000ffa 0x290007fff00001ff

def z254 : W := mkw 0x809fc00a94bb825d 0x1013f8015297704b 0x401fc01f803f8039 0x0803f803f007f007

def z255 : W := mkw 0x0841146612243169 0x8108228cc244862d 0x580334e6102071ff 0xeb00669cc2040e3f

def z256 : W := mkw 0x2615699af0f3cedf 0x04c2ad335e1e79db 0x5a27cf1fb1e38fff 0xcb44f9e3f63c71ff

def z257 : W := mkw 0x08cb1466162c3169 0x8119628cc2c5862d 0xd9c334e61e0071fa 0xbb38669cc3c00e3f

def z258 : W := mkw 0xa61568b87dbfda36 0x14c2ad170fb7fb46 0x7e1c38f87ffffe3f 0x6fc3871f0fffffc7

def z259 : W := mkw 0x4120820100000000 0x0824104020000000 0x0020c30180000000 0x0004186030000000

def z260 : W := mkw 0x4734aa9100000000 0x08e6955220000000 0x463cfbf980000003 0x68c79f7f30000000

def z261 : W := mkw 0x07bf800014280000 0x00f7f00002850000 0xb7ffc0005e3c0005 0xd6fff8000bc78000

def z262 : W := mkw 0x97ffd7007ffb2580 0x12fffae00fff64b0 0xb7ffc7007fff81c5 0xd6fff8e00ffff038

def z263 : W := mkw 0x261429b86056deb6 0x04c285370c0adbd6 0x7e3c3ff871ffffff 0xefc787ff0e3fffff

def z264 : W := mkw 0x49eb964716282149 0x893d72c8e2c50429 0x91e3c7079e0001c0 0x923c78e0f3c00038

def z265 : W := mkw 0x872140007dbb0000 0x10e428000fb76000 0xb7e000007fff8004 0xd6fc00000ffff000

def z266 : W := mkw 0x08cb1466162c3169 0x8119628cc2c5862d 0xb9c304065e3c71fc 0x97386080cbc78e3f

def z267 : W := mkw 0xa7bfc0287dbfda36 0x14f7f8050fb7fb46 0xbfffc0007ffffe3d 0xd7fff8000fffffc7

def z268 : W := mkw 0x261428b060165822 0x04c285160c02cb04 0x241830e0401c7000 0x2483061c08038e00

def z269 : W := mkw 0x4fffbed716282149 0x89fff7dae2c50429 0xd7ffffff9e0001c3 0xfafffffff3c00038

def z270 : W := mkw 0x061428b000041020 0x00c2851600008204 0x6e1c38f8403c703f 0x6dc3871f08078e07

def z271 : W := mkw 0x0721400079a10000 0x00e428000f342000 0xb7e7c0007fe38005 0xd6fcf8000ffc7000

def z272 : W := mkw 0x08cb546616ad3169 0x81196a8cc2d5a62d 0xfffff4e67ffff1ff 0xfffffe9ccffffe3f

def z273 : W := mkw 0x37743fb06b567da2 0x06ee87f60d6acfb4 0xbff83fe07fdc7fc6 0xf7ff07fc0ffb8ff8

def z274 : W := mkw 0x4774bed500000000 0x08ee97daa0000000 0x4224ffff80000002 0x28449ffff0000000

def z275 : W := mkw 0x809fc00014bb0000 0x1013f80002976000 0xb5dfc0005e3f8005 0xd6bbf8000bc7f000

def z276 : W := mkw 0x17eb3f007f686d80 0x02fd67e00fed0db0 0xbffb3f007ffc7fc7 0xf7ff67e00fff8ff8

def z277 : W := mkw 0x37757fbafbf7ffff 0x06eeaff75f7effff 0xffffffffffffffff 0xffffffffffffffff

def z278 : W := mkw 0x08cb144616282149 0x81196288c2c50429 0x91c304061e0001c0 0x92386080c3c00038

def z279 : W := mkw 0x47febed569000000 0x08ffd7daad200000 0xf7ffffffffc00007 0xfefffffffff80000

def z280 : W := mkw 0x088b406e94ad927d 0x8111680dd295b24f 0x401fc0ff803f8039 0x0803f81ff007f007

def z281 : W := mkw 0x00ca144400000000 0x0019428880000000 0x81c3040600000000 0x90386080c0000000

def z282 : W := mkw 0x261428b86016da36 0x04c285170c02db46 0x4a0438f82003fe3a 0x2940871f04007fc7

def z283 : W := mkw 0x67febefd6016da36 0x0cffd7dfac02db46 0xefdc38f8603ffe3f 0x7dfb871f0c07ffc7

def z284 : W := mkw 0x1feb3f667f6c7de9 0x83fd67eccfed8fbd 0xfffb3fe67ffc7fff 0xffff67fccfff8fff

def z285 : W := mkw 0x261400286016da36 0x04c280050c02db46 0x2e1c0000603ffe3d 0x45c380000c07ffc7

def z286 : W := mkw 0x10403e0002006900 0x020807c000400d20 0x0000300000007000 0x2000060000000e00

def z287 : W := mkw 0xa7bfe8b07dbf5822 0x14f7fd160fb7eb04 0xb7fff0e07ffff005 0xf6fffe1c0ffffe00

def z288 : W := mkw 0x37743eb86b16fb36 0x06ee87d70d62df66 0xefdc38f86e3ffe3f 0x7dfb871f0dc7ffc7

def z289 : W := mkw 0x47fffed510a10000 0x08ffffdaa2142000 0xd7ffffffb1e38007 0xfafffffff63c7000

def z290 : W := mkw 0xc7fefed569930000 0x18ffdfdaad326000 0xc7ffffffa1c38003 0xf8fffffff4387000

def z291 : W := mkw 0x200029ba8044deff 0x0400053750089bdf 0x48003fff80007ffa 0x290007fff0000fff

def z292 : W := mkw 0x116017000b402580 0x022c02e0016804b0 0x91e007001fc001c0 0x923c00e003f80038

def z293 : W := mkw 0x0001400a90a1825d 0x000028015214304b 0x0000000000238038 0x0000000000047007

def z294 : W := mkw 0x00000102804004c9 0x0000002050080099 0x00000707800001c0 0x000000e0f0000038

def z295 : W := mkw 0x6fffbeff763efb7f 0x8dfff7dfeec7df6f 0xfffffffffe3fffff 0xffffffffffc7ffff

def z296 : W := mkw 0x489f80f7142c1069 0x8913f01ee285820d 0x401fc0ff803c0039 0x0803f81ff0078007

def z297 : W := mkw 0x97fffe007fbb6900 0x12ffffc00ff76d20 0xb7fff0007ffff005 0xf6fffe000ffffe00

def z298 : W := mkw 0x87bfe8007dbb4800 0x10f7fd000fb76900 0xbffff8007ffffe07 0xf7ffff000fffffc0

def z299 : W := mkw 0x201400b800169236 0x040280170002d246 0x401c00f8003f8039 0x0803801f0007f007

def z300 : W := mkw 0x16403f0062406d80 0x02c807e00c480db0 0x2e003f0060007fc6 0x65c007e00c000ff8

def z301 : W := mkw 0x0000000800008214 0x0000000100001042 0x4004001800238039 0x0800800300047007

def z302 : W := mkw 0x408a804500000000 0x08115008a0000000 0x0003c00780000000 0x00007800f0000000

def z303 : W := mkw 0x4734eb9980c18694 0x08e69d73301830d2 0x0224cb19a1c38e00 0x00449963343871c0

def z304 : W := mkw 0x261528ba7036da7f 0x04c2a5174e06db4f 0x7e1f3cfe703fffff 0xefc3e79fce07ffff

def z305 : W := mkw 0x261469b8e0d7deb6 0x04c28d371c1afbd6 0x6e3cfbf9e1fffe3f 0x6dc79f7f3c3fffc7

def z306 : W := mkw 0x1001410afbe1efdd 0x020028215f7c3dfb 0x380000007fe3fffc 0x070000000ffc7fff

def z307 : W := mkw 0x47febed500000000 0x08ffd7daa0000000 0xc5d83fff80000002 0x38bb07fff0000000

def z308 : W := mkw 0x4ffebef702043169 0x89ffd7dee040862d 0xcfffffff800071fb 0xf9fffffff0000e3f

def z309 : W := mkw 0x17206b08e9c1ce94 0x02e40d611d3839d2 0x0224cb19a1c38e00 0x00449963343871c0

def z310 : W := mkw 0x81aa80000d080000 0x1035500001a10000 0x81c000000e000000 0x1038000001c00000

def z311 : W := mkw 0x60403efd0004da36 0x0c0807dfa0009b46 0x48003fff80007e3a 0x290007fff0000fc7

def z312 : W := mkw 0x66543efd6016da36 0x0cca87dfac02db46 0x6e1c3fffe03ffe3f 0x6dc387fffc07ffc7

def z313 : W := mkw 0x0614289000000000 0x00c2851200000000 0x461c38f800000003 0x68c3871f00000000

def z314 : W := mkw 0x87bf80007d3a0000 0x10f7f0000fa74000 0xb5db00005e3c0005 0xd6bb60000bc78000

def z315 : W := mkw 0x0000000069000000 0x000000000d200000 0x300000007fc00004 0x060000000ff80000

def z316 : W := mkw 0x273428b86916da36 0x04e685170d22db46 0xfffc38f87ffffe3f 0xffff871f0fffffc7

def z317 : W := mkw 0x08cb554696e925c9 0x81196aa8d2dd24b9 0x91e3c7079fc001c0 0x923c78e0f3f80038

def z318 : W := mkw 0x81abc1029de904c9 0x1035782053bd2099 0x91e3c7079fc001c0 0x923c78e0f3f80038

def z319 : W := mkw 0x0001410a90e186dd 0x00002821521c30db 0x58000f1fb1e38ffe 0x0b0001e3f63c71ff

def z320 : W := mkw 0x41ebd74f90e186dd 0x083d7ae9f21c30db 0xdbe7cf1fb1e38fff 0xdb7cf9e3f63c71ff

def z321 : W := mkw 0x0001400810a18214 0x0000280102143042 0x5a27c81831e38e3f 0xcb44f903063c71c7

def z322 : W := mkw 0xb7ffffb87fffffb6 0x16fffff70ffffff6 0xfffffff87fffffff 0xffffffff0fffffff

def z323 : W := mkw 0x07bea89000000000 0x00f7d51200000000 0xc7fff8f800000003 0xf8ffff1f00000000

def z324 : W := mkw 0x0001000210200049 0x0000200042040009 0x10030406100001c0 0x82006080c2000038

def z325 : W := mkw 0x17613f027b606dc9 0x02ec27e04f6c0db9 0xffe33f067fe07fff 0xfffc67e0cffc0fff

def z326 : W := mkw 0x40403ed500000000 0x080807daa0000000 0x000030e000000000 0x2000061c00000000

def z327 : W := mkw 0x201400b800169236 0x040280170002d246 0x6c1c30f8403ff03f 0x6d83861f0807fe07

def z328 : W := mkw 0x41eabed500000000 0x083d57daa0000000 0xc1e3ffff80000002 0xb83c7ffff0000000

def z329 : W := mkw 0x172001006b406d80 0x02e400200d680db0 0xbfe000007fc07fc4 0xd7fc00000ff80ff8

def z330 : W := mkw 0x6734aab96016da36 0x0ce695572c02db46 0x6e3cfbf9e03ffe3f 0x6dc79f7f3c07ffc7

def z331 : W := mkw 0x87bfc0001da90000 0x10f7f80003b52000 0x97ffc0001fc00001 0xd2fff80003f80000

def z332 : W := mkw 0x160029006b406d80 0x02c005200d680db0 0x3e0038007fc07fc6 0x67c007000ff80ff8

def z333 : W := mkw 0x8014c00000930000 0x1002980000126000 0x0004c00000038000 0x0000980000007000

def z334 : W := mkw 0x009e800000000000 0x0013d00000000000 0x001fc00000000001 0x0003f80000000000

def z335 : W := mkw 0x0000000002002100 0x0000000000400420 0x380000005e0071c4 0x070000000bc00e38

def z336 : W := mkw 0x08010022142c1069 0x810020044285820d 0x00000000003c0038 0x0000000000078007

def z337 : W := mkw 0x28cb146e763efb7f 0x8519628dcec7df6f 0xfddb34e67e3fffff 0xffbb669ccfc7ffff

def z338 : W := mkw 0x0840146602043169 0x8108028cc040862d 0x6c1834e6403c71ff 0x6d83069cc8078e3f

def z339 : W := mkw 0x4fffffff96edb7fd 0x89fffffff2ddb6ff 0xffffffffffffffff 0xffffffffffffffff

def z340 : W := mkw 0x5734ab9169404c80 0x0ae695722d280990 0x0224cb19a1c00e00 0x00449963343801c0

def z341 : W := mkw 0x47603ed500000000 0x08ec07daa0000000 0xc7e03fff80000002 0xf8fc07fff0000000

def z342 : W := mkw 0x0000410880c18694 0x00000821101830d2 0x0000000021c38e00 0x00000000043871c0

def z343 : W := mkw 0x08cb156e966cb7fd 0x811962add2cd96ff 0xfddb3fffde3c7fff 0xffbb67fffbc78fff

def z344 : W := mkw 0x87bfc0007dbb0000 0x10f7f8000fb76000 0xa5dfc0004e3f8001 0x14bbf80009c7f000

def z345 : W := mkw 0xa7bea8b86d1eda36 0x14f7d5170da3db46 0xefdc38f86e3ffe3f 0x7dfb871f0dc7ffc7

def z346 : W := mkw 0x47beaa9100000000 0x08f7d55220000000 0x87ffcb1980000001 0xd0fff96330000000

def z347 : W := mkw 0x47febed500000000 0x08ffd7daa0000000 0xc5dff0ff80000001 0x38bbfe1ff0000000

def z348 : W := mkw 0x07be800000000000 0x00f7d00000000000 0x85d8000000000000 0x10bb000000000000

def z349 : W := mkw 0x0fff9466162c3169 0x81fff28cc2c5862d 0xfffff4e65e3c71ff 0xfffffe9ccbc78e3f

def z350 : W := mkw 0x41ea964500000000 0x083d52c8a0000000 0xc3e7cf1f80000003 0xd87cf9e3f0000000

def z351 : W := mkw 0x0001400010a10000 0x0000280002142000 0x5227cf1fb1e38007 0xca44f9e3f63c7000

def z352 : W := mkw 0x088a0064040c1020 0x8111400c80818204 0x001800e0001c0000 0x0003001c00038000

def z353 : W := mkw 0x89ebd4461fa92149 0x913d7a88c3f52429 0x91e3c4061fc001c0 0x923c7880c3f80038

def z354 : W := mkw 0x0000000000000000 0x0000000000000000 0x0204000020238005 0x4040800004047000

def z355 : W := mkw 0x0001410290e104c9 0x00002820521c2099 0x5823c70791e001ff 0xcb0478e0f23c003f

def z356 : W := mkw 0x200000286016da36 0x040000050c02db46 0x6c1830e0603ffe3f 0x6d83061c0c07ffc7

def z357 : W := mkw 0x861540007dbb0000 0x10c2a8000fb76000 0x361c00007fff8005 0x46c380000ffff000

def z358 : W := mkw 0x81abc0001da90000 0x1035780003b52000 0x93e7c0003fe38005 0xd27cf80007fc7000

def z359 : W := mkw 0x0801412a96edb7fd 0x8100282552ddb6ff 0x7a27cf1fffffffff 0xcf44f9e3ffffffff

def z360 : W := mkw 0x0000010880408694 0x00000021100810d2 0x00000b1980000e00 0x00000163300001c0

def z361 : W := mkw 0x060028086000ca14 0x00c005010c001942 0x6e0438186023fe3f 0x6dc087030c047fc7

def z362 : W := mkw 0x8fffd56effffb7fd 0x91fffaaddffff6ff 0xffffffffffffffff 0xffffffffffffffff

def z363 : W := mkw 0x17603e006b006900 0x02ec07c00d600d20 0xafc038006e007e06 0x75f807000dc00fc0

def z364 : W := mkw 0x17202b0069404c80 0x02e405600d280990 0x1a200f0031c00fc6 0xc34401e0063801f8

def z365 : W := mkw 0x81abc0001da90000 0x1035780003b52000 0xb5fbc0005ffc0005 0xd6bf78000bff8000

def z366 : W := mkw 0x8fbfc0227fbf3169 0x91f7f8044ff7e62d 0xbfffc0007ffff1fd 0xd7fff8000ffffe3f

def z367 : W := mkw 0x8734800069120000 0x10e690000d224000 0x0000000000000000 0x0000000000000000

def z368 : W := mkw 0x116157029be125c9 0x022c2ae0537c24b9 0x91e3c7079fc001c0 0x923c78e0f3f80038

def z369 : W := mkw 0x0720010069400480 0x00e400200d280090 0xbfe00f007fc00fc6 0xd7fc01e00ff801f8

def z370 : W := mkw 0x0801000216282149 0x8100200042c50429 0x100000001e0001c0 0x0200000003c00038

def z371 : W := mkw 0x0040140002002100 0x0008028000400420 0xa5c030004e007000 0x34b8060009c00e00

def z372 : W := mkw 0x669ea8fd6016da36 0x0cd3d51fac02db46 0x6e1ff8ffe03ffe3f 0x6dc3ff1ffc07ffc7

def z373 : W := mkw 0x18cb3f66166c7de9 0x831967ecc2cd8fbd 0xfddb3fe65e3c7fff 0xffbb67fccbc78fff

def z374 : W := mkw 0x0001400290a10049 0x0000280052142009 0x0003c00780000000 0x00007800f0000000

def z375 : W := mkw 0x0000002000041020 0x0000000400008204 0x480030e00000703a 0x2900061c00000e07

def z376 : W := mkw 0x0000000000000000 0x0000000000000000 0x0023c70780000000 0x800478e0f0000000

def z377 : W := mkw 0x0001410290e104c9 0x00002820521c2099 0x5227cf1f91c001c3 0xca44f9e3f2380038

def z378 : W := mkw 0x0000000000000000 0x0000000000000000 0x1220000031c00004 0xc244000006380000

def z379 : W := mkw 0x0000000000000000 0x0000000000000000 0x4007c01f80000001 0x0800f803f0000000

def z380 : W := mkw 0x088b0066142c1069 0x8111600cc285820d 0x581b04e6103c01ff 0xcb03609cc207803f

def z381 : W := mkw 0x07603e0000000000 0x00ec07c000000000 0x85c0300000000000 0x30b8060000000000

def z382 : W := mkw 0x00ca146400041020 0x0019428c80008204 0xeddb34e6403c703f 0xfdbb669cc8078e07

def z383 : W := mkw 0x8001410afdfb86dd 0x100028215fbf70db 0x7a27cf1fffff8fff 0xcf44f9e3fffff1ff

def z384 : W := mkw 0x0600280060004800 0x00c005000c000900 0x2400300040007000 0x2480060008000e00

def z385 : W := mkw 0x19eb17661f6c35e9 0x833d62ecc3ed86bd 0xfdfb37e65ffc71ff 0xffbf66fccbff8e3f

def z386 : W := mkw 0x91ebd7001fe92580 0x123d7ae003fd24b0 0x91e3c7001fc001c0 0x923c78e003f80038

def z387 : W := mkw 0x08ca146602043169 0x8119428cc040862d 0xcddb34e6000071fb 0xf9bb669cc0000e3f

def z388 : W := mkw 0x0040150002402580 0x000802a0004804b0 0xbfe03f007fc07fc6 0xf7fc07e00ff80ff8

def z389 : W := mkw 0x0000010000400480 0x0000002000080090 0x08000f0000000fc2 0x010001e0000001f8

def z390 : W := mkw 0x200028b000045822 0x0400051600008b04 0x000030e000007000 0x2000061c00000e00

def z391 : W := mkw 0x17617f0afbe1efdd 0x02ec2fe15f7c3dfb 0xbfe03f007fe3fffe 0xf7fc07e00ffc7fff

def z392 : W := mkw 0x06de3cd400000000 0x00dbc79a80000000 0xc7df3cfe00000003 0xf8fbe79fc0000000

def z393 : W := mkw 0x07febe0000000000 0x00ffd7c000000000 0x87ffff0000000003 0xf0ffffe000000000

def z394 : W := mkw 0x076014006b002100 0x00ec02800d600420 0xbfe034007fc071c6 0xf7fc06800ff80e38

def z395 : W := mkw 0x0ecb3c66762c7969 0x81d9678ccec58f2d 0xffdb3ce67e3c7fff 0xfffb679ccfc78fff

def z396 : W := mkw 0x0001400a90a1825d 0x000028015214304b 0x5227c01fb1e3803d 0xca44f803f63c7007

def z397 : W := mkw 0x0041140212202149 0x0008228042440429 0xfdc334065e2071ff 0xffb86680cbc40e3f

def z398 : W := mkw 0x8001410afdfb86dd 0x100028215fbf70db 0x380000007fff8ffc 0x070000000ffff1ff

def z399 : W := mkw 0x26146998e0d3ce96 0x04c28d331c1a79d2 0x0224cb19a1c38e00 0x00449963343871c0

def z400 : W := mkw 0x17603f206b447da0 0x02ec07e40d688fb4 0xfff83fe07ffc7fff 0xffff07fc0fff8fff

def z401 : W := mkw 0x269f28b8743eda36 0x04d3e5170e87db46 0xffdf38f87e3ffe3f 0xfffbe71f0fc7ffc7

def z402 : W := mkw 0x0001410a90e186dd 0x00002821521c30db 0x4807cf1f80238ffb 0x0900f9e3f00471ff

def z403 : W := mkw 0x0000000800008214 0x0000000100001042 0x0800000020238e3c 0x01000000040471c7

def z404 : W := mkw 0x47febed502002100 0x08ffd7daa0400420 0xffffffffde0071c7 0xfffffffffbc00e38

def z405 : W := mkw 0x0001410a90e186dd 0x00002821521c30db 0x5a04081831e38fff 0x4b408103063c71ff

def z406 : W := mkw 0x57603fd56b406d80 0x0aec07faad680db0 0xffe03fffffc07fc6 0xfffc07fffff80ff8

def z407 : W := mkw 0x17603f0069404c80 0x02ec07e00d280990 0x87e03f0021c00e02 0xf0fc07e0043801c0

def z408 : W := mkw 0x0000002000041020 0x0000000400008204 0x28000000403c703c 0x0500000008078e07

def z409 : W := mkw 0x0614000060120000 0x00c280000c024000 0x0204000020038000 0x0040800004007000

def z410 : W := mkw 0x87abc0007da90000 0x10f578000fb52000 0xb7e3c0007fc00004 0xd6fc78000ff80000

def z411 : W := mkw 0x67febedd6012ca16 0x0cffd7dbac025942 0xc7ffffffa0038e03 0xf8fffffff40071c0

def z412 : W := mkw 0x27bea8b86016da36 0x04f7d5170c02db46 0xeffff8f8603ffe3f 0xfdffff1f0c07ffc7

def z413 : W := mkw 0x0614289000000000 0x00c2851200000000 0x463fffff80000003 0xe8c7fffff0000000

def z414 : W := mkw 0x008b000014280000 0x0011600002850000 0x91c300001e000000 0x9238600003c00000

def z415 : W := mkw 0x0000000000000000 0x0000000000000000 0x2c00300040007006 0x6580060008000e00

def z416 : W := mkw 0x00ca144402002100 0x0019428880400420 0xfddb34e65e0071c7 0xffbb669ccbc00e38

def z417 : W := mkw 0x1feb7f6effedfffd 0x83fd6feddffdbfff 0xffffffffffffffff 0xffffffffffffffff

def z418 : W := mkw 0x0001400210a10049 0x0000280042142009 0x5a27c40631e381ff 0xcb44f880c63c703f

def z419 : W := mkw 0x57febed56b006900 0x0affd7daad600d20 0xa5d830e04e007000 0x34bb061c09c00e00

def z420 : W := mkw 0x8735c00079b30000 0x10e6b8000f366000 0x1227c00031e38005 0xc244f800063c7000

def z421 : W := mkw 0x8120c00009810000 0x1024180001302000 0x0020c00001c00000 0x0004180000380000

def z422 : W := mkw 0x2001412af0f7deff 0x040028255e1efbdf 0x7a27cf1ff1ffffff 0xcf44f9e3fe3fffff

def z423 : W := mkw 0x0001410a90e186dd 0x00002821521c30db 0x5823cf1f91c00ffa 0x8b0479e3f23801ff

def z424 : W := mkw 0x261569baf0f7deff 0x04c2ad375e1efbdf 0x7e1c38f871ffffff 0x6fc3871f0e3fffff

def z425 : W := mkw 0x261428b060165822 0x04c285160c02cb04 0x261c30e0603ff005 0x64c3861c0c07fe00

def z426 : W := mkw 0x808b40007dbb0000 0x101168000fb76000 0xb5db00007fff8005 0xd6bb60000ffff000

def z427 : W := mkw 0x08cb1466162c3169 0x8119628cc2c5862d 0x481b34e6003c71fb 0x2903669cc0078e3f

def z428 : W := mkw 0x47ffbed710200049 0x08fff7dae2040009 0xdfffffff902001ff 0xfbfffffff204003f

def z429 : W := mkw 0x0000010a804086dd 0x00000021500810db 0x0800000000000ff8 0x01000000000001ff

def z430 : W := mkw 0x87ffd4447dbb0000 0x10fffa888fb76000 0xf7fff4e67fff8007 0xfefffe9ccffff000

def z431 : W := mkw 0x47ffffd790e104c9 0x08fffffaf21c2099 0xd7ffffff91c001c3 0xfafffffff2380038

def z432 : W := mkw 0x07bfc00010a10000 0x00f7f80002142000 0x97ffc00031e38005 0xd2fff800063c7000

def z433 : W := mkw 0x0000280000004800 0x0000050000000900 0x0800380000007e02 0x2100070000000fc0

def z434 : W := mkw 0x809fc10a94fb86dd 0x1013f821529f70db 0x5a3fcf1fb1ff8fff 0xcb47f9e3f63ff1ff

def z435 : W := mkw 0x49eb9667162c3169 0x893d72cce2c5862d 0xfdfbf7e7de3c71ff 0xffbf7efcfbc78e3f

def z436 : W := mkw 0x0edf1466763e3169 0x81dbe28ccec7c62d 0xffdf34e67e3ff1ff 0xfffbe69ccfc7fe3f

def z437 : W := mkw 0x2edf7dfef6ffffff 0x85dbefbfdedfffff 0xffffffffffffffff 0xffffffffffffffff

def z438 : W := mkw 0x18403f6602447de9 0x830807ecc0488fbd 0x48003fe600007ffa 0x290007fcc0000fff

def z439 : W := mkw 0x41ea964500000000 0x083d52c8a0000000 0xc5fbf7e780000003 0xf8bf7efcf0000000

def z440 : W := mkw 0x0001000210200049 0x0000200042040009 0x5a27cf1f902001ff 0xcb44f9e3f204003f

def z441 : W := mkw 0x609e80fd00169236 0x0c13d01fa002d246 0x401fc0ff803f8039 0x0803f81ff007f007

def z442 : W := mkw 0x4014809100000000 0x0802901220000000 0x0004c01980000000 0x0000980330000000

def z443 : W := mkw 0x07ab00007d280000 0x00f560000fa50000 0xb7fb00007ffc0005 0xd6ff60000fff8000

def z444 : W := mkw 0x17603f006b406d80 0x02ec07e00d680db0 0x93e00f003fc00fc0 0x927c01e007f801f8

def z445 : W := mkw 0x48cb3ef7162c3169 0x891967dee2c5862d 0xfddb3fffde3c71ff 0xffbb67fffbc78e3f

def z446 : W := mkw 0x97febf006f5a6d80 0x12ffd7e00deb4db0 0xbff83f007fdc7fc6 0xf7ff07e00ffb8ff8

def z447 : W := mkw 0xa7bfe8987dbbca16 0x14f7fd130fb77942 0xb7ffc8187fff8e05 0xd6fff9030ffff1c0

def z448 : W := mkw 0x0014000000120000 0x0002800000024000 0x001c0000003f8001 0x000380000007f000

def z449 : W := mkw 0x50403fd502406d80 0x0a0807faa0480db0 0x48003fff80007fc2 0x290007fff0000ff8

def z450 : W := mkw 0x0614280060124800 0x00c285000c024900 0x2e1c3800603ffe07 0x65c387000c07ffc0

def z451 : W := mkw 0x47eabe4500000000 0x08fd57c8a0000000 0x87e3ff0780000002 0xf0fc7fe0f0000000

def z452 : W := mkw 0x88dfd46616bf3169 0x911bfa8cc2d7e62d 0xfddff4e65e3ff1ff 0xffbbfe9ccbc7fe3f

def z453 : W := mkw 0x4040164500000000 0x080802c8a0000000 0x0000070780000000 0x000000e0f0000000

def z454 : W := mkw 0x47febedd00008214 0x08ffd7dba0001042 0xcfffffffa0238e3f 0xf9fffffff40471c7

def z455 : W := mkw 0x0160160000000000 0x002c02c000000000 0x81e0070000000000 0x903c00e000000000

def z456 : W := mkw 0x07603e0060004800 0x00ec07c00c000900 0xafe03f0060007e06 0xf5fc07e00c000fc0

def z457 : W := mkw 0x26543cb86216fb36 0x04ca87970c42df66 0xffdc3cf87e3fffff 0xfffb879f0fc7ffff

def z458 : W := mkw 0x1120030009400480 0x0224006001280090 0x0020030001c00000 0x0004006000380000

def z459 : W := mkw 0xd7ffffd57ffb6d80 0x1afffffaafff6db0 0xffffffffffffffc7 0xfffffffffffffff8

def z460 : W := mkw 0x47feffdd80c18694 0x08ffdffbb01830d2 0xc7ffffffa1c38e03 0xf8fffffff43871c0

def z461 : W := mkw 0x0000410880c18694 0x00000821101830d2 0x4a24cb19a1e38e3f 0x49449963343c71c7

def z462 : W := mkw 0x0600000060000000 0x00c000000c000000 0x2600000060000004 0x44c000000c000000

def z463 : W := mkw 0x409e80d500000000 0x0813d01aa0000000 0x001800e000000000 0x0003001c00000000

def z464 : W := mkw 0x1000010002406d80 0x0200002000480db0 0x0800000000007fc0 0x0100000000000ff8

def z465 : W := mkw 0x67fffffff0f7deff 0x0cfffffffe1efbdf 0xfffffffff1ffffff 0xfffffffffe3fffff

def z466 : W := mkw 0x069f0000743a0000 0x00d3e0000e874000 0xb7df00007e3f8005 0xd6fbe0000fc7f000

def z467 : W := mkw 0x87fffe007dbb0000 0x10ffffc00fb76000 0xb7ffff007fff8007 0xf6ffffe00ffff000

def z468 : W := mkw 0x17743f906b406d80 0x02ee87f20d680db0 0xfffc3ff87fc07fc7 0xffff87ff0ff80ff8

def z469 : W := mkw 0x47febed560120000 0x08ffd7daac024000 0xe7ffffffe03f8007 0xfcfffffffc07f000

def z470 : W := mkw 0x0000000000000000 0x0000000000000000 0x0227c00000000001 0xc044f80000000000

def z471 : W := mkw 0x409fc0df90a1825d 0x0813f81bf214304b 0x401fc0ff80238039 0x0803f81ff0047007

def z472 : W := mkw 0x300001286b56ffb6 0x060000250d6adff6 0x380000007ffffffc 0x070000000fffffff

def z473 : W := mkw 0x08cb1466162c3169 0x8119628cc2c5862d 0xb5db34e65e1c71c0 0xb6bb669ccbc38e38

def z474 : W := mkw 0x97bfeb007dfb4c80 0x12f7fd600fbf6990 0xb7ffcb007fff8e05 0xd6fff9600ffff1c0

def z475 : W := mkw 0x200028b80004da36 0x0400051700009b46 0x6c1838f8403c7e3f 0x6d83071f08078fc7

def z476 : W := mkw 0x469ea8d500000000 0x08d3d51aa0000000 0x461ff8ff80000003 0x68c3ff1ff0000000

def z477 : W := mkw 0x08010022162c3169 0x8100200442c5862d 0x7c1830e05e3c71ff 0x6f83061c0bc78e3f

def z478 : W := mkw 0x0614289060120000 0x00c285120c024000 0x661c38f8603f8007 0x6cc3871f0c07f000

def z479 : W := mkw 0x261428b060165822 0x04c285160c02cb04 0x6c1830e0403c703f 0x6d83061c08078e07

def z480 : W := mkw 0x5fffbff77f6c7de9 0x8bfff7feefed8fbd 0xfffffffffffc7fff 0xffffffffffff8fff

def z481 : W := mkw 0x10403f0002406d80 0x020807e000480db0 0xbdc03f005e007fc6 0xf7b807e00bc00ff8

def z482 : W := mkw 0x87bfc00afdbb825d 0x10f7f8015fb7704b 0xf7ffc01fffff803d 0xdefff803fffff007

def z483 : W := mkw 0x261568b870b7da36 0x04c2ad170e16fb46 0x7e3ff8f871fffe3f 0xefc7ff1f0e3fffc7

def z484 : W := mkw 0x37743f986b52ef96 0x06ee87f30d6a5df2 0xbfe43f187fc3ffc6 0xf7fc87e30ff87ff8

def z485 : W := mkw 0x08cb1466162c3169 0x8119628cc2c5862d 0xd1db04e61e3c01f9 0x9a3b609cc3c7803f

def z486 : W := mkw 0x260028286016da36 0x04c005050c02db46 0x2e003800603ffe3e 0x65c007000c07ffc7

def z487 : W := mkw 0xc7febed56d1a0000 0x18ffd7daada34000 0xa5d830e04e1c0000 0x34bb061c09c38000

def z488 : W := mkw 0x87bfc0007dbb0000 0x10f7f8000fb76000 0x023fc00021ff8001 0x0047f800043ff000

def z489 : W := mkw 0x17ea3f446b406d80 0x02fd47e88d680db0 0xfffb3fe67fc07fc7 0xffff67fccff80ff8

def z490 : W := mkw 0xa734e8b86997da36 0x14e69d170d32fb46 0x6e3cf8f861fffe3f 0x6dc79f1f0c3fffc7

def z491 : W := mkw 0x0001410290e104c9 0x00002820521c2099 0x1a23cf07b1c00fc6 0xc34479e0f63801f8

def z492 : W := mkw 0x1001410afbe1efdd 0x020028215f7c3dfb 0x7a27cf1fffe3ffff 0xcf44f9e3fffc7fff

def z493 : W := mkw 0x0000010000400480 0x0000002000080090 0x5a27cf1fb1c00fc7 0xcb44f9e3f63801f8

def z494 : W := mkw 0x260028b86004da36 0x04c005170c009b46 0x6e0038f860007e3e 0x6dc0071f0c000fc7

def z495 : W := mkw 0x18cb15667f6c7de9 0x831962accfed8fbd 0xfddb34e67ffc7fff 0xffbb669ccfff8fff

def z496 : W := mkw 0x008a000004080000 0x0011400000810000 0xa5d800004e1c0000 0x14bb000009c38000

def z497 : W := mkw 0x00403e0000000000 0x000807c000000000 0x00003f0000000002 0x200007e000000000

def z498 : W := mkw 0x0614000860128214 0x00c280010c025042 0x6e1c0818603f8e3f 0x4dc381030c07f1c7

def z499 : W := mkw 0x17603f000b402580 0x02ec07e0016804b0 0x97e03f001fc001c2 0xf2fc07e003f80038

def z500 : W := mkw 0x41ebd74790e104c9 0x083d7ae8f21c2099 0x91e3c70791c001c0 0x923c78e0f2380038

def z501 : W := mkw 0x48403ef702043169 0x890807dee040862d 0x48003fff800071fa 0x290007fff0000e3f

def z502 : W := mkw 0x87bec00069930000 0x10f7d8000d326000 0x87ffc00021c38001 0xd0fff80004387000

def z503 : W := mkw 0x08000020060c3120 0x8100000400c18624 0x200000004e1c7000 0x0400000009c38e00

def z504 : W := mkw 0xc7ffffdffdfb86dd 0x18fffffbffbf70db 0xffffffffffff8fff 0xfffffffffffff1ff

def z505 : W := mkw 0x17603f006b406d80 0x02ec07e00d680db0 0xadc03f004e007fc2 0x35b807e009c00ff8

def z506 : W := mkw 0x47beaad500000000 0x08f7d55aa0000000 0x423fcbff80000001 0x0847f97ff0000000

def z507 : W := mkw 0x0014009000000000 0x0002801200000000 0x401c00f800000001 0x0803801f00000000

def z508 : W := mkw 0x0614289060004800 0x00c285120c000900 0x6e1c38f860007e07 0x6dc3871f0c000fc0

def z509 : W := mkw 0x28403cfe0204fb7f 0x8508079fc0409f6f 0x48003cfe00007ffa 0x2900079fc0000fff

def z510 : W := mkw 0x0000000000000000 0x0000000000000000 0xb5c000005e000004 0xd6b800000bc00000

def z511 : W := mkw 0x8735c0007dbb0000 0x10e6b8000fb76000 0x3224c0007fff8004 0x064498000ffff000

def z512 : W := mkw 0x8ffe94646f1e3120 0x91ffd28c8de3c624 0xa5d830e04e1c7000 0x34bb061c09c38e00

def z513 : W := mkw 0x17603e006b006900 0x02ec07c00d600d20 0xbdc034005e0071c6 0xf7b806800bc00e38

def z514 : W := mkw 0x261568baf0b7da7f 0x04c2ad175e16fb4f 0x6e1ff8ffe03ffe3f 0x6dc3ff1ffc07ffc7

def z515 : W := mkw 0x2edf3cfe763efb7f 0x85dbe79fcec7df6f 0xffdf3cfe7e3fffff 0xfffbe79fcfc7ffff

def z516 : W := mkw 0x10403f006b406d80 0x020807e00d680db0 0x38003f007fc07fc6 0x270007e00ff80ff8

def z517 : W := mkw 0x0000400880818214 0x0000080110103042 0x0004c01980038000 0x0000980330007000

def z518 : W := mkw 0x87bfc00014bb0000 0x10f7f80002976000 0x87ffc000003f8001 0xd0fff8000007f000

def z519 : W := mkw 0x0721410af9e186dd 0x00e428215f3c30db 0xffe7cf1fffe38fff 0xdffcf9e3fffc71ff

def z520 : W := mkw 0x08cb556e96edb7fd 0x81196aadd2ddb6ff 0xfddb34e67fffffff 0xffbb669ccfffffff

def z521 : W := mkw 0x008b410a94e986dd 0x00116821529d30db 0xffffcf1fffff8fff 0xdffff9e3fffff1ff

def z522 : W := mkw 0x47be80d500000000 0x08f7d01aa0000000 0xc7ffc0ff80000001 0xd8fff81ff0000000

def z523 : W := mkw 0x4734aa9100000000 0x08e6955220000000 0x0000000000000000 0x0000000000000000

def z524 : W := mkw 0x2e543cfe6216fb7f 0x85ca879fcc42df6f 0x6e1c3cfe603fffff 0x6dc3879fcc07ffff

def z525 : W := mkw 0x261428986012ca16 0x04c285130c025942 0x461c38f820038e03 0x68c3871f040071c0

def z526 : W := mkw 0x800140001da90000 0x1000280003b52000 0x100000001fc00000 0x0200000003f80000

def z527 : W := mkw 0x57eabf456b406d80 0x0afd57e8ad680db0 0xbfe3ff07ffc07fc6 0xf7fc7fe0fff80ff8

def z528 : W := mkw 0x08010022162c3169 0x8100200442c5862d 0x780304065e3c71ff 0xcf006080cbc78e3f

def z529 : W := mkw 0x8734c00069930000 0x10e698000d326000 0xb7e4c0007fc38004 0xd6fc98000ff87000

def z530 : W := mkw 0x08ca144406082100 0x8119428880c10420 0x81c000000e000000 0x1038000001c00000

def z531 : W := mkw 0x88cb54667fbf3169 0x91196a8ccff7e62d 0xfddb34e67ffff1ff 0xffbb669ccffffe3f

def z532 : W := mkw 0x261428b80004da36 0x04c2851700009b46 0x4e1c38f800007e3b 0x69c3871f00000fc7

def z533 : W := mkw 0x261428b86016da36 0x04c285170c02db46 0x421c08f8203f8e39 0x0843811f0407f1c7

def z534 : W := mkw 0x088b004614280049 0x81116008c2850009 0x0003000600000000 0x00006000c0000000

def z535 : W := mkw 0x008a000000000000 0x0011400000000000 0x85db000000000001 0xd0bb600000000000

def z536 : W := mkw 0x08cb144616282149 0x81196288c2c50429 0xbdc334065e0071c6 0xf7b86680cbc00e38

def z537 : W := mkw 0x0615410af0f386dd 0x00c2a8215e1e70db 0x7e3fcf1ff1ff8fff 0xcfc7f9e3fe3ff1ff

def z538 : W := mkw 0x0000010000400480 0x0000002000080090 0x02200b0021c00e00 0x00440160043801c0

def z539 : W := mkw 0x116017000b402580 0x022c02e0016804b0 0x9be00f003fc00fc6 0xd37c01e007f801f8

def z540 : W := mkw 0xc7fffed514bb0000 0x18ffffdaa2976000 0xc7ffffff803f8003 0xf8fffffff007f000

def z541 : W := mkw 0x0000000000000000 0x0000000000000000 0x02200f0000000002 0xc04401e000000000

def z542 : W := mkw 0x8fbfc0667dbf1069 0x91f7f80ccfb7e20d 0xf7ffc0e67fff803d 0xdefff81ccffff007

def z543 : W := mkw 0x261428b060165822 0x04c285160c02cb04 0x661c38f8401c7003 0x6cc3871f08038e00

def z544 : W := mkw 0x17743f006b526d80 0x02ee87e00d6a4db0 0xbffc3f007fffffc7 0xf7ff87e00ffffff8

def z545 : W := mkw 0x200169ba90e5deff 0x04002d37521cbbdf 0x5a27ffffb1e3ffff 0xeb44fffff63c7fff

def z546 : W := mkw 0x176017006b402580 0x02ec02e00d6804b0 0xb7e007007fc001c4 0xd6fc00e00ff80038

def z547 : W := mkw 0x81abc10a9de986dd 0x1035782153bd30db 0xdbe7cf1fbfe38fff 0xdb7cf9e3f7fc71ff

def z548 : W := mkw 0x87be80006d1a0000 0x10f7d0000da34000 0xb7f800007fdc0004 0xd6ff00000ffb8000

def z549 : W := mkw 0x100000006b006900 0x020000000d600d20 0x200000004e007000 0x0400000009c00e00

def z550 : W := mkw 0x08cb144616282149 0x81196288c2c50429 0xd9c304061e2001ff 0xdb386080c3c4003f

def z551 : W := mkw 0x0614289800008214 0x00c2851300001042 0x4e1c38f820238e3f 0x69c3871f040471c7

def z552 : W := mkw 0x2000002800169236 0x040000050002d246 0x00000000003f8038 0x000000000007f007

def z553 : W := mkw 0x261428b86016da36 0x04c285170c02db46 0x261c38f8601ffe00 0x24c3871f0c03ffc0

def z554 : W := mkw 0x0001400010a10000 0x0000280002142000 0x1000000031e38004 0x02000000063c7000

def z555 : W := mkw 0x0720000069000000 0x00e400000d200000 0x0220000021c00000 0x0044000004380000

def z556 : W := mkw 0x0001010a906086dd 0x00002021520c10db 0x58030f1f90200fff 0xcb0061e3f20401ff

def z557 : W := mkw 0x07743e9000000000 0x00ee87d200000000 0xc7fc3ff800000003 0xf8ff87ff00000000

def z558 : W := mkw 0x27743eb86016da36 0x04ee87d70c02db46 0xeffc3ff8603ffe3f 0xfdff87ff0c07ffc7

def z559 : W := mkw 0x0001400a90a1825d 0x000028015214304b 0x4227cf1f8023803b 0xc844f9e3f0047007

def z560 : W := mkw 0x088b0066162c3169 0x8111600cc2c5862d 0x781b00e65e3c71fd 0x0f03601ccbc78e3f

def z561 : W := mkw 0x17202b0069404c80 0x02e405600d280990 0x2e203b0061c07e06 0x65c407600c380fc0

def z562 : W := mkw 0xc7ffd6457dbb0000 0x18fffac8afb76000 0xb7ffc707ffff8005 0xd6fff8e0fffff000

def z563 : W := mkw 0x0001410a90e186dd 0x00002821521c30db 0x1a24cb19b1e38ffc 0x03449963363c71ff

def z564 : W := mkw 0x0001000014280000 0x0000200002850000 0x300000005e3c0004 0x060000000bc78000

def z565 : W := mkw 0x889fc06614bf1069 0x9113f80cc297e20d 0x401fc0e6003f8039 0x0803f81cc007f007

def z566 : W := mkw 0x900141007ffb6d80 0x120028200fff6db0 0x380000007fffffc4 0x070000000ffffff8

def z567 : W := mkw 0x8fffd4647fbf3120 0x91fffa8c8ff7e624 0xb7fff0e07ffff005 0xf6fffe1c0ffffe00

def z568 : W := mkw 0x08cb546e96adb37d 0x81196a8dd2d5b66f 0xfddff4ffde3ff1ff 0xffbbfe9ffbc7fe3f

def z569 : W := mkw 0x10403f0002406d80 0x020807e000480db0 0x1a203f0031c07fc6 0xe34407e006380ff8

def z570 : W := mkw 0x008a004400000000 0x0011400880000000 0x401b00e600000001 0x0803601cc0000000

def z571 : W := mkw 0x0000010000400480 0x0000002000080090 0x1020070011c001c0 0x820400e002380038

def z572 : W := mkw 0x87be80006d1a0000 0x10f7d0000da34000 0xa7ffc0004e1c0001 0xd4fff80009c38000

def z573 : W := mkw 0x0040140002002100 0x0008028000400420 0x91c004001e0001c0 0x9238008003c00038

def z574 : W := mkw 0x06403c0062006900 0x00c807800c400d20 0xbfc03c007e007fc6 0xf7f807800fc00ff8

def z575 : W := mkw 0x201541ba90f796ff 0x0402a837521ef2df 0x5a3fcfffb1ff8fff 0xcb47f9fff63ff1ff

def z576 : W := mkw 0x0720000000000000 0x00e4000000000000 0x87e0000000000000 0xd0fc000000000000

def z577 : W := mkw 0x00cb140016282100 0x0019628002c50420 0xbddb34005e3c71c7 0xf7bb66800bc78e38

def z578 : W := mkw 0xa09fc0b814bf9236 0x1413f8170297f246 0x401fc0f8003f8039 0x0803f81f0007f007

def z579 : W := mkw 0x4774be9100000000 0x08ee97d220000000 0x87e4ff1980000002 0xf0fc9fe330000000

def z580 : W := mkw 0x0000010a804086dd 0x00000021500810db 0x4a040f1fa0238fff 0x494081e3f40471ff

def z581 : W := mkw 0x0000002000041020 0x0000000400008204 0x241830e0401c7000 0x2483061c08038e00

def z582 : W := mkw 0x51ea97450b402580 0x0a3d52e8a16804b0 0x91e3c7079fc001c0 0x923c78e0f3f80038

def z583 : W := mkw 0x57febfd56b406d80 0x0affd7faad680db0 0xbff83fe07fc07fc6 0xf7ff07fc0ff80ff8

def z584 : W := mkw 0x57febfd569404c80 0x0affd7faad280990 0xc7ffffffa1c00e03 0xf8fffffff43801c0

def z585 : W := mkw 0x57febfd50b402580 0x0affd7faa16804b0 0xd7ffffff9fc001c3 0xfafffffff3f80038

def z586 : W := mkw 0x47febfdf804086dd 0x08ffd7fbf00810db 0xcfffffff80000ffb 0xf9fffffff00001ff

def z587 : W := mkw 0x07fe944400000000 0x00ffd28880000000 0xc7fff4e600000003 0xf8fffe9cc0000000

def z588 : W := mkw 0x37603fb86b44ffb6 0x06ec07f70d689ff6 0xffe03ff87fc07ffe 0xfffc07ff0ff80fff

def z589 : W := mkw 0x0615699a90e186dd 0x00c2ad33521c30db 0x5e3fffffb1e38fff 0xebc7fffff63c71ff

def z590 : W := mkw 0x17202b006b406d80 0x02e405600d680db0 0x3a200b007fc07fc4 0x074401600ff80ff8

def z591 : W := mkw 0x40debed500000000 0x081bd7daa0000000 0x401fffff80000003 0x2803fffff0000000

def z592 : W := mkw 0x47febed500000000 0x08ffd7daa0000000 0x87f83fe000000002 0xf0ff07fc00000000

def z593 : W := mkw 0x261428b86016da36 0x04c285170c02db46 0x6c1838f8401c7e3a 0x2d83071f08038fc7

def z594 : W := mkw 0x40417fdf90e186dd 0x08082ffbf21c30db 0x5a27ffffb1e38fff 0xeb44fffff63c71ff

def z595 : W := mkw 0x17607f08ebc1ef94 0x02ec0fe11d783df2 0xbfe4ff19ffc3ffc6 0xf7fc9fe33ff87ff8

def z596 : W := mkw 0x87bfc10afdfb86dd 0x10f7f8215fbf70db 0xbfffc0007fff8ffd 0xd7fff8000ffff1ff

def z597 : W := mkw 0x0000410880c18694 0x00000821101830d2 0x4227cf1fa1c38e03 0xc844f9e3f43871c0

def z598 : W := mkw 0x289f00fe143e927f 0x8513e01fc287d24f 0x401f00fe003f8039 0x0803e01fc007f007

def z599 : W := mkw 0x1f613f227f6c7de9 0x83ec27e44fed8fbd 0xbfe03f007ffc7ffe 0xf7fc07e00fff8fff

def z600 : W := mkw 0x8735c10af9f386dd 0x10e6b8215f3e70db 0x5a27cf1fb1e38fff 0xcb44f9e3f63c71ff

def z601 : W := mkw 0x37603f286b56ffb6 0x06ec07e50d6adff6 0xbfe03f007ffffffe 0xf7fc07e00fffffff

def z602 : W := mkw 0x261428986012ca16 0x04c285130c025942 0x4a04081820238e3f 0x49408103040471c7

def z603 : W := mkw 0x46543ed500000000 0x08ca87daa0000000 0x461c3fff80000003 0x68c387fff0000000

def z604 : W := mkw 0xc734ea9169930000 0x18e69d522d326000 0x0224cb19a1c38000 0x0044996334387000

def z605 : W := mkw 0x2ede3cfc661efb36 0x85dbc79f8cc3df66 0xefdc38f86e3ffe3f 0x7dfb871f0dc7ffc7

def z606 : W := mkw 0x40de94d500000000 0x081bd29aa0000000 0xc5dff4ff80000003 0xf8bbfe9ff0000000

def z607 : W := mkw 0x0001000a1020825d 0x000020014204104b 0x5a070c1e30238fff 0xcb40e183c60471ff

def z608 : W := mkw 0x0000410880c18694 0x00000821101830d2 0x1a24cf19b1c38fc6 0xc34499e3363871f8

def z609 : W := mkw 0x77febffd6b56ffb6 0x0effd7ffad6adff6 0xffffffffffffffff 0xffffffffffffffff

def z610 : W := mkw 0x0000410a80c186dd 0x00000821501830db 0x4a24cf1fa1c38ffa 0x094499e3f43871ff

def z611 : W := mkw 0x08ca1464060c3120 0x8119428c80c18624 0xedd830e04e3c703f 0x7dbb061c09c78e07

def z612 : W := mkw 0x0000000000000000 0x0000000000000000 0x40000f1f80000002 0x080001e3f0000000

def z613 : W := mkw 0x6734aa996012ca16 0x0ce695532c025942 0x0224cb19a0038e00 0x00449963340071c0

def z614 : W := mkw 0x10403f0a8240efdd 0x020807e150481dfb 0x48003f1f80007ffa 0x290007e3f0000fff

def z615 : W := mkw 0x361429b86b56ffb6 0x06c285370d6adff6 0x7e1c38f87fffffff 0x6fc3871f0fffffff

def z616 : W := mkw 0x07ea3e4400000000 0x00fd47c880000000 0xc7fb3fe600000003 0xf8ff67fcc0000000

def z617 : W := mkw 0x2e9f28fe743eda7f 0x85d3e51fce87db4f 0x6e1f38fe603ffe3f 0x6dc3e71fcc07ffc7

def z618 : W := mkw 0x261428986012ca16 0x04c285130c025942 0x2e0438186003fe06 0x65c087030c007fc0

def z619 : W := mkw 0x0800002202043169 0x810000044040862d 0x08000000000071f8 0x0100000000000e3f

def z620 : W := mkw 0x0000000060004800 0x000000000c000900 0x2800000060007e04 0x050000000c000fc0

def z621 : W := mkw 0x37743eb06b167922 0x06ee87d60d62cf24 0xa5d830e04e1c7000 0x34bb061c09c38e00

def z622 : W := mkw 0x0614289000000000 0x00c2851200000000 0x0204081800000000 0x0040810300000000

def z623 : W := mkw 0x0001400010a10000 0x0000280002142000 0x0007c00000238001 0x0000f80000047000

def z624 : W := mkw 0x17216b0af9e1cedd 0x02e42d615f3c39db 0x5a27cf1fb1e38fff 0xcb44f9e3f63c71ff

def z625 : W := mkw 0x28cb3cfe162cfb7f 0x8519679fc2c59f6f 0xfddb3cfe5e3c7fff 0xffbb679fcbc78fff

def z626 : W := mkw 0x17603f006b406d80 0x02ec07e00d680db0 0xa7e03b006fc07e00 0x34fc07600df80fc0

def z627 : W := mkw 0x0001000210200049 0x0000200042040009 0x18000000102001fc 0x030000000204003f

def z628 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z629 : W := mkw 0x87bfc102fdfb04c9 0x10f7f8205fbf6099 0xb7ffc707ffff81c5 0xd6fff8e0fffff038

def z630 : W := mkw 0x261428b86016da36 0x04c285170c02db46 0x2a040818603ffe3c 0x054081030c07ffc7

def z631 : W := mkw 0x8734c108e9d38694 0x10e698211d3a70d2 0x0224cb19a1c38e00 0x00449963343871c0

def z632 : W := mkw 0x47febed500000000 0x08ffd7daa0000000 0x87fff0e000000001 0xf0fffe1c00000000

def z633 : W := mkw 0x0000000000000000 0x0000000000000000 0x0a00080020000e06 0x41400100040001c0

def z634 : W := mkw 0x17603e006b006900 0x02ec07c00d600d20 0xb7e030007fc07004 0xf6fc06000ff80e00

def z635 : W := mkw 0x0720000069000000 0x00e400000d200000 0xa5c000004e000000 0x14b8000009c00000

def z636 : W := mkw 0x200000286016da36 0x040000050c02db46 0x6a040818603ffe3f 0x4d4081030c07ffc7

def z637 : W := mkw 0x0001410290e104c9 0x00002820521c2099 0x1227c707b1e381c5 0xc244f8e0f63c7038

def z638 : W := mkw 0x2edf3cf6763e796b 0x85dbe79ecec7cf2d 0xfddb34e65e3c71ff 0xffbb669ccbc78e3f

def z639 : W := mkw 0x57ffffdffbe1efdd 0x0afffffbff7c3dfb 0xffffffffffe3ffff 0xfffffffffffc7fff

def z640 : W := mkw 0x40002a9100000000 0x0800055220000000 0x00000b1980000000 0x0000016330000000

def z641 : W := mkw 0x201400b86016da36 0x040280170c02db46 0x681c00f8603ffe3d 0x0d03801f0c07ffc7

def z642 : W := mkw 0x0001400010a10000 0x0000280002142000 0x1023c00011c00000 0x8204780002380000

def z643 : W := mkw 0x8fff94667f3e3169 0x91fff28ccfe7c62d 0xfddb34e65e3c71ff 0xffbb669ccbc78e3f

def z644 : W := mkw 0x4fffbef7142c1069 0x89fff7dee285820d 0xc7ffffff803c003b 0xf8fffffff0078007

def z645 : W := mkw 0x07be800069000000 0x00f7d0000d200000 0xb7ffc0007fc00005 0xd6fff8000ff80000

def z646 : W := mkw 0x0001400a90a1825d 0x000028015214304b 0x4a07c81fa0238e3f 0x4940f903f40471c7

def z647 : W := mkw 0x0000000a8000825d 0x000000015000104b 0x4000001f80000038 0x08000003f0000007

def z648 : W := mkw 0x1feb3e667f2c7969 0x83fd67cccfe58f2d 0xfddb34e65e3c71ff 0xffbb669ccbc78e3f

def z649 : W := mkw 0x0000000800008214 0x0000000100001042 0x4a27cf1fa0238e3f 0xc944f9e3f40471c7

def z650 : W := mkw 0x10002b0000404c80 0x0200056000080990 0x00000b0000000e00 0x00000160000001c0

def z651 : W := mkw 0x0614002060161020 0x00c280040c02c204 0x6e1c30e0603ff03f 0x6dc3861c0c07fe07

def z652 : W := mkw 0x41ea964500000000 0x083d52c8a0000000 0x81c0000000000000 0x1038000000000000

def z653 : W := mkw 0x08cb556696ed35e9 0x81196aacd2dda6bd 0xfdfbf7e7dffc71ff 0xffbf7efcfbff8e3f

def z654 : W := mkw 0x008b0020142c1020 0x0011600402858204 0xfddb30e05e3c703f 0xffbb661c0bc78e07

def z655 : W := mkw 0x87bfc108fdfb8694 0x10f7f8211fbf70d2 0xb7ffcb19ffff8e05 0xd6fff9633ffff1c0

def z656 : W := mkw 0x0614000060120000 0x00c280000c024000 0x24180000401c0000 0x0483000008038000

def z657 : W := mkw 0x008b000214280049 0x0011600042850009 0xfddb04065e3c01ff 0xdfbb6080cbc7803f

def z658 : W := mkw 0x869fc00074bb0000 0x10d3f8000e976000 0x261fc000603f8005 0x44c3f8000c07f000

def z659 : W := mkw 0x088b0022162c3169 0x8111600442c5862d 0xbddb00005e3c71fd 0xd7bb60000bc78e3f

def z660 : W := mkw 0x088b0066142c1069 0x8111600cc285820d 0xf5db00e65e3c003d 0xdebb601ccbc78007

def z661 : W := mkw 0x0000000000000000 0x0000000000000000 0x18000400100001c6 0xc300008002000038

def z662 : W := mkw 0x0001412a90e596fd 0x00002825521cb2df 0x7e3ffffff1ffffff 0xefc7fffffe3fffff

def z663 : W := mkw 0x1feb3f467f686dc9 0x83fd67e8cfed0db9 0xbfe33f067fc07fc6 0xf7fc67e0cff80ff8

def z664 : W := mkw 0x8000400069930000 0x100008000d326000 0x0000000021c38000 0x0000000004387000

def z665 : W := mkw 0x0000000000000000 0x0000000000000000 0x480000000020003f 0x4900000000040007

def z666 : W := mkw 0x0000000200000049 0x0000000040000009 0x48000406000001fa 0x09000080c000003f

def z667 : W := mkw 0x4fffbef7162c3169 0x89fff7dee2c5862d 0xfddb34e65e3c71ff 0xffbb669ccbc78e3f

def z668 : W := mkw 0x0000010a804086dd 0x00000021500810db 0x4a27cf1f80000ffb 0xc944f9e3f00001ff

def z669 : W := mkw 0x47febed500000000 0x08ffd7daa0000000 0xc5db34e600000003 0xf8bb669cc0000000

def z670 : W := mkw 0x0040140002002100 0x0008028000400420 0x08003400000071c2 0x2100068000000e38

def z671 : W := mkw 0x0614000000000000 0x00c2800000000000 0x061c000000000001 0x40c3800000000000

def z672 : W := mkw 0x0000002000041020 0x0000000400008204 0x401800e0003c0039 0x0803001c00078007

def z673 : W := mkw 0x8fffd4467fbb2149 0x91fffa88cff76429 0xb7ffc4067fff81c5 0xd6fff880cffff038

def z674 : W := mkw 0x0001410a90e186dd 0x00002821521c30db 0x5803040631e38fff 0xcb006080c63c71ff

def z675 : W := mkw 0x0001410a90e186dd 0x00002821521c30db 0x1823c707b1e38ffc 0x830478e0f63c71ff

def z676 : W := mkw 0x9774ff006bd36d80 0x12ee9fe00d7a6db0 0xbfe4ff007fc3ffc6 0xf7fc9fe00ff87ff8

def z677 : W := mkw 0xa7bfe9bafdffdeff 0x14f7fd375fbffbdf 0xffffffffffffffff 0xffffffffffffffff

def z678 : W := mkw 0x0840144602002149 0x81080288c0400429 0x00000406000001c0 0x00000080c0000038

def z679 : W := mkw 0x8001400014bb0000 0x1000280002976000 0x00000000003f8000 0x000000000007f000

def z680 : W := mkw 0x17202a0069004800 0x02e405400d200900 0x0000000000000000 0x0000000000000000

def z681 : W := mkw 0x0000000000000000 0x0000000000000000 0x441830e000000003 0x6883061c00000000

def z682 : W := mkw 0x201540ba90b7927f 0x0402a8175216f24f 0x401fc0ff803f8039 0x0803f81ff007f007

def z683 : W := mkw 0x0000000000000000 0x0000000000000000 0x0224cb1980000000 0x0044996330000000

def z684 : W := mkw 0x0000000000000000 0x0000000000000000 0x4204081800000003 0x4840810300000000

def z685 : W := mkw 0x200000280004da36 0x0400000500009b46 0x0800000000007e38 0x0100000000000fc7

def z686 : W := mkw 0x97ffff0afffbefdd 0x12ffffe15fff7dfb 0xffffff1fffffffff 0xffffffe3ffffffff

def z687 : W := mkw 0x17617f02fbe16dc9 0x02ec2fe05f7c2db9 0xbfe3ff07ffc07fc6 0xf7fc7fe0fff80ff8

def z688 : W := mkw 0xc7fffed57dbb0000 0x18ffffdaafb76000 0xb7fff0e07fff8005 0xf6fffe1c0ffff000

def z689 : W := mkw 0x4ffebef5060c3120 0x89ffd7dea0c18624 0xe7ffffffce1c7003 0xfcfffffff9c38e00

def z690 : W := mkw 0x00cb554e90e186dd 0x00196aa9d21c30db 0xdfffffffb1e38fff 0xfbfffffff63c71ff

def z691 : W := mkw 0xa7bfc0b87dbf9236 0x14f7f8170fb7f246 0xf7ffc0f87fff803d 0xdefff81f0ffff007

def z692 : W := mkw 0x08cb1466142c1069 0x8119628cc285820d 0xc5db34e6003c003b 0xf8bb669cc0078007

def z693 : W := mkw 0x0001410a90e186dd 0x00002821521c30db 0x1227cf1fb1c38fc0 0x8244f9e3f63871f8

def z694 : W := mkw 0x0001410890e18694 0x00002821121c30d2 0x1227cb19b1e38e05 0xc244f963363c71c0

def z695 : W := mkw 0x0001410a90e186dd 0x00002821521c30db 0x4227cb1fa1e38e39 0x0844f963f43c71c7

def z696 : W := mkw 0x1fea3e646f0c7920 0x83fd47cc8de18f24 0xa5d830e04e1c7000 0x34bb061c09c38e00

def z697 : W := mkw 0x200000b800049236 0x0400001700009246 0x400000f800000038 0x0800001f00000007

def z698 : W := mkw 0x97bfc1007ffb6d80 0x12f7f8200fff6db0 0xbfffc0007fffffc5 0xd7fff8000ffffff8

def z699 : W := mkw 0x07603f0000400480 0x00ec07e000080090 0x9fe03f0031c00fc6 0xf3fc07e0063801f8

def z700 : W := mkw 0xcffffef77fbf3169 0x99ffffdeeff7e62d 0xfffffffffffff1ff 0xfffffffffffffe3f

def z701 : W := mkw 0x0841556e92e5b7fd 0x81082aadd25cb6ff 0x5a27ffffb1e3ffff 0xeb44fffff63c7fff

def z702 : W := mkw 0x2000002060165822 0x040000040c02cb04 0x20000000401c7000 0x0400000008038e00

def z703 : W := mkw 0x87bfc0207dbf1020 0x10f7f8040fb7e204 0xfffff0e07ffff03f 0xfffffe1c0ffffe07

def z704 : W := mkw 0x0600290060404c80 0x00c005200c080990 0x3e203f0071c07fc6 0xe7c407e00e380ff8

def z705 : W := mkw 0x4ffebef5060c3120 0x89ffd7dea0c18624 0xa5d830e04e1c7000 0x34bb061c09c38e00

def z706 : W := mkw 0x07be800060120000 0x00f7d0000c024000 0xa7ffc000603f8005 0xd4fff8000c07f000

def z707 : W := mkw 0x19eb57469fe925c9 0x833d6ae8d3fd24b9 0x91e3c7079fc001c0 0x923c78e0f3f80038

def z708 : W := mkw 0x07743e9000000000 0x00ee87d200000000 0xc7ffffff80000003 0xf8fffffff0000000

def z709 : W := mkw 0x41fe96d500000000 0x083fd2daa0000000 0xc3ffcfff80000003 0xd87ff9fff0000000

def z710 : W := mkw 0x0001410a90e186dd 0x00002821521c30db 0x7e3fcf1ff1ff8fff 0xcfc7f9e3fe3ff1ff

def z711 : W := mkw 0x41fe96d500000000 0x083fd2daa0000000 0xc5fff7ff80000003 0xf8bffefff0000000

def z712 : W := mkw 0x40debed500000000 0x081bd7daa0000000 0xc5dfffff80000003 0xf8bbfffff0000000

def z713 : W := mkw 0x61ea966d6016da36 0x0c3d52cdac02db46 0xa9e3c707e03ffe3c 0x953c78e0fc07ffc7

def z714 : W := mkw 0x81bfc0007dbb0000 0x1037f8000fb76000 0xb1ffc0007fff8005 0x963ff8000ffff000

def z715 : W := mkw 0x509e81d56b406d80 0x0a13d03aad680db0 0x781fc0ffffc07fc5 0x0f03f81ffff80ff8

def z716 : W := mkw 0x90dfff0016fb6d80 0x121bffe002df6db0 0x081fff00003fffc3 0x2103ffe00007fff8

def z717 : W := mkw 0xa1abe8b81dadda36 0x14357d1703b5bb46 0xd9e3f8f81fc07e3a 0xbb3c7f1f03f80fc7

def z718 : W := mkw 0x2edf3cde763aeb5f 0x85dbe79bcec75d6b 0x93c70c1e3e038fc0 0x9278e183c7c071f8

def z719 : W := mkw 0x57febed50b002100 0x0affd7daa1600420 0xc7ffffff8e000003 0xf8fffffff1c00000

def z720 : W := mkw 0x1fab2b667d6c5ce9 0x83f5656ccfad8b9d 0x423b0be621fc0e39 0x0847617cc43f81c7

def z721 : W := mkw 0x17617e0afba1eb5d 0x02ec2fc15f743d6b 0xe5c7f01fce23f039 0x3cb8fe03f9c47e07

def z722 : W := mkw 0x069f400074bb0000 0x00d3e8000e976000 0xb7ffc0007fff8005 0xd6fff8000ffff000

def z723 : W := mkw 0xc7bfc0d57dbb0000 0x18f7f81aafb76000 0xf7ffcfffffff8007 0xdefff9fffffff000

def z724 : W := mkw 0x100001006b406d80 0x020000200d680db0 0xbdc000007fc07fc4 0xd7b800000ff80ff8

def z725 : W := mkw 0x172029006b406d80 0x02e405200d680db0 0xbfe038007fc07fc6 0xf7fc07000ff80ff8

def z726 : W := mkw 0xc7febed5041a0000 0x18ffd7daa0834000 0xc7ffffff801c0003 0xf8fffffff0038000

def z727 : W := mkw 0x08cb1466162c3169 0x8119628cc2c5862d 0xfffb3fe65e3c71ff 0xffff67fccbc78e3f

def z728 : W := mkw 0x08cb1466162c3169 0x8119628cc2c5862d 0xffdf34e67e3ff1ff 0xfffbe69ccfc7fe3f

def z729 : W := mkw 0x261569b2f0f75ceb 0x04c2ad365e1eeb9d 0x343bf7e7d1dc71c0 0xa6877efcfa3b8e38

def z730 : W := mkw 0x200028b86016da36 0x040005170c02db46 0x6c1838f8603ffe3f 0x6d83071f0c07ffc7

def z731 : W := mkw 0x47febed500000000 0x08ffd7daa0000000 0xd7ffffffb1c00007 0xfafffffff6380000

def z732 : W := mkw 0x08cb1466162c3169 0x8119628cc2c5862d 0xfffb34e67ffc71ff 0xffff669ccfff8e3f

def z733 : W := mkw 0x81bfc0001dbb0000 0x1037f80003b76000 0xb5ffc0005fff8005 0xd6bff8000bfff000

def z734 : W := mkw 0x08cb1466162c3169 0x8119628cc2c5862d 0xbddb34e65e3c71fc 0xb7bb669ccbc78e3f

def z735 : W := mkw 0x0001410a90e186dd 0x00002821521c30db 0x5227cf1fb1e38ff9 0x8a44f9e3f63c71ff

def z736 : W := mkw 0x47beaad500000000 0x08f7d55aa0000000 0x463ffbff80000003 0x68c7ff7ff0000000

def z737 : W := mkw 0x87bfc0907dbb0000 0x10f7f8120fb76000 0xf7ffc0f87fff8005 0xdefff81f0ffff000

def z738 : W := mkw 0x57603fd56b406d80 0x0aec07faad680db0 0xbfe03fe07fc07fc6 0xf7fc07fc0ff80ff8

def z739 : W := mkw 0x317417b80b56b7b6 0x062e82f7016ad6f6 0xd1fc07f81fff81f9 0x9a3f80ff03fff03f

def z740 : W := mkw 0x47ffffdf90e186dd 0x08fffffbf21c30db 0x9dd830e031e38ffc 0x33bb061c063c71ff

def z741 : W := mkw 0xc7febed56d1a0000 0x18ffd7daada34000 0xe7ffffffee3f8007 0xfcfffffffdc7f000

def z742 : W := mkw 0x87bfe8907dbb0000 0x10f7fd120fb76000 0xb7fff0e07fff8005 0xf6fffe1c0ffff000

def z743 : W := mkw 0x17603f006b406d80 0x02ec07e00d680db0 0xbbe00f007fc07fc4 0x977c01e00ff80ff8

def z744 : W := mkw 0x81bfc0001dbb0000 0x1037f80003b76000 0x93ffc0003fff8005 0xd27ff80007fff000

def z745 : W := mkw 0x47fe96d500000000 0x08ffd2daa0000000 0xc7ffc7ff80000001 0xd8fff8fff0000000

def z746 : W := mkw 0x40de96d500000000 0x081bd2daa0000000 0x401fc7ff80000001 0x0803f8fff0000000

def z747 : W := mkw 0x87bfc0007dbb0000 0x10f7f8000fb76000 0xb7ffc0007fdf8000 0x96fff8000ffbf000

def z748 : W := mkw 0x200000286016da36 0x040000050c02db46 0x6e1c38f8603ffe3f 0x6dc3871f0c07ffc7

def z749 : W := mkw 0x0000000000000000 0x0000000000000000 0x463fffff80000003 0xe8c7fffff0000000

def z750 : W := mkw 0x87bfc0007dbb0000 0x10f7f8000fb76000 0xf7ffc01fffff8005 0xdefff803fffff000

def z751 : W := mkw 0x87bfe8007dbb4800 0x10f7fd000fb76900 0xb7ffc8007fff8e05 0xd6fff9000ffff1c0

def z752 : W := mkw 0x57603fd56b406d80 0x0aec07faad680db0 0xffe7ffffffc07fc7 0xfffcfffffff80ff8

def z753 : W := mkw 0x176015006b406d80 0x02ec02a00d680db0 0xbfe034007fc07fc6 0xf7fc06800ff80ff8

def z754 : W := mkw 0x87bfc0007dbb0000 0x10f7f8000fb76000 0xb7fcc0007fff8004 0x16ff98000ffff000

def z755 : W := mkw 0x87bfc0007dbb0000 0x10f7f8000fb76000 0xb7ffc707ffff8005 0xd6fff8e0fffff000

def z756 : W := mkw 0x261428b86016da36 0x04c285170c02db46 0x6e3ff8f8603ffe3f 0xedc7ff1f0c07ffc7

def z757 : W := mkw 0x6614a8b96016da36 0x0cc295172c02db46 0x6e1cf8f9e03ffe3f 0x6dc39f1f3c07ffc7

def z758 : W := mkw 0x47febed504080000 0x08ffd7daa0810000 0xe7ffffffce1c0003 0xfcfffffff9c38000

def z759 : W := mkw 0x87bfe8007dbb4800 0x10f7fd000fb76900 0xb7fff0007ffff005 0xf6fffe000ffffe00

def z760 : W := mkw 0x47febed560120000 0x08ffd7daac024000 0xc7ffffffa0038003 0xf8fffffff4007000

def z761 : W := mkw 0x261400286016da36 0x04c280050c02db46 0x6e1c30e0603ffe3f 0x6dc3861c0c07ffc7

def z762 : W := mkw 0x87bfc0007dbb0000 0x10f7f8000fb76000 0xb5db00007fff8005 0xd6bb60000ffff000

def z763 : W := mkw 0xa734e998e9d3ce96 0x14e69d331d3a79d2 0x0224cb19a1c38e00 0x00449963343871c0

def z764 : W := mkw 0x1801412affedfffd 0x830028255ffdbfff 0x380000007ffffffc 0x070000000fffffff

def z765 : W := mkw 0x0001410a90e186dd 0x00002821521c30db 0x4a27cf1fa1e38ffb 0x0944f9e3f43c71ff

def z766 : W := mkw 0x47beaad500000000 0x08f7d55aa0000000 0x423fcfff80000003 0xc847f9fff0000000

def z767 : W := mkw 0x872140007dbb0000 0x10e428000fb76000 0xb7e7c0007fff8005 0xd6fcf8000ffff000

def z768 : W := mkw 0x0001410a94e986dd 0x00002821529d30db 0x7a27cf1fffff8fff 0xcf44f9e3fffff1ff

def z769 : W := mkw 0x47febed569120000 0x08ffd7daad224000 0xf7ffffffffff8007 0xfefffffffffff000

def z770 : W := mkw 0x16543f0062526d80 0x02ca87e00c4a4db0 0x2e1c3f00603fffc7 0x65c387e00c07fff8

def z771 : W := mkw 0x57febed502006900 0x0affd7daa0400d20 0xc7ffffff80007003 0xf8fffffff0000e00

def z772 : W := mkw 0x5774bfd56b406d80 0x0aee97faad680db0 0xffe4ffffffc07fc6 0xfffc9ffffff80ff8

def z773 : W := mkw 0x08ca1466060c3169 0x8119428cc0c1862d 0xedd834e64e3c71ff 0x7dbb069cc9c78e3f

def z774 : W := mkw 0x104015006b406d80 0x020802a00d680db0 0xb9c004007fc07fc4 0x973800800ff80ff8

def z775 : W := mkw 0x17743f006b526d80 0x02ee87e00d6a4db0 0xbfe43f007fc3ffc6 0xf7fc87e00ff87ff8

def z776 : W := mkw 0x08411422162c3169 0x8108228442c5862d 0xfdd834e05e3c71ff 0xffbb069c0bc78e3f

def z777 : W := mkw 0x08ca1466060c3169 0x8119428cc0c1862d 0xadd830e04e1c71f8 0x35bb061c09c38e3f

def z778 : W := mkw 0x116017006b406d80 0x022c02e00d680db0 0xb9c000007fc07fc4 0x173800000ff80ff8

def z779 : W := mkw 0x47febed560120000 0x08ffd7daac024000 0xe7ffffffc01c0003 0xfcfffffff8038000

def z780 : W := mkw 0x0840156e8244b7fd 0x810802add04896ff 0x480034e600007ffa 0x2900069cc0000fff

def z781 : W := mkw 0x47febed502002100 0x08ffd7daa0400420 0xd7ffffff9e0001c3 0xfafffffff3c00038

def z782 : W := mkw 0x47febed560004800 0x08ffd7daac000900 0xc7ffffffa0000e03 0xf8fffffff40001c0

def z783 : W := mkw 0x1774bf006b406d80 0x02ee97e00d680db0 0xbfe4ff007fc07fc6 0xf7fc9fe00ff80ff8

def z784 : W := mkw 0x47febed500000000 0x08ffd7daa0000000 0xcfffffffa0000e07 0xf9fffffff40001c0

def z785 : W := mkw 0x0040150002402580 0x000802a0004804b0 0xbdc034007fc07fc6 0xf7b806800ff80ff8

def z786 : W := mkw 0x10403f0002406d80 0x020807e000480db0 0xbfe03f007fc07fc6 0xf7fc07e00ff80ff8

def z787 : W := mkw 0x87bfc0007dbb0000 0x10f7f8000fb76000 0xffffc0007fff803f 0xdffff8000ffff007

def z788 : W := mkw 0x261428b86016da36 0x04c285170c02db46 0x6e1f3cfe603ffe3f 0xedc3e79fcc07ffc7

def z789 : W := mkw 0x48403fff8244b7fd 0x890807fff04896ff 0x48003fff80007ffa 0x290007fff0000fff

def z790 : W := mkw 0x77febef56b167922 0x0effd7dead62cf24 0xa5d830e04e1c7000 0x34bb061c09c38e00

def z791 : W := mkw 0x40403ed500000000 0x080807daa0000000 0x4023ffff80000002 0xa8047ffff0000000

def z792 : W := mkw 0x17743f906b406d80 0x02ee87f20d680db0 0xbfe43f187fc07fc6 0xf7fc87e30ff80ff8

def z793 : W := mkw 0x47febed500000000 0x08ffd7daa0000000 0x87ffffff80000000 0xb0fffffff0000000

def z794 : W := mkw 0x87bfc0007dbb0000 0x10f7f8000fb76000 0xf7fff0e07fff8007 0xfefffe1c0ffff000

def z795 : W := mkw 0x66142ab96016da36 0x0cc285572c02db46 0x6e1c3bf9e03ffe3f 0x6dc3877f3c07ffc7

def z796 : W := mkw 0x17743f906b406d80 0x02ee87f20d680db0 0xffffffffffc07fc7 0xfffffffffff80ff8

def z797 : W := mkw 0x8f74d4666b973169 0x91ee9a8ccd72e62d 0x4a24f4e621c3f1fa 0x29449e9cc4387e3f

def z798 : W := mkw 0x46debed500000000 0x08dbd7daa0000000 0x461fffff80000003 0x68c3fffff0000000

def z799 : W := mkw 0x409e80d500000000 0x0813d01aa0000000 0x403fc7ff80000001 0x8807f8fff0000000

def z800 : W := mkw 0x08ca556c86cdb7b4 0x81194aad90d9b6f6 0xa7fcfbf9efdffe00 0x34ff9f7f3dfbffc0

def z801 : W := mkw 0x17603f006b406d80 0x02ec07e00d680db0 0xbfe030007fc07fc4 0xf7fc06000ff80ff8

def z802 : W := mkw 0x07bf00007d3a0000 0x00f7e0000fa74000 0xb7ff00007fff8005 0xd6ffe0000ffff000

def z803 : W := mkw 0x07be800069120000 0x00f7d0000d224000 0xb7ffc0007fff8005 0xd6fff8000ffff000

def z804 : W := mkw 0x0840146602043169 0x8108028cc040862d 0xfdd834e65e3c71ff 0xffbb069ccbc78e3f

def z805 : W := mkw 0xc7febed569120000 0x18ffd7daad224000 0xc7ffffff80000003 0xf8fffffff0000000

def z806 : W := mkw 0x48cb1667162c3169 0x891962cce2c5862d 0xfddb37e7de3c71ff 0xffbb66fcfbc78e3f

def z807 : W := mkw 0x87bfc0007dbb0000 0x10f7f8000fb76000 0xf7ffc4067fff8007 0xdefff880cffff000

def z808 : W := mkw 0x08cb1466162c3169 0x8119628cc2c5862d 0xfddff4ffde3c71ff 0xffbbfe9ffbc78e3f

def z809 : W := mkw 0x40debed500000000 0x081bd7daa0000000 0x423fffff80000003 0xe847fffff0000000

def z810 : W := mkw 0x17603f006b406d80 0x02ec07e00d680db0 0xffe43f187fc07fc7 0xfffc87e30ff80ff8

def z811 : W := mkw 0x87be810aed5a86dd 0x10f7d0215dab50db 0xedd80f1fce1c0ffa 0x1dbb01e3f9c381ff

def z812 : W := mkw 0x47febed500000000 0x08ffd7daa0000000 0xc5fbffff80000002 0xb8bf7ffff0000000

def z813 : W := mkw 0x11603f000b406d80 0x022c07e001680db0 0xbde03f005fc07fc6 0xf7bc07e00bf80ff8

def z814 : W := mkw 0xb734eb9869d3ce96 0x16e69d730d3a79d2 0x0224cb1821c38e00 0x00449963043871c0

def z815 : W := mkw 0x87bfc0027dbb0049 0x10f7f8004fb76009 0xf7ffc0067fff803d 0xdefff800cffff007

def z816 : W := mkw 0x40ca3ed500000000 0x081947daa0000000 0xc7ffffff80000003 0xf8fffffff0000000

def z817 : W := mkw 0x201428b80016da36 0x040285170002db46 0x4a1c38f8203ffe3f 0x6943871f0407ffc7

def z818 : W := mkw 0x37346b98e9d3ce96 0x06e68d731d3a79d2 0x0224cb19a1c38e00 0x00449963343871c0

def z819 : W := mkw 0x4f35aab3162c3169 0x89e6b55662c5862d 0x3a24cb19de3c71fc 0x074499633bc78e3f

def z820 : W := mkw 0x81abc0007dbb0000 0x103578000fb76000 0xb3e7c0007fff8005 0xd67cf8000ffff000

def z821 : W := mkw 0x17603f006b406d80 0x02ec07e00d680db0 0x9be03f003fc07fc2 0xb37c07e007f80ff8

def z822 : W := mkw 0x87bfc0027dbb0049 0x10f7f8004fb76009 0xffffcf1fffff81ff 0xdffff9e3fffff03f

def z823 : W := mkw 0x200000286016da36 0x040000050c02db46 0x2c1830e0603ffe3c 0x2583061c0c07ffc7

def z824 : W := mkw 0x17743f006b526d80 0x02ee87e00d6a4db0 0xbff83f007fdc7fc6 0xf7ff07e00ffb8ff8

def z825 : W := mkw 0x088b406e94ad927d 0x8111680dd295b24f 0x401b00e6003f8039 0x0803601cc007f007

def z826 : W := mkw 0x08cb546616ad3169 0x81196a8cc2d5a62d 0xfddb34e67ffff1ff 0xffbb669ccffffe3f

def z827 : W := mkw 0x47febed569004800 0x08ffd7daad200900 0xffffffffffc07e07 0xfffffffffff80fc0

def z828 : W := mkw 0x08cb1466162c3169 0x8119628cc2c5862d 0xfddb30e65e3c71fd 0x3fbb661ccbc78e3f

def z829 : W := mkw 0x87bfc0007dbb0000 0x10f7f8000fb76000 0xb5fbc0007fff8004 0x96bf78000ffff000

def z830 : W := mkw 0x81abc0007dbb0000 0x103578000fb76000 0xb1c000007fff8004 0x163800000ffff000

def z831 : W := mkw 0x060028286004da34 0x00c005050c009b46 0x6e1c38f8603ffe3f 0x6dc3871f0c07ffc7

def z832 : W := mkw 0x70403ffd0244ffb6 0x0e0807ffa0489ff6 0x48003fff80007ffa 0x290007fff0000fff

def z833 : W := mkw 0x87bfc0007dbb0000 0x10f7f8000fb76000 0xb7ffcb19ffff8005 0xd6fff9633ffff000

def z834 : W := mkw 0x07fe944400000000 0x00ffd28880000000 0xc7ffffff80000003 0xf8fffffff0000000

def z835 : W := mkw 0x17603f006b406d80 0x02ec07e00d680db0 0xbfe43f007fe3ffc7 0xf7fc87e00ffc7ff8

def z836 : W := mkw 0x41eabed500000000 0x083d57daa0000000 0xc5fbffff80000003 0xf8bf7ffff0000000

def z837 : W := mkw 0x201400b800169236 0x040280170002d246 0x6e1c38f8603ffe3f 0x6dc3871f0c07ffc7

def z838 : W := mkw 0x116017000b402580 0x022c02e0016804b0 0xbfe03f007fc07fc6 0xf7fc07e00ff80ff8

def z839 : W := mkw 0x0000289000000000 0x0000051200000000 0x4227ffff80000003 0xe844fffff0000000

def z840 : W := mkw 0x116017000b406d80 0x022c02e001680db0 0x99e007001fc07fc0 0x933c00e003f80ff8

def z841 : W := mkw 0x46543ed500000000 0x08ca87daa0000000 0x463fffff80000003 0xe8c7fffff0000000

def z842 : W := mkw 0x200028b80004da36 0x0400051700009b46 0x6e1c38f8603ffe3f 0x6dc3871f0c07ffc7

def z843 : W := mkw 0x08cb546696ad3169 0x81196a8cd2d5a62d 0xfddbf4e7de3c71ff 0xffbb7e9cfbc78e3f

def z844 : W := mkw 0x87bfe8907dbb0000 0x10f7fd120fb76000 0xb7ffc8187fff8005 0xd6fff9030ffff000

def z845 : W := mkw 0x4ffebed506082100 0x89ffd7daa0c10420 0xc7ffffff8e000003 0xf8fffffff1c00000

def z846 : W := mkw 0x0001410a90e186dd 0x00002821521c30db 0x7e27ff1ff1e3ffff 0xefc4ffe3fe3c7fff

def z847 : W := mkw 0x261428b86016da36 0x04c285170c02db46 0x6c1830e0603ffe3f 0x6d83061c0c07ffc7

def z848 : W := mkw 0x261428b86016da36 0x04c285170c02db46 0x6c1838f8603ffe3e 0x2d83071f0c07ffc7

def z849 : W := mkw 0x116017006b406d80 0x022c02e00d680db0 0xbde037007fc07fc6 0xf7bc06e00ff80ff8

def z850 : W := mkw 0x47eabed500000000 0x08fd57daa0000000 0xc7e3ffff80000002 0xf8fc7ffff0000000

def z851 : W := mkw 0x40cabed500000000 0x081957daa0000000 0x4003ffff80000002 0x28007ffff0000000

def z852 : W := mkw 0x0014009000000000 0x0002801200000000 0x423fcfff80000003 0xc847f9fff0000000

def z853 : W := mkw 0x47febed560004800 0x08ffd7daac000900 0xe7ffffffc0007003 0xfcfffffff8000e00

def z854 : W := mkw 0x0720290069404c80 0x00e405200d280990 0xbfe03f007fc07fc6 0xf7fc07e00ff80ff8

def z855 : W := mkw 0x17603f006b406d80 0x02ec07e00d680db0 0xbfe3ff07ffc07fc6 0xf7fc7fe0fff80ff8

def z856 : W := mkw 0x41eabed500000000 0x083d57daa0000000 0xc3e7ffff80000003 0xf87cfffff0000000

def z857 : W := mkw 0x47febed500000000 0x08ffd7daa0000000 0xf7ffffffde000007 0xfefffffffbc00000

def z858 : W := mkw 0x6734aab96016da36 0x0ce695572c02db46 0x6e3fffffe03ffe3f 0xedc7fffffc07ffc7

def z859 : W := mkw 0x469ea8d500000000 0x08d3d51aa0000000 0x463fffff80000003 0xe8c7fffff0000000

def z860 : W := mkw 0x47febed500000000 0x08ffd7daa0000000 0xefffffffc0007007 0xfdfffffff8000e00

def z861 : W := mkw 0x17743f906b406d80 0x02ee87f20d680db0 0xbff83fe07fc07fc6 0xf7ff07fc0ff80ff8

def z862 : W := mkw 0x872140007dbb0000 0x10e428000fb76000 0xb5c000007fff8004 0x16b800000ffff000

def z863 : W := mkw 0x260028286016da36 0x04c005050c02db46 0x6e1838e0603ffe3f 0x6dc3071c0c07ffc7

def z864 : W := mkw 0x08cb1466162c3169 0x8119628cc2c5862d 0xfdd834e65e3c71fe 0x3fbb069ccbc78e3f

def z865 : W := mkw 0x08ca1466060c3169 0x8119428cc0c1862d 0xfdd834e65e1c71fe 0xffbb069ccbc38e3f

def z866 : W := mkw 0x0041142212243169 0x000822844244862d 0xfddb34e65e3c71ff 0xffbb669ccbc78e3f

def z867 : W := mkw 0x0000002800049234 0x0000000500009246 0x6c1830e0603ffe3f 0x6d83061c0c07ffc7

def z868 : W := mkw 0x261428b80016da36 0x04c285170002db46 0x4e1c38f8003ffe3b 0x69c3871f0007ffc7

def z869 : W := mkw 0x261428b86016da36 0x04c285170c02db46 0x7e1c3cf8703fffff 0xefc3879f0e07ffff

def z870 : W := mkw 0x49ebd74796e925c9 0x893d7ae8f2dd24b9 0x91e3c7079fc001c0 0x923c78e0f3f80038

def z871 : W := mkw 0x37342ab86916da36 0x06e685570d22db46 0x6e1c38f8603ffe3f 0x6dc3871f0c07ffc7

def z872 : W := mkw 0x17603f006b406d80 0x02ec07e00d680db0 0xbde037007fc07fc4 0xb7bc06e00ff80ff8

def z873 : W := mkw 0x088b0022162c3169 0x8111600442c5862d 0xfddb30e05e3c71ff 0xffbb661c0bc78e3f

def z874 : W := mkw 0x07ea3e4400000000 0x00fd47c880000000 0xc7ffffff80000003 0xf8fffffff0000000

def z875 : W := mkw 0x57743fd56b406d80 0x0aee87faad680db0 0xfffc3fffffc07fc7 0xffff87fffff80ff8

def z876 : W := mkw 0x809fc00014bb0000 0x1013f80002976000 0xb7ffc0007fff8005 0xd6fff8000ffff000

def z877 : W := mkw 0xc7febed56d1a0000 0x18ffd7daada34000 0xf7ffffffffdc0007 0xfefffffffffb8000

def z878 : W := mkw 0x261428b86016da36 0x04c285170c02db46 0x6e3c3ff8603ffe3f 0xedc787ff0c07ffc7

def z879 : W := mkw 0x47603ed500000000 0x08ec07daa0000000 0xc7e7ffff80000003 0xf8fcfffff0000000

def z880 : W := mkw 0x87bfe8907dbb4800 0x10f7fd120fb76900 0xfffff8f87ffffe07 0xffffff1f0fffffc0

def z881 : W := mkw 0x489fc0ff94ad927d 0x8913f81ff295b24f 0x401fc0ff803f8039 0x0803f81ff007f007

def z882 : W := mkw 0x40403ed500000000 0x080807daa0000000 0x4007ffff80000003 0x2800fffff0000000

def z883 : W := mkw 0xc7bfc2017dbb0000 0x18f7f8402fb76000 0xb7ffc301ffff8005 0xd6fff8603ffff000

def z884 : W := mkw 0xc7bfc0917dbb0000 0x18f7f8122fb76000 0xb7ffc019ffff8005 0xd6fff8033ffff000

def z885 : W := mkw 0x0001410a90e186dd 0x00002821521c30db 0x1a27cf1fb1e38ffc 0x8344f9e3f63c71ff

def z886 : W := mkw 0x57febed569004800 0x0affd7daad200900 0xc7ffffff80000003 0xf8fffffff0000000

def z887 : W := mkw 0x87bfc0007dbb0000 0x10f7f8000fb76000 0xbfffc4007fff81c7 0xd7fff8800ffff038

def z888 : W := mkw 0x47febed500000000 0x08ffd7daa0000000 0xc7ffffffa0238007 0xf8fffffff4047000

def z889 : W := mkw 0xc7febed50d080000 0x18ffd7daa1a10000 0xc7ffffff8e000003 0xf8fffffff1c00000

def z890 : W := mkw 0x17603f006b406d80 0x02ec07e00d680db0 0xbff83f007ffc7fc7 0xf7ff07e00fff8ff8

def z891 : W := mkw 0xc0417ed57dbb0000 0x18082fdaafb76000 0x70003fffffff8006 0x2e0007fffffff000

def z892 : W := mkw 0x87bfc0027dbb0049 0x10f7f8004fb76009 0xbfffc0007fff81fd 0xd7fff8000ffff03f

def z893 : W := mkw 0x0735400079b30000 0x00e6a8000f366000 0xb7ffc0007fff8005 0xd6fff8000ffff000

def z894 : W := mkw 0x0001410a90e186dd 0x00002821521c30db 0xffe7cf1fffe38fff 0xdffcf9e3fffc71ff

def z895 : W := mkw 0x3001412afbf7ffff 0x060028255f7effff 0x380000007ffffffc 0x070000000fffffff

def z896 : W := mkw 0x8801412affffb7fd 0x910028255ffff6ff 0x380000007ffffffc 0x070000000fffffff

def z897 : W := mkw 0x201428b80016da36 0x040285170002db46 0x6c1c38f8403ffe3f 0x6d83871f0807ffc7

def z898 : W := mkw 0xa7bfe8907dbb4802 0x14f7fd120fb76900 0xb7ffc0007fff8005 0xd6fff8000ffff000

def z899 : W := mkw 0x08cb1466162c3169 0x8119628cc2c5862d 0xffdb3ce67e3c7fff 0xfffb679ccfc78fff

def z900 : W := mkw 0xc7bfea917dbb0000 0x18f7fd522fb76000 0xf7fffbf9ffff8007 0xfeffff7f3ffff000

def z901 : W := mkw 0x47febed56b002100 0x08ffd7daad600420 0xffffffffffc071c7 0xfffffffffff80e38

def z902 : W := mkw 0x47febed500000000 0x08ffd7daa0000000 0xe7ffffffc03c0007 0xfcfffffff8078000

def z903 : W := mkw 0x18403f6e8244fffd 0x830807edd0489fff 0x48003fff80007ffa 0x290007fff0000fff

def z904 : W := mkw 0x47febed500000000 0x08ffd7daa0000000 0xc5dfffff80000003 0x38bbfffff0000000

def z905 : W := mkw 0x261428b86016da36 0x04c285170c02db46 0x6e3cfbf9e03ffe3f 0x6dc79f7f3c07ffc7

def z906 : W := mkw 0x87bfc0007dbb0000 0x10f7f8000fb76000 0xb7f800007fff8004 0xd6ff00000ffff000

def z907 : W := mkw 0xa09fc0ba94bf927f 0x1413f8175297f24f 0x401fc0ff803f8039 0x0803f81ff007f007

def z908 : W := mkw 0x87ab40007dbb0000 0x10f568000fb76000 0xb7fb00007fff8005 0xd6ff60000ffff000

def z909 : W := mkw 0x104015006b406d80 0x020802a00d680db0 0xbfe03f007fc07fc6 0xf7fc07e00ff80ff8

def z910 : W := mkw 0x08cb546616ad3169 0x81196a8cc2d5a62d 0xfddff4e65e3ff1ff 0xffbbfe9ccbc7fe3f

def z911 : W := mkw 0x07bea89000000000 0x00f7d51200000000 0xc7ffffff80000003 0xf8fffffff0000000

def z912 : W := mkw 0xc7bfea917dbb0000 0x18f7fd522fb76000 0xf7ffcf1fffff8007 0xdefff9e3fffff000

def z913 : W := mkw 0x88cbd46616ad3169 0x91197a8cc2d5a62d 0xfddbf4e65e3c71ff 0xffbb7e9ccbc78e3f

def z914 : W := mkw 0x47febed509000000 0x08ffd7daa1200000 0xd7ffffff9fc00003 0xfafffffff3f80000

def z915 : W := mkw 0x87bfc0007dbb0000 0x10f7f8000fb76000 0xa7ffc0006fff8001 0x14fff8000dfff000

def z916 : W := mkw 0x67febed560124802 0x0cffd7daac024900 0xc7ffffff80000003 0xf8fffffff0000000

def z917 : W := mkw 0x57603f456b406d80 0x0aec07e8ad680db0 0xbfe03f07ffc07fc6 0xf7fc07e0fff80ff8

def z918 : W := mkw 0x41febed500000000 0x083fd7daa0000000 0xc1ffffff80000003 0xb83ffffff0000000

def z919 : W := mkw 0x87bfc0027dbb0049 0x10f7f8004fb76009 0xb7ffc4067fff81c5 0xd6fff880cffff038

def z920 : W := mkw 0x272028b86904da36 0x04e405170d209b46 0xffe038f87fc07e3e 0xfffc071f0ff80fc7

def z921 : W := mkw 0x87bfc0447dbb0000 0x10f7f8088fb76000 0xf7ffc0e67fff8005 0xdefff81ccffff000

def z922 : W := mkw 0x47febed500000000 0x08ffd7daa0000000 0xc7fffbff80000001 0x38ffff7ff0000000

def z923 : W := mkw 0x07603f0002402580 0x00ec07e0004804b0 0xbfe03f007fc07fc6 0xf7fc07e00ff80ff8

def z924 : W := mkw 0x47febed500000000 0x08ffd7daa0000000 0xc3e7ffff80000002 0xb87cfffff0000000

def z925 : W := mkw 0xd7febed56f1a6900 0x1affd7daade34d20 0xe7ffffffce1c7003 0xfcfffffff9c38e00

def z926 : W := mkw 0x261428b86016da36 0x04c285170c02db46 0x6e1c3fffe03ffe3f 0x6dc387fffc07ffc7

def z927 : W := mkw 0x800140007dbb0000 0x100028000fb76000 0xb5c000007fff8004 0xd6b800000ffff000

def z928 : W := mkw 0x261428b86016da36 0x04c285170c02db46 0x4a1c38f8203ffe3b 0x2943871f0407ffc7

def z929 : W := mkw 0x873540007dbb0000 0x10e6a8000fb76000 0xb7fc00007fff8005 0xd6ff80000ffff000

def z930 : W := mkw 0x17603f006b406d80 0x02ec07e00d680db0 0xbdc034007fc07fc6 0xf7b806800ff80ff8

def z931 : W := mkw 0x08cb1466162c3169 0x8119628cc2c5862d 0xfffff4e65e3c71ff 0xfffffe9ccbc78e3f

def z932 : W := mkw 0x47febed500000000 0x08ffd7daa0000000 0xdfffffff900001c7 0xfbfffffff2000038

def z933 : W := mkw 0x808b40007dbb0000 0x101168000fb76000 0xb7ffc0007fff8005 0xd6fff8000ffff000

def z934 : W := mkw 0x47febed560124800 0x08ffd7daac024900 0xefffffffe03ffe07 0xfdfffffffc07ffc0

def z935 : W := mkw 0xa734a8b86916da36 0x14e695170d22db46 0x6e1c38f8603ffe3f 0x6dc3871f0c07ffc7

def z936 : W := mkw 0x87bfc002fdbb0049 0x10f7f8005fb76009 0xb7ffc007ffff8005 0xd6fff800fffff000

def z937 : W := mkw 0x87bfea007dbb0000 0x10f7fd400fb76000 0xb7ffcb007fff8005 0xd6fff9600ffff000

def z938 : W := mkw 0x47febed500000000 0x08ffd7daa0000000 0xcfffffff8020003f 0xf9fffffff0040007

def z939 : W := mkw 0x261428b86016da36 0x04c285170c02db46 0x2e1c38f8603ffe3c 0x25c3871f0c07ffc7

def z940 : W := mkw 0x261428b86016da36 0x04c285170c02db46 0x2e1c30e0603ffe3d 0x65c3861c0c07ffc7

def z941 : W := mkw 0x2001412a90f796ff 0x04002825521ef2df 0x1800000031ff8ffc 0x03000000063ff1ff

def z942 : W := mkw 0x08cb546616ad3169 0x81196a8cc2d5a62d 0xfffffffffffff1ff 0xfffffffffffffe3f

def z943 : W := mkw 0x17603f006b406d80 0x02ec07e00d680db0 0xbfe03b007fc07fc4 0x37fc07600ff80ff8

def z944 : W := mkw 0x47febed500000000 0x08ffd7daa0000000 0xc3ffcfff80000001 0x987ff9fff0000000

def z945 : W := mkw 0x47febed500000000 0x08ffd7daa0000000 0xc5fff7ff80000001 0xb8bffefff0000000

def z946 : W := mkw 0x172001006b406d80 0x02e400200d680db0 0xbfe00f007fc07fc6 0xd7fc01e00ff80ff8

def z947 : W := mkw 0xa89fc0fe14bf927f 0x9513f81fc297f24f 0x401fc0fe003f8039 0x0803f81fc007f007

def z948 : W := mkw 0x17603f006b406d80 0x02ec07e00d680db0 0xbfe4ff19ffc07fc6 0xf7fc9fe33ff80ff8

def z949 : W := mkw 0x87bfc0007dbb0000 0x10f7f8000fb76000 0xb5ffc0005fff8001 0x96bff8000bfff000

def z950 : W := mkw 0x87bec0006d9b0000 0x10f7d8000db36000 0xa7ffc0006fdf8001 0xd4fff8000dfbf000

def z951 : W := mkw 0x06403d0062406d80 0x00c807a00c480db0 0xbfe03f007fc07fc6 0xf7fc07e00ff80ff8

def z952 : W := mkw 0x261428b86016da36 0x04c285170c02db46 0x7e3c38f871fffe3f 0xefc7871f0e3fffc7

def z953 : W := mkw 0x08cb1466162c3169 0x8119628cc2c5862d 0xffdf3cfe5e3c71ff 0xfffbe79fcbc78e3f

def z954 : W := mkw 0x87bfc0007dbb0000 0x10f7f8000fb76000 0x93ffc0003fff8001 0x927ff80007fff000

def z955 : W := mkw 0x87bfc0007dbb4800 0x10f7f8000fb76900 0xbfffc0007ffffe05 0xd7fff8000fffffc0

def z956 : W := mkw 0x17603f006b406d80 0x02ec07e00d680db0 0xffe03f007fe07fff 0xfffc07e00ffc0fff

def z957 : W := mkw 0x87bec0006d9b0000 0x10f7d8000db36000 0xa7fcc0006fff8005 0x54ff98000dfff000

def z958 : W := mkw 0x11603f006b406d80 0x022c07e00d680db0 0xb9e03f007fc07fc6 0xb73c07e00ff80ff8

def z959 : W := mkw 0x201428b86016da36 0x040285170c02db46 0x681c38f8603ffe3f 0x2d03871f0c07ffc7

def z960 : W := mkw 0x17603f006b406d80 0x02ec07e00d680db0 0xbde03f005fc07fc2 0xb7bc07e00bf80ff8

def z961 : W := mkw 0x812140007dbb0000 0x102428000fb76000 0xb1e000007fff8004 0x963c00000ffff000

def z962 : W := mkw 0x08cb1466162c3169 0x8119628cc2c5862d 0xbddb30e05e3c71fd 0xf7bb661c0bc78e3f

def z963 : W := mkw 0x4774bed500000000 0x08ee97daa0000000 0x4227ffff80000003 0xe844fffff0000000

def z964 : W := mkw 0x289f40fe94bf927f 0x8513e81fd297f24f 0x401fc0ff803f8039 0x0803f81ff007f007

def z965 : W := mkw 0x07bfc00014a90000 0x00f7f80002952000 0xb7ffc0007fff8005 0xd6fff8000ffff000

def z966 : W := mkw 0x076015006b402580 0x00ec02a00d6804b0 0xbfe03f007fc07fc6 0xf7fc07e00ff80ff8

def z967 : W := mkw 0x8734c00069930000 0x10e698000d326000 0xb7fcc0007fff8005 0xd6ff98000ffff000

def z968 : W := mkw 0x0001410a90e186dd 0x00002821521c30db 0x5a27cf1fb1c38ffa 0x8b44f9e3f63871ff

def z969 : W := mkw 0x17603f006b406d80 0x02ec07e00d680db0 0xbfe7ff007fc07fc7 0xf7fcffe00ff80ff8

def z970 : W := mkw 0x8fbfc0467dbb0049 0x91f7f808cfb76009 0xb7ffc0067fff8005 0xd6fff800cffff000

def z971 : W := mkw 0xc7bfe8d57dbb0000 0x18f7fd1aafb76000 0xf7fff8ffffff8007 0xfeffff1ffffff000

def z972 : W := mkw 0x08cb1466162c3169 0x8119628cc2c5862d 0xfdfbf7e7de3c71ff 0xffbf7efcfbc78e3f

def z973 : W := mkw 0x17603f006b406d80 0x02ec07e00d680db0 0xfff83fe07fc07fc7 0xffff07fc0ff80ff8

def z974 : W := mkw 0x17603f006b526d80 0x02ec07e00d6a4db0 0xbfe03f007fffffc6 0xf7fc07e00ffffff8

def z975 : W := mkw 0x30403fba8244ffff 0x060807f750489fff 0x48003fff80007ffa 0x290007fff0000fff

def z976 : W := mkw 0x87bfe8907dbb0000 0x10f7fd120fb76000 0xf7ffffffffff8007 0xfefffffffffff000

def z977 : W := mkw 0x273428b86016da36 0x04e685170c02db46 0xeffc38f8603ffe3f 0xfdff871f0c07ffc7

def z978 : W := mkw 0x37743f906b526d82 0x06ee87f20d6a4db0 0xbfe03f007fc07fc6 0xf7fc07e00ff80ff8

def z979 : W := mkw 0x81abc0001da90000 0x1035780003b52000 0xb7ffc0007fff8005 0xd6fff8000ffff000

def z980 : W := mkw 0xc7bfea917dbb0000 0x18f7fd522fb76000 0xb7ffc0007fff8005 0xd6fff8000ffff000

def z981 : W := mkw 0x008b0022142c1069 0x001160044285820d 0xfddb34e65e3c71ff 0xffbb669ccbc78e3f

def z982 : W := mkw 0x5760bf016b406d80 0x0aec17e02d680db0 0xbfe0ff01ffc07fc6 0xf7fc1fe03ff80ff8

def z983 : W := mkw 0x57febed56b006900 0x0affd7daad600d20 0xf7ffffffffc07007 0xfefffffffff80e00

def z984 : W := mkw 0x47febed569000000 0x08ffd7daad200000 0xc7ffffffa1c00003 0xf8fffffff4380000

def z985 : W := mkw 0x08cb1466162c3169 0x8119628cc2c5862d 0xf5db34e65e3c71f9 0xbebb669ccbc78e3f

def z986 : W := mkw 0x87bfc0007dbb0000 0x10f7f8000fb76000 0xf7ffc8187fff8007 0xdefff9030ffff000

def z987 : W := mkw 0x869f40007dbb0000 0x10d3e8000fb76000 0xb7df00007fff8005 0xd6fbe0000ffff000

def z988 : W := mkw 0x57603f916b406d80 0x0aec07f22d680db0 0xbfe03f19ffc07fc6 0xf7fc07e33ff80ff8

def z989 : W := mkw 0x41ea964500000000 0x083d52c8a0000000 0xc7ffffff80000003 0xf8fffffff0000000

def z990 : W := mkw 0x87bfc0007dbb0000 0x10f7f8000fb76000 0xb7ffcf007fff8007 0xd6fff9e00ffff000

def z991 : W := mkw 0xa001412afdffdeff 0x140028255fbffbdf 0x380000007ffffffc 0x070000000fffffff

def z992 : W := mkw 0x47febed500004800 0x08ffd7daa0000900 0xcfffffff80007e03 0xf9fffffff0000fc0

def z993 : W := mkw 0x0000010800408694 0x00000021000810d2 0x5a27cf1fb1e38fff 0xcb44f9e3f63c71ff

def z994 : W := mkw 0x47febed500000000 0x08ffd7daa0000000 0x423fffff80000003 0x2847fffff0000000

def z995 : W := mkw 0x81abc0007dbb0000 0x103578000fb76000 0xb5fbc0007fff8005 0xd6bf78000ffff000

def z996 : W := mkw 0x87bfe8007dbb0000 0x10f7fd000fb76000 0xb7fff8007fff8007 0xf6ffff000ffff000

def z997 : W := mkw 0x008a004400000000 0x0011400880000000 0x423fcfff80000003 0xc847f9fff0000000

def z998 : W := mkw 0x16403d006b406d80 0x02c807a00d680db0 0xbfc03c007fc07fc6 0xf7f807800ff80ff8

def z999 : W := mkw 0x17202b006b406d80 0x02e405600d680db0 0xbfe00b007fc07fc4 0xd7fc01600ff80ff8

def z1000 : W := mkw 0x112001006b406d80 0x022400200d680db0 0xb9e000007fc07fc4 0x973c00000ff80ff8

def z1001 : W := mkw 0xc7bfead57dbb0000 0x18f7fd5aafb76000 0xf7ffcbffffff8005 0xdefff97ffffff000

def z1002 : W := mkw 0x08cb1466162c3169 0x8119628cc2c5862d 0xbdd834e05e3c71fe 0xf7bb069c0bc78e3f

def z1003 : W := mkw 0x87bfc0007dbb0000 0x10f7f8000fb76000 0xb5dfc0007fff8005 0x16bbf8000ffff000

def z1004 : W := mkw 0x08cb1466162c3169 0x8119628cc2c5862d 0xfddb3fffde3c71ff 0xffbb67fffbc78e3f

def z1005 : W := mkw 0x0720000069120000 0x00e400000d224000 0xb7e000007fff8004 0xd6fc00000ffff000

def z1006 : W := mkw 0x889fc06e94bf927d 0x9113f80dd297f24f 0x401fc0ff803f8039 0x0803f81ff007f007

def z1007 : W := mkw 0x81abc0001dbb0000 0x1035780003b76000 0x91e3c0001fff8000 0x923c780003fff000

def z1008 : W := mkw 0x6734aab96016da36 0x0ce695572c02db46 0x6e1c38f8603ffe3f 0x6dc3871f0c07ffc7

def z1009 : W := mkw 0x17603f006b406d80 0x02ec07e00d680db0 0xbfc038007fc07fc6 0x77f807000ff80ff8

def z1010 : W := mkw 0x7734ab996952ce96 0x0ee695732d2a59d2 0x0224cb19a1c38e00 0x00449963343871c0

def z1011 : W := mkw 0x2801412af6ffffff 0x850028255edfffff 0x380000007ffffffc 0x070000000fffffff

def z1012 : W := mkw 0x0001410a90e186dd 0x00002821521c30db 0x5e3fffffb1e38fff 0xebc7fffff63c71ff

def z1013 : W := mkw 0x261428b86016da36 0x04c285170c02db46 0x6c1c38f8403ffe3b 0x2d83871f0807ffc7

def z1014 : W := mkw 0x116017006b406d80 0x022c02e00d680db0 0xbbe00f007fc07fc6 0xd77c01e00ff80ff8

def z1015 : W := mkw 0x97bfea007dbb4800 0x12f7fd400fb76900 0xb7ffc0007fff8005 0xd6fff8000ffff000

def z1016 : W := mkw 0x400000d500000000 0x0800001aa0000000 0x4227cfff80000003 0xc844f9fff0000000

def z1017 : W := mkw 0x0614002860169234 0x00c280050c02d246 0x6e1c38f8603ffe3f 0x6dc3871f0c07ffc7

def z1018 : W := mkw 0x08cb546616ad3169 0x81196a8cc2d5a62d 0xfdfbf4e65ffc71ff 0xffbf7e9ccbff8e3f

def z1019 : W := mkw 0x89ebd5469fe925c9 0x913d7aa8d3fd24b9 0x91e3c7079fc001c0 0x923c78e0f3f80038

def z1020 : W := mkw 0x0001412a90e596fd 0x00002825521cb2df 0x3800000071fffffc 0x070000000e3fffff

def z1021 : W := mkw 0x176017006b406d80 0x02ec02e00d680db0 0xbfe007007fc07fc4 0xd7fc00e00ff80ff8

def z1022 : W := mkw 0x47febed560000000 0x08ffd7daac000000 0xe7ffffffe0000007 0xfcfffffffc000000

def z1023 : W := mkw 0x808b40007dbb0000 0x101168000fb76000 0xb1c300007fff8004 0x963860000ffff000

def z1024 : W := mkw 0x808b40007dbb0000 0x101168000fb76000 0xb5d800007fff8004 0x16bb00000ffff000

def z1025 : W := mkw 0x273428b86916da36 0x04e685170d22db46 0x6e3c38f861fffe3f 0x6dc7871f0c3fffc7

def z1026 : W := mkw 0x87abc0007dbb0000 0x10f578000fb76000 0xb7e3c0007fff8004 0xd6fc78000ffff000

def z1027 : W := mkw 0x57febed56b006900 0x0affd7daad600d20 0xefffffffee007e07 0xfdfffffffdc00fc0

def z1028 : W := mkw 0x201400b86016da36 0x040280170c02db46 0x6c1c30f8603ffe3f 0x6d83861f0c07ffc7

def z1029 : W := mkw 0x47febed500120000 0x08ffd7daa0024000 0xc7ffffff803f8003 0xf8fffffff007f000

def z1030 : W := mkw 0x261428b86016da36 0x04c285170c02db46 0xffdc38f87e3ffe3f 0xfffb871f0fc7ffc7

def z1031 : W := mkw 0x00ca146402043120 0x0019428c80408624 0xfddb34e65e3c71ff 0xffbb669ccbc78e3f

def z1032 : W := mkw 0x0040144400000000 0x0008028880000000 0x4227ffff80000003 0xe844fffff0000000

def z1033 : W := mkw 0x17743f906b526d80 0x02ee87f20d6a4db0 0xfffc3ff87fffffc7 0xffff87ff0ffffff8

def z1034 : W := mkw 0x061428b800049234 0x00c2851700009246 0x6e1c38f8603ffe3f 0x6dc3871f0c07ffc7

def z1035 : W := mkw 0x08cb1466162c3169 0x8119628cc2c5862d 0xfddb34e65e1c71fa 0xbfbb669ccbc38e3f

def z1036 : W := mkw 0x27342ab86016da36 0x04e685570c02db46 0x6e3c3bf8603ffe3f 0x6dc7877f0c07ffc7

def z1037 : W := mkw 0x08ca1464060c3120 0x8119428c80c18624 0xfdd834e05e3c71ff 0xffbb069c0bc78e3f

def z1038 : W := mkw 0x17603f446b406d80 0x02ec07e88d680db0 0xffe03fe67fc07fc6 0xfffc07fccff80ff8

def z1039 : W := mkw 0x5774bf916b406d80 0x0aee97f22d680db0 0xfffcfff9ffc07fc7 0xffff9fff3ff80ff8

def z1040 : W := mkw 0x87bec0006d9b0000 0x10f7d8000db36000 0xa5d800006fdf8000 0x14bb00000dfbf000

def z1041 : W := mkw 0x9774bf006b526d80 0x12ee97e00d6a4db0 0xbfe03f007fc07fc6 0xf7fc07e00ff80ff8

def z1042 : W := mkw 0x87bfc0007dbb0000 0x10f7f8000fb76000 0xb3e7c0007fff8004 0x967cf8000ffff000

def z1043 : W := mkw 0x261428b86016da36 0x04c285170c02db46 0x661c38f8603ffe39 0x2cc3871f0c07ffc7

def z1044 : W := mkw 0x08cb1466162c3169 0x8119628cc2c5862d 0xeddb34e64e3c71fb 0x3dbb669cc9c78e3f

def z1045 : W := mkw 0x0614282060165820 0x00c285040c02cb04 0x6e1c38e0603ffe3f 0x6dc3871c0c07ffc7

def z1046 : W := mkw 0x28403dfe8244ffff 0x850807bfd0489fff 0x48003fff80007ffa 0x290007fff0000fff

def z1047 : W := mkw 0x47be80d500000000 0x08f7d01aa0000000 0xc7ffcfff80000003 0xd8fff9fff0000000

def z1048 : W := mkw 0xc7bfc0d57dbb0000 0x18f7f81aafb76000 0xb7ffc0e07fff8005 0xd6fff81c0ffff000

def z1049 : W := mkw 0x08ca1466060c3169 0x8119428cc0c1862d 0xeddb34e64e1c71fb 0xfdbb669cc9c38e3f

def z1050 : W := mkw 0x0841546612a53169 0x81082a8cc254a62d 0x5a27f4e631e3f1ff 0xeb44fe9cc63c7e3f

def z1051 : W := mkw 0x409e80d500000000 0x0813d01aa0000000 0x401fcfff80000003 0x0803f9fff0000000

def z1052 : W := mkw 0x38403ffe0244ffff 0x870807ffc0489fff 0x48003ffe00007ffa 0x290007ffc0000fff

def z1053 : W := mkw 0x07603c006b006900 0x00ec07800d600d20 0xbfe03c007fc07fc6 0xf7fc07800ff80ff8

def z1054 : W := mkw 0x008b400014a90000 0x0011680002952000 0xb5db00007fff8005 0xd6bb60000ffff000

def z1055 : W := mkw 0x8735c0007dbb0000 0x10e6b8000fb76000 0xb7e4c0007fff8004 0xd6fc98000ffff000

def z1056 : W := mkw 0x5774bf916b406d80 0x0aee97f22d680db0 0xbfe03f007fc07fc6 0xf7fc07e00ff80ff8

def z1057 : W := mkw 0x07ab40007da90000 0x00f568000fb52000 0xb7ffc0007fff8005 0xd6fff8000ffff000

def z1058 : W := mkw 0x17603f006b406d80 0x02ec07e00d680db0 0xb7e03f007fc07fc0 0xb6fc07e00ff80ff8

def z1059 : W := mkw 0x11603f000b406d80 0x022c07e001680db0 0x9be03f003fc07fc6 0xf37c07e007f80ff8

def z1060 : W := mkw 0x48cb9467162c3169 0x8919728ce2c5862d 0xfddbf4e7de3c71ff 0xffbb7e9cfbc78e3f

def z1061 : W := mkw 0xc7bfc0457dbb0000 0x18f7f808afb76000 0xb7ffc007ffff8005 0xd6fff800fffff000

def z1062 : W := mkw 0x17603f000b406d80 0x02ec07e001680db0 0x9fe03f001fc07fc2 0xf3fc07e003f80ff8

def z1063 : W := mkw 0x409e80d500000000 0x0813d01aa0000000 0x423fcbff80000001 0x0847f97ff0000000

def z1064 : W := mkw 0x5774bf916b406d80 0x0aee97f22d680db0 0xffe7ff1fffc07fc7 0xfffcffe3fff80ff8

def z1065 : W := mkw 0x47febed502002100 0x08ffd7daa0400420 0xcfffffff800071c3 0xf9fffffff0000e38

def z1066 : W := mkw 0x104015006b406d80 0x020802a00d680db0 0xbdc030007fc07fc4 0x37b806000ff80ff8

def z1067 : W := mkw 0x0801412a92e5b7fd 0x81002825525cb6ff 0x1800000031e3fffc 0x03000000063c7fff

def z1068 : W := mkw 0x17743f006b406d80 0x02ee87e00d680db0 0xbffc3f007fc07fc7 0xf7ff87e00ff80ff8

def z1069 : W := mkw 0x17603f006b406d80 0x02ec07e00d680db0 0xbdc03f007fc07fc6 0x37b807e00ff80ff8

def z1070 : W := mkw 0x17603f006b406d80 0x02ec07e00d680db0 0xffe03f1fffc07fc6 0xfffc07e3fff80ff8

def z1071 : W := mkw 0x87bfc0001dbb0000 0x10f7f80003b76000 0x97ffc0001fff8001 0xd2fff80003fff000

def z1072 : W := mkw 0x261428b86916da36 0x04c285170d22db46 0x7e1c38f87ffffe3f 0x6fc3871f0fffffc7

def z1073 : W := mkw 0x4734aa9100000000 0x08e6955220000000 0x463fffff80000003 0xe8c7fffff0000000

def z1074 : W := mkw 0x99ebd7461fe925c9 0x933d7ae8c3fd24b9 0x91e3c7061fc001c0 0x923c78e0c3f80038

def z1075 : W := mkw 0x47febed562006900 0x08ffd7daac400d20 0xfffffffffe007fc7 0xffffffffffc00ff8

def z1076 : W := mkw 0x172001006b406d80 0x02e400200d680db0 0xbdc000007fc07fc4 0x17b800000ff80ff8

def z1077 : W := mkw 0x809fc0007dbb0000 0x1013f8000fb76000 0xb5dfc0007fff8005 0xd6bbf8000ffff000

def z1078 : W := mkw 0x87bec0006d9b0000 0x10f7d8000db36000 0xb7fcc0007fdf8004 0xd6ff98000ffbf000

def z1079 : W := mkw 0x87bfc0007dbb0000 0x10f7f8000fb76000 0xb7dc00007fff8005 0x56fb80000ffff000

def z1080 : W := mkw 0x57febed56b006900 0x0affd7daad600d20 0xffffffffde0071c7 0xfffffffffbc00e38

def z1081 : W := mkw 0x47febed502002100 0x08ffd7daa0400420 0xe7ffffffce007003 0xfcfffffff9c00e00

def z1082 : W := mkw 0x47beaad500000000 0x08f7d55aa0000000 0xc7ffcbff80000001 0xd8fff97ff0000000

def z1083 : W := mkw 0x41be82d500000000 0x0837d05aa0000000 0x403fc3ff80000001 0x0807f87ff0000000

def z1084 : W := mkw 0x409eaad500000000 0x0813d55aa0000000 0x401fcbff80000001 0x0803f97ff0000000

def z1085 : W := mkw 0x41ea96d500000000 0x083d52daa0000000 0xc1e3c7ff80000000 0x983c78fff0000000

def z1086 : W := mkw 0x08cb1466162c3169 0x8119628cc2c5862d 0xfdd830e05e3c71ff 0x7fbb061c0bc78e3f

def z1087 : W := mkw 0x10403f006b406d80 0x020807e00d680db0 0xbdc03f007fc07fc6 0xf7b807e00ff80ff8

def z1088 : W := mkw 0x261428b86016da36 0x04c285170c02db46 0x2e1838e0603ffe3e 0x65c3071c0c07ffc7

def z1089 : W := mkw 0x17603f906b406d80 0x02ec07f20d680db0 0xffe03ff87fc07fc6 0xfffc07ff0ff80ff8

def z1090 : W := mkw 0x87bfc0007dbb0000 0x10f7f8000fb76000 0xbfffc8007fff8e07 0xd7fff9000ffff1c0

def z1091 : W := mkw 0x261428b86016da36 0x04c285170c02db46 0x6c1c30f8603ffe3d 0x2d83861f0c07ffc7

def z1092 : W := mkw 0x30403f280244ffb6 0x060807e500489ff6 0x08003f0000007ffa 0x210007e000000fff

def z1093 : W := mkw 0x87bfc0007dbb0000 0x10f7f8000fb76000 0xbffff0007ffff007 0xf7fffe000ffffe00

def z1094 : W := mkw 0x40de94d500000000 0x081bd29aa0000000 0xc7ffffff80000003 0xf8fffffff0000000

def z1095 : W := mkw 0x00cb1420162c3120 0x0019628402c58624 0xfddb34e05e3c71ff 0xffbb669c0bc78e3f

def z1096 : W := mkw 0x47febed569000000 0x08ffd7daad200000 0xe7ffffffce000003 0xfcfffffff9c00000

def z1097 : W := mkw 0x08cb554696e925c9 0x81196aa8d2dd24b9 0x91c304061fc001c0 0x92386080c3f80038

def z1098 : W := mkw 0x0000410a80c186dd 0x00000821501830db 0x4a27cf1fa1c38ffb 0xc944f9e3f43871ff

def z1099 : W := mkw 0x87be80006d1a0000 0x10f7d0000da34000 0xb7fc00007fff8005 0xd6ff80000ffff000

def z1100 : W := mkw 0x17603f006b406d80 0x02ec07e00d680db0 0xffe33f067fc07fc7 0xfffc67e0cff80ff8

def z1101 : W := mkw 0x06de3cd400000000 0x00dbc79a80000000 0xc7ffffff80000003 0xf8fffffff0000000

def z1102 : W := mkw 0x008b010a946886dd 0x00116021528d10db 0xfddb0f1fde3c0fff 0xdfbb61e3fbc781ff

def z1103 : W := mkw 0x2001412a90e5deff 0x04002825521cbbdf 0x1800000031e3fffc 0x03000000063c7fff

def z1104 : W := mkw 0x261428b86016da36 0x04c285170c02db46 0x6e1ff8ffe03ffe3f 0x6dc3ff1ffc07ffc7

def z1105 : W := mkw 0x2734a8b86016da36 0x04e695170c02db46 0x6e3cf8f8603ffe3f 0x6dc79f1f0c07ffc7

def z1106 : W := mkw 0x273428b86916da36 0x04e685170d22db46 0xefdc38f86e3ffe3f 0x7dfb871f0dc7ffc7

def z1107 : W := mkw 0x0801412a94ed96fd 0x81002825529db2df 0x1800000031ff8ffc 0x03000000063ff1ff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z8,z5,z6]),(0,[z9,z0,z2,z3,z5,z10,z6]),(0,[z0,z2,z3,z4,z11,z5,z6]),(0,[z0,z2,z12,z3,z4,z5,z6])],[],[(0,[z0,z13,z2,z3,z4,z5,z6]),(0,[z0,z14,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z15,z16])],[(0,[z2,z3,z4,z17,z5,z18,z6]),(0,[z19,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z20,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z21])],[(0,[z0,z2,z22,z3,z4,z23,z6]),(0,[z0,z2,z3,z4,z24,z5,z6]),(0,[z25,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z26,z27]),(0,[z0,z28,z2,z3,z4,z5,z6]),(0,[z0,z29,z2,z3,z4,z5,z6]),(0,[z0,z30,z2,z3,z4,z5,z6]),(0,[z31,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z32,z33,z6])],[(0,[z0,z2,z3,z4,z5,z34,z6]),(0,[z0,z2,z3,z4,z5,z35,z6])],[(0,[z36,z0,z2,z3,z20,z4,z6]),(0,[z0,z2,z3,z4,z5,z6,z37]),(0,[z0,z38,z2,z3,z4,z5,z6])],[(0,[z0,z2,z22,z3,z4,z39,z6]),(1,[z0,z2,z40,z4,z5,z6]),(0,[z0,z41,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z42,z6]),(0,[z0,z43,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z32,z44,z6]),(0,[z0,z45,z2,z3,z4,z5,z6])],[(0,[z46,z0,z2,z3,z4,z5,z6]),(0,[z47,z0,z2,z3,z48,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z49]),(0,[z0,z2,z3,z4,z5,z6,z50]),(1,[z0,z2,z3,z4,z32,z33])],[(0,[z0,z51,z2,z52,z3,z4,z5]),(0,[z0,z2,z3,z53,z4,z5,z6]),(0,[z0,z2,z54,z3,z4,z5,z6]),(0,[z0,z2,z55,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z56,z5,z6]),(0,[z57,z0,z2,z3,z4,z5,z6]),(0,[z0,z58,z2,z3,z4,z59,z6])],[(0,[z0,z60,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z61,z5,z6]),(0,[z0,z2,z3,z62,z4,z5,z6]),(0,[z0,z2,z3,z63,z4,z5,z6])],[(0,[z0,z0,z2,z3,z4,z5,z6]),(1,[z0,z64,z2,z3,z4,z6]),(0,[z0,z65,z2,z66,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z67,z68])],[(0,[z0,z2,z69,z3,z4,z5,z6]),(0,[z9,z70,z0,z2,z3,z5,z6]),(0,[z0,z2,z71,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z72,z5,z6])],[(1,[z73,z2,z3,z4,z17,z6]),(0,[z0,z2,z3,z74,z4,z5,z6]),(0,[z0,z75,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z44,z10,z6]),(0,[z0,z76,z2,z3,z77,z5,z6])]],
   [[(0,[z0,z2,z3,z78,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z79,z6]),(0,[z0,z2,z3,z4,z5,z80,z6]),(0,[z0,z81,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z82,z4,z5,z6]),(0,[z0,z83,z2,z3,z4,z84,z6]),(0,[z85,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z86,z4,z5,z6]),(0,[z0,z87,z2,z3,z4,z44,z6])],[(0,[z88,z0,z89,z2,z3,z4,z5])],[(0,[z90,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z91]),(0,[z0,z2,z92,z3,z4,z5,z6])],[(1,[z0,z2,z4,z5,z93,z6]),(0,[z0,z2,z3,z4,z5,z94,z6])],[(0,[z0,z2,z22,z4,z5,z44,z6]),(0,[z0,z2,z95,z3,z4,z5,z6]),(1,[z0,z96,z3,z4,z5,z97]),(0,[z0,z98,z2,z3,z4,z5,z6]),(0,[z0,z65,z2,z3,z99,z5,z6]),(0,[z100,z0,z2,z3,z4,z5,z6])],[(0,[z101,z0,z2,z22,z4,z5,z6]),(0,[z0,z2,z102,z3,z4,z5,z6]),(0,[z103,z0,z2,z3,z4,z5,z26]),(0,[z0,z2,z3,z4,z5,z26,z68]),(0,[z0,z76,z2,z3,z4,z5,z6])],[(0,[z104,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z105,z5,z6]),(0,[z0,z2,z3,z4,z106,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z107])]],
   [[(0,[z108,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z109,z5,z6]),(0,[z0,z89,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z110,z5,z6])],[(0,[z111,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z112,z5,z6]),(0,[z0,z2,z3,z4,z5,z16,z68]),(0,[z0,z2,z3,z4,z5,z6,z113])],[],[(0,[z0,z114,z2,z3,z4,z5,z6]),(0,[z0,z115,z2,z66,z4,z5,z6]),(0,[z0,z116,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z15,z67])],[(0,[z0,z117,z2,z3,z4,z5,z6]),(1,[z0,z58,z2,z110,z5,z6]),(0,[z0,z2,z3,z4,z5,z118,z6]),(0,[z0,z119,z2,z3,z4,z5,z6]),(0,[z0,z2,z120,z3,z4,z5,z6]),(0,[z0,z121,z2,z3,z4,z5,z6])],[(0,[z122,z0,z52,z3,z4,z5,z6])],[(0,[z0,z2,z66,z3,z4,z44,z6])],[(0,[z0,z2,z3,z123,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z124])]],
   [[(0,[z0,z2,z3,z125,z4,z5,z6]),(0,[z0,z2,z3,z126,z4,z5,z6]),(0,[z0,z2,z127,z3,z4,z5,z6]),(0,[z0,z2,z3,z20,z128,z5,z6])],[(0,[z0,z129,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z130,z5,z6]),(0,[z0,z2,z3,z4,z131,z5,z6]),(0,[z0,z2,z132,z3,z4,z5,z6]),(0,[z0,z2,z133,z3,z4,z5,z6])],[(0,[z36,z0,z2,z134,z4,z5,z6]),(0,[z0,z135,z2,z3,z4,z5,z6])],[(0,[z47,z9,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z136,z6]),(0,[z0,z137,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z138])],[(0,[z0,z139,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z140,z5,z6]),(0,[z0,z141,z83,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z142,z6]),(0,[z0,z2,z3,z4,z5,z143,z6]),(0,[z88,z0,z2,z3,z4,z5,z26]),(0,[z0,z2,z3,z4,z144,z136,z6]),(0,[z0,z2,z3,z4,z145,z5,z6]),(0,[z146,z0,z2,z3,z4,z5,z6])],[(0,[z147,z0,z2,z3,z4,z5,z148]),(0,[z0,z2,z3,z4,z149,z5,z6]),(1,[z0,z2,z3,z150,z5,z6]),(0,[z0,z2,z151,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z33,z136]),(0,[z0,z2,z3,z4,z152,z5,z6]),(0,[z0,z2,z3,z4,z5,z153,z6])],[(0,[z9,z0,z154,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z155,z5]),(0,[z0,z2,z3,z4,z5,z6,z156]),(0,[z157,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z158]),(0,[z0,z159,z2,z3,z4,z32,z6])]],
   [[(0,[z0,z2,z160,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z161,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z162]),(0,[z0,z2,z3,z77,z5,z67,z6])],[(0,[z0,z2,z3,z163,z4,z5,z6]),(0,[z0,z2,z164,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z32,z5,z68])],[(0,[z147,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z165,z6]),(0,[z0,z2,z166,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z167,z6]),(1,[z0,z2,z168,z4,z5,z15]),(1,[z0,z76,z2,z3,z5,z16])],[(0,[z0,z2,z3,z4,z169,z5,z6]),(0,[z0,z170,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z171,z6]),(0,[z0,z2,z66,z4,z172,z5,z6]),(0,[z0,z65,z2,z3,z4,z5,z173]),(0,[z0,z174,z2,z3,z4,z5,z6])],[(0,[z175,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z176,z6]),(0,[z0,z2,z177,z3,z4,z5,z6]),(0,[z0,z178,z2,z3,z4,z5,z6]),(0,[z0,z179,z2,z3,z4,z5,z6])],[(0,[z0,z180,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z181,z4,z5,z6]),(0,[z0,z182,z2,z3,z4,z5,z6]),(0,[z0,z183,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z184,z4,z5,z6]),(0,[z0,z2,z3,z4,z48,z5,z6]),(0,[z0,z2,z40,z4,z185,z5,z6]),(0,[z0,z2,z3,z4,z5,z186,z6]),(0,[z0,z2,z187,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z188]),(0,[z0,z76,z2,z3,z4,z5,z16]),(0,[z0,z2,z3,z4,z5,z6,z189])],[(0,[z0,z2,z3,z4,z5,z6,z190]),(0,[z0,z2,z3,z191,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z33,z26]),(0,[z0,z2,z3,z4,z5,z6,z192]),(0,[z0,z2,z3,z4,z5,z6,z193]),(1,[z0,z182,z3,z4,z5,z6]),(0,[z0,z2,z194,z3,z4,z5,z6]),(0,[z0,z195,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z196,z4,z5,z6]),(0,[z0,z2,z3,z197,z4,z5,z6])]],
   [[(0,[z198,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z199,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z200,z6]),(0,[z0,z2,z3,z4,z5,z6,z201])],[(0,[z0,z2,z3,z202,z4,z5,z6]),(0,[z0,z2,z3,z4,z155,z5,z6])],[(0,[z0,z13,z2,z52,z3,z4,z5]),(0,[z203,z0,z2,z3,z4,z5,z6]),(0,[z0,z204,z2,z3,z4,z5,z6]),(1,[z0,z205,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z206])],[(1,[z207,z2,z208,z4,z5,z6]),(1,[z0,z2,z3,z4,z5,z209]),(0,[z0,z2,z4,z110,z5,z44,z6]),(0,[z0,z65,z2,z168,z4,z5,z6])],[(0,[z0,z210,z2,z3,z4,z5,z6]),(0,[z0,z211,z2,z3,z4,z5,z6])],[(0,[z36,z0,z2,z3,z130,z5,z6]),(0,[z0,z2,z3,z4,z172,z185,z6])],[(1,[z212,z0,z2,z3,z5,z6]),(0,[z0,z213,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z214,z5,z6]),(0,[z215,z0,z2,z3,z4,z5,z6]),(0,[z216,z0,z2,z3,z4,z5,z6])],[(0,[z207,z101,z2,z3,z4,z5,z6]),(0,[z217,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z218,z4,z5,z6]),(0,[z0,z2,z219,z3,z4,z5,z6]),(0,[z0,z220,z2,z3,z4,z5,z6]),(0,[z0,z2,z66,z4,z5,z15,z6]),(0,[z0,z2,z3,z4,z5,z6,z221])]],
   [[(0,[z0,z2,z52,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z6]),(0,[z0,z2,z3,z222,z4,z5,z6]),(0,[z0,z154,z3,z82,z4,z5,z6]),(0,[z0,z141,z2,z3,z4,z185,z6]),(0,[z223,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z224,z5,z6]),(0,[z0,z2,z3,z4,z5,z67,z6])],[(0,[z122,z0,z225,z3,z4,z5,z6]),(0,[z207,z0,z2,z208,z4,z5,z6]),(0,[z0,z89,z3,z4,z5,z6,z27]),(0,[z0,z226,z2,z3,z4,z5,z6]),(0,[z0,z58,z2,z3,z4,z5,z227]),(0,[z0,z2,z3,z4,z5,z228,z6])],[(0,[z0,z2,z3,z4,z5,z229,z6]),(0,[z0,z2,z3,z230,z4,z5,z6]),(0,[z0,z28,z3,z82,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z231,z6]),(0,[z0,z2,z3,z4,z5,z6,z232]),(0,[z0,z96,z3,z4,z5,z97,z6])],[(0,[z212,z0,z2,z3,z4,z5,z6]),(0,[z0,z129,z2,z52,z3,z4,z6]),(0,[z36,z0,z2,z3,z4,z6,z68]),(0,[z0,z2,z233,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z234])],[(0,[z0,z2,z235,z3,z4,z5,z6]),(0,[z0,z236,z2,z3,z4,z5,z6]),(0,[z0,z237,z2,z3,z4,z5,z6]),(0,[z0,z238,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z239,z6])],[(0,[z0,z2,z3,z4,z5,z6,z240]),(0,[z0,z2,z3,z4,z5,z18,z6]),(0,[z0,z2,z3,z4,z5,z6,z241]),(0,[z0,z242,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z243,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z244]),(0,[z0,z2,z3,z245,z4,z5,z6]),(0,[z0,z2,z246,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z10,z6,z68])],[(0,[z0,z2,z3,z4,z247,z5,z6]),(0,[z248,z0,z2,z3,z4,z5,z6]),(0,[z122,z225,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z249,z6]),(0,[z0,z83,z2,z3,z4,z5,z6]),(0,[z0,z250,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z251,z5,z6]),(1,[z0,z65,z2,z4,z5,z173]),(0,[z0,z252,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z253,z5,z6]),(0,[z0,z2,z3,z4,z5,z254,z6]),(0,[z0,z255,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z256,z5,z6]),(0,[z0,z2,z4,z110,z5,z6,z173]),(0,[z0,z257,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z258])],[(1,[z0,z170,z3,z4,z5,z6]),(0,[z103,z2,z3,z4,z5,z6,z26]),(0,[z0,z2,z3,z4,z259,z5,z6]),(0,[z0,z2,z3,z4,z260,z5,z6]),(0,[z0,z261,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z262]),(0,[z0,z2,z3,z99,z4,z5,z6])],[(0,[z0,z2,z3,z4,z263,z5,z6]),(0,[z0,z2,z3,z4,z5,z264,z6]),(0,[z0,z58,z2,z4,z110,z5,z6]),(0,[z0,z2,z3,z4,z5,z265,z6]),(1,[z0,z2,z3,z99,z5,z6]),(0,[z0,z266,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z267])],[(0,[z0,z2,z3,z268,z5,z10,z6]),(0,[z0,z2,z3,z4,z5,z269,z6]),(0,[z0,z270,z2,z3,z4,z5,z6])],[(0,[z0,z271,z2,z3,z4,z5,z6]),(1,[z36,z2,z3,z4,z18,z6]),(0,[z103,z0,z272,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z185,z44,z6]),(1,[z0,z3,z4,z152,z5,z6])],[(0,[z0,z2,z3,z4,z273,z5,z6]),(0,[z0,z2,z3,z4,z274,z5,z6])],[(1,[z0,z160,z3,z4,z5,z6]),(0,[z103,z0,z89,z2,z3,z4,z5]),(0,[z0,z28,z2,z66,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z275,z6]),(0,[z0,z2,z3,z276,z4,z5,z6]),(0,[z0,z58,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z277,z5,z6]),(0,[z36,z0,z2,z3,z4,z5,z6]),(0,[z9,z0,z278,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z279,z6]),(0,[z0,z65,z2,z4,z5,z6,z173])]],
   [[(0,[z207,z2,z3,z208,z4,z5,z6]),(0,[z0,z76,z2,z168,z3,z4,z5])],[(0,[z0,z280,z2,z52,z4,z5,z6]),(0,[z0,z281,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z282,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z283,z6]),(0,[z0,z115,z2,z284,z4,z5,z6]),(0,[z0,z2,z3,z285,z4,z5,z6])],[(0,[z0,z2,z286,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z287]),(0,[z0,z2,z3,z20,z268,z5,z6]),(0,[z0,z2,z3,z4,z5,z173,z16])],[(0,[z0,z2,z3,z4,z288,z5,z6]),(0,[z0,z2,z3,z4,z5,z289,z6]),(0,[z0,z2,z3,z4,z5,z6,z290])],[(0,[z0,z2,z3,z291,z4,z5,z6]),(0,[z36,z0,z2,z3,z4,z17,z6]),(0,[z0,z2,z292,z3,z110,z5,z6]),(0,[z0,z2,z168,z3,z4,z5,z33])],[(1,[z0,z129,z2,z3,z4,z6]),(0,[z207,z0,z28,z2,z4,z5,z6]),(0,[z0,z2,z3,z208,z4,z5,z6]),(0,[z293,z0,z2,z3,z4,z5,z6]),(0,[z294,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z295,z6]),(0,[z0,z2,z3,z4,z5,z296,z6])],[(0,[z0,z2,z3,z4,z5,z6,z297]),(0,[z70,z0,z2,z3,z48,z5,z6]),(0,[z36,z0,z141,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z97,z6]),(1,[z0,z2,z3,z4,z5,z298]),(0,[z0,z2,z299,z4,z110,z5,z6]),(1,[z0,z2,z292,z299,z5,z6]),(0,[z0,z2,z300,z3,z4,z5,z6])]],
   [[(0,[z301,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z23,z5,z6]),(0,[z103,z0,z2,z3,z4,z5,z136]),(0,[z0,z2,z3,z4,z302,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z16])],[(0,[z0,z2,z3,z4,z303,z5,z6]),(1,[z0,z2,z3,z4,z6,z192]),(0,[z0,z2,z3,z128,z5,z10,z6])],[(0,[z0,z2,z3,z4,z304,z5,z6]),(0,[z0,z2,z3,z4,z305,z5,z6]),(0,[z0,z2,z306,z3,z4,z5,z6]),(0,[z47,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z307,z5,z6]),(0,[z0,z2,z3,z4,z5,z308,z6])],[(0,[z0,z2,z309,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z310,z6]),(0,[z73,z0,z2,z3,z4,z6,z68]),(0,[z0,z2,z3,z4,z5,z311,z6]),(0,[z0,z2,z3,z4,z32,z128,z6]),(0,[z0,z2,z3,z4,z5,z312,z6])],[(0,[z36,z0,z313,z2,z3,z4,z6]),(0,[z0,z28,z115,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z84,z44,z6]),(0,[z0,z2,z3,z4,z32,z5,z6])],[(0,[z147,z2,z52,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z314,z6]),(0,[z315,z0,z2,z3,z4,z5,z6])],[(1,[z0,z2,z3,z4,z23,z6]),(0,[z0,z2,z3,z4,z5,z209,z6]),(0,[z0,z2,z3,z4,z316,z5,z6])],[(0,[z0,z2,z317,z3,z4,z5,z6]),(0,[z101,z0,z2,z208,z4,z5,z6]),(0,[z73,z0,z2,z3,z4,z44,z6]),(0,[z0,z2,z3,z4,z5,z318,z6]),(0,[z0,z2,z168,z4,z5,z15,z6]),(0,[z319,z0,z2,z3,z4,z5,z6])]],
   [[(0,[z36,z73,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z320,z5,z6]),(0,[z321,z0,z2,z3,z4,z5,z6])],[(1,[z0,z2,z3,z4,z39,z6]),(0,[z0,z2,z3,z78,z4,z48,z6]),(0,[z0,z2,z3,z4,z17,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z322]),(0,[z0,z323,z2,z3,z4,z5,z6])],[(0,[z324,z0,z2,z3,z4,z5,z6]),(0,[z0,z115,z2,z154,z4,z5,z6]),(0,[z0,z96,z2,z3,z4,z5,z97])],[(0,[z0,z2,z3,z325,z4,z5,z6]),(0,[z0,z2,z3,z4,z326,z5,z6]),(0,[z0,z2,z3,z327,z4,z5,z6]),(0,[z0,z2,z3,z4,z328,z5,z6]),(0,[z0,z2,z329,z4,z32,z5,z6]),(0,[z0,z2,z3,z4,z32,z5,z33])],[(1,[z101,z2,z22,z4,z5,z6]),(0,[z36,z0,z2,z3,z4,z5,z49]),(0,[z0,z2,z3,z4,z5,z330,z6]),(0,[z0,z87,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z331,z6]),(0,[z0,z2,z332,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z333,z6]),(0,[z0,z3,z4,z5,z97,z6,z27]),(0,[z0,z2,z292,z4,z5,z44,z6]),(0,[z0,z334,z2,z3,z4,z5,z6]),(0,[z0,z65,z2,z3,z4,z279,z6]),(0,[z0,z65,z2,z3,z4,z5,z68])],[(0,[z335,z0,z2,z3,z4,z5,z6]),(0,[z0,z336,z2,z3,z4,z5,z6]),(0,[z0,z2,z168,z3,z4,z5,z68]),(0,[z0,z2,z3,z4,z337,z5,z6])],[(0,[z0,z205,z2,z3,z4,z5,z6]),(0,[z88,z0,z2,z3,z4,z5,z136]),(0,[z0,z2,z3,z4,z32,z10,z6]),(0,[z0,z338,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z339,z6]),(0,[z0,z2,z3,z4,z5,z340,z6]),(0,[z0,z2,z3,z4,z341,z5,z6])],[(0,[z342,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z102,z4,z5,z6]),(0,[z73,z0,z2,z3,z20,z4,z6]),(0,[z0,z2,z343,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z344,z6]),(0,[z70,z2,z3,z268,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z345])],[(0,[z0,z2,z22,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z346,z5,z6]),(1,[z0,z2,z164,z4,z5,z6])],[(0,[z147,z0,z2,z3,z4,z5,z190]),(0,[z0,z52,z3,z4,z5,z84,z6]),(0,[z0,z2,z3,z4,z347,z5,z6]),(0,[z0,z348,z2,z3,z4,z5,z6]),(0,[z0,z58,z2,z292,z4,z5,z6]),(0,[z0,z2,z349,z3,z4,z5,z6])],[(0,[z207,z0,z115,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z350,z5,z6]),(1,[z0,z2,z3,z77,z5,z67]),(0,[z351,z0,z2,z3,z4,z5,z6])],[(0,[z0,z96,z52,z3,z4,z5,z6]),(0,[z0,z352,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z353]),(0,[z0,z2,z3,z77,z4,z5,z6])],[(0,[z354,z0,z2,z3,z4,z5,z6]),(0,[z73,z0,z141,z2,z3,z4,z6]),(0,[z355,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z356,z5,z6]),(0,[z0,z2,z3,z4,z5,z357,z6])]],
   [[(1,[z122,z225,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z358,z6]),(0,[z0,z359,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z279,z6])],[(0,[z360,z0,z2,z3,z4,z5,z6]),(0,[z0,z361,z2,z3,z4,z5,z6]),(0,[z0,z2,z66,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z362]),(0,[z0,z2,z363,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z155,z110,z5]),(0,[z0,z2,z292,z4,z5,z6,z173])],[(0,[z0,z2,z364,z3,z4,z5,z6]),(0,[z0,z115,z154,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z365,z6]),(0,[z0,z2,z3,z4,z5,z6,z366]),(0,[z0,z182,z3,z4,z110,z5,z6])],[(0,[z0,z2,z3,z4,z5,z367,z6]),(0,[z0,z2,z368,z3,z4,z5,z6]),(0,[z101,z0,z28,z2,z4,z5,z6]),(0,[z73,z0,z313,z2,z3,z4,z6]),(0,[z0,z369,z2,z3,z4,z5,z6]),(0,[z0,z2,z154,z3,z4,z5,z6]),(0,[z0,z370,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z172,z84,z6])],[(0,[z0,z371,z2,z3,z4,z5,z6]),(0,[z103,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z372,z6]),(0,[z0,z2,z3,z373,z4,z5,z6])],[(0,[z225,z2,z52,z3,z4,z5,z6]),(0,[z2,z22,z3,z208,z4,z5,z6]),(0,[z374,z0,z2,z3,z4,z5,z6]),(0,[z375,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z299,z5,z6,z16])],[(0,[z376,z0,z2,z3,z4,z5,z6]),(0,[z0,z278,z2,z3,z4,z5,z6]),(0,[z0,z278,z2,z3,z20,z5,z6]),(0,[z0,z141,z2,z3,z4,z84,z6]),(0,[z0,z313,z2,z3,z4,z128,z6]),(0,[z377,z0,z2,z3,z4,z5,z6])]],
   [[(0,[z378,z0,z2,z3,z4,z5,z6]),(0,[z379,z0,z2,z3,z4,z5,z6]),(0,[z0,z380,z2,z3,z4,z5,z6]),(0,[z0,z381,z2,z3,z4,z5,z6]),(0,[z0,z313,z2,z3,z4,z5,z6]),(0,[z0,z313,z2,z3,z20,z5,z6])],[(1,[z0,z75,z2,z3,z4,z5]),(0,[z0,z382,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z383,z6])],[(0,[z0,z384,z2,z3,z4,z5,z6]),(0,[z0,z154,z3,z284,z4,z5,z6]),(0,[z0,z2,z3,z385,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z386]),(0,[z0,z387,z2,z3,z4,z5,z6])],[(1,[z0,z388,z2,z4,z5,z6]),(0,[z389,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z390,z4,z5,z6]),(0,[z0,z2,z3,z391,z4,z5,z6]),(0,[z0,z392,z2,z3,z4,z5,z6]),(0,[z0,z393,z2,z3,z4,z5,z6])],[],[(0,[z0,z52,z3,z4,z5,z6,z27]),(0,[z36,z0,z2,z3,z150,z5,z6]),(0,[z0,z28,z2,z284,z4,z5,z6]),(0,[z0,z394,z2,z3,z4,z5,z6]),(0,[z0,z2,z395,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z4,z5,z6]),(1,[z88,z2,z3,z4,z5,z136]),(0,[z396,z0,z2,z3,z4,z5,z6])],[(0,[z0,z397,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z398,z6])]],
   [[(0,[z0,z2,z3,z4,z399,z5,z6]),(0,[z0,z2,z3,z400,z4,z5,z6]),(0,[z0,z2,z40,z3,z4,z5,z6])],[(0,[z0,z64,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z401,z5,z6]),(1,[z0,z89,z3,z4,z5,z27]),(0,[z402,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z39,z6]),(0,[z403,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z404,z6]),(1,[z0,z2,z3,z4,z59,z6]),(0,[z405,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z32,z5,z406,z6])],[(0,[z101,z2,z22,z3,z4,z5,z6]),(0,[z0,z2,z407,z3,z4,z5,z6]),(0,[z0,z313,z2,z3,z4,z10,z6])],[(0,[z122,z0,z2,z3,z4,z5,z6]),(0,[z88,z0,z2,z3,z4,z5,z6]),(0,[z408,z0,z2,z3,z4,z5,z6]),(0,[z0,z409,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z410,z6])],[(0,[z0,z2,z3,z4,z5,z411,z6]),(0,[z0,z65,z2,z4,z5,z44,z6]),(0,[z0,z2,z3,z4,z172,z5,z265]),(0,[z0,z2,z3,z4,z412,z5,z6])],[(1,[z0,z413,z2,z3,z4,z6]),(0,[z0,z414,z2,z3,z4,z5,z6]),(0,[z0,z313,z2,z3,z4,z5,z21]),(0,[z0,z2,z3,z77,z4,z5,z16])],[(0,[z415,z0,z2,z3,z4,z5,z6]),(0,[z0,z58,z2,z3,z299,z5,z6]),(0,[z0,z416,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z417,z4,z5,z6]),(1,[z0,z280,z2,z4,z5,z6]),(0,[z418,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z419,z6]),(1,[z0,z2,z92,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z420,z6])],[(0,[z0,z96,z225,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z421,z6]),(0,[z0,z2,z3,z422,z4,z5,z6]),(0,[z423,z0,z2,z3,z4,z5,z6])],[(0,[z101,z0,z115,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z424,z5,z6]),(0,[z0,z2,z3,z425,z4,z5,z6]),(0,[z0,z2,z3,z4,z185,z5,z426]),(0,[z0,z427,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z428,z6]),(0,[z0,z2,z3,z48,z5,z10,z6]),(0,[z429,z0,z2,z3,z4,z5,z6])],[(0,[z0,z28,z2,z154,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z430]),(0,[z0,z2,z168,z4,z110,z5,z6]),(0,[z0,z87,z2,z3,z4,z172,z6])],[(0,[z0,z2,z3,z4,z5,z431,z6]),(0,[z0,z432,z2,z3,z4,z5,z6]),(0,[z433,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z434,z6]),(0,[z0,z2,z3,z4,z5,z33,z6])],[(0,[z0,z313,z2,z3,z4,z5,z94]),(0,[z0,z2,z3,z4,z5,z435,z6]),(0,[z0,z2,z3,z4,z128,z6,z68]),(0,[z0,z2,z436,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z437,z5,z6]),(0,[z0,z2,z3,z438,z4,z5,z6]),(0,[z0,z2,z3,z4,z439,z5,z6]),(0,[z440,z0,z2,z3,z4,z5,z6]),(0,[z0,z96,z2,z3,z4,z5,z27]),(0,[z0,z3,z4,z152,z110,z5,z6]),(0,[z0,z2,z3,z4,z5,z441,z6])],[(0,[z0,z2,z3,z4,z442,z5,z6]),(0,[z0,z443,z2,z3,z4,z5,z6]),(0,[z0,z2,z444,z3,z4,z5,z6]),(0,[z0,z96,z2,z3,z4,z5,z33]),(0,[z0,z2,z168,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z445,z6])],[(0,[z0,z2,z3,z4,z5,z6,z446]),(0,[z0,z2,z3,z4,z5,z6,z447]),(0,[z0,z448,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z449,z6]),(0,[z0,z450,z2,z3,z4,z5,z6]),(0,[z0,z76,z2,z3,z4,z5,z67])],[(0,[z0,z115,z2,z4,z5,z44,z6]),(0,[z0,z3,z4,z185,z5,z84,z6]),(0,[z0,z75,z2,z3,z4,z110,z5]),(0,[z0,z2,z3,z4,z451,z5,z6]),(0,[z0,z2,z3,z4,z5,z44,z6]),(0,[z0,z2,z3,z4,z128,z44,z6]),(0,[z0,z2,z3,z4,z5,z6,z452])],[(1,[z70,z2,z3,z268,z5,z6]),(0,[z0,z2,z3,z4,z453,z5,z6])],[(0,[z0,z225,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z454,z6]),(0,[z0,z2,z3,z284,z4,z5,z6]),(1,[z0,z278,z3,z82,z5,z6]),(0,[z0,z455,z2,z3,z4,z5,z6]),(0,[z0,z456,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z457,z5,z6]),(0,[z0,z2,z458,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z459])],[(0,[z0,z2,z3,z4,z5,z460,z6]),(0,[z36,z0,z83,z2,z3,z4,z6]),(0,[z461,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z185,z5,z6]),(0,[z0,z462,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z298]),(0,[z0,z2,z3,z4,z172,z6,z68]),(0,[z0,z65,z2,z3,z4,z5,z33])]],
   [[(0,[z0,z2,z3,z4,z463,z5,z6]),(0,[z36,z0,z170,z3,z4,z5,z6]),(0,[z0,z2,z464,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z465,z6]),(0,[z0,z466,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z467]),(0,[z0,z313,z2,z468,z4,z5,z6]),(1,[z0,z2,z3,z4,z469,z6])],[(0,[z470,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z471,z5,z6]),(0,[z88,z2,z3,z4,z5,z136,z6]),(0,[z0,z2,z3,z4,z472,z5,z6])],[(0,[z0,z473,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z474]),(0,[z0,z2,z3,z475,z4,z5,z6]),(0,[z0,z2,z3,z110,z5,z6,z16]),(0,[z0,z2,z3,z4,z476,z5,z6])],[(0,[z0,z477,z2,z3,z4,z5,z6])],[(0,[z36,z0,z2,z3,z4,z32,z6]),(0,[z9,z0,z2,z3,z4,z5,z6]),(0,[z9,z0,z2,z3,z20,z5,z6]),(0,[z0,z278,z2,z3,z82,z5,z6]),(1,[z0,z2,z3,z4,z131,z6])],[(0,[z212,z0,z2,z52,z3,z5,z6]),(0,[z0,z83,z2,z3,z4,z185,z6]),(0,[z0,z2,z168,z3,z4,z5,z15]),(0,[z0,z478,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z479,z4,z5,z6]),(0,[z70,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z480,z6]),(0,[z0,z2,z481,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z5,z265])]],
   [[(0,[z0,z51,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z482]),(0,[z0,z2,z3,z4,z483,z5,z6]),(0,[z0,z2,z3,z4,z484,z5,z6]),(0,[z0,z485,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z486,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z173]),(0,[z0,z2,z3,z4,z5,z67,z173]),(0,[z0,z2,z3,z4,z5,z6,z487])],[(1,[z147,z52,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z488,z6]),(0,[z0,z2,z3,z489,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z490]),(0,[z491,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z150,z4,z5,z6]),(0,[z0,z96,z2,z3,z4,z5,z68]),(0,[z0,z2,z492,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z172,z128,z6]),(0,[z0,z2,z168,z3,z77,z4,z5])],[(0,[z0,z2,z3,z4,z5,z404,z6]),(1,[z0,z2,z3,z5,z330,z6]),(0,[z0,z2,z3,z4,z5,z59,z6]),(0,[z493,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z172,z5,z44,z6]),(0,[z0,z2,z3,z494,z4,z5,z6])],[(0,[z0,z2,z3,z495,z4,z5,z6])],[(0,[z0,z83,z52,z3,z4,z5,z6]),(0,[z0,z496,z2,z3,z4,z5,z6]),(0,[z0,z225,z3,z4,z5,z84,z6]),(0,[z0,z2,z66,z22,z4,z5,z6]),(1,[z47,z2,z3,z48,z5,z6]),(0,[z0,z2,z3,z356,z4,z5,z6]),(0,[z0,z58,z2,z3,z4,z5,z298]),(0,[z0,z497,z2,z3,z4,z5,z6])],[(0,[z47,z70,z2,z3,z4,z5,z6]),(0,[z0,z498,z2,z3,z4,z5,z6]),(0,[z0,z141,z2,z3,z4,z5,z6]),(0,[z0,z87,z2,z66,z4,z5,z6]),(0,[z0,z2,z499,z3,z4,z5,z6]),(0,[z0,z76,z2,z92,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z33,z16])],[(0,[z0,z2,z3,z77,z299,z5,z6])]],
   [[(0,[z0,z280,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z500,z5,z6]),(0,[z0,z2,z3,z4,z5,z501,z6]),(0,[z0,z2,z3,z4,z5,z502,z6]),(0,[z0,z89,z96,z3,z4,z5,z6])],[(0,[z0,z503,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z504]),(0,[z0,z2,z505,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z506,z5,z6]),(0,[z0,z507,z2,z3,z4,z5,z6]),(0,[z0,z508,z2,z3,z4,z5,z6])],[(0,[z73,z0,z2,z3,z4,z5,z6]),(1,[z0,z28,z284,z4,z5,z6]),(0,[z0,z2,z3,z4,z509,z5,z6])],[(0,[z0,z388,z2,z52,z4,z5,z6]),(1,[z0,z2,z3,z130,z5,z6]),(0,[z0,z2,z3,z4,z5,z136,z27]),(0,[z510,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z44,z15,z6])],[(0,[z0,z2,z3,z4,z5,z511,z6]),(0,[z0,z2,z3,z4,z5,z6,z512])],[(0,[z0,z2,z513,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z514,z5,z6]),(0,[z0,z278,z2,z3,z515,z5,z6]),(0,[z0,z58,z2,z3,z110,z5,z6]),(0,[z0,z2,z516,z3,z4,z5,z6])],[(0,[z517,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z518,z6]),(1,[z0,z2,z66,z4,z172,z6]),(0,[z0,z2,z3,z4,z172,z10,z6]),(0,[z0,z519,z2,z3,z4,z5,z6])],[(0,[z0,z2,z520,z3,z4,z5,z6]),(0,[z73,z0,z83,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z84,z6]),(0,[z0,z521,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z15,z6]),(0,[z0,z2,z3,z4,z522,z5,z6])]],
   [[(1,[z0,z13,z2,z3,z4,z5]),(0,[z73,z0,z2,z3,z4,z17,z6]),(0,[z0,z2,z66,z4,z110,z5,z6])],[(0,[z0,z2,z3,z4,z523,z5,z6]),(0,[z0,z3,z82,z4,z515,z5,z6]),(1,[z0,z2,z3,z4,z5,z426]),(0,[z0,z2,z3,z4,z524,z5,z6]),(0,[z0,z2,z292,z299,z4,z5,z6])],[(0,[z9,z0,z3,z4,z515,z5,z6]),(0,[z0,z2,z3,z525,z4,z5,z6]),(0,[z0,z89,z2,z3,z4,z5,z68]),(0,[z0,z2,z3,z4,z5,z526,z6]),(0,[z0,z2,z3,z4,z5,z527,z6])],[(0,[z0,z528,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z529,z6]),(0,[z0,z65,z2,z3,z316,z5,z6])],[(0,[z0,z530,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z515,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z531])],[(0,[z0,z89,z2,z3,z4,z5,z97]),(0,[z0,z2,z3,z532,z4,z5,z6])],[(0,[z0,z225,z3,z4,z5,z6,z27]),(0,[z36,z0,z2,z3,z4,z18,z6]),(0,[z0,z141,z3,z4,z5,z84,z6]),(0,[z0,z159,z2,z3,z4,z5,z68])],[(0,[z0,z2,z3,z533,z4,z5,z6])]],
   [[(0,[z36,z0,z2,z102,z4,z5,z6]),(0,[z0,z534,z2,z3,z4,z5,z6]),(0,[z0,z535,z2,z3,z4,z5,z6])],[(1,[z0,z2,z3,z4,z5,z148]),(0,[z0,z2,z272,z3,z4,z5,z6]),(0,[z0,z536,z2,z3,z4,z5,z6]),(0,[z0,z537,z2,z3,z4,z5,z6])],[(0,[z0,z2,z317,z52,z3,z5,z6]),(0,[z538,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z539,z3,z4,z5,z6]),(0,[z0,z2,z3,z185,z5,z330,z6]),(0,[z0,z2,z3,z4,z5,z6,z540]),(0,[z0,z2,z3,z4,z5,z469,z6])],[(0,[z541,z0,z2,z3,z4,z5,z6]),(0,[z36,z0,z2,z3,z4,z172,z6]),(0,[z0,z2,z3,z4,z5,z6,z542]),(0,[z0,z2,z3,z4,z33,z6,z68])],[(0,[z0,z2,z3,z134,z4,z5,z6]),(0,[z0,z2,z3,z543,z4,z5,z6]),(1,[z0,z87,z2,z4,z44,z6]),(1,[z0,z2,z3,z20,z128,z6]),(0,[z0,z2,z3,z544,z4,z5,z6]),(0,[z0,z2,z3,z545,z4,z5,z6]),(0,[z0,z2,z546,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z547,z6]),(1,[z0,z2,z4,z5,z406,z6])],[(0,[z0,z2,z3,z4,z5,z136,z68])],[(0,[z0,z2,z3,z4,z5,z548,z6]),(0,[z0,z2,z549,z3,z4,z5,z6]),(0,[z47,z2,z3,z4,z48,z5,z6]),(0,[z0,z550,z2,z3,z4,z5,z6]),(0,[z0,z551,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z136,z6,z26]),(0,[z0,z28,z2,z4,z5,z44,z6]),(0,[z0,z2,z3,z356,z185,z5,z6]),(0,[z0,z2,z3,z552,z4,z5,z6])],[(0,[z0,z2,z3,z553,z4,z5,z6]),(0,[z554,z0,z2,z3,z4,z5,z6]),(0,[z0,z28,z3,z284,z4,z5,z6]),(0,[z0,z555,z2,z3,z4,z5,z6]),(0,[z556,z0,z2,z3,z4,z5,z6]),(0,[z0,z557,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z6,z27])],[(0,[z0,z83,z225,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z558,z5,z6]),(0,[z559,z0,z2,z3,z4,z5,z6])],[(0,[z36,z2,z3,z4,z5,z18,z6]),(0,[z0,z560,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z20,z48,z5,z6]),(0,[z9,z0,z2,z3,z82,z5,z6])],[(0,[z0,z2,z561,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z562])],[(0,[z563,z0,z2,z3,z4,z5,z6])],[(0,[z564,z0,z2,z3,z4,z5,z6])],[(0,[z122,z147,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z20,z4,z128,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z6,z565]),(0,[z0,z2,z3,z4,z32,z172,z6]),(0,[z0,z2,z3,z4,z5,z6,z566])],[(0,[z0,z2,z3,z4,z5,z6,z567]),(0,[z0,z2,z568,z3,z4,z5,z6]),(0,[z0,z2,z569,z3,z4,z5,z6]),(0,[z0,z570,z2,z3,z4,z5,z6])],[(0,[z571,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z572,z6]),(0,[z0,z573,z2,z3,z4,z5,z6]),(0,[z0,z574,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z575,z4,z5,z6]),(0,[z0,z576,z2,z3,z4,z5,z6]),(0,[z0,z577,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z148,z6]),(1,[z0,z2,z3,z4,z5,z21]),(0,[z0,z2,z3,z4,z5,z6,z578])],[(0,[z207,z0,z2,z3,z4,z5,z6]),(0,[z47,z0,z278,z2,z3,z5,z6]),(1,[z0,z2,z3,z78,z4,z6]),(0,[z0,z2,z3,z4,z579,z5,z6]),(0,[z580,z0,z2,z3,z4,z5,z6])],[(0,[z581,z0,z2,z3,z4,z5,z6]),(0,[z36,z0,z2,z3,z4,z5,z209]),(0,[z0,z96,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z77,z110,z5,z6]),(0,[z0,z2,z3,z4,z5,z582,z6])],[(0,[z70,z0,z278,z2,z3,z5,z6]),(0,[z73,z0,z2,z3,z4,z18,z6]),(0,[z0,z2,z3,z4,z5,z583,z6]),(0,[z0,z2,z3,z4,z5,z584,z6]),(0,[z0,z2,z3,z4,z5,z585,z6])],[(0,[z0,z2,z3,z4,z5,z586,z6]),(0,[z0,z587,z2,z3,z4,z5,z6]),(0,[z0,z76,z65,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z588,z5,z6])]],
   [[],[(0,[z0,z28,z2,z3,z4,z404,z6]),(1,[z0,z115,z154,z4,z5,z6]),(0,[z0,z589,z2,z3,z4,z5,z6]),(1,[z0,z159,z2,z3,z4,z68])],[(1,[z0,z2,z3,z4,z5,z49]),(0,[z0,z2,z590,z3,z4,z5,z6]),(0,[z0,z2,z66,z292,z4,z5,z6]),(0,[z0,z2,z3,z4,z591,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z68])],[(0,[z147,z0,z52,z3,z4,z5,z6]),(1,[z0,z2,z317,z3,z5,z6]),(0,[z0,z2,z3,z4,z592,z5,z6]),(0,[z73,z0,z2,z3,z4,z172,z6]),(0,[z0,z2,z3,z593,z4,z5,z6]),(0,[z9,z0,z2,z3,z515,z5,z6]),(0,[z0,z87,z2,z4,z5,z44,z6]),(0,[z0,z65,z2,z3,z4,z5,z6]),(1,[z0,z313,z2,z3,z10,z6]),(0,[z0,z2,z3,z20,z4,z10,z6]),(0,[z0,z2,z3,z4,z594,z5,z6])],[(0,[z0,z2,z3,z595,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z596]),(0,[z0,z2,z3,z4,z136,z6,z192]),(1,[z0,z141,z3,z4,z84,z6]),(0,[z597,z0,z2,z3,z4,z5,z6]),(0,[z0,z65,z2,z3,z4,z591,z6]),(1,[z0,z2,z3,z4,z5,z94])],[(0,[z103,z0,z96,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z598,z5,z6]),(0,[z0,z2,z3,z599,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z600,z6]),(0,[z0,z2,z3,z4,z601,z5,z6]),(0,[z0,z159,z2,z3,z4,z6,z68]),(1,[z0,z2,z329,z4,z5,z6])],[(0,[z9,z0,z28,z3,z4,z5,z6])],[(0,[z0,z2,z3,z602,z4,z5,z6]),(0,[z2,z3,z268,z4,z48,z5,z6]),(1,[z0,z272,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z603,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z604])]],
   [[(0,[z0,z2,z3,z4,z605,z5,z6]),(0,[z0,z2,z3,z4,z606,z5,z6]),(0,[z607,z0,z2,z3,z4,z5,z6])],[(0,[z608,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z609,z6])],[(0,[z610,z0,z2,z3,z4,z5,z6])],[(1,[z0,z2,z134,z4,z5,z6]),(1,[z0,z2,z544,z4,z5,z6])],[(0,[z0,z611,z2,z3,z4,z5,z6]),(0,[z612,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z185,z5,z232]),(0,[z0,z2,z3,z4,z172,z5,z188]),(0,[z0,z2,z3,z4,z5,z613,z6]),(1,[z0,z2,z3,z4,z328,z6])],[(0,[z0,z2,z614,z3,z4,z5,z6]),(1,[z0,z83,z3,z4,z185,z6]),(0,[z0,z2,z3,z4,z615,z5,z6]),(0,[z0,z2,z66,z3,z4,z172,z6])],[(0,[z0,z64,z2,z52,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z5,z6]),(1,[z0,z2,z468,z4,z5,z6]),(0,[z0,z2,z3,z4,z128,z5,z6])],[(0,[z88,z103,z2,z3,z4,z5,z6]),(0,[z0,z616,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z617,z5,z6]),(0,[z0,z2,z3,z618,z4,z5,z6]),(0,[z0,z619,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z426,z6]),(0,[z0,z2,z3,z299,z4,z5,z6]),(0,[z620,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z621,z5,z6])]],
   [[(0,[z0,z2,z3,z268,z4,z5,z6]),(0,[z36,z0,z160,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z144,z5,z6]),(0,[z0,z622,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z316,z5,z6]),(0,[z0,z65,z2,z3,z4,z5,z15]),(0,[z0,z2,z3,z4,z5,z406,z6])],[(0,[z0,z2,z3,z3,z4,z5,z6]),(0,[z623,z0,z2,z3,z4,z5,z6]),(0,[z0,z115,z2,z3,z4,z5,z6]),(0,[z0,z2,z624,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z625,z5,z6]),(0,[z0,z159,z2,z3,z4,z5,z6])],[(0,[z0,z2,z2,z3,z4,z5,z6]),(0,[z0,z2,z626,z3,z4,z5,z6]),(0,[z627,z0,z2,z3,z4,z5,z6]),(0,[z0,z278,z2,z3,z5,z10,z6]),(0,[z0,z2,z3,z5,z67,z6,z16]),(0,[z0,z2,z3,z77,z4,z5,z67])],[(0,[z0,z89,z2,z3,z4,z5,z27]),(0,[z0,z313,z2,z164,z4,z5,z6]),(0,[z0,z313,z2,z3,z5,z10,z6])],[(0,[z628,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z629]),(0,[z88,z0,z96,z2,z3,z4,z5]),(0,[z0,z2,z3,z630,z4,z5,z6]),(0,[z0,z89,z2,z3,z4,z5,z33]),(0,[z0,z65,z2,z3,z77,z4,z5])],[(0,[z47,z0,z2,z3,z268,z5,z6]),(0,[z0,z2,z3,z4,z5,z631,z6]),(0,[z0,z2,z3,z4,z632,z5,z6])],[(0,[z633,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z66,z208,z4,z5,z6]),(0,[z0,z2,z634,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z172,z5,z6])],[(1,[z0,z51,z2,z3,z4,z5]),(0,[z0,z635,z2,z3,z4,z5,z6]),(0,[z70,z0,z2,z3,z268,z5,z6]),(0,[z0,z2,z3,z636,z4,z5,z6]),(0,[z637,z0,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z638,z5,z6]),(0,[z0,z159,z2,z3,z4,z5,z33]),(0,[z0,z2,z329,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z639,z6]),(0,[z0,z2,z3,z4,z5,z6,z26]),(0,[z0,z2,z3,z4,z640,z5,z6]),(0,[z0,z2,z3,z641,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z10,z6])],[(0,[z101,z0,z2,z3,z4,z5,z6]),(0,[z642,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z643]),(0,[z0,z2,z3,z4,z5,z644,z6]),(0,[z0,z645,z2,z3,z4,z5,z6])],[(0,[z0,z58,z2,z3,z4,z131,z6])],[(0,[z646,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z292,z3,z299,z5,z6])],[(0,[z647,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z648,z4,z5,z6]),(1,[z0,z2,z3,z4,z144,z6]),(1,[z0,z2,z3,z4,z506,z6]),(0,[z649,z0,z2,z3,z4,z5,z6])],[],[(0,[z147,z0,z225,z3,z4,z5,z6]),(0,[z0,z2,z650,z3,z4,z5,z6]),(0,[z0,z651,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z652,z5,z6]),(0,[z0,z2,z653,z3,z4,z5,z6]),(0,[z0,z278,z3,z82,z4,z5,z6])],[(0,[z0,z2,z168,z3,z4,z5,z173]),(0,[z0,z654,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z655]),(0,[z0,z656,z2,z3,z4,z5,z6]),(0,[z103,z0,z205,z3,z4,z5,z6]),(0,[z0,z657,z2,z3,z4,z5,z6]),(0,[z0,z2,z168,z292,z4,z5,z6])],[(1,[z0,z2,z3,z4,z5,z227]),(0,[z0,z2,z3,z4,z5,z658,z6])],[(0,[z0,z659,z2,z3,z4,z5,z6])],[(0,[z0,z660,z2,z3,z4,z5,z6])],[(0,[z661,z0,z2,z3,z4,z5,z6]),(0,[z73,z2,z3,z4,z17,z5,z6]),(0,[z0,z662,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z663,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z664,z6]),(0,[z0,z2,z292,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z5,z188])],[(0,[z665,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z5,z190]),(0,[z666,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z667,z6]),(0,[z0,z2,z3,z4,z5,z97,z136]),(0,[z668,z0,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z669,z5,z6]),(0,[z73,z0,z2,z3,z4,z32,z6]),(0,[z0,z670,z2,z3,z4,z5,z6]),(0,[z0,z671,z2,z3,z4,z5,z6]),(0,[z0,z76,z2,z3,z5,z6,z16])],[(0,[z0,z413,z2,z3,z4,z5,z6]),(0,[z0,z28,z2,z3,z4,z506,z6]),(0,[z0,z76,z2,z544,z4,z5,z6])],[(0,[z672,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z673]),(0,[z674,z0,z2,z3,z4,z5,z6]),(0,[z675,z0,z2,z3,z4,z5,z6]),(0,[z0,z76,z2,z3,z4,z469,z6]),(0,[z0,z76,z2,z3,z4,z328,z6])],[(0,[z0,z2,z4,z185,z5,z93,z6]),(0,[z0,z2,z3,z4,z5,z6,z676])],[(0,[z0,z2,z3,z4,z5,z6,z677]),(0,[z0,z678,z2,z3,z4,z5,z6]),(0,[z0,z83,z3,z4,z185,z5,z6]),(0,[z0,z2,z3,z4,z5,z227,z6]),(0,[z0,z2,z3,z4,z5,z679,z6])],[(0,[z0,z2,z680,z3,z4,z5,z6]),(0,[z681,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z93,z6])],[(0,[z0,z2,z3,z682,z4,z5,z6])],[(0,[z683,z0,z2,z3,z4,z5,z6]),(0,[z684,z0,z2,z3,z4,z5,z6]),(0,[z0,z413,z2,z3,z4,z48,z6]),(0,[z0,z2,z3,z685,z4,z5,z6])]],
   [[(1,[z0,z2,z3,z4,z5,z6]),(0,[z207,z0,z2,z22,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z686]),(0,[z0,z2,z3,z687,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z688]),(0,[z0,z2,z3,z4,z5,z97,z26]),(0,[z0,z2,z3,z4,z44,z6,z68]),(0,[z0,z2,z4,z5,z15,z6,z173])],[(0,[z0,z2,z3,z4,z5,z689,z6]),(0,[z0,z2,z208,z4,z5,z44,z6]),(0,[z0,z690,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z691]),(0,[z0,z692,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z591,z6])],[(0,[z0,z388,z2,z3,z4,z5,z6]),(0,[z693,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z5,z232]),(0,[z694,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z468,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z33,z67])],[(0,[z695,z0,z2,z3,z4,z5,z6])],[(0,[z36,z0,z2,z3,z4,z44,z6]),(1,[z103,z2,z3,z4,z5,z26]),(0,[z0,z2,z3,z696,z4,z5,z6]),(1,[z9,z0,z3,z515,z5,z6]),(0,[z0,z2,z3,z697,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z698])],[(0,[z0,z699,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z700]),(0,[z0,z701,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z702,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z703])],[(0,[z0,z704,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z705,z6]),(0,[z0,z706,z2,z3,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z440,z52,z3,z4,z5,z6]),(0,[z0,z2,z3,z707,z5,z6]),(0,[z0,z170,z134,z4,z5,z6]),(0,[z0,z478,z2,z3,z5,z16])],[(0,[z0,z708,z2,z3,z4,z6]),(0,[z0,z83,z3,z185,z330,z6])],[(0,[z0,z280,z2,z317,z5,z6]),(0,[z0,z2,z3,z4,z709,z6]),(0,[z649,z2,z3,z48,z5,z6]),(0,[z710,z2,z3,z4,z5,z6]),(0,[z0,z75,z2,z168,z4,z5])],[(0,[z0,z2,z3,z4,z711,z6]),(0,[z0,z2,z3,z4,z712,z6]),(0,[z0,z75,z2,z4,z5,z44]),(0,[z0,z2,z3,z5,z713,z6]),(0,[z0,z2,z3,z128,z713,z6])],[(0,[z0,z2,z3,z4,z5,z714]),(0,[z0,z87,z2,z4,z715,z6]),(0,[z0,z2,z3,z77,z224,z5]),(0,[z0,z2,z168,z4,z588,z5])],[(0,[z0,z2,z134,z4,z32,z6]),(0,[z0,z2,z3,z130,z5,z209]),(1,[z0,z2,z4,z5,z716]),(0,[z0,z2,z4,z5,z716,z173]),(0,[z0,z65,z2,z4,z5,z221]),(0,[z0,z2,z3,z5,z717,z16])],[(0,[z0,z51,z2,z3,z4,z5]),(0,[z9,z0,z3,z718,z5,z6]),(0,[z0,z2,z329,z4,z32,z33])],[(0,[z0,z2,z3,z4,z719,z6]),(0,[z0,z28,z720,z4,z5,z6]),(0,[z0,z2,z3,z5,z330,z232])]],
   [[(0,[z207,z2,z721,z4,z5,z6]),(0,[z0,z58,z2,z110,z59,z6])],[(0,[z0,z722,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z23,z723]),(0,[z0,z2,z724,z4,z5,z6]),(0,[z0,z2,z725,z4,z5,z6])],[(0,[z0,z2,z3,z4,z6,z726]),(0,[z0,z2,z3,z150,z5,z6])],[(0,[z0,z727,z3,z4,z5,z6]),(0,[z0,z83,z40,z4,z185,z6]),(0,[z0,z119,z3,z4,z185,z6]),(0,[z0,z450,z2,z110,z5,z6])],[(0,[z0,z64,z280,z2,z4,z6]),(0,[z0,z728,z3,z4,z5,z6]),(0,[z47,z2,z3,z729,z5,z6]),(0,[z0,z2,z3,z730,z5,z6])],[],[(0,[z0,z2,z3,z4,z731,z6]),(0,[z0,z76,z2,z3,z5,z16])],[(0,[z0,z732,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z733])]],
   [[(0,[z147,z129,z52,z3,z4,z6]),(0,[z0,z734,z3,z4,z5,z6]),(0,[z735,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z736,z6]),(0,[z0,z3,z720,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z737])],[(0,[z0,z2,z4,z5,z738,z6]),(0,[z0,z2,z4,z739,z5,z6]),(0,[z0,z3,z4,z155,z152,z5])],[(0,[z2,z3,z4,z5,z740,z6]),(0,[z668,z2,z3,z4,z5,z136]),(0,[z0,z2,z544,z4,z5,z16]),(0,[z0,z2,z3,z4,z603,z33])],[(0,[z0,z2,z3,z4,z6,z741]),(0,[z0,z2,z3,z4,z5,z742]),(0,[z0,z2,z743,z4,z5,z6]),(0,[z0,z2,z3,z4,z131,z298]),(0,[z0,z2,z3,z285,z128,z6])],[(0,[z212,z147,z52,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z744]),(0,[z0,z2,z40,z5,z330,z6]),(0,[z0,z2,z3,z4,z745,z6])],[(0,[z2,z721,z208,z4,z5,z6]),(0,[z0,z3,z718,z515,z5,z6]),(0,[z0,z2,z3,z4,z5,z188]),(0,[z0,z2,z3,z4,z746,z6])],[(0,[z0,z2,z3,z4,z5,z747]),(0,[z36,z2,z3,z130,z18,z6]),(0,[z0,z456,z2,z4,z44,z6])],[(0,[z0,z2,z3,z748,z5,z6]),(0,[z207,z2,z208,z4,z5,z6]),(0,[z749,z0,z2,z3,z4,z6]),(0,[z0,z3,z4,z718,z5,z6]),(0,[z0,z2,z4,z5,z15,z716])]],
   [[(0,[z0,z2,z3,z4,z5,z750]),(0,[z0,z160,z3,z130,z5,z6]),(0,[z0,z2,z3,z130,z32,z6]),(0,[z0,z2,z3,z4,z5,z751]),(0,[z0,z2,z4,z341,z44,z6]),(0,[z0,z76,z2,z3,z316,z5])],[(0,[z0,z2,z151,z4,z44,z6]),(0,[z0,z2,z4,z5,z752,z6]),(0,[z0,z2,z753,z4,z5,z6]),(1,[z0,z2,z3,z5,z717])],[(0,[z0,z2,z3,z4,z5,z754]),(0,[z212,z0,z2,z3,z5,z6]),(0,[z0,z64,z2,z317,z3,z6]),(0,[z493,z2,z208,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z755]),(0,[z0,z2,z3,z756,z5,z6]),(0,[z0,z2,z3,z4,z172,z49]),(0,[z0,z2,z3,z5,z757,z6]),(0,[z0,z2,z3,z4,z32,z357])],[(0,[z0,z2,z3,z4,z758,z6]),(0,[z0,z2,z3,z4,z5,z759]),(0,[z0,z2,z4,z144,z752,z6]),(0,[z0,z2,z40,z4,z506,z6]),(0,[z0,z2,z3,z4,z760,z6]),(0,[z0,z2,z3,z761,z5,z6]),(1,[z0,z2,z316,z5,z173])],[(0,[z0,z2,z3,z4,z5,z762]),(0,[z0,z3,z4,z5,z6,z763]),(0,[z0,z2,z3,z316,z5,z173])],[(0,[z0,z2,z3,z764,z4,z6]),(0,[z0,z117,z2,z4,z44,z6]),(0,[z765,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z265,z68]),(0,[z0,z2,z4,z32,z406,z33])],[(0,[z0,z2,z3,z4,z766,z6]),(0,[z0,z2,z3,z4,z5,z767]),(0,[z0,z115,z720,z4,z5,z6]),(0,[z768,z2,z3,z4,z5,z6]),(0,[z0,z75,z2,z3,z4,z769]),(0,[z0,z2,z770,z3,z4,z5])],[(0,[z0,z2,z3,z729,z5,z6]),(0,[z0,z2,z3,z150,z5,z49]),(0,[z0,z2,z356,z5,z93,z6]),(0,[z0,z2,z66,z4,z591,z6]),(0,[z0,z2,z332,z4,z172,z6])]],
   [[(0,[z0,z2,z3,z4,z771,z6]),(0,[z0,z2,z4,z5,z772,z6])],[(0,[z0,z51,z280,z2,z4,z5]),(0,[z0,z773,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z232]),(0,[z0,z65,z2,z544,z4,z5])],[(0,[z0,z160,z3,z4,z44,z6]),(0,[z0,z2,z774,z4,z5,z6]),(0,[z0,z2,z775,z4,z5,z6]),(0,[z0,z776,z3,z4,z5,z6]),(0,[z0,z777,z3,z4,z5,z6])],[(0,[z47,z662,z2,z3,z5,z6]),(0,[z0,z413,z2,z778,z4,z6]),(0,[z103,z2,z3,z4,z5,z26]),(0,[z0,z58,z2,z110,z131,z6])],[(0,[z0,z2,z168,z316,z5,z6])],[(0,[z0,z170,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z779,z6])],[(0,[z36,z589,z2,z3,z4,z6]),(0,[z0,z780,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z781,z6]),(0,[z0,z2,z3,z4,z782,z6]),(0,[z0,z2,z3,z99,z5,z6])],[(0,[z0,z2,z783,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z784,z6]),(0,[z70,z2,z3,z729,z5,z6]),(0,[z0,z785,z2,z4,z5,z6])],[(0,[z0,z2,z786,z4,z5,z6]),(0,[z36,z0,z2,z3,z4,z188]),(0,[z0,z2,z66,z4,z172,z265])],[(0,[z0,z2,z3,z4,z5,z787]),(0,[z0,z2,z3,z788,z5,z6]),(0,[z0,z2,z3,z4,z5,z789]),(0,[z0,z2,z778,z4,z5,z6]),(0,[z73,z0,z2,z3,z4,z21]),(0,[z2,z3,z4,z5,z790,z6]),(0,[z0,z2,z3,z5,z6,z717]),(0,[z0,z2,z3,z5,z67,z717])],[(0,[z0,z2,z292,z163,z5,z6]),(0,[z0,z2,z544,z4,z5,z67])],[(0,[z559,z2,z22,z4,z5,z6]),(0,[z0,z2,z3,z4,z791,z6]),(0,[z0,z2,z792,z4,z5,z6]),(0,[z0,z2,z3,z4,z469,z67])],[(0,[z0,z115,z568,z4,z5,z6]),(0,[z0,z154,z4,z484,z5,z6]),(0,[z0,z2,z4,z5,z44,z265]),(0,[z0,z508,z2,z3,z10,z6]),(0,[z0,z76,z2,z3,z328,z16])],[(0,[z0,z2,z3,z4,z793,z6]),(0,[z0,z83,z160,z3,z4,z6]),(0,[z103,z521,z2,z3,z4,z5]),(0,[z0,z2,z40,z4,z5,z6]),(0,[z0,z75,z2,z4,z5,z173])],[]],
   [[(0,[z0,z13,z129,z2,z3,z4]),(0,[z0,z65,z2,z3,z4,z469])],[(0,[z0,z2,z3,z4,z209,z68])],[(0,[z0,z129,z2,z3,z4,z6]),(0,[z0,z2,z3,z20,z130,z6]),(0,[z0,z2,z3,z4,z5,z794]),(0,[z0,z2,z3,z5,z795,z6])],[(0,[z0,z388,z13,z2,z4,z5]),(0,[z0,z2,z796,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z298])],[(0,[z0,z2,z3,z4,z5,z797])],[(0,[z147,z388,z52,z4,z5,z6]),(0,[z212,z0,z280,z2,z5,z6]),(0,[z0,z2,z134,z4,z5,z209]),(0,[z0,z2,z3,z4,z6,z192]),(0,[z0,z89,z3,z4,z5,z797]),(0,[z0,z2,z3,z4,z798,z6])],[(0,[z73,z2,z3,z422,z4,z6]),(0,[z0,z58,z2,z110,z5,z227])],[(0,[z0,z2,z3,z4,z799,z6]),(0,[z0,z83,z4,z185,z93,z6])]],
   [[(1,[z800,z3,z4,z5,z6]),(0,[z0,z2,z3,z718,z5,z6])],[(0,[z0,z242,z2,z4,z44,z6])],[(0,[z147,z800,z3,z4,z5,z6]),(0,[z147,z317,z52,z3,z5,z6]),(0,[z0,z2,z3,z4,z23,z6]),(0,[z0,z2,z801,z4,z5,z6]),(0,[z0,z802,z2,z3,z4,z5]),(0,[z0,z803,z2,z3,z4,z5]),(0,[z0,z804,z3,z4,z5,z6]),(0,[z0,z2,z3,z544,z5,z16])],[],[(0,[z0,z2,z3,z4,z6,z805]),(0,[z0,z2,z3,z130,z44,z6]),(0,[z0,z96,z3,z4,z5,z97]),(0,[z0,z3,z4,z5,z806,z6])],[(0,[z0,z2,z3,z4,z5,z807]),(0,[z0,z313,z2,z3,z130,z6]),(0,[z36,z2,z3,z4,z18,z49]),(0,[z0,z2,z4,z5,z93,z232]),(0,[z0,z313,z2,z468,z10,z6])],[(0,[z212,z0,z13,z2,z3,z5]),(0,[z0,z808,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z809,z6]),(0,[z0,z2,z810,z4,z5,z6]),(0,[z2,z3,z4,z5,z811,z6]),(0,[z88,z701,z2,z3,z4,z5])],[(0,[z0,z2,z3,z4,z812,z6]),(0,[z0,z160,z3,z4,z5,z49]),(0,[z0,z2,z813,z4,z5,z6]),(0,[z0,z2,z3,z356,z5,z426]),(0,[z0,z2,z66,z4,z715,z6])]],
   [[(0,[z0,z96,z3,z4,z5,z420]),(0,[z101,z2,z22,z4,z5,z6]),(0,[z0,z3,z4,z5,z6,z814])],[(0,[z0,z2,z3,z4,z5,z815]),(0,[z0,z129,z3,z4,z84,z6]),(0,[z0,z2,z3,z4,z816,z6]),(0,[z0,z2,z3,z817,z5,z6]),(0,[z36,z0,z2,z3,z4,z21])],[(0,[z147,z280,z52,z4,z5,z6]),(0,[z0,z2,z721,z4,z5,z6])],[(0,[z0,z3,z4,z818,z5,z6]),(0,[z0,z3,z4,z5,z819,z6]),(0,[z0,z58,z2,z110,z5,z6])],[(0,[z0,z64,z51,z2,z3,z4]),(0,[z0,z2,z3,z4,z5,z820]),(0,[z0,z2,z821,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z822])],[(0,[z0,z2,z3,z823,z5,z6]),(0,[z0,z2,z102,z4,z5,z6]),(0,[z2,z3,z729,z48,z5,z6]),(0,[z0,z2,z824,z4,z5,z6]),(0,[z0,z825,z2,z4,z5,z6]),(0,[z0,z826,z3,z4,z5,z6])],[(0,[z36,z2,z134,z4,z18,z6]),(0,[z88,z2,z3,z4,z5,z811]),(0,[z0,z65,z2,z316,z5,z173])],[(0,[z0,z2,z3,z4,z144,z209]),(0,[z0,z2,z3,z4,z819,z6]),(0,[z0,z2,z164,z4,z5,z6]),(0,[z0,z2,z3,z4,z827,z6])]],
   [[(0,[z0,z828,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z829]),(0,[z0,z413,z2,z3,z4,z830]),(0,[z0,z160,z134,z4,z5,z6]),(0,[z0,z448,z2,z3,z5,z16])],[(0,[z0,z831,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z740,z6]),(0,[z0,z2,z3,z4,z5,z716]),(0,[z0,z2,z3,z77,z5,z67])],[(0,[z0,z13,z64,z2,z3,z4]),(0,[z73,z359,z2,z3,z4,z6]),(0,[z0,z141,z3,z4,z819,z6]),(0,[z0,z2,z3,z4,z5,z832])],[(0,[z0,z388,z51,z2,z4,z5]),(0,[z0,z2,z3,z20,z424,z6]),(0,[z0,z28,z284,z4,z404,z6])],[(0,[z122,z225,z3,z4,z5,z6])],[(0,[z0,z129,z280,z2,z4,z6]),(0,[z0,z2,z3,z4,z5,z833]),(0,[z101,z180,z2,z4,z5,z6]),(0,[z0,z65,z2,z4,z44,z68])],[(0,[z0,z834,z2,z3,z4,z6]),(0,[z0,z2,z835,z4,z5,z6]),(0,[z0,z2,z66,z4,z506,z6]),(0,[z0,z2,z3,z4,z836,z6]),(0,[z0,z2,z3,z4,z155,z5]),(0,[z0,z2,z110,z5,z173,z16]),(0,[z0,z2,z3,z316,z279,z6])],[(0,[z0,z2,z3,z837,z5,z6]),(0,[z0,z2,z838,z4,z5,z6]),(0,[z0,z2,z3,z4,z274,z33]),(0,[z839,z0,z2,z3,z4,z6]),(0,[z0,z2,z840,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z841,z6])],[(0,[z0,z2,z3,z842,z5,z6]),(0,[z2,z3,z721,z4,z5,z6]),(0,[z0,z843,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z844]),(0,[z0,z416,z3,z4,z84,z6]),(0,[z0,z89,z3,z4,z5,z531]),(0,[z0,z2,z168,z4,z5,z15])],[(0,[z0,z2,z3,z4,z845,z6]),(0,[z846,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z847,z5,z6]),(0,[z0,z170,z3,z150,z5,z6]),(0,[z0,z2,z3,z848,z5,z6]),(0,[z0,z2,z849,z4,z5,z6]),(0,[z0,z2,z3,z4,z850,z6])],[(0,[z0,z2,z3,z4,z851,z6]),(0,[z0,z852,z2,z3,z4,z6]),(1,[z0,z2,z3,z713,z6])],[(0,[z0,z2,z3,z4,z853,z6]),(0,[z0,z854,z2,z4,z5,z6]),(0,[z0,z2,z855,z4,z5,z6]),(0,[z0,z2,z3,z4,z856,z6]),(0,[z73,z0,z2,z3,z4,z188]),(0,[z0,z2,z3,z4,z857,z6]),(0,[z0,z2,z164,z4,z5,z21])],[(0,[z212,z0,z51,z2,z3,z5]),(0,[z0,z2,z3,z5,z858,z6]),(0,[z0,z182,z3,z4,z5,z6]),(0,[z0,z2,z3,z77,z5,z410])],[(0,[z0,z2,z3,z4,z859,z6]),(0,[z0,z2,z3,z4,z860,z6]),(0,[z0,z2,z4,z5,z449,z15])]],
   [[(0,[z0,z2,z861,z4,z5,z6]),(0,[z36,z2,z3,z4,z594,z6])],[(0,[z0,z205,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z862]),(0,[z0,z2,z4,z506,z44,z6])],[(0,[z0,z2,z3,z4,z5,z209]),(0,[z0,z2,z102,z4,z5,z49]),(0,[z0,z2,z3,z4,z572,z68]),(0,[z73,z2,z3,z4,z740,z6]),(0,[z88,z2,z3,z4,z5,z136]),(0,[z351,z2,z3,z4,z5,z26])],[(0,[z0,z129,z2,z317,z3,z6]),(0,[z0,z2,z3,z863,z5,z6])],[(0,[z800,z2,z3,z4,z5,z6]),(0,[z0,z864,z3,z4,z5,z6]),(0,[z0,z323,z2,z3,z4,z68])],[(0,[z103,z205,z3,z4,z5,z26]),(0,[z0,z75,z2,z66,z4,z5])],[(0,[z0,z865,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z769,z6]),(0,[z0,z2,z168,z4,z5,z658]),(0,[z0,z2,z164,z4,z5,z94])],[(0,[z0,z866,z3,z4,z5,z6]),(0,[z0,z2,z168,z544,z4,z5])]],
   [[(1,[z2,z3,z729,z5,z6]),(0,[z867,z0,z2,z3,z5,z6]),(0,[z0,z657,z3,z4,z5,z27]),(0,[z0,z154,z720,z4,z5,z6]),(0,[z0,z2,z3,z868,z5,z6]),(0,[z0,z2,z329,z4,z172,z6])],[(0,[z0,z2,z3,z869,z5,z6]),(0,[z0,z2,z3,z5,z870,z6]),(0,[z0,z413,z2,z3,z20,z6]),(0,[z0,z2,z3,z77,z5,z717])],[(0,[z0,z2,z3,z871,z5,z6]),(0,[z0,z2,z872,z4,z5,z6]),(0,[z0,z413,z2,z3,z4,z6]),(0,[z0,z2,z134,z130,z5,z6]),(0,[z0,z3,z4,z5,z797,z27]),(0,[z0,z873,z3,z4,z5,z6])],[],[(0,[z0,z280,z2,z4,z5,z6]),(0,[z0,z874,z2,z3,z4,z6]),(0,[z0,z2,z4,z5,z875,z6])],[(0,[z0,z2,z3,z4,z5,z876]),(0,[z0,z2,z3,z4,z6,z877]),(0,[z0,z2,z4,z5,z6,z716])],[(0,[z0,z2,z3,z878,z5,z6]),(0,[z0,z65,z2,z4,z5,z173])],[(0,[z418,z52,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z879,z6]),(0,[z73,z0,z2,z468,z4,z6]),(0,[z0,z557,z2,z4,z44,z6]),(0,[z0,z2,z3,z4,z5,z880]),(0,[z0,z65,z2,z4,z591,z173])]],
   [[(0,[z0,z2,z4,z5,z881,z6]),(0,[z0,z2,z3,z4,z882,z6]),(0,[z0,z2,z3,z4,z5,z811]),(0,[z0,z2,z3,z4,z5,z717])],[(0,[z0,z2,z3,z4,z5,z883])],[(0,[z147,z13,z52,z3,z4,z5]),(0,[z73,z0,z2,z4,z406,z6]),(0,[z0,z2,z3,z99,z591,z6])],[(0,[z0,z413,z2,z3,z10,z6]),(0,[z36,z2,z3,z4,z18,z6]),(0,[z0,z3,z4,z152,z5,z6]),(0,[z0,z2,z3,z4,z5,z884]),(0,[z885,z2,z3,z4,z5,z6]),(0,[z0,z83,z3,z356,z185,z6])],[(0,[z0,z2,z3,z299,z5,z298])],[(0,[z0,z160,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z886,z6])],[(0,[z0,z2,z3,z4,z5,z887]),(0,[z0,z3,z4,z819,z84,z6]),(0,[z0,z182,z75,z3,z4,z5]),(0,[z0,z2,z3,z4,z279,z6])],[(0,[z0,z2,z3,z4,z888,z6])]],
   [[(0,[z70,z2,z3,z268,z5,z6]),(0,[z0,z2,z3,z4,z6,z889])],[(0,[z36,z2,z3,z4,z740,z6]),(0,[z0,z278,z3,z82,z5,z6]),(0,[z0,z2,z890,z4,z5,z6]),(0,[z0,z2,z4,z558,z44,z6]),(0,[z0,z159,z2,z3,z4,z891])],[(0,[z0,z2,z3,z4,z5,z892]),(0,[z0,z893,z2,z3,z4,z5]),(0,[z0,z83,z520,z3,z4,z6]),(0,[z0,z2,z4,z110,z5,z298]),(0,[z0,z182,z58,z110,z5,z6]),(0,[z0,z2,z299,z739,z5,z6])],[(0,[z0,z2,z102,z150,z5,z6]),(0,[z0,z2,z40,z4,z5,z232]),(0,[z0,z2,z3,z5,z330,z426]),(1,[z0,z2,z739,z5,z6]),(0,[z0,z65,z2,z4,z5,z716])],[(0,[z0,z52,z3,z4,z5,z190]),(0,[z894,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z895,z6]),(0,[z0,z2,z3,z4,z5,z891])],[(0,[z0,z2,z3,z4,z6,z896]),(0,[z0,z2,z3,z897,z5,z6]),(0,[z0,z2,z292,z299,z5,z6]),(0,[z0,z450,z2,z3,z5,z16])],[(0,[z0,z13,z3,z4,z5,z27]),(0,[z0,z2,z3,z4,z5,z898]),(0,[z225,z800,z3,z4,z5,z6]),(0,[z0,z899,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z900]),(0,[z0,z2,z3,z4,z901,z6])]],
   [[(0,[z0,z2,z3,z713,z10,z6])],[(0,[z147,z52,z3,z4,z5,z148]),(0,[z0,z2,z3,z4,z902,z6])],[(0,[z0,z2,z3,z903,z4,z5])],[(0,[z0,z2,z3,z4,z904,z6]),(0,[z0,z2,z3,z130,z6,z68]),(0,[z0,z2,z3,z4,z5,z265])],[(0,[z0,z2,z3,z905,z5,z6]),(0,[z0,z2,z3,z4,z5,z906]),(0,[z0,z2,z4,z5,z6,z907]),(1,[z0,z720,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z908]),(0,[z0,z2,z4,z579,z44,z6]),(0,[z0,z58,z2,z739,z5,z6]),(0,[z0,z2,z739,z110,z5,z6]),(0,[z0,z2,z3,z4,z591,z265])],[(0,[z147,z52,z3,z4,z5,z6]),(0,[z0,z2,z909,z4,z5,z6])],[(0,[z36,z0,z2,z468,z4,z6]),(0,[z2,z3,z4,z5,z136,z811])],[(0,[z0,z129,z160,z3,z4,z6])]],
   [[(0,[z0,z2,z3,z4,z39,z6]),(0,[z0,z910,z3,z4,z5,z6]),(0,[z0,z911,z2,z3,z4,z6]),(0,[z0,z2,z3,z316,z5,z33])],[(0,[z36,z0,z2,z4,z406,z6]),(0,[z0,z96,z3,z4,z5,z604]),(0,[z0,z2,z4,z715,z44,z6])],[(0,[z0,z2,z3,z4,z5,z912]),(0,[z2,z3,z4,z740,z18,z6]),(0,[z0,z3,z4,z5,z6,z913]),(0,[z0,z2,z3,z4,z914,z6]),(0,[z0,z2,z4,z591,z44,z6]),(0,[z0,z76,z2,z3,z5,z717])],[(0,[z0,z2,z3,z4,z5,z915]),(0,[z0,z2,z3,z4,z916,z6]),(0,[z0,z2,z4,z5,z917,z6]),(0,[z0,z2,z92,z4,z469,z6]),(0,[z0,z2,z92,z4,z328,z6])],[(0,[z0,z2,z3,z4,z918,z6])],[(0,[z0,z2,z3,z4,z5,z919]),(0,[z0,z129,z51,z2,z3,z4]),(0,[z0,z182,z3,z4,z155,z5]),(0,[z0,z2,z3,z4,z920,z5])],[(0,[z0,z28,z284,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z921]),(0,[z0,z2,z300,z4,z5,z15]),(0,[z0,z2,z329,z4,z5,z68])],[(0,[z0,z2,z3,z4,z922,z6]),(0,[z0,z2,z3,z130,z5,z6]),(0,[z0,z2,z3,z172,z330,z6])]],
   [[(0,[z2,z3,z4,z729,z5,z6]),(0,[z0,z2,z3,z150,z5,z209])],[(0,[z0,z923,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z924,z6]),(0,[z0,z2,z3,z4,z6,z925])],[(1,[z2,z3,z4,z740,z6]),(0,[z88,z2,z3,z4,z144,z136]),(0,[z0,z83,z3,z4,z819,z6]),(0,[z0,z2,z66,z4,z172,z6]),(0,[z0,z2,z168,z4,z5,z234])],[(0,[z207,z210,z2,z4,z5,z6])],[(0,[z0,z13,z2,z3,z4,z5]),(0,[z9,z0,z166,z3,z5,z6]),(0,[z0,z2,z3,z926,z5,z6]),(0,[z0,z2,z3,z4,z5,z927]),(0,[z0,z2,z3,z928,z5,z6]),(0,[z0,z2,z3,z4,z5,z929])],[(0,[z0,z2,z930,z4,z5,z6]),(0,[z0,z931,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z144,z33]),(0,[z0,z2,z3,z4,z172,z232])],[(0,[z0,z2,z3,z4,z932,z6]),(0,[z0,z170,z102,z4,z5,z6]),(0,[z0,z2,z3,z356,z5,z6]),(0,[z0,z65,z2,z4,z5,z566])],[]],
   [[(0,[z0,z225,z3,z4,z5,z190]),(0,[z0,z2,z3,z4,z5,z933]),(0,[z0,z2,z3,z356,z5,z232]),(0,[z0,z2,z3,z486,z128,z6])],[(1,[z0,z2,z110,z5,z298]),(0,[z0,z2,z3,z316,z5,z68]),(0,[z0,z2,z3,z4,z934,z6]),(0,[z0,z2,z544,z5,z6,z16])],[(0,[z0,z2,z3,z5,z6,z935]),(0,[z0,z2,z3,z4,z5,z936]),(0,[z0,z2,z3,z4,z5,z937]),(0,[z9,z0,z3,z337,z5,z6]),(0,[z0,z3,z4,z5,z6,z797]),(0,[z0,z2,z110,z5,z6,z298])],[(0,[z0,z2,z3,z4,z938,z6]),(0,[z0,z2,z3,z939,z5,z6]),(0,[z0,z2,z3,z940,z5,z6]),(0,[z0,z2,z3,z941,z4,z6]),(0,[z0,z2,z544,z4,z469,z6]),(0,[z0,z2,z544,z4,z328,z6]),(0,[z0,z942,z3,z4,z5,z6])],[(0,[z0,z2,z943,z4,z5,z6]),(0,[z0,z2,z292,z4,z5,z298]),(0,[z0,z2,z3,z4,z59,z227]),(0,[z0,z2,z3,z4,z6,z891])],[(0,[z0,z2,z3,z4,z5,z148]),(0,[z2,z3,z4,z17,z740,z6]),(0,[z0,z2,z3,z4,z944,z6])],[(0,[z0,z2,z3,z4,z945,z6]),(0,[z47,z413,z2,z3,z48,z6]),(0,[z0,z2,z946,z4,z5,z6]),(0,[z0,z272,z3,z4,z5,z136]),(0,[z0,z2,z4,z5,z6,z947])],[(0,[z0,z2,z948,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z949]),(0,[z73,z2,z3,z4,z419,z6])]],
   [[(0,[z0,z182,z66,z4,z5,z6]),(0,[z0,z75,z2,z3,z4,z5]),(0,[z0,z75,z2,z3,z5,z16]),(0,[z0,z75,z2,z3,z77,z5]),(0,[z0,z2,z3,z20,z128,z6]),(0,[z0,z2,z4,z128,z406,z6])],[(0,[z36,z2,z3,z150,z18,z6])],[(0,[z0,z2,z3,z4,z5,z950]),(0,[z0,z388,z2,z4,z5,z6]),(0,[z0,z951,z2,z4,z5,z6]),(0,[z0,z2,z3,z952,z5,z6]),(0,[z0,z2,z40,z4,z172,z6]),(0,[z0,z58,z2,z110,z5,z298])],[(0,[z0,z160,z3,z150,z5,z6]),(0,[z0,z76,z2,z92,z5,z16])],[(0,[z0,z388,z129,z2,z4,z6]),(0,[z0,z953,z3,z4,z5,z6]),(0,[z0,z2,z3,z130,z5,z49]),(0,[z0,z2,z3,z4,z5,z954]),(0,[z0,z2,z3,z4,z346,z68]),(0,[z0,z2,z3,z4,z5,z955]),(0,[z0,z2,z4,z406,z10,z6])],[(0,[z0,z2,z40,z356,z5,z6]),(0,[z0,z2,z4,z110,z59,z6])],[(0,[z0,z2,z956,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z957]),(0,[z101,z2,z22,z4,z23,z6]),(0,[z0,z2,z3,z4,z144,z68]),(0,[z0,z75,z3,z4,z152,z5])],[(0,[z0,z272,z3,z4,z5,z26]),(0,[z0,z65,z2,z4,z5,z459]),(0,[z0,z2,z958,z4,z5,z6])]],
   [[(0,[z0,z89,z3,z4,z5,z27]),(0,[z0,z250,z2,z4,z5,z173])],[(0,[z147,z51,z52,z3,z4,z5]),(0,[z0,z2,z3,z4,z404,z6]),(0,[z0,z2,z5,z93,z330,z6]),(0,[z0,z2,z3,z4,z59,z6])],[(0,[z0,z75,z2,z3,z316,z5]),(0,[z0,z2,z3,z959,z5,z6]),(0,[z0,z76,z2,z544,z5,z16])],[(0,[z0,z2,z102,z4,z23,z6]),(0,[z0,z2,z960,z4,z5,z6]),(0,[z0,z170,z3,z4,z5,z209]),(0,[z0,z2,z3,z4,z5,z961]),(0,[z0,z2,z3,z4,z713,z6]),(0,[z0,z2,z3,z20,z713,z6])],[(0,[z0,z96,z343,z3,z4,z5])],[(0,[z0,z129,z83,z3,z4,z6]),(0,[z0,z962,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z44,z49]),(0,[z36,z2,z3,z4,z18,z209]),(0,[z0,z720,z284,z4,z5,z6]),(0,[z433,z0,z2,z110,z5,z6]),(0,[z0,z2,z3,z4,z128,z21])],[(0,[z0,z13,z96,z3,z4,z5]),(0,[z0,z13,z280,z2,z4,z5]),(0,[z212,z0,z129,z2,z3,z6]),(0,[z0,z2,z3,z4,z963,z6]),(0,[z0,z278,z3,z718,z5,z6]),(0,[z0,z2,z92,z4,z5,z6])]],
   [[(0,[z0,z2,z4,z964,z5,z6]),(0,[z0,z965,z2,z3,z4,z5]),(0,[z0,z2,z3,z78,z4,z6]),(0,[z0,z2,z3,z4,z32,z209])],[(0,[z0,z966,z2,z4,z5,z6]),(1,[z2,z3,z4,z5,z811]),(0,[z0,z3,z4,z5,z97,z797]),(0,[z0,z2,z329,z4,z44,z6])],[(0,[z0,z2,z66,z4,z476,z6])],[(0,[z0,z2,z3,z4,z5,z723]),(0,[z0,z2,z134,z4,z6,z68]),(0,[z0,z2,z3,z4,z5,z967]),(0,[z968,z2,z3,z4,z5,z6]),(0,[z0,z2,z546,z299,z5,z6])],[(0,[z0,z2,z969,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z970]),(0,[z0,z75,z2,z3,z4,z851]),(0,[z0,z2,z3,z4,z5,z971])],[(0,[z0,z972,z3,z4,z5,z6]),(0,[z0,z115,z154,z4,z5,z6]),(0,[z0,z2,z973,z4,z5,z6]),(0,[z0,z83,z3,z4,z185,z426]),(0,[z0,z2,z974,z4,z5,z6]),(0,[z0,z159,z2,z3,z4,z68])],[(0,[z0,z2,z3,z4,z975,z5]),(0,[z0,z413,z2,z3,z4,z976]),(0,[z0,z2,z3,z977,z5,z6]),(0,[z0,z2,z316,z5,z44,z6]),(0,[z0,z313,z2,z3,z713,z6]),(0,[z0,z706,z2,z3,z4,z68])],[(0,[z0,z2,z4,z978,z5,z6]),(0,[z73,z2,z3,z4,z6,z487]),(0,[z0,z2,z3,z4,z131,z227]),(0,[z0,z313,z2,z3,z10,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z979]),(0,[z0,z2,z3,z4,z5,z980]),(0,[z0,z141,z3,z4,z84,z6]),(0,[z0,z65,z2,z99,z5,z173]),(0,[z0,z478,z2,z3,z10,z6]),(0,[z0,z2,z544,z77,z5,z6])],[(0,[z0,z981,z3,z4,z5,z6]),(0,[z0,z2,z102,z4,z172,z6]),(0,[z0,z2,z4,z5,z982,z6]),(0,[z0,z3,z82,z718,z5,z6]),(0,[z0,z2,z168,z4,z5,z716]),(0,[z0,z2,z168,z3,z4,z469])],[(0,[z0,z96,z272,z3,z4,z5]),(0,[z418,z2,z3,z4,z5,z26]),(0,[z0,z2,z3,z4,z983,z6]),(0,[z0,z2,z3,z4,z984,z6]),(0,[z0,z2,z3,z260,z10,z6]),(0,[z0,z2,z3,z4,z591,z68])],[(0,[z0,z272,z3,z4,z5,z6]),(0,[z0,z985,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z986]),(0,[z0,z115,z4,z5,z340,z6]),(0,[z0,z2,z3,z4,z5,z987]),(0,[z0,z2,z4,z5,z988,z6])],[(0,[z0,z2,z3,z4,z989,z6]),(0,[z36,z170,z3,z4,z18,z6]),(0,[z0,z28,z400,z4,z5,z6]),(0,[z0,z58,z152,z110,z5,z6]),(0,[z0,z135,z2,z4,z44,z6])],[(0,[z0,z13,z2,z317,z3,z5]),(0,[z0,z2,z3,z4,z5,z990]),(0,[z101,z2,z721,z4,z5,z6]),(0,[z0,z2,z3,z4,z6,z991]),(0,[z0,z2,z3,z4,z992,z6]),(0,[z993,z2,z3,z4,z5,z6])],[(0,[z0,z388,z64,z2,z4,z6]),(0,[z0,z28,z284,z4,z506,z6]),(0,[z0,z2,z3,z4,z994,z6]),(0,[z0,z2,z3,z4,z5,z995]),(0,[z0,z2,z3,z4,z5,z996])],[(0,[z147,z52,z3,z4,z5,z190]),(0,[z0,z2,z134,z4,z5,z6]),(0,[z0,z2,z3,z4,z23,z862]),(0,[z0,z997,z2,z3,z4,z6]),(0,[z0,z2,z998,z4,z5,z6]),(0,[z0,z2,z999,z4,z5,z6]),(0,[z0,z2,z3,z739,z5,z6]),(0,[z0,z2,z544,z4,z5,z6]),(0,[z0,z2,z1000,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z506,z1001]),(0,[z0,z2,z3,z20,z140,z6]),(0,[z0,z2,z3,z99,z279,z6]),(0,[z0,z2,z3,z4,z328,z6]),(0,[z0,z2,z3,z4,z469,z6]),(0,[z0,z2,z329,z4,z5,z33])],[(0,[z0,z1002,z3,z4,z5,z6]),(0,[z0,z83,z3,z4,z185,z6]),(0,[z0,z2,z168,z77,z110,z5]),(1,[z0,z2,z4,z715,z6]),(0,[z0,z2,z4,z316,z5,z173]),(0,[z0,z2,z468,z4,z128,z6]),(0,[z0,z2,z3,z4,z891,z68])],[(0,[z800,z52,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1003])],[(0,[z0,z2,z316,z5,z6,z173])],[(0,[z0,z1004,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z506,z927]),(0,[z0,z2,z3,z4,z131,z6]),(0,[z0,z2,z3,z316,z5,z6])],[(0,[z0,z2,z66,z4,z5,z265]),(0,[z0,z2,z3,z316,z591,z6]),(0,[z0,z313,z2,z3,z10,z21]),(0,[z0,z1005,z2,z3,z4,z5])],[(0,[z0,z2,z4,z5,z6,z1006]),(0,[z0,z521,z3,z4,z5,z27]),(0,[z0,z2,z3,z4,z5,z1007])],[(0,[z0,z2,z3,z5,z1008,z6]),(0,[z0,z13,z272,z3,z4,z5]),(0,[z0,z2,z66,z4,z23,z6]),(0,[z0,z2,z1009,z4,z5,z6]),(0,[z0,z255,z3,z4,z5,z97]),(0,[z0,z2,z292,z4,z59,z6]),(0,[z0,z3,z4,z5,z1010,z6]),(0,[z0,z2,z4,z172,z715,z6])]],
   [[(0,[z0,z2,z3,z4,z1011,z6]),(0,[z1012,z2,z3,z4,z5,z6])],[(0,[z212,z0,z64,z2,z3,z6]),(0,[z0,z2,z3,z1013,z5,z6]),(0,[z0,z2,z1014,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z830]),(0,[z9,z0,z3,z457,z5,z6]),(0,[z0,z2,z3,z5,z330,z6])],[(0,[z0,z2,z3,z4,z5,z1015]),(0,[z0,z2,z102,z4,z5,z209]),(0,[z103,z2,z3,z4,z5,z811]),(0,[z0,z2,z66,z4,z172,z188]),(0,[z0,z2,z3,z4,z32,z891])],[(0,[z47,z2,z3,z48,z5,z6]),(0,[z0,z81,z2,z3,z4,z68]),(0,[z0,z2,z3,z532,z5,z67])],[(0,[z0,z2,z4,z23,z44,z6]),(0,[z0,z182,z4,z5,z44,z6]),(0,[z0,z2,z3,z4,z1016,z6]),(0,[z0,z2,z468,z4,z10,z6])],[(0,[z0,z1017,z2,z3,z5,z6]),(1,[z2,z721,z4,z5,z6]),(0,[z0,z1018,z3,z4,z5,z6]),(0,[z0,z313,z2,z3,z10,z94])],[(0,[z0,z2,z3,z5,z6,z1019]),(0,[z694,z225,z3,z4,z5,z6]),(0,[z0,z278,z653,z3,z5,z6]),(0,[z0,z1020,z2,z3,z4,z6]),(0,[z0,z2,z1021,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z1022,z6]),(0,[z0,z2,z468,z4,z5,z21])],[(0,[z0,z2,z3,z4,z144,z6]),(0,[z36,z2,z3,z4,z11,z6]),(0,[z0,z2,z3,z4,z506,z6]),(0,[z0,z645,z2,z3,z4,z68]),(0,[z0,z2,z3,z4,z32,z265]),(0,[z0,z2,z3,z316,z5,z15])],[(0,[z0,z2,z3,z4,z5,z1023]),(0,[z0,z65,z2,z4,z5,z698])],[(0,[z0,z2,z3,z4,z5,z1024]),(0,[z0,z28,z69,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1001]),(0,[z0,z2,z3,z1025,z5,z6]),(0,[z0,z2,z3,z4,z5,z1026])],[(0,[z0,z2,z3,z4,z1027,z6]),(0,[z0,z2,z134,z4,z5,z49]),(0,[z0,z2,z3,z1028,z5,z6]),(0,[z0,z2,z3,z4,z1029,z6])],[(0,[z0,z2,z3,z1030,z5,z6]),(0,[z0,z252,z2,z110,z5,z6]),(0,[z0,z1031,z3,z4,z5,z6])],[(0,[z0,z413,z2,z796,z4,z6]),(0,[z0,z2,z720,z4,z5,z6]),(0,[z0,z1032,z2,z3,z4,z6]),(0,[z0,z252,z2,z4,z5,z173]),(0,[z0,z2,z1033,z4,z5,z6])],[(0,[z147,z64,z52,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z227]),(0,[z0,z508,z2,z110,z5,z6])]],
   [[(0,[z0,z1034,z2,z3,z5,z6]),(0,[z0,z170,z3,z130,z5,z6]),(0,[z0,z2,z3,z4,z5,z426]),(0,[z0,z2,z3,z4,z469,z16])],[(0,[z0,z1035,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z128,z188]),(0,[z0,z2,z468,z4,z5,z94])],[(0,[z0,z2,z3,z1036,z5,z6])],[(0,[z0,z2,z3,z4,z5,z190]),(0,[z0,z1037,z3,z4,z5,z6])],[(0,[z36,z2,z102,z4,z18,z6]),(0,[z0,z2,z1038,z4,z5,z6])],[(0,[z556,z2,z3,z4,z5,z136]),(0,[z0,z2,z4,z5,z1039,z6]),(0,[z0,z2,z3,z4,z5,z1040]),(0,[z0,z2,z3,z110,z5,z298]),(0,[z0,z2,z292,z739,z5,z6])],[(0,[z0,z2,z4,z5,z6,z1041]),(0,[z0,z160,z102,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1042]),(0,[z0,z2,z3,z4,z44,z232])],[(0,[z0,z2,z3,z1043,z5,z6]),(0,[z0,z1044,z3,z4,z5,z6]),(0,[z0,z1045,z2,z3,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z1046,z5]),(0,[z0,z2,z3,z4,z1047,z6]),(0,[z0,z28,z495,z4,z5,z6]),(0,[z0,z58,z2,z155,z110,z5])],[(0,[z0,z2,z3,z4,z5,z1048]),(0,[z0,z160,z3,z4,z172,z6]),(0,[z0,z1049,z3,z4,z5,z6]),(0,[z0,z1050,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z1051,z6]),(0,[z0,z2,z3,z4,z1052,z5]),(0,[z0,z1053,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z522,z68])],[(0,[z0,z496,z3,z4,z5,z27])],[(0,[z2,z22,z721,z4,z5,z6]),(0,[z0,z1054,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z1055]),(0,[z0,z87,z2,z4,z44,z6]),(0,[z0,z2,z4,z5,z406,z6])],[(0,[z0,z2,z3,z4,z5,z6]),(0,[z47,z2,z3,z78,z48,z6]),(0,[z70,z2,z55,z3,z5,z6])],[(0,[z0,z2,z4,z5,z1056,z6]),(0,[z0,z2,z3,z4,z591,z6]),(0,[z0,z2,z3,z4,z10,z188]),(0,[z0,z195,z2,z3,z4,z68])],[(0,[z0,z1057,z2,z3,z4,z5]),(0,[z377,z2,z3,z268,z5,z6])],[(0,[z0,z2,z1058,z4,z5,z6]),(0,[z0,z3,z82,z8,z5,z6]),(0,[z0,z2,z40,z4,z5,z426])]],
   [[(0,[z0,z2,z1059,z4,z5,z6]),(0,[z9,z0,z3,z515,z5,z6])],[(0,[z0,z3,z4,z5,z1060,z6]),(0,[z0,z2,z3,z4,z5,z1061])],[(1,[z0,z3,z4,z5,z797]),(0,[z0,z2,z3,z4,z33,z891])],[(0,[z0,z2,z40,z4,z44,z6])],[(0,[z101,z2,z22,z4,z39,z6]),(0,[z0,z2,z3,z4,z591,z33]),(0,[z0,z2,z1062,z4,z5,z6])],[(0,[z0,z2,z3,z4,z1063,z6]),(0,[z0,z2,z4,z5,z1064,z6]),(0,[z0,z2,z3,z4,z5,z976]),(0,[z0,z2,z134,z150,z5,z6]),(0,[z0,z2,z3,z4,z1065,z6]),(1,[z0,z2,z3,z4,z891])],[(0,[z0,z2,z1066,z4,z5,z6]),(1,[z0,z3,z718,z5,z6]),(0,[z0,z1067,z2,z3,z4,z6]),(0,[z0,z2,z1068,z4,z5,z6])],[(0,[z0,z2,z1069,z4,z5,z6]),(0,[z0,z2,z1070,z4,z5,z6]),(0,[z2,z3,z4,z5,z811,z26])]],
   [[(0,[z0,z89,z272,z3,z4,z5]),(0,[z0,z455,z2,z4,z44,z6])],[(0,[z0,z75,z2,z544,z4,z5]),(0,[z0,z2,z292,z63,z5,z6])],[(0,[z2,z3,z268,z729,z5,z6]),(0,[z0,z2,z3,z4,z5,z1071]),(0,[z0,z2,z3,z1072,z5,z6]),(0,[z0,z2,z3,z4,z5,z21]),(0,[z0,z76,z2,z3,z469,z16])],[(0,[z0,z2,z3,z4,z1073,z6]),(0,[z0,z160,z3,z4,z5,z209]),(0,[z0,z2,z3,z5,z6,z1074]),(0,[z0,z2,z3,z4,z1075,z6])],[(0,[z0,z51,z2,z317,z3,z5]),(0,[z0,z2,z1076,z4,z144,z6]),(0,[z0,z278,z3,z5,z613,z6]),(0,[z0,z2,z4,z5,z93,z426])],[(0,[z122,z800,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1077])],[(0,[z0,z2,z3,z4,z5,z1078]),(0,[z0,z2,z3,z4,z5,z1079]),(0,[z0,z141,z160,z3,z4,z6]),(0,[z0,z2,z3,z4,z32,z33])],[(0,[z0,z2,z3,z4,z1080,z6]),(0,[z0,z2,z3,z4,z1081,z6]),(0,[z0,z2,z3,z4,z1082,z6])]],
   [[(0,[z0,z2,z102,z130,z5,z6]),(0,[z0,z2,z3,z4,z1083,z6]),(0,[z0,z2,z3,z44,z330,z6]),(0,[z0,z2,z3,z4,z1084,z6]),(0,[z0,z2,z3,z4,z1085,z6])],[(0,[z0,z64,z2,z3,z4,z6]),(0,[z0,z1086,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z49]),(0,[z0,z2,z1087,z4,z5,z6])],[(0,[z0,z2,z317,z3,z5,z6]),(0,[z0,z2,z3,z1088,z5,z6])],[(0,[z73,z2,z3,z4,z17,z6]),(0,[z0,z2,z3,z130,z172,z6]),(0,[z0,z2,z3,z4,z5,z94]),(0,[z0,z2,z1089,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z1090]),(0,[z0,z2,z3,z1091,z5,z6]),(0,[z0,z2,z329,z4,z5,z6])],[(0,[z0,z388,z2,z317,z5,z6]),(1,[z0,z3,z4,z819,z6]),(0,[z0,z2,z329,z4,z591,z6]),(0,[z0,z2,z3,z4,z10,z21])],[(0,[z36,z690,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z1092,z5]),(1,[z0,z2,z544,z5,z16])],[(0,[z0,z800,z3,z4,z5,z6]),(0,[z0,z170,z3,z4,z5,z49]),(0,[z0,z2,z3,z4,z5,z1093]),(0,[z0,z2,z3,z77,z316,z5])]],
   [[(0,[z212,z0,z388,z2,z5,z6]),(0,[z0,z2,z3,z4,z1094,z6]),(0,[z0,z2,z4,z5,z93,z6]),(0,[z0,z2,z3,z4,z59,z298]),(0,[z0,z1095,z3,z4,z5,z6]),(0,[z0,z65,z2,z4,z279,z173])],[(0,[z0,z2,z3,z4,z1096,z6]),(0,[z0,z413,z2,z3,z130,z6]),(0,[z0,z2,z1097,z3,z5,z6]),(0,[z1098,z2,z3,z4,z5,z6]),(0,[z0,z58,z75,z2,z110,z5])],[(0,[z0,z2,z102,z4,z44,z6]),(0,[z103,z272,z3,z4,z5,z26]),(0,[z0,z2,z4,z5,z715,z6]),(0,[z0,z313,z2,z164,z10,z6])],[(0,[z0,z83,z3,z4,z149,z6]),(0,[z597,z225,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1099]),(0,[z0,z2,z3,z20,z350,z6])],[(0,[z0,z2,z1100,z4,z5,z6]),(0,[z0,z1101,z2,z3,z4,z6]),(0,[z36,z160,z3,z4,z18,z6]),(0,[z0,z1102,z2,z3,z4,z5]),(0,[z0,z3,z4,z185,z819,z6]),(0,[z0,z2,z3,z1103,z4,z6])],[(0,[z0,z2,z3,z1104,z5,z6]),(0,[z0,z2,z3,z1105,z5,z6]),(0,[z0,z2,z468,z4,z5,z6]),(0,[z0,z2,z3,z4,z715,z6])],[(0,[z0,z2,z3,z1106,z5,z6]),(0,[z88,z2,z3,z4,z136,z192]),(0,[z0,z1107,z2,z3,z4,z6]),(0,[z0,z83,z3,z4,z185,z232]),(0,[z0,z2,z66,z316,z5,z6]),(0,[z0,z2,z3,z4,z412,z68])],[(0,[z0,z2,z1076,z4,z5,z6]),(0,[z0,z96,z3,z4,z5,z797]),(0,[z0,z2,z3,z494,z5,z67])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 550) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 550).take 539) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1089).take 1) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1090)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [550, 539, 1] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 145).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 145).take 111).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [145, 111] = true :=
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

end PEqualNP.Outside.L_meta_92254

theorem PEqualNP.Outside.L_meta_92254 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008372970 * 2 ^ 32 + 4007716992) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008372970 * 2 ^ 32 + 4007716992) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_92254.solve