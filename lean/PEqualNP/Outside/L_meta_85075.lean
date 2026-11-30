import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_85075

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
  Nat.testBit (3941132936 * 2 ^ 32 + 3934830592) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x8107435b61adbe10#64 ++ 0x02041d0d6d86b6f8#64 ++ 0xcf0fc7ffe3fffe3f#64 ++ 0xef3c3f1fff8ffff8#64 : BitVec 256),
   (0x147098c5ac62d6c8#64 ++ 0x0451c26316b18b5b#64 ++ 0xf4f0f8c7fc63ffd7#64 ++ 0x3fd3c3e31ff18fff#64 : BitVec 256),
   (0xe8bb2f0717838b44#64 ++ 0xaba2ecbc1c5e0e2d#64 ++ 0xf8ff3f071f838fe5#64 ++ 0x9fe3fcfc1c7e0e3f#64 : BitVec 256),
   (0x3e0035e81af40d82#64 ++ 0x0cf800d7a06bd036#64 ++ 0xbf003ff81ffc0ff9#64 ++ 0xdefc00ffe07ff03f#64 : BitVec 256),
   (0x7fddc0001f5b6001#64 ++ 0x91ff7700007d6d80#64 ++ 0xffffc0001ffff001#64 ++ 0xebffff00007fffc0#64 : BitVec 256),
   (0x7feefeb6c0000000#64 ++ 0x71ffbbfadb000000#64 ++ 0x7fffffffe000003e#64 ++ 0x0dffffffff800000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [14, 10]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x000035e800a40d82 0x0c0000d7a0029036 0x00003ff800000ff8 0x140000ffe000003f

def z1 : W := mkw 0x147098c5ac62d6c8 0x0451c26316b18b5b 0xf4f0f8c7fc63ffd7 0x3fd3c3e31ff18fff

def z2 : W := mkw 0x3e0035e81af40d82 0x0cf800d7a06bd036 0xbf003ff81ffc0ff9 0xdefc00ffe07ff03f

def z3 : W := mkw 0x7fddc0001f5b6001 0x91ff7700007d6d80 0xffffc0001ffff001 0xebffff00007fffc0

def z4 : W := mkw 0x7feefeb6c0000000 0x71ffbbfadb000000 0x7fffffffe000003e 0x0dffffffff800000

def z5 : W := mkw 0x8107435b61adbe10 0x02041d0d6d86b6f8 0xcf0fc7ffe3fffe3f 0xef3c3f1fff8ffff8

def z6 : W := mkw 0xe8bb2f0717838b44 0xaba2ecbc1c5e0e2d 0xf8ff3f071f838fe5 0x9fe3fcfc1c7e0e3f

def z7 : W := mkw 0x001101481fff6d83 0x8c004405207ffdb6 0x800000001fffffc1 0xf2000000007fffff

def z8 : W := mkw 0x0144c010c0000000 0x5005130043000000 0x0000c000e0000002 0x0000030003800000

def z9 : W := mkw 0xd4fb9ac7ad63d6cc 0xa753ee6b1eb58f5b 0xf4fff8c7fc63ffd7 0x3fd3ffe31ff18fff

def z10 : W := mkw 0x8117435b7ffffe11 0x82045d0d6dfffff8 0xcf0fc7fffffffe3f 0xef3c3f1ffffffff8

def z11 : W := mkw 0x8003034b21adbe10 0x02000c0d2c86b6f8 0xc80f070703fffe25 0xef203c1c1c0ffff8

def z12 : W := mkw 0x7f8d75e81bfd2d83 0x9dfe35d7a06ff4b6 0xbf0f3ff81ffc0ff9 0xdefc3cffe07ff03f

def z13 : W := mkw 0x8000014920a49e10 0x0200000524829278 0x0000000000000e00 0x0000000000000038

def z14 : W := mkw 0x000010b0c0000000 0x40000042c3000000 0x000000f8e000001a 0x00000003e3800000

def z15 : W := mkw 0x0002020200000000 0x0000080808000000 0x480f070700000024 0x0d203c1c1c000000

def z16 : W := mkw 0x0000004800240400 0x0000000120009010 0x070000f8007c0018 0x401c0003e001f000

def z17 : W := mkw 0x699d4000170b2000 0x81a67500005c2c80 0xffffc0001ffff001 0xebffff00007fffc0

def z18 : W := mkw 0x7ef898849e5240c9 0x95fbe26212794903 0x30f038001c0001c0 0x10c3c0e000700007

def z19 : W := mkw 0x0000014800a40c00 0x0000000520029030 0x8f0007f803fc0e39 0xce3c001fe00ff038

def z20 : W := mkw 0xc0bb0a0705038244 0xa302ec281c140e09 0x40ff000700038004 0x0103fc001c000e00

def z21 : W := mkw 0x143018c50c6286c0 0x0450c06314318a1b 0xf4f038c71c638fd5 0x1fd3c0e31c718e3f

def z22 : W := mkw 0x0000000000000000 0x0000000000000000 0xb00038001c000fc1 0x1ec000e00070003f

def z23 : W := mkw 0x140035e808e40d82 0x0c5000d7a0239036 0xb4003ff81c600ff9 0x1ed000ffe071803f

def z24 : W := mkw 0x7eb83ca41e5201c6 0xadfae0f290794807 0x30f038001c0001c0 0x10c3c0e000700007

def z25 : W := mkw 0x2800250012800900 0x08a00094004a0024 0xb8003f001f800fe1 0x9ee000fc007e003f

def z26 : W := mkw 0x7fcdc00001092000 0x11ff370000042480 0xffffc00003fff001 0xebffff00000fffc0

def z27 : W := mkw 0x7eaa3fee1af40d82 0x2dfaa8ffb86bd036 0xffff3fff1ffc0ffd 0xdffffcfffc7ff03f

def z28 : W := mkw 0x7ffdec041f5b6145 0xb9fff7b0107d6d85 0xfffff8001ffff1c1 0xfbffffe0007fffc7

def z29 : W := mkw 0x001000412c62d6c8 0x0400400104b18b5b 0x800000001c63ffc1 0x3200000000718fff

def z30 : W := mkw 0x0106421240000000 0x0004190849000000 0x4f0fc7ffe000003e 0x0d3c3f1fff800000

def z31 : W := mkw 0x0104401060083010 0x00041100418020c0 0x0000c000e0007002 0x20000300038001c0

def z32 : W := mkw 0x8003030301818a00 0x02000c0c0c060628 0xc80f070703838e25 0x8f203c1c1c0e0e38

def z33 : W := mkw 0xe9bf6f5f77afbf54 0xaba6fdbd7ddebefd 0xffffffffffffffff 0xffffffffffffffff

def z34 : W := mkw 0x147098858c42c2c8 0x0451c26216310b0b 0xf0f038071c038fc5 0x1fc3c0e01c700e3f

def z35 : W := mkw 0x950753db69edbe90 0x06541d4f6da7b6fa 0xff0fffffffffffff 0xfffc3fffffffffff

def z36 : W := mkw 0x0105400001092000 0x0004150000042480 0xcf0fc00003fff001 0xeb3c3f00000fffc0

def z37 : W := mkw 0xffdfc35b7ffffe11 0x93ff7f0d6dfffff8 0xffffc7fffffffe3f 0xefffff1ffffffff8

def z38 : W := mkw 0x80222f0700808b44 0x2a0088bc1c02022d 0x00003f0700000fe4 0x140000fc1c00003f

def z39 : W := mkw 0xffffef071fdbeb45 0xbbffffbc1c7f6fad 0xffffff071fffffe5 0xfffffffc1c7fffff

def z40 : W := mkw 0x55eeda96c0000000 0x7157bb6a5b000000 0x74fff8c7e0000016 0x0dd3ffe31f800000

def z41 : W := mkw 0x1440908088404088 0x0451024202210102 0x0000000000000000 0x0000000000000000

def z42 : W := mkw 0x3e0000001a500000 0x00f8000000694000 0xbf0000001ffc0001 0xcafc0000007ff000

def z43 : W := mkw 0x41ddc000050b6001 0x9107770000142d80 0xcfffc00003fff001 0xeb3fff00000fffc0

def z44 : W := mkw 0x7feefeb6c8586001 0x71ffbbfadb216180 0x7fffffffe07c703e 0x6dffffffff81f1c0

def z45 : W := mkw 0x68aa2e0600000000 0x21a2a8b818000000 0x78ff3f0700000024 0x0de3fcfc1c000000

def z46 : W := mkw 0x8001014921adbe10 0x020004052486b6f8 0x8000000003fffe01 0xe2000000000ffff8

def z47 : W := mkw 0xe98f671a538d2914 0xaba63d9c694e34a4 0x0b0f0738039c0028 0xc02c3c1ce00e7000

def z48 : W := mkw 0x0000252800840902 0x08000094a0021024 0x0000073800000028 0x0000001ce0000000

def z49 : W := mkw 0x3e0010c01a700480 0x04f800430069c012 0xbf0038c01ffc0fd1 0xdefc00e3007ff03f

def z50 : W := mkw 0x001100001f5b6001 0x80004400007d6d80 0x800000001ffff001 0xe2000000007fffc0

def z51 : W := mkw 0x00223eb6c0000000 0x600088fadb000000 0x00003fffe000003e 0x040000ffff800000

def z52 : W := mkw 0x8002035b60a49e10 0x0200080d6d829278 0x000007ffe0000e3e 0x0400001fff800038

def z53 : W := mkw 0x801101493ffffe11 0x8200440524fffff8 0x800000001ffffe01 0xe2000000007ffff8

def z54 : W := mkw 0x3e70bca49e5241ca 0x0cf9c2f292794907 0x30f038001c0001c0 0x10c3c0e000700007

def z55 : W := mkw 0x010540412129b600 0x000415010484a6d8 0xcf0fc0c7e3fffe17 0xef3c3f031f8ffff8

def z56 : W := mkw 0x80222f5f60a49f54 0x2a0088bd7d82927d 0x00003fffe0000ffe 0x140000ffff80003f

def z57 : W := mkw 0x145080000c424000 0x0051420000310900 0xf4f0c0001c63f001 0x2bd3c30000718fc0

def z58 : W := mkw 0x7ffdd8c5bf7bf6c9 0x95fff76316fdefdb 0xfffff8c7ffffffd7 0xffffffe31fffffff

def z59 : W := mkw 0x3e0035e81af40d82 0x0cf800d7a06bd036 0xb00038001ffc0fc1 0xd2c000e0007ff03f

def z60 : W := mkw 0x7ffefeb7e402d248 0x71fffbfadf900b49 0x7fffffffe003f03e 0x2dffffffff800fc0

def z61 : W := mkw 0x6b8d400013192001 0x91ae3500004c6480 0x0b0f0000039c0000 0xc02c3c00000e7000

def z62 : W := mkw 0x68ba2e0704028240 0x21a2e8b81c100a09 0xf8ff3f071c038fe5 0x1fe3fcfc1c700e3f

def z63 : W := mkw 0x7ffefef7ec62d6c8 0x75fffbfbdfb18b5b 0xfffffffffc63ffff 0x3ffffffffff18fff

def z64 : W := mkw 0x144090c0a8605488 0x0451024302a18152 0x0400c0c0e0607012 0x20100303038181c0

def z65 : W := mkw 0x2a00252812940902 0x08a80094a04a5024 0xbb003f381f9c0fe9 0xdeec00fce07e703f

def z66 : W := mkw 0x7fddf5e81fff6d83 0x9dff77d7a07ffdb6 0xfffffff81ffffff9 0xffffffffe07fffff

def z67 : W := mkw 0x0001000001092000 0x0000040000042480 0x8000000003fff001 0xe2000000000fffc0

def z68 : W := mkw 0x1460988480000000 0x0051826212000000 0x30f0380000000000 0x00c3c0e000000000

def z69 : W := mkw 0x41ddc000050b6001 0x9107770000142d80 0x40ffc0000003f000 0x2103ff0000000fc0

def z70 : W := mkw 0xe8bb2f0717838b44 0xaba2ecbc1c5e0e2d 0x48ff070703838024 0x8123fc1c1c0e0e00

def z71 : W := mkw 0x8177ca17e50bf258 0x0205df285f942fc9 0x40ffc007e003f006 0x2103ff001f800fc0

def z72 : W := mkw 0x7fddd0c01f7b6481 0x95ff7743007ded92 0xfffff8c01fffffd1 0xffffffe3007fffff

def z73 : W := mkw 0xfdffffdfffefffdc 0xaff7ffff7fffbfff 0xffffffffffffffff 0xffffffffffffffff

def z74 : W := mkw 0x7cd980001f434000 0x81f36600007d0d00 0xfcffc0001fe3f001 0xabf3ff00007f8fc0

def z75 : W := mkw 0x1754c0000c5a6001 0x105d530000316980 0xf7f0c0001c7ff001 0x6bdfc3000071ffc0

def z76 : W := mkw 0x3e0025281ad40902 0x08f80094a06b5024 0xbf0007381ffc0029 0xcafc001ce07ff000

def z77 : W := mkw 0x1744d0b0c0000000 0x505d1342c3000000 0x0700c0f8e000001a 0x001c0303e3800000

def z78 : W := mkw 0x8011010117838b44 0x8a004404045e0e2d 0x800000001f838fc1 0x92000000007e0e3f

def z79 : W := mkw 0x81275bdfe1adbed8 0x06049d6f7f86b6fb 0xcf0fffffe3ffffff 0xff3c3fffff8fffff

def z80 : W := mkw 0x1555c0000d4b6000 0x0055570000352d80 0xffffc0001ffff001 0xebffff00007fffc0

def z81 : W := mkw 0x7ed880001e524001 0x91fb620000794900 0xf4f0c0001c63f001 0x2bd3c30000718fc0

def z82 : W := mkw 0x2a00252812940902 0x08a80094a04a5024 0x0b000738039c0028 0xc02c001ce00e7000

def z83 : W := mkw 0xeabb2f2f17978b46 0xabaaecbcbc5e5e2d 0xfbff3f3f1f9f8fed 0xdfeffcfcfc7e7e3f

def z84 : W := mkw 0x7feffeb6d3192001 0xf1ffbffadb4c6480 0x7fffffffe39c003e 0xcdffffffff8e7000

def z85 : W := mkw 0x001000000c424000 0x0000400000310900 0x800000001c63f001 0x2200000000718fc0

def z86 : W := mkw 0x0030080504028240 0x0000c02014100a09 0xf0f038071c038fc5 0x1fc3c0e01c700e3f

def z87 : W := mkw 0x1744c00008586001 0x105d130000216180 0x0700c000007c7000 0x601c03000001f1c0

def z88 : W := mkw 0x7ed8b4a01e524183 0x9dfb62d280794906 0x30f038001c0001c0 0x10c3c0e000700007

def z89 : W := mkw 0x3f0575e81bfd2d82 0x0cfc15d7a06ff4b6 0xff0ffff81ffffff9 0xfffc3fffe07fffff

def z90 : W := mkw 0x01054058612d3410 0x000415016184b4d0 0xcf0fc0f8e3fff01b 0xeb3c3f03e38fffc0

def z91 : W := mkw 0x7eaa3ea600000000 0x21faa8fa98000000 0x7fff3fff0000003c 0x0dfffcfffc000000

def z92 : W := mkw 0x81277fffe1adbe10 0x62049dffff86b6f8 0xcf0fffffe3fffe3f 0xef3c3fffff8ffff8

def z93 : W := mkw 0x7feefefec8740482 0x75ffbbfbfb21d012 0x7fffffffe07c003e 0x4dffffffff81f000

def z94 : W := mkw 0x0000000000000000 0x0000000000000000 0xc400c0000063f001 0x2b10030000018fc0

def z95 : W := mkw 0x7ffffeb6df5b6001 0xf1fffffadb7d6d80 0xfffffffffffff03f 0xefffffffffffffc0

def z96 : W := mkw 0xc1bf4a17650bb254 0xa306fd285d942ec9 0x40ffc007e003f006 0x2103ff001f800fc0

def z97 : W := mkw 0x0000004028605488 0x0400000100a18152 0x0000000000607000 0x20000000000181c0

def z98 : W := mkw 0x68aa2f0612800900 0x29a2a8bc184a0024 0xf8ff3f071f800fe5 0x9fe3fcfc1c7e003f

def z99 : W := mkw 0x160010e808740482 0x04580043a021d012 0x070000f8007c0018 0x401c0003e001f000

def z100 : W := mkw 0x6899000017030000 0x81a26400005c0c00 0xf8ff00001f838001 0x8be3fc00007e0e00

def z101 : W := mkw 0x7fccc00000000000 0x11ff330000000000 0x7fffc00000000000 0x09ffff0000000000

def z102 : W := mkw 0xffdfc3031fdbea01 0x93ff7f0c0c7f6fa8 0xffffc7071ffffe25 0xefffff1c1c7ffff8

def z103 : W := mkw 0x01044058602c3410 0x000411016180b0d0 0x0700c0f8e07c701a 0x601c0303e381f1c0

def z104 : W := mkw 0x7feeffbed2940902 0x79ffbbfefb4a5024 0x7fffffffe39c003e 0xcdffffffff8e7000

def z105 : W := mkw 0x1744d0c0a8787489 0x145d134302a1e1d2 0x0700c0c0e07c7012 0x601c03030381f1c0

def z106 : W := mkw 0x0001000013192001 0x80000400004c6480 0x00000000039c0000 0xc0000000000e7000

def z107 : W := mkw 0x0020188480000000 0x0000806212000000 0x000038c7e0000016 0x040000e31f800000

def z108 : W := mkw 0xbe223fef1af48fc6 0x2ef888ffbc6bd23f 0xbf003fff1ffc0ffd 0xdefc00fffc7ff03f

def z109 : W := mkw 0x7ed980001f5b6001 0x91fb6600007d6d80 0xb0f000001ffff001 0xe2c3c000007fffc0

def z110 : W := mkw 0x7cf8bc849e4241cc 0xadf3e2f212790907 0x30f038001c0001c0 0x10c3c0e000700007

def z111 : W := mkw 0x3e40b5e8baf45d8a 0x0cf902d7a2ebd176 0xbf00fff8fffc7ffb 0xfefc03ffe3fff1ff

def z112 : W := mkw 0x8107431b418daa10 0x02041d0c6d0636a8 0xcb0f073f039f8e2d 0xcf2c3c1cfc0e7e38

def z113 : W := mkw 0x147098848c4240c8 0x0451c26212310903 0xf4f0f8001c63f1c1 0x3bd3c3e000718fc7

def z114 : W := mkw 0x1576dad7ec62d6c8 0x0455db6b5fb18b5b 0xfffffffffc63ffff 0x3ffffffffff18fff

def z115 : W := mkw 0x8107431a418d2810 0x02041d0c690634a0 0x0b0f0738039c0028 0xc02c3c1ce00e7000

def z116 : W := mkw 0x3f0540001b592000 0x00fc1500006d6480 0xff0fc0001ffff001 0xebfc3f00007fffc0

def z117 : W := mkw 0x68b82c0416020144 0xa9a2e0b010580805 0x30f038001c0001c0 0x10c3c0e000700007

def z118 : W := mkw 0x7ffefffffef6dfca 0x7dfffbfffffbdb7f 0xffffffffffffffff 0xffffffffffffffff

def z119 : W := mkw 0x160035e808f40d82 0x0c5800d7a023d036 0x07003ff8007c0ff8 0x541c00ffe001f03f

def z120 : W := mkw 0xe8bb2f473fe3dfcc 0xafa2ecbd1cff8f7f 0xf8ff3f071fe3ffe5 0xbfe3fcfc1c7f8fff

def z121 : W := mkw 0xe88b270213810904 0xaba22c9c084e0424 0x080f070003800020 0x80203c1c000e0000

def z122 : W := mkw 0x6bae6e3640000000 0x71aeb9b8d9000000 0x7bff3f3f0000002c 0x0deffcfcfc000000

def z123 : W := mkw 0xc1efcb5fe1adbe10 0x7307bf2d7f86b6f8 0xcfffc7ffe3fffe3f 0xef3fff1fff8ffff8

def z124 : W := mkw 0x6bddc000171b6001 0x91af7700005c6d80 0x4bffc000039ff000 0xe12fff00000e7fc0

def z125 : W := mkw 0xfcbb3fc71fe38fc4 0xaff2ecff1c7f8e3f 0xfcff3fc71fe38ff5 0x9ff3fcff1c7f8e3f

def z126 : W := mkw 0x418d400001092001 0x9106350000042480 0x000f000000000000 0x00003c0000000000

def z127 : W := mkw 0xe8aa2f0700808b44 0x2ba2a8bc1c02022d 0x78ff3f0700000fe4 0x1de3fcfc1c00003f

def z128 : W := mkw 0x3e303ded1ef68fc2 0x0cf8c0f7b47bda3f 0xfff03fff1fff8ffd 0xdfffc0fffc7ffe3f

def z129 : W := mkw 0x3e0034a000000000 0x00f800d280000000 0x3f003ff800000038 0x0cfc00ffe0000000

def z130 : W := mkw 0x0000014800a40c00 0x0000000520029030 0x8000000003fc0e01 0xc2000000000ff038

def z131 : W := mkw 0xe8ba2f0716828b44 0xaba2e8bc1c5a0a2d 0x30f03f071c000fe4 0x14c3c0fc1c70003f

def z132 : W := mkw 0x3e0034a01a500182 0x0cf800d280694006 0x3f003ff81c0001f8 0x1cfc00ffe0700007

def z133 : W := mkw 0xc1ffca17c5038244 0xf307ff285f140e09 0x40ffc007e0038006 0x0103ff001f800e00

def z134 : W := mkw 0x00708805a402d248 0x0001c22016900b49 0x40f0c007e003f006 0x2103c3001f800fc0

def z135 : W := mkw 0x0000004120209600 0x0000000104808258 0xc400c0c7e063fe17 0x2f1003031f818ff8

def z136 : W := mkw 0x9577dbdfedeffed8 0x0655df6f7fb7bffb 0xffffffffffffffff 0xffffffffffffffff

def z137 : W := mkw 0xffffffb7dfdbeb45 0xfbfffffedf7f6fad 0xffffffffffffffff 0xffffffffffffffff

def z138 : W := mkw 0x0000004120209600 0x0000000104808258 0x000000c7e0000e16 0x040000031f800038

def z139 : W := mkw 0x000010c0a0201488 0x0400004302808052 0x000000c0e0000012 0x0000000303800000

def z140 : W := mkw 0x7feefffec0a40d82 0x7dffbbfffb029036 0x7fffffffe0000ffe 0x1dffffffff80003f

def z141 : W := mkw 0x40aa0a0600000000 0x2102a82818000000 0x40ff000700000004 0x0103fc001c000000

def z142 : W := mkw 0x3e223ffedaf40d82 0x6cf888fffb6bd036 0xbf003ffffffc0fff 0xdefc00fffffff03f

def z143 : W := mkw 0xe99f435b77afbe10 0x83a67d0d6ddebef8 0xffffc7fffffffe3f 0xefffff1ffffffff8

def z144 : W := mkw 0x7ef8bce5ac62d6c8 0x75fbe2f396b18b5b 0xf4f0f8c7fc63ffd7 0x3fd3c3e31ff18fff

def z145 : W := mkw 0xffefffffe1adbe10 0x73ffbfffff86b6f8 0xffffffffe3fffe3f 0xefffffffff8ffff8

def z146 : W := mkw 0x689900001f5b6001 0x81a26400007d6d80 0xf8ff00001ffff001 0xebe3fc00007fffc0

def z147 : W := mkw 0x0000004120209600 0x0000000104808258 0x800000000063fe01 0x2200000000018ff8

def z148 : W := mkw 0xfebb2f071fd38b44 0xabfaecbc1c7f4e2d 0xffff3f071fff8fe5 0xdffffcfc1c7ffe3f

def z149 : W := mkw 0x0105400001092000 0x0004150000042480 0x400fc0000003f000 0x21003f0000000fc0

def z150 : W := mkw 0x7feefffedaf40d82 0x7dffbbfffb6bd036 0xfffffffffffc0fff 0xdffffffffffff03f

def z151 : W := mkw 0xc1ffca07050be245 0xb307ff281c142f89 0x40ffc0070003f004 0x2103ff001c000fc0

def z152 : W := mkw 0x147098848c4240c8 0x0451c26212310903 0x30f038001c0001c0 0x10c3c0e000700007

def z153 : W := mkw 0x3f44c0001a586001 0x10fd130000696180 0xbf00c0001ffc7001 0xeafc0300007ff1c0

def z154 : W := mkw 0x1746d2b2c0000000 0x505d1b4acb000000 0x4f0fc7ffe000003e 0x0d3c3f1fff800000

def z155 : W := mkw 0x80010108018d2810 0x02000404200634a0 0x00000000039c0000 0xc0000000000e7000

def z156 : W := mkw 0xeb8f677b61adbe10 0x73ae3d9ded86b6f8 0xcf0fc7ffe3fffe3f 0xef3c3f1fff8ffff8

def z157 : W := mkw 0x3e0000001a500000 0x00f8000000694000 0x300000001c000000 0x00c0000000700000

def z158 : W := mkw 0x3f0677fa5af40d82 0x0cfc19dfe96bd036 0xff0ffffffffc0fff 0xdffc3ffffffff03f

def z159 : W := mkw 0x7fddf4a01f5b6001 0x91ff77d2807d6d80 0xfffffff81ffff039 0xefffffffe07fffc0

def z160 : W := mkw 0x7ef8bca49e524001 0xf1fbe2f292794900 0x30f038001c000000 0x00c3c0e000700000

def z161 : W := mkw 0x147098c5ac62d6c8 0x0451c26316b18b5b 0x30f038c7fc000fd6 0x14c3c0e31ff0003f

def z162 : W := mkw 0x7ee8bca480000000 0x71fba2f292000000 0x30f0380000000000 0x00c3c0e000000000

def z163 : W := mkw 0x147098c5ac62d6c8 0x0451c26316b18b5b 0xb0f038001c63ffc1 0x32c3c0e000718fff

def z164 : W := mkw 0x801101492deffed8 0x0600440524b7bffb 0x800000001fffffc1 0xf2000000007fffff

def z165 : W := mkw 0x7feefeb6da500000 0x71ffbbfadb694000 0xfffffffffffc003f 0xcffffffffffff000

def z166 : W := mkw 0xa811250117838b44 0x8aa04494045e0e2d 0xb8003f001f838fe1 0x9ee000fc007e0e3f

def z167 : W := mkw 0x8105415961adbe10 0x020415056586b6f8 0x8700c0f8e3fffe1b 0xe21c0303e38ffff8

def z168 : W := mkw 0x810742536129b610 0x02041d094d84a6d8 0xc40fc0c7e063fe17 0x2f103f031f818ff8

def z169 : W := mkw 0x80322f0704828b44 0x2a00c8bc1c120a2d 0xf0f03f071c038fe5 0x1fc3c0fc1c700e3f

def z170 : W := mkw 0x1470bdedace6dfca 0x0c51c2f7b6b39b7f 0xf4f0fffffc63ffff 0x3fd3c3fffff18fff

def z171 : W := mkw 0x000034a000000182 0x0c0000d280000006 0x00003800000001c0 0x100000e000000007

def z172 : W := mkw 0x0000005860241410 0x0000000161809050 0x000000f8e000001a 0x00000003e3800000

def z173 : W := mkw 0x7e9935e81ff70d82 0x8dfa64d7a07fdc36 0xffff3ff81fff8ff9 0xdffffcffe07ffe3f

def z174 : W := mkw 0x00203deda0a49fca 0x0c0080f7b682927f 0x00003fffe0000ffe 0x140000ffff80003f

def z175 : W := mkw 0x1744d0f0e8605488 0x545d1343c3a18152 0x0700c0f8e060701a 0x201c0303e38181c0

def z176 : W := mkw 0x8001010013810904 0x8a000404004e0424 0x0000000003800000 0x80000000000e0000

def z177 : W := mkw 0x1566da96c0000000 0x00559b6a5b000000 0x7fffffffe000003e 0x0dffffffff800000

def z178 : W := mkw 0x41eefeb6c0000000 0x7107bbfadb000000 0x40ffffffe000003e 0x0503ffffff800000

def z179 : W := mkw 0x001001493ef6dfca 0x0c00400524fbdb7f 0x800000001fffffc1 0xf2000000007fffff

def z180 : W := mkw 0x7ee8bca480000000 0x71fba2f292000000 0x74f0f8c7e0000016 0x0dd3c3e31f800000

def z181 : W := mkw 0x7ed880001e524001 0x91fb620000794900 0x30f000001c000000 0x00c3c00000700000

def z182 : W := mkw 0x7ef898c5be72d6c9 0x95fbe26316f9cb5b 0xf4f0f8c7fc63ffd7 0x3fd3c3e31ff18fff

def z183 : W := mkw 0x80330b0705838a40 0x0200cc2c1c160e29 0xf8ff3f071f838fe5 0x9fe3fcfc1c7e0e3f

def z184 : W := mkw 0x7ffefeb7c4028240 0x71fffbfadf100a09 0xfffffffffc038fff 0x1ffffffffff00e3f

def z185 : W := mkw 0x41feca17e402d248 0x7107fb285f900b49 0x40ffc007e003f006 0x2103ff001f800fc0

def z186 : W := mkw 0x8003034321a19e00 0x02000c0d0c868678 0xcc0fc7c7e3e3fe37 0xaf303f1f1f8f8ff8

def z187 : W := mkw 0x0000004808740482 0x040000012021d012 0x00000000007c0000 0x400000000001f000

def z188 : W := mkw 0x57ddc0000d5b6001 0x915f770000356d80 0x47ffc000007ff000 0x611fff000001ffc0

def z189 : W := mkw 0xffeeffffe0a49e10 0x73ffbbffff829278 0x7fffffffe0000e3e 0x0dffffffff800038

def z190 : W := mkw 0x001000412c62d6c8 0x0400400104b18b5b 0xc400c0c7fc63ffd7 0x3f1003031ff18fff

def z191 : W := mkw 0xe8bb2f4f37afbf54 0xaba2ecbd3cdebefd 0xf8ff3f071fffffe5 0xffe3fcfc1c7fffff

def z192 : W := mkw 0x2800250012800900 0x08a00094004a0024 0x0800070003800020 0x8020001c000e0000

def z193 : W := mkw 0xe89b270317838b44 0xaba26c9c0c5e0e2d 0x880f07001f838fe1 0x92203c1c007e0e3f

def z194 : W := mkw 0x160011e81af40d82 0x0c580047a06bd036 0x870000f81ffc0fd9 0xd21c0003e07ff03f

def z195 : W := mkw 0x3e223eb6c0000000 0x60f888fadb000000 0x3f003fffe000003e 0x0cfc00ffff800000

def z196 : W := mkw 0x1744d0f8c8740482 0x545d1343e321d012 0x0700c0f8e07c001a 0x401c0303e381f000

def z197 : W := mkw 0xbe0237fb7af49f92 0x0ef808dfedebd27e 0xbf003ffffffc0fff 0xdefc00fffffff03f

def z198 : W := mkw 0x6b8d6528139d2903 0x99ae3594a04e74a4 0x0b0f0738039c0028 0xc02c3c1ce00e7000

def z199 : W := mkw 0x144090c0a8605488 0x0451024302a18152 0xb400f8c0fc607fd3 0x3ed003e303f181ff

def z200 : W := mkw 0x0070880484024048 0x0001c22012100901 0x00f0000000000000 0x0003c00000000000

def z201 : W := mkw 0x3f0676b240000000 0x00fc19dac9000000 0x7f0fffffe000003e 0x0dfc3fffff800000

def z202 : W := mkw 0x7ed8b5e81ef64d83 0x9dfb62d7a07bd936 0xbff03ff81ffc0ff9 0xdeffc0ffe07ff03f

def z203 : W := mkw 0xeb8f670213992905 0xbbae3d9c084e64a4 0x0b0f0700039c0020 0xc02c3c1c000e7000

def z204 : W := mkw 0x0030084524229640 0x0000c02114908a59 0xf4f0f8c7fc63ffd7 0x3fd3c3e31ff18fff

def z205 : W := mkw 0x7f8e77fa5af40d82 0x7dfe39dfe96bd036 0xbf0f3ff81ffc0ff9 0xdefc3cffe07ff03f

def z206 : W := mkw 0xfcfbbfc7bfe3dfcc 0xaff3eeff1eff8f7f 0xfcffffc7ffe3fff7 0xbff3ffff1fff8fff

def z207 : W := mkw 0x3e00000000000000 0x00f8000000000000 0x3f00000000000000 0x08fc000000000000

def z208 : W := mkw 0xbf07435b7bfdbe10 0x02fc1d0d6deff6f8 0xff0fc7fffffffe3f 0xeffc3f1ffffffff8

def z209 : W := mkw 0xffdff7fb7fffff93 0x9fff7fdfedfffffe 0xffffffffffffffff 0xffffffffffffffff

def z210 : W := mkw 0x000001481af40d82 0x0c000005206bd036 0x800000001ffc0fc1 0xd2000000007ff03f

def z211 : W := mkw 0xfebb3fef1ff78fc6 0xaffaecffbc7fde3f 0xffff3fff1fff8ffd 0xdffffcfffc7ffe3f

def z212 : W := mkw 0x970753fb69fdbe92 0x065c1d4feda7f6fa 0xcf0fc7ffe3fffe3f 0xef3c3f1fff8ffff8

def z213 : W := mkw 0xe8bb2f071fdbeb45 0xaba2ecbc1c7f6fad 0xf8ff3f071fffffe5 0xffe3fcfc1c7fffff

def z214 : W := mkw 0x68b9080517038240 0x81a2e420145c0e09 0xf8ff38071f838fc5 0x9fe3fce01c7e0e3f

def z215 : W := mkw 0x41eeca16c0000000 0x7107bb285b000000 0x40ffc007e0000006 0x0103ff001f800000

def z216 : W := mkw 0x1600000008500000 0x0058000000214000 0x07000000007c0000 0x401c00000001f000

def z217 : W := mkw 0x800237fb60a49f92 0x0e0008dfed82927e 0x00003fffe0000ffe 0x140000ffff80003f

def z218 : W := mkw 0x002018c5a02096c8 0x040080631680825b 0xc400f8c7e063ffd7 0x3f1003e31f818fff

def z219 : W := mkw 0x9747c35b69fdfe11 0x125d1f0d6da7f7f8 0xcf0fc7ffe3fffe3f 0xef3c3f1fff8ffff8

def z220 : W := mkw 0x147098c5ac62d6c8 0x0451c26316b18b5b 0x44f0c0c7e063f016 0x2113c3031f818fc0

def z221 : W := mkw 0xffffef5f7fffff55 0xbbffffbd7dfffffd 0xffffffffffffffff 0xffffffffffffffff

def z222 : W := mkw 0x1766feb6c0000000 0x705d9bfadb000000 0x0700ffffe000003e 0x041c03ffff800000

def z223 : W := mkw 0x00408000a0005008 0x0001020002800140 0x0000c000e0007002 0x20000300038001c0

def z224 : W := mkw 0xc0fb8a07a503d24c 0xa303ee281e940f49 0x40ffc007e003f006 0x2103ff001f800fc0

def z225 : W := mkw 0x000001481af40d82 0x0c000005206bd036 0x8f0007f81ffc0ff9 0xde3c001fe07ff03f

def z226 : W := mkw 0x6b8d400013192001 0x91ae3500004c6480 0xcf0fc00003fff001 0xeb3c3f00000fffc0

def z227 : W := mkw 0x810742136109b210 0x02041d084d8426c8 0xcf0fc007e3fff007 0xeb3c3f001f8fffc0

def z228 : W := mkw 0x167098edac76d6ca 0x0459c263b6b1db5b 0xf7f0f8fffc7fffdf 0x7fdfc3e3fff1ffff

def z229 : W := mkw 0x280035e812a40d82 0x0ca000d7a04a9036 0xb8003ff81f800ff9 0x9ee000ffe07e003f

def z230 : W := mkw 0xffffffc7bffbffcd 0xbfffffff1effefff 0xffffffc7fffffff7 0xffffffff1fffffff

def z231 : W := mkw 0x55fedad7ec62d6c8 0x7557fb6b5fb18b5b 0xf4fff8c7fc63ffd7 0x3fd3ffe31ff18fff

def z232 : W := mkw 0xbf0777fb7bfdbf92 0x0efc1ddfedeff6fe 0xff0fffffffffffff 0xfffc3fffffffffff

def z233 : W := mkw 0xa803270313818b00 0x0aa00c9c0c4e062c 0xf80f3f071f838fe5 0x9fe03cfc1c7e0e3f

def z234 : W := mkw 0xe88b270313818b04 0xaba22c9c0c4e062c 0xc80f070703838e25 0x8f203c1c1c0e0e38

def z235 : W := mkw 0xc0bb2f0705838b44 0xab02ecbc1c160e2d 0x40ff3f0700038fe4 0x1503fcfc1c000e3f

def z236 : W := mkw 0x164090e8a874548a 0x04590243a2a1d152 0x0700c0f8e07c701a 0x601c0303e381f1c0

def z237 : W := mkw 0x7fddd0c0bf7b7489 0x95ff774302fdedd2 0xffffc0c0fffff013 0xebffff0303ffffc0

def z238 : W := mkw 0x6899250017830900 0x89a26494005e0c24 0xf8ff3f001f838fe1 0x9fe3fcfc007e0e3f

def z239 : W := mkw 0x3e0034a01a500182 0x0cf800d280694006 0x300038001c0001c0 0x10c000e000700007

def z240 : W := mkw 0x7fddf4a01f5b6183 0x9dff77d2807d6d86 0xfffff8001ffff1c1 0xfbffffe0007fffc7

def z241 : W := mkw 0x7ed880001e524001 0x91fb620000794900 0xbff000001ffc0001 0xcaffc000007ff000

def z242 : W := mkw 0xc1dfc213650bf211 0x93077f084d942fc8 0x40ffc007e003f006 0x2103ff001f800fc0

def z243 : W := mkw 0x810777fb61adbf92 0x0e041ddfed86b6fe 0xcf0fffffe3ffffff 0xff3c3fffff8fffff

def z244 : W := mkw 0x8002035b60a49e10 0x0200080d6d829278 0x8f0007ffe3fc0e3f 0xce3c001fff8ff038

def z245 : W := mkw 0x41ddc0001f5b6001 0x91077700007d6d80 0xc0ffc0001ffff001 0xe303ff00007fffc0

def z246 : W := mkw 0x7ee8bca49a500182 0x7dfba2f292694006 0x30f038001c0001c0 0x10c3c0e000700007

def z247 : W := mkw 0xffeeffb7c0808b44 0x7bffbbfedf02022d 0x7fffffffe0000ffe 0x1dffffffff80003f

def z248 : W := mkw 0x69ae6e1640000000 0x21a6b9b859000000 0x7fffffffe000003e 0x0dffffffff800000

def z249 : W := mkw 0x3e70bdedbef6dfca 0x0cf9c2f7b6fbdb7f 0xfff0ffffffffffff 0xffffc3ffffffffff

def z250 : W := mkw 0x7ffdc805bf5bf249 0x91fff72016fd6fc9 0xffffc007fffff007 0xebffff001fffffc0

def z251 : W := mkw 0x2a00000012100000 0x00a8000000484000 0x0b000000039c0000 0xc02c0000000e7000

def z252 : W := mkw 0x7ffcd8c5ac62d6c8 0x15fff36316b18b5b 0xfffff8c7fc63ffd7 0x3fffffe31ff18fff

def z253 : W := mkw 0x0304403040000000 0x500c1100c1000000 0x0300003800000008 0x000c0000e0000000

def z254 : W := mkw 0x8002021360009210 0x020008084d800248 0x00000007e0000006 0x000000001f800000

def z255 : W := mkw 0xeb8f673253810904 0xfbae3d9cc94e0424 0x0b0f073803800028 0x802c3c1ce00e0000

def z256 : W := mkw 0x160010e808740482 0x04580043a021d012 0xb70038f81c7c0fd9 0x5edc00e3e071f03f

def z257 : W := mkw 0xbf0777fb61adbe10 0x02fc1ddfed86b6f8 0xff0fffffe3fffe3f 0xeffc3fffff8ffff8

def z258 : W := mkw 0x2800240000000000 0x00a0009000000000 0x38003f0000000020 0x0ce000fc00000000

def z259 : W := mkw 0x41eeca16c0000000 0x7107bb285b000000 0x4fffc7ffe000003e 0x0d3fff1fff800000

def z260 : W := mkw 0x57eedab6c0000000 0x715fbb6adb000000 0x47ffc0ffe000001e 0x011fff03ff800000

def z261 : W := mkw 0x140010c008600480 0x0450004300218012 0x040000c000600010 0x0010000300018000

def z262 : W := mkw 0x145080000c424000 0x0051420000310900 0x30f000001c000000 0x00c3c00000700000

def z263 : W := mkw 0x7f8e76b240000000 0x71fe39dac9000000 0x3f0f3ff800000038 0x0cfc3cffe0000000

def z264 : W := mkw 0x7fcdc00013192001 0x91ff3700004c6480 0x7fffc000039c0000 0xc9ffff00000e7000

def z265 : W := mkw 0x7feefef7e0209600 0x71ffbbfbdf808258 0xffffffffe063fe3f 0x2fffffffff818ff8

def z266 : W := mkw 0x7cf8bcc5be62d7cc 0xadf3e2f316f98b5f 0xf4f0f8c7fc63ffd7 0x3fd3c3e31ff18fff

def z267 : W := mkw 0xc08b020201010004 0xa3022c0808040400 0x000f000000000000 0x00003c0000000000

def z268 : W := mkw 0x1440800000000000 0x0051020000000000 0x74f0c00000000000 0x09d3c30000000000

def z269 : W := mkw 0x140010c128609680 0x0450004304a1825a 0xf400f8c7fc63ffd7 0x3fd003e31ff18fff

def z270 : W := mkw 0x0030080504028240 0x0000c02014100a09 0x40f0000700038004 0x0103c0001c000e00

def z271 : W := mkw 0x7ffffeb6c50b6001 0xf1fffffadb142d80 0x7fffffffe003f03e 0x2dffffffff800fc0

def z272 : W := mkw 0xfffffff7ffe3dfcc 0xffffffffdfff8f7f 0xffffffffffe3ffff 0xbfffffffffff8fff

def z273 : W := mkw 0x4099000005030000 0x8102640000140c00 0x40ff000000038000 0x0103fc0000000e00

def z274 : W := mkw 0x3e0035e81af40d82 0x0cf800d7a06bd036 0x30003ff81c000ff8 0x14c000ffe070003f

def z275 : W := mkw 0x3e0025001ad00900 0x08f80094006b4024 0xbf003f001ffc0fe1 0xdefc00fc007ff03f

def z276 : W := mkw 0x140011c81af40d82 0x0c500047206bd036 0xb40038c01ffc0fd1 0xded000e3007ff03f

def z277 : W := mkw 0x1764d8b4c0000000 0x505d9362d3000000 0x77f0f8ffe000001e 0x0ddfc3e3ff800000

def z278 : W := mkw 0xffffffb7d7838b44 0xfbfffffedf5e0e2d 0xffffffffff838fff 0x9ffffffffffe0e3f

def z279 : W := mkw 0x8107431341818a00 0x02041d0c4d060628 0xcf0fc7ffe3838e3f 0x8f3c3f1fff8e0e38

def z280 : W := mkw 0xbe1135e91ff78fc6 0x8ef844d7a47fde3f 0xbf003ff81fff8ff9 0xdefc00ffe07ffe3f

def z281 : W := mkw 0x0000000120009200 0x0000000004800248 0x4000c007e003f006 0x210003001f800fc0

def z282 : W := mkw 0x69eeee16c0000000 0x71a7bbb85b000000 0x78ffff07e0000026 0x0de3fffc1f800000

def z283 : W := mkw 0x0107421241092000 0x00041d0849042480 0xcf0fc7ffe3fff03f 0xef3c3f1fff8fffc0

def z284 : W := mkw 0xffefffb7c1818a00 0x73ffbffedf060628 0xffffffffe3838e3f 0x8fffffffff8e0e38

def z285 : W := mkw 0x00201884800000c8 0x0400806212000003 0x00003800000001c0 0x100000e000000007

def z286 : W := mkw 0x8107425b612db610 0x02041d096d84b6d8 0x470fc0ffe07ff01e 0x611c3f03ff81ffc0

def z287 : W := mkw 0x7ffefeb6de524001 0xf1fffbfadb794900 0x7ffffffffc00003e 0x0dfffffffff00000

def z288 : W := mkw 0x0000000000000000 0x0000000000000000 0x8f00000003fc0001 0xca3c0000000ff000

def z289 : W := mkw 0x000010e800240482 0x04000043a0009012 0x000000f800000018 0x00000003e0000000

def z290 : W := mkw 0x147099cdbef6dfca 0x0c51c26736fbdb7f 0xf4f0f8c7ffffffd7 0xffd3c3e31fffffff

def z291 : W := mkw 0x7fdde5001fdb6901 0x99ff7794007f6da4 0xffffff001fffffe1 0xfffffffc007fffff

def z292 : W := mkw 0x00203ca480000000 0x600080f292000000 0x0000380000000000 0x000000e000000000

def z293 : W := mkw 0x3e5080001e524000 0x00f9420000794900 0xfff0c0001ffff001 0xebffc300007fffc0

def z294 : W := mkw 0x0000010812940902 0x08000004204a5024 0x00000000039c0000 0xc0000000000e7000

def z295 : W := mkw 0x0000250000800900 0x0800009400020024 0x00003f0000000fe0 0x140000fc0000003f

def z296 : W := mkw 0x0011000017030000 0x80004400005c0c00 0x800000001f838001 0x82000000007e0e00

def z297 : W := mkw 0x8117435b77afbf54 0x8a045d0d6ddebefd 0xcf0fc7ffffffffff 0xff3c3f1fffffffff

def z298 : W := mkw 0x14709885ac42d2c8 0x0451c26216b10b4b 0x70f0f807fc03f1c6 0x31c3c3e01ff00fc7

def z299 : W := mkw 0xfffffffffffffe11 0xf3fffffffffffff8 0xfffffffffffffe3f 0xeffffffffffffff8

def z300 : W := mkw 0x68aa3eb6c0000000 0x61a2a8fadb000000 0x78ff3fffe000003e 0x0de3fcffff800000

def z301 : W := mkw 0x0000000000000000 0x0000000000000000 0x4400c0c7e0000016 0x0d1003031f800000

def z302 : W := mkw 0x0010000104028240 0x0000400004100a09 0x800000001c038fc1 0x1200000000700e3f

def z303 : W := mkw 0xeb8f673a418d2810 0x73ae3d9ce90634a0 0x0b0f0738039c0028 0xc02c3c1ce00e7000

def z304 : W := mkw 0x7fddc1481fff6c01 0x91ff7705207ffdb0 0xffffc7f81ffffe39 0xefffff1fe07ffff8

def z305 : W := mkw 0x00000041202096c8 0x040000010480825b 0x0000000000000fc0 0x100000000000003f

def z306 : W := mkw 0x002018c5a02096c8 0x040080631680825b 0x000038c7e0000fd6 0x140000e31f80003f

def z307 : W := mkw 0x6b8e663240000000 0x71ae3998c9000000 0x0b0f073800000028 0x002c3c1ce0000000

def z308 : W := mkw 0x80223fb7c0808b44 0x6a0088fedf02022d 0x00003fffe0000ffe 0x140000ffff80003f

def z309 : W := mkw 0x6b8c400000000000 0x11ae310000000000 0x0b0f000000000000 0x002c3c0000000000

def z310 : W := mkw 0x2800000012000000 0x00a0000000480000 0xb80000001f800001 0x8ae00000007e0000

def z311 : W := mkw 0x7ffffffedfff6d83 0xfdfffffffb7ffdb6 0xffffffffffffffff 0xffffffffffffffff

def z312 : W := mkw 0x81276f5f61adbf54 0x2a049dbd7d86b6fd 0xcf0fffffe3ffffff 0xff3c3fffff8fffff

def z313 : W := mkw 0x147098848c4240c8 0x0451c26212310903 0x74f0f8c7fc0001d6 0x1dd3c3e31ff00007

def z314 : W := mkw 0x7feefef6e8605488 0x75ffbbfbdba18152 0x7fffffffe060703e 0x2dffffffff8181c0

def z315 : W := mkw 0xffffffffedeffed8 0x77ffffffffb7bffb 0xffffffffffffffff 0xffffffffffffffff

def z316 : W := mkw 0x810742136109b210 0x02041d084d8426c8 0x4f0fc7ffe003f03e 0x2d3c3f1fff800fc0

def z317 : W := mkw 0x3e0035e800a40d82 0x0cf800d7a0029036 0x3f003ff800000ff8 0x1cfc00ffe000003f

def z318 : W := mkw 0x147088050c42c240 0x0051c22014310b09 0xf4f0f8071c63ffc5 0x3fd3c3e01c718fff

def z319 : W := mkw 0xe8bb2e0705038244 0xa3a2ecb81c140e09 0x78ff3f0700038024 0x0de3fcfc1c000e00

def z320 : W := mkw 0xfffffffff7afbf54 0xfbffffffffdebefd 0xffffffffffffffff 0xffffffffffffffff

def z321 : W := mkw 0x1400108008400080 0x0450004200210002 0x300038001c0001c0 0x10c000e000700007

def z322 : W := mkw 0x1440800008404000 0x0051020000210100 0x0400c00000607000 0x20100300000181c0

def z323 : W := mkw 0x1460988480000000 0x0051826212000000 0x74f0f8c7e0000016 0x0dd3c3e31f800000

def z324 : W := mkw 0x0105414801ad2c00 0x000415052006b4b0 0xcf0fc7f803fffe39 0xef3c3f1fe00ffff8

def z325 : W := mkw 0x8107435b61adbe10 0x02041d0d6d86b6f8 0xc00fc007e3fffe07 0xe3003f001f8ffff8

def z326 : W := mkw 0x810743030189aa00 0x02041d0c0c0626a8 0xcf0fc70703fffe25 0xef3c3f1c1c0ffff8

def z327 : W := mkw 0xbf77ffffffffffda 0x0efddfffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z328 : W := mkw 0x2a00242000000000 0x00a8009080000000 0x0b00073800000028 0x002c001ce0000000

def z329 : W := mkw 0xe9bf6f07178bab44 0xaba6fdbc1c5e2ead 0xffffff071fffffe5 0xfffffffc1c7fffff

def z330 : W := mkw 0x3f44f5e81afc6d83 0x1cfd13d7a06bf1b6 0xbf00fff81ffc7ff9 0xfefc03ffe07ff1ff

def z331 : W := mkw 0x140010c008600480 0x0450004300218012 0xb40038c01c600fd1 0x1ed000e30071803f

def z332 : W := mkw 0x3e0035e93af49f82 0x0cf800d7a4ebd27e 0xff00ffffffffffff 0xfffc03ffffffffff

def z333 : W := mkw 0x3e0034a01a500000 0x00f800d280694000 0xbf003ff81ffc0039 0xcefc00ffe07ff000

def z334 : W := mkw 0xbe0337eb1bf58f82 0x0ef80cdfac6fd63e 0xff0f3fff1fff8ffd 0xdffc3cfffc7ffe3f

def z335 : W := mkw 0x7fecfcb4c0000000 0x71ffb3f2d3000000 0x37f0f8f8e000001a 0x00dfc3e3e3800000

def z336 : W := mkw 0x0105400001092000 0x0004150000042480 0x0b0f0000039c0000 0xc02c3c00000e7000

def z337 : W := mkw 0xffdfc2137f5bf211 0x93ff7f084dfd6fc8 0xffffc007fffff007 0xebffff001fffffc0

def z338 : W := mkw 0x1544d0d8e86c7498 0x0455134363a1b1d2 0x0700c0f8e07c701a 0x601c0303e381f1c0

def z339 : W := mkw 0x68b82c0516028344 0xa9a2e0b014580a0d 0xf0f038071c038fc5 0x1fc3c0e01c700e3f

def z340 : W := mkw 0x0106435a40a40c00 0x0004190d69029030 0xcf0fc7ffe3fc0e3f 0xcf3c3f1fff8ff038

def z341 : W := mkw 0x0000014800a40d82 0x0c00000520029036 0x0000000000000fc0 0x100000000000003f

def z342 : W := mkw 0x7fffca16df5b6001 0xf1ffff285b7d6d80 0xffffc007fffff007 0xebffff001fffffc0

def z343 : W := mkw 0xffbf7fff7fffbfd6 0xaffefdfffdfffeff 0xffffffffffffffff 0xffffffffffffffff

def z344 : W := mkw 0xffdfc31a5fdf6811 0x93ff7f0c697f7da0 0xffffc7381ffff029 0xebffff1ce07fffc0

def z345 : W := mkw 0xe8bb2f4f1ff78fc6 0xafa2ecbd3c7fde3f 0xf8ff3f071fff8fe5 0xdfe3fcfc1c7ffe3f

def z346 : W := mkw 0x8002030300808a00 0x0200080c0c020228 0x0000070700000e24 0x0400001c1c000038

def z347 : W := mkw 0xe8bb2f4f17a78f44 0xaba2ecbd3c5e9e3d 0xffff3fff1fff8ffd 0xdffffcfffc7ffe3f

def z348 : W := mkw 0x68bb2e0617030000 0xa1a2ecb8185c0c00 0xf8ff3f071f838025 0x8fe3fcfc1c7e0e00

def z349 : W := mkw 0x145080412c62d6c8 0x0451420104b18b5b 0xf4f0c0001c63ffc1 0x3bd3c30000718fff

def z350 : W := mkw 0x2a0035e812b40d82 0x0ca800d7a04ad036 0x0b003ff8039c0ff8 0xd42c00ffe00e703f

def z351 : W := mkw 0xebbf6f07179bab45 0xbbaefdbc1c5e6ead 0xfbff3f071f9f8fe5 0xdfeffcfc1c7e7e3f

def z352 : W := mkw 0xfcfbaf071fc3cb44 0xabf3eebc1c7f0f2d 0xfcffff071fe3ffe5 0xbff3fffc1c7f8fff

def z353 : W := mkw 0x0106425360209600 0x000419094d808258 0xcf0fc7ffe063fe3f 0x2f3c3f1fff818ff8

def z354 : W := mkw 0x3e0034e01a700582 0x0cf800d38069c016 0xb40038c01c600fd1 0x1ed000e30071803f

def z355 : W := mkw 0x0002021240000000 0x0000080849000000 0x000007ffe000003e 0x0400001fff800000

def z356 : W := mkw 0x1470988584028240 0x0051c26216100a09 0xf4f0f8c7fc038fd7 0x1fd3c3e31ff00e3f

def z357 : W := mkw 0x7eb83dec1ef60dc6 0xadfae0f7b07bd837 0xbff03ff81ffc0ff9 0xdeffc0ffe07ff03f

def z358 : W := mkw 0x1440908080000000 0x0051024202000000 0x0400c0c0e0000012 0x0010030303800000

def z359 : W := mkw 0x1744d0e8087c6483 0x145d1343a021f192 0x0700c0f8007c7018 0x601c0303e001f1c0

def z360 : W := mkw 0x0104400000000000 0x0004110000000000 0x4f0fc00000000000 0x093c3f0000000000

def z361 : W := mkw 0x6bae7eb6c0000000 0x71aeb9fadb000000 0x0b0f3fffe000003e 0x042c3cffff800000

def z362 : W := mkw 0x00110000050b6001 0x8000440000142d80 0x000000000003f000 0x2000000000000fc0

def z363 : W := mkw 0x7fddd0e81f7f6483 0x95ff7743a07dfd92 0xffffc0f81ffff019 0xebffff03e07fffc0

def z364 : W := mkw 0x6b8e673a52940902 0x79ae399ce94a5024 0x0b0f0738039c0028 0xc02c3c1ce00e7000

def z365 : W := mkw 0x146098c5a02096c8 0x045182631680825b 0x74f0f8c7e0000fd6 0x1dd3c3e31f80003f

def z366 : W := mkw 0x810742136109b210 0x02041d084d8426c8 0x400fc007e003f006 0x21003f001f800fc0

def z367 : W := mkw 0xea8b272a13950906 0xabaa2c9ca84e5424 0x0b0f0738039c0028 0xc02c3c1ce00e7000

def z368 : W := mkw 0x7feffeb6c1092000 0x71ffbffadb042480 0xffffffffe3fff03f 0xefffffffff8fffc0

def z369 : W := mkw 0x7cf998c5bf63d6c8 0x85f3e66316fd8f5b 0xfcfff8c7ffe3ffd7 0xbff3ffe31fff8fff

def z370 : W := mkw 0x3e0034e81a740582 0x0cf800d3a069d016 0x370038f81c7c01d8 0x50dc00e3e071f007

def z371 : W := mkw 0x3e70bdec9ef64dca 0x0cf9c2f7b27bd937 0xbff03ff81ffc0ff9 0xdeffc0ffe07ff03f

def z372 : W := mkw 0x7fddc000050b6001 0x91ff770000142d80 0x7fffc0000003f000 0x29ffff0000000fc0

def z373 : W := mkw 0x00000048202c3410 0x000000012080b0d0 0x00000000007c7000 0x600000000001f1c0

def z374 : W := mkw 0x28302d0516828b40 0x08a0c0b4145a0a2d 0xf8f03f071f838fe5 0x9fe3c0fc1c7e0e3f

def z375 : W := mkw 0x01044059602cb610 0x000411016580b2d8 0xc700c0ffe07ffe1f 0x6f1c0303ff81fff8

def z376 : W := mkw 0x7fccc0001a500000 0x11ff330000694000 0xffffc0001ffc0001 0xcbffff00007ff000

def z377 : W := mkw 0xab07677b73bdbf12 0x0aac1d9dedcef6fc 0xcf0fc7ffe3fffe3f 0xef3c3f1fff8ffff8

def z378 : W := mkw 0x6b9d4000171b2001 0x91ae7500005c6c80 0xfbff00001f9f8001 0xcbeffc00007e7e00

def z379 : W := mkw 0xffeffffffbfdbf92 0x7fffbfffffeff6fe 0xffffffffffffffff 0xffffffffffffffff

def z380 : W := mkw 0x7fcec21240000000 0x11ff3b0849000000 0x7fffc7ffe000003e 0x0dffff1fff800000

def z381 : W := mkw 0x164090a080000000 0x5059024282000000 0x0000000000000000 0x0000000000000000

def z382 : W := mkw 0xfefbbfefbff7dfce 0xaffbeeffbeffdf7f 0xffffffffffffffff 0xffffffffffffffff

def z383 : W := mkw 0x7ffdd8849f5b6001 0x91fff762127d6d80 0xfffff8c7fffff017 0xefffffe31fffffc0

def z384 : W := mkw 0x8107435b7bfdbf92 0x0e041d0d6deff6fe 0xcf0fc7ffffffffff 0xff3c3f1fffffffff

def z385 : W := mkw 0x7fddc00017030000 0x91ff7700005c0c00 0xffffc0001f838001 0x8bffff00007e0e00

def z386 : W := mkw 0x7fdcc0001e5a6001 0x91ff730000796980 0x37f0c0001c7c7000 0x60dfc3000071f1c0

def z387 : W := mkw 0x0000014800a40c00 0x0000000520029030 0x000007f800000e38 0x0400001fe0000038

def z388 : W := mkw 0x170450f8687c3492 0x045c1143e1a1f0d2 0x0700c0f8e07c701a 0x601c0303e381f1c0

def z389 : W := mkw 0x000000001a500000 0x0000000000694000 0x800000001ffc0001 0xc2000000007ff000

def z390 : W := mkw 0x3e70bce5be72d7ca 0x0cf9c2f396f9cb5f 0xf4f0f8c7fc63ffd7 0x3fd3c3e31ff18fff

def z391 : W := mkw 0x8001010101818a00 0x0200040404060628 0x8000000003838e01 0x82000000000e0e38

def z392 : W := mkw 0xe9bf6f1f578fab54 0xaba6fdbc7d5e3ead 0xfbff3f3f1f9f8fed 0xdfeffcfcfc7e7e3f

def z393 : W := mkw 0x00220a16c0000000 0x600088285b000000 0x00000007e0000006 0x000000001f800000

def z394 : W := mkw 0x00202c0400000144 0x280080b010000005 0x00003800000001c0 0x100000e000000007

def z395 : W := mkw 0x0000004020201400 0x0000000100808050 0x0400c0c0e0607012 0x20100303038181c0

def z396 : W := mkw 0x7feefeb6da500182 0x7dffbbfadb694006 0x7ffffffffc0001fe 0x1dfffffffff00007

def z397 : W := mkw 0x3e0001481af40c00 0x00f80005206bd030 0xbf0007f81ffc0e39 0xcefc001fe07ff038

def z398 : W := mkw 0x7cfabec7ac62d6c8 0x25f3eafb1eb18b5b 0xfcffffc7fc63fff7 0x3ff3ffff1ff18fff

def z399 : W := mkw 0x3e1035e93ef6dfca 0x0cf840d7a4fbdb7f 0xbf003ff81ffffff9 0xfefc00ffe07fffff

def z400 : W := mkw 0x3e0035a81ad40982 0x0cf800d6a06b5026 0x3b003f381f9c01e8 0xd0ec00fce07e7007

def z401 : W := mkw 0x68b82d0416820944 0xa9a2e0b4105a0825 0xb8f03f001f800fe1 0x9ee3c0fc007e003f

def z402 : W := mkw 0x9472bfc7ace2dfcc 0x2e51caff1eb38b7f 0xf4f0ffc7fc63fff7 0x3fd3c3ff1ff18fff

def z403 : W := mkw 0x7fddc0413f7bf6c9 0x95ff770104fdefdb 0xffffc0001fffffc1 0xfbffff00007fffff

def z404 : W := mkw 0x0106421240000000 0x0004190849000000 0x0b0f073800000028 0x002c3c1ce0000000

def z405 : W := mkw 0x8107435a61ad3c10 0x02041d0d6986b4f0 0x0f0fc7f8e3fc703a 0xe03c3f1fe38ff1c0

def z406 : W := mkw 0x8107435b61adbe10 0x02041d0d6d86b6f8 0x400fc7ffe003fe3e 0x25003f1fff800ff8

def z407 : W := mkw 0xe8bb3fc7b7a39fcc 0xafa2ecff1ede8e7f 0xf8ff3fc7ff838ff7 0x9fe3fcff1ffe0e3f

def z408 : W := mkw 0x6a88242000000000 0x71aa209080000000 0x0000000000000000 0x0000000000000000

def z409 : W := mkw 0x140011c808e40c80 0x0450004720239032 0xbf003ff81ffc0ff9 0xdefc00ffe07ff03f

def z410 : W := mkw 0x6b8e663240000000 0x71ae3998c9000000 0x4f0fc7ffe000003e 0x0d3c3f1fff800000

def z411 : W := mkw 0x7feefef6c8600480 0x75ffbbfbdb218012 0xfffffffffc600fff 0x1ffffffffff1803f

def z412 : W := mkw 0x00708845ac62d6c8 0x0401c22116b18b5b 0xc0f0c007fc63ffc7 0x3303c3001ff18fff

def z413 : W := mkw 0xe8bb2e0717038344 0xaba2ecb81c5c0e0d 0x70ff38071c0381c4 0x11c3fce01c700e07

def z414 : W := mkw 0x0104415860ac3c10 0x000411056182b0f0 0x8f00c7f8e3fc7e3b 0xee3c031fe38ff1f8

def z415 : W := mkw 0x7fffee061f5b6001 0xb1ffffb8187d6d80 0xffffff071ffff025 0xeffffffc1c7fffc0

def z416 : W := mkw 0x147098c4ac6254c8 0x0451c26312b18953 0x34f0f8c0fc6071d2 0x30d3c3e303f181c7

def z417 : W := mkw 0x000034a000000000 0x000000d280000000 0x00003ff800000038 0x040000ffe0000000

def z418 : W := mkw 0x7fecfca480000000 0x71ffb3f292000000 0x7ffff80000000000 0x09ffffe000000000

def z419 : W := mkw 0x7ed980001f534001 0x91fb6600007d4d00 0xf8ff00001f838001 0x8be3fc00007e0e00

def z420 : W := mkw 0xa907675b73adbf10 0x0aa41d9d6dceb6fc 0xff0fffffffffffff 0xfffc3fffffffffff

def z421 : W := mkw 0x146098c5a860d6c8 0x0451826316a1835b 0x0400f8c7e0607fd6 0x341003e31f8181ff

def z422 : W := mkw 0xc0bb0b0717838b44 0xab02ec2c1c5e0e2d 0xc0ff00071f838fc5 0x9303fc001c7e0e3f

def z423 : W := mkw 0x8011014937afbf54 0x8a00440524debefd 0x800000001fffffc1 0xf2000000007fffff

def z424 : W := mkw 0x7ffefeb6cc4240c8 0x75fffbfadb310903 0x7ffffffffc0001fe 0x1dfffffffff00007

def z425 : W := mkw 0xfcfbbf879fc3cbcc 0xaff3eefe1e7f0f2f 0xf8ff3f071f838fe5 0x9fe3fcfc1c7e0e3f

def z426 : W := mkw 0x7ceabe8680000000 0x21f3aafa1a000000 0x7cffffc7e0000036 0x0df3ffff1f800000

def z427 : W := mkw 0x8001014921adbe10 0x020004052486b6f8 0x8f0007f803fffe39 0xee3c001fe00ffff8

def z428 : W := mkw 0x3e203dedbaf49fca 0x0cf880f7b6ebd27f 0xbf003ffffffc0fff 0xdefc00fffffff03f

def z429 : W := mkw 0x80232f0701818b44 0x2a008cbc1c06062d 0xc80f3f0703838fe5 0x9f203cfc1c0e0e3f

def z430 : W := mkw 0x1744d0f8e02c3410 0x505d1343e380b0d0 0x0700c0f8e07c701a 0x601c0303e381f1c0

def z431 : W := mkw 0x001000000c4240c8 0x0400400000310903 0x000000001c0001c0 0x1000000000700007

def z432 : W := mkw 0x8001014921adbe10 0x020004052486b6f8 0xc400c0c7e3fffe17 0xef1003031f8ffff8

def z433 : W := mkw 0xe8bb2f0617830944 0xaba2ecbc185e0c25 0x38ff3f001f8001e0 0x90e3fcfc007e0007

def z434 : W := mkw 0x800100012109b210 0x02000400048426c8 0x000000000003f000 0x2000000000000fc0

def z435 : W := mkw 0x40b8080404020044 0xa102e02010100801 0x00f0000000000000 0x0003c00000000000

def z436 : W := mkw 0x145090c1ac62d6c8 0x0451424306b18b5b 0x8400c0c0fc63ffd3 0x3210030303f18fff

def z437 : W := mkw 0x9747d3fbe1adbe10 0x525d1f4fef86b6f8 0xcf0fc7ffe3fffe3f 0xef3c3f1fff8ffff8

def z438 : W := mkw 0xe89b030317838a00 0x83a26c0c0c5e0e28 0xf8ff07071f838e25 0x8fe3fc1c1c7e0e38

def z439 : W := mkw 0xc1efca17e109b210 0x7307bf285f8426c8 0x40ffc007e003f006 0x2103ff001f800fc0

def z440 : W := mkw 0x0000004008600480 0x0400000100218012 0x800000001c600fc1 0x120000000071803f

def z441 : W := mkw 0x6a88000012100001 0x91aa200000484000 0x0000000000000000 0x0000000000000000

def z442 : W := mkw 0x7feefeb6c0000000 0x71ffbbfadb000000 0x3bff3f3800000028 0x00effcfce0000000

def z443 : W := mkw 0x3e0034a000000000 0x00f800d280000000 0x3000380000000000 0x00c000e000000000

def z444 : W := mkw 0x94729bdfece6ded8 0x0651ca6f7fb39b7b 0xf4f0fffffc63ffff 0x3fd3c3fffff18fff

def z445 : W := mkw 0x68a82c0400000000 0x21a2a0b010000000 0x30f0380000000000 0x00c3c0e000000000

def z446 : W := mkw 0x3e50b5e81ef64d82 0x0cf942d7a07bd936 0xfff0fff81ffffff9 0xffffc3ffe07fffff

def z447 : W := mkw 0x6beeee36c0000000 0x71afbbb8db000000 0x4bffc73fe000002e 0x012fff1cff800000

def z448 : W := mkw 0x7feefeb6c0000000 0x71ffbbfadb000000 0x70fff807e0000006 0x01c3ffe01f800000

def z449 : W := mkw 0x8031090517838b44 0x8a00c424145e0e2d 0xf0f038071f838fc5 0x9fc3c0e01c7e0e3f

def z450 : W := mkw 0x1755c0001f5b6001 0x905d5700007d6d80 0x8700c0001ffff001 0xe21c0300007fffc0

def z451 : W := mkw 0x8107431b618dba10 0x02041d0c6d8636e8 0x4b0fc73fe39ff02e 0xe12c3f1cff8e7fc0

def z452 : W := mkw 0x0030080404020040 0x0000c02010100801 0x30f038001c0001c0 0x10c3c0e000700007

def z453 : W := mkw 0x7fecd88480000000 0x11ffb36212000000 0x7ffff8c7e0000016 0x0dffffe31f800000

def z454 : W := mkw 0xffeffeb7e109b210 0x73ffbffadf8426c8 0x7fffffffe003f03e 0x2dffffffff800fc0

def z455 : W := mkw 0x69ddc000170b6001 0x91a77700005c2d80 0xf8ffc0001f83f001 0xabe3ff00007e0fc0

def z456 : W := mkw 0x007098c5a422d6c8 0x0401c26316908b5b 0x40f0f8c7e003ffd6 0x3503c3e31f800fff

def z457 : W := mkw 0x6898000016020000 0x81a2600000580800 0x30f000001c000000 0x00c3c00000700000

def z458 : W := mkw 0x80223fffe0a49e10 0x620088ffff829278 0x00003fffe0000e3e 0x040000ffff800038

def z459 : W := mkw 0x0020080500008240 0x0000802014000209 0x0000380700000fc4 0x140000e01c00003f

def z460 : W := mkw 0x7feeca16c0000000 0x71ffbb285b000000 0x7fffc007e0000006 0x09ffff001f800000

def z461 : W := mkw 0xffffffffdff78fc6 0xffffffffff7fde3f 0xffffffffffff8fff 0xdffffffffffffe3f

def z462 : W := mkw 0x41ffca16c50b6001 0xf107ff285b142d80 0x40ffc007e003f006 0x2103ff001f800fc0

def z463 : W := mkw 0xe8ab2f0701818a00 0x23a2acbc1c060628 0xf8ff3f0703838e25 0x8fe3fcfc1c0e0e38

def z464 : W := mkw 0x0000000008586001 0x0000000000216180 0x00000000007c7000 0x600000000001f1c0

def z465 : W := mkw 0xfefbbfa797838b44 0xfbfbeefe9e5e0e2d 0xf8ff3f071f838fe5 0x9fe3fcfc1c7e0e3f

def z466 : W := mkw 0x9557c35b6deffe10 0x02555f0d6db7bff8 0xffffc7fffffffe3f 0xefffff1ffffffff8

def z467 : W := mkw 0x8011000105038244 0x8200440004140e09 0x0000000000038000 0x0000000000000e00

def z468 : W := mkw 0x7ec8800000000000 0x11fb220000000000 0x30f0000000000000 0x00c3c00000000000

def z469 : W := mkw 0x7feeee0600000000 0x31ffbbb818000000 0x7fffff0700000024 0x0dfffffc1c000000

def z470 : W := mkw 0xc0bb0a0705038244 0xa302ec281c140e09 0xf0ff38071c038fc5 0x1fc3fce01c700e3f

def z471 : W := mkw 0x01267eb6c0000000 0x600499fadb000000 0x4f0fffffe000003e 0x0d3c3fffff800000

def z472 : W := mkw 0xe8ab2f0613810904 0xaba2acbc184e0424 0x78ff3f0703800024 0x8de3fcfc1c0e0000

def z473 : W := mkw 0xeb8f435b73bdbe11 0x93ae3d0d6dcef6f8 0xcf0fc7ffe3fffe3f 0xef3c3f1fff8ffff8

def z474 : W := mkw 0x3e60bdec9af40d82 0x0cf982f7b26bd036 0xfff0fffffffc0fff 0xdfffc3fffffff03f

def z475 : W := mkw 0xffefffbec18d2810 0x73ffbffefb0634a0 0x7fffffffe39c003e 0xcdffffffff8e7000

def z476 : W := mkw 0x40d8800004024001 0x9103620000100900 0x00f0000000000000 0x0003c00000000000

def z477 : W := mkw 0xe899010117838b44 0x8ba26404045e0e2d 0xf8ff00001f838fc1 0x9be3fc00007e0e3f

def z478 : W := mkw 0x418e421240000000 0x7106390849000000 0x000f000000000000 0x00003c0000000000

def z479 : W := mkw 0xffffffef1fffefc7 0xbfffffffbc7fffbf 0xffffffff1ffffffd 0xfffffffffc7fffff

def z480 : W := mkw 0x800101493bfdbf92 0x0e00040524eff6fe 0x800000001fffffc1 0xf2000000007fffff

def z481 : W := mkw 0xfebb3fa71fd38bc6 0xaffaecfe9c7f4e2f 0xf8ff3f071f838fe5 0x9fe3fcfc1c7e0e3f

def z482 : W := mkw 0x7fdcc0000c424000 0x11ff730000310900 0xffffc0001c63f001 0x2bffff0000718fc0

def z483 : W := mkw 0xfebb3fa717838b44 0xabfaecfe9c5e0e2d 0xffff3fff1f838ffd 0x9ffffcfffc7e0e3f

def z484 : W := mkw 0x8003034b01a58e00 0x02000c0d2c069638 0xcf0f07ff03ff8e3d 0xcf3c3c1ffc0ffe38

def z485 : W := mkw 0x000010c000200480 0x0400004300008012 0x000038c000000fd0 0x140000e30000003f

def z486 : W := mkw 0x0200002800140002 0x00080000a0005000 0x03000038001c0008 0x400c0000e0007000

def z487 : W := mkw 0x3e70bce5ac62d6c8 0x04f9c2f396b18b5b 0xfff0fffffc63ffff 0x3fffc3fffff18fff

def z488 : W := mkw 0xffddc1011fdbeb45 0x9bff7704047f6fad 0xffffc0001fffffc1 0xfbffff00007fffff

def z489 : W := mkw 0x3e0035e800a40c00 0x00f800d7a0029030 0xbf003ff803fc0e39 0xcefc00ffe00ff038

def z490 : W := mkw 0x8107435b61adbe10 0x02041d0d6d86b6f8 0x8b0f073803fffe29 0xe22c3c1ce00ffff8

def z491 : W := mkw 0x7ffdd8849f5b60c9 0x95fff762127d6d83 0xfffff8001ffff1c1 0xfbffffe0007fffc7

def z492 : W := mkw 0x7ffdc8051f5be241 0x91fff720147d6f89 0xfffff8071fffffc5 0xffffffe01c7fffff

def z493 : W := mkw 0x8003020301018200 0x02000c080c040608 0x400f000700038004 0x01003c001c000e00

def z494 : W := mkw 0x0001000001010000 0x0000040000040400 0xc80f000003838001 0x8b203c00000e0e00

def z495 : W := mkw 0x8177cb5fe5affe58 0x0205df2d7f96bff9 0xcfffc7ffe3fffe3f 0xef3fff1fff8ffff8

def z496 : W := mkw 0x14708805ac42d248 0x0051c22016b10b49 0xf4f0c007fc63f007 0x2bd3c3001ff18fc0

def z497 : W := mkw 0x146098c488600480 0x0451826312218012 0xf4f0f8c7fc600fd7 0x1fd3c3e31ff1803f

def z498 : W := mkw 0x0002263240000000 0x60000898c9000000 0x0000073800000028 0x0000001ce0000000

def z499 : W := mkw 0x7fddc0413f7bf601 0x91ff770104fdefd8 0xffffc0c7fffffe17 0xefffff031ffffff8

def z500 : W := mkw 0x55ddc0000d4b6001 0x9157770000352d80 0xf4ffc0001c63f001 0x2bd3ff0000718fc0

def z501 : W := mkw 0xe8b92d0517838b44 0xaba2e4b4145e0e2d 0xb0f038001f838fc1 0x92c3c0e0007e0e3f

def z502 : W := mkw 0x1774d8c5ac7af6c9 0x145dd36316b1ebdb 0xf7f0f8c7fc7fffd7 0x7fdfc3e31ff1ffff

def z503 : W := mkw 0xe8bb2f4737a39f44 0xaba2ecbd1cde8e7d 0xfcffffc7ffe3fff7 0xbff3ffff1fff8fff

def z504 : W := mkw 0x6888240012000104 0xa9a2209000480004 0x0000000000000000 0x0000000000000000

def z505 : W := mkw 0x3e1100001f5b6001 0x80f84400007d6d80 0xbf0000001ffff001 0xeafc0000007fffc0

def z506 : W := mkw 0xc0bb0b0705838a44 0xa302ec2c1c160e29 0xc8ff070703838e25 0x8f23fc1c1c0e0e38

def z507 : W := mkw 0x8000010100808b44 0x0a0000040402022d 0x0000000000000fc0 0x100000000000003f

def z508 : W := mkw 0x0060880480000000 0x0001822012000000 0x40f0c007e0000006 0x0103c3001f800000

def z509 : W := mkw 0x801101491ff78fc6 0x8e004405247fde3f 0x800000001fff8fc1 0xd2000000007ffe3f

def z510 : W := mkw 0x947199c5bfe3dfcc 0x8e51c66716ff8f7f 0xf4f0f8c7ffe3ffd7 0xbfd3c3e31fff8fff

def z511 : W := mkw 0x2800254812a40d00 0x08a00095204a9034 0xbf003ff81ffc0ff9 0xdefc00ffe07ff03f

def z512 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z513 : W := mkw 0xe89b270217830904 0xaba26c9c085e0c24 0xf8ff07001f838021 0x8be3fc1c007e0e00

def z514 : W := mkw 0xe8bb3fb7d7838b44 0xeba2ecfedf5e0e2d 0xf8ff3fffff838fff 0x9fe3fcfffffe0e3f

def z515 : W := mkw 0x7eeabeb6c0000000 0x71fbaafadb000000 0x30f03fffe000003e 0x04c3c0ffff800000

def z516 : W := mkw 0x68b92c0417030144 0xa9a2e4b0105c0c05 0xf8ff38001f8381c1 0x9be3fce0007e0e07

def z517 : W := mkw 0x3e60bca480000000 0x00f982f292000000 0x7ff0ffffe000003e 0x0dffc3ffff800000

def z518 : W := mkw 0x160010a008500082 0x0458004280214002 0x0000000000000000 0x0000000000000000

def z519 : W := mkw 0x147198c5bf7bf6c9 0x8451c66316fdefdb 0xf4f0f8c7ffffffd7 0xffd3c3e31fffffff

def z520 : W := mkw 0x000035e800a40d82 0x0c0000d7a0029036 0x8f003ff803fc0ff9 0xde3c00ffe00ff03f

def z521 : W := mkw 0x7ee8bdec9af40d82 0x7dfba2f7b26bd036 0xbff03ff81ffc0ff9 0xdeffc0ffe07ff03f

def z522 : W := mkw 0x8013030317838b44 0x8a004c0c0c5e0e2d 0xc80f07071f838fe5 0x9f203c1c1c7e0e3f

def z523 : W := mkw 0x145090c00c624480 0x0451424300318912 0xf4f0f8c01c63ffd1 0x3fd3c3e300718fff

def z524 : W := mkw 0x1400000008400000 0x0050000000210000 0xb40000001c600001 0x0ad0000000718000

def z525 : W := mkw 0xab07673a539d2912 0x0aac1d9ce94e74a4 0x0b0f0738039c0028 0xc02c3c1ce00e7000

def z526 : W := mkw 0x7fcee63240000000 0x71ff3b98c9000000 0x7fffc73800000028 0x09ffff1ce0000000

def z527 : W := mkw 0x6b8f663253192001 0xf1ae3d98c94c6480 0x0b0f0738039c0028 0xc02c3c1ce00e7000

def z528 : W := mkw 0xe9bf6f1757838b44 0xaba6fdbc5d5e0e2d 0xffffffffff838fff 0x9ffffffffffe0e3f

def z529 : W := mkw 0x7fddd0b0df5b6001 0xd1ff7742c37d6d80 0xffffc0f8fffff01b 0xebffff03e3ffffc0

def z530 : W := mkw 0x7fccf5e81af40d82 0x1dff33d7a06bd036 0xfffffff81ffc0ff9 0xdfffffffe07ff03f

def z531 : W := mkw 0xffcfc35b61adbe10 0x13ff3f0d6d86b6f8 0xffffc7ffe3fffe3f 0xefffff1fff8ffff8

def z532 : W := mkw 0x1574d8ddec6ef6d8 0x0455d36377b1bbdb 0xf7f0f8fffc7fffdf 0x7fdfc3e3fff1ffff

def z533 : W := mkw 0x1745c00009596001 0x105d170000256580 0xcf0fc00003fff001 0xeb3c3f00000fffc0

def z534 : W := mkw 0x810743136189ba10 0x02041d0c4d8626e8 0xc80fc707e383fe27 0xaf203f1c1f8e0ff8

def z535 : W := mkw 0xfffffeb7c5038244 0xf3fffffadf140e09 0x7fffffffe003803e 0x0dffffffff800e00

def z536 : W := mkw 0x0050800004024000 0x0001420000100900 0x40f0c0000003f000 0x2103c30000000fc0

def z537 : W := mkw 0xbf0777fa5bfd2d92 0x0efc1ddfe96ff4b6 0xbf0f3ff81ffc0ff9 0xdefc3cffe07ff03f

def z538 : W := mkw 0x7fccc00008586001 0x11ff330000216180 0x7fffc000007c7000 0x69ffff000001f1c0

def z539 : W := mkw 0x7fdde5281fdf6903 0x99ff7794a07f7da4 0xffffc7381ffff029 0xebffff1ce07fffc0

def z540 : W := mkw 0x14709885a402d248 0x0051c26216900b49 0x74f0f8c7e003f016 0x2dd3c3e31f800fc0

def z541 : W := mkw 0x1640800008504001 0x1059020000214100 0x0000000000000000 0x0000000000000000

def z542 : W := mkw 0x7fcdc0001b596001 0x91ff3700006d6580 0x0f0fc00003fc7000 0xe03c3f00000ff1c0

def z543 : W := mkw 0x3f0475f87afc3d92 0x0cfc11d7e1ebf0f6 0xbf00fff8fffc7ffb 0xfefc03ffe3fff1ff

def z544 : W := mkw 0x160010a000000000 0x0058004280000000 0x070000f800000018 0x001c0003e0000000

def z545 : W := mkw 0xfefbaf071fd3cb45 0xbbfbeebc1c7f4f2d 0xf8ff3f071f838fe5 0x9fe3fcfc1c7e0e3f

def z546 : W := mkw 0x3e7098c5be72d6c8 0x04f9c26316f9cb5b 0xfff0f8c7ffffffd7 0xffffc3e31fffffff

def z547 : W := mkw 0x0010000016020144 0x8800400000580805 0x000000001c0001c0 0x1000000000700007

def z548 : W := mkw 0x3e0034e808740482 0x04f800d3a021d012 0x3f003ff8007c0038 0x4cfc00ffe001f000

def z549 : W := mkw 0x0106425a602c3410 0x000419096980b0d0 0x4f0fc7ffe07c703e 0x6d3c3f1fff81f1c0

def z550 : W := mkw 0x1462beb6c0000000 0x60518afadb000000 0x74f0ffffe000003e 0x0dd3c3ffff800000

def z551 : W := mkw 0x00708805a402d248 0x0001c22016900b49 0xf0f0f807fc03ffc7 0x3fc3c3e01ff00fff

def z552 : W := mkw 0xebbf6f3757838b44 0xfbaefdbcdd5e0e2d 0xfbff3f3f1f838fed 0x9feffcfcfc7e0e3f

def z553 : W := mkw 0x7ffffeb6d7030000 0xf1fffffadb5c0c00 0xffffffffff83803f 0x8ffffffffffe0e00

def z554 : W := mkw 0xbe0135e93bfdbf92 0x0ef804d7a4eff6fe 0xbf003ff81ffffff9 0xfefc00ffe07fffff

def z555 : W := mkw 0x7ee8bca480000000 0x71fba2f292000000 0x3ff03ff800000038 0x0cffc0ffe0000000

def z556 : W := mkw 0xe9bf6f17778bbb54 0xaba6fdbc5dde2eed 0xf8ffff07ff83ffe7 0xbfe3fffc1ffe0fff

def z557 : W := mkw 0x7ffdfca49f5b6001 0xf1fff7f2927d6d80 0xfffff8001ffff001 0xebffffe0007fffc0

def z558 : W := mkw 0x8117435b6deffed8 0x06045d0d6db7bffb 0xcf0fc7ffffffffff 0xff3c3f1fffffffff

def z559 : W := mkw 0x7fddc0001f5b6001 0x91ff7700007d6d80 0x70ffc0001c03f000 0x21c3ff0000700fc0

def z560 : W := mkw 0x3e0035a01ad00982 0x0cf800d6806b4026 0xb8003f001f800fe1 0x9ee000fc007e003f

def z561 : W := mkw 0x160011e808f40c82 0x04580047a023d032 0x8f0007f803fc0e39 0xce3c001fe00ff038

def z562 : W := mkw 0x9547d3dbe9edfe98 0x06551f4f6fa7b7fa 0xcf0fc7ffe3fffe3f 0xef3c3f1fff8ffff8

def z563 : W := mkw 0x68ba2e0616020144 0xa9a2e8b818580805 0x78ff3f071c0001e4 0x1de3fcfc1c700007

def z564 : W := mkw 0x1400108000000000 0x0050004200000000 0x340038c000000010 0x0cd000e300000000

def z565 : W := mkw 0xe88b270213810904 0xaba22c9c084e0424 0xb80f3f001f800fe1 0x9ee03cfc007e003f

def z566 : W := mkw 0x0000000100008200 0x0000000004000208 0xc000000700038e05 0x0f0000001c000e38

def z567 : W := mkw 0x00222e0600000000 0x200088b818000000 0x00003f0700000024 0x040000fc1c000000

def z568 : W := mkw 0x7fccf4a000000000 0x11ff33d280000000 0x7ffffff800000038 0x0dffffffe0000000

def z569 : W := mkw 0x2800240012000100 0x08a0009000480004 0x300038001c0001c0 0x10c000e000700007

def z570 : W := mkw 0x80223fef00a48fc6 0x2e0088ffbc02923f 0x00003fff00000ffc 0x140000fffc00003f

def z571 : W := mkw 0x1744c00000000000 0x105d130000000000 0x0700c00000000000 0x001c030000000000

def z572 : W := mkw 0x000000001a500182 0x0c00000000694006 0x000000001c0001c0 0x1000000000700007

def z573 : W := mkw 0xe8bb2f5f77a79f54 0xaba2ecbd7dde9e7d 0xf8ff3fffff838fff 0x9fe3fcfffffe0e3f

def z574 : W := mkw 0x1575d8c5ad6bf6c8 0x0455d76316b5afdb 0xfffff8c7ffffffd7 0xffffffe31fffffff

def z575 : W := mkw 0x55fdd8c5ad6bf6c9 0x9557f76316b5afdb 0xf4fff8c7fc63ffd7 0x3fd3ffe31ff18fff

def z576 : W := mkw 0x011540001f5b6001 0x80045500007d6d80 0xcf0fc0001ffff001 0xeb3c3f00007fffc0

def z577 : W := mkw 0x280025481af40d82 0x0ca00095206bd036 0xb8003f001ffc0fe1 0xdee000fc007ff03f

def z578 : W := mkw 0x7f8d40001b592001 0x91fe3500006d6480 0xbf0f00001ffc0001 0xcafc3c00007ff000

def z579 : W := mkw 0x1744c058687c7411 0x105d130161a1f1d0 0x0700c0f8e07c701a 0x601c0303e381f1c0

def z580 : W := mkw 0x8107435a41ad2c10 0x02041d0d6906b4b0 0x8f0f07f803fc0e39 0xce3c3c1fe00ff038

def z581 : W := mkw 0xffffca071f5be245 0xb3ffff281c7d6f89 0xffffc0071ffff005 0xebffff001c7fffc0

def z582 : W := mkw 0x3e0035a012800900 0x08f800d6804a0024 0xbf003ff81f800ff9 0x9efc00ffe07e003f

def z583 : W := mkw 0x00223ef7e02096c8 0x640088fbdf80825b 0x00003fffe0000ffe 0x140000ffff80003f

def z584 : W := mkw 0xeb8f431a539d2811 0x93ae3d0c694e74a0 0x0b0f0738039c0028 0xc02c3c1ce00e7000

def z585 : W := mkw 0x80220a0700008244 0x220088281c000209 0x0000000700000004 0x000000001c000000

def z586 : W := mkw 0x7feeffb6d2800900 0x79ffbbfedb4a0024 0xffffffffff800fff 0x9ffffffffffe003f

def z587 : W := mkw 0x947199cdadeffed8 0x0651c66736b7bffb 0xf4f0f8c7ffffffd7 0xffd3c3e31fffffff

def z588 : W := mkw 0x8107421241092010 0x02041d0849042480 0x000f000000000000 0x00003c0000000000

def z589 : W := mkw 0x8107435b61adbe10 0x02041d0d6d86b6f8 0x0b0f07ffe39c0e3e 0xc42c3c1fff8e7038

def z590 : W := mkw 0xffefffb6d3810904 0xfbffbffedb4e0424 0x7fffffffe380003e 0x8dffffffff8e0000

def z591 : W := mkw 0x40e8880480000000 0x7103a22012000000 0x00f0000000000000 0x0003c00000000000

def z592 : W := mkw 0xe8fbaf07b783db4c 0xaba3eebc1ede0f6d 0xf8ffff07ff83ffe7 0xbfe3fffc1ffe0fff

def z593 : W := mkw 0x8002270200800904 0x2a00089c08020024 0x0000070000000020 0x0000001c00000000

def z594 : W := mkw 0xfcfbbf8797838b44 0xabf3eefe1e5e0e2d 0xfcffffc7ff838ff7 0x9ff3ffff1ffe0e3f

def z595 : W := mkw 0x01044018400c2010 0x0004110061003080 0x03000038001c0008 0x400c0000e0007000

def z596 : W := mkw 0x147099cdace6dec8 0x0451c26736b39b7b 0xfff0ffffffffffff 0xffffc3ffffffffff

def z597 : W := mkw 0x0000010000800800 0x0000000400020020 0x8800070003800e21 0x8e20001c000e0038

def z598 : W := mkw 0x6888000000000000 0x01a2200000000000 0x78ff000000000000 0x09e3fc0000000000

def z599 : W := mkw 0x3e0010e81a740482 0x04f80043a069d012 0xbf0000f81ffc0019 0xcafc0003e07ff000

def z600 : W := mkw 0x0000014920a49e00 0x0000000524829278 0xcf00c7ffe3fffe3f 0xef3c031fff8ffff8

def z601 : W := mkw 0x94739bc7ade3dec8 0x0651ce6f1eb78f7b 0xfcffffc7ffe3fff7 0xbff3ffff1fff8fff

def z602 : W := mkw 0x6889000013010000 0x81a22400004c0400 0x080f000003800000 0x80203c00000e0000

def z603 : W := mkw 0x41ccc00000000000 0x1107330000000000 0x40ffc00000000000 0x0103ff0000000000

def z604 : W := mkw 0x3f44f5f8daf40d82 0x5cfd13d7e36bd036 0xbf00fff8fffc0ffb 0xdefc03ffe3fff03f

def z605 : W := mkw 0xffffdbdffffffed9 0x97ffff6f7ffffffb 0xffffffffffffffff 0xffffffffffffffff

def z606 : W := mkw 0x8003030201810800 0x02000c0c08060420 0x080f070003800020 0x80203c1c000e0000

def z607 : W := mkw 0x80221bdfe0a49ed8 0x0600886f7f82927b 0x00003fffe0000ffe 0x140000ffff80003f

def z608 : W := mkw 0x9577dad7ed6bf6d8 0x0655df6b5fb5afdb 0xf4fff8c7fc63ffd7 0x3fd3ffe31ff18fff

def z609 : W := mkw 0xffddc1493ffffe11 0x93ff770524fffff8 0xffffc0001ffffe01 0xebffff00007ffff8

def z610 : W := mkw 0x8107431a418d2810 0x02041d0c690634a0 0xcf0fc73803fff029 0xeb3c3f1ce00fffc0

def z611 : W := mkw 0x80223fc7a0a09fcc 0x2e0088ff1e82827f 0x00003fc7e0000ff6 0x140000ff1f80003f

def z612 : W := mkw 0x142018c5a86096c8 0x0450806316a1825b 0xb40038c7fc600fd7 0x1ed000e31ff1803f

def z613 : W := mkw 0x000035e81af40d82 0x0c0000d7a06bd036 0x80003ff81ffc0ff9 0xd60000ffe07ff03f

def z614 : W := mkw 0x003008452c62d6c8 0x0400c02114b18b5b 0xf0f038071c63ffc5 0x3fc3c0e01c718fff

def z615 : W := mkw 0x7ffffef7ff7bf6c9 0xf5fffffbdffdefdb 0xffffffffffffffff 0xffffffffffffffff

def z616 : W := mkw 0x00223ffec0a40d82 0x6c0088fffb029036 0x00003fffe0000ffe 0x140000ffff80003f

def z617 : W := mkw 0x8106435b60a49e10 0x0204190d6d829278 0x4f0fc7ffe0000e3e 0x0d3c3f1fff800038

def z618 : W := mkw 0xc1dfc35b65affe11 0x93077f0d6d96bff8 0xcfffc7ffe3fffe3f 0xef3fff1fff8ffff8

def z619 : W := mkw 0x80332f0717838b44 0xaa00ccbc1c5e0e2d 0x80003f071f838fe5 0x960000fc1c7e0e3f

def z620 : W := mkw 0x8106435b60acbe10 0x0204190d6d82b2f8 0x0700c7ffe07c7e3e 0x641c031fff81f1f8

def z621 : W := mkw 0x00200805a0009248 0x0000802016800249 0x00000007e0000006 0x000000001f800000

def z622 : W := mkw 0xffdfe7021fdb6905 0xbbff7f9c087f6da4 0xffffc7001ffff021 0xebffff1c007fffc0

def z623 : W := mkw 0x0104401040000000 0x0004110041000000 0x0700c0f8e000001a 0x001c0303e3800000

def z624 : W := mkw 0x7eeabea680000000 0x71fbaafa9a000000 0x78ff3f0700000024 0x0de3fcfc1c000000

def z625 : W := mkw 0x8002031a40840810 0x0200080c69021020 0x0000073800000028 0x0000001ce0000000

def z626 : W := mkw 0xe98f675b73adbf14 0xaba63d9d6dceb6fc 0xcf0fc7ffe3fffe3f 0xef3c3f1fff8ffff8

def z627 : W := mkw 0x0104400000082000 0x0004110000002080 0x0700c000007c7000 0x601c03000001f1c0

def z628 : W := mkw 0x688a260200000000 0x21a2289808000000 0x080f070000000020 0x00203c1c00000000

def z629 : W := mkw 0x1744d0b0c8586001 0x505d1342c3216180 0x0700c0f8e07c701a 0x601c0303e381f1c0

def z630 : W := mkw 0x7fddc1481fff6d83 0x9dff7705207ffdb6 0xffffc0001fffffc1 0xfbffff00007fffff

def z631 : W := mkw 0x141010c12c62d6c8 0x0450404304b18b5b 0xb40038c01c63ffd1 0x3ed000e300718fff

def z632 : W := mkw 0x7ef8ac041e524145 0xb9fbe2b010794905 0x30f038001c0001c0 0x10c3c0e000700007

def z633 : W := mkw 0x3e0035a812940902 0x08f800d6a04a5024 0x3f003ff8039c0038 0xccfc00ffe00e7000

def z634 : W := mkw 0xffffef0717838b44 0xbbffffbc1c5e0e2d 0xffffff071f838fe5 0x9ffffffc1c7e0e3f

def z635 : W := mkw 0x001000001e524001 0x8000400000794900 0x000000001c000000 0x0000000000700000

def z636 : W := mkw 0x7feefef7e02096c8 0x75ffbbfbdf80825b 0x7fffffffe0000ffe 0x1dffffffff80003f

def z637 : W := mkw 0xe8bb3fef17a78fc6 0xafa2ecffbc5e9e3f 0xf8ff3fff1f838ffd 0x9fe3fcfffc7e0e3f

def z638 : W := mkw 0x3f44f4b0c0000000 0x50fd13d2c3000000 0x3f00fff8e000003a 0x0cfc03ffe3800000

def z639 : W := mkw 0x1472bef7ec62d6c8 0x6451cafbdfb18b5b 0xf4f0fffffc63ffff 0x3fd3c3fffff18fff

def z640 : W := mkw 0x801101011fdbeb45 0x8a004404047f6fad 0x800000001fffffc1 0xf2000000007fffff

def z641 : W := mkw 0x7ef8bca496020144 0xf9fbe2f292580805 0x30f038001c0001c0 0x10c3c0e000700007

def z642 : W := mkw 0x2a0025681af40d82 0x0ca80095a06bd036 0x8b0007381ffc0fe9 0xd22c001ce07ff03f

def z643 : W := mkw 0x00708845a422d648 0x0001c22116908b59 0xc4f0c0c7e063fe17 0x2f13c3031f818ff8

def z644 : W := mkw 0x3e0034a01a500182 0x0cf800d280694006 0xbf0038001ffc01c1 0xdafc00e0007ff007

def z645 : W := mkw 0x003018c5a42296c8 0x0400c06316908a5b 0xf0f038c7fc038fd7 0x1fc3c0e31ff00e3f

def z646 : W := mkw 0xe8ab2f0713818b44 0xaba2acbc1c4e062d 0x080f3f0703800fe4 0x94203cfc1c0e003f

def z647 : W := mkw 0x6b9d40001f5b6001 0x91ae7500007d6d80 0x8b0f00001ffff001 0xe22c3c00007fffc0

def z648 : W := mkw 0x3e1135e81fff6d83 0x8cf844d7a07ffdb6 0xbf003ff81ffffff9 0xfefc00ffe07fffff

def z649 : W := mkw 0x001000012402d248 0x0000400004900b49 0x000000000003f000 0x2000000000000fc0

def z650 : W := mkw 0xfe8b37ea1bf50d86 0xaffa2cdfa86fd436 0xbf0f3ff81ffc0ff9 0xdefc3cffe07ff03f

def z651 : W := mkw 0x7fdcc0001e524001 0x91ff730000794900 0x7fffc0001c000000 0x09ffff0000700000

def z652 : W := mkw 0x0000010800840800 0x0000000420021020 0x0b000738039c0028 0xc02c001ce00e7000

def z653 : W := mkw 0x3e0034e008600480 0x04f800d380218012 0xbf003ff81c600ff9 0x1efc00ffe071803f

def z654 : W := mkw 0x145180001f5b6001 0x80514600007d6d80 0xf4f0c0001ffff001 0xebd3c300007fffc0

def z655 : W := mkw 0x147098848c424000 0x0051c26212310900 0xf4f0f8c7fc63f017 0x2fd3c3e31ff18fc0

def z656 : W := mkw 0x7ffefeb6d6020144 0xf9fffbfadb580805 0x7ffffffffc0001fe 0x1dfffffffff00007

def z657 : W := mkw 0x3e0035e81af40d82 0x0cf800d7a06bd036 0x0f0007f803fc0038 0xc03c001fe00ff000

def z658 : W := mkw 0x7feefffec0a40c00 0x71ffbbfffb029030 0xffffffffe3fc0e3f 0xcfffffffff8ff038

def z659 : W := mkw 0x1774d8f5ec62d6c8 0x545dd363d7b18b5b 0xf7f0f8fffc63ffdf 0x3fdfc3e3fff18fff

def z660 : W := mkw 0x0304400000182001 0x100c110000006080 0x03000000001c0000 0x400c000000007000

def z661 : W := mkw 0x2a00242012100102 0x08a8009080484004 0x0000000000000000 0x0000000000000000

def z662 : W := mkw 0x7fdfe6325f5b6001 0xf1ff7f98c97d6d80 0xffffc7381ffff029 0xebffff1ce07fffc0

def z663 : W := mkw 0xe8bb0a0717038244 0xa3a2ec281c5c0e09 0xf8ff00071f838005 0x8be3fc001c7e0e00

def z664 : W := mkw 0x0106421240000000 0x0004190849000000 0x400fc007e0000006 0x01003f001f800000

def z665 : W := mkw 0xe9ffef17d7838b44 0xfba7ffbc5f5e0e2d 0xf8ffff07ff838fe7 0x9fe3fffc1ffe0e3f

def z666 : W := mkw 0x146098c4a8605488 0x0451826312a18152 0x74f0f8c7e0607016 0x2dd3c3e31f8181c0

def z667 : W := mkw 0x0000004000200400 0x0000000100008010 0x840000c000600e11 0x0e10000300018038

def z668 : W := mkw 0x7fddc0001f5b6001 0x91ff7700007d6d80 0x3bff00001f9c0000 0xc0effc00007e7000

def z669 : W := mkw 0x81374b5f65afbe50 0x0204dd2d7d96bef9 0xffffffffffffffff 0xffffffffffffffff

def z670 : W := mkw 0x9567dbdfe1adbe10 0x02559f6f7f86b6f8 0xffffffffe3fffe3f 0xefffffffff8ffff8

def z671 : W := mkw 0xc1bf4b5f65afbe54 0xa306fd2d7d96bef9 0xcfffc7ffe3fffe3f 0xef3fff1fff8ffff8

def z672 : W := mkw 0x8003035b61a59e10 0x02000c0d6d869678 0xc80f07ffe3838e3f 0x8f203c1fff8e0e38

def z673 : W := mkw 0xe9af6f5f61adbe10 0x23a6bdbd7d86b6f8 0xffffffffe3fffe3f 0xefffffffff8ffff8

def z674 : W := mkw 0x145080412c62d600 0x0051420104b18b58 0xf4f0c0c7fc63fe17 0x2fd3c3031ff18ff8

def z675 : W := mkw 0x145090c0ac625488 0x0451424302b18952 0xf4f0c0c0fc63f013 0x2bd3c30303f18fc0

def z676 : W := mkw 0x7fccd0b0c0000000 0x51ff3342c3000000 0x7fffc0f8e000001a 0x09ffff03e3800000

def z677 : W := mkw 0x801101413fe3dfcc 0x8e00440504ff8f7f 0x800000001fe3ffc1 0xb2000000007f8fff

def z678 : W := mkw 0x0000000000000000 0x0000000000000000 0x0f0007f800000038 0x0c3c001fe0000000

def z679 : W := mkw 0x147098c48c6244c8 0x0451c26312318913 0xb4f038c01c600fd1 0x1ed3c0e30071803f

def z680 : W := mkw 0x8003035b61adbe10 0x02000c0d6d86b6f8 0x800007ffe3fffe3f 0xe600001fff8ffff8

def z681 : W := mkw 0xe9ffef07178beb45 0xbba7ffbc1c5e2fad 0xf8ffff071f83ffe5 0xbfe3fffc1c7e0fff

def z682 : W := mkw 0x3c70bdc5bee2dfc8 0x0cf1c2f716fb8b7f 0xfcf0ffc7ffe3fff7 0xbff3c3ff1fff8fff

def z683 : W := mkw 0x7fddc0587f7f7411 0x91ff770161fdfdd0 0xffffc0f8fffff01b 0xebffff03e3ffffc0

def z684 : W := mkw 0x144090c1a860d688 0x0451024306a1835a 0xc400c0c7e063fe17 0x2f1003031f818ff8

def z685 : W := mkw 0x0000010012800900 0x08000004004a0024 0x800000001f800fc1 0x92000000007e003f

def z686 : W := mkw 0x7ffefeb6cc424000 0x71fffbfadb310900 0xfffffffffc63f03f 0x2ffffffffff18fc0

def z687 : W := mkw 0x7e9900001f530000 0x81fa6400007d4c00 0xffff00001fff8001 0xcbfffc00007ffe00

def z688 : W := mkw 0x001100413f7bf6c9 0x8400440104fdefdb 0x800000001fffffc1 0xf2000000007fffff

def z689 : W := mkw 0x003018c5ac62d6c8 0x0400c06316b18b5b 0x800038c7fc63ffd7 0x360000e31ff18fff

def z690 : W := mkw 0x7ef8bca48c4240c8 0x75fbe2f292310903 0x30f038001c0001c0 0x10c3c0e000700007

def z691 : W := mkw 0x7fdfc2125f5b6001 0x91ff7f08497d6d80 0xffffc7fffffff03f 0xefffff1fffffffc0

def z692 : W := mkw 0x7feefefee02c3410 0x71ffbbfbfb80b0d0 0x7fffffffe07c703e 0x6dffffffff81f1c0

def z693 : W := mkw 0x7ffdfdedbfffffcb 0x9dfff7f7b6ffffff 0xffffffffffffffff 0xffffffffffffffff

def z694 : W := mkw 0x0020080400000000 0x0000802010000000 0x70f0380700000004 0x0dc3c0e01c000000

def z695 : W := mkw 0xa8222f0712808b44 0x2aa088bc1c4a022d 0xb8003f071f800fe5 0x9ee000fc1c7e003f

def z696 : W := mkw 0x146098c5a0209600 0x0051826316808258 0xf4f0f8c7e063fe17 0x2fd3c3e31f818ff8

def z697 : W := mkw 0x8002035b60a49e10 0x0200080d6d829278 0xc400c7ffe063fe3f 0x2f10031fff818ff8

def z698 : W := mkw 0x3c0035c01ae00d80 0x0cf000d7006b8036 0xbc003fc01fe00ff1 0x9ef000ff007f803f

def z699 : W := mkw 0x0144c00000086001 0x1005130000002180 0x0000c00000007000 0x20000300000001c0

def z700 : W := mkw 0x41fdc805a50bf249 0x9107f72016942fc9 0x40ffc007e003f006 0x2103ff001f800fc0

def z701 : W := mkw 0x8105414921adbe10 0x020415052486b6f8 0xcf0fc00003fffe01 0xeb3c3f00000ffff8

def z702 : W := mkw 0x2a00256812b40d02 0x08a80095a04ad034 0x8f0007f803fc0e39 0xce3c001fe00ff038

def z703 : W := mkw 0x3e0001481af40d82 0x0cf80005206bd036 0xbf0000001ffc0fc1 0xdafc0000007ff03f

def z704 : W := mkw 0x8107431a418d2810 0x02041d0c690634a0 0x4f0fc7ffe39c003e 0xcd3c3f1fff8e7000

def z705 : W := mkw 0x7fcef6b2c0000000 0x71ff3bdacb000000 0x0f0fc7f8e000003a 0x003c3f1fe3800000

def z706 : W := mkw 0x0010000004020000 0x0000400000100800 0xf0f000001c038001 0x0bc3c00000700e00

def z707 : W := mkw 0xe8bb2f0737839b44 0xaba2ecbc1cde0e6d 0xf8ffff07ff83ffe7 0xbfe3fffc1ffe0fff

def z708 : W := mkw 0x140011c81af40d82 0x0c500047206bd036 0xbf003ff81ffc0ff9 0xdefc00ffe07ff03f

def z709 : W := mkw 0xfeda835b7ef6de11 0x93fb6a0d6dfbdb78 0x30f007fffc000e3e 0x04c3c01ffff00038

def z710 : W := mkw 0x2a70ad2db696db4a 0x08a9c2b4b6da5b6d 0x4bf0c73fe39ff02e 0xe12fc31cff8e7fc0

def z711 : W := mkw 0x7feefeb6c8404000 0x71ffbbfadb210100 0x7fffffffe060703e 0x2dffffffff8181c0

def z712 : W := mkw 0xc1ffca17e50bf259 0x9307ff285f942fc9 0x40ffc007e003f006 0x2103ff001f800fc0

def z713 : W := mkw 0x7fcdc0001b592000 0x11ff3700006d6480 0xffffc0001ffff001 0xebffff00007fffc0

def z714 : W := mkw 0xe8bb0a0717038244 0xa3a2ec281c5c0e09 0xf8ff38071f838fc5 0x9fe3fce01c7e0e3f

def z715 : W := mkw 0xe8bb2f0717838b44 0xaba2ecbc1c5e0e2d 0xfcffff071fe3ffe5 0xbff3fffc1c7f8fff

def z716 : W := mkw 0x41ddf5e805af6d83 0x9d0777d7a016bdb6 0x40fffff80003fff8 0x3503ffffe0000fff

def z717 : W := mkw 0xe8bb2f07178bab44 0xaba2ecbc1c5e2ead 0xf8ff3f071fffffe5 0xffe3fcfc1c7fffff

def z718 : W := mkw 0x6888250012800900 0x09a22094004a0024 0xf8ff3f001f800fe1 0x9fe3fcfc007e003f

def z719 : W := mkw 0x7feefeb6d2100000 0x71ffbbfadb484000 0x7fffffffe39c003e 0xcdffffffff8e7000

def z720 : W := mkw 0x8011014925afbe54 0x820044052496bef9 0x8000000003fffe01 0xe2000000000ffff8

def z721 : W := mkw 0x7feefeb6c0000000 0x71ffbbfadb000000 0xffffffffe063f03f 0x2fffffffff818fc0

def z722 : W := mkw 0x9755d1b1d7838b44 0xda5d5746c75e0e2d 0x8700c0f8ff838fdb 0x921c0303e3fe0e3f

def z723 : W := mkw 0xe8bb0b0717838a40 0x83a2ec2c1c5e0e29 0xf8ff3f071f838fe5 0x9fe3fcfc1c7e0e3f

def z724 : W := mkw 0xeabb2f0717938b45 0xbbaaecbc1c5e4e2d 0xf8ff3f071f838fe5 0x9fe3fcfc1c7e0e3f

def z725 : W := mkw 0x7feefeb6d2000000 0x71ffbbfadb480000 0xffffffffff80003f 0x8ffffffffffe0000

def z726 : W := mkw 0x3e40b5e81af44d83 0x1cf902d7a06bd136 0xbf003ff81ffc0ff9 0xdefc00ffe07ff03f

def z727 : W := mkw 0x1755c0000d5b6001 0x105d570000356d80 0xffffc0001ffff001 0xebffff00007fffc0

def z728 : W := mkw 0xfccbb7c2bbe15d8c 0xaff32edf0aef8576 0x0c0fc7c0e3e07032 0xa0303f1f038f81c0

def z729 : W := mkw 0x80222f4f20a49f54 0x2a0088bd3c82927d 0x00003f0700000fe4 0x140000fc1c00003f

def z730 : W := mkw 0xeabb2f2717938b46 0xabaaecbc9c5e4e2d 0xf8ff3f071f838fe5 0x9fe3fcfc1c7e0e3f

def z731 : W := mkw 0x2a00256812b40d02 0x08a80095a04ad034 0xbf003ff81ffc0ff9 0xdefc00ffe07ff03f

def z732 : W := mkw 0x7feefeb6c0000000 0x71ffbbfadb000000 0xffffffffe3fc003f 0xcfffffffff8ff000

def z733 : W := mkw 0x00333eb6df5b6001 0xe000ccfadb7d6d80 0x80003ffffffff03f 0xe60000ffffffffc0

def z734 : W := mkw 0x140035e808e40d82 0x0c5000d7a0239036 0xbf003ff81ffc0ff9 0xdefc00ffe07ff03f

def z735 : W := mkw 0x7feefeb6c0000000 0x71ffbbfadb000000 0x70ffffffe000003e 0x05c3ffffff800000

def z736 : W := mkw 0x419d4000050b2000 0x8106750000142c80 0xcfffc00003fff001 0xeb3fff00000fffc0

def z737 : W := mkw 0x9766ef0708d8eb45 0x3a5d9bbc1c2363ad 0x0700ff07007c7fe4 0x741c03fc1c01f1ff

def z738 : W := mkw 0x3f66feb6c0000000 0x00fd9bfadb000000 0x7fffffffe000003e 0x0dffffffff800000

def z739 : W := mkw 0xe8bb2f07179bab45 0xaba2ecbc1c5e6ead 0xf8ff3f071f9f8fe5 0xdfe3fcfc1c7e7e3f

def z740 : W := mkw 0xe8bb2f0705838a40 0x23a2ecbc1c160e29 0xf8ff3f071f838fe5 0x9fe3fcfc1c7e0e3f

def z741 : W := mkw 0x7fddf4b0df5b6001 0xd1ff77d2c37d6d80 0xfffffff8fffff03b 0xefffffffe3ffffc0

def z742 : W := mkw 0x6bddc000171b6001 0x91af7700005c6d80 0xcfffc00003fff001 0xeb3fff00000fffc0

def z743 : W := mkw 0x6bad58c5b339b6c9 0x95aeb56316cce6db 0x0b0f38c7e39c0fd6 0xd42c3ce31f8e703f

def z744 : W := mkw 0x41ddc0001f5b6001 0x91077700007d6d80 0xcfffc0001ffff001 0xeb3fff00007fffc0

def z745 : W := mkw 0x698e421240000000 0x01a6390849000000 0x7fffc7ffe000003e 0x0dffff1fff800000

def z746 : W := mkw 0x68b92c0517038344 0xa9a2e4b0145c0e0d 0xf8ff38071f838fc5 0x9fe3fce01c7e0e3f

def z747 : W := mkw 0x7fecfca480000000 0x11ffb3f292000000 0x7fffffffe000003e 0x0dffffffff800000

def z748 : W := mkw 0x7ef8bca49e5241ca 0x7dfbe2f292794907 0x30f038001c0001c0 0x10c3c0e000700007

def z749 : W := mkw 0x7fcdc00009596001 0x11ff370000256580 0xffffc00003fff001 0xebffff00000fffc0

def z750 : W := mkw 0x7fddc0001f5b6001 0x91ff7700007d6d80 0xffffc7f81ffff039 0xefffff1fe07fffc0

def z751 : W := mkw 0x1744d0e808740482 0x145d1343a021d012 0x0700c0f8007c0018 0x401c0303e001f000

def z752 : W := mkw 0x1744d0d8e87c7499 0x145d134363a1f1d2 0x0700c0f8e07c701a 0x601c0303e381f1c0

def z753 : W := mkw 0x801101492deffe10 0x0200440524b7bff8 0x800000001ffffe01 0xe2000000007ffff8

def z754 : W := mkw 0xe8bb2f1f57878b54 0xaba2ecbc7d5e1e2d 0xf8ff3f3f1f838fed 0x9fe3fcfcfc7e0e3f

def z755 : W := mkw 0x147098cdac76d6ca 0x0451c26336b1db5b 0xf4f0f8c7fc7fffd7 0x7fd3c3e31ff1ffff

def z756 : W := mkw 0x6b9e66736c62d6c8 0x75ae7999cdb18b5b 0x8b0f07381c63ffe9 0x322c3c1ce0718fff

def z757 : W := mkw 0xe8bb2f0f17978b46 0xaba2ecbc3c5e5e2d 0xf8ff3f071f9f8fe5 0xdfe3fcfc1c7e7e3f

def z758 : W := mkw 0xe8bb2f3757838b44 0xeba2ecbcdd5e0e2d 0xf8ff3f3f1f838fed 0x9fe3fcfcfc7e0e3f

def z759 : W := mkw 0x167098e5ac62d6c8 0x0459c26396b18b5b 0xf7f0f8fffc63ffdf 0x3fdfc3e3fff18fff

def z760 : W := mkw 0x6beefeb6c0000000 0x71afbbfadb000000 0x4bffffffe000003e 0x052fffffff800000

def z761 : W := mkw 0x69bc6c5c762e3554 0xa9a6f1b171d8b8d5 0x37f0f8f8fc7c71da 0x70dfc3e3e3f1f1c7

def z762 : W := mkw 0x2800250812840900 0x08a00094204a1024 0xbb003f381f9c0fe9 0xdeec00fce07e703f

def z763 : W := mkw 0x7feeda96c0000000 0x11ffbb6a5b000000 0x7fffffffe000003e 0x0dffffffff800000

def z764 : W := mkw 0x41eecb5edaf40d82 0x7d07bb2d7b6bd036 0xc0ffc007fffc0fc7 0xd303ff001ffff03f

def z765 : W := mkw 0xfee9bdeda1adbe10 0x73fba6f7b686b6f8 0xb0f0380003fffe01 0xe2c3c0e0000ffff8

def z766 : W := mkw 0x147098c48c624480 0x0451c26312318912 0xf4f0f8c7fc63ffd7 0x3fd3c3e31ff18fff

def z767 : W := mkw 0x3e0035e8baf41d8a 0x0cf800d7a2ebd076 0xbf003ff8fffc0ffb 0xdefc00ffe3fff03f

def z768 : W := mkw 0x41ddc000050b6001 0x9107770000142d80 0xc0ffc00003fff001 0xe303ff00000fffc0

def z769 : W := mkw 0x55ddc0001f5b6001 0x91577700007d6d80 0xf4ffc0001ffff001 0xebd3ff00007fffc0

def z770 : W := mkw 0x1544d0d0e8687498 0x0455134343a1a1d2 0x0400c0c0e0607012 0x20100303038181c0

def z771 : W := mkw 0x1544d0d0e8605488 0x0455134343a18152 0x0700c0f8e060701a 0x201c0303e38181c0

def z772 : W := mkw 0x147098858c42c240 0x0051c26216310b09 0xf4f0f8c7fc63ffd7 0x3fd3c3e31ff18fff

def z773 : W := mkw 0x1544d0c0a8687488 0x0455134302a1a1d2 0x0700c0c0e07c7012 0x601c03030381f1c0

def z774 : W := mkw 0x7dddc0001f4b6000 0x81f77700007d2d80 0xffffc0001ffff001 0xebffff00007fffc0

def z775 : W := mkw 0x14708805ac42d248 0x0051c22016b10b49 0xf4f0f807fc63ffc7 0x3fd3c3e01ff18fff

def z776 : W := mkw 0xa8332f0717838b40 0x0aa0ccbc1c5e0e2d 0xf8ff3f071f838fe5 0x9fe3fcfc1c7e0e3f

def z777 : W := mkw 0x8011014937a79f54 0x8a00440524de9e7d 0x800000001f838fc1 0x92000000007e0e3f

def z778 : W := mkw 0x40aa3eb6c0000000 0x6102a8fadb000000 0x40ff3fffe000003e 0x0503fcffff800000

def z779 : W := mkw 0x8003034b21a59e00 0x02000c0d2c869678 0xcf0fc7ffe3fffe3f 0xef3c3f1fff8ffff8

def z780 : W := mkw 0xe8b9090517838b44 0x8ba2e424145e0e2d 0xf8ff38071f838fc5 0x9fe3fce01c7e0e3f

def z781 : W := mkw 0xe8bb2f0717838b44 0xaba2ecbc1c5e0e2d 0xb8ff3f001f838fe1 0x92e3fcfc007e0e3f

def z782 : W := mkw 0x280025481af40d82 0x0ca00095206bd036 0xbf003ff81ffc0ff9 0xdefc00ffe07ff03f

def z783 : W := mkw 0x7feefeb6c8500082 0x75ffbbfadb214002 0x7fffffffe000003e 0x0dffffffff800000

def z784 : W := mkw 0x68b92d0517838b40 0x89a2e4b4145e0e2d 0xf8ff3f071f838fe5 0x9fe3fcfc1c7e0e3f

def z785 : W := mkw 0x00223fffe0a49fca 0x6c0088ffff82927f 0x00003fffe0000ffe 0x140000ffff80003f

def z786 : W := mkw 0x3e0035e83af45d8a 0x0cf800d7a0ebd176 0xbf003ff81ffc7ff9 0xfefc00ffe07ff1ff

def z787 : W := mkw 0xe8b92d0517838b44 0xaba2e4b4145e0e2d 0xf8ff38001f838fc1 0x9be3fce0007e0e3f

def z788 : W := mkw 0x7fddd0a09f5b6001 0xd1ff7742827d6d80 0xffffc0001ffff001 0xebffff00007fffc0

def z789 : W := mkw 0x7feefeb6c8404088 0x75ffbbfadb210102 0x7fffffffe000003e 0x0dffffffff800000

def z790 : W := mkw 0x146098c5a8609680 0x0451826316a1825a 0xf4f0f8c7fc63ffd7 0x3fd3c3e31ff18fff

def z791 : W := mkw 0xc1ffca17650bf255 0xb307ff285d942fc9 0x40ffc007e003f006 0x2103ff001f800fc0

def z792 : W := mkw 0x7feefeb6da500000 0x71ffbbfadb694000 0x7ffffffffc00003e 0x0dfffffffff00000

def z793 : W := mkw 0x7feefeb6c8500000 0x71ffbbfadb214000 0x7fffffffe07c003e 0x4dffffffff81f000

def z794 : W := mkw 0x69eeee16c0000000 0x71a7bbb85b000000 0x7fffffffe000003e 0x0dffffffff800000

def z795 : W := mkw 0x1766dab6c0000000 0x505d9b6adb000000 0x7fffffffe000003e 0x0dffffffff800000

def z796 : W := mkw 0x2a0035e812b40d82 0x0ca800d7a04ad036 0xbb003ff81f9c0ff9 0xdeec00ffe07e703f

def z797 : W := mkw 0x1544d0c0a8687489 0x1455134302a1a1d2 0x0400c0c0e0607012 0x20100303038181c0

def z798 : W := mkw 0xeb8f673a538d2914 0xfbae3d9ce94e34a4 0x0b0f0738039c0028 0xc02c3c1ce00e7000

def z799 : W := mkw 0x6899000017030000 0x81a26400005c0c00 0xf8ff38001f838fc1 0x9fe3fce0007e0e3f

def z800 : W := mkw 0x8107435b61adbf54 0x0a041d0d6d86b6fd 0xcf0fc7ffe3ffffff 0xff3c3f1fff8fffff

def z801 : W := mkw 0x7feefeb6c0000144 0x79ffbbfadb000005 0x7fffffffe00001fe 0x1dffffffff800007

def z802 : W := mkw 0x80223fffe0a49f54 0x6a0088ffff82927d 0x00003fffe0000ffe 0x140000ffff80003f

def z803 : W := mkw 0x00708845ac62d6c8 0x0401c22116b18b5b 0xf0f0f807fc63ffc7 0x3fc3c3e01ff18fff

def z804 : W := mkw 0x1744d0f8e87c749a 0x045d1343e3a1f1d2 0x0700c0f8e07c701a 0x601c0303e381f1c0

def z805 : W := mkw 0x80220b5f60a49e50 0x0200882d7d829279 0x00003fffe0000ffe 0x140000ffff80003f

def z806 : W := mkw 0x7ef8bca49e524183 0xfdfbe2f292794906 0x30f038001c0001c0 0x10c3c0e000700007

def z807 : W := mkw 0x14709885a402d248 0x0051c26216900b49 0xf4f0f8c7fc03ffd7 0x3fd3c3e31ff00fff

def z808 : W := mkw 0x41cdc00001092000 0x1107370000042480 0xcfffc00003fff001 0xeb3fff00000fffc0

def z809 : W := mkw 0xe98f671253892914 0xaba63d9c494e24a4 0x080f070003800020 0x80203c1c000e0000

def z810 : W := mkw 0x7ed980001f534000 0x81fb6600007d4d00 0xffffc0001ffff001 0xebffff00007fffc0

def z811 : W := mkw 0xe8bb2f0717838b44 0xaba2ecbc1c5e0e2d 0xffff3f071fff8fe5 0xdffffcfc1c7ffe3f

def z812 : W := mkw 0x3f55c0001f5b6000 0x00fd5700007d6d80 0xffffc0001ffff001 0xebffff00007fffc0

def z813 : W := mkw 0xd6bb1aef0d7786c6 0xa75aec6bbc35de1b 0x47ff00ff007f801c 0x411ffc03fc01fe00

def z814 : W := mkw 0x7feefeb6c0000182 0x7dffbbfadb000006 0x7fffffffe00001fe 0x1dffffffff800007

def z815 : W := mkw 0x80223fffe0a49f92 0x6e0088ffff82927e 0x00003fffe0000ffe 0x140000ffff80003f

def z816 : W := mkw 0x7fddd0801f5b6081 0x95ff7742007d6d82 0xfffff8001ffff1c1 0xfbffffe0007fffc7

def z817 : W := mkw 0x6bae6e3640000000 0x71aeb9b8d9000000 0x7fffffffe000003e 0x0dffffffff800000

def z818 : W := mkw 0x7feefeb6da586001 0x71ffbbfadb696180 0xfffffffffffc703f 0xeffffffffffff1c0

def z819 : W := mkw 0x7fddc0001f5b6001 0x91ff7700007d6d80 0x4fffc00003fff000 0xe13fff00000fffc0

def z820 : W := mkw 0x8107435b61adbe10 0x02041d0d6d86b6f8 0xff0fffffffffffff 0xfffc3fffffffffff

def z821 : W := mkw 0x2a0025681af40d82 0x0ca80095a06bd036 0xbb003f381ffc0fe9 0xdeec00fce07ff03f

def z822 : W := mkw 0x57ddc0000d5b6001 0x915f770000356d80 0xcfffc00003fff001 0xeb3fff00000fffc0

def z823 : W := mkw 0x55eeda96c0000000 0x7157bb6a5b000000 0x7fffffffe000003e 0x0dffffffff800000

def z824 : W := mkw 0x7feefeb6c0000000 0x71ffbbfadb000000 0x3bff3fffe000003e 0x04effcffff800000

def z825 : W := mkw 0x7feefeb6d2000100 0x79ffbbfadb480004 0x7ffffffffc0001fe 0x1dfffffffff00007

def z826 : W := mkw 0x7fddc0000d4b6000 0x11ff770000352d80 0xffffc0001ffff001 0xebffff00007fffc0

def z827 : W := mkw 0x69eefeb6c0000000 0x71a7bbfadb000000 0x78ffffffe000003e 0x0de3ffffff800000

def z828 : W := mkw 0x1744d0f8c87c6483 0x545d1343e321f192 0x0700c0f8e07c701a 0x601c0303e381f1c0

def z829 : W := mkw 0x167098e5ac62d6c8 0x5459c26396b18b5b 0xf4f0f8c7fc63ffd7 0x3fd3c3e31ff18fff

def z830 : W := mkw 0x68990000170b2000 0x81a26400005c2c80 0xf8ff00001ffff001 0xebe3fc00007fffc0

def z831 : W := mkw 0x8107435b61adbed8 0x06041d0d6d86b6fb 0xcf0fc7ffe3ffffff 0xff3c3f1fff8fffff

def z832 : W := mkw 0x7cd980001f5b6001 0x81f36600007d6d80 0xfcffc0001ffff001 0xebf3ff00007fffc0

def z833 : W := mkw 0x280035e812a40d82 0x0ca000d7a04a9036 0xbf003ff81ffc0ff9 0xdefc00ffe07ff03f

def z834 : W := mkw 0x68aa2e1640000000 0x21a2a8b859000000 0x78ff3fffe000003e 0x0de3fcffff800000

def z835 : W := mkw 0xe8ab2f0613810904 0xaba2acbc184e0424 0xf8ff3f071f800fe5 0x9fe3fcfc1c7e003f

def z836 : W := mkw 0xe8bb2f17d7838b44 0xeba2ecbc5f5e0e2d 0xf8ff3f07ff838fe7 0x9fe3fcfc1ffe0e3f

def z837 : W := mkw 0x7fddc0001f5b6183 0x9dff7700007d6d86 0xffffc0001ffff1c1 0xfbffff00007fffc7

def z838 : W := mkw 0x7deefe96c0000000 0x21f7bbfa5b000000 0x7fffffffe000003e 0x0dffffffff800000

def z839 : W := mkw 0x147098c5ac62d6c8 0x0451c26316b18b5b 0x70f0f8c7fc03ffd6 0x35c3c3e31ff00fff

def z840 : W := mkw 0x007098c5a422d6c8 0x0401c26316908b5b 0xf0f0f8c7fc03ffd7 0x3fc3c3e31ff00fff

def z841 : W := mkw 0xe8aa2f0712808b44 0x2ba2a8bc1c4a022d 0xf8ff3f071f800fe5 0x9fe3fcfc1c7e003f

def z842 : W := mkw 0x1744d0e8a87c748b 0x145d1343a2a1f1d2 0x0700c0f8e07c701a 0x601c0303e381f1c0

def z843 : W := mkw 0x7fdde4001f5b6105 0xb9ff7790007d6d84 0xffffc0001ffff001 0xebffff00007fffc0

def z844 : W := mkw 0x7fcef6b240000000 0x11ff3bdac9000000 0x7fffffffe000003e 0x0dffffffff800000

def z845 : W := mkw 0x68b92d0417830944 0xa9a2e4b4105e0c25 0xf8ff3f001f838fe1 0x9fe3fcfc007e0e3f

def z846 : W := mkw 0xe8ba2f0716828b44 0xaba2e8bc1c5a0a2d 0x78ff3f071c000fe4 0x1de3fcfc1c70003f

def z847 : W := mkw 0x8107431a418d2810 0x02041d0c690634a0 0xcf0fc7ffe3fff03f 0xef3c3f1fff8fffc0

def z848 : W := mkw 0xe8bb2f07178beb45 0xaba2ecbc1c5e2fad 0xf8ff3f071f83ffe5 0xbfe3fcfc1c7e0fff

def z849 : W := mkw 0x3e0025481af40d00 0x08f80095206bd034 0xbf003ff81ffc0ff9 0xdefc00ffe07ff03f

def z850 : W := mkw 0x699d40001f5b6001 0x81a67500007d6d80 0xffffc0001ffff001 0xebffff00007fffc0

def z851 : W := mkw 0x68b8080504028240 0x01a2e02014100a09 0xf8ff38071c038fc5 0x1fe3fce01c700e3f

def z852 : W := mkw 0xc0bb2f0705838b44 0xab02ecbc1c160e2d 0xf0ff3f071c038fe5 0x1fc3fcfc1c700e3f

def z853 : W := mkw 0x80223fff60a49fd6 0x2e0088fffd82927f 0x00003fffe0000ffe 0x140000ffff80003f

def z854 : W := mkw 0x7fae7eb640000000 0x21feb9fad9000000 0x7fffffffe000003e 0x0dffffffff800000

def z855 : W := mkw 0x7feefeb6c0000000 0x71ffbbfadb000000 0xfffffffffc000fff 0x1ffffffffff0003f

def z856 : W := mkw 0x7eeabeb6c0000000 0x71fbaafadb000000 0x78ff3fffe000003e 0x0de3fcffff800000

def z857 : W := mkw 0x3e0035a01ad00900 0x08f800d6806b4024 0xbf003ff81ffc0ff9 0xdefc00ffe07ff03f

def z858 : W := mkw 0x7e8835e81af40d83 0x9dfa20d7a06bd036 0xbf003ff81ffc0ff9 0xdefc00ffe07ff03f

def z859 : W := mkw 0x1744d0f8e87c3492 0x545d1343e3a1f0d2 0x0700c0f8e07c701a 0x601c0303e381f1c0

def z860 : W := mkw 0x80220b5f60a49e54 0x2200882d7d829279 0x000007ffe0000e3e 0x0400001fff800038

def z861 : W := mkw 0x1566feb6c0000000 0x60559bfadb000000 0x7fffffffe000003e 0x0dffffffff800000

def z862 : W := mkw 0x7fcdc00013192001 0x91ff3700004c6480 0xffffc00003fff001 0xebffff00000fffc0

def z863 : W := mkw 0x145090c12c62d680 0x0451424304b18b5a 0xf4f0f8c7fc63ffd7 0x3fd3c3e31ff18fff

def z864 : W := mkw 0x801101493fffff55 0x8a00440524fffffd 0x800000001fffffc1 0xf2000000007fffff

def z865 : W := mkw 0x3e0035a812940902 0x08f800d6a04a5024 0xbf003ff81f9c0ff9 0xdefc00ffe07e703f

def z866 : W := mkw 0x1744d0f8e86c7498 0x545d1343e3a1b1d2 0x0700c0f8e07c701a 0x601c0303e381f1c0

def z867 : W := mkw 0x0000014800a40c00 0x0000000520029030 0xbf003ff81ffc0ff9 0xdefc00ffe07ff03f

def z868 : W := mkw 0xe8bb2e0717038344 0xaba2ecb81c5c0e0d 0xf0ff38071c038fc5 0x1fc3fce01c700e3f

def z869 : W := mkw 0x9577db9ecdcf68d8 0x0655df6e7b373da3 0x3bff3f381f9c01e8 0xd0effcfce07e7007

def z870 : W := mkw 0xe8bb2f0717838b44 0xaba2ecbc1c5e0e2d 0x70ff3f071c038fe4 0x15c3fcfc1c700e3f

def z871 : W := mkw 0x147098c5ac62d6c8 0x0451c26316b18b5b 0xfff0fffffc63ffff 0x3fffc3fffff18fff

def z872 : W := mkw 0x81374a17650bb250 0x0204dd285d942ec9 0x40ffc007e003f006 0x2103ff001f800fc0

def z873 : W := mkw 0x6bae7eb6c0000000 0x71aeb9fadb000000 0x7bff3fffe000003e 0x0deffcffff800000

def z874 : W := mkw 0x801101493fffff93 0x8e00440524fffffe 0x800000001fffffc1 0xf2000000007fffff

def z875 : W := mkw 0xe8bb2f0617830944 0xaba2ecbc185e0c25 0xb8ff3f001f800fe1 0x9ee3fcfc007e003f

def z876 : W := mkw 0x7e9900001f5b6001 0x81fa6400007d6d80 0xffff00001ffff001 0xebfffc00007fffc0

def z877 : W := mkw 0xeb8f673a539d2916 0xabae3d9ce94e74a4 0x0b0f0738039c0028 0xc02c3c1ce00e7000

def z878 : W := mkw 0x7ef8bca49e524145 0xf9fbe2f292794905 0x30f038001c0001c0 0x10c3c0e000700007

def z879 : W := mkw 0x1744d0c008786481 0x145d13430021e192 0x0700c0c0007c7010 0x601c03030001f1c0

def z880 : W := mkw 0x8107435b61adbf92 0x0e041d0d6d86b6fe 0xcf0fc7ffe3ffffff 0xff3c3f1fff8fffff

def z881 : W := mkw 0x3e0035e81af40d82 0x0cf800d7a06bd036 0xff00fff81ffffff9 0xfffc03ffe07fffff

def z882 : W := mkw 0x147098edac66d6ca 0x0451c263b6b19b5b 0xf4f0f8fffc63ffdf 0x3fd3c3e3fff18fff

def z883 : W := mkw 0x68ba2f0616820944 0xa9a2e8bc185a0825 0xf8ff3f071f800fe5 0x9fe3fcfc1c7e003f

def z884 : W := mkw 0xe8bb2f07b7839b4c 0xaba2ecbc1ede0e6d 0xf8ff3f07ff838fe7 0x9fe3fcfc1ffe0e3f

def z885 : W := mkw 0xe8bb2e0705038244 0xa3a2ecb81c140e09 0xf8ff3f071c038fe5 0x1fe3fcfc1c700e3f

def z886 : W := mkw 0x3e40b5e81af44d82 0x0cf902d7a06bd136 0xbf00fff81ffc7ff9 0xfefc03ffe07ff1ff

def z887 : W := mkw 0x80223fefa0a49fce 0x2e0088ffbe82927f 0x00003fffe0000ffe 0x140000ffff80003f

def z888 : W := mkw 0x7fcee63240000000 0x71ff3b98c9000000 0x7fffc7ffe000003e 0x0dffff1fff800000

def z889 : W := mkw 0x3e0025281ad40902 0x08f80094a06b5024 0xbf003f381ffc0fe9 0xdefc00fce07ff03f

def z890 : W := mkw 0x40b9080505038240 0x8102e42014140e09 0xf0ff38071c038fc5 0x1fc3fce01c700e3f

def z891 : W := mkw 0x010742536129b600 0x00041d094d84a6d8 0xcf0fc7ffe3fffe3f 0xef3c3f1fff8ffff8

def z892 : W := mkw 0x7f9d40001f5b2000 0x81fe7500007d6c80 0xffffc0001ffff001 0xebffff00007fffc0

def z893 : W := mkw 0x167098e5ac72d6ca 0x0459c26396b1cb5b 0xf4f0f8c7fc63ffd7 0x3fd3c3e31ff18fff

def z894 : W := mkw 0x57eefeb6c0000000 0x715fbbfadb000000 0x47ffffffe000003e 0x051fffffff800000

def z895 : W := mkw 0x68bb2f0617830900 0xa9a2ecbc185e0c24 0xf8ff3f071f838fe5 0x9fe3fcfc1c7e0e3f

def z896 : W := mkw 0x69ddc000170b6001 0x91a77700005c2d80 0xffffc0001ffff001 0xebffff00007fffc0

def z897 : W := mkw 0x1744d0c0a8605488 0x145d134302a18152 0x0700c0c0e0607012 0x201c0303038181c0

def z898 : W := mkw 0x3e0035e812a40d00 0x08f800d7a04a9034 0xbf003ff81ffc0ff9 0xdefc00ffe07ff03f

def z899 : W := mkw 0x8011014925affe11 0x820044052496bff8 0x8000000003fffe01 0xe2000000000ffff8

def z900 : W := mkw 0x6bddc0001f5b6001 0x91af7700007d6d80 0xcbffc0001ffff001 0xe32fff00007fffc0

def z901 : W := mkw 0x68bb2e0717038240 0xa1a2ecb81c5c0e09 0xf8ff3f071f838fe5 0x9fe3fcfc1c7e0e3f

def z902 : W := mkw 0x6beeee36c0000000 0x71afbbb8db000000 0x4fffc7ffe000003e 0x0d3fff1fff800000

def z903 : W := mkw 0x7fddc0105f5b6001 0x91ff7700417d6d80 0xffffc0f8fffff01b 0xebffff03e3ffffc0

def z904 : W := mkw 0x7ef8bca49e5241cb 0x9dfbe2f292794907 0x30f038001c0001c0 0x10c3c0e000700007

def z905 : W := mkw 0x3e0035e808e40c80 0x04f800d7a0239032 0xbf003ff81ffc0ff9 0xdefc00ffe07ff03f

def z906 : W := mkw 0x0107435a41ad2c00 0x00041d0d6906b4b0 0xcf0fc7ffe3fffe3f 0xef3c3f1fff8ffff8

def z907 : W := mkw 0xeb8f673a539d2913 0x9bae3d9ce94e74a4 0x0b0f0738039c0028 0xc02c3c1ce00e7000

def z908 : W := mkw 0x7feefeb6d2000104 0xf9ffbbfadb480004 0x7fffffffe000003e 0x0dffffffff800000

def z909 : W := mkw 0xe89b270317838b00 0x8ba26c9c0c5e0e2c 0xf8ff3f071f838fe5 0x9fe3fcfc1c7e0e3f

def z910 : W := mkw 0xe8bb2f1757838b44 0xaba2ecbc5d5e0e2d 0xf8ff3fffff838fff 0x9fe3fcfffffe0e3f

def z911 : W := mkw 0x7fddc0001f5b6145 0x99ff7700007d6d85 0xffffc0001ffff1c1 0xfbffff00007fffc7

def z912 : W := mkw 0x1744d0f8687c7493 0x145d1343e1a1f1d2 0x0700c0f8e07c701a 0x601c0303e381f1c0

def z913 : W := mkw 0xc1ffca17c50be245 0xf307ff285f142f89 0x40ffc007e003f006 0x2103ff001f800fc0

def z914 : W := mkw 0x147088452c62d640 0x0051c22114b18b59 0xf4f0f8c7fc63ffd7 0x3fd3c3e31ff18fff

def z915 : W := mkw 0xe8bb2f0f178fab54 0xaba2ecbc3c5e3ead 0xf8ff3f071f9f8fe5 0xdfe3fcfc1c7e7e3f

def z916 : W := mkw 0x698d400001092000 0x01a6350000042480 0xffffc00003fff001 0xebffff00000fffc0

def z917 : W := mkw 0x68ba2f0716828b40 0x29a2e8bc1c5a0a2d 0xf8ff3f071f838fe5 0x9fe3fcfc1c7e0e3f

def z918 : W := mkw 0x7feefeb6c0182001 0x71ffbbfadb006080 0x7fffffffe01c003e 0x4dffffffff807000

def z919 : W := mkw 0xc1ffca17e50bf258 0x7307ff285f942fc9 0x40ffc007e003f006 0x2103ff001f800fc0

def z920 : W := mkw 0x7feeca16c0000000 0x71ffbb285b000000 0x7fffc7ffe000003e 0x0dffff1fff800000

def z921 : W := mkw 0x80220b5fe0a49e10 0x6200882d7f829278 0x000007ffe0000e3e 0x0400001fff800038

def z922 : W := mkw 0x7feefeb6c0000000 0x71ffbbfadb000000 0x4fffc7ffe000003e 0x013fff1fff800000

def z923 : W := mkw 0x80330a0705038240 0x0200cc281c140e09 0xf0ff38071c038fc5 0x1fc3fce01c700e3f

def z924 : W := mkw 0x7ec8b5e81af40d82 0x1dfb22d7a06bd036 0xbff03ff81ffc0ff9 0xdeffc0ffe07ff03f

def z925 : W := mkw 0x7feefeb6c00000c8 0x75ffbbfadb000003 0x7fffffffe00001fe 0x1dffffffff800007

def z926 : W := mkw 0x80223fffe0a49ed8 0x660088ffff82927b 0x00003fffe0000ffe 0x140000ffff80003f

def z927 : W := mkw 0x01154000050b2000 0x0004550000142c80 0xffffc0001ffff001 0xebffff00007fffc0

def z928 : W := mkw 0x7feefeb6c0086001 0x71ffbbfadb002180 0x7fffffffe000703e 0x2dffffffff8001c0

def z929 : W := mkw 0x7feeee1640000000 0x31ffbbb859000000 0x7fffffffe000003e 0x0dffffffff800000

def z930 : W := mkw 0x80222f5f60a49e10 0x220088bd7d829278 0x00003fffe0000e3e 0x040000ffff800038

def z931 : W := mkw 0x3e0035e81af40d82 0x0cf800d7a06bd036 0xff00fffffffc0fff 0xdffc03fffffff03f

def z932 : W := mkw 0x409900001f5b6001 0x81026400007d6d80 0xc0ff00001ffff001 0xe303fc00007fffc0

def z933 : W := mkw 0x41eeca16c0000000 0x7107bb285b000000 0x40ffc7ffe000003e 0x0503ff1fff800000

def z934 : W := mkw 0x7fdde4001f5b6101 0x99ff7790007d6d84 0xfffff8001ffff1c1 0xfbffffe0007fffc7

def z935 : W := mkw 0x0107425a612d3410 0x00041d096984b4d0 0xcf0fc7ffe3fff03f 0xef3c3f1fff8fffc0

def z936 : W := mkw 0x80223fffe0a49fda 0x0e0088ffff82927f 0x00003fffe0000ffe 0x140000ffff80003f

def z937 : W := mkw 0xe8bb2f1777839b54 0xaba2ecbc5dde0e6d 0xf8ff3f07ff838fe7 0x9fe3fcfc1ffe0e3f

def z938 : W := mkw 0x7fddc0001f5b6001 0x91ff7700007d6d80 0xf0ffc0001ffff001 0xe3c3ff00007fffc0

def z939 : W := mkw 0x0166ca16c0000000 0x00059b285b000000 0x4fffc7ffe000003e 0x0d3fff1fff800000

def z940 : W := mkw 0xe8bb2f0717838b44 0xaba2ecbc1c5e0e2d 0xf0ff38071f838fc5 0x93c3fce01c7e0e3f

def z941 : W := mkw 0x1555c0001f5b6001 0x80555700007d6d80 0xffffc0001ffff001 0xebffff00007fffc0

def z942 : W := mkw 0x57eedab6c0000000 0x715fbb6adb000000 0x4fffc7ffe000003e 0x0d3fff1fff800000

def z943 : W := mkw 0x0155c000050b6000 0x0005570000142d80 0xcfffc00003fff001 0xeb3fff00000fffc0

def z944 : W := mkw 0x7ceabeb6c0000000 0x61f3aafadb000000 0x7cffffffe000003e 0x0df3ffffff800000

def z945 : W := mkw 0x7ef8bca49e5240c9 0xf5fbe2f292794903 0x30f038001c0001c0 0x10c3c0e000700007

def z946 : W := mkw 0x7fddc0001f5b6001 0x91ff7700007d6d80 0xbbff00001ffff001 0xe2effc00007fffc0

def z947 : W := mkw 0xc1ffca17e50bb254 0xf307ff285f942ec9 0x40ffc007e003f006 0x2103ff001f800fc0

def z948 : W := mkw 0x0105414921adbe00 0x000415052486b6f8 0xcf0fc7ffe3fffe3f 0xef3c3f1fff8ffff8

def z949 : W := mkw 0x7feefeb6d2100001 0xf1ffbbfadb484000 0x7fffffffe000003e 0x0dffffffff800000

def z950 : W := mkw 0x41eefeb6c0000000 0x7107bbfadb000000 0x4fffffffe000003e 0x0d3fffffff800000

def z951 : W := mkw 0x810742136109b210 0x02041d084d8426c8 0xcf0fc7ffe3fff03f 0xef3c3f1fff8fffc0

def z952 : W := mkw 0x80330b0717838b44 0x8a00cc2c1c5e0e2d 0xf8ff3f071f838fe5 0x9fe3fcfc1c7e0e3f

def z953 : W := mkw 0x01264a1640000000 0x0004992859000000 0x7fffffffe000003e 0x0dffffffff800000

def z954 : W := mkw 0x7fddd0a01f5b6083 0x95ff7742807d6d82 0xffffc0001ffff001 0xebffff00007fffc0

def z955 : W := mkw 0x7eeabea680000000 0x21fbaafa9a000000 0x7fffffffe000003e 0x0dffffffff800000

def z956 : W := mkw 0x7fddf4a01f5b6001 0x91ff77d2807d6d80 0xfffff8001ffff001 0xebffffe0007fffc0

def z957 : W := mkw 0x147098c5ac62d6c8 0x0451c26316b18b5b 0xfff0f8c7ffffffd7 0xffffc3e31fffffff

def z958 : W := mkw 0xeabb2f2717838b44 0xabaaecbc9c5e0e2d 0xfbff3f3f1f838fed 0x9feffcfcfc7e0e3f

def z959 : W := mkw 0x7e8835e81af40d82 0x7dfa20d7a06bd036 0xbf003ff81ffc0ff9 0xdefc00ffe07ff03f

def z960 : W := mkw 0x3c0035c81ae40d80 0x0cf000d7206b9036 0xbf003ff81ffc0ff9 0xdefc00ffe07ff03f

def z961 : W := mkw 0x3e0035e81af40d82 0x0cf800d7a06bd036 0xbb003f381ffc0fe9 0xd2ec00fce07ff03f

def z962 : W := mkw 0x147098cdac66d6c8 0x0451c26336b19b5b 0xf7f0f8fffc7fffdf 0x7fdfc3e3fff1ffff

def z963 : W := mkw 0x69ae7eb6c0000000 0x61a6b9fadb000000 0x7fffffffe000003e 0x0dffffffff800000

def z964 : W := mkw 0x7e8835e81af40d86 0xadfa20d7a06bd036 0xbf003ff81ffc0ff9 0xdefc00ffe07ff03f

def z965 : W := mkw 0x3e0035e81af40d82 0x0cf800d7a06bd036 0x3b003ff81f9c0ff8 0xd4ec00ffe07e703f

def z966 : W := mkw 0x801101493fefffdc 0x8e00440524ffbfff 0x800000001fffffc1 0xf2000000007fffff

def z967 : W := mkw 0xbf0776b37b59b392 0x0efc1ddacded66ce 0x700ff807fc03f1c6 0x31c03fe01ff00fc7

def z968 : W := mkw 0x68aa2e0600000000 0x21a2a8b818000000 0xf8ff3f071c000fe5 0x1fe3fcfc1c70003f

def z969 : W := mkw 0x3e40b5e89af40d82 0x0cf902d7a26bd036 0xbf00fff8fffc0ffb 0xdefc03ffe3fff03f

def z970 : W := mkw 0xe8ab2f0713818b00 0x2ba2acbc1c4e062c 0xf8ff3f071f838fe5 0x9fe3fcfc1c7e0e3f

def z971 : W := mkw 0x003008452c62d6c8 0x0400c02114b18b5b 0xf4f0f8c7fc63ffd7 0x3fd3c3e31ff18fff

def z972 : W := mkw 0x7fddc0001f5b6001 0x91ff7700007d6d80 0xfffff8001fffffc1 0xffffffe0007fffff

def z973 : W := mkw 0x3e0035a81ad40982 0x0cf800d6a06b5026 0xbb003f381f9c0fe9 0xdeec00fce07e703f

def z974 : W := mkw 0x00708845a422d648 0x0001c22116908b59 0xf4f0f8c7fc63ffd7 0x3fd3c3e31ff18fff

def z975 : W := mkw 0x7fdde4201f5b6103 0x99ff7790807d6d84 0xffffc0001ffff001 0xebffff00007fffc0

def z976 : W := mkw 0x7fddc0001f5b60c9 0x95ff7700007d6d83 0xffffc0001ffff1c1 0xfbffff00007fffc7

def z977 : W := mkw 0x55eefeb6c0000000 0x7157bbfadb000000 0x74ffffffe000003e 0x0dd3ffffff800000

def z978 : W := mkw 0x3e40b5e89af44d8a 0x0cf902d7a26bd136 0xbf003ff81ffc0ff9 0xdefc00ffe07ff03f

def z979 : W := mkw 0x167098c5ac72d6c8 0x0459c26316b1cb5b 0xf7f0f8c7fc7fffd7 0x7fdfc3e31ff1ffff

def z980 : W := mkw 0x1544d0d0e8605488 0x5455134343a18152 0x0400c0c0e0607012 0x20100303038181c0

def z981 : W := mkw 0x7feefeb6d2100102 0x79ffbbfadb484004 0x7fffffffe000003e 0x0dffffffff800000

def z982 : W := mkw 0xeb8f671a539d2915 0xbbae3d9c694e74a4 0x0b0f0738039c0028 0xc02c3c1ce00e7000

def z983 : W := mkw 0x3e40b5e81af40d82 0x0cf902d7a06bd036 0xfff0fff81ffc0ff9 0xdfffc3ffe07ff03f

def z984 : W := mkw 0xc1ffca17e50bf25c 0xa307ff285f942fc9 0x40ffc007e003f006 0x2103ff001f800fc0

def z985 : W := mkw 0x69ddc0001f5b6001 0x91a77700007d6d80 0xf8ffc0001ffff001 0xebe3ff00007fffc0

def z986 : W := mkw 0xe8bb2f07378bbb54 0xaba2ecbc1cde2eed 0xf8ff3f071f83ffe5 0xbfe3fcfc1c7e0fff

def z987 : W := mkw 0xeb8f673253992905 0xfbae3d9cc94e64a4 0x0b0f0738039c0028 0xc02c3c1ce00e7000

def z988 : W := mkw 0xe8bb2f0f17878b44 0xaba2ecbc3c5e1e2d 0xfbff3f3f1f9f8fed 0xdfeffcfcfc7e7e3f

def z989 : W := mkw 0x3e0034e01a700480 0x04f800d38069c012 0xbf003ff81ffc0ff9 0xdefc00ffe07ff03f

def z990 : W := mkw 0x80223fdfe0a49fdc 0x2e0088ff7f82927f 0x00003fffe0000ffe 0x140000ffff80003f

def z991 : W := mkw 0x55ddc0000d4b6001 0x9157770000352d80 0xffffc0001ffff001 0xebffff00007fffc0

def z992 : W := mkw 0x1546c21240000000 0x00551b0849000000 0x7fffc7ffe000003e 0x0dffff1fff800000

def z993 : W := mkw 0x7fddc000050b6001 0x91ff770000142d80 0xffffc00003fff001 0xebffff00000fffc0

def z994 : W := mkw 0xe8bb2f0717838b44 0xaba2ecbc1c5e0e2d 0xfcffffc7ff838ff7 0x9ff3ffff1ffe0e3f

def z995 : W := mkw 0x000035e81af40d82 0x0c0000d7a06bd036 0x8f003ff81ffc0ff9 0xde3c00ffe07ff03f

def z996 : W := mkw 0x8011014925afbe50 0x020044052496bef9 0x800000001fffffc1 0xf2000000007fffff

def z997 : W := mkw 0x7feefeb6c8400080 0x75ffbbfadb210002 0x7ffffffffc0001fe 0x1dfffffffff00007

def z998 : W := mkw 0x41cec21240000000 0x11073b0849000000 0x4fffc7ffe000003e 0x0d3fff1fff800000

def z999 : W := mkw 0x001101493fffffcb 0x8c00440524ffffff 0x800000001fffffc1 0xf2000000007fffff

def z1000 : W := mkw 0x1744d0f0c8600480 0x545d1343c3218012 0x0700c0f8e060001a 0x001c0303e3818000

def z1001 : W := mkw 0x0030080524029240 0x0000c02014900a49 0xf0f0f807fc03ffc7 0x3fc3c3e01ff00fff

def z1002 : W := mkw 0x1744d0f0e8787489 0x545d1343c3a1e1d2 0x0700c0f8e07c701a 0x601c0303e381f1c0

def z1003 : W := mkw 0x801101493ffffed9 0x8600440524fffffb 0x800000001fffffc1 0xf2000000007fffff

def z1004 : W := mkw 0x7eaa3eb6c0000000 0x61faa8fadb000000 0x7fff3fffe000003e 0x0dfffcffff800000

def z1005 : W := mkw 0x160011e808f40c82 0x04580047a023d032 0xbf003ff81ffc0ff9 0xdefc00ffe07ff03f

def z1006 : W := mkw 0x7fddf4a01f5b6183 0x9dff77d2807d6d86 0xfffffff81ffff1f9 0xffffffffe07fffc7

def z1007 : W := mkw 0xe89b270217830904 0xaba26c9c085e0c24 0xf8ff3f001f838fe1 0x9fe3fcfc007e0e3f

def z1008 : W := mkw 0x80332f0705838b44 0x2a00ccbc1c160e2d 0xf8ff3f071f838fe5 0x9fe3fcfc1c7e0e3f

def z1009 : W := mkw 0x7fddd0809f5b6001 0x91ff7742027d6d80 0xffffc0c0fffff013 0xebffff0303ffffc0

def z1010 : W := mkw 0x7fdde4201f5b6001 0xf1ff7790807d6d80 0xffffc0001ffff001 0xebffff00007fffc0

def z1011 : W := mkw 0x14709885ac42d2c8 0x0451c26216b10b4b 0xf0f0f807fc03ffc7 0x3fc3c3e01ff00fff

def z1012 : W := mkw 0xeabb2f2717838b44 0xfbaaecbc9c5e0e2d 0xf8ff3f071f838fe5 0x9fe3fcfc1c7e0e3f

def z1013 : W := mkw 0x41ae4a1640000000 0x2106b92859000000 0x4fffc7ffe000003e 0x0d3fff1fff800000

def z1014 : W := mkw 0x8011014937afbe10 0x8200440524debef8 0x800000001ffffe01 0xe2000000007ffff8

def z1015 : W := mkw 0x167098c5ac72d6c9 0x1459c26316b1cb5b 0xf4f0f8c7fc63ffd7 0x3fd3c3e31ff18fff

def z1016 : W := mkw 0x143018c52c6296c0 0x0450c06314b18a5b 0xf4f0f8c7fc63ffd7 0x3fd3c3e31ff18fff

def z1017 : W := mkw 0xe8bb2f073783db4c 0xaba2ecbc1cde0f6d 0xf8ff3f071f83ffe5 0xbfe3fcfc1c7e0fff

def z1018 : W := mkw 0x1744d0f8e874548a 0x545d1343e3a1d152 0x0700c0f8e07c701a 0x601c0303e381f1c0

def z1019 : W := mkw 0x7ed980001f5b6001 0x91fb6600007d6d80 0xf8ff00001ffff001 0xebe3fc00007fffc0

def z1020 : W := mkw 0x147098c5a4229640 0x0051c26316908a59 0xf4f0f8c7fc63ffd7 0x3fd3c3e31ff18fff

def z1021 : W := mkw 0x68ba2e0716028344 0xa9a2e8b81c580a0d 0xf8ff3f071c038fe5 0x1fe3fcfc1c700e3f

def z1022 : W := mkw 0x3e0011c81af40c80 0x04f80047206bd032 0xbf003ff81ffc0ff9 0xdefc00ffe07ff03f

def z1023 : W := mkw 0xe8bb2f2f17878b46 0xaba2ecbcbc5e1e2d 0xf8ff3f3f1f838fed 0x9fe3fcfcfc7e0e3f

def z1024 : W := mkw 0x7fddc0001f5b6001 0x91ff7700007d6d80 0xffffc0c7fffff017 0xefffff031fffffc0

def z1025 : W := mkw 0x80221bdfe0a49e10 0x0200886f7f829278 0x00003fffe0000e3e 0x040000ffff800038

def z1026 : W := mkw 0x7fdde4201f5b6001 0x91ff7790807d6d80 0xffffc7381ffff029 0xebffff1ce07fffc0

def z1027 : W := mkw 0x7fddd0a01f5b6001 0x91ff7742807d6d80 0xffffc0f81ffff019 0xebffff03e07fffc0

def z1028 : W := mkw 0x801101493fffffda 0x0e00440524ffffff 0x800000001fffffc1 0xf2000000007fffff

def z1029 : W := mkw 0x6b9d4000171b2001 0x91ae7500005c6c80 0xffffc0001ffff001 0xebffff00007fffc0

def z1030 : W := mkw 0xe899250117838b44 0x8ba26494045e0e2d 0xf8ff3f001f838fe1 0x9fe3fcfc007e0e3f

def z1031 : W := mkw 0x0031080505038240 0x0000c42014140e09 0xf8ff38071f838fc5 0x9fe3fce01c7e0e3f

def z1032 : W := mkw 0xe8ba2f0704828b44 0x2ba2e8bc1c120a2d 0xf8ff3f071c038fe5 0x1fe3fcfc1c700e3f

def z1033 : W := mkw 0x7fddc010df5b6001 0xd1ff7700437d6d80 0xffffc000fffff003 0xebffff0003ffffc0

def z1034 : W := mkw 0x801101493ff7dfce 0x8e00440524ffdf7f 0x800000001fffffc1 0xf2000000007fffff

def z1035 : W := mkw 0x147098c5ac62d6c8 0x0451c26316b18b5b 0xf0f0f807fc63ffc7 0x33c3c3e01ff18fff

def z1036 : W := mkw 0x7fddd0801f5b6001 0x91ff7742007d6d80 0xfffff8c01ffff011 0xefffffe3007fffc0

def z1037 : W := mkw 0x7fdde4001f5b6001 0x91ff7790007d6d80 0xffffff001ffff021 0xeffffffc007fffc0

def z1038 : W := mkw 0x7feefeb6c0082000 0x71ffbbfadb002080 0x7fffffffe07c703e 0x6dffffffff81f1c0

def z1039 : W := mkw 0xc0bb0b0717838b44 0xab02ec2c1c5e0e2d 0xf0ff38071f838fc5 0x9fc3fce01c7e0e3f

def z1040 : W := mkw 0x41ffca17e50bf249 0xf107ff285f942fc9 0x40ffc007e003f006 0x2103ff001f800fc0

def z1041 : W := mkw 0x6b9d40001f5b6001 0x91ae7500007d6d80 0xfbff00001ffff001 0xebeffc00007fffc0

def z1042 : W := mkw 0x40ba0a0704028240 0x2102e8281c100a09 0xf0ff38071c038fc5 0x1fc3fce01c700e3f

def z1043 : W := mkw 0x7fced2b2c0000000 0x51ff3b4acb000000 0x7fffc7ffe000003e 0x0dffff1fff800000

def z1044 : W := mkw 0x3e40b5e89af40d82 0x5cf902d7a26bd036 0xbf003ff81ffc0ff9 0xdefc00ffe07ff03f

def z1045 : W := mkw 0x6b8f673a539d2903 0xf9ae3d9ce94e74a4 0x0b0f0738039c0028 0xc02c3c1ce00e7000

def z1046 : W := mkw 0x7ef8bca49e5241ce 0xadfbe2f292794907 0x30f038001c0001c0 0x10c3c0e000700007

def z1047 : W := mkw 0x2a0035e81af40d82 0x0ca800d7a06bd036 0x8b003ff81ffc0ff9 0xd62c00ffe07ff03f

def z1048 : W := mkw 0x80220b5fe0a49e58 0x0200882d7f829279 0x000007ffe0000e3e 0x0400001fff800038

def z1049 : W := mkw 0x7fddd0809f5b6089 0x95ff7742027d6d82 0xffffc0001ffff001 0xebffff00007fffc0

def z1050 : W := mkw 0x3e0035e83af41d82 0x0cf800d7a0ebd076 0xbf00fff8fffc7ffb 0xfefc03ffe3fff1ff

def z1051 : W := mkw 0x810743134189aa00 0x02041d0c4d0626a8 0xcf0fc7ffe3fffe3f 0xef3c3f1fff8ffff8

def z1052 : W := mkw 0xeabb2f0717938b44 0xabaaecbc1c5e4e2d 0xfbff3f071f9f8fe5 0xdfeffcfc1c7e7e3f

def z1053 : W := mkw 0x7fddc000170b2000 0x91ff7700005c2c80 0xffffc0001ffff001 0xebffff00007fffc0

def z1054 : W := mkw 0x160035e81af40d82 0x0c5800d7a06bd036 0x87003ff81ffc0ff9 0xd61c00ffe07ff03f

def z1055 : W := mkw 0xc0bb0b0705838a44 0xa302ec2c1c160e29 0xf8ff3f071f838fe5 0x9fe3fcfc1c7e0e3f

def z1056 : W := mkw 0x8011014925affe58 0x020044052496bff9 0x8000000003fffe01 0xe2000000000ffff8

def z1057 : W := mkw 0x1545c00001092000 0x0055170000042480 0xffffc00003fff001 0xebffff00000fffc0

def z1058 : W := mkw 0x0106435b60a49e00 0x0004190d6d829278 0xcf0fc7ffe3fffe3f 0xef3c3f1fff8ffff8

def z1059 : W := mkw 0x7feefeb6c8504001 0x71ffbbfadb214100 0x7fffffffe000003e 0x0dffffffff800000

def z1060 : W := mkw 0x00320a0704028240 0x0000c8281c100a09 0xf8ff3f071c038fe5 0x1fe3fcfc1c700e3f

def z1061 : W := mkw 0x8107435b61adbe10 0x02041d0d6d86b6f8 0x4f0fc7ffe3fff03e 0xe13c3f1fff8fffc0

def z1062 : W := mkw 0x7fddc0305f5b6001 0xd1ff7700c17d6d80 0xffffc0381ffff009 0xebffff00e07fffc0

def z1063 : W := mkw 0xeb8f673a539d2912 0x7bae3d9ce94e74a4 0x0b0f0738039c0028 0xc02c3c1ce00e7000

def z1064 : W := mkw 0xe8bb2f0717838b44 0xaba2ecbc1c5e0e2d 0xffff3fff1f838ffd 0x9ffffcfffc7e0e3f

def z1065 : W := mkw 0x57ddc0001f5b6001 0x915f7700007d6d80 0xc7ffc0001ffff001 0xe31fff00007fffc0

def z1066 : W := mkw 0x801101493fffbfd6 0x8e00440524fffeff 0x800000001fffffc1 0xf2000000007fffff

def z1067 : W := mkw 0xe8bb2f0717838b44 0xaba2ecbc1c5e0e2d 0x38ff3f071f800fe4 0x94e3fcfc1c7e003f

def z1068 : W := mkw 0x7fdcc0001e524000 0x11ff730000794900 0xffffc0001ffff001 0xebffff00007fffc0

def z1069 : W := mkw 0x003018c5a42296c8 0x0400c06316908a5b 0xf4f0f8c7fc63ffd7 0x3fd3c3e31ff18fff

def z1070 : W := mkw 0x7e8835e81af40d82 0x0dfa20d7a06bd036 0xffff3ff81ffc0ff9 0xdffffcffe07ff03f

def z1071 : W := mkw 0x7feefeb6da500182 0x7dffbbfadb694006 0xfffffffffffc01ff 0xdffffffffffff007

def z1072 : W := mkw 0x7feefeb6c8400000 0x71ffbbfadb210000 0xfffffffffc60003f 0x0ffffffffff18000

def z1073 : W := mkw 0xc1bf4a17450ba254 0xa306fd285d142e89 0x40ff000700038004 0x0103fc001c000e00

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[],[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z4,z5,z6]),(0,[z8,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z9,z6]),(0,[z1,z2,z3,z4,z5,z10,z6]),(0,[z1,z2,z3,z4,z11,z5,z6])],[(0,[z1,z2,z12,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z13,z5,z6]),(0,[z14,z1,z2,z3,z4,z5,z6]),(0,[z15,z1,z2,z3,z4,z5,z6])],[(0,[z16,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z17,z3,z4,z5,z6])],[(0,[z1,z2,z18,z3,z4,z5,z6]),(0,[z19,z1,z3,z4,z5,z20,z6]),(0,[z21,z1,z2,z3,z4,z5,z6])],[(0,[z22,z1,z2,z3,z4,z5,z6]),(0,[z23,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z24,z3,z4,z5,z6])],[(0,[z1,z25,z2,z3,z4,z5,z20]),(0,[z1,z2,z26,z3,z4,z5,z6]),(0,[z1,z2,z27,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z28,z5,z6])],[(0,[z29,z30,z1,z2,z3,z5,z6]),(0,[z31,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z32,z33]),(0,[z34,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z35,z6]),(0,[z36,z1,z2,z4,z5,z6,z37]),(0,[z1,z2,z4,z38,z5,z6,z39])],[(0,[z1,z2,z40,z3,z4,z5,z6]),(0,[z41,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z4,z5,z6]),(0,[z0,z1,z42,z3,z4,z5,z6]),(1,[z1,z2,z43,z4,z5,z6]),(1,[z1,z2,z3,z44,z5,z6]),(0,[z1,z2,z45,z3,z46,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z47])],[(0,[z48,z1,z2,z3,z4,z5,z6]),(0,[z1,z49,z2,z3,z4,z5,z6]),(0,[z1,z2,z43,z3,z4,z5,z6]),(0,[z50,z51,z1,z2,z3,z5,z6]),(0,[z1,z2,z4,z52,z5,z6,z37]),(0,[z1,z2,z3,z53,z5,z6,z37])],[(0,[z1,z2,z54,z3,z4,z5,z6]),(0,[z55,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z56,z5,z6,z33])],[(0,[z57,z1,z2,z4,z58,z5,z6]),(0,[z1,z59,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z60,z5,z6]),(0,[z2,z61,z3,z4,z58,z5,z6]),(0,[z1,z2,z62,z3,z4,z63,z5]),(0,[z64,z1,z65,z3,z4,z5,z6]),(0,[z1,z2,z3,z66,z4,z5,z6]),(0,[z67,z1,z2,z3,z4,z5,z6])],[(0,[z68,z1,z2,z3,z4,z5,z6]),(0,[z1,z42,z2,z69,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z70,z6]),(0,[z1,z2,z3,z4,z5,z71,z6]),(1,[z1,z2,z4,z56,z5,z6])],[(0,[z1,z2,z3,z72,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z73]),(0,[z1,z2,z74,z3,z4,z5,z6]),(0,[z1,z75,z2,z3,z4,z5,z6]),(0,[z1,z2,z69,z3,z4,z5,z6])],[(0,[z1,z76,z2,z3,z4,z5,z6]),(1,[z1,z77,z2,z3,z78,z5]),(0,[z1,z77,z2,z3,z78,z5,z6])],[(0,[z1,z2,z3,z4,z5,z79,z6]),(1,[z1,z80,z2,z4,z5,z6]),(0,[z1,z2,z81,z3,z4,z5,z6])],[(0,[z1,z82,z2,z3,z4,z5,z83]),(0,[z1,z2,z3,z4,z84,z5,z6])],[(0,[z85,z1,z2,z3,z4,z5,z6]),(0,[z86,z1,z87,z2,z3,z4,z5]),(0,[z1,z2,z88,z3,z4,z5,z6]),(0,[z1,z2,z89,z3,z4,z5,z6]),(0,[z90,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z91,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z92,z6])],[(0,[z1,z2,z3,z4,z93,z5,z6]),(0,[z51,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z94,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z45,z3,z95,z5,z6]),(0,[z1,z2,z3,z4,z5,z96,z6])],[(0,[z97,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z98,z3,z4,z5,z6]),(0,[z1,z99,z2,z100,z3,z4,z5]),(0,[z1,z2,z101,z3,z46,z5,z6]),(0,[z1,z2,z100,z4,z95,z5,z6]),(1,[z1,z87,z2,z4,z38,z5]),(0,[z1,z2,z3,z4,z5,z6,z102]),(0,[z103,z1,z2,z3,z4,z32,z6])],[(0,[z1,z2,z3,z4,z104,z5,z6]),(1,[z1,z105,z2,z3,z4,z5]),(0,[z106,z1,z2,z3,z4,z5,z6])],[(0,[z107,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z108,z6]),(0,[z1,z2,z109,z3,z4,z5,z6])],[(0,[z1,z2,z110,z3,z4,z5,z6]),(1,[z1,z111,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z112,z5,z6]),(0,[z113,z1,z2,z3,z4,z5,z6]),(0,[z1,z87,z2,z3,z4,z5,z6]),(0,[z1,z114,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z115,z5,z6]),(0,[z1,z2,z116,z3,z4,z5,z6]),(0,[z51,z36,z1,z2,z4,z5,z6]),(0,[z103,z1,z2,z117,z3,z4,z5])],[(0,[z1,z2,z3,z4,z118,z5,z6]),(0,[z1,z119,z2,z3,z4,z5,z6])]],
   [[],[(0,[z1,z2,z3,z4,z5,z6,z120]),(0,[z1,z2,z3,z4,z5,z121,z6]),(0,[z1,z2,z122,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z123,z6]),(0,[z1,z2,z117,z3,z4,z6,z33])],[(0,[z1,z2,z124,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z125]),(0,[z1,z2,z126,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z127,z6])],[(0,[z1,z2,z128,z3,z4,z5,z6]),(0,[z64,z2,z3,z4,z5,z121,z6]),(0,[z36,z1,z2,z69,z4,z5,z6]),(0,[z1,z129,z2,z3,z4,z5,z6]),(0,[z130,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z131,z6]),(0,[z1,z132,z2,z3,z4,z5,z6]),(0,[z1,z2,z45,z3,z4,z5,z6]),(0,[z103,z1,z2,z117,z3,z4,z6])],[(0,[z1,z25,z82,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z133,z6])],[(0,[z134,z82,z2,z3,z4,z5,z6]),(0,[z135,z2,z3,z4,z5,z136,z6]),(0,[z1,z2,z3,z4,z5,z6,z137]),(0,[z1,z2,z3,z4,z38,z5,z6])],[(0,[z138,z1,z2,z3,z4,z5,z6]),(0,[z139,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z140,z5,z6]),(0,[z1,z2,z141,z3,z4,z5,z6]),(0,[z1,z2,z142,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z143]),(0,[z1,z2,z144,z3,z4,z5,z6])],[(0,[z134,z2,z3,z4,z5,z121,z6]),(0,[z19,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z26,z4,z5,z6,z145]),(0,[z1,z2,z3,z46,z5,z6,z145]),(0,[z1,z77,z2,z146,z4,z5,z6])]],
   [[(0,[z147,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z148]),(0,[z149,z1,z2,z3,z4,z5,z6]),(0,[z51,z1,z2,z3,z150,z5,z6]),(0,[z1,z2,z101,z3,z95,z5,z6]),(0,[z1,z2,z3,z4,z5,z151,z6])],[(0,[z152,z1,z2,z3,z4,z115,z6]),(0,[z1,z99,z3,z4,z5,z20,z6]),(0,[z1,z2,z153,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z39]),(0,[z1,z154,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z155,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z156]),(0,[z86,z103,z1,z2,z3,z4,z5]),(0,[z1,z157,z2,z3,z4,z5,z6]),(0,[z50,z1,z2,z3,z46,z5,z6]),(0,[z1,z2,z158,z3,z4,z5,z6]),(1,[z1,z2,z146,z4,z5,z6]),(0,[z1,z2,z117,z3,z4,z5,z6]),(0,[z103,z1,z2,z3,z4,z5,z33])],[(0,[z57,z2,z3,z4,z58,z5,z6]),(0,[z1,z2,z3,z159,z4,z5,z6]),(0,[z1,z2,z160,z3,z4,z95,z6]),(0,[z161,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z162,z3,z46,z5,z6])],[(0,[z86,z2,z3,z4,z115,z5,z6]),(0,[z163,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z164,z5,z6]),(0,[z1,z42,z2,z3,z165,z5,z6]),(0,[z1,z2,z3,z4,z5,z166,z6]),(0,[z1,z2,z3,z4,z167,z5,z6])],[(0,[z1,z2,z3,z4,z168,z5,z6]),(0,[z1,z2,z3,z4,z169,z5,z6]),(0,[z1,z170,z2,z3,z4,z5,z6]),(0,[z171,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z37]),(0,[z172,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z173,z3,z4,z5,z6])]],
   [[(0,[z174,z1,z2,z3,z4,z5,z6]),(1,[z1,z175,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z176,z5,z6]),(1,[z1,z177,z2,z3,z5,z6]),(0,[z1,z42,z2,z178,z3,z5,z6]),(0,[z1,z69,z3,z66,z4,z5,z6])],[(0,[z179,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z180,z3,z4,z5,z6]),(0,[z50,z1,z2,z101,z4,z5,z6]),(0,[z30,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z162,z3,z4,z46,z6])],[(0,[z36,z1,z2,z181,z4,z5,z6]),(0,[z1,z2,z182,z3,z4,z5,z6])],[(0,[z1,z2,z61,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z183,z5,z6]),(0,[z1,z2,z3,z4,z184,z5,z6]),(0,[z86,z1,z2,z100,z3,z4,z5]),(0,[z1,z2,z101,z3,z4,z5,z6])],[(0,[z1,z2,z185,z3,z4,z5,z6]),(0,[z86,z1,z2,z3,z4,z5,z121]),(0,[z1,z2,z3,z4,z186,z5,z6]),(0,[z1,z129,z2,z3,z150,z5,z6]),(0,[z187,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z188,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z189]),(0,[z190,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z191])],[(0,[z1,z192,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z193,z6]),(1,[z1,z3,z4,z5,z71,z6]),(0,[z1,z194,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z33])],[(0,[z1,z2,z195,z3,z4,z5,z6]),(0,[z1,z196,z2,z3,z4,z150,z5])],[(1,[z134,z82,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z197,z6]),(1,[z2,z3,z4,z5,z6,z47])]],
   [[(0,[z1,z2,z198,z3,z4,z5,z6]),(0,[z50,z1,z2,z3,z95,z5,z6])],[(0,[z1,z2,z66,z4,z95,z5,z6]),(0,[z1,z99,z77,z2,z3,z4,z5]),(0,[z199,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z26,z4,z5,z6])],[(0,[z200,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z201,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z53,z5,z6]),(0,[z1,z2,z202,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z203]),(0,[z204,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z205,z3,z4,z5,z6]),(0,[z86,z1,z2,z3,z4,z5,z206]),(0,[z1,z207,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z208,z6]),(0,[z1,z2,z3,z4,z5,z6,z209]),(0,[z210,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z98,z3,z4,z150,z5]),(0,[z1,z99,z2,z3,z4,z5,z211]),(0,[z1,z2,z3,z4,z5,z212,z6]),(0,[z1,z2,z3,z4,z5,z6,z213]),(0,[z30,z1,z2,z181,z3,z4,z6])],[(0,[z1,z2,z214,z3,z4,z58,z5]),(0,[z1,z2,z215,z3,z46,z5,z6])],[(0,[z1,z216,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z217,z5,z6]),(0,[z218,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z219,z6]),(1,[z1,z3,z4,z5,z96,z6])],[(0,[z220,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z221]),(0,[z1,z222,z2,z3,z4,z5,z6])],[(0,[z223,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z224,z6]),(0,[z1,z77,z25,z2,z3,z4,z5]),(0,[z225,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z47,z33])]],
   [[(0,[z1,z3,z4,z5,z71,z136,z6]),(0,[z1,z2,z226,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z227,z5,z6]),(0,[z1,z228,z2,z3,z4,z5,z6]),(0,[z1,z229,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z230]),(0,[z1,z2,z3,z4,z5,z6,z206]),(1,[z0,z1,z69,z4,z5,z6]),(0,[z1,z2,z231,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z232,z6]),(0,[z1,z2,z3,z4,z5,z233,z6]),(1,[z1,z2,z17,z4,z5,z6])],[(0,[z1,z177,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z234,z6]),(0,[z1,z2,z3,z4,z5,z235,z6]),(0,[z30,z1,z2,z3,z5,z6,z145])],[(0,[z1,z236,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z237,z4,z5,z6]),(0,[z1,z2,z238,z3,z4,z5,z6]),(0,[z1,z239,z2,z240,z4,z5,z6]),(0,[z1,z2,z241,z3,z4,z5,z6]),(0,[z50,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z242,z6])],[(0,[z1,z2,z3,z4,z5,z243,z6]),(0,[z1,z2,z3,z4,z244,z5,z6]),(0,[z1,z129,z2,z245,z4,z5,z6]),(0,[z1,z2,z246,z3,z4,z5,z6]),(0,[z1,z2,z100,z4,z5,z6,z39]),(0,[z1,z2,z3,z4,z56,z5,z6])],[(0,[z57,z1,z2,z4,z52,z5,z6]),(0,[z1,z87,z2,z100,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z247]),(0,[z1,z2,z162,z3,z4,z5,z6]),(0,[z1,z77,z2,z3,z4,z78,z5]),(1,[z1,z2,z248,z3,z5,z6])],[(0,[z86,z2,z249,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z250,z5,z6]),(0,[z1,z251,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z252,z5,z6])],[(0,[z253,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z254,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z255])]],
   [[(0,[z36,z57,z1,z2,z4,z5,z6]),(0,[z1,z256,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z257,z6]),(0,[z1,z258,z2,z3,z4,z5,z6]),(0,[z1,z239,z2,z259,z3,z5,z6]),(0,[z1,z2,z260,z3,z4,z5,z6]),(0,[z1,z77,z2,z45,z3,z5,z6])],[(0,[z261,z1,z2,z3,z4,z5,z6]),(0,[z262,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z181,z3,z4,z5,z6])],[],[(0,[z1,z2,z263,z3,z4,z5,z6]),(0,[z1,z2,z264,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z265,z5,z6]),(0,[z64,z1,z87,z2,z3,z4,z5]),(0,[z210,z1,z129,z3,z4,z5,z6]),(0,[z1,z2,z266,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z267,z6]),(0,[z268,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z214,z3,z4,z5,z6]),(0,[z210,z1,z2,z3,z150,z5,z6]),(0,[z269,z1,z2,z3,z4,z5,z6])],[(0,[z270,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z271,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z272]),(0,[z1,z2,z3,z4,z44,z5,z6])],[(0,[z1,z2,z273,z3,z4,z5,z6]),(0,[z1,z239,z2,z3,z4,z232,z6]),(0,[z1,z274,z2,z3,z4,z5,z6]),(0,[z1,z275,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z58,z5,z6]),(0,[z276,z1,z2,z3,z4,z5,z6]),(0,[z86,z2,z3,z4,z5,z6,z206]),(0,[z1,z277,z2,z3,z4,z5,z6]),(0,[z1,z2,z45,z3,z4,z5,z278]),(0,[z1,z2,z3,z4,z279,z5,z6])],[(0,[z1,z2,z3,z4,z5,z280,z6])],[(0,[z281,z1,z2,z3,z4,z5,z6]),(0,[z86,z1,z77,z2,z3,z4,z5]),(0,[z1,z2,z282,z3,z4,z5,z6]),(0,[z283,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z146,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z284])],[(0,[z285,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z286,z5,z6]),(0,[z1,z2,z3,z4,z287,z5,z6])],[(0,[z86,z1,z2,z3,z4,z5,z211]),(0,[z1,z129,z2,z159,z4,z5,z6]),(0,[z1,z2,z245,z3,z4,z5,z6])],[(1,[z64,z2,z3,z4,z5,z121]),(0,[z288,z1,z2,z3,z4,z5,z6]),(0,[z289,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z215,z3,z4,z5,z6]),(0,[z1,z290,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z291,z4,z5,z6]),(0,[z292,z1,z2,z3,z4,z5,z6]),(1,[z103,z1,z2,z117,z3,z4])],[(0,[z1,z2,z293,z3,z4,z5,z6]),(0,[z294,z1,z2,z3,z4,z5,z6]),(0,[z295,z1,z2,z3,z4,z5,z6]),(0,[z296,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z297,z6])],[(0,[z1,z105,z2,z3,z4,z58,z5]),(0,[z298,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z299]),(0,[z1,z87,z2,z300,z3,z5,z6]),(0,[z1,z2,z3,z4,z32,z5,z33])]],
   [[(0,[z0,z1,z2,z66,z4,z5,z6]),(0,[z1,z196,z2,z3,z4,z5,z6])],[(0,[z301,z1,z2,z3,z4,z5,z6]),(0,[z302,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z69,z4,z95,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z303])],[(0,[z1,z129,z3,z4,z150,z5,z6]),(0,[z1,z2,z3,z304,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z211])],[],[],[(0,[z305,z1,z2,z3,z4,z5,z6]),(0,[z306,z1,z2,z4,z52,z5,z6]),(1,[z29,z2,z307,z3,z5,z6]),(0,[z86,z1,z2,z3,z4,z32,z5]),(0,[z1,z2,z3,z4,z308,z5,z6])],[(0,[z1,z2,z309,z3,z4,z5,z6]),(0,[z1,z175,z2,z3,z4,z63,z5]),(0,[z1,z310,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z311,z5,z6]),(0,[z1,z2,z3,z4,z5,z312,z6]),(0,[z313,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z314,z5,z6]),(0,[z51,z1,z2,z4,z95,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z6,z315]),(0,[z1,z2,z3,z4,z316,z5,z6]),(0,[z1,z317,z2,z3,z4,z5,z6]),(0,[z318,z1,z2,z3,z4,z5,z6]),(0,[z103,z1,z2,z3,z4,z5,z6])],[(1,[z306,z2,z61,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z319,z6]),(0,[z1,z87,z2,z3,z44,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z320])],[(0,[z321,z1,z2,z3,z4,z5,z6]),(0,[z322,z1,z2,z3,z4,z5,z6]),(0,[z323,z1,z2,z3,z46,z5,z6]),(0,[z324,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z325,z5,z6]),(0,[z1,z2,z3,z150,z46,z5,z6]),(0,[z1,z2,z3,z4,z326,z5,z6])],[(0,[z1,z2,z3,z4,z5,z327,z6]),(0,[z1,z328,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z329]),(0,[z1,z2,z330,z3,z4,z5,z6])],[(1,[z331,z249,z3,z4,z5,z6]),(0,[z1,z2,z332,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z183,z5,z136]),(0,[z1,z99,z2,z3,z4,z5,z20]),(0,[z1,z333,z2,z3,z4,z5,z6]),(0,[z1,z2,z181,z162,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z334,z6]),(0,[z1,z2,z3,z335,z4,z5,z6])],[(0,[z336,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z337])],[(0,[z1,z105,z2,z3,z4,z5,z6]),(1,[z1,z338,z2,z3,z4,z5]),(0,[z1,z2,z339,z3,z4,z5,z6]),(0,[z340,z1,z2,z3,z4,z5,z6]),(0,[z1,z87,z2,z3,z4,z38,z5]),(0,[z30,z1,z2,z162,z3,z5,z6])]],
   [[(0,[z19,z134,z1,z3,z4,z5,z6]),(0,[z306,z1,z2,z4,z58,z5,z6]),(0,[z341,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z342,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z343])],[(0,[z306,z2,z61,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z344]),(0,[z64,z1,z2,z100,z3,z4,z5]),(1,[z1,z196,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z345]),(0,[z1,z2,z3,z4,z346,z5,z6]),(1,[z1,z2,z100,z4,z5,z39])],[(0,[z64,z1,z2,z3,z4,z5,z121]),(0,[z1,z2,z3,z4,z5,z6,z347]),(0,[z1,z2,z348,z3,z4,z5,z6]),(0,[z349,z1,z2,z3,z4,z5,z6])],[(0,[z1,z350,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z351]),(0,[z1,z2,z3,z240,z4,z5,z6]),(0,[z1,z2,z3,z95,z78,z5,z6]),(0,[z50,z1,z2,z100,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z352]),(0,[z353,z1,z2,z3,z4,z5,z6]),(0,[z29,z1,z2,z3,z46,z5,z6]),(0,[z1,z354,z2,z3,z4,z5,z6]),(0,[z355,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z136,z6]),(1,[z228,z2,z3,z4,z5,z6]),(0,[z356,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z357,z3,z4,z5,z6])],[(0,[z50,z1,z2,z4,z38,z5,z6])],[(0,[z358,z1,z2,z3,z4,z5,z6]),(0,[z1,z359,z2,z3,z4,z5,z6]),(0,[z360,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z361,z3,z4,z5,z6]),(0,[z362,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z363,z4,z5,z6])],[(0,[z1,z80,z2,z3,z4,z5,z6]),(0,[z64,z1,z2,z3,z4,z5,z206]),(0,[z0,z1,z69,z3,z4,z5,z6]),(0,[z1,z2,z364,z3,z4,z5,z6]),(0,[z365,z1,z2,z3,z4,z5,z6])],[(0,[z1,z239,z3,z4,z366,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z367])],[(0,[z2,z3,z4,z115,z5,z121,z6]),(0,[z1,z2,z3,z4,z368,z5,z6]),(0,[z1,z2,z369,z3,z4,z5,z6]),(0,[z1,z370,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z96,z6,z33])],[(0,[z1,z2,z371,z3,z4,z5,z6]),(0,[z1,z2,z372,z3,z4,z5,z6]),(0,[z373,z1,z2,z3,z4,z5,z6])],[(0,[z1,z374,z2,z3,z4,z5,z6]),(0,[z375,z1,z2,z3,z4,z5,z6])],[(0,[z1,z249,z3,z4,z5,z20,z6]),(0,[z1,z2,z376,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z377,z6]),(0,[z152,z2,z3,z4,z115,z5,z6])]],
   [[(0,[z134,z1,z249,z3,z4,z5,z6]),(0,[z1,z2,z378,z3,z4,z5,z6]),(1,[z1,z2,z3,z165,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z379]),(1,[z1,z2,z380,z3,z5,z6]),(0,[z1,z381,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z382]),(0,[z1,z25,z2,z100,z3,z4,z5])],[(0,[z1,z2,z249,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z383,z5,z6]),(0,[z323,z1,z2,z307,z3,z5,z6]),(1,[z1,z2,z178,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z384,z6]),(1,[z1,z2,z240,z4,z5,z6]),(0,[z1,z99,z2,z45,z3,z4,z5]),(0,[z1,z2,z385,z3,z4,z5,z6]),(0,[z1,z2,z386,z3,z4,z5,z6])],[(0,[z1,z2,z101,z4,z95,z5,z6]),(1,[z36,z1,z2,z4,z6,z37])],[(0,[z306,z57,z2,z3,z4,z5,z6]),(0,[z1,z42,z2,z3,z4,z5,z6]),(0,[z387,z1,z2,z3,z4,z5,z6]),(0,[z1,z388,z2,z3,z4,z5,z6])],[(0,[z331,z1,z249,z3,z4,z5,z6]),(0,[z389,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z390,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z391,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z392]),(0,[z393,z1,z2,z3,z4,z5,z6]),(0,[z19,z1,z25,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z20,z6]),(0,[z394,z1,z2,z3,z4,z5,z6])],[(0,[z2,z249,z3,z4,z5,z121,z6]),(1,[z1,z2,z214,z3,z4,z5]),(0,[z323,z1,z2,z3,z63,z5,z6]),(0,[z395,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z66,z4,z52,z5,z6]),(0,[z1,z239,z2,z3,z396,z5,z6]),(1,[z1,z2,z259,z3,z5,z6]),(0,[z1,z397,z2,z3,z4,z5,z6]),(0,[z1,z2,z398,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z399,z3,z4,z5,z6]),(0,[z135,z1,z2,z3,z4,z136,z6]),(0,[z1,z77,z2,z3,z4,z5,z6])],[(0,[z1,z400,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z5,z6]),(0,[z1,z2,z401,z3,z4,z5,z6]),(0,[z36,z1,z2,z3,z4,z6,z37]),(0,[z1,z2,z3,z4,z5,z402,z6]),(0,[z1,z2,z17,z4,z5,z6,z33])],[(0,[z134,z1,z3,z4,z366,z5,z6]),(0,[z1,z2,z3,z403,z4,z5,z6]),(0,[z404,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z405,z5,z6]),(0,[z1,z2,z3,z4,z406,z5,z6]),(0,[z1,z2,z4,z95,z38,z5,z6]),(0,[z50,z30,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z407]),(0,[z1,z2,z408,z3,z4,z5,z6]),(1,[z409,z1,z3,z4,z5,z6]),(0,[z1,z2,z410,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z411,z5,z6]),(0,[z29,z1,z2,z307,z3,z5,z6]),(0,[z412,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z366,z5,z6]),(0,[z1,z2,z3,z4,z5,z413,z6]),(0,[z414,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z415,z5,z6]),(0,[z416,z1,z2,z3,z4,z5,z6])],[(0,[z331,z2,z249,z3,z4,z5,z6])],[(0,[z417,z1,z2,z3,z4,z5,z6]),(1,[z1,z25,z3,z4,z5,z211]),(0,[z1,z2,z3,z418,z4,z5,z6]),(0,[z1,z2,z419,z3,z4,z5,z6])],[(0,[z331,z1,z3,z4,z366,z5,z6]),(0,[z1,z2,z3,z4,z5,z420,z6]),(0,[z283,z1,z2,z3,z4,z95,z6]),(0,[z421,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z64,z1,z77,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z422,z6]),(0,[z51,z1,z2,z101,z3,z5,z6]),(0,[z1,z2,z3,z4,z52,z5,z6])],[(0,[z29,z1,z2,z3,z63,z5,z6]),(0,[z1,z2,z3,z78,z5,z6,z278]),(1,[z1,z2,z3,z423,z5,z6])],[(0,[z1,z2,z3,z4,z424,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z425]),(0,[z1,z2,z426,z3,z4,z5,z6]),(0,[z64,z1,z2,z3,z4,z5,z211]),(0,[z1,z2,z3,z4,z427,z5,z6]),(0,[z1,z2,z3,z4,z423,z5,z6])],[(0,[z1,z2,z428,z3,z4,z5,z6]),(0,[z1,z87,z2,z4,z38,z5,z6])],[(0,[z1,z2,z3,z4,z429,z5,z6]),(0,[z1,z430,z2,z3,z4,z5,z6])],[(0,[z431,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z432,z5,z6]),(0,[z1,z2,z3,z4,z5,z433,z6]),(0,[z1,z2,z3,z4,z434,z5,z6]),(0,[z1,z2,z215,z3,z95,z5,z6]),(0,[z1,z2,z435,z3,z4,z5,z6]),(0,[z436,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z437,z6])],[(0,[z103,z64,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z438,z6]),(0,[z1,z2,z3,z4,z5,z439,z6])],[(0,[z440,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z441,z3,z4,z5,z6]),(0,[z1,z2,z3,z442,z4,z5,z6]),(0,[z1,z443,z2,z3,z4,z5,z6]),(0,[z1,z239,z2,z3,z4,z5,z6]),(0,[z1,z99,z2,z3,z4,z5,z6]),(1,[z283,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z444,z6]),(0,[z1,z2,z445,z3,z4,z5,z6]),(0,[z1,z2,z248,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z446,z3,z4,z5,z6]),(0,[z36,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z100,z3,z4,z5,z39])],[(0,[z1,z2,z447,z3,z4,z5,z6]),(0,[z1,z2,z3,z448,z4,z5,z6])],[(0,[z1,z2,z3,z4,z449,z5,z6]),(0,[z1,z450,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z451,z5,z6]),(0,[z452,z1,z2,z3,z4,z5,z6]),(0,[z86,z1,z2,z45,z3,z4,z5]),(0,[z64,z1,z2,z3,z4,z32,z5]),(0,[z50,z1,z2,z69,z4,z5,z6])],[(0,[z1,z2,z3,z453,z4,z5,z6]),(0,[z135,z1,z2,z3,z4,z5,z6]),(0,[z0,z1,z2,z69,z4,z5,z6]),(0,[z19,z1,z2,z3,z4,z366,z6]),(0,[z1,z2,z3,z4,z5,z6,z454]),(0,[z1,z2,z455,z3,z4,z5,z6])],[(0,[z1,z65,z2,z3,z4,z5,z6]),(0,[z456,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z457,z3,z4,z5,z6]),(0,[z1,z2,z4,z458,z5,z6,z145])],[(0,[z459,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z460,z4,z5,z6]),(1,[z1,z2,z98,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z461]),(0,[z1,z2,z462,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z463,z6])],[(0,[z464,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z465])]],
   [[(0,[z1,z2,z3,z4,z5,z466,z6]),(0,[z1,z2,z3,z4,z467,z5,z6]),(0,[z1,z2,z468,z3,z4,z5,z6]),(0,[z1,z2,z380,z3,z4,z5,z6]),(0,[z1,z2,z3,z469,z4,z5,z6])],[(0,[z1,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z470]),(1,[z86,z2,z3,z4,z5,z206]),(0,[z471,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z472,z6]),(0,[z50,z1,z2,z66,z4,z5,z6]),(0,[z51,z1,z2,z215,z3,z5,z6]),(0,[z1,z25,z2,z3,z4,z5,z211])],[(0,[z1,z2,z3,z4,z5,z6,z473]),(0,[z1,z2,z474,z3,z4,z5,z6]),(0,[z1,z2,z62,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z475])],[(0,[z1,z2,z238,z3,z66,z4,z5]),(0,[z1,z2,z3,z4,z78,z5,z6])],[(0,[z1,z2,z476,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z477,z6])],[(0,[z1,z2,z478,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z479]),(1,[z19,z1,z3,z4,z232,z6]),(0,[z1,z2,z3,z4,z480,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z481])],[(0,[z134,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z482,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z483]),(0,[z1,z2,z3,z4,z484,z5,z6]),(1,[z30,z1,z2,z3,z6,z145])]],
   [[(0,[z485,z1,z2,z3,z4,z5,z6]),(0,[z486,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z487,z3,z4,z5,z6]),(0,[z1,z3,z4,z366,z5,z20,z6]),(0,[z1,z2,z3,z4,z5,z6,z488])],[(0,[z1,z2,z2,z3,z4,z5,z6]),(0,[z30,z323,z1,z2,z3,z5,z6]),(0,[z1,z489,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z490,z5,z6]),(0,[z1,z2,z3,z4,z491,z5,z6]),(0,[z1,z2,z3,z4,z492,z5,z6]),(0,[z1,z2,z3,z4,z493,z5,z6]),(0,[z30,z1,z2,z101,z3,z5,z6]),(0,[z494,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z495,z6]),(0,[z496,z1,z2,z3,z4,z5,z6]),(0,[z497,z1,z2,z3,z4,z5,z6]),(0,[z1,z99,z25,z3,z4,z5,z6]),(0,[z1,z2,z100,z4,z52,z5,z6])],[(0,[z331,z1,z2,z3,z4,z5,z6])],[(0,[z498,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z499,z4,z5,z6]),(0,[z1,z177,z2,z3,z5,z136,z6]),(0,[z51,z1,z2,z4,z52,z5,z6]),(1,[z1,z2,z162,z3,z46,z6])],[(0,[z1,z2,z500,z3,z4,z5,z6]),(0,[z1,z129,z2,z215,z3,z5,z6]),(0,[z1,z3,z4,z366,z5,z232,z6]),(0,[z1,z2,z3,z4,z5,z501,z6])],[(0,[z134,z331,z2,z3,z4,z5,z6]),(0,[z135,z152,z2,z3,z4,z5,z6]),(0,[z1,z25,z3,z4,z5,z6,z211]),(1,[z1,z99,z3,z4,z5,z20]),(0,[z1,z502,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z6,z503]),(0,[z1,z2,z504,z3,z4,z5,z6]),(0,[z86,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z505,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z506,z6]),(0,[z1,z2,z3,z4,z507,z5,z6]),(0,[z1,z2,z181,z3,z4,z52,z6]),(0,[z1,z2,z3,z46,z78,z5,z6])],[(0,[z508,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z509,z5,z6]),(0,[z51,z1,z2,z3,z78,z5,z6]),(0,[z1,z2,z3,z4,z5,z510,z6]),(0,[z1,z511,z3,z4,z5,z6,z33])],[(0,[z512,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z513,z6]),(0,[z1,z2,z3,z4,z5,z6,z514]),(0,[z1,z2,z515,z3,z4,z5,z6]),(0,[z1,z2,z516,z3,z4,z5,z6])],[(0,[z1,z2,z517,z3,z4,z5,z6]),(0,[z409,z1,z3,z4,z5,z136,z6]),(0,[z86,z64,z2,z3,z4,z5,z6]),(0,[z1,z518,z2,z3,z4,z5,z6])],[(0,[z1,z519,z2,z3,z4,z5,z6]),(0,[z520,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z521,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z522,z5,z6])],[(1,[z1,z2,z62,z3,z4,z5]),(0,[z523,z1,z2,z3,z4,z5,z6]),(0,[z1,z77,z2,z3,z4,z5,z278])],[(0,[z524,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z6]),(0,[z1,z2,z3,z4,z5,z525,z6]),(0,[z1,z2,z3,z4,z46,z5,z6])],[(0,[z1,z2,z526,z3,z4,z5,z6]),(0,[z1,z2,z527,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z528]),(0,[z1,z77,z2,z529,z4,z5,z6])]],
   [[(0,[z1,z2,z530,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z531]),(0,[z1,z532,z2,z3,z4,z5,z6]),(0,[z1,z533,z2,z3,z4,z5,z6])],[(1,[z1,z2,z160,z3,z4,z6])],[(0,[z1,z2,z3,z4,z534,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z535])],[(0,[z536,z1,z2,z3,z4,z5,z6]),(0,[z1,z338,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z537,z6]),(0,[z64,z1,z2,z3,z4,z5,z20]),(0,[z1,z2,z3,z150,z95,z5,z6]),(0,[z1,z2,z538,z3,z4,z5,z6])],[(0,[z1,z2,z3,z539,z4,z5,z6]),(0,[z540,z1,z2,z3,z4,z5,z6]),(0,[z30,z1,z2,z215,z3,z5,z6]),(0,[z1,z541,z2,z3,z4,z5,z6])],[(0,[z1,z2,z542,z3,z4,z5,z6])],[(1,[z1,z2,z3,z396,z5,z6]),(0,[z1,z3,z4,z5,z20,z6,z211]),(0,[z1,z2,z543,z3,z4,z5,z6])],[(0,[z57,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z3,z4,z5,z6]),(0,[z1,z544,z2,z3,z4,z5,z6]),(1,[z50,z51,z1,z2,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z545]),(0,[z1,z2,z3,z4,z458,z5,z6])]],
   [[(0,[z1,z2,z546,z3,z4,z5,z6]),(0,[z36,z1,z2,z100,z4,z5,z6]),(0,[z547,z1,z2,z3,z4,z5,z6]),(0,[z1,z548,z2,z3,z4,z5,z6]),(0,[z549,z1,z2,z3,z4,z5,z6])],[(0,[z1,z82,z3,z4,z5,z20,z6]),(0,[z550,z1,z2,z3,z4,z5,z6]),(0,[z1,z239,z2,z3,z4,z366,z6])],[(1,[z551,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z552]),(0,[z1,z2,z3,z4,z553,z5,z6]),(0,[z1,z2,z3,z4,z5,z554,z6]),(1,[z1,z2,z45,z3,z5,z278])],[(0,[z57,z1,z2,z61,z4,z5,z6]),(0,[z1,z2,z3,z4,z165,z5,z6]),(0,[z1,z2,z555,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z556]),(0,[z1,z2,z3,z4,z557,z5,z6])],[(0,[z2,z307,z3,z4,z63,z5,z6]),(0,[z1,z2,z3,z4,z5,z558,z6]),(0,[z1,z2,z559,z3,z4,z5,z6]),(0,[z1,z2,z380,z3,z5,z6,z37]),(1,[z1,z2,z300,z3,z5,z6]),(0,[z1,z560,z2,z3,z4,z5,z6]),(0,[z1,z561,z2,z3,z4,z5,z6])],[(0,[z323,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z562,z6]),(0,[z210,z1,z2,z215,z3,z5,z6]),(0,[z1,z2,z4,z52,z38,z5,z6]),(0,[z1,z2,z563,z3,z4,z5,z6])],[(0,[z564,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z565,z6]),(0,[z566,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z115,z5,z136,z6]),(0,[z19,z1,z239,z3,z4,z5,z6]),(0,[z567,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z86,z1,z2,z3,z4,z5,z20]),(0,[z1,z2,z568,z3,z4,z5,z6]),(0,[z1,z569,z2,z3,z4,z5,z6]),(1,[z204,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z570,z5,z6]),(0,[z1,z571,z2,z3,z4,z5,z6]),(0,[z36,z1,z2,z101,z4,z5,z6]),(0,[z1,z2,z101,z4,z52,z5,z6])],[(0,[z1,z2,z3,z164,z5,z136,z6]),(0,[z572,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z573]),(0,[z30,z1,z2,z3,z78,z5,z6])],[(0,[z1,z574,z2,z3,z4,z5,z6])],[(0,[z1,z2,z575,z3,z4,z5,z6]),(0,[z576,z1,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z4,z5,z6]),(0,[z29,z2,z307,z3,z4,z5,z6]),(1,[z1,z2,z4,z458,z5,z6]),(0,[z1,z577,z2,z3,z4,z5,z6])],[(0,[z1,z25,z249,z3,z4,z5,z6]),(0,[z19,z1,z3,z4,z5,z232,z6]),(1,[z1,z2,z181,z4,z52,z6]),(0,[z1,z2,z3,z4,z32,z6,z33])]],
   [[(0,[z1,z2,z578,z3,z4,z5,z6]),(0,[z29,z1,z2,z3,z4,z5,z6]),(0,[z1,z359,z2,z3,z66,z4,z5]),(0,[z1,z579,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z580,z5,z6]),(1,[z57,z2,z4,z58,z5,z6]),(0,[z64,z1,z2,z45,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z581]),(0,[z1,z582,z2,z3,z4,z5,z6])],[(0,[z583,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z584])],[(0,[z1,z2,z3,z4,z63,z5,z6]),(0,[z135,z1,z2,z3,z4,z115,z6]),(0,[z1,z2,z3,z4,z585,z5,z6]),(0,[z1,z2,z3,z4,z586,z5,z6]),(0,[z50,z51,z1,z2,z4,z5,z6]),(0,[z30,z1,z2,z3,z4,z6,z145]),(0,[z1,z2,z3,z4,z5,z587,z6])],[(0,[z1,z2,z3,z4,z588,z5,z6]),(0,[z1,z2,z3,z4,z589,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z590]),(0,[z1,z2,z591,z3,z4,z5,z6]),(0,[z1,z2,z259,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z592]),(0,[z1,z2,z3,z4,z593,z5,z6]),(1,[z210,z1,z215,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z594]),(0,[z595,z1,z2,z3,z4,z5,z6]),(0,[z1,z596,z2,z3,z4,z5,z6]),(0,[z597,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z598,z3,z4,z5,z6]),(0,[z1,z599,z2,z3,z4,z5,z6])],[(0,[z600,z1,z2,z3,z4,z5,z6]),(0,[z306,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z601,z6])]],
   [[(0,[z1,z2,z602,z3,z4,z5,z6]),(0,[z1,z2,z603,z3,z4,z5,z6]),(0,[z1,z2,z604,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z32,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z605]),(0,[z1,z2,z3,z4,z606,z5,z6]),(0,[z1,z25,z3,z4,z366,z5,z6])],[(0,[z1,z2,z4,z607,z5,z136,z6]),(0,[z1,z2,z3,z4,z5,z608,z6]),(0,[z1,z2,z100,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z609]),(0,[z1,z511,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z610,z5,z6]),(0,[z1,z2,z3,z4,z611,z5,z6]),(0,[z1,z42,z2,z66,z4,z5,z6]),(0,[z612,z1,z2,z3,z4,z5,z6]),(0,[z1,z239,z2,z43,z4,z5,z6])],[(0,[z306,z1,z2,z61,z4,z5,z6]),(0,[z135,z86,z2,z3,z4,z5,z6]),(0,[z613,z1,z2,z3,z4,z5,z6]),(0,[z614,z1,z2,z3,z4,z5,z6])],[(0,[z134,z1,z82,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z615,z5,z6]),(0,[z616,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z617,z5,z6])],[(0,[z306,z36,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z618,z6]),(0,[z1,z2,z3,z4,z619,z5,z6]),(0,[z204,z2,z3,z4,z5,z6,z33])],[(0,[z1,z2,z181,z4,z52,z5,z6]),(0,[z1,z2,z3,z4,z620,z5,z6])]],
   [[(0,[z2,z3,z4,z5,z121,z6,z206]),(0,[z1,z2,z3,z4,z150,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z145])],[(0,[z621,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z470,z6]),(0,[z135,z2,z3,z4,z5,z121,z6]),(0,[z1,z2,z3,z4,z5,z6,z622]),(0,[z1,z25,z2,z45,z3,z4,z5]),(0,[z1,z2,z100,z3,z4,z38,z5]),(0,[z623,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z624,z3,z4,z5,z6])],[(0,[z331,z1,z82,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z625,z5,z6]),(0,[z1,z2,z307,z3,z4,z5,z6]),(0,[z30,z1,z2,z3,z4,z46,z6])],[(0,[z1,z2,z3,z4,z5,z6,z626]),(0,[z627,z1,z2,z3,z4,z5,z6]),(0,[z1,z87,z2,z3,z4,z5,z39]),(0,[z1,z2,z3,z4,z5,z6,z278])],[(0,[z1,z82,z2,z3,z4,z5,z6]),(0,[z1,z2,z628,z3,z4,z5,z6]),(0,[z1,z87,z25,z2,z3,z4,z5]),(0,[z1,z629,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z630,z4,z5,z6]),(0,[z631,z1,z2,z3,z4,z5,z6])],[(0,[z152,z1,z2,z3,z4,z136,z6]),(0,[z64,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z632,z3,z4,z5,z6])],[(0,[z1,z633,z2,z3,z4,z5,z6]),(0,[z409,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z634]),(0,[z635,z1,z2,z3,z4,z5,z6]),(0,[z51,z1,z2,z45,z3,z5,z6]),(0,[z1,z2,z162,z3,z4,z6,z145]),(0,[z1,z2,z117,z3,z4,z32,z5])]],
   [[(0,[z1,z2,z3,z4,z636,z5,z6]),(0,[z1,z2,z3,z4,z607,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z637]),(0,[z1,z2,z638,z3,z4,z5,z6]),(0,[z1,z639,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z640,z5,z6]),(0,[z1,z2,z300,z3,z4,z5,z6]),(0,[z1,z2,z641,z3,z4,z5,z6])],[(0,[z1,z642,z2,z3,z4,z5,z6]),(0,[z643,z1,z2,z3,z4,z5,z6]),(0,[z1,z644,z2,z3,z4,z5,z6]),(0,[z645,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z646,z6]),(0,[z1,z2,z647,z3,z4,z5,z6]),(1,[z135,z2,z3,z4,z136,z6]),(0,[z1,z2,z178,z3,z4,z5,z6]),(0,[z1,z2,z69,z4,z52,z5,z6]),(0,[z1,z2,z648,z3,z4,z5,z6])],[(0,[z649,z1,z2,z3,z4,z5,z6]),(0,[z86,z134,z2,z3,z4,z5,z6]),(1,[z1,z42,z66,z4,z5,z6])],[(0,[z1,z80,z2,z4,z5,z136,z6]),(0,[z1,z338,z2,z3,z4,z5,z136]),(0,[z1,z2,z3,z4,z5,z6,z650]),(0,[z1,z2,z651,z3,z4,z5,z6])],[(0,[z652,z1,z2,z3,z4,z5,z6]),(0,[z1,z653,z2,z3,z4,z5,z6]),(0,[z654,z1,z2,z3,z4,z5,z6])],[(0,[z82,z2,z249,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z83]),(0,[z99,z228,z2,z3,z4,z5,z6]),(0,[z655,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z529,z4,z5,z6]),(0,[z1,z2,z3,z4,z656,z5,z6])],[(1,[z1,z2,z3,z4,z183,z5]),(0,[z36,z1,z2,z66,z4,z5,z6]),(1,[z1,z2,z245,z4,z5,z6]),(1,[z1,z129,z3,z150,z5,z6]),(0,[z19,z1,z2,z3,z4,z232,z6])]],
   [[(0,[z1,z657,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z658,z5,z6]),(0,[z1,z2,z45,z3,z4,z78,z5]),(0,[z1,z659,z2,z3,z4,z5,z6])],[(0,[z660,z1,z2,z3,z4,z5,z6]),(0,[z1,z42,z3,z66,z4,z5,z6])],[(0,[z1,z661,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z662,z4,z5,z6]),(1,[z1,z2,z3,z164,z5,z6]),(0,[z1,z2,z3,z4,z5,z663,z6]),(0,[z664,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z665]),(0,[z666,z1,z2,z3,z4,z5,z6])],[(0,[z1,z175,z2,z3,z4,z5,z6]),(1,[z1,z511,z3,z4,z5,z6])],[(0,[z667,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z101,z95,z5,z6])],[(0,[z29,z323,z2,z3,z4,z5,z6]),(0,[z1,z2,z668,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z669,z6])],[(0,[z1,z2,z3,z4,z5,z670,z6]),(0,[z1,z25,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z671,z6]),(0,[z36,z1,z2,z162,z3,z4,z6])],[(1,[z323,z2,z3,z63,z5,z6]),(1,[z1,z2,z4,z607,z5,z6]),(1,[z1,z2,z238,z3,z4,z5]),(0,[z210,z1,z215,z3,z4,z5,z6]),(0,[z36,z1,z2,z3,z4,z52,z6]),(0,[z1,z2,z3,z4,z672,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z673])]],
   [[(0,[z323,z2,z3,z4,z63,z5,z6]),(0,[z551,z99,z2,z3,z4,z5,z6]),(0,[z674,z1,z2,z3,z4,z5,z6]),(0,[z675,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z676,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z677,z5,z6]),(0,[z678,z1,z2,z3,z4,z5,z6]),(0,[z679,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z680,z5,z6])],[(0,[z19,z331,z1,z3,z4,z5,z6]),(0,[z1,z82,z2,z3,z4,z5,z470]),(0,[z152,z1,z2,z3,z4,z5,z6]),(0,[z64,z1,z111,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z681]),(0,[z1,z682,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z683,z4,z5,z6])],[(0,[z684,z1,z2,z3,z4,z5,z6])],[(0,[z685,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z45,z3,z5,z6,z278])],[(0,[z1,z2,z3,z4,z686,z5,z6]),(0,[z1,z2,z687,z3,z4,z5,z6]),(1,[z1,z2,z529,z4,z5,z6])],[(0,[z688,z1,z2,z3,z4,z5,z6]),(1,[z1,z65,z3,z4,z5,z6]),(0,[z1,z2,z160,z3,z4,z5,z6]),(1,[z1,z2,z3,z53,z5,z6])],[(1,[z1,z2,z159,z4,z5,z6]),(0,[z689,z1,z2,z3,z4,z5,z6]),(0,[z36,z30,z1,z2,z3,z4,z6]),(0,[z1,z2,z181,z3,z4,z6,z37])]],
   [[(0,[z1,z2,z690,z3,z4,z5,z6]),(0,[z1,z2,z111,z3,z4,z5,z6]),(0,[z1,z2,z3,z691,z4,z5,z6]),(0,[z1,z2,z3,z4,z692,z5,z6])],[(0,[z1,z2,z3,z4,z693,z5,z6]),(0,[z694,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z695,z6]),(0,[z30,z1,z2,z45,z3,z5,z6]),(0,[z696,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z697,z5,z6]),(0,[z1,z698,z2,z3,z4,z5,z6]),(0,[z699,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z396,z5,z6]),(0,[z551,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z700,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z701,z5,z6])],[(0,[z1,z702,z2,z3,z4,z5,z6]),(1,[z1,z359,z2,z3,z4,z5]),(0,[z1,z99,z87,z2,z3,z4,z5]),(0,[z1,z703,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z704,z5,z6]),(0,[z1,z2,z248,z3,z5,z6,z33]),(0,[z1,z2,z3,z423,z5,z6,z33])],[(1,[z1,z2,z3,z4,z5,z83]),(0,[z1,z2,z705,z3,z4,z5,z6]),(0,[z36,z1,z2,z4,z38,z5,z6])],[(0,[z706,z1,z2,z3,z4,z5,z6]),(0,[z1,z215,z3,z4,z150,z5,z6]),(0,[z30,z1,z2,z3,z150,z5,z6]),(0,[z1,z2,z3,z4,z95,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z1,z2,z3,z4,z5,z707]),(0,[z708,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z6,z709])],[(0,[z710,z249,z3,z4,z5,z6]),(0,[z1,z111,z3,z4,z5,z6]),(0,[z1,z2,z3,z711,z5,z6]),(0,[z1,z3,z4,z5,z712,z6])],[(0,[z2,z3,z4,z5,z121,z392]),(0,[z1,z2,z713,z4,z5,z6]),(0,[z1,z99,z330,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z714]),(0,[z1,z2,z3,z4,z5,z715])],[(1,[z710,z3,z4,z5,z6]),(0,[z1,z69,z716,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z717]),(1,[z36,z1,z2,z380,z6]),(0,[z1,z2,z26,z46,z5,z6])],[],[(0,[z57,z574,z2,z4,z5,z6]),(0,[z1,z2,z718,z3,z4,z5])],[(0,[z1,z2,z3,z719,z5,z6]),(0,[z1,z2,z3,z720,z5,z6]),(0,[z36,z1,z2,z4,z6,z709])]],
   [[(0,[z1,z2,z3,z721,z5,z6]),(0,[z1,z65,z45,z3,z4,z5]),(0,[z1,z87,z2,z237,z4,z5]),(0,[z103,z1,z2,z3,z4,z562]),(0,[z1,z77,z2,z3,z5,z722])],[(0,[z86,z2,z3,z4,z5,z592]),(0,[z1,z2,z3,z4,z5,z723])],[(0,[z1,z42,z66,z4,z5,z6])],[(0,[z36,z1,z2,z4,z466,z6]),(0,[z1,z2,z3,z4,z5,z724]),(0,[z1,z2,z3,z725,z5,z6]),(0,[z19,z1,z3,z4,z420,z6]),(0,[z1,z726,z3,z4,z5,z6])],[(0,[z1,z727,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z728]),(0,[z1,z2,z4,z729,z5,z6]),(0,[z204,z511,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z730]),(0,[z1,z2,z4,z52,z79,z6]),(0,[z1,z731,z3,z4,z5,z6]),(0,[z64,z532,z2,z3,z4,z5])],[(0,[z1,z2,z245,z4,z5,z6]),(0,[z1,z2,z3,z732,z5,z6]),(0,[z51,z733,z1,z2,z5,z6])],[(0,[z734,z1,z3,z4,z5,z6]),(0,[z323,z175,z2,z3,z63,z5]),(0,[z64,z2,z3,z4,z5,z728]),(0,[z1,z2,z3,z735,z5,z6]),(0,[z1,z2,z736,z4,z5,z6]),(0,[z1,z87,z2,z4,z5,z737])]],
   [[(0,[z1,z2,z3,z46,z558,z6]),(0,[z1,z2,z4,z52,z92,z6]),(0,[z1,z2,z4,z5,z737,z39])],[(0,[z1,z2,z738,z3,z5,z6]),(0,[z1,z2,z3,z164,z5,z6]),(0,[z1,z2,z3,z46,z10,z6])],[(0,[z1,z511,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z739]),(0,[z1,z2,z17,z248,z5,z6])],[(0,[z1,z177,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z740])],[(0,[z1,z2,z741,z4,z5,z6]),(0,[z283,z1,z2,z3,z78,z6])],[(0,[z1,z2,z742,z4,z5,z6]),(0,[z57,z2,z743,z4,z5,z6]),(0,[z1,z77,z2,z3,z314,z5]),(0,[z1,z2,z238,z3,z4,z5]),(0,[z1,z2,z744,z4,z5,z6]),(0,[z1,z2,z101,z13,z5,z6]),(0,[z1,z2,z100,z44,z5,z6])],[(0,[z1,z338,z2,z4,z607,z5]),(0,[z283,z1,z2,z4,z38,z6]),(0,[z1,z2,z745,z3,z5,z6]),(1,[z1,z2,z3,z5,z722])]],
   [[(0,[z1,z2,z746,z3,z4,z5]),(0,[z306,z2,z4,z5,z444,z6]),(1,[z1,z2,z4,z5,z737])],[(0,[z1,z3,z4,z5,z71,z6])],[(0,[z1,z2,z3,z747,z5,z6]),(0,[z1,z2,z748,z3,z4,z6]),(0,[z1,z42,z178,z66,z5,z6]),(0,[z1,z25,z173,z3,z4,z5]),(0,[z1,z2,z749,z4,z5,z6])],[(0,[z1,z2,z750,z4,z5,z6])],[(0,[z1,z751,z2,z3,z4,z5])],[(0,[z1,z65,z3,z4,z5,z6]),(0,[z1,z752,z2,z3,z4,z5]),(0,[z1,z2,z26,z4,z5,z6])],[(0,[z1,z2,z3,z753,z5,z6]),(0,[z1,z2,z3,z4,z5,z754]),(0,[z1,z2,z159,z4,z5,z6]),(0,[z755,z2,z3,z4,z5,z6])],[(0,[z29,z2,z756,z3,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z757]),(0,[z1,z2,z3,z4,z5,z758]),(0,[z759,z2,z3,z4,z5,z6])],[(0,[z1,z2,z760,z3,z5,z6]),(0,[z86,z2,z3,z4,z5,z224]),(0,[z2,z3,z4,z5,z6,z728]),(0,[z1,z2,z43,z396,z5,z6]),(1,[z1,z2,z761,z3,z4])],[(0,[z409,z1,z80,z4,z5,z6]),(0,[z1,z762,z3,z4,z5,z6])],[(0,[z236,z2,z3,z4,z5,z121]),(0,[z1,z2,z3,z763,z5,z6]),(0,[z36,z1,z2,z4,z6,z531]),(0,[z1,z2,z248,z56,z5,z6])],[(0,[z1,z2,z764,z3,z5,z6])],[(0,[z1,z236,z3,z4,z5,z20])],[(0,[z1,z2,z162,z3,z6,z765]),(0,[z1,z2,z117,z761,z3,z4])],[(0,[z220,z82,z3,z4,z5,z6]),(0,[z1,z80,z177,z2,z5,z6]),(0,[z766,z2,z3,z4,z5,z6])]],
   [[(0,[z710,z2,z3,z4,z5,z6]),(0,[z204,z2,z3,z4,z32,z33])],[(0,[z1,z767,z3,z4,z5,z6]),(0,[z1,z2,z768,z4,z5,z6])],[(0,[z1,z2,z769,z4,z5,z6]),(0,[z1,z770,z2,z3,z4,z5])],[(0,[z1,z771,z2,z3,z4,z5]),(0,[z1,z2,z17,z423,z5,z6])],[],[(0,[z135,z2,z3,z164,z136,z6]),(0,[z772,z2,z3,z4,z5,z6]),(0,[z1,z773,z2,z3,z4,z5])],[(0,[z1,z2,z100,z4,z492,z5]),(0,[z228,z3,z4,z5,z20,z6]),(0,[z1,z2,z3,z4,z32,z33])],[(0,[z1,z2,z774,z4,z5,z6]),(0,[z775,z2,z3,z4,z5,z6]),(0,[z1,z129,z245,z150,z5,z6]),(0,[z30,z1,z2,z3,z6,z765])]],
   [[(0,[z1,z2,z3,z4,z5,z776]),(0,[z135,z177,z2,z3,z136,z6]),(0,[z51,z283,z1,z2,z4,z6]),(0,[z36,z1,z2,z380,z6,z37]),(0,[z1,z2,z3,z777,z5,z6]),(0,[z1,z2,z4,z38,z5,z737]),(0,[z1,z2,z3,z5,z722,z278])],[(0,[z134,z82,z3,z4,z5,z470]),(0,[z135,z2,z3,z4,z183,z136]),(0,[z1,z2,z43,z4,z5,z6]),(0,[z1,z2,z778,z3,z5,z6]),(0,[z204,z2,z4,z56,z5,z6])],[(0,[z256,z249,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z779,z6]),(0,[z1,z2,z3,z4,z5,z780]),(0,[z1,z2,z3,z4,z5,z781]),(0,[z1,z2,z3,z164,z183,z5]),(1,[z1,z764,z3,z5,z6]),(0,[z1,z782,z3,z4,z5,z6])],[],[(0,[z1,z2,z603,z95,z5,z6]),(0,[z1,z129,z764,z3,z5,z6]),(0,[z1,z2,z3,z783,z5,z6])],[(0,[z1,z2,z784,z3,z4,z5]),(0,[z785,z1,z2,z4,z5,z6]),(0,[z1,z177,z2,z3,z183,z5]),(0,[z50,z1,z222,z2,z5,z6]),(0,[z2,z4,z56,z5,z6,z47])],[(0,[z1,z786,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z787]),(0,[z1,z2,z788,z4,z5,z6])],[(0,[z1,z2,z3,z789,z5,z6]),(0,[z1,z2,z4,z56,z5,z6])]],
   [[],[(0,[z1,z25,z3,z4,z5,z83]),(0,[z57,z105,z2,z4,z58,z5]),(0,[z790,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z791,z6]),(0,[z1,z77,z2,z3,z78,z5])],[(0,[z1,z80,z2,z4,z5,z6]),(0,[z30,z1,z2,z26,z6,z145]),(0,[z1,z3,z4,z32,z96,z33])],[(0,[z1,z2,z3,z792,z5,z6]),(0,[z1,z4,z56,z5,z96,z6])],[],[(0,[z1,z2,z4,z6,z709,z37])],[(0,[z1,z2,z3,z793,z5,z6]),(0,[z1,z2,z3,z4,z5,z722]),(0,[z1,z2,z3,z32,z423,z33])],[(0,[z199,z249,z3,z4,z5,z6]),(0,[z2,z743,z4,z58,z5,z6]),(0,[z1,z129,z159,z150,z5,z6]),(0,[z1,z2,z794,z3,z5,z6])]],
   [[(0,[z1,z795,z2,z3,z5,z6])],[(0,[z86,z111,z3,z4,z5,z6])],[(0,[z2,z307,z756,z3,z5,z6]),(0,[z1,z87,z2,z44,z38,z5])],[(0,[z1,z796,z3,z4,z5,z6]),(0,[z1,z797,z2,z3,z4,z5]),(0,[z1,z274,z69,z4,z5,z6]),(0,[z733,z1,z2,z3,z5,z6]),(0,[z2,z3,z4,z5,z6,z798])],[(0,[z1,z2,z799,z3,z4,z5]),(0,[z1,z2,z756,z3,z5,z6]),(0,[z1,z2,z568,z95,z5,z6]),(0,[z1,z2,z3,z4,z800,z6]),(0,[z1,z2,z3,z801,z5,z6]),(0,[z1,z2,z4,z802,z5,z6])],[(0,[z803,z2,z3,z4,z5,z6])],[(0,[z1,z804,z2,z3,z4,z5]),(0,[z2,z61,z743,z4,z5,z6]),(0,[z135,z2,z3,z4,z669,z6]),(0,[z1,z2,z4,z805,z5,z6]),(0,[z1,z2,z806,z3,z4,z6]),(0,[z807,z2,z3,z4,z5,z6]),(0,[z1,z2,z808,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z809]),(0,[z1,z2,z3,z5,z722,z6])],[(0,[z1,z2,z810,z4,z5,z6]),(0,[z36,z30,z1,z2,z101,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z811]),(0,[z1,z77,z2,z3,z93,z5])],[(0,[z36,z1,z2,z4,z618,z6]),(0,[z1,z2,z45,z3,z5,z722])],[(0,[z1,z2,z812,z4,z5,z6])],[(0,[z1,z338,z2,z3,z4,z5]),(0,[z1,z80,z4,z5,z71,z6]),(0,[z86,z2,z3,z4,z5,z601]),(0,[z1,z3,z4,z5,z20,z813])],[(0,[z86,z2,z3,z4,z5,z728]),(0,[z1,z2,z3,z814,z5,z6]),(0,[z1,z2,z4,z815,z5,z6])],[(0,[z1,z2,z816,z4,z5,z6]),(0,[z1,z2,z817,z3,z5,z6])],[(0,[z1,z764,z3,z4,z5,z6]),(0,[z1,z2,z240,z396,z5,z6]),(0,[z551,z87,z2,z3,z4,z5]),(0,[z733,z1,z2,z101,z5,z6])],[(0,[z1,z2,z3,z818,z5,z6]),(0,[z1,z2,z538,z95,z5,z6])]],
   [[(0,[z1,z2,z819,z4,z5,z6]),(0,[z1,z2,z3,z4,z820,z6])],[(0,[z228,z2,z3,z4,z5,z6]),(0,[z1,z821,z3,z4,z5,z6]),(0,[z1,z333,z3,z150,z5,z6]),(0,[z1,z2,z822,z4,z5,z6]),(0,[z1,z2,z146,z4,z5,z6])],[],[(0,[z134,z82,z3,z4,z5,z83]),(0,[z1,z2,z823,z3,z5,z6]),(0,[z1,z2,z3,z824,z5,z6]),(0,[z1,z2,z3,z825,z5,z6])],[(0,[z1,z2,z826,z4,z5,z6]),(0,[z1,z2,z827,z3,z5,z6]),(0,[z1,z716,z3,z4,z5,z6]),(0,[z1,z828,z2,z3,z4,z5]),(0,[z1,z2,z44,z38,z5,z6]),(0,[z829,z2,z3,z4,z5,z6]),(0,[z1,z2,z830,z4,z5,z6])],[(0,[z1,z65,z3,z4,z5,z83]),(0,[z1,z2,z3,z4,z831,z6])],[(0,[z1,z2,z832,z4,z5,z6]),(0,[z135,z80,z2,z4,z136,z6]),(0,[z1,z3,z4,z5,z813,z211]),(0,[z283,z1,z2,z101,z5,z6]),(1,[z1,z2,z4,z6,z709])],[(0,[z1,z175,z2,z3,z4,z5]),(0,[z1,z833,z3,z4,z5,z6])]],
   [[(0,[z1,z338,z3,z4,z5,z71]),(0,[z1,z2,z4,z52,z312,z6]),(0,[z1,z2,z834,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z835]),(0,[z134,z3,z4,z5,z608,z6]),(0,[z3,z4,z5,z96,z6,z47])],[(0,[z1,z42,z716,z4,z5,z6])],[(0,[z1,z80,z2,z4,z183,z5]),(0,[z1,z2,z3,z4,z5,z836]),(0,[z1,z2,z837,z4,z5,z6]),(0,[z1,z2,z259,z240,z5,z6]),(0,[z30,z1,z2,z3,z6,z531])],[(0,[z249,z3,z4,z5,z70,z6]),(0,[z1,z2,z838,z3,z5,z6]),(0,[z1,z2,z3,z165,z5,z6]),(0,[z839,z2,z3,z4,z5,z6]),(0,[z840,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z841]),(0,[z1,z2,z380,z3,z5,z6]),(0,[z1,z511,z4,z56,z5,z6])],[],[(0,[z134,z82,z3,z4,z5,z6]),(0,[z2,z249,z3,z4,z5,z470]),(0,[z1,z80,z2,z164,z5,z6]),(0,[z2,z3,z4,z5,z6,z47]),(0,[z1,z2,z178,z3,z5,z6]),(0,[z1,z2,z240,z4,z5,z6]),(0,[z204,z3,z4,z5,z96,z6])],[(0,[z1,z842,z2,z3,z4,z5]),(0,[z1,z2,z843,z4,z5,z6]),(0,[z1,z2,z88,z4,z52,z6]),(0,[z1,z2,z844,z3,z5,z6]),(0,[z1,z2,z845,z3,z4,z5]),(0,[z1,z764,z3,z150,z5,z6]),(0,[z1,z2,z100,z4,z5,z213])]],
   [[(0,[z1,z2,z3,z4,z5,z846])],[(0,[z1,z2,z3,z4,z847,z6])],[(0,[z50,z1,z2,z238,z4,z5]),(0,[z1,z2,z246,z3,z46,z6]),(0,[z50,z733,z1,z2,z5,z6]),(0,[z204,z2,z17,z4,z5,z6])],[(0,[z1,z2,z214,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z848])],[(0,[z1,z3,z4,z5,z96,z6])],[(0,[z1,z849,z3,z4,z5,z6]),(0,[z1,z2,z850,z4,z5,z6])],[(0,[z1,z2,z851,z3,z4,z5]),(0,[z204,z2,z248,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z852]),(0,[z1,z2,z3,z5,z6,z765]),(0,[z204,z2,z3,z423,z5,z6]),(0,[z2,z17,z4,z5,z6,z47])]],
   [[(0,[z0,z1,z69,z4,z5,z6]),(0,[z1,z2,z17,z4,z5,z6])],[(0,[z1,z2,z743,z4,z5,z6]),(0,[z323,z2,z756,z3,z5,z6]),(0,[z283,z1,z2,z66,z4,z6]),(0,[z1,z2,z4,z853,z5,z6]),(1,[z283,z1,z2,z101,z6])],[(0,[z1,z2,z854,z3,z5,z6])],[(0,[z1,z2,z3,z855,z5,z6]),(0,[z1,z2,z164,z607,z5,z6]),(0,[z1,z2,z529,z78,z5,z6])],[(0,[z551,z2,z100,z3,z4,z5]),(0,[z1,z2,z856,z3,z5,z6]),(0,[z1,z2,z248,z3,z5,z6])],[(0,[z1,z857,z3,z4,z5,z6]),(0,[z1,z2,z3,z423,z5,z6]),(0,[z1,z17,z4,z5,z96,z6])],[(0,[z1,z858,z3,z4,z5,z6]),(0,[z1,z3,z164,z5,z71,z6]),(0,[z1,z2,z3,z4,z5,z813])],[(0,[z1,z2,z761,z3,z4,z32])]],
   [[(0,[z1,z338,z177,z2,z3,z5])],[(0,[z323,z114,z2,z3,z5,z6]),(0,[z283,z1,z2,z3,z150,z6]),(0,[z1,z859,z2,z3,z4,z5]),(0,[z1,z2,z4,z860,z5,z6]),(0,[z1,z77,z2,z529,z78,z5])],[(0,[z331,z596,z3,z4,z5,z6]),(0,[z1,z861,z2,z3,z5,z6])],[(0,[z1,z2,z862,z4,z5,z6]),(0,[z64,z1,z2,z300,z3,z5]),(0,[z863,z2,z3,z4,z5,z6]),(0,[z283,z1,z2,z3,z4,z6])],[(0,[z1,z2,z3,z864,z5,z6])],[],[(0,[z1,z865,z3,z4,z5,z6]),(0,[z2,z3,z4,z183,z115,z5]),(0,[z51,z1,z2,z98,z3,z5]),(0,[z1,z629,z2,z3,z78,z5])],[(0,[z1,z866,z2,z3,z4,z5]),(0,[z867,z1,z3,z4,z5,z6]),(0,[z1,z2,z598,z95,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z868]),(0,[z2,z3,z4,z869,z136,z6]),(0,[z1,z2,z3,z6,z765,z145])],[(0,[z1,z2,z3,z4,z5,z870]),(0,[z871,z2,z3,z4,z5,z6])],[(0,[z1,z3,z4,z5,z872,z6]),(0,[z1,z25,z3,z4,z5,z347]),(0,[z1,z99,z3,z4,z5,z813]),(0,[z1,z2,z181,z380,z3,z6])],[(0,[z1,z2,z873,z3,z5,z6])],[(0,[z64,z2,z3,z4,z5,z121]),(0,[z1,z2,z3,z874,z5,z6]),(0,[z0,z1,z716,z4,z5,z6]),(0,[z1,z2,z162,z26,z4,z6]),(0,[z103,z1,z2,z117,z3,z4])],[(0,[z1,z2,z3,z4,z5,z875]),(0,[z1,z2,z876,z4,z5,z6])],[(0,[z1,z4,z607,z5,z71,z6]),(0,[z64,z1,z2,z146,z4,z5]),(0,[z2,z3,z4,z5,z6,z877]),(0,[z283,z1,z2,z101,z4,z6]),(0,[z1,z2,z878,z3,z4,z6])],[(0,[z22,z249,z3,z4,z5,z6]),(0,[z1,z359,z42,z66,z4,z5])]],
   [[(0,[z1,z879,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z880,z6])],[(0,[z1,z881,z3,z4,z5,z6]),(0,[z882,z2,z3,z4,z5,z6]),(0,[z1,z2,z98,z3,z46,z5]),(0,[z1,z2,z883,z3,z4,z5]),(0,[z1,z2,z181,z4,z557,z6])],[(0,[z1,z2,z3,z4,z5,z884]),(0,[z1,z2,z3,z4,z5,z885]),(0,[z1,z886,z3,z4,z5,z6]),(0,[z36,z1,z2,z380,z5,z6])],[(0,[z1,z2,z4,z887,z5,z6]),(0,[z1,z2,z888,z3,z5,z6]),(0,[z30,z1,z2,z3,z6,z145])],[(0,[z1,z889,z3,z4,z5,z6]),(0,[z29,z2,z307,z3,z5,z6]),(0,[z635,z30,z1,z2,z3,z6])],[],[],[(0,[z1,z2,z890,z3,z4,z5]),(0,[z1,z2,z101,z368,z5,z6]),(0,[z1,z2,z100,z4,z5,z329])]],
   [[(0,[z306,z2,z61,z4,z5,z6]),(0,[z891,z1,z2,z3,z4,z6]),(0,[z1,z87,z65,z3,z4,z5]),(0,[z1,z2,z892,z4,z5,z6]),(0,[z1,z2,z162,z3,z287,z6])],[(0,[z29,z2,z3,z5,z587,z6]),(0,[z893,z2,z3,z4,z5,z6])],[(0,[z86,z2,z3,z4,z186,z5]),(0,[z1,z2,z894,z3,z5,z6]),(0,[z1,z2,z895,z3,z4,z5]),(0,[z1,z2,z896,z4,z5,z6]),(0,[z1,z897,z2,z3,z4,z5]),(0,[z1,z898,z3,z4,z5,z6])],[(0,[z331,z249,z3,z4,z5,z6]),(0,[z551,z77,z2,z3,z4,z5]),(0,[z283,z1,z2,z101,z95,z6])],[(0,[z19,z1,z3,z4,z35,z6]),(0,[z323,z2,z62,z3,z63,z5]),(0,[z1,z2,z3,z899,z5,z6])],[(0,[z36,z1,z2,z238,z4,z5]),(0,[z551,z2,z3,z4,z5,z211]),(0,[z1,z511,z17,z4,z5,z6])],[(0,[z1,z2,z900,z4,z5,z6]),(0,[z1,z2,z901,z3,z4,z5]),(0,[z1,z338,z2,z3,z164,z5])],[(1,[z2,z756,z3,z5,z6]),(0,[z1,z42,z238,z66,z4,z5]),(0,[z1,z2,z100,z291,z4,z5]),(0,[z511,z3,z4,z5,z6,z47])]],
   [[(0,[z1,z2,z902,z3,z5,z6]),(0,[z409,z1,z4,z607,z5,z6]),(0,[z1,z196,z2,z3,z4,z5]),(0,[z1,z2,z100,z4,z5,z39]),(0,[z1,z2,z903,z4,z5,z6])],[(0,[z1,z2,z904,z3,z4,z6]),(0,[z1,z2,z62,z3,z4,z5]),(0,[z1,z905,z3,z4,z5,z6]),(0,[z50,z1,z2,z5,z6,z609]),(0,[z1,z511,z248,z3,z5,z6])],[(0,[z1,z177,z3,z5,z71,z6]),(0,[z906,z1,z2,z3,z4,z6]),(0,[z2,z3,z4,z5,z6,z907]),(0,[z1,z2,z43,z259,z5,z6])],[(0,[z1,z2,z3,z908,z5,z6]),(0,[z86,z2,z3,z4,z5,z9]),(0,[z1,z644,z66,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z909]),(0,[z283,z1,z2,z45,z3,z6]),(0,[z1,z2,z3,z4,z5,z910]),(0,[z1,z2,z911,z4,z5,z6])],[(0,[z2,z3,z4,z5,z121,z728]),(0,[z1,z2,z716,z4,z5,z6]),(0,[z1,z912,z2,z3,z4,z5]),(0,[z1,z3,z4,z5,z913,z6]),(0,[z914,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z915]),(0,[z1,z3,z4,z5,z20,z556]),(0,[z1,z2,z160,z3,z4,z6]),(0,[z1,z2,z4,z5,z737,z6]),(0,[z1,z2,z916,z4,z5,z6]),(0,[z204,z103,z2,z3,z4,z5])],[(0,[z1,z2,z917,z3,z4,z5]),(0,[z1,z511,z3,z4,z32,z33])],[(0,[z1,z2,z3,z918,z5,z6]),(0,[z1,z3,z4,z5,z919,z6]),(0,[z1,z333,z66,z4,z5,z6]),(0,[z1,z2,z3,z920,z5,z6]),(0,[z1,z2,z4,z921,z5,z6]),(0,[z99,z228,z3,z4,z5,z20])]],
   [[(0,[z1,z2,z3,z922,z5,z6])],[(0,[z30,z1,z2,z3,z670,z6]),(0,[z1,z2,z3,z4,z923,z5]),(0,[z36,z1,z2,z4,z6,z143])],[(1,[z2,z3,z4,z5,z728]),(0,[z1,z2,z3,z396,z5,z6]),(0,[z1,z2,z380,z52,z5,z6]),(0,[z30,z1,z2,z3,z6,z673])],[],[(0,[z1,z924,z3,z4,z5,z6]),(0,[z1,z77,z2,z146,z78,z5]),(0,[z204,z2,z3,z4,z32,z5])],[(0,[z57,z2,z214,z4,z58,z5]),(0,[z1,z2,z3,z925,z5,z6]),(0,[z1,z2,z4,z926,z5,z6]),(0,[z927,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z928,z5,z6]),(0,[z1,z2,z3,z929,z5,z6]),(0,[z1,z2,z4,z930,z5,z6])],[(0,[z1,z931,z3,z4,z5,z6]),(0,[z1,z2,z932,z4,z5,z6]),(0,[z30,z1,z2,z3,z368,z6]),(0,[z1,z2,z933,z3,z5,z6])],[(0,[z1,z2,z934,z4,z5,z6]),(0,[z51,z1,z2,z5,z6,z189]),(0,[z36,z1,z2,z691,z4,z6]),(0,[z1,z2,z45,z3,z5,z278])]],
   [[(0,[z1,z2,z238,z4,z95,z5]),(0,[z1,z703,z215,z3,z5,z6]),(0,[z935,z1,z2,z3,z4,z6]),(0,[z30,z1,z2,z26,z5,z6])],[(0,[z1,z2,z4,z936,z5,z6]),(0,[z1,z2,z3,z4,z5,z937]),(0,[z1,z2,z376,z95,z5,z6]),(0,[z1,z2,z101,z691,z5,z6])],[(1,[z1,z716,z4,z5,z6]),(0,[z1,z2,z938,z4,z5,z6]),(0,[z36,z1,z2,z4,z6,z37]),(0,[z1,z2,z181,z4,z6,z709])],[(0,[z939,z1,z2,z3,z5,z6]),(0,[z409,z1,z338,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z940])],[(0,[z1,z941,z2,z4,z5,z6]),(0,[z1,z2,z942,z3,z5,z6]),(0,[z1,z87,z2,z300,z38,z5])],[(0,[z943,z1,z2,z4,z5,z6])],[(0,[z2,z743,z3,z4,z5,z6]),(0,[z1,z2,z944,z3,z5,z6]),(0,[z1,z2,z259,z3,z5,z6])],[(0,[z1,z2,z945,z3,z4,z6]),(0,[z1,z2,z946,z4,z5,z6]),(0,[z86,z595,z2,z3,z4,z5]),(0,[z1,z3,z4,z5,z947,z6])]],
   [[(0,[z1,z65,z100,z3,z4,z5]),(0,[z210,z1,z764,z3,z5,z6]),(0,[z228,z25,z3,z4,z5,z6])],[(0,[z948,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z949,z5,z6]),(0,[z1,z2,z45,z3,z184,z5]),(0,[z1,z2,z950,z3,z5,z6]),(0,[z1,z2,z3,z46,z297,z6]),(0,[z1,z2,z17,z4,z32,z33])],[(0,[z1,z2,z3,z4,z5,z6]),(0,[z409,z1,z3,z4,z5,z6]),(0,[z1,z177,z2,z607,z5,z6]),(0,[z1,z2,z3,z4,z951,z6]),(0,[z1,z3,z4,z5,z813,z6]),(0,[z1,z2,z4,z458,z5,z6]),(0,[z36,z1,z2,z380,z4,z6])],[(0,[z1,z2,z3,z4,z952,z5]),(0,[z1,z716,z66,z4,z5,z6]),(0,[z1,z2,z181,z4,z52,z6])],[(0,[z953,z1,z2,z3,z5,z6]),(0,[z64,z65,z3,z4,z5,z121]),(0,[z1,z2,z954,z4,z5,z6])],[(0,[z1,z2,z955,z3,z5,z6]),(0,[z1,z2,z956,z4,z5,z6]),(0,[z1,z25,z3,z4,z5,z211]),(0,[z1,z2,z160,z101,z95,z6]),(0,[z1,z2,z248,z3,z32,z33])],[(0,[z957,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z958]),(0,[z1,z959,z3,z4,z5,z6]),(0,[z1,z960,z3,z4,z5,z6])]],
   [[(0,[z86,z1,z2,z300,z3,z5])],[(0,[z135,z338,z2,z3,z4,z136]),(0,[z86,z2,z369,z3,z4,z5]),(0,[z210,z1,z215,z3,z5,z6]),(0,[z1,z2,z45,z3,z5,z514])],[(0,[z1,z961,z3,z4,z5,z6])],[(0,[z1,z2,z66,z165,z5,z6]),(0,[z283,z1,z2,z101,z3,z6])],[(0,[z64,z2,z3,z4,z5,z367]),(0,[z292,z36,z1,z2,z4,z6])],[(0,[z2,z3,z4,z5,z869,z6]),(0,[z962,z2,z3,z4,z5,z6]),(0,[z1,z2,z963,z3,z5,z6])],[(0,[z1,z964,z3,z4,z5,z6]),(0,[z1,z59,z215,z3,z5,z6]),(0,[z551,z2,z3,z4,z5,z20]),(0,[z1,z2,z45,z3,z5,z528])],[(0,[z1,z965,z3,z4,z5,z6]),(0,[z1,z2,z3,z966,z5,z6]),(0,[z1,z317,z69,z4,z5,z6]),(0,[z1,z3,z4,z5,z967,z6])]],
   [[(0,[z1,z2,z968,z3,z4,z5]),(0,[z1,z969,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z970]),(0,[z971,z2,z3,z4,z5,z6])],[(0,[z1,z2,z972,z4,z5,z6]),(0,[z1,z710,z3,z4,z5,z6]),(0,[z1,z338,z80,z2,z4,z5]),(0,[z1,z2,z3,z4,z32,z669]),(0,[z1,z99,z2,z300,z3,z5])],[(0,[z1,z973,z3,z4,z5,z6]),(0,[z51,z1,z2,z505,z5,z6]),(0,[z974,z2,z3,z4,z5,z6])],[(0,[z1,z2,z975,z4,z5,z6]),(0,[z1,z629,z2,z4,z38,z5])],[(0,[z1,z2,z976,z4,z5,z6]),(0,[z1,z42,z66,z165,z5,z6]),(0,[z1,z2,z423,z56,z5,z6])],[(0,[z1,z2,z977,z3,z5,z6]),(0,[z1,z978,z3,z4,z5,z6]),(0,[z979,z2,z3,z4,z5,z6]),(0,[z1,z2,z98,z3,z4,z5]),(0,[z1,z980,z2,z3,z4,z5])],[],[(0,[z1,z2,z3,z981,z5,z6]),(0,[z1,z3,z4,z5,z20,z83]),(1,[z1,z3,z4,z5,z813]),(0,[z2,z3,z4,z5,z6,z982])]],
   [[(0,[z1,z2,z3,z4,z5,z470]),(0,[z1,z983,z3,z4,z5,z6]),(0,[z135,z3,z4,z71,z136,z6]),(0,[z1,z3,z4,z5,z984,z6]),(0,[z86,z2,z3,z4,z5,z206]),(0,[z733,z1,z2,z4,z5,z6])],[(0,[z331,z710,z3,z4,z5,z6]),(0,[z64,z502,z2,z3,z4,z5]),(0,[z1,z2,z985,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z986]),(0,[z1,z25,z2,z300,z3,z5]),(0,[z1,z25,z27,z3,z4,z5]),(0,[z2,z3,z4,z5,z6,z987])],[(0,[z1,z2,z3,z4,z5,z988]),(0,[z551,z99,z3,z4,z5,z20]),(0,[z1,z2,z3,z4,z5,z737]),(0,[z1,z2,z3,z78,z5,z191])],[(0,[z1,z989,z3,z4,z5,z6])],[(0,[z1,z2,z4,z990,z5,z6]),(0,[z1,z2,z215,z159,z5,z6]),(0,[z1,z99,z2,z146,z4,z5])],[(0,[z1,z2,z991,z4,z5,z6]),(0,[z1,z992,z2,z3,z5,z6]),(0,[z1,z77,z65,z3,z4,z5]),(0,[z1,z2,z993,z4,z5,z6]),(0,[z19,z1,z3,z4,z232,z6]),(0,[z1,z25,z3,z4,z5,z813]),(0,[z1,z2,z761,z3,z4,z33])],[(0,[z1,z2,z3,z4,z5,z994]),(0,[z135,z2,z3,z4,z136,z6]),(0,[z995,z1,z3,z4,z5,z6])],[(0,[z1,z2,z3,z996,z5,z6])]],
   [[(0,[z1,z2,z3,z997,z5,z6]),(0,[z1,z657,z3,z4,z5,z20]),(0,[z1,z2,z998,z3,z5,z6]),(0,[z1,z99,z604,z3,z4,z5]),(0,[z30,z1,z2,z26,z4,z6])],[(0,[z999,z1,z2,z3,z5,z6]),(0,[z1,z65,z3,z4,z5,z211]),(1,[z1,z2,z3,z6,z765]),(0,[z1,z2,z4,z32,z56,z33])],[(0,[z1,z2,z238,z4,z52,z5]),(0,[z1,z2,z98,z3,z95,z5]),(0,[z1,z132,z3,z150,z5,z6]),(0,[z1,z2,z4,z5,z6,z709])],[(0,[z1,z1000,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z183,z5]),(0,[z409,z1,z3,z4,z183,z5]),(0,[z1,z129,z3,z150,z5,z6]),(0,[z1,z129,z98,z3,z150,z5]),(0,[z1001,z2,z3,z4,z5,z6])],[(0,[z1,z1002,z2,z3,z4,z5]),(0,[z30,z1,z2,z3,z123,z6]),(0,[z1,z25,z2,z146,z4,z5]),(0,[z551,z2,z45,z3,z4,z5]),(0,[z1,z2,z162,z3,z46,z6])],[(0,[z1,z2,z3,z1003,z5,z6]),(0,[z1,z2,z3,z4,z869,z6]),(0,[z1,z2,z1004,z3,z5,z6])],[(0,[z409,z1,z3,z164,z5,z6]),(0,[z50,z1,z2,z195,z5,z6]),(0,[z1,z99,z3,z4,z5,z20])],[(0,[z1,z1005,z3,z4,z5,z6]),(0,[z1,z2,z1006,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z1007]),(0,[z1,z2,z3,z4,z1008,z5]),(0,[z1,z2,z101,z95,z5,z6]),(0,[z1,z2,z3,z78,z5,z722])],[(0,[z1,z2,z1009,z4,z5,z6]),(0,[z1,z2,z1010,z4,z5,z6]),(0,[z1011,z2,z3,z4,z5,z6]),(0,[z51,z1,z450,z2,z5,z6]),(0,[z1,z2,z4,z52,z6,z709])],[(0,[z1,z2,z3,z4,z5,z1012]),(0,[z36,z1,z2,z53,z6,z37])],[(0,[z1,z2,z4,z607,z5,z6]),(0,[z323,z2,z3,z63,z5,z6]),(0,[z64,z111,z3,z4,z5,z121]),(0,[z1,z2,z1013,z3,z5,z6]),(0,[z1,z2,z3,z1014,z5,z6])],[],[(0,[z283,z1,z2,z100,z4,z6]),(0,[z1015,z2,z3,z4,z5,z6]),(0,[z1,z511,z3,z423,z5,z6])],[(0,[z64,z659,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z967,z6]),(0,[z1016,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z46,z6,z765])]],
   [[(0,[z1,z2,z3,z4,z5,z1017]),(0,[z1,z215,z764,z3,z5,z6])],[(0,[z1,z1018,z2,z3,z4,z5]),(0,[z1,z2,z529,z4,z5,z6]),(0,[z1,z2,z1019,z4,z5,z6]),(0,[z1020,z2,z3,z4,z5,z6])],[(0,[z1,z196,z129,z3,z150,z5]),(0,[z1,z2,z3,z53,z5,z6])],[(0,[z86,z249,z3,z4,z5,z20]),(0,[z1,z2,z1021,z3,z4,z5]),(0,[z1,z2,z95,z619,z5,z6])],[(0,[z1,z3,z4,z967,z232,z6]),(1,[z733,z1,z2,z5,z6])],[(0,[z283,z1,z2,z69,z4,z6])],[(0,[z1,z1022,z3,z4,z5,z6]),(0,[z50,z51,z1,z2,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1023]),(0,[z1,z2,z1024,z4,z5,z6]),(0,[z86,z2,z398,z3,z4,z5]),(0,[z36,z1,z2,z380,z3,z6])]],
   [[(0,[z1,z2,z4,z1025,z5,z6]),(0,[z2,z756,z3,z4,z5,z6]),(0,[z1,z359,z2,z3,z4,z5]),(1,[z30,z1,z2,z26,z6])],[(0,[z551,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z83]),(0,[z1,z2,z1026,z4,z5,z6]),(0,[z1,z2,z1027,z4,z5,z6]),(0,[z1,z2,z45,z3,z586,z5])],[(0,[z1,z2,z3,z1028,z5,z6]),(0,[z1,z2,z1029,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1030]),(0,[z1031,z1,z2,z3,z4,z5]),(0,[z2,z248,z3,z5,z6,z47]),(0,[z2,z3,z423,z5,z6,z47])],[(0,[z1,z2,z3,z4,z5,z1032]),(0,[z2,z756,z3,z63,z5,z6]),(0,[z86,z2,z3,z4,z5,z503]),(0,[z409,z1,z177,z3,z5,z6]),(0,[z1,z2,z1033,z4,z5,z6]),(0,[z1,z2,z300,z3,z5,z6])],[(0,[z1,z2,z3,z1034,z5,z6]),(0,[z1035,z2,z3,z4,z5,z6])],[(0,[z1,z2,z1036,z4,z5,z6]),(0,[z111,z3,z4,z5,z121,z6]),(0,[z1,z2,z1037,z4,z5,z6])],[(0,[z204,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z1038,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z1039]),(0,[z1,z1040,z3,z4,z5,z6]),(0,[z1,z2,z1041,z4,z5,z6]),(0,[z1,z2,z1042,z3,z4,z5]),(0,[z1,z2,z1043,z3,z5,z6]),(0,[z1,z1044,z3,z4,z5,z6])],[(0,[z2,z3,z4,z32,z47,z33]),(0,[z1,z248,z3,z5,z96,z6]),(0,[z1,z3,z423,z5,z96,z6])],[(0,[z2,z1045,z3,z4,z5,z6]),(0,[z1,z2,z4,z38,z5,z573]),(0,[z1,z2,z100,z4,z5,z737]),(0,[z103,z1,z2,z761,z3,z4])],[(0,[z1,z2,z1046,z3,z4,z6]),(0,[z134,z657,z3,z4,z5,z6]),(0,[z1,z1047,z3,z4,z5,z6])],[(0,[z1,z2,z4,z1048,z5,z6]),(0,[z1,z2,z159,z150,z5,z6])],[(0,[z1,z2,z1049,z4,z5,z6]),(0,[z2,z3,z4,z5,z728,z206]),(0,[z30,z1,z2,z98,z3,z5]),(0,[z283,z1,z2,z215,z3,z6]),(0,[z1,z2,z45,z529,z5,z6])],[(0,[z1,z1050,z3,z4,z5,z6]),(0,[z1,z2,z3,z44,z5,z6])],[(0,[z135,z2,z4,z607,z136,z6]),(0,[z1,z2,z69,z165,z5,z6]),(0,[z19,z1,z3,z4,z967,z6]),(0,[z1,z2,z3,z4,z1051,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z1052]),(0,[z57,z2,z4,z58,z5,z6]),(0,[z135,z409,z3,z4,z136,z6]),(0,[z30,z1,z2,z458,z6,z145]),(0,[z1,z2,z3,z4,z6,z765]),(0,[z1,z2,z1053,z4,z5,z6])],[(0,[z1,z1054,z3,z4,z5,z6])],[(0,[z1,z3,z4,z366,z495,z6]),(0,[z1,z2,z3,z4,z5,z1055]),(0,[z1,z65,z3,z4,z5,z20])],[(0,[z1,z2,z3,z1056,z5,z6]),(0,[z1,z1057,z2,z4,z5,z6])],[(0,[z1058,z1,z2,z3,z4,z6]),(0,[z134,z710,z3,z4,z5,z6]),(0,[z1,z3,z4,z183,z5,z71]),(0,[z1,z2,z4,z607,z183,z5]),(0,[z1,z2,z3,z1059,z5,z6]),(0,[z1060,z1,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z1061,z6]),(0,[z1,z2,z1062,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1063])],[(0,[z1,z87,z2,z363,z4,z5]),(0,[z1,z2,z761,z3,z4,z5])],[(1,[z2,z743,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1064]),(0,[z1,z2,z1065,z4,z5,z6]),(0,[z1,z2,z3,z1066,z5,z6])]],
   [[(0,[z86,z2,z3,z4,z5,z382]),(0,[z1,z2,z3,z4,z5,z1067]),(0,[z1,z2,z530,z95,z5,z6]),(0,[z733,z1,z2,z95,z5,z6])],[],[(0,[z1,z2,z1068,z4,z5,z6])],[(0,[z134,z2,z3,z4,z5,z470]),(0,[z135,z2,z3,z4,z183,z5]),(0,[z1,z2,z761,z3,z4,z6])],[(0,[z82,z710,z3,z4,z5,z6]),(0,[z50,z283,z1,z2,z3,z6])],[(0,[z135,z2,z3,z4,z869,z6]),(0,[z1069,z2,z3,z4,z5,z6]),(0,[z30,z1,z2,z26,z3,z6])],[(0,[z86,z1,z2,z146,z4,z5]),(0,[z1,z1070,z3,z4,z5,z6]),(0,[z1,z2,z3,z1071,z5,z6]),(0,[z1,z87,z2,z4,z38,z5])],[(0,[z1,z2,z3,z1072,z5,z6]),(0,[z1,z105,z2,z3,z4,z5]),(0,[z306,z2,z743,z4,z5,z6]),(0,[z1,z3,z4,z5,z1073,z6]),(0,[z1,z2,z676,z95,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 553) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 553).take 495) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1048)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [553, 495] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_nil pbend))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 166).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 166).take 90).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [166, 90] = true :=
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

end PEqualNP.Outside.L_meta_85075

theorem PEqualNP.Outside.L_meta_85075 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132936 * 2 ^ 32 + 3934830592) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132936 * 2 ^ 32 + 3934830592) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_85075.solve