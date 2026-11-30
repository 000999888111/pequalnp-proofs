import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_82277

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
  Nat.testBit (3901270144 * 2 ^ 32 + 3901227008) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x02001ab5dde0edb4#64 ++ 0x902001ab5dde0edb#64 ++ 0xffdc3fffffe1fffb#64 ++ 0xfffdc3fffffe1fff#64 : BitVec 256),
   (0x8101c55c2eee16d2#64 ++ 0x48101c55c2eee16d#64 ++ 0xfbbfc7fc3ffe1ffd#64 ++ 0xefbbfc7fc3ffe1ff#64 : BitVec 256),
   (0x5096e98ec3776381#64 ++ 0xc5096e98ec377638#64 ++ 0x6577f98fc3ffe38e#64 ++ 0xb6577f98fc3ffe38#64 : BitVec 256),
   (0xc84f760f743bbc00#64 ++ 0x3c84f760f743bbc0#64 ++ 0xb667fe0ffc3ffc0f#64 ++ 0x3b667fe0ffc3ffc0#64 : BitVec 256),
   (0x383fbfe0001ddb60#64 ++ 0x0383fbfe0001ddb6#64 ++ 0x3fbffff0003fffff#64 ++ 0xc3fbffff0003ffff#64 : BitVec 256),
   (0x07fffffbbb800000#64 ++ 0x007fffffbbb80000#64 ++ 0xc7c7ffffffc0000f#64 ++ 0xfc7c7ffffffc0000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [13, 4]⟩, ⟨.and, [11, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x000000044460edb4 0x9000000044460edb 0x381800000021fff0 0x0381800000021fff

def z1 : W := mkw 0x02001ab5dde0edb4 0x902001ab5dde0edb 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z2 : W := mkw 0x383fbfe0001ddb60 0x0383fbfe0001ddb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z3 : W := mkw 0x5096e98a83170201 0x45096e98a8317020 0x4567f98fc3de000e 0xb4567f98fc3de000

def z4 : W := mkw 0x5096e98ec3776381 0xc5096e98ec377638 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z5 : W := mkw 0x8101c55c2eee16d2 0x48101c55c2eee16d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z6 : W := mkw 0xc84f760f743bbc00 0x3c84f760f743bbc0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z7 : W := mkw 0x07fffffbbb800000 0x007fffffbbb80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z8 : W := mkw 0xca4f763f7cbbbc34 0x3ca4f763f7cbbbc3 0xbeeffe7ffc3ffc7f 0x7beeffe7ffc3ffc7

def z9 : W := mkw 0x07c0401bbb800000 0x007c0401bbb80000 0xc040000fffc00000 0x3c040000fffc0000

def z10 : W := mkw 0x38000000001ddb60 0x038000000001ddb6 0x38380000003ffff0 0x038380000003ffff

def z11 : W := mkw 0x0101c5582a800000 0x00101c5582a80000 0xc387c7fc3fc0000d 0xec387c7fc3fc0000

def z12 : W := mkw 0xc8000004443bbc00 0x3c8000004443bbc0 0x30200000003ffc00 0x030200000003ffc0

def z13 : W := mkw 0x004f760b30000000 0x0004f760b3000000 0x8647fe0ffc00000f 0x38647fe0ffc00000

def z14 : W := mkw 0x303089e000044360 0x0303089e00004436 0x099801f0000003f0 0xc099801f0000003f

def z15 : W := mkw 0x4096e98ec3332000 0x04096e98ec333200 0x6567f98fc3ffe00e 0xb6567f98fc3ffe00

def z16 : W := mkw 0x0000c10c02660280 0x40000c10c0266028 0x6137c18c03fe038c 0xa6137c18c03fe038

def z17 : W := mkw 0x810104502c881452 0x0810104502c88145 0x9a8806703c001c71 0x49a8806703c001c7

def z18 : W := mkw 0x02001ab199800000 0x002001ab19980000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z19 : W := mkw 0x3a3fbff1999ddb60 0x03a3fbff1999ddb6 0xffffffffffffffff 0xffffffffffffffff

def z20 : W := mkw 0x1016a984c1756380 0x81016a984c175638 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z21 : W := mkw 0x020012311c808c34 0x1020012311c808c3 0x9a8806703c001c71 0x49a8806703c001c7

def z22 : W := mkw 0x0769167138800000 0x0076916713880000 0x828006703c000001 0x4828006703c00000

def z23 : W := mkw 0x1016a98000154300 0x01016a9800015430 0x2537f980003fe38e 0x82537f980003fe38

def z24 : W := mkw 0x07cf761bbb800000 0x007cf761bbb80000 0xc647fe0fffc0000f 0x3c647fe0fffc0000

def z25 : W := mkw 0x38bfbfe0835ddbe1 0xc38bfbfe0835ddbe 0x7fbffff003ffffff 0xc7fbffff003fffff

def z26 : W := mkw 0x010081500ac402d2 0x4010081500ac402d 0x499801f003c003f0 0xc499801f003c003f

def z27 : W := mkw 0x484e32035011a800 0x3484e32035011a80 0x04403803c001e002 0x104403803c001e00

def z28 : W := mkw 0x00000884c1606180 0x800000884c160618 0x6554398fc3e1e38a 0xb6554398fc3e1e38

def z29 : W := mkw 0x2829166000089860 0x0282916600008986 0x1a88067000001c71 0x41a88067000001c7

def z30 : W := mkw 0x8101044020081042 0x0810104402008104 0x0000000000000000 0x0000000000000000

def z31 : W := mkw 0x3ffffffbbb9ddb60 0x03ffffffbbb9ddb6 0xffffffffffffffff 0xffffffffffffffff

def z32 : W := mkw 0x4006600e40332000 0x04006600e4033200 0x2467f80fc03fe00e 0x32467f80fc03fe00

def z33 : W := mkw 0x87ffffffbfee16d2 0x487ffffffbfee16d 0xfffffffffffe1fff 0xffffffffffffe1ff

def z34 : W := mkw 0x1216bbb5ddf5efb4 0x91216bbb5ddf5efb 0xffffffffffffffff 0xffffffffffffffff

def z35 : W := mkw 0xb93fe548221f1242 0x4b93fe548221f124 0x0023c000001e0004 0x00023c000001e000

def z36 : W := mkw 0xd197e54a221f1243 0x4d197e54a221f124 0x0023c000001e0004 0x00023c000001e000

def z37 : W := mkw 0x00001a85d560ed80 0x900001a85d560ed8 0xf7543f8fffe1ff8b 0xbf7543f8fffe1ff8

def z38 : W := mkw 0x3ffffffbbb9d1240 0x03ffffffbbb9d124 0xc7e7ffffffde000f 0xfc7e7ffffffde000

def z39 : W := mkw 0x05ffedcaa3000000 0x005ffedcaa300000 0x4547f98fc3c0000e 0xb4547f98fc3c0000

def z40 : W := mkw 0x2a291ef5dde8fdf4 0x92a291ef5dde8fdf 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z41 : W := mkw 0x07d6e99bbb800000 0x007d6e99bbb80000 0xc547f98fffc0000e 0xbc547f98fffc0000

def z42 : W := mkw 0x0000810002440280 0x4000081000244028 0x4110018003c00380 0x84110018003c0038

def z43 : W := mkw 0x5096fbaec377eba1 0xc5096fbaec377eba 0x7fffffffc3ffffff 0xf7fffffffc3fffff

def z44 : W := mkw 0x000000140ce00490 0x0000000140ce0049 0xfb9c07fc3fe01ff9 0xefb9c07fc3fe01ff

def z45 : W := mkw 0x07ffedfaab800000 0x007ffedfaab80000 0x4183c1f003c00004 0xc4183c1f003c0000

def z46 : W := mkw 0xd197eddeefff77d3 0xcd197eddeefff77d 0xffffffffffffffff 0xffffffffffffffff

def z47 : W := mkw 0x07fffffbbf808c34 0x107fffffbbf808c3 0xdfcfffffffc01c7f 0xfdfcfffffffc01c7

def z48 : W := mkw 0x003089e000000000 0x0003089e00000000 0x018001f000000000 0xc018001f00000000

def z49 : W := mkw 0x02001ab19980c920 0x002001ab19980c92 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z50 : W := mkw 0x3efe3aa39111c920 0x03efe3aa39111c92 0x04403803c001e002 0x104403803c001e00

def z51 : W := mkw 0x06fe3aa391000000 0x006fe3aa39100000 0x04403803c0000002 0x104403803c000000

def z52 : W := mkw 0x70b6e9eec37763e1 0xc70b6e9eec37763e 0x6dfff9ffc3ffe3fe 0xf6dfff9ffc3ffe3f

def z53 : W := mkw 0x0668122110000000 0x0066812211000000 0x0000000000000000 0x0000000000000000

def z54 : W := mkw 0xcf6f767f7cbbbc00 0x3cf6f767f7cbbbc0 0xb6e7fe7ffc3ffc0f 0x7b6e7fe7ffc3ffc0

def z55 : W := mkw 0x4086600ec3732081 0xc4086600ec373208 0x6467f80fc3ffe00e 0x36467f80fc3ffe00

def z56 : W := mkw 0x50962882c1116101 0x850962882c111610 0x04403803c001e002 0x104403803c001e00

def z57 : W := mkw 0x78bfbfe2c11dfb61 0x878bfbfe2c11dfb6 0x3ffffff3c03fffff 0xd3ffffff3c03ffff

def z58 : W := mkw 0x00001aa44460edb4 0x900001aa44460edb 0x3f9c3ff00021fffb 0xc3f9c3ff00021fff

def z59 : W := mkw 0xc8491605743bbc00 0x3c8491605743bbc0 0xb22006003c3ffc01 0x0b22006003c3ffc0

def z60 : W := mkw 0x07fffffbbb80c920 0x007fffffbbb80c92 0xffdfffffffe1ffff 0xfffdfffffffe1fff

def z61 : W := mkw 0x030089f08bc443f6 0xc030089f08bc443f 0x499801f003c003f0 0xc499801f003c003f

def z62 : W := mkw 0x02001ab5dde02494 0x902001ab5dde0249 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z63 : W := mkw 0x5000000440776381 0xc500000044077638 0x20300000003fe380 0x020300000003fe38

def z64 : W := mkw 0x80000004046e16d2 0x480000004046e16d 0x38380000003e1ff0 0x038380000003e1ff

def z65 : W := mkw 0x57b6e9fecbf76381 0xc57b6e9fecbf7638 0x65f7f9ffc3ffe38e 0xf65f7f9ffc3ffe38

def z66 : W := mkw 0x78be3aa2c111e921 0x878be3aa2c111e92 0x04403803c001e002 0x104403803c001e00

def z67 : W := mkw 0xf97fffff7efffff2 0x7f97fffff7efffff 0xffffffffffffffff 0xffffffffffffffff

def z68 : W := mkw 0x57fffffffbf76381 0xc57fffffffbf7638 0xe7f7ffffffffe38f 0xfe7f7ffffffffe38

def z69 : W := mkw 0x00019fe0000cdb60 0x000019fe0000cdb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z70 : W := mkw 0x02000015dde0edb4 0x902000015dde0edb 0xf858000fffe1fff0 0x3f858000fffe1fff

def z71 : W := mkw 0x0029166000000000 0x0002916600000000 0x0280067000000001 0x4028006700000000

def z72 : W := mkw 0xd0d6e98ff7776781 0xfd0d6e98ff777678 0xe577f98fffffe38e 0xbe577f98fffffe38

def z73 : W := mkw 0x0000088081404180 0x8000008808140418 0x4110018003c00380 0x84110018003c0038

def z74 : W := mkw 0x8100401c2ee20492 0x48100401c2ee2049 0xc000000c3fc00000 0x2c000000c3fc0000

def z75 : W := mkw 0x2828122000008820 0x0282812200000882 0x0000000000000000 0x0000000000000000

def z76 : W := mkw 0x8101c54c266e16d2 0x48101c54c266e16d 0x383bc000003e1ff4 0x0383bc000003e1ff

def z77 : W := mkw 0x78bfffea021fdb61 0x478bfffea021fdb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z78 : W := mkw 0xf9bffffeeffffff3 0xcf9bffffeeffffff 0xffffffffffffffff 0xffffffffffffffff

def z79 : W := mkw 0x00018540000c1240 0x000018540000c124 0x3bbfc7f0003e1ffd 0xc3bbfc7f0003e1ff

def z80 : W := mkw 0x4080400ec3622081 0xc4080400ec362208 0x4040000fc3c00000 0x34040000fc3c0000

def z81 : W := mkw 0x8101c548220e1242 0x48101c548220e124 0x0023c000001e0004 0x00023c000001e000

def z82 : W := mkw 0x0000000404600490 0x0000000040460049 0x3818000000201ff0 0x03818000000201ff

def z83 : W := mkw 0x000000044420ac00 0x1000000044420ac0 0x300000000021fc00 0x0300000000021fc0

def z84 : W := mkw 0x8001560d742abc00 0x18001560d742abc0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z85 : W := mkw 0x8301dffdffeefff6 0xd8301dffdffeefff 0xffffffffffffffff 0xffffffffffffffff

def z86 : W := mkw 0x024f7ebbb9800000 0x0024f7ebbb980000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z87 : W := mkw 0xca4f7ebffdfbfdb4 0xbca4f7ebffdfbfdb 0xffffffffffffffff 0xffffffffffffffff

def z88 : W := mkw 0x07b089f08bc402d2 0x407b089f08bc402d 0x499801f003c003f0 0xc499801f003c003f

def z89 : W := mkw 0xc84f640a201b1000 0x2c84f640a201b100 0x0023c000001e0004 0x00023c000001e000

def z90 : W := mkw 0x3ffffffffffdfff4 0x93ffffffffffdfff 0xffffffffffffffff 0xffffffffffffffff

def z91 : W := mkw 0x8101c5582a8e1242 0x48101c5582a8e124 0xc3a7c7fc3fde000d 0xec3a7c7fc3fde000

def z92 : W := mkw 0x02000015dde02494 0x902000015dde0249 0xc040000fffc00000 0x3c040000fffc0000

def z93 : W := mkw 0x07b089f08bc041b4 0x807b089f08bc041b 0x499801f003c003f0 0xc499801f003c003f

def z94 : W := mkw 0x37b089f08b844360 0x037b089f08b84436 0x499801f003c003f0 0xc499801f003c003f

def z95 : W := mkw 0x02001ab59de00490 0x002001ab59de0049 0xffdc3fffffe01ffb 0xfffdc3fffffe01ff

def z96 : W := mkw 0x0296fbbb9b800000 0x00296fbbb9b80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z97 : W := mkw 0x5296fbbfdff7efb5 0xd5296fbbfdff7efb 0xffffffffffffffff 0xffffffffffffffff

def z98 : W := mkw 0x500000044477efb5 0xd500000044477efb 0x38380000003ffff0 0x038380000003ffff

def z99 : W := mkw 0x000012055420ac00 0x1000012055420ac0 0xb6443e0ffc21fc0b 0x3b6443e0ffc21fc0

def z100 : W := mkw 0x119089d08bc443d3 0xc119089d08bc443d 0x499801f003c003f0 0xc499801f003c003f

def z101 : W := mkw 0x383fbfe4c17dfbe0 0x8383fbfe4c17dfbe 0x7fffffffc3ffffff 0xf7fffffffc3fffff

def z102 : W := mkw 0xc240401ffde22494 0xbc240401ffde2249 0xc040000fffc00000 0x3c040000fffc0000

def z103 : W := mkw 0x3fbfbff08b9ddb60 0x03fbfbff08b9ddb6 0x7fbffff003ffffff 0xc7fbffff003fffff

def z104 : W := mkw 0x0000000440202000 0x0000000044020200 0x2444380fc021e00a 0x32444380fc021e00

def z105 : W := mkw 0x0000000444602494 0x9000000044460249 0x0000000000000000 0x0000000000000000

def z106 : W := mkw 0x0096e98a83000000 0x00096e98a8300000 0x4547f98fc3c0000e 0xb4547f98fc3c0000

def z107 : W := mkw 0x8000c10c066e16d2 0x48000c10c066e16d 0x793fc18c03fe1ffc 0xa793fc18c03fe1ff

def z108 : W := mkw 0x484e720f5033a800 0x3484e720f5033a80 0x2467f80fc03fe00e 0x32467f80fc03fe00

def z109 : W := mkw 0x57fffffbbb970201 0x457fffffbbb97020 0xc7e7ffffffde000f 0xfc7e7ffffffde000

def z110 : W := mkw 0xb93fffe8221fdb62 0x4b93fffe8221fdb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z111 : W := mkw 0xbfffffffbfffdff2 0x4bfffffffbfffdff 0xffffffffffffffff 0xffffffffffffffff

def z112 : W := mkw 0xc849560f742abc00 0x3c849560f742abc0 0x9240060ffc001c01 0x39240060ffc001c0

def z113 : W := mkw 0x00dfff8bb3000000 0x000dfff8bb300000 0xc747ff8fffc0000f 0xbc747ff8fffc0000

def z114 : W := mkw 0xd8dfff8ff77fff81 0xfd8dfff8ff77fff8 0xf777ff8fffffff8f 0xbf777ff8fffffff8

def z115 : W := mkw 0x06c0000391000000 0x006c000039100000 0x00400003c0000000 0x100400003c000000

def z116 : W := mkw 0x38001aa0001ddb60 0x038001aa0001ddb6 0x3fbc3ff0003ffffb 0xc3fbc3ff0003ffff

def z117 : W := mkw 0x00001aa00000c920 0x000001aa00000c92 0x3f9c3ff00021fffb 0xc3f9c3ff00021fff

def z118 : W := mkw 0x07c05abbbb800000 0x007c05abbbb80000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z119 : W := mkw 0xc840400f743bbc00 0x3c840400f743bbc0 0xb060000ffc3ffc00 0x3b060000ffc3ffc0

def z120 : W := mkw 0x00000884c560edb4 0x900000884c560edb 0x7d5c398fc3e1fffa 0xb7d5c398fc3e1fff

def z121 : W := mkw 0x010185500acc12d2 0x4010185500acc12d 0x7bbfc7f003fe1ffd 0xc7bbfc7f003fe1ff

def z122 : W := mkw 0x000000140ce00490 0x0000000140ce0049 0xc000000c3fc00000 0x2c000000c3fc0000

def z123 : W := mkw 0x1016bba00015cb20 0x01016bba00015cb2 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z124 : W := mkw 0x0101c5582a8c1240 0x00101c5582a8c124 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z125 : W := mkw 0x78000004407ffbe1 0xc78000004407ffbe 0x38380000003ffff0 0x038380000003ffff

def z126 : W := mkw 0x8769d77d3eee16d2 0x48769d77d3eee16d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z127 : W := mkw 0x3ffffffbbb91c920 0x03ffffffbbb91c92 0xc7c7ffffffc1e00f 0xfc7c7ffffffc1e00

def z128 : W := mkw 0xb131cdfc2eee57f2 0x4b131cdfc2eee57f 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z129 : W := mkw 0x3036a9e000154360 0x03036a9e00015436 0x2dbff9f0003fe3fe 0xc2dbff9f0003fe3f

def z130 : W := mkw 0x78bfffeec37ffbe1 0xc78bfffeec37ffbe 0x7fffffffc3ffffff 0xf7fffffffc3fffff

def z131 : W := mkw 0x06fefbab93000000 0x006fefbab9300000 0x4547f98fc3c0000e 0xb4547f98fc3c0000

def z132 : W := mkw 0x0200001199800000 0x0020000119980000 0xc040000fffc00000 0x3c040000fffc0000

def z133 : W := mkw 0xcfffffffffbbbc00 0x3cfffffffffbbbc0 0xf7e7fffffffffc0f 0xff7e7fffffffffc0

def z134 : W := mkw 0x8001440c242a1400 0x08001440c242a140 0xb227c60c3c3e1c0d 0x2b227c60c3c3e1c0

def z135 : W := mkw 0x55ffe54a22170201 0x455ffe54a2217020 0x0023c000001e0004 0x00023c000001e000

def z136 : W := mkw 0x8849160134089c00 0x38849160134089c0 0x920006003c001c01 0x0920006003c001c0

def z137 : W := mkw 0xb93fe55c2eff16d2 0x4b93fe55c2eff16d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z138 : W := mkw 0x83011ef5fde8fdf6 0x983011ef5fde8fdf 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z139 : W := mkw 0x323089f089c443f4 0x8323089f089c443f 0x499801f003c003f0 0xc499801f003c003f

def z140 : W := mkw 0x3a3fbff5ddfdfff4 0x93a3fbff5ddfdfff 0xffffffffffffffff 0xffffffffffffffff

def z141 : W := mkw 0x813ffffc2eee16d2 0x4813ffffc2eee16d 0xffbffffc3ffe1fff 0xeffbffffc3ffe1ff

def z142 : W := mkw 0x1096e98a83154300 0x01096e98a8315430 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z143 : W := mkw 0x37fffffbbb844360 0x037fffffbbb84436 0xcfdfffffffc003ff 0xfcfdfffffffc003f

def z144 : W := mkw 0x1090898083444381 0xc109089808344438 0x4110018003c00380 0x84110018003c0038

def z145 : W := mkw 0x393fbff00adddbf2 0x4393fbff00adddbf 0x7fbffff003ffffff 0xc7fbffff003fffff

def z146 : W := mkw 0x383fa540001ddb60 0x0383fa540001ddb6 0x383bc000003ffff4 0x0383bc000003ffff

def z147 : W := mkw 0x05ffe54a22000000 0x005ffe54a2200000 0x0003c00000000004 0x00003c0000000000

def z148 : W := mkw 0x830116713c889c76 0x1830116713c889c7 0x9a8806703c001c71 0x49a8806703c001c7

def z149 : W := mkw 0xb93ffffc2effdff2 0x4b93ffffc2effdff 0xffbffffc3fffffff 0xeffbffffc3ffffff

def z150 : W := mkw 0x07f0c9fbbb800000 0x007f0c9fbbb80000 0xc1c001ffffc00000 0xfc1c001ffffc0000

def z151 : W := mkw 0x080f360000199800 0x0080f36000019980 0x3627fe00003ffc0f 0x03627fe00003ffc0

def z152 : W := mkw 0x9191cddcafee57d3 0xc9191cddcafee57d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z153 : W := mkw 0x8100c11c2ee60692 0x48100c11c2ee6069 0xe137c18c3ffe038c 0xae137c18c3ffe038

def z154 : W := mkw 0x07c1c55bbb800000 0x007c1c55bbb80000 0xc3c7c7ffffc0000d 0xfc3c7c7ffffc0000

def z155 : W := mkw 0x383e3aa00011c920 0x0383e3aa00011c92 0x040038000001e002 0x0040038000001e00

def z156 : W := mkw 0x07ff3ef3b9800000 0x007ff3ef3b980000 0x86c03e73fc000003 0x586c03e73fc00000

def z157 : W := mkw 0x02001aa191000000 0x002001aa19100000 0x04403803c0000002 0x104403803c000000

def z158 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z159 : W := mkw 0x8000000404620492 0x4800000040462049 0x0000000000000000 0x0000000000000000

def z160 : W := mkw 0x30b089e0834443e1 0xc30b089e0834443e 0x499801f003c003f0 0xc499801f003c003f

def z161 : W := mkw 0xa92916702c889c72 0x0a92916702c889c7 0x9a8806703c001c71 0x49a8806703c001c7

def z162 : W := mkw 0x020012351ce08cb4 0x1020012351ce08cb 0xfb9c07fc3fe01ff9 0xefb9c07fc3fe01ff

def z163 : W := mkw 0x0000000440606180 0x8000000044060618 0x201000000021e380 0x0201000000021e38

def z164 : W := mkw 0x80000000000e1242 0x480000000000e124 0x00200000001e0000 0x000200000001e000

def z165 : W := mkw 0x07ffe55bbb800000 0x007ffe55bbb80000 0xc043c00fffc00004 0x3c043c00fffc0000

def z166 : W := mkw 0x000185540cec16d0 0x0000185540cec16d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z167 : W := mkw 0x8101c5582ace12d2 0x48101c5582ace12d 0x49bbc1f003de03f4 0xc49bbc1f003de03f

def z168 : W := mkw 0x084f760b30199800 0x0084f760b3019980 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z169 : W := mkw 0x080e320000118800 0x0080e32000011880 0x040038000001e002 0x0040038000001e00

def z170 : W := mkw 0x303008a000004120 0x0303008a00000412 0x0000000000000000 0x0000000000000000

def z171 : W := mkw 0x38399fe0000cdb60 0x038399fe0000cdb6 0x1b9807f000001ff1 0xc1b9807f000001ff

def z172 : W := mkw 0x07691ef1b9800000 0x007691ef1b980000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z173 : W := mkw 0x5096e10a02170201 0x45096e10a0217020 0x0023c000001e0004 0x00023c000001e000

def z174 : W := mkw 0x02001ab5d9e06180 0x802001ab5d9e0618 0xe7d43fffffe1e38b 0xfe7d43fffffe1e38

def z175 : W := mkw 0x484f36035019b800 0x3484f36035019b80 0x3667fe03c03ffc0f 0x13667fe03c03ffc0

def z176 : W := mkw 0x02001ab089c0c9b4 0x802001ab089c0c9b 0x7f9c3ff003e1fffb 0xc7f9c3ff003e1fff

def z177 : W := mkw 0x1017adc0001d5340 0x01017adc0001d534 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z178 : W := mkw 0xc180401eefe22493 0xcc180401eefe2249 0xc040000fffc00000 0x3c040000fffc0000

def z179 : W := mkw 0x8301dffdbfee16d2 0x48301dffdbfee16d 0xfffffffffffe1fff 0xffffffffffffe1ff

def z180 : W := mkw 0xc8000004447bfdb4 0xbc8000004447bfdb 0x38380000003ffff0 0x038380000003ffff

def z181 : W := mkw 0x4a4e3aa3d111e924 0xb4a4e3aa3d111e92 0x04403803c001e002 0x104403803c001e00

def z182 : W := mkw 0x0800000000199800 0x0080000000019980 0x30200000003ffc00 0x030200000003ffc0

def z183 : W := mkw 0x4efe3aa3d111a800 0x34efe3aa3d111a80 0x04403803c001e002 0x104403803c001e00

def z184 : W := mkw 0x003fbfe000000000 0x0003fbfe00000000 0x0787fff00000000f 0xc0787fff00000000

def z185 : W := mkw 0x8301d77d3eee9ef6 0x58301d77d3eee9ef 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z186 : W := mkw 0xcdffe54a221b1000 0x2cdffe54a221b100 0x0023c000001e0004 0x00023c000001e000

def z187 : W := mkw 0x07fffffbbb8c1240 0x007fffffbbb8c124 0xfffffffffffe1fff 0xffffffffffffe1ff

def z188 : W := mkw 0x0848120110008800 0x3084812011000880 0x0000000000000000 0x0000000000000000

def z189 : W := mkw 0xc94ff75f7effbed2 0x7c94ff75f7effbed 0xffffffffffffffff 0xffffffffffffffff

def z190 : W := mkw 0xf87fffef743fff60 0x3f87fffef743fff6 0xbffffffffc3fffff 0xfbffffffffc3ffff

def z191 : W := mkw 0x383fa540001d1240 0x0383fa540001d124 0x0023c000001e0004 0x00023c000001e000

def z192 : W := mkw 0xc040400f74222400 0x3c040400f7422240 0x8040000ffc000000 0x38040000ffc00000

def z193 : W := mkw 0x129089b08bc443b5 0xc129089b08bc443b 0x499801f003c003f0 0xc499801f003c003f

def z194 : W := mkw 0x0301dff9bb800000 0x00301dff9bb80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z195 : W := mkw 0x884f760b34089c00 0x3884f760b34089c0 0x9647fe0ffc001c0f 0x39647fe0ffc001c0

def z196 : W := mkw 0x00000894cde06590 0x800000894cde0659 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z197 : W := mkw 0x383fbfe4447dfff4 0x9383fbfe4447dfff 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z198 : W := mkw 0x000000100c800410 0x0000000100c80041 0x9a8806703c001c71 0x49a8806703c001c7

def z199 : W := mkw 0x8100401c2eee16d2 0x48100401c2eee16d 0xf838000c3ffe1ff0 0x2f838000c3ffe1ff

def z200 : W := mkw 0x383f3ea00019d920 0x0383f3ea00019d92 0x3627fe00003ffc0f 0x03627fe00003ffc0

def z201 : W := mkw 0x5096e10e42776381 0xc5096e10e4277638 0x2033c000003fe384 0x02033c000003fe38

def z202 : W := mkw 0x0101c55c2ee00490 0x00101c55c2ee0049 0xfb9fc7fc3fe01ffd 0xefb9fc7fc3fe01ff

def z203 : W := mkw 0x0101c5582ac402d2 0x40101c5582ac402d 0xcb9fc7fc3fc003fd 0xecb9fc7fc3fc003f

def z204 : W := mkw 0xf87f7eaf743bfd20 0x3f87f7eaf743bfd2 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z205 : W := mkw 0xf87ff74f743fbe40 0x3f87ff74f743fbe4 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z206 : W := mkw 0x0200122110008824 0x1020012211000882 0x0000000000000000 0x0000000000000000

def z207 : W := mkw 0x02001235dde0acb4 0x902001235dde0acb 0xdac8067fffc01c71 0x7dac8067fffc01c7

def z208 : W := mkw 0x3030814000040240 0x0303081400004024 0x0000000000000000 0x0000000000000000

def z209 : W := mkw 0x020008b4cde0edb4 0x9020008b4cde0edb 0x799801f003e1fff0 0xc799801f003e1fff

def z210 : W := mkw 0x0096288281000000 0x0009628828100000 0x04403803c0000002 0x104403803c000000

def z211 : W := mkw 0x404f760f70332000 0x0404f760f7033200 0xa667fe0ffc3fe00f 0x3a667fe0ffc3fe00

def z212 : W := mkw 0xdfffffffffffff81 0xfdfffffffffffff8 0xf7f7ffffffffff8f 0xff7f7ffffffffff8

def z213 : W := mkw 0xc80f3604443bbc00 0x3c80f3604443bbc0 0x3627fe00003ffc0f 0x03627fe00003ffc0

def z214 : W := mkw 0x4000000440332000 0x0400000044033200 0x20200000003fe000 0x020200000003fe00

def z215 : W := mkw 0x023fbff199800000 0x0023fbff19980000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z216 : W := mkw 0x78bfedcec37f73c1 0xc78bfedcec37f73c 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z217 : W := mkw 0xd0000004447f77d3 0xcd0000004447f77d 0x38380000003ffff0 0x038380000003ffff

def z218 : W := mkw 0xd8000004447fff81 0xfd8000004447fff8 0x30300000003fff80 0x030300000003fff8

def z219 : W := mkw 0x4006e10e42772280 0x44006e10e4277228 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z220 : W := mkw 0x87ffffffbfaa1400 0x087ffffffbfaa140 0xf7e7fffffffe1c0f 0xff7e7fffffffe1c0

def z221 : W := mkw 0xd9dfffdfffffffd3 0xfd9dfffdfffffffd 0xffffffffffffffff 0xffffffffffffffff

def z222 : W := mkw 0x020008b4c9e061b4 0x8020008b4c9e061b 0x6ddc39ffc3e1e3fa 0xf6ddc39ffc3e1e3f

def z223 : W := mkw 0xc84f760f747bfdb4 0xbc84f760f747bfdb 0xbe7ffe0ffc3fffff 0x3be7ffe0ffc3ffff

def z224 : W := mkw 0x3a3e3aa1d111e924 0x93a3e3aa1d111e92 0x04403803c001e002 0x104403803c001e00

def z225 : W := mkw 0x4006720f5433ac00 0x14006720f5433ac0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z226 : W := mkw 0x02001aa1d100e924 0x902001aa1d100e92 0x04403803c001e002 0x104403803c001e00

def z227 : W := mkw 0x56fefbafd3776381 0xc56fefbafd377638 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z228 : W := mkw 0x1010898000044300 0x0101089800004430 0x0110018000000380 0x8011001800000038

def z229 : W := mkw 0x080f3ea00019d920 0x0080f3ea00019d92 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z230 : W := mkw 0x083fbfe000199800 0x0083fbfe00019980 0x37a7fff0003ffc0f 0xc37a7fff0003ffc0

def z231 : W := mkw 0xb93fbff02c9ddf72 0x0b93fbff02c9ddf7 0xbfbffff03c3fffff 0xcbfbffff03c3ffff

def z232 : W := mkw 0xc84f7eaf743bfd20 0x3c84f7eaf743bfd2 0xbffffffffc3fffff 0xfbffffffffc3ffff

def z233 : W := mkw 0x8301c55dffee36d6 0xd8301c55dffee36d 0xfbffc7fffffe1ffd 0xffbffc7fffffe1ff

def z234 : W := mkw 0x8849040020081000 0x2884904002008100 0x0000000000000000 0x0000000000000000

def z235 : W := mkw 0x0040400b30000000 0x00040400b3000000 0x8040000ffc000000 0x38040000ffc00000

def z236 : W := mkw 0x1016288000114100 0x0101628800011410 0x040038000001e002 0x0040038000001e00

def z237 : W := mkw 0x014ff75b3a800000 0x0014ff75b3a80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z238 : W := mkw 0xca4f761ffdfbbc94 0xbca4f761ffdfbbc9 0xf667fe0ffffffc0f 0x3f667fe0ffffffc0

def z239 : W := mkw 0x4006688ec1736180 0x84006688ec173618 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z240 : W := mkw 0x07f99ff1bb800000 0x007f99ff1bb80000 0xc38007f03fc00001 0xcc38007f03fc0000

def z241 : W := mkw 0x383fb740001d9a40 0x0383fb740001d9a4 0x3627fe00003ffc0f 0x03627fe00003ffc0

def z242 : W := mkw 0xc84ff74f743fbe40 0x3c84ff74f743fbe4 0xbffffffffc3fffff 0xfbffffffffc3ffff

def z243 : W := mkw 0x8101c548220e1242 0x48101c548220e124 0x3bbfc7f0003e1ffd 0xc3bbfc7f0003e1ff

def z244 : W := mkw 0x020008b089c041b4 0x8020008b089c041b 0x499801f003c003f0 0xc499801f003c003f

def z245 : W := mkw 0x077fbff138800000 0x0077fbff13880000 0x8787fff03c00000f 0xc8787fff03c00000

def z246 : W := mkw 0x5296fbbfdbf76381 0xc5296fbbfdbf7638 0xe7f7ffffffffe38f 0xfe7f7ffffffffe38

def z247 : W := mkw 0x0101c54822000000 0x00101c5482200000 0x0003c00000000004 0x00003c0000000000

def z248 : W := mkw 0x00018540000c1240 0x000018540000c124 0x0023c000001e0004 0x00023c000001e000

def z249 : W := mkw 0xd397fffffffffff7 0xdd397fffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z250 : W := mkw 0x07fe7abbbb800000 0x007fe7abbbb80000 0xc440380fffc00002 0x3c440380fffc0000

def z251 : W := mkw 0x8a491eb5fde8fdb4 0xb8a491eb5fde8fdb 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z252 : W := mkw 0x000012155ce0ac90 0x1000012155ce0ac9 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z253 : W := mkw 0x020008b48de045b4 0x8020008b48de045b 0xfb9c07fc3fe01ff9 0xefb9c07fc3fe01ff

def z254 : W := mkw 0x8100400822020002 0x4810040082202000 0x0000000000000000 0x0000000000000000

def z255 : W := mkw 0x38291660001ddb60 0x038291660001ddb6 0x3ab80670003ffff1 0x43ab80670003ffff

def z256 : W := mkw 0x8a4916313c889c34 0x38a4916313c889c3 0x9a8806703c001c71 0x49a8806703c001c7

def z257 : W := mkw 0x07b089f08b800000 0x007b089f08b80000 0x418001f003c00000 0xc418001f003c0000

def z258 : W := mkw 0xf83fbfe4443fff60 0x3f83fbfe4443fff6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z259 : W := mkw 0x17fffffbbb954300 0x017fffffbbb95430 0xe7f7ffffffffe38f 0xfe7f7ffffffffe38

def z260 : W := mkw 0xc046600f74332400 0x3c046600f7433240 0xa467f80ffc3fe00e 0x3a467f80ffc3fe00

def z261 : W := mkw 0xc94fe54a221f1242 0x6c94fe54a221f124 0x0023c000001e0004 0x00023c000001e000

def z262 : W := mkw 0x50908984c3776381 0xc50908984c377638 0x6130018003ffe380 0x86130018003ffe38

def z263 : W := mkw 0x0000400c02620080 0x40000400c0262008 0x4000000c03c00000 0x24000000c03c0000

def z264 : W := mkw 0x02001ab5dde0edb4 0x902001ab5dde0edb 0xc440380fffc1e002 0x3c440380fffc1e00

def z265 : W := mkw 0x181fbf80001ddb00 0x0181fbf80001ddb0 0x3737ff80003fff8f 0x83737ff80003fff8

def z266 : W := mkw 0x0000000400660280 0x4000000040066028 0x20300000003e0380 0x020300000003e038

def z267 : W := mkw 0x010081500a800000 0x0010081500a80000 0x418001f003c00000 0xc418001f003c0000

def z268 : W := mkw 0x04fe200200000000 0x004fe20020000000 0x0000000000000000 0x0000000000000000

def z269 : W := mkw 0xc0c0400ff7622481 0xfc0c0400ff762248 0xc040000fffc00000 0x3c040000fffc0000

def z270 : W := mkw 0x3a3fbff11c9ddf74 0x13a3fbff11c9ddf7 0xbfbffff03c3fffff 0xcbfbffff03c3ffff

def z271 : W := mkw 0x38018540001ddb60 0x038018540001ddb6 0x3bbfc7f0003ffffd 0xc3bbfc7f0003ffff

def z272 : W := mkw 0x010000100ac00092 0x4010000100ac0009 0x4000000003c00000 0x04000000003c0000

def z273 : W := mkw 0x1090088081004101 0x8109008808100410 0x0000000000000000 0x0000000000000000

def z274 : W := mkw 0x0000001008c00090 0x00000001008c0009 0x499801f003c003f0 0xc499801f003c003f

def z275 : W := mkw 0x28291ee00008d960 0x028291ee00008d96 0x3f9c3ff00021fffb 0xc3f9c3ff00021fff

def z276 : W := mkw 0x2f69167138889860 0x02f6916713888986 0x9a8806703c001c71 0x49a8806703c001c7

def z277 : W := mkw 0x007fffeb30000000 0x0007fffeb3000000 0x87c7fffffc00000f 0xf87c7fffffc00000

def z278 : W := mkw 0x07ffffffbfe00490 0x007ffffffbfe0049 0xffdfffffffe01fff 0xfffdfffffffe01ff

def z279 : W := mkw 0x02001ab11c80cd34 0x102001ab11c80cd3 0xbf9c3ff03c21fffb 0xcbf9c3ff03c21fff

def z280 : W := mkw 0x2800000000089860 0x0280000000008986 0x1808000000001c70 0x01808000000001c7

def z281 : W := mkw 0x06b008a081000000 0x006b008a08100000 0x0000000000000000 0x0000000000000000

def z282 : W := mkw 0x06ff7eabb1000000 0x006ff7eabb100000 0x8647fe0ffc00000f 0x38647fe0ffc00000

def z283 : W := mkw 0x32309bf5dde4eff4 0x932309bf5dde4eff 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z284 : W := mkw 0x58de3a83d111e901 0xb58de3a83d111e90 0x04403803c001e002 0x104403803c001e00

def z285 : W := mkw 0xbb3ffffdfffffff6 0xdbb3ffffdfffffff 0xffffffffffffffff 0xffffffffffffffff

def z286 : W := mkw 0x000012015000a800 0x1000012015000a80 0x04403803c001e002 0x104403803c001e00

def z287 : W := mkw 0x3a001ab5ddfdfff4 0x93a001ab5ddfdfff 0xfffc3ffffffffffb 0xffffc3ffffffffff

def z288 : W := mkw 0xc94f761f7efbbc92 0x7c94f761f7efbbc9 0xf667fe0ffffffc0f 0x3f667fe0ffffffc0

def z289 : W := mkw 0x004f760f7420ac00 0x1004f760f7420ac0 0xb647fe0ffc21fc0f 0x3b647fe0ffc21fc0

def z290 : W := mkw 0x0006200000110000 0x0000620000011000 0x2427f800003fe00e 0x02427f800003fe00

def z291 : W := mkw 0x02001215dde0ac94 0x902001215dde0ac9 0xf6443e0fffe1fc0b 0x3f6443e0fffe1fc0

def z292 : W := mkw 0x4ffffffbfb91a800 0x34ffffffbfb91a80 0xc7c7ffffffc1e00f 0xfc7c7ffffffc1e00

def z293 : W := mkw 0xd84f760f747fff81 0xfd84f760f747fff8 0xb677fe0ffc3fff8f 0x3b677fe0ffc3fff8

def z294 : W := mkw 0x787e3aa35011e920 0x3787e3aa35011e92 0x04403803c001e002 0x104403803c001e00

def z295 : W := mkw 0x0100814002040242 0x4010081400204024 0x0000000000000000 0x0000000000000000

def z296 : W := mkw 0xc806600e443bbc00 0x3c806600e443bbc0 0x3467f80fc03ffc0e 0x33467f80fc03ffc0

def z297 : W := mkw 0x0000814000040240 0x0000081400004024 0x099801f0000003f0 0xc099801f0000003f

def z298 : W := mkw 0x0000001008800000 0x0000000100880000 0xc38407fc3fc00009 0xec38407fc3fc0000

def z299 : W := mkw 0x480f760e403bb800 0x0480f760e403bb80 0x3667fe0fc03ffc0f 0x33667fe0fc03ffc0

def z300 : W := mkw 0x0197eddaab800000 0x00197eddaab80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z301 : W := mkw 0x00000000004402d2 0x400000000004402d 0x08180000000003f0 0x008180000000003f

def z302 : W := mkw 0x80000004042a1400 0x080000004042a140 0x30200000003e1c00 0x030200000003e1c0

def z303 : W := mkw 0x0096e10a02000000 0x00096e10a0200000 0x0003c00000000004 0x00003c0000000000

def z304 : W := mkw 0x1090810002040201 0x4109081000204020 0x0000000000000000 0x0000000000000000

def z305 : W := mkw 0x00001aa4c160e9a0 0x800001aa4c160e9a 0x7fdc3fffc3e1fffb 0xf7fdc3fffc3e1fff

def z306 : W := mkw 0xc84f36037419bc00 0x3c84f36037419bc0 0x96403e03fc01fc03 0x196403e03fc01fc0

def z307 : W := mkw 0x004f640a20000000 0x0004f640a2000000 0x0003c00000000004 0x00003c0000000000

def z308 : W := mkw 0x0200001089c00094 0x80200001089c0009 0x4000000003c00000 0x04000000003c0000

def z309 : W := mkw 0x023fbff5dde0edb4 0x9023fbff5dde0edb 0xffdfffffffe1ffff 0xfffdfffffffe1fff

def z310 : W := mkw 0x57d6e99ffbf76381 0xc57d6e99ffbf7638 0xe577f98fffffe38e 0xbe577f98fffffe38

def z311 : W := mkw 0x876916713c881452 0x0876916713c88145 0x9a8806703c001c71 0x49a8806703c001c7

def z312 : W := mkw 0x0ffffffbbb999800 0x00ffffffbbb99980 0xf7e7fffffffffc0f 0xff7e7fffffffffc0

def z313 : W := mkw 0x8300401dffe22496 0xd8300401dffe2249 0xc040000fffc00000 0x3c040000fffc0000

def z314 : W := mkw 0x02001ab1dd80ed34 0x902001ab1dd80ed3 0x9ec83e73fc01fc73 0x59ec83e73fc01fc7

def z315 : W := mkw 0x0001c54c026e12c0 0x40001c54c026e12c 0x7bbfc7fc03fe1ffd 0xe7bbfc7fc03fe1ff

def z316 : W := mkw 0x07fffffbbbc402d2 0x407fffffbbbc402d 0xcfdfffffffc003ff 0xfcfdfffffffc003f

def z317 : W := mkw 0x383fadc0001d5340 0x0383fadc0001d534 0x2537f980003fe38e 0x82537f980003fe38

def z318 : W := mkw 0xc141c55f7eee36d2 0x7c141c55f7eee36d 0xfbffc7fffffe1ffd 0xffbffc7fffffe1ff

def z319 : W := mkw 0x4006200240112000 0x0400620024011200 0x04403803c001e002 0x104403803c001e00

def z320 : W := mkw 0xca4f7ebffdbbbc00 0x3ca4f7ebffdbbbc0 0xf7e7fffffffffc0f 0xff7e7fffffffffc0

def z321 : W := mkw 0x50000884c1776381 0xc50000884c177638 0x6574398fc3ffe38a 0xb6574398fc3ffe38

def z322 : W := mkw 0x87c1c55fbfee16d2 0x487c1c55fbfee16d 0xfbffc7fffffe1ffd 0xffbffc7fffffe1ff

def z323 : W := mkw 0x380000000011c920 0x0380000000011c92 0x000000000001e000 0x0000000000001e00

def z324 : W := mkw 0x283fbfe000089860 0x0283fbfe00008986 0x1f8ffff000001c7f 0xc1f8ffff000001c7

def z325 : W := mkw 0xd8df7e8ff53bfd01 0xbd8df7e8ff53bfd0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z326 : W := mkw 0x080fb740001d9a40 0x0080fb740001d9a4 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z327 : W := mkw 0x0000c98cc3666380 0xc0000c98cc366638 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z328 : W := mkw 0x8001441c2cea1490 0x08001441c2cea149 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z329 : W := mkw 0x0080400a83000000 0x00080400a8300000 0x4040000fc3c00000 0x34040000fc3c0000

def z330 : W := mkw 0x17b089f08bc44381 0xc17b089f08bc4438 0x419001f003c00380 0xc419001f003c0038

def z331 : W := mkw 0x0000400c00220000 0x00000400c0022000 0x2027c00c003e000c 0x22027c00c003e000

def z332 : W := mkw 0x0000000404200400 0x0000000040420040 0xb204060c3c201c09 0x2b204060c3c201c0

def z333 : W := mkw 0x804f760f342a1400 0x0804f760f342a140 0xb667fe0ffc3e1c0f 0x3b667fe0ffc3e1c0

def z334 : W := mkw 0x0740001138800000 0x0074000113880000 0x800000003c000000 0x0800000003c00000

def z335 : W := mkw 0x8001c50c266e1680 0x48001c50c266e168 0xf337c78c3ffe1f8d 0xaf337c78c3ffe1f8

def z336 : W := mkw 0xcffffffffffbfdb4 0xbcffffffffffbfdb 0xffffffffffffffff 0xffffffffffffffff

def z337 : W := mkw 0x85ffe55e2eee16d2 0x485ffe55e2eee16d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z338 : W := mkw 0x07fff77b3a800000 0x007fff77b3a80000 0x8283c6703c000005 0x48283c6703c00000

def z339 : W := mkw 0x884916057428bc00 0x3884916057428bc0 0xb6443e0ffc21fc0b 0x3b6443e0ffc21fc0

def z340 : W := mkw 0x0101c55c2ae60280 0x40101c55c2ae6028 0xe3b7c7fc3ffe038d 0xee3b7c7fc3ffe038

def z341 : W := mkw 0x004e320310000000 0x0004e32031000000 0x04403803c0000002 0x104403803c000000

def z342 : W := mkw 0x78bfe54a021f1241 0x478bfe54a021f124 0x0023c000001e0004 0x00023c000001e000

def z343 : W := mkw 0x0720007008800000 0x0072000700880000 0x0080007000000000 0x4008000700000000

def z344 : W := mkw 0x07e9567bbb800000 0x007e9567bbb80000 0xc2c0067fffc00001 0x7c2c0067fffc0000

def z345 : W := mkw 0x000f360000000000 0x0000f36000000000 0x0607fe000000000f 0x00607fe000000000

def z346 : W := mkw 0xc8cf760ff77bbc81 0xfc8cf760ff77bbc8 0xf667fe0ffffffc0f 0x3f667fe0ffffffc0

def z347 : W := mkw 0xc8000004447fbed2 0x7c8000004447fbed 0x38380000003ffff0 0x038380000003ffff

def z348 : W := mkw 0xcb4ffffffffffff6 0xfcb4ffffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z349 : W := mkw 0xc107e55e6eff36d2 0x4c107e55e6eff36d 0xffffffffffffffff 0xffffffffffffffff

def z350 : W := mkw 0x076f767b38800000 0x0076f767b3880000 0x86c7fe7ffc00000f 0x786c7fe7ffc00000

def z351 : W := mkw 0x07ffffffffe0edb4 0x907ffffffffe0edb 0xffdfffffffe1ffff 0xfffdfffffffe1fff

def z352 : W := mkw 0x50bfffeec3776381 0xc50bfffeec377638 0x67f7ffffc3ffe38f 0xf67f7ffffc3ffe38

def z353 : W := mkw 0xf8ffffeff77fffe1 0xff8ffffeff77fffe 0xffffffffffffffff 0xffffffffffffffff

def z354 : W := mkw 0x5096a982c3556381 0xc5096a982c355638 0x45503983c3c1e382 0x945503983c3c1e38

def z355 : W := mkw 0x5096e10e42372201 0x45096e10e4237220 0x2467f80fc03fe00e 0x32467f80fc03fe00

def z356 : W := mkw 0x83005abdffe2edb6 0xd83005abdffe2edb 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z357 : W := mkw 0x8ffffffbbf889c00 0x38ffffffbbf889c0 0xd7c7ffffffc01c0f 0xfd7c7ffffffc01c0

def z358 : W := mkw 0x5296e99fdff76795 0xd5296e99fdff7679 0xe577f98fffffe38e 0xbe577f98fffffe38

def z359 : W := mkw 0x783fffee403ffb60 0x0783fffee403ffb6 0x3fffffffc03fffff 0xf3fffffffc03ffff

def z360 : W := mkw 0xc8000000001b1000 0x2c8000000001b100 0x00200000001e0000 0x000200000001e000

def z361 : W := mkw 0x383fbfe0001ddb60 0x0383fbfe0001ddb6 0x0423f800001fe006 0x00423f800001fe00

def z362 : W := mkw 0xc04f760f74222400 0x3c04f760f7422240 0x8647fe0ffc00000f 0x38647fe0ffc00000

def z363 : W := mkw 0xcffffffbbb9b1000 0x2cffffffbbb9b100 0xc7e7ffffffde000f 0xfc7e7ffffffde000

def z364 : W := mkw 0x383fbfe00011c920 0x0383fbfe00011c92 0x0787fff00001e00f 0xc0787fff00001e00

def z365 : W := mkw 0x00bfffea83000000 0x000bfffea8300000 0x47c7ffffc3c0000f 0xf47c7ffffc3c0000

def z366 : W := mkw 0xc041440f742a3400 0x3c041440f742a340 0xb267c60ffc3e1c0d 0x3b267c60ffc3e1c0

def z367 : W := mkw 0x07ffffffffe02494 0x907ffffffffe0249 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z368 : W := mkw 0x4080488ec3626181 0xc4080488ec362618 0x6554398fc3e1e38a 0xb6554398fc3e1e38

def z369 : W := mkw 0x87ffffffbfe20492 0x487ffffffbfe2049 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z370 : W := mkw 0x8197eddeafee16d2 0x48197eddeafee16d 0xfffffffffffe1fff 0xffffffffffffe1ff

def z371 : W := mkw 0x06fe3aa3d100e924 0x906fe3aa3d100e92 0x04403803c001e002 0x104403803c001e00

def z372 : W := mkw 0x8301cdfcafee57f6 0xc8301cdfcafee57f 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z373 : W := mkw 0x10908984c3646381 0xc10908984c364638 0x6554398fc3e1e38a 0xb6554398fc3e1e38

def z374 : W := mkw 0x0000120110000000 0x0000012011000000 0x86443e0ffc00000b 0x386443e0ffc00000

def z375 : W := mkw 0x07fffffffbe06180 0x807fffffffbe0618 0xe7d7ffffffe1e38f 0xfe7d7ffffffe1e38

def z376 : W := mkw 0x12909bb5dfe4efb5 0xd12909bb5dfe4efb 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z377 : W := mkw 0x02001ab1d9c0e9b4 0x902001ab1d9c0e9b 0x4dd839f3c3c1e3f2 0xd4dd839f3c3c1e3f

def z378 : W := mkw 0xdadfffbfffffffb5 0xfdadfffbfffffffb 0xffffffffffffffff 0xffffffffffffffff

def z379 : W := mkw 0x0049160130000000 0x0004916013000000 0x820006003c000001 0x0820006003c00000

def z380 : W := mkw 0x8101c5582e8e1652 0x48101c5582e8e165 0x9aabc6703c1e1c75 0x49aabc6703c1e1c7

def z381 : W := mkw 0xc84f7e8ff57bfd80 0xbc84f7e8ff57bfd8 0xf777ff8fffffff8f 0xbf777ff8fffffff8

def z382 : W := mkw 0x3dffe54a221d1240 0x03dffe54a221d124 0x0023c000001e0004 0x00023c000001e000

def z383 : W := mkw 0xd85fff8f743fff00 0x3d85fff8f743fff0 0xb777ff8ffc3fff8f 0xbb777ff8ffc3fff8

def z384 : W := mkw 0x5096e98ac3176301 0xc5096e98ac317630 0x0463f803c01fe006 0x10463f803c01fe00

def z385 : W := mkw 0x383ebbe00015cb60 0x0383ebbe00015cb6 0x0d9839f00001e3f2 0xc0d9839f00001e3f

def z386 : W := mkw 0x0200123118800000 0x0020012311880000 0x828006703c000001 0x4828006703c00000

def z387 : W := mkw 0x80000004446efff6 0xd80000004446efff 0x38380000003ffff0 0x038380000003ffff

def z388 : W := mkw 0x07fffffbfb80e924 0x907fffffbfb80e92 0xc7c7ffffffc1e00f 0xfc7c7ffffffc1e00

def z389 : W := mkw 0xc181c55eefee36d3 0xcc181c55eefee36d 0xfbffc7fffffe1ffd 0xffbffc7fffffe1ff

def z390 : W := mkw 0x07c05abfffe0edb4 0x907c05abfffe0edb 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z391 : W := mkw 0x07b6e9fa8b800000 0x007b6e9fa8b80000 0x45c7f9ffc3c0000e 0xf45c7f9ffc3c0000

def z392 : W := mkw 0xc84f760b301b1000 0x2c84f760b301b100 0x8667fe0ffc1e000f 0x38667fe0ffc1e000

def z393 : W := mkw 0x8101c55c2ee20492 0x48101c55c2ee2049 0xc387c7fc3fc0000d 0xec387c7fc3fc0000

def z394 : W := mkw 0x383089e0001ddb60 0x0383089e0001ddb6 0x39b801f0003ffff0 0xc39b801f0003ffff

def z395 : W := mkw 0xc140401f7ee22492 0x7c140401f7ee2249 0xc040000fffc00000 0x3c040000fffc0000

def z396 : W := mkw 0x0000000400600080 0x0000000040060008 0x6114018c03e00388 0xa6114018c03e0038

def z397 : W := mkw 0x5296fbafd377eba5 0xd5296fbafd377eba 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z398 : W := mkw 0xc84e3207543bbc00 0x3c84e3207543bbc0 0x34603803c03ffc02 0x134603803c03ffc0

def z399 : W := mkw 0x810000102c800412 0x0810000102c80041 0x800000003c000000 0x0800000003c00000

def z400 : W := mkw 0x2ffffffbbb889860 0x02ffffffbbb88986 0xdfcfffffffc01c7f 0xfdfcfffffffc01c7

def z401 : W := mkw 0xb83fffec243fdf60 0x0b83fffec243fdf6 0xbfbffffc3c3fffff 0xebfbffffc3c3ffff

def z402 : W := mkw 0x52963aa3d111e925 0x952963aa3d111e92 0x04403803c001e002 0x104403803c001e00

def z403 : W := mkw 0x8f6916713c889c00 0x38f6916713c889c0 0x928006703c001c01 0x4928006703c001c0

def z404 : W := mkw 0x00001aa55420ed20 0x100001aa55420ed2 0xbfdc3ffffc21fffb 0xfbfdc3ffffc21fff

def z405 : W := mkw 0x020000111c800414 0x1020000111c80041 0x800000003c000000 0x0800000003c00000

def z406 : W := mkw 0x0001040000081000 0x0000104000008100 0x3227c600003e1c0d 0x03227c600003e1c0

def z407 : W := mkw 0x383ebba00015cb20 0x0383ebba00015cb2 0x2537f980003fe38e 0x82537f980003fe38

def z408 : W := mkw 0x003fbfe00000c920 0x0003fbfe00000c92 0x3f9ffff00021ffff 0xc3f9ffff00021fff

def z409 : W := mkw 0x02001aa5d560edb4 0x902001aa5d560edb 0x3c583803c021fff2 0x13c583803c021fff

def z410 : W := mkw 0x5096e98ac3116101 0x85096e98ac311610 0x4547f98fc3c1e00e 0xb4547f98fc3c1e00

def z411 : W := mkw 0x3a3e3ab5ddf1edb4 0x93a3e3ab5ddf1edb 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z412 : W := mkw 0x87fffffbbb8e1242 0x487fffffbbb8e124 0xc7e7ffffffde000f 0xfc7e7ffffffde000

def z413 : W := mkw 0xf87fe54a201f1240 0x2f87fe54a201f124 0x0023c000001e0004 0x00023c000001e000

def z414 : W := mkw 0x000008a000004120 0x0000008a00000412 0x099801f0000003f0 0xc099801f0000003f

def z415 : W := mkw 0x0769d7793a800000 0x00769d7793a80000 0xc387c7fc3fc0000d 0xec387c7fc3fc0000

def z416 : W := mkw 0x47fffffffbe22081 0xc47fffffffbe2208 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z417 : W := mkw 0x0006600a00000000 0x00006600a0000000 0x0447f80fc000000e 0x30447f80fc000000

def z418 : W := mkw 0x8101445c2eea14d2 0x48101445c2eea14d 0xda88067c3fc01c71 0x6da88067c3fc01c7

def z419 : W := mkw 0x1096a98083554381 0xc1096a9808355438 0x6537f98003ffe38e 0x86537f98003ffe38

def z420 : W := mkw 0x06fe3ab399800000 0x006fe3ab39980000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z421 : W := mkw 0x4096e98ec3622081 0xc4096e98ec362208 0x4547f98fc3c0000e 0xb4547f98fc3c0000

def z422 : W := mkw 0x024f7ebffde0edb4 0x9024f7ebffde0edb 0xffdfffffffe1ffff 0xfffdfffffffe1fff

def z423 : W := mkw 0x8101c55c2eaa1400 0x08101c55c2eaa140 0xf3a7c7fc3ffe1c0d 0xef3a7c7fc3ffe1c0

def z424 : W := mkw 0x894916513c889c52 0x3894916513c889c5 0x9a8806703c001c71 0x49a8806703c001c7

def z425 : W := mkw 0x38000004447dfff4 0x938000004447dfff 0x38380000003ffff0 0x038380000003ffff

def z426 : W := mkw 0x383fa540001d1240 0x0383fa540001d124 0x3bbfc7f0003e1ffd 0xc3bbfc7f0003e1ff

def z427 : W := mkw 0x00000004c1602080 0x800000004c160208 0x4040000fc3c00000 0x34040000fc3c0000

def z428 : W := mkw 0xf87fffea201fdb60 0x2f87fffea201fdb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z429 : W := mkw 0x80018544046e16d2 0x480018544046e16d 0x3bbfc7f0003e1ffd 0xc3bbfc7f0003e1ff

def z430 : W := mkw 0x87c0401fbfe20492 0x487c0401fbfe2049 0xc040000fffc00000 0x3c040000fffc0000

def z431 : W := mkw 0xca4f7eaff53bfd24 0xbca4f7eaff53bfd2 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z432 : W := mkw 0x020008b5dde065b4 0x9020008b5dde065b 0xc9d801ffffc003f0 0xfc9d801ffffc003f

def z433 : W := mkw 0x02001aa5d520ed24 0x902001aa5d520ed2 0xb6443e0ffc21fc0b 0x3b6443e0ffc21fc0

def z434 : W := mkw 0x5096e98a02174301 0x45096e98a0217430 0x2537f980003fe38e 0x82537f980003fe38

def z435 : W := mkw 0x1096e98a83444381 0xc1096e98a8344438 0x4557f98fc3c0038e 0xb4557f98fc3c0038

def z436 : W := mkw 0xc007640e643b3400 0x0c007640e643b340 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z437 : W := mkw 0x383fbfe0001d1240 0x0383fbfe0001d124 0x07a7fff0001e000f 0xc07a7fff0001e000

def z438 : W := mkw 0x5196e9decbf763d3 0xc5196e9decbf763d 0x6dfff9ffc3ffe3fe 0xf6dfff9ffc3ffe3f

def z439 : W := mkw 0x0000000000000000 0x0000000000000000 0x3b9c07f000201ff9 0xc3b9c07f000201ff

def z440 : W := mkw 0xc84f640f743b3400 0x3c84f640f743b340 0x8063c00ffc1e0004 0x38063c00ffc1e000

def z441 : W := mkw 0x30309be00004cb60 0x030309be00004cb6 0x3f9c3ff00021fffb 0xc3f9c3ff00021fff

def z442 : W := mkw 0xc84f760f747fbed2 0x7c84f760f747fbed 0xbe7ffe0ffc3fffff 0x3be7ffe0ffc3ffff

def z443 : W := mkw 0x5096e10ec3772281 0xc5096e10ec377228 0x4063c00fc3de0004 0x34063c00fc3de000

def z444 : W := mkw 0x0001854000000000 0x0000185400000000 0x0387c7f00000000d 0xc0387c7f00000000

def z445 : W := mkw 0x7ffffffffbfffbe1 0xc7ffffffffbfffbe 0xffffffffffffffff 0xffffffffffffffff

def z446 : W := mkw 0x85ffe54a220e1242 0x485ffe54a220e124 0x0023c000001e0004 0x00023c000001e000

def z447 : W := mkw 0x8949d75d3eee9ed2 0x78949d75d3eee9ed 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z448 : W := mkw 0x078000108b800000 0x0078000108b80000 0x4000000003c00000 0x04000000003c0000

def z449 : W := mkw 0x56fe3aa3d1116101 0x856fe3aa3d111610 0x04403803c001e002 0x104403803c001e00

def z450 : W := mkw 0x0100005008800052 0x0010000500880005 0x0888007000000070 0x4088800700000007

def z451 : W := mkw 0xc8001205543bbc00 0x3c8001205543bbc0 0xb6643e0ffc3ffc0b 0x3b6643e0ffc3ffc0

def z452 : W := mkw 0x020008a081004124 0x8020008a08100412 0x0000000000000000 0x0000000000000000

def z453 : W := mkw 0x0001440820000000 0x0000144082000000 0x8207c60c3c00000d 0x28207c60c3c00000

def z454 : W := mkw 0x4080c10ec3662281 0xc4080c10ec366228 0x6177c18fc3fe038c 0xb6177c18fc3fe038

def z455 : W := mkw 0x787fbfe3501dfb60 0x3787fbfe3501dfb6 0x3ffffff3c03fffff 0xd3ffffff3c03ffff

def z456 : W := mkw 0x87ffffffffeefff6 0xd87ffffffffeefff 0xffffffffffffffff 0xffffffffffffffff

def z457 : W := mkw 0x2a2916711c889c74 0x12a2916711c889c7 0x9a8806703c001c71 0x49a8806703c001c7

def z458 : W := mkw 0x5096e98ec777efb5 0xd5096e98ec777efb 0x7d7ff98fc3fffffe 0xb7d7ff98fc3fffff

def z459 : W := mkw 0x52963ab7ddf1edb5 0x952963ab7ddf1edb 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z460 : W := mkw 0x5197eddeebf76381 0xc5197eddeebf7638 0xe7f7ffffffffe38f 0xfe7f7ffffffffe38

def z461 : W := mkw 0xa869166134089c60 0x3a869166134089c6 0x9a8806703c001c71 0x49a8806703c001c7

def z462 : W := mkw 0xb83fbfe4047fdff2 0x4b83fbfe4047fdff 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z463 : W := mkw 0x8040000134000400 0x3804000013400040 0x800000003c000000 0x0800000003c00000

def z464 : W := mkw 0x383fb760001d9a60 0x0383fb760001d9a6 0x1aabc670001e1c75 0x41aabc670001e1c7

def z465 : W := mkw 0xffffffffffbfff60 0x3ffffffffffbfff6 0xffffffffffffffff 0xffffffffffffffff

def z466 : W := mkw 0x82015ebdfdeafdb4 0x982015ebdfdeafdb 0xffffffffffffffff 0xffffffffffffffff

def z467 : W := mkw 0x1000000000154300 0x0100000000015430 0x20300000003fe380 0x020300000003fe38

def z468 : W := mkw 0xb901c55c2effdff2 0x4b901c55c2effdff 0xfbbfc7fc3ffffffd 0xefbbfc7fc3ffffff

def z469 : W := mkw 0x5000c10c42776381 0xc5000c10c4277638 0x6137c18c03ffe38c 0xa6137c18c03ffe38

def z470 : W := mkw 0x0000120114008c00 0x10000120114008c0 0x920006003c001c01 0x0920006003c001c0

def z471 : W := mkw 0xc87fffef743bbc00 0x3c87fffef743bbc0 0xb7e7fffffc3ffc0f 0xfb7e7fffffc3ffc0

def z472 : W := mkw 0x52001ab5ddf7efb5 0xd52001ab5ddf7efb 0xfffc3ffffffffffb 0xffffc3ffffffffff

def z473 : W := mkw 0xcdfff74f763bbc00 0x3cdfff74f763bbc0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z474 : W := mkw 0x080f36055439bc00 0x1080f36055439bc0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z475 : W := mkw 0x783fbfe4407ffbe1 0xc783fbfe4407ffbe 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z476 : W := mkw 0x5016e98e40376300 0x05016e98e4037630 0x2577f98fc03fe38e 0xb2577f98fc03fe38

def z477 : W := mkw 0x8800000004089c00 0x38800000004089c0 0x1000000000001c00 0x01000000000001c0

def z478 : W := mkw 0x383e200000110000 0x0383e20000011000 0x0000000000000000 0x0000000000000000

def z479 : W := mkw 0x47c0401ffbe22081 0xc47c0401ffbe2208 0xc040000fffc00000 0x3c040000fffc0000

def z480 : W := mkw 0xe86f766f743bbc60 0x3e86f766f743bbc6 0xbeeffe7ffc3ffc7f 0x7beeffe7ffc3ffc7

def z481 : W := mkw 0x890ff75c2eff9ed2 0x4890ff75c2eff9ed 0xffbffffc3fffffff 0xeffbffffc3ffffff

def z482 : W := mkw 0x50962886c1716181 0x850962886c171618 0x6554398fc3e1e38a 0xb6554398fc3e1e38

def z483 : W := mkw 0x07691ef5fde0edb4 0x907691ef5fde0edb 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z484 : W := mkw 0x0000c11c0ee60690 0x40000c11c0ee6069 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z485 : W := mkw 0xc94ff74f763fbe42 0x7c94ff74f763fbe4 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z486 : W := mkw 0x8101c5582e881452 0x08101c5582e88145 0xdb8fc7fc3fc01c7d 0xedb8fc7fc3fc01c7

def z487 : W := mkw 0x0000088000004100 0x0000008800000410 0x251439800021e38a 0x8251439800021e38

def z488 : W := mkw 0x3a3fbfe1d11dfb64 0x93a3fbfe1d11dfb6 0x3ffffff3c03fffff 0xd3ffffff3c03ffff

def z489 : W := mkw 0x07b09bf19b800000 0x007b09bf19b80000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z490 : W := mkw 0x810104542cee16d2 0x4810104542cee16d 0xbab806703c3e1ff1 0x4bab806703c3e1ff

def z491 : W := mkw 0xd896e98ec77fff81 0xfd896e98ec77fff8 0x7577f98fc3ffff8e 0xb7577f98fc3ffff8

def z492 : W := mkw 0x02001aa5d160e9a4 0x902001aa5d160e9a 0x6554398fc3e1e38a 0xb6554398fc3e1e38

def z493 : W := mkw 0x05b0814002000000 0x005b081400200000 0x0000000000000000 0x0000000000000000

def z494 : W := mkw 0x3effbfe3911ddb60 0x03effbfe3911ddb6 0x3ffffff3c03fffff 0xd3ffffff3c03ffff

def z495 : W := mkw 0xc801440c643bbc00 0x3c801440c643bbc0 0xb227c60c3c3ffc0d 0x2b227c60c3c3ffc0

def z496 : W := mkw 0x4006600a00130000 0x04006600a0013000 0x0023c000001e0004 0x00023c000001e000

def z497 : W := mkw 0xc84f640e243b1400 0x2c84f640e243b140 0xb227c60c3c3e1c0d 0x2b227c60c3c3e1c0

def z498 : W := mkw 0x05fff74b32000000 0x005fff74b3200000 0x8647fe0ffc00000f 0x38647fe0ffc00000

def z499 : W := mkw 0x0016a98000000000 0x00016a9800000000 0x0507f9800000000e 0x80507f9800000000

def z500 : W := mkw 0x5016a98440776381 0xc5016a9844077638 0x2537f980003fe38e 0x82537f980003fe38

def z501 : W := mkw 0x1000000000444381 0xc100000000044438 0x0010000000000380 0x0001000000000038

def z502 : W := mkw 0xc7ffffffffa22400 0x3c7ffffffffa2240 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z503 : W := mkw 0x5096e10e02770281 0x45096e10e0277028 0x6137c18c03fe038c 0xa6137c18c03fe038

def z504 : W := mkw 0x5096a982c1156301 0x85096a982c115630 0x2577f983c03fe38e 0x92577f983c03fe38

def z505 : W := mkw 0x800000140cee16d2 0x4800000140cee16d 0xfbbc07fc3ffe1ff9 0xefbbc07fc3ffe1ff

def z506 : W := mkw 0xca001ab5ddfbfdb4 0xbca001ab5ddfbfdb 0xfffc3ffffffffffb 0xffffc3ffffffffff

def z507 : W := mkw 0x00001ab40ce0cdb0 0x000001ab40ce0cdb 0xff9c3ffc3fe1fffb 0xeff9c3ffc3fe1fff

def z508 : W := mkw 0x8101d75d7eeebed2 0x58101d75d7eeebed 0xffffffffffffffff 0xffffffffffffffff

def z509 : W := mkw 0x0080000083400081 0xc008000008340008 0x4000000003c00000 0x04000000003c0000

def z510 : W := mkw 0x0200dbbddfe6efb4 0xd0200dbbddfe6efb 0xffffffffffffffff 0xffffffffffffffff

def z511 : W := mkw 0x080f240000191000 0x0080f24000019100 0x0023c000001e0004 0x00023c000001e000

def z512 : W := mkw 0xd8dff70f763fbe01 0x7d8dff70f763fbe0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z513 : W := mkw 0x103fbfe000154300 0x0103fbfe00015430 0x27b7fff0003fe38f 0xc27b7fff0003fe38

def z514 : W := mkw 0x814ff75f3eee16d2 0x4814ff75f3eee16d 0xfffffffffffe1fff 0xffffffffffffe1ff

def z515 : W := mkw 0x03009bf5dfe4eff6 0xd03009bf5dfe4eff 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z516 : W := mkw 0x5096688ec1336101 0x85096688ec133610 0x2467f80fc03fe00e 0x32467f80fc03fe00

def z517 : W := mkw 0x000000000000c920 0x0000000000000c92 0x381800000021fff0 0x0381800000021fff

def z518 : W := mkw 0x8101c55c6eeefff6 0xd8101c55c6eeefff 0xfbbfc7fc3ffffffd 0xefbbfc7fc3ffffff

def z519 : W := mkw 0x0000000004008c34 0x10000000004008c3 0x1808000000001c70 0x01808000000001c7

def z520 : W := mkw 0x0000000554202400 0x1000000055420240 0x8040000ffc000000 0x38040000ffc00000

def z521 : W := mkw 0x020008b089800000 0x0020008b08980000 0x418001f003c00000 0xc418001f003c0000

def z522 : W := mkw 0xb87fbfe1341ddf60 0x3b87fbfe1341ddf6 0xbfbffff03c3fffff 0xcbfbffff03c3ffff

def z523 : W := mkw 0x02001ab19d808c34 0x102001ab19d808c3 0xdfcc3fffffc01c7b 0xfdfcc3fffffc01c7

def z524 : W := mkw 0x484f760b7011a800 0x3484f760b7011a80 0x8647fe0ffc01e00f 0x38647fe0ffc01e00

def z525 : W := mkw 0x003fa54000000000 0x0003fa5400000000 0x0003c00000000004 0x00003c0000000000

def z526 : W := mkw 0x00000880c1006100 0x800000880c100610 0x04403803c001e002 0x104403803c001e00

def z527 : W := mkw 0x3a3fbff089dddbf4 0x83a3fbff089dddbf 0x7fbffff003ffffff 0xc7fbffff003fffff

def z528 : W := mkw 0x5096688ec3736181 0xc5096688ec373618 0x4440380fc3c1e002 0x34440380fc3c1e00

def z529 : W := mkw 0xd197edcee37f73c3 0xcd197edcee37f73c 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z530 : W := mkw 0x383fbfe5543dff60 0x1383fbfe5543dff6 0xbffffffffc3fffff 0xfbffffffffc3ffff

def z531 : W := mkw 0x000000144ce0edb4 0x9000000144ce0edb 0xfb9c07fc3fe1fff9 0xefb9c07fc3fe1fff

def z532 : W := mkw 0x8001c54c242e1640 0x08001c54c242e164 0xbbbfc7fc3c3e1ffd 0xebbbfc7fc3c3e1ff

def z533 : W := mkw 0x8101441c2eea1492 0x48101441c2eea149 0xf227c60c3ffe1c0d 0x2f227c60c3ffe1c0

def z534 : W := mkw 0xc84f640e603b3000 0x2c84f640e603b300 0x2467f80fc03fe00e 0x32467f80fc03fe00

def z535 : W := mkw 0x07ffffebb3000000 0x007ffffebb300000 0x0443f803c0000006 0x10443f803c000000

def z536 : W := mkw 0x2020006000000060 0x0202000600000006 0x0888007000000070 0x4088800700000007

def z537 : W := mkw 0xb8000004047fdff2 0x4b8000004047fdff 0x38380000003ffff0 0x038380000003ffff

def z538 : W := mkw 0x8101c54c226e12c2 0x48101c54c226e12c 0x6137c18c03fe038c 0xa6137c18c03fe038

def z539 : W := mkw 0x8000000004081452 0x0800000000408145 0x1808000000001c70 0x01808000000001c7

def z540 : W := mkw 0x8000400c24220400 0x08000400c2422040 0x8000000c3c000000 0x28000000c3c00000

def z541 : W := mkw 0x07bfbff08b800000 0x007bfbff08b80000 0x4787fff003c0000f 0xc4787fff003c0000

def z542 : W := mkw 0x57fffffffff7efb5 0xd57fffffffff7efb 0xffffffffffffffff 0xffffffffffffffff

def z543 : W := mkw 0xd097ed8ee77f7781 0xcd097ed8ee77f778 0xf777ff8fffffff8f 0xbf777ff8fffffff8

def z544 : W := mkw 0x5296e9becbf763b5 0xc5296e9becbf763b 0x6dfff9ffc3ffe3fe 0xf6dfff9ffc3ffe3f

def z545 : W := mkw 0x383fade0001d5360 0x0383fade0001d536 0x09bbc1f0001e03f4 0xc09bbc1f0001e03f

def z546 : W := mkw 0xc000000444222400 0x3c00000044422240 0x0000000000000000 0x0000000000000000

def z547 : W := mkw 0x02019ff5ddecfff4 0x902019ff5ddecfff 0xffffffffffffffff 0xffffffffffffffff

def z548 : W := mkw 0x58defb8fd377eb81 0xf58defb8fd377eb8 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z549 : W := mkw 0xcfffffffffffbed2 0x7cfffffffffffbed 0xffffffffffffffff 0xffffffffffffffff

def z550 : W := mkw 0x4040000350002000 0x3404000035000200 0x00400003c0000000 0x100400003c000000

def z551 : W := mkw 0x78befbaec377eba1 0xc78befbaec377eba 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z552 : W := mkw 0x02001aa1d100e924 0x902001aa1d100e92 0x3fdc3ff3c021fffb 0xd3fdc3ff3c021fff

def z553 : W := mkw 0xd196e99eeff76793 0xcd196e99eeff7679 0xe577f98fffffe38e 0xbe577f98fffffe38

def z554 : W := mkw 0x28299760000c9a60 0x028299760000c9a6 0x3bbfc7f0003e1ffd 0xc3bbfc7f0003e1ff

def z555 : W := mkw 0x3000000000044360 0x0300000000004436 0x08180000000003f0 0x008180000000003f

def z556 : W := mkw 0xd7ffffffffff77d3 0xcd7ffffffffff77d 0xffffffffffffffff 0xffffffffffffffff

def z557 : W := mkw 0x8001040024081400 0x0800104002408140 0x920006003c001c01 0x0920006003c001c0

def z558 : W := mkw 0x484e200200110000 0x2484e20020011000 0x0000000000000000 0x0000000000000000

def z559 : W := mkw 0x5080400ec3776381 0xc5080400ec377638 0x6070000fc3ffe380 0x36070000fc3ffe38

def z560 : W := mkw 0x810185502c8c1652 0x0810185502c8c165 0xbbbfc7f03c3e1ffd 0xcbbbfc7f03c3e1ff

def z561 : W := mkw 0x282f366000199860 0x0282f36600019986 0x3eaffe70003ffc7f 0x43eaffe70003ffc7

def z562 : W := mkw 0x02001ab19dc0cdb4 0x902001ab19dc0cdb 0xdb9807f03fc01ff1 0xcdb9807f03fc01ff

def z563 : W := mkw 0x47fffffffbb32000 0x047fffffffbb3200 0xe7e7ffffffffe00f 0xfe7e7ffffffffe00

def z564 : W := mkw 0x383fbff40cfddff0 0x0383fbff40cfddff 0xffbffffc3fffffff 0xeffbffffc3ffffff

def z565 : W := mkw 0x05ffe55a2a800000 0x005ffe55a2a80000 0xc387c7fc3fc0000d 0xec387c7fc3fc0000

def z566 : W := mkw 0x000000004000e924 0x9000000004000e92 0x000000000001e000 0x0000000000001e00

def z567 : W := mkw 0x00000000004041b4 0x800000000004041b 0x08180000000003f0 0x008180000000003f

def z568 : W := mkw 0x4a4e3ab7ddf1edb4 0xb4a4e3ab7ddf1edb 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z569 : W := mkw 0xc7c0401fffa22400 0x3c7c0401fffa2240 0xc040000fffc00000 0x3c040000fffc0000

def z570 : W := mkw 0x38000000001d1240 0x038000000001d124 0x00200000001e0000 0x000200000001e000

def z571 : W := mkw 0x05c0400a22000000 0x005c0400a2200000 0x0000000000000000 0x0000000000000000

def z572 : W := mkw 0x02001ab1d980e924 0x902001ab1d980e92 0xc7c43fffffc1e00b 0xfc7c43fffffc1e00

def z573 : W := mkw 0x02001ab199c041b4 0x802001ab199c041b 0xcfdc3fffffc003fb 0xfcfdc3fffffc003f

def z574 : W := mkw 0xc84ff70f767fbe80 0x7c84ff70f767fbe8 0xf777ff8fffffff8f 0xbf777ff8fffffff8

def z575 : W := mkw 0x50dfff8ff3776381 0xc50dfff8ff377638 0xe777ff8fffffe38f 0xbe777ff8fffffe38

def z576 : W := mkw 0x57fffffbfb916101 0x857fffffbfb91610 0xc7c7ffffffc1e00f 0xfc7c7ffffffc1e00

def z577 : W := mkw 0x8100401c2ee20492 0x48100401c2ee2049 0xfb9c07fc3fe01ff9 0xefb9c07fc3fe01ff

def z578 : W := mkw 0x020012355ca0ac34 0x1020012355ca0ac3 0xbecc3e7ffc21fc7b 0x7becc3e7ffc21fc7

def z579 : W := mkw 0x00001aa000000000 0x000001aa00000000 0x07843ff00000000b 0xc07843ff00000000

def z580 : W := mkw 0x5000000000170201 0x4500000000017020 0x00200000001e0000 0x000200000001e000

def z581 : W := mkw 0x380f3600001ddb60 0x0380f3600001ddb6 0x3e3ffe00003fffff 0x03e3ffe00003ffff

def z582 : W := mkw 0x0a0f3eb5ddf9fdb4 0x90a0f3eb5ddf9fdb 0xffffffffffffffff 0xffffffffffffffff

def z583 : W := mkw 0x0096e98ec3606180 0x80096e98ec360618 0x6557f98fc3e1e38e 0xb6557f98fc3e1e38

def z584 : W := mkw 0xc94fe55e2eff16d2 0x6c94fe55e2eff16d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z585 : W := mkw 0x0200003008800034 0x0020000300880003 0x0888007000000070 0x4088800700000007

def z586 : W := mkw 0x303fbfe000044360 0x0303fbfe00004436 0x0f9ffff0000003ff 0xc0f9ffff0000003f

def z587 : W := mkw 0xc8dfff8ff73bbc00 0x3c8dfff8ff73bbc0 0xf767ff8ffffffc0f 0xbf767ff8ffffffc0

def z588 : W := mkw 0x480000004011a800 0x3480000004011a80 0x000000000001e000 0x0000000000001e00

def z589 : W := mkw 0x810104542ce814d2 0x0810104542ce814d 0xfb9c07fc3fe01ff9 0xefb9c07fc3fe01ff

def z590 : W := mkw 0xc84f640e643bbc00 0x3c84f640e643bbc0 0x3023c000003ffc04 0x03023c000003ffc0

def z591 : W := mkw 0x5097edcec37f73c1 0xc5097edcec37f73c 0x7fffffffc3ffffff 0xf7fffffffc3fffff

def z592 : W := mkw 0xc94f765f7cbbbc52 0x3c94f765f7cbbbc5 0xbeeffe7ffc3ffc7f 0x7beeffe7ffc3ffc7

def z593 : W := mkw 0x1016e98c02774380 0x41016e98c0277438 0x6537f98c03ffe38e 0xa6537f98c03ffe38

def z594 : W := mkw 0x30318de0000c5360 0x030318de0000c536 0x3bbfc7f0003e1ffd 0xc3bbfc7f0003e1ff

def z595 : W := mkw 0xc040400a20020000 0x2c040400a2002000 0x0000000000000000 0x0000000000000000

def z596 : W := mkw 0x020012355ce0edb4 0x9020012355ce0edb 0xba9806703c21fff1 0x4ba9806703c21fff

def z597 : W := mkw 0x9117eddc2eff57d2 0x49117eddc2eff57d 0xffbffffc3fffffff 0xeffbffffc3ffffff

def z598 : W := mkw 0x02001ab5dda0ac00 0x102001ab5dda0ac0 0xf7c43fffffe1fc0b 0xff7c43fffffe1fc0

def z599 : W := mkw 0x17fffffbbbc44381 0xc17fffffbbbc4438 0xc7d7ffffffc0038f 0xfc7d7ffffffc0038

def z600 : W := mkw 0x387fffeb301ddb60 0x0387fffeb301ddb6 0xbffffffffc3fffff 0xfbffffffffc3ffff

def z601 : W := mkw 0xc2405abffde2edb4 0xbc2405abffde2edb 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z602 : W := mkw 0x0000088081000000 0x0000008808100000 0x4544398fc3c0000a 0xb4544398fc3c0000

def z603 : W := mkw 0x4080400a02020001 0x44080400a0202000 0x0000000000000000 0x0000000000000000

def z604 : W := mkw 0x0090898083000000 0x0009089808300000 0x4100018003c00000 0x84100018003c0000

def z605 : W := mkw 0xc84e720f7433ac00 0x3c84e720f7433ac0 0x8440380ffc01e002 0x38440380ffc01e00

def z606 : W := mkw 0xf84f760f743fff60 0x3f84f760f743fff6 0xbe7ffe0ffc3fffff 0x3be7ffe0ffc3ffff

def z607 : W := mkw 0x50962886c1776381 0xc50962886c177638 0x24703803c03fe382 0x124703803c03fe38

def z608 : W := mkw 0x07ffffffffa0ac00 0x107ffffffffa0ac0 0xf7c7ffffffe1fc0f 0xff7c7ffffffe1fc0

def z609 : W := mkw 0x589fff8ec37ffb81 0xc589fff8ec37ffb8 0x7777ff8fc3ffff8f 0xb7777ff8fc3ffff8

def z610 : W := mkw 0x484e32075431ac00 0x3484e32075431ac0 0xb6443e0ffc21fc0b 0x3b6443e0ffc21fc0

def z611 : W := mkw 0xceff7eaff53bbc00 0x3ceff7eaff53bbc0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z612 : W := mkw 0x8001440c246e16d2 0x48001440c246e16d 0xba3fc60c3c3e1ffd 0x2ba3fc60c3c3e1ff

def z613 : W := mkw 0x0809160000089800 0x0080916000008980 0x1200060000001c01 0x01200060000001c0

def z614 : W := mkw 0xc84f760b341b9c00 0x3c84f760b341b9c0 0x9223c6003c1e1c05 0x09223c6003c1e1c0

def z615 : W := mkw 0x7896e98ec37ffbe1 0xc7896e98ec37ffbe 0x7d7ff98fc3fffffe 0xb7d7ff98fc3fffff

def z616 : W := mkw 0x42805abfdfe2edb5 0xd42805abfdfe2edb 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z617 : W := mkw 0x02000015dde02494 0x902000015dde0249 0xfbdc07ffffe01ff9 0xffbdc07ffffe01ff

def z618 : W := mkw 0x1090c98c83664381 0xc1090c98c8366438 0x6137c18c03fe038c 0xa6137c18c03fe038

def z619 : W := mkw 0x4000000440622081 0xc400000044062208 0x0000000000000000 0x0000000000000000

def z620 : W := mkw 0x8101dffc2eeedff2 0x48101dffc2eeedff 0xffbffffc3fffffff 0xeffbffffc3ffffff

def z621 : W := mkw 0x07c0401fffe02494 0x907c0401fffe0249 0xc040000fffc00000 0x3c040000fffc0000

def z622 : W := mkw 0x80014408200a1000 0x080014408200a100 0x0023c000001e0004 0x00023c000001e000

def z623 : W := mkw 0x05ffffea22000000 0x005ffffea2200000 0x0787fff00000000f 0xc0787fff00000000

def z624 : W := mkw 0x810081540eee16d2 0x4810081540eee16d 0x79b801f003fe1ff0 0xc79b801f003fe1ff

def z625 : W := mkw 0xd8dfed8ee37f7381 0xed8dfed8ee37f738 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z626 : W := mkw 0x0000c10802000000 0x00000c1080200000 0x4107c18c03c0000c 0xa4107c18c03c0000

def z627 : W := mkw 0x884f360134199c00 0x3884f360134199c0 0xb627fe003c3ffc0f 0x0b627fe003c3ffc0

def z628 : W := mkw 0x003e3aa000000000 0x0003e3aa00000000 0x0400380000000002 0x0040038000000000

def z629 : W := mkw 0xd096e98ec77f77d3 0xcd096e98ec77f77d 0x7d7ff98fc3fffffe 0xb7d7ff98fc3fffff

def z630 : W := mkw 0x87b1cdfcafee16d2 0x487b1cdfcafee16d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z631 : W := mkw 0x0000810000040200 0x0000081000004020 0x2137c180003e038c 0x82137c180003e038

def z632 : W := mkw 0xd197e55e2eff16d3 0x4d197e55e2eff16d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z633 : W := mkw 0x0301dffdffe0edb4 0x90301dffdffe0edb 0xffdfffffffe1ffff 0xfffdfffffffe1fff

def z634 : W := mkw 0x4000400e40222000 0x04000400e4022200 0x0040000fc0000000 0x30040000fc000000

def z635 : W := mkw 0x8101c55c2eee16d2 0x48101c55c2eee16d 0xc023c00c3fde0004 0x2c023c00c3fde000

def z636 : W := mkw 0xc84f760b701bb800 0x3c84f760b701bb80 0x0463f803c01fe006 0x10463f803c01fe00

def z637 : W := mkw 0x383f3ee00019d960 0x0383f3ee00019d96 0x1e883e700001fc73 0x41e883e700001fc7

def z638 : W := mkw 0x8849560d342a9c00 0x38849560d342a9c0 0xb227c60c3c3e1c0d 0x2b227c60c3c3e1c0

def z639 : W := mkw 0x4280401fdfe22495 0xd4280401fdfe2249 0xc040000fffc00000 0x3c040000fffc0000

def z640 : W := mkw 0x0096e98e83660280 0x40096e98e8366028 0x6577f98fc3fe038e 0xb6577f98fc3fe038

def z641 : W := mkw 0x0000122000008820 0x0000012200000882 0x1a88067000001c71 0x41a88067000001c7

def z642 : W := mkw 0x02000001d1002004 0x902000001d100200 0x00400003c0000000 0x100400003c000000

def z643 : W := mkw 0x07fffffbbbc041b4 0x807fffffbbbc041b 0xcfdfffffffc003ff 0xfcfdfffffffc003f

def z644 : W := mkw 0x5006600e40776381 0xc5006600e4077638 0x2477f80fc03fe38e 0x32477f80fc03fe38

def z645 : W := mkw 0xa929d77c2eee9ef2 0x4a929d77c2eee9ef 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z646 : W := mkw 0x02000895dde06594 0x902000895dde0659 0xe554398fffe1e38a 0xbe554398fffe1e38

def z647 : W := mkw 0x06fe3ab7dde0edb4 0x906fe3ab7dde0edb 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z648 : W := mkw 0x42067abfddf3edb4 0x942067abfddf3edb 0xffffffffffffffff 0xffffffffffffffff

def z649 : W := mkw 0xcfcf761fffbbbc00 0x3cfcf761fffbbbc0 0xf667fe0ffffffc0f 0x3f667fe0ffffffc0

def z650 : W := mkw 0x0001044000081040 0x0000104400008104 0x1a88067000001c71 0x41a88067000001c7

def z651 : W := mkw 0x8101cddcefee77d2 0xc8101cddcefee77d 0xffffffffffffffff 0xffffffffffffffff

def z652 : W := mkw 0x38bfffea831ddb60 0x038bfffea831ddb6 0x7fffffffc3ffffff 0xf7fffffffc3fffff

def z653 : W := mkw 0x1016a10000150200 0x01016a1000015020 0x0023c000001e0004 0x00023c000001e000

def z654 : W := mkw 0x0296fbbfdfe0edb4 0x90296fbbfdfe0edb 0xffdfffffffe1ffff 0xfffdfffffffe1fff

def z655 : W := mkw 0x07ffffffbbe60280 0x407ffffffbbe6028 0xe7f7fffffffe038f 0xfe7f7fffffffe038

def z656 : W := mkw 0x2829044000081040 0x0282904400008104 0x0000000000000000 0x0000000000000000

def z657 : W := mkw 0xc84f761f7cfbbc90 0x3c84f761f7cfbbc9 0xffffffffffffffff 0xffffffffffffffff

def z658 : W := mkw 0x0000c10802060200 0x40000c1080206020 0x0023c000001e0004 0x00023c000001e000

def z659 : W := mkw 0x40800002c1002001 0x840800002c100200 0x00400003c0000000 0x100400003c000000

def z660 : W := mkw 0x55ffedcee3776381 0xc55ffedcee377638 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z661 : W := mkw 0x880f760c243b9c00 0x0880f760c243b9c0 0xb627fe0c3c3ffc0f 0x2b627fe0c3c3ffc0

def z662 : W := mkw 0x5090c98ec3666381 0xc5090c98ec366638 0x4150018fc3c00380 0xb4150018fc3c0038

def z663 : W := mkw 0x87fffffbbf881452 0x087fffffbbf88145 0xdfcfffffffc01c7f 0xfdfcfffffffc01c7

def z664 : W := mkw 0x07febbf39b800000 0x007febbf39b80000 0x45c039f3c3c00002 0xd45c039f3c3c0000

def z665 : W := mkw 0x5096e98a83574381 0xc5096e98a8357438 0x4133c18003de0384 0x84133c18003de038

def z666 : W := mkw 0x010040182a800000 0x0010040182a80000 0xc000000c3fc00000 0x2c000000c3fc0000

def z667 : W := mkw 0x383e3aa0001ddb60 0x0383e3aa0001ddb6 0x3c383800003ffff2 0x03c383800003ffff

def z668 : W := mkw 0x313089f00ac443f2 0x4313089f00ac443f 0x499801f003c003f0 0xc499801f003c003f

def z669 : W := mkw 0x383e3aa00011c920 0x0383e3aa00011c92 0x3f9c3ff00021fffb 0xc3f9c3ff00021fff

def z670 : W := mkw 0x0101045028800000 0x0010104502880000 0x828006703c000001 0x4828006703c00000

def z671 : W := mkw 0x5000000040116101 0x8500000004011610 0x000000000001e000 0x0000000000001e00

def z672 : W := mkw 0x06ffbfe391000000 0x006ffbfe39100000 0x07c7fff3c000000f 0xd07c7fff3c000000

def z673 : W := mkw 0xc040520f7422ac00 0x3c040520f7422ac0 0xb6443e0ffc21fc0b 0x3b6443e0ffc21fc0

def z674 : W := mkw 0xd8dfe50a221f1201 0x6d8dfe50a221f120 0x0023c000001e0004 0x00023c000001e000

def z675 : W := mkw 0x0569044020000000 0x0056904402000000 0x0000000000000000 0x0000000000000000

def z676 : W := mkw 0x7abfffffdffffff5 0xd7abfffffdffffff 0xffffffffffffffff 0xffffffffffffffff

def z677 : W := mkw 0x003fbfe0000c1240 0x0003fbfe0000c124 0x3fbffff0003e1fff 0xc3fbffff0003e1ff

def z678 : W := mkw 0x8100c15c2ee606d2 0x48100c15c2ee606d 0xc99801fc3fc003f0 0xec99801fc3fc003f

def z679 : W := mkw 0x00001aa00000c920 0x000001aa00000c92 0x040038000001e002 0x0040038000001e00

def z680 : W := mkw 0x000012055460edb4 0x9000012055460edb 0xbe5c3e0ffc21fffb 0x3be5c3e0ffc21fff

def z681 : W := mkw 0x3816a980001ddb60 0x03816a980001ddb6 0x3d3ff980003ffffe 0x83d3ff980003ffff

def z682 : W := mkw 0x82001ab5ddeefff6 0xd82001ab5ddeefff 0xfffc3ffffffffffb 0xffffc3ffffffffff

def z683 : W := mkw 0xc84f760a201b9800 0x2c84f760a201b980 0x3627fe00003ffc0f 0x03627fe00003ffc0

def z684 : W := mkw 0x5096e99ecff76791 0xc5096e99ecff7679 0xffffffffffffffff 0xffffffffffffffff

def z685 : W := mkw 0x383fffec027fdbe0 0x4383fffec027fdbe 0x7fbffffc03ffffff 0xe7fbffffc03fffff

def z686 : W := mkw 0xfa7ffffffdfffff4 0xbfa7ffffffdfffff 0xffffffffffffffff 0xffffffffffffffff

def z687 : W := mkw 0x00000000000c1240 0x000000000000c124 0x38380000003e1ff0 0x038380000003e1ff

def z688 : W := mkw 0x8101445c2caa1452 0x08101445c2caa145 0xbaafc67c3c3e1c7d 0x6baafc67c3c3e1c7

def z689 : W := mkw 0x3f7fbff1389ddb60 0x03f7fbff1389ddb6 0xbfbffff03c3fffff 0xcbfbffff03c3ffff

def z690 : W := mkw 0x8101c54c262e1642 0x48101c54c262e164 0xb227c60c3c3e1c0d 0x2b227c60c3c3e1c0

def z691 : W := mkw 0xc901c55c6effbed2 0x7c901c55c6effbed 0xfbbfc7fc3ffffffd 0xefbbfc7fc3ffffff

def z692 : W := mkw 0xc94ff75f7ebbbc00 0x3c94ff75f7ebbbc0 0xf7e7fffffffffc0f 0xff7e7fffffffffc0

def z693 : W := mkw 0xf8000004443fff60 0x3f8000004443fff6 0x38380000003ffff0 0x038380000003ffff

def z694 : W := mkw 0x0100c15c0ae602d2 0x40100c15c0ae602d 0x69bfc1fc03fe03fc 0xe69bfc1fc03fe03f

def z695 : W := mkw 0x010081540ee406d2 0x4010081540ee406d 0xfb9c07fc3fe01ff9 0xefb9c07fc3fe01ff

def z696 : W := mkw 0x810185502ecc16d2 0x4810185502ecc16d 0xdb9807f03fc01ff1 0xcdb9807f03fc01ff

def z697 : W := mkw 0x013ffff82a800000 0x0013ffff82a80000 0xc787fffc3fc0000f 0xec787fffc3fc0000

def z698 : W := mkw 0x3dffffea221ddb60 0x03dffffea221ddb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z699 : W := mkw 0xd101c55c6eff77d3 0xcd101c55c6eff77d 0xfbbfc7fc3ffffffd 0xefbbfc7fc3ffffff

def z700 : W := mkw 0x076916713c808c34 0x1076916713c808c3 0x9a8806703c001c71 0x49a8806703c001c7

def z701 : W := mkw 0x5096200200110001 0x0509620020011000 0x0000000000000000 0x0000000000000000

def z702 : W := mkw 0x5096fb8fd777ef81 0xd5096fb8fd777ef8 0xf777ff8fffffff8f 0xbf777ff8fffffff8

def z703 : W := mkw 0x393ffff82a9ddb60 0x0393ffff82a9ddb6 0xffbffffc3fffffff 0xeffbffffc3ffffff

def z704 : W := mkw 0x07b1cdf8ab800000 0x007b1cdf8ab80000 0xc387c7fc3fc0000d 0xec387c7fc3fc0000

def z705 : W := mkw 0x0000120000008800 0x0000012000000880 0x36043e000021fc0b 0x036043e000021fc0

def z706 : W := mkw 0x07b09bf5dfe0edb4 0x907b09bf5dfe0edb 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z707 : W := mkw 0x3a3e3ab19991c920 0x03a3e3ab19991c92 0xc7c43fffffc1e00b 0xfc7c43fffffc1e00

def z708 : W := mkw 0xaf6916713c889c72 0x0af6916713c889c7 0x9a8806703c001c71 0x49a8806703c001c7

def z709 : W := mkw 0x0ffffffbbb808800 0x30ffffffbbb80880 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z710 : W := mkw 0x5096e98ac3156301 0x85096e98ac315630 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z711 : W := mkw 0x1216bbb199954300 0x01216bbb19995430 0xe7f7ffffffffe38f 0xfe7f7ffffffffe38

def z712 : W := mkw 0x07b089f08bc443f6 0xc07b089f08bc443f 0x499801f003c003f0 0xc499801f003c003f

def z713 : W := mkw 0x78fe3aa3d111e921 0xb78fe3aa3d111e92 0x04403803c001e002 0x104403803c001e00

def z714 : W := mkw 0x880f760d743bbc00 0x1880f760d743bbc0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z715 : W := mkw 0x8949c55c2eee16d2 0x68949c55c2eee16d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z716 : W := mkw 0xb93e7abc2ef3cdb2 0x4b93e7abc2ef3cdb 0xc400380c3fc1e002 0x2c400380c3fc1e00

def z717 : W := mkw 0x076ff77b3a800000 0x0076ff77b3a80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z718 : W := mkw 0x07fffffbbb800052 0x007fffffbbb80005 0xcfcfffffffc0007f 0xfcfcfffffffc0007

def z719 : W := mkw 0x020012355ce0acb4 0x1020012355ce0acb 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z720 : W := mkw 0x07febbf39b800000 0x007febbf39b80000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z721 : W := mkw 0x5096a982c3556381 0xc5096a982c355638 0x6577f983c3ffe38e 0x96577f983c3ffe38

def z722 : W := mkw 0x17fffffbbb95cb20 0x017fffffbbb95cb2 0xffffffffffffffff 0xffffffffffffffff

def z723 : W := mkw 0x383fb760001ddb60 0x0383fb760001ddb6 0x3abbc670003ffff5 0x43abbc670003ffff

def z724 : W := mkw 0x3ffe7abbbb91c920 0x03ffe7abbbb91c92 0xc440380fffc1e002 0x3c440380fffc1e00

def z725 : W := mkw 0x68a9566ec36ab8e1 0xc68a9566ec36ab8e 0x5ac8067fc3c01c71 0x75ac8067fc3c01c7

def z726 : W := mkw 0x4086e10ec3772281 0xc4086e10ec377228 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z727 : W := mkw 0x0101cdd8ab800000 0x00101cdd8ab80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z728 : W := mkw 0x07c05abbbb800000 0x007c05abbbb80000 0xc440380fffc00002 0x3c440380fffc0000

def z729 : W := mkw 0x06ff7ebbb9800000 0x006ff7ebbb980000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z730 : W := mkw 0x5000000444776795 0xd500000044477679 0x20300000003fe380 0x020300000003fe38

def z731 : W := mkw 0x07fffffbbb840200 0x007fffffbbb84020 0xe7f7fffffffe038f 0xfe7f7fffffffe038

def z732 : W := mkw 0xf83fbfe4447ffff3 0xcf83fbfe4447ffff 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z733 : W := mkw 0x080f360110199800 0x0080f36011019980 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z734 : W := mkw 0xc000000444622481 0xfc00000044462248 0x0000000000000000 0x0000000000000000

def z735 : W := mkw 0xc84f36037419bc00 0x3c84f36037419bc0 0xb667fe03fc3ffc0f 0x1b667fe03fc3ffc0

def z736 : W := mkw 0x3effbff3999ddb60 0x03effbff3999ddb6 0xffffffffffffffff 0xffffffffffffffff

def z737 : W := mkw 0x80000004446ebed2 0x580000004446ebed 0x38380000003ffff0 0x038380000003ffff

def z738 : W := mkw 0xc84f640e643b3400 0x3c84f640e643b340 0x0023c000001e0004 0x00023c000001e000

def z739 : W := mkw 0x5ade3aa3d111e925 0xb5ade3aa3d111e92 0x04403803c001e002 0x104403803c001e00

def z740 : W := mkw 0xc040401f7ce22490 0x3c040401f7ce2249 0xc040000fffc00000 0x3c040000fffc0000

def z741 : W := mkw 0x0200121199800000 0x0020012119980000 0xc6443e0fffc0000b 0x3c6443e0fffc0000

def z742 : W := mkw 0xb8000004447ffff6 0xdb8000004447ffff 0x38380000003ffff0 0x038380000003ffff

def z743 : W := mkw 0x02001ab5dda0ed20 0x102001ab5dda0ed2 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z744 : W := mkw 0x383fade0001ddb60 0x0383fade0001ddb6 0x39bbc1f0003ffff4 0xc39bbc1f0003ffff

def z745 : W := mkw 0x0f69167138889800 0x00f6916713888980 0x928006703c001c01 0x4928006703c001c0

def z746 : W := mkw 0xc84e720f7433ac00 0x3c84e720f7433ac0 0xa467f80ffc3fe00e 0x3a467f80ffc3fe00

def z747 : W := mkw 0xc84f760f743bbc34 0x3c84f760f743bbc3 0xbe6ffe0ffc3ffc7f 0x3be6ffe0ffc3ffc7

def z748 : W := mkw 0x07fff75bbb800000 0x007fff75bbb80000 0xc647fe0fffc0000f 0x3c647fe0fffc0000

def z749 : W := mkw 0xcffffffbbb9f1242 0x6cffffffbbb9f124 0xc7e7ffffffde000f 0xfc7e7ffffffde000

def z750 : W := mkw 0xc84f760b301b9800 0x2c84f760b301b980 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z751 : W := mkw 0xc84f760f747bbc92 0x7c84f760f747bbc9 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z752 : W := mkw 0x4000000444622495 0xd400000044462249 0x0000000000000000 0x0000000000000000

def z753 : W := mkw 0x8ffffffbbb881000 0x28ffffffbbb88100 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z754 : W := mkw 0xf8000004447ffff2 0x7f8000004447ffff 0x38380000003ffff0 0x038380000003ffff

def z755 : W := mkw 0xc84f640e647bfdb4 0xbc84f640e647bfdb 0x383bc000003ffff4 0x0383bc000003ffff

def z756 : W := mkw 0x129089b08bc44381 0xc129089b08bc4438 0x419001f003c00380 0xc419001f003c0038

def z757 : W := mkw 0x8101c55c6eee36d6 0xd8101c55c6eee36d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z758 : W := mkw 0xc181c55e2eee16d3 0x4c181c55e2eee16d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z759 : W := mkw 0x094ff75b3a9d9a40 0x0094ff75b3a9d9a4 0xffffffffffffffff 0xffffffffffffffff

def z760 : W := mkw 0x494eb3535ad5aad2 0x7494eb3535ad5aad 0x4dd839f3c3c1e3f2 0xd4dd839f3c3c1e3f

def z761 : W := mkw 0x4080c98ec3666381 0xc4080c98ec366638 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z762 : W := mkw 0x8101c54c666efff6 0xd8101c54c666efff 0x383bc000003ffff4 0x0383bc000003ffff

def z763 : W := mkw 0x8101441c2eea1492 0x48101441c2eea149 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z764 : W := mkw 0x000104140ce81490 0x0000104140ce8149 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z765 : W := mkw 0xbdffe54a221f1242 0x4bdffe54a221f124 0x0023c000001e0004 0x00023c000001e000

def z766 : W := mkw 0x02001ab199800034 0x002001ab19980003 0xcfcc3fffffc0007b 0xfcfcc3fffffc0007

def z767 : W := mkw 0x07201af199800000 0x007201af19980000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z768 : W := mkw 0x3a3fa555ddfd36d4 0x93a3fa555ddfd36d 0xc063c00fffde0004 0x3c063c00fffde000

def z769 : W := mkw 0x787fbfe2001ddb60 0x2787fbfe2001ddb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z770 : W := mkw 0x484f760f7033a800 0x3484f760f7033a80 0xa667fe0ffc3fe00f 0x3a667fe0ffc3fe00

def z771 : W := mkw 0x47c0401bbb820001 0x447c0401bbb82000 0xc040000fffc00000 0x3c040000fffc0000

def z772 : W := mkw 0x3cffbfe2001ddb60 0x03cffbfe2001ddb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z773 : W := mkw 0x383fbfe1101ddb60 0x0383fbfe1101ddb6 0xbffffffffc3fffff 0xfbffffffffc3ffff

def z774 : W := mkw 0x02001ab199804100 0x002001ab19980410 0xe7d43fffffe1e38b 0xfe7d43fffffe1e38

def z775 : W := mkw 0x0101c55c2eec16d0 0x00101c55c2eec16d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z776 : W := mkw 0x4006688ec1332000 0x04006688ec133200 0x6567f98fc3ffe00e 0xb6567f98fc3ffe00

def z777 : W := mkw 0x07cf641bbb800000 0x007cf641bbb80000 0xc043c00fffc00004 0x3c043c00fffc0000

def z778 : W := mkw 0x5096e98ec7776795 0xd5096e98ec777679 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z779 : W := mkw 0x0141c55b3a800000 0x00141c55b3a80000 0xc3c7c7ffffc0000d 0xfc3c7c7ffffc0000

def z780 : W := mkw 0x02001ab199808824 0x102001ab19980882 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z781 : W := mkw 0x5006e10e42776381 0xc5006e10e4277638 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z782 : W := mkw 0x00011ea00008d920 0x000011ea00008d92 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z783 : W := mkw 0x383fa544447dfff4 0x9383fa544447dfff 0x383bc000003ffff4 0x0383bc000003ffff

def z784 : W := mkw 0x87fffffbbb8e1242 0x487fffffbbb8e124 0xfffffffffffe1fff 0xffffffffffffe1ff

def z785 : W := mkw 0x07c1c55bbb8c1240 0x007c1c55bbb8c124 0xfbffc7fffffe1ffd 0xffbffc7fffffe1ff

def z786 : W := mkw 0x1016a98081154300 0x01016a9808115430 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z787 : W := mkw 0x1096e98ec3756380 0x81096e98ec375638 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z788 : W := mkw 0x5769167578f76381 0xc5769167578f7638 0xa2b006703c3fe381 0x4a2b006703c3fe38

def z789 : W := mkw 0x8000000444622496 0xd800000044462249 0x0000000000000000 0x0000000000000000

def z790 : W := mkw 0xfffffffbbb9fdb60 0x2fffffffbbb9fdb6 0xffffffffffffffff 0xffffffffffffffff

def z791 : W := mkw 0x387fbfe1301ddb60 0x0387fbfe1301ddb6 0xbfbffff03c3fffff 0xcbfbffff03c3ffff

def z792 : W := mkw 0x480f760f543bbc00 0x1480f760f543bbc0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z793 : W := mkw 0x7dffe54a221f1241 0x47dffe54a221f124 0x0023c000001e0004 0x00023c000001e000

def z794 : W := mkw 0xca4f6cbaa9db51b4 0xaca4f6cbaa9db51b 0x49bbc1f003de03f4 0xc49bbc1f003de03f

def z795 : W := mkw 0x5296f33b1e978e35 0x55296f33b1e978e3 0x9aabc6703c1e1c75 0x49aabc6703c1e1c7

def z796 : W := mkw 0x07fffffbbb910000 0x007fffffbbb91000 0xe7e7ffffffffe00f 0xfe7e7ffffffffe00

def z797 : W := mkw 0x02001ab199804124 0x802001ab19980412 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z798 : W := mkw 0x56fe3aa3d111e925 0x956fe3aa3d111e92 0x04403803c001e002 0x104403803c001e00

def z799 : W := mkw 0x333089f08bc443f6 0xc333089f08bc443f 0x499801f003c003f0 0xc499801f003c003f

def z800 : W := mkw 0x3ebfbfe0811ddb60 0x03ebfbfe0811ddb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z801 : W := mkw 0x810185542cec16d2 0x0810185542cec16d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z802 : W := mkw 0x139089f08bc443f7 0xc139089f08bc443f 0x499801f003c003f0 0xc499801f003c003f

def z803 : W := mkw 0x0216bbb199800000 0x00216bbb19980000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z804 : W := mkw 0x5096e10ec3772281 0xc5096e10ec377228 0x6467f80fc3ffe00e 0x36467f80fc3ffe00

def z805 : W := mkw 0x07fffffbbb8cdb60 0x007fffffbbb8cdb6 0xffffffffffffffff 0xffffffffffffffff

def z806 : W := mkw 0x85c1c55e2eee16d2 0x485c1c55e2eee16d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z807 : W := mkw 0xc94fe54e667fbed2 0x7c94fe54e667fbed 0x383bc000003ffff4 0x0383bc000003ffff

def z808 : W := mkw 0x034ffffbbb800000 0x0034ffffbbb80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z809 : W := mkw 0x383fa540001ddb60 0x0383fa540001ddb6 0x3bbfc7f0003ffffd 0xc3bbfc7f0003ffff

def z810 : W := mkw 0x17fffffbbb844300 0x017fffffbbb84430 0xc7d7ffffffc0038f 0xfc7d7ffffffc0038

def z811 : W := mkw 0xc84f760b741bbc00 0x3c84f760b741bbc0 0x9663fe03fc1ffc07 0x19663fe03fc1ffc0

def z812 : W := mkw 0x800185540cee16d2 0x4800185540cee16d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z813 : W := mkw 0xcfb089f4cfbbbc00 0x3cfb089f4cfbbbc0 0x71a001f003fffc00 0xc71a001f003fffc0

def z814 : W := mkw 0xc84f760f703b3000 0x2c84f760f703b300 0xa667fe0ffc3fe00f 0x3a667fe0ffc3fe00

def z815 : W := mkw 0x07c1dffbbb800000 0x007c1dffbbb80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z816 : W := mkw 0xd8dfff8bb31f1201 0x6d8dfff8bb31f120 0xc767ff8fffde000f 0xbc767ff8fffde000

def z817 : W := mkw 0x8f6916713c889c34 0x38f6916713c889c3 0x9a8806703c001c71 0x49a8806703c001c7

def z818 : W := mkw 0x07fffffbbb808820 0x007fffffbbb80882 0xdfcfffffffc01c7f 0xfdfcfffffffc01c7

def z819 : W := mkw 0x98d99f81b74cdf81 0xf98d99f81b74cdf8 0xd31007803fc01f81 0x8d31007803fc01f8

def z820 : W := mkw 0xc94f764f743bbc42 0x3c94f764f743bbc4 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z821 : W := mkw 0x400000044473edb4 0x9400000044473edb 0x38380000003ffff0 0x038380000003ffff

def z822 : W := mkw 0x00001ab55ce0edb0 0x100001ab55ce0edb 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z823 : W := mkw 0x02001ab199804120 0x002001ab19980412 0xcfdc3fffffc003fb 0xfcfdc3fffffc003f

def z824 : W := mkw 0x4006720f50332000 0x04006720f5033200 0xa667fe0ffc3fe00f 0x3a667fe0ffc3fe00

def z825 : W := mkw 0x28299fe0000cdb60 0x028299fe0000cdb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z826 : W := mkw 0x017ffffb3a800000 0x0017ffffb3a80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z827 : W := mkw 0x2a29167118889860 0x02a2916711888986 0x9a8806703c001c71 0x49a8806703c001c7

def z828 : W := mkw 0x0000c10c42662280 0x40000c10c4266228 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z829 : W := mkw 0x02067abb99800000 0x002067abb9980000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z830 : W := mkw 0xc7fffffbbb820000 0x2c7fffffbbb82000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z831 : W := mkw 0x0097ed8aa3000000 0x00097ed8aa300000 0xc747ff8fffc0000f 0xbc747ff8fffc0000

def z832 : W := mkw 0x0ffffffbbb991000 0x00ffffffbbb99100 0xc7e7ffffffde000f 0xfc7e7ffffffde000

def z833 : W := mkw 0x003fbfe44460edb4 0x9003fbfe44460edb 0x3f9ffff00021ffff 0xc3f9ffff00021fff

def z834 : W := mkw 0x47c0401fffe22495 0xd47c0401fffe2249 0xc040000fffc00000 0x3c040000fffc0000

def z835 : W := mkw 0x3ffffffbbb95cb60 0x03ffffffbbb95cb6 0xcfdfffffffc1e3ff 0xfcfdfffffffc1e3f

def z836 : W := mkw 0x020008a4c560edb4 0x9020008a4c560edb 0x381800000021fff0 0x0381800000021fff

def z837 : W := mkw 0x3a3fbff1999d1240 0x03a3fbff1999d124 0xc7e7ffffffde000f 0xfc7e7ffffffde000

def z838 : W := mkw 0x129089908bc44395 0xc129089908bc4439 0x4110018003c00380 0x84110018003c0038

def z839 : W := mkw 0x78bee98ec3776381 0xc78bee98ec377638 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z840 : W := mkw 0x02291ef199800000 0x002291ef19980000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z841 : W := mkw 0x783fbfe4447ffff5 0xd783fbfe4447ffff 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z842 : W := mkw 0x3efe3aa3d111e924 0x93efe3aa3d111e92 0x04403803c001e002 0x104403803c001e00

def z843 : W := mkw 0x010089d08bc443d2 0xc010089d08bc443d 0x499801f003c003f0 0xc499801f003c003f

def z844 : W := mkw 0x400000044462edb5 0xd400000044462edb 0x381800000021fff0 0x0381800000021fff

def z845 : W := mkw 0x02405abbb9800000 0x002405abbb980000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z846 : W := mkw 0x0096e98a83110000 0x00096e98a8311000 0x6567f98fc3ffe00e 0xb6567f98fc3ffe00

def z847 : W := mkw 0x010185540eec16d2 0x4010185540eec16d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z848 : W := mkw 0xbffffffbbb9fdb62 0x4bffffffbbb9fdb6 0xffffffffffffffff 0xffffffffffffffff

def z849 : W := mkw 0x86fe3aa7956e16d2 0x486fe3aa7956e16d 0x3c783803c03e1ff2 0x13c783803c03e1ff

def z850 : W := mkw 0x5096e98ec3776381 0xc5096e98ec377638 0x4463f80fc3dfe006 0x34463f80fc3dfe00

def z851 : W := mkw 0x000012044460edb4 0x9000012044460edb 0x3e1c3e000021fffb 0x03e1c3e000021fff

def z852 : W := mkw 0x07b089f19b800000 0x007b089f19b80000 0xc1c001ffffc00000 0xfc1c001ffffc0000

def z853 : W := mkw 0x3efe3ab39991c920 0x03efe3ab39991c92 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z854 : W := mkw 0x00001ab4cde0edb0 0x800001ab4cde0edb 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z855 : W := mkw 0x4006600e42732080 0x44006600e4273208 0x6467f80fc3ffe00e 0x36467f80fc3ffe00

def z856 : W := mkw 0x5006688ec1776381 0xc5006688ec177638 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z857 : W := mkw 0x8a4916113c889c14 0x38a4916113c889c1 0x920006003c001c01 0x0920006003c001c0

def z858 : W := mkw 0x8100401cefe22492 0xc8100401cefe2249 0xc040000fffc00000 0x3c040000fffc0000

def z859 : W := mkw 0x07fe601bbb800000 0x007fe601bbb80000 0xc040000fffc00000 0x3c040000fffc0000

def z860 : W := mkw 0x282fb760001d9a60 0x0282fb760001d9a6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z861 : W := mkw 0x0096e99a8b800000 0x00096e99a8b80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z862 : W := mkw 0x0a0e3aa1d111e924 0x90a0e3aa1d111e92 0x04403803c001e002 0x104403803c001e00

def z863 : W := mkw 0x03005ab9bb800000 0x003005ab9bb80000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z864 : W := mkw 0x00018550088c1240 0x000018550088c124 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z865 : W := mkw 0xc84f760f747bbc94 0xbc84f760f747bbc9 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z866 : W := mkw 0xd1972cd2ed997553 0x8d1972cd2ed99755 0x9ec83e73fc01fc73 0x59ec83e73fc01fc7

def z867 : W := mkw 0xa929c55c2eee16d2 0x4a929c55c2eee16d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z868 : W := mkw 0x1096e98e83774380 0x41096e98e8377438 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z869 : W := mkw 0x02001ab199800000 0x002001ab19980000 0xffdc3fffffe01ffb 0xfffdc3fffffe01ff

def z870 : W := mkw 0x880000044468fdb4 0xb880000044468fdb 0x381800000021fff0 0x0381800000021fff

def z871 : W := mkw 0xf83fbfe4447ffff2 0x7f83fbfe4447ffff 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z872 : W := mkw 0xc047640f743b3400 0x3c047640f743b340 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z873 : W := mkw 0x0200dbb99b800000 0x00200dbb99b80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z874 : W := mkw 0x37fffffbbb8c5360 0x037fffffbbb8c536 0xfffffffffffe1fff 0xffffffffffffe1ff

def z875 : W := mkw 0xd017adc4447f77d3 0xcd017adc4447f77d 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z876 : W := mkw 0x00c0400bb3000000 0x000c0400bb300000 0xc040000fffc00000 0x3c040000fffc0000

def z877 : W := mkw 0x3fc0401bbb9ddb60 0x03fc0401bbb9ddb6 0xf878000ffffffff0 0x3f878000ffffffff

def z878 : W := mkw 0x17fffffbbb9d5340 0x017fffffbbb9d534 0xffffffffffffffff 0xffffffffffffffff

def z879 : W := mkw 0x0296e99b9b800000 0x00296e99b9b80000 0xc547f98fffc0000e 0xbc547f98fffc0000

def z880 : W := mkw 0x07b6fbfb9b800000 0x007b6fbfb9b80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z881 : W := mkw 0x000116055428bc00 0x1000116055428bc0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z882 : W := mkw 0x004f761b38800000 0x0004f761b3880000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z883 : W := mkw 0x32301ab5dde0edb4 0x932301ab5dde0edb 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z884 : W := mkw 0x3ffffffbbb99d960 0x03ffffffbbb99d96 0xdfcfffffffc1fc7f 0xfdfcfffffffc1fc7

def z885 : W := mkw 0x02001ab199c0c9b4 0x802001ab199c0c9b 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z886 : W := mkw 0x07f0dbfbbb800000 0x007f0dbfbbb80000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z887 : W := mkw 0xb93fbfe0201ddb62 0x0b93fbfe0201ddb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z888 : W := mkw 0x894916113c889c12 0x3894916113c889c1 0x920006003c001c01 0x0920006003c001c0

def z889 : W := mkw 0xc84f760f743bbc00 0x3c84f760f743bbc0 0x8463f80ffc1fe006 0x38463f80ffc1fe00

def z890 : W := mkw 0x00ffffebb3000000 0x000ffffebb300000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z891 : W := mkw 0x07fffffbbb860200 0x407fffffbbb86020 0xc7e7ffffffde000f 0xfc7e7ffffffde000

def z892 : W := mkw 0x37b09bf19b84cb60 0x037b09bf19b84cb6 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z893 : W := mkw 0x5096e98a83174301 0x45096e98a8317430 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z894 : W := mkw 0x884f36057439bc00 0x3884f36057439bc0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z895 : W := mkw 0x00018540000cdb60 0x000018540000cdb6 0x3bbfc7f0003ffffd 0xc3bbfc7f0003ffff

def z896 : W := mkw 0xc8000004447bbc94 0xbc8000004447bbc9 0x30200000003ffc00 0x030200000003ffc0

def z897 : W := mkw 0x5016e98ec1776380 0x85016e98ec177638 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z898 : W := mkw 0x5096e98ec3376300 0x05096e98ec337630 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z899 : W := mkw 0x10018540001d5340 0x010018540001d534 0x3bbfc7f0003ffffd 0xc3bbfc7f0003ffff

def z900 : W := mkw 0xc846600f743bbc00 0x3c846600f743bbc0 0xb467f80ffc3ffc0e 0x3b467f80ffc3ffc0

def z901 : W := mkw 0x0140401b3a800000 0x00140401b3a80000 0xc040000fffc00000 0x3c040000fffc0000

def z902 : W := mkw 0x109089908bc44391 0xc109089908bc4439 0x499801f003c003f0 0xc499801f003c003f

def z903 : W := mkw 0x103fbfe00015cb20 0x0103fbfe00015cb2 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z904 : W := mkw 0xca4f762f743bbc24 0x3ca4f762f743bbc2 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z905 : W := mkw 0xc8000004447bbc81 0xfc8000004447bbc8 0x30200000003ffc00 0x030200000003ffc0

def z906 : W := mkw 0x5096e10e4677efb5 0xd5096e10e4677efb 0x383bc000003ffff4 0x0383bc000003ffff

def z907 : W := mkw 0x0280401b9b800000 0x00280401b9b80000 0xc040000fffc00000 0x3c040000fffc0000

def z908 : W := mkw 0xfdffe54a221f1240 0x2fdffe54a221f124 0x0023c000001e0004 0x00023c000001e000

def z909 : W := mkw 0x17fffffbbb804101 0x817fffffbbb80410 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z910 : W := mkw 0x280000044468fdf4 0x9280000044468fdf 0x381800000021fff0 0x0381800000021fff

def z911 : W := mkw 0x3a3e3aa19111c920 0x03a3e3aa19111c92 0x04403803c001e002 0x104403803c001e00

def z912 : W := mkw 0x083fbfe0001d9a40 0x0083fbfe0001d9a4 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z913 : W := mkw 0xd0000004447f7781 0xcd0000004447f778 0x30300000003fff80 0x030300000003fff8

def z914 : W := mkw 0x07c048bbbb800000 0x007c048bbbb80000 0xc1c001ffffc00000 0xfc1c001ffffc0000

def z915 : W := mkw 0x884f760b34199c00 0x3884f760b34199c0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z916 : W := mkw 0x07401ab1b9800000 0x007401ab1b980000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z917 : W := mkw 0x3fbfbff19b9ddb60 0x03fbfbff19b9ddb6 0xffffffffffffffff 0xffffffffffffffff

def z918 : W := mkw 0xcdcf760f763bbc00 0x3cdcf760f763bbc0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z919 : W := mkw 0x05ffe54e6660edb4 0x905ffe54e6660edb 0x381bc0000021fff4 0x0381bc0000021fff

def z920 : W := mkw 0x87fffffbbb820002 0x487fffffbbb82000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z921 : W := mkw 0x57d6e11bbb970201 0x457d6e11bbb97020 0xc063c00fffde0004 0x3c063c00fffde000

def z922 : W := mkw 0x8301dfe9f30efb66 0xd8301dfe9f30efb6 0x0463f803c01fe006 0x10463f803c01fe00

def z923 : W := mkw 0xc340401fffe22496 0xfc340401fffe2249 0xc040000fffc00000 0x3c040000fffc0000

def z924 : W := mkw 0xd096e98ec7776793 0xcd096e98ec777679 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z925 : W := mkw 0x000012155ce0edb4 0x9000012155ce0edb 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z926 : W := mkw 0x404f760f7433ac00 0x1404f760f7433ac0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z927 : W := mkw 0x3ffffffbbb9d5340 0x03ffffffbbb9d534 0xe7f7ffffffffe38f 0xfe7f7ffffffffe38

def z928 : W := mkw 0x4096e98ec3732081 0xc4096e98ec373208 0x6567f98fc3ffe00e 0xb6567f98fc3ffe00

def z929 : W := mkw 0xc100401c6ee22493 0xcc100401c6ee2249 0xc000000c3fc00000 0x2c000000c3fc0000

def z930 : W := mkw 0x03004019bb800000 0x003004019bb80000 0xc040000fffc00000 0x3c040000fffc0000

def z931 : W := mkw 0x383fbfe0811ddb60 0x0383fbfe0811ddb6 0x7fffffffc3ffffff 0xf7fffffffc3fffff

def z932 : W := mkw 0xaa6916713c889c74 0x3aa6916713c889c7 0x9a8806703c001c71 0x49a8806703c001c7

def z933 : W := mkw 0xc00000044462edb4 0xbc00000044462edb 0x381800000021fff0 0x0381800000021fff

def z934 : W := mkw 0x07ffe55bbb800000 0x007ffe55bbb80000 0xc3c7c7ffffc0000d 0xfc3c7c7ffffc0000

def z935 : W := mkw 0x5000000444776791 0xc500000044477679 0x38380000003ffff0 0x038380000003ffff

def z936 : W := mkw 0x003fbfe0000cdb60 0x0003fbfe0000cdb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z937 : W := mkw 0x02bffffb9b800000 0x002bffffb9b80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z938 : W := mkw 0xaf6916713c889c60 0x3af6916713c889c6 0x9a8806703c001c71 0x49a8806703c001c7

def z939 : W := mkw 0x4086600ec3332000 0x04086600ec333200 0x6467f80fc3ffe00e 0x36467f80fc3ffe00

def z940 : W := mkw 0x38bfbfe0831ddb60 0x038bfbfe0831ddb6 0x7fbffff003ffffff 0xc7fbffff003fffff

def z941 : W := mkw 0xc2c0401fffe22495 0xfc2c0401fffe2249 0xc040000fffc00000 0x3c040000fffc0000

def z942 : W := mkw 0x303089e44464eff4 0x9303089e44464eff 0x399801f00021fff0 0xc399801f00021fff

def z943 : W := mkw 0x80019fe4446efff6 0xd80019fe4446efff 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z944 : W := mkw 0x37f0c9fbbb844360 0x037f0c9fbbb84436 0xc9d801ffffc003f0 0xfc9d801ffffc003f

def z945 : W := mkw 0x38bfbfe2811ddb60 0x038bfbfe2811ddb6 0x3ffffff3c03fffff 0xd3ffffff3c03ffff

def z946 : W := mkw 0x7efe3aa3d111e920 0x37efe3aa3d111e92 0x04403803c001e002 0x104403803c001e00

def z947 : W := mkw 0x7ffffffbbb9f1241 0x47ffffffbbb9f124 0xc7e7ffffffde000f 0xfc7e7ffffffde000

def z948 : W := mkw 0x3ffffffbbb9ddb60 0x03ffffffbbb9ddb6 0xc7e7ffffffdfe00f 0xfc7e7ffffffdfe00

def z949 : W := mkw 0x3e7fbfe1101ddb60 0x03e7fbfe1101ddb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z950 : W := mkw 0x06b01ab199800000 0x006b01ab19980000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z951 : W := mkw 0x37fffffbbb840240 0x037fffffbbb84024 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z952 : W := mkw 0xc000000444622494 0xbc00000044462249 0x0000000000000000 0x0000000000000000

def z953 : W := mkw 0x8100401c6ee22496 0xd8100401c6ee2249 0xc000000c3fc00000 0x2c000000c3fc0000

def z954 : W := mkw 0x3dbfbfe0021ddb60 0x03dbfbfe0021ddb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z955 : W := mkw 0x380fb740001ddb60 0x0380fb740001ddb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z956 : W := mkw 0x07fffffbbb881040 0x007fffffbbb88104 0xdfcfffffffc01c7f 0xfdfcfffffffc01c7

def z957 : W := mkw 0x8101c5582a8e1242 0x48101c5582a8e124 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z958 : W := mkw 0x0200089199800000 0x0020008919980000 0xc544398fffc0000a 0xbc544398fffc0000

def z959 : W := mkw 0xc0000004446e36d2 0x7c0000004446e36d 0x38380000003e1ff0 0x038380000003e1ff

def z960 : W := mkw 0x5096a986c1756381 0x85096a986c175638 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z961 : W := mkw 0x37b089f08bc443e1 0xc37b089f08bc443e 0x499801f003c003f0 0xc499801f003c003f

def z962 : W := mkw 0xc101c55e6eee36d2 0x4c101c55e6eee36d 0xfbffc7fffffe1ffd 0xffbffc7fffffe1ff

def z963 : W := mkw 0x7efe3aa3d111e921 0x87efe3aa3d111e92 0x04403803c001e002 0x104403803c001e00

def z964 : W := mkw 0x121089b089c443b4 0x8121089b089c443b 0x499801f003c003f0 0xc499801f003c003f

def z965 : W := mkw 0x8a4916313c889c00 0x38a4916313c889c0 0x928006703c001c01 0x4928006703c001c0

def z966 : W := mkw 0x020008b089804120 0x0020008b08980412 0x499801f003c003f0 0xc499801f003c003f

def z967 : W := mkw 0x07c05abbbb80c920 0x007c05abbbb80c92 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z968 : W := mkw 0xc84f640e643b3400 0x2c84f640e643b340 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z969 : W := mkw 0xa96916713c889c72 0x3a96916713c889c7 0x9a8806703c001c71 0x49a8806703c001c7

def z970 : W := mkw 0x02001ab19980c920 0x002001ab19980c92 0xc7c43fffffc1e00b 0xfc7c43fffffc1e00

def z971 : W := mkw 0x484f760b7019b800 0x3484f760b7019b80 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z972 : W := mkw 0x17b089f08b844300 0x017b089f08b84430 0x419001f003c00380 0xc419001f003c0038

def z973 : W := mkw 0xc101c55c6eee36d3 0xcc101c55c6eee36d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z974 : W := mkw 0x020f3eb199800000 0x0020f3eb19980000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z975 : W := mkw 0x06c0001399800000 0x006c000139980000 0xc040000fffc00000 0x3c040000fffc0000

def z976 : W := mkw 0x02001ab5d9e0e9a0 0x802001ab5d9e0e9a 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z977 : W := mkw 0x020116711c889c74 0x1020116711c889c7 0x9a8806703c001c71 0x49a8806703c001c7

def z978 : W := mkw 0xc1c0401fffe22493 0xfc1c0401fffe2249 0xc040000fffc00000 0x3c040000fffc0000

def z979 : W := mkw 0x0007a540001d1240 0x00007a540001d124 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z980 : W := mkw 0x0000488cc1626180 0x80000488cc162618 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z981 : W := mkw 0x37fffffbbb804120 0x037fffffbbb80412 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z982 : W := mkw 0x4200401fdde22494 0x94200401fdde2249 0xc040000fffc00000 0x3c040000fffc0000

def z983 : W := mkw 0xd096e98ec7776781 0xfd096e98ec777678 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z984 : W := mkw 0x17fffffbbb914100 0x017fffffbbb91410 0xc7c7ffffffc1e00f 0xfc7c7ffffffc1e00

def z985 : W := mkw 0x5096e10e42772281 0x45096e10e4277228 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z986 : W := mkw 0x3ffffffbbb9d9a40 0x03ffffffbbb9d9a4 0xf7e7fffffffffc0f 0xff7e7fffffffffc0

def z987 : W := mkw 0x37b089f08bc443f2 0x437b089f08bc443f 0x499801f003c003f0 0xc499801f003c003f

def z988 : W := mkw 0x87fffffbbb881042 0x087fffffbbb88104 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z989 : W := mkw 0x0000001008800000 0x0000000100880000 0xfb9c07fc3fe01ff9 0xefb9c07fc3fe01ff

def z990 : W := mkw 0x0200001199800000 0x0020000119980000 0xc3c407ffffc00009 0xfc3c407ffffc0000

def z991 : W := mkw 0xd8dfe50e667fff81 0xfd8dfe50e667fff8 0x3033c000003fff84 0x03033c000003fff8

def z992 : W := mkw 0x07c0489bbb800000 0x007c0489bbb80000 0xc544398fffc0000a 0xbc544398fffc0000

def z993 : W := mkw 0x8b4916713c889c76 0x38b4916713c889c7 0x9a8806703c001c71 0x49a8806703c001c7

def z994 : W := mkw 0x02491eb1b9800000 0x002491eb1b980000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z995 : W := mkw 0x7abe3aa3d111e925 0x97abe3aa3d111e92 0x04403803c001e002 0x104403803c001e00

def z996 : W := mkw 0x38299760001ddb60 0x038299760001ddb6 0x3bbfc7f0003ffffd 0xc3bbfc7f0003ffff

def z997 : W := mkw 0xc7c0401fffe22492 0x7c7c0401fffe2249 0xc040000fffc00000 0x3c040000fffc0000

def z998 : W := mkw 0x323089f089844360 0x0323089f08984436 0x499801f003c003f0 0xc499801f003c003f

def z999 : W := mkw 0x078000119b800000 0x0078000119b80000 0xc040000fffc00000 0x3c040000fffc0000

def z1000 : W := mkw 0x500000044471edb5 0x9500000044471edb 0x381800000021fff0 0x0381800000021fff

def z1001 : W := mkw 0x820116313c889c34 0x1820116313c889c3 0x9a8806703c001c71 0x49a8806703c001c7

def z1002 : W := mkw 0x07ff3ef3b9800000 0x007ff3ef3b980000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z1003 : W := mkw 0x0001c55c0eee16d0 0x40001c55c0eee16d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z1004 : W := mkw 0x1296fbbb9b95cb20 0x01296fbbb9b95cb2 0xffffffffffffffff 0xffffffffffffffff

def z1005 : W := mkw 0x06ffbff399800000 0x006ffbff39980000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1006 : W := mkw 0x2f691ef1b988d960 0x02f691ef1b988d96 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z1007 : W := mkw 0xb83fbfe4447ffff6 0xdb83fbfe4447ffff 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1008 : W := mkw 0x0196e99aab800000 0x00196e99aab80000 0xc547f98fffc0000e 0xbc547f98fffc0000

def z1009 : W := mkw 0x06681ab199800000 0x006681ab19980000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z1010 : W := mkw 0x02001ab199800000 0x002001ab19980000 0xc440380fffc00002 0x3c440380fffc0000

def z1011 : W := mkw 0xc84f640f743b3400 0x3c84f640f743b340 0xa467f80ffc3fe00e 0x3a467f80ffc3fe00

def z1012 : W := mkw 0xd5ffe54a221f1243 0x4d5ffe54a221f124 0x0023c000001e0004 0x00023c000001e000

def z1013 : W := mkw 0x02001ab199808800 0x002001ab19980880 0xf7c43fffffe1fc0b 0xff7c43fffffe1fc0

def z1014 : W := mkw 0x50b6e9eec3776381 0xc50b6e9eec377638 0x65f7f9ffc3ffe38e 0xf65f7f9ffc3ffe38

def z1015 : W := mkw 0x00062884c1716180 0x800062884c171618 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z1016 : W := mkw 0x084f760f7439bc00 0x1084f760f7439bc0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1017 : W := mkw 0x000000144ce02490 0x0000000144ce0249 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z1018 : W := mkw 0x181fbfc0001ddb40 0x0181fbfc0001ddb4 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1019 : W := mkw 0x8001c55c2cee16d0 0x08001c55c2cee16d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z1020 : W := mkw 0x00008984c1646380 0x800008984c164638 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z1021 : W := mkw 0x07bfbff19b800000 0x007bfbff19b80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1022 : W := mkw 0x07fefbfbbb800000 0x007fefbfbbb80000 0xc5c039ffffc00002 0xfc5c039ffffc0000

def z1023 : W := mkw 0x4046600f70332000 0x04046600f7033200 0xa467f80ffc3fe00e 0x3a467f80ffc3fe00

def z1024 : W := mkw 0x0a0916311c889c34 0x10a0916311c889c3 0x9a8806703c001c71 0x49a8806703c001c7

def z1025 : W := mkw 0x020012255460edb4 0x9020012255460edb 0x381800000021fff0 0x0381800000021fff

def z1026 : W := mkw 0x0000000444602494 0x9000000044460249 0x3818000000201ff0 0x03818000000201ff

def z1027 : W := mkw 0x38bfbfe0021ddb61 0x438bfbfe0021ddb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1028 : W := mkw 0x07d6fbbbbb800000 0x007d6fbbbbb80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1029 : W := mkw 0x06fe3ab399800000 0x006fe3ab39980000 0xc440380fffc00002 0x3c440380fffc0000

def z1030 : W := mkw 0xc041560f742abc00 0x3c041560f742abc0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1031 : W := mkw 0x0101d7593a800000 0x00101d7593a80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1032 : W := mkw 0x0101c55c2aee12c0 0x40101c55c2aee12c 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z1033 : W := mkw 0x0101c5582acc12d2 0x40101c5582acc12d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z1034 : W := mkw 0x07d0c99bbb800000 0x007d0c99bbb80000 0xc140018fffc00000 0xbc140018fffc0000

def z1035 : W := mkw 0x4006e98ec3776380 0xc4006e98ec377638 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z1036 : W := mkw 0x484e720f5433ac00 0x3484e720f5433ac0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1037 : W := mkw 0x0200123199800000 0x0020012319980000 0xc2c0067fffc00001 0x7c2c0067fffc0000

def z1038 : W := mkw 0x07f99ff1bb800000 0x007f99ff1bb80000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z1039 : W := mkw 0x07c0c11bbb800000 0x007c0c11bbb80000 0xc147c18fffc0000c 0xbc147c18fffc0000

def z1040 : W := mkw 0x32309bf199844360 0x032309bf19984436 0xcfdc3fffffc003fb 0xfcfdc3fffffc003f

def z1041 : W := mkw 0x78000004447ffff5 0xd78000004447ffff 0x38380000003ffff0 0x038380000003ffff

def z1042 : W := mkw 0x5086600ec3776381 0xc5086600ec377638 0x6477f80fc3ffe38e 0x36477f80fc3ffe38

def z1043 : W := mkw 0x0180401aab800000 0x00180401aab80000 0xc040000fffc00000 0x3c040000fffc0000

def z1044 : W := mkw 0x1096e98a83554381 0xc1096e98a8355438 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z1045 : W := mkw 0x07e8523bbb800000 0x007e8523bbb80000 0xc040000fffc00000 0x3c040000fffc0000

def z1046 : W := mkw 0x0000000444606594 0x9000000044460659 0x201000000021e380 0x0201000000021e38

def z1047 : W := mkw 0xc807640e643bbc00 0x3c807640e643bbc0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1048 : W := mkw 0x876916713c889c76 0x1876916713c889c7 0x9a8806703c001c71 0x49a8806703c001c7

def z1049 : W := mkw 0x023e3ab199800000 0x0023e3ab19980000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z1050 : W := mkw 0x020089b08bc443b4 0xc020089b08bc443b 0x499801f003c003f0 0xc499801f003c003f

def z1051 : W := mkw 0x07fffffbbb800000 0x007fffffbbb80000 0xffdfffffffe01fff 0xfffdfffffffe01ff

def z1052 : W := mkw 0x02001ab199808820 0x002001ab19980882 0xdfcc3fffffc01c7b 0xfdfcc3fffffc01c7

def z1053 : W := mkw 0x0181c55aab800000 0x00181c55aab80000 0xc3c7c7ffffc0000d 0xfc3c7c7ffffc0000

def z1054 : W := mkw 0xc806720f543bbc00 0x3c806720f543bbc0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1055 : W := mkw 0x8101c55c2eae1640 0x08101c55c2eae164 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z1056 : W := mkw 0x38bfbfe0811ddb61 0x838bfbfe0811ddb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1057 : W := mkw 0x07e95efbbb800000 0x007e95efbbb80000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z1058 : W := mkw 0x3a7ffffbb99ddb60 0x03a7ffffbb99ddb6 0xffffffffffffffff 0xffffffffffffffff

def z1059 : W := mkw 0x000008844460edb4 0x9000008844460edb 0x3d1c39800021fffa 0x83d1c39800021fff

def z1060 : W := mkw 0x8101c5582ece16d2 0x48101c5582ece16d 0xdbbbc7f03fde1ff5 0xcdbbbc7f03fde1ff

def z1061 : W := mkw 0xc8000004447ffff6 0xfc8000004447ffff 0x38380000003ffff0 0x038380000003ffff

def z1062 : W := mkw 0x82001ab5dde2edb6 0xd82001ab5dde2edb 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z1063 : W := mkw 0x179089908bc44381 0xc179089908bc4438 0x4110018003c00380 0x84110018003c0038

def z1064 : W := mkw 0x1ffffffbbb9ddb00 0x01ffffffbbb9ddb0 0xf7f7ffffffffff8f 0xff7f7ffffffffff8

def z1065 : W := mkw 0x39bffffaab9ddb60 0x039bffffaab9ddb6 0xffffffffffffffff 0xffffffffffffffff

def z1066 : W := mkw 0x37fffffbbb954360 0x037fffffbbb95436 0xefffffffffffe3ff 0xfefffffffffffe3f

def z1067 : W := mkw 0x07c0523bbb800000 0x007c0523bbb80000 0xc2c0067fffc00001 0x7c2c0067fffc0000

def z1068 : W := mkw 0xc2001ab5dde2edb4 0xbc2001ab5dde2edb 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z1069 : W := mkw 0x55b6e9cec3776381 0xc55b6e9cec377638 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z1070 : W := mkw 0xb131c55c2eee16d2 0x4b131c55c2eee16d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z1071 : W := mkw 0x02001aa19100c920 0x002001aa19100c92 0x04403803c001e002 0x104403803c001e00

def z1072 : W := mkw 0x17fffffbbb840201 0x417fffffbbb84020 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1073 : W := mkw 0x02001ab59de0cdb0 0x002001ab59de0cdb 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z1074 : W := mkw 0x080000044479fdb4 0x9080000044479fdb 0x38380000003ffff0 0x038380000003ffff

def z1075 : W := mkw 0x0a481ab5dde0edb4 0xb0a481ab5dde0edb 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z1076 : W := mkw 0xc0000004447f36d2 0x4c0000004447f36d 0x38380000003ffff0 0x038380000003ffff

def z1077 : W := mkw 0x0000089089800000 0x0000008908980000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z1078 : W := mkw 0x5096e98ec3776381 0xc5096e98ec377638 0x7fffffffc3ffffff 0xf7fffffffc3fffff

def z1079 : W := mkw 0x07c0c15bbb800000 0x007c0c15bbb80000 0xc1c001ffffc00000 0xfc1c001ffffc0000

def z1080 : W := mkw 0x85b1c55c2eee16d2 0x485b1c55c2eee16d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z1081 : W := mkw 0xce6f762f743bbc00 0x3ce6f762f743bbc0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1082 : W := mkw 0x004f760b30110000 0x0004f760b3011000 0xa667fe0ffc3fe00f 0x3a667fe0ffc3fe00

def z1083 : W := mkw 0xccff760f743bbc00 0x3ccff760f743bbc0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1084 : W := mkw 0x0000401c0ce20490 0x00000401c0ce2049 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z1085 : W := mkw 0x3fffe55bbb9d1240 0x03fffe55bbb9d124 0xc063c00fffde0004 0x3c063c00fffde000

def z1086 : W := mkw 0x2f6916713c889c74 0x12f6916713c889c7 0x9a8806703c001c71 0x49a8806703c001c7

def z1087 : W := mkw 0x07fffffbbb80c920 0x007fffffbbb80c92 0xc7c7ffffffc1e00f 0xfc7c7ffffffc1e00

def z1088 : W := mkw 0x8301dff9bb8e1242 0x48301dff9bb8e124 0xc7e7ffffffde000f 0xfc7e7ffffffde000

def z1089 : W := mkw 0x004f7e8bb1000000 0x0004f7e8bb100000 0xc747ff8fffc0000f 0xbc747ff8fffc0000

def z1090 : W := mkw 0x4007640e60332000 0x04007640e6033200 0xa667fe0ffc3fe00f 0x3a667fe0ffc3fe00

def z1091 : W := mkw 0xf87f760f743bbc00 0x3f87f760f743bbc0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1092 : W := mkw 0x00000004446065b4 0x900000004446065b 0x08180000000003f0 0x008180000000003f

def z1093 : W := mkw 0x000000044460edb4 0x9000000044460edb 0x3b9c07f00021fff9 0xc3b9c07f00021fff

def z1094 : W := mkw 0xc107e54a221f1242 0x4c107e54a221f124 0x0023c000001e0004 0x00023c000001e000

def z1095 : W := mkw 0x282916644468fdf4 0x9282916644468fdf 0x3a9806700021fff1 0x43a9806700021fff

def z1096 : W := mkw 0x07fefbbbbb800000 0x007fefbbbbb80000 0xc547f98fffc0000e 0xbc547f98fffc0000

def z1097 : W := mkw 0x387fbfe3101ddb60 0x0387fbfe3101ddb6 0x3ffffff3c03fffff 0xd3ffffff3c03ffff

def z1098 : W := mkw 0x07fffffbbb840240 0x007fffffbbb84024 0xcfdfffffffc003ff 0xfcfdfffffffc003f

def z1099 : W := mkw 0x02dfffbbbb800000 0x002dfffbbbb80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1100 : W := mkw 0x0000120110008800 0x0000012011000880 0xb6443e0ffc21fc0b 0x3b6443e0ffc21fc0

def z1101 : W := mkw 0xc000000444622492 0x7c00000044462249 0x0000000000000000 0x0000000000000000

def z1102 : W := mkw 0xf070c9ef74266760 0x3f070c9ef7426676 0x89d801fffc0003f0 0xf89d801fffc0003f

def z1103 : W := mkw 0x480000044471edb4 0xb480000044471edb 0x381800000021fff0 0x0381800000021fff

def z1104 : W := mkw 0xcd6f764f743bbc00 0x3cd6f764f743bbc0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1105 : W := mkw 0x07f9dffbbb800000 0x007f9dffbbb80000 0xc3c007ffffc00001 0xfc3c007ffffc0000

def z1106 : W := mkw 0x810116513c889c52 0x1810116513c889c5 0x9a8806703c001c71 0x49a8806703c001c7

def z1107 : W := mkw 0x484f36075439bc00 0x3484f36075439bc0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1108 : W := mkw 0x397ffffb3a9ddb60 0x0397ffffb3a9ddb6 0xffffffffffffffff 0xffffffffffffffff

def z1109 : W := mkw 0x2ffffffbbb88d960 0x02ffffffbbb88d96 0xffdfffffffe1ffff 0xfffdfffffffe1fff

def z1110 : W := mkw 0x17fffffbbb950200 0x017fffffbbb95020 0xc7e7ffffffde000f 0xfc7e7ffffffde000

def z1111 : W := mkw 0x00001aa44460edb4 0x900001aa44460edb 0x3c1838000021fff2 0x03c1838000021fff

def z1112 : W := mkw 0xc801560d743bbc00 0x3c801560d743bbc0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1113 : W := mkw 0x3036bbe00015cb60 0x03036bbe00015cb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1114 : W := mkw 0xc80fb744447fbed2 0x7c80fb744447fbed 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1115 : W := mkw 0x8001440c642a3400 0x08001440c642a340 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1116 : W := mkw 0x01dfffdbbb800000 0x001dfffdbbb80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1117 : W := mkw 0x5096e98ec3372201 0x45096e98ec337220 0x6567f98fc3ffe00e 0xb6567f98fc3ffe00

def z1118 : W := mkw 0x07fffffbbb804120 0x007fffffbbb80412 0xcfdfffffffc003ff 0xfcfdfffffffc003f

def z1119 : W := mkw 0x0a0f3eb199999800 0x00a0f3eb19999980 0xf7e7fffffffffc0f 0xff7e7fffffffffc0

def z1120 : W := mkw 0x07fffffbbb808800 0x007fffffbbb80880 0xf7c7ffffffe1fc0f 0xff7c7ffffffe1fc0

def z1121 : W := mkw 0x8100401d7ee22492 0x58100401d7ee2249 0xc040000fffc00000 0x3c040000fffc0000

def z1122 : W := mkw 0x3a3fbfe1911ddb60 0x03a3fbfe1911ddb6 0x3ffffff3c03fffff 0xd3ffffff3c03ffff

def z1123 : W := mkw 0x393fbfe0021ddb62 0x4393fbfe0021ddb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1124 : W := mkw 0x06b01ab5dde0edb4 0x906b01ab5dde0edb 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z1125 : W := mkw 0x000081140ce40690 0x0000081140ce4069 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z1126 : W := mkw 0xca4f7ebbb99b1000 0x2ca4f7ebbb99b100 0xc7e7ffffffde000f 0xfc7e7ffffffde000

def z1127 : W := mkw 0xc84f764f743bbc40 0x3c84f764f743bbc4 0xbeeffe7ffc3ffc7f 0x7beeffe7ffc3ffc7

def z1128 : W := mkw 0x03009bf19b800000 0x003009bf19b80000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z1129 : W := mkw 0x4efe3aa3d111e924 0xb4efe3aa3d111e92 0x04403803c001e002 0x104403803c001e00

def z1130 : W := mkw 0xc100401e6ee22492 0x4c100401e6ee2249 0xc040000fffc00000 0x3c040000fffc0000

def z1131 : W := mkw 0x8101c54c266e16d2 0x48101c54c266e16d 0x0023c000001e0004 0x00023c000001e000

def z1132 : W := mkw 0xc84f762f743bbc20 0x3c84f762f743bbc2 0xbeeffe7ffc3ffc7f 0x7beeffe7ffc3ffc7

def z1133 : W := mkw 0x06681ab5dde0edb4 0x906681ab5dde0edb 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z1134 : W := mkw 0x02000895dde06594 0x902000895dde0659 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z1135 : W := mkw 0x07f6e9fbbb800000 0x007f6e9fbbb80000 0xc5c7f9ffffc0000e 0xfc5c7f9ffffc0000

def z1136 : W := mkw 0x00063aa00011c920 0x000063aa00011c92 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1137 : W := mkw 0x3b3ffff9bb9ddb60 0x03b3ffff9bb9ddb6 0xffffffffffffffff 0xffffffffffffffff

def z1138 : W := mkw 0x004ff70b32000000 0x0004ff70b3200000 0xc747ff8fffc0000f 0xbc747ff8fffc0000

def z1139 : W := mkw 0x1017bfe0001ddb60 0x01017bfe0001ddb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1140 : W := mkw 0xc101c55c6eee36d2 0x7c101c55c6eee36d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z1141 : W := mkw 0x02015eb9b9800000 0x002015eb9b980000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1142 : W := mkw 0x07c0521bbb800000 0x007c0521bbb80000 0xc6443e0fffc0000b 0x3c6443e0fffc0000

def z1143 : W := mkw 0xca4f7ebffdbbfd20 0x3ca4f7ebffdbbfd2 0xffffffffffffffff 0xffffffffffffffff

def z1144 : W := mkw 0x804f760f742abc00 0x1804f760f742abc0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1145 : W := mkw 0x5096688ec1736181 0x85096688ec173618 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z1146 : W := mkw 0x000012244460edb4 0x9000012244460edb 0x3a9806700021fff1 0x43a9806700021fff

def z1147 : W := mkw 0x9191c55c2eee16d3 0x49191c55c2eee16d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z1148 : W := mkw 0x020008b199800000 0x0020008b19980000 0xc1c001ffffc00000 0xfc1c001ffffc0000

def z1149 : W := mkw 0x00009ba00004cb20 0x000009ba00004cb2 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1150 : W := mkw 0x8849560d742abc00 0x38849560d742abc0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1151 : W := mkw 0x119089d08bc44381 0xc119089d08bc4438 0x419001f003c00380 0xc419001f003c0038

def z1152 : W := mkw 0x0ffffffbbb889800 0x00ffffffbbb88980 0xd7c7ffffffc01c0f 0xfd7c7ffffffc01c0

def z1153 : W := mkw 0x02001ab19d80cd34 0x102001ab19d80cd3 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z1154 : W := mkw 0x1197eddaab9d5340 0x01197eddaab9d534 0xffffffffffffffff 0xffffffffffffffff

def z1155 : W := mkw 0x27fffffbbb800060 0x027fffffbbb80006 0xcfcfffffffc0007f 0xfcfcfffffffc0007

def z1156 : W := mkw 0x103fbfe0001d5340 0x0103fbfe0001d534 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1157 : W := mkw 0xc94ff75b3a9f1242 0x6c94ff75b3a9f124 0xc7e7ffffffde000f 0xfc7e7ffffffde000

def z1158 : W := mkw 0x884916113c889c10 0x3884916113c889c1 0x9a8806703c001c71 0x49a8806703c001c7

def z1159 : W := mkw 0x07fffffbbb800000 0x007fffffbbb80000 0xc443f80fffc00006 0x3c443f80fffc0000

def z1160 : W := mkw 0x5016bba44477efb5 0xd5016bba44477efb 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1161 : W := mkw 0x5096e10e42772281 0xc5096e10e4277228 0x0023c000001e0004 0x00023c000001e000

def z1162 : W := mkw 0x02001ab1d980e924 0x902001ab1d980e92 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z1163 : W := mkw 0x8101445c2cea14d2 0x08101445c2cea14d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z1164 : W := mkw 0x57fffffbbb910001 0x057fffffbbb91000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1165 : W := mkw 0x5096e9aec37763a1 0xc5096e9aec37763a 0x6dfff9ffc3ffe3fe 0xf6dfff9ffc3ffe3f

def z1166 : W := mkw 0x1016a98000154300 0x01016a9800015430 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1167 : W := mkw 0x383fb740001d9a40 0x0383fb740001d9a4 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1168 : W := mkw 0x18dfff8bb31ddb00 0x018dfff8bb31ddb0 0xf777ff8fffffff8f 0xbf777ff8fffffff8

def z1169 : W := mkw 0x07fffffbbb804124 0x807fffffbbb80412 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1170 : W := mkw 0x5196e9cec37763c3 0xc5196e9cec37763c 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z1171 : W := mkw 0xc84f760f747bbc81 0xfc84f760f747bbc8 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1172 : W := mkw 0x17b089f08bc443d3 0xc17b089f08bc443d 0x499801f003c003f0 0xc499801f003c003f

def z1173 : W := mkw 0xd0d6e98ee3776381 0xed0d6e98ee377638 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z1174 : W := mkw 0xd8000004447fffd3 0xfd8000004447fffd 0x38380000003ffff0 0x038380000003ffff

def z1175 : W := mkw 0xf8000004447fffe1 0xff8000004447fffe 0x38380000003ffff0 0x038380000003ffff

def z1176 : W := mkw 0x38ffffebb31ddb60 0x038ffffebb31ddb6 0xffffffffffffffff 0xffffffffffffffff

def z1177 : W := mkw 0x8001c54c266e16c0 0x48001c54c266e16c 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z1178 : W := mkw 0x12901ab5dde0edb5 0x912901ab5dde0edb 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z1179 : W := mkw 0x07b1dff9bb800000 0x007b1dff9bb80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1180 : W := mkw 0xc86f766f743bbc00 0x3c86f766f743bbc0 0xb6e7fe7ffc3ffc0f 0x7b6e7fe7ffc3ffc0

def z1181 : W := mkw 0x00018544446cfff4 0x900018544446cfff 0x3bbfc7f0003ffffd 0xc3bbfc7f0003ffff

def z1182 : W := mkw 0x000000044460ac90 0x1000000044460ac9 0x381800000021fff0 0x0381800000021fff

def z1183 : W := mkw 0x07fffffbbb808824 0x107fffffbbb80882 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1184 : W := mkw 0x300000044464eff4 0x9300000044464eff 0x381800000021fff0 0x0381800000021fff

def z1185 : W := mkw 0x07cf7ebbbb800000 0x007cf7ebbbb80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1186 : W := mkw 0x484f760f703bb800 0x0484f760f703bb80 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1187 : W := mkw 0x01bffffaab800000 0x001bffffaab80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1188 : W := mkw 0x014f761b3a800000 0x0014f761b3a80000 0xc647fe0fffc0000f 0x3c647fe0fffc0000

def z1189 : W := mkw 0x42001ab5dde2edb5 0xd42001ab5dde2edb 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z1190 : W := mkw 0x383f3ea00019d920 0x0383f3ea00019d92 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1191 : W := mkw 0x07dfff9bbb800000 0x007dfff9bbb80000 0xc747ff8fffc0000f 0xbc747ff8fffc0000

def z1192 : W := mkw 0x5096e98ec3336101 0x85096e98ec333610 0x6567f98fc3ffe00e 0xb6567f98fc3ffe00

def z1193 : W := mkw 0xcffffffbbb9b9800 0x2cffffffbbb9b980 0xf7e7fffffffffc0f 0xff7e7fffffffffc0

def z1194 : W := mkw 0xd000000444776781 0xfd00000044477678 0x20300000003fe380 0x020300000003fe38

def z1195 : W := mkw 0xc84f760b701bb800 0x3c84f760b701bb80 0x8667fe0ffc1fe00f 0x38667fe0ffc1fe00

def z1196 : W := mkw 0x07c1c55bbb800000 0x007c1c55bbb80000 0xc043c00fffc00004 0x3c043c00fffc0000

def z1197 : W := mkw 0x07f1cdfbbb800000 0x007f1cdfbbb80000 0xc3c7c7ffffc0000d 0xfc3c7c7ffffc0000

def z1198 : W := mkw 0x07e9d77bbb800000 0x007e9d77bbb80000 0xc3c7c7ffffc0000d 0xfc3c7c7ffffc0000

def z1199 : W := mkw 0xc8cf760f763bbc01 0x7c8cf760f763bbc0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1200 : W := mkw 0x0a4f7ebbb999d920 0x00a4f7ebbb999d92 0xffffffffffffffff 0xffffffffffffffff

def z1201 : W := mkw 0xc8000004447bfd80 0xbc8000004447bfd8 0x30300000003fff80 0x030300000003fff8

def z1202 : W := mkw 0x31b089f08bc443f3 0xc31b089f08bc443f 0x499801f003c003f0 0xc499801f003c003f

def z1203 : W := mkw 0x05fff75b3a800000 0x005fff75b3a80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1204 : W := mkw 0x47fffffbbb930000 0x047fffffbbb93000 0xc7e7ffffffde000f 0xfc7e7ffffffde000

def z1205 : W := mkw 0x78bfbfe2001ddb61 0x078bfbfe2001ddb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1206 : W := mkw 0x8301dffdbfeedff2 0x48301dffdbfeedff 0xffffffffffffffff 0xffffffffffffffff

def z1207 : W := mkw 0xd81fbf84447fff81 0xfd81fbf84447fff8 0x3737ff80003fff8f 0x83737ff80003fff8

def z1208 : W := mkw 0xc84f760f767bbc80 0x7c84f760f767bbc8 0xf667fe0ffffffc0f 0x3f667fe0ffffffc0

def z1209 : W := mkw 0x0ffffffbbb99d920 0x00ffffffbbb99d92 0xffffffffffffffff 0xffffffffffffffff

def z1210 : W := mkw 0x70b6e9aec37763a1 0xc70b6e9aec37763a 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z1211 : W := mkw 0x0301c559bb800000 0x00301c559bb80000 0xc3c7c7ffffc0000d 0xfc3c7c7ffffc0000

def z1212 : W := mkw 0x5296e9aec37763a5 0xc5296e9aec37763a 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z1213 : W := mkw 0xc04f760f743b3400 0x0c04f760f743b340 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1214 : W := mkw 0x02001ab5dde0ac90 0x102001ab5dde0ac9 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z1215 : W := mkw 0x02001215dde0ac94 0x902001215dde0ac9 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z1216 : W := mkw 0x4096e98ec3772280 0x44096e98ec377228 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z1217 : W := mkw 0xf8ffe54a221f1241 0x6f8ffe54a221f124 0x0023c000001e0004 0x00023c000001e000

def z1218 : W := mkw 0x000000044460edb4 0x9000000044460edb 0x000000000001e000 0x0000000000001e00

def z1219 : W := mkw 0xab2916713c889c76 0x1ab2916713c889c7 0x9a8806703c001c71 0x49a8806703c001c7

def z1220 : W := mkw 0x0240401bb9800000 0x00240401bb980000 0xc040000fffc00000 0x3c040000fffc0000

def z1221 : W := mkw 0x0ffffffbbb9d9a40 0x00ffffffbbb9d9a4 0xffffffffffffffff 0xffffffffffffffff

def z1222 : W := mkw 0x07f048bbbb800000 0x007f048bbbb80000 0xc040000fffc00000 0x3c040000fffc0000

def z1223 : W := mkw 0x800000044462edb6 0xd800000044462edb 0x381800000021fff0 0x0381800000021fff

def z1224 : W := mkw 0xd8df760f743bbc01 0x3d8df760f743bbc0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1225 : W := mkw 0xd096e98ee7776781 0xcd096e98ee777678 0xe577f98fffffe38e 0xbe577f98fffffe38

def z1226 : W := mkw 0x0fcf761bbb999800 0x00fcf761bbb99980 0xf667fe0ffffffc0f 0x3f667fe0ffffffc0

def z1227 : W := mkw 0x07cff75bbb800000 0x007cff75bbb80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1228 : W := mkw 0x8101c55c2eea1490 0x08101c55c2eea149 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z1229 : W := mkw 0x47fffffbbb820001 0x447fffffbbb82000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1230 : W := mkw 0x4006600e44332400 0x04006600e4433240 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1231 : W := mkw 0xc380401fffe22497 0xdc380401fffe2249 0xc040000fffc00000 0x3c040000fffc0000

def z1232 : W := mkw 0x8f6916713c889c52 0x38f6916713c889c5 0x9a8806703c001c71 0x49a8806703c001c7

def z1233 : W := mkw 0xc141c55e2eee16d2 0x6c141c55e2eee16d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z1234 : W := mkw 0x30319fe0000cdb60 0x030319fe0000cdb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1235 : W := mkw 0x5096e9cec37763c1 0xc5096e9cec37763c 0x6dfff9ffc3ffe3fe 0xf6dfff9ffc3ffe3f

def z1236 : W := mkw 0x383ebba00015cb20 0x0383ebba00015cb2 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1237 : W := mkw 0x0096e98ec3666380 0xc0096e98ec366638 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z1238 : W := mkw 0xc94f760f763bbc02 0x7c94f760f763bbc0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1239 : W := mkw 0x3ffffffbbb9d5360 0x03ffffffbbb9d536 0xcfffffffffde03ff 0xfcfffffffffde03f

def z1240 : W := mkw 0x3a001ab1999ddb60 0x03a001ab1999ddb6 0xfffc3ffffffffffb 0xffffc3ffffffffff

def z1241 : W := mkw 0x55d6e98ee3776381 0xc55d6e98ee377638 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z1242 : W := mkw 0xc8000004447fbe80 0x7c8000004447fbe8 0x30300000003fff80 0x030300000003fff8

def z1243 : W := mkw 0x0000121118800000 0x0000012111880000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z1244 : W := mkw 0x0100c15c0ee606d2 0x40100c15c0ee606d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z1245 : W := mkw 0xcdffe54a221f1242 0x6cdffe54a221f124 0x0023c000001e0004 0x00023c000001e000

def z1246 : W := mkw 0x00cf760bb3000000 0x000cf760bb300000 0xc647fe0fffc0000f 0x3c647fe0fffc0000

def z1247 : W := mkw 0x027ffffbb9800000 0x0027ffffbb980000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1248 : W := mkw 0x3817adc0001ddb60 0x03817adc0001ddb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1249 : W := mkw 0x02963ab399800000 0x002963ab39980000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z1250 : W := mkw 0xc8000004447bbc92 0x7c8000004447bbc9 0x30200000003ffc00 0x030200000003ffc0

def z1251 : W := mkw 0x07d6689bbb800000 0x007d6689bbb80000 0xc440380fffc00002 0x3c440380fffc0000

def z1252 : W := mkw 0x07fe7abbbb800000 0x007fe7abbbb80000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z1253 : W := mkw 0x07ce721bbb800000 0x007ce721bbb80000 0xc440380fffc00002 0x3c440380fffc0000

def z1254 : W := mkw 0x4086688ec3736181 0xc4086688ec373618 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z1255 : W := mkw 0x56b6e9aec3776381 0xc56b6e9aec377638 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z1256 : W := mkw 0xc7c0401bbb820000 0x2c7c0401bbb82000 0xc040000fffc00000 0x3c040000fffc0000

def z1257 : W := mkw 0x000000044460ac94 0x9000000044460ac9 0x300000000021fc00 0x0300000000021fc0

def z1258 : W := mkw 0xf97fe54a221f1242 0x6f97fe54a221f124 0x0023c000001e0004 0x00023c000001e000

def z1259 : W := mkw 0x0107e55a2a800000 0x00107e55a2a80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1260 : W := mkw 0xd197eddaab9f1243 0x4d197eddaab9f124 0xc7e7ffffffde000f 0xfc7e7ffffffde000

def z1261 : W := mkw 0x884f760f343b9c00 0x0884f760f343b9c0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1262 : W := mkw 0xc84f760f747bbc80 0x3c84f760f747bbc8 0xf777ff8fffffff8f 0xbf777ff8fffffff8

def z1263 : W := mkw 0x07e0407bbb800000 0x007e0407bbb80000 0xc0c0007fffc00000 0x7c0c0007fffc0000

def z1264 : W := mkw 0x4006600ec1732080 0x84006600ec173208 0x6467f80fc3ffe00e 0x36467f80fc3ffe00

def z1265 : W := mkw 0xf83fbfe4447fffe1 0xff83fbfe4447fffe 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1266 : W := mkw 0x033ffff9bb800000 0x0033ffff9bb80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1267 : W := mkw 0x383fadc0001d5340 0x0383fadc0001d534 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1268 : W := mkw 0x07f0c15bbb800000 0x007f0c15bbb80000 0xc040000fffc00000 0x3c040000fffc0000

def z1269 : W := mkw 0x12163aa1d111e924 0x912163aa1d111e92 0x04403803c001e002 0x104403803c001e00

def z1270 : W := mkw 0xc0000004446e36d3 0xcc0000004446e36d 0x38380000003e1ff0 0x038380000003e1ff

def z1271 : W := mkw 0x02019ff1998c1240 0x002019ff1998c124 0xfffffffffffe1fff 0xffffffffffffe1ff

def z1272 : W := mkw 0x5096e98ec37763b5 0xc5096e98ec37763b 0x6d7ff98fc3ffe3fe 0xb6d7ff98fc3ffe3f

def z1273 : W := mkw 0xd8000004447fffb5 0xfd8000004447fffb 0x38380000003ffff0 0x038380000003ffff

def z1274 : W := mkw 0x0000520d5422ac00 0x10000520d5422ac0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1275 : W := mkw 0x020089f089c443f4 0x8020089f089c443f 0x499801f003c003f0 0xc499801f003c003f

def z1276 : W := mkw 0x03011ef1b9800000 0x003011ef1b980000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z1277 : W := mkw 0x8101c5582e8c1652 0x08101c5582e8c165 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z1278 : W := mkw 0x5016a984c1776381 0xc5016a984c177638 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z1279 : W := mkw 0x3ffffffbbb9d1240 0x03ffffffbbb9d124 0xfffffffffffe1fff 0xffffffffffffe1ff

def z1280 : W := mkw 0x38318de0001ddb60 0x038318de0001ddb6 0x3bbfc7f0003ffffd 0xc3bbfc7f0003ffff

def z1281 : W := mkw 0x07fffffbbb881000 0x007fffffbbb88100 0xf7e7fffffffe1c0f 0xff7e7fffffffe1c0

def z1282 : W := mkw 0xdffffffbbb9f1201 0x6dffffffbbb9f120 0xc7e7ffffffde000f 0xfc7e7ffffffde000

def z1283 : W := mkw 0xc100401c6ee22492 0x7c100401c6ee2249 0xc000000c3fc00000 0x2c000000c3fc0000

def z1284 : W := mkw 0xd7fffffbbb9f1243 0x4d7fffffbbb9f124 0xc7e7ffffffde000f 0xfc7e7ffffffde000

def z1285 : W := mkw 0x06ffffabb3000000 0x006ffffabb300000 0xc747ff8fffc0000f 0xbc747ff8fffc0000

def z1286 : W := mkw 0x3f7fbff1b99ddb60 0x03f7fbff1b99ddb6 0xffffffffffffffff 0xffffffffffffffff

def z1287 : W := mkw 0x02909bb19b800000 0x002909bb19b80000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z1288 : W := mkw 0x1016a9844475efb4 0x91016a9844475efb 0x3d3ff980003ffffe 0x83d3ff980003ffff

def z1289 : W := mkw 0x00000004446cfff4 0x900000004446cfff 0x38380000003ffff0 0x038380000003ffff

def z1290 : W := mkw 0x800000044468fdf6 0x9800000044468fdf 0x381800000021fff0 0x0381800000021fff

def z1291 : W := mkw 0x17b089f08bc443b5 0xc17b089f08bc443b 0x499801f003c003f0 0xc499801f003c003f

def z1292 : W := mkw 0xc007760f743bbc00 0x1c007760f743bbc0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1293 : W := mkw 0x0000000444606590 0x8000000044460659 0x381800000021fff0 0x0381800000021fff

def z1294 : W := mkw 0x07fffffbbb804100 0x007fffffbbb80410 0xe7d7ffffffe1e38f 0xfe7d7ffffffe1e38

def z1295 : W := mkw 0x4096e98ec3736180 0x84096e98ec373618 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z1296 : W := mkw 0x70b6e9cec37763c1 0xc70b6e9cec37763c 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z1297 : W := mkw 0x000000044460acb4 0x9000000044460acb 0x1808000000001c70 0x01808000000001c7

def z1298 : W := mkw 0x42063aa3d111e924 0x942063aa3d111e92 0x04403803c001e002 0x104403803c001e00

def z1299 : W := mkw 0x07400011b9800000 0x007400011b980000 0xc040000fffc00000 0x3c040000fffc0000

def z1300 : W := mkw 0x5000c98cc3776381 0xc5000c98cc377638 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z1301 : W := mkw 0x07c0401bbb800000 0x007c0401bbb80000 0xc3c407ffffc00009 0xfc3c407ffffc0000

def z1302 : W := mkw 0xc7c0401fffe22493 0xcc7c0401fffe2249 0xc040000fffc00000 0x3c040000fffc0000

def z1303 : W := mkw 0x58dee98ec3776381 0xe58dee98ec377638 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z1304 : W := mkw 0x000632055431ac00 0x1000632055431ac0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1305 : W := mkw 0xc7c0401fffe22494 0xbc7c0401fffe2249 0xc040000fffc00000 0x3c040000fffc0000

def z1306 : W := mkw 0x8100c11c2ee60692 0x48100c11c2ee6069 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z1307 : W := mkw 0x5096e98ac3576381 0xc5096e98ac357638 0x4573f983c3dfe386 0x94573f983c3dfe38

def z1308 : W := mkw 0x02805abb9b800000 0x002805abb9b80000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z1309 : W := mkw 0xc006600e64332400 0x0c006600e6433240 0xa467f80ffc3fe00e 0x3a467f80ffc3fe00

def z1310 : W := mkw 0x000000044460ed80 0x9000000044460ed8 0x301000000021ff80 0x0301000000021ff8

def z1311 : W := mkw 0x1016e98cc3776380 0xc1016e98cc377638 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z1312 : W := mkw 0x8f4916113c889c00 0x38f4916113c889c0 0x920006003c001c01 0x0920006003c001c0

def z1313 : W := mkw 0x0200401ddfe22494 0xd0200401ddfe2249 0xc040000fffc00000 0x3c040000fffc0000

def z1314 : W := mkw 0x3836a9e0001ddb60 0x03836a9e0001ddb6 0x3dbff9f0003ffffe 0xc3dbff9f0003ffff

def z1315 : W := mkw 0x3d7fbfe0201ddb60 0x03d7fbfe0201ddb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1316 : W := mkw 0x07e9445bbb800000 0x007e9445bbb80000 0xc040000fffc00000 0x3c040000fffc0000

def z1317 : W := mkw 0x5296fbbfdbf7eba1 0xc5296fbbfdbf7eba 0xffffffffffffffff 0xffffffffffffffff

def z1318 : W := mkw 0x2ffffffbbb8c9a60 0x02ffffffbbb8c9a6 0xfffffffffffe1fff 0xffffffffffffe1ff

def z1319 : W := mkw 0x000000044464eff6 0xd000000044464eff 0x381800000021fff0 0x0381800000021fff

def z1320 : W := mkw 0x37b089f08bc443f4 0x837b089f08bc443f 0x499801f003c003f0 0xc499801f003c003f

def z1321 : W := mkw 0x0101c55c2ee60690 0x40101c55c2ee6069 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z1322 : W := mkw 0x380f3ea0001ddb60 0x0380f3ea0001ddb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1323 : W := mkw 0x07ffedfbbb800000 0x007ffedfbbb80000 0xc1c3c1ffffc00004 0xfc1c3c1ffffc0000

def z1324 : W := mkw 0x3ffffffbbb910000 0x03ffffffbbb91000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1325 : W := mkw 0x5096e98ec7776781 0xc5096e98ec777678 0xf777ff8fffffff8f 0xbf777ff8fffffff8

def z1326 : W := mkw 0x077fbff1b9800000 0x0077fbff1b980000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1327 : W := mkw 0x07fffffbbb8c1240 0x007fffffbbb8c124 0xc7e7ffffffde000f 0xfc7e7ffffffde000

def z1328 : W := mkw 0x3a3fbfe0811ddb64 0x83a3fbfe0811ddb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1329 : W := mkw 0x2ffffffbbb808820 0x02ffffffbbb80882 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1330 : W := mkw 0x5096688ec3736181 0xc5096688ec373618 0x6467f80fc3ffe00e 0x36467f80fc3ffe00

def z1331 : W := mkw 0x080f36044479fdb4 0x9080f36044479fdb 0x3e3ffe00003fffff 0x03e3ffe00003ffff

def z1332 : W := mkw 0x07d7eddbbb800000 0x007d7eddbbb80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1333 : W := mkw 0x8001441c2cee16d2 0x48001441c2cee16d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z1334 : W := mkw 0x57fffffbbb974301 0x457fffffbbb97430 0xe7f7ffffffffe38f 0xfe7f7ffffffffe38

def z1335 : W := mkw 0x07fffffbbb840242 0x407fffffbbb84024 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1336 : W := mkw 0x07c9561bbb800000 0x007c9561bbb80000 0xc240060fffc00001 0x3c240060fffc0000

def z1337 : W := mkw 0x100000044475efb4 0x9100000044475efb 0x38380000003ffff0 0x038380000003ffff

def z1338 : W := mkw 0x0ffffffbbb918800 0x00ffffffbbb91880 0xc7c7ffffffc1e00f 0xfc7c7ffffffc1e00

def z1339 : W := mkw 0x000008a44460edb4 0x9000008a44460edb 0x399801f00021fff0 0xc399801f00021fff

def z1340 : W := mkw 0x02001ab5dde06590 0x802001ab5dde0659 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z1341 : W := mkw 0x4006600f54332400 0x14006600f5433240 0xa467f80ffc3fe00e 0x3a467f80ffc3fe00

def z1342 : W := mkw 0x4080401ecfe22491 0xc4080401ecfe2249 0xc040000fffc00000 0x3c040000fffc0000

def z1343 : W := mkw 0x0096fb8b93000000 0x00096fb8b9300000 0xc747ff8fffc0000f 0xbc747ff8fffc0000

def z1344 : W := mkw 0xf8000004447ffff4 0xbf8000004447ffff 0x38380000003ffff0 0x038380000003ffff

def z1345 : W := mkw 0xc80f3605543bbc00 0x3c80f3605543bbc0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1346 : W := mkw 0x2a281ab5dde0edb4 0x92a281ab5dde0edb 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z1347 : W := mkw 0x020008b4cde065b4 0x8020008b4cde065b 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z1348 : W := mkw 0x5096e98ac3176301 0xc5096e98ac317630 0x4567f98fc3dfe00e 0xb4567f98fc3dfe00

def z1349 : W := mkw 0x076f7efbb9800000 0x0076f7efbb980000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1350 : W := mkw 0x0301dff9bb8cdb60 0x00301dff9bb8cdb6 0xffffffffffffffff 0xffffffffffffffff

def z1351 : W := mkw 0x387fbfe1101ddb60 0x3387fbfe1101ddb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1352 : W := mkw 0x083fbfe00019d920 0x0083fbfe00019d92 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1353 : W := mkw 0x87c0401bbb820002 0x487c0401bbb82000 0xc040000fffc00000 0x3c040000fffc0000

def z1354 : W := mkw 0xfffffffbbb9f1240 0x2fffffffbbb9f124 0xc7e7ffffffde000f 0xfc7e7ffffffde000

def z1355 : W := mkw 0x00018dc0000c5340 0x000018dc0000c534 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1356 : W := mkw 0x080f360000199800 0x0080f36000019980 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1357 : W := mkw 0x810185502ecc16d2 0x4810185502ecc16d 0xfbbfc7f03ffe1ffd 0xcfbbfc7f03ffe1ff

def z1358 : W := mkw 0x3abffffb9b9ddb60 0x03abffffb9b9ddb6 0xffffffffffffffff 0xffffffffffffffff

def z1359 : W := mkw 0x06fefbbb9b800000 0x006fefbbb9b80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1360 : W := mkw 0x07c6601bbb800000 0x007c6601bbb80000 0xc447f80fffc0000e 0x3c447f80fffc0000

def z1361 : W := mkw 0xe84f760f743bbc60 0x3e84f760f743bbc6 0xbe6ffe0ffc3ffc7f 0x3be6ffe0ffc3ffc7

def z1362 : W := mkw 0x181fbfa0001ddb20 0x0181fbfa0001ddb2 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1363 : W := mkw 0x37fffffbbb84cb60 0x037fffffbbb84cb6 0xffdfffffffe1ffff 0xfffdfffffffe1fff

def z1364 : W := mkw 0x07691671b9800000 0x007691671b980000 0xc2c0067fffc00001 0x7c2c0067fffc0000

def z1365 : W := mkw 0x06c01ab399800000 0x006c01ab39980000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z1366 : W := mkw 0x5016e98e42776380 0x45016e98e4277638 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z1367 : W := mkw 0x07c1445bbb800000 0x007c1445bbb80000 0xc2c0067fffc00001 0x7c2c0067fffc0000

def z1368 : W := mkw 0x80000004446afdb4 0x980000004446afdb 0x38380000003ffff0 0x038380000003ffff

def z1369 : W := mkw 0x05ffeddaab800000 0x005ffeddaab80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1370 : W := mkw 0x0397fffbbb800000 0x00397fffbbb80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1371 : W := mkw 0xb87fbfe0201ddb60 0x2b87fbfe0201ddb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1372 : W := mkw 0xd0000004447ffff7 0xdd0000004447ffff 0x38380000003ffff0 0x038380000003ffff

def z1373 : W := mkw 0x500000044477ef81 0xd500000044477ef8 0x30300000003fff80 0x030300000003fff8

def z1374 : W := mkw 0x02019ff199800000 0x002019ff19980000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1375 : W := mkw 0x3037ade0001d5360 0x03037ade0001d536 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1376 : W := mkw 0x2ffffffbbb999860 0x02ffffffbbb99986 0xffeffffffffffc7f 0xfffeffffffffffc7

def z1377 : W := mkw 0x0769dff9bb800000 0x00769dff9bb80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1378 : W := mkw 0x024f761bb9800000 0x0024f761bb980000 0xc647fe0fffc0000f 0x3c647fe0fffc0000

def z1379 : W := mkw 0xc80f3ea4447bfdb4 0xbc80f3ea4447bfdb 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1380 : W := mkw 0x07ff7ebbbb800000 0x007ff7ebbbb80000 0xc647fe0fffc0000f 0x3c647fe0fffc0000

def z1381 : W := mkw 0x000000044466efb4 0xd000000044466efb 0x38380000003ffff0 0x038380000003ffff

def z1382 : W := mkw 0x07ffeddbbb800000 0x007ffeddbbb80000 0xc547f98fffc0000e 0xbc547f98fffc0000

def z1383 : W := mkw 0xc8000004447bbc90 0x3c8000004447bbc9 0x38380000003ffff0 0x038380000003ffff

def z1384 : W := mkw 0xc80f760e643bbc00 0x0c80f760e643bbc0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1385 : W := mkw 0xc000000444622493 0xcc00000044462249 0x0000000000000000 0x0000000000000000

def z1386 : W := mkw 0xc84f760f747bbc90 0x3c84f760f747bbc9 0xbe7ffe0ffc3fffff 0x3be7ffe0ffc3ffff

def z1387 : W := mkw 0x00001aa5d560eda0 0x900001aa5d560eda 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z1388 : W := mkw 0xc046720f7433ac00 0x3c046720f7433ac0 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1389 : W := mkw 0x3ffffffbbb9d9a60 0x03ffffffbbb9d9a6 0xdfefffffffde1c7f 0xfdfefffffffde1c7

def z1390 : W := mkw 0x100000044464efb5 0xd100000044464efb 0x381800000021fff0 0x0381800000021fff

def z1391 : W := mkw 0x8000c11c0eee16d2 0x48000c11c0eee16d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z1392 : W := mkw 0x07d6e11bbb800000 0x007d6e11bbb80000 0xc043c00fffc00004 0x3c043c00fffc0000

def z1393 : W := mkw 0x5296fbbb9b970201 0x45296fbbb9b97020 0xc7e7ffffffde000f 0xfc7e7ffffffde000

def z1394 : W := mkw 0x87c0401fffe22496 0xd87c0401fffe2249 0xc040000fffc00000 0x3c040000fffc0000

def z1395 : W := mkw 0xd9dfe54a221f1243 0x6d9dfe54a221f124 0x0023c000001e0004 0x00023c000001e000

def z1396 : W := mkw 0x0000088081004100 0x0000008808100410 0x6554398fc3e1e38a 0xb6554398fc3e1e38

def z1397 : W := mkw 0x3ffffffbbb91c920 0x03ffffffbbb91c92 0xffdfffffffe1ffff 0xfffdfffffffe1fff

def z1398 : W := mkw 0xe86f764f743bbc40 0x3e86f764f743bbc4 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1399 : W := mkw 0x8001c51c2eee1690 0x48001c51c2eee169 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z1400 : W := mkw 0x00001a95dde0ed90 0x900001a95dde0ed9 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z1401 : W := mkw 0x383e3aa44471edb4 0x9383e3aa44471edb 0x3c1838000021fff2 0x03c1838000021fff

def z1402 : W := mkw 0xd196e98ee3776383 0xcd196e98ee377638 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z1403 : W := mkw 0x282f3ee00019d960 0x0282f3ee00019d96 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1404 : W := mkw 0x0200123118808820 0x0020012311880882 0x9a8806703c001c71 0x49a8806703c001c7

def z1405 : W := mkw 0xe86f762f743bbc20 0x3e86f762f743bbc2 0xb667fe0ffc3ffc0f 0x3b667fe0ffc3ffc0

def z1406 : W := mkw 0x2a291ef199889860 0x02a291ef19988986 0xdfcc3fffffc01c7b 0xfdfcc3fffffc01c7

def z1407 : W := mkw 0x3ffffffbbb99d920 0x03ffffffbbb99d92 0xf7e7fffffffffc0f 0xff7e7fffffffffc0

def z1408 : W := mkw 0xf8000004447ffff3 0xcf8000004447ffff 0x38380000003ffff0 0x038380000003ffff

def z1409 : W := mkw 0x020000344ce0edb4 0x9020000344ce0edb 0x389800700021fff0 0x4389800700021fff

def z1410 : W := mkw 0x54fee98ec3776381 0xc54fee98ec377638 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z1411 : W := mkw 0x00000894cde0edb4 0x900000894cde0edb 0xffdc3fffffe1fffb 0xfffdc3fffffe1fff

def z1412 : W := mkw 0x07ff7efbbb800000 0x007ff7efbbb80000 0xc6c03e7fffc00003 0x7c6c03e7fffc0000

def z1413 : W := mkw 0x38019fe0001ddb60 0x038019fe0001ddb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1414 : W := mkw 0x1096a984c3756381 0xc1096a984c375638 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z1415 : W := mkw 0x1090c98cc3666381 0xc1090c98cc366638 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z1416 : W := mkw 0xbffffffbbb9f1242 0x4bffffffbbb9f124 0xc7e7ffffffde000f 0xfc7e7ffffffde000

def z1417 : W := mkw 0xcfcf641bbb9b1000 0x2cfcf641bbb9b100 0xc063c00fffde0004 0x3c063c00fffde000

def z1418 : W := mkw 0x07ef767bbb800000 0x007ef767bbb80000 0xc6c7fe7fffc0000f 0x7c6c7fe7fffc0000

def z1419 : W := mkw 0x119089908bc44393 0xc119089908bc4439 0x4110018003c00380 0x84110018003c0038

def z1420 : W := mkw 0x3a3fbfe1101ddb64 0x13a3fbfe1101ddb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1421 : W := mkw 0x87fffffbbb8a1000 0x087fffffbbb8a100 0xc7e7ffffffde000f 0xfc7e7ffffffde000

def z1422 : W := mkw 0x4006600e40732080 0x04006600e4073208 0x6577f98fc3ffe38e 0xb6577f98fc3ffe38

def z1423 : W := mkw 0x07c1441bbb800000 0x007c1441bbb80000 0xc247c60fffc0000d 0x3c247c60fffc0000

def z1424 : W := mkw 0x8101c55c6eee36d2 0x48101c55c6eee36d 0xffffffffffffffff 0xffffffffffffffff

def z1425 : W := mkw 0x00001a8191000000 0x000001a819100000 0xc7443f8fffc0000b 0xbc7443f8fffc0000

def z1426 : W := mkw 0x87c1c55bbb8e1242 0x487c1c55bbb8e124 0xc063c00fffde0004 0x3c063c00fffde000

def z1427 : W := mkw 0xf83fbfe4447ffff4 0xbf83fbfe4447ffff 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1428 : W := mkw 0x80000004446e77d2 0xc80000004446e77d 0x38380000003ffff0 0x038380000003ffff

def z1429 : W := mkw 0x7096e98ec37763e1 0xc7096e98ec37763e 0x6d7ff98fc3ffe3fe 0xb6d7ff98fc3ffe3f

def z1430 : W := mkw 0x5096e98ec37763d3 0xc5096e98ec37763d 0x6d7ff98fc3ffe3fe 0xb6d7ff98fc3ffe3f

def z1431 : W := mkw 0xd000000444776793 0xcd00000044477679 0x20300000003fe380 0x020300000003fe38

def z1432 : W := mkw 0x00019740000c9a40 0x000019740000c9a4 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1433 : W := mkw 0x08018540001d9a40 0x008018540001d9a4 0x3bbfc7f0003ffffd 0xc3bbfc7f0003ffff

def z1434 : W := mkw 0x02309bf199800000 0x002309bf19980000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z1435 : W := mkw 0x5096e98ec7776791 0xc5096e98ec777679 0x7d7ff98fc3fffffe 0xb7d7ff98fc3fffff

def z1436 : W := mkw 0x3816bba0001ddb60 0x03816bba0001ddb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1437 : W := mkw 0x07b7edfaab800000 0x007b7edfaab80000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1438 : W := mkw 0x7a7e3aa3d111e924 0xb7a7e3aa3d111e92 0x04403803c001e002 0x104403803c001e00

def z1439 : W := mkw 0x2ffffffbbb881040 0x02ffffffbbb88104 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1440 : W := mkw 0x8569c55c2eee16d2 0x48569c55c2eee16d 0xfbbfc7fc3ffe1ffd 0xefbbfc7fc3ffe1ff

def z1441 : W := mkw 0xc84f760f743bbc52 0x3c84f760f743bbc5 0xbe6ffe0ffc3ffc7f 0x3be6ffe0ffc3ffc7

def z1442 : W := mkw 0x380000044471edb4 0x9380000044471edb 0x381800000021fff0 0x0381800000021fff

def z1443 : W := mkw 0x024e3ab399800000 0x0024e3ab39980000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z1444 : W := mkw 0x07fff77bbb800000 0x007fff77bbb80000 0xc2c3c67fffc00005 0x7c2c3c67fffc0000

def z1445 : W := mkw 0x80000004446e36d6 0xd80000004446e36d 0x38380000003e1ff0 0x038380000003e1ff

def z1446 : W := mkw 0x2fe9567bbb889860 0x02fe9567bbb88986 0xdac8067fffc01c71 0x7dac8067fffc01c7

def z1447 : W := mkw 0xf9bfe54a221f1243 0x4f9bfe54a221f124 0x0023c000001e0004 0x00023c000001e000

def z1448 : W := mkw 0x3ffffffbbb95cb20 0x03ffffffbbb95cb2 0xe7f7ffffffffe38f 0xfe7f7ffffffffe38

def z1449 : W := mkw 0x7ffffffbbb9fdb61 0x47ffffffbbb9fdb6 0xffffffffffffffff 0xffffffffffffffff

def z1450 : W := mkw 0x4ffffffbbb910000 0x24ffffffbbb91000 0xc7c7ffffffc0000f 0xfc7c7ffffffc0000

def z1451 : W := mkw 0x17d6e99bbb954300 0x017d6e99bbb95430 0xe577f98fffffe38e 0xbe577f98fffffe38

def z1452 : W := mkw 0x8200401dfde22494 0x98200401dfde2249 0xc040000fffc00000 0x3c040000fffc0000

def z1453 : W := mkw 0xc84f760f743bbc00 0x3c84f760f743bbc0 0xbffffffffc3fffff 0xfbffffffffc3ffff

def z1454 : W := mkw 0x07fffffbbb800034 0x007fffffbbb80003 0xcfcfffffffc0007f 0xfcfcfffffffc0007

def z1455 : W := mkw 0x00d6e98bb3000000 0x000d6e98bb300000 0xc547f98fffc0000e 0xbc547f98fffc0000

def z1456 : W := mkw 0x07801ab19b800000 0x007801ab19b80000 0xc7c43fffffc0000b 0xfc7c43fffffc0000

def z1457 : W := mkw 0x32b089f08bc443f5 0xc32b089f08bc443f 0x499801f003c003f0 0xc499801f003c003f

def z1458 : W := mkw 0x080fbfe0001ddb60 0x0080fbfe0001ddb6 0x3fbffff0003fffff 0xc3fbffff0003ffff

def z1459 : W := mkw 0x3ffffffbbb8cdb60 0x03ffffffbbb8cdb6 0xdfdfffffffc01fff 0xfdfdfffffffc01ff

def z1460 : W := mkw 0x05ffffcbb3000000 0x005ffffcbb300000 0xc747ff8fffc0000f 0xbc747ff8fffc0000

def z1461 : W := mkw 0x382f3660001ddb60 0x0382f3660001ddb6 0x3ebffe70003fffff 0x43ebffe70003ffff

def z1462 : W := mkw 0xc04f760f74332400 0x3c04f760f7433240 0xa667fe0ffc3fe00f 0x3a667fe0ffc3fe00

def z1463 : W := mkw 0x894916513c889c00 0x3894916513c889c0 0x928006703c001c01 0x4928006703c001c0

def z1464 : W := mkw 0xd197e54e667f77d3 0xcd197e54e667f77d 0x383bc000003ffff4 0x0383bc000003ffff

def z1465 : W := mkw 0x4006e10e42332000 0x04006e10e4233200 0x6567f98fc3ffe00e 0xb6567f98fc3ffe00

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z8]),(0,[z1,z9,z7,z10,z4,z5,z6]),(0,[z1,z9,z10,z2,z4,z5,z6]),(0,[z11,z1,z2,z4,z5,z12,z6]),(0,[z13,z1,z7,z14,z2,z4,z5]),(1,[z1,z7,z2,z15,z5,z6]),(0,[z16,z1,z7,z2,z4,z17,z6])],[(0,[z18,z1,z2,z19,z4,z5,z6]),(0,[z1,z7,z20,z2,z4,z5,z6]),(0,[z21,z1,z7,z2,z4,z5,z6]),(0,[z1,z22,z7,z23,z2,z5,z6]),(0,[z1,z24,z14,z2,z4,z5,z6]),(0,[z1,z7,z2,z25,z4,z5,z6]),(0,[z26,z1,z7,z2,z27,z4,z5])],[(0,[z0,z26,z1,z2,z4,z5,z6]),(0,[z28,z1,z7,z29,z2,z5,z6]),(0,[z1,z7,z2,z4,z30,z5,z6]),(0,[z1,z2,z31,z32,z4,z5,z6]),(0,[z1,z9,z2,z4,z5,z33,z6]),(0,[z1,z7,z34,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z35,z6]),(0,[z1,z7,z2,z4,z5,z6,z36]),(0,[z37,z1,z7,z2,z4,z5,z6])],[(1,[z1,z2,z38,z4,z5,z6]),(0,[z1,z39,z7,z2,z4,z5,z6]),(0,[z1,z7,z40,z2,z4,z5,z6]),(1,[z1,z41,z2,z4,z5,z6]),(0,[z42,z1,z7,z2,z4,z5,z6])],[(0,[z18,z1,z9,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z43,z5,z6]),(0,[z44,z16,z1,z7,z2,z4,z6]),(0,[z1,z45,z7,z2,z4,z5,z6]),(1,[z16,z1,z7,z2,z6,z46])],[(0,[z1,z7,z47,z2,z4,z5,z6]),(0,[z48,z1,z7,z2,z4,z5,z6]),(1,[z49,z2,z31,z4,z5,z6]),(0,[z1,z2,z50,z31,z4,z5,z6]),(0,[z1,z51,z2,z31,z4,z5,z6]),(0,[z1,z7,z14,z2,z52,z5,z6])],[(0,[z1,z53,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z54]),(0,[z1,z7,z2,z55,z4,z5,z6]),(0,[z1,z7,z2,z56,z4,z6,z46]),(0,[z1,z7,z2,z4,z57,z5,z6])],[(0,[z58,z1,z9,z2,z4,z5,z6]),(0,[z1,z9,z14,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z59,z6]),(0,[z1,z7,z14,z2,z55,z5,z6])]],
   [[(0,[z1,z7,z60,z2,z4,z5,z6]),(1,[z1,z61,z7,z2,z4,z5]),(0,[z62,z1,z7,z2,z4,z5,z6]),(0,[z1,z2,z63,z4,z64,z5,z6]),(0,[z1,z2,z63,z4,z5,z12,z6]),(0,[z1,z7,z2,z4,z65,z5,z6]),(0,[z1,z7,z2,z4,z66,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z67])],[(0,[z0,z1,z2,z4,z68,z5,z6]),(0,[z69,z1,z7,z2,z4,z5,z6]),(0,[z70,z1,z7,z2,z4,z5,z6]),(0,[z71,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z72])],[(0,[z73,z1,z7,z2,z4,z5,z6]),(0,[z1,z2,z31,z4,z74,z5,z6]),(0,[z1,z7,z75,z2,z4,z5,z6])],[(0,[z26,z18,z1,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z76,z5,z6]),(0,[z1,z7,z2,z4,z77,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z78]),(0,[z79,z1,z7,z80,z4,z5,z6]),(1,[z26,z1,z7,z2,z27,z4])],[(0,[z18,z1,z2,z4,z81,z5,z6]),(0,[z82,z1,z7,z2,z4,z5,z6]),(0,[z83,z1,z7,z2,z4,z5,z6]),(1,[z69,z1,z7,z4,z5,z6]),(0,[z1,z7,z2,z4,z84,z5,z85]),(0,[z1,z86,z2,z4,z5,z6,z87]),(0,[z1,z88,z7,z2,z4,z5,z6])],[(0,[z18,z1,z2,z4,z5,z89,z6]),(0,[z1,z7,z2,z90,z4,z5,z6]),(0,[z1,z7,z2,z4,z91,z5,z6]),(0,[z92,z1,z7,z23,z4,z5,z6])],[(0,[z1,z93,z7,z2,z4,z5,z6]),(0,[z1,z7,z94,z2,z4,z5,z6]),(0,[z95,z1,z7,z2,z4,z5,z6])],[(0,[z1,z96,z2,z4,z97,z5,z6]),(0,[z1,z2,z98,z4,z97,z5,z6]),(0,[z99,z1,z7,z2,z32,z4,z5]),(0,[z1,z7,z10,z2,z4,z5,z6]),(0,[z1,z7,z100,z2,z4,z5,z6])]],
   [[(0,[z1,z7,z2,z101,z4,z5,z6]),(1,[z1,z7,z4,z5,z102,z6]),(0,[z1,z7,z2,z103,z4,z5,z6]),(0,[z1,z7,z29,z80,z4,z5,z6])],[(0,[z104,z1,z7,z2,z4,z5,z6]),(1,[z1,z86,z2,z4,z5,z6]),(0,[z105,z1,z2,z31,z4,z5,z6]),(0,[z1,z9,z2,z2,z4,z5,z6]),(0,[z106,z1,z22,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z107,z5,z6]),(0,[z1,z7,z2,z4,z5,z33,z6]),(0,[z1,z7,z2,z108,z4,z5,z6])],[(1,[z1,z2,z4,z109,z5,z6]),(0,[z1,z7,z2,z4,z5,z110,z6]),(0,[z1,z2,z31,z4,z5,z111,z6]),(0,[z13,z1,z7,z2,z32,z4,z5]),(0,[z1,z7,z2,z4,z5,z112,z6]),(0,[z113,z1,z2,z4,z5,z6,z114])],[(0,[z1,z115,z9,z2,z4,z5,z6]),(0,[z106,z1,z7,z23,z2,z5,z6])],[(0,[z1,z7,z116,z2,z4,z5,z6]),(0,[z117,z1,z9,z2,z4,z5,z6]),(0,[z1,z118,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z119,z6]),(0,[z120,z1,z7,z2,z4,z5,z6]),(0,[z121,z1,z7,z2,z4,z5,z6])],[(0,[z18,z1,z7,z2,z4,z5,z6]),(0,[z122,z1,z7,z2,z4,z5,z6]),(0,[z28,z1,z7,z2,z17,z5,z6]),(0,[z1,z7,z123,z4,z97,z5,z6]),(0,[z124,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z125,z5,z6])],[(0,[z99,z1,z2,z31,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z126,z6]),(1,[z1,z2,z127,z4,z5,z6]),(0,[z1,z7,z14,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z128,z6]),(0,[z1,z7,z129,z2,z4,z5,z6])],[(0,[z0,z1,z51,z2,z4,z5,z6]),(0,[z99,z1,z7,z2,z4,z5,z87]),(0,[z1,z7,z23,z4,z130,z5,z6]),(0,[z1,z131,z7,z2,z4,z5,z6])]],
   [[(1,[z132,z1,z2,z4,z5,z6]),(0,[z18,z1,z2,z4,z5,z6,z133]),(0,[z1,z9,z2,z4,z134,z5,z6]),(0,[z58,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z135,z5,z6]),(0,[z1,z2,z63,z4,z68,z5,z6]),(0,[z11,z1,z7,z2,z4,z33,z6])],[(0,[z0,z1,z2,z4,z5,z136,z6]),(0,[z1,z7,z2,z4,z5,z137,z6]),(0,[z13,z1,z2,z31,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z138,z6])],[(0,[z44,z18,z1,z2,z4,z5,z6]),(0,[z1,z7,z139,z2,z140,z4,z5]),(0,[z1,z7,z2,z4,z5,z141,z6]),(0,[z1,z142,z2,z31,z4,z5,z6]),(1,[z1,z143,z2,z4,z5,z6]),(0,[z26,z1,z7,z144,z2,z4,z5]),(0,[z1,z7,z2,z145,z4,z5,z6])],[(1,[z1,z2,z19,z4,z5,z6]),(0,[z1,z7,z146,z2,z4,z5,z6]),(0,[z0,z1,z147,z2,z4,z5,z6]),(1,[z1,z7,z2,z5,z148,z6]),(0,[z1,z2,z31,z4,z5,z149,z6]),(0,[z1,z2,z31,z4,z64,z5,z6]),(0,[z1,z2,z31,z4,z5,z12,z6]),(0,[z79,z1,z51,z7,z2,z4,z6]),(0,[z1,z150,z151,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z152,z6])],[(1,[z1,z96,z2,z4,z5,z6]),(0,[z1,z7,z10,z4,z74,z5,z6]),(0,[z1,z7,z2,z4,z153,z5,z6]),(0,[z1,z154,z155,z2,z4,z5,z6]),(0,[z1,z14,z143,z2,z4,z5,z6]),(0,[z1,z156,z7,z2,z4,z5,z6])],[(0,[z157,z1,z7,z2,z4,z5,z6]),(0,[z21,z1,z7,z23,z2,z5,z6])],[(0,[z0,z79,z1,z2,z4,z5,z6]),(0,[z158,z1,z2,z31,z4,z5,z6]),(0,[z1,z2,z31,z4,z159,z5,z6]),(0,[z1,z7,z160,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z161,z6]),(1,[z1,z7,z2,z52,z5,z6]),(0,[z162,z1,z7,z2,z4,z5,z6])],[(0,[z163,z1,z7,z2,z4,z5,z6])]],
   [[(0,[z1,z7,z2,z4,z164,z5,z6]),(0,[z117,z1,z165,z2,z4,z5,z6]),(0,[z1,z7,z2,z2,z4,z5,z6]),(0,[z166,z1,z7,z2,z140,z4,z6]),(0,[z1,z61,z7,z2,z4,z5,z85]),(0,[z1,z7,z2,z4,z167,z5,z6]),(0,[z1,z168,z2,z31,z4,z5,z6]),(0,[z1,z7,z169,z2,z4,z5,z6]),(0,[z1,z7,z170,z2,z4,z5,z6]),(1,[z1,z7,z2,z55,z5,z6]),(0,[z1,z7,z171,z2,z4,z5,z6])],[(0,[z99,z18,z1,z2,z4,z5,z6]),(0,[z18,z1,z2,z80,z4,z5,z6]),(0,[z1,z172,z2,z173,z4,z5,z6]),(0,[z174,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z175,z4,z5,z6]),(0,[z176,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z177,z2,z4,z5,z6]),(1,[z1,z7,z4,z5,z178,z6])],[(0,[z18,z1,z2,z4,z130,z5,z6]),(0,[z1,z7,z2,z4,z5,z179,z6]),(0,[z1,z9,z2,z140,z4,z5,z6]),(0,[z1,z2,z4,z5,z180,z6,z87]),(0,[z1,z7,z2,z181,z4,z6,z87]),(1,[z1,z7,z168,z2,z4,z5])],[(0,[z1,z51,z7,z2,z4,z33,z6]),(0,[z1,z7,z2,z56,z17,z5,z6])],[(0,[z1,z86,z7,z2,z4,z5,z6]),(0,[z1,z115,z7,z2,z4,z5,z6]),(0,[z1,z7,z182,z2,z4,z5,z6]),(0,[z1,z7,z2,z183,z4,z5,z6])],[(0,[z184,z18,z1,z2,z4,z5,z6]),(0,[z0,z16,z1,z2,z4,z5,z6]),(0,[z117,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z185,z6]),(0,[z1,z7,z2,z4,z5,z6,z186]),(0,[z1,z7,z2,z32,z80,z5,z6]),(0,[z79,z1,z187,z2,z4,z5,z6]),(0,[z1,z7,z188,z2,z4,z5,z6]),(0,[z1,z7,z2,z32,z4,z5,z6]),(0,[z1,z7,z144,z2,z5,z136,z6]),(0,[z1,z7,z2,z4,z134,z6,z189])],[(0,[z1,z9,z155,z2,z4,z5,z6]),(0,[z1,z7,z2,z17,z5,z6,z46]),(0,[z1,z7,z2,z5,z136,z6,z114])],[(0,[z18,z1,z2,z4,z17,z5,z6]),(1,[z28,z7,z2,z97,z5,z6]),(0,[z1,z9,z2,z4,z97,z5,z6]),(0,[z26,z1,z9,z2,z4,z5,z6]),(0,[z1,z7,z2,z32,z4,z5,z190])]],
   [[(0,[z18,z1,z191,z2,z4,z5,z6]),(0,[z92,z1,z7,z4,z5,z192,z6]),(1,[z1,z7,z123,z4,z5,z6]),(1,[z1,z7,z193,z2,z4,z5]),(0,[z184,z1,z7,z10,z4,z5,z6])],[(0,[z158,z18,z1,z2,z4,z5,z6]),(0,[z147,z7,z191,z2,z4,z5,z6]),(0,[z1,z194,z2,z4,z5,z85,z6]),(1,[z106,z1,z2,z68,z5,z6]),(0,[z1,z7,z2,z4,z5,z195,z6]),(1,[z1,z7,z23,z130,z5,z6]),(1,[z196,z7,z2,z4,z5,z6])],[(0,[z18,z1,z2,z4,z76,z5,z6]),(0,[z0,z1,z2,z197,z4,z5,z6]),(1,[z1,z165,z2,z4,z5,z6]),(0,[z198,z1,z7,z2,z4,z5,z6]),(0,[z21,z7,z2,z173,z4,z5,z6]),(0,[z1,z7,z2,z4,z199,z5,z6]),(0,[z1,z7,z200,z2,z4,z5,z6])],[(0,[z18,z1,z2,z201,z4,z5,z6]),(0,[z202,z1,z7,z2,z4,z5,z6]),(0,[z1,z2,z31,z4,z68,z5,z6]),(0,[z203,z1,z7,z2,z4,z5,z6]),(1,[z1,z187,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z204])],[(0,[z0,z99,z1,z2,z4,z5,z6]),(0,[z0,z1,z29,z2,z4,z5,z6]),(0,[z28,z21,z7,z2,z4,z5,z6]),(0,[z44,z1,z7,z155,z2,z4,z6]),(1,[z1,z194,z2,z4,z5,z6]),(0,[z1,z10,z2,z31,z4,z5,z6]),(0,[z1,z51,z9,z2,z4,z5,z6])],[(0,[z1,z7,z2,z4,z5,z6,z205]),(0,[z206,z1,z7,z2,z4,z5,z6]),(0,[z1,z2,z173,z4,z109,z5,z6]),(0,[z1,z9,z144,z2,z4,z5,z6]),(0,[z207,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z74,z5,z6])],[(0,[z1,z7,z208,z2,z4,z5,z6]),(0,[z21,z1,z7,z2,z173,z5,z6]),(0,[z1,z29,z2,z31,z4,z5,z6]),(0,[z1,z7,z168,z2,z31,z4,z5]),(0,[z209,z1,z7,z2,z4,z5,z6])],[(0,[z18,z1,z22,z2,z4,z5,z6]),(0,[z105,z0,z1,z2,z4,z5,z6]),(0,[z1,z9,z2,z4,z5,z6,z114]),(0,[z1,z9,z2,z4,z64,z5,z6]),(0,[z210,z1,z7,z2,z4,z5,z6]),(0,[z13,z106,z1,z2,z4,z5,z6]),(0,[z1,z7,z2,z211,z4,z68,z5]),(0,[z1,z7,z2,z4,z5,z6,z212])]],
   [[(1,[z1,z172,z2,z4,z5,z6]),(0,[z44,z1,z7,z2,z4,z81,z6]),(0,[z99,z1,z7,z144,z2,z4,z5]),(0,[z1,z9,z2,z4,z5,z213,z6]),(0,[z1,z7,z2,z214,z4,z5,z6]),(1,[z1,z7,z2,z32,z5,z114])],[(0,[z1,z7,z2,z140,z4,z5,z6]),(0,[z1,z215,z2,z140,z4,z5,z6]),(0,[z1,z7,z2,z4,z216,z5,z6]),(0,[z1,z144,z2,z31,z4,z5,z6]),(1,[z1,z2,z4,z5,z6,z217]),(0,[z1,z7,z2,z4,z5,z6,z218]),(0,[z1,z7,z2,z219,z5,z6,z189])],[(0,[z0,z1,z23,z2,z4,z5,z6]),(0,[z117,z1,z7,z4,z74,z5,z6]),(0,[z1,z9,z2,z27,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z220,z6])],[(0,[z1,z7,z2,z4,z5,z6,z221]),(0,[z222,z1,z7,z2,z4,z5,z6])],[(0,[z18,z1,z151,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z223]),(1,[z1,z7,z2,z224,z4,z6]),(0,[z1,z7,z2,z225,z4,z97,z5]),(0,[z226,z1,z7,z2,z56,z4,z6]),(0,[z1,z7,z2,z4,z5,z180,z6]),(0,[z1,z7,z2,z4,z227,z5,z6]),(0,[z1,z7,z23,z2,z80,z5,z6]),(0,[z1,z7,z228,z2,z4,z5,z6])],[(0,[z18,z1,z2,z56,z4,z5,z6]),(0,[z82,z0,z1,z2,z4,z5,z6]),(0,[z83,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z31,z4,z5,z6,z87]),(0,[z1,z7,z229,z4,z5,z6,z87]),(0,[z1,z7,z230,z2,z4,z5,z6]),(0,[z1,z7,z155,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z231,z6])],[(0,[z0,z1,z2,z31,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z232]),(0,[z117,z1,z7,z140,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z233,z6]),(0,[z1,z7,z2,z4,z97,z5,z6]),(0,[z1,z7,z2,z4,z5,z234,z6]),(0,[z44,z1,z9,z2,z4,z5,z6]),(0,[z235,z1,z9,z2,z4,z5,z6]),(0,[z1,z7,z236,z2,z4,z5,z6]),(0,[z237,z1,z2,z4,z5,z6,z189])],[(0,[z1,z7,z2,z4,z5,z6,z238]),(0,[z1,z7,z2,z239,z4,z5,z6]),(1,[z1,z9,z10,z4,z5,z6]),(0,[z1,z22,z7,z2,z32,z5,z6]),(0,[z1,z240,z7,z2,z4,z5,z6])]],
   [[(0,[z1,z2,z31,z4,z5,z85,z6]),(0,[z1,z7,z241,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z242]),(0,[z26,z1,z7,z2,z4,z5,z6])],[(0,[z7,z191,z2,z140,z4,z5,z6]),(0,[z1,z7,z2,z4,z243,z5,z6]),(0,[z244,z1,z7,z2,z32,z4,z5]),(0,[z1,z245,z7,z2,z4,z5,z6])],[(0,[z18,z1,z2,z4,z246,z5,z6]),(0,[z247,z1,z7,z2,z4,z5,z6]),(0,[z248,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z249]),(1,[z79,z1,z31,z4,z5,z6]),(0,[z79,z1,z250,z2,z4,z5,z6]),(1,[z1,z7,z177,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z251,z6]),(0,[z252,z1,z7,z2,z4,z5,z6]),(0,[z237,z1,z7,z2,z4,z5,z6]),(0,[z253,z1,z7,z2,z4,z5,z6])],[(0,[z1,z7,z2,z4,z254,z5,z6]),(0,[z44,z28,z7,z2,z4,z5,z6]),(0,[z1,z172,z7,z2,z4,z5,z6]),(0,[z1,z2,z2,z31,z4,z5,z6]),(0,[z1,z2,z31,z4,z5,z6,z46]),(0,[z1,z7,z255,z2,z4,z5,z6])],[(0,[z158,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z149,z6]),(1,[z1,z7,z2,z5,z256,z6]),(0,[z1,z257,z2,z4,z5,z12,z6]),(0,[z1,z7,z2,z4,z5,z6,z258]),(1,[z1,z259,z2,z4,z5,z6]),(0,[z1,z41,z29,z2,z4,z5,z6]),(0,[z1,z7,z29,z2,z4,z5,z260]),(0,[z1,z7,z144,z2,z4,z5,z6]),(0,[z7,z2,z4,z5,z6,z261,z189]),(1,[z1,z7,z2,z219,z5,z6])],[(0,[z0,z13,z1,z2,z4,z5,z6]),(0,[z99,z1,z9,z2,z4,z5,z6]),(0,[z1,z51,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z262,z4,z5,z6])],[(0,[z1,z2,z140,z31,z4,z5,z6]),(0,[z1,z7,z2,z4,z64,z5,z6]),(0,[z1,z7,z2,z4,z5,z12,z6]),(0,[z263,z1,z7,z2,z4,z5,z6]),(0,[z264,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z144,z2,z4,z5,z190]),(0,[z1,z7,z265,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z114])],[(0,[z79,z18,z1,z2,z4,z5,z6]),(0,[z79,z92,z1,z7,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z256,z6]),(0,[z1,z7,z2,z4,z5,z213,z6]),(0,[z106,z1,z2,z4,z64,z5,z6]),(0,[z106,z1,z2,z4,z5,z12,z6]),(0,[z266,z1,z7,z2,z4,z5,z6]),(0,[z267,z1,z7,z2,z4,z5,z6])]],
   [[(0,[z1,z268,z7,z2,z4,z5,z6]),(0,[z92,z1,z7,z80,z4,z5,z6]),(1,[z1,z250,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z269,z6])],[(0,[z1,z7,z2,z270,z4,z5,z6]),(0,[z244,z1,z7,z2,z4,z5,z87]),(0,[z184,z1,z9,z2,z4,z5,z6]),(0,[z1,z2,z31,z4,z5,z192,z6]),(0,[z1,z7,z271,z2,z4,z5,z6]),(0,[z272,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z273,z2,z4,z5,z6]),(0,[z1,z7,z2,z27,z4,z5,z6])],[(0,[z28,z7,z2,z4,z81,z5,z6]),(0,[z274,z1,z7,z2,z4,z5,z6]),(0,[z1,z9,z7,z31,z4,z5,z6])],[(0,[z1,z7,z2,z98,z4,z5,z6]),(0,[z1,z7,z275,z2,z4,z5,z6]),(0,[z1,z7,z4,z5,z102,z6,z87]),(1,[z1,z7,z276,z2,z5,z6]),(0,[z1,z250,z7,z2,z4,z5,z6]),(0,[z79,z1,z7,z155,z4,z5,z6]),(0,[z277,z1,z7,z2,z4,z5,z6])],[(0,[z18,z1,z1,z2,z4,z5,z6]),(0,[z1,z7,z278,z2,z4,z5,z6]),(0,[z69,z1,z7,z4,z5,z85,z6]),(0,[z1,z7,z80,z4,z130,z5,z6]),(0,[z279,z1,z7,z2,z4,z5,z6])],[(1,[z18,z1,z2,z4,z5,z6]),(0,[z1,z7,z2,z3,z4,z5,z6]),(0,[z1,z2,z31,z4,z5,z89,z6]),(0,[z49,z1,z2,z31,z4,z5,z6]),(0,[z1,z7,z94,z2,z31,z4,z5]),(0,[z158,z1,z9,z2,z4,z5,z6]),(0,[z1,z7,z280,z2,z4,z5,z6]),(0,[z1,z281,z7,z2,z4,z5,z6])],[(0,[z18,z1,z2,z4,z134,z5,z6]),(0,[z132,z92,z1,z2,z4,z5,z6])],[(0,[z0,z21,z1,z2,z4,z5,z6]),(0,[z44,z1,z7,z2,z4,z5,z6]),(0,[z226,z1,z2,z31,z4,z5,z6]),(0,[z235,z1,z7,z2,z4,z5,z6]),(0,[z1,z282,z7,z2,z4,z5,z6])]],
   [[(0,[z11,z18,z1,z2,z4,z5,z6]),(0,[z163,z0,z1,z2,z4,z5,z6]),(0,[z1,z7,z155,z2,z4,z149,z6]),(0,[z1,z7,z283,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z284,z5,z6])],[(0,[z0,z92,z1,z2,z4,z5,z6]),(0,[z105,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z285,z6]),(0,[z286,z1,z7,z2,z4,z5,z6]),(0,[z1,z2,z31,z4,z5,z6,z189]),(0,[z1,z7,z2,z287,z4,z5,z6]),(0,[z106,z1,z7,z2,z32,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z288])],[(0,[z289,z1,z7,z2,z4,z5,z6]),(0,[z0,z184,z1,z2,z4,z5,z6]),(0,[z1,z7,z31,z4,z74,z5,z6]),(0,[z290,z1,z7,z2,z4,z5,z6]),(0,[z291,z1,z7,z2,z4,z5,z6]),(0,[z26,z1,z7,z2,z4,z134,z6]),(0,[z1,z7,z2,z292,z4,z5,z6])],[(0,[z244,z18,z1,z2,z4,z5,z6]),(0,[z117,z1,z7,z151,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z293]),(0,[z1,z7,z2,z4,z294,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z190]),(0,[z0,z106,z1,z2,z4,z5,z6]),(0,[z295,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z296,z6]),(0,[z1,z7,z4,z5,z192,z6,z190])],[(0,[z297,z1,z7,z2,z4,z5,z6])],[(0,[z298,z1,z7,z2,z4,z5,z6]),(0,[z99,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z68,z5,z6]),(0,[z1,z7,z2,z299,z4,z5,z6]),(0,[z300,z1,z7,z2,z4,z5,z6])],[(0,[z18,z1,z2,z63,z4,z5,z6]),(0,[z1,z9,z2,z4,z5,z136,z6]),(0,[z106,z1,z2,z4,z68,z5,z6]),(0,[z301,z1,z7,z2,z4,z5,z6])]],
   [[(0,[z1,z7,z2,z4,z302,z5,z6]),(1,[z1,z154,z2,z4,z5,z6])],[(0,[z303,z1,z7,z2,z4,z5,z6]),(0,[z21,z1,z7,z2,z17,z5,z6]),(0,[z1,z7,z304,z2,z4,z5,z6]),(0,[z305,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z306,z6])],[(0,[z226,z18,z1,z2,z4,z5,z6]),(0,[z307,z1,z7,z2,z4,z5,z6]),(0,[z308,z1,z7,z2,z4,z5,z6]),(0,[z1,z309,z7,z2,z4,z5,z6]),(0,[z184,z1,z7,z2,z4,z5,z6]),(0,[z1,z9,z2,z4,z310,z5,z6]),(0,[z1,z7,z2,z4,z5,z311,z6]),(0,[z1,z7,z312,z2,z4,z5,z6]),(1,[z252,z7,z2,z4,z5,z6])],[(0,[z1,z7,z2,z4,z5,z313,z6]),(0,[z314,z1,z7,z2,z4,z5,z6])],[(0,[z13,z1,z2,z4,z5,z6,z133]),(0,[z315,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z316,z2,z4,z5,z6])],[(0,[z0,z18,z7,z2,z4,z5,z6]),(0,[z1,z7,z317,z2,z4,z5,z6]),(1,[z1,z7,z142,z2,z5,z6]),(0,[z1,z51,z7,z2,z4,z64,z6]),(0,[z1,z7,z2,z4,z5,z318,z6]),(0,[z1,z7,z2,z319,z4,z5,z6])],[(0,[z18,z1,z2,z4,z5,z6,z320]),(0,[z158,z1,z7,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z87]),(0,[z1,z7,z2,z321,z4,z5,z6]),(0,[z1,z9,z2,z4,z5,z322,z6]),(0,[z1,z7,z323,z2,z4,z5,z6]),(0,[z1,z7,z324,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z325])],[(0,[z1,z7,z139,z2,z4,z5,z6]),(1,[z1,z7,z151,z4,z5,z190]),(0,[z1,z7,z326,z4,z5,z6,z189])]],
   [[(1,[z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z31,z31,z4,z5,z6]),(1,[z11,z1,z2,z4,z33,z6])],[(0,[z0,z1,z2,z4,z5,z85,z6]),(0,[z44,z1,z7,z2,z4,z134,z6]),(0,[z327,z1,z7,z2,z4,z5,z6]),(0,[z1,z2,z31,z80,z4,z5,z6]),(1,[z1,z2,z50,z31,z4,z6]),(0,[z1,z9,z2,z32,z4,z5,z6]),(0,[z16,z1,z7,z2,z32,z5,z6])],[(0,[z28,z1,z7,z2,z32,z5,z6]),(0,[z1,z7,z2,z4,z328,z5,z6]),(0,[z244,z1,z7,z144,z2,z4,z5]),(0,[z329,z1,z9,z2,z4,z5,z6]),(0,[z1,z7,z330,z2,z4,z68,z5]),(0,[z11,z1,z7,z155,z2,z4,z6]),(0,[z331,z1,z7,z2,z4,z5,z6])],[(0,[z332,z1,z7,z2,z4,z5,z6]),(1,[z1,z7,z2,z239,z5,z6]),(0,[z79,z1,z9,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z333,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z46]),(0,[z1,z334,z9,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z335,z5,z6])],[(0,[z18,z1,z2,z4,z5,z6,z114]),(0,[z1,z7,z2,z4,z5,z6,z336]),(0,[z1,z7,z2,z4,z5,z337,z6]),(0,[z1,z338,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z339,z6]),(0,[z1,z7,z2,z5,z148,z85,z6]),(0,[z99,z244,z7,z2,z4,z5,z6])],[(0,[z340,z1,z7,z2,z4,z5,z6]),(0,[z341,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z342,z5,z6]),(0,[z16,z1,z7,z2,z56,z5,z6]),(0,[z1,z7,z2,z4,z5,z136,z6])],[(0,[z1,z2,z31,z4,z17,z5,z6]),(0,[z1,z343,z7,z2,z4,z5,z6]),(0,[z1,z344,z7,z2,z4,z5,z6]),(0,[z1,z7,z177,z4,z5,z6,z46]),(0,[z1,z7,z144,z2,z4,z134,z5])]],
   [[(0,[z345,z1,z7,z2,z4,z5,z6]),(0,[z1,z257,z7,z14,z2,z4,z5]),(0,[z1,z7,z2,z4,z5,z6,z346]),(0,[z1,z7,z2,z4,z5,z347,z6])],[(0,[z1,z7,z2,z4,z5,z148,z6]),(0,[z1,z7,z2,z4,z5,z6,z348]),(1,[z1,z9,z2,z4,z5,z6]),(0,[z1,z9,z2,z4,z74,z5,z6]),(0,[z1,z7,z2,z4,z310,z5,z6]),(0,[z1,z7,z2,z4,z5,z349,z6]),(0,[z1,z350,z7,z2,z4,z5,z6]),(1,[z1,z7,z2,z4,z134,z189])],[(0,[z18,z7,z351,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z192,z6]),(0,[z117,z147,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z352,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z353]),(0,[z1,z7,z151,z14,z4,z5,z6]),(0,[z1,z7,z2,z354,z4,z5,z6])],[(0,[z7,z2,z173,z4,z81,z5,z6]),(0,[z1,z7,z2,z355,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z356,z6]),(0,[z1,z7,z2,z4,z5,z357,z6])],[(0,[z298,z18,z1,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z358,z5,z6]),(0,[z226,z1,z7,z155,z2,z4,z6]),(0,[z11,z1,z9,z2,z4,z5,z6]),(1,[z1,z7,z330,z2,z4,z5]),(0,[z1,z7,z2,z4,z52,z5,z6]),(0,[z1,z7,z2,z4,z359,z5,z6]),(0,[z1,z7,z2,z27,z4,z134,z5])],[(0,[z1,z7,z2,z4,z5,z360,z6]),(0,[z0,z226,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z81,z5,z6]),(0,[z1,z7,z361,z2,z4,z5,z6]),(1,[z1,z7,z2,z4,z328,z6]),(0,[z1,z7,z2,z4,z5,z322,z6]),(0,[z1,z7,z2,z4,z5,z362,z6]),(0,[z1,z51,z7,z155,z2,z4,z6])],[(0,[z0,z1,z2,z4,z5,z89,z6]),(1,[z1,z7,z139,z2,z4,z5]),(1,[z1,z118,z2,z4,z5,z6]),(1,[z184,z1,z31,z4,z5,z6]),(1,[z1,z7,z155,z4,z74,z6])],[(0,[z13,z18,z1,z2,z4,z5,z6]),(0,[z28,z16,z1,z7,z2,z5,z6]),(0,[z244,z1,z9,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z363]),(0,[z1,z7,z364,z2,z4,z5,z6]),(0,[z365,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z260,z6]),(0,[z1,z7,z2,z4,z5,z366,z6])]],
   [[(0,[z1,z7,z367,z2,z4,z5,z6]),(0,[z1,z7,z2,z368,z4,z5,z6]),(0,[z1,z9,z23,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z369,z6])],[(0,[z92,z1,z2,z31,z4,z5,z6]),(0,[z1,z7,z4,z5,z313,z85,z6]),(0,[z79,z226,z1,z7,z2,z4,z6]),(0,[z1,z7,z2,z4,z5,z370,z6])],[(0,[z1,z371,z7,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z189]),(0,[z1,z7,z2,z4,z5,z372,z6]),(0,[z1,z2,z4,z5,z89,z6,z363]),(0,[z1,z7,z373,z2,z4,z5,z6]),(0,[z1,z22,z2,z31,z4,z5,z6]),(1,[z237,z1,z2,z4,z5,z6])],[(0,[z374,z18,z1,z2,z4,z5,z6]),(0,[z1,z7,z375,z2,z4,z5,z6]),(0,[z329,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z376,z2,z4,z5,z6]),(0,[z377,z1,z7,z2,z4,z5,z6])],[(0,[z1,z7,z2,z4,z5,z6,z378]),(0,[z379,z1,z7,z2,z4,z5,z6]),(0,[z11,z1,z2,z63,z4,z5,z6]),(0,[z79,z1,z7,z2,z4,z5,z6])],[(0,[z1,z7,z2,z4,z380,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z381]),(0,[z1,z2,z382,z31,z4,z5,z6]),(0,[z1,z2,z31,z56,z4,z5,z6]),(0,[z1,z334,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z383])],[(0,[z1,z7,z2,z384,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z5,z6]),(0,[z226,z1,z9,z2,z4,z5,z6]),(0,[z1,z2,z31,z4,z5,z6,z190]),(0,[z1,z7,z385,z2,z4,z5,z6])],[(0,[z386,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z197,z4,z5,z6]),(1,[z1,z2,z4,z387,z5,z6]),(0,[z1,z7,z388,z2,z4,z5,z6]),(1,[z2,z382,z31,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z389,z6]),(0,[z1,z7,z4,z74,z5,z149,z6])]],
   [[(0,[z1,z1,z7,z2,z4,z5,z6]),(0,[z44,z7,z2,z173,z4,z5,z6]),(0,[z1,z390,z7,z2,z4,z5,z6]),(0,[z1,z391,z7,z2,z4,z5,z6])],[(0,[z18,z1,z10,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z392,z6]),(0,[z0,z1,z2,z4,z5,z6,z133]),(0,[z99,z1,z7,z2,z4,z134,z5]),(0,[z1,z7,z2,z4,z393,z5,z6]),(0,[z1,z7,z29,z2,z4,z5,z6]),(0,[z1,z7,z29,z2,z80,z5,z6])],[(1,[z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z224,z4,z5,z6]),(0,[z1,z9,z2,z4,z5,z149,z6]),(0,[z1,z9,z2,z4,z5,z12,z6]),(0,[z1,z7,z394,z2,z4,z5,z6]),(0,[z1,z257,z7,z2,z32,z4,z5]),(0,[z1,z7,z2,z4,z5,z395,z6])],[(0,[z18,z1,z2,z4,z5,z33,z6]),(0,[z396,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z397,z5,z6]),(0,[z1,z7,z2,z4,z5,z398,z6]),(0,[z1,z7,z2,z4,z399,z5,z6]),(0,[z1,z7,z400,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z401,z6])],[(0,[z92,z18,z1,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z402,z97,z6]),(0,[z1,z7,z2,z50,z4,z5,z6]),(0,[z1,z7,z2,z5,z403,z6,z133]),(0,[z404,z1,z7,z2,z4,z5,z6])],[(0,[z1,z147,z2,z31,z4,z5,z6]),(1,[z117,z7,z140,z4,z5,z6]),(0,[z405,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z4,z5,z6]),(0,[z44,z7,z2,z4,z5,z85,z6]),(0,[z11,z1,z7,z2,z4,z5,z6]),(0,[z406,z1,z7,z2,z4,z5,z6])],[(0,[z1,z2,z31,z173,z4,z5,z6]),(0,[z13,z1,z7,z144,z2,z4,z5]),(0,[z1,z7,z407,z2,z4,z5,z6])],[(0,[z408,z1,z7,z2,z4,z5,z6]),(0,[z44,z1,z7,z2,z4,z85,z6]),(0,[z1,z7,z23,z2,z4,z5,z6]),(1,[z1,z7,z14,z4,z5,z192])]],
   [[(0,[z18,z1,z14,z2,z4,z5,z6]),(0,[z0,z1,z351,z2,z4,z5,z6]),(1,[z44,z7,z2,z4,z85,z6]),(0,[z244,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z142,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z111,z6]),(0,[z409,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z410,z4,z5,z6]),(0,[z13,z1,z7,z2,z4,z5,z133]),(0,[z1,z7,z2,z411,z4,z5,z6])],[(0,[z1,z7,z2,z4,z5,z6,z223]),(1,[z1,z7,z2,z225,z4,z5]),(0,[z99,z7,z2,z4,z5,z6,z87]),(0,[z1,z257,z2,z31,z4,z5,z6]),(1,[z1,z7,z2,z211,z4,z5]),(1,[z1,z7,z29,z80,z5,z6]),(0,[z252,z7,z2,z4,z5,z6,z189])],[(0,[z0,z1,z2,z80,z4,z5,z6]),(0,[z117,z1,z60,z2,z4,z5,z6]),(0,[z1,z7,z193,z2,z4,z5,z6]),(0,[z226,z1,z7,z2,z27,z4,z6]),(0,[z244,z1,z7,z151,z2,z4,z5]),(0,[z13,z1,z7,z2,z4,z5,z12]),(0,[z7,z2,z4,z5,z6,z36,z46])],[(0,[z0,z1,z2,z4,z130,z5,z6]),(0,[z1,z7,z2,z4,z5,z412,z6]),(0,[z1,z7,z2,z31,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z413])],[(0,[z414,z1,z7,z2,z4,z5,z6]),(0,[z106,z1,z2,z31,z4,z5,z6]),(0,[z1,z415,z7,z2,z4,z5,z6])],[(0,[z18,z1,z146,z2,z4,z5,z6]),(0,[z18,z1,z2,z4,z5,z136,z6]),(0,[z49,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z416,z4,z5,z6])],[(1,[z1,z7,z20,z2,z5,z6]),(0,[z124,z1,z7,z2,z31,z4,z6]),(0,[z417,z1,z7,z2,z4,z5,z6]),(0,[z1,z41,z7,z2,z4,z5,z6])],[(0,[z226,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z418,z5,z6]),(0,[z79,z1,z7,z2,z4,z149,z6]),(0,[z1,z7,z419,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z17,z5,z6]),(1,[z1,z7,z2,z4,z402,z6]),(0,[z1,z420,z2,z4,z81,z5,z6]),(1,[z49,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z421,z4,z5,z6]),(0,[z1,z422,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z423,z5,z6]),(1,[z1,z7,z2,z5,z424,z6])],[(0,[z132,z18,z1,z2,z4,z5,z6]),(0,[z0,z1,z191,z2,z4,z5,z6]),(0,[z1,z7,z425,z2,z4,z5,z6]),(0,[z1,z194,z7,z2,z4,z5,z6]),(0,[z1,z7,z426,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z149,z6])],[(0,[z427,z1,z7,z2,z4,z5,z6]),(0,[z44,z7,z2,z4,z5,z89,z6]),(0,[z327,z1,z7,z2,z5,z85,z6]),(0,[z1,z7,z2,z4,z5,z6,z428]),(0,[z1,z7,z2,z4,z429,z5,z6]),(0,[z1,z9,z2,z4,z68,z5,z6]),(0,[z1,z7,z2,z4,z5,z430,z6]),(0,[z1,z7,z2,z27,z4,z6,z189])],[(0,[z1,z7,z142,z2,z31,z5,z6]),(0,[z13,z1,z9,z2,z4,z5,z6])],[(0,[z0,z18,z1,z2,z4,z5,z6]),(0,[z18,z1,z2,z4,z5,z179,z6]),(1,[z1,z60,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z431]),(0,[z1,z7,z2,z4,z159,z5,z6]),(0,[z1,z7,z23,z4,z74,z5,z6]),(0,[z432,z1,z7,z2,z4,z5,z6]),(0,[z433,z1,z7,z2,z4,z5,z6])],[(0,[z386,z18,z1,z2,z4,z5,z6]),(0,[z18,z1,z257,z2,z4,z5,z6]),(0,[z1,z7,z2,z434,z4,z5,z6]),(1,[z58,z1,z2,z4,z5,z6]),(0,[z79,z1,z7,z10,z4,z5,z6]),(0,[z1,z7,z435,z2,z4,z5,z6]),(0,[z1,z7,z155,z4,z74,z5,z6]),(0,[z1,z7,z2,z4,z5,z436,z46])],[(0,[z0,z1,z437,z2,z4,z5,z6]),(0,[z28,z1,z7,z2,z97,z5,z6]),(0,[z21,z1,z2,z31,z4,z5,z6]),(0,[z1,z7,z151,z4,z5,z6,z190])],[(0,[z18,z1,z2,z32,z4,z5,z6]),(0,[z1,z7,z2,z38,z4,z5,z6]),(0,[z1,z2,z31,z4,z81,z5,z6]),(1,[z99,z7,z2,z4,z5,z87]),(0,[z1,z7,z2,z4,z328,z6,z87]),(0,[z1,z2,z31,z63,z4,z5,z6]),(0,[z1,z7,z2,z4,z438,z5,z6])]],
   [[(0,[z439,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z440,z6]),(0,[z16,z21,z1,z7,z2,z5,z6]),(0,[z1,z7,z441,z2,z4,z5,z6]),(0,[z49,z7,z2,z31,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z442])],[(0,[z1,z7,z2,z443,z4,z5,z6]),(0,[z1,z2,z4,z387,z5,z85,z6]),(0,[z1,z420,z7,z2,z4,z5,z6]),(0,[z444,z1,z7,z2,z4,z5,z6]),(0,[z1,z2,z31,z4,z445,z5,z6]),(0,[z1,z7,z2,z4,z5,z446,z6]),(0,[z79,z1,z7,z2,z4,z74,z6])],[(0,[z79,z1,z7,z4,z5,z149,z6]),(0,[z1,z7,z151,z2,z4,z5,z192]),(0,[z1,z7,z2,z4,z5,z447,z6])],[(0,[z28,z7,z2,z4,z97,z5,z6]),(0,[z1,z448,z9,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z449,z5,z6]),(0,[z1,z22,z7,z2,z5,z136,z6]),(0,[z13,z1,z2,z63,z4,z5,z6]),(0,[z1,z7,z14,z2,z4,z5,z192]),(0,[z450,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z32,z4,z134,z5])],[(0,[z1,z7,z2,z4,z5,z451,z6]),(0,[z452,z1,z7,z2,z4,z5,z6]),(0,[z1,z9,z2,z4,z5,z6,z87]),(0,[z16,z1,z2,z31,z4,z5,z6]),(0,[z453,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z454,z4,z5,z6]),(0,[z1,z7,z2,z4,z455,z5,z6])],[(0,[z1,z7,z2,z4,z5,z456,z6]),(0,[z0,z1,z151,z2,z4,z5,z6]),(1,[z1,z7,z457,z2,z5,z6]),(0,[z28,z1,z2,z31,z4,z5,z6]),(0,[z26,z244,z1,z7,z2,z4,z5]),(0,[z1,z7,z276,z2,z4,z5,z6]),(0,[z11,z1,z7,z2,z4,z64,z6]),(1,[z1,z344,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z458,z5,z6]),(0,[z0,z1,z2,z56,z4,z5,z6]),(0,[z117,z92,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z459,z5,z6])],[(0,[z18,z1,z2,z4,z74,z5,z6]),(0,[z1,z9,z2,z4,z5,z85,z6]),(0,[z1,z2,z4,z81,z5,z412,z6]),(0,[z7,z2,z382,z31,z4,z5,z6]),(0,[z1,z7,z2,z4,z460,z5,z6]),(0,[z1,z7,z2,z4,z5,z461,z6])]],
   [[(0,[z92,z1,z9,z2,z4,z5,z6]),(0,[z11,z1,z2,z4,z5,z33,z6]),(1,[z1,z7,z271,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z462,z6]),(0,[z1,z7,z2,z4,z463,z5,z6])],[(1,[z0,z18,z2,z4,z5,z6]),(0,[z117,z1,z7,z23,z4,z5,z6]),(0,[z1,z7,z464,z2,z4,z5,z6]),(0,[z7,z2,z4,z81,z5,z85,z6]),(0,[z1,z2,z31,z4,z5,z6,z465]),(0,[z1,z22,z9,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z190]),(0,[z1,z7,z2,z32,z4,z5,z114]),(0,[z1,z7,z2,z4,z5,z466,z6])],[(0,[z1,z9,z2,z4,z5,z6,z46]),(0,[z1,z7,z467,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z468,z6]),(0,[z1,z7,z2,z469,z4,z5,z6]),(0,[z79,z1,z7,z151,z4,z5,z6])],[(0,[z18,z1,z2,z140,z4,z5,z6]),(0,[z470,z1,z7,z2,z4,z5,z6]),(0,[z44,z99,z7,z2,z4,z5,z6]),(0,[z99,z1,z7,z151,z2,z4,z5]),(0,[z1,z7,z2,z4,z5,z6,z471]),(0,[z1,z2,z31,z4,z5,z6,z133]),(0,[z1,z7,z2,z4,z472,z5,z6]),(1,[z113,z1,z2,z4,z5,z6])],[(0,[z1,z7,z2,z4,z5,z6,z473]),(0,[z1,z7,z474,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z475,z5,z6]),(0,[z13,z11,z1,z2,z4,z5,z6]),(0,[z13,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z476,z4,z5,z6])],[(0,[z1,z7,z2,z4,z5,z477,z6]),(0,[z1,z7,z155,z2,z4,z74,z6]),(0,[z1,z7,z4,z74,z5,z192,z6])],[(0,[z18,z1,z23,z2,z4,z5,z6]),(0,[z1,z7,z478,z2,z4,z5,z6]),(0,[z21,z1,z7,z2,z32,z5,z6]),(0,[z1,z7,z2,z479,z4,z5,z6]),(0,[z13,z1,z7,z151,z2,z4,z5]),(1,[z1,z7,z2,z4,z5,z480]),(0,[z1,z7,z2,z4,z5,z481,z6])],[(0,[z18,z1,z155,z2,z4,z5,z6]),(0,[z0,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z173,z4,z5,z6]),(0,[z1,z7,z2,z482,z4,z5,z6]),(0,[z1,z483,z7,z2,z4,z5,z6])]],
   [[(0,[z28,z18,z1,z2,z4,z5,z6]),(0,[z18,z1,z2,z4,z97,z5,z6]),(0,[z374,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z20,z2,z140,z5,z6]),(0,[z484,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z485]),(0,[z1,z7,z276,z2,z31,z5,z6]),(0,[z1,z9,z2,z4,z5,z192,z6]),(0,[z1,z7,z2,z4,z486,z5,z6])],[(0,[z487,z1,z7,z2,z4,z5,z6]),(0,[z196,z1,z7,z2,z4,z5,z6])],[(0,[z1,z7,z474,z2,z140,z4,z5]),(0,[z1,z7,z2,z127,z4,z5,z6]),(0,[z1,z154,z7,z2,z4,z5,z6])],[(0,[z1,z7,z2,z488,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z87]),(0,[z244,z1,z7,z2,z4,z134,z5]),(0,[z1,z489,z2,z4,z5,z89,z6]),(0,[z1,z155,z2,z31,z4,z5,z6]),(0,[z1,z7,z2,z4,z490,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z491]),(0,[z1,z7,z4,z5,z178,z6,z46])],[(0,[z1,z147,z9,z2,z4,z5,z6]),(0,[z1,z9,z2,z4,z5,z89,z6]),(0,[z1,z448,z7,z2,z4,z5,z6]),(0,[z492,z1,z7,z2,z4,z5,z6])],[(0,[z1,z493,z7,z2,z4,z5,z6]),(0,[z1,z2,z31,z4,z130,z5,z6]),(0,[z132,z1,z9,z2,z4,z5,z6]),(0,[z106,z1,z7,z2,z5,z136,z6]),(0,[z1,z7,z2,z494,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z495,z6]),(0,[z1,z7,z14,z4,z5,z192,z6]),(0,[z1,z2,z4,z5,z347,z6,z189])],[(0,[z18,z1,z144,z2,z4,z5,z6]),(0,[z1,z7,z2,z496,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z85,z6]),(0,[z1,z7,z2,z4,z84,z5,z6]),(0,[z1,z7,z2,z4,z5,z497,z6]),(0,[z7,z2,z4,z81,z5,z89,z6]),(0,[z1,z51,z7,z271,z4,z5,z6]),(0,[z1,z7,z143,z2,z4,z5,z6]),(0,[z1,z24,z7,z2,z4,z5,z6]),(1,[z1,z7,z326,z4,z5,z6])],[(0,[z0,z1,z2,z4,z134,z5,z6]),(0,[z1,z498,z7,z2,z4,z5,z6]),(0,[z499,z1,z7,z2,z4,z5,z6]),(0,[z1,z9,z2,z500,z4,z5,z6]),(0,[z1,z7,z501,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z502,z6])]],
   [[(0,[z18,z1,z2,z4,z5,z149,z6]),(0,[z18,z1,z2,z4,z64,z5,z6]),(0,[z18,z1,z2,z4,z5,z12,z6]),(0,[z0,z1,z9,z2,z4,z5,z6]),(0,[z1,z7,z2,z503,z4,z5,z6]),(0,[z1,z7,z2,z239,z5,z6,z87]),(1,[z1,z2,z4,z5,z6,z363]),(0,[z1,z23,z2,z31,z4,z5,z6]),(0,[z1,z9,z2,z4,z5,z6,z189]),(0,[z1,z7,z2,z504,z4,z5,z6])],[(0,[z1,z7,z2,z4,z505,z5,z6]),(0,[z92,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z506]),(0,[z507,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z46])],[(0,[z1,z7,z2,z4,z5,z508,z6]),(0,[z1,z9,z390,z2,z4,z5,z6]),(0,[z1,z22,z7,z2,z4,z5,z6]),(0,[z1,z23,z259,z2,z4,z5,z6]),(0,[z509,z1,z7,z2,z4,z5,z6]),(0,[z1,z510,z7,z2,z4,z5,z6])],[(0,[z18,z1,z2,z27,z4,z5,z6]),(1,[z1,z215,z2,z4,z5,z6]),(0,[z1,z7,z511,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z512]),(0,[z1,z489,z7,z2,z4,z5,z6]),(0,[z106,z1,z9,z2,z4,z5,z6]),(0,[z1,z7,z513,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z514,z6]),(0,[z1,z515,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z516,z4,z5,z6])],[(0,[z517,z0,z1,z2,z4,z5,z6]),(0,[z1,z191,z2,z31,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z518,z6]),(0,[z519,z1,z7,z2,z4,z5,z6]),(0,[z520,z1,z7,z2,z4,z5,z6]),(1,[z92,z7,z191,z4,z5,z6]),(1,[z1,z7,z4,z5,z313,z6]),(0,[z1,z9,z29,z2,z4,z5,z6])],[(0,[z521,z18,z1,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z522,z6])],[(0,[z1,z2,z31,z90,z4,z5,z6]),(0,[z523,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z524,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z192,z6])]],
   [[(0,[z0,z1,z2,z63,z4,z5,z6]),(0,[z525,z1,z7,z2,z4,z5,z6]),(0,[z526,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z527,z4,z5,z6]),(0,[z1,z7,z2,z80,z5,z136,z6]),(0,[z1,z7,z2,z528,z4,z5,z6]),(0,[z1,z7,z144,z2,z4,z5,z114]),(1,[z1,z7,z144,z2,z5,z136])],[(0,[z1,z7,z2,z4,z5,z6,z529]),(0,[z1,z7,z2,z530,z4,z5,z6]),(0,[z531,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z532,z5,z6]),(0,[z1,z7,z2,z4,z533,z5,z6]),(0,[z1,z7,z2,z5,z424,z6,z189])],[(0,[z1,z7,z2,z224,z140,z4,z6]),(0,[z1,z7,z2,z4,z5,z534,z6]),(0,[z1,z535,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z81,z5,z6]),(1,[z1,z168,z2,z31,z4,z5]),(0,[z1,z7,z536,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z537,z6])],[(0,[z1,z7,z2,z4,z538,z5,z6]),(0,[z226,z1,z7,z2,z4,z81,z6]),(0,[z1,z7,z2,z4,z5,z89,z6]),(0,[z1,z7,z2,z4,z539,z5,z6]),(0,[z1,z7,z2,z4,z540,z5,z6]),(0,[z1,z541,z7,z2,z4,z5,z6])],[(0,[z1,z7,z2,z4,z542,z5,z6]),(0,[z117,z1,z7,z4,z5,z192,z6]),(0,[z7,z2,z173,z4,z97,z5,z6]),(0,[z1,z7,z2,z4,z445,z5,z6]),(0,[z1,z151,z312,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z543])],[(0,[z1,z147,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z544,z5,z6]),(0,[z184,z1,z7,z31,z4,z5,z6]),(0,[z16,z1,z7,z2,z5,z136,z6]),(1,[z1,z2,z4,z5,z6,z218])],[(0,[z132,z1,z7,z2,z4,z5,z6]),(0,[z18,z7,z191,z2,z4,z5,z6]),(0,[z1,z9,z351,z2,z4,z5,z6]),(0,[z92,z1,z7,z191,z4,z5,z6]),(0,[z92,z1,z7,z4,z74,z5,z6]),(0,[z28,z1,z7,z2,z5,z136,z6]),(0,[z1,z7,z545,z2,z4,z5,z6]),(0,[z1,z2,z31,z4,z5,z546,z6]),(1,[z1,z7,z2,z50,z4,z6]),(0,[z1,z7,z2,z500,z4,z5,z6]),(0,[z1,z547,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z548,z5,z6])],[(0,[z1,z7,z193,z2,z4,z97,z5]),(0,[z226,z1,z7,z2,z4,z85,z6]),(1,[z49,z1,z2,z4,z5,z6]),(0,[z1,z9,z2,z31,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z549]),(0,[z1,z7,z187,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z189])]],
   [[(0,[z18,z1,z2,z4,z68,z5,z6]),(0,[z1,z191,z2,z38,z4,z5,z6]),(1,[z1,z2,z4,z5,z180,z6]),(0,[z1,z9,z2,z80,z4,z5,z6]),(0,[z79,z1,z7,z4,z5,z192,z6])],[(0,[z0,z1,z7,z2,z4,z5,z6]),(0,[z0,z11,z1,z2,z4,z5,z6]),(0,[z1,z7,z80,z4,z74,z5,z6]),(0,[z1,z7,z2,z550,z4,z5,z6]),(0,[z1,z7,z2,z4,z551,z5,z6]),(0,[z552,z1,z7,z2,z4,z5,z6])],[(0,[z92,z1,z7,z140,z4,z5,z6]),(1,[z327,z1,z7,z2,z5,z6]),(0,[z1,z61,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z553]),(0,[z1,z7,z554,z2,z4,z5,z6])],[(0,[z244,z7,z2,z4,z5,z89,z6]),(0,[z16,z1,z9,z2,z4,z5,z6]),(0,[z1,z7,z555,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z556]),(0,[z1,z7,z2,z32,z130,z5,z6]),(0,[z1,z7,z2,z4,z557,z5,z6])],[(0,[z28,z1,z9,z2,z4,z5,z6]),(0,[z1,z7,z2,z558,z4,z5,z6]),(0,[z1,z7,z2,z559,z4,z5,z6]),(0,[z106,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z560,z5,z6]),(0,[z1,z7,z561,z2,z4,z5,z6])],[(0,[z79,z11,z1,z7,z2,z4,z6]),(0,[z1,z7,z2,z4,z5,z6,z217]),(0,[z562,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z563,z4,z5,z6])],[(0,[z0,z44,z1,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z392,z6]),(0,[z1,z7,z2,z564,z4,z5,z6]),(0,[z1,z565,z7,z2,z4,z5,z6]),(0,[z1,z9,z2,z4,z429,z5,z6]),(0,[z1,z9,z2,z4,z17,z5,z6]),(0,[z1,z2,z4,z5,z12,z6,z133]),(0,[z1,z7,z2,z4,z5,z6,z133]),(0,[z1,z7,z2,z4,z5,z436,z6]),(0,[z26,z1,z7,z2,z32,z4,z5])],[(0,[z1,z9,z191,z2,z4,z5,z6])]],
   [[(0,[z566,z1,z7,z2,z4,z5,z6]),(0,[z567,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z15,z4,z5,z6]),(0,[z1,z7,z2,z32,z17,z5,z6]),(0,[z1,z7,z2,z568,z4,z5,z6])],[(0,[z1,z7,z2,z4,z5,z569,z6])],[(0,[z1,z7,z570,z2,z4,z5,z6]),(0,[z1,z7,z229,z2,z4,z5,z6]),(0,[z1,z571,z9,z2,z4,z5,z6]),(0,[z572,z1,z7,z2,z4,z5,z6]),(0,[z573,z1,z7,z2,z4,z5,z6]),(0,[z1,z155,z2,z127,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z574])],[(0,[z1,z7,z2,z5,z256,z6,z87]),(0,[z1,z7,z2,z4,z575,z5,z6]),(0,[z1,z7,z2,z4,z576,z5,z6])],[(0,[z1,z7,z2,z4,z577,z5,z6]),(0,[z1,z7,z2,z225,z4,z5,z6]),(1,[z1,z9,z31,z4,z5,z6]),(0,[z578,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z144,z2,z4,z5,z136])],[(0,[z18,z1,z2,z4,z5,z85,z6]),(0,[z579,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z351,z2,z4,z5,z6]),(0,[z1,z7,z2,z580,z4,z5,z6]),(0,[z26,z1,z2,z31,z4,z5,z6]),(0,[z1,z7,z581,z2,z4,z5,z6]),(0,[z1,z7,z582,z2,z4,z5,z6])],[(0,[z18,z1,z51,z2,z4,z5,z6]),(0,[z517,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z102,z6]),(0,[z1,z22,z7,z2,z68,z5,z6])],[(1,[z1,z2,z98,z4,z5,z6]),(0,[z1,z7,z2,z80,z4,z5,z6])]],
   [[(0,[z18,z1,z2,z4,z5,z6,z46]),(0,[z583,z1,z7,z2,z4,z5,z6]),(0,[z7,z2,z4,z5,z89,z6,z87]),(0,[z1,z7,z259,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z130,z5,z6])],[(0,[z16,z226,z1,z7,z2,z4,z6]),(0,[z1,z7,z2,z4,z5,z6,z584]),(2,[z49,z2,z4,z5,z6]),(1,[z1,z94,z2,z31,z4,z5]),(0,[z1,z2,z31,z4,z134,z5,z6]),(0,[z13,z1,z257,z2,z4,z5,z6]),(0,[z1,z7,z23,z29,z4,z5,z6]),(1,[z7,z2,z4,z5,z6,z36]),(0,[z1,z7,z2,z4,z134,z5,z189])],[(0,[z18,z1,z147,z2,z4,z5,z6]),(0,[z21,z1,z7,z2,z97,z5,z6]),(0,[z1,z2,z4,z64,z5,z33,z6]),(0,[z1,z7,z23,z2,z130,z5,z6]),(0,[z1,z2,z4,z5,z6,z217,z46]),(1,[z1,z7,z2,z56,z17,z6])],[(0,[z1,z9,z151,z2,z4,z5,z6])],[(0,[z117,z1,z7,z80,z4,z5,z6]),(0,[z1,z7,z457,z2,z140,z5,z6]),(0,[z585,z1,z7,z2,z4,z5,z6]),(0,[z1,z9,z2,z56,z4,z5,z6]),(0,[z1,z7,z586,z2,z4,z5,z6]),(1,[z1,z150,z2,z4,z5,z6]),(0,[z16,z1,z7,z2,z4,z5,z6]),(1,[z1,z7,z4,z5,z395,z6])],[(0,[z28,z1,z7,z2,z4,z5,z6]),(0,[z1,z9,z2,z4,z5,z6,z190]),(0,[z1,z7,z2,z4,z5,z6,z587]),(0,[z1,z7,z2,z588,z4,z5,z6]),(0,[z1,z7,z2,z4,z17,z5,z6]),(1,[z1,z7,z100,z2,z4,z5])],[(0,[z18,z1,z2,z4,z5,z192,z6]),(0,[z1,z7,z191,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z589,z5,z6]),(1,[z1,z7,z2,z181,z4,z6]),(0,[z244,z1,z7,z2,z4,z5,z89]),(1,[z1,z31,z4,z74,z5,z6]),(0,[z1,z7,z2,z382,z4,z5,z6]),(1,[z1,z7,z2,z5,z403,z6]),(0,[z1,z7,z2,z4,z5,z424,z6])],[(0,[z1,z7,z2,z4,z5,z590,z6]),(0,[z92,z1,z7,z151,z4,z5,z6]),(0,[z79,z1,z7,z31,z4,z5,z6]),(0,[z1,z7,z2,z4,z591,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z592])]],
   [[(0,[z0,z1,z2,z4,z91,z5,z6]),(1,[z124,z1,z2,z31,z4,z6]),(1,[z7,z2,z382,z4,z5,z6]),(0,[z1,z51,z2,z4,z64,z5,z6]),(1,[z1,z257,z2,z4,z5,z12]),(0,[z1,z7,z593,z2,z4,z5,z6]),(0,[z1,z7,z326,z2,z4,z5,z6]),(0,[z1,z7,z594,z2,z4,z5,z6])],[(0,[z1,z7,z2,z201,z4,z5,z6]),(0,[z117,z18,z7,z2,z4,z5,z6]),(0,[z1,z165,z7,z2,z4,z5,z6]),(1,[z1,z7,z2,z4,z84,z5]),(0,[z1,z7,z2,z4,z5,z403,z6])],[(0,[z106,z18,z1,z2,z4,z5,z6]),(0,[z0,z1,z10,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z595,z6]),(0,[z1,z7,z2,z4,z402,z5,z6]),(0,[z1,z94,z2,z31,z4,z5,z6]),(0,[z596,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z597,z6]),(0,[z196,z7,z2,z4,z5,z6,z46]),(0,[z113,z1,z7,z2,z4,z5,z6])],[(0,[z1,z7,z437,z2,z4,z5,z6]),(0,[z0,z1,z22,z2,z4,z5,z6]),(0,[z1,z571,z7,z2,z4,z5,z6]),(0,[z99,z7,z2,z4,z81,z5,z6]),(0,[z598,z1,z7,z2,z4,z5,z6])],[(1,[z117,z18,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z33,z6]),(0,[z44,z226,z7,z2,z4,z5,z6]),(0,[z44,z1,z2,z31,z4,z5,z6]),(1,[z1,z24,z2,z4,z5,z6]),(0,[z1,z7,z2,z56,z4,z17,z6])],[(0,[z117,z79,z1,z7,z4,z5,z6]),(0,[z1,z9,z2,z173,z4,z5,z6]),(0,[z1,z7,z599,z2,z4,z5,z6])],[(0,[z18,z1,z2,z4,z5,z6,z189]),(0,[z519,z0,z1,z2,z4,z5,z6]),(1,[z1,z7,z94,z2,z4,z5]),(0,[z1,z7,z2,z600,z4,z5,z6]),(1,[z1,z312,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z601,z6])],[(0,[z602,z18,z1,z2,z4,z5,z6]),(0,[z1,z7,z2,z603,z4,z5,z6]),(0,[z1,z96,z7,z2,z4,z5,z6]),(1,[z244,z7,z2,z4,z5,z89]),(0,[z604,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z211,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z605,z6]),(0,[z1,z7,z2,z4,z5,z178,z6])]],
   [[(0,[z1,z2,z31,z4,z97,z5,z6]),(0,[z1,z276,z2,z31,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z606]),(0,[z106,z1,z7,z2,z68,z5,z6]),(0,[z1,z7,z2,z607,z4,z5,z6])],[(0,[z0,z1,z14,z2,z4,z5,z6]),(0,[z1,z7,z608,z2,z4,z5,z6]),(1,[z1,z276,z2,z31,z5,z6]),(0,[z1,z7,z2,z4,z5,z546,z6]),(0,[z1,z7,z2,z4,z609,z5,z6]),(0,[z1,z7,z144,z2,z32,z5,z6])],[(0,[z0,z117,z1,z2,z4,z5,z6]),(0,[z1,z7,z2,z610,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z6]),(0,[z1,z7,z2,z4,z5,z6,z611]),(0,[z1,z7,z2,z4,z612,z5,z6]),(0,[z1,z7,z613,z2,z4,z5,z6]),(0,[z1,z7,z151,z2,z4,z5,z6]),(0,[z26,z1,z7,z2,z4,z5,z189])],[(0,[z579,z18,z1,z2,z4,z5,z6]),(0,[z18,z1,z29,z2,z4,z5,z6]),(0,[z521,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z458,z5,z6]),(0,[z1,z7,z2,z4,z5,z614,z6]),(0,[z1,z7,z2,z4,z615,z5,z6]),(0,[z1,z7,z2,z616,z4,z5,z6]),(0,[z617,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z56,z4,z5,z6]),(0,[z1,z7,z618,z2,z4,z5,z6])],[(0,[z21,z18,z1,z2,z4,z5,z6]),(0,[z0,z28,z1,z2,z4,z5,z6]),(0,[z1,z425,z2,z140,z4,z5,z6]),(0,[z226,z1,z7,z2,z4,z134,z6]),(0,[z1,z7,z151,z2,z4,z5,z190])],[(0,[z1,z151,z2,z31,z4,z5,z6]),(0,[z1,z2,z31,z619,z4,z5,z6]),(0,[z1,z7,z14,z2,z4,z5,z190])],[(0,[z1,z7,z2,z4,z5,z620,z6]),(0,[z1,z9,z9,z2,z4,z5,z6]),(0,[z1,z257,z7,z144,z2,z4,z5]),(0,[z1,z2,z4,z5,z6,z218,z114])],[(0,[z1,z351,z2,z31,z4,z5,z6]),(0,[z184,z1,z2,z31,z4,z5,z6])]],
   [[(0,[z1,z7,z2,z4,z246,z5,z6]),(0,[z1,z2,z31,z4,z5,z6,z114]),(0,[z1,z257,z7,z2,z4,z5,z133]),(0,[z79,z1,z7,z23,z4,z5,z6]),(0,[z1,z7,z29,z2,z4,z5,z480])],[(0,[z1,z621,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z109,z5,z6]),(0,[z1,z7,z2,z4,z622,z5,z6])],[(0,[z16,z18,z1,z2,z4,z5,z6]),(0,[z1,z623,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z624,z5,z6]),(0,[z1,z257,z7,z2,z4,z5,z12])],[(0,[z1,z7,z2,z4,z5,z6,z625]),(0,[z1,z2,z31,z27,z4,z5,z6]),(0,[z626,z1,z7,z2,z4,z5,z6]),(0,[z11,z1,z51,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z627,z6])],[(0,[z18,z1,z351,z2,z4,z5,z6]),(0,[z1,z7,z2,z173,z4,z5,z6]),(0,[z628,z1,z7,z2,z4,z5,z6]),(0,[z1,z22,z2,z63,z4,z5,z6]),(0,[z13,z1,z2,z4,z64,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z629]),(0,[z1,z7,z2,z4,z5,z630,z6]),(0,[z631,z1,z7,z2,z4,z5,z6]),(1,[z1,z2,z4,z5,z347,z6])],[(1,[z18,z351,z2,z4,z5,z6]),(0,[z18,z1,z2,z31,z4,z5,z6]),(0,[z147,z7,z351,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z632]),(1,[z1,z420,z2,z4,z5,z6]),(0,[z124,z1,z2,z31,z4,z5,z6]),(0,[z1,z7,z2,z50,z31,z4,z6]),(0,[z1,z633,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z32,z4,z5,z192])],[(0,[z0,z1,z257,z2,z4,z5,z6]),(0,[z1,z9,z2,z4,z81,z5,z6]),(0,[z1,z9,z2,z63,z4,z5,z6]),(0,[z1,z7,z2,z634,z4,z5,z6]),(0,[z1,z7,z100,z2,z4,z5,z46])],[(0,[z1,z7,z2,z4,z635,z5,z6]),(0,[z1,z7,z2,z4,z5,z636,z6]),(0,[z99,z1,z7,z2,z4,z5,z89]),(0,[z1,z22,z7,z29,z2,z5,z6]),(0,[z1,z7,z151,z4,z74,z5,z6]),(0,[z1,z7,z637,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z638,z6])]],
   [[(0,[z0,z1,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z32,z4,z5,z6]),(0,[z1,z7,z2,z639,z4,z5,z6]),(0,[z640,z1,z7,z2,z4,z5,z6]),(0,[z1,z344,z23,z2,z4,z5,z6]),(1,[z1,z7,z2,z4,z5,z436])],[(0,[z566,z0,z1,z2,z4,z5,z6]),(0,[z567,z0,z1,z2,z4,z5,z6]),(0,[z105,z92,z1,z2,z4,z5,z6]),(0,[z28,z1,z7,z23,z2,z5,z6])],[(0,[z1,z7,z2,z19,z4,z5,z6]),(0,[z641,z1,z7,z2,z4,z5,z6]),(0,[z642,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z643,z2,z4,z5,z6]),(1,[z13,z1,z2,z4,z5,z133]),(0,[z1,z7,z2,z644,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z645,z6])],[(0,[z1,z257,z9,z2,z4,z5,z6]),(0,[z1,z29,z400,z2,z4,z5,z6]),(0,[z1,z7,z2,z17,z5,z136,z6])],[(0,[z1,z118,z191,z2,z4,z5,z6]),(0,[z244,z1,z7,z14,z2,z4,z5]),(0,[z1,z22,z7,z2,z63,z5,z6]),(0,[z646,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z134,z5,z6])],[(0,[z1,z647,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z648,z4,z5,z6])],[(0,[z18,z1,z2,z4,z5,z590,z6]),(1,[z18,z191,z2,z4,z5,z6]),(0,[z117,z7,z2,z140,z4,z5,z6]),(0,[z1,z9,z2,z4,z5,z6,z649]),(0,[z650,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z261])],[(0,[z1,z7,z2,z4,z5,z651,z6]),(0,[z1,z9,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z652,z4,z5,z6])]],
   [[(0,[z18,z18,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z74,z5,z6]),(0,[z166,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z653,z2,z4,z5,z6]),(0,[z1,z654,z7,z2,z4,z5,z6]),(0,[z1,z7,z655,z2,z4,z5,z6]),(0,[z1,z7,z2,z32,z4,z5,z136]),(1,[z7,z2,z4,z5,z6,z261])],[(0,[z1,z7,z656,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z657])],[(0,[z1,z7,z2,z4,z5,z518,z6]),(0,[z1,z7,z457,z2,z4,z5,z6]),(0,[z21,z1,z7,z2,z5,z136,z6]),(0,[z658,z1,z7,z2,z4,z5,z6]),(0,[z1,z9,z2,z4,z5,z6,z133]),(0,[z1,z7,z2,z659,z4,z5,z6]),(1,[z79,z1,z7,z4,z149,z6])],[(1,[z1,z2,z197,z4,z5,z6]),(0,[z1,z7,z2,z4,z660,z5,z6]),(1,[z124,z1,z7,z2,z4,z6]),(0,[z1,z7,z2,z4,z5,z661,z6]),(0,[z1,z7,z2,z662,z4,z5,z6])],[(0,[z0,z1,z2,z140,z4,z5,z6]),(1,[z300,z1,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z663,z6]),(0,[z1,z664,z7,z2,z4,z5,z6]),(0,[z1,z7,z4,z5,z395,z6,z189])],[(0,[z117,z1,z2,z31,z4,z5,z6]),(0,[z1,z7,z2,z63,z4,z5,z6])],[(1,[z105,z1,z2,z4,z5,z6]),(0,[z0,z147,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z665,z4,z5,z6]),(0,[z1,z2,z31,z4,z5,z33,z6]),(0,[z666,z1,z9,z2,z4,z5,z6]),(0,[z1,z7,z667,z2,z4,z5,z6]),(0,[z1,z7,z668,z2,z4,z5,z6]),(0,[z1,z7,z2,z32,z5,z6,z114])],[(0,[z0,z244,z1,z2,z4,z5,z6]),(0,[z117,z1,z7,z191,z4,z5,z6]),(1,[z1,z7,z639,z4,z5,z6]),(1,[z1,z7,z494,z4,z5,z6]),(0,[z1,z2,z4,z64,z5,z12,z6]),(1,[z1,z400,z2,z4,z5,z6])]],
   [[(0,[z157,z18,z1,z2,z4,z5,z6]),(0,[z0,z1,z155,z2,z4,z5,z6]),(0,[z1,z7,z639,z4,z97,z5,z6]),(0,[z21,z1,z9,z2,z4,z5,z6]),(0,[z1,z7,z669,z2,z4,z5,z6]),(0,[z670,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z671,z4,z5,z6]),(1,[z1,z51,z2,z4,z64,z6]),(0,[z1,z672,z7,z2,z4,z5,z6]),(0,[z16,z1,z7,z2,z5,z6,z46]),(0,[z26,z1,z7,z2,z27,z4,z6])],[(0,[z0,z1,z2,z4,z97,z5,z6]),(0,[z1,z7,z2,z4,z5,z673,z6]),(0,[z79,z1,z2,z31,z4,z5,z6]),(0,[z106,z1,z7,z29,z2,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z674])],[(0,[z1,z675,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z676,z5,z6]),(0,[z28,z1,z7,z2,z173,z5,z6]),(1,[z484,z1,z7,z2,z4,z6]),(0,[z677,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z130,z5,z136,z6]),(0,[z1,z7,z2,z4,z678,z5,z6])],[(0,[z18,z1,z2,z4,z5,z6,z190]),(0,[z679,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z387,z5,z6]),(0,[z680,z1,z7,z2,z4,z5,z6])],[(0,[z1,z7,z2,z4,z5,z6,z320]),(0,[z1,z9,z2,z4,z130,z5,z6]),(0,[z1,z7,z681,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z682,z6]),(0,[z1,z257,z7,z2,z4,z5,z6]),(0,[z1,z7,z144,z2,z4,z5,z192])],[(0,[z1,z7,z2,z4,z5,z683,z6]),(0,[z1,z7,z2,z4,z684,z5,z6]),(0,[z1,z7,z2,z181,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z649]),(0,[z1,z7,z2,z685,z4,z5,z6])],[(0,[z1,z7,z7,z2,z4,z5,z6]),(0,[z1,z215,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z686]),(1,[z1,z7,z229,z4,z5,z6]),(0,[z687,z1,z7,z2,z4,z5,z6]),(0,[z106,z1,z7,z2,z63,z5,z6]),(0,[z1,z257,z7,z151,z2,z4,z5]),(0,[z1,z7,z2,z4,z5,z6,z480]),(0,[z1,z7,z2,z4,z688,z5,z6])],[(0,[z0,z1,z144,z2,z4,z5,z6]),(0,[z92,z7,z191,z2,z4,z5,z6]),(1,[z1,z2,z4,z5,z412,z6]),(1,[z1,z2,z31,z4,z5,z6]),(0,[z1,z7,z168,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z465]),(0,[z106,z11,z1,z2,z4,z5,z6]),(0,[z1,z7,z2,z689,z4,z5,z6]),(0,[z16,z1,z7,z2,z4,z6,z46]),(0,[z1,z7,z2,z219,z4,z5,z6])]],
   [[(0,[z117,z18,z1,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z690,z5,z6]),(1,[z1,z489,z2,z4,z5,z6]),(0,[z1,z2,z31,z4,z5,z136,z6]),(0,[z1,z7,z2,z619,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z691])],[(0,[z0,z1,z2,z4,z5,z6,z114]),(0,[z0,z1,z2,z4,z64,z5,z6]),(0,[z0,z1,z2,z4,z5,z12,z6]),(0,[z99,z26,z1,z7,z2,z4,z5]),(0,[z1,z14,z2,z31,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z692]),(0,[z1,z7,z2,z15,z5,z6,z133]),(0,[z1,z7,z2,z4,z5,z6,z693]),(0,[z300,z1,z2,z4,z5,z6,z46]),(0,[z694,z1,z7,z2,z4,z5,z6])],[(0,[z695,z1,z7,z2,z4,z5,z6]),(0,[z11,z1,z2,z31,z4,z5,z6]),(0,[z1,z7,z330,z2,z4,z5,z6]),(1,[z1,z7,z2,z4,z5,z260]),(0,[z1,z7,z2,z4,z696,z5,z6])],[(0,[z18,z1,z2,z173,z4,z5,z6]),(0,[z21,z1,z7,z29,z2,z5,z6]),(0,[z697,z1,z7,z2,z4,z5,z6])],[(0,[z602,z1,z7,z2,z4,z5,z6]),(0,[z0,z1,z2,z27,z4,z5,z6]),(0,[z1,z7,z2,z698,z4,z5,z6]),(0,[z44,z1,z7,z2,z56,z4,z6]),(0,[z226,z7,z2,z4,z81,z5,z6]),(0,[z1,z7,z2,z4,z5,z6,z699]),(0,[z1,z150,z7,z2,z4,z5,z6])],[(0,[z18,z1,z2,z4,z5,z6,z87]),(1,[z1,z425,z2,z4,z5,z6]),(1,[z1,z7,z474,z2,z4,z5]),(0,[z44,z79,z1,z7,z2,z4,z6]),(0,[z99,z1,z7,z14,z2,z4,z5]),(0,[z244,z1,z2,z31,z4,z5,z6]),(0,[z1,z51,z7,z494,z4,z5,z6])],[(0,[z1,z700,z7,z2,z4,z5,z6]),(1,[z166,z1,z7,z2,z4,z6]),(0,[z1,z7,z2,z701,z4,z5,z6]),(0,[z1,z7,z2,z4,z702,z5,z6]),(0,[z1,z7,z2,z703,z4,z5,z6]),(0,[z1,z704,z7,z2,z4,z5,z6])],[(0,[z705,z1,z7,z2,z4,z5,z6]),(0,[z1,z7,z123,z2,z4,z5,z6]),(0,[z484,z1,z7,z2,z4,z97,z6]),(0,[z44,z1,z7,z2,z27,z4,z6]),(1,[z1,z142,z2,z31,z5,z6]),(0,[z666,z1,z7,z2,z4,z5,z6]),(0,[z1,z706,z7,z2,z4,z5,z6]),(0,[z1,z7,z29,z2,z130,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z117,z18,z4,z74,z5,z6]),(0,[z1,z2,z707,z4,z5,z6]),(0,[z124,z1,z9,z31,z4,z6]),(0,[z1,z2,z31,z5,z708,z6]),(0,[z1,z709,z2,z4,z5,z6]),(0,[z237,z1,z326,z4,z5,z6])],[(0,[z18,z570,z2,z4,z5,z6])],[(0,[z166,z1,z2,z31,z4,z6]),(0,[z92,z7,z4,z5,z356,z6]),(0,[z1,z86,z2,z5,z256,z6]),(0,[z1,z9,z50,z31,z4,z6]),(0,[z1,z7,z2,z710,z5,z6]),(0,[z1,z312,z4,z74,z5,z6]),(0,[z450,z1,z7,z2,z32,z5])],[(0,[z1,z7,z2,z27,z4,z431]),(0,[z49,z7,z94,z2,z4,z5]),(0,[z1,z9,z2,z32,z5,z114])],[(0,[z1,z711,z2,z4,z5,z6]),(0,[z0,z1,z177,z4,z5,z6]),(0,[z28,z7,z34,z2,z5,z6])],[(0,[z117,z49,z2,z4,z5,z6]),(0,[z1,z712,z7,z2,z4,z5]),(0,[z1,z50,z31,z4,z74,z6]),(0,[z1,z7,z4,z5,z178,z6]),(0,[z1,z7,z2,z4,z713,z6])],[(0,[z18,z2,z4,z5,z6,z36]),(0,[z166,z1,z215,z2,z4,z6]),(0,[z1,z7,z2,z4,z5,z714]),(0,[z1,z7,z2,z4,z715,z6]),(0,[z1,z7,z229,z239,z5,z6]),(0,[z1,z7,z4,z716,z149,z6]),(0,[z1,z7,z2,z55,z5,z190]),(0,[z1,z717,z2,z4,z5,z6]),(0,[z1,z718,z2,z4,z5,z6])],[(0,[z44,z18,z2,z4,z85,z6]),(0,[z1,z9,z19,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z260]),(0,[z719,z7,z2,z4,z5,z6])],[(0,[z184,z124,z1,z31,z4,z6]),(0,[z13,z1,z142,z2,z5,z6])],[(0,[z69,z1,z9,z4,z5,z6]),(0,[z1,z720,z2,z4,z5,z6]),(0,[z124,z1,z7,z94,z2,z4]),(0,[z13,z1,z2,z4,z5,z133])],[(0,[z117,z7,z19,z4,z5,z6]),(0,[z0,z1,z474,z2,z4,z5])],[(1,[z1,z168,z142,z2,z5]),(0,[z1,z7,z2,z721,z5,z6])],[(0,[z18,z1,z142,z2,z5,z6]),(0,[z1,z7,z123,z4,z5,z6]),(0,[z1,z722,z2,z4,z5,z6]),(0,[z113,z1,z2,z32,z5,z6])],[(0,[z1,z7,z723,z4,z5,z6]),(0,[z18,z2,z382,z4,z5,z6]),(0,[z0,z1,z276,z2,z5,z6]),(0,[z0,z1,z2,z15,z5,z6]),(0,[z28,z7,z2,z684,z5,z6]),(0,[z1,z7,z225,z639,z4,z5]),(0,[z1,z724,z31,z4,z5,z6]),(0,[z1,z31,z4,z5,z462,z6]),(0,[z1,z9,z177,z4,z5,z6]),(0,[z1,z7,z23,z725,z5,z6]),(0,[z1,z7,z2,z726,z5,z6])],[(0,[z727,z1,z2,z4,z5,z6]),(0,[z1,z728,z2,z4,z5,z6]),(0,[z1,z729,z2,z4,z5,z6])],[(0,[z166,z1,z425,z2,z4,z6]),(0,[z1,z2,z730,z4,z5,z6]),(0,[z44,z7,z2,z701,z4,z6]),(0,[z1,z9,z2,z5,z256,z6]),(0,[z1,z187,z2,z4,z5,z6]),(0,[z1,z731,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z732])]],
   [[(0,[z1,z733,z2,z19,z4,z5]),(0,[z117,z166,z7,z140,z4,z6]),(0,[z1,z2,z4,z5,z734,z6]),(0,[z79,z1,z7,z168,z4,z5]),(0,[z1,z9,z2,z4,z5,z260])],[(0,[z49,z147,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z735]),(0,[z79,z1,z7,z4,z149,z6]),(0,[z1,z7,z4,z5,z192,z288])],[(0,[z18,z437,z2,z4,z5,z6])],[(0,[z117,z140,z31,z4,z5,z6]),(0,[z1,z9,z474,z2,z4,z5]),(0,[z1,z2,z736,z4,z5,z6]),(0,[z1,z2,z4,z737,z5,z6]),(0,[z49,z2,z4,z5,z738,z6])],[(0,[z1,z172,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z739,z6]),(0,[z1,z7,z4,z5,z740,z6]),(0,[z1,z7,z5,z256,z102,z6]),(0,[z1,z168,z2,z619,z4,z5]),(0,[z1,z7,z23,z591,z5,z6]),(0,[z16,z1,z7,z178,z6,z46]),(0,[z1,z7,z2,z17,z5,z436]),(0,[z1,z7,z2,z32,z5,z114])],[(0,[z18,z1,z2,z5,z148,z6]),(0,[z741,z1,z2,z4,z5,z6]),(0,[z18,z2,z4,z5,z601,z6]),(0,[z1,z2,z4,z5,z742,z6]),(1,[z49,z94,z2,z4,z5]),(0,[z743,z7,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z217])],[(0,[z18,z1,z744,z4,z5,z6]),(0,[z1,z9,z276,z2,z5,z6]),(0,[z1,z9,z2,z15,z5,z6]),(0,[z11,z1,z494,z4,z5,z6]),(1,[z13,z1,z2,z15,z5]),(0,[z1,z7,z745,z2,z5,z6]),(0,[z1,z177,z4,z5,z6,z217]),(0,[z1,z7,z326,z5,z424,z6])],[(0,[z1,z7,z2,z225,z4,z402]),(0,[z1,z7,z2,z4,z5,z746])],[(0,[z0,z1,z2,z4,z5,z747]),(0,[z1,z748,z2,z4,z5,z6]),(0,[z44,z28,z16,z7,z2,z6]),(0,[z1,z2,z4,z5,z6,z749])],[(0,[z117,z18,z151,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z750]),(0,[z1,z7,z2,z4,z5,z751])],[(0,[z18,z2,z616,z4,z5,z6]),(0,[z18,z1,z2,z55,z5,z6]),(0,[z1,z2,z4,z64,z518,z6]),(0,[z1,z2,z752,z4,z5,z6]),(0,[z404,z1,z7,z151,z4,z5])],[(0,[z244,z18,z2,z4,z5,z89]),(0,[z1,z2,z4,z5,z753,z6]),(0,[z184,z1,z276,z31,z5,z6])],[(0,[z1,z9,z689,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z754])],[(0,[z1,z2,z4,z5,z755,z6]),(0,[z1,z7,z756,z2,z4,z5])],[(0,[z1,z19,z4,z74,z5,z6]),(0,[z1,z7,z2,z4,z757,z6]),(0,[z1,z7,z2,z4,z758,z6]),(0,[z1,z759,z2,z4,z5,z6]),(0,[z1,z7,z177,z4,z5,z6]),(1,[z1,z7,z2,z760,z4])],[(0,[z1,z7,z2,z761,z5,z6]),(0,[z1,z9,z681,z4,z5,z6])]],
   [[(0,[z1,z2,z4,z762,z5,z6]),(0,[z166,z1,z7,z457,z2,z6]),(0,[z1,z7,z2,z4,z763,z6]),(0,[z1,z7,z2,z5,z256,z6]),(0,[z1,z259,z2,z4,z5,z6])],[(0,[z1,z7,z2,z4,z5,z260]),(0,[z764,z1,z7,z2,z4,z6])],[(0,[z18,z1,z193,z2,z4,z5]),(0,[z49,z29,z2,z4,z5,z6]),(0,[z7,z2,z4,z5,z765,z6]),(0,[z766,z1,z2,z4,z5,z6])],[(0,[z1,z7,z151,z4,z5,z232]),(0,[z1,z123,z722,z4,z5,z6]),(0,[z44,z7,z2,z4,z84,z85]),(0,[z79,z11,z1,z31,z4,z6]),(0,[z1,z9,z703,z4,z5,z6]),(1,[z106,z1,z2,z211,z5]),(0,[z1,z767,z2,z4,z5,z6])],[(0,[z7,z2,z768,z4,z5,z6]),(0,[z1,z7,z474,z2,z4,z5]),(0,[z44,z2,z31,z4,z85,z6]),(0,[z1,z7,z4,z769,z5,z6]),(0,[z1,z250,z2,z4,z5,z6])],[(0,[z596,z18,z2,z4,z5,z6]),(0,[z166,z1,z7,z139,z2,z4]),(0,[z49,z2,z50,z4,z5,z6]),(0,[z1,z7,z2,z770,z4,z5]),(0,[z7,z100,z2,z4,z5,z36])],[(0,[z16,z18,z1,z2,z6,z46]),(0,[z1,z2,z771,z4,z5,z6]),(0,[z1,z25,z31,z4,z5,z6]),(0,[z124,z1,z2,z63,z4,z6])],[(0,[z1,z7,z772,z4,z5,z6]),(0,[z1,z7,z276,z2,z5,z6]),(0,[z1,z7,z2,z15,z5,z6])],[(0,[z1,z7,z773,z4,z5,z6]),(0,[z244,z1,z7,z2,z4,z328]),(0,[z1,z2,z4,z64,z6,z691])],[(0,[z49,z142,z2,z4,z5,z6]),(0,[z49,z2,z4,z5,z111,z6])],[(0,[z1,z41,z2,z4,z5,z6]),(0,[z774,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z52,z5,z6]),(0,[z1,z7,z4,z74,z233,z6]),(0,[z1,z2,z225,z98,z4,z5]),(0,[z1,z86,z2,z4,z328,z6]),(0,[z775,z1,z2,z31,z4,z6]),(0,[z7,z2,z382,z50,z4,z6])],[(0,[z1,z7,z2,z776,z5,z6]),(0,[z18,z647,z2,z4,z5,z6]),(0,[z1,z777,z2,z4,z5,z6]),(0,[z49,z2,z31,z4,z5,z6]),(0,[z124,z1,z2,z4,z546,z6]),(0,[z1,z2,z31,z5,z424,z6])],[(0,[z26,z18,z1,z2,z27,z4]),(0,[z105,z1,z2,z778,z5,z6]),(0,[z779,z1,z2,z4,z5,z6]),(0,[z780,z1,z2,z4,z5,z6])],[(0,[z105,z1,z94,z2,z4,z5]),(0,[z1,z142,z31,z74,z5,z6]),(0,[z1,z257,z2,z4,z5,z213]),(0,[z1,z7,z2,z781,z5,z6])],[(0,[z28,z1,z7,z2,z5,z260]),(0,[z1,z61,z7,z2,z4,z5]),(0,[z244,z515,z7,z2,z4,z5]),(0,[z1,z2,z50,z4,z64,z6]),(0,[z782,z1,z7,z4,z5,z6])]],
   [[(0,[z1,z783,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z784,z6]),(0,[z1,z7,z155,z488,z4,z6]),(0,[z1,z785,z2,z4,z5,z6])],[(0,[z1,z7,z768,z4,z5,z6]),(0,[z79,z1,z31,z4,z149,z6]),(0,[z1,z7,z2,z32,z5,z269])],[(0,[z1,z786,z2,z19,z5,z6]),(0,[z1,z7,z2,z4,z5,z747]),(0,[z49,z1,z94,z2,z4,z5]),(0,[z1,z787,z2,z31,z5,z6]),(0,[z94,z2,z382,z31,z4,z5]),(0,[z1,z7,z80,z5,z6,z553]),(0,[z507,z79,z1,z7,z4,z6])],[(0,[z1,z7,z2,z4,z5,z750]),(0,[z1,z230,z31,z4,z5,z6]),(0,[z1,z2,z4,z788,z5,z6])],[(0,[z117,z2,z19,z4,z5,z6]),(0,[z1,z2,z4,z789,z5,z6]),(0,[z1,z2,z4,z5,z6,z790]),(0,[z49,z142,z2,z31,z5,z6]),(0,[z1,z9,z2,z52,z5,z6]),(0,[z1,z7,z791,z4,z5,z6])],[(0,[z18,z1,z20,z2,z5,z6]),(0,[z18,z309,z2,z4,z5,z6]),(0,[z0,z1,z123,z4,z5,z6]),(0,[z1,z7,z2,z792,z4,z5]),(0,[z26,z49,z2,z4,z5,z6]),(0,[z49,z2,z4,z159,z5,z6]),(0,[z1,z9,z103,z4,z5,z6]),(0,[z1,z51,z271,z4,z64,z6])],[(0,[z0,z1,z23,z130,z5,z6]),(0,[z2,z31,z4,z793,z5,z6]),(0,[z124,z1,z168,z2,z4,z5]),(0,[z1,z31,z4,z5,z569,z6]),(0,[z1,z7,z168,z142,z2,z5])],[(0,[z117,z18,z4,z5,z192,z6]),(0,[z28,z7,z2,z648,z5,z6]),(0,[z1,z61,z2,z4,z387,z5]),(0,[z7,z2,z4,z5,z794,z87])],[(0,[z1,z86,z2,z4,z5,z6]),(0,[z28,z7,z2,z795,z5,z6]),(0,[z1,z796,z2,z4,z5,z6]),(0,[z113,z1,z2,z32,z4,z5]),(0,[z797,z1,z2,z4,z5,z6])],[(0,[z117,z1,z19,z4,z5,z6]),(0,[z1,z7,z2,z4,z798,z6]),(0,[z1,z7,z799,z2,z4,z5]),(0,[z244,z7,z376,z2,z4,z5]),(0,[z1,z7,z800,z4,z5,z6])],[(0,[z404,z18,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z801,z6]),(0,[z1,z7,z802,z2,z4,z5]),(0,[z124,z49,z2,z31,z4,z6]),(0,[z1,z168,z142,z2,z5,z6]),(0,[z7,z168,z2,z382,z4,z5]),(0,[z1,z803,z2,z4,z5,z6]),(0,[z1,z7,z160,z2,z5,z136]),(0,[z79,z1,z312,z4,z5,z6])],[(0,[z1,z2,z224,z31,z4,z6]),(0,[z1,z31,z4,z5,z102,z6]),(0,[z1,z168,z2,z4,z5,z133])],[(0,[z0,z1,z2,z4,z5,z6]),(0,[z1,z7,z2,z804,z5,z6]),(0,[z69,z1,z805,z4,z5,z6]),(0,[z1,z9,z2,z4,z806,z6])],[(0,[z1,z2,z4,z5,z6,z807]),(0,[z0,z1,z2,z32,z5,z114]),(0,[z1,z2,z4,z5,z392,z133]),(0,[z0,z124,z1,z2,z4,z6]),(0,[z1,z808,z2,z4,z5,z6]),(0,[z1,z2,z50,z31,z4,z6])],[(0,[z1,z7,z809,z4,z5,z6]),(0,[z327,z1,z194,z2,z5,z6]),(0,[z1,z7,z2,z84,z5,z148]),(0,[z1,z810,z2,z4,z5,z6]),(0,[z300,z1,z2,z4,z5,z436]),(0,[z1,z7,z2,z27,z760,z4])],[(0,[z1,z7,z2,z4,z5,z811]),(0,[z1,z194,z2,z5,z148,z6]),(0,[z1,z2,z387,z5,z148,z6]),(0,[z1,z7,z2,z32,z702,z5]),(0,[z1,z9,z2,z4,z812,z6]),(0,[z1,z9,z23,z130,z5,z6]),(0,[z1,z2,z4,z5,z6,z813])]],
   [[(0,[z0,z1,z2,z4,z5,z814]),(0,[z1,z815,z2,z4,z5,z6]),(0,[z1,z7,z80,z725,z5,z6])],[(0,[z1,z2,z4,z5,z6,z816]),(0,[z79,z1,z7,z564,z4,z6]),(0,[z666,z1,z31,z4,z5,z6]),(0,[z124,z1,z31,z4,z74,z6])],[(0,[z1,z2,z19,z4,z5,z6]),(0,[z1,z7,z2,z5,z817,z6]),(0,[z1,z818,z2,z4,z5,z6]),(0,[z49,z2,z4,z5,z6,z190]),(0,[z1,z7,z2,z4,z5,z819]),(0,[z1,z2,z219,z5,z347,z6])],[(0,[z1,z7,z2,z4,z5,z820]),(0,[z1,z2,z50,z4,z159,z6]),(0,[z1,z7,z2,z219,z134,z5]),(0,[z252,z7,z2,z219,z5,z6])],[(0,[z16,z1,z9,z2,z6,z46]),(0,[z1,z2,z821,z4,z5,z6])],[(0,[z1,z9,z2,z4,z5,z6]),(0,[z1,z7,z2,z52,z5,z6]),(0,[z822,z7,z2,z4,z5,z6]),(0,[z823,z1,z2,z4,z5,z6])],[(0,[z18,z1,z2,z824,z4,z5]),(0,[z1,z9,z146,z4,z5,z6]),(0,[z1,z7,z457,z2,z224,z6]),(0,[z1,z7,z825,z4,z5,z6]),(0,[z44,z327,z7,z2,z5,z6]),(0,[z826,z1,z2,z4,z5,z6])],[(0,[z1,z827,z2,z19,z5,z6]),(0,[z0,z1,z2,z4,z757,z6]),(0,[z69,z1,z7,z4,z84,z5]),(0,[z828,z1,z7,z2,z5,z6]),(0,[z49,z7,z142,z2,z5,z6]),(0,[z1,z829,z2,z4,z5,z6])],[(0,[z117,z9,z140,z4,z5,z6]),(0,[z1,z2,z4,z5,z830,z6]),(0,[z13,z1,z2,z4,z5,z649])],[(0,[z0,z1,z2,z5,z256,z6]),(1,[z44,z7,z2,z4,z84]),(0,[z79,z49,z7,z4,z5,z6]),(0,[z11,z1,z168,z2,z4,z5]),(0,[z1,z672,z31,z4,z5,z6]),(0,[z831,z1,z2,z4,z5,z6])],[(0,[z1,z832,z2,z4,z5,z6]),(0,[z1,z96,z2,z225,z4,z5]),(0,[z1,z2,z31,z239,z5,z6]),(0,[z1,z7,z4,z74,z318,z6]),(0,[z1,z7,z14,z52,z5,z192])],[(0,[z833,z1,z2,z4,z5,z6]),(0,[z1,z7,z834,z4,z5,z6]),(0,[z16,z1,z2,z31,z6,z46]),(0,[z1,z7,z142,z94,z2,z5]),(0,[z26,z1,z9,z2,z27,z4]),(0,[z252,z237,z2,z4,z5,z6])],[(0,[z49,z2,z4,z5,z6,z87]),(0,[z1,z9,z2,z211,z4,z5])],[(0,[z1,z7,z2,z4,z806,z6]),(0,[z585,z1,z7,z2,z32,z5]),(0,[z99,z86,z2,z4,z5,z87]),(0,[z1,z2,z835,z4,z5,z6]),(0,[z836,z1,z2,z4,z5,z6])],[(0,[z1,z2,z837,z4,z5,z6]),(0,[z1,z7,z838,z2,z4,z5]),(0,[z1,z7,z2,z839,z5,z6]),(0,[z106,z1,z2,z460,z5,z6]),(0,[z1,z840,z2,z4,z5,z6]),(0,[z1,z41,z2,z4,z5,z480]),(0,[z7,z2,z219,z5,z6,z261])],[(0,[z18,z60,z2,z4,z5,z6]),(0,[z1,z2,z4,z841,z5,z6]),(0,[z1,z7,z2,z328,z256,z6]),(0,[z1,z2,z842,z31,z4,z6]),(0,[z1,z9,z581,z4,z5,z6]),(0,[z106,z1,z2,z788,z5,z6])]],
   [[(0,[z1,z7,z2,z4,z812,z6]),(0,[z843,z1,z7,z2,z4,z5]),(0,[z1,z9,z168,z31,z4,z5]),(0,[z1,z343,z7,z2,z32,z5]),(0,[z1,z7,z23,z130,z5,z6])],[(0,[z79,z49,z2,z4,z5,z6]),(0,[z7,z94,z2,z382,z4,z5]),(0,[z1,z2,z844,z4,z5,z6]),(0,[z1,z845,z2,z4,z5,z6]),(0,[z1,z7,z2,z32,z335,z5])],[(0,[z117,z7,z34,z4,z5,z6]),(0,[z405,z1,z7,z23,z5,z6]),(0,[z26,z1,z2,z31,z27,z4]),(0,[z846,z1,z312,z2,z5,z6]),(0,[z237,z2,z4,z5,z6,z261])],[(0,[z1,z2,z4,z91,z33,z6]),(0,[z1,z9,z2,z4,z402,z6]),(0,[z305,z1,z7,z23,z5,z6])],[(0,[z847,z1,z7,z2,z4,z6]),(0,[z1,z2,z4,z5,z848,z6]),(0,[z244,z1,z7,z2,z55,z5]),(0,[z106,z1,z2,z5,z477,z6]),(0,[z11,z1,z2,z4,z849,z6])],[(0,[z18,z1,z2,z239,z5,z6]),(0,[z1,z7,z2,z850,z5,z6]),(0,[z851,z1,z2,z4,z5,z6])],[(0,[z1,z7,z2,z4,z5,z6])],[(0,[z49,z7,z168,z2,z4,z5])],[(0,[z1,z852,z2,z4,z5,z6]),(0,[z16,z49,z2,z4,z5,z6])],[(0,[z117,z7,z140,z4,z5,z6]),(0,[z44,z194,z2,z4,z85,z6]),(0,[z7,z2,z4,z793,z5,z6])],[(0,[z521,z1,z2,z4,z5,z590]),(0,[z1,z7,z2,z4,z5,z814]),(0,[z1,z2,z853,z4,z5,z6]),(0,[z1,z2,z4,z5,z12,z293]),(0,[z854,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z855,z5,z6])],[(0,[z1,z7,z2,z856,z5,z6]),(0,[z1,z7,z2,z5,z857,z6]),(0,[z1,z7,z4,z858,z5,z6]),(0,[z28,z484,z7,z2,z5,z6]),(0,[z1,z859,z2,z4,z5,z6]),(0,[z49,z2,z4,z81,z5,z6]),(0,[z1,z7,z860,z4,z5,z6]),(0,[z237,z1,z2,z219,z5,z6])],[(0,[z861,z1,z2,z4,z5,z6]),(0,[z1,z7,z144,z2,z544,z5]),(0,[z49,z2,z4,z5,z89,z6]),(0,[z1,z7,z862,z2,z4,z6])],[(0,[z1,z31,z639,z4,z5,z6]),(0,[z1,z7,z123,z4,z402,z6]),(0,[z1,z7,z2,z17,z185,z6]),(0,[z49,z2,z4,z445,z5,z6]),(0,[z1,z7,z2,z211,z4,z5]),(0,[z1,z863,z2,z4,z5,z6])],[(0,[z864,z18,z1,z2,z4,z6]),(0,[z44,z7,z4,z313,z85,z6]),(0,[z1,z2,z181,z4,z180,z6]),(0,[z1,z2,z31,z4,z5,z865]),(1,[z1,z7,z2,z6,z866])],[(0,[z117,z18,z23,z4,z5,z6]),(0,[z1,z7,z2,z4,z867,z6]),(0,[z1,z868,z2,z31,z5,z6]),(0,[z869,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z870,z6]),(0,[z1,z2,z4,z5,z6,z871])]],
   [[(0,[z18,z1,z139,z2,z4,z5]),(0,[z44,z7,z2,z4,z508,z6]),(0,[z1,z7,z2,z4,z5,z872]),(0,[z1,z873,z2,z4,z5,z6]),(0,[z1,z874,z2,z4,z5,z6])],[(0,[z1,z168,z2,z50,z31,z4])],[(0,[z18,z2,z4,z342,z5,z6]),(0,[z1,z2,z4,z5,z6,z875]),(0,[z876,z1,z2,z4,z5,z6])],[(0,[z184,z1,z877,z4,z5,z6]),(0,[z666,z1,z494,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z813]),(0,[z1,z878,z2,z4,z5,z6])],[(0,[z105,z1,z197,z4,z5,z6]),(0,[z0,z1,z151,z4,z5,z190]),(0,[z1,z879,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z402,z6]),(0,[z1,z4,z387,z5,z313,z6])],[(0,[z28,z510,z7,z2,z5,z6]),(0,[z1,z880,z2,z4,z5,z6]),(0,[z99,z1,z7,z2,z4,z328]),(0,[z49,z168,z2,z4,z5,z6]),(0,[z881,z1,z7,z2,z4,z5])],[(0,[z0,z69,z1,z4,z5,z6]),(0,[z117,z7,z768,z4,z5,z6]),(0,[z117,z7,z139,z140,z4,z5]),(0,[z1,z168,z142,z2,z4,z5]),(0,[z2,z31,z4,z5,z6,z261]),(0,[z300,z1,z100,z2,z4,z5])],[(0,[z147,z2,z38,z4,z5,z6]),(0,[z1,z7,z2,z4,z134,z508]),(0,[z49,z2,z4,z5,z6,z133])],[(0,[z1,z2,z31,z225,z4,z5])],[(1,[z49,z168,z2,z4,z5]),(0,[z124,z1,z142,z2,z5,z6]),(0,[z1,z9,z2,z4,z5,z480])],[(0,[z1,z7,z23,z101,z5,z6]),(0,[z1,z144,z2,z31,z5,z136])],[(0,[z882,z1,z2,z4,z5,z6]),(0,[z1,z344,z23,z130,z5,z6]),(0,[z7,z883,z2,z4,z5,z6])],[(0,[z327,z1,z2,z387,z5,z6]),(0,[z1,z2,z884,z4,z5,z6])],[(0,[z1,z7,z733,z2,z4,z5]),(0,[z885,z2,z31,z4,z5,z6]),(0,[z1,z9,z151,z4,z5,z190])],[(0,[z0,z1,z2,z4,z134,z189]),(0,[z1,z474,z2,z31,z4,z5]),(0,[z158,z49,z2,z4,z5,z6]),(0,[z1,z2,z31,z56,z17,z6])],[(0,[z1,z886,z2,z4,z5,z6]),(0,[z1,z7,z4,z5,z887,z6]),(0,[z1,z7,z2,z5,z888,z6])]],
   [[(0,[z1,z7,z2,z4,z5,z889]),(0,[z13,z49,z2,z4,z5,z6]),(0,[z16,z300,z1,z2,z6,z46])],[(0,[z0,z1,z330,z2,z4,z5]),(0,[z1,z229,z4,z5,z180,z6]),(0,[z1,z344,z2,z4,z5,z6]),(0,[z49,z2,z4,z130,z5,z6]),(0,[z890,z1,z2,z4,z5,z6]),(0,[z79,z1,z7,z4,z716,z6])],[(0,[z117,z18,z19,z4,z5,z6]),(0,[z0,z1,z2,z4,z328,z6]),(0,[z0,z1,z144,z2,z5,z136]),(0,[z1,z891,z2,z4,z5,z6]),(0,[z1,z892,z2,z4,z5,z6]),(0,[z1,z2,z31,z5,z403,z6])],[(0,[z18,z1,z2,z225,z4,z5]),(0,[z18,z1,z29,z80,z5,z6]),(0,[z105,z1,z2,z893,z5,z6]),(0,[z0,z1,z155,z4,z74,z6]),(0,[z1,z7,z2,z5,z136,z54])],[(0,[z1,z7,z2,z4,z5,z894])],[(0,[z0,z18,z2,z4,z5,z6]),(0,[z895,z1,z7,z4,z5,z6]),(0,[z1,z2,z31,z4,z84,z5])],[(0,[z1,z2,z4,z5,z896,z6]),(0,[z69,z226,z1,z7,z4,z6]),(0,[z49,z2,z4,z17,z5,z6]),(0,[z49,z1,z142,z2,z5,z6])],[(0,[z566,z1,z2,z4,z91,z6]),(0,[z1,z7,z2,z897,z5,z6]),(0,[z1,z154,z2,z4,z5,z6]),(0,[z49,z2,z382,z4,z5,z6]),(0,[z1,z9,z2,z4,z134,z189]),(0,[z113,z1,z2,z4,z5,z6])],[(0,[z92,z9,z191,z4,z5,z6]),(0,[z99,z7,z2,z5,z256,z87]),(0,[z1,z2,z31,z898,z5,z6]),(0,[z1,z7,z899,z4,z5,z6]),(0,[z113,z1,z2,z32,z5,z114])],[(0,[z1,z7,z2,z4,z5,z900])],[(0,[z18,z1,z2,z5,z424,z6]),(0,[z79,z1,z94,z31,z4,z5]),(0,[z901,z1,z2,z4,z5,z6]),(0,[z1,z9,z330,z2,z4,z5]),(0,[z1,z7,z2,z4,z5,z480])],[(0,[z18,z1,z4,z5,z395,z6]),(0,[z1,z474,z425,z2,z4,z5]),(0,[z1,z7,z902,z2,z4,z5]),(0,[z44,z327,z1,z7,z2,z6]),(0,[z1,z9,z2,z4,z328,z6]),(0,[z244,z2,z31,z4,z5,z89]),(0,[z49,z2,z90,z4,z5,z6]),(0,[z1,z9,z144,z2,z5,z136]),(0,[z1,z7,z2,z32,z5,z353]),(0,[z196,z7,z2,z4,z5,z436])],[(0,[z1,z7,z903,z4,z5,z6]),(0,[z92,z49,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z904]),(0,[z244,z7,z2,z4,z5,z794]),(0,[z244,z489,z2,z4,z5,z89]),(0,[z11,z1,z142,z2,z5,z6])],[(0,[z18,z1,z2,z5,z403,z6]),(0,[z7,z2,z4,z328,z89,z6]),(0,[z184,z49,z2,z4,z5,z6]),(0,[z79,z1,z7,z50,z4,z6]),(0,[z1,z2,z4,z5,z905,z6])],[(0,[z1,z51,z2,z4,z76,z6]),(0,[z117,z7,z20,z140,z5,z6]),(0,[z1,z7,z151,z4,z5,z190])],[(0,[z1,z2,z906,z4,z5,z6]),(0,[z18,z483,z2,z4,z5,z6]),(0,[z1,z907,z2,z4,z5,z6]),(0,[z1,z61,z7,z2,z5,z148]),(0,[z1,z426,z31,z4,z5,z6]),(0,[z2,z31,z4,z5,z6,z908]),(0,[z106,z49,z2,z4,z5,z6]),(0,[z1,z586,z31,z4,z5,z6]),(0,[z1,z7,z29,z689,z5,z6]),(0,[z300,z1,z4,z5,z178,z6]),(0,[z1,z909,z2,z4,z5,z6])]],
   [[(0,[z18,z1,z2,z4,z84,z5]),(0,[z79,z1,z50,z31,z4,z6]),(0,[z1,z276,z94,z2,z31,z5]),(0,[z1,z910,z2,z4,z5,z6])],[(0,[z1,z2,z911,z19,z4,z6])],[(0,[z49,z2,z4,z5,z546,z6]),(0,[z105,z1,z168,z2,z4,z5]),(0,[z2,z31,z4,z5,z6,z36]),(0,[z1,z7,z912,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z913])],[(0,[z1,z914,z2,z4,z5,z6]),(0,[z1,z9,z142,z31,z5,z6]),(0,[z1,z2,z31,z4,z5,z915]),(0,[z1,z2,z50,z127,z4,z6]),(0,[z16,z1,z2,z6,z217,z46])],[(0,[z0,z1,z14,z4,z5,z192]),(0,[z49,z2,z56,z4,z5,z6]),(0,[z1,z916,z2,z4,z5,z6])],[(0,[z79,z1,z19,z4,z5,z6]),(0,[z1,z2,z917,z4,z5,z6]),(0,[z26,z1,z7,z2,z4,z152])],[(0,[z0,z1,z2,z211,z4,z5]),(0,[z1,z7,z2,z32,z5,z381]),(0,[z1,z194,z4,z5,z313,z6]),(0,[z49,z1,z168,z2,z4,z5]),(0,[z1,z9,z2,z4,z5,z918])],[(0,[z18,z1,z457,z2,z5,z6]),(0,[z1,z919,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z920,z6]),(0,[z1,z2,z4,z921,z5,z6]),(0,[z1,z7,z2,z239,z181,z6]),(0,[z252,z7,z2,z5,z424,z6])],[(0,[z1,z2,z4,z5,z12,z223]),(0,[z7,z191,z698,z4,z5,z6]),(0,[z44,z7,z2,z4,z922,z6]),(0,[z1,z7,z4,z5,z923,z6]),(0,[z168,z2,z382,z31,z4,z5]),(0,[z1,z7,z2,z5,z6,z924]),(0,[z132,z390,z2,z4,z5,z6]),(0,[z925,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z134,z189])],[(0,[z92,z7,z191,z4,z5,z6]),(0,[z1,z488,z31,z4,z5,z6]),(0,[z1,z14,z31,z4,z5,z192])],[(0,[z18,z1,z271,z4,z5,z6]),(0,[z1,z7,z2,z926,z4,z5]),(0,[z1,z2,z927,z4,z5,z6]),(0,[z69,z1,z61,z7,z4,z5]),(0,[z1,z7,z2,z928,z5,z6]),(0,[z1,z7,z4,z5,z929,z6])],[(0,[z484,z1,z2,z98,z4,z6]),(0,[z1,z930,z4,z5,z313,z6]),(0,[z1,z7,z330,z2,z4,z5])],[(0,[z18,z1,z931,z4,z5,z6]),(0,[z1,z215,z2,z224,z4,z6]),(0,[z1,z7,z2,z5,z932,z6]),(0,[z1,z7,z2,z4,z328,z6]),(0,[z1,z86,z2,z181,z4,z6]),(0,[z1,z2,z31,z4,z5,z436]),(0,[z1,z2,z4,z5,z933,z6]),(0,[z1,z7,z144,z2,z5,z136])],[(0,[z0,z1,z2,z4,z402,z6]),(0,[z1,z934,z2,z4,z5,z6]),(0,[z117,z7,z457,z140,z5,z6]),(0,[z1,z2,z935,z4,z5,z6]),(0,[z99,z7,z2,z4,z5,z466]),(0,[z1,z9,z14,z4,z5,z192]),(0,[z106,z1,z400,z2,z5,z6]),(0,[z1,z7,z155,z4,z74,z6])],[(0,[z936,z1,z7,z4,z5,z6]),(0,[z1,z142,z2,z50,z31,z6])],[(0,[z244,z1,z7,z229,z4,z5]),(0,[z79,z1,z7,z142,z5,z6])]],
   [[(0,[z1,z937,z2,z4,z5,z6]),(0,[z69,z1,z859,z4,z5,z6]),(0,[z1,z2,z31,z5,z938,z6]),(0,[z1,z9,z2,z939,z5,z6]),(0,[z11,z1,z2,z4,z322,z6]),(0,[z1,z7,z940,z4,z5,z6]),(0,[z1,z257,z2,z4,z5,z813])],[],[(0,[z117,z18,z80,z4,z5,z6]),(0,[z1,z7,z4,z5,z941,z6])],[(0,[z1,z29,z19,z4,z5,z6]),(0,[z1,z942,z2,z4,z5,z6]),(0,[z1,z2,z4,z943,z5,z6]),(0,[z1,z944,z2,z4,z5,z6]),(0,[z1,z7,z945,z4,z5,z6])],[(0,[z1,z7,z23,z43,z5,z6]),(0,[z1,z2,z31,z4,z946,z6]),(0,[z1,z2,z4,z947,z5,z6])],[(0,[z1,z2,z948,z4,z5,z6]),(0,[z1,z7,z151,z530,z4,z5]),(0,[z49,z2,z4,z134,z5,z6])],[(0,[z327,z1,z7,z2,z5,z6]),(1,[z99,z7,z2,z4,z328]),(0,[z1,z7,z949,z4,z5,z6]),(0,[z950,z2,z4,z5,z6,z261])],[(0,[z18,z1,z2,z4,z5,z436]),(0,[z0,z1,z2,z778,z5,z6]),(0,[z1,z7,z2,z4,z5,z918]),(0,[z1,z951,z2,z4,z5,z6]),(0,[z1,z94,z2,z4,z5,z12])],[(0,[z864,z1,z2,z19,z4,z6]),(0,[z69,z1,z194,z4,z5,z6]),(0,[z226,z49,z2,z4,z5,z6]),(0,[z1,z4,z5,z952,z102,z6]),(0,[z300,z1,z177,z4,z5,z6])],[(0,[z0,z1,z4,z953,z5,z6]),(0,[z1,z7,z954,z4,z5,z6]),(0,[z1,z9,z2,z181,z4,z6]),(0,[z1,z2,z239,z5,z180,z6]),(0,[z124,z1,z2,z4,z12,z6]),(0,[z1,z7,z955,z4,z5,z6]),(0,[z1,z956,z2,z4,z5,z6])],[(0,[z92,z7,z768,z4,z5,z6]),(0,[z1,z2,z31,z4,z957,z6]),(0,[z743,z2,z31,z4,z5,z6]),(0,[z1,z257,z599,z2,z4,z5])],[(0,[z958,z1,z2,z4,z5,z6]),(0,[z166,z1,z7,z20,z2,z6]),(0,[z1,z2,z4,z5,z959,z6])],[(0,[z1,z7,z2,z960,z5,z6]),(0,[z44,z2,z4,z387,z85,z6]),(0,[z1,z61,z7,z4,z5,z313]),(1,[z49,z142,z2,z5,z6]),(0,[z49,z168,z2,z31,z4,z5]),(0,[z1,z7,z961,z2,z4,z5]),(0,[z1,z7,z2,z4,z962,z6]),(0,[z252,z7,z2,z4,z134,z5])],[(0,[z58,z132,z2,z4,z5,z6]),(0,[z0,z895,z1,z4,z5,z6]),(0,[z99,z9,z2,z4,z5,z87]),(0,[z1,z168,z142,z2,z31,z5]),(0,[z1,z7,z2,z4,z963,z6]),(0,[z1,z7,z964,z2,z4,z5])],[(0,[z18,z1,z2,z5,z965,z6]),(0,[z966,z49,z2,z4,z5,z6]),(0,[z49,z2,z63,z4,z5,z6]),(0,[z1,z7,z14,z4,z5,z192])],[(0,[z18,z1,z4,z5,z313,z6]),(0,[z1,z967,z2,z4,z5,z6]),(0,[z124,z1,z94,z2,z31,z4]),(0,[z196,z16,z7,z2,z5,z6]),(0,[z237,z1,z2,z5,z424,z6])]],
   [[(0,[z0,z252,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z968]),(0,[z1,z9,z31,z4,z5,z6]),(0,[z1,z7,z2,z5,z969,z6]),(0,[z970,z1,z2,z4,z5,z6])],[(0,[z99,z7,z2,z4,z328,z87]),(0,[z1,z9,z94,z2,z4,z5]),(0,[z1,z2,z31,z971,z4,z5]),(0,[z1,z7,z2,z939,z5,z6]),(0,[z1,z7,z972,z2,z4,z5]),(0,[z1,z7,z2,z725,z5,z6])],[(0,[z21,z1,z7,z2,z5,z260]),(0,[z7,z2,z4,z5,z6,z908]),(0,[z1,z7,z5,z424,z395,z6])],[(0,[z18,z422,z2,z4,z5,z6]),(0,[z1,z2,z98,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z480]),(0,[z196,z7,z100,z2,z4,z5])],[(0,[z1,z2,z31,z4,z973,z6]),(0,[z7,z276,z2,z382,z5,z6])],[(0,[z484,z1,z7,z2,z225,z4]),(0,[z44,z61,z7,z2,z4,z85]),(0,[z44,z510,z7,z2,z4,z6]),(0,[z1,z974,z2,z4,z5,z6])],[(0,[z1,z257,z2,z4,z5,z590]),(0,[z0,z327,z1,z2,z5,z6]),(0,[z1,z975,z2,z4,z5,z6]),(0,[z184,z1,z94,z31,z4,z5]),(0,[z976,z7,z2,z4,z5,z6]),(0,[z1,z977,z7,z2,z5,z6]),(0,[z7,z177,z4,z5,z6,z36]),(0,[z1,z7,z4,z5,z978,z6]),(0,[z979,z1,z7,z4,z5,z6]),(0,[z980,z1,z7,z2,z5,z6])],[(0,[z1,z31,z4,z199,z5,z6]),(0,[z1,z7,z4,z74,z389,z6]),(0,[z1,z981,z2,z4,z5,z6]),(0,[z1,z7,z982,z4,z5,z6])],[(0,[z18,z1,z786,z2,z5,z6]),(0,[z18,z1,z2,z50,z4,z6]),(0,[z28,z1,z7,z123,z5,z6]),(0,[z16,z1,z7,z2,z684,z6])],[(0,[z49,z2,z619,z4,z5,z6]),(0,[z1,z142,z276,z2,z5,z6]),(0,[z1,z2,z31,z5,z6,z983]),(0,[z1,z7,z2,z760,z4,z5])],[(0,[z18,z2,z4,z5,z356,z6]),(0,[z1,z194,z2,z4,z84,z5]),(0,[z1,z7,z2,z181,z4,z6]),(0,[z1,z31,z4,z74,z5,z6]),(0,[z1,z7,z155,z494,z4,z6]),(0,[z1,z984,z2,z4,z5,z6])],[(0,[z567,z1,z2,z4,z5,z392]),(0,[z0,z1,z326,z4,z5,z6]),(0,[z1,z7,z2,z985,z5,z6]),(0,[z1,z151,z312,z4,z5,z190])],[(0,[z7,z2,z382,z4,z5,z6]),(0,[z1,z2,z986,z4,z5,z6]),(0,[z184,z1,z50,z31,z4,z6]),(0,[z79,z49,z31,z4,z5,z6]),(0,[z1,z987,z2,z31,z4,z5])],[(0,[z1,z2,z4,z5,z988,z6]),(0,[z989,z49,z2,z4,z5,z6])],[(0,[z191,z2,z19,z4,z5,z6]),(0,[z990,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z991]),(0,[z1,z992,z2,z4,z5,z6]),(0,[z99,z7,z2,z4,z5,z87]),(0,[z1,z154,z155,z4,z74,z6])],[(0,[z1,z7,z2,z5,z993,z6]),(0,[z1,z7,z2,z130,z5,z260]),(0,[z1,z994,z2,z4,z5,z6])]],
   [[(0,[z92,z1,z19,z4,z5,z6]),(0,[z1,z7,z2,z4,z995,z6]),(0,[z7,z2,z4,z5,z922,z6]),(0,[z1,z7,z996,z4,z5,z6]),(0,[z1,z7,z4,z5,z997,z6]),(0,[z1,z7,z144,z2,z5,z461])],[(0,[z117,z18,z146,z4,z5,z6]),(0,[z184,z1,z19,z4,z5,z6]),(0,[z1,z7,z2,z778,z5,z6]),(1,[z1,z7,z725,z5,z6])],[(0,[z18,z1,z61,z2,z4,z5]),(0,[z1,z7,z998,z2,z4,z5]),(0,[z1,z7,z2,z4,z922,z6]),(0,[z1,z999,z2,z4,z5,z6]),(0,[z1,z561,z31,z4,z5,z6]),(0,[z1,z7,z94,z2,z4,z5]),(0,[z1,z312,z2,z4,z5,z6]),(0,[z1,z2,z1000,z4,z5,z6])],[(0,[z1,z7,z4,z953,z5,z6]),(0,[z13,z1,z2,z15,z5,z6]),(0,[z1,z7,z2,z5,z1001,z6])],[(0,[z1,z1002,z2,z4,z5,z6]),(1,[z44,z327,z7,z2,z6]),(0,[z49,z7,z4,z74,z5,z6]),(0,[z1,z9,z326,z4,z5,z6]),(0,[z1,z7,z326,z4,z134,z189])],[(0,[z44,z7,z2,z4,z84,z6]),(0,[z105,z1,z142,z2,z5,z6]),(0,[z2,z382,z50,z31,z4,z6])],[(0,[z919,z351,z2,z4,z5,z6]),(0,[z1003,z1,z7,z2,z4,z6]),(0,[z1,z1004,z2,z4,z5,z6]),(0,[z1,z96,z123,z4,z5,z6])],[(0,[z18,z49,z2,z4,z5,z6]),(0,[z1,z1005,z2,z4,z5,z6]),(0,[z1,z1006,z2,z4,z5,z6]),(0,[z244,z1,z7,z2,z239,z5])],[(0,[z1,z60,z4,z74,z5,z6]),(0,[z1,z2,z4,z5,z1007,z6])],[(0,[z49,z60,z2,z4,z5,z6]),(0,[z1008,z1,z2,z4,z5,z6]),(0,[z1009,z2,z4,z5,z6,z36])],[(0,[z191,z2,z837,z4,z5,z6]),(0,[z1010,z1,z2,z4,z5,z6]),(0,[z0,z196,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z1011]),(0,[z244,z7,z283,z2,z4,z5]),(0,[z7,z2,z4,z5,z6,z1012]),(0,[z1,z51,z2,z4,z849,z6]),(0,[z1013,z1,z2,z4,z5,z6])],[(0,[z1,z7,z2,z1014,z5,z6]),(0,[z1,z94,z2,z50,z31,z4]),(0,[z1015,z1,z7,z2,z5,z6])],[(0,[z18,z1,z2,z56,z17,z6]),(0,[z1,z86,z229,z4,z5,z6]),(0,[z196,z7,z4,z5,z178,z6])],[(0,[z117,z18,z191,z4,z5,z6]),(0,[z1,z7,z1016,z2,z4,z5]),(0,[z9,z2,z4,z5,z6,z261])],[(0,[z1,z215,z139,z2,z4,z5]),(0,[z1017,z7,z2,z4,z5,z6])],[(0,[z18,z1,z100,z2,z4,z5]),(0,[z49,z94,z2,z4,z5,z6])]],
   [[(0,[z7,z768,z140,z4,z5,z6]),(0,[z1,z2,z4,z5,z347,z6]),(0,[z1,z7,z1018,z4,z5,z6])],[(0,[z1,z998,z2,z19,z4,z5]),(0,[z117,z18,z140,z4,z5,z6]),(0,[z18,z351,z2,z4,z5,z6]),(0,[z28,z7,z123,z97,z5,z6]),(0,[z1,z257,z143,z2,z4,z5])],[(0,[z1,z7,z2,z4,z1019,z6]),(0,[z28,z484,z7,z2,z97,z6]),(0,[z1,z250,z31,z4,z5,z6]),(0,[z1,z9,z494,z4,z5,z6]),(0,[z1020,z1,z7,z2,z5,z6]),(0,[z196,z7,z2,z56,z4,z6]),(0,[z1,z7,z2,z17,z447,z6])],[(0,[z1,z1021,z2,z4,z5,z6]),(0,[z1,z1022,z2,z4,z5,z6])],[(0,[z1,z9,z2,z1023,z4,z5]),(0,[z1,z7,z1024,z2,z5,z6]),(0,[z1025,z1,z2,z4,z5,z6])],[(0,[z1026,z1,z2,z4,z5,z6]),(0,[z1,z7,z1027,z4,z5,z6]),(0,[z1,z168,z2,z63,z4,z5]),(0,[z1,z7,z326,z4,z5,z6])],[(0,[z1,z1028,z2,z4,z5,z6]),(0,[z44,z1,z7,z2,z4,z84]),(1,[z49,z4,z74,z5,z6]),(0,[z1,z594,z31,z4,z5,z6])],[(0,[z519,z1,z2,z3,z5,z6]),(0,[z49,z14,z2,z4,z5,z6]),(0,[z9,z382,z31,z4,z5,z6]),(0,[z1,z7,z868,z2,z5,z6])],[(0,[z1,z1029,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z1030]),(0,[z28,z1,z7,z2,z225,z5]),(0,[z1031,z1,z2,z4,z5,z6]),(0,[z1032,z1,z2,z31,z4,z6]),(0,[z1033,z1,z2,z31,z4,z6])],[(0,[z507,z18,z2,z4,z5,z6]),(0,[z1,z9,z229,z4,z5,z6]),(0,[z1,z1034,z2,z4,z5,z6])],[(0,[z124,z18,z1,z2,z4,z6]),(0,[z1,z2,z31,z710,z5,z6])],[(0,[z1,z7,z2,z1035,z5,z6]),(0,[z1,z448,z2,z4,z5,z213]),(0,[z252,z7,z4,z5,z395,z6])],[(0,[z1,z7,z2,z1036,z4,z5]),(0,[z7,z2,z4,z5,z6,z261]),(0,[z49,z2,z4,z5,z136,z6]),(0,[z1,z7,z171,z80,z5,z6]),(0,[z196,z2,z4,z5,z6,z217]),(0,[z7,z2,z4,z5,z436,z36]),(0,[z1,z7,z2,z760,z4,z134])],[(0,[z1037,z1,z2,z4,z5,z6]),(0,[z117,z1,z7,z474,z4,z5]),(0,[z1,z1038,z2,z4,z5,z6]),(0,[z1,z1039,z2,z4,z5,z6])],[(0,[z1,z1040,z2,z4,z5,z6]),(0,[z82,z1,z2,z4,z518,z6]),(0,[z79,z1,z168,z31,z4,z5])],[]],
   [[(0,[z1,z2,z4,z1041,z5,z6]),(0,[z1,z31,z4,z5,z313,z6]),(0,[z1,z7,z2,z1042,z5,z6]),(0,[z300,z1,z2,z4,z5,z6])],[(0,[z484,z1,z7,z193,z2,z4]),(0,[z327,z69,z1,z7,z5,z6]),(0,[z1043,z1,z4,z5,z178,z6])],[(0,[z1,z1044,z2,z31,z5,z6]),(0,[z1,z1045,z177,z4,z5,z6])],[(0,[z0,z1,z2,z181,z4,z6]),(0,[z1046,z1,z2,z4,z5,z6]),(0,[z28,z484,z1,z7,z2,z6]),(0,[z7,z2,z4,z922,z85,z6]),(0,[z1,z7,z494,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z1047])],[(0,[z1,z7,z2,z5,z1048,z6]),(0,[z44,z547,z7,z2,z4,z6]),(0,[z99,z1,z7,z2,z55,z5]),(0,[z1,z330,z2,z31,z4,z5]),(0,[z1,z51,z2,z4,z64,z6]),(0,[z1,z1049,z2,z4,z5,z6]),(0,[z1,z1050,z7,z2,z4,z5])],[(0,[z1,z1051,z2,z4,z5,z6]),(0,[z1,z4,z789,z5,z313,z6]),(0,[z11,z1,z2,z50,z4,z6]),(0,[z1,z7,z2,z1023,z4,z5]),(0,[z13,z1,z2,z4,z5,z587]),(0,[z1052,z1,z2,z4,z5,z6]),(0,[z1053,z1,z2,z4,z5,z6]),(0,[z196,z7,z177,z4,z5,z6])],[(0,[z1,z215,z20,z2,z5,z6]),(0,[z484,z1,z7,z2,z4,z6]),(0,[z1,z86,z4,z5,z102,z6]),(0,[z49,z2,z32,z4,z5,z6]),(0,[z1,z7,z4,z74,z716,z6])],[(0,[z1,z7,z2,z4,z5,z1054]),(0,[z1,z950,z2,z4,z5,z6])],[(0,[z18,z1,z4,z5,z178,z6]),(0,[z16,z206,z1,z7,z2,z6]),(0,[z184,z49,z31,z4,z5,z6]),(0,[z517,z49,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z1055,z6])],[(0,[z9,z2,z4,z5,z6,z36]),(0,[z1,z7,z1056,z4,z5,z6])],[(0,[z0,z1,z4,z5,z102,z6]),(0,[z0,z79,z1,z4,z149,z6]),(0,[z1,z7,z229,z4,z5,z6]),(0,[z1,z1057,z2,z4,z5,z6])],[(0,[z0,z1,z94,z2,z4,z5]),(0,[z1,z2,z1058,z4,z5,z6]),(0,[z1059,z1,z2,z4,z5,z6]),(0,[z1,z7,z4,z5,z436,z178])],[(0,[z0,z99,z2,z4,z5,z87]),(0,[z1,z7,z2,z4,z1060,z6]),(0,[z1,z177,z31,z4,z5,z6]),(0,[z1,z2,z31,z32,z5,z114])],[(0,[z0,z1,z2,z893,z5,z6]),(0,[z1,z2,z4,z5,z1061,z6]),(0,[z2,z31,z4,z5,z1062,z6]),(0,[z1,z9,z1063,z2,z4,z5]),(0,[z666,z1,z2,z4,z322,z6]),(0,[z1,z1064,z2,z4,z5,z6]),(0,[z26,z1,z7,z2,z760,z4])],[(0,[z18,z1,z2,z911,z4,z6]),(0,[z49,z2,z4,z74,z5,z6]),(0,[z1,z7,z94,z2,z50,z4]),(0,[z106,z1,z2,z563,z5,z6]),(0,[z1,z2,z1065,z4,z5,z6])],[(0,[z18,z1,z123,z4,z5,z6]),(0,[z105,z1,z4,z74,z5,z6]),(0,[z44,z69,z1,z7,z4,z6]),(0,[z13,z1,z2,z15,z4,z5])]],
   [[(0,[z18,z1,z723,z4,z5,z6]),(0,[z1,z530,z31,z4,z5,z6]),(0,[z1,z7,z4,z328,z102,z6]),(0,[z9,z2,z382,z4,z5,z6]),(0,[z1,z168,z31,z4,z74,z5]),(0,[z1,z31,z4,z5,z522,z6]),(0,[z1,z1066,z2,z4,z5,z6])],[(0,[z1,z1067,z2,z4,z5,z6]),(0,[z1,z2,z31,z4,z5,z751]),(0,[z2,z31,z4,z5,z1068,z6])],[(0,[z157,z1,z2,z4,z76,z6]),(0,[z1,z7,z2,z842,z4,z6]),(0,[z1,z7,z2,z1069,z5,z6]),(0,[z117,z547,z7,z4,z5,z6]),(0,[z166,z1,z7,z2,z4,z6]),(0,[z1,z7,z2,z4,z1070,z6]),(0,[z1071,z49,z2,z4,z5,z6]),(0,[z1,z7,z987,z2,z4,z5]),(0,[z1,z7,z151,z4,z5,z242]),(0,[z1,z24,z2,z52,z5,z6]),(0,[z252,z1,z7,z2,z4,z134])],[(0,[z1,z1072,z2,z4,z5,z6]),(0,[z1,z9,z4,z5,z102,z6]),(0,[z49,z1,z4,z74,z5,z6]),(0,[z1,z142,z2,z31,z5,z6]),(0,[z49,z7,z2,z50,z4,z6]),(0,[z13,z124,z1,z2,z4,z6]),(0,[z1073,z7,z2,z4,z5,z6]),(0,[z1,z1074,z2,z4,z5,z6]),(0,[z7,z1075,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z1076,z6]),(0,[z237,z1,z4,z5,z395,z6])],[(0,[z1077,z1,z2,z4,z5,z6]),(0,[z1,z7,z2,z1078,z5,z6]),(0,[z11,z49,z2,z4,z5,z6]),(0,[z1,z142,z2,z64,z5,z6]),(0,[z1,z1079,z2,z4,z5,z6])],[(0,[z1,z7,z2,z4,z1080,z6]),(0,[z1,z215,z457,z2,z5,z6]),(0,[z1,z805,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z1081]),(0,[z1082,z1,z259,z2,z4,z5])],[(0,[z1,z7,z2,z4,z5,z1083]),(0,[z1,z752,z639,z4,z5,z6]),(0,[z1,z2,z31,z4,z757,z6]),(1,[z1,z2,z4,z849,z6]),(0,[z1084,z1,z7,z2,z4,z6])],[(1,[z28,z484,z7,z2,z6]),(0,[z1,z7,z229,z5,z256,z6])],[(0,[z552,z18,z2,z4,z5,z6]),(0,[z147,z60,z2,z4,z5,z6]),(0,[z1,z2,z1085,z4,z5,z6]),(0,[z7,z2,z4,z5,z6,z36]),(0,[z1,z2,z31,z5,z256,z6]),(0,[z124,z1,z9,z2,z4,z6]),(0,[z1,z7,z276,z2,z50,z6])],[(0,[z1,z7,z1086,z2,z5,z6]),(0,[z1,z1087,z2,z4,z5,z6]),(0,[z484,z7,z2,z173,z4,z6]),(0,[z99,z7,z2,z4,z328,z5]),(0,[z1,z2,z31,z4,z5,z260]),(0,[z1,z7,z14,z103,z4,z5])],[(1,[z117,z19,z4,z5,z6]),(0,[z16,z7,z2,z6,z36,z46])],[(0,[z16,z1,z7,z2,z349,z6])],[(0,[z1,z2,z4,z5,z1088,z6]),(0,[z1089,z1,z2,z4,z5,z6]),(0,[z124,z1,z276,z2,z31,z6]),(0,[z1,z115,z2,z4,z429,z6]),(0,[z1,z7,z2,z1090,z4,z5])],[(0,[z0,z2,z4,z472,z5,z6]),(0,[z1,z7,z2,z4,z5,z1091]),(0,[z44,z7,z2,z148,z85,z6]),(0,[z1,z2,z4,z387,z84,z5])],[(0,[z0,z572,z2,z4,z5,z6]),(0,[z1092,z1,z2,z4,z5,z6]),(0,[z1,z139,z2,z31,z4,z5]),(0,[z7,z2,z795,z97,z5,z6]),(0,[z1,z7,z1063,z2,z4,z5]),(0,[z1093,z1,z2,z4,z5,z6]),(0,[z7,z2,z4,z5,z1094,z6])],[(0,[z919,z7,z2,z4,z5,z6]),(0,[z1,z1095,z2,z4,z5,z6]),(0,[z49,z2,z4,z5,z149,z6]),(0,[z124,z1,z2,z31,z4,z6]),(0,[z1,z31,z4,z5,z395,z6]),(0,[z49,z2,z4,z5,z12,z6]),(0,[z1,z2,z31,z15,z5,z6]),(0,[z13,z1,z2,z4,z5,z813]),(0,[z1,z1096,z2,z4,z5,z6]),(0,[z16,z1,z7,z177,z6,z46])]],
   [[(0,[z69,z1,z7,z4,z5,z6]),(0,[z1,z7,z1097,z4,z5,z6]),(0,[z1,z1098,z2,z4,z5,z6])],[(0,[z18,z1,z177,z4,z5,z6]),(0,[z1,z1099,z2,z4,z5,z6]),(0,[z1100,z49,z2,z4,z5,z6]),(0,[z1,z127,z4,z74,z5,z6]),(0,[z7,z2,z4,z134,z261,z189])],[(0,[z18,z2,z837,z4,z5,z6]),(0,[z1,z7,z827,z2,z5,z6]),(0,[z79,z1,z60,z4,z5,z6]),(0,[z1,z2,z4,z5,z1101,z6]),(0,[z106,z124,z1,z2,z4,z6])],[(0,[z117,z18,z2,z4,z5,z6]),(0,[z44,z69,z7,z4,z85,z6]),(0,[z1,z24,z2,z4,z5,z6]),(0,[z124,z1,z168,z2,z31,z4]),(0,[z1,z9,z600,z4,z5,z6]),(0,[z79,z1,z259,z4,z5,z6]),(0,[z1,z7,z151,z4,z5,z1102]),(0,[z1,z2,z1103,z4,z5,z6])],[(0,[z18,z1,z2,z4,z5,z260]),(0,[z1,z7,z4,z5,z102,z6]),(0,[z1,z2,z98,z4,z402,z6]),(0,[z99,z1,z7,z2,z239,z5]),(0,[z1,z142,z2,z68,z5,z6])],[(0,[z1,z7,z2,z4,z5,z1104]),(1,[z49,z2,z50,z4,z6]),(0,[z1,z9,z168,z2,z4,z5]),(0,[z79,z1,z724,z4,z5,z6]),(0,[z1,z2,z724,z4,z5,z6]),(0,[z1,z1105,z2,z4,z5,z6])],[(0,[z1,z7,z2,z1106,z5,z6]),(0,[z49,z94,z2,z31,z4,z5]),(0,[z1,z7,z4,z725,z5,z6])],[(0,[z18,z1,z474,z2,z4,z5]),(0,[z1,z7,z2,z893,z5,z6]),(0,[z1,z7,z2,z1107,z4,z5]),(0,[z1,z2,z5,z256,z180,z6])],[(0,[z1,z24,z14,z4,z5,z192]),(0,[z1,z7,z144,z2,z5,z819]),(0,[z1,z2,z1108,z4,z5,z6])],[(0,[z1,z1109,z2,z4,z5,z6])],[(0,[z18,z1,z276,z2,z5,z6]),(0,[z18,z1,z2,z15,z5,z6]),(0,[z1,z1110,z2,z4,z5,z6]),(0,[z28,z9,z2,z97,z5,z6]),(0,[z184,z1,z168,z31,z4,z5]),(0,[z1111,z1,z2,z4,z5,z6])],[(0,[z1,z9,z193,z2,z4,z5]),(0,[z49,z276,z2,z4,z5,z6]),(0,[z1,z2,z31,z4,z5,z750]),(0,[z13,z1,z2,z563,z4,z5])],[(0,[z0,z28,z2,z97,z5,z6]),(0,[z0,z1,z639,z4,z5,z6]),(0,[z0,z1,z494,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z1112]),(0,[z1,z7,z1113,z4,z5,z6]),(0,[z99,z7,z2,z4,z5,z657]),(0,[z99,z7,z2,z4,z5,z794]),(0,[z1,z271,z31,z4,z5,z6]),(0,[z196,z9,z2,z4,z5,z6])],[(0,[z117,z7,z474,z140,z4,z5]),(0,[z1,z2,z4,z5,z1114,z6])],[(0,[z0,z1,z2,z224,z4,z6]),(0,[z1,z7,z2,z4,z1115,z5]),(0,[z99,z7,z2,z648,z4,z5]),(0,[z1,z7,z168,z276,z2,z5]),(0,[z1116,z1,z2,z4,z5,z6])],[(0,[z18,z1,z2,z776,z5,z6]),(0,[z1,z31,z4,z429,z5,z6]),(0,[z666,z124,z1,z31,z4,z6]),(0,[z1,z31,z4,z5,z430,z6]),(0,[z124,z1,z7,z142,z2,z6]),(0,[z1,z2,z4,z5,z813,z133])]],
   [[(0,[z1,z96,z2,z4,z5,z6]),(0,[z1,z7,z2,z1117,z5,z6]),(0,[z1,z1118,z2,z4,z5,z6])],[(0,[z1,z1119,z2,z4,z5,z6]),(0,[z1,z10,z197,z4,z5,z6]),(0,[z1,z1120,z2,z4,z5,z6]),(0,[z92,z1,z7,z474,z4,z5]),(0,[z1,z7,z4,z1121,z5,z6]),(0,[z79,z1,z142,z31,z5,z6])],[(0,[z1,z7,z1122,z4,z5,z6]),(0,[z1,z7,z1123,z4,z5,z6]),(0,[z99,z7,z2,z181,z4,z87]),(0,[z1124,z7,z2,z4,z5,z6]),(0,[z1125,z1,z7,z2,z4,z6]),(1,[z1,z7,z2,z5,z819])],[(0,[z0,z1,z229,z4,z5,z6])],[(0,[z7,z2,z4,z5,z1068,z6])],[(0,[z1,z2,z4,z5,z6,z1126]),(0,[z1,z9,z639,z4,z5,z6]),(0,[z1,z61,z9,z2,z4,z5]),(0,[z124,z1,z2,z50,z4,z6]),(0,[z106,z1,z276,z2,z5,z6]),(0,[z11,z1,z2,z127,z4,z6])],[(0,[z0,z1,z2,z219,z5,z6]),(0,[z49,z276,z2,z31,z5,z6]),(0,[z1,z7,z168,z2,z4,z5]),(0,[z1,z7,z2,z4,z5,z1127]),(0,[z1,z1128,z2,z4,z5,z6])],[(0,[z1,z7,z2,z1129,z4,z6]),(0,[z1,z9,z2,z224,z4,z6]),(0,[z28,z49,z2,z4,z5,z6]),(0,[z327,z1,z7,z5,z313,z6]),(0,[z1,z7,z4,z5,z1130,z6])],[(0,[z49,z2,z4,z1131,z5,z6])],[(0,[z1,z7,z787,z2,z5,z6]),(0,[z117,z1,z197,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z1132]),(0,[z1,z31,z4,z455,z5,z6]),(0,[z1133,z7,z2,z4,z5,z6]),(0,[z13,z1,z2,z4,z5,z692]),(0,[z1134,z7,z2,z4,z5,z6]),(0,[z1,z1135,z2,z4,z5,z6]),(0,[z2,z4,z5,z6,z217,z36]),(0,[z1136,z1,z7,z4,z5,z6]),(0,[z2,z4,z5,z6,z261,z749]),(0,[z7,z4,z5,z395,z6,z261])],[(0,[z1,z2,z1137,z4,z5,z6]),(0,[z1,z7,z50,z4,z74,z6]),(0,[z1138,z1,z2,z4,z5,z6]),(0,[z1,z1045,z2,z4,z5,z6])],[(0,[z775,z1,z7,z2,z4,z6]),(0,[z28,z7,z2,z97,z5,z6]),(0,[z1,z7,z1139,z4,z5,z6]),(0,[z79,z49,z1,z4,z5,z6]),(0,[z1,z7,z2,z4,z1140,z6]),(0,[z1,z1141,z2,z4,z5,z6])],[(0,[z79,z18,z1,z4,z149,z6]),(0,[z1,z7,z193,z2,z4,z5]),(0,[z49,z2,z4,z5,z85,z6]),(0,[z1,z61,z2,z31,z4,z5]),(0,[z1,z1142,z2,z4,z5,z6]),(0,[z49,z2,z4,z5,z6,z1143]),(0,[z276,z2,z382,z31,z5,z6]),(0,[z1,z9,z652,z4,z5,z6])],[(0,[z18,z191,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z1144,z5]),(0,[z196,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z1145,z5,z6]),(0,[z1,z2,z31,z52,z5,z6]),(0,[z1,z2,z31,z4,z134,z189]),(0,[z49,z51,z2,z4,z5,z6]),(0,[z106,z1,z2,z68,z5,z6]),(0,[z1146,z1,z2,z4,z5,z6])],[(0,[z120,z18,z2,z4,z5,z6]),(0,[z1,z51,z2,z4,z429,z6])],[(0,[z117,z1,z7,z20,z5,z6]),(0,[z58,z92,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z1147,z6]),(0,[z99,z1,z7,z229,z4,z5]),(0,[z49,z2,z4,z5,z6,z46]),(0,[z1,z9,z2,z219,z5,z6]),(0,[z106,z1,z2,z211,z5,z6]),(0,[z16,z1,z7,z2,z436,z46]),(0,[z1,z4,z5,z178,z6,z217])]],
   [[(0,[z1148,z1,z2,z4,z5,z6]),(0,[z69,z1,z31,z4,z5,z6]),(0,[z1,z7,z229,z4,z328,z6]),(0,[z1149,z1,z7,z4,z5,z6])],[(0,[z18,z1,z809,z4,z5,z6]),(0,[z1,z193,z2,z31,z4,z5]),(0,[z1,z7,z2,z4,z5,z1150]),(0,[z1,z2,z31,z4,z328,z6]),(0,[z1,z31,z4,z475,z5,z6]),(0,[z1,z9,z394,z4,z5,z6]),(0,[z1,z7,z2,z4,z849,z6])],[(0,[z1,z2,z197,z4,z5,z6]),(0,[z105,z1,z2,z4,z5,z865]),(0,[z7,z2,z4,z5,z6,z794]),(0,[z49,z1,z2,z50,z4,z6]),(0,[z1,z7,z1151,z2,z4,z5])],[(1,[z7,z2,z4,z5,z794]),(0,[z1,z31,z479,z4,z5,z6]),(0,[z1,z1152,z2,z4,z5,z6])],[(0,[z124,z49,z2,z4,z5,z6]),(0,[z1,z129,z31,z4,z5,z6]),(0,[z1153,z7,z2,z4,z5,z6])],[(0,[z484,z1,z7,z639,z4,z6]),(0,[z49,z2,z4,z5,z192,z6]),(0,[z1,z1154,z2,z4,z5,z6])],[(0,[z99,z18,z2,z4,z5,z87]),(0,[z1,z7,z639,z4,z5,z6]),(0,[z1,z1155,z2,z4,z5,z6]),(0,[z846,z1,z7,z2,z5,z6])],[(0,[z1,z7,z1156,z4,z5,z6]),(0,[z1,z7,z725,z130,z5,z6]),(0,[z196,z16,z1,z7,z2,z6])],[(0,[z18,z1,z2,z52,z5,z6]),(0,[z1,z2,z4,z5,z6,z1157]),(0,[z1,z7,z2,z224,z4,z6]),(0,[z1,z7,z2,z5,z1158,z6])],[(0,[z0,z2,z4,z5,z6,z36]),(1,[z124,z1,z142,z2,z6]),(0,[z1,z257,z312,z2,z4,z5])],[(0,[z1,z1159,z2,z4,z5,z6]),(0,[z28,z7,z2,z30,z5,z6]),(0,[z1,z2,z1160,z4,z5,z6]),(0,[z484,z1,z7,z123,z4,z6]),(0,[z49,z2,z1161,z4,z5,z6]),(0,[z1162,z7,z2,z4,z5,z6])],[(0,[z21,z1,z7,z123,z5,z6]),(0,[z1,z7,z2,z4,z1163,z6])],[(0,[z1,z2,z4,z1164,z5,z6])],[(0,[z1,z7,z4,z84,z5,z313]),(0,[z49,z2,z4,z5,z6,z189]),(0,[z1,z22,z7,z2,z211,z5])],[(0,[z1,z2,z31,z4,z5,z6]),(0,[z1,z2,z4,z5,z412,z6]),(0,[z1,z7,z2,z1165,z5,z6]),(0,[z79,z1,z31,z4,z5,z6])],[(0,[z1,z489,z2,z4,z5,z6]),(0,[z0,z1,z142,z2,z5,z6]),(0,[z1,z7,z474,z457,z2,z5]),(0,[z1,z7,z1166,z4,z5,z6]),(0,[z1,z7,z1167,z4,z5,z6]),(0,[z1,z1168,z2,z4,z5,z6]),(0,[z1077,z196,z2,z4,z5,z6])]],
   [[(0,[z117,z7,z582,z4,z5,z6]),(0,[z1,z1169,z2,z4,z5,z6]),(0,[z106,z1,z2,z310,z5,z6]),(0,[z13,z1,z143,z2,z4,z5]),(0,[z1,z7,z2,z219,z5,z6]),(0,[z16,z1,z7,z100,z2,z46])],[(0,[z1,z9,z698,z4,z5,z6]),(0,[z1,z7,z2,z1170,z5,z6]),(0,[z1,z86,z2,z239,z5,z6]),(0,[z49,z49,z2,z4,z5,z6])],[(0,[z244,z49,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z1171]),(0,[z1043,z1,z2,z4,z5,z6]),(0,[z79,z1,z7,z4,z468,z6]),(0,[z1,z7,z1172,z2,z4,z5])],[(0,[z18,z1,z23,z130,z5,z6]),(0,[z1,z7,z2,z5,z6,z1173]),(0,[z1,z7,z1044,z2,z5,z6])],[(0,[z1,z425,z2,z4,z5,z6]),(0,[z1,z7,z639,z4,z402,z6]),(1,[z79,z49,z4,z5,z6]),(0,[z1,z2,z15,z5,z12,z6]),(0,[z1,z7,z4,z5,z1102,z190]),(1,[z196,z16,z7,z2,z6]),(0,[z1,z2,z4,z5,z6,z1174])],[(0,[z1,z2,z31,z211,z4,z5]),(0,[z252,z9,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1175]),(0,[z1,z2,z1176,z4,z5,z6])],[(0,[z1,z22,z7,z2,z5,z260]),(0,[z1,z7,z2,z4,z1177,z6])],[(0,[z117,z425,z140,z4,z5,z6]),(0,[z1,z7,z80,z358,z5,z6]),(0,[z1,z7,z50,z494,z4,z6])],[(0,[z0,z1,z2,z5,z148,z6]),(0,[z1,z9,z142,z2,z5,z6]),(0,[z7,z1178,z2,z4,z5,z6])],[(0,[z18,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z1117,z5,z6]),(0,[z1,z1179,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z1180])],[(0,[z18,z1,z2,z32,z5,z114]),(0,[z1,z2,z38,z4,z5,z6]),(0,[z0,z62,z2,z4,z5,z6]),(0,[z1,z142,z2,z159,z5,z6]),(0,[z79,z1,z9,z4,z149,z6]),(0,[z1,z7,z219,z5,z395,z6])],[(0,[z49,z351,z2,z4,z5,z6]),(0,[z16,z1,z7,z2,z6,z46]),(0,[z1,z7,z2,z5,z136,z819])],[(0,[z1181,z1,z2,z4,z5,z6]),(0,[z1,z2,z31,z4,z402,z6]),(0,[z1,z7,z177,z100,z4,z5])],[(0,[z0,z174,z2,z4,z5,z6]),(0,[z0,z1,z2,z55,z5,z6]),(0,[z1182,z1,z2,z4,z5,z6]),(0,[z92,z191,z31,z4,z5,z6]),(0,[z184,z1,z142,z31,z5,z6]),(0,[z1,z259,z4,z74,z5,z6])],[(0,[z1,z2,z4,z849,z33,z6])],[(0,[z0,z1,z168,z2,z4,z5]),(0,[z1,z7,z2,z5,z819,z6])]],
   [[(0,[z1,z1183,z2,z4,z5,z6]),(0,[z1,z50,z494,z31,z4,z6]),(0,[z1,z1184,z2,z4,z5,z6]),(0,[z1,z143,z2,z52,z5,z6]),(0,[z252,z26,z7,z2,z4,z5])],[(0,[z1,z1185,z2,z4,z5,z6]),(0,[z484,z1,z96,z2,z4,z6]),(0,[z1,z9,z2,z5,z148,z6]),(0,[z444,z1,z31,z4,z5,z6]),(0,[z1,z7,z2,z1186,z4,z5]),(0,[z1187,z1,z2,z4,z5,z6]),(0,[z1,z41,z29,z80,z5,z6]),(0,[z1188,z1,z2,z4,z5,z6]),(0,[z252,z7,z2,z27,z4,z6])],[(0,[z226,z1,z7,z2,z4,z84]),(0,[z99,z7,z229,z4,z5,z87]),(0,[z2,z31,z1189,z4,z5,z6]),(0,[z1,z7,z168,z2,z50,z4]),(0,[z26,z1,z7,z2,z27,z4])],[(0,[z18,z1,z756,z2,z4,z5]),(0,[z99,z2,z31,z4,z5,z87]),(0,[z1082,z1,z7,z2,z4,z5])],[(0,[z92,z18,z191,z4,z5,z6]),(0,[z1,z7,z1190,z4,z5,z6]),(0,[z1,z1191,z2,z4,z5,z6]),(0,[z1,z7,z2,z5,z136,z592])],[(0,[z0,z1,z193,z2,z4,z5]),(0,[z49,z7,z276,z2,z5,z6]),(0,[z1,z7,z2,z1192,z5,z6])],[(0,[z18,z1,z2,z5,z256,z6]),(0,[z1,z2,z4,z5,z6,z1193]),(0,[z252,z7,z2,z4,z5,z6]),(0,[z1,z9,z2,z55,z5,z6])],[],[(0,[z1,z14,z19,z4,z5,z6])],[(0,[z1,z2,z4,z109,z5,z6]),(0,[z92,z191,z38,z4,z5,z6]),(0,[z1,z7,z142,z2,z5,z6]),(0,[z1,z7,z276,z94,z2,z5]),(0,[z1,z2,z4,z5,z6,z1194])],[(0,[z1,z7,z20,z139,z2,z5]),(0,[z1,z94,z31,z4,z74,z5])],[(0,[z0,z1,z2,z4,z5,z1195]),(0,[z21,z1,z7,z2,z225,z5]),(0,[z1,z1196,z2,z4,z5,z6]),(0,[z106,z1,z2,z211,z4,z5]),(0,[z1,z1197,z2,z4,z5,z6])],[(0,[z0,z2,z4,z5,z6,z186]),(0,[z11,z1,z2,z4,z33,z6]),(0,[z1,z1198,z2,z4,z5,z6])],[(0,[z92,z1,z197,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z1199]),(0,[z1,z2,z127,z4,z5,z6]),(0,[z1,z168,z2,z4,z64,z5]),(0,[z1,z250,z10,z4,z5,z6]),(0,[z79,z1,z127,z4,z5,z6])],[(0,[z18,z1,z773,z4,z5,z6]),(0,[z0,z484,z1,z2,z4,z6]),(0,[z1,z139,z425,z2,z4,z5]),(0,[z1,z1200,z2,z4,z5,z6])],[(0,[z1,z2,z4,z5,z1201,z6]),(0,[z1,z907,z639,z4,z5,z6]),(0,[z1,z7,z1202,z2,z4,z5])]],
   [[(0,[z18,z1,z733,z2,z4,z5]),(0,[z0,z2,z4,z5,z6,z261]),(0,[z1,z7,z123,z193,z4,z5]),(0,[z16,z1,z7,z2,z6,z866]),(0,[z1,z4,z5,z395,z347,z6])],[(0,[z1,z1203,z2,z4,z5,z6]),(0,[z1,z143,z2,z4,z5,z6]),(0,[z1,z7,z142,z74,z5,z6])],[(0,[z1,z7,z2,z5,z148,z6]),(0,[z1,z2,z31,z4,z5,z480])],[(0,[z1,z7,z744,z4,z5,z6]),(0,[z92,z1,z7,z20,z5,z6]),(0,[z1,z2,z1204,z4,z5,z6]),(0,[z1,z276,z31,z74,z5,z6]),(0,[z7,z2,z4,z5,z1062,z6])],[(0,[z1,z7,z2,z795,z5,z6]),(0,[z1,z7,z4,z1205,z5,z6]),(0,[z49,z2,z4,z5,z1206,z6]),(0,[z1,z2,z4,z5,z6,z1207])],[(0,[z1,z7,z2,z4,z5,z1208])],[(0,[z1,z229,z1209,z4,z5,z6]),(0,[z1,z276,z400,z2,z5,z6]),(0,[z1,z7,z2,z1210,z5,z6])],[(0,[z13,z1,z2,z4,z5,z320]),(0,[z1,z7,z139,z2,z224,z4]),(0,[z1,z1211,z2,z4,z5,z6]),(0,[z1,z7,z2,z1212,z5,z6]),(0,[z1,z7,z2,z4,z5,z1213]),(0,[z1214,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z55,z5,z6]),(0,[z1215,z7,z2,z4,z5,z6])],[(0,[z1,z7,z2,z1216,z5,z6]),(0,[z7,z2,z4,z5,z6,z1217])],[(0,[z18,z2,z4,z5,z35,z6]),(0,[z1218,z1,z2,z4,z5,z6]),(0,[z28,z7,z2,z402,z97,z6]),(0,[z7,z2,z4,z795,z5,z6])],[(0,[z1,z118,z2,z4,z5,z6]),(0,[z0,z117,z140,z4,z5,z6]),(0,[z49,z2,z173,z4,z5,z6]),(0,[z184,z1,z31,z4,z5,z6])],[(0,[z1,z7,z2,z5,z1219,z6]),(0,[z1,z7,z193,z639,z4,z5])],[(0,[z28,z7,z193,z2,z97,z5]),(0,[z99,z7,z4,z5,z102,z87]),(0,[z1,z1220,z2,z4,z5,z6]),(0,[z1,z31,z4,z5,z178,z6]),(0,[z1,z7,z14,z55,z5,z192]),(0,[z1,z1221,z2,z4,z5,z6]),(0,[z1,z1222,z2,z4,z5,z6])],[(0,[z18,z1,z2,z4,z5,z480]),(0,[z11,z1,z2,z4,z179,z6]),(0,[z1,z2,z4,z1223,z5,z6]),(0,[z1,z14,z143,z4,z5,z192])],[(0,[z105,z1,z2,z4,z957,z6]),(0,[z1,z7,z2,z4,z5,z1224]),(0,[z235,z1,z2,z4,z5,z649]),(0,[z1,z7,z2,z5,z6,z1225])],[(0,[z44,z79,z1,z31,z4,z6]),(0,[z1,z1226,z2,z4,z5,z6]),(0,[z1,z1227,z2,z4,z5,z6])]],
   [[(0,[z49,z2,z19,z4,z5,z6]),(0,[z1,z7,z2,z4,z1228,z6]),(0,[z0,z598,z2,z4,z5,z6]),(0,[z1,z2,z1229,z4,z5,z6]),(0,[z1,z7,z2,z1230,z4,z5]),(0,[z1,z2,z31,z5,z6,z924]),(0,[z1,z22,z259,z2,z5,z6])],[(0,[z18,z1,z151,z4,z5,z190]),(0,[z1,z165,z2,z4,z5,z6]),(0,[z1,z9,z20,z2,z5,z6]),(0,[z1,z96,z2,z4,z402,z6]),(0,[z1,z7,z4,z5,z1231,z6]),(0,[z105,z1,z2,z50,z4,z6]),(0,[z1,z51,z494,z4,z64,z6])],[(0,[z21,z18,z2,z173,z5,z6]),(0,[z99,z295,z7,z2,z4,z5]),(0,[z1,z142,z2,z445,z5,z6]),(0,[z1,z23,z259,z130,z5,z6]),(0,[z1,z100,z2,z4,z5,z217]),(0,[z1,z7,z2,z219,z134,z189])],[(0,[z1,z194,z2,z4,z5,z6]),(0,[z166,z92,z1,z7,z4,z6]),(0,[z49,z9,z2,z4,z5,z6]),(0,[z1,z22,z142,z2,z5,z6]),(0,[z1,z7,z2,z5,z1232,z6]),(0,[z1,z494,z4,z64,z5,z6])],[(0,[z117,z165,z140,z4,z5,z6]),(0,[z1,z324,z31,z4,z5,z6]),(0,[z1,z745,z312,z2,z5,z6]),(0,[z1,z7,z4,z5,z192,z1102]),(0,[z26,z1,z7,z2,z219,z5])],[(0,[z1,z621,z31,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z1195]),(0,[z1,z457,z2,z31,z5,z6]),(0,[z1,z215,z474,z2,z4,z5]),(0,[z1,z7,z2,z4,z1233,z6]),(0,[z1,z7,z1234,z4,z5,z6]),(0,[z7,z2,z1189,z4,z5,z6]),(0,[z1,z7,z2,z1235,z5,z6])],[(0,[z1,z7,z123,z225,z4,z5]),(0,[z99,z7,z582,z2,z4,z5]),(0,[z142,z2,z382,z31,z5,z6]),(0,[z1,z2,z4,z134,z347,z189])],[(0,[z1,z7,z1236,z4,z5,z6]),(0,[z7,z2,z4,z5,z89,z485])],[(0,[z1237,z1,z7,z2,z5,z6]),(0,[z1,z7,z2,z4,z5,z1238]),(0,[z28,z2,z98,z97,z5,z6]),(0,[z1,z930,z2,z4,z5,z6]),(0,[z1,z7,z168,z4,z74,z5])],[(0,[z1,z2,z1239,z4,z5,z6]),(0,[z382,z31,z4,z74,z5,z6]),(0,[z113,z1,z144,z2,z4,z5])],[(0,[z1,z2,z1240,z4,z5,z6]),(0,[z1,z9,z2,z1241,z5,z6]),(0,[z106,z1,z330,z2,z68,z5]),(0,[z79,z1,z7,z4,z597,z6]),(0,[z1,z2,z4,z5,z1242,z6])],[(0,[z18,z1,z2,z4,z134,z189]),(0,[z1243,z1,z2,z4,z5,z6])],[(0,[z1244,z1,z7,z2,z4,z6]),(0,[z1,z1209,z2,z4,z5,z6]),(0,[z7,z2,z4,z5,z6,z1245]),(0,[z1246,z1,z2,z4,z5,z6])],[(0,[z105,z79,z1,z4,z5,z6]),(0,[z1,z9,z116,z4,z5,z6]),(0,[z1,z1247,z2,z4,z5,z6]),(0,[z1,z639,z98,z4,z5,z6]),(0,[z1,z2,z31,z4,z1055,z6]),(0,[z124,z49,z7,z2,z4,z6]),(0,[z1,z7,z1248,z4,z5,z6]),(0,[z13,z1,z2,z5,z403,z133]),(0,[z1,z7,z14,z4,z5,z1102]),(0,[z196,z7,z2,z17,z5,z6])],[(0,[z18,z1,z330,z2,z4,z5]),(0,[z1,z9,z10,z4,z5,z6]),(0,[z1,z1086,z2,z31,z5,z6]),(0,[z1,z1249,z2,z4,z5,z6])],[(0,[z18,z1,z2,z4,z328,z6]),(0,[z18,z1,z144,z2,z5,z136]),(0,[z2,z382,z38,z4,z5,z6]),(0,[z99,z49,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z1250,z6]),(0,[z1,z1251,z2,z4,z5,z6])]],
   [[(0,[z18,z1,z155,z4,z74,z6]),(0,[z105,z49,z2,z4,z5,z6]),(0,[z1,z1252,z2,z4,z5,z6]),(0,[z1,z7,z2,z181,z256,z6]),(0,[z113,z1,z2,z5,z136,z6]),(0,[z1,z1253,z2,z4,z5,z6])],[(0,[z0,z573,z2,z4,z5,z6]),(0,[z1,z7,z2,z1254,z5,z6]),(0,[z44,z327,z7,z2,z4,z6]),(0,[z1,z7,z2,z1255,z5,z6]),(0,[z1,z2,z32,z5,z218,z114])],[(0,[z1,z7,z20,z2,z5,z6]),(0,[z1,z2,z4,z5,z1256,z6])],[(0,[z1257,z1,z2,z4,z5,z6]),(0,[z7,z2,z4,z5,z6,z1258]),(0,[z1259,z1,z2,z4,z5,z6])],[(0,[z49,z7,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1260]),(0,[z1,z7,z2,z4,z5,z1261]),(0,[z1,z1009,z2,z4,z5,z6])],[(0,[z1,z7,z2,z4,z5,z1262]),(0,[z49,z2,z4,z5,z6,z465]),(0,[z1,z2,z31,z4,z963,z6]),(0,[z1,z364,z31,z4,z5,z6])],[(0,[z79,z1,z7,z4,z620,z6]),(0,[z1,z2,z788,z68,z5,z6]),(0,[z16,z1,z7,z2,z5,z436]),(0,[z37,z1,z7,z2,z32,z5])],[(0,[z680,z18,z2,z4,z5,z6]),(0,[z1,z1263,z2,z4,z5,z6])],[(0,[z0,z1,z2,z239,z5,z6]),(0,[z1,z7,z2,z1264,z5,z6]),(0,[z124,z1,z168,z2,z4,z6]),(0,[z1073,z2,z31,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1265]),(0,[z252,z7,z2,z4,z134,z189])],[(0,[z58,z1,z2,z4,z5,z6]),(0,[z1,z1266,z2,z4,z5,z6]),(0,[z1,z7,z1267,z4,z5,z6]),(0,[z79,z1,z7,z4,z481,z6])],[(0,[z1,z1268,z2,z4,z5,z6])],[(0,[z18,z654,z2,z4,z5,z6]),(0,[z1,z7,z2,z1241,z5,z6]),(0,[z1,z142,z94,z2,z31,z5]),(0,[z1,z51,z2,z127,z4,z6]),(0,[z1,z7,z1269,z2,z4,z6]),(0,[z1,z7,z29,z80,z5,z260])],[(0,[z1,z20,z2,z31,z5,z6]),(0,[z124,z1,z2,z4,z33,z6]),(0,[z1,z2,z4,z5,z1270,z6])],[(0,[z1,z1271,z2,z4,z5,z6]),(0,[z0,z1,z2,z1272,z5,z6]),(0,[z0,z166,z1,z2,z4,z6]),(0,[z92,z7,z4,z5,z601,z6]),(0,[z1,z2,z4,z5,z6,z1273]),(0,[z1,z7,z2,z5,z136,z8]),(0,[z1,z7,z2,z4,z5,z794]),(0,[z1274,z1,z7,z2,z4,z5])],[(0,[z18,z919,z2,z4,z5,z6]),(0,[z976,z2,z31,z4,z5,z6]),(0,[z1,z1275,z7,z2,z4,z5]),(0,[z1,z1276,z2,z4,z5,z6])],[(0,[z1,z29,z31,z80,z5,z6]),(0,[z1,z7,z2,z4,z1277,z6]),(0,[z1,z9,z2,z1278,z5,z6]),(0,[z106,z1,z2,z211,z68,z5]),(0,[z1,z2,z4,z64,z6,z699])]],
   [[(0,[z1,z2,z1279,z4,z5,z6]),(0,[z49,z2,z80,z4,z5,z6])],[(0,[z18,z1,z14,z4,z5,z192]),(0,[z16,z1,z7,z2,z651,z6]),(0,[z1,z9,z2,z239,z5,z6]),(0,[z1,z7,z229,z181,z4,z6]),(0,[z1,z9,z276,z31,z5,z6])],[(0,[z92,z7,z616,z4,z5,z6]),(0,[z1,z7,z5,z313,z148,z6]),(0,[z1,z2,z31,z181,z4,z6])],[(0,[z28,z18,z2,z97,z5,z6]),(0,[z1,z7,z2,z824,z4,z5]),(0,[z18,z1,z2,z211,z4,z5]),(0,[z0,z1,z139,z2,z4,z5])],[(0,[z13,z1,z501,z2,z4,z5]),(0,[z1,z7,z1280,z4,z5,z6]),(0,[z7,z326,z4,z5,z6,z261])],[(0,[z196,z18,z2,z4,z5,z6]),(0,[z58,z2,z140,z4,z5,z6]),(0,[z124,z1,z2,z619,z4,z6]),(0,[z1,z1281,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1282]),(0,[z1,z7,z2,z760,z4,z189])],[(1,[z49,z2,z4,z5,z6]),(0,[z1,z7,z931,z4,z5,z6]),(0,[z44,z327,z7,z2,z85,z6]),(0,[z1,z257,z168,z2,z4,z5]),(0,[z1,z7,z4,z5,z1283,z6]),(0,[z1,z2,z4,z5,z6,z1284]),(0,[z1,z1285,z2,z4,z5,z6])],[(0,[z176,z18,z2,z4,z5,z6]),(0,[z49,z191,z2,z4,z5,z6]),(0,[z1,z2,z1286,z4,z5,z6]),(0,[z1,z142,z2,z5,z546,z6]),(0,[z1,z1287,z2,z4,z5,z6])],[(0,[z1,z1288,z2,z4,z5,z6]),(0,[z1,z9,z4,z5,z313,z6]),(0,[z13,z1,z312,z2,z4,z5])],[(0,[z1,z2,z31,z778,z5,z6]),(0,[z1,z7,z2,z32,z5,z346]),(0,[z1289,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z1290,z5,z6])],[(0,[z18,z1,z2,z4,z402,z6]),(0,[z1,z7,z1291,z2,z4,z5]),(0,[z1,z7,z2,z4,z5,z1292]),(0,[z21,z49,z2,z4,z5,z6]),(0,[z677,z1,z31,z4,z5,z6]),(0,[z106,z1,z2,z575,z5,z6]),(0,[z1,z29,z400,z80,z5,z6])],[(0,[z1293,z1,z2,z4,z5,z6]),(0,[z1,z7,z181,z4,z102,z6]),(0,[z1,z7,z2,z5,z708,z6]),(0,[z79,z1,z7,z494,z4,z6])],[(0,[z1,z1294,z2,z4,z5,z6]),(0,[z1,z9,z139,z2,z4,z5]),(0,[z1,z168,z2,z4,z5,z465]),(0,[z1243,z252,z2,z4,z5,z6])],[(0,[z1,z7,z2,z1295,z5,z6]),(0,[z1,z7,z2,z1296,z5,z6]),(0,[z452,z1,z7,z2,z4,z134])],[(0,[z1297,z1,z2,z4,z5,z6]),(0,[z7,z2,z4,z84,z81,z5]),(0,[z79,z1,z31,z4,z74,z6]),(0,[z49,z22,z2,z4,z5,z6]),(0,[z1,z7,z2,z1298,z4,z6])],[(0,[z1,z1299,z2,z4,z5,z6]),(0,[z1,z4,z5,z102,z180,z6]),(0,[z1,z7,z4,z5,z6,z1102])]],
   [[(0,[z1,z7,z2,z1278,z5,z6]),(0,[z11,z1,z187,z2,z4,z6]),(0,[z237,z1,z2,z4,z134,z189])],[(0,[z1,z7,z2,z1300,z5,z6]),(0,[z166,z1,z7,z474,z2,z4]),(0,[z1,z1301,z2,z4,z5,z6]),(0,[z13,z1,z94,z2,z4,z5]),(0,[z1,z7,z4,z5,z1302,z6])],[(0,[z1,z19,z4,z5,z6,z190]),(0,[z279,z18,z2,z4,z5,z6]),(0,[z1,z7,z2,z239,z5,z6]),(0,[z1,z123,z98,z4,z5,z6]),(0,[z1,z7,z29,z270,z5,z6]),(0,[z1,z7,z2,z1303,z5,z6]),(0,[z1304,z1,z7,z2,z4,z5])],[(0,[z1,z7,z193,z2,z4,z402]),(0,[z49,z151,z2,z4,z5,z6]),(0,[z1,z31,z4,z57,z5,z6])],[(0,[z1,z7,z4,z5,z1305,z6]),(0,[z1,z7,z2,z4,z1306,z6]),(0,[z1,z7,z2,z1307,z5,z6]),(0,[z1,z9,z255,z4,z5,z6]),(0,[z1,z1308,z2,z4,z5,z6]),(0,[z1,z7,z171,z4,z5,z192])],[(0,[z18,z1,z998,z2,z4,z5]),(0,[z18,z1,z94,z2,z4,z5]),(0,[z105,z92,z191,z4,z5,z6]),(0,[z1,z250,z271,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z1309])],[(0,[z0,z1,z2,z225,z4,z5]),(0,[z0,z1,z29,z80,z5,z6]),(0,[z1310,z1,z2,z4,z5,z6]),(0,[z1,z7,z1311,z2,z5,z6]),(0,[z1,z9,z2,z5,z1312,z6]),(0,[z1,z257,z7,z2,z55,z5]),(0,[z1,z1313,z7,z4,z5,z6])],[(0,[z1,z7,z2,z1272,z5,z6])],[(0,[z1,z7,z2,z5,z965,z6])],[(0,[z1,z7,z4,z5,z313,z6]),(0,[z329,z1,z2,z310,z5,z6]),(0,[z1,z2,z4,z5,z849,z6])],[(0,[z18,z706,z2,z4,z5,z6]),(0,[z132,z49,z2,z4,z5,z6]),(1,[z49,z276,z2,z5,z6]),(0,[z1,z7,z1314,z4,z5,z6])],[(0,[z0,z1,z20,z2,z5,z6]),(0,[z1,z7,z1315,z4,z5,z6]),(0,[z1,z1316,z123,z4,z5,z6]),(0,[z1,z168,z276,z2,z31,z5]),(0,[z252,z7,z2,z4,z134,z6])],[(0,[z1,z7,z457,z139,z2,z5]),(0,[z327,z1,z61,z7,z2,z5]),(0,[z49,z2,z4,z1317,z5,z6]),(0,[z1,z7,z151,z600,z4,z5]),(0,[z1,z7,z177,z4,z5,z436]),(0,[z1,z1318,z2,z4,z5,z6]),(0,[z1319,z1,z2,z4,z5,z6])],[(0,[z1,z7,z1320,z2,z4,z5]),(0,[z1321,z1,z7,z2,z4,z6]),(0,[z0,z1,z2,z5,z424,z6]),(0,[z1,z7,z139,z2,z4,z5])],[(0,[z44,z9,z2,z4,z85,z6]),(0,[z49,z2,z50,z31,z4,z6]),(0,[z79,z382,z31,z4,z5,z6]),(0,[z1,z168,z2,z31,z4,z5]),(0,[z1,z94,z2,z4,z5,z546])],[(0,[z1,z7,z1322,z4,z5,z6]),(0,[z1,z1323,z2,z4,z5,z6]),(0,[z1,z2,z1324,z4,z5,z6]),(0,[z1,z464,z31,z4,z5,z6]),(0,[z1,z9,z2,z225,z4,z5]),(0,[z1,z7,z2,z1325,z5,z6]),(0,[z1,z151,z31,z4,z5,z190]),(0,[z7,z142,z2,z382,z5,z6]),(0,[z1,z9,z29,z80,z5,z6]),(0,[z1,z7,z326,z219,z5,z6])]],
   [[(0,[z1,z197,z31,z4,z5,z6]),(0,[z1,z1326,z2,z4,z5,z6]),(0,[z1,z1327,z2,z4,z5,z6]),(0,[z1,z7,z1328,z4,z5,z6]),(0,[z124,z2,z382,z31,z4,z6]),(0,[z1,z494,z31,z4,z5,z6]),(0,[z124,z1,z2,z4,z111,z6]),(0,[z1,z1329,z2,z4,z5,z6]),(0,[z1,z7,z2,z1330,z5,z6])],[(0,[z70,z18,z2,z4,z5,z6]),(0,[z327,z18,z1,z2,z5,z6]),(0,[z1,z1331,z2,z4,z5,z6]),(0,[z237,z1,z2,z4,z5,z6]),(0,[z1,z1332,z2,z4,z5,z6]),(0,[z1182,z252,z2,z4,z5,z6])],[(0,[z408,z18,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z1333,z6]),(0,[z1,z2,z4,z1334,z5,z6]),(0,[z44,z7,z2,z4,z466,z6]),(0,[z1,z1335,z2,z4,z5,z6]),(0,[z1,z1336,z2,z4,z5,z6])],[(0,[z49,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z84,z5]),(0,[z79,z226,z1,z31,z4,z6]),(0,[z1,z155,z31,z4,z74,z6]),(0,[z1,z1337,z2,z4,z5,z6]),(0,[z1,z1338,z2,z4,z5,z6]),(0,[z1339,z1,z2,z4,z5,z6])],[(0,[z0,z16,z1,z2,z6,z46]),(0,[z1,z61,z194,z2,z4,z5]),(0,[z1,z961,z2,z31,z4,z5]),(0,[z1,z168,z2,z4,z159,z5]),(0,[z11,z1,z2,z4,z370,z6]),(0,[z1,z7,z2,z32,z5,z819])],[(0,[z1340,z7,z2,z4,z5,z6])],[(0,[z1,z2,z4,z387,z5,z6]),(0,[z1,z7,z2,z4,z5,z865]),(0,[z1,z7,z2,z1341,z4,z5]),(0,[z2,z382,z31,z4,z5,z6]),(0,[z1,z9,z2,z5,z424,z6]),(1,[z1,z7,z4,z716,z6])],[(0,[z106,z1,z2,z246,z5,z6]),(0,[z1,z7,z1342,z4,z5,z6]),(0,[z1343,z1,z2,z4,z5,z6]),(0,[z99,z7,z2,z239,z5,z87]),(0,[z1,z9,z4,z5,z395,z6]),(0,[z1,z7,z2,z5,z1312,z6]),(0,[z13,z106,z1,z2,z32,z5]),(0,[z1,z2,z4,z5,z12,z442]),(0,[z1,z7,z2,z5,z6,z866])],[(0,[z18,z1,z326,z4,z5,z6]),(0,[z1,z7,z2,z760,z4,z6])],[(0,[z0,z244,z2,z4,z5,z89]),(0,[z1,z2,z4,z5,z6,z1344]),(0,[z1,z9,z2,z4,z5,z1345]),(0,[z1,z9,z2,z5,z403,z6])],[(0,[z105,z1,z2,z4,z757,z6]),(0,[z0,z1,z457,z2,z5,z6]),(0,[z1,z7,z474,z20,z2,z5]),(1,[z124,z49,z2,z4,z6]),(0,[z7,z1346,z2,z4,z5,z6])],[(0,[z1,z7,z2,z32,z5,z587]),(0,[z1347,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z5,z819,z114])],[(0,[z1,z9,z2,z4,z84,z5]),(0,[z1,z2,z4,z64,z849,z6])],[(0,[z1,z7,z2,z1348,z5,z6]),(0,[z0,z1,z271,z4,z5,z6]),(0,[z28,z7,z2,z225,z97,z5]),(0,[z1,z1349,z2,z4,z5,z6]),(0,[z1,z7,z2,z32,z575,z5])],[(0,[z1,z400,z2,z4,z5,z260]),(0,[z1,z7,z2,z4,z6,z866]),(0,[z113,z1,z7,z2,z32,z5])],[(0,[z44,z7,z2,z4,z85,z6]),(0,[z1,z1350,z2,z4,z5,z6]),(1,[z1,z877,z4,z5,z6]),(0,[z1162,z2,z31,z4,z5,z6])]],
   [[(0,[z0,z2,z4,z5,z446,z6]),(0,[z1,z7,z2,z225,z4,z5]),(0,[z1,z7,z29,z80,z5,z6]),(0,[z1,z7,z155,z4,z716,z6]),(0,[z1,z7,z1351,z4,z5,z6]),(0,[z1,z7,z144,z2,z438,z5])],[(0,[z1,z7,z1352,z4,z5,z6]),(0,[z1,z2,z4,z5,z1353,z6]),(0,[z1,z513,z31,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1354]),(0,[z1,z24,z2,z55,z5,z6])],[(0,[z58,z18,z2,z4,z5,z6]),(0,[z244,z9,z2,z4,z5,z89])],[(0,[z0,z2,z287,z4,z5,z6]),(0,[z1,z9,z457,z2,z5,z6]),(0,[z1355,z1,z7,z4,z5,z6]),(0,[z1,z7,z1356,z4,z5,z6]),(0,[z105,z1,z276,z2,z5,z6]),(0,[z1,z276,z2,z50,z31,z6]),(0,[z124,z7,z2,z382,z4,z6]),(0,[z1,z7,z144,z2,z65,z5])],[(0,[z21,z7,z2,z5,z138,z6])],[(0,[z0,z44,z2,z4,z85,z6]),(0,[z1,z457,z425,z2,z5,z6]),(0,[z44,z7,z2,z4,z651,z6]),(0,[z1,z94,z2,z31,z4,z5]),(0,[z1,z7,z2,z4,z1357,z6]),(0,[z252,z7,z326,z4,z5,z6])],[(0,[z864,z1,z7,z2,z4,z6]),(0,[z18,z1,z494,z4,z5,z6]),(0,[z1,z2,z1358,z4,z5,z6]),(0,[z1,z193,z2,z98,z4,z5]),(0,[z1,z1359,z2,z4,z5,z6]),(0,[z1,z100,z2,z31,z4,z5]),(0,[z1,z9,z271,z4,z5,z6]),(0,[z1,z1360,z2,z4,z5,z6])],[(0,[z49,z1,z276,z2,z5,z6]),(0,[z1,z2,z31,z4,z5,z1171]),(0,[z1,z7,z2,z4,z5,z1361]),(0,[z1,z7,z2,z5,z424,z6])],[(0,[z1,z101,z31,z4,z5,z6]),(0,[z1,z150,z2,z4,z5,z6]),(0,[z1032,z1,z7,z2,z4,z6]),(0,[z124,z1,z7,z168,z2,z4]),(0,[z1033,z1,z7,z2,z4,z6]),(0,[z1,z7,z4,z5,z395,z6])],[(0,[z1,z7,z1362,z4,z5,z6]),(0,[z1,z1363,z2,z4,z5,z6]),(0,[z124,z1,z51,z2,z4,z6])],[(0,[z1,z7,z2,z4,z5,z1345]),(0,[z1,z7,z2,z5,z403,z6])],[(0,[z117,z132,z2,z4,z5,z6]),(0,[z1,z60,z2,z4,z5,z6]),(0,[z1,z1364,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z12,z813]),(0,[z1,z1365,z2,z4,z5,z6]),(0,[z1,z326,z4,z5,z347,z6])],[(0,[z1,z545,z31,z4,z5,z6]),(0,[z49,z2,z4,z5,z6,z114]),(0,[z1,z94,z143,z2,z4,z5]),(0,[z1,z257,z2,z4,z5,z12]),(0,[z1,z7,z2,z1366,z5,z6]),(0,[z1,z1367,z2,z4,z5,z6]),(0,[z1,z2,z4,z1368,z5,z6])],[(0,[z1,z7,z2,z4,z84,z5]),(0,[z300,z2,z4,z5,z6,z36])],[(0,[z117,z60,z140,z4,z5,z6]),(0,[z1,z1369,z2,z4,z5,z6])],[(0,[z105,z1,z2,z4,z5,z750]),(0,[z132,z92,z191,z4,z5,z6]),(0,[z44,z99,z7,z2,z4,z134]),(0,[z327,z1,z9,z2,z5,z6]),(0,[z244,z2,z4,z5,z89,z363])]],
   [[(0,[z1,z1370,z2,z4,z5,z6]),(0,[z1,z7,z4,z5,z1371,z6]),(0,[z44,z7,z2,z558,z4,z6]),(0,[z1,z554,z31,z4,z5,z6]),(0,[z124,z1,z187,z2,z4,z6])],[(0,[z1,z19,z4,z130,z5,z6]),(0,[z1,z2,z4,z5,z6,z1372])],[(0,[z0,z1,z4,z5,z313,z6]),(0,[z1,z155,z127,z4,z74,z6])],[(0,[z244,z7,z2,z4,z5,z89]),(0,[z26,z1,z7,z2,z4,z372]),(0,[z1,z168,z94,z2,z4,z5]),(0,[z1,z9,z2,z4,z5,z436]),(0,[z1,z4,z5,z1101,z395,z6])],[(0,[z1,z7,z457,z2,z5,z6]),(0,[z21,z7,z40,z2,z5,z6]),(0,[z1,z2,z1373,z4,z5,z6]),(0,[z1,z7,z2,z788,z5,z6]),(0,[z1,z1374,z2,z4,z5,z6]),(0,[z1,z7,z1375,z4,z5,z6])],[(0,[z409,z18,z2,z4,z5,z6]),(0,[z18,z390,z2,z4,z5,z6]),(0,[z28,z96,z2,z97,z5,z6]),(0,[z79,z1,z7,z703,z4,z6]),(0,[z1,z1376,z2,z4,z5,z6])],[(0,[z1,z96,z193,z2,z4,z5]),(0,[z1,z1377,z2,z4,z5,z6]),(0,[z327,z1,z2,z31,z5,z6]),(0,[z1293,z196,z2,z4,z5,z6])],[(0,[z1,z1378,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z1379,z6]),(0,[z1,z7,z271,z4,z5,z6]),(0,[z1,z1380,z2,z4,z5,z6])],[(0,[z1,z229,z31,z4,z5,z6]),(0,[z1,z7,z2,z239,z328,z6]),(0,[z1,z142,z259,z2,z5,z6]),(0,[z1381,z1,z2,z4,z5,z6])],[(0,[z28,z484,z7,z2,z4,z6]),(0,[z1,z31,z4,z5,z6,z258]),(0,[z1,z9,z877,z4,z5,z6])],[(0,[z1,z1382,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z1383,z6]),(0,[z184,z382,z31,z4,z5,z6]),(0,[z1,z972,z259,z2,z4,z5]),(0,[z1,z7,z2,z4,z5,z1384]),(0,[z1,z4,z5,z1385,z178,z6]),(0,[z2,z4,z5,z347,z6,z261])],[(0,[z1,z7,z2,z4,z5,z1386]),(0,[z0,z1,z2,z50,z4,z6]),(0,[z327,z226,z1,z7,z2,z6]),(0,[z1,z7,z2,z4,z5,z915]),(0,[z1,z7,z129,z130,z5,z6]),(0,[z1,z1222,z326,z4,z5,z6])],[(0,[z117,z215,z2,z4,z5,z6]),(0,[z1,z20,z425,z2,z5,z6]),(0,[z2,z31,z4,z5,z765,z6]),(0,[z1,z257,z7,z2,z15,z5]),(0,[z1387,z7,z2,z4,z5,z6]),(0,[z1,z7,z2,z55,z5,z192]),(0,[z1,z7,z100,z4,z5,z178])],[(0,[z1,z7,z2,z4,z5,z1388])],[(0,[z132,z1,z19,z4,z5,z6]),(0,[z18,z633,z2,z4,z5,z6]),(0,[z1,z2,z1389,z4,z5,z6]),(0,[z1,z1016,z2,z31,z4,z5])],[(0,[z117,z79,z18,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z865]),(0,[z1,z2,z31,z893,z5,z6]),(0,[z196,z300,z2,z4,z5,z6]),(0,[z1,z1390,z2,z4,z5,z6])]],
   [[(0,[z18,z1,z2,z181,z4,z6]),(0,[z1,z7,z2,z4,z1391,z6]),(0,[z308,z1,z7,z151,z4,z5]),(0,[z92,z118,z191,z4,z5,z6]),(0,[z1,z96,z639,z4,z5,z6]),(0,[z1,z23,z31,z130,z5,z6]),(0,[z49,z10,z2,z4,z5,z6])],[(0,[z531,z18,z2,z4,z5,z6]),(0,[z1,z420,z2,z4,z5,z6]),(0,[z1,z2,z3,z68,z5,z6]),(0,[z1,z1392,z2,z4,z5,z6])],[(0,[z18,z2,z4,z5,z6,z413]),(0,[z1,z7,z2,z4,z134,z657]),(0,[z1,z7,z2,z56,z397,z6]),(1,[z124,z1,z168,z2,z4]),(0,[z49,z2,z4,z5,z33,z6])],[(0,[z1,z2,z4,z1393,z5,z6]),(0,[z1,z7,z4,z5,z1394,z6]),(0,[z0,z95,z2,z4,z5,z6]),(0,[z1,z2,z4,z328,z180,z6]),(0,[z1,z2,z4,z5,z1385,z6])],[(0,[z1,z9,z2,z50,z4,z6]),(0,[z1,z7,z29,z80,z5,z480]),(0,[z1,z7,z2,z4,z5,z436]),(0,[z7,z2,z4,z5,z6,z1395])],[(0,[z18,z1,z827,z2,z5,z6]),(0,[z0,z1,z61,z2,z4,z5]),(0,[z1396,z49,z2,z4,z5,z6]),(0,[z1,z7,z2,z32,z5,z543])],[(0,[z517,z18,z2,z4,z5,z6]),(0,[z0,z1,z2,z1348,z5,z6]),(0,[z44,z7,z2,z4,z84,z5]),(0,[z1,z2,z1397,z4,z5,z6]),(0,[z1,z2,z4,z5,z952,z6]),(0,[z1,z326,z31,z4,z5,z6]),(0,[z7,z2,z5,z424,z6,z261])],[(0,[z18,z1,z4,z5,z102,z6]),(0,[z1,z2,z4,z5,z6,z363]),(0,[z0,z523,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z1398]),(0,[z1,z7,z2,z4,z1399,z6]),(0,[z1,z2,z31,z5,z148,z6]),(0,[z124,z1,z142,z2,z4,z6]),(0,[z124,z1,z7,z276,z2,z6])],[(0,[z1,z7,z2,z911,z4,z6]),(0,[z1,z7,z2,z5,z938,z6]),(0,[z1400,z7,z2,z4,z5,z6])],[(0,[z83,z1,z2,z4,z5,z223]),(0,[z1,z1401,z2,z4,z5,z6]),(0,[z1,z437,z31,z4,z5,z6]),(0,[z1,z22,z400,z2,z5,z6]),(0,[z79,z1,z250,z4,z149,z6]),(0,[z1,z7,z2,z4,z716,z6]),(1,[z252,z7,z2,z4,z134])],[(0,[z1,z215,z2,z4,z5,z6]),(0,[z0,z49,z2,z4,z5,z6]),(0,[z1,z7,z2,z5,z6,z1402]),(0,[z7,z191,z768,z4,z5,z6]),(0,[z1,z7,z1403,z4,z5,z6]),(0,[z1,z7,z877,z4,z5,z6]),(0,[z1404,z49,z2,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z1405])],[(0,[z1,z1406,z2,z4,z5,z6]),(0,[z28,z7,z639,z97,z5,z6]),(0,[z69,z1,z4,z387,z5,z6]),(0,[z1,z2,z1407,z4,z5,z6])],[(0,[z209,z18,z2,z4,z5,z6]),(0,[z1,z2,z31,z55,z5,z6]),(0,[z1,z7,z2,z4,z946,z6]),(0,[z1,z2,z4,z5,z6,z1408]),(0,[z1409,z1,z2,z4,z5,z6]),(0,[z901,z1,z4,z5,z395,z6])],[(0,[z1,z7,z2,z1410,z5,z6]),(0,[z117,z215,z140,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z1102])],[(0,[z18,z2,z38,z4,z5,z6]),(0,[z1411,z7,z2,z4,z5,z6]),(0,[z11,z1,z2,z4,z514,z6]),(0,[z1,z1412,z2,z4,z5,z6])],[(0,[z579,z1,z19,z4,z5,z6]),(0,[z0,z1,z2,z56,z17,z6]),(0,[z1,z7,z1413,z4,z5,z6]),(0,[z124,z1,z7,z2,z4,z6])]],
   [[(0,[z1,z150,z151,z4,z5,z190])],[(0,[z484,z18,z1,z2,z4,z6]),(0,[z0,z1,z4,z5,z395,z6]),(0,[z1,z7,z1414,z2,z5,z6]),(0,[z1,z7,z1415,z2,z5,z6]),(0,[z49,z2,z2,z4,z5,z6]),(0,[z106,z1,z259,z2,z5,z6]),(0,[z1,z2,z4,z5,z1416,z6])],[(0,[z105,z1,z2,z4,z5,z6]),(0,[z0,z1,z100,z2,z4,z5]),(0,[z1,z7,z2,z4,z957,z6]),(0,[z117,z7,z224,z140,z4,z6]),(0,[z1,z2,z4,z5,z6,z1417]),(0,[z1,z1418,z2,z4,z5,z6]),(0,[z196,z16,z7,z2,z6,z46])],[(0,[z0,z1,z2,z5,z403,z6]),(0,[z28,z2,z31,z97,z5,z6]),(0,[z105,z124,z1,z2,z4,z6]),(0,[z1,z2,z31,z4,z1140,z6]),(0,[z1,z400,z2,z4,z5,z6]),(0,[z1,z7,z2,z32,z5,z574])],[(0,[z49,z257,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z218]),(0,[z1,z7,z4,z5,z716,z6]),(0,[z1,z7,z1419,z2,z4,z5])],[(0,[z18,z1,z1122,z4,z5,z6]),(0,[z1,z7,z786,z2,z5,z6]),(0,[z1,z1316,z2,z4,z5,z6]),(0,[z1,z7,z1420,z4,z5,z6]),(0,[z1,z2,z4,z5,z1421,z6]),(0,[z196,z2,z31,z4,z5,z6]),(0,[z1,z7,z2,z50,z4,z6])],[],[(0,[z1,z2,z4,z5,z180,z6]),(1,[z7,z768,z4,z5,z6]),(0,[z484,z21,z1,z7,z2,z6]),(0,[z1,z7,z2,z1422,z5,z6])],[(0,[z99,z7,z2,z4,z328,z6]),(0,[z1,z9,z2,z56,z17,z6]),(0,[z13,z1,z7,z2,z15,z5]),(0,[z1,z1423,z2,z4,z5,z6])],[(0,[z18,z1,z168,z2,z4,z5]),(0,[z1,z7,z2,z971,z4,z5])],[(0,[z13,z1,z2,z15,z5,z133])],[(0,[z1,z7,z2,z4,z1424,z6]),(0,[z1,z9,z100,z2,z4,z5])],[(0,[z602,z1,z2,z246,z5,z6]),(0,[z1425,z1,z2,z4,z5,z6]),(0,[z517,z1,z197,z4,z5,z6]),(0,[z69,z1,z7,z5,z148,z6]),(0,[z1,z2,z4,z5,z1426,z6]),(0,[z1,z2,z4,z5,z6,z1427]),(0,[z124,z49,z1,z2,z4,z6]),(0,[z79,z124,z1,z31,z4,z6]),(0,[z1153,z2,z31,z4,z5,z6]),(0,[z1,z7,z2,z4,z973,z6])],[(0,[z166,z18,z1,z2,z4,z6]),(1,[z1,z7,z4,z5,z1102])],[(0,[z105,z1,z437,z4,z5,z6]),(0,[z1,z7,z474,z2,z224,z4]),(0,[z1,z7,z2,z80,z5,z260])],[(0,[z1,z7,z2,z32,z5,z72])]],
   [[(0,[z132,z191,z2,z4,z5,z6]),(0,[z298,z1,z2,z4,z179,z6]),(0,[z1,z2,z4,z1428,z5,z6]),(0,[z1,z7,z2,z1429,z5,z6]),(0,[z1,z2,z211,z63,z4,z5]),(0,[z1,z7,z2,z1430,z5,z6]),(0,[z1,z2,z4,z5,z6,z1431]),(0,[z1,z177,z878,z4,z5,z6])],[(0,[z252,z18,z2,z4,z5,z6]),(0,[z1432,z1,z7,z4,z5,z6]),(0,[z1,z7,z2,z5,z6,z983]),(0,[z1,z7,z23,z652,z5,z6]),(0,[z106,z1,z7,z2,z211,z5])],[(0,[z49,z2,z140,z4,z5,z6]),(0,[z7,z4,z5,z178,z6,z36])],[(0,[z1,z10,z877,z4,z5,z6]),(0,[z1,z7,z1433,z4,z5,z6]),(0,[z1,z1434,z2,z4,z5,z6]),(0,[z252,z2,z4,z5,z347,z6])],[(0,[z0,z1,z2,z1435,z5,z6]),(0,[z0,z1,z2,z4,z5,z1386]),(0,[z106,z1,z168,z2,z4,z5]),(0,[z1,z142,z2,z5,z12,z6]),(1,[z113,z1,z2,z32,z5])],[(0,[z79,z642,z1,z7,z4,z6]),(0,[z49,z23,z2,z4,z5,z6]),(0,[z13,z1,z7,z2,z55,z5])],[(0,[z1,z7,z1436,z4,z5,z6]),(0,[z1,z425,z2,z224,z4,z6]),(0,[z49,z155,z2,z4,z5,z6]),(0,[z1,z51,z187,z2,z4,z6]),(0,[z1,z1437,z2,z4,z5,z6])],[(0,[z1,z7,z2,z4,z1438,z6]),(0,[z1,z1439,z2,z4,z5,z6]),(0,[z49,z2,z4,z97,z5,z6]),(0,[z1,z877,z31,z4,z5,z6]),(0,[z1,z1320,z2,z31,z4,z5])],[(0,[z1,z7,z2,z4,z1440,z6]),(0,[z1,z2,z31,z219,z5,z6]),(0,[z885,z7,z2,z4,z5,z6])],[(0,[z18,z1,z639,z4,z5,z6]),(0,[z44,z49,z2,z4,z5,z6]),(0,[z1,z2,z31,z4,z5,z1261]),(0,[z1,z7,z2,z4,z5,z1441]),(0,[z1,z7,z561,z4,z5,z190]),(0,[z1,z7,z2,z56,z17,z6])],[(0,[z18,z2,z4,z5,z6,z261]),(0,[z1,z1220,z4,z5,z102,z6]),(0,[z106,z1,z7,z2,z5,z260]),(0,[z1,z1442,z2,z4,z5,z6])],[(0,[z18,z1,z2,z224,z4,z6]),(0,[z69,z18,z1,z4,z5,z6]),(0,[z0,z1,z4,z5,z178,z6]),(0,[z7,z2,z4,z5,z89,z794]),(0,[z1,z7,z29,z725,z5,z6]),(0,[z1,z7,z2,z6,z866,z46]),(0,[z1,z1443,z2,z4,z5,z6])],[(0,[z305,z18,z2,z4,z5,z6]),(0,[z99,z2,z4,z5,z180,z87]),(0,[z1,z7,z100,z2,z4,z5])],[(0,[z0,z1,z2,z4,z5,z436]),(0,[z1,z1444,z2,z4,z5,z6]),(0,[z327,z1,z7,z2,z84,z5]),(0,[z49,z144,z2,z4,z5,z6]),(0,[z1,z168,z312,z2,z4,z5])],[(0,[z1,z2,z4,z1445,z5,z6]),(0,[z1,z1268,z229,z4,z5,z6]),(0,[z1,z1446,z2,z4,z5,z6]),(0,[z1,z7,z2,z17,z6,z866])],[(0,[z0,z92,z191,z4,z5,z6]),(0,[z215,z191,z2,z4,z5,z6]),(0,[z484,z1,z9,z2,z4,z6]),(0,[z79,z1,z276,z31,z5,z6]),(0,[z49,z2,z4,z64,z5,z6]),(0,[z7,z2,z4,z5,z6,z1447]),(0,[z1,z143,z2,z55,z5,z6]),(0,[z1,z2,z1448,z4,z5,z6])]],
   [[(0,[z18,z1,z229,z4,z5,z6]),(0,[z1,z2,z4,z1449,z5,z6])],[(0,[z49,z9,z31,z4,z5,z6])],[(0,[z1,z2,z1450,z4,z5,z6]),(0,[z1,z7,z14,z527,z4,z5]),(0,[z49,z2,z27,z4,z5,z6]),(0,[z79,z1,z187,z4,z149,z6]),(0,[z1,z326,z1221,z4,z5,z6])],[(0,[z18,z1,z2,z219,z5,z6]),(0,[z1,z7,z2,z898,z5,z6])],[(0,[z374,z1,z2,z4,z5,z320]),(0,[z117,z166,z1,z7,z4,z6]),(0,[z1,z7,z20,z2,z224,z6]),(0,[z327,z7,z2,z81,z5,z6]),(0,[z1,z2,z877,z4,z5,z6]),(0,[z1,z1451,z2,z4,z5,z6]),(0,[z1,z2,z31,z4,z1277,z6]),(0,[z1,z9,z4,z5,z178,z6])],[(1,[z1,z2,z4,z5,z813]),(0,[z1,z41,z2,z4,z5,z260]),(0,[z1,z7,z2,z56,z6,z866]),(0,[z1,z7,z4,z5,z1452,z6])],[(0,[z484,z1,z2,z31,z4,z6]),(0,[z7,z2,z173,z5,z6,z529]),(0,[z2,z4,z5,z6,z36,z1284]),(0,[z1,z7,z2,z4,z134,z349])],[(0,[z408,z1,z31,z4,z5,z6]),(0,[z1,z2,z63,z5,z6,z629]),(0,[z1,z400,z2,z4,z5,z480])],[(0,[z1,z7,z2,z4,z5,z1453]),(0,[z1,z1454,z2,z4,z5,z6]),(0,[z1,z276,z2,z31,z5,z6])],[(0,[z1,z7,z239,z5,z102,z6]),(0,[z1,z2,z31,z1186,z4,z5]),(0,[z1455,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z436,z217])],[(0,[z0,z26,z1,z2,z27,z4]),(0,[z1,z7,z142,z2,z50,z6]),(0,[z1,z1456,z2,z4,z5,z6]),(0,[z1,z7,z2,z134,z424,z189])],[(0,[z0,z1,z2,z4,z957,z6]),(0,[z166,z1,z9,z2,z4,z6]),(0,[z1,z9,z123,z4,z5,z6]),(0,[z49,z31,z4,z74,z5,z6]),(0,[z1,z7,z4,z134,z395,z189])],[(0,[z132,z1,z2,z4,z5,z6]),(0,[z1,z7,z1457,z2,z4,z5]),(0,[z1,z7,z1458,z4,z5,z6]),(0,[z1,z9,z94,z31,z4,z5]),(0,[z1,z2,z1459,z4,z5,z6])],[(0,[z132,z1,z146,z4,z5,z6]),(0,[z1,z123,z31,z4,z5,z6]),(0,[z1,z1460,z2,z4,z5,z6]),(0,[z1,z9,z667,z4,z5,z6]),(0,[z1,z7,z1461,z4,z5,z6]),(0,[z196,z16,z7,z2,z4,z6]),(0,[z1,z2,z5,z424,z347,z6])],[(0,[z1,z7,z2,z1435,z5,z6]),(0,[z124,z1,z142,z2,z31,z6]),(0,[z252,z2,z31,z4,z5,z6]),(0,[z79,z1,z51,z31,z4,z6]),(0,[z1,z7,z2,z4,z5,z1462]),(0,[z1,z7,z2,z5,z1463,z6])],[(0,[z1,z2,z4,z5,z6,z1464]),(0,[z1,z7,z4,z5,z192,z238]),(0,[z49,z2,z4,z68,z5,z6]),(0,[z1,z7,z2,z1465,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 480) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 480).take 489) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 969).take 486) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1455).take 24) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1479)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [480, 489, 486, 24] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_nil pbend))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 81).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 81).take 80).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 161).take 82).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 243).take 89).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 332).take 83).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc5 : chunkOK 5 ((bkB.flatten.drop 415).take 85).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc6 : chunkOK 5 ((bkB.flatten.drop 500).take 12).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [81, 80, 82, 89, 83, 85, 12] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_cons pc5 (windowsF_cons pc6 (windowsF_nil pcend)))))))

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

end PEqualNP.Outside.L_meta_82277

theorem PEqualNP.Outside.L_meta_82277 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3901270144 * 2 ^ 32 + 3901227008) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3901270144 * 2 ^ 32 + 3901227008) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_82277.solve