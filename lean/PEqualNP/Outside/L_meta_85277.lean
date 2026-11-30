import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_85277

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
  Nat.testBit (3941264064 * 2 ^ 32 + 3941132288) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x080158af8070dc36#64 ++ 0x0400ac57c0386e1b#64 ++ 0xee73f9ff83f1fc7f#64 ++ 0x7739fcffc1f8fe3f#64 : BitVec 256),
   (0x10a4c261b5162d8a#64 ++ 0x08526130da8b16c5#64 ++ 0x7facc663fd1e3f8f#64 ++ 0xbfd66331fe8f1fc7#64 : BitVec 256),
   (0x214b0582da1b46d0#64 ++ 0x10a582c16d0da368#64 ++ 0xbfcf0783fe1fc7f1#64 ++ 0xdfe783c1ff0fe3f8#64 : BitVec 256),
   (0x03f007540fa0036c#64 ++ 0x81f803aa07d001b6#64 ++ 0xfbf007fc0fe007ff#64 ++ 0xfdf803fe07f003ff#64 : BitVec 256),
   (0x85fea8000fcdb000#64 ++ 0x42ff540007e6d800#64 ++ 0x3dfff8000ffff800#64 ++ 0x1efffc0007fffc00#64 : BitVec 256),
   (0x47fff7fb60000000#64 ++ 0x23fffbfdb0000000#64 ++ 0x37fffffff0000000#64 ++ 0x1bfffffff8000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [11, 6]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [12, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x03f0075000000000 0x01f803a800000000 0x33f007fc00000000 0x19f803fe00000000

def z1 : W := mkw 0x03f007540fa0036c 0x81f803aa07d001b6 0xfbf007fc0fe007ff 0xfdf803fe07f003ff

def z2 : W := mkw 0x080158af8070dc36 0x0400ac57c0386e1b 0xee73f9ff83f1fc7f 0x7739fcffc1f8fe3f

def z3 : W := mkw 0x10a4c261b5162d8a 0x08526130da8b16c5 0x7facc663fd1e3f8f 0xbfd66331fe8f1fc7

def z4 : W := mkw 0x214b0582da1b46d0 0x10a582c16d0da368 0xbfcf0783fe1fc7f1 0xdfe783c1ff0fe3f8

def z5 : W := mkw 0x440ff0ab60000000 0x2207f855b0000000 0x040ff803f0000000 0x0207fc01f8000000

def z6 : W := mkw 0x85fea8000fcdb000 0x42ff540007e6d800 0x3dfff8000ffff800 0x1efffc0007fffc00

def z7 : W := mkw 0x47fff7fb60000000 0x23fffbfdb0000000 0x37fffffff0000000 0x1bfffffff8000000

def z8 : W := mkw 0x94aeea61b55fbd8a 0x4a577530daafdec5 0x7faffe63fd1fff8f 0xbfd7ff31fe8fffc7

def z9 : W := mkw 0x214a05005a0b02c0 0x10a502802d058160 0x3dcf06007e1fc380 0x9ee783003f0fe1c0

def z10 : W := mkw 0x23f007549fbb47fc 0x91f803aa4fdda3fe 0xfbf007fc0fffc7ff 0xfdf803fe07ffe3ff

def z11 : W := mkw 0x4a015fffe070dc36 0x2500affff0386e1b 0xee73fffff3f1fc7f 0x7739fffff9f8fe3f

def z12 : W := mkw 0x0000080000409000 0x0000040000204800 0x0403f8000011f800 0x0201fc000008fc00

def z13 : W := mkw 0x1004c02120042802 0x0802601090021401 0x0000c00000003800 0x0000600000001c00

def z14 : W := mkw 0xa5ffa882dfdff490 0x52ffd4416feffa48 0x3dfff803fffff800 0x1efffc01fffffc00

def z15 : W := mkw 0x87feaf540fedb36c 0xc3ff57aa07f6d9b6 0xfffffffc0fffffff 0xfffffffe07ffffff

def z16 : W := mkw 0xc7fffffb6fcdb000 0x63fffffdb7e6d800 0x3ffffffffffff800 0x1ffffffffffffc00

def z17 : W := mkw 0x47fff7ff60200024 0x23fffbffb0100012 0xfffffffff3e0047f 0x7ffffffff9f0023f

def z18 : W := mkw 0x11e4c761bf162fca 0x08f263b0df8b17e5 0xffecc7e3ff1e3fff 0xfff663f1ff8f1fff

def z19 : W := mkw 0x47fea75060000000 0x23ff53a830000000 0x118c060070000000 0x08c6030038000000

def z20 : W := mkw 0x47fea7546fa0036c 0xa3ff53aa37d001b6 0xfbfc07fc7fe007ff 0xfdfe03fe3ff003ff

def z21 : W := mkw 0x440ff0ab60000000 0x2207f855b0000000 0x267ff9fff0000000 0x133ffcfff8000000

def z22 : W := mkw 0x03f007500f800348 0x81f803a807c001a4 0x118006000c000380 0x88c00300060001c0

def z23 : W := mkw 0x85fea0000f8d2000 0x42ff500007c69000 0x118c00000c0e0000 0x08c6000006070000

def z24 : W := mkw 0x280008049a7bdef6 0x140004024d3def7b 0xc80000000fffffff 0xe400000007ffffff

def z25 : W := mkw 0x280155afd0324ef6 0x1400aad7e819277b 0xc20007fff00007ff 0xe10003fff80003ff

def z26 : W := mkw 0x200000009a1b46d0 0x100000004d0da368 0xbf8c0603fe1fc7f1 0xdfc60301ff0fe3f8

def z27 : W := mkw 0x475b359a40000000 0x23ad9acd20000000 0x0053399c00000000 0x00299cce00000000

def z28 : W := mkw 0x0800582900409802 0x04002c1480204c01 0x0000f80000003800 0x00007c0000001c00

def z29 : W := mkw 0x12b4c27525a4292e 0x895a613a92d21497 0x4030c07c01e0380e 0x2018603e00f01c07

def z30 : W := mkw 0x080158af8070dc36 0x0400ac57c0386e1b 0x4433f87f81f1f80e 0x2219fc3fc0f8fc07

def z31 : W := mkw 0x00a5d2eb20000000 0x0052e97590000000 0x37fffffff0000000 0x1bfffffff8000000

def z32 : W := mkw 0x10004261b0120d8a 0x08002130d80906c5 0x6e20c663f1103f8f 0xb7106331f8881fc7

def z33 : W := mkw 0x00a4800005042000 0x0052400002821000 0x3dacc0000d1e3800 0x1ed66000068f1c00

def z34 : W := mkw 0x035007540aa0036c 0x81a803aa055001b6 0xc25007fc02e007ff 0xe12803fe017003ff

def z35 : W := mkw 0x840ea800004db000 0x420754000026d800 0x040ff800001ff800 0x0207fc00000ffc00

def z36 : W := mkw 0x0001008280104410 0x0000804140082208 0xae4301838211c471 0x572180c1c108e238

def z37 : W := mkw 0x10a4c2612504290a 0x0852613092821485 0x4020c0600100380e 0x2010603000801c07

def z38 : W := mkw 0x47fea75060000000 0x23ff53a830000000 0x35fffe0070000000 0x1affff0038000000

def z39 : W := mkw 0x0000000000000000 0x0000000000000000 0x378c0603f0000000 0x1bc60301f8000000

def z40 : W := mkw 0x094b58af8a79dc36 0x04a5ac57c53cee1b 0xfffff9ff8ffffc7f 0x7ffffcffc7fffe3f

def z41 : W := mkw 0x035005140aa00264 0x81a8028a05500132 0x8050019c02e00070 0x402800ce01700038

def z42 : W := mkw 0x000150ab00000000 0x0000a85580000000 0x2673f9ff80000000 0x1339fcffc0000000

def z43 : W := mkw 0x420157fb60000000 0x2100abfdb0000000 0x020007fff0000000 0x010003fff8000000

def z44 : W := mkw 0x87fea7540fad236c 0xc3ff53aa07d691b6 0xfbfc07fc0fee07ff 0xfdfe03fe07f703ff

def z45 : W := mkw 0x800008000fcdb000 0x4000040007e6d800 0x080000000ffff800 0x0400000007fffc00

def z46 : W := mkw 0x46bff2fb60000000 0x235ff97db0000000 0x043ff87ff0000000 0x021ffc3ff8000000

def z47 : W := mkw 0x01fa00000f890000 0x00fd000007c48000 0x3dff00000fffc000 0x1eff800007ffe000

def z48 : W := mkw 0x475a251040000000 0x23ad128820000000 0x0000000000000000 0x0000000000000000

def z49 : W := mkw 0x0001008200000000 0x0000804100000000 0x2643018380000000 0x132180c1c0000000

def z50 : W := mkw 0x0000000000000000 0x0000000000000000 0x3d8c00000c1e0000 0x1ec60000060f0000

def z51 : W := mkw 0x100042612000090a 0x0800213090000485 0x400000600000000e 0x2000003000000007

def z52 : W := mkw 0x4201159a40000000 0x21008acd20000000 0x0000019c00000000 0x000000ce00000000

def z53 : W := mkw 0x014b058240000000 0x00a582c120000000 0x37cf0783f0000000 0x1be783c1f8000000

def z54 : W := mkw 0x67fff7fbfa1b46d0 0x33fffbfdfd0da368 0xbffffffffe1fc7f1 0xdfffffffff0fe3f8

def z55 : W := mkw 0x000150ab80104410 0x0000a855c0082208 0xae73f9ff8211c471 0x5739fcffc108e238

def z56 : W := mkw 0x47f4f77920000000 0x23fa7bbc90000000 0x33f0fffc00000000 0x19f87ffe00000000

def z57 : W := mkw 0x47fff7ff6fa0036c 0xa3fffbffb7d001b6 0xffffffffffe007ff 0xfffffffffff003ff

def z58 : W := mkw 0x03f007540fa0036c 0x81f803aa07d001b6 0x91d0079c0ee003f0 0xc8e803ce077001f8

def z59 : W := mkw 0x200000009a1b46d0 0x100000004d0da368 0x880000000e1fc7f1 0xc4000000070fe3f8

def z60 : W := mkw 0x47fff7fb6a000240 0x23fffbfdb5000120 0xbffffffffe0007f1 0xdfffffffff0003f8

def z61 : W := mkw 0x180008049576fdbe 0x0c0004024abb7edf 0xc80000000fffffff 0xe400000007ffffff

def z62 : W := mkw 0x00a4c26120000000 0x0052613090000000 0x37acc663f0000000 0x1bd66331f8000000

def z63 : W := mkw 0x080008048070dc36 0x0400040240386e1b 0xc800000003f1fc7f 0x6400000001f8fe3f

def z64 : W := mkw 0x0000402180100c02 0x00002010c0080601 0x6e20c06381103c0f 0x37106031c0881e07

def z65 : W := mkw 0x0801188e0060d034 0x04008c470030681a 0x8053399c02e1c070 0x40299cce0170e038

def z66 : W := mkw 0x84b4a80005c4b000 0x425a540002e25800 0x3dbcf8000dfe3800 0x1ede7c0006ff1c00

def z67 : W := mkw 0x8000080005c4b000 0x4000040002e25800 0x0000000001e03800 0x0000000000f01c00

def z68 : W := mkw 0x014a00000a090000 0x00a5000005048000 0x3dcf00000e1fc000 0x1ee78000070fe000

def z69 : W := mkw 0xa5ffad82dfdff6d0 0x52ffd6c16feffb68 0xbfffff83fffffff1 0xdfffffc1fffffff8

def z70 : W := mkw 0xc7fffffb604db000 0x63fffffdb026d800 0x37fffffff01ff800 0x1bfffffff80ffc00

def z71 : W := mkw 0x475b77fb60000000 0x23adbbfdb0000000 0x02533ffff0000000 0x01299ffff8000000

def z72 : W := mkw 0x10a4c2612504290a 0x0852613092821485 0x77acc663f100380e 0x3bd66331f8801c07

def z73 : W := mkw 0x03fa07540fa9036c 0x81fd03aa07d481b6 0xffff07fc0fffc7ff 0xffff83fe07ffe3ff

def z74 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z75 : W := mkw 0x0000080000409000 0x0000040000204800 0x2c73f80003f1f800 0x1639fc0001f8fc00

def z76 : W := mkw 0xc7feaf506fcdb000 0x63ff57a837e6d800 0x3dfffe007ffff800 0x1effff003ffffc00

def z77 : W := mkw 0x314b0582df1f6fda 0x18a582c16f8fb7ed 0xffcf0783ff1fffff 0xffe783c1ff8fffff

def z78 : W := mkw 0xc6b4fa7925c4b000 0x635a7d3c92e25800 0x0030f87c01e03800 0x00187c3e00f01c00

def z79 : W := mkw 0x00a0024005000108 0x0050012002800084 0x118006000c000380 0x88c00300060001c0

def z80 : W := mkw 0x00a0024005000108 0x0050012002800084 0x7ba006600d00078f 0xbdd00330068003c7

def z81 : W := mkw 0x85feaa400fcdb108 0x42ff552007e6d884 0x7ffffe600fffff8f 0xbfffff3007ffffc7

def z82 : W := mkw 0x10a4824035062188 0x085241201a8310c4 0x3dacc6007d1e3b80 0x9ed663003e8f1dc0

def z83 : W := mkw 0x10004261b0120d8a 0x08002130d80906c5 0x7f8c0663fc1e078f 0xbfc60331fe0f03c7

def z84 : W := mkw 0x13f4c775bfb62fee 0x89fa63badfdb17f7 0xfffcc7fffffe3fff 0xfffe63ffffff1fff

def z85 : W := mkw 0x214b0582da1b46d0 0x10a582c16d0da368 0x938c0783fc0e07f1 0xc9c603c1fe0703f8

def z86 : W := mkw 0x47fff7fb65042000 0x23fffbfdb2821000 0x3ffffffffd1e3800 0x1ffffffffe8f1c00

def z87 : W := mkw 0x000150ab00000000 0x0000a85580000000 0x020001ff80000000 0x010000ffc0000000

def z88 : W := mkw 0x4fffffffe070dc36 0x27fffffff0386e1b 0xfffffffff3f1fc7f 0x7ffffffff9f8fe3f

def z89 : W := mkw 0x20010582d01246d0 0x100082c168092368 0x82000783f00007f1 0xc10003c1f80003f8

def z90 : W := mkw 0x475b359a40000000 0x23ad9acd20000000 0x37df3f9ff0000000 0x1bef9fcff8000000

def z91 : W := mkw 0x200000000a094250 0x100000000504a128 0x800000000201c070 0x400000000100e038

def z92 : W := mkw 0x80a488000fcdb000 0x4052440007e6d800 0x3dacc0000ffff800 0x1ed6600007fffc00

def z93 : W := mkw 0x0000482180509c02 0x00002410c0284e01 0x6e73f86383f1fc0f 0x3739fc31c1f8fe07

def z94 : W := mkw 0x01f000000f800000 0x00f8000007c00000 0x39f000000fe00000 0x1cf8000007f00000

def z95 : W := mkw 0x47fff7fb6f800000 0x23fffbfdb7c00000 0x3fffffffffe00000 0x1ffffffffff00000

def z96 : W := mkw 0x014b0582d0120480 0x00a582c168090240 0x3fcf0783fc1e0781 0x9fe783c1fe0f03c0

def z97 : W := mkw 0x95feea61bfdfbd8a 0x4aff7530dfefdec5 0x7ffffe63ffffff8f 0xbfffff31ffffffc7

def z98 : W := mkw 0x85ffad824fcdb000 0x42ffd6c127e6d800 0x3fffff83fffff800 0x1fffffc1fffffc00

def z99 : W := mkw 0x03f0075405a0012c 0x81f803aa02d00096 0x73f007fc01e0000e 0x39f803fe00f00007

def z100 : W := mkw 0x47fff7fb6a090000 0x23fffbfdb5048000 0x3ffffffffe1fc000 0x1fffffffff0fe000

def z101 : W := mkw 0x10004261b5162d8a 0x08002130da8b16c5 0x4a000663fd1e3f8f 0xa5000331fe8f1fc7

def z102 : W := mkw 0x014005000a000240 0x00a0028005000120 0x118006000c000380 0x88c00300060001c0

def z103 : W := mkw 0x0000050000000240 0x0000028000000120 0x82000780000007f1 0xc10003c0000003f8

def z104 : W := mkw 0x10a4c2612504290a 0x0852613092821485 0x7ba0c6600d003f8f 0xbdd0633006801fc7

def z105 : W := mkw 0x57fff7fb75062188 0x2bfffbfdba8310c4 0x37fffffffc0e0380 0x9bfffffffe0701c0

def z106 : W := mkw 0x18a4ca65b576fdbe 0x0c526532dabb7edf 0xffacc663ffffffff 0xffd66331ffffffff

def z107 : W := mkw 0x4f5b7dbfc070dc36 0x27adbedfe0386e1b 0xee73f9ff83f1fc7f 0x7739fcffc1f8fe3f

def z108 : W := mkw 0x05fee26120000000 0x02ff713090000000 0x37fffe63f0000000 0x1bffff31f8000000

def z109 : W := mkw 0x200a0000500b0080 0x1005000028058040 0x000c0000700e0000 0x0006000038070000

def z110 : W := mkw 0x03f157fb00000000 0x01f8abfd80000000 0x37f3ffff80000000 0x1bf9ffffc0000000

def z111 : W := mkw 0x0200075000000348 0x810003a8000001a4 0x0000060000000380 0x80000300000001c0

def z112 : W := mkw 0x0001058240000000 0x000082c120000000 0x02000783f0000000 0x010003c1f8000000

def z113 : W := mkw 0xadfffdafdffffef6 0x56fffed7efffff7b 0xffffffffffffffff 0xffffffffffffffff

def z114 : W := mkw 0x000000040fa0036c 0x8000000207d001b6 0xc80000000fe007ff 0xe400000007f003ff

def z115 : W := mkw 0x080158ab8050dc12 0x0400ac55c0286e09 0x0403f8038011f800 0x0201fc01c008fc00

def z116 : W := mkw 0x02b0025000000000 0x0158012800000000 0x0030007c00000000 0x0018003e00000000

def z117 : W := mkw 0x20000000901b4490 0x10000000480da248 0x00000000001fc000 0x00000000000fe000

def z118 : W := mkw 0x57fff7fbf5162d8a 0x2bfffbfdfa8b16c5 0x7ffffffffd1e3f8f 0xbffffffffe8f1fc7

def z119 : W := mkw 0x1000000095162d8a 0x080000004a8b16c5 0x480000000d1e3f8f 0xa4000000068f1fc7

def z120 : W := mkw 0x0801188e8070d434 0x04008c4740386a1a 0xae53399f82f1c471 0x57299ccfc178e238

def z121 : W := mkw 0x0000000000000000 0x0000000000000000 0xaa40018002000471 0x552000c001000238

def z122 : W := mkw 0x0000000000000000 0x0000000000000000 0x2870000003e00000 0x1438000001f00000

def z123 : W := mkw 0x014000000a000000 0x00a0000005000000 0x39c000000e000000 0x1ce0000007000000

def z124 : W := mkw 0x200b0082da1b46d0 0x100580416d0da368 0x8c0f0003fe1fc7f1 0xc6078001ff0fe3f8

def z125 : W := mkw 0x00a488000544b000 0x0052440002a25800 0x3dfff8000ffff800 0x1efffc0007fffc00

def z126 : W := mkw 0x080158af9072dcb6 0x0400ac57c8396e5b 0xffffffffffffffff 0xffffffffffffffff

def z127 : W := mkw 0x214b0586da3b46f4 0x10a582c36d1da37a 0xffff07ffffffc7ff 0xffff83ffffffe3ff

def z128 : W := mkw 0x4fffffff60609826 0x27ffffffb0304c13 0x77fffffff1e0380e 0x3bfffffff8f01c07

def z129 : W := mkw 0x000140a380104c12 0x0000a051c0082609 0xee63c1e38311fc7f 0x7731e0f1c188fe3f

def z130 : W := mkw 0x10a4c261b5162d8a 0x08526130da8b16c5 0x4220c663f1003f8f 0xa1106331f8801fc7

def z131 : W := mkw 0x020007540020036c 0x810003aa001001b6 0xc20007fc000007ff 0xe10003fe000003ff

def z132 : W := mkw 0x0000000010020080 0x0000000008010040 0x118c06007c0e0380 0x88c603003e0701c0

def z133 : W := mkw 0x05fea80000409000 0x02ff540000204800 0x3dfff80003f1f800 0x1efffc0001f8fc00

def z134 : W := mkw 0xc7fff7fb6f8d2000 0x63fffbfdb7c69000 0x37fffffffc0e0000 0x1bfffffffe070000

def z135 : W := mkw 0xa5fea5005f8f22c0 0x52ff52802fc79160 0x118c06007c0e0380 0x88c603003e0701c0

def z136 : W := mkw 0x440ea00060000000 0x2207500030000000 0x000c000070000000 0x0006000038000000

def z137 : W := mkw 0x03f007549fb207ec 0x81f803aa4fd903f6 0xfffc07fffffe07ff 0xfffe03ffffff03ff

def z138 : W := mkw 0x46b4f27920000000 0x235a793c90000000 0x37bcfe7ff0000000 0x1bde7f3ff8000000

def z139 : W := mkw 0x475ff5bb60000000 0x23affaddb0000000 0x045ff99ff0000000 0x022ffccff8000000

def z140 : W := mkw 0x12b4c275b5b62dae 0x895a613adadb16d7 0x7fbcc67ffdfe3f8f 0xbfde633ffeff1fc7

def z141 : W := mkw 0x85fea8040fedb36c 0xc2ff540207f6d9b6 0xfdfff8000fffffff 0xfefffc0007ffffff

def z142 : W := mkw 0x18a5daefb576fdbe 0x0c52ed77dabb7edf 0xffffffffffffffff 0xffffffffffffffff

def z143 : W := mkw 0x8dffb88e0fedf034 0x46ffdc4707f6f81a 0xbdfff99c0ffff870 0x5efffcce07fffc38

def z144 : W := mkw 0x1000000015062188 0x080000000a8310c4 0x000000000c0e0380 0x80000000060701c0

def z145 : W := mkw 0x080150af80304c36 0x0400a857c018261b 0xe673f9ff8000047f 0x7339fcffc000023f

def z146 : W := mkw 0x8d5b78af8af9dc36 0x46adbc57c57cee1b 0xee73f9ff83f1fc7f 0x7739fcffc1f8fe3f

def z147 : W := mkw 0x014005000a000240 0x00a0028005000120 0xbbc007800e0007f1 0xdde003c0070003f8

def z148 : W := mkw 0x0000080000409000 0x0000040000204800 0x0800000003f1f800 0x0400000001f8fc00

def z149 : W := mkw 0x03f007540fa0036c 0x81f803aa07d001b6 0xc07001fc03e0007e 0x603800fe01f0003f

def z150 : W := mkw 0x420157fb60000000 0x2100abfdb0000000 0x2673fffff0000000 0x1339fffff8000000

def z151 : W := mkw 0x03f007540fa0036c 0x81f803aa07d001b6 0xd98006000fe007ff 0xecc0030007f003ff

def z152 : W := mkw 0x95fee261bf9f2d8a 0x4aff7130dfcf96c5 0x7facc663fd1e3f8f 0xbfd66331fe8f1fc7

def z153 : W := mkw 0x2001058240004250 0x100082c120002128 0x8000018000000070 0x400000c000000038

def z154 : W := mkw 0x02b0075405a0036c 0x815803aa02d001b6 0xc23007fc01e007ff 0xe11803fe00f003ff

def z155 : W := mkw 0x18a4da6d2564b92e 0x0c526d3692b25c97 0x4030f87c01e0380e 0x20187c3e00f01c07

def z156 : W := mkw 0x67fff7fb7a0b02c0 0x33fffbfdbd058160 0x37fffffffc0e0380 0x9bfffffffe0701c0

def z157 : W := mkw 0x0000000090120480 0x0000000048090240 0x3f8c0603fc1e0781 0x9fc60301fe0f03c0

def z158 : W := mkw 0x46b4f27920000000 0x235a793c90000000 0x0030f87c00000000 0x00187c3e00000000

def z159 : W := mkw 0x0800582d00609826 0x04002c1680304c13 0x4030f87c01e0380e 0x20187c3e00f01c07

def z160 : W := mkw 0x294b5dafda7bdef6 0x14a5aed7ed3def7b 0xffffffffffffffff 0xffffffffffffffff

def z161 : W := mkw 0x10a4c261b5162d8a 0x08526130da8b16c5 0x538c0663fc0e078f 0xa9c60331fe0703c7

def z162 : W := mkw 0x294b55afda3b4ef6 0x14a5aad7ed1da77b 0xffcf07fffe1fc7ff 0xffe783ffff0fe3ff

def z163 : W := mkw 0x10004261b0120d8a 0x08002130d80906c5 0x42000663f000078f 0xa1000331f80003c7

def z164 : W := mkw 0x855a28000ac99000 0x42ad14000564c800 0x0053380002e1c000 0x00299c000170e000

def z165 : W := mkw 0x87fa2f540fe9936c 0xc3fd17aa07f4c9b6 0xfbf33ffc0fe1c7ff 0xfdf99ffe07f0e3ff

def z166 : W := mkw 0x0001008680304434 0x000080434018221a 0xee7301ff83f1c47f 0x773980ffc1f8e23f

def z167 : W := mkw 0x080158ab8050dc12 0x0400ac55c0286e09 0xae43f9838211fc71 0x5721fcc1c108fe38

def z168 : W := mkw 0x00a0024005000108 0x0050012002800084 0x402000600100000e 0x2010003000800007

def z169 : W := mkw 0x200b0082d01b4490 0x10058041680da248 0x3f8f0603fc1fc781 0x9fc78301fe0fe3c0

def z170 : W := mkw 0x5ffffffff576fdbe 0x2ffffffffabb7edf 0xffffffffffffffff 0xffffffffffffffff

def z171 : W := mkw 0x214b55abda1b46d0 0x10a5aad5ed0da368 0xbffffffffe1fc7f1 0xdfffffffff0fe3f8

def z172 : W := mkw 0x13f4c7752fa42b6e 0x89fa63ba97d215b7 0xfbf0c7fc0fe03fff 0xfdf863fe07f01fff

def z173 : W := mkw 0xa14b0d82dfdff6d0 0x50a586c16feffb68 0xbfcf0783fffffff1 0xdfe783c1fffffff8

def z174 : W := mkw 0x014b55ab40000000 0x00a5aad5a0000000 0x37fffffff0000000 0x1bfffffff8000000

def z175 : W := mkw 0xa5ffa582df9f66d0 0x52ffd2c16fcfb368 0xbfcf0783fe1fc7f1 0xdfe783c1ff0fe3f8

def z176 : W := mkw 0x03f007500a000240 0x01f803a805000120 0xbbf007fc0e0007f1 0xddf803fe070003f8

def z177 : W := mkw 0x57fff7ffffb62fee 0xabfffbffffdb17f7 0xfffffffffffe3fff 0xffffffffffff1fff

def z178 : W := mkw 0x23fa07505f8b03c8 0x91fd03a82fc581e4 0x118c06007c0e0380 0x88c603003e0701c0

def z179 : W := mkw 0x235b05964aa94274 0x91ad82cb2554a13a 0x8053019c02e1c070 0x402980ce0170e038

def z180 : W := mkw 0x9dfffaefbffffdbe 0x4efffd77dffffedf 0xffffffffffffffff 0xffffffffffffffff

def z181 : W := mkw 0x0bf11fde0fe0d37c 0x85f88fef07f069be 0xfbf33ffc0fe1c7ff 0xfdf99ffe07f0e3ff

def z182 : W := mkw 0x0000080000409000 0x0000040000204800 0x0030f80001e03800 0x00187c0000f01c00

def z183 : W := mkw 0x03f0075400200024 0x01f803aa00100012 0xfbf007fc03e0047f 0x7df803fe01f0023f

def z184 : W := mkw 0x46b5f7fb60000000 0x235afbfdb0000000 0x0230fffff0000000 0x01187ffff8000000

def z185 : W := mkw 0x1004c021b0162c82 0x08026010d80b1641 0x6e2cc063f11e3c0f 0x37166031f88f1e07

def z186 : W := mkw 0x87fea7500f8d2348 0xc3ff53a807c691a4 0x118c06000c0e0380 0x88c60300060701c0

def z187 : W := mkw 0x84b4a80005c4b000 0x425a540002e25800 0x0030f80001e03800 0x00187c0000f01c00

def z188 : W := mkw 0x000000000f800000 0x0000000007c00000 0x080000000fe00000 0x0400000007f00000

def z189 : W := mkw 0x200b0582d01b46d0 0x100582c1680da368 0x860f0783f01fc7f1 0xc30783c1f80fe3f8

def z190 : W := mkw 0x214a00009a1b46d0 0x10a500004d0da368 0xbdcf00000e1fc7f1 0xdee78000070fe3f8

def z191 : W := mkw 0x080158ab8050dc12 0x0400ac55c0286e09 0x2673f9ff8011f800 0x1339fcffc008fc00

def z192 : W := mkw 0x214b05824a094250 0x10a582c12504a128 0x804301800201c070 0x402180c00100e038

def z193 : W := mkw 0x294b0d86da7bdef6 0x14a586c36d3def7b 0xffcf0783ffffffff 0xffe783c1ffffffff

def z194 : W := mkw 0x85fea0000f8d2000 0x42ff500007c69000 0x39fc00000fee0000 0x1cfe000007f70000

def z195 : W := mkw 0x0000080000409000 0x0000040000204800 0x0053380002e1c000 0x00299c000170e000

def z196 : W := mkw 0x214b0d82da5bd6d0 0x10a586c16d2deb68 0xbfffff83fffffff1 0xdfffffc1fffffff8

def z197 : W := mkw 0x0a0157ff80304f7e 0x8500abffc01827bf 0xc20007ff800007ff 0xe10003ffc00003ff

def z198 : W := mkw 0x0200075000000000 0x010003a800000000 0x020007fc00000000 0x010003fe00000000

def z199 : W := mkw 0x07fea75000000000 0x03ff53a800000000 0x37fffffc00000000 0x1bfffffe00000000

def z200 : W := mkw 0x855a28000ac99000 0x42ad14000564c800 0x2c73f80003f1f800 0x1639fc0001f8fc00

def z201 : W := mkw 0x0800502d00200826 0x0400281680100413 0x4000007c0000000e 0x2000003e00000007

def z202 : W := mkw 0x4200075060000000 0x210003a830000000 0x0000060070000000 0x0000030038000000

def z203 : W := mkw 0x0000000090120480 0x0000000048090240 0x02000603f0000781 0x81000301f80003c0

def z204 : W := mkw 0x0000000400200024 0x0000000200100012 0xea7001fc03e0047f 0x753800fe01f0023f

def z205 : W := mkw 0x180152efb0324dbe 0x0c00a977d81926df 0xc20007fff00007ff 0xe10003fff80003ff

def z206 : W := mkw 0x85feea612fcdb000 0x42ff753097e6d800 0x3ffffe63fffff800 0x1fffff31fffffc00

def z207 : W := mkw 0x460ff7fb60000000 0x2307fbfdb0000000 0x060ffffff0000000 0x0307fffff8000000

def z208 : W := mkw 0x47fef77960000000 0x23ff7bbcb0000000 0x11bcfe7c70000000 0x08de7f3e38000000

def z209 : W := mkw 0x0000000090120480 0x0000000048090240 0x080000000c1e0781 0x84000000060f03c0

def z210 : W := mkw 0x31efc7e3ff1f6fda 0x18f7e3f1ff8fb7ed 0xffefc7e3ff1fffff 0xfff7e3f1ff8fffff

def z211 : W := mkw 0xe7fffffbffdff6d0 0x73fffffdffeffb68 0xbffffffffffffff1 0xdffffffffffffff8

def z212 : W := mkw 0x87feaa540fedb12c 0xc3ff552a07f6d896 0x7dfff87c0ffff80e 0x3efffc3e07fffc07

def z213 : W := mkw 0x080150af80304c36 0x0400a857c018261b 0xc20001ff8000047f 0x610000ffc000023f

def z214 : W := mkw 0x11eec261bf1f2d8a 0x08f76130df8f96c5 0x7fefc663ff1fff8f 0xbff7e331ff8fffc7

def z215 : W := mkw 0x43f157ff6fa0036c 0xa1f8abffb7d001b6 0xfbf007ffffe007ff 0xfdf803fffff003ff

def z216 : W := mkw 0x214a05005a0b02c0 0x10a502802d058160 0xbbcc07807e0e07f1 0xdde603c03f0703f8

def z217 : W := mkw 0x6ffffffffa7bdef6 0x37fffffffd3def7b 0xffffffffffffffff 0xffffffffffffffff

def z218 : W := mkw 0x8dfff8af8ffdfc36 0x46fffc57c7fefe1b 0xfffff9ff8ffffc7f 0x7ffffcffc7fffe3f

def z219 : W := mkw 0x0800582d80709c26 0x04002c16c0384e13 0x6e30f87f81f03c0f 0x37187c3fc0f81e07

def z220 : W := mkw 0x4eb5faffa070dc36 0x275afd7fd0386e1b 0xee73f9ff83f1fc7f 0x7739fcffc1f8fe3f

def z221 : W := mkw 0x1805d8abb056fc92 0x0c02ec55d82b7e49 0x040ff803f01ff800 0x0207fc01f80ffc00

def z222 : W := mkw 0x23fb07d64fa9437c 0x91fd83eb27d4a1be 0xfbf307fc0fe1c7ff 0xfdf983fe07f0e3ff

def z223 : W := mkw 0x4ffffffbe050dc12 0x27fffffdf0286e09 0x37fffffff011f800 0x1bfffffff808fc00

def z224 : W := mkw 0x8dfff8ab8fddfc12 0x46fffc55c7eefe09 0x3dfff8038ffff800 0x1efffc01c7fffc00

def z225 : W := mkw 0x214005009a1b46d0 0x10a002804d0da368 0xbbc007800e1fc7f1 0xdde003c0070fe3f8

def z226 : W := mkw 0x0800000480304c36 0x040000024018261b 0xc00000000000047f 0x600000000000023f

def z227 : W := mkw 0x01e007400f000348 0x00f003a0078001a4 0xfbe007e00f0007ff 0xfdf003f0078003ff

def z228 : W := mkw 0x02b0025405a0012c 0x8158012a02d00096 0x4030007c01e0000e 0x2018003e00f00007

def z229 : W := mkw 0x200b0082d01b4490 0x10058041680da248 0x040f0003f01fc000 0x02078001f80fe000

def z230 : W := mkw 0xc7ffffff6fedb36c 0xe3ffffffb7f6d9b6 0xffffffffffffffff 0xffffffffffffffff

def z231 : W := mkw 0x67ffa7d2fa1b46d0 0x33ffd3e97d0da368 0xbfcf0783fe1fc7f1 0xdfe783c1ff0fe3f8

def z232 : W := mkw 0x214b0582da1b46d0 0x10a582c16d0da368 0x844f0183f21fc070 0x422780c1f90fe038

def z233 : W := mkw 0x1004c021b5162d8a 0x08026010da8b16c5 0x4c0cc003fd1e3f8f 0xa6066001fe8f1fc7

def z234 : W := mkw 0x294b1d8e4a69d274 0x14a58ec72534e93a 0x8053399c02e1c070 0x40299cce0170e038

def z235 : W := mkw 0x0000024000000108 0x0000012000000084 0x420006600000078f 0xa1000330000003c7

def z236 : W := mkw 0xcfffffffeffdfc36 0x67fffffff7fefe1b 0xfffffffffffffc7f 0x7ffffffffffffe3f

def z237 : W := mkw 0x21eb07c2df1b47d8 0x10f583e16f8da3ec 0xffef07e3ff1fc7ff 0xfff783f1ff8fe3ff

def z238 : W := mkw 0x13f4c771b5162d8a 0x09fa63b8da8b16c5 0x7ffcc7fffd1e3f8f 0xbffe63fffe8f1fc7

def z239 : W := mkw 0x080008048070dc36 0x0400040240386e1b 0xea7001fc03f1fc7f 0x753800fe01f8fe3f

def z240 : W := mkw 0x45fff0ab60000000 0x22fff855b0000000 0x35fff803f0000000 0x1afffc01f8000000

def z241 : W := mkw 0x85fea0000f8d2000 0x42ff500007c69000 0x35fff8000c0e0000 0x1afffc0006070000

def z242 : W := mkw 0x0800582d8070dc36 0x04002c16c0386e1b 0xc830f87c03f1fc7f 0x64187c3e01f8fe3f

def z243 : W := mkw 0x87feaf500fcdb348 0xc3ff57a807e6d9a4 0x3dfffe000ffffb80 0x9effff0007fffdc0

def z244 : W := mkw 0x10a4c021b5162c82 0x08526010da8b1641 0x3dacc003fd1e3800 0x1ed66001fe8f1c00

def z245 : W := mkw 0x47fef27920000000 0x23ff793c90000000 0x35fff87c00000000 0x1afffc3e00000000

def z246 : W := mkw 0x0200051400200264 0x8100028a00100132 0x8000019c00000070 0x400000ce00000038

def z247 : W := mkw 0x23fb07d6dfbb47fc 0x91fd83eb6fdda3fe 0xffff07ffffffc7ff 0xffff83ffffffe3ff

def z248 : W := mkw 0x214b0582ca194650 0x10a582c1650ca328 0xae4301838211c471 0x572180c1c108e238

def z249 : W := mkw 0x840ea800004db000 0x420754000026d800 0x2c7ff80003fff800 0x163ffc0001fffc00

def z250 : W := mkw 0x03f157ff0fa0036c 0x81f8abff87d001b6 0xfff3ffff8fe007ff 0xfff9ffffc7f003ff

def z251 : W := mkw 0x0bf15fff8ff0df7e 0x85f8afffc7f86fbf 0xfff3ffff8ff1ffff 0xfff9ffffc7f8ffff

def z252 : W := mkw 0x95fee821bfdfbc82 0x4aff7410dfefde41 0x3dfff803fffff800 0x1efffc01fffffc00

def z253 : W := mkw 0x30afc2e3f51f6d9a 0x1857e171fa8fb6cd 0x7fafc663fd1fff8f 0xbfd7e331fe8fffc7

def z254 : W := mkw 0x654ff5abfa1b46d0 0x32a7fad5fd0da368 0xbfcfff83fe1fc7f1 0xdfe7ffc1ff0fe3f8

def z255 : W := mkw 0x100000000504290a 0x0800000002821485 0x400000000100380e 0x2000000000801c07

def z256 : W := mkw 0x0000426120000000 0x0000213090000000 0x02000663f0000000 0x01000331f8000000

def z257 : W := mkw 0xa00008009fdff6d0 0x500004004feffb68 0x880000000ffffff1 0xc400000007fffff8

def z258 : W := mkw 0xc7fea7506f8d2000 0x63ff53a837c69000 0x118c06007c0e0000 0x08c603003e070000

def z259 : W := mkw 0x214b05824a094250 0x10a582c12504a128 0xb7cf0783f201c070 0x5be783c1f900e038

def z260 : W := mkw 0x13f4c771bf962fca 0x89fa63b8dfcb17e5 0x7facc663fd1e3f8f 0xbfd66331fe8f1fc7

def z261 : W := mkw 0x00a4c261b0120480 0x00526130d8090240 0x3facc663fc1e0781 0x9fd66331fe0f03c0

def z262 : W := mkw 0x214b0586dfbb47fc 0x90a582c36fdda3fe 0xffcf0783ffffc7ff 0xffe783c1ffffe3ff

def z263 : W := mkw 0x03f007540aa00264 0x81f803aa05500132 0xb3f007fc02e00070 0x59f803fe01700038

def z264 : W := mkw 0x33ffc7f7ffbf6ffe 0x99ffe3fbffdfb7ff 0xffffc7ffffffffff 0xffffe3ffffffffff

def z265 : W := mkw 0x800000000f8d2000 0x4000000007c69000 0x000000000c0e0000 0x0000000006070000

def z266 : W := mkw 0x11efc7e3f5162d8a 0x08f7e3f1fa8b16c5 0x7fefc7e3fd1e3f8f 0xbff7e3f1fe8f1fc7

def z267 : W := mkw 0x475b359e4aa00264 0xa3ad9acf25500132 0x8053399c02e00070 0x40299cce01700038

def z268 : W := mkw 0x214b05824a094250 0x10a582c12504a128 0xbdcf01800e1fc070 0x5ee780c0070fe038

def z269 : W := mkw 0x214b0582d01b4490 0x10a582c1680da248 0x37cf0783f01fc000 0x1be783c1f80fe000

def z270 : W := mkw 0x95feaa403fcfb188 0x4aff55201fe7d8c4 0x3dfffe007ffffb80 0x9effff003ffffdc0

def z271 : W := mkw 0x214a05005a0b02c0 0x10a502802d058160 0x118c06007c0e0380 0x88c603003e0701c0

def z272 : W := mkw 0x0dfff8af8070dc36 0x06fffc57c0386e1b 0xfffff9ff83f1fc7f 0x7ffffcffc1f8fe3f

def z273 : W := mkw 0x840ea8000fcdb000 0x4207540007e6d800 0x0c0ff8000ffff800 0x0607fc0007fffc00

def z274 : W := mkw 0x18a5d2efb5366dbe 0x0c52e977da9b36df 0xffacc7fffd1e3fff 0xffd663fffe8f1fff

def z275 : W := mkw 0x85fea80005c4b000 0x42ff540002e25800 0x35fff80001e03800 0x1afffc0000f01c00

def z276 : W := mkw 0x1000000095162d8a 0x080000004a8b16c5 0x7f8c0603fd1e3f8f 0xbfc60301fe8f1fc7

def z277 : W := mkw 0x080008008050dc12 0x0400040040286e09 0x000000000011f800 0x000000000008fc00

def z278 : W := mkw 0x46b4f27d25a0012c 0xa35a793e92d00096 0x4030f87c01e0000e 0x20187c3e00f00007

def z279 : W := mkw 0x000000040020036c 0x80000002001001b6 0xc0000000000007ff 0xe0000000000003ff

def z280 : W := mkw 0x0000080400609024 0x0000040200304812 0xee73f9fc03f1fc7f 0x7739fcfe01f8fe3f

def z281 : W := mkw 0x0000502900000000 0x0000281480000000 0x0030f87c00000000 0x00187c3e00000000

def z282 : W := mkw 0x880008048ffdfc36 0x4400040247fefe1b 0xc80000000ffffc7f 0x6400000007fffe3f

def z283 : W := mkw 0x57fff7fb6504290a 0x2bfffbfdb2821485 0x77fffffff100380e 0x3bfffffff8801c07

def z284 : W := mkw 0xa5ffad824fcdf250 0x52ffd6c127e6f928 0xbdfff9800ffff870 0x5efffcc007fffc38

def z285 : W := mkw 0x00a0024000000000 0x0050012000000000 0x33a0066000000000 0x19d0033000000000

def z286 : W := mkw 0x18a5daebb556fd9a 0x0c52ed75daab7ecd 0x7faffe63fd1fff8f 0xbfd7ff31fe8fffc7

def z287 : W := mkw 0x10a48240b5162d8a 0x085241205a8b16c5 0x598c06007d1e3f8f 0xacc603003e8f1fc7

def z288 : W := mkw 0x1000000090120d8a 0x08000000480906c5 0x400000000000078f 0xa0000000000003c7

def z289 : W := mkw 0x454ff5ab60000000 0x22a7fad5b0000000 0x37cfff83f0000000 0x1be7ffc1f8000000

def z290 : W := mkw 0x31eec761ff1f2fca 0x18f763b0ff8f97e5 0x7facc663fd1e3f8f 0xbfd66331fe8f1fc7

def z291 : W := mkw 0x20010582d01246d0 0x100082c168092368 0xae430783f211c7f1 0xd72183c1f908e3f8

def z292 : W := mkw 0x0801188e8070dc36 0x04008c4740386e1b 0xc853399c03f1fc7f 0x64299cce01f8fe3f

def z293 : W := mkw 0x11f4c261bf962d8a 0x08fa6130dfcb16c5 0x7ffcc663fffe3f8f 0xbffe6331ffff1fc7

def z294 : W := mkw 0x0000000080100c02 0x0000000040080601 0x4800000001103c0f 0x2400000000881e07

def z295 : W := mkw 0x00a4800005042000 0x0052400002821000 0x0020c00001003800 0x0010600000801c00

def z296 : W := mkw 0x05fea00005042000 0x02ff500002821000 0x3dfff8000d1e3800 0x1efffc00068f1c00

def z297 : W := mkw 0x85fea8000fcdb000 0x42ff540007e6d800 0x158ff8000c1ff800 0x0ac7fc00060ffc00

def z298 : W := mkw 0x1004c021b0162c82 0x08026010d80b1641 0x3f8cc603fc1e3f81 0x9fc66301fe0f1fc0

def z299 : W := mkw 0x080158af8070dc36 0x0400ac57c0386e1b 0xc603f9ff8011fc7f 0x6301fcffc008fe3f

def z300 : W := mkw 0x87f4af540fe4b36c 0xc3fa57aa07f259b6 0xfbf0fffc0fe03fff 0xfdf87ffe07f01fff

def z301 : W := mkw 0x47fff7fb65000108 0x23fffbfdb2800084 0x7ffffffffd00078f 0xbffffffffe8003c7

def z302 : W := mkw 0x0000402580300c26 0x00002012c0180613 0xee70c1ff83f03c7f 0x773860ffc1f81e3f

def z303 : W := mkw 0x01f0000000000000 0x00f8000000000000 0x31f0000000000000 0x18f8000000000000

def z304 : W := mkw 0x0801108e00204034 0x040088470010201a 0x8000019c00000070 0x400000ce00000038

def z305 : W := mkw 0x08a15aef8570dd3e 0x0450ad77c2b86e9f 0xfff3ffff8ff1ffff 0xfff9ffffc7f8ffff

def z306 : W := mkw 0x014b00828a194410 0x00a58041450ca208 0xbfcf01838e1fc471 0x5fe780c1c70fe238

def z307 : W := mkw 0x03f487540fa4236c 0x81fa43aa07d211b6 0xfffcc7fc0ffe3fff 0xfffe63fe07ff1fff

def z308 : W := mkw 0xa54fad82da5ff6d0 0x52a7d6c16d2ffb68 0xbfcfff83fe1ffff1 0xdfe7ffc1ff0ffff8

def z309 : W := mkw 0x0001008290124490 0x0000804148092248 0xbfcf0783fe1fc7f1 0xdfe783c1ff0fe3f8

def z310 : W := mkw 0x13f007549fb62fee 0x89f803aa4fdb17f7 0xfbf007fc0ffe3fff 0xfdf803fe07ff1fff

def z311 : W := mkw 0x080150af80304c36 0x0400a857c018261b 0xee4301ff8211c47f 0x772180ffc108e23f

def z312 : W := mkw 0x0801188a0040d010 0x04008c4500206808 0x000338000001c000 0x00019c000000e000

def z313 : W := mkw 0x475b75bb40000000 0x23adbadda0000000 0x2673f9ff80000000 0x1339fcffc0000000

def z314 : W := mkw 0x855a28000ac99000 0x42ad14000564c800 0x3ddf38000effc000 0x1eef9c00077fe000

def z315 : W := mkw 0x200b008240094010 0x100580412004a008 0x000300000001c000 0x000180000000e000

def z316 : W := mkw 0x280b58abd05bdc92 0x1405ac55e82dee49 0x040ff803f01ff800 0x0207fc01f80ffc00

def z317 : W := mkw 0x000000040fa0036c 0x8000000207d001b6 0xea7001fc0fe007ff 0xf53800fe07f003ff

def z318 : W := mkw 0x47fb37de4fa0036c 0xa3fd9bef27d001b6 0xfbf33ffc0fe007ff 0xfdf99ffe07f003ff

def z319 : W := mkw 0x1bf5dfffbff6fffe 0x8dfaefffdffb7fff 0xffffffffffffffff 0xffffffffffffffff

def z320 : W := mkw 0x95feea612fcdb90a 0x4aff753097e6dc85 0x7dfff8600ffff80e 0x3efffc3007fffc07

def z321 : W := mkw 0x634b57fbfa1b46d0 0x31a5abfdfd0da368 0xbfcf07fffe1fc7f1 0xdfe783ffff0fe3f8

def z322 : W := mkw 0x01f480000f842000 0x00fa400007c21000 0x3dfcc0000ffe3800 0x1efe600007ff1c00

def z323 : W := mkw 0x03f007500f800348 0x81f803a807c001a4 0x33f007fc0c000380 0x99f803fe060001c0

def z324 : W := mkw 0x020007540fa0036c 0x810003aa07d001b6 0xca0007fc0fe007ff 0xe50003fe07f003ff

def z325 : W := mkw 0x86b4aa5405e4b12c 0xc35a552a02f25896 0x4030f87c01e0380e 0x20187c3e00f01c07

def z326 : W := mkw 0x080158af0060d034 0x0400ac578030681a 0xa673f9ff82e1c070 0x5339fcffc170e038

def z327 : W := mkw 0x000158ab00409000 0x0000ac5580204800 0x2e73f9ff83f1f800 0x1739fcffc1f8fc00

def z328 : W := mkw 0x855ea8000acdb000 0x42af54000566d800 0x045ff80002fff800 0x022ffc00017ffc00

def z329 : W := mkw 0x855a28000fcdb000 0x42ad140007e6d800 0x085338000ffff800 0x04299c0007fffc00

def z330 : W := mkw 0x05fea00000000000 0x02ff500000000000 0x35fff80000000000 0x1afffc0000000000

def z331 : W := mkw 0x05ffa58240000000 0x02ffd2c120000000 0x37ffff83f0000000 0x1bffffc1f8000000

def z332 : W := mkw 0x000150ab00000000 0x0000a85580000000 0x0403f80380000000 0x0201fc01c0000000

def z333 : W := mkw 0xa40fa882d05ff490 0x5207d441682ffa48 0x040ff803f01ff800 0x0207fc01f80ffc00

def z334 : W := mkw 0x0000402100000802 0x0000201080000401 0x4020c0600100380e 0x2010603000801c07

def z335 : W := mkw 0x214a0500da1b46d0 0x10a502806d0da368 0x998c06007e1fc7f1 0xccc603003f0fe3f8

def z336 : W := mkw 0x57fee771f5162d8a 0x2bff73b8fa8b16c5 0x7facc663fd1e3f8f 0xbfd66331fe8f1fc7

def z337 : W := mkw 0x13f04775bfb20fee 0x89f823badfd907f7 0xfbf007ffffe007ff 0xfdf803fffff003ff

def z338 : W := mkw 0x854ea8000a4db000 0x42a754000526d800 0x3dcff8000e1ff800 0x1ee7fc00070ffc00

def z339 : W := mkw 0x540ff0abf0162c82 0x2a07f855f80b1641 0x040ff803f01e3800 0x0207fc01f80f1c00

def z340 : W := mkw 0xc40ff8ab604db000 0x6207fc55b026d800 0x040ff803f01ff800 0x0207fc01f80ffc00

def z341 : W := mkw 0x10a4c261b0120d8a 0x08526130d80906c5 0x77acc663f000078f 0xbbd66331f80003c7

def z342 : W := mkw 0x080158af8070dc36 0x0400ac57c0386e1b 0x8453f99f82f1f870 0x4229fccfc178fc38

def z343 : W := mkw 0x00a4c261a0100c02 0x00526130d0080601 0x7facc663f1103c0f 0x3fd66331f8881e07

def z344 : W := mkw 0x47fff7fbf0120480 0x23fffbfdf8090240 0x3ffffffffc1e0781 0x9ffffffffe0f03c0

def z345 : W := mkw 0x07fea7540fa0036c 0x83ff53aa07d001b6 0xfffffffc0fe007ff 0xfffffffe07f003ff

def z346 : W := mkw 0x0b511d9e0ae0d274 0x85a88ecf0570693a 0x8053399c02e1c070 0x40299cce0170e038

def z347 : W := mkw 0x1004c021b0162c82 0x08026010d80b1641 0x040cc003f01e3800 0x02066001f80f1c00

def z348 : W := mkw 0x67fff7fb6a094250 0x33fffbfdb504a128 0xb7fffffff201c070 0x5bfffffff900e038

def z349 : W := mkw 0x46b4a25020000000 0x235a512810000000 0x0000000000000000 0x0000000000000000

def z350 : W := mkw 0x0bf05f7d0fe09b6e 0x85f82fbe87f04db7 0xfbf0fffc0fe03fff 0xfdf87ffe07f01fff

def z351 : W := mkw 0x0800582d00609826 0x04002c1680304c13 0x6c73f87c03f1f80e 0x3639fc3e01f8fc07

def z352 : W := mkw 0x055a200000000000 0x02ad100000000000 0x0053380000000000 0x00299c0000000000

def z353 : W := mkw 0x90a4ca61bfdfbd8a 0x48526530dfefdec5 0x7facc663ffffff8f 0xbfd66331ffffffc7

def z354 : W := mkw 0x00a4c26125000108 0x0052613092800084 0x7facc663fd00078f 0xbfd66331fe8003c7

def z355 : W := mkw 0x0000402190120c82 0x00002010c8090641 0x7facc663fd1e3f8f 0xbfd66331fe8f1fc7

def z356 : W := mkw 0x10a4c261a5142d0a 0x08526130d28a1685 0x6e20c06381103c0f 0x37106031c0881e07

def z357 : W := mkw 0x83f00f540fedb36c 0xc1f807aa07f6d9b6 0xfbf007fc0fffffff 0xfdf803fe07ffffff

def z358 : W := mkw 0x01f008000fc09000 0x00f8040007e04800 0x3df3f8000ff1f800 0x1ef9fc0007f8fc00

def z359 : W := mkw 0x01f000000f800000 0x00f8000007c00000 0x118000000c000000 0x08c0000006000000

def z360 : W := mkw 0x00b0000005800000 0x0058000002c00000 0x0030000001e00000 0x0018000000f00000

def z361 : W := mkw 0x0000000080100400 0x0000000040080200 0x2e00000380100401 0x17000001c0080200

def z362 : W := mkw 0x18a4da6db576bdae 0x0c526d36dabb5ed7 0x7fbcfe7ffdfe3f8f 0xbfde7f3ffeff1fc7

def z363 : W := mkw 0x02b0025005800108 0x8158012802c00084 0x0000000000000000 0x0000000000000000

def z364 : W := mkw 0x294b1d8eda7bd6f4 0x14a58ec76d3deb7a 0xbfdf3f9ffeffc7f1 0xdfef9fcfff7fe3f8

def z365 : W := mkw 0x77fff7fbff1f6fda 0x3bfffbfdff8fb7ed 0xffffffffff1fffff 0xffffffffff8fffff

def z366 : W := mkw 0x02b0025405a0012c 0x8158012a02d00096 0x7bb0067c0de0078f 0xbdd8033e06f003c7

def z367 : W := mkw 0x0000000400200024 0x0000000200100012 0x4030007c01e0000e 0x2018003e00f00007

def z368 : W := mkw 0x0000000400200024 0x0000000200100012 0xc20001fc0000047f 0x610000fe0000023f

def z369 : W := mkw 0x47fff7fbe0104410 0x23fffbfdf0082208 0xbffffffff211c471 0x5ffffffff908e238

def z370 : W := mkw 0x020002540020012c 0x8100012a00100096 0x4000007c0000000e 0x2000003e00000007

def z371 : W := mkw 0x1000024030020188 0x08000120180100c4 0x0000060070000380 0x80000300380001c0

def z372 : W := mkw 0x080008048070dc36 0x0400040240386e1b 0xec73f80003f1fc7f 0x7639fc0001f8fe3f

def z373 : W := mkw 0x400150ab60000000 0x2000a855b0000000 0x00000003f0000000 0x00000001f8000000

def z374 : W := mkw 0x214b0582da1b46d0 0x10a582c16d0da368 0x82430783f201c7f1 0xc12183c1f900e3f8

def z375 : W := mkw 0x20010582da1b46d0 0x100082c16d0da368 0x8a000783fe1fc7f1 0xc50003c1ff0fe3f8

def z376 : W := mkw 0x035005100a800240 0x81a8028805400120 0x0000000000000000 0x0000000000000000

def z377 : W := mkw 0x10a4824035062188 0x085241201a8310c4 0x118c06007c0e0380 0x88c603003e0701c0

def z378 : W := mkw 0x080158af8070dc36 0x0400ac57c0386e1b 0xc25339ff82e1c47f 0x61299cffc170e23f

def z379 : W := mkw 0x4200527920000000 0x2100293c90000000 0x0000007c00000000 0x0000003e00000000

def z380 : W := mkw 0x23f107d6dfb247fc 0x91f883eb6fd923fe 0xfbf007ffffe007ff 0xfdf803fffff003ff

def z381 : W := mkw 0x0140050000000000 0x00a0028000000000 0x33c0078000000000 0x19e003c000000000

def z382 : W := mkw 0x85fea0000f8d2000 0x42ff500007c69000 0x3dcf00000e1fc000 0x1ee78000070fe000

def z383 : W := mkw 0x214b0582da1b46d0 0x10a582c16d0da368 0x884301800e1fc7f1 0xc42180c0070fe3f8

def z384 : W := mkw 0x620157fbf01246d0 0x3100abfdf8092368 0x820007fff00007f1 0xc10003fff80003f8

def z385 : W := mkw 0x4eb4fa7d20609826 0x275a7d3e90304c13 0x4030f87c01e0380e 0x20187c3e00f01c07

def z386 : W := mkw 0x03f007500f800348 0x81f803a807c001a4 0x7ba006600d00078f 0xbdd00330068003c7

def z387 : W := mkw 0x85fea0000f8d2000 0x42ff500007c69000 0x3dacc0000d1e3800 0x1ed66000068f1c00

def z388 : W := mkw 0x080150ab80104c12 0x0400a855c0082609 0x0000000380000000 0x00000001c0000000

def z389 : W := mkw 0x214b05825a0b42d0 0x10a582c12d05a168 0x91cf07807e0fc3f0 0xc8e783c03f07e1f8

def z390 : W := mkw 0x10a4c2613506298a 0x085261309a8314c5 0x51acc6607d0e3b8e 0xa8d663303e871dc7

def z391 : W := mkw 0x47fea75060000000 0x23ff53a830000000 0x33fc07fc70000000 0x19fe03fe38000000

def z392 : W := mkw 0x8d5b388e0ae9d034 0x46ad9c470574e81a 0x8053399c02e1c070 0x40299cce0170e038

def z393 : W := mkw 0x520157fbf0120d8a 0x2900abfdf80906c5 0x420007fff000078f 0xa10003fff80003c7

def z394 : W := mkw 0x0000402100000000 0x0000201080000000 0x2620c06380000000 0x13106031c0000000

def z395 : W := mkw 0x080008040060d034 0x040004020030681a 0x8000000002e1c070 0x400000000170e038

def z396 : W := mkw 0x47fff7ff6020036c 0xa3fffbffb01001b6 0xf7fffffff00007ff 0xfbfffffff80003ff

def z397 : W := mkw 0x23fa07545fab03ec 0x91fd03aa2fd581f6 0xfbfc07fc7fee07ff 0xfdfe03fe3ff703ff

def z398 : W := mkw 0x02b002540fa0036c 0x8158012a07d001b6 0xc830007c0fe007ff 0xe418003e07f003ff

def z399 : W := mkw 0x00a002440520012c 0x0050012202900096 0xfbf007fc0fe007ff 0xfdf803fe07f003ff

def z400 : W := mkw 0x080008048ff0df7e 0x8400040247f86fbf 0xc80000000ff1ffff 0xe400000007f8ffff

def z401 : W := mkw 0x214b05824a094250 0x10a582c12504a128 0xbbc307800e01c7f1 0xdde183c00700e3f8

def z402 : W := mkw 0x95fea2403f8f2188 0x4aff51201fc790c4 0x118c06007c0e0380 0x88c603003e0701c0

def z403 : W := mkw 0x01f005000f800240 0x00f8028007c00120 0xbbf007800fe007f1 0xddf803c007f003f8

def z404 : W := mkw 0x03f007500f800348 0x81f803a807c001a4 0xbbc007800e0007f1 0xdde003c0070003f8

def z405 : W := mkw 0x08a5d8af8574fc36 0x0452ec57c2ba7e1b 0xfffff9ff8ffffc7f 0x7ffffcffc7fffe3f

def z406 : W := mkw 0x94b4ea6125c4b90a 0x4a5a753092e25c85 0x4030f86001e0380e 0x20187c3000f01c07

def z407 : W := mkw 0x014005000a000240 0x00a0028005000120 0x8040018002000070 0x402000c001000038

def z408 : W := mkw 0x014005040a200264 0x00a0028205100132 0xfbf007fc0fe007ff 0xfdf803fe07f003ff

def z409 : W := mkw 0x0bf157ff8fb04f7e 0x85f8abffc7d827bf 0xfbf007ff8fe007ff 0xfdf803ffc7f003ff

def z410 : W := mkw 0x020007540020036c 0x810003aa001001b6 0xea7007fc03e007ff 0xf53803fe01f003ff

def z411 : W := mkw 0x300fc0a3f01f6c92 0x1807e051f80fb649 0x040fc003f01ff800 0x0207e001f80ffc00

def z412 : W := mkw 0x31ee87407f0f23c8 0x18f743a03f8791e4 0x118c06007c0e0380 0x88c603003e0701c0

def z413 : W := mkw 0x314b47e3fa1b4fda 0x18a5a3f1fd0da7ed 0xffcf07e3fe1fc7ff 0xffe783f1ff0fe3ff

def z414 : W := mkw 0x034007540a20036c 0x81a003aa051001b6 0xfbc007fc0e0007ff 0xfde003fe070003ff

def z415 : W := mkw 0x13f487503f8623c8 0x89fa43a81fc311e4 0x118c06007c0e0380 0x88c603003e0701c0

def z416 : W := mkw 0x014a00000a090000 0x00a5000005048000 0x004300000201c000 0x002180000100e000

def z417 : W := mkw 0xa7ffafd6dffff7fc 0xd3ffd7eb6ffffbfe 0xffffffffffffffff 0xffffffffffffffff

def z418 : W := mkw 0x00a4824020000000 0x0052412010000000 0x118c060070000000 0x08c6030038000000

def z419 : W := mkw 0x21ef8582df1f66d0 0x10f7c2c16f8fb368 0xbfefc783ff1ffff1 0xdff7e3c1ff8ffff8

def z420 : W := mkw 0x47fff7fb6f800348 0xa3fffbfdb7c001a4 0x37fffffffc000380 0x9bfffffffe0001c0

def z421 : W := mkw 0x0001008200004010 0x0000804100002008 0x804301800201c070 0x402180c00100e038

def z422 : W := mkw 0x67fff7fbf01b4490 0x33fffbfdf80da248 0x37fffffff01fc000 0x1bfffffff80fe000

def z423 : W := mkw 0x0801188e0060d034 0x04008c470030681a 0xac73f99c03f1f870 0x5639fcce01f8fc38

def z424 : W := mkw 0x200000049fbb47fc 0x900000024fdda3fe 0xc80000000fffc7ff 0xe400000007ffe3ff

def z425 : W := mkw 0x47fff7ff65a0012c 0xa3fffbffb2d00096 0x77fffffff1e0000e 0x3bfffffff8f00007

def z426 : W := mkw 0x95fea8009fdfbd8a 0x4aff54004fefdec5 0x7dfff8000fffff8f 0xbefffc0007ffffc7

def z427 : W := mkw 0x09f158af8ff0dc36 0x04f8ac57c7f86e1b 0xfff3f9ff8ff1fc7f 0x7ff9fcffc7f8fe3f

def z428 : W := mkw 0x200b0082d01b4490 0x10058041680da248 0xae4f0183f21fc471 0x572780c1f90fe238

def z429 : W := mkw 0x03f107d68fb0477c 0x81f883eb47d823be 0xfff307ff8ff1c7ff 0xfff983ffc7f8e3ff

def z430 : W := mkw 0x000150ab80100c02 0x0000a855c0080601 0x6e73f9ff81103c0f 0x3739fcffc0881e07

def z431 : W := mkw 0x47fee77160000000 0x23ff73b8b0000000 0x37acc663f0000000 0x1bd66331f8000000

def z432 : W := mkw 0x800008000fcdb000 0x4000040007e6d800 0x2c73f8000ffff800 0x1639fc0007fffc00

def z433 : W := mkw 0x42a5d7fb60000000 0x2152ebfdb0000000 0x37acc7fff0000000 0x1bd663fff8000000

def z434 : W := mkw 0x0000000400200024 0x0000000200100012 0xc800000003e0047f 0x6400000001f0023f

def z435 : W := mkw 0x440b308a40000000 0x2205984520000000 0x0003380000000000 0x00019c0000000000

def z436 : W := mkw 0x12004775b0320fee 0x890023bad81907f7 0xc20007fff00007ff 0xe10003fff80003ff

def z437 : W := mkw 0x10a5c2e3b5166d9a 0x0852e171da8b36cd 0xffefc7e3ff1fffff 0xfff7e3f1ff8fffff

def z438 : W := mkw 0x05fea0000f800000 0x02ff500007c00000 0x3dfff8000fe00000 0x1efffc0007f00000

def z439 : W := mkw 0x47f4f77d2fa0036c 0xa3fa7bbe97d001b6 0xfbf0fffc0fe007ff 0xfdf87ffe07f003ff

def z440 : W := mkw 0x2bfb5fffdffbdffe 0x95fdafffeffdefff 0xffffffffffffffff 0xffffffffffffffff

def z441 : W := mkw 0x00a0024095120588 0x005001204a8902c4 0x7fac0663fd1e078f 0xbfd60331fe8f03c7

def z442 : W := mkw 0x03fb07d240000000 0x01fd83e920000000 0x37ff07fff0000000 0x1bff83fff8000000

def z443 : W := mkw 0x18015aefb072ddbe 0x0c00ad77d8396edf 0xee73fffff3f1ffff 0xf739fffff9f8ffff

def z444 : W := mkw 0x0801188e0060d034 0x04008c470030681a 0xea7339fc03e1c47f 0x75399cfe01f0e23f

def z445 : W := mkw 0x080158af0060d836 0x0400ac5780306c1b 0xc073f9fc03e1f87e 0x6039fcfe01f0fc3f

def z446 : W := mkw 0x0a015fff8070df7e 0x8500afffc0386fbf 0xee73ffff83f1ffff 0xf739ffffc1f8ffff

def z447 : W := mkw 0x1004800030062080 0x0802400018031040 0x000c0000700e0000 0x0006000038070000

def z448 : W := mkw 0x080150af80304c36 0x0400a857c018261b 0xee20c1ff81103c7f 0x771060ffc0881e3f

def z449 : W := mkw 0x10a4c261b0162c82 0x08526130d80b1641 0x37acc663f01e3800 0x1bd66331f80f1c00

def z450 : W := mkw 0x200000001a0b02c0 0x100000000d058160 0x000000000c0e0380 0x80000000060701c0

def z451 : W := mkw 0x8c0ff8ab805dfc12 0x4607fc55c02efe09 0x040ff803801ff800 0x0207fc01c00ffc00

def z452 : W := mkw 0xc7ffbd9a4fcdb000 0x63ffdecd27e6d800 0x3dfff99c0ffff800 0x1efffcce07fffc00

def z453 : W := mkw 0x014a00000a090000 0x00a5000005048000 0x118c00000c0e0000 0x08c6000006070000

def z454 : W := mkw 0x00a4c02185142c02 0x00526010c28a1601 0x7facc0638d1e3c0f 0x3fd66031c68f1e07

def z455 : W := mkw 0x094b5dafc070dc36 0x04a5aed7e0386e1b 0xfffffffff3f1fc7f 0x7ffffffff9f8fe3f

def z456 : W := mkw 0x47fff7fbe0100c02 0x23fffbfdf0080601 0x7ffffffff1103c0f 0x3ffffffff8881e07

def z457 : W := mkw 0x035005140fa0036c 0x81a8028a07d001b6 0xc850019c0fe007ff 0xe42800ce07f003ff

def z458 : W := mkw 0x03f007500f800000 0x01f803a807c00000 0x3bf007fc0fe00000 0x1df803fe07f00000

def z459 : W := mkw 0x85fead000fcdb240 0x42ff568007e6d920 0xbfffff800ffffff1 0xdfffffc007fffff8

def z460 : W := mkw 0x840a280000499000 0x420514000024c800 0x000338000001c000 0x00019c000000e000

def z461 : W := mkw 0x10004021b0120c82 0x08002010d8090641 0x00000003f0000000 0x00000001f8000000

def z462 : W := mkw 0x80000800004db000 0x400004000026d800 0x00000000001ff800 0x00000000000ffc00

def z463 : W := mkw 0x85fea8040fedb024 0x42ff540207f6d812 0xfffff9fc0ffffc7f 0x7ffffcfe07fffe3f

def z464 : W := mkw 0x0ab15aff85f0dd3e 0x8558ad7fc2f86e9f 0xee73f9ff83f1fc7f 0x7739fcffc1f8fe3f

def z465 : W := mkw 0x56b4f279b5162d8a 0x2b5a793cda8b16c5 0x7fbcfe7ffd1e3f8f 0xbfde7f3ffe8f1fc7

def z466 : W := mkw 0x000b008240000000 0x0005804120000000 0x040f0003f0000000 0x02078001f8000000

def z467 : W := mkw 0x0000000005000108 0x0000000002800084 0x480000000d00078f 0xa4000000068003c7

def z468 : W := mkw 0x940ee821b05fbc82 0x4a077410d82fde41 0x040ff803f01ff800 0x0207fc01f80ffc00

def z469 : W := mkw 0x4fffffffeff0df7e 0xa7fffffff7f86fbf 0xfffffffffff1ffff 0xfffffffffff8ffff

def z470 : W := mkw 0xc7fffffb6ac99000 0x63fffffdb564c800 0x37fffffff2e1c000 0x1bfffffff970e000

def z471 : W := mkw 0xb5ffefe3ffdfffda 0x5afff7f1ffefffed 0xffffffe3ffffffff 0xfffffff1ffffffff

def z472 : W := mkw 0x84bea80005cdb000 0x425f540002e6d800 0x043ff80001fff800 0x021ffc0000fffc00

def z473 : W := mkw 0x67fff7ffffbb47fc 0xb3fffbffffdda3fe 0xffffffffffffc7ff 0xffffffffffffe3ff

def z474 : W := mkw 0x4a0157ffe0304c36 0x2500abfff018261b 0xc20007fff000047f 0x610003fff800023f

def z475 : W := mkw 0x56b4f2792504290a 0x2b5a793c92821485 0x4030f87c0100380e 0x20187c3e00801c07

def z476 : W := mkw 0xd7fffffbffdfbd8a 0x6bfffffdffefdec5 0x7fffffffffffff8f 0xbfffffffffffffc7

def z477 : W := mkw 0xa55b2d824ac9d250 0x52ad96c12564e928 0x8053398002e1c070 0x40299cc00170e038

def z478 : W := mkw 0x300147e3f0124fda 0x1800a3f1f80927ed 0xc20007e3f00007ff 0xe10003f1f80003ff

def z479 : W := mkw 0x01f002400f800108 0x00f8012007c00084 0x7bf006600fe0078f 0xbdf8033007f003c7

def z480 : W := mkw 0x675b359a4a094250 0x33ad9acd2504a128 0x8053399c0201c070 0x40299cce0100e038

def z481 : W := mkw 0xc75b3d9a4ac99000 0x63ad9ecd2564c800 0x0053399c02e1c000 0x00299cce0170e000

def z482 : W := mkw 0x10a4824035062188 0x085241201a8310c4 0x7bac06607d0e078f 0xbdd603303e8703c7

def z483 : W := mkw 0x080158ab8050dc12 0x0400ac55c0286e09 0x2c73f80383f1f800 0x1639fc01c1f8fc00

def z484 : W := mkw 0x10a4c265b5362dae 0x08526132da9b16d7 0xfffcc7fffffe3fff 0xfffe63ffffff1fff

def z485 : W := mkw 0x03f005140fa00264 0x81f8028a07d00132 0xb9f0019c0fe00070 0x5cf800ce07f00038

def z486 : W := mkw 0x0004c02120000000 0x0002601090000000 0x040cc003f0000000 0x02066001f8000000

def z487 : W := mkw 0x080158af8ff0df7e 0x8400ac57c7f86fbf 0xee73f9ff8ff1ffff 0xf739fcffc7f8ffff

def z488 : W := mkw 0x0001108a00000000 0x0000884500000000 0x0053399c00000000 0x00299cce00000000

def z489 : W := mkw 0x4f5b3d9e4060d034 0x27ad9ecf2030681a 0x8053399c02e1c070 0x40299cce0170e038

def z490 : W := mkw 0x85fea8009fdfb480 0x42ff54004fefda40 0x3ffffe03ffffff81 0x9fffff01ffffffc0

def z491 : W := mkw 0x0210001400a00024 0x8108000a00500012 0x0010001c00e00000 0x0008000e00700000

def z492 : W := mkw 0x080158af8070dc36 0x0400ac57c0386e1b 0xc230f9ff81e03c7f 0x61187cffc0f01e3f

def z493 : W := mkw 0x47ffb7da60000000 0x23ffdbed30000000 0x11df3f9c70000000 0x08ef9fce38000000

def z494 : W := mkw 0x00a0000005000000 0x0050000002800000 0x39a000000d000000 0x1cd0000006800000

def z495 : W := mkw 0x47fea7506f800348 0xa3ff53a837c001a4 0x118c06007c000380 0x88c603003e0001c0

def z496 : W := mkw 0x10a04261b5120d8a 0x08502130da8906c5 0x7ba00663fd00078f 0xbdd00331fe8003c7

def z497 : W := mkw 0x4610301800000000 0x2308180c00000000 0x0010381c00000000 0x00081c0e00000000

def z498 : W := mkw 0x080150af80304c36 0x0400a857c018261b 0xea7001ff83e0047f 0x753800ffc1f0023f

def z499 : W := mkw 0x014b05824a000240 0x00a582c125000120 0xbfcf0783fe0007f1 0xdfe783c1ff0003f8

def z500 : W := mkw 0x67fff7fbf01246d0 0x33fffbfdf8092368 0xb7fffffff00007f1 0xdbfffffff80003f8

def z501 : W := mkw 0x214a0500da1b06c0 0x10a502806d0d8360 0x3f8c0603fc1e0781 0x9fc60301fe0f03c0

def z502 : W := mkw 0x46b5f2fb20000000 0x235af97d90000000 0x2673f9ff80000000 0x1339fcffc0000000

def z503 : W := mkw 0x900008009fdfbd8a 0x480004004fefdec5 0x480000000fffff8f 0xa400000007ffffc7

def z504 : W := mkw 0x675b359ada1b46d0 0x33ad9acd6d0da368 0xbfdf3f9ffe1fc7f1 0xdfef9fcfff0fe3f8

def z505 : W := mkw 0x01f000040fa0036c 0x80f8000207d001b6 0xf9f000000fe007ff 0xfcf8000007f003ff

def z506 : W := mkw 0x00a4800000000000 0x0052400000000000 0x35acc00000000000 0x1ad6600000000000

def z507 : W := mkw 0x87fead140fedb264 0xc3ff568a07f6d932 0xbdfff99c0ffff870 0x5efffcce07fffc38

def z508 : W := mkw 0x85fa28000fc99000 0x42fd140007e4c800 0x39f338000fe1c000 0x1cf99c0007f0e000

def z509 : W := mkw 0x420157ff6020036c 0xa100abffb01001b6 0xc20007fff00007ff 0xe10003fff80003ff

def z510 : W := mkw 0x57fff7fbf0120d8a 0x2bfffbfdf80906c5 0x77fffffff000078f 0xbbfffffff80003c7

def z511 : W := mkw 0x0ab05a7d05e0992e 0x85582d3e82f04c97 0x4030f87c01e0380e 0x20187c3e00f01c07

def z512 : W := mkw 0x000a000000090000 0x0005000000048000 0x040f0000001fc000 0x02078000000fe000

def z513 : W := mkw 0x85fff8ab0fcdb000 0x42fffc5587e6d800 0x3ffff9ff8ffff800 0x1ffffcffc7fffc00

def z514 : W := mkw 0x47fffffb60409000 0x23fffffdb0204800 0x3ffffffff3f1f800 0x1ffffffff9f8fc00

def z515 : W := mkw 0x1805d8afb076fcb6 0x0c02ec57d83b7e5b 0xee7ff9fff3fffc7f 0x773ffcfff9fffe3f

def z516 : W := mkw 0x8410280000c09000 0x4208140000604800 0x0010380000e00000 0x00081c0000700000

def z517 : W := mkw 0x03f007540020036c 0x81f803aa001001b6 0xf3f007fc000007ff 0xf9f803fe000003ff

def z518 : W := mkw 0x00a4800005042000 0x0052400002821000 0x118c00000c0e0000 0x08c6000006070000

def z519 : W := mkw 0x8fffffff8ffdff7e 0xc7ffffffc7feffbf 0xffffffff8fffffff 0xffffffffc7ffffff

def z520 : W := mkw 0x0bf15fff8070dc36 0x05f8afffc0386e1b 0xfff3ffff83f1fc7f 0x7ff9ffffc1f8fe3f

def z521 : W := mkw 0x85fee8218fddbc02 0x42ff7410c7eede01 0x7ffff8638ffffc0f 0x3ffffc31c7fffe07

def z522 : W := mkw 0x0000000005042000 0x0000000002821000 0x080000000d1e3800 0x04000000068f1c00

def z523 : W := mkw 0x00a4800095162480 0x005240004a8b1240 0x3facc603fd1e3f81 0x9fd66301fe8f1fc0

def z524 : W := mkw 0x014a08000a499000 0x00a504000524c800 0x3dfff8000ffff800 0x1efffc0007fffc00

def z525 : W := mkw 0x47ffa7d260000000 0x23ffd3e930000000 0x37cf0783f0000000 0x1be783c1f8000000

def z526 : W := mkw 0x85fea8000fcdb000 0x42ff540007e6d800 0x0073f80003e1f800 0x0039fc0001f0fc00

def z527 : W := mkw 0x0000000400200024 0x0000000200100012 0x8050019c02e00070 0x402800ce01700038

def z528 : W := mkw 0x00a0426185100d0a 0x00502130c2880685 0x7fa0c6638d103f8f 0xbfd06331c6881fc7

def z529 : W := mkw 0x47fff7ff6aa00264 0xa3fffbffb5500132 0xb7fffffff2e00070 0x5bfffffff9700038

def z530 : W := mkw 0x880158af8ffdfc36 0x4400ac57c7fefe1b 0xee73f9ff8ffffc7f 0x7739fcffc7fffe3f

def z531 : W := mkw 0x0000000405a0012c 0x8000000202d00096 0x4000000001e0000e 0x2000000000f00007

def z532 : W := mkw 0x28015dafd072def6 0x1400aed7e8396f7b 0xee73fffff3f1ffff 0xf739fffff9f8ffff

def z533 : W := mkw 0x94b4ea61b5d6bd8a 0x4a5a7530daeb5ec5 0x7fbcfe63fdfe3f8f 0xbfde7f31feff1fc7

def z534 : W := mkw 0x800008000ac99000 0x400004000564c800 0x0000000002e1c000 0x000000000170e000

def z535 : W := mkw 0x03fb07d64fa0036c 0x81fd83eb27d001b6 0xffff07ffffe007ff 0xffff83fffff003ff

def z536 : W := mkw 0x67fea7507a0b02c0 0x33ff53a83d058160 0x118c06007c0e0380 0x88c603003e0701c0

def z537 : W := mkw 0x23fb07d2df9b47d8 0x91fd83e96fcda3ec 0xbfcf0783fe1fc7f1 0xdfe783c1ff0fe3f8

def z538 : W := mkw 0x035005140aa00264 0x81a8028a05500132 0xbbd0079c0ee007f1 0xdde803ce077003f8

def z539 : W := mkw 0x87feaf500fcdb000 0x43ff57a807e6d800 0x3ffffffc0ffff800 0x1ffffffe07fffc00

def z540 : W := mkw 0x314fc5a3fa1f6ed2 0x18a7e2d1fd0fb769 0xbfcfc783fe1ffff1 0xdfe7e3c1ff0ffff8

def z541 : W := mkw 0x8404a8000044b000 0x4202540000225800 0x0000f80000003800 0x00007c0000001c00

def z542 : W := mkw 0x014b0582c0104410 0x00a582c160082208 0xbfcf0783f211c471 0x5fe783c1f908e238

def z543 : W := mkw 0x10a4c2612504290a 0x0852613092821485 0x7dacc0600d1e380e 0x3ed66030068f1c07

def z544 : W := mkw 0x0000000000000000 0x0000000000000000 0x227001fc00000000 0x113800fe00000000

def z545 : W := mkw 0x47fff7fb60000000 0x23fffbfdb0000000 0x158ffe03f0000000 0x0ac7ff01f8000000

def z546 : W := mkw 0x97feef75bfffbfee 0xcbff77badfffdff7 0xffffffffffffffff 0xffffffffffffffff

def z547 : W := mkw 0x84b4a8000fcdb000 0x425a540007e6d800 0x0830f8000ffff800 0x04187c0007fffc00

def z548 : W := mkw 0x00a4824005042108 0x0052412002821084 0x7facc6600d1e3f8f 0xbfd66330068f1fc7

def z549 : W := mkw 0x875a2d140ae99264 0xc3ad168a0574c932 0x8053399c02e1c070 0x40299cce0170e038

def z550 : W := mkw 0x03f007500f800348 0x81f803a807c001a4 0x39f006000fe00380 0x9cf8030007f001c0

def z551 : W := mkw 0x0000000000000000 0x0000000000000000 0x3b8006000c000781 0x9dc00300060003c0

def z552 : W := mkw 0x4404f02920000000 0x2202781490000000 0x0000f80000000000 0x00007c0000000000

def z553 : W := mkw 0x43f157fb60000000 0x21f8abfdb0000000 0x33f007fff0000000 0x19f803fff8000000

def z554 : W := mkw 0x09415daf8a70de76 0x04a0aed7c5386f3b 0xfff3ffff8ff1ffff 0xfff9ffffc7f8ffff

def z555 : W := mkw 0x000150af00200024 0x0000a85780100012 0xee73f9ff83e0047f 0x7739fcffc1f0023f

def z556 : W := mkw 0x10a4c261b5162d8a 0x08526130da8b16c5 0x442cc063f11e380e 0x22166031f88f1c07

def z557 : W := mkw 0x214b05825a0b02c0 0x10a582c12d058160 0x37cf0783fc0e0380 0x9be783c1fe0701c0

def z558 : W := mkw 0x15fee261b5162d8a 0x0aff7130da8b16c5 0x7ffffe63fd1e3f8f 0xbfffff31fe8f1fc7

def z559 : W := mkw 0x014a05000a090240 0x00a5028005048120 0xbfcf07800e1fc7f1 0xdfe783c0070fe3f8

def z560 : W := mkw 0x08a5daefa070dc36 0x0452ed77d0386e1b 0xfffffffff3f1fc7f 0x7ffffffff9f8fe3f

def z561 : W := mkw 0x00a4c26125042000 0x0052613092821000 0x3facc663fd1e3800 0x1fd66331fe8f1c00

def z562 : W := mkw 0x014b05824a090000 0x00a582c125048000 0x3fcf0783fe1fc000 0x1fe783c1ff0fe000

def z563 : W := mkw 0x47fff7fb60000000 0x23fffbfdb0000000 0x0073f9fc00000000 0x0039fcfe00000000

def z564 : W := mkw 0x1000000090162c82 0x08000000480b1641 0x00000000001e3800 0x00000000000f1c00

def z565 : W := mkw 0x1000402195162d8a 0x08002010ca8b16c5 0x6e20c0638d1e3f8f 0xb7106031c68f1fc7

def z566 : W := mkw 0x03f007540fa0036c 0x81f803aa07d001b6 0x51b0067c0de0038e 0xa8d8033e06f001c7

def z567 : W := mkw 0x03f007540fa0036c 0x81f803aa07d001b6 0xd38007fc0c0007ff 0xe9c003fe060003ff

def z568 : W := mkw 0x300000009f1f6fda 0x180000004f8fb7ed 0xc80000000f1fffff 0xe4000000078fffff

def z569 : W := mkw 0x03f4c77120000000 0x01fa63b890000000 0x37fcc7fff0000000 0x1bfe63fff8000000

def z570 : W := mkw 0x10a4824025042108 0x0852412012821084 0x0000000000000000 0x0000000000000000

def z571 : W := mkw 0x01efc7e360000000 0x00f7e3f1b0000000 0x37efc7e3f0000000 0x1bf7e3f1f8000000

def z572 : W := mkw 0x10a4c261b5162d8a 0x08526130da8b16c5 0x4820c0600d1e3f8f 0xa4106030068f1fc7

def z573 : W := mkw 0x014005040fa0036c 0x80a0028207d001b6 0xfbc007800fe007ff 0xfde003c007f003ff

def z574 : W := mkw 0xc5fff8ab6fcdb000 0x62fffc55b7e6d800 0x3dfff803fffff800 0x1efffc01fffffc00

def z575 : W := mkw 0x01f000040fa00024 0x00f8000207d00012 0xfbf001fc0fe0047f 0x7df800fe07f0023f

def z576 : W := mkw 0x0001008280104410 0x0000804140082208 0x040300038011c000 0x02018001c008e000

def z577 : W := mkw 0x84b4a00005842000 0x425a500002c21000 0x0000000000000000 0x0000000000000000

def z578 : W := mkw 0x02b0025405a0012c 0x8158012a02d00096 0xea7001fc03e0047f 0x753800fe01f0023f

def z579 : W := mkw 0x080158af00609826 0x0400ac5780304c13 0x6673f9ff81e0380e 0x3339fcffc0f01c07

def z580 : W := mkw 0x04b4a00000000000 0x025a500000000000 0x0030f80000000000 0x00187c0000000000

def z581 : W := mkw 0x03f002540fa0012c 0x81f8012a07d00096 0x79f0007c0fe0000e 0x3cf8003e07f00007

def z582 : W := mkw 0x0000000090120480 0x0000000048090240 0x040c0003f01e0000 0x02060001f80f0000

def z583 : W := mkw 0x000000000a000240 0x0000000005000120 0x880000000e0007f1 0xc4000000070003f8

def z584 : W := mkw 0x8c0ff8af807dfc36 0x4607fc57c03efe1b 0xee7ff9ff83fffc7f 0x773ffcffc1fffe3f

def z585 : W := mkw 0x10a48240b5162588 0x085241205a8b12c4 0x3f8c0603fc1e0781 0x9fc60301fe0f03c0

def z586 : W := mkw 0x20000000901246d0 0x1000000048092368 0x80000000000007f1 0xc0000000000003f8

def z587 : W := mkw 0x855a20000a890000 0x42ad100005448000 0x0000000000000000 0x0000000000000000

def z588 : W := mkw 0x035005140aa00264 0x81a8028a05500132 0xea7001fc03e0047f 0x753800fe01f0023f

def z589 : W := mkw 0x4c0ff8abe050dc12 0x2607fc55f0286e09 0x040ff803f011f800 0x0207fc01f808fc00

def z590 : W := mkw 0x03f0075000000000 0x01f803a800000000 0x1180060000000000 0x08c0030000000000

def z591 : W := mkw 0x100000049fb62fee 0x880000024fdb17f7 0xc80000000ffe3fff 0xe400000007ff1fff

def z592 : W := mkw 0x57fff7fbf0162c82 0x2bfffbfdf80b1641 0x37fffffff01e3800 0x1bfffffff80f1c00

def z593 : W := mkw 0x1004c261b0162d8a 0x08026130d80b16c5 0x460cc663f01e3f8f 0xa3066331f80f1fc7

def z594 : W := mkw 0x640ff0abf01b4490 0x3207f855f80da248 0x040ff803f01fc000 0x0207fc01f80fe000

def z595 : W := mkw 0x85f4a8000fc4b000 0x42fa540007e25800 0x39f0f8000fe03800 0x1cf87c0007f01c00

def z596 : W := mkw 0x20010082d0124490 0x1000804168092248 0x00000003f0000000 0x00000001f8000000

def z597 : W := mkw 0x23fb07d2da1b46d0 0x11fd83e96d0da368 0xbfff07fffe1fc7f1 0xdfff83ffff0fe3f8

def z598 : W := mkw 0x30a5c7e3f5166fda 0x1852e3f1fa8b37ed 0xffacc7e3fd1e3fff 0xffd663f1fe8f1fff

def z599 : W := mkw 0x85fea800004db000 0x42ff54000026d800 0x35fff800001ff800 0x1afffc00000ffc00

def z600 : W := mkw 0x0000000000000000 0x0000000000000000 0x6a2000600100040f 0x3510003000800207

def z601 : W := mkw 0x85fea8000fcdb000 0x42ff540007e6d800 0x11df38000eefc000 0x08ef9c000777e000

def z602 : W := mkw 0x10a0024095162d8a 0x085001204a8b16c5 0x7ba006600d1e3f8f 0xbdd00330068f1fc7

def z603 : W := mkw 0x0000402180100c02 0x00002010c0080601 0x420000638000040f 0x21000031c0000207

def z604 : W := mkw 0x180158af9576fdbe 0x0c00ac57cabb7edf 0xee73f9ff8fffffff 0xf739fcffc7ffffff

def z605 : W := mkw 0x52a5d7fbf5162d8a 0x2952ebfdfa8b16c5 0x7facc7fffd1e3f8f 0xbfd663fffe8f1fc7

def z606 : W := mkw 0x080158ab8050dc12 0x0400ac55c0286e09 0x6e23f8638111fc0f 0x3711fc31c088fe07

def z607 : W := mkw 0x85fea8000fcdb000 0x42ff540007e6d800 0x11bcf8000dee3800 0x08de7c0006f71c00

def z608 : W := mkw 0x21fb0582df9b46d0 0x10fd82c16fcda368 0xbfff0783ffffc7f1 0xdfff83c1ffffe3f8

def z609 : W := mkw 0x8dfef82d0fedb826 0x46ff7c1687f6dc13 0x7dfff87c0ffff80e 0x3efffc3e07fffc07

def z610 : W := mkw 0x294b5dafca79de76 0x14a5aed7e53cef3b 0xee73f9ff83f1fc7f 0x7739fcffc1f8fe3f

def z611 : W := mkw 0x214a05004a090240 0x10a5028025048120 0x0000000000000000 0x0000000000000000

def z612 : W := mkw 0x10a5d2ebb5162d8a 0x0852e975da8b16c5 0x7ffffffffd1e3f8f 0xbffffffffe8f1fc7

def z613 : W := mkw 0x235b0596dabb46f4 0x91ad82cb6d5da37a 0xbfdf079ffeffc7f1 0xdfef83cfff7fe3f8

def z614 : W := mkw 0x05fff0ab00000000 0x02fff85580000000 0x37fff9ff80000000 0x1bfffcffc0000000

def z615 : W := mkw 0x39efdfefff7ffffe 0x1cf7eff7ffbfffff 0xffffffffffffffff 0xffffffffffffffff

def z616 : W := mkw 0x0000000080104410 0x0000000040082208 0x880000000211c471 0x440000000108e238

def z617 : W := mkw 0x4ffff7ffe0304c36 0x27fffbfff018261b 0xf7fffffff000047f 0x7bfffffff800023f

def z618 : W := mkw 0x080158af8070dc36 0x0400ac57c0386e1b 0xca0001ff83f1fc7f 0x650000ffc1f8fe3f

def z619 : W := mkw 0x014105828a104650 0x00a082c145082328 0xbfc307838e11c7f1 0xdfe183c1c708e3f8

def z620 : W := mkw 0x12a4c775b5362fee 0x895263bada9b17f7 0xffacc7fffd1e3fff 0xffd663fffe8f1fff

def z621 : W := mkw 0xa55b2d82dadbd6d0 0x52ad96c16d6deb68 0xbfdf3f83feffc7f1 0xdfef9fc1ff7fe3f8

def z622 : W := mkw 0xa5fea8009fdff6d0 0x52ff54004feffb68 0xbdfff8000ffffff1 0xdefffc0007fffff8

def z623 : W := mkw 0x840ea000000d2000 0x4207500000069000 0x000c0000000e0000 0x0006000000070000

def z624 : W := mkw 0x014005009a1206c0 0x00a002804d090360 0xbfcc0783fe1e07f1 0xdfe603c1ff0f03f8

def z625 : W := mkw 0x47fb37da40000000 0x23fd9bed20000000 0x33f33ffc00000000 0x19f99ffe00000000

def z626 : W := mkw 0x03f00f540fe0936c 0x81f807aa07f049b6 0xfff3fffc0ff1ffff 0xfff9fffe07f8ffff

def z627 : W := mkw 0x015000000a800000 0x00a8000005400000 0x0050000002e00000 0x0028000001700000

def z628 : W := mkw 0x014a00009a1b0480 0x00a500004d0d8240 0x3fcf0603fe1fc781 0x9fe78301ff0fe3c0

def z629 : W := mkw 0x47fff7fb60000000 0x23fffbfdb0000000 0x138c07fff0000000 0x09c603fff8000000

def z630 : W := mkw 0x25ffa582da1b46d0 0x12ffd2c16d0da368 0xbfffff83fe1fc7f1 0xdfffffc1ff0fe3f8

def z631 : W := mkw 0x10a4c261b5162d8a 0x08526130da8b16c5 0x158cc603fc1e3b80 0x8ac66301fe0f1dc0

def z632 : W := mkw 0x220107d6d03247fc 0x910083eb681923fe 0xc20007fff00007ff 0xe10003fff80003ff

def z633 : W := mkw 0x54aff2ebf5162d8a 0x2a57f975fa8b16c5 0x7faffe63fd1e3f8f 0xbfd7ff31fe8f1fc7

def z634 : W := mkw 0x000000000a090000 0x0000000005048000 0x080000000e1fc000 0x04000000070fe000

def z635 : W := mkw 0x8dfea8048ffdfc36 0x46ff540247fefe1b 0xfdfff8000ffffc7f 0x7efffc0007fffe3f

def z636 : W := mkw 0x214b0582da1b46d0 0x10a582c16d0da368 0x158f0603fc1fc380 0x8ac78301fe0fe1c0

def z637 : W := mkw 0x0800080400609826 0x0400040200304c13 0x4000000001e0380e 0x2000000000f01c07

def z638 : W := mkw 0x20000500500202c0 0x1000028028010160 0x0000060070000380 0x80000300380001c0

def z639 : W := mkw 0x47ffb59a40000000 0x23ffdacd20000000 0x35fff99c00000000 0x1afffcce00000000

def z640 : W := mkw 0x000000040aa00264 0x8000000205500132 0x8000000002e00070 0x4000000001700038

def z641 : W := mkw 0x00a4c26120000000 0x0052613090000000 0x0020c06000000000 0x0010603000000000

def z642 : W := mkw 0x21efc7e3fa1b46d0 0x10f7e3f1fd0da368 0xbfefc7e3fe1fc7f1 0xdff7e3f1ff0fe3f8

def z643 : W := mkw 0x05fea0000a090000 0x02ff500005048000 0x3dfff8000e1fc000 0x1efffc00070fe000

def z644 : W := mkw 0x10a4ca61b556bd8a 0x08526530daab5ec5 0x7ffffe63ffffff8f 0xbfffff31ffffffc7

def z645 : W := mkw 0x280158af9a7bdef6 0x1400ac57cd3def7b 0xee73f9ff8fffffff 0xf739fcffc7ffffff

def z646 : W := mkw 0x10a4c265bfb62fee 0x88526132dfdb17f7 0xffacc663fffe3fff 0xffd66331ffff1fff

def z647 : W := mkw 0x57fea75075062188 0x2bff53a83a8310c4 0x118c06007c0e0380 0x88c603003e0701c0

def z648 : W := mkw 0x00a002440fa0036c 0x8050012207d001b6 0xfba006600fe007ff 0xfdd0033007f003ff

def z649 : W := mkw 0x4c0ff8afe070dc36 0x2607fc57f0386e1b 0xee7ff9fff3f1fc7f 0x773ffcfff9f8fe3f

def z650 : W := mkw 0x014a000000000000 0x00a5000000000000 0x35cf000000000000 0x1ae7800000000000

def z651 : W := mkw 0x84b4a80005c4b000 0x425a540002e25800 0x2c73f80003f1f800 0x1639fc0001f8fc00

def z652 : W := mkw 0x10a4c26135062188 0x085261309a8310c4 0x37acc663fc0e0380 0x9bd66331fe0701c0

def z653 : W := mkw 0x03f4c7752fa0036c 0x81fa63ba97d001b6 0xfffcc7ffffe007ff 0xfffe63fffff003ff

def z654 : W := mkw 0x0001008280104410 0x0000804140082208 0x8200018380000471 0x410000c1c0000238

def z655 : W := mkw 0x000108828050d410 0x0000844140286a08 0xae73f98383f1fc71 0x5739fcc1c1f8fe38

def z656 : W := mkw 0x81f008000fcdb000 0x40f8040007e6d800 0x39f000000ffff800 0x1cf8000007fffc00

def z657 : W := mkw 0x21410582da1246d0 0x10a082c16d092368 0xbbc00783fe0007f1 0xdde003c1ff0003f8

def z658 : W := mkw 0x0000000000000000 0x0000000000000000 0x2c20c00001103800 0x1610600000881c00

def z659 : W := mkw 0x13f487543fa623ec 0x89fa43aa1fd311f6 0xfbfc07fc7fee07ff 0xfdfe03fe3ff703ff

def z660 : W := mkw 0x85fea8000ac99000 0x42ff54000564c800 0x35fff80002e1c000 0x1afffc000170e000

def z661 : W := mkw 0x0000402180100c02 0x00002010c0080601 0x0400c00380103800 0x02006001c0081c00

def z662 : W := mkw 0x05fea00000000000 0x02ff500000000000 0x118c000000000000 0x08c6000000000000

def z663 : W := mkw 0x080048258070dc36 0x04002412c0386e1b 0xee20c06383f1fc7f 0x77106031c1f8fe3f

def z664 : W := mkw 0xc7fefa792fcdb000 0x63ff7d3c97e6d800 0x3dfff87c0ffff800 0x1efffc3e07fffc00

def z665 : W := mkw 0x214b0082da1b4490 0x10a580416d0da248 0x3dcf0003fe1fc000 0x1ee78001ff0fe000

def z666 : W := mkw 0x4fffffff6060d034 0x27ffffffb030681a 0xb7fffffff2e1c070 0x5bfffffff970e038

def z667 : W := mkw 0xa5fead005fcfb2c0 0x52ff56802fe7d960 0x3dfffe007ffffb80 0x9effff003ffffdc0

def z668 : W := mkw 0x000000000f800348 0x8000000007c001a4 0x000000000c000380 0x80000000060001c0

def z669 : W := mkw 0x214b45a3da1b4ed2 0x10a5a2d1ed0da769 0xffefc7e3ff1fffff 0xfff7e3f1ff8fffff

def z670 : W := mkw 0x800008040fedb36c 0xc000040207f6d9b6 0xc80000000fffffff 0xe400000007ffffff

def z671 : W := mkw 0x0000000000000000 0x0000000000000000 0x2c4300000211c000 0x162180000108e000

def z672 : W := mkw 0x8cb4f82d05e4b826 0x465a7c1682f25c13 0x4030f87c01e0380e 0x20187c3e00f01c07

def z673 : W := mkw 0x0350051000000000 0x01a8028800000000 0x0050019c00000000 0x002800ce00000000

def z674 : W := mkw 0x84aea800054db000 0x4257540002a6d800 0x3daff8000d1ff800 0x1ed7fc00068ffc00

def z675 : W := mkw 0x03f047758fb00f6e 0x81f823bac7d807b7 0xfff0c7ff8ff03fff 0xfff863ffc7f81fff

def z676 : W := mkw 0x014a050040000000 0x00a5028020000000 0x118c060070000000 0x08c6030038000000

def z677 : W := mkw 0x01ee80000f0d2000 0x00f7400007869000 0x3defc0000f1ff800 0x1ef7e000078ffc00

def z678 : W := mkw 0x040ea00000000000 0x0207500000000000 0x040ff80000000000 0x0207fc0000000000

def z679 : W := mkw 0x0bf00f548ff0df7e 0x85f807aa47f86fbf 0xfbf007fc0ff1ffff 0xfdf803fe07f8ffff

def z680 : W := mkw 0x0004800000042000 0x0002400000021000 0x040cc000001e3800 0x02066000000f1c00

def z681 : W := mkw 0x014b058240000000 0x00a582c120000000 0x0043018000000000 0x002180c000000000

def z682 : W := mkw 0x30a4c261bf1f6fda 0x18526130df8fb7ed 0xffacc663ff1fffff 0xffd66331ff8fffff

def z683 : W := mkw 0x814a08000fcdb000 0x40a5040007e6d800 0x3dcf00000ffff800 0x1ee7800007fffc00

def z684 : W := mkw 0xc7fffffb65c4b000 0x63fffffdb2e25800 0x37fffffff1e03800 0x1bfffffff8f01c00

def z685 : W := mkw 0x10a4800095162d8a 0x085240004a8b16c5 0x7dacc0000d1e3f8f 0xbed66000068f1fc7

def z686 : W := mkw 0x20010582d01246d0 0x100082c168092368 0xbf8c0783fc1e07f1 0xdfc603c1fe0f03f8

def z687 : W := mkw 0x214b0582d01246d0 0x10a582c168092368 0xb7cf0783f00007f1 0xdbe783c1f80003f8

def z688 : W := mkw 0x294b5dabda5bded2 0x14a5aed5ed2def69 0xbfcfff83fe1ffff1 0xdfe7ffc1ff0ffff8

def z689 : W := mkw 0x200100829a1b46d0 0x100080414d0da368 0xae4301838e1fc7f1 0xd72180c1c70fe3f8

def z690 : W := mkw 0x03f0075005000108 0x01f803a802800084 0x7bf007fc0d00078f 0xbdf803fe068003c7

def z691 : W := mkw 0x0800180c00609024 0x04000c0600304812 0x0010381c00e00000 0x00081c0e00700000

def z692 : W := mkw 0x85ffa8828fddf410 0x42ffd44147eefa08 0xbffff9838ffffc71 0x5ffffcc1c7fffe38

def z693 : W := mkw 0x0800582d00609826 0x04002c1680304c13 0xea70f9fc03e03c7f 0x75387cfe01f01e3f

def z694 : W := mkw 0x18a5daefa574fd3e 0x0c52ed77d2ba7e9f 0xee73f9ff83f1fc7f 0x7739fcffc1f8fe3f

def z695 : W := mkw 0x434b57fb60000000 0x21a5abfdb0000000 0x37cf07fff0000000 0x1be783fff8000000

def z696 : W := mkw 0x234b07d6da3b47fc 0x91a583eb6d1da3fe 0xffcf07fffe1fc7ff 0xffe783ffff0fe3ff

def z697 : W := mkw 0x0000000000000000 0x0000000000000000 0x2473f80000000000 0x1239fc0000000000

def z698 : W := mkw 0x0b515dbf8af0de76 0x85a8aedfc5786f3b 0xee73f9ff83f1fc7f 0x7739fcffc1f8fe3f

def z699 : W := mkw 0x44aff2eb60000000 0x2257f975b0000000 0x37affe63f0000000 0x1bd7ff31f8000000

def z700 : W := mkw 0x080158af8070dc36 0x0400ac57c0386e1b 0xcc03f80383f1fc7f 0x6601fc01c1f8fe3f

def z701 : W := mkw 0x080108868070dc36 0x0400844340386e1b 0xee43018383f1fc7f 0x772180c1c1f8fe3f

def z702 : W := mkw 0x85fea8000fcdb000 0x42ff540007e6d800 0x198c00000ffff800 0x0cc6000007fffc00

def z703 : W := mkw 0x31ef87c2ff1f67d8 0x18f7c3e17f8fb3ec 0xbfcf0783fe1fc7f1 0xdfe783c1ff0fe3f8

def z704 : W := mkw 0x8cb5f8af85f4fc36 0x465afc57c2fa7e1b 0xee73f9ff83f1fc7f 0x7739fcffc1f8fe3f

def z705 : W := mkw 0x280b58afd07bdcb6 0x1405ac57e83dee5b 0xee7ff9fff3fffc7f 0x773ffcfff9fffe3f

def z706 : W := mkw 0x02a007540520036c 0x815003aa029001b6 0xfba007fc0d0007ff 0xfdd003fe068003ff

def z707 : W := mkw 0x200b0082d01b4490 0x10058041680da248 0xbfcf0783fe1fc7f1 0xdfe783c1ff0fe3f8

def z708 : W := mkw 0x87feaf500fcdb000 0x43ff57a807e6d800 0x3dfffe000ffff800 0x1effff0007fffc00

def z709 : W := mkw 0x07fee77120000000 0x03ff73b890000000 0x37fffffff0000000 0x1bfffffff8000000

def z710 : W := mkw 0x180150af90324dbe 0x0c00a857c81926df 0xc20001ff800007ff 0xe10000ffc00003ff

def z711 : W := mkw 0x85feaa400fcdb108 0x42ff552007e6d884 0x7dfff8600ffff80e 0x3efffc3007fffc07

def z712 : W := mkw 0x1354c535bab62ee6 0x89aa629add5b1773 0x845cc19ff2fe3870 0x422e60cff97f1c38

def z713 : W := mkw 0x955a6a61badb9d8a 0x4aad3530dd6dcec5 0x42533e63f2e1c78f 0xa1299f31f970e3c7

def z714 : W := mkw 0x080158af9072dcb6 0x0400ac57c8396e5b 0xee7ff9fff3fffc7f 0x773ffcfff9fffe3f

def z715 : W := mkw 0x860eaf54006db36c 0xc30757aa0036d9b6 0xc60ffffc001fffff 0xe307fffe000fffff

def z716 : W := mkw 0xa5fead004fcdb240 0x52ff568027e6d920 0x3dfff8000ffff800 0x1efffc0007fffc00

def z717 : W := mkw 0x66b4f279ba1b46d0 0x335a793cdd0da368 0x8830f87c0e1fc7f1 0xc4187c3e070fe3f8

def z718 : W := mkw 0x47fff7fb60042000 0x23fffbfdb0021000 0x37fffffff01e3800 0x1bfffffff80f1c00

def z719 : W := mkw 0x014b0582d0124490 0x00a582c168092248 0xbfcf0783fe1fc7f1 0xdfe783c1ff0fe3f8

def z720 : W := mkw 0x07fea7540fa0036c 0x83ff53aa07d001b6 0xfbfc07fc0fe007ff 0xfdfe03fe07f003ff

def z721 : W := mkw 0x214b0582da1b46d0 0x10a582c16d0da368 0x95cf0783fe1fc3f0 0xcae783c1ff0fe1f8

def z722 : W := mkw 0x02b0075405a0036c 0x815803aa02d001b6 0xfbb007fc0de007ff 0xfdd803fe06f003ff

def z723 : W := mkw 0x000158af00609024 0x0000ac5780304812 0xee73f9ff83f1fc7f 0x7739fcffc1f8fe3f

def z724 : W := mkw 0x214b0582da1b4ed2 0x10a582c16d0da769 0xffcf0783ff1fffff 0xffe783c1ff8fffff

def z725 : W := mkw 0x214a0500da1b46d0 0x10a502806d0da368 0xbf8c0603fe1fc7f1 0xdfc60301ff0fe3f8

def z726 : W := mkw 0x85fea8000fcdb000 0x42ff540007e6d800 0x15bff8000dfff800 0x0adffc0006fffc00

def z727 : W := mkw 0xa80008049ffffef6 0x540004024fffff7b 0xc80000000fffffff 0xe400000007ffffff

def z728 : W := mkw 0x080158af9072dcb6 0x0400ac57c8396e5b 0xee73fffff3f1ffff 0xf739fffff9f8ffff

def z729 : W := mkw 0x01f488000fc4b000 0x00fa440007e25800 0x3dfff8000ffff800 0x1efffc0007fffc00

def z730 : W := mkw 0xa00008049ffff7fc 0xd00004024ffffbfe 0xc80000000fffffff 0xe400000007ffffff

def z731 : W := mkw 0x080158af8070dc36 0x0400ac57c0386e1b 0xfffffffff3f1fc7f 0x7ffffffff9f8fe3f

def z732 : W := mkw 0x07fa27540fa0036c 0x83fd13aa07d001b6 0xfbf33ffc0fe007ff 0xfdf99ffe07f003ff

def z733 : W := mkw 0x400150ab60000000 0x2000a855b0000000 0x2673f9fff0000000 0x1339fcfff8000000

def z734 : W := mkw 0x47fff7fb6f0d2000 0x23fffbfdb7869000 0x3fffffffff1ff800 0x1fffffffff8ffc00

def z735 : W := mkw 0x47fff7fb60000000 0x23fffbfdb0000000 0x13df3ffff0000000 0x09ef9ffff8000000

def z736 : W := mkw 0x000150ab00000000 0x0000a85580000000 0x37fffffff0000000 0x1bfffffff8000000

def z737 : W := mkw 0x475b359a40000000 0x23ad9acd20000000 0x02533f9ff0000000 0x01299fcff8000000

def z738 : W := mkw 0x12b4c271b5162d8a 0x095a6138da8b16c5 0x7fbcc67ffd1e3f8f 0xbfde633ffe8f1fc7

def z739 : W := mkw 0x47fff7fb60000802 0x23fffbfdb0000401 0x77fffffff100380e 0x3bfffffff8801c07

def z740 : W := mkw 0x02a007540fa0036c 0x815003aa07d001b6 0xfba007fc0fe007ff 0xfdd003fe07f003ff

def z741 : W := mkw 0x000a080000499000 0x000504000024c800 0x2c7ff80003fff800 0x163ffc0001fffc00

def z742 : W := mkw 0x18a59ace3566f1bc 0x0c52cd671ab378de 0x91df3f9c7eefc3f0 0xc8ef9fce3f77e1f8

def z743 : W := mkw 0x10004261b0120d8a 0x08002130d80906c5 0x7facc663fd1e3f8f 0xbfd66331fe8f1fc7

def z744 : W := mkw 0x214b0582da1b46d0 0x10a582c16d0da368 0xbfffff83fe1fc7f1 0xdfffffc1ff0fe3f8

def z745 : W := mkw 0x840ea800004db000 0x420754000026d800 0x0c0ff80003fff800 0x0607fc0001fffc00

def z746 : W := mkw 0x03f007540fa0036c 0x81f803aa07d001b6 0xc27007fc03e007ff 0xe13803fe01f003ff

def z747 : W := mkw 0xc2015ffb6fcdb000 0x6100affdb7e6d800 0x0a0007fffffff800 0x050003fffffffc00

def z748 : W := mkw 0x840ea8000fcdb000 0x4207540007e6d800 0x2c7ff8000ffff800 0x163ffc0007fffc00

def z749 : W := mkw 0x84b4a80005c4b000 0x425a540002e25800 0x3dfff8000ffff800 0x1efffc0007fffc00

def z750 : W := mkw 0xc7feaf506fcdb348 0xe3ff57a837e6d9a4 0x3dfffe007ffffb80 0x9effff003ffffdc0

def z751 : W := mkw 0x47fff7fb60000000 0x23fffbfdb0000000 0x15dfff9ff0000000 0x0aefffcff8000000

def z752 : W := mkw 0x475ff5bb60000000 0x23affaddb0000000 0x37dfff9ff0000000 0x1befffcff8000000

def z753 : W := mkw 0x87feaf500fcdb240 0x43ff57a807e6d920 0xbffffffc0ffffff1 0xdffffffe07fffff8

def z754 : W := mkw 0x440ff0af6fa0036c 0xa207f857b7d001b6 0xcc0ff803ffe007ff 0xe607fc01fff003ff

def z755 : W := mkw 0x47fff7fb6f800348 0xa3fffbfdb7c001a4 0x7ffffffffd00078f 0xbffffffffe8003c7

def z756 : W := mkw 0x014005040fa0036c 0x80a0028207d001b6 0xfbf007fc0fe007ff 0xfdf803fe07f003ff

def z757 : W := mkw 0xa4b5ad82d5d6f6d0 0x525ad6c16aeb7b68 0x8230ff83f1e03ff1 0xc1187fc1f8f01ff8

def z758 : W := mkw 0x57fff7fb6504290a 0x2bfffbfdb2821485 0x7ffffffffd1e380e 0x3ffffffffe8f1c07

def z759 : W := mkw 0x03f5d7fb20000000 0x01faebfd90000000 0x37fffffff0000000 0x1bfffffff8000000

def z760 : W := mkw 0x87f4a7540fa4236c 0xc3fa53aa07d211b6 0xfbf007fc0fe007ff 0xfdf803fe07f003ff

def z761 : W := mkw 0x85fea8000fcdb000 0x42ff540007e6d800 0x3ffffe000fffff81 0x9fffff0007ffffc0

def z762 : W := mkw 0x00a4c02195162c82 0x00526010ca8b1641 0x7facc663fd1e3f8f 0xbfd66331fe8f1fc7

def z763 : W := mkw 0x4ffeaf54e070dc36 0x27ff57aa70386e1b 0xd98c060073f1fc7f 0x6cc6030039f8fe3f

def z764 : W := mkw 0x47fb37da40000000 0x23fd9bed20000000 0x37ff3ffff0000000 0x1bff9ffff8000000

def z765 : W := mkw 0x294a5d2d5a6b9ae6 0x14a52e96ad35cd73 0x51bcfe7c7dee3b8e 0xa8de7f3e3ef71dc7

def z766 : W := mkw 0x95feaa402fcdb108 0x4aff552017e6d884 0x3dfff8000ffff800 0x1efffc0007fffc00

def z767 : W := mkw 0x31efc7e36f0d6b5a 0x18f7e3f1b786b5ad 0xc063c1e00301f87e 0x6031e0f00180fc3f

def z768 : W := mkw 0x840ea8000acdb000 0x420754000566d800 0x040ff80002fff800 0x0207fc00017ffc00

def z769 : W := mkw 0x14b4e261b5162d8a 0x0a5a7130da8b16c5 0x7fbcfe63fd1e3f8f 0xbfde7f31fe8f1fc7

def z770 : W := mkw 0x180008049076fcb6 0x0c000402483b7e5b 0xc800000003fffc7f 0x6400000001fffe3f

def z771 : W := mkw 0x20010582d01246d0 0x100082c168092368 0xbfcf0783fe1fc7f1 0xdfe783c1ff0fe3f8

def z772 : W := mkw 0x47fef77960000000 0x23ff7bbcb0000000 0x37bcfe7ff0000000 0x1bde7f3ff8000000

def z773 : W := mkw 0x0bf15ffb8fd0df5a 0x85f8affdc7e86fad 0x1583fe038c11fb80 0x8ac1ff01c608fdc0

def z774 : W := mkw 0x634b159ada1b46d0 0x31a58acd6d0da368 0xbfcf079ffe1fc7f1 0xdfe783cfff0fe3f8

def z775 : W := mkw 0x380fd8abf05ffc92 0x1c07ec55f82ffe49 0x040ff803f01ff800 0x0207fc01f80ffc00

def z776 : W := mkw 0xc7fff7fb6a890000 0x63fffbfdb5448000 0x37fffffff0000000 0x1bfffffff8000000

def z777 : W := mkw 0x22bb02d6d5bb45bc 0x915d816b6adda2de 0x443f007ff1ffc00e 0x221f803ff8ffe007

def z778 : W := mkw 0x03f007540fa0036c 0x81f803aa07d001b6 0xfffc07ffffe007ff 0xfffe03fffff003ff

def z779 : W := mkw 0x07f4a7540fa0036c 0x83fa53aa07d001b6 0xfbf0fffc0fe007ff 0xfdf87ffe07f003ff

def z780 : W := mkw 0x47fff7fb60000000 0x23fffbfdb0000000 0xbffffffff2000471 0x5ffffffff9000238

def z781 : W := mkw 0x475b75bb60000000 0x23adbaddb0000000 0x0053399ff0000000 0x00299ccff8000000

def z782 : W := mkw 0x575b359ad5162d8a 0x2bad9acd6a8b16c5 0x4853399c0d1e3f8f 0xa4299cce068f1fc7

def z783 : W := mkw 0x85fead004fcdb000 0x42ff568027e6d800 0x3dfffe007ffff800 0x1effff003ffffc00

def z784 : W := mkw 0x81f008000fcdb000 0x40f8040007e6d800 0x3df3f8000ffff800 0x1ef9fc0007fffc00

def z785 : W := mkw 0x480158afe070dc36 0x2400ac57f0386e1b 0xee73f9fff3f1fc7f 0x7739fcfff9f8fe3f

def z786 : W := mkw 0xc7fead104fcdb000 0x63ff568827e6d800 0x3dfff8000ffff800 0x1efffc0007fffc00

def z787 : W := mkw 0x47fff7fb65042000 0x23fffbfdb2821000 0x37fffffff1003800 0x1bfffffff8801c00

def z788 : W := mkw 0x235b0592da9b46d0 0x91ad82c96d4da368 0xbfcf0783fe1fc7f1 0xdfe783c1ff0fe3f8

def z789 : W := mkw 0x8dfff0af8fbd6c36 0x46fff857c7deb61b 0xd38c01ff8c0e047f 0x69c600ffc607023f

def z790 : W := mkw 0x47fff7fb6a800000 0x23fffbfdb5400000 0x37fffffff2e00000 0x1bfffffff9700000

def z791 : W := mkw 0x10a4d269b5162d8a 0x08526934da8b16c5 0x7fbcfe7ffd1e3f8f 0xbfde7f3ffe8f1fc7

def z792 : W := mkw 0x080158ab9052dc92 0x0400ac55c8296e49 0x040ff803f01ff800 0x0207fc01f80ffc00

def z793 : W := mkw 0x87feaf500fcdb108 0x43ff57a807e6d884 0x7ffffffc0fffff8f 0xbffffffe07ffffc7

def z794 : W := mkw 0x47fff7fb6f800240 0x23fffbfdb7c00120 0xbfffffffffe007f1 0xdffffffffff003f8

def z795 : W := mkw 0xa7fea7505f8f23c8 0xd3ff53a82fc791e4 0x118c06007c0e0380 0x88c603003e0701c0

def z796 : W := mkw 0x10a48240b5162d8a 0x085241205a8b16c5 0x7f8c0603fd1e3f8f 0xbfc60301fe8f1fc7

def z797 : W := mkw 0x840ea80005cdb000 0x4207540002e6d800 0x040ff80001fff800 0x0207fc0000fffc00

def z798 : W := mkw 0x87fead100fcdb000 0x43ff568807e6d800 0x3dfff99c0ffff800 0x1efffcce07fffc00

def z799 : W := mkw 0x10a0024095162d8a 0x085001204a8b16c5 0x7fac0663fd1e3f8f 0xbfd60331fe8f1fc7

def z800 : W := mkw 0x47fff7fb65042108 0x23fffbfdb2821084 0x7ffffffffd1e3f8f 0xbffffffffe8f1fc7

def z801 : W := mkw 0x10a4c261b5162d8a 0x08526130da8b16c5 0x5b8c0663fd1e3f8f 0xadc60331fe8f1fc7

def z802 : W := mkw 0x47ffb59a40000000 0x23ffdacd20000000 0x37ffff9ff0000000 0x1bffffcff8000000

def z803 : W := mkw 0x0000482580709c26 0x00002412c0384e13 0xee73f9ff83f1fc7f 0x7739fcffc1f8fe3f

def z804 : W := mkw 0x9c0ff8abb05ffc92 0x4e07fc55d82ffe49 0x040ff803f01ff800 0x0207fc01f80ffc00

def z805 : W := mkw 0x280008049a7bd6f4 0x140004024d3deb7a 0x880000000effc7f1 0xc4000000077fe3f8

def z806 : W := mkw 0x080158af8070dc36 0x0400ac57c0386e1b 0xc473f9ff83f1f87e 0x6239fcffc1f8fc3f

def z807 : W := mkw 0xc6b4fa7d25e4b12c 0xe35a7d3e92f25896 0x4030f87c01e0380e 0x20187c3e00f01c07

def z808 : W := mkw 0x855a28000ac99000 0x42ad14000564c800 0x3dfff8000ffff800 0x1efffc0007fffc00

def z809 : W := mkw 0x440ff0ab60000000 0x2207f855b0000000 0x045ff99ff0000000 0x022ffccff8000000

def z810 : W := mkw 0x03f007540020036c 0x81f803aa001001b6 0xfbf007fc03e007ff 0xfdf803fe01f003ff

def z811 : W := mkw 0x10a4c2613506298a 0x085261309a8314c5 0x77acc663fd0e3b8e 0xbbd66331fe871dc7

def z812 : W := mkw 0x05fff2eb20000000 0x02fff97590000000 0x37fffffff0000000 0x1bfffffff8000000

def z813 : W := mkw 0x85fea8000fcdb000 0x42ff540007e6d800 0x15dff8000efff800 0x0aeffc00077ffc00

def z814 : W := mkw 0x461ff0bb60000000 0x230ff85db0000000 0x041ff81ff0000000 0x020ffc0ff8000000

def z815 : W := mkw 0x01f005040fa00264 0x00f8028207d00132 0xfbf007fc0fe007ff 0xfdf803fe07f003ff

def z816 : W := mkw 0x23fa07544fa9036c 0x91fd03aa27d481b6 0xfbf007fc0fe007ff 0xfdf803fe07f003ff

def z817 : W := mkw 0x10a4c261b5162d8a 0x08526130da8b16c5 0x7ffcc663fffe3f8f 0xbffe6331ffff1fc7

def z818 : W := mkw 0x85fea800004db000 0x42ff54000026d800 0x3dfff80003fff800 0x1efffc0001fffc00

def z819 : W := mkw 0x014b05824a090240 0x00a582c125048120 0xbfcf0783fe1fc7f1 0xdfe783c1ff0fe3f8

def z820 : W := mkw 0x03f007540fa0036c 0x81f803aa07d001b6 0xfff0c7fc0ff03fff 0xfff863fe07f81fff

def z821 : W := mkw 0xa55b2582da9b46d0 0x52ad92c16d4da368 0xbfcf0783fe1fc7f1 0xdfe783c1ff0fe3f8

def z822 : W := mkw 0x01ee88000f4db000 0x00f7440007a6d800 0x3dfff8000ffff800 0x1efffc0007fffc00

def z823 : W := mkw 0x03f007540520012c 0x01f803aa02900096 0xfbf007fc0fe007ff 0xfdf803fe07f003ff

def z824 : W := mkw 0x035007540fa0036c 0x81a803aa07d001b6 0xca5007fc0fe007ff 0xe52803fe07f003ff

def z825 : W := mkw 0x034007540a20036c 0x81a003aa051001b6 0xfbf007fc0fe007ff 0xfdf803fe07f003ff

def z826 : W := mkw 0x200b0582d01b46d0 0x100582c1680da368 0xbf8f0783fc1fc7f1 0xdfc783c1fe0fe3f8

def z827 : W := mkw 0x214b158ada1b46d0 0x10a58ac56d0da368 0xbfdf3f9ffe1fc7f1 0xdfef9fcfff0fe3f8

def z828 : W := mkw 0x10a4c261b5162d8a 0x08526130da8b16c5 0x7fefc663ff1fff8f 0xbff7e331ff8fffc7

def z829 : W := mkw 0x47fff5bb60000000 0x23fffaddb0000000 0x35fff99ff0000000 0x1afffccff8000000

def z830 : W := mkw 0x02b002540fa0036c 0x8158012a07d001b6 0xea7001fc0fe007ff 0xf53800fe07f003ff

def z831 : W := mkw 0x4605f7fb60000000 0x2302fbfdb0000000 0x0200fffff0000000 0x01007ffff8000000

def z832 : W := mkw 0x000108868070d434 0x0000844340386a1a 0xee73f9ff83f1fc7f 0x7739fcffc1f8fe3f

def z833 : W := mkw 0x03f487542fa0036c 0x81fa43aa17d001b6 0xfbfc07fc7fe007ff 0xfdfe03fe3ff003ff

def z834 : W := mkw 0x47fea7546fa0036c 0xa3ff53aa37d001b6 0xfffffffc7fe007ff 0xfffffffe3ff003ff

def z835 : W := mkw 0x280158abd052dc92 0x1400ac55e8296e49 0x0403f803f011f800 0x0201fc01f808fc00

def z836 : W := mkw 0x85feaa400fcdb108 0x42ff552007e6d884 0x3dfffe000ffffb80 0x9effff0007fffdc0

def z837 : W := mkw 0x85fea8000acdb000 0x42ff54000566d800 0x35fff80002fff800 0x1afffc00017ffc00

def z838 : W := mkw 0x43f007546fa0036c 0xa1f803aa37d001b6 0xfbf007fc7fe007ff 0xfdf803fe3ff003ff

def z839 : W := mkw 0x000000040fa0036c 0x8000000207d001b6 0xca0001fc0fe007ff 0xe50000fe07f003ff

def z840 : W := mkw 0x03fe87540fad236c 0x81ff43aa07d691b6 0xffffc7fc0fffffff 0xffffe3fe07ffffff

def z841 : W := mkw 0x47f4a7542fa0036c 0xa3fa53aa17d001b6 0xfbf007fc0fe007ff 0xfdf803fe07f003ff

def z842 : W := mkw 0x461177fb60000000 0x2308bbfdb0000000 0x02103ffff0000000 0x01081ffff8000000

def z843 : W := mkw 0x47fff7fb60000000 0x23fffbfdb0000000 0x7ffffffff100040f 0x3ffffffff8800207

def z844 : W := mkw 0x84bea8000fcdb000 0x425f540007e6d800 0x0c3ff8000ffff800 0x061ffc0007fffc00

def z845 : W := mkw 0x84aea8000fcdb000 0x4257540007e6d800 0x3daff8000ffff800 0x1ed7fc0007fffc00

def z846 : W := mkw 0x85fea8000fcdb240 0x42ff540007e6d920 0xbdfff8000ffffff1 0xdefffc0007fffff8

def z847 : W := mkw 0x214b05825a0b42d0 0x10a582c12d05a168 0xb7cf0783fe0fc3f0 0xdbe783c1ff07e1f8

def z848 : W := mkw 0x420157fb60000000 0x2100abfdb0000000 0x02533ffff0000000 0x01299ffff8000000

def z849 : W := mkw 0x460ff5bb60000000 0x2307faddb0000000 0x040ff99ff0000000 0x0207fccff8000000

def z850 : W := mkw 0x85fead000fcdb000 0x42ff568007e6d800 0x3fffff800ffff800 0x1fffffc007fffc00

def z851 : W := mkw 0x87fa27540fa9036c 0xc3fd13aa07d481b6 0xfbf007fc0fe007ff 0xfdf803fe07f003ff

def z852 : W := mkw 0x47fff7fb6f800108 0x23fffbfdb7c00084 0x7fffffffffe0078f 0xbffffffffff003c7

def z853 : W := mkw 0x6a0157fff0324ef6 0x3500abfff819277b 0xc20007fff00007ff 0xe10003fff80003ff

def z854 : W := mkw 0x000152eb20000000 0x0000a97590000000 0x2673fffff0000000 0x1339fffff8000000

def z855 : W := mkw 0x214b0582da1b46d0 0x10a582c16d0da368 0xbfff0783ffffc7f1 0xdfff83c1ffffe3f8

def z856 : W := mkw 0x54a4f269b5162d8a 0x2a527934da8b16c5 0x7facfe63fd1e3f8f 0xbfd67f31fe8f1fc7

def z857 : W := mkw 0x434b57fb60000000 0x21a5abfdb0000000 0x37fffffff0000000 0x1bfffffff8000000

def z858 : W := mkw 0x20010582da1b46d0 0x100082c16d0da368 0xbf8c0783fe1fc7f1 0xdfc603c1ff0fe3f8

def z859 : W := mkw 0x03f487540fa4236c 0x81fa43aa07d211b6 0xfbfc07fc0fee07ff 0xfdfe03fe07f703ff

def z860 : W := mkw 0x47fff7fb60000348 0xa3fffbfdb00001a4 0x37fffffff0000380 0x9bfffffff80001c0

def z861 : W := mkw 0x47fff7fb6a000240 0x23fffbfdb5000120 0xb7fffffff2000070 0x5bfffffff9000038

def z862 : W := mkw 0x57fff7fb60042802 0x2bfffbfdb0021401 0x37fffffff0003800 0x1bfffffff8001c00

def z863 : W := mkw 0x180008049ff6fffe 0x8c0004024ffb7fff 0xc80000000fffffff 0xe400000007ffffff

def z864 : W := mkw 0x080158af0060d836 0x0400ac5780306c1b 0xea73f9fc03e1fc7f 0x7539fcfe01f0fe3f

def z865 : W := mkw 0x85fea8000fcdb000 0x42ff540007e6d800 0x3ffffe03fffff800 0x1fffff01fffffc00

def z866 : W := mkw 0x2a0157ffd0324ffe 0x9500abffe81927ff 0xc20007fff00007ff 0xe10003fff80003ff

def z867 : W := mkw 0x00a4d26920000000 0x0052693490000000 0x37bcfe7ff0000000 0x1bde7f3ff8000000

def z868 : W := mkw 0x47fff7fb6a090000 0x23fffbfdb5048000 0x37fffffffc0e0000 0x1bfffffffe070000

def z869 : W := mkw 0x47fff7fb6a000240 0x23fffbfdb5000120 0x37fffffffc000380 0x9bfffffffe0001c0

def z870 : W := mkw 0x85fea80005cdb000 0x42ff540002e6d800 0x35fff80001fff800 0x1afffc0000fffc00

def z871 : W := mkw 0x10b4c261b5962d8a 0x085a6130dacb16c5 0x7fbcc663fdfe3f8f 0xbfde6331feff1fc7

def z872 : W := mkw 0x380157eff0324ffe 0x1c00abf7f81927ff 0xc20007fff00007ff 0xe10003fff80003ff

def z873 : W := mkw 0x47fff7fb60000000 0x23fffbfdb0000000 0x13bcfffff0000000 0x09de7ffff8000000

def z874 : W := mkw 0x280158ab905bdc92 0x1400ac55c82dee49 0x0403f803801ff800 0x0201fc01c00ffc00

def z875 : W := mkw 0x67fff7fb6a094250 0x33fffbfdb504a128 0xbffffffffe01c7f1 0xdfffffffff00e3f8

def z876 : W := mkw 0xc7fff7fb6f8d2000 0x63fffbfdb7c69000 0x3ffffffffd1e3800 0x1ffffffffe8f1c00

def z877 : W := mkw 0x47fff7fb60090000 0x23fffbfdb0048000 0x37fffffff01fc000 0x1bfffffff80fe000

def z878 : W := mkw 0x0000000090124490 0x0000000048092248 0xbf8c0603fe1fc7f1 0xdfc60301ff0fe3f8

def z879 : W := mkw 0x47ffb7da60000000 0x23ffdbed30000000 0x37df3f9ff0000000 0x1bef9fcff8000000

def z880 : W := mkw 0x46b4f27920000000 0x235a793c90000000 0x043cf87ff0000000 0x021e7c3ff8000000

def z881 : W := mkw 0x00a0426195120d8a 0x00502130ca8906c5 0x7facc663fd1e3f8f 0xbfd66331fe8f1fc7

def z882 : W := mkw 0x1004c021b5162d8a 0x08026010da8b16c5 0x7f8cc603fd1e3f8f 0xbfc66301fe8f1fc7

def z883 : W := mkw 0x03fa07544fa0036c 0x81fd03aa27d001b6 0xfbfc07fc7fe007ff 0xfdfe03fe3ff003ff

def z884 : W := mkw 0x900008049fffbfee 0xc80004024fffdff7 0xc80000000fffffff 0xe400000007ffffff

def z885 : W := mkw 0x03f007540a200264 0x01f803aa05100132 0xfbf007fc0fe007ff 0xfdf803fe07f003ff

def z886 : W := mkw 0x05fff5ab40000000 0x02fffad5a0000000 0x37fffffff0000000 0x1bfffffff8000000

def z887 : W := mkw 0x000008000544b000 0x0000040002a25800 0x2c73f8000ffff800 0x1639fc0007fffc00

def z888 : W := mkw 0x87feaa500fcdb000 0x43ff552807e6d800 0x3dfff87c0ffff800 0x1efffc3e07fffc00

def z889 : W := mkw 0x03f007540aa0036c 0x81f803aa055001b6 0xf3f007fc02e007ff 0xf9f803fe017003ff

def z890 : W := mkw 0x47fff7fb65000108 0x23fffbfdb2800084 0x77fffffff100000e 0x3bfffffff8800007

def z891 : W := mkw 0x46b5f7fb60000000 0x235afbfdb0000000 0x37bcfffff0000000 0x1bde7ffff8000000

def z892 : W := mkw 0x03f487540fa0036c 0x81fa43aa07d001b6 0xfffcc7fc0fe007ff 0xfffe63fe07f003ff

def z893 : W := mkw 0x0801188e0060d034 0x04008c470030681a 0xee73f9fc03f1fc7f 0x7739fcfe01f8fe3f

def z894 : W := mkw 0xc7fff7fb6f8d2348 0xe3fffbfdb7c691a4 0x37fffffffc0e0380 0x9bfffffffe0701c0

def z895 : W := mkw 0x42a5d7fb60000000 0x2152ebfdb0000000 0x37fffffff0000000 0x1bfffffff8000000

def z896 : W := mkw 0x0000000400200024 0x0000000200100012 0xfbf007fc0fe007ff 0xfdf803fe07f003ff

def z897 : W := mkw 0x02b0025405a0012c 0x8158012a02d00096 0xfbf007fc0fe007ff 0xfdf803fe07f003ff

def z898 : W := mkw 0xad5b3d8e4ae9d274 0x56ad9ec72574e93a 0x8053399c02e1c070 0x40299cce0170e038

def z899 : W := mkw 0x10a4c261b5162d8a 0x08526130da8b16c5 0x7ffffe63fd1e3f8f 0xbfffff31fe8f1fc7

def z900 : W := mkw 0xa75b2d964ae9d274 0xd3ad96cb2574e93a 0x8053399c02e1c070 0x40299cce0170e038

def z901 : W := mkw 0x94b4e261b5962d8a 0x4a5a7130dacb16c5 0x7facc663fd1e3f8f 0xbfd66331fe8f1fc7

def z902 : W := mkw 0x080008049072dcb6 0x0400040248396e5b 0xc80000000fffffff 0xe400000007ffffff

def z903 : W := mkw 0x180008049072ddbe 0x0c00040248396edf 0xc800000003f1ffff 0xe400000001f8ffff

def z904 : W := mkw 0x460ff7fb60000000 0x2307fbfdb0000000 0x267ffffff0000000 0x133ffffff8000000

def z905 : W := mkw 0x47fff7fb60000000 0x23fffbfdb0000000 0x047ff9fff0000000 0x023ffcfff8000000

def z906 : W := mkw 0xc7fff7fb6f8d2000 0x63fffbfdb7c69000 0x3ffffffffe1fc000 0x1fffffffff0fe000

def z907 : W := mkw 0x47fef27920000000 0x23ff793c90000000 0x37fffe7ff0000000 0x1bffff3ff8000000

def z908 : W := mkw 0x214b0582da1b46d0 0x10a582c16d0da368 0xffef07e3ff1fc7ff 0xfff783f1ff8fe3ff

def z909 : W := mkw 0x855ea8000fcdb000 0x42af540007e6d800 0x0c5ff8000ffff800 0x062ffc0007fffc00

def z910 : W := mkw 0x000002440020012c 0x0000012200100096 0xea7007fc03e007ff 0xf53803fe01f003ff

def z911 : W := mkw 0x854ea8000fcdb000 0x42a7540007e6d800 0x3dcff8000ffff800 0x1ee7fc0007fffc00

def z912 : W := mkw 0xc7fff7fb600d2000 0x63fffbfdb0069000 0x37fffffff00e0000 0x1bfffffff8070000

def z913 : W := mkw 0x46bff7fb60000000 0x235ffbfdb0000000 0x063ffffff0000000 0x031ffffff8000000

def z914 : W := mkw 0x67fff7fb6a090240 0x33fffbfdb5048120 0x37fffffff0000000 0x1bfffffff8000000

def z915 : W := mkw 0x47fff7fb60000000 0x23fffbfdb0000000 0x15bffe7ff0000000 0x0adfff3ff8000000

def z916 : W := mkw 0x03fb57fb40000000 0x01fdabfda0000000 0x37fffffff0000000 0x1bfffffff8000000

def z917 : W := mkw 0x47fff7fb60000000 0x23fffbfdb0000000 0x3ffffffff1103800 0x1ffffffff8881c00

def z918 : W := mkw 0x87fea7540fad236c 0xc3ff53aa07d691b6 0xffff07fc0fffc7ff 0xffff83fe07ffe3ff

def z919 : W := mkw 0x52a4d279b5162d8a 0x2952693cda8b16c5 0x7facc67ffd1e3f8f 0xbfd6633ffe8f1fc7

def z920 : W := mkw 0x85fea8000fcdb348 0xc2ff540007e6d9a4 0x3dfff8000ffffb80 0x9efffc0007fffdc0

def z921 : W := mkw 0x014b00829a1b4490 0x00a580414d0da248 0xbfcf0783fe1fc7f1 0xdfe783c1ff0fe3f8

def z922 : W := mkw 0x02b0075405a0036c 0x815803aa02d001b6 0xea7007fc03e007ff 0xf53803fe01f003ff

def z923 : W := mkw 0x57fff7fb6504290a 0x2bfffbfdb2821485 0x7ffffffffd003f8f 0xbffffffffe801fc7

def z924 : W := mkw 0x841ea80000cdb000 0x420f54000066d800 0x041ff80000fff800 0x020ffc00007ffc00

def z925 : W := mkw 0x07fea7540fa4236c 0x83ff53aa07d211b6 0xfffffffc0ffe3fff 0xfffffffe07ff1fff

def z926 : W := mkw 0x235b0592da1b46d0 0x11ad82c96d0da368 0xbfdf079ffe1fc7f1 0xdfef83cfff0fe3f8

def z927 : W := mkw 0x020007540020036c 0x810003aa001001b6 0xc23007fc01e007ff 0xe11803fe00f003ff

def z928 : W := mkw 0x214b0582da1b46d0 0x10a582c16d0da368 0x9b8c0783fe1fc7f1 0xcdc603c1ff0fe3f8

def z929 : W := mkw 0x07fea7540fa9036c 0x83ff53aa07d481b6 0xfffffffc0fffc7ff 0xfffffffe07ffe3ff

def z930 : W := mkw 0x1004c021b0162c82 0x08026010d80b1641 0x7facc663fd1e3f8f 0xbfd66331fe8f1fc7

def z931 : W := mkw 0x01e007440f20036c 0x00f003a2079001b6 0xfbf007fc0fe007ff 0xfdf803fe07f003ff

def z932 : W := mkw 0x840ea800004db000 0x420754000026d800 0x043ff80001fff800 0x021ffc0000fffc00

def z933 : W := mkw 0x0000000090120c82 0x0000000048090641 0x7f8c0603fd1e3f8f 0xbfc60301fe8f1fc7

def z934 : W := mkw 0x85fead000fcdb240 0x42ff568007e6d920 0xbdfff9800ffff870 0x5efffcc007fffc38

def z935 : W := mkw 0x200b0082da1b46d0 0x100580416d0da368 0xbf8f0603fe1fc7f1 0xdfc78301ff0fe3f8

def z936 : W := mkw 0x855ea8000acdb000 0x42af54000566d800 0x2c7ff80003fff800 0x163ffc0001fffc00

def z937 : W := mkw 0x87feaa500fcdb108 0xc3ff552807e6d884 0x3dfff8000ffff800 0x1efffc0007fffc00

def z938 : W := mkw 0x47f4f77920000000 0x23fa7bbc90000000 0x37fcfffff0000000 0x1bfe7ffff8000000

def z939 : W := mkw 0x200100829a1b46d0 0x100080414d0da368 0xbfcf0783fe1fc7f1 0xdfe783c1ff0fe3f8

def z940 : W := mkw 0x080158af9072dcb6 0x0400ac57c8396e5b 0xee73f9ff8fffffff 0xf739fcffc7ffffff

def z941 : W := mkw 0x020007540fa0036c 0x810003aa07d001b6 0xea7007fc0fe007ff 0xf53803fe07f003ff

def z942 : W := mkw 0x03f007540fa0036c 0x81f803aa07d001b6 0xc87001fc0fe007ff 0xe43800fe07f003ff

def z943 : W := mkw 0x080158af0060d836 0x0400ac5780306c1b 0xe673f9ff83e1f87e 0x7339fcffc1f0fc3f

def z944 : W := mkw 0x080158af8070dc36 0x0400ac57c0386e1b 0xfffff9ff8ffffc7f 0x7ffffcffc7fffe3f

def z945 : W := mkw 0x5c0ff8abf056fc92 0x2e07fc55f82b7e49 0x040ff803f01ff800 0x0207fc01f80ffc00

def z946 : W := mkw 0x47fb77fb60000000 0x23fdbbfdb0000000 0x33f33ffff0000000 0x19f99ffff8000000

def z947 : W := mkw 0x03fa07540fa9036c 0x81fd03aa07d481b6 0xfbfc07fc0fee07ff 0xfdfe03fe07f703ff

def z948 : W := mkw 0x01fa08000fc99000 0x00fd040007e4c800 0x3dfff8000ffff800 0x1efffc0007fffc00

def z949 : W := mkw 0x255b2582da1b46d0 0x12ad92c16d0da368 0xbfdf3f83fe1fc7f1 0xdfef9fc1ff0fe3f8

def z950 : W := mkw 0x080158af8070dc36 0x0400ac57c0386e1b 0xfff3ffff8ff1ffff 0xfff9ffffc7f8ffff

def z951 : W := mkw 0x12b4c271b5962d8a 0x895a6138dacb16c5 0x7facc663fd1e3f8f 0xbfd66331fe8f1fc7

def z952 : W := mkw 0x475ff7fb60000000 0x23affbfdb0000000 0x065ffffff0000000 0x032ffffff8000000

def z953 : W := mkw 0x47fff7fb60000000 0x23fffbfdb0000000 0x3ffffffffc1e0000 0x1ffffffffe0f0000

def z954 : W := mkw 0x0210075400a0036c 0x810803aa005001b6 0xc21007fc00e007ff 0xe10803fe007003ff

def z955 : W := mkw 0x10a4c261b5162d8a 0x08526130da8b16c5 0x578cc663fc1e3f8f 0xabc66331fe0f1fc7

def z956 : W := mkw 0x47fff7fb6a090000 0x23fffbfdb5048000 0x37fffffff201c000 0x1bfffffff900e000

def z957 : W := mkw 0x83f007540fad236c 0xc1f803aa07d691b6 0xfbf007fc0fee07ff 0xfdf803fe07f703ff

def z958 : W := mkw 0x1ab4da7d25e4b92e 0x8d5a6d3e92f25c97 0x4030f87c01e0380e 0x20187c3e00f01c07

def z959 : W := mkw 0xc7feaf506fcdb000 0x63ff57a837e6d800 0x3ffffffc7ffff800 0x1ffffffe3ffffc00

def z960 : W := mkw 0x214b0582da1b46d0 0x10a582c16d0da368 0x93cf0783fe0fc7f1 0xc9e783c1ff07e3f8

def z961 : W := mkw 0x18a4ca652564b92e 0x0c52653292b25c97 0x4020c06001e0380e 0x2010603000f01c07

def z962 : W := mkw 0x00a4c261b0120c82 0x00526130d8090641 0x7facc663fd1e3f8f 0xbfd66331fe8f1fc7

def z963 : W := mkw 0x85fea8000fcdb000 0x42ff540007e6d800 0x0873f8000ffff800 0x0439fc0007fffc00

def z964 : W := mkw 0x020007540aa0036c 0x810003aa055001b6 0xc20007fc02e007ff 0xe10003fe017003ff

def z965 : W := mkw 0x035007540aa0036c 0x81a803aa055001b6 0xfbd007fc0ee007ff 0xfde803fe077003ff

def z966 : W := mkw 0x02b007540fa0036c 0x815803aa07d001b6 0xca3007fc0fe007ff 0xe51803fe07f003ff

def z967 : W := mkw 0x03f0075405a0036c 0x81f803aa02d001b6 0xf3f007fc01e007ff 0xf9f803fe00f003ff

def z968 : W := mkw 0x440ff0ab60000000 0x2207f855b0000000 0x043ff87ff0000000 0x021ffc3ff8000000

def z969 : W := mkw 0x57fff7fb6000090a 0x2bfffbfdb0000485 0x77fffffff000000e 0x3bfffffff8000007

def z970 : W := mkw 0x46bff2fb60000000 0x235ff97db0000000 0x267ff9fff0000000 0x133ffcfff8000000

def z971 : W := mkw 0x84bea80005cdb000 0x425f540002e6d800 0x2c7ff80003fff800 0x163ffc0001fffc00

def z972 : W := mkw 0x44aff2eb60000000 0x2257f975b0000000 0x37fffffff0000000 0x1bfffffff8000000

def z973 : W := mkw 0x47fff2fb60000000 0x23fff97db0000000 0x35fff87ff0000000 0x1afffc3ff8000000

def z974 : W := mkw 0x420157fb60000000 0x2100abfdb0000000 0x0230fffff0000000 0x01187ffff8000000

def z975 : W := mkw 0x214b0582da1b46d0 0x10a582c16d0da368 0xbfff07fffe1fc7f1 0xdfff83ffff0fe3f8

def z976 : W := mkw 0x214b0582da1b46d0 0x10a582c16d0da368 0x9d8f0603fe1fc7f1 0xcec78301ff0fe3f8

def z977 : W := mkw 0x814a08000fcdb000 0x40a5040007e6d800 0x3dfff8000ffff800 0x1efffc0007fffc00

def z978 : W := mkw 0x280150afd0324cb6 0x1400a857e819265b 0xc20001fff000047f 0x610000fff800023f

def z979 : W := mkw 0x80000800004db000 0x400004000026d800 0x2c73f80003fff800 0x1639fc0001fffc00

def z980 : W := mkw 0x03fa07540fa0036c 0x81fd03aa07d001b6 0xffff07fc0fe007ff 0xffff83fe07f003ff

def z981 : W := mkw 0x000000040a200264 0x0000000205100132 0xea7001fc0fe007ff 0xf53800fe07f003ff

def z982 : W := mkw 0x46bff2fb60000000 0x235ff97db0000000 0x37bffe7ff0000000 0x1bdfff3ff8000000

def z983 : W := mkw 0x0000080000409000 0x0000040000204800 0x3dfff8000ffff800 0x1efffc0007fffc00

def z984 : W := mkw 0x47fff7fb65800108 0xa3fffbfdb2c00084 0x37fffffff0000000 0x1bfffffff8000000

def z985 : W := mkw 0x03f007540fa0036c 0x81f803aa07d001b6 0xfffc07fc0ffe07ff 0xfffe03fe07ff03ff

def z986 : W := mkw 0x85feaa402fcdb000 0x42ff552017e6d800 0x3dfffe007ffff800 0x1effff003ffffc00

def z987 : W := mkw 0xc7feaa502fcdb000 0x63ff552817e6d800 0x3dfff8000ffff800 0x1efffc0007fffc00

def z988 : W := mkw 0x47fff7fb6f800000 0x23fffbfdb7c00000 0x37fffffffc000000 0x1bfffffffe000000

def z989 : W := mkw 0x85fea8000fcdb108 0x42ff540007e6d884 0x7dfff8000fffff8f 0xbefffc0007ffffc7

def z990 : W := mkw 0x020007540020036c 0x810003aa001001b6 0xca0007fc03e007ff 0xe50003fe01f003ff

def z991 : W := mkw 0x47fff7fb65000000 0x23fffbfdb2800000 0x3ffffffffd000000 0x1ffffffffe800000

def z992 : W := mkw 0x85fea8000fcdb000 0x42ff540007e6d800 0x1d8ff8000ffff800 0x0ec7fc0007fffc00

def z993 : W := mkw 0x1000402195162d8a 0x08002010ca8b16c5 0x7facc663fd1e3f8f 0xbfd66331fe8f1fc7

def z994 : W := mkw 0x840ea800004db000 0x420754000026d800 0x045ff80002fff800 0x022ffc00017ffc00

def z995 : W := mkw 0x57fff7fb65042108 0x2bfffbfdb2821084 0x37fffffff0000000 0x1bfffffff8000000

def z996 : W := mkw 0x47fff7fb60000108 0x23fffbfdb0000084 0x77fffffff000078f 0xbbfffffff80003c7

def z997 : W := mkw 0x07ffa7d240000000 0x03ffd3e920000000 0x37fffffff0000000 0x1bfffffff8000000

def z998 : W := mkw 0x05fea8000544b000 0x02ff540002a25800 0x3dfff8000ffff800 0x1efffc0007fffc00

def z999 : W := mkw 0x85fea8000fcdb000 0x42ff540007e6d800 0x3ffff9fc0ffff800 0x1ffffcfe07fffc00

def z1000 : W := mkw 0x00a002440fa0036c 0x8050012207d001b6 0xfbf007fc0fe007ff 0xfdf803fe07f003ff

def z1001 : W := mkw 0x46aff7fb60000000 0x2357fbfdb0000000 0x37affffff0000000 0x1bd7fffff8000000

def z1002 : W := mkw 0xac0ff8abd05ffc92 0x5607fc55e82ffe49 0x040ff803f01ff800 0x0207fc01f80ffc00

def z1003 : W := mkw 0x000000040020036c 0x80000002001001b6 0xea7001fc03e007ff 0xf53800fe01f003ff

def z1004 : W := mkw 0x03f007540fa0036c 0x81f803aa07d001b6 0xfff3fffc0fe007ff 0xfff9fffe07f003ff

def z1005 : W := mkw 0x10a4c261b5162d8a 0x08526130da8b16c5 0x53acc663fd0e3f8f 0xa9d66331fe871fc7

def z1006 : W := mkw 0x43f157fb60000000 0x21f8abfdb0000000 0x37f3fffff0000000 0x1bf9fffff8000000

def z1007 : W := mkw 0xc7fff7fb6f8d2000 0x63fffbfdb7c69000 0x3fffffffffee0000 0x1ffffffffff70000

def z1008 : W := mkw 0x035007540aa0036c 0x81a803aa055001b6 0xea7007fc03e007ff 0xf53803fe01f003ff

def z1009 : W := mkw 0x47fff7fb6f842000 0x23fffbfdb7c21000 0x3ffffffffffe3800 0x1fffffffffff1c00

def z1010 : W := mkw 0x5eb4fa7d2564b92e 0x2f5a7d3e92b25c97 0x4030f87c01e0380e 0x20187c3e00f01c07

def z1011 : W := mkw 0x475ff5bb60000000 0x23affaddb0000000 0x267ff9fff0000000 0x133ffcfff8000000

def z1012 : W := mkw 0x47fff7fb6a090240 0x23fffbfdb5048120 0xbffffffffe1fc7f1 0xdfffffffff0fe3f8

def z1013 : W := mkw 0x46b4f27920000000 0x235a793c90000000 0x0230fe7ff0000000 0x01187f3ff8000000

def z1014 : W := mkw 0x280150af90324ef6 0x1400a857c819277b 0xc20001ff800007ff 0xe10000ffc00003ff

def z1015 : W := mkw 0x454ff5ab60000000 0x22a7fad5b0000000 0x37fffffff0000000 0x1bfffffff8000000

def z1016 : W := mkw 0x035005140fa0036c 0x81a8028a07d001b6 0xea7001fc0fe007ff 0xf53800fe07f003ff

def z1017 : W := mkw 0x47fff7fb6a000000 0x23fffbfdb5000000 0x3ffffffffe000000 0x1fffffffff000000

def z1018 : W := mkw 0x87fea7540fad236c 0xc3ff53aa07d691b6 0xfffffffc0fee07ff 0xfffffffe07f703ff

def z1019 : W := mkw 0x97fea7503f8f23c8 0xcbff53a81fc791e4 0x118c06007c0e0380 0x88c603003e0701c0

def z1020 : W := mkw 0x46b5f2fb20000000 0x235af97d90000000 0x37fffffff0000000 0x1bfffffff8000000

def z1021 : W := mkw 0x000000040520012c 0x0000000202900096 0xea7001fc0fe007ff 0xf53800fe07f003ff

def z1022 : W := mkw 0x080158af0060d836 0x0400ac5780306c1b 0xec73f9fc03f1f87e 0x7639fcfe01f8fc3f

def z1023 : W := mkw 0x1004c261b0162d8a 0x08026130d80b16c5 0x7f8cc663fc1e3f8f 0xbfc66331fe0f1fc7

def z1024 : W := mkw 0x03f007540fa0036c 0x81f803aa07d001b6 0xfff307fc0ff1c7ff 0xfff983fe07f8e3ff

def z1025 : W := mkw 0x080150af90324cb6 0x0400a857c819265b 0xc20007fff00007ff 0xe10003fff80003ff

def z1026 : W := mkw 0x85fea8000fcdb000 0x42ff540007e6d800 0x047ff80003fff800 0x023ffc0001fffc00

def z1027 : W := mkw 0x214b0582da1b46d0 0x10a582c16d0da368 0xbfefc783ff1ffff1 0xdff7e3c1ff8ffff8

def z1028 : W := mkw 0x67fff7fb6a094250 0x33fffbfdb504a128 0xbffffffffe1fc070 0x5fffffffff0fe038

def z1029 : W := mkw 0x0200075405a0036c 0x810003aa02d001b6 0xc20007fc01e007ff 0xe10003fe00f003ff

def z1030 : W := mkw 0x85fead000fcdb240 0x42ff568007e6d920 0x3dfffe000ffffb80 0x9effff0007fffdc0

def z1031 : W := mkw 0x47fff7fb6f000348 0x23fffbfdb78001a4 0xffffffffff0007ff 0xffffffffff8003ff

def z1032 : W := mkw 0x215b0582da9b46d0 0x10ad82c16d4da368 0xbfdf0783feffc7f1 0xdfef83c1ff7fe3f8

def z1033 : W := mkw 0x280008049ffbdffe 0x940004024ffdefff 0xc80000000fffffff 0xe400000007ffffff

def z1034 : W := mkw 0x180150afb0324cb6 0x0c00a857d819265b 0xc20001fff000047f 0x610000fff800023f

def z1035 : W := mkw 0x855a28000fcdb000 0x42ad140007e6d800 0x2c73f8000ffff800 0x1639fc0007fffc00

def z1036 : W := mkw 0x85feaf400fcdb348 0x42ff57a007e6d9a4 0xffffffe00fffffff 0xfffffff007ffffff

def z1037 : W := mkw 0x475b359a40000000 0x23ad9acd20000000 0x045f399ff0000000 0x022f9ccff8000000

def z1038 : W := mkw 0xc5fea8006fcdb000 0x62ff540037e6d800 0x3dfff8007ffff800 0x1efffc003ffffc00

def z1039 : W := mkw 0x47fff7fb60000000 0x23fffbfdb0000000 0x178ffffff0000000 0x0bc7fffff8000000

def z1040 : W := mkw 0x80a488000fcdb000 0x4052440007e6d800 0x3dfff8000ffff800 0x1efffc0007fffc00

def z1041 : W := mkw 0x034007540fa0036c 0x81a003aa07d001b6 0xfbc007fc0fe007ff 0xfde003fe07f003ff

def z1042 : W := mkw 0x00a4c26125042108 0x0052613092821084 0x7facc663fd1e3f8f 0xbfd66331fe8f1fc7

def z1043 : W := mkw 0x85feaa400fcdb000 0x42ff552007e6d800 0x3ffffe600ffff800 0x1fffff3007fffc00

def z1044 : W := mkw 0x380008049f7ffffe 0x1c0004024fbfffff 0xc80000000fffffff 0xe400000007ffffff

def z1045 : W := mkw 0x080158af8070dc36 0x0400ac57c0386e1b 0xc873f9fc03f1fc7f 0x6439fcfe01f8fe3f

def z1046 : W := mkw 0x10a4c261b5162d8a 0x08526130da8b16c5 0x55acc663fd1e3b8e 0xaad66331fe8f1dc7

def z1047 : W := mkw 0x180158afb072dcb6 0x0c00ac57d8396e5b 0xee73f9fff3f1fc7f 0x7739fcfff9f8fe3f

def z1048 : W := mkw 0x020007540020036c 0x810003aa001001b6 0xc25007fc02e007ff 0xe12803fe017003ff

def z1049 : W := mkw 0x47fff7fb60000240 0x23fffbfdb0000120 0xb7fffffff00007f1 0xdbfffffff80003f8

def z1050 : W := mkw 0x0000050400200264 0x0000028200100132 0xea7007fc03e007ff 0xf53803fe01f003ff

def z1051 : W := mkw 0x214005009a1b46d0 0x10a002804d0da368 0xbfcc0783fe1fc7f1 0xdfe603c1ff0fe3f8

def z1052 : W := mkw 0x46b5f7fb60000000 0x235afbfdb0000000 0x2673fffff0000000 0x1339fffff8000000

def z1053 : W := mkw 0x460b77fb60000000 0x2305bbfdb0000000 0x02033ffff0000000 0x01019ffff8000000

def z1054 : W := mkw 0x87fea7540fad236c 0xc3ff53aa07d691b6 0xfffcc7fc0ffe3fff 0xfffe63fe07ff1fff

def z1055 : W := mkw 0x03f007540fa0036c 0x81f803aa07d001b6 0xdb8007fc0fe007ff 0xedc003fe07f003ff

def z1056 : W := mkw 0x67fff7fb60004250 0x33fffbfdb0002128 0xb7fffffff0000070 0x5bfffffff8000038

def z1057 : W := mkw 0x0005d0ab20000000 0x0002e85590000000 0x267ff9fff0000000 0x133ffcfff8000000

def z1058 : W := mkw 0x080158af8070dc36 0x0400ac57c0386e1b 0xc273f9ff83e1fc7f 0x6139fcffc1f0fe3f

def z1059 : W := mkw 0x10a4c261b5162d8a 0x08526130da8b16c5 0x7ffcc7fffd1e3f8f 0xbffe63fffe8f1fc7

def z1060 : W := mkw 0x84aea800054db000 0x4257540002a6d800 0x3dfff8000ffff800 0x1efffc0007fffc00

def z1061 : W := mkw 0x2b5b1d9e4ae9d274 0x95ad8ecf2574e93a 0x8053399c02e1c070 0x40299cce0170e038

def z1062 : W := mkw 0x05fea8000a499000 0x02ff54000524c800 0x3dfff8000ffff800 0x1efffc0007fffc00

def z1063 : W := mkw 0xc7fff7fb65842000 0x63fffbfdb2c21000 0x37fffffff0000000 0x1bfffffff8000000

def z1064 : W := mkw 0x294b0d864a69d274 0x14a586c32534e93a 0x8043018002e1c070 0x402180c00170e038

def z1065 : W := mkw 0x45fff0ab60000000 0x22fff855b0000000 0x37fff9fff0000000 0x1bfffcfff8000000

def z1066 : W := mkw 0x47fff7fb65800000 0x23fffbfdb2c00000 0x37fffffff1e00000 0x1bfffffff8f00000

def z1067 : W := mkw 0x46b5f2fb60000000 0x235af97db0000000 0x0030f87ff0000000 0x00187c3ff8000000

def z1068 : W := mkw 0x475b75bb40000000 0x23adbadda0000000 0x37fffffff0000000 0x1bfffffff8000000

def z1069 : W := mkw 0x0800582d00609826 0x04002c1680304c13 0xee73f9fc03f1fc7f 0x7739fcfe01f8fe3f

def z1070 : W := mkw 0x01f000040fa0036c 0x80f8000207d001b6 0xfbf001fc0fe007ff 0xfdf800fe07f003ff

def z1071 : W := mkw 0x10a4800095162d8a 0x085240004a8b16c5 0x7facc603fd1e3f8f 0xbfd66301fe8f1fc7

def z1072 : W := mkw 0x000008000a499000 0x000004000524c800 0x2c73f8000ffff800 0x1639fc0007fffc00

def z1073 : W := mkw 0x85fea8000fcdb000 0x42ff540007e6d800 0x7ffff8600ffffc0f 0x3ffffc3007fffe07

def z1074 : W := mkw 0x10a4c261b5166d9a 0x08526130da8b36cd 0xffacc663ff1fffff 0xffd66331ff8fffff

def z1075 : W := mkw 0x85fea8000fcdb000 0x42ff540007e6d800 0xbffff9800ffffc71 0x5ffffcc007fffe38

def z1076 : W := mkw 0x56b4f279b5162d8a 0x2b5a793cda8b16c5 0x4830f87c0d1e3f8f 0xa4187c3e068f1fc7

def z1077 : W := mkw 0x440ff0ab60000000 0x2207f855b0000000 0x060ff9fff0000000 0x0307fcfff8000000

def z1078 : W := mkw 0x03fa07540fa9036c 0x81fd03aa07d481b6 0xfbf307fc0fe1c7ff 0xfdf983fe07f0e3ff

def z1079 : W := mkw 0x675b359ada1b46d0 0x33ad9acd6d0da368 0x8853399c0e1fc7f1 0xc4299cce070fe3f8

def z1080 : W := mkw 0x460ff2fb60000000 0x2307f97db0000000 0x040ff87ff0000000 0x0207fc3ff8000000

def z1081 : W := mkw 0x01f002440fa0012c 0x00f8012207d00096 0xfbf007fc0fe007ff 0xfdf803fe07f003ff

def z1082 : W := mkw 0x014a05009a1b06c0 0x00a502804d0d8360 0xbfcf0783fe1fc7f1 0xdfe783c1ff0fe3f8

def z1083 : W := mkw 0x000488000044b000 0x0002440000225800 0x2c7ff80003fff800 0x163ffc0001fffc00

def z1084 : W := mkw 0xc7fea7546fad236c 0xe3ff53aa37d691b6 0xfbfc07fc7fee07ff 0xfdfe03fe3ff703ff

def z1085 : W := mkw 0x014105829a1246d0 0x00a082c14d092368 0xbfcf0783fe1fc7f1 0xdfe783c1ff0fe3f8

def z1086 : W := mkw 0x180008049576bdae 0x0c0004024abb5ed7 0x480000000dfe3f8f 0xa400000006ff1fc7

def z1087 : W := mkw 0x47fff7fb60000000 0x23fffbfdb0000000 0x3ffffffffc000781 0x9ffffffffe0003c0

def z1088 : W := mkw 0x180158ab9056fc92 0x0c00ac55c82b7e49 0x0403f803801ff800 0x0201fc01c00ffc00

def z1089 : W := mkw 0x03f007540fa4236c 0x81f803aa07d211b6 0xfbf007fc0ffe3fff 0xfdf803fe07ff1fff

def z1090 : W := mkw 0x47fff7fb60000000 0x23fffbfdb0000000 0x3ffffffff3e00000 0x1ffffffff9f00000

def z1091 : W := mkw 0x84bea80005cdb000 0x425f540002e6d800 0x3dbff8000dfff800 0x1edffc0006fffc00

def z1092 : W := mkw 0x47fff7fb60004010 0x23fffbfdb0002008 0xb7fffffff201c070 0x5bfffffff900e038

def z1093 : W := mkw 0x280158afd072dcb6 0x1400ac57e8396e5b 0xee73f9fff3f1fc7f 0x7739fcfff9f8fe3f

def z1094 : W := mkw 0x5a0157fff0324dbe 0x2d00abfff81926df 0xc20007fff00007ff 0xe10003fff80003ff

def z1095 : W := mkw 0x03f007540fa9036c 0x81f803aa07d481b6 0xfbf007fc0fffc7ff 0xfdf803fe07ffe3ff

def z1096 : W := mkw 0x84b4a8000fcdb000 0x425a540007e6d800 0x2c73f8000ffff800 0x1639fc0007fffc00

def z1097 : W := mkw 0x000155ab40000000 0x0000aad5a0000000 0x2673fffff0000000 0x1339fffff8000000

def z1098 : W := mkw 0x980008049ffffdbe 0x4c0004024ffffedf 0xc80000000fffffff 0xe400000007ffffff

def z1099 : W := mkw 0x03f007540fa0036c 0x81f803aa07d001b6 0xd3b007fc0de007ff 0xe9d803fe06f003ff

def z1100 : W := mkw 0x13f487542fa4236c 0x89fa43aa17d211b6 0xfbf007fc0fe007ff 0xfdf803fe07f003ff

def z1101 : W := mkw 0x28000804907bdcb6 0x14000402483dee5b 0xc800000003fffc7f 0x6400000001fffe3f

def z1102 : W := mkw 0x000b50ab40000000 0x0005a855a0000000 0x267ff9fff0000000 0x133ffcfff8000000

def z1103 : W := mkw 0x280008049072def6 0x1400040248396f7b 0xc800000003f1ffff 0xe400000001f8ffff

def z1104 : W := mkw 0x47fa27544fa0036c 0xa3fd13aa27d001b6 0xfbf007fc0fe007ff 0xfdf803fe07f003ff

def z1105 : W := mkw 0x03f487540fa4236c 0x81fa43aa07d211b6 0xfbf0c7fc0fe03fff 0xfdf863fe07f01fff

def z1106 : W := mkw 0x675b2592da1b46d0 0x33ad92c96d0da368 0xbfcf0783fe1fc7f1 0xdfe783c1ff0fe3f8

def z1107 : W := mkw 0x87feaf500fcdb348 0xc3ff57a807e6d9a4 0x7ffffe600fffff8f 0xbfffff3007ffffc7

def z1108 : W := mkw 0x080008048070dc36 0x0400040240386e1b 0xee73f9fc03f1fc7f 0x7739fcfe01f8fe3f

def z1109 : W := mkw 0x9cb4fa6d25e4b92e 0x4e5a7d3692f25c97 0x4030f87c01e0380e 0x20187c3e00f01c07

def z1110 : W := mkw 0x014b158a40000000 0x00a58ac520000000 0x37df3f9ff0000000 0x1bef9fcff8000000

def z1111 : W := mkw 0x87feaf500fcdb348 0xc3ff57a807e6d9a4 0xbfffff800ffffff1 0xdfffffc007fffff8

def z1112 : W := mkw 0x96b4ea7525e4b92e 0xcb5a753a92f25c97 0x4030f87c01e0380e 0x20187c3e00f01c07

def z1113 : W := mkw 0x87fead100fcdb240 0xc3ff568807e6d920 0x3dfff8000ffff800 0x1efffc0007fffc00

def z1114 : W := mkw 0x03f007540fa0036c 0x81f803aa07d001b6 0xd3d007fc0ee007ff 0xe9e803fe077003ff

def z1115 : W := mkw 0x47fff7fb6f800348 0xa3fffbfdb7c001a4 0xbffffffffe0007f1 0xdfffffffff0003f8

def z1116 : W := mkw 0x47fff7fb6a800240 0xa3fffbfdb5400120 0x37fffffff0000000 0x1bfffffff8000000

def z1117 : W := mkw 0x180158abb052dc92 0x0c00ac55d8296e49 0x0403f803f011f800 0x0201fc01f808fc00

def z1118 : W := mkw 0x47f5f7fb60000000 0x23fafbfdb0000000 0x33f0fffff0000000 0x19f87ffff8000000

def z1119 : W := mkw 0x47fff7fb65042000 0x23fffbfdb2821000 0x37fffffffc0e0000 0x1bfffffffe070000

def z1120 : W := mkw 0x6c0ff8abf05bdc92 0x3607fc55f82dee49 0x040ff803f01ff800 0x0207fc01f80ffc00

def z1121 : W := mkw 0x10004261b5162d8a 0x08002130da8b16c5 0x7f8c0663fd1e3f8f 0xbfc60331fe8f1fc7

def z1122 : W := mkw 0x475b77fb60000000 0x23adbbfdb0000000 0x2673fffff0000000 0x1339fffff8000000

def z1123 : W := mkw 0x47fff7fb6f800348 0xa3fffbfdb7c001a4 0x3fffffffffe00380 0x9ffffffffff001c0

def z1124 : W := mkw 0x214a00009a1b46d0 0x10a500004d0da368 0xbfcf0603fe1fc7f1 0xdfe78301ff0fe3f8

def z1125 : W := mkw 0x420157fb60000000 0x2100abfdb0000000 0x0603fffff0000000 0x0301fffff8000000

def z1126 : W := mkw 0x654b358ada1b46d0 0x32a59ac56d0da368 0xbfcf3f83fe1fc7f1 0xdfe79fc1ff0fe3f8

def z1127 : W := mkw 0x47fff7fb60000000 0x23fffbfdb0000000 0x3ffffffff211c000 0x1ffffffff908e000

def z1128 : W := mkw 0x800008000fcdb000 0x4000040007e6d800 0x0c03f8000ffff800 0x0601fc0007fffc00

def z1129 : W := mkw 0x855ea8000acdb000 0x42af54000566d800 0x3ddff8000efff800 0x1eeffc00077ffc00

def z1130 : W := mkw 0x00a4824095162588 0x005241204a8b12c4 0x7facc663fd1e3f8f 0xbfd66331fe8f1fc7

def z1131 : W := mkw 0x035005140aa00264 0x81a8028a05500132 0xfbf007fc0fe007ff 0xfdf803fe07f003ff

def z1132 : W := mkw 0x10a4c261b5162d8a 0x08526130da8b16c5 0x5d8cc603fd1e3f8f 0xaec66301fe8f1fc7

def z1133 : W := mkw 0x87feaf500fcdb348 0xc3ff57a807e6d9a4 0x3ffffffc0ffffb80 0x9ffffffe07fffdc0

def z1134 : W := mkw 0xc75b3d9e4ae99264 0xe3ad9ecf2574c932 0x8053399c02e1c070 0x40299cce0170e038

def z1135 : W := mkw 0x474ff7fb60000000 0x23a7fbfdb0000000 0x37cffffff0000000 0x1be7fffff8000000

def z1136 : W := mkw 0x47fff7fb65000108 0x23fffbfdb2800084 0x37fffffffc000380 0x9bfffffffe0001c0

def z1137 : W := mkw 0x56b4e271b5162d8a 0x2b5a7138da8b16c5 0x7facc663fd1e3f8f 0xbfd66331fe8f1fc7

def z1138 : W := mkw 0x854ea8000a4db000 0x42a754000526d800 0x3dfff8000ffff800 0x1efffc0007fffc00

def z1139 : W := mkw 0x47fff7fb6f890000 0x23fffbfdb7c48000 0x3fffffffffffc000 0x1fffffffffffe000

def z1140 : W := mkw 0x01efd7eb60000000 0x00f7ebf5b0000000 0x37fffffff0000000 0x1bfffffff8000000

def z1141 : W := mkw 0x214b0582da1b46d0 0x10a582c16d0da368 0x978f0783fc1fc7f1 0xcbc783c1fe0fe3f8

def z1142 : W := mkw 0x1a0157ffb0324ffe 0x8d00abffd81927ff 0xc20007fff00007ff 0xe10003fff80003ff

def z1143 : W := mkw 0xc7fea7506f8d2348 0xe3ff53a837c691a4 0x118c06007c0e0380 0x88c603003e0701c0

def z1144 : W := mkw 0x47fff7fb60000000 0x23fffbfdb0000000 0x0273fffff0000000 0x0139fffff8000000

def z1145 : W := mkw 0x10a4c261b5162d8a 0x08526130da8b16c5 0xffecc7e3ff1e3fff 0xfff663f1ff8f1fff

def z1146 : W := mkw 0x475b77fb60000000 0x23adbbfdb0000000 0x37df3ffff0000000 0x1bef9ffff8000000

def z1147 : W := mkw 0x67fff7fb60094010 0x33fffbfdb004a008 0x37fffffff001c000 0x1bfffffff800e000

def z1148 : W := mkw 0x02a007540520036c 0x815003aa029001b6 0xfbf007fc0fe007ff 0xfdf803fe07f003ff

def z1149 : W := mkw 0x6f5b3d9e4a69d274 0x37ad9ecf2534e93a 0x8053399c02e1c070 0x40299cce0170e038

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z7,z6,z8]),(0,[z1,z2,z3,z9,z4,z7,z6]),(0,[z1,z2,z3,z4,z10,z7,z6]),(0,[z1,z2,z3,z4,z7,z11,z6])],[(0,[z12,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z13,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z14]),(0,[z1,z2,z3,z4,z7,z15,z16])],[(0,[z1,z2,z3,z4,z7,z17,z6]),(0,[z1,z2,z3,z18,z4,z7,z6]),(0,[z2,z3,z4,z19,z20,z7,z6])],[(1,[z1,z2,z3,z4,z21,z6]),(0,[z22,z1,z3,z4,z7,z23,z6]),(1,[z1,z2,z3,z4,z24,z6]),(0,[z1,z2,z3,z4,z25,z7,z6]),(0,[z1,z2,z3,z26,z27,z7,z6])],[(0,[z1,z28,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z29,z4,z7,z6]),(0,[z1,z30,z2,z3,z4,z7,z6]),(1,[z31,z1,z2,z3,z4,z6]),(0,[z1,z2,z32,z3,z4,z7,z6]),(0,[z33,z34,z2,z3,z4,z7,z6])],[(0,[z2,z3,z4,z7,z35,z6,z15]),(0,[z36,z1,z2,z37,z3,z7,z6]),(1,[z2,z3,z4,z20,z7,z6]),(0,[z1,z2,z3,z4,z38,z7,z6]),(0,[z39,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z40,z3,z4,z7,z6])],[(0,[z41,z1,z2,z3,z4,z7,z6]),(0,[z42,z1,z2,z3,z4,z43,z6]),(1,[z2,z3,z4,z7,z6,z44]),(0,[z1,z2,z3,z4,z43,z7,z45])],[(1,[z1,z2,z3,z4,z46,z6]),(0,[z47,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z48,z7,z6]),(0,[z49,z1,z2,z3,z4,z7,z6]),(0,[z50,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z51,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z52,z7,z6]),(0,[z53,z1,z2,z3,z4,z54,z6]),(0,[z55,z1,z2,z3,z4,z7,z6])]],
   [[(0,[z1,z2,z3,z4,z56,z7,z6]),(0,[z1,z2,z3,z4,z57,z54,z6]),(0,[z1,z2,z3,z4,z57,z6,z16]),(0,[z58,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z23,z6]),(0,[z1,z2,z3,z59,z4,z54,z6]),(0,[z1,z2,z3,z4,z54,z6,z16])],[(0,[z1,z2,z3,z4,z7,z60,z6]),(0,[z1,z2,z3,z61,z4,z7,z6]),(0,[z62,z1,z63,z2,z3,z4,z6])],[(0,[z1,z2,z3,z3,z4,z7,z6]),(0,[z64,z1,z65,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z66,z6]),(0,[z1,z2,z3,z4,z7,z67,z6]),(0,[z68,z1,z2,z3,z7,z6,z69])],[(0,[z1,z2,z3,z4,z7,z6,z70]),(1,[z1,z2,z3,z4,z71,z6]),(0,[z1,z2,z72,z3,z4,z7,z6]),(0,[z68,z73,z2,z3,z4,z7,z6])],[(0,[z74,z1,z2,z3,z4,z7,z6]),(0,[z75,z1,z2,z3,z4,z7,z6])],[(0,[z1,z2,z3,z4,z19,z7,z76]),(0,[z1,z2,z3,z4,z77,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z78])],[(0,[z79,z1,z2,z3,z4,z7,z6]),(0,[z80,z1,z2,z3,z4,z7,z81]),(0,[z1,z2,z82,z3,z4,z7,z6]),(0,[z1,z2,z83,z3,z4,z7,z6])],[(0,[z41,z1,z2,z84,z4,z7,z6]),(0,[z1,z2,z3,z85,z4,z7,z6]),(0,[z33,z1,z2,z3,z4,z86,z6])]],
   [[(1,[z80,z2,z84,z4,z7,z6]),(0,[z87,z1,z2,z3,z4,z7,z6]),(0,[z42,z1,z2,z3,z4,z88,z6]),(0,[z75,z1,z2,z3,z89,z4,z7]),(0,[z1,z2,z37,z3,z4,z90,z6]),(0,[z1,z2,z3,z91,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z92,z6]),(0,[z93,z1,z2,z3,z4,z7,z6])],[(0,[z94,z1,z2,z3,z4,z95,z6]),(0,[z96,z1,z2,z3,z4,z7,z6]),(1,[z33,z1,z2,z4,z7,z97]),(0,[z1,z2,z3,z4,z7,z6,z98]),(0,[z99,z1,z2,z3,z4,z7,z6]),(1,[z1,z2,z3,z4,z100,z6]),(0,[z1,z2,z101,z3,z4,z7,z6])],[(0,[z102,z1,z2,z3,z4,z7,z6]),(0,[z103,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z104,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z105,z6]),(0,[z1,z2,z3,z106,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z76]),(0,[z1,z2,z3,z4,z7,z107,z6]),(0,[z1,z2,z3,z4,z71,z7,z6]),(0,[z1,z108,z2,z3,z4,z7,z6])],[(0,[z1,z2,z3,z109,z4,z7,z6]),(0,[z1,z110,z2,z3,z4,z7,z6]),(0,[z111,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z84,z4,z7,z6]),(0,[z1,z2,z3,z4,z5,z27,z6]),(1,[z1,z2,z3,z4,z25,z7]),(0,[z1,z2,z3,z4,z27,z6,z16]),(0,[z112,z1,z2,z3,z4,z7,z6])],[(0,[z1,z2,z3,z4,z7,z6,z113]),(0,[z1,z63,z2,z3,z4,z19,z6])],[(0,[z114,z115,z2,z3,z4,z7,z6]),(0,[z116,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z117,z4,z7,z6]),(0,[z1,z2,z3,z4,z43,z118,z6]),(0,[z1,z2,z119,z3,z4,z54,z6]),(1,[z1,z2,z3,z4,z43,z45])],[(0,[z1,z120,z2,z3,z4,z7,z6])],[(0,[z121,z1,z2,z3,z4,z7,z6]),(0,[z122,z1,z2,z3,z4,z7,z6]),(0,[z22,z115,z2,z3,z4,z7,z6]),(0,[z123,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z124,z4,z7,z6]),(0,[z1,z63,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z7,z95,z6]),(0,[z1,z2,z3,z4,z7,z35,z6]),(1,[z125,z1,z2,z3,z4,z7]),(0,[z42,z1,z2,z3,z59,z4,z6]),(0,[z1,z2,z126,z3,z4,z7,z6])]],
   [[(0,[z1,z2,z3,z4,z127,z7,z6]),(0,[z1,z2,z3,z4,z7,z128,z6]),(0,[z129,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z130,z3,z4,z7,z6])],[(0,[z131,z115,z2,z3,z4,z7,z6]),(0,[z80,z2,z3,z84,z4,z7,z6]),(0,[z132,z1,z2,z3,z4,z7,z6]),(0,[z42,z1,z2,z3,z4,z6,z16]),(0,[z1,z133,z2,z3,z4,z7,z6]),(1,[z1,z63,z3,z4,z19,z6]),(1,[z1,z2,z3,z4,z6,z134]),(0,[z1,z2,z3,z4,z7,z6,z135])],[(0,[z1,z2,z3,z4,z136,z7,z6]),(0,[z1,z137,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z138,z7,z6])],[(0,[z1,z2,z3,z4,z139,z7,z6]),(0,[z1,z2,z3,z140,z4,z7,z6]),(1,[z0,z2,z3,z4,z57,z6]),(0,[z1,z2,z3,z4,z7,z6,z141]),(0,[z1,z2,z3,z142,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z143]),(0,[z1,z2,z144,z3,z4,z7,z6]),(0,[z62,z1,z2,z3,z4,z7,z6]),(0,[z1,z145,z2,z3,z4,z7,z6])],[(0,[z1,z2,z3,z4,z7,z6,z146])],[(0,[z147,z1,z2,z3,z4,z7,z6])],[(0,[z148,z1,z2,z3,z4,z7,z6]),(0,[z149,z1,z2,z3,z4,z7,z6])],[(1,[z1,z2,z3,z4,z150,z6])]],
   [[(0,[z151,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z152]),(0,[z1,z2,z3,z153,z4,z7,z6]),(0,[z1,z73,z2,z3,z4,z7,z6]),(1,[z154,z2,z3,z4,z7,z6])],[(0,[z1,z2,z3,z155,z142,z7,z6]),(0,[z1,z2,z3,z4,z7,z156,z6]),(0,[z157,z1,z2,z119,z4,z7,z6]),(0,[z1,z2,z3,z4,z158,z7,z6])],[(0,[z1,z159,z2,z3,z160,z7,z6]),(0,[z1,z2,z161,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z162,z7,z6]),(0,[z1,z2,z163,z4,z7,z164,z6]),(0,[z1,z2,z3,z4,z7,z6,z165])],[(0,[z166,z1,z2,z3,z4,z7,z6]),(0,[z1,z167,z2,z3,z4,z7,z6]),(0,[z53,z1,z2,z3,z4,z118,z6])],[(0,[z168,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z169,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z35,z97]),(0,[z1,z2,z3,z4,z7,z170,z6]),(0,[z1,z2,z3,z4,z171,z7,z6]),(0,[z1,z2,z3,z172,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z173])],[(1,[z1,z2,z3,z4,z7,z81]),(0,[z1,z2,z3,z4,z7,z35,z164])],[(0,[z174,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z175]),(0,[z176,z1,z2,z3,z4,z7,z6])],[(0,[z1,z2,z3,z4,z7,z177,z6]),(0,[z1,z2,z3,z4,z178,z7,z6]),(0,[z1,z2,z3,z4,z179,z7,z6])]],
   [[(0,[z1,z2,z3,z4,z7,z6,z180]),(0,[z1,z2,z181,z3,z4,z7,z6]),(0,[z182,z1,z2,z3,z4,z7,z6]),(0,[z183,z1,z2,z3,z4,z7,z6]),(1,[z1,z2,z3,z4,z184,z6])],[(0,[z1,z2,z185,z3,z4,z7,z6]),(1,[z1,z3,z4,z7,z6,z186])],[(0,[z2,z3,z4,z7,z23,z6,z44]),(1,[z1,z2,z3,z89,z7,z187])],[(0,[z188,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z189,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z15,z69]),(0,[z1,z2,z3,z190,z4,z7,z6])],[(0,[z1,z191,z2,z3,z4,z7,z6]),(0,[z64,z1,z2,z192,z4,z7,z6]),(0,[z1,z2,z3,z4,z193,z7,z6])],[],[(0,[z1,z2,z3,z4,z7,z194,z6]),(0,[z195,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z196,z7,z6]),(0,[z1,z2,z3,z4,z118,z6,z16])],[(0,[z1,z2,z197,z3,z4,z7,z6]),(0,[z198,z1,z2,z3,z4,z7,z6]),(0,[z1,z199,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z200,z6]),(0,[z1,z201,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z202,z7,z6]),(0,[z203,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z43,z158,z6])]],
   [[(0,[z204,z114,z2,z3,z4,z7,z6]),(0,[z1,z65,z2,z3,z4,z7,z6]),(1,[z1,z2,z3,z205,z4,z7]),(0,[z1,z2,z3,z4,z7,z6,z206]),(0,[z1,z2,z3,z59,z4,z7,z6])],[(1,[z1,z2,z3,z4,z207,z6]),(0,[z1,z2,z3,z4,z208,z7,z6]),(0,[z209,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z37,z3,z210,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z211])],[(0,[z1,z2,z3,z4,z7,z6,z212]),(0,[z1,z2,z3,z4,z7,z35,z16]),(0,[z33,z1,z213,z2,z3,z4,z7]),(0,[z1,z2,z3,z214,z4,z7,z6]),(0,[z1,z2,z3,z4,z215,z7,z6])],[(0,[z1,z2,z3,z216,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z217,z6]),(0,[z75,z1,z2,z3,z4,z7,z218]),(0,[z157,z1,z2,z4,z210,z7,z6]),(0,[z1,z219,z2,z3,z4,z7,z6]),(0,[z34,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z220,z6])],[(0,[z204,z147,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z221,z4,z7,z6]),(0,[z1,z3,z4,z7,z23,z6,z218]),(0,[z1,z2,z3,z4,z90,z7,z6]),(0,[z1,z2,z3,z4,z222,z7,z6])],[(0,[z1,z2,z3,z4,z7,z223,z6]),(0,[z1,z2,z3,z4,z7,z6,z224]),(0,[z1,z2,z3,z225,z4,z7,z6]),(0,[z1,z226,z2,z3,z4,z7,z6]),(0,[z227,z1,z2,z3,z4,z7,z6]),(1,[z1,z2,z3,z4,z90,z6])],[(1,[z228,z2,z3,z229,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z230]),(1,[z1,z2,z3,z61,z4,z6]),(0,[z1,z2,z3,z4,z7,z231,z6]),(0,[z1,z2,z3,z4,z7,z45,z6])],[(0,[z1,z2,z3,z232,z4,z7,z6]),(0,[z1,z2,z233,z3,z4,z7,z6]),(0,[z33,z1,z2,z163,z4,z7,z6])]],
   [[(0,[z1,z2,z3,z4,z7,z35,z187]),(0,[z1,z2,z4,z234,z160,z7,z6]),(0,[z75,z1,z2,z3,z4,z7,z23]),(0,[z1,z2,z3,z192,z4,z138,z6])],[(0,[z235,z1,z2,z3,z4,z7,z6]),(1,[z114,z2,z3,z4,z5,z6]),(1,[z36,z1,z3,z160,z7,z6]),(0,[z42,z53,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z7,z6,z236])],[(0,[z1,z2,z3,z4,z237,z7,z6]),(1,[z1,z2,z3,z4,z60,z6]),(0,[z1,z2,z3,z238,z4,z7,z6]),(0,[z1,z239,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z5,z6,z16]),(0,[z1,z2,z3,z4,z240,z7,z6]),(0,[z1,z2,z3,z4,z7,z241,z6]),(0,[z1,z242,z2,z3,z4,z7,z6])],[(1,[z1,z2,z3,z4,z7,z243]),(0,[z114,z0,z2,z3,z4,z7,z6]),(0,[z2,z3,z4,z5,z7,z57,z6]),(0,[z1,z2,z244,z3,z4,z7,z6]),(0,[z2,z3,z221,z142,z4,z7,z6]),(0,[z1,z2,z3,z4,z27,z7,z6]),(0,[z1,z2,z3,z4,z7,z86,z6]),(0,[z1,z2,z3,z4,z245,z7,z6])],[(0,[z246,z1,z2,z3,z4,z7,z6]),(1,[z147,z2,z3,z247,z7,z6]),(0,[z1,z2,z3,z248,z4,z7,z6])],[(0,[z1,z2,z3,z4,z7,z249,z6]),(0,[z1,z250,z2,z3,z4,z7,z6]),(1,[z42,z1,z3,z4,z88,z6]),(0,[z53,z1,z2,z3,z4,z158,z6]),(1,[z73,z2,z3,z4,z7,z6])],[(0,[z204,z2,z251,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z252]),(0,[z1,z2,z3,z4,z253,z7,z6]),(0,[z1,z2,z3,z4,z7,z254,z6]),(0,[z1,z2,z255,z3,z4,z7,z6]),(0,[z256,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z89,z4,z7,z69]),(0,[z1,z2,z3,z4,z7,z6,z257]),(0,[z1,z2,z3,z4,z7,z6,z258]),(0,[z1,z2,z3,z4,z45,z6,z16])],[(0,[z1,z2,z3,z259,z4,z7,z6]),(0,[z1,z2,z3,z7,z187,z6,z69])]],
   [[(0,[z1,z2,z3,z260,z4,z7,z6]),(0,[z261,z1,z2,z3,z4,z7,z6])],[(0,[z2,z3,z4,z7,z57,z6,z15]),(0,[z1,z2,z3,z4,z262,z7,z6]),(0,[z114,z2,z3,z4,z7,z6,z15]),(0,[z1,z65,z2,z142,z4,z7,z6]),(0,[z42,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z37,z192,z4,z7,z6]),(0,[z263,z1,z2,z3,z4,z7,z6])],[(0,[z1,z2,z3,z4,z264,z7,z6]),(0,[z1,z3,z4,z7,z6,z186,z15]),(0,[z1,z2,z3,z4,z7,z265,z6]),(0,[z1,z2,z3,z266,z4,z7,z6])],[(0,[z1,z2,z3,z4,z267,z7,z6]),(0,[z1,z2,z3,z4,z7,z164,z15]),(0,[z1,z63,z3,z4,z19,z7,z6]),(0,[z1,z2,z3,z268,z4,z7,z6])],[(0,[z1,z2,z3,z269,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z270]),(0,[z36,z1,z2,z3,z271,z7,z6]),(0,[z1,z2,z272,z3,z4,z7,z6])],[(0,[z80,z41,z2,z3,z4,z7,z6]),(0,[z0,z1,z2,z3,z4,z7,z273]),(0,[z1,z2,z3,z274,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z275,z6]),(0,[z1,z2,z276,z3,z4,z7,z6])],[(0,[z1,z277,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z278,z7,z6]),(0,[z279,z1,z2,z3,z4,z7,z6]),(1,[z280,z1,z3,z4,z7,z6]),(0,[z281,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z282]),(0,[z1,z2,z3,z4,z7,z283,z6]),(0,[z1,z2,z3,z4,z7,z6,z284]),(1,[z62,z1,z2,z4,z118,z6])],[(0,[z285,z1,z2,z3,z4,z7,z6]),(0,[z228,z1,z2,z3,z247,z7,z6]),(0,[z94,z2,z3,z4,z7,z6,z15])]],
   [[(0,[z1,z2,z3,z286,z4,z7,z6]),(0,[z1,z2,z287,z3,z4,z7,z6]),(0,[z1,z2,z3,z192,z4,z7,z6]),(0,[z1,z2,z288,z3,z4,z7,z6])],[(0,[z204,z2,z3,z4,z7,z6,z15]),(0,[z1,z2,z3,z4,z289,z7,z6]),(0,[z174,z1,z2,z3,z4,z160,z6]),(0,[z1,z2,z3,z4,z290,z7,z6]),(0,[z1,z2,z3,z291,z4,z7,z6]),(0,[z1,z292,z2,z3,z4,z7,z6])],[(0,[z1,z2,z3,z293,z4,z7,z6]),(0,[z294,z1,z2,z3,z4,z7,z6]),(0,[z295,z1,z2,z3,z4,z7,z6]),(0,[z1,z296,z2,z3,z4,z7,z6])],[(0,[z1,z2,z3,z4,z7,z297,z6]),(0,[z1,z2,z298,z3,z4,z7,z6]),(0,[z1,z299,z2,z3,z4,z7,z6]),(0,[z1,z63,z2,z3,z4,z43,z6]),(0,[z1,z2,z192,z4,z210,z7,z6]),(1,[z1,z2,z3,z26,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z300])],[(1,[z1,z2,z3,z4,z301,z6]),(0,[z302,z1,z2,z3,z4,z7,z6]),(0,[z303,z1,z2,z3,z4,z7,z6]),(0,[z1,z304,z2,z3,z4,z7,z6])],[(0,[z1,z2,z305,z3,z4,z7,z6]),(0,[z131,z2,z3,z4,z247,z7,z6]),(0,[z1,z159,z2,z3,z4,z7,z6]),(0,[z306,z1,z2,z3,z4,z7,z6]),(1,[z307,z2,z3,z4,z7,z6])],[(0,[z1,z2,z3,z4,z7,z6,z308]),(1,[z309,z1,z2,z3,z7,z6]),(0,[z157,z1,z2,z4,z7,z118,z6]),(0,[z1,z2,z3,z310,z4,z7,z6]),(0,[z1,z311,z2,z3,z4,z7,z6])],[(0,[z1,z312,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z313,z7,z6]),(0,[z1,z2,z3,z4,z7,z314,z6])]],
   [[(0,[z1,z2,z3,z315,z4,z7,z6]),(0,[z2,z3,z4,z316,z160,z7,z6]),(0,[z317,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z318,z7,z6])],[(0,[z1,z2,z3,z319,z4,z7,z6]),(1,[z2,z3,z221,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z320]),(0,[z1,z2,z3,z4,z7,z321,z6])],[(0,[z322,z1,z2,z3,z4,z7,z6]),(0,[z36,z1,z3,z4,z160,z7,z6]),(0,[z323,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z37,z3,z4,z283,z6]),(0,[z62,z1,z2,z3,z4,z118,z6]),(1,[z324,z2,z3,z4,z7,z6])],[(1,[z1,z2,z3,z4,z7,z249]),(0,[z1,z2,z3,z4,z7,z6,z325]),(0,[z1,z326,z2,z3,z4,z7,z6]),(0,[z327,z1,z2,z3,z4,z7,z6])],[(0,[z1,z2,z3,z4,z7,z328,z6]),(0,[z1,z2,z3,z4,z7,z329,z6]),(1,[z1,z330,z2,z3,z4,z16])],[(0,[z1,z2,z3,z4,z7,z6,z218]),(0,[z1,z331,z2,z3,z4,z7,z6])],[(0,[z332,z1,z2,z3,z4,z7,z6]),(0,[z157,z1,z2,z37,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z333])],[(0,[z334,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z335,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z336,z6]),(0,[z1,z2,z3,z337,z4,z7,z6])]],
   [[(0,[z1,z2,z3,z4,z7,z338,z6]),(0,[z42,z1,z3,z4,z7,z88,z6]),(0,[z1,z2,z3,z4,z7,z339,z6]),(0,[z1,z2,z3,z4,z7,z6,z340]),(0,[z1,z2,z341,z3,z4,z7,z6])],[(0,[z1,z342,z2,z3,z4,z7,z6]),(0,[z343,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z344,z6]),(0,[z1,z2,z37,z3,z192,z7,z6]),(0,[z53,z1,z2,z3,z59,z7,z6]),(0,[z1,z345,z2,z3,z4,z7,z6])],[(0,[z1,z2,z346,z3,z4,z7,z6]),(0,[z64,z1,z3,z142,z4,z7,z6]),(0,[z75,z33,z1,z2,z3,z4,z7])],[(0,[z204,z2,z347,z3,z4,z7,z6]),(1,[z1,z2,z3,z4,z348,z6])],[(0,[z1,z2,z3,z4,z7,z35,z69]),(0,[z1,z2,z3,z4,z349,z7,z6]),(0,[z1,z63,z2,z3,z59,z4,z6]),(1,[z317,z2,z3,z4,z7,z6]),(0,[z53,z1,z2,z3,z7,z54,z6]),(0,[z1,z2,z276,z4,z158,z7,z6])],[(0,[z1,z2,z350,z3,z4,z7,z6]),(0,[z68,z1,z213,z2,z3,z4,z7]),(0,[z1,z351,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z89,z4,z7,z187])],[(0,[z42,z1,z2,z3,z4,z57,z6]),(0,[z1,z63,z2,z3,z4,z6,z16]),(0,[z1,z352,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z353])],[(0,[z1,z2,z3,z4,z4,z7,z6]),(0,[z354,z1,z2,z3,z4,z7,z6]),(1,[z355,z1,z2,z4,z7,z6]),(0,[z1,z2,z356,z3,z4,z7,z6]),(0,[z1,z213,z2,z163,z3,z4,z7]),(0,[z1,z2,z163,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z357,z6])]],
   [[(0,[z358,z1,z2,z3,z4,z7,z6]),(0,[z359,z1,z2,z3,z4,z7,z6]),(0,[z360,z1,z2,z3,z4,z7,z6]),(0,[z361,z1,z2,z3,z4,z7,z6]),(0,[z1,z3,z142,z4,z160,z7,z6]),(0,[z1,z2,z3,z362,z4,z7,z6]),(0,[z330,z345,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z43,z45,z6])],[(0,[z363,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z364,z7,z6]),(0,[z1,z2,z3,z4,z7,z365,z6]),(0,[z366,z1,z2,z3,z4,z7,z6])],[(0,[z367,z1,z2,z3,z4,z7,z6]),(0,[z368,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z21,z7,z6]),(0,[z1,z2,z3,z4,z5,z7,z6]),(0,[z280,z1,z2,z3,z4,z7,z6]),(0,[z125,z1,z2,z3,z142,z4,z7]),(0,[z1,z2,z3,z4,z7,z369,z6])],[(0,[z370,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z371,z3,z4,z7,z6]),(0,[z157,z1,z159,z2,z3,z7,z6]),(0,[z1,z372,z2,z3,z4,z7,z6])],[(1,[z22,z115,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z373,z7,z6]),(0,[z1,z2,z3,z374,z4,z7,z6]),(0,[z1,z2,z3,z375,z4,z7,z6])],[(0,[z376,z1,z2,z3,z4,z7,z6]),(0,[z114,z1,z2,z3,z4,z7,z6]),(0,[z1,z65,z2,z377,z4,z7,z6]),(0,[z1,z213,z2,z3,z4,z7,z218]),(0,[z1,z378,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z379,z7,z6]),(0,[z1,z2,z3,z4,z380,z7,z6]),(0,[z1,z2,z3,z89,z7,z187,z6])],[(0,[z381,z1,z2,z3,z4,z7,z6])],[(0,[z22,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z57,z118,z6]),(0,[z1,z2,z3,z59,z4,z118,z6])]],
   [[(0,[z1,z2,z3,z4,z7,z382,z6]),(0,[z1,z2,z3,z383,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z384,z6])],[(0,[z131,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z45,z15]),(0,[z1,z2,z377,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z385,z6])],[(0,[z147,z1,z2,z3,z247,z7,z6]),(0,[z386,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z387,z6]),(0,[z42,z1,z2,z119,z3,z4,z6]),(0,[z75,z1,z2,z3,z4,z7,z16])],[(0,[z1,z388,z2,z3,z4,z7,z6]),(0,[z94,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z389,z4,z7,z6]),(0,[z1,z2,z390,z3,z4,z7,z6]),(0,[z33,z1,z2,z3,z4,z71,z6])],[(0,[z1,z2,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z391,z7,z6]),(0,[z1,z2,z3,z4,z19,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z392]),(0,[z62,z1,z2,z3,z4,z158,z6]),(0,[z1,z2,z3,z4,z7,z393,z6]),(1,[z1,z2,z3,z4,z86,z6]),(0,[z1,z2,z163,z3,z4,z7,z97])],[(0,[z204,z1,z2,z3,z4,z7,z6]),(0,[z394,z1,z2,z3,z4,z7,z6]),(0,[z1,z395,z2,z3,z4,z7,z6]),(0,[z157,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z163,z3,z4,z7,z164])],[(0,[z1,z2,z3,z4,z7,z6,z81]),(0,[z1,z2,z3,z4,z7,z396,z6]),(0,[z1,z2,z3,z4,z397,z7,z6]),(0,[z1,z2,z119,z4,z27,z7,z6]),(0,[z398,z1,z2,z3,z4,z7,z6])],[(0,[z0,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z43,z5,z6]),(0,[z399,z1,z2,z3,z4,z7,z6]),(0,[z309,z1,z2,z3,z142,z7,z6])]],
   [[(0,[z1,z400,z2,z3,z4,z7,z6]),(0,[z80,z1,z2,z3,z4,z139,z6]),(0,[z1,z2,z3,z401,z4,z7,z6]),(0,[z1,z2,z37,z3,z59,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z402])],[(0,[z1,z2,z3,z4,z7,z6,z6]),(0,[z403,z1,z2,z3,z4,z7,z6])],[(0,[z147,z1,z2,z3,z4,z60,z6]),(0,[z131,z2,z3,z4,z7,z57,z6]),(0,[z404,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z405,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z406])],[(0,[z407,z1,z2,z3,z4,z7,z6]),(0,[z408,z1,z2,z3,z4,z7,z6]),(1,[z1,z159,z3,z271,z7,z6]),(0,[z1,z2,z37,z3,z7,z54,z6]),(0,[z1,z307,z2,z3,z4,z7,z6])],[(0,[z1,z2,z409,z3,z4,z7,z6]),(0,[z410,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z411,z7,z6]),(0,[z1,z2,z3,z4,z412,z7,z6]),(0,[z1,z2,z119,z3,z4,z118,z6]),(0,[z1,z2,z3,z4,z413,z7,z6]),(0,[z414,z1,z2,z3,z4,z7,z6])],[(0,[z1,z2,z3,z415,z4,z7,z6]),(0,[z416,z1,z2,z3,z4,z7,z6])],[(0,[z204,z2,z3,z4,z7,z57,z6]),(0,[z1,z377,z3,z142,z4,z7,z6]),(1,[z345,z2,z3,z4,z7,z6])],[(0,[z1,z2,z3,z4,z7,z6,z417]),(0,[z418,z1,z2,z3,z4,z7,z6]),(0,[z75,z1,z2,z3,z4,z7,z45]),(0,[z1,z2,z3,z4,z150,z7,z6]),(1,[z1,z2,z3,z4,z283,z6])]],
   [[(0,[z1,z115,z2,z3,z4,z7,z6]),(0,[z0,z2,z3,z4,z7,z57,z6]),(0,[z1,z2,z3,z4,z419,z7,z6])],[(0,[z204,z22,z2,z3,z4,z7,z6]),(0,[z22,z1,z2,z3,z4,z420,z6]),(0,[z228,z1,z2,z3,z229,z7,z6]),(0,[z421,z1,z2,z3,z4,z7,z6]),(1,[z1,z65,z377,z4,z7,z6])],[(0,[z1,z2,z3,z4,z7,z422,z6]),(0,[z1,z2,z3,z4,z7,z273,z6]),(1,[z157,z1,z2,z210,z7,z6]),(0,[z1,z423,z2,z3,z4,z7,z6])],[(0,[z1,z2,z3,z424,z4,z7,z6]),(1,[z408,z2,z3,z4,z7,z6]),(0,[z1,z2,z119,z192,z4,z7,z6])],[(0,[z1,z2,z3,z4,z7,z425,z6]),(0,[z1,z2,z3,z4,z7,z6,z426])],[(0,[z1,z2,z3,z4,z5,z54,z6])],[(0,[z80,z115,z2,z3,z4,z7,z6]),(0,[z1,z2,z427,z3,z4,z7,z6]),(0,[z1,z3,z4,z19,z7,z88,z6]),(0,[z1,z2,z3,z4,z7,z6,z97])],[(0,[z1,z2,z3,z428,z4,z7,z6]),(0,[z399,z2,z3,z142,z4,z7,z6]),(0,[z1,z429,z2,z3,z4,z7,z6]),(0,[z430,z1,z2,z3,z4,z7,z6])]],
   [[(0,[z1,z2,z3,z4,z431,z7,z6]),(1,[z1,z2,z3,z4,z7,z432]),(0,[z1,z2,z3,z4,z433,z7,z6])],[(0,[z1,z2,z3,z4,z158,z57,z6]),(0,[z1,z213,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z59,z4,z158,z6])],[(0,[z434,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z435,z7,z6]),(0,[z1,z2,z3,z436,z4,z7,z6]),(0,[z75,z1,z2,z3,z4,z7,z15]),(0,[z1,z2,z3,z437,z4,z7,z6])],[(0,[z1,z2,z3,z4,z7,z420,z6])],[(0,[z1,z2,z3,z4,z7,z6,z243]),(0,[z1,z438,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z439,z7,z6])],[(0,[z1,z2,z3,z4,z440,z7,z6]),(0,[z441,z1,z2,z3,z4,z7,z6]),(0,[z1,z442,z2,z3,z4,z7,z6]),(0,[z1,z159,z2,z37,z3,z7,z6]),(0,[z1,z213,z2,z3,z89,z4,z7]),(0,[z1,z2,z3,z443,z4,z7,z6])],[(0,[z1,z444,z2,z3,z4,z7,z6]),(1,[z94,z2,z3,z4,z7,z15]),(0,[z1,z63,z2,z3,z4,z7,z6]),(0,[z1,z445,z2,z3,z4,z7,z6])],[(1,[z1,z2,z3,z4,z139,z6]),(0,[z1,z2,z446,z3,z4,z7,z6])]],
   [[(0,[z1,z2,z447,z3,z4,z7,z6]),(0,[z33,z1,z2,z3,z4,z7,z6]),(0,[z1,z448,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z187,z6]),(0,[z324,z1,z2,z3,z4,z7,z6]),(0,[z324,z330,z2,z3,z4,z7,z6])],[(0,[z1,z2,z449,z3,z4,z7,z6]),(0,[z1,z2,z3,z450,z4,z7,z6]),(1,[z1,z445,z3,z4,z7,z6])],[(0,[z1,z2,z3,z4,z7,z6,z451]),(0,[z1,z2,z3,z4,z7,z6,z452])],[(1,[z41,z2,z347,z4,z7,z6]),(1,[z1,z2,z3,z4,z95,z6]),(0,[z1,z2,z3,z4,z7,z45,z35])],[(0,[z0,z1,z2,z3,z4,z57,z6]),(1,[z1,z2,z3,z155,z7,z6]),(0,[z1,z2,z3,z155,z4,z7,z6]),(0,[z453,z1,z2,z3,z4,z7,z6]),(0,[z454,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z455,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z16])],[(0,[z1,z2,z3,z4,z7,z456,z6]),(0,[z457,z1,z2,z3,z4,z7,z6]),(1,[z1,z2,z119,z4,z27,z6]),(0,[z1,z330,z2,z3,z4,z43,z6])],[(0,[z1,z2,z119,z3,z4,z158,z6]),(0,[z458,z1,z2,z3,z4,z7,z6])],[(0,[z204,z80,z2,z3,z4,z7,z6]),(0,[z147,z1,z2,z3,z4,z7,z459]),(0,[z42,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z43,z27,z6])]],
   [[(0,[z1,z2,z3,z4,z7,z460,z6]),(0,[z1,z2,z461,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z462,z6]),(1,[z1,z126,z3,z4,z7,z6]),(1,[z1,z2,z276,z4,z7,z6])],[(0,[z1,z2,z3,z4,z7,z6,z463]),(0,[z1,z2,z464,z3,z4,z7,z6]),(0,[z1,z159,z3,z271,z4,z7,z6]),(0,[z1,z2,z4,z158,z7,z465,z6])],[(0,[z466,z1,z2,z3,z4,z7,z6])],[(0,[z467,z1,z2,z3,z4,z7,z6]),(0,[z228,z2,z3,z4,z7,z6,z15]),(0,[z1,z2,z3,z4,z7,z6,z468])],[(0,[z22,z1,z251,z3,z4,z7,z6]),(0,[z68,z1,z2,z3,z89,z7,z6])],[(0,[z1,z2,z3,z4,z7,z469,z6]),(0,[z33,z1,z2,z3,z4,z7,z97]),(0,[z1,z2,z3,z4,z7,z6,z470])],[(0,[z1,z2,z3,z4,z7,z6,z471])],[(0,[z147,z1,z2,z3,z4,z7,z472]),(0,[z1,z2,z3,z4,z7,z473,z6]),(0,[z1,z2,z3,z4,z7,z474,z6]),(0,[z1,z2,z3,z4,z7,z475,z6]),(0,[z1,z2,z3,z4,z7,z6,z476]),(0,[z1,z2,z3,z4,z7,z6,z477])]],
   [[(0,[z1,z63,z2,z3,z4,z88,z6]),(0,[z1,z2,z3,z4,z478,z7,z6]),(0,[z479,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z480,z6]),(0,[z1,z2,z3,z4,z7,z6,z481])],[(0,[z1,z2,z251,z3,z4,z7,z6]),(0,[z1,z2,z482,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z5,z118,z6]),(0,[z1,z2,z3,z4,z207,z7,z6]),(0,[z1,z483,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z24,z7,z6])],[(0,[z1,z2,z3,z484,z4,z7,z6]),(0,[z204,z1,z251,z3,z4,z7,z6]),(0,[z115,z2,z251,z3,z4,z7,z6]),(1,[z1,z2,z3,z4,z7,z459]),(0,[z280,z1,z3,z4,z7,z6,z15]),(1,[z75,z1,z3,z4,z7,z218]),(0,[z1,z2,z3,z4,z184,z7,z6])],[(0,[z1,z2,z3,z4,z27,z57,z6]),(0,[z485,z1,z2,z3,z4,z7,z6])],[(0,[z147,z1,z2,z3,z229,z7,z6]),(0,[z408,z2,z3,z4,z160,z7,z6]),(0,[z1,z213,z2,z3,z4,z7,z16]),(0,[z68,z1,z2,z3,z4,z100,z6])],[(0,[z204,z1,z115,z3,z4,z7,z6]),(0,[z486,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z487,z3,z4,z7,z6]),(0,[z488,z1,z2,z3,z4,z7,z6]),(0,[z42,z62,z1,z2,z3,z4,z6]),(0,[z53,z1,z2,z3,z4,z27,z6])],[(0,[z1,z2,z3,z4,z7,z489,z6]),(0,[z1,z2,z3,z4,z7,z6,z490])],[(1,[z204,z251,z3,z4,z7,z6]),(0,[z491,z1,z2,z3,z4,z7,z6]),(0,[z157,z1,z65,z2,z4,z7,z6]),(0,[z1,z492,z2,z3,z4,z7,z6])]],
   [[(0,[z1,z2,z3,z4,z493,z7,z6]),(0,[z1,z330,z2,z3,z4,z6,z16])],[(0,[z204,z2,z3,z229,z4,z7,z6]),(0,[z494,z1,z2,z3,z4,z7,z6]),(0,[z80,z1,z2,z3,z4,z7,z328]),(0,[z1,z2,z3,z4,z495,z7,z6]),(0,[z1,z2,z496,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z497,z7,z6])],[(1,[z1,z2,z3,z4,z7,z472]),(0,[z2,z3,z4,z247,z7,z6,z15]),(0,[z1,z498,z2,z3,z4,z7,z6]),(0,[z36,z1,z2,z3,z160,z7,z6])],[(0,[z499,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z500,z6])],[(0,[z1,z2,z3,z4,z7,z6,z15]),(0,[z75,z1,z2,z3,z4,z7,z35]),(0,[z1,z2,z3,z501,z4,z7,z6]),(0,[z1,z2,z3,z4,z502,z7,z6]),(1,[z34,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z503])],[(0,[z115,z2,z3,z4,z7,z6,z15]),(1,[z1,z2,z3,z7,z504,z6]),(0,[z505,z1,z2,z3,z4,z7,z6])],[(0,[z506,z1,z2,z3,z4,z7,z6])],[(0,[z1,z2,z3,z4,z7,z6,z507]),(0,[z1,z2,z3,z4,z7,z508,z6]),(0,[z1,z2,z3,z4,z509,z7,z6]),(0,[z1,z2,z3,z4,z7,z510,z6])]],
   [[(0,[z1,z2,z511,z3,z4,z7,z6]),(0,[z512,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z513]),(0,[z1,z2,z3,z4,z7,z514,z6])],[(0,[z1,z2,z3,z515,z4,z7,z6]),(0,[z1,z213,z2,z3,z4,z7,z45]),(0,[z1,z2,z3,z4,z7,z516,z6]),(0,[z1,z2,z192,z4,z7,z118,z6]),(0,[z517,z1,z2,z3,z4,z7,z6])],[(0,[z31,z1,z2,z3,z142,z4,z6]),(0,[z518,z1,z2,z3,z4,z7,z6])],[(0,[z1,z2,z3,z4,z7,z6,z519]),(0,[z1,z2,z520,z3,z4,z7,z6]),(0,[z64,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z521]),(0,[z1,z2,z3,z4,z7,z432,z6]),(0,[z522,z1,z2,z3,z4,z7,z6]),(0,[z68,z154,z2,z3,z4,z7,z6]),(0,[z523,z1,z2,z3,z4,z7,z6])],[(0,[z147,z228,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z247,z7,z6]),(0,[z31,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z205,z142,z4,z7]),(0,[z1,z159,z65,z3,z4,z7,z6]),(0,[z524,z1,z2,z3,z4,z160,z7]),(0,[z1,z2,z3,z4,z525,z7,z6]),(0,[z1,z2,z3,z4,z7,z526,z6])],[(0,[z527,z1,z2,z3,z4,z7,z6]),(0,[z528,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z529,z6]),(0,[z1,z213,z2,z3,z4,z7,z23]),(0,[z1,z2,z3,z4,z7,z6,z530])],[(0,[z531,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z532,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z533])],[(0,[z1,z63,z2,z119,z3,z4,z6]),(0,[z1,z2,z3,z4,z7,z534,z6]),(0,[z1,z535,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z536,z6])]],
   [[(0,[z1,z2,z3,z4,z537,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z186]),(0,[z1,z2,z3,z271,z4,z7,z6]),(0,[z538,z1,z2,z3,z4,z7,z6])],[(1,[z1,z2,z3,z4,z7,z539]),(0,[z1,z65,z2,z192,z4,z7,z6]),(0,[z317,z2,z3,z4,z19,z7,z6])],[(0,[z1,z2,z3,z4,z540,z7,z6]),(0,[z1,z2,z3,z4,z7,z541,z6]),(0,[z542,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z543,z3,z4,z7,z6])],[(0,[z1,z2,z3,z4,z5,z158,z6]),(0,[z68,z1,z2,z3,z4,z7,z6])],[(0,[z544,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z545,z7,z6]),(0,[z131,z2,z3,z84,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z546]),(0,[z1,z2,z3,z4,z7,z7,z6]),(0,[z1,z213,z2,z3,z4,z7,z15]),(0,[z75,z1,z213,z3,z4,z7,z6]),(0,[z410,z2,z3,z4,z7,z23,z6]),(0,[z1,z2,z3,z4,z7,z547,z6])],[(0,[z548,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z549]),(0,[z1,z65,z3,z4,z160,z7,z6]),(0,[z550,z1,z2,z3,z4,z7,z6])],[(0,[z551,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z552,z7,z6]),(0,[z1,z2,z3,z4,z553,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z69])],[(0,[z228,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z554,z3,z4,z7,z6]),(0,[z555,z1,z2,z3,z4,z7,z6]),(0,[z94,z1,z2,z3,z4,z207,z6]),(0,[z1,z2,z3,z4,z316,z7,z6]),(1,[z410,z2,z3,z4,z7,z6])]],
   [[(1,[z1,z2,z3,z4,z7,z328]),(0,[z1,z2,z556,z3,z4,z7,z6]),(0,[z131,z2,z3,z4,z7,z35,z6]),(0,[z355,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z557,z4,z7,z6]),(0,[z1,z2,z3,z558,z4,z7,z6])],[(0,[z559,z1,z2,z3,z4,z7,z6]),(1,[z1,z213,z3,z4,z7,z23]),(0,[z1,z2,z4,z7,z164,z6,z97])],[(0,[z80,z1,z2,z347,z4,z7,z6]),(0,[z1,z2,z560,z3,z4,z7,z6]),(0,[z561,z1,z2,z3,z4,z7,z6]),(0,[z562,z1,z2,z3,z4,z7,z6])],[(1,[z1,z2,z3,z4,z7,z273]),(0,[z1,z2,z3,z4,z563,z7,z6])],[(0,[z1,z2,z564,z3,z4,z7,z6]),(0,[z64,z1,z2,z142,z4,z7,z6]),(0,[z1,z2,z3,z4,z24,z160,z6]),(0,[z1,z2,z565,z3,z4,z7,z6])],[(0,[z22,z1,z2,z3,z4,z7,z243]),(0,[z566,z1,z2,z3,z4,z7,z6]),(0,[z567,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z568,z7,z6]),(0,[z154,z1,z2,z3,z4,z7,z6])],[(0,[z1,z569,z2,z3,z4,z7,z6]),(0,[z147,z2,z3,z4,z247,z7,z6]),(0,[z131,z1,z2,z3,z4,z7,z35]),(0,[z1,z2,z570,z3,z4,z7,z6]),(0,[z1,z2,z3,z192,z4,z348,z6])],[(0,[z571,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z572,z3,z4,z7,z6]),(0,[z573,z1,z2,z3,z4,z7,z6])]],
   [[(0,[z1,z2,z3,z4,z7,z6,z574]),(0,[z94,z1,z2,z3,z4,z7,z35]),(0,[z1,z2,z37,z3,z4,z7,z6]),(0,[z1,z2,z3,z158,z7,z54,z6])],[(0,[z575,z1,z2,z3,z4,z7,z6])],[(0,[z576,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z577,z6]),(0,[z578,z1,z2,z3,z4,z7,z6]),(0,[z1,z579,z2,z3,z4,z7,z6]),(0,[z1,z580,z2,z3,z4,z7,z6]),(0,[z581,z1,z2,z3,z4,z7,z6])],[(0,[z582,z1,z2,z3,z4,z7,z6]),(0,[z583,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z584]),(0,[z157,z1,z2,z3,z192,z7,z6])],[(0,[z1,z2,z3,z61,z142,z4,z6]),(0,[z1,z159,z2,z3,z271,z7,z6]),(0,[z1,z2,z3,z4,z19,z7,z432])],[(0,[z114,z1,z2,z3,z4,z57,z6]),(1,[z524,z1,z2,z3,z4,z7]),(0,[z1,z2,z585,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z23,z6,z134]),(0,[z1,z2,z3,z586,z4,z7,z6])],[(0,[z204,z1,z3,z4,z7,z23,z6]),(0,[z2,z347,z3,z84,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z587,z6]),(0,[z588,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z589,z6]),(0,[z1,z2,z3,z4,z7,z88,z6])],[(0,[z590,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z591,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z592,z6]),(0,[z1,z2,z4,z27,z7,z118,z6])]],
   [[(0,[z1,z1,z2,z3,z4,z7,z6]),(0,[z22,z1,z2,z3,z4,z21,z6]),(0,[z1,z2,z593,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z594,z6]),(0,[z1,z330,z2,z3,z4,z7,z6])],[(0,[z1,z2,z3,z4,z7,z595,z6]),(1,[z1,z2,z3,z4,z7,z76]),(1,[z68,z1,z2,z3,z7,z69])],[(0,[z1,z2,z3,z596,z4,z7,z6]),(0,[z1,z2,z3,z4,z597,z7,z6]),(0,[z1,z2,z3,z4,z598,z7,z6])],[(0,[z1,z2,z3,z4,z7,z599,z6]),(0,[z157,z36,z1,z2,z3,z7,z6]),(0,[z1,z2,z3,z4,z150,z23,z6])],[(0,[z600,z1,z2,z3,z4,z7,z6]),(0,[z2,z3,z84,z4,z7,z6,z15]),(0,[z1,z2,z3,z4,z7,z601,z6]),(0,[z62,z1,z2,z3,z4,z27,z6])],[(0,[z147,z115,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z46,z7,z6]),(0,[z1,z2,z602,z3,z4,z7,z6]),(0,[z603,z1,z2,z3,z4,z7,z6]),(0,[z36,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z604,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z164,z6]),(0,[z1,z2,z3,z4,z7,z605,z6])],[(0,[z80,z1,z2,z3,z4,z7,z6]),(0,[z1,z606,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z607,z6]),(0,[z75,z68,z1,z2,z3,z4,z7]),(0,[z157,z1,z445,z3,z4,z7,z6])],[(0,[z1,z2,z3,z4,z608,z7,z6]),(0,[z524,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z609]),(0,[z42,z1,z2,z3,z4,z19,z6]),(0,[z1,z2,z3,z4,z610,z7,z6]),(0,[z62,z1,z2,z119,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z54,z6])]],
   [[(0,[z1,z2,z3,z611,z4,z7,z6]),(0,[z1,z2,z3,z612,z4,z7,z6]),(0,[z1,z2,z3,z4,z210,z7,z6])],[(0,[z1,z2,z3,z4,z613,z7,z6]),(0,[z1,z2,z3,z4,z7,z57,z6]),(0,[z1,z614,z2,z3,z4,z7,z6])],[(0,[z115,z2,z3,z4,z7,z57,z6]),(0,[z1,z2,z3,z4,z615,z7,z6]),(0,[z616,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z617,z6]),(1,[z53,z1,z2,z3,z54,z6]),(0,[z1,z618,z2,z3,z4,z7,z6])],[(0,[z619,z1,z2,z3,z4,z7,z6]),(0,[z114,z131,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z620,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z621]),(0,[z1,z2,z3,z4,z7,z6,z622])],[(0,[z1,z2,z3,z4,z7,z623,z6]),(0,[z624,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z625,z7,z6]),(1,[z2,z3,z4,z316,z7,z6]),(1,[z174,z1,z2,z3,z4,z6]),(0,[z68,z1,z2,z3,z4,z7,z187])],[(0,[z22,z1,z2,z3,z4,z7,z249]),(1,[z64,z1,z142,z4,z7,z6]),(1,[z1,z2,z4,z234,z7,z6]),(0,[z1,z626,z2,z3,z4,z7,z6]),(0,[z157,z1,z126,z3,z4,z7,z6]),(1,[z1,z2,z3,z4,z138,z6])],[(0,[z627,z1,z2,z3,z4,z7,z6]),(0,[z1,z213,z2,z3,z4,z7,z35]),(0,[z628,z1,z2,z3,z4,z7,z6])],[(0,[z80,z1,z2,z84,z4,z7,z6])]],
   [[(0,[z1,z2,z3,z4,z7,z301,z6]),(0,[z1,z2,z3,z4,z629,z7,z6]),(0,[z1,z2,z3,z4,z630,z7,z6])],[(0,[z94,z131,z2,z3,z4,z7,z6]),(0,[z33,z1,z2,z3,z4,z7,z164])],[(0,[z1,z2,z631,z3,z4,z7,z6]),(0,[z22,z1,z115,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z632,z7,z6]),(0,[z1,z2,z3,z4,z7,z633,z6]),(0,[z309,z1,z2,z3,z4,z7,z6]),(0,[z53,z1,z63,z2,z3,z4,z6]),(0,[z1,z213,z3,z4,z7,z23,z6]),(0,[z157,z1,z2,z3,z59,z7,z6]),(0,[z634,z1,z2,z3,z4,z7,z6])],[(0,[z204,z131,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z635]),(0,[z1,z2,z3,z4,z7,z465,z6])],[(0,[z1,z2,z3,z636,z4,z7,z6]),(0,[z157,z64,z1,z2,z4,z7,z6]),(0,[z1,z637,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z504,z6])],[(0,[z1,z2,z3,z638,z4,z7,z6]),(0,[z157,z1,z2,z3,z7,z54,z6]),(0,[z1,z2,z3,z4,z639,z7,z6])],[(0,[z640,z1,z2,z3,z4,z7,z6]),(0,[z157,z1,z2,z3,z210,z7,z6]),(0,[z1,z2,z3,z4,z43,z7,z6])],[(0,[z75,z22,z1,z3,z4,z7,z6]),(0,[z131,z1,z2,z3,z4,z7,z15]),(0,[z641,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z642,z7,z6]),(0,[z1,z643,z2,z3,z4,z7,z6])]],
   [[(0,[z131,z41,z2,z3,z4,z7,z6]),(0,[z64,z1,z2,z377,z4,z7,z6]),(0,[z1,z2,z3,z4,z25,z160,z7]),(0,[z1,z2,z3,z644,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z100,z6])],[(0,[z94,z1,z2,z3,z4,z7,z15]),(0,[z1,z2,z3,z59,z4,z27,z6]),(0,[z1,z2,z3,z4,z645,z7,z6])],[(0,[z41,z2,z3,z4,z7,z6,z15]),(0,[z355,z1,z2,z4,z160,z7,z6])],[(0,[z1,z2,z3,z4,z7,z6,z459]),(0,[z1,z2,z3,z646,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z647,z6]),(0,[z648,z1,z2,z3,z4,z7,z6]),(0,[z1,z330,z2,z3,z4,z7,z16])],[(0,[z1,z2,z3,z4,z7,z649,z6]),(0,[z36,z1,z159,z3,z4,z7,z6]),(0,[z1,z2,z3,z26,z4,z7,z6])],[(1,[z1,z2,z3,z4,z7,z6]),(1,[z1,z2,z163,z4,z7,z164]),(0,[z650,z1,z2,z3,z4,z7,z6])],[(0,[z1,z63,z2,z3,z4,z57,z6]),(1,[z1,z2,z3,z59,z158,z6])],[(0,[z42,z1,z63,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z348,z6])]],
   [[(1,[z399,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z651,z6]),(0,[z1,z2,z652,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z20,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z134]),(0,[z1,z653,z2,z3,z4,z7,z6])],[(0,[z654,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z44]),(0,[z655,z1,z2,z3,z4,z7,z6])],[(0,[z1,z2,z3,z4,z7,z656,z6]),(0,[z1,z2,z3,z657,z4,z7,z6]),(0,[z658,z1,z2,z3,z4,z7,z6]),(0,[z1,z65,z377,z3,z4,z7,z6]),(0,[z1,z2,z3,z659,z4,z7,z6]),(0,[z1,z3,z271,z4,z160,z7,z6]),(0,[z75,z1,z2,z163,z3,z4,z7]),(0,[z1,z2,z3,z4,z7,z660,z6])],[(0,[z661,z1,z2,z3,z4,z7,z6]),(0,[z228,z2,z3,z229,z4,z7,z6]),(1,[z131,z2,z3,z4,z7,z35]),(0,[z1,z662,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z118,z6])],[(0,[z1,z663,z2,z3,z4,z7,z6]),(0,[z53,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z664])],[(0,[z1,z2,z3,z4,z7,z472,z6]),(0,[z1,z2,z3,z665,z4,z7,z6]),(0,[z125,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z666,z6]),(0,[z1,z2,z3,z4,z7,z6,z667])],[(0,[z1,z2,z119,z3,z4,z27,z6])],[(0,[z668,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z669,z7,z6])]],
   [[(0,[z1,z2,z3,z4,z7,z670,z6]),(0,[z671,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z672]),(0,[z33,z307,z2,z3,z4,z7,z6]),(0,[z1,z330,z2,z3,z4,z7,z45])],[(0,[z673,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z674,z6]),(0,[z1,z675,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z160,z7,z6]),(0,[z676,z1,z2,z3,z4,z7,z6]),(0,[z677,z1,z2,z3,z4,z7,z6])],[(0,[z80,z1,z2,z3,z4,z301,z6]),(0,[z41,z1,z2,z347,z4,z7,z6]),(0,[z1,z678,z2,z3,z4,z7,z6]),(0,[z1,z2,z679,z3,z4,z7,z6]),(0,[z1,z2,z3,z59,z158,z7,z6])],[(0,[z680,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z15,z97]),(0,[z681,z1,z2,z3,z4,z7,z6]),(0,[z62,z1,z2,z3,z4,z54,z6]),(0,[z1,z2,z3,z27,z7,z504,z6]),(0,[z1,z2,z3,z4,z682,z7,z6]),(0,[z1,z2,z3,z4,z7,z683,z6]),(0,[z1,z2,z3,z4,z7,z6,z684]),(0,[z1,z2,z685,z3,z4,z7,z6])],[(0,[z41,z2,z347,z3,z4,z7,z6]),(0,[z1,z2,z3,z205,z4,z7,z6]),(0,[z1,z2,z3,z686,z4,z7,z6]),(0,[z1,z2,z3,z687,z4,z7,z6])],[(0,[z1,z2,z3,z4,z688,z7,z6]),(0,[z1,z2,z3,z689,z4,z7,z6]),(0,[z75,z1,z3,z4,z7,z6,z218])],[(0,[z114,z1,z2,z3,z4,z5,z6]),(0,[z690,z1,z2,z3,z4,z7,z6]),(0,[z68,z1,z2,z3,z4,z184,z6])],[(1,[z1,z2,z3,z4,z420,z6]),(0,[z1,z691,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z692])]],
   [[(0,[z2,z3,z229,z4,z247,z7,z6]),(0,[z131,z228,z2,z3,z4,z7,z6]),(0,[z1,z693,z2,z3,z4,z7,z6]),(0,[z0,z1,z2,z3,z4,z7,z539]),(0,[z1,z2,z3,z694,z4,z7,z6]),(0,[z68,z1,z2,z3,z4,z7,z69]),(0,[z1,z2,z3,z4,z695,z7,z6])],[(0,[z1,z2,z347,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z696,z7,z6]),(0,[z1,z2,z3,z4,z43,z54,z6]),(1,[z1,z2,z4,z7,z465,z6]),(0,[z1,z2,z3,z4,z158,z6,z16]),(0,[z1,z2,z3,z89,z4,z7,z6]),(0,[z1,z2,z3,z4,z43,z7,z16])],[(0,[z115,z2,z347,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z539]),(0,[z1,z2,z3,z4,z234,z7,z6]),(0,[z697,z1,z2,z3,z4,z7,z6]),(0,[z1,z2,z119,z3,z4,z7,z6])],[(0,[z204,z75,z1,z3,z4,z7,z6]),(0,[z1,z2,z698,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z699,z7,z6]),(0,[z1,z700,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z43,z57,z6]),(0,[z1,z701,z2,z3,z4,z7,z6])],[(0,[z1,z2,z3,z229,z4,z7,z6]),(0,[z147,z1,z2,z3,z4,z46,z6]),(0,[z1,z159,z3,z142,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z702,z6]),(0,[z62,z1,z2,z4,z7,z118,z6]),(0,[z33,z1,z2,z4,z7,z6,z97])],[(0,[z115,z2,z3,z229,z4,z7,z6]),(0,[z1,z2,z3,z4,z703,z7,z6]),(0,[z1,z2,z3,z4,z7,z6,z704])],[(0,[z1,z2,z3,z4,z705,z7,z6]),(0,[z1,z2,z3,z4,z7,z187,z15]),(0,[z706,z1,z2,z3,z4,z7,z6])],[(0,[z114,z2,z3,z4,z5,z7,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z1,z2,z3,z707,z7,z6]),(0,[z1,z2,z3,z4,z7,z708]),(0,[z1,z709,z2,z3,z4,z6]),(0,[z2,z3,z205,z221,z4,z7]),(0,[z1,z2,z3,z710,z4,z7])],[(0,[z1,z2,z3,z4,z7,z711]),(0,[z1,z2,z712,z4,z7,z6]),(0,[z1,z2,z4,z7,z713,z97])],[(0,[z1,z714,z3,z4,z7,z6]),(0,[z94,z2,z3,z4,z7,z715]),(0,[z1,z2,z3,z4,z7,z716]),(0,[z355,z36,z1,z2,z7,z6]),(0,[z63,z3,z4,z19,z20,z6]),(1,[z1,z2,z3,z717,z6])],[(0,[z1,z2,z3,z4,z301,z328]),(0,[z1,z2,z3,z4,z718,z6]),(0,[z2,z3,z4,z7,z715,z15]),(0,[z719,z1,z2,z3,z7,z6]),(0,[z720,z2,z3,z4,z7,z6])],[(0,[z1,z2,z3,z721,z7,z6]),(0,[z41,z2,z244,z4,z7,z6]),(0,[z154,z2,z3,z4,z7,z6]),(0,[z42,z1,z455,z3,z4,z6]),(0,[z1,z2,z3,z89,z162,z7]),(0,[z722,z2,z3,z4,z7,z6])],[(0,[z1,z2,z3,z57,z504,z6]),(0,[z723,z1,z3,z4,z7,z6]),(0,[z299,z2,z3,z4,z7,z15]),(0,[z1,z2,z3,z724,z7,z6])],[(0,[z1,z2,z3,z725,z7,z6]),(0,[z42,z2,z3,z4,z20,z6]),(0,[z53,z1,z2,z3,z504,z6])],[(0,[z1,z2,z3,z4,z7,z726]),(0,[z1,z2,z3,z4,z95,z35]),(0,[z1,z2,z3,z4,z6,z727]),(0,[z1,z728,z3,z4,z7,z6]),(0,[z1,z2,z119,z27,z504,z6]),(0,[z1,z2,z4,z43,z465,z6])]],
   [[(0,[z729,z1,z2,z3,z4,z7]),(0,[z1,z2,z3,z4,z6,z730]),(0,[z1,z2,z4,z24,z234,z6]),(0,[z1,z731,z3,z4,z7,z6]),(0,[z39,z1,z2,z3,z54,z6]),(0,[z732,z2,z3,z4,z7,z6])],[(0,[z1,z2,z3,z4,z733,z6]),(0,[z1,z2,z3,z4,z734,z6]),(0,[z1,z2,z3,z90,z504,z6])],[(0,[z1,z2,z3,z4,z735,z6]),(0,[z736,z1,z126,z3,z4,z6]),(0,[z1,z2,z3,z4,z737,z6])],[(0,[z204,z2,z3,z4,z7,z459]),(0,[z115,z3,z4,z705,z7,z6]),(0,[z1,z2,z738,z4,z7,z6]),(0,[z280,z3,z4,z7,z57,z6]),(0,[z1,z2,z3,z4,z739,z6]),(0,[z740,z2,z3,z4,z7,z6])],[(0,[z1,z2,z3,z4,z7,z6]),(0,[z741,z1,z2,z3,z4,z7]),(0,[z573,z2,z3,z4,z5,z6]),(0,[z1,z377,z742,z4,z7,z6]),(0,[z36,z1,z3,z25,z160,z7]),(0,[z1,z2,z743,z4,z7,z6]),(0,[z1,z2,z3,z744,z7,z6]),(0,[z1,z2,z3,z4,z7,z745]),(0,[z1,z213,z2,z3,z4,z100]),(0,[z746,z2,z3,z4,z7,z6]),(0,[z1,z2,z163,z4,z7,z164]),(0,[z1,z2,z3,z4,z6,z747])],[(0,[z1,z2,z3,z4,z7,z748]),(0,[z1,z2,z3,z4,z7,z749])],[(0,[z73,z213,z2,z3,z4,z7]),(0,[z1,z2,z3,z89,z7,z187])],[(0,[z1,z63,z3,z4,z495,z6]),(0,[z1,z2,z3,z4,z7,z750]),(0,[z34,z2,z3,z4,z86,z6])]],
   [[(0,[z1,z2,z3,z4,z751,z6]),(0,[z1,z2,z3,z4,z752,z6]),(0,[z94,z2,z3,z4,z95,z15]),(0,[z1,z2,z3,z4,z7,z753]),(0,[z562,z1,z2,z3,z54,z6])],[(0,[z115,z2,z3,z4,z60,z6]),(0,[z2,z3,z4,z5,z754,z6]),(0,[z1,z2,z3,z4,z755,z6]),(0,[z756,z2,z3,z4,z7,z6]),(0,[z68,z1,z2,z3,z7,z757]),(0,[z1,z2,z3,z4,z758,z6])],[],[(0,[z1,z759,z2,z3,z4,z6]),(0,[z2,z3,z4,z7,z6,z760])],[(0,[z1,z2,z3,z4,z7,z761]),(0,[z114,z2,z3,z4,z240,z6]),(0,[z458,z2,z3,z4,z7,z15]),(0,[z762,z1,z2,z4,z7,z6]),(1,[z1,z3,z4,z763,z6]),(0,[z1,z2,z3,z4,z45,z747])],[(0,[z322,z2,z3,z4,z7,z15]),(0,[z1,z2,z3,z4,z764,z6]),(0,[z125,z1,z2,z3,z61,z4]),(0,[z1,z2,z3,z765,z7,z6])],[(0,[z204,z3,z4,z7,z6,z44]),(0,[z403,z2,z3,z4,z7,z15]),(0,[z1,z2,z3,z4,z7,z766]),(0,[z1,z2,z3,z767,z7,z6]),(0,[z1,z2,z3,z4,z7,z768]),(0,[z1,z2,z769,z4,z7,z6])],[(0,[z399,z2,z3,z205,z4,z7]),(0,[z1,z2,z3,z205,z155,z7])]],
   [[(0,[z1,z2,z3,z770,z4,z6]),(0,[z1,z2,z3,z771,z7,z6]),(0,[z1,z2,z3,z4,z772,z6])],[(0,[z773,z251,z3,z4,z7,z6]),(0,[z115,z773,z3,z4,z7,z6]),(0,[z2,z3,z229,z688,z7,z6]),(0,[z1,z2,z3,z4,z90,z6]),(0,[z1,z2,z3,z7,z774,z6]),(0,[z1,z2,z163,z4,z7,z713])],[(0,[z2,z3,z4,z775,z7,z6]),(0,[z1,z2,z3,z4,z6,z776]),(0,[z1,z213,z3,z4,z150,z23]),(0,[z62,z1,z2,z4,z465,z6])],[(0,[z1,z2,z3,z777,z7,z6]),(0,[z778,z2,z3,z4,z7,z6]),(0,[z33,z1,z2,z4,z71,z97]),(0,[z1,z2,z59,z158,z465,z6]),(0,[z779,z2,z3,z4,z7,z6])],[],[(0,[z1,z2,z3,z4,z780,z6]),(0,[z114,z2,z3,z4,z5,z6]),(0,[z399,z2,z3,z61,z4,z6]),(0,[z1,z2,z3,z61,z155,z6]),(0,[z2,z3,z4,z24,z316,z6]),(0,[z1,z2,z3,z59,z563,z6])],[(0,[z1,z2,z3,z4,z60,z472]),(0,[z1,z2,z3,z4,z781,z6]),(0,[z2,z4,z316,z234,z7,z6]),(0,[z307,z213,z2,z3,z4,z7]),(0,[z62,z1,z2,z4,z782,z6])],[(0,[z1,z2,z3,z4,z7,z243]),(0,[z354,z1,z2,z4,z118,z6]),(0,[z2,z3,z221,z155,z7,z6]),(0,[z1,z2,z3,z4,z7,z783])]],
   [[(0,[z1,z2,z3,z4,z7,z784]),(0,[z1,z3,z4,z7,z785,z6]),(0,[z131,z2,z3,z4,z95,z6]),(0,[z1,z2,z3,z4,z7,z786]),(0,[z1,z2,z3,z4,z787,z6])],[(0,[z1,z2,z3,z788,z7,z6]),(0,[z1,z3,z4,z7,z6,z789])],[(0,[z1,z2,z3,z4,z790,z6])],[(0,[z80,z2,z712,z4,z7,z6])],[(0,[z1,z2,z791,z4,z7,z6]),(0,[z317,z2,z3,z4,z7,z76]),(0,[z792,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z793]),(0,[z1,z2,z276,z59,z7,z6]),(0,[z1,z2,z3,z4,z794,z6])],[(0,[z147,z2,z3,z777,z7,z6]),(0,[z1,z3,z4,z7,z6,z795]),(0,[z1,z2,z796,z4,z7,z6]),(0,[z1,z159,z126,z3,z7,z6])],[(0,[z1,z2,z3,z4,z5,z539]),(0,[z1,z2,z119,z26,z7,z6]),(0,[z1,z2,z3,z4,z7,z797])],[(0,[z1,z2,z3,z4,z7,z798]),(0,[z1,z2,z799,z4,z7,z6]),(0,[z1,z2,z3,z4,z800,z6]),(0,[z1,z2,z801,z4,z7,z6]),(0,[z1,z2,z3,z4,z802,z6]),(0,[z62,z1,z2,z3,z504,z6]),(0,[z1,z2,z685,z4,z27,z6]),(0,[z1,z2,z3,z4,z7,z713]),(0,[z1,z2,z276,z7,z54,z6]),(0,[z1,z2,z3,z190,z158,z6])]],
   [[(0,[z309,z1,z3,z160,z7,z6]),(0,[z1,z643,z2,z3,z4,z16])],[(0,[z803,z1,z3,z4,z7,z6]),(0,[z627,z2,z3,z4,z7,z15]),(0,[z1,z2,z3,z657,z7,z187]),(0,[z1,z742,z142,z4,z7,z6])],[(0,[z1,z2,z3,z4,z21,z6]),(0,[z1,z2,z3,z4,z24,z6]),(0,[z1,z2,z3,z4,z38,z16])],[(0,[z280,z94,z3,z4,z7,z15]),(0,[z31,z1,z2,z3,z4,z6]),(0,[z2,z3,z4,z7,z6,z804]),(0,[z1,z2,z3,z4,z805,z6])],[(0,[z1,z806,z3,z4,z7,z6]),(0,[z1,z2,z3,z7,z6,z807]),(0,[z1,z2,z3,z4,z7,z808]),(0,[z1,z2,z4,z25,z234,z7]),(0,[z157,z1,z2,z3,z348,z6])],[(0,[z355,z524,z1,z2,z4,z7]),(0,[z1,z296,z2,z3,z4,z16]),(0,[z1,z2,z4,z7,z164,z713])],[(0,[z115,z2,z3,z4,z7,z459]),(0,[z1,z2,z3,z4,z809,z6]),(0,[z810,z2,z3,z4,z7,z6])],[(0,[z1,z2,z811,z4,z7,z6])]],
   [[(0,[z1,z2,z3,z4,z301,z6]),(0,[z1,z812,z2,z3,z4,z6]),(0,[z1,z65,z4,z610,z7,z6]),(0,[z154,z2,z3,z4,z100,z6])],[(0,[z1,z2,z3,z4,z7,z813]),(0,[z1,z2,z3,z4,z420,z243]),(0,[z64,z221,z142,z4,z7,z6])],[(0,[z2,z347,z712,z4,z7,z6]),(0,[z309,z1,z2,z3,z7,z6]),(0,[z1,z2,z3,z4,z814,z6])],[(0,[z815,z2,z3,z4,z7,z6])],[(0,[z2,z3,z4,z816,z7,z6])],[(0,[z1,z2,z817,z4,z7,z6]),(0,[z228,z2,z3,z665,z7,z6]),(0,[z1,z2,z3,z504,z6,z16])],[(0,[z1,z2,z3,z4,z7,z818]),(0,[z324,z2,z3,z4,z7,z6]),(0,[z819,z1,z2,z3,z7,z6]),(0,[z820,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z7,z6,z821])],[(0,[z80,z2,z84,z4,z7,z6]),(0,[z1,z2,z3,z5,z504,z6]),(0,[z822,z1,z2,z3,z4,z7]),(0,[z823,z2,z3,z4,z7,z6]),(0,[z824,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z782,z6]),(0,[z1,z2,z119,z3,z504,z6])]],
   [[(0,[z1,z3,z4,z7,z186,z243]),(0,[z825,z2,z3,z4,z7,z6]),(0,[z1,z2,z163,z274,z4,z7]),(0,[z33,z1,z2,z4,z7,z97]),(0,[z1,z2,z3,z4,z100,z6])],[(0,[z204,z773,z3,z4,z7,z6]),(0,[z1,z2,z3,z826,z7,z6]),(0,[z399,z125,z2,z3,z4,z7])],[(0,[z1,z2,z3,z827,z7,z6]),(0,[z1,z2,z828,z4,z7,z6]),(0,[z1,z2,z3,z4,z25,z7])],[(0,[z1,z2,z3,z4,z829,z6]),(0,[z36,z408,z3,z160,z7,z6]),(0,[z830,z2,z3,z4,z7,z6])],[(0,[z122,z2,z3,z4,z7,z15]),(0,[z1,z2,z3,z4,z831,z6]),(0,[z832,z1,z3,z4,z7,z6]),(0,[z131,z2,z3,z4,z7,z599]),(0,[z833,z2,z3,z4,z7,z6]),(0,[z1,z63,z3,z4,z6,z258]),(0,[z1,z2,z572,z3,z54,z6])],[(0,[z1,z2,z3,z4,z21,z243]),(0,[z2,z3,z4,z7,z6,z715]),(0,[z548,z1,z2,z4,z7,z97]),(0,[z125,z2,z3,z221,z4,z7]),(0,[z213,z2,z3,z4,z7,z44])],[(0,[z1,z2,z3,z4,z139,z328]),(0,[z125,z1,z2,z3,z4,z7]),(0,[z2,z3,z4,z834,z7,z6]),(0,[z2,z3,z4,z835,z7,z6])],[(0,[z1,z2,z3,z4,z7,z836]),(0,[z131,z2,z3,z4,z7,z674]),(0,[z1,z2,z3,z4,z348,z6])]],
   [[(0,[z317,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z837]),(0,[z1,z678,z2,z3,z4,z16]),(0,[z567,z2,z3,z4,z7,z35]),(0,[z1,z63,z3,z4,z19,z6]),(0,[z1,z2,z3,z4,z6,z134]),(0,[z2,z3,z4,z838,z7,z6]),(0,[z839,z2,z3,z4,z7,z6]),(0,[z840,z2,z3,z4,z7,z6])],[(0,[z2,z3,z4,z25,z316,z7]),(0,[z2,z3,z4,z841,z7,z6]),(0,[z2,z3,z4,z20,z7,z432]),(0,[z1,z2,z3,z4,z842,z6])],[(0,[z1,z2,z3,z4,z843,z6]),(0,[z1,z2,z3,z4,z7,z844]),(0,[z147,z2,z3,z247,z46,z6]),(0,[z1,z63,z3,z4,z645,z6]),(1,[z1,z2,z3,z4,z747])],[(0,[z2,z3,z712,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z845]),(0,[z1,z2,z4,z138,z465,z6])],[(0,[z1,z2,z3,z4,z7,z846]),(0,[z1,z2,z3,z847,z7,z6]),(0,[z1,z2,z3,z4,z848,z6]),(0,[z1,z2,z3,z4,z849,z6])],[(0,[z131,z2,z3,z4,z7,z715]),(0,[z355,z36,z1,z160,z7,z6]),(0,[z63,z2,z3,z4,z20,z6])],[(0,[z1,z2,z3,z4,z7,z850]),(0,[z2,z3,z4,z7,z6,z851]),(0,[z1,z2,z37,z362,z7,z6]),(0,[z1,z2,z3,z4,z150,z6]),(0,[z1,z2,z3,z59,z193,z6]),(0,[z33,z1,z2,z4,z7,z713]),(0,[z1,z2,z3,z4,z852,z6])],[(0,[z1,z2,z3,z4,z7,z853]),(0,[z854,z1,z2,z3,z4,z6]),(0,[z154,z2,z3,z4,z184,z6])]],
   [[(0,[z22,z115,z3,z4,z7,z6]),(0,[z1,z2,z3,z855,z7,z6]),(0,[z1,z2,z4,z7,z856,z6]),(0,[z1,z618,z2,z3,z4,z16])],[(0,[z1,z2,z3,z4,z420,z249]),(0,[z1,z2,z3,z4,z857,z6]),(0,[z1,z2,z3,z858,z7,z6])],[(0,[z64,z1,z205,z142,z4,z7]),(0,[z859,z2,z3,z4,z7,z6]),(0,[z53,z1,z2,z3,z717,z6])],[(0,[z36,z174,z1,z3,z160,z6]),(0,[z1,z63,z3,z604,z4,z6]),(0,[z75,z2,z3,z4,z7,z44]),(0,[z1,z213,z3,z4,z532,z7]),(0,[z157,z1,z2,z568,z7,z6])],[(0,[z1,z2,z3,z4,z860,z6]),(0,[z1,z2,z3,z4,z7,z81]),(0,[z1,z2,z3,z4,z861,z6]),(0,[z1,z2,z3,z4,z862,z6])],[(1,[z773,z3,z4,z7,z6]),(0,[z1,z2,z3,z863,z4,z6]),(0,[z1,z864,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z865])],[(0,[z1,z2,z3,z4,z866,z7]),(0,[z867,z1,z2,z3,z4,z6])],[(0,[z2,z3,z229,z777,z7,z6]),(0,[z408,z2,z4,z234,z7,z6]),(0,[z1,z2,z3,z4,z868,z6]),(0,[z1,z2,z3,z4,z184,z6])]],
   [[(0,[z2,z773,z3,z4,z7,z6]),(0,[z1,z3,z4,z7,z6,z186]),(0,[z1,z2,z3,z4,z869,z6]),(0,[z228,z2,z3,z4,z7,z459]),(0,[z1,z2,z3,z4,z7,z870])],[(0,[z1,z2,z871,z4,z7,z6]),(0,[z1,z2,z3,z4,z872,z7]),(0,[z1,z65,z585,z4,z7,z6]),(0,[z68,z1,z2,z3,z196,z7])],[(0,[z22,z3,z4,z7,z6,z44]),(0,[z1,z2,z742,z4,z7,z6]),(0,[z1,z2,z3,z4,z873,z6]),(0,[z1,z3,z765,z160,z7,z6]),(0,[z1,z63,z3,z4,z763,z6]),(0,[z33,z1,z2,z644,z4,z7])],[(0,[z706,z2,z3,z4,z7,z35]),(0,[z1,z159,z3,z694,z7,z6]),(0,[z1,z2,z4,z138,z118,z6]),(0,[z2,z3,z4,z874,z7,z6]),(0,[z1,z2,z3,z89,z7,z757])],[(0,[z2,z3,z84,z4,z7,z81]),(0,[z1,z2,z3,z4,z875,z6]),(0,[z1,z2,z3,z4,z6,z876])],[(0,[z131,z2,z3,z4,z7,z338]),(0,[z1,z2,z3,z4,z877,z6]),(0,[z1,z3,z4,z733,z6,z186]),(0,[z309,z1,z126,z3,z7,z6]),(0,[z878,z1,z2,z3,z7,z6])],[(0,[z1,z2,z3,z4,z879,z6])],[(0,[z1,z2,z3,z4,z880,z6]),(0,[z1,z2,z3,z205,z4,z7]),(0,[z307,z2,z3,z4,z71,z6]),(0,[z1,z2,z3,z4,z43,z747])]],
   [[(0,[z114,z2,z3,z4,z7,z539]),(0,[z1,z2,z3,z4,z207,z6]),(0,[z2,z3,z4,z95,z6,z15])],[(0,[z881,z1,z2,z4,z7,z6]),(0,[z1,z2,z882,z4,z7,z6]),(0,[z1,z2,z4,z57,z465,z6]),(0,[z559,z1,z2,z3,z7,z69]),(0,[z1,z3,z271,z765,z7,z6]),(0,[z883,z2,z3,z4,z7,z6]),(0,[z75,z1,z2,z3,z4,z134]),(0,[z1,z2,z4,z782,z118,z6]),(0,[z1,z2,z59,z4,z465,z6])],[(0,[z22,z115,z3,z4,z420,z6]),(0,[z1,z2,z3,z4,z6,z884]),(0,[z885,z2,z3,z4,z7,z6]),(0,[z1,z886,z2,z3,z4,z6]),(0,[z887,z1,z2,z3,z4,z7])],[(0,[z80,z2,z84,z4,z301,z6]),(0,[z1,z2,z3,z4,z7,z888]),(1,[z2,z3,z4,z754,z6]),(0,[z2,z3,z61,z221,z4,z6]),(0,[z39,z1,z2,z4,z118,z6]),(0,[z1,z2,z3,z7,z757,z69])],[(0,[z700,z2,z3,z4,z57,z6])],[(0,[z228,z2,z3,z229,z7,z6]),(0,[z1,z2,z3,z4,z46,z459]),(0,[z1,z2,z3,z61,z4,z6]),(0,[z889,z2,z3,z4,z7,z6])],[(0,[z1,z2,z3,z4,z890,z6]),(0,[z157,z1,z2,z210,z7,z6]),(0,[z1,z2,z3,z4,z891,z6]),(0,[z892,z2,z3,z4,z7,z6])],[(0,[z408,z2,z3,z4,z7,z6]),(0,[z1,z893,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z6,z894]),(0,[z408,z524,z2,z3,z4,z7]),(0,[z1,z2,z3,z4,z7,z789])]],
   [[(0,[z36,z1,z3,z160,z7,z6])],[(0,[z131,z2,z3,z4,z7,z297]),(0,[z1,z2,z3,z4,z60,z6]),(0,[z1,z2,z3,z4,z895,z6]),(0,[z1,z65,z126,z4,z7,z6]),(0,[z355,z408,z2,z4,z7,z6]),(0,[z896,z126,z3,z4,z7,z6])],[(0,[z2,z3,z4,z247,z7,z459]),(0,[z345,z2,z3,z4,z43,z6])],[(0,[z147,z2,z3,z247,z7,z6]),(0,[z897,z2,z3,z4,z7,z6])],[(0,[z73,z2,z3,z4,z7,z6]),(0,[z36,z3,z316,z160,z7,z6]),(0,[z1,z2,z4,z7,z6,z898]),(0,[z42,z1,z3,z4,z88,z6]),(0,[z1,z2,z3,z4,z7,z432]),(0,[z1,z2,z899,z4,z7,z6]),(0,[z1,z2,z119,z4,z563,z6])],[(0,[z1,z2,z4,z7,z6,z900]),(0,[z64,z31,z1,z142,z4,z6]),(0,[z174,z1,z2,z3,z4,z25]),(0,[z1,z2,z3,z717,z54,z6])],[(0,[z22,z115,z3,z4,z21,z6]),(0,[z1,z2,z3,z4,z43,z656]),(0,[z355,z1,z126,z4,z7,z6]),(0,[z1,z2,z4,z7,z6,z901]),(0,[z1,z902,z2,z3,z4,z6]),(0,[z1,z2,z72,z4,z118,z6]),(0,[z1,z2,z3,z903,z4,z6])],[(0,[z1,z2,z3,z4,z904,z6]),(0,[z1,z2,z3,z4,z905,z6]),(0,[z1,z2,z3,z4,z6,z906]),(0,[z1,z213,z3,z443,z4,z7]),(0,[z1,z2,z3,z4,z907,z6])]],
   [[(0,[z204,z2,z3,z4,z420,z6]),(0,[z1,z2,z3,z908,z7,z6]),(0,[z1,z2,z3,z4,z7,z909]),(0,[z1,z2,z4,z27,z782,z6]),(0,[z910,z2,z3,z4,z7,z6])],[(0,[z1,z773,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z911]),(0,[z355,z1,z159,z2,z7,z6]),(0,[z1,z3,z4,z19,z763,z6])],[(0,[z1,z2,z3,z4,z6,z912]),(0,[z94,z2,z3,z4,z7,z15])],[(0,[z1,z2,z3,z4,z913,z6]),(0,[z1,z2,z3,z4,z914,z6]),(0,[z1,z2,z4,z767,z7,z6])],[(0,[z1,z2,z3,z4,z915,z6]),(0,[z1,z916,z2,z3,z4,z6]),(0,[z198,z2,z3,z4,z57,z6]),(0,[z1,z2,z3,z4,z917,z6]),(0,[z2,z3,z4,z7,z6,z918])],[(0,[z280,z1,z3,z4,z7,z6]),(0,[z1,z445,z3,z4,z7,z6]),(0,[z64,z399,z142,z4,z7,z6]),(0,[z31,z2,z3,z221,z4,z6]),(0,[z62,z1,z2,z4,z118,z6]),(0,[z1,z2,z4,z7,z919,z6])],[(0,[z1,z2,z3,z4,z7,z920]),(0,[z921,z1,z2,z3,z7,z6])],[(0,[z41,z2,z347,z4,z7,z6]),(0,[z2,z3,z4,z777,z7,z6]),(0,[z1,z2,z3,z4,z95,z6]),(0,[z1,z159,z3,z765,z7,z6]),(0,[z922,z2,z3,z4,z7,z6]),(0,[z75,z1,z40,z3,z4,z7]),(0,[z410,z213,z3,z4,z7,z23])]],
   [[(0,[z1,z2,z3,z4,z301,z81]),(0,[z1,z2,z3,z4,z923,z6]),(0,[z1,z2,z3,z4,z7,z924]),(0,[z925,z2,z3,z4,z7,z6])],[],[(0,[z1,z2,z3,z926,z7,z6]),(0,[z1,z2,z3,z26,z7,z6]),(1,[z1,z2,z4,z782,z6]),(0,[z1,z2,z3,z4,z7,z757])],[(0,[z399,z2,z3,z155,z7,z6]),(0,[z927,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z928,z7,z6]),(0,[z75,z73,z2,z3,z4,z7]),(0,[z1,z213,z2,z3,z4,z134]),(0,[z929,z2,z3,z4,z7,z6])],[(0,[z204,z75,z3,z4,z7,z15]),(0,[z1,z2,z930,z4,z7,z6]),(0,[z307,z2,z3,z4,z7,z6]),(0,[z309,z2,z3,z221,z7,z6]),(0,[z1,z126,z3,z4,z7,z6]),(0,[z317,z63,z3,z4,z19,z6])],[(0,[z22,z773,z3,z4,z7,z6]),(0,[z931,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z932]),(0,[z933,z1,z2,z4,z7,z6]),(0,[z345,z2,z3,z4,z6,z16])],[(0,[z544,z2,z3,z4,z57,z6]),(0,[z1,z2,z3,z4,z7,z934]),(0,[z1,z2,z3,z935,z7,z6]),(0,[z1,z2,z3,z259,z54,z6])],[(0,[z1,z2,z3,z4,z7,z936]),(0,[z80,z2,z84,z4,z7,z81]),(0,[z2,z3,z4,z57,z6,z539]),(0,[z1,z2,z37,z3,z348,z6])]],
   [[(0,[z2,z3,z221,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z937]),(0,[z1,z2,z3,z4,z938,z6]),(1,[z2,z3,z4,z7,z715]),(0,[z1,z2,z3,z939,z7,z6]),(0,[z355,z1,z65,z4,z7,z6]),(0,[z1,z940,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z717,z6])],[(0,[z941,z2,z3,z4,z7,z6]),(0,[z942,z2,z3,z4,z7,z6]),(0,[z1,z943,z3,z4,z7,z6]),(0,[z1,z944,z3,z4,z7,z6])],[(0,[z1,z2,z3,z4,z7,z249]),(0,[z204,z305,z3,z4,z7,z6]),(0,[z31,z1,z2,z3,z205,z4]),(0,[z2,z3,z4,z7,z945,z6])],[(0,[z2,z347,z286,z4,z7,z6]),(0,[z499,z1,z2,z3,z54,z6]),(0,[z1,z330,z2,z3,z4,z16])],[(0,[z1,z2,z3,z4,z946,z6]),(0,[z309,z125,z1,z2,z3,z7]),(0,[z36,z524,z1,z3,z160,z7]),(0,[z947,z2,z3,z4,z7,z6])],[(0,[z948,z1,z2,z3,z4,z7]),(0,[z114,z2,z3,z4,z754,z6]),(0,[z408,z2,z3,z4,z24,z6]),(0,[z1,z2,z3,z949,z7,z6]),(0,[z1,z2,z3,z158,z717,z6])],[(0,[z1,z950,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z459]),(0,[z2,z3,z4,z57,z15,z16]),(0,[z42,z1,z2,z3,z4,z76]),(0,[z75,z1,z3,z4,z7,z218])],[(0,[z1,z2,z951,z4,z7,z6]),(0,[z1,z2,z3,z4,z952,z6]),(0,[z1,z213,z3,z4,z23,z134]),(0,[z157,z1,z2,z4,z283,z6]),(0,[z1,z2,z3,z4,z953,z6])]],
   [[(0,[z157,z1,z2,z437,z7,z6]),(0,[z954,z2,z3,z4,z7,z6])],[(0,[z355,z1,z142,z4,z7,z6]),(0,[z1,z213,z3,z4,z7,z258]),(0,[z157,z1,z126,z210,z7,z6]),(0,[z307,z2,z3,z4,z7,z97])],[(0,[z1,z2,z955,z4,z7,z6]),(0,[z42,z1,z3,z4,z649,z6]),(0,[z1,z2,z3,z4,z956,z6]),(0,[z307,z2,z3,z4,z7,z164]),(0,[z1,z2,z3,z4,z43,z683])],[(0,[z94,z3,z4,z7,z186,z15]),(0,[z2,z3,z4,z7,z957,z6])],[(0,[z309,z1,z2,z3,z61,z6]),(0,[z1,z2,z3,z7,z6,z757])],[(0,[z204,z626,z3,z4,z7,z6]),(0,[z1,z2,z3,z958,z7,z6]),(0,[z1,z2,z3,z4,z7,z959]),(0,[z1,z438,z2,z3,z4,z16]),(0,[z1,z2,z3,z960,z7,z6]),(0,[z1,z2,z3,z961,z7,z6]),(0,[z73,z2,z3,z4,z7,z187])],[(0,[z1,z2,z3,z4,z7,z472]),(1,[z2,z3,z4,z95,z15]),(0,[z1,z3,z4,z6,z186,z894]),(0,[z355,z1,z2,z4,z7,z6])],[(0,[z204,z487,z3,z4,z7,z6]),(0,[z962,z1,z2,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z963]),(0,[z964,z2,z3,z4,z7,z6])]],
   [[(0,[z34,z2,z3,z4,z7,z6]),(0,[z280,z1,z3,z4,z7,z16]),(0,[z3,z4,z7,z6,z186,z44]),(0,[z965,z2,z3,z4,z7,z6]),(0,[z966,z2,z3,z4,z7,z6]),(0,[z967,z2,z3,z4,z7,z6])],[(0,[z2,z3,z4,z608,z7,z15]),(0,[z1,z902,z126,z3,z4,z6]),(0,[z1,z2,z3,z7,z504,z6])],[(0,[z2,z3,z777,z247,z7,z6]),(0,[z1,z2,z3,z4,z968,z6]),(0,[z1,z2,z119,z106,z4,z6]),(0,[z2,z3,z4,z20,z7,z76]),(0,[z1,z2,z3,z4,z969,z6])],[(0,[z1,z2,z3,z4,z970,z6]),(0,[z1,z2,z3,z4,z7,z971]),(0,[z115,z2,z3,z4,z420,z6]),(0,[z1,z2,z4,z5,z465,z6])],[(0,[z1,z2,z3,z4,z972,z6]),(0,[z1,z2,z3,z4,z973,z6]),(0,[z1,z2,z3,z4,z974,z6])],[(0,[z1,z2,z3,z975,z7,z6]),(0,[z1,z2,z3,z976,z7,z6]),(0,[z36,z1,z126,z3,z7,z6]),(0,[z408,z2,z3,z4,z25,z7]),(0,[z1,z2,z3,z4,z7,z977])],[(0,[z1,z2,z3,z4,z978,z7]),(0,[z1,z2,z3,z4,z7,z979]),(0,[z114,z280,z3,z4,z7,z6]),(0,[z1,z2,z4,z7,z6,z713]),(0,[z980,z2,z3,z4,z7,z6]),(0,[z981,z2,z3,z4,z7,z6])],[(0,[z1,z2,z192,z364,z7,z6])]],
   [[(0,[z1,z2,z3,z4,z982,z6]),(0,[z0,z2,z3,z4,z754,z6]),(0,[z199,z2,z3,z4,z57,z6]),(0,[z983,z1,z126,z3,z4,z7]),(0,[z73,z2,z3,z4,z100,z6])],[],[(0,[z1,z2,z3,z4,z7,z747])],[(0,[z75,z1,z2,z3,z4,z86]),(0,[z1,z2,z3,z4,z86,z6])],[(0,[z36,z1,z3,z765,z7,z6]),(0,[z1,z2,z3,z4,z24,z25])],[(0,[z1,z2,z3,z4,z7,z539]),(0,[z280,z1,z3,z4,z7,z45])],[(1,[z2,z3,z4,z57,z539]),(0,[z213,z3,z4,z7,z23,z44]),(0,[z1,z2,z4,z465,z6,z16])],[(0,[z1,z2,z3,z4,z984,z6])]],
   [[(0,[z1,z2,z3,z4,z21,z249]),(0,[z1,z63,z3,z4,z19,z432]),(0,[z985,z2,z3,z4,z7,z6])],[(0,[z1,z2,z3,z4,z7,z986]),(0,[z355,z2,z4,z316,z7,z6])],[(0,[z1,z159,z3,z271,z7,z6]),(0,[z1,z2,z3,z4,z7,z987])],[(0,[z410,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z988,z6]),(0,[z1,z2,z3,z4,z7,z989]),(0,[z990,z2,z3,z4,z7,z6]),(0,[z1,z63,z2,z3,z4,z76]),(0,[z157,z1,z2,z119,z54,z6]),(0,[z1,z2,z3,z7,z187,z757])],[(0,[z1,z2,z3,z4,z7,z328]),(0,[z1,z2,z3,z4,z991,z6]),(0,[z1,z159,z3,z501,z7,z6]),(0,[z62,z1,z2,z612,z4,z6])],[(0,[z345,z2,z3,z4,z7,z6]),(0,[z125,z31,z1,z2,z3,z4]),(0,[z53,z1,z2,z3,z171,z6])],[(0,[z1,z2,z3,z4,z7,z992]),(0,[z22,z115,z3,z4,z7,z243]),(0,[z2,z3,z4,z7,z57,z539]),(0,[z64,z1,z126,z4,z7,z6]),(0,[z1,z2,z993,z4,z7,z6]),(0,[z42,z1,z3,z4,z11,z6]),(0,[z1,z2,z3,z4,z283,z6])],[(0,[z548,z2,z84,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z273]),(0,[z1,z2,z3,z4,z7,z994]),(0,[z1,z2,z3,z4,z995,z6]),(0,[z1,z2,z3,z59,z475,z6])]],
   [[(0,[z1,z2,z3,z4,z996,z6]),(0,[z1,z997,z2,z3,z4,z6]),(0,[z1,z65,z377,z4,z7,z6]),(0,[z1,z998,z2,z3,z4,z7])],[(0,[z1,z2,z3,z4,z7,z999]),(0,[z1,z2,z496,z4,z7,z164]),(0,[z1000,z2,z3,z4,z7,z6]),(0,[z524,z1,z2,z4,z234,z7]),(0,[z1,z2,z3,z4,z43,z702]),(0,[z33,z307,z2,z4,z7,z97])],[(0,[z1,z2,z3,z4,z1001,z6])],[(0,[z2,z3,z4,z7,z6,z1002]),(0,[z1,z330,z2,z3,z4,z747])],[(0,[z355,z1,z2,z4,z24,z6])],[(0,[z2,z3,z4,z7,z194,z15]),(0,[z360,z2,z3,z4,z7,z15]),(0,[z517,z2,z3,z4,z7,z35]),(0,[z64,z1,z61,z142,z4,z6]),(1,[z1,z2,z4,z7,z713]),(0,[z324,z330,z2,z3,z4,z16]),(0,[z1003,z2,z3,z4,z7,z6])],[(0,[z1004,z2,z3,z4,z7,z6])],[(0,[z1,z2,z1005,z4,z7,z6]),(0,[z1,z3,z4,z7,z789,z218]),(0,[z1,z2,z3,z383,z158,z6]),(0,[z73,z2,z3,z4,z184,z6])]],
   [[(0,[z1,z2,z3,z4,z1006,z6]),(0,[z1,z2,z3,z4,z6,z1007]),(0,[z1,z2,z3,z4,z46,z472]),(0,[z1008,z2,z3,z4,z7,z6])],[(0,[z1,z2,z3,z4,z1009,z6]),(0,[z1,z2,z3,z7,z1010,z6]),(0,[z524,z1,z2,z3,z4,z7]),(0,[z73,z2,z3,z4,z7,z69])],[(0,[z1,z2,z3,z4,z1011,z6]),(0,[z228,z2,z3,z777,z7,z6]),(0,[z1,z2,z3,z4,z1012,z6]),(0,[z75,z1,z3,z4,z7,z789]),(0,[z1,z2,z3,z4,z1013,z6]),(0,[z1,z2,z3,z4,z1014,z7])],[(0,[z1,z2,z3,z4,z1015,z6]),(0,[z1016,z2,z3,z4,z7,z6])],[(0,[z1,z2,z3,z4,z1017,z6]),(0,[z1,z2,z3,z61,z205,z4]),(0,[z697,z1,z2,z3,z4,z16]),(0,[z1,z2,z3,z4,z763,z6]),(0,[z2,z3,z4,z7,z6,z1018])],[(0,[z75,z1,z3,z4,z7,z243]),(0,[z1,z3,z4,z7,z6,z1019]),(0,[z1,z3,z742,z4,z7,z6]),(0,[z1,z2,z3,z4,z1020,z6]),(0,[z1,z2,z3,z4,z7,z76]),(0,[z1,z213,z2,z3,z4,z86]),(0,[z157,z1,z445,z210,z7,z6]),(0,[z68,z1,z2,z3,z7,z69])],[(0,[z115,z3,z4,z495,z7,z6]),(0,[z1,z2,z3,z4,z139,z6]),(0,[z157,z129,z1,z2,z7,z6]),(0,[z1021,z2,z3,z4,z7,z6]),(0,[z34,z2,z3,z4,z71,z6])],[(0,[z550,z2,z3,z4,z7,z15]),(0,[z1,z1022,z3,z4,z7,z6])]],
   [[(0,[z1,z2,z1023,z4,z7,z6]),(0,[z174,z1,z2,z4,z234,z6]),(0,[z983,z1,z2,z3,z4,z7]),(0,[z1,z2,z119,z4,z138,z6])],[(0,[z1,z65,z742,z4,z7,z6]),(0,[z1024,z2,z3,z4,z7,z6]),(0,[z1,z3,z4,z7,z763,z6]),(0,[z1,z1025,z2,z3,z4,z7])],[(0,[z1,z2,z3,z4,z7,z1026]),(0,[z479,z2,z3,z4,z7,z15]),(0,[z1,z2,z3,z1027,z7,z6]),(0,[z1,z2,z3,z4,z1028,z6]),(0,[z1029,z2,z3,z4,z7,z6])],[(0,[z1,z2,z3,z4,z7,z1030]),(0,[z1,z2,z3,z155,z7,z6]),(0,[z1,z2,z3,z4,z1031,z6])],[(0,[z204,z446,z3,z4,z7,z6]),(0,[z1,z2,z3,z1032,z7,z6]),(0,[z355,z1,z2,z4,z25,z7]),(0,[z1,z2,z119,z4,z27,z6])],[(0,[z1,z2,z3,z4,z1033,z6]),(0,[z1,z2,z26,z7,z118,z6]),(0,[z68,z154,z2,z3,z7,z69])],[(0,[z22,z115,z3,z4,z7,z249]),(0,[z115,z3,z515,z4,z7,z6]),(0,[z1,z2,z3,z1034,z4,z7]),(0,[z94,z2,z3,z4,z207,z15]),(0,[z1,z2,z3,z4,z7,z1035]),(0,[z1,z2,z3,z4,z7,z1036]),(0,[z53,z1,z2,z3,z54,z6])],[(0,[z1,z2,z3,z4,z1037,z6]),(0,[z1,z2,z276,z4,z7,z6])]],
   [[(0,[z147,z2,z3,z247,z60,z6]),(0,[z174,z1,z2,z3,z4,z6]),(0,[z1,z3,z4,z7,z23,z789]),(0,[z1,z2,z276,z59,z158,z6]),(0,[z345,z2,z3,z4,z7,z16])],[(0,[z1,z2,z3,z4,z7,z1038]),(0,[z115,z2,z3,z4,z7,z81]),(0,[z64,z1,z142,z4,z7,z6]),(0,[z309,z1,z2,z3,z205,z7]),(0,[z1,z2,z3,z4,z138,z6])],[(0,[z1,z2,z3,z4,z1039,z6]),(0,[z75,z1,z3,z4,z7,z463]),(0,[z1,z2,z3,z4,z754,z6]),(1,[z1,z742,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z1040]),(0,[z1041,z2,z3,z4,z7,z6])],[(0,[z1,z3,z4,z7,z23,z243]),(0,[z41,z2,z712,z4,z7,z6]),(0,[z559,z2,z3,z247,z7,z6]),(0,[z1042,z1,z2,z4,z7,z6])],[(1,[z2,z3,z777,z7,z6])],[(0,[z204,z2,z3,z4,z301,z6]),(0,[z115,z3,z4,z7,z6,z186]),(0,[z1,z2,z3,z4,z7,z1043]),(0,[z1,z2,z3,z4,z1044,z6]),(0,[z1,z1045,z3,z4,z7,z6])],[(0,[z80,z2,z484,z4,z7,z6]),(0,[z1,z2,z1046,z4,z7,z6]),(0,[z1,z3,z1047,z4,z7,z6]),(0,[z1048,z2,z3,z4,z7,z6])],[(0,[z64,z1,z155,z142,z7,z6]),(0,[z1,z2,z3,z4,z629,z45]),(0,[z33,z1,z2,z4,z86,z97])]],
   [[(0,[z157,z1,z2,z669,z7,z6]),(1,[z1,z3,z765,z7,z6])],[(0,[z1,z2,z3,z4,z1049,z6]),(0,[z2,z3,z293,z4,z7,z15])],[(0,[z47,z2,z3,z4,z7,z15]),(0,[z75,z307,z2,z3,z4,z7]),(0,[z1050,z2,z3,z4,z7,z6])],[(0,[z41,z2,z3,z4,z7,z81])],[(0,[z176,z2,z3,z4,z57,z6]),(0,[z1,z213,z3,z4,z7,z789]),(0,[z157,z1,z2,z682,z7,z6])],[(0,[z1,z2,z3,z1051,z7,z6]),(0,[z1,z3,z4,z765,z7,z6]),(0,[z345,z2,z3,z4,z7,z45])],[(0,[z204,z251,z3,z4,z7,z6]),(0,[z309,z1,z159,z3,z7,z6]),(0,[z1,z2,z3,z4,z1052,z6]),(0,[z1,z2,z572,z4,z27,z6])],[(0,[z80,z2,z84,z4,z7,z328]),(1,[z1,z3,z4,z7,z789]),(0,[z68,z73,z2,z3,z7,z69])]],
   [[(0,[z1,z2,z3,z4,z1053,z6]),(0,[z2,z3,z4,z7,z6,z1054])],[(0,[z399,z31,z2,z3,z4,z6]),(0,[z309,z31,z1,z2,z3,z6]),(0,[z1055,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z59,z90,z6]),(0,[z1,z2,z3,z4,z1056,z6])],[(0,[z1057,z1,z2,z3,z4,z6]),(0,[z1,z1058,z3,z4,z7,z6]),(0,[z1,z2,z3,z59,z158,z6])],[(0,[z0,z2,z3,z4,z57,z539])],[(0,[z399,z2,z3,z4,z7,z6]),(0,[z1,z2,z1059,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z1060])],[(0,[z2,z3,z4,z391,z57,z6]),(0,[z1,z2,z3,z7,z717,z6])],[(0,[z1,z2,z4,z1061,z7,z6]),(0,[z1,z1062,z2,z3,z4,z7]),(0,[z1,z2,z3,z4,z6,z1063]),(0,[z1,z2,z4,z1064,z7,z6])],[(0,[z147,z2,z3,z127,z7,z6]),(0,[z115,z2,z3,z4,z7,z243]),(0,[z1,z2,z3,z4,z1065,z6]),(0,[z1,z2,z3,z4,z1066,z6]),(0,[z131,z2,z3,z4,z7,z35]),(0,[z1,z2,z3,z4,z1067,z6]),(0,[z1,z2,z3,z4,z1068,z6]),(0,[z410,z2,z3,z4,z6,z134]),(0,[z792,z126,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z747,z16])]],
   [[],[(0,[z2,z3,z4,z7,z95,z15])],[],[(0,[z1,z2,z3,z4,z60,z459]),(0,[z1,z1069,z3,z4,z7,z6]),(0,[z1070,z2,z3,z4,z7,z6]),(0,[z1,z2,z1071,z4,z7,z6])],[(0,[z1,z1025,z126,z3,z4,z7]),(0,[z157,z1,z2,z59,z118,z6]),(0,[z1072,z1,z2,z3,z4,z7])],[(0,[z147,z2,z3,z247,z7,z459]),(0,[z0,z2,z3,z4,z57,z273]),(0,[z64,z125,z1,z142,z4,z7]),(0,[z410,z2,z3,z4,z150,z6])],[(0,[z1,z2,z3,z4,z7,z1073]),(0,[z1,z2,z1074,z4,z7,z6]),(0,[z75,z1,z3,z4,z7,z530])],[(0,[z1,z2,z3,z4,z7,z1075]),(0,[z188,z2,z3,z4,z7,z15]),(0,[z1,z2,z3,z4,z7,z715]),(0,[z414,z2,z3,z4,z7,z35]),(0,[z1,z2,z3,z4,z1076,z6]),(0,[z1,z2,z119,z26,z27,z6])]],
   [[(0,[z1,z2,z3,z4,z1077,z6]),(0,[z1078,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z1079,z6]),(0,[z1,z2,z3,z4,z1080,z6])],[(0,[z204,z2,z3,z4,z7,z81]),(0,[z80,z2,z84,z4,z139,z6]),(0,[z75,z1,z3,z4,z7,z186]),(0,[z1081,z2,z3,z4,z7,z6]),(0,[z68,z1,z2,z3,z100,z69])],[(0,[z1082,z1,z2,z3,z7,z6]),(0,[z1083,z1,z2,z3,z4,z7]),(0,[z524,z2,z3,z4,z316,z7]),(0,[z524,z174,z1,z2,z3,z4]),(0,[z2,z3,z4,z7,z6,z1084])],[(0,[z1,z2,z3,z4,z420,z6]),(0,[z1085,z1,z2,z3,z7,z6]),(0,[z317,z2,z3,z4,z7,z432])],[(0,[z1,z2,z3,z1086,z4,z6]),(0,[z1,z2,z192,z4,z283,z6])],[(0,[z204,z3,z4,z7,z6,z186]),(0,[z147,z2,z3,z247,z7,z472]),(0,[z1,z2,z4,z7,z465,z6])],[(0,[z1,z2,z3,z4,z1087,z6]),(0,[z157,z1,z2,z77,z7,z6]),(1,[z345,z2,z3,z4,z16])],[(0,[z2,z3,z4,z754,z7,z6]),(0,[z2,z3,z1088,z4,z7,z6]),(0,[z1089,z2,z3,z4,z7,z6])]],
   [[(0,[z1,z2,z3,z4,z1090,z6]),(0,[z115,z2,z3,z4,z301,z6]),(0,[z1,z2,z3,z4,z7,z1091]),(0,[z1,z2,z3,z4,z1092,z6]),(0,[z1,z213,z3,z4,z7,z23])],[(0,[z1,z3,z4,z1093,z7,z6]),(0,[z1,z2,z3,z4,z7,z1094]),(0,[z1,z63,z3,z4,z19,z76]),(0,[z1,z2,z4,z7,z782,z6])],[(0,[z524,z1,z2,z3,z4,z24]),(0,[z1095,z2,z3,z4,z7,z6])],[(0,[z2,z3,z4,z7,z35,z715]),(0,[z1,z2,z3,z4,z7,z1096]),(0,[z1097,z1,z2,z3,z4,z6])],[(0,[z204,z554,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z6,z1098]),(0,[z1099,z2,z3,z4,z7,z6]),(0,[z1,z2,z383,z4,z118,z6]),(0,[z1,z2,z3,z59,z504,z6])],[(1,[z2,z712,z4,z7,z6]),(0,[z1,z2,z3,z4,z95,z15]),(0,[z64,z309,z1,z2,z7,z6]),(0,[z2,z3,z1100,z4,z7,z6]),(0,[z1,z2,z3,z59,z717,z6])],[(0,[z1,z2,z3,z4,z1101,z6]),(0,[z309,z399,z2,z3,z7,z6]),(0,[z2,z3,z4,z6,z44,z134])],[(0,[z1102,z1,z2,z3,z4,z6]),(0,[z736,z1,z2,z3,z4,z6]),(0,[z1,z2,z119,z4,z480,z6]),(0,[z1,z2,z119,z4,z465,z6]),(0,[z1,z2,z3,z4,z1103,z6])]],
   [[(0,[z64,z309,z1,z142,z7,z6]),(0,[z2,z3,z4,z1104,z7,z6]),(0,[z36,z1,z3,z24,z160,z6]),(0,[z42,z1,z560,z3,z4,z6]),(0,[z1105,z2,z3,z4,z7,z6])],[(0,[z2,z3,z4,z20,z7,z6]),(0,[z323,z2,z3,z4,z57,z6]),(0,[z151,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z7,z1106,z6]),(0,[z1,z2,z3,z4,z7,z1107]),(0,[z174,z2,z3,z4,z316,z6])],[(0,[z2,z3,z4,z7,z6,z44]),(0,[z1,z1108,z3,z4,z7,z6]),(0,[z1,z2,z3,z7,z6,z1109]),(0,[z1110,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z7,z1111])],[(0,[z1,z2,z3,z7,z6,z1112]),(0,[z1,z2,z3,z4,z46,z6]),(0,[z31,z1,z2,z3,z155,z6]),(0,[z408,z174,z2,z3,z4,z6]),(0,[z1,z2,z119,z4,z782,z6])],[(0,[z1,z2,z3,z4,z7,z1113]),(0,[z75,z1,z3,z4,z7,z584]),(0,[z1114,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z4,z1115,z6])],[(0,[z1,z2,z3,z4,z1116,z6]),(0,[z309,z1,z65,z2,z7,z6]),(0,[z2,z3,z1117,z4,z7,z6])],[(0,[z204,z2,z3,z4,z60,z6]),(0,[z1,z2,z3,z4,z139,z81]),(0,[z64,z1,z742,z4,z7,z6])],[(0,[z204,z2,z3,z4,z7,z243]),(0,[z2,z712,z84,z4,z7,z6]),(0,[z1,z199,z2,z3,z4,z16]),(0,[z75,z1,z405,z3,z4,z7]),(0,[z157,z1,z2,z7,z365,z6]),(0,[z1,z2,z3,z4,z71,z6]),(0,[z561,z1,z2,z4,z118,z6])]],
   [[(0,[z1,z2,z3,z4,z1118,z6]),(0,[z1,z2,z3,z4,z553,z45]),(0,[z1,z2,z3,z4,z1119,z6]),(0,[z2,z3,z4,z7,z1120,z6]),(0,[z1,z2,z3,z4,z241,z16]),(0,[z2,z3,z4,z150,z6,z44]),(0,[z1,z2,z767,z210,z7,z6]),(0,[z1,z2,z1121,z4,z7,z6]),(0,[z68,z1,z2,z3,z184,z69])],[(0,[z1,z2,z3,z4,z1122,z6]),(0,[z1,z3,z4,z763,z88,z6])],[(0,[z42,z1,z3,z4,z763,z6]),(0,[z75,z1,z2,z3,z4,z100]),(0,[z1,z2,z3,z4,z1123,z6]),(0,[z1,z2,z3,z1124,z7,z6])],[(0,[z505,z2,z3,z4,z5,z6]),(0,[z1,z213,z3,z4,z7,z186])],[(0,[z1,z2,z3,z4,z1125,z6]),(0,[z1,z2,z3,z7,z1126,z6]),(0,[z690,z2,z3,z4,z57,z6]),(0,[z648,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z225,z158,z6]),(0,[z36,z1,z234,z160,z7,z6]),(0,[z1,z2,z3,z4,z43,z92])],[(0,[z1,z2,z3,z4,z57,z539]),(0,[z1,z2,z3,z4,z1127,z6])],[(0,[z1,z2,z3,z4,z7,z1128]),(0,[z1,z2,z3,z4,z7,z1129]),(0,[z1130,z1,z2,z4,z7,z6]),(0,[z1131,z2,z3,z4,z7,z6]),(0,[z1,z2,z3,z43,z504,z6]),(0,[z33,z34,z2,z4,z7,z97])],[(0,[z1,z2,z1132,z4,z7,z6]),(0,[z1,z2,z3,z4,z7,z1133]),(0,[z157,z1,z2,z767,z7,z6])]],
   [[(0,[z1,z2,z4,z7,z6,z1134]),(0,[z1,z2,z602,z4,z27,z6])],[(0,[z1,z2,z3,z4,z1135,z6]),(0,[z157,z1,z691,z2,z7,z6]),(0,[z896,z2,z3,z4,z7,z6]),(0,[z53,z1,z2,z4,z465,z6]),(0,[z1,z2,z3,z4,z43,z45])],[(0,[z1,z2,z3,z4,z1136,z6]),(0,[z1,z2,z4,z7,z1137,z6]),(0,[z1,z345,z2,z3,z4,z16]),(0,[z330,z345,z2,z3,z4,z16])],[(0,[z2,z3,z4,z316,z7,z6]),(0,[z1,z2,z3,z4,z7,z1138]),(0,[z1,z2,z3,z4,z1139,z6]),(0,[z438,z2,z3,z4,z7,z15]),(0,[z157,z1,z159,z65,z7,z6]),(0,[z307,z2,z3,z4,z86,z6])],[(0,[z2,z3,z4,z754,z57,z6]),(0,[z1,z2,z4,z234,z7,z6]),(0,[z1140,z1,z2,z3,z4,z6]),(0,[z355,z174,z1,z2,z4,z6]),(0,[z1,z2,z3,z90,z54,z6]),(1,[z1,z2,z3,z7,z757])],[(0,[z1,z2,z3,z1141,z7,z6]),(0,[z1,z2,z3,z1142,z4,z7]),(0,[z1,z3,z4,z7,z6,z1143]),(0,[z1,z2,z3,z4,z1144,z6])],[(0,[z1,z2,z1145,z4,z7,z6]),(0,[z458,z2,z3,z4,z57,z6]),(0,[z125,z1,z2,z3,z155,z7]),(0,[z1,z2,z3,z4,z1146,z6])],[(0,[z114,z2,z3,z4,z545,z6]),(0,[z1,z2,z3,z4,z1147,z6]),(0,[z0,z2,z3,z4,z57,z6]),(0,[z1148,z2,z3,z4,z7,z6]),(0,[z1,z2,z4,z7,z1149,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 546) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 546).take 538) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1084).take 21) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1105)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [546, 538, 21] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 125).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 125).take 131).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [125, 131] = true :=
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

end PEqualNP.Outside.L_meta_85277

theorem PEqualNP.Outside.L_meta_85277 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941264064 * 2 ^ 32 + 3941132288) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941264064 * 2 ^ 32 + 3941132288) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_85277.solve