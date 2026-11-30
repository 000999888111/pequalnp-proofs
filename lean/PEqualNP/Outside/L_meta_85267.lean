import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_85267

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
  Nat.testBit (3941264040 * 2 ^ 32 + 3938510976) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x04015819b15e036c#64 ++ 0x010056066c5780db#64 ++ 0xbce3f8fff3fe07fd#64 ++ 0xef38fe3ffcff81ff#64 : BitVec 256),
   (0x414cc34454c2d8b4#64 ++ 0x105330d11530b62d#64 ++ 0xff5cc7447cc7f8fe#64 ++ 0xffd731d11f31fe3f#64 : BitVec 256),
   (0x829705868b056d18#64 ++ 0x20a5c161a2c15b46#64 ++ 0xff9f07878f07ff1f#64 ++ 0x7fe7c1e1e3c1ffc7#64 : BitVec 256),
   (0x1be006e80ea836c1#64 ++ 0x06f801ba03aa0db0#64 ++ 0xdfe007f80ff83fe3#64 ++ 0xb7f801fe03fe0ff8#64 : BitVec 256),
   (0x2bfbe8000ff78000#64 ++ 0x8afefa0003fde000#64 ++ 0xebfff8000fffc000#64 ++ 0x3afffe0003fff000#64 : BitVec 256),
   (0x33feb7f760000000#64 ++ 0x4cffadfdd8000000#64 ++ 0xf3fffffff0000000#64 ++ 0x3cfffffffc000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [12, 6]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [13, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x04015819b15e036c 0x010056066c5780db 0xbce3f8fff3fe07fd 0xef38fe3ffcff81ff

def z1 : W := mkw 0x1be006e80ea836c1 0x06f801ba03aa0db0 0xdfe007f80ff83fe3 0xb7f801fe03fe0ff8

def z2 : W := mkw 0x2bfbe8000ff78000 0x8afefa0003fde000 0xebfff8000fffc000 0x3afffe0003fff000

def z3 : W := mkw 0x33feb7f760000000 0x4cffadfdd8000000 0xf3fffffff0000000 0x3cfffffffc000000

def z4 : W := mkw 0x3bfbeee00ff7b481 0x8efefbb803fded20 0xebffff000ffff802 0x3affffc003fffe00

def z5 : W := mkw 0x414cc34454c2d8b4 0x105330d11530b62d 0xff5cc7447cc7f8fe 0xffd731d11f31fe3f

def z6 : W := mkw 0x829705868b056d18 0x20a5c161a2c15b46 0xff9f07878f07ff1f 0x7fe7c1e1e3c1ffc7

def z7 : W := mkw 0x080000000ea03481 0x0200000003a80d20 0x000000000c003802 0x0000000003000e00

def z8 : W := mkw 0x2ffbe8089fff836c 0x8bfefa0227ffe0db 0xeffff8000fffc7fd 0xfbfffe0003fff1ff

def z9 : W := mkw 0x080000080ea836c1 0x0200000203aa0db0 0x0c0000000ff83fe3 0x8300000003fe0ff8

def z10 : W := mkw 0x13e006e000000000 0x04f801b800000000 0xd3e007f800000000 0x34f801fe00000000

def z11 : W := mkw 0x9bf607e60ea17c91 0x26fd81f983a85f24 0x431c07000c01f802 0x10c701c003007e00

def z12 : W := mkw 0x080148000ff78000 0x8200520003fde000 0xa8e3f8000fffc000 0x2a38fe0003fff000

def z13 : W := mkw 0x32b234b320000000 0x4cac8d2cc8000000 0xb0e3f8fff0000000 0x2c38fe3ffc000000

def z14 : W := mkw 0x414c83444480d890 0x105320d111203624 0x431c07000c01f802 0x10c701c003007e00

def z15 : W := mkw 0x0be8c0000ee28000 0x02fa300003b8a000 0xebfcc0000fffc000 0x3aff300003fff000

def z16 : W := mkw 0x1aa004a80a282641 0x06a8012a028a0990 0x00a000b803380701 0x0028002e00ce01c0

def z17 : W := mkw 0x400cc1045042c834 0x100330411410b20d 0x201cc0047007c01c 0x480730011c01f007

def z18 : W := mkw 0x8404159fb0086f7c 0x21010567ec021bdf 0x140007fff0003fff 0xc50001fffc000fff

def z19 : W := mkw 0x615feb4455d7d8b4 0x9857fad11575f62d 0xff5fff447cc7f8fe 0xffd7ffd11f31fe3f

def z20 : W := mkw 0x029605860a002400 0x00a5816182800900 0xff9f07878f003f03 0x3fe7c1e1e3c00fc0

def z21 : W := mkw 0x0000000000000000 0x0000000000000000 0xeb1c00000c07c000 0x3ac700000301f000

def z22 : W := mkw 0x23fea34440000000 0x08ffa8d110000000 0xf3ffff4470000000 0x3cffffd11c000000

def z23 : W := mkw 0x414dcb4455d6d8b4 0x105372d11575b62d 0xffffff447ffff8fe 0xffffffd11ffffe3f

def z24 : W := mkw 0x414c83444480d890 0x105320d111203624 0xff1c07040c07f81e 0x7fc701c10301fe07

def z25 : W := mkw 0x06815c99bb5e276c 0x01a057266ed789db 0xffe3fffffffe3fff 0xfff8ffffffff8fff

def z26 : W := mkw 0x029300000b050000 0x00a4c00002c14000 0xeb9f00000f07c000 0x3ae7c00003c1f000

def z27 : W := mkw 0xabffed868ff7ed18 0xaafffb61a3fdfb46 0xffffff878fffff1f 0x7fffffe1e3ffffc7

def z28 : W := mkw 0x04014808915e036c 0x01005202245780db 0x0c00000003fe07fd 0xc300000000ff81ff

def z29 : W := mkw 0x04011819a11c0348 0x01004606684700d2 0x00a338bb83380701 0x0028ce2ee0ce01c0

def z30 : W := mkw 0x4148c24054c290a4 0x105230901530a429 0xeb5cc0407cc7c0e0 0xbad730101f31f038

def z31 : W := mkw 0xa01fb117e1054918 0x6807ec45f8415246 0x201ff807f007c01c 0x4807fe01fc01f007

def z32 : W := mkw 0xabfbec828ff7a508 0xaafefb20a3fde942 0xebfff8838fffc701 0x3afffe20e3fff1c0

def z33 : W := mkw 0x829304828b052508 0x20a4c120a2c14942 0x0083008383000701 0x0020c020e0c001c0

def z34 : W := mkw 0xbbffefee8fffffd9 0xaefffbfba3fffff6 0xffffffff8fffffff 0xffffffffe3ffffff

def z35 : W := mkw 0x201eb11760000000 0x4807ac45d8000000 0x201ff807f0000000 0x0807fe01fc000000

def z36 : W := mkw 0x3168b27160000000 0x4c5a2c9c58000000 0x0060f87870000000 0x00183e1e1c000000

def z37 : W := mkw 0x829705868b056d18 0x20a5c161a2c15b46 0x4f1c07000f07ff1f 0x53c701c003c1ffc7

def z38 : W := mkw 0x9bf707ee8fad7fd9 0x26fdc1fba3eb5ff6 0xffff07ff8fffffff 0xffffc1ffe3ffffff

def z39 : W := mkw 0x0004010400004810 0x0001004100001204 0x431c07000c01f802 0x10c701c003007e00

def z40 : W := mkw 0x86975d9fbb5f6f7c 0x21a5d767eed7dbdf 0xffffffffffffffff 0xffffffffffffffff

def z41 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z42 : W := mkw 0x0000101120000000 0x0000040448000000 0xb0e3f8fff0000000 0x2c38fe3ffc000000

def z43 : W := mkw 0x5becc7ec5eeafef5 0x16fb31fb17babfbd 0xfffcc7fc7fffffff 0xffff31ff1fffffff

def z44 : W := mkw 0x86971d9fab1d6f58 0x21a5c767eac75bd6 0xffbf3fbf8f3fff1f 0x7fefcfefe3cfffc7

def z45 : W := mkw 0x0be000000ea00000 0x02f8000003a80000 0xcbe000000ff80000 0x32f8000003fe0000

def z46 : W := mkw 0x3bfbeee80fffb6c1 0x8efefbba03ffedb0 0xfffffff80fffffe3 0xbffffffe03fffff8

def z47 : W := mkw 0x281be8000ff78000 0x8a06fa0003fde000 0x281ff8000fffc000 0x0a07fe0003fff000

def z48 : W := mkw 0x400000000480d890 0x1000000001203624 0x000000000c01f802 0x0000000003007e00

def z49 : W := mkw 0x100417f760000000 0x440105fdd8000000 0x100007fff0000000 0x040001fffc000000

def z50 : W := mkw 0x6bffeb445ff7d8b4 0x9afffad117fdf62d 0xffffff447ffff8fe 0xffffffd11ffffe3f

def z51 : W := mkw 0x1be006e00ea03481 0x06f801b803a80d20 0x430007000c003802 0x10c001c003000e00

def z52 : W := mkw 0x201be80001578000 0x8806fa000055e000 0xa8fff80003ffc000 0x2a3ffe0000fff000

def z53 : W := mkw 0x2eb33819ab3d0348 0x8bacce066acf40d2 0x00a338bb83380701 0x0028ce2ee0ce01c0

def z54 : W := mkw 0x2008b01160000000 0x48022c0458000000 0x0000f80070000000 0x00003e001c000000

def z55 : W := mkw 0x63fee34454c2d8b4 0x18ffb8d11530b62d 0xffffff447cc7f8fe 0xffffffd11f31fe3f

def z56 : W := mkw 0x32b637f760000000 0x4cad8dfdd8000000 0x10a33ffff0000000 0x0428cffffc000000

def z57 : W := mkw 0x414cc10454c2c834 0x105330411530b20d 0xeb5cc0047cc7c01c 0x7ad730011f31f007

def z58 : W := mkw 0x04011819a11c0348 0x01004606684700d2 0x9ce338fb83f807e1 0xa738ce3ee0fe01f8

def z59 : W := mkw 0x04011819b11c036c 0x010046066c4700db 0x14a338fff33807fd 0xc528ce3ffcce01ff

def z60 : W := mkw 0x1960026004a01081 0x0658009801280420 0x0000000000000000 0x0000000000000000

def z61 : W := mkw 0x04005819305a0264 0x010016064c168099 0x0060f87870f800e0 0x80183e1e1c3e0038

def z62 : W := mkw 0x829605860a016c10 0x20a5816182805b04 0x431c07000c01f802 0x10c701c003007e00

def z63 : W := mkw 0x0fe15819bffe036c 0x03f856066fff80db 0xffe3f8fffffe07fd 0xfff8fe3fffff81ff

def z64 : W := mkw 0x04015811b156012c 0x010056046c55804b 0xa8e3f807f3fe001c 0x6a38fe01fcff8007

def z65 : W := mkw 0x801701068b056d18 0x2005c041a2c15b46 0x2c1f00078f07ff1f 0x4b07c001e3c1ffc7

def z66 : W := mkw 0xb3ffb7f7e1054918 0x6cffedfdf8415246 0xf3fffffff007c01c 0x7cfffffffc01f007

def z67 : W := mkw 0x800100008b056d18 0x2000400022c15b46 0x0c0000000f07ff1f 0x4300000003c1ffc7

def z68 : W := mkw 0x04011819a11c0348 0x01004606684700d2 0xbca338bf833e071d 0x6f28ce2fe0cf81c7

def z69 : W := mkw 0x3bfeb7f76ea03481 0x4effadfddba80d20 0xf3fffffffc003802 0x3cffffffff000e00

def z70 : W := mkw 0x029348000b570000 0x00a4d20002d5c000 0xebfff8000fffc000 0x3afffe0003fff000

def z71 : W := mkw 0x0000000000000000 0x0000000000000000 0x9c40004000c000e0 0xa710001000300038

def z72 : W := mkw 0x0001480001560000 0x0000520000558000 0xa8e3f80003fe0000 0x2a38fe0000ff8000

def z73 : W := mkw 0x8004058680006d18 0x20010161a0001b46 0x1400078780003f1f 0x450001e1e0000fc7

def z74 : W := mkw 0x37fffffff15e036c 0x4dfffffffc5780db 0xfffffffff3fe07fd 0xfffffffffcff81ff

def z75 : W := mkw 0x840148089b5f6f7c 0x2100520226d7dbdf 0x0c0000000fffffff 0xc300000003ffffff

def z76 : W := mkw 0x0004010400004810 0x0001004100001204 0xff1c07040c07f81e 0x7fc701c10301fe07

def z77 : W := mkw 0x4148c24054c290a4 0x105230901530a429 0x0040c04070c000e0 0x801030101c300038

def z78 : W := mkw 0x2bfbe8000ff78000 0x8afefa0003fde000 0x4b1c00000fffc000 0x12c7000003fff000

def z79 : W := mkw 0x0000000000000000 0x0000000000000000 0xbc0000040006001c 0x6f00000100018007

def z80 : W := mkw 0x100006e8000836c1 0x040001ba00020db0 0x140007f800003fe3 0x850001fe00000ff8

def z81 : W := mkw 0x2ffbf819bfff836c 0x8bfefe066fffe0db 0xfffff8ffffffc7fd 0xfffffe3ffffff1ff

def z82 : W := mkw 0x029200000a010000 0x00a4800002804000 0x431c00000c01c000 0x10c7000003007000

def z83 : W := mkw 0x3968b27964a812c1 0x4e5a2c9e592a04b0 0x0060f87870f800e0 0x80183e1e1c3e0038

def z84 : W := mkw 0x3bffbff76b350000 0xceffeffddacd4000 0xf3fffffff3380000 0x3cfffffffcce0000

def z85 : W := mkw 0x04011019b10c036c 0x010044066c4300db 0xbc8300fff30607fd 0xef20c03ffcc181ff

def z86 : W := mkw 0x2968e80004f28000 0x8a5a3a00013ca000 0xeb7cf8000cffc000 0x3adf3e00033ff000

def z87 : W := mkw 0x2bfbe8000ff78000 0x8afefa0003fde000 0x631ff8000c07c000 0x18c7fe000301f000

def z88 : W := mkw 0x04001019b008036c 0x010004066c0200db 0x140000fff00007fd 0xc500003ffc0001ff

def z89 : W := mkw 0x2bfaa0000ea18000 0x8afea80003a86000 0x431c00000c01c000 0x10c7000003007000

def z90 : W := mkw 0x4000400014c2d8b4 0x100010000530b62d 0x0c0000000cc7f8fe 0xc30000000331fe3f

def z91 : W := mkw 0x201be80001578000 0x8806fa000055e000 0x201ff8000007c000 0x0807fe000001f000

def z92 : W := mkw 0x2968e80004f28000 0x8a5a3a00013ca000 0x0060f80000f80000 0x00183e00003e0000

def z93 : W := mkw 0x4548da5974da92e4 0x115236965d36a4b9 0x0060f87870f800e0 0x80183e1e1c3e0038

def z94 : W := mkw 0x3bfffff76ff78000 0xcefffffddbfde000 0xfbffffffffffc000 0x3efffffffffff000

def z95 : W := mkw 0x829304828b052508 0x20a4c120a2c14942 0xdf8307838f003f03 0x37e0c1e0e3c00fc0

def z96 : W := mkw 0x0004010400004810 0x0001004100001204 0x140007040000381e 0x450001c100000e07

def z97 : W := mkw 0x1aa004a80ea836c1 0x06a8012a03aa0db0 0x0ca000b80ff83fe3 0x8328002e03fe0ff8

def z98 : W := mkw 0x0000000800080240 0x0000000200020090 0x9ce000f803f807e1 0xa738003e00fe01f8

def z99 : W := mkw 0x028004800a002400 0x00a0012002800900 0xdf8007800f003f03 0x37e001e003c00fc0

def z100 : W := mkw 0x2be8e8000ef28000 0x8afa3a0003bca000 0xcbe0f8000ff80000 0x32f83e0003fe0000

def z101 : W := mkw 0x114c97f760000000 0x445325fdd8000000 0xf35cc7fff0000000 0x3cd731fffc000000

def z102 : W := mkw 0x6bfbea405ff790a4 0x9afefa9017fde429 0xebfff8407fffc0e0 0xbafffe101ffff038

def z103 : W := mkw 0x0c0148089ffe37ed 0x0300520227ff8dfb 0x0c0000000ffe3fff 0xc300000003ff8fff

def z104 : W := mkw 0x454dcb4cd5dedbfc 0x115372d33577b6ff 0xff5cc7447fffffff 0xffd731d11fffffff

def z105 : W := mkw 0x0000400010420024 0x0000100004108009 0x0040c04070c000e0 0x801030101c300038

def z106 : W := mkw 0x0148c24004c29080 0x005230900130a420 0xff5cc7400cc7f8e2 0xbfd731d00331fe38

def z107 : W := mkw 0x0140024004801080 0x0050009001200420 0x0040004000c000e0 0x8010001000300038

def z108 : W := mkw 0x2820280000300000 0x8a080a00000c0000 0x0020380000380000 0x00080e00000e0000

def z109 : W := mkw 0xb2b735b7ab056d18 0x6cadcd6deac15b46 0xffbf3fbf8f07ff1f 0x7fefcfefe3c1ffc7

def z110 : W := mkw 0x23fbe80001578000 0x88fefa000055e000 0xe3fff8000007c000 0x38fffe000001f000

def z111 : W := mkw 0x86974d8e9b5f6f7c 0x21a5d363a6d7dbdf 0xff9f07878fffffff 0xffe7c1e1e3ffffff

def z112 : W := mkw 0x0c015819bffe37ed 0x030056066fff8dfb 0xbce3f8fffffe3fff 0xef38fe3fffff8fff

def z113 : W := mkw 0x1960026804a812c1 0x0658009a012a04b0 0x0060007800f800e0 0x8018001e003e0038

def z114 : W := mkw 0x3bfeb7ff6ea836c1 0x4effadffdbaa0db0 0xfffffffffff83fe3 0xbffffffffffe0ff8

def z115 : W := mkw 0x1be006e00ea03481 0x06f801b803a80d20 0xdf4007400cc038e2 0xb7d001d003300e38

def z116 : W := mkw 0x3bfeb7f76ea00000 0x4effadfddba80000 0xfbfffffffff80000 0x3efffffffffe0000

def z117 : W := mkw 0x0000400004c28000 0x000010000130a000 0x080000000cc7c000 0x020000000331f000

def z118 : W := mkw 0x014c834440000000 0x005320d110000000 0xf35cc74470000000 0x3cd731d11c000000

def z119 : W := mkw 0x73fef7f774c2d8b4 0x5cffbdfddd30b62d 0xfffffffffcc7f8fe 0xffffffffff31fe3f

def z120 : W := mkw 0x23fab01120000000 0x08feac0448000000 0xf3fff8fff0000000 0x3cfffe3ffc000000

def z121 : W := mkw 0x100006e8000836c1 0x040001ba00020db0 0x9ce007f803f83fe3 0xa73801fe00fe0ff8

def z122 : W := mkw 0x0297058681040108 0x00a5c161a0410042 0xff9f07878306071d 0x7fe7c1e1e0c181c7

def z123 : W := mkw 0x0004410410424834 0x000110410410920d 0xff5cc7447cc7f8fe 0xffd731d11f31fe3f

def z124 : W := mkw 0x316cb7f760000000 0x4c5b2dfdd8000000 0x1060fffff0000000 0x04183ffffc000000

def z125 : W := mkw 0x33feb7ff60080240 0x4cffadffd8020090 0xfffffffff3f807e1 0xbffffffffcfe01f8

def z126 : W := mkw 0x0000400010420024 0x0000100004108009 0xbc40c04470c600fc 0xef1030111c31803f

def z127 : W := mkw 0x2bf328000fb50000 0x8afcca0003ed4000 0xcbe338000ff80000 0x32f8ce0003fe0000

def z128 : W := mkw 0x32b234b320000000 0x4cac8d2cc8000000 0x00a338bb80000000 0x0028ce2ee0000000

def z129 : W := mkw 0x23fbe80001560000 0x08fefa0000558000 0xebfff80003fe0000 0x3afffe0000ff8000

def z130 : W := mkw 0x73fee7e654c2d8b4 0x5cffb9f99530b62d 0xff5cc7447cc7f8fe 0xffd731d11f31fe3f

def z131 : W := mkw 0x8017010681054918 0x2005c041a0415246 0xff1f07078c07f81e 0x7fc7c1c1e301fe07

def z132 : W := mkw 0xc14dc344dfc7fdbc 0x305370d137f1ff6f 0xff5cc7447fc7ffff 0xffd731d11ff1ffff

def z133 : W := mkw 0x440dd91df15ecb7c 0x110376477c57b2df 0xbcfff8fff3ffc7fd 0xef3ffe3ffcfff1ff

def z134 : W := mkw 0x04005819305a0264 0x010016064c168099 0x9ce0f8f873f807e1 0xa7383e3e1cfe01f8

def z135 : W := mkw 0x04015811b156012c 0x010056046c55804b 0x2003f807f006001c 0x4800fe01fc018007

def z136 : W := mkw 0x1fe15ef9bffe37ed 0x07f857be6fff8dfb 0xffe3fffffffe3fff 0xfff8ffffffff8fff

def z137 : W := mkw 0x13e016f120000000 0x04f805bc48000000 0xf3e3fffff0000000 0x3cf8fffffc000000

def z138 : W := mkw 0x5feddffdfffefffd 0x17fb77ff7fffbfff 0xffffffffffffffff 0xffffffffffffffff

def z139 : W := mkw 0x8016010600014810 0x2005804180005204 0x001c00000001c000 0x0007000000007000

def z140 : W := mkw 0x5bec87e44ea0fc91 0x16fb21f913a83f24 0x431c07000c01f802 0x10c701c003007e00

def z141 : W := mkw 0x13e006e004801080 0x04f801b801200420 0xdfe007f80cc038e2 0xb7f801fe03300e38

def z142 : W := mkw 0xc3dec7c65ec3fcb4 0x30f7b1f197b0ff2d 0xff5cc7447cc7f8fe 0xffd731d11f31fe3f

def z143 : W := mkw 0x201eb11760000000 0x4807ac45d8000000 0xb0fff8fff0000000 0x2c3ffe3ffc000000

def z144 : W := mkw 0x33fea7e640000000 0x4cffa9f990000000 0x431c070000000000 0x10c701c000000000

def z145 : W := mkw 0x2ab328000b350000 0x8aacca0002cd4000 0x00a3380003380000 0x0028ce0000ce0000

def z146 : W := mkw 0x04001019b008036c 0x010004066c0200db 0xb4e3f8fff00007fd 0xed38fe3ffc0001ff

def z147 : W := mkw 0x04004808105a0264 0x0100120204168099 0x0000000000f800e0 0x80000000003e0038

def z148 : W := mkw 0x8417591fb15f4b7c 0x2105d647ec57d2df 0xbcfff8fff3ffc7fd 0xef3ffe3ffcfff1ff

def z149 : W := mkw 0x480148001ff7d8b4 0x9200520007fdf62d 0x0c0000000ffff8fe 0xc300000003fffe3f

def z150 : W := mkw 0xc3dfc7c6dfc7fdbc 0x30f7f1f1b7f1ff6f 0xffdfc7c7ffc7ffff 0xfff7f1f1fff1ffff

def z151 : W := mkw 0x33f236f320000000 0x4cfc8dbcc8000000 0xd3e33ffb80000000 0x34f8cffee0000000

def z152 : W := mkw 0x0a9348000ff78000 0x82a4d20003fde000 0xeb9f00000fffc000 0x3ae7c00003fff000

def z153 : W := mkw 0x3ffffffffffe37ed 0x4fffffffffff8dfb 0xfffffffffffe3fff 0xffffffffffff8fff

def z154 : W := mkw 0x1be006e80ea836c1 0x06f801ba03aa0db0 0x4f0007000ff83fe3 0x93c001c003fe0ff8

def z155 : W := mkw 0x601fe9045157c834 0x9807fa411455f20d 0x201ff8047007c01c 0x4807fe011c01f007

def z156 : W := mkw 0x2ab328000b350000 0x8aacca0002cd4000 0xebbf38000f3fc000 0x3aefce0003cff000

def z157 : W := mkw 0x140417fff008036c 0x450105fffc0200db 0x140007fff00007fd 0xc50001fffc0001ff

def z158 : W := mkw 0x0005010481044918 0x0001404120411246 0xff9f07878f07ff1f 0x7fe7c1e1e3c1ffc7

def z159 : W := mkw 0x0148c00004c28000 0x005230000130a000 0xeb5cc0000cc7c000 0x3ad730000331f000

def z160 : W := mkw 0x40040344500058b4 0x100100d11400162d 0x14000744700038fe 0xc50001d11c000e3f

def z161 : W := mkw 0x1be006e80a282641 0x06f801ba028a0990 0xd3e007f803380701 0x34f801fe00ce01c0

def z162 : W := mkw 0x301eb7f760000000 0x4c07adfdd8000000 0x301ffffff0000000 0x0c07fffffc000000

def z163 : W := mkw 0x0960000004a00000 0x0258000001280000 0x0060000000f80000 0x00180000003e0000

def z164 : W := mkw 0x23faa00000000000 0x08fea80000000000 0xe3fff80000000000 0x38fffe0000000000

def z165 : W := mkw 0x1be14ee80fffb6c1 0x86f853ba03ffedb0 0xdfe007f80fffffe3 0xb7f801fe03fffff8

def z166 : W := mkw 0x0001480081560108 0x0000520020558042 0xbce3f88783fe071d 0x6f38fe21e0ff81c7

def z167 : W := mkw 0x080000000ea18000 0x8200000003a86000 0x000000000c01c000 0x0000000003007000

def z168 : W := mkw 0x0001000081040108 0x0000400020410042 0xbc8300878306071d 0x6f20c021e0c181c7

def z169 : W := mkw 0x828405868a006d18 0x20a10161a2801b46 0xdf8007878f003f1f 0x77e001e1e3c00fc7

def z170 : W := mkw 0x3bfaa6e80ea836c1 0x0efea9ba03aa0db0 0xfffffff80ff83fe3 0xbffffffe03fe0ff8

def z171 : W := mkw 0x2168a00000000000 0x085a280000000000 0x0060f80000000000 0x00183e0000000000

def z172 : W := mkw 0x1fe14ee89ffe37ed 0x07f853ba27ff8dfb 0xdfe007f80ffe3fff 0xf7f801fe03ff8fff

def z173 : W := mkw 0x040148009156012c 0x010052002455804b 0x000000000006001c 0x4000000000018007

def z174 : W := mkw 0x0000101120000000 0x0000040448000000 0x0060f87870000000 0x00183e1e1c000000

def z175 : W := mkw 0x12a004a000000000 0x04a8012800000000 0x00a000b800000000 0x0028002e00000000

def z176 : W := mkw 0x0280048000000000 0x00a0012000000000 0xd380078000000000 0x34e001e000000000

def z177 : W := mkw 0x400040001042c834 0x100010000410b20d 0x000000000007c01c 0x400000000001f007

def z178 : W := mkw 0x6bffe9045ff7c834 0x9afffa4117fdf20d 0xebfff8047fffc01c 0x7afffe011ffff007

def z179 : W := mkw 0x7168f27174c290a4 0x5c5a3c9c5d30a429 0x0060f87870c000e0 0x80183e1e1c300038

def z180 : W := mkw 0x84175917b157493c 0x2105d645ec55d24f 0x201ff807f007c01c 0x4807fe01fc01f007

def z181 : W := mkw 0x000140009146012c 0x000050002451804b 0xbcc3c0c7f3c607fd 0xef30f031fcf181ff

def z182 : W := mkw 0x04015811b156012c 0x010056046c55804b 0xbc43f847f0c600fc 0xef10fe11fc31803f

def z183 : W := mkw 0x2ab368000b770000 0x8aacda0002ddc000 0xa8e3f80003fe0000 0x2a38fe0000ff8000

def z184 : W := mkw 0x0800000804a812c1 0x02000002012a04b0 0x0000000000f800e0 0x80000000003e0038

def z185 : W := mkw 0x05415a59b5de13ec 0x015056966d7784fb 0xffe3fffffffe3fff 0xfff8ffffffff8fff

def z186 : W := mkw 0x2bfbe8080fff8240 0x8afefa0203ffe090 0xfffff8f80fffc7e1 0xbffffe3e03fff1f8

def z187 : W := mkw 0x3bfeb7f76ea18000 0xceffadfddba86000 0xf3fffffffc01c000 0x3cffffffff007000

def z188 : W := mkw 0x2bfbe8001ff78024 0x8afefa0007fde009 0xfffff8447fffc0fc 0xfffffe111ffff03f

def z189 : W := mkw 0x454ddb5df5dedbfc 0x115376d77d77b6ff 0xffffffffffffffff 0xffffffffffffffff

def z190 : W := mkw 0x829705868b056d18 0x20a5c161a2c15b46 0x1483078783003f1f 0x4520c1e1e0c00fc7

def z191 : W := mkw 0x84055d9fb15e6f7c 0x21015767ec579bdf 0xbce3fffff3fe3fff 0xef38fffffcff8fff

def z192 : W := mkw 0x800100008b052508 0x2000400022c14942 0x0000000003000701 0x0000000000c001c0

def z193 : W := mkw 0x1be14ee80ffe36c1 0x06f853ba03ff8db0 0xffe3fff80ffe3fe3 0xbff8fffe03ff8ff8

def z194 : W := mkw 0x100417f760000000 0x440105fdd8000000 0xb0e3fffff0000000 0x2c38fffffc000000

def z195 : W := mkw 0x080148000ff78000 0x8200520003fde000 0x080000000fffc000 0x0200000003fff000

def z196 : W := mkw 0x129617f760000000 0x44a585fdd8000000 0xf39f07fff0000000 0x3ce7c1fffc000000

def z197 : W := mkw 0x2bfae8000ef38000 0x8afeba0003bce000 0x437cf8000cf9c000 0x10df3e00033e7000

def z198 : W := mkw 0x04010808811c0348 0x01004202204700d2 0x0000000003380701 0x0000000000ce01c0

def z199 : W := mkw 0x4004410414c2d8b4 0x100110410530b62d 0xff1c07040cc7f8fe 0xffc701c10331fe3f

def z200 : W := mkw 0x2bfae80004f28000 0x8afeba00013ca000 0xe3fff80000f80000 0x38fffe00003e0000

def z201 : W := mkw 0x33feb7f760000000 0x4cffadfdd8000000 0x631fff07f0000000 0x18c7ffc1fc000000

def z202 : W := mkw 0x2ffbf819afff8348 0x8bfefe066bffe0d2 0xebfff8bb8fffc701 0x3afffe2ee3fff1c0

def z203 : W := mkw 0x04015819b15e036c 0x010056066c5780db 0x3403f8fff00607fd 0xcd00fe3ffc0181ff

def z204 : W := mkw 0x8bf705868fa56d18 0x22fdc161a3e95b46 0xffff07878fffff1f 0x7fffc1e1e3ffffc7

def z205 : W := mkw 0x196006e804a836c1 0x065801ba012a0db0 0x146007f800f83fe3 0x851801fe003e0ff8

def z206 : W := mkw 0x880148008ff7ed18 0xa200520023fdfb46 0x0c0000000fffff1f 0x4300000003ffffc7

def z207 : W := mkw 0x33feb7f760000000 0x4cffadfdd8000000 0x437cff7870000000 0x10df3fde1c000000

def z208 : W := mkw 0x0000101120000000 0x0000040448000000 0x100000fff0000000 0x0400003ffc000000

def z209 : W := mkw 0x3968fa7164f28000 0xce5a3e9c593ca000 0x0060f87870f80000 0x00183e1e1c3e0000

def z210 : W := mkw 0xebffefc6dff7fdbc 0xbafffbf1b7fdff6f 0xffffffc7ffffffff 0xfffffff1ffffffff

def z211 : W := mkw 0x0000000800080240 0x0000000200020090 0x00a000b803380701 0x0028002e00ce01c0

def z212 : W := mkw 0x44055b5df15e5bfc 0x110156d77c5796ff 0xbce3fffff3fe3fff 0xef38fffffcff8fff

def z213 : W := mkw 0xaab32c828b352508 0xaaaccb20a2cd4942 0x00a3388383380701 0x0028ce20e0ce01c0

def z214 : W := mkw 0x5becc7e45ee2fcb5 0x16fb31f917b8bf2d 0xff5cc7447cc7f8fe 0xffd731d11f31fe3f

def z215 : W := mkw 0x0400181920180240 0x0100060648060090 0x0020383800380000 0x00080e0e000e0000

def z216 : W := mkw 0x33feb7f76a002400 0x4cffadfdda800900 0xffffffffff003f03 0x3fffffffffc00fc0

def z217 : W := mkw 0x03de87c640000000 0x00f7a1f190000000 0xf3dfc7c7f0000000 0x3cf7f1f1fc000000

def z218 : W := mkw 0x454ddb55f5d6d9bc 0x115376d57d75b66f 0xff5fff47fcc7f8fe 0xffd7ffd1ff31fe3f

def z219 : W := mkw 0x829605860a016c10 0x20a5816182805b04 0xf39f07878c01f802 0x3ce7c1e1e3007e00

def z220 : W := mkw 0x33fea7e640000000 0x4cffa9f990000000 0xf39f078780000000 0x3ce7c1e1e0000000

def z221 : W := mkw 0x33fea7e640000000 0x4cffa9f990000000 0xd3fc07f800000000 0x34ff01fe00000000

def z222 : W := mkw 0x9bf707e68fa57d99 0x26fdc1f9a3e95f66 0xff9f07878f07ff1f 0x7fe7c1e1e3c1ffc7

def z223 : W := mkw 0x241bf819b15f836c 0x8906fe066c57e0db 0xbcfff8fff3ffc7fd 0xef3ffe3ffcfff1ff

def z224 : W := mkw 0x400cc1045042c834 0x100330411410b20d 0xbc5cc04470c7c0fc 0xef1730111c31f03f

def z225 : W := mkw 0xa3ffa5868b056d18 0x28ffe961a2c15b46 0xffffff878f07ff1f 0x7fffffe1e3c1ffc7

def z226 : W := mkw 0x0004058600000000 0x0001016180000000 0x1000078780000000 0x040001e1e0000000

def z227 : W := mkw 0x696ceb4454f2d8b4 0x9a5b3ad1153cb62d 0xff7cff447cfff8fe 0xffdf3fd11f3ffe3f

def z228 : W := mkw 0x0296058600000000 0x00a5816180000000 0xf39f078780000000 0x3ce7c1e1e0000000

def z229 : W := mkw 0x900417f7e0006d18 0x640105fdf8001b46 0x140007fff0003f1f 0x450001fffc000fc7

def z230 : W := mkw 0x3569fa79f15e036c 0x4d5a7e9e7c5780db 0xbce3f8fff3fe07fd 0xef38fe3ffcff81ff

def z231 : W := mkw 0x13e006e000000000 0x04f801b800000000 0x4300070000000000 0x10c001c000000000

def z232 : W := mkw 0x0400101930080264 0x010004064c020099 0x00000078700000e0 0x8000001e1c000038

def z233 : W := mkw 0x454cdb5d74dadaf4 0x115336d75d36b6bd 0xff7cff7c7cfff8fe 0xffdf3fdf1f3ffe3f

def z234 : W := mkw 0x514cc7ec54cafef5 0x145331fb1532bfbd 0xff5cc7fc7cc7ffff 0xffd731ff1f31ffff

def z235 : W := mkw 0x40040344500058b4 0x100100d11400162d 0xff1c07447c07f8fe 0xffc701d11f01fe3f

def z236 : W := mkw 0x1be016f92ea836c1 0x06f805be4baa0db0 0xffe3fffffff83fe3 0xbff8fffffffe0ff8

def z237 : W := mkw 0x494cc34c5eeafef5 0x125330d317babfbd 0xff5cc7447fffffff 0xffd731d11fffffff

def z238 : W := mkw 0x0140024004801080 0x0050009001200420 0xdf4007400cc038e2 0xb7d001d003300e38

def z239 : W := mkw 0x2bfbea400ff79080 0x8afefa9003fde420 0xffffff400ffff8e2 0xbfffffd003fffe38

def z240 : W := mkw 0x2008e80000528000 0x88023a000014a000 0x0000f80000000000 0x00003e0000000000

def z241 : W := mkw 0x0c015819bfff836c 0x830056066fffe0db 0xbce3f8ffffffc7fd 0xef38fe3ffffff1ff

def z242 : W := mkw 0x03c006c00e803480 0x00f001b003a00d20 0xdfc007c00fc03fe3 0xb7f001f003f00ff8

def z243 : W := mkw 0x27fbf819b15e036c 0x09fefe066c5780db 0xfffff8fff3fe07fd 0xfffffe3ffcff81ff

def z244 : W := mkw 0x0800480004f28000 0x82001200013ca000 0x0000000000f80000 0x00000000003e0000

def z245 : W := mkw 0x2bffeb444ff78000 0x8afffad113fde000 0xfbffff447fffc000 0x3effffd11ffff000

def z246 : W := mkw 0x0000048000002400 0x0000012000000900 0x1400078000003f03 0x050001e000000fc0

def z247 : W := mkw 0x0148800004808000 0x0052200001202000 0x431c00000c01c000 0x10c7000003007000

def z248 : W := mkw 0x0000000004801080 0x0000000001200420 0x0c0000000cc038e2 0x8300000003300e38

def z249 : W := mkw 0x4148c00014c2d8b4 0x105230000530b62d 0xef5cc0000cc7f8fe 0xfbd730000331fe3f

def z250 : W := mkw 0x00011011a1040108 0x0000440468410042 0xbce3f8fff306071d 0x6f38fe3ffcc181c7

def z251 : W := mkw 0xb3fea7e64a016c10 0x6cffa9f992805b04 0x431c07000c01f802 0x10c701c003007e00

def z252 : W := mkw 0x2bfaa0000ea18000 0x8afea80003a86000 0xcbfc00000ff9c000 0x32ff000003fe7000

def z253 : W := mkw 0x0001480001560000 0x0000520000558000 0x0800000003fe0000 0x0200000000ff8000

def z254 : W := mkw 0x73feb7f76480d890 0x5cffadfdd9203624 0xf3fffffffc01f802 0x3cffffffff007e00

def z255 : W := mkw 0x4140424014c2d8b4 0x105010900530b62d 0xdf4007400cc7f8fe 0xf7d001d00331fe3f

def z256 : W := mkw 0x414cc34454c2d8b4 0x105330d11530b62d 0x1440c74470c038fe 0xc51031d11c300e3f

def z257 : W := mkw 0x0001000081040108 0x0000400020410042 0x200300078006001c 0x4800c001e0018007

def z258 : W := mkw 0x8001000081054918 0x2000400020415246 0x000000000007c01c 0x400000000001f007

def z259 : W := mkw 0x4008c00050428024 0x100230001410a009 0x0000c00070000000 0x000030001c000000

def z260 : W := mkw 0x8017010681054918 0x2005c041a0415246 0x201f00078007c01c 0x4807c001e001f007

def z261 : W := mkw 0x100006e000003481 0x040001b800000d20 0x0000070000003802 0x000001c000000e00

def z262 : W := mkw 0x77fffffff5dedbfc 0x5dfffffffd77b6ff 0xffffffffffffffff 0xffffffffffffffff

def z263 : W := mkw 0x0296058600000000 0x00a5816180000000 0x431c070000000000 0x10c701c000000000

def z264 : W := mkw 0x13e417f760000000 0x44f905fdd8000000 0xd3e007fff0000000 0x34f801fffc000000

def z265 : W := mkw 0x0140024000000000 0x0050009000000000 0xd340074000000000 0x34d001d000000000

def z266 : W := mkw 0x241ff91ff15e036c 0x4907fe47fc5780db 0xbcfff8fff3fe07fd 0xef3ffe3ffcff81ff

def z267 : W := mkw 0x73fea7e64480d890 0x5cffa9f991203624 0x431c07000c01f802 0x10c701c003007e00

def z268 : W := mkw 0x43dec7c654c2d8b4 0x10f7b1f19530b62d 0xffdfc7c7fcc7f8fe 0xfff7f1f1ff31fe3f

def z269 : W := mkw 0x2abbe8000b778000 0x8aaefa0002dde000 0x20bff800033fc000 0x082ffe0000cff000

def z270 : W := mkw 0x9ff75fffbfff7ffd 0x27fdd7ffefffdfff 0xffffffffffffffff 0xffffffffffffffff

def z271 : W := mkw 0x8017010681054918 0x2005c041a0415246 0xbc9f00878307c71d 0x6f27c021e0c1f1c7

def z272 : W := mkw 0x040000089008036c 0x01000002240200db 0x04000000000007fd 0xc1000000000001ff

def z273 : W := mkw 0x414c83444480d890 0x105320d111203624 0xf35cc7447c01f802 0x3cd731d11f007e00

def z274 : W := mkw 0x829605860a016c10 0x20a5816182805b04 0xff1c07040c07f81e 0x7fc701c10301fe07

def z275 : W := mkw 0x86931c9bab1d2748 0x21a4c726eac749d2 0x00a338bb83380701 0x0028ce2ee0ce01c0

def z276 : W := mkw 0x0949c8000ff78000 0x8252720003fde000 0xeb5cc0000fffc000 0x3ad7300003fff000

def z277 : W := mkw 0x0aa000000a200000 0x02a8000002880000 0x00a0000003380000 0x0028000000ce0000

def z278 : W := mkw 0x1fe05ef93efa36e5 0x07f817be4fbe8db9 0xdfe0fff87ff83fe3 0xb7f83ffe1ffe0ff8

def z279 : W := mkw 0x215eb35760000000 0x4857acd5d8000000 0xf35fff47f0000000 0x3cd7ffd1fc000000

def z280 : W := mkw 0x04005819305a0264 0x010016064c168099 0xbc60f87c70fe00fc 0xef183e1f1c3f803f

def z281 : W := mkw 0x8000048280002508 0x20000120a0000942 0x0000008380000701 0x00000020e00001c0

def z282 : W := mkw 0x40044344504258b4 0x100110d11410962d 0xbc40c74470c638fe 0xef1031d11c318e3f

def z283 : W := mkw 0x0bf300000fa50000 0x02fcc00003e94000 0xebff00000fffc000 0x3affc00003fff000

def z284 : W := mkw 0x900407ee80087fd9 0x240101fba0021ff6 0x140007ff80003fff 0xc50001ffe0000fff

def z285 : W := mkw 0x73feb7f7700058b4 0x5cffadfddc00162d 0xf7fffffff00038fe 0xfdfffffffc000e3f

def z286 : W := mkw 0x2ab368000ff78000 0x8aacda0003fde000 0x08a338000fffc000 0x0228ce0003fff000

def z287 : W := mkw 0x6bffeb444ff7d890 0x9afffad113fdf624 0xebffff000ffff802 0x3affffc003fffe00

def z288 : W := mkw 0x3ab32ca80b3d2641 0x8eaccb2a02cf4990 0x00a338b803380701 0x0028ce2e00ce01c0

def z289 : W := mkw 0x114006e8048836c1 0x045001ba01220db0 0xdf4007f80cc03fe3 0xb7d001fe03300ff8

def z290 : W := mkw 0x3168b27160000000 0x4c5a2c9c58000000 0xb0e3f8fff0000000 0x2c38fe3ffc000000

def z291 : W := mkw 0x17e15ef9b15e036c 0x05f857be6c5780db 0xffe3fffff3fe07fd 0xfff8fffffcff81ff

def z292 : W := mkw 0x000000000a002400 0x0000000002800900 0x0c0000000f003f03 0x0300000003c00fc0

def z293 : W := mkw 0x3bfefff764f28000 0xceffbffdd93ca000 0xf3fffffff0f80000 0x3cfffffffc3e0000

def z294 : W := mkw 0x0be000080ea80240 0x02f8000203aa0090 0xdfe000f80ff807e1 0xb7f8003e03fe01f8

def z295 : W := mkw 0x5968c26854ea92e5 0x165a309a153aa4b9 0x0060c07870f800e0 0x8018301e1c3e0038

def z296 : W := mkw 0x83df87c6cb056d18 0x20f7e1f1b2c15b46 0xffdfc7c7ff07ff1f 0x7ff7f1f1ffc1ffc7

def z297 : W := mkw 0xc01fc106d147c93c 0x3007f041b451f24f 0x201fc007f007c01c 0x4807f001fc01f007

def z298 : W := mkw 0x0000480000520000 0x0000120000148000 0x0060f80000f80000 0x00183e00003e0000

def z299 : W := mkw 0x0000400010420024 0x0000100004108009 0x0c00000000c600fc 0xc30000000031803f

def z300 : W := mkw 0x04015819b15e036c 0x010056066c5780db 0x00e3f8fbf3f807e1 0x8038fe3efcfe01f8

def z301 : W := mkw 0x0148c00014c28024 0x005230000530a009 0xff5cc0447cc7c0fc 0xffd730111f31f03f

def z302 : W := mkw 0x32b224a200000000 0x4cac892880000000 0x0000000000000000 0x0000000000000000

def z303 : W := mkw 0x04015819b15e036c 0x010056066c5780db 0x20a3f8bff33e071d 0x4828fe2ffccf81c7

def z304 : W := mkw 0x04015819a15e0348 0x01005606685780d2 0xa8e3f8bb83fe0701 0x2a38fe2ee0ff81c0

def z305 : W := mkw 0x3be8b6f96ea836c1 0x4efa2dbe5baa0db0 0xdfe0fff87ff83fe3 0xb7f83ffe1ffe0ff8

def z306 : W := mkw 0x1aa006e80a2836c1 0x06a801ba028a0db0 0x14a007f803383fe3 0x852801fe00ce0ff8

def z307 : W := mkw 0x0000000800080240 0x0000000200020090 0x140000f8000007e1 0x8500003e000001f8

def z308 : W := mkw 0x014c935560000000 0x005324d558000000 0xf3fffffff0000000 0x3cfffffffc000000

def z309 : W := mkw 0x414cc34454c2d8b4 0x105330d11530b62d 0x435cc7407cc1f8e2 0x90d731d01f307e38

def z310 : W := mkw 0x1be8c6e80eeab6c1 0x06fa31ba03baadb0 0xfffcc7f80fffffe3 0xbfff31fe03fffff8

def z311 : W := mkw 0x0000400010420024 0x0000100004108009 0x2000c0047006001c 0x480030011c018007

def z312 : W := mkw 0x0000400000420000 0x0000100000108000 0xa840c00000c60000 0x2a10300000318000

def z313 : W := mkw 0x0001080001140000 0x0000420000450000 0x00a3380003380000 0x0028ce0000ce0000

def z314 : W := mkw 0xa29fb597eb056d18 0x68a7ed65fac15b46 0xff9fff87ff07ff1f 0x7fe7ffe1ffc1ffc7

def z315 : W := mkw 0x180006e80ea836c1 0x060001ba03aa0db0 0x1c0007f80ff83fe3 0x870001fe03fe0ff8

def z316 : W := mkw 0xaab72d868b356d18 0xaaadcb61a2cd5b46 0xffbf3f878f3fff1f 0x7fefcfe1e3cfffc7

def z317 : W := mkw 0xc3de87c64e81fc90 0x30f7a1f193a07f24 0x431c07000c01f802 0x10c701c003007e00

def z318 : W := mkw 0x1aa004a80a282641 0x06a8012a028a0990 0xdfa007b80f383f03 0x37e801ee03ce0fc0

def z319 : W := mkw 0x440dd915f156c93c 0x110376457c55b24f 0x201ff807f007c01c 0x4807fe01fc01f007

def z320 : W := mkw 0x00000008000836c1 0x0000000200020db0 0x0400000000003fe3 0x8100000000000ff8

def z321 : W := mkw 0x100004a800082641 0x0400012a00020990 0x000000b800000701 0x0000002e000001c0

def z322 : W := mkw 0x3ab33cb32b350000 0xceaccf2ccacd4000 0x00a338bb83380000 0x0028ce2ee0ce0000

def z323 : W := mkw 0x494dcb445ff7d8b4 0x925372d117fdf62d 0xff5cc7447ffff8fe 0xffd731d11ffffe3f

def z324 : W := mkw 0x014cc10404c2c810 0x005330410130b204 0xff5cc7040cc7f81e 0x7fd731c10331fe07

def z325 : W := mkw 0x1ea11cb9ab3c2749 0x07a8472e6acf09d2 0x00a338bb83380701 0x0028ce2ee0ce01c0

def z326 : W := mkw 0x3fffffffffff836c 0xcfffffffffffe0db 0xffffffffffffc7fd 0xfffffffffffff1ff

def z327 : W := mkw 0x0c0148089fff836c 0x8300520227ffe0db 0x0c0000000fffc7fd 0xc300000003fff1ff

def z328 : W := mkw 0x3bfaa6e80ea9b6c1 0x8efea9ba03aa6db0 0xdffc07f80ff9ffe3 0xb7ff01fe03fe7ff8

def z329 : W := mkw 0x3568fa79705a0264 0x4d5a3e9e5c168099 0x0060f87870f800e0 0x80183e1e1c3e0038

def z330 : W := mkw 0x829605868a016d18 0x20a58161a2805b46 0x571c07878c01ff1f 0x55c701e1e3007fc7

def z331 : W := mkw 0x0000000800080240 0x0000000200020090 0x0c00000003f807e1 0x8300000000fe01f8

def z332 : W := mkw 0xabffed860ff7ec10 0xaafffb6183fdfb04 0xebffff000ffff802 0x3affffc003fffe00

def z333 : W := mkw 0x14015ef9b15e37ed 0x050057be6c578dfb 0xbce3fffff3fe3fff 0xef38fffffcff8fff

def z334 : W := mkw 0x2bfff9176ff78000 0xcafffe45dbfde000 0xebfff807ffffc000 0x3afffe01fffff000

def z335 : W := mkw 0x2bfbec800ff7a400 0x8afefb2003fde900 0xffffff800fffff03 0x3fffffe003ffffc0

def z336 : W := mkw 0x4401480895dedbfc 0x110052022577b6ff 0x0c0000000fffffff 0xc300000003ffffff

def z337 : W := mkw 0x0004010400004810 0x0001004100001204 0x201c00040007c01c 0x480700010001f007

def z338 : W := mkw 0x4148c24054c290a4 0x105230901530a429 0xdf40c7407cc038e2 0xb7d031d01f300e38

def z339 : W := mkw 0x0296058600004810 0x00a5816180001204 0xff9f07878c07f81e 0x7fe7c1e1e301fe07

def z340 : W := mkw 0x0000101120000000 0x0000040448000000 0x2003f807f0000000 0x0800fe01fc000000

def z341 : W := mkw 0x6bfee3445ee3d8b4 0x9affb8d117b8f62d 0xff5cc7447cc7f8fe 0xffd731d11f31fe3f

def z342 : W := mkw 0x53ecc7e454c2d8b4 0x14fb31f91530b62d 0xfffcc7fc7cc7f8fe 0xffff31ff1f31fe3f

def z343 : W := mkw 0xb3ffb7f7eb056d18 0x6cffedfdfac15b46 0xffffffffff07ff1f 0x7fffffffffc1ffc7

def z344 : W := mkw 0x33fab6f360000000 0x4cfeadbcd8000000 0x00e3f8fbf0000000 0x0038fe3efc000000

def z345 : W := mkw 0xbbffb7ffefad7fd9 0x6effedfffbeb5ff6 0xffffffffffffffff 0xffffffffffffffff

def z346 : W := mkw 0x04015811b156012c 0x010056046c55804b 0xb0e3f8fff006001c 0x6c38fe3ffc018007

def z347 : W := mkw 0x0000000800080240 0x0000000200020090 0x0060007800f800e0 0x8018001e003e0038

def z348 : W := mkw 0x414cc34454c2d8b4 0x105330d11530b62d 0x631cc7047c07f81e 0x58c731c11f01fe07

def z349 : W := mkw 0xabffa5868fa5ed18 0xaaffe961a3e97b46 0xff9f07878f07ff1f 0x7fe7c1e1e3c1ffc7

def z350 : W := mkw 0x8a97058e8fad7fd9 0x22a5c163a3eb5ff6 0xff9f07878fffffff 0xffe7c1e1e3ffffff

def z351 : W := mkw 0x000c810440000000 0x0003204110000000 0x201cc00470000000 0x080730011c000000

def z352 : W := mkw 0x241bf811b157812c 0x8906fe046c55e04b 0x201ff807f007c01c 0x4807fe01fc01f007

def z353 : W := mkw 0x4000400014c2d8b4 0x100010000530b62d 0xbc40c0447cc7f8fe 0xef1030111f31fe3f

def z354 : W := mkw 0x32beb5b760000000 0x4cafad6dd8000000 0x20bff8bff0000000 0x082ffe2ffc000000

def z355 : W := mkw 0x3bf32ee80fbd36c1 0x8efccbba03ef4db0 0xdfe33ff80ff83fe3 0xb7f8cffe03fe0ff8

def z356 : W := mkw 0x0004010400000000 0x0001004100000000 0xf31c070400000000 0x3cc701c100000000

def z357 : W := mkw 0x3bfbeee00ff78000 0x8efefbb803fde000 0xfbfffff80fffc000 0x3efffffe03fff000

def z358 : W := mkw 0x215be80005d78000 0x8856fa000175e000 0xeb5ff8000cc7c000 0x3ad7fe000331f000

def z359 : W := mkw 0x86935c9bbb5f276c 0x21a4d726eed7c9db 0xbce3f8fff3fe07fd 0xef38fe3ffcff81ff

def z360 : W := mkw 0x04001011b000012c 0x010004046c00004b 0x00000007f000001c 0x40000001fc000007

def z361 : W := mkw 0x1be006e00ea03481 0x06f801b803a80d20 0xd3e007f80c003802 0x34f801fe03000e00

def z362 : W := mkw 0x0001000081040108 0x0000400020410042 0x0c0000000306071d 0x4300000000c181c7

def z363 : W := mkw 0x37feb7fff008036c 0x4dffadfffc0200db 0xf7fffffff00007fd 0xfdfffffffc0001ff

def z364 : W := mkw 0x0149c80005d68000 0x005272000175a000 0xebfff8000fffc000 0x3afffe0003fff000

def z365 : W := mkw 0x04011819a11c0348 0x01004606684700d2 0xb0e3f8fff3380701 0x2c38fe3ffcce01c0

def z366 : W := mkw 0x13e006e00a002400 0x04f801b802800900 0xdfe007f80f003f03 0x37f801fe03c00fc0

def z367 : W := mkw 0x13ec87e440000000 0x04fb21f910000000 0xf3fcc7fc70000000 0x3cff31ff1c000000

def z368 : W := mkw 0x33e8b6f160000000 0x4cfa2dbc58000000 0xd3e0fff870000000 0x34f83ffe1c000000

def z369 : W := mkw 0x0004034440000000 0x000100d110000000 0x1000074470000000 0x040001d11c000000

def z370 : W := mkw 0x43dfc3445fc7d8b4 0x10f7f0d117f1f62d 0xffdfc7447fc7f8fe 0xfff7f1d11ff1fe3f

def z371 : W := mkw 0x201aa00000018000 0x8806a80000006000 0x001c00000001c000 0x0007000000007000

def z372 : W := mkw 0xdbffc7eedfeffffd 0x36fff1fbb7fbffff 0xffffc7ffffffffff 0xfffff1ffffffffff

def z373 : W := mkw 0x829705868b056d18 0x20a5c161a2c15b46 0x631f07078c07f81e 0x58c7c1c1e301fe07

def z374 : W := mkw 0x8004058600006c10 0x2001016180001b04 0x0000070000003802 0x000001c000000e00

def z375 : W := mkw 0x0000000000000000 0x0000000000000000 0xb040c04470000000 0x2c1030111c000000

def z376 : W := mkw 0x2bfbe8008ff78108 0x8afefa0023fde042 0xfffff8878fffc71d 0x7ffffe21e3fff1c7

def z377 : W := mkw 0x9ab304aa8b2d2749 0x26acc12aa2cb49d2 0x00a300bb83380701 0x0028c02ee0ce01c0

def z378 : W := mkw 0x3bfeb7ff64a812c1 0x4effadffd92a04b0 0xf3fffffff0f800e0 0xbcfffffffc3e0038

def z379 : W := mkw 0x028104808b042508 0x00a0412022c10942 0xff8307878f063f1f 0x7fe0c1e1e3c18fc7

def z380 : W := mkw 0x7bfef7ff7eeafef5 0x5effbdffdfbabfbd 0xffffffffffffffff 0xffffffffffffffff

def z381 : W := mkw 0xc29707c6db057dbc 0x30a5c1f1b6c15f6f 0xff9f07c7ff07ffff 0xffe7c1f1ffc1ffff

def z382 : W := mkw 0x40000240500010a4 0x1000009014000429 0x00000040700000e0 0x800000101c000038

def z383 : W := mkw 0x029701040b054810 0x00a5c04102c15204 0xff9f07040f07f81e 0x7fe7c1c103c1fe07

def z384 : W := mkw 0x128006e80a0836c1 0x04a001ba02820db0 0xdf8007f80f003fe3 0xb7e001fe03c00ff8

def z385 : W := mkw 0x23fba0000b050000 0x08fee80002c14000 0xebfff8000f07c000 0x3afffe0003c1f000

def z386 : W := mkw 0x241ff917f156012c 0x4907fe45fc55804b 0x201ff807f006001c 0x4807fe01fc018007

def z387 : W := mkw 0x4404135df0085bfc 0x110104d77c0216ff 0x140007fff0003fff 0xc50001fffc000fff

def z388 : W := mkw 0xaffffd9fbfffef7c 0xabffff67effffbdf 0xffffffffffffffff 0xffffffffffffffff

def z389 : W := mkw 0x33fea7e640000000 0x4cffa9f990000000 0xe3ffff0000000000 0x38ffffc000000000

def z390 : W := mkw 0x23faa00000000000 0x08fea80000000000 0x431c000000000000 0x10c7000000000000

def z391 : W := mkw 0x0000000000000000 0x0000000000000000 0xdf0007000c003802 0x37c001c003000e00

def z392 : W := mkw 0x2968a00004a08000 0x8a5a280001282000 0x0000000000000000 0x0000000000000000

def z393 : W := mkw 0x1be006e80ea836c1 0x06f801ba03aa0db0 0x43a007b80f383f03 0x10e801ee03ce0fc0

def z394 : W := mkw 0x0013000001050000 0x0004c00000414000 0x201f00000007c000 0x0807c0000001f000

def z395 : W := mkw 0x33fef7f770420024 0x4cffbdfddc108009 0xfffffffff0c600fc 0xfffffffffc31803f

def z396 : W := mkw 0x4004010450004834 0x100100411400120d 0x000000047000001c 0x400000011c000007

def z397 : W := mkw 0xc00140009fc7fdbc 0x3000500027f1ff6f 0x0c0000000fc7ffff 0xc300000003f1ffff

def z398 : W := mkw 0x2ffbf811bff7812c 0x8bfefe046ffde04b 0xebfff807ffffc01c 0x7afffe01fffff007

def z399 : W := mkw 0x317eb37760000000 0x4c5facddd8000000 0x207ff87ff0000000 0x081ffe1ffc000000

def z400 : W := mkw 0x1be006e00ea00000 0x06f801b803a80000 0xdbe007f80ff80000 0x36f801fe03fe0000

def z401 : W := mkw 0x37feffff705a0264 0x4dffbfffdc168099 0xf3fffffff0f800e0 0xbcfffffffc3e0038

def z402 : W := mkw 0x13f607e600000000 0x04fd81f980000000 0xf3ff07ff80000000 0x3cffc1ffe0000000

def z403 : W := mkw 0x414cc34454c290a4 0x105330d11530a429 0xf35cc74470c000e0 0xbcd731d11c300038

def z404 : W := mkw 0x0000101120000000 0x0000040448000000 0x00a338bb80000000 0x0028ce2ee0000000

def z405 : W := mkw 0x1be002680ea812c1 0x06f8009a03aa04b0 0xcbe000780ff800e0 0xb2f8001e03fe0038

def z406 : W := mkw 0x201ea10640000000 0x4807a84190000000 0x001c000000000000 0x0007000000000000

def z407 : W := mkw 0x0140024004801080 0x0050009001200420 0x430007000c003802 0x10c001c003000e00

def z408 : W := mkw 0xb3ffa7e6cb056d18 0x6cffe9f9b2c15b46 0xff9f07878f07ff1f 0x7fe7c1e1e3c1ffc7

def z409 : W := mkw 0x080000080a282641 0x02000002028a0990 0x0000000003380701 0x0000000000ce01c0

def z410 : W := mkw 0x00010008810c0348 0x00004002204300d2 0xbce300ff83fe07fd 0xef38c03fe0ff81ff

def z411 : W := mkw 0x3bfea7e64ea18000 0xceffa9f993a86000 0x431c07000c01c000 0x10c701c003007000

def z412 : W := mkw 0x0004111760000000 0x40010445d8000000 0x00000007f0000000 0x00000001fc000000

def z413 : W := mkw 0x0be148000ff78000 0x82f8520003fde000 0xcbe000000fffc000 0x32f8000003fff000

def z414 : W := mkw 0x01400248048812c0 0x00500092012204b0 0xdfe007f80ff83fe3 0xb7f801fe03fe0ff8

def z415 : W := mkw 0x829304828b052508 0x20a4c120a2c14942 0xeb9f00838f07c701 0x3ae7c020e3c1f1c0

def z416 : W := mkw 0x33feb7f764801080 0x4cffadfdd9200420 0xfffffffffcc038e2 0xbfffffffff300e38

def z417 : W := mkw 0x014c834440000000 0x005320d110000000 0x431c070000000000 0x10c701c000000000

def z418 : W := mkw 0x86975d97bb576d3c 0x21a5d765eed5db4f 0xff9fff87ff07ff1f 0x7fe7ffe1ffc1ffc7

def z419 : W := mkw 0x1aa004a80a282641 0x06a8012a028a0990 0x9ce000f803f807e1 0xa738003e00fe01f8

def z420 : W := mkw 0x0148800000000000 0x0052200000000000 0xe35cc00000000000 0x38d7300000000000

def z421 : W := mkw 0x0be002400ea01080 0x02f8009003a80420 0xdfe007400ff838e2 0xb7f801d003fe0e38

def z422 : W := mkw 0x04015819b15e036c 0x010056066c5780db 0x2063f87ff0fe00fc 0xc818fe1ffc3f803f

def z423 : W := mkw 0x140016f9b00837ed 0x050005be6c020dfb 0x140007fff0003fff 0xc50001fffc000fff

def z424 : W := mkw 0x2ab220000a210000 0x8aac880002884000 0x0000000000000000 0x0000000000000000

def z425 : W := mkw 0x414cc34454c2d8b4 0x105330d11530b62d 0x4f1c07000cc7f8fe 0xd3c701c00331fe3f

def z426 : W := mkw 0x414cc34444c2d890 0x105330d11130b624 0xeb5cc7000cc7f802 0x3ad731c00331fe00

def z427 : W := mkw 0x0000000080000108 0x0000000020000042 0x140000878000071d 0x45000021e00001c7

def z428 : W := mkw 0x3bfea7e64ea03481 0x4effa9f993a80d20 0x431c07000c003802 0x10c701c003000e00

def z429 : W := mkw 0x33fab27160000000 0x4cfeac9c58000000 0xe3fff87870000000 0x38fffe1e1c000000

def z430 : W := mkw 0x0000000000000000 0x0000000000000000 0x90e000f800000000 0x2438003e00000000

def z431 : W := mkw 0x0148824040000000 0x0052209010000000 0x0040c04070000000 0x001030101c000000

def z432 : W := mkw 0x2bfaa0000ea18000 0x8afea80003a86000 0xe3fff8000c01c000 0x38fffe0003007000

def z433 : W := mkw 0x229be8000b578000 0x88a6fa0002d5e000 0xeb9ff8000f07c000 0x3ae7fe0003c1f000

def z434 : W := mkw 0x9be407ee8ea87fd9 0x26f901fba3aa1ff6 0xdfe007ff8ff83fff 0xf7f801ffe3fe0fff

def z435 : W := mkw 0xb7fffffffb5f6f7c 0x6dfffffffed7dbdf 0xffffffffffffffff 0xffffffffffffffff

def z436 : W := mkw 0x2013280001150000 0x8804ca0000454000 0x0003380000000000 0x0000ce0000000000

def z437 : W := mkw 0x615ef35774c2d8b4 0x5857bcd5dd30b62d 0xff5fff47fcc7f8fe 0xffd7ffd1ff31fe3f

def z438 : W := mkw 0x1be407ec0ea87ed1 0x06f901fb03aa1fb4 0xfffc07fc0fffffff 0xffff01ff03ffffff

def z439 : W := mkw 0x6ffffb5dffffdbfc 0x9bfffed77ffff6ff 0xffffffffffffffff 0xffffffffffffffff

def z440 : W := mkw 0x6bfea3444ea1d890 0x9affa8d113a87624 0x431c07000c01f802 0x10c701c003007e00

def z441 : W := mkw 0x0000501130420024 0x000014044c108009 0xbce3f8fff0c600fc 0xef38fe3ffc31803f

def z442 : W := mkw 0x014c834440004810 0x005320d110001204 0xff5cc7447c07f81e 0x7fd731d11f01fe07

def z443 : W := mkw 0x829605860a016c10 0x20a5816182805b04 0xdf9c07800f01ff03 0x37e701e003c07fc0

def z444 : W := mkw 0x00004008104a0264 0x0000100204128099 0xbce0c0fc73fe07fd 0xef38303f1cff81ff

def z445 : W := mkw 0x33ffb7f7e1040108 0x4cffedfdf8410042 0xfffffffff306071d 0x7ffffffffcc181c7

def z446 : W := mkw 0x2bfaa0000ea00000 0x0afea80003a80000 0xebfff8000ff80000 0x3afffe0003fe0000

def z447 : W := mkw 0xc14cc7c6d4c2fdbc 0x305331f1b530bf6f 0xff5cc7c7fcc7ffff 0xffd731f1ff31ffff

def z448 : W := mkw 0x800000000a016c10 0x2000000002805b04 0x000000000c01f802 0x0000000003007e00

def z449 : W := mkw 0x33ffb7f76b050000 0x4cffedfddac14000 0xfbffffffff07c000 0x3effffffffc1f000

def z450 : W := mkw 0x37ffbfffe11c0348 0x4dffeffff84700d2 0xf3fffffff3380701 0x3cfffffffcce01c0

def z451 : W := mkw 0xb3feb7f76a016c10 0x6cffadfdda805b04 0xf3fffffffc01f802 0x3cffffffff007e00

def z452 : W := mkw 0x9ab705ae8b2d6f59 0x26adc16ba2cb5bd6 0xffbf07bf8f3fff1f 0x7fefc1efe3cfffc7

def z453 : W := mkw 0x2bfba8000fb58000 0x8afeea0003ed6000 0x43bf38000f39c000 0x10efce0003ce7000

def z454 : W := mkw 0x080108000b350000 0x8200420002cd4000 0x0000000003380000 0x0000000000ce0000

def z455 : W := mkw 0xc3df87c6cf85fd98 0x30f7e1f1b3e17f66 0xff9f07878f07ff1f 0x7fe7c1e1e3c1ffc7

def z456 : W := mkw 0x2bffed860ff78000 0x8afffb6183fde000 0xfbffff878fffc000 0x3effffe1e3fff000

def z457 : W := mkw 0x014cc34450420024 0x005330d114108009 0xff5cc74470c600fc 0xffd731d11c31803f

def z458 : W := mkw 0x3bffffff6fffb6c1 0xceffffffdbffedb0 0xffffffffffffffe3 0xbffffffffffffff8

def z459 : W := mkw 0x400cc3445042d8b4 0x100330d11410b62d 0x341cc7447007f8fe 0xcd0731d11c01fe3f

def z460 : W := mkw 0x0000101920080240 0x0000040648020090 0xbce3f8fff3f807e1 0xaf38fe3ffcfe01f8

def z461 : W := mkw 0x0016010600000000 0x0005804180000000 0x201f000780000000 0x0807c001e0000000

def z462 : W := mkw 0x1820002800280241 0x0608000a000a0090 0x0020003800380000 0x0008000e000e0000

def z463 : W := mkw 0x0148c00004c28000 0x005230000130a000 0x0040c00000c00000 0x0010300000300000

def z464 : W := mkw 0x8005058681046d18 0x20014161a0411b46 0xbc83078783063f1f 0x6f20c1e1e0c18fc7

def z465 : W := mkw 0x3bffefe64ff78000 0xcefffbf993fde000 0xebffff000fffc000 0x3affffc003fff000

def z466 : W := mkw 0x029705860b050000 0x00a5c16182c14000 0xfb9f07878f07c000 0x3ee7c1e1e3c1f000

def z467 : W := mkw 0x8000000080006d18 0x2000000020001b46 0x0400000000003f1f 0x4100000000000fc7

def z468 : W := mkw 0xb3ffb7f7eb052508 0x6cffedfdfac14942 0xf3fffffff3000701 0x3cfffffffcc001c0

def z469 : W := mkw 0x33fffff761560000 0x4cfffffdd8558000 0xfbfffffff3fe0000 0x3efffffffcff8000

def z470 : W := mkw 0x829705868b056d18 0x20a5c161a2c15b46 0x209f00878307c71d 0x4827c021e0c1f1c7

def z471 : W := mkw 0x028004800a002400 0x00a0012002800900 0x430007000c003802 0x10c001c003000e00

def z472 : W := mkw 0x0008c00000428000 0x000230000010a000 0x201cc0000007c000 0x080730000001f000

def z473 : W := mkw 0x0292048200000000 0x00a4812080000000 0x0083008380000000 0x0020c020e0000000

def z474 : W := mkw 0x33fffff761578000 0xccfffffdd855e000 0xf3fffffff007c000 0x3cfffffffc01f000

def z475 : W := mkw 0x0549d819b5de836c 0x015276066d77a0db 0xfffff8ffffffc7fd 0xfffffe3ffffff1ff

def z476 : W := mkw 0x04001019b008036c 0x010004066c0200db 0x9ce000fff3f807fd 0xe738003ffcfe01ff

def z477 : W := mkw 0xc15fc346d5c7d9bc 0x3057f0d1b571f66f 0xff5fc747fcc7f8fe 0xffd7f1d1ff31fe3f

def z478 : W := mkw 0x3020303120000000 0x4c080c0c48000000 0x0020383800000000 0x00080e0e00000000

def z479 : W := mkw 0x829705860b056c10 0x20a5c16182c15b04 0xeb9f07000f07f802 0x3ae7c1c003c1fe00

def z480 : W := mkw 0x1fe11ef9afbc37c9 0x07f847be6bef0df2 0xdfe33ffb8ff83fe3 0xb7f8cffee3fe0ff8

def z481 : W := mkw 0x83d707c68f857d98 0x20f5c1f1a3e15f66 0xffdf07c78fc7ffff 0xfff7c1f1e3f1ffff

def z482 : W := mkw 0x0001000001040000 0x0000400000410000 0xa883000003060000 0x2a20c00000c18000

def z483 : W := mkw 0x080000080ea836c1 0x0200000203aa0db0 0x9ce000f80ff83fe3 0xa738003e03fe0ff8

def z484 : W := mkw 0x229eb59760000000 0x48a7ad65d8000000 0xf39fff87f0000000 0x3ce7ffe1fc000000

def z485 : W := mkw 0x1bf306e80fad36c1 0x06fcc1ba03eb4db0 0xffff07f80fffffe3 0xbfffc1fe03fffff8

def z486 : W := mkw 0x2bffe9040ff7c810 0x8afffa4103fdf204 0xffffff040ffff81e 0x7fffffc103fffe07

def z487 : W := mkw 0x8013000281050108 0x2004c000a0414042 0x0003000380000000 0x0000c000e0000000

def z488 : W := mkw 0x297be80005f78000 0x8a5efa00017de000 0x207ff80000ffc000 0x081ffe00003ff000

def z489 : W := mkw 0x880100088fad7fd9 0x2200400223eb5ff6 0x0c0000000fffffff 0xc300000003ffffff

def z490 : W := mkw 0x3bfbfa716ff78000 0xcefefe9c5bfde000 0xebfff8787fffc000 0x3afffe1e1ffff000

def z491 : W := mkw 0x716cf37574c2d8b4 0x5c5b3cdd5d30b62d 0xff7cff7c7cc7f8fe 0xffdf3fdf1f31fe3f

def z492 : W := mkw 0x2bfbf8112ff78000 0x8afefe044bfde000 0xfbfff8ffffffc000 0x3efffe3ffffff000

def z493 : W := mkw 0x4becc3445ee2d8b4 0x12fb30d117b8b62d 0xfffcc7447ffff8fe 0xffff31d11ffffe3f

def z494 : W := mkw 0x414c8344500058b4 0x105320d11400162d 0xf75cc744700038fe 0xfdd731d11c000e3f

def z495 : W := mkw 0x1000127160000000 0x4400049c58000000 0x0000007870000000 0x0000001e1c000000

def z496 : W := mkw 0x2bfae0000ee38000 0x8afeb80003b8e000 0xeb5cc0000cc7c000 0x3ad730000331f000

def z497 : W := mkw 0x414dc344d5c6d9bc 0x105370d13571b66f 0xffdfc7c7ffc7ffff 0xfff7f1f1fff1ffff

def z498 : W := mkw 0x100417ff600836c1 0x440105ffd8020db0 0x140007fff0003fe3 0x850001fffc000ff8

def z499 : W := mkw 0xc29fc586db47ed3c 0x30a7f161b6d1fb4f 0xff9fc787ff07ff1f 0x7fe7f1e1ffc1ffc7

def z500 : W := mkw 0x04015819b15e036c 0x010056066c5780db 0x0c60f87873fe07fd 0xc3183e1e1cff81ff

def z501 : W := mkw 0x33fea7e640000000 0x4cffa9f990000000 0xf35cc74470000000 0x3cd731d11c000000

def z502 : W := mkw 0xa01fe9068157c918 0xa807fa41a055f246 0x201ff8078007c01c 0x4807fe01e001f007

def z503 : W := mkw 0x84015819bb5f6f7c 0x210056066ed7dbdf 0xbce3f8ffffffffff 0xef38fe3fffffffff

def z504 : W := mkw 0x800501048b056d18 0x2001404122c15b46 0xff1c07040f07ff1f 0x7fc701c103c1ffc7

def z505 : W := mkw 0x414cc34c54cadaf4 0x105330d31532b6bd 0xfffcc7fc7fffffff 0xffff31ff1fffffff

def z506 : W := mkw 0x601ef1177042c834 0x5807bc45dc10b20d 0x201ff807f007c01c 0x4807fe01fc01f007

def z507 : W := mkw 0x40000000100058b4 0x100000000400162d 0x04000000000038fe 0xc100000000000e3f

def z508 : W := mkw 0x3bfbfcb32ff78000 0xcefeff2ccbfde000 0xebfff8bb8fffc000 0x3afffe2ee3fff000

def z509 : W := mkw 0xabfbe8008ff7ed18 0xaafefa0023fdfb46 0xeffff8000fffff1f 0x7bfffe0003ffffc7

def z510 : W := mkw 0x8697159fbb0d6f7c 0x21a5c567eec35bdf 0xff9f07ffff07ffff 0xffe7c1ffffc1ffff

def z511 : W := mkw 0x029300000b050000 0x00a4c00002c14000 0x0083000003000000 0x0020c00000c00000

def z512 : W := mkw 0x0000000000004810 0x0000000000001204 0x0c0000000c07f81e 0x430000000301fe07

def z513 : W := mkw 0x316cb37560000000 0x4c5b2cdd58000000 0xf37cff7c70000000 0x3cdf3fdf1c000000

def z514 : W := mkw 0x3968ea6804fa92c1 0x8e5a3a9a013ea4b0 0x0060f87800f800e0 0x80183e1e003e0038

def z515 : W := mkw 0x0001480011560024 0x0000520004558009 0xbce3f84473fe00fc 0xef38fe111cff803f

def z516 : W := mkw 0x0000000000000000 0x0000000000000000 0xa0e3f80000000000 0x2838fe0000000000

def z517 : W := mkw 0x04015819b15e036c 0x010056066c5780db 0x1c0000fff3fe07fd 0xc700003ffcff81ff

def z518 : W := mkw 0x094002480ea836c1 0x0250009203aa0db0 0xdf4007400ff83fe3 0xb7d001d003fe0ff8

def z519 : W := mkw 0x1d605a7934fa12e5 0x0758169e4d3e84b9 0x0060f87870f800e0 0x80183e1e1c3e0038

def z520 : W := mkw 0x0be000000ea00000 0x02f8000003a80000 0x430000000c000000 0x10c0000003000000

def z521 : W := mkw 0x22b2200000000000 0x08ac880000000000 0x00a3380000000000 0x0028ce0000000000

def z522 : W := mkw 0x201ff91761578000 0xc807fe45d855e000 0x201ff807f007c000 0x0807fe01fc01f000

def z523 : W := mkw 0x04001019a0080348 0x01000406680200d2 0x000000bb80000701 0x0000002ee00001c0

def z524 : W := mkw 0x829745869b476d3c 0x20a5d161a6d1db4f 0xffdfc7c7ffc7ffff 0xfff7f1f1fff1ffff

def z525 : W := mkw 0x829705868b056d18 0x20a5c161a2c15b46 0x439f07838f01ff03 0x10e7c1e0e3c07fc0

def z526 : W := mkw 0x0296159720000000 0x00a58565c8000000 0xf3fffffff0000000 0x3cfffffffc000000

def z527 : W := mkw 0xb3feb7f7e0006d18 0x6cffadfdf8001b46 0xf7fffffff0003f1f 0x7dfffffffc000fc7

def z528 : W := mkw 0x414cd35574c2d8b4 0x105334d55d30b62d 0xfffffffffcc7f8fe 0xffffffffff31fe3f

def z529 : W := mkw 0x828104808b056d18 0x20a0412022c15b46 0xdf8007800f07ff1f 0x77e001e003c1ffc7

def z530 : W := mkw 0x014cc34444c28000 0x005330d11130a000 0xfb5cc7447cc7c000 0x3ed731d11f31f000

def z531 : W := mkw 0x054ddb5df15e036c 0x015376d77c5780db 0xfffffffff3fe07fd 0xfffffffffcff81ff

def z532 : W := mkw 0x2bfbe8080fffb6c1 0x8afefa0203ffedb0 0xeffff8000fffffe3 0xbbfffe0003fffff8

def z533 : W := mkw 0x400cc1045042c834 0x100330411410b20d 0xff1cc7047c07f81e 0x7fc731c11f01fe07

def z534 : W := mkw 0x500417f7700058b4 0x540105fddc00162d 0x140007fff00038fe 0xc50001fffc000e3f

def z535 : W := mkw 0x6bfbe8001ff7d8b4 0x9afefa0007fdf62d 0xeffff8000ffff8fe 0xfbfffe0003fffe3f

def z536 : W := mkw 0x2d68f81934fa8264 0x8b5a3e064d3ea099 0x0060f87870f800e0 0x80183e1e1c3e0038

def z537 : W := mkw 0x800100008b056d18 0x2000400022c15b46 0xbc8300878f07ff1f 0x6f20c021e3c1ffc7

def z538 : W := mkw 0x8004010680004918 0x20010041a0001246 0x000000078000001c 0x40000001e0000007

def z539 : W := mkw 0x201aa00000000000 0x0806a80000000000 0x201ff80000000000 0x0807fe0000000000

def z540 : W := mkw 0x9bf306ea8fad37c9 0x26fcc1baa3eb4df2 0xdfe307fb8ff83fe3 0xb7f8c1fee3fe0ff8

def z541 : W := mkw 0x0140000004800000 0x0050000001200000 0xcb4000000cc00000 0x32d0000003300000

def z542 : W := mkw 0x33faa6e000000000 0x0cfea9b800000000 0xf3fffff800000000 0x3cfffffe00000000

def z543 : W := mkw 0x33feb7f760004810 0x4cffadfdd8001204 0xfffffffffc07f81e 0x7fffffffff01fe07

def z544 : W := mkw 0x0000000000000000 0x0000000000000000 0xb083008780000000 0x2c20c021e0000000

def z545 : W := mkw 0x04015811b156012c 0x010056046c55804b 0xbc83f887f306071d 0x6f20fe21fcc181c7

def z546 : W := mkw 0x2bfba0000fa58000 0x8afee80003e96000 0xeb9f00000f07c000 0x3ae7c00003c1f000

def z547 : W := mkw 0x1be006e80ea836c1 0x06f801ba03aa0db0 0x570007f80c003fe3 0x95c001fe03000ff8

def z548 : W := mkw 0x1be006e80ea836c1 0x06f801ba03aa0db0 0x436007780cf838e2 0x90d801de033e0e38

def z549 : W := mkw 0x400cc10454c2d8b4 0x100330411530b62d 0x2c1cc0047cc7f8fe 0xcb0730011f31fe3f

def z550 : W := mkw 0x04014808915e036c 0x01005202245780db 0x9ce000f803fe07fd 0xe738003e00ff81ff

def z551 : W := mkw 0x2bfbe8000ff78000 0x8afefa0003fde000 0x00e3f80003f80000 0x0038fe0000fe0000

def z552 : W := mkw 0x23fea58600000000 0x08ffa96180000000 0xf3ffff8780000000 0x3cffffe1e0000000

def z553 : W := mkw 0xc00407c6d0007dbc 0x300101f1b4001f6f 0x140007c7f0003fff 0xc50001f1fc000fff

def z554 : W := mkw 0x480040081eeafef5 0x1200100207babfbd 0x0c0000000fffffff 0xc300000003ffffff

def z555 : W := mkw 0x4004434454c2d8b4 0x100110d11530b62d 0x1c0007447cc7f8fe 0xc70001d11f31fe3f

def z556 : W := mkw 0x6968ea4054f290a4 0x9a5a3a90153ca429 0x0060f84070f800e0 0x80183e101c3e0038

def z557 : W := mkw 0x5be8c6e85eeab6e5 0x16fa31ba17baadb9 0xdfe0c7f87ff83fe3 0xb7f831fe1ffe0ff8

def z558 : W := mkw 0x028004880a082640 0x00a0012202820990 0xdfe007f80ff83fe3 0xb7f801fe03fe0ff8

def z559 : W := mkw 0x04005819b05a036c 0x010016066c1680db 0x1460f8fff0f807fd 0xc5183e3ffc3e01ff

def z560 : W := mkw 0x4000400014c290a4 0x100010000530a429 0x0000000000c000e0 0x8000000000300038

def z561 : W := mkw 0x3ffbfef9bfffb7ed 0x8ffeffbe6fffedfb 0xffffffffffffffff 0xffffffffffffffff

def z562 : W := mkw 0x2969e8000ff78000 0x8a5a7a0003fde000 0x0860f8000fffc000 0x02183e0003fff000

def z563 : W := mkw 0x0001480001560000 0x0000520000558000 0x2003f80000060000 0x0800fe0000018000

def z564 : W := mkw 0x33feb7f760000000 0x4cffadfdd8000000 0x43bf3fbb80000000 0x10efcfeee0000000

def z565 : W := mkw 0x028004800a002400 0x00a0012002800900 0x0080008003000701 0x0020002000c001c0

def z566 : W := mkw 0x8004058680006d18 0x20010161a0001b46 0xff1c07878c07ff1f 0x7fc701e1e301ffc7

def z567 : W := mkw 0x04005019b04a036c 0x010014066c1280db 0xbc40c0fff0c607fd 0xef10303ffc3181ff

def z568 : W := mkw 0x1be046e81eea36e5 0x06f811ba07ba8db9 0xffe0c7fc7ffe3fff 0xfff831ff1fff8fff

def z569 : W := mkw 0x0292000000000000 0x00a4800000000000 0xe39f000000000000 0x38e7c00000000000

def z570 : W := mkw 0x829300008b056d18 0x20a4c00022c15b46 0xef9f00000f07ff1f 0x7be7c00003c1ffc7

def z571 : W := mkw 0x06935819bb5f036c 0x01a4d6066ed7c0db 0xfffff8ffffffc7fd 0xfffffe3ffffff1ff

def z572 : W := mkw 0x82974d868b576d18 0x20a5d361a2d5db46 0xffffff878fffff1f 0x7fffffe1e3ffffc7

def z573 : W := mkw 0x0000000010000024 0x0000000004000009 0x14000044700000fc 0xc50000111c00003f

def z574 : W := mkw 0x080000000ea00000 0x0200000003a80000 0x080000000ff80000 0x0200000003fe0000

def z575 : W := mkw 0x93f707e68b056d18 0x24fdc1f9a2c15b46 0xffff07ff8f07ff1f 0x7fffc1ffe3c1ffc7

def z576 : W := mkw 0x028405840a006c10 0x00a1016102801b04 0xff9c07840f07ff1f 0x7fe701e103c1ffc7

def z577 : W := mkw 0x596cc36c54eadaf5 0x165b30db153ab6bd 0xff7cc77c7cfff8fe 0xffdf31df1f3ffe3f

def z578 : W := mkw 0x8017058681056d18 0x2005c161a0415b46 0x341f07878007ff1f 0x4d07c1e1e001ffc7

def z579 : W := mkw 0x0000024000001080 0x0000009000000420 0x14000740000038e2 0x850001d000000e38

def z580 : W := mkw 0x1960026804a812c1 0x0658009a012a04b0 0xdf6007780cf838e2 0xb7d801de033e0e38

def z581 : W := mkw 0x0be148000ff60000 0x02f8520003fd8000 0xebe3f8000ffe0000 0x3af8fe0003ff8000

def z582 : W := mkw 0x1be006e00ea03481 0x06f801b803a80d20 0xcbe007000ff83802 0x32f801c003fe0e00

def z583 : W := mkw 0x1be006e00ea03481 0x06f801b803a80d20 0xdf8007800f003f03 0x37e001e003c00fc0

def z584 : W := mkw 0x13e006e8000836c1 0x04f801ba00020db0 0xd7e007f800003fe3 0xb5f801fe00000ff8

def z585 : W := mkw 0x829204820a012400 0x20a4812082804900 0x0000000000000000 0x0000000000000000

def z586 : W := mkw 0x0001480001578000 0x800052000055e000 0x000000000007c000 0x000000000001f000

def z587 : W := mkw 0x1ea15cb9bb7e276d 0x07a8572e6edf89db 0xbce3f8fff3fe07fd 0xef38fe3ffcff81ff

def z588 : W := mkw 0x7bfffff77ff7d8b4 0xdefffffddffdf62d 0xfffffffffffff8fe 0xfffffffffffffe3f

def z589 : W := mkw 0x2bfba8000b350000 0x8afeea0002cd4000 0xe3fff80003380000 0x38fffe0000ce0000

def z590 : W := mkw 0x500407ec50087ef5 0x140101fb14021fbd 0x140007fc70003fff 0xc50001ff1c000fff

def z591 : W := mkw 0x4148c24054c2d8b4 0x105230901530b62d 0x0c40c0407cc7f8fe 0xc31030101f31fe3f

def z592 : W := mkw 0x0140424014c210a4 0x0050109005308429 0xff40c7447cc638fe 0xffd031d11f318e3f

def z593 : W := mkw 0x41440344548058b4 0x105100d11520162d 0xdf4007447cc038fe 0xf7d001d11f300e3f

def z594 : W := mkw 0x100014b320000000 0x4400052cc8000000 0x000000bb80000000 0x0000002ee0000000

def z595 : W := mkw 0x33fef7f764c28000 0x4cffbdfdd930a000 0xfbfffffffcc7c000 0x3effffffff31f000

def z596 : W := mkw 0x43ccc7c45ec2fcb4 0x10f331f117b0bf2d 0xffdcc7c47fc7ffff 0xfff731f11ff1ffff

def z597 : W := mkw 0x82971597ab056d18 0x20a5c565eac15b46 0xffffffffff07ff1f 0x7fffffffffc1ffc7

def z598 : W := mkw 0x196002680ea836c1 0x0658009a03aa0db0 0x0c6000780ff83fe3 0x8318001e03fe0ff8

def z599 : W := mkw 0x73fef7f774c290a4 0x5cffbdfddd30a429 0xf3fffffff0c000e0 0xbcfffffffc300038

def z600 : W := mkw 0x0001000081040108 0x0000400020410042 0x0083008383000701 0x0020c020e0c001c0

def z601 : W := mkw 0x829304828b056d18 0x20a4c120a2c15b46 0x0c8300838f07ff1f 0x4320c020e3c1ffc7

def z602 : W := mkw 0x23fae00004c28000 0x08feb8000130a000 0xebfff8000cc7c000 0x3afffe000331f000

def z603 : W := mkw 0x04011811a1140108 0x0100460468450042 0x0003380380000000 0x0000ce00e0000000

def z604 : W := mkw 0x414c83445480d8b4 0x105320d11520362d 0x571c07447c01f8fe 0xd5c701d11f007e3f

def z605 : W := mkw 0x4148824044809080 0x1052209011202420 0x0000000000000000 0x0000000000000000

def z606 : W := mkw 0x3bfeb7ff6a282641 0x4effadffda8a0990 0xf3fffffff3380701 0x3cfffffffcce01c0

def z607 : W := mkw 0x83dfc5868fc7ed18 0x20f7f161a3f1fb46 0xffdfc7878fc7ff1f 0x7ff7f1e1e3f1ffc7

def z608 : W := mkw 0x5be407ec5ea87ef5 0x16f901fb17aa1fbd 0xdfe007fc7ff83fff 0xf7f801ff1ffe0fff

def z609 : W := mkw 0x0144034404805890 0x005100d101201624 0xff5c07440cc7f8fe 0xffd701d10331fe3f

def z610 : W := mkw 0x0001581121560000 0x0000560448558000 0xb8e3f8fff3fe0000 0x2e38fe3ffcff8000

def z611 : W := mkw 0x44015819b5dedbfc 0x110056066d77b6ff 0xbce3f8ffffffffff 0xef38fe3fffffffff

def z612 : W := mkw 0x33fab4b320000000 0x4cfead2cc8000000 0xe3fff8bb80000000 0x38fffe2ee0000000

def z613 : W := mkw 0x829705868b052508 0x20a5c161a2c14942 0xf39f078783000701 0x3ce7c1e1e0c001c0

def z614 : W := mkw 0x1be106e88fac37c9 0x06f841ba23eb0df2 0xffe307ff8ffe3fff 0xfff8c1ffe3ff8fff

def z615 : W := mkw 0x03e0000000000000 0x00f8000000000000 0xc3e0000000000000 0x30f8000000000000

def z616 : W := mkw 0x3bfbea680fff92c1 0x8efefa9a03ffe4b0 0xebfff8780fffc0e0 0xbafffe1e03fff038

def z617 : W := mkw 0x1be006e804a812c1 0x06f801ba012a04b0 0xd3e007f800f800e0 0xb4f801fe003e0038

def z618 : W := mkw 0x2969e80005f68000 0x8a5a7a00017da000 0xa8e3f80003fe0000 0x2a38fe0000ff8000

def z619 : W := mkw 0x13e006e800080240 0x04f801ba00020090 0xdfe007f803f807e1 0xb7f801fe00fe01f8

def z620 : W := mkw 0x36b33cbba11c0348 0x4daccf2ee84700d2 0x00a338bb83380701 0x0028ce2ee0ce01c0

def z621 : W := mkw 0x080148080fffb6c1 0x8200520203ffedb0 0x0c0000000fffffe3 0x8300000003fffff8

def z622 : W := mkw 0x04015819b15e036c 0x010056066c5780db 0x2c03f807f3fe07fd 0xcb00fe01fcff81ff

def z623 : W := mkw 0x400c81044000c810 0x1003204110003204 0x001c00000001c000 0x0007000000007000

def z624 : W := mkw 0x014c834444801080 0x005320d111200420 0xff5cc7447cc038e2 0xbfd731d11f300e38

def z625 : W := mkw 0x04015819315e0264 0x010056064c578099 0xa8e3f87873fe00e0 0xaa38fe1e1cff8038

def z626 : W := mkw 0x454cd35df4cadbfc 0x115334d77d32b6ff 0xff5cc7fffcc7ffff 0xffd731ffff31ffff

def z627 : W := mkw 0x3ab234bb2a282641 0x4eac8d2eca8a0990 0x00a338bb83380701 0x0028ce2ee0ce01c0

def z628 : W := mkw 0x414cc3445042c834 0x105330d11410b20d 0xf35cc7447007c01c 0x7cd731d11c01f007

def z629 : W := mkw 0x73fef7f77042c834 0x5cffbdfddc10b20d 0xf3fffffff007c01c 0x7cfffffffc01f007

def z630 : W := mkw 0x06975d9fb15e036c 0x01a5d767ec5780db 0xfffffffff3fe07fd 0xfffffffffcff81ff

def z631 : W := mkw 0x1be006e80ea836c1 0x06f801ba03aa0db0 0x00e000f803f807e1 0x8038003e00fe01f8

def z632 : W := mkw 0x0000000000000000 0x0000000000000000 0x9c80008003000701 0x2720002000c001c0

def z633 : W := mkw 0x514cd7f774c2d8b4 0x545335fddd30b62d 0xff5cc7fffcc7f8fe 0xffd731ffff31fe3f

def z634 : W := mkw 0x1aa004a00a202401 0x06a8012802880900 0x0000000000000000 0x0000000000000000

def z635 : W := mkw 0x5bec87ec4ea8fed1 0x16fb21fb13aa3fb4 0xdffc07f80ff9ffe3 0xb7ff01fe03fe7ff8

def z636 : W := mkw 0x029304800b052400 0x00a4c12002c14900 0xff9f07800f07ff03 0x3fe7c1e003c1ffc0

def z637 : W := mkw 0xabffe9068ff7c918 0xaafffa41a3fdf246 0xebfff8078fffc01c 0x7afffe01e3fff007

def z638 : W := mkw 0x3bfaa6e00ea1b481 0x8efea9b803a86d20 0x431c07000c01f802 0x10c701c003007e00

def z639 : W := mkw 0x1be004a80ea82641 0x06f8012a03aa0990 0xcbe000b80ff80701 0x32f8002e03fe01c0

def z640 : W := mkw 0x029300008b050108 0x00a4c00022c14042 0xff9f00878f07c71d 0x7fe7c021e3c1f1c7

def z641 : W := mkw 0x3bfbeca80fffa641 0x8efefb2a03ffe990 0xebfff8b80fffc701 0x3afffe2e03fff1c0

def z642 : W := mkw 0xc7dfdfdfffdffffc 0x31f7f7f7fff7ffff 0xffffffffffffffff 0xffffffffffffffff

def z643 : W := mkw 0x2eb37819bb7f036c 0x8bacde066edfc0db 0xbce3f8fff3fe07fd 0xef38fe3ffcff81ff

def z644 : W := mkw 0x33feb7ff600836c1 0x4cffadffd8020db0 0xf7fffffff0003fe3 0xbdfffffffc000ff8

def z645 : W := mkw 0x3168a26040000000 0x4c5a289810000000 0x0000000000000000 0x0000000000000000

def z646 : W := mkw 0x000100000b050000 0x0000400002c14000 0x080000000f07c000 0x0200000003c1f000

def z647 : W := mkw 0x0400581130520024 0x010016044c148009 0x0000f80070000000 0x00003e001c000000

def z648 : W := mkw 0x7bffefec5ffffef5 0x9efffbfb17ffffbd 0xfffffffc7fffffff 0xffffffff1fffffff

def z649 : W := mkw 0xabfea5860ea1ec10 0xaaffa96183a87b04 0x431c07000c01f802 0x10c701c003007e00

def z650 : W := mkw 0x100407e640000000 0x440101f990000000 0x0000070000000000 0x000001c000000000

def z651 : W := mkw 0x414cc34454c2d8b4 0x105330d11530b62d 0x205cc04470c7c0fc 0xc81730111c31f03f

def z652 : W := mkw 0x929717f7eb056d18 0x64a5c5fdfac15b46 0xff9f07ffff07ff1f 0x7fe7c1ffffc1ffc7

def z653 : W := mkw 0x37fffff7f156012c 0x4dfffffdfc55804b 0xf3fffffff006001c 0x7cfffffffc018007

def z654 : W := mkw 0x829701068b054918 0x20a5c041a2c15246 0xeb9f00078f07c01c 0x7ae7c001e3c1f007

def z655 : W := mkw 0x04014808915e036c 0x01005202245780db 0xace3f80003fe07fd 0xeb38fe0000ff81ff

def z656 : W := mkw 0x0be004800ea02400 0x02f8012003a80900 0xdfe007800ff83f03 0x37f801e003fe0fc0

def z657 : W := mkw 0x04014808915e036c 0x01005202245780db 0xbc40c04473fe07fd 0xef1030111cff81ff

def z658 : W := mkw 0x1160026000000000 0x0458009800000000 0x0060007800000000 0x0018001e00000000

def z659 : W := mkw 0x0000000000000000 0x0000000000000000 0x88e0000003f80000 0x2238000000fe0000

def z660 : W := mkw 0x23feb11760000000 0x48ffac45d8000000 0xe3fff807f0000000 0x38fffe01fc000000

def z661 : W := mkw 0x4549da59f5de93ec 0x115276967d77a4fb 0xbce3f8fff3fe07fd 0xef38fe3ffcff81ff

def z662 : W := mkw 0x0be000080ea836c1 0x02f8000203aa0db0 0xcfe000000ff83fe3 0xb3f8000003fe0ff8

def z663 : W := mkw 0x9be106e88fad7fd9 0x26f841ba23eb5ff6 0xdfe007f80fffffff 0xf7f801fe03ffffff

def z664 : W := mkw 0x1960026804a812c1 0x0658009a012a04b0 0x9ce000f803f807e1 0xa738003e00fe01f8

def z665 : W := mkw 0x100006e000000000 0x040001b800000000 0x100007f800000000 0x040001fe00000000

def z666 : W := mkw 0x8297058681054918 0x20a5c161a0415246 0xf39f07878007c01c 0x7ce7c1e1e001f007

def z667 : W := mkw 0x32b635b720000000 0x4cad8d6dc8000000 0xf3bf3fbf80000000 0x3cefcfefe0000000

def z668 : W := mkw 0x4004034440005890 0x100100d110001624 0x0000070000003802 0x000001c000000e00

def z669 : W := mkw 0x4148c24054c290a4 0x105230901530a429 0xbc40c04470c600fc 0xef1030111c31803f

def z670 : W := mkw 0x0a8004880ea836c1 0x02a0012203aa0db0 0xdf8007800ff83fe3 0xb7e001e003fe0ff8

def z671 : W := mkw 0x10000268000812c1 0x0400009a000204b0 0x00000078000000e0 0x8000001e00000038

def z672 : W := mkw 0x1d615a79b5fe13ed 0x0758569e6d7f84fb 0xbce3f8fff3fe07fd 0xef38fe3ffcff81ff

def z673 : W := mkw 0xf3fff7f7ffc7fdbc 0x7cfffdfdfff1ff6f 0xffffffffffc7ffff 0xfffffffffff1ffff

def z674 : W := mkw 0x1bf607ee0ea836c1 0x06fd81fb83aa0db0 0xffff07ff8ff83fe3 0xbfffc1ffe3fe0ff8

def z675 : W := mkw 0x2ffbf8193fff8264 0x8bfefe064fffe099 0xebfff8787fffc0e0 0xbafffe1e1ffff038

def z676 : W := mkw 0xbbfffff7eff7ed18 0xeefffffdfbfdfb46 0xffffffffffffff1f 0x7fffffffffffffc7

def z677 : W := mkw 0xb2b334b3ab052508 0x6caccd2ceac14942 0x00a338bb83000701 0x0028ce2ee0c001c0

def z678 : W := mkw 0x0405591db15e4b7c 0x010156476c5792df 0xffffffffffffffff 0xffffffffffffffff

def z679 : W := mkw 0xc29745869fc7fdbc 0x30a5d161a7f1ff6f 0xff9f07878fc7ffff 0xffe7c1e1e3f1ffff

def z680 : W := mkw 0x1fe016f9bea837ed 0x07f805be6faa0dfb 0xdfe007fffff83fff 0xf7f801fffffe0fff

def z681 : W := mkw 0x9bf607ee0ea97ed1 0x26fd81fb83aa5fb4 0xdffc07f80ff9ffe3 0xb7ff01fe03fe7ff8

def z682 : W := mkw 0x8a974d868ff7ed18 0xa2a5d361a3fdfb46 0xff9f07878fffff1f 0x7fe7c1e1e3ffffc7

def z683 : W := mkw 0x3be8eee80efab6c1 0x8efa3bba03beadb0 0xdfe0fff80ff83fe3 0xb7f83ffe03fe0ff8

def z684 : W := mkw 0x04015819b15e036c 0x010056066c5780db 0x0ca338bb83fe07fd 0xc328ce2ee0ff81ff

def z685 : W := mkw 0x2d69f819b5fe836c 0x8b5a7e066d7fa0db 0xbce3f8fff3fe07fd 0xef38fe3ffcff81ff

def z686 : W := mkw 0x36b37cbbb15e036c 0x4dacdf2eec5780db 0xbce3f8fff3fe07fd 0xef38fe3ffcff81ff

def z687 : W := mkw 0x5be046e81eeafef5 0x16f811ba07babfbd 0xdfe007f80fffffff 0xf7f801fe03ffffff

def z688 : W := mkw 0x04014808915e036c 0x01005202245780db 0xbc83008783fe07fd 0xef20c021e0ff81ff

def z689 : W := mkw 0x03dbc0000fc78000 0x00f6f00003f1e000 0xebdfc0000fc7c000 0x3af7f00003f1f000

def z690 : W := mkw 0x8297058e8b0d6f58 0x20a5c163a2c35bd6 0xffff07ff8fffffff 0xffffc1ffe3ffffff

def z691 : W := mkw 0x414c83444480d890 0x105320d111203624 0xdf5c07400cc1f8e2 0xb7d701d003307e38

def z692 : W := mkw 0x800505868b056d18 0x20014161a2c15b46 0x1c0007878f07ff1f 0x470001e1e3c1ffc7

def z693 : W := mkw 0x3bf236fb2ea836c1 0x4efc8dbecbaa0db0 0xdfe33ffb8ff83fe3 0xb7f8cffee3fe0ff8

def z694 : W := mkw 0x028000000a000000 0x00a0000002800000 0xcb8000000f000000 0x32e0000003c00000

def z695 : W := mkw 0x33feb7f760000000 0x4cffadfdd8000000 0x531c07fff0000000 0x14c701fffc000000

def z696 : W := mkw 0x829304828b052508 0x20a4c120a2c14942 0xbc8300878306071d 0x6f20c021e0c181c7

def z697 : W := mkw 0x00014808015e0240 0x0000520200578090 0xbce3f8f803fe07e1 0xaf38fe3e00ff81f8

def z698 : W := mkw 0x04005819305a0264 0x010016064c168099 0xb0e3f8fff0f800e0 0xac38fe3ffc3e0038

def z699 : W := mkw 0xa29fed868b57ed18 0xa8a7fb61a2d5fb46 0xff9fff878f07ff1f 0x7fe7ffe1e3c1ffc7

def z700 : W := mkw 0x2012301320000000 0x48048c04c8000000 0x0003380380000000 0x0000ce00e0000000

def z701 : W := mkw 0x929707ee8b0d7fd9 0x24a5c1fba2c35ff6 0xff9f07ff8f07ffff 0xffe7c1ffe3c1ffff

def z702 : W := mkw 0x3bfea7ee4ea836c1 0x4effa9fb93aa0db0 0xdffc07f80ff83fe3 0xb7ff01fe03fe0ff8

def z703 : W := mkw 0x8296058680006d18 0x20a58161a0001b46 0xf79f078780003f1f 0x7de7c1e1e0000fc7

def z704 : W := mkw 0x1be417ff6ea836c1 0x46f905ffdbaa0db0 0xdfe007fffff83fe3 0xb7f801fffffe0ff8

def z705 : W := mkw 0x14055ffff15e036c 0x450157fffc5780db 0xbce3fffff3fe07fd 0xef38fffffcff81ff

def z706 : W := mkw 0x1bec87ec4ea836c1 0x06fb21fb13aa0db0 0xfffcc7fc7ff83fe3 0xbfff31ff1ffe0ff8

def z707 : W := mkw 0xb169b271eb056d18 0x6c5a6c9c7ac15b46 0x0c60f8787f07ff1f 0x43183e1e1fc1ffc7

def z708 : W := mkw 0x414cc34454c2d8b4 0x105330d11530b62d 0xffdfc7c7fcc7f8fe 0xfff7f1f1ff31fe3f

def z709 : W := mkw 0x0c01480895fe836c 0x83005202257fa0db 0x0c00000003fe07fd 0xc300000000ff81ff

def z710 : W := mkw 0x303eb13760000000 0x4c0fac4dd8000000 0x203ff83ff0000000 0x080ffe0ffc000000

def z711 : W := mkw 0x2bfbe8000ff78000 0x8afefa0003fde000 0xfbfff8f80fffc000 0x3efffe3e03fff000

def z712 : W := mkw 0x04014808915e036c 0x01005202245780db 0x04000000000607fd 0xc1000000000181ff

def z713 : W := mkw 0x829705868b056d18 0x20a5c161a2c15b46 0xffffff878f07ff1f 0x7fffffe1e3c1ffc7

def z714 : W := mkw 0x414cc34454c2d8b4 0x105330d11530b62d 0x4f5cc7407cc7f8fe 0xd3d731d01f31fe3f

def z715 : W := mkw 0x33e8b6f160000000 0x4cfa2dbc58000000 0xf3e3fffff0000000 0x3cf8fffffc000000

def z716 : W := mkw 0x8017010681054918 0x2005c041a0415246 0xff9f07878f07ff1f 0x7fe7c1e1e3c1ffc7

def z717 : W := mkw 0x6d68fa5974fa92e4 0x9b5a3e965d3ea4b9 0x0060f87870f800e0 0x80183e1e1c3e0038

def z718 : W := mkw 0x3bfbeee00ff7b481 0x8efefbb803fded20 0xffffff400ffff8e2 0xbfffffd003fffe38

def z719 : W := mkw 0x0000048800082640 0x0000012200020990 0x9ce007f803f83fe3 0xa73801fe00fe0ff8

def z720 : W := mkw 0x297be80005f78000 0x8a5efa00017de000 0xeb7ff8000cffc000 0x3adffe00033ff000

def z721 : W := mkw 0xf3feb7f76e81fc90 0x7cffadfddba07f24 0xf3fffffffc01f802 0x3cffffffff007e00

def z722 : W := mkw 0x2ffab019bea9836c 0x8bfeac066faa60db 0x571c00fffc01c7fd 0xd5c7003fff0071ff

def z723 : W := mkw 0x281eb11f6ea836c1 0x4a07ac47dbaa0db0 0x2c1ff807fff83fe3 0x8b07fe01fffe0ff8

def z724 : W := mkw 0x2bfbec800ff7a400 0x8afefb2003fde900 0xebfff8800fffc701 0x3afffe2003fff1c0

def z725 : W := mkw 0x04015819b15f836c 0x810056066c57e0db 0xbce3f8fff3ffc7fd 0xef38fe3ffcfff1ff

def z726 : W := mkw 0x72b274b334c2d8b4 0x5cac9d2ccd30b62d 0x0ca338bb8cc7f8fe 0xc328ce2ee331fe3f

def z727 : W := mkw 0x180006e80ea836c1 0x060001ba03aa0db0 0x9ce007f80ff83fe3 0xa73801fe03fe0ff8

def z728 : W := mkw 0x04014808915e4b7c 0x01005202245792df 0x0c0000000fffffff 0xc300000003ffffff

def z729 : W := mkw 0x829705868b056d18 0x20a5c161a2c15b46 0x6f1f07078f07ff1f 0x5bc7c1c1e3c1ffc7

def z730 : W := mkw 0x3bfeb7f764a01081 0x4effadfdd9280420 0xf3fffffff0000000 0x3cfffffffc000000

def z731 : W := mkw 0x414cc34454c2d8b4 0x105330d11530b62d 0x5f1c07447cc7f8fe 0xd7c701d11f31fe3f

def z732 : W := mkw 0x454d9b5de59cdbd8 0x115366d7796736f6 0x43bf3fbb8f39ff03 0x10efcfeee3ce7fc0

def z733 : W := mkw 0x33feb7f764801080 0x4cffadfdd9200420 0xf3fffffff0c000e0 0xbcfffffffc300038

def z734 : W := mkw 0xabfbe8028ff78108 0xaafefa00a3fde042 0xebfff8038fffc000 0x3afffe00e3fff000

def z735 : W := mkw 0x940417ffb0087ffd 0x250105ffec021fff 0x140007fff0003fff 0xc50001fffc000fff

def z736 : W := mkw 0x2ffbe8089fff836c 0x8bfefa0227ffe0db 0x4f1c00000fffc7fd 0xd3c7000003fff1ff

def z737 : W := mkw 0x829605868a016d18 0x20a58161a2805b46 0xff1c07878c07ff1f 0x7fc701e1e301ffc7

def z738 : W := mkw 0x73feb7f76480d890 0x5cffadfdd9203624 0xfffffffffc07f81e 0x7fffffffff01fe07

def z739 : W := mkw 0x6bfbea405ff790a4 0x9afefa9017fde429 0xfffff8447fffc0fc 0xfffffe111ffff03f

def z740 : W := mkw 0x2bfbea400ff78000 0x8afefa9003fde000 0xfbffff400fffc000 0x3effffd003fff000

def z741 : W := mkw 0x2a9be8000ff78000 0x8aa6fa0003fde000 0xeb9ff8000fffc000 0x3ae7fe0003fff000

def z742 : W := mkw 0x0140125120000000 0x0050049448000000 0xf3e3fffff0000000 0x3cf8fffffc000000

def z743 : W := mkw 0x3bfeb7f76ea01080 0x4effadfddba80420 0xfffffffffff838e2 0xbffffffffffe0e38

def z744 : W := mkw 0x301beee8015fb6c1 0x8c06fbba0057edb0 0x341ffff80007ffe3 0x8d07fffe0001fff8

def z745 : W := mkw 0x33feb7f760000000 0x4cffadfdd8000000 0x20fff8fff0000000 0x083ffe3ffc000000

def z746 : W := mkw 0x5aacc5ac5a6aee75 0x16ab316b169abb9d 0x20bcc0bc733fc71d 0x482f302f1ccff1c7

def z747 : W := mkw 0x3bf226e80ea936c1 0x8efc89ba03aa4db0 0xdfe007f80ff83fe3 0xb7f801fe03fe0ff8

def z748 : W := mkw 0x1fe15ef1bff635ad 0x07f857bc6ffd8d6b 0x6303ff07fc06381e 0x58c0ffc1ff018e07

def z749 : W := mkw 0x4404111df0084b7c 0x110104477c0212df 0x140000fff00007fd 0xc500003ffc0001ff

def z750 : W := mkw 0x0148901120000000 0x0052240448000000 0xf3fff8fff0000000 0x3cfffe3ffc000000

def z751 : W := mkw 0x100417f760000000 0x440105fdd8000000 0x3003fffff0000000 0x0c00fffffc000000

def z752 : W := mkw 0x2bfbec800ff7a400 0x8afefb2003fde900 0xebffff000ffff802 0x3affffc003fffe00

def z753 : W := mkw 0x0004010480004918 0x0001004120001246 0xff1c07878c07ff1f 0x7fc701e1e301ffc7

def z754 : W := mkw 0x317ab27360000000 0x4c5eac9cd8000000 0x0063f87bf0000000 0x0018fe1efc000000

def z755 : W := mkw 0x4004410414c2d8b4 0x100110410530b62d 0xff5cc7447cc7f8fe 0xffd731d11f31fe3f

def z756 : W := mkw 0x2bfbe8000ff78000 0x8afefa0003fde000 0x4bbf38000fffc000 0x12efce0003fff000

def z757 : W := mkw 0x2bfbe8000ff78000 0x8afefa0003fde000 0x6b1ff8000fffc000 0x1ac7fe0003fff000

def z758 : W := mkw 0xc3dbc6c2dfc7b5ac 0x30f6f1b0b7f1ed6b 0x00c3c0c3f3c007e1 0x8030f030fcf001f8

def z759 : W := mkw 0xaab725868b256d18 0xaaadc961a2c95b46 0xff9f07878f07ff1f 0x7fe7c1e1e3c1ffc7

def z760 : W := mkw 0x04001019b008036c 0x010004066c0200db 0xbce3f8fff3f807fd 0xef38fe3ffcfe01ff

def z761 : W := mkw 0x2bfae80004f28000 0x8afeba00013ca000 0xebfff8000cffc000 0x3afffe00033ff000

def z762 : W := mkw 0xb3feb7f76a016c10 0x6cffadfdda805b04 0xffffffffff01ff03 0x3fffffffffc07fc0

def z763 : W := mkw 0x0000101120000000 0x0000040448000000 0x00e3f8fbf0000000 0x0038fe3efc000000

def z764 : W := mkw 0x2968e80004f28000 0x8a5a3a00013ca000 0x437cf8000cf9c000 0x10df3e00033e7000

def z765 : W := mkw 0x33feb7f76a002400 0x4cffadfdda800900 0xf3fffffffc003802 0x3cffffffff000e00

def z766 : W := mkw 0x040148089b5e276c 0x0100520226d789db 0x0c0000000ffe3fff 0xc300000003ff8fff

def z767 : W := mkw 0x1160127120000000 0x0458049c48000000 0xb0e3f8fff0000000 0x2c38fe3ffc000000

def z768 : W := mkw 0x0c01480895fe13ed 0x03005202257f84fb 0x0c00000003fe07fd 0xc300000000ff81ff

def z769 : W := mkw 0x2bfaa0000ea18000 0x8afea80003a86000 0xebfff8000ff9c000 0x3afffe0003fe7000

def z770 : W := mkw 0x9977036e85ad5bd9 0x265dc0dba16b56f6 0x207f007f80ffc0fc 0xc81fc01fe03ff03f

def z771 : W := mkw 0x2bfbe8000ff78000 0x8afefa0003fde000 0xfbfff8447fffc000 0x3efffe111ffff000

def z772 : W := mkw 0x37ffefeed15e036c 0x4dfffbfbb45780db 0x4f1c070003fe07fd 0xd3c701c000ff81ff

def z773 : W := mkw 0x414c83445480d8b4 0x105320d11520362d 0xff1c07447c07f8fe 0xffc701d11f01fe3f

def z774 : W := mkw 0x2bfae0000ee28000 0x0afeb80003b8a000 0xebfff8000fffc000 0x3afffe0003fff000

def z775 : W := mkw 0x0001480001560000 0x0000520000558000 0xebfff8000fffc000 0x3afffe0003fff000

def z776 : W := mkw 0x04015819b15e036c 0x010056066c5780db 0x20e3f8fff3fe07fd 0xc838fe3ffcff81ff

def z777 : W := mkw 0x86965d9f3a5b6e74 0x21a59767ce96db9d 0x437cff787cf9f8e2 0x90df3fde1f3e7e38

def z778 : W := mkw 0x2bfbec800ff78000 0x8afefb2003fde000 0xfbffff800fffc000 0x3effffe003fff000

def z779 : W := mkw 0x215be80005d78000 0x8856fa000175e000 0xebfff8000fffc000 0x3afffe0003fff000

def z780 : W := mkw 0x297be80005f78000 0x8a5efa00017de000 0xa8fff80003ffc000 0x2a3ffe0000fff000

def z781 : W := mkw 0xa2972d868b156d18 0xa8a5cb61a2c55b46 0xff9f3f878f07ff1f 0x7fe7cfe1e3c1ffc7

def z782 : W := mkw 0x614ceb4454d2d8b4 0x98533ad11534b62d 0xff5cff447cc7f8fe 0xffd73fd11f31fe3f

def z783 : W := mkw 0x1be006e80ea836c1 0x06f801ba03aa0db0 0x5f0007f80ff83fe3 0x97c001fe03fe0ff8

def z784 : W := mkw 0x0bf348000ff70000 0x02fcd20003fdc000 0xebfff8000fffc000 0x3afffe0003fff000

def z785 : W := mkw 0xc40417dff0087ffc 0x310105f7fc021fff 0x140007fff0003fff 0xc50001fffc000fff

def z786 : W := mkw 0x0be9c8000ff68000 0x02fa720003fda000 0xebfff8000fffc000 0x3afffe0003fff000

def z787 : W := mkw 0x0004111520004810 0x0001044548001204 0xfffffffffc07f81e 0x7fffffffff01fe07

def z788 : W := mkw 0x414cc34454c2d8b4 0x105330d11530b62d 0x771cc7447c07f8fe 0xddc731d11f01fe3f

def z789 : W := mkw 0x829705868b056d18 0x20a5c161a2c15b46 0xffff07878fffff1f 0x7fffc1e1e3ffffc7

def z790 : W := mkw 0x028505848b046d18 0x00a1416122c11b46 0xff9f07878f07ff1f 0x7fe7c1e1e3c1ffc7

def z791 : W := mkw 0x2bfbe8008ff78108 0x8afefa0023fde042 0xebfff8078fffc01c 0x7afffe01e3fff007

def z792 : W := mkw 0x829705868b056d18 0x20a5c161a2c15b46 0xffdfc7c7ff07ff1f 0x7ff7f1f1ffc1ffc7

def z793 : W := mkw 0x2bfbe8000ff78000 0x8afefa0003fde000 0x4b7cf8000fffc000 0x12df3e0003fff000

def z794 : W := mkw 0x3bfbeca20ff78000 0xcefefb2883fde000 0xebfff8000fffc000 0x3afffe0003fff000

def z795 : W := mkw 0x2bfbe8000ff78000 0x8afefa0003fde000 0x43fff8000ff9c000 0x10fffe0003fe7000

def z796 : W := mkw 0x18055ff76ff78000 0xc60157fddbfde000 0x180007ffffffc000 0x060001fffffff000

def z797 : W := mkw 0x201be80001578000 0x8806fa000055e000 0x281ff80003ffc000 0x0a07fe0000fff000

def z798 : W := mkw 0x2ab328000b350000 0x8aacca0002cd4000 0x43bf38000f39c000 0x10efce0003ce7000

def z799 : W := mkw 0x3020303120000000 0x4c080c0c48000000 0xb0e3f8fff0000000 0x2c38fe3ffc000000

def z800 : W := mkw 0x33fab6f120000000 0x0cfeadbc48000000 0xf3fffffff0000000 0x3cfffffffc000000

def z801 : W := mkw 0x3be8a6e84ea836c1 0x4efa29ba13aa0db0 0xdfe007f80ff83fe3 0xb7f801fe03fe0ff8

def z802 : W := mkw 0x283be80001778000 0x8a0efa00005de000 0x203ff800003fc000 0x080ffe00000ff000

def z803 : W := mkw 0x0148c24014c290a4 0x005230900530a429 0xff5cc7447cc7f8fe 0xffd731d11f31fe3f

def z804 : W := mkw 0x04014808915e036c 0x01005202245780db 0x0000000003f807e1 0x8000000000fe01f8

def z805 : W := mkw 0xc41fd917f157c93c 0x3107f645fc55f24f 0x201ff807f007c01c 0x4807fe01fc01f007

def z806 : W := mkw 0x1be886e80ea836c1 0x06fa21ba03aa0db0 0xfffcc7f80ff83fe3 0xbfff31fe03fe0ff8

def z807 : W := mkw 0x2bfbe8009ff7812c 0x8afefa0027fde04b 0xfffff8c7ffffc7fd 0xfffffe31fffff1ff

def z808 : W := mkw 0x1960026804a812c1 0x0658009a012a04b0 0xdfe007f80ff83fe3 0xb7f801fe03fe0ff8

def z809 : W := mkw 0x0401480895de836c 0x010052022577a0db 0x0c0000000fffc7fd 0xc300000003fff1ff

def z810 : W := mkw 0x73feb7f760005890 0x5cffadfdd8001624 0xf3fffffff0003802 0x3cfffffffc000e00

def z811 : W := mkw 0x3bfeb7f764a00000 0x4effadfdd9280000 0xf3fffffff0f80000 0x3cfffffffc3e0000

def z812 : W := mkw 0x04014808915e036c 0x01005202245780db 0x9c40004003fe07fd 0xe710001000ff81ff

def z813 : W := mkw 0x2bfbe8000ff78000 0x8afefa0003fde000 0x63bff8000f3fc000 0x18effe0003cff000

def z814 : W := mkw 0x1be006e80ea836c1 0x06f801ba03aa0db0 0xffe0c7fc7ff83fe3 0xbff831ff1ffe0ff8

def z815 : W := mkw 0x00005019304a0264 0x000014064c128099 0xbce3f8fff3fe07fd 0xef38fe3ffcff81ff

def z816 : W := mkw 0x0c0148089fffb7ed 0x8300520227ffedfb 0x0c0000000fffffff 0xc300000003ffffff

def z817 : W := mkw 0x2bfbe80005f78000 0x8afefa00017de000 0xe3fff80000ffc000 0x38fffe00003ff000

def z818 : W := mkw 0x454dcb4cd5dedbfc 0x115372d33577b6ff 0x4f1c07000fffffff 0xd3c701c003ffffff

def z819 : W := mkw 0x6ab72b445b3558b4 0x9aadcad116cd562d 0x14a33f44733838fe 0xc528cfd11cce0e3f

def z820 : W := mkw 0x2bfbec820ff78000 0x8afefb2083fde000 0xebfff8838fffc000 0x3afffe20e3fff000

def z821 : W := mkw 0x33feb7f76a006c10 0x4cffadfdda801b04 0xffffffffff07ff1f 0x7fffffffffc1ffc7

def z822 : W := mkw 0x04014808915e036c 0x01005202245780db 0x9c80008003fe07fd 0xe720002000ff81ff

def z823 : W := mkw 0x317eb37760000000 0x4c5facddd8000000 0xb0fff8fff0000000 0x2c3ffe3ffc000000

def z824 : W := mkw 0x1be006e80ea836c1 0x06f801ba03aa0db0 0xffe007fc0ffe3fff 0xfff801ff03ff8fff

def z825 : W := mkw 0x0548d019b4ca836c 0x015234066d32a0db 0xff5cc0fffcc7c7fd 0xffd7303fff31f1ff

def z826 : W := mkw 0x2bfba8000b350000 0x8afeea0002cd4000 0xebfff8000f3fc000 0x3afffe0003cff000

def z827 : W := mkw 0x0148925160000000 0x0052249458000000 0xb0e3f8fff0000000 0x2c38fe3ffc000000

def z828 : W := mkw 0x23feb11760000000 0x48ffac45d8000000 0xf3fff8fff0000000 0x3cfffe3ffc000000

def z829 : W := mkw 0x8017058681056d18 0x2005c161a0415b46 0xff1f07878c07ff1f 0x7fc7c1e1e301ffc7

def z830 : W := mkw 0x9ab705a68b256d19 0x26adc169a2c95b46 0xff9f07878f07ff1f 0x7fe7c1e1e3c1ffc7

def z831 : W := mkw 0x114c97f760000000 0x445325fdd8000000 0xf3fffffff0000000 0x3cfffffffc000000

def z832 : W := mkw 0x33feb7f764801080 0x4cffadfdd9200420 0xf3fffffffc003802 0x3cffffffff000e00

def z833 : W := mkw 0xaeb33c9bab3d2748 0xabaccf26eacf49d2 0x00a338bb83380701 0x0028ce2ee0ce01c0

def z834 : W := mkw 0x7568fa7974da92e4 0x5d5a3e9e5d36a4b9 0x0060f87870f800e0 0x80183e1e1c3e0038

def z835 : W := mkw 0x029308000b150000 0x00a4c20002c54000 0xebbf38000f3fc000 0x3aefce0003cff000

def z836 : W := mkw 0x04014808915e37ed 0x0100520224578dfb 0x0c00000003fe3fff 0xc300000000ff8fff

def z837 : W := mkw 0x23feb59720000000 0x08ffad65c8000000 0xf3fffffff0000000 0x3cfffffffc000000

def z838 : W := mkw 0x0949c8000ff78000 0x8252720003fde000 0xebfff8000fffc000 0x3afffe0003fff000

def z839 : W := mkw 0x33fab6f360000000 0x4cfeadbcd8000000 0xb0e3f8fff0000000 0x2c38fe3ffc000000

def z840 : W := mkw 0x2bfae8000ef38000 0x8afeba0003bce000 0xe3fff8000cf9c000 0x38fffe00033e7000

def z841 : W := mkw 0x13e006e8000836c1 0x04f801ba00020db0 0xdfe007f803f83fe3 0xb7f801fe00fe0ff8

def z842 : W := mkw 0x2bfba8000fb58000 0x8afeea0003ed6000 0xe3fff8000f39c000 0x38fffe0003ce7000

def z843 : W := mkw 0x33f236f320000000 0x4cfc8dbcc8000000 0xf3e3fffff0000000 0x3cf8fffffc000000

def z844 : W := mkw 0x229eb59760000000 0x48a7ad65d8000000 0xf3fffffff0000000 0x3cfffffffc000000

def z845 : W := mkw 0x014cc10414c2c834 0x005330410530b20d 0xff5cc7447cc7f8fe 0xffd731d11f31fe3f

def z846 : W := mkw 0x06814c889b5e276c 0x01a0532226d789db 0xdf8007800ffe3fff 0xf7e001e003ff8fff

def z847 : W := mkw 0x316cb37560000000 0x4c5b2cdd58000000 0xf3fffffff0000000 0x3cfffffffc000000

def z848 : W := mkw 0xbbfeb7f76ea17c91 0x6effadfddba85f24 0xf3fffffffc01f802 0x3cffffffff007e00

def z849 : W := mkw 0x1be006e80ea9b6c1 0x86f801ba03aa6db0 0xdfe007f80ff9ffe3 0xb7f801fe03fe7ff8

def z850 : W := mkw 0x32beb5b760000000 0x4cafad6dd8000000 0xf3bfffbff0000000 0x3cefffeffc000000

def z851 : W := mkw 0x2abbe8000b778000 0x8aaefa0002dde000 0xa8fff80003ffc000 0x2a3ffe0000fff000

def z852 : W := mkw 0x229be8000b578000 0x88a6fa0002d5e000 0xebfff8000fffc000 0x3afffe0003fff000

def z853 : W := mkw 0x33feb7f76a010000 0x4cffadfdda804000 0xf3fffffffc01c000 0x3cffffffff007000

def z854 : W := mkw 0x2bfbe8001ff78024 0x8afefa0007fde009 0xeffff8000fffc0fc 0xfbfffe0003fff03f

def z855 : W := mkw 0x44014808915e5bfc 0x11005202245796ff 0x0c00000003fe3fff 0xc300000000ff8fff

def z856 : W := mkw 0x2bfbe8000ff78000 0x8afefa0003fde000 0xffffff000ffff802 0x3fffffc003fffe00

def z857 : W := mkw 0x13f617f720000000 0x04fd85fdc8000000 0xf3fffffff0000000 0x3cfffffffc000000

def z858 : W := mkw 0x201be80001578000 0x8806fa000055e000 0x20bff800033fc000 0x082ffe0000cff000

def z859 : W := mkw 0x32beb7f760000000 0x4cafadfdd8000000 0x30bffffff0000000 0x0c2ffffffc000000

def z860 : W := mkw 0x829705868b056d18 0x20a5c161a2c15b46 0x639f07878f07ff1f 0x58e7c1e1e3c1ffc7

def z861 : W := mkw 0x414cc34454c2d8b4 0x105330d11530b62d 0x635cc7447cc7f8fe 0xd8d731d11f31fe3f

def z862 : W := mkw 0x1be006e80ea836c1 0x06f801ba03aa0db0 0x4f6007780ff83fe3 0x93d801de03fe0ff8

def z863 : W := mkw 0x028014912a002400 0x00a005244a800900 0xffe3ffffff003f03 0x3ff8ffffffc00fc0

def z864 : W := mkw 0x0280149120000000 0x00a0052448000000 0xf3e3fffff0000000 0x3cf8fffffc000000

def z865 : W := mkw 0x494ccb4454f2d8b4 0x925332d1153cb62d 0xff5cc7447cfff8fe 0xffd731d11f3ffe3f

def z866 : W := mkw 0x33feb7f760000000 0x4cffadfdd8000000 0xfffffffff006001c 0x7ffffffffc018007

def z867 : W := mkw 0x1be006e80ea836c1 0x06f801ba03aa0db0 0xffe3fff80ff83fe3 0xbff8fffe03fe0ff8

def z868 : W := mkw 0xb3feb7f760006c10 0x6cffadfdd8001b04 0xf3fffffff0003802 0x3cfffffffc000e00

def z869 : W := mkw 0x329eb7f760000000 0x4ca7adfdd8000000 0xf39ffffff0000000 0x3ce7fffffc000000

def z870 : W := mkw 0x33feb7f760003481 0x4cffadfdd8000d20 0xf3fffffff0003802 0x3cfffffffc000e00

def z871 : W := mkw 0x4c0148089fffdbfc 0x9300520227fff6ff 0x0c0000000fffffff 0xc300000003ffffff

def z872 : W := mkw 0x40044344504258b4 0x100110d11410962d 0xff5cc7447cc7f8fe 0xffd731d11f31fe3f

def z873 : W := mkw 0x301eb7f760000000 0x4c07adfdd8000000 0xb0fffffff0000000 0x2c3ffffffc000000

def z874 : W := mkw 0x0c0148089b7e276d 0x0300520226df89db 0x0c00000003fe07fd 0xc300000000ff81ff

def z875 : W := mkw 0x3bfbeee00ff7b481 0x8efefbb803fded20 0xfbfffff80ffff802 0x3efffffe03fffe00

def z876 : W := mkw 0xb2b725a68b056d18 0x6cadc969a2c15b46 0xff9f07878f07ff1f 0x7fe7c1e1e3c1ffc7

def z877 : W := mkw 0x33feb5b760000000 0x4cffad6dd8000000 0xe3fff8bff0000000 0x38fffe2ffc000000

def z878 : W := mkw 0x3bfaa6e80ea836c1 0x0efea9ba03aa0db0 0xdffc07f80ff83fe3 0xb7ff01fe03fe0ff8

def z879 : W := mkw 0x32b234b320000000 0x4cac8d2cc8000000 0x00e3f8fbf0000000 0x0038fe3efc000000

def z880 : W := mkw 0x0013480001570000 0x0004d2000055c000 0xa8fff80003ffc000 0x2a3ffe0000fff000

def z881 : W := mkw 0x0c0148089b7f036c 0x8300520226dfc0db 0x0c00000003fe07fd 0xc300000000ff81ff

def z882 : W := mkw 0x23fbe80005d68000 0x08fefa000175a000 0xebfff8000fffc000 0x3afffe0003fff000

def z883 : W := mkw 0x0a8004880ea836c1 0x02a0012203aa0db0 0xdfe007f80ff83fe3 0xb7f801fe03fe0ff8

def z884 : W := mkw 0x281be8000ff78000 0x8a06fa0003fde000 0xa8fff8000fffc000 0x2a3ffe0003fff000

def z885 : W := mkw 0x04014808915e036c 0x01005202245780db 0x00000000033e071d 0x4000000000cf81c7

def z886 : W := mkw 0x0004159720000000 0x00010565c8000000 0xb0e3fffff0000000 0x2c38fffffc000000

def z887 : W := mkw 0x829705868b056d18 0x20a5c161a2c15b46 0x4f9f07838f07ff1f 0x53e7c1e0e3c1ffc7

def z888 : W := mkw 0x73feb7f76480d890 0x5cffadfdd9203624 0xfffffffffcc1f8e2 0xbfffffffff307e38

def z889 : W := mkw 0x33feb7f760000000 0x4cffadfdd8000000 0x637fff7ff0000000 0x18dfffdffc000000

def z890 : W := mkw 0x414cc34454c2d8b4 0x105330d11530b62d 0xffffff447cc7f8fe 0xffffffd11f31fe3f

def z891 : W := mkw 0x1be006e80ea836c1 0x06f801ba03aa0db0 0xfffc07f80fffffe3 0xbfff01fe03fffff8

def z892 : W := mkw 0x2bfba0000fa50000 0x0afee80003e94000 0xebfff8000fffc000 0x3afffe0003fff000

def z893 : W := mkw 0x23fbe8000b570000 0x08fefa0002d5c000 0xebfff8000fffc000 0x3afffe0003fff000

def z894 : W := mkw 0x33feb7f760004810 0x4cffadfdd8001204 0xf7fffffff000381e 0x7dfffffffc000e07

def z895 : W := mkw 0x1aa006e80ea836c1 0x06a801ba03aa0db0 0x1ca007f80ff83fe3 0x872801fe03fe0ff8

def z896 : W := mkw 0x0297058681044918 0x00a5c161a0411246 0xff9f07878f07ff1f 0x7fe7c1e1e3c1ffc7

def z897 : W := mkw 0x297be8000ff78000 0x8a5efa0003fde000 0x287ff8000fffc000 0x0a1ffe0003fff000

def z898 : W := mkw 0x196002680ea836c1 0x0658009a03aa0db0 0xdf6007780ff83fe3 0xb7d801de03fe0ff8

def z899 : W := mkw 0x414cc34454c2d8b4 0x105330d11530b62d 0xfffcc7fc7cc7f8fe 0xffff31ff1f31fe3f

def z900 : W := mkw 0x0000101120000000 0x0000040448000000 0xbce3f8fff3000701 0x2f38fe3ffcc001c0

def z901 : W := mkw 0x04014808915e036c 0x01005202245780db 0x0000000000fe00fc 0xc0000000003f803f

def z902 : W := mkw 0x2bfba8000fb58000 0x8afeea0003ed6000 0xebbf38000f3fc000 0x3aefce0003cff000

def z903 : W := mkw 0x33feb7f760000000 0x4cffadfdd8000000 0x731ffffff0000000 0x1cc7fffffc000000

def z904 : W := mkw 0x196006e80ea836c1 0x065801ba03aa0db0 0x1c6007f80ff83fe3 0x871801fe03fe0ff8

def z905 : W := mkw 0x06931019bb0d036c 0x01a4c4066ec340db 0xff9f00ffff07c7fd 0xffe7c03fffc1f1ff

def z906 : W := mkw 0x2bfbe8000b778000 0x8afefa0002dde000 0xe3fff800033fc000 0x38fffe0000cff000

def z907 : W := mkw 0x33feb7f760000000 0x4cffadfdd8000000 0xfffffffffc003802 0x3fffffffff000e00

def z908 : W := mkw 0x2bfbea400ff79080 0x8afefa9003fde420 0xebffff000ffff802 0x3affffc003fffe00

def z909 : W := mkw 0x317eb7f760000000 0x4c5fadfdd8000000 0x307ffffff0000000 0x0c1ffffffc000000

def z910 : W := mkw 0x4548d25974ca92e4 0x115234965d32a4b9 0x0040c07870c000e0 0x8010301e1c300038

def z911 : W := mkw 0xa96ced8684f2ed18 0xaa5b3b61a13cbb46 0x1460ff8780f83f1f 0x45183fe1e03e0fc7

def z912 : W := mkw 0x0292149320000000 0x00a48524c8000000 0xb0e3f8fff0000000 0x2c38fe3ffc000000

def z913 : W := mkw 0x04014808915f836c 0x810052022457e0db 0x0c00000003ffc7fd 0xc300000000fff1ff

def z914 : W := mkw 0x3bf226ea0ea836c1 0x4efc89ba83aa0db0 0xdfe007f80ff83fe3 0xb7f801fe03fe0ff8

def z915 : W := mkw 0x84055917b156493c 0x21015645ec55924f 0x2003f807f006001c 0x4800fe01fc018007

def z916 : W := mkw 0x315eb7f760000000 0x4c57adfdd8000000 0xf35ffffff0000000 0x3cd7fffffc000000

def z917 : W := mkw 0x2bf328000fb50000 0x8afcca0003ed4000 0xebff38000fffc000 0x3affce0003fff000

def z918 : W := mkw 0x1be016f12ea03481 0x06f805bc4ba80d20 0xf3e3fffffc003802 0x3cf8ffffff000e00

def z919 : W := mkw 0x33feb7f760000000 0x4cffadfdd8000000 0x43fffffbf0000000 0x10fffffefc000000

def z920 : W := mkw 0x0000101120000000 0x0000040448000000 0xbce3f8fff0c000e0 0xaf38fe3ffc300038

def z921 : W := mkw 0x33fab27160000000 0x4cfeac9c58000000 0xf3fff8fff0000000 0x3cfffe3ffc000000

def z922 : W := mkw 0x8404159fa0086f58 0x21010567e8021bd6 0x140007bf80003f1f 0x450001efe0000fc7

def z923 : W := mkw 0x3bfbeee00ff7b481 0x8efefbb803fded20 0xffffff800fffff03 0x3fffffe003ffffc0

def z924 : W := mkw 0x8296058680006d18 0x20a58161a0001b46 0xff9f07878c07ff1f 0x7fe7c1e1e301ffc7

def z925 : W := mkw 0x2bfbe8000ff78000 0x8afefa0003fde000 0xfffff8400fffc0e0 0xbffffe1003fff038

def z926 : W := mkw 0x0be010112ea00000 0x02f804044ba80000 0xfbe3f8fffff80000 0x3ef8fe3ffffe0000

def z927 : W := mkw 0x3bf226e80ea836c1 0x0efc89ba03aa0db0 0xdfe33ff80ff83fe3 0xb7f8cffe03fe0ff8

def z928 : W := mkw 0x5d68da7974fa92e5 0x175a369e5d3ea4b9 0x0060f87870f800e0 0x80183e1e1c3e0038

def z929 : W := mkw 0x33feb7f76a000000 0x4cffadfdda800000 0xfbffffffff000000 0x3effffffffc00000

def z930 : W := mkw 0x400cc10454c2d8b4 0x100330411530b62d 0xff1cc7047cc7f8fe 0xffc731c11f31fe3f

def z931 : W := mkw 0x2168b01120000000 0x085a2c0448000000 0xb0e3f8fff0000000 0x2c38fe3ffc000000

def z932 : W := mkw 0x3bfeb7f76a200000 0x4effadfdda880000 0xf3fffffff3380000 0x3cfffffffcce0000

def z933 : W := mkw 0x33feb37760000000 0x4cffacddd8000000 0xe3fff87ff0000000 0x38fffe1ffc000000

def z934 : W := mkw 0x2bfbe8000ff7a400 0x8afefa0003fde900 0xeffff8000fffff03 0x3bfffe0003ffffc0

def z935 : W := mkw 0x201eb11760000000 0x4807ac45d8000000 0x20bff8bff0000000 0x082ffe2ffc000000

def z936 : W := mkw 0x33feb7f760000000 0x4cffadfdd8000000 0xfffffffff0c000e0 0xbffffffffc300038

def z937 : W := mkw 0x114006e8048836c1 0x045001ba01220db0 0xdfe007f80ff83fe3 0xb7f801fe03fe0ff8

def z938 : W := mkw 0x2ffbe8009ff7812c 0x8bfefa0027fde04b 0xebfff8000fffc01c 0x7afffe0003fff007

def z939 : W := mkw 0x014c834444805890 0x005320d111201624 0xff5cc7447cc7f8fe 0xffd731d11f31fe3f

def z940 : W := mkw 0xb3feb7f760014810 0x6cffadfdd8005204 0xf3fffffff001c000 0x3cfffffffc007000

def z941 : W := mkw 0x33feb7f76a002400 0x4cffadfdda800900 0xf3fffffff3000701 0x3cfffffffcc001c0

def z942 : W := mkw 0x33feb7f760004810 0x4cffadfdd8001204 0xf3fffffff007c01c 0x7cfffffffc01f007

def z943 : W := mkw 0x3bfbea600ff79081 0x8efefa9803fde420 0xebfff8000fffc000 0x3afffe0003fff000

def z944 : W := mkw 0x73feb7f764809080 0x5cffadfdd9202420 0xf3fffffff0000000 0x3cfffffffc000000

def z945 : W := mkw 0x100006e8000836c1 0x040001ba00020db0 0x1c0007f803f83fe3 0x870001fe00fe0ff8

def z946 : W := mkw 0xabfbec820ff7a400 0xaafefb2083fde900 0xebfff8000fffc000 0x3afffe0003fff000

def z947 : W := mkw 0x0404111db0084b7c 0x010104476c0212df 0x140007fff0003fff 0xc50001fffc000fff

def z948 : W := mkw 0x829705868b056d18 0x20a5c161a2c15b46 0xffff07ff8f07ff1f 0x7fffc1ffe3c1ffc7

def z949 : W := mkw 0x0fe148089ffe036c 0x03f8520227ff80db 0xcfe000000ffe07fd 0xf3f8000003ff81ff

def z950 : W := mkw 0x500417ff70087ef5 0x540105ffdc021fbd 0x140007fff0003fff 0xc50001fffc000fff

def z951 : W := mkw 0x297ae80004f38000 0x8a5eba00013ce000 0x007cf80000f9c000 0x001f3e00003e7000

def z952 : W := mkw 0x4404135d70085af4 0x110104d75c0216bd 0x1400077c700038fe 0xc50001df1c000e3f

def z953 : W := mkw 0x33feb7f764808000 0x4cffadfdd9202000 0xf3fffffffc01c000 0x3cffffffff007000

def z954 : W := mkw 0xa41ff917f157493c 0x6907fe45fc55d24f 0x201ff807f007c01c 0x4807fe01fc01f007

def z955 : W := mkw 0x33feb7f760000000 0x4cffadfdd8000000 0xfbfffffffc07c000 0x3effffffff01f000

def z956 : W := mkw 0x13ec97f560000000 0x04fb25fd58000000 0xf3fffffff0000000 0x3cfffffffc000000

def z957 : W := mkw 0x2968e80004f28000 0x8a5a3a00013ca000 0x207cf80000ffc000 0x081f3e00003ff000

def z958 : W := mkw 0x2bfbe8000ff78000 0x8afefa0003fde000 0xfffff8800fffc701 0x3ffffe2003fff1c0

def z959 : W := mkw 0x86974d8e9b5f6f7c 0x21a5d363a6d7dbdf 0x4f1c07000fffffff 0xd3c701c003ffffff

def z960 : W := mkw 0xc40148089fdffffc 0x3100520227f7ffff 0x0c0000000fffffff 0xc300000003ffffff

def z961 : W := mkw 0x201eb11760000000 0x4807ac45d8000000 0x207ff87ff0000000 0x081ffe1ffc000000

def z962 : W := mkw 0x0140125124801080 0x0050049449200420 0xffe3fffffcc038e2 0xbff8ffffff300e38

def z963 : W := mkw 0x414c8344500058b4 0x105320d11400162d 0xff5cc7447c07f8fe 0xffd731d11f01fe3f

def z964 : W := mkw 0x7bfeb7f76ea0fc91 0x5effadfddba83f24 0xf3fffffffc01f802 0x3cffffffff007e00

def z965 : W := mkw 0x317eb37760000000 0x4c5facddd8000000 0xf37fff7ff0000000 0x3cdfffdffc000000

def z966 : W := mkw 0x84014808915e6f7c 0x2100520224579bdf 0x0c00000003fe3fff 0xc300000000ff8fff

def z967 : W := mkw 0x33feb7f760001080 0x4cffadfdd8000420 0xf7fffffff00038e2 0xbdfffffffc000e38

def z968 : W := mkw 0xbbfeb7f76ea1ec10 0xeeffadfddba87b04 0xf3fffffffc01f802 0x3cffffffff007e00

def z969 : W := mkw 0x2bfae8000ef38000 0x8afeba0003bce000 0xeb7cf8000cffc000 0x3adf3e00033ff000

def z970 : W := mkw 0x32b234b320000000 0x4cac8d2cc8000000 0x20a3f8bff0000000 0x0828fe2ffc000000

def z971 : W := mkw 0x3168b27160000000 0x4c5a2c9c58000000 0x2063f87ff0000000 0x0818fe1ffc000000

def z972 : W := mkw 0x128006e80a0836c1 0x04a001ba02820db0 0xdfe007f80ff83fe3 0xb7f801fe03fe0ff8

def z973 : W := mkw 0x33feb7f760000000 0x4cffadfdd8000000 0x10e3fffff0000000 0x0438fffffc000000

def z974 : W := mkw 0x196006e804a836c1 0x065801ba012a0db0 0x9ce007f803f83fe3 0xa73801fe00fe0ff8

def z975 : W := mkw 0x33feb7f760018000 0xccffadfdd8006000 0xf3fffffff001c000 0x3cfffffffc007000

def z976 : W := mkw 0x73feb7f76000c810 0x5cffadfdd8003204 0xf3fffffff001c000 0x3cfffffffc007000

def z977 : W := mkw 0x696ce34454e2d8b4 0x9a5b38d11538b62d 0xff5cc7447cc7f8fe 0xffd731d11f31fe3f

def z978 : W := mkw 0x0000101120000000 0x0000040448000000 0x2063f87ff0000000 0x0818fe1ffc000000

def z979 : W := mkw 0x3bfaa6e80ea9b6c1 0x8efea9ba03aa6db0 0xfffffff80ff9ffe3 0xbffffffe03fe7ff8

def z980 : W := mkw 0x3bfeb7f76ea03481 0x4effadfddba80d20 0xfffffffffcc038e2 0xbfffffffff300e38

def z981 : W := mkw 0x100014b320000000 0x4400052cc8000000 0xb0e3f8fff0000000 0x2c38fe3ffc000000

def z982 : W := mkw 0x4401480895de93ec 0x110052022577a4fb 0x0c00000003fe07fd 0xc300000000ff81ff

def z983 : W := mkw 0x1be886e80ea8b6c1 0x06fa21ba03aa2db0 0xdffc07f80ff9ffe3 0xb7ff01fe03fe7ff8

def z984 : W := mkw 0x33feb7f760004810 0x4cffadfdd8001204 0xf3fffffffc01f802 0x3cffffffff007e00

def z985 : W := mkw 0xbbfea7e64ea17c91 0x6effa9f993a85f24 0x431c07000c01f802 0x10c701c003007e00

def z986 : W := mkw 0x2bfbea400ff79080 0x8afefa9003fde420 0xebfff8400fffc0e0 0xbafffe1003fff038

def z987 : W := mkw 0x3be8a6e80ea8b6c1 0x8efa29ba03aa2db0 0xdfe007f80ff83fe3 0xb7f801fe03fe0ff8

def z988 : W := mkw 0x0000101120000000 0x0000040448000000 0x20a3f8bff0000000 0x0828fe2ffc000000

def z989 : W := mkw 0x716ce36454c2d8b4 0x5c5b38d91530b62d 0xff5cc7447cc7f8fe 0xffd731d11f31fe3f

def z990 : W := mkw 0x2bfbe8000ff78000 0x8afefa0003fde000 0x20fff80003ffc000 0x083ffe0000fff000

def z991 : W := mkw 0x2012301320000000 0x48048c04c8000000 0xb0e3f8fff0000000 0x2c38fe3ffc000000

def z992 : W := mkw 0x04015819b15e036c 0x010056066c5780db 0x14e3f8fff3f807fd 0xc538fe3ffcfe01ff

def z993 : W := mkw 0x414ccb4454d2d8b4 0x105332d11534b62d 0xff7cff447cfff8fe 0xffdf3fd11f3ffe3f

def z994 : W := mkw 0x2ab328000b350000 0x8aacca0002cd4000 0x20bf3800033fc000 0x082fce0000cff000

def z995 : W := mkw 0x0004111520000000 0x0001044548000000 0xf3fffffff0000000 0x3cfffffffc000000

def z996 : W := mkw 0x414cc34454c2d8b4 0x105330d11530b62d 0xffdcc7c47fc7ffff 0xfff731f11ff1ffff

def z997 : W := mkw 0x32b637f760000000 0x4cad8dfdd8000000 0xb0e3fffff0000000 0x2c38fffffc000000

def z998 : W := mkw 0x92b705a68b056d18 0x24adc169a2c15b46 0xffbf07bf8f07ff1f 0x7fefc1efe3c1ffc7

def z999 : W := mkw 0x040148089b5f036c 0x0100520226d7c0db 0x0c0000000fffc7fd 0xc300000003fff1ff

def z1000 : W := mkw 0x281be80005f78000 0x8a06fa00017de000 0x201ff80000ffc000 0x0807fe00003ff000

def z1001 : W := mkw 0x0000101120000000 0x0000040448000000 0xbce3f8fff006001c 0x6f38fe3ffc018007

def z1002 : W := mkw 0x829705868b056d18 0x20a5c161a2c15b46 0x5f1c07878f07ff1f 0x57c701e1e3c1ffc7

def z1003 : W := mkw 0x0004111760000000 0x40010445d8000000 0xb0e3f8fff0000000 0x2c38fe3ffc000000

def z1004 : W := mkw 0x4c0148089ffefffd 0x1300520227ffbfff 0x0c0000000fffffff 0xc300000003ffffff

def z1005 : W := mkw 0x6bfbea405ff790a4 0x9afefa9017fde429 0xffffff407ffff8e2 0xbfffffd01ffffe38

def z1006 : W := mkw 0x6bfbe8005ff78024 0x9afefa0017fde009 0xebfff8007fffc000 0x3afffe001ffff000

def z1007 : W := mkw 0x201eb11760000000 0x4807ac45d8000000 0x301ff8fff0000000 0x0c07fe3ffc000000

def z1008 : W := mkw 0x641ff915f157c93c 0x9907fe457c55f24f 0x201ff807f007c01c 0x4807fe01fc01f007

def z1009 : W := mkw 0x3168b27160000000 0x4c5a2c9c58000000 0x00e3f8fbf0000000 0x0038fe3efc000000

def z1010 : W := mkw 0x295be8000ff78000 0x8a56fa0003fde000 0xeb5ff8000fffc000 0x3ad7fe0003fff000

def z1011 : W := mkw 0x2bfba8000fb58000 0x8afeea0003ed6000 0xcbff38000ff9c000 0x32ffce0003fe7000

def z1012 : W := mkw 0x1aa006e80a2836c1 0x06a801ba028a0db0 0x9ce007f803f83fe3 0xa73801fe00fe0ff8

def z1013 : W := mkw 0x829615972a016c10 0x20a58565ca805b04 0xf3fffffffc01f802 0x3cffffffff007e00

def z1014 : W := mkw 0x33fab6f360000000 0x4cfeadbcd8000000 0xd3e3fffbf0000000 0x34f8fffefc000000

def z1015 : W := mkw 0x3bfeb7f76ea03481 0x4effadfddba80d20 0xfbfffffffff83802 0x3efffffffffe0e00

def z1016 : W := mkw 0x3bfbeca00ff78000 0x8efefb2803fde000 0xebfff8b80fffc000 0x3afffe2e03fff000

def z1017 : W := mkw 0x8693149bab0d2748 0x21a4c526eac349d2 0x008300bb83000701 0x0020c02ee0c001c0

def z1018 : W := mkw 0x2bfbe8001ff78024 0x8afefa0007fde009 0xebfff8407fffc0e0 0xbafffe101ffff038

def z1019 : W := mkw 0x100016f120000000 0x040005bc48000000 0xb0e3fffff0000000 0x2c38fffffc000000

def z1020 : W := mkw 0x22b2301120000000 0x08ac8c0448000000 0xb0e3f8fff0000000 0x2c38fe3ffc000000

def z1021 : W := mkw 0x33feb7f760000000 0x4cffadfdd8000000 0x63bfffbff0000000 0x18efffeffc000000

def z1022 : W := mkw 0x3bfeb7f76ea1b481 0xceffadfddba86d20 0xf3fffffffc01f802 0x3cffffffff007e00

def z1023 : W := mkw 0x6bfbe8001ff790a4 0x9afefa0007fde429 0xebfff8000fffc0e0 0xbafffe0003fff038

def z1024 : W := mkw 0x41440344548058b4 0x105100d11520162d 0xff5c07447cc7f8fe 0xffd701d11f31fe3f

def z1025 : W := mkw 0x44055915f156493c 0x110156457c55924f 0x2003f807f006001c 0x4800fe01fc018007

def z1026 : W := mkw 0x0292101120000000 0x00a4840448000000 0xf3fff8fff0000000 0x3cfffe3ffc000000

def z1027 : W := mkw 0x7968f27974ea92e5 0x5e5a3c9e5d3aa4b9 0x0060f87870f800e0 0x80183e1e1c3e0038

def z1028 : W := mkw 0x13e006e8048812c0 0x04f801ba012204b0 0xdfe007f80ff83fe3 0xb7f801fe03fe0ff8

def z1029 : W := mkw 0x0be004880ea82640 0x02f8012203aa0990 0xdfe007f80ff83fe3 0xb7f801fe03fe0ff8

def z1030 : W := mkw 0x8404111fb0084b7c 0x21010447ec0212df 0x140000fff00007fd 0xc500003ffc0001ff

def z1031 : W := mkw 0x801701068b056d18 0x2005c041a2c15b46 0xff1f07078f07ff1f 0x7fc7c1c1e3c1ffc7

def z1032 : W := mkw 0x04014808915e036c 0x01005202245780db 0xbc00000403fe07fd 0xef00000100ff81ff

def z1033 : W := mkw 0xb3feb7f76a012400 0x6cffadfdda804900 0xf3fffffff0000000 0x3cfffffffc000000

def z1034 : W := mkw 0x800505868b056d18 0x20014161a2c15b46 0xff1c07878f07ff1f 0x7fc701e1e3c1ffc7

def z1035 : W := mkw 0x3d68fa7934fa92e5 0x8f5a3e9e4d3ea4b9 0x0060f87870f800e0 0x80183e1e1c3e0038

def z1036 : W := mkw 0x9eb31cbbab3d2749 0x27acc72eeacf49d2 0x00a338bb83380701 0x0028ce2ee0ce01c0

def z1037 : W := mkw 0x3bfbeee00ff78000 0x8efefbb803fde000 0xebffff000fffc000 0x3affffc003fff000

def z1038 : W := mkw 0xabfbec828ff7a508 0xaafefb20a3fde942 0xffffff838fffff03 0x3fffffe0e3ffffc0

def z1039 : W := mkw 0x2bfbe8000ff7b481 0x8afefa0003fded20 0xebfff8000ffff802 0x3afffe0003fffe00

def z1040 : W := mkw 0x094002480ea836c1 0x0250009203aa0db0 0xdfe007f80ff83fe3 0xb7f801fe03fe0ff8

def z1041 : W := mkw 0x2bfbec808ff7a508 0x8afefb2023fde942 0xffffff878fffff1f 0x7fffffe1e3ffffc7

def z1042 : W := mkw 0x0016111720000000 0x00058445c8000000 0xb0fff8fff0000000 0x2c3ffe3ffc000000

def z1043 : W := mkw 0x04055915b156493c 0x010156456c55924f 0x201ff807f007c01c 0x4807fe01fc01f007

def z1044 : W := mkw 0x215eb35760000000 0x4857acd5d8000000 0xf3fffffff0000000 0x3cfffffffc000000

def z1045 : W := mkw 0x33feb7f760002400 0x4cffadfdd8000900 0xf7fffffff0003f03 0x3dfffffffc000fc0

def z1046 : W := mkw 0x301eb5b760000000 0x4c07ad6dd8000000 0x201ff8bff0000000 0x0807fe2ffc000000

def z1047 : W := mkw 0x9bf206ea0ea936c1 0x26fc81ba83aa4db0 0xdfe007f80ff83fe3 0xb7f801fe03fe0ff8

def z1048 : W := mkw 0x2abbe8000b778000 0x8aaefa0002dde000 0xebbff8000f3fc000 0x3aeffe0003cff000

def z1049 : W := mkw 0x0c0148089ffe036c 0x0300520227ff80db 0x0c0000000ffe07fd 0xc300000003ff81ff

def z1050 : W := mkw 0x33fab4b320000000 0x4cfead2cc8000000 0xf3fff8fff0000000 0x3cfffe3ffc000000

def z1051 : W := mkw 0x596cc36454e2d8b5 0x165b30d91538b62d 0xff5cc7447cc7f8fe 0xffd731d11f31fe3f

def z1052 : W := mkw 0x2bfbe8000ff78000 0x8afefa0003fde000 0x637ff8000cffc000 0x18dffe00033ff000

def z1053 : W := mkw 0x8c0148089fffef7c 0xa300520227fffbdf 0x0c0000000fffffff 0xc300000003ffffff

def z1054 : W := mkw 0x0004135560000000 0x000104d558000000 0xb0e3fffff0000000 0x2c38fffffc000000

def z1055 : W := mkw 0x1aa004a80ea836c1 0x06a8012a03aa0db0 0xdfa007b80ff83fe3 0xb7e801ee03fe0ff8

def z1056 : W := mkw 0x2bfbea401ff790a4 0x8afefa9007fde429 0xffffff447ffff8fe 0xffffffd11ffffe3f

def z1057 : W := mkw 0x1be006e80ea836c1 0x06f801ba03aa0db0 0xffe307ff8ff83fe3 0xbff8c1ffe3fe0ff8

def z1058 : W := mkw 0x2ab368000b770000 0x8aacda0002ddc000 0xebfff8000fffc000 0x3afffe0003fff000

def z1059 : W := mkw 0x2008b01160000000 0x48022c0458000000 0xb0e3f8fff0000000 0x2c38fe3ffc000000

def z1060 : W := mkw 0x1bf206ea0ea836c1 0x06fc81ba83aa0db0 0xdfe307fb8ff83fe3 0xb7f8c1fee3fe0ff8

def z1061 : W := mkw 0x414cc34454c2d8b4 0x105330d11530b62d 0x6f1cc7047cc7f8fe 0xdbc731c11f31fe3f

def z1062 : W := mkw 0x8c0148089fff7ffd 0x2300520227ffdfff 0x0c0000000fffffff 0xc300000003ffffff

def z1063 : W := mkw 0xb6b33cbbab1d2748 0x6daccf2eeac749d2 0x00a338bb83380701 0x0028ce2ee0ce01c0

def z1064 : W := mkw 0x0000101120000000 0x0000040448000000 0xb8e3f8fff3f80000 0x2e38fe3ffcfe0000

def z1065 : W := mkw 0x000c911560000000 0x0003244558000000 0xb0fff8fff0000000 0x2c3ffe3ffc000000

def z1066 : W := mkw 0x540417fdf0087ffd 0x150105ff7c021fff 0x140007fff0003fff 0xc50001fffc000fff

def z1067 : W := mkw 0x23feb35560000000 0x08ffacd558000000 0xf3fffffff0000000 0x3cfffffffc000000

def z1068 : W := mkw 0x2bfbe8008ff78108 0x8afefa0023fde042 0xeffff8000fffc71d 0x7bfffe0003fff1c7

def z1069 : W := mkw 0x3bfbea600ff78000 0x8efefa9803fde000 0xebfff8780fffc000 0x3afffe1e03fff000

def z1070 : W := mkw 0x414c93556480d890 0x105324d559203624 0xf3fffffffc01f802 0x3cffffffff007e00

def z1071 : W := mkw 0x05414a4895de13ec 0x01505292257784fb 0xdf4007400ffe3fff 0xf7d001d003ff8fff

def z1072 : W := mkw 0x281be8000b778000 0x8a06fa0002dde000 0x201ff800033fc000 0x0807fe0000cff000

def z1073 : W := mkw 0x2abba8000b358000 0x8aaeea0002cd6000 0x00bf38000339c000 0x002fce0000ce7000

def z1074 : W := mkw 0xb3feb7f76a016c10 0x6cffadfdda805b04 0xfffffffffc07f81e 0x7fffffffff01fe07

def z1075 : W := mkw 0x1bf206e80ea836c1 0x06fc81ba03aa0db0 0xffff07f80ff83fe3 0xbfffc1fe03fe0ff8

def z1076 : W := mkw 0x03de97d760000000 0x00f7a5f5d8000000 0xf3fffffff0000000 0x3cfffffffc000000

def z1077 : W := mkw 0x0405490c915e4b7c 0x01015243245792df 0xff1c07040fffffff 0xffc701c103ffffff

def z1078 : W := mkw 0x8a970d868b356d18 0xa2a5c361a2cd5b46 0xff9f07878f3fff1f 0x7fe7c1e1e3cfffc7

def z1079 : W := mkw 0x2bfbe8000ff79080 0x8afefa0003fde420 0xeffff8000ffff8e2 0xbbfffe0003fffe38

def z1080 : W := mkw 0x014cc34450424834 0x005330d11410920d 0xff5cc7447cc7f8fe 0xffd731d11f31fe3f

def z1081 : W := mkw 0x1be886e84ea836c1 0x06fa21ba13aa0db0 0xdfe0c7f87ff83fe3 0xb7f831fe1ffe0ff8

def z1082 : W := mkw 0x0401480895de13ec 0x01005202257784fb 0x0c0000000ffe3fff 0xc300000003ff8fff

def z1083 : W := mkw 0x2969e80005f68000 0x8a5a7a00017da000 0xebfff8000fffc000 0x3afffe0003fff000

def z1084 : W := mkw 0x201be80001578000 0x8806fa000055e000 0x207ff80000ffc000 0x081ffe00003ff000

def z1085 : W := mkw 0x33feb7f760000000 0x4cffadfdd8000000 0xfbfffffff3f80000 0x3efffffffcfe0000

def z1086 : W := mkw 0x2bfbeec00ff7b480 0x8afefbb003fded20 0xffffffc00fffffe3 0xbffffff003fffff8

def z1087 : W := mkw 0x029605860a006c10 0x00a5816182801b04 0xff9f07878f07ff1f 0x7fe7c1e1e3c1ffc7

def z1088 : W := mkw 0x12a014b120000000 0x04a8052c48000000 0xb0e3f8fff0000000 0x2c38fe3ffc000000

def z1089 : W := mkw 0x616ce34454c2d8b4 0x185b38d11530b62d 0xff7cff447cc7f8fe 0xffdf3fd11f31fe3f

def z1090 : W := mkw 0x3bfbeee00ff79080 0x8efefbb803fde420 0xfffffff80ffff8e2 0xbffffffe03fffe38

def z1091 : W := mkw 0x1bf206e80ea936c1 0x06fc81ba03aa4db0 0xdffc07f80ff9ffe3 0xb7ff01fe03fe7ff8

def z1092 : W := mkw 0x2bfbe8000ff78000 0x8afefa0003fde000 0xfffff8040fffc01c 0x7ffffe0103fff007

def z1093 : W := mkw 0x1aa004a80a282641 0x06a8012a028a0990 0xdfe007f80ff83fe3 0xb7f801fe03fe0ff8

def z1094 : W := mkw 0x301eb37760000000 0x4c07acddd8000000 0x201ff87ff0000000 0x0807fe1ffc000000

def z1095 : W := mkw 0x3bfeb7f76ea03481 0x4effadfddba80d20 0xffffffffff003f03 0x3fffffffffc00fc0

def z1096 : W := mkw 0x0148c80004d28000 0x005232000134a000 0xeb7cf8000cffc000 0x3adf3e00033ff000

def z1097 : W := mkw 0x33feb7f764805890 0x4cffadfdd9201624 0xfffffffffcc7f8fe 0xffffffffff31fe3f

def z1098 : W := mkw 0x0000000800080240 0x0000000200020090 0xdfe007f80ff83fe3 0xb7f801fe03fe0ff8

def z1099 : W := mkw 0x33feb7f76e803480 0x4cffadfddba00d20 0xffffffffffc03fe3 0xbffffffffff00ff8

def z1100 : W := mkw 0x3bfeb7f76ea18000 0xceffadfddba86000 0xfbfffffffff9c000 0x3efffffffffe7000

def z1101 : W := mkw 0x400cc3445042d8b4 0x100330d11410b62d 0xff1cc7447c07f8fe 0xffc731d11f01fe3f

def z1102 : W := mkw 0x23fbe80001578000 0x88fefa000055e000 0xebfff80003ffc000 0x3afffe0000fff000

def z1103 : W := mkw 0x13e006e80a082640 0x04f801ba02820990 0xdfe007f80ff83fe3 0xb7f801fe03fe0ff8

def z1104 : W := mkw 0x00011019a10c0348 0x00004406684300d2 0xbce3f8fff3fe07fd 0xef38fe3ffcff81ff

def z1105 : W := mkw 0x414cc34454c2d8b4 0x105330d11530b62d 0xfffcc7447ffff8fe 0xffff31d11ffffe3f

def z1106 : W := mkw 0x0be002480ea812c0 0x02f8009203aa04b0 0xdfe007f80ff83fe3 0xb7f801fe03fe0ff8

def z1107 : W := mkw 0x828405868a006d18 0x20a10161a2801b46 0xff9c07878f07ff1f 0x7fe701e1e3c1ffc7

def z1108 : W := mkw 0x1000127160000000 0x4400049c58000000 0xb0e3f8fff0000000 0x2c38fe3ffc000000

def z1109 : W := mkw 0x316cb7f760000000 0x4c5b2dfdd8000000 0xb0e3fffff0000000 0x2c38fffffc000000

def z1110 : W := mkw 0x2abbe8000ff78000 0x8aaefa0003fde000 0x28bff8000fffc000 0x0a2ffe0003fff000

def z1111 : W := mkw 0xbab334bbab2d2749 0x6eaccd2eeacb49d2 0x00a338bb83380701 0x0028ce2ee0ce01c0

def z1112 : W := mkw 0x840148089b5f276c 0x2100520226d7c9db 0x0c00000003fe07fd 0xc300000000ff81ff

def z1113 : W := mkw 0x940417fff0086f7c 0x650105fffc021bdf 0x140007fff0003fff 0xc50001fffc000fff

def z1114 : W := mkw 0x8ab705868b256d18 0x22adc161a2c95b46 0xffbf07878f3fff1f 0x7fefc1e1e3cfffc7

def z1115 : W := mkw 0x3bfbeca00ff7a401 0x8efefb2803fde900 0xebfff8000fffc000 0x3afffe0003fff000

def z1116 : W := mkw 0x400cc1045042c834 0x100330411410b20d 0xff5cc7447cc7f8fe 0xffd731d11f31fe3f

def z1117 : W := mkw 0x3bfeb7f764a08000 0xceffadfdd9282000 0xf3fffffff0000000 0x3cfffffffc000000

def z1118 : W := mkw 0xabfbec828ff7a508 0xaafefb20a3fde942 0xfffff8878fffc71d 0x7ffffe21e3fff1c7

def z1119 : W := mkw 0x900417ffe0087fd9 0x640105fff8021ff6 0x140007fff0003fff 0xc50001fffc000fff

def z1120 : W := mkw 0x04015819b15e036c 0x010056066c5780db 0xffe3fffffffe3fff 0xfff8ffffffff8fff

def z1121 : W := mkw 0x0009c80001568000 0x000272000055a000 0xa8fff80003ffc000 0x2a3ffe0000fff000

def z1122 : W := mkw 0xaab72d868b356d18 0xaaadcb61a2cd5b46 0x14a33f8783383f1f 0x4528cfe1e0ce0fc7

def z1123 : W := mkw 0x3bfeb7f76ea00000 0x4effadfddba80000 0xf3fffffffc000000 0x3cffffffff000000

def z1124 : W := mkw 0x32bab4b360000000 0x4caead2cd8000000 0x00a3f8bbf0000000 0x0028fe2efc000000

def z1125 : W := mkw 0x2ab368000ff78000 0x8aacda0003fde000 0xebbf38000fffc000 0x3aefce0003fff000

def z1126 : W := mkw 0x03dbc8000fd78000 0x00f6f20003f5e000 0xebfff8000fffc000 0x3afffe0003fff000

def z1127 : W := mkw 0x2bfbe8008ff78108 0x8afefa0023fde042 0xebfff8838fffc701 0x3afffe20e3fff1c0

def z1128 : W := mkw 0x44014808915ecb7c 0x110052022457b2df 0x0c00000003ffc7fd 0xc300000000fff1ff

def z1129 : W := mkw 0x04014808915e036c 0x01005202245780db 0x8ce0000003fe07fd 0xe338000000ff81ff

def z1130 : W := mkw 0x7bfea7e64ea0fc91 0x5effa9f993a83f24 0x431c07000c01f802 0x10c701c003007e00

def z1131 : W := mkw 0x029701048b054918 0x00a5c04122c15246 0xff9f07878f07ff1f 0x7fe7c1e1e3c1ffc7

def z1132 : W := mkw 0x641ff917f156c93c 0x5907fe45fc55b24f 0x201ff807f007c01c 0x4807fe01fc01f007

def z1133 : W := mkw 0xabfbe8008ff7a508 0xaafefa0023fde942 0xebfff8000fffc701 0x3afffe0003fff1c0

def z1134 : W := mkw 0x13e417f760000000 0x44f905fdd8000000 0xf3e3fffff0000000 0x3cf8fffffc000000

def z1135 : W := mkw 0x82970d868b156d18 0x20a5c361a2c55b46 0xffbf3f878f3fff1f 0x7fefcfe1e3cfffc7

def z1136 : W := mkw 0x0000101120000000 0x0000040448000000 0x3003f8fff0000000 0x0c00fe3ffc000000

def z1137 : W := mkw 0x33fab6f360000000 0x4cfeadbcd8000000 0xe3fff8fbf0000000 0x38fffe3efc000000

def z1138 : W := mkw 0x696ceb4454f2d8b4 0x9a5b3ad1153cb62d 0x1460ff4470f838fe 0xc5183fd11c3e0e3f

def z1139 : W := mkw 0x0144434414c258b4 0x005110d10530962d 0xff5cc7447cc7f8fe 0xffd731d11f31fe3f

def z1140 : W := mkw 0x3bfbea604ff78000 0xcefefa9813fde000 0xebfff8000fffc000 0x3afffe0003fff000

def z1141 : W := mkw 0x03e0101120000000 0x00f8040448000000 0xf3e3f8fff0000000 0x3cf8fe3ffc000000

def z1142 : W := mkw 0x2bfbea404ff78000 0x8afefa9013fde000 0xebfff8407fffc000 0x3afffe101ffff000

def z1143 : W := mkw 0x3bfeb7f76a210000 0xceffadfdda884000 0xf3fffffff0000000 0x3cfffffffc000000

def z1144 : W := mkw 0x00000248000812c0 0x00000092000204b0 0x9ce007f803f83fe3 0xa73801fe00fe0ff8

def z1145 : W := mkw 0x829705868b056d18 0x20a5c161a2c15b46 0xffdf07c78fc7ffff 0xfff7c1f1e3f1ffff

def z1146 : W := mkw 0x1a8006e80ea836c1 0x06a001ba03aa0db0 0xdf8007f80ff83fe3 0xb7e001fe03fe0ff8

def z1147 : W := mkw 0x3eb33cb9ab3d2749 0x8faccf2e6acf49d2 0x00a338bb83380701 0x0028ce2ee0ce01c0

def z1148 : W := mkw 0x04015819b15e036c 0x010056066c5780db 0xfffff8ffffffc7fd 0xfffffe3ffffff1ff

def z1149 : W := mkw 0x0004010410004834 0x000100410400120d 0xff1c07447c07f8fe 0xffc701d11f01fe3f

def z1150 : W := mkw 0x84014808915f4b7c 0x210052022457d2df 0x0c00000003ffc7fd 0xc300000000fff1ff

def z1151 : W := mkw 0x1fe14ee89ffe37ed 0x07f853ba27ff8dfb 0x4f0007000ffe3fff 0xd3c001c003ff8fff

def z1152 : W := mkw 0x029304808b052508 0x00a4c12022c14942 0xff9f07878f07ff1f 0x7fe7c1e1e3c1ffc7

def z1153 : W := mkw 0x3bfeb7f76a202401 0x4effadfdda880900 0xf3fffffff0000000 0x3cfffffffc000000

def z1154 : W := mkw 0x2969e8000ff78000 0x8a5a7a0003fde000 0xeb7cf8000fffc000 0x3adf3e0003fff000

def z1155 : W := mkw 0x829705868b056d18 0x20a5c161a2c15b46 0x771f07878c07ff1f 0x5dc7c1e1e301ffc7

def z1156 : W := mkw 0x2bfbe8000ff78000 0x8afefa0003fde000 0xfbfff8878fffc000 0x3efffe21e3fff000

def z1157 : W := mkw 0x194006e80ea836c1 0x065001ba03aa0db0 0xdf4007f80ff83fe3 0xb7d001fe03fe0ff8

def z1158 : W := mkw 0x33feb7f764800000 0x4cffadfdd9200000 0xfbfffffffcc00000 0x3effffffff300000

def z1159 : W := mkw 0x80054d8681566d18 0x20015361a0559b46 0xbce3ff8783fe3f1f 0x6f38ffe1e0ff8fc7

def z1160 : W := mkw 0x03c006c80e8836c0 0x00f001b203a20db0 0xdfe007f80ff83fe3 0xb7f801fe03fe0ff8

def z1161 : W := mkw 0x496cc34454e2d8b4 0x125b30d11538b62d 0xff7cc7447cfff8fe 0xffdf31d11f3ffe3f

def z1162 : W := mkw 0x40054b44515658b4 0x100152d11455962d 0xbce3ff4473fe38fe 0xef38ffd11cff8e3f

def z1163 : W := mkw 0xa41ff917b157c93c 0xa907fe45ec55f24f 0x201ff807f007c01c 0x4807fe01fc01f007

def z1164 : W := mkw 0x1be006e80ea836c1 0x06f801ba03aa0db0 0x43e007f80ff83fe3 0x90f801fe03fe0ff8

def z1165 : W := mkw 0x6bfbea404ff79080 0x9afefa9013fde420 0xebfff8000fffc000 0x3afffe0003fff000

def z1166 : W := mkw 0x4004434454c2d8b4 0x100110d11530b62d 0xff1c07447cc7f8fe 0xffc701d11f31fe3f

def z1167 : W := mkw 0x2bfab0112ea18000 0x8afeac044ba86000 0xf3fff8fffc01c000 0x3cfffe3fff007000

def z1168 : W := mkw 0x5be886e84ea8b6c1 0x16fa21ba13aa2db0 0xdfe007f80ff83fe3 0xb7f801fe03fe0ff8

def z1169 : W := mkw 0x1be006e80ea836c1 0x06f801ba03aa0db0 0x4fa007b80ff83fe3 0x93e801ee03fe0ff8

def z1170 : W := mkw 0x3bfbeee00ff7a400 0x8efefbb803fde900 0xfffffff80fffff03 0x3ffffffe03ffffc0

def z1171 : W := mkw 0x3be8a6e80ea836c1 0x0efa29ba03aa0db0 0xdfe0fff80ff83fe3 0xb7f83ffe03fe0ff8

def z1172 : W := mkw 0x3bfeb7f76ea02400 0x4effadfddba80900 0xfffffffffff83f03 0x3ffffffffffe0fc0

def z1173 : W := mkw 0xa2b725868b056d18 0x28adc961a2c15b46 0xffbf3f878f07ff1f 0x7fefcfe1e3c1ffc7

def z1174 : W := mkw 0x2bfbe8001ff78024 0x8afefa0007fde009 0xebfff8047fffc01c 0x7afffe011ffff007

def z1175 : W := mkw 0x1be006e80ea836c1 0x06f801ba03aa0db0 0x14e007f803f83fe3 0x853801fe00fe0ff8

def z1176 : W := mkw 0x7bfeb7f76ea1d890 0xdeffadfddba87624 0xf3fffffffc01f802 0x3cffffffff007e00

def z1177 : W := mkw 0x2bfaa8000eb18000 0x8afeaa0003ac6000 0x433c38000c39c000 0x10cf0e00030e7000

def z1178 : W := mkw 0x2bfae8000ef38000 0x8afeba0003bce000 0xcbfcf8000ff9c000 0x32ff3e0003fe7000

def z1179 : W := mkw 0x201ab01120000000 0x0806ac0448000000 0xb0fff8fff0000000 0x2c3ffe3ffc000000

def z1180 : W := mkw 0x516cc36454c2d8b4 0x145b30d91530b62d 0xff7cc77c7cc7f8fe 0xffdf31df1f31fe3f

def z1181 : W := mkw 0x32beb5b760000000 0x4cafad6dd8000000 0xb0fff8fff0000000 0x2c3ffe3ffc000000

def z1182 : W := mkw 0x33feb7f760000000 0x4cffadfdd8000000 0xfffffffff3000701 0x3ffffffffcc001c0

def z1183 : W := mkw 0x2be8e8000ef28000 0x8afa3a0003bca000 0xebfcf8000fffc000 0x3aff3e0003fff000

def z1184 : W := mkw 0x32b635b720000000 0x4cad8d6dc8000000 0xf3fffffff0000000 0x3cfffffffc000000

def z1185 : W := mkw 0x129617f760000000 0x44a585fdd8000000 0xf3fffffff0000000 0x3cfffffffc000000

def z1186 : W := mkw 0x800501048b056d18 0x2001404122c15b46 0xff9f07878f07ff1f 0x7fe7c1e1e3c1ffc7

def z1187 : W := mkw 0x540417fff0085bfc 0x550105fffc0216ff 0x140007fff0003fff 0xc50001fffc000fff

def z1188 : W := mkw 0x8005058681046d18 0x20014161a0411b46 0xff9f07878f07ff1f 0x7fe7c1e1e3c1ffc7

def z1189 : W := mkw 0x0a9348000ff78000 0x82a4d20003fde000 0xebfff8000fffc000 0x3afffe0003fff000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z7,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z8,z3,z5,z6]),(0,[z0,z9,z10,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z11])],[(0,[z0,z12,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z13,z14,z5,z6]),(0,[z0,z15,z1,z2,z3,z5,z6]),(1,[z0,z16,z2,z3,z17,z6])],[(1,[z0,z1,z3,z5,z6,z18]),(0,[z0,z1,z2,z3,z5,z19,z6]),(0,[z20,z0,z1,z2,z3,z5,z6]),(0,[z21,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z22,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z23,z6]),(0,[z0,z1,z2,z3,z24,z5,z6]),(0,[z0,z25,z1,z2,z3,z5,z6]),(0,[z26,z0,z1,z3,z5,z6,z27])],[(0,[z26,z28,z0,z1,z2,z5,z6]),(0,[z29,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z30,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z31]),(0,[z0,z1,z2,z3,z5,z6,z32])],[(0,[z28,z0,z1,z2,z5,z6,z27]),(0,[z29,z0,z1,z2,z3,z33,z6]),(0,[z0,z1,z2,z3,z5,z6,z34]),(0,[z0,z1,z35,z2,z36,z5,z6])],[(0,[z0,z1,z2,z3,z5,z37,z6]),(0,[z28,z0,z1,z2,z5,z6,z38]),(0,[z39,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z40])],[(0,[z41,z0,z1,z2,z3,z5,z6]),(0,[z42,z0,z1,z2,z14,z5,z6]),(0,[z42,z0,z1,z2,z5,z43,z6]),(0,[z0,z1,z2,z3,z5,z6,z44]),(0,[z0,z45,z2,z3,z46,z5,z6]),(0,[z0,z10,z1,z47,z3,z5,z6])]],
   [[(0,[z42,z0,z1,z2,z17,z5,z6]),(0,[z0,z1,z2,z3,z48,z5,z6]),(0,[z28,z0,z49,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z50,z33,z6]),(1,[z0,z1,z3,z5,z6,z32])],[(0,[z0,z51,z1,z52,z3,z5,z6]),(0,[z0,z1,z2,z53,z3,z5,z6]),(0,[z0,z1,z54,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z55,z6]),(0,[z0,z1,z2,z56,z3,z5,z6])],[(0,[z0,z1,z2,z3,z57,z5,z6]),(0,[z58,z0,z1,z2,z3,z5,z6]),(0,[z59,z0,z1,z2,z3,z5,z6])],[(0,[z0,z60,z1,z2,z3,z5,z6]),(1,[z0,z1,z2,z13,z5,z6]),(0,[z61,z0,z1,z2,z3,z5,z62]),(0,[z0,z63,z1,z2,z3,z5,z6]),(0,[z64,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z65,z6]),(0,[z0,z1,z2,z3,z5,z6,z66]),(0,[z0,z1,z2,z3,z5,z67,z6]),(0,[z68,z0,z1,z2,z3,z5,z6])],[(0,[z0,z51,z1,z2,z69,z5,z6]),(0,[z29,z1,z2,z3,z14,z5,z6]),(1,[z70,z0,z1,z3,z5,z6])],[(0,[z71,z0,z1,z2,z3,z5,z6]),(0,[z72,z0,z1,z3,z5,z73,z6]),(0,[z0,z1,z2,z3,z74,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z75]),(0,[z76,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z77,z5,z6])],[(0,[z0,z1,z2,z3,z69,z5,z6]),(0,[z0,z1,z78,z2,z3,z5,z6]),(0,[z28,z0,z45,z1,z2,z5,z6]),(0,[z79,z0,z1,z2,z3,z5,z6]),(0,[z0,z80,z1,z2,z3,z5,z6])],[(0,[z72,z0,z1,z81,z3,z5,z6]),(0,[z82,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z83,z5,z6]),(0,[z0,z1,z2,z3,z84,z5,z6]),(0,[z85,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z86,z3,z5,z33,z6])]],
   [[(0,[z0,z1,z87,z2,z3,z5,z6]),(0,[z28,z0,z1,z2,z81,z5,z6]),(0,[z88,z0,z1,z89,z3,z5,z6]),(0,[z42,z0,z1,z2,z5,z50,z6]),(0,[z28,z0,z1,z2,z90,z5,z6]),(0,[z0,z1,z91,z92,z3,z5,z6])],[(1,[z0,z1,z2,z3,z5,z93]),(0,[z0,z1,z35,z2,z94,z5,z6])],[(0,[z0,z1,z2,z3,z5,z95,z6]),(0,[z96,z0,z1,z2,z3,z5,z6]),(0,[z0,z97,z1,z2,z3,z5,z6])],[(0,[z98,z99,z0,z2,z3,z5,z6]),(0,[z28,z0,z1,z92,z2,z5,z6]),(0,[z0,z1,z2,z3,z46,z5,z6]),(0,[z0,z1,z91,z3,z94,z5,z6]),(0,[z0,z1,z100,z2,z3,z5,z6]),(0,[z0,z101,z1,z2,z3,z5,z6]),(0,[z0,z1,z3,z77,z5,z102,z6])],[(1,[z0,z103,z1,z2,z5,z6]),(0,[z0,z1,z89,z3,z5,z6,z27]),(0,[z42,z76,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z104,z6]),(0,[z105,z0,z1,z2,z3,z5,z6]),(0,[z106,z0,z1,z2,z3,z5,z6]),(0,[z107,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z108,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z109])],[(0,[z88,z28,z0,z1,z2,z5,z6]),(0,[z0,z1,z110,z2,z3,z5,z6]),(1,[z0,z1,z86,z3,z5,z6])],[(0,[z0,z1,z52,z2,z3,z5,z6]),(0,[z28,z0,z1,z2,z5,z6,z111]),(0,[z0,z112,z1,z2,z3,z5,z6]),(0,[z0,z113,z1,z2,z3,z5,z6])],[]],
   [[(0,[z42,z0,z113,z1,z2,z5,z6]),(0,[z42,z0,z1,z2,z114,z5,z6]),(0,[z0,z115,z1,z2,z3,z5,z6]),(0,[z0,z45,z1,z2,z116,z5,z6]),(0,[z117,z0,z1,z2,z3,z5,z6]),(0,[z118,z0,z1,z2,z3,z119,z6])],[(0,[z0,z1,z120,z2,z3,z5,z6])],[(1,[z0,z121,z2,z3,z5,z6]),(0,[z122,z0,z1,z2,z3,z5,z6]),(0,[z123,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z124,z3,z5,z6])],[(0,[z0,z1,z2,z3,z125,z5,z6]),(0,[z126,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z127,z2,z3,z5,z6]),(0,[z0,z1,z2,z128,z3,z119,z6])],[(0,[z0,z1,z129,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z130,z6]),(0,[z126,z0,z1,z2,z3,z33,z6]),(0,[z0,z1,z2,z3,z5,z131,z6]),(0,[z0,z1,z2,z3,z5,z6,z132])],[(0,[z0,z1,z2,z3,z5,z133,z6]),(0,[z134,z0,z1,z2,z3,z5,z6])],[(0,[z135,z0,z136,z2,z3,z5,z6]),(0,[z0,z137,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z138,z6]),(0,[z0,z1,z2,z3,z5,z139,z6]),(0,[z0,z1,z2,z3,z5,z140,z6]),(0,[z0,z141,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z2,z3,z5,z6]),(0,[z88,z0,z1,z81,z3,z5,z6]),(0,[z42,z0,z80,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z142])]],
   [[(0,[z42,z0,z51,z1,z2,z5,z6]),(0,[z0,z1,z143,z2,z3,z5,z6]),(0,[z1,z2,z144,z3,z74,z5,z6]),(0,[z0,z1,z2,z3,z14,z5,z6]),(0,[z0,z1,z91,z145,z3,z5,z6]),(0,[z146,z0,z1,z2,z3,z5,z6])],[(0,[z147,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z35,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z17,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z148]),(0,[z0,z1,z2,z3,z5,z149,z6]),(0,[z76,z0,z1,z2,z3,z6,z150])],[(0,[z28,z135,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z151,z3,z5,z6]),(0,[z0,z152,z1,z2,z3,z5,z6])],[(1,[z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z153,z5,z6]),(0,[z0,z154,z1,z2,z3,z5,z6]),(0,[z28,z0,z9,z1,z2,z5,z6]),(0,[z0,z9,z1,z2,z114,z5,z6])],[(0,[z42,z72,z0,z1,z2,z5,z6]),(0,[z28,z0,z1,z2,z36,z5,z6]),(0,[z0,z1,z2,z3,z5,z155,z6])],[(1,[z0,z1,z156,z3,z5,z6])],[(0,[z135,z0,z1,z2,z3,z5,z6]),(0,[z0,z157,z1,z2,z3,z5,z6]),(1,[z158,z0,z1,z2,z3,z5]),(0,[z159,z0,z1,z2,z3,z160,z6]),(0,[z0,z161,z1,z2,z3,z5,z6])],[(0,[z42,z0,z1,z2,z5,z73,z6]),(0,[z0,z45,z1,z2,z162,z5,z6]),(0,[z0,z163,z1,z2,z3,z5,z6]),(1,[z0,z1,z164,z94,z5,z6]),(0,[z0,z1,z165,z2,z3,z5,z6]),(0,[z166,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z92,z2,z3,z5,z73])]],
   [[(0,[z0,z167,z1,z2,z3,z5,z6]),(0,[z42,z168,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z169,z6]),(0,[z0,z164,z2,z3,z170,z5,z6]),(0,[z0,z1,z171,z2,z3,z5,z6])],[(0,[z28,z0,z1,z172,z2,z5,z6]),(0,[z173,z28,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z50,z6]),(0,[z0,z1,z2,z36,z3,z5,z67])],[(0,[z174,z0,z1,z2,z3,z5,z6]),(0,[z42,z0,z1,z2,z128,z5,z6]),(0,[z0,z175,z1,z2,z3,z5,z6]),(0,[z176,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z177,z5,z6]),(0,[z0,z1,z2,z3,z5,z178,z6]),(0,[z0,z1,z2,z3,z5,z179,z6])],[(0,[z0,z2,z3,z5,z6,z180,z40]),(0,[z181,z0,z1,z2,z3,z5,z6])],[(0,[z182,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z92,z89,z3,z5,z6]),(0,[z0,z1,z183,z2,z3,z5,z6]),(0,[z168,z0,z1,z2,z3,z5,z40]),(0,[z0,z1,z2,z3,z5,z6,z180]),(0,[z0,z9,z1,z2,z3,z5,z6]),(0,[z0,z184,z1,z2,z3,z5,z6]),(0,[z0,z185,z1,z2,z3,z5,z6]),(0,[z0,z16,z2,z3,z17,z5,z6])],[(0,[z0,z1,z2,z186,z3,z5,z6]),(0,[z72,z26,z0,z1,z3,z5,z6]),(0,[z159,z88,z0,z1,z3,z5,z6]),(1,[z0,z1,z2,z187,z5,z6]),(0,[z42,z42,z0,z1,z2,z5,z6]),(0,[z42,z0,z1,z2,z5,z62,z6]),(0,[z42,z26,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z188,z3,z5,z6]),(0,[z29,z0,z1,z2,z3,z189,z6]),(0,[z29,z0,z1,z2,z3,z14,z6])],[(1,[z42,z0,z1,z2,z5,z6]),(1,[z0,z10,z2,z114,z5,z6]),(0,[z0,z1,z2,z3,z5,z190,z6]),(0,[z0,z1,z2,z3,z5,z6,z191]),(0,[z0,z1,z2,z3,z5,z192,z6])]],
   [[(0,[z0,z1,z193,z2,z3,z5,z6]),(0,[z0,z194,z1,z89,z2,z5,z6]),(0,[z42,z0,z195,z1,z2,z5,z6]),(0,[z28,z0,z1,z2,z160,z5,z6]),(0,[z28,z0,z1,z2,z94,z5,z6]),(0,[z0,z196,z1,z2,z3,z5,z6])],[(0,[z168,z0,z1,z197,z3,z5,z6]),(0,[z0,z1,z2,z3,z114,z5,z6]),(0,[z99,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z164,z2,z94,z5,z6])],[(0,[z198,z28,z0,z1,z2,z5,z6]),(1,[z0,z1,z188,z3,z5,z6]),(0,[z0,z1,z2,z3,z199,z5,z6]),(0,[z0,z1,z200,z2,z3,z5,z6])],[(0,[z0,z1,z2,z201,z3,z5,z6]),(0,[z0,z103,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z202,z3,z5,z6]),(0,[z168,z76,z0,z1,z2,z3,z5]),(0,[z203,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z204]),(0,[z0,z205,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z206]),(0,[z0,z1,z2,z128,z90,z5,z6])],[(0,[z98,z0,z136,z2,z3,z5,z6]),(0,[z0,z1,z2,z207,z3,z5,z6]),(0,[z0,z1,z145,z3,z46,z5,z6])],[(0,[z208,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z209,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z210]),(0,[z0,z1,z2,z3,z5,z102,z6])],[(0,[z211,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z52,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z212,z6]),(0,[z0,z1,z2,z3,z5,z6,z213]),(0,[z0,z1,z86,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z214,z6]),(0,[z215,z0,z1,z2,z3,z5,z6]),(0,[z99,z0,z1,z2,z216,z5,z6]),(0,[z217,z0,z1,z2,z3,z5,z6])]],
   [[(0,[z0,z1,z2,z3,z5,z218,z6]),(0,[z0,z1,z2,z3,z5,z219,z6]),(0,[z0,z1,z2,z220,z3,z5,z6])],[(0,[z0,z1,z2,z221,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z222]),(0,[z0,z1,z223,z2,z3,z5,z6]),(1,[z0,z1,z47,z3,z5,z6]),(1,[z0,z1,z3,z5,z102,z6])],[(0,[z0,z1,z2,z3,z224,z5,z6]),(0,[z28,z0,z1,z35,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z225]),(0,[z226,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z227,z6]),(1,[z0,z1,z92,z3,z5,z73]),(0,[z228,z0,z1,z2,z3,z5,z67]),(0,[z0,z1,z2,z3,z5,z6,z229]),(0,[z0,z1,z2,z3,z230,z5,z6])],[(0,[z0,z231,z1,z2,z3,z5,z6]),(0,[z232,z0,z1,z2,z3,z5,z6]),(0,[z42,z28,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z233,z6]),(0,[z99,z0,z1,z2,z3,z5,z38]),(0,[z26,z0,z1,z145,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z33,z6])],[(0,[z98,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z92,z81,z3,z5,z6]),(1,[z168,z1,z2,z3,z5,z40]),(0,[z0,z1,z2,z3,z5,z234,z6]),(1,[z0,z1,z2,z3,z235,z6])],[(0,[z0,z1,z236,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z237,z6]),(0,[z0,z49,z1,z35,z2,z5,z6]),(0,[z238,z0,z1,z239,z3,z5,z6])],[(0,[z0,z1,z240,z2,z3,z5,z6]),(0,[z0,z241,z1,z2,z3,z5,z6]),(0,[z159,z0,z1,z2,z3,z50,z6]),(0,[z242,z0,z1,z2,z3,z5,z6])],[(0,[z42,z238,z0,z1,z2,z5,z6]),(0,[z0,z1,z243,z2,z3,z5,z6]),(0,[z0,z244,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z245,z3,z5,z6])]],
   [[(0,[z246,z0,z1,z2,z3,z5,z6]),(0,[z0,z195,z49,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z73,z6])],[(0,[z247,z0,z1,z2,z3,z5,z6]),(0,[z42,z61,z0,z1,z2,z5,z6]),(0,[z248,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z249,z5,z6]),(0,[z250,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z251])],[(0,[z0,z1,z252,z2,z3,z5,z6]),(0,[z253,z0,z1,z2,z3,z5,z6]),(0,[z118,z28,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z254,z6])],[(0,[z72,z0,z1,z89,z3,z5,z6]),(0,[z42,z0,z1,z89,z2,z5,z6]),(0,[z0,z1,z2,z3,z255,z5,z6]),(0,[z0,z1,z2,z3,z256,z5,z6])],[(0,[z42,z0,z1,z136,z2,z5,z6]),(0,[z26,z88,z0,z1,z3,z5,z6]),(0,[z61,z0,z1,z2,z3,z5,z6]),(0,[z0,z2,z3,z17,z5,z43,z6])],[(0,[z257,z0,z1,z2,z3,z5,z6]),(0,[z42,z88,z0,z1,z2,z5,z6]),(0,[z126,z0,z1,z2,z3,z14,z6]),(0,[z126,z0,z1,z2,z3,z189,z6]),(0,[z0,z80,z1,z3,z46,z5,z6]),(0,[z0,z1,z2,z3,z5,z258,z6]),(0,[z0,z1,z2,z3,z259,z5,z6]),(0,[z0,z1,z2,z3,z5,z260,z6]),(1,[z0,z1,z2,z3,z77,z33])],[(0,[z0,z261,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z187,z5,z6]),(0,[z0,z1,z2,z3,z5,z262,z6]),(0,[z263,z0,z1,z2,z3,z5,z6]),(0,[z0,z264,z1,z2,z3,z5,z6]),(0,[z265,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z266,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z267,z6]),(0,[z0,z1,z2,z3,z5,z268,z6]),(1,[z0,z1,z2,z36,z5,z67])],[(1,[z0,z1,z269,z3,z5,z6])]],
   [[(0,[z0,z1,z2,z3,z5,z6,z270]),(0,[z0,z1,z2,z3,z5,z271,z6]),(0,[z72,z28,z0,z1,z2,z5,z6]),(0,[z272,z0,z1,z2,z3,z5,z6]),(0,[z28,z0,z1,z2,z273,z5,z6]),(0,[z0,z1,z2,z3,z5,z274,z6]),(1,[z0,z1,z2,z3,z6,z275]),(0,[z0,z276,z1,z2,z3,z5,z6])],[(0,[z0,z10,z2,z3,z114,z5,z6])],[(0,[z0,z1,z3,z5,z6,z18,z40]),(0,[z0,z1,z91,z2,z3,z5,z6]),(0,[z0,z277,z1,z2,z3,z5,z6])],[(0,[z42,z0,z1,z2,z5,z189,z6]),(0,[z0,z1,z278,z2,z3,z5,z6]),(0,[z0,z1,z279,z2,z3,z5,z6]),(0,[z0,z1,z156,z3,z77,z5,z6]),(0,[z280,z0,z1,z2,z3,z5,z6])],[(1,[z72,z1,z81,z3,z5,z6]),(0,[z0,z1,z81,z3,z5,z50,z6]),(0,[z0,z1,z2,z3,z5,z281,z6])],[(0,[z238,z135,z0,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z282,z5,z6]),(0,[z238,z0,z2,z3,z5,z43,z6]),(0,[z0,z283,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z284]),(0,[z0,z1,z164,z3,z94,z5,z6]),(0,[z0,z1,z2,z3,z5,z285,z6]),(0,[z0,z1,z286,z2,z3,z5,z6])],[(0,[z28,z0,z1,z2,z5,z6,z40]),(0,[z0,z1,z2,z3,z5,z287,z6]),(0,[z0,z1,z2,z3,z288,z5,z6]),(0,[z0,z289,z1,z2,z3,z5,z6])],[(0,[z76,z61,z0,z1,z2,z3,z5]),(0,[z0,z49,z1,z3,z94,z5,z6])]],
   [[(1,[z0,z1,z2,z290,z5,z6])],[(0,[z135,z0,z80,z2,z3,z5,z6]),(0,[z0,z1,z2,z162,z3,z5,z6]),(0,[z0,z291,z1,z2,z3,z5,z6]),(0,[z292,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z293,z5,z6]),(0,[z76,z0,z1,z2,z3,z77,z6])],[(0,[z135,z0,z51,z2,z3,z5,z6]),(0,[z0,z294,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z295,z6]),(0,[z0,z1,z2,z3,z5,z6,z296]),(0,[z0,z1,z2,z3,z5,z6,z297])],[(0,[z298,z0,z1,z2,z3,z5,z6]),(0,[z299,z28,z0,z1,z2,z5,z6])],[(0,[z28,z0,z16,z1,z2,z5,z6]),(0,[z0,z1,z91,z3,z5,z50,z6]),(0,[z0,z1,z47,z2,z3,z5,z6]),(1,[z238,z0,z2,z3,z43,z6]),(0,[z300,z0,z1,z2,z3,z5,z6])],[(0,[z301,z0,z1,z2,z3,z5,z6]),(0,[z28,z0,z1,z2,z77,z5,z6]),(0,[z0,z1,z2,z302,z3,z5,z6]),(0,[z303,z0,z1,z2,z3,z5,z6]),(0,[z304,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z305,z5,z6])],[(0,[z41,z42,z0,z1,z2,z5,z6]),(0,[z42,z0,z1,z2,z144,z5,z6]),(0,[z0,z306,z1,z2,z3,z5,z6])],[(0,[z307,z0,z1,z2,z3,z5,z6]),(0,[z228,z28,z0,z1,z2,z5,z6]),(0,[z308,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z309,z5,z6]),(0,[z0,z1,z310,z2,z3,z5,z6])]],
   [[(0,[z311,z0,z1,z2,z3,z5,z6]),(0,[z312,z0,z1,z2,z3,z5,z6]),(0,[z313,z0,z1,z2,z3,z5,z6]),(0,[z0,z9,z80,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z314]),(1,[z0,z315,z2,z3,z5,z6]),(0,[z159,z0,z1,z92,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z316]),(1,[z76,z0,z1,z2,z3,z150])],[(1,[z29,z1,z2,z3,z14,z6]),(0,[z99,z0,z2,z3,z5,z6,z38]),(0,[z0,z1,z2,z3,z5,z6,z317]),(0,[z0,z318,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z319,z6]),(0,[z320,z0,z1,z2,z3,z5,z6]),(0,[z0,z321,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z322,z5,z6]),(0,[z0,z1,z2,z3,z5,z323,z6]),(0,[z0,z1,z3,z5,z73,z6,z27]),(0,[z324,z0,z1,z2,z3,z5,z6]),(0,[z118,z0,z1,z2,z5,z119,z6])],[(0,[z0,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z325,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z326,z5,z6]),(0,[z0,z327,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z328,z5,z6]),(0,[z0,z1,z2,z3,z329,z5,z6])],[(0,[z0,z1,z2,z3,z5,z330,z6]),(0,[z331,z28,z0,z1,z2,z5,z6]),(0,[z28,z0,z1,z2,z5,z104,z6]),(0,[z0,z1,z2,z3,z5,z6,z332]),(0,[z0,z333,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z334,z3,z5,z6]),(0,[z0,z1,z2,z335,z3,z5,z6])],[(0,[z0,z1,z2,z5,z336,z189,z6]),(0,[z0,z1,z156,z2,z3,z5,z6])],[(0,[z337,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z338,z5,z6]),(0,[z76,z0,z1,z2,z3,z5,z73]),(0,[z0,z1,z2,z3,z77,z5,z73]),(0,[z0,z1,z2,z36,z5,z119,z6]),(0,[z339,z0,z1,z2,z3,z5,z6])],[(0,[z88,z0,z1,z91,z3,z5,z6])]],
   [[(0,[z340,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z341,z6]),(0,[z0,z1,z2,z3,z5,z342,z6]),(1,[z0,z1,z335,z3,z5,z6]),(0,[z0,z1,z2,z128,z5,z6,z343]),(0,[z76,z0,z1,z2,z344,z5,z6])],[(0,[z42,z0,z0,z1,z2,z5,z6]),(0,[z42,z0,z1,z2,z5,z6,z27]),(0,[z28,z0,z1,z164,z2,z5,z6]),(0,[z0,z1,z3,z46,z94,z5,z6]),(0,[z0,z195,z1,z91,z3,z5,z6]),(0,[z0,z1,z145,z3,z5,z73,z6])],[(1,[z98,z136,z2,z3,z5,z6]),(0,[z42,z0,z1,z2,z5,z6,z38]),(0,[z168,z0,z1,z2,z3,z77,z5]),(0,[z0,z1,z2,z3,z5,z6,z345]),(0,[z346,z0,z1,z2,z3,z5,z6])],[(0,[z347,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z145,z81,z3,z5,z6]),(0,[z41,z28,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z43,z6])],[(0,[z0,z1,z2,z3,z348,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z349]),(0,[z0,z1,z2,z3,z5,z189,z6]),(0,[z0,z1,z2,z3,z5,z6,z350]),(0,[z351,z0,z1,z2,z3,z5,z6]),(0,[z0,z49,z1,z164,z2,z5,z6])],[(0,[z0,z1,z352,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z353,z5,z6]),(0,[z0,z10,z1,z35,z2,z5,z6]),(1,[z0,z9,z35,z2,z5,z6]),(1,[z0,z1,z2,z354,z5,z6])],[(0,[z238,z0,z1,z2,z3,z43,z6])],[(0,[z98,z0,z80,z2,z3,z5,z6]),(0,[z42,z0,z1,z78,z2,z5,z6]),(0,[z126,z1,z2,z3,z5,z189,z6]),(0,[z0,z1,z2,z3,z355,z5,z6]),(0,[z356,z0,z1,z2,z3,z5,z6])]],
   [[(0,[z98,z0,z51,z2,z3,z5,z6]),(0,[z28,z0,z1,z2,z14,z5,z6]),(0,[z0,z1,z2,z3,z357,z5,z6]),(0,[z0,z1,z358,z2,z3,z5,z6]),(0,[z0,z195,z1,z2,z94,z5,z6]),(0,[z159,z0,z1,z145,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z359])],[(0,[z360,z0,z1,z2,z3,z5,z6]),(0,[z76,z28,z0,z1,z2,z5,z6]),(0,[z0,z361,z1,z2,z3,z5,z6]),(0,[z362,z0,z1,z2,z3,z5,z6])],[(0,[z42,z0,z45,z1,z2,z5,z6]),(0,[z118,z0,z1,z2,z3,z90,z6])],[(0,[z0,z1,z2,z3,z363,z5,z6]),(0,[z28,z0,z10,z1,z2,z5,z6]),(0,[z364,z0,z1,z3,z5,z189,z6]),(0,[z0,z1,z2,z290,z3,z5,z6]),(0,[z365,z0,z1,z2,z3,z5,z6]),(0,[z0,z366,z1,z2,z3,z5,z6])],[(1,[z135,z51,z2,z3,z5,z6]),(0,[z42,z0,z1,z2,z81,z5,z6]),(0,[z42,z0,z1,z2,z90,z5,z6]),(1,[z0,z1,z3,z357,z5,z6]),(0,[z0,z1,z35,z2,z128,z5,z6]),(0,[z0,z367,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z368,z3,z5,z6]),(0,[z369,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z370,z6])],[(0,[z0,z1,z371,z2,z3,z5,z6]),(0,[z126,z0,z1,z188,z3,z5,z6]),(1,[z0,z1,z2,z5,z254,z6]),(0,[z0,z1,z2,z3,z5,z6,z372]),(0,[z0,z1,z2,z128,z3,z90,z6]),(0,[z0,z1,z2,z5,z67,z6,z343])],[(0,[z0,z1,z2,z3,z5,z373,z6]),(0,[z0,z1,z2,z3,z5,z374,z6]),(0,[z375,z0,z1,z2,z3,z5,z6]),(0,[z168,z0,z1,z376,z3,z5,z6]),(1,[z0,z1,z2,z116,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z377]),(0,[z0,z1,z2,z3,z378,z5,z6]),(0,[z26,z0,z1,z92,z3,z5,z6]),(1,[z26,z0,z1,z3,z5,z27]),(0,[z26,z0,z1,z2,z3,z5,z27])],[(0,[z98,z1,z136,z2,z3,z5,z6]),(0,[z379,z0,z1,z2,z3,z5,z6]),(0,[z0,z89,z2,z3,z328,z5,z6]),(0,[z42,z0,z1,z92,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z380,z6]),(0,[z0,z1,z2,z3,z5,z6,z381]),(0,[z0,z1,z2,z3,z382,z5,z6])]],
   [[(0,[z0,z2,z3,z5,z260,z6,z38]),(0,[z383,z0,z1,z2,z3,z5,z6])],[(0,[z0,z384,z1,z2,z3,z5,z6]),(0,[z0,z1,z385,z2,z3,z5,z6])],[(0,[z0,z51,z1,z143,z2,z5,z6]),(0,[z72,z0,z1,z3,z160,z5,z6]),(0,[z0,z1,z386,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z387,z6]),(0,[z228,z0,z1,z2,z5,z6,z343])],[(0,[z0,z1,z2,z3,z5,z6,z388]),(0,[z0,z1,z2,z389,z3,z5,z6]),(0,[z0,z1,z390,z2,z3,z5,z6]),(0,[z126,z76,z0,z1,z2,z3,z6]),(1,[z0,z1,z376,z3,z5,z6]),(0,[z61,z1,z2,z3,z5,z62,z6]),(0,[z0,z45,z1,z91,z3,z5,z6]),(0,[z391,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z392,z2,z3,z5,z6]),(0,[z0,z1,z2,z144,z3,z5,z6]),(1,[z28,z1,z2,z144,z5,z6]),(0,[z0,z393,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z62,z6,z40]),(1,[z123,z0,z1,z2,z3,z6]),(0,[z394,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z395,z5,z6]),(0,[z0,z1,z2,z3,z396,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z397])],[(0,[z0,z1,z2,z398,z3,z5,z6]),(0,[z88,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z89,z2,z3,z5,z6]),(1,[z0,z1,z3,z5,z387,z6]),(0,[z0,z1,z2,z399,z3,z5,z6]),(0,[z0,z400,z1,z2,z3,z5,z6]),(0,[z0,z195,z49,z1,z3,z5,z6]),(1,[z0,z1,z2,z344,z5,z6])],[(1,[z0,z2,z3,z5,z6,z180]),(0,[z0,z1,z2,z3,z401,z5,z6]),(0,[z0,z402,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z403,z5,z6])]],
   [[(0,[z42,z0,z1,z2,z5,z6,z150]),(0,[z404,z0,z1,z2,z3,z5,z6]),(0,[z0,z91,z2,z3,z46,z5,z6])],[(0,[z174,z42,z0,z1,z2,z5,z6]),(0,[z28,z0,z1,z2,z114,z5,z6]),(1,[z0,z1,z197,z3,z5,z6]),(0,[z0,z1,z2,z5,z6,z75,z40]),(0,[z0,z405,z1,z2,z3,z5,z6])],[(0,[z0,z1,z406,z2,z3,z5,z6]),(0,[z407,z0,z1,z2,z3,z5,z6]),(0,[z375,z42,z0,z1,z2,z5,z6]),(0,[z168,z28,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z408]),(0,[z0,z409,z1,z2,z3,z5,z6]),(0,[z410,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z411,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z27])],[(0,[z412,z0,z1,z2,z3,z5,z6]),(0,[z0,z413,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z38])],[(0,[z0,z49,z1,z2,z114,z5,z6])],[(0,[z28,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z3,z5,z5,z6]),(0,[z414,z0,z2,z3,z5,z189,z6]),(1,[z0,z1,z2,z162,z5,z6]),(0,[z0,z1,z2,z3,z5,z415,z6])],[(0,[z42,z135,z0,z1,z2,z5,z6]),(1,[z0,z1,z2,z416,z5,z6])],[(1,[z28,z0,z1,z2,z5,z6]),(0,[z42,z0,z1,z145,z2,z5,z6]),(0,[z42,z0,z9,z1,z2,z5,z6]),(0,[z417,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z93,z6]),(0,[z238,z0,z16,z2,z3,z5,z6])]],
   [[(0,[z0,z1,z89,z3,z5,z50,z6]),(0,[z28,z0,z1,z2,z5,z219,z6]),(0,[z28,z0,z80,z1,z2,z5,z6]),(1,[z0,z1,z2,z5,z336,z6]),(0,[z0,z35,z2,z3,z114,z5,z6]),(0,[z238,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z418]),(0,[z28,z0,z51,z1,z2,z5,z6]),(0,[z0,z419,z1,z2,z3,z5,z6]),(0,[z420,z0,z1,z2,z3,z5,z6]),(0,[z0,z421,z1,z2,z3,z5,z6])],[(0,[z88,z0,z1,z3,z160,z5,z6]),(0,[z422,z0,z1,z2,z3,z5,z6]),(0,[z0,z113,z2,z3,z5,z260,z6])],[(0,[z0,z423,z1,z2,z3,z5,z6]),(0,[z0,z137,z1,z136,z2,z5,z6]),(0,[z28,z0,z1,z2,z3,z5,z6]),(0,[z28,z0,z1,z2,z5,z33,z6])],[(0,[z0,z1,z424,z2,z3,z5,z6]),(0,[z208,z42,z0,z1,z2,z5,z6]),(0,[z42,z0,z1,z2,z425,z5,z6]),(0,[z0,z1,z164,z2,z3,z5,z6])],[(0,[z0,z1,z2,z81,z3,z5,z6]),(0,[z0,z1,z2,z3,z426,z5,z6]),(0,[z427,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z428,z5,z6]),(0,[z0,z1,z2,z429,z3,z5,z6]),(0,[z0,z1,z2,z3,z90,z5,z6])],[(0,[z430,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z120,z2,z5,z6]),(0,[z168,z1,z2,z3,z5,z6,z40]),(0,[z0,z1,z2,z3,z116,z5,z6]),(0,[z0,z49,z1,z2,z3,z5,z6]),(0,[z431,z0,z1,z2,z3,z5,z6])],[(0,[z98,z238,z0,z2,z3,z5,z6]),(0,[z0,z1,z432,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z93,z189]),(0,[z0,z1,z433,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z434])]],
   [[(1,[z308,z0,z1,z2,z5,z6]),(0,[z0,z16,z1,z2,z3,z43,z6])],[(1,[z42,z28,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z435]),(0,[z0,z1,z436,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z437,z6]),(0,[z0,z1,z438,z2,z3,z5,z6])],[(0,[z173,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z439,z6]),(0,[z0,z1,z2,z3,z5,z62,z6]),(0,[z0,z45,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z440,z6])],[(0,[z98,z42,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z111]),(0,[z28,z0,z1,z2,z128,z5,z6])],[(0,[z0,z1,z3,z160,z5,z50,z6]),(0,[z441,z0,z1,z2,z3,z5,z6]),(0,[z442,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z443,z6]),(0,[z42,z118,z0,z1,z2,z5,z6]),(0,[z28,z0,z1,z2,z5,z260,z6]),(0,[z444,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z145,z3,z160,z6])],[(0,[z0,z1,z136,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z445,z5,z6]),(0,[z0,z1,z446,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z447])],[(0,[z0,z1,z2,z3,z5,z448,z6]),(0,[z0,z1,z2,z3,z449,z5,z6])]],
   [[(0,[z0,z1,z2,z3,z450,z5,z6]),(0,[z0,z1,z2,z5,z62,z6,z451]),(0,[z0,z1,z2,z3,z5,z6,z452])],[(0,[z126,z0,z1,z453,z3,z5,z6]),(0,[z0,z454,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z150])],[(0,[z135,z0,z2,z3,z5,z260,z6]),(0,[z72,z0,z1,z91,z3,z5,z6]),(0,[z430,z42,z0,z1,z2,z5,z6]),(0,[z42,z0,z1,z91,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z455]),(0,[z159,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z456,z3,z5,z6])],[(0,[z457,z0,z1,z2,z3,z5,z6]),(0,[z198,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z458,z5,z6]),(0,[z0,z1,z92,z2,z3,z227,z6])],[(0,[z42,z228,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z459,z5,z6])],[(0,[z460,z0,z1,z2,z3,z5,z6]),(0,[z461,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z1,z2,z3,z5,z6]),(0,[z42,z0,z1,z35,z2,z5,z6]),(0,[z42,z0,z1,z2,z5,z119,z6]),(0,[z28,z0,z1,z2,z5,z67,z6]),(0,[z61,z0,z1,z2,z3,z5,z40]),(0,[z0,z1,z2,z3,z416,z5,z6]),(0,[z0,z462,z1,z2,z3,z5,z6])],[(0,[z0,z1,z145,z89,z3,z5,z6]),(0,[z0,z2,z3,z46,z114,z5,z6]),(0,[z463,z0,z1,z2,z3,z5,z6])]],
   [[(0,[z98,z28,z0,z1,z2,z5,z6]),(0,[z0,z103,z1,z136,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z464,z6]),(0,[z28,z0,z1,z2,z74,z5,z6]),(0,[z0,z1,z2,z3,z465,z5,z6]),(0,[z0,z1,z2,z3,z5,z336,z6]),(0,[z70,z0,z1,z3,z5,z6,z40]),(0,[z0,z1,z2,z3,z5,z6,z451]),(0,[z99,z0,z113,z2,z3,z5,z6]),(0,[z466,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z467,z6])],[(0,[z42,z0,z1,z2,z5,z6,z343]),(1,[z0,z1,z453,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z468])],[(0,[z0,z1,z2,z3,z469,z5,z6]),(0,[z1,z2,z3,z14,z5,z189,z6]),(0,[z0,z1,z2,z3,z5,z470,z6])],[(0,[z471,z0,z1,z2,z3,z5,z6]),(0,[z472,z0,z1,z2,z3,z5,z6]),(0,[z473,z0,z1,z2,z3,z5,z6])],[(0,[z98,z135,z1,z2,z3,z5,z6]),(0,[z28,z1,z2,z144,z3,z5,z6]),(0,[z159,z0,z1,z3,z5,z50,z6]),(0,[z0,z1,z92,z2,z3,z5,z27]),(0,[z228,z0,z1,z2,z36,z5,z6])],[(0,[z0,z1,z81,z3,z5,z6,z27]),(0,[z0,z1,z2,z3,z425,z5,z6]),(0,[z0,z1,z2,z3,z474,z5,z6]),(0,[z0,z475,z1,z2,z3,z5,z6])],[(0,[z253,z28,z0,z1,z2,z5,z6]),(0,[z28,z0,z1,z2,z46,z5,z6]),(0,[z476,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z477]),(0,[z0,z1,z2,z478,z3,z5,z6])],[(1,[z0,z1,z143,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z479,z6]),(0,[z158,z0,z1,z2,z3,z5,z189]),(0,[z0,z1,z480,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z481]),(0,[z0,z1,z92,z3,z160,z5,z6])]],
   [[(0,[z482,z0,z1,z2,z3,z5,z6]),(0,[z0,z483,z1,z2,z3,z5,z6]),(1,[z0,z1,z2,z399,z5,z6])],[(1,[z88,z1,z89,z3,z5,z6]),(0,[z0,z1,z484,z2,z3,z5,z6]),(1,[z0,z195,z49,z1,z5,z6]),(0,[z76,z0,z1,z2,z3,z160,z6])],[(0,[z168,z0,z1,z2,z3,z5,z62]),(0,[z0,z1,z2,z3,z5,z6,z275]),(0,[z0,z1,z3,z46,z5,z50,z6]),(0,[z0,z16,z1,z2,z3,z5,z6]),(0,[z238,z0,z1,z2,z3,z17,z6]),(0,[z0,z1,z485,z2,z3,z5,z6]),(0,[z0,z1,z2,z486,z3,z5,z6])],[(0,[z135,z0,z2,z3,z46,z5,z6]),(0,[z29,z28,z0,z1,z2,z5,z6]),(0,[z123,z0,z1,z2,z3,z6,z40]),(0,[z0,z1,z2,z3,z5,z487,z6]),(1,[z0,z1,z488,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z489]),(0,[z0,z1,z2,z3,z490,z5,z6]),(0,[z0,z1,z2,z3,z5,z491,z6])],[(0,[z28,z0,z1,z89,z2,z5,z6]),(0,[z0,z1,z2,z492,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z493,z6]),(0,[z0,z10,z1,z2,z114,z5,z6]),(0,[z238,z0,z1,z269,z3,z5,z6]),(0,[z0,z1,z2,z3,z494,z5,z6]),(0,[z0,z495,z1,z2,z3,z5,z6])],[(1,[z126,z1,z2,z3,z189,z6]),(0,[z0,z1,z91,z3,z5,z6,z27]),(0,[z0,z1,z2,z36,z3,z5,z343])],[(0,[z0,z1,z120,z2,z81,z5,z6]),(0,[z0,z2,z3,z5,z319,z189,z6]),(0,[z0,z1,z496,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z497,z6]),(0,[z0,z498,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z499]),(0,[z0,z1,z2,z3,z160,z33,z6]),(0,[z500,z0,z1,z2,z3,z5,z6])],[(0,[z42,z0,z49,z1,z2,z5,z6]),(0,[z0,z1,z2,z501,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z502]),(0,[z0,z1,z2,z36,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z503])]],
   [[(0,[z98,z0,z2,z3,z5,z260,z6]),(0,[z26,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z504,z6]),(0,[z76,z0,z1,z2,z3,z5,z33])],[(0,[z0,z1,z2,z3,z5,z505,z6]),(0,[z72,z0,z1,z2,z3,z5,z6]),(0,[z0,z80,z2,z3,z114,z5,z6])],[(0,[z42,z0,z1,z2,z5,z6,z40]),(0,[z0,z9,z2,z3,z46,z5,z6])],[(0,[z1,z89,z2,z81,z3,z5,z6]),(0,[z28,z0,z1,z2,z5,z43,z6]),(0,[z0,z1,z2,z3,z5,z506,z6]),(0,[z0,z1,z2,z5,z119,z6,z343])],[(0,[z28,z0,z1,z2,z17,z5,z6]),(0,[z0,z1,z2,z3,z507,z5,z6]),(0,[z0,z1,z2,z3,z508,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z509])],[(0,[z0,z1,z2,z3,z5,z6,z510]),(0,[z88,z0,z1,z3,z46,z5,z6]),(0,[z126,z29,z1,z2,z3,z5,z6]),(0,[z0,z1,z3,z5,z387,z189,z6]),(0,[z511,z0,z1,z2,z3,z5,z6]),(0,[z512,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z513,z3,z5,z6])],[(0,[z51,z1,z136,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z514,z5,z6]),(0,[z0,z10,z1,z2,z3,z5,z6])],[(0,[z340,z42,z0,z1,z2,z5,z6]),(0,[z414,z0,z1,z2,z3,z5,z6]),(0,[z0,z195,z1,z3,z46,z5,z6]),(0,[z515,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z119,z6]),(1,[z0,z1,z2,z128,z90,z6])]],
   [[(0,[z42,z29,z0,z1,z2,z5,z6]),(0,[z42,z0,z16,z1,z2,z5,z6])],[(0,[z135,z0,z2,z3,z17,z5,z6]),(0,[z516,z0,z1,z2,z3,z5,z6]),(0,[z70,z0,z1,z2,z3,z5,z6]),(0,[z99,z0,z1,z335,z3,z5,z6]),(0,[z99,z0,z1,z488,z3,z5,z6]),(0,[z517,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z170,z5,z6]),(0,[z0,z518,z1,z2,z3,z5,z6])],[(1,[z0,z137,z1,z2,z5,z6]),(0,[z0,z1,z519,z2,z3,z5,z6]),(0,[z0,z520,z1,z2,z3,z5,z6]),(0,[z42,z0,z154,z1,z2,z5,z6]),(0,[z0,z1,z2,z376,z3,z5,z6]),(0,[z0,z1,z521,z2,z3,z5,z6]),(0,[z0,z1,z522,z2,z3,z5,z6]),(0,[z26,z0,z1,z3,z5,z50,z6]),(0,[z0,z1,z2,z3,z5,z6,z343])],[(0,[z523,z0,z1,z2,z3,z5,z6]),(0,[z42,z0,z1,z236,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z524]),(0,[z0,z1,z2,z3,z5,z525,z6]),(1,[z526,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z527])],[(0,[z42,z0,z1,z2,z5,z528,z6]),(0,[z28,z0,z1,z2,z5,z50,z6]),(0,[z0,z1,z2,z3,z5,z6,z6]),(0,[z0,z1,z2,z3,z5,z529,z6]),(0,[z530,z0,z1,z2,z3,z5,z6]),(0,[z0,z531,z1,z2,z3,z5,z6])],[(0,[z0,z45,z80,z2,z3,z5,z6]),(0,[z0,z1,z2,z114,z5,z119,z6]),(0,[z0,z1,z2,z532,z3,z5,z6]),(0,[z0,z1,z2,z3,z533,z5,z6])],[(0,[z0,z1,z2,z90,z5,z119,z6]),(0,[z228,z0,z1,z2,z3,z5,z343])],[(0,[z28,z0,z1,z2,z144,z5,z6]),(0,[z0,z1,z2,z3,z5,z534,z6]),(0,[z0,z1,z2,z3,z5,z535,z6])]],
   [[(0,[z0,z1,z2,z536,z3,z5,z6]),(0,[z0,z1,z2,z114,z5,z6,z343]),(0,[z0,z9,z35,z2,z3,z5,z6]),(0,[z228,z0,z1,z2,z3,z5,z6])],[(0,[z98,z0,z2,z3,z46,z5,z6]),(1,[z0,z194,z1,z2,z5,z6]),(0,[z42,z126,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z537,z6]),(0,[z0,z1,z2,z3,z5,z538,z6]),(0,[z0,z1,z539,z2,z3,z5,z6]),(0,[z76,z0,z1,z2,z3,z50,z6])],[(0,[z126,z28,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z290,z5,z62,z6]),(0,[z0,z1,z2,z36,z5,z67,z6]),(0,[z0,z1,z2,z3,z5,z6,z540])],[(0,[z168,z61,z1,z2,z3,z5,z6]),(0,[z541,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z542,z3,z5,z6]),(0,[z0,z195,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z543,z5,z6])],[(0,[z544,z0,z1,z2,z3,z5,z6]),(0,[z28,z0,z113,z1,z2,z5,z6]),(0,[z545,z0,z1,z2,z3,z5,z6])],[(0,[z331,z0,z1,z2,z3,z5,z6]),(0,[z516,z42,z0,z1,z2,z5,z6]),(0,[z42,z0,z1,z164,z2,z5,z6]),(0,[z0,z1,z2,z3,z273,z5,z6]),(0,[z0,z1,z546,z2,z3,z5,z6])],[(0,[z0,z547,z1,z2,z3,z5,z6]),(0,[z76,z29,z0,z1,z2,z3,z6]),(0,[z0,z548,z1,z2,z3,z5,z6]),(0,[z0,z1,z269,z2,z3,z5,z6])],[(0,[z72,z159,z0,z1,z3,z5,z6]),(1,[z0,z327,z1,z2,z5,z6]),(0,[z42,z159,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z14,z5,z254,z6]),(0,[z0,z1,z2,z3,z549,z5,z6]),(0,[z550,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z354,z3,z5,z6]),(0,[z0,z1,z551,z2,z3,z5,z6])]],
   [[(0,[z147,z28,z0,z1,z2,z5,z6]),(0,[z0,z1,z552,z2,z3,z5,z6]),(1,[z118,z0,z1,z2,z119,z6]),(0,[z0,z1,z2,z3,z5,z6,z553])],[(0,[z135,z51,z1,z2,z3,z5,z6]),(1,[z0,z1,z3,z4,z5,z6]),(0,[z0,z45,z1,z3,z46,z5,z6]),(0,[z0,z1,z2,z3,z5,z554,z6]),(1,[z99,z0,z2,z3,z5,z38]),(0,[z0,z1,z2,z3,z555,z5,z6]),(0,[z0,z1,z2,z3,z5,z556,z6]),(0,[z0,z1,z2,z3,z5,z557,z6])],[(1,[z42,z1,z2,z74,z5,z6]),(0,[z28,z0,z0,z1,z2,z5,z6]),(1,[z558,z0,z2,z3,z5,z6]),(0,[z0,z80,z91,z2,z3,z5,z6]),(0,[z238,z0,z1,z2,z354,z5,z6]),(0,[z0,z113,z1,z2,z3,z5,z260]),(0,[z559,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z560,z5,z6])],[(0,[z0,z1,z2,z3,z561,z5,z6]),(0,[z42,z0,z1,z2,z36,z5,z6]),(0,[z28,z0,z361,z1,z2,z5,z6]),(0,[z308,z0,z1,z2,z5,z189,z6]),(1,[z0,z1,z2,z5,z6,z451]),(0,[z0,z1,z562,z2,z3,z5,z6])],[(0,[z563,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z89,z2,z187,z5,z6]),(0,[z0,z16,z1,z2,z3,z17,z6]),(0,[z0,z315,z164,z2,z3,z5,z6])],[(0,[z362,z28,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z564,z3,z5,z6]),(0,[z565,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z566,z6])],[(0,[z0,z121,z89,z2,z3,z5,z6]),(0,[z0,z1,z145,z3,z160,z5,z6])],[(0,[z98,z0,z2,z3,z17,z5,z6]),(0,[z404,z42,z0,z1,z2,z5,z6]),(0,[z42,z0,z10,z1,z2,z5,z6]),(0,[z567,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z2,z3,z5,z316])]],
   [[(0,[z544,z42,z0,z1,z2,z5,z6]),(0,[z0,z1,z568,z2,z3,z5,z6]),(0,[z569,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z6,z275,z40]),(0,[z0,z1,z2,z3,z5,z570,z6]),(0,[z0,z571,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z572]),(0,[z573,z0,z1,z2,z3,z5,z6]),(0,[z0,z574,z1,z2,z3,z5,z6]),(0,[z0,z1,z92,z3,z46,z5,z6])],[(0,[z42,z99,z0,z1,z2,z5,z6]),(0,[z28,z0,z1,z2,z5,z73,z6]),(0,[z61,z0,z1,z2,z3,z77,z5]),(0,[z0,z1,z2,z3,z5,z6,z575]),(0,[z576,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z577,z6]),(0,[z0,z1,z2,z3,z77,z33,z6])],[(0,[z0,z194,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z578,z6]),(0,[z579,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z528,z6]),(0,[z0,z580,z1,z2,z3,z5,z6])],[(0,[z0,z581,z1,z2,z3,z5,z6]),(0,[z0,z582,z1,z2,z3,z5,z6]),(0,[z0,z583,z1,z2,z3,z5,z6]),(0,[z0,z584,z1,z2,z3,z5,z6])],[(0,[z42,z0,z1,z2,z160,z5,z6]),(0,[z42,z0,z1,z2,z94,z5,z6]),(0,[z0,z1,z2,z3,z5,z585,z6]),(0,[z586,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z587,z2,z3,z5,z6]),(0,[z0,z195,z1,z164,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z588,z6]),(0,[z0,z1,z589,z2,z3,z5,z6])]],
   [[(0,[z72,z88,z1,z2,z3,z5,z6]),(0,[z99,z28,z0,z1,z2,z5,z6]),(0,[z558,z0,z1,z2,z3,z5,z6]),(1,[z0,z45,z3,z46,z5,z6]),(0,[z0,z1,z2,z3,z5,z590,z6]),(0,[z0,z1,z2,z3,z591,z5,z6]),(0,[z76,z0,z1,z2,z543,z5,z6])],[(0,[z592,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z593,z5,z6]),(0,[z0,z594,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z595,z5,z6])],[(0,[z28,z0,z1,z2,z5,z62,z6]),(0,[z0,z1,z2,z3,z5,z596,z6])],[(0,[z72,z1,z2,z81,z3,z5,z6]),(0,[z42,z0,z1,z2,z5,z6,z597]),(0,[z76,z0,z1,z2,z3,z5,z27]),(0,[z0,z1,z2,z3,z77,z5,z27]),(0,[z0,z598,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z599,z6])],[(0,[z88,z1,z89,z2,z3,z5,z6]),(0,[z42,z1,z2,z3,z74,z5,z6]),(0,[z28,z0,z195,z1,z2,z5,z6]),(0,[z600,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z145,z2,z3,z160,z6]),(0,[z0,z1,z2,z3,z5,z601,z6]),(0,[z0,z1,z602,z2,z3,z5,z6])],[(0,[z603,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z604,z5,z6])],[(0,[z0,z1,z2,z3,z605,z5,z6]),(0,[z0,z1,z2,z3,z606,z5,z6]),(0,[z0,z315,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z607]),(0,[z0,z1,z2,z3,z5,z608,z6]),(0,[z0,z1,z92,z2,z3,z5,z6]),(1,[z228,z0,z1,z2,z5,z343])],[(0,[z0,z51,z1,z3,z4,z5,z6]),(0,[z609,z0,z1,z2,z3,z5,z6]),(0,[z610,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z611,z6])]],
   [[(0,[z0,z1,z197,z2,z3,z5,z6]),(0,[z0,z1,z35,z2,z5,z119,z6]),(0,[z0,z1,z2,z612,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z613,z6])],[(0,[z28,z0,z1,z2,z5,z6,z150]),(0,[z0,z1,z2,z13,z3,z5,z6]),(0,[z0,z1,z614,z2,z3,z5,z6]),(0,[z615,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z616,z5,z6]),(0,[z0,z617,z1,z2,z3,z5,z6])],[(0,[z88,z0,z1,z3,z5,z73,z6]),(0,[z158,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z618,z2,z3,z5,z6])],[(0,[z0,z619,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z620,z5,z6]),(0,[z168,z0,z1,z2,z3,z5,z6]),(0,[z526,z0,z1,z2,z3,z5,z6]),(0,[z0,z621,z1,z2,z3,z5,z6]),(0,[z0,z1,z35,z2,z5,z6,z343]),(0,[z238,z0,z1,z2,z416,z5,z6])],[(0,[z238,z28,z0,z1,z2,z5,z6]),(0,[z622,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z239,z3,z5,z6])],[(0,[z0,z1,z2,z3,z623,z5,z6]),(0,[z624,z0,z1,z2,z3,z5,z6]),(0,[z99,z0,z1,z2,z3,z5,z260]),(0,[z0,z113,z1,z2,z3,z5,z38]),(0,[z0,z1,z3,z5,z50,z73,z6]),(1,[z0,z1,z2,z3,z5,z566]),(0,[z0,z1,z3,z160,z5,z6,z27]),(0,[z625,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z626,z6]),(0,[z0,z1,z2,z3,z627,z5,z6])],[(0,[z42,z0,z1,z2,z5,z33,z6]),(0,[z42,z0,z1,z2,z3,z5,z6]),(0,[z28,z28,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z128,z114,z5,z6]),(0,[z0,z1,z2,z3,z628,z5,z6]),(0,[z0,z1,z2,z3,z5,z629,z6]),(0,[z0,z1,z2,z3,z235,z5,z6]),(0,[z0,z630,z1,z2,z3,z5,z6]),(0,[z0,z631,z1,z2,z3,z5,z6])]],
   [[(0,[z632,z0,z1,z2,z3,z5,z6]),(0,[z72,z0,z1,z3,z46,z5,z6]),(0,[z28,z0,z1,z145,z2,z5,z6]),(1,[z364,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z36,z114,z5,z6]),(1,[z0,z1,z239,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z633,z6]),(1,[z0,z1,z2,z3,z227,z6])],[(0,[z0,z634,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z635,z6]),(0,[z636,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z637])],[(0,[z0,z1,z2,z3,z638,z5,z6]),(0,[z0,z1,z488,z2,z3,z5,z6]),(0,[z0,z639,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z33,z6,z150]),(0,[z0,z1,z3,z5,z33,z6,z32])],[(0,[z640,z0,z1,z2,z3,z5,z6]),(0,[z61,z28,z0,z1,z2,z5,z6]),(0,[z364,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z641,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z642]),(0,[z0,z9,z1,z35,z2,z5,z6]),(0,[z0,z1,z145,z2,z3,z5,z316])],[(1,[z159,z0,z1,z3,z50,z6]),(0,[z0,z1,z2,z643,z3,z5,z6])],[(0,[z0,z121,z1,z2,z3,z5,z6]),(0,[z28,z0,z1,z432,z2,z5,z6]),(0,[z0,z1,z2,z3,z644,z5,z6]),(1,[z0,z1,z2,z216,z5,z6]),(0,[z118,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z2,z543,z5,z6])],[(0,[z272,z28,z0,z1,z2,z5,z6]),(0,[z0,z1,z172,z2,z3,z5,z6]),(0,[z0,z1,z2,z645,z3,z5,z6]),(1,[z0,z2,z3,z5,z319,z6]),(0,[z646,z0,z1,z2,z3,z5,z6])]],
   [[(0,[z28,z0,z1,z136,z2,z5,z6]),(0,[z647,z0,z1,z2,z3,z5,z6]),(0,[z0,z327,z1,z2,z81,z5,z6]),(1,[z0,z2,z3,z328,z5,z6]),(0,[z0,z1,z2,z3,z5,z648,z6]),(0,[z0,z1,z2,z3,z94,z5,z6]),(0,[z0,z1,z2,z3,z160,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z649])],[(0,[z0,z650,z1,z2,z3,z5,z6]),(0,[z42,z0,z1,z2,z5,z260,z6]),(0,[z526,z0,z1,z2,z5,z6,z40]),(0,[z0,z1,z2,z3,z651,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z652]),(0,[z0,z1,z2,z128,z3,z5,z6])],[(0,[z0,z1,z2,z3,z653,z5,z6]),(0,[z0,z1,z2,z3,z5,z654,z6]),(0,[z655,z0,z1,z2,z3,z5,z6]),(0,[z0,z656,z1,z2,z3,z5,z6]),(0,[z657,z0,z1,z2,z3,z5,z6]),(0,[z76,z0,z1,z2,z3,z5,z150]),(0,[z0,z1,z2,z3,z77,z5,z150])],[(0,[z0,z658,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z77,z5,z33])],[(0,[z659,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z597]),(1,[z414,z0,z2,z3,z5,z6]),(0,[z0,z1,z660,z2,z3,z5,z6]),(0,[z0,z1,z145,z2,z3,z50,z6]),(0,[z0,z1,z2,z3,z5,z661,z6])],[(0,[z42,z0,z1,z2,z5,z37,z6]),(0,[z0,z662,z1,z2,z3,z5,z6]),(0,[z159,z0,z1,z3,z5,z6,z27]),(0,[z0,z1,z2,z3,z5,z6,z663])],[(0,[z159,z28,z0,z1,z2,z5,z6]),(0,[z0,z664,z1,z2,z3,z5,z6]),(0,[z0,z665,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z114,z94,z5,z6]),(0,[z0,z1,z2,z3,z5,z666,z6]),(0,[z118,z0,z1,z2,z128,z5,z6])],[(0,[z28,z0,z1,z2,z5,z189,z6]),(0,[z0,z1,z453,z2,z3,z5,z6]),(0,[z0,z1,z92,z2,z3,z235,z6]),(0,[z0,z1,z2,z667,z3,z5,z6])]],
   [[(0,[z0,z1,z2,z3,z668,z5,z6]),(0,[z0,z1,z2,z3,z669,z5,z6]),(0,[z0,z670,z1,z2,z3,z5,z6])],[(0,[z0,z671,z1,z2,z3,z5,z6]),(0,[z99,z0,z1,z2,z399,z5,z6]),(0,[z0,z1,z672,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z673]),(0,[z0,z1,z674,z2,z3,z5,z6])],[(0,[z42,z0,z1,z2,z5,z67,z6]),(0,[z0,z1,z2,z675,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z676]),(0,[z0,z1,z2,z36,z128,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z677]),(0,[z0,z678,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z344,z3,z5,z6])],[(0,[z28,z0,z1,z91,z2,z5,z6]),(0,[z0,z1,z3,z46,z5,z6,z27]),(1,[z0,z113,z2,z3,z5,z260]),(0,[z0,z1,z2,z3,z5,z6,z679])],[(0,[z0,z1,z680,z2,z3,z5,z6]),(0,[z42,z0,z1,z2,z77,z5,z6]),(0,[z42,z0,z1,z2,z74,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z681]),(1,[z0,z80,z91,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z682]),(0,[z0,z1,z2,z3,z683,z5,z6]),(0,[z684,z0,z1,z2,z3,z5,z6])],[(1,[z0,z1,z2,z5,z6,z75]),(0,[z0,z1,z2,z685,z3,z5,z6]),(0,[z0,z1,z2,z3,z686,z5,z6]),(0,[z0,z1,z2,z3,z5,z687,z6]),(0,[z688,z0,z1,z2,z3,z5,z6]),(0,[z689,z0,z1,z2,z3,z5,z6])],[(0,[z0,z51,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z690]),(0,[z0,z1,z2,z3,z691,z5,z6]),(1,[z0,z1,z2,z69,z5,z6]),(0,[z0,z1,z2,z3,z5,z692,z6])],[(0,[z299,z0,z1,z2,z3,z5,z6]),(0,[z28,z0,z1,z2,z5,z119,z6]),(0,[z0,z80,z1,z91,z3,z5,z6]),(0,[z0,z10,z1,z3,z357,z5,z6]),(0,[z0,z1,z92,z3,z5,z73,z6]),(0,[z0,z1,z2,z3,z693,z5,z6])]],
   [[(0,[z0,z1,z2,z3,z3,z5,z6]),(0,[z694,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z695,z3,z5,z6]),(0,[z42,z0,z1,z2,z492,z5,z6]),(0,[z0,z1,z2,z3,z5,z696,z6]),(0,[z697,z0,z1,z2,z3,z5,z6]),(0,[z26,z0,z1,z2,z3,z5,z73]),(0,[z698,z0,z1,z2,z3,z5,z6])],[(0,[z42,z0,z1,z2,z46,z5,z6]),(0,[z28,z0,z1,z2,z5,z6,z343]),(0,[z0,z1,z145,z2,z3,z5,z566])],[(0,[z0,z1,z2,z3,z5,z6,z699]),(0,[z0,z1,z700,z2,z3,z5,z6]),(1,[z0,z2,z3,z170,z5,z6])],[(0,[z42,z28,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z701])],[(0,[z558,z0,z2,z3,z5,z6,z40]),(0,[z0,z1,z145,z2,z3,z5,z6])],[(0,[z99,z135,z0,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z702,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z18]),(0,[z0,z1,z2,z3,z216,z5,z6]),(0,[z0,z1,z2,z3,z5,z703,z6]),(0,[z0,z1,z704,z2,z3,z5,z6])],[(0,[z0,z705,z1,z2,z3,z5,z6]),(0,[z0,z1,z706,z2,z3,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z610,z28,z1,z2,z5,z6]),(0,[z28,z0,z1,z47,z5,z6]),(0,[z0,z1,z2,z5,z6,z707])],[(0,[z42,z0,z1,z2,z708,z6]),(0,[z414,z0,z2,z3,z5,z93]),(0,[z0,z709,z1,z2,z5,z6])],[(0,[z42,z0,z113,z2,z5,z260]),(0,[z0,z1,z2,z5,z219,z343]),(0,[z0,z1,z2,z710,z5,z6])],[(0,[z42,z0,z1,z711,z5,z6]),(0,[z42,z123,z0,z1,z2,z6]),(0,[z712,z0,z1,z2,z5,z6]),(0,[z0,z1,z3,z77,z33,z32])],[(0,[z42,z0,z1,z2,z5,z713]),(0,[z0,z1,z2,z3,z714,z6]),(0,[z0,z1,z335,z399,z5,z6]),(0,[z0,z1,z488,z399,z5,z6]),(0,[z159,z0,z1,z3,z5,z316]),(0,[z0,z1,z2,z3,z5,z566])],[(0,[z0,z1,z2,z715,z5,z6]),(0,[z0,z1,z2,z3,z5,z716]),(0,[z0,z1,z2,z3,z5,z717]),(0,[z118,z0,z1,z2,z528,z6]),(0,[z0,z1,z3,z718,z5,z6]),(0,[z70,z0,z1,z5,z6,z75]),(0,[z719,z0,z2,z3,z5,z6]),(0,[z76,z0,z1,z3,z5,z32])],[(0,[z42,z135,z51,z2,z5,z6]),(0,[z42,z0,z1,z5,z387,z6]),(0,[z0,z1,z239,z354,z5,z6]),(0,[z0,z1,z720,z3,z5,z6]),(0,[z0,z1,z2,z5,z6,z721])],[(0,[z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z722,z3,z5,z6]),(0,[z42,z0,z1,z488,z5,z6]),(0,[z42,z99,z0,z2,z5,z38]),(0,[z0,z1,z723,z2,z5,z6]),(0,[z0,z1,z724,z3,z5,z6]),(0,[z0,z1,z2,z3,z227,z6])]],
   [[(0,[z0,z80,z87,z3,z5,z6]),(0,[z28,z0,z1,z156,z5,z6]),(0,[z725,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z128,z726,z6])],[(0,[z0,z727,z2,z3,z5,z6]),(0,[z516,z0,z1,z492,z5,z6]),(0,[z28,z0,z1,z357,z5,z6]),(0,[z0,z1,z156,z3,z5,z6]),(0,[z728,z0,z1,z2,z5,z6])],[(0,[z0,z1,z2,z3,z5,z729]),(0,[z0,z1,z2,z730,z5,z6]),(0,[z0,z1,z2,z3,z731,z6]),(1,[z1,z2,z3,z732,z6]),(0,[z158,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z733,z5,z6]),(0,[z0,z1,z3,z5,z6,z734])],[(0,[z0,z1,z3,z5,z6,z735]),(0,[z0,z1,z2,z736,z5,z6]),(0,[z42,z0,z1,z188,z5,z6]),(0,[z0,z1,z164,z94,z5,z6])],[(0,[z0,z1,z2,z3,z5,z737]),(0,[z0,z1,z2,z5,z738,z6]),(0,[z0,z1,z3,z5,z739,z6]),(0,[z0,z1,z740,z3,z5,z6]),(0,[z0,z1,z741,z3,z5,z6]),(0,[z0,z670,z35,z2,z5,z6]),(0,[z742,z0,z1,z2,z5,z6]),(0,[z159,z0,z1,z3,z50,z6]),(0,[z0,z1,z2,z743,z5,z6])],[(0,[z0,z45,z162,z46,z5,z6])],[(0,[z558,z0,z2,z3,z6,z275]),(0,[z0,z1,z2,z6,z75,z275]),(0,[z0,z1,z744,z3,z5,z6]),(0,[z0,z1,z2,z745,z5,z6]),(0,[z0,z16,z2,z3,z746,z6])],[(0,[z135,z51,z143,z2,z5,z6]),(0,[z0,z2,z3,z747,z5,z6]),(0,[z76,z215,z0,z1,z2,z3]),(0,[z0,z1,z2,z3,z746,z6]),(0,[z0,z1,z3,z5,z73,z316])]],
   [[(0,[z748,z136,z2,z3,z5,z6]),(0,[z42,z0,z1,z2,z5,z566]),(0,[z126,z364,z1,z3,z189,z6]),(0,[z0,z1,z2,z3,z77,z213])],[(0,[z42,z158,z0,z1,z2,z5]),(0,[z0,z1,z3,z5,z749,z6]),(0,[z750,z0,z1,z2,z5,z6])],[(0,[z0,z1,z156,z3,z5,z27])],[(0,[z414,z0,z2,z3,z5,z6]),(0,[z0,z751,z1,z2,z5,z6]),(0,[z0,z1,z752,z3,z5,z6]),(0,[z753,z0,z1,z2,z3,z5]),(0,[z42,z0,z1,z2,z227,z6]),(0,[z0,z1,z2,z754,z5,z6])],[(0,[z42,z622,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z755,z6]),(0,[z76,z0,z1,z188,z3,z6])],[(0,[z98,z103,z136,z2,z5,z6]),(0,[z42,z0,z1,z756,z5,z6])],[(0,[z0,z1,z757,z3,z5,z6]),(0,[z42,z0,z1,z2,z5,z729]),(0,[z42,z0,z1,z2,z731,z6]),(0,[z42,z1,z2,z230,z5,z6]),(1,[z0,z1,z2,z3,z758])],[(0,[z0,z1,z2,z3,z5,z759]),(0,[z42,z1,z223,z2,z5,z6]),(0,[z0,z1,z188,z3,z33,z6]),(0,[z760,z1,z2,z3,z5,z6]),(0,[z0,z1,z761,z3,z5,z6])]],
   [[(0,[z0,z1,z2,z3,z732,z6]),(0,[z0,z1,z2,z3,z33,z44]),(0,[z0,z195,z3,z170,z5,z6]),(0,[z76,z0,z1,z2,z543,z150])],[(0,[z0,z1,z2,z5,z6,z762]),(0,[z763,z0,z1,z2,z5,z6]),(0,[z414,z28,z0,z2,z5,z6]),(0,[z29,z28,z1,z2,z14,z6]),(0,[z0,z1,z764,z3,z5,z6])],[(0,[z0,z1,z2,z765,z5,z6]),(0,[z88,z0,z3,z328,z5,z6]),(0,[z0,z1,z2,z36,z5,z529]),(0,[z766,z0,z1,z2,z5,z6]),(0,[z0,z767,z1,z2,z5,z6]),(0,[z0,z768,z1,z2,z5,z6]),(0,[z76,z0,z1,z2,z3,z381]),(0,[z76,z0,z1,z2,z3,z758])],[(0,[z42,z168,z1,z2,z5,z40]),(0,[z365,z28,z1,z2,z5,z6]),(0,[z0,z80,z91,z3,z5,z6])],[(0,[z0,z1,z769,z3,z5,z6]),(0,[z0,z1,z2,z5,z6,z75]),(1,[z0,z2,z3,z5,z770])],[(0,[z0,z1,z2,z69,z5,z6]),(1,[z748,z2,z3,z5,z6]),(0,[z42,z688,z1,z2,z5,z6]),(0,[z0,z1,z771,z3,z5,z6]),(0,[z42,z1,z2,z772,z5,z6]),(0,[z159,z0,z1,z3,z227,z6]),(0,[z0,z1,z3,z5,z102,z6]),(0,[z0,z1,z2,z5,z707,z343])],[(0,[z0,z1,z2,z3,z773,z6]),(0,[z0,z9,z3,z357,z5,z6]),(0,[z0,z1,z774,z3,z5,z6]),(0,[z0,z1,z92,z3,z5,z73]),(0,[z0,z1,z92,z3,z227,z73]),(0,[z775,z0,z1,z3,z5,z6])],[(0,[z0,z1,z239,z416,z5,z6]),(0,[z776,z1,z2,z3,z5,z6])]],
   [[(0,[z1,z2,z3,z14,z732,z6]),(0,[z168,z1,z2,z3,z5,z40]),(0,[z0,z1,z2,z3,z5,z777]),(0,[z0,z1,z778,z3,z5,z6]),(0,[z0,z1,z2,z3,z235,z6])],[(0,[z0,z1,z779,z3,z5,z6]),(0,[z0,z1,z780,z3,z5,z6]),(0,[z0,z1,z3,z5,z73,z510]),(0,[z0,z1,z376,z3,z77,z5]),(0,[z0,z1,z2,z3,z5,z781]),(0,[z0,z1,z2,z3,z782,z6]),(0,[z0,z1,z92,z3,z5,z190])],[(0,[z1,z89,z722,z3,z5,z6]),(0,[z42,z0,z783,z2,z5,z6]),(0,[z0,z2,z542,z114,z5,z6]),(0,[z0,z2,z3,z170,z5,z6]),(0,[z0,z2,z170,z94,z5,z6])],[(0,[z0,z784,z1,z3,z5,z6])],[(0,[z0,z547,z91,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z785])],[(0,[z0,z786,z1,z3,z5,z6]),(0,[z787,z0,z1,z2,z5,z6])],[(0,[z0,z1,z2,z3,z788,z6]),(0,[z0,z1,z2,z3,z5,z789]),(0,[z790,z0,z1,z2,z3,z5]),(0,[z0,z1,z791,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z792]),(0,[z0,z1,z793,z3,z5,z6]),(0,[z0,z1,z3,z794,z5,z6])],[(0,[z0,z1,z795,z3,z5,z6]),(0,[z0,z796,z1,z2,z5,z6]),(0,[z0,z1,z3,z50,z190,z6])]],
   [[(0,[z0,z3,z328,z5,z6,z27]),(0,[z168,z2,z3,z5,z180,z40]),(0,[z0,z16,z2,z3,z17,z6]),(0,[z0,z1,z2,z36,z5,z707])],[(0,[z0,z1,z797,z3,z5,z6]),(0,[z0,z1,z798,z3,z5,z6]),(0,[z0,z45,z46,z116,z5,z6]),(0,[z0,z2,z3,z5,z260,z770]),(0,[z0,z1,z2,z3,z556,z33]),(0,[z0,z1,z2,z3,z235,z27]),(0,[z0,z1,z2,z799,z5,z6])],[(0,[z659,z0,z3,z46,z5,z6]),(0,[z0,z1,z2,z800,z5,z6]),(0,[z28,z1,z2,z5,z6,z251]),(0,[z0,z2,z3,z801,z5,z6]),(0,[z0,z1,z2,z36,z5,z67]),(0,[z0,z1,z802,z3,z5,z6])],[(0,[z0,z748,z2,z3,z5,z6]),(0,[z803,z0,z1,z2,z3,z6]),(0,[z804,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z90,z104,z6]),(0,[z0,z2,z3,z5,z6,z805]),(0,[z0,z1,z269,z3,z5,z6]),(0,[z0,z806,z2,z3,z5,z6]),(0,[z0,z1,z807,z3,z5,z6])],[(0,[z0,z1,z4,z69,z5,z6]),(0,[z0,z1,z551,z3,z5,z73])],[(0,[z0,z808,z2,z3,z5,z6]),(0,[z0,z3,z46,z116,z5,z6]),(0,[z0,z141,z2,z114,z5,z6]),(0,[z809,z0,z1,z2,z5,z6])],[(0,[z88,z1,z722,z3,z5,z6]),(0,[z0,z194,z2,z328,z5,z6])],[(0,[z28,z0,z1,z797,z5,z6]),(0,[z28,z0,z16,z2,z17,z6]),(0,[z28,z0,z1,z86,z5,z6]),(0,[z28,z1,z2,z5,z267,z6])]],
   [[(0,[z0,z1,z52,z69,z5,z6]),(0,[z72,z1,z81,z3,z5,z6]),(0,[z0,z1,z2,z5,z810,z6]),(0,[z1,z2,z3,z772,z5,z6]),(0,[z0,z1,z2,z811,z5,z6]),(0,[z26,z0,z1,z3,z5,z316])],[(0,[z0,z1,z3,z160,z626,z6]),(0,[z331,z0,z172,z2,z5,z6]),(0,[z812,z0,z1,z2,z5,z6]),(1,[z0,z1,z2,z726,z6])],[(0,[z0,z1,z813,z3,z5,z6]),(0,[z42,z0,z814,z2,z5,z6]),(0,[z42,z0,z1,z2,z5,z792]),(0,[z168,z558,z2,z3,z5,z40]),(0,[z815,z1,z2,z3,z5,z6])],[(0,[z0,z816,z1,z2,z5,z6]),(0,[z0,z9,z660,z2,z5,z6]),(0,[z0,z1,z817,z3,z5,z6]),(0,[z0,z1,z2,z36,z5,z504])],[(0,[z0,z1,z2,z5,z818,z6]),(0,[z0,z1,z2,z290,z5,z6]),(0,[z0,z1,z2,z5,z67,z111]),(0,[z123,z70,z0,z1,z3,z6]),(1,[z0,z1,z3,z819,z6]),(0,[z0,z1,z3,z256,z5,z27]),(0,[z0,z1,z820,z3,z5,z6])],[(0,[z441,z28,z1,z2,z5,z6]),(0,[z0,z1,z2,z821,z5,z6]),(0,[z822,z0,z1,z2,z5,z6])],[(0,[z0,z1,z2,z823,z5,z6]),(0,[z0,z582,z3,z46,z5,z6]),(0,[z253,z0,z1,z8,z5,z6]),(0,[z0,z824,z2,z3,z5,z6])],[(0,[z0,z1,z92,z3,z235,z73])]],
   [[(0,[z0,z825,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z93]),(0,[z238,z0,z2,z3,z43,z6]),(0,[z0,z1,z826,z3,z5,z6]),(0,[z827,z0,z1,z2,z5,z6])],[(0,[z0,z1,z828,z2,z5,z6]),(0,[z0,z1,z92,z3,z5,z464]),(0,[z42,z0,z1,z92,z5,z73]),(0,[z0,z1,z2,z3,z5,z829]),(0,[z0,z744,z3,z46,z5,z6]),(0,[z0,z80,z744,z3,z5,z6]),(0,[z0,z289,z91,z3,z5,z6]),(0,[z76,z0,z1,z2,z3,z447])],[(0,[z0,z783,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z732,z6])],[(0,[z0,z1,z2,z3,z5,z830]),(0,[z0,z831,z1,z2,z5,z6]),(0,[z0,z1,z91,z116,z5,z6])],[(0,[z0,z1,z2,z832,z5,z6]),(0,[z0,z1,z2,z3,z6,z833]),(0,[z0,z1,z2,z3,z5,z834]),(0,[z835,z0,z1,z3,z5,z6]),(0,[z0,z315,z2,z3,z5,z6]),(0,[z836,z0,z1,z2,z5,z6]),(0,[z228,z0,z1,z2,z5,z707]),(0,[z76,z0,z1,z2,z3,z150])],[(0,[z0,z1,z837,z2,z5,z6]),(0,[z0,z838,z1,z3,z5,z6]),(0,[z0,z1,z2,z839,z5,z6])],[(0,[z88,z1,z3,z5,z6,z191]),(0,[z238,z28,z0,z2,z43,z6]),(0,[z0,z1,z840,z3,z5,z6])],[(0,[z0,z841,z2,z3,z5,z6]),(0,[z28,z0,z1,z842,z5,z6])]],
   [[(0,[z0,z1,z2,z843,z5,z6]),(0,[z0,z1,z844,z2,z5,z6])],[(0,[z845,z0,z1,z2,z3,z6]),(0,[z0,z846,z1,z2,z5,z6]),(0,[z0,z1,z2,z273,z119,z6]),(0,[z0,z1,z2,z847,z5,z6]),(0,[z0,z1,z2,z5,z6,z848])],[(0,[z0,z849,z2,z3,z5,z6]),(1,[z1,z2,z772,z5,z6]),(0,[z0,z3,z357,z114,z5,z6]),(0,[z0,z1,z2,z850,z5,z6]),(0,[z0,z1,z2,z5,z726,z6])],[(0,[z0,z1,z851,z3,z5,z6]),(0,[z0,z1,z852,z3,z5,z6]),(0,[z72,z1,z223,z3,z5,z6]),(0,[z0,z1,z2,z853,z5,z6]),(0,[z0,z1,z854,z3,z5,z6]),(0,[z0,z1,z2,z5,z855,z6])],[(0,[z42,z0,z1,z2,z5,z93]),(0,[z0,z1,z856,z3,z5,z6])],[(0,[z0,z857,z1,z2,z5,z6]),(0,[z88,z1,z3,z5,z212,z6]),(0,[z0,z1,z89,z3,z5,z316]),(0,[z42,z517,z1,z2,z5,z6]),(0,[z158,z28,z0,z1,z2,z5]),(0,[z0,z1,z858,z3,z5,z6]),(0,[z0,z1,z2,z859,z5,z6]),(0,[z0,z1,z3,z77,z5,z32])],[(0,[z0,z1,z2,z3,z5,z860]),(0,[z0,z1,z2,z3,z861,z6]),(0,[z0,z862,z2,z3,z5,z6])],[(0,[z863,z0,z1,z2,z5,z6]),(0,[z864,z0,z1,z2,z5,z6])]],
   [[(0,[z301,z0,z1,z3,z50,z6]),(0,[z126,z678,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z865,z6])],[(0,[z0,z1,z2,z354,z5,z6]),(0,[z26,z0,z1,z3,z227,z6]),(0,[z0,z1,z2,z3,z77,z758])],[(0,[z88,z89,z3,z328,z5,z6]),(0,[z28,z0,z1,z2,z5,z316]),(0,[z28,z0,z2,z170,z5,z6]),(0,[z0,z1,z2,z866,z5,z6]),(0,[z0,z1,z335,z216,z5,z6]),(0,[z0,z1,z488,z216,z5,z6]),(0,[z0,z1,z2,z90,z726,z6])],[(0,[z0,z867,z2,z3,z5,z6]),(0,[z0,z1,z2,z5,z6,z868]),(0,[z42,z657,z1,z2,z5,z6]),(0,[z42,z238,z0,z2,z43,z6]),(0,[z28,z0,z1,z840,z5,z6]),(0,[z123,z0,z1,z2,z6,z75]),(0,[z0,z1,z2,z869,z5,z6])],[(0,[z0,z1,z2,z870,z5,z6]),(0,[z0,z1,z2,z5,z871,z6]),(0,[z0,z121,z2,z187,z5,z6]),(0,[z0,z1,z2,z3,z872,z6])],[(0,[z0,z1,z2,z873,z5,z6]),(0,[z42,z444,z1,z2,z5,z6]),(0,[z0,z874,z1,z2,z5,z6]),(0,[z0,z796,z1,z94,z5,z6])],[(0,[z42,z0,z862,z2,z5,z6]),(0,[z42,z0,z80,z91,z5,z6]),(0,[z28,z0,z1,z875,z5,z6]),(0,[z0,z1,z2,z3,z5,z876]),(0,[z414,z308,z0,z2,z5,z6]),(0,[z0,z1,z2,z877,z5,z6])],[(0,[z0,z2,z3,z878,z5,z6]),(0,[z42,z0,z1,z5,z6,z18]),(0,[z0,z1,z2,z879,z5,z6]),(0,[z880,z0,z1,z3,z5,z6]),(0,[z0,z881,z1,z2,z5,z6])]],
   [[(0,[z0,z1,z882,z3,z5,z6]),(0,[z146,z28,z1,z2,z5,z6]),(0,[z0,z883,z2,z3,z5,z6]),(0,[z158,z364,z0,z1,z3,z5]),(0,[z0,z1,z542,z94,z5,z6]),(0,[z0,z1,z3,z357,z5,z6]),(0,[z0,z1,z145,z3,z593,z6])],[(0,[z42,z0,z1,z4,z5,z6]),(0,[z0,z1,z884,z3,z5,z6]),(0,[z0,z1,z2,z5,z254,z6]),(0,[z61,z1,z2,z3,z5,z661])],[(0,[z885,z0,z1,z2,z5,z6]),(0,[z28,z0,z113,z2,z5,z260]),(0,[z0,z1,z2,z116,z5,z6]),(0,[z76,z0,z1,z3,z160,z27]),(0,[z26,z0,z1,z3,z5,z27]),(0,[z886,z0,z1,z2,z5,z6])],[(0,[z42,z0,z1,z2,z714,z6]),(0,[z42,z26,z0,z1,z5,z27]),(0,[z0,z49,z1,z78,z5,z6]),(0,[z0,z1,z2,z3,z5,z887]),(0,[z0,z656,z3,z46,z5,z6])],[(0,[z0,z1,z2,z5,z888,z6]),(0,[z135,z0,z335,z3,z5,z6]),(0,[z0,z1,z81,z3,z5,z316]),(0,[z0,z2,z5,z6,z75,z180]),(0,[z0,z2,z744,z3,z5,z6])],[(0,[z0,z1,z2,z889,z5,z6]),(0,[z0,z1,z2,z187,z5,z6]),(0,[z0,z1,z2,z3,z890,z6]),(0,[z42,z0,z1,z5,z6,z32]),(0,[z0,z891,z2,z3,z5,z6])],[(0,[z42,z0,z1,z2,z5,z6]),(0,[z28,z135,z51,z2,z5,z6]),(0,[z28,z0,z1,z5,z387,z6]),(0,[z123,z0,z2,z3,z6,z180]),(0,[z0,z10,z2,z114,z5,z6]),(0,[z0,z1,z892,z3,z5,z6]),(0,[z0,z3,z170,z94,z5,z6])],[(0,[z28,z0,z1,z488,z5,z6]),(0,[z624,z0,z1,z2,z119,z6]),(0,[z0,z662,z35,z2,z5,z6])]],
   [[(0,[z42,z0,z1,z197,z5,z6]),(0,[z28,z1,z2,z144,z5,z6]),(0,[z0,z1,z893,z3,z5,z6]),(0,[z70,z0,z1,z3,z6,z275]),(0,[z0,z384,z91,z3,z5,z6]),(0,[z0,z1,z145,z3,z160,z316]),(0,[z0,z1,z145,z3,z256,z6]),(0,[z0,z1,z2,z894,z5,z6])],[(0,[z0,z1,z188,z3,z5,z6]),(0,[z0,z895,z2,z3,z5,z6])],[(0,[z896,z0,z1,z2,z3,z5]),(0,[z0,z1,z156,z3,z5,z73])],[(0,[z28,z0,z1,z188,z5,z6]),(0,[z0,z1,z897,z3,z5,z6]),(0,[z0,z898,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z899,z6]),(0,[z126,z158,z0,z1,z2,z3]),(0,[z900,z0,z1,z2,z5,z6])],[(0,[z0,z1,z52,z3,z5,z6]),(0,[z0,z1,z197,z3,z5,z6]),(0,[z901,z0,z1,z2,z5,z6]),(0,[z0,z1,z902,z3,z5,z6])],[(0,[z0,z1,z2,z903,z5,z6]),(0,[z0,z1,z89,z3,z227,z6]),(0,[z76,z0,z1,z2,z3,z524]),(0,[z1,z2,z3,z5,z777,z40]),(0,[z0,z400,z3,z46,z5,z6]),(0,[z0,z904,z2,z3,z5,z6]),(0,[z0,z1,z86,z3,z77,z33])],[(0,[z0,z905,z1,z3,z5,z6]),(0,[z364,z28,z0,z1,z5,z6]),(0,[z308,z0,z1,z5,z387,z6]),(0,[z0,z1,z906,z3,z5,z6]),(0,[z0,z1,z2,z907,z5,z6])]],
   [[(0,[z0,z1,z908,z3,z5,z6]),(0,[z28,z0,z1,z2,z5,z566]),(0,[z126,z1,z3,z387,z189,z6]),(0,[z0,z1,z47,z3,z5,z6]),(0,[z0,z1,z2,z909,z5,z6]),(0,[z0,z400,z2,z114,z5,z6]),(0,[z0,z1,z145,z3,z819,z6])],[(0,[z0,z1,z2,z3,z5,z910]),(0,[z0,z1,z2,z3,z5,z911])],[(0,[z362,z0,z1,z2,z5,z111]),(0,[z0,z1,z2,z416,z5,z6])],[(0,[z28,z0,z1,z2,z5,z6]),(0,[z99,z0,z2,z3,z5,z690]),(0,[z28,z0,z1,z2,z227,z6]),(0,[z912,z0,z1,z2,z5,z6])],[(0,[z42,z0,z867,z2,z5,z6]),(0,[z364,z0,z1,z5,z336,z6]),(0,[z913,z0,z1,z2,z5,z6]),(0,[z0,z1,z539,z94,z5,z6]),(0,[z0,z1,z35,z357,z5,z6])],[(0,[z126,z28,z1,z2,z189,z6]),(0,[z0,z2,z3,z914,z5,z6]),(0,[z99,z0,z2,z399,z5,z38]),(0,[z0,z2,z3,z5,z6,z915])],[(0,[z414,z0,z3,z5,z387,z6]),(0,[z0,z1,z2,z916,z5,z6]),(1,[z0,z723,z2,z5,z6]),(0,[z0,z1,z917,z3,z5,z6])],[(0,[z0,z1,z918,z2,z5,z6]),(0,[z0,z1,z2,z919,z5,z6]),(0,[z920,z0,z1,z2,z5,z6])]],
   [[(0,[z0,z1,z2,z921,z5,z6]),(0,[z29,z1,z2,z13,z14,z6]),(0,[z99,z0,z335,z3,z5,z38]),(0,[z99,z0,z488,z3,z5,z38])],[(0,[z72,z28,z1,z81,z5,z6]),(0,[z42,z0,z121,z2,z5,z6]),(0,[z0,z1,z3,z5,z6,z922])],[(0,[z0,z1,z120,z2,z5,z6]),(0,[z0,z1,z3,z923,z5,z6]),(0,[z0,z1,z2,z3,z5,z924])],[(0,[z0,z1,z925,z3,z5,z6]),(0,[z0,z926,z1,z2,z5,z6]),(0,[z0,z361,z2,z114,z5,z6]),(0,[z0,z2,z3,z927,z5,z6]),(0,[z118,z0,z1,z2,z726,z6]),(0,[z76,z0,z1,z2,z3,z553])],[(0,[z0,z1,z2,z3,z5,z928]),(0,[z72,z327,z1,z81,z5,z6]),(0,[z308,z0,z1,z2,z5,z6]),(0,[z42,z0,z315,z2,z5,z6]),(0,[z0,z1,z2,z929,z5,z6]),(0,[z0,z10,z47,z114,z5,z6]),(0,[z0,z1,z2,z3,z930,z6]),(0,[z0,z1,z2,z3,z77,z33])],[(0,[z0,z1,z81,z3,z227,z6]),(0,[z42,z0,z1,z269,z5,z6]),(0,[z28,z1,z2,z772,z5,z6]),(1,[z0,z744,z3,z5,z6]),(0,[z0,z1,z269,z354,z5,z6]),(0,[z0,z1,z931,z2,z5,z6]),(0,[z76,z0,z1,z3,z102,z6])],[(0,[z28,z1,z2,z428,z5,z6]),(0,[z0,z1,z2,z932,z5,z6]),(0,[z0,z1,z2,z933,z5,z6]),(0,[z0,z1,z934,z3,z5,z6]),(1,[z0,z2,z3,z746,z6]),(0,[z0,z1,z145,z3,z160,z566]),(0,[z0,z1,z3,z5,z415,z27]),(0,[z0,z1,z156,z3,z77,z33])],[(0,[z42,z0,z1,z2,z235,z6]),(0,[z0,z1,z2,z3,z6,z275]),(0,[z0,z1,z935,z2,z5,z6]),(0,[z0,z195,z264,z1,z5,z6]),(0,[z0,z366,z2,z114,z5,z6]),(0,[z21,z0,z1,z3,z50,z6])]],
   [[(0,[z0,z1,z2,z936,z5,z6]),(0,[z0,z937,z2,z3,z5,z6]),(0,[z42,z0,z1,z793,z5,z6]),(0,[z544,z0,z1,z2,z5,z597]),(0,[z28,z0,z1,z938,z5,z6]),(0,[z414,z0,z2,z5,z336,z6]),(0,[z0,z1,z46,z116,z5,z6])],[(0,[z272,z0,z1,z432,z5,z6]),(0,[z939,z0,z1,z2,z3,z6]),(0,[z0,z195,z796,z1,z5,z6]),(0,[z0,z1,z2,z3,z235,z73])],[(0,[z0,z1,z2,z5,z6,z940]),(0,[z123,z0,z1,z3,z6,z18]),(0,[z0,z1,z2,z941,z5,z6]),(0,[z0,z1,z2,z942,z5,z6])],[(0,[z0,z1,z3,z943,z5,z6]),(0,[z0,z1,z2,z5,z944,z6]),(0,[z0,z49,z2,z170,z5,z6]),(0,[z0,z1,z2,z128,z199,z6])],[(0,[z135,z51,z3,z4,z5,z6]),(0,[z72,z475,z1,z3,z5,z6]),(0,[z147,z0,z1,z2,z5,z219]),(0,[z0,z945,z2,z3,z5,z6])],[(0,[z0,z1,z3,z5,z6,z946]),(0,[z0,z947,z1,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z948]),(0,[z42,z0,z2,z5,z6,z180]),(0,[z0,z949,z1,z2,z5,z6]),(0,[z168,z1,z197,z3,z5,z40]),(0,[z0,z1,z3,z5,z950,z6])],[(0,[z0,z1,z951,z3,z5,z6]),(0,[z76,z28,z0,z1,z2,z150]),(0,[z123,z61,z0,z1,z2,z3]),(0,[z0,z1,z3,z5,z952,z6])]],
   [[(0,[z42,z684,z1,z2,z5,z6]),(0,[z42,z0,z1,z2,z77,z33]),(0,[z0,z1,z164,z492,z5,z6]),(0,[z168,z1,z2,z5,z75,z40])],[(0,[z0,z1,z2,z953,z5,z6]),(0,[z42,z476,z1,z2,z5,z6]),(0,[z0,z2,z3,z5,z6,z954]),(0,[z1,z2,z3,z5,z6,z777]),(0,[z70,z526,z0,z1,z5,z6]),(0,[z0,z1,z2,z955,z5,z6])],[(0,[z0,z956,z1,z2,z5,z6]),(0,[z42,z0,z1,z376,z5,z6]),(0,[z1,z2,z3,z732,z189,z6]),(0,[z158,z308,z0,z1,z2,z5]),(0,[z0,z1,z957,z3,z5,z6]),(0,[z0,z796,z1,z164,z5,z6])],[(0,[z0,z1,z958,z3,z5,z6]),(0,[z0,z1,z2,z5,z6,z959]),(0,[z42,z0,z1,z2,z6,z275]),(0,[z0,z9,z172,z2,z5,z6]),(0,[z0,z1,z2,z5,z6,z960]),(0,[z0,z1,z961,z2,z5,z6]),(0,[z0,z1,z446,z94,z5,z6])],[(0,[z962,z0,z1,z2,z5,z6]),(0,[z0,z723,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z963,z6])],[(0,[z0,z1,z453,z3,z5,z6]),(0,[z0,z2,z328,z187,z5,z6]),(0,[z1,z2,z772,z74,z5,z6]),(0,[z0,z80,z2,z116,z5,z6]),(0,[z0,z1,z2,z5,z964,z6]),(0,[z0,z1,z2,z965,z5,z6]),(0,[z0,z1,z2,z5,z6,z966])],[(0,[z238,z0,z2,z3,z505,z6]),(0,[z98,z0,z335,z3,z5,z6]),(0,[z42,z655,z1,z2,z5,z6]),(0,[z404,z0,z1,z2,z425,z6]),(0,[z28,z0,z1,z769,z5,z6]),(0,[z0,z1,z2,z967,z5,z6])],[(0,[z42,z1,z243,z2,z5,z6]),(0,[z0,z91,z744,z3,z5,z6]),(0,[z0,z1,z2,z5,z6,z968])]],
   [[(0,[z98,z42,z136,z2,z5,z6]),(0,[z98,z333,z2,z3,z5,z6]),(0,[z29,z1,z2,z3,z14,z6]),(0,[z0,z1,z969,z3,z5,z6]),(0,[z0,z1,z2,z3,z33,z758])],[(0,[z42,z630,z1,z2,z5,z6]),(0,[z158,z0,z1,z2,z5,z336])],[(0,[z0,z1,z2,z970,z5,z6]),(0,[z0,z1,z2,z971,z5,z6]),(0,[z0,z972,z2,z3,z5,z6]),(0,[z42,z0,z1,z2,z5,z948]),(0,[z0,z1,z2,z973,z5,z6]),(0,[z0,z1,z3,z5,z73,z911]),(0,[z442,z0,z1,z2,z119,z6])],[(0,[z0,z1,z143,z2,z5,z6]),(0,[z0,z2,z3,z5,z260,z418]),(0,[z0,z92,z3,z328,z5,z6]),(0,[z0,z974,z2,z3,z5,z6]),(0,[z76,z0,z1,z376,z3,z5]),(0,[z0,z315,z164,z94,z5,z6])],[(0,[z0,z1,z2,z975,z5,z6]),(0,[z0,z1,z2,z5,z976,z6]),(0,[z72,z571,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z977,z6]),(0,[z978,z0,z1,z2,z5,z6]),(0,[z28,z0,z2,z979,z5,z6]),(0,[z29,z1,z2,z3,z6,z359]),(0,[z0,z1,z3,z6,z18,z275]),(0,[z0,z45,z744,z3,z5,z6]),(0,[z0,z1,z2,z399,z5,z6])],[(0,[z250,z28,z1,z2,z5,z6]),(0,[z158,z0,z1,z3,z5,z387]),(0,[z0,z1,z357,z114,z5,z6])],[(0,[z42,z0,z1,z239,z5,z6]),(0,[z42,z0,z1,z5,z102,z6]),(0,[z0,z1,z2,z980,z5,z6]),(0,[z29,z1,z2,z14,z254,z6]),(0,[z0,z1,z269,z416,z5,z6]),(0,[z0,z981,z1,z2,z5,z6]),(0,[z0,z1,z2,z5,z982,z6])],[(0,[z0,z983,z2,z3,z5,z6]),(0,[z28,z0,z1,z376,z5,z6]),(0,[z0,z1,z2,z984,z5,z6]),(0,[z0,z1,z488,z3,z5,z6]),(0,[z0,z1,z335,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z985]),(0,[z0,z1,z986,z3,z5,z6]),(0,[z0,z164,z170,z94,z5,z6]),(0,[z0,z1,z2,z3,z5,z707])]],
   [[(0,[z42,z0,z1,z52,z5,z6]),(0,[z0,z2,z3,z987,z5,z6]),(0,[z988,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z989,z6]),(0,[z0,z1,z990,z3,z5,z6])],[(0,[z98,z136,z2,z3,z5,z6]),(0,[z42,z0,z45,z46,z5,z6]),(0,[z0,z1,z2,z36,z5,z37]),(0,[z42,z291,z1,z2,z5,z6]),(0,[z28,z0,z1,z92,z5,z73]),(0,[z126,z1,z2,z3,z189,z6]),(0,[z0,z1,z991,z2,z5,z6]),(0,[z992,z1,z2,z3,z5,z6]),(0,[z21,z0,z1,z3,z5,z27])],[(0,[z0,z1,z2,z3,z993,z6]),(0,[z61,z28,z1,z2,z5,z62]),(0,[z0,z1,z994,z3,z5,z6]),(0,[z0,z1,z2,z3,z819,z6]),(0,[z995,z0,z1,z2,z5,z6])],[(0,[z135,z748,z2,z3,z5,z6]),(0,[z70,z28,z0,z1,z5,z6]),(0,[z0,z1,z3,z5,z387,z93]),(0,[z0,z665,z2,z114,z5,z6]),(0,[z0,z1,z3,z77,z102,z33])],[(0,[z0,z1,z2,z3,z996,z6]),(0,[z0,z1,z2,z997,z5,z6]),(0,[z0,z814,z2,z3,z5,z6]),(0,[z0,z9,z35,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z998]),(0,[z0,z1,z3,z819,z50,z6]),(0,[z999,z0,z1,z2,z5,z6]),(0,[z0,z1,z1000,z3,z5,z6])],[],[(0,[z1001,z0,z1,z2,z5,z6])],[(0,[z0,z1,z2,z3,z5,z1002]),(0,[z299,z0,z1,z2,z104,z6]),(0,[z1003,z0,z1,z2,z5,z6])]],
   [[(0,[z0,z1,z2,z5,z1004,z6]),(0,[z0,z2,z3,z17,z218,z6]),(0,[z42,z0,z1,z335,z5,z6]),(0,[z42,z705,z1,z2,z5,z6]),(0,[z0,z1,z432,z94,z5,z6]),(0,[z28,z1,z2,z5,z6,z503]),(0,[z0,z1,z3,z5,z1005,z6])],[(0,[z135,z0,z239,z3,z5,z6]),(0,[z0,z1,z3,z5,z1006,z6])],[(0,[z0,z1,z1007,z2,z5,z6]),(0,[z42,z558,z0,z2,z5,z6]),(0,[z0,z9,z723,z2,z5,z6]),(0,[z0,z35,z723,z2,z5,z6])],[(0,[z135,z51,z2,z3,z5,z6]),(0,[z0,z1,z2,z772,z5,z6]),(0,[z0,z413,z49,z1,z5,z6])],[(0,[z0,z2,z3,z5,z1008,z6]),(0,[z208,z0,z1,z78,z5,z6]),(0,[z28,z0,z1,z2,z5,z93]),(0,[z0,z1,z2,z1009,z5,z6]),(0,[z0,z1,z91,z3,z5,z316]),(0,[z0,z1,z1010,z3,z5,z6]),(0,[z99,z0,z2,z3,z5,z770]),(1,[z0,z796,z1,z5,z6])],[(0,[z0,z1,z1011,z3,z5,z6]),(0,[z0,z1012,z2,z3,z5,z6]),(0,[z0,z1,z2,z5,z1013,z6]),(0,[z0,z1,z3,z875,z5,z6]),(0,[z0,z1,z2,z5,z336,z93])],[(0,[z0,z137,z1,z2,z5,z6]),(0,[z0,z1,z5,z336,z387,z6]),(0,[z0,z1,z2,z1014,z5,z6]),(0,[z0,z1,z3,z160,z819,z6])],[(0,[z0,z1,z2,z1015,z5,z6]),(0,[z0,z421,z3,z46,z5,z6]),(0,[z0,z1,z3,z1016,z5,z6])]],
   [[(0,[z0,z1,z2,z3,z6,z1017]),(0,[z42,z0,z1,z145,z160,z6]),(0,[z42,z1,z266,z2,z5,z6]),(0,[z0,z1,z1018,z3,z5,z6]),(0,[z0,z1019,z1,z2,z5,z6]),(0,[z0,z2,z3,z5,z6,z770]),(0,[z0,z1,z1020,z2,z5,z6]),(0,[z339,z0,z1,z2,z5,z343])],[(0,[z42,z1,z2,z5,z6,z11]),(0,[z0,z1,z170,z94,z5,z6])],[(0,[z0,z1,z2,z1021,z5,z6]),(0,[z0,z1,z376,z3,z5,z6]),(0,[z0,z1,z842,z3,z5,z6]),(0,[z126,z308,z1,z2,z189,z6]),(0,[z558,z526,z0,z2,z5,z6]),(0,[z0,z1,z2,z1022,z5,z6]),(0,[z0,z2,z3,z17,z746,z6]),(0,[z0,z1,z3,z5,z1023,z6]),(0,[z0,z1,z2,z5,z67,z707])],[(0,[z98,z25,z2,z3,z5,z6]),(0,[z123,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z1024,z6]),(0,[z0,z10,z357,z114,z5,z6]),(0,[z0,z2,z3,z5,z1025,z6]),(0,[z1026,z0,z1,z2,z5,z6])],[(0,[z42,z364,z0,z1,z5,z6]),(0,[z168,z1,z2,z3,z275,z40]),(0,[z0,z1,z5,z6,z75,z18]),(0,[z0,z1,z2,z3,z5,z1027])],[(0,[z0,z1,z3,z5,z387,z6]),(0,[z0,z1028,z2,z3,z5,z6]),(0,[z28,z0,z1,z335,z5,z6]),(0,[z308,z0,z1,z2,z5,z93]),(0,[z238,z0,z2,z3,z746,z6]),(0,[z0,z1,z2,z344,z5,z6])],[(0,[z0,z2,z3,z5,z6,z180]),(0,[z0,z1029,z2,z3,z5,z6]),(0,[z28,z0,z80,z91,z5,z6])],[(0,[z28,z0,z1,z5,z6,z18]),(0,[z0,z2,z3,z979,z5,z6]),(0,[z238,z0,z269,z3,z43,z6]),(0,[z0,z1,z3,z5,z6,z1030]),(0,[z76,z0,z1,z2,z344,z150])]],
   [[(0,[z0,z1,z2,z3,z5,z1031]),(0,[z0,z796,z1,z3,z5,z6]),(0,[z159,z0,z1,z3,z819,z6]),(0,[z1032,z0,z1,z2,z5,z6])],[(0,[z28,z0,z1,z4,z5,z6]),(0,[z42,z410,z1,z2,z5,z6]),(0,[z0,z1,z2,z5,z6,z1033]),(0,[z0,z2,z3,z746,z43,z6]),(0,[z0,z1,z2,z3,z5,z1034])],[(0,[z42,z0,z1,z2,z5,z887])],[(0,[z0,z1,z2,z3,z1035,z5]),(0,[z0,z1,z2,z3,z6,z1036]),(0,[z0,z1,z3,z1037,z5,z6]),(0,[z42,z0,z2,z5,z319,z6]),(0,[z0,z1,z3,z5,z6,z1038]),(0,[z26,z0,z1,z3,z5,z911])],[(0,[z42,z0,z2,z328,z5,z6]),(0,[z42,z0,z1,z2,z890,z6]),(0,[z0,z1,z2,z162,z5,z6])],[(0,[z0,z1,z1039,z3,z5,z6]),(0,[z430,z0,z236,z2,z5,z6]),(0,[z28,z0,z1,z5,z6,z32]),(0,[z0,z1040,z2,z3,z5,z6])],[(0,[z0,z1,z1041,z3,z5,z6]),(0,[z135,z51,z52,z3,z5,z6]),(0,[z42,z500,z1,z2,z5,z6]),(0,[z0,z1,z2,z128,z425,z6]),(0,[z28,z1,z2,z411,z5,z6]),(0,[z1042,z0,z1,z2,z5,z6])],[(0,[z0,z1,z2,z5,z336,z6]),(0,[z0,z1,z2,z5,z6,z451]),(0,[z159,z28,z0,z1,z50,z6]),(0,[z0,z1043,z2,z3,z5,z6])]],
   [[(0,[z0,z1,z1044,z2,z5,z6]),(0,[z28,z0,z1,z197,z5,z6]),(0,[z0,z1,z2,z1045,z5,z6]),(0,[z0,z1,z2,z1046,z5,z6])],[(0,[z1,z748,z2,z3,z5,z6]),(0,[z135,z51,z2,z69,z5,z6]),(0,[z28,z241,z1,z2,z5,z6]),(0,[z0,z1,z2,z726,z119,z6])],[(0,[z0,z1,z52,z143,z5,z6]),(0,[z0,z2,z3,z5,z6,z1047]),(0,[z29,z1,z2,z3,z732,z6]),(0,[z558,z70,z0,z3,z5,z6]),(0,[z0,z1,z1048,z3,z5,z6])],[(0,[z42,z0,z1,z2,z899,z6]),(0,[z158,z414,z0,z2,z3,z5]),(0,[z0,z1049,z1,z2,z5,z6]),(0,[z99,z0,z2,z216,z5,z38]),(0,[z0,z1,z2,z3,z5,z316])],[(0,[z375,z0,z1,z2,z528,z6]),(0,[z42,z70,z0,z1,z5,z6]),(0,[z558,z28,z0,z2,z5,z6]),(0,[z1,z2,z144,z772,z5,z6]),(0,[z126,z1,z2,z3,z93,z189])],[(0,[z0,z1,z938,z3,z5,z6]),(0,[z0,z1,z2,z1050,z5,z6]),(0,[z42,z0,z1,z757,z5,z6]),(0,[z0,z1,z156,z3,z5,z316])],[(0,[z0,z1,z2,z3,z1051,z6]),(0,[z42,z0,z1,z453,z5,z6]),(0,[z0,z10,z236,z2,z5,z6]),(0,[z126,z1,z2,z336,z189,z6])],[(0,[z135,z2,z3,z5,z6,z148]),(0,[z515,z1,z81,z3,z5,z6]),(0,[z0,z1,z145,z3,z282,z6]),(0,[z42,z550,z1,z2,z5,z6])]],
   [[(0,[z0,z1,z1052,z3,z5,z6]),(0,[z42,z28,z1,z2,z5,z6]),(0,[z42,z0,z1,z47,z5,z6])],[(0,[z0,z1,z2,z5,z6,z1053]),(0,[z168,z123,z1,z2,z3,z40]),(0,[z1054,z0,z1,z2,z5,z6]),(0,[z0,z1055,z2,z3,z5,z6])],[(0,[z0,z1,z1056,z3,z5,z6]),(0,[z0,z1,z2,z3,z708,z6]),(0,[z636,z0,z1,z3,z5,z27]),(0,[z76,z0,z1,z3,z50,z73]),(0,[z0,z1,z551,z3,z160,z6])],[(0,[z98,z137,z136,z2,z5,z6]),(0,[z135,z2,z3,z638,z5,z6]),(0,[z0,z1057,z2,z3,z5,z6]),(0,[z126,z1,z2,z3,z732,z6]),(0,[z0,z1,z1058,z3,z5,z6]),(0,[z168,z1,z376,z3,z5,z40]),(0,[z0,z1,z1059,z2,z5,z6]),(0,[z0,z1060,z2,z3,z5,z6])],[(0,[z42,z414,z0,z2,z5,z6]),(0,[z198,z0,z1,z2,z273,z6]),(0,[z0,z45,z3,z46,z5,z6]),(0,[z0,z1,z145,z3,z160,z6])],[(0,[z98,z748,z2,z3,z5,z6]),(0,[z135,z0,z3,z4,z5,z6]),(0,[z0,z1,z2,z3,z5,z713]),(0,[z0,z723,z2,z114,z5,z6])],[(0,[z0,z1,z2,z3,z1061,z6]),(0,[z0,z1,z2,z5,z6,z1062]),(0,[z72,z0,z3,z328,z5,z6]),(0,[z0,z1,z2,z3,z6,z1063]),(0,[z1064,z0,z1,z2,z5,z6]),(0,[z0,z518,z35,z2,z5,z6]),(0,[z1065,z0,z1,z2,z5,z6])],[(0,[z0,z1,z3,z5,z1066,z6]),(0,[z0,z1,z1067,z2,z5,z6]),(0,[z0,z1,z1068,z3,z5,z6]),(0,[z168,z678,z1,z2,z3,z5]),(0,[z0,z1,z3,z1069,z5,z6]),(0,[z0,z1,z3,z160,z5,z316])]],
   [[(0,[z0,z1,z2,z1070,z5,z6]),(0,[z42,z0,z1,z156,z5,z6]),(0,[z0,z1071,z1,z2,z5,z6]),(0,[z0,z1,z1072,z3,z5,z6]),(1,[z0,z1,z2,z5,z707])],[(0,[z0,z1,z1073,z3,z5,z6]),(0,[z28,z0,z121,z2,z5,z6]),(0,[z42,z0,z1,z357,z5,z6])],[(0,[z0,z1,z2,z5,z6,z1074]),(0,[z20,z0,z1,z2,z5,z343]),(0,[z0,z1075,z2,z3,z5,z6]),(0,[z228,z0,z1,z2,z5,z343]),(0,[z0,z1,z3,z102,z33,z6])],[(0,[z98,z0,z239,z3,z5,z6]),(0,[z28,z112,z1,z2,z5,z6]),(0,[z558,z0,z2,z5,z6,z75])],[(0,[z28,z0,z1,z854,z5,z6]),(0,[z28,z0,z315,z2,z5,z6]),(0,[z1076,z0,z1,z2,z5,z6])],[(0,[z98,z28,z136,z2,z5,z6]),(0,[z98,z185,z2,z3,z5,z6]),(0,[z28,z0,z1,z269,z5,z6]),(0,[z126,z414,z2,z3,z189,z6]),(0,[z168,z123,z0,z1,z2,z3]),(0,[z238,z0,z2,z354,z43,z6]),(0,[z0,z1,z2,z3,z5,z770]),(0,[z0,z1,z2,z3,z726,z6])],[(0,[z0,z1077,z1,z2,z5,z6]),(0,[z0,z2,z3,z6,z180,z275]),(0,[z0,z1,z2,z3,z5,z1078])],[(0,[z88,z121,z89,z3,z5,z6]),(0,[z0,z154,z35,z2,z5,z6]),(0,[z28,z0,z1,z2,z235,z6]),(0,[z0,z1,z1079,z3,z5,z6])]],
   [[(0,[z1080,z0,z1,z2,z3,z6]),(0,[z28,z1,z2,z5,z611,z6]),(0,[z106,z0,z1,z3,z50,z6])],[(0,[z0,z1,z143,z4,z5,z6]),(0,[z0,z1,z3,z227,z73,z6]),(0,[z0,z1081,z2,z3,z5,z6])],[(0,[z42,z0,z1,z2,z1061,z6]),(0,[z173,z0,z361,z2,z5,z6]),(0,[z0,z80,z110,z3,z5,z6]),(0,[z1082,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z758])],[(0,[z126,z158,z1,z2,z3,z189]),(0,[z0,z1,z1083,z3,z5,z6]),(0,[z0,z1,z1084,z3,z5,z6])],[(0,[z0,z1,z2,z1085,z5,z6]),(0,[z364,z0,z1,z3,z5,z6]),(0,[z414,z364,z0,z3,z5,z6]),(0,[z0,z2,z5,z336,z319,z6]),(0,[z123,z526,z0,z1,z2,z6]),(0,[z0,z1,z239,z3,z5,z6]),(0,[z0,z1,z1086,z3,z5,z6])],[(0,[z1087,z0,z1,z2,z3,z5]),(0,[z0,z1088,z1,z2,z5,z6])],[(0,[z51,z748,z2,z3,z5,z6]),(0,[z28,z0,z2,z5,z6,z180]),(0,[z0,z1,z2,z3,z1089,z6])],[(0,[z0,z1,z3,z1090,z5,z6])]],
   [[(0,[z88,z1,z89,z3,z5,z6]),(0,[z0,z1091,z2,z3,z5,z6]),(0,[z42,z531,z1,z2,z5,z6]),(0,[z28,z0,z945,z2,z5,z6]),(0,[z28,z0,z1,z2,z77,z33]),(0,[z0,z1,z1092,z3,z5,z6]),(0,[z0,z1093,z2,z3,z5,z6]),(0,[z558,z0,z3,z5,z6,z18]),(0,[z0,z195,z49,z1,z5,z6]),(1,[z0,z1,z3,z5,z911]),(0,[z0,z1,z2,z1094,z5,z6])],[(0,[z42,z29,z1,z2,z14,z6])],[(0,[z72,z1,z722,z3,z5,z6]),(0,[z0,z1,z2,z216,z5,z6]),(0,[z0,z1,z2,z543,z5,z6])],[(0,[z0,z2,z3,z5,z319,z6]),(0,[z1,z2,z722,z3,z5,z6]),(0,[z698,z28,z1,z2,z5,z6]),(0,[z28,z0,z1,z2,z6,z275]),(0,[z0,z195,z1,z8,z5,z6]),(0,[z0,z2,z357,z114,z5,z6])],[(0,[z0,z2,z3,z328,z5,z6]),(0,[z0,z1,z3,z160,z6,z213])],[(0,[z0,z1,z2,z1095,z5,z6]),(0,[z1096,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z1097,z5,z6]),(0,[z1098,z0,z2,z3,z5,z6]),(0,[z181,z76,z0,z1,z2,z3]),(0,[z0,z1,z2,z1099,z5,z6])],[],[(0,[z0,z1,z2,z1100,z5,z6]),(0,[z42,z0,z1057,z2,z5,z6]),(0,[z42,z159,z0,z1,z50,z6]),(1,[z0,z46,z116,z5,z6]),(0,[z0,z1,z2,z3,z1101,z6])]],
   [[(0,[z0,z1,z1102,z3,z5,z6]),(0,[z0,z1103,z2,z3,z5,z6]),(0,[z1104,z1,z2,z3,z5,z6]),(0,[z0,z1,z3,z160,z227,z6]),(0,[z0,z1,z86,z3,z160,z6])],[(0,[z0,z1,z2,z3,z1105,z6]),(0,[z42,z1,z2,z686,z5,z6]),(0,[z28,z346,z1,z2,z5,z6]),(0,[z0,z3,z5,z387,z319,z6]),(0,[z76,z0,z1,z2,z3,z497])],[(0,[z0,z1106,z2,z3,z5,z6]),(0,[z42,z88,z1,z89,z5,z6]),(0,[z0,z1,z2,z3,z5,z1107]),(0,[z0,z2,z3,z5,z770,z38]),(0,[z0,z1108,z1,z2,z5,z6])],[(0,[z88,z1,z89,z187,z5,z6]),(0,[z0,z1,z2,z1109,z5,z6]),(0,[z526,z0,z1,z5,z6,z18]),(0,[z203,z0,z3,z46,z5,z6]),(0,[z0,z1,z1110,z3,z5,z6]),(0,[z0,z1,z2,z3,z6,z1111]),(0,[z0,z1,z2,z5,z6,z1112])],[(0,[z0,z1,z3,z5,z6,z1113]),(0,[z0,z1,z2,z3,z5,z1114])],[(0,[z0,z1,z3,z1115,z5,z6]),(0,[z0,z1,z3,z5,z911,z27])],[(0,[z0,z1,z2,z3,z1116,z6]),(0,[z0,z1,z2,z1117,z5,z6]),(0,[z123,z28,z0,z1,z2,z6]),(0,[z28,z0,z1,z239,z5,z6]),(0,[z28,z0,z1,z5,z102,z6]),(0,[z0,z1,z3,z5,z6,z1118]),(0,[z0,z1,z3,z5,z6,z1119]),(0,[z238,z0,z2,z416,z43,z6]),(0,[z1120,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z128,z90,z6])],[(0,[z0,z3,z328,z5,z50,z6]),(0,[z364,z308,z0,z1,z5,z6]),(0,[z123,z558,z0,z2,z3,z6]),(0,[z1121,z0,z1,z3,z5,z6]),(0,[z0,z113,z2,z3,z5,z260]),(0,[z0,z1,z3,z5,z6,z1122])]],
   [[(0,[z28,z0,z1,z52,z5,z6]),(0,[z0,z1,z2,z1123,z5,z6]),(0,[z0,z1,z2,z1124,z5,z6]),(0,[z0,z1,z1125,z3,z5,z6])],[(0,[z28,z0,z45,z46,z5,z6]),(0,[z1126,z0,z1,z3,z5,z6]),(0,[z0,z1,z1127,z3,z5,z6]),(0,[z0,z1,z92,z3,z5,z169])],[(0,[z526,z0,z1,z2,z5,z6]),(0,[z0,z10,z723,z2,z5,z6]),(0,[z0,z1,z2,z5,z1128,z6])],[(0,[z0,z1,z711,z3,z5,z6]),(0,[z166,z1,z81,z3,z5,z6]),(0,[z340,z0,z154,z2,z5,z6]),(0,[z126,z1,z188,z3,z189,z6]),(0,[z1129,z0,z1,z2,z5,z6]),(0,[z1,z2,z3,z5,z1130,z6]),(0,[z0,z1,z3,z30,z50,z6]),(0,[z0,z1,z2,z3,z160,z566])],[(0,[z1131,z0,z1,z2,z3,z5]),(0,[z0,z2,z3,z5,z1132,z6])],[(0,[z460,z28,z1,z2,z5,z6]),(0,[z0,z1,z3,z5,z6,z1133])],[(0,[z0,z1134,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z1135]),(0,[z42,z0,z1,z2,z5,z1002]),(0,[z1136,z0,z1,z2,z5,z6])],[(0,[z98,z0,z3,z4,z5,z6]),(0,[z42,z0,z16,z2,z17,z6]),(0,[z42,z0,z1,z86,z5,z6]),(0,[z0,z1,z2,z1137,z5,z6])]],
   [[(0,[z0,z194,z1,z2,z5,z6]),(0,[z0,z1,z3,z5,z1138,z6]),(0,[z76,z0,z1,z2,z3,z210])],[(0,[z1139,z0,z1,z2,z3,z6]),(0,[z28,z0,z1,z1068,z5,z6]),(0,[z0,z1,z3,z1140,z5,z6]),(0,[z0,z1,z2,z3,z77,z233]),(0,[z1141,z0,z1,z2,z5,z6]),(0,[z0,z113,z2,z3,z5,z770]),(0,[z0,z1,z1142,z3,z5,z6])],[(0,[z0,z3,z5,z6,z18,z180]),(0,[z0,z1,z3,z46,z5,z316])],[(0,[z0,z1,z2,z1143,z5,z6]),(0,[z1144,z0,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z1145]),(1,[z0,z357,z114,z5,z6]),(0,[z0,z1,z2,z128,z255,z6]),(0,[z0,z1,z92,z3,z5,z911])],[(0,[z26,z0,z1,z3,z5,z572]),(0,[z0,z121,z194,z2,z5,z6]),(0,[z42,z126,z1,z2,z189,z6]),(0,[z0,z1146,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z1147,z6]),(0,[z159,z0,z1,z3,z23,z6]),(0,[z0,z327,z1,z2,z5,z6]),(0,[z0,z1,z3,z5,z6,z18]),(0,[z0,z584,z91,z3,z5,z6]),(0,[z1148,z1,z2,z3,z5,z6])],[(0,[z1149,z0,z1,z2,z3,z6]),(0,[z168,z1,z2,z3,z5,z777]),(0,[z0,z1,z2,z5,z6,z1150]),(0,[z118,z0,z1,z2,z119,z6])]],
   [[(0,[z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z1151,z2,z5,z6]),(0,[z1152,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z1153,z5,z6]),(0,[z28,z0,z1,z145,z160,z6]),(0,[z99,z0,z2,z3,z5,z38]),(0,[z0,z49,z796,z1,z5,z6]),(0,[z0,z1,z3,z5,z819,z6]),(0,[z0,z1,z86,z3,z50,z6])],[(0,[z558,z0,z2,z3,z5,z6]),(0,[z88,z194,z1,z89,z5,z6]),(0,[z42,z1,z2,z74,z5,z6]),(0,[z0,z574,z3,z46,z5,z6]),(0,[z0,z46,z114,z94,z5,z6]),(0,[z0,z1,z1154,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z1155]),(0,[z0,z252,z3,z46,z5,z6]),(0,[z0,z1,z756,z3,z5,z6]),(0,[z0,z1,z1156,z3,z5,z6]),(0,[z168,z526,z1,z2,z5,z40]),(0,[z0,z1157,z2,z3,z5,z6])],[(0,[z0,z1,z2,z1158,z5,z6])],[(0,[z0,z1,z3,z5,z1159,z6]),(0,[z88,z28,z1,z89,z5,z6]),(0,[z174,z0,z1,z2,z5,z37]),(0,[z1160,z0,z2,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z32])],[(0,[z0,z145,z3,z328,z5,z6]),(0,[z26,z28,z0,z1,z5,z27]),(0,[z0,z1,z2,z3,z1161,z6])],[(0,[z135,z2,z3,z5,z133,z6]),(0,[z1,z722,z81,z3,z5,z6]),(0,[z0,z1,z3,z1162,z5,z6]),(0,[z0,z2,z3,z5,z6,z1163]),(0,[z99,z28,z0,z2,z5,z38]),(0,[z0,z1164,z2,z3,z5,z6]),(0,[z0,z1,z3,z5,z1165,z6]),(0,[z168,z1,z3,z5,z18,z40]),(0,[z0,z1,z2,z3,z1166,z6])],[(0,[z0,z1,z1167,z2,z5,z6]),(0,[z0,z1,z2,z13,z5,z6])]],
   [[(0,[z70,z0,z1,z3,z5,z6]),(0,[z72,z1,z120,z81,z5,z6]),(0,[z0,z2,z3,z5,z1168,z6]),(0,[z0,z1,z91,z3,z227,z6])],[(0,[z88,z1,z3,z638,z5,z6]),(0,[z0,z1169,z2,z3,z5,z6]),(0,[z0,z1,z3,z1170,z5,z6])],[(0,[z0,z2,z3,z1171,z5,z6])],[(0,[z28,z0,z2,z5,z319,z6]),(0,[z0,z446,z3,z46,z5,z6]),(0,[z0,z1,z2,z3,z50,z566]),(0,[z0,z1,z2,z1172,z5,z6])],[(0,[z28,z0,z2,z328,z5,z6]),(0,[z228,z0,z1,z2,z5,z597]),(0,[z158,z29,z0,z1,z2,z3]),(0,[z0,z1,z2,z3,z5,z1173])],[(0,[z0,z1,z1174,z3,z5,z6]),(0,[z42,z0,z1,z771,z5,z6]),(0,[z126,z2,z3,z319,z189,z6]),(0,[z158,z0,z2,z3,z5,z319]),(0,[z364,z0,z1,z3,z5,z93]),(0,[z238,z0,z239,z3,z43,z6]),(0,[z0,z1175,z2,z3,z5,z6])],[(0,[z42,z72,z1,z81,z5,z6]),(0,[z70,z0,z3,z5,z6,z180]),(0,[z0,z2,z3,z5,z746,z6]),(0,[z0,z1,z2,z5,z1176,z6]),(0,[z0,z1,z3,z5,z6,z911]),(0,[z0,z1,z1177,z3,z5,z6])],[(0,[z0,z1,z1178,z3,z5,z6]),(0,[z42,z76,z0,z1,z2,z150]),(0,[z364,z0,z3,z5,z319,z6]),(0,[z0,z1,z1179,z2,z5,z6]),(0,[z0,z1,z2,z3,z1180,z6]),(0,[z0,z1,z2,z3,z758,z150])]],
   [[(0,[z0,z103,z1,z2,z5,z6]),(1,[z0,z170,z94,z5,z6])],[(0,[z0,z1,z2,z1181,z5,z6]),(1,[z1,z722,z3,z5,z6]),(0,[z0,z2,z46,z116,z5,z6]),(0,[z0,z1,z86,z3,z5,z6]),(0,[z0,z1,z86,z3,z227,z6]),(0,[z0,z1,z2,z3,z6,z758])],[(0,[z0,z1,z2,z1182,z5,z6]),(0,[z567,z1,z89,z3,z5,z6]),(0,[z85,z1,z89,z3,z5,z6]),(0,[z42,z1,z2,z5,z140,z6]),(0,[z42,z0,z1,z2,z5,z316]),(0,[z42,z0,z2,z170,z5,z6]),(0,[z168,z70,z1,z3,z5,z40]),(0,[z526,z0,z2,z5,z6,z180]),(0,[z0,z1,z1183,z3,z5,z6]),(0,[z0,z1,z3,z5,z556,z73])],[(0,[z0,z1,z3,z46,z227,z6])],[(0,[z42,z0,z1,z1156,z5,z6]),(0,[z168,z28,z1,z2,z5,z40]),(0,[z308,z0,z2,z5,z319,z6]),(0,[z0,z2,z3,z5,z319,z93]),(0,[z0,z1,z2,z1184,z5,z6])],[(0,[z640,z0,z1,z3,z5,z27]),(0,[z0,z1185,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z1186])],[(0,[z0,z121,z2,z3,z5,z6]),(0,[z0,z1,z3,z5,z1187,z6]),(0,[z28,z0,z1,z453,z5,z6])],[(0,[z0,z1,z2,z3,z5,z1188]),(0,[z42,z0,z1169,z2,z5,z6]),(0,[z0,z1189,z1,z3,z5,z6]),(0,[z126,z1,z453,z3,z189,z6]),(0,[z526,z0,z1,z2,z6,z275])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 530) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 530).take 532) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1062).take 157) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1219)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [530, 532, 157] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 114).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 114).take 115).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 229).take 27).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [114, 115, 27] = true :=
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

end PEqualNP.Outside.L_meta_85267

theorem PEqualNP.Outside.L_meta_85267 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941264040 * 2 ^ 32 + 3938510976) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941264040 * 2 ^ 32 + 3938510976) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_85267.solve