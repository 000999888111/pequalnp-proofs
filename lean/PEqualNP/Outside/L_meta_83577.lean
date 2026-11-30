import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83577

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
  Nat.testBit (3939033280 * 2 ^ 32 + 3938500608) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x448571e3f036f8e1#64 ++ 0x51215c78fc0dbe38#64 ++ 0x76cff3e7f07ff8e3#64 ++ 0xddb3fcf9fc1ffe38#64 : BitVec 256),
   (0x001306e8368e1b6c#64 ++ 0xc004c1ba0da386db#64 ++ 0xebf31ff87f8e3ffd#64 ++ 0x7afcc7fe1fe38fff#64 : BitVec 256),
   (0xc06c1815db702db4#64 ++ 0x301b060576dc0b6d#64 ++ 0xbffc1c3ffff03ffe#64 ++ 0x6fff070ffffc0fff#64 : BitVec 256),
   (0x227ba03e81db40d8#64 ++ 0x089ee80fa076d036#64 ++ 0x3cffe03f81ffc0ff#64 ++ 0x8f3ff80fe07ff03f#64 : BitVec 256),
   (0x11fedf4001edb600#64 ++ 0x047fb7d0007b6d80#64 ++ 0xcfffffc001ffff03#64 ++ 0xf3fffff0007fffc0#64 : BitVec 256),
   (0x0fbfffbf6c000000#64 ++ 0x03efffefdb000000#64 ++ 0xf0bffffffe000003#64 ++ 0xfc2fffffff800000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [2, 12]⟩, ⟨.or, [13, 4]⟩, ⟨.and, [10, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x001306e8368e1b6c 0xc004c1ba0da386db 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z1 : W := mkw 0x0228a01600000000 0x008a280580000000 0x100ce00780000002 0x84033801e0000000

def z2 : W := mkw 0x0fbfffbf6c000000 0x03efffefdb000000 0xf0bffffffe000003 0xfc2fffffff800000

def z3 : W := mkw 0x11fedf4001edb600 0x047fb7d0007b6d80 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z4 : W := mkw 0x227ba03e81db40d8 0x089ee80fa076d036 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z5 : W := mkw 0x448571e3f036f8e1 0x51215c78fc0dbe38 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z6 : W := mkw 0xc06c1815db702db4 0x301b060576dc0b6d 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z7 : W := mkw 0x00120640008c1200 0x0004819000230480 0x400303c0000e0001 0x1000c0f000038000

def z8 : W := mkw 0x00012022801240c0 0x00004808a0049030 0x34cfe027807fc0e3 0x8d33f809e01ff038

def z9 : W := mkw 0x001206080688030c 0x8004818201a200c3 0x89300c180f80071c 0x224c030603e001c7

def z10 : W := mkw 0x448571e3f236f9e5 0x51215c78fc8dbe79 0xffffffffffffffff 0xffffffffffffffff

def z11 : W := mkw 0xc1fedf15db702db4 0x307fb7c576dc0b6d 0xfffffffffff03fff 0xfffffffffffc0fff

def z12 : W := mkw 0x227a801c81db40d8 0x089ea0072076d036 0x0c70001801ffc0fc 0x031c0006007ff03f

def z13 : W := mkw 0x2ffbe7bea5db40d8 0x0bfef9efa976d036 0x7cffe3ff81ffc0ff 0x9f3ff8ffe07ff03f

def z14 : W := mkw 0x001306e0308e1a60 0x4004c1b80c238698 0xebf31fe0718e3fe1 0x7afcc7f81c638ff8

def z15 : W := mkw 0x448451c1f034b8a1 0x512114707c0d2e28 0x76cc13e7f07038e2 0x5db304f9fc1c0e38

def z16 : W := mkw 0x4fbffffffebefbed 0xd3efffffffafbefb 0xffffffffffffffff 0xffffffffffffffff

def z17 : W := mkw 0x002c18155a000924 0x000b060556800249 0xbbfc1c3fff803ffe 0x6eff070fffe00fff

def z18 : W := mkw 0x0fbfffff7e8e1b6c 0xc3efffffdfa386db 0xfbffffffff8e3fff 0xfeffffffffe38fff

def z19 : W := mkw 0x0b3b8ebc2c000000 0x02cee3af0b000000 0xe0b31ff87e000001 0x782cc7fe1f800000

def z20 : W := mkw 0x048161e23006d861 0x412058788c01b618 0x62c3f3e0700ff8e1 0xd8b0fcf81c03fe38

def z21 : W := mkw 0xd1ecd915c971a490 0x347b3645725c6924 0x140ce0078071c002 0x85033801e01c7000

def z22 : W := mkw 0x0000004000041000 0x0000001000010400 0x42c313c0000e3801 0x50b0c4f000038e00

def z23 : W := mkw 0x00130028008a0048 0x0004c00a00228012 0x28f30038018e00fd 0x0a3cc00e0063803f

def z24 : W := mkw 0x0fbfffbf6c8a0048 0x03efffefdb228012 0xf8ffffffff8e00ff 0xfe3fffffffe3803f

def z25 : W := mkw 0x000006c036041b24 0xc00001b00d8106c9 0xc3001fc07e003f00 0x70c007f01f800fc0

def z26 : W := mkw 0x2268a01681514090 0x089a2805a0545024 0x140ce0078071c002 0x85033801e01c7000

def z27 : W := mkw 0x1040004001edb600 0x04100010007b6d80 0x0f40000001ffff00 0x03d00000007fffc0

def z28 : W := mkw 0xc040000093702db4 0x3010000024dc0b6d 0x0f40000001f03ffc 0x03d00000007c0fff

def z29 : W := mkw 0x01bedf400024b000 0x006fb7d000092c00 0xc6ffffc0007ff803 0xf1bffff0001ffe00

def z30 : W := mkw 0x0f93e7ea248e1248 0xc3e4f9fa89238492 0x4003e3c0000e0001 0x9000f8f000038000

def z31 : W := mkw 0x227ba6feb7df5bfc 0xc89ee9bfadf7d6ff 0xffffffffffffffff 0xffffffffffffffff

def z32 : W := mkw 0x01bedf0000000000 0x006fb7c000000000 0xc0bfffc000000003 0xf02ffff000000000

def z33 : W := mkw 0x1fffffff6dedb600 0x07ffffffdb7b6d80 0xffffffffffffff03 0xffffffffffffffc0

def z34 : W := mkw 0x000100e030061860 0x400040380c018618 0x62c313e0700e38e1 0x58b0c4f81c038e38

def z35 : W := mkw 0x227a801c01c90018 0x089ea00700724006 0x083000180180001c 0x020c000600600007

def z36 : W := mkw 0x26fff1bfe1db40d8 0x09bffc6ff876d036 0x7cfff3fff1ffc0ff 0xdf3ffcfffc7ff03f

def z37 : W := mkw 0x000100e032061964 0x400040380c818659 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z38 : W := mkw 0xc4ed79f7fb76fdf5 0x713b5e7dfeddbf7d 0xffffffffffffffff 0xffffffffffffffff

def z39 : W := mkw 0xc06c1815db702db4 0x301b060576dc0b6d 0x340c003ffe7000fe 0x0d03000fff9c003f

def z40 : W := mkw 0x11ecd9000161a400 0x047b364000586900 0x040ce0000071c002 0x81033800001c7000

def z41 : W := mkw 0xc0000015da1009b4 0x300000057684026d 0xbbf01c3fff803ffc 0x6efc070fffe00fff

def z42 : W := mkw 0x0facff976c000000 0x03eb3fe5db000000 0xd00cffc7fe000002 0xf4033ff1ff800000

def z43 : W := mkw 0x0000000012000924 0x0000000004800249 0xabf01c387f803ffc 0x6afc070e1fe00fff

def z44 : W := mkw 0x44847103c030e081 0x11211c40f00c3820 0x140ce0078071c002 0x85033801e01c7000

def z45 : W := mkw 0x002c181548000000 0x000b060552000000 0xb0bc1c3ffe000002 0x6c2f070fff800000

def z46 : W := mkw 0xcfffffbfff702db4 0x33ffffefffdc0b6d 0xfffffffffff03fff 0xfffffffffffc0fff

def z47 : W := mkw 0x001306e8248e1248 0xc004c1ba09238492 0x400303c0000e0001 0x1000c0f000038000

def z48 : W := mkw 0x048161e22006d041 0x412058788801b410 0x4003e3c0000fc001 0x9000f8f00003f000

def z49 : W := mkw 0xcdec5f95ff702db4 0x337b17e57fdc0b6d 0xfffc1ffffff03ffe 0x7fff07fffffc0fff

def z50 : W := mkw 0x0f3baebf6c000000 0x03ceebafdb000000 0xb0300c3ffe000000 0x2c0c030fff800000

def z51 : W := mkw 0x008451400024b000 0x0021145000092c00 0x46cff3c0007ff803 0xd1b3fcf0001ffe00

def z52 : W := mkw 0x117a8e0001c90600 0x045ea38000724180 0x89300c0001800700 0x224c0300006001c0

def z53 : W := mkw 0x0068001481500090 0x001a000520540024 0x140c000780700002 0x05030001e01c0000

def z54 : W := mkw 0x000100a824000000 0x0000402a09000000 0x200000387e000000 0x0800000e1f800000

def z55 : W := mkw 0xc06d18bdff722dfc 0xf01b462f7fdc8b7f 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z56 : W := mkw 0x007a801481d90090 0x001ea00520764024 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z57 : W := mkw 0xd1fedf55dbfdbfb4 0x347fb7d576ff6fed 0xffffffffffffffff 0xffffffffffffffff

def z58 : W := mkw 0x227b86fc37cf1b7c 0xc89ee1bf0df3c6df 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z59 : W := mkw 0xe27fbeffffff7ffc 0xf89fefbfffffdfff 0xffffffffffffffff 0xffffffffffffffff

def z60 : W := mkw 0x0b3a8e1c0c000000 0x02cea38703000000 0x80300c180e000000 0x200c030603800000

def z61 : W := mkw 0x40041001d03028a0 0x10010400740c0a28 0x36cc1027f07038e2 0x4db30409fc1c0e38

def z62 : W := mkw 0x007a864001cd1200 0x001ea19000734480 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z63 : W := mkw 0x0013202a809a40c8 0x0004c80aa0269032 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z64 : W := mkw 0x0e0120bf6c000000 0x0380482fdb000000 0x3000003ffe000000 0x0c00000fff800000

def z65 : W := mkw 0x2fffffbfeddb40d8 0x0bffffeffb76d036 0xfcffffffffffc0ff 0xff3ffffffffff03f

def z66 : W := mkw 0x8068081409400410 0x201a020502500104 0x0000000000000000 0x0000000000000000

def z67 : W := mkw 0x01fedf0001c90000 0x007fb7c000724000 0xccffffc001ffc003 0xf33ffff0007ff000

def z68 : W := mkw 0x2f93e7aa248b4048 0x0be4f9ea8922d012 0x4003e3c0000fc001 0x9000f8f00003f000

def z69 : W := mkw 0x007a800001c90000 0x001ea00000724000 0x0cffe00001ffc003 0x833ff800007ff000

def z70 : W := mkw 0x11845f400024b600 0x046117d000092d80 0xc3001fc000003f00 0x70c007f000000fc0

def z71 : W := mkw 0x11845f400024b600 0x046117d000092d80 0xc7cfffc0007fff03 0xf1f3fff0001fffc0

def z72 : W := mkw 0x227ba6bea5db40d8 0x089ee9afa976d036 0xfcffffffffffc0ff 0xff3ffffffffff03f

def z73 : W := mkw 0x0068800001410000 0x001a200000504000 0x040ce0000071c002 0x81033800001c7000

def z74 : W := mkw 0x003f1ebd6c000000 0x000fc7af5b000000 0xf0bf1ffffe000003 0x7c2fc7ffff800000

def z75 : W := mkw 0x048571a3e01240c0 0x01215c68f8049030 0x74cff3e7f07fc0e3 0xdd33fcf9fc1ff038

def z76 : W := mkw 0x66fff1fff1fff8f9 0x59bffc7ffc7ffe3e 0x7efff3fff1fff8ff 0xdfbffcfffc7ffe3f

def z77 : W := mkw 0xc00418015a202d24 0x3001060056880b49 0x83001c007e003f00 0x60c007001f800fc0

def z78 : W := mkw 0xc48579e3fa36fde5 0x71215e78fe8dbf79 0xf7cfffe7fe7fffe3 0xfdf3fff9ff9ffff8

def z79 : W := mkw 0x806808140b400514 0x201a020502d00145 0x89300c180f80071c 0x224c030603e001c7

def z80 : W := mkw 0x2ffff93fc9db40d8 0x0bfffe4ff276d036 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z81 : W := mkw 0xc0041815da302db4 0x30010605768c0b6d 0xb3001c3ffe003ffc 0x6cc0070fff800fff

def z82 : W := mkw 0x048041c020049001 0x4120107008012400 0x400003c000000000 0x100000f000000000

def z83 : W := mkw 0x11fed90001e9a400 0x047fb640007a6900 0x0cffe00001ffc003 0x833ff800007ff000

def z84 : W := mkw 0x006c181549602400 0x001b060552580900 0xbffc1c3ffff03f02 0x6fff070ffffc0fc0

def z85 : W := mkw 0x0068000001400000 0x001a000000500000 0x0cfc000001f00002 0x033f0000007c0000

def z86 : W := mkw 0x2213a02a008b4048 0x0884e80a8022d012 0x0003e000000fc001 0x8000f8000003f000

def z87 : W := mkw 0x007e980001e92400 0x001fa600007a4900 0x8ffffc0001ffff03 0xe3ffff00007fffc0

def z88 : W := mkw 0xcffffffffffe3ffc 0xf3ffffffffff8fff 0xfffffffffffe3fff 0xffffffffffff8fff

def z89 : W := mkw 0x448571ebf636f9ed 0xd1215c7afd8dbe7b 0x76cff3fffe7ff8ff 0xddb3fcffff9ffe3f

def z90 : W := mkw 0x40041001c0302080 0x10010400700c0820 0x140c000780700002 0x05030001e01c0000

def z91 : W := mkw 0x0f93e7aa24000000 0x03e4f9ea89000000 0x4003e3c000000001 0x9000f8f000000000

def z92 : W := mkw 0x4e0120bffc1248e1 0x5380482fff049238 0x3000003ffe0000e0 0x0c00000fff800038

def z93 : W := mkw 0x117a8e0001c90600 0x045ea38000724180 0x8dffec0001ffc703 0xa37ffb00007ff1c0

def z94 : W := mkw 0x1196df4000adb600 0x0465b7d0002b6d80 0xc303ffc0000fff01 0xf0c0fff00003ffc0

def z95 : W := mkw 0x401716e9f6be3bec 0xd005c5ba7daf8efb 0xffff1ffffffe3fff 0x7fffc7ffffff8fff

def z96 : W := mkw 0xc040000081702490 0x30100000205c0924 0x0400000000700000 0x01000000001c0000

def z97 : W := mkw 0x2213203e809a40d8 0x0884c80fa0269036 0x38f3003f818e00fd 0x0e3cc00fe063803f

def z98 : W := mkw 0x048061020000c001 0x0120184080003000 0x0000e0000001c000 0x8000380000007000

def z99 : W := mkw 0x448161e2b036f8e1 0x51205878ac0dbe38 0x4643e3c0007ff8e1 0x9190f8f0001ffe38

def z100 : W := mkw 0x106c184001edb600 0x041b0610007b6d80 0x8ffc1c0001ffff02 0x63ff0700007fffc0

def z101 : W := mkw 0x806808148b500594 0x201a020522d40165 0xbdfc0c3f8ff007fe 0x2f7f030fe3fc01ff

def z102 : W := mkw 0x0fbbefbe2c000000 0x03eefbef8b000000 0xc033efd80e000001 0xb00cfbf603800000

def z103 : W := mkw 0x00000040128e1b6c 0xc000001004a386db 0x0b400000018e3ffc 0x02d0000000638fff

def z104 : W := mkw 0x0facf91748000000 0x03eb3e45d2000000 0x100ce00780000002 0x84033801e0000000

def z105 : W := mkw 0x000100a83602096c 0xc000402a0d80825b 0x200000387e0000fc 0x0800000e1f80003f

def z106 : W := mkw 0x11ffdfe837efbf6c 0xc47ff7fa0dfbefdb 0xeffffff87fffffff 0xfbfffffe1fffffff

def z107 : W := mkw 0x1f93e7ea248d9200 0x07e4f9fa89236480 0x4003e3c0000fc001 0x9000f8f00003f000

def z108 : W := mkw 0xc0041801da302da4 0x30010600768c0b69 0xb7cc1c27fe703fe2 0x6df30709ff9c0ff8

def z109 : W := mkw 0x118459000020a400 0x0461164000082900 0x0000000000000000 0x0000000000000000

def z110 : W := mkw 0x2fffffbf6dc90018 0x0bffffefdb724006 0xf8bfffffff80001f 0xfe2fffffffe00007

def z111 : W := mkw 0xc06c1815c9702490 0x301b0605725c0924 0x140c000780700002 0x05030001e01c0000

def z112 : W := mkw 0x2fffffbfed514090 0x0bffffeffb545024 0xf4bffffffe71c003 0xfd2fffffff9c7000

def z113 : W := mkw 0x2b7bae3e8ddb40d8 0x0adeeb8fa376d036 0xbcffec3f8fffc0ff 0xaf3ffb0fe3fff03f

def z114 : W := mkw 0x001206c0368c1b24 0xc00481b00da306c9 0xcbf31fc07f8e3f01 0x72fcc7f01fe38fc0

def z115 : W := mkw 0xd040004093fdbfb4 0x3410001024ff6fed 0x0f40000001fffffc 0x03d00000007fffff

def z116 : W := mkw 0x1192c740008d9200 0x0464b1d000236480 0x4003e3c0000fc001 0x9000f8f00003f000

def z117 : W := mkw 0xc0000015da1009b4 0x300000057684026d 0x3000003ffe0000fc 0x0c00000fff80003f

def z118 : W := mkw 0x023ba03e00000000 0x008ee80f80000000 0x30bfe03f80000003 0x8c2ff80fe0000000

def z119 : W := mkw 0x2201203e801240d8 0x0880480fa0049036 0x3000003f800000fc 0x0c00000fe000003f

def z120 : W := mkw 0x33ffff7e81fff6d8 0x0cffffdfa07ffdb6 0xffffffff81ffffff 0xffffffffe07fffff

def z121 : W := mkw 0xc0680815db500db4 0x301a020576d4036d 0xb9300c3fff8007fc 0x2e4c030fffe001ff

def z122 : W := mkw 0x000000080600010c 0x8000000201800043 0x000000180e00001c 0x0000000603800007

def z123 : W := mkw 0x227a861c07c9031c 0x889ea18701f240c7 0x89300c180f80071c 0x224c030603e001c7

def z124 : W := mkw 0x0084510000000000 0x0021144000000000 0x408ff3c000000003 0xd023fcf000000000

def z125 : W := mkw 0x3fffffffedfff6d8 0x0ffffffffb7ffdb6 0xffffffffffffffff 0xffffffffffffffff

def z126 : W := mkw 0x006c180013602d24 0x001b060004d80b49 0xaffc1c387ff03ffe 0x6bff070e1ffc0fff

def z127 : W := mkw 0xc07f1efdfffe3ffc 0xf01fc7bf7fff8fff 0xffff1ffffffe3fff 0x7fffc7ffffff8fff

def z128 : W := mkw 0x0028081408000000 0x000a020502000000 0x80300c180e000000 0x200c030603800000

def z129 : W := mkw 0x008571628036f0c0 0x00215c58a00dbc30 0x76cff3e7807ff8e3 0xddb3fcf9e01ffe38

def z130 : W := mkw 0x221326feb69e5bfc 0xc884c9bfada796ff 0xfbf31fffff8e3ffd 0x7efcc7ffffe38fff

def z131 : W := mkw 0x11facf4001cd9600 0x047eb3d000736580 0xc933efc0018fc701 0xb24cfbf00063f1c0

def z132 : W := mkw 0xc4ec7917c970e491 0x313b1e45f25c3924 0x140ce0078071c002 0x85033801e01c7000

def z133 : W := mkw 0x2040000081db40d8 0x081000002076d036 0x0c40000001ffc0fc 0x03100000007ff03f

def z134 : W := mkw 0x023a801c00000000 0x008ea00700000000 0x0030001800000000 0x000c000600000000

def z135 : W := mkw 0x64c571e3f1fff8f9 0x59315c78fc7ffe3e 0x7ecff3e7f1fff8ff 0xdfb3fcf9fc7ffe3f

def z136 : W := mkw 0x40041041d036f8e1 0x50010410740dbe38 0x36cc1027f07ff8e2 0x4db30409fc1ffe38

def z137 : W := mkw 0x001326eab69e5bec 0xc004c9baada796fb 0xffffffffffffffff 0xffffffffffffffff

def z138 : W := mkw 0x04ad79b768000000 0x012b5e6dda000000 0xf0bffffffe000003 0xfc2fffffff800000

def z139 : W := mkw 0x2269a036815340d0 0x089a680da054d034 0x34cfe027807fc0e3 0x8d33f809e01ff038

def z140 : W := mkw 0xe06c1815dbfb6dfc 0x381b060576fedb7f 0xbffc1c3ffffffffe 0x6fff070fffffffff

def z141 : W := mkw 0x5040004091fffee1 0x54100010247fffb8 0x0f40000001ffffe0 0x03d00000007ffff8

def z142 : W := mkw 0x11ffff6281fff6c0 0x047fffd8a07ffdb0 0xffffffe781ffffe3 0xfffffff9e07ffff8

def z143 : W := mkw 0x06bff1bf60000000 0x01affc6fd8000000 0x70bff3fff0000003 0xdc2ffcfffc000000

def z144 : W := mkw 0xe27fb83fdbfb6dfc 0x389fee0ff6fedb7f 0xbffffc3fffffffff 0xefffff0fffffffff

def z145 : W := mkw 0x0f80e10200000000 0x03e0384080000000 0x0000e00000000000 0x8000380000000000

def z146 : W := mkw 0x2201203e801240d8 0x0880480fa0049036 0x34cfe03f807fc0ff 0x8d33f80fe01ff03f

def z147 : W := mkw 0x00692036815240d0 0x001a480da0549034 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z148 : W := mkw 0x448571e3f2befbed 0xd1215c78fcafbefb 0x7fcff3e7f1ffffff 0xdff3fcf9fc7fffff

def z149 : W := mkw 0x227ba0feb1df58f8 0x489ee83fac77d63e 0x7efff3fff1fff8ff 0xdfbffcfffc7ffe3f

def z150 : W := mkw 0x2213a02a008b4048 0x0884e80a8022d012 0x28f3e038018fc0fd 0x8a3cf80e0063f03f

def z151 : W := mkw 0x105306e837efbf6c 0xc414c1ba0dfbefdb 0xeff31ff87ffffffd 0x7bfcc7fe1fffffff

def z152 : W := mkw 0x0d845f816c000000 0x036117e05b000000 0xc0001fc07e000000 0x700007f01f800000

def z153 : W := mkw 0xc0441001d3702db4 0x3011040074dc0b6d 0x3fcc1027f1f03ffe 0x4ff30409fc7c0fff

def z154 : W := mkw 0x000106e836061b6c 0xc00041ba0d8186db 0xe3001ff87e003ffc 0x78c007fe1f800fff

def z155 : W := mkw 0x048571a360000000 0x01215c68d8000000 0x708ff3e7f0000003 0xdc23fcf9fc000000

def z156 : W := mkw 0xc0441801db702db4 0x3011060076dc0b6d 0x8f401c007ff03ffc 0x63d007001ffc0fff

def z157 : W := mkw 0xc00100bdfe1209fc 0xf000402f7f84827f 0x3000003ffe0000fc 0x0c00000fff80003f

def z158 : W := mkw 0x009757e836aebb6c 0xc025d5fa0dabaedb 0xeffffff87fffffff 0xfbfffffe1fffffff

def z159 : W := mkw 0x0f857fbf6c000000 0x03e15fefdb000000 0xf0001ffffe000000 0x7c0007ffff800000

def z160 : W := mkw 0x917a8e140bc90714 0x245ea38502f241c5 0x89300c180f80071c 0x224c030603e001c7

def z161 : W := mkw 0x449777ebf6befbed 0xd125ddfafdafbefb 0xffffffffffffffff 0xffffffffffffffff

def z162 : W := mkw 0x8b7a8e1c0f400514 0x22dea38703d00145 0x89300c180f80071c 0x224c030603e001c7

def z163 : W := mkw 0x006c180001602400 0x001b060000580900 0x8ffc1c0001f03f02 0x63ff0700007c0fc0

def z164 : W := mkw 0x227ba03e01cb4058 0x089ee80f8072d016 0x0833e018018fc01d 0x820cf8060063f007

def z165 : W := mkw 0x1b7a8e1c0dc90600 0x06dea38703724180 0x89300c180f800700 0x224c030603e001c0

def z166 : W := mkw 0x0b3b8efc3e8e1b6c 0xc2cee3bf0fa386db 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z167 : W := mkw 0x040120a360000000 0x01004828d8000000 0x30000027f0000000 0x0c000009fc000000

def z168 : W := mkw 0x0004100140000000 0x0001040050000000 0x308c1027f0000002 0x4c230409fc000000

def z169 : W := mkw 0x1fffffbf6dc90600 0x07ffffefdb724180 0xf9bfffffff800703 0xfe6fffffffe001c0

def z170 : W := mkw 0x448451c17024b821 0x512114705c092e08 0x420013c070003800 0x508004f01c000e00

def z171 : W := mkw 0x0e1326bf6c000000 0x0384c9afdb000000 0xf0b31ffffe000001 0x7c2cc7ffff800000

def z172 : W := mkw 0x4000004092befbed 0xd000001024afbefb 0x0f40000001fffffc 0x03d00000007fffff

def z173 : W := mkw 0x10c4514001edb600 0x04311450007b6d80 0x4fcff3c001ffff03 0xd3f3fcf0007fffc0

def z174 : W := mkw 0x001306a82688030c 0x8004c1aa09a200c3 0xe9b31ff87f80071d 0x7a6cc7fe1fe001c7

def z175 : W := mkw 0xd1fedf4093fdbfb4 0x347fb7d024ff6fed 0xcfffffc001ffffff 0xf3fffff0007fffff

def z176 : W := mkw 0x15ffffe221eff641 0x457ffff8887bfd90 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z177 : W := mkw 0x0068001481500090 0x001a000520540024 0x3cfc003f81f000fe 0x0f3f000fe07c003f

def z178 : W := mkw 0x0000000012000924 0x0000000004800249 0x0b40000001803ffc 0x02d0000000600fff

def z179 : W := mkw 0x227ba67e81df52d8 0x089ee99fa077d4b6 0xffffffff81ffffff 0xffffffffe07fffff

def z180 : W := mkw 0x4fbffffffc36f8e1 0x53efffffff0dbe38 0xf6fffffffe7ff8e3 0xfdbfffffff9ffe38

def z181 : W := mkw 0xc48459c17a24bd25 0x712116705e892f49 0xc3001fc07e003f00 0x70c007f01f800fc0

def z182 : W := mkw 0xcfecf917c9702490 0x33fb3e45f25c0924 0x140ce00780700002 0x85033801e01c0000

def z183 : W := mkw 0x001306a824000000 0x0004c1aa09000000 0xe0b31ff87e000001 0x782cc7fe1f800000

def z184 : W := mkw 0x0000064000041200 0x0000019000010480 0xc3001fc000003f00 0x70c007f000000fc0

def z185 : W := mkw 0x00680014935009b4 0x001a000524d4026d 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z186 : W := mkw 0x117a8e4001cd1600 0x045ea39000734580 0xcbf31fc0018e3f01 0x72fcc7f000638fc0

def z187 : W := mkw 0x000100e8368e1b6c 0xc000403a0da386db 0x2b4000387f8e3ffc 0x0ad0000e1fe38fff

def z188 : W := mkw 0xc0000000921009b4 0x300000002484026d 0x00000000000000fc 0x000000000000003f

def z189 : W := mkw 0x2b7a8e1c0dc90018 0x0adea38703724006 0x88300c180f80001c 0x220c030603e00007

def z190 : W := mkw 0x2fbfffbfec1240d8 0x0befffeffb049036 0xf0bffffffe0000ff 0xfc2fffffff80003f

def z191 : W := mkw 0x400510e1f03638e0 0x500144387c0d8e38 0x76cf13e7f07e38e3 0x5db3c4f9fc1f8e38

def z192 : W := mkw 0xc07e1e1ddff82fbc 0xb01f878777fe0bef 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z193 : W := mkw 0x001306e834061860 0x4004c1ba0d018618 0xe2f31ff87e0e38e1 0x78bcc7fe1f838e38

def z194 : W := mkw 0xcd845f817e202d24 0x336117e05f880b49 0xc3001fc07e003f00 0x70c007f01f800fc0

def z195 : W := mkw 0x11ffdf6801efb648 0x047ff7da007bed92 0xeffffff801ffffff 0xfbfffffe007fffff

def z196 : W := mkw 0x440120abf61249ed 0xd100482afd84927b 0x3000003ffe0000fc 0x0c00000fff80003f

def z197 : W := mkw 0x1bfedf5c0dedb600 0x06ffb7d7037b6d80 0xcfffffd80fffff03 0xf3fffff603ffffc0

def z198 : W := mkw 0x0e3ba0bf6c000000 0x038ee82fdb000000 0x30bfe03ffe000003 0x8c2ff80fff800000

def z199 : W := mkw 0x00ec59400164b400 0x003b165000592d00 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z200 : W := mkw 0x448457c17624bb25 0xd12115f05d892ec9 0xc3001fc07e003f00 0x70c007f01f800fc0

def z201 : W := mkw 0x4fbfffbfec30e081 0x13efffeffb0c3820 0xf4bffffffe71c003 0xfd2fffffff9c7000

def z202 : W := mkw 0x01845f0000000000 0x006117c000000000 0xc0001fc000000000 0x700007f000000000

def z203 : W := mkw 0x44ed79e3f176fce1 0x513b5e78fc5dbf38 0xffffffe7f1ffffe3 0xfffffff9fc7ffff8

def z204 : W := mkw 0x0f93e7ea2406d041 0x43e4f9fa8901b410 0x4003e3c0000fc001 0x9000f8f00003f000

def z205 : W := mkw 0x0b3a8e1c0e88030c 0x82cea38703a200c3 0x89300c180f80071c 0x224c030603e001c7

def z206 : W := mkw 0x0000004010061860 0x4000001004018618 0x02400000000e38e0 0x0090000000038e38

def z207 : W := mkw 0x007e1e4001ec3600 0x001f8790007b0d80 0xcfff1fc001fe3f03 0x73ffc7f0007f8fc0

def z208 : W := mkw 0x0dbedf816c000000 0x036fb7e05b000000 0xc0bfffc07e000003 0xf02ffff01f800000

def z209 : W := mkw 0x55edf9e3f177fce1 0x557b7e78fc5dff38 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z210 : W := mkw 0x0004180148000000 0x0001060052000000 0x80001c007e000000 0x600007001f800000

def z211 : W := mkw 0x0000000080100080 0x0000000020040020 0x34cc0027807000e2 0x0d330009e01c0038

def z212 : W := mkw 0x0fbbe7be24000000 0x03eef9ef89000000 0x70bfe3ff80000003 0x9c2ff8ffe0000000

def z213 : W := mkw 0xc040004093fe3ffc 0xf010001024ff8fff 0x0f40000001fe3ffc 0x03d00000007f8fff

def z214 : W := mkw 0x000000400006d041 0x400000100001b410 0x00000000000fc000 0x000000000003f000

def z215 : W := mkw 0xd1ecd915db71adb4 0x347b364576dc6b6d 0xbffcfc3ffff1fffe 0xefff3f0ffffc7fff

def z216 : W := mkw 0xc07f183ddbfa2dfc 0x301fc60f76fe8b7f 0xbfff1c3ffffe3fff 0x6fffc70fffff8fff

def z217 : W := mkw 0x807b0efc3fce1f7c 0xe01ec3bf0ff387df 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z218 : W := mkw 0xf3ffff7fdbfffffc 0x3cffffdff6ffffff 0xffffffffffffffff 0xffffffffffffffff

def z219 : W := mkw 0x11ecd94001edb600 0x047b3650007b6d80 0x0f4ce00001ffff02 0x83d33800007fffc0

def z220 : W := mkw 0x227ba03e81514090 0x089ee80fa0545024 0x34bfe03f8071c003 0x8d2ff80fe01c7000

def z221 : W := mkw 0x2e0120bfec1240d8 0x0b80482ffb049036 0x3000003ffe0000fc 0x0c00000fff80003f

def z222 : W := mkw 0x1fffffea25edb600 0x07fffffa897b6d80 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z223 : W := mkw 0x0012000000880000 0x0004800000220000 0x08f30000018e0001 0x023cc00000638000

def z224 : W := mkw 0xe201203fda1249fc 0x3880480ff684927f 0x3000003ffe0000fc 0x0c00000fff80003f

def z225 : W := mkw 0xe26cb817db716db4 0x389b2e05f6dc5b6d 0xbffcfc3ffff1fffe 0xefff3f0ffffc7fff

def z226 : W := mkw 0x0bbedf1c0c000000 0x02efb7c703000000 0xc0bfffd80e000003 0xf02ffff603800000

def z227 : W := mkw 0x0d857fa36c000000 0x03615fe8db000000 0xf08fffe7fe000003 0xfc23fff9ff800000

def z228 : W := mkw 0xc04000409376fdf5 0x7010001024ddbf7d 0x0f40000001fffffc 0x03d00000007fffff

def z229 : W := mkw 0x0e0120bf7e02096c 0xc380482fdf80825b 0x3000003ffe0000fc 0x0c00000fff80003f

def z230 : W := mkw 0x0096574000acb200 0x002595d0002b2c80 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z231 : W := mkw 0x0028001400000000 0x000a000500000000 0x30bc003f80000002 0x0c2f000fe0000000

def z232 : W := mkw 0xd5fffff7fbfffff5 0x757ffffdfefffffd 0xffffffffffffffff 0xffffffffffffffff

def z233 : W := mkw 0x33fedf5c01edb618 0x0cffb7d7007b6d86 0xcfffffd801ffff1f 0xf3fffff6007fffc7

def z234 : W := mkw 0x0000004012041b24 0xc0000010048106c9 0x0300000000003f00 0x00c0000000000fc0

def z235 : W := mkw 0x4400008170000821 0x510000205c000208 0x0000000070000000 0x000000001c000000

def z236 : W := mkw 0x1fecf9174961a400 0x07fb3e45d2586900 0x140ce0078071c002 0x85033801e01c7000

def z237 : W := mkw 0xc40120b7fa1249f5 0x7100482dfe84927d 0x3000003ffe0000fc 0x0c00000fff80003f

def z238 : W := mkw 0x1fffffbf6d61a400 0x07ffffefdb586900 0xf4bffffffe71c003 0xfd2fffffff9c7000

def z239 : W := mkw 0x0012000800880008 0x0004800200220002 0x083000180180001c 0x020c000600600007

def z240 : W := mkw 0x023ba6be24000000 0x008ee9af89000000 0xf0bffffffe000003 0xfc2fffffff800000

def z241 : W := mkw 0x227b803c01cb0058 0x089ee00f0072c016 0x28f30038018e00fd 0x0a3cc00e0063803f

def z242 : W := mkw 0x44fff1e3f1fff8e1 0x513ffc78fc7ffe38 0x7efff3e7f1fff8e3 0xdfbffcf9fc7ffe38

def z243 : W := mkw 0xc06c1815c9702490 0x301b0605725c0924 0x9ffc1c0781f03f02 0x67ff0701e07c0fc0

def z244 : W := mkw 0xc06c18155b602d34 0x301b060556d80b4d 0x8b301c187f803f1c 0x62cc07061fe00fc7

def z245 : W := mkw 0x0dac5f956c000000 0x036b17e55b000000 0xf0bc1ffffe000002 0x7c2f07ffff800000

def z246 : W := mkw 0x01bedf40008c1200 0x006fb7d000230480 0xcbffffc0018e3f03 0xf2fffff000638fc0

def z247 : W := mkw 0x0001002800020048 0x0000400a00008012 0x20000038000000fc 0x0800000e0000003f

def z248 : W := mkw 0x13ffff7e01edb600 0x04ffffdf807b6d80 0xffffffff81ffff03 0xffffffffe07fffc0

def z249 : W := mkw 0x09000e000c000000 0x0240038003000000 0x80000c000e000000 0x2000030003800000

def z250 : W := mkw 0x227fb83e81fb64d8 0x089fee0fa07ed936 0xbffffc3f81ffffff 0xefffff0fe07fffff

def z251 : W := mkw 0x33ffff6a01eff648 0x0cffffda807bfd92 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z252 : W := mkw 0x91fedf540bedb714 0x247fb7d502fb6dc5 0xcfffffd80fffff1f 0xf3fffff603ffffc7

def z253 : W := mkw 0xefffffbffffb6dfc 0x3bffffeffffedb7f 0xffffffffffffffff 0xffffffffffffffff

def z254 : W := mkw 0x0b12860804000000 0x02c4a18201000000 0x0000000000000000 0x0000000000000000

def z255 : W := mkw 0x337a8e1c01c90618 0x0cdea38700724186 0x89300c180180071c 0x224c0306006001c7

def z256 : W := mkw 0x227a801c81d90098 0x089ea00720764026 0x3cfc003f81f000fe 0x0f3f000fe07c003f

def z257 : W := mkw 0x0f97f7ab64000000 0x03e5fdead9000000 0x708ff3e7f0000003 0xdc23fcf9fc000000

def z258 : W := mkw 0x000100a824020048 0xc000402a09008012 0x0000000000000000 0x0000000000000000

def z259 : W := mkw 0x4d845fc17c24b821 0x536117f05f092e08 0xc2001fc07e003800 0x708007f01f800e00

def z260 : W := mkw 0x001306e8268e134c 0xc004c1ba09a384d3 0xc9330fd80f8e071d 0x324cc3f603e381c7

def z261 : W := mkw 0x2268a01681db40d8 0x089a2805a076d036 0x1c4ce00781ffc0fe 0x87133801e07ff03f

def z262 : W := mkw 0x0facf91748000000 0x03eb3e45d2000000 0xb0bcfc3ffe000002 0xec2f3f0fff800000

def z263 : W := mkw 0x048571e36024b000 0x01215c78d8092c00 0x76cff3e7f07ff803 0xddb3fcf9fc1ffe00

def z264 : W := mkw 0x000006c036041b24 0xc00001b00d8106c9 0xebf01ff87f803ffc 0x7afc07fe1fe00fff

def z265 : W := mkw 0x0000000000000000 0x0000000000000000 0x28f00038018000fc 0x0a3c000e0060003f

def z266 : W := mkw 0x406c1801d1702ca0 0x101b0600745c0b28 0xbffc1c27f1f03fe2 0x6fff0709fc7c0ff8

def z267 : W := mkw 0xcb7e9e1ddf702db4 0x32dfa78777dc0b6d 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z268 : W := mkw 0x440120a3f01248e1 0x51004828fc049238 0x34cfe027f07fc0e3 0x8d33f809fc1ff038

def z269 : W := mkw 0x55ffffe3f1fffee1 0x557ffff8fc7fffb8 0xffffffe7f1ffffe3 0xfffffff9fc7ffff8

def z270 : W := mkw 0x2fbfffbf6c8b4048 0x0befffefdb22d012 0xf0bffffffe0fc003 0xfc2fffffff83f000

def z271 : W := mkw 0x44847143c034f081 0x11211c50f00d3c20 0x56cff3c7807ff803 0xd5b3fcf1e01ffe00

def z272 : W := mkw 0x001306a824000000 0x0004c1aa09000000 0x400303c000000001 0x1000c0f000000000

def z273 : W := mkw 0x448577e3f636fbe5 0xd1215df8fd8dbef9 0xf7cfffe7fe7fffe3 0xfdf3fff9ff9ffff8

def z274 : W := mkw 0x448571e37026f861 0x51215c78dc09be18 0x4203f3c0700ff801 0xd080fcf01c03fe00

def z275 : W := mkw 0x2241203e81db40d8 0x0890480fa076d036 0x3c40003f81ffc0fc 0x0f10000fe07ff03f

def z276 : W := mkw 0x00120640128e1b6c 0xc004819004a386db 0xcbf31fc0018e3ffd 0x72fcc7f000638fff

def z277 : W := mkw 0x40000000903028a0 0x10000000240c0a28 0x06400000007038e0 0x01900000001c0e38

def z278 : W := mkw 0x0040000001c90000 0x0010000000724000 0x0c40000001ffc000 0x03100000007ff000

def z279 : W := mkw 0x107a804001edb600 0x041ea010007b6d80 0x0fffe00001ffff03 0x83fff800007fffc0

def z280 : W := mkw 0x11bedf40008d9200 0x046fb7d000236480 0xc0bfffc0000fc003 0xf02ffff00003f000

def z281 : W := mkw 0x26fbe1fea1dfd0d9 0x49bef87fa877f436 0x7cffe3ff81ffc0ff 0x9f3ff8ffe07ff03f

def z282 : W := mkw 0x327ba07e81fff6d8 0x0c9ee81fa07ffdb6 0x3fffe03f81ffffff 0x8ffff80fe07fffff

def z283 : W := mkw 0x1fbfffff6c8d9200 0x07efffffdb236480 0xf0bffffffe0fc003 0xfc2fffffff83f000

def z284 : W := mkw 0x1040004013efbf6c 0xc410001004fbefdb 0x0f40000001fffffc 0x03d00000007fffff

def z285 : W := mkw 0x000006c024041200 0xc00001b009010480 0x400003c000000000 0x100000f000000000

def z286 : W := mkw 0x0f93e7aa24000000 0x03e4f9ea89000000 0xe0b3fff87e000001 0xf82cfffe1f800000

def z287 : W := mkw 0x023ba03e801240c0 0x008ee80fa0049030 0x34ffe03f807fc0e3 0x8d3ff80fe01ff038

def z288 : W := mkw 0x0f93e7bf6c000000 0x03e4f9efdb000000 0x7003e3fffe000001 0x9c00f8ffff800000

def z289 : W := mkw 0x440120a3f01248e1 0x51004828fc049238 0x30000027f00000e0 0x0c000009fc000038

def z290 : W := mkw 0x0fffffbfed500090 0x03ffffeffb540024 0xfcfffffffff000ff 0xff3ffffffffc003f

def z291 : W := mkw 0x048161e2a016d0c1 0x41205878a805b430 0x74cfe3e7807fc0e3 0x9d33f8f9e01ff038

def z292 : W := mkw 0xe27ba03fdbdb49fc 0x389ee80ff6f6d27f 0x3cffe03fffffc0ff 0x8f3ff80ffffff03f

def z293 : W := mkw 0x51fedf41d1fdbea0 0x147fb7d0747f6fa8 0xffffffe7f1ffffe3 0xfffffff9fc7ffff8

def z294 : W := mkw 0x11bedf400024b600 0x046fb7d000092d80 0xc3bfffc000003f03 0xf0effff000000fc0

def z295 : W := mkw 0x11000e0000000600 0x0440038000000180 0x81000c0000000700 0x20400300000001c0

def z296 : W := mkw 0x001306a8368a0b6c 0xc004c1aa0da282db 0xa9300c387f8007fc 0x2a4c030e1fe001ff

def z297 : W := mkw 0x000000c030041820 0x400000300c010608 0x420013c070003800 0x508004f01c000e00

def z298 : W := mkw 0x000000400024b000 0x0000001000092c00 0x06400000007ff800 0x01900000001ffe00

def z299 : W := mkw 0xc27fb83fdb702db4 0x309fee0ff6dc0b6d 0xbffffc3ffff03fff 0xefffff0ffffc0fff

def z300 : W := mkw 0x77fffffff1fffef9 0x5dfffffffc7fffbe 0xfffffffff1ffffff 0xfffffffffc7fffff

def z301 : W := mkw 0x40053023d03268e0 0x10014c08f40c9a38 0x36cff027f07ff8e3 0xcdb3fc09fc1ffe38

def z302 : W := mkw 0x0fbfffbf7e02096c 0xc3efffefdf80825b 0xf0bffffffe0000ff 0xfc2fffffff80003f

def z303 : W := mkw 0x6040004091fff8f9 0x58100010247ffe3e 0x0e40000001fff8fc 0x03900000007ffe3f

def z304 : W := mkw 0x000100a83602096c 0xc000402a0d80825b 0xabf01c387f803ffc 0x6afc070e1fe00fff

def z305 : W := mkw 0x0fbfffaa24000000 0x03efffea89000000 0xc0bfffc000000003 0xf02ffff000000000

def z306 : W := mkw 0x00120640008c1200 0x0004819000230480 0xcbf31fc0018e3f01 0x72fcc7f000638fc0

def z307 : W := mkw 0x4d857fe3fc36f8e1 0x53615ff8ff0dbe38 0xf6cfffe7fe7ff8e3 0xfdb3fff9ff9ffe38

def z308 : W := mkw 0x027ba03e81500090 0x009ee80fa0540024 0x3cffe03f81f000ff 0x8f3ff80fe07c003f

def z309 : W := mkw 0x001306e8348e1a68 0xc004c1ba0d23869a 0x62c313e0700e38e1 0x58b0c4f81c038e38

def z310 : W := mkw 0x2693e1ea208fd049 0x49a4f87a8823f412 0x4003e3c0000fc001 0x9000f8f00003f000

def z311 : W := mkw 0x11fedf5481fdb690 0x047fb7d5207f6da4 0xffffffff81ffffff 0xffffffffe07fffff

def z312 : W := mkw 0x11965f4000acb600 0x046597d0002b2d80 0xcbf31fc0018e3f01 0x72fcc7f000638fc0

def z313 : W := mkw 0xc06c1815cb702594 0x301b060572dc0965 0x9d3c0c1f8ff0071e 0x274f0307e3fc01c7

def z314 : W := mkw 0xce6d38bfff702db4 0x339b4e2fffdc0b6d 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z315 : W := mkw 0x22fff17e81fff0d8 0x08bffc5fa07ffc36 0x7efff3ff81fff8ff 0xdfbffcffe07ffe3f

def z316 : W := mkw 0x001206c8368c1b2c 0xc00481b20da306cb 0xcb301fd87f803f1c 0x72cc07f61fe00fc7

def z317 : W := mkw 0x0013002800000000 0x0004c00a00000000 0x20b3003800000001 0x082cc00e00000000

def z318 : W := mkw 0x0484710340000000 0x01211c40d0000000 0x100ce00780000002 0x84033801e0000000

def z319 : W := mkw 0x33fffffeb7fffffc 0xccffffffadffffff 0xffffffffffffffff 0xffffffffffffffff

def z320 : W := mkw 0x33ecf9168171e490 0x0cfb3e45a05c7924 0x140ce0078071c002 0x85033801e01c7000

def z321 : W := mkw 0x1180c10000018000 0x0460304000006000 0x0000e0000001c000 0x8000380000007000

def z322 : W := mkw 0x45bfffe3f036f8e1 0x516ffff8fc0dbe38 0xf6ffffe7f07ff8e3 0xfdbffff9fc1ffe38

def z323 : W := mkw 0x000100a020000000 0x0000402808000000 0x608313e070000001 0x5820c4f81c000000

def z324 : W := mkw 0x0d975fa96c000000 0x0365d7ea5b000000 0xe0b31ff87e000001 0x782cc7fe1f800000

def z325 : W := mkw 0x1196d74000adb200 0x0465b5d0002b6c80 0x46cff3c0007ff803 0xd1b3fcf0001ffe00

def z326 : W := mkw 0xd1ffdffdffffbffc 0xf47ff7ff7fffefff 0xffffffffffffffff 0xffffffffffffffff

def z327 : W := mkw 0x001306a836000924 0x0004c1aa0d800249 0xebf31ff87f803ffd 0x7afcc7fe1fe00fff

def z328 : W := mkw 0x0000000012000924 0x0000000004800249 0x200000387e0000fc 0x0800000e1f80003f

def z329 : W := mkw 0x002c180000000000 0x000b060000000000 0x80bc1c0000000002 0x602f070000000000

def z330 : W := mkw 0x0012060000880200 0x0004818000220080 0x89300c0001800700 0x224c0300006001c0

def z331 : W := mkw 0x2040000081514090 0x0810000020545024 0x040000000071c000 0x01000000001c7000

def z332 : W := mkw 0x0fadf9bf6c000000 0x03eb7e6fdb000000 0x300ce03ffe000002 0x8c03380fff800000

def z333 : W := mkw 0x0000008036000924 0xc00000200d800249 0x000000007e000000 0x000000001f800000

def z334 : W := mkw 0xc06c1815c9702490 0x301b0605725c0924 0x3cfc003f81f000fe 0x0f3f000fe07c003f

def z335 : W := mkw 0x0000000000000000 0x0000000000000000 0x8bf01c0001803f00 0x62fc070000600fc0

def z336 : W := mkw 0x0fbfffbf6e88030c 0x83efffefdba200c3 0xf9bfffffff80071f 0xfe6fffffffe001c7

def z337 : W := mkw 0x227aa01e81d94098 0x089ea807a0765026 0x1c3ce01f81f1c01e 0x870f3807e07c7007

def z338 : W := mkw 0x1d845fc16c24b600 0x076117f05b092d80 0xc3001fc07e003f00 0x70c007f01f800fc0

def z339 : W := mkw 0x0484518160000000 0x0121146058000000 0x400013c070000000 0x500004f01c000000

def z340 : W := mkw 0x227ba03e01c90018 0x089ee80f80724006 0x38bfe03f8180001f 0x8e2ff80fe0600007

def z341 : W := mkw 0x6697f1ebf0bff8e9 0x59a5fc7afc2ffe3a 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z342 : W := mkw 0x0001202200024040 0x0000480880009010 0x0003e000000fc001 0x8000f8000003f000

def z343 : W := mkw 0x11fedfc037edbf24 0xc47fb7f00dfb6fc9 0xcfffffc07fffff03 0xf3fffff01fffffc0

def z344 : W := mkw 0x11fac74001cd9200 0x047eb1d000736480 0x4cffe3c001ffc003 0x933ff8f0007ff000

def z345 : W := mkw 0x55feff43c1fdf681 0x157fbfd0f07f7da0 0xdfffffc781ffff03 0xf7fffff1e07fffc0

def z346 : W := mkw 0x0213a02a00000000 0x0084e80a80000000 0x0003e00000000001 0x8000f80000000000

def z347 : W := mkw 0x00000000801240c0 0x0000000020049030 0x04400000007fc0e0 0x01100000001ff038

def z348 : W := mkw 0xe27ba03e93fb6dfc 0x389ee80fa4fedb7f 0x3fffe03f81ffffff 0x8ffff80fe07fffff

def z349 : W := mkw 0x33feff5681fdf690 0x0cffbfd5a07f7da4 0xdfffffc781ffff03 0xf7fffff1e07fffc0

def z350 : W := mkw 0x1180474000049200 0x046011d000012480 0x400003c000000000 0x100000f000000000

def z351 : W := mkw 0x44847103d030e8a1 0x11211c40f40c3a28 0x36ccf027f071f8e2 0xcdb33c09fc1c7e38

def z352 : W := mkw 0x049367ea248ed249 0xc124d9fa8923b492 0x4003e3c0000fc001 0x9000f8f00003f000

def z353 : W := mkw 0xc06808149b702db4 0x301a020526dc0b6d 0x8f700c180ff03ffc 0x23dc030603fc0fff

def z354 : W := mkw 0x008551e03026b860 0x402154780c09ae18 0x66cff3e0707ff8e3 0xd9b3fcf81c1ffe38

def z355 : W := mkw 0x1040000001c90600 0x0410000000724180 0x0900000001800700 0x02400000006001c0

def z356 : W := mkw 0xc06c1855db76fdf5 0x701b061576ddbf7d 0xbffc1c3ffffffffe 0x6fff070fffffffff

def z357 : W := mkw 0x2253a02a81db40d8 0x0894e80aa076d036 0x0c43e00001ffc0fd 0x8310f800007ff03f

def z358 : W := mkw 0x104000000161a400 0x0410000000586900 0x040000000071c000 0x01000000001c7000

def z359 : W := mkw 0x001306e8248c1200 0x0004c1ba09230480 0xebf31ff87f8e3f01 0x7afcc7fe1fe38fc0

def z360 : W := mkw 0x11fedf0001c90600 0x047fb7c000724180 0xc9bfffc001800703 0xf26ffff0006001c0

def z361 : W := mkw 0x4f97f7ebf436f8e1 0x53e5fdfafd0dbe38 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z362 : W := mkw 0x0004180000202400 0x0001060000080900 0x83001c0000003f00 0x60c0070000000fc0

def z363 : W := mkw 0x11fedf000161a400 0x047fb7c000586900 0xc4bfffc00071c003 0xf12ffff0001c7000

def z364 : W := mkw 0x01bfdfa824000000 0x006ff7ea09000000 0xe0bffff87e000003 0xf82ffffe1f800000

def z365 : W := mkw 0x0b3e9e1d4c000000 0x02cfa78753000000 0xb0bc1c3ffe000002 0x6c2f070fff800000

def z366 : W := mkw 0x449777ebf436f8e1 0x5125ddfafd0dbe38 0xf6fffffffe7ff8e3 0xfdbfffffff9ffe38

def z367 : W := mkw 0x448571a3e030e081 0x11215c68f80c3820 0x748ff3e7f071c003 0xdd23fcf9fc1c7000

def z368 : W := mkw 0xc06c1815c9702490 0x301b0605725c0924 0xb4bc1c3ffe700002 0x6d2f070fff9c0000

def z369 : W := mkw 0xc00418015a202d24 0x3001060056880b49 0xabf01c387f803ffc 0x6afc070e1fe00fff

def z370 : W := mkw 0x667ba0bff1db48f9 0x599ee82ffc76d23e 0x3cffe03ff1ffc0ff 0x8f3ff80ffc7ff03f

def z371 : W := mkw 0x66edf1f7f177f8f1 0x59bb7c7dfc5dfe3c 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z372 : W := mkw 0x1dfedfc16dedb600 0x077fb7f05b7b6d80 0xcfffffc07fffff03 0xf3fffff01fffffc0

def z373 : W := mkw 0x337bae3e81db46d8 0x0cdeeb8fa076d1b6 0xbdffec3f81ffc7ff 0xaf7ffb0fe07ff1ff

def z374 : W := mkw 0x800008000a000504 0x2000020002800141 0x81000c000e000700 0x20400300038001c0

def z375 : W := mkw 0x2213a6ea248f5248 0xc884e9ba8923d492 0x4003e3c0000fc001 0x9000f8f00003f000

def z376 : W := mkw 0xce0120bffe1009b4 0x3380482fff84026d 0x3000003ffe0000fc 0x0c00000fff80003f

def z377 : W := mkw 0x4fbfffff7c24b821 0x53efffffdf092e08 0xf2bffffffe003803 0xfcafffffff800e00

def z378 : W := mkw 0x00000040008c1200 0x0000001000230480 0x0b400000018e3f00 0x02d0000000638fc0

def z379 : W := mkw 0xc02c18155a202d24 0x300b060556880b49 0xb3bc1c3ffe003f02 0x6cef070fff800fc0

def z380 : W := mkw 0xd1845f415a24bf24 0x346117d056892fc9 0xc3001fc07e003f00 0x70c007f01f800fc0

def z381 : W := mkw 0x0000060006000304 0x80000180018000c1 0x81000c000e000700 0x20400300038001c0

def z382 : W := mkw 0x049777ab64000000 0x0125ddead9000000 0xf0bffffffe000003 0xfc2fffffff800000

def z383 : W := mkw 0xc4ff7ffffffefffd 0xf13fdfffffffbfff 0xffffffffffffffff 0xffffffffffffffff

def z384 : W := mkw 0x2fecf917c9514090 0x0bfb3e45f2545024 0x140ce0078071c002 0x85033801e01c7000

def z385 : W := mkw 0x001306e836041b24 0xc004c1ba0d8106c9 0xe3b31ff87e003f01 0x78ecc7fe1f800fc0

def z386 : W := mkw 0xc0041ec17e243f24 0xf00107b05f890fc9 0xc3001fc07e003f00 0x70c007f01f800fc0

def z387 : W := mkw 0x5ffffffffdfffee1 0x57ffffffff7fffb8 0xffffffffffffffe3 0xfffffffffffffff8

def z388 : W := mkw 0x0c0000816c000000 0x030000205b000000 0x000000007e000000 0x000000001f800000

def z389 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z390 : W := mkw 0x1fffffff7fefbf6c 0xc7ffffffdffbefdb 0xffffffffffffffff 0xffffffffffffffff

def z391 : W := mkw 0x440120e3f036f8e1 0x51004838fc0dbe38 0x36400027f07ff8e0 0x0d900009fc1ffe38

def z392 : W := mkw 0x400000409036f8e1 0x50000010240dbe38 0x06400000007ff8e0 0x01900000001ffe38

def z393 : W := mkw 0x44002003c0104081 0x11000800f0041020 0x1000000780000000 0x04000001e0000000

def z394 : W := mkw 0x048571e36006d041 0x41215c78d801b410 0x708ff3e7f00fc003 0xdc23fcf9fc03f000

def z395 : W := mkw 0x441326ebf69e5bed 0xd104c9bafda796fb 0xfbf31fffff8e3ffd 0x7efcc7ffffe38fff

def z396 : W := mkw 0x4fbfffbffc1248e1 0x53efffefff049238 0xf0bffffffe0000e3 0xfc2fffffff800038

def z397 : W := mkw 0x220120beb61249fc 0xc880482fad84927f 0x3000003ffe0000fc 0x0c00000fff80003f

def z398 : W := mkw 0x0000000012000924 0x0000000004800249 0x83001c007e003f00 0x60c007001f800fc0

def z399 : W := mkw 0x1fbfffff6c24b600 0x07efffffdb092d80 0xf3bffffffe003f03 0xfcefffffff800fc0

def z400 : W := mkw 0x11fedf5549edb600 0x047fb7d5527b6d80 0xffffffffffffff03 0xffffffffffffffc0

def z401 : W := mkw 0x448571a3f03028a0 0x11215c68fc0c0a28 0x76cff3e7f07038e3 0xddb3fcf9fc1c0e38

def z402 : W := mkw 0x23ffff3e81db40d8 0x08ffffcfa076d036 0xfcffffff81ffc0ff 0xff3fffffe07ff03f

def z403 : W := mkw 0x8040000003400514 0x2010000000d00145 0x090000000180071c 0x02400000006001c7

def z404 : W := mkw 0x008451000020a000 0x0021144000082800 0x040ce0000071c002 0x81033800001c7000

def z405 : W := mkw 0x0d80478024000000 0x036011e009000000 0x400003c000000000 0x100000f000000000

def z406 : W := mkw 0x55ecf903c171e481 0x157b3e40f05c7920 0x140ce0078071c002 0x85033801e01c7000

def z407 : W := mkw 0x806c18140b602514 0x201b060502d80945 0x8ffc1c180ff03f1e 0x63ff070603fc0fc7

def z408 : W := mkw 0x0d975fe97e8e1b6c 0xc365d7fa5fa386db 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z409 : W := mkw 0x0fbeff1f4c000000 0x03efbfc7d3000000 0x903cec1f8e000002 0xa40f3b07e3800000

def z410 : W := mkw 0x000100e020061040 0x4000403808018410 0x400303c0000e0001 0x1000c0f000038000

def z411 : W := mkw 0x807a0e1c0fc8071c 0xa01e838703f201c7 0x89300c180f80071c 0x224c030603e001c7

def z412 : W := mkw 0x0a00001c0c000000 0x0280000703000000 0x000000180e000000 0x0000000603800000

def z413 : W := mkw 0x000100e0328e1b6c 0xc00040380ca386db 0x6bc313e0718e3ffd 0x5af0c4f81c638fff

def z414 : W := mkw 0x406c1015d17028b0 0x101b0405745c0a2c 0x3efc103ff1f038fe 0x4fbf040ffc7c0e3f

def z415 : W := mkw 0x0b28881408000000 0x02ca220502000000 0x0000000000000000 0x0000000000000000

def z416 : W := mkw 0x227ba0beb7db49fc 0xc89ee82fadf6d27f 0x3cffe03fffffc0ff 0x8f3ff80ffffff03f

def z417 : W := mkw 0x449771ebf0bef8e9 0x5125dc7afc2fbe3a 0x7efff3fff1fff8ff 0xdfbffcfffc7ffe3f

def z418 : W := mkw 0xc06c1ed5ff743fb4 0xf01b07b57fdd0fed 0xfffc1ffffff03ffe 0x7fff07fffffc0fff

def z419 : W := mkw 0x0e8571bf6c000000 0x03a15c6fdb000000 0x708ff3fffe000003 0xdc23fcffff800000

def z420 : W := mkw 0x007f1ee837ee3f6c 0xc01fc7ba0dfb8fdb 0xefff1ff87ffe3fff 0x7bffc7fe1fff8fff

def z421 : W := mkw 0x4fadf9f7f836f8e1 0x53eb7e7dfe0dbe38 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z422 : W := mkw 0x0fadf9b768000000 0x03eb7e6dda000000 0x708ff3e7f0000003 0xdc23fcf9fc000000

def z423 : W := mkw 0xcfecf917db702db4 0x33fb3e45f6dc0b6d 0xbffcfc3ffff03ffe 0xefff3f0ffffc0fff

def z424 : W := mkw 0x44847143d036f8e1 0x51211c50f40dbe38 0x164ce007807ff8e2 0x85933801e01ffe38

def z425 : W := mkw 0x400000008030e081 0x10000000200c3820 0x040000000071c000 0x01000000001c7000

def z426 : W := mkw 0x0fbfffbf7e000924 0x03efffefdf800249 0xfbffffffff803fff 0xfeffffffffe00fff

def z427 : W := mkw 0x401306e8b6befbed 0xd004c1ba2dafbefb 0xeff31ff87ffffffd 0x7bfcc7fe1fffffff

def z428 : W := mkw 0x44ad79f7f836f8e1 0x512b5e7dfe0dbe38 0xf6fffffffe7ff8e3 0xfdbfffffff9ffe38

def z429 : W := mkw 0x0e1326ff7e8e1b6c 0xc384c9bfdfa386db 0xfbf31fffff8e3ffd 0x7efcc7ffffe38fff

def z430 : W := mkw 0x51fedf4091fffee1 0x547fb7d0247fffb8 0xcfffffc001ffffe3 0xf3fffff0007ffff8

def z431 : W := mkw 0x00120640128c1b24 0x0004819004a306c9 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z432 : W := mkw 0x117b8ee837cf1f6c 0xc45ee3ba0df3c7db 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z433 : W := mkw 0x15ffffe361edb600 0x057ffff8d87b6d80 0xffffffe7f1ffff03 0xfffffff9fc7fffc0

def z434 : W := mkw 0x627fb03fd1fb68f8 0x189fec0ff47eda3e 0x3efff03ff1fff8ff 0xcfbffc0ffc7ffe3f

def z435 : W := mkw 0xc06c18015b602d24 0x301b060056d80b49 0x8ffc1c007ff03f02 0x63ff07001ffc0fc0

def z436 : W := mkw 0x44857123c032e0c1 0x11215c48f00cb830 0x34cfe027807fc0e3 0x8d33f809e01ff038

def z437 : W := mkw 0x0fbedf9d6c000000 0x03efb7e75b000000 0xc0301fd87e000000 0x700c07f61f800000

def z438 : W := mkw 0x0068001401400010 0x001a000500500004 0x083000180180001c 0x020c000600600007

def z439 : W := mkw 0x0192c70000000000 0x0064b1c000000000 0x4003e3c000000001 0x9000f8f000000000

def z440 : W := mkw 0x11d2c74001edb600 0x0474b1d0007b6d80 0x4f43e3c001ffff01 0x93d0f8f0007fffc0

def z441 : W := mkw 0x0fffffbf6d602400 0x03ffffefdb580900 0xfffffffffff03f03 0xfffffffffffc0fc0

def z442 : W := mkw 0x227ba63e87db43dc 0x889ee98fa1f6d0f7 0xbdffec3f8fffc7ff 0xaf7ffb0fe3fff1ff

def z443 : W := mkw 0xd06c1855dbfdbfb4 0x341b061576ff6fed 0xbffc1c3ffffffffe 0x6fff070fffffffff

def z444 : W := mkw 0x0012800000890000 0x0004a00000224000 0x0003e000000fc001 0x8000f8000003f000

def z445 : W := mkw 0x4004100150202820 0x1001040054080a08 0x0200100070003800 0x408004001c000e00

def z446 : W := mkw 0xc06d18f5fb763df4 0x701b463d7edd8f7d 0xffff1ffffffe3fff 0x7fffc7ffffff8fff

def z447 : W := mkw 0x33fbe77e81dfd2d8 0x0cfef9dfa077f4b6 0x7cffe3ff81ffc0ff 0x9f3ff8ffe07ff03f

def z448 : W := mkw 0x048571e370061860 0x41215c78dc018618 0x72cff3e7f00e38e3 0xdcb3fcf9fc038e38

def z449 : W := mkw 0xd1fedf55c9fdb690 0x347fb7d5727f6da4 0xdfffffc781ffff03 0xf7fffff1e07fffc0

def z450 : W := mkw 0x11ecd9400165b400 0x047b365000596d00 0x46cff3c0007ff803 0xd1b3fcf0001ffe00

def z451 : W := mkw 0x007a800001c90000 0x001ea00000724000 0x0830000001800000 0x020c000000600000

def z452 : W := mkw 0x2213a03e809b40d8 0x0884e80fa026d036 0x3003e03f800fc0fd 0x8c00f80fe003f03f

def z453 : W := mkw 0x0000068024000000 0x000001a009000000 0xc0001fc07e000000 0x700007f01f800000

def z454 : W := mkw 0x44ed71f7f176f8f1 0x513b5c7dfc5dbe3c 0x7efff3fff1fff8ff 0xdfbffcfffc7ffe3f

def z455 : W := mkw 0x000100a030020860 0x400040280c008218 0x20000020700000e0 0x080000081c000038

def z456 : W := mkw 0x2268a01681514090 0x089a2805a0545024 0x3cfce03f81f1c0fe 0x8f3f380fe07c703f

def z457 : W := mkw 0x10000040008d9200 0x0400001000236480 0x00000000000fc000 0x000000000003f000

def z458 : W := mkw 0x2040000001c90018 0x0810000000724006 0x080000000180001c 0x0200000000600007

def z459 : W := mkw 0xc07e9815dbf92db4 0x301fa60576fe4b6d 0xbffffc3fffffffff 0xefffff0fffffffff

def z460 : W := mkw 0x0000001480100090 0x0000000520040024 0x3000003f800000fc 0x0c00000fe000003f

def z461 : W := mkw 0xe27e981ddbf92dbc 0x389fa60776fe4b6f 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z462 : W := mkw 0x40000000901248e1 0x5000000024049238 0x00000000000000e0 0x0000000000000038

def z463 : W := mkw 0x440120e3f01658e1 0x51004838fc059638 0x72c313e7f00e38e1 0x5cb0c4f9fc038e38

def z464 : W := mkw 0x0fbff93f48000000 0x03effe4fd2000000 0x30bfe03f80000003 0x8c2ff80fe0000000

def z465 : W := mkw 0x100000400024b600 0x0400001000092d80 0x0300000000003f00 0x00c0000000000fc0

def z466 : W := mkw 0x01fedf0001602400 0x007fb7c000580900 0xcfffffc001f03f03 0xf3fffff0007c0fc0

def z467 : W := mkw 0x448451c17024b821 0x512114705c092e08 0x46cff3c0707ff803 0xd1b3fcf01c1ffe00

def z468 : W := mkw 0x2200201680104090 0x08800805a0041024 0x1000000780000000 0x04000001e0000000

def z469 : W := mkw 0x11ecd9000161a400 0x047b364000586900 0x8ffcfc0001f1ff02 0xe3ff3f00007c7fc0

def z470 : W := mkw 0x023ba6fe368e1b6c 0xc08ee9bf8da386db 0xfbffffffff8e3fff 0xfeffffffffe38fff

def z471 : W := mkw 0x400000401024b821 0x5000001004092e08 0x0200000000003800 0x0080000000000e00

def z472 : W := mkw 0xcfffffffff76fdf5 0x73ffffffffddbf7d 0xffffffffffffffff 0xffffffffffffffff

def z473 : W := mkw 0x223ba03e008b4048 0x088ee80f8022d012 0x30bfe03f800fc003 0x8c2ff80fe003f000

def z474 : W := mkw 0x0fffffbf6dc90000 0x03ffffefdb724000 0xfcffffffffffc003 0xff3ffffffffff000

def z475 : W := mkw 0x3393e76a008fd248 0x0ce4f9da8023f492 0x4003e3c0000fc001 0x9000f8f00003f000

def z476 : W := mkw 0x0068080001400400 0x001a020000500100 0x89300c0001800700 0x224c0300006001c0

def z477 : W := mkw 0x2212800800890008 0x0884a00200224002 0x0000000000000000 0x0000000000000000

def z478 : W := mkw 0x0fbfffff6c8e1248 0xc3efffffdb238492 0xf0bffffffe0e0003 0xfc2fffffff838000

def z479 : W := mkw 0x223ba03e801240d8 0x088ee80fa0049036 0x30bfe03f800000ff 0x8c2ff80fe000003f

def z480 : W := mkw 0x008451400024b000 0x0021145000092c00 0x420013c000003800 0x508004f000000e00

def z481 : W := mkw 0x11ecdf400165b600 0x047b37d000596d80 0xc70cffc00071ff02 0xf1c33ff0001c7fc0

def z482 : W := mkw 0x2269203e815240d8 0x089a480fa0549036 0x3cfc003f81f000fe 0x0f3f000fe07c003f

def z483 : W := mkw 0x40041001d23029a4 0x10010400748c0a69 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z484 : W := mkw 0xc0ec5955db74bdb4 0x303b165576dd2f6d 0xffffffffffffffff 0xffffffffffffffff

def z485 : W := mkw 0x440530a3f03268e1 0x51014c28fc0c9a38 0x36cc1027f07038e2 0x4db30409fc1c0e38

def z486 : W := mkw 0x8fffffbf6f400514 0x23ffffefdbd00145 0xf9bfffffff80071f 0xfe6fffffffe001c7

def z487 : W := mkw 0x03bfff3e00000000 0x00efffcf80000000 0xf0bfffff80000003 0xfc2fffffe0000000

def z488 : W := mkw 0x2213a6ea368f5b6c 0xc884e9ba8da3d6db 0xebf3fff87f8ffffd 0xfafcfffe1fe3ffff

def z489 : W := mkw 0x2040004093df5bfc 0xc810001024f7d6ff 0x0f40000001fffffc 0x03d00000007fffff

def z490 : W := mkw 0x40845141d034b8a0 0x10211450740d2e28 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z491 : W := mkw 0x205306e8b7df5bfc 0xc814c1ba2df7d6ff 0xeff31ff87ffffffd 0x7bfcc7fe1fffffff

def z492 : W := mkw 0x0004100000202000 0x0001040000080800 0x06cc100000703802 0x41b30400001c0e00

def z493 : W := mkw 0x0000000000000000 0x0000000000000000 0xa0b01c387e000000 0x682c070e1f800000

def z494 : W := mkw 0x000000001202096c 0xc00000000480825b 0x00000000000000fc 0x000000000000003f

def z495 : W := mkw 0x400100e0b036f8e1 0x500040382c0dbe38 0x66c313e0707ff8e1 0x59b0c4f81c1ffe38

def z496 : W := mkw 0x0e0120aa24000000 0x0380482a89000000 0x0000000000000000 0x0000000000000000

def z497 : W := mkw 0x007b06fcb7de1bfc 0xc01ec1bf2df786ff 0xffff1ffffffe3fff 0x7fffc7ffffff8fff

def z498 : W := mkw 0x0fbeff1748000000 0x03efbfc5d2000000 0xd0bfffc780000003 0xf42ffff1e0000000

def z499 : W := mkw 0x0000200280104080 0x00000800a0041020 0x140ce0078071c002 0x85033801e01c7000

def z500 : W := mkw 0x11c45f4001edb600 0x047117d0007b6d80 0xcf401fc001ffff00 0x73d007f0007fffc0

def z501 : W := mkw 0x448161e3f016d8e1 0x51205878fc05b638 0x7003e3e7f00fc0e1 0x9c00f8f9fc03f038

def z502 : W := mkw 0x2200a00200014000 0x0880280080005000 0x0000e0000001c000 0x8000380000007000

def z503 : W := mkw 0xc4ec59d5fb74bdb5 0x713b16757edd2f6d 0xfffc1ffffff03ffe 0x7fff07fffffc0fff

def z504 : W := mkw 0xe26cb817c9716490 0x389b2e05f25c5924 0x140ce0078071c002 0x85033801e01c7000

def z505 : W := mkw 0x4fbfffbffc3028a0 0x13efffefff0c0a28 0xf6fffffffe7038e3 0xfdbfffffff9c0e38

def z506 : W := mkw 0x400120629036f8e1 0x50004818a40dbe38 0x36cfe027807ff8e3 0x8db3f809e01ffe38

def z507 : W := mkw 0x227aa01681d94090 0x089ea805a0765024 0x1cffe00781ffc003 0x873ff801e07ff000

def z508 : W := mkw 0x11ffdfe825efb648 0xc47ff7fa097bed92 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z509 : W := mkw 0x003f1efd7e8e1b6c 0xc00fc7bf5fa386db 0xfbff1fffff8e3fff 0x7effc7ffffe38fff

def z510 : W := mkw 0x007b86e837cf1b6c 0xc01ee1ba0df3c6db 0xeffffff87fffffff 0xfbfffffe1fffffff

def z511 : W := mkw 0xc48571f7fa36f9f5 0x71215c7dfe8dbe7d 0x76cff3fffe7ff8ff 0xddb3fcffff9ffe3f

def z512 : W := mkw 0x0040000081500090 0x0010000020540024 0x0c40000001f000fc 0x03100000007c003f

def z513 : W := mkw 0x448571a3f032e8e1 0x51215c68fc0cba38 0x340ce027f071c0e2 0x8d033809fc1c7038

def z514 : W := mkw 0x1192c740008d9200 0x0464b1d000236480 0xcbf3ffc0018fff01 0xf2fcfff00063ffc0

def z515 : W := mkw 0x66fff7fff7fffbfd 0xd9bffdfffdfffeff 0xffffffffffffffff 0xffffffffffffffff

def z516 : W := mkw 0x2200001c00000018 0x0880000700000006 0x000000180000001c 0x0000000600000007

def z517 : W := mkw 0x1112860000890200 0x0444a18000224080 0x0000000000000000 0x0000000000000000

def z518 : W := mkw 0x001306e8368e1b6c 0xc004c1ba0da386db 0x600303f87e0e00fd 0x1800c0fe1f83803f

def z519 : W := mkw 0xe040000093fb6dfc 0x3810000024fedb7f 0x0f40000001fffffc 0x03d00000007fffff

def z520 : W := mkw 0x049367ea368edb6d 0xc124d9fa8da3b6db 0xebf3fff87f8ffffd 0xfafcfffe1fe3ffff

def z521 : W := mkw 0x55ffffebf7ffffed 0xd57ffffafdfffffb 0xffffffffffffffff 0xffffffffffffffff

def z522 : W := mkw 0x31fedf4081fff6d8 0x0c7fb7d0207ffdb6 0xcfffffc001ffffff 0xf3fffff0007fffff

def z523 : W := mkw 0x00130668008e1248 0x0004c19a00238492 0xebf31ff8018e3ffd 0x7afcc7fe00638fff

def z524 : W := mkw 0x2201202a00024048 0x0880480a80009012 0x0000000000000000 0x0000000000000000

def z525 : W := mkw 0xc4c571e3f376fdf5 0x71315c78fcddbf7d 0x7fcff3e7f1ffffff 0xdff3fcf9fc7fffff

def z526 : W := mkw 0x55fedfc171edbe21 0x557fb7f05c7b6f88 0xcfffffc071ffff03 0xf3fffff01c7fffc0

def z527 : W := mkw 0x000100e83606196c 0xc000403a0d81865b 0x62c313f87e0e38fd 0x58b0c4fe1f838e3f

def z528 : W := mkw 0x448471c3f034f8a1 0x51211c70fc0d3e28 0x560cf3c7f071f802 0xd5833cf1fc1c7e00

def z529 : W := mkw 0x227ba6fea5df52d8 0xc89ee9bfa977d4b6 0x7cffe3ff81ffc0ff 0x9f3ff8ffe07ff03f

def z530 : W := mkw 0xcfffffbfed702490 0x33ffffeffb5c0924 0xf4bffffffe700003 0xfd2fffffff9c0000

def z531 : W := mkw 0xc068001493702db4 0x301a000524dc0b6d 0x3ffc003f81f03ffe 0x0fff000fe07c0fff

def z532 : W := mkw 0x040120a220024041 0x4100482888009010 0x0000000000000000 0x0000000000000000

def z533 : W := mkw 0x448571e3e036f0c1 0x51215c78f80dbc30 0x540fe3c7807fc003 0x9503f8f1e01ff000

def z534 : W := mkw 0x0000001548000000 0x0000000552000000 0x3000003ffe000000 0x0c00000fff800000

def z535 : W := mkw 0x0b3bae3e0c000000 0x02ceeb8f83000000 0xb0bfec3f8e000003 0xac2ffb0fe3800000

def z536 : W := mkw 0xc07e1e55dbfc3fb4 0x301f879576ff0fed 0xffff1ffffffe3fff 0x7fffc7ffffff8fff

def z537 : W := mkw 0x2041202281db40d8 0x08104808a076d036 0x3ccfe02781ffc0ff 0x8f33f809e07ff03f

def z538 : W := mkw 0x001306e8368e1b6c 0xc004c1ba0da386db 0x4b4303c0018e3ffd 0x12d0c0f000638fff

def z539 : W := mkw 0x2068001481db40d8 0x081a00052076d036 0x3cfc003f81ffc0fe 0x0f3f000fe07ff03f

def z540 : W := mkw 0xd1ec5f55db74bfb4 0x347b17d576dd2fed 0xfffc1ffffff03ffe 0x7fff07fffffc0fff

def z541 : W := mkw 0xc0171ee97eae3f6c 0xf005c7ba5fab8fdb 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z542 : W := mkw 0x000006c0368e1b6c 0xc00001b00da386db 0xcb401fc07f8e3ffc 0x72d007f01fe38fff

def z543 : W := mkw 0x449757e976aebb6d 0xd125d5fa5dabaedb 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z544 : W := mkw 0x227ba03e93db49fc 0x089ee80fa4f6d27f 0xbffffc3fffffffff 0xefffff0fffffffff

def z545 : W := mkw 0x55857fe3f036fee1 0x55615ff8fc0dbfb8 0xf7cfffe7f07fffe3 0xfdf3fff9fc1ffff8

def z546 : W := mkw 0x0080414000049000 0x0020105000012400 0x4003e3c0000fc001 0x9000f8f00003f000

def z547 : W := mkw 0xc0041015da3029b4 0x30010405768c0a6d 0x36cc103ffe7038fe 0x4db3040fff9c0e3f

def z548 : W := mkw 0x007b802801cb0048 0x001ee00a0072c012 0x2cffe03801ffc0ff 0x8b3ff80e007ff03f

def z549 : W := mkw 0xc0400015db702db4 0x3010000576dc0b6d 0x3f40003ffff03ffc 0x0fd0000ffffc0fff

def z550 : W := mkw 0xdffffffffffdbfb4 0x37ffffffffff6fed 0xffffffffffffffff 0xffffffffffffffff

def z551 : W := mkw 0x0f93e7ea368e1b6c 0xc3e4f9fa8da386db 0xebf3fff87f8e3ffd 0xfafcfffe1fe38fff

def z552 : W := mkw 0x668571fff036f8f9 0x59a15c7ffc0dbe3e 0x76cff3fff07ff8ff 0xddb3fcfffc1ffe3f

def z553 : W := mkw 0x0fbfffbfec1240c0 0x03efffeffb049030 0xf4fffffffe7fc0e3 0xfd3fffffff9ff038

def z554 : W := mkw 0x00fed14001edb000 0x003fb450007b6c00 0x4efff3c001fff803 0xd3bffcf0007ffe00

def z555 : W := mkw 0xc040000093702db4 0x3010000024dc0b6d 0xaff01c387ff03ffc 0x6bfc070e1ffc0fff

def z556 : W := mkw 0x6ffffffffdfff8f9 0x5bffffffff7ffe3e 0xfefffffffffff8ff 0xffbffffffffffe3f

def z557 : W := mkw 0x227a801c01c90018 0x089ea00700724006 0x0cffe01801ffc01f 0x833ff806007ff007

def z558 : W := mkw 0x01bedf1548000000 0x006fb7c552000000 0xf0bffffffe000003 0xfc2fffffff800000

def z559 : W := mkw 0x0fbfffff6c06d041 0x43efffffdb01b410 0xf0bffffffe0fc003 0xfc2fffffff83f000

def z560 : W := mkw 0x1052064001edb600 0x04148190007b6d80 0xcff31fc001ffff01 0x73fcc7f0007fffc0

def z561 : W := mkw 0x0fbfffff7c061860 0x43efffffdf018618 0xf2fffffffe0e38e3 0xfcbfffffff838e38

def z562 : W := mkw 0x227ba02a01cb4048 0x089ee80a8072d012 0x0cffe00001ffc003 0x833ff800007ff000

def z563 : W := mkw 0x00130628068a034c 0x8004c18a01a280d3 0xa9f30c380f8e07fd 0x2a7cc30e03e381ff

def z564 : W := mkw 0x2fffffffffdf5bfc 0xcbfffffffff7d6ff 0xffffffffffffffff 0xffffffffffffffff

def z565 : W := mkw 0x11975fe836aebf6c 0xc465d7fa0dabafdb 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z566 : W := mkw 0x227fb83fc9db40d8 0x089fee0ff276d036 0xbcfffc3fffffc0ff 0xef3fff0ffffff03f

def z567 : W := mkw 0x3040004081fff6d8 0x0c100010207ffdb6 0x0f40000001fffffc 0x03d00000007fffff

def z568 : W := mkw 0xcfbfffbffe1009b4 0x33efffefff84026d 0xf0bffffffe0000ff 0xfc2fffffff80003f

def z569 : W := mkw 0x0fbfffbf6c000000 0x03efffefdb000000 0x500fe3c780000003 0x9403f8f1e0000000

def z570 : W := mkw 0xc0680015db5009b4 0x301a000576d4026d 0x3cfc003ffff000fe 0x0f3f000ffffc003f

def z571 : W := mkw 0x0fbfffff7e041b24 0xc3efffffdf8106c9 0xf3bffffffe003f03 0xfcefffffff800fc0

def z572 : W := mkw 0x0012060804880208 0x8004818201220082 0x0000000000000000 0x0000000000000000

def z573 : W := mkw 0x003a800000000000 0x000ea00000000000 0x00bfe00000000003 0x802ff80000000000

def z574 : W := mkw 0x402c1815d83028a0 0x100b0605760c0a28 0xb6fc1c3ffe7038e2 0x6dbf070fff9c0e38

def z575 : W := mkw 0x00130028128a096c 0x0004c00a04a2825b 0xabf31c387f8e3ffd 0x6afcc70e1fe38fff

def z576 : W := mkw 0xe27fb83fc9fb64d8 0x389fee0ff27ed936 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z577 : W := mkw 0x027ba03e01c90000 0x009ee80f80724000 0x3cffe03f81ffc003 0x8f3ff80fe07ff000

def z578 : W := mkw 0x0000000000000000 0x0000000000000000 0x04cfe000007fc003 0x8133f800001ff000

def z579 : W := mkw 0x66ecf117c171e091 0x19bb3c45f05c7824 0x140ce0078071c002 0x85033801e01c7000

def z580 : W := mkw 0x449777e3f0befae1 0x5125ddf8fc2fbeb8 0xffffffe7f1ffffe3 0xfffffff9fc7ffff8

def z581 : W := mkw 0x448451014020a001 0x1121144050082800 0x0000000000000000 0x0000000000000000

def z582 : W := mkw 0x11fedf4807edb70c 0x847fb7d201fb6dc3 0xcfffffd80fffff1f 0xf3fffff603ffffc7

def z583 : W := mkw 0x00120648068c130c 0x8004819201a304c3 0xcbf31fd80f8e3f1d 0x72fcc7f603e38fc7

def z584 : W := mkw 0x00130068128e1b6c 0xc004c01a04a386db 0x2bf30038018e3ffd 0x0afcc00e00638fff

def z585 : W := mkw 0x00000040128e1b6c 0xc000001004a386db 0xabf01c387f8e3ffc 0x6afc070e1fe38fff

def z586 : W := mkw 0xc01306fdfe9e1bfc 0xf004c1bf7fa786ff 0xfbf31fffff8e3ffd 0x7efcc7ffffe38fff

def z587 : W := mkw 0x448571a3f01248e1 0x51215c68fc049238 0x708ff3e7f00000e3 0xdc23fcf9fc000038

def z588 : W := mkw 0x448451c1f036f8e1 0x512114707c0dbe38 0x464013c0707ff8e0 0x519004f01c1ffe38

def z589 : W := mkw 0x20000000008b4048 0x080000000022d012 0x00000000000fc000 0x000000000003f000

def z590 : W := mkw 0x002c181548000000 0x000b060552000000 0x100c000780000002 0x04030001e0000000

def z591 : W := mkw 0x20000000801240d8 0x0800000020049036 0x00000000000000fc 0x000000000000003f

def z592 : W := mkw 0x1193c7e8368f9b6c 0xc464f1fa0da3e6db 0xebf3fff87f8ffffd 0xfafcfffe1fe3ffff

def z593 : W := mkw 0x5597f7e3f0bffae1 0x5565fdf8fc2ffeb8 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z594 : W := mkw 0x1193c7e8248f9248 0xc464f1fa0923e492 0x4003e3c0000fc001 0x9000f8f00003f000

def z595 : W := mkw 0x448571e37024b821 0x51215c78dc092e08 0x728ff3e7f0003803 0xdca3fcf9fc000e00

def z596 : W := mkw 0x001306e8368e1b6c 0xc004c1ba0da386db 0xc3031fc07e0e3f01 0x70c0c7f01f838fc0

def z597 : W := mkw 0x0fbfffff6c8c1200 0x03efffffdb230480 0xfbffffffff8e3f03 0xfeffffffffe38fc0

def z598 : W := mkw 0xc004180148202400 0x3001060052080900 0x0000000000000000 0x0000000000000000

def z599 : W := mkw 0x2268801401410010 0x089a200500504004 0x0000000000000000 0x0000000000000000

def z600 : W := mkw 0x117a8e0807c9070c 0x845ea38201f241c3 0x89300c180f80071c 0x224c030603e001c7

def z601 : W := mkw 0x0fbfffff6c24b000 0x03efffffdb092c00 0xf6fffffffe7ff803 0xfdbfffffff9ffe00

def z602 : W := mkw 0x007ba02281db40c0 0x001ee808a076d030 0x3cffe02781ffc0e3 0x8f3ff809e07ff038

def z603 : W := mkw 0x0000000010000820 0x0000000004000208 0x22c01020700038e0 0x48b004081c000e38

def z604 : W := mkw 0xc4ed79b7fb702db4 0x313b5e6dfedc0b6d 0xfffffffffff03fff 0xfffffffffffc0fff

def z605 : W := mkw 0x627ba07e91fff8f9 0x589ee81fa47ffe3e 0x3effe03f81fff8ff 0x8fbff80fe07ffe3f

def z606 : W := mkw 0x11fedf4001edb600 0x047fb7d0007b6d80 0x440fe3c0007fc003 0x9103f8f0001ff000

def z607 : W := mkw 0xc02c1815da1009b4 0x300b06057684026d 0xb0bc1c3ffe0000fe 0x6c2f070fff80003f

def z608 : W := mkw 0x0e2d38bf6c000000 0x038b4e2fdb000000 0xb0bc1c3ffe000002 0x6c2f070fff800000

def z609 : W := mkw 0x117a8e4001edb600 0x045ea390007b6d80 0x8f700c0001ffff00 0x23dc0300007fffc0

def z610 : W := mkw 0xc06c1815db702db4 0x301b060576dc0b6d 0x1f4c000781f03ffe 0x07d30001e07c0fff

def z611 : W := mkw 0x4facf917c830e081 0x13eb3e45f20c3820 0x140ce0078071c002 0x85033801e01c7000

def z612 : W := mkw 0x000106e036061b64 0xc00041b80d8186d9 0xe3c31fe07e0e3fe1 0x78f0c7f81f838ff8

def z613 : W := mkw 0x0012060804000000 0x0004818201000000 0x80300c180e000000 0x200c030603800000

def z614 : W := mkw 0xc06c180093702db4 0x301b060024dc0b6d 0x8ffc1c0001f03ffe 0x63ff0700007c0fff

def z615 : W := mkw 0xc000000012202d24 0x3000000004880b49 0x0300000000003f00 0x00c0000000000fc0

def z616 : W := mkw 0xa27a881c0bc9051c 0x289ea20702f24147 0x89300c180f80071c 0x224c030603e001c7

def z617 : W := mkw 0x0012060816880b2c 0x8004818205a202cb 0xabf01c387f803ffc 0x6afc070e1fe00fff

def z618 : W := mkw 0x0d845fc17e041b24 0xc36117f05f8106c9 0xc3001fc07e003f00 0x70c007f01f800fc0

def z619 : W := mkw 0x11ffdfe031efbe60 0x447ff7f80c7bef98 0xefffffe071ffffe3 0xfbfffff81c7ffff8

def z620 : W := mkw 0x449777ebf4befae9 0xd125ddfafd2fbeba 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z621 : W := mkw 0x001306a8248a0048 0x0004c1aa09228012 0xe8f31ff87f8e00fd 0x7a3cc7fe1fe3803f

def z622 : W := mkw 0xc07f1ebdff702db4 0x301fc7af7fdc0b6d 0xffff1ffffff03fff 0x7fffc7fffffc0fff

def z623 : W := mkw 0x207a800081db40d8 0x081ea0002076d036 0x0cffe00001ffc0ff 0x833ff800007ff03f

def z624 : W := mkw 0x11fedf0001e9a600 0x047fb7c0007a6980 0x8d3cec0001f1c702 0xa34f3b00007c71c0

def z625 : W := mkw 0x006c1815c9500090 0x001b060572540024 0xbcfc1c3ffff000fe 0x6f3f070ffffc003f

def z626 : W := mkw 0x01bfdfe8368e1b6c 0xc06ff7fa0da386db 0xebfffff87f8e3fff 0xfafffffe1fe38fff

def z627 : W := mkw 0x800000140a000114 0x2000000502800045 0x000000180e00001c 0x0000000603800007

def z628 : W := mkw 0xc4ed79f7f976fcf1 0x713b5e7dfe5dbf3c 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z629 : W := mkw 0x048571e22026f041 0x41215c788809bc10 0x46cff3c0007ff803 0xd1b3fcf0001ffe00

def z630 : W := mkw 0x001306e8248e1248 0xc004c1ba09238492 0x68f303f8018e00fd 0x1a3cc0fe0063803f

def z631 : W := mkw 0x013a8e0000000000 0x004ea38000000000 0x80300c0000000000 0x200c030000000000

def z632 : W := mkw 0x1ffeff5749edb600 0x07ffbfd5d27b6d80 0xdfffffc781ffff03 0xf7fffff1e07fffc0

def z633 : W := mkw 0x2269a03e815340d8 0x089a680fa054d036 0x340ce03f8071c0fe 0x8d03380fe01c703f

def z634 : W := mkw 0x00012022801240c0 0x00004808a0049030 0x30000027800000e0 0x0c000009e0000038

def z635 : W := mkw 0x05bfffa360000000 0x016fffe8d8000000 0xf0bfffe7f0000003 0xfc2ffff9fc000000

def z636 : W := mkw 0xc0000015c8100090 0x3000000572040024 0x1000000780000000 0x04000001e0000000

def z637 : W := mkw 0x54c571e3f1fffee1 0x55315c78fc7fffb8 0x7fcff3e7f1ffffe3 0xdff3fcf9fc7ffff8

def z638 : W := mkw 0xc06d3837db726df4 0x301b4e0df6dc9b7d 0xbffffc3fffffffff 0xefffff0fffffffff

def z639 : W := mkw 0x00000000008a0048 0x0000000000228012 0x08400000018e00fc 0x021000000063803f

def z640 : W := mkw 0x2053002881db40d8 0x0814c00a2076d036 0x2cf3003801ffc0fd 0x0b3cc00e007ff03f

def z641 : W := mkw 0x4e8571fffc36f8e1 0x53a15c7fff0dbe38 0x76cff3fffe7ff8e3 0xddb3fcffff9ffe38

def z642 : W := mkw 0xe26d383fdb726dfc 0x389b4e0ff6dc9b7f 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z643 : W := mkw 0x001300e8308e1868 0x4004c03a0c23861a 0x6af313f8718e38fd 0x5abcc4fe1c638e3f

def z644 : W := mkw 0x023fb83f48000000 0x008fee0fd2000000 0xb0bffc3ffe000003 0xec2fff0fff800000

def z645 : W := mkw 0x001306a83602096c 0xc004c1aa0d80825b 0xe0b31ff87e0000fd 0x782cc7fe1f80003f

def z646 : W := mkw 0x11ffdfe825edb600 0x047ff7fa097b6d80 0xeffffff87fffff03 0xfbfffffe1fffffc0

def z647 : W := mkw 0x1168880001410400 0x045a220000504100 0x0000000000000000 0x0000000000000000

def z648 : W := mkw 0x448551e17026b861 0x512154785c09ae18 0x62c313e0700e38e1 0x58b0c4f81c038e38

def z649 : W := mkw 0x0f97ffab6c000000 0x03e5ffeadb000000 0xc003ffc07e000001 0xf000fff01f800000

def z650 : W := mkw 0xc06c1815db702db4 0x301b060576dc0b6d 0x970c1c07fe703f02 0x65c30701ff9c0fc0

def z651 : W := mkw 0x0040000001602400 0x0010000000580900 0x0f40000001f03f00 0x03d00000007c0fc0

def z652 : W := mkw 0x46bff1fff036f8e1 0x51affc7ffc0dbe38 0x76fff3fff07ff8e3 0xddbffcfffc1ffe38

def z653 : W := mkw 0x006c181481702490 0x001b0605205c0924 0xbffc1c3f81f03ffe 0x6fff070fe07c0fff

def z654 : W := mkw 0xc00000015a000924 0x3000000056800249 0x000000007e000000 0x000000001f800000

def z655 : W := mkw 0xc46d38b7fb726df5 0x711b4e2dfedc9b7d 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z656 : W := mkw 0x806c18154b400514 0x201b060552d00145 0xb9bc1c3fff80071e 0x6e6f070fffe001c7

def z657 : W := mkw 0x55845fc17024be21 0x556117f05c092f88 0xc3001fc070003f00 0x70c007f01c000fc0

def z658 : W := mkw 0x40000001d01008a0 0x1000000074040228 0x30000027f00000e0 0x0c000009fc000038

def z659 : W := mkw 0xc06c1855dbfe3ffc 0xf01b061576ff8fff 0xbffc1c3ffffe3ffe 0x6fff070fffff8fff

def z660 : W := mkw 0x0d84590148000000 0x0361164052000000 0x0000000000000000 0x0000000000000000

def z661 : W := mkw 0xe6fff9fffbfffdfd 0x79bffe7ffeffff7f 0xffffffffffffffff 0xffffffffffffffff

def z662 : W := mkw 0x11845fc03624bf24 0xc46117f00d892fc9 0xc3001fc07e003f00 0x70c007f01f800fc0

def z663 : W := mkw 0x000120e2b01658e0 0x40004838ac059638 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z664 : W := mkw 0x006c180001602400 0x001b060000580900 0x040c000000700002 0x01030000001c0000

def z665 : W := mkw 0x0201203e00000000 0x0080480f80000000 0x3000003f80000000 0x0c00000fe0000000

def z666 : W := mkw 0x117e9e0001e92600 0x045fa780007a4980 0x8ffc1c0001f03f02 0x63ff0700007c0fc0

def z667 : W := mkw 0x000000000288030c 0x8000000000a200c3 0x090000000180071c 0x02400000006001c7

def z668 : W := mkw 0xc06c1815d9702cb0 0x301b0605765c0b2c 0x36cc1027f07038e2 0x4db30409fc1c0e38

def z669 : W := mkw 0xa27ba83e8bdb45dc 0x289eea0fa2f6d177 0xbdffec3f8fffc7ff 0xaf7ffb0fe3fff1ff

def z670 : W := mkw 0x0012060000000000 0x0004818000000000 0xc0b31fc000000001 0x702cc7f000000000

def z671 : W := mkw 0x001300a8368a096c 0xc004c02a0da2825b 0x28f300387f8e00fd 0x0a3cc00e1fe3803f

def z672 : W := mkw 0x11ec5f400164b600 0x047b17d000592d80 0xcffc1fc001f03f02 0x73ff07f0007c0fc0

def z673 : W := mkw 0x2213a02a809b40c8 0x0884e80aa026d032 0x34cfe027807fc0e3 0x8d33f809e01ff038

def z674 : W := mkw 0x0e00201748000000 0x03800805d2000000 0x1000000780000000 0x04000001e0000000

def z675 : W := mkw 0x048161a220000000 0x0120586888000000 0x4003e3c000000001 0x9000f8f000000000

def z676 : W := mkw 0x660120bff01248f9 0x5980482ffc04923e 0x3000003ff00000fc 0x0c00000ffc00003f

def z677 : W := mkw 0xcfbfffbf7e202d24 0x33efffefdf880b49 0xf3bffffffe003f03 0xfcefffffff800fc0

def z678 : W := mkw 0x001306e8248e1248 0xc004c1ba09238492 0xe0b31ff87e0e0001 0x782cc7fe1f838000

def z679 : W := mkw 0x227ba03e81db40d8 0x089ee80fa076d036 0x3830003f818000fc 0x0e0c000fe060003f

def z680 : W := mkw 0x023ba03e008a0048 0x008ee80f80228012 0x38ffe03f818e00ff 0x8e3ff80fe063803f

def z681 : W := mkw 0x227ba03e81db40d8 0x089ee80fa076d036 0x140fe007807fc003 0x8503f801e01ff000

def z682 : W := mkw 0x0001202200000000 0x0000480880000000 0x308fe02780000003 0x8c23f809e0000000

def z683 : W := mkw 0xd17e9e15dbf92fb4 0x345fa78576fe4bed 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z684 : W := mkw 0x33fff93e81fbe4d8 0x0cfffe4fa07ef936 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z685 : W := mkw 0x00130028008a0048 0x0004c00a00228012 0x00030000000e0001 0x0000c00000038000

def z686 : W := mkw 0x11fedf4013edbf24 0x047fb7d004fb6fc9 0xeffffff87fffffff 0xfbfffffe1fffffff

def z687 : W := mkw 0x408451409036f8e1 0x50211450240dbe38 0x46cff3c0007ff8e3 0xd1b3fcf0001ffe38

def z688 : W := mkw 0x11fedf4001edb600 0x047fb7d0007b6d80 0xcb301fc001803f00 0x72cc07f000600fc0

def z689 : W := mkw 0xc4ec7917db70edb5 0x313b1e45f6dc3b6d 0xbffcfc3ffff1fffe 0xefff3f0ffffc7fff

def z690 : W := mkw 0x001306e8248e1248 0xc004c1ba09238492 0xcbf31fc0018e3f01 0x72fcc7f000638fc0

def z691 : W := mkw 0x00000040008e1248 0xc000001000238492 0x00000000000e0000 0x0000000000038000

def z692 : W := mkw 0x806808141b400d34 0x201a020506d0034d 0xabf01c387f803ffc 0x6afc070e1fe00fff

def z693 : W := mkw 0x007b003c81da00d8 0x001ec00f20768036 0x3cff003f81fe00ff 0x0f3fc00fe07f803f

def z694 : W := mkw 0x00120648168e1b6c 0xc004819205a386db 0x8b700c180f8e3ffc 0x22dc030603e38fff

def z695 : W := mkw 0x01acd90000000000 0x006b364000000000 0x000ce00000000002 0x8003380000000000

def z696 : W := mkw 0x448571e3f036f8e1 0x51215c78fc0dbe38 0x720013e7f00038e0 0x5c8004f9fc000e38

def z697 : W := mkw 0xd1fedf415bedbf24 0x347fb7d056fb6fc9 0xcfffffc07fffff03 0xf3fffff01fffffc0

def z698 : W := mkw 0x227ba07e93df5bfc 0xc89ee81fa4f7d6ff 0x3fffe03f81ffffff 0x8ffff80fe07fffff

def z699 : W := mkw 0x0001002000020040 0x0000400800008010 0x20c30020000e00e1 0x0830c00800038038

def z700 : W := mkw 0x2e7ba0bfeddb40d8 0x0b9ee82ffb76d036 0x3cffe03fffffc0ff 0x8f3ff80ffffff03f

def z701 : W := mkw 0xc05306e8b7fe3ffc 0xf014c1ba2dff8fff 0xeff31ff87ffe3ffd 0x7bfcc7fe1fff8fff

def z702 : W := mkw 0x0000000002000104 0x0000000000800041 0x89300c180f80071c 0x224c030603e001c7

def z703 : W := mkw 0x66fff13fc1fbe0d9 0x19bffc4ff07ef836 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z704 : W := mkw 0x049777eb768e1b6c 0xc125ddfadda386db 0xfbffffffff8e3fff 0xfeffffffffe38fff

def z705 : W := mkw 0x11fedf4013efbf6c 0xc47fb7d004fbefdb 0xcfffffc001ffffff 0xf3fffff0007fffff

def z706 : W := mkw 0x1593e7e2208fd241 0x4564f9f88823f490 0x4003e3c0000fc001 0x9000f8f00003f000

def z707 : W := mkw 0x4e0120bffe1249ed 0xd380482fff84927b 0x3000003ffe0000fc 0x0c00000fff80003f

def z708 : W := mkw 0x207a801481db40d8 0x081ea0052076d036 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z709 : W := mkw 0x117a8e1409c90600 0x045ea38502724180 0x89300c180f800700 0x224c030603e001c0

def z710 : W := mkw 0x048161e2b016d8e1 0x41205878ac05b638 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z711 : W := mkw 0x0d977fab6c000000 0x0365dfeadb000000 0xf0bffffffe000003 0xfc2fffffff800000

def z712 : W := mkw 0x2040200281db40d8 0x08100800a076d036 0x1c4ce00781ffc0fe 0x87133801e07ff03f

def z713 : W := mkw 0x1d845fc17e24bf24 0xc76117f05f892fc9 0xc3001fc07e003f00 0x70c007f01f800fc0

def z714 : W := mkw 0x11fedf4805edb608 0x847fb7d2017b6d82 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z715 : W := mkw 0xd16c9815db712db4 0x345b260576dc4b6d 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z716 : W := mkw 0x00fe5f4001ecb600 0x003f97d0007b2d80 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z717 : W := mkw 0x0012060012000924 0x0004818004800249 0xebf31ff87f803ffd 0x7afcc7fe1fe00fff

def z718 : W := mkw 0x3fffffbf6dc90618 0x0fffffefdb724186 0xf9bfffffff80071f 0xfe6fffffffe001c7

def z719 : W := mkw 0x2269a03e81db40d8 0x089a680fa076d036 0x3c4ce03f81ffc0fe 0x8f13380fe07ff03f

def z720 : W := mkw 0x3b7bae3e8ddb46d8 0x0edeeb8fa376d1b6 0xbdffec3f8fffc7ff 0xaf7ffb0fe3fff1ff

def z721 : W := mkw 0x0fbbe7be24000000 0x03eef9ef89000000 0xf0bffffffe000003 0xfc2fffffff800000

def z722 : W := mkw 0x227a861c01c90218 0x089ea18700724086 0x89300c180180071c 0x224c0306006001c7

def z723 : W := mkw 0x008451400024b000 0x0021145000092c00 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z724 : W := mkw 0x048571e2a036f0c1 0x41215c78a80dbc30 0x76cff3e7807ff8e3 0xddb3fcf9e01ffe38

def z725 : W := mkw 0x00012036801240d0 0x0000480da0049034 0x34cfe03f807fc0ff 0x8d33f80fe01ff03f

def z726 : W := mkw 0x1fffffbf6de92600 0x07ffffefdb7a4980 0xfffffffffff03f03 0xfffffffffffc0fc0

def z727 : W := mkw 0x2268a6d6b7555bb4 0xc89a29b5add556ed 0xd70cffc7fe71ff02 0xf5c33ff1ff9c7fc0

def z728 : W := mkw 0x66fed1dd71edb839 0x59bfb4775c7b6e0e 0x4a3013d87180381c 0x528c04f61c600e07

def z729 : W := mkw 0x1bfedf5d4dedb600 0x06ffb7d7537b6d80 0xffffffffffffff03 0xffffffffffffffc0

def z730 : W := mkw 0x227a861c05c90018 0x089ea18701724006 0x88300c180f80001c 0x220c030603e00007

def z731 : W := mkw 0x400000409236fbe5 0xd0000010248dbef9 0x07400000007fffe0 0x01d00000001ffff8

def z732 : W := mkw 0xd040004093ffbffc 0xf410001024ffefff 0x0f40000001fffffc 0x03d00000007fffff

def z733 : W := mkw 0x557baea3f1db4ee1 0x555eeba8fc76d3b8 0xb9300c27f18007e0 0x2e4c0309fc6001f8

def z734 : W := mkw 0xd192c755da9d9bb4 0x3464b1d576a766ed 0x7003e3fffe0fc0fd 0x9c00f8ffff83f03f

def z735 : W := mkw 0x11fedf5401edb610 0x047fb7d5007b6d84 0xcfffffd801ffff1f 0xf3fffff6007fffc7

def z736 : W := mkw 0x2269a03e815340d8 0x089a680fa054d036 0x34cfe03f807fc0ff 0x8d33f80fe01ff03f

def z737 : W := mkw 0x1e4120ff6dedb600 0x0790483fdb7b6d80 0x3f40003fffffff00 0x0fd0000fffffffc0

def z738 : W := mkw 0x05bfffab64000000 0x016fffead9000000 0xf0bffffffe000003 0xfc2fffffff800000

def z739 : W := mkw 0x0bbedf1d4c000000 0x02efb7c753000000 0xf0bffffffe000003 0xfc2fffffff800000

def z740 : W := mkw 0x0f3baebf6c000000 0x03ceebafdb000000 0xf0b31ffffe000001 0x7c2cc7ffff800000

def z741 : W := mkw 0x0dbf5fbd6c000000 0x036fd7ef5b000000 0xf0bf1ffffe000003 0x7c2fc7ffff800000

def z742 : W := mkw 0x000120e2a01650c0 0x40004838a8059430 0x74cfe3e7807fc0e3 0x9d33f8f9e01ff038

def z743 : W := mkw 0x0fadffbf6c000000 0x03eb7fefdb000000 0xf00cfffffe000002 0xfc033fffff800000

def z744 : W := mkw 0x0b3f9ebd6c000000 0x02cfe7af5b000000 0xf0bf1ffffe000003 0x7c2fc7ffff800000

def z745 : W := mkw 0x000100a032000924 0x000040280c800249 0xebf31ff87f803ffd 0x7afcc7fe1fe00fff

def z746 : W := mkw 0x0000064012041b24 0x00000190048106c9 0xebf01ff87f803ffc 0x7afc07fe1fe00fff

def z747 : W := mkw 0x000100e83606196c 0xc000403a0d81865b 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z748 : W := mkw 0x0dbfffa36c000000 0x036fffe8db000000 0xf0bfffe7fe000003 0xfc2ffff9ff800000

def z749 : W := mkw 0x2fbfffbf6c890008 0x0befffefdb224002 0xf0bffffffe000003 0xfc2fffffff800000

def z750 : W := mkw 0x003e1e1548000000 0x000f878552000000 0xf0bf1ffffe000003 0x7c2fc7ffff800000

def z751 : W := mkw 0x0f93e7bf6c000000 0x03e4f9efdb000000 0xf0b3fffffe000001 0xfc2cffffff800000

def z752 : W := mkw 0x2b7a861c05c90018 0x0adea18701724006 0x083000180180001c 0x020c000600600007

def z753 : W := mkw 0x4496770bc6b8e38d 0x91259dc2f1ae38e3 0x9d3cec1f8ff1c71e 0xa74f3b07e3fc71c7

def z754 : W := mkw 0x001206c0368c1b24 0xc00481b00da306c9 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z755 : W := mkw 0x048471434024b000 0x01211c50d0092c00 0x56cff3c7807ff803 0xd5b3fcf1e01ffe00

def z756 : W := mkw 0x400120e2b036f8e1 0x50004838ac0dbe38 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z757 : W := mkw 0x11ecd9400165b400 0x047b365000596d00 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z758 : W := mkw 0xab7a8e1c0fc9051c 0x2adea38703f24147 0x89300c180f80071c 0x224c030603e001c7

def z759 : W := mkw 0x007e9e4001ed3600 0x001fa790007b4d80 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z760 : W := mkw 0x021326be24000000 0x0084c9af89000000 0xf0b31ffffe000001 0x7c2cc7ffff800000

def z761 : W := mkw 0x84e969f62b46d555 0x613a5a7d8ad1b555 0xc933efd80f8fc71d 0xb24cfbf603e3f1c7

def z762 : W := mkw 0x4e8571ebf436f8e1 0x53a15c7afd0dbe38 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z763 : W := mkw 0x227ba63e81db42d8 0x089ee98fa076d0b6 0xbdffec3f81ffc7ff 0xaf7ffb0fe07ff1ff

def z764 : W := mkw 0x406c1015d37029b4 0x101b040574dc0a6d 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z765 : W := mkw 0x0084514000acb200 0x00211450002b2c80 0x4fcff3c001ffff03 0xd3f3fcf0007fffc0

def z766 : W := mkw 0xcfbfffbf6c202400 0x33efffefdb080900 0xf0bffffffe000003 0xfc2fffffff800000

def z767 : W := mkw 0x0000068036000924 0x000001a00d800249 0xebf01ff87f803ffc 0x7afc07fe1fe00fff

def z768 : W := mkw 0x448571e3e036f0c1 0x51215c78f80dbc30 0x748ff3e7f07fc003 0xdd23fcf9fc1ff000

def z769 : W := mkw 0xc0ec5915c970a490 0x303b1645725c2924 0x140ce0078071c002 0x85033801e01c7000

def z770 : W := mkw 0x00412022815240d0 0x00104808a0549034 0x3ccfe02781ffc0ff 0x8f33f809e07ff03f

def z771 : W := mkw 0x0040004093de1bfc 0xc010001024f786ff 0x0f40000001fe3ffc 0x03d00000007f8fff

def z772 : W := mkw 0x000120a2a01240c0 0x00004828a8049030 0x74cff3e7f07fc0e3 0xdd33fcf9fc1ff038

def z773 : W := mkw 0x400000409236f9ed 0xd0000010248dbe7b 0x06400000007ff8fc 0x01900000001ffe3f

def z774 : W := mkw 0x00130668128e1b6c 0x0004c19a04a386db 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z775 : W := mkw 0xe26c9815db712db4 0x389b260576dc4b6d 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z776 : W := mkw 0x337a8e1c07c9071c 0x8cdea38701f241c7 0x89300c180f80071c 0x224c030603e001c7

def z777 : W := mkw 0x440120e3f01658e1 0x51004838fc059638 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z778 : W := mkw 0x207ba02281db40d8 0x081ee808a076d036 0x3cffe02781ffc0ff 0x8f3ff809e07ff03f

def z779 : W := mkw 0x01fedf400164b400 0x007fb7d000592d00 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z780 : W := mkw 0x008161628016d0c0 0x00205858a005b430 0x74cfe3e7807fc0e3 0x9d33f8f9e01ff038

def z781 : W := mkw 0x2dc45f81eddb40d8 0x0b7117e07b76d036 0xcc401fc07fffc0fc 0x731007f01ffff03f

def z782 : W := mkw 0x0213a6ea368e1b6c 0xc084e9ba8da386db 0xebf3fff87f8e3ffd 0xfafcfffe1fe38fff

def z783 : W := mkw 0xd1fedf4149edb600 0x347fb7d0527b6d80 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z784 : W := mkw 0xc1ecd915c9702490 0x307b3645725c0924 0x140ce00780700002 0x85033801e01c0000

def z785 : W := mkw 0x2053202a81db40d8 0x0814c80aa076d036 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z786 : W := mkw 0xc06c9815db712db4 0x301b260576dc4b6d 0xbffcfc3ffff1fffe 0xefff3f0ffffc7fff

def z787 : W := mkw 0x117a8e1401c90610 0x045ea38500724184 0x89300c180180071c 0x224c0306006001c7

def z788 : W := mkw 0xe217b82b5aab6d6c 0x3885ee0ad6aadb5b 0x8303fc007e0fff01 0xe0c0ff001f83ffc0

def z789 : W := mkw 0x448571ebf036f8e9 0x51215c7afc0dbe3a 0x76cff3fff07ff8ff 0xddb3fcfffc1ffe3f

def z790 : W := mkw 0x001306a8368a096c 0x0004c1aa0da2825b 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z791 : W := mkw 0xcfd3e7aab7702db4 0x33f4f9eaaddc0b6d 0x4f43e3c001f03ffd 0x93d0f8f0007c0fff

def z792 : W := mkw 0x0001202a801240c8 0x0000480aa0049032 0x34cfe03f807fc0ff 0x8d33f80fe01ff03f

def z793 : W := mkw 0xc08459415a24bd24 0x3021165056892f49 0xc3001fc07e003f00 0x70c007f01f800fc0

def z794 : W := mkw 0x2e7ba0bea5db40d8 0x0b9ee82fa976d036 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z795 : W := mkw 0x201306e8368f5b6c 0xc804c1ba0da3d6db 0xebf31ff87f8ffffd 0x7afcc7fe1fe3ffff

def z796 : W := mkw 0xd04000409374bfb4 0x3410001024dd2fed 0x0f40000001f03ffc 0x03d00000007c0fff

def z797 : W := mkw 0x0fbfffbf6c890000 0x03efffefdb224000 0xf0bffffffe0fc003 0xfc2fffffff83f000

def z798 : W := mkw 0x0fffffbf6dcb0048 0x03ffffefdb72c012 0xfcffffffffffc0ff 0xff3ffffffffff03f

def z799 : W := mkw 0x668571ebf036f8e9 0x59a15c7afc0dbe3a 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z800 : W := mkw 0x448471c3f034f8a1 0x51211c70fc0d3e28 0x56cff3c7f07ff803 0xd5b3fcf1fc1ffe00

def z801 : W := mkw 0xee0120bffe1249fc 0x3b80482fff84927f 0x3000003ffe0000fc 0x0c00000fff80003f

def z802 : W := mkw 0x11fac74001edb600 0x047eb1d0007b6d80 0x4fffe3c001ffff03 0x93fff8f0007fffc0

def z803 : W := mkw 0x33fedf4801edb608 0x0cffb7d2007b6d82 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z804 : W := mkw 0x448571e3f236fbe5 0xd1215c78fc8dbef9 0x77cff3e7f07fffe3 0xddf3fcf9fc1ffff8

def z805 : W := mkw 0x448161e2b036f8e1 0x51205878ac0dbe38 0x76cfe3e7807ff8e3 0x9db3f8f9e01ffe38

def z806 : W := mkw 0x008451414024b000 0x0021145050092c00 0x76cff3e7f07ff803 0xddb3fcf9fc1ffe00

def z807 : W := mkw 0x1593e7ea248fd249 0xc564f9fa8923f492 0x4003e3c0000fc001 0x9000f8f00003f000

def z808 : W := mkw 0x0e1326ea248e1248 0xc384c9ba89238492 0x400303c0000e0001 0x1000c0f000038000

def z809 : W := mkw 0x0fbfffbf6c202400 0x03efffefdb080900 0xf3bffffffe003f03 0xfcefffffff800fc0

def z810 : W := mkw 0x0d845f956c000000 0x036117e55b000000 0xf0001ffffe000000 0x7c0007ffff800000

def z811 : W := mkw 0x448571e3f236f9e5 0x51215c78fc8dbe79 0x76cff3fffe7ff8ff 0xddb3fcffff9ffe3f

def z812 : W := mkw 0x91fedf5409edb610 0x247fb7d5027b6d84 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z813 : W := mkw 0x11edd9a83763ad6c 0xc47b766a0dd8eb5b 0x240ce0387e71c0fe 0x8903380e1f9c703f

def z814 : W := mkw 0x20012022801240d8 0x08004808a0049036 0x34cfe027807fc0ff 0x8d33f809e01ff03f

def z815 : W := mkw 0x448579e3f036fce1 0x51215e78fc0dbf38 0xf7cfffe7f07fffe3 0xfdf3fff9fc1ffff8

def z816 : W := mkw 0x03bfffbe24000000 0x00efffef89000000 0xf0bffffffe000003 0xfc2fffffff800000

def z817 : W := mkw 0xc0000040929e1bfc 0xf000001024a786ff 0x0b400000018e3ffc 0x02d0000000638fff

def z818 : W := mkw 0xce0120bffe1249f5 0x7380482fff84927d 0x3000003ffe0000fc 0x0c00000fff80003f

def z819 : W := mkw 0x041326ab64000000 0x0104c9aad9000000 0xf0b31ffffe000001 0x7c2cc7ffff800000

def z820 : W := mkw 0xc00000409236fde5 0x70000010248dbf79 0x07400000007fffe0 0x01d00000001ffff8

def z821 : W := mkw 0x05bfffb768000000 0x016fffedda000000 0xf0bffffffe000003 0xfc2fffffff800000

def z822 : W := mkw 0x027ba03e815240d0 0x009ee80fa0549034 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z823 : W := mkw 0x40000001d21009a4 0x1000000074840269 0xbbf01c3fff803ffc 0x6efc070fffe00fff

def z824 : W := mkw 0xefecf917c9716490 0x3bfb3e45f25c5924 0x140ce0078071c002 0x85033801e01c7000

def z825 : W := mkw 0x448571ebf636f9ed 0xd1215c7afd8dbe7b 0xffffffffffffffff 0xffffffffffffffff

def z826 : W := mkw 0x000000c032041924 0x400000300c810649 0xebf01ff87f803ffc 0x7afc07fe1fe00fff

def z827 : W := mkw 0x55fedf4141edb601 0x157fb7d0507b6d80 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z828 : W := mkw 0xf3ecf917c971e490 0x3cfb3e45f25c7924 0x140ce0078071c002 0x85033801e01c7000

def z829 : W := mkw 0x107a864001edb600 0x041ea190007b6d80 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z830 : W := mkw 0x11fedf4801edb608 0x047fb7d2007b6d82 0xcfffffd801ffff1f 0xf3fffff6007fffc7

def z831 : W := mkw 0x0fad7fbf6c000000 0x03eb5fefdb000000 0xf0bc1ffffe000002 0x7c2f07ffff800000

def z832 : W := mkw 0x806c18155b400d34 0x201b060556d0034d 0xbbfc1c3fff803ffe 0x6eff070fffe00fff

def z833 : W := mkw 0xc068001493702db4 0x301a000524dc0b6d 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z834 : W := mkw 0x33fedf5401edb610 0x0cffb7d5007b6d84 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z835 : W := mkw 0x400000409236f9e5 0x50000010248dbe79 0x0f40000001fffffc 0x03d00000007fffff

def z836 : W := mkw 0x00ac591548000000 0x002b164552000000 0xf0bffffffe000003 0xfc2fffffff800000

def z837 : W := mkw 0xc04000409374bdb5 0x7010001024dd2f6d 0x0f40000001f03ffc 0x03d00000007c0fff

def z838 : W := mkw 0x0f97f7ab64000000 0x03e5fdead9000000 0xf0bffffffe000003 0xfc2fffffff800000

def z839 : W := mkw 0xc07f1efdedfe36d8 0xf01fc7bf7b7f8db6 0x540f03c7807e0003 0x1503c0f1e01f8000

def z840 : W := mkw 0x0e1326ea368e1b6c 0xc384c9ba8da386db 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z841 : W := mkw 0x0b7a8e1c0dc90000 0x02dea38703724000 0x88300c180f800000 0x220c030603e00000

def z842 : W := mkw 0xd5ecf917c971e491 0x357b3e45f25c7924 0x140ce0078071c002 0x85033801e01c7000

def z843 : W := mkw 0xa27a8e1c0fc9071c 0xa89ea38703f241c7 0x89300c180f80071c 0x224c030603e001c7

def z844 : W := mkw 0x002d18b568000000 0x000b462d5a000000 0xf0bf1ffffe000003 0x7c2fc7ffff800000

def z845 : W := mkw 0x11ec5f400164b600 0x047b17d000592d80 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z846 : W := mkw 0x0e8571bf6c000000 0x03a15c6fdb000000 0x700013fffe000000 0x5c0004ffff800000

def z847 : W := mkw 0x448571e3f036f8e1 0x51215c78fc0dbe38 0x564fe3c7807ff8e3 0x9593f8f1e01ffe38

def z848 : W := mkw 0x205306a8a5db40d8 0x0814c1aa2976d036 0xecf31ff87fffc0fd 0x7b3cc7fe1ffff03f

def z849 : W := mkw 0x227ba0bea5db40d8 0xc89ee82fa976d036 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z850 : W := mkw 0xc48579e3fa36fde5 0x71215e78fe8dbf79 0xffffffffffffffff 0xffffffffffffffff

def z851 : W := mkw 0x0f97ffbf6c000000 0x03e5ffefdb000000 0xf003fffffe000001 0xfc00ffffff800000

def z852 : W := mkw 0xc48451c17a24b925 0x712114705e892e49 0x420013c07e003800 0x508004f01f800e00

def z853 : W := mkw 0x0dad7fb76c000000 0x036b5feddb000000 0xf0bffffffe000003 0xfc2fffffff800000

def z854 : W := mkw 0x0d845f816c000000 0x036117e05b000000 0xf08c1fe7fe000002 0x7c2307f9ff800000

def z855 : W := mkw 0x001300e8328e196c 0x4004c03a0ca3865b 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z856 : W := mkw 0x002c1e956c000000 0x000b07a55b000000 0xf0bc1ffffe000002 0x7c2f07ffff800000

def z857 : W := mkw 0x049367ea248e1248 0xc124d9fa89238492 0x4003e3c0000e0001 0x9000f8f000038000

def z858 : W := mkw 0x0f8167bf6c000000 0x03e059efdb000000 0x700003fffe000000 0x1c0000ffff800000

def z859 : W := mkw 0xc0400015db702db4 0x3010000576dc0b6d 0xbff01c3ffff03ffc 0x6ffc070ffffc0fff

def z860 : W := mkw 0x00000014921009b4 0x000000052484026d 0xbbf01c3fff803ffc 0x6efc070fffe00fff

def z861 : W := mkw 0xc040004093743fb4 0xf010001024dd0fed 0x0f40000001f03ffc 0x03d00000007c0fff

def z862 : W := mkw 0x0213a6ea248e1248 0xc084e9ba89238492 0x4003e3c0000e0001 0x9000f8f000038000

def z863 : W := mkw 0x4b3a8e5c9c36f8e1 0x52cea397270dbe38 0x86700c180e7ff8e0 0x219c0306039ffe38

def z864 : W := mkw 0xe040004093fffdfd 0x7810001024ffff7f 0x0f40000001fffffc 0x03d00000007fffff

def z865 : W := mkw 0xf040004093fffffc 0x3c10001024ffffff 0x0f40000001fffffc 0x03d00000007fffff

def z866 : W := mkw 0x2b7baebeaddb40d8 0x0adeebafab76d036 0xfcffffffffffc0ff 0xff3ffffffffff03f

def z867 : W := mkw 0x44847143d036f8e1 0x51211c50f40dbe38 0x56cff3c7807ff8e3 0xd5b3fcf1e01ffe38

def z868 : W := mkw 0x0fbfffbf6c880000 0x03efffefdb220000 0xf8ffffffff8e0003 0xfe3fffffffe38000

def z869 : W := mkw 0xc48451c17224bd25 0x712114705c892f49 0x430013c070003f00 0x50c004f01c000fc0

def z870 : W := mkw 0x0fffffbf6d400000 0x03ffffefdb500000 0xfcfffffffff00003 0xff3ffffffffc0000

def z871 : W := mkw 0x448571ebf436f8e1 0x51215c7afd0dbe38 0x76cff3fffe7ff8e3 0xddb3fcffff9ffe38

def z872 : W := mkw 0x0facf9575a8e1b6c 0xc3eb3e55d6a386db 0x1b4ce007818e3ffe 0x86d33801e0638fff

def z873 : W := mkw 0x3393e7ea248fd248 0xcce4f9fa8923f492 0x4003e3c0000fc001 0x9000f8f00003f000

def z874 : W := mkw 0x0fbeff976c000000 0x03efbfe5db000000 0xd0bfffc7fe000003 0xf42ffff1ff800000

def z875 : W := mkw 0x0f97f7bf6c000000 0x03e5fdefdb000000 0x708ff3fffe000003 0xdc23fcffff800000

def z876 : W := mkw 0x448451c17224bb25 0xd12114705c892ec9 0x430013c070003f00 0x50c004f01c000fc0

def z877 : W := mkw 0x33857f7e8036f6d8 0x0ce15fdfa00dbdb6 0xf3001fff80003ffc 0x7cc007ffe0000fff

def z878 : W := mkw 0xd040004093fffff5 0x7410001024fffffd 0x0f40000001fffffc 0x03d00000007fffff

def z879 : W := mkw 0x11fedf4805edb600 0x047fb7d2017b6d80 0xcfffffd80fffff03 0xf3fffff603ffffc0

def z880 : W := mkw 0x221326ea368e5b6c 0xc884c9ba8da396db 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z881 : W := mkw 0x448451c17624b925 0xd12114705d892e49 0x420013c07e003800 0x508004f01f800e00

def z882 : W := mkw 0x337ba83e81db44d8 0x0cdeea0fa076d136 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z883 : W := mkw 0x2213a02a809b40c8 0x0884e80aa026d032 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z884 : W := mkw 0x041326ea368e5b6d 0xc104c9ba8da396db 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z885 : W := mkw 0x0f97ffab6c000000 0x03e5ffeadb000000 0xf08fffe7fe000003 0xfc23fff9ff800000

def z886 : W := mkw 0x11fedf4001edb600 0x047fb7d0007b6d80 0xeffffff801ffffff 0xfbfffffe007fffff

def z887 : W := mkw 0xc06c1815db702db4 0x301b060576dc0b6d 0xbffffc3fffffffff 0xefffff0fffffffff

def z888 : W := mkw 0x0fffffbf6dc90000 0x03ffffefdb724000 0xf8bfffffff800003 0xfe2fffffffe00000

def z889 : W := mkw 0x048571ab64000000 0x01215c6ad9000000 0x708ff3fffe000003 0xdc23fcffff800000

def z890 : W := mkw 0x44847143d034f8a1 0x11211c50f40d3e28 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z891 : W := mkw 0x558579e3f036fce1 0x55615e78fc0dbf38 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z892 : W := mkw 0x2fbfffbf6c024048 0x0befffefdb009012 0xf0bffffffe000003 0xfc2fffffff800000

def z893 : W := mkw 0x11ecdf400165b600 0x047b37d000596d80 0xc7cfffc0007fff03 0xf1f3fff0001fffc0

def z894 : W := mkw 0x0e0120bf6c000000 0x0380482fdb000000 0x708313fffe000001 0x5c20c4ffff800000

def z895 : W := mkw 0x3b7a8e1c0dc90618 0x0edea38703724186 0x89300c180f80071c 0x224c030603e001c7

def z896 : W := mkw 0x000000155a000924 0x0000000556800249 0xbbf01c3fff803ffc 0x6efc070fffe00fff

def z897 : W := mkw 0x001386e8368f1b6c 0xc004e1ba0da3c6db 0xebf3fff87f8ffffd 0xfafcfffe1fe3ffff

def z898 : W := mkw 0xc00000409236f9f5 0x70000010248dbe7d 0x06400000007ff8fc 0x01900000001ffe3f

def z899 : W := mkw 0xcb6c9815db702db4 0x32db260576dc0b6d 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z900 : W := mkw 0xc4ec5915c970a491 0x313b1645725c2924 0x140c000780700002 0x05030001e01c0000

def z901 : W := mkw 0x01fedf0001e92400 0x007fb7c0007a4900 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z902 : W := mkw 0x0c8571a36c000000 0x03215c68db000000 0x708ff3e7fe000003 0xdc23fcf9ff800000

def z903 : W := mkw 0x1fffffbf6d61a400 0x07ffffefdb586900 0xfffffffffff1ff03 0xfffffffffffc7fc0

def z904 : W := mkw 0x0fbedf9d6c000000 0x03efb7e75b000000 0xf0bc1ffffe000002 0x7c2f07ffff800000

def z905 : W := mkw 0x227ba03e81db40d8 0x089ee80fa076d036 0x1c4fe00781ffc0ff 0x8713f801e07ff03f

def z906 : W := mkw 0x0fbeff1748000000 0x03efbfc5d2000000 0xf0bffffffe000003 0xfc2fffffff800000

def z907 : W := mkw 0xc48571e3f236fde5 0x71215c78fc8dbf79 0x77cff3e7f07fffe3 0xddf3fcf9fc1ffff8

def z908 : W := mkw 0x000106e036061b64 0xc00041b80d8186d9 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z909 : W := mkw 0x0fbfffbf6c8a0048 0x03efffefdb228012 0xf0bffffffe0e0003 0xfc2fffffff838000

def z910 : W := mkw 0x0fbfffbf6c024041 0x43efffefdb009010 0xf0bffffffe000003 0xfc2fffffff800000

def z911 : W := mkw 0xa27ba83e89db44d8 0x289eea0fa276d136 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z912 : W := mkw 0xd1845fc17e24bf24 0xf46117f05f892fc9 0xc3001fc07e003f00 0x70c007f01f800fc0

def z913 : W := mkw 0x11fedf4001edb600 0x047fb7d0007b6d80 0x4f4fe3c001ffff03 0x93d3f8f0007fffc0

def z914 : W := mkw 0x11fac74001cd9200 0x047eb1d000736480 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z915 : W := mkw 0xc0041801da302da4 0x30010600768c0b69 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z916 : W := mkw 0x2fffffbf6dcb0058 0x0bffffefdb72c016 0xf8ffffffff8e00ff 0xfe3fffffffe3803f

def z917 : W := mkw 0x11fedf5409edb600 0x047fb7d5027b6d80 0xcfffffd80fffff03 0xf3fffff603ffffc0

def z918 : W := mkw 0x001306a836880b2c 0x8004c1aa0da202cb 0xebf31ff87f803ffd 0x7afcc7fe1fe00fff

def z919 : W := mkw 0xe06c1815db716db4 0x381b060576dc5b6d 0xbffc1c3ffff1fffe 0x6fff070ffffc7fff

def z920 : W := mkw 0x2269a03681db40d8 0x089a680da076d036 0x3ccfe02781ffc0ff 0x8f33f809e07ff03f

def z921 : W := mkw 0x448571e3f036f8e1 0x51215c78fc0dbe38 0xf6fffffffe7ff8e3 0xfdbfffffff9ffe38

def z922 : W := mkw 0x6040004093fffbfd 0xd810001024fffeff 0x0f40000001fffffc 0x03d00000007fffff

def z923 : W := mkw 0x11ecd94001edb600 0x047b3650007b6d80 0x4fcff3c001ffff03 0xd3f3fcf0007fffc0

def z924 : W := mkw 0x406c1801d3702da4 0x101b060074dc0b69 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z925 : W := mkw 0x001326ea368e1b6c 0xc004c9ba8da386db 0xfbffffffff8e3fff 0xfeffffffffe38fff

def z926 : W := mkw 0x001326ea368e5b6c 0xc004c9ba8da396db 0xebf3fff87f8ffffd 0xfafcfffe1fe3ffff

def z927 : W := mkw 0x023ba03e809a40c8 0x008ee80fa0269032 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z928 : W := mkw 0x13fedf5c01edb600 0x04ffb7d7007b6d80 0xcfffffd801ffff03 0xf3fffff6007fffc0

def z929 : W := mkw 0x2f93e7ea248f5248 0xcbe4f9fa8923d492 0x4003e3c0000fc001 0x9000f8f00003f000

def z930 : W := mkw 0x0d847f836c000000 0x03611fe0db000000 0xd00cffc7fe000002 0xf4033ff1ff800000

def z931 : W := mkw 0x00c451400164b400 0x0031145000592d00 0x4fcff3c001ffff03 0xd3f3fcf0007fffc0

def z932 : W := mkw 0xc0441001d3702db4 0x3011040074dc0b6d 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z933 : W := mkw 0x0e3ba6bf6c000000 0x038ee9afdb000000 0xf0bffffffe000003 0xfc2fffffff800000

def z934 : W := mkw 0x048571a360000000 0x01215c68d8000000 0xf0bffffffe000003 0xfc2fffffff800000

def z935 : W := mkw 0x2241203e81db40d8 0x0890480fa076d036 0x3ccfe03f81ffc0ff 0x8f33f80fe07ff03f

def z936 : W := mkw 0x0fffffbf6d400010 0x03ffffefdb500004 0xf8bfffffff80001f 0xfe2fffffffe00007

def z937 : W := mkw 0x227ba63e81db40d8 0x089ee98fa076d036 0xfcffffff81ffc0ff 0xff3fffffe07ff03f

def z938 : W := mkw 0xcdec5915db702db4 0x337b164576dc0b6d 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z939 : W := mkw 0x0f977fbf6c000000 0x03e5dfefdb000000 0xf0b31ffffe000001 0x7c2cc7ffff800000

def z940 : W := mkw 0x448571e3f036f8e1 0x51215c78fc0dbe38 0x560ff3c7f07ff803 0xd583fcf1fc1ffe00

def z941 : W := mkw 0xc4ec7917c9702490 0x313b1e45f25c0924 0x140ce00780700002 0x85033801e01c0000

def z942 : W := mkw 0x001306e8368e1b6c 0xc004c1ba0da386db 0xeffffff87fffffff 0xfbfffffe1fffffff

def z943 : W := mkw 0x11fedf4001edb600 0x047fb7d0007b6d80 0xeffffff87fffff03 0xfbfffffe1fffffc0

def z944 : W := mkw 0xd1ec5915db70adb4 0x347b164576dc2b6d 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z945 : W := mkw 0x402c1815da3029a4 0x100b0605768c0a69 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z946 : W := mkw 0x1b7a8e1409c90600 0x06dea38502724180 0x89300c0001800700 0x224c0300006001c0

def z947 : W := mkw 0x227aa01681d94090 0x089ea805a0765024 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z948 : W := mkw 0x006c1815c9702490 0x001b0605725c0924 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z949 : W := mkw 0x3bfedf5c0dedb618 0x0effb7d7037b6d86 0xcfffffd80fffff1f 0xf3fffff603ffffc7

def z950 : W := mkw 0x10ec594001edb600 0x043b1650007b6d80 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z951 : W := mkw 0x0fbfffbf6c202000 0x03efffefdb080800 0xf6fffffffe703803 0xfdbfffffff9c0e00

def z952 : W := mkw 0x00120640008c1200 0x0004819000230480 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z953 : W := mkw 0x227ba63e85db42d8 0x889ee98fa176d0b6 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z954 : W := mkw 0x440120a3f21249e5 0x51004828fc849279 0x3000003ffe0000fc 0x0c00000fff80003f

def z955 : W := mkw 0x227ba03e81db40d8 0x089ee80fa076d036 0xbffffc3f81ffffff 0xefffff0fe07fffff

def z956 : W := mkw 0x448571e3f034b8a0 0x11215c78fc0d2e28 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z957 : W := mkw 0x448579e3f836f8e1 0x51215e78fe0dbe38 0xf6cfffe7fe7ff8e3 0xfdb3fff9ff9ffe38

def z958 : W := mkw 0x2fffffbf6dcb4058 0x0bffffefdb72d016 0xf8bfffffff8fc01f 0xfe2fffffffe3f007

def z959 : W := mkw 0x0f93e7ea248ed249 0xc3e4f9fa8923b492 0x4003e3c0000fc001 0x9000f8f00003f000

def z960 : W := mkw 0x001306e8248e1248 0x0004c1ba09238492 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z961 : W := mkw 0x1fbfffbf6c000600 0x07efffefdb000180 0xf1bffffffe000703 0xfc6fffffff8001c0

def z962 : W := mkw 0x267ba0bea1db40d9 0x499ee82fa876d036 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z963 : W := mkw 0x0fadf9bf6c000000 0x03eb7e6fdb000000 0x708ff3fffe000003 0xdc23fcffff800000

def z964 : W := mkw 0x4d845fc17e24bb25 0xd36117f05f892ec9 0xc3001fc07e003f00 0x70c007f01f800fc0

def z965 : W := mkw 0x0028001412000924 0x000a000504800249 0xbbfc1c3fff803ffe 0x6eff070fffe00fff

def z966 : W := mkw 0x11fedf5401edb600 0x047fb7d5007b6d80 0xffffffff81ffff03 0xffffffffe07fffc0

def z967 : W := mkw 0x11facf4001edb600 0x047eb3d0007b6d80 0xcf73efc001ffff01 0xb3dcfbf0007fffc0

def z968 : W := mkw 0x227ba83e81db44d8 0x089eea0fa076d136 0xbdffec3f81ffc7ff 0xaf7ffb0fe07ff1ff

def z969 : W := mkw 0x1fbfffbf6c890200 0x07efffefdb224080 0xf0bffffffe000003 0xfc2fffffff800000

def z970 : W := mkw 0x006c181493702db4 0x001b060524dc0b6d 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z971 : W := mkw 0xe040004093ff7ffc 0xf810001024ffdfff 0x0f40000001fffffc 0x03d00000007fffff

def z972 : W := mkw 0x0dac5f956c000000 0x036b17e55b000000 0xd00c1fc7fe000002 0x740307f1ff800000

def z973 : W := mkw 0x448571e3e036f0c1 0x51215c78f80dbc30 0x56cff3c7807ff803 0xd5b3fcf1e01ffe00

def z974 : W := mkw 0x221386e8368f1b6c 0xc884e1ba0da3c6db 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z975 : W := mkw 0x3fecf917c971e490 0x0ffb3e45f25c7924 0x140ce0078071c002 0x85033801e01c7000

def z976 : W := mkw 0x0fbbe7bf6c000000 0x03eef9efdb000000 0x70bfe3fffe000003 0x9c2ff8ffff800000

def z977 : W := mkw 0xc40120a3fa1249e5 0x71004828fe849279 0x30000027fe0000e0 0x0c000009ff800038

def z978 : W := mkw 0x440120a3f21249ed 0xd1004828fc84927b 0x30000027f00000fc 0x0c000009fc00003f

def z979 : W := mkw 0x400530e3f03678e0 0x50014c38fc0d9e38 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z980 : W := mkw 0x048577a364000000 0x01215de8d9000000 0xf08fffe7fe000003 0xfc23fff9ff800000

def z981 : W := mkw 0x00000000921009a4 0x0000000024840269 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z982 : W := mkw 0x223ba03e801240d8 0x088ee80fa0049036 0x34ffe03f807fc0ff 0x8d3ff80fe01ff03f

def z983 : W := mkw 0x10fed14001edb600 0x043fb450007b6d80 0x4ffff3c001ffff03 0xd3fffcf0007fffc0

def z984 : W := mkw 0x048571b768000000 0x01215c6dda000000 0x708ff3fffe000003 0xdc23fcffff800000

def z985 : W := mkw 0x448571e3f236f9e5 0x51215c78fc8dbe79 0xf7cfffe7fe7fffe3 0xfdf3fff9ff9ffff8

def z986 : W := mkw 0xc48571e3f236f9f5 0x71215c78fc8dbe7d 0x76cff3e7f07ff8ff 0xddb3fcf9fc1ffe3f

def z987 : W := mkw 0x048571e36026f041 0x41215c78d809bc10 0x76cff3e7f07ff803 0xddb3fcf9fc1ffe00

def z988 : W := mkw 0xd5845fc17a24bf25 0x756117f05e892fc9 0xc3001fc07e003f00 0x70c007f01f800fc0

def z989 : W := mkw 0x0e3f3ebf6c000000 0x038fcfafdb000000 0xf0bf1ffffe000003 0x7c2fc7ffff800000

def z990 : W := mkw 0x1fbfffbf6c20a400 0x07efffefdb082900 0xf0bffffffe000003 0xfc2fffffff800000

def z991 : W := mkw 0x2253a02a81db40d8 0x0894e80aa076d036 0x3ccfe02781ffc0ff 0x8f33f809e07ff03f

def z992 : W := mkw 0x0fffffbf6d602400 0x03ffffefdb580900 0xf4bffffffe700003 0xfd2fffffff9c0000

def z993 : W := mkw 0x448571e3f036f8e1 0x51215c78fc0dbe38 0x7efff3fff1fff8ff 0xdfbffcfffc7ffe3f

def z994 : W := mkw 0xc4845fc17e24bf25 0xf12117f05f892fc9 0xc3001fc07e003f00 0x70c007f01f800fc0

def z995 : W := mkw 0x00012022801240c0 0x00004808a0049030 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z996 : W := mkw 0x40845141c034b080 0x10211450700d2c20 0x56cff3c7807ff803 0xd5b3fcf1e01ffe00

def z997 : W := mkw 0x548571e3f036fee1 0x55215c78fc0dbfb8 0x77cff3e7f07fffe3 0xddf3fcf9fc1ffff8

def z998 : W := mkw 0x448571e3e034f081 0x11215c78f80d3c20 0x76cff3e7f07ff803 0xddb3fcf9fc1ffe00

def z999 : W := mkw 0x448571a3e032e0c1 0x11215c68f80cb830 0x74cff3e7f07fc0e3 0xdd33fcf9fc1ff038

def z1000 : W := mkw 0x327ba03e81db46d8 0x0c9ee80fa076d1b6 0x3dffe03f81ffc7ff 0x8f7ff80fe07ff1ff

def z1001 : W := mkw 0x0e9777bf6c000000 0x03a5ddefdb000000 0xf0bffffffe000003 0xfc2fffffff800000

def z1002 : W := mkw 0x2693e7ea248fd249 0xc9a4f9fa8923f492 0x4003e3c0000fc001 0x9000f8f00003f000

def z1003 : W := mkw 0x0f857fbf6c000000 0x03e15fefdb000000 0xf08ffffffe000003 0xfc23ffffff800000

def z1004 : W := mkw 0x3f93e7ea248fd248 0x0fe4f9fa8923f492 0x4003e3c0000fc001 0x9000f8f00003f000

def z1005 : W := mkw 0x2a7ba03e8ddb40d8 0x0a9ee80fa376d036 0x3cffe03f8fffc0ff 0x8f3ff80fe3fff03f

def z1006 : W := mkw 0x01ac5f1548000000 0x006b17c552000000 0xf0bc1ffffe000002 0x7c2f07ffff800000

def z1007 : W := mkw 0x048161e2a016d0c1 0x41205878a805b430 0x540fe3c7807fc003 0x9503f8f1e01ff000

def z1008 : W := mkw 0x0fadf9b768000000 0x03eb7e6dda000000 0xf0bffffffe000003 0xfc2fffffff800000

def z1009 : W := mkw 0x001206c8368c1b2c 0xc00481b20da306cb 0xebf01ff87f803ffc 0x7afc07fe1fe00fff

def z1010 : W := mkw 0x1b7a8e1c0fc9070c 0x86dea38703f241c3 0x89300c180f80071c 0x224c030603e001c7

def z1011 : W := mkw 0x11fedf4001edb600 0x047fb7d0007b6d80 0xc70fffc0007fff03 0xf1c3fff0001fffc0

def z1012 : W := mkw 0x048571e3e036f0c0 0x01215c78f80dbc30 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z1013 : W := mkw 0x40845141d036f8e1 0x50211450740dbe38 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z1014 : W := mkw 0x111386e8368f1b6c 0xc444e1ba0da3c6db 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z1015 : W := mkw 0x0fbfffbf6c000000 0x03efffefdb000000 0xd00fffc7fe000003 0xf403fff1ff800000

def z1016 : W := mkw 0x00fed94001edb400 0x003fb650007b6d00 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z1017 : W := mkw 0x227ba0bea1db40d8 0x089ee82fa876d036 0x7cfff3fff1ffc0ff 0xdf3ffcfffc7ff03f

def z1018 : W := mkw 0x0e1326bf6c000000 0x0384c9afdb000000 0x700303fffe000001 0x1c00c0ffff800000

def z1019 : W := mkw 0x023ba07e128e1b6c 0xc08ee81f84a386db 0x3bffe03f818e3fff 0x8efff80fe0638fff

def z1020 : W := mkw 0x0000004012041924 0x0000001004810649 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z1021 : W := mkw 0xc04000409374bdb4 0x3010001024dd2f6d 0x0f40000001fffffc 0x03d00000007fffff

def z1022 : W := mkw 0xc0041815da302db4 0x30010605768c0b6d 0xbbf01c3fff803ffc 0x6efc070fffe00fff

def z1023 : W := mkw 0x917a8e1409c90610 0x245ea38502724184 0x89300c0001800700 0x224c0300006001c0

def z1024 : W := mkw 0x2fffffbf6dc90018 0x0bffffefdb724006 0xfcffffffffffc01f 0xff3ffffffffff007

def z1025 : W := mkw 0x8fffffbf6d400410 0x23ffffefdb500104 0xf0bffffffe000003 0xfc2fffffff800000

def z1026 : W := mkw 0x11c45f4001edb600 0x047117d0007b6d80 0xcfcfffc001ffff03 0xf3f3fff0007fffc0

def z1027 : W := mkw 0xc06c1815db702db4 0x301b060576dc0b6d 0xbb301c3fff803ffc 0x6ecc070fffe00fff

def z1028 : W := mkw 0x001306e0328e1b64 0x4004c1b80ca386d9 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z1029 : W := mkw 0x000106e836061b6c 0xc00041ba0d8186db 0xebf01ff87f803ffc 0x7afc07fe1fe00fff

def z1030 : W := mkw 0x1fffffbf6dc90600 0x07ffffefdb724180 0xfdffffffffffc703 0xff7ffffffffff1c0

def z1031 : W := mkw 0xc0ec5915db70adb4 0x303b164576dc2b6d 0xbffcfc3ffff1fffe 0xefff3f0ffffc7fff

def z1032 : W := mkw 0xc040004093fc3fb4 0x3010001024ff0fed 0x0f40000001fe3ffc 0x03d00000007f8fff

def z1033 : W := mkw 0xc48571e3fa36f9e5 0x71215c78fe8dbe79 0x76cff3e7fe7ff8e3 0xddb3fcf9ff9ffe38

def z1034 : W := mkw 0x2b7ba83e89db40d8 0x0adeea0fa276d036 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z1035 : W := mkw 0x108451400024b600 0x0421145000092d80 0x47cff3c0007fff03 0xd1f3fcf0001fffc0

def z1036 : W := mkw 0x048571a360000000 0x01215c68d8000000 0x74cff3e7f07fc003 0xdd33fcf9fc1ff000

def z1037 : W := mkw 0xc0680015db5009b4 0x301a000576d4026d 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z1038 : W := mkw 0x117a8e4001cd1600 0x045ea39000734580 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z1039 : W := mkw 0x00012022809a40c8 0x00004808a0269032 0x3ccfe02781ffc0ff 0x8f33f809e07ff03f

def z1040 : W := mkw 0xcfecf917c970e491 0x33fb3e45f25c3924 0x140ce0078071c002 0x85033801e01c7000

def z1041 : W := mkw 0x0d857fa36c000000 0x03615fe8db000000 0xf0001fe7fe000000 0x7c0007f9ff800000

def z1042 : W := mkw 0x0fbfffbf6c020040 0x03efffefdb008010 0xf0fffffffe0e00e3 0xfc3fffffff838038

def z1043 : W := mkw 0x04bf7fbf6c000000 0x012fdfefdb000000 0xf0bffffffe000003 0xfc2fffffff800000

def z1044 : W := mkw 0x2269a036815340d0 0x089a680da054d034 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z1045 : W := mkw 0x2213203e809a40d8 0x0884c80fa0269036 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z1046 : W := mkw 0x0fadffb76c000000 0x03eb7feddb000000 0xf08fffe7fe000003 0xfc23fff9ff800000

def z1047 : W := mkw 0x001306e8368c1b24 0x0004c1ba0da306c9 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z1048 : W := mkw 0x227ba83e89db40d8 0x089eea0fa276d036 0xbcffec3f8fffc0ff 0xaf3ffb0fe3fff03f

def z1049 : W := mkw 0x023fbebf6c000000 0x008fefafdb000000 0xf0bffffffe000003 0xfc2fffffff800000

def z1050 : W := mkw 0x448571a3f01248e1 0x51215c68fc049238 0x74cff3e7f07fc0e3 0xdd33fcf9fc1ff038

def z1051 : W := mkw 0xc0680815db500db4 0x301a020576d4036d 0xbbf01c3fff803ffc 0x6efc070fffe00fff

def z1052 : W := mkw 0x0fbfffbf6c880008 0x03efffefdb220002 0xf8bfffffff80001f 0xfe2fffffffe00007

def z1053 : W := mkw 0x11965f4000acb600 0x046597d0002b2d80 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z1054 : W := mkw 0x448571e3f236f9e5 0x51215c78fc8dbe79 0x7fcff3e7f1ffffff 0xdff3fcf9fc7fffff

def z1055 : W := mkw 0xc040004093fefffd 0xf010001024ffbfff 0x0f40000001fffffc 0x03d00000007fffff

def z1056 : W := mkw 0xe6ecf917c971e491 0x39bb3e45f25c7924 0x140ce0078071c002 0x85033801e01c7000

def z1057 : W := mkw 0x027ba03e01cb0048 0x009ee80f8072c012 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z1058 : W := mkw 0x2e0120bffe1249fc 0xcb80482fff84927f 0x3000003ffe0000fc 0x0c00000fff80003f

def z1059 : W := mkw 0xe20120bffe1249fc 0xf880482fff84927f 0x3000003ffe0000fc 0x0c00000fff80003f

def z1060 : W := mkw 0x227a861c05c90218 0x889ea18701724086 0x083000180180001c 0x020c000600600007

def z1061 : W := mkw 0x237a8e1c01c90018 0x08dea38700724006 0x88300c180180001c 0x220c030600600007

def z1062 : W := mkw 0x19fedf400dedb600 0x067fb7d0037b6d80 0xcfffffc00fffff03 0xf3fffff003ffffc0

def z1063 : W := mkw 0x11d6d74001edb600 0x0475b5d0007b6d80 0x4fcff3c001ffff03 0xd3f3fcf0007fffc0

def z1064 : W := mkw 0x20000040929e5bfc 0xc800001024a796ff 0x0b400000018e3ffc 0x02d0000000638fff

def z1065 : W := mkw 0x008459400024b400 0x0021165000092d00 0xc7cfffc0007fff03 0xf1f3fff0001fffc0

def z1066 : W := mkw 0x007ba02a81db40c8 0x001ee80aa076d032 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z1067 : W := mkw 0x1fffffbf6de9a400 0x07ffffefdb7a6900 0xfcffffffffffc003 0xff3ffffffffff000

def z1068 : W := mkw 0x001306e8368edb6d 0xc004c1ba0da3b6db 0xebf31ff87f8ffffd 0x7afcc7fe1fe3ffff

def z1069 : W := mkw 0xc40120bffe1249fd 0xf100482fff84927f 0x3000003ffe0000fc 0x0c00000fff80003f

def z1070 : W := mkw 0x2fbfffbf6c8b4048 0x0befffefdb22d012 0xf8ffffffff8fc0ff 0xfe3fffffffe3f03f

def z1071 : W := mkw 0x1bfedf4805edb600 0x06ffb7d2017b6d80 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z1072 : W := mkw 0x007b203e81da40d8 0x001ec80fa0769036 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z1073 : W := mkw 0x44857163c036f0c1 0x11215c58f00dbc30 0x76cff3e7807ff8e3 0xddb3fcf9e01ffe38

def z1074 : W := mkw 0x000100e0328e1b6c 0xc00040380ca386db 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z1075 : W := mkw 0x001326aa24000000 0x0004c9aa89000000 0xf0bffffffe000003 0xfc2fffffff800000

def z1076 : W := mkw 0x408551e1f036b8e0 0x502154787c0dae38 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z1077 : W := mkw 0x0fbfffbf6c020048 0x03efffefdb008012 0xf0bffffffe0000ff 0xfc2fffffff80003f

def z1078 : W := mkw 0x11bedf400024b600 0x046fb7d000092d80 0xc7ffffc0007fff03 0xf1fffff0001fffc0

def z1079 : W := mkw 0x0dbedf956c000000 0x036fb7e55b000000 0xf0bffffffe000003 0xfc2fffffff800000

def z1080 : W := mkw 0x0fbfffbf6c880208 0x83efffefdb220082 0xf0bffffffe000003 0xfc2fffffff800000

def z1081 : W := mkw 0xc40120a3f21249f5 0x71004828fc84927d 0x30000027f00000fc 0x0c000009fc00003f

def z1082 : W := mkw 0x10d6574001edb600 0x043595d0007b6d80 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z1083 : W := mkw 0x048579a368000000 0x01215e68da000000 0xf08fffe7fe000003 0xfc23fff9ff800000

def z1084 : W := mkw 0x0fbfffbf6c000000 0x03efffefdb000000 0x700fe3fffe000003 0x9c03f8ffff800000

def z1085 : W := mkw 0x227aa01e81db40d8 0x089ea807a076d036 0x1c7ce01f81ffc0fe 0x871f3807e07ff03f

def z1086 : W := mkw 0xc040004093763df4 0x7010001024dd8f7d 0x0f40000001fe3ffc 0x03d00000007f8fff

def z1087 : W := mkw 0x227ba03e81db40d8 0x089ee80fa076d036 0xbcfffc3fffffc0ff 0xef3fff0ffffff03f

def z1088 : W := mkw 0x917a8e1c0fc9071c 0xa45ea38703f241c7 0x89300c180f80071c 0x224c030603e001c7

def z1089 : W := mkw 0x000006c0368e1b6c 0xc00001b00da386db 0xebf01ff87f8e3ffc 0x7afc07fe1fe38fff

def z1090 : W := mkw 0x0fbbefbf6c000000 0x03eefbefdb000000 0xf033effffe000001 0xbc0cfbffff800000

def z1091 : W := mkw 0x008451408034b080 0x00211450200d2c20 0x76cff3e7807ff8e3 0xddb3fcf9e01ffe38

def z1092 : W := mkw 0x0fffffbf6de92400 0x03ffffefdb7a4900 0xffffffffffffff03 0xffffffffffffffc0

def z1093 : W := mkw 0x101306e8368f9b6c 0xc404c1ba0da3e6db 0xebf31ff87f8ffffd 0x7afcc7fe1fe3ffff

def z1094 : W := mkw 0x2268a01681db40d8 0x089a2805a076d036 0x3cfce03f81ffc0fe 0x8f3f380fe07ff03f

def z1095 : W := mkw 0x1bfedf5409edb600 0x06ffb7d5027b6d80 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z1096 : W := mkw 0x11d2c74001edb600 0x0474b1d0007b6d80 0xcff3ffc001ffff01 0xf3fcfff0007fffc0

def z1097 : W := mkw 0x1fffffbf6de9a600 0x07ffffefdb7a6980 0xfdbffffffff1c703 0xff6ffffffffc71c0

def z1098 : W := mkw 0x0fbfffbf6c000000 0x03efffefdb000000 0xfbffffffff803f03 0xfeffffffffe00fc0

def z1099 : W := mkw 0x2fffffbf6d410010 0x0bffffefdb504004 0xf0bffffffe000003 0xfc2fffffff800000

def z1100 : W := mkw 0x448161e3f016d8e1 0x51205878fc05b638 0x74cfe3e7f07fc0e3 0x9d33f8f9fc1ff038

def z1101 : W := mkw 0x041326ea248e5249 0xc104c9ba89239492 0x400303c0000e0001 0x1000c0f000038000

def z1102 : W := mkw 0x003b06bc24000000 0x000ec1af09000000 0xf0bf1ffffe000003 0x7c2fc7ffff800000

def z1103 : W := mkw 0x001306e836061964 0x4004c1ba0d818659 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z1104 : W := mkw 0x0ebff1bf6c000000 0x03affc6fdb000000 0x70bff3fffe000003 0xdc2ffcffff800000

def z1105 : W := mkw 0x227ba6bea5db40d8 0x089ee9afa976d036 0x7cffe3ff81ffc0ff 0x9f3ff8ffe07ff03f

def z1106 : W := mkw 0x448451c17224b925 0x512114705c892e49 0xc3001fc07e003f00 0x70c007f01f800fc0

def z1107 : W := mkw 0x337a8e1401c90610 0x0cdea38500724184 0x89300c0001800700 0x224c0300006001c0

def z1108 : W := mkw 0x0fbfffbf6c880200 0x03efffefdb220080 0xf9bfffffff800703 0xfe6fffffffe001c0

def z1109 : W := mkw 0x221326ea248e5248 0xc884c9ba89239492 0x400303c0000e0001 0x1000c0f000038000

def z1110 : W := mkw 0x44847143c034f081 0x11211c50f00d3c20 0x540fe3c7807fc003 0x9503f8f1e01ff000

def z1111 : W := mkw 0x2b7a8e1c0fc9031c 0x8adea38703f240c7 0x89300c180f80071c 0x224c030603e001c7

def z1112 : W := mkw 0x0fbfffbf6c20a000 0x03efffefdb082800 0xf4bffffffe71c003 0xfd2fffffff9c7000

def z1113 : W := mkw 0x660120bff61249fd 0xd980482ffd84927f 0x3000003ffe0000fc 0x0c00000fff80003f

def z1114 : W := mkw 0xe60120bffa1249fd 0x7980482ffe84927f 0x3000003ffe0000fc 0x0c00000fff80003f

def z1115 : W := mkw 0x5040004093ffffed 0xd410001024fffffb 0x0f40000001fffffc 0x03d00000007fffff

def z1116 : W := mkw 0x048571e3f01658e0 0x41215c78fc059638 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z1117 : W := mkw 0x008457400024b200 0x002115d000092c80 0xc7cfffc0007fff03 0xf1f3fff0001fffc0

def z1118 : W := mkw 0xc0ec5915db702db4 0x303b164576dc0b6d 0xfffffffffff03fff 0xfffffffffffc0fff

def z1119 : W := mkw 0x648571e3f036f8f9 0x59215c78fc0dbe3e 0x76cff3e7f07ff8ff 0xddb3fcf9fc1ffe3f

def z1120 : W := mkw 0x0068001481500090 0x001a000520540024 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z1121 : W := mkw 0x227a801c81d90098 0x089ea00720764026 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z1122 : W := mkw 0x2069203681db40d8 0x081a480da076d036 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z1123 : W := mkw 0x0b3baebe2c000000 0x02ceebaf8b000000 0xf0bffffffe000003 0xfc2fffffff800000

def z1124 : W := mkw 0x001306a83602096c 0xc004c1aa0d80825b 0xebf31ff87f803ffd 0x7afcc7fe1fe00fff

def z1125 : W := mkw 0x31fedf4001edb618 0x0c7fb7d0007b6d86 0xcfffffc001ffff1f 0xf3fffff0007fffc7

def z1126 : W := mkw 0xc06c1815db70edb5 0x301b060576dc3b6d 0xbffc1c3ffff1fffe 0x6fff070ffffc7fff

def z1127 : W := mkw 0x448571e3f236f9ed 0xd1215c78fc8dbe7b 0x76cff3e7f07ff8ff 0xddb3fcf9fc1ffe3f

def z1128 : W := mkw 0x0fbeff9f6c000000 0x03efbfe7db000000 0xd03cffdffe000002 0xf40f3ff7ff800000

def z1129 : W := mkw 0x006c1815db5009b4 0x001b060576d4026d 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z1130 : W := mkw 0x0fbfffbf6c00c001 0x03efffefdb003000 0xf0bffffffe01c003 0xfc2fffffff807000

def z1131 : W := mkw 0x0fbfffbf6c020048 0xc3efffefdb008012 0xf0bffffffe000003 0xfc2fffffff800000

def z1132 : W := mkw 0xdfecf917c971a490 0x37fb3e45f25c6924 0x140ce0078071c002 0x85033801e01c7000

def z1133 : W := mkw 0x0fffffbf6d400400 0x03ffffefdb500100 0xf9bfffffff800703 0xfe6fffffffe001c0

def z1134 : W := mkw 0xc02c18155a202d24 0x300b060556880b49 0xbbfc1c3fff803ffe 0x6eff070fffe00fff

def z1135 : W := mkw 0xc0041015da3029b4 0x30010405768c0a6d 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z1136 : W := mkw 0x4000004092be3bec 0xd000001024af8efb 0x0f40000001fe3ffc 0x03d00000007f8fff

def z1137 : W := mkw 0x227aa01681db40d8 0x089ea805a076d036 0x1cffe00781ffc0ff 0x873ff801e07ff03f

def z1138 : W := mkw 0x048571e3e016d0c1 0x41215c78f805b430 0x74cff3e7f07fc0e3 0xdd33fcf9fc1ff038

def z1139 : W := mkw 0x40857163d036f8e0 0x10215c58f40dbe38 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z1140 : W := mkw 0x04ac599568000000 0x012b16655a000000 0xf0bc1ffffe000002 0x7c2f07ffff800000

def z1141 : W := mkw 0x106c185549edb600 0x041b0615527b6d80 0xbffc1c3fffffff02 0x6fff070fffffffc0

def z1142 : W := mkw 0x000120aab61249ec 0xc000482aad84927b 0x3000003ffe0000fc 0x0c00000fff80003f

def z1143 : W := mkw 0x048571e37026b860 0x41215c78dc09ae18 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z1144 : W := mkw 0x01bedf4000acb200 0x006fb7d0002b2c80 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z1145 : W := mkw 0x1fbfffbf6c018000 0x07efffefdb006000 0xf0bffffffe01c003 0xfc2fffffff807000

def z1146 : W := mkw 0x2269203e815240d8 0x089a480fa0549036 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z1147 : W := mkw 0x0fbfffbf6c024040 0x03efffefdb009010 0xf0bffffffe0fc003 0xfc2fffffff83f000

def z1148 : W := mkw 0x007b803c81db00d8 0x001ee00f2076c036 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z1149 : W := mkw 0xc48579e3f836fce1 0x71215e78fe0dbf38 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z1150 : W := mkw 0x027ba03e81d90090 0x009ee80fa0764024 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z1151 : W := mkw 0x001206c8368e1b6c 0xc00481b20da386db 0xcb701fd87f8e3ffc 0x72dc07f61fe38fff

def z1152 : W := mkw 0x0facff976c000000 0x03eb3fe5db000000 0xf0bcfffffe000002 0xfc2f3fffff800000

def z1153 : W := mkw 0xc4ec5915db70adb5 0x313b164576dc2b6d 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z1154 : W := mkw 0x448571e3f036f8e1 0x51215c78fc0dbe38 0xffffffe7f1ffffe3 0xfffffff9fc7ffff8

def z1155 : W := mkw 0x00fed74001edb200 0x003fb5d0007b6c80 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z1156 : W := mkw 0x2b7ba63e85db40d8 0x0adee98fa176d036 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z1157 : W := mkw 0x10c0414001edb600 0x04301050007b6d80 0x4f43e3c001ffff01 0x93d0f8f0007fffc0

def z1158 : W := mkw 0x001306bd6c000000 0x0004c1af5b000000 0xf0b31ffffe000001 0x7c2cc7ffff800000

def z1159 : W := mkw 0x0f847f976c000000 0x03e11fe5db000000 0xd0001fc7fe000000 0x740007f1ff800000

def z1160 : W := mkw 0x55845fc17624bf25 0xd56117f05d892fc9 0xc3001fc07e003f00 0x70c007f01f800fc0

def z1161 : W := mkw 0x0fbfffbf6c000000 0x03efffefdb000000 0xf8ffffffff8000ff 0xfe3fffffffe0003f

def z1162 : W := mkw 0x2213a03e809b40d8 0x0884e80fa026d036 0x34cfe03f807fc0ff 0x8d33f80fe01ff03f

def z1163 : W := mkw 0x00120640128e1b6c 0xc004819004a386db 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z1164 : W := mkw 0x40000040929e5bed 0xd000001024a796fb 0x0b400000018e3ffc 0x02d0000000638fff

def z1165 : W := mkw 0x227ba63e85db40d8 0x089ee98fa176d036 0xbcffec3f8fffc0ff 0xaf3ffb0fe3fff03f

def z1166 : W := mkw 0x06bff7bf64000000 0x01affdefd9000000 0xf0bffffffe000003 0xfc2fffffff800000

def z1167 : W := mkw 0x1196d74000adb200 0x0465b5d0002b6c80 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z1168 : W := mkw 0x448571e37024b821 0x51215c78dc092e08 0x76cff3e7f07ff803 0xddb3fcf9fc1ffe00

def z1169 : W := mkw 0xc0680815db702db4 0x301a020576dc0b6d 0xbf700c3ffff03ffc 0x2fdc030ffffc0fff

def z1170 : W := mkw 0x3040004093fffffc 0xcc10001024ffffff 0x0f40000001fffffc 0x03d00000007fffff

def z1171 : W := mkw 0x4fbfffbf6c20a001 0x13efffefdb082800 0xf0bffffffe000003 0xfc2fffffff800000

def z1172 : W := mkw 0x03bfff3f48000000 0x00efffcfd2000000 0xf0bffffffe000003 0xfc2fffffff800000

def z1173 : W := mkw 0x0fbfffbf6c000000 0x03efffefdb000000 0xf4fffffffe7fc003 0xfd3fffffff9ff000

def z1174 : W := mkw 0xc1ecd915db702db4 0x307b364576dc0b6d 0xbffcfc3ffff03ffe 0xefff3f0ffffc0fff

def z1175 : W := mkw 0xc02c1815da1009b4 0x300b06057684026d 0xbbfc1c3fff803ffe 0x6eff070fffe00fff

def z1176 : W := mkw 0x448571e3f036f8e1 0x51215c78fc0dbe38 0x740fe3e7f07fc0e3 0x9d03f8f9fc1ff038

def z1177 : W := mkw 0x11fedf4149edb600 0x047fb7d0527b6d80 0xcfffffc07fffff03 0xf3fffff01fffffc0

def z1178 : W := mkw 0x06bff9bf68000000 0x01affe6fda000000 0xf0bffffffe000003 0xfc2fffffff800000

def z1179 : W := mkw 0x9b7a8e1c0fc90714 0x26dea38703f241c5 0x89300c180f80071c 0x224c030603e001c7

def z1180 : W := mkw 0x00120648168c1b2c 0x8004819205a306cb 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z1181 : W := mkw 0x0004100152000924 0x0001040054800249 0xbbfc1c3fff803ffe 0x6eff070fffe00fff

def z1182 : W := mkw 0x01bfdfbd6c000000 0x006ff7ef5b000000 0xf0bffffffe000003 0xfc2fffffff800000

def z1183 : W := mkw 0x001326ea248e5248 0xc004c9ba89239492 0x4003e3c0000fc001 0x9000f8f00003f000

def z1184 : W := mkw 0x448571ebf436f8e9 0xd1215c7afd0dbe3a 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z1185 : W := mkw 0x00000040929e5bec 0xc000001024a796fb 0x0f40000001fffffc 0x03d00000007fffff

def z1186 : W := mkw 0x806808149b500db4 0x201a020526d4036d 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z1187 : W := mkw 0x4c8571e3fc36f8e1 0x53215c78ff0dbe38 0x76cff3e7fe7ff8e3 0xddb3fcf9ff9ffe38

def z1188 : W := mkw 0x00857122801240c0 0x00215c48a0049030 0x74cff3e7807fc0e3 0xdd33fcf9e01ff038

def z1189 : W := mkw 0xc1fedf0093702db4 0x307fb7c024dc0b6d 0xcfffffc001f03fff 0xf3fffff0007c0fff

def z1190 : W := mkw 0x001306e8368e1b6c 0xc004c1ba0da386db 0xeb301ff87f803ffc 0x7acc07fe1fe00fff

def z1191 : W := mkw 0x0fffffbf6d410000 0x03ffffefdb504000 0xf4bffffffe71c003 0xfd2fffffff9c7000

def z1192 : W := mkw 0x440120a3f61249e5 0xd1004828fd849279 0x30000027fe0000e0 0x0c000009ff800038

def z1193 : W := mkw 0x237bae3e81db40d8 0x08deeb8fa076d036 0xbcffec3f81ffc0ff 0xaf3ffb0fe07ff03f

def z1194 : W := mkw 0x11fedf5549edb600 0x047fb7d5527b6d80 0xdfffffc781ffff03 0xf7fffff1e07fffc0

def z1195 : W := mkw 0x448571a3f03268e0 0x11215c68fc0c9a38 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z1196 : W := mkw 0x11d6df4001edb600 0x0475b7d0007b6d80 0xcf43ffc001ffff01 0xf3d0fff0007fffc0

def z1197 : W := mkw 0x1dfedf4149edb600 0x077fb7d0527b6d80 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z1198 : W := mkw 0x1fffffbf6d410400 0x07ffffefdb504100 0xf0bffffffe000003 0xfc2fffffff800000

def z1199 : W := mkw 0x227ba03e81db40d8 0x089ee80fa076d036 0x340fe03f807fc0ff 0x8d03f80fe01ff03f

def z1200 : W := mkw 0x448571e3e036f0c1 0x51215c78f80dbc30 0x74cfe3e7807fc0e3 0x9d33f8f9e01ff038

def z1201 : W := mkw 0xcd845fc17e24bd25 0x736117f05f892f49 0xc3001fc07e003f00 0x70c007f01f800fc0

def z1202 : W := mkw 0xdd845fc17e24bf24 0x376117f05f892fc9 0xc3001fc07e003f00 0x70c007f01f800fc0

def z1203 : W := mkw 0x448451c1f034b8a1 0x512114707c0d2e28 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z1204 : W := mkw 0x0ead79bf6c000000 0x03ab5e6fdb000000 0xf0bffffffe000003 0xfc2fffffff800000

def z1205 : W := mkw 0x2fffffbf6dcb4048 0x0bffffefdb72d012 0xfcffffffffffc003 0xff3ffffffffff000

def z1206 : W := mkw 0x448571e3f636f9e5 0xd1215c78fd8dbe79 0x76cff3e7fe7ff8e3 0xddb3fcf9ff9ffe38

def z1207 : W := mkw 0x0b1386e8368e1b6c 0xc2c4e1ba0da386db 0xebf31ff87f8e3ffd 0x7afcc7fe1fe38fff

def z1208 : W := mkw 0x048161a2a01240c0 0x01205868a8049030 0x74cfe3e7807fc0e3 0x9d33f8f9e01ff038

def z1209 : W := mkw 0x00012062801650c0 0x00004818a0059430 0x76cff3e7807ff8e3 0xddb3fcf9e01ffe38

def z1210 : W := mkw 0x1f93e7ea248f9248 0xc7e4f9fa8923e492 0x4003e3c0000fc001 0x9000f8f00003f000

def z1211 : W := mkw 0x0e0126bf6c000000 0x038049afdb000000 0xf0001ffffe000000 0x7c0007ffff800000

def z1212 : W := mkw 0x337a861c01c90218 0x0cdea18700724086 0x083000180180001c 0x020c000600600007

def z1213 : W := mkw 0x001716a964000000 0x0005c5aa59000000 0xf0bf1ffffe000003 0x7c2fc7ffff800000

def z1214 : W := mkw 0xcdec5915c9702490 0x337b1645725c0924 0x140c000780700002 0x05030001e01c0000

def z1215 : W := mkw 0x11fedf4141edb600 0x047fb7d0507b6d80 0xffffffe7f1ffff03 0xfffffff9fc7fffc0

def z1216 : W := mkw 0xb37a8e1c0bc9071c 0x2cdea38702f241c7 0x89300c180f80071c 0x224c030603e001c7

def z1217 : W := mkw 0x408571629036f8e1 0x50215c58a40dbe38 0x76cff3e7807ff8e3 0xddb3fcf9e01ffe38

def z1218 : W := mkw 0x0fbfffbf6c000000 0x03efffefdb000000 0xf0301ffffe000000 0x7c0c07ffff800000

def z1219 : W := mkw 0xd1ec5915c970a490 0x347b1645725c2924 0x140c000780700002 0x05030001e01c0000

def z1220 : W := mkw 0x337ba63e81db42d8 0x0cdee98fa076d0b6 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z1221 : W := mkw 0xd06c1815db71adb4 0x341b060576dc6b6d 0xbffc1c3ffff1fffe 0x6fff070ffffc7fff

def z1222 : W := mkw 0x008571e2b036f8e0 0x40215c78ac0dbe38 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z1223 : W := mkw 0x2fbfffbf6c014000 0x0befffefdb005000 0xf0bffffffe01c003 0xfc2fffffff807000

def z1224 : W := mkw 0x137a8e1c01c90600 0x04dea38700724180 0x89300c1801800700 0x224c0306006001c0

def z1225 : W := mkw 0x001306e836041b24 0xc004c1ba0d8106c9 0xebf31ff87f803ffd 0x7afcc7fe1fe00fff

def z1226 : W := mkw 0x4d8579e3f836f8e1 0x53615e78fe0dbe38 0x76cff3e7f07ff8e3 0xddb3fcf9fc1ffe38

def z1227 : W := mkw 0x007ba03681db40d0 0x001ee80da076d034 0x3cffe03f81ffc0ff 0x8f3ff80fe07ff03f

def z1228 : W := mkw 0x008471428034f080 0x00211c50a00d3c20 0x56cff3c7807ff803 0xd5b3fcf1e01ffe00

def z1229 : W := mkw 0x2fbfffbf6c000018 0x0befffefdb000006 0xf0bffffffe00001f 0xfc2fffffff800007

def z1230 : W := mkw 0x006c18155b602d24 0x001b060556d80b49 0xbffc1c3ffff03ffe 0x6fff070ffffc0fff

def z1231 : W := mkw 0x01fedf4001cd1200 0x007fb7d000734480 0xcfffffc001ffff03 0xf3fffff0007fffc0

def z1232 : W := mkw 0x1196df4000adb600 0x0465b7d0002b6d80 0xc7cfffc0007fff03 0xf1f3fff0001fffc0

def z1233 : W := mkw 0x0e8161bf6c000000 0x03a0586fdb000000 0x7003e3fffe000001 0x9c00f8ffff800000

def z1234 : W := mkw 0x227ba0bea5db40d8 0x089ee82fa976d036 0x3cffe03fffffc0ff 0x8f3ff80ffffff03f

def z1235 : W := mkw 0x008571620024b000 0x00215c5880092c00 0x76cff3e7807ff803 0xddb3fcf9e01ffe00

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z0,z2,z3,z4,z5,z6])],[(0,[z8,z9,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z10,z6]),(0,[z0,z2,z3,z4,z5,z6,z11]),(0,[z0,z2,z3,z12,z4,z5,z6]),(0,[z0,z2,z3,z4,z13,z5,z6]),(0,[z14,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z15,z5,z6])],[(0,[z0,z2,z3,z4,z5,z16,z6]),(0,[z0,z17,z2,z18,z3,z4,z5]),(0,[z0,z19,z2,z3,z4,z5,z6]),(0,[z0,z20,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z21])],[(0,[z22,z0,z2,z3,z4,z5,z6]),(0,[z23,z0,z24,z3,z4,z5,z6]),(0,[z25,z2,z3,z26,z4,z5,z6]),(0,[z0,z27,z3,z4,z5,z28,z6]),(0,[z0,z29,z2,z3,z4,z5,z6])],[(1,[z0,z30,z2,z3,z4,z5]),(0,[z2,z3,z26,z4,z31,z5,z6]),(1,[z0,z32,z33,z4,z5,z6])],[(0,[z0,z2,z18,z3,z4,z5,z6]),(0,[z34,z0,z2,z3,z35,z4,z6]),(0,[z0,z2,z3,z4,z36,z5,z6]),(1,[z37,z2,z3,z4,z5,z6]),(0,[z37,z2,z3,z4,z5,z6,z38])],[(0,[z0,z2,z3,z4,z5,z39,z6]),(0,[z0,z2,z40,z3,z4,z5,z41]),(1,[z0,z42,z3,z4,z5,z6]),(0,[z43,z2,z3,z4,z44,z5,z6]),(1,[z0,z45,z3,z4,z5,z46])],[(0,[z47,z0,z48,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z6,z49]),(0,[z0,z50,z2,z3,z4,z5,z6]),(0,[z0,z51,z2,z52,z4,z5,z6])]],
   [[(0,[z0,z53,z2,z3,z4,z5,z6])],[(0,[z54,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z55]),(0,[z0,z56,z2,z3,z5,z6,z57]),(0,[z0,z2,z3,z58,z4,z5,z6])],[(0,[z8,z23,z0,z2,z3,z5,z6]),(0,[z25,z0,z2,z3,z31,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z59]),(0,[z8,z0,z60,z2,z3,z4,z6]),(1,[z0,z2,z3,z4,z61,z38])],[(1,[z0,z62,z2,z4,z5,z6]),(1,[z0,z63,z2,z3,z5,z6]),(0,[z0,z27,z3,z33,z4,z5,z6]),(0,[z0,z64,z3,z4,z65,z5,z6]),(0,[z0,z51,z60,z2,z3,z4,z6])],[(0,[z0,z2,z3,z4,z5,z66,z6]),(0,[z0,z67,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z68,z5,z6]),(0,[z0,z69,z2,z70,z4,z5,z6]),(0,[z0,z2,z71,z3,z4,z5,z6])],[(1,[z0,z2,z3,z72,z5,z6]),(0,[z0,z73,z2,z3,z4,z5,z6]),(1,[z0,z74,z3,z4,z5,z6]),(0,[z0,z75,z2,z3,z4,z65,z6]),(0,[z0,z2,z3,z35,z4,z76,z6]),(0,[z0,z2,z3,z4,z77,z6,z78]),(0,[z0,z2,z3,z4,z61,z5,z79])],[(0,[z0,z2,z3,z4,z80,z5,z6]),(0,[z0,z2,z3,z4,z5,z81,z6]),(0,[z0,z82,z2,z3,z4,z5,z6])],[]],
   [[],[(0,[z0,z2,z83,z3,z4,z5,z6]),(0,[z0,z84,z2,z3,z4,z5,z6]),(0,[z0,z85,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z86,z4,z5,z6]),(0,[z0,z87,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z88]),(0,[z0,z2,z3,z4,z5,z89,z6]),(0,[z0,z2,z3,z4,z90,z5,z6]),(0,[z0,z64,z91,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z92,z6]),(0,[z0,z2,z93,z3,z4,z5,z6]),(0,[z0,z2,z94,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z95,z5,z6])],[(0,[z0,z2,z3,z4,z5,z96,z6]),(0,[z0,z2,z3,z97,z4,z5,z6]),(0,[z0,z98,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z99,z5,z6]),(0,[z0,z2,z100,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z101,z6]),(0,[z0,z102,z2,z3,z4,z5,z6])],[(1,[z103,z104,z3,z4,z5,z6]),(0,[z105,z0,z2,z106,z4,z5,z6]),(0,[z0,z2,z3,z107,z4,z5,z6]),(0,[z0,z51,z2,z27,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z108,z6])],[(0,[z0,z2,z109,z3,z4,z5,z6]),(1,[z0,z3,z4,z110,z5,z6])],[(0,[z103,z0,z3,z4,z5,z28,z6]),(0,[z2,z40,z3,z4,z5,z111,z6]),(0,[z0,z2,z3,z4,z112,z5,z6]),(1,[z0,z2,z3,z113,z5,z6]),(0,[z114,z0,z2,z3,z4,z5,z6]),(1,[z0,z3,z4,z5,z6,z115]),(0,[z0,z2,z116,z4,z5,z117,z6])],[(0,[z103,z0,z118,z3,z4,z5,z6]),(0,[z0,z69,z2,z3,z119,z5,z6]),(0,[z0,z69,z2,z4,z120,z5,z6]),(0,[z0,z2,z3,z4,z5,z121,z6]),(0,[z8,z0,z2,z3,z35,z5,z6])]],
   [[(0,[z122,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z123,z4,z6]),(0,[z0,z64,z2,z27,z4,z5,z6])],[(1,[z25,z2,z3,z26,z5,z6]),(0,[z0,z124,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z125,z5,z6])],[(0,[z0,z126,z2,z3,z4,z5,z6]),(0,[z0,z69,z2,z3,z4,z5,z6]),(1,[z0,z69,z2,z120,z5,z6])],[(1,[z23,z2,z3,z31,z5,z6]),(0,[z43,z0,z2,z3,z4,z5,z127]),(0,[z47,z0,z45,z2,z3,z4,z5]),(0,[z0,z128,z2,z3,z4,z5,z6]),(0,[z0,z129,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z130,z4,z5,z6]),(0,[z0,z2,z131,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z132])],[(0,[z0,z118,z2,z3,z133,z5,z6]),(0,[z0,z134,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z135,z6]),(0,[z0,z2,z3,z4,z136,z5,z6]),(0,[z0,z137,z2,z3,z4,z5,z6]),(0,[z0,z138,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z139,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z140]),(0,[z0,z2,z3,z4,z5,z141,z6]),(0,[z0,z2,z3,z142,z4,z5,z6]),(0,[z0,z143,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z5,z77,z6,z144])],[(0,[z103,z0,z3,z33,z4,z5,z6]),(0,[z0,z145,z2,z3,z4,z5,z6]),(0,[z0,z2,z27,z3,z4,z5,z6]),(0,[z0,z2,z52,z3,z146,z5,z6]),(1,[z0,z147,z2,z3,z5,z6])],[(0,[z0,z2,z3,z4,z5,z148,z6]),(0,[z0,z2,z3,z4,z149,z5,z6]),(0,[z43,z47,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z150,z4,z5,z6]),(0,[z0,z2,z151,z3,z4,z5,z6]),(0,[z0,z152,z2,z3,z133,z5,z6]),(0,[z0,z2,z3,z4,z5,z153,z6]),(0,[z0,z91,z2,z3,z4,z5,z46]),(0,[z154,z0,z2,z3,z4,z5,z6])]],
   [[(0,[z103,z0,z155,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z156,z6]),(0,[z0,z2,z70,z3,z119,z5,z6]),(0,[z8,z0,z2,z3,z119,z5,z6])],[(0,[z0,z2,z3,z4,z5,z157,z6]),(0,[z0,z51,z2,z4,z120,z5,z6]),(0,[z0,z158,z2,z3,z4,z5,z6])],[(0,[z0,z2,z116,z33,z4,z5,z6]),(0,[z0,z60,z2,z3,z4,z5,z6]),(1,[z0,z159,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z160,z6])],[(0,[z0,z2,z2,z3,z4,z5,z6]),(0,[z43,z2,z3,z4,z31,z5,z6]),(0,[z34,z2,z3,z4,z5,z161,z6]),(0,[z0,z2,z3,z4,z5,z162,z6]),(0,[z0,z2,z70,z3,z4,z5,z6]),(0,[z0,z163,z2,z116,z4,z5,z6]),(0,[z8,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z164,z4,z5,z6])],[(1,[z34,z2,z3,z4,z161,z6]),(1,[z0,z2,z3,z165,z4,z6]),(0,[z0,z45,z152,z3,z4,z5,z6]),(0,[z0,z166,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z46]),(0,[z0,z51,z2,z3,z4,z5,z6])],[(0,[z47,z0,z2,z3,z4,z5,z57]),(0,[z0,z167,z2,z3,z4,z5,z6]),(0,[z168,z0,z2,z3,z4,z5,z6]),(1,[z0,z3,z169,z4,z5,z6]),(0,[z0,z2,z3,z170,z5,z76,z6])],[(0,[z103,z0,z45,z3,z4,z5,z6]),(0,[z105,z2,z40,z3,z4,z5,z6]),(0,[z0,z171,z2,z3,z4,z5,z6]),(1,[z0,z3,z4,z172,z5,z6]),(0,[z0,z45,z27,z3,z4,z5,z6]),(0,[z0,z2,z173,z3,z4,z5,z6]),(0,[z174,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z175]),(0,[z0,z2,z3,z176,z4,z5,z6])]],
   [[(0,[z0,z18,z3,z4,z65,z5,z6]),(0,[z47,z0,z2,z3,z4,z5,z117]),(0,[z0,z177,z2,z3,z5,z6,z144])],[(0,[z178,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z179,z5,z6]),(0,[z0,z2,z3,z4,z5,z161,z6]),(0,[z0,z32,z3,z4,z5,z28,z6]),(0,[z0,z2,z52,z3,z4,z5,z6])],[(0,[z0,z155,z3,z4,z5,z180,z6]),(1,[z0,z2,z3,z5,z6,z181])],[(0,[z0,z2,z3,z133,z4,z5,z6]),(1,[z2,z3,z4,z5,z6,z182])],[(0,[z183,z0,z2,z3,z72,z5,z6]),(0,[z184,z0,z2,z3,z4,z5,z6]),(1,[z0,z185,z2,z3,z4,z5]),(0,[z0,z2,z186,z3,z4,z5,z6]),(0,[z187,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z188,z6]),(1,[z0,z2,z3,z4,z189,z6]),(0,[z0,z155,z2,z3,z35,z4,z6]),(0,[z0,z45,z3,z4,z5,z6,z46]),(0,[z0,z2,z3,z4,z190,z5,z6])],[(0,[z0,z63,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z191,z5,z6]),(0,[z0,z2,z3,z120,z170,z5,z6]),(0,[z0,z177,z2,z3,z4,z5,z144]),(0,[z0,z48,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z192]),(0,[z0,z2,z3,z4,z44,z6,z38]),(0,[z0,z64,z2,z33,z4,z5,z6]),(0,[z193,z0,z2,z3,z4,z5,z6]),(1,[z0,z177,z2,z3,z5,z144])],[(0,[z105,z0,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z6,z194])],[(0,[z0,z2,z3,z195,z4,z5,z6]),(1,[z0,z2,z4,z196,z5,z6]),(0,[z0,z32,z3,z33,z4,z5,z6]),(0,[z0,z2,z3,z197,z4,z5,z6]),(0,[z0,z198,z2,z3,z4,z5,z6]),(0,[z0,z199,z2,z4,z5,z6,z38])],[(0,[z0,z2,z3,z200,z5,z161,z6]),(0,[z0,z2,z3,z4,z5,z201,z6]),(0,[z0,z202,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z203,z6])],[(0,[z47,z0,z2,z3,z4,z5,z111]),(0,[z0,z204,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z170,z5,z77,z6])],[(0,[z0,z205,z2,z3,z4,z5,z6])],[(0,[z206,z0,z2,z3,z4,z5,z6]),(0,[z0,z207,z2,z3,z4,z5,z6]),(0,[z0,z208,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z209,z6]),(0,[z210,z0,z2,z3,z4,z5,z6]),(0,[z211,z0,z2,z3,z4,z5,z6]),(0,[z0,z212,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z185,z2,z3,z4,z5,z6]),(0,[z43,z2,z3,z4,z5,z6,z127]),(0,[z0,z3,z4,z5,z213,z6,z127]),(0,[z214,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z70,z119,z4,z5,z6])],[(1,[z0,z2,z3,z4,z5,z215]),(0,[z0,z2,z3,z4,z5,z6,z216]),(0,[z0,z2,z3,z4,z5,z217,z6])],[(0,[z0,z2,z3,z4,z5,z6,z218]),(0,[z0,z2,z3,z86,z4,z5,z77])],[(0,[z0,z2,z219,z3,z4,z5,z6]),(1,[z0,z171,z3,z4,z5,z6])],[(0,[z0,z2,z3,z220,z4,z5,z6]),(0,[z0,z2,z3,z4,z221,z5,z6]),(0,[z0,z2,z3,z222,z4,z5,z6])],[(0,[z103,z183,z2,z3,z4,z5,z6]),(0,[z223,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z224])],[(0,[z0,z2,z3,z4,z5,z6,z225]),(0,[z47,z2,z3,z4,z5,z111,z6]),(0,[z0,z226,z2,z3,z4,z5,z6]),(1,[z0,z227,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z61,z5,z38]),(0,[z0,z2,z3,z4,z5,z228,z6])],[(0,[z0,z229,z2,z3,z4,z5,z6]),(0,[z25,z0,z2,z3,z170,z5,z6]),(1,[z0,z230,z2,z4,z5,z6]),(0,[z0,z231,z2,z3,z4,z5,z6])]],
   [[(0,[z2,z3,z4,z31,z5,z111,z6]),(0,[z0,z155,z64,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z232])],[(1,[z0,z2,z4,z233,z5,z6])],[(0,[z234,z0,z2,z3,z4,z5,z6]),(0,[z9,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z235,z5,z6]),(0,[z0,z138,z3,z4,z5,z6,z38])],[(0,[z0,z2,z3,z236,z4,z5,z6]),(0,[z0,z2,z3,z146,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z237]),(0,[z0,z2,z4,z5,z6,z237,z38])],[(0,[z105,z0,z2,z119,z4,z5,z6]),(0,[z0,z2,z3,z238,z4,z5,z6]),(0,[z239,z0,z2,z3,z4,z5,z6]),(1,[z0,z240,z3,z4,z5,z6]),(0,[z0,z2,z3,z241,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z242,z6])],[(0,[z0,z2,z3,z4,z5,z243,z6]),(0,[z43,z0,z2,z3,z4,z61,z5]),(0,[z0,z74,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z244,z6]),(1,[z0,z245,z3,z4,z5,z6])],[(0,[z0,z246,z2,z3,z4,z5,z6]),(0,[z104,z2,z3,z4,z5,z111,z6]),(0,[z247,z0,z2,z3,z4,z5,z6]),(0,[z43,z2,z40,z3,z4,z5,z6]),(0,[z0,z2,z3,z248,z4,z5,z6]),(0,[z0,z249,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z250,z5,z6]),(0,[z0,z2,z3,z4,z251,z5,z6]),(0,[z0,z2,z3,z4,z5,z252,z6])],[(1,[z0,z64,z27,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z253]),(0,[z0,z254,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z255,z120,z6]),(0,[z0,z227,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z104,z3,z4,z65,z5,z6]),(0,[z0,z2,z3,z256,z4,z5,z6]),(0,[z0,z257,z2,z3,z4,z5,z6])],[(0,[z258,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z259,z6]),(0,[z0,z2,z3,z35,z4,z6,z38]),(0,[z260,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z38])],[],[(0,[z0,z2,z3,z261,z4,z5,z6]),(0,[z34,z2,z3,z4,z5,z111,z6]),(0,[z0,z163,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z26,z65,z5,z6]),(0,[z0,z262,z2,z3,z4,z5,z6]),(0,[z0,z263,z2,z3,z4,z5,z6]),(1,[z264,z2,z3,z4,z5,z6])],[(0,[z265,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z266,z5,z6]),(1,[z0,z2,z3,z146,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z267]),(0,[z0,z2,z3,z4,z268,z5,z6]),(0,[z0,z2,z3,z4,z5,z269,z6]),(0,[z0,z3,z86,z4,z270,z5,z6])],[(0,[z105,z0,z2,z3,z4,z271,z6]),(0,[z43,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z180,z6]),(1,[z0,z91,z3,z4,z5,z28])]],
   [[(0,[z0,z118,z3,z4,z65,z5,z6]),(0,[z0,z60,z2,z3,z35,z4,z6]),(0,[z0,z2,z3,z4,z5,z76,z6])],[(0,[z272,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z273,z6]),(0,[z34,z0,z2,z3,z4,z161,z6]),(0,[z0,z2,z3,z4,z5,z111,z6]),(0,[z8,z0,z2,z3,z4,z170,z6]),(0,[z0,z2,z3,z4,z274,z5,z6])],[(0,[z0,z152,z18,z3,z4,z5,z6]),(0,[z2,z3,z4,z44,z5,z161,z6]),(0,[z0,z2,z3,z275,z4,z5,z6]),(0,[z0,z51,z2,z3,z35,z4,z6])],[(0,[z276,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z277,z5,z6]),(0,[z0,z2,z3,z35,z170,z5,z6])],[(0,[z0,z278,z2,z3,z4,z5,z6]),(0,[z0,z2,z279,z3,z4,z5,z6]),(0,[z0,z2,z280,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z281,z5,z6])],[(0,[z0,z2,z3,z4,z282,z5,z6]),(0,[z0,z45,z2,z3,z4,z5,z46]),(0,[z0,z2,z3,z4,z5,z6,z57]),(0,[z0,z2,z3,z283,z4,z5,z6]),(0,[z0,z3,z35,z4,z110,z5,z6])],[(0,[z0,z2,z284,z3,z4,z5,z6]),(0,[z285,z0,z2,z3,z4,z5,z6]),(0,[z0,z286,z2,z3,z4,z5,z6]),(0,[z0,z287,z2,z3,z4,z5,z6]),(0,[z0,z163,z288,z3,z4,z5,z6]),(0,[z37,z0,z2,z3,z4,z5,z6]),(0,[z0,z147,z2,z3,z5,z6,z38])],[(0,[z0,z63,z2,z3,z5,z161,z6]),(0,[z0,z45,z32,z3,z4,z5,z6]),(0,[z0,z51,z2,z3,z4,z289,z6]),(0,[z0,z2,z52,z3,z35,z4,z6]),(0,[z0,z3,z4,z5,z6,z115,z57]),(0,[z0,z2,z290,z3,z4,z5,z6]),(1,[z0,z291,z2,z3,z4,z6])]],
   [[(1,[z0,z2,z3,z4,z5,z6]),(0,[z25,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z292]),(0,[z0,z2,z3,z4,z5,z293,z6])],[(0,[z183,z0,z18,z3,z4,z5,z6]),(0,[z0,z62,z2,z3,z4,z5,z6]),(0,[z0,z2,z294,z3,z4,z5,z6]),(0,[z0,z2,z295,z3,z4,z5,z6]),(0,[z0,z51,z2,z70,z4,z5,z6]),(0,[z296,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z35,z4,z233,z5,z6])],[(0,[z297,z0,z2,z3,z4,z5,z6]),(0,[z298,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z299]),(0,[z0,z155,z2,z52,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z300,z6]),(0,[z0,z2,z4,z5,z117,z6,z57]),(0,[z0,z2,z3,z4,z301,z5,z6])],[(0,[z0,z2,z302,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z303,z6]),(0,[z0,z48,z2,z3,z35,z4,z6])],[(0,[z0,z2,z52,z3,z4,z289,z6]),(0,[z304,z0,z2,z3,z4,z5,z6])],[(0,[z43,z104,z2,z3,z4,z5,z6]),(0,[z0,z159,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z160,z6,z57]),(0,[z0,z305,z2,z3,z4,z5,z6])],[(0,[z306,z2,z3,z4,z5,z111,z6]),(0,[z0,z2,z3,z4,z5,z307,z6]),(0,[z0,z308,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z79,z6]),(0,[z309,z0,z2,z3,z4,z5,z6])],[(0,[z0,z40,z3,z238,z4,z5,z6]),(0,[z47,z0,z2,z3,z86,z4,z5]),(0,[z0,z3,z33,z4,z5,z6,z46]),(0,[z0,z2,z116,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z310,z5,z6]),(0,[z0,z2,z3,z311,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z77,z6])]],
   [[(0,[z0,z2,z312,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z313,z6]),(0,[z0,z2,z3,z4,z5,z6,z314]),(0,[z0,z2,z3,z4,z315,z5,z6]),(0,[z316,z0,z2,z3,z4,z5,z6])],[(0,[z317,z0,z2,z3,z4,z5,z6]),(0,[z0,z318,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z319,z5,z6]),(0,[z0,z2,z3,z4,z320,z5,z6]),(0,[z0,z177,z2,z70,z3,z5,z6])],[(0,[z0,z2,z321,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z322,z6])],[(0,[z323,z0,z2,z3,z4,z5,z6]),(0,[z0,z324,z2,z3,z4,z5,z6]),(1,[z0,z288,z3,z4,z5,z6]),(1,[z0,z48,z2,z3,z4,z79]),(0,[z0,z2,z325,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z326]),(0,[z327,z0,z2,z3,z4,z5,z6])],[(0,[z328,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z24,z3,z4,z5,z6]),(0,[z0,z329,z2,z3,z4,z5,z6]),(1,[z0,z75,z2,z3,z4,z6])],[(0,[z330,z0,z2,z3,z4,z5,z6]),(0,[z0,z64,z27,z3,z4,z5,z6]),(0,[z0,z118,z152,z3,z4,z5,z6]),(0,[z0,z163,z2,z3,z4,z5,z117])],[(0,[z103,z0,z3,z133,z4,z5,z6]),(0,[z34,z0,z2,z3,z4,z44,z6])]],
   [[(0,[z0,z2,z3,z331,z4,z5,z6]),(0,[z0,z332,z2,z3,z4,z5,z6]),(0,[z333,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z334,z6])],[(0,[z335,z0,z2,z3,z4,z5,z6]),(0,[z25,z23,z2,z3,z4,z5,z6]),(0,[z0,z2,z336,z3,z4,z5,z6]),(0,[z0,z91,z3,z4,z5,z28,z6]),(0,[z264,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z337,z4,z5,z6]),(0,[z0,z2,z3,z338,z4,z5,z6]),(0,[z0,z339,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z340,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z341,z6])],[(0,[z0,z64,z2,z3,z4,z5,z6]),(0,[z342,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z343,z4,z5,z6]),(0,[z0,z2,z33,z4,z5,z6,z57]),(0,[z0,z64,z3,z4,z5,z6,z46]),(0,[z0,z2,z3,z4,z255,z5,z6]),(1,[z8,z0,z2,z3,z76,z6]),(0,[z0,z2,z344,z3,z4,z5,z6])],[(0,[z0,z2,z33,z4,z289,z5,z6])],[(0,[z0,z2,z3,z4,z5,z345,z6]),(0,[z0,z346,z2,z3,z4,z5,z6]),(0,[z347,z0,z2,z3,z4,z5,z6]),(0,[z0,z45,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z348]),(1,[z0,z2,z52,z4,z289,z6]),(0,[z0,z2,z3,z4,z79,z6,z38])],[(0,[z23,z0,z42,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z349,z5,z6]),(0,[z43,z0,z177,z2,z3,z4,z5]),(0,[z0,z2,z4,z289,z5,z269,z6])]],
   [[(0,[z9,z0,z2,z3,z35,z4,z6]),(0,[z0,z152,z2,z3,z4,z5,z6]),(0,[z0,z2,z350,z3,z4,z5,z6]),(1,[z0,z199,z2,z4,z5,z6])],[(0,[z0,z2,z3,z4,z161,z6,z38]),(0,[z0,z2,z3,z4,z351,z5,z6]),(0,[z0,z91,z3,z33,z4,z5,z6]),(0,[z0,z2,z4,z289,z5,z117,z6]),(0,[z0,z2,z3,z86,z5,z77,z6])],[(0,[z0,z2,z40,z3,z4,z5,z215]),(0,[z0,z352,z2,z3,z4,z5,z161]),(0,[z0,z2,z3,z4,z5,z353,z6]),(0,[z0,z155,z3,z4,z5,z28,z6])],[(0,[z0,z354,z2,z3,z4,z5,z6]),(0,[z0,z42,z2,z3,z4,z5,z6]),(0,[z23,z0,z2,z3,z26,z5,z6]),(0,[z23,z0,z2,z3,z31,z5,z6]),(0,[z0,z185,z2,z3,z4,z31,z5]),(0,[z0,z2,z355,z3,z4,z5,z6]),(0,[z0,z3,z133,z4,z65,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z356]),(0,[z0,z2,z3,z357,z4,z5,z6]),(1,[z0,z3,z4,z5,z228,z6])],[(1,[z0,z2,z3,z261,z5,z6]),(0,[z0,z2,z358,z3,z4,z5,z6]),(1,[z43,z2,z3,z4,z5,z127]),(0,[z359,z0,z2,z3,z4,z5,z6]),(0,[z0,z118,z2,z3,z65,z5,z6]),(0,[z0,z2,z360,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z361,z6]),(0,[z362,z0,z2,z3,z4,z5,z6]),(0,[z8,z0,z2,z3,z5,z76,z6])],[(0,[z0,z2,z363,z3,z4,z5,z6]),(0,[z0,z364,z2,z3,z4,z5,z6]),(0,[z0,z365,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z366,z6]),(0,[z0,z2,z3,z4,z367,z5,z6]),(0,[z0,z2,z3,z4,z5,z368,z6]),(0,[z0,z2,z3,z4,z5,z369,z6]),(0,[z0,z2,z52,z3,z4,z44,z6]),(1,[z0,z155,z3,z4,z180,z6]),(0,[z0,z2,z3,z4,z5,z370,z6]),(0,[z8,z0,z177,z2,z3,z5,z6])],[(0,[z183,z0,z2,z3,z4,z5,z6]),(0,[z0,z152,z2,z3,z65,z5,z6]),(0,[z0,z60,z2,z197,z4,z5,z6])]],
   [[(1,[z0,z2,z3,z4,z271,z6]),(0,[z0,z2,z3,z4,z5,z371,z6]),(0,[z0,z2,z3,z4,z200,z5,z6]),(0,[z0,z32,z2,z33,z4,z5,z6]),(1,[z0,z263,z2,z3,z4,z6]),(0,[z0,z2,z3,z372,z4,z5,z6]),(0,[z0,z152,z3,z133,z4,z5,z6]),(0,[z0,z2,z3,z4,z373,z5,z6]),(0,[z0,z2,z3,z4,z5,z374,z6])],[(1,[z0,z3,z238,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z160,z6])],[(0,[z2,z3,z4,z44,z5,z111,z6]),(0,[z0,z48,z2,z3,z4,z44,z6]),(0,[z0,z155,z3,z33,z4,z5,z6]),(0,[z0,z2,z3,z4,z113,z5,z6]),(0,[z0,z69,z2,z3,z5,z77,z6]),(1,[z0,z2,z3,z35,z170,z6])],[(0,[z0,z240,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z375,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z376]),(0,[z0,z2,z3,z4,z5,z377,z6])],[(0,[z378,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z379,z6]),(1,[z0,z2,z3,z5,z6,z380]),(0,[z0,z2,z3,z4,z270,z5,z6]),(0,[z0,z48,z2,z3,z4,z5,z38])],[(0,[z381,z0,z2,z3,z4,z5,z6]),(1,[z0,z382,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z383]),(0,[z0,z2,z3,z4,z384,z5,z6]),(0,[z385,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z144])],[(0,[z0,z2,z3,z4,z5,z386,z6]),(0,[z0,z2,z3,z4,z5,z387,z6]),(0,[z0,z388,z2,z3,z4,z5,z6]),(0,[z0,z60,z2,z52,z3,z4,z6]),(1,[z0,z2,z3,z4,z6,z78])],[(0,[z389,z0,z2,z3,z4,z5,z6]),(0,[z183,z0,z3,z133,z4,z5,z6]),(0,[z0,z2,z3,z390,z4,z5,z6]),(0,[z0,z2,z3,z4,z391,z5,z6]),(0,[z0,z60,z3,z4,z392,z5,z6]),(0,[z8,z0,z2,z52,z3,z4,z6])]],
   [[(0,[z0,z2,z3,z4,z393,z5,z6]),(0,[z0,z352,z2,z3,z4,z5,z6]),(0,[z43,z0,z91,z2,z3,z4,z5]),(0,[z0,z155,z2,z3,z4,z392,z6]),(0,[z0,z2,z3,z4,z392,z5,z6]),(0,[z0,z60,z2,z173,z4,z5,z6]),(0,[z0,z394,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z395,z5,z6]),(0,[z0,z2,z3,z4,z5,z396,z6])],[(0,[z0,z2,z3,z397,z4,z5,z6]),(0,[z398,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z399,z4,z5,z6])],[(0,[z0,z2,z3,z400,z4,z5,z6]),(0,[z0,z2,z3,z4,z401,z5,z6])],[(0,[z0,z2,z3,z4,z402,z5,z6]),(0,[z0,z2,z3,z4,z5,z403,z6]),(0,[z0,z2,z70,z3,z5,z77,z6]),(0,[z8,z0,z2,z3,z5,z77,z6])],[(0,[z103,z0,z18,z3,z4,z5,z6]),(0,[z0,z404,z2,z3,z4,z5,z6]),(0,[z34,z8,z0,z2,z3,z4,z6]),(0,[z0,z405,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z406,z6]),(0,[z0,z2,z3,z4,z5,z407,z6])],[(0,[z0,z408,z2,z3,z4,z5,z6])],[(0,[z2,z40,z3,z106,z4,z5,z6]),(0,[z0,z409,z2,z3,z4,z5,z6]),(0,[z410,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z411,z6]),(0,[z0,z412,z2,z3,z4,z5,z6]),(0,[z413,z0,z2,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z28,z6,z46]),(0,[z0,z2,z3,z4,z414,z5,z6])],[(0,[z0,z415,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z416,z5,z6]),(0,[z0,z2,z3,z4,z5,z41,z6]),(0,[z0,z2,z3,z4,z5,z417,z6]),(0,[z0,z2,z3,z4,z5,z6,z418]),(1,[z0,z60,z3,z4,z392,z6]),(1,[z0,z2,z3,z4,z255,z6]),(0,[z0,z51,z2,z3,z4,z61,z6]),(0,[z0,z419,z2,z3,z4,z5,z6]),(0,[z0,z420,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z421,z6]),(0,[z0,z2,z3,z26,z4,z5,z6]),(0,[z0,z2,z3,z31,z65,z5,z6]),(0,[z0,z422,z2,z3,z4,z5,z6]),(0,[z0,z91,z2,z3,z4,z5,z28])],[(0,[z0,z2,z3,z4,z5,z6,z423]),(0,[z306,z0,z51,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z61,z6,z38])],[(0,[z0,z2,z3,z4,z424,z5,z6]),(0,[z0,z2,z3,z4,z425,z5,z6]),(0,[z0,z2,z426,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z427,z5,z6]),(0,[z0,z2,z3,z4,z5,z428,z6]),(1,[z0,z2,z70,z119,z5,z6])],[(0,[z0,z30,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z123,z4,z31,z6]),(0,[z0,z429,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z430,z6]),(0,[z431,z2,z3,z4,z5,z6,z57]),(0,[z0,z291,z2,z3,z4,z5,z6])],[(0,[z43,z0,z48,z2,z3,z4,z5]),(0,[z0,z2,z432,z3,z4,z5,z6]),(0,[z0,z2,z52,z3,z4,z61,z6]),(1,[z0,z2,z3,z86,z5,z77])],[(0,[z0,z2,z3,z433,z4,z5,z6]),(0,[z0,z419,z52,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z434,z6])],[(0,[z0,z2,z3,z4,z5,z435,z6]),(1,[z0,z2,z116,z4,z5,z117]),(0,[z0,z48,z2,z3,z4,z5,z79])],[(0,[z306,z0,z69,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z436,z5,z6]),(0,[z9,z0,z2,z3,z4,z44,z6]),(0,[z8,z0,z2,z3,z133,z5,z6]),(0,[z0,z437,z2,z3,z4,z5,z6]),(0,[z0,z438,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z439,z2,z3,z4,z5,z6]),(0,[z0,z45,z2,z440,z4,z5,z6]),(0,[z0,z163,z441,z3,z4,z5,z6]),(0,[z0,z227,z3,z35,z4,z5,z6]),(0,[z0,z48,z2,z3,z4,z61,z6])],[(0,[z0,z2,z40,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z442,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z443]),(1,[z0,z118,z3,z65,z5,z6]),(0,[z444,z0,z2,z3,z4,z5,z6]),(0,[z0,z177,z2,z3,z170,z5,z6]),(0,[z0,z2,z3,z4,z445,z5,z6])],[(0,[z105,z0,z2,z3,z4,z89,z6]),(0,[z0,z2,z3,z4,z5,z6,z446]),(1,[z47,z2,z3,z4,z5,z111]),(0,[z0,z3,z4,z392,z5,z180,z6]),(0,[z0,z2,z3,z4,z447,z5,z6])],[(0,[z183,z0,z2,z3,z261,z5,z6]),(0,[z0,z448,z2,z3,z4,z5,z6]),(0,[z0,z30,z2,z18,z3,z4,z5]),(0,[z306,z0,z2,z40,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z449]),(0,[z0,z2,z3,z4,z5,z117,z6])],[(0,[z0,z171,z40,z3,z4,z5,z6]),(0,[z0,z2,z397,z4,z31,z5,z6]),(0,[z0,z2,z3,z4,z44,z5,z6]),(0,[z0,z2,z450,z3,z4,z5,z6]),(0,[z0,z451,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z452,z4,z5,z6]),(0,[z0,z2,z3,z86,z4,z5,z144])],[(0,[z453,z0,z2,z3,z4,z5,z6]),(0,[z23,z2,z3,z4,z31,z5,z6]),(0,[z0,z3,z4,z172,z5,z161,z6]),(0,[z0,z2,z3,z4,z5,z454,z6])],[(0,[z455,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z271,z5,z6]),(0,[z47,z0,z2,z3,z4,z5,z127]),(0,[z0,z2,z3,z456,z4,z5,z6]),(0,[z0,z2,z457,z3,z4,z5,z6]),(0,[z0,z2,z3,z458,z4,z5,z6]),(1,[z0,z51,z2,z4,z269,z6]),(0,[z0,z51,z2,z4,z5,z269,z6]),(1,[z2,z3,z4,z5,z6,z132])],[(0,[z0,z2,z27,z4,z5,z6,z57]),(0,[z0,z2,z3,z4,z5,z28,z6])]],
   [[(0,[z0,z2,z27,z4,z289,z5,z6]),(0,[z8,z0,z155,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z6,z459]),(0,[z460,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z289,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z461])],[(1,[z0,z24,z3,z4,z5,z6]),(0,[z0,z2,z3,z133,z31,z5,z6]),(0,[z0,z2,z3,z133,z26,z5,z6]),(0,[z0,z2,z3,z4,z462,z5,z6]),(0,[z0,z2,z3,z35,z4,z170,z6])],[(0,[z0,z2,z3,z4,z463,z5,z6]),(0,[z0,z464,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z111,z6,z127]),(0,[z0,z2,z465,z3,z4,z5,z6]),(0,[z0,z466,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z467,z5,z6])],[(0,[z0,z2,z3,z468,z4,z5,z6]),(0,[z0,z2,z469,z3,z4,z5,z6]),(1,[z0,z2,z71,z4,z5,z6]),(0,[z0,z2,z71,z35,z4,z5,z6])],[(0,[z0,z470,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z471,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z472]),(0,[z0,z2,z3,z473,z4,z5,z6]),(0,[z0,z69,z474,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z475,z5,z6]),(0,[z0,z2,z70,z4,z289,z5,z6]),(0,[z0,z476,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z477,z4,z5,z6]),(0,[z264,z2,z3,z86,z4,z5,z6])],[(0,[z0,z51,z2,z3,z4,z161,z6]),(0,[z0,z2,z478,z3,z4,z5,z6]),(0,[z0,z2,z3,z479,z4,z5,z6]),(0,[z0,z155,z3,z4,z65,z5,z6]),(0,[z0,z480,z2,z3,z4,z5,z6])],[(0,[z183,z2,z18,z3,z4,z5,z6]),(0,[z0,z2,z481,z3,z4,z5,z6]),(0,[z0,z382,z3,z4,z5,z161,z6]),(0,[z0,z2,z3,z33,z4,z5,z6]),(0,[z0,z2,z3,z482,z4,z5,z6])]],
   [[(1,[z0,z2,z3,z4,z483,z5]),(0,[z43,z0,z45,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z213,z6]),(0,[z0,z245,z3,z86,z4,z5,z6])],[(0,[z43,z25,z2,z3,z4,z5,z6]),(0,[z43,z34,z2,z3,z4,z5,z6]),(0,[z43,z0,z2,z3,z4,z10,z6]),(0,[z0,z69,z159,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z484]),(0,[z0,z2,z3,z4,z485,z5,z6]),(0,[z0,z2,z3,z4,z5,z486,z6])],[(0,[z103,z0,z2,z3,z4,z5,z6]),(0,[z0,z487,z2,z3,z4,z5,z6]),(1,[z0,z419,z3,z4,z5,z6]),(1,[z2,z3,z488,z4,z5,z6])],[(0,[z0,z2,z3,z489,z4,z5,z6]),(0,[z0,z2,z52,z3,z4,z161,z6]),(0,[z0,z2,z3,z4,z490,z6,z57]),(0,[z0,z2,z3,z4,z170,z5,z6])],[(0,[z0,z2,z3,z491,z4,z5,z6]),(0,[z0,z60,z2,z3,z4,z392,z6]),(0,[z492,z0,z2,z3,z4,z5,z6])],[(0,[z493,z0,z2,z3,z4,z5,z6]),(0,[z494,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z495,z5,z6]),(0,[z0,z74,z3,z4,z5,z6,z127]),(0,[z0,z32,z2,z27,z4,z5,z6]),(0,[z0,z496,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z490,z6]),(0,[z0,z497,z2,z3,z4,z5,z6])],[(0,[z0,z498,z2,z3,z4,z5,z6]),(0,[z499,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z500,z3,z4,z5,z6]),(0,[z0,z2,z474,z3,z4,z5,z6]),(0,[z0,z163,z2,z3,z4,z5,z57])],[(0,[z0,z152,z104,z3,z4,z5,z6]),(0,[z306,z0,z2,z4,z289,z5,z6]),(0,[z0,z48,z2,z3,z4,z161,z6]),(0,[z0,z163,z51,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z501,z5,z6])]],
   [[(0,[z23,z0,z2,z3,z170,z5,z6]),(0,[z0,z2,z3,z502,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z503]),(0,[z0,z2,z3,z4,z5,z6,z504]),(0,[z0,z2,z3,z4,z5,z505,z6])],[(0,[z0,z2,z3,z4,z506,z5,z6]),(0,[z0,z45,z155,z3,z4,z5,z6])],[(0,[z0,z2,z3,z507,z4,z5,z6]),(1,[z0,z2,z3,z4,z10,z6]),(0,[z43,z0,z2,z3,z4,z5,z57]),(0,[z0,z2,z3,z508,z4,z5,z6]),(0,[z0,z509,z2,z3,z4,z5,z6]),(0,[z0,z510,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z511])],[(0,[z0,z512,z2,z3,z4,z5,z6]),(0,[z327,z2,z3,z4,z5,z6,z46]),(0,[z0,z2,z441,z3,z4,z5,z6])],[],[(0,[z0,z2,z3,z4,z513,z5,z6]),(0,[z43,z0,z2,z3,z4,z5,z117]),(0,[z0,z2,z514,z3,z4,z5,z6]),(1,[z0,z2,z197,z4,z5,z6])],[(0,[z183,z0,z104,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z515,z6]),(0,[z0,z2,z3,z4,z5,z5,z6]),(0,[z0,z2,z3,z35,z4,z5,z6])]],
   [[(0,[z103,z104,z2,z3,z4,z5,z6]),(0,[z0,z118,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z182]),(0,[z0,z2,z3,z516,z4,z5,z6]),(0,[z0,z2,z517,z3,z4,z5,z6]),(0,[z518,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z519]),(0,[z0,z520,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z521,z6]),(0,[z0,z2,z3,z4,z31,z5,z6]),(0,[z0,z2,z3,z4,z189,z5,z6]),(0,[z0,z2,z3,z4,z522,z5,z6]),(0,[z523,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z524,z4,z5,z6]),(1,[z0,z3,z4,z270,z5,z6])],[(0,[z0,z2,z3,z165,z33,z4,z6]),(0,[z0,z152,z64,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z525]),(0,[z0,z2,z3,z4,z5,z526,z6]),(0,[z0,z245,z2,z3,z4,z5,z6])],[(0,[z0,z129,z2,z3,z4,z120,z6]),(0,[z527,z0,z2,z3,z4,z5,z6]),(0,[z0,z56,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z72,z5,z6]),(0,[z0,z2,z3,z4,z528,z5,z6]),(1,[z0,z352,z2,z3,z4,z5]),(0,[z0,z51,z2,z3,z4,z44,z6]),(0,[z0,z2,z3,z4,z529,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z530]),(0,[z0,z2,z3,z4,z5,z531,z6]),(0,[z0,z155,z152,z3,z4,z5,z6]),(0,[z0,z532,z2,z3,z4,z5,z6])],[(1,[z105,z2,z40,z4,z5,z6]),(0,[z0,z2,z3,z4,z196,z5,z6]),(0,[z43,z0,z2,z3,z4,z533,z6]),(0,[z534,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z375,z4,z31,z5]),(1,[z0,z2,z173,z4,z5,z6]),(0,[z0,z2,z4,z120,z289,z5,z6]),(0,[z0,z535,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z536]),(0,[z0,z60,z2,z3,z537,z5,z6]),(0,[z538,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z539,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z540]),(0,[z0,z2,z3,z4,z5,z541,z6])]],
   [[(0,[z542,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z5,z6,z380,z57]),(0,[z0,z2,z3,z4,z5,z543,z6])],[(0,[z183,z0,z64,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z483,z5,z6]),(0,[z0,z2,z3,z4,z544,z5,z6]),(0,[z43,z0,z2,z3,z4,z5,z111]),(0,[z0,z2,z3,z4,z5,z545,z6]),(0,[z0,z546,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z547,z6])],[(0,[z0,z2,z116,z3,z4,z5,z57])],[(0,[z0,z548,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z89,z6]),(0,[z0,z2,z3,z4,z5,z549,z6]),(0,[z0,z3,z33,z4,z392,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z550]),(0,[z0,z551,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z552,z6]),(0,[z0,z2,z553,z3,z4,z5,z6]),(0,[z0,z554,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z555,z6]),(0,[z9,z0,z2,z3,z4,z161,z6]),(0,[z0,z3,z4,z65,z392,z5,z6]),(0,[z0,z2,z3,z4,z5,z556,z6])],[(1,[z0,z152,z3,z133,z5,z6]),(1,[z0,z2,z440,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z182,z46]),(0,[z2,z3,z4,z5,z6,z21,z57]),(0,[z0,z2,z116,z3,z4,z5,z117]),(0,[z8,z0,z2,z3,z4,z6,z38])],[(0,[z0,z3,z489,z4,z31,z5,z6]),(1,[z0,z2,z3,z4,z533,z6]),(0,[z0,z45,z2,z3,z4,z5,z28]),(0,[z0,z2,z3,z557,z4,z5,z6]),(0,[z0,z558,z2,z3,z4,z5,z6]),(0,[z0,z2,z559,z3,z4,z5,z6])],[(0,[z0,z2,z560,z3,z4,z5,z6]),(0,[z0,z2,z561,z3,z4,z5,z6]),(0,[z0,z2,z3,z562,z4,z5,z6]),(0,[z563,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z4,z5,z6,z237])]],
   [[(0,[z0,z2,z3,z4,z564,z5,z6]),(0,[z47,z0,z2,z3,z4,z61,z5]),(0,[z0,z2,z565,z3,z4,z5,z6]),(1,[z2,z3,z4,z5,z6,z21])],[(0,[z0,z2,z3,z106,z4,z5,z6]),(0,[z23,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z566,z5,z6]),(0,[z0,z2,z3,z4,z567,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z568])],[(0,[z0,z569,z2,z3,z4,z5,z6]),(0,[z0,z60,z2,z3,z4,z180,z6]),(1,[z327,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z570,z6])],[(0,[z0,z2,z571,z3,z4,z5,z6]),(0,[z572,z0,z2,z3,z4,z5,z6]),(0,[z0,z573,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z65,z5,z6]),(0,[z0,z2,z3,z4,z574,z5,z6]),(0,[z0,z51,z2,z3,z4,z269,z6]),(0,[z575,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z5,z6,z181,z38])],[(0,[z0,z2,z3,z4,z5,z6,z576]),(0,[z0,z577,z2,z3,z4,z5,z6]),(0,[z0,z163,z2,z4,z5,z6,z57]),(0,[z8,z0,z2,z3,z4,z76,z6]),(0,[z0,z199,z2,z3,z4,z5,z6])],[(0,[z578,z0,z2,z3,z4,z5,z6]),(0,[z0,z163,z2,z4,z289,z5,z6]),(0,[z0,z2,z3,z4,z5,z579,z6]),(0,[z0,z2,z3,z4,z233,z5,z6])],[(0,[z0,z2,z3,z4,z5,z580,z6]),(0,[z0,z240,z3,z4,z31,z5,z6]),(0,[z0,z2,z3,z4,z581,z5,z6]),(0,[z0,z2,z3,z582,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z127]),(0,[z583,z0,z2,z3,z4,z5,z6])],[(0,[z25,z0,z2,z3,z26,z5,z6]),(0,[z584,z0,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z64,z3,z4,z392,z5,z6]),(0,[z585,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z52,z3,z4,z269,z6]),(0,[z0,z2,z3,z4,z5,z586,z6])],[(0,[z0,z2,z3,z4,z587,z5,z6]),(0,[z0,z2,z3,z4,z588,z5,z6]),(0,[z0,z2,z3,z589,z4,z5,z6]),(1,[z0,z129,z2,z3,z4,z6]),(1,[z0,z138,z3,z4,z5,z6]),(0,[z0,z147,z2,z3,z4,z5,z6])],[(0,[z0,z590,z2,z3,z4,z5,z6]),(0,[z47,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z591,z4,z5,z6]),(0,[z0,z2,z592,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z593,z6])],[(0,[z0,z2,z594,z3,z4,z5,z6]),(0,[z25,z8,z0,z2,z3,z5,z6]),(0,[z0,z45,z3,z4,z65,z5,z6]),(0,[z0,z45,z3,z4,z392,z5,z6])],[(0,[z25,z2,z3,z4,z5,z111,z6]),(0,[z0,z2,z3,z4,z595,z5,z6]),(0,[z596,z0,z2,z3,z4,z5,z6])],[(1,[z0,z17,z2,z3,z4,z5]),(0,[z0,z2,z597,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z5,z41]),(0,[z0,z2,z3,z4,z5,z598,z6]),(0,[z0,z2,z3,z599,z4,z5,z6]),(0,[z0,z152,z3,z4,z392,z5,z6]),(0,[z8,z0,z48,z2,z3,z4,z6])],[(0,[z306,z2,z3,z106,z4,z5,z6]),(0,[z0,z2,z600,z3,z4,z5,z6]),(0,[z105,z0,z51,z2,z4,z5,z6]),(0,[z0,z2,z601,z3,z4,z5,z6]),(0,[z0,z602,z2,z3,z4,z5,z6])],[(0,[z306,z0,z2,z106,z4,z5,z6]),(0,[z0,z2,z3,z133,z170,z5,z6])]],
   [[(0,[z603,z0,z2,z3,z4,z5,z6]),(0,[z0,z230,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z604]),(0,[z0,z2,z3,z4,z5,z605,z6]),(0,[z431,z0,z2,z3,z4,z5,z6])],[(1,[z0,z2,z3,z200,z5,z6]),(0,[z0,z2,z606,z3,z4,z5,z6]),(0,[z0,z2,z3,z165,z4,z5,z6]),(0,[z0,z45,z2,z400,z4,z5,z6]),(0,[z0,z177,z69,z2,z3,z5,z6]),(1,[z0,z2,z3,z373,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z181])],[(0,[z0,z2,z3,z4,z533,z5,z6]),(0,[z0,z2,z3,z4,z5,z607,z6]),(0,[z0,z45,z91,z3,z4,z5,z6])],[(0,[z0,z3,z4,z65,z5,z28,z6]),(0,[z0,z51,z2,z3,z4,z79,z6]),(0,[z0,z608,z2,z3,z4,z5,z6]),(0,[z0,z177,z2,z3,z4,z5,z77])],[(0,[z183,z0,z3,z4,z392,z5,z6]),(0,[z105,z0,z69,z2,z4,z5,z6]),(0,[z0,z2,z609,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z610,z6]),(1,[z183,z18,z3,z4,z5,z6]),(1,[z0,z3,z4,z5,z213,z6]),(0,[z0,z2,z3,z4,z5,z611,z6]),(0,[z612,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z78])],[(0,[z613,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z614,z6]),(0,[z0,z2,z3,z4,z5,z615,z6]),(1,[z431,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z616,z6]),(0,[z617,z0,z2,z3,z4,z5,z6])],[(0,[z0,z618,z2,z3,z4,z5,z6]),(0,[z34,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z619,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z620,z6]),(0,[z621,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z189,z65,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z6,z622]),(0,[z105,z0,z2,z40,z4,z5,z6]),(1,[z0,z3,z489,z4,z5,z6]),(0,[z0,z2,z3,z623,z4,z5,z6]),(0,[z0,z2,z3,z119,z170,z5,z6]),(0,[z0,z2,z52,z3,z4,z79,z6]),(0,[z0,z3,z4,z5,z228,z6,z38])],[(0,[z103,z0,z104,z3,z4,z5,z6]),(0,[z0,z2,z624,z3,z4,z5,z6]),(0,[z0,z625,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z120,z5,z6]),(1,[z0,z163,z2,z4,z5,z57])],[(0,[z0,z230,z2,z4,z5,z161,z6]),(0,[z0,z626,z2,z3,z4,z5,z6]),(0,[z0,z3,z4,z392,z5,z28,z6]),(0,[z0,z2,z3,z4,z5,z627,z6])],[(0,[z0,z2,z3,z4,z5,z6,z215]),(0,[z0,z2,z3,z4,z5,z6,z628]),(1,[z0,z474,z3,z4,z5,z6]),(0,[z0,z51,z2,z4,z5,z117,z6]),(0,[z0,z629,z2,z3,z4,z5,z6]),(0,[z630,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z3,z4,z5,z6]),(0,[z0,z382,z2,z3,z4,z5,z6]),(0,[z0,z631,z2,z3,z4,z5,z6]),(0,[z0,z51,z155,z2,z3,z4,z6]),(0,[z0,z48,z2,z3,z4,z79,z6])],[(0,[z0,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z632,z4,z5,z6]),(0,[z0,z2,z3,z633,z4,z5,z6]),(0,[z634,z0,z2,z3,z4,z5,z6]),(0,[z0,z635,z2,z3,z4,z5,z6]),(1,[z0,z56,z2,z3,z5,z6])],[(0,[z105,z306,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z636,z6]),(0,[z0,z2,z3,z4,z5,z637,z6]),(0,[z0,z2,z3,z4,z5,z6,z638])],[(0,[z639,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z640,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z641,z6]),(0,[z0,z2,z3,z4,z5,z6,z642]),(0,[z643,z0,z2,z3,z4,z5,z6]),(0,[z0,z644,z2,z3,z4,z5,z6])]],
   [[(0,[z645,z0,z2,z3,z4,z5,z6]),(0,[z0,z60,z2,z3,z113,z5,z6]),(1,[z0,z441,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z380]),(0,[z0,z2,z3,z4,z110,z5,z6])],[(0,[z0,z2,z3,z646,z4,z5,z6]),(0,[z0,z2,z647,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z648,z5,z6]),(0,[z0,z155,z2,z3,z4,z180,z6]),(0,[z0,z2,z3,z4,z5,z6,z115]),(0,[z0,z649,z2,z3,z4,z5,z6])],[],[(0,[z0,z2,z3,z4,z5,z650,z6]),(0,[z0,z2,z3,z123,z4,z5,z6]),(0,[z0,z651,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z652,z6]),(0,[z2,z3,z4,z5,z6,z132,z38])],[(0,[z103,z0,z64,z3,z4,z5,z6]),(0,[z43,z0,z2,z3,z86,z4,z5]),(0,[z0,z152,z3,z4,z5,z28,z6]),(0,[z0,z653,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z654,z6]),(0,[z0,z2,z3,z488,z4,z5,z6])],[(1,[z0,z2,z3,z375,z4,z5]),(0,[z0,z2,z3,z65,z170,z5,z6]),(0,[z0,z2,z52,z3,z373,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z655])],[(0,[z0,z2,z3,z537,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z656,z6]),(0,[z0,z2,z52,z4,z289,z5,z6]),(0,[z2,z3,z86,z488,z4,z5,z6])],[(0,[z0,z51,z2,z33,z4,z5,z6]),(0,[z8,z0,z2,z3,z65,z5,z6]),(0,[z0,z75,z2,z3,z4,z5,z6]),(0,[z0,z2,z440,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z657,z6]),(0,[z0,z2,z3,z4,z658,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z6,z659]),(0,[z0,z660,z2,z3,z4,z5,z6]),(0,[z34,z9,z2,z3,z4,z5,z6]),(1,[z0,z558,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z661])],[(0,[z0,z2,z662,z3,z4,z5,z6]),(0,[z663,z0,z2,z3,z4,z31,z6])],[(0,[z43,z183,z2,z3,z4,z5,z6]),(0,[z306,z0,z2,z3,z4,z5,z6]),(0,[z0,z664,z2,z3,z4,z5,z6]),(0,[z47,z0,z177,z2,z3,z4,z5]),(0,[z0,z263,z2,z3,z33,z4,z6]),(0,[z0,z665,z2,z3,z4,z5,z6]),(0,[z0,z2,z666,z3,z4,z5,z6])],[(0,[z0,z104,z2,z3,z4,z5,z6]),(0,[z183,z2,z3,z4,z5,z111,z6]),(0,[z183,z0,z3,z4,z5,z28,z6]),(0,[z667,z0,z2,z3,z4,z5,z6]),(0,[z0,z62,z2,z4,z31,z5,z6]),(0,[z0,z2,z3,z4,z5,z668,z6]),(0,[z0,z2,z3,z4,z5,z669,z6])],[(0,[z183,z0,z118,z3,z4,z5,z6]),(1,[z306,z2,z106,z4,z5,z6]),(0,[z105,z0,z2,z4,z289,z5,z6]),(0,[z0,z152,z3,z33,z4,z5,z6])],[(0,[z670,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z537,z5,z6]),(0,[z671,z0,z2,z3,z4,z5,z6]),(0,[z0,z52,z3,z169,z4,z5,z6]),(0,[z0,z177,z2,z3,z4,z5,z6]),(0,[z0,z2,z672,z3,z4,z5,z6]),(0,[z0,z2,z3,z673,z4,z5,z6])],[(0,[z0,z674,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z483,z5,z161]),(0,[z0,z155,z60,z3,z4,z5,z6]),(0,[z0,z675,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z676,z6]),(0,[z0,z2,z3,z4,z5,z6,z677])],[(0,[z0,z2,z3,z4,z61,z5,z6])]],
   [[(0,[z678,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z679,z4,z5,z6]),(0,[z0,z2,z3,z169,z4,z5,z6]),(0,[z0,z558,z3,z4,z5,z6,z57])],[(0,[z0,z680,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z172,z5,z6]),(0,[z0,z2,z4,z196,z5,z161,z6]),(0,[z0,z2,z3,z681,z4,z5,z6]),(0,[z682,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z119,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z683])],[(0,[z0,z2,z3,z4,z684,z5,z6])],[(0,[z183,z0,z3,z33,z4,z5,z6]),(0,[z685,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z686,z4,z5,z6]),(0,[z0,z2,z3,z4,z687,z5,z6]),(0,[z0,z2,z688,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z689]),(0,[z0,z69,z2,z3,z120,z5,z6])],[(0,[z183,z0,z155,z3,z4,z5,z6]),(0,[z0,z91,z2,z3,z4,z5,z6])],[(0,[z0,z2,z27,z116,z4,z5,z6]),(0,[z0,z2,z119,z4,z120,z5,z6])],[(0,[z0,z32,z64,z3,z4,z5,z6]),(0,[z690,z0,z2,z3,z4,z5,z6])]],
   [[(0,[z691,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z692,z6]),(0,[z0,z32,z2,z3,z4,z5,z6]),(0,[z8,z0,z51,z2,z3,z4,z6]),(0,[z0,z177,z2,z3,z86,z5,z6]),(0,[z0,z291,z2,z3,z4,z77,z6])],[(1,[z663,z0,z2,z3,z4,z6]),(0,[z9,z2,z3,z4,z44,z5,z6]),(0,[z0,z693,z2,z3,z4,z5,z6]),(0,[z694,z0,z2,z3,z4,z5,z6])],[(0,[z104,z2,z18,z3,z4,z5,z6]),(0,[z0,z17,z2,z3,z4,z5,z6]),(0,[z0,z695,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z6]),(0,[z0,z2,z3,z4,z696,z5,z6])],[(0,[z183,z0,z45,z3,z4,z5,z6]),(0,[z47,z0,z91,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z6,z697])],[(0,[z0,z2,z3,z4,z698,z5,z6]),(0,[z699,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z700,z5,z6])],[(1,[z0,z2,z397,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z701,z6]),(0,[z0,z2,z70,z3,z120,z5,z6]),(0,[z8,z0,z2,z3,z120,z5,z6]),(0,[z0,z2,z3,z4,z490,z5,z6])],[(0,[z43,z306,z2,z3,z4,z5,z6]),(0,[z663,z0,z2,z3,z4,z5,z6]),(0,[z702,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z703,z6]),(0,[z0,z3,z33,z4,z65,z5,z6]),(0,[z0,z704,z2,z3,z4,z5,z6]),(0,[z0,z155,z2,z3,z4,z5,z6]),(1,[z0,z2,z400,z4,z5,z6]),(0,[z0,z288,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z705,z4,z5,z6]),(0,[z103,z0,z3,z4,z392,z5,z6]),(0,[z306,z0,z2,z119,z4,z5,z6]),(0,[z0,z2,z3,z4,z4,z5,z6]),(0,[z0,z2,z3,z706,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z2,z4,z5,z707,z6]),(0,[z0,z171,z3,z4,z5,z215]),(0,[z0,z51,z2,z197,z4,z6]),(0,[z0,z60,z3,z537,z392,z6]),(0,[z0,z163,z2,z4,z5,z57])],[(0,[z183,z30,z18,z3,z4,z5]),(0,[z23,z2,z3,z123,z31,z6]),(0,[z43,z2,z3,z4,z533,z127]),(0,[z0,z2,z3,z708,z5,z6]),(0,[z0,z2,z709,z400,z4,z6]),(0,[z0,z69,z129,z2,z120,z6]),(0,[z0,z3,z5,z6,z115,z380])],[(0,[z306,z2,z686,z4,z5,z6]),(0,[z0,z710,z2,z3,z4,z6]),(0,[z0,z711,z3,z4,z5,z6]),(0,[z0,z2,z3,z712,z5,z6]),(1,[z43,z74,z3,z4,z5]),(0,[z0,z474,z3,z4,z5,z6]),(0,[z0,z147,z2,z3,z5,z6])],[(0,[z0,z2,z3,z713,z5,z6]),(0,[z691,z0,z45,z3,z4,z5]),(0,[z0,z3,z172,z200,z5,z6]),(0,[z0,z2,z714,z4,z5,z6]),(0,[z0,z2,z35,z233,z170,z6])],[(0,[z0,z2,z3,z4,z5,z715]),(0,[z0,z716,z2,z4,z5,z6]),(0,[z717,z2,z3,z4,z5,z6]),(0,[z0,z3,z4,z718,z5,z6]),(0,[z37,z3,z4,z5,z228,z6])],[(0,[z0,z2,z3,z719,z5,z6]),(0,[z183,z17,z3,z4,z5,z6]),(0,[z0,z2,z3,z720,z5,z6])],[(0,[z0,z51,z2,z3,z4,z483]),(0,[z0,z159,z3,z4,z5,z6]),(0,[z0,z51,z2,z4,z627,z6]),(0,[z2,z3,z4,z61,z132,z38])],[(0,[z0,z721,z3,z4,z5,z6]),(0,[z0,z441,z3,z4,z5,z6]),(0,[z431,z2,z3,z4,z490,z6])]],
   [[(0,[z0,z2,z3,z722,z4,z6]),(0,[z240,z3,z4,z5,z111,z6]),(0,[z0,z723,z2,z4,z10,z6]),(0,[z0,z724,z2,z3,z4,z6]),(0,[z725,z0,z2,z3,z5,z6])],[(0,[z105,z40,z238,z4,z5,z6]),(0,[z43,z48,z2,z3,z4,z44]),(0,[z0,z64,z100,z4,z5,z6])],[(0,[z0,z51,z2,z4,z637,z6]),(0,[z0,z51,z2,z4,z255,z6]),(0,[z0,z163,z2,z4,z490,z57]),(0,[z0,z3,z726,z4,z5,z6])],[(0,[z0,z69,z2,z179,z5,z6]),(1,[z2,z3,z727,z5,z6]),(0,[z0,z2,z4,z255,z233,z6]),(0,[z0,z2,z3,z4,z728,z6]),(0,[z0,z227,z4,z233,z5,z6]),(0,[z0,z2,z729,z4,z5,z6])],[(0,[z0,z2,z3,z730,z4,z6]),(0,[z0,z2,z3,z375,z4,z5]),(0,[z663,z0,z2,z3,z65,z6]),(0,[z0,z2,z3,z35,z442,z6]),(0,[z0,z152,z3,z12,z5,z6]),(0,[z0,z155,z3,z4,z110,z6])],[(0,[z0,z152,z3,z623,z5,z6])],[(0,[z105,z2,z40,z4,z5,z41]),(0,[z0,z56,z2,z3,z490,z6])],[(0,[z0,z3,z4,z731,z5,z6]),(0,[z0,z558,z3,z4,z5,z6]),(0,[z0,z155,z197,z4,z5,z6])]],
   [[(0,[z0,z3,z4,z5,z6,z732]),(0,[z43,z2,z3,z4,z5,z586]),(0,[z0,z64,z609,z4,z5,z6]),(0,[z0,z2,z3,z4,z189,z6]),(1,[z0,z2,z4,z733,z6]),(0,[z0,z2,z116,z4,z5,z734]),(0,[z0,z2,z735,z4,z5,z6])],[(0,[z0,z2,z3,z736,z5,z6]),(0,[z0,z737,z33,z4,z5,z6])],[(0,[z43,z145,z2,z3,z4,z5]),(0,[z0,z738,z3,z4,z5,z6]),(0,[z43,z0,z558,z3,z4,z5]),(0,[z0,z739,z3,z4,z5,z6]),(0,[z0,z177,z2,z3,z5,z144]),(0,[z0,z147,z138,z3,z5,z6])],[(0,[z0,z740,z3,z4,z5,z6]),(0,[z0,z741,z3,z4,z5,z6]),(0,[z742,z0,z2,z3,z4,z6]),(0,[z0,z3,z86,z270,z5,z77])],[(0,[z0,z743,z3,z4,z5,z6]),(0,[z8,z0,z2,z3,z6,z181])],[(0,[z0,z2,z3,z730,z72,z6]),(0,[z0,z2,z4,z196,z5,z6]),(0,[z0,z3,z238,z4,z5,z41]),(0,[z23,z185,z2,z3,z31,z5]),(0,[z0,z744,z3,z4,z5,z6]),(0,[z745,z2,z3,z4,z5,z6]),(0,[z746,z2,z3,z4,z5,z6]),(0,[z747,z2,z3,z4,z5,z6])],[(0,[z0,z4,z172,z196,z5,z6]),(0,[z0,z748,z3,z4,z5,z6]),(0,[z0,z3,z4,z749,z5,z6])],[(0,[z0,z750,z3,z4,z5,z6]),(0,[z0,z751,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z752,z6])]],
   [[(0,[z2,z3,z4,z5,z753,z6]),(0,[z43,z3,z4,z5,z213,z127]),(0,[z0,z60,z2,z71,z4,z6]),(0,[z754,z2,z3,z4,z5,z6])],[(0,[z0,z755,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z756,z6]),(0,[z0,z230,z382,z4,z5,z6]),(0,[z0,z2,z757,z4,z5,z6]),(0,[z0,z2,z3,z4,z758,z6]),(0,[z0,z2,z3,z35,z113,z6]),(0,[z0,z558,z3,z4,z490,z6])],[(0,[z0,z759,z2,z4,z5,z6]),(0,[z327,z91,z2,z3,z4,z5]),(0,[z327,z3,z4,z5,z28,z6]),(0,[z0,z2,z3,z255,z170,z6]),(0,[z0,z760,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z761,z38])],[(0,[z0,z2,z52,z4,z233,z6])],[(0,[z0,z2,z119,z416,z5,z6]),(0,[z0,z2,z3,z4,z762,z6]),(0,[z0,z2,z3,z189,z170,z6]),(0,[z0,z3,z4,z189,z110,z6])],[(0,[z0,z2,z3,z4,z5,z215]),(0,[z0,z2,z3,z763,z5,z6]),(0,[z0,z2,z3,z4,z764,z5]),(0,[z264,z245,z3,z4,z5,z6])],[(0,[z0,z765,z2,z4,z5,z6]),(0,[z104,z3,z4,z5,z6,z530]),(0,[z0,z3,z4,z5,z6,z766]),(0,[z381,z8,z0,z2,z3,z6]),(0,[z767,z2,z3,z4,z5,z6]),(0,[z0,z169,z4,z289,z5,z6])],[(0,[z0,z2,z3,z4,z768,z6]),(0,[z2,z3,z4,z5,z6,z769])]],
   [[(0,[z0,z17,z152,z3,z4,z5]),(0,[z0,z608,z27,z4,z5,z6]),(0,[z0,z770,z2,z3,z5,z6]),(0,[z0,z771,z3,z4,z5,z6])],[(0,[z772,z0,z2,z3,z4,z6]),(0,[z0,z3,z4,z773,z5,z6]),(0,[z8,z0,z155,z3,z65,z6]),(0,[z8,z0,z2,z3,z255,z6]),(0,[z774,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z775]),(0,[z327,z3,z33,z4,z5,z6]),(0,[z0,z227,z3,z4,z5,z6]),(0,[z0,z163,z288,z4,z5,z57]),(0,[z37,z2,z3,z4,z61,z5])],[(0,[z0,z1,z3,z65,z5,z6]),(0,[z0,z230,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z776,z6]),(0,[z0,z2,z3,z4,z777,z6]),(0,[z663,z0,z2,z397,z4,z6]),(0,[z34,z2,z3,z4,z10,z6]),(0,[z0,z63,z2,z196,z5,z6]),(0,[z0,z2,z3,z778,z5,z6]),(0,[z0,z779,z2,z4,z5,z6]),(0,[z0,z780,z2,z3,z4,z6])],[(0,[z103,z3,z236,z4,z5,z6]),(0,[z0,z2,z397,z4,z5,z6]),(0,[z47,z0,z245,z3,z4,z5]),(0,[z0,z50,z27,z4,z5,z6]),(0,[z0,z3,z65,z588,z5,z6]),(0,[z0,z118,z3,z781,z5,z6]),(0,[z0,z3,z4,z255,z718,z6]),(0,[z0,z2,z4,z5,z733,z6])],[(0,[z0,z230,z352,z2,z4,z5]),(0,[z782,z2,z3,z4,z5,z6]),(0,[z0,z51,z441,z4,z5,z6])],[(0,[z0,z2,z197,z537,z5,z6]),(0,[z37,z48,z2,z3,z4,z5])],[(0,[z0,z2,z4,z5,z6,z783]),(0,[z0,z60,z3,z169,z4,z6])]],
   [[(0,[z0,z104,z3,z72,z5,z6]),(0,[z0,z240,z3,z4,z5,z6]),(0,[z0,z230,z2,z4,z483,z5]),(0,[z2,z3,z4,z5,z6,z784])],[(0,[z0,z3,z72,z392,z5,z6]),(0,[z0,z2,z3,z785,z5,z6]),(0,[z0,z2,z3,z4,z5,z786]),(0,[z0,z245,z3,z4,z5,z6]),(0,[z8,z0,z2,z173,z4,z6]),(0,[z0,z60,z3,z113,z392,z6]),(0,[z0,z3,z4,z5,z28,z356]),(0,[z0,z71,z4,z110,z5,z6]),(0,[z0,z2,z787,z3,z4,z6]),(1,[z0,z2,z3,z5,z788])],[(0,[z772,z0,z2,z3,z72,z6]),(0,[z0,z2,z3,z4,z789,z6]),(0,[z790,z2,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z28,z791])],[(0,[z0,z30,z2,z3,z4,z5]),(0,[z792,z0,z2,z3,z5,z6]),(0,[z663,z0,z240,z3,z4,z6]),(0,[z0,z32,z33,z4,z5,z6]),(0,[z0,z64,z27,z4,z5,z6]),(0,[z0,z2,z3,z5,z6,z793])],[(0,[z37,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z794,z5,z6]),(0,[z2,z3,z795,z4,z5,z6]),(0,[z0,z3,z4,z5,z6,z796])],[(0,[z2,z40,z4,z5,z6,z449]),(0,[z62,z2,z4,z5,z111,z6]),(0,[z34,z382,z3,z4,z161,z6]),(0,[z0,z45,z3,z4,z5,z46])],[(0,[z34,z0,z63,z2,z3,z6]),(0,[z0,z63,z48,z2,z3,z6]),(0,[z0,z45,z426,z3,z4,z5]),(0,[z0,z797,z3,z4,z5,z6]),(0,[z0,z51,z169,z4,z5,z6]),(0,[z0,z147,z199,z2,z5,z6])],[(0,[z0,z798,z3,z4,z5,z6]),(0,[z105,z2,z130,z4,z5,z6]),(0,[z0,z2,z173,z537,z5,z6]),(0,[z0,z2,z3,z4,z799,z6]),(0,[z0,z2,z3,z4,z5,z761])]],
   [[(0,[z103,z0,z17,z3,z4,z5]),(0,[z0,z2,z3,z4,z800,z6]),(0,[z0,z24,z3,z26,z5,z6]),(0,[z0,z2,z4,z5,z6,z801]),(0,[z0,z2,z802,z4,z5,z6]),(0,[z0,z2,z3,z255,z373,z6])],[(0,[z0,z33,z4,z5,z6,z11]),(0,[z0,z2,z3,z146,z5,z6]),(0,[z0,z2,z4,z803,z5,z6]),(0,[z0,z2,z3,z4,z61,z38])],[(0,[z0,z2,z3,z4,z804,z6]),(0,[z2,z3,z727,z4,z5,z6]),(0,[z0,z2,z3,z4,z805,z6]),(0,[z0,z806,z2,z3,z4,z6]),(0,[z0,z2,z373,z289,z5,z6])],[(0,[z0,z64,z3,z72,z5,z6]),(0,[z0,z2,z3,z807,z4,z5]),(0,[z0,z2,z3,z86,z529,z5]),(0,[z0,z808,z2,z3,z4,z5]),(0,[z0,z809,z3,z4,z5,z6]),(0,[z0,z810,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z108,z38])],[(0,[z0,z74,z3,z4,z5,z6]),(1,[z183,z17,z3,z4,z5]),(0,[z0,z2,z3,z4,z811,z6]),(0,[z0,z2,z4,z5,z812,z6])],[(1,[z2,z813,z4,z5,z6]),(0,[z0,z2,z3,z165,z814,z6])],[(0,[z306,z2,z813,z4,z5,z6]),(0,[z0,z324,z3,z133,z5,z6]),(0,[z0,z439,z33,z4,z5,z6]),(0,[z0,z2,z27,z4,z490,z6]),(0,[z0,z2,z3,z4,z815,z6]),(0,[z8,z0,z2,z233,z5,z6])],[(0,[z0,z816,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z817,z6]),(0,[z2,z3,z5,z6,z181,z132])]],
   [[(0,[z0,z2,z4,z5,z6,z818]),(0,[z0,z819,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z734]),(0,[z0,z3,z4,z820,z6,z78])],[(0,[z0,z75,z64,z3,z4,z6]),(0,[z0,z69,z2,z311,z5,z6]),(0,[z0,z821,z3,z4,z5,z6])],[(0,[z0,z822,z2,z3,z5,z6])],[(0,[z103,z104,z3,z4,z5,z6]),(0,[z2,z3,z4,z483,z44,z5]),(0,[z37,z2,z3,z4,z10,z6]),(0,[z0,z2,z557,z120,z5,z6]),(0,[z0,z2,z3,z4,z823,z5]),(0,[z0,z291,z2,z3,z4,z6]),(0,[z0,z177,z2,z3,z5,z788])],[(0,[z2,z3,z4,z5,z6,z824]),(0,[z0,z2,z3,z4,z825,z6]),(0,[z826,z2,z3,z4,z5,z6])],[(0,[z103,z0,z400,z4,z5,z6]),(0,[z0,z62,z240,z4,z5,z6]),(0,[z0,z3,z4,z5,z6,z115])],[(0,[z0,z51,z2,z4,z89,z6]),(0,[z0,z3,z238,z4,z5,z215]),(0,[z0,z2,z4,z5,z827,z6]),(0,[z0,z32,z165,z33,z4,z6]),(0,[z2,z3,z4,z5,z6,z828])],[(0,[z0,z64,z219,z4,z5,z6]),(0,[z2,z3,z4,z5,z111,z423]),(0,[z0,z2,z829,z4,z5,z6]),(0,[z0,z2,z830,z4,z5,z6]),(0,[z0,z2,z3,z123,z4,z6]),(0,[z0,z831,z3,z4,z5,z6]),(0,[z431,z56,z2,z3,z5,z6]),(0,[z558,z3,z4,z5,z6,z21])]],
   [[(0,[z2,z3,z72,z5,z111,z6]),(0,[z0,z3,z72,z5,z28,z6]),(0,[z0,z2,z3,z4,z5,z832]),(0,[z0,z2,z3,z4,z5,z833]),(0,[z0,z2,z4,z834,z5,z6]),(0,[z0,z3,z4,z835,z10,z6]),(0,[z0,z400,z4,z392,z5,z6]),(0,[z0,z836,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z837,z6])],[(0,[z0,z3,z133,z698,z5,z6]),(0,[z0,z2,z4,z490,z117,z6]),(0,[z0,z147,z3,z5,z228,z6])],[(0,[z23,z2,z3,z31,z5,z6]),(0,[z0,z2,z4,z483,z196,z5]),(0,[z0,z838,z3,z4,z5,z6]),(0,[z47,z2,z3,z4,z5,z839]),(0,[z840,z2,z3,z4,z5,z6]),(0,[z0,z841,z2,z3,z4,z6]),(0,[z0,z2,z4,z255,z289,z6]),(0,[z2,z3,z4,z5,z6,z842]),(0,[z0,z419,z3,z373,z5,z6])],[(0,[z0,z2,z3,z4,z843,z6]),(0,[z0,z844,z3,z4,z5,z6])],[(0,[z2,z3,z375,z4,z5,z111]),(0,[z0,z2,z52,z197,z4,z6]),(0,[z0,z227,z3,z35,z170,z6]),(0,[z0,z2,z845,z4,z5,z6]),(0,[z0,z846,z3,z4,z5,z6]),(0,[z37,z199,z2,z4,z5,z6])],[(0,[z0,z2,z3,z4,z847,z6]),(0,[z0,z3,z848,z4,z5,z6]),(0,[z0,z2,z3,z849,z5,z6]),(0,[z0,z2,z3,z4,z6,z850]),(0,[z2,z3,z4,z44,z10,z6]),(0,[z0,z3,z4,z160,z6,z115])],[(0,[z183,z0,z17,z3,z4,z5]),(0,[z663,z0,z3,z489,z4,z6]),(0,[z0,z2,z3,z4,z753,z6]),(0,[z43,z2,z3,z488,z4,z5]),(0,[z0,z851,z3,z4,z5,z6]),(0,[z0,z2,z3,z5,z6,z852]),(0,[z0,z199,z2,z4,z79,z6])],[(0,[z25,z2,z3,z5,z543,z6]),(0,[z0,z3,z4,z5,z28,z443]),(0,[z8,z0,z419,z3,z4,z6]),(0,[z0,z2,z52,z146,z289,z6]),(0,[z0,z853,z3,z4,z5,z6]),(0,[z0,z854,z3,z4,z5,z6]),(0,[z0,z48,z2,z3,z4,z79])]],
   [[(0,[z0,z2,z606,z4,z5,z117]),(0,[z855,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z5,z77,z788])],[(0,[z0,z3,z489,z375,z4,z5]),(0,[z0,z75,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z160,z6]),(0,[z0,z2,z3,z170,z6,z78]),(0,[z0,z199,z2,z4,z61,z38])],[(0,[z0,z856,z3,z4,z5,z6]),(0,[z0,z51,z382,z3,z4,z6]),(0,[z0,z2,z52,z3,z4,z483]),(0,[z0,z91,z478,z3,z4,z5]),(0,[z0,z3,z781,z65,z5,z6]),(0,[z0,z857,z2,z3,z4,z5]),(0,[z0,z163,z441,z4,z5,z57]),(0,[z431,z558,z3,z4,z5,z6]),(0,[z0,z858,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z859]),(0,[z2,z3,z26,z727,z5,z6]),(0,[z34,z2,z3,z4,z161,z6]),(0,[z0,z2,z3,z165,z4,z6]),(0,[z0,z2,z93,z120,z5,z6]),(0,[z860,z0,z2,z3,z4,z5])],[(0,[z0,z3,z4,z392,z148,z6]),(0,[z0,z185,z2,z3,z123,z4]),(0,[z0,z3,z4,z5,z861,z6]),(0,[z0,z3,z169,z4,z5,z6]),(0,[z0,z2,z33,z4,z490,z6]),(0,[z0,z862,z2,z3,z4,z5]),(0,[z0,z3,z4,z189,z392,z6]),(0,[z0,z163,z2,z4,z5,z484]),(1,[z0,z2,z3,z728,z6]),(0,[z3,z4,z5,z228,z6,z132])],[(0,[z0,z3,z4,z172,z5,z6]),(0,[z527,z2,z3,z4,z161,z6])],[(0,[z0,z60,z3,z4,z863,z6]),(0,[z0,z3,z4,z5,z6,z864])],[(0,[z34,z137,z2,z3,z4,z6]),(0,[z43,z497,z2,z3,z4,z5]),(0,[z47,z0,z558,z3,z4,z5]),(0,[z0,z2,z197,z113,z5,z6]),(0,[z0,z45,z440,z4,z5,z46]),(0,[z8,z0,z51,z2,z120,z6]),(0,[z0,z3,z4,z5,z6,z865])]],
   [[(0,[z0,z352,z3,z4,z172,z5]),(0,[z0,z2,z3,z866,z5,z6]),(0,[z43,z74,z3,z4,z5,z127]),(0,[z0,z360,z33,z4,z5,z6]),(0,[z8,z0,z2,z3,z76,z6]),(0,[z37,z2,z4,z5,z6,z237])],[(0,[z0,z2,z3,z4,z867,z6]),(0,[z0,z363,z33,z4,z5,z6]),(0,[z0,z868,z3,z4,z5,z6]),(0,[z2,z3,z375,z488,z4,z5]),(0,[z43,z74,z2,z3,z4,z5]),(0,[z0,z69,z159,z120,z5,z6]),(0,[z0,z2,z3,z4,z733,z6]),(0,[z0,z2,z3,z5,z6,z181])],[(0,[z2,z3,z4,z5,z6,z182]),(0,[z0,z3,z4,z172,z483,z5]),(0,[z0,z2,z3,z5,z6,z869]),(0,[z0,z2,z52,z4,z289,z6])],[(0,[z183,z0,z400,z4,z5,z6]),(0,[z0,z185,z2,z3,z4,z5]),(0,[z0,z51,z2,z433,z4,z6]),(0,[z0,z870,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z734,z57]),(0,[z0,z3,z4,z5,z820,z6])],[(0,[z0,z2,z3,z4,z871,z6]),(0,[z327,z45,z3,z4,z5,z46]),(0,[z0,z51,z2,z373,z5,z6])],[(0,[z0,z872,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z873,z5]),(0,[z0,z874,z3,z4,z5,z6]),(0,[z0,z875,z3,z4,z5,z6]),(0,[z0,z2,z5,z6,z237,z181])],[(0,[z0,z2,z3,z876,z5,z6]),(0,[z0,z2,z165,z197,z4,z6]),(0,[z0,z2,z3,z877,z5,z6]),(0,[z0,z2,z4,z5,z6,z734]),(0,[z0,z2,z3,z728,z76,z6])],[(0,[z47,z2,z3,z4,z5,z21]),(0,[z0,z3,z4,z5,z228,z6]),(0,[z0,z3,z4,z5,z6,z878])]],
   [[(0,[z0,z2,z879,z4,z5,z6]),(0,[z43,z2,z3,z4,z95,z5]),(0,[z0,z2,z173,z113,z5,z6]),(1,[z0,z2,z877,z5,z6]),(0,[z56,z2,z3,z5,z6,z21]),(0,[z245,z3,z488,z4,z5,z6])],[(0,[z0,z2,z3,z483,z200,z5]),(0,[z2,z3,z880,z4,z5,z6])],[(0,[z0,z2,z3,z881,z5,z6]),(0,[z0,z2,z3,z882,z5,z6]),(0,[z0,z2,z3,z883,z5,z6]),(0,[z0,z155,z3,z4,z180,z6]),(0,[z884,z2,z3,z4,z5,z6]),(0,[z0,z885,z3,z4,z5,z6]),(0,[z37,z2,z3,z35,z4,z6]),(0,[z37,z138,z3,z4,z5,z6])],[(0,[z0,z2,z886,z4,z5,z6]),(0,[z47,z0,z56,z2,z3,z5]),(0,[z0,z2,z3,z4,z5,z887]),(0,[z0,z888,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z271,z6]),(0,[z0,z889,z3,z4,z5,z6]),(0,[z0,z2,z4,z289,z89,z6]),(0,[z0,z2,z3,z4,z890,z6]),(0,[z0,z2,z3,z4,z891,z6]),(0,[z43,z2,z3,z375,z4,z5]),(0,[z0,z3,z4,z892,z5,z6])],[(0,[z17,z104,z2,z3,z4,z5]),(0,[z0,z2,z893,z4,z5,z6]),(0,[z0,z894,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z895,z6]),(0,[z896,z0,z2,z3,z4,z5]),(0,[z897,z2,z3,z4,z5,z6]),(0,[z0,z245,z3,z86,z5,z77])],[(0,[z0,z2,z3,z4,z863,z6]),(0,[z0,z163,z2,z4,z5,z734]),(0,[z0,z3,z4,z5,z898,z6])],[(0,[z0,z2,z3,z4,z5,z899]),(0,[z8,z0,z2,z3,z135,z6]),(0,[z0,z155,z2,z3,z146,z6]),(0,[z0,z69,z474,z120,z5,z6]),(0,[z0,z2,z4,z733,z269,z6]),(0,[z0,z51,z2,z4,z203,z6]),(0,[z2,z3,z4,z5,z6,z900]),(0,[z0,z138,z3,z4,z61,z38])]],
   [[(0,[z0,z901,z2,z4,z5,z6]),(0,[z0,z155,z400,z4,z5,z6]),(0,[z0,z841,z474,z3,z4,z6]),(0,[z0,z902,z3,z4,z5,z6]),(0,[z0,z2,z3,z5,z6,z380])],[(0,[z0,z382,z3,z4,z5,z6]),(0,[z0,z3,z903,z4,z5,z6]),(0,[z0,z904,z3,z4,z5,z6])],[(0,[z0,z171,z3,z4,z5,z6]),(0,[z0,z2,z3,z905,z5,z6]),(0,[z0,z906,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z6,z78])],[(0,[z104,z872,z3,z4,z5,z6]),(0,[z37,z2,z3,z4,z161,z6]),(0,[z0,z2,z3,z4,z6,z907]),(0,[z0,z51,z2,z3,z537,z6]),(0,[z908,z2,z3,z4,z5,z6])],[(0,[z0,z909,z3,z4,z5,z6]),(0,[z0,z84,z2,z4,z5,z57]),(0,[z0,z199,z138,z4,z5,z6])],[(0,[z0,z24,z3,z170,z5,z6]),(0,[z0,z152,z3,z781,z5,z6]),(0,[z0,z910,z3,z4,z5,z6])],[(0,[z0,z118,z3,z72,z5,z6]),(0,[z0,z382,z3,z4,z483,z5]),(0,[z0,z2,z3,z5,z911,z6]),(0,[z0,z227,z71,z4,z5,z6])],[(0,[z0,z2,z3,z5,z6,z912]),(0,[z43,z2,z3,z4,z5,z446]),(0,[z0,z2,z3,z6,z181,z78]),(1,[z0,z2,z3,z4,z761])]],
   [[(0,[z0,z2,z913,z4,z5,z6]),(0,[z0,z2,z914,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z915]),(0,[z0,z3,z4,z916,z5,z6]),(0,[z0,z2,z917,z4,z5,z6]),(0,[z918,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z233,z5,z6]),(0,[z0,z51,z2,z142,z4,z6]),(0,[z0,z2,z3,z160,z6,z380])],[(0,[z0,z2,z3,z4,z5,z919]),(0,[z0,z155,z3,z4,z307,z6]),(0,[z8,z0,z2,z3,z36,z6]),(0,[z8,z0,z2,z3,z281,z6]),(0,[z0,z199,z2,z5,z6,z181])],[(0,[z0,z2,z3,z920,z5,z6]),(0,[z0,z2,z3,z4,z921,z6]),(0,[z0,z3,z4,z5,z922,z6])],[(0,[z0,z2,z923,z4,z5,z6]),(0,[z103,z3,z4,z427,z5,z6]),(0,[z0,z2,z3,z4,z924,z5]),(0,[z925,z2,z3,z4,z5,z6]),(0,[z0,z60,z3,z4,z392,z6]),(0,[z926,z2,z3,z4,z5,z6])],[(0,[z0,z927,z2,z3,z5,z6]),(0,[z0,z3,z165,z4,z392,z6]),(0,[z0,z2,z928,z4,z5,z6]),(0,[z0,z69,z2,z255,z120,z6])],[(0,[z0,z3,z33,z72,z5,z6]),(0,[z0,z2,z3,z4,z929,z5]),(0,[z0,z930,z3,z4,z5,z6]),(0,[z327,z45,z3,z4,z5,z6]),(0,[z0,z931,z2,z4,z5,z6]),(0,[z0,z2,z688,z119,z5,z6])],[(0,[z183,z18,z3,z72,z5,z6]),(0,[z183,z509,z3,z4,z5,z6]),(0,[z0,z2,z397,z375,z4,z5])],[(0,[z0,z155,z3,z72,z5,z6]),(0,[z0,z806,z2,z400,z4,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z932]),(0,[z0,z933,z3,z4,z5,z6]),(0,[z0,z934,z3,z4,z5,z6]),(0,[z0,z2,z3,z935,z5,z6]),(0,[z0,z177,z2,z3,z5,z459]),(0,[z0,z936,z3,z4,z5,z6])],[(0,[z0,z2,z3,z937,z5,z6]),(0,[z0,z2,z3,z4,z5,z938]),(0,[z0,z939,z3,z4,z5,z6]),(0,[z0,z51,z2,z4,z196,z6]),(0,[z0,z352,z2,z3,z200,z5])],[(0,[z8,z0,z24,z3,z5,z6]),(0,[z0,z2,z3,z4,z940,z6]),(0,[z0,z2,z3,z4,z5,z839]),(0,[z0,z84,z3,z4,z5,z46]),(0,[z2,z3,z4,z5,z6,z941]),(0,[z0,z558,z400,z4,z5,z6]),(0,[z942,z2,z3,z4,z5,z6])],[(0,[z0,z2,z943,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z944]),(0,[z0,z24,z3,z31,z5,z6]),(0,[z264,z2,z3,z4,z5,z6]),(0,[z2,z3,z150,z31,z5,z6]),(0,[z0,z177,z2,z3,z5,z638])],[(0,[z0,z2,z3,z4,z945,z5]),(0,[z0,z2,z3,z946,z4,z6]),(0,[z0,z3,z133,z781,z5,z6]),(0,[z327,z0,z45,z3,z4,z5])],[(0,[z0,z2,z3,z947,z5,z6]),(0,[z0,z124,z33,z4,z5,z6]),(0,[z0,z948,z2,z3,z4,z5]),(0,[z0,z118,z3,z65,z5,z6]),(0,[z0,z2,z4,z949,z5,z6]),(0,[z0,z2,z950,z4,z5,z6]),(0,[z0,z951,z3,z4,z5,z6]),(0,[z952,z0,z2,z4,z5,z6])],[(0,[z0,z2,z3,z953,z5,z6]),(0,[z47,z2,z3,z4,z5,z111]),(0,[z0,z2,z4,z954,z5,z6]),(0,[z0,z91,z3,z4,z5,z28])],[(0,[z0,z2,z3,z955,z5,z6]),(0,[z0,z230,z4,z172,z5,z6])]],
   [[(0,[z2,z813,z106,z4,z5,z6]),(0,[z0,z2,z4,z196,z89,z6]),(0,[z34,z2,z3,z4,z483,z161]),(0,[z0,z2,z3,z4,z956,z6]),(0,[z0,z2,z3,z4,z957,z6]),(0,[z0,z155,z3,z113,z5,z6]),(0,[z0,z3,z4,z958,z5,z6]),(0,[z0,z2,z4,z61,z237,z38])],[(0,[z0,z959,z2,z3,z4,z5]),(0,[z37,z2,z3,z4,z44,z6]),(0,[z960,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z877,z5,z6]),(0,[z0,z3,z961,z4,z5,z6]),(0,[z0,z2,z3,z962,z5,z6])],[(0,[z0,z963,z3,z4,z5,z6]),(0,[z0,z2,z3,z881,z89,z6]),(0,[z105,z2,z40,z4,z5,z215]),(0,[z0,z51,z2,z4,z269,z6])],[(0,[z0,z419,z3,z146,z5,z6])],[(0,[z0,z2,z3,z5,z964,z6]),(0,[z105,z171,z40,z4,z5,z6]),(0,[z0,z3,z489,z123,z4,z6]),(0,[z0,z62,z2,z375,z4,z5]),(0,[z0,z965,z2,z3,z4,z5]),(0,[z0,z2,z966,z4,z5,z6]),(0,[z0,z2,z967,z4,z5,z6])],[(0,[z0,z45,z3,z4,z5,z791]),(0,[z0,z2,z3,z968,z5,z6]),(0,[z0,z3,z969,z4,z5,z6])],[(0,[z0,z970,z2,z3,z4,z5]),(0,[z105,z2,z813,z4,z5,z6]),(0,[z2,z40,z813,z4,z5,z6]),(0,[z0,z3,z4,z5,z6,z971]),(0,[z0,z972,z3,z4,z5,z6]),(0,[z0,z60,z3,z4,z110,z6]),(0,[z0,z51,z227,z3,z4,z6]),(0,[z0,z227,z52,z3,z4,z6]),(0,[z431,z163,z2,z4,z5,z57]),(0,[z8,z0,z2,z3,z728,z6])],[(0,[z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z973,z6]),(0,[z23,z3,z489,z31,z5,z6]),(0,[z2,z3,z974,z4,z5,z6]),(0,[z0,z138,z3,z5,z6,z181]),(0,[z0,z3,z5,z228,z6,z181])]],
   [[(0,[z2,z3,z4,z975,z5,z6]),(0,[z0,z976,z3,z4,z5,z6]),(0,[z8,z0,z2,z3,z315,z6]),(0,[z0,z441,z4,z5,z6,z57]),(0,[z0,z2,z4,z5,z6,z977])],[(0,[z183,z426,z3,z4,z5,z6]),(0,[z0,z2,z4,z978,z5,z6]),(0,[z0,z2,z3,z4,z979,z6]),(0,[z0,z980,z3,z4,z5,z6]),(0,[z34,z2,z3,z200,z161,z6]),(0,[z0,z441,z4,z289,z5,z6])],[(0,[z43,z62,z2,z4,z5,z6]),(0,[z0,z27,z4,z5,z6,z175]),(0,[z981,z0,z2,z3,z4,z5])],[(0,[z663,z0,z185,z2,z3,z4]),(0,[z0,z2,z3,z4,z483,z38]),(0,[z47,z2,z3,z488,z4,z5]),(0,[z0,z2,z3,z982,z5,z6]),(0,[z0,z400,z4,z65,z5,z6]),(0,[z8,z0,z2,z3,z189,z6]),(0,[z0,z2,z983,z4,z5,z6]),(0,[z0,z984,z3,z4,z5,z6])],[(0,[z43,z2,z3,z72,z5,z6]),(0,[z0,z3,z4,z773,z89,z6]),(0,[z23,z24,z3,z31,z5,z6]),(0,[z0,z2,z3,z4,z985,z6]),(0,[z0,z2,z3,z4,z483,z5]),(0,[z43,z74,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z6,z986]),(0,[z0,z51,z2,z4,z293,z6])],[(0,[z103,z3,z491,z4,z5,z6]),(0,[z0,z152,z3,z640,z5,z6]),(0,[z0,z987,z2,z3,z4,z6])],[(0,[z0,z155,z3,z165,z4,z6]),(0,[z0,z2,z3,z5,z6,z988]),(0,[z2,z3,z86,z488,z5,z77]),(0,[z0,z291,z2,z3,z86,z77])],[(0,[z0,z989,z3,z4,z5,z6]),(0,[z8,z0,z2,z3,z417,z6]),(0,[z43,z0,z2,z3,z4,z490]),(0,[z0,z152,z3,z357,z5,z6])]],
   [[(0,[z0,z3,z990,z4,z5,z6]),(0,[z0,z263,z152,z3,z4,z6]),(0,[z0,z2,z3,z991,z5,z6])],[(0,[z0,z992,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z993,z6]),(0,[z0,z63,z2,z3,z6,z38]),(0,[z0,z2,z3,z5,z6,z994]),(0,[z995,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z996,z6]),(0,[z0,z2,z3,z4,z997,z6]),(0,[z0,z118,z3,z189,z65,z6]),(0,[z0,z155,z553,z3,z4,z6]),(0,[z0,z91,z400,z4,z5,z6]),(0,[z0,z2,z3,z4,z61,z484]),(0,[z0,z2,z3,z4,z490,z6]),(0,[z264,z3,z4,z270,z5,z6])],[(0,[z0,z2,z3,z4,z998,z6]),(0,[z0,z2,z3,z4,z999,z6]),(0,[z0,z288,z3,z4,z5,z6]),(0,[z0,z2,z3,z1000,z5,z6]),(0,[z0,z3,z340,z65,z5,z6])],[(0,[z0,z1001,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z1002,z5]),(0,[z0,z263,z3,z4,z65,z6]),(0,[z0,z3,z4,z781,z5,z6]),(0,[z0,z1003,z3,z4,z5,z6]),(0,[z0,z2,z70,z877,z5,z6]),(0,[z0,z3,z4,z490,z6,z115])],[(0,[z43,z2,z3,z4,z5,z536]),(0,[z34,z352,z2,z3,z4,z161]),(0,[z0,z2,z3,z4,z1004,z5]),(0,[z0,z2,z3,z1005,z5,z6]),(0,[z0,z1006,z3,z4,z5,z6])],[(0,[z0,z163,z4,z5,z115,z57]),(0,[z0,z2,z3,z5,z77,z503])],[(0,[z792,z0,z2,z3,z89,z6]),(0,[z0,z1007,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z10,z6]),(0,[z0,z1008,z3,z4,z5,z6]),(0,[z0,z155,z3,z4,z189,z6])],[(0,[z183,z17,z2,z3,z4,z5]),(0,[z2,z3,z4,z5,z6,z839]),(0,[z0,z558,z33,z4,z5,z6]),(0,[z0,z902,z3,z4,z255,z6]),(0,[z1009,z2,z3,z4,z5,z6]),(0,[z0,z2,z233,z170,z5,z6])]],
   [[(0,[z0,z2,z3,z1010,z4,z6]),(0,[z0,z2,z1011,z4,z5,z6]),(0,[z0,z1012,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z1013,z6]),(0,[z0,z45,z400,z4,z5,z46]),(0,[z2,z1014,z3,z4,z5,z6]),(0,[z8,z0,z3,z110,z5,z6])],[(0,[z872,z18,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z111,z215]),(0,[z0,z1015,z3,z4,z5,z6]),(0,[z0,z2,z197,z4,z5,z6]),(0,[z0,z1016,z2,z4,z5,z6])],[(0,[z0,z2,z3,z1017,z5,z6]),(0,[z0,z1018,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z61,z761])],[(0,[z0,z1019,z3,z4,z5,z6]),(0,[z2,z813,z3,z4,z5,z6]),(0,[z43,z0,z74,z3,z4,z5]),(0,[z1020,z2,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z1021,z6])],[(0,[z0,z2,z3,z4,z5,z1022]),(0,[z0,z240,z3,z133,z5,z6]),(0,[z0,z2,z3,z4,z1023,z6]),(0,[z0,z3,z4,z1024,z5,z6])],[(0,[z2,z3,z4,z753,z161,z6]),(0,[z0,z3,z4,z270,z5,z6]),(0,[z0,z3,z4,z5,z791,z46]),(0,[z0,z2,z3,z35,z6,z181]),(0,[z0,z2,z4,z6,z977,z78])],[(0,[z0,z3,z4,z5,z1025,z6]),(0,[z0,z2,z1026,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1027]),(0,[z578,z0,z2,z120,z5,z6]),(0,[z1028,z2,z3,z4,z5,z6]),(0,[z0,z48,z2,z3,z4,z761])],[(0,[z1029,z2,z3,z4,z5,z6]),(0,[z0,z199,z2,z4,z5,z6]),(0,[z0,z3,z1030,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z1031]),(0,[z34,z2,z3,z4,z753,z6]),(0,[z0,z352,z2,z3,z4,z5]),(0,[z0,z48,z2,z3,z4,z483]),(0,[z0,z152,z400,z4,z5,z6]),(0,[z8,z0,z2,z3,z113,z6])],[(0,[z105,z2,z40,z4,z5,z6]),(0,[z0,z185,z2,z397,z4,z5])],[(0,[z0,z3,z4,z5,z1032,z6]),(0,[z0,z51,z2,z4,z345,z6]),(0,[z0,z2,z173,z4,z5,z6]),(0,[z0,z2,z3,z4,z6,z1033])],[(0,[z0,z2,z3,z261,z5,z6]),(0,[z0,z2,z3,z1034,z5,z6]),(0,[z43,z2,z3,z4,z5,z127]),(0,[z0,z2,z1035,z4,z189,z6]),(0,[z0,z1036,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z79,z761])],[(0,[z183,z429,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1037]),(0,[z0,z2,z1038,z4,z5,z6]),(0,[z0,z230,z2,z200,z5,z6]),(0,[z0,z2,z3,z5,z77,z540]),(0,[z0,z419,z52,z4,z289,z6])],[(0,[z1039,z0,z2,z3,z5,z6]),(0,[z0,z63,z230,z2,z5,z6]),(0,[z2,z3,z4,z5,z6,z1040]),(0,[z0,z1041,z3,z4,z5,z6])],[(0,[z0,z45,z3,z4,z5,z622]),(0,[z0,z3,z4,z5,z28,z659]),(0,[z0,z1042,z3,z4,z5,z6]),(0,[z0,z1043,z3,z4,z5,z6]),(0,[z0,z2,z3,z1044,z5,z6])],[(0,[z0,z2,z3,z4,z89,z6]),(0,[z0,z2,z3,z1045,z5,z6]),(0,[z0,z1046,z3,z4,z5,z6]),(0,[z43,z2,z3,z4,z5,z418]),(0,[z0,z263,z2,z3,z4,z6]),(0,[z1047,z2,z3,z4,z5,z6]),(1,[z0,z3,z4,z863,z6]),(0,[z0,z2,z3,z1048,z5,z6])]],
   [[(0,[z0,z3,z238,z4,z5,z6]),(0,[z0,z2,z3,z727,z5,z6]),(0,[z0,z1049,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z1050,z6]),(0,[z0,z91,z3,z4,z5,z791]),(0,[z0,z163,z558,z4,z5,z57])],[(0,[z0,z185,z240,z3,z4,z5]),(0,[z0,z2,z397,z123,z4,z6]),(0,[z25,z2,z3,z681,z5,z6]),(0,[z0,z2,z440,z4,z5,z6]),(0,[z0,z152,z3,z133,z5,z6]),(0,[z0,z2,z3,z35,z170,z6])],[(0,[z0,z2,z3,z4,z5,z1051]),(0,[z0,z1052,z3,z4,z5,z6]),(0,[z0,z2,z1053,z4,z5,z6])],[(0,[z0,z2,z3,z4,z1054,z6]),(0,[z43,z663,z2,z3,z4,z6]),(0,[z0,z3,z4,z5,z1055,z6]),(0,[z0,z155,z601,z3,z4,z6]),(0,[z0,z2,z4,z5,z6,z237]),(0,[z0,z56,z3,z5,z6,z115]),(0,[z2,z3,z4,z5,z6,z1056])],[(0,[z0,z1057,z2,z3,z5,z6]),(0,[z0,z2,z4,z1058,z5,z6]),(0,[z2,z3,z4,z5,z6,z21]),(0,[z0,z2,z4,z5,z6,z1059]),(0,[z0,z63,z51,z2,z3,z6]),(0,[z0,z2,z3,z1060,z4,z6]),(0,[z0,z2,z3,z4,z1061,z6]),(0,[z0,z2,z1062,z4,z5,z6]),(0,[z0,z2,z1063,z4,z5,z6]),(0,[z0,z3,z1064,z4,z5,z6]),(0,[z0,z56,z558,z3,z5,z6]),(0,[z0,z4,z110,z233,z5,z6]),(0,[z0,z1065,z2,z4,z6,z78])],[(0,[z183,z470,z3,z4,z5,z6]),(0,[z0,z3,z4,z863,z180,z6]),(0,[z199,z2,z4,z5,z6,z132])],[(0,[z0,z1066,z2,z3,z5,z6]),(0,[z0,z3,z1067,z4,z5,z6]),(0,[z3,z4,z5,z6,z115,z21])],[(0,[z0,z51,z2,z165,z4,z6]),(0,[z0,z2,z165,z4,z289,z6]),(0,[z0,z27,z737,z4,z5,z6]),(0,[z0,z2,z52,z3,z537,z6]),(0,[z1068,z2,z3,z4,z5,z6]),(0,[z264,z2,z3,z86,z5,z77])]],
   [[(0,[z0,z2,z4,z5,z6,z1069]),(0,[z0,z3,z4,z1070,z5,z6]),(0,[z0,z3,z737,z4,z5,z6]),(0,[z0,z197,z4,z392,z5,z6]),(0,[z0,z2,z1071,z4,z5,z6])],[],[(0,[z0,z1072,z2,z3,z5,z6]),(0,[z2,z3,z4,z5,z111,z689]),(0,[z47,z520,z2,z3,z4,z5])],[(0,[z0,z2,z3,z4,z1073,z6]),(0,[z663,z0,z2,z3,z133,z6]),(0,[z0,z63,z352,z2,z3,z5]),(0,[z1074,z2,z3,z4,z5,z6]),(0,[z0,z1075,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z1076,z6]),(0,[z0,z1077,z3,z4,z5,z6]),(0,[z0,z2,z1078,z4,z5,z6]),(0,[z0,z1079,z3,z4,z5,z6]),(0,[z2,z3,z4,z160,z6,z21]),(0,[z0,z2,z4,z5,z117,z734]),(0,[z0,z3,z110,z170,z5,z6])],[(0,[z43,z2,z3,z4,z5,z622]),(0,[z23,z42,z3,z31,z5,z6]),(0,[z0,z1080,z3,z4,z5,z6]),(0,[z0,z48,z2,z3,z4,z620]),(0,[z0,z138,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z1081]),(0,[z0,z51,z2,z4,z733,z6])],[(0,[z0,z2,z1082,z4,z5,z6]),(0,[z0,z67,z33,z4,z5,z6]),(0,[z0,z2,z3,z4,z255,z6]),(0,[z0,z2,z119,z877,z5,z6]),(0,[z0,z2,z3,z490,z6,z380]),(0,[z0,z1083,z3,z4,z6,z78])],[(0,[z0,z1084,z3,z4,z5,z6]),(0,[z0,z62,z2,z123,z4,z6]),(0,[z25,z2,z3,z727,z5,z6]),(0,[z43,z0,z2,z400,z4,z5]),(0,[z0,z33,z4,z391,z5,z6]),(0,[z0,z2,z3,z781,z5,z6]),(0,[z0,z163,z2,z4,z490,z6]),(0,[z37,z147,z2,z3,z5,z6])]],
   [[(0,[z0,z2,z3,z1085,z5,z6]),(0,[z43,z2,z3,z4,z5,z215]),(0,[z0,z3,z4,z5,z1086,z6]),(0,[z0,z2,z70,z5,z6,z697])],[(0,[z0,z2,z3,z4,z5,z41]),(0,[z23,z2,z3,z727,z5,z6]),(0,[z0,z2,z70,z119,z5,z6])],[(0,[z0,z2,z3,z1087,z5,z6]),(0,[z23,z62,z2,z31,z5,z6]),(0,[z663,z2,z3,z4,z111,z6]),(0,[z0,z48,z2,z3,z4,z692]),(0,[z617,z2,z3,z4,z44,z6])],[(0,[z0,z466,z33,z4,z5,z6]),(0,[z0,z2,z3,z86,z5,z77])],[(0,[z0,z2,z3,z4,z1088,z6]),(0,[z1089,z2,z3,z4,z5,z6]),(0,[z0,z1090,z3,z4,z5,z6]),(0,[z0,z419,z3,z35,z4,z6]),(0,[z0,z2,z3,z5,z788,z144]),(0,[z0,z147,z2,z3,z61,z38])],[(0,[z0,z240,z3,z375,z4,z5]),(0,[z0,z2,z3,z200,z5,z6]),(0,[z0,z2,z52,z4,z196,z6]),(0,[z0,z352,z2,z4,z196,z5]),(0,[z0,z91,z3,z4,z5,z614]),(0,[z0,z155,z3,z169,z4,z6]),(0,[z0,z2,z116,z4,z5,z117]),(0,[z0,z1091,z2,z3,z4,z6])],[(0,[z0,z723,z2,z4,z5,z6]),(0,[z0,z2,z52,z4,z252,z6]),(0,[z8,z0,z138,z3,z4,z6]),(0,[z0,z1092,z3,z4,z5,z6]),(0,[z138,z3,z4,z5,z6,z132])],[(0,[z0,z680,z3,z65,z5,z6]),(0,[z2,z1093,z3,z4,z5,z6]),(0,[z0,z2,z3,z35,z373,z6]),(0,[z2,z4,z5,z6,z237,z132])]],
   [[(0,[z0,z45,z3,z72,z5,z6]),(0,[z0,z2,z3,z1094,z5,z6]),(0,[z0,z2,z1095,z4,z5,z6]),(0,[z0,z2,z1096,z4,z5,z6]),(0,[z0,z3,z1097,z4,z5,z6]),(0,[z0,z118,z75,z3,z65,z6]),(0,[z0,z3,z4,z68,z5,z28])],[(0,[z183,z18,z3,z4,z5,z6]),(0,[z105,z2,z40,z4,z271,z6]),(0,[z0,z1036,z474,z3,z4,z6])],[(0,[z0,z1098,z3,z4,z5,z6]),(0,[z663,z23,z2,z3,z31,z6]),(0,[z0,z3,z113,z392,z5,z6])],[(0,[z43,z183,z45,z3,z4,z5]),(0,[z43,z240,z3,z4,z5,z6]),(0,[z0,z3,z4,z1099,z5,z6]),(0,[z34,z63,z2,z3,z161,z6]),(0,[z0,z3,z4,z392,z863,z6]),(0,[z0,z2,z3,z4,z1100,z6]),(0,[z8,z0,z2,z3,z552,z6]),(0,[z431,z3,z4,z5,z6,z115]),(0,[z0,z2,z3,z5,z728,z6])],[(0,[z0,z3,z489,z4,z5,z6]),(0,[z0,z185,z3,z489,z4,z5]),(0,[z0,z558,z27,z4,z5,z6]),(0,[z0,z2,z4,z189,z949,z6]),(0,[z0,z2,z70,z679,z5,z6]),(0,[z0,z1101,z2,z3,z4,z5]),(0,[z0,z1102,z3,z4,z5,z6])],[(0,[z0,z382,z52,z3,z4,z6]),(0,[z2,z3,z4,z5,z6,z132]),(0,[z2,z3,z4,z5,z839,z127]),(0,[z0,z3,z473,z65,z5,z6]),(0,[z1103,z2,z3,z4,z5,z6]),(0,[z0,z1104,z3,z4,z5,z6])],[(0,[z0,z2,z3,z1105,z5,z6]),(0,[z0,z2,z3,z1106,z5,z6])],[(0,[z0,z889,z3,z4,z89,z6])]],
   [[(1,[z872,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z1107,z6]),(0,[z0,z60,z197,z4,z392,z6])],[(0,[z0,z24,z3,z4,z5,z6]),(0,[z0,z2,z3,z165,z720,z6]),(0,[z0,z56,z2,z3,z5,z6]),(0,[z0,z1065,z2,z4,z5,z6])],[(0,[z0,z1108,z3,z4,z5,z6]),(0,[z0,z2,z3,z375,z123,z4]),(0,[z43,z98,z2,z3,z4,z5]),(0,[z0,z934,z3,z4,z10,z6]),(0,[z43,z2,z3,z4,z5,z839]),(0,[z0,z32,z263,z33,z4,z6]),(0,[z0,z2,z3,z1109,z4,z5]),(0,[z0,z51,z2,z4,z266,z6]),(0,[z0,z2,z3,z4,z1110,z6])],[(0,[z0,z2,z3,z4,z1111,z6]),(0,[z0,z1112,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z1113,z6]),(0,[z0,z2,z71,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z1114])],[(0,[z0,z155,z3,z4,z366,z6]),(0,[z0,z3,z4,z5,z1115,z6]),(0,[z47,z0,z2,z3,z4,z490]),(0,[z0,z2,z709,z3,z4,z6]),(0,[z2,z3,z5,z6,z380,z21]),(0,[z0,z147,z2,z5,z6,z237])],[(0,[z0,z2,z3,z170,z273,z6]),(0,[z0,z51,z155,z33,z4,z6]),(0,[z0,z3,z169,z373,z5,z6]),(0,[z0,z199,z2,z35,z4,z6])],[(0,[z0,z1116,z2,z3,z4,z6]),(0,[z0,z489,z397,z4,z5,z6]),(0,[z0,z48,z2,z3,z4,z244])],[(0,[z183,z3,z4,z5,z96,z6]),(0,[z0,z1117,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1118]),(0,[z0,z45,z3,z4,z5,z11]),(0,[z0,z2,z3,z4,z1119,z6]),(0,[z0,z2,z1035,z4,z5,z6]),(0,[z0,z1120,z2,z3,z5,z6]),(0,[z0,z2,z3,z1121,z5,z6]),(0,[z431,z2,z3,z4,z160,z6]),(0,[z0,z4,z5,z228,z6,z237])]],
   [[(0,[z663,z0,z62,z2,z4,z6]),(0,[z0,z2,z4,z954,z10,z6]),(0,[z0,z2,z173,z35,z4,z6]),(0,[z0,z2,z3,z1122,z5,z6])],[(0,[z2,z3,z488,z4,z5,z6]),(0,[z0,z1123,z3,z4,z5,z6]),(0,[z0,z63,z2,z52,z3,z6]),(0,[z0,z419,z3,z4,z5,z6]),(0,[z1124,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z1125,z5,z6]),(0,[z0,z60,z173,z4,z392,z6]),(0,[z0,z163,z2,z5,z380,z57])],[(0,[z183,z17,z18,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z1126]),(0,[z0,z2,z3,z4,z1127,z6]),(0,[z0,z2,z813,z4,z5,z6]),(0,[z0,z1128,z3,z4,z5,z6]),(0,[z621,z2,z3,z31,z5,z6]),(0,[z0,z2,z196,z200,z5,z6]),(0,[z0,z163,z2,z4,z160,z57]),(0,[z147,z2,z3,z5,z6,z132])],[(0,[z0,z1129,z2,z3,z4,z5]),(0,[z0,z32,z400,z4,z5,z6]),(0,[z0,z2,z52,z373,z289,z6]),(0,[z0,z2,z4,z289,z733,z6]),(0,[z0,z1083,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z761,z6])],[(0,[z103,z0,z263,z3,z4,z6]),(0,[z0,z52,z169,z4,z289,z6]),(0,[z163,z2,z4,z5,z21,z57]),(0,[z3,z488,z4,z270,z5,z6])],[(0,[z0,z240,z397,z4,z5,z6]),(0,[z0,z1130,z3,z4,z5,z6]),(0,[z0,z2,z3,z1106,z10,z6]),(0,[z682,z0,z3,z65,z5,z6]),(0,[z0,z45,z3,z4,z5,z49])],[(0,[z0,z1131,z3,z4,z5,z6]),(0,[z23,z2,z3,z375,z31,z5]),(0,[z0,z199,z2,z4,z161,z6]),(0,[z2,z3,z4,z5,z6,z1132]),(0,[z0,z470,z3,z65,z5,z6]),(0,[z0,z1133,z3,z4,z5,z6]),(0,[z0,z56,z2,z3,z160,z6])],[]],
   [[(0,[z0,z2,z3,z4,z5,z1134]),(0,[z306,z2,z106,z4,z5,z6]),(0,[z47,z0,z74,z3,z4,z5]),(0,[z0,z3,z4,z5,z6,z791])],[(0,[z0,z2,z3,z4,z5,z1135]),(0,[z0,z352,z382,z3,z4,z5]),(0,[z0,z2,z3,z537,z5,z6]),(0,[z0,z60,z2,z3,z146,z6]),(0,[z0,z3,z4,z1136,z5,z6]),(0,[z0,z138,z4,z5,z6,z237])],[(0,[z0,z2,z3,z1137,z5,z6]),(0,[z74,z3,z4,z5,z111,z6]),(0,[z0,z1138,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z1139,z6]),(0,[z8,z0,z199,z2,z4,z6]),(0,[z0,z1140,z3,z4,z5,z6]),(0,[z0,z2,z3,z86,z77,z78])],[(0,[z0,z18,z3,z72,z5,z6]),(0,[z0,z1141,z3,z4,z5,z6]),(0,[z1142,z0,z2,z4,z5,z6]),(0,[z37,z8,z2,z3,z4,z6])],[(0,[z0,z1143,z2,z3,z4,z6]),(0,[z0,z1144,z2,z4,z5,z6]),(0,[z0,z3,z1145,z4,z5,z6]),(0,[z23,z137,z2,z3,z5,z6]),(0,[z0,z2,z3,z1146,z5,z6]),(0,[z0,z1147,z3,z4,z5,z6])],[(0,[z183,z18,z3,z261,z5,z6]),(0,[z0,z2,z469,z4,z5,z57]),(0,[z0,z2,z3,z814,z5,z6]),(0,[z8,z0,z2,z3,z6,z78])],[(0,[z0,z1148,z2,z3,z5,z6]),(0,[z34,z3,z4,z172,z161,z6]),(0,[z34,z2,z3,z4,z483,z5])],[(0,[z105,z2,z4,z395,z5,z6]),(0,[z0,z171,z3,z4,z5,z41]),(0,[z0,z2,z3,z4,z6,z1149]),(0,[z43,z2,z3,z4,z5,z21]),(0,[z0,z1150,z2,z3,z5,z6]),(0,[z1151,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z189,z113,z6]),(0,[z0,z51,z2,z4,z233,z6]),(0,[z0,z3,z35,z110,z170,z6])]],
   [[(0,[z0,z1152,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1153]),(0,[z0,z32,z737,z4,z5,z6]),(0,[z0,z64,z279,z4,z5,z6]),(0,[z0,z155,z3,z4,z428,z6]),(0,[z8,z0,z2,z3,z454,z6])],[(0,[z0,z2,z3,z4,z1154,z6]),(0,[z0,z45,z3,z4,z5,z604]),(0,[z0,z558,z3,z4,z160,z6])],[(0,[z103,z872,z3,z4,z5,z6]),(0,[z663,z0,z2,z3,z375,z4]),(0,[z0,z1155,z2,z4,z5,z6]),(0,[z0,z382,z3,z200,z5,z6]),(0,[z0,z2,z3,z1156,z5,z6]),(0,[z0,z2,z1157,z4,z5,z6])],[(0,[z995,z0,z2,z3,z10,z6]),(0,[z43,z0,z56,z2,z3,z5]),(0,[z0,z45,z75,z3,z4,z6]),(0,[z1158,z0,z3,z4,z5,z6]),(0,[z0,z138,z3,z35,z4,z6])],[(0,[z0,z1159,z3,z4,z5,z6]),(0,[z0,z2,z3,z5,z1160,z6]),(0,[z0,z1161,z3,z4,z5,z6]),(0,[z0,z155,z3,z4,z863,z6]),(0,[z0,z2,z3,z1162,z5,z6]),(0,[z8,z643,z0,z2,z3,z6])],[(0,[z0,z240,z3,z72,z5,z6]),(0,[z663,z0,z2,z3,z4,z6]),(1,[z2,z3,z4,z5,z839]),(0,[z1163,z2,z3,z4,z5,z6]),(0,[z0,z27,z400,z4,z5,z6]),(0,[z0,z535,z3,z65,z5,z6]),(0,[z0,z3,z4,z1164,z5,z6])],[(0,[z0,z2,z3,z1165,z5,z6]),(0,[z183,z704,z3,z4,z5,z6]),(0,[z103,z3,z4,z5,z701,z6]),(0,[z0,z1166,z3,z4,z5,z6]),(0,[z0,z2,z1167,z4,z5,z6]),(0,[z43,z2,z3,z4,z191,z5]),(0,[z0,z2,z3,z4,z1168,z6]),(0,[z0,z2,z4,z5,z117,z655]),(0,[z431,z2,z3,z5,z6,z380]),(0,[z37,z2,z3,z4,z61,z38])],[(0,[z0,z3,z4,z392,z6,z525]),(0,[z0,z441,z116,z4,z5,z6])]],
   [[(0,[z0,z17,z3,z4,z65,z5])],[(0,[z34,z2,z4,z196,z161,z6]),(0,[z0,z63,z3,z172,z5,z6]),(0,[z0,z2,z3,z4,z5,z1169])],[(0,[z183,z0,z263,z3,z4,z6]),(0,[z0,z3,z4,z1170,z5,z6]),(0,[z0,z3,z4,z5,z1171,z6]),(0,[z0,z2,z400,z4,z5,z6]),(0,[z0,z1172,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z79,z683])],[(0,[z2,z3,z4,z5,z21,z215]),(0,[z0,z2,z3,z4,z61,z10]),(0,[z0,z1173,z3,z4,z5,z6]),(0,[z0,z2,z3,z5,z6,z788])],[(0,[z0,z2,z3,z4,z5,z1174]),(0,[z2,z3,z727,z31,z5,z6]),(0,[z0,z199,z2,z4,z44,z6]),(0,[z0,z400,z4,z5,z6,z46]),(0,[z0,z2,z120,z696,z5,z6])],[(0,[z0,z2,z3,z4,z5,z1175]),(0,[z0,z2,z3,z4,z1176,z6]),(0,[z0,z2,z3,z4,z533,z6]),(0,[z0,z63,z382,z3,z5,z6]),(0,[z0,z3,z165,z169,z4,z6]),(0,[z0,z2,z1177,z4,z5,z6]),(0,[z0,z51,z2,z4,z545,z6]),(0,[z0,z1178,z3,z4,z5,z6]),(0,[z0,z2,z71,z35,z170,z6])],[(0,[z663,z23,z0,z2,z3,z6]),(0,[z2,z3,z4,z5,z111,z839]),(0,[z0,z2,z3,z4,z1179,z6]),(0,[z1180,z2,z3,z4,z5,z6]),(0,[z0,z3,z4,z61,z228,z38])],[(0,[z23,z2,z397,z31,z5,z6]),(0,[z0,z48,z2,z3,z4,z10]),(0,[z43,z0,z245,z3,z4,z5])]],
   [[(0,[z0,z240,z3,z123,z4,z6]),(0,[z327,z64,z3,z4,z5,z6]),(0,[z1181,z0,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z788])],[(0,[z327,z2,z3,z4,z5,z6]),(0,[z0,z1182,z3,z4,z5,z6]),(0,[z0,z155,z2,z71,z4,z6]),(0,[z0,z1183,z2,z3,z4,z5])],[(0,[z0,z42,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z1184,z6]),(0,[z0,z155,z3,z4,z641,z6]),(0,[z0,z3,z4,z5,z863,z6]),(0,[z1185,z0,z3,z4,z5,z6])],[(0,[z584,z104,z3,z4,z5,z6]),(0,[z23,z240,z3,z31,z5,z6]),(0,[z0,z2,z3,z4,z5,z1186]),(0,[z0,z2,z3,z4,z1187,z6]),(0,[z45,z3,z4,z5,z182,z46])],[(0,[z0,z240,z3,z65,z5,z6]),(0,[z47,z0,z2,z400,z4,z5]),(0,[z0,z1188,z2,z3,z4,z6]),(0,[z0,z3,z4,z5,z6,z1189]),(0,[z1190,z2,z3,z4,z5,z6])],[(0,[z0,z1191,z3,z4,z5,z6]),(0,[z0,z2,z4,z1192,z5,z6]),(0,[z9,z0,z63,z2,z3,z6]),(0,[z43,z2,z3,z4,z10,z127]),(0,[z0,z2,z3,z1193,z5,z6]),(1,[z0,z737,z4,z5,z6])],[(0,[z0,z2,z1194,z4,z5,z6]),(0,[z0,z177,z2,z3,z544,z5]),(0,[z0,z3,z4,z835,z5,z6]),(0,[z0,z64,z737,z4,z5,z6]),(0,[z0,z2,z3,z61,z181,z38])],[(0,[z0,z62,z2,z4,z5,z6]),(0,[z306,z158,z2,z4,z5,z6]),(0,[z0,z63,z2,z3,z5,z6]),(0,[z34,z230,z2,z4,z161,z6]),(0,[z0,z2,z737,z4,z5,z6]),(0,[z0,z2,z3,z4,z1195,z6])]],
   [[(0,[z183,z872,z3,z4,z5,z6]),(0,[z385,z2,z3,z26,z5,z6]),(0,[z43,z509,z2,z3,z4,z5]),(0,[z0,z75,z3,z33,z4,z6]),(0,[z0,z2,z1196,z4,z5,z6]),(1,[z0,z3,z781,z5,z6]),(0,[z0,z129,z2,z3,z4,z6]),(0,[z0,z558,z3,z5,z6,z380])],[(0,[z0,z2,z3,z72,z5,z6]),(0,[z0,z2,z1197,z4,z5,z6]),(0,[z0,z3,z1198,z4,z5,z6]),(0,[z0,z2,z52,z4,z733,z6])],[(0,[z872,z2,z3,z4,z5,z6]),(0,[z0,z51,z2,z4,z580,z6]),(0,[z0,z2,z3,z1199,z5,z6]),(0,[z0,z2,z3,z4,z1200,z6]),(0,[z0,z2,z3,z4,z483,z10]),(0,[z0,z2,z3,z5,z6,z1201]),(0,[z0,z163,z56,z2,z5,z57]),(0,[z2,z3,z4,z490,z6,z21]),(0,[z0,z2,z3,z170,z728,z6])],[(0,[z0,z2,z3,z5,z6,z1202]),(0,[z0,z2,z3,z4,z1203,z6]),(0,[z8,z0,z2,z3,z373,z6]),(0,[z0,z1204,z3,z4,z5,z6]),(0,[z0,z3,z4,z1205,z5,z6]),(0,[z0,z2,z3,z86,z5,z788])],[(0,[z0,z17,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z1206,z6]),(0,[z0,z63,z2,z3,z483,z5]),(0,[z0,z2,z116,z4,z5,z607]),(0,[z0,z2,z4,z289,z6,z511])],[(0,[z43,z171,z3,z4,z5,z6]),(0,[z0,z62,z489,z4,z5,z6]),(0,[z1207,z2,z3,z4,z5,z6]),(0,[z0,z1208,z2,z3,z4,z6]),(0,[z0,z199,z4,z5,z228,z6])],[(0,[z1209,z0,z2,z3,z4,z6]),(0,[z171,z3,z4,z5,z111,z6])],[(0,[z0,z2,z3,z1210,z4,z5]),(0,[z0,z1211,z3,z4,z5,z6]),(0,[z0,z382,z4,z196,z5,z6]),(0,[z0,z226,z33,z4,z5,z6]),(0,[z0,z75,z3,z4,z28,z6]),(1,[z0,z3,z4,z5,z791]),(0,[z327,z45,z2,z3,z4,z5]),(1,[z0,z2,z4,z5,z734]),(0,[z0,z2,z3,z4,z1212,z6]),(0,[z0,z1213,z3,z4,z5,z6])]],
   [[(0,[z8,z0,z2,z3,z149,z6]),(0,[z0,z577,z3,z65,z5,z6]),(0,[z2,z3,z4,z5,z6,z1214]),(0,[z0,z2,z877,z120,z5,z6]),(0,[z0,z2,z3,z373,z5,z6])],[(0,[z0,z3,z133,z72,z5,z6]),(0,[z0,z3,z4,z110,z5,z6]),(0,[z0,z2,z1215,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z791]),(0,[z0,z2,z3,z4,z1216,z6])],[(0,[z621,z18,z3,z4,z5,z6]),(0,[z47,z551,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z1217,z6]),(0,[z0,z2,z3,z113,z5,z6]),(1,[z327,z45,z3,z4,z5]),(0,[z0,z1218,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1219]),(0,[z0,z2,z3,z1220,z5,z6]),(0,[z0,z199,z2,z4,z61,z6])],[(0,[z0,z2,z3,z4,z5,z1221]),(0,[z0,z1222,z2,z3,z4,z6]),(0,[z0,z185,z62,z2,z4,z5]),(0,[z0,z3,z4,z1223,z5,z6]),(0,[z0,z2,z3,z1224,z4,z6]),(0,[z1225,z2,z3,z4,z5,z6]),(0,[z0,z69,z2,z877,z5,z6])],[(0,[z0,z3,z4,z5,z213,z6]),(0,[z0,z2,z3,z4,z1226,z6]),(0,[z105,z2,z40,z4,z89,z6]),(0,[z25,z663,z0,z2,z3,z6]),(0,[z0,z1227,z2,z3,z5,z6])],[(0,[z431,z2,z3,z4,z5,z6]),(0,[z25,z2,z3,z26,z5,z6]),(0,[z0,z1228,z2,z3,z4,z6]),(0,[z0,z3,z4,z1229,z5,z6])],[(0,[z0,z1230,z2,z3,z4,z5]),(0,[z0,z1231,z2,z4,z5,z6]),(0,[z306,z510,z2,z4,z5,z6]),(0,[z0,z437,z3,z133,z5,z6]),(0,[z0,z69,z2,z120,z5,z6]),(0,[z0,z3,z169,z146,z5,z6]),(0,[z0,z2,z1232,z4,z5,z6]),(0,[z37,z2,z3,z5,z6,z181]),(0,[z0,z1233,z3,z4,z5,z6])],[(0,[z0,z2,z3,z1234,z5,z6]),(0,[z0,z1235,z2,z3,z4,z6]),(0,[z0,z2,z3,z35,z728,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 531) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 531).take 529) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1060).take 117) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1177)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [531, 529, 117] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 110).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 110).take 100).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 210).take 46).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [110, 100, 46] = true :=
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

end PEqualNP.Outside.L_meta_83577

theorem PEqualNP.Outside.L_meta_83577 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3939033280 * 2 ^ 32 + 3938500608) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3939033280 * 2 ^ 32 + 3938500608) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_83577.solve